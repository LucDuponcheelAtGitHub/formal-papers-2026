module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jules Flin, "Stationary Distribution of
   Brownian Motion in the Half-Plane with Two-sided Reflections", arXiv:2604.27951,
   https://arxiv.org/abs/2604.27951. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Fourier.Notation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# Half-Plane Reflected Brownian Motion: Parameters, Recurrence, and Whitening

This module formalizes Section 1 of Jules Flin,
*Stationary Distribution of Brownian Motion in the Half-Plane with Two-sided Reflections*
(`arXiv:2604.27951v2`), establishing the geometric domains, reflection angles, Varadhan--Williams
parameter, recurrence conditions, vertical-coordinate reflection identity, and the unique
upper-half-plane-preserving whitening transformation.

## Main declarations

* `upperHalfPlane2D`, `openUpperHalfPlane2D`, `posAxis`, `negAxis`: the closed and open upper
  half-planes $\mathbb{H}_+ = \mathbb{R} \times \mathbb{R}_+$ and boundary half-axes.
* `HalfPlaneRBMParams`, `reflVecPos`, `reflVecNeg`, `driftVec`: covariance, reflection, and drift
  parameters of the reflected Brownian motion in $\mathbb{H}_+$.
* `vertical_coord_reflection_identity`: vertical coordinate dynamics as a one-dimensional
  reflected Brownian motion with drift $\mu_2$ and total boundary local time $\ell_+ + \ell_-$.
* `deltaPos`, `deltaNeg`, `vwAlpha`: reflection angles $\delta_\pm \in (0, \pi)$ and the
  Varadhan--Williams parameter $\alpha = (\arctan r_- - \arctan r_+)/\pi \in (-1, 1)$.
* `IsRecurrent`, `exists_recurrent_drift_iff`: positive recurrence condition
  $\mu_2 < 0$ and $r_+ < \mu_1 / \mu_2 < r_-$, equivalence with $\alpha \in (0, 1)$ for
  existence of a recurrent drift, and strict sign bounds on $r_+ \mu_2 - \mu_1$ and
  $\mu_1 - r_- \mu_2$.
* `whiteningMatrix`, `whiteningApply`, `whiteningMatrix_mul_sigma_mul_transpose`,
  `whiteningMatrix_unique`, `whitening_pushforward_density`: existence, uniqueness, parameter
  transformation, and density pushforward formula for the upper-half-plane whitening map.

## Source correspondence

Corresponds to `main.tex` (Section 1):

* Equation (1) (lines 63--68): `HalfPlaneRBMParams`, `upperHalfPlane2D`, `reflVecPos`, `reflVecNeg`.
* Remark 1.1 (lines 72--78): `vertical_coord_reflection_identity`.
* Equations (3)--(4) (lines 81--89): `deltaPos`, `deltaNeg`, `vwAlpha`,
  `vwAlpha_eq_angles`, `vwAlpha_mem_Ioo`.
* Equations (5)--(6) (lines 103--109): `IsRecurrent`, `IsRecurrent.vwAlpha_mem_Ioo`,
  `exists_recurrent_drift_iff`.
* Proposition 1.3 (lines 119--130): `whiteningMatrix`, `whiteningApply`,
  `whiteningMatrix_mul_sigma_mul_transpose`, `whiteningMatrix_unique`,
  `whitening_pushforward_density`.

## Formalization Notes

In Proposition 1.3 (`main.tex`, lines 121--124), the $(2,2)$ entry inside the
displayed whitening matrix $T$ was printed as $\det\Sigma$ rather than $\sqrt{\det\Sigma}$,
whereas the pushforward density formula on line 124 uses the second coordinate
$v / \sqrt{\sigma_{22}}$ and Jacobian $(\det\Sigma)^{-1/2}$ corresponding to
$\sqrt{\det\Sigma}$ in the $(2,2)$ entry. Both the repaired matrix `whiteningMatrix` and a
concrete counterexample `printedWhiteningMatrix_two_mul_one_ne` for the printed formula are
formalized here; see `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_27951

open MeasureTheory Set
open scoped Matrix Real ENNReal

/-! ### 1. Domains and Model Parameters -/

section DomainsAndParams

/-- The closed upper half-plane $\mathbb{H}_+ = \{(u, v) \in \mathbb{R}^2 : v \ge 0\}$. -/
@[expose] def upperHalfPlane2D : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 ≤ p.2}

/-- The open upper half-plane $\{(u, v) \in \mathbb{R}^2 : v > 0\}$. -/
@[expose] def openUpperHalfPlane2D : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.2}

/-- The nonnegative horizontal half-axis $\mathbb{R}_+ = [0, \infty)$. -/
@[expose] def posAxis : Set ℝ := Ici (0 : ℝ)

/-- The nonpositive horizontal half-axis $\mathbb{R}_- = (-\infty, 0]$. -/
@[expose] def negAxis : Set ℝ := Iic (0 : ℝ)

lemma posAxis_def : posAxis = Ici (0 : ℝ) := rfl

lemma negAxis_def : negAxis = Iic (0 : ℝ) := rfl

@[simp]
lemma mem_upperHalfPlane2D_iff {p : ℝ × ℝ} : p ∈ upperHalfPlane2D ↔ 0 ≤ p.2 := Iff.rfl

@[simp]
lemma mem_openUpperHalfPlane2D_iff {p : ℝ × ℝ} : p ∈ openUpperHalfPlane2D ↔ 0 < p.2 := Iff.rfl

/-- Parameters $(\Sigma, R_+, R_-, \mu)$ of a reflected Brownian motion in the upper half-plane,
where $R_\pm = (r_\pm, 1)^\intercal$ and $\mu = (\mu_1, \mu_2)^\intercal$. -/
@[ext]
structure HalfPlaneRBMParams where
  /-- Non-singular $2 \times 2$ covariance matrix $\Sigma$. -/
  sigma : Matrix (Fin 2) (Fin 2) ℝ
  /-- Horizontal reflection slope $r_+$ on $\mathbb{R}_+ \times \{0\}$. -/
  rPos : ℝ
  /-- Horizontal reflection slope $r_-$ on $\mathbb{R}_- \times \{0\}$. -/
  rNeg : ℝ
  /-- First (horizontal) drift component $\mu_1$. -/
  mu1 : ℝ
  /-- Second (vertical) drift component $\mu_2$. -/
  mu2 : ℝ

/-- Right-boundary reflection vector $R_+ = (r_+, 1)^\intercal$. -/
@[expose] def reflVecPos (rPos : ℝ) : Fin 2 → ℝ := ![rPos, 1]

/-- Left-boundary reflection vector $R_- = (r_-, 1)^\intercal$. -/
@[expose] def reflVecNeg (rNeg : ℝ) : Fin 2 → ℝ := ![rNeg, 1]

/-- Drift vector $\mu = (\mu_1, \mu_2)^\intercal$. -/
@[expose] def driftVec (mu1 mu2 : ℝ) : Fin 2 → ℝ := ![mu1, mu2]

@[simp] lemma reflVecPos_zero (rPos : ℝ) : reflVecPos rPos 0 = rPos := rfl
@[simp] lemma reflVecPos_one (rPos : ℝ) : reflVecPos rPos 1 = 1 := rfl
@[simp] lemma reflVecNeg_zero (rNeg : ℝ) : reflVecNeg rNeg 0 = rNeg := rfl
@[simp] lemma reflVecNeg_one (rNeg : ℝ) : reflVecNeg rNeg 1 = 1 := rfl
@[simp] lemma driftVec_zero (mu1 mu2 : ℝ) : driftVec mu1 mu2 0 = mu1 := rfl
@[simp] lemma driftVec_one (mu1 mu2 : ℝ) : driftVec mu1 mu2 1 = mu2 := rfl

/-- Remark 1.1: for a two-dimensional reflected trajectory
$Z_t = Z_0 + W_t + \mu t + R_+ \ell_+(t) + R_- \ell_-(t)$ with $R_\pm = (r_\pm, 1)^\intercal$,
the vertical coordinate evolves as a one-dimensional reflected process with drift $\mu_2$ and
combined boundary regulator $\ell_+(t) + \ell_-(t)$. -/
theorem vertical_coord_reflection_identity (Z Z₀ W : ℝ → Fin 2 → ℝ) (lPos lNeg : ℝ → ℝ)
    (rPos rNeg mu1 mu2 t : ℝ)
    (hZ : Z t = Z₀ t + W t + t • driftVec mu1 mu2 +
      lPos t • reflVecPos rPos + lNeg t • reflVecNeg rNeg) :
    Z t 1 = Z₀ t 1 + W t 1 + mu2 * t + (lPos t + lNeg t) := by
  have h1 := congrFun hZ 1
  simp only [Pi.add_apply, Pi.smul_apply, driftVec_one, reflVecPos_one, reflVecNeg_one,
    smul_eq_mul, mul_one] at h1
  linarith

end DomainsAndParams

/-! ### 2. Reflection Angles, Varadhan--Williams Parameter, and Recurrence -/

section AnglesAndRecurrence

/-- Angle $\delta_+ = \frac{\pi}{2} - \arctan(r_+) \in (0, \pi)$ between the positive horizontal
axis and the reflection vector $R_+ = (r_+, 1)^\intercal$. -/
@[expose] def deltaPos (rPos : ℝ) : ℝ := Real.pi / 2 - Real.arctan rPos

/-- Angle $\delta_- = \frac{\pi}{2} + \arctan(r_-) \in (0, \pi)$ between the negative horizontal
axis and the reflection vector $R_- = (r_-, 1)^\intercal$. -/
@[expose] def deltaNeg (rNeg : ℝ) : ℝ := Real.pi / 2 + Real.arctan rNeg

/-- The Varadhan--Williams parameter
$\alpha = \frac{\arctan(r_-) - \arctan(r_+)}{\pi} = \frac{\delta_+ + \delta_- - \pi}{\pi}$. -/
@[expose] def vwAlpha (rPos rNeg : ℝ) : ℝ := (Real.arctan rNeg - Real.arctan rPos) / Real.pi

lemma deltaPos_def (rPos : ℝ) : deltaPos rPos = Real.pi / 2 - Real.arctan rPos := rfl

lemma deltaNeg_def (rNeg : ℝ) : deltaNeg rNeg = Real.pi / 2 + Real.arctan rNeg := rfl

lemma vwAlpha_def (rPos rNeg : ℝ) :
    vwAlpha rPos rNeg = (Real.arctan rNeg - Real.arctan rPos) / Real.pi := rfl

/-- The angle $\delta_+$ lies strictly in $(0, \pi)$. -/
theorem deltaPos_mem_Ioo (rPos : ℝ) : deltaPos rPos ∈ Ioo 0 Real.pi := by
  have h1 := Real.neg_pi_div_two_lt_arctan rPos
  have h2 := Real.arctan_lt_pi_div_two rPos
  refine ⟨by linarith [deltaPos_def rPos], by linarith [deltaPos_def rPos]⟩

/-- The angle $\delta_-$ lies strictly in $(0, \pi)$. -/
theorem deltaNeg_mem_Ioo (rNeg : ℝ) : deltaNeg rNeg ∈ Ioo 0 Real.pi := by
  have h1 := Real.neg_pi_div_two_lt_arctan rNeg
  have h2 := Real.arctan_lt_pi_div_two rNeg
  refine ⟨by linarith [deltaNeg_def rNeg], by linarith [deltaNeg_def rNeg]⟩

/-- Angle representation $\alpha = (\delta_+ + \delta_- - \pi)/\pi$. -/
theorem vwAlpha_eq_angles (rPos rNeg : ℝ) :
    vwAlpha rPos rNeg = (deltaPos rPos + deltaNeg rNeg - Real.pi) / Real.pi := by
  simp only [vwAlpha_def, deltaPos_def, deltaNeg_def]
  ring

/-- For any reflection slopes $r_+, r_- \in \mathbb{R}$, $\alpha \in (-1, 1)$. -/
theorem vwAlpha_mem_Ioo (rPos rNeg : ℝ) : vwAlpha rPos rNeg ∈ Ioo (-1) 1 := by
  have h1 := Real.neg_pi_div_two_lt_arctan rPos
  have h2 := Real.arctan_lt_pi_div_two rPos
  have h3 := Real.neg_pi_div_two_lt_arctan rNeg
  have h4 := Real.arctan_lt_pi_div_two rNeg
  rw [vwAlpha_def, mem_Ioo]
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ Real.pi_pos]; linarith
  · rw [div_lt_iff₀ Real.pi_pos]; linarith

/-- $\alpha > 0$ if and only if $r_+ < r_-$. -/
theorem vwAlpha_pos_iff (rPos rNeg : ℝ) : 0 < vwAlpha rPos rNeg ↔ rPos < rNeg := by
  rw [vwAlpha_def, div_pos_iff_of_pos_right Real.pi_pos, sub_pos]
  exact Real.arctan_lt_arctan_iff

/-- Exact sine identity $\sin(\delta_+) = (1 + r_+^2)^{-1/2}$. -/
theorem sin_deltaPos (rPos : ℝ) :
    Real.sin (deltaPos rPos) = (Real.sqrt (1 + rPos ^ 2))⁻¹ := by
  rw [deltaPos_def, Real.sin_pi_div_two_sub, Real.cos_arctan, one_div]

/-- Exact cosine identity $\cos(\delta_+) = r_+ (1 + r_+^2)^{-1/2}$. -/
theorem cos_deltaPos (rPos : ℝ) :
    Real.cos (deltaPos rPos) = rPos * (Real.sqrt (1 + rPos ^ 2))⁻¹ := by
  rw [deltaPos_def, Real.cos_pi_div_two_sub, Real.sin_arctan, div_eq_mul_inv]

/-- Exact sine identity $\sin(\delta_-) = (1 + r_-^2)^{-1/2}$. -/
theorem sin_deltaNeg (rNeg : ℝ) :
    Real.sin (deltaNeg rNeg) = (Real.sqrt (1 + rNeg ^ 2))⁻¹ := by
  rw [deltaNeg_def, add_comm, Real.sin_add_pi_div_two, Real.cos_arctan, one_div]

/-- Exact cosine identity $\cos(\delta_-) = -r_- (1 + r_-^2)^{-1/2}$. -/
theorem cos_deltaNeg (rNeg : ℝ) :
    Real.cos (deltaNeg rNeg) = -rNeg * (Real.sqrt (1 + rNeg ^ 2))⁻¹ := by
  rw [deltaNeg_def, add_comm, Real.cos_add_pi_div_two, Real.sin_arctan]
  ring

/-- Positive recurrence condition:
$\mu_2 < 0$ and $r_+ < \mu_1 / \mu_2 < r_-$. -/
@[expose] def IsRecurrent (rPos rNeg mu1 mu2 : ℝ) : Prop :=
  mu2 < 0 ∧ rPos < mu1 / mu2 ∧ mu1 / mu2 < rNeg

theorem IsRecurrent_iff (rPos rNeg mu1 mu2 : ℝ) :
    IsRecurrent rPos rNeg mu1 mu2 ↔ mu2 < 0 ∧ rPos < mu1 / mu2 ∧ mu1 / mu2 < rNeg := Iff.rfl

lemma IsRecurrent.mu2_neg {rPos rNeg mu1 mu2 : ℝ} (h : IsRecurrent rPos rNeg mu1 mu2) :
    mu2 < 0 := h.1

lemma IsRecurrent.rPos_lt_ratio {rPos rNeg mu1 mu2 : ℝ} (h : IsRecurrent rPos rNeg mu1 mu2) :
    rPos < mu1 / mu2 := h.2.1

lemma IsRecurrent.ratio_lt_rNeg {rPos rNeg mu1 mu2 : ℝ} (h : IsRecurrent rPos rNeg mu1 mu2) :
    mu1 / mu2 < rNeg := h.2.2

/-- Positive recurrence forces $r_+ < r_-$. -/
theorem IsRecurrent.rPos_lt_rNeg {rPos rNeg mu1 mu2 : ℝ} (h : IsRecurrent rPos rNeg mu1 mu2) :
    rPos < rNeg := lt_trans h.2.1 h.2.2

/-- Positive recurrence forces $\alpha \in (0, 1)$. -/
theorem IsRecurrent.vwAlpha_mem_Ioo {rPos rNeg mu1 mu2 : ℝ} (h : IsRecurrent rPos rNeg mu1 mu2) :
    vwAlpha rPos rNeg ∈ Ioo 0 1 :=
  ⟨(vwAlpha_pos_iff rPos rNeg).mpr h.rPos_lt_rNeg,
    (_root_.Papers.arxiv_2604_27951.vwAlpha_mem_Ioo rPos rNeg).2⟩

/-- Under positive recurrence, $r_+ \mu_2 - \mu_1 > 0$. -/
theorem IsRecurrent.rPos_mul_mu2_sub_mu1_pos {rPos rNeg mu1 mu2 : ℝ}
    (h : IsRecurrent rPos rNeg mu1 mu2) :
    0 < rPos * mu2 - mu1 := by
  have h1 : mu1 < rPos * mu2 := (lt_div_iff_of_neg h.1).mp h.2.1
  linarith

/-- Under positive recurrence, $\mu_1 - r_- \mu_2 > 0$. -/
theorem IsRecurrent.mu1_sub_rNeg_mul_mu2_pos {rPos rNeg mu1 mu2 : ℝ}
    (h : IsRecurrent rPos rNeg mu1 mu2) :
    0 < mu1 - rNeg * mu2 := by
  have h1 : rNeg * mu2 < mu1 := (div_lt_iff_of_neg h.1).mp h.2.2
  linarith

/-- Equivalence: for fixed reflection slopes $r_+, r_- \in \mathbb{R}$,
there exists a drift $\mu = (\mu_1, \mu_2)$ making the process positively recurrent if and only
if $\alpha \in (0, 1)$. -/
theorem exists_recurrent_drift_iff (rPos rNeg : ℝ) :
    (∃ mu1 mu2 : ℝ, IsRecurrent rPos rNeg mu1 mu2) ↔ vwAlpha rPos rNeg ∈ Ioo 0 1 := by
  refine ⟨fun ⟨mu1, mu2, h⟩ ↦ h.vwAlpha_mem_Ioo, fun hα ↦ ?_⟩
  have hr : rPos < rNeg := (vwAlpha_pos_iff rPos rNeg).mp hα.1
  refine ⟨-((rPos + rNeg) / 2), -1, by norm_num, ?_, ?_⟩
  · rw [div_neg, div_one, neg_neg]; linarith
  · rw [div_neg, div_one, neg_neg]; linarith

end AnglesAndRecurrence

/-! ### 3. Whitening Transformation (Proposition 1.3) -/

section Whitening

/-- Determinant of a $2 \times 2$ real matrix written explicitly in coordinates. -/
private lemma det_fin_two_real (A : Matrix (Fin 2) (Fin 2) ℝ) :
    A.det = A 0 0 * A 1 1 - A 0 1 * A 1 0 :=
  Matrix.det_fin_two A

/-- Positivity of the diagonal entries and determinant of a $2 \times 2$ positive definite real
matrix $\Sigma$. -/
lemma posDef_fin_two_props {Sigma : Matrix (Fin 2) (Fin 2) ℝ} (hSigma : Sigma.PosDef) :
    0 < Sigma 0 0 ∧ 0 < Sigma 1 1 ∧ 0 < Sigma.det ∧ Sigma 1 0 = Sigma 0 1 := by
  have h00 : 0 < Sigma 0 0 := by
    simpa using hSigma.2 (x := Finsupp.single 0 1) (Finsupp.single_ne_zero.mpr one_ne_zero)
  have h11 : 0 < Sigma 1 1 := by
    simpa using hSigma.2 (x := Finsupp.single 1 1) (Finsupp.single_ne_zero.mpr one_ne_zero)
  have hsym : Sigma 1 0 = Sigma 0 1 := by
    have := congrFun (congrFun hSigma.1 1) 0
    simpa using this.symm
  have hdet : 0 < Sigma.det := by
    let x : Fin 2 →₀ ℝ := Finsupp.single 0 (Sigma 1 1) + Finsupp.single 1 (-Sigma 0 1)
    have hx_ne : x ≠ 0 := by
      intro hx
      have hx0 : x 0 = 0 := by simp [hx]
      simp [x] at hx0
      linarith
    have hq := hSigma.2 (x := x) hx_ne
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_two,
      Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_two,
      Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_two] at hq
    simp only [star_trivial, x, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide),
      Finsupp.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide), add_zero, zero_add] at hq
    rw [det_fin_two_real, hsym]
    rw [hsym] at hq
    have hq' : Sigma 1 1 * (Sigma 0 0 * Sigma 1 1 - Sigma 0 1 ^ 2) > 0 := by linarith
    have hsq : Sigma 0 1 * Sigma 0 1 = Sigma 0 1 ^ 2 := (sq _).symm
    rw [hsq]
    exact pos_of_mul_pos_right hq' h11.le
  exact ⟨h00, h11, hdet, hsym⟩

/-- The unique orientation-preserving upper-half-plane-preserving whitening matrix
$$T(\Sigma) = \frac{1}{\sqrt{\sigma_{22}\det\Sigma}}
\begin{pmatrix} \sigma_{22} & -\sigma_{12} \\ 0 & \sqrt{\det\Sigma} \end{pmatrix}$$
satisfying $T \Sigma T^\intercal = I_2$. -/
@[expose] def whiteningMatrix (Sigma : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (Real.sqrt (Sigma 1 1 * Sigma.det))⁻¹ • !![Sigma 1 1, -Sigma 0 1; 0, Real.sqrt Sigma.det]

/-- The matrix formula printed in Proposition 1.3 (`main.tex`, line 121) with
$\det\Sigma$ instead of $\sqrt{\det\Sigma}$ in the $(2,2)$ entry. -/
@[expose] def printedWhiteningMatrix (Sigma : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  (Real.sqrt (Sigma 1 1 * Sigma.det))⁻¹ • !![Sigma 1 1, -Sigma 0 1; 0, Sigma.det]

/-- Counterexample showing that the literal matrix printed on line 121 of `main.tex` does not
satisfy $T \Sigma T^\intercal = I_2$ when $\det\Sigma \ne 1$ (here $\Sigma = 2 I_2$,
$\det\Sigma = 4$). -/
theorem printedWhiteningMatrix_two_mul_one_ne :
    let Sigma : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 0, 2]
    printedWhiteningMatrix Sigma * Sigma * (printedWhiteningMatrix Sigma)ᵀ ≠ 1 := by
  intro Sigma h
  have h11 := congrFun (congrFun h 1) 1
  have hdet : Sigma.det = 4 := by norm_num [Sigma, Matrix.det_fin_two]
  simp only [printedWhiteningMatrix, hdet, Sigma, Matrix.smul_mul,
    Matrix.transpose_smul, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.transpose_apply, smul_eq_mul] at h11
  norm_num at h11
  have hsq_pos : 0 < Real.sqrt 8 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2 : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  field_simp [hsq_pos.ne'] at h11
  linarith

@[simp]
theorem whiteningMatrix_zero_zero (Sigma : Matrix (Fin 2) (Fin 2) ℝ) :
    whiteningMatrix Sigma 0 0 = (Real.sqrt (Sigma 1 1 * Sigma.det))⁻¹ * Sigma 1 1 := by
  simp [whiteningMatrix]

@[simp]
theorem whiteningMatrix_zero_one (Sigma : Matrix (Fin 2) (Fin 2) ℝ) :
    whiteningMatrix Sigma 0 1 = (Real.sqrt (Sigma 1 1 * Sigma.det))⁻¹ * (-Sigma 0 1) := by
  simp [whiteningMatrix]

@[simp]
theorem whiteningMatrix_one_zero (Sigma : Matrix (Fin 2) (Fin 2) ℝ) :
    whiteningMatrix Sigma 1 0 = 0 := by
  simp [whiteningMatrix]

@[simp]
theorem whiteningMatrix_one_one (Sigma : Matrix (Fin 2) (Fin 2) ℝ) :
    whiteningMatrix Sigma 1 1 = (Real.sqrt (Sigma 1 1 * Sigma.det))⁻¹ * Real.sqrt Sigma.det := by
  simp [whiteningMatrix]

/-- Proposition 1.3 (whitening identity):
$T(\Sigma) \Sigma T(\Sigma)^\intercal = I_2$. -/
theorem whiteningMatrix_mul_sigma_mul_transpose {Sigma : Matrix (Fin 2) (Fin 2) ℝ}
    (hSigma : Sigma.PosDef) :
    whiteningMatrix Sigma * Sigma * (whiteningMatrix Sigma)ᵀ = 1 := by
  obtain ⟨_, h22, hdet, hsym⟩ := posDef_fin_two_props hSigma
  have hprod_pos : 0 < Sigma 1 1 * Sigma.det := mul_pos h22 hdet
  have hsq_prod : Real.sqrt (Sigma 1 1 * Sigma.det) ^ 2 = Sigma 1 1 * Sigma.det :=
    Real.sq_sqrt hprod_pos.le
  have hsq_det : Real.sqrt Sigma.det ^ 2 = Sigma.det := Real.sq_sqrt hdet.le
  have hdet_eq : Sigma 0 0 * Sigma 1 1 - Sigma 0 1 ^ 2 = Sigma.det := by
    rw [det_fin_two_real, hsym]; ring
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
      Matrix.one_apply, ite_true, whiteningMatrix_zero_zero, whiteningMatrix_zero_one, hsym]
    field_simp [(Real.sqrt_pos.mpr hprod_pos).ne']
    nlinarith
  · simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.transpose_apply, Matrix.one_apply, ite_eq_right (show (0 : Fin 2) ≠ 1 by decide),
      whiteningMatrix_zero_zero, whiteningMatrix_zero_one, whiteningMatrix_one_zero,
      whiteningMatrix_one_one, hsym]
    field_simp [(Real.sqrt_pos.mpr hprod_pos).ne']
    nlinarith
  · simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.transpose_apply, Matrix.one_apply, ite_eq_right (show (1 : Fin 2) ≠ 0 by decide),
      whiteningMatrix_zero_zero, whiteningMatrix_zero_one, whiteningMatrix_one_zero,
      whiteningMatrix_one_one, hsym]
    field_simp [(Real.sqrt_pos.mpr hprod_pos).ne']
    nlinarith
  · simp only [Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
      Matrix.one_apply, ite_true, whiteningMatrix_one_zero, whiteningMatrix_one_one, hsym]
    field_simp [(Real.sqrt_pos.mpr hprod_pos).ne']
    nlinarith

/-- Determinant of the whitening matrix: $\det T(\Sigma) = (\det\Sigma)^{-1/2} > 0$. -/
theorem det_whiteningMatrix {Sigma : Matrix (Fin 2) (Fin 2) ℝ} (hSigma : Sigma.PosDef) :
    (whiteningMatrix Sigma).det = (Real.sqrt Sigma.det)⁻¹ ∧ 0 < (whiteningMatrix Sigma).det := by
  obtain ⟨_, h22, hdet, _⟩ := posDef_fin_two_props hSigma
  have hprod_pos : 0 < Sigma 1 1 * Sigma.det := mul_pos h22 hdet
  have hdet_formula : (whiteningMatrix Sigma).det = (Real.sqrt Sigma.det)⁻¹ := by
    rw [det_fin_two_real, whiteningMatrix_zero_zero, whiteningMatrix_zero_one,
      whiteningMatrix_one_zero, whiteningMatrix_one_one, Real.sqrt_mul h22.le]
    have hsq22 : Real.sqrt (Sigma 1 1) ^ 2 = Sigma 1 1 := Real.sq_sqrt h22.le
    field_simp [(Real.sqrt_pos.mpr h22).ne', (Real.sqrt_pos.mpr hdet).ne']
    nlinarith
  exact ⟨hdet_formula, hdet_formula ▸ inv_pos.mpr (Real.sqrt_pos.mpr hdet)⟩

/-- Planar linear map $(u, v) \mapsto T(\Sigma)(u, v)^\intercal$ associated with the whitening
matrix. -/
@[expose] def whiteningApply (Sigma : Matrix (Fin 2) (Fin 2) ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (whiteningMatrix Sigma 0 0 * p.1 + whiteningMatrix Sigma 0 1 * p.2,
   whiteningMatrix Sigma 1 0 * p.1 + whiteningMatrix Sigma 1 1 * p.2)

/-- Explicit coordinate formula for `whiteningApply`:
$(u, v) \mapsto \left(\frac{\sigma_{22} u - \sigma_{12} v}{\sqrt{\sigma_{22}\det\Sigma}},
\frac{v}{\sqrt{\sigma_{22}}}\right)$. -/
theorem whiteningApply_eq {Sigma : Matrix (Fin 2) (Fin 2) ℝ} (hSigma : Sigma.PosDef) (u v : ℝ) :
    whiteningApply Sigma (u, v) =
      ((Sigma 1 1 * u - Sigma 0 1 * v) / Real.sqrt (Sigma 1 1 * Sigma.det),
        v / Real.sqrt (Sigma 1 1)) := by
  obtain ⟨_, h22, hdet, _⟩ := posDef_fin_two_props hSigma
  simp only [whiteningApply, whiteningMatrix_zero_zero, whiteningMatrix_zero_one,
    whiteningMatrix_one_zero, whiteningMatrix_one_one, zero_mul, zero_add]
  ext
  · ring
  · rw [Real.sqrt_mul h22.le]
    field_simp [(Real.sqrt_pos.mpr h22).ne', (Real.sqrt_pos.mpr hdet).ne']

/-- The whitening transformation maps $\mathbb{H}_+$ onto $\mathbb{H}_+$. -/
theorem whiteningApply_mem_upperHalfPlane2D_iff {Sigma : Matrix (Fin 2) (Fin 2) ℝ}
    (hSigma : Sigma.PosDef) (p : ℝ × ℝ) :
    whiteningApply Sigma p ∈ upperHalfPlane2D ↔ p ∈ upperHalfPlane2D := by
  obtain ⟨_, h22, _, _⟩ := posDef_fin_two_props hSigma
  rcases p with ⟨u, v⟩
  rw [whiteningApply_eq hSigma u v, mem_upperHalfPlane2D_iff, mem_upperHalfPlane2D_iff]
  exact div_nonneg_iff.trans (by
    have hsq : 0 < Real.sqrt (Sigma 1 1) := Real.sqrt_pos.mpr h22
    constructor
    · rintro (⟨hv, _⟩ | ⟨_, hneg⟩)
      · exact hv
      · linarith
    · intro hv
      exact Or.inl ⟨hv, hsq.le⟩)

/-- Proposition 1.3 (uniqueness): $T(\Sigma)$ is the unique $2 \times 2$ real matrix
$S$ satisfying $S \Sigma S^\intercal = I_2$, $\det S > 0$, and $S(\mathbb{H}_+) = \mathbb{H}_+$. -/
theorem whiteningMatrix_unique {Sigma S : Matrix (Fin 2) (Fin 2) ℝ} (hSigma : Sigma.PosDef)
    (hS_white : S * Sigma * Sᵀ = 1) (hS_det : 0 < S.det)
    (hS_half : ∀ u v : ℝ, 0 ≤ v ↔ 0 ≤ S 1 0 * u + S 1 1 * v) :
    S = whiteningMatrix Sigma := by
  obtain ⟨_, h22, hdet, hsym⟩ := posDef_fin_two_props hSigma
  have hS10 : S 1 0 = 0 := by
    by_contra hne
    have h1 := (hS_half (-((S 1 1 + 1) / S 1 0)) 1).mp zero_le_one
    have h2 : S 1 0 * (-((S 1 1 + 1) / S 1 0)) + S 1 1 * 1 = -1 := by
      field_simp [hne]; ring
    linarith
  have hS11_pos : 0 < S 1 1 := by
    have h1 : 0 ≤ S 1 1 := by simpa [hS10] using (hS_half 0 1).mp zero_le_one
    have hne : S 1 1 ≠ 0 := by
      intro h0
      rw [det_fin_two_real, h0, hS10] at hS_det
      simp at hS_det
    exact lt_of_le_of_ne h1 hne.symm
  have hS00_pos : 0 < S 0 0 := by
    rw [det_fin_two_real, hS10] at hS_det
    simp only [mul_zero, sub_zero] at hS_det
    exact pos_of_mul_pos_left hS_det hS11_pos.le
  have e11 := congrFun (congrFun hS_white 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.one_apply_eq,
    hS10, zero_mul, zero_add] at e11
  have hS11_eq : S 1 1 = (Real.sqrt (Sigma 1 1))⁻¹ := by
    have hsq : S 1 1 ^ 2 = (Sigma 1 1)⁻¹ := by
      rw [← one_div, eq_div_iff h22.ne']; linarith
    have hpos : 0 < (Real.sqrt (Sigma 1 1))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr h22)
    have hsq2 : ((Real.sqrt (Sigma 1 1))⁻¹) ^ 2 = (Sigma 1 1)⁻¹ := by
      rw [inv_pow, Real.sq_sqrt h22.le]
    nlinarith
  have e01 := congrFun (congrFun hS_white 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.one_apply_ne
    (show (0 : Fin 2) ≠ 1 by decide), hS10, mul_zero, zero_add, hsym] at e01
  have hS01_eq : S 0 1 = -(S 0 0 * Sigma 0 1 / Sigma 1 1) := by
    have h1 : (S 0 0 * Sigma 0 1 + S 0 1 * Sigma 1 1) * S 1 1 = 0 := e01
    have h2 : S 0 0 * Sigma 0 1 + S 0 1 * Sigma 1 1 = 0 :=
      (mul_eq_zero.mp h1).resolve_right hS11_pos.ne'
    field_simp [h22.ne']
    linarith
  have e00 := congrFun (congrFun hS_white 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.one_apply_eq,
    hsym] at e00
  have hS00_sq : S 0 0 ^ 2 * Sigma.det = Sigma 1 1 := by
    rw [hS01_eq] at e00
    rw [det_fin_two_real, hsym]
    field_simp [h22.ne'] at e00 ⊢
    nlinarith
  have hprod_pos : 0 < Sigma 1 1 * Sigma.det := mul_pos h22 hdet
  have hS00_eq : S 0 0 = Sigma 1 1 / Real.sqrt (Sigma 1 1 * Sigma.det) := by
    have htarget_pos : 0 < Sigma 1 1 / Real.sqrt (Sigma 1 1 * Sigma.det) :=
      div_pos h22 (Real.sqrt_pos.mpr hprod_pos)
    have hsq_t : (Sigma 1 1 / Real.sqrt (Sigma 1 1 * Sigma.det)) ^ 2 * Sigma.det = Sigma 1 1 := by
      rw [div_pow, Real.sq_sqrt hprod_pos.le]
      field_simp [h22.ne', hdet.ne']
    have hdiff : (S 0 0 - Sigma 1 1 / Real.sqrt (Sigma 1 1 * Sigma.det)) *
        (S 0 0 + Sigma 1 1 / Real.sqrt (Sigma 1 1 * Sigma.det)) = 0 := by
      apply mul_left_cancel₀ hdet.ne'
      linear_combination hS00_sq - hsq_t
    linarith [(mul_eq_zero.mp hdiff).resolve_right (by linarith)]
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, whiteningMatrix_zero_zero, hS00_eq, div_eq_mul_inv, mul_comm]
  · simp only [Fin.zero_eta, Fin.mk_one, whiteningMatrix_zero_one, hS01_eq, hS00_eq]
    field_simp [h22.ne', (Real.sqrt_pos.mpr hprod_pos).ne']
  · simp only [Fin.zero_eta, Fin.mk_one, whiteningMatrix_one_zero, hS10]
  · simp only [Fin.mk_one, whiteningMatrix_one_one, hS11_eq, Real.sqrt_mul h22.le]
    have hsq22 : Real.sqrt (Sigma 1 1) ^ 2 = Sigma 1 1 := Real.sq_sqrt h22.le
    field_simp [(Real.sqrt_pos.mpr h22).ne', (Real.sqrt_pos.mpr hdet).ne']

/-- Transformed reflection slope
$\widetilde{r} = \frac{\sigma_{22} r - \sigma_{12}}{\sqrt{\det\Sigma}}$ under $T(\Sigma)$. -/
@[expose] def whitenedReflSlope (Sigma : Matrix (Fin 2) (Fin 2) ℝ) (r : ℝ) : ℝ :=
  (Sigma 1 1 * r - Sigma 0 1) / Real.sqrt Sigma.det

/-- Transformation of a reflection vector $R = (r, 1)^\intercal$ under $T(\Sigma)$:
$T(\Sigma) R = \frac{1}{\sqrt{\sigma_{22}}} (\widetilde{r}, 1)^\intercal$. -/
theorem whiteningMatrix_mulVec_refl {Sigma : Matrix (Fin 2) (Fin 2) ℝ} (hSigma : Sigma.PosDef)
    (r : ℝ) :
    whiteningMatrix Sigma *ᵥ ![r, 1] =
      (Real.sqrt (Sigma 1 1))⁻¹ • ![whitenedReflSlope Sigma r, 1] := by
  obtain ⟨_, h22, hdet, _⟩ := posDef_fin_two_props hSigma
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one, Pi.smul_apply, smul_eq_mul, whitenedReflSlope]
    have h0 := congrArg Prod.fst (whiteningApply_eq hSigma r 1)
    simp only [whiteningApply, mul_one] at h0
    rw [h0, Real.sqrt_mul h22.le]
    field_simp [(Real.sqrt_pos.mpr h22).ne', (Real.sqrt_pos.mpr hdet).ne']
  · simp only [Fin.mk_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one, Pi.smul_apply, smul_eq_mul]
    have h1 := congrArg Prod.snd (whiteningApply_eq hSigma r 1)
    simp only [whiteningApply, mul_one] at h1
    rw [h1]
    field_simp [(Real.sqrt_pos.mpr h22).ne']

/-- The whitening transformation preserves the positive recurrence condition. -/
theorem IsRecurrent.whitening {Sigma : Matrix (Fin 2) (Fin 2) ℝ} (hSigma : Sigma.PosDef)
    {rPos rNeg mu1 mu2 : ℝ} (hrec : IsRecurrent rPos rNeg mu1 mu2) :
    let muTilde := whiteningMatrix Sigma *ᵥ ![mu1, mu2]
    IsRecurrent (whitenedReflSlope Sigma rPos) (whitenedReflSlope Sigma rNeg)
      (muTilde 0) (muTilde 1) := by
  obtain ⟨_, h22, hdet, _⟩ := posDef_fin_two_props hSigma
  intro muTilde
  have hmu0 : muTilde 0 =
      (Sigma 1 1 * mu1 - Sigma 0 1 * mu2) / Real.sqrt (Sigma 1 1 * Sigma.det) := by
    have := congrArg Prod.fst (whiteningApply_eq hSigma mu1 mu2)
    simpa [muTilde, whiteningApply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  have hmu1 : muTilde 1 = mu2 / Real.sqrt (Sigma 1 1) := by
    have := congrArg Prod.snd (whiteningApply_eq hSigma mu1 mu2)
    simpa [muTilde, whiteningApply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  have hsq22 : 0 < Real.sqrt (Sigma 1 1) := Real.sqrt_pos.mpr h22
  have hsqdet : 0 < Real.sqrt Sigma.det := Real.sqrt_pos.mpr hdet
  have hmu1_neg : muTilde 1 < 0 := by rw [hmu1]; exact div_neg_of_neg_of_pos hrec.1 hsq22
  have hratio : muTilde 0 / muTilde 1 =
      (Sigma 1 1 * (mu1 / mu2) - Sigma 0 1) / Real.sqrt Sigma.det := by
    rw [hmu0, hmu1, Real.sqrt_mul h22.le]
    field_simp [hsq22.ne', hsqdet.ne', hrec.1.ne]
  refine ⟨hmu1_neg, ?_, ?_⟩
  · rw [hratio, whitenedReflSlope]
    exact div_lt_div_of_pos_right (sub_lt_sub_right (mul_lt_mul_of_pos_left hrec.2.1 h22) _) hsqdet
  · rw [hratio, whitenedReflSlope]
    exact div_lt_div_of_pos_right (sub_lt_sub_right (mul_lt_mul_of_pos_left hrec.2.2 h22) _) hsqdet

/-- Linear equivalence on `ℝ × ℝ` induced by `whiteningApply Sigma`. -/
def whiteningLinearEquiv {Sigma : Matrix (Fin 2) (Fin 2) ℝ} (hSigma : Sigma.PosDef) :
    (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) :=
  LinearEquiv.ofBijective
    { toFun := whiteningApply Sigma
      map_add' := fun p q ↦ by
        simp only [whiteningApply, Prod.fst_add, Prod.snd_add, mul_add, Prod.mk_add_mk]
        ext <;> ring
      map_smul' := fun c p ↦ by
        simp only [whiteningApply, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, Prod.smul_mk,
          smul_eq_mul]
        ext <;> ring }
    ⟨fun p q hpq ↦ by
      obtain ⟨_, h22, hdet, _⟩ := posDef_fin_two_props hSigma
      dsimp only [LinearEquiv.ofBijective_apply, LinearMap.coe_mk, AddHom.coe_mk] at hpq
      rw [whiteningApply_eq hSigma p.1 p.2, whiteningApply_eq hSigma q.1 q.2, Prod.mk.injEq] at hpq
      have hsq22 : Real.sqrt (Sigma 1 1) ≠ 0 := (Real.sqrt_pos.mpr h22).ne'
      have hsqprod : Real.sqrt (Sigma 1 1 * Sigma.det) ≠ 0 :=
        (Real.sqrt_pos.mpr (mul_pos h22 hdet)).ne'
      have hv : p.2 = q.2 := (div_left_inj₀ hsq22).mp hpq.2
      have hu1 : Sigma 1 1 * p.1 - Sigma 0 1 * p.2 = Sigma 1 1 * q.1 - Sigma 0 1 * q.2 :=
        (div_left_inj₀ hsqprod).mp hpq.1
      have hu0 : Sigma 1 1 * (p.1 - q.1) = 0 := by linear_combination hu1 + Sigma 0 1 * hv
      have hu : p.1 = q.1 := sub_eq_zero.mp ((mul_eq_zero.mp hu0).resolve_left h22.ne')
      exact Prod.ext hu hv,
     fun y ↦ by
      obtain ⟨_, h22, hdet, _⟩ := posDef_fin_two_props hSigma
      refine ⟨((y.1 * Real.sqrt (Sigma 1 1 * Sigma.det) +
        Sigma 0 1 * (y.2 * Real.sqrt (Sigma 1 1))) / Sigma 1 1,
        y.2 * Real.sqrt (Sigma 1 1)), ?_⟩
      dsimp only [LinearEquiv.ofBijective_apply, LinearMap.coe_mk, AddHom.coe_mk]
      rw [whiteningApply_eq hSigma]
      have hsq22 : Real.sqrt (Sigma 1 1) ≠ 0 := (Real.sqrt_pos.mpr h22).ne'
      have hsqprod : Real.sqrt (Sigma 1 1 * Sigma.det) ≠ 0 :=
        (Real.sqrt_pos.mpr (mul_pos h22 hdet)).ne'
      ext
      · field_simp [h22.ne', hsqprod]; ring
      · field_simp [hsq22]⟩

@[simp]
lemma whiteningLinearEquiv_apply {Sigma : Matrix (Fin 2) (Fin 2) ℝ} (hSigma : Sigma.PosDef)
    (p : ℝ × ℝ) :
    whiteningLinearEquiv hSigma p = whiteningApply Sigma p := by rfl

private lemma map_mul_left_volume_of_pos {a : ℝ} (ha : 0 < a) :
    Measure.map (fun u : ℝ ↦ a * u) volume = ENNReal.ofReal a⁻¹ • volume := by
  have : IsLocallyFiniteMeasure (ENNReal.ofReal a⁻¹ • (volume : Measure ℝ)) :=
    ⟨fun x ↦ ⟨Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith), by
      simp [ENNReal.mul_lt_top]⟩⟩
  symm
  refine Measure.ext_of_Ioc _ _ fun x y _ ↦ ?_
  have hpre : (fun u : ℝ ↦ a * u) ⁻¹' Ioc x y = Ioc (x / a) (y / a) := by
    ext u
    simp [div_lt_iff₀ ha, le_div_iff₀ ha, mul_comm]
  rw [Measure.map_apply (measurable_const_mul a) measurableSet_Ioc, hpre, Real.volume_Ioc,
    smul_apply, Real.volume_Ioc, smul_eq_mul, ← ENNReal.ofReal_mul (inv_nonneg.mpr ha.le)]
  congr 1
  field_simp [ha.ne']

/-- Proposition 1.3 (pushforward density formula): if
$\widetilde{\boldsymbol{\pi}} = T_* \boldsymbol{\pi}$ has density $\widetilde{\pi}$ with respect
to Lebesgue measure on $\mathbb{R}^2$, then $\boldsymbol{\pi}$ has density
$$\pi(u, v) = \frac{1}{\sqrt{\det\Sigma}}
\widetilde{\pi}\!\left(\frac{\sigma_{22} u - \sigma_{12} v}{\sqrt{\sigma_{22}\det\Sigma}},
\frac{v}{\sqrt{\sigma_{22}}}\right).$$ -/
theorem whitening_pushforward_density {Sigma : Matrix (Fin 2) (Fin 2) ℝ} (hSigma : Sigma.PosDef)
    (piMeasure : Measure (ℝ × ℝ)) (piTilde : ℝ × ℝ → ℝ≥0∞)
    (hpiTilde : AEMeasurable piTilde volume)
    (h_push : Measure.map (whiteningApply Sigma) piMeasure = volume.withDensity piTilde) :
    piMeasure = volume.withDensity (fun p : ℝ × ℝ ↦
      ENNReal.ofReal (Real.sqrt Sigma.det)⁻¹ * piTilde (whiteningApply Sigma p)) := by
  obtain ⟨_, h22, hdet, _⟩ := posDef_fin_two_props hSigma
  let e := whiteningLinearEquiv hSigma
  have he_meas : Measurable (whiteningApply Sigma) :=
    e.toContinuousLinearEquiv.continuous.measurable
  have he_emb : MeasurableEmbedding (whiteningApply Sigma) :=
    e.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  have hpos : 0 < Real.sqrt Sigma.det := Real.sqrt_pos.mpr hdet
  have hsq22 : 0 < Real.sqrt (Sigma 1 1) := Real.sqrt_pos.mpr h22
  have hsqprod : 0 < Real.sqrt (Sigma 1 1 * Sigma.det) := Real.sqrt_pos.mpr (mul_pos h22 hdet)
  let a : ℝ := Sigma 1 1 / Real.sqrt (Sigma 1 1 * Sigma.det)
  let b : ℝ := -(Sigma 0 1 / Real.sqrt (Sigma 1 1 * Sigma.det))
  let c : ℝ := (Real.sqrt (Sigma 1 1))⁻¹
  have ha_pos : 0 < a := div_pos h22 hsqprod
  have hc_pos : 0 < c := inv_pos.mpr hsq22
  have hac : a⁻¹ * c⁻¹ = Real.sqrt Sigma.det := by
    simp only [a, c, inv_div, inv_inv, Real.sqrt_mul h22.le]
    have hsq : Real.sqrt (Sigma 1 1) ^ 2 = Sigma 1 1 := Real.sq_sqrt h22.le
    field_simp [h22.ne', hsq22.ne', hpos.ne']
    nlinarith
  let piM : ℝ × ℝ → ℝ≥0∞ := hpiTilde.mk piTilde
  have hpiM_meas : Measurable piM := hpiTilde.measurable_mk
  have hpiM_ae : piTilde =ᵐ[volume] piM := hpiTilde.ae_eq_mk
  have h_eq_map : Measure.map (whiteningApply Sigma) piMeasure =
      Measure.map (whiteningApply Sigma) (volume.withDensity (fun p : ℝ × ℝ ↦
        ENNReal.ofReal (Real.sqrt Sigma.det)⁻¹ * piTilde (whiteningApply Sigma p))) := by
    rw [h_push]
    ext s hs
    rw [withDensity_apply _ hs, Measure.map_apply he_meas hs,
      withDensity_apply _ (he_meas hs), ← lintegral_indicator (he_meas hs)]
    have h_lhs_ae : (∫⁻ y in s, piTilde y) = ∫⁻ y in s, piM y :=
      lintegral_congr_ae hpiM_ae.restrict
    have h_map_vol : Measure.map (whiteningApply Sigma) (volume : Measure (ℝ × ℝ)) =
        ENNReal.ofReal (Real.sqrt Sigma.det) • volume := by
      ext t ht
      rw [Measure.map_apply he_meas ht, smul_apply, smul_eq_mul,
        ← lintegral_indicator_one ht, ← lintegral_indicator_one (he_meas ht),
        show ((whiteningApply Sigma) ⁻¹' t).indicator (1 : ℝ × ℝ → ℝ≥0∞) =
          fun p ↦ (t.indicator (1 : ℝ × ℝ → ℝ≥0∞)) (whiteningApply Sigma p) by
          ext p; by_cases hp : whiteningApply Sigma p ∈ t <;> simp [Set.indicator, hp],
        Measure.volume_eq_prod,
        lintegral_prod_symm (fun p ↦ (t.indicator (1 : ℝ × ℝ → ℝ≥0∞)) (whiteningApply Sigma p))
          ((measurable_const.indicator ht).comp he_meas).aemeasurable]
      have h_in (v : ℝ) : (∫⁻ u : ℝ, (t.indicator (1 : ℝ × ℝ → ℝ≥0∞))
            (whiteningApply Sigma (u, v))) =
          ENNReal.ofReal a⁻¹ * ∫⁻ u : ℝ, (t.indicator (1 : ℝ × ℝ → ℝ≥0∞)) (u, c * v) := by
        have h_eq1 : (fun u : ℝ ↦ (t.indicator (1 : ℝ × ℝ → ℝ≥0∞))
              (whiteningApply Sigma (u, v))) =
            fun u : ℝ ↦ (t.indicator (1 : ℝ × ℝ → ℝ≥0∞)) (a * u + b * v, c * v) := by
          ext u
          rw [whiteningApply_eq hSigma u v]
          congr 1
          ext <;> simp only [a, b, c] <;> ring
        have hemb : MeasurableEmbedding (fun u : ℝ ↦ a * u) :=
          (Homeomorph.mulLeft₀ a ha_pos.ne').measurableEmbedding
        rw [h_eq1, ← hemb.lintegral_map
            (fun u : ℝ ↦ (t.indicator (1 : ℝ × ℝ → ℝ≥0∞)) (u + b * v, c * v)),
          map_mul_left_volume_of_pos ha_pos, lintegral_smul_measure, smul_eq_mul,
          lintegral_add_right_eq_self (fun u : ℝ ↦ (t.indicator (1 : ℝ × ℝ → ℝ≥0∞)) (u, c * v))
            (b * v)]
      rw [lintegral_congr fun v ↦ h_in v, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hemb_c : MeasurableEmbedding (fun v : ℝ ↦ c * v) :=
        (Homeomorph.mulLeft₀ c hc_pos.ne').measurableEmbedding
      have h_out : (∫⁻ v : ℝ, ∫⁻ u : ℝ, (t.indicator (1 : ℝ × ℝ → ℝ≥0∞)) (u, c * v)) =
          ENNReal.ofReal c⁻¹ *
            ∫⁻ v : ℝ, ∫⁻ u : ℝ, (t.indicator (1 : ℝ × ℝ → ℝ≥0∞)) (u, v) := by
        rw [← hemb_c.lintegral_map (fun v : ℝ ↦
            ∫⁻ u : ℝ, (t.indicator (1 : ℝ × ℝ → ℝ≥0∞)) (u, v)),
          map_mul_left_volume_of_pos hc_pos, lintegral_smul_measure, smul_eq_mul]
      rw [h_out, ← lintegral_prod_symm (t.indicator (1 : ℝ × ℝ → ℝ≥0∞))
          (measurable_const.indicator ht).aemeasurable,
        ← Measure.volume_eq_prod, lintegral_indicator_one ht, ← mul_assoc,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr ha_pos.le), hac]
    have h_qmp : QuasiMeasurePreserving (whiteningApply Sigma) volume volume :=
      ⟨he_meas.aemeasurable, fun t ht ↦ by rw [h_map_vol, smul_apply, ht, smul_zero]⟩
    have h_ae_comp : (fun p ↦ piTilde (whiteningApply Sigma p)) =ᵐ[volume]
        fun p ↦ piM (whiteningApply Sigma p) := h_qmp.ae_eq_comp hpiM_ae
    have h_rhs_ae : (∫⁻ p : ℝ × ℝ, ((whiteningApply Sigma) ⁻¹' s).indicator (fun p ↦
          ENNReal.ofReal (Real.sqrt Sigma.det)⁻¹ * piTilde (whiteningApply Sigma p)) p) =
        ∫⁻ p : ℝ × ℝ, ((whiteningApply Sigma) ⁻¹' s).indicator (fun p ↦
          ENNReal.ofReal (Real.sqrt Sigma.det)⁻¹ * piM (whiteningApply Sigma p)) p := by
      refine lintegral_congr_ae ?_
      filter_upwards [h_ae_comp] with p hp
      by_cases hps : whiteningApply Sigma p ∈ s <;> simp [Set.indicator, hps, hp]
    rw [h_lhs_ae, h_rhs_ae]
    let g : ℝ × ℝ → ℝ≥0∞ := s.indicator (fun y ↦
      ENNReal.ofReal (Real.sqrt Sigma.det)⁻¹ * piM y)
    have hg_meas : Measurable g := (hpiM_meas.const_mul _).indicator hs
    have h_ind : ((whiteningApply Sigma) ⁻¹' s).indicator (fun p ↦
        ENNReal.ofReal (Real.sqrt Sigma.det)⁻¹ * piM (whiteningApply Sigma p)) =
      fun p ↦ g (whiteningApply Sigma p) := by
      ext p
      by_cases hp : whiteningApply Sigma p ∈ s <;> simp [g, Set.indicator, hp]
    rw [h_ind, Measure.volume_eq_prod,
      lintegral_prod_symm (fun p ↦ g (whiteningApply Sigma p)) (hg_meas.comp he_meas).aemeasurable]
    have h_inner (v : ℝ) : (∫⁻ u : ℝ, g (whiteningApply Sigma (u, v))) =
        ENNReal.ofReal a⁻¹ * ∫⁻ u : ℝ, g (u, c * v) := by
      have h_eq1 : (fun u : ℝ ↦ g (whiteningApply Sigma (u, v))) =
          fun u : ℝ ↦ g (a * u + b * v, c * v) := by
        ext u
        rw [whiteningApply_eq hSigma u v]
        congr 1
        ext <;> simp only [a, b, c] <;> ring
      have hemb : MeasurableEmbedding (fun u : ℝ ↦ a * u) :=
        (Homeomorph.mulLeft₀ a ha_pos.ne').measurableEmbedding
      rw [h_eq1, ← hemb.lintegral_map (fun u : ℝ ↦ g (u + b * v, c * v)),
        map_mul_left_volume_of_pos ha_pos, lintegral_smul_measure, smul_eq_mul,
        lintegral_add_right_eq_self (fun u : ℝ ↦ g (u, c * v)) (b * v)]
    rw [lintegral_congr fun v ↦ h_inner v, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hemb_c : MeasurableEmbedding (fun v : ℝ ↦ c * v) :=
      (Homeomorph.mulLeft₀ c hc_pos.ne').measurableEmbedding
    have h_outer : (∫⁻ v : ℝ, ∫⁻ u : ℝ, g (u, c * v)) =
        ENNReal.ofReal c⁻¹ * ∫⁻ v : ℝ, ∫⁻ u : ℝ, g (u, v) := by
      rw [← hemb_c.lintegral_map (fun v : ℝ ↦ ∫⁻ u : ℝ, g (u, v)),
        map_mul_left_volume_of_pos hc_pos, lintegral_smul_measure, smul_eq_mul]
    rw [h_outer, ← lintegral_prod_symm g hg_meas.aemeasurable, ← Measure.volume_eq_prod,
      ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr ha_pos.le), hac]
    simp only [g]
    rw [lintegral_indicator hs, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun y ↦ ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul hpos.le, mul_inv_cancel₀ hpos.ne',
      ENNReal.ofReal_one, one_mul]
  exact he_emb.map_injective h_eq_map

end Whitening

section FourierUniqueness

open scoped FourierTransform

/-- $L^1(\mathbb{R})$ Fourier uniqueness: if a real-valued measurable integrable function
$F : \mathbb{R} \to \mathbb{R}$ has identically vanishing Fourier transform, then $F = 0$ almost
everywhere with respect to Lebesgue measure. -/
theorem ae_eq_zero_of_fourier_eq_zero {F : ℝ → ℝ} (hF_meas : Measurable F)
    (hF_int : MeasureTheory.Integrable F MeasureTheory.volume)
    (hfourier : ∀ w : ℝ, (𝓕 (fun u : ℝ ↦ (F u : ℂ)) : ℝ → ℂ) w = 0) :
    F =ᵐ[MeasureTheory.volume] 0 := by
  open MeasureTheory in
  let fPos : ℝ → ℝ := fun u ↦ max (F u) 0
  let fNeg : ℝ → ℝ := fun u ↦ max (-F u) 0
  have hfPos_meas : Measurable fPos := hF_meas.max measurable_const
  have hfNeg_meas : Measurable fNeg := hF_meas.neg.max measurable_const
  have hfPos_int : Integrable fPos volume := by
    refine hF_int.norm.mono' hfPos_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun u ↦ ?_)
    rw [Real.norm_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
    exact max_le (le_abs_self _) (abs_nonneg _)
  have hfNeg_int : Integrable fNeg volume := by
    refine hF_int.norm.mono' hfNeg_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun u ↦ ?_)
    rw [Real.norm_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
    exact max_le (neg_le_abs _) (abs_nonneg _)
  let μPos : Measure ℝ := volume.withDensity (fun u ↦ ENNReal.ofReal (fPos u))
  let μNeg : Measure ℝ := volume.withDensity (fun u ↦ ENNReal.ofReal (fNeg u))
  have : IsFiniteMeasure μPos := isFiniteMeasure_withDensity_ofReal hfPos_int.2
  have : IsFiniteMeasure μNeg := isFiniteMeasure_withDensity_ofReal hfNeg_int.2
  have hchar : charFun μPos = charFun μNeg := by
    ext t
    rw [charFun_apply_real, charFun_apply_real]
    have h1 : (∫ x : ℝ, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) ∂μPos) =
        ∫ x : ℝ, (fPos x : ℂ) * Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) := by
      dsimp [μPos]
      rw [integral_withDensity_eq_integral_toReal_smul hfPos_meas.ennreal_ofReal
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (le_max_right (F x) 0), Complex.real_smul]
    have h2 : (∫ x : ℝ, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) ∂μNeg) =
        ∫ x : ℝ, (fNeg x : ℂ) * Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) := by
      dsimp [μNeg]
      rw [integral_withDensity_eq_integral_toReal_smul hfNeg_meas.ennreal_ofReal
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (le_max_right (-F x) 0), Complex.real_smul]
    rw [h1, h2, ← sub_eq_zero]
    have hintP : Integrable (fun x : ℝ ↦ (fPos x : ℂ) *
        Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) := by
      refine hfPos_int.norm.ofReal.mono' (by fun_prop) (Filter.Eventually.of_forall fun x ↦ ?_)
      rw [norm_mul, show (t : ℂ) * (x : ℂ) * Complex.I = ((t * x : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real]
      exact le_rfl
    have hintN : Integrable (fun x : ℝ ↦ (fNeg x : ℂ) *
        Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) := by
      refine hfNeg_int.norm.ofReal.mono' (by fun_prop) (Filter.Eventually.of_forall fun x ↦ ?_)
      rw [norm_mul, show (t : ℂ) * (x : ℂ) * Complex.I = ((t * x : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real]
      exact le_rfl
    rw [← integral_sub hintP hintN]
    have hw := hfourier (-t / (2 * Real.pi))
    rw [Real.fourier_eq'] at hw
    refine (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)).trans hw
    have hf_decomp : fPos x - fNeg x = F x := by
      dsimp [fPos, fNeg]
      rcases le_total 0 (F x) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
      · rw [max_eq_right h, max_eq_left (by linarith), zero_sub, neg_neg]
    have hexp_eq : Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) =
        Complex.exp (((-2 * Real.pi * (-t / (2 * Real.pi) * x) : ℝ) : ℂ) * Complex.I) := by
      congr 2; push_cast; field_simp [Real.pi_ne_zero]
    rw [← sub_mul, ← Complex.ofReal_sub, hf_decomp, hexp_eq]
    simp [smul_eq_mul, mul_comm]
  have hμ_eq : μPos = μNeg := Measure.ext_of_charFun hchar
  have hle0 : ∀ᵐ u ∂volume, F u ≤ 0 := by
    let sPos : Set ℝ := {u : ℝ | 0 < F u}
    have hsPos : MeasurableSet sPos := measurableSet_lt measurable_const hF_meas
    have hN0 : μNeg sPos = 0 := by
      dsimp [μNeg]
      rw [withDensity_apply _ hsPos]
      have hcongr : ∫⁻ u in sPos, ENNReal.ofReal (fNeg u) = ∫⁻ _ in sPos, 0 :=
        setLIntegral_congr_fun hsPos fun u (hu : 0 < F u) ↦ by
          simp [fNeg, max_eq_right (by linarith : -F u ≤ 0)]
      rw [hcongr, lintegral_zero]
    have hP0 : μPos sPos = 0 := (congrArg (· sPos) hμ_eq).trans hN0
    dsimp [μPos] at hP0
    rw [withDensity_apply _ hsPos] at hP0
    have hae := (ae_restrict_iff' hsPos).mp
      ((lintegral_eq_zero_iff hfPos_meas.ennreal_ofReal).mp hP0)
    filter_upwards [hae] with u hu
    by_contra hnot
    have hgt : 0 < F u := not_le.mp hnot
    have h0 : ENNReal.ofReal (F u) = 0 := by
      simpa [fPos, max_eq_left hgt.le] using hu hgt
    exact not_le_of_gt hgt (ENNReal.ofReal_eq_zero.mp h0)
  have hge0 : ∀ᵐ u ∂volume, 0 ≤ F u := by
    let sNeg : Set ℝ := {u : ℝ | F u < 0}
    have hsNeg : MeasurableSet sNeg := measurableSet_lt hF_meas measurable_const
    have hP0 : μPos sNeg = 0 := by
      dsimp [μPos]
      rw [withDensity_apply _ hsNeg]
      have hcongr : ∫⁻ u in sNeg, ENNReal.ofReal (fPos u) = ∫⁻ _ in sNeg, 0 :=
        setLIntegral_congr_fun hsNeg fun u (hu : F u < 0) ↦ by
          simp [fPos, max_eq_right hu.le]
      rw [hcongr, lintegral_zero]
    have hN0 : μNeg sNeg = 0 := (congrArg (· sNeg) hμ_eq.symm).trans hP0
    dsimp [μNeg] at hN0
    rw [withDensity_apply _ hsNeg] at hN0
    have hae := (ae_restrict_iff' hsNeg).mp
      ((lintegral_eq_zero_iff hfNeg_meas.ennreal_ofReal).mp hN0)
    filter_upwards [hae] with u hu
    by_contra hnot
    have hlt : F u < 0 := not_le.mp hnot
    have h0 : ENNReal.ofReal (-F u) = 0 := by
      simpa [fNeg, max_eq_left (neg_nonneg.mpr hlt.le)] using hu hlt
    linarith [ENNReal.ofReal_eq_zero.mp h0]
  filter_upwards [hle0, hge0] with u h1 h2 using le_antisymm h1 h2

end FourierUniqueness

end Papers.arxiv_2604_27951
