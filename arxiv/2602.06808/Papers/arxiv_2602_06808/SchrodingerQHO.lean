module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Liu Liu, Limin Xu, and Zhenyi Zhu,
"Dynamical low-rank approximation for the semiclassical Schrödinger equation with uncertainties",
arXiv:2602.06808 (v2), https://arxiv.org/abs/2602.06808.
Original paper copyright (c) 2026 Liu Liu, Limin Xu, and Zhenyi Zhu, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2602_06808.SchrodingerIntegrators
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# 1D Quantum Harmonic Oscillator Ground-State Data and Reduced Coefficients

This module defines the 1D quantum harmonic oscillator (QHO) ground-state witness used to diagnose
the $S$-step sign discrepancy in Algorithm 2 (`DLR.tex`, line 451) of `arXiv:2602.06808v2`:
$\varepsilon = 1$, $V(x, \xi) = x_0^2 / 2$, Gaussian density $\pi(\xi) = \pi^{-1/2} e^{-\|\xi\|^2}$,
$X_0(x) = \pi^{-1/4} e^{-\|x\|^2 / 2}$, $W_0 \equiv 1$, and exact trajectory
$\psi_{\mathrm{ex}}(t, x, \xi) = e^{-i t / 2} \psi_0(x, \xi)$. All statements are proved in Lean
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2602.06808».qhoPotential`, `Papers.«arxiv-2602.06808».gaussDensity1D`,
  `Papers.«arxiv-2602.06808».qhoGroundX`, `Papers.«arxiv-2602.06808».qhoGroundW`,
  `Papers.«arxiv-2602.06808».qhoExactSol`: 1D quantum harmonic oscillator ground-state data.
* `Papers.«arxiv-2602.06808».isProbDensity_gaussDensity1D`,
  `Papers.«arxiv-2602.06808».isSpatialOrthonormal_qhoGroundX`,
  `Papers.«arxiv-2602.06808».isRandomOrthonormal_qhoGroundW`: Gaussian normalization and
  orthonormality of the initial bases.
* `Papers.«arxiv-2602.06808».laplacian_qhoGroundX`,
  `Papers.«arxiv-2602.06808».hamiltonian_qhoGroundX`,
  `Papers.«arxiv-2602.06808».schrodingerRHS_qhoGround`,
  `Papers.«arxiv-2602.06808».isUncertainSchrodingerSol_qhoExact`: eigenvalue equation and exact
  Schrödinger solution verification.
* `Papers.«arxiv-2602.06808».hamiltonian_coeff_phase`: gauge-phase invariance of the reduced
  Hamiltonian coefficients in the $S$- and $L$-steps.

## Source correspondence

* `DLR.tex`, Algorithm 2 (`\label{alg: UI_integrator_Schrodinger}`,
  line 451): continuous 1D QHO witness analyzed further in `SchrodingerErratum.lean`.

## Formalization notes

* Setup for the Algorithm 2 sign-discrepancy witness documented in `SchrodingerErratum.lean`.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal ComplexConjugate Topology InnerProductSpace

namespace Papers.arxiv_2602_06808

/-! ### 1. 1D Quantum Harmonic Oscillator ground-state data and Gaussian integrals -/

/-- Harmonic trap potential `V(x, ξ) = x₀² / 2` on `ℝ¹ × ℝ¹`. -/
noncomputable def qhoPotential (x _ : EuclideanSpace ℝ (Fin 1)) : ℝ := (x.ofLp 0) ^ 2 / 2

theorem qhoPotential_def (x ξ : EuclideanSpace ℝ (Fin 1)) :
    qhoPotential x ξ = (x.ofLp 0) ^ 2 / 2 := rfl

/-- Standard 1D Gaussian probability density `π(ξ) = π^(-1/2) exp(-‖ξ‖²)` on `ℝ¹`. -/
noncomputable def gaussDensity1D (ξ : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  Real.pi ^ (-(1 / 2 : ℝ)) * Real.exp (-‖ξ‖ ^ 2)

theorem gaussDensity1D_def (ξ : EuclideanSpace ℝ (Fin 1)) :
    gaussDensity1D ξ = Real.pi ^ (-(1 / 2 : ℝ)) * Real.exp (-‖ξ‖ ^ 2) := rfl

/-- Normalized 1D harmonic-oscillator spatial ground state `X₀(0, x) = π^(-1/4) exp(-‖x‖² / 2)`. -/
noncomputable def qhoGroundX : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℂ :=
  fun _ x ↦ ((Real.pi ^ (-(1 / 4 : ℝ)) * Real.exp (-‖x‖ ^ 2 / 2) : ℝ) : ℂ)

theorem qhoGroundX_def (i : Fin 1) (x : EuclideanSpace ℝ (Fin 1)) :
    qhoGroundX i x = ((Real.pi ^ (-(1 / 4 : ℝ)) * Real.exp (-‖x‖ ^ 2 / 2) : ℝ) : ℂ) := rfl

/-- Constant random basis `W₀(0, ξ) = 1` on `(ℝ¹, gaussDensity1D)`. -/
def qhoGroundW : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℂ := fun _ _ ↦ 1

theorem qhoGroundW_def (j : Fin 1) (ξ : EuclideanSpace ℝ (Fin 1)) :
    qhoGroundW j ξ = 1 := rfl

/-- Exact rank-1 ground-state trajectory `ψ_ex(t, x, ξ) = exp(-i t / 2) X₀(0, x)`. -/
noncomputable def qhoExactSol :
    ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℂ :=
  fun t x ξ ↦ Complex.exp (-Complex.I * (t : ℂ) / 2) * lowRankEval qhoGroundX 1 qhoGroundW x ξ

theorem qhoExactSol_def (t : ℝ) (x ξ : EuclideanSpace ℝ (Fin 1)) :
    qhoExactSol t x ξ =
      Complex.exp (-Complex.I * (t : ℂ) / 2) * lowRankEval qhoGroundX 1 qhoGroundW x ξ := rfl

@[simp] theorem lowRankEval_qhoGround (x ξ : EuclideanSpace ℝ (Fin 1)) :
    lowRankEval qhoGroundX 1 qhoGroundW x ξ = qhoGroundX 0 x := by
  simp [lowRankEval_def, qhoGroundW_def]

@[simp] theorem qhoPotential_eq_norm_sq (x ξ : EuclideanSpace ℝ (Fin 1)) :
    qhoPotential x ξ = ‖x‖ ^ 2 / 2 := by
  rw [qhoPotential_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]

lemma integrable_exp_neg_norm_sq_mul {b : ℝ} (hb : 0 < b) :
    Integrable (fun v : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (-b * ‖v‖ ^ 2)) volume := by
  have hc : Integrable (fun v : EuclideanSpace ℝ (Fin 1) ↦
      Complex.exp (-((b : ℂ)) * (‖v‖ ^ 2 : ℂ) +
        0 * (⟪(0 : EuclideanSpace ℝ (Fin 1)), v⟫_ℝ : ℂ))) volume := by
    refine GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (b := (b : ℂ)) ?_ 0 0
    simpa using hb
  refine (Complex.reCLM.integrable_comp hc).congr (Filter.Eventually.of_forall fun v ↦ ?_)
  dsimp only [Function.comp_def, Complex.reCLM_apply]
  have harg : -(b : ℂ) * (‖v‖ ^ 2 : ℂ) + 0 * (⟪(0 : EuclideanSpace ℝ (Fin 1)), v⟫_ℝ : ℂ) =
      ((-b * ‖v‖ ^ 2 : ℝ) : ℂ) := by
    rw [zero_mul, add_zero]; push_cast; ring
  rw [harg, ← Complex.ofReal_exp, Complex.ofReal_re]

private lemma integral_exp_neg_norm_sq :
    ∫ v : EuclideanSpace ℝ (Fin 1), Real.exp (-‖v‖ ^ 2) = Real.pi ^ (1 / 2 : ℝ) := by
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm
    (V := EuclideanSpace ℝ (Fin 1)) zero_lt_one
  simpa only [neg_one_mul, div_one, finrank_euclideanSpace_fin, Nat.cast_one] using h

/-- `gaussDensity1D` is a probability density on `ℝ¹`. -/
theorem isProbDensity_gaussDensity1D : IsProbDensity gaussDensity1D := by
  refine ⟨?_, fun ξ ↦ ?_, ?_⟩
  · exact (continuous_const.mul
      (Real.continuous_exp.comp (continuous_norm.pow 2).neg)).measurable
  · simp only [gaussDensity1D_def]
    positivity
  · simp_rw [gaussDensity1D_def, integral_const_mul, integral_exp_neg_norm_sq]
    rw [← Real.rpow_add Real.pi_pos]; norm_num

theorem gaussDensity1D_pos (ξ : EuclideanSpace ℝ (Fin 1)) : 0 < gaussDensity1D ξ := by
  simp only [gaussDensity1D_def]; positivity

/-- `qhoGroundX` is spatial-orthonormal in `L²(ℝ¹)`. -/
theorem isSpatialOrthonormal_qhoGroundX : IsSpatialOrthonormal qhoGroundX := by
  have hm : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 1) ↦
      ((Real.pi ^ (-(1 / 4 : ℝ)) * Real.exp (-‖x‖ ^ 2 / 2) : ℝ) : ℂ)) volume :=
    (Complex.continuous_ofReal.comp
      (continuous_const.mul
        (Real.continuous_exp.comp ((continuous_norm.pow 2).neg.div_const 2)))).aestronglyMeasurable
  refine ⟨fun _ ↦ hm, fun i j ↦ ?_⟩
  fin_cases i; fin_cases j
  simp only [↓reduceIte, spatialInner_def, qhoGroundX_def, Complex.star_def, Complex.conj_ofReal,
    ← Complex.ofReal_mul]
  have hsq : ∀ x : EuclideanSpace ℝ (Fin 1),
      (Real.pi ^ (-(1 / 4 : ℝ)) * Real.exp (-‖x‖ ^ 2 / 2)) *
        (Real.pi ^ (-(1 / 4 : ℝ)) * Real.exp (-‖x‖ ^ 2 / 2)) = gaussDensity1D x := fun x ↦ by
    rw [gaussDensity1D_def]
    calc Real.pi ^ (-(1 / 4 : ℝ)) * Real.exp (-‖x‖ ^ 2 / 2) *
          (Real.pi ^ (-(1 / 4 : ℝ)) * Real.exp (-‖x‖ ^ 2 / 2))
        = (Real.pi ^ (-(1 / 4 : ℝ)) * Real.pi ^ (-(1 / 4 : ℝ))) *
            (Real.exp (-‖x‖ ^ 2 / 2) * Real.exp (-‖x‖ ^ 2 / 2)) := by ring
      _ = Real.pi ^ (-(1 / 2 : ℝ)) * Real.exp (-‖x‖ ^ 2) := by
            rw [← Real.rpow_add Real.pi_pos, ← Real.exp_add]; norm_num
  simp_rw [hsq, integral_complex_ofReal, isProbDensity_gaussDensity1D.integral_eq_one,
    Complex.ofReal_one]

/-- `qhoGroundW` is `gaussDensity1D`-orthonormal in `L²(ℝ¹, gaussDensity1D dξ)`. -/
theorem isRandomOrthonormal_qhoGroundW : IsRandomOrthonormal gaussDensity1D qhoGroundW := by
  refine ⟨fun _ ↦ aestronglyMeasurable_const, fun i j ↦ ?_⟩
  fin_cases i; fin_cases j
  simp only [↓reduceIte, randomInner_def, qhoGroundW_def, star_one, mul_one, one_mul,
    integral_complex_ofReal, isProbDensity_gaussDensity1D.integral_eq_one, Complex.ofReal_one]

private noncomputable def qhoRadialProfile (u : ℝ) : ℝ :=
  Real.pi ^ (-(1 / 4 : ℝ)) * Real.exp (-u / 2)

private lemma contDiff_qhoRadialProfile : ContDiff ℝ 2 qhoRadialProfile :=
  contDiff_const.mul ((contDiff_id.neg.div_const 2).exp)

private lemma deriv_qhoRadialProfile (u : ℝ) :
    deriv qhoRadialProfile u = -(1 / 2 : ℝ) * qhoRadialProfile u := by
  have hd : HasDerivAt qhoRadialProfile (-(1 / 2 : ℝ) * qhoRadialProfile u) u := by
    have hlin : HasDerivAt (fun y : ℝ ↦ -y / 2) (-(1 / 2 : ℝ)) u :=
      ((hasDerivAt_id' u).neg.div_const 2).congr_deriv (by ring)
    have h1 := hlin.exp.const_mul (Real.pi ^ (-(1 / 4 : ℝ)))
    refine h1.congr_deriv ?_
    simp only [qhoRadialProfile]; ring
  exact hd.deriv

private lemma deriv_deriv_qhoRadialProfile (u : ℝ) :
    deriv (deriv qhoRadialProfile) u = (1 / 4 : ℝ) * qhoRadialProfile u := by
  rw [show deriv qhoRadialProfile = fun s ↦ -(1 / 2 : ℝ) * qhoRadialProfile s from
    funext deriv_qhoRadialProfile]
  have hd : HasDerivAt (fun s ↦ -(1 / 2 : ℝ) * qhoRadialProfile s)
      ((1 / 4 : ℝ) * qhoRadialProfile u) u := by
    have h1 := (contDiff_qhoRadialProfile.differentiable (by norm_num) u).hasDerivAt.const_mul
      (-(1 / 2 : ℝ))
    rw [deriv_qhoRadialProfile] at h1
    refine h1.congr_deriv ?_; ring
  exact hd.deriv

theorem contDiff_qhoGroundX (i : Fin 1) : ContDiff ℝ 2 (qhoGroundX i) := by
  have heq : qhoGroundX i =
      Complex.ofRealCLM ∘ (fun x : EuclideanSpace ℝ (Fin 1) ↦ qhoRadialProfile (‖x‖ ^ 2)) := by
    ext x; rfl
  rw [heq]
  exact Complex.ofRealCLM.contDiff.comp (contDiff_qhoRadialProfile.comp (contDiff_norm_sq ℝ))

/-- Exact Laplacian of the 1D QHO ground state:
`Δ (qhoGroundX 0) x = (‖x‖² - 1) * qhoGroundX 0 x`. -/
theorem laplacian_qhoGroundX (x : EuclideanSpace ℝ (Fin 1)) :
    Laplacian.laplacian (qhoGroundX 0) x = ((‖x‖ ^ 2 - 1 : ℝ) : ℂ) * qhoGroundX 0 x := by
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ qhoRadialProfile (‖y‖ ^ 2)
  have hf_cd : ContDiff ℝ 2 f := contDiff_qhoRadialProfile.comp (contDiff_norm_sq ℝ)
  have hcomp : qhoGroundX 0 = Complex.ofRealCLM ∘ f := by ext y; rfl
  rw [hcomp, (hf_cd.contDiffAt).laplacian_CLM_comp_left]
  dsimp only [Function.comp_def, Complex.ofRealCLM_apply]
  have hrad := contDiff_qhoRadialProfile.laplacian_comp_norm_sq x
  change Laplacian.laplacian f x = _ at hrad
  rw [hrad, deriv_deriv_qhoRadialProfile, deriv_qhoRadialProfile, finrank_euclideanSpace_fin]
  simp only [Nat.cast_one]
  have hr : 4 * ‖x‖ ^ 2 * (1 / 4 * qhoRadialProfile (‖x‖ ^ 2)) +
      2 * 1 * (-(1 / 2) * qhoRadialProfile (‖x‖ ^ 2)) =
      (‖x‖ ^ 2 - 1) * qhoRadialProfile (‖x‖ ^ 2) := by ring
  rw [hr, Complex.ofReal_mul]

/-- Pointwise eigenstate equation `-(1/2) Δ X₀ + V X₀ = (1/2) X₀` for the 1D QHO ground state. -/
theorem hamiltonian_qhoGroundX (x ξ : EuclideanSpace ℝ (Fin 1)) :
    -(((1 ^ 2 / 2 : ℝ) : ℂ) * Laplacian.laplacian (qhoGroundX 0) x) +
        (qhoPotential x ξ : ℂ) * qhoGroundX 0 x =
      ((1 / 2 : ℝ) : ℂ) * qhoGroundX 0 x := by
  rw [laplacian_qhoGroundX, qhoPotential_eq_norm_sq]
  push_cast; ring

/-- Action of `schrodingerRHS 1 qhoPotential` on `qhoGroundX 0`:
`F(ψ₀) = (-i / 2) ψ₀`. -/
theorem schrodingerRHS_qhoGround (x ξ : EuclideanSpace ℝ (Fin 1)) :
    schrodingerRHS 1 qhoPotential (lowRankEval qhoGroundX 1 qhoGroundW) x ξ =
      (-Complex.I / 2) * lowRankEval qhoGroundX 1 qhoGroundW x ξ := by
  have heq : (fun y ↦ lowRankEval qhoGroundX 1 qhoGroundW y ξ) = qhoGroundX 0 := by
    ext y; simp
  rw [schrodingerRHS_def, heq, lowRankEval_qhoGround, hamiltonian_qhoGroundX]
  push_cast
  have hi : (1 : ℂ) / Complex.I = -Complex.I := by simp
  calc (1 / (Complex.I * 1)) * ((1 / 2 : ℂ) * qhoGroundX 0 x)
      = (1 / Complex.I) * (1 / 2 : ℂ) * qhoGroundX 0 x := by ring
    _ = (-Complex.I / 2) * qhoGroundX 0 x := by rw [hi]; ring

/-- `qhoExactSol` solves the Cauchy problem `IsUncertainSchrodingerSol 1 qhoPotential` with
initial datum `lowRankEval qhoGroundX 1 qhoGroundW` and remains on `lowRankManifold`. -/
theorem isUncertainSchrodingerSol_qhoExact :
    IsUncertainSchrodingerSol 1 qhoPotential (lowRankEval qhoGroundX 1 qhoGroundW) qhoExactSol ∧
      ∀ t : ℝ, qhoExactSol t ∈ lowRankManifold gaussDensity1D 1 := by
  have hd_t : ∀ t x ξ, HasDerivAt (fun s ↦ qhoExactSol s x ξ)
      ((-Complex.I / 2) * qhoExactSol t x ξ) t := by
    intro t x ξ
    have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (-Complex.I * (s : ℂ) / 2))
        ((-Complex.I / 2) * Complex.exp (-Complex.I * (t : ℂ) / 2)) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ -Complex.I * (s : ℂ) / 2) (-Complex.I / 2) t := by
        have hc := ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-Complex.I)).div_const 2
        refine hc.congr_deriv ?_
        simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one]
      have he := hlin.cexp
      refine he.congr_deriv ?_; ring
    have hmul := hexp.mul_const (lowRankEval qhoGroundX 1 qhoGroundW x ξ)
    refine hmul.congr_deriv ?_
    rw [qhoExactSol_def]; ring
  refine ⟨⟨fun t x ξ ↦ (hd_t t x ξ).differentiableAt, fun t ξ ↦ ?_, fun t x ξ ↦ ?_, fun x ξ ↦ ?_⟩,
    fun t ↦ ?_⟩
  · have heq : (fun y ↦ qhoExactSol t y ξ) =
        fun y ↦ Complex.exp (-Complex.I * (t : ℂ) / 2) * qhoGroundX 0 y := by
      ext y; simp [qhoExactSol_def]
    rw [heq]; exact contDiff_const.mul (contDiff_qhoGroundX 0)
  · rw [(hd_t t x ξ).deriv]
    have hsm : (fun y ↦ qhoExactSol t y ξ) =
        Complex.exp (-Complex.I * (t : ℂ) / 2) • qhoGroundX 0 := by
      ext y; simp [qhoExactSol_def, smul_eq_mul]
    rw [hsm, InnerProductSpace.laplacian_smul (𝕜 := ℂ) _ (contDiff_qhoGroundX 0).contDiffAt,
      qhoExactSol_def, lowRankEval_qhoGround]
    have hham := hamiltonian_qhoGroundX x ξ
    have hscale := congrArg (Complex.exp (-Complex.I * (t : ℂ) / 2) * ·) hham
    calc Complex.I * (1 : ℝ) * ((-Complex.I / 2) *
          (Complex.exp (-Complex.I * (t : ℂ) / 2) * qhoGroundX 0 x))
        = Complex.exp (-Complex.I * (t : ℂ) / 2) * ((1 / 2 : ℝ) * qhoGroundX 0 x) := by
            push_cast
            calc Complex.I * 1 * ((-Complex.I / 2) *
                  (Complex.exp (-Complex.I * (t : ℂ) / 2) * qhoGroundX 0 x))
                = (-(Complex.I * Complex.I) / 2) *
                    (Complex.exp (-Complex.I * (t : ℂ) / 2) * qhoGroundX 0 x) := by ring
              _ = _ := by rw [Complex.I_mul_I]; ring
      _ = -(((1 ^ 2 / 2 : ℝ) : ℂ) *
            (Complex.exp (-Complex.I * (t : ℂ) / 2) * Laplacian.laplacian (qhoGroundX 0) x)) +
            (qhoPotential x ξ : ℂ) *
              (Complex.exp (-Complex.I * (t : ℂ) / 2) * qhoGroundX 0 x) := by
            rw [← hscale]; ring
  · simp [qhoExactSol_def]
  · refine ⟨qhoGroundX, Complex.exp (-Complex.I * (t : ℂ) / 2) • 1, qhoGroundW,
      isSpatialOrthonormal_qhoGroundX, isRandomOrthonormal_qhoGroundW, ?_, ?_⟩
    · rw [Matrix.isUnit_iff_isUnit_det]; simp
    · ext x ξ; simp [qhoExactSol_def, lowRankEval_def]; ring

/-! ### 2. `L²` integrability and reduced coefficients under arbitrary scalar phases -/

private lemma memLp_poly_mul_exp_neg_half :
    MemLp (fun x : EuclideanSpace ℝ (Fin 1) ↦
      ((‖x‖ ^ 2 + 1 : ℝ) : ℂ) * Real.exp (-‖x‖ ^ 2 / 2)) 2 volume := by
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦
      ((‖x‖ ^ 2 + 1 : ℝ) : ℂ) * Real.exp (-‖x‖ ^ 2 / 2)) :=
    (Complex.continuous_ofReal.comp ((continuous_norm.pow 2).add continuous_const)).mul
      (Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp ((continuous_norm.pow 2).neg.div_const 2)))
  have hmeas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 1) ↦
      ((‖x‖ ^ 2 + 1 : ℝ) : ℂ) * Real.exp (-‖x‖ ^ 2 / 2)) volume :=
    hcont.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have hint := (integrable_exp_neg_norm_sq_mul (b := 1 / 2) (by norm_num)).const_mul 16
  refine hint.mono' (hmeas.norm.pow 2) (Filter.Eventually.of_forall fun x ↦ ?_)
  have hlin : ‖x‖ ^ 2 + 1 ≤ 4 * Real.exp (‖x‖ ^ 2 / 4) := by
    have h1 := Real.add_one_le_exp (‖x‖ ^ 2 / 4)
    nlinarith [sq_nonneg ‖x‖]
  have hnorm : ‖((‖x‖ ^ 2 + 1 : ℝ) : ℂ) * Real.exp (-‖x‖ ^ 2 / 2)‖ =
      (‖x‖ ^ 2 + 1) * Real.exp (-‖x‖ ^ 2 / 2) := by
    rw [norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.exp_pos _).le]
  have he1 : Real.exp (‖x‖ ^ 2 / 4) ^ 2 = Real.exp (‖x‖ ^ 2 / 2) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have he2 : Real.exp (-‖x‖ ^ 2 / 2) ^ 2 = Real.exp (-‖x‖ ^ 2) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [Real.norm_of_nonneg (sq_nonneg _), hnorm, mul_pow, he2]
  calc (‖x‖ ^ 2 + 1) ^ 2 * Real.exp (-‖x‖ ^ 2)
      ≤ (4 * Real.exp (‖x‖ ^ 2 / 4)) ^ 2 * Real.exp (-‖x‖ ^ 2) := by gcongr
    _ = 16 * (Real.exp (‖x‖ ^ 2 / 2) * Real.exp (-‖x‖ ^ 2)) := by
          rw [mul_pow, he1]; ring
    _ = 16 * Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2) := by
          rw [← Real.exp_add]; congr 2; ring

private lemma memLp_laplacian_qhoGroundX :
    MemLp (Laplacian.laplacian (qhoGroundX 0)) 2 volume := by
  have hmeas : AEStronglyMeasurable (Laplacian.laplacian (qhoGroundX 0)) volume :=
    ((contDiff_qhoGroundX 0).continuous_laplacian).aestronglyMeasurable
  refine memLp_poly_mul_exp_neg_half.mono hmeas (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [laplacian_qhoGroundX, qhoGroundX_def, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  have hpi : Real.pi ^ (-(1 / 4 : ℝ)) ≤ 1 := by
    have hgt : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
    exact Real.rpow_le_one_of_one_le_of_nonpos hgt (by norm_num)
  have hab : |‖x‖ ^ 2 - 1| ≤ ‖x‖ ^ 2 + 1 :=
    (abs_sub _ _).trans (by rw [abs_of_nonneg (sq_nonneg _), abs_one])
  have hnn : ‖((‖x‖ ^ 2 + 1 : ℝ) : ℂ) * Real.exp (-‖x‖ ^ 2 / 2)‖ =
      (‖x‖ ^ 2 + 1) * Real.exp (-‖x‖ ^ 2 / 2) := by
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [hnn]
  calc |‖x‖ ^ 2 - 1| * (Real.pi ^ (-(1 / 4 : ℝ)) * Real.exp (-‖x‖ ^ 2 / 2))
      ≤ (‖x‖ ^ 2 + 1) * (1 * Real.exp (-‖x‖ ^ 2 / 2)) := by gcongr
    _ = (‖x‖ ^ 2 + 1) * Real.exp (-‖x‖ ^ 2 / 2) := by rw [one_mul]

private lemma memLp_qhoPotential_qhoGroundX (ξ : EuclideanSpace ℝ (Fin 1)) :
    MemLp (fun x ↦ (qhoPotential x ξ : ℂ) * qhoGroundX 0 x) 2 volume := by
  have hmeas : AEStronglyMeasurable
      (fun x ↦ (qhoPotential x ξ : ℂ) * qhoGroundX 0 x) volume := by
    have hpot := Complex.continuous_ofReal.comp
      ((continuous_norm.pow 2).div_const 2 |>.congr fun x ↦ (qhoPotential_eq_norm_sq x ξ).symm)
    exact (hpot.mul (contDiff_qhoGroundX 0).continuous).aestronglyMeasurable
  refine memLp_poly_mul_exp_neg_half.mono hmeas (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [qhoPotential_eq_norm_sq, qhoGroundX_def, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have hpi : Real.pi ^ (-(1 / 4 : ℝ)) ≤ 1 := by
    have hgt : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
    exact Real.rpow_le_one_of_one_le_of_nonpos hgt (by norm_num)
  have hnn : ‖((‖x‖ ^ 2 + 1 : ℝ) : ℂ) * Real.exp (-‖x‖ ^ 2 / 2)‖ =
      (‖x‖ ^ 2 + 1) * Real.exp (-‖x‖ ^ 2 / 2) := by
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [hnn]
  calc ‖x‖ ^ 2 / 2 * (Real.pi ^ (-(1 / 4 : ℝ)) * Real.exp (-‖x‖ ^ 2 / 2))
      ≤ (‖x‖ ^ 2 + 1) * (1 * Real.exp (-‖x‖ ^ 2 / 2)) := by
          gcongr; linarith [sq_nonneg ‖x‖]
    _ = (‖x‖ ^ 2 + 1) * Real.exp (-‖x‖ ^ 2 / 2) := by rw [one_mul]

lemma schrodingerKCoeff_qhoGroundW (x : EuclideanSpace ℝ (Fin 1)) :
    schrodingerKCoeff gaussDensity1D qhoPotential qhoGroundW x 0 0 = (qhoPotential x 0 : ℂ) := by
  rw [schrodingerKCoeff_def]
  have heq : (fun ξ ↦ (qhoPotential x ξ : ℂ) * qhoGroundW 0 ξ) =
      (qhoPotential x 0 : ℂ) • qhoGroundW 0 := by
    ext ξ; simp [qhoGroundW_def]
  rw [heq, randomInner_smul_left, isRandomOrthonormal_qhoGroundW.2 0 0]
  simp

theorem hamiltonian_coeff_phase {α β : ℂ} (hα : α * star α = 1) (hβ : β * star β = 1) :
    let X : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℂ := fun _ ↦ α • qhoGroundX 0
    let W : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℂ := fun _ ↦ β • qhoGroundW 0
    (-(((1 ^ 2 / 2 : ℝ) : ℂ) * schrodingerLaplacianCoeff X 0 0 * 1) +
        schrodingerPotentialTensor gaussDensity1D qhoPotential X W 0 0 0 0 =
      (1 / 2 : ℂ)) ∧
      (∀ ξ, -(((1 ^ 2 / 2 : ℝ) : ℂ) * schrodingerLaplacianCoeff X 0 0) +
          schrodingerLCoeff qhoPotential X ξ 0 0 = (1 / 2 : ℂ)) := by
  dsimp only
  set X : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℂ := fun _ ↦ α • qhoGroundX 0
  set W : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℂ := fun _ ↦ β • qhoGroundW 0
  have hX0 := isSpatialOrthonormal_qhoGroundX.memLp 0
  have hlap_smul : Laplacian.laplacian (X 0) = α • Laplacian.laplacian (qhoGroundX 0) := by
    ext x
    exact InnerProductSpace.laplacian_smul (𝕜 := ℂ) α (contDiff_qhoGroundX 0).contDiffAt
  have hC21 : schrodingerLaplacianCoeff X 0 0 =
      spatialInner (Laplacian.laplacian (qhoGroundX 0)) (qhoGroundX 0) := by
    rw [schrodingerLaplacianCoeff_def, hlap_smul, spatialInner_smul_left, spatialInner_smul_right,
      ← mul_assoc, hα, one_mul]
  have hL : ∀ ξ, schrodingerLCoeff qhoPotential X ξ 0 0 =
      spatialInner (fun x ↦ (qhoPotential x ξ : ℂ) * qhoGroundX 0 x) (qhoGroundX 0) := fun ξ ↦ by
    rw [schrodingerLCoeff_def]
    have hmul : (fun x ↦ (qhoPotential x ξ : ℂ) * X 0 x) =
        α • fun x ↦ (qhoPotential x ξ : ℂ) * qhoGroundX 0 x := by
      ext x; simp [X, smul_eq_mul]; ring
    rw [hmul, spatialInner_smul_left, spatialInner_smul_right, ← mul_assoc, hα, one_mul]
  have hcomb : ∀ ξ, -(((1 ^ 2 / 2 : ℝ) : ℂ) * schrodingerLaplacianCoeff X 0 0) +
      schrodingerLCoeff qhoPotential X ξ 0 0 = (1 / 2 : ℂ) := fun ξ ↦ by
    rw [hC21, hL ξ]
    have hsm : (fun x ↦ -(((1 ^ 2 / 2 : ℝ) : ℂ) * Laplacian.laplacian (qhoGroundX 0) x)) =
        (-((1 ^ 2 / 2 : ℝ) : ℂ)) • Laplacian.laplacian (qhoGroundX 0) := by
      ext x; simp [smul_eq_mul]
    rw [← neg_mul, ← spatialInner_smul_left, ← spatialInner_add_left
      (memLp_laplacian_qhoGroundX.const_smul _) (memLp_qhoPotential_qhoGroundX ξ) hX0]
    have hpt : ((-((1 ^ 2 / 2 : ℝ) : ℂ)) • Laplacian.laplacian (qhoGroundX 0) +
        fun x ↦ (qhoPotential x ξ : ℂ) * qhoGroundX 0 x) = ((1 / 2 : ℝ) : ℂ) • qhoGroundX 0 := by
      ext x
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_mul] using
        hamiltonian_qhoGroundX x ξ
    rw [hpt, spatialInner_smul_left, isSpatialOrthonormal_qhoGroundX.2 0 0]
    norm_num
  refine ⟨?_, hcomb⟩
  have hD22 : schrodingerPotentialTensor gaussDensity1D qhoPotential X W 0 0 0 0 =
      spatialInner (fun x ↦ (qhoPotential x 0 : ℂ) * qhoGroundX 0 x) (qhoGroundX 0) := by
    rw [schrodingerPotentialTensor_def]
    have hsep : (fun x ξ ↦ (qhoPotential x ξ : ℂ) * X 0 x * W 0 ξ) =
        fun x ξ ↦ (α * (qhoPotential x 0 : ℂ) * qhoGroundX 0 x) * (β * qhoGroundW 0 ξ) := by
      ext x ξ; simp only [X, W, qhoPotential_def, Pi.smul_apply, smul_eq_mul]; ring
    have hr : (fun x ξ ↦ X 0 x * W 0 ξ) =
        fun x ξ ↦ (α * qhoGroundX 0 x) * (β * qhoGroundW 0 ξ) := rfl
    rw [hsep, hr, jointInner_mul_mul]
    have hs1 : spatialInner (fun x ↦ α * (qhoPotential x 0 : ℂ) * qhoGroundX 0 x)
        (fun x ↦ α * qhoGroundX 0 x) =
        spatialInner (fun x ↦ (qhoPotential x 0 : ℂ) * qhoGroundX 0 x) (qhoGroundX 0) := by
      have h1 : (fun x ↦ α * (qhoPotential x 0 : ℂ) * qhoGroundX 0 x) =
          α • fun x ↦ (qhoPotential x 0 : ℂ) * qhoGroundX 0 x := by
        ext x; simp [smul_eq_mul, mul_assoc]
      have h2 : (fun x ↦ α * qhoGroundX 0 x) = α • qhoGroundX 0 := rfl
      rw [h1, h2, spatialInner_smul_left, spatialInner_smul_right, ← mul_assoc, hα, one_mul]
    have hs2 : randomInner gaussDensity1D (fun ξ ↦ β * qhoGroundW 0 ξ)
        (fun ξ ↦ β * qhoGroundW 0 ξ) = 1 := by
      change randomInner gaussDensity1D (β • qhoGroundW 0) (β • qhoGroundW 0) = 1
      rw [randomInner_smul_left, randomInner_smul_right, isRandomOrthonormal_qhoGroundW.2 0 0]
      simp only [↓reduceIte, mul_one]; exact hβ
    rw [hs1, hs2, mul_one]
  rw [hD22, mul_one, ← hL 0]; exact hcomb 0

end Papers.arxiv_2602_06808
