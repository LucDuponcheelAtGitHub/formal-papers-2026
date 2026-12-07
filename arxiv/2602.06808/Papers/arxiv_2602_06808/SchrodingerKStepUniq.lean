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

public import Papers.arxiv_2602_06808.SchrodingerQHO
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# 1D Finite-Energy Uniqueness for the QHO $K$-Step PDE and Scalar ODEs

This module establishes the finite-energy $L^2$-flux uniqueness theorem for the 1D quantum harmonic
oscillator (QHO) $K$-step PDE and an integrating-factor uniqueness lemma for complex scalar linear
ODEs. These analytical results underpin the Erratum 3 witness theorem for Algorithm 2 of
`arXiv:2602.06808v2` in `Papers.«arxiv-2602.06808».SchrodingerErratum`. All statements are proved
in Lean under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2602.06808».to1D`: canonical isometric embedding `ℝ → EuclideanSpace ℝ (Fin 1)`.
* `Papers.«arxiv-2602.06808».IsFiniteEnergyQHO_KStep`: finite-energy $L^2$, $C^1_0(\mathbb{R})$
  spatial decay, and time-uniform integrable Hamiltonian domination predicate for the 1D QHO
  $K$-step PDE.
* `Papers.«arxiv-2602.06808».isFiniteEnergyQHO_KStep_const_mul`: verification of
  `IsFiniteEnergyQHO_KStep` for scalar-multiple QHO eigenstate evolutions.
* `Papers.«arxiv-2602.06808».ode_scalar_exp_unique`: integrating-factor uniqueness for scalar linear
  ODEs `S'(t) = a S(t)` on `[t₀, t₁]`.
* `Papers.«arxiv-2602.06808».schrodingerKStep_qho_unique_of_energy`: $L^2$ energy-conservation
  uniqueness for any finite-energy $C^2$ solution of the 1D QHO $K$-step PDE.

## Source correspondence

* Analytical infrastructure supporting the 1D QHO Erratum 3 witness for Algorithm 2
  (`DLR.tex`, line 451) in `SchrodingerErratum.lean`.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal ComplexConjugate Topology InnerProductSpace

namespace Papers.arxiv_2602_06808

/-! ### 1. 1D coordinate embedding and finite-energy regularity predicate -/

/-- Canonical embedding `ℝ → EuclideanSpace ℝ (Fin 1)` sending `y` to the 1-vector `(y)`. -/
noncomputable def to1D (y : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ ↦ y)

theorem to1D_def (y : ℝ) : to1D y = WithLp.toLp 2 (fun _ ↦ y) := rfl

lemma to1D_eq_smul (y : ℝ) :
    to1D y = y • (EuclideanSpace.basisFun (Fin 1) ℝ 0) := by
  ext i; fin_cases i
  simp [to1D, EuclideanSpace.basisFun_apply]

lemma to1D_ofLp (x : EuclideanSpace ℝ (Fin 1)) : to1D (x.ofLp 0) = x := by
  ext i; fin_cases i; rfl

lemma norm_sq_to1D (y : ℝ) : ‖to1D y‖ ^ 2 = y ^ 2 := by
  rw [to1D, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
  simp [Real.norm_eq_abs]

lemma continuous_to1D : Continuous to1D := by
  have heq : to1D = fun y : ℝ ↦ y • (EuclideanSpace.basisFun (Fin 1) ℝ 0) :=
    funext to1D_eq_smul
  rw [heq]; exact continuous_id.smul continuous_const

lemma contDiff_to1D : ContDiff ℝ 2 to1D := by
  have heq : to1D = fun y : ℝ ↦ y • (EuclideanSpace.basisFun (Fin 1) ℝ 0) :=
    funext to1D_eq_smul
  rw [heq]; exact contDiff_id.smul contDiff_const

lemma hasDerivAt_to1D (y : ℝ) :
    HasDerivAt to1D (EuclideanSpace.basisFun (Fin 1) ℝ 0) y := by
  have hs : HasDerivAt (fun s : ℝ ↦ s • (EuclideanSpace.basisFun (Fin 1) ℝ 0))
      ((1 : ℝ) • (EuclideanSpace.basisFun (Fin 1) ℝ 0)) y :=
    (hasDerivAt_id' y).smul_const (EuclideanSpace.basisFun (Fin 1) ℝ 0)
  refine (hs.congr_of_eventuallyEq (Eventually.of_forall fun s ↦
    to1D_eq_smul s)).congr_deriv ?_
  rw [one_smul]

lemma laplacian_eq_deriv_deriv_to1D {f : EuclideanSpace ℝ (Fin 1) → ℂ}
    (hf : ContDiff ℝ 2 f) (y : ℝ) :
    Laplacian.laplacian f (to1D y) = deriv (deriv (fun r ↦ f (to1D r))) y := by
  set b := EuclideanSpace.basisFun (Fin 1) ℝ
  have h1 : ∀ r : ℝ, deriv (fun s ↦ f (to1D s)) r = fderiv ℝ f (to1D r) (b 0) := fun r ↦ by
    have hcomp :=
      (hf.differentiable (by norm_num) (to1D r)).hasFDerivAt.comp_hasDerivAt r (hasDerivAt_to1D r)
    exact hcomp.deriv
  have h2 : deriv (fun r ↦ fderiv ℝ f (to1D r) (b 0)) y =
      fderiv ℝ (fun z ↦ fderiv ℝ f z (b 0)) (to1D y) (b 0) := by
    have hf' : Differentiable ℝ (fun z ↦ fderiv ℝ f z (b 0)) :=
      ((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero).clm_apply
        (differentiable_const _)
    exact ((hf' (to1D y)).hasFDerivAt.comp_hasDerivAt y (hasDerivAt_to1D y)).deriv
  have hlap := TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero (to1D y))
  rw [Fin.sum_univ_one] at hlap
  rw [hlap, ← h2]
  exact congrArg (deriv · y) (funext h1).symm

/-- Finite-energy regularity predicate on an intermediate `K`-step PDE trajectory `K(t, ·)` on
`[t₀, t₁]`: `K t ∈ L²(ℝ¹)`, both `K t` and its spatial derivative `∂_x K(t, ·)` vanish at `±∞`
(`C¹₀(ℝ)` decay, ensuring vanishing probability flux across `±R` even for differences), and
`‖K(t, x)‖² + ‖H K(t, x)‖²` admits a time-uniform integrable dominator on `ℝ`. -/
def IsFiniteEnergyQHO_KStep (t₀ t₁ : ℝ) (K : ℝ → EuclideanSpace ℝ (Fin 1) → ℂ) : Prop :=
  (∀ t ∈ Set.Icc t₀ t₁, MemLp (K t) 2 volume) ∧
  (∀ t ∈ Set.Icc t₀ t₁,
    Tendsto (fun y : ℝ ↦ K t (to1D y)) atTop (𝓝 0) ∧
    Tendsto (fun y : ℝ ↦ K t (to1D y)) atBot (𝓝 0) ∧
    Tendsto (fun y : ℝ ↦ deriv (fun r ↦ K t (to1D r)) y) atTop (𝓝 0) ∧
    Tendsto (fun y : ℝ ↦ deriv (fun r ↦ K t (to1D r)) y) atBot (𝓝 0)) ∧
  ∃ B : ℝ → ℝ, Integrable B volume ∧ ∀ t ∈ Set.Icc t₀ t₁, ∀ y : ℝ,
    ‖K t (to1D y)‖ ^ 2 +
      ‖-(((1 ^ 2 / 2 : ℝ) : ℂ) * Laplacian.laplacian (K t) (to1D y)) +
        (qhoPotential (to1D y) 0 : ℂ) * K t (to1D y)‖ ^ 2 ≤ B y

theorem isFiniteEnergyQHO_KStep_def (t₀ t₁ : ℝ) (K : ℝ → EuclideanSpace ℝ (Fin 1) → ℂ) :
    IsFiniteEnergyQHO_KStep t₀ t₁ K =
      ((∀ t ∈ Set.Icc t₀ t₁, MemLp (K t) 2 volume) ∧
      (∀ t ∈ Set.Icc t₀ t₁,
        Tendsto (fun y : ℝ ↦ K t (to1D y)) atTop (𝓝 0) ∧
        Tendsto (fun y : ℝ ↦ K t (to1D y)) atBot (𝓝 0) ∧
        Tendsto (fun y : ℝ ↦ deriv (fun r ↦ K t (to1D r)) y) atTop (𝓝 0) ∧
        Tendsto (fun y : ℝ ↦ deriv (fun r ↦ K t (to1D r)) y) atBot (𝓝 0)) ∧
      ∃ B : ℝ → ℝ, Integrable B volume ∧ ∀ t ∈ Set.Icc t₀ t₁, ∀ y : ℝ,
        ‖K t (to1D y)‖ ^ 2 +
          ‖-(((1 ^ 2 / 2 : ℝ) : ℂ) * Laplacian.laplacian (K t) (to1D y)) +
            (qhoPotential (to1D y) 0 : ℂ) * K t (to1D y)‖ ^ 2 ≤ B y) := rfl

private lemma tendsto_exp_neg_mul_sq_atTop {b : ℝ} (hb : 0 < b) :
    Tendsto (fun y : ℝ ↦ Real.exp (-b * y ^ 2)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun y : ℝ ↦ b * y ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).const_mul_atTop hb
  have h2 := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h1)
  simpa only [Function.comp_def, neg_mul] using h2

private lemma tendsto_exp_neg_mul_sq_atBot {b : ℝ} (hb : 0 < b) :
    Tendsto (fun y : ℝ ↦ Real.exp (-b * y ^ 2)) atBot (𝓝 0) := by
  have h2 := (tendsto_exp_neg_mul_sq_atTop hb).comp tendsto_neg_atBot_atTop
  simpa only [Function.comp_def, neg_sq] using h2

/-- Any phase-rotated scalar multiple `c₀ * exp(-i(t - t₀)/2) * qhoGroundX 0` satisfies
`IsFiniteEnergyQHO_KStep`. -/
theorem isFiniteEnergyQHO_KStep_const_mul (t₀ t₁ : ℝ) (c₀ : ℂ) :
    IsFiniteEnergyQHO_KStep t₀ t₁
      (fun t x ↦ c₀ * Complex.exp (-Complex.I * ((t - t₀ : ℝ) : ℂ) / 2) * qhoGroundX 0 x) := by
  refine ⟨fun t _ ↦ ?_, fun t _ ↦ ?_, fun y ↦ 2 * ‖c₀‖ ^ 2 * gaussDensity1D (to1D y), ?_, ?_⟩
  · simpa only [mul_assoc] using (isSpatialOrthonormal_qhoGroundX.memLp 0).const_mul
      (c₀ * Complex.exp (-Complex.I * ((t - t₀ : ℝ) : ℂ) / 2))
  · let phase : ℂ := c₀ * Complex.exp (-Complex.I * ((t - t₀ : ℝ) : ℂ) / 2)
    have hK_eq : (fun r ↦ phase * qhoGroundX 0 (to1D r)) =
        fun r ↦ phase * ((Real.pi ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
          ((Real.exp (-(1 / 2 : ℝ) * r ^ 2) : ℝ) : ℂ) := funext fun r ↦ by
      simp only [qhoGroundX_def, norm_sq_to1D, Complex.ofReal_mul]
      have harg : -r ^ 2 / 2 = -(1 / 2 : ℝ) * r ^ 2 := by ring
      rw [harg]; ring
    have hK_top : Tendsto (fun y : ℝ ↦ phase * qhoGroundX 0 (to1D y)) atTop (𝓝 0) := by
      rw [hK_eq]
      have h0 : Tendsto (fun y : ℝ ↦ phase * ((Real.pi ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
          ((Real.exp (-(1 / 2 : ℝ) * y ^ 2) : ℝ) : ℂ)) atTop
          (𝓝 (phase * ((Real.pi ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * ((0 : ℝ) : ℂ))) :=
        tendsto_const_nhds.mul
          (Complex.continuous_ofReal.continuousAt.tendsto.comp
            (tendsto_exp_neg_mul_sq_atTop (by norm_num)))
      simpa only [Complex.ofReal_zero, mul_zero] using h0
    have hK_bot : Tendsto (fun y : ℝ ↦ phase * qhoGroundX 0 (to1D y)) atBot (𝓝 0) := by
      rw [hK_eq]
      have h0 : Tendsto (fun y : ℝ ↦ phase * ((Real.pi ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
          ((Real.exp (-(1 / 2 : ℝ) * y ^ 2) : ℝ) : ℂ)) atBot
          (𝓝 (phase * ((Real.pi ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * ((0 : ℝ) : ℂ))) :=
        tendsto_const_nhds.mul
          (Complex.continuous_ofReal.continuousAt.tendsto.comp
            (tendsto_exp_neg_mul_sq_atBot (by norm_num)))
      simpa only [Complex.ofReal_zero, mul_zero] using h0
    have hderiv : ∀ y : ℝ, deriv (fun r ↦ phase * qhoGroundX 0 (to1D r)) y =
        phase * (((-y : ℝ) : ℂ) * qhoGroundX 0 (to1D y)) := fun y ↦ by
      have hsq : HasDerivAt (fun r : ℝ ↦ -r ^ 2 / 2) (-y) y :=
        (((hasDerivAt_pow 2 y).neg).div_const 2).congr_deriv (by ring)
      have hre : HasDerivAt (fun r : ℝ ↦ Real.pi ^ (-(1 / 4 : ℝ)) * Real.exp (-r ^ 2 / 2))
          ((-y) * (Real.pi ^ (-(1 / 4 : ℝ)) * Real.exp (-y ^ 2 / 2))) y :=
        (hsq.exp.const_mul (Real.pi ^ (-(1 / 4 : ℝ)))).congr_deriv (by ring)
      have hcx : HasDerivAt (fun r ↦ qhoGroundX 0 (to1D r))
          (((-y : ℝ) : ℂ) * qhoGroundX 0 (to1D y)) y := by
        have hc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y hre
        refine (hc.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)).congr_deriv ?_
        · simp [qhoGroundX_def, norm_sq_to1D]
        · simp [Complex.ofRealCLM_apply, qhoGroundX_def, norm_sq_to1D]
      exact (hcx.const_mul phase).deriv
    have hbound : ∀ y : ℝ, ‖deriv (fun r ↦ phase * qhoGroundX 0 (to1D r)) y‖ ≤
        ‖phase‖ * Real.pi ^ (-(1 / 4 : ℝ)) * Real.exp (-(1 / 4 : ℝ) * y ^ 2) := fun y ↦ by
      rw [hderiv y, qhoGroundX_def, norm_sq_to1D, norm_mul, norm_mul, norm_mul, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, abs_neg, Real.norm_of_nonneg (by positivity)]
      have hy : |y| ≤ Real.exp (y ^ 2 / 4) := by
        have hlin : |y| ≤ 1 + y ^ 2 / 4 := by
          have hsq : 0 ≤ (|y| - 2) ^ 2 := sq_nonneg _
          nlinarith [sq_abs y]
        exact hlin.trans (by simpa [add_comm] using Real.add_one_le_exp (y ^ 2 / 4))
      have hphase_eq : ‖c₀‖ * ‖Complex.exp (-Complex.I * ((t - t₀ : ℝ) : ℂ) / 2)‖ = ‖phase‖ := by
        simp only [phase, norm_mul]
      calc ‖c₀‖ * ‖Complex.exp (-Complex.I * ((t - t₀ : ℝ) : ℂ) / 2)‖ *
              (|y| * (Real.pi ^ (-(1 / 4 : ℝ)) * Real.exp (-y ^ 2 / 2)))
          = ‖phase‖ * (|y| * (Real.pi ^ (-(1 / 4 : ℝ)) * Real.exp (-y ^ 2 / 2))) := by
              rw [hphase_eq]
        _ ≤ ‖phase‖ * (Real.exp (y ^ 2 / 4) *
              (Real.pi ^ (-(1 / 4 : ℝ)) * Real.exp (-y ^ 2 / 2))) := by gcongr
        _ = ‖phase‖ * Real.pi ^ (-(1 / 4 : ℝ)) *
              (Real.exp (y ^ 2 / 4) * Real.exp (-y ^ 2 / 2)) := by ring
        _ = ‖phase‖ * Real.pi ^ (-(1 / 4 : ℝ)) * Real.exp (-(1 / 4 : ℝ) * y ^ 2) := by
              rw [← Real.exp_add]; congr 2; ring
        _ = ‖c₀‖ * ‖Complex.exp (-Complex.I * ((t - t₀ : ℝ) : ℂ) / 2)‖ *
              Real.pi ^ (-(1 / 4 : ℝ)) * Real.exp (-(1 / 4 : ℝ) * y ^ 2) := by
              rw [hphase_eq]
    have hd_top : Tendsto (fun y : ℝ ↦ deriv (fun r ↦ phase * qhoGroundX 0 (to1D r)) y)
        atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun y ↦ hbound y) ?_
      simpa only [mul_zero] using
        (tendsto_exp_neg_mul_sq_atTop (b := 1 / 4) (by norm_num)).const_mul
          (‖phase‖ * Real.pi ^ (-(1 / 4 : ℝ)))
    have hd_bot : Tendsto (fun y : ℝ ↦ deriv (fun r ↦ phase * qhoGroundX 0 (to1D r)) y)
        atBot (𝓝 0) := by
      refine squeeze_zero_norm (fun y ↦ hbound y) ?_
      simpa only [mul_zero] using
        (tendsto_exp_neg_mul_sq_atBot (b := 1 / 4) (by norm_num)).const_mul
          (‖phase‖ * Real.pi ^ (-(1 / 4 : ℝ)))
    exact ⟨hK_top, hK_bot, hd_top, hd_bot⟩
  · have heq : (fun y : ℝ ↦ 2 * ‖c₀‖ ^ 2 * gaussDensity1D (to1D y)) =
        fun y : ℝ ↦ (2 * ‖c₀‖ ^ 2 * Real.pi ^ (-(1 / 2 : ℝ))) * Real.exp (-(1 : ℝ) * y ^ 2) :=
      funext fun y ↦ by simp only [gaussDensity1D_def, norm_sq_to1D, neg_one_mul]; ring
    rw [heq]
    exact (integrable_exp_neg_mul_sq zero_lt_one).const_mul _
  · intro t _ y
    let phase : ℂ := c₀ * Complex.exp (-Complex.I * ((t - t₀ : ℝ) : ℂ) / 2)
    have hphase_norm : ‖phase‖ = ‖c₀‖ := by
      have harg : -Complex.I * ((t - t₀ : ℝ) : ℂ) / 2 =
          ((-(t - t₀) / 2 : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [show phase = c₀ * Complex.exp (-Complex.I * ((t - t₀ : ℝ) : ℂ) / 2) from rfl,
        norm_mul, harg, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hX_sq : ‖qhoGroundX 0 (to1D y)‖ ^ 2 = gaussDensity1D (to1D y) := by
      rw [qhoGroundX_def, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
        gaussDensity1D_def, norm_sq_to1D]
      have hr1 : (Real.pi ^ (-(1 / 4 : ℝ))) ^ 2 = Real.pi ^ (-(1 / 2 : ℝ)) := by
        rw [sq, ← Real.rpow_add Real.pi_pos]; norm_num
      have hr2 : (Real.exp (-y ^ 2 / 2)) ^ 2 = Real.exp (-y ^ 2) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      rw [hr1, hr2]
    have hK_sq : ‖phase * qhoGroundX 0 (to1D y)‖ ^ 2 = ‖c₀‖ ^ 2 * gaussDensity1D (to1D y) := by
      rw [norm_mul, hphase_norm, mul_pow, hX_sq]
    have hlap : Laplacian.laplacian (fun x ↦ phase * qhoGroundX 0 x) (to1D y) =
        phase * Laplacian.laplacian (qhoGroundX 0) (to1D y) :=
      InnerProductSpace.laplacian_smul (𝕜 := ℂ) phase (contDiff_qhoGroundX 0).contDiffAt
    have hham : -(((1 ^ 2 / 2 : ℝ) : ℂ) * Laplacian.laplacian (fun x ↦ phase * qhoGroundX 0 x)
          (to1D y)) +
        (qhoPotential (to1D y) 0 : ℂ) * (phase * qhoGroundX 0 (to1D y)) =
        ((1 / 2 : ℝ) : ℂ) * (phase * qhoGroundX 0 (to1D y)) := by
      rw [hlap]
      have hsc := congrArg (phase * ·) (hamiltonian_qhoGroundX (to1D y) 0)
      calc -(((1 ^ 2 / 2 : ℝ) : ℂ) * (phase * Laplacian.laplacian (qhoGroundX 0) (to1D y))) +
            (qhoPotential (to1D y) 0 : ℂ) * (phase * qhoGroundX 0 (to1D y))
          = phase * (-(((1 ^ 2 / 2 : ℝ) : ℂ) * Laplacian.laplacian (qhoGroundX 0) (to1D y)) +
              (qhoPotential (to1D y) 0 : ℂ) * qhoGroundX 0 (to1D y)) := by ring
        _ = phase * (((1 / 2 : ℝ) : ℂ) * qhoGroundX 0 (to1D y)) := hsc
        _ = ((1 / 2 : ℝ) : ℂ) * (phase * qhoGroundX 0 (to1D y)) := by ring
    change ‖phase * qhoGroundX 0 (to1D y)‖ ^ 2 +
        ‖-(((1 ^ 2 / 2 : ℝ) : ℂ) * Laplacian.laplacian (fun x ↦ phase * qhoGroundX 0 x)
            (to1D y)) +
          (qhoPotential (to1D y) 0 : ℂ) * (phase * qhoGroundX 0 (to1D y))‖ ^ 2 ≤
      2 * ‖c₀‖ ^ 2 * gaussDensity1D (to1D y)
    have hhalf : ‖((1 / 2 : ℝ) : ℂ) * (phase * qhoGroundX 0 (to1D y))‖ =
        (1 / 2 : ℝ) * ‖phase * qhoGroundX 0 (to1D y)‖ := by
      rw [norm_mul]; norm_num
    rw [hham, hhalf, mul_pow, hK_sq]
    have hgd : 0 ≤ ‖c₀‖ ^ 2 * gaussDensity1D (to1D y) :=
      mul_nonneg (sq_nonneg _) (gaussDensity1D_pos _).le
    linarith

/-! ### 2. `L²` energy-flux uniqueness for the 1D QHO K-step PDE and scalar ODEs -/

/-- Integrating-factor uniqueness for complex scalar linear ODEs `S'(t) = a S(t)` on `[t₀, t₁]`. -/
theorem ode_scalar_exp_unique {t₀ t₁ : ℝ} {a : ℂ} {S : ℝ → ℂ}
    (hS : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt S (a * S t) t) :
    ∀ t ∈ Set.Icc t₀ t₁, S t = Complex.exp (a * ((t - t₀ : ℝ) : ℂ)) * S t₀ := by
  let g : ℝ → ℂ := fun t ↦ Complex.exp (-a * ((t - t₀ : ℝ) : ℂ)) * S t
  have hg : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt g 0 t := fun t ht ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ -a * ((s - t₀ : ℝ) : ℂ)) (-a) t := by
      have hc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).sub_const t₀)
      have hd : HasDerivAt (fun s : ℝ ↦ ((s - t₀ : ℝ) : ℂ)) 1 t := by
        refine (hc.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ rfl)).congr_deriv ?_
        simp only [Complex.ofRealCLM_apply, Complex.ofReal_one]
      simpa only [mul_one] using hd.const_mul (-a)
    have hmul := (hlin.cexp).mul (hS t ht)
    refine hmul.congr_deriv ?_; ring
  have hconst := constant_of_has_deriv_right_zero
    (fun t ht ↦ (hg t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hg t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt)
  intro t ht
  have heq := hconst t ht
  dsimp only [g] at heq
  simp only [sub_self, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at heq
  have hmul := congrArg (Complex.exp (a * ((t - t₀ : ℝ) : ℂ)) * ·) heq
  rw [← mul_assoc, ← Complex.exp_add,
    show a * ((t - t₀ : ℝ) : ℂ) + -a * ((t - t₀ : ℝ) : ℂ) = 0 by ring,
    Complex.exp_zero, one_mul] at hmul
  exact hmul

/-- **1D QHO K-step uniqueness**: any `C²` finite-energy solution `K(t, x)` of the 1D harmonic
oscillator K-step PDE starting at `c₀ * qhoGroundX 0` agrees everywhere on `[t₀, t₁] × ℝ¹` with
`c₀ * exp (-i (t - t₀) / 2) * qhoGroundX 0`. -/
theorem schrodingerKStep_qho_unique_of_energy {t₀ t₁ : ℝ} (ht₀₁ : t₀ ≤ t₁) (c₀ : ℂ)
    {K : ℝ → EuclideanSpace ℝ (Fin 1) → ℂ}
    (hK0 : ∀ x, K t₀ x = c₀ * qhoGroundX 0 x)
    (hK_cd : ∀ t ∈ Set.Icc t₀ t₁, ContDiff ℝ 2 (K t))
    (hK_pde : ∀ t ∈ Set.Icc t₀ t₁, ∀ x, HasDerivAt (fun s ↦ K s x)
      ((1 / Complex.I) *
        (-(((1 ^ 2 / 2 : ℝ) : ℂ) * Laplacian.laplacian (K t) x) +
          (qhoPotential x 0 : ℂ) * K t x)) t)
    (hK_fe : IsFiniteEnergyQHO_KStep t₀ t₁ K) :
    ∀ t ∈ Set.Icc t₀ t₁, ∀ x,
      K t x = c₀ * Complex.exp (-Complex.I * ((t - t₀ : ℝ) : ℂ) / 2) * qhoGroundX 0 x := by
  rcases eq_or_lt_of_le ht₀₁ with rfl | hlt
  · intro t ht x
    have ht0 : t = t₀ := le_antisymm ht.2 ht.1
    subst ht0; simpa using hK0 x
  let K_ex : ℝ → EuclideanSpace ℝ (Fin 1) → ℂ :=
    fun t x ↦ c₀ * Complex.exp (-Complex.I * ((t - t₀ : ℝ) : ℂ) / 2) * qhoGroundX 0 x
  have hKex_fe := isFiniteEnergyQHO_KStep_const_mul t₀ t₁ c₀
  have hKex_cd : ∀ t : ℝ, ContDiff ℝ 2 (K_ex t) := fun t ↦
    contDiff_const.mul (contDiff_qhoGroundX 0)
  have hKex_pde : ∀ t : ℝ, ∀ x, HasDerivAt (fun s ↦ K_ex s x)
      ((1 / Complex.I) *
        (-(((1 ^ 2 / 2 : ℝ) : ℂ) * Laplacian.laplacian (K_ex t) x) +
          (qhoPotential x 0 : ℂ) * K_ex t x)) t := by
    intro t x
    have hlin : HasDerivAt (fun s : ℝ ↦ -Complex.I * ((s - t₀ : ℝ) : ℂ) / 2)
        (-Complex.I / 2) t := by
      have hc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).sub_const t₀)
      have hd : HasDerivAt (fun s : ℝ ↦ ((s - t₀ : ℝ) : ℂ)) 1 t := by
        refine (hc.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ rfl)).congr_deriv ?_
        simp only [Complex.ofRealCLM_apply, Complex.ofReal_one]
      exact ((hd.const_mul (-Complex.I)).div_const 2).congr_deriv (by ring)
    have hhexp := (hlin.cexp.const_mul c₀).mul_const (qhoGroundX 0 x)
    refine hhexp.congr_deriv ?_
    let ph : ℂ := c₀ * Complex.exp (-Complex.I * ((t - t₀ : ℝ) : ℂ) / 2)
    have hlap : Laplacian.laplacian (K_ex t) x = ph * Laplacian.laplacian (qhoGroundX 0) x :=
      InnerProductSpace.laplacian_smul (𝕜 := ℂ) ph (contDiff_qhoGroundX 0).contDiffAt
    rw [hlap]
    have hham := congrArg (ph * ·) (hamiltonian_qhoGroundX x 0)
    have hi : (1 : ℂ) / Complex.I = -Complex.I := by simp
    have hpow : (((1 ^ 2 / 2 : ℝ) : ℂ)) = (1 / 2 : ℂ) := by norm_num
    calc c₀ * (Complex.exp (-Complex.I * ((t - t₀ : ℝ) : ℂ) / 2) * (-Complex.I / 2)) *
          qhoGroundX 0 x
        = (-Complex.I) * (ph * (((1 / 2 : ℝ) : ℂ) * qhoGroundX 0 x)) := by
            dsimp only [ph]; rw [show ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) from by norm_num]; ring
      _ = (1 / Complex.I) * (ph * (-(((1 ^ 2 / 2 : ℝ) : ℂ) * Laplacian.laplacian (qhoGroundX 0) x) +
            (qhoPotential x 0 : ℂ) * qhoGroundX 0 x)) := by rw [← hham, hi]
      _ = _ := by dsimp only [K_ex, ph]; ring
  let w : ℝ → ℝ → ℂ := fun t y ↦ K t (to1D y) - K_ex t (to1D y)
  let dw : ℝ → ℝ → ℂ := fun t y ↦ (1 / Complex.I) *
    (-(((1 ^ 2 / 2 : ℝ) : ℂ) * Laplacian.laplacian (fun x ↦ K t x - K_ex t x) (to1D y)) +
      (qhoPotential (to1D y) 0 : ℂ) * w t y)
  have hlap_sub : ∀ t ∈ Set.Icc t₀ t₁, ∀ x,
      Laplacian.laplacian (fun z ↦ K t z - K_ex t z) x =
        Laplacian.laplacian (K t) x - Laplacian.laplacian (K_ex t) x := by
    intro t ht x
    have heq : (fun z ↦ K t z - K_ex t z) = K t + (-K_ex t) := by ext z; simp [sub_eq_add_neg]
    have hneg_cd : ContDiff ℝ 2 (-K_ex t) := (hKex_cd t).neg
    have hneg : Laplacian.laplacian (-K_ex t) x = -Laplacian.laplacian (K_ex t) x :=
      congr_fun (InnerProductSpace.laplacian_neg (f := K_ex t)) x
    rw [heq, (hK_cd t ht).contDiffAt.laplacian_add hneg_cd.contDiffAt, hneg, sub_eq_add_neg]
  have hdw : ∀ t ∈ Set.Icc t₀ t₁, ∀ y, HasDerivAt (fun s ↦ w s y) (dw t y) t := by
    intro t ht y
    refine ((hK_pde t ht (to1D y)).sub (hKex_pde t (to1D y))).congr_deriv ?_
    simp only [dw, w, hlap_sub t ht (to1D y)]; ring
  let F : ℝ → ℝ → ℝ := fun t y ↦ ‖w t y‖ ^ 2
  let F' : ℝ → ℝ → ℝ := fun t y ↦ 2 * (dw t y * star (w t y)).re
  obtain ⟨B, hB_int, hB_bd⟩ := hK_fe.2.2
  obtain ⟨B_ex, hBex_int, hBex_bd⟩ := hKex_fe.2.2
  let bound : ℝ → ℝ := fun y ↦ 2 * B y + 2 * B_ex y
  have hbound_int : Integrable bound volume := (hB_int.const_mul 2).add (hBex_int.const_mul 2)
  have hF_bd : ∀ t ∈ Set.Icc t₀ t₁, ∀ y, ‖F t y‖ ≤ bound y := by
    intro t ht y
    have hw_sq : ‖w t y‖ ^ 2 ≤ 2 * ‖K t (to1D y)‖ ^ 2 + 2 * ‖K_ex t (to1D y)‖ ^ 2 := by
      have h1 : ‖w t y‖ ≤ ‖K t (to1D y)‖ + ‖K_ex t (to1D y)‖ := norm_sub_le _ _
      have h2 : 0 ≤ (‖K t (to1D y)‖ - ‖K_ex t (to1D y)‖) ^ 2 := sq_nonneg _
      nlinarith [norm_nonneg (w t y), norm_nonneg (K t (to1D y)), norm_nonneg (K_ex t (to1D y))]
    have hK1 := hB_bd t ht y
    have hK2 := hBex_bd t ht y
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1n : 0 ≤ ‖-(((1 ^ 2 / 2 : ℝ) : ℂ) * Laplacian.laplacian (K t) (to1D y)) +
        (qhoPotential (to1D y) 0 : ℂ) * K t (to1D y)‖ ^ 2 := sq_nonneg _
    have h2n : 0 ≤ ‖-(((1 ^ 2 / 2 : ℝ) : ℂ) * Laplacian.laplacian (K_ex t) (to1D y)) +
        (qhoPotential (to1D y) 0 : ℂ) * K_ex t (to1D y)‖ ^ 2 := sq_nonneg _
    change ‖w t y‖ ^ 2 ≤ 2 * B y + 2 * B_ex y
    linarith
  have hF_meas : ∀ t ∈ Set.Icc t₀ t₁, AEStronglyMeasurable (F t) volume := fun t ht ↦
    ((((hK_cd t ht).continuous.comp continuous_to1D).sub
      ((hKex_cd t).continuous.comp continuous_to1D)).norm.pow 2).aestronglyMeasurable
  let E : ℝ → ℝ := fun t ↦ ∫ y : ℝ, F t y
  have hE_cont : ContinuousOn E (Set.Icc t₀ t₁) := by
    refine continuousOn_of_dominated hF_meas
      (fun t ht ↦ Eventually.of_forall fun y ↦ hF_bd t ht y) hbound_int
      (Eventually.of_forall fun y ↦ ?_)
    intro t ht
    have hct : ContinuousWithinAt (fun s ↦ w s y) (Set.Icc t₀ t₁) t :=
      (hdw t ht y).continuousAt.continuousWithinAt
    exact (hct.norm.pow 2)
  have hF_int : ∀ t ∈ Set.Icc t₀ t₁, Integrable (F t) volume := fun t ht ↦
    hbound_int.mono' (hF_meas t ht) (Eventually.of_forall fun y ↦ hF_bd t ht y)
  have hE_deriv : ∀ t ∈ Set.Ioo t₀ t₁, HasDerivAt E 0 t := by
    intro t ht
    have ht_cc : t ∈ Set.Icc t₀ t₁ := Set.Ioo_subset_Icc_self ht
    have hs : Set.Ioo t₀ t₁ ∈ 𝓝 t := Ioo_mem_nhds ht.1 ht.2
    have hFm : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) volume := by
      filter_upwards [hs] with s hs_mem
      exact hF_meas s (Set.Ioo_subset_Icc_self hs_mem)
    have hF'm : AEStronglyMeasurable (F' t) volume := by
      have hlap_c : Continuous (fun y : ℝ ↦ Laplacian.laplacian (fun x ↦ K t x - K_ex t x)
          (to1D y)) :=
        ((hK_cd t ht_cc).sub (hKex_cd t)).continuous_laplacian.comp continuous_to1D
      have hV_c : Continuous (fun y : ℝ ↦ (qhoPotential (to1D y) 0 : ℂ)) :=
        Complex.continuous_ofReal.comp ((continuous_to1D.norm.pow 2).div_const 2 |>.congr fun y ↦
          (qhoPotential_eq_norm_sq (to1D y) 0).symm)
      have hw_c : Continuous (fun y : ℝ ↦ w t y) :=
        ((hK_cd t ht_cc).continuous.comp continuous_to1D).sub
          ((hKex_cd t).continuous.comp continuous_to1D)
      have hdw_c : Continuous (fun y : ℝ ↦ dw t y) :=
        continuous_const.mul ((continuous_const.mul hlap_c).neg.add (hV_c.mul hw_c))
      exact ((continuous_const.mul
        (Complex.continuous_re.comp (hdw_c.mul hw_c.star))).aestronglyMeasurable)
    have hF'_bd : ∀ᵐ y : ℝ, ∀ s ∈ Set.Ioo t₀ t₁, ‖F' s y‖ ≤ bound y := by
      refine Eventually.of_forall fun y s hs_mem ↦ ?_
      have hs_cc := Set.Ioo_subset_Icc_self hs_mem
      have hre : ‖F' s y‖ ≤ 2 * ‖dw s y‖ * ‖w s y‖ := by
        rw [show F' s y = 2 * (dw s y * star (w s y)).re from rfl,
          Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
        calc 2 * |(dw s y * star (w s y)).re|
            ≤ 2 * ‖dw s y * star (w s y)‖ := by gcongr; exact Complex.abs_re_le_norm _
          _ = 2 * ‖dw s y‖ * ‖w s y‖ := by rw [norm_mul, norm_star]; ring
      have ham : 2 * ‖dw s y‖ * ‖w s y‖ ≤ ‖w s y‖ ^ 2 + ‖dw s y‖ ^ 2 := by
        nlinarith [sq_nonneg (‖w s y‖ - ‖dw s y‖)]
      have hdw_norm : ‖dw s y‖ = ‖(-(((1 ^ 2 / 2 : ℝ) : ℂ) * Laplacian.laplacian (K s) (to1D y)) +
            (qhoPotential (to1D y) 0 : ℂ) * K s (to1D y)) -
          (-(((1 ^ 2 / 2 : ℝ) : ℂ) * Laplacian.laplacian (K_ex s) (to1D y)) +
            (qhoPotential (to1D y) 0 : ℂ) * K_ex s (to1D y))‖ := by
        have hinv : ‖(1 : ℂ) / Complex.I‖ = 1 := by simp
        dsimp only [dw, w]
        rw [hlap_sub s hs_cc (to1D y), norm_mul, hinv, one_mul]
        congr 1; ring
      have hdw_sq : ‖dw s y‖ ^ 2 ≤
          2 * ‖-(((1 ^ 2 / 2 : ℝ) : ℂ) * Laplacian.laplacian (K s) (to1D y)) +
              (qhoPotential (to1D y) 0 : ℂ) * K s (to1D y)‖ ^ 2 +
            2 * ‖-(((1 ^ 2 / 2 : ℝ) : ℂ) * Laplacian.laplacian (K_ex s) (to1D y)) +
              (qhoPotential (to1D y) 0 : ℂ) * K_ex s (to1D y)‖ ^ 2 := by
        rw [hdw_norm]
        set a := -(((1 ^ 2 / 2 : ℝ) : ℂ) * Laplacian.laplacian (K s) (to1D y)) +
          (qhoPotential (to1D y) 0 : ℂ) * K s (to1D y)
        set b := -(((1 ^ 2 / 2 : ℝ) : ℂ) * Laplacian.laplacian (K_ex s) (to1D y)) +
          (qhoPotential (to1D y) 0 : ℂ) * K_ex s (to1D y)
        have h1 : ‖a - b‖ ≤ ‖a‖ + ‖b‖ := norm_sub_le _ _
        have h2 : 0 ≤ (‖a‖ - ‖b‖) ^ 2 := sq_nonneg _
        nlinarith [norm_nonneg (a - b), norm_nonneg a, norm_nonneg b]
      have hw_sq : ‖w s y‖ ^ 2 ≤ 2 * ‖K s (to1D y)‖ ^ 2 + 2 * ‖K_ex s (to1D y)‖ ^ 2 := by
        have h1 : ‖w s y‖ ≤ ‖K s (to1D y)‖ + ‖K_ex s (to1D y)‖ := norm_sub_le _ _
        have h2 : 0 ≤ (‖K s (to1D y)‖ - ‖K_ex s (to1D y)‖) ^ 2 := sq_nonneg _
        nlinarith [norm_nonneg (w s y), norm_nonneg (K s (to1D y)), norm_nonneg (K_ex s (to1D y))]
      have h1 := hB_bd s hs_cc y
      have h2 := hBex_bd s hs_cc y
      change ‖F' s y‖ ≤ 2 * B y + 2 * B_ex y
      linarith
    have hF_diff : ∀ᵐ y : ℝ, ∀ s ∈ Set.Ioo t₀ t₁, HasDerivAt (F · y) (F' s y) s := by
      refine Eventually.of_forall fun y s hs_mem ↦ ?_
      have hs_cc := Set.Ioo_subset_Icc_self hs_mem
      have hprod : HasDerivAt (fun r ↦ (w r y * star (w r y)).re)
          ((dw s y * star (w s y) + w s y * star (dw s y)).re) s :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt s ((hdw s hs_cc y).mul (hdw s hs_cc y).star)
      refine (hprod.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)).congr_deriv ?_
      · simp only [F]
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      · rw [Complex.add_re, show w s y * star (dw s y) = star (dw s y * star (w s y)) from by
          simp [mul_comm]]
        rw [Complex.star_def, Complex.conj_re]
        dsimp only [F']; simp only [Complex.star_def]; ring
    obtain ⟨hF'_int, hderiv_E⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hFm
      (hF_int t ht_cc) hF'm hF'_bd hbound_int hF_diff
    have hint_zero : ∫ y : ℝ, F' t y = 0 := by
      let u : ℝ → ℂ := fun y ↦ w t y
      have hu_cd : ContDiff ℝ 2 u := ((hK_cd t ht_cc).sub (hKex_cd t)).comp contDiff_to1D
      have hG_deriv : ∀ y : ℝ, HasDerivAt (fun r ↦ -(deriv u r * star (u r)).im) (F' t y) y := by
        intro y
        have hd1 : HasDerivAt u (deriv u y) y :=
          (hu_cd.differentiable (by norm_num) y).hasDerivAt
        have hd2 : HasDerivAt (deriv u) (deriv (deriv u) y) y :=
          (hu_cd.differentiable_deriv_two y).hasDerivAt
        have hmul := hd2.mul hd1.star
        have him := (-Complex.imCLM).hasFDerivAt.comp_hasDerivAt y hmul
        refine him.congr_deriv ?_
        simp only [neg_apply, Complex.imCLM_apply]
        have him_self : (deriv u y * star (deriv u y)).im = 0 := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_im]
        have hlap_u : Laplacian.laplacian (fun x ↦ K t x - K_ex t x) (to1D y) =
            deriv (deriv u) y :=
          laplacian_eq_deriv_deriv_to1D ((hK_cd t ht_cc).sub (hKex_cd t)) y
        rw [Complex.add_im, him_self, add_zero]
        dsimp only [F', dw]
        rw [hlap_u]
        change -(deriv (deriv u) y * star (u y)).im =
          2 * (((1 / Complex.I) * (-(((1 ^ 2 / 2 : ℝ) : ℂ) * deriv (deriv u) y) +
            (qhoPotential (to1D y) 0 : ℂ) * u y)) * star (u y)).re
        have hreal : u y * star (u y) = ((‖u y‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have hi : (1 : ℂ) / Complex.I = -Complex.I := by simp
        rw [hi]
        have hcomb : (-Complex.I) * (-(((1 ^ 2 / 2 : ℝ) : ℂ) * deriv (deriv u) y) +
            (qhoPotential (to1D y) 0 : ℂ) * u y) * star (u y) =
            (Complex.I / 2) * (deriv (deriv u) y * star (u y)) -
              Complex.I * ((qhoPotential (to1D y) 0 : ℂ) * (u y * star (u y))) := by
          push_cast; ring
        rw [hcomb, hreal, ← Complex.ofReal_mul, Complex.sub_re]
        simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.div_ofNat_re,
          Complex.div_ofNat_im, zero_div, zero_mul, sub_zero, zero_sub, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero]
        ring
      have hF'_cont : Continuous (F' t) := by
        have hlap_c : Continuous (fun y : ℝ ↦ Laplacian.laplacian (fun x ↦ K t x - K_ex t x)
            (to1D y)) :=
          ((hK_cd t ht_cc).sub (hKex_cd t)).continuous_laplacian.comp continuous_to1D
        have hV_c : Continuous (fun y : ℝ ↦ (qhoPotential (to1D y) 0 : ℂ)) :=
          Complex.continuous_ofReal.comp ((continuous_to1D.norm.pow 2).div_const 2 |>.congr fun y ↦
            (qhoPotential_eq_norm_sq (to1D y) 0).symm)
        have hw_c : Continuous (fun y : ℝ ↦ w t y) :=
          ((hK_cd t ht_cc).continuous.comp continuous_to1D).sub
            ((hKex_cd t).continuous.comp continuous_to1D)
        have hdw_c : Continuous (fun y : ℝ ↦ dw t y) :=
          continuous_const.mul ((continuous_const.mul hlap_c).neg.add (hV_c.mul hw_c))
        exact continuous_const.mul (Complex.continuous_re.comp (hdw_c.mul hw_c.star))
      have hftc : ∀ R : ℝ, ∫ y in (-R)..R, F' t y =
          -(deriv u R * star (u R)).im + (deriv u (-R) * star (u (-R))).im := fun R ↦ by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hG_deriv y)
          (hF'_cont.intervalIntegrable (-R) R)]
        ring
      have h_int_lim : Tendsto (fun R : ℝ ↦ ∫ y in (-R)..R, F' t y) atTop
          (𝓝 (∫ y : ℝ, F' t y)) :=
        intervalIntegral_tendsto_integral hF'_int tendsto_neg_atTop_atBot tendsto_id
      have hu_top : Tendsto u atTop (𝓝 0) := by
        simpa only [sub_self] using (hK_fe.2.1 t ht_cc).1.sub (hKex_fe.2.1 t ht_cc).1
      have hu_bot : Tendsto u atBot (𝓝 0) := by
        simpa only [sub_self] using (hK_fe.2.1 t ht_cc).2.1.sub (hKex_fe.2.1 t ht_cc).2.1
      have hdu_eq : deriv u = fun y ↦
          deriv (fun r ↦ K t (to1D r)) y - deriv (fun r ↦ K_ex t (to1D r)) y := funext fun y ↦ by
        have h1 : DifferentiableAt ℝ (fun r ↦ K t (to1D r)) y :=
          ((hK_cd t ht_cc).comp contDiff_to1D).differentiable (by norm_num) y
        have h2 : DifferentiableAt ℝ (fun r ↦ K_ex t (to1D r)) y :=
          ((hKex_cd t).comp contDiff_to1D).differentiable (by norm_num) y
        exact deriv_sub h1 h2
      have hdu_top : Tendsto (deriv u) atTop (𝓝 0) := by
        rw [hdu_eq]
        simpa only [sub_self] using (hK_fe.2.1 t ht_cc).2.2.1.sub (hKex_fe.2.1 t ht_cc).2.2.1
      have hdu_bot : Tendsto (deriv u) atBot (𝓝 0) := by
        rw [hdu_eq]
        simpa only [sub_self] using (hK_fe.2.1 t ht_cc).2.2.2.sub (hKex_fe.2.1 t ht_cc).2.2.2
      have hbd_top : Tendsto (fun R : ℝ ↦ -(deriv u R * star (u R)).im) atTop (𝓝 0) := by
        have hp : Tendsto (fun R : ℝ ↦ deriv u R * star (u R)) atTop (𝓝 (0 * star (0 : ℂ))) :=
          hdu_top.mul (continuous_star.continuousAt.tendsto.comp hu_top)
        rw [star_zero, mul_zero] at hp
        have hm : Tendsto (fun R : ℝ ↦ (deriv u R * star (u R)).im) atTop (𝓝 0) := by
          simpa only [Function.comp_def, Complex.zero_im] using
            Complex.continuous_im.continuousAt.tendsto.comp hp
        simpa only [neg_zero] using hm.neg
      have hbd_bot : Tendsto (fun R : ℝ ↦ (deriv u (-R) * star (u (-R))).im) atTop (𝓝 0) := by
        have hp : Tendsto (fun R : ℝ ↦ deriv u (-R) * star (u (-R))) atTop
            (𝓝 (0 * star (0 : ℂ))) :=
          (hdu_bot.comp tendsto_neg_atTop_atBot).mul
            (continuous_star.continuousAt.tendsto.comp (hu_bot.comp tendsto_neg_atTop_atBot))
        rw [star_zero, mul_zero] at hp
        have hm := Complex.continuous_im.continuousAt.tendsto.comp hp
        simpa only [Function.comp_def, Complex.zero_im] using hm
      have hrhs : Tendsto (fun R : ℝ ↦ ∫ y in (-R)..R, F' t y) atTop (𝓝 0) := by
        simp_rw [hftc]
        simpa only [add_zero] using hbd_top.add hbd_bot
      exact tendsto_nhds_unique h_int_lim hrhs
    rwa [hint_zero] at hderiv_E
  have hE_const : ∀ t ∈ Set.Icc t₀ t₁, E t = 0 := by
    have hE0 : E t₀ = 0 := by
      have hw0 : ∀ y : ℝ, F t₀ y = 0 := fun y ↦ by
        simp [F, w, K_ex, hK0 (to1D y)]
      simp_rw [E, hw0, integral_zero]
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_lt
    · exact hE0
    · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope E (fun _ ↦ 0) ht_lt
        (hE_cont.mono (Set.Icc_subset_Icc_right ht.2))
        (fun s hs ↦ hE_deriv s ⟨hs.1, hs.2.trans_le ht.2⟩)
      have hsub : E t - E t₀ = 0 :=
        (div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr ht_lt.ne')
      linarith
  intro t ht x
  have hcont_F : Continuous (F t) :=
    ((((hK_cd t ht).continuous.comp continuous_to1D).sub
      ((hKex_cd t).continuous.comp continuous_to1D)).norm.pow 2)
  have hae : F t =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (hF_int t ht)).mp (hE_const t ht)
  have h0 := congr_fun ((hcont_F.ae_eq_iff_eq volume continuous_zero).mp hae) (x.ofLp 0)
  have hsq0 : ‖w t (x.ofLp 0)‖ = 0 := sq_eq_zero_iff.mp h0
  have hw0 : w t (x.ofLp 0) = 0 := norm_eq_zero.mp hsq0
  simpa only [w, to1D_ofLp, sub_eq_zero] using hw0

end Papers.arxiv_2602_06808
