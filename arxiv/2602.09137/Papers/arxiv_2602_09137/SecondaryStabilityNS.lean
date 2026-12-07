module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dušan Božić, Anubhav Dwivedi, Mihailo R.
   Jovanović, "From oblique-wave forcing to streak reinforcement: A perturbation-based
   frequency-response framework", arXiv:2602.09137 (v3), https://arxiv.org/abs/2602.09137, DOI:
   https://doi.org/10.1103/sgrw-g148. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_09137.OrrSommerfeldSquire
public import Papers.arxiv_2602_09137.SecondaryStability

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Linearized 3D Navier–Stokes Operator and Lifted Projection for Secondary Stability

Formalization of the 3D incompressible linearized Navier–Stokes equations about the
multi-harmonic spanwise-periodic streaky base flow `U_b(y, z) = U(y) + ∑ u_r(y) cos(r k_{z0} z)`
(`eq.streaky-base`, `eq.app-streaky-base`, Section 5 of Dušan Božić, Anubhav Dwivedi, and
Mihailo R. Jovanović, `arXiv:2602.09137v3`), under standard Lean axioms:

1. **Exact 3D linearized Navier–Stokes operator on Bloch waves (`secStabLinNS`, `secStabDiv`)**:
   Evaluates the 3D velocity-pressure residual
   `∂_t q + (U_b · ∇) q + (q · ∇) U_b - (1/Re) Δ q + ∇ p` and continuity `∇ · q` on
   spatio-temporal Bloch velocity-pressure fields `(q₀, q₁, q₂, p)` built from `blochWaveDecomp`
   (`eq.theta-decomp`) using `blochEnvelope_intertwine_secondOrder` and actual `fderiv`/`deriv`.
2. **Streaky-flow advection asymmetry**:
   Proves that `U_b ∂_x q + v ∂_y U_b` contributes cosine (`cos(r k_{z0} z)`) couplings while
   `w ∂_z U_b = -w ∑ r k_{z0} u_r(y) sin(r k_{z0} z)` contributes skew sine (`sin(r k_{z0} z)`)
   couplings, generating asymmetric Toeplitz blocks `K(+r) ≠ K(-r)` (`Ksin ≠ 0`) whenever
   `1 ≤ r`, `k_{z0} ≠ 0`, and `u_r(y) ≠ 0`, and collapsing to `liftedHarmonicDiag` when `uH = 0`.
3. **Period projection, vertical Fourier symbol, and genuine clamped channel Bloch witness**:
   Proves the `[0, 2π / k_{z0}]` Bloch period projection of the `(4 × 4)` 3D linearized
   Navier–Stokes + continuity operator splits into `secStabModeUncoupledAction` plus the
   asymmetric block-Toeplitz coupling `asymMultiHarmonicCoupling`, bridges vertical Fourier modes
   `e^{i k_y y}` directly to `liftedSecStabOp` with `secStabUncoupledBlock` (with `i k_y` in
   `(1, 3)` and `(3, 1)`), proves laminar decoupling (`uH = 0`), and constructs a genuine
   divergence-free clamped channel Bloch witness (`clampedQuartic`) on `channelSlab` around
   Poiseuille streaky flow (`Re ≠ 0`, `α_x ≠ 0`, `k_{z0} ≠ 0`).

## Main declarations

* `blochVelocityField`, `blochPressureField`, `streakyBaseDerivY`, `streakyBaseDerivZ`,
  `secStabLinNS`, `secStabDiv`, `secStabFullOp`, `secStabModeUncoupledAction`,
  `secStabUncoupledBlock`, `secStabCosBlock`, `secStabSinBlock`,
  `secStabLinNS_eq_blochEnvelope_sum`, `secStabDiv_eq_blochEnvelope`,
  `secStabSinBlock_asym_of_ne_zero`, `secStabFullOp_proj_eq_liftedSecStabOp`,
  `secStabFullOp_laminar_decouples`,
  `secStabModeUncoupledAction_fourierY_eq_secStabUncoupledBlock`,
  `secStabFullOp_proj_fourierY_eq_liftedSecStabOp`,
  `secStabFullOp_fourierY_laminar_decouples`, `secStabUncoupledBlock_fourierY_nonvacuous`,
  `clampedBlochWitness_solves_channel_ns`.

## Source correspondence

* Section 5 (`\label{sec.sec-instab}`, `\label{eq.streaky-base}`, `\label{eq.theta-decomp}`,
  lifting representation, and Section 5.1 `\label{eq.app-streaky-base}`) of `arXiv:2602.09137v3`.

-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2602_09137

open Complex Filter MeasureTheory Set
open scoped BigOperators Matrix Topology

section SecondaryStabilityNS

/-- Three-dimensional complex velocity component `q_a(x, y, z, t)` of a truncated Bloch-wave
decomposition (`eq.theta-decomp`). -/
def blochVelocityComp (M : ℕ) (lam : ℂ) (αx γ kz0 : ℝ) (q : ℤ → Fin 3 → ℝ → ℂ)
    (a : Fin 3) (x y z t : ℝ) : ℂ :=
  blochWaveDecomp M lam αx γ kz0 (fun m s ↦ q m a s) x y z t

/-- Three-dimensional complex velocity vector `q(x, y, z, t) : Fin 3 → ℂ` in the Bloch-wave
decomposition (`eq.theta-decomp`). -/
def blochVelocityField (M : ℕ) (lam : ℂ) (αx γ kz0 : ℝ) (q : ℤ → Fin 3 → ℝ → ℂ)
    (x y z t : ℝ) : Fin 3 → ℂ :=
  fun a ↦ blochVelocityComp M lam αx γ kz0 q a x y z t

/-- Scalar Bloch pressure field `p(x, y, z, t) : ℂ` sharing the spatio-temporal Bloch phase
`e^{λ t + i(α_x x + γ z)}` (`eq.theta-decomp`). -/
def blochPressureField (M : ℕ) (lam : ℂ) (αx γ kz0 : ℝ) (p : ℤ → ℝ → ℂ)
    (x y z t : ℝ) : ℂ :=
  blochWaveDecomp M lam αx γ kz0 p x y z t

/-- Pointwise evaluation formula for `blochVelocityField`. -/
@[simp, grind =]
theorem blochVelocityField_apply (M : ℕ) (lam : ℂ) (αx γ kz0 : ℝ)
    (q : ℤ → Fin 3 → ℝ → ℂ) (x y z t : ℝ) (a : Fin 3) :
    blochVelocityField M lam αx γ kz0 q x y z t a =
      blochWaveDecomp M lam αx γ kz0 (fun m s ↦ q m a s) x y z t := rfl

/-- Pointwise evaluation formula for `blochPressureField`. -/
@[simp, grind =]
theorem blochPressureField_apply (M : ℕ) (lam : ℂ) (αx γ kz0 : ℝ)
    (p : ℤ → ℝ → ℂ) (x y z t : ℝ) :
    blochPressureField M lam αx γ kz0 p x y z t =
      blochWaveDecomp M lam αx γ kz0 p x y z t := rfl

/-- Wall-normal derivative `∂_y U_b(y, z) = U'(y) + ∑_{r=1}^{N_s} u_r'(y) cos(r k_{z0} z)` of
the multi-harmonic streaky base flow `multiHarmonicStreakyFlow`. -/
def streakyBaseDerivY (U : ℝ → ℝ) (uH : ℕ → ℝ → ℝ) (Ns : ℕ) (kz0 y z : ℝ) : ℝ :=
  deriv U y + ∑ r ∈ Finset.Icc 1 Ns, deriv (uH r) y * Real.cos ((r : ℝ) * kz0 * z)

/-- Spanwise derivative `∂_z U_b(y, z) = -∑_{r=1}^{N_s} r k_{z0} u_r(y) sin(r k_{z0} z)` of the
multi-harmonic streaky base flow `multiHarmonicStreakyFlow`. -/
def streakyBaseDerivZ (uH : ℕ → ℝ → ℝ) (Ns : ℕ) (kz0 y z : ℝ) : ℝ :=
  -∑ r ∈ Finset.Icc 1 Ns, (r : ℝ) * kz0 * uH r y * Real.sin ((r : ℝ) * kz0 * z)

/-- Exact wall-normal partial derivative of `multiHarmonicStreakyProfile`. -/
theorem hasDerivAt_multiHarmonicStreakyProfile_y {U : ℝ → ℝ} {uH : ℕ → ℝ → ℝ} (Ns : ℕ)
    (kz0 y z : ℝ) (hU : DifferentiableAt ℝ U y)
    (huH : ∀ r ∈ Finset.Icc 1 Ns, DifferentiableAt ℝ (uH r) y) :
    HasDerivAt (fun s ↦ multiHarmonicStreakyProfile U uH Ns kz0 s z)
      (streakyBaseDerivY U uH Ns kz0 y z) y := by
  have hs := HasDerivAt.fun_sum (u := Finset.Icc 1 Ns) fun r hr ↦
    (huH r hr).hasDerivAt.mul_const (Real.cos ((r : ℝ) * kz0 * z))
  exact hU.hasDerivAt.fun_add hs

/-- Exact spanwise partial derivative of `multiHarmonicStreakyProfile`. -/
theorem hasDerivAt_multiHarmonicStreakyProfile_z (U : ℝ → ℝ) (uH : ℕ → ℝ → ℝ) (Ns : ℕ)
    (kz0 y z : ℝ) :
    HasDerivAt (fun s ↦ multiHarmonicStreakyProfile U uH Ns kz0 y s)
      (streakyBaseDerivZ uH Ns kz0 y z) z := by
  have hs : HasDerivAt (fun s ↦ ∑ r ∈ Finset.Icc 1 Ns, uH r y * Real.cos ((r : ℝ) * kz0 * s))
      (∑ r ∈ Finset.Icc 1 Ns, uH r y * (-Real.sin ((r : ℝ) * kz0 * z) * ((r : ℝ) * kz0))) z :=
    HasDerivAt.fun_sum fun r _ ↦ by
      have hc : HasDerivAt (fun s : ℝ ↦ Real.cos ((r : ℝ) * kz0 * s))
          (-Real.sin ((r : ℝ) * kz0 * z) * ((r : ℝ) * kz0)) z :=
        (Real.hasDerivAt_cos _).comp z (by simpa using (hasDerivAt_id' z).const_mul ((r : ℝ) * kz0))
      exact hc.const_mul (uH r y)
  have htot := (hasDerivAt_const z (U y)).fun_add hs
  rw [zero_add] at htot
  convert htot using 1
  · rfl
  · rw [streakyBaseDerivZ, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by ring

private lemma fderiv_multiHarmonicStreakyFlow_single {U : ℝ → ℝ} {uH : ℕ → ℝ → ℝ} (Ns : ℕ) (kz0 : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (hU : DifferentiableAt ℝ U (x 1))
    (huH : ∀ r ∈ Finset.Icc 1 Ns, DifferentiableAt ℝ (uH r) (x 1)) (b : Fin 3) :
    fderiv ℝ (multiHarmonicStreakyFlow U uH Ns kz0) x (EuclideanSpace.single b (1 : ℝ)) =
      (if b = 1 then streakyBaseDerivY U uH Ns kz0 (x 1) (x 2)
       else if b = 2 then streakyBaseDerivZ uH Ns kz0 (x 1) (x 2)
       else 0) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
  let p₁ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)
  let p₂ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)
  have hU_d := hU.hasDerivAt.comp_hasFDerivAt x p₁.hasFDerivAt
  have hterm : ∀ r ∈ Finset.Icc 1 Ns,
      ∃ Lr : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ,
        HasFDerivAt (fun x' : EuclideanSpace ℝ (Fin 3) ↦
          uH r (p₁ x') * Real.cos ((r : ℝ) * kz0 * p₂ x')) Lr x ∧
        Lr (EuclideanSpace.single b (1 : ℝ)) =
          if b = 1 then deriv (uH r) (x 1) * Real.cos ((r : ℝ) * kz0 * x 2)
          else if b = 2 then -((r : ℝ) * kz0 * uH r (x 1) * Real.sin ((r : ℝ) * kz0 * x 2))
          else 0 := fun r hr ↦ by
    have hu_d := (huH r hr).hasDerivAt.comp_hasFDerivAt x p₁.hasFDerivAt
    have hcos_1 : HasDerivAt (fun t : ℝ ↦ Real.cos ((r : ℝ) * kz0 * t))
        (-Real.sin ((r : ℝ) * kz0 * x 2) * ((r : ℝ) * kz0)) (x 2) :=
      (Real.hasDerivAt_cos _).comp (x 2)
        (by simpa using ((hasDerivAt_id' (x 2)).const_mul ((r : ℝ) * kz0)))
    have hcos_d := hcos_1.comp_hasFDerivAt x p₂.hasFDerivAt
    refine ⟨_, hu_d.mul hcos_d, ?_⟩
    rcases eq_or_ne b 0 with rfl | hb0
    · have hp1 : p₁ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) = 0 := by simp [p₁]
      have hp2 : p₂ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) = 0 := by simp [p₂]
      simp [hp1, hp2]
    · rcases eq_or_ne b 1 with rfl | hb1
      · have hp1 : p₁ (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) = 1 := by simp [p₁]
        have hp2 : p₂ (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) = 0 := by simp [p₂]
        have hpx : p₂ x = x 2 := rfl
        change ((uH r (p₁ x)) * (-Real.sin ((r : ℝ) * kz0 * x 2) * ((r : ℝ) * kz0) *
            p₂ (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))) +
            Real.cos ((r : ℝ) * kz0 * p₂ x) *
              (deriv (uH r) (x 1) * p₁ (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)))) = _
        rw [hp1, hp2, hpx]
        simp only [↓reduceIte]
        ring
      · have hb2 : b = 2 := by omega
        subst hb2
        have hp1 : p₁ (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = 0 := by simp [p₁]
        have hp2 : p₂ (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = 1 := by simp [p₂]
        change ((uH r (p₁ x)) * (-Real.sin ((r : ℝ) * kz0 * x 2) * ((r : ℝ) * kz0) *
            p₂ (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) +
            Real.cos ((r : ℝ) * kz0 * p₂ x) *
              (deriv (uH r) (x 1) * p₁ (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))) = _
        have hpx1 : p₁ x = x 1 := rfl
        rw [hp1, hp2, hpx1]
        simp only [hb1, ↓reduceIte]
        ring
  choose Lr hLr_d hLr_b using hterm
  have hsum_d := HasFDerivAt.fun_sum (u := (Finset.Icc 1 Ns).attach)
    fun (r : {r // r ∈ Finset.Icc 1 Ns}) _ ↦ hLr_d r.1 r.2
  have htot := (hU_d.fun_add hsum_d).smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
  have hfun : (fun x' : EuclideanSpace ℝ (Fin 3) ↦
      ((U ∘ ⇑p₁) x' + ∑ r ∈ (Finset.Icc 1 Ns).attach,
        uH r.1 (p₁ x') * Real.cos ((r.1 : ℝ) * kz0 * p₂ x')) •
        EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) =
      multiHarmonicStreakyFlow U uH Ns kz0 := by
    ext x' i
    simp only [Function.comp_apply, multiHarmonicStreakyFlow_apply,
      multiHarmonicStreakyProfile_apply, PiLp.smul_apply, smul_eq_mul]
    change (U (x' 1) + ∑ r ∈ (Finset.Icc 1 Ns).attach,
        uH r.1 (x' 1) * Real.cos ((r.1 : ℝ) * kz0 * x' 2)) *
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) i = _
    rw [Finset.sum_attach (Finset.Icc 1 Ns)
      (fun r ↦ uH r (x' 1) * Real.cos ((r : ℝ) * kz0 * x' 2))]
  rw [hfun] at htot
  rw [htot.fderiv]
  simp only [ContinuousLinearMap.smulRight_apply, add_apply,
    smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul]
  congr 1
  rcases eq_or_ne b 0 with rfl | hb0
  · have hp1 : p₁ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) = 0 := by simp [p₁]
    change deriv U (x 1) * p₁ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) +
        ∑ r ∈ (Finset.Icc 1 Ns).attach,
          Lr r.1 r.2 (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) = _
    rw [hp1, mul_zero, zero_add, Finset.sum_eq_zero]
    · simp
    · intro r _; exact hLr_b r.1 r.2
  · rcases eq_or_ne b 1 with rfl | hb1
    · have hp1 : p₁ (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) = 1 := by simp [p₁]
      change deriv U (x 1) * p₁ (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) +
          ∑ r ∈ (Finset.Icc 1 Ns).attach,
            Lr r.1 r.2 (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) = _
      rw [hp1, mul_one, streakyBaseDerivY]
      simp only [↓reduceIte]
      congr 1
      rw [← Finset.sum_attach (Finset.Icc 1 Ns)
        (fun r ↦ deriv (uH r) (x 1) * Real.cos ((r : ℝ) * kz0 * x 2))]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      exact (hLr_b r.1 r.2).trans (by simp)
    · have hb2 : b = 2 := by omega
      subst hb2
      have hp1 : p₁ (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = 0 := by simp [p₁]
      change deriv U (x 1) * p₁ (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) +
          ∑ r ∈ (Finset.Icc 1 Ns).attach,
            Lr r.1 r.2 (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = _
      rw [hp1, mul_zero, zero_add, streakyBaseDerivZ, ← Finset.sum_neg_distrib]
      simp only [hb1, ↓reduceIte]
      rw [← Finset.sum_attach (Finset.Icc 1 Ns)
        (fun r ↦ -((r : ℝ) * kz0 * uH r (x 1) * Real.sin ((r : ℝ) * kz0 * x 2)))]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      exact (hLr_b r.1 r.2).trans (by simp [hb1])

/-- Exact wall-normal `fderiv` of `multiHarmonicStreakyFlow` along `e₁`, equaling
`(streakyBaseDerivY, 0, 0)`. -/
theorem fderiv_multiHarmonicStreakyFlow_e1 {U : ℝ → ℝ} {uH : ℕ → ℝ → ℝ} (Ns : ℕ) (kz0 : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (hU : DifferentiableAt ℝ U (x 1))
    (huH : ∀ r ∈ Finset.Icc 1 Ns, DifferentiableAt ℝ (uH r) (x 1)) :
    fderiv ℝ (multiHarmonicStreakyFlow U uH Ns kz0) x (EuclideanSpace.single (1 : Fin 3) 1) =
      streakyBaseDerivY U uH Ns kz0 (x 1) (x 2) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
  simpa using fderiv_multiHarmonicStreakyFlow_single Ns kz0 x hU huH 1

/-- Exact spanwise `fderiv` of `multiHarmonicStreakyFlow` along `e₂`, equaling
`(streakyBaseDerivZ, 0, 0)`. -/
theorem fderiv_multiHarmonicStreakyFlow_e2 {U : ℝ → ℝ} {uH : ℕ → ℝ → ℝ} (Ns : ℕ) (kz0 : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (hU : DifferentiableAt ℝ U (x 1))
    (huH : ∀ r ∈ Finset.Icc 1 Ns, DifferentiableAt ℝ (uH r) (x 1)) :
    fderiv ℝ (multiHarmonicStreakyFlow U uH Ns kz0) x (EuclideanSpace.single (2 : Fin 3) 1) =
      streakyBaseDerivZ uH Ns kz0 (x 1) (x 2) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
  simpa using fderiv_multiHarmonicStreakyFlow_single Ns kz0 x hU huH 2

/-- Exact 3D `(q · ∇) U_b` directional derivative identity on `EuclideanSpace ℝ (Fin 3)` for a
real fluctuation field `q`: equals `(q 1 * streakyBaseDerivY + q 2 * streakyBaseDerivZ, 0, 0)`. -/
theorem directionalConvection_multiHarmonicStreakyFlow_left {U : ℝ → ℝ} {uH : ℕ → ℝ → ℝ}
    (Ns : ℕ) (kz0 : ℝ) (q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (hU : DifferentiableAt ℝ U (x 1))
    (huH : ∀ r ∈ Finset.Icc 1 Ns, DifferentiableAt ℝ (uH r) (x 1)) :
    TauCeti.PDE.directionalConvection q (multiHarmonicStreakyFlow U uH Ns kz0) x =
      (q x 1 * streakyBaseDerivY U uH Ns kz0 (x 1) (x 2) +
        q x 2 * streakyBaseDerivZ uH Ns kz0 (x 1) (x 2)) •
          EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
  have hfd_e0 : fderiv ℝ (multiHarmonicStreakyFlow U uH Ns kz0) x
      (EuclideanSpace.single (0 : Fin 3) 1) = 0 := by
    simpa using fderiv_multiHarmonicStreakyFlow_single Ns kz0 x hU huH 0
  have hdecomp : q x = q x 0 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      q x 1 • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
      q x 2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
    ext i; fin_cases i <;> simp
  rw [TauCeti.PDE.directionalConvection_apply]
  conv_lhs => rw [hdecomp]
  rw [map_add, map_add, map_smul, map_smul, map_smul, hfd_e0,
    fderiv_multiHarmonicStreakyFlow_e1 Ns kz0 x hU huH,
    fderiv_multiHarmonicStreakyFlow_e2 Ns kz0 x hU huH, smul_zero, zero_add,
    smul_smul, smul_smul, ← add_smul]

/-- **3D Linearized Navier–Stokes momentum operator around `multiHarmonicStreakyFlow`**:
for a velocity-pressure pair `(q, p)`, computes component `a ∈ Fin 3` of
`∂_t q + (U_b · ∇) q + (q · ∇) U_b - (1/Re) Δ q + ∇ p` at `(x, y, z, t)` where
`U_b = multiHarmonicStreakyFlow U uH Ns kz0`. -/
def secStabLinNS (Re : ℝ) (U : ℝ → ℝ) (uH : ℕ → ℝ → ℝ) (Ns : ℕ) (kz0 : ℝ)
    (q : ℝ → ℝ → ℝ → ℝ → Fin 3 → ℂ) (p : ℝ → ℝ → ℝ → ℝ → ℂ)
    (x y z t : ℝ) (a : Fin 3) : ℂ :=
  let Ub : ℂ := (multiHarmonicStreakyProfile U uH Ns kz0 y z : ℂ)
  let dUdy : ℂ := (streakyBaseDerivY U uH Ns kz0 y z : ℂ)
  let dUdz : ℂ := (streakyBaseDerivZ uH Ns kz0 y z : ℂ)
  let dqdt := deriv (fun s ↦ q x y z s a) t
  let dqdx := deriv (fun s ↦ q s y z t a) x
  let d2qdx2 := deriv (fun s ↦ deriv (fun s' ↦ q s' y z t a) s) x
  let d2qdy2 := deriv (fun s ↦ deriv (fun s' ↦ q x s' z t a) s) y
  let d2qdz2 := deriv (fun s ↦ deriv (fun s' ↦ q x y s' t a) s) z
  let dp_a : ℂ := match a with
    | 0 => deriv (fun s ↦ p s y z t) x
    | 1 => deriv (fun s ↦ p x s z t) y
    | 2 => deriv (fun s ↦ p x y s t) z
  let stretch_a : ℂ := if a = 0 then dUdy * q x y z t 1 + dUdz * q x y z t 2 else 0
  dqdt + Ub * dqdx + stretch_a - ((1 / Re : ℝ) : ℂ) * (d2qdx2 + d2qdy2 + d2qdz2) + dp_a

/-- **3D Divergence operator** `∇ · q = ∂_x q_0 + ∂_y q_1 + ∂_z q_2` of a 3D complex velocity
field `q(x, y, z, t)`. -/
def secStabDiv (q : ℝ → ℝ → ℝ → ℝ → Fin 3 → ℂ) (x y z t : ℝ) : ℂ :=
  deriv (fun s ↦ q s y z t 0) x +
    deriv (fun s ↦ q x s z t 1) y +
    deriv (fun s ↦ q x y s t 2) z

/-- Combined `4`-component `(momentum₀, momentum₁, momentum₂, continuity)` 3D linearized
Navier–Stokes operator around `multiHarmonicStreakyFlow`. -/
def secStabFullOp (Re : ℝ) (U : ℝ → ℝ) (uH : ℕ → ℝ → ℝ) (Ns : ℕ) (kz0 : ℝ)
    (q : ℝ → ℝ → ℝ → ℝ → Fin 3 → ℂ) (p : ℝ → ℝ → ℝ → ℝ → ℂ)
    (x y z t : ℝ) (a : Fin 4) : ℂ :=
  match a with
  | 0 => secStabLinNS Re U uH Ns kz0 q p x y z t 0
  | 1 => secStabLinNS Re U uH Ns kz0 q p x y z t 1
  | 2 => secStabLinNS Re U uH Ns kz0 q p x y z t 2
  | 3 => secStabDiv q x y z t

/-- Pointwise Bloch symbol of the uncoupled laminar `4 × 4` linearized Navier–Stokes + continuity
operator `L_m(q_m, q_{m,y}, q_{m,yy}, p_m, p_{m,y})` (including `-(1/Re) ∂_{yy} q_m` and `∂_y p_m`).
-/
def secStabModeUncoupledAction (Re : ℝ) (lam : ℂ) (αx γ kz0 : ℝ) (Uy U'y : ℝ)
    (qm qmy qmyy : Fin 3 → ℂ) (pm pmy : ℂ) (m : ℤ) (a : Fin 4) : ℂ :=
  let kxm : ℂ := Complex.I * (αx : ℂ)
  let kzm : ℂ := Complex.I * ((γ : ℂ) + (m : ℂ) * (kz0 : ℂ))
  let k2m : ℂ := ((αx : ℂ) ^ 2) + ((γ : ℂ) + (m : ℂ) * (kz0 : ℂ)) ^ 2
  let linDiag : ℂ := lam + (Uy : ℂ) * kxm + ((1 / Re : ℝ) : ℂ) * k2m
  match a with
  | 0 => linDiag * qm 0 + (U'y : ℂ) * qm 1 - ((1 / Re : ℝ) : ℂ) * qmyy 0 + kxm * pm
  | 1 => linDiag * qm 1 - ((1 / Re : ℝ) : ℂ) * qmyy 1 + pmy
  | 2 => linDiag * qm 2 - ((1 / Re : ℝ) : ℂ) * qmyy 2 + kzm * pm
  | 3 => kxm * qm 0 + qmy 1 + kzm * qm 2

/-- Vertical-Fourier `4 × 4` uncoupled symbol `L_m` representing `secStabModeUncoupledAction` on
wall-normal Fourier modes `q_m(y) = c_m e^{i k_y y}`, `p_m(y) = c_{p,m} e^{i k_y y}`, where
`-∂_{yy} ↦ k_y²` and `∂_y ↦ i k_y`. -/
def secStabUncoupledBlock (Re : ℝ) (lam : ℂ) (αx γ kz0 Uy U'y ky : ℝ) (m : ℤ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  let diagVisc : ℂ := lam + Complex.I * (αx : ℂ) * (Uy : ℂ) +
    ((1 / Re : ℝ) : ℂ) * (((αx : ℂ) ^ 2) + ((γ : ℂ) + (m : ℂ) * (kz0 : ℂ)) ^ 2 + (ky : ℂ) ^ 2)
  !![diagVisc, (U'y : ℂ), 0, Complex.I * (αx : ℂ);
     0, diagVisc, 0, Complex.I * (ky : ℂ);
     0, 0, diagVisc, Complex.I * ((γ : ℂ) + (m : ℂ) * (kz0 : ℂ));
     Complex.I * (αx : ℂ), Complex.I * (ky : ℂ), Complex.I * ((γ : ℂ) + (m : ℂ) * (kz0 : ℂ)), 0]

/-- Cosine-harmonic `4 × 4` coupling matrix `Kcos_r(y)` generated by `u_r(y) cos(r k_{z0} z)` in
`U_b ∂_x q` and `v ∂_y U_b`: couples `q_a ↦ i α_x u_r(y) q_a` (diagonal `(0,0), (1,1), (2,2)`) and
`q_1 ↦ u_r'(y) q_1` in entry `(0, 1)`. -/
def secStabCosBlock (αx : ℝ) (uHy uH'y : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  let ikx : ℂ := Complex.I * (αx : ℂ) * (uHy : ℂ)
  !![ikx, (uH'y : ℂ), 0, 0;
     0, ikx, 0, 0;
     0, 0, ikx, 0;
     0, 0, 0, 0]

/-- Sine-harmonic `4 × 4` coupling matrix `Ksin_r(y)` generated by `w ∂_z U_b` via
`∂_z (u_r(y) cos(r k_{z0} z)) = -r k_{z0} u_r(y) sin(r k_{z0} z)`: couples `q_2` into the
streamwise momentum equation (`entry (0, 2)`). -/
def secStabSinBlock (r : ℕ) (kz0 uHy : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, -(((r : ℝ) * kz0 * uHy : ℝ) : ℂ), 0;
     0, 0, 0, 0;
     0, 0, 0, 0;
     0, 0, 0, 0]

/-- Entrywise verification that `secStabSinBlock` breaks reflection symmetry `K(+r) = K(-r)`
in `asymMultiHarmonicCoupling` whenever `1 ≤ r`, `k_{z0} ≠ 0`, and `u_r(y) ≠ 0`. -/
theorem secStabSinBlock_asym_of_ne_zero {Ns r : ℕ} (hr1 : 1 ≤ r) (hrN : r ≤ Ns)
    (Kcos : ℕ → Matrix (Fin 4) (Fin 4) ℂ) {kz0 : ℝ} (hkz : kz0 ≠ 0)
    (uH : ℕ → ℝ → ℝ) {y : ℝ} (hur : uH r y ≠ 0) :
    let K := asymMultiHarmonicCoupling Kcos (fun k ↦ secStabSinBlock k kz0 (uH k y)) Ns
    K (r : ℤ) 0 2 ≠ K (-(r : ℤ)) 0 2 := by
  intro K heq
  have h1 : K (r : ℤ) 0 2 =
      (1 / 2 : ℂ) * Kcos r 0 2 + (-Complex.I / 2) * (-(((r : ℝ) * kz0 * uH r y : ℝ) : ℂ)) := by
    have hsum : ∀ k ∈ Finset.Icc 1 Ns,
        (if (r : ℤ) = (k : ℤ) then
            (1 / 2 : ℂ) * Kcos k 0 2 + (-Complex.I / 2) * secStabSinBlock k kz0 (uH k y) 0 2
         else if (r : ℤ) = -(k : ℤ) then
            (1 / 2 : ℂ) * Kcos k 0 2 + (Complex.I / 2) * secStabSinBlock k kz0 (uH k y) 0 2
         else 0) =
        if k = r then
          (1 / 2 : ℂ) * Kcos k 0 2 + (-Complex.I / 2) * secStabSinBlock k kz0 (uH k y) 0 2
        else 0 := fun k hk ↦ by
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hne : (r : ℤ) ≠ -(k : ℤ) := by omega
      have heq_iff : (r : ℤ) = (k : ℤ) ↔ k = r := by omega
      simp [hne, heq_iff]
    rw [show K (r : ℤ) 0 2 = _ from asymMultiHarmonicCoupling_apply _ _ _ _ _ _,
      Finset.sum_congr rfl hsum, Finset.sum_ite_eq']
    simp only [Finset.mem_Icc.mpr ⟨hr1, hrN⟩, ↓reduceIte]
    simp [secStabSinBlock]
  have h2 : K (-(r : ℤ)) 0 2 =
      (1 / 2 : ℂ) * Kcos r 0 2 + (Complex.I / 2) * (-(((r : ℝ) * kz0 * uH r y : ℝ) : ℂ)) := by
    have hsum : ∀ k ∈ Finset.Icc 1 Ns,
        (if -(r : ℤ) = (k : ℤ) then
            (1 / 2 : ℂ) * Kcos k 0 2 + (-Complex.I / 2) * secStabSinBlock k kz0 (uH k y) 0 2
         else if -(r : ℤ) = -(k : ℤ) then
            (1 / 2 : ℂ) * Kcos k 0 2 + (Complex.I / 2) * secStabSinBlock k kz0 (uH k y) 0 2
         else 0) =
        if k = r then
          (1 / 2 : ℂ) * Kcos k 0 2 + (Complex.I / 2) * secStabSinBlock k kz0 (uH k y) 0 2
        else 0 := fun k hk ↦ by
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hne : -(r : ℤ) ≠ (k : ℤ) := by omega
      have heq_iff : -(r : ℤ) = -(k : ℤ) ↔ k = r := by omega
      simp [hne, heq_iff]
    rw [show K (-(r : ℤ)) 0 2 = _ from asymMultiHarmonicCoupling_apply _ _ _ _ _ _,
      Finset.sum_congr rfl hsum, Finset.sum_ite_eq']
    simp only [Finset.mem_Icc.mpr ⟨hr1, hrN⟩, ↓reduceIte]
    simp [secStabSinBlock]
  rw [h1, h2] at heq
  have hdiff : Complex.I * (((r : ℝ) * kz0 * uH r y : ℝ) : ℂ) = 0 := by
    linear_combination heq
  have hprod : (r : ℝ) * kz0 * uH r y = 0 := by
    have hC := (mul_eq_zero.mp hdiff).resolve_left Complex.I_ne_zero
    exact Complex.ofReal_injective (by simpa using hC)
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact mul_ne_zero (mul_ne_zero hr0 hkz) hur hprod

/-- Packed `4`-component Bloch state `(q₀, q₁, q₂, p)` at mode `m` and wall-normal height `y`. -/
def packBlochState (q : ℤ → Fin 3 → ℝ → ℂ) (p : ℤ → ℝ → ℂ) (y : ℝ) (m : ℤ) (b : Fin 4) : ℂ :=
  match b with
  | 0 => q m 0 y
  | 1 => q m 1 y
  | 2 => q m 2 y
  | 3 => p m y

/-- Exact 3D linearized Navier–Stokes momentum + continuity identity on `blochVelocityField` and
`blochPressureField` when the wall-normal profiles `q m a` are `C²` (`ContDiff ℝ 2`) and `p m` are
differentiable: combines `blochEnvelope_intertwine_secondOrder` with `deriv` on `ℝ` to equate the
full 3D PDE operator `secStabFullOp` with `phase` times the uncoupled mode envelope plus the exact
`cos`/`sin` multi-harmonic streak-coupling matrices `secStabCosBlock` and `secStabSinBlock`. -/
theorem secStabFullOp_eq_blochEnvelope_sum {M Ns : ℕ} (Re : ℝ) (U : ℝ → ℝ) (uH : ℕ → ℝ → ℝ)
    (lam : ℂ) (αx γ : ℝ) {kz0 : ℝ} (hkz : kz0 ≠ 0)
    (q : ℤ → Fin 3 → ℝ → ℂ) (p : ℤ → ℝ → ℂ) (x y z t : ℝ)
    (hq : ∀ m ∈ Finset.Icc (-(M : ℤ)) M, ∀ a : Fin 3, ContDiff ℝ 2 (q m a))
    (hp : ∀ m ∈ Finset.Icc (-(M : ℤ)) M, Differentiable ℝ (p m))
    (a : Fin 4) :
    let qF := blochVelocityField M lam αx γ kz0 q
    let pF := blochPressureField M lam αx γ kz0 p
    let phase : ℂ :=
      Complex.exp (lam * (t : ℂ)) * Complex.exp (Complex.I * ((αx : ℂ) * x + (γ : ℂ) * z))
    let qy : ℤ → Fin 3 → ℝ → ℂ := fun m b s ↦ deriv (q m b) s
    let qyy : ℤ → Fin 3 → ℝ → ℂ := fun m b s ↦ deriv (deriv (q m b)) s
    let py : ℤ → ℝ → ℂ := fun m s ↦ deriv (p m) s
    let Lmode : ℤ → Fin 4 → ℂ := fun m j ↦
      secStabModeUncoupledAction Re lam αx γ kz0 (U y) (deriv U y)
        (fun b ↦ q m b y) (fun b ↦ qy m b y) (fun b ↦ qyy m b y) (p m y) (py m y) m j
    let qEnv : Fin 4 → ℂ := fun b ↦
      blochEnvelope M kz0 (packBlochState q p y) z b
    secStabFullOp Re U uH Ns kz0 qF pF x y z t a =
      phase * (blochEnvelope M kz0 Lmode z a +
        ∑ r ∈ Finset.Icc 1 Ns,
          ((Real.cos ((r : ℝ) * kz0 * z) : ℂ) *
              (secStabCosBlock αx (uH r y) (deriv (uH r) y) *ᵥ qEnv) a +
           (Real.sin ((r : ℝ) * kz0 * z) : ℂ) *
              (secStabSinBlock r kz0 (uH r y) *ᵥ qEnv) a)) := by
  intro qF pF phase qy qyy py Lmode qEnv
  have hdt : ∀ b : Fin 3, deriv (fun s ↦ qF x y z s b) t = lam * qF x y z t b := fun b ↦
    (hasDerivAt_blochWaveDecomp_t M lam αx γ kz0 (fun m s ↦ q m b s) x y z t).deriv
  have hdx : ∀ b : Fin 3, deriv (fun s ↦ qF s y z t b) x = Complex.I * (αx : ℂ) * qF x y z t b :=
    fun b ↦ (hasDerivAt_blochWaveDecomp_x M lam αx γ kz0 (fun m s ↦ q m b s) x y z t).deriv
  have hd2x : ∀ b : Fin 3, deriv (fun s ↦ deriv (fun s' ↦ qF s' y z t b) s) x =
      -((αx : ℂ) ^ 2) * qF x y z t b := fun b ↦ by
    have heq : (fun s ↦ deriv (fun s' ↦ qF s' y z t b) s) =
        fun s ↦ Complex.I * (αx : ℂ) *
          blochWaveDecomp M lam αx γ kz0 (fun m s' ↦ q m b s') s y z t := funext fun s ↦
      (hasDerivAt_blochWaveDecomp_x M lam αx γ kz0 (fun m s' ↦ q m b s') s y z t).deriv
    rw [heq]
    exact (hasDerivAt_second_blochWaveDecomp_x M lam αx γ kz0
      (fun m s' ↦ q m b s') x y z t).deriv
  have hdy : ∀ (b : Fin 3) (s : ℝ), deriv (fun r' ↦ qF x r' z t b) s =
      blochWaveDecomp M lam αx γ kz0 (fun m r' ↦ qy m b r') x s z t := fun b s ↦ by
    have hqd : ∀ m ∈ Finset.Icc (-(M : ℤ)) M,
        HasDerivAt (fun r' ↦ q m b r') (qy m b s) s := fun m hm ↦
      ((hq m hm b).differentiable (by norm_num) s).hasDerivAt
    have hd := (hasDerivAt_blochEnvelope_y (M := M) (kz0 := kz0) (z := z) (y := s)
      (q := fun m s' ↦ q m b s') (qy := fun m s' ↦ qy m b s') hqd).const_mul phase
    have hfn : (fun r' ↦ qF x r' z t b) =
        fun r' ↦ phase * blochEnvelope M kz0 (fun m s' ↦ q m b s') z r' := rfl
    rw [hfn, hd.deriv]
    rfl
  have hd2y : ∀ b : Fin 3, deriv (fun s ↦ deriv (fun s' ↦ qF x s' z t b) s) y =
      blochWaveDecomp M lam αx γ kz0 (fun m s' ↦ qyy m b s') x y z t := fun b ↦ by
    have heq : (fun s ↦ deriv (fun s' ↦ qF x s' z t b) s) =
        fun s ↦ phase * blochEnvelope M kz0 (fun m s' ↦ qy m b s') z s :=
      funext fun s ↦ hdy b s
    rw [heq]
    have hqyd : ∀ m ∈ Finset.Icc (-(M : ℤ)) M,
        HasDerivAt (fun s' ↦ qy m b s') (qyy m b y) y := fun m hm ↦
      (((hq m hm b).deriv' (n := 1)).differentiable one_ne_zero y).hasDerivAt
    have hd := (hasDerivAt_second_blochEnvelope_y (M := M) (kz0 := kz0) (z := z) (y := y)
      (qy := fun m s' ↦ qy m b s') (qyy := fun m s' ↦ qyy m b s') hqyd).const_mul phase
    rw [hd.deriv]
    rfl
  have hdz : ∀ b : Fin 3, deriv (fun s ↦ qF x y s t b) z =
      blochWaveDecomp M lam αx γ kz0
        (fun m s' ↦ Complex.I * ((γ : ℂ) + (m : ℂ) * (kz0 : ℂ)) * q m b s') x y z t := fun b ↦
    (hasDerivAt_blochWaveDecomp_z M lam αx γ hkz (fun m s' ↦ q m b s') x y z t).deriv
  have hd2z : ∀ b : Fin 3, deriv (fun s ↦ deriv (fun s' ↦ qF x y s' t b) s) z =
      blochWaveDecomp M lam αx γ kz0
        (fun m s' ↦ -(((γ : ℂ) + (m : ℂ) * (kz0 : ℂ)) ^ 2) * q m b s') x y z t := fun b ↦ by
    have heq : (fun s ↦ deriv (fun s' ↦ qF x y s' t b) s) =
        fun s ↦ blochWaveDecomp M lam αx γ kz0
          (fun m s' ↦ Complex.I * ((γ : ℂ) + (m : ℂ) * (kz0 : ℂ)) * q m b s') x y s t :=
      funext fun s ↦
        (hasDerivAt_blochWaveDecomp_z M lam αx γ hkz (fun m s' ↦ q m b s') x y s t).deriv
    rw [heq]
    exact (hasDerivAt_second_blochWaveDecomp_z M lam αx γ hkz
      (fun m s' ↦ q m b s') x y z t).deriv
  have hdp_x : deriv (fun s ↦ pF s y z t) x = Complex.I * (αx : ℂ) * pF x y z t :=
    (hasDerivAt_blochWaveDecomp_x M lam αx γ kz0 p x y z t).deriv
  have hdp_y : deriv (fun s ↦ pF x s z t) y = blochWaveDecomp M lam αx γ kz0 py x y z t := by
    have hd := (hasDerivAt_blochEnvelope_y (M := M) (kz0 := kz0) (z := z) (y := y)
      (q := p) (qy := py) fun m hm ↦ (hp m hm y).hasDerivAt).const_mul phase
    have hfn : (fun s ↦ pF x s z t) = fun s ↦ phase * blochEnvelope M kz0 p z s := rfl
    rw [hfn, hd.deriv]
    rfl
  have hdp_z : deriv (fun s ↦ pF x y s t) z =
      blochWaveDecomp M lam αx γ kz0
        (fun m s' ↦ Complex.I * ((γ : ℂ) + (m : ℂ) * (kz0 : ℂ)) * p m s') x y z t :=
    (hasDerivAt_blochWaveDecomp_z M lam αx γ hkz p x y z t).deriv
  have hbloch_eq : ∀ f : ℤ → ℝ → ℂ,
      blochWaveDecomp M lam αx γ kz0 f x y z t = phase * blochEnvelope M kz0 f z y :=
    fun _ ↦ rfl
  have hEnv_sum : ∀ (f g : ℤ → ℝ → ℂ) (c₁ c₂ : ℂ),
      c₁ * blochEnvelope M kz0 f z y + c₂ * blochEnvelope M kz0 g z y =
        blochEnvelope M kz0 (fun m s ↦ c₁ * f m s + c₂ * g m s) z y := fun f g c₁ c₂ ↦ by
    simp only [blochEnvelope_apply, Fourier.floquetSynth_apply, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  have hEnv_ext : ∀ (f g : ℤ → ℝ → ℂ),
      (∀ m ∈ Finset.Icc (-(M : ℤ)) M, f m y = g m y) →
      blochEnvelope M kz0 f z y = blochEnvelope M kz0 g z y := fun f g hfg ↦ by
    simp only [blochEnvelope_apply, Fourier.floquetSynth_apply]
    exact Finset.sum_congr rfl fun m hm ↦ by rw [hfg m hm]
  have hcos_sum :
      (multiHarmonicStreakyProfile U uH Ns kz0 y z : ℂ) =
        (U y : ℂ) + ∑ r ∈ Finset.Icc 1 Ns, (uH r y : ℂ) * (Real.cos ((r : ℝ) * kz0 * z) : ℂ) := by
    simp [multiHarmonicStreakyProfile_apply, Complex.ofReal_add, Complex.ofReal_sum,
      Complex.ofReal_mul]
  have hdUdy_sum :
      (streakyBaseDerivY U uH Ns kz0 y z : ℂ) =
        ((deriv (fun s ↦ U s) y : ℝ) : ℂ) +
          ∑ r ∈ Finset.Icc 1 Ns,
            ((deriv (fun s ↦ uH r s) y : ℝ) : ℂ) * (Real.cos ((r : ℝ) * kz0 * z) : ℂ) := by
    rw [streakyBaseDerivY, Complex.ofReal_add, Complex.ofReal_sum]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Complex.ofReal_mul]
  have hdUdz_sum :
      (streakyBaseDerivZ uH Ns kz0 y z : ℂ) =
        ∑ r ∈ Finset.Icc 1 Ns,
          (-(((r : ℝ) * kz0 * uH r y : ℝ) : ℂ)) * (Real.sin ((r : ℝ) * kz0 * z) : ℂ) := by
    simp [streakyBaseDerivZ, Complex.ofReal_neg, Complex.ofReal_sum, Complex.ofReal_mul,
      ← Finset.sum_neg_distrib]
  have hqEnv : ∀ b : Fin 3, qF x y z t b = phase * qEnv ⟨b.val, by omega⟩ := fun b ↦ by
    fin_cases b <;>
    · simp only [qF, blochVelocityField_apply, blochWaveDecomp_apply, blochEnvelope_apply,
        Fourier.floquetSynth_apply, qEnv, phase]
      rfl
  have hpEnv : pF x y z t = phase * qEnv 3 := by
    simp only [pF, blochPressureField_apply, blochWaveDecomp_apply, blochEnvelope_apply,
      Fourier.floquetSynth_apply, qEnv, phase]
    rfl
  fin_cases a
  · simp only [secStabFullOp, secStabLinNS, hdt 0, hdx 0, hd2x 0, hd2y 0, hd2z 0, hdp_x,
      ↓reduceIte, hcos_sum, hdUdy_sum, hdUdz_sum]
    have hL0 :
        blochEnvelope M kz0 Lmode z 0 =
          lam * blochEnvelope M kz0 (fun m s ↦ q m 0 s) z y +
          (U y : ℂ) * (Complex.I * (αx : ℂ) * blochEnvelope M kz0 (fun m s ↦ q m 0 s) z y) +
          ((deriv (fun s ↦ U s) y : ℝ) : ℂ) * blochEnvelope M kz0 (fun m s ↦ q m 1 s) z y -
          ((1 / Re : ℝ) : ℂ) *
            (-((αx : ℂ) ^ 2) * blochEnvelope M kz0 (fun m s ↦ q m 0 s) z y +
              blochEnvelope M kz0 (fun m s ↦ qyy m 0 s) z y +
              blochEnvelope M kz0
                (fun m s ↦ -(((γ : ℂ) + (m : ℂ) * (kz0 : ℂ)) ^ 2) * q m 0 s) z y) +
          Complex.I * (αx : ℂ) * blochEnvelope M kz0 p z y := by
      have hint0 := (blochEnvelope_intertwine_secondOrder lam αx γ hkz
        (-((1 / Re : ℝ) : ℂ)) 0 (-((1 / Re : ℝ) : ℂ)) 0 0
        (lam + (U y : ℂ) * (Complex.I * (αx : ℂ)) + ((1 / Re : ℝ) : ℂ) * ((αx : ℂ) ^ 2))
        (fun m s ↦ q m 0 s) (fun m s ↦ qy m 0 s) (fun m s ↦ qyy m 0 s) x y z t
        (fun m hm ↦ ((hq m hm 0).differentiable (by norm_num) y).hasDerivAt)
        (fun m hm ↦
          (((hq m hm 0).deriv' (n := 1)).differentiable one_ne_zero y).hasDerivAt)).2.2.2.2.2
      simp only [zero_mul, add_zero] at hint0
      simp only [blochEnvelope_apply, Fourier.floquetSynth_apply, Lmode, secStabModeUncoupledAction,
        Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hfr := floquetFreq_blochSynthPeriod M hkz m
      rw [hfr]; push_cast; ring
    have hKcos0 : ∀ r : ℕ,
        (secStabCosBlock αx (uH r y) (deriv (uH r) y) *ᵥ qEnv) 0 =
          Complex.I * (αx : ℂ) * (uH r y : ℂ) * qEnv 0 +
            ((deriv (fun s ↦ uH r s) y : ℝ) : ℂ) * qEnv 1 := fun r ↦ by
      simp [secStabCosBlock, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    have hKsin0 : ∀ r : ℕ,
        (secStabSinBlock r kz0 (uH r y) *ᵥ qEnv) 0 =
          (-(((r : ℝ) * kz0 * uH r y : ℝ) : ℂ)) * qEnv 2 := fun r ↦ by
      simp [secStabSinBlock, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    change _ = phase * (blochEnvelope M kz0 Lmode z 0 +
      ∑ r ∈ Finset.Icc 1 Ns,
        ((Real.cos ((r : ℝ) * kz0 * z) : ℂ) *
            (secStabCosBlock αx (uH r y) (deriv (uH r) y) *ᵥ qEnv) 0 +
         (Real.sin ((r : ℝ) * kz0 * z) : ℂ) *
            (secStabSinBlock r kz0 (uH r y) *ᵥ qEnv) 0))
    simp only [hKcos0, hKsin0]
    have hF :
        ∑ r ∈ Finset.Icc 1 Ns,
          ((Real.cos ((r : ℝ) * kz0 * z) : ℂ) *
              (Complex.I * (αx : ℂ) * (uH r y : ℂ) * qEnv 0 +
                ((deriv (fun s ↦ uH r s) y : ℝ) : ℂ) * qEnv 1) +
            (Real.sin ((r : ℝ) * kz0 * z) : ℂ) *
              ((-(((r : ℝ) * kz0 * uH r y : ℝ) : ℂ)) * qEnv 2)) =
          (∑ r ∈ Finset.Icc 1 Ns, (uH r y : ℂ) * (Real.cos ((r : ℝ) * kz0 * z) : ℂ)) *
            (Complex.I * (αx : ℂ) * qEnv 0) +
          (∑ r ∈ Finset.Icc 1 Ns,
              ((deriv (fun s ↦ uH r s) y : ℝ) : ℂ) * (Real.cos ((r : ℝ) * kz0 * z) : ℂ)) *
            qEnv 1 +
          (∑ r ∈ Finset.Icc 1 Ns,
            (-(((r : ℝ) * kz0 * uH r y : ℝ) : ℂ)) * (Real.sin ((r : ℝ) * kz0 * z) : ℂ)) *
            qEnv 2 := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun r _ ↦ by ring)
        (Finset.sum_congr rfl fun r _ ↦ by ring))
        (Finset.sum_congr rfl fun r _ ↦ by ring)
    rw [hL0, hF]
    have hq0 : blochEnvelope M kz0 (fun m s ↦ q m 0 s) z y = qEnv 0 := by
      simp only [blochEnvelope_apply, Fourier.floquetSynth_apply, qEnv]
      exact Finset.sum_congr rfl fun m _ ↦ rfl
    have hq1 : blochEnvelope M kz0 (fun m s ↦ q m 1 s) z y = qEnv 1 := by
      simp only [blochEnvelope_apply, Fourier.floquetSynth_apply, qEnv]
      exact Finset.sum_congr rfl fun m _ ↦ rfl
    have hq2 : blochEnvelope M kz0 (fun m s ↦ q m 2 s) z y = qEnv 2 := by
      simp only [blochEnvelope_apply, Fourier.floquetSynth_apply, qEnv]
      exact Finset.sum_congr rfl fun m _ ↦ rfl
    have hp0 : blochEnvelope M kz0 p z y = qEnv 3 := by
      simp only [blochEnvelope_apply, Fourier.floquetSynth_apply, qEnv]
      exact Finset.sum_congr rfl fun m _ ↦ rfl
    simp only [qF, pF, blochVelocityField_apply, blochPressureField_apply, blochWaveDecomp_apply,
      hq0, hq1, hq2, hp0]
    change _ = phase * (_ + _)
    ring
  · simp only [secStabFullOp, secStabLinNS, hdt 1, hdx 1, hd2x 1, hd2y 1, hd2z 1, hdp_y,
      show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte, hcos_sum]
    have hL1 :
        blochEnvelope M kz0 Lmode z 1 =
          lam * blochEnvelope M kz0 (fun m s ↦ q m 1 s) z y +
          (U y : ℂ) * (Complex.I * (αx : ℂ) * blochEnvelope M kz0 (fun m s ↦ q m 1 s) z y) -
          ((1 / Re : ℝ) : ℂ) *
            (-((αx : ℂ) ^ 2) * blochEnvelope M kz0 (fun m s ↦ q m 1 s) z y +
              blochEnvelope M kz0 (fun m s ↦ qyy m 1 s) z y +
              blochEnvelope M kz0
                (fun m s ↦ -(((γ : ℂ) + (m : ℂ) * (kz0 : ℂ)) ^ 2) * q m 1 s) z y) +
          blochEnvelope M kz0 py z y := by
      simp only [blochEnvelope_apply, Fourier.floquetSynth_apply, Lmode, secStabModeUncoupledAction,
        Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hfr := floquetFreq_blochSynthPeriod M hkz m
      rw [hfr]; push_cast; ring
    have hKcos1 : ∀ r : ℕ,
        (secStabCosBlock αx (uH r y) (deriv (uH r) y) *ᵥ qEnv) 1 =
          Complex.I * (αx : ℂ) * (uH r y : ℂ) * qEnv 1 := fun r ↦ by
      simp [secStabCosBlock, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    have hKsin1 : ∀ r : ℕ,
        (secStabSinBlock r kz0 (uH r y) *ᵥ qEnv) 1 = 0 := fun r ↦ by
      simp [secStabSinBlock, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    change _ = phase * (blochEnvelope M kz0 Lmode z 1 +
      ∑ r ∈ Finset.Icc 1 Ns,
        ((Real.cos ((r : ℝ) * kz0 * z) : ℂ) *
            (secStabCosBlock αx (uH r y) (deriv (uH r) y) *ᵥ qEnv) 1 +
         (Real.sin ((r : ℝ) * kz0 * z) : ℂ) *
            (secStabSinBlock r kz0 (uH r y) *ᵥ qEnv) 1))
    simp only [hKcos1, hKsin1, mul_zero, add_zero]
    have hF :
        ∑ r ∈ Finset.Icc 1 Ns,
          (Real.cos ((r : ℝ) * kz0 * z) : ℂ) *
            (Complex.I * (αx : ℂ) * (uH r y : ℂ) * qEnv 1) =
          (∑ r ∈ Finset.Icc 1 Ns, (uH r y : ℂ) * (Real.cos ((r : ℝ) * kz0 * z) : ℂ)) *
            (Complex.I * (αx : ℂ) * qEnv 1) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hL1, hF]
    have hq1 : blochEnvelope M kz0 (fun m s ↦ q m 1 s) z y = qEnv 1 := by
      simp only [blochEnvelope_apply, Fourier.floquetSynth_apply, qEnv]
      exact Finset.sum_congr rfl fun m _ ↦ rfl
    simp only [qF, blochVelocityField_apply, blochWaveDecomp_apply, hq1]
    change _ = phase * (_ + _)
    ring
  · simp only [secStabFullOp, secStabLinNS, hdt 2, hdx 2, hd2x 2, hd2y 2, hd2z 2, hdp_z,
      show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte, hcos_sum]
    have hL2 :
        blochEnvelope M kz0 Lmode z 2 =
          lam * blochEnvelope M kz0 (fun m s ↦ q m 2 s) z y +
          (U y : ℂ) * (Complex.I * (αx : ℂ) * blochEnvelope M kz0 (fun m s ↦ q m 2 s) z y) -
          ((1 / Re : ℝ) : ℂ) *
            (-((αx : ℂ) ^ 2) * blochEnvelope M kz0 (fun m s ↦ q m 2 s) z y +
              blochEnvelope M kz0 (fun m s ↦ qyy m 2 s) z y +
              blochEnvelope M kz0
                (fun m s ↦ -(((γ : ℂ) + (m : ℂ) * (kz0 : ℂ)) ^ 2) * q m 2 s) z y) +
          blochEnvelope M kz0
            (fun m s ↦ Complex.I * ((γ : ℂ) + (m : ℂ) * (kz0 : ℂ)) * p m s) z y := by
      simp only [blochEnvelope_apply, Fourier.floquetSynth_apply, Lmode, secStabModeUncoupledAction,
        Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hfr := floquetFreq_blochSynthPeriod M hkz m
      rw [hfr]; push_cast; ring
    have hKcos2 : ∀ r : ℕ,
        (secStabCosBlock αx (uH r y) (deriv (uH r) y) *ᵥ qEnv) 2 =
          Complex.I * (αx : ℂ) * (uH r y : ℂ) * qEnv 2 := fun r ↦ by
      simp [secStabCosBlock, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    have hKsin2 : ∀ r : ℕ,
        (secStabSinBlock r kz0 (uH r y) *ᵥ qEnv) 2 = 0 := fun r ↦ by
      simp [secStabSinBlock, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    change _ = phase * (blochEnvelope M kz0 Lmode z 2 +
      ∑ r ∈ Finset.Icc 1 Ns,
        ((Real.cos ((r : ℝ) * kz0 * z) : ℂ) *
            (secStabCosBlock αx (uH r y) (deriv (uH r) y) *ᵥ qEnv) 2 +
         (Real.sin ((r : ℝ) * kz0 * z) : ℂ) *
            (secStabSinBlock r kz0 (uH r y) *ᵥ qEnv) 2))
    simp only [hKcos2, hKsin2, mul_zero, add_zero]
    have hF :
        ∑ r ∈ Finset.Icc 1 Ns,
          (Real.cos ((r : ℝ) * kz0 * z) : ℂ) *
            (Complex.I * (αx : ℂ) * (uH r y : ℂ) * qEnv 2) =
          (∑ r ∈ Finset.Icc 1 Ns, (uH r y : ℂ) * (Real.cos ((r : ℝ) * kz0 * z) : ℂ)) *
            (Complex.I * (αx : ℂ) * qEnv 2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hL2, hF]
    have hq2 : blochEnvelope M kz0 (fun m s ↦ q m 2 s) z y = qEnv 2 := by
      simp only [blochEnvelope_apply, Fourier.floquetSynth_apply, qEnv]
      exact Finset.sum_congr rfl fun m _ ↦ rfl
    simp only [qF, blochVelocityField_apply, blochWaveDecomp_apply, hq2]
    change _ = phase * (_ + _)
    ring
  · simp only [secStabFullOp, secStabDiv, hdx 0, hdy 1 y, hdz 2]
    have hKcos3 : ∀ r : ℕ,
        (secStabCosBlock αx (uH r y) (deriv (uH r) y) *ᵥ qEnv) 3 = 0 := fun r ↦ by
      simp [secStabCosBlock, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    have hKsin3 : ∀ r : ℕ,
        (secStabSinBlock r kz0 (uH r y) *ᵥ qEnv) 3 = 0 := fun r ↦ by
      simp [secStabSinBlock, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    change _ = phase * (blochEnvelope M kz0 Lmode z 3 +
      ∑ r ∈ Finset.Icc 1 Ns,
        ((Real.cos ((r : ℝ) * kz0 * z) : ℂ) *
            (secStabCosBlock αx (uH r y) (deriv (uH r) y) *ᵥ qEnv) 3 +
         (Real.sin ((r : ℝ) * kz0 * z) : ℂ) *
            (secStabSinBlock r kz0 (uH r y) *ᵥ qEnv) 3))
    simp only [hKcos3, hKsin3, mul_zero, add_zero, Finset.sum_const_zero]
    simp only [qF, blochVelocityField_apply, blochWaveDecomp_apply, blochEnvelope_apply,
      Fourier.floquetSynth_apply, Lmode, secStabModeUncoupledAction, phase, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    change (∑ m ∈ Finset.Icc (-(M : ℤ)) M, _) = ∑ m ∈ Finset.Icc (-(M : ℤ)) M, _
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring

/-- **Continuity divergence-free equivalence for Bloch modes**: `blochVelocityField` is
divergence-free (`secStabDiv = 0`) at all `(x, y, z, t)` iff each spanwise Bloch mode satisfies
`i α_x q_{m, 0}(y) + ∂_y q_{m, 1}(y) + i (γ + m k_{z0}) q_{m, 2}(y) = 0`. -/
theorem secStabDiv_eq_zero_iff {M : ℕ} (lam : ℂ) (αx γ : ℝ) {kz0 : ℝ} (hkz : kz0 ≠ 0)
    (q : ℤ → Fin 3 → ℝ → ℂ) (x y t : ℝ)
    (hq : ∀ m ∈ Finset.Icc (-(M : ℤ)) M, DifferentiableAt ℝ (q m 1) y) :
    (∀ z : ℝ, secStabDiv (blochVelocityField M lam αx γ kz0 q) x y z t = 0) ↔
      ∀ m ∈ Finset.Icc (-(M : ℤ)) M,
        Complex.I * (αx : ℂ) * q m 0 y + deriv (q m 1) y +
          Complex.I * ((γ : ℂ) + (m : ℂ) * (kz0 : ℂ)) * q m 2 y = 0 := by
  let qy1 : ℤ → ℝ → ℂ := fun m s ↦ deriv (q m 1) s
  let modeDivExpr : ℤ → Fin 1 → ℂ := fun m _ ↦
    Complex.I * (αx : ℂ) * q m 0 y + qy1 m y +
      Complex.I * ((γ : ℂ) + (m : ℂ) * (kz0 : ℂ)) * q m 2 y
  have hformula : ∀ z : ℝ,
      secStabDiv (blochVelocityField M lam αx γ kz0 q) x y z t =
        (Complex.exp (lam * (t : ℂ)) *
            Complex.exp (Complex.I * ((αx : ℂ) * x + (γ : ℂ) * z))) *
          blochEnvelope M kz0 modeDivExpr z 0 := fun z ↦ by
    have hdx := (hasDerivAt_blochWaveDecomp_x M lam αx γ kz0 (fun m s ↦ q m 0 s) x y z t).deriv
    have hdy : deriv (fun s ↦ blochVelocityField M lam αx γ kz0 q x s z t 1) y =
        blochWaveDecomp M lam αx γ kz0 qy1 x y z t := by
      have hd := (hasDerivAt_blochEnvelope_y (M := M) (kz0 := kz0) (z := z) (y := y)
        (q := fun m s ↦ q m 1 s) (qy := qy1) fun m hm ↦ (hq m hm).hasDerivAt).const_mul
        (Complex.exp (lam * (t : ℂ)) * Complex.exp (Complex.I * ((αx : ℂ) * x + (γ : ℂ) * z)))
      have hfn : (fun s ↦ blochVelocityField M lam αx γ kz0 q x s z t 1) =
          fun s ↦ (Complex.exp (lam * (t : ℂ)) *
            Complex.exp (Complex.I * ((αx : ℂ) * x + (γ : ℂ) * z))) *
            blochEnvelope M kz0 (fun m r ↦ q m 1 r) z s := rfl
      rw [hfn, hd.deriv]
      rfl
    have hdz := (hasDerivAt_blochWaveDecomp_z M lam αx γ hkz (fun m s ↦ q m 2 s) x y z t).deriv
    change deriv (fun s ↦ blochWaveDecomp M lam αx γ kz0 (fun m r ↦ q m 0 r) s y z t) x +
        deriv (fun s ↦ blochVelocityField M lam αx γ kz0 q x s z t 1) y +
        deriv (fun s ↦ blochWaveDecomp M lam αx γ kz0 (fun m r ↦ q m 2 r) x y s t) z = _
    rw [hdx, hdy, hdz]
    simp only [blochWaveDecomp_apply, blochEnvelope_apply, Fourier.floquetSynth_apply, modeDivExpr,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    change ∑ m ∈ Finset.Icc (-(M : ℤ)) M, _ =
      ∑ m ∈ Finset.Icc (-(M : ℤ)) M, _
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  constructor
  · intro hz m hm
    have h0 : ∀ z : ℝ, blochEnvelope M kz0 modeDivExpr z 0 = 0 := fun z ↦ by
      have hz0 := hz z
      rw [hformula z, mul_eq_zero] at hz0
      exact hz0.resolve_left (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))
    exact eq_zero_of_blochEnvelope_eq_zero M hkz modeDivExpr 0 h0 m hm
  · intro hm z
    rw [hformula z]
    have h0 : blochEnvelope M kz0 modeDivExpr z 0 = 0 := by
      simp only [blochEnvelope_apply, Fourier.floquetSynth_apply]
      refine Finset.sum_eq_zero fun m hmem ↦ ?_
      change _ * (Complex.I * (αx : ℂ) * q m 0 y + deriv (q m 1) y +
        Complex.I * ((γ : ℂ) + (m : ℂ) * (kz0 : ℂ)) * q m 2 y) = 0
      rw [hm m hmem, mul_zero]
    rw [h0, mul_zero]

/-- **3D Linearized Navier–Stokes period projection onto uncoupled mode + Toeplitz coupling**:
projecting the phase-stripped 3D linearized Navier–Stokes residual `phase⁻¹ * secStabFullOp` over
one spanwise period `[0, 2π / k_{z0}]` onto mode `m_i = blochIndex M i` equals
`secStabModeUncoupledAction ... m_i a` plus the exact asymmetric block-Toeplitz coupling
`(liftedCouplingToeplitz M (asymMultiHarmonicCoupling Kcos Ksin Ns) *ᵥ packBlochState q p y) (i, a)`
with `Kcos r = secStabCosBlock αx (uH r y) (deriv (uH r) y)` and
`Ksin r = secStabSinBlock r kz0 (uH r y)`. -/
theorem secStabFullOp_proj_eq_liftedSecStabOp {M Ns : ℕ} (Re : ℝ) (U : ℝ → ℝ) (uH : ℕ → ℝ → ℝ)
    (lam : ℂ) (αx γ : ℝ) {kz0 : ℝ} (hkz : kz0 ≠ 0)
    (q : ℤ → Fin 3 → ℝ → ℂ) (p : ℤ → ℝ → ℂ) (x y t : ℝ)
    (hq : ∀ m ∈ Finset.Icc (-(M : ℤ)) M, ∀ a : Fin 3, ContDiff ℝ 2 (q m a))
    (hp : ∀ m ∈ Finset.Icc (-(M : ℤ)) M, Differentiable ℝ (p m))
    (i : Fin (2 * M + 1)) (a : Fin 4) :
    let qF := blochVelocityField M lam αx γ kz0 q
    let pF := blochPressureField M lam αx γ kz0 p
    let phase : ℝ → ℂ := fun z ↦
      Complex.exp (lam * (t : ℂ)) * Complex.exp (Complex.I * ((αx : ℂ) * x + (γ : ℂ) * z))
    let Kcos : ℕ → Matrix (Fin 4) (Fin 4) ℂ := fun r ↦
      secStabCosBlock αx (uH r y) (deriv (uH r) y)
    let Ksin : ℕ → Matrix (Fin 4) (Fin 4) ℂ := fun r ↦
      secStabSinBlock r kz0 (uH r y)
    ((kz0 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ z in (0 : ℝ)..(2 * Real.pi / kz0),
          Complex.exp (-Complex.I * (((blochIndex M i : ℝ) * kz0 * z : ℝ) : ℂ)) *
            ((phase z)⁻¹ * secStabFullOp Re U uH Ns kz0 qF pF x y z t a) =
      secStabModeUncoupledAction Re lam αx γ kz0 (U y) (deriv U y)
          (fun b ↦ q (blochIndex M i) b y) (fun b ↦ deriv (q (blochIndex M i) b) y)
          (fun b ↦ deriv (deriv (q (blochIndex M i) b)) y)
          (p (blochIndex M i) y) (deriv (p (blochIndex M i)) y) (blochIndex M i) a +
        (liftedCouplingToeplitz M (asymMultiHarmonicCoupling Kcos Ksin Ns) *ᵥ
          fun p' ↦ packBlochState q p y (blochIndex M p'.1) p'.2) (i, a) := by
  intro qF pF phase Kcos Ksin
  let Lmode : ℤ → Fin 4 → ℂ := fun m j ↦
    secStabModeUncoupledAction Re lam αx γ kz0 (U y) (deriv U y)
      (fun b ↦ q m b y) (fun b ↦ deriv (q m b) y)
      (fun b ↦ deriv (deriv (q m b)) y) (p m y) (deriv (p m) y) m j
  let sumTerm : ℝ → ℂ := fun z ↦
    ∑ r ∈ Finset.Icc 1 Ns,
      ((Real.cos ((r : ℝ) * kz0 * z) : ℂ) *
          (Kcos r *ᵥ fun b ↦ blochEnvelope M kz0 (packBlochState q p y) z b) a +
        (Real.sin ((r : ℝ) * kz0 * z) : ℂ) *
          (Ksin r *ᵥ fun b ↦ blochEnvelope M kz0 (packBlochState q p y) z b) a)
  have hdiag :
      ((kz0 / (2 * Real.pi) : ℝ) : ℂ) *
          ∫ z in (0 : ℝ)..(2 * Real.pi / kz0),
            Complex.exp (-Complex.I * (((blochIndex M i : ℝ) * kz0 * z : ℝ) : ℂ)) *
              ((phase z)⁻¹ * secStabFullOp Re U uH Ns kz0 qF pF x y z t a) =
        Lmode (blochIndex M i) a +
          ((kz0 / (2 * Real.pi) : ℝ) : ℂ) *
            ∫ z in (0 : ℝ)..(2 * Real.pi / kz0),
              Complex.exp (-Complex.I * (((blochIndex M i : ℝ) * kz0 * z : ℝ) : ℂ)) *
                sumTerm z := by
    have hint_eq :
        (fun z ↦ Complex.exp (-Complex.I * (((blochIndex M i : ℝ) * kz0 * z : ℝ) : ℂ)) *
          ((phase z)⁻¹ * secStabFullOp Re U uH Ns kz0 qF pF x y z t a)) =
        fun z ↦
          Complex.exp (-Complex.I * (((blochIndex M i : ℝ) * kz0 * z : ℝ) : ℂ)) *
            blochEnvelope M kz0 Lmode z a +
          Complex.exp (-Complex.I * (((blochIndex M i : ℝ) * kz0 * z : ℝ) : ℂ)) * sumTerm z := by
      ext z
      rw [secStabFullOp_eq_blochEnvelope_sum Re U uH lam αx γ hkz q p x y z t hq hp a]
      have hne : phase z ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
      change _ * ((phase z)⁻¹ * (phase z * _)) = _
      rw [inv_mul_cancel_left₀ hne]
      dsimp only [sumTerm]
      ring
    have hLcont : Continuous fun z : ℝ ↦ blochEnvelope M kz0 Lmode z a := by
      simp only [blochEnvelope_apply, Fourier.floquetSynth_apply]
      fun_prop
    have hL_int : IntervalIntegrable
        (fun z ↦ Complex.exp (-Complex.I * (((blochIndex M i : ℝ) * kz0 * z : ℝ) : ℂ)) *
          blochEnvelope M kz0 Lmode z a)
        volume 0 (2 * Real.pi / kz0) :=
      ((by fun_prop : Continuous _).mul hLcont).intervalIntegrable _ _
    have hEnv_cont : ∀ b : Fin 4, Continuous fun z : ℝ ↦
        blochEnvelope M kz0 (packBlochState q p y) z b := fun b ↦ by
      simp only [blochEnvelope_apply, Fourier.floquetSynth_apply]
      fun_prop
    have hScont : Continuous fun z : ℝ ↦ sumTerm z := by
      refine continuous_finsetSum (Finset.Icc 1 Ns) fun r _ ↦ ?_
      have hc1 : Continuous fun z : ℝ ↦ (Kcos r *ᵥ fun b ↦
          blochEnvelope M kz0 (packBlochState q p y) z b) a := by
        simp only [Matrix.mulVec, dotProduct]
        exact continuous_finsetSum Finset.univ fun b _ ↦ continuous_const.mul (hEnv_cont b)
      have hc2 : Continuous fun z : ℝ ↦ (Ksin r *ᵥ fun b ↦
          blochEnvelope M kz0 (packBlochState q p y) z b) a := by
        simp only [Matrix.mulVec, dotProduct]
        exact continuous_finsetSum Finset.univ fun b _ ↦ continuous_const.mul (hEnv_cont b)
      exact ((Complex.continuous_ofReal.comp (by fun_prop)).mul hc1).add
        ((Complex.continuous_ofReal.comp (by fun_prop)).mul hc2)
    have hS_int : IntervalIntegrable
        (fun z ↦ Complex.exp (-Complex.I * (((blochIndex M i : ℝ) * kz0 * z : ℝ) : ℂ)) *
          sumTerm z)
        volume 0 (2 * Real.pi / kz0) :=
      ((by fun_prop : Continuous _).mul hScont).intervalIntegrable _ _
    rw [hint_eq, intervalIntegral.integral_add hL_int hS_int, mul_add]
    congr 1
    have h1 : ∀ z, Complex.exp (-Complex.I * (((blochIndex M i : ℝ) * kz0 * z : ℝ) : ℂ)) *
        blochEnvelope M kz0 Lmode z a =
        Complex.exp (-Complex.I * (((blochIndex M i : ℝ) * kz0 * z : ℝ) : ℂ)) *
          (Real.cos ((0 : ℤ) * kz0 * z) : ℂ) * blochEnvelope M kz0 Lmode z a := fun z ↦ by simp
    simp_rw [h1]
    rw [integral_cos_harmonic_mul_blochEnvelope M (0 : ℤ) hkz Lmode a]
    simp only [sub_zero, add_zero, blochIndex_mem_Icc M i, ↓reduceIte]
    ring
  have hzero_ref := asymMultiHarmonic_blochEnvelope_proj_eq_toeplitz M Ns
    (0 : Matrix (Fin 4) (Fin 4) ℂ) Kcos Ksin hkz (packBlochState q p y) i a
  simp only [Matrix.zero_mulVec, Pi.zero_apply, zero_add] at hzero_ref
  have hrhs :
      (liftedSecStabOp M (fun _ ↦ (0 : Matrix (Fin 4) (Fin 4) ℂ))
          (asymMultiHarmonicCoupling Kcos Ksin Ns) *ᵥ
        fun p' ↦ packBlochState q p y (blochIndex M p'.1) p'.2) (i, a) =
      (liftedCouplingToeplitz M (asymMultiHarmonicCoupling Kcos Ksin Ns) *ᵥ
        fun p' ↦ packBlochState q p y (blochIndex M p'.1) p'.2) (i, a) := by
    rw [liftedSecStabOp_def, Matrix.add_mulVec, Pi.add_apply]
    have hdiag0 : liftedHarmonicDiag M (fun _ ↦ (0 : Matrix (Fin 4) (Fin 4) ℂ)) = 0 := by
      ext ⟨i₁, a₁⟩ ⟨j₁, b₁⟩
      simp [liftedHarmonicDiag_apply]
    rw [hdiag0, Matrix.zero_mulVec, Pi.zero_apply, zero_add]
  rw [hdiag, show ((kz0 / (2 * Real.pi) : ℝ) : ℂ) *
      ∫ z in (0 : ℝ)..(2 * Real.pi / kz0),
        Complex.exp (-Complex.I * (((blochIndex M i : ℝ) * kz0 * z : ℝ) : ℂ)) * sumTerm z =
      (liftedCouplingToeplitz M (asymMultiHarmonicCoupling Kcos Ksin Ns) *ᵥ
        fun p' ↦ packBlochState q p y (blochIndex M p'.1) p'.2) (i, a) from
    hzero_ref.trans hrhs]

/-- **Laminar decoupling theorem (`uH = 0`)**: around unperturbed Poiseuille laminar flow
(`multiHarmonicStreakyFlow U 0 Ns kz0`), both cosine and sine coupling blocks vanish identically so
the period projection collapses to the uncoupled mode operator `secStabModeUncoupledAction`. -/
theorem secStabFullOp_laminar_decouples {M Ns : ℕ} (Re : ℝ) (U : ℝ → ℝ)
    (lam : ℂ) (αx γ : ℝ) {kz0 : ℝ} (hkz : kz0 ≠ 0)
    (q : ℤ → Fin 3 → ℝ → ℂ) (p : ℤ → ℝ → ℂ) (x y t : ℝ)
    (hq : ∀ m ∈ Finset.Icc (-(M : ℤ)) M, ∀ a : Fin 3, ContDiff ℝ 2 (q m a))
    (hp : ∀ m ∈ Finset.Icc (-(M : ℤ)) M, Differentiable ℝ (p m))
    (i : Fin (2 * M + 1)) (a : Fin 4) :
    let qF := blochVelocityField M lam αx γ kz0 q
    let pF := blochPressureField M lam αx γ kz0 p
    let phase : ℝ → ℂ := fun z ↦
      Complex.exp (lam * (t : ℂ)) * Complex.exp (Complex.I * ((αx : ℂ) * x + (γ : ℂ) * z))
    ((kz0 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ z in (0 : ℝ)..(2 * Real.pi / kz0),
          Complex.exp (-Complex.I * (((blochIndex M i : ℝ) * kz0 * z : ℝ) : ℂ)) *
            ((phase z)⁻¹ * secStabFullOp Re U (fun _ _ ↦ 0) Ns kz0 qF pF x y z t a) =
      secStabModeUncoupledAction Re lam αx γ kz0 (U y) (deriv U y)
        (fun b ↦ q (blochIndex M i) b y) (fun b ↦ deriv (q (blochIndex M i) b) y)
        (fun b ↦ deriv (deriv (q (blochIndex M i) b)) y)
        (p (blochIndex M i) y) (deriv (p (blochIndex M i)) y) (blochIndex M i) a := by
  have hproj := @secStabFullOp_proj_eq_liftedSecStabOp M Ns Re U (fun _ _ ↦ 0) lam αx γ kz0 hkz
    q p x y t hq hp i a
  dsimp only at hproj ⊢
  rw [hproj]
  have hcos0 : (fun (_ : ℕ) ↦ secStabCosBlock αx (0 : ℝ) (deriv (fun _ : ℝ ↦ (0 : ℝ)) y)) =
      (fun (_ : ℕ) ↦ (0 : Matrix (Fin 4) (Fin 4) ℂ)) := funext fun _ ↦ by
    ext j k
    have hd : deriv (fun _ : ℝ ↦ (0 : ℝ)) y = 0 := by simp
    fin_cases j <;> fin_cases k <;> simp [secStabCosBlock, hd]
  have hsin0 : (fun r : ℕ ↦ secStabSinBlock r kz0 (0 : ℝ)) =
      (fun (_ : ℕ) ↦ (0 : Matrix (Fin 4) (Fin 4) ℂ)) := funext fun r ↦ by
    ext j k
    fin_cases j <;> fin_cases k <;> simp [secStabSinBlock]
  have hK0 : asymMultiHarmonicCoupling
      (fun r ↦ secStabCosBlock αx (0 : ℝ) (deriv (fun _ : ℝ ↦ (0 : ℝ)) y))
      (fun r ↦ secStabSinBlock r kz0 (0 : ℝ)) Ns = fun _ ↦ 0 := by
    ext d j k
    simp only [asymMultiHarmonicCoupling_apply, hcos0, hsin0, Matrix.zero_apply,
      mul_zero, add_zero, ite_self, Finset.sum_const_zero]
  rw [hK0]
  have htoep0 : liftedCouplingToeplitz M (fun _ : ℤ ↦ (0 : Matrix (Fin 4) (Fin 4) ℂ)) = 0 := by
    ext ⟨i₁, a₁⟩ ⟨j₁, b₁⟩
    simp [liftedCouplingToeplitz_apply]
  rw [htoep0, Matrix.zero_mulVec, Pi.zero_apply, add_zero]

private lemma deriv_mul_exp_I_ky (c₀ : ℂ) (ky : ℝ) :
    deriv (fun s : ℝ ↦ c₀ * Complex.exp (Complex.I * (ky : ℂ) * (s : ℂ))) =
      fun s : ℝ ↦
        (Complex.I * (ky : ℂ) * c₀) * Complex.exp (Complex.I * (ky : ℂ) * (s : ℂ)) := by
  ext s
  have hlin : HasDerivAt (fun t : ℝ ↦ Complex.I * (ky : ℂ) * (t : ℂ))
      (Complex.I * (ky : ℂ)) s := by
    simpa using ((hasDerivAt_id' s).ofReal_comp).const_mul (Complex.I * (ky : ℂ))
  have hmul : HasDerivAt (fun t : ℝ ↦ c₀ * Complex.exp (Complex.I * (ky : ℂ) * (t : ℂ)))
      (c₀ * (Complex.exp (Complex.I * (ky : ℂ) * (s : ℂ)) * (Complex.I * (ky : ℂ)))) s :=
    (hlin.cexp).const_mul c₀
  rw [hmul.deriv]
  ring

/-- **Vertical-Fourier symbol equivalence**: for wall-normal Fourier modes
`q m b s = c m b * exp(i k_y s)` and `p m s = cp m * exp(i k_y s)`, the differential uncoupled
symbol `secStabModeUncoupledAction` agrees identically with matrix multiplication by
`secStabUncoupledBlock`. -/
theorem secStabModeUncoupledAction_fourierY_eq_secStabUncoupledBlock
    (Re : ℝ) (lam : ℂ) (αx γ kz0 Uy U'y ky y : ℝ)
    (c : ℤ → Fin 3 → ℂ) (cp : ℤ → ℂ) (m : ℤ) (a : Fin 4) :
    let q : ℤ → Fin 3 → ℝ → ℂ := fun m' b s ↦
      c m' b * Complex.exp (Complex.I * (ky : ℂ) * (s : ℂ))
    let p : ℤ → ℝ → ℂ := fun m' s ↦
      cp m' * Complex.exp (Complex.I * (ky : ℂ) * (s : ℂ))
    secStabModeUncoupledAction Re lam αx γ kz0 Uy U'y
      (fun b ↦ q m b y) (fun b ↦ deriv (q m b) y)
      (fun b ↦ deriv (deriv (q m b)) y) (p m y) (deriv (p m) y) m a =
      (secStabUncoupledBlock Re lam αx γ kz0 Uy U'y ky m *ᵥ packBlochState q p y m) a := by
  intro q p
  have hq1 : ∀ b : Fin 3, deriv (q m b) y = Complex.I * (ky : ℂ) * q m b y := fun b ↦ by
    have hfn : q m b = fun s : ℝ ↦
        c m b * Complex.exp (Complex.I * (ky : ℂ) * (s : ℂ)) := rfl
    rw [hfn, deriv_mul_exp_I_ky]
    dsimp only [q]
    ring
  have hq2 : ∀ b : Fin 3, deriv (deriv (q m b)) y = -((ky : ℂ) ^ 2) * q m b y := fun b ↦ by
    have hfn : q m b = fun s : ℝ ↦
        c m b * Complex.exp (Complex.I * (ky : ℂ) * (s : ℂ)) := rfl
    rw [hfn, deriv_mul_exp_I_ky, deriv_mul_exp_I_ky]
    dsimp only [q]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination c m b * Complex.exp (Complex.I * (ky : ℂ) * (y : ℂ)) * (ky : ℂ) ^ 2 * hI2
  have hp1 : deriv (p m) y = Complex.I * (ky : ℂ) * p m y := by
    have hfn : p m = fun s : ℝ ↦
        cp m * Complex.exp (Complex.I * (ky : ℂ) * (s : ℂ)) := rfl
    rw [hfn, deriv_mul_exp_I_ky]
    dsimp only [p]
    ring
  fin_cases a <;>
  · dsimp only [Fin.reduceFinMk, Fin.isValue]
    simp only [secStabModeUncoupledAction, secStabUncoupledBlock, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four, packBlochState, Fin.isValue, Matrix.of_apply, Matrix.head_cons,
      Matrix.tail_cons, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, hq1, hq2, hp1]
    ring

/-- **3D Linearized Navier–Stokes lifted matrix projection on vertical Fourier modes**: for any
vertical Fourier profile `q m b y = c m b * exp(i k_y y)`, `p m y = cp m * exp(i k_y y)`, the
phase-stripped period projection of `secStabFullOp` equals `liftedSecStabOp M L K *ᵥ q` with
`L m = secStabUncoupledBlock Re lam αx γ kz0 (U y) (deriv U y) ky m` and
`K = asymMultiHarmonicCoupling Kcos Ksin Ns` (no external matrix-representation assumption). -/
theorem secStabFullOp_proj_fourierY_eq_liftedSecStabOp {M Ns : ℕ}
    (Re : ℝ) (U : ℝ → ℝ) (uH : ℕ → ℝ → ℝ)
    (lam : ℂ) (αx γ : ℝ) {kz0 : ℝ} (hkz : kz0 ≠ 0) (ky : ℝ)
    (c : ℤ → Fin 3 → ℂ) (cp : ℤ → ℂ) (x y t : ℝ)
    (i : Fin (2 * M + 1)) (a : Fin 4) :
    let q : ℤ → Fin 3 → ℝ → ℂ := fun m b s ↦
      c m b * Complex.exp (Complex.I * (ky : ℂ) * (s : ℂ))
    let p : ℤ → ℝ → ℂ := fun m s ↦
      cp m * Complex.exp (Complex.I * (ky : ℂ) * (s : ℂ))
    let qF := blochVelocityField M lam αx γ kz0 q
    let pF := blochPressureField M lam αx γ kz0 p
    let phase : ℝ → ℂ := fun z ↦
      Complex.exp (lam * (t : ℂ)) * Complex.exp (Complex.I * ((αx : ℂ) * x + (γ : ℂ) * z))
    let L : ℤ → Matrix (Fin 4) (Fin 4) ℂ := fun m ↦
      secStabUncoupledBlock Re lam αx γ kz0 (U y) (deriv U y) ky m
    let Kcos : ℕ → Matrix (Fin 4) (Fin 4) ℂ := fun r ↦
      secStabCosBlock αx (uH r y) (deriv (uH r) y)
    let Ksin : ℕ → Matrix (Fin 4) (Fin 4) ℂ := fun r ↦
      secStabSinBlock r kz0 (uH r y)
    ((kz0 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ z in (0 : ℝ)..(2 * Real.pi / kz0),
          Complex.exp (-Complex.I * (((blochIndex M i : ℝ) * kz0 * z : ℝ) : ℂ)) *
            ((phase z)⁻¹ * secStabFullOp Re U uH Ns kz0 qF pF x y z t a) =
      (liftedSecStabOp M L (asymMultiHarmonicCoupling Kcos Ksin Ns) *ᵥ
        fun p' ↦ packBlochState q p y (blochIndex M p'.1) p'.2) (i, a) := by
  intro q p qF pF phase L Kcos Ksin
  have hexp_cd : ContDiff ℝ 2 fun s : ℝ ↦ Complex.exp (Complex.I * (ky : ℂ) * (s : ℂ)) :=
    (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
  have hq : ∀ m ∈ Finset.Icc (-(M : ℤ)) M, ∀ b : Fin 3, ContDiff ℝ 2 (q m b) :=
    fun m _ b ↦ contDiff_const.mul hexp_cd
  have hp : ∀ m ∈ Finset.Icc (-(M : ℤ)) M, Differentiable ℝ (p m) :=
    fun m _ ↦ (contDiff_const.mul hexp_cd).differentiable (by norm_num)
  have hproj := @secStabFullOp_proj_eq_liftedSecStabOp M Ns Re U uH lam αx γ kz0 hkz q p x y t
    hq hp i a
  dsimp only at hproj ⊢
  rw [hproj, secStabModeUncoupledAction_fourierY_eq_secStabUncoupledBlock]
  rw [liftedSecStabOp_def, Matrix.add_mulVec, Pi.add_apply, liftedHarmonicDiag_def,
    Matrix.blockDiagRect_mulVec]

/-- **Laminar decoupling on vertical Fourier modes (`uH = 0`)**: when `uH = 0`,
`secStabFullOp_proj_fourierY_eq_liftedSecStabOp` collapses to `liftedHarmonicDiag` with
`secStabUncoupledBlock`. -/
theorem secStabFullOp_fourierY_laminar_decouples {M Ns : ℕ}
    (Re : ℝ) (U : ℝ → ℝ) (lam : ℂ) (αx γ : ℝ) {kz0 : ℝ} (hkz : kz0 ≠ 0) (ky : ℝ)
    (c : ℤ → Fin 3 → ℂ) (cp : ℤ → ℂ) (x y t : ℝ)
    (i : Fin (2 * M + 1)) (a : Fin 4) :
    let q : ℤ → Fin 3 → ℝ → ℂ := fun m b s ↦
      c m b * Complex.exp (Complex.I * (ky : ℂ) * (s : ℂ))
    let p : ℤ → ℝ → ℂ := fun m s ↦
      cp m * Complex.exp (Complex.I * (ky : ℂ) * (s : ℂ))
    let qF := blochVelocityField M lam αx γ kz0 q
    let pF := blochPressureField M lam αx γ kz0 p
    let phase : ℝ → ℂ := fun z ↦
      Complex.exp (lam * (t : ℂ)) * Complex.exp (Complex.I * ((αx : ℂ) * x + (γ : ℂ) * z))
    let L : ℤ → Matrix (Fin 4) (Fin 4) ℂ := fun m ↦
      secStabUncoupledBlock Re lam αx γ kz0 (U y) (deriv U y) ky m
    ((kz0 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ z in (0 : ℝ)..(2 * Real.pi / kz0),
          Complex.exp (-Complex.I * (((blochIndex M i : ℝ) * kz0 * z : ℝ) : ℂ)) *
            ((phase z)⁻¹ * secStabFullOp Re U (fun _ _ ↦ 0) Ns kz0 qF pF x y z t a) =
      (liftedHarmonicDiag M L *ᵥ
        fun p' ↦ packBlochState q p y (blochIndex M p'.1) p'.2) (i, a) := by
  intro q p qF pF phase L
  have hproj := @secStabFullOp_proj_fourierY_eq_liftedSecStabOp M Ns Re U (fun _ _ ↦ 0) lam αx γ
    kz0 hkz ky c cp x y t i a
  dsimp only at hproj ⊢
  rw [hproj]
  have hcos0 : (fun (_ : ℕ) ↦ secStabCosBlock αx (0 : ℝ) (deriv (fun _ : ℝ ↦ (0 : ℝ)) y)) =
      (fun (_ : ℕ) ↦ (0 : Matrix (Fin 4) (Fin 4) ℂ)) := funext fun _ ↦ by
    ext j k
    have hd : deriv (fun _ : ℝ ↦ (0 : ℝ)) y = 0 := by simp
    fin_cases j <;> fin_cases k <;> simp [secStabCosBlock, hd]
  have hsin0 : (fun r : ℕ ↦ secStabSinBlock r kz0 (0 : ℝ)) =
      (fun (_ : ℕ) ↦ (0 : Matrix (Fin 4) (Fin 4) ℂ)) := funext fun r ↦ by
    ext j k
    fin_cases j <;> fin_cases k <;> simp [secStabSinBlock]
  have hK0 : asymMultiHarmonicCoupling
      (fun r ↦ secStabCosBlock αx (0 : ℝ) (deriv (fun _ : ℝ ↦ (0 : ℝ)) y))
      (fun r ↦ secStabSinBlock r kz0 (0 : ℝ)) Ns = fun _ ↦ 0 := by
    ext d j k
    simp only [asymMultiHarmonicCoupling_apply, hcos0, hsin0, Matrix.zero_apply,
      mul_zero, add_zero, ite_self, Finset.sum_const_zero]
  rw [hK0]
  have htoep0 : liftedCouplingToeplitz M (fun _ : ℤ ↦ (0 : Matrix (Fin 4) (Fin 4) ℂ)) = 0 := by
    ext ⟨i₁, a₁⟩ ⟨j₁, b₁⟩
    simp [liftedCouplingToeplitz_apply]
  rw [liftedSecStabOp_def, htoep0, add_zero]

/-- **Non-vacuous `k_y ≠ 0` verification for `secStabUncoupledBlock`**: for arbitrary `k_y ≠ 0`,
both `(1, 3)` and `(3, 1)` entries equal `i k_y ≠ 0`, `secStabModeUncoupledAction` matches
`secStabUncoupledBlock *ᵥ packBlochState`, and `secStabFullOp_proj_fourierY_eq_liftedSecStabOp`
holds around Poiseuille streaky flow. -/
theorem secStabUncoupledBlock_fourierY_nonvacuous {Re αx kz0 ky : ℝ}
    (hkz : kz0 ≠ 0) (hky : ky ≠ 0) (uS0 : ℝ) :
    let uH : ℕ → ℝ → ℝ := fun _ y ↦ uS0 * (1 - y ^ 2)
    let c : ℤ → Fin 3 → ℂ := fun _ ↦ ![0, 1, 0]
    let cp : ℤ → ℂ := fun _ ↦ 1
    let q : ℤ → Fin 3 → ℝ → ℂ := fun m b s ↦
      c m b * Complex.exp (Complex.I * (ky : ℂ) * (s : ℂ))
    let p : ℤ → ℝ → ℂ := fun m s ↦
      cp m * Complex.exp (Complex.I * (ky : ℂ) * (s : ℂ))
    let qF := blochVelocityField 1 0 αx 0 kz0 q
    let pF := blochPressureField 1 0 αx 0 kz0 p
    let phase : ℝ → ℂ := fun z ↦
      Complex.exp (0 * (0 : ℂ)) * Complex.exp (Complex.I * ((αx : ℂ) * 0 + (0 : ℂ) * z))
    let L : ℤ → Matrix (Fin 4) (Fin 4) ℂ := fun m ↦
      secStabUncoupledBlock Re 0 αx 0 kz0
        (TauCeti.PDE.poiseuilleProfile 0) (deriv TauCeti.PDE.poiseuilleProfile 0) ky m
    let Kcos : ℕ → Matrix (Fin 4) (Fin 4) ℂ := fun r ↦
      secStabCosBlock αx (uH r 0) (deriv (uH r) 0)
    let Ksin : ℕ → Matrix (Fin 4) (Fin 4) ℂ := fun r ↦
      secStabSinBlock r kz0 (uH r 0)
    L 0 1 3 = Complex.I * (ky : ℂ) ∧ L 0 3 1 = Complex.I * (ky : ℂ) ∧
      L 0 1 3 ≠ 0 ∧ L 0 3 1 ≠ 0 ∧
      ((kz0 / (2 * Real.pi) : ℝ) : ℂ) *
          ∫ z in (0 : ℝ)..(2 * Real.pi / kz0),
            Complex.exp (-Complex.I * (((blochIndex 1 1 : ℝ) * kz0 * z : ℝ) : ℂ)) *
              ((phase z)⁻¹ * secStabFullOp Re TauCeti.PDE.poiseuilleProfile uH 1 kz0
                qF pF 0 0 z 0 1) =
        (liftedSecStabOp 1 L (asymMultiHarmonicCoupling Kcos Ksin 1) *ᵥ
          fun p' ↦ packBlochState q p 0 (blochIndex 1 p'.1) p'.2) (1, 1) := by
  intro uH c cp q p qF pF phase L Kcos Ksin
  have h13 : L 0 1 3 = Complex.I * (ky : ℂ) := by
    simp [L, secStabUncoupledBlock]
  have h31 : L 0 3 1 = Complex.I * (ky : ℂ) := by
    simp [L, secStabUncoupledBlock]
  have hne : Complex.I * (ky : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hky)
  refine ⟨h13, h31, h13 ▸ hne, h31 ▸ hne, ?_⟩
  exact secStabFullOp_proj_fourierY_eq_liftedSecStabOp Re TauCeti.PDE.poiseuilleProfile uH
    0 αx 0 hkz ky c cp 0 0 0 1 1

/-- **Genuine non-vacuous clamped channel Bloch-mode witness on `channelSlab`**:
using `clampedQuartic y = (1 - y²)² ∈ H₀³(-1, 1)` (`OrrSommerfeldSquire.lean`), constructs a
nonzero `C^∞` divergence-free clamped channel Bloch velocity field `q` (`q(±1) = 0`,
`∂_y v(±1) = 0`, `secStabDiv q = 0`) around Poiseuille streaky base flow `U_b`, showing
every hypothesis of `secStabFullOp_proj_eq_liftedSecStabOp` and `secStabDiv_eq_zero_iff` is
simultaneously inhabited on the channel domain, evaluating `secStabFullOp` around Poiseuille
streaky flow, and proving non-vanishing asymmetric `Ksin` coupling when `uH 1 0 ≠ 0`. -/
theorem clampedBlochWitness_solves_channel_ns {Re αx kz0 : ℝ} (hRe : Re ≠ 0) (hα : αx ≠ 0)
    (hkz : kz0 ≠ 0) (uS0 : ℝ) (huS0 : uS0 ≠ 0) :
    let uH : ℕ → ℝ → ℝ := fun _ y ↦ uS0 * (1 - y ^ 2)
    let v0 : ℝ → ℂ := clampedQuartic
    let q0 : ℤ → Fin 3 → ℝ → ℂ := fun m a y ↦
      if m = 0 then
        match a with
        | 0 => (Complex.I / (αx : ℂ)) * deriv v0 y
        | 1 => v0 y
        | 2 => 0
      else 0
    let p0 : ℤ → ℝ → ℂ := fun _ _ ↦ 0
    let qF := blochVelocityField 1 0 αx 0 kz0 q0
    let pF := blochPressureField 1 0 αx 0 kz0 p0
    (∀ x z t : ℝ, qF x (-1) z t = 0 ∧ qF x 1 z t = 0) ∧
    (∀ x z t : ℝ, deriv (fun s ↦ qF x s z t 1) (-1) = 0 ∧
      deriv (fun s ↦ qF x s z t 1) 1 = 0) ∧
    (∀ x y z t : ℝ, secStabDiv qF x y z t = 0) ∧
    qF 0 0 0 0 ≠ 0 ∧
    (secStabFullOp Re TauCeti.PDE.poiseuilleProfile uH 1 kz0 qF pF 0 0 0 0 1).re =
      (αx ^ 2 + 4) / Re ∧
    (secStabFullOp Re TauCeti.PDE.poiseuilleProfile uH 1 kz0 qF pF 0 0 0 0 1).re ≠ 0 ∧
    (asymMultiHarmonicCoupling
      (fun r ↦ secStabCosBlock αx (uH r 0) (deriv (uH r) 0))
      (fun r ↦ secStabSinBlock r kz0 (uH r 0)) 1 (1 : ℤ) 0 2 ≠
    asymMultiHarmonicCoupling
      (fun r ↦ secStabCosBlock αx (uH r 0) (deriv (uH r) 0))
      (fun r ↦ secStabSinBlock r kz0 (uH r 0)) 1 (-1 : ℤ) 0 2) := by
  intro uH v0 q0 p0 qF pF
  have hαC : (αx : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  have hv_cd : ContDiff ℝ ⊤ v0 := contDiff_clampedQuartic
  have hq_cd : ∀ m ∈ Finset.Icc (-(1 : ℤ)) 1, ∀ a : Fin 3, ContDiff ℝ 2 (q0 m a) := by
    intro m _ a
    by_cases hm : m = 0
    · subst hm
      fin_cases a
      · have hq0 : q0 0 0 = fun y ↦ (Complex.I / (αx : ℂ)) * deriv v0 y := rfl
        rw [hq0]
        exact contDiff_const.mul ((hv_cd.of_le (by norm_num)).deriv' (n := 2))
      · exact (hv_cd.of_le (by norm_num))
      · exact contDiff_const
    · have hqz : q0 m a = fun _ ↦ 0 := funext fun y ↦ by simp [q0, hm]
      rw [hqz]
      exact contDiff_const
  have hbc : ∀ (a : Fin 3) (y : ℝ), y = -1 ∨ y = 1 → q0 0 a y = 0 := by
    intro a y hy
    rcases hy with rfl | rfl <;> fin_cases a <;>
      simp [q0, v0, deriv_clampedQuartic]
  have hns_re :
      (secStabFullOp Re TauCeti.PDE.poiseuilleProfile uH 1 kz0 qF pF 0 0 0 0 1).re =
        (αx ^ 2 + 4) / Re := by
    have hp_diff : ∀ m ∈ Finset.Icc (-(1 : ℤ)) 1, Differentiable ℝ (p0 m) := fun _ _ ↦
      differentiable_const 0
    have hns := secStabFullOp_eq_blochEnvelope_sum (M := 1) (Ns := 1) Re
      TauCeti.PDE.poiseuilleProfile uH 0 αx 0 hkz q0 p0 0 0 0 0 hq_cd hp_diff 1
    dsimp only at hns
    have hq1_0 : q0 0 1 0 = 1 := by simp [q0, v0]
    have hd2v : deriv (deriv (q0 0 1)) 0 = -4 := by
      have hfn : q0 0 1 = v0 := funext fun s ↦ by simp [q0]
      have hd1 : deriv v0 = fun s : ℝ ↦ ((-4 * s * (1 - s ^ 2) : ℝ) : ℂ) :=
        funext deriv_clampedQuartic
      have hd_real : HasDerivAt (fun s : ℝ ↦ -4 * s * (1 - s ^ 2)) (-4 : ℝ) 0 := by
        have h1 : HasDerivAt (fun s : ℝ ↦ -4 * s) (-4 : ℝ) 0 := by
          simpa using (hasDerivAt_id' (0 : ℝ)).const_mul (-4 : ℝ)
        have h2 : HasDerivAt (fun s : ℝ ↦ (1 : ℝ) - s ^ 2) (0 : ℝ) 0 := by
          convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_pow 2 0) using 1
          ring
        convert h1.mul h2 using 1
        ring
      have hd2 : HasDerivAt (fun s : ℝ ↦ ((-4 * s * (1 - s ^ 2) : ℝ) : ℂ)) (-4 : ℂ) 0 := by
        simpa using hd_real.ofReal_comp
      rw [hfn, hd1, hd2.deriv]
    have hdp0 : deriv (p0 0) 0 = 0 := by
      have hfn : p0 0 = 0 := rfl
      rw [hfn]; simp
    have hEnv_L :
        blochEnvelope 1 kz0
          (fun m j ↦ secStabModeUncoupledAction Re 0 αx 0 kz0
            (TauCeti.PDE.poiseuilleProfile 0) (deriv TauCeti.PDE.poiseuilleProfile 0)
            (fun b ↦ q0 m b 0) (fun b ↦ deriv (q0 m b) 0)
            (fun b ↦ deriv (deriv (q0 m b)) 0) (p0 m 0) (deriv (p0 m) 0) m j) 0 1 =
          Complex.I * (αx : ℂ) + (((1 / Re) * (αx ^ 2 + 4) : ℝ) : ℂ) := by
      have h_m1 : deriv (deriv (q0 (-1) 1)) 0 = 0 := by
        have hfn : q0 (-1) 1 = 0 := funext fun _ ↦ by simp [q0]
        rw [hfn]; simp
      have h_p1 : deriv (deriv (q0 1 1)) 0 = 0 := by
        have hfn : q0 1 1 = 0 := funext fun _ ↦ by simp [q0]
        rw [hfn]; simp
      have h0_m1 : q0 (-1) 1 0 = 0 := by simp [q0]
      have h0_p1 : q0 1 1 0 = 0 := by simp [q0]
      have hpm1 : deriv (p0 (-1)) 0 = 0 := by
        have hfn : p0 (-1) = 0 := rfl
        rw [hfn]; simp
      have hpp1 : deriv (p0 1) 0 = 0 := by
        have hfn : p0 1 = 0 := rfl
        rw [hfn]; simp
      have hpois : TauCeti.PDE.poiseuilleProfile 0 = 1 := by
        simp [TauCeti.PDE.poiseuilleProfile_apply]
      simp only [blochEnvelope_apply, Fourier.floquetSynth_apply, Nat.cast_one]
      rw [show Finset.Icc (-(1 : ℤ)) 1 = {-1, 0, 1} by decide,
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [secStabModeUncoupledAction, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
        one_mul, h_m1, h_p1, h0_m1, h0_p1, hpm1, hpp1, hq1_0, hd2v, hdp0, hpois, Complex.ofReal_one]
      push_cast
      ring
    have hEnv_q1 : blochEnvelope 1 kz0 (packBlochState q0 p0 0) 0 1 = 1 := by
      simp only [blochEnvelope_apply, Fourier.floquetSynth_apply, Nat.cast_one]
      rw [show Finset.Icc (-(1 : ℤ)) 1 = {-1, 0, 1} by decide]
      simp [packBlochState, q0, v0]
    have hCos1 :
        ∀ r ∈ Finset.Icc (1 : ℕ) 1,
          ((Real.cos ((r : ℝ) * kz0 * 0) : ℂ) *
              (secStabCosBlock αx (uH r 0) (deriv (uH r) 0) *ᵥ
                fun b ↦ blochEnvelope 1 kz0 (packBlochState q0 p0 0) 0 b) 1 +
            (Real.sin ((r : ℝ) * kz0 * 0) : ℂ) *
              (secStabSinBlock r kz0 (uH r 0) *ᵥ
                fun b ↦ blochEnvelope 1 kz0 (packBlochState q0 p0 0) 0 b) 1) =
          Complex.I * (αx : ℂ) * (uS0 : ℂ) := by
      intro r hr
      have hr1 : r = 1 := by
        simp only [Finset.mem_Icc] at hr
        omega
      subst hr1
      simp only [mul_zero, Real.cos_zero, Complex.ofReal_one, one_mul, Real.sin_zero,
        Complex.ofReal_zero, zero_mul, add_zero]
      simp only [secStabCosBlock, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      rw [hEnv_q1]
      simp [uH]
    rw [hns, Finset.sum_congr rfl hCos1, hEnv_L]
    simp only [Complex.ofReal_zero, mul_zero, add_zero, Complex.exp_zero, one_mul,
      Finset.Icc_self, Finset.sum_singleton, Complex.add_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  refine ⟨fun x z t ↦ ⟨?_, ?_⟩, fun x z t ↦ ⟨?_, ?_⟩, fun x y z t ↦ ?_, ?_, hns_re, ?_, ?_⟩
  · ext a
    simp only [qF, blochVelocityField_apply, blochWaveDecomp_apply, blochEnvelope_apply,
      Fourier.floquetSynth_apply, Pi.zero_apply]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun m _ ↦ ?_)
    by_cases hm : m = 0
    · subst hm; rw [hbc a (-1) (Or.inl rfl), mul_zero]
    · simp [q0, hm]
  · ext a
    simp only [qF, blochVelocityField_apply, blochWaveDecomp_apply, blochEnvelope_apply,
      Fourier.floquetSynth_apply, Pi.zero_apply]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun m _ ↦ ?_)
    by_cases hm : m = 0
    · subst hm; rw [hbc a 1 (Or.inr rfl), mul_zero]
    · simp [q0, hm]
  · have hdy : deriv (fun s ↦ qF x s z t 1) (-1) =
        blochWaveDecomp 1 0 αx 0 kz0 (fun m s ↦ deriv (q0 m 1) s) x (-1) z t := by
      have hd := (hasDerivAt_blochEnvelope_y (M := 1) (kz0 := kz0) (z := z) (y := -1)
        (q := fun m s ↦ q0 m 1 s) (qy := fun m s ↦ deriv (q0 m 1) s)
        fun m hm ↦ ((hq_cd m hm 1).differentiable (by norm_num) (-1)).hasDerivAt).const_mul
        (Complex.exp (0 * (t : ℂ)) * Complex.exp (Complex.I * ((αx : ℂ) * x + (0 : ℂ) * z)))
      have hfn : (fun s ↦ qF x s z t 1) = fun s ↦
          (Complex.exp (0 * (t : ℂ)) * Complex.exp (Complex.I * ((αx : ℂ) * x + (0 : ℂ) * z))) *
            blochEnvelope 1 kz0 (fun m s' ↦ q0 m 1 s') z s := rfl
      rw [hfn, hd.deriv]; rfl
    rw [hdy, blochWaveDecomp_apply, blochEnvelope_apply, Fourier.floquetSynth_apply]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun m _ ↦ ?_)
    by_cases hm : m = 0
    · subst hm
      have h0 : deriv (q0 0 1) (-1) = 0 := by
        have hfn : q0 0 1 = v0 := funext fun s ↦ by simp [q0]
        rw [hfn, deriv_clampedQuartic]; norm_num
      rw [h0, mul_zero]
    · have h0 : deriv (q0 m 1) (-1) = 0 := by
        have hfn : q0 m 1 = 0 := funext fun s ↦ by simp [q0, hm]
        rw [hfn]; simp
      rw [h0, mul_zero]
  · have hdy : deriv (fun s ↦ qF x s z t 1) 1 =
        blochWaveDecomp 1 0 αx 0 kz0 (fun m s ↦ deriv (q0 m 1) s) x 1 z t := by
      have hd := (hasDerivAt_blochEnvelope_y (M := 1) (kz0 := kz0) (z := z) (y := 1)
        (q := fun m s ↦ q0 m 1 s) (qy := fun m s ↦ deriv (q0 m 1) s)
        fun m hm ↦ ((hq_cd m hm 1).differentiable (by norm_num) 1).hasDerivAt).const_mul
        (Complex.exp (0 * (t : ℂ)) * Complex.exp (Complex.I * ((αx : ℂ) * x + (0 : ℂ) * z)))
      have hfn : (fun s ↦ qF x s z t 1) = fun s ↦
          (Complex.exp (0 * (t : ℂ)) * Complex.exp (Complex.I * ((αx : ℂ) * x + (0 : ℂ) * z))) *
            blochEnvelope 1 kz0 (fun m s' ↦ q0 m 1 s') z s := rfl
      rw [hfn, hd.deriv]; rfl
    rw [hdy, blochWaveDecomp_apply, blochEnvelope_apply, Fourier.floquetSynth_apply]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun m _ ↦ ?_)
    by_cases hm : m = 0
    · subst hm
      have h0 : deriv (q0 0 1) 1 = 0 := by
        have hfn : q0 0 1 = v0 := funext fun s ↦ by simp [q0]
        rw [hfn, deriv_clampedQuartic]; norm_num
      rw [h0, mul_zero]
    · have h0 : deriv (q0 m 1) 1 = 0 := by
        have hfn : q0 m 1 = 0 := funext fun s ↦ by simp [q0, hm]
        rw [hfn]; simp
      rw [h0, mul_zero]
  · refine (secStabDiv_eq_zero_iff 0 αx 0 hkz q0 x y t
        fun m hm ↦ (hq_cd m hm 1).differentiable (by norm_num) y).2 ?_ z
    intro m _
    by_cases hm : m = 0
    · subst hm
      have hdv : deriv (q0 0 1) y = deriv v0 y := by
        have hfn : q0 0 1 = v0 := funext fun s ↦ by simp [q0]
        rw [hfn]
      rw [hdv]
      simp only [q0, ↓reduceIte, mul_zero, add_zero]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      field_simp [hαC]
      linear_combination deriv v0 y * hI2
    · have hdv : deriv (q0 m 1) y = 0 := by
        have hfn : q0 m 1 = 0 := funext fun s ↦ by simp [q0, hm]
        rw [hfn]; simp
      rw [hdv]
      simp [q0, hm]
  · intro h0
    have h1 := congrFun h0 1
    simp only [qF, blochVelocityField_apply, blochWaveDecomp_apply, blochEnvelope_apply,
      Fourier.floquetSynth_apply, Pi.zero_apply, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      one_mul] at h1
    have hsum : ∑ m ∈ Finset.Icc (-(1 : ℤ)) 1, q0 m 1 0 = 1 := by
      rw [show Finset.Icc (-(1 : ℤ)) 1 = {-1, 0, 1} by decide]
      simp [q0, v0]
    change _ * ∑ m ∈ Finset.Icc (-(1 : ℤ)) 1, q0 m 1 0 = 0 at h1
    rw [hsum, show Complex.I * ((0 : ℂ) + (0 : ℂ)) = 0 by ring, Complex.exp_zero, one_mul] at h1
    exact one_ne_zero h1
  · rw [hns_re]
    exact div_ne_zero (by positivity) hRe
  · have hur : uH 1 0 ≠ 0 := by simpa [uH] using huS0
    exact secStabSinBlock_asym_of_ne_zero (le_refl 1) (le_refl 1) _ hkz uH hur

end SecondaryStabilityNS

end Papers.arxiv_2602_09137

end
