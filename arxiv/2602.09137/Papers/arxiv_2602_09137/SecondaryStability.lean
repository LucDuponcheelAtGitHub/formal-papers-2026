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

public import PaperLib.Analysis.Fourier.FloquetBloch
public import PaperLib.LinearAlgebra.Matrix.BlockToeplitzDFT
public import Papers.arxiv_2602_09137.PerturbationHierarchy

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Secondary Stability Analysis, Bloch-Wave Decomposition, and Lifted Block-Toeplitz Operators

Formalization of Section 5 (`\label{sec.sec-instab}`) of Dušan Božić, Anubhav Dwivedi, and
Mihailo R. Jovanović (`arXiv:2602.09137v3`), under standard Lean axioms:

1. **Streaky base flows (`eq.streaky-base`, `eq.app-streaky-base`)**: Single-harmonic and
   multi-harmonic spanwise-periodic streaky base flows
   `(U(y) + ∑ u_{s,r}(y) cos(r k_{z0} z), 0, 0)`, spanwise periodicity, and classical
   divergence-freeness on any domain `Ω ⊆ ℝ³`.
2. **Bloch-wave decomposition (`eq.theta-decomp`)**: Embedding of the truncated Bloch expansion via
   `Fourier.floquetSynth` at the multi-period `blochSynthPeriod M kz0 = 2π / ((2M + 1) k_{z0})`,
   quasiperiodicity and fundamental `γ = 0` periodicity, mode recovery and uniqueness via
   `Fourier.floquetMode`, pointwise Parseval identity, and time/streamwise/spanwise/wall-normal
   derivative intertwining.
3. **Lifted block-diagonal + block-Toeplitz operator (`asymMultiHarmonicCoupling`)**:
   Construction of `liftedHarmonicDiag`, `liftedCouplingToeplitz`, `liftedSecStabOp`,
   `singleHarmonicCoupling`, `multiHarmonicCoupling`, and `asymMultiHarmonicCoupling` indexed by
   `blochIndex M i = i - M`, `IsBlockToeplitz` and FFT matvec factorization via
   `Matrix.mulVec_blockToeplitz_complex_eq_fft`, exact period orthogonality, and continuous-to-
   Toeplitz projection (`asymMultiHarmonic_blochEnvelope_proj_eq_toeplitz`). See
   `SecondaryStabilityNS.lean` for the linearized 3D Navier–Stokes operator around
   `multiHarmonicStreakyFlow`, `w ∂_z U_b` asymmetry, and clamped Poiseuille channel Bloch witness.

## Main declarations

* Streaky base flows: `streakyBaseProfile`, `streakyBaseFlow`, `multiHarmonicStreakyProfile`,
  `multiHarmonicStreakyFlow`, `multiHarmonicStreakyProfile_one`,
  `streakyBaseProfile_add_period`, `multiHarmonicStreakyProfile_add_period`,
  `isClassicalDivergenceFreeOn_streakyBaseFlow`,
  `isClassicalDivergenceFreeOn_multiHarmonicStreakyFlow`.
* Bloch-wave decomposition: `blochSynthPeriod`, `floquetFreq_blochSynthPeriod`, `blochEnvelope`,
  `blochWaveDecomp`, `blochWaveDecomp_apply_eq_sum`, `blochWaveDecomp_quasiperiodic`,
  `blochWaveDecomp_periodic_of_fundamental`, `blochEnvelope_mode_recovery`,
  `eq_zero_of_blochEnvelope_eq_zero`, `blochEnvelope_parseval`, `hasDerivAt_blochWaveDecomp_t`,
  `hasDerivAt_blochWaveDecomp_x`, `hasDerivAt_blochWaveDecomp_z`, `hasDerivAt_blochEnvelope_y`,
  `hasDerivAt_second_blochEnvelope_y`, `hasDerivAt_second_blochWaveDecomp_x`,
  `hasDerivAt_second_blochWaveDecomp_z`, `blochEnvelope_intertwine_secondOrder`.
* Lifted operator & asymmetric Toeplitz projection: `blochIndex`, `blochIndex_mem_Icc`,
  `liftedHarmonicDiag`, `liftedCouplingToeplitz`, `liftedSecStabOp`,
  `isBlockToeplitz_liftedCouplingToeplitz`, `liftedSecStabOp_mulVec`,
  `liftedCouplingToeplitz_mulVec_fft`, `singleHarmonicCoupling`, `multiHarmonicCoupling`,
  `asymMultiHarmonicCoupling`, `asymMultiHarmonicCoupling_zero_sin`,
  `integral_exp_I_int_mul_kz0`, `integral_cos_harmonic_mul_blochEnvelope`,
  `integral_sin_harmonic_mul_blochEnvelope`, `liftedSecStabOp_asymMultiHarmonic_mulVec`,
  `asymMultiHarmonic_blochEnvelope_proj_eq_toeplitz`.

## Source correspondence

* Section 5 (`\label{sec.sec-instab}`, `\label{eq.streaky-base}`, `\label{eq.theta-decomp}`,
  lifting representation, and Section 5.1 `\label{eq.app-streaky-base}`) of `arXiv:2602.09137v3`.

-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2602_09137

open Complex MeasureTheory Set
open scoped BigOperators Matrix

/-! ### Section 1: Streaky Base Flows and Classical Divergence-Freeness -/

section StreakyBaseFlow

/-- Single-harmonic streaky streamwise velocity profile
`U(y, z) = U(y) + u_s(y) cos(k_{z0} z)` (`eq.streaky-base`). -/
def streakyBaseProfile (U uS : ℝ → ℝ) (kz0 y z : ℝ) : ℝ :=
  U y + uS y * Real.cos (kz0 * z)

/-- Function-level definitional formula for `streakyBaseProfile`. -/
theorem streakyBaseProfile_def (U uS : ℝ → ℝ) (kz0 : ℝ) :
    streakyBaseProfile U uS kz0 = fun y z ↦ U y + uS y * Real.cos (kz0 * z) := rfl

/-- Pointwise evaluation formula for `streakyBaseProfile`. -/
@[simp, grind =]
theorem streakyBaseProfile_apply (U uS : ℝ → ℝ) (kz0 y z : ℝ) :
    streakyBaseProfile U uS kz0 y z = U y + uS y * Real.cos (kz0 * z) := rfl

/-- Three-dimensional streamwise-constant single-harmonic streaky base velocity field
`(U(y, z), 0, 0)` on `ℝ³` (`eq.streaky-base`). -/
def streakyBaseFlow (U uS : ℝ → ℝ) (kz0 : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  streakyBaseProfile U uS kz0 (x 1) (x 2) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)

/-- Function-level definitional formula for `streakyBaseFlow`. -/
theorem streakyBaseFlow_def (U uS : ℝ → ℝ) (kz0 : ℝ) :
    streakyBaseFlow U uS kz0 = fun x ↦
      streakyBaseProfile U uS kz0 (x 1) (x 2) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := rfl

/-- Pointwise vector evaluation formula for `streakyBaseFlow`. -/
theorem streakyBaseFlow_apply (U uS : ℝ → ℝ) (kz0 : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    streakyBaseFlow U uS kz0 x =
      streakyBaseProfile U uS kz0 (x 1) (x 2) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := rfl

/-- Coordinate evaluation formula for `streakyBaseFlow`. -/
@[simp, grind =]
theorem streakyBaseFlow_coord (U uS : ℝ → ℝ) (kz0 : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (i : Fin 3) :
    streakyBaseFlow U uS kz0 x i =
      if i = 0 then U (x 1) + uS (x 1) * Real.cos (kz0 * x 2) else 0 := by
  fin_cases i <;> simp [streakyBaseFlow]

/-- Multi-harmonic streaky streamwise velocity profile
`U(y, z) = U(y) + ∑_{r=1}^{N_s} u_{s, r k_{z0}}(y) cos(r k_{z0} z)` (`eq.app-streaky-base`). -/
def multiHarmonicStreakyProfile (U : ℝ → ℝ) (uH : ℕ → ℝ → ℝ) (Ns : ℕ) (kz0 y z : ℝ) : ℝ :=
  U y + ∑ r ∈ Finset.Icc 1 Ns, uH r y * Real.cos ((r : ℝ) * kz0 * z)

/-- Function-level definitional formula for `multiHarmonicStreakyProfile`. -/
theorem multiHarmonicStreakyProfile_def (U : ℝ → ℝ) (uH : ℕ → ℝ → ℝ) (Ns : ℕ) (kz0 : ℝ) :
    multiHarmonicStreakyProfile U uH Ns kz0 =
      fun y z ↦ U y + ∑ r ∈ Finset.Icc 1 Ns, uH r y * Real.cos ((r : ℝ) * kz0 * z) := rfl

/-- Pointwise evaluation formula for `multiHarmonicStreakyProfile`. -/
@[simp, grind =]
theorem multiHarmonicStreakyProfile_apply (U : ℝ → ℝ) (uH : ℕ → ℝ → ℝ) (Ns : ℕ)
    (kz0 y z : ℝ) :
    multiHarmonicStreakyProfile U uH Ns kz0 y z =
      U y + ∑ r ∈ Finset.Icc 1 Ns, uH r y * Real.cos ((r : ℝ) * kz0 * z) := rfl

/-- Three-dimensional streamwise-constant multi-harmonic streaky base velocity field on `ℝ³`
(`eq.app-streaky-base`). -/
def multiHarmonicStreakyFlow (U : ℝ → ℝ) (uH : ℕ → ℝ → ℝ) (Ns : ℕ) (kz0 : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  multiHarmonicStreakyProfile U uH Ns kz0 (x 1) (x 2) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)

/-- Function-level definitional formula for `multiHarmonicStreakyFlow`. -/
theorem multiHarmonicStreakyFlow_def (U : ℝ → ℝ) (uH : ℕ → ℝ → ℝ) (Ns : ℕ) (kz0 : ℝ) :
    multiHarmonicStreakyFlow U uH Ns kz0 = fun x ↦
      multiHarmonicStreakyProfile U uH Ns kz0 (x 1) (x 2) •
        EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := rfl

/-- Pointwise vector evaluation formula for `multiHarmonicStreakyFlow`. -/
theorem multiHarmonicStreakyFlow_apply (U : ℝ → ℝ) (uH : ℕ → ℝ → ℝ) (Ns : ℕ) (kz0 : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    multiHarmonicStreakyFlow U uH Ns kz0 x =
      multiHarmonicStreakyProfile U uH Ns kz0 (x 1) (x 2) •
        EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := rfl

/-- Coordinate evaluation formula for `multiHarmonicStreakyFlow`. -/
@[simp, grind =]
theorem multiHarmonicStreakyFlow_coord (U : ℝ → ℝ) (uH : ℕ → ℝ → ℝ) (Ns : ℕ) (kz0 : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    multiHarmonicStreakyFlow U uH Ns kz0 x i =
      if i = 0 then
        U (x 1) + ∑ r ∈ Finset.Icc 1 Ns, uH r (x 1) * Real.cos ((r : ℝ) * kz0 * x 2)
      else 0 := by
  fin_cases i <;> simp [multiHarmonicStreakyFlow]

/-- At truncation order `N_s = 1`, `multiHarmonicStreakyProfile` reduces to
`streakyBaseProfile`. -/
theorem multiHarmonicStreakyProfile_one (U : ℝ → ℝ) (uH : ℕ → ℝ → ℝ) (kz0 y z : ℝ) :
    multiHarmonicStreakyProfile U uH 1 kz0 y z = streakyBaseProfile U (uH 1) kz0 y z := by
  simp [multiHarmonicStreakyProfile_apply, streakyBaseProfile_apply]

/-- Spanwise `2π / k_{z0}`-periodicity of the single-harmonic streaky base profile. -/
theorem streakyBaseProfile_add_period {U uS : ℝ → ℝ} {kz0 : ℝ} (hkz : kz0 ≠ 0) (y z : ℝ) :
    streakyBaseProfile U uS kz0 y (z + 2 * Real.pi / kz0) =
      streakyBaseProfile U uS kz0 y z := by
  simp only [streakyBaseProfile_apply]
  have harg : kz0 * (z + 2 * Real.pi / kz0) = kz0 * z + 2 * Real.pi := by
    field_simp
  rw [harg, Real.cos_add_two_pi]

/-- Spanwise `2π / k_{z0}`-periodicity of the multi-harmonic streaky base profile. -/
theorem multiHarmonicStreakyProfile_add_period {U : ℝ → ℝ} {uH : ℕ → ℝ → ℝ} (Ns : ℕ)
    {kz0 : ℝ} (hkz : kz0 ≠ 0) (y z : ℝ) :
    multiHarmonicStreakyProfile U uH Ns kz0 y (z + 2 * Real.pi / kz0) =
      multiHarmonicStreakyProfile U uH Ns kz0 y z := by
  simp only [multiHarmonicStreakyProfile_apply]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have harg : (r : ℝ) * kz0 * (z + 2 * Real.pi / kz0) =
      (r : ℝ) * kz0 * z + (r : ℝ) * (2 * Real.pi) := by
    field_simp
  rw [harg]
  simp

/-- Every `C¹` multi-harmonic streaky base flow `(U(y) + ∑ u_r(y) cos(r k_{z0} z), 0, 0)` is
classically divergence-free on any domain `Ω ⊆ ℝ³`. -/
theorem isClassicalDivergenceFreeOn_multiHarmonicStreakyFlow {U : ℝ → ℝ}
    {uH : ℕ → ℝ → ℝ} (Ns : ℕ) (hU : Differentiable ℝ U)
    (huH : ∀ r ∈ Finset.Icc 1 Ns, Differentiable ℝ (uH r))
    (kz0 : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 3))) :
    TauCeti.PDE.IsClassicalDivergenceFreeOn Ω (multiHarmonicStreakyFlow U uH Ns kz0) := by
  let p₁ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)
  let p₂ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)
  have hp1 : p₁ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) = 0 := by simp [p₁]
  have hp2 : p₂ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) = 0 := by simp [p₂]
  have hfd : ∀ x : EuclideanSpace ℝ (Fin 3),
      DifferentiableAt ℝ (multiHarmonicStreakyFlow U uH Ns kz0) x ∧
        TauCeti.PDE.pointwiseDiv (multiHarmonicStreakyFlow U uH Ns kz0) x = 0 := by
    intro x
    have hU_d := (hU (x 1)).hasDerivAt.comp_hasFDerivAt x p₁.hasFDerivAt
    have hterm : ∀ r ∈ Finset.Icc 1 Ns,
        ∃ Lr : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ,
          HasFDerivAt (fun x' : EuclideanSpace ℝ (Fin 3) ↦
            uH r (p₁ x') * Real.cos ((r : ℝ) * kz0 * p₂ x')) Lr x ∧
          Lr (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) = 0 := by
      intro r hr
      have hu_d := (huH r hr (x 1)).hasDerivAt.comp_hasFDerivAt x p₁.hasFDerivAt
      have hcos_1 : HasDerivAt (fun t : ℝ ↦ Real.cos ((r : ℝ) * kz0 * t))
          (-Real.sin ((r : ℝ) * kz0 * x 2) * ((r : ℝ) * kz0)) (x 2) :=
        (Real.hasDerivAt_cos _).comp (x 2) (by
          simpa using ((hasDerivAt_id' (x 2)).const_mul ((r : ℝ) * kz0)))
      have hcos_d := hcos_1.comp_hasFDerivAt x p₂.hasFDerivAt
      refine ⟨_, hu_d.mul hcos_d, ?_⟩
      simp [hp1, hp2]
    choose Lr hLr_d hLr_0 using hterm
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
    refine ⟨htot.differentiableAt, ?_⟩
    rw [TauCeti.PDE.pointwiseDiv_apply, htot.fderiv]
    change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3))
      (((deriv U (p₁ x) • p₁ +
          ∑ r ∈ (Finset.Icc 1 Ns).attach, Lr r.1 r.2).smulRight
          (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = 0
    rw [ContinuousLinearMap.coe_smulRight, LinearMap.trace_smulRight]
    simp only [ContinuousLinearMap.coe_coe, add_apply, smul_apply, sum_apply,
      smul_eq_mul, hp1, mul_zero, zero_add]
    exact Finset.sum_eq_zero fun r _ ↦ hLr_0 r.1 r.2
  exact ⟨Differentiable.differentiableOn fun x ↦ (hfd x).1, fun x _ ↦ (hfd x).2⟩

/-- Every `C¹` single-harmonic streaky base flow `(U(y) + u_s(y) cos(k_{z0} z), 0, 0)` is
classically divergence-free on any domain `Ω ⊆ ℝ³` (`eq.streaky-base`). -/
theorem isClassicalDivergenceFreeOn_streakyBaseFlow {U uS : ℝ → ℝ}
    (hU : Differentiable ℝ U) (huS : Differentiable ℝ uS)
    (kz0 : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 3))) :
    TauCeti.PDE.IsClassicalDivergenceFreeOn Ω (streakyBaseFlow U uS kz0) := by
  have heq : streakyBaseFlow U uS kz0 = multiHarmonicStreakyFlow U (fun _ ↦ uS) 1 kz0 := by
    ext x i; simp
  rw [heq]
  exact isClassicalDivergenceFreeOn_multiHarmonicStreakyFlow 1 hU (fun _ _ ↦ huS) kz0 Ω

end StreakyBaseFlow

/-! ### Section 2: Bloch-Wave Decomposition via `Fourier.floquetSynth` (`eq.theta-decomp`) -/

section BlochWaveDecomposition

/-- Fundamental synthetic period `Λ = 2π / ((2M + 1) k_{z0})` matching the Floquet–Bloch
quasimomenta `τ_m = m k_{z0}` to the spanwise streak period `2π / k_{z0}`. -/
def blochSynthPeriod (M : ℕ) (kz0 : ℝ) : ℝ :=
  2 * Real.pi / ((2 * M + 1 : ℝ) * kz0)

/-- Definitional formula for `blochSynthPeriod`. -/
theorem blochSynthPeriod_def (M : ℕ) (kz0 : ℝ) :
    blochSynthPeriod M kz0 = 2 * Real.pi / ((2 * M + 1 : ℝ) * kz0) := rfl

private lemma blochSynthPeriod_ne_zero (M : ℕ) {kz0 : ℝ} (hkz : kz0 ≠ 0) :
    blochSynthPeriod M kz0 ≠ 0 := by
  rw [blochSynthPeriod_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hN : (2 * (M : ℝ) + 1) ≠ 0 := by positivity
  positivity [hpi, hN, hkz]

private lemma mul_blochSynthPeriod_eq_period (M : ℕ) {kz0 : ℝ} (hkz : kz0 ≠ 0) :
    ((2 * M + 1 : ℕ) : ℝ) * blochSynthPeriod M kz0 = 2 * Real.pi / kz0 := by
  rw [blochSynthPeriod_def]
  have hN : (2 * (M : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp

/-- Under `Λ = blochSynthPeriod M kz0` with `kz0 ≠ 0`, the discrete Floquet–Bloch quasimomentum
`Fourier.floquetFreq M Λ m` equals `m * kz0`. -/
theorem floquetFreq_blochSynthPeriod (M : ℕ) {kz0 : ℝ} (hkz : kz0 ≠ 0) (m : ℤ) :
    Fourier.floquetFreq M (blochSynthPeriod M kz0) m = (m : ℝ) * kz0 := by
  rw [Fourier.floquetFreq_apply, blochSynthPeriod_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hN : (2 * (M : ℝ) + 1) ≠ 0 := by positivity
  field_simp

/-- Periodic spanwise Bloch envelope `∑_{m=-M}^M q_m(a) e^{i m k_{z0} z}` expressed via
`Fourier.floquetSynth` (`eq.theta-decomp`). -/
def blochEnvelope {α : Type*} (M : ℕ) (kz0 : ℝ) (q : ℤ → α → ℂ) (z : ℝ) (a : α) : ℂ :=
  Fourier.floquetSynth M (blochSynthPeriod M kz0) (fun m _ a' ↦ q m a') z a

/-- Function-level definitional formula for `blochEnvelope`. -/
theorem blochEnvelope_def {α : Type*} (M : ℕ) (kz0 : ℝ) (q : ℤ → α → ℂ) :
    blochEnvelope M kz0 q =
      Fourier.floquetSynth M (blochSynthPeriod M kz0) (fun m _ a' ↦ q m a') := rfl

/-- Pointwise evaluation formula for `blochEnvelope`. -/
theorem blochEnvelope_apply {α : Type*} (M : ℕ) (kz0 : ℝ) (q : ℤ → α → ℂ) (z : ℝ) (a : α) :
    blochEnvelope M kz0 q z a =
      Fourier.floquetSynth M (blochSynthPeriod M kz0) (fun m _ a' ↦ q m a') z a := rfl

/-- Explicit exponential-sum form of `blochEnvelope` when `kz0 ≠ 0`. -/
theorem blochEnvelope_eq_sum {α : Type*} (M : ℕ) {kz0 : ℝ} (hkz : kz0 ≠ 0)
    (q : ℤ → α → ℂ) (z : ℝ) (a : α) :
    blochEnvelope M kz0 q z a =
      ∑ m ∈ Finset.Icc (-(M : ℤ)) M,
        Complex.exp (Complex.I * (((m : ℝ) * kz0 * z : ℝ) : ℂ)) * q m a := by
  rw [blochEnvelope_apply, Fourier.floquetSynth_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [floquetFreq_blochSynthPeriod M hkz m]; push_cast; ring_nf

/-- Exact `2π / k_{z0}`-periodicity of the Bloch envelope `blochEnvelope` via
`Fourier.floquetSynth_add_multiPeriod`. -/
theorem blochEnvelope_add_period {α : Type*} (M : ℕ) {kz0 : ℝ} (hkz : kz0 ≠ 0)
    (q : ℤ → α → ℂ) (z : ℝ) (a : α) :
    blochEnvelope M kz0 q (z + 2 * Real.pi / kz0) a = blochEnvelope M kz0 q z a := by
  rw [blochEnvelope_apply, blochEnvelope_apply, ← mul_blochSynthPeriod_eq_period M hkz]
  exact Fourier.floquetSynth_add_multiPeriod (blochSynthPeriod_ne_zero M hkz)
    (fun _ _ _ _ ↦ rfl) z a

/-- Full three-dimensional spatio-temporal Bloch-wave decomposition
`q(x, a, z, t) = e^{λ t} e^{i(α_x x + γ z)} ∑_{m=-M}^M q_m(a) e^{i m k_{z0} z}`
(`eq.theta-decomp`). -/
def blochWaveDecomp {α : Type*} (M : ℕ) (lam : ℂ) (αx γ kz0 : ℝ) (q : ℤ → α → ℂ)
    (x : ℝ) (a : α) (z t : ℝ) : ℂ :=
  Complex.exp (lam * (t : ℂ)) * Complex.exp (Complex.I * ((αx : ℂ) * x + (γ : ℂ) * z)) *
    blochEnvelope M kz0 q z a

/-- Function-level definitional formula for `blochWaveDecomp`. -/
theorem blochWaveDecomp_def {α : Type*} (M : ℕ) (lam : ℂ) (αx γ kz0 : ℝ)
    (q : ℤ → α → ℂ) :
    blochWaveDecomp M lam αx γ kz0 q =
      fun (x : ℝ) (a : α) (z t : ℝ) ↦
        Complex.exp (lam * (t : ℂ)) * Complex.exp (Complex.I * ((αx : ℂ) * x + (γ : ℂ) * z)) *
          blochEnvelope M kz0 q z a := rfl

/-- Pointwise evaluation formula for `blochWaveDecomp`. -/
theorem blochWaveDecomp_apply {α : Type*} (M : ℕ) (lam : ℂ) (αx γ kz0 : ℝ)
    (q : ℤ → α → ℂ) (x : ℝ) (a : α) (z t : ℝ) :
    blochWaveDecomp M lam αx γ kz0 q x a z t =
      Complex.exp (lam * (t : ℂ)) * Complex.exp (Complex.I * ((αx : ℂ) * x + (γ : ℂ) * z)) *
        blochEnvelope M kz0 q z a := rfl

/-- Explicit truncated Bloch-wave sum expansion (`eq.theta-decomp`) for `kz0 ≠ 0`. -/
theorem blochWaveDecomp_apply_eq_sum {α : Type*} (M : ℕ) (lam : ℂ) (αx γ : ℝ)
    {kz0 : ℝ} (hkz : kz0 ≠ 0) (q : ℤ → α → ℂ) (x : ℝ) (a : α) (z t : ℝ) :
    blochWaveDecomp M lam αx γ kz0 q x a z t =
      Complex.exp (lam * (t : ℂ)) * Complex.exp (Complex.I * ((αx : ℂ) * x + (γ : ℂ) * z)) *
        ∑ m ∈ Finset.Icc (-(M : ℤ)) M,
          Complex.exp (Complex.I * (((m : ℝ) * kz0 * z : ℝ) : ℂ)) * q m a := by
  rw [blochWaveDecomp_apply, blochEnvelope_eq_sum M hkz]

/-- Floquet quasiperiodicity of `blochWaveDecomp` over one fundamental spanwise streak period
`2π / k_{z0}`, accumulating phase factor `e^{i γ (2π / k_{z0})}`. -/
theorem blochWaveDecomp_quasiperiodic {α : Type*} (M : ℕ) (lam : ℂ) (αx γ : ℝ)
    {kz0 : ℝ} (hkz : kz0 ≠ 0) (q : ℤ → α → ℂ) (x : ℝ) (a : α) (z t : ℝ) :
    blochWaveDecomp M lam αx γ kz0 q x a (z + 2 * Real.pi / kz0) t =
      Complex.exp (Complex.I * ((γ : ℂ) * ((2 * Real.pi / kz0 : ℝ) : ℂ))) *
        blochWaveDecomp M lam αx γ kz0 q x a z t := by
  simp only [blochWaveDecomp_apply, blochEnvelope_add_period M hkz]
  have hexp :
      Complex.exp (Complex.I * ((αx : ℂ) * x + (γ : ℂ) * ((z + 2 * Real.pi / kz0 : ℝ) : ℂ))) =
        Complex.exp (Complex.I * ((γ : ℂ) * ((2 * Real.pi / kz0 : ℝ) : ℂ))) *
          Complex.exp (Complex.I * ((αx : ℂ) * x + (γ : ℂ) * z)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]; ring

/-- Fundamental Bloch-wave mode (`γ = 0`) is strictly `2π / k_{z0}`-periodic in `z`. -/
theorem blochWaveDecomp_periodic_of_fundamental {α : Type*} (M : ℕ) (lam : ℂ) (αx : ℝ)
    {kz0 : ℝ} (hkz : kz0 ≠ 0) (q : ℤ → α → ℂ) (x : ℝ) (a : α) (z t : ℝ) :
    blochWaveDecomp M lam αx 0 kz0 q x a (z + 2 * Real.pi / kz0) t =
      blochWaveDecomp M lam αx 0 kz0 q x a z t := by
  simpa using blochWaveDecomp_quasiperiodic M lam αx 0 hkz q x a z t

/-- Exact mode recovery from the Bloch envelope via `Fourier.floquetMode_floquetSynth`. -/
theorem blochEnvelope_mode_recovery {α : Type*} (M : ℕ) {kz0 : ℝ} (hkz : kz0 ≠ 0)
    (q : ℤ → α → ℂ) {m : ℤ} (hm : m ∈ Finset.Icc (-(M : ℤ)) M) (z : ℝ) (a : α) :
    Fourier.floquetMode M (blochSynthPeriod M kz0)
        (fun z' a' ↦ blochEnvelope M kz0 q z' a') m z a =
      ((2 * M + 1 : ℕ) : ℂ) * q m a := by
  rw [blochEnvelope_def]
  exact Fourier.floquetMode_floquetSynth (blochSynthPeriod_ne_zero M hkz)
    (fun _ _ _ ↦ rfl) hm z

/-- Mode-wise vanishing uniqueness for `blochEnvelope` via
`Fourier.eq_zero_of_floquetSynth_eq_zero`. -/
theorem eq_zero_of_blochEnvelope_eq_zero {α : Type*} (M : ℕ) {kz0 : ℝ} (hkz : kz0 ≠ 0)
    (q : ℤ → α → ℂ) (a : α) (h0 : ∀ z, blochEnvelope M kz0 q z a = 0) :
    ∀ m ∈ Finset.Icc (-(M : ℤ)) M, q m a = 0 := by
  rw [blochEnvelope_def] at h0
  exact fun m hm ↦ Fourier.eq_zero_of_floquetSynth_eq_zero (blochSynthPeriod_ne_zero M hkz)
    (fun _ _ _ ↦ rfl) h0 m hm 0

/-- Pointwise Parseval sum-of-squares identity for `blochEnvelope` via
`Fourier.sum_norm_sq_floquetSynth`. -/
theorem blochEnvelope_parseval {α : Type*} (M : ℕ) {kz0 : ℝ} (hkz : kz0 ≠ 0)
    (q : ℤ → α → ℂ) (z : ℝ) (a : α) :
    ∑ k ∈ Finset.Icc (-(M : ℤ)) M,
        ‖blochEnvelope M kz0 q (z + (k : ℝ) * blochSynthPeriod M kz0) a‖ ^ 2 =
      (2 * M + 1 : ℝ) * ∑ m ∈ Finset.Icc (-(M : ℤ)) M, ‖q m a‖ ^ 2 := by
  rw [blochEnvelope_def]
  exact Fourier.sum_norm_sq_floquetSynth (blochSynthPeriod_ne_zero M hkz)
    (fun _ _ _ ↦ rfl) z

/-- Time-derivative intertwining for `blochWaveDecomp`: `∂_t` multiplies by `λ`. -/
theorem hasDerivAt_blochWaveDecomp_t {α : Type*} (M : ℕ) (lam : ℂ) (αx γ kz0 : ℝ)
    (q : ℤ → α → ℂ) (x : ℝ) (a : α) (z t : ℝ) :
    HasDerivAt (fun s ↦ blochWaveDecomp M lam αx γ kz0 q x a z s)
      (lam * blochWaveDecomp M lam αx γ kz0 q x a z t) t := by
  have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (lam * (s : ℂ)))
      (Complex.exp (lam * (t : ℂ)) * lam) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ lam * (s : ℂ)) lam t := by
      simpa using ((hasDerivAt_id' t).ofReal_comp).const_mul lam
    exact hlin.cexp
  have hconst := hexp.mul_const
    (Complex.exp (Complex.I * ((αx : ℂ) * x + (γ : ℂ) * z)) * blochEnvelope M kz0 q z a)
  convert hconst using 1
  · ext s; simp only [blochWaveDecomp_apply]; ring
  · simp only [blochWaveDecomp_apply]; ring

/-- Streamwise-derivative intertwining for `blochWaveDecomp`: `∂_x` multiplies by `i α_x`. -/
theorem hasDerivAt_blochWaveDecomp_x {α : Type*} (M : ℕ) (lam : ℂ) (αx γ kz0 : ℝ)
    (q : ℤ → α → ℂ) (x : ℝ) (a : α) (z t : ℝ) :
    HasDerivAt (fun s ↦ blochWaveDecomp M lam αx γ kz0 q s a z t)
      (Complex.I * (αx : ℂ) * blochWaveDecomp M lam αx γ kz0 q x a z t) x := by
  have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * ((αx : ℂ) * (s : ℂ) + (γ : ℂ) * z)))
      (Complex.exp (Complex.I * ((αx : ℂ) * x + (γ : ℂ) * z)) * (Complex.I * (αx : ℂ))) x := by
    have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * ((αx : ℂ) * (s : ℂ) + (γ : ℂ) * z))
        (Complex.I * (αx : ℂ)) x := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (αx : ℂ) * (s : ℂ) + (γ : ℂ) * z) (αx : ℂ) x := by
        simpa using (((hasDerivAt_id' x).ofReal_comp).const_mul (αx : ℂ)).add_const
          ((γ : ℂ) * (z : ℂ))
      simpa using h1.const_mul Complex.I
    exact hlin.cexp
  have hmul := (hexp.const_mul (Complex.exp (lam * (t : ℂ)))).mul_const (blochEnvelope M kz0 q z a)
  convert hmul using 1
  · ext s; rfl
  · simp only [blochWaveDecomp_apply]; ring

/-- Spanwise-derivative intertwining for `blochWaveDecomp` via `Fourier.hasDerivAt_floquetSynth_x`:
`∂_z` multiplies the `m`-th mode `q_m` by `i (γ + m k_{z0})`. -/
theorem hasDerivAt_blochWaveDecomp_z {α : Type*} (M : ℕ) (lam : ℂ) (αx γ : ℝ)
    {kz0 : ℝ} (hkz : kz0 ≠ 0) (q : ℤ → α → ℂ) (x : ℝ) (a : α) (z t : ℝ) :
    HasDerivAt (fun s ↦ blochWaveDecomp M lam αx γ kz0 q x a s t)
      (blochWaveDecomp M lam αx γ kz0
        (fun m a' ↦ Complex.I * ((γ : ℂ) + (m : ℂ) * (kz0 : ℂ)) * q m a') x a z t) z := by
  have henv : HasDerivAt (fun s ↦ blochEnvelope M kz0 q s a)
      (blochEnvelope M kz0
        (fun m a' ↦ Complex.I * ((m : ℂ) * (kz0 : ℂ)) * q m a') z a) z := by
    have hfs := Fourier.hasDerivAt_floquetSynth_x (M := M) (Λ := blochSynthPeriod M kz0)
      (V := fun m _ a' ↦ q m a') (Vx := fun _ _ _ ↦ 0) (x := z) (y := a)
      fun _ _ ↦ hasDerivAt_const z _
    convert hfs using 1
    · rw [blochEnvelope_def]
    · rw [blochEnvelope_def, Fourier.floquetSynth_apply, Fourier.floquetSynth_apply]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [floquetFreq_blochSynthPeriod M hkz m]
      push_cast
      ring
  have hphase : HasDerivAt
      (fun s : ℝ ↦ Complex.exp (Complex.I * ((αx : ℂ) * x + (γ : ℂ) * (s : ℂ))))
      (Complex.exp (Complex.I * ((αx : ℂ) * x + (γ : ℂ) * z)) * (Complex.I * (γ : ℂ))) z := by
    have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * ((αx : ℂ) * x + (γ : ℂ) * (s : ℂ)))
        (Complex.I * (γ : ℂ)) z := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (αx : ℂ) * x + (γ : ℂ) * (s : ℂ)) (γ : ℂ) z := by
        simpa using (((hasDerivAt_id' z).ofReal_comp).const_mul (γ : ℂ)).const_add
          ((αx : ℂ) * (x : ℂ))
      simpa using h1.const_mul Complex.I
    exact hlin.cexp
  have hprod := (hphase.mul henv).const_mul (Complex.exp (lam * (t : ℂ)))
  convert hprod using 1
  · ext s; simp only [blochWaveDecomp_apply, Pi.mul_apply]; ring
  · simp only [blochWaveDecomp_apply, blochEnvelope_apply, Fourier.floquetSynth_apply,
      floquetFreq_blochSynthPeriod M hkz, mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    push_cast; ring

/-- Wall-normal derivative intertwining for `blochEnvelope` via
`Fourier.hasDerivAt_floquetSynth_y`. -/
theorem hasDerivAt_blochEnvelope_y {M : ℕ} {kz0 z y : ℝ} {q qy : ℤ → ℝ → ℂ}
    (hq : ∀ m ∈ Finset.Icc (-(M : ℤ)) M, HasDerivAt (fun s ↦ q m s) (qy m y) y) :
    HasDerivAt (fun s ↦ blochEnvelope M kz0 q z s) (blochEnvelope M kz0 qy z y) y := by
  simpa only [blochEnvelope_apply] using
    Fourier.hasDerivAt_floquetSynth_y (M := M) (Λ := blochSynthPeriod M kz0)
      (V := fun m _ s ↦ q m s) (Vy := fun m _ s ↦ qy m s) (x := z) (y := y) hq

/-- Second-order wall-normal derivative intertwining for `blochEnvelope`:
`∂_{yy}` applies componentwise to `q_{yy}`. -/
theorem hasDerivAt_second_blochEnvelope_y {M : ℕ} {kz0 z y : ℝ} {qy qyy : ℤ → ℝ → ℂ}
    (hqy : ∀ m ∈ Finset.Icc (-(M : ℤ)) M, HasDerivAt (fun s ↦ qy m s) (qyy m y) y) :
    HasDerivAt (fun s ↦ blochEnvelope M kz0 qy z s) (blochEnvelope M kz0 qyy z y) y := by
  simpa only [blochEnvelope_apply] using
    Fourier.hasDerivAt_second_floquetSynth_y (M := M) (Λ := blochSynthPeriod M kz0)
      (Vy := fun m _ s ↦ qy m s) (Vyy := fun m _ s ↦ qyy m s) (x := z) (y := y) hqy

/-- Second-order streamwise derivative intertwining for `blochWaveDecomp`:
`∂_{xx}` multiplies `blochWaveDecomp` by `-α_x²`. -/
theorem hasDerivAt_second_blochWaveDecomp_x {α : Type*} (M : ℕ) (lam : ℂ) (αx γ kz0 : ℝ)
    (q : ℤ → α → ℂ) (x : ℝ) (a : α) (z t : ℝ) :
    HasDerivAt
      (fun s ↦ Complex.I * (αx : ℂ) * blochWaveDecomp M lam αx γ kz0 q s a z t)
      (-((αx : ℂ) ^ 2) * blochWaveDecomp M lam αx γ kz0 q x a z t) x := by
  have hd := (hasDerivAt_blochWaveDecomp_x M lam αx γ kz0 q x a z t).const_mul
    (Complex.I * (αx : ℂ))
  convert hd using 1
  calc -((αx : ℂ) ^ 2) * blochWaveDecomp M lam αx γ kz0 q x a z t
      = (Complex.I ^ 2) * ((αx : ℂ) ^ 2) * blochWaveDecomp M lam αx γ kz0 q x a z t := by
        rw [Complex.I_sq]; ring
    _ = Complex.I * (αx : ℂ) *
          (Complex.I * (αx : ℂ) * blochWaveDecomp M lam αx γ kz0 q x a z t) := by
        ring

/-- Second-order spanwise derivative intertwining for `blochWaveDecomp` via
`Fourier.hasDerivAt_second_floquetSynth_x`: `∂_{zz}` multiplies the `m`-th mode by
`-(γ + m k_{z0})²`. -/
theorem hasDerivAt_second_blochWaveDecomp_z {α : Type*} (M : ℕ) (lam : ℂ) (αx γ : ℝ)
    {kz0 : ℝ} (hkz : kz0 ≠ 0) (q : ℤ → α → ℂ) (x : ℝ) (a : α) (z t : ℝ) :
    HasDerivAt
      (fun s ↦ blochWaveDecomp M lam αx γ kz0
        (fun m a' ↦ Complex.I * ((γ : ℂ) + (m : ℂ) * (kz0 : ℂ)) * q m a') x a s t)
      (blochWaveDecomp M lam αx γ kz0
        (fun m a' ↦ -(((γ : ℂ) + (m : ℂ) * (kz0 : ℂ)) ^ 2) * q m a') x a z t) z := by
  have h1 := hasDerivAt_blochWaveDecomp_z M lam αx γ hkz
    (fun m a' ↦ Complex.I * ((γ : ℂ) + (m : ℂ) * (kz0 : ℂ)) * q m a') x a z t
  convert h1 using 2
  funext m a'
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination -(((γ : ℂ) + (m : ℂ) * (kz0 : ℂ)) ^ 2 * q m a') * hI2

/-- General second-order differential-operator intertwining for `blochWaveDecomp`: combines
`∂_{xx}`, `∂_{zz}`, `∂_{yy}`, `∂_x`, `∂_z`, `∂_y`, and scalar multiplication on `C²`
mode profiles `(q, qy, qyy)`, using `Fourier.floquetSynth_intertwine_secondOrder`. -/
theorem blochEnvelope_intertwine_secondOrder {M : ℕ} (lam : ℂ) (αx γ : ℝ) {kz0 : ℝ}
    (hkz : kz0 ≠ 0) (a₂₀ a₁₁ a₀₂ a₁₀ a₀₁ a₀₀ : ℂ)
    (q qy qyy : ℤ → ℝ → ℂ) (x y z t : ℝ)
    (hqy : ∀ m ∈ Finset.Icc (-(M : ℤ)) M, HasDerivAt (fun s ↦ q m s) (qy m y) y)
    (hqyy : ∀ m ∈ Finset.Icc (-(M : ℤ)) M, HasDerivAt (fun s ↦ qy m s) (qyy m y) y) :
    let u : ℝ → ℝ → ℝ → ℝ → ℂ := fun x' y' z' t' ↦ blochWaveDecomp M lam αx γ kz0 q x' y' z' t'
    let uz : ℝ → ℝ → ℝ → ℝ → ℂ := fun x' y' z' t' ↦
      blochWaveDecomp M lam αx γ kz0
        (fun m s ↦ Complex.I * ((γ : ℂ) + (m : ℂ) * (kz0 : ℂ)) * q m s) x' y' z' t'
    let uzz : ℝ → ℝ → ℝ → ℝ → ℂ := fun x' y' z' t' ↦
      blochWaveDecomp M lam αx γ kz0
        (fun m s ↦ -(((γ : ℂ) + (m : ℂ) * (kz0 : ℂ)) ^ 2) * q m s) x' y' z' t'
    let uy : ℝ → ℝ → ℝ → ℝ → ℂ := fun x' y' z' t' ↦ blochWaveDecomp M lam αx γ kz0 qy x' y' z' t'
    let uzy : ℝ → ℝ → ℝ → ℝ → ℂ := fun x' y' z' t' ↦
      blochWaveDecomp M lam αx γ kz0
        (fun m s ↦ Complex.I * ((γ : ℂ) + (m : ℂ) * (kz0 : ℂ)) * qy m s) x' y' z' t'
    let uyy : ℝ → ℝ → ℝ → ℝ → ℂ := fun x' y' z' t' ↦ blochWaveDecomp M lam αx γ kz0 qyy x' y' z' t'
    HasDerivAt (fun s ↦ u x y s t) (uz x y z t) z ∧
    HasDerivAt (fun s ↦ uz x y s t) (uzz x y z t) z ∧
    HasDerivAt (fun s ↦ u x s z t) (uy x y z t) y ∧
    HasDerivAt (fun s ↦ uz x s z t) (uzy x y z t) y ∧
    HasDerivAt (fun s ↦ uy x s z t) (uyy x y z t) y ∧
    (a₂₀ * uzz x y z t + a₁₁ * uzy x y z t + a₀₂ * uyy x y z t +
      a₁₀ * uz x y z t + a₀₁ * uy x y z t + a₀₀ * u x y z t =
      blochWaveDecomp M lam αx γ kz0
        (fun m s ↦
          (a₂₀ * (-(((γ : ℂ) + (m : ℂ) * (kz0 : ℂ)) ^ 2)) +
            a₁₀ * (Complex.I * ((γ : ℂ) + (m : ℂ) * (kz0 : ℂ))) + a₀₀) * q m s +
          (a₁₁ * (Complex.I * ((γ : ℂ) + (m : ℂ) * (kz0 : ℂ))) + a₀₁) * qy m s +
          a₀₂ * qyy m s)
        x y z t) := by
  refine ⟨hasDerivAt_blochWaveDecomp_z M lam αx γ hkz q x y z t,
    hasDerivAt_second_blochWaveDecomp_z M lam αx γ hkz q x y z t,
    ?_, ?_, ?_, ?_⟩
  · simpa only [blochWaveDecomp_apply] using
      (hasDerivAt_blochEnvelope_y hqy).const_mul
        (Complex.exp (lam * (t : ℂ)) * Complex.exp (Complex.I * ((αx : ℂ) * x + (γ : ℂ) * z)))
  · refine by
      simpa only [blochWaveDecomp_apply] using
        (hasDerivAt_blochEnvelope_y (M := M) (kz0 := kz0) (z := z) (y := y)
          (q := fun m s ↦ Complex.I * ((γ : ℂ) + (m : ℂ) * (kz0 : ℂ)) * q m s)
          (qy := fun m s ↦ Complex.I * ((γ : ℂ) + (m : ℂ) * (kz0 : ℂ)) * qy m s)
          (fun m hm ↦ (hqy m hm).const_mul _)).const_mul
          (Complex.exp (lam * (t : ℂ)) * Complex.exp (Complex.I * ((αx : ℂ) * x + (γ : ℂ) * z)))
  · simpa only [blochWaveDecomp_apply] using
      (hasDerivAt_second_blochEnvelope_y hqyy).const_mul
        (Complex.exp (lam * (t : ℂ)) * Complex.exp (Complex.I * ((αx : ℂ) * x + (γ : ℂ) * z)))
  · have hfs := Fourier.floquetSynth_intertwine_secondOrder (M := M)
      (Λ := blochSynthPeriod M kz0) a₂₀ a₁₁ a₀₂ a₁₀ a₀₁ a₀₀
      (fun m _ s ↦ q m s)
      (fun m _ s ↦ Complex.I * (γ : ℂ) * q m s)
      (fun m _ s ↦ qy m s)
      (fun m _ s ↦ -((γ : ℂ) ^ 2) * q m s)
      (fun m _ s ↦ Complex.I * (γ : ℂ) * qy m s)
      (fun m _ s ↦ qyy m s)
      z y
    simp only [blochWaveDecomp_apply, blochEnvelope_apply]
    set P : ℂ := Complex.exp (lam * (t : ℂ)) *
      Complex.exp (Complex.I * ((αx : ℂ) * x + (γ : ℂ) * z))
    have hcoeff_left :
        a₂₀ * (P * Fourier.floquetSynth M (blochSynthPeriod M kz0)
            (fun m s s' ↦ -(((γ : ℂ) + (m : ℂ) * (kz0 : ℂ)) ^ 2) * q m s') z y) +
          a₁₁ * (P * Fourier.floquetSynth M (blochSynthPeriod M kz0)
            (fun m s s' ↦ Complex.I * ((γ : ℂ) + (m : ℂ) * (kz0 : ℂ)) * qy m s') z y) +
          a₀₂ * (P * Fourier.floquetSynth M (blochSynthPeriod M kz0)
            (fun m s s' ↦ qyy m s') z y) +
          a₁₀ * (P * Fourier.floquetSynth M (blochSynthPeriod M kz0)
            (fun m s s' ↦ Complex.I * ((γ : ℂ) + (m : ℂ) * (kz0 : ℂ)) * q m s') z y) +
          a₀₁ * (P * Fourier.floquetSynth M (blochSynthPeriod M kz0)
            (fun m s s' ↦ qy m s') z y) +
          a₀₀ * (P * Fourier.floquetSynth M (blochSynthPeriod M kz0)
            (fun m s s' ↦ q m s') z y) =
        P * (a₂₀ * Fourier.floquetSynth M (blochSynthPeriod M kz0)
              (fun m s s' ↦ (-((γ : ℂ) ^ 2) * q m s') +
                2 * Complex.I * (Fourier.floquetFreq M (blochSynthPeriod M kz0) m : ℂ) *
                  (Complex.I * (γ : ℂ) * q m s') -
                (Fourier.floquetFreq M (blochSynthPeriod M kz0) m : ℂ) ^ 2 * q m s') z y +
            a₁₁ * Fourier.floquetSynth M (blochSynthPeriod M kz0)
              (fun m s s' ↦ Complex.I * (γ : ℂ) * qy m s' +
                Complex.I * (Fourier.floquetFreq M (blochSynthPeriod M kz0) m : ℂ) * qy m s') z y +
            a₀₂ * Fourier.floquetSynth M (blochSynthPeriod M kz0)
              (fun m s s' ↦ qyy m s') z y +
            a₁₀ * Fourier.floquetSynth M (blochSynthPeriod M kz0)
              (fun m s s' ↦ Complex.I * (γ : ℂ) * q m s' +
                Complex.I * (Fourier.floquetFreq M (blochSynthPeriod M kz0) m : ℂ) * q m s') z y +
            a₀₁ * Fourier.floquetSynth M (blochSynthPeriod M kz0)
              (fun m s s' ↦ qy m s') z y +
            a₀₀ * Fourier.floquetSynth M (blochSynthPeriod M kz0)
              (fun m s s' ↦ q m s') z y) := by
      have heq1 : ∀ m : ℤ,
          (-((γ : ℂ) ^ 2) * q m y +
            2 * Complex.I * (((m : ℝ) * kz0 : ℝ) : ℂ) * (Complex.I * (γ : ℂ) * q m y) -
            (((m : ℝ) * kz0 : ℝ) : ℂ) ^ 2 * q m y) =
          -(((γ : ℂ) + (m : ℂ) * (kz0 : ℂ)) ^ 2) * q m y := fun m ↦ by
        have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
        push_cast
        linear_combination (2 * (γ : ℂ) * ((m : ℂ) * (kz0 : ℂ)) * q m y) * hI2
      have heq2 : ∀ m : ℤ,
          Complex.I * (γ : ℂ) * qy m y + Complex.I * (((m : ℝ) * kz0 : ℝ) : ℂ) * qy m y =
            Complex.I * ((γ : ℂ) + (m : ℂ) * (kz0 : ℂ)) * qy m y := fun m ↦ by
        push_cast; ring
      have heq3 : ∀ m : ℤ,
          Complex.I * (γ : ℂ) * q m y + Complex.I * (((m : ℝ) * kz0 : ℝ) : ℂ) * q m y =
            Complex.I * ((γ : ℂ) + (m : ℂ) * (kz0 : ℂ)) * q m y := fun m ↦ by
        push_cast; ring
      have h1' :
          Fourier.floquetSynth M (blochSynthPeriod M kz0)
            (fun m s s' ↦ (-((γ : ℂ) ^ 2) * q m s') +
              2 * Complex.I * (Fourier.floquetFreq M (blochSynthPeriod M kz0) m : ℂ) *
                (Complex.I * (γ : ℂ) * q m s') -
              (Fourier.floquetFreq M (blochSynthPeriod M kz0) m : ℂ) ^ 2 * q m s') z y =
          Fourier.floquetSynth M (blochSynthPeriod M kz0)
            (fun m s s' ↦ -(((γ : ℂ) + (m : ℂ) * (kz0 : ℂ)) ^ 2) * q m s') z y := by
        simp only [Fourier.floquetSynth_apply, floquetFreq_blochSynthPeriod M hkz]
        exact Finset.sum_congr rfl fun m _ ↦ by rw [heq1 m]
      have h2' :
          Fourier.floquetSynth M (blochSynthPeriod M kz0)
            (fun m s s' ↦ Complex.I * (γ : ℂ) * qy m s' +
              Complex.I * (Fourier.floquetFreq M (blochSynthPeriod M kz0) m : ℂ) * qy m s') z y =
          Fourier.floquetSynth M (blochSynthPeriod M kz0)
            (fun m s s' ↦ Complex.I * ((γ : ℂ) + (m : ℂ) * (kz0 : ℂ)) * qy m s') z y := by
        simp only [Fourier.floquetSynth_apply, floquetFreq_blochSynthPeriod M hkz]
        exact Finset.sum_congr rfl fun m _ ↦ by rw [heq2 m]
      have h3' :
          Fourier.floquetSynth M (blochSynthPeriod M kz0)
            (fun m s s' ↦ Complex.I * (γ : ℂ) * q m s' +
              Complex.I * (Fourier.floquetFreq M (blochSynthPeriod M kz0) m : ℂ) * q m s') z y =
          Fourier.floquetSynth M (blochSynthPeriod M kz0)
            (fun m s s' ↦ Complex.I * ((γ : ℂ) + (m : ℂ) * (kz0 : ℂ)) * q m s') z y := by
        simp only [Fourier.floquetSynth_apply, floquetFreq_blochSynthPeriod M hkz]
        exact Finset.sum_congr rfl fun m _ ↦ by rw [heq3 m]
      rw [h1', h2', h3']
      ring
    calc a₂₀ * (P * Fourier.floquetSynth M (blochSynthPeriod M kz0)
            (fun m s s' ↦ -(((γ : ℂ) + (m : ℂ) * (kz0 : ℂ)) ^ 2) * q m s') z y) +
          a₁₁ * (P * Fourier.floquetSynth M (blochSynthPeriod M kz0)
            (fun m s s' ↦ Complex.I * ((γ : ℂ) + (m : ℂ) * (kz0 : ℂ)) * qy m s') z y) +
          a₀₂ * (P * Fourier.floquetSynth M (blochSynthPeriod M kz0)
            (fun m s s' ↦ qyy m s') z y) +
          a₁₀ * (P * Fourier.floquetSynth M (blochSynthPeriod M kz0)
            (fun m s s' ↦ Complex.I * ((γ : ℂ) + (m : ℂ) * (kz0 : ℂ)) * q m s') z y) +
          a₀₁ * (P * Fourier.floquetSynth M (blochSynthPeriod M kz0)
            (fun m s s' ↦ qy m s') z y) +
          a₀₀ * (P * Fourier.floquetSynth M (blochSynthPeriod M kz0)
            (fun m s s' ↦ q m s') z y)
        = P * _ := hcoeff_left
      _ = P * Fourier.floquetSynth M (blochSynthPeriod M kz0) _ z y := by rw [hfs]
      _ = _ := by
          congr 1
          simp only [Fourier.floquetSynth_apply, floquetFreq_blochSynthPeriod M hkz]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          congr 1
          have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
          push_cast
          linear_combination ((a₂₀ * (2 * (γ : ℂ) * ((m : ℂ) * (kz0 : ℂ))) * q m y) * hI2)

end BlochWaveDecomposition

/-! ### Section 3: Lifted Block-Diagonal + Block-Toeplitz Operator and Witnesses -/

section LiftedOperator

/-- Centered Bloch harmonic index `m = i - M ∈ {-M, ..., M}` associated with `i : Fin (2M + 1)`. -/
def blochIndex (M : ℕ) (i : Fin (2 * M + 1)) : ℤ :=
  (i : ℤ) - (M : ℤ)

/-- Definitional formula for `blochIndex`. -/
theorem blochIndex_def (M : ℕ) (i : Fin (2 * M + 1)) :
    blochIndex M i = (i : ℤ) - (M : ℤ) := rfl

/-- Every `blochIndex M i` lies in the symmetric window `[-M, M]`. -/
theorem blochIndex_mem_Icc (M : ℕ) (i : Fin (2 * M + 1)) :
    blochIndex M i ∈ Finset.Icc (-(M : ℤ)) M := by
  simp only [blochIndex_def, Finset.mem_Icc]
  have hi := i.isLt
  omega

/-- Lifted block-diagonal operator representing uncoupled spanwise Bloch harmonics `L_m`. -/
def liftedHarmonicDiag {α : Type*} (M : ℕ) (L : ℤ → Matrix α α ℂ) :
    Matrix (Fin (2 * M + 1) × α) (Fin (2 * M + 1) × α) ℂ :=
  Matrix.blockDiagRect (fun i : Fin (2 * M + 1) ↦ L (blochIndex M i))

/-- Definitional formula for `liftedHarmonicDiag`. -/
theorem liftedHarmonicDiag_def {α : Type*} (M : ℕ) (L : ℤ → Matrix α α ℂ) :
    liftedHarmonicDiag M L =
      Matrix.blockDiagRect (fun i : Fin (2 * M + 1) ↦ L (blochIndex M i)) := rfl

/-- Entrywise formula for `liftedHarmonicDiag`. -/
@[simp, grind =]
theorem liftedHarmonicDiag_apply {α : Type*} (M : ℕ) (L : ℤ → Matrix α α ℂ)
    (i j : Fin (2 * M + 1)) (a b : α) :
    liftedHarmonicDiag M L (i, a) (j, b) = if i = j then L (blochIndex M i) a b else 0 :=
  rfl

/-- Lifted block-Toeplitz coupling operator generated by harmonic-difference blocks `K(m - n)`. -/
def liftedCouplingToeplitz {α : Type*} (M : ℕ) (K : ℤ → Matrix α α ℂ) :
    Matrix (Fin (2 * M + 1) × α) (Fin (2 * M + 1) × α) ℂ :=
  Matrix.blockToeplitz
    (fun d : Fin (2 * M + 1) ↦ K (d : ℤ))
    (fun d : Fin (2 * M + 1) ↦ K (-(d : ℤ)))

/-- Definitional formula for `liftedCouplingToeplitz`. -/
theorem liftedCouplingToeplitz_def {α : Type*} (M : ℕ) (K : ℤ → Matrix α α ℂ) :
    liftedCouplingToeplitz M K =
      Matrix.blockToeplitz
        (fun d : Fin (2 * M + 1) ↦ K (d : ℤ))
        (fun d : Fin (2 * M + 1) ↦ K (-(d : ℤ))) := rfl

/-- Exact entrywise formula `liftedCouplingToeplitz M K (i, a) (j, b) = K (m_i - m_j) a b`
valid for all block indices `i, j : Fin (2M + 1)`. -/
@[simp, grind =]
theorem liftedCouplingToeplitz_apply {α : Type*} (M : ℕ) (K : ℤ → Matrix α α ℂ)
    (i j : Fin (2 * M + 1)) (a b : α) :
    liftedCouplingToeplitz M K (i, a) (j, b) = K (blochIndex M i - blochIndex M j) a b := by
  rw [liftedCouplingToeplitz_def, Matrix.blockToeplitz_apply]
  rcases le_or_gt (j : ℕ) (i : ℕ) with hji | hij
  · simp only [hji, ↓reduceIte]
    have hsub : (((i - j : Fin (2 * M + 1)) : ℕ) : ℤ) = blochIndex M i - blochIndex M j := by
      have hi := i.isLt
      rw [Fin.val_sub, show 2 * M + 1 - j.val + i.val = (i.val - j.val) + (2 * M + 1) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      simp only [blochIndex_def]; omega
    rw [hsub]
  · simp only [not_le.mpr hij, ↓reduceIte]
    have hsub : -(((j - i : Fin (2 * M + 1)) : ℕ) : ℤ) = blochIndex M i - blochIndex M j := by
      have hj := j.isLt
      rw [Fin.val_sub, show 2 * M + 1 - i.val + j.val = (j.val - i.val) + (2 * M + 1) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      simp only [blochIndex_def]; omega
    rw [hsub]

/-- Lifted secondary-stability operator `A = liftedHarmonicDiag M L + liftedCouplingToeplitz M K`
(Section 5, lifting representation). -/
def liftedSecStabOp {α : Type*} (M : ℕ) (L K : ℤ → Matrix α α ℂ) :
    Matrix (Fin (2 * M + 1) × α) (Fin (2 * M + 1) × α) ℂ :=
  liftedHarmonicDiag M L + liftedCouplingToeplitz M K

/-- Definitional formula for `liftedSecStabOp`. -/
theorem liftedSecStabOp_def {α : Type*} (M : ℕ) (L K : ℤ → Matrix α α ℂ) :
    liftedSecStabOp M L K = liftedHarmonicDiag M L + liftedCouplingToeplitz M K := rfl

/-- Entrywise formula for `liftedSecStabOp`. -/
theorem liftedSecStabOp_apply {α : Type*} (M : ℕ) (L K : ℤ → Matrix α α ℂ)
    (i j : Fin (2 * M + 1)) (a b : α) :
    liftedSecStabOp M L K (i, a) (j, b) =
      (if i = j then L (blochIndex M i) a b else 0) +
        K (blochIndex M i - blochIndex M j) a b := by
  simp [liftedSecStabOp_def]

/-- The lifted harmonic-coupling operator `liftedCouplingToeplitz M K` is block Toeplitz. -/
theorem isBlockToeplitz_liftedCouplingToeplitz {α : Type*} (M : ℕ) (K : ℤ → Matrix α α ℂ) :
    Matrix.IsBlockToeplitz (liftedCouplingToeplitz M K) :=
  Matrix.isBlockToeplitz_blockToeplitz _ _

/-- Action of `liftedSecStabOp M L K` on a lifted block vector `v`. -/
theorem liftedSecStabOp_mulVec {α : Type*} [Fintype α] (M : ℕ) (L K : ℤ → Matrix α α ℂ)
    (v : Fin (2 * M + 1) × α → ℂ) (i : Fin (2 * M + 1)) (a : α) :
    (liftedSecStabOp M L K *ᵥ v) (i, a) =
      (L (blochIndex M i) *ᵥ fun b ↦ v (i, b)) a +
        ∑ j : Fin (2 * M + 1), (K (blochIndex M i - blochIndex M j) *ᵥ fun b ↦ v (j, b)) a := by
  rw [liftedSecStabOp_def, Matrix.add_mulVec, Pi.add_apply, liftedHarmonicDiag_def,
    Matrix.blockDiagRect_mulVec]
  congr 1
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.mulVec, dotProduct, liftedCouplingToeplitz_apply]

/-- FFT block-circulant embedding matvec factorization of `liftedCouplingToeplitz M K` via
`Matrix.mulVec_blockToeplitz_complex_eq_fft`. -/
theorem liftedCouplingToeplitz_mulVec_fft {α : Type*} [Fintype α] (M : ℕ)
    (K : ℤ → Matrix α α ℂ) (v : Fin (2 * M + 1) × α → ℂ) (i : Fin (2 * M + 1)) (a : α) :
    (liftedCouplingToeplitz M K *ᵥ v) (i, a) =
      ((Matrix.posDFTMatrix (2 * (2 * M + 1)))ᴴ *ᵥ fun k ↦
        (Matrix.blockCirculantFreq
          (Matrix.blockToeplitzEmbedBlocks (liftedCouplingToeplitz M K)) k *ᵥ fun b ↦
          (Matrix.posDFTMatrix (2 * (2 * M + 1)) *ᵥ fun q ↦
            Matrix.zeroPadBlock v (q, b)) k) a)
        (Fin.castLE (Nat.le_mul_of_pos_left (2 * M + 1) two_pos) i) := by
  have : NeZero (2 * M + 1) := ⟨Nat.succ_ne_zero (2 * M)⟩
  exact Matrix.mulVec_blockToeplitz_complex_eq_fft
    (isBlockToeplitz_liftedCouplingToeplitz M K) v i a

/-- Single-harmonic block-Toeplitz coupling kernel generated by `u_s(y) cos(k_{z0} z)`,
placing `(1/2) • C` on the `±1` diagonals. -/
def singleHarmonicCoupling {α : Type*} (C : Matrix α α ℂ) (d : ℤ) : Matrix α α ℂ :=
  if d = 1 ∨ d = -1 then (1 / 2 : ℂ) • C else 0

/-- Definitional formula for `singleHarmonicCoupling`. -/
theorem singleHarmonicCoupling_def {α : Type*} (C : Matrix α α ℂ) (d : ℤ) :
    singleHarmonicCoupling C d = if d = 1 ∨ d = -1 then (1 / 2 : ℂ) • C else 0 := rfl

/-- Entrywise formula for `singleHarmonicCoupling`. -/
@[simp, grind =]
theorem singleHarmonicCoupling_apply {α : Type*} (C : Matrix α α ℂ) (d : ℤ) (a b : α) :
    singleHarmonicCoupling C d a b = if d = 1 ∨ d = -1 then (1 / 2 : ℂ) * C a b else 0 := by
  rw [singleHarmonicCoupling_def]
  split_ifs <;> simp

/-- Multi-harmonic block-Toeplitz coupling kernel generated by
`∑_{r=1}^{N_s} u_{s, r k_{z0}}(y) cos(r k_{z0} z)`, placing `(1/2) • uC r` on the `±r`
diagonals. -/
def multiHarmonicCoupling {α : Type*} (uC : ℕ → Matrix α α ℂ) (Ns : ℕ) (d : ℤ) :
    Matrix α α ℂ :=
  ∑ r ∈ Finset.Icc 1 Ns,
    if d = (r : ℤ) ∨ d = -(r : ℤ) then (1 / 2 : ℂ) • uC r else 0

/-- Definitional formula for `multiHarmonicCoupling`. -/
theorem multiHarmonicCoupling_def {α : Type*} (uC : ℕ → Matrix α α ℂ) (Ns : ℕ) (d : ℤ) :
    multiHarmonicCoupling uC Ns d =
      ∑ r ∈ Finset.Icc 1 Ns,
        if d = (r : ℤ) ∨ d = -(r : ℤ) then (1 / 2 : ℂ) • uC r else 0 := rfl

/-- Entrywise formula for `multiHarmonicCoupling`. -/
@[simp, grind =]
theorem multiHarmonicCoupling_apply {α : Type*} (uC : ℕ → Matrix α α ℂ) (Ns : ℕ)
    (d : ℤ) (a b : α) :
    multiHarmonicCoupling uC Ns d a b =
      ∑ r ∈ Finset.Icc 1 Ns,
        if d = (r : ℤ) ∨ d = -(r : ℤ) then (1 / 2 : ℂ) * uC r a b else 0 := by
  rw [multiHarmonicCoupling_def, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  split_ifs <;> simp

/-- Asymmetric multi-harmonic block-Toeplitz coupling kernel capturing both `cos(r k_{z0} z)`
terms (`U_b ∂_x`, `v ∂_y U_b`, coupling `(1/2) • Kcos r` on `d = ±r`) and `sin(r k_{z0} z)`
spanwise-stretching terms (`w ∂_z U_b`, coupling `(-i/2) • Ksin r` on `d = +r` and
`(i/2) • Ksin r` on `d = -r`, breaking `K(-r) = K(r)`). -/
def asymMultiHarmonicCoupling {α : Type*} (Kcos Ksin : ℕ → Matrix α α ℂ) (Ns : ℕ) (d : ℤ) :
    Matrix α α ℂ :=
  ∑ r ∈ Finset.Icc 1 Ns,
    (if d = (r : ℤ) then (1 / 2 : ℂ) • Kcos r + (-Complex.I / 2) • Ksin r
     else if d = -(r : ℤ) then (1 / 2 : ℂ) • Kcos r + (Complex.I / 2) • Ksin r
     else 0)

/-- Definitional formula for `asymMultiHarmonicCoupling`. -/
theorem asymMultiHarmonicCoupling_def {α : Type*} (Kcos Ksin : ℕ → Matrix α α ℂ)
    (Ns : ℕ) (d : ℤ) :
    asymMultiHarmonicCoupling Kcos Ksin Ns d =
      ∑ r ∈ Finset.Icc 1 Ns,
        (if d = (r : ℤ) then (1 / 2 : ℂ) • Kcos r + (-Complex.I / 2) • Ksin r
         else if d = -(r : ℤ) then (1 / 2 : ℂ) • Kcos r + (Complex.I / 2) • Ksin r
         else 0) := rfl

/-- Entrywise formula for `asymMultiHarmonicCoupling`. -/
@[simp, grind =]
theorem asymMultiHarmonicCoupling_apply {α : Type*} (Kcos Ksin : ℕ → Matrix α α ℂ)
    (Ns : ℕ) (d : ℤ) (a b : α) :
    asymMultiHarmonicCoupling Kcos Ksin Ns d a b =
      ∑ r ∈ Finset.Icc 1 Ns,
        (if d = (r : ℤ) then (1 / 2 : ℂ) * Kcos r a b + (-Complex.I / 2) * Ksin r a b
         else if d = -(r : ℤ) then (1 / 2 : ℂ) * Kcos r a b + (Complex.I / 2) * Ksin r a b
         else 0) := by
  rw [asymMultiHarmonicCoupling_def, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  split_ifs <;> simp

/-- When `Ksin = 0`, `asymMultiHarmonicCoupling` reduces to `multiHarmonicCoupling`. -/
theorem asymMultiHarmonicCoupling_zero_sin {α : Type*} (Kcos : ℕ → Matrix α α ℂ)
    (Ns : ℕ) (d : ℤ) :
    asymMultiHarmonicCoupling Kcos 0 Ns d = multiHarmonicCoupling Kcos Ns d := by
  ext a b
  simp only [asymMultiHarmonicCoupling_apply, multiHarmonicCoupling_apply, Pi.zero_apply,
    Matrix.zero_apply, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
  by_cases h1 : d = (r : ℤ)
  · simp [h1]
  · by_cases h2 : d = -(r : ℤ)
    · simp [h2]
    · simp [h1, h2]

/-- Period orthogonality `(k_{z0} / (2π)) ∫₀^{2π/k_{z0}} exp(i k k_{z0} z) dz = δ_{k, 0}` for
`k_{z0} ≠ 0`. -/
theorem integral_exp_I_int_mul_kz0 {kz0 : ℝ} (hkz : kz0 ≠ 0) (k : ℤ) :
    ((kz0 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ z in (0 : ℝ)..(2 * Real.pi / kz0),
          Complex.exp (Complex.I * (((k : ℝ) * kz0 * z : ℝ) : ℂ)) =
      if k = 0 then 1 else 0 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hkzC : (kz0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkz
  by_cases hk : k = 0
  · subst hk
    simp only [Int.cast_zero, zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one, ↓reduceIte]
    rw [← Complex.ofReal_mul]
    norm_cast
    field_simp
  · simp only [hk, ↓reduceIte]
    let c : ℂ := Complex.I * (((k : ℝ) * kz0 : ℝ) : ℂ)
    have hc : c ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero
        (Complex.ofReal_ne_zero.mpr (mul_ne_zero (Int.cast_ne_zero.mpr hk) hkz))
    let F : ℝ → ℂ := fun z ↦ c⁻¹ * Complex.exp (c * (z : ℂ))
    have hderiv : ∀ z ∈ Set.uIcc (0 : ℝ) (2 * Real.pi / kz0),
        HasDerivAt F (Complex.exp (Complex.I * (((k : ℝ) * kz0 * z : ℝ) : ℂ))) z := by
      intro z _
      have hlin : HasDerivAt (fun s : ℝ ↦ c * (s : ℂ)) c z := by
        simpa using ((hasDerivAt_id' z).ofReal_comp).const_mul c
      have hcomp := (hlin.cexp).const_mul c⁻¹
      convert hcomp using 1
      rw [mul_comm (Complex.exp (c * (z : ℂ))) c, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
      congr 1; dsimp only [c]; push_cast; ring
    have hint : IntervalIntegrable
        (fun z ↦ Complex.exp (Complex.I * (((k : ℝ) * kz0 * z : ℝ) : ℂ)))
        volume 0 (2 * Real.pi / kz0) :=
      (by fun_prop : Continuous fun z : ℝ ↦
        Complex.exp (Complex.I * (((k : ℝ) * kz0 * z : ℝ) : ℂ))).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have htop : c * ((2 * Real.pi / kz0 : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
      dsimp only [c]; push_cast; field_simp
    have hFtop : F (2 * Real.pi / kz0) = c⁻¹ := by
      dsimp only [F]; rw [htop, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hF0 : F 0 = c⁻¹ := by
      dsimp only [F]; simp
    rw [hFtop, hF0, sub_self, mul_zero]

lemma complex_ofReal_cos_eq (θ : ℝ) :
    (Real.cos θ : ℂ) =
      (1 / 2 : ℂ) * (Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-Complex.I * (θ : ℂ))) := by
  have h1 : Complex.exp (Complex.I * (θ : ℂ)) =
      Complex.cos (θ : ℂ) + Complex.I * Complex.sin (θ : ℂ) := by
    rw [mul_comm, Complex.exp_mul_I]; ring
  have h2 : Complex.exp (-Complex.I * (θ : ℂ)) =
      Complex.cos (θ : ℂ) - Complex.I * Complex.sin (θ : ℂ) := by
    rw [show -Complex.I * (θ : ℂ) = (-(θ : ℂ)) * Complex.I by ring, Complex.exp_mul_I,
      Complex.cos_neg, Complex.sin_neg]
    ring
  rw [Complex.ofReal_cos, h1, h2]
  ring

lemma complex_ofReal_sin_eq (θ : ℝ) :
    (Real.sin θ : ℂ) =
      (-Complex.I / 2 : ℂ) *
        (Complex.exp (Complex.I * (θ : ℂ)) - Complex.exp (-Complex.I * (θ : ℂ))) := by
  have h1 : Complex.exp (Complex.I * (θ : ℂ)) =
      Complex.cos (θ : ℂ) + Complex.I * Complex.sin (θ : ℂ) := by
    rw [mul_comm, Complex.exp_mul_I]; ring
  have h2 : Complex.exp (-Complex.I * (θ : ℂ)) =
      Complex.cos (θ : ℂ) - Complex.I * Complex.sin (θ : ℂ) := by
    rw [show -Complex.I * (θ : ℂ) = (-(θ : ℂ)) * Complex.I by ring, Complex.exp_mul_I,
      Complex.cos_neg, Complex.sin_neg]
    ring
  rw [Complex.ofReal_sin, h1, h2]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination Complex.sin (θ : ℂ) * hI2

lemma sum_fin_blochIndex {M : ℕ} {β : Type*} [AddCommMonoid β] (f : ℤ → β) :
    ∑ j : Fin (2 * M + 1), f (blochIndex M j) = ∑ m ∈ Finset.Icc (-(M : ℤ)) M, f m := by
  refine Finset.sum_bij (fun j _ ↦ blochIndex M j) ?_ ?_ ?_ ?_
  · intro j _; exact blochIndex_mem_Icc M j
  · intro j₁ _ j₂ _ h; simp only [blochIndex_def] at h; exact Fin.ext (by omega)
  · intro m hm; simp only [Finset.mem_Icc] at hm
    refine ⟨⟨(m + (M : ℤ)).toNat, by omega⟩, Finset.mem_univ _, ?_⟩
    simp only [blochIndex_def]; omega
  · intro _ _; rfl

/-- Exact continuous period projection of a harmonic `cos` profile times `blochEnvelope M kz0 q`
onto Bloch mode `n ∈ [-M, M]`. -/
theorem integral_cos_harmonic_mul_blochEnvelope {α : Type*} (M : ℕ) (r : ℤ)
    {kz0 : ℝ} (hkz : kz0 ≠ 0) (q : ℤ → α → ℂ) {n : ℤ} (a : α) :
    ((kz0 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ z in (0 : ℝ)..(2 * Real.pi / kz0),
          Complex.exp (-Complex.I * (((n : ℝ) * kz0 * z : ℝ) : ℂ)) *
            (Real.cos ((r : ℝ) * kz0 * z) : ℂ) * blochEnvelope M kz0 q z a =
      (1 / 2 : ℂ) *
        ((if n - r ∈ Finset.Icc (-(M : ℤ)) M then q (n - r) a else 0) +
         (if n + r ∈ Finset.Icc (-(M : ℤ)) M then q (n + r) a else 0)) := by
  let E : ℤ → ℝ → ℂ := fun k z ↦ Complex.exp (Complex.I * (((k : ℝ) * kz0 * z : ℝ) : ℂ))
  have hE_add : ∀ k₁ k₂ : ℤ, ∀ z : ℝ, E k₁ z * E k₂ z = E (k₁ + k₂) z := by
    intro k₁ k₂ z; dsimp only [E]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hE_int : ∀ (c : ℂ) (k : ℤ),
      IntervalIntegrable (fun z ↦ c * E k z) volume 0 (2 * Real.pi / kz0) := fun c k ↦
    (by fun_prop : Continuous fun z : ℝ ↦ c * E k z).intervalIntegrable _ _
  have hint_eq :
      (fun z : ℝ ↦
        Complex.exp (-Complex.I * (((n : ℝ) * kz0 * z : ℝ) : ℂ)) *
          (Real.cos ((r : ℝ) * kz0 * z) : ℂ) * blochEnvelope M kz0 q z a) =
        fun z : ℝ ↦
          ∑ m ∈ Finset.Icc (-(M : ℤ)) M,
            (((1 / 2 : ℂ) * q m a) * E (m + r - n) z +
             ((1 / 2 : ℂ) * q m a) * E (m - r - n) z) := by
    ext z
    rw [blochEnvelope_eq_sum M hkz q z a, complex_ofReal_cos_eq]
    have hE_neg : Complex.exp (-Complex.I * (((n : ℝ) * kz0 * z : ℝ) : ℂ)) = E (-n) z := by
      dsimp only [E]; congr 1; push_cast; ring
    have hEr : Complex.exp (Complex.I * (((r : ℝ) * kz0 * z : ℝ) : ℂ)) = E r z := rfl
    have hEmr : Complex.exp (-Complex.I * (((r : ℝ) * kz0 * z : ℝ) : ℂ)) = E (-r) z := by
      dsimp only [E]; congr 1; push_cast; ring
    rw [hE_neg, hEr, hEmr, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    change E (-n) z * ((1 / 2 : ℂ) * (E r z + E (-r) z)) * (E m z * q m a) = _
    have h1 : E (-n) z * ((1 / 2 : ℂ) * E r z) * (E m z * q m a) =
        ((1 / 2 : ℂ) * q m a) * (E (-n) z * (E r z * E m z)) := by ring
    have h2 : E (-n) z * ((1 / 2 : ℂ) * E (-r) z) * (E m z * q m a) =
        ((1 / 2 : ℂ) * q m a) * (E (-n) z * (E (-r) z * E m z)) := by ring
    rw [mul_add, mul_add, add_mul, h1, h2, hE_add, hE_add, hE_add, hE_add,
      show (-n + (r + m) : ℤ) = m + r - n by omega,
      show (-n + (-r + m) : ℤ) = m - r - n by omega]
  rw [hint_eq, intervalIntegral.integral_finsetSum fun m _ ↦ (hE_int _ _).add (hE_int _ _),
    Finset.mul_sum]
  have hrsum :
      ∑ m ∈ Finset.Icc (-(M : ℤ)) M,
        ((kz0 / (2 * Real.pi) : ℝ) : ℂ) *
          ∫ z in (0 : ℝ)..(2 * Real.pi / kz0),
            (((1 / 2 : ℂ) * q m a) * E (m + r - n) z +
             ((1 / 2 : ℂ) * q m a) * E (m - r - n) z) =
        (∑ m ∈ Finset.Icc (-(M : ℤ)) M,
          (1 / 2 : ℂ) * (if m = n - r then q m a else 0)) +
        (∑ m ∈ Finset.Icc (-(M : ℤ)) M,
          (1 / 2 : ℂ) * (if m = n + r then q m a else 0)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [intervalIntegral.integral_add (hE_int _ _) (hE_int _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hI1 : ((kz0 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ z in (0 : ℝ)..(2 * Real.pi / kz0), E (m + r - n) z =
        if m = n - r then 1 else 0 := by
      rw [integral_exp_I_int_mul_kz0 hkz (m + r - n)]
      simp only [show m + r - n = 0 ↔ m = n - r by omega]
    have hI2 : ((kz0 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ z in (0 : ℝ)..(2 * Real.pi / kz0), E (m - r - n) z =
        if m = n + r then 1 else 0 := by
      rw [integral_exp_I_int_mul_kz0 hkz (m - r - n)]
      simp only [show m - r - n = 0 ↔ m = n + r by omega]
    rw [mul_add, ← mul_assoc, mul_comm ((kz0 / (2 * Real.pi) : ℝ) : ℂ) ((1 / 2 : ℂ) * q m a),
      mul_assoc ((1 / 2 : ℂ) * q m a), hI1, ← mul_assoc,
      mul_comm ((kz0 / (2 * Real.pi) : ℝ) : ℂ) ((1 / 2 : ℂ) * q m a),
      mul_assoc ((1 / 2 : ℂ) * q m a), hI2]
    split_ifs <;> ring
  rw [hrsum, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.sum_ite_eq']
  ring

/-- Exact continuous period projection of a harmonic `sin` profile times `blochEnvelope M kz0 q`
onto Bloch mode `n ∈ [-M, M]`: produces `-i/2` on the `n - r` mode and `+i/2` on `n + r`. -/
theorem integral_sin_harmonic_mul_blochEnvelope {α : Type*} (M : ℕ) (r : ℤ)
    {kz0 : ℝ} (hkz : kz0 ≠ 0) (q : ℤ → α → ℂ) {n : ℤ} (a : α) :
    ((kz0 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ z in (0 : ℝ)..(2 * Real.pi / kz0),
          Complex.exp (-Complex.I * (((n : ℝ) * kz0 * z : ℝ) : ℂ)) *
            (Real.sin ((r : ℝ) * kz0 * z) : ℂ) * blochEnvelope M kz0 q z a =
      (-Complex.I / 2 : ℂ) *
          (if n - r ∈ Finset.Icc (-(M : ℤ)) M then q (n - r) a else 0) +
        (Complex.I / 2 : ℂ) *
          (if n + r ∈ Finset.Icc (-(M : ℤ)) M then q (n + r) a else 0) := by
  let E : ℤ → ℝ → ℂ := fun k z ↦ Complex.exp (Complex.I * (((k : ℝ) * kz0 * z : ℝ) : ℂ))
  have hE_add : ∀ k₁ k₂ : ℤ, ∀ z : ℝ, E k₁ z * E k₂ z = E (k₁ + k₂) z := by
    intro k₁ k₂ z; dsimp only [E]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hE_int : ∀ (c : ℂ) (k : ℤ),
      IntervalIntegrable (fun z ↦ c * E k z) volume 0 (2 * Real.pi / kz0) := fun c k ↦
    (by fun_prop : Continuous fun z : ℝ ↦ c * E k z).intervalIntegrable _ _
  have hint_eq :
      (fun z : ℝ ↦
        Complex.exp (-Complex.I * (((n : ℝ) * kz0 * z : ℝ) : ℂ)) *
          (Real.sin ((r : ℝ) * kz0 * z) : ℂ) * blochEnvelope M kz0 q z a) =
        fun z : ℝ ↦
          ∑ m ∈ Finset.Icc (-(M : ℤ)) M,
            (((-Complex.I / 2 : ℂ) * q m a) * E (m + r - n) z +
             ((Complex.I / 2 : ℂ) * q m a) * E (m - r - n) z) := by
    ext z
    rw [blochEnvelope_eq_sum M hkz q z a, complex_ofReal_sin_eq]
    have hE_neg : Complex.exp (-Complex.I * (((n : ℝ) * kz0 * z : ℝ) : ℂ)) = E (-n) z := by
      dsimp only [E]; congr 1; push_cast; ring
    have hEr : Complex.exp (Complex.I * (((r : ℝ) * kz0 * z : ℝ) : ℂ)) = E r z := rfl
    have hEmr : Complex.exp (-Complex.I * (((r : ℝ) * kz0 * z : ℝ) : ℂ)) = E (-r) z := by
      dsimp only [E]; congr 1; push_cast; ring
    rw [hE_neg, hEr, hEmr, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    change E (-n) z * ((-Complex.I / 2 : ℂ) * (E r z - E (-r) z)) * (E m z * q m a) = _
    have h1 : E (-n) z * ((-Complex.I / 2 : ℂ) * E r z) * (E m z * q m a) =
        ((-Complex.I / 2 : ℂ) * q m a) * (E (-n) z * (E r z * E m z)) := by ring
    have h2 : E (-n) z * ((-Complex.I / 2 : ℂ) * E (-r) z) * (E m z * q m a) =
        ((-Complex.I / 2 : ℂ) * q m a) * (E (-n) z * (E (-r) z * E m z)) := by ring
    rw [mul_sub, mul_sub, sub_mul, h1, h2, hE_add, hE_add, hE_add, hE_add,
      show (-n + (r + m) : ℤ) = m + r - n by omega,
      show (-n + (-r + m) : ℤ) = m - r - n by omega]
    ring
  rw [hint_eq, intervalIntegral.integral_finsetSum fun m _ ↦ (hE_int _ _).add (hE_int _ _),
    Finset.mul_sum]
  have hrsum :
      ∑ m ∈ Finset.Icc (-(M : ℤ)) M,
        ((kz0 / (2 * Real.pi) : ℝ) : ℂ) *
          ∫ z in (0 : ℝ)..(2 * Real.pi / kz0),
            (((-Complex.I / 2 : ℂ) * q m a) * E (m + r - n) z +
             ((Complex.I / 2 : ℂ) * q m a) * E (m - r - n) z) =
        (∑ m ∈ Finset.Icc (-(M : ℤ)) M,
          (-Complex.I / 2 : ℂ) * (if m = n - r then q m a else 0)) +
        (∑ m ∈ Finset.Icc (-(M : ℤ)) M,
          (Complex.I / 2 : ℂ) * (if m = n + r then q m a else 0)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [intervalIntegral.integral_add (hE_int _ _) (hE_int _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hI1 : ((kz0 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ z in (0 : ℝ)..(2 * Real.pi / kz0), E (m + r - n) z =
        if m = n - r then 1 else 0 := by
      rw [integral_exp_I_int_mul_kz0 hkz (m + r - n)]
      simp only [show m + r - n = 0 ↔ m = n - r by omega]
    have hI2 : ((kz0 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ z in (0 : ℝ)..(2 * Real.pi / kz0), E (m - r - n) z =
        if m = n + r then 1 else 0 := by
      rw [integral_exp_I_int_mul_kz0 hkz (m - r - n)]
      simp only [show m - r - n = 0 ↔ m = n + r by omega]
    rw [mul_add, ← mul_assoc,
      mul_comm ((kz0 / (2 * Real.pi) : ℝ) : ℂ) ((-Complex.I / 2 : ℂ) * q m a),
      mul_assoc ((-Complex.I / 2 : ℂ) * q m a), hI1, ← mul_assoc,
      mul_comm ((kz0 / (2 * Real.pi) : ℝ) : ℂ) ((Complex.I / 2 : ℂ) * q m a),
      mul_assoc ((Complex.I / 2 : ℂ) * q m a), hI2]
    split_ifs <;> ring
  rw [hrsum, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.sum_ite_eq']

/-- Action of `liftedSecStabOp M L (asymMultiHarmonicCoupling Kcos Ksin Ns)` on a lifted block
vector. -/
theorem liftedSecStabOp_asymMultiHarmonic_mulVec {α : Type*} [Fintype α]
    (M Ns : ℕ) (L : ℤ → Matrix α α ℂ) (Kcos Ksin : ℕ → Matrix α α ℂ)
    (q : ℤ → α → ℂ) (i : Fin (2 * M + 1)) (a : α) :
    (liftedSecStabOp M L (asymMultiHarmonicCoupling Kcos Ksin Ns) *ᵥ
        fun p ↦ q (blochIndex M p.1) p.2) (i, a) =
      (L (blochIndex M i) *ᵥ fun b ↦ q (blochIndex M i) b) a +
        ∑ r ∈ Finset.Icc 1 Ns,
          ((if blochIndex M i - (r : ℤ) ∈ Finset.Icc (-(M : ℤ)) M then
              (((1 / 2 : ℂ) • Kcos r + (-Complex.I / 2) • Ksin r) *ᵥ
                fun b ↦ q (blochIndex M i - (r : ℤ)) b) a else 0) +
           (if blochIndex M i + (r : ℤ) ∈ Finset.Icc (-(M : ℤ)) M then
              (((1 / 2 : ℂ) • Kcos r + (Complex.I / 2) • Ksin r) *ᵥ
                fun b ↦ q (blochIndex M i + (r : ℤ)) b) a else 0)) := by
  rw [liftedSecStabOp_mulVec]
  congr 1
  have hterm : ∀ j : Fin (2 * M + 1),
      (asymMultiHarmonicCoupling Kcos Ksin Ns
          (blochIndex M i - blochIndex M j) *ᵥ fun b ↦ q (blochIndex M j) b) a =
        ∑ r ∈ Finset.Icc 1 Ns,
          (if blochIndex M i - blochIndex M j = (r : ℤ) then
             (((1 / 2 : ℂ) • Kcos r + (-Complex.I / 2) • Ksin r) *ᵥ
               fun b ↦ q (blochIndex M j) b) a
           else if blochIndex M i - blochIndex M j = -(r : ℤ) then
             (((1 / 2 : ℂ) • Kcos r + (Complex.I / 2) • Ksin r) *ᵥ
               fun b ↦ q (blochIndex M j) b) a
           else 0) := by
    intro j
    simp only [Matrix.mulVec, dotProduct, asymMultiHarmonicCoupling_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    split_ifs <;> simp [add_mul]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
  have hsplit : ∀ m : ℤ,
      (if blochIndex M i - m = (r : ℤ) then
         (((1 / 2 : ℂ) • Kcos r + (-Complex.I / 2) • Ksin r) *ᵥ fun b ↦ q m b) a
       else if blochIndex M i - m = -(r : ℤ) then
         (((1 / 2 : ℂ) • Kcos r + (Complex.I / 2) • Ksin r) *ᵥ fun b ↦ q m b) a
       else 0) =
        (if m = blochIndex M i - (r : ℤ) then
           (((1 / 2 : ℂ) • Kcos r + (-Complex.I / 2) • Ksin r) *ᵥ fun b ↦ q m b) a
         else 0) +
        (if m = blochIndex M i + (r : ℤ) then
           (((1 / 2 : ℂ) • Kcos r + (Complex.I / 2) • Ksin r) *ᵥ fun b ↦ q m b) a
         else 0) := by
    intro m
    have hne : blochIndex M i - (r : ℤ) ≠ blochIndex M i + (r : ℤ) := by omega
    have h1 : blochIndex M i - m = (r : ℤ) ↔ m = blochIndex M i - (r : ℤ) := by omega
    have h2 : blochIndex M i - m = -(r : ℤ) ↔ m = blochIndex M i + (r : ℤ) := by omega
    simp only [h1, h2]
    by_cases hm1 : m = blochIndex M i - (r : ℤ)
    · subst hm1; simp [hne]
    · by_cases hm2 : m = blochIndex M i + (r : ℤ)
      · subst hm2; simp [hm1]
      · simp [hm1, hm2]
  rw [sum_fin_blochIndex (f := fun m ↦
    if blochIndex M i - m = (r : ℤ) then
      (((1 / 2 : ℂ) • Kcos r + (-Complex.I / 2) • Ksin r) *ᵥ fun b ↦ q m b) a
    else if blochIndex M i - m = -(r : ℤ) then
      (((1 / 2 : ℂ) • Kcos r + (Complex.I / 2) • Ksin r) *ᵥ fun b ↦ q m b) a
    else 0)]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']

/-- **Asymmetric cos/sin harmonic-multiplication Toeplitz projection theorem**:
projects the general matrix harmonic multiplication
`L_n + ∑_{r=1}^{N_s} (cos(r k_{z0} z) Kcos_r + sin(r k_{z0} z) Ksin_r)`
acting on the Bloch envelope onto mode `n = blochIndex M i` and proves exact equality with
`liftedSecStabOp M (fun _ ↦ L₀) (asymMultiHarmonicCoupling Kcos Ksin Ns) *ᵥ q`. -/
theorem asymMultiHarmonic_blochEnvelope_proj_eq_toeplitz {α : Type*} [Fintype α]
    (M Ns : ℕ) (L₀ : Matrix α α ℂ) (Kcos Ksin : ℕ → Matrix α α ℂ)
    {kz0 : ℝ} (hkz : kz0 ≠ 0) (q : ℤ → α → ℂ) (i : Fin (2 * M + 1)) (a : α) :
    ((kz0 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ z in (0 : ℝ)..(2 * Real.pi / kz0),
          Complex.exp (-Complex.I * (((blochIndex M i : ℝ) * kz0 * z : ℝ) : ℂ)) *
            ((L₀ *ᵥ fun b ↦ blochEnvelope M kz0 q z b) a +
              ∑ r ∈ Finset.Icc 1 Ns,
                ((Real.cos ((r : ℝ) * kz0 * z) : ℂ) *
                    (Kcos r *ᵥ fun b ↦ blochEnvelope M kz0 q z b) a +
                 (Real.sin ((r : ℝ) * kz0 * z) : ℂ) *
                    (Ksin r *ᵥ fun b ↦ blochEnvelope M kz0 q z b) a)) =
      (liftedSecStabOp M (fun _ ↦ L₀) (asymMultiHarmonicCoupling Kcos Ksin Ns) *ᵥ
        fun p ↦ q (blochIndex M p.1) p.2) (i, a) := by
  have hbloch_cont : ∀ b : α, Continuous fun z : ℝ ↦ blochEnvelope M kz0 q z b := fun b ↦ by
    simp only [blochEnvelope_apply, Fourier.floquetSynth_apply]
    fun_prop
  have hE_bloch_int : ∀ (A : Matrix α α ℂ) (a' : α), IntervalIntegrable
      (fun z ↦ Complex.exp (-Complex.I * (((blochIndex M i : ℝ) * kz0 * z : ℝ) : ℂ)) *
        (A *ᵥ fun b ↦ blochEnvelope M kz0 q z b) a')
      volume 0 (2 * Real.pi / kz0) := fun A a' ↦ by
    have hc : Continuous fun z : ℝ ↦
        Complex.exp (-Complex.I * (((blochIndex M i : ℝ) * kz0 * z : ℝ) : ℂ)) *
          ∑ b : α, A a' b * blochEnvelope M kz0 q z b :=
      (by fun_prop : Continuous _).mul (continuous_finsetSum (Finset.univ : Finset α) fun b _ ↦
        continuous_const.mul (hbloch_cont b))
    exact hc.intervalIntegrable _ _
  have htrig_int : ∀ (f : ℝ → ℂ) (A : Matrix α α ℂ) (a' : α), Continuous f →
      IntervalIntegrable
        (fun z ↦ Complex.exp (-Complex.I * (((blochIndex M i : ℝ) * kz0 * z : ℝ) : ℂ)) *
          (f z * (A *ᵥ fun b ↦ blochEnvelope M kz0 q z b) a'))
        volume 0 (2 * Real.pi / kz0) := fun f A a' hf ↦ by
    have hc : Continuous fun z : ℝ ↦
        Complex.exp (-Complex.I * (((blochIndex M i : ℝ) * kz0 * z : ℝ) : ℂ)) *
          (f z * ∑ b : α, A a' b * blochEnvelope M kz0 q z b) :=
      (by fun_prop : Continuous _).mul (hf.mul (continuous_finsetSum (Finset.univ : Finset α)
        fun b _ ↦ continuous_const.mul (hbloch_cont b)))
    exact hc.intervalIntegrable _ _
  have hmat_proj : ∀ (A : Matrix α α ℂ) (f : ℝ → ℂ),
      (fun z ↦ Complex.exp (-Complex.I * (((blochIndex M i : ℝ) * kz0 * z : ℝ) : ℂ)) *
        (f z * (A *ᵥ fun b ↦ blochEnvelope M kz0 q z b) a)) =
      fun z ↦ ∑ b : α, A a b *
        (Complex.exp (-Complex.I * (((blochIndex M i : ℝ) * kz0 * z : ℝ) : ℂ)) *
          f z * blochEnvelope M kz0 q z b) := fun A f ↦ by
    ext z; simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by ring
  have hL0_proj :
      ((kz0 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ z in (0 : ℝ)..(2 * Real.pi / kz0),
          Complex.exp (-Complex.I * (((blochIndex M i : ℝ) * kz0 * z : ℝ) : ℂ)) *
            (L₀ *ᵥ fun b ↦ blochEnvelope M kz0 q z b) a =
        (L₀ *ᵥ fun b ↦ q (blochIndex M i) b) a := by
    have hsum :
        (fun z ↦ Complex.exp (-Complex.I * (((blochIndex M i : ℝ) * kz0 * z : ℝ) : ℂ)) *
          (L₀ *ᵥ fun b ↦ blochEnvelope M kz0 q z b) a) =
        fun z ↦ ∑ b : α, L₀ a b *
          (Complex.exp (-Complex.I * (((blochIndex M i : ℝ) * kz0 * z : ℝ) : ℂ)) *
            blochEnvelope M kz0 q z b) := by
      ext z; simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hsum, intervalIntegral.integral_finsetSum, Finset.mul_sum]
    · simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [intervalIntegral.integral_const_mul,
        show ((kz0 / (2 * Real.pi) : ℝ) : ℂ) * (L₀ a b * _) =
          L₀ a b * (((kz0 / (2 * Real.pi) : ℝ) : ℂ) *
            ∫ z in (0 : ℝ)..(2 * Real.pi / kz0),
              Complex.exp (-Complex.I * (((blochIndex M i : ℝ) * kz0 * z : ℝ) : ℂ)) *
                blochEnvelope M kz0 q z b) by ring]
      have h1 : ∀ z, Complex.exp (-Complex.I * (((blochIndex M i : ℝ) * kz0 * z : ℝ) : ℂ)) *
          blochEnvelope M kz0 q z b =
          Complex.exp (-Complex.I * (((blochIndex M i : ℝ) * kz0 * z : ℝ) : ℂ)) *
            (Real.cos ((0 : ℤ) * kz0 * z) : ℂ) * blochEnvelope M kz0 q z b := fun z ↦ by simp
      simp_rw [h1]
      rw [integral_cos_harmonic_mul_blochEnvelope M (0 : ℤ) hkz q b]
      simp only [sub_zero, add_zero, blochIndex_mem_Icc M i, ↓reduceIte]; ring
    · intro b _
      exact ((continuous_const.mul ((by fun_prop : Continuous _).mul
        (hbloch_cont b))).intervalIntegrable _ _)
  have hcos_proj : ∀ r : ℕ,
      ((kz0 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ z in (0 : ℝ)..(2 * Real.pi / kz0),
          Complex.exp (-Complex.I * (((blochIndex M i : ℝ) * kz0 * z : ℝ) : ℂ)) *
            ((Real.cos ((r : ℝ) * kz0 * z) : ℂ) *
              (Kcos r *ᵥ fun b ↦ blochEnvelope M kz0 q z b) a) =
        (if blochIndex M i - (r : ℤ) ∈ Finset.Icc (-(M : ℤ)) M then
          ((1 / 2 : ℂ) • Kcos r *ᵥ fun b ↦ q (blochIndex M i - (r : ℤ)) b) a else 0) +
        (if blochIndex M i + (r : ℤ) ∈ Finset.Icc (-(M : ℤ)) M then
          ((1 / 2 : ℂ) • Kcos r *ᵥ fun b ↦ q (blochIndex M i + (r : ℤ)) b) a else 0) := by
    intro r
    rw [hmat_proj (Kcos r) (fun z ↦ (Real.cos ((r : ℝ) * kz0 * z) : ℂ)),
      intervalIntegral.integral_finsetSum, Finset.mul_sum]
    · have hb : ∀ b : α,
          ((kz0 / (2 * Real.pi) : ℝ) : ℂ) *
            ∫ z in (0 : ℝ)..(2 * Real.pi / kz0),
              Kcos r a b *
                (Complex.exp (-Complex.I * (((blochIndex M i : ℝ) * kz0 * z : ℝ) : ℂ)) *
                  (Real.cos ((r : ℝ) * kz0 * z) : ℂ) * blochEnvelope M kz0 q z b) =
            (if blochIndex M i - (r : ℤ) ∈ Finset.Icc (-(M : ℤ)) M then
              ((1 / 2 : ℂ) * Kcos r a b) * q (blochIndex M i - (r : ℤ)) b else 0) +
            (if blochIndex M i + (r : ℤ) ∈ Finset.Icc (-(M : ℤ)) M then
              ((1 / 2 : ℂ) * Kcos r a b) * q (blochIndex M i + (r : ℤ)) b else 0) := fun b ↦ by
        rw [intervalIntegral.integral_const_mul,
          show ((kz0 / (2 * Real.pi) : ℝ) : ℂ) * (Kcos r a b * _) =
            Kcos r a b * (((kz0 / (2 * Real.pi) : ℝ) : ℂ) *
              ∫ z in (0 : ℝ)..(2 * Real.pi / kz0),
                Complex.exp (-Complex.I * (((blochIndex M i : ℝ) * kz0 * z : ℝ) : ℂ)) *
                  (Real.cos (((r : ℤ) : ℝ) * kz0 * z) : ℂ) * blochEnvelope M kz0 q z b) by
            push_cast; ring,
          integral_cos_harmonic_mul_blochEnvelope M (r : ℤ) hkz q b]
        split_ifs <;> ring
      simp_rw [hb, Finset.sum_add_distrib]
      congr 1 <;>
      · split_ifs
        · simp [Matrix.mulVec, dotProduct, smul_eq_mul, Finset.mul_sum, mul_assoc]
        · simp
    · intro b _
      exact ((continuous_const.mul (((by fun_prop : Continuous _).mul
        (Complex.continuous_ofReal.comp (by fun_prop))).mul
          (hbloch_cont b))).intervalIntegrable _ _)
  have hsin_proj : ∀ r : ℕ,
      ((kz0 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ z in (0 : ℝ)..(2 * Real.pi / kz0),
          Complex.exp (-Complex.I * (((blochIndex M i : ℝ) * kz0 * z : ℝ) : ℂ)) *
            ((Real.sin ((r : ℝ) * kz0 * z) : ℂ) *
              (Ksin r *ᵥ fun b ↦ blochEnvelope M kz0 q z b) a) =
        (if blochIndex M i - (r : ℤ) ∈ Finset.Icc (-(M : ℤ)) M then
          ((-Complex.I / 2 : ℂ) • Ksin r *ᵥ fun b ↦ q (blochIndex M i - (r : ℤ)) b) a else 0) +
        (if blochIndex M i + (r : ℤ) ∈ Finset.Icc (-(M : ℤ)) M then
          ((Complex.I / 2 : ℂ) • Ksin r *ᵥ fun b ↦ q (blochIndex M i + (r : ℤ)) b) a else 0) := by
    intro r
    rw [hmat_proj (Ksin r) (fun z ↦ (Real.sin ((r : ℝ) * kz0 * z) : ℂ)),
      intervalIntegral.integral_finsetSum, Finset.mul_sum]
    · have hb : ∀ b : α,
          ((kz0 / (2 * Real.pi) : ℝ) : ℂ) *
            ∫ z in (0 : ℝ)..(2 * Real.pi / kz0),
              Ksin r a b *
                (Complex.exp (-Complex.I * (((blochIndex M i : ℝ) * kz0 * z : ℝ) : ℂ)) *
                  (Real.sin ((r : ℝ) * kz0 * z) : ℂ) * blochEnvelope M kz0 q z b) =
            (if blochIndex M i - (r : ℤ) ∈ Finset.Icc (-(M : ℤ)) M then
              ((-Complex.I / 2 : ℂ) * Ksin r a b) * q (blochIndex M i - (r : ℤ)) b else 0) +
            (if blochIndex M i + (r : ℤ) ∈ Finset.Icc (-(M : ℤ)) M then
              ((Complex.I / 2 : ℂ) * Ksin r a b) * q (blochIndex M i + (r : ℤ)) b else 0) :=
        fun b ↦ by
        rw [intervalIntegral.integral_const_mul,
          show ((kz0 / (2 * Real.pi) : ℝ) : ℂ) * (Ksin r a b * _) =
            Ksin r a b * (((kz0 / (2 * Real.pi) : ℝ) : ℂ) *
              ∫ z in (0 : ℝ)..(2 * Real.pi / kz0),
                Complex.exp (-Complex.I * (((blochIndex M i : ℝ) * kz0 * z : ℝ) : ℂ)) *
                  (Real.sin (((r : ℤ) : ℝ) * kz0 * z) : ℂ) * blochEnvelope M kz0 q z b) by
            push_cast; ring,
          integral_sin_harmonic_mul_blochEnvelope M (r : ℤ) hkz q b]
        split_ifs <;> ring
      simp_rw [hb, Finset.sum_add_distrib]
      congr 1 <;>
      · split_ifs
        · simp [Matrix.mulVec, dotProduct, smul_eq_mul, Finset.mul_sum, mul_assoc]
        · simp
    · intro b _
      exact ((continuous_const.mul (((by fun_prop : Continuous _).mul
        (Complex.continuous_ofReal.comp (by fun_prop))).mul
          (hbloch_cont b))).intervalIntegrable _ _)
  let fc : ℕ → ℝ → ℂ := fun r z ↦
    Complex.exp (-Complex.I * (((blochIndex M i : ℝ) * kz0 * z : ℝ) : ℂ)) *
      ((Real.cos ((r : ℝ) * kz0 * z) : ℂ) * (Kcos r *ᵥ fun b ↦ blochEnvelope M kz0 q z b) a)
  let fs : ℕ → ℝ → ℂ := fun r z ↦
    Complex.exp (-Complex.I * (((blochIndex M i : ℝ) * kz0 * z : ℝ) : ℂ)) *
      ((Real.sin ((r : ℝ) * kz0 * z) : ℂ) * (Ksin r *ᵥ fun b ↦ blochEnvelope M kz0 q z b) a)
  have hfc_i : ∀ r : ℕ, IntervalIntegrable (fc r) volume 0 (2 * Real.pi / kz0) := fun r ↦
    htrig_int _ (Kcos r) a (Complex.continuous_ofReal.comp (by fun_prop))
  have hfs_i : ∀ r : ℕ, IntervalIntegrable (fs r) volume 0 (2 * Real.pi / kz0) := fun r ↦
    htrig_int _ (Ksin r) a (Complex.continuous_ofReal.comp (by fun_prop))
  have hsum_fn :
      (fun z ↦ Complex.exp (-Complex.I * (((blochIndex M i : ℝ) * kz0 * z : ℝ) : ℂ)) *
        ∑ r ∈ Finset.Icc 1 Ns,
          ((Real.cos ((r : ℝ) * kz0 * z) : ℂ) * (Kcos r *ᵥ fun b ↦ blochEnvelope M kz0 q z b) a +
           (Real.sin ((r : ℝ) * kz0 * z) : ℂ) *
              (Ksin r *ᵥ fun b ↦ blochEnvelope M kz0 q z b) a)) =
      fun z ↦ ∑ r ∈ Finset.Icc 1 Ns, (fc r z + fs r z) := by
    ext z; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by dsimp [fc, fs]; ring
  have hsum_int : IntervalIntegrable
      (fun z ↦ Complex.exp (-Complex.I * (((blochIndex M i : ℝ) * kz0 * z : ℝ) : ℂ)) *
        ∑ r ∈ Finset.Icc 1 Ns,
          ((Real.cos ((r : ℝ) * kz0 * z) : ℂ) * (Kcos r *ᵥ fun b ↦ blochEnvelope M kz0 q z b) a +
           (Real.sin ((r : ℝ) * kz0 * z) : ℂ) * (Ksin r *ᵥ fun b ↦ blochEnvelope M kz0 q z b) a))
      volume 0 (2 * Real.pi / kz0) := by
    rw [hsum_fn]
    exact ⟨integrable_finsetSum _ fun r _ ↦ ((hfc_i r).add (hfs_i r)).1,
      integrable_finsetSum _ fun r _ ↦ ((hfc_i r).add (hfs_i r)).2⟩
  have hsplit_main :
      (fun z ↦ Complex.exp (-Complex.I * (((blochIndex M i : ℝ) * kz0 * z : ℝ) : ℂ)) *
        ((L₀ *ᵥ fun b ↦ blochEnvelope M kz0 q z b) a +
          ∑ r ∈ Finset.Icc 1 Ns,
            ((Real.cos ((r : ℝ) * kz0 * z) : ℂ) *
                (Kcos r *ᵥ fun b ↦ blochEnvelope M kz0 q z b) a +
             (Real.sin ((r : ℝ) * kz0 * z) : ℂ) *
                (Ksin r *ᵥ fun b ↦ blochEnvelope M kz0 q z b) a))) =
      fun z ↦ Complex.exp (-Complex.I * (((blochIndex M i : ℝ) * kz0 * z : ℝ) : ℂ)) *
        (L₀ *ᵥ fun b ↦ blochEnvelope M kz0 q z b) a +
      Complex.exp (-Complex.I * (((blochIndex M i : ℝ) * kz0 * z : ℝ) : ℂ)) *
        ∑ r ∈ Finset.Icc 1 Ns,
          ((Real.cos ((r : ℝ) * kz0 * z) : ℂ) *
              (Kcos r *ᵥ fun b ↦ blochEnvelope M kz0 q z b) a +
           (Real.sin ((r : ℝ) * kz0 * z) : ℂ) *
              (Ksin r *ᵥ fun b ↦ blochEnvelope M kz0 q z b) a) := by
    ext z; ring
  rw [hsplit_main, intervalIntegral.integral_add (hE_bloch_int L₀ a) hsum_int, mul_add, hL0_proj,
    liftedSecStabOp_asymMultiHarmonic_mulVec]
  congr 1
  rw [hsum_fn, intervalIntegral.integral_finsetSum fun r _ ↦ (hfc_i r).add (hfs_i r),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [intervalIntegral.integral_add (hfc_i r) (hfs_i r), mul_add, hcos_proj r, hsin_proj r]
  have hadd1 : (((1 / 2 : ℂ) • Kcos r + (-Complex.I / 2 : ℂ) • Ksin r) *ᵥ
      fun b ↦ q (blochIndex M i - (r : ℤ)) b) a =
      (((1 / 2 : ℂ) • Kcos r) *ᵥ fun b ↦ q (blochIndex M i - (r : ℤ)) b) a +
      (((-Complex.I / 2 : ℂ) • Ksin r) *ᵥ fun b ↦ q (blochIndex M i - (r : ℤ)) b) a := by
    rw [Matrix.add_mulVec, Pi.add_apply]
  have hadd2 : (((1 / 2 : ℂ) • Kcos r + (Complex.I / 2 : ℂ) • Ksin r) *ᵥ
      fun b ↦ q (blochIndex M i + (r : ℤ)) b) a =
      (((1 / 2 : ℂ) • Kcos r) *ᵥ fun b ↦ q (blochIndex M i + (r : ℤ)) b) a +
      (((Complex.I / 2 : ℂ) • Ksin r) *ᵥ fun b ↦ q (blochIndex M i + (r : ℤ)) b) a := by
    rw [Matrix.add_mulVec, Pi.add_apply]
  rw [hadd1, hadd2]
  simp only [Matrix.smul_mulVec]
  split_ifs <;> ring

end LiftedOperator

end Papers.arxiv_2602_09137

end
