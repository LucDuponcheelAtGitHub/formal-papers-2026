module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juliane Rosemeier, Rupert Klein, "A
   WKB-related time-stepping scheme for differential equations describing oscillatory systems",
   arXiv:2606.13807, https://arxiv.org/abs/2606.13807. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_13807.WKBExtrapolation
public import Papers.arxiv_2606_13807.WKBVdpStepping
import Papers.arxiv_2606_13807.WKBZeroEigStepping
import Papers.arxiv_2606_13807.MollifierSmoothing
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Harmonic Oscillator Exactness, Numerical Error Metrics, and Cost Scaling

This module completes the formalization of the WKB-related multiscale time-stepping schemes and
numerical error analysis from Rosemeier and Klein (`arXiv:2606.13807`), under standard Lean
axioms:

1. **Harmonic oscillator exactness (Section 4.5, Section 5.2)**:
   `harmonicOscillatorAnsatz`, `isWeaklyNonlinearSol_harmonicOscillatorAnsatz`,
   `wkbPolarMacroStepHarmonic`, `wkbPolarMacroStepHarmonic_exact`, and
   `wkbNormalizedSmoothedVdp_exact_harmonic`: exact zero-error reproduction for arbitrary
   macro-steps `dT : ℝ` on the linear harmonic oscillator `harmonicOscillatorSystem`.
2. **Discrete mean $\ell_1$ error, coarse-step admissibility, and $\varepsilon$-independent cost
   (Section 5, `eqs. (34)–(35)`)**:
   `discreteMeanL1Error`, `IsAdmissibleCoarseGrid`, `wkbFineStepsPerWindow`, `wkbTotalFineSteps`,
   `rk4TotalFineSteps`, proof that `wkbTotalFineSteps` is independent of $\varepsilon$ under
   oscillation-resolved scaling while `rk4TotalFineSteps` diverges as
   $\mathcal{O}(\varepsilon^{-1})$ as $\varepsilon \to 0^+$, and verification of the benchmark
   parameter regimes.

## Main declarations

* `harmonicOscillatorAnsatz`, `isWeaklyNonlinearSol_harmonicOscillatorAnsatz`,
  `wkbPolarMacroStepHarmonic`, `wkbPolarMacroStepHarmonic_exact`,
  `wkbNormalizedSmoothedVdp_exact_harmonic`.
* `discreteMeanL1Error`, `discreteMeanL1Error_nonneg`, `discreteMeanL1Error_eq_zero_iff`,
  `discreteMeanL1Error_triangle`, `discreteMeanL1Error_le_sup`, `evalWindowGrid`,
  `evalWindowGrid_zero`, `evalWindowGrid_last`, `evalWindowGrid_mem_shortWindowIcc`,
  `IsAdmissibleCoarseGrid`, `coarseSteps_le_div_of_admissible`, `wkbFineStepsPerWindow`,
  `wkbTotalFineSteps`, `rk4TotalFineSteps`, `wkbTotalFineSteps_eq_const_of_scaled`,
  `rk4TotalFineSteps_tendsto_atTop`, `wkbCostRatio_tendsto_zero`,
  `zeroEigBenchmarkRegimes_admissible`, `vdpBenchmarkRegimes_admissible`.

## Source correspondence

* Section 4.5 (`Algorithm 2`): `harmonicOscillatorAnsatz`, `wkbPolarMacroStepHarmonic_exact`,
  `wkbNormalizedSmoothedVdp_exact_harmonic`.
* Section 5 (`Numerical experiments`, `eqs. (34)–(35)`): `discreteMeanL1Error`, `evalWindowGrid`,
  `IsAdmissibleCoarseGrid`, `wkbFineStepsPerWindow`, `wkbTotalFineSteps`, `rk4TotalFineSteps`,
  `zeroEigBenchmarkRegimes_admissible`, `vdpBenchmarkRegimes_admissible`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2606_13807

/-! ### 1. Exactness on the Linear Harmonic Oscillator -/

section HarmonicExactness

private lemma hasDerivAt_euclid2_iff
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {v : EuclideanSpace ℝ (Fin 2)} {t : ℝ} :
    HasDerivAt f v t ↔
      HasDerivAt (fun s ↦ f s 0) (v 0) t ∧ HasDerivAt (fun s ↦ f s 1) (v 1) t := by
  let e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] (Fin 2 → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)
  have he : HasDerivAt f v t ↔ HasDerivAt (fun s ↦ e (f s)) (e v) t :=
    ⟨fun h ↦ e.hasFDerivAt.comp_hasDerivAt t h, fun h ↦ by
      simpa [Function.comp_def] using e.symm.hasFDerivAt.comp_hasDerivAt t h⟩
  have hpi :
      (∀ i : Fin 2, HasFDerivAt (fun s ↦ e (f s) i)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i ∘L
          ContinuousLinearMap.toSpanSingleton ℝ (e v)) t) ↔
      (∀ i : Fin 2, HasDerivAt (fun s ↦ f s i) (v i) t) := by
    refine forall_congr' fun i ↦ ?_
    have hproj : ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i ∘L
        ContinuousLinearMap.toSpanSingleton ℝ (e v) =
        ContinuousLinearMap.toSpanSingleton ℝ (v i) :=
      ContinuousLinearMap.ext fun _ ↦ by simp [e]
    rw [hproj, ← hasDerivAt_iff_hasFDerivAt]
    rfl
  rw [he, hasDerivAt_iff_hasFDerivAt, hasFDerivAt_pi', hpi, Fin.forall_fin_two]

/-- Exact harmonic oscillator ansatz
`t ↦ (√2 a₀ cos(t / eps + psi₀), -√2 a₀ sin(t / eps + psi₀))`. -/
@[expose]
def harmonicOscillatorAnsatz (eps a₀ psi₀ t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  vdpAnsatz eps (fun _ ↦ a₀) (fun s ↦ s + eps * psi₀) t

/-- Definitional equation for `harmonicOscillatorAnsatz`. -/
theorem harmonicOscillatorAnsatz_def (eps a₀ psi₀ t : ℝ) :
    harmonicOscillatorAnsatz eps a₀ psi₀ t =
      vdpAnsatz eps (fun _ ↦ a₀) (fun s ↦ s + eps * psi₀) t := rfl

/-- Exact solution verification: `harmonicOscillatorAnsatz eps a₀ psi₀` solves
`IsWeaklyNonlinearSol harmonicOscillatorSystem eps` for all `eps ≠ 0`. -/
theorem isWeaklyNonlinearSol_harmonicOscillatorAnsatz (a₀ psi₀ eps : ℝ) (_heps : eps ≠ 0) :
    IsWeaklyNonlinearSol harmonicOscillatorSystem eps (harmonicOscillatorAnsatz eps a₀ psi₀) := by
  rw [isWeaklyNonlinearSol_iff]
  intro t
  have hdiv : HasDerivAt (fun s : ℝ ↦ (s + eps * psi₀) / eps) (1 / eps) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ s + eps * psi₀) 1 t := (hasDerivAt_id t).add_const _
    simpa using hlin.div_const eps
  have h0 : HasDerivAt (fun s ↦ harmonicOscillatorAnsatz eps a₀ psi₀ s 0)
      (-Real.sqrt 2 * a₀ * Real.sin ((t + eps * psi₀) / eps) * (1 / eps)) t := by
    have hfn : (fun s ↦ harmonicOscillatorAnsatz eps a₀ psi₀ s 0) =
        fun s ↦ (Real.sqrt 2 * a₀) * Real.cos ((s + eps * psi₀) / eps) := by
      ext s
      rw [harmonicOscillatorAnsatz_def, vdpAnsatz_zero]
    rw [hfn]
    exact (((Real.hasDerivAt_cos _).comp t hdiv).const_mul (Real.sqrt 2 * a₀)).congr_deriv (by ring)
  have h1 : HasDerivAt (fun s ↦ harmonicOscillatorAnsatz eps a₀ psi₀ s 1)
      (-Real.sqrt 2 * a₀ * Real.cos ((t + eps * psi₀) / eps) * (1 / eps)) t := by
    have hfn : (fun s ↦ harmonicOscillatorAnsatz eps a₀ psi₀ s 1) =
        fun s ↦ (-Real.sqrt 2 * a₀) * Real.sin ((s + eps * psi₀) / eps) := by
      ext s
      rw [harmonicOscillatorAnsatz_def, vdpAnsatz_one]
    rw [hfn]
    exact (((Real.hasDerivAt_sin _).comp t hdiv).const_mul (-Real.sqrt 2 * a₀)).congr_deriv
      (by ring)
  rw [hasDerivAt_euclid2_iff]
  refine ⟨?_, ?_⟩
  · have hc0 : weaklyNonlinearField harmonicOscillatorSystem eps
        (harmonicOscillatorAnsatz eps a₀ psi₀ t) 0 =
        -Real.sqrt 2 * a₀ * Real.sin ((t + eps * psi₀) / eps) * (1 / eps) := by
      simp [weaklyNonlinearField_apply, Matrix.mulVec, dotProduct,
        harmonicOscillatorAnsatz_def, vdpAnsatz_one]
      ring
    rw [hc0]
    exact h0
  · have hc1 : weaklyNonlinearField harmonicOscillatorSystem eps
        (harmonicOscillatorAnsatz eps a₀ psi₀ t) 1 =
        -Real.sqrt 2 * a₀ * Real.cos ((t + eps * psi₀) / eps) * (1 / eps) := by
      simp [weaklyNonlinearField_apply, Matrix.mulVec, dotProduct,
        harmonicOscillatorAnsatz_def, vdpAnsatz_zero]
      ring
    rw [hc1]
    exact h1

private lemma two_pi_pos_vdp : (0 : ℝ) < 2 * Real.pi := by positivity

private lemma findWrappedAngle_polar_mod_vdp {r θ : ℝ} (hr : 0 < r) :
    ∃ m : ℤ, findWrappedAngle (r * Real.cos θ) (r * Real.sin θ) =
      θ + (m : ℝ) * (2 * Real.pi) := by
  let θw : ℝ := toIocMod two_pi_pos_vdp (-Real.pi) θ
  let q : ℤ := toIocDiv two_pi_pos_vdp (-Real.pi) θ
  have hmem : θw ∈ Set.Ioc (-Real.pi) Real.pi := by
    simpa [θw, show -Real.pi + 2 * Real.pi = Real.pi by ring] using
      toIocMod_mem_Ioc two_pi_pos_vdp (-Real.pi) θ
  have hdecomp : θ = θw + (q : ℝ) * (2 * Real.pi) := by
    have h := (toIocMod_add_toIocDiv_zsmul two_pi_pos_vdp (-Real.pi) θ).symm
    rwa [zsmul_eq_mul] at h
  refine ⟨-q, ?_⟩
  rw [findWrappedAngle_apply,
    show Real.cos θ = Real.cos θw by rw [hdecomp, Real.cos_add_int_mul_two_pi],
    show Real.sin θ = Real.sin θw by rw [hdecomp, Real.sin_add_int_mul_two_pi],
    Real.arctan2_mul_sin_cos hr hmem]
  push_cast
  linarith

/-- Unsmoothed polar extraction + linear least-squares fit + extrapolation step for 2D systems. -/
@[expose]
def wkbPolarMacroStepHarmonic (traj : ℕ → EuclideanSpace ℝ (Fin 2)) (stepIdx : ℕ)
    (phiPrev t₀ dt : ℝ) (K : ℕ) (eps dT : ℝ) : EuclideanSpace ℝ (Fin 2) × ℝ :=
  let tGrid : Fin (K + 1) → ℝ := fun j ↦ shortTimeGrid t₀ dt j
  let aShort : Fin (K + 1) → ℝ := fun j ↦ findAmplitude (traj j 0) (traj j 1)
  let phiRaw : ℕ → ℝ := findPhi (fun j ↦ traj j 0) (fun j ↦ -(traj j 1)) eps
  let phiShort : Fin (K + 1) → ℝ :=
    fun j ↦ if stepIdx = 0 then phiRaw j else phiRaw j - phiRaw 0 + phiPrev
  let aSlope := linearFitSlope tGrid aShort
  let aIntercept := linearFitIntercept tGrid aShort
  let phiSlope := linearFitSlope tGrid phiShort
  let phiIntercept := linearFitIntercept tGrid phiShort
  (extrapolateVdp aIntercept aSlope phiIntercept phiSlope eps (t₀ + dT),
    phiIntercept + phiSlope * (t₀ + dT))

/-- Definitional equation for `wkbPolarMacroStepHarmonic`. -/
theorem wkbPolarMacroStepHarmonic_def (traj : ℕ → EuclideanSpace ℝ (Fin 2)) (stepIdx : ℕ)
    (phiPrev t₀ dt : ℝ) (K : ℕ) (eps dT : ℝ) :
    wkbPolarMacroStepHarmonic traj stepIdx phiPrev t₀ dt K eps dT =
      (let tGrid : Fin (K + 1) → ℝ := fun j ↦ shortTimeGrid t₀ dt j
       let aShort : Fin (K + 1) → ℝ := fun j ↦ findAmplitude (traj j 0) (traj j 1)
       let phiRaw : ℕ → ℝ := findPhi (fun j ↦ traj j 0) (fun j ↦ -(traj j 1)) eps
       let phiShort : Fin (K + 1) → ℝ :=
         fun j ↦ if stepIdx = 0 then phiRaw j else phiRaw j - phiRaw 0 + phiPrev
       let aSlope := linearFitSlope tGrid aShort
       let aIntercept := linearFitIntercept tGrid aShort
       let phiSlope := linearFitSlope tGrid phiShort
       let phiIntercept := linearFitIntercept tGrid phiShort
       (extrapolateVdp aIntercept aSlope phiIntercept phiSlope eps (t₀ + dT),
         phiIntercept + phiSlope * (t₀ + dT))) := rfl

/-- Exactness on `harmonicOscillatorSystem` for arbitrary macro-step `dT : ℝ`: on any solution
`harmonicOscillatorAnsatz eps a₀ psi₀`, the polar WKB fit and extrapolation macro-step reproduces
the exact state at `t₀ + dT` with zero error. -/
theorem wkbPolarMacroStepHarmonic_exact (psi₀ t₀ dT : ℝ) {a₀ eps dt : ℝ} {K stepIdx : ℕ}
    (ha₀ : 0 < a₀) (heps : 0 < eps) (hdt : 0 < dt) (hdt_pi : dt < eps * Real.pi) (hK : 0 < K)
    (phiPrev : ℝ)
    (hprev : stepIdx = 0 ∨ ∃ m : ℤ, phiPrev = t₀ + eps * psi₀ + (m : ℝ) * (2 * Real.pi * eps)) :
    let y := harmonicOscillatorAnsatz eps a₀ psi₀
    let res := wkbPolarMacroStepHarmonic (fun j ↦ y (shortTimeGrid t₀ dt j))
      stepIdx phiPrev t₀ dt K eps dT
    IsWeaklyNonlinearSol harmonicOscillatorSystem eps y ∧
      res.1 = y (t₀ + dT) ∧
      ∃ m : ℤ, res.2 = (t₀ + dT) + eps * psi₀ + (m : ℝ) * (2 * Real.pi * eps) := by
  intro y res
  have hsol := isWeaklyNonlinearSol_harmonicOscillatorAnsatz a₀ psi₀ eps heps.ne'
  let tGrid : Fin (K + 1) → ℝ := fun j ↦ shortTimeGrid t₀ dt j
  have hvar : 0 < linearFitVariance tGrid := linearFitVariance_shortTimeGrid_pos hK hdt.ne'
  have ha_eq : (fun j : Fin (K + 1) ↦ findAmplitude (y (tGrid j) 0) (y (tGrid j) 1)) =
      fun j : Fin (K + 1) ↦ a₀ + 0 * tGrid j := by
    ext j
    dsimp only [y]
    rw [harmonicOscillatorAnsatz_def, vdpAnsatz_zero, vdpAnsatz_one]
    have hamp := findAmplitude_polar_neg a₀ ((tGrid j + eps * psi₀) / eps) ha₀.le
    have hneg : -Real.sqrt 2 * a₀ * Real.sin ((tGrid j + eps * psi₀) / eps) =
        -(Real.sqrt 2 * a₀ * Real.sin ((tGrid j + eps * psi₀) / eps)) := by ring
    rw [hneg, hamp]
    ring
  let phiTrue : ℕ → ℝ := fun j ↦ t₀ + (j : ℝ) * dt + eps * psi₀
  have hphi_step : ∀ j : ℕ, |phiTrue (j + 1) - phiTrue j| < eps * Real.pi := fun j ↦ by
    rw [show phiTrue (j + 1) - phiTrue j = dt by dsimp only [phiTrue]; push_cast; ring,
      abs_of_pos hdt]
    exact hdt_pi
  have hphi_sub : ∀ j : ℕ,
      findPhi (fun k ↦ y (shortTimeGrid t₀ dt k) 0) (fun k ↦ -(y (shortTimeGrid t₀ dt k) 1)) eps j -
        findPhi (fun k ↦ y (shortTimeGrid t₀ dt k) 0)
          (fun k ↦ -(y (shortTimeGrid t₀ dt k) 1)) eps 0 =
      phiTrue j - phiTrue 0 := fun j ↦ by
    have hy0 : (fun k ↦ y (shortTimeGrid t₀ dt k) 0) =
        fun k ↦ Real.sqrt 2 * a₀ * Real.cos (phiTrue k / eps) := funext fun k ↦ by
      dsimp only [y]
      rw [harmonicOscillatorAnsatz_def, vdpAnsatz_zero, shortTimeGrid_apply]
    have hy1 : (fun k ↦ -(y (shortTimeGrid t₀ dt k) 1)) =
        fun k ↦ Real.sqrt 2 * a₀ * Real.sin (phiTrue k / eps) := funext fun k ↦ by
      dsimp only [y]
      rw [harmonicOscillatorAnsatz_def, vdpAnsatz_one, shortTimeGrid_apply]
      dsimp only [phiTrue]
      ring
    rw [hy0, hy1]
    exact findPhi_polar_recover_sub heps (fun _ ↦ ha₀) hphi_step j
  have hphi_branch : ∃ m : ℤ,
      ∀ j : Fin (K + 1),
        (if stepIdx = 0 then
            findPhi (fun k ↦ y (shortTimeGrid t₀ dt k) 0)
              (fun k ↦ -(y (shortTimeGrid t₀ dt k) 1)) eps j.1
          else
            findPhi (fun k ↦ y (shortTimeGrid t₀ dt k) 0)
              (fun k ↦ -(y (shortTimeGrid t₀ dt k) 1)) eps j.1 -
            findPhi (fun k ↦ y (shortTimeGrid t₀ dt k) 0)
              (fun k ↦ -(y (shortTimeGrid t₀ dt k) 1)) eps 0 + phiPrev) =
          (eps * psi₀ + (m : ℝ) * (2 * Real.pi * eps)) + 1 * tGrid j := by
    by_cases hstep0 : stepIdx = 0
    · obtain ⟨m₀, hm₀⟩ := findWrappedAngle_polar_mod_vdp
        (r := Real.sqrt 2 * a₀) (θ := (t₀ + eps * psi₀) / eps) (by positivity)
      refine ⟨m₀, fun j ↦ ?_⟩
      simp only [hstep0, ↓reduceIte]
      have h0 : findPhi (fun k ↦ y (shortTimeGrid t₀ dt k) 0)
          (fun k ↦ -(y (shortTimeGrid t₀ dt k) 1)) eps 0 =
          t₀ + eps * psi₀ + (m₀ : ℝ) * (2 * Real.pi * eps) := by
        rw [findPhi_apply, unwrapAngles_zero]
        have hwrap : findWrappedAngle (y (shortTimeGrid t₀ dt 0) 0)
            (-(y (shortTimeGrid t₀ dt 0) 1)) =
            (t₀ + eps * psi₀) / eps + (m₀ : ℝ) * (2 * Real.pi) := by
          rw [shortTimeGrid_zero]
          dsimp only [y]
          rw [harmonicOscillatorAnsatz_def, vdpAnsatz_zero, vdpAnsatz_one]
          have hneg : -(-Real.sqrt 2 * a₀ * Real.sin ((t₀ + eps * psi₀) / eps)) =
              Real.sqrt 2 * a₀ * Real.sin ((t₀ + eps * psi₀) / eps) := by ring
          rw [hneg]
          exact hm₀
        rw [hwrap]
        field_simp [heps.ne']
      have hj := hphi_sub j.1
      dsimp only [phiTrue, tGrid] at hj ⊢
      rw [Nat.cast_zero, zero_mul, add_zero] at hj
      rw [shortTimeGrid_apply]
      linarith
    · obtain ⟨m₀, hm₀⟩ := hprev.resolve_left hstep0
      refine ⟨m₀, fun j ↦ ?_⟩
      simp only [hstep0, ↓reduceIte]
      have hj := hphi_sub j.1
      dsimp only [phiTrue, tGrid] at hj ⊢
      rw [Nat.cast_zero, zero_mul, add_zero] at hj
      rw [shortTimeGrid_apply]
      linarith
  obtain ⟨m, hm_phi⟩ := hphi_branch
  have hphi_fun :
      (fun j : Fin (K + 1) ↦
        if stepIdx = 0 then
          findPhi (fun k ↦ y (shortTimeGrid t₀ dt k) 0)
            (fun k ↦ -(y (shortTimeGrid t₀ dt k) 1)) eps j.1
        else
          findPhi (fun k ↦ y (shortTimeGrid t₀ dt k) 0)
            (fun k ↦ -(y (shortTimeGrid t₀ dt k) 1)) eps j.1 -
          findPhi (fun k ↦ y (shortTimeGrid t₀ dt k) 0)
            (fun k ↦ -(y (shortTimeGrid t₀ dt k) 1)) eps 0 + phiPrev) =
      fun j : Fin (K + 1) ↦ (eps * psi₀ + (m : ℝ) * (2 * Real.pi * eps)) + 1 * tGrid j :=
    funext hm_phi
  have hfit_a := linearFit_affine_exact hvar a₀ 0
  have hfit_phi := linearFit_affine_exact hvar (eps * psi₀ + (m : ℝ) * (2 * Real.pi * eps)) 1
  refine ⟨hsol, ?_, ⟨m, ?_⟩⟩
  · have hres1 : res.1 = extrapolateVdp a₀ 0 (eps * psi₀ + (m : ℝ) * (2 * Real.pi * eps)) 1
        eps (t₀ + dT) := by
      dsimp only [res]
      rw [wkbPolarMacroStepHarmonic_def]
      dsimp only
      change extrapolateVdp
        (linearFitIntercept tGrid
          (fun j : Fin (K + 1) ↦ findAmplitude (y (tGrid j) 0) (y (tGrid j) 1)))
        (linearFitSlope tGrid
          (fun j : Fin (K + 1) ↦ findAmplitude (y (tGrid j) 0) (y (tGrid j) 1)))
        (linearFitIntercept tGrid _) (linearFitSlope tGrid _) eps (t₀ + dT) = _
      rw [ha_eq, hphi_fun, hfit_a.1, hfit_a.2, hfit_phi.1, hfit_phi.2]
    rw [hres1, extrapolateVdp_phase_add_two_pi_mul, extrapolateVdp_eq_vdpAnsatz]
    congr 1 <;> · ext s; ring
  · dsimp only [res]
    rw [wkbPolarMacroStepHarmonic_def]
    dsimp only
    change linearFitIntercept tGrid _ + linearFitSlope tGrid _ * (t₀ + dT) = _
    rw [hphi_fun, hfit_phi.1, hfit_phi.2]
    ring

/-- Exactness of kernel-mass-normalized smoothed WKB extrapolation on `harmonicOscillatorSystem`
for arbitrary macro-step `dT : ℝ`. -/
theorem wkbNormalizedSmoothedVdp_exact_harmonic (psi₀ t₀ dT : ℝ) {a₀ eps dt eta : ℝ}
    {K_smooth idx0 K_av stepIdx : ℕ}
    (ha₀ : 0 < a₀) (heps : 0 < eps) (hdt : 0 < dt) (hdt_pi : dt < eps * Real.pi)
    (hidx : 0 < idx0) (hK_av : 0 < K_av)
    (hK_smooth : K_smooth = 2 * idx0) (heta : eta = (K_smooth : ℝ) * dt)
    (phiPrev : ℝ)
    (hprev : stepIdx = 0 ∨ ∃ m : ℤ, phiPrev = t₀ + eps * psi₀ + (m : ℝ) * (2 * Real.pi * eps)) :
    let y := harmonicOscillatorAnsatz eps a₀ psi₀
    let W := discreteKernelMass eta dt K_smooth
    let raw := wkbPolarMacroStepVdp (fun j ↦ y (shortTimeGrid t₀ dt j))
      stepIdx phiPrev t₀ dt eta K_smooth idx0 (K_av + 1) eps dT
    let avGrid : Fin (K_av + 1) → ℝ := fun m ↦ shortTimeGrid t₀ dt (idx0 + m)
    let aShort : ℕ → ℝ := fun j ↦ findAmplitude (y (shortTimeGrid t₀ dt j) 0)
      (y (shortTimeGrid t₀ dt j) 1)
    let phiRaw : ℕ → ℝ := findPhi (fun j ↦ y (shortTimeGrid t₀ dt j) 0)
      (fun j ↦ -(y (shortTimeGrid t₀ dt j) 1)) eps
    let phiAdj : ℕ → ℝ := fun j ↦ if stepIdx = 0 then phiRaw j else phiRaw j - phiRaw 0 + phiPrev
    let aNorm : Fin (K_av + 1) → ℝ := fun m ↦ vdpSmoothArray eta dt K_smooth aShort m.1 / W
    let phiNorm : Fin (K_av + 1) → ℝ := fun m ↦ vdpSmoothArray eta dt K_smooth phiAdj m.1 / W
    0 < W ∧
      extrapolateVdp (linearFitIntercept avGrid aNorm) (linearFitSlope avGrid aNorm)
        (linearFitIntercept avGrid phiNorm) (linearFitSlope avGrid phiNorm) eps (t₀ + dT) =
        y (t₀ + dT) ∧
      ∃ m : ℤ, raw.2 / W = (t₀ + dT) + eps * psi₀ + (m : ℝ) * (2 * Real.pi * eps) := by
  intro y W raw avGrid aShort phiRaw phiAdj aNorm phiNorm
  have heta_pos : 0 < eta := by
    rw [heta, hK_smooth]
    positivity
  have hW_pos : 0 < W := discreteKernelMass_pos heta_pos hdt hK_smooth heta
  have havGrid_eq : avGrid = fun m : Fin (K_av + 1) ↦
      shortTimeGrid (t₀ + (idx0 : ℝ) * dt) dt m := by
    ext m
    dsimp only [avGrid]
    rw [shortTimeGrid_apply, shortTimeGrid_apply]
    push_cast
    ring
  have hvar : 0 < linearFitVariance avGrid := by
    rw [havGrid_eq]
    exact linearFitVariance_shortTimeGrid_pos hK_av hdt.ne'
  have haShort_eq : aShort = fun j ↦ a₀ + 0 * shortTimeGrid t₀ dt j := by
    ext j
    dsimp only [aShort, y]
    rw [harmonicOscillatorAnsatz_def, vdpAnsatz_zero, vdpAnsatz_one]
    have hamp := findAmplitude_polar_neg a₀ ((shortTimeGrid t₀ dt j + eps * psi₀) / eps) ha₀.le
    have hneg : -Real.sqrt 2 * a₀ * Real.sin ((shortTimeGrid t₀ dt j + eps * psi₀) / eps) =
        -(Real.sqrt 2 * a₀ * Real.sin ((shortTimeGrid t₀ dt j + eps * psi₀) / eps)) := by ring
    rw [hneg, hamp]
    ring
  let phiTrue : ℕ → ℝ := fun j ↦ t₀ + (j : ℝ) * dt + eps * psi₀
  have hphi_step : ∀ j : ℕ, |phiTrue (j + 1) - phiTrue j| < eps * Real.pi := fun j ↦ by
    rw [show phiTrue (j + 1) - phiTrue j = dt by dsimp only [phiTrue]; push_cast; ring,
      abs_of_pos hdt]
    exact hdt_pi
  have hphi_sub : ∀ j : ℕ, phiRaw j - phiRaw 0 = phiTrue j - phiTrue 0 := fun j ↦ by
    dsimp only [phiRaw]
    have hy0 : (fun k ↦ y (shortTimeGrid t₀ dt k) 0) =
        fun k ↦ Real.sqrt 2 * a₀ * Real.cos (phiTrue k / eps) := funext fun k ↦ by
      dsimp only [y]
      rw [harmonicOscillatorAnsatz_def, vdpAnsatz_zero, shortTimeGrid_apply]
    have hy1 : (fun k ↦ -(y (shortTimeGrid t₀ dt k) 1)) =
        fun k ↦ Real.sqrt 2 * a₀ * Real.sin (phiTrue k / eps) := funext fun k ↦ by
      dsimp only [y]
      rw [harmonicOscillatorAnsatz_def, vdpAnsatz_one, shortTimeGrid_apply]
      dsimp only [phiTrue]
      ring
    rw [hy0, hy1]
    exact findPhi_polar_recover_sub heps (fun _ ↦ ha₀) hphi_step j
  have hphi_branch : ∃ m : ℤ,
      phiAdj = fun j ↦
        (eps * psi₀ + (m : ℝ) * (2 * Real.pi * eps)) + 1 * shortTimeGrid t₀ dt j := by
    by_cases hstep0 : stepIdx = 0
    · obtain ⟨m₀, hm₀⟩ := findWrappedAngle_polar_mod_vdp
        (r := Real.sqrt 2 * a₀) (θ := (t₀ + eps * psi₀) / eps) (by positivity)
      refine ⟨m₀, funext fun j ↦ ?_⟩
      dsimp only [phiAdj]
      simp only [hstep0, ↓reduceIte]
      have h0 : phiRaw 0 = t₀ + eps * psi₀ + (m₀ : ℝ) * (2 * Real.pi * eps) := by
        dsimp only [phiRaw]
        rw [findPhi_apply, unwrapAngles_zero]
        have hwrap : findWrappedAngle (y (shortTimeGrid t₀ dt 0) 0)
            (-(y (shortTimeGrid t₀ dt 0) 1)) =
            (t₀ + eps * psi₀) / eps + (m₀ : ℝ) * (2 * Real.pi) := by
          rw [shortTimeGrid_zero]
          dsimp only [y]
          rw [harmonicOscillatorAnsatz_def, vdpAnsatz_zero, vdpAnsatz_one]
          have hneg : -(-Real.sqrt 2 * a₀ * Real.sin ((t₀ + eps * psi₀) / eps)) =
              Real.sqrt 2 * a₀ * Real.sin ((t₀ + eps * psi₀) / eps) := by ring
          rw [hneg]
          exact hm₀
        rw [hwrap]
        field_simp [heps.ne']
      have hj := hphi_sub j
      dsimp only [phiTrue] at hj
      rw [Nat.cast_zero, zero_mul, add_zero] at hj
      rw [shortTimeGrid_apply]
      linarith
    · obtain ⟨m₀, hm₀⟩ := hprev.resolve_left hstep0
      refine ⟨m₀, funext fun j ↦ ?_⟩
      dsimp only [phiAdj]
      simp only [hstep0, ↓reduceIte]
      have hj := hphi_sub j
      dsimp only [phiTrue] at hj
      rw [Nat.cast_zero, zero_mul, add_zero] at hj
      rw [shortTimeGrid_apply]
      linarith
  obtain ⟨m, hm_phi⟩ := hphi_branch
  have haNorm_eq : aNorm = fun m_idx : Fin (K_av + 1) ↦ a₀ + 0 * avGrid m_idx := by
    ext m_idx
    dsimp only [aNorm, avGrid]
    rw [haShort_eq, vdpSmoothArray_affine heta_pos.ne' hK_smooth heta a₀ 0 m_idx.1]
    change W * (a₀ + 0 * shortTimeGrid t₀ dt (idx0 + m_idx.1)) / W = _
    rw [mul_div_cancel_left₀ _ hW_pos.ne']
  have hphiNorm_eq : phiNorm =
      fun m_idx : Fin (K_av + 1) ↦
        (eps * psi₀ + (m : ℝ) * (2 * Real.pi * eps)) + 1 * avGrid m_idx := by
    ext m_idx
    dsimp only [phiNorm, avGrid]
    rw [hm_phi, vdpSmoothArray_affine heta_pos.ne' hK_smooth heta
      (eps * psi₀ + (m : ℝ) * (2 * Real.pi * eps)) 1 m_idx.1]
    change W * ((eps * psi₀ + (m : ℝ) * (2 * Real.pi * eps)) +
      1 * shortTimeGrid t₀ dt (idx0 + m_idx.1)) / W = _
    rw [mul_div_cancel_left₀ _ hW_pos.ne']
  have hfit_a := linearFit_affine_exact hvar a₀ 0
  have hfit_phi := linearFit_affine_exact hvar (eps * psi₀ + (m : ℝ) * (2 * Real.pi * eps)) 1
  refine ⟨hW_pos, ?_, ⟨m, ?_⟩⟩
  · rw [haNorm_eq, hphiNorm_eq, hfit_a.1, hfit_a.2, hfit_phi.1, hfit_phi.2,
      extrapolateVdp_phase_add_two_pi_mul, extrapolateVdp_eq_vdpAnsatz]
    congr 1 <;> · ext s; ring
  · have hraw_phi : (fun m_idx : Fin (K_av + 1) ↦ vdpSmoothArray eta dt K_smooth phiAdj m_idx.1) =
        fun m_idx : Fin (K_av + 1) ↦
          W * (eps * psi₀ + (m : ℝ) * (2 * Real.pi * eps)) + W * avGrid m_idx := by
      ext m_idx
      rw [hm_phi, vdpSmoothArray_affine heta_pos.ne' hK_smooth heta
        (eps * psi₀ + (m : ℝ) * (2 * Real.pi * eps)) 1 m_idx.1]
      dsimp only [W, avGrid]
      ring
    have hfit_raw := linearFit_affine_exact hvar
      (W * (eps * psi₀ + (m : ℝ) * (2 * Real.pi * eps))) W
    have hraw2_eq : raw.2 = W * ((t₀ + dT) + eps * psi₀ + (m : ℝ) * (2 * Real.pi * eps)) := by
      dsimp only [raw]
      rw [wkbPolarMacroStepVdp_def]
      dsimp only
      change linearFitIntercept avGrid
          (fun m_idx : Fin (K_av + 1) ↦ vdpSmoothArray eta dt K_smooth phiAdj m_idx.1) +
        linearFitSlope avGrid
          (fun m_idx : Fin (K_av + 1) ↦ vdpSmoothArray eta dt K_smooth phiAdj m_idx.1) *
          (t₀ + dT) = _
      rw [hraw_phi, hfit_raw.1, hfit_raw.2]
      ring
    rw [hraw2_eq, mul_div_cancel_left₀ _ hW_pos.ne']

end HarmonicExactness

/-! ### 2. Discrete Mean $\ell_1$ Error, Admissibility, and $\varepsilon$-Independent Cost -/

section NumericalExperiments

/-- Discrete mean $\ell_1$ trajectory error
`error_l1 = (1 / (M + 1)) * ∑ n, |x n - xref n|` (`eqs. (34)–(35)` of `arXiv:2606.13807`). -/
@[expose]
def discreteMeanL1Error {M : ℕ} (x xref : Fin (M + 1) → ℝ) : ℝ :=
  (∑ n : Fin (M + 1), |x n - xref n|) / ((M + 1 : ℕ) : ℝ)

/-- Definitional equation for `discreteMeanL1Error`. -/
theorem discreteMeanL1Error_def {M : ℕ} (x xref : Fin (M + 1) → ℝ) :
    discreteMeanL1Error x xref =
      (∑ n : Fin (M + 1), |x n - xref n|) / ((M + 1 : ℕ) : ℝ) := rfl

/-- Evaluation of `discreteMeanL1Error`. -/
@[simp, grind =]
theorem discreteMeanL1Error_apply {M : ℕ} (x xref : Fin (M + 1) → ℝ) :
    discreteMeanL1Error x xref =
      (∑ n : Fin (M + 1), |x n - xref n|) / ((M + 1 : ℕ) : ℝ) := rfl

/-- Nonnegativity of `discreteMeanL1Error`. -/
theorem discreteMeanL1Error_nonneg {M : ℕ} (x xref : Fin (M + 1) → ℝ) :
    0 ≤ discreteMeanL1Error x xref := by
  rw [discreteMeanL1Error_apply]
  exact div_nonneg (Finset.sum_nonneg fun n _ ↦ abs_nonneg _) (Nat.cast_nonneg _)

/-- Symmetry `discreteMeanL1Error x xref = discreteMeanL1Error xref x`. -/
theorem discreteMeanL1Error_symm {M : ℕ} (x xref : Fin (M + 1) → ℝ) :
    discreteMeanL1Error x xref = discreteMeanL1Error xref x := by
  rw [discreteMeanL1Error_apply, discreteMeanL1Error_apply]
  congr 1
  exact Finset.sum_congr rfl fun n _ ↦ abs_sub_comm (x n) (xref n)

/-- Reflexivity `discreteMeanL1Error x x = 0`. -/
theorem discreteMeanL1Error_self {M : ℕ} (x : Fin (M + 1) → ℝ) :
    discreteMeanL1Error x x = 0 := by
  simp [discreteMeanL1Error_apply]

/-- Definiteness: `discreteMeanL1Error x xref = 0 ↔ x = xref`. -/
theorem discreteMeanL1Error_eq_zero_iff {M : ℕ} (x xref : Fin (M + 1) → ℝ) :
    discreteMeanL1Error x xref = 0 ↔ x = xref := by
  have hM1 : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos M)
  rw [discreteMeanL1Error_apply, div_eq_zero_iff, or_iff_left hM1.ne',
    Finset.sum_eq_zero_iff_of_nonneg fun n _ ↦ abs_nonneg (x n - xref n)]
  simp only [Finset.mem_univ, forall_true_left, abs_eq_zero, sub_eq_zero, funext_iff]

/-- Triangle inequality for `discreteMeanL1Error`. -/
theorem discreteMeanL1Error_triangle {M : ℕ} (x y z : Fin (M + 1) → ℝ) :
    discreteMeanL1Error x z ≤ discreteMeanL1Error x y + discreteMeanL1Error y z := by
  have hM1 : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos M)
  rw [discreteMeanL1Error_apply, discreteMeanL1Error_apply, discreteMeanL1Error_apply,
    ← add_div]
  refine div_le_div_of_nonneg_right ?_ hM1.le
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun n _ ↦ abs_sub_le (x n) (y n) (z n)

/-- Uniform pointwise bound: if `|x n - xref n| ≤ C` for all `n`, then
`discreteMeanL1Error x xref ≤ C`. -/
theorem discreteMeanL1Error_le_sup {M : ℕ} {x xref : Fin (M + 1) → ℝ} {C : ℝ}
    (hC : ∀ n : Fin (M + 1), |x n - xref n| ≤ C) :
    discreteMeanL1Error x xref ≤ C := by
  have hM1 : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos M)
  rw [discreteMeanL1Error_apply, div_le_iff₀ hM1]
  calc
    ∑ n : Fin (M + 1), |x n - xref n| ≤ ∑ _n : Fin (M + 1), C :=
      Finset.sum_le_sum fun n _ ↦ hC n
    _ = C * ((M + 1 : ℕ) : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

/-- Uniform evaluation window grid node `r_n = Tmax + n * (L / N)` on `[Tmax, Tmax + L]`
(Section 5.1, `main.tex` lines 818–825 of `arXiv:2606.13807`). -/
@[expose]
def evalWindowGrid (Tmax L : ℝ) (N : ℕ) (n : ℕ) : ℝ :=
  Tmax + (n : ℝ) * (L / (N : ℝ))

/-- Definitional equation for `evalWindowGrid`. -/
theorem evalWindowGrid_def (Tmax L : ℝ) (N n : ℕ) :
    evalWindowGrid Tmax L N n = Tmax + (n : ℝ) * (L / (N : ℝ)) := rfl

/-- Evaluation of `evalWindowGrid`. -/
@[simp, grind =]
theorem evalWindowGrid_apply (Tmax L : ℝ) (N n : ℕ) :
    evalWindowGrid Tmax L N n = Tmax + (n : ℝ) * (L / (N : ℝ)) := rfl

/-- Left endpoint `r_0 = Tmax` of `evalWindowGrid`. -/
theorem evalWindowGrid_zero (Tmax L : ℝ) (N : ℕ) :
    evalWindowGrid Tmax L N 0 = Tmax := by
  simp [evalWindowGrid_apply]

/-- Right endpoint `r_N = Tmax + L` of `evalWindowGrid` for `0 < N`. -/
theorem evalWindowGrid_last (Tmax L : ℝ) {N : ℕ} (hN : 0 < N) :
    evalWindowGrid Tmax L N N = Tmax + L := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [evalWindowGrid_apply, mul_div_cancel₀ _ hN_ne]

/-- Membership of `evalWindowGrid Tmax L N n` in the evaluation window `[Tmax, Tmax + L]`
(`shortWindowIcc Tmax L`) for `0 ≤ L`, `0 < N`, and `n ≤ N`. -/
theorem evalWindowGrid_mem_shortWindowIcc {Tmax L : ℝ} {N n : ℕ}
    (hL : 0 ≤ L) (hN : 0 < N) (hn : n ≤ N) :
    evalWindowGrid Tmax L N n ∈ shortWindowIcc Tmax L := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [shortWindowIcc_iff, evalWindowGrid_apply]
  refine ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) (div_nonneg hL hN_pos.le)), ?_⟩
  have hn_le : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hn
  have hmul : (n : ℝ) * (L / (N : ℝ)) ≤ L := by
    rw [mul_div_assoc', div_le_iff₀ hN_pos, mul_comm L (N : ℝ)]
    exact mul_le_mul_of_nonneg_right hn_le hL
  linarith

/-- Admissibility predicate for a coarse WKB time-stepping configuration `(Tmax, L, dT, N)` on
`[0, Tmax]` (Section 5, `main.tex` lines 812, 832–845): `0 < L`, `L ≤ dT` (`ΔT ≥ L`), `0 < N`,
and `(N : ℝ) * dT = Tmax` (`ΔT = Tmax / N`). -/
@[expose]
def IsAdmissibleCoarseGrid (Tmax L dT : ℝ) (N : ℕ) : Prop :=
  0 < L ∧ L ≤ dT ∧ 0 < N ∧ (N : ℝ) * dT = Tmax

/-- Definitional equation for `IsAdmissibleCoarseGrid`. -/
theorem isAdmissibleCoarseGrid_def (Tmax L dT : ℝ) (N : ℕ) :
    IsAdmissibleCoarseGrid Tmax L dT N ↔
      0 < L ∧ L ≤ dT ∧ 0 < N ∧ (N : ℝ) * dT = Tmax := Iff.rfl

/-- Characterization of `IsAdmissibleCoarseGrid`. -/
@[simp, grind =]
theorem isAdmissibleCoarseGrid_iff (Tmax L dT : ℝ) (N : ℕ) :
    IsAdmissibleCoarseGrid Tmax L dT N ↔
      0 < L ∧ L ≤ dT ∧ 0 < N ∧ (N : ℝ) * dT = Tmax := Iff.rfl

/-- Sharp maximum coarse-step bound `(N : ℝ) ≤ Tmax / L` implied by `ΔT = Tmax / N ≥ L` for any
admissible coarse grid (`main.tex` lines 834, 838, 842). -/
theorem coarseSteps_le_div_of_admissible {Tmax L dT : ℝ} {N : ℕ}
    (h : IsAdmissibleCoarseGrid Tmax L dT N) :
    (N : ℝ) ≤ Tmax / L := by
  rcases h with ⟨hL, hLdT, _, hT⟩
  rw [le_div_iff₀ hL, ← hT]
  exact mul_le_mul_of_nonneg_left hLdT (Nat.cast_nonneg N)

/-- Fine micro-steps `L / dt` per WKB short window. -/
@[expose]
def wkbFineStepsPerWindow (L dt : ℝ) : ℝ :=
  L / dt

/-- Definitional equation for `wkbFineStepsPerWindow`. -/
theorem wkbFineStepsPerWindow_def (L dt : ℝ) :
    wkbFineStepsPerWindow L dt = L / dt := rfl

/-- Evaluation of `wkbFineStepsPerWindow`. -/
@[simp, grind =]
theorem wkbFineStepsPerWindow_apply (L dt : ℝ) :
    wkbFineStepsPerWindow L dt = L / dt := rfl

/-- Total fine micro-steps `N * (L / dt)` across `N` WKB macro-steps. -/
@[expose]
def wkbTotalFineSteps (N : ℕ) (L dt : ℝ) : ℝ :=
  (N : ℝ) * (L / dt)

/-- Definitional equation for `wkbTotalFineSteps`. -/
theorem wkbTotalFineSteps_def (N : ℕ) (L dt : ℝ) :
    wkbTotalFineSteps N L dt = (N : ℝ) * (L / dt) := rfl

/-- Evaluation of `wkbTotalFineSteps`. -/
@[simp, grind =]
theorem wkbTotalFineSteps_apply (N : ℕ) (L dt : ℝ) :
    wkbTotalFineSteps N L dt = (N : ℝ) * (L / dt) := rfl

/-- Standard fine-grid RK4 step count `Tmax / dt` across `[0, Tmax]`. -/
@[expose]
def rk4TotalFineSteps (Tmax dt : ℝ) : ℝ :=
  Tmax / dt

/-- Definitional equation for `rk4TotalFineSteps`. -/
theorem rk4TotalFineSteps_def (Tmax dt : ℝ) :
    rk4TotalFineSteps Tmax dt = Tmax / dt := rfl

/-- Evaluation of `rk4TotalFineSteps`. -/
@[simp, grind =]
theorem rk4TotalFineSteps_apply (Tmax dt : ℝ) :
    rk4TotalFineSteps Tmax dt = Tmax / dt := rfl

/-- Under oscillation-resolved scaling `L = m_osc * (2 * pi * eps)` and
`dt = (2 * pi * eps) / m_pts`, the number of fine steps per WKB short window equals the
$\varepsilon$-independent constant `m_osc * m_pts`. -/
theorem wkbFineStepsPerWindow_eq_const_of_scaled {eps : ℝ} (heps : 0 < eps)
    (m_osc : ℕ) {m_pts : ℕ} (hm_pts : 0 < m_pts) :
    wkbFineStepsPerWindow ((m_osc : ℝ) * (2 * Real.pi * eps))
      ((2 * Real.pi * eps) / (m_pts : ℝ)) = ((m_osc * m_pts : ℕ) : ℝ) := by
  have hm_ne : (m_pts : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pts.ne'
  have h2pieps : 2 * Real.pi * eps ≠ 0 := by positivity
  rw [wkbFineStepsPerWindow_apply]
  push_cast
  field_simp [hm_ne, h2pieps]

/-- Under oscillation-resolved scaling `L = m_osc * (2 * pi * eps)` and
`dt = (2 * pi * eps) / m_pts`, the total fine step count
`wkbTotalFineSteps N L dt = N * m_osc * m_pts` is completely independent of `eps`. -/
theorem wkbTotalFineSteps_eq_const_of_scaled {eps : ℝ} (heps : 0 < eps)
    (N m_osc : ℕ) {m_pts : ℕ} (hm_pts : 0 < m_pts) :
    wkbTotalFineSteps N ((m_osc : ℝ) * (2 * Real.pi * eps))
      ((2 * Real.pi * eps) / (m_pts : ℝ)) = ((N * m_osc * m_pts : ℕ) : ℝ) := by
  rw [wkbTotalFineSteps_apply, ← wkbFineStepsPerWindow_apply,
    wkbFineStepsPerWindow_eq_const_of_scaled heps m_osc hm_pts]
  push_cast
  ring

/-- Standard fine-grid RK4 step count `rk4TotalFineSteps Tmax ((2 * pi * eps) / m_pts)` diverges to
`+∞` as `O(eps⁻¹)` when `eps → 0⁺`. -/
theorem rk4TotalFineSteps_tendsto_atTop {Tmax : ℝ} (hT : 0 < Tmax)
    {m_pts : ℕ} (hm_pts : 0 < m_pts) :
    Filter.Tendsto
      (fun eps : ℝ ↦ rk4TotalFineSteps Tmax ((2 * Real.pi * eps) / (m_pts : ℝ)))
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  have hrew : (fun eps : ℝ ↦ rk4TotalFineSteps Tmax ((2 * Real.pi * eps) / (m_pts : ℝ))) =
      fun eps : ℝ ↦ (Tmax * (m_pts : ℝ) / (2 * Real.pi)) * eps⁻¹ := by
    ext eps
    rw [rk4TotalFineSteps_apply, div_div_eq_mul_div]
    ring
  rw [hrew]
  exact tendsto_inv_nhdsGT_zero.const_mul_atTop (by positivity)

/-- Ratio of WKB total fine steps to standard RK4 total fine steps vanishes linearly as
`eps → 0⁺`. -/
theorem wkbCostRatio_tendsto_zero {Tmax : ℝ} (hT : 0 < Tmax) (N m_osc : ℕ)
    {m_pts : ℕ} (hm_pts : 0 < m_pts) :
    Filter.Tendsto
      (fun eps : ℝ ↦
        wkbTotalFineSteps N ((m_osc : ℝ) * (2 * Real.pi * eps))
            ((2 * Real.pi * eps) / (m_pts : ℝ)) /
          rk4TotalFineSteps Tmax ((2 * Real.pi * eps) / (m_pts : ℝ)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hev : (fun eps : ℝ ↦
      wkbTotalFineSteps N ((m_osc : ℝ) * (2 * Real.pi * eps))
          ((2 * Real.pi * eps) / (m_pts : ℝ)) /
        rk4TotalFineSteps Tmax ((2 * Real.pi * eps) / (m_pts : ℝ))) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      fun eps : ℝ ↦ (((N * m_osc : ℕ) : ℝ) * (2 * Real.pi) / Tmax) * eps := by
    filter_upwards [self_mem_nhdsWithin] with eps heps
    rw [wkbTotalFineSteps_eq_const_of_scaled heps N m_osc hm_pts, rk4TotalFineSteps_apply]
    have hm_ne : (m_pts : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pts.ne'
    push_cast
    field_simp [hm_ne, hT.ne']
  refine Filter.Tendsto.congr' hev.symm ?_
  have hid : Filter.Tendsto (fun eps : ℝ ↦ eps) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  simpa using hid.const_mul (((N * m_osc : ℕ) : ℝ) * (2 * Real.pi) / Tmax)

/-- Compiled Section 5.1 (`main.tex` lines 811–849) unsmoothed WKB benchmark regimes for the
zero-eigenvalue system on `[0, 5]` (`Tmax = 5`): across the coarse
(`eps ∈ {1.0e-2, 1.1e-2} / (2π)`, `L = 0.1`, `dt = 1e-5`, `Nmax = 50`), intermediate
(`eps ∈ {1.0e-3, 1.1e-3} / (2π)`, `L = 0.01`, `dt = 1e-6`, `Nmax = 500`), and fine
(`eps ∈ {1.0e-4, 1.1e-4} / (2π)`, `L = 0.001`, `dt = 1e-7`, `Nmax = 5000`) regimes, every regime
satisfies `0 < eps`, `0 < dt < eps * π` (unwrapping step condition), constant `10,000` fine steps
per short window, and `IsAdmissibleCoarseGrid 5 L (5 / N) N ↔ N ≤ Nmax` for all `1 ≤ N`. -/
theorem zeroEigBenchmarkRegimes_admissible :
    ∀ reg ∈ ({((1.0e-2 : ℝ) / (2 * Real.pi), (0.1 : ℝ), (1.0e-5 : ℝ), (50 : ℕ)),
              ((1.1e-2 : ℝ) / (2 * Real.pi), (0.1 : ℝ), (1.0e-5 : ℝ), (50 : ℕ)),
              ((1.0e-3 : ℝ) / (2 * Real.pi), (0.01 : ℝ), (1.0e-6 : ℝ), (500 : ℕ)),
              ((1.1e-3 : ℝ) / (2 * Real.pi), (0.01 : ℝ), (1.0e-6 : ℝ), (500 : ℕ)),
              ((1.0e-4 : ℝ) / (2 * Real.pi), (0.001 : ℝ), (1.0e-7 : ℝ), (5000 : ℕ)),
              ((1.1e-4 : ℝ) / (2 * Real.pi), (0.001 : ℝ), (1.0e-7 : ℝ), (5000 : ℕ))} :
              Set (ℝ × ℝ × ℝ × ℕ)),
      let eps := reg.1
      let L := reg.2.1
      let dt := reg.2.2.1
      let Nmax := reg.2.2.2
      0 < eps ∧ 0 < dt ∧ dt < eps * Real.pi ∧ wkbFineStepsPerWindow L dt = 10000 ∧
        (∀ N : ℕ, 1 ≤ N →
          (IsAdmissibleCoarseGrid 5 L (5 / (N : ℝ)) N ↔ N ≤ Nmax)) := by
  intro reg hreg
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have h2pi_ne : 2 * Real.pi ≠ 0 := by positivity
  have helper : ∀ (c L dt : ℝ) (Nmax : ℕ),
      0 < c → 0 < L → 0 < dt → dt < c / 2 → L / dt = 10000 → (Nmax : ℝ) * L = 5 →
      0 < c / (2 * Real.pi) ∧ 0 < dt ∧ dt < (c / (2 * Real.pi)) * Real.pi ∧
        wkbFineStepsPerWindow L dt = 10000 ∧
        (∀ N : ℕ, 1 ≤ N → (IsAdmissibleCoarseGrid 5 L (5 / (N : ℝ)) N ↔ N ≤ Nmax)) := by
    intro c L dt Nmax hc hL hdt hdtc hwin hNL
    refine ⟨div_pos hc (by positivity), hdt, ?_, ?_, fun N hN1 ↦ ?_⟩
    · have hsimp : (c / (2 * Real.pi)) * Real.pi = c / 2 := by field_simp [hpi_pos.ne']
      rwa [hsimp]
    · rw [wkbFineStepsPerWindow_apply, hwin]
    · have hN_pos : 0 < N := hN1
      have hN_cast : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
      rw [isAdmissibleCoarseGrid_iff]
      constructor
      · rintro ⟨_, hLdT, _, _⟩
        have hmul : (N : ℝ) * L ≤ (Nmax : ℝ) * L := by
          rw [hNL, mul_comm (N : ℝ) L]
          exact (le_div_iff₀ hN_cast).mp hLdT
        exact_mod_cast le_of_mul_le_mul_right hmul hL
      · intro hNle
        refine ⟨hL, ?_, hN_pos, mul_div_cancel₀ 5 hN_cast.ne'⟩
        rw [le_div_iff₀ hN_cast, mul_comm L (N : ℝ), ← hNL]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hNle) hL.le
  rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact helper _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)

/-- Compiled Section 5.2 (`main.tex` lines 943–964) kernel-smoothed WKB benchmark regimes for the
van der Pol oscillator on `[0, 5]` (`Tmax = 5`): across the large
(`eps ∈ {4.5e-2, 5.0e-2, 5.2e-2} / (2π)`, `L = 0.2`, `eta = 0.1`, `dt = 1e-5`, `Nmax = 25`),
medium (`eps ∈ {4.5e-3, 5.0e-3, 5.2e-3} / (2π)`, `L = 0.02`, `eta = 0.01`, `dt = 1e-6`,
`Nmax = 250`), and small (`eps ∈ {4.5e-4, 5.0e-4, 5.2e-4} / (2π)`, `L = 0.002`, `eta = 0.001`,
`dt = 1e-7`, `Nmax = 2500`) regimes, every regime satisfies `0 < eps`, `0 < dt < eps * π`,
`eta = 10000 * dt` with positive discrete kernel mass `0 < discreteKernelMass eta dt 10000`,
constant `20,000` fine steps per short window, and `IsAdmissibleCoarseGrid 5 L (5 / N) N ↔ N ≤ Nmax`
for all `1 ≤ N`. -/
theorem vdpBenchmarkRegimes_admissible :
    ∀ reg ∈
      ({((4.5e-2 : ℝ) / (2 * Real.pi), (0.2 : ℝ), (0.1 : ℝ), (1.0e-5 : ℝ), (25 : ℕ)),
        ((5.0e-2 : ℝ) / (2 * Real.pi), (0.2 : ℝ), (0.1 : ℝ), (1.0e-5 : ℝ), (25 : ℕ)),
        ((5.2e-2 : ℝ) / (2 * Real.pi), (0.2 : ℝ), (0.1 : ℝ), (1.0e-5 : ℝ), (25 : ℕ)),
        ((4.5e-3 : ℝ) / (2 * Real.pi), (0.02 : ℝ), (0.01 : ℝ), (1.0e-6 : ℝ), (250 : ℕ)),
        ((5.0e-3 : ℝ) / (2 * Real.pi), (0.02 : ℝ), (0.01 : ℝ), (1.0e-6 : ℝ), (250 : ℕ)),
        ((5.2e-3 : ℝ) / (2 * Real.pi), (0.02 : ℝ), (0.01 : ℝ), (1.0e-6 : ℝ), (250 : ℕ)),
        ((4.5e-4 : ℝ) / (2 * Real.pi), (0.002 : ℝ), (0.001 : ℝ), (1.0e-7 : ℝ), (2500 : ℕ)),
        ((5.0e-4 : ℝ) / (2 * Real.pi), (0.002 : ℝ), (0.001 : ℝ), (1.0e-7 : ℝ), (2500 : ℕ)),
        ((5.2e-4 : ℝ) / (2 * Real.pi), (0.002 : ℝ), (0.001 : ℝ), (1.0e-7 : ℝ), (2500 : ℕ))} :
        Set (ℝ × ℝ × ℝ × ℝ × ℕ)),
      let eps := reg.1
      let L := reg.2.1
      let eta := reg.2.2.1
      let dt := reg.2.2.2.1
      let Nmax := reg.2.2.2.2
      0 < eps ∧ 0 < dt ∧ dt < eps * Real.pi ∧ eta = ((10000 : ℕ) : ℝ) * dt ∧
        0 < discreteKernelMass eta dt 10000 ∧ wkbFineStepsPerWindow L dt = 20000 ∧
        (∀ N : ℕ, 1 ≤ N →
          (IsAdmissibleCoarseGrid 5 L (5 / (N : ℝ)) N ↔ N ≤ Nmax)) := by
  intro reg hreg
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have helper : ∀ (c L eta dt : ℝ) (Nmax : ℕ),
      0 < c → 0 < L → 0 < eta → 0 < dt → dt < c / 2 →
      eta = ((10000 : ℕ) : ℝ) * dt → L / dt = 20000 → (Nmax : ℝ) * L = 5 →
      0 < c / (2 * Real.pi) ∧ 0 < dt ∧ dt < (c / (2 * Real.pi)) * Real.pi ∧
        eta = ((10000 : ℕ) : ℝ) * dt ∧ 0 < discreteKernelMass eta dt 10000 ∧
        wkbFineStepsPerWindow L dt = 20000 ∧
        (∀ N : ℕ, 1 ≤ N → (IsAdmissibleCoarseGrid 5 L (5 / (N : ℝ)) N ↔ N ≤ Nmax)) := by
    intro c L eta dt Nmax hc hL heta hdt hdtc heta_eq hwin hNL
    refine ⟨div_pos hc (by positivity), hdt, ?_, heta_eq,
      discreteKernelMass_pos (idx0 := 5000) heta hdt rfl heta_eq, ?_, fun N hN1 ↦ ?_⟩
    · have hsimp : (c / (2 * Real.pi)) * Real.pi = c / 2 := by field_simp [hpi_pos.ne']
      rwa [hsimp]
    · rw [wkbFineStepsPerWindow_apply, hwin]
    · have hN_pos : 0 < N := hN1
      have hN_cast : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
      rw [isAdmissibleCoarseGrid_iff]
      constructor
      · rintro ⟨_, hLdT, _, _⟩
        have hmul : (N : ℝ) * L ≤ (Nmax : ℝ) * L := by
          rw [hNL, mul_comm (N : ℝ) L]
          exact (le_div_iff₀ hN_cast).mp hLdT
        exact_mod_cast le_of_mul_le_mul_right hmul hL
      · intro hNle
        refine ⟨hL, ?_, hN_pos, mul_div_cancel₀ 5 hN_cast.ne'⟩
        rw [le_div_iff₀ hN_cast, mul_comm L (N : ℝ), ← hNL]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hNle) hL.le
  rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact helper _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end NumericalExperiments

attribute [nolint defsWithUnderscore]
  IsAdmissibleCoarseGrid discreteMeanL1Error evalWindowGrid harmonicOscillatorAnsatz
  rk4TotalFineSteps wkbFineStepsPerWindow wkbPolarMacroStepHarmonic wkbTotalFineSteps

end Papers.arxiv_2606_13807
