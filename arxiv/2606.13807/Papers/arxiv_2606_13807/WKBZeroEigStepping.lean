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

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Algorithm 1: Polar WKB Time-Stepping for the Zero-Eigenvalue System

This module formalizes Algorithm 1 of Rosemeier and Klein (`arXiv:2606.13807`) for the
three-dimensional zero-eigenvalue weakly nonlinear oscillatory system, under standard Lean
axioms:

* `wkbPolarMacroStepZeroEig`, `wkbStepZeroEig`, `wkbIntegrateZeroEig`: unsmoothed polar
  extraction, $2\pi$-phase unwrapping and continuation alignment, linear least-squares regression
  over the short fine window `[t₀, t₀ + K dt]`, and polar WKB extrapolation to `t₀ + dT`.
* `wkbPolarMacroStepZeroEig_exact_linear`: exact zero-error reproduction on unperturbed
  (`lam = 0`) linear modal solutions for arbitrary macro-steps `dT : ℝ`.
* `wkbStepZeroEig_error_bound`: quantitative macro-step error decomposition into RK4
  micro-integration error, least-squares truncation error, and explicit Euler macro-step error
  under interval $C^2$ regularity on `[t₀, t₀ + max (K * dt) dT]`.
* `lipschitz_weaklyNonlinearField_zeroEigSystem`, `rk4Integrate_zeroEigSystem_error_le`:
  ball-restricted Lipschitz and discrete Gronwall short-window RK4 error estimates for `eps ≠ 0`.
* `wkbStepZeroEig_benchmark_nonvacuous`: intended-domain non-vacuity and macro-step error bound on
  the nonlinear (`lam = 1 > 0`) forward benchmark solution `zeroEigBenchmarkSol`.

## Source correspondence

* Section 4.5 (`Algorithm 1`): `wkbPolarMacroStepZeroEig`, `wkbStepZeroEig`,
  `wkbIntegrateZeroEig`.

## Formalization Notes

Two pseudocode discrepancies in `Algorithm 1` of `main.tex`
(`arXiv:2606.13807`) are corrected in `wkbPolarMacroStepZeroEig`:
1. In `Algorithm 1` (`main.tex` line 666), `FindPhi(y_1, y_2, eps)` is called without negating
   `y_2`, whereas `eq. (29)` (`tan(phi_i / eps) = -y_{2,i} / y_{1,i}`), `Algorithm 1` (`main.tex`
   line 688: `y_2 <- -sqrt(2) * a_1 * sin(phi_1 / eps)`), and `Algorithm 2` (`main.tex` line 719:
   `FindPhi((y_1, -y_2))`) all negate the second coordinate; `wkbPolarMacroStepZeroEig` passes
   `(traj j 0, -(traj j 1))` to `findPhi`.
2. In `Algorithm 1` (`main.tex` line 671), the phase adjustment assigns to `phi_short` while
   `main.tex` line 676 passes the unadjusted `phi_1_short` to `linear_fit`;
   `wkbPolarMacroStepZeroEig` fits the adjusted sequence `phiShort`.
-/

public section

noncomputable section

open Set
open scoped Topology

namespace Papers.arxiv_2606_13807

section ZeroEigTimeStepping

private lemma two_pi_pos_zeroEig : (0 : ℝ) < 2 * Real.pi := by positivity

private lemma findWrappedAngle_polar_mod_zeroEig {r θ : ℝ} (hr : 0 < r) :
    ∃ m : ℤ, findWrappedAngle (r * Real.cos θ) (r * Real.sin θ) =
      θ + (m : ℝ) * (2 * Real.pi) := by
  let θw : ℝ := toIocMod two_pi_pos_zeroEig (-Real.pi) θ
  let q : ℤ := toIocDiv two_pi_pos_zeroEig (-Real.pi) θ
  have hmem : θw ∈ Set.Ioc (-Real.pi) Real.pi := by
    simpa [θw, show -Real.pi + 2 * Real.pi = Real.pi by ring] using
      toIocMod_mem_Ioc two_pi_pos_zeroEig (-Real.pi) θ
  have hdecomp : θ = θw + (q : ℝ) * (2 * Real.pi) := by
    have h := (toIocMod_add_toIocDiv_zsmul two_pi_pos_zeroEig (-Real.pi) θ).symm
    rwa [zsmul_eq_mul] at h
  refine ⟨-q, ?_⟩
  rw [findWrappedAngle_apply,
    show Real.cos θ = Real.cos θw by rw [hdecomp, Real.cos_add_int_mul_two_pi],
    show Real.sin θ = Real.sin θw by rw [hdecomp, Real.sin_add_int_mul_two_pi],
    Real.arctan2_mul_sin_cos hr hmem]
  push_cast
  linarith

/-- One polar macro-step of `Algorithm 1` for the zero-eigenvalue system from a precomputed
short-time fine trajectory `traj : ℕ → EuclideanSpace ℝ (Fin 3)` on nodes
`shortTimeGrid t₀ dt j` (`j ≤ K`), returning `(y(t₀ + dT), phi_1(t₀ + dT))`. -/
@[expose]
def wkbPolarMacroStepZeroEig (traj : ℕ → EuclideanSpace ℝ (Fin 3)) (stepIdx : ℕ)
    (phiPrev t₀ dt : ℝ) (K : ℕ) (eps dT : ℝ) : EuclideanSpace ℝ (Fin 3) × ℝ :=
  let tGrid : Fin (K + 1) → ℝ := fun j ↦ shortTimeGrid t₀ dt j
  let a0Short : Fin (K + 1) → ℝ := fun j ↦ traj j 2
  let a1Short : Fin (K + 1) → ℝ := fun j ↦ findAmplitude (traj j 0) (traj j 1)
  let phiRaw : ℕ → ℝ := findPhi (fun j ↦ traj j 0) (fun j ↦ -(traj j 1)) eps
  let phiShort : Fin (K + 1) → ℝ :=
    fun j ↦ if stepIdx = 0 then phiRaw j else phiRaw j - phiRaw 0 + phiPrev
  let a0Slope := linearFitSlope tGrid a0Short
  let a0Intercept := linearFitIntercept tGrid a0Short
  let a1Slope := linearFitSlope tGrid a1Short
  let a1Intercept := linearFitIntercept tGrid a1Short
  let phiSlope := linearFitSlope tGrid phiShort
  let phiIntercept := linearFitIntercept tGrid phiShort
  (extrapolateZeroEig a0Intercept a0Slope a1Intercept a1Slope phiIntercept phiSlope eps (t₀ + dT),
    phiIntercept + phiSlope * (t₀ + dT))

/-- Definitional equation for `wkbPolarMacroStepZeroEig`. -/
theorem wkbPolarMacroStepZeroEig_def (traj : ℕ → EuclideanSpace ℝ (Fin 3)) (stepIdx : ℕ)
    (phiPrev t₀ dt : ℝ) (K : ℕ) (eps dT : ℝ) :
    wkbPolarMacroStepZeroEig traj stepIdx phiPrev t₀ dt K eps dT =
      (let tGrid : Fin (K + 1) → ℝ := fun j ↦ shortTimeGrid t₀ dt j
       let a0Short : Fin (K + 1) → ℝ := fun j ↦ traj j 2
       let a1Short : Fin (K + 1) → ℝ := fun j ↦ findAmplitude (traj j 0) (traj j 1)
       let phiRaw : ℕ → ℝ := findPhi (fun j ↦ traj j 0) (fun j ↦ -(traj j 1)) eps
       let phiShort : Fin (K + 1) → ℝ :=
         fun j ↦ if stepIdx = 0 then phiRaw j else phiRaw j - phiRaw 0 + phiPrev
       let a0Slope := linearFitSlope tGrid a0Short
       let a0Intercept := linearFitIntercept tGrid a0Short
       let a1Slope := linearFitSlope tGrid a1Short
       let a1Intercept := linearFitIntercept tGrid a1Short
       let phiSlope := linearFitSlope tGrid phiShort
       let phiIntercept := linearFitIntercept tGrid phiShort
       (extrapolateZeroEig a0Intercept a0Slope a1Intercept a1Slope
         phiIntercept phiSlope eps (t₀ + dT),
         phiIntercept + phiSlope * (t₀ + dT))) := rfl

/-- Full single WKB macro-step of `Algorithm 1` for `zeroEigSystem lam`: runs `K` steps of
classical RK4 with step `dt` from `(x₀, t₀)` and applies `wkbPolarMacroStepZeroEig`. -/
@[expose]
def wkbStepZeroEig (lam eps dt dT : ℝ) (K stepIdx : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin 3)) (phiPrev t₀ : ℝ) : EuclideanSpace ℝ (Fin 3) × ℝ :=
  let traj := rk4Integrate (weaklyNonlinearField (zeroEigSystem lam) eps) x₀ dt
  wkbPolarMacroStepZeroEig traj stepIdx phiPrev t₀ dt K eps dT

/-- Definitional equation for `wkbStepZeroEig`. -/
theorem wkbStepZeroEig_def (lam eps dt dT : ℝ) (K stepIdx : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin 3)) (phiPrev t₀ : ℝ) :
    wkbStepZeroEig lam eps dt dT K stepIdx x₀ phiPrev t₀ =
      wkbPolarMacroStepZeroEig
        (rk4Integrate (weaklyNonlinearField (zeroEigSystem lam) eps) x₀ dt)
        stepIdx phiPrev t₀ dt K eps dT := rfl

/-- Evaluation of `wkbStepZeroEig`. -/
@[simp, grind =]
theorem wkbStepZeroEig_apply (lam eps dt dT : ℝ) (K stepIdx : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin 3)) (phiPrev t₀ : ℝ) :
    wkbStepZeroEig lam eps dt dT K stepIdx x₀ phiPrev t₀ =
      wkbPolarMacroStepZeroEig
        (rk4Integrate (weaklyNonlinearField (zeroEigSystem lam) eps) x₀ dt)
        stepIdx phiPrev t₀ dt K eps dT := rfl

/-- Iterated `N`-step WKB time-stepping loop of `Algorithm 1` starting from `(x₀, Tmin)`. -/
@[expose]
def wkbIntegrateZeroEig (lam eps dt dT Tmin : ℝ) (K : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin 3)) : ℕ → EuclideanSpace ℝ (Fin 3) × ℝ
  | 0 => (x₀, 0)
  | n + 1 =>
      let prev := wkbIntegrateZeroEig lam eps dt dT Tmin K x₀ n
      wkbStepZeroEig lam eps dt dT K n prev.1 prev.2 (Tmin + (n : ℝ) * dT)

/-- Base value of `wkbIntegrateZeroEig`. -/
@[simp, grind =]
theorem wkbIntegrateZeroEig_zero (lam eps dt dT Tmin : ℝ) (K : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin 3)) :
    wkbIntegrateZeroEig lam eps dt dT Tmin K x₀ 0 = (x₀, 0) := rfl

/-- Recursive step of `wkbIntegrateZeroEig`. -/
@[simp, grind =]
theorem wkbIntegrateZeroEig_succ (lam eps dt dT Tmin : ℝ) (K : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin 3)) (n : ℕ) :
    wkbIntegrateZeroEig lam eps dt dT Tmin K x₀ (n + 1) =
      let prev := wkbIntegrateZeroEig lam eps dt dT Tmin K x₀ n
      wkbStepZeroEig lam eps dt dT K n prev.1 prev.2 (Tmin + (n : ℝ) * dT) := rfl

private lemma weaklyNonlinearField_zeroEigSystem_coords (lam eps : ℝ)
    (y : EuclideanSpace ℝ (Fin 3)) :
    weaklyNonlinearField (zeroEigSystem lam) eps y 0 =
      (1 / eps) * y 1 - lam * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) * y 0 ∧
    weaklyNonlinearField (zeroEigSystem lam) eps y 1 =
      -(1 / eps) * y 0 - lam * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) * y 1 ∧
    weaklyNonlinearField (zeroEigSystem lam) eps y 2 =
      -lam * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) * y 2 := by
  simp only [weaklyNonlinearField_apply, zeroEigSystem_L, zeroEigSystem_N,
    zeroEigNonlinearField_apply, Matrix.mulVec, dotProduct, zeroEigLinearMatrix_def,
    Fin.sum_univ_three]
  refine ⟨by simp; ring, by simp; ring, by simp⟩

/-- Exactness on unperturbed (`lam = 0`) linear modal solutions for arbitrary macro-step
`dT : ℝ`: on any solution `y(t) = zeroEigAnsatz eps (fun _ ↦ a₀) (fun _ ↦ a₁) (fun _ ↦ psi₀)`
with `0 < a₁`, `0 < eps`, `0 < dt < eps * π`, and `0 < K`, `wkbPolarMacroStepZeroEig` reproduces
`y(t₀ + dT)` identically. -/
theorem wkbPolarMacroStepZeroEig_exact_linear (a₀ psi₀ t₀ dT : ℝ) {a₁ eps dt : ℝ} {K stepIdx : ℕ}
    (ha₁ : 0 < a₁) (heps : 0 < eps) (hdt : 0 < dt) (hdt_pi : dt < eps * Real.pi) (hK : 0 < K)
    (phiPrev : ℝ)
    (hprev : stepIdx = 0 ∨ ∃ m : ℤ, phiPrev = t₀ + eps * psi₀ + (m : ℝ) * (2 * Real.pi * eps)) :
    let y := zeroEigAnsatz eps (fun _ ↦ a₀) (fun _ ↦ a₁) (fun _ ↦ psi₀)
    let res := wkbPolarMacroStepZeroEig (fun j ↦ y (shortTimeGrid t₀ dt j))
      stepIdx phiPrev t₀ dt K eps dT
    IsWeaklyNonlinearSol (zeroEigSystem 0) eps y ∧
      res.1 = y (t₀ + dT) ∧
      ∃ m : ℤ, res.2 = (t₀ + dT) + eps * psi₀ + (m : ℝ) * (2 * Real.pi * eps) := by
  intro y res
  have hsol : IsWeaklyNonlinearSol (zeroEigSystem 0) eps y := by
    rw [isWeaklyNonlinearSol_iff]
    intro t
    have hdiv : HasDerivAt (fun s : ℝ ↦ s / eps + psi₀) (1 / eps) t := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id t).mul_const eps⁻¹).add_const psi₀
    have hd0 : HasDerivAt (fun s ↦ y s 0)
        (-Real.sqrt 2 * a₁ * Real.sin (t / eps + psi₀) * (1 / eps)) t := by
      have hfn : (fun s ↦ y s 0) = fun s ↦ (Real.sqrt 2 * a₁) * Real.cos (s / eps + psi₀) := by
        ext s
        rw [zeroEigAnsatz_zero]
      rw [hfn]
      exact (((Real.hasDerivAt_cos _).comp t hdiv).const_mul (Real.sqrt 2 * a₁)).congr_deriv
        (by ring)
    have hd1 : HasDerivAt (fun s ↦ y s 1)
        (-Real.sqrt 2 * a₁ * Real.cos (t / eps + psi₀) * (1 / eps)) t := by
      have hfn : (fun s ↦ y s 1) = fun s ↦ (-Real.sqrt 2 * a₁) * Real.sin (s / eps + psi₀) := by
        ext s
        rw [zeroEigAnsatz_one]
        ring
      rw [hfn]
      exact (((Real.hasDerivAt_sin _).comp t hdiv).const_mul (-Real.sqrt 2 * a₁)).congr_deriv
        (by ring)
    have hd2 : HasDerivAt (fun s ↦ y s 2) 0 t := by
      have hfn : (fun s ↦ y s 2) = fun _ ↦ a₀ := by
        ext s
        rw [zeroEigAnsatz_two]
      rw [hfn]
      exact hasDerivAt_const t a₀
    let e : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] (Fin 3 → ℝ) :=
      PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)
    have hpi : HasDerivAt (fun s ↦ e (y s))
        (e (weaklyNonlinearField (zeroEigSystem 0) eps (y t))) t := by
      rcases weaklyNonlinearField_zeroEigSystem_coords 0 eps (y t) with ⟨hf0, hf1, hf2⟩
      have h0 : HasDerivAt (fun x ↦ e (y x) 0)
          (weaklyNonlinearField (zeroEigSystem 0) eps (y t) 0) t := by
        rw [hf0]
        exact hd0.congr_deriv (by simp [y]; ring)
      have h1 : HasDerivAt (fun x ↦ e (y x) 1)
          (weaklyNonlinearField (zeroEigSystem 0) eps (y t) 1) t := by
        rw [hf1]
        exact hd1.congr_deriv (by simp [y]; ring)
      have h2 : HasDerivAt (fun x ↦ e (y x) 2)
          (weaklyNonlinearField (zeroEigSystem 0) eps (y t) 2) t := by
        rw [hf2]
        exact hd2.congr_deriv (by ring)
      rw [hasDerivAt_iff_hasFDerivAt, hasFDerivAt_pi']
      intro i
      have hcomp :
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i ∘L
            ContinuousLinearMap.toSpanSingleton ℝ
              (e (weaklyNonlinearField (zeroEigSystem 0) eps (y t))) =
          ContinuousLinearMap.toSpanSingleton ℝ
            (weaklyNonlinearField (zeroEigSystem 0) eps (y t) i) :=
        ContinuousLinearMap.ext fun _ ↦ by simp [e]
      rw [hcomp, ← hasDerivAt_iff_hasFDerivAt]
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
    simpa [Function.comp_def] using e.symm.hasFDerivAt.comp_hasDerivAt t hpi
  let tGrid : Fin (K + 1) → ℝ := fun j ↦ shortTimeGrid t₀ dt j
  have hvar : 0 < linearFitVariance tGrid := linearFitVariance_shortTimeGrid_pos hK hdt.ne'
  have ha0_eq : (fun j : Fin (K + 1) ↦ y (tGrid j) 2) = fun j : Fin (K + 1) ↦ a₀ + 0 * tGrid j := by
    ext j
    rw [zeroEigAnsatz_two]
    ring
  have ha1_eq : (fun j : Fin (K + 1) ↦ findAmplitude (y (tGrid j) 0) (y (tGrid j) 1)) =
      fun j : Fin (K + 1) ↦ a₁ + 0 * tGrid j := by
    ext j
    rw [zeroEigAnsatz_zero, zeroEigAnsatz_one]
    have hamp := findAmplitude_polar_neg a₁ (tGrid j / eps + psi₀) ha₁.le
    rw [hamp]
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
        fun k ↦ Real.sqrt 2 * a₁ * Real.cos (phiTrue k / eps) := funext fun k ↦ by
      rw [zeroEigAnsatz_zero, shortTimeGrid_apply]
      have harg : (t₀ + (k : ℝ) * dt) / eps + psi₀ = phiTrue k / eps := by
        dsimp only [phiTrue]
        field_simp [heps.ne']
      rw [harg]
    have hy1 : (fun k ↦ -(y (shortTimeGrid t₀ dt k) 1)) =
        fun k ↦ Real.sqrt 2 * a₁ * Real.sin (phiTrue k / eps) := funext fun k ↦ by
      rw [zeroEigAnsatz_one, shortTimeGrid_apply, neg_neg]
      have harg : (t₀ + (k : ℝ) * dt) / eps + psi₀ = phiTrue k / eps := by
        dsimp only [phiTrue]
        field_simp [heps.ne']
      rw [harg]
    rw [hy0, hy1]
    exact findPhi_polar_recover_sub heps (fun _ ↦ ha₁) hphi_step j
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
    · obtain ⟨m₀, hm₀⟩ := findWrappedAngle_polar_mod_zeroEig
        (r := Real.sqrt 2 * a₁) (θ := t₀ / eps + psi₀) (by positivity)
      refine ⟨m₀, fun j ↦ ?_⟩
      simp only [hstep0, ↓reduceIte]
      have h0 : findPhi (fun k ↦ y (shortTimeGrid t₀ dt k) 0)
          (fun k ↦ -(y (shortTimeGrid t₀ dt k) 1)) eps 0 =
          t₀ + eps * psi₀ + (m₀ : ℝ) * (2 * Real.pi * eps) := by
        rw [findPhi_apply, unwrapAngles_zero]
        have hwrap : findWrappedAngle (y (shortTimeGrid t₀ dt 0) 0)
            (-(y (shortTimeGrid t₀ dt 0) 1)) =
            (t₀ / eps + psi₀) + (m₀ : ℝ) * (2 * Real.pi) := by
          rw [shortTimeGrid_zero, zeroEigAnsatz_zero, zeroEigAnsatz_one, neg_neg]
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
  have hfit_a0 := linearFit_affine_exact hvar a₀ 0
  have hfit_a1 := linearFit_affine_exact hvar a₁ 0
  have hfit_phi := linearFit_affine_exact hvar (eps * psi₀ + (m : ℝ) * (2 * Real.pi * eps)) 1
  refine ⟨hsol, ?_, ⟨m, ?_⟩⟩
  · have hres1 : res.1 = extrapolateZeroEig a₀ 0 a₁ 0
        (eps * psi₀ + (m : ℝ) * (2 * Real.pi * eps)) 1 eps (t₀ + dT) := by
      dsimp only [res]
      rw [wkbPolarMacroStepZeroEig_def]
      dsimp only
      change extrapolateZeroEig
        (linearFitIntercept tGrid (fun j : Fin (K + 1) ↦ y (tGrid j) 2))
        (linearFitSlope tGrid (fun j : Fin (K + 1) ↦ y (tGrid j) 2))
        (linearFitIntercept tGrid
          (fun j : Fin (K + 1) ↦ findAmplitude (y (tGrid j) 0) (y (tGrid j) 1)))
        (linearFitSlope tGrid
          (fun j : Fin (K + 1) ↦ findAmplitude (y (tGrid j) 0) (y (tGrid j) 1)))
        (linearFitIntercept tGrid _) (linearFitSlope tGrid _) eps (t₀ + dT) = _
      rw [ha0_eq, ha1_eq, hphi_fun, hfit_a0.1, hfit_a0.2, hfit_a1.1, hfit_a1.2,
        hfit_phi.1, hfit_phi.2]
    rw [hres1, extrapolateZeroEig_phase_add_two_pi_mul,
      extrapolateZeroEig_eq_zeroEigAnsatz a₀ 0 a₁ 0 (eps * psi₀) 1 heps.ne']
    have harg : (eps * psi₀ + 1 * (t₀ + dT) - (t₀ + dT)) / eps = psi₀ := by
      field_simp [heps.ne']
      ring
    have h0 : zeroEigAnsatz eps (fun s ↦ a₀ + 0 * s) (fun s ↦ a₁ + 0 * s)
        (fun s ↦ (eps * psi₀ + 1 * s - s) / eps) (t₀ + dT) 0 = y (t₀ + dT) 0 := by
      rw [zeroEigAnsatz_zero, zeroEigAnsatz_zero, harg]
      dsimp only [y]
      ring
    have h1 : zeroEigAnsatz eps (fun s ↦ a₀ + 0 * s) (fun s ↦ a₁ + 0 * s)
        (fun s ↦ (eps * psi₀ + 1 * s - s) / eps) (t₀ + dT) 1 = y (t₀ + dT) 1 := by
      rw [zeroEigAnsatz_one, zeroEigAnsatz_one, harg]
      dsimp only [y]
      ring
    have h2 : zeroEigAnsatz eps (fun s ↦ a₀ + 0 * s) (fun s ↦ a₁ + 0 * s)
        (fun s ↦ (eps * psi₀ + 1 * s - s) / eps) (t₀ + dT) 2 = y (t₀ + dT) 2 := by
      rw [zeroEigAnsatz_two, zeroEigAnsatz_two]
      dsimp only [y]
      ring
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  · dsimp only [res]
    rw [wkbPolarMacroStepZeroEig_def]
    dsimp only
    change linearFitIntercept tGrid _ + linearFitSlope tGrid _ * (t₀ + dT) = _
    rw [hphi_fun, hfit_phi.1, hfit_phi.2]
    ring

/-- Quantitative macro-step error theorem for `wkbStepZeroEig` on `zeroEigSystem lam`: bounds
the distance between the WKB macro-step output and a true trajectory
`y = zeroEigAnsatz eps a0 a1 psi1` with constant phase shift `psi1` in terms of the short-window
RK4 micro-integration error `δ_rk4`, the $O(L^2 + L \Delta T)$ least-squares truncation error, and
the $O(\Delta T^2)$ Euler macro-step error under $C^2$ regularity on `[t₀, t₀ + max (K * dt) dT]`.
-/
theorem wkbStepZeroEig_error_bound {lam eps dt dT t₀ a1_min Ma0 Ma1 δ_rk4 δ_prev : ℝ}
    {K stepIdx : ℕ} {a0 a1 psi1 : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {phiPrev : ℝ}
    (heps : 0 < eps) (hdt : 0 < dt) (hK : 0 < K) (hdT : 0 ≤ dT)
    (ha1_min : 0 < a1_min) (hδ_rk4 : 2 * δ_rk4 < Real.sqrt 2 * a1_min)
    (hdt_pi : dt / eps + 2 * Real.sqrt 2 * δ_rk4 / a1_min < Real.pi)
    (ha0_c2 : ContDiffOn ℝ 2 a0 (Set.Icc t₀ (t₀ + max ((K : ℝ) * dt) dT)))
    (ha1_c2 : ContDiffOn ℝ 2 a1 (Set.Icc t₀ (t₀ + max ((K : ℝ) * dt) dT)))
    (hpsi1_const : ∀ t : ℝ, psi1 t = psi1 t₀)
    (ha1_lb : ∀ t ∈ Set.Icc t₀ (t₀ + max ((K : ℝ) * dt) dT), a1_min ≤ a1 t)
    (hMa0 : ∀ s ∈ Set.Icc t₀ (t₀ + max ((K : ℝ) * dt) dT),
      |iteratedDerivWithin 2 a0 (Set.Icc t₀ (t₀ + max ((K : ℝ) * dt) dT)) s| ≤ Ma0)
    (hMa1 : ∀ s ∈ Set.Icc t₀ (t₀ + max ((K : ℝ) * dt) dT),
      |iteratedDerivWithin 2 a1 (Set.Icc t₀ (t₀ + max ((K : ℝ) * dt) dT)) s| ≤ Ma1)
    (hrk4 : ∀ j ≤ K,
      ‖rk4Integrate (weaklyNonlinearField (zeroEigSystem lam) eps) x₀ dt j -
          zeroEigAnsatz eps a0 a1 psi1 (shortTimeGrid t₀ dt j)‖ ≤ δ_rk4)
    (hphase_init :
      (stepIdx = 0 ∧
        |findWrappedAngle (zeroEigAnsatz eps a0 a1 psi1 t₀ 0)
            (-(zeroEigAnsatz eps a0 a1 psi1 t₀ 1))| +
          Real.sqrt 2 * δ_rk4 / a1_min < Real.pi) ∨
      (stepIdx ≠ 0 ∧ 0 ≤ δ_prev ∧ ∃ m : ℤ,
        |phiPrev - (t₀ + eps * psi1 t₀ + (m : ℝ) * (2 * Real.pi * eps))| ≤ δ_prev)) :
    let L : ℝ := (K : ℝ) * dt
    let y := zeroEigAnsatz eps a0 a1 psi1
    let res := wkbStepZeroEig lam eps dt dT K stepIdx x₀ phiPrev t₀
    let ampGain : ℝ := 1 + 6 * |dT - L / 2| / L
    let δ_phi := if stepIdx = 0 then Real.sqrt 2 * δ_rk4 / a1_min
      else 2 * Real.sqrt 2 * δ_rk4 / a1_min + δ_prev / eps
    let err_a0 := ampGain * δ_rk4 +
      ((5 / 2 : ℝ) * Ma0 * L ^ 2 + (3 / 2 : ℝ) * Ma0 * L * dT + (1 / 2 : ℝ) * Ma0 * dT ^ 2)
    let err_a1 := ampGain * ((1 / Real.sqrt 2) * δ_rk4) +
      ((5 / 2 : ℝ) * Ma1 * L ^ 2 + (3 / 2 : ℝ) * Ma1 * L * dT + (1 / 2 : ℝ) * Ma1 * dT ^ 2)
    ‖res.1 - y (t₀ + dT)‖ ≤
      err_a0 + Real.sqrt 2 * err_a1 + Real.sqrt 2 * |a1 (t₀ + dT)| * (ampGain * δ_phi) := by
  intro L y res ampGain δ_phi err_a0 err_a1
  have hL_pos : 0 < L := mul_pos (Nat.cast_pos.mpr hK) hdt
  let traj := rk4Integrate (weaklyNonlinearField (zeroEigSystem lam) eps) x₀ dt
  let tGrid : Fin (K + 1) → ℝ := fun j ↦ shortTimeGrid t₀ dt j
  have hvar : 0 < linearFitVariance tGrid := linearFitVariance_shortTimeGrid_pos hK hdt.ne'
  have ht_mem : ∀ j : Fin (K + 1), tGrid j ∈ shortWindowIcc t₀ L := fun j ↦
    shortTimeGrid_mem_shortWindowIcc hdt.le
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_lt_succ j.2) hdt.le)
  have ht_mem_max : ∀ j : Fin (K + 1), tGrid j ∈ Set.Icc t₀ (t₀ + max L dT) := fun j ↦
    ⟨(ht_mem j).1, (ht_mem j).2.trans (by linarith [le_max_left L dT])⟩
  let a0Num : Fin (K + 1) → ℝ := fun j ↦ traj j 2
  let a0Ex : Fin (K + 1) → ℝ := fun j ↦ a0 (tGrid j)
  let a1Num : Fin (K + 1) → ℝ := fun j ↦ findAmplitude (traj j 0) (traj j 1)
  let a1Ex : Fin (K + 1) → ℝ := fun j ↦ a1 (tGrid j)
  let phiRaw : ℕ → ℝ := findPhi (fun j ↦ traj j 0) (fun j ↦ -(traj j 1)) eps
  let phiNum : Fin (K + 1) → ℝ :=
    fun j ↦ if stepIdx = 0 then phiRaw j else phiRaw j - phiRaw 0 + phiPrev
  have ha0_diff : ∀ j : Fin (K + 1), |a0Num j - a0Ex j| ≤ δ_rk4 := fun j ↦ by
    have hcoord : |traj j 2 - y (tGrid j) 2| ≤ ‖traj j - y (tGrid j)‖ := by
      have hsq : (traj j 2 - y (tGrid j) 2) ^ 2 ≤ ‖traj j - y (tGrid j)‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
        simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
        linarith [sq_nonneg (traj j 0 - y (tGrid j) 0), sq_nonneg (traj j 1 - y (tGrid j) 1)]
      rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hsq
    have hy2 : y (tGrid j) 2 = a0Ex j := by simp [y, a0Ex]
    rw [← hy2]
    exact hcoord.trans (hrk4 j.1 (Nat.le_of_lt_succ j.2))
  have ha1_diff : ∀ j : Fin (K + 1), |a1Num j - a1Ex j| ≤ (1 / Real.sqrt 2) * δ_rk4 := fun j ↦ by
    have ha1_nn : 0 ≤ a1 (tGrid j) := ha1_min.le.trans (ha1_lb _ (ht_mem_max j))
    have ha1_rec : a1Ex j = findAmplitude (y (tGrid j) 0) (y (tGrid j) 1) := by
      dsimp only [a1Ex, y]
      rw [zeroEigAnsatz_zero, zeroEigAnsatz_one]
      exact (findAmplitude_polar_neg (a1 (tGrid j)) _ ha1_nn).symm
    dsimp only [a1Num]
    rw [ha1_rec]
    refine (abs_findAmplitude_sub_le (traj j 0) (traj j 1)
      (y (tGrid j) 0) (y (tGrid j) 1)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h2 : Real.sqrt ((traj j 0 - y (tGrid j) 0) ^ 2 + (traj j 1 - y (tGrid j) 1) ^ 2) ≤
        ‖traj j - y (tGrid j)‖ := by
      rw [← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    exact h2.trans (hrk4 j.1 (Nat.le_of_lt_succ j.2))
  let r_ex : ℕ → ℝ := fun j ↦ Real.sqrt 2 * a1 (shortTimeGrid t₀ dt j)
  let phi_ex : ℕ → ℝ := fun j ↦ shortTimeGrid t₀ dt j + eps * psi1 t₀
  have hex_polar : ∀ j ≤ K,
      y (shortTimeGrid t₀ dt j) 0 = r_ex j * Real.cos (phi_ex j / eps) ∧
      -(y (shortTimeGrid t₀ dt j) 1) = r_ex j * Real.sin (phi_ex j / eps) ∧
      Real.sqrt 2 * a1_min ≤ r_ex j := fun j hj ↦ by
    have hj_real : (j : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hj
    have hmem : shortTimeGrid t₀ dt j ∈ Set.Icc t₀ (t₀ + max L dT) := by
      have hm := shortTimeGrid_mem_shortWindowIcc (t₀ := t₀) (L := L) hdt.le
        (mul_le_mul_of_nonneg_right hj_real hdt.le)
      exact ⟨hm.1, hm.2.trans (by linarith [le_max_left L dT])⟩
    have harg : shortTimeGrid t₀ dt j / eps + psi1 (shortTimeGrid t₀ dt j) = phi_ex j / eps := by
      dsimp only [phi_ex]
      rw [hpsi1_const (shortTimeGrid t₀ dt j)]
      field_simp [heps.ne']
    refine ⟨?_, ?_, ?_⟩
    · simp only [y, zeroEigAnsatz_zero, r_ex, harg]
    · simp only [y, zeroEigAnsatz_one, neg_neg, r_ex, harg]
    · exact mul_le_mul_of_nonneg_left (ha1_lb _ hmem) (Real.sqrt_nonneg 2)
  have hdist_polar : ∀ j ≤ K,
      Real.sqrt ((traj j 0 - y (shortTimeGrid t₀ dt j) 0) ^ 2 +
        (-(traj j 1) - -(y (shortTimeGrid t₀ dt j) 1)) ^ 2) ≤ δ_rk4 := fun j hj ↦ by
    have h2 : Real.sqrt ((traj j 0 - y (shortTimeGrid t₀ dt j) 0) ^ 2 +
        (-(traj j 1) - -(y (shortTimeGrid t₀ dt j) 1)) ^ 2) ≤
        ‖traj j - y (shortTimeGrid t₀ dt j)‖ := by
      rw [← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      rw [show (-(traj j 1) - -(y (shortTimeGrid t₀ dt j) 1)) ^ 2 =
        (traj j 1 - y (shortTimeGrid t₀ dt j) 1) ^ 2 by ring]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    exact h2.trans (hrk4 j hj)
  have hstep_polar : ∀ j < K,
      |phi_ex (j + 1) - phi_ex j| / eps + 2 * Real.sqrt 2 * δ_rk4 / a1_min < Real.pi :=
    fun j _ ↦ by
      have hdiff : |phi_ex (j + 1) - phi_ex j| = dt := by
        dsimp only [phi_ex]
        rw [shortTimeGrid_succ]
        rw [show (shortTimeGrid t₀ dt j + dt + eps * psi1 t₀) -
            (shortTimeGrid t₀ dt j + eps * psi1 t₀) = dt by ring, abs_of_pos hdt]
      rwa [hdiff]
  have hphase_init' :
      (stepIdx = 0 ∧
        |findWrappedAngle (y (shortTimeGrid t₀ dt 0) 0) (-(y (shortTimeGrid t₀ dt 0) 1))| +
          Real.sqrt 2 * δ_rk4 / a1_min < Real.pi) ∨
      (stepIdx ≠ 0 ∧ 0 ≤ δ_prev ∧ ∃ m : ℤ,
        |phiPrev - (phi_ex 0 + (m : ℝ) * (2 * Real.pi * eps))| ≤ δ_prev) := by
    simpa [y, phi_ex, shortTimeGrid_zero] using hphase_init
  obtain ⟨m, hm_phi⟩ := phiAdj_perturbation_bounds heps ha1_min hδ_rk4
    hex_polar hdist_polar hstep_polar hphase_init'
  have hδ_phi_eq : (if stepIdx = 0 then Real.sqrt 2 * δ_rk4 / a1_min
      else 2 * Real.sqrt 2 * δ_rk4 / a1_min + δ_prev / eps) = δ_phi := rfl
  rw [hδ_phi_eq] at hm_phi
  let phiEx : Fin (K + 1) → ℝ :=
    fun j ↦ tGrid j + eps * psi1 t₀ + (m : ℝ) * (2 * Real.pi * eps)
  have ha0_fit_num :=
    abs_linearFit_extrapolate_shortTimeGrid_sub_le (t₀ := t₀) (t₀ + dT) hK hdt ha0_diff
  have ha1_fit_num :=
    abs_linearFit_extrapolate_shortTimeGrid_sub_le (t₀ := t₀) (t₀ + dT) hK hdt ha1_diff
  have hphi_fit_num :=
    abs_linearFit_extrapolate_shortTimeGrid_sub_le (t₀ := t₀) (t₀ + dT) hK hdt
      (fun j ↦ hm_phi j.1 (Nat.le_of_lt_succ j.2))
  dsimp only at ha0_fit_num ha1_fit_num hphi_fit_num
  have hampGain_eq : 1 + 6 * |(t₀ + dT) - (t₀ + L / 2)| / L = ampGain := by
    rw [show (t₀ + dT) - (t₀ + L / 2) = dT - L / 2 by ring]
  rw [hampGain_eq] at ha0_fit_num ha1_fit_num hphi_fit_num
  have ha0_fit_val :=
    abs_linearFit_extrapolate_sub_val_le_of_contDiffOn hL_pos hdT hvar ht_mem ha0_c2 hMa0
  have ha1_fit_val :=
    abs_linearFit_extrapolate_sub_val_le_of_contDiffOn hL_pos hdT hvar ht_mem ha1_c2 hMa1
  have hphi_affine_fit :
      linearFitIntercept tGrid phiEx + linearFitSlope tGrid phiEx * (t₀ + dT) =
        (t₀ + dT) + eps * psi1 t₀ + (m : ℝ) * (2 * Real.pi * eps) := by
    have hphiEx_eq : phiEx =
        fun j ↦ (eps * psi1 t₀ + (m : ℝ) * (2 * Real.pi * eps)) + 1 * tGrid j := by
      ext j
      dsimp only [phiEx]
      ring
    rw [hphiEx_eq]
    obtain ⟨hsl, hin⟩ := linearFit_affine_exact hvar
      (eps * psi1 t₀ + (m : ℝ) * (2 * Real.pi * eps)) 1
    rw [hsl, hin]
    ring
  have hres_eq : res.1 = extrapolateZeroEig
      (linearFitIntercept tGrid a0Num) (linearFitSlope tGrid a0Num)
      (linearFitIntercept tGrid a1Num) (linearFitSlope tGrid a1Num)
      (linearFitIntercept tGrid phiNum) (linearFitSlope tGrid phiNum) eps (t₀ + dT) := by
    dsimp only [res]
    rw [wkbStepZeroEig_apply, wkbPolarMacroStepZeroEig_def]
  have hy_eq : y (t₀ + dT) = extrapolateZeroEig
      (a0 (t₀ + dT) - (t₀ + dT) * 0) 0
      (a1 (t₀ + dT) - (t₀ + dT) * 0) 0
      (eps * psi1 t₀ + (m : ℝ) * (2 * Real.pi * eps)) 1 eps (t₀ + dT) := by
    rw [extrapolateZeroEig_phase_add_two_pi_mul,
      extrapolateZeroEig_eq_zeroEigAnsatz (a0 (t₀ + dT) - (t₀ + dT) * 0) 0
        (a1 (t₀ + dT) - (t₀ + dT) * 0) 0 (eps * psi1 t₀) 1 heps.ne']
    have harg : (eps * psi1 t₀ + 1 * (t₀ + dT) - (t₀ + dT)) / eps = psi1 (t₀ + dT) := by
      rw [hpsi1_const (t₀ + dT)]
      field_simp [heps.ne']
      ring
    have h0 : y (t₀ + dT) 0 = zeroEigAnsatz eps
        (fun s ↦ (a0 (t₀ + dT) - (t₀ + dT) * 0) + 0 * s)
        (fun s ↦ (a1 (t₀ + dT) - (t₀ + dT) * 0) + 0 * s)
        (fun s ↦ (eps * psi1 t₀ + 1 * s - s) / eps) (t₀ + dT) 0 := by
      rw [zeroEigAnsatz_zero, zeroEigAnsatz_zero, harg]
      dsimp only [y]
      ring
    have h1 : y (t₀ + dT) 1 = zeroEigAnsatz eps
        (fun s ↦ (a0 (t₀ + dT) - (t₀ + dT) * 0) + 0 * s)
        (fun s ↦ (a1 (t₀ + dT) - (t₀ + dT) * 0) + 0 * s)
        (fun s ↦ (eps * psi1 t₀ + 1 * s - s) / eps) (t₀ + dT) 1 := by
      rw [zeroEigAnsatz_one, zeroEigAnsatz_one, harg]
      dsimp only [y]
      ring
    have h2 : y (t₀ + dT) 2 = zeroEigAnsatz eps
        (fun s ↦ (a0 (t₀ + dT) - (t₀ + dT) * 0) + 0 * s)
        (fun s ↦ (a1 (t₀ + dT) - (t₀ + dT) * 0) + 0 * s)
        (fun s ↦ (eps * psi1 t₀ + 1 * s - s) / eps) (t₀ + dT) 2 := by
      rw [zeroEigAnsatz_two, zeroEigAnsatz_two]
      dsimp only [y]
      ring
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  rw [hres_eq, hy_eq]
  have hlip := norm_extrapolateZeroEig_sub_le
    (linearFitIntercept tGrid a0Num) (linearFitSlope tGrid a0Num)
    (linearFitIntercept tGrid a1Num) (linearFitSlope tGrid a1Num)
    (linearFitIntercept tGrid phiNum) (linearFitSlope tGrid phiNum)
    (a0 (t₀ + dT) - (t₀ + dT) * 0) 0
    (a1 (t₀ + dT) - (t₀ + dT) * 0) 0
    (eps * psi1 t₀ + (m : ℝ) * (2 * Real.pi * eps)) 1 heps.ne' (t₀ + dT)
  have ha0_target : (a0 (t₀ + dT) - (t₀ + dT) * 0) + 0 * (t₀ + dT) = a0 (t₀ + dT) := by ring
  have ha1_target : (a1 (t₀ + dT) - (t₀ + dT) * 0) + 0 * (t₀ + dT) = a1 (t₀ + dT) := by ring
  have hphi_target : (eps * psi1 t₀ + (m : ℝ) * (2 * Real.pi * eps)) + 1 * (t₀ + dT) =
      (t₀ + dT) + eps * psi1 t₀ + (m : ℝ) * (2 * Real.pi * eps) := by ring
  rw [ha0_target, ha1_target, hphi_target] at hlip
  have ha0_tot :
      |(linearFitIntercept tGrid a0Num + linearFitSlope tGrid a0Num * (t₀ + dT)) - a0 (t₀ + dT)| ≤
        err_a0 := by
    have ht1 := abs_sub_le
      (linearFitIntercept tGrid a0Num + linearFitSlope tGrid a0Num * (t₀ + dT))
      (linearFitIntercept tGrid a0Ex + linearFitSlope tGrid a0Ex * (t₀ + dT))
      (a0 (t₀ + dT))
    dsimp only [err_a0, a0Ex] at ht1 ⊢
    linarith
  have ha1_tot :
      |(linearFitIntercept tGrid a1Num + linearFitSlope tGrid a1Num * (t₀ + dT)) - a1 (t₀ + dT)| ≤
        err_a1 := by
    have ht1 := abs_sub_le
      (linearFitIntercept tGrid a1Num + linearFitSlope tGrid a1Num * (t₀ + dT))
      (linearFitIntercept tGrid a1Ex + linearFitSlope tGrid a1Ex * (t₀ + dT))
      (a1 (t₀ + dT))
    dsimp only [err_a1, a1Ex] at ht1 ⊢
    linarith
  have hphi_tot :
      |(linearFitIntercept tGrid phiNum + linearFitSlope tGrid phiNum * (t₀ + dT)) -
          ((t₀ + dT) + eps * psi1 t₀ + (m : ℝ) * (2 * Real.pi * eps))| / |eps| ≤
        ampGain * δ_phi := by
    rw [← hphi_affine_fit, abs_of_pos heps, div_le_iff₀ heps]
    exact hphi_fit_num.trans_eq (by ring)
  have ha1_mul := mul_le_mul_of_nonneg_left ha1_tot (Real.sqrt_nonneg 2)
  have hphi_mul := mul_le_mul_of_nonneg_left hphi_tot
    (mul_nonneg (Real.sqrt_nonneg 2) (abs_nonneg (a1 (t₀ + dT))))
  exact hlip.trans (add_le_add (add_le_add ha0_tot ha1_mul) hphi_mul)

/-- Quantitative Lipschitz estimate for `weaklyNonlinearField (zeroEigSystem lam) eps` (`eps ≠ 0`)
on the closed ball `{u | ‖u‖ ≤ R}`. -/
theorem lipschitz_weaklyNonlinearField_zeroEigSystem (lam : ℝ) {eps : ℝ} (heps : eps ≠ 0) (R : ℝ)
    {u v : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) :
    ‖weaklyNonlinearField (zeroEigSystem lam) eps u -
        weaklyNonlinearField (zeroEigSystem lam) eps v‖ ≤
      (|eps|⁻¹ + 3 * |lam| * R ^ 2) * ‖u - v‖ := by
  have hR : 0 ≤ R := (norm_nonneg u).trans hu
  have hu_sq : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    simp [Real.norm_eq_abs, sq_abs]
  have hv_sq : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    simp [Real.norm_eq_abs, sq_abs]
  rcases weaklyNonlinearField_zeroEigSystem_coords lam eps u with ⟨hu0, hu1, hu2⟩
  rcases weaklyNonlinearField_zeroEigSystem_coords lam eps v with ⟨hv0, hv1, hv2⟩
  let linDiff : EuclideanSpace ℝ (Fin 3) :=
    toEuclid ![(u 1 - v 1) / eps, -(u 0 - v 0) / eps, 0]
  let nonlinDiff : EuclideanSpace ℝ (Fin 3) :=
    -(lam * ‖u‖ ^ 2) • u - (-(lam * ‖v‖ ^ 2) • v)
  have h0 : (weaklyNonlinearField (zeroEigSystem lam) eps u -
      weaklyNonlinearField (zeroEigSystem lam) eps v) 0 = (linDiff + nonlinDiff) 0 := by
    rw [PiLp.sub_apply, PiLp.add_apply, hu0, hv0]
    simp [linDiff, nonlinDiff, hu_sq, hv_sq]
    ring
  have h1 : (weaklyNonlinearField (zeroEigSystem lam) eps u -
      weaklyNonlinearField (zeroEigSystem lam) eps v) 1 = (linDiff + nonlinDiff) 1 := by
    rw [PiLp.sub_apply, PiLp.add_apply, hu1, hv1]
    simp [linDiff, nonlinDiff, hu_sq, hv_sq]
    ring
  have h2 : (weaklyNonlinearField (zeroEigSystem lam) eps u -
      weaklyNonlinearField (zeroEigSystem lam) eps v) 2 = (linDiff + nonlinDiff) 2 := by
    rw [PiLp.sub_apply, PiLp.add_apply, hu2, hv2]
    simp [linDiff, nonlinDiff, hu_sq, hv_sq]
  have hsplit : weaklyNonlinearField (zeroEigSystem lam) eps u -
      weaklyNonlinearField (zeroEigSystem lam) eps v = linDiff + nonlinDiff := by
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hlin : ‖linDiff‖ ≤ |eps|⁻¹ * ‖u - v‖ := by
    have heps_pos : 0 < |eps| := abs_pos.mpr heps
    have heps_sq : 0 < eps ^ 2 := sq_pos_of_ne_zero heps
    have hL_val : ‖linDiff‖ ^ 2 = ((u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2) / eps ^ 2 := by
      have hL0 : linDiff 0 = (u 1 - v 1) / eps := rfl
      have hL1 : linDiff 1 = -(u 0 - v 0) / eps := rfl
      have hL2 : linDiff 2 = 0 := rfl
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, Real.norm_eq_abs, Real.norm_eq_abs,
        Real.norm_eq_abs, hL0, hL1, hL2, sq_abs, sq_abs, sq_abs]
      ring
    have hR_val : ‖u - v‖ ^ 2 =
        (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 + (u 2 - v 2) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      simp [Real.norm_eq_abs]
    have hsq : ‖linDiff‖ ^ 2 ≤ (|eps|⁻¹ * ‖u - v‖) ^ 2 := by
      rw [hL_val, mul_pow, hR_val, inv_pow, sq_abs, ← div_eq_inv_mul,
        div_le_div_iff_of_pos_right heps_sq]
      linarith [sq_nonneg (u 2 - v 2)]
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact (Real.sqrt_le_sqrt hsq).trans_eq
      (Real.sqrt_sq (mul_nonneg (inv_nonneg.mpr heps_pos.le) (norm_nonneg _)))
  have hnonlin : ‖nonlinDiff‖ ≤ 3 * |lam| * R ^ 2 * ‖u - v‖ := by
    have hnd_eq : nonlinDiff =
        -(lam * ‖u‖ ^ 2) • (u - v) - (lam * (‖u‖ ^ 2 - ‖v‖ ^ 2)) • v := by
      ext i
      simp only [nonlinDiff, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hnd_eq]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_mul, abs_mul,
      abs_sq]
    have ht1 : |lam| * ‖u‖ ^ 2 * ‖u - v‖ ≤ |lam| * R ^ 2 * ‖u - v‖ := by
      gcongr
    have hdiff_sq : |‖u‖ ^ 2 - ‖v‖ ^ 2| ≤ 2 * R * ‖u - v‖ := by
      rw [show ‖u‖ ^ 2 - ‖v‖ ^ 2 = (‖u‖ - ‖v‖) * (‖u‖ + ‖v‖) by ring, abs_mul,
        abs_of_nonneg (add_nonneg (norm_nonneg u) (norm_nonneg v))]
      have hn1 : |‖u‖ - ‖v‖| ≤ ‖u - v‖ := abs_norm_sub_norm_le u v
      have hn2 : ‖u‖ + ‖v‖ ≤ 2 * R := by linarith
      calc
        |‖u‖ - ‖v‖| * (‖u‖ + ‖v‖) ≤ ‖u - v‖ * (2 * R) :=
          mul_le_mul hn1 hn2 (add_nonneg (norm_nonneg u) (norm_nonneg v)) (norm_nonneg _)
        _ = 2 * R * ‖u - v‖ := by ring
    have ht2 : |lam| * |‖u‖ ^ 2 - ‖v‖ ^ 2| * ‖v‖ ≤ 2 * |lam| * R ^ 2 * ‖u - v‖ := by
      calc
        |lam| * |‖u‖ ^ 2 - ‖v‖ ^ 2| * ‖v‖
            ≤ |lam| * (2 * R * ‖u - v‖) * R := by gcongr
        _ = 2 * |lam| * R ^ 2 * ‖u - v‖ := by ring
    linarith
  rw [hsplit]
  exact (norm_add_le _ _).trans (by linarith)

/-- Global short-window RK4 micro-integration error bound on `zeroEigSystem lam` (`eps ≠ 0`) inside
a bounded ball `{z | ‖z‖ ≤ R}`. -/
theorem rk4Integrate_zeroEigSystem_error_le {lam eps dt t₀ R δ_loc : ℝ} {K : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin 3)) {y : ℝ → EuclideanSpace ℝ (Fin 3)}
    (heps : eps ≠ 0) (hdt : 0 < dt) (hδ : 0 ≤ δ_loc)
    (hstages_num : ∀ m < K,
      rk4StagesIn (weaklyNonlinearField (zeroEigSystem lam) eps) dt {z | ‖z‖ ≤ R}
        (rk4Integrate (weaklyNonlinearField (zeroEigSystem lam) eps) x₀ dt m))
    (hstages_ex : ∀ m < K,
      rk4StagesIn (weaklyNonlinearField (zeroEigSystem lam) eps) dt {z | ‖z‖ ≤ R}
        (y (shortTimeGrid t₀ dt m)))
    (hloc : ∀ m < K,
      ‖rk4Step (weaklyNonlinearField (zeroEigSystem lam) eps) dt (y (shortTimeGrid t₀ dt m)) -
          y (shortTimeGrid t₀ dt (m + 1))‖ ≤ δ_loc) :
    let L_lip : ℝ := |eps|⁻¹ + 3 * |lam| * R ^ 2
    let Λ : ℝ := L_lip * (1 + dt * L_lip) ^ 3
    ∀ j ≤ K,
      ‖rk4Integrate (weaklyNonlinearField (zeroEigSystem lam) eps) x₀ dt j -
          y (shortTimeGrid t₀ dt j)‖ ≤
        Real.exp (Λ * (j * dt)) * ‖x₀ - y t₀‖ +
          (δ_loc / dt) * gronwallEnvelope Λ (j * dt) := by
  intro L_lip Λ j hj
  have hL_nn : 0 ≤ L_lip := by positivity
  exact rk4Integrate_sub_le_on x₀ hL_nn hdt hδ
    (fun a ha b hb ↦ lipschitz_weaklyNonlinearField_zeroEigSystem lam heps R ha hb)
    hstages_num hstages_ex hloc j hj

private lemma contDiffAt_and_iteratedDeriv2_inv_sqrt {c s : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s) :
    ContDiffAt ℝ 2 (fun u ↦ c / Real.sqrt (1 + 2 * u)) s ∧
      |iteratedDeriv 2 (fun u ↦ c / Real.sqrt (1 + 2 * u)) s| ≤ 3 * c := by
  let f : ℝ → ℝ := fun u ↦ c / Real.sqrt (1 + 2 * u)
  have hinv_d : ∀ u : ℝ, -1 / 2 < u →
      HasDerivAt (fun w : ℝ ↦ (Real.sqrt (1 + 2 * w))⁻¹)
        (-(1 + 2 * u)⁻¹ * (Real.sqrt (1 + 2 * u))⁻¹) u := fun u hu ↦ by
    have hu_pos : 0 < 1 + 2 * u := by linarith
    have hsqrt_ne : Real.sqrt (1 + 2 * u) ≠ 0 := (Real.sqrt_pos.mpr hu_pos).ne'
    have hlin : HasDerivAt (fun w : ℝ ↦ 1 + 2 * w) 2 u :=
      (((hasDerivAt_id u).const_mul (2 : ℝ)).const_add 1).congr_deriv (by ring)
    refine ((hlin.sqrt hu_pos.ne').inv hsqrt_ne).congr_deriv ?_
    rw [Real.sq_sqrt hu_pos.le]
    field_simp [hsqrt_ne, hu_pos.ne']
  have hd1 : ∀ u : ℝ, -1 / 2 < u →
      HasDerivAt f ((-c * (1 + 2 * u)⁻¹) * (Real.sqrt (1 + 2 * u))⁻¹) u := fun u hu ↦ by
    change HasDerivAt (fun w ↦ c / Real.sqrt (1 + 2 * w)) _ u
    simp_rw [div_eq_mul_inv]
    exact ((hinv_d u hu).const_mul c).congr_deriv (by ring)
  have hs_pos : 0 < 1 + 2 * s := by linarith
  have hsqrt_ne : Real.sqrt (1 + 2 * s) ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
  have hf_cd : ContDiffAt ℝ 2 f s := by
    have hlin_cd : ContDiffAt ℝ 2 (fun w : ℝ ↦ 1 + 2 * w) s :=
      contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)
    exact contDiffAt_const.div (hlin_cd.sqrt hs_pos.ne') hsqrt_ne
  refine ⟨hf_cd, ?_⟩
  let f₁ : ℝ → ℝ := fun u ↦ (-c * (1 + 2 * u)⁻¹) * (Real.sqrt (1 + 2 * u))⁻¹
  have h_ev : deriv f =ᶠ[𝓝 s] f₁ :=
    Filter.eventually_of_mem (Ioi_mem_nhds (by linarith : (-1 / 2 : ℝ) < s))
      fun u (hu : -1 / 2 < u) ↦ (hd1 u hu).deriv
  have hlin_s : HasDerivAt (fun u : ℝ ↦ 1 + 2 * u) 2 s :=
    (((hasDerivAt_id s).const_mul (2 : ℝ)).const_add 1).congr_deriv (by ring)
  have hinv_lin : HasDerivAt (fun u : ℝ ↦ -c * (1 + 2 * u)⁻¹) (2 * c / (1 + 2 * s) ^ 2) s :=
    ((hlin_s.inv hs_pos.ne').const_mul (-c)).congr_deriv (by ring)
  have hd2 : HasDerivAt f₁ (3 * c / ((1 + 2 * s) ^ 2 * Real.sqrt (1 + 2 * s))) s := by
    refine (hinv_lin.mul (hinv_d s (by linarith))).congr_deriv ?_
    field_simp [hs_pos.ne', hsqrt_ne]
    ring
  have hit2 : iteratedDeriv 2 f s = 3 * c / ((1 + 2 * s) ^ 2 * Real.sqrt (1 + 2 * s)) := by
    conv_lhs => rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    rw [h_ev.deriv_eq, hd2.deriv]
  have hden_ge : 1 ≤ (1 + 2 * s) ^ 2 * Real.sqrt (1 + 2 * s) := by
    have h1 : 1 ≤ (1 + 2 * s) ^ 2 := by nlinarith
    have h2 : 1 ≤ Real.sqrt (1 + 2 * s) := Real.one_le_sqrt.mpr (by linarith)
    nlinarith
  rw [hit2, abs_of_nonneg (div_nonneg (by positivity) (by linarith))]
  exact div_le_of_le_mul₀ (by linarith) (by positivity) (by nlinarith)

private lemma continuousAt_rk4Step_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {x₀ : E} {M : ℝ} (hM : 0 < M) (hf : ∀ u : E, ‖u‖ ≤ ‖x₀‖ + 1 → ‖f u‖ ≤ M) :
    ContinuousAt (fun h : ℝ ↦ rk4Step f h x₀) 0 := by
  rw [Metric.continuousAt_iff]
  intro η hη
  refine ⟨min (1 / M) (η / M), lt_min (div_pos zero_lt_one hM) (div_pos hη hM), fun h hh ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at hh
  have hhM1 : |h| * M ≤ 1 := ((lt_div_iff₀ hM).mp (hh.trans_le (min_le_left _ _))).le
  have hhMη : |h| * M < η := (lt_div_iff₀ hM).mp (hh.trans_le (min_le_right _ _))
  have hstage : ∀ (v : E) (s : ℝ), ‖v‖ ≤ M → |s| ≤ |h| → ‖x₀ + s • v‖ ≤ ‖x₀‖ + 1 :=
    fun v s hv hs ↦ (norm_add_le _ _).trans (by
      rw [norm_smul, Real.norm_eq_abs]
      have hmul : |s| * ‖v‖ ≤ |h| * M := mul_le_mul hs hv (norm_nonneg _) (abs_nonneg _)
      linarith)
  have hh2 : |h / 2| ≤ |h| := by
    rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
    linarith [abs_nonneg h]
  let k₁ := f x₀
  have hk₁ : ‖k₁‖ ≤ M := hf x₀ (by linarith)
  let k₂ := f (x₀ + (h / 2) • k₁)
  have hk₂ : ‖k₂‖ ≤ M := hf _ (hstage k₁ (h / 2) hk₁ hh2)
  let k₃ := f (x₀ + (h / 2) • k₂)
  have hk₃ : ‖k₃‖ ≤ M := hf _ (hstage k₂ (h / 2) hk₂ hh2)
  let k₄ := f (x₀ + h • k₃)
  have hk₄ : ‖k₄‖ ≤ M := hf _ (hstage k₃ h hk₃ le_rfl)
  rw [rk4Step_zero_step, dist_eq_norm, rk4Step_eq_explicit f h x₀, add_sub_cancel_left,
    norm_smul, Real.norm_eq_abs, abs_div, show |(6 : ℝ)| = 6 by norm_num]
  have hsum : ‖k₁ + (2 : ℝ) • k₂ + (2 : ℝ) • k₃ + k₄‖ ≤ 6 * M := by
    have h123 := norm_add_le (k₁ + (2 : ℝ) • k₂ + (2 : ℝ) • k₃) k₄
    have h12 := norm_add_le (k₁ + (2 : ℝ) • k₂) ((2 : ℝ) • k₃)
    have h1 := norm_add_le k₁ ((2 : ℝ) • k₂)
    have h2k₂ : ‖(2 : ℝ) • k₂‖ = 2 * ‖k₂‖ := by
      rw [norm_smul, Real.norm_eq_abs, show |(2 : ℝ)| = 2 by norm_num]
    have h2k₃ : ‖(2 : ℝ) • k₃‖ = 2 * ‖k₃‖ := by
      rw [norm_smul, Real.norm_eq_abs, show |(2 : ℝ)| = 2 by norm_num]
    linarith
  have hle : |h| / 6 * ‖k₁ + (2 : ℝ) • k₂ + (2 : ℝ) • k₃ + k₄‖ ≤ |h| * M :=
    (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring)
  exact hle.trans_lt hhMη

/-- Intended-domain non-vacuity and macro-step error bound for `wkbStepZeroEig` on the nonlinear
(`lam = 1 > 0`) forward benchmark solution `zeroEigBenchmarkSol eps 1`: although finite-time
backward blow-up at `t = -1 / 2` precludes a global solution on `ℝ`, the slow amplitudes satisfy
`ContDiffOn ℝ 2` and explicit second-derivative bounds `3 * √2 / 2` and `3 / 2` on `[0, dT]`, and
there exists an admissible fine step `0 < dt ≤ dT` satisfying the quantitative bound of
`wkbStepZeroEig_error_bound` with zero oracle hypotheses. -/
theorem wkbStepZeroEig_benchmark_nonvacuous {eps dT : ℝ} (heps : 0 < eps) (hdT : 0 < dT) :
    let a0 : ℝ → ℝ := fun s ↦ (Real.sqrt 2 / 2) / Real.sqrt (1 + 2 * s)
    let a1 : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) / Real.sqrt (1 + 2 * s)
    let a1_min : ℝ := (1 / 2 : ℝ) / Real.sqrt (1 + 2 * dT)
    let Ma0 : ℝ := 3 * Real.sqrt 2 / 2
    let Ma1 : ℝ := 3 / 2
    let δ_rk4 : ℝ := min (a1_min / 4) (a1_min * Real.pi / 8)
    IsForwardWeaklyNonlinearSol (zeroEigSystem 1) eps (zeroEigBenchmarkSol eps 1) ∧
      ¬ IsWeaklyNonlinearSol (zeroEigSystem 1) eps (zeroEigBenchmarkSol eps 1) ∧
      ContDiffOn ℝ 2 a0 (Set.Icc 0 dT) ∧
      ContDiffOn ℝ 2 a1 (Set.Icc 0 dT) ∧
      (∀ s ∈ Set.Icc 0 dT, |iteratedDerivWithin 2 a0 (Set.Icc 0 dT) s| ≤ Ma0) ∧
      (∀ s ∈ Set.Icc 0 dT, |iteratedDerivWithin 2 a1 (Set.Icc 0 dT) s| ≤ Ma1) ∧
      ∃ dt > 0, dt ≤ dT ∧
        let ampGain : ℝ := 1 + 6 * |dT - dt / 2| / dt
        let δ_phi : ℝ := Real.sqrt 2 * δ_rk4 / a1_min
        let err_a0 : ℝ := ampGain * δ_rk4 +
          ((5 / 2 : ℝ) * Ma0 * dt ^ 2 + (3 / 2 : ℝ) * Ma0 * dt * dT +
            (1 / 2 : ℝ) * Ma0 * dT ^ 2)
        let err_a1 : ℝ := ampGain * ((1 / Real.sqrt 2) * δ_rk4) +
          ((5 / 2 : ℝ) * Ma1 * dt ^ 2 + (3 / 2 : ℝ) * Ma1 * dt * dT +
            (1 / 2 : ℝ) * Ma1 * dT ^ 2)
        ‖(wkbStepZeroEig 1 eps dt dT 1 0 (zeroEigBenchmarkSol eps 1 0) 0 0).1 -
            zeroEigBenchmarkSol eps 1 dT‖ ≤
          err_a0 + Real.sqrt 2 * err_a1 + Real.sqrt 2 * |a1 dT| * (ampGain * δ_phi) := by
  intro a0 a1 a1_min Ma0 Ma1 δ_rk4
  let psi1 : ℝ → ℝ := fun _ ↦ 0
  let I : Set ℝ := Set.Icc 0 dT
  have hUI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hdT
  have hy_ansatz : ∀ t : ℝ, zeroEigBenchmarkSol eps 1 t = zeroEigAnsatz eps a0 a1 psi1 t :=
    fun t ↦ by
      rw [zeroEigBenchmarkSol_eq_ansatz]
      congr 1 <;> ext s <;> simp only [a0, a1, mul_one]
  have hy0_ne : zeroEigBenchmarkSol eps 1 0 ≠ 0 := by
    intro h0
    have hc : zeroEigBenchmarkSol eps 1 0 2 = 0 := by simp [h0]
    simp at hc
  have ha0_c2 : ContDiffOn ℝ 2 a0 I := fun s hs ↦
    (contDiffAt_and_iteratedDeriv2_inv_sqrt (c := Real.sqrt 2 / 2) (by positivity)
      hs.1).1.contDiffWithinAt
  have ha1_c2 : ContDiffOn ℝ 2 a1 I := fun s hs ↦
    (contDiffAt_and_iteratedDeriv2_inv_sqrt (c := 1 / 2) (by positivity)
      hs.1).1.contDiffWithinAt
  have hMa0_I : ∀ s ∈ I, |iteratedDerivWithin 2 a0 I s| ≤ Ma0 := fun s hs ↦ by
    obtain ⟨hcd, hb⟩ :=
      contDiffAt_and_iteratedDeriv2_inv_sqrt (c := Real.sqrt 2 / 2) (by positivity) hs.1
    rw [iteratedDerivWithin_eq_iteratedDeriv hUI hcd hs]
    exact hb.trans_eq (by dsimp only [Ma0]; ring)
  have hMa1_I : ∀ s ∈ I, |iteratedDerivWithin 2 a1 I s| ≤ Ma1 := fun s hs ↦ by
    obtain ⟨hcd, hb⟩ :=
      contDiffAt_and_iteratedDeriv2_inv_sqrt (c := 1 / 2) (by positivity) hs.1
    rw [iteratedDerivWithin_eq_iteratedDeriv hUI hcd hs]
    exact hb.trans_eq (by dsimp only [Ma1]; ring)
  have ha1_min_pos : 0 < a1_min :=
    div_pos (by positivity) (Real.sqrt_pos.mpr (by linarith))
  have ha1_lb_I : ∀ t ∈ I, a1_min ≤ a1 t := fun t ht ↦
    div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by linarith [ht.1]))
      (Real.sqrt_le_sqrt (by linarith [ht.2]))
  have hδ_pos : 0 < δ_rk4 :=
    lt_min (by positivity) (div_pos (mul_pos ha1_min_pos Real.pi_pos) (by positivity))
  have hsqrt2_gt_one : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have hsqrt2_lt_two : Real.sqrt 2 < 2 := (Real.sqrt_lt' zero_lt_two).mpr (by norm_num)
  have hδ_le1 : δ_rk4 ≤ a1_min / 4 := min_le_left _ _
  have hδ_le2 : δ_rk4 ≤ a1_min * Real.pi / 8 := min_le_right _ _
  have hδ_rk4_bound : 2 * δ_rk4 < Real.sqrt 2 * a1_min := by nlinarith
  have hδ_pi_half : 2 * Real.sqrt 2 * δ_rk4 / a1_min < Real.pi / 2 := by
    rw [div_lt_iff₀ ha1_min_pos]
    have hprod : 2 * Real.sqrt 2 * δ_rk4 < 4 * (a1_min * Real.pi / 8) := by
      nlinarith [Real.pi_pos]
    linarith
  let f := weaklyNonlinearField (zeroEigSystem 1) eps
  let x₀ := zeroEigBenchmarkSol eps 1 0
  let R : ℝ := ‖x₀‖ + 1
  let M : ℝ := (|eps|⁻¹ + 3 * |(1 : ℝ)| * R ^ 2) * R + 1
  have hM_pos : 0 < M := by positivity
  have hf_ball : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ ≤ ‖x₀‖ + 1 → ‖f u‖ ≤ M := fun u hu ↦ by
    have hR_nn : 0 ≤ R := by positivity
    have hlip := lipschitz_weaklyNonlinearField_zeroEigSystem 1 heps.ne' R hu
      (by simpa only [norm_zero] using hR_nn : ‖(0 : EuclideanSpace ℝ (Fin 3))‖ ≤ R)
    rw [weaklyNonlinearField_zeroEigSystem_zero, sub_zero, sub_zero] at hlip
    have hle : ‖f u‖ ≤ (|eps|⁻¹ + 3 * |(1 : ℝ)| * R ^ 2) * R :=
      hlip.trans (mul_le_mul_of_nonneg_left hu (by positivity))
    dsimp only [M]
    linarith
  let g : ℝ → EuclideanSpace ℝ (Fin 3) := fun h ↦ rk4Step f h x₀ - zeroEigBenchmarkSol eps 1 h
  have hg0 : g 0 = 0 := by simp [g, x₀]
  have hg_cont : ContinuousAt g 0 :=
    (continuousAt_rk4Step_zero hM_pos hf_ball).sub
      (hasDerivAt_zeroEigBenchmarkSol eps heps.ne' zero_le_one le_rfl).continuousAt
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.continuousAt_iff.mp hg_cont δ_rk4 hδ_pos
  let dt : ℝ := min (min dT (r / 2)) (eps * Real.pi / 4)
  have hdt_pos : 0 < dt :=
    lt_min (lt_min hdT (half_pos hr_pos)) (div_pos (mul_pos heps Real.pi_pos) (by positivity))
  have hdt_le_dT : dt ≤ dT := (min_le_left _ _).trans (min_le_left _ _)
  have hdt_lt_r : dt < r :=
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (half_lt_self hr_pos)
  have hdt_div_eps : dt / eps ≤ Real.pi / 4 :=
    (div_le_iff₀ heps).mpr (by linarith [min_le_right (min dT (r / 2)) (eps * Real.pi / 4)])
  have hdt_pi : dt / eps + 2 * Real.sqrt 2 * δ_rk4 / a1_min < Real.pi := by
    linarith [Real.pi_pos]
  have hmax_eq : 0 + max (((1 : ℕ) : ℝ) * dt) dT = dT := by
    rw [Nat.cast_one, one_mul, zero_add, max_eq_right hdt_le_dT]
  have hrk4 : ∀ j ≤ 1,
      ‖rk4Integrate f x₀ dt j - zeroEigAnsatz eps a0 a1 psi1 (shortTimeGrid 0 dt j)‖ ≤ δ_rk4 :=
    fun j hj ↦ by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
      · rw [rk4Integrate_zero, shortTimeGrid_zero, ← hy_ansatz 0]
        simpa [x₀] using hδ_pos.le
      · have hg_dt : rk4Integrate f x₀ dt 1 -
            zeroEigAnsatz eps a0 a1 psi1 (shortTimeGrid 0 dt 1) = g dt := by
          rw [rk4Integrate_succ, rk4Integrate_zero, shortTimeGrid_apply, Nat.cast_one, one_mul,
            zero_add, ← hy_ansatz dt]
        rw [hg_dt]
        have hdist_dt : dist dt 0 < r := by
          rwa [Real.dist_eq, sub_zero, abs_of_pos hdt_pos]
        have hlt := hr_ball hdist_dt
        rw [hg0, dist_zero_right] at hlt
        exact hlt.le
  have hphase_init :
      ((0 : ℕ) = 0 ∧
        |findWrappedAngle (zeroEigAnsatz eps a0 a1 psi1 0 0)
            (-(zeroEigAnsatz eps a0 a1 psi1 0 1))| +
          Real.sqrt 2 * δ_rk4 / a1_min < Real.pi) ∨
      ((0 : ℕ) ≠ 0 ∧ 0 ≤ (0 : ℝ) ∧ ∃ m : ℤ,
        |(0 : ℝ) - (0 + eps * psi1 0 + (m : ℝ) * (2 * Real.pi * eps))| ≤ 0) := by
    refine Or.inl ⟨rfl, ?_⟩
    have hr0 : 0 < Real.sqrt 2 * a1 0 := by dsimp only [a1]; positivity
    have hwrap0 :
        findWrappedAngle (zeroEigAnsatz eps a0 a1 psi1 0 0)
          (-(zeroEigAnsatz eps a0 a1 psi1 0 1)) = 0 := by
      rw [zeroEigAnsatz_zero, zeroEigAnsatz_one, neg_neg, zero_div,
        show psi1 0 = 0 from rfl, add_zero, findWrappedAngle_apply]
      exact Real.arctan2_mul_sin_cos hr0 ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩
    rw [hwrap0, abs_zero, zero_add]
    have hnn : 0 ≤ Real.sqrt 2 * δ_rk4 / a1_min := by positivity
    have htwo : 2 * (Real.sqrt 2 * δ_rk4 / a1_min) = 2 * Real.sqrt 2 * δ_rk4 / a1_min := by ring
    linarith [Real.pi_pos]
  refine ⟨isForwardWeaklyNonlinearSol_zeroEigBenchmarkSol eps heps.ne' zero_lt_one,
    not_isWeaklyNonlinearSol_of_pos_of_ne_zero zero_lt_one hy0_ne,
    ha0_c2, ha1_c2, hMa0_I, hMa1_I, dt, hdt_pos, hdt_le_dT, ?_⟩
  have hbound := wkbStepZeroEig_error_bound (lam := 1) (δ_prev := 0) (stepIdx := 0) (K := 1)
    (t₀ := 0) (x₀ := x₀) (phiPrev := 0) heps hdt_pos Nat.one_pos hdT.le ha1_min_pos
    hδ_rk4_bound hdt_pi (by rwa [hmax_eq]) (by rwa [hmax_eq]) (fun _ ↦ rfl)
    (by rwa [hmax_eq]) (by rwa [hmax_eq]) (by rwa [hmax_eq]) hrk4 hphase_init
  simpa only [Nat.cast_one, one_mul, zero_add, ↓reduceIte, ← hy_ansatz dT, x₀] using hbound

end ZeroEigTimeStepping

attribute [nolint defsWithUnderscore]
  wkbIntegrateZeroEig wkbPolarMacroStepZeroEig wkbStepZeroEig

end Papers.arxiv_2606_13807
