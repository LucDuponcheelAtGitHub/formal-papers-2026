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
public import Papers.arxiv_2606_13807.MollifierSmoothing
public import Papers.arxiv_2606_13807.VanDerPolAsymptotics

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Algorithm 2: Kernel-Smoothed Polar WKB Time-Stepping for the van der Pol Oscillator

This module formalizes Algorithm 2 of Rosemeier and Klein (`arXiv:2606.13807`) for the
two-dimensional van der Pol oscillator, under standard Lean axioms:

* `vdpSmoothArray`, `discreteKernelMass`, `wkbPolarMacroStepVdp`, `wkbStepVdp`,
  `wkbIntegrateVdp`: discrete kernel-weighted smoothing of extracted polar amplitudes and
  $2\pi$-unwrapped phases, affine least-squares regression over the interior averaged grid, and
  polar WKB extrapolation to `t₀ + dT`.
* `vdpSmoothArray_eq_discreteSmoothData`, `vdpSmoothArray_eq_weighted_trapezoid`,
  `vdpSmoothArray_affine`: equivalence between the discrete summation array and continuous
  mollifier quadrature on uniform grids, plus exact affine symmetry action.
* `wkbSmoothedFit_oscillatory_error_le`: multiscale smoothing-and-fitting error bound combining
  quadratic mollifier attenuation on oscillatory modes with linear least-squares extrapolation
  estimates.
* `norm_vdpAnsatz_sub_le`, `norm_vdpAnsatz_twoScale_floor_le`,
  `lipschitz_weaklyNonlinearField_vdpSystem`, `wkbStepVdp_error_bound`,
  `wkbStepVdp_error_bound_nonvacuous`: Cartesian $O(\varepsilon)$ accuracy floor, ball-restricted
  Lipschitz bound, full macro-step error theorem, and concrete discrete-grid instantiation.

## Source correspondence

* Section 4.5 (`Algorithm 2`): `vdpSmoothArray`, `wkbPolarMacroStepVdp`, `wkbStepVdp`,
  `wkbIntegrateVdp`, `wkbSmoothedFit_oscillatory_error_le`, `wkbStepVdp_error_bound`,
  `wkbStepVdp_error_bound_nonvacuous`.

## Formalization Notes

`wkbPolarMacroStepVdp`, `wkbStepVdp`, and `wkbIntegrateVdp` parameterize the smoothing window width
`eta > 0` generally (covering both Algorithm 2 line 706's `4 * π * eps` and the fixed-width
regimes in Section 5.2, `main.tex` lines 950, 955, 960).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2606_13807

section VdpTimeStepping

/-- Discrete kernel-weighted trapezoidal smoothing array over `Fin (K_smooth + 1)`
(`Algorithm 2`). -/
@[expose]
def vdpSmoothArray (eta dt : ℝ) (K_smooth : ℕ) (arr : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ i : Fin (K_smooth + 1), scaledRho eta dt i * arr (m + i) * dt

/-- Definitional equation for `vdpSmoothArray`. -/
theorem vdpSmoothArray_def (eta dt : ℝ) (K_smooth : ℕ) (arr : ℕ → ℝ) (m : ℕ) :
    vdpSmoothArray eta dt K_smooth arr m =
      ∑ i : Fin (K_smooth + 1), scaledRho eta dt i * arr (m + i) * dt := rfl

/-- Pointwise evaluation of `vdpSmoothArray`. -/
@[simp, grind =]
theorem vdpSmoothArray_apply (eta dt : ℝ) (K_smooth : ℕ) (arr : ℕ → ℝ) (m : ℕ) :
    vdpSmoothArray eta dt K_smooth arr m =
      ∑ i : Fin (K_smooth + 1), scaledRho eta dt i * arr (m + i) * dt := rfl

/-- Bridge theorem identifying `vdpSmoothArray` on a uniform grid `shortTimeGrid t₀ dt` with
`discreteSmoothData eta dt K_smooth` at the centered node `shortTimeGrid t₀ dt (idx0 + m)`
whenever `K_smooth = 2 * idx0` and `eta = (K_smooth : ℝ) * dt`. -/
theorem vdpSmoothArray_eq_discreteSmoothData {eta dt t₀ : ℝ} {K_smooth idx0 : ℕ}
    (hK : K_smooth = 2 * idx0) (heta : eta = (K_smooth : ℝ) * dt) (f : ℝ → ℝ) (m : ℕ) :
    vdpSmoothArray eta dt K_smooth (fun j ↦ f (shortTimeGrid t₀ dt j)) m =
      discreteSmoothData eta dt K_smooth f (shortTimeGrid t₀ dt (idx0 + m)) := by
  rw [vdpSmoothArray_apply, discreteSmoothData_eq_sum_scaledRho,
    Fin.sum_univ_eq_sum_range
      (fun i : ℕ ↦ scaledRho eta dt i * f (shortTimeGrid t₀ dt (m + i)) * dt) (K_smooth + 1)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have harg : shortTimeGrid t₀ dt (m + i) =
      shortTimeGrid t₀ dt (idx0 + m) + discreteSmoothGrid eta dt i := by
    rw [shortTimeGrid_apply, discreteSmoothGrid_apply, shortTimeGrid_apply, heta, hK]
    push_cast
    ring
  rw [harg]

/-- Equivalence between `vdpSmoothArray` and the explicit endpoint-weighted composite trapezoidal
sum when `eta ≠ 0` and `eta = (K_smooth : ℝ) * dt` (since `scaledRho` vanishes at endpoints). -/
theorem vdpSmoothArray_eq_weighted_trapezoid {eta dt : ℝ} {K_smooth : ℕ}
    (heta_ne : eta ≠ 0) (heta : eta = (K_smooth : ℝ) * dt) (arr : ℕ → ℝ) (m : ℕ) :
    vdpSmoothArray eta dt K_smooth arr m =
      ∑ i : Fin (K_smooth + 1),
        (if i.1 = 0 ∨ i.1 = K_smooth then (1 / 2 : ℝ) else 1) *
          scaledRho eta dt i * arr (m + i) * dt := by
  rw [vdpSmoothArray_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hi
  · rcases hi with hi0 | hiK
    · have h0 : scaledRho eta dt i = 0 := by
        rw [hi0]
        exact scaledRho_zero_boundary heta_ne dt
      rw [h0, zero_mul, zero_mul, mul_zero, zero_mul, zero_mul]
    · have hK : scaledRho eta dt i = 0 := by
        rw [hiK]
        exact scaledRho_end_boundary heta_ne heta
      rw [hK, zero_mul, zero_mul, mul_zero, zero_mul, zero_mul]
  · ring

/-- Discrete kernel quadrature mass `∑ i, scaledRho eta dt i * dt` (`≈ 1` up to `O(dt^2)`). -/
@[expose]
def discreteKernelMass (eta dt : ℝ) (K_smooth : ℕ) : ℝ :=
  ∑ i : Fin (K_smooth + 1), scaledRho eta dt i * dt

/-- Definitional equation for `discreteKernelMass`. -/
theorem discreteKernelMass_def (eta dt : ℝ) (K_smooth : ℕ) :
    discreteKernelMass eta dt K_smooth =
      ∑ i : Fin (K_smooth + 1), scaledRho eta dt i * dt := rfl

/-- Nonnegativity of `discreteKernelMass` for `0 < eta` and `0 ≤ dt`. -/
theorem discreteKernelMass_nonneg {eta dt : ℝ} (heta : 0 < eta) (hdt : 0 ≤ dt) (K_smooth : ℕ) :
    0 ≤ discreteKernelMass eta dt K_smooth := by
  rw [discreteKernelMass_def]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (scaledRho_nonneg heta dt i) hdt

/-- Strict positivity of `discreteKernelMass` when `0 < eta`, `0 < dt`,
`K_smooth = 2 * idx0`, and `eta = K_smooth * dt`. -/
theorem discreteKernelMass_pos {eta dt : ℝ} {K_smooth idx0 : ℕ}
    (heta_pos : 0 < eta) (hdt : 0 < dt)
    (hK : K_smooth = 2 * idx0) (heta : eta = (K_smooth : ℝ) * dt) :
    0 < discreteKernelMass eta dt K_smooth := by
  have hidx : 0 < idx0 := by
    by_contra! h
    have hi0 : idx0 = 0 := by omega
    rw [hK, hi0, mul_zero, Nat.cast_zero, zero_mul] at heta
    linarith
  rw [discreteKernelMass_def]
  have hmid_lt : idx0 < K_smooth + 1 := by omega
  let imid : Fin (K_smooth + 1) := ⟨idx0, hmid_lt⟩
  have hle : scaledRho eta dt imid * dt ≤ ∑ i : Fin (K_smooth + 1), scaledRho eta dt i * dt :=
    Finset.single_le_sum (f := fun i : Fin (K_smooth + 1) ↦ scaledRho eta dt i * dt)
      (fun i _ ↦ mul_nonneg (scaledRho_nonneg heta_pos dt i) hdt.le)
      (Finset.mem_univ imid)
  have hmid_pos : 0 < scaledRho eta dt imid := by
    rw [scaledRho_apply]
    refine mul_pos (inv_pos.mpr heta_pos) (wkbKernel_pos_of_abs_lt ?_)
    have harg : discreteSmoothGrid eta dt imid / eta = 0 := by
      rw [discreteSmoothGrid_apply]
      dsimp only [imid]
      rw [heta, hK]
      push_cast
      ring
    rw [harg, abs_zero]
    norm_num
  exact lt_of_lt_of_le (mul_pos hmid_pos hdt) hle

/-- Exact symmetry action of `vdpSmoothArray` on affine signals `t ↦ c₀ + c₁ t`:
when `K_smooth = 2 * idx0` and `eta = K_smooth * dt`, the discrete convolution scales
`c₀ + c₁ * shortTimeGrid t₀ dt (idx0 + m)` by `discreteKernelMass eta dt K_smooth`. -/
theorem vdpSmoothArray_affine {eta dt t₀ : ℝ} {K_smooth idx0 : ℕ}
    (heta_ne : eta ≠ 0) (hK : K_smooth = 2 * idx0) (heta : eta = (K_smooth : ℝ) * dt)
    (c₀ c₁ : ℝ) (m : ℕ) :
    vdpSmoothArray eta dt K_smooth (fun j ↦ c₀ + c₁ * shortTimeGrid t₀ dt j) m =
      discreteKernelMass eta dt K_smooth * (c₀ + c₁ * shortTimeGrid t₀ dt (idx0 + m)) := by
  let tm : ℝ := shortTimeGrid t₀ dt (idx0 + m)
  have hsymm : ∑ i : Fin (K_smooth + 1), scaledRho eta dt i * ((i : ℝ) - (idx0 : ℝ)) = 0 := by
    let σ : Fin (K_smooth + 1) ≃ Fin (K_smooth + 1) := Fin.revPerm
    have hrev : ∑ i : Fin (K_smooth + 1), scaledRho eta dt (σ i) * ((σ i : ℕ) - (idx0 : ℝ)) =
        ∑ i : Fin (K_smooth + 1), scaledRho eta dt i * ((i : ℝ) - (idx0 : ℝ)) :=
      Fintype.sum_equiv σ _ _ fun _ ↦ rfl
    let n : ℝ := (K_smooth : ℝ)
    have hn : n = 2 * (idx0 : ℝ) := by
      dsimp only [n]
      rw [hK]
      push_cast
      ring
    have hneg : ∀ i : Fin (K_smooth + 1),
        scaledRho eta dt (σ i) * ((σ i : ℕ) - (idx0 : ℝ)) =
          -(scaledRho eta dt i * ((i : ℝ) - (idx0 : ℝ))) := fun i ↦ by
      have hi_le : i.1 ≤ K_smooth := Nat.le_of_lt_succ i.2
      have hi_rev : ((σ i : Fin (K_smooth + 1)) : ℕ) = K_smooth - i.1 := by
        change i.rev.1 = K_smooth - i.1
        rw [Fin.val_rev]
        omega
      have hx_rev : (((σ i : Fin (K_smooth + 1)) : ℕ) : ℝ) = n - (i : ℝ) := by
        rw [hi_rev, Nat.cast_sub hi_le]
      have hrho_symm : scaledRho eta dt (σ i) = scaledRho eta dt i := by
        rw [scaledRho_apply, scaledRho_apply]
        congr 1
        have harg : discreteSmoothGrid eta dt (σ i).1 / eta =
            -(discreteSmoothGrid eta dt i.1 / eta) := by
          rw [discreteSmoothGrid_apply, discreteSmoothGrid_apply, hx_rev, heta]
          change (-(n * dt / 2) + (n - (i : ℝ)) * dt) / (n * dt) =
            -((-(n * dt / 2) + (i : ℝ) * dt) / (n * dt))
          have hn_ne : n * dt ≠ 0 := heta ▸ heta_ne
          field_simp [hn_ne]
          ring
        rw [harg, wkbKernel_even]
      have hdiff_rev : (((σ i : Fin (K_smooth + 1)) : ℕ) : ℝ) - (idx0 : ℝ) =
          -((i : ℝ) - (idx0 : ℝ)) := by
        rw [hx_rev, hn]
        ring
      rw [hrho_symm, hdiff_rev, mul_neg]
    simp_rw [hneg, Finset.sum_neg_distrib] at hrev
    linarith
  have hsplit : vdpSmoothArray eta dt K_smooth (fun j ↦ c₀ + c₁ * shortTimeGrid t₀ dt j) m =
      (c₀ + c₁ * tm) * discreteKernelMass eta dt K_smooth +
        c₁ * dt ^ 2 * ∑ i : Fin (K_smooth + 1), scaledRho eta dt i * ((i : ℝ) - (idx0 : ℝ)) := by
    rw [vdpSmoothArray_apply, discreteKernelMass_def, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [tm]
    rw [shortTimeGrid_apply, shortTimeGrid_apply]
    push_cast
    ring
  rw [hsplit, hsymm, mul_zero, add_zero, mul_comm]

/-- One smoothed polar macro-step of `Algorithm 2` for two-dimensional oscillatory systems:
extracts amplitude and $2\pi$-unwrapped phase on the fine grid, smooths both sequences with
`vdpSmoothArray eta dt K_smooth`, fits affine models over `M_av` smoothed nodes, and extrapolates
to `t₀ + dT`. -/
@[expose]
def wkbPolarMacroStepVdp (traj : ℕ → EuclideanSpace ℝ (Fin 2)) (stepIdx : ℕ)
    (phiPrev t₀ dt eta : ℝ) (K_smooth idx0 M_av : ℕ) (eps dT : ℝ) :
    EuclideanSpace ℝ (Fin 2) × ℝ :=
  let aShort : ℕ → ℝ := fun j ↦ findAmplitude (traj j 0) (traj j 1)
  let phiRaw : ℕ → ℝ := findPhi (fun j ↦ traj j 0) (fun j ↦ -(traj j 1)) eps
  let phiAdj : ℕ → ℝ := fun j ↦ if stepIdx = 0 then phiRaw j else phiRaw j - phiRaw 0 + phiPrev
  let avGrid : Fin M_av → ℝ := fun m ↦ shortTimeGrid t₀ dt (idx0 + m)
  let avA : Fin M_av → ℝ := fun m ↦ vdpSmoothArray eta dt K_smooth aShort m.1
  let avPhi : Fin M_av → ℝ := fun m ↦ vdpSmoothArray eta dt K_smooth phiAdj m.1
  let aSlope := linearFitSlope avGrid avA
  let aIntercept := linearFitIntercept avGrid avA
  let phiSlope := linearFitSlope avGrid avPhi
  let phiIntercept := linearFitIntercept avGrid avPhi
  (extrapolateVdp aIntercept aSlope phiIntercept phiSlope eps (t₀ + dT),
    phiIntercept + phiSlope * (t₀ + dT))

/-- Definitional equation for `wkbPolarMacroStepVdp`. -/
theorem wkbPolarMacroStepVdp_def (traj : ℕ → EuclideanSpace ℝ (Fin 2)) (stepIdx : ℕ)
    (phiPrev t₀ dt eta : ℝ) (K_smooth idx0 M_av : ℕ) (eps dT : ℝ) :
    wkbPolarMacroStepVdp traj stepIdx phiPrev t₀ dt eta K_smooth idx0 M_av eps dT =
      (let aShort : ℕ → ℝ := fun j ↦ findAmplitude (traj j 0) (traj j 1)
       let phiRaw : ℕ → ℝ := findPhi (fun j ↦ traj j 0) (fun j ↦ -(traj j 1)) eps
       let phiAdj : ℕ → ℝ := fun j ↦ if stepIdx = 0 then phiRaw j else phiRaw j - phiRaw 0 + phiPrev
       let avGrid : Fin M_av → ℝ := fun m ↦ shortTimeGrid t₀ dt (idx0 + m)
       let avA : Fin M_av → ℝ := fun m ↦ vdpSmoothArray eta dt K_smooth aShort m.1
       let avPhi : Fin M_av → ℝ := fun m ↦ vdpSmoothArray eta dt K_smooth phiAdj m.1
       let aSlope := linearFitSlope avGrid avA
       let aIntercept := linearFitIntercept avGrid avA
       let phiSlope := linearFitSlope avGrid avPhi
       let phiIntercept := linearFitIntercept avGrid avPhi
       (extrapolateVdp aIntercept aSlope phiIntercept phiSlope eps (t₀ + dT),
         phiIntercept + phiSlope * (t₀ + dT))) := rfl

/-- Full single WKB macro-step of `Algorithm 2` for `vdpSystem`. -/
@[expose]
def wkbStepVdp (eps dt eta dT : ℝ) (K_smooth idx0 M_av stepIdx : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (phiPrev t₀ : ℝ) : EuclideanSpace ℝ (Fin 2) × ℝ :=
  let traj := rk4Integrate (weaklyNonlinearField vdpSystem eps) x₀ dt
  wkbPolarMacroStepVdp traj stepIdx phiPrev t₀ dt eta K_smooth idx0 M_av eps dT

/-- Definitional equation for `wkbStepVdp`. -/
theorem wkbStepVdp_def (eps dt eta dT : ℝ) (K_smooth idx0 M_av stepIdx : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (phiPrev t₀ : ℝ) :
    wkbStepVdp eps dt eta dT K_smooth idx0 M_av stepIdx x₀ phiPrev t₀ =
      wkbPolarMacroStepVdp (rk4Integrate (weaklyNonlinearField vdpSystem eps) x₀ dt)
        stepIdx phiPrev t₀ dt eta K_smooth idx0 M_av eps dT := rfl

/-- Evaluation of `wkbStepVdp`. -/
@[simp, grind =]
theorem wkbStepVdp_apply (eps dt eta dT : ℝ) (K_smooth idx0 M_av stepIdx : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (phiPrev t₀ : ℝ) :
    wkbStepVdp eps dt eta dT K_smooth idx0 M_av stepIdx x₀ phiPrev t₀ =
      wkbPolarMacroStepVdp (rk4Integrate (weaklyNonlinearField vdpSystem eps) x₀ dt)
        stepIdx phiPrev t₀ dt eta K_smooth idx0 M_av eps dT := rfl

/-- Iterated `N`-step WKB time-stepping loop of `Algorithm 2` starting from `(x₀, Tmin)`. -/
@[expose]
def wkbIntegrateVdp (eps dt eta dT Tmin : ℝ) (K_smooth idx0 M_av : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) : ℕ → EuclideanSpace ℝ (Fin 2) × ℝ
  | 0 => (x₀, 0)
  | n + 1 =>
      let prev := wkbIntegrateVdp eps dt eta dT Tmin K_smooth idx0 M_av x₀ n
      wkbStepVdp eps dt eta dT K_smooth idx0 M_av n prev.1 prev.2 (Tmin + (n : ℝ) * dT)

/-- Base value of `wkbIntegrateVdp`. -/
@[simp, grind =]
theorem wkbIntegrateVdp_zero (eps dt eta dT Tmin : ℝ) (K_smooth idx0 M_av : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) :
    wkbIntegrateVdp eps dt eta dT Tmin K_smooth idx0 M_av x₀ 0 = (x₀, 0) := rfl

/-- Recursive step of `wkbIntegrateVdp`. -/
@[simp, grind =]
theorem wkbIntegrateVdp_succ (eps dt eta dT Tmin : ℝ) (K_smooth idx0 M_av : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (n : ℕ) :
    wkbIntegrateVdp eps dt eta dT Tmin K_smooth idx0 M_av x₀ (n + 1) =
      let prev := wkbIntegrateVdp eps dt eta dT Tmin K_smooth idx0 M_av x₀ n
      wkbStepVdp eps dt eta dT K_smooth idx0 M_av n prev.1 prev.2 (Tmin + (n : ℝ) * dT) := rfl

/-- Quantitative multiscale smoothing-and-fitting error theorem: combines `abs_smoothData_cos_le`,
`abs_smoothData_sin_le`, `abs_smoothData_sub_discreteSmoothData_le`, and
`abs_linearFit_extrapolate_sub_euler_le_of_contDiff` to bound the extrapolated error on signals
combining a $C^2$ slow component with two oscillatory modes and a bounded remainder. -/
theorem wkbSmoothedFit_oscillatory_error_le {f f_slow r : ℝ → ℝ}
    {t₀ dt eta L t_next c₁ s₁ ω₁ c₂ s₂ ω₂ M_slow M_quad δ_rem : ℝ}
    {K_smooth idx0 K_av : ℕ}
    (hK_av : 0 < K_av) (hdt : 0 < dt) (heta_pos : 0 < eta)
    (hK_smooth : K_smooth = 2 * idx0) (heta_eq : eta = (K_smooth : ℝ) * dt)
    (hwin : ((idx0 + K_av : ℕ) : ℝ) * dt ≤ L)
    (hω₁ : ω₁ ≠ 0) (hω₂ : ω₂ ≠ 0)
    (hf_decomp : ∀ x : ℝ,
      f x = f_slow x + c₁ * Real.cos (ω₁ * x) + s₁ * Real.sin (ω₁ * x) +
        c₂ * Real.cos (ω₂ * x) + s₂ * Real.sin (ω₂ * x) + r x)
    (hf_slow : ContDiff ℝ 2 f_slow)
    (hMslow : ∀ s ∈ Set.Icc (t₀ - eta / 2) (t₀ + L + eta / 2),
      |iteratedDeriv 2 f_slow s| ≤ M_slow)
    (hr_bound : ∀ x ∈ Set.Icc (t₀ - eta / 2) (t₀ + L + eta / 2), |r x| ≤ δ_rem)
    (hr_int : IntervalIntegrable r MeasureTheory.volume (t₀ - eta / 2) (t₀ + L + eta / 2))
    (hquad : ∀ m : Fin (K_av + 1),
      let tm := shortTimeGrid t₀ dt (idx0 + m)
      ∃ f' f'' : ℝ → ℝ,
        (∀ s ∈ Set.Icc (-(eta / 2)) (eta / 2),
          HasDerivAt (fun x ↦ eta⁻¹ * wkbKernel (x / eta) * f (tm + x)) (f' s) s) ∧
        (∀ s ∈ Set.Icc (-(eta / 2)) (eta / 2), HasDerivAt f' (f'' s) s) ∧
        IntervalIntegrable f'' MeasureTheory.volume (-(eta / 2)) (eta / 2) ∧
        (∀ s ∈ Set.Icc (-(eta / 2)) (eta / 2), |f'' s| ≤ M_quad)) :
    let avGrid : Fin (K_av + 1) → ℝ := fun m ↦ shortTimeGrid t₀ dt (idx0 + m)
    let avF : Fin (K_av + 1) → ℝ :=
      fun m ↦ vdpSmoothArray eta dt K_smooth (fun j ↦ f (shortTimeGrid t₀ dt j)) m.1
    let t_av : ℝ := t₀ + (idx0 : ℝ) * dt
    let L_av : ℝ := (K_av : ℝ) * dt
    let gain : ℝ := 1 + 6 * |t_next - (t_av + L_av / 2)| / L_av
    let δ_smooth : ℝ :=
      M_quad * eta * dt ^ 2 / 12 + M_slow * eta ^ 2 / 8 +
        wkbKernelSecondDerivL1 *
          ((|c₁| + |s₁|) * (ω₁ * eta)⁻¹ ^ 2 + (|c₂| + |s₂|) * (ω₂ * eta)⁻¹ ^ 2) + δ_rem
    |(linearFitIntercept avGrid avF + linearFitSlope avGrid avF * t_next) -
        (f_slow t₀ + (t_next - t₀) * deriv f_slow t₀)| ≤
      gain * δ_smooth +
        ((5 / 2 : ℝ) * M_slow * L ^ 2 + (3 / 2 : ℝ) * M_slow * L * |t_next - t₀|) := by
  intro avGrid avF t_av L_av gain δ_smooth
  have hL_pos : 0 < L := by
    have hK_pos : (0 : ℝ) < ((idx0 + K_av : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    exact lt_of_lt_of_le (mul_pos hK_pos hdt) hwin
  have havGrid_eq : avGrid = fun m : Fin (K_av + 1) ↦ shortTimeGrid t_av dt m := by
    ext m
    dsimp only [avGrid, t_av]
    rw [shortTimeGrid_apply, shortTimeGrid_apply]
    push_cast
    ring
  have hvar : 0 < linearFitVariance avGrid := by
    rw [havGrid_eq]
    exact linearFitVariance_shortTimeGrid_pos hK_av hdt.ne'
  have hav_mem : ∀ m : Fin (K_av + 1), avGrid m ∈ shortWindowIcc t₀ L := fun m ↦ by
    refine shortTimeGrid_mem_shortWindowIcc hdt.le ?_
    have hm_le : ((idx0 + m : ℕ) : ℝ) ≤ ((idx0 + K_av : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_le_add_left (Nat.le_of_lt_succ m.2) idx0
    exact (mul_le_mul_of_nonneg_right hm_le hdt.le).trans hwin
  have hpoint : ∀ m : Fin (K_av + 1), |avF m - f_slow (avGrid m)| ≤ δ_smooth := fun m ↦ by
    let tm : ℝ := avGrid m
    have htm_mem : tm ∈ Set.Icc t₀ (t₀ + L) := hav_mem m
    have hsub_Icc : Set.Icc (tm - eta / 2) (tm + eta / 2) ⊆
        Set.Icc (t₀ - eta / 2) (t₀ + L + eta / 2) := fun x hx ↦
      ⟨by linarith [htm_mem.1, hx.1], by linarith [htm_mem.2, hx.2]⟩
    have havF_eq : avF m = discreteSmoothData eta dt K_smooth f tm :=
      vdpSmoothArray_eq_discreteSmoothData hK_smooth heta_eq f m.1
    obtain ⟨f', f'', hf', hf'', hf''_int, hMquad⟩ := hquad m
    have hK_ne : K_smooth ≠ 0 := by
      rintro rfl
      simp [heta_eq] at heta_pos
    have hquad_err := abs_smoothData_sub_discreteSmoothData_le heta_pos hK_ne heta_eq
      hf' hf'' hf''_int hMquad
    have hint_slow : IntervalIntegrable f_slow MeasureTheory.volume (tm - eta / 2) (tm + eta / 2) :=
      (hf_slow.continuous).intervalIntegrable _ _
    have hint_c1 : IntervalIntegrable (fun x ↦ Real.cos (ω₁ * x)) MeasureTheory.volume
        (tm - eta / 2) (tm + eta / 2) :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
    have hint_s1 : IntervalIntegrable (fun x ↦ Real.sin (ω₁ * x)) MeasureTheory.volume
        (tm - eta / 2) (tm + eta / 2) :=
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
    have hint_c2 : IntervalIntegrable (fun x ↦ Real.cos (ω₂ * x)) MeasureTheory.volume
        (tm - eta / 2) (tm + eta / 2) :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
    have hint_s2 : IntervalIntegrable (fun x ↦ Real.sin (ω₂ * x)) MeasureTheory.volume
        (tm - eta / 2) (tm + eta / 2) :=
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
    have hint_r : IntervalIntegrable r MeasureTheory.volume (tm - eta / 2) (tm + eta / 2) := by
      have hsub_uIcc : Set.uIcc (tm - eta / 2) (tm + eta / 2) ⊆
          Set.uIcc (t₀ - eta / 2) (t₀ + L + eta / 2) := by
        rw [Set.uIcc_of_le (by linarith : tm - eta / 2 ≤ tm + eta / 2),
          Set.uIcc_of_le (by linarith : t₀ - eta / 2 ≤ t₀ + L + eta / 2)]
        exact hsub_Icc
      exact hr_int.mono_set hsub_uIcc
    have hfun_eq : f = fun x ↦ f_slow x + c₁ * Real.cos (ω₁ * x) + s₁ * Real.sin (ω₁ * x) +
        c₂ * Real.cos (ω₂ * x) + s₂ * Real.sin (ω₂ * x) + r x := funext hf_decomp
    have hlin_smooth :
        smoothData eta f tm =
          smoothData eta f_slow tm +
          c₁ * smoothData eta (fun x ↦ Real.cos (ω₁ * x)) tm +
          s₁ * smoothData eta (fun x ↦ Real.sin (ω₁ * x)) tm +
          c₂ * smoothData eta (fun x ↦ Real.cos (ω₂ * x)) tm +
          s₂ * smoothData eta (fun x ↦ Real.sin (ω₂ * x)) tm +
          smoothData eta r tm := by
      rw [hfun_eq,
        smoothData_add eta
          ((((hint_slow.add (hint_c1.const_mul c₁)).add (hint_s1.const_mul s₁)).add
            (hint_c2.const_mul c₂)).add (hint_s2.const_mul s₂))
          hint_r,
        smoothData_add eta
          (((hint_slow.add (hint_c1.const_mul c₁)).add (hint_s1.const_mul s₁)).add
            (hint_c2.const_mul c₂))
          (hint_s2.const_mul s₂),
        smoothData_add eta
          ((hint_slow.add (hint_c1.const_mul c₁)).add (hint_s1.const_mul s₁))
          (hint_c2.const_mul c₂),
        smoothData_add eta (hint_slow.add (hint_c1.const_mul c₁)) (hint_s1.const_mul s₁),
        smoothData_add eta hint_slow (hint_c1.const_mul c₁),
        smoothData_smul eta c₁ _, smoothData_smul eta s₁ _,
        smoothData_smul eta c₂ _, smoothData_smul eta s₂ _]
    have hslow_err : |smoothData eta f_slow tm - f_slow tm| ≤ M_slow * eta ^ 2 / 8 := by
      have hU : UniqueDiffOn ℝ (Set.Icc (tm - eta / 2) (tm + eta / 2)) :=
        uniqueDiffOn_Icc (by linarith)
      have htm_mid : tm ∈ Set.Icc (tm - eta / 2) (tm + eta / 2) :=
        ⟨by linarith, by linarith⟩
      have hf1 : iteratedDerivWithin 1 f_slow (Set.Icc (tm - eta / 2) (tm + eta / 2)) tm =
          deriv f_slow tm := by
        rw [iteratedDerivWithin_one]
        exact ((hf_slow.differentiable (by norm_num)).differentiableAt).derivWithin
          (hU tm htm_mid)
      have h_taylor : ∀ x ∈ Set.Icc (tm - eta / 2) (tm + eta / 2),
          |f_slow x - ((f_slow tm - deriv f_slow tm * tm) + deriv f_slow tm * x)| ≤
            M_slow * eta ^ 2 / 8 := by
        intro x hx
        have ht := abs_sub_taylor_at_le (by linarith : tm - eta / 2 < tm + eta / 2)
          hf_slow.contDiffOn
          (fun s hs ↦ by
            rw [iteratedDerivWithin_eq_iteratedDeriv hU hf_slow.contDiffAt hs]
            exact hMslow s (hsub_Icc hs))
          htm_mid hx
        rw [hf1] at ht
        have hx_abs : |x - tm| ≤ eta / 2 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
        have hM_nn : 0 ≤ M_slow := (abs_nonneg _).trans (hMslow tm (hsub_Icc htm_mid))
        have hsq : |x - tm| ^ 2 ≤ (eta / 2) ^ 2 :=
          sq_le_sq' (by linarith [abs_nonneg (x - tm)]) hx_abs
        calc
          |f_slow x - ((f_slow tm - deriv f_slow tm * tm) + deriv f_slow tm * x)|
              = |f_slow x - (f_slow tm + (x - tm) * deriv f_slow tm)| := by ring_nf
          _ ≤ M_slow * (x - tm) ^ 2 / 2 := ht
          _ = M_slow * |x - tm| ^ 2 / 2 := by rw [sq_abs]
          _ ≤ M_slow * (eta / 2) ^ 2 / 2 := by gcongr
          _ = M_slow * eta ^ 2 / 8 := by ring
      simpa [show (f_slow tm - deriv f_slow tm * tm) + deriv f_slow tm * tm = f_slow tm by ring]
        using abs_smoothData_sub_affine_le heta_pos
          (f_slow tm - deriv f_slow tm * tm) (deriv f_slow tm) tm hint_slow h_taylor
    have hc1_err := abs_smoothData_cos_le heta_pos hω₁ tm
    have hs1_err := abs_smoothData_sin_le heta_pos hω₁ tm
    have hc2_err := abs_smoothData_cos_le heta_pos hω₂ tm
    have hs2_err := abs_smoothData_sin_le heta_pos hω₂ tm
    have hr_err : |smoothData eta r tm| ≤ δ_rem := by
      have hr_sub : ∀ x ∈ Set.Icc (tm - eta / 2) (tm + eta / 2), |r x - 0| ≤ δ_rem :=
        fun x hx ↦ by simpa using hr_bound x (hsub_Icc hx)
      have h0 : smoothData eta (fun _ ↦ (0 : ℝ)) tm = 0 := by
        rw [smoothData_const heta_pos]
      simpa [h0] using abs_smoothData_sub_le heta_pos hint_r
        (continuous_const.intervalIntegrable _ _) hr_sub
    have hsmooth_tot : |smoothData eta f tm - f_slow tm| ≤
        M_slow * eta ^ 2 / 8 +
          wkbKernelSecondDerivL1 *
            ((|c₁| + |s₁|) * (ω₁ * eta)⁻¹ ^ 2 + (|c₂| + |s₂|) * (ω₂ * eta)⁻¹ ^ 2) + δ_rem := by
      have hdiff_eq : smoothData eta f tm - f_slow tm =
          (smoothData eta f_slow tm - f_slow tm) +
          c₁ * smoothData eta (fun x ↦ Real.cos (ω₁ * x)) tm +
          s₁ * smoothData eta (fun x ↦ Real.sin (ω₁ * x)) tm +
          c₂ * smoothData eta (fun x ↦ Real.cos (ω₂ * x)) tm +
          s₂ * smoothData eta (fun x ↦ Real.sin (ω₂ * x)) tm +
          smoothData eta r tm := by
        rw [hlin_smooth]
        ring
      rw [hdiff_eq]
      have hm1 : |c₁ * smoothData eta (fun x ↦ Real.cos (ω₁ * x)) tm| ≤
          |c₁| * (wkbKernelSecondDerivL1 * (ω₁ * eta)⁻¹ ^ 2) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hc1_err (abs_nonneg c₁)
      have hm2 : |s₁ * smoothData eta (fun x ↦ Real.sin (ω₁ * x)) tm| ≤
          |s₁| * (wkbKernelSecondDerivL1 * (ω₁ * eta)⁻¹ ^ 2) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hs1_err (abs_nonneg s₁)
      have hm3 : |c₂ * smoothData eta (fun x ↦ Real.cos (ω₂ * x)) tm| ≤
          |c₂| * (wkbKernelSecondDerivL1 * (ω₂ * eta)⁻¹ ^ 2) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hc2_err (abs_nonneg c₂)
      have hm4 : |s₂ * smoothData eta (fun x ↦ Real.sin (ω₂ * x)) tm| ≤
          |s₂| * (wkbKernelSecondDerivL1 * (ω₂ * eta)⁻¹ ^ 2) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hs2_err (abs_nonneg s₂)
      refine ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _)
          le_rfl)) le_rfl)) le_rfl)) le_rfl)).trans (by linarith)
    have htri := abs_sub_le (discreteSmoothData eta dt K_smooth f tm) (smoothData eta f tm)
      (f_slow tm)
    rw [abs_sub_comm (discreteSmoothData eta dt K_smooth f tm) (smoothData eta f tm)] at htri
    rw [havF_eq]
    dsimp only [δ_smooth]
    linarith
  have hfit_num :=
    abs_linearFit_extrapolate_shortTimeGrid_sub_le (t₀ := t_av) t_next hK_av hdt
      (by simpa [havGrid_eq] using hpoint)
  dsimp only at hfit_num
  have hgain_eq : 1 + 6 * |t_next - (t_av + L_av / 2)| / L_av = gain := rfl
  have hfn_av : (fun j : Fin (K_av + 1) ↦ f_slow (t_av + (j : ℝ) * dt)) =
      fun j : Fin (K_av + 1) ↦ f_slow (avGrid j) := by
    funext j
    congr 1
    rw [havGrid_eq]
    exact shortTimeGrid_apply t_av dt j
  rw [← havGrid_eq, hgain_eq, hfn_av] at hfit_num
  have hfit_euler := abs_linearFit_extrapolate_sub_euler_le_of_contDiff
    (t_next := t_next) hL_pos hvar hav_mem
    hf_slow (fun s hs ↦ hMslow s ⟨by linarith [hs.1, heta_pos], by linarith [hs.2, heta_pos]⟩)
  have htri := abs_sub_le
    (linearFitIntercept avGrid avF + linearFitSlope avGrid avF * t_next)
    (linearFitIntercept avGrid (fun m ↦ f_slow (avGrid m)) +
      linearFitSlope avGrid (fun m ↦ f_slow (avGrid m)) * t_next)
    (f_slow t₀ + (t_next - t₀) * deriv f_slow t₀)
  linarith

/-- Cartesian distance bound between two `vdpAnsatz` states with amplitudes `a₁, a₂` and phases
`phi₁, phi₂` at time `t` (`eps ≠ 0`):
`‖vdpAnsatz eps a₁ phi₁ t - vdpAnsatz eps a₂ phi₂ t‖ ≤`
`√2 |a₁ t - a₂ t| + √2 |a₂ t| |phi₁ t - phi₂ t| / |eps|`. -/
theorem norm_vdpAnsatz_sub_le (a₁ phi₁ a₂ phi₂ : ℝ → ℝ) {eps : ℝ} (heps : eps ≠ 0) (t : ℝ) :
    ‖vdpAnsatz eps a₁ phi₁ t - vdpAnsatz eps a₂ phi₂ t‖ ≤
      Real.sqrt 2 * |a₁ t - a₂ t| +
        Real.sqrt 2 * |a₂ t| * (|phi₁ t - phi₂ t| / |eps|) := by
  let θ₁ : ℝ := phi₁ t / eps
  let θ₂ : ℝ := phi₂ t / eps
  have h2_eq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1 : ‖vdpAnsatz eps a₁ phi₁ t - vdpAnsatz eps a₂ phi₁ t‖ =
      Real.sqrt 2 * |a₁ t - a₂ t| := by
    have hsq : ‖vdpAnsatz eps a₁ phi₁ t - vdpAnsatz eps a₂ phi₁ t‖ ^ 2 =
        (Real.sqrt 2 * |a₁ t - a₂ t|) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, vdpAnsatz_zero, vdpAnsatz_one, Real.norm_eq_abs, sq_abs]
      have hcs := Real.cos_sq_add_sin_sq θ₁
      calc
        (Real.sqrt 2 * a₁ t * Real.cos (phi₁ t / eps) -
              Real.sqrt 2 * a₂ t * Real.cos (phi₁ t / eps)) ^ 2 +
            (-Real.sqrt 2 * a₁ t * Real.sin (phi₁ t / eps) -
              -Real.sqrt 2 * a₂ t * Real.sin (phi₁ t / eps)) ^ 2
            = Real.sqrt 2 ^ 2 * (a₁ t - a₂ t) ^ 2 *
                (Real.cos (phi₁ t / eps) ^ 2 + Real.sin (phi₁ t / eps) ^ 2) := by ring
        _ = Real.sqrt 2 ^ 2 * |a₁ t - a₂ t| ^ 2 := by rw [hcs, sq_abs]; ring
        _ = (Real.sqrt 2 * |a₁ t - a₂ t|) ^ 2 := by ring
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq (by positivity)]
  have h2 : ‖vdpAnsatz eps a₂ phi₁ t - vdpAnsatz eps a₂ phi₂ t‖ ≤
      Real.sqrt 2 * |a₂ t| * |θ₁ - θ₂| := by
    have hsin : Real.sin ((θ₁ - θ₂) / 2) ^ 2 ≤ ((θ₁ - θ₂) / 2) ^ 2 := by
      have habs : |Real.sin ((θ₁ - θ₂) / 2)| ≤ |(θ₁ - θ₂) / 2| := Real.abs_sin_le_abs
      rw [← sq_abs (Real.sin ((θ₁ - θ₂) / 2)), ← sq_abs ((θ₁ - θ₂) / 2)]
      exact sq_le_sq' (by linarith [abs_nonneg (Real.sin ((θ₁ - θ₂) / 2))]) habs
    have htrig : (Real.cos θ₁ - Real.cos θ₂) ^ 2 + (Real.sin θ₁ - Real.sin θ₂) ^ 2 =
        4 * Real.sin ((θ₁ - θ₂) / 2) ^ 2 := by
      have hcos_sub := Real.cos_sub θ₁ θ₂
      have hcos2 := Real.cos_two_mul ((θ₁ - θ₂) / 2)
      rw [show 2 * ((θ₁ - θ₂) / 2) = θ₁ - θ₂ by ring] at hcos2
      have hcs_half := Real.cos_sq_add_sin_sq ((θ₁ - θ₂) / 2)
      calc
        (Real.cos θ₁ - Real.cos θ₂) ^ 2 + (Real.sin θ₁ - Real.sin θ₂) ^ 2
            = (Real.cos θ₁ ^ 2 + Real.sin θ₁ ^ 2) + (Real.cos θ₂ ^ 2 + Real.sin θ₂ ^ 2) -
                2 * (Real.cos θ₁ * Real.cos θ₂ + Real.sin θ₁ * Real.sin θ₂) := by ring
        _ = 1 + 1 - 2 * Real.cos (θ₁ - θ₂) := by
              rw [Real.cos_sq_add_sin_sq θ₁, Real.cos_sq_add_sin_sq θ₂, hcos_sub]
        _ = 4 * Real.sin ((θ₁ - θ₂) / 2) ^ 2 := by linarith
    have hsq : ‖vdpAnsatz eps a₂ phi₁ t - vdpAnsatz eps a₂ phi₂ t‖ ^ 2 ≤
        (Real.sqrt 2 * |a₂ t| * |θ₁ - θ₂|) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, vdpAnsatz_zero, vdpAnsatz_one, Real.norm_eq_abs, sq_abs]
      calc
        (Real.sqrt 2 * a₂ t * Real.cos θ₁ - Real.sqrt 2 * a₂ t * Real.cos θ₂) ^ 2 +
            (-Real.sqrt 2 * a₂ t * Real.sin θ₁ - -Real.sqrt 2 * a₂ t * Real.sin θ₂) ^ 2
            = Real.sqrt 2 ^ 2 * a₂ t ^ 2 *
                ((Real.cos θ₁ - Real.cos θ₂) ^ 2 + (Real.sin θ₁ - Real.sin θ₂) ^ 2) := by ring
        _ = 2 * a₂ t ^ 2 * (4 * Real.sin ((θ₁ - θ₂) / 2) ^ 2) := by rw [h2_eq, htrig]
        _ ≤ 2 * a₂ t ^ 2 * (4 * ((θ₁ - θ₂) / 2) ^ 2) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsin (by norm_num))
                (by positivity)
        _ = (Real.sqrt 2 * |a₂ t| * |θ₁ - θ₂|) ^ 2 := by
              rw [mul_pow, mul_pow, h2_eq, sq_abs, sq_abs]; ring
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
  have htri := norm_sub_le_norm_sub_add_norm_sub
    (vdpAnsatz eps a₁ phi₁ t) (vdpAnsatz eps a₂ phi₁ t) (vdpAnsatz eps a₂ phi₂ t)
  have hθ : |θ₁ - θ₂| = |phi₁ t - phi₂ t| / |eps| := by
    have heps_abs : |eps| ≠ 0 := abs_ne_zero.mpr heps
    rw [eq_div_iff heps_abs, ← abs_mul,
      show (θ₁ - θ₂) * eps = phi₁ t - phi₂ t by dsimp only [θ₁, θ₂]; field_simp [heps]]
  exact htri.trans (add_le_add h1.le (h2.trans_eq (by rw [hθ])))

/-- Two-scale $O(\varepsilon)$ Cartesian accuracy floor: when `|a t - a_slow t| ≤ Ea + Ca * eps` and
`|phi t - phi_slow t| ≤ Ephi + Cphi * eps ^ 2` (with `0 < eps`), the Cartesian distance between
`vdpAnsatz eps a phi t` and `vdpAnsatz eps a_slow phi_slow t` has explicit $O(\varepsilon)$ floor
`√2 * (Ca + |a_slow t| * Cphi) * eps`. -/
theorem norm_vdpAnsatz_twoScale_floor_le {a phi a_slow phi_slow : ℝ → ℝ}
    {eps t Ea Ca Ephi Cphi : ℝ} (heps : 0 < eps)
    (ha : |a t - a_slow t| ≤ Ea + Ca * eps)
    (hphi : |phi t - phi_slow t| ≤ Ephi + Cphi * eps ^ 2) :
    ‖vdpAnsatz eps a phi t - vdpAnsatz eps a_slow phi_slow t‖ ≤
      Real.sqrt 2 * Ea + Real.sqrt 2 * |a_slow t| * (Ephi / eps) +
        Real.sqrt 2 * (Ca + |a_slow t| * Cphi) * eps := by
  have hbase := norm_vdpAnsatz_sub_le a phi a_slow phi_slow heps.ne' t
  rw [abs_of_pos heps] at hbase
  have ha_mul := mul_le_mul_of_nonneg_left ha (Real.sqrt_nonneg 2)
  have hphi_div : |phi t - phi_slow t| / eps ≤ Ephi / eps + Cphi * eps := by
    rw [div_le_iff₀ heps]
    calc
      |phi t - phi_slow t| ≤ Ephi + Cphi * eps ^ 2 := hphi
      _ = (Ephi / eps + Cphi * eps) * eps := by field_simp [heps.ne']
  have hphi_mul := mul_le_mul_of_nonneg_left hphi_div
    (mul_nonneg (Real.sqrt_nonneg 2) (abs_nonneg (a_slow t)))
  linarith

private lemma weaklyNonlinearField_vdpSystem_coords (eps : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    weaklyNonlinearField vdpSystem eps y 0 = (1 / eps) * y 1 ∧
    weaklyNonlinearField vdpSystem eps y 1 = -(1 / eps) * y 0 + (1 - y 0 ^ 2) * y 1 := by
  simp only [weaklyNonlinearField_apply, vdpSystem_L, vdpSystem_N, vdpLinearMatrix_def,
    vdpNonlinearField_zero_coord, vdpNonlinearField_one_coord, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]
  refine ⟨by simp, by simp⟩

private lemma euclid2_abs_le_norm (w : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) : |w i| ≤ ‖w‖ := by
  have hsq : |w i| ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    fin_cases i
    · simp only [Fin.zero_eta]; linarith [sq_nonneg (w 1)]
    · simp only [Fin.mk_one]; linarith [sq_nonneg (w 0)]
  rw [← Real.sqrt_sq (abs_nonneg (w i))]
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (norm_nonneg w))

/-- Quantitative Lipschitz estimate for `weaklyNonlinearField vdpSystem eps` (`eps ≠ 0`) on
`{u | ‖u‖ ≤ R}`. -/
theorem lipschitz_weaklyNonlinearField_vdpSystem {eps : ℝ} (heps : eps ≠ 0) (R : ℝ)
    {u v : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) :
    ‖weaklyNonlinearField vdpSystem eps u - weaklyNonlinearField vdpSystem eps v‖ ≤
      (|eps|⁻¹ + 1 + 3 * R ^ 2) * ‖u - v‖ := by
  have hR : 0 ≤ R := (norm_nonneg u).trans hu
  have hu0_abs : |u 0| ≤ R := (euclid2_abs_le_norm u 0).trans hu
  have hv0_abs : |v 0| ≤ R := (euclid2_abs_le_norm v 0).trans hv
  have hv1_abs : |v 1| ≤ R := (euclid2_abs_le_norm v 1).trans hv
  have hdu0 : |u 0 - v 0| ≤ ‖u - v‖ := euclid2_abs_le_norm (u - v) 0
  have hdu1 : |u 1 - v 1| ≤ ‖u - v‖ := euclid2_abs_le_norm (u - v) 1
  rcases weaklyNonlinearField_vdpSystem_coords eps u with ⟨hu0, hu1⟩
  rcases weaklyNonlinearField_vdpSystem_coords eps v with ⟨hv0, hv1⟩
  let linDiff : EuclideanSpace ℝ (Fin 2) := toEuclid ![(u 1 - v 1) / eps, -(u 0 - v 0) / eps]
  let nonlinDiff : EuclideanSpace ℝ (Fin 2) :=
    toEuclid ![0, (1 - u 0 ^ 2) * u 1 - (1 - v 0 ^ 2) * v 1]
  have hsplit : weaklyNonlinearField vdpSystem eps u - weaklyNonlinearField vdpSystem eps v =
      linDiff + nonlinDiff := by
    ext i; fin_cases i
    · simp only [Fin.zero_eta]; rw [PiLp.sub_apply, PiLp.add_apply, hu0, hv0]
      simp [linDiff, nonlinDiff]; ring
    · simp only [Fin.mk_one]; rw [PiLp.sub_apply, PiLp.add_apply, hu1, hv1]
      simp [linDiff, nonlinDiff]; ring
  have hlin : ‖linDiff‖ ≤ |eps|⁻¹ * ‖u - v‖ := by
    have heps_sq : 0 < eps ^ 2 := sq_pos_of_ne_zero heps
    have hL_val : ‖linDiff‖ ^ 2 = (u 1 - v 1) ^ 2 / eps ^ 2 + (u 0 - v 0) ^ 2 / eps ^ 2 := by
      have hL0 : linDiff 0 = (u 1 - v 1) / eps := rfl
      have hL1 : linDiff 1 = -(u 0 - v 0) / eps := rfl
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
        hL0, hL1, sq_abs, sq_abs]
      ring
    have hR_val : ‖u - v‖ ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
    have hsq : ‖linDiff‖ ^ 2 = (|eps|⁻¹ * ‖u - v‖) ^ 2 := by
      rw [hL_val, mul_pow, hR_val, inv_pow, sq_abs, ← add_div, div_eq_iff (ne_of_gt heps_sq),
        mul_right_comm, inv_mul_cancel₀ (ne_of_gt heps_sq), one_mul, add_comm]
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq (by positivity)]
  have hnonlin : ‖nonlinDiff‖ ≤ (1 + 3 * R ^ 2) * ‖u - v‖ := by
    have hnorm : ‖nonlinDiff‖ = |(1 - u 0 ^ 2) * u 1 - (1 - v 0 ^ 2) * v 1| := by
      have hn0 : nonlinDiff 0 = 0 := rfl
      have hn1 : nonlinDiff 1 = (1 - u 0 ^ 2) * u 1 - (1 - v 0 ^ 2) * v 1 := rfl
      rw [← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two,
        Real.norm_eq_abs, Real.norm_eq_abs, hn0, hn1, abs_zero, zero_pow two_ne_zero, zero_add,
        Real.sqrt_sq (abs_nonneg _)]
    have halg : (1 - u 0 ^ 2) * u 1 - (1 - v 0 ^ 2) * v 1 =
        (u 1 - v 1) - u 0 ^ 2 * (u 1 - v 1) - (u 0 + v 0) * v 1 * (u 0 - v 0) := by ring
    rw [hnorm, halg]
    have ht2 : |u 0 ^ 2 * (u 1 - v 1)| ≤ R ^ 2 * ‖u - v‖ := by
      rw [abs_mul, abs_sq]
      exact mul_le_mul
        (sq_le_sq' (by linarith [abs_nonneg (u 0), le_abs_self (u 0), neg_le_abs (u 0)])
          ((le_abs_self (u 0)).trans hu0_abs))
        hdu1 (abs_nonneg _) (sq_nonneg R)
    have ht3 : |(u 0 + v 0) * v 1 * (u 0 - v 0)| ≤ 2 * R ^ 2 * ‖u - v‖ := by
      rw [abs_mul, abs_mul]
      have huv : |u 0 + v 0| ≤ 2 * R := (abs_add_le (u 0) (v 0)).trans (by linarith)
      have huv1 : |u 0 + v 0| * |v 1| ≤ (2 * R) * R :=
        mul_le_mul huv hv1_abs (abs_nonneg _) (by positivity)
      exact (mul_le_mul huv1 hdu0 (abs_nonneg _) (by positivity)).trans_eq (by ring)
    calc
      |(u 1 - v 1) - u 0 ^ 2 * (u 1 - v 1) - (u 0 + v 0) * v 1 * (u 0 - v 0)|
          ≤ |(u 1 - v 1) - u 0 ^ 2 * (u 1 - v 1)| + |(u 0 + v 0) * v 1 * (u 0 - v 0)| :=
            abs_sub _ _
      _ ≤ (|u 1 - v 1| + |u 0 ^ 2 * (u 1 - v 1)|) + |(u 0 + v 0) * v 1 * (u 0 - v 0)| :=
            add_le_add_left (abs_sub _ _) _
      _ ≤ (‖u - v‖ + R ^ 2 * ‖u - v‖) + 2 * R ^ 2 * ‖u - v‖ :=
            add_le_add (add_le_add hdu1 ht2) ht3
      _ = (1 + 3 * R ^ 2) * ‖u - v‖ := by ring
  rw [hsplit]
  exact (norm_add_le _ _).trans (by linarith)

private lemma vdpSmoothArray_sub_le {eta dt : ℝ} {K_smooth K_av : ℕ}
    (heta : 0 < eta) (hdt : 0 ≤ dt) {u v : ℕ → ℝ} {δ : ℝ}
    (huv : ∀ j ≤ K_av + K_smooth, |u j - v j| ≤ δ) (m : Fin (K_av + 1)) :
    |vdpSmoothArray eta dt K_smooth u m.1 - vdpSmoothArray eta dt K_smooth v m.1| ≤
      discreteKernelMass eta dt K_smooth * δ := by
  rw [vdpSmoothArray_apply, vdpSmoothArray_apply, ← Finset.sum_sub_distrib, discreteKernelMass_def,
    Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  have hwt : 0 ≤ scaledRho eta dt i * dt := mul_nonneg (scaledRho_nonneg heta dt i) hdt
  rw [show scaledRho eta dt i * u (m.1 + i.1) * dt - scaledRho eta dt i * v (m.1 + i.1) * dt =
    (scaledRho eta dt i * dt) * (u (m.1 + i.1) - v (m.1 + i.1)) by ring, abs_mul,
    abs_of_nonneg hwt]
  exact mul_le_mul_of_nonneg_left (huv (m.1 + i.1) (by omega)) hwt

private lemma vdpSmoothArray_add_const (eta dt : ℝ) (K_smooth : ℕ) (u : ℕ → ℝ) (c : ℝ)
    (m : ℕ) :
    vdpSmoothArray eta dt K_smooth (fun j ↦ u j + c) m =
      vdpSmoothArray eta dt K_smooth u m + discreteKernelMass eta dt K_smooth * c := by
  rw [vdpSmoothArray_apply, vdpSmoothArray_apply, discreteKernelMass_def, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma iteratedDerivWithin_two_add_const {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ 2 f (Set.Icc a b)) (c : ℝ) :
    ContDiffOn ℝ 2 (fun s ↦ f s + c) (Set.Icc a b) ∧
      ∀ s ∈ Set.Icc a b,
        iteratedDerivWithin 2 (fun x ↦ f x + c) (Set.Icc a b) s =
          iteratedDerivWithin 2 f (Set.Icc a b) s := by
  let I : Set ℝ := Set.Icc a b
  have hU : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hab
  refine ⟨hf.add contDiffOn_const, fun s hs ↦ ?_⟩
  have hd1 : Set.EqOn (iteratedDerivWithin 1 (fun x ↦ f x + c) I)
      (iteratedDerivWithin 1 f I) I := fun x hx ↦ by
    rw [iteratedDerivWithin_one, iteratedDerivWithin_one]
    exact ((hf.differentiableOn (by norm_num) x hx).hasDerivWithinAt.add_const c).derivWithin
      (hU x hx)
  conv_lhs => rw [iteratedDerivWithin_succ]
  conv_rhs => rw [iteratedDerivWithin_succ]
  exact derivWithin_congr hd1 (hd1 hs)

/-- Quantitative macro-step error theorem for `wkbStepVdp` on `vdpSystem`: bounds the distance
between the smoothed-and-fitted WKB macro-step output and a true trajectory
`y = vdpAnsatz eps a phi` in terms of the short-window RK4 micro-integration error `δ_rk4`, the
unshifted discrete smoothing residuals `δ_sm_a` and `δ_sm_phi`, the discrete kernel-mass winding
residual `|W - 1| * |mz| * (2 * π * eps)`, the $O(L^2 + L \Delta T + \Delta T^2)$ least-squares
and Taylor truncation errors on `[t₀, t₀ + max L dT]`, and the $O(\varepsilon)$ Cartesian accuracy
floor. -/
theorem wkbStepVdp_error_bound
    {eps dt eta dT t₀ L a_min Ma Mphi δ_rk4 δ_prev δ_sm_a δ_sm_phi Ea Ca Ephi Cphi : ℝ}
    {K_smooth idx0 K_av stepIdx : ℕ} {mz : ℤ}
    {a phi a_slow phi_slow : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} {phiPrev : ℝ}
    (heps : 0 < eps) (hdt : 0 < dt) (heta : 0 < eta) (hK_av : 0 < K_av) (hdT : 0 ≤ dT)
    (hK_smooth : K_smooth = 2 * idx0)
    (hL_grid : ((K_av + K_smooth : ℕ) : ℝ) * dt ≤ L)
    (ha_min : 0 < a_min) (hδ_rk4 : 2 * δ_rk4 < Real.sqrt 2 * a_min)
    (hphi_step : ∀ j < K_av + K_smooth,
      |phi (shortTimeGrid t₀ dt (j + 1)) - phi (shortTimeGrid t₀ dt j)| / eps +
        2 * Real.sqrt 2 * δ_rk4 / a_min < Real.pi)
    (ha_slow_c2 : ContDiffOn ℝ 2 a_slow (Set.Icc t₀ (t₀ + max L dT)))
    (hphi_slow_c2 : ContDiffOn ℝ 2 phi_slow (Set.Icc t₀ (t₀ + max L dT)))
    (ha_lb : ∀ t ∈ Set.Icc t₀ (t₀ + max L dT), a_min ≤ a t)
    (hMa : ∀ s ∈ Set.Icc t₀ (t₀ + max L dT),
      |iteratedDerivWithin 2 a_slow (Set.Icc t₀ (t₀ + max L dT)) s| ≤ Ma)
    (hMphi : ∀ s ∈ Set.Icc t₀ (t₀ + max L dT),
      |iteratedDerivWithin 2 phi_slow (Set.Icc t₀ (t₀ + max L dT)) s| ≤ Mphi)
    (hrk4 : ∀ j ≤ K_av + K_smooth,
      ‖rk4Integrate (weaklyNonlinearField vdpSystem eps) x₀ dt j -
          vdpAnsatz eps a phi (shortTimeGrid t₀ dt j)‖ ≤ δ_rk4)
    (hsm_a : ∀ m : Fin (K_av + 1),
      |vdpSmoothArray eta dt K_smooth (fun j ↦ a (shortTimeGrid t₀ dt j)) m.1 -
          a_slow (shortTimeGrid t₀ dt (idx0 + m))| ≤ δ_sm_a)
    (hsm_phi : ∀ m : Fin (K_av + 1),
      |vdpSmoothArray eta dt K_smooth (fun j ↦ phi (shortTimeGrid t₀ dt j)) m.1 -
          phi_slow (shortTimeGrid t₀ dt (idx0 + m))| ≤ δ_sm_phi)
    (hphase_init :
      (stepIdx = 0 ∧
        phi t₀ / eps + (mz : ℝ) * (2 * Real.pi) ∈ Set.Ioc (-Real.pi) Real.pi ∧
        |findWrappedAngle (vdpAnsatz eps a phi t₀ 0) (-(vdpAnsatz eps a phi t₀ 1))| +
          Real.sqrt 2 * δ_rk4 / a_min < Real.pi) ∨
      (stepIdx ≠ 0 ∧ 0 ≤ δ_prev ∧
        |phiPrev - (phi t₀ + (mz : ℝ) * (2 * Real.pi * eps))| ≤ δ_prev))
    (hfloor_a : |a (t₀ + dT) - a_slow (t₀ + dT)| ≤ Ea + Ca * eps)
    (hfloor_phi : |phi (t₀ + dT) - phi_slow (t₀ + dT)| ≤ Ephi + Cphi * eps ^ 2) :
    let y := vdpAnsatz eps a phi
    let res := wkbStepVdp eps dt eta dT K_smooth idx0 (K_av + 1) stepIdx x₀ phiPrev t₀
    let W : ℝ := discreteKernelMass eta dt K_smooth
    let L_av : ℝ := (K_av : ℝ) * dt
    let ampGain : ℝ := 1 + 6 * |(t₀ + dT) - (t₀ + (idx0 : ℝ) * dt + L_av / 2)| / L_av
    let δ_phi := if stepIdx = 0 then Real.sqrt 2 * δ_rk4 / a_min
      else 2 * Real.sqrt 2 * δ_rk4 / a_min + δ_prev / eps
    let err_a := ampGain * (W * ((1 / Real.sqrt 2) * δ_rk4) + δ_sm_a) +
      ((5 / 2 : ℝ) * Ma * L ^ 2 + (3 / 2 : ℝ) * Ma * L * dT + (1 / 2 : ℝ) * Ma * dT ^ 2)
    let err_phi :=
      ampGain * (W * (eps * δ_phi) + δ_sm_phi + |W - 1| * |(mz : ℝ)| * (2 * Real.pi * eps)) +
        ((5 / 2 : ℝ) * Mphi * L ^ 2 + (3 / 2 : ℝ) * Mphi * L * dT + (1 / 2 : ℝ) * Mphi * dT ^ 2)
    ‖res.1 - y (t₀ + dT)‖ ≤
      Real.sqrt 2 * err_a + Real.sqrt 2 * |a_slow (t₀ + dT)| * (err_phi / eps) +
        Real.sqrt 2 * Ea + Real.sqrt 2 * |a_slow (t₀ + dT)| * (Ephi / eps) +
        Real.sqrt 2 * (Ca + |a_slow (t₀ + dT)| * Cphi) * eps := by
  intro y res W L_av ampGain δ_phi err_a err_phi
  let K_tot : ℕ := K_av + K_smooth
  have hL_pos : 0 < L := by
    have hpos : (0 : ℝ) < (K_tot : ℝ) := Nat.cast_pos.mpr (by omega)
    exact lt_of_lt_of_le (mul_pos hpos hdt) hL_grid
  let traj := rk4Integrate (weaklyNonlinearField vdpSystem eps) x₀ dt
  let avGrid : Fin (K_av + 1) → ℝ := fun m ↦ shortTimeGrid t₀ dt (idx0 + m)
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
  have hj_mem : ∀ j ≤ K_tot, shortTimeGrid t₀ dt j ∈ Set.Icc t₀ (t₀ + max L dT) := fun j hj ↦ by
    have hj_real : (j : ℝ) ≤ (K_tot : ℝ) := Nat.cast_le.mpr hj
    have hj_le : (j : ℝ) * dt ≤ L :=
      (mul_le_mul_of_nonneg_right hj_real hdt.le).trans hL_grid
    have hmem := shortTimeGrid_mem_shortWindowIcc (t₀ := t₀) (L := L) hdt.le hj_le
    exact ⟨hmem.1, hmem.2.trans (by linarith [le_max_left L dT])⟩
  have hav_mem : ∀ m : Fin (K_av + 1), avGrid m ∈ shortWindowIcc t₀ L := fun m ↦ by
    refine shortTimeGrid_mem_shortWindowIcc hdt.le ?_
    have hm_real : ((idx0 + m : ℕ) : ℝ) ≤ (K_tot : ℝ) := Nat.cast_le.mpr (by omega)
    exact (mul_le_mul_of_nonneg_right hm_real hdt.le).trans hL_grid
  let aShort : ℕ → ℝ := fun j ↦ findAmplitude (traj j 0) (traj j 1)
  let phiRaw : ℕ → ℝ := findPhi (fun j ↦ traj j 0) (fun j ↦ -(traj j 1)) eps
  let phiAdj : ℕ → ℝ := fun j ↦ if stepIdx = 0 then phiRaw j else phiRaw j - phiRaw 0 + phiPrev
  have ha_diff : ∀ j ≤ K_tot, |aShort j - a (shortTimeGrid t₀ dt j)| ≤
      (1 / Real.sqrt 2) * δ_rk4 := fun j hj ↦ by
    have ha_nn : 0 ≤ a (shortTimeGrid t₀ dt j) := ha_min.le.trans (ha_lb _ (hj_mem j hj))
    have ha_rec : a (shortTimeGrid t₀ dt j) =
        findAmplitude (y (shortTimeGrid t₀ dt j) 0) (y (shortTimeGrid t₀ dt j) 1) := by
      dsimp only [y]
      rw [vdpAnsatz_zero, vdpAnsatz_one]
      have hneg : -Real.sqrt 2 * a (shortTimeGrid t₀ dt j) *
          Real.sin (phi (shortTimeGrid t₀ dt j) / eps) =
          -(Real.sqrt 2 * a (shortTimeGrid t₀ dt j) *
            Real.sin (phi (shortTimeGrid t₀ dt j) / eps)) := by ring
      rw [hneg]
      exact (findAmplitude_polar_neg (a (shortTimeGrid t₀ dt j)) _ ha_nn).symm
    dsimp only [aShort]
    rw [ha_rec]
    refine (abs_findAmplitude_sub_le (traj j 0) (traj j 1)
      (y (shortTimeGrid t₀ dt j) 0) (y (shortTimeGrid t₀ dt j) 1)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h2 : Real.sqrt ((traj j 0 - y (shortTimeGrid t₀ dt j) 0) ^ 2 +
        (traj j 1 - y (shortTimeGrid t₀ dt j) 1) ^ 2) ≤
        ‖traj j - y (shortTimeGrid t₀ dt j)‖ := by
      rw [← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    exact h2.trans (hrk4 j hj)
  let r_ex : ℕ → ℝ := fun j ↦ Real.sqrt 2 * a (shortTimeGrid t₀ dt j)
  let phi_ex : ℕ → ℝ := fun j ↦ phi (shortTimeGrid t₀ dt j)
  have hex_polar : ∀ j ≤ K_tot,
      y (shortTimeGrid t₀ dt j) 0 = r_ex j * Real.cos (phi_ex j / eps) ∧
      -(y (shortTimeGrid t₀ dt j) 1) = r_ex j * Real.sin (phi_ex j / eps) ∧
      Real.sqrt 2 * a_min ≤ r_ex j := fun j hj ↦ by
    refine ⟨by simp [y, r_ex, phi_ex], by simp [y, r_ex, phi_ex], ?_⟩
    exact mul_le_mul_of_nonneg_left (ha_lb _ (hj_mem j hj)) (Real.sqrt_nonneg 2)
  have hdist_polar : ∀ j ≤ K_tot,
      Real.sqrt ((traj j 0 - y (shortTimeGrid t₀ dt j) 0) ^ 2 +
        (-(traj j 1) - -(y (shortTimeGrid t₀ dt j) 1)) ^ 2) ≤ δ_rk4 := fun j hj ↦ by
    have h2 : Real.sqrt ((traj j 0 - y (shortTimeGrid t₀ dt j) 0) ^ 2 +
        (-(traj j 1) - -(y (shortTimeGrid t₀ dt j) 1)) ^ 2) =
        ‖traj j - y (shortTimeGrid t₀ dt j)‖ := by
      rw [← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      congr 1
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      ring
    rw [h2]
    exact hrk4 j hj
  have hphase_init' :
      (stepIdx = 0 ∧
        phi_ex 0 / eps + (mz : ℝ) * (2 * Real.pi) ∈ Set.Ioc (-Real.pi) Real.pi ∧
        |findWrappedAngle (y (shortTimeGrid t₀ dt 0) 0) (-(y (shortTimeGrid t₀ dt 0) 1))| +
          Real.sqrt 2 * δ_rk4 / a_min < Real.pi) ∨
      (stepIdx ≠ 0 ∧ 0 ≤ δ_prev ∧
        |phiPrev - (phi_ex 0 + (mz : ℝ) * (2 * Real.pi * eps))| ≤ δ_prev) := by
    simpa [y, phi_ex, shortTimeGrid_zero] using hphase_init
  have hm_phi := phiAdj_perturbation_bounds_at heps ha_min hδ_rk4
    hex_polar hdist_polar hphi_step hphase_init'
  have hδ_phi_eq : (if stepIdx = 0 then Real.sqrt 2 * δ_rk4 / a_min
      else 2 * Real.sqrt 2 * δ_rk4 / a_min + δ_prev / eps) = δ_phi := rfl
  rw [hδ_phi_eq] at hm_phi
  let avA : Fin (K_av + 1) → ℝ := fun m ↦ vdpSmoothArray eta dt K_smooth aShort m.1
  let avPhi : Fin (K_av + 1) → ℝ := fun m ↦ vdpSmoothArray eta dt K_smooth phiAdj m.1
  let avA_slow : Fin (K_av + 1) → ℝ := fun m ↦ a_slow (avGrid m)
  let avPhi_slow : Fin (K_av + 1) → ℝ :=
    fun m ↦ phi_slow (avGrid m) + (mz : ℝ) * (2 * Real.pi * eps)
  have havA_diff : ∀ m : Fin (K_av + 1),
      |avA m - avA_slow m| ≤ W * ((1 / Real.sqrt 2) * δ_rk4) + δ_sm_a := fun m ↦ by
    have hsm_num := vdpSmoothArray_sub_le heta hdt.le ha_diff m
    have ht := abs_sub_le (avA m)
      (vdpSmoothArray eta dt K_smooth (fun j ↦ a (shortTimeGrid t₀ dt j)) m.1) (avA_slow m)
    exact ht.trans (add_le_add hsm_num (hsm_a m))
  have havPhi_diff : ∀ m : Fin (K_av + 1),
      |avPhi m - avPhi_slow m| ≤
        W * (eps * δ_phi) + δ_sm_phi + |W - 1| * |(mz : ℝ)| * (2 * Real.pi * eps) := fun m ↦ by
    let c : ℝ := (mz : ℝ) * (2 * Real.pi * eps)
    have hsm_num := vdpSmoothArray_sub_le heta hdt.le hm_phi m
    have hsm_shift :
        |vdpSmoothArray eta dt K_smooth (fun j ↦ phi (shortTimeGrid t₀ dt j) + c) m.1 -
            avPhi_slow m| ≤
          δ_sm_phi + |W - 1| * |(mz : ℝ)| * (2 * Real.pi * eps) := by
      have hsplit : vdpSmoothArray eta dt K_smooth (fun j ↦ phi (shortTimeGrid t₀ dt j) + c) m.1 -
          avPhi_slow m =
          (vdpSmoothArray eta dt K_smooth (fun j ↦ phi (shortTimeGrid t₀ dt j)) m.1 -
            phi_slow (avGrid m)) + (W - 1) * c := by
        dsimp only [avPhi_slow, avGrid, W, c]
        rw [vdpSmoothArray_add_const]
        ring
      have h2pi_pos : 0 < 2 * Real.pi * eps := by positivity
      have hc_abs : |(W - 1) * c| = |W - 1| * |(mz : ℝ)| * (2 * Real.pi * eps) := by
        dsimp only [c]
        rw [abs_mul, abs_mul, abs_of_pos h2pi_pos, ← mul_assoc]
      rw [hsplit]
      exact (abs_add_le _ _).trans (by rw [hc_abs]; exact add_le_add (hsm_phi m) le_rfl)
    have ht := abs_sub_le (avPhi m)
      (vdpSmoothArray eta dt K_smooth (fun j ↦ phi (shortTimeGrid t₀ dt j) + c) m.1)
      (avPhi_slow m)
    linarith
  have ha_fit_num :=
    abs_linearFit_extrapolate_shortTimeGrid_sub_le (t₀ := t₀ + (idx0 : ℝ) * dt) (t₀ + dT)
      hK_av hdt (by simpa [havGrid_eq] using havA_diff)
  have hphi_fit_num :=
    abs_linearFit_extrapolate_shortTimeGrid_sub_le (t₀ := t₀ + (idx0 : ℝ) * dt) (t₀ + dT)
      hK_av hdt (by simpa [havGrid_eq] using havPhi_diff)
  dsimp only at ha_fit_num hphi_fit_num
  have hampGain_eq :
      1 + 6 * |(t₀ + dT) - (t₀ + (idx0 : ℝ) * dt + L_av / 2)| / L_av = ampGain := by
    dsimp only [ampGain]
  rw [← havGrid_eq, hampGain_eq] at ha_fit_num hphi_fit_num
  rw [← one_div] at ha_fit_num
  have ha_val_fit := abs_linearFit_extrapolate_sub_val_le_of_contDiffOn
    hL_pos hdT hvar hav_mem ha_slow_c2 hMa
  let phi_shift : ℝ → ℝ := fun s ↦ phi_slow s + (mz : ℝ) * (2 * Real.pi * eps)
  have hb_lt : t₀ < t₀ + max L dT := by linarith [le_max_left L dT]
  obtain ⟨hphi_shift_c2, hphi_shift_d2⟩ := iteratedDerivWithin_two_add_const hb_lt hphi_slow_c2
    ((mz : ℝ) * (2 * Real.pi * eps))
  have hMphi_shift : ∀ s ∈ Set.Icc t₀ (t₀ + max L dT),
      |iteratedDerivWithin 2 phi_shift (Set.Icc t₀ (t₀ + max L dT)) s| ≤ Mphi := fun s hs ↦ by
    dsimp only [phi_shift]
    rw [hphi_shift_d2 s hs]
    exact hMphi s hs
  have hphi_val_fit := abs_linearFit_extrapolate_sub_val_le_of_contDiffOn
    hL_pos hdT hvar hav_mem hphi_shift_c2 hMphi_shift
  have ha_tot :
      |(linearFitIntercept avGrid avA + linearFitSlope avGrid avA * (t₀ + dT)) -
          a_slow (t₀ + dT)| ≤ err_a := by
    have ht := abs_sub_le
      (linearFitIntercept avGrid avA + linearFitSlope avGrid avA * (t₀ + dT))
      (linearFitIntercept avGrid avA_slow + linearFitSlope avGrid avA_slow * (t₀ + dT))
      (a_slow (t₀ + dT))
    dsimp only [err_a]
    linarith
  have hphi_tot :
      |(linearFitIntercept avGrid avPhi + linearFitSlope avGrid avPhi * (t₀ + dT)) -
          phi_shift (t₀ + dT)| ≤ err_phi := by
    have ht := abs_sub_le
      (linearFitIntercept avGrid avPhi + linearFitSlope avGrid avPhi * (t₀ + dT))
      (linearFitIntercept avGrid avPhi_slow + linearFitSlope avGrid avPhi_slow * (t₀ + dT))
      (phi_shift (t₀ + dT))
    dsimp only [err_phi]
    linarith
  have hres_eq : res.1 = extrapolateVdp
      (linearFitIntercept avGrid avA) (linearFitSlope avGrid avA)
      (linearFitIntercept avGrid avPhi) (linearFitSlope avGrid avPhi) eps (t₀ + dT) := by
    dsimp only [res]
    rw [wkbStepVdp_apply, wkbPolarMacroStepVdp_def]
  have hslow_eq : vdpAnsatz eps a_slow phi_slow (t₀ + dT) =
      extrapolateVdp (a_slow (t₀ + dT) - (t₀ + dT) * 0) 0
        (phi_shift (t₀ + dT) - (t₀ + dT) * 0) 0 eps (t₀ + dT) := by
    rw [show phi_shift (t₀ + dT) - (t₀ + dT) * 0 =
        phi_slow (t₀ + dT) + (mz : ℝ) * (2 * Real.pi * eps) by dsimp only [phi_shift]; ring,
      extrapolateVdp_phase_add_two_pi_mul, extrapolateVdp_eq_vdpAnsatz]
    have h0 : vdpAnsatz eps a_slow phi_slow (t₀ + dT) 0 =
        vdpAnsatz eps (fun s ↦ (a_slow (t₀ + dT) - (t₀ + dT) * 0) + 0 * s)
          (fun s ↦ phi_slow (t₀ + dT) + 0 * s) (t₀ + dT) 0 := by
      rw [vdpAnsatz_zero, vdpAnsatz_zero]
      ring_nf
    have h1 : vdpAnsatz eps a_slow phi_slow (t₀ + dT) 1 =
        vdpAnsatz eps (fun s ↦ (a_slow (t₀ + dT) - (t₀ + dT) * 0) + 0 * s)
          (fun s ↦ phi_slow (t₀ + dT) + 0 * s) (t₀ + dT) 1 := by
      rw [vdpAnsatz_one, vdpAnsatz_one]
      ring_nf
    ext i
    fin_cases i
    · exact h0
    · exact h1
  have hnum_slow : ‖res.1 - vdpAnsatz eps a_slow phi_slow (t₀ + dT)‖ ≤
      Real.sqrt 2 * err_a + Real.sqrt 2 * |a_slow (t₀ + dT)| * (err_phi / eps) := by
    rw [hres_eq, hslow_eq]
    have hlip := norm_extrapolateVdp_sub_le
      (linearFitIntercept avGrid avA) (linearFitSlope avGrid avA)
      (linearFitIntercept avGrid avPhi) (linearFitSlope avGrid avPhi)
      (a_slow (t₀ + dT) - (t₀ + dT) * 0) 0
      (phi_shift (t₀ + dT) - (t₀ + dT) * 0) 0 heps.ne' (t₀ + dT)
    have ha_t : (a_slow (t₀ + dT) - (t₀ + dT) * 0) + 0 * (t₀ + dT) = a_slow (t₀ + dT) := by ring
    have hp_t : (phi_shift (t₀ + dT) - (t₀ + dT) * 0) + 0 * (t₀ + dT) =
        phi_shift (t₀ + dT) := by ring
    rw [ha_t, hp_t, abs_of_pos heps] at hlip
    have hm1 := mul_le_mul_of_nonneg_left ha_tot (Real.sqrt_nonneg 2)
    have hm2 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hphi_tot heps.le)
      (mul_nonneg (Real.sqrt_nonneg 2) (abs_nonneg (a_slow (t₀ + dT))))
    exact hlip.trans (add_le_add hm1 hm2)
  have hfloor := norm_vdpAnsatz_twoScale_floor_le heps hfloor_a hfloor_phi
  have htri := norm_sub_le_norm_sub_add_norm_sub res.1
    (vdpAnsatz eps a_slow phi_slow (t₀ + dT)) (y (t₀ + dT))
  rw [norm_sub_rev (vdpAnsatz eps a_slow phi_slow (t₀ + dT)) (y (t₀ + dT))] at htri
  refine (htri.trans (add_le_add hnum_slow hfloor)).trans_eq ?_
  ring

private lemma discreteKernelMass_two_gt_one {dt : ℝ} (hdt : 0 < dt) :
    1 < discreteKernelMass (2 * dt) dt 2 := by
  let eta : ℝ := 2 * dt
  have heta_pos : 0 < eta := by dsimp only [eta]; positivity
  have heta_eq : eta = ((2 : ℕ) : ℝ) * dt := by dsimp only [eta]; norm_num
  have hpoint : ∀ s ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      unnormalizedBump s ≤ Real.exp (-4) * (1 - 4 * s ^ 2) ^ 4 := fun s _ ↦ by
    rw [unnormalizedBump_apply]; split_ifs with hlt
    · have h1 : 0 < 1 - 4 * s ^ 2 := by
        have hsq : s ^ 2 < (1 / 2) ^ 2 := sq_lt_sq.mpr (by simpa using hlt)
        linarith
      let x : ℝ := 4 * s ^ 2 / (1 - 4 * s ^ 2)
      have hden : (s - 1 / 2) * (s + 1 / 2) = -(1 - 4 * s ^ 2) / 4 := by ring
      have hexp_eq : 1 / ((s - 1 / 2) * (s + 1 / 2)) = -4 + 4 * (-x) := by
        dsimp only [x]; rw [hden]; field_simp [h1.ne']; ring
      have hx1 : x + 1 = (1 - 4 * s ^ 2)⁻¹ := by dsimp only [x]; field_simp [h1.ne']; ring
      have hbound1 : Real.exp (-x) ≤ 1 - 4 * s ^ 2 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos x) h1, ← hx1]; exact Real.add_one_le_exp x
      have hpow4 : Real.exp (-x) ^ 4 ≤ (1 - 4 * s ^ 2) ^ 4 :=
        pow_le_pow_left₀ (Real.exp_nonneg _) hbound1 4
      rw [hexp_eq, Real.exp_add, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul]
      exact mul_le_mul_of_nonneg_left hpow4 (Real.exp_nonneg _)
    · exact mul_nonneg (Real.exp_nonneg _) (by positivity)
  let P : ℝ → ℝ := fun s ↦ s - (16 / 3 : ℝ) * s ^ 3 + (96 / 5 : ℝ) * s ^ 5 -
    (256 / 7 : ℝ) * s ^ 7 + (256 / 9 : ℝ) * s ^ 9
  have hP_deriv : ∀ s : ℝ, HasDerivAt P ((1 - 4 * s ^ 2) ^ 4) s := fun s ↦
    (((((hasDerivAt_id s).sub ((hasDerivAt_pow 3 s).const_mul (16 / 3 : ℝ))).add
      ((hasDerivAt_pow 5 s).const_mul (96 / 5 : ℝ))).sub
      ((hasDerivAt_pow 7 s).const_mul (256 / 7 : ℝ))).add
      ((hasDerivAt_pow 9 s).const_mul (256 / 9 : ℝ))).congr_deriv (by ring)
  have hint_poly : ∫ s in (-1 / 2 : ℝ)..(1 / 2), (1 - 4 * s ^ 2) ^ 4 = 128 / 315 := by
    have hcont : Continuous (fun s : ℝ ↦ (1 - 4 * s ^ 2) ^ 4) :=
      (continuous_const.sub (continuous_const.mul (continuous_pow 2))).pow 4
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hP_deriv s)
      (hcont.intervalIntegrable _ _)]
    norm_num [P]
  have hbm_lt : bumpMass < (1 / 2 : ℝ) * Real.exp (-4) := by
    have hcont : Continuous (fun s : ℝ ↦ Real.exp (-4) * (1 - 4 * s ^ 2) ^ 4) :=
      continuous_const.mul ((continuous_const.sub (continuous_const.mul (continuous_pow 2))).pow 4)
    have hle : bumpMass ≤ Real.exp (-4) * (128 / 315 : ℝ) := by
      rw [bumpMass_def, ← hint_poly, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on (by norm_num)
        (continuous_unnormalizedBump.intervalIntegrable _ _) (hcont.intervalIntegrable _ _) hpoint
    linarith [Real.exp_pos (-4)]
  have hw0 : wkbKernel 0 = bumpMass⁻¹ * Real.exp (-4) := by
    rw [wkbKernel_apply, unnormalizedBump_apply]; split_ifs with h0
    · congr 2; norm_num
    · norm_num at h0
  change 1 < discreteKernelMass eta dt 2
  rw [discreteKernelMass_def, Fin.sum_univ_three]
  have h0 : scaledRho eta dt 0 = 0 := scaledRho_zero_boundary heta_pos.ne' dt
  have h2 : scaledRho eta dt 2 = 0 := scaledRho_end_boundary heta_pos.ne' heta_eq
  have hgrid1 : discreteSmoothGrid eta dt 1 / eta = 0 := by
    rw [discreteSmoothGrid_apply]; dsimp only [eta]; push_cast; field_simp [hdt.ne']; ring
  have h1 : scaledRho eta dt 1 * dt = bumpMass⁻¹ * Real.exp (-4) / 2 := by
    rw [scaledRho_apply, hgrid1, hw0]; dsimp only [eta]; field_simp [hdt.ne']
  have hbm_pos : 0 < bumpMass := bumpMass_pos
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, h0, h2, zero_mul, zero_add, add_zero, h1]
  rw [lt_div_iff₀ zero_lt_two, one_mul, ← div_eq_inv_mul, lt_div_iff₀ hbm_pos]
  linarith

private lemma continuous_weaklyNonlinearField_vdpSystem (eps : ℝ) :
    Continuous (weaklyNonlinearField vdpSystem eps) := by
  let e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] (Fin 2 → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)
  have hc0 : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) :=
    (continuous_apply 0).comp e.continuous
  have hc1 : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) :=
    (continuous_apply 1).comp e.continuous
  let f : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ := fun y i ↦
    if i = 0 then (1 / eps) * y 1 else -(1 / eps) * y 0 + (1 - y 0 * y 0) * y 1
  have hf : Continuous f := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · change Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / eps) * y 1)
      exact continuous_const.mul hc1
    · change Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦
        -(1 / eps) * y 0 + (1 - y 0 * y 0) * y 1)
      exact (continuous_const.mul hc0).add ((continuous_const.sub (hc0.mul hc0)).mul hc1)
  refine (e.symm.continuous.comp hf).congr fun y ↦ ?_
  ext i
  rcases weaklyNonlinearField_vdpSystem_coords eps y with ⟨h0, h1⟩
  fin_cases i
  · simpa [e, f] using h0.symm
  · simpa [e, f, sq] using h1.symm

private lemma continuous_rk4Integrate_vdp (eps : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) (j : ℕ) :
    Continuous (fun dt : ℝ ↦ rk4Integrate (weaklyNonlinearField vdpSystem eps) x₀ dt j) := by
  let rhs := weaklyNonlinearField vdpSystem eps
  have hrhs : Continuous rhs := continuous_weaklyNonlinearField_vdpSystem eps
  let k₁ : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun p ↦ rhs p.2
  let k₂ : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun p ↦ rhs (p.2 + (p.1 / 2) • k₁ p)
  let k₃ : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun p ↦ rhs (p.2 + (p.1 / 2) • k₂ p)
  let k₄ : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun p ↦ rhs (p.2 + p.1 • k₃ p)
  have hk1 : Continuous k₁ := hrhs.comp continuous_snd
  have hk2 : Continuous k₂ :=
    hrhs.comp (continuous_snd.add ((continuous_fst.div_const 2).smul hk1))
  have hk3 : Continuous k₃ :=
    hrhs.comp (continuous_snd.add ((continuous_fst.div_const 2).smul hk2))
  have hk4 : Continuous k₄ := hrhs.comp (continuous_snd.add (continuous_fst.smul hk3))
  have hcomb : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      p.2 + (p.1 / 6) • (k₁ p + (2 : ℝ) • k₂ p + (2 : ℝ) • k₃ p + k₄ p)) :=
    continuous_snd.add ((continuous_fst.div_const 6).smul
      (((hk1.add (hk2.const_smul (2 : ℝ))).add (hk3.const_smul (2 : ℝ))).add hk4))
  have hstep : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ rk4Step rhs p.1 p.2) :=
    hcomb.congr fun p ↦ (rk4Step_eq_explicit rhs p.1 p.2).symm
  induction j with
  | zero => simpa using continuous_const
  | succ n ih =>
    exact (hstep.comp (continuous_id.prodMk ih)).congr fun dt ↦ (rk4Integrate_succ rhs x₀ dt n).symm

private lemma rk4Integrate_zero_dt {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (rhs : E → E) (x₀ : E) (j : ℕ) : rk4Integrate rhs x₀ 0 j = x₀ := by
  induction j with
  | zero => exact rk4Integrate_zero rhs x₀ 0
  | succ n ih => rw [rk4Integrate_succ, ih, rk4Step_zero_step]

private lemma continuous_vdpAnsatz_comp {eps : ℝ} {a phi g : ℝ → ℝ}
    (ha : Continuous a) (hphi : Continuous phi) (hg : Continuous g) :
    Continuous (fun s : ℝ ↦ vdpAnsatz eps a phi (g s)) := by
  let e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] (Fin 2 → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)
  have hag : Continuous (fun s : ℝ ↦ a (g s)) := ha.comp hg
  have hθ : Continuous (fun s : ℝ ↦ phi (g s) / eps) := (hphi.comp hg).div_const eps
  have hcos : Continuous (fun s : ℝ ↦ Real.cos (phi (g s) / eps)) := Real.continuous_cos.comp hθ
  have hsin : Continuous (fun s : ℝ ↦ Real.sin (phi (g s) / eps)) := Real.continuous_sin.comp hθ
  let f : ℝ → Fin 2 → ℝ := fun s i ↦
    if i = 0 then Real.sqrt 2 * a (g s) * Real.cos (phi (g s) / eps)
    else -Real.sqrt 2 * a (g s) * Real.sin (phi (g s) / eps)
  have hf : Continuous f := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · change Continuous (fun s : ℝ ↦ Real.sqrt 2 * a (g s) * Real.cos (phi (g s) / eps))
      exact (continuous_const.mul hag).mul hcos
    · change Continuous (fun s : ℝ ↦ -Real.sqrt 2 * a (g s) * Real.sin (phi (g s) / eps))
      exact (continuous_const.mul hag).mul hsin
  refine (e.symm.continuous.comp hf).congr fun s ↦ ?_
  ext i; fin_cases i <;> simp [e, f]

/-- Concrete intended-domain discrete-grid instantiation of `wkbStepVdp_error_bound`: for every
`0 < eps` and winding integer `mz : ℤ`, there exists a positive fine step `dt > 0` on the centered
discrete trapezoidal smoothing grid (`idx0 = 1`, `K_smooth = 2`, `K_av = 1`, `eta = 2 * dt > 0`)
such that `discreteKernelMass (2 * dt) dt 2 ≠ 1`, all short-window RK4, phase-step, branch-cut,
smoothing, and regularity hypotheses of `wkbStepVdp_error_bound` hold simultaneously on the
limit-cycle amplitude `vdpLimitCycleAmp` and linear phase `t ↦ t - mz * (2 * π * eps)`, and
`wkbStepVdp` satisfies the resulting quantitative macro-step error bound at `dT = 1`. -/
theorem wkbStepVdp_error_bound_nonvacuous {eps : ℝ} (heps : 0 < eps) (mz : ℤ) :
    let a : ℝ → ℝ := fun _ ↦ vdpLimitCycleAmp
    let phi : ℝ → ℝ := fun t ↦ t - (mz : ℝ) * (2 * Real.pi * eps)
    let x₀ : EuclideanSpace ℝ (Fin 2) := vdpAnsatz eps a phi 0
    ∃ dt : ℝ, 0 < dt ∧ 3 * dt ≤ 1 ∧
      let eta : ℝ := 2 * dt
      let W : ℝ := discreteKernelMass eta dt 2
      let ampGain : ℝ := 1 + 6 * |1 - (dt + dt / 2)| / dt
      let δ_sm_a : ℝ := |W - 1| * vdpLimitCycleAmp
      let δ_sm_phi : ℝ := |W - 1| * (1 + |(mz : ℝ)| * (2 * Real.pi * eps))
      let err_a : ℝ := ampGain * (W * ((1 / Real.sqrt 2) * (1 / 4)) + δ_sm_a)
      let err_phi : ℝ :=
        ampGain * (W * (eps * (1 / 4)) + δ_sm_phi + |W - 1| * |(mz : ℝ)| * (2 * Real.pi * eps))
      0 < eta ∧ W ≠ 1 ∧
      (∀ j ≤ 3,
        ‖rk4Integrate (weaklyNonlinearField vdpSystem eps) x₀ dt j -
            vdpAnsatz eps a phi (shortTimeGrid 0 dt j)‖ ≤ 1 / 4) ∧
      ‖(wkbStepVdp eps dt eta 1 2 1 2 0 x₀ 0 0).1 - vdpAnsatz eps a phi 1‖ ≤
        Real.sqrt 2 * err_a + Real.sqrt 2 * vdpLimitCycleAmp * (err_phi / eps) := by
  intro a phi x₀
  let errFn : ℕ → ℝ → ℝ := fun j dt ↦
    ‖rk4Integrate (weaklyNonlinearField vdpSystem eps) x₀ dt j -
        vdpAnsatz eps a phi (shortTimeGrid 0 dt j)‖
  have herr_cont : ∀ j : ℕ, Continuous (errFn j) := fun j ↦ by
    have hg : Continuous (fun dt : ℝ ↦ shortTimeGrid 0 dt j) :=
      continuous_const.add (continuous_const.mul continuous_id)
    exact ((continuous_rk4Integrate_vdp eps x₀ j).sub
      (continuous_vdpAnsatz_comp continuous_const
        (continuous_id.sub continuous_const) hg)).norm
  have herr_zero : ∀ j : ℕ, errFn j 0 = 0 := fun j ↦ by
    dsimp only [errFn, x₀]
    rw [rk4Integrate_zero_dt, show shortTimeGrid 0 0 j = 0 by simp, sub_self, norm_zero]
  have hev_one : ∀ j : ℕ, ∀ᶠ dt in nhds (0 : ℝ), errFn j dt < 1 / 4 := fun j ↦
    (herr_cont j).continuousAt.eventually (gt_mem_nhds (by rw [herr_zero j]; norm_num))
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.eventually_nhds_iff.mp
    ((hev_one 1).and ((hev_one 2).and (hev_one 3)))
  let dt_max : ℝ := min (1 / 3) eps
  let dt : ℝ := min dt_max (r / 2)
  have hdt_pos : 0 < dt := lt_min (lt_min (by norm_num) heps) (half_pos hr_pos)
  have hdt_le_third : dt ≤ 1 / 3 := (min_le_left _ _).trans (min_le_left _ _)
  have hdt_le_eps : dt ≤ eps := (min_le_left _ _).trans (min_le_right _ _)
  have hdt_dist : dist dt 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hdt_pos]
    exact (min_le_right dt_max (r / 2)).trans_lt (half_lt_self hr_pos)
  obtain ⟨he1, he2, he3⟩ := hr_ball hdt_dist
  have hrk4 : ∀ j ≤ 3, errFn j dt ≤ 1 / 4 := fun j hj ↦ by
    interval_cases j
    · dsimp only [errFn, x₀]; rw [rk4Integrate_zero, shortTimeGrid_zero, sub_self, norm_zero]
      norm_num
    · exact he1.le
    · exact he2.le
    · exact he3.le
  refine ⟨dt, hdt_pos, by linarith, ?_⟩
  let eta : ℝ := 2 * dt
  let W : ℝ := discreteKernelMass eta dt 2
  have heta_pos : 0 < eta := by dsimp only [eta]; positivity
  have hW_gt : 1 < W := discreteKernelMass_two_gt_one hdt_pos
  refine ⟨heta_pos, hW_gt.ne', hrk4, ?_⟩
  have hsqrt2_amp : Real.sqrt 2 * vdpLimitCycleAmp = 2 := by
    rw [vdpLimitCycleAmp_def, Real.mul_self_sqrt (by norm_num)]
  have hamp_pos : 0 < vdpLimitCycleAmp := vdpLimitCycleAmp_pos
  have hδ_rk4 : 2 * (1 / 4 : ℝ) < Real.sqrt 2 * vdpLimitCycleAmp := by rw [hsqrt2_amp]; norm_num
  have hδ_phi_simp : Real.sqrt 2 * (1 / 4 : ℝ) / vdpLimitCycleAmp = 1 / 4 := by
    rw [vdpLimitCycleAmp_def]; field_simp [show Real.sqrt 2 ≠ 0 by positivity]
  have hphi_step : ∀ j < 1 + 2,
      |phi (shortTimeGrid 0 dt (j + 1)) - phi (shortTimeGrid 0 dt j)| / eps +
        2 * Real.sqrt 2 * (1 / 4 : ℝ) / vdpLimitCycleAmp < Real.pi := fun j _ ↦ by
    have hdiff : phi (shortTimeGrid 0 dt (j + 1)) - phi (shortTimeGrid 0 dt j) = dt := by
      dsimp only [phi]; rw [shortTimeGrid_succ]; ring
    have hdiv_le : dt / eps ≤ 1 := (div_le_one heps).mpr hdt_le_eps
    have hterm2 : 2 * Real.sqrt 2 * (1 / 4 : ℝ) / vdpLimitCycleAmp = 1 / 2 := by
      rw [vdpLimitCycleAmp_def]; field_simp [show Real.sqrt 2 ≠ 0 by positivity]; ring
    rw [hdiff, abs_of_pos hdt_pos, hterm2]; linarith [Real.pi_gt_three]
  let I : Set ℝ := Set.Icc (0 : ℝ) (0 + max (1 : ℝ) 1)
  have hUI : UniqueDiffOn ℝ I := by
    rw [show I = Set.Icc 0 1 by dsimp only [I]; norm_num]; exact uniqueDiffOn_Icc zero_lt_one
  have hphi_c2_glob : ContDiff ℝ 2 phi := contDiff_id.sub contDiff_const
  have hMa : ∀ s ∈ I, |iteratedDerivWithin 2 a I s| ≤ 0 := fun s hs ↦ by
    rw [iteratedDerivWithin_eq_iteratedDeriv hUI contDiff_const.contDiffAt hs]
    simp [iteratedDeriv_const]
  have hMphi : ∀ s ∈ I, |iteratedDerivWithin 2 phi I s| ≤ 0 := fun s hs ↦ by
    rw [iteratedDerivWithin_eq_iteratedDeriv hUI hphi_c2_glob.contDiffAt hs,
      iteratedDeriv_succ, iteratedDeriv_one]
    have hd1 : deriv phi = fun _ ↦ (1 : ℝ) := funext fun x ↦
      ((hasDerivAt_id x).sub_const _).deriv
    rw [hd1, deriv_const, abs_zero]
  have heta_cast : eta = ((2 : ℕ) : ℝ) * dt := by dsimp only [eta]; norm_num
  have hsm_a : ∀ m : Fin (1 + 1),
      |vdpSmoothArray eta dt 2 (fun j ↦ a (shortTimeGrid 0 dt j)) m.1 -
          a (shortTimeGrid 0 dt (1 + m))| ≤ |W - 1| * vdpLimitCycleAmp := fun m ↦ by
    have haff := vdpSmoothArray_affine (t₀ := 0) (idx0 := 1) heta_pos.ne' rfl heta_cast
      vdpLimitCycleAmp 0 m.1
    have hfn : (fun j ↦ a (shortTimeGrid 0 dt j)) =
        fun j ↦ vdpLimitCycleAmp + 0 * shortTimeGrid 0 dt j := by ext j; dsimp only [a]; ring
    rw [hfn, haff]; dsimp only [a, W]
    rw [zero_mul, add_zero, show discreteKernelMass eta dt 2 * vdpLimitCycleAmp - vdpLimitCycleAmp =
      (discreteKernelMass eta dt 2 - 1) * vdpLimitCycleAmp by ring, abs_mul, abs_of_pos hamp_pos]
  have hsm_phi : ∀ m : Fin (1 + 1),
      |vdpSmoothArray eta dt 2 (fun j ↦ phi (shortTimeGrid 0 dt j)) m.1 -
          phi (shortTimeGrid 0 dt (1 + m))| ≤
        |W - 1| * (1 + |(mz : ℝ)| * (2 * Real.pi * eps)) := fun m ↦ by
    let c₀ : ℝ := -(mz : ℝ) * (2 * Real.pi * eps)
    have haff := vdpSmoothArray_affine (t₀ := 0) (idx0 := 1) heta_pos.ne' rfl heta_cast c₀ 1 m.1
    have hfn : (fun j ↦ phi (shortTimeGrid 0 dt j)) =
        fun j ↦ c₀ + 1 * shortTimeGrid 0 dt j := by ext j; dsimp only [phi, c₀]; ring
    have hval : c₀ + 1 * shortTimeGrid 0 dt (1 + m) = phi (shortTimeGrid 0 dt (1 + m)) := by
      dsimp only [phi, c₀]; ring
    rw [hfn, haff, hval]; dsimp only [W]
    rw [show discreteKernelMass eta dt 2 * phi (shortTimeGrid 0 dt (1 + m)) -
        phi (shortTimeGrid 0 dt (1 + m)) =
      (discreteKernelMass eta dt 2 - 1) * phi (shortTimeGrid 0 dt (1 + m)) by ring, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hm_le : ((1 + m.1 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast (by omega : 1 + m.1 ≤ 3)
    have hgrid_nn : 0 ≤ shortTimeGrid 0 dt (1 + m) := by rw [shortTimeGrid_apply]; positivity
    have hgrid_le : shortTimeGrid 0 dt (1 + m) ≤ 1 := by
      rw [shortTimeGrid_apply, zero_add]
      exact (mul_le_mul_of_nonneg_right hm_le hdt_pos.le).trans (by linarith)
    have h2pi_pos : 0 < 2 * Real.pi * eps := by positivity
    dsimp only [phi]
    calc
      |shortTimeGrid 0 dt (1 + m) - (mz : ℝ) * (2 * Real.pi * eps)|
          ≤ |shortTimeGrid 0 dt (1 + m)| + |(mz : ℝ) * (2 * Real.pi * eps)| := abs_sub _ _
      _ = shortTimeGrid 0 dt (1 + m) + |(mz : ℝ)| * (2 * Real.pi * eps) := by
            rw [abs_of_nonneg hgrid_nn, abs_mul, abs_of_pos h2pi_pos]
      _ ≤ 1 + |(mz : ℝ)| * (2 * Real.pi * eps) := by linarith
  have hphase0_mem : phi 0 / eps + (mz : ℝ) * (2 * Real.pi) ∈ Set.Ioc (-Real.pi) Real.pi := by
    rw [show phi 0 / eps + (mz : ℝ) * (2 * Real.pi) = 0 by
      dsimp only [phi]; field_simp [heps.ne']; ring]
    exact ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩
  have hwrap0 : findWrappedAngle (vdpAnsatz eps a phi 0 0) (-(vdpAnsatz eps a phi 0 1)) = 0 := by
    have harg : phi 0 / eps = 0 + ((-mz : ℤ) : ℝ) * (2 * Real.pi) := by
      dsimp only [phi]; push_cast; field_simp [heps.ne']; ring
    have hx0 : vdpAnsatz eps a phi 0 0 = 2 * Real.cos 0 := by
      rw [vdpAnsatz_zero, harg, Real.cos_add_int_mul_two_pi]; dsimp only [a]; rw [hsqrt2_amp]
    have hx1 : -(vdpAnsatz eps a phi 0 1) = 2 * Real.sin 0 := by
      rw [vdpAnsatz_one, harg, Real.sin_add_int_mul_two_pi, Real.sin_zero]; ring
    rw [hx0, hx1, findWrappedAngle_apply,
      Real.arctan2_mul_sin_cos zero_lt_two ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩]
  have hcut0 : |findWrappedAngle (vdpAnsatz eps a phi 0 0) (-(vdpAnsatz eps a phi 0 1))| +
      Real.sqrt 2 * (1 / 4 : ℝ) / vdpLimitCycleAmp < Real.pi := by
    rw [hwrap0, abs_zero, zero_add, hδ_phi_simp]; linarith [Real.pi_gt_three]
  have hmain := wkbStepVdp_error_bound
    (eps := eps) (dt := dt) (eta := eta) (dT := 1) (t₀ := 0) (L := 1)
    (a_min := vdpLimitCycleAmp) (Ma := 0) (Mphi := 0) (δ_rk4 := 1 / 4) (δ_prev := 0)
    (δ_sm_a := |W - 1| * vdpLimitCycleAmp)
    (δ_sm_phi := |W - 1| * (1 + |(mz : ℝ)| * (2 * Real.pi * eps)))
    (Ea := 0) (Ca := 0) (Ephi := 0) (Cphi := 0)
    (K_smooth := 2) (idx0 := 1) (K_av := 1) (stepIdx := 0) (mz := mz)
    (a := a) (phi := phi) (a_slow := a) (phi_slow := phi) (x₀ := x₀) (phiPrev := 0)
    heps hdt_pos heta_pos zero_lt_one zero_le_one rfl (by push_cast; linarith)
    hamp_pos hδ_rk4 hphi_step contDiffOn_const hphi_c2_glob.contDiffOn (fun _ _ ↦ le_rfl) hMa hMphi
    hrk4 hsm_a hsm_phi (Or.inl ⟨rfl, hphase0_mem, hcut0⟩) (by simp) (by simp)
  dsimp only [eta, W] at hmain ⊢
  have ha_abs : ∀ t : ℝ, |a t| = vdpLimitCycleAmp := fun _ ↦ abs_of_pos hamp_pos
  simp only [↓reduceIte, zero_add, Nat.cast_one, one_mul, hδ_phi_simp, ha_abs] at hmain
  exact hmain.trans_eq (by ring)

end VdpTimeStepping

attribute [nolint defsWithUnderscore]
  discreteKernelMass vdpSmoothArray wkbIntegrateVdp wkbPolarMacroStepVdp wkbStepVdp

end Papers.arxiv_2606_13807
