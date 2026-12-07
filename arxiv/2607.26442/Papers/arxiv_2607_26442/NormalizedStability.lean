module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Velimir Todorovski, Kwang Hak Kim,
   Alessandro Astolfi, Miroslav Krstic, "Global Exponential Stabilization of the Kinematic
   Bicycle Model of a Car in Polar Coordinates", arXiv:2607.26442 (v2),
   https://arxiv.org/abs/2607.26442. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Analysis.ODE.LyapunovComparison
public import Papers.arxiv_2607_26442.NormalizedDynamics

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Lyapunov Stability and Global Exponential Stabilization in Range-Normalized Coordinates

Formalizes Section 4.1 of *Global Exponential Stabilization of the Kinematic Bicycle Model of a Car
in Polar Coordinates* (`arXiv:2607.26442v2`): the quadratic Lyapunov function $V$ of `(24)`, the
exact open-loop and closed-loop time-derivative identities `(25)`–`(26)`, global existence and
uniqueness on $\mathbb{R}^4$, forward invariance of the open polar state space
$\mathcal{S} = \{\rho > 0\} \times \mathbb{R}^3$, Theorem 1 (`normalized_exp_stability`), and
Remark 1 ($\mathcal{KL}$ global exponential stability, coordinatewise decay, and the strict CLF
property).

## Main declarations

- `Papers.arxiv_2607_26442.lyapunovV`: quadratic Lyapunov function
  `V(Θ) = 1/2 * (ρ^2 + δ̄^2 + z̄^2 + v̄^2)` with norm comparison bounds on `polarStateNorm`.
- `Papers.arxiv_2607_26442.lyapunovV_deriv_openLoop`,
  `Papers.arxiv_2607_26442.lyapunovV_deriv_closedLoop`: exact open-loop and closed-loop
  Lyapunov derivative formulas `(25)` and `(26)`.
- `Papers.arxiv_2607_26442.decayRate`: exponential decay rate
  `λ = min(k₁, k₁(k₂ - 1), k₃, k₄)`.
- `Papers.arxiv_2607_26442.existsUnique_normalizedClosedLoop_sol`,
  `Papers.arxiv_2607_26442.isForwardInvariant_normalizedClosedLoop_polarStateSpace`,
  `Papers.arxiv_2607_26442.existsUnique_normalizedClosedLoop_sol_in_polarStateSpace`,
  `Papers.arxiv_2607_26442.existsUnique_polarClosedLoop_sol`: global existence, uniqueness, and
  forward invariance of $\mathcal{S}$.
- `Papers.arxiv_2607_26442.normalized_exp_stability_explicit`,
  `Papers.arxiv_2607_26442.normalized_exp_stability`: Theorem 1 (global exponential stability in
  range-normalized coordinates with `K = 2` and `λ = decayRate`).
- `Papers.arxiv_2607_26442.normalized_classKL_stability`,
  `Papers.arxiv_2607_26442.normalized_coords_exp_decay`,
  `Papers.arxiv_2607_26442.lyapunovV_is_strict_CLF`: Remark 1 consequences.

## Source correspondence

- Source: `CDC_Bicycle_Version2.tex` (`arXiv:2607.26442v2`),
  Section 4.1:
  - : `lyapunovV`, `lyapunovV_is_strict_CLF`.
  - : `lyapunovV_deriv_openLoop`.
  - : `lyapunovV_deriv_closedLoop`, `lyapunovV_deriv_closedLoop_le`.
  - ,
    : `normalized_exp_stability_explicit`,
    `normalized_exp_stability`.
  - Remark 1: `isForwardInvariant_normalizedClosedLoop_polarStateSpace`,
    `normalized_classKL_stability`, `normalized_coords_exp_decay`, `lyapunovV_is_strict_CLF`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_26442

open Filter Metric Set Topology

/-! ### Quadratic Lyapunov Function `V` and Norm Bounds -/

section LyapunovFunction

/-- Quadratic Lyapunov function `V(ρ, δ̄, z̄, v̄) = 1/2 * (ρ^2 + δ̄^2 + z̄^2 + v̄^2)` of `(24)`. -/
noncomputable def lyapunovV (Θ : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  (1 / 2 : ℝ) * (Θ.1 ^ 2 + Θ.2.1 ^ 2 + Θ.2.2.1 ^ 2 + Θ.2.2.2 ^ 2)

/-- Definitional unfolding of `lyapunovV`. -/
theorem lyapunovV_def (Θ : ℝ × ℝ × ℝ × ℝ) :
    lyapunovV Θ = (1 / 2 : ℝ) * (Θ.1 ^ 2 + Θ.2.1 ^ 2 + Θ.2.2.1 ^ 2 + Θ.2.2.2 ^ 2) := rfl

/-- Evaluation of `lyapunovV` on explicit coordinates. -/
@[simp]
theorem lyapunovV_apply (ρ δb zb vb : ℝ) :
    lyapunovV (ρ, δb, zb, vb) = (1 / 2 : ℝ) * (ρ ^ 2 + δb ^ 2 + zb ^ 2 + vb ^ 2) := rfl

/-- `lyapunovV` is nonnegative everywhere on `ℝ^4`. -/
theorem lyapunovV_nonneg (Θ : ℝ × ℝ × ℝ × ℝ) : 0 ≤ lyapunovV Θ := by
  rw [lyapunovV_def]
  positivity

/-- `lyapunovV Θ = 0` iff `Θ = 0`. -/
@[simp]
theorem lyapunovV_eq_zero_iff (Θ : ℝ × ℝ × ℝ × ℝ) : lyapunovV Θ = 0 ↔ Θ = 0 := by
  rcases Θ with ⟨ρ, δb, zb, vb⟩
  rw [lyapunovV_apply]
  constructor
  · intro h
    have hsum : ρ ^ 2 + δb ^ 2 + zb ^ 2 + vb ^ 2 = 0 := by linarith
    have hρ : ρ = 0 := by nlinarith [sq_nonneg ρ, sq_nonneg δb, sq_nonneg zb, sq_nonneg vb]
    have hδ : δb = 0 := by nlinarith [sq_nonneg ρ, sq_nonneg δb, sq_nonneg zb, sq_nonneg vb]
    have hz : zb = 0 := by nlinarith [sq_nonneg ρ, sq_nonneg δb, sq_nonneg zb, sq_nonneg vb]
    have hv : vb = 0 := by nlinarith [sq_nonneg ρ, sq_nonneg δb, sq_nonneg zb, sq_nonneg vb]
    simp [hρ, hδ, hz, hv]
  · intro h
    rcases Prod.ext_iff.mp h with ⟨h1, h234⟩
    rcases Prod.ext_iff.mp h234 with ⟨h2, h34⟩
    rcases Prod.ext_iff.mp h34 with ⟨h3, h4⟩
    dsimp only at h1 h2 h3 h4
    rw [h1, h2, h3, h4]
    norm_num

/-- `lyapunovV Θ > 0` whenever `Θ ≠ 0`. -/
theorem lyapunovV_pos_of_ne_zero {Θ : ℝ × ℝ × ℝ × ℝ} (hΘ : Θ ≠ 0) : 0 < lyapunovV Θ :=
  lt_of_le_of_ne (lyapunovV_nonneg Θ) (fun h ↦ hΘ ((lyapunovV_eq_zero_iff Θ).mp h.symm))

/-- Continuous linear map giving the Fréchet derivative of `lyapunovV` at `Θ`. -/
noncomputable def lyapunovVFDeriv (Θ : ℝ × ℝ × ℝ × ℝ) : (ℝ × ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  Θ.1 • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ) +
    Θ.2.1 • (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)) +
    Θ.2.2.1 • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))) +
    Θ.2.2.2 • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))

/-- Evaluation of `lyapunovVFDeriv Θ` on a tangent vector `d`. -/
@[simp]
theorem lyapunovVFDeriv_apply (Θ d : ℝ × ℝ × ℝ × ℝ) :
    lyapunovVFDeriv Θ d =
      Θ.1 * d.1 + Θ.2.1 * d.2.1 + Θ.2.2.1 * d.2.2.1 + Θ.2.2.2 * d.2.2.2 := by
  simp [lyapunovVFDeriv]

/-- `lyapunovV` has Fréchet derivative `lyapunovVFDeriv Θ` at every `Θ ∈ ℝ^4`. -/
theorem hasFDerivAt_lyapunovV (Θ : ℝ × ℝ × ℝ × ℝ) :
    HasFDerivAt lyapunovV (lyapunovVFDeriv Θ) Θ := by
  have c1 : HasFDerivAt (fun p : ℝ × ℝ × ℝ × ℝ ↦ p.1)
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)) Θ :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).hasFDerivAt
  have c2 : HasFDerivAt (fun p : ℝ × ℝ × ℝ × ℝ ↦ p.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))) Θ :=
    ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))).hasFDerivAt
  have c3 : HasFDerivAt (fun p : ℝ × ℝ × ℝ × ℝ ↦ p.2.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))))
      Θ :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))).hasFDerivAt
  have c4 : HasFDerivAt (fun p : ℝ × ℝ × ℝ × ℝ ↦ p.2.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))))
      Θ :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))).hasFDerivAt
  have hraw :=
    ((((c1.mul c1).add (c2.mul c2)).add (c3.mul c3)).add (c4.mul c4)).const_mul (1 / 2 : ℝ)
  refine (hraw.congr_of_eventuallyEq (Eventually.of_forall fun p ↦ ?_)).congr_fderiv ?_
  · simp [lyapunovV_def, sq]
  · rw [ContinuousLinearMap.ext_iff]
    intro d
    simp [lyapunovVFDeriv]
    ring

/-- Norm-comparison inequalities `(1 / 8) * |Θ|_{\mathcal{S}}^2 ≤ V(Θ)` and
`V(Θ) ≤ (1 / 2) * |Θ|_{\mathcal{S}}^2` whenever `0 ≤ Θ.1`. -/
theorem lyapunovV_sandwiched_by_polarStateNorm {Θ : ℝ × ℝ × ℝ × ℝ} (hρ : 0 ≤ Θ.1) :
    (1 / 8 : ℝ) * polarStateNorm Θ ^ 2 ≤ lyapunovV Θ ∧
      lyapunovV Θ ≤ (1 / 2 : ℝ) * polarStateNorm Θ ^ 2 := by
  rcases Θ with ⟨ρ, δb, zb, vb⟩
  dsimp only at hρ
  rw [polarStateNorm_apply, lyapunovV_apply]
  have hpow : |δb| ^ 2 + |zb| ^ 2 + |vb| ^ 2 = δb ^ 2 + zb ^ 2 + vb ^ 2 := by
    rw [sq_abs, sq_abs, sq_abs]
  have hsq : (ρ + |δb| + |zb| + |vb|) ^ 2 ≤ 4 * (ρ ^ 2 + δb ^ 2 + zb ^ 2 + vb ^ 2) := by
    have h1 := sq_nonneg (ρ - |δb|)
    have h2 := sq_nonneg (ρ - |zb|)
    have h3 := sq_nonneg (ρ - |vb|)
    have h4 := sq_nonneg (|δb| - |zb|)
    have h5 := sq_nonneg (|δb| - |vb|)
    have h6 := sq_nonneg (|zb| - |vb|)
    nlinarith
  have hup : ρ ^ 2 + δb ^ 2 + zb ^ 2 + vb ^ 2 ≤ (ρ + |δb| + |zb| + |vb|) ^ 2 := by
    nlinarith [abs_nonneg δb, abs_nonneg zb, abs_nonneg vb]
  constructor <;> linarith

/-- Sublevel sets of `lyapunovV` are contained in compact closed balls in `ℝ^4`. -/
theorem lyapunovV_sublevel_subset_closedBall (Θ₀ : ℝ × ℝ × ℝ × ℝ) :
    {Θ : ℝ × ℝ × ℝ × ℝ | lyapunovV Θ ≤ lyapunovV Θ₀} ⊆
      Metric.closedBall (0 : ℝ × ℝ × ℝ × ℝ) (Real.sqrt (2 * lyapunovV Θ₀)) := by
  intro Θ hΘ
  rw [Metric.mem_closedBall, dist_zero_right]
  have hΘle : Θ.1 ^ 2 + Θ.2.1 ^ 2 + Θ.2.2.1 ^ 2 + Θ.2.2.2 ^ 2 ≤ 2 * lyapunovV Θ₀ := by
    have hle : lyapunovV Θ ≤ lyapunovV Θ₀ := hΘ
    rw [lyapunovV_def] at hle
    linarith
  have hc1 : |Θ.1| ≤ Real.sqrt (2 * lyapunovV Θ₀) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg Θ.2.1, sq_nonneg Θ.2.2.1, sq_nonneg Θ.2.2.2])
  have hc2 : |Θ.2.1| ≤ Real.sqrt (2 * lyapunovV Θ₀) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg Θ.1, sq_nonneg Θ.2.2.1, sq_nonneg Θ.2.2.2])
  have hc3 : |Θ.2.2.1| ≤ Real.sqrt (2 * lyapunovV Θ₀) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg Θ.1, sq_nonneg Θ.2.1, sq_nonneg Θ.2.2.2])
  have hc4 : |Θ.2.2.2| ≤ Real.sqrt (2 * lyapunovV Θ₀) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg Θ.1, sq_nonneg Θ.2.1, sq_nonneg Θ.2.2.1])
  rw [Prod.norm_def, Prod.norm_def, Prod.norm_def]
  simp only [Real.norm_eq_abs]
  exact max_le hc1 (max_le hc2 (max_le hc3 hc4))

end LyapunovFunction

/-! ### Exact Open-Loop and Closed-Loop Lyapunov Derivative Identities -/

section LyapunovDerivatives

/-- Open-loop Lyapunov Lie derivative `(25)` along `normalizedOpenLoopField`. -/
theorem lyapunovV_deriv_openLoop (L k₁ k₂ tildeVarphi hatA varphi : ℝ)
    (Θ : ℝ × ℝ × ℝ × ℝ) :
    lyapunovVFDeriv Θ (normalizedOpenLoopField L k₁ k₂ tildeVarphi hatA varphi Θ) =
      -k₁ * Θ.1 ^ 2 - k₁ * (k₂ - 1) * Θ.2.1 ^ 2 +
        Θ.2.2.1 * (tildeVarphi +
          k₁ * normFactor (k₂ * Θ.1 * Θ.2.1) *
            psi1 (Θ.1 * Θ.2.2.1) (gammaOfNormalized k₂ Θ) * Θ.1 ^ 3 +
          k₁ * normFactor (k₂ * Θ.1 * Θ.2.1) *
            (psi2 (Θ.1 * Θ.2.2.1) (gammaOfNormalized k₂ Θ) -
              Θ.1 * Θ.2.1 * psi1 (Θ.1 * Θ.2.2.1) (gammaOfNormalized k₂ Θ)) * Θ.2.1) +
        Θ.2.2.2 * (hatA +
          (psi1 (Θ.1 * Θ.2.2.1) (gammaOfNormalized k₂ Θ) * Θ.1 ^ 2 * Θ.2.2.1 -
            Θ.1 / normFactor (k₂ * Θ.1 * Θ.2.1)) * Θ.1 +
          ((psi2 (Θ.1 * Θ.2.2.1) (gammaOfNormalized k₂ Θ) -
              Θ.1 * Θ.2.1 * psi1 (Θ.1 * Θ.2.2.1) (gammaOfNormalized k₂ Θ)) * Θ.2.2.1 +
            (1 - k₂) * Θ.2.1 / normFactor (k₂ * Θ.1 * Θ.2.1)) * Θ.2.1 -
          (varphi / L) * Θ.2.2.1) := by
  simp only [lyapunovVFDeriv_apply, normalizedOpenLoopField_def]
  ring

/-- Closed-loop Lyapunov Lie derivative `(26)` along `normalizedClosedLoopField`. -/
theorem lyapunovV_deriv_closedLoop (L k₁ k₂ k₃ k₄ : ℝ) (Θ : ℝ × ℝ × ℝ × ℝ) :
    lyapunovVFDeriv Θ (normalizedClosedLoopField L k₁ k₂ k₃ k₄ Θ) =
      -k₁ * Θ.1 ^ 2 - k₁ * (k₂ - 1) * Θ.2.1 ^ 2 - k₃ * Θ.2.2.1 ^ 2 - k₄ * Θ.2.2.2 ^ 2 := by
  rw [normalizedClosedLoopField_def, lyapunovV_deriv_openLoop]
  simp only [tildeVarphiLaw_def, closedLoopHatAccel_def, hatAccelLaw_def]
  ring

/-- Exponential decay rate `λ = min(k₁, min(k₁(k₂ - 1), min(k₃, k₄)))`. -/
def decayRate (k₁ k₂ k₃ k₄ : ℝ) : ℝ :=
  min k₁ (min (k₁ * (k₂ - 1)) (min k₃ k₄))

/-- Definitional unfolding of `decayRate`. -/
theorem decayRate_def (k₁ k₂ k₃ k₄ : ℝ) :
    decayRate k₁ k₂ k₃ k₄ = min k₁ (min (k₁ * (k₂ - 1)) (min k₃ k₄)) := rfl

/-- Positivity of `decayRate` under `k₁, k₃, k₄ > 0` and `k₂ > 1`. -/
theorem decayRate_pos {k₁ k₂ k₃ k₄ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 1 < k₂)
    (hk₃ : 0 < k₃) (hk₄ : 0 < k₄) : 0 < decayRate k₁ k₂ k₃ k₄ :=
  lt_min hk₁ (lt_min (mul_pos hk₁ (sub_pos.mpr hk₂)) (lt_min hk₃ hk₄))

/-- Differential dissipation inequality `∇V(Θ) · f(Θ) ≤ -2 λ V(Θ)`. -/
theorem lyapunovV_deriv_closedLoop_le (L : ℝ) {k₁ k₂ k₃ k₄ : ℝ}
    (Θ : ℝ × ℝ × ℝ × ℝ) :
    lyapunovVFDeriv Θ (normalizedClosedLoopField L k₁ k₂ k₃ k₄ Θ) ≤
      -(2 * decayRate k₁ k₂ k₃ k₄) * lyapunovV Θ := by
  rw [lyapunovV_deriv_closedLoop, lyapunovV_def]
  have h1 : decayRate k₁ k₂ k₃ k₄ ≤ k₁ := min_le_left _ _
  have h2 : decayRate k₁ k₂ k₃ k₄ ≤ k₁ * (k₂ - 1) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have h3 : decayRate k₁ k₂ k₃ k₄ ≤ k₃ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have h4 : decayRate k₁ k₂ k₃ k₄ ≤ k₄ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  nlinarith [sq_nonneg Θ.1, sq_nonneg Θ.2.1, sq_nonneg Θ.2.2.1, sq_nonneg Θ.2.2.2]

end LyapunovDerivatives

/-! ### Global Existence, Uniqueness, and Forward Invariance of $\mathcal{S}$ -/

section GlobalSolutionsAndInvariance

/-- Global existence and uniqueness of forward solutions to the closed-loop range-normalized ODE on
`ℝ^4` for any `t₀ : ℝ` and any initial condition `Θ₀ : ℝ^4`, provided `k₁, k₃, k₄ ≥ 0` and
`k₂ ≥ 1`. -/
theorem existsUnique_normalizedClosedLoop_sol {L k₁ k₂ k₃ k₄ : ℝ}
    (hk₁ : 0 ≤ k₁) (hk₂ : 1 ≤ k₂) (hk₃ : 0 ≤ k₃) (hk₄ : 0 ≤ k₄)
    (t₀ : ℝ) (Θ₀ : ℝ × ℝ × ℝ × ℝ) :
    ∃ Θ : ℝ → ℝ × ℝ × ℝ × ℝ,
      IsForwardODESolFrom (fun _ ↦ normalizedClosedLoopField L k₁ k₂ k₃ k₄) Set.univ t₀ Θ₀ Θ ∧
        ∀ Ψ : ℝ → ℝ × ℝ × ℝ × ℝ,
          IsForwardODESolFrom (fun _ ↦ normalizedClosedLoopField L k₁ k₂ k₃ k₄) Set.univ t₀ Θ₀ Ψ →
          EqOn Ψ Θ (Set.Ici t₀) := by
  have hdiss : ∀ Θ ∈ (Set.univ : Set (ℝ × ℝ × ℝ × ℝ)),
      lyapunovVFDeriv Θ (normalizedClosedLoopField L k₁ k₂ k₃ k₄ Θ) ≤ 0 := by
    intro Θ _
    rw [lyapunovV_deriv_closedLoop]
    have hk12 : 0 ≤ k₁ * (k₂ - 1) := mul_nonneg hk₁ (sub_nonneg.mpr hk₂)
    nlinarith [sq_nonneg Θ.1, sq_nonneg Θ.2.1, sq_nonneg Θ.2.2.1, sq_nonneg Θ.2.2.2]
  obtain ⟨y, hy, _, _, hy_uniq⟩ := ODE.exists_globalForwardODESol_of_lyapunov_hasFDerivAt
    (E := ℝ × ℝ × ℝ × ℝ) (v := normalizedClosedLoopField L k₁ k₂ k₃ k₄)
    (Ω := Set.univ) (K := Metric.closedBall (0 : ℝ × ℝ × ℝ × ℝ) (Real.sqrt (2 * lyapunovV Θ₀)))
    (x₀ := Θ₀) (V := lyapunovV) (V' := lyapunovVFDeriv)
    isOpen_univ (locallyLipschitz_normalizedClosedLoopField L k₁ k₂ k₃ k₄)
    (isCompact_closedBall _ _) (Set.subset_univ _) (Set.mem_univ Θ₀)
    (fun Θ hΘ ↦ lyapunovV_sublevel_subset_closedBall Θ₀ hΘ.2)
    (fun Θ _ ↦ hasFDerivAt_lyapunovV Θ) hdiss
  refine ⟨fun t ↦ y (t - t₀), ?_, ?_⟩
  · rw [isForwardODESolFrom_const_iff_shift]
    simpa [add_sub_cancel_left] using hy
  · intro Ψ hΨ t ht
    have hΨ_shift : ODE.IsGlobalForwardODESol (normalizedClosedLoopField L k₁ k₂ k₃ k₄)
        Set.univ Θ₀ (fun s ↦ Ψ (t₀ + s)) :=
      isForwardODESolFrom_const_iff_shift.mp hΨ
    have hs : 0 ≤ t - t₀ := sub_nonneg.mpr (Set.mem_Ici.mp ht)
    have heq := hy_uniq (fun s ↦ Ψ (t₀ + s)) hΨ_shift hs
    simpa [add_sub_cancel] using heq

private noncomputable def rhoIntegratingRate (k₁ k₂ : ℝ) (Θ : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  -k₁ + k₁ * normFactor (k₂ * Θ.1 * Θ.2.1) *
      psi1 (Θ.1 * Θ.2.2.1) (gammaOfNormalized k₂ Θ) * Θ.1 * Θ.2.2.1 +
    (psi1 (Θ.1 * Θ.2.2.1) (gammaOfNormalized k₂ Θ) * Θ.1 * Θ.2.2.1 -
      1 / normFactor (k₂ * Θ.1 * Θ.2.1)) * Θ.2.2.2

private lemma continuous_rhoIntegratingRate (k₁ k₂ : ℝ) :
    Continuous (rhoIntegratingRate k₁ k₂) := by
  have hc1 : Continuous (fun Θ : ℝ × ℝ × ℝ × ℝ ↦ Θ.1) := continuous_fst
  have hc2 : Continuous (fun Θ : ℝ × ℝ × ℝ × ℝ ↦ Θ.2.1) := continuous_fst.comp continuous_snd
  have hc3 : Continuous (fun Θ : ℝ × ℝ × ℝ × ℝ ↦ Θ.2.2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  have hc4 : Continuous (fun Θ : ℝ × ℝ × ℝ × ℝ ↦ Θ.2.2.2) :=
    continuous_snd.comp (continuous_snd.comp continuous_snd)
  have hN : Continuous (fun Θ : ℝ × ℝ × ℝ × ℝ ↦ normFactor (k₂ * Θ.1 * Θ.2.1)) :=
    contDiff_normFactor.continuous.comp ((continuous_const.mul hc1).mul hc2)
  have hγ : Continuous (gammaOfNormalized k₂) := (contDiff_gammaOfNormalized k₂).continuous
  have hp1 : Continuous (fun Θ : ℝ × ℝ × ℝ × ℝ ↦
      psi1 (Θ.1 * Θ.2.2.1) (gammaOfNormalized k₂ Θ)) :=
    contDiff_psi1.continuous.comp ((hc1.mul hc3).prodMk hγ)
  exact (continuous_const.add ((((continuous_const.mul hN).mul hp1).mul hc1).mul hc3)).add
    ((((hp1.mul hc1).mul hc3).sub
      (continuous_const.div hN (fun Θ ↦ normFactor_ne_zero _))).mul hc4)

/-- Integrating factor argument: if `Θ` solves `normalizedClosedLoopField` on `[t₀, ∞)` and
`0 < Θ₀.1`, then `0 < (Θ t).1` for all `t ≥ t₀`. -/
private lemma rho_integrating_factor_eq {L k₁ k₂ k₃ k₄ : ℝ} {t₀ : ℝ}
    {Θ₀ : ℝ × ℝ × ℝ × ℝ} {Θ : ℝ → ℝ × ℝ × ℝ × ℝ}
    (hΘ : IsForwardODESolFrom (fun _ ↦ normalizedClosedLoopField L k₁ k₂ k₃ k₄)
      Set.univ t₀ Θ₀ Θ) :
    ∀ t ∈ Set.Ici t₀,
      (Θ t).1 = Θ₀.1 * Real.exp (∫ s in t₀..t, rhoIntegratingRate k₁ k₂ (Θ s)) := by
  let g : ℝ → ℝ := fun s ↦ rhoIntegratingRate k₁ k₂ (Θ s)
  let Φ : ℝ → ℝ := fun t ↦ (Θ t).1 * Real.exp (-∫ s in t₀..t, g s)
  have hΘ_cont : ContinuousOn Θ (Set.Ici t₀) := fun s hs ↦
    (hΘ.2.2 s hs).continuousWithinAt
  have hg_cont : ContinuousOn g (Set.Ici t₀) :=
    (continuous_rhoIntegratingRate k₁ k₂).comp_continuousOn hΘ_cont
  have hΦ_deriv : ∀ t ∈ Set.Ici t₀, HasDerivWithinAt Φ 0 (Set.Ici t₀) t := by
    intro t ht
    have hΘt := hΘ.2.2 t ht
    have hρt : HasDerivWithinAt (fun u ↦ (Θ u).1)
        ((normalizedClosedLoopField L k₁ k₂ k₃ k₄ (Θ t)).1) (Set.Ici t₀) t :=
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt t hΘt
    have hρt_fac : HasDerivWithinAt (fun u ↦ (Θ u).1) ((Θ t).1 * g t) (Set.Ici t₀) t := by
      refine hρt.congr_deriv ?_
      change (normalizedClosedLoopField L k₁ k₂ k₃ k₄ (Θ t)).1 =
        (Θ t).1 * rhoIntegratingRate k₁ k₂ (Θ t)
      simp only [rhoIntegratingRate, normalizedClosedLoopField_def, normalizedOpenLoopField_def]
      ring
    have hI_deriv : HasDerivWithinAt (fun u ↦ ∫ s in t₀..u, g s) (g t) (Set.Ici t₀) t := by
      rcases (Set.mem_Ici.mp ht).eq_or_lt with rfl | hlt
      · exact intervalIntegral.integral_hasDerivWithinAt_right IntervalIntegrable.refl
          (s := Set.Ici t₀) (t := Set.Ioi t₀)
          ((hg_cont.mono Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin
            measurableSet_Ioi t₀)
          ((hg_cont t₀ (Set.mem_Ici.mpr le_rfl)).mono Set.Ioi_subset_Ici_self)
      · have hint : IntervalIntegrable g MeasureTheory.volume t₀ t :=
          (hg_cont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc hlt.le
        have hco : ContinuousAt g t :=
          hg_cont.continuousAt (mem_nhds_iff.mpr ⟨Set.Ioi t₀, Set.Ioi_subset_Ici_self,
            isOpen_Ioi, hlt⟩)
        have hm : StronglyMeasurableAtFilter g (nhds t) MeasureTheory.volume :=
          (hg_cont.mono Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t hlt
        exact (intervalIntegral.integral_hasDerivAt_right hint hm hco).hasDerivWithinAt
    have hexp_deriv : HasDerivWithinAt (fun u ↦ Real.exp (-∫ s in t₀..u, g s))
        (-g t * Real.exp (-∫ s in t₀..t, g s)) (Set.Ici t₀) t := by
      have hneg : HasDerivWithinAt (fun u ↦ -∫ s in t₀..u, g s) (-g t) (Set.Ici t₀) t :=
        hI_deriv.neg
      simpa only [mul_comm] using hneg.exp
    refine (hρt_fac.mul hexp_deriv).congr_deriv ?_
    ring
  intro t ht
  have hconst := (convex_Ici t₀).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hΦ_deriv
    (fun _ _ ↦ by simp) (Set.mem_Ici.mpr le_rfl) ht
  simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at hconst
  have hΦ₀ : Φ t₀ = Θ₀.1 := by
    simp [Φ, hΘ.1]
  have hmul : (Θ t).1 * Real.exp (-∫ s in t₀..t, g s) = Θ₀.1 := hconst.trans hΦ₀
  have hexp : Real.exp (∫ s in t₀..t, g s) * Real.exp (-∫ s in t₀..t, g s) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc (Θ t).1
      = ((Θ t).1 * Real.exp (-∫ s in t₀..t, g s)) * Real.exp (∫ s in t₀..t, g s) := by
          rw [mul_assoc, mul_comm (Real.exp (-∫ s in t₀..t, g s)), hexp, mul_one]
    _ = Θ₀.1 * Real.exp (∫ s in t₀..t, g s) := by rw [hmul]

/-- Integrating factor argument: if `Θ` solves `normalizedClosedLoopField` on `[t₀, ∞)` and
`0 < Θ₀.1`, then `0 < (Θ t).1` for all `t ≥ t₀`. -/
theorem normalizedClosedLoop_rho_pos {L k₁ k₂ k₃ k₄ : ℝ} {t₀ : ℝ}
    {Θ₀ : ℝ × ℝ × ℝ × ℝ} (hρ₀ : 0 < Θ₀.1) {Θ : ℝ → ℝ × ℝ × ℝ × ℝ}
    (hΘ : IsForwardODESolFrom (fun _ ↦ normalizedClosedLoopField L k₁ k₂ k₃ k₄)
      Set.univ t₀ Θ₀ Θ) :
    ∀ t ∈ Set.Ici t₀, 0 < (Θ t).1 := by
  intro t ht
  rw [rho_integrating_factor_eq hΘ t ht]
  exact mul_pos hρ₀ (Real.exp_pos _)

/-- Forward invariance of `polarStateSpace` under `normalizedClosedLoopField` (Remark 1). -/
theorem isForwardInvariant_normalizedClosedLoop_polarStateSpace (L k₁ k₂ k₃ k₄ : ℝ) :
    ODE.IsForwardInvariant (normalizedClosedLoopField L k₁ k₂ k₃ k₄) polarStateSpace := by
  intro Θ₀ hΘ₀ Θ hΘ t ht
  rw [mem_polarStateSpace_iff]
  exact normalizedClosedLoop_rho_pos hΘ₀ (isForwardODESolFrom_const_zero_iff.mpr hΘ) t ht

/-- Global existence and uniqueness of closed-loop range-normalized trajectories inside
`polarStateSpace` starting at any `Θ₀ ∈ polarStateSpace`. -/
theorem existsUnique_normalizedClosedLoop_sol_in_polarStateSpace
    {L k₁ k₂ k₃ k₄ : ℝ} (hk₁ : 0 ≤ k₁) (hk₂ : 1 ≤ k₂) (hk₃ : 0 ≤ k₃) (hk₄ : 0 ≤ k₄)
    (t₀ : ℝ) {Θ₀ : ℝ × ℝ × ℝ × ℝ} (hΘ₀ : Θ₀ ∈ polarStateSpace) :
    ∃ Θ : ℝ → ℝ × ℝ × ℝ × ℝ,
      IsForwardODESolFrom (fun _ ↦ normalizedClosedLoopField L k₁ k₂ k₃ k₄)
        polarStateSpace t₀ Θ₀ Θ ∧
        ∀ Ψ : ℝ → ℝ × ℝ × ℝ × ℝ,
          IsForwardODESolFrom (fun _ ↦ normalizedClosedLoopField L k₁ k₂ k₃ k₄)
            polarStateSpace t₀ Θ₀ Ψ →
          EqOn Ψ Θ (Set.Ici t₀) := by
  obtain ⟨Θ, hΘ, huniq⟩ := existsUnique_normalizedClosedLoop_sol (L := L) hk₁ hk₂ hk₃ hk₄ t₀ Θ₀
  have hmem : ∀ t ∈ Set.Ici t₀, Θ t ∈ polarStateSpace :=
    normalizedClosedLoop_rho_pos hΘ₀ hΘ
  refine ⟨Θ, ⟨hΘ.1, hmem, hΘ.2.2⟩, fun Ψ hΨ ↦
    huniq Ψ ⟨hΨ.1, fun _ _ ↦ Set.mem_univ _, hΨ.2.2⟩⟩

/-- Global existence and uniqueness of closed-loop polar trajectories `(2)` inside
`polarStateSpace` starting at any `q₀ ∈ polarStateSpace`. -/
theorem existsUnique_polarClosedLoop_sol
    {L k₁ k₂ k₃ k₄ : ℝ} (hL : L ≠ 0) (hk₁ : 0 < k₁) (hk₂ : 1 ≤ k₂) (hk₃ : 0 ≤ k₃) (hk₄ : 0 ≤ k₄)
    (t₀ : ℝ) {q₀ : ℝ × ℝ × ℝ × ℝ} (hq₀ : q₀ ∈ polarStateSpace) :
    ∃ q : ℝ → ℝ × ℝ × ℝ × ℝ,
      IsForwardODESolFrom (fun _ ↦ polarClosedLoopField L k₁ k₂ k₃ k₄)
        polarStateSpace t₀ q₀ q ∧
        ∀ p : ℝ → ℝ × ℝ × ℝ × ℝ,
          IsForwardODESolFrom (fun _ ↦ polarClosedLoopField L k₁ k₂ k₃ k₄)
            polarStateSpace t₀ q₀ p →
          EqOn p q (Set.Ici t₀) := by
  obtain ⟨Θ, hΘ, huniq⟩ := existsUnique_normalizedClosedLoop_sol_in_polarStateSpace
    (L := L) hk₁.le hk₂ hk₃ hk₄ t₀ (polarToNormalized_mem_polarStateSpace.mpr hq₀)
  have hq_raw := isForwardODESolFrom_polarClosedLoop_of_normalizedClosedLoop hL hk₁.ne' hΘ
  have hq0 : normalizedToPolar k₁ k₂ (Θ t₀) = q₀ := by
    rw [hΘ.1, normalizedToPolar_polarToNormalized (k₁ := k₁) (k₂ := k₂) hq₀]
  have hq : IsForwardODESolFrom (fun _ ↦ polarClosedLoopField L k₁ k₂ k₃ k₄)
      polarStateSpace t₀ q₀ (fun t ↦ normalizedToPolar k₁ k₂ (Θ t)) :=
    ⟨hq0, hq_raw.2.1, hq_raw.2.2⟩
  refine ⟨fun t ↦ normalizedToPolar k₁ k₂ (Θ t), hq, fun p hp t ht ↦ ?_⟩
  have hp_norm := isForwardODESolFrom_normalizedClosedLoop_of_polarClosedLoop hL hk₁.ne' hp
  have heq : polarToNormalized k₁ k₂ (p t) = Θ t :=
    huniq (fun u ↦ polarToNormalized k₁ k₂ (p u)) hp_norm ht
  have hpt : p t = normalizedToPolar k₁ k₂ (polarToNormalized k₁ k₂ (p t)) :=
    (normalizedToPolar_polarToNormalized (hp.2.1 t ht)).symm
  dsimp only
  rw [hpt, heq]

end GlobalSolutionsAndInvariance

/-! ### Theorem 1 and Remark 1: Global Exponential Stability in Range-Normalized Coordinates -/

section Theorem1AndRemark1

/-- Explicit Theorem 1 exponential decay bound: along every forward closed-loop solution `Θ`
of `(20)` in `ℝ^4` with `0 ≤ Θ₀.1`,
`|Θ(t)|_{\mathcal{S}} ≤ 2 |Θ₀|_{\mathcal{S}} e^{-λ (t - t₀)}` for all `t ≥ t₀`, where
`λ = decayRate k₁ k₂ k₃ k₄`. -/
theorem normalized_exp_stability_explicit {L k₁ k₂ k₃ k₄ : ℝ}
    {t₀ : ℝ} {Θ₀ : ℝ × ℝ × ℝ × ℝ} (hρ₀ : 0 ≤ Θ₀.1) {Θ : ℝ → ℝ × ℝ × ℝ × ℝ}
    (hΘ : IsForwardODESolFrom (fun _ ↦ normalizedClosedLoopField L k₁ k₂ k₃ k₄)
      Set.univ t₀ Θ₀ Θ) :
    ∀ t ≥ t₀, polarStateNorm (Θ t) ≤
      2 * polarStateNorm Θ₀ * Real.exp (-decayRate k₁ k₂ k₃ k₄ * (t - t₀)) := by
  let V : ℝ → ℝ := fun t ↦ lyapunovV (Θ t)
  let V' : ℝ → ℝ := fun t ↦
    lyapunovVFDeriv (Θ t) (normalizedClosedLoopField L k₁ k₂ k₃ k₄ (Θ t))
  have hV_cont : ContinuousOn V (Set.Ici t₀) := fun t ht ↦
    (hasFDerivAt_lyapunovV (Θ t)).continuousAt.continuousWithinAt.comp
      (hΘ.2.2 t ht).continuousWithinAt (Set.mapsTo_univ _ _)
  have hVd : ∀ s ∈ Set.Ici t₀, HasDerivWithinAt V (V' s) (Set.Ici s) s := fun s hs ↦
    (hasFDerivAt_lyapunovV (Θ s)).comp_hasDerivWithinAt s
      ((hΘ.2.2 s hs).mono (Set.Ici_subset_Ici.mpr hs))
  have hle : ∀ s ∈ Set.Ici t₀, V' s ≤ -(2 * decayRate k₁ k₂ k₃ k₄) * V s := fun s _ ↦
    lyapunovV_deriv_closedLoop_le L (Θ s)
  have hΘ_rho_nonneg : ∀ t ≥ t₀, 0 ≤ (Θ t).1 := by
    intro t ht
    rw [rho_integrating_factor_eq hΘ t ht]
    exact mul_nonneg hρ₀ (Real.exp_pos _).le
  intro t ht
  have hdecay := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hV_cont hVd hle ht
  have hlow := (lyapunovV_sandwiched_by_polarStateNorm (hΘ_rho_nonneg t ht)).1
  have hup := (lyapunovV_sandwiched_by_polarStateNorm hρ₀).2
  have hV_t₀ : V t₀ = lyapunovV Θ₀ := by simp [V, hΘ.1]
  rw [hV_t₀] at hdecay
  have hsq : polarStateNorm (Θ t) ^ 2 ≤
      (2 * polarStateNorm Θ₀ * Real.exp (-decayRate k₁ k₂ k₃ k₄ * (t - t₀))) ^ 2 := by
    have hexp_sq : Real.exp (-decayRate k₁ k₂ k₃ k₄ * (t - t₀)) ^ 2 =
        Real.exp (-(2 * decayRate k₁ k₂ k₃ k₄) * (t - t₀)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    calc polarStateNorm (Θ t) ^ 2
        ≤ 8 * V t := by linarith
      _ ≤ 8 * (lyapunovV Θ₀ * Real.exp (-(2 * decayRate k₁ k₂ k₃ k₄) * (t - t₀))) := by
          linarith
      _ ≤ 8 * ((1 / 2 : ℝ) * polarStateNorm Θ₀ ^ 2 *
            Real.exp (-(2 * decayRate k₁ k₂ k₃ k₄) * (t - t₀))) := by
          have hexp_nonneg : 0 ≤ Real.exp (-(2 * decayRate k₁ k₂ k₃ k₄) * (t - t₀)) :=
            (Real.exp_pos _).le
          nlinarith
      _ = (2 * polarStateNorm Θ₀ * Real.exp (-decayRate k₁ k₂ k₃ k₄ * (t - t₀))) ^ 2 := by
          rw [mul_pow, mul_pow, hexp_sq]
          ring
  have hnonneg_t : 0 ≤ polarStateNorm (Θ t) := polarStateNorm_nonneg (hΘ_rho_nonneg t ht)
  have hnonneg_rhs : 0 ≤ 2 * polarStateNorm Θ₀ * Real.exp (-decayRate k₁ k₂ k₃ k₄ * (t - t₀)) :=
    mul_nonneg (mul_nonneg zero_le_two (polarStateNorm_nonneg hρ₀)) (Real.exp_pos _).le
  calc polarStateNorm (Θ t)
      = Real.sqrt (polarStateNorm (Θ t) ^ 2) := (Real.sqrt_sq hnonneg_t).symm
    _ ≤ Real.sqrt ((2 * polarStateNorm Θ₀ * Real.exp (-decayRate k₁ k₂ k₃ k₄ * (t - t₀))) ^ 2) :=
        Real.sqrt_le_sqrt hsq
    _ = 2 * polarStateNorm Θ₀ * Real.exp (-decayRate k₁ k₂ k₃ k₄ * (t - t₀)) :=
        Real.sqrt_sq hnonneg_rhs

/-- Theorem 1 (`thm:normalized_coordinates_exp_stability`): for `k₁, k₃, k₄ > 0` and `k₂ > 1`,
there exist `K, λ > 0` such that every forward solution `Θ` of `(20)` in `polarStateSpace`
satisfies `|Θ(t)|_{\mathcal{S}} ≤ K |Θ₀|_{\mathcal{S}} e^{-λ (t - t₀)}` for all `t ≥ t₀`. -/
theorem normalized_exp_stability {L k₁ k₂ k₃ k₄ : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 1 < k₂) (hk₃ : 0 < k₃) (hk₄ : 0 < k₄) :
    ∃ K > (0 : ℝ), ∃ lam > (0 : ℝ), ∀ t₀ : ℝ, ∀ Θ₀ ∈ polarStateSpace,
      ∀ Θ : ℝ → ℝ × ℝ × ℝ × ℝ,
        IsForwardODESolFrom (fun _ ↦ normalizedClosedLoopField L k₁ k₂ k₃ k₄)
          polarStateSpace t₀ Θ₀ Θ →
        ∀ t ≥ t₀, polarStateNorm (Θ t) ≤ K * polarStateNorm Θ₀ * Real.exp (-lam * (t - t₀)) := by
  refine ⟨2, by norm_num, decayRate k₁ k₂ k₃ k₄, decayRate_pos hk₁ hk₂ hk₃ hk₄,
    fun t₀ Θ₀ hΘ₀ Θ hΘ t ht ↦ ?_⟩
  exact normalized_exp_stability_explicit hΘ₀.le
    ⟨hΘ.1, fun _ _ ↦ Set.mem_univ _, hΘ.2.2⟩ t ht

/-- Remark 1: class-$\mathcal{KL}$ characterization of global exponential stability of
`normalizedClosedLoopField` on `polarStateSpace` using `ODE.IsClassKL`. -/
theorem normalized_classKL_stability {L k₁ k₂ k₃ k₄ : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 1 < k₂) (hk₃ : 0 < k₃) (hk₄ : 0 < k₄) :
    ∃ β : ℝ → ℝ → ℝ, ODE.IsClassKL β ∧
      ∀ t₀ : ℝ, ∀ Θ₀ ∈ polarStateSpace, ∀ Θ : ℝ → ℝ × ℝ × ℝ × ℝ,
        IsForwardODESolFrom (fun _ ↦ normalizedClosedLoopField L k₁ k₂ k₃ k₄)
          polarStateSpace t₀ Θ₀ Θ →
        ∀ t ≥ t₀, polarStateNorm (Θ t) ≤ β (polarStateNorm Θ₀) (t - t₀) := by
  refine ⟨fun r s ↦ 2 * r * Real.exp (-decayRate k₁ k₂ k₃ k₄ * s),
    ODE.isClassKL_mul_exp zero_lt_two (decayRate_pos hk₁ hk₂ hk₃ hk₄),
    fun t₀ Θ₀ hΘ₀ Θ hΘ t ht ↦ ?_⟩
  exact normalized_exp_stability_explicit hΘ₀.le
    ⟨hΘ.1, fun _ _ ↦ Set.mem_univ _, hΘ.2.2⟩ t ht

/-- Remark 1: every normalized coordinate `ρ(t)`, `|δ̄(t)|`, `|z̄(t)|`, `|v̄(t)|` is individually
bounded by `2 |Θ₀|_{\mathcal{S}} e^{-λ (t - t₀)}` and therefore decays exponentially as `t → ∞`.
-/
theorem normalized_coords_exp_decay {L k₁ k₂ k₃ k₄ : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 1 < k₂) (hk₃ : 0 < k₃) (hk₄ : 0 < k₄)
    {t₀ : ℝ} {Θ₀ : ℝ × ℝ × ℝ × ℝ} (hΘ₀ : Θ₀ ∈ polarStateSpace) {Θ : ℝ → ℝ × ℝ × ℝ × ℝ}
    (hΘ : IsForwardODESolFrom (fun _ ↦ normalizedClosedLoopField L k₁ k₂ k₃ k₄)
      polarStateSpace t₀ Θ₀ Θ) :
    (∀ t ≥ t₀,
      (Θ t).1 ≤ 2 * polarStateNorm Θ₀ * Real.exp (-decayRate k₁ k₂ k₃ k₄ * (t - t₀)) ∧
      |(Θ t).2.1| ≤ 2 * polarStateNorm Θ₀ * Real.exp (-decayRate k₁ k₂ k₃ k₄ * (t - t₀)) ∧
      |(Θ t).2.2.1| ≤ 2 * polarStateNorm Θ₀ * Real.exp (-decayRate k₁ k₂ k₃ k₄ * (t - t₀)) ∧
      |(Θ t).2.2.2| ≤ 2 * polarStateNorm Θ₀ * Real.exp (-decayRate k₁ k₂ k₃ k₄ * (t - t₀))) ∧
      Tendsto Θ atTop (𝓝 0) := by
  have hbound : ∀ t ≥ t₀,
      (Θ t).1 ≤ 2 * polarStateNorm Θ₀ * Real.exp (-decayRate k₁ k₂ k₃ k₄ * (t - t₀)) ∧
      |(Θ t).2.1| ≤ 2 * polarStateNorm Θ₀ * Real.exp (-decayRate k₁ k₂ k₃ k₄ * (t - t₀)) ∧
      |(Θ t).2.2.1| ≤ 2 * polarStateNorm Θ₀ * Real.exp (-decayRate k₁ k₂ k₃ k₄ * (t - t₀)) ∧
      |(Θ t).2.2.2| ≤ 2 * polarStateNorm Θ₀ * Real.exp (-decayRate k₁ k₂ k₃ k₄ * (t - t₀)) := by
    intro t ht
    have hnorm := normalized_exp_stability_explicit hΘ₀.le
      ⟨hΘ.1, fun _ _ ↦ Set.mem_univ _, hΘ.2.2⟩ t ht
    have hcoords := coords_le_polarStateNorm (hΘ.2.1 t ht).le
    exact ⟨hcoords.1.trans hnorm, hcoords.2.1.trans hnorm, hcoords.2.2.1.trans hnorm,
      hcoords.2.2.2.trans hnorm⟩
  refine ⟨hbound, ?_⟩
  have hlam := decayRate_pos hk₁ hk₂ hk₃ hk₄
  have htend : Tendsto
      (fun t : ℝ ↦ 2 * polarStateNorm Θ₀ * Real.exp (-decayRate k₁ k₂ k₃ k₄ * (t - t₀)))
      atTop (𝓝 0) := by
    have hlin : Tendsto (fun t : ℝ ↦ -decayRate k₁ k₂ k₃ k₄ * (t - t₀)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam)
        (Filter.tendsto_atTop_add_const_right atTop (-t₀) tendsto_id)
    simpa only [Function.comp_def, mul_zero] using
      (Real.tendsto_exp_atBot.comp hlin).const_mul (2 * polarStateNorm Θ₀)
  have h01 : Tendsto (fun t ↦ (Θ t).1) atTop (𝓝 0) :=
    squeeze_zero'
      (by filter_upwards [eventually_ge_atTop t₀] with t ht; exact (hΘ.2.1 t ht).le)
      (by filter_upwards [eventually_ge_atTop t₀] with t ht; exact (hbound t ht).1) htend
  have h02 : Tendsto (fun t ↦ (Θ t).2.1) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero'
      (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (by filter_upwards [eventually_ge_atTop t₀] with t ht; exact (hbound t ht).2.1) htend
  have h03 : Tendsto (fun t ↦ (Θ t).2.2.1) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero'
      (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (by filter_upwards [eventually_ge_atTop t₀] with t ht; exact (hbound t ht).2.2.1) htend
  have h04 : Tendsto (fun t ↦ (Θ t).2.2.2) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero'
      (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (by filter_upwards [eventually_ge_atTop t₀] with t ht; exact (hbound t ht).2.2.2) htend
  exact h01.prodMk_nhds (h02.prodMk_nhds (h03.prodMk_nhds h04))

/-- Remark 1: `lyapunovV` is a global strict control Lyapunov function (CLF) for the open-loop
range-normalized system `(20)` on `polarStateSpace`, with quadratic class-$\mathcal{K}_\infty$
bounds in `|Θ|_{\mathcal{S}}` and strict negativity of `inf_{φ̃, â} ∇V(Θ) · f(Θ, φ̃, â)`. -/
theorem lyapunovV_is_strict_CLF (L k₁ k₂ : ℝ) (hk₁ : 0 < k₁) (hk₂ : 1 < k₂) :
    ODE.IsClassKInf (fun r ↦ (1 / 8 : ℝ) * r ^ 2) ∧
      ODE.IsClassKInf (fun r ↦ (1 / 2 : ℝ) * r ^ 2) ∧
      (∀ Θ ∈ polarStateSpace,
        (1 / 8 : ℝ) * polarStateNorm Θ ^ 2 ≤ lyapunovV Θ ∧
          lyapunovV Θ ≤ (1 / 2 : ℝ) * polarStateNorm Θ ^ 2) ∧
      ∀ Θ ∈ polarStateSpace, ∃ tildeVarphi hatA : ℝ,
        lyapunovVFDeriv Θ (normalizedOpenLoopField L k₁ k₂ tildeVarphi hatA
          (steeringLaw L k₁ k₂ tildeVarphi Θ) Θ) < 0 := by
  refine ⟨(ODE.isClassKInf_pow (n := 2) (by decide)).const_mul (by norm_num),
    (ODE.isClassKInf_pow (n := 2) (by decide)).const_mul (by norm_num),
    fun Θ hΘ ↦ lyapunovV_sandwiched_by_polarStateNorm hΘ.le,
    fun Θ hΘ ↦ ⟨tildeVarphiLaw k₁ k₂ 1 Θ, closedLoopHatAccel L k₁ k₂ 1 1 Θ, ?_⟩⟩
  change lyapunovVFDeriv Θ (normalizedClosedLoopField L k₁ k₂ 1 1 Θ) < 0
  rw [lyapunovV_deriv_closedLoop]
  have hρpos : 0 < Θ.1 := hΘ
  have hk12 : 0 < k₁ * (k₂ - 1) := mul_pos hk₁ (sub_pos.mpr hk₂)
  nlinarith [sq_pos_of_pos hρpos, sq_nonneg Θ.2.1, sq_nonneg Θ.2.2.1, sq_nonneg Θ.2.2.2]

end Theorem1AndRemark1

end Papers.arxiv_2607_26442
