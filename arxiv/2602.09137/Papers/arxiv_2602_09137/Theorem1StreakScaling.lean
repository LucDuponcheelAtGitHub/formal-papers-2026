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

public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Papers.arxiv_2602_09137.ChannelOperators
public import Papers.arxiv_2602_09137.SquireBasisCompactness
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt

/-!
# Theorem 1: Streamwise-Constant Streak Scaling, Reynolds Cascade, and SVD Projection

Formalization of Theorem 1 (`\label{thm1}`, `\label{eq.ss-kx0-eps2}`, `\label{eq.psi-u-eps2}`,
`\label{eq.psis-us-eps2}`, `\label{eq.us1-us2-eps2}`), the Reynolds-number cascade factorization
(Figure 10), cross-sectional `L²` operator-norm bounds, and the resolvent SVD projection expansion
(`\label{eq:proj1}`) of Dušan Božić, Anubhav Dwivedi, and Mihailo R. Jovanović
(`arXiv:2602.09137v3`), under standard Lean axioms.

## Main declarations

* Theorem 1, Reynolds scaling, cascade, bounds, and SVD projection (`thm1`, `eq:proj1`):
  `steadyStreamFn2kz`, `steadyStreakLiftUp2kz`, `poiseuilleSteadyStreakLiftUp2kz`,
  `steadyStreakDirect2kz`, `steadyStreak2kz`, `poiseuilleSteadyStreak2kz`,
  `theorem1_steady_streak_solution`, `theorem1_poiseuille_steady_streak_solution`,
  `steadyStreak_cascade_factorization`, `norm_steadyStreakLiftUp2kz_le`,
  `svdProjCoeff`, `svd_projection_expansion`, `compact_svd_projection_expansion`,
  `isCompactOperator_squireInv`, `isCompactOperator_osInv`,
  `isCompactOperator_poiseuilleSteadyStreakOp`, `poiseuilleSteadyStreakOp`,
  `poiseuilleSteadyStreakOp_svd_projection`.

## Source correspondence

* Section 3.3 (`\label{thm1}`, `\label{eq.ss-kx0-eps2}`, `\label{eq.psi-u-eps2}`–
  `\label{eq.us1-us2-eps2}`, `\label{eq:proj1}`, Figure 10) of `arXiv:2602.09137v3`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2602_09137

open Complex Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ENNReal InnerProductSpace Interval Topology

/-! ### Section 1: Theorem 1, Reynolds Scaling, Cascade, Bounds, and SVD Projection -/

section Theorem1AndScaling

/-- Steady `O(ε²)` streamfunction harmonic `ψ_{s, 2k_z}^{(2)} = -Re L_{2k_z}^{-1} d_{ψ, 2k_z}`
(`eq.psis-us-eps2`). -/
def steadyStreamFn2kz (Re k_z : ℝ) (dPsi2kz : TauCeti.PDE.ChannelStokes.CrossSectionL2) :
    TauCeti.PDE.ChannelStokes.CrossSectionL2 :=
  (-Re : ℂ) • osInv (2 * k_z) dPsi2kz

/-- Evaluation formula for `steadyStreamFn2kz`. -/
theorem steadyStreamFn2kz_apply (Re k_z : ℝ) (dPsi2kz : TauCeti.PDE.ChannelStokes.CrossSectionL2) :
    steadyStreamFn2kz Re k_z dPsi2kz = (-Re : ℂ) • osInv (2 * k_z) dPsi2kz := rfl

/-- Lift-up contribution `u_{s1, 2k_z}^{(2)} = Re² S_{2k_z}^{-1} C_{p, 2k_z} L_{2k_z}^{-1} d_ψ`
for a general base shear derivative `U'` (`eq.us1-us2-eps2`). -/
def steadyStreakLiftUp2kz (Re : ℝ) (U' : ℝ → ℝ) (k_z : ℝ)
    (hU' : ContinuousOn U' (Set.Icc (-1 : ℝ) 1)) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |-(2 * k_z) * U' y| ≤ C)
    (dPsi2kz : TauCeti.PDE.ChannelStokes.CrossSectionL2) :
    TauCeti.PDE.ChannelStokes.CrossSectionL2 :=
  (Re ^ 2 : ℂ) • squireInv (2 * k_z)
    (liftUpCoupling U' (2 * k_z) hU' C hC hb (osInv (2 * k_z) dPsi2kz))

/-- Evaluation formula for `steadyStreakLiftUp2kz`. -/
theorem steadyStreakLiftUp2kz_apply (Re : ℝ) (U' : ℝ → ℝ) (k_z : ℝ)
    (hU' : ContinuousOn U' (Set.Icc (-1 : ℝ) 1)) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |-(2 * k_z) * U' y| ≤ C)
    (dPsi2kz : TauCeti.PDE.ChannelStokes.CrossSectionL2) :
    steadyStreakLiftUp2kz Re U' k_z hU' C hC hb dPsi2kz =
      (Re ^ 2 : ℂ) • squireInv (2 * k_z)
        (liftUpCoupling U' (2 * k_z) hU' C hC hb (osInv (2 * k_z) dPsi2kz)) := rfl

/-- Poiseuille lift-up streak contribution `u_{s1, 2k_z}^{(2)}` (`eq.us1-us2-eps2`). -/
def poiseuilleSteadyStreakLiftUp2kz (Re k_z : ℝ)
    (dPsi2kz : TauCeti.PDE.ChannelStokes.CrossSectionL2) :
    TauCeti.PDE.ChannelStokes.CrossSectionL2 :=
  (Re ^ 2 : ℂ) • squireInv (2 * k_z) (poiseuilleLiftUp (2 * k_z) (osInv (2 * k_z) dPsi2kz))

/-- Evaluation formula for `poiseuilleSteadyStreakLiftUp2kz`. -/
theorem poiseuilleSteadyStreakLiftUp2kz_apply (Re k_z : ℝ)
    (dPsi2kz : TauCeti.PDE.ChannelStokes.CrossSectionL2) :
    poiseuilleSteadyStreakLiftUp2kz Re k_z dPsi2kz =
      (Re ^ 2 : ℂ) • squireInv (2 * k_z) (poiseuilleLiftUp (2 * k_z) (osInv (2 * k_z) dPsi2kz)) :=
  rfl

/-- Direct streamwise forcing streak contribution `u_{s2, 2k_z}^{(2)} = -Re S_{2k_z}^{-1} d_u`
(`eq.us1-us2-eps2`). -/
def steadyStreakDirect2kz (Re k_z : ℝ) (dU2kz : TauCeti.PDE.ChannelStokes.CrossSectionL2) :
    TauCeti.PDE.ChannelStokes.CrossSectionL2 :=
  (-Re : ℂ) • squireInv (2 * k_z) dU2kz

/-- Evaluation formula for `steadyStreakDirect2kz`. -/
theorem steadyStreakDirect2kz_apply (Re k_z : ℝ)
    (dU2kz : TauCeti.PDE.ChannelStokes.CrossSectionL2) :
    steadyStreakDirect2kz Re k_z dU2kz = (-Re : ℂ) • squireInv (2 * k_z) dU2kz := rfl

/-- Total steady `O(ε²)` streak response `u_{s, 2k_z}^{(2)} = u_{s1, 2k_z}^{(2)} +
u_{s2, 2k_z}^{(2)}` (`eq.psi-u-eps2`). -/
def steadyStreak2kz (Re : ℝ) (U' : ℝ → ℝ) (k_z : ℝ)
    (hU' : ContinuousOn U' (Set.Icc (-1 : ℝ) 1)) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |-(2 * k_z) * U' y| ≤ C)
    (dPsi2kz dU2kz : TauCeti.PDE.ChannelStokes.CrossSectionL2) :
    TauCeti.PDE.ChannelStokes.CrossSectionL2 :=
  steadyStreakLiftUp2kz Re U' k_z hU' C hC hb dPsi2kz + steadyStreakDirect2kz Re k_z dU2kz

/-- Evaluation formula for `steadyStreak2kz`. -/
theorem steadyStreak2kz_apply (Re : ℝ) (U' : ℝ → ℝ) (k_z : ℝ)
    (hU' : ContinuousOn U' (Set.Icc (-1 : ℝ) 1)) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |-(2 * k_z) * U' y| ≤ C)
    (dPsi2kz dU2kz : TauCeti.PDE.ChannelStokes.CrossSectionL2) :
    steadyStreak2kz Re U' k_z hU' C hC hb dPsi2kz dU2kz =
      steadyStreakLiftUp2kz Re U' k_z hU' C hC hb dPsi2kz +
        steadyStreakDirect2kz Re k_z dU2kz := rfl

/-- Total steady `O(ε²)` streak response for Poiseuille channel flow (`eq.psi-u-eps2`). -/
def poiseuilleSteadyStreak2kz (Re k_z : ℝ)
    (dPsi2kz dU2kz : TauCeti.PDE.ChannelStokes.CrossSectionL2) :
    TauCeti.PDE.ChannelStokes.CrossSectionL2 :=
  poiseuilleSteadyStreakLiftUp2kz Re k_z dPsi2kz + steadyStreakDirect2kz Re k_z dU2kz

/-- Evaluation formula for `poiseuilleSteadyStreak2kz`. -/
theorem poiseuilleSteadyStreak2kz_apply (Re k_z : ℝ)
    (dPsi2kz dU2kz : TauCeti.PDE.ChannelStokes.CrossSectionL2) :
    poiseuilleSteadyStreak2kz Re k_z dPsi2kz dU2kz =
      poiseuilleSteadyStreakLiftUp2kz Re k_z dPsi2kz + steadyStreakDirect2kz Re k_z dU2kz := rfl

/-- **Theorem 1** (`\label{thm1}`, `eq.ss-kx0-eps2`, `eq.psis-us-eps2`–`eq.us1-us2-eps2`): for
`Re ≠ 0`, `k_z : ℝ`, and cross-sectional forcings `(dPsi2kz, dU2kz)`, the steady
streamwise-constant Orr–Sommerfeld/Squire system admits a unique solution
`(ψ, u) ∈ H₀²(-1, 1; ℂ) × H₀¹(-1, 1; ℂ)` with `u ∈ H²(-1, 1; ℂ)`, and its `L²` embeddings are
given explicitly by `steadyStreamFn2kz` and `steadyStreak2kz`. -/
theorem theorem1_steady_streak_solution {Re : ℝ} (hRe : Re ≠ 0) (U' : ℝ → ℝ) (k_z : ℝ)
    (hU' : ContinuousOn U' (Set.Icc (-1 : ℝ) 1)) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |-(2 * k_z) * U' y| ≤ C)
    (dPsi2kz dU2kz : TauCeti.PDE.ChannelStokes.CrossSectionL2) :
    (∃! sol : TauCeti.PDE.ChannelStokes.H2ZeroComplex ×
        TauCeti.PDE.ChannelStokes.H1ZeroComplex,
      (∀ v : TauCeti.PDE.ChannelStokes.H2ZeroComplex,
        ((1 / Re : ℝ) : ℂ) * ⟪osLapMap (2 * k_z) sol.1, osLapMap (2 * k_z) v⟫_ℂ +
          ⟪dPsi2kz, osLapMap (2 * k_z) v⟫_ℂ = 0) ∧
      TauCeti.PDE.ChannelStokes.IsInH2Interval sol.2.1 ∧
      (∀ᵐ y ∂(volume.restrict (Set.Ioo (-1 : ℝ) 1)),
        ((1 / Re : ℝ) : ℂ) * (deriv (deriv sol.2.1) y -
          ((2 * k_z : ℝ) : ℂ) ^ 2 * sol.2.1 y) +
          (liftUpCoupling U' (2 * k_z) hU' C hC hb
            (h2ZeroToCrossL2 sol.1) : ℝ → ℂ) y +
          (dU2kz : ℝ → ℂ) y = 0)) ∧
    (∀ sol : TauCeti.PDE.ChannelStokes.H2ZeroComplex ×
        TauCeti.PDE.ChannelStokes.H1ZeroComplex,
      (∀ v : TauCeti.PDE.ChannelStokes.H2ZeroComplex,
        ((1 / Re : ℝ) : ℂ) * ⟪osLapMap (2 * k_z) sol.1, osLapMap (2 * k_z) v⟫_ℂ +
          ⟪dPsi2kz, osLapMap (2 * k_z) v⟫_ℂ = 0) ∧
      TauCeti.PDE.ChannelStokes.IsInH2Interval sol.2.1 ∧
      (∀ᵐ y ∂(volume.restrict (Set.Ioo (-1 : ℝ) 1)),
        ((1 / Re : ℝ) : ℂ) * (deriv (deriv sol.2.1) y -
          ((2 * k_z : ℝ) : ℂ) ^ 2 * sol.2.1 y) +
          (liftUpCoupling U' (2 * k_z) hU' C hC hb
            (h2ZeroToCrossL2 sol.1) : ℝ → ℂ) y +
          (dU2kz : ℝ → ℂ) y = 0) →
      h2ZeroToCrossL2 sol.1 = steadyStreamFn2kz Re k_z dPsi2kz ∧
      h1ZeroToCrossL2 sol.2 =
        steadyStreak2kz Re U' k_z hU' C hC hb dPsi2kz dU2kz) := by
  have hReC : (Re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hRe
  let ψ0 : TauCeti.PDE.ChannelStokes.H2ZeroComplex := (-Re : ℂ) • osInvH2 (2 * k_z) dPsi2kz
  let rhs : TauCeti.PDE.ChannelStokes.CrossSectionL2 :=
    (-Re : ℂ) • (liftUpCoupling U' (2 * k_z) hU' C hC hb (h2ZeroToCrossL2 ψ0) + dU2kz)
  let u0 : TauCeti.PDE.ChannelStokes.H1ZeroComplex := squireInvH1 (2 * k_z) rhs
  have hψ_weak : ∀ v : TauCeti.PDE.ChannelStokes.H2ZeroComplex,
      ((1 / Re : ℝ) : ℂ) * ⟪osLapMap (2 * k_z) ψ0, osLapMap (2 * k_z) v⟫_ℂ +
        ⟪dPsi2kz, osLapMap (2 * k_z) v⟫_ℂ = 0 := by
    intro v
    have hs := osInvH2_spec (2 * k_z) dPsi2kz v
    have hconj : starRingEnd ℂ (-Re : ℂ) = (-Re : ℂ) := by simp
    rw [map_smul, inner_smul_left, hconj, hs]
    push_cast; field_simp [hReC]; ring
  have hu_ae : ∀ᵐ y ∂(volume.restrict (Set.Ioo (-1 : ℝ) 1)),
      ((1 / Re : ℝ) : ℂ) * (deriv (deriv u0.1) y - ((2 * k_z : ℝ) : ℂ) ^ 2 * u0.1 y) +
        (liftUpCoupling U' (2 * k_z) hU' C hC hb (h2ZeroToCrossL2 ψ0) : ℝ → ℂ) y +
        (dU2kz : ℝ → ℂ) y = 0 := by
    filter_upwards [squireInvH1_ae_eq (2 * k_z) rhs,
      MeasureTheory.Lp.coeFn_smul (-Re : ℂ)
        (liftUpCoupling U' (2 * k_z) hU' C hC hb (h2ZeroToCrossL2 ψ0) + dU2kz),
      MeasureTheory.Lp.coeFn_add
        (liftUpCoupling U' (2 * k_z) hU' C hC hb (h2ZeroToCrossL2 ψ0)) dU2kz]
      with y hy1 hy2 hy3
    rw [hy2, Pi.smul_apply, smul_eq_mul, hy3, Pi.add_apply] at hy1
    change deriv (deriv u0.1) y - ((2 * k_z : ℝ) : ℂ) ^ 2 * u0.1 y =
      (-Re : ℂ) * ((liftUpCoupling U' (2 * k_z) hU' C hC hb (h2ZeroToCrossL2 ψ0) : ℝ → ℂ) y +
        (dU2kz : ℝ → ℂ) y) at hy1
    rw [hy1]
    push_cast; field_simp [hReC]; ring
  have huniq : ∀ sol : TauCeti.PDE.ChannelStokes.H2ZeroComplex ×
      TauCeti.PDE.ChannelStokes.H1ZeroComplex,
      (∀ v, ((1 / Re : ℝ) : ℂ) * ⟪osLapMap (2 * k_z) sol.1, osLapMap (2 * k_z) v⟫_ℂ +
        ⟪dPsi2kz, osLapMap (2 * k_z) v⟫_ℂ = 0) ∧
      TauCeti.PDE.ChannelStokes.IsInH2Interval sol.2.1 ∧
      (∀ᵐ y ∂(volume.restrict (Set.Ioo (-1 : ℝ) 1)),
        ((1 / Re : ℝ) : ℂ) * (deriv (deriv sol.2.1) y - ((2 * k_z : ℝ) : ℂ) ^ 2 * sol.2.1 y) +
          (liftUpCoupling U' (2 * k_z) hU' C hC hb (h2ZeroToCrossL2 sol.1) : ℝ → ℂ) y +
          (dU2kz : ℝ → ℂ) y = 0) → sol = (ψ0, u0) := by
    rintro ⟨ψ, u⟩ ⟨hψ, hu2, hu⟩
    have hψ_eq : ψ = ψ0 := by
      have hψ_spec : ∀ v, ⟪osLapMap (2 * k_z) ψ, osLapMap (2 * k_z) v⟫_ℂ =
          ⟪(-Re : ℂ) • dPsi2kz, osLapMap (2 * k_z) v⟫_ℂ := by
        intro v
        have hv := hψ v
        have hconj : starRingEnd ℂ (-Re : ℂ) = (-Re : ℂ) := by simp
        rw [inner_smul_left, hconj]
        have h1 := congrArg (fun z : ℂ ↦ (Re : ℂ) * z) hv
        simp only [mul_add, mul_zero, ← mul_assoc] at h1
        have hRR : (Re : ℂ) * ((1 / Re : ℝ) : ℂ) = 1 := by push_cast; field_simp [hReC]
        rw [hRR, one_mul] at h1
        linear_combination h1
      calc ψ = osInvH2 (2 * k_z) ((-Re : ℂ) • dPsi2kz) := osInvH2_unique _ _ hψ_spec
        _ = ψ0 := map_smul _ _ _
    subst hψ_eq
    have hu_eq : u = u0 := by
      refine squireInvH1_unique (2 * k_z) rhs hu2 ?_
      filter_upwards [hu,
        MeasureTheory.Lp.coeFn_smul (-Re : ℂ)
          (liftUpCoupling U' (2 * k_z) hU' C hC hb (h2ZeroToCrossL2 ψ0) + dU2kz),
        MeasureTheory.Lp.coeFn_add
          (liftUpCoupling U' (2 * k_z) hU' C hC hb (h2ZeroToCrossL2 ψ0)) dU2kz]
        with y hy1 hy2 hy3
      rw [hy2, Pi.smul_apply, smul_eq_mul, hy3, Pi.add_apply]
      have h1 := congrArg (fun z : ℂ ↦ (Re : ℂ) * z) hy1
      simp only [mul_add, mul_zero, ← mul_assoc] at h1
      have hRR : (Re : ℂ) * ((1 / Re : ℝ) : ℂ) = 1 := by push_cast; field_simp [hReC]
      rw [hRR, one_mul] at h1
      linear_combination h1
    exact Prod.ext rfl hu_eq
  refine ⟨⟨(ψ0, u0), ⟨hψ_weak, squireInvH1_isInH2 (2 * k_z) rhs, hu_ae⟩, huniq⟩, ?_⟩
  intro sol hsol
  rw [huniq sol hsol]
  have hψ_l2 : h2ZeroToCrossL2 ψ0 = (-Re : ℂ) • osInv (2 * k_z) dPsi2kz := by
    simp only [ψ0, map_smul, osInv_apply]
  refine ⟨by rw [hψ_l2, steadyStreamFn2kz], ?_⟩
  change squireInv (2 * k_z) rhs = steadyStreak2kz Re U' k_z hU' C hC hb dPsi2kz dU2kz
  simp only [rhs, hψ_l2, map_add, map_smul, smul_add, smul_smul,
    steadyStreak2kz, steadyStreakLiftUp2kz, steadyStreakDirect2kz]
  congr 1; congr 1; ring

/-- Specialization of `theorem1_steady_streak_solution` to Poiseuille channel flow (`thm1`). -/
theorem theorem1_poiseuille_steady_streak_solution {Re : ℝ} (hRe : Re ≠ 0) (k_z : ℝ)
    (dPsi2kz dU2kz : TauCeti.PDE.ChannelStokes.CrossSectionL2) :
    (∃! sol : TauCeti.PDE.ChannelStokes.H2ZeroComplex ×
        TauCeti.PDE.ChannelStokes.H1ZeroComplex,
      (∀ v : TauCeti.PDE.ChannelStokes.H2ZeroComplex,
        ((1 / Re : ℝ) : ℂ) * ⟪osLapMap (2 * k_z) sol.1, osLapMap (2 * k_z) v⟫_ℂ +
          ⟪dPsi2kz, osLapMap (2 * k_z) v⟫_ℂ = 0) ∧
      TauCeti.PDE.ChannelStokes.IsInH2Interval sol.2.1 ∧
      (∀ᵐ y ∂(volume.restrict (Set.Ioo (-1 : ℝ) 1)),
        ((1 / Re : ℝ) : ℂ) * (deriv (deriv sol.2.1) y -
          ((2 * k_z : ℝ) : ℂ) ^ 2 * sol.2.1 y) +
          (poiseuilleLiftUp (2 * k_z) (h2ZeroToCrossL2 sol.1) : ℝ → ℂ) y +
          (dU2kz : ℝ → ℂ) y = 0)) ∧
    (∀ sol : TauCeti.PDE.ChannelStokes.H2ZeroComplex ×
        TauCeti.PDE.ChannelStokes.H1ZeroComplex,
      (∀ v : TauCeti.PDE.ChannelStokes.H2ZeroComplex,
        ((1 / Re : ℝ) : ℂ) * ⟪osLapMap (2 * k_z) sol.1, osLapMap (2 * k_z) v⟫_ℂ +
          ⟪dPsi2kz, osLapMap (2 * k_z) v⟫_ℂ = 0) ∧
      TauCeti.PDE.ChannelStokes.IsInH2Interval sol.2.1 ∧
      (∀ᵐ y ∂(volume.restrict (Set.Ioo (-1 : ℝ) 1)),
        ((1 / Re : ℝ) : ℂ) * (deriv (deriv sol.2.1) y -
          ((2 * k_z : ℝ) : ℂ) ^ 2 * sol.2.1 y) +
          (poiseuilleLiftUp (2 * k_z) (h2ZeroToCrossL2 sol.1) : ℝ → ℂ) y +
          (dU2kz : ℝ → ℂ) y = 0) →
      h2ZeroToCrossL2 sol.1 = steadyStreamFn2kz Re k_z dPsi2kz ∧
      h1ZeroToCrossL2 sol.2 = poiseuilleSteadyStreak2kz Re k_z dPsi2kz dU2kz) := by
  have hb : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |-(2 * k_z) * (-2 * y)| ≤ 2 * |2 * k_z| := fun y hy ↦ by
    have hay : |y| ≤ 1 := abs_le.2 ⟨hy.1, hy.2⟩
    have heq : |-(2 * k_z) * (-2 * y)| = 2 * |2 * k_z| * |y| := by
      rw [show -(2 * k_z) * (-2 * y) = 2 * (2 * k_z) * y by ring, abs_mul, abs_mul,
        abs_of_pos (by norm_num)]
    rw [heq]; nlinarith [abs_nonneg (2 * k_z)]
  have h := theorem1_steady_streak_solution hRe (fun y ↦ -2 * y) k_z (by fun_prop)
    (2 * |2 * k_z|) (by positivity) hb dPsi2kz dU2kz
  have hp_eq := poiseuilleLiftUp_eq_liftUpCoupling (2 * k_z) (2 * |2 * k_z|) (by positivity) hb
  simpa only [← hp_eq, steadyStreak2kz, poiseuilleSteadyStreak2kz,
    steadyStreakLiftUp2kz, poiseuilleSteadyStreakLiftUp2kz] using h

/-- Reynolds-number `O(Re)` scaling of `ψ_{s, 2k_z}^{(2)}` (`eq.psis-us-eps2`). -/
theorem steadyStreamFn2kz_re_scaling (Re k_z : ℝ)
    (dPsi2kz : TauCeti.PDE.ChannelStokes.CrossSectionL2) :
    steadyStreamFn2kz Re k_z dPsi2kz = (Re : ℂ) • steadyStreamFn2kz 1 k_z dPsi2kz := by
  simp only [steadyStreamFn2kz, smul_smul]; congr 1; push_cast; ring

/-- Reynolds-number `O(Re²)` scaling of `u_{s1, 2k_z}^{(2)}` (`eq.us1-us2-eps2`). -/
theorem steadyStreakLiftUp2kz_re_scaling (Re : ℝ) (U' : ℝ → ℝ) (k_z : ℝ)
    (hU' : ContinuousOn U' (Set.Icc (-1 : ℝ) 1)) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |-(2 * k_z) * U' y| ≤ C)
    (dPsi2kz : TauCeti.PDE.ChannelStokes.CrossSectionL2) :
    steadyStreakLiftUp2kz Re U' k_z hU' C hC hb dPsi2kz =
      (Re ^ 2 : ℂ) • steadyStreakLiftUp2kz 1 U' k_z hU' C hC hb dPsi2kz := by
  simp [steadyStreakLiftUp2kz]

/-- Reynolds-number `O(Re²)` scaling of Poiseuille `u_{s1, 2k_z}^{(2)}` (`eq.us1-us2-eps2`). -/
theorem poiseuilleSteadyStreakLiftUp2kz_re_scaling (Re k_z : ℝ)
    (dPsi2kz : TauCeti.PDE.ChannelStokes.CrossSectionL2) :
    poiseuilleSteadyStreakLiftUp2kz Re k_z dPsi2kz =
      (Re ^ 2 : ℂ) • poiseuilleSteadyStreakLiftUp2kz 1 k_z dPsi2kz := by
  simp [poiseuilleSteadyStreakLiftUp2kz]

/-- Reynolds-number `O(Re)` scaling of `u_{s2, 2k_z}^{(2)}` (`eq.us1-us2-eps2`). -/
theorem steadyStreakDirect2kz_re_scaling (Re k_z : ℝ)
    (dU2kz : TauCeti.PDE.ChannelStokes.CrossSectionL2) :
    steadyStreakDirect2kz Re k_z dU2kz = (Re : ℂ) • steadyStreakDirect2kz 1 k_z dU2kz := by
  simp only [steadyStreakDirect2kz, smul_smul]; congr 1; push_cast; ring

/-- Cascade factorization of the steady streamwise-constant system (`Fig. 10`):
`(-Re S_{2k_z}⁻¹) (C_{p, 2k_z} (-Re L_{2k_z}⁻¹ d_ψ) + d_u) = u_{s1} + u_{s2}`. -/
theorem steadyStreak_cascade_factorization (Re : ℝ) (U' : ℝ → ℝ) (k_z : ℝ)
    (hU' : ContinuousOn U' (Set.Icc (-1 : ℝ) 1)) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |-(2 * k_z) * U' y| ≤ C)
    (dPsi2kz dU2kz : TauCeti.PDE.ChannelStokes.CrossSectionL2) :
    (-Re : ℂ) • squireInv (2 * k_z)
        (liftUpCoupling U' (2 * k_z) hU' C hC hb ((-Re : ℂ) • osInv (2 * k_z) dPsi2kz) +
          dU2kz) =
      steadyStreak2kz Re U' k_z hU' C hC hb dPsi2kz dU2kz := by
  simp only [map_add, map_smul, smul_add, smul_smul, steadyStreak2kz, steadyStreakLiftUp2kz,
    steadyStreakDirect2kz]
  congr 1; congr 1; ring

/-- Cascade factorization for Poiseuille channel flow (`Fig. 10`). -/
theorem poiseuilleSteadyStreak_cascade_factorization (Re k_z : ℝ)
    (dPsi2kz dU2kz : TauCeti.PDE.ChannelStokes.CrossSectionL2) :
    (-Re : ℂ) • squireInv (2 * k_z)
        (poiseuilleLiftUp (2 * k_z) ((-Re : ℂ) • osInv (2 * k_z) dPsi2kz) + dU2kz) =
      poiseuilleSteadyStreak2kz Re k_z dPsi2kz dU2kz := by
  simp only [map_add, map_smul, smul_add, smul_smul, poiseuilleSteadyStreak2kz,
    poiseuilleSteadyStreakLiftUp2kz, steadyStreakDirect2kz]
  congr 1; congr 1; ring

/-- Operator-norm bound for bounded real multiplication `realMulCrossL` on `CrossSectionL2`. -/
theorem norm_realMulCrossL_le (g : ℝ → ℝ) (hg : ContinuousOn g (Set.Icc (-1 : ℝ) 1))
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |g y| ≤ C)
    (f : TauCeti.PDE.ChannelStokes.CrossSectionL2) :
    ‖realMulCrossL g hg C hC hbound f‖ ≤ C * ‖f‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg f)), mul_pow,
    crossSectionL2_norm_sq, crossSectionL2_norm_sq, ← intervalIntegral.integral_const_mul]
  have hae : (fun y ↦ ‖(realMulCrossL g hg C hC hbound f : ℝ → ℂ) y‖ ^ 2) =ᵐ[
      volume.restrict (Set.Ioo (-1 : ℝ) 1)] fun y ↦ ‖(g y : ℂ) * (f : ℝ → ℂ) y‖ ^ 2 := by
    filter_upwards [realMulCrossL_coeFn g hg C hC hbound f] with y hy; rw [hy]
  rw [intervalIntegral_congr_ae_Ioo hae]
  have h1 : IntervalIntegrable (fun y ↦ ‖(g y : ℂ) * (f : ℝ → ℂ) y‖ ^ 2) volume (-1) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le neg_one_le_one_channel).2
      (TauCeti.isInL2Interval_iff_integrableOn_norm_sq.1
        (realMulCrossL_memL2 g hg C hbound f)).2
  have h2 : IntervalIntegrable (fun y ↦ C ^ 2 * ‖(f : ℝ → ℂ) y‖ ^ 2) volume (-1) 1 :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le neg_one_le_one_channel).2
      (TauCeti.isInL2Interval_iff_integrableOn_norm_sq.1
        (crossSectionL2_isInL2 f)).2).const_mul _
  refine intervalIntegral.integral_mono_on neg_one_le_one_channel h1 h2 fun y hy ↦ ?_
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) (hbound y hy) 2) (sq_nonneg _)

/-- Operator-norm bound `(1 + (2 k_z)²) ‖ψ_{s, 2k_z}^{(2)}‖ ≤ |Re| ‖d_{ψ, 2k_z}‖`. -/
theorem norm_steadyStreamFn2kz_le (Re k_z : ℝ)
    (dPsi2kz : TauCeti.PDE.ChannelStokes.CrossSectionL2) :
    (1 + (2 * k_z) ^ 2) * ‖steadyStreamFn2kz Re k_z dPsi2kz‖ ≤ |Re| * ‖dPsi2kz‖ := by
  rw [steadyStreamFn2kz, norm_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
  nlinarith [norm_osInv_le (2 * k_z) dPsi2kz, abs_nonneg Re]

/-- Operator-norm bound `(1 + (2 k_z)²) ‖u_{s2, 2k_z}^{(2)}‖ ≤ |Re| ‖d_{u, 2k_z}‖`. -/
theorem norm_steadyStreakDirect2kz_le (Re k_z : ℝ)
    (dU2kz : TauCeti.PDE.ChannelStokes.CrossSectionL2) :
    (1 + (2 * k_z) ^ 2) * ‖steadyStreakDirect2kz Re k_z dU2kz‖ ≤ |Re| * ‖dU2kz‖ := by
  rw [steadyStreakDirect2kz, norm_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
  nlinarith [norm_squireInv_le (2 * k_z) dU2kz, abs_nonneg Re]

/-- Operator-norm bound `(1 + (2 k_z)²)² ‖u_{s1, 2k_z}^{(2)}‖ ≤ Re² C ‖d_{ψ, 2k_z}‖`. -/
theorem norm_steadyStreakLiftUp2kz_le (Re : ℝ) (U' : ℝ → ℝ) (k_z : ℝ)
    (hU' : ContinuousOn U' (Set.Icc (-1 : ℝ) 1)) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |-(2 * k_z) * U' y| ≤ C)
    (dPsi2kz : TauCeti.PDE.ChannelStokes.CrossSectionL2) :
    (1 + (2 * k_z) ^ 2) ^ 2 * ‖steadyStreakLiftUp2kz Re U' k_z hU' C hC hb dPsi2kz‖ ≤
      Re ^ 2 * C * ‖dPsi2kz‖ := by
  rw [steadyStreakLiftUp2kz, norm_smul, Complex.norm_pow, Complex.norm_real, Real.norm_eq_abs,
    sq_abs]
  have h1 := norm_squireInv_le (2 * k_z)
    (liftUpCoupling U' (2 * k_z) hU' C hC hb (osInv (2 * k_z) dPsi2kz))
  have h2 : ‖liftUpCoupling U' (2 * k_z) hU' C hC hb (osInv (2 * k_z) dPsi2kz)‖ ≤
      C * ‖osInv (2 * k_z) dPsi2kz‖ :=
    norm_realMulCrossL_le (fun y ↦ -(2 * k_z) * U' y) (continuousOn_const.mul hU') C hC hb _
  have h3 := norm_osInv_le (2 * k_z) dPsi2kz
  have h4 : (1 + (2 * k_z) ^ 2) ^ 2 *
      ‖squireInv (2 * k_z) (liftUpCoupling U' (2 * k_z) hU' C hC hb (osInv (2 * k_z) dPsi2kz))‖ ≤
      C * ‖dPsi2kz‖ := by
    have h12 : (1 + (2 * k_z) ^ 2) *
        ‖squireInv (2 * k_z)
          (liftUpCoupling U' (2 * k_z) hU' C hC hb (osInv (2 * k_z) dPsi2kz))‖ ≤
        C * ‖osInv (2 * k_z) dPsi2kz‖ := h1.trans h2
    have h5 := mul_le_mul_of_nonneg_left h12 (show 0 ≤ 1 + (2 * k_z) ^ 2 by positivity)
    nlinarith [mul_le_mul_of_nonneg_left h3 hC]
  nlinarith [sq_nonneg Re]

/-- Poiseuille lift-up operator-norm bound `(1 + (2 k_z)²)² ‖u_{s1, 2k_z}‖ ≤ 4 |k_z| Re² ‖d_ψ‖`. -/
theorem norm_poiseuilleSteadyStreakLiftUp2kz_le (Re k_z : ℝ)
    (dPsi2kz : TauCeti.PDE.ChannelStokes.CrossSectionL2) :
    (1 + (2 * k_z) ^ 2) ^ 2 * ‖poiseuilleSteadyStreakLiftUp2kz Re k_z dPsi2kz‖ ≤
      Re ^ 2 * (4 * |k_z|) * ‖dPsi2kz‖ := by
  have hb : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |-(2 * k_z) * (-2 * y)| ≤ 2 * |2 * k_z| := fun y hy ↦ by
    have hay : |y| ≤ 1 := abs_le.2 ⟨hy.1, hy.2⟩
    have heq : |-(2 * k_z) * (-2 * y)| = 2 * |2 * k_z| * |y| := by
      rw [show -(2 * k_z) * (-2 * y) = 2 * (2 * k_z) * y by ring, abs_mul, abs_mul,
        abs_of_pos (by norm_num)]
    rw [heq]; nlinarith [abs_nonneg (2 * k_z)]
  have h := norm_steadyStreakLiftUp2kz_le Re (fun y ↦ -2 * y) k_z (by fun_prop)
    (2 * |2 * k_z|) (by positivity) hb dPsi2kz
  have hc : 2 * |2 * k_z| = 4 * |k_z| := by
    rw [abs_mul, abs_of_pos (by norm_num)]; ring
  have hp_eq := poiseuilleLiftUp_eq_liftUpCoupling (2 * k_z) (2 * |2 * k_z|) (by positivity) hb
  have h' : (1 + (2 * k_z) ^ 2) ^ 2 * ‖poiseuilleSteadyStreakLiftUp2kz Re k_z dPsi2kz‖ ≤
      Re ^ 2 * (2 * |2 * k_z|) * ‖dPsi2kz‖ := by
    simpa only [← hp_eq, poiseuilleSteadyStreakLiftUp2kz, steadyStreakLiftUp2kz] using h
  simpa only [hc] using h'

/-- Combined operator-norm bound for total steady streak response `steadyStreak2kz`. -/
theorem norm_steadyStreak2kz_le (Re : ℝ) (U' : ℝ → ℝ) (k_z : ℝ)
    (hU' : ContinuousOn U' (Set.Icc (-1 : ℝ) 1)) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |-(2 * k_z) * U' y| ≤ C)
    (dPsi2kz dU2kz : TauCeti.PDE.ChannelStokes.CrossSectionL2) :
    ‖steadyStreak2kz Re U' k_z hU' C hC hb dPsi2kz dU2kz‖ ≤
      ‖steadyStreakLiftUp2kz Re U' k_z hU' C hC hb dPsi2kz‖ +
        ‖steadyStreakDirect2kz Re k_z dU2kz‖ :=
  norm_add_le _ _

/-- SVD expansion coefficient `a_j = σ_j ⟪δ_j, d⟫` (`eq:proj1`). -/
def svdProjCoeff {ι H_in : Type*} [NormedAddCommGroup H_in] [InnerProductSpace ℂ H_in]
    (σ : ι → ℝ) (δ : ι → H_in) (d : H_in) (j : ι) : ℂ :=
  (σ j : ℂ) * ⟪δ j, d⟫_ℂ

/-- Abstract SVD projection expansion (`eq:proj1`): given a countable rank-one Schmidt/SVD
decomposition `HasSum (fun j ↦ (σ j : ℂ) • rankOne ℂ (ϑ j) (δ j)) G` with orthonormal output
vectors `ϑ : ι → H_out`, `G d = ∑' j, a_j • ϑ_j`, `⟪ϑ k, G d⟫ = a_k`, and
`‖G d‖² = ∑' j, ‖a_j‖²` where `a_j = σ_j ⟪δ_j, d⟫`. -/
theorem svd_projection_expansion
    {ι H_in H_out : Type*}
    [NormedAddCommGroup H_in] [InnerProductSpace ℂ H_in]
    [NormedAddCommGroup H_out] [InnerProductSpace ℂ H_out]
    {G : H_in →L[ℂ] H_out} {σ : ι → ℝ} {δ : ι → H_in} {ϑ : ι → H_out}
    (hϑ : Orthonormal ℂ ϑ)
    (hG : HasSum (fun j ↦ (σ j : ℂ) • InnerProductSpace.rankOne ℂ (ϑ j) (δ j)) G)
    (d : H_in) :
    HasSum (fun j ↦ svdProjCoeff σ δ d j • ϑ j) (G d) ∧
    G d = ∑' j, svdProjCoeff σ δ d j • ϑ j ∧
    (∀ k : ι, ⟪ϑ k, G d⟫_ℂ = svdProjCoeff σ δ d k) ∧
    HasSum (fun j ↦ ‖svdProjCoeff σ δ d j‖ ^ 2) (‖G d‖ ^ 2) ∧
    ‖G d‖ ^ 2 = ∑' j, ‖svdProjCoeff σ δ d j‖ ^ 2 := by
  classical
  have hsum : HasSum (fun j ↦ svdProjCoeff σ δ d j • ϑ j) (G d) := by
    have hev := (ContinuousLinearMap.apply ℂ H_out d).hasSum hG
    have hcoeff_eq : (fun j ↦ ((ContinuousLinearMap.apply ℂ H_out d)
        ((σ j : ℂ) • InnerProductSpace.rankOne ℂ (ϑ j) (δ j)))) =
        fun j ↦ svdProjCoeff σ δ d j • ϑ j := by
      funext j
      change (σ j : ℂ) • InnerProductSpace.rankOne ℂ (ϑ j) (δ j) d = svdProjCoeff σ δ d j • ϑ j
      simp only [InnerProductSpace.rankOne_apply, smul_smul, svdProjCoeff]
    rw [hcoeff_eq] at hev
    exact hev
  have hcoeff : ∀ k : ι, ⟪ϑ k, G d⟫_ℂ = svdProjCoeff σ δ d k := by
    intro k
    have hk := (innerSL ℂ (ϑ k)).hasSum hsum
    have hite : HasSum (fun j : ι ↦ ⟪ϑ k, svdProjCoeff σ δ d j • ϑ j⟫_ℂ)
        (svdProjCoeff σ δ d k) := by
      have hfn : (fun j : ι ↦ ⟪ϑ k, svdProjCoeff σ δ d j • ϑ j⟫_ℂ) =
          fun j ↦ if j = k then svdProjCoeff σ δ d k else 0 := funext fun j ↦ by
        rw [inner_smul_right]
        by_cases h : j = k
        · subst h; simp [hϑ.1 j]
        · have h0 : ⟪ϑ k, ϑ j⟫_ℂ = 0 := by
            rw [orthonormal_iff_ite.1 hϑ k j]
            exact ite_eq_right_iff.mpr fun hkj ↦ absurd hkj.symm h
          rw [h0, mul_zero, ite_eq_right_iff.mpr fun hj ↦ absurd hj h]
      rw [hfn]
      exact hasSum_ite_eq k (svdProjCoeff σ δ d k)
    exact hk.unique hite
  have hnorm : HasSum (fun j ↦ ‖svdProjCoeff σ δ d j‖ ^ 2) (‖G d‖ ^ 2) := by
    have h1 := (innerSL ℂ (G d)).hasSum hsum
    have h2 : HasSum (fun j : ι ↦ ((‖svdProjCoeff σ δ d j‖ ^ 2 : ℝ) : ℂ)) ⟪G d, G d⟫_ℂ := by
      rw [← innerSL_apply_apply ℂ (G d) (G d)]
      convert h1 using 1
      ext j
      rw [innerSL_apply_apply, inner_smul_right, ← inner_conj_symm (G d) (ϑ j), hcoeff j,
        Complex.mul_conj', ← Complex.ofReal_pow]
    have hre := Complex.reCLM.hasSum h2
    simpa [norm_sq_eq_re_inner (𝕜 := ℂ)] using hre
  exact ⟨hsum, hsum.tsum_eq.symm, hcoeff, hnorm, hnorm.tsum_eq.symm⟩

section CompactSVD
universe u

/-- Compact-operator SVD projection expansion derived unconditionally from
`IsCompactOperator.exists_orthonormal_hasSum_rankOne` (with complete Hilbert domain `H_in`). -/
theorem compact_svd_projection_expansion
    {H_in : Type u} {H_out : Type*}
    [NormedAddCommGroup H_in] [InnerProductSpace ℂ H_in] [CompleteSpace H_in]
    [NormedAddCommGroup H_out] [InnerProductSpace ℂ H_out]
    {G : H_in →L[ℂ] H_out} (hGc : IsCompactOperator G) :
    ∃ (ι : Type u) (δ : ι → H_in) (ϑ : ι → H_out) (σ : ι → ℝ),
      Countable ι ∧ Orthonormal ℂ δ ∧ Orthonormal ℂ ϑ ∧
      (∀ j, 0 < σ j) ∧ Tendsto σ cofinite (𝓝 0) ∧
      HasSum (fun j ↦ (σ j : ℂ) • InnerProductSpace.rankOne ℂ (ϑ j) (δ j)) G ∧
      (∀ n : ℕ, (G.singularValue n : ℝ) = TauCeti.decreasingRearrangement σ n) ∧
      ∀ d : H_in,
        HasSum (fun j ↦ svdProjCoeff σ δ d j • ϑ j) (G d) ∧
        G d = ∑' j, svdProjCoeff σ δ d j • ϑ j ∧
        (∀ k : ι, ⟪ϑ k, G d⟫_ℂ = svdProjCoeff σ δ d k) ∧
        HasSum (fun j ↦ ‖svdProjCoeff σ δ d j‖ ^ 2) (‖G d‖ ^ 2) ∧
        ‖G d‖ ^ 2 = ∑' j, ‖svdProjCoeff σ δ d j‖ ^ 2 := by
  obtain ⟨ι, δ, ϑ, σ, hcount, hδ, hϑ, hσ_pos, hσ_tend, hsum, hsing⟩ :=
    hGc.exists_orthonormal_hasSum_rankOne
  refine ⟨ι, δ, ϑ, σ, hcount, hδ, hϑ, hσ_pos, hσ_tend, hsum, hsing, ?_⟩
  intro d
  exact Papers.arxiv_2602_09137.svd_projection_expansion hϑ hsum d

/-- Compactness of the canonical Sobolev embedding `H₀²(-1, 1; ℂ) →L[ℂ] L²(-1, 1; ℂ)`. -/
theorem isCompactOperator_h2ZeroToCrossL2 : IsCompactOperator h2ZeroToCrossL2 :=
  isCompactOperator_h1ZeroToCrossL2.comp_clm TauCeti.PDE.ChannelStokes.h2ZeroToH1ZeroL

/-- Compactness of the Squire inverse `S_ξ⁻¹ : L²(-1, 1; ℂ) →L[ℂ] L²(-1, 1; ℂ)`. -/
theorem isCompactOperator_squireInv (ξ : ℝ) : IsCompactOperator (squireInv ξ) :=
  isCompactOperator_h1ZeroToCrossL2.comp_clm (squireInvH1 ξ)

/-- Compactness of the Orr–Sommerfeld inverse `L_ξ⁻¹ : L²(-1, 1; ℂ) →L[ℂ] L²(-1, 1; ℂ)`. -/
theorem isCompactOperator_osInv (ξ : ℝ) : IsCompactOperator (osInv ξ) :=
  isCompactOperator_h2ZeroToCrossL2.comp_clm (osInvH2 ξ)

/-- Bounded steady streamwise-constant Poiseuille streak operator
`G_{2k_z} : L² ×₂ L² →L[ℂ] L²` sending `(d_ψ, d_u) ↦ u_{s, 2k_z}^{(2)}` (`eq:proj1`). -/
def poiseuilleSteadyStreakOp (Re k_z : ℝ) :
    WithLp 2 (TauCeti.PDE.ChannelStokes.CrossSectionL2 ×
      TauCeti.PDE.ChannelStokes.CrossSectionL2) →L[ℂ]
      TauCeti.PDE.ChannelStokes.CrossSectionL2 :=
  LinearMap.mkContinuous
    ({ toFun := fun d ↦
         poiseuilleSteadyStreak2kz Re k_z (WithLp.ofLp d).1 (WithLp.ofLp d).2
       map_add' := fun d1 d2 ↦ by
         simp only [poiseuilleSteadyStreak2kz, poiseuilleSteadyStreakLiftUp2kz,
           steadyStreakDirect2kz, WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, map_add, smul_add]
         abel
       map_smul' := fun c d ↦ by
         have hfst : (WithLp.ofLp (c • d)).1 = c • (WithLp.ofLp d).1 := rfl
         have hsnd : (WithLp.ofLp (c • d)).2 = c • (WithLp.ofLp d).2 := rfl
         rw [hfst, hsnd]
         simp only [poiseuilleSteadyStreak2kz, poiseuilleSteadyStreakLiftUp2kz,
           steadyStreakDirect2kz, map_smul, smul_add, smul_comm c, RingHom.id_apply] } :
      WithLp 2 (TauCeti.PDE.ChannelStokes.CrossSectionL2 ×
        TauCeti.PDE.ChannelStokes.CrossSectionL2) →ₗ[ℂ]
        TauCeti.PDE.ChannelStokes.CrossSectionL2)
    (Re ^ 2 * (4 * |k_z|) + |Re|) fun d ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have h1 : ‖poiseuilleSteadyStreakLiftUp2kz Re k_z d.fst‖ ≤
          Re ^ 2 * (4 * |k_z|) * ‖d.fst‖ := by
        have hb := norm_poiseuilleSteadyStreakLiftUp2kz_le Re k_z d.fst
        have hge : (1 : ℝ) ≤ (1 + (2 * k_z) ^ 2) ^ 2 := by nlinarith [sq_nonneg (2 * k_z)]
        nlinarith [norm_nonneg (poiseuilleSteadyStreakLiftUp2kz Re k_z d.fst)]
      have h2 : ‖steadyStreakDirect2kz Re k_z d.snd‖ ≤
          |Re| * ‖d.snd‖ := by
        have hb := norm_steadyStreakDirect2kz_le Re k_z d.snd
        have hge : (1 : ℝ) ≤ 1 + (2 * k_z) ^ 2 := by linarith [sq_nonneg (2 * k_z)]
        nlinarith [norm_nonneg (steadyStreakDirect2kz Re k_z d.snd)]
      have hn1 : ‖d.fst‖ ≤ ‖d‖ := by
        rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
        linarith [sq_nonneg ‖d.snd‖]
      have hn2 : ‖d.snd‖ ≤ ‖d‖ := by
        rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
        linarith [sq_nonneg ‖d.fst‖]
      have htri := norm_add_le (poiseuilleSteadyStreakLiftUp2kz Re k_z d.fst)
        (steadyStreakDirect2kz Re k_z d.snd)
      change ‖poiseuilleSteadyStreakLiftUp2kz Re k_z d.fst +
        steadyStreakDirect2kz Re k_z d.snd‖ ≤ _
      nlinarith [mul_le_mul_of_nonneg_left hn1 (by positivity : 0 ≤ Re ^ 2 * (4 * |k_z|)),
        mul_le_mul_of_nonneg_left hn2 (abs_nonneg Re)]

/-- Pointwise evaluation formula for `poiseuilleSteadyStreakOp`. -/
@[simp]
theorem poiseuilleSteadyStreakOp_apply (Re k_z : ℝ)
    (d : WithLp 2 (TauCeti.PDE.ChannelStokes.CrossSectionL2 ×
      TauCeti.PDE.ChannelStokes.CrossSectionL2)) :
    poiseuilleSteadyStreakOp Re k_z d =
      poiseuilleSteadyStreak2kz Re k_z (WithLp.ofLp d).1 (WithLp.ofLp d).2 := rfl

/-- The steady Poiseuille streak resolvent operator `poiseuilleSteadyStreakOp Re k_z` is a
compact operator for every `Re, k_z : ℝ`. -/
theorem isCompactOperator_poiseuilleSteadyStreakOp (Re k_z : ℝ) :
    IsCompactOperator (poiseuilleSteadyStreakOp Re k_z) := by
  let fstL : WithLp 2 (TauCeti.PDE.ChannelStokes.CrossSectionL2 ×
      TauCeti.PDE.ChannelStokes.CrossSectionL2) →L[ℂ]
      TauCeti.PDE.ChannelStokes.CrossSectionL2 :=
    (ContinuousLinearMap.fst ℂ TauCeti.PDE.ChannelStokes.CrossSectionL2
      TauCeti.PDE.ChannelStokes.CrossSectionL2).comp
      (WithLp.prodContinuousLinearEquiv 2 ℂ TauCeti.PDE.ChannelStokes.CrossSectionL2
        TauCeti.PDE.ChannelStokes.CrossSectionL2).toContinuousLinearMap
  let sndL : WithLp 2 (TauCeti.PDE.ChannelStokes.CrossSectionL2 ×
      TauCeti.PDE.ChannelStokes.CrossSectionL2) →L[ℂ]
      TauCeti.PDE.ChannelStokes.CrossSectionL2 :=
    (ContinuousLinearMap.snd ℂ TauCeti.PDE.ChannelStokes.CrossSectionL2
      TauCeti.PDE.ChannelStokes.CrossSectionL2).comp
      (WithLp.prodContinuousLinearEquiv 2 ℂ TauCeti.PDE.ChannelStokes.CrossSectionL2
        TauCeti.PDE.ChannelStokes.CrossSectionL2).toContinuousLinearMap
  let T1 : WithLp 2 (TauCeti.PDE.ChannelStokes.CrossSectionL2 ×
      TauCeti.PDE.ChannelStokes.CrossSectionL2) →L[ℂ]
      TauCeti.PDE.ChannelStokes.CrossSectionL2 :=
    ((Re ^ 2 : ℂ) • (squireInv (2 * k_z)).comp
      ((poiseuilleLiftUp (2 * k_z)).comp (osInv (2 * k_z)))).comp fstL
  let T2 : WithLp 2 (TauCeti.PDE.ChannelStokes.CrossSectionL2 ×
      TauCeti.PDE.ChannelStokes.CrossSectionL2) →L[ℂ]
      TauCeti.PDE.ChannelStokes.CrossSectionL2 :=
    ((-Re : ℂ) • squireInv (2 * k_z)).comp sndL
  have h1 : IsCompactOperator (T1 : _ → _) :=
    (((isCompactOperator_squireInv (2 * k_z)).comp_clm
      ((poiseuilleLiftUp (2 * k_z)).comp (osInv (2 * k_z)))).smul
      (Re ^ 2 : ℂ)).comp_clm fstL
  have h2 : IsCompactOperator (T2 : _ → _) :=
    ((isCompactOperator_squireInv (2 * k_z)).smul (-Re : ℂ)).comp_clm sndL
  have heq : ⇑(poiseuilleSteadyStreakOp Re k_z) = ⇑(T1 + T2) := by
    ext1 d
    simp only [poiseuilleSteadyStreakOp_apply, poiseuilleSteadyStreak2kz_apply,
      poiseuilleSteadyStreakLiftUp2kz_apply, steadyStreakDirect2kz_apply,
      add_apply, ContinuousLinearMap.comp_apply, smul_apply, T1, T2, fstL, sndL]
    rfl
  rw [heq]
  exact h1.add h2

/-- Unconditional singular-value decomposition and projection expansion of the compact operator
`G_{2k_z} = poiseuilleSteadyStreakOp Re k_z` (`eq:proj1`), yielding countable orthonormal left/right
singular modes `(δ, ϑ)` and positive singular values `σ → 0` matching `G_{2k_z}.singularValue`. -/
theorem poiseuilleSteadyStreakOp_svd_projection (Re k_z : ℝ) :
    let G := poiseuilleSteadyStreakOp Re k_z
    ∃ (ι : Type) (δ : ι → WithLp 2 (TauCeti.PDE.ChannelStokes.CrossSectionL2 ×
        TauCeti.PDE.ChannelStokes.CrossSectionL2))
      (ϑ : ι → TauCeti.PDE.ChannelStokes.CrossSectionL2) (σ : ι → ℝ),
      Countable ι ∧ Orthonormal ℂ δ ∧ Orthonormal ℂ ϑ ∧
      (∀ j, 0 < σ j) ∧ Tendsto σ cofinite (𝓝 0) ∧
      HasSum (fun j ↦ (σ j : ℂ) • InnerProductSpace.rankOne ℂ (ϑ j) (δ j)) G ∧
      (∀ n : ℕ, (G.singularValue n : ℝ) = TauCeti.decreasingRearrangement σ n) ∧
      ∀ d : WithLp 2 (TauCeti.PDE.ChannelStokes.CrossSectionL2 ×
        TauCeti.PDE.ChannelStokes.CrossSectionL2),
        HasSum (fun j ↦ svdProjCoeff σ δ d j • ϑ j) (G d) ∧
        G d = ∑' j, svdProjCoeff σ δ d j • ϑ j ∧
        (∀ k : ι, ⟪ϑ k, G d⟫_ℂ = svdProjCoeff σ δ d k) ∧
        HasSum (fun j ↦ ‖svdProjCoeff σ δ d j‖ ^ 2) (‖G d‖ ^ 2) ∧
        ‖G d‖ ^ 2 = ∑' j, ‖svdProjCoeff σ δ d j‖ ^ 2 :=
  compact_svd_projection_expansion (isCompactOperator_poiseuilleSteadyStreakOp Re k_z)

end CompactSVD

end Theorem1AndScaling

end Papers.arxiv_2602_09137

end
