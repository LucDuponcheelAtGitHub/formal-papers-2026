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

public import Papers.arxiv_2602_09137.ObliqueToStreakForcing
public import Papers.arxiv_2602_09137.OrrSommerfeldSquire
public import Papers.arxiv_2602_09137.Theorem1StreakScaling

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Appendix C Cascade Optimization, Quartic Homogeneity, and Non-Vacuous Poiseuille Witness

Formalization of the Appendix C constrained optimization formulation (`app.optim`), quartic scaling
homogeneity of the `O(ε) ↦ O(ε²)` cascade governed by the moving-frame linearized Poiseuille
Navier–Stokes equations `u₁ = G_k(c) d₁`, and an explicit smooth divergence-free Poiseuille witness
at `(k_x, k_z, c) = (0.74, 1.14, 0.396)` of Dušan Božić, Anubhav Dwivedi, and Mihailo R.
Jovanović (`arXiv:2602.09137v3`), under standard Lean axioms.

## Main declarations

* Appendix C optimization and quartic homogeneity (`app.optim`):
  `IsChannelLinearizedResponse`, `IsPoiseuilleLinearizedResponse`,
  `isChannelLinearizedResponse_smul`, `isPoiseuilleLinearizedResponse_to_osSq`,
  `IsStreakCascadeResponse`, `IsFeasibleStreakOpt`, `obliqueStreakDu2kz_smul`,
  `obliqueStreakDPsiNum2kz_smul`, `streakCascade_quartic_homogeneity`,
  `poiseuille_streakOpt_nonvacuous_witness`.

## Source correspondence

* Appendix C (`\label{app.optim}`, Eq. `(C1)`) of `arXiv:2602.09137v3`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2602_09137

open Complex Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal InnerProductSpace Interval Topology

/-! ### Section 1: Appendix C Optimization, Quartic Homogeneity, and Witness (`app.optim`) -/

section AppendixCOptimization

/-- Moving-frame linearized channel Navier–Stokes resolvent relation `u₁ = G_k(c) d₁`
for base profile `(U, U')` at `(Re, k_x, k_z, c)`: `u₁` belongs to `C³` (`C⁴` in the wall-normal
velocity `v₁`), satisfies clamped/no-slip boundary conditions
`u₁(±1) = v₁(±1) = v₁'(±1) = w₁(±1) = 0`, is divergence-free (`modeDiv (k_x, k_z) u₁ = 0`), and
solves the steady moving-frame linearized momentum equations with some differentiable pressure `p`
and forcing representative `dRep` agreeing with `d₁` a.e. on `(-1, 1)`. -/
def IsChannelLinearizedResponse (Re : ℝ) (U U' : ℝ → ℝ) (k_x k_z c : ℝ)
    (d1 : WithLp 2 (Fin 3 → TauCeti.PDE.ChannelStokes.CrossSectionL2))
    (u1 : Fin 3 → ℝ → ℂ) : Prop :=
  (∀ j : Fin 3, ContDiff ℝ 3 (u1 j)) ∧
  ContDiff ℝ 4 (u1 1) ∧
  (∀ j : Fin 3, u1 j (-1) = 0 ∧ u1 j 1 = 0) ∧
  deriv (u1 1) (-1) = 0 ∧ deriv (u1 1) 1 = 0 ∧
  (∀ y : ℝ, modeDiv (k_x, k_z) (fun s j ↦ u1 j s) y = 0) ∧
  ∃ (p : ℝ → ℂ) (dRep : Fin 3 → ℝ → ℂ),
    Differentiable ℝ p ∧
    (∀ j : Fin 3, Differentiable ℝ (dRep j)) ∧
    (∀ j : Fin 3, ((WithLp.ofLp d1 j : TauCeti.PDE.ChannelStokes.CrossSectionL2) : ℝ → ℂ) =ᵐ[
      volume.restrict (Set.Ioo (-1 : ℝ) 1)] dRep j) ∧
    (∀ y : ℝ,
      ((1 / Re : ℝ) : ℂ) * modeLaplacian (k_x, k_z) (u1 0) y -
        Complex.I * (k_x : ℂ) * ((U y - c : ℝ) : ℂ) * u1 0 y -
        ((U' y : ℝ) : ℂ) * u1 1 y - Complex.I * (k_x : ℂ) * p y + dRep 0 y = 0) ∧
    (∀ y : ℝ,
      ((1 / Re : ℝ) : ℂ) * modeLaplacian (k_x, k_z) (u1 1) y -
        Complex.I * (k_x : ℂ) * ((U y - c : ℝ) : ℂ) * u1 1 y -
        deriv p y + dRep 1 y = 0) ∧
    (∀ y : ℝ,
      ((1 / Re : ℝ) : ℂ) * modeLaplacian (k_x, k_z) (u1 2) y -
        Complex.I * (k_x : ℂ) * ((U y - c : ℝ) : ℂ) * u1 2 y -
        Complex.I * (k_z : ℂ) * p y + dRep 2 y = 0)

/-- Moving-frame linearized Poiseuille Navier–Stokes resolvent relation `u₁ = G_k(c) d₁`
for `U(y) = 1 - y²`, `U'(y) = -2 y`. -/
def IsPoiseuilleLinearizedResponse (Re k_x k_z c : ℝ)
    (d1 : WithLp 2 (Fin 3 → TauCeti.PDE.ChannelStokes.CrossSectionL2))
    (u1 : Fin 3 → ℝ → ℂ) : Prop :=
  IsChannelLinearizedResponse Re TauCeti.PDE.poiseuilleProfile (fun y ↦ -2 * y) k_x k_z c d1 u1

/-- Linearity of `IsChannelLinearizedResponse` under scalar scaling `(d₁, u₁) ↦ (α d₁, α u₁)`. -/
theorem isChannelLinearizedResponse_smul {Re : ℝ} {U U' : ℝ → ℝ} {k_x k_z c : ℝ} (α : ℂ)
    {d1 : WithLp 2 (Fin 3 → TauCeti.PDE.ChannelStokes.CrossSectionL2)} {u1 : Fin 3 → ℝ → ℂ}
    (h : IsChannelLinearizedResponse Re U U' k_x k_z c d1 u1) :
    IsChannelLinearizedResponse Re U U' k_x k_z c (α • d1) (α • u1) := by
  rcases h with ⟨hcd3, hcd4, hbc0, hbc1, hbc2, hdiv, p, dRep, hp, hd_diff, hd_ae, hm0, hm1, hm2⟩
  have hsmul_d1 : ∀ (j : Fin 3) (y : ℝ), deriv (α • u1 j) y = α * deriv (u1 j) y := fun j y ↦ by
    change deriv (fun s ↦ α * u1 j s) y = α * deriv (u1 j) y
    rw [deriv_const_mul_field']
  have hsmul_d2 : ∀ (j : Fin 3) (y : ℝ),
      deriv (deriv (α • u1 j)) y = α * deriv (deriv (u1 j)) y := fun j y ↦ by
    rw [show deriv (α • u1 j) = fun s ↦ α * deriv (u1 j) s from funext (hsmul_d1 j),
      deriv_const_mul_field']
  refine ⟨fun j ↦ contDiff_const.mul (hcd3 j), contDiff_const.mul hcd4, ?_, ?_, ?_, ?_,
    fun y ↦ α * p y, fun j y ↦ α * dRep j y, hp.const_mul α,
    fun j ↦ (hd_diff j).const_mul α, ?_, ?_, ?_, ?_⟩
  · intro j; simp [Pi.smul_apply, smul_eq_mul, (hbc0 j).1, (hbc0 j).2]
  · change deriv (α • u1 1) (-1) = 0; rw [hsmul_d1 1 (-1), hbc1, mul_zero]
  · change deriv (α • u1 1) 1 = 0; rw [hsmul_d1 1 1, hbc2, mul_zero]
  · intro y
    have hdy := hdiv y
    rw [modeDiv_apply] at hdy ⊢
    simp only [Pi.smul_apply, smul_eq_mul, deriv_const_mul_field']
    linear_combination α * hdy
  · intro j
    filter_upwards [MeasureTheory.Lp.coeFn_smul α (WithLp.ofLp d1 j), hd_ae j] with y hy1 hy2
    change ((WithLp.ofLp (α • d1) j : TauCeti.PDE.ChannelStokes.CrossSectionL2) : ℝ → ℂ) y =
      α * dRep j y
    rw [WithLp.ofLp_smul, Pi.smul_apply, hy1, Pi.smul_apply, smul_eq_mul, hy2]
  · intro y
    have h0 := hm0 y
    simp only [Pi.smul_apply, smul_eq_mul, modeLaplacian_apply, hsmul_d2 0 y] at h0 ⊢
    linear_combination α * h0
  · intro y
    have h1 := hm1 y
    simp only [Pi.smul_apply, smul_eq_mul, modeLaplacian_apply, hsmul_d2 1 y,
      deriv_const_mul_field'] at h1 ⊢
    linear_combination α * h1
  · intro y
    have h2 := hm2 y
    simp only [Pi.smul_apply, smul_eq_mul, modeLaplacian_apply, hsmul_d2 2 y] at h2 ⊢
    linear_combination α * h2

/-- Any Poiseuille moving-frame linearized Navier–Stokes response `(d₁, u₁)` with nonzero
wavenumber `k_x² + k_z² ≠ 0` admits a differentiable forcing representative `dRep` agreeing with
`d₁` a.e. on `(-1, 1)` such that `(u₁, dRep)` solves the repaired `(v, η)` Orr–Sommerfeld–Squire
system `(A_k(c), B_k, C_k)` (`OrrSommerfeldSquire.lean`). -/
theorem isPoiseuilleLinearizedResponse_to_osSq {Re k_x k_z c : ℝ} (hk : k_x ^ 2 + k_z ^ 2 ≠ 0)
    {d1 : WithLp 2 (Fin 3 → TauCeti.PDE.ChannelStokes.CrossSectionL2)} {u1 : Fin 3 → ℝ → ℂ}
    (hresp : IsPoiseuilleLinearizedResponse Re k_x k_z c d1 u1) :
    ∃ (dRep : Fin 3 → ℝ → ℂ),
      (∀ j : Fin 3, Differentiable ℝ (dRep j)) ∧
      (∀ j : Fin 3, ((WithLp.ofLp d1 j : TauCeti.PDE.ChannelStokes.CrossSectionL2) : ℝ → ℂ) =ᵐ[
        volume.restrict (Set.Ioo (-1 : ℝ) 1)] dRep j) ∧
      let uVec : ℝ → Fin 3 → ℂ := fun y j ↦ u1 j y
      let dVec : ℝ → Fin 3 → ℂ := fun y j ↦ dRep j y
      let η : ℝ → ℂ := modeVorticity (k_x, k_z) uVec
      (∀ y : ℝ, uVec y = osSqCRepaired (k_x, k_z) (u1 1) η y) ∧
      (∀ y : ℝ, osSqA21 (fun s ↦ -2 * s) (k_x, k_z) (u1 1) y +
        osSqA22 Re TauCeti.PDE.poiseuilleProfile c (k_x, k_z) η y +
        osSqBRepaired2 (k_x, k_z) dVec y = 0) ∧
      (∀ (hA : TauCeti.IsInL2Interval (-1) 1 fun y ↦
          ((1 / Re : ℝ) : ℂ) * modeBiharmonic (k_x, k_z) (u1 1) y -
            Complex.I * (k_x : ℂ) * ((TauCeti.PDE.poiseuilleProfile y - c : ℝ) : ℂ) *
              modeLaplacian (k_x, k_z) (u1 1) y +
            Complex.I * (k_x : ℂ) * ((-2 : ℝ) : ℂ) * u1 1 y)
        (hB : TauCeti.IsInL2Interval (-1) 1 fun y ↦
          -Complex.I * (k_x : ℂ) * deriv (fun s ↦ dVec s 0) y -
            ((k_x ^ 2 + k_z ^ 2 : ℝ) : ℂ) * dVec y 1 -
            Complex.I * (k_z : ℂ) * deriv (fun s ↦ dVec s 2) y),
        Set.EqOn
          (fun y ↦ osSqARepaired11 Re TauCeti.PDE.poiseuilleProfile (fun _ ↦ -2) c
              (k_x, k_z) (u1 1) hA y +
            osSqBRepaired1 (k_x, k_z) dVec hB y)
          0 (Set.Icc (-1 : ℝ) 1)) := by
  rcases hresp with ⟨hcd3, hcd4, _, _, _, hdiv, p, dRep, hp, hd_diff, hd_ae, hm0, hm1, hm2⟩
  refine ⟨dRep, hd_diff, hd_ae, ?_⟩
  dsimp only
  let uVec : ℝ → Fin 3 → ℂ := fun y j ↦ u1 j y
  let dVec : ℝ → Fin 3 → ℂ := fun y j ↦ dRep j y
  let η : ℝ → ℂ := modeVorticity (k_x, k_z) uVec
  have hU_cd : ContDiff ℝ 2 TauCeti.PDE.poiseuilleProfile := by
    have hfun : TauCeti.PDE.poiseuilleProfile = fun y : ℝ ↦ 1 - y ^ 2 :=
      funext TauCeti.PDE.poiseuilleProfile_apply
    rw [hfun]
    exact (contDiff_const (c := (1 : ℝ))).sub (contDiff_id.pow 2)
  have hU'_eq : deriv TauCeti.PDE.poiseuilleProfile = fun y : ℝ ↦ -2 * y := funext fun y ↦ by
    have hfun : TauCeti.PDE.poiseuilleProfile = fun s : ℝ ↦ 1 - s ^ 2 :=
      funext TauCeti.PDE.poiseuilleProfile_apply
    rw [hfun]
    have hd : HasDerivAt (fun s : ℝ ↦ (1 : ℝ) - s ^ 2) (-2 * y) y := by
      convert (hasDerivAt_const y (1 : ℝ)).fun_sub (hasDerivAt_pow 2 y) using 1; ring
    exact hd.deriv
  have hU''_eq : ∀ y : ℝ, deriv (deriv TauCeti.PDE.poiseuilleProfile) y = -2 := fun y ↦ by
    rw [hU'_eq]
    simp
  have hdiv_zero : ∀ y : ℝ, modeDiv (k_x, k_z) (fun _ ↦ (0 : Fin 3 → ℂ)) y = 0 := fun y ↦ by
    simp [modeDiv_apply]
  have hmom0' : ∀ y : ℝ, (0 : Fin 3 → ℂ) 0 = ((1 / Re : ℝ) : ℂ) *
      modeLaplacian (k_x, k_z) (fun s ↦ uVec s 0) y -
      Complex.I * (k_x : ℂ) * ((TauCeti.PDE.poiseuilleProfile y - c : ℝ) : ℂ) * uVec y 0 -
      ((deriv TauCeti.PDE.poiseuilleProfile y : ℝ) : ℂ) * uVec y 1 -
      Complex.I * (k_x : ℂ) * p y + dVec y 0 := fun y ↦ by
    rw [hU'_eq]; exact (hm0 y).symm
  have hmom1' : ∀ y : ℝ, (0 : Fin 3 → ℂ) 1 = ((1 / Re : ℝ) : ℂ) *
      modeLaplacian (k_x, k_z) (fun s ↦ uVec s 1) y -
      Complex.I * (k_x : ℂ) * ((TauCeti.PDE.poiseuilleProfile y - c : ℝ) : ℂ) * uVec y 1 -
      deriv p y + dVec y 1 := fun y ↦ (hm1 y).symm
  have hmom2' : ∀ y : ℝ, (0 : Fin 3 → ℂ) 2 = ((1 / Re : ℝ) : ℂ) *
      modeLaplacian (k_x, k_z) (fun s ↦ uVec s 2) y -
      Complex.I * (k_x : ℂ) * ((TauCeti.PDE.poiseuilleProfile y - c : ℝ) : ℂ) * uVec y 2 -
      Complex.I * (k_z : ℂ) * p y + dVec y 2 := fun y ↦ (hm2 y).symm
  refine ⟨fun y ↦ eq_osSqCRepaired_of_modeDiv_zero hk hdiv y, fun y ↦ ?_, fun hA hB y hy ↦ ?_⟩
  · have hsys := (osSq_system_equivalence Re TauCeti.PDE.poiseuilleProfile c (k_x, k_z)
      uVec (fun _ ↦ 0) dVec p hU_cd hcd3 hcd4 hp hd_diff hdiv hdiv_zero hmom0' hmom1' hmom2' y).2
    have hvort0 : modeVorticity (k_x, k_z) (fun _ ↦ (0 : Fin 3 → ℂ)) y = 0 := by
      simp [modeVorticity_apply]
    rw [hvort0, hU'_eq] at hsys
    exact hsys.symm
  · let w : ℝ → ℂ := fun s ↦
      osSqARepaired11 Re TauCeti.PDE.poiseuilleProfile (fun _ ↦ -2) c (k_x, k_z) (u1 1) hA s +
        osSqBRepaired1 (k_x, k_z) dVec hB s
    have hA_h2 := dirichletLapInv_isInH2 (k_x, k_z) _ hA
    have hB_h2 := dirichletLapInv_isInH2 (k_x, k_z) _ hB
    have hA_bc := dirichletLapInv_bc (k_x, k_z) _ hA
    have hB_bc := dirichletLapInv_bc (k_x, k_z) _ hB
    have hw_h2 : TauCeti.PDE.ChannelStokes.IsInH2Interval w := hA_h2.add hB_h2
    have hw_0 : w (-1) = 0 := by
      dsimp only [w]
      rw [osSqARepaired11_apply, osSqBRepaired1_apply, hA_bc.1, hB_bc.1, add_zero]
    have hw_1 : w 1 = 0 := by
      dsimp only [w]
      rw [osSqARepaired11_apply, osSqBRepaired1_apply, hA_bc.2, hB_bc.2, add_zero]
    have h0_l2 : TauCeti.IsInL2Interval (-1) 1 (0 : ℝ → ℂ) :=
      TauCeti.isInL2Interval_of_continuousOn continuousOn_const
    have hw_pde : ∀ᵐ s ∂(volume.restrict (Set.Ioo (-1 : ℝ) 1)),
        deriv (deriv w) s - ((k_x ^ 2 + k_z ^ 2 : ℝ) : ℂ) * w s = (0 : ℝ → ℂ) s := by
      have hae_d2 := deriv2_add_ae_of_isInH2 hA_h2 hB_h2
      have hae_A := dirichletLapInv_ae_eq (k_x, k_z) _ hA
      have hae_B := dirichletLapInv_ae_eq (k_x, k_z) _ hB
      filter_upwards [hae_d2, hae_A, hae_B, ae_restrict_mem measurableSet_Ioo] with s hd2 hAs hBs _
      have hsys := (osSq_system_equivalence Re TauCeti.PDE.poiseuilleProfile c (k_x, k_z)
        uVec (fun _ ↦ 0) dVec p hU_cd hcd3 hcd4 hp hd_diff hdiv hdiv_zero hmom0' hmom1' hmom2'
        s).1
      have hlap0 : modeLaplacian (k_x, k_z) (fun _ ↦ (0 : Fin 3 → ℂ) 1) s = 0 := by
        simp [modeLaplacian_apply]
      rw [hlap0, hU''_eq s] at hsys
      change deriv (deriv (dirichletLapInv (k_x, k_z) _ hA + dirichletLapInv (k_x, k_z) _ hB)) s -
        ((k_x ^ 2 + k_z ^ 2 : ℝ) : ℂ) *
          (dirichletLapInv (k_x, k_z) _ hA s + dirichletLapInv (k_x, k_z) _ hB s) = 0
      rw [hd2, Pi.add_apply]
      dsimp only [uVec, dVec] at hsys
      linear_combination hAs + hBs - hsys
    have heq0 := dirichletLapInv_unique_on_Icc (k_x, k_z) 0 h0_l2 hw_h2 hw_0 hw_1 hw_pde
    have heq_zero := dirichletLapInv_unique_on_Icc (k_x, k_z) 0 h0_l2
      TauCeti.PDE.ChannelStokes.isInH2Interval_zero rfl rfl (by
        rw [ae_restrict_iff' measurableSet_Ioo]
        exact Eventually.of_forall fun s _ ↦ by
          have hz : deriv (deriv (0 : ℝ → ℂ)) s = 0 := by simp [Pi.zero_def]
          rw [hz]; simp)
    exact (heq0 hy).trans (heq_zero hy).symm

/-- Cascade response constraints from Appendix C Eq. `(C1)` (`app.optim`):
`u1` solves the moving-frame linearized Poiseuille Navier–Stokes equations forced by `d1`,
`dPsi2kz` and `dUL2` are the quadratic oblique-wave streak forcings, and
`us2 = G_{2k_z}(dPsi2kz, dUL2)`. -/
def IsStreakCascadeResponse (Re k_x k_z c : ℝ)
    (d1 : WithLp 2 (Fin 3 → TauCeti.PDE.ChannelStokes.CrossSectionL2))
    (u1 : Fin 3 → ℝ → ℂ)
    (dPsiNumL2 dPsi2kz dUL2 us2 : TauCeti.PDE.ChannelStokes.CrossSectionL2) : Prop :=
  IsPoiseuilleLinearizedResponse Re k_x k_z c d1 u1 ∧
  (dPsiNumL2 : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)]
    (fun y ↦ (obliqueStreakDPsiNum2kz k_z (u1 1) (u1 2) y : ℂ)) ∧
  dPsi2kz = streakDPsi2kzL2 k_z dPsiNumL2 ∧
  (dUL2 : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)]
    (fun y ↦ (obliqueStreakDu2kz k_z (u1 0) (u1 1) (u1 2) y : ℂ)) ∧
  us2 = poiseuilleSteadyStreak2kz Re k_z dPsi2kz dUL2

/-- Feasible set of the Appendix C constrained optimization problem `(C1)` (`app.optim`):
unit-energy `O(ε)` oblique forcing `‖d_k^{(1)}‖ = 1` together with `IsStreakCascadeResponse`. -/
def IsFeasibleStreakOpt (Re k_x k_z c : ℝ)
    (d1 : WithLp 2 (Fin 3 → TauCeti.PDE.ChannelStokes.CrossSectionL2))
    (u1 : Fin 3 → ℝ → ℂ)
    (dPsiNumL2 dPsi2kz dUL2 us2 : TauCeti.PDE.ChannelStokes.CrossSectionL2) : Prop :=
  ‖d1‖ = 1 ∧ IsStreakCascadeResponse Re k_x k_z c d1 u1 dPsiNumL2 dPsi2kz dUL2 us2

/-- Quadratic homogeneity of `obliqueStreakDu2kz` under real scalar scaling `u ↦ (α : ℂ) • u`. -/
theorem obliqueStreakDu2kz_smul (α k_z : ℝ) (uHat vHat wHat : ℝ → ℂ) (y : ℝ) :
    obliqueStreakDu2kz k_z (fun s ↦ (α : ℂ) * uHat s) (fun s ↦ (α : ℂ) * vHat s)
      (fun s ↦ (α : ℂ) * wHat s) y =
      α ^ 2 * obliqueStreakDu2kz k_z uHat vHat wHat y := by
  have h1 : (fun s ↦ ((α : ℂ) * uHat s * star ((α : ℂ) * vHat s)).re) =
      fun s ↦ α ^ 2 * (uHat s * star (vHat s)).re := funext fun s ↦ by
    have heq : (α : ℂ) * uHat s * star ((α : ℂ) * vHat s) =
        ((α ^ 2 : ℝ) : ℂ) * (uHat s * star (vHat s)) := by
      simp only [star_mul', Complex.star_def, Complex.conj_ofReal]; push_cast; ring
    rw [heq, Complex.re_ofReal_mul]
  have h2 : ((α : ℂ) * uHat y * star ((α : ℂ) * wHat y)).im =
      α ^ 2 * (uHat y * star (wHat y)).im := by
    have heq : (α : ℂ) * uHat y * star ((α : ℂ) * wHat y) =
        ((α ^ 2 : ℝ) : ℂ) * (uHat y * star (wHat y)) := by
      simp only [star_mul', Complex.star_def, Complex.conj_ofReal]; push_cast; ring
    rw [heq, Complex.im_ofReal_mul]
  simp only [obliqueStreakDu2kz_apply, h1, h2, deriv_const_mul_field']; ring

/-- Quadratic homogeneity of `obliqueStreakDPsiNum2kz` under real scaling `(v, w) ↦ (α v, α w)`. -/
theorem obliqueStreakDPsiNum2kz_smul (α k_z : ℝ) (vHat wHat : ℝ → ℂ) (y : ℝ) :
    obliqueStreakDPsiNum2kz k_z (fun s ↦ (α : ℂ) * vHat s) (fun s ↦ (α : ℂ) * wHat s) y =
      α ^ 2 * obliqueStreakDPsiNum2kz k_z vHat wHat y := by
  have h1 : (fun s ↦ ((α : ℂ) * vHat s * star ((α : ℂ) * wHat s)).im) =
      fun s ↦ α ^ 2 * (vHat s * star (wHat s)).im := funext fun s ↦ by
    have heq : (α : ℂ) * vHat s * star ((α : ℂ) * wHat s) =
        ((α ^ 2 : ℝ) : ℂ) * (vHat s * star (wHat s)) := by
      simp only [star_mul', Complex.star_def, Complex.conj_ofReal]; push_cast; ring
    rw [heq, Complex.im_ofReal_mul]
  have h2 : (fun s ↦ ‖(α : ℂ) * vHat s‖ ^ 2 + ‖(α : ℂ) * wHat s‖ ^ 2) =
      fun s ↦ α ^ 2 * (‖vHat s‖ ^ 2 + ‖wHat s‖ ^ 2) := funext fun s ↦ by
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  have hd2 : deriv (deriv (fun s ↦ α ^ 2 * (vHat s * star (wHat s)).im)) y =
      α ^ 2 * deriv (deriv (fun s ↦ (vHat s * star (wHat s)).im)) y := by
    have hfun : (deriv fun s ↦ α ^ 2 * (vHat s * star (wHat s)).im) =
        fun s ↦ α ^ 2 * deriv (fun t ↦ (vHat t * star (wHat t)).im) s :=
      funext fun s ↦ deriv_const_mul_field _
    rw [hfun, deriv_const_mul_field]
  have h1y := congrFun h1 y
  rw [obliqueStreakDPsiNum2kz_apply, obliqueStreakDPsiNum2kz_apply, h1, h2, hd2,
    deriv_const_mul_field, h1y]
  ring

/-- **Appendix C quartic homogeneity theorem** (`app.optim`): scaling the `O(ε)` oblique forcing
`d1 ↦ (α : ℂ) • d1` scales `u1` linearly (`α`), the quadratic forcing `(dPsi2kz, dU2kz)` and
streak velocity `us2` quadratically (`α²`), and the streak kinetic energy `‖us2‖²` quartically
(`α⁴ * ‖us2‖²`). -/
theorem streakCascade_quartic_homogeneity (Re k_x k_z c α : ℝ)
    (d1 : WithLp 2 (Fin 3 → TauCeti.PDE.ChannelStokes.CrossSectionL2))
    (u1 : Fin 3 → ℝ → ℂ)
    (dPsiNumL2 dPsi2kz dUL2 us2 : TauCeti.PDE.ChannelStokes.CrossSectionL2)
    (hresp : IsStreakCascadeResponse Re k_x k_z c d1 u1 dPsiNumL2 dPsi2kz dUL2 us2) :
    IsStreakCascadeResponse Re k_x k_z c ((α : ℂ) • d1) ((α : ℂ) • u1)
      ((α ^ 2 : ℂ) • dPsiNumL2) ((α ^ 2 : ℂ) • dPsi2kz)
      ((α ^ 2 : ℂ) • dUL2) ((α ^ 2 : ℂ) • us2) ∧
    ‖(α ^ 2 : ℂ) • us2‖ ^ 2 = α ^ 4 * ‖us2‖ ^ 2 := by
  rcases hresp with ⟨hu, hdPsiNum, hdPsi, hdU, hus2⟩
  have h1 : IsPoiseuilleLinearizedResponse Re k_x k_z c ((α : ℂ) • d1) ((α : ℂ) • u1) :=
    isChannelLinearizedResponse_smul (α : ℂ) hu
  have h2 : (((α ^ 2 : ℂ) • dPsiNumL2 : TauCeti.PDE.ChannelStokes.CrossSectionL2) : ℝ → ℂ) =ᵐ[
      volume.restrict (Set.Ioo (-1 : ℝ) 1)]
      fun y ↦ (obliqueStreakDPsiNum2kz k_z (((α : ℂ) • u1) 1) (((α : ℂ) • u1) 2) y : ℂ) := by
    filter_upwards [MeasureTheory.Lp.coeFn_smul (α ^ 2 : ℂ) dPsiNumL2, hdPsiNum] with y hy1 hy2
    rw [hy1, Pi.smul_apply, smul_eq_mul, hy2]
    change (α : ℂ) ^ 2 * (obliqueStreakDPsiNum2kz k_z (u1 1) (u1 2) y : ℂ) =
      (obliqueStreakDPsiNum2kz k_z (fun s ↦ (α : ℂ) * u1 1 s) (fun s ↦ (α : ℂ) * u1 2 s) y : ℂ)
    rw [obliqueStreakDPsiNum2kz_smul]; push_cast; ring
  have h3 : (α ^ 2 : ℂ) • dPsi2kz = streakDPsi2kzL2 k_z ((α ^ 2 : ℂ) • dPsiNumL2) := by
    rw [hdPsi, streakDPsi2kzL2_apply, streakDPsi2kzL2_apply, map_smul]
  have h4 : (((α ^ 2 : ℂ) • dUL2 : TauCeti.PDE.ChannelStokes.CrossSectionL2) : ℝ → ℂ) =ᵐ[
      volume.restrict (Set.Ioo (-1 : ℝ) 1)]
      fun y ↦ (obliqueStreakDu2kz k_z (((α : ℂ) • u1) 0) (((α : ℂ) • u1) 1)
        (((α : ℂ) • u1) 2) y : ℂ) := by
    filter_upwards [MeasureTheory.Lp.coeFn_smul (α ^ 2 : ℂ) dUL2, hdU] with y hy1 hy2
    rw [hy1, Pi.smul_apply, smul_eq_mul, hy2]
    change (α : ℂ) ^ 2 * (obliqueStreakDu2kz k_z (u1 0) (u1 1) (u1 2) y : ℂ) =
      (obliqueStreakDu2kz k_z (fun s ↦ (α : ℂ) * u1 0 s) (fun s ↦ (α : ℂ) * u1 1 s)
        (fun s ↦ (α : ℂ) * u1 2 s) y : ℂ)
    rw [obliqueStreakDu2kz_smul]; push_cast; ring
  have h5 : (α ^ 2 : ℂ) • us2 =
      poiseuilleSteadyStreak2kz Re k_z ((α ^ 2 : ℂ) • dPsi2kz) ((α ^ 2 : ℂ) • dUL2) := by
    rw [hus2, poiseuilleSteadyStreak2kz_apply, poiseuilleSteadyStreak2kz_apply,
      poiseuilleSteadyStreakLiftUp2kz_apply, poiseuilleSteadyStreakLiftUp2kz_apply,
      steadyStreakDirect2kz_apply, steadyStreakDirect2kz_apply,
      map_smul, map_smul, map_smul, map_smul, smul_add]
    simp only [smul_smul]; congr 1 <;> congr 1 <;> ring
  have hnorm : ‖(α ^ 2 : ℂ) • us2‖ ^ 2 = α ^ 4 * ‖us2‖ ^ 2 := by
    rw [norm_smul, Complex.norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
    ring
  exact ⟨⟨h1, h2, h3, h4, h5⟩, hnorm⟩

private lemma crossSectionL2_eq_zero_of_ae_zero {f : ℝ → ℂ}
    (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 1))
    (hL2 : TauCeti.IsInL2Interval (-1) 1 f) (hz : toCrossSectionL2 hL2 = 0) {y : ℝ}
    (hy : y ∈ Set.Ioo (-1 : ℝ) 1) : f y = 0 := by
  have hae : f =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] 0 := by
    have h1 : (toCrossSectionL2 hL2 : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] 0 := by
      rw [hz]; exact MeasureTheory.Lp.coeFn_zero _ _ _
    exact (toCrossSectionL2_coeFn hL2).symm.trans h1
  by_contra hne
  let S : Set ℝ := Set.Ioo (-1 : ℝ) 1 ∩ {t | f t ≠ 0}
  have hS_open : IsOpen S := isOpen_iff_mem_nhds.2 fun t ht ↦ by
    have ht_Icc : Set.Icc (-1 : ℝ) 1 ∈ 𝓝 t := Icc_mem_nhds ht.1.1 ht.1.2
    have hcont : ContinuousAt f t :=
      (hf.continuousWithinAt (Ioo_subset_Icc_self ht.1)).continuousAt ht_Icc
    exact Filter.inter_mem (isOpen_Ioo.mem_nhds ht.1) (hcont.eventually_ne ht.2)
  have hpos : 0 < volume S := hS_open.measure_pos volume ⟨y, hy, hne⟩
  have hzero : volume S = 0 := by
    have hsub : S = {a | a ∈ Set.Ioo (-1 : ℝ) 1 ∧ ¬ f a = 0} := by ext x; simp [S]
    rw [hsub]; simpa only [EventuallyEq, ae_restrict_iff' measurableSet_Ioo, ae_iff,
      Pi.zero_apply, not_imp] using hae
  exact hpos.ne' hzero

private lemma squireInv_injective (ξ : ℝ) : Function.Injective (squireInv ξ) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  have hu_ae : ((squireInvH1 ξ f).1 : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] 0 := by
    have h1 : (squireInv ξ f : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] 0 := by
      rw [hf]; exact MeasureTheory.Lp.coeFn_zero _ _ _
    exact (squireInv_coeFn ξ f).symm.trans h1
  have hu_h1 : squireInvH1 ξ f = 0 := by
    ext y
    by_cases hy : y ∈ Set.Icc (-1 : ℝ) 1
    · have h0 : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, (squireInvH1 ξ f).1 t = 0 := fun t ht ↦ by
        by_contra hne
        let S : Set ℝ := Set.Ioo (-1 : ℝ) 1 ∩ {r | (squireInvH1 ξ f).1 r ≠ 0}
        have hS : IsOpen S := isOpen_iff_mem_nhds.2 fun r hr ↦ by
          have hr_Icc : Set.Icc (-1 : ℝ) 1 ∈ 𝓝 r := Icc_mem_nhds hr.1.1 hr.1.2
          have hcont : ContinuousAt (squireInvH1 ξ f).1 r :=
            ((squireInvH1 ξ f).2.isInH1Interval.continuousOn.continuousWithinAt
              (Ioo_subset_Icc_self hr.1)).continuousAt hr_Icc
          exact Filter.inter_mem (isOpen_Ioo.mem_nhds hr.1) (hcont.eventually_ne hr.2)
        have hpos : 0 < volume S := hS.measure_pos volume ⟨t, ht, hne⟩
        have hzero : volume S = 0 := by
          have hsub : S = {a | a ∈ Set.Ioo (-1 : ℝ) 1 ∧ ¬ (squireInvH1 ξ f).1 a = 0} := by
            ext x; simp [S]
          rw [hsub]; simpa only [EventuallyEq, ae_restrict_iff' measurableSet_Ioo, ae_iff,
            Pi.zero_apply, not_imp] using hu_ae
        exact hpos.ne' hzero
      rcases eq_or_lt_of_le hy.1 with rfl | hy1
      · exact (squireInvH1 ξ f).2.left_eq_zero
      · rcases eq_or_lt_of_le hy.2 with rfl | hy2
        · exact (squireInvH1 ξ f).2.right_eq_zero
        · exact h0 y ⟨hy1, hy2⟩
    · exact (squireInvH1 ξ f).3 y hy
  have hf_ae : (f : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] 0 := by
    filter_upwards [squireInvH1_ae_eq ξ f] with y hy
    have hu0 : (squireInvH1 ξ f).1 = 0 := congrArg (fun u ↦ u.1) hu_h1
    have hdz : deriv (deriv (0 : ℝ → ℂ)) y = 0 := by
      change deriv (deriv (fun _ : ℝ ↦ (0 : ℂ))) y = 0
      simp
    rw [hu0, hdz] at hy
    simp only [Pi.zero_apply, mul_zero, sub_zero] at hy
    exact hy.symm
  exact MeasureTheory.Lp.ext (hf_ae.trans (MeasureTheory.Lp.coeFn_zero _ _ _).symm)

private lemma poiseuilleLiftUp_injective {ξ : ℝ} (hξ : ξ ≠ 0) :
    Function.Injective (poiseuilleLiftUp ξ) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  apply MeasureTheory.Lp.ext
  have hae : (fun y ↦ ((2 * ξ * y : ℝ) : ℂ) * (f : ℝ → ℂ) y) =ᵐ[
      volume.restrict (Set.Ioo (-1 : ℝ) 1)] 0 := by
    have h1 : (poiseuilleLiftUp ξ f : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] 0 := by
      rw [hf]; exact MeasureTheory.Lp.coeFn_zero _ _ _
    exact (poiseuilleLiftUp_coeFn ξ f).symm.trans h1
  have hne0 : ∀ᵐ y ∂(volume.restrict (Set.Ioo (-1 : ℝ) 1)), y ≠ (0 : ℝ) := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    have h0 : (volume ({(0 : ℝ)} : Set ℝ)) = 0 := Real.volume_singleton
    filter_upwards [compl_mem_ae_iff.2 h0] with y hy _
    simpa [Set.mem_singleton_iff] using hy
  have hlp0 : ((0 : TauCeti.PDE.ChannelStokes.CrossSectionL2) : ℝ → ℂ) =ᵐ[
      volume.restrict (Set.Ioo (-1 : ℝ) 1)] 0 := MeasureTheory.Lp.coeFn_zero _ _ _
  refine (ae_restrict_iff' measurableSet_Ioo).2 ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hae,
    (ae_restrict_iff' measurableSet_Ioo).1 hne0,
    (ae_restrict_iff' measurableSet_Ioo).1 hlp0]
    with y hy1 hy0 hz hyO
  have hmul := hy1 hyO
  have h2ξ : ((2 * ξ * y : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero hξ) (hy0 hyO))
  rw [Pi.zero_apply] at hmul
  rw [hz hyO, Pi.zero_apply]
  exact (mul_eq_zero.1 hmul).resolve_left h2ξ

private lemma inner_squireInv_osLapMap (ξ : ℝ) (f : TauCeti.PDE.ChannelStokes.CrossSectionL2)
    (φ : TauCeti.PDE.ChannelStokes.H2ZeroComplex) :
    ⟪squireInv ξ f, osLapMap ξ φ⟫_ℂ = ⟪f, h2ZeroToCrossL2 φ⟫_ℂ := by
  rw [squireInv_inner_symm]
  congr 1
  change h1ZeroToCrossL2 (squireInvH1 ξ (osLapMap ξ φ)) =
    h1ZeroToCrossL2 (TauCeti.PDE.ChannelStokes.h2ZeroToH1ZeroL φ)
  congr 1
  refine (squireInvH1_unique ξ (osLapMap ξ φ) φ.2.isInH2Interval ?_).symm
  filter_upwards [osLapMap_coeFn ξ φ] with y hy; exact hy.symm

private noncomputable def witnessV : ℝ → ℂ := clampedQuartic

private noncomputable def witnessW : ℝ → ℂ := fun y ↦
  ((1 - y ^ 2 : ℝ) : ℂ) + Complex.I * ((y * (1 - y ^ 2) : ℝ) : ℂ)

private noncomputable def witnessU (k_x k_z : ℝ) : ℝ → ℂ := fun y ↦
  ((-(k_z / k_x) * (1 - y ^ 2) : ℝ) : ℂ) -
    Complex.I * (((4 + k_z) / k_x * y * (1 - y ^ 2) : ℝ) : ℂ)

private lemma witnessV_cd : ContDiff ℝ 4 witnessV := by
  have h : ContDiff ℝ 4 fun y : ℝ ↦ (1 - y ^ 2) ^ 2 :=
    (contDiff_const.sub (contDiff_id.pow 2)).pow 2
  exact Complex.ofRealCLM.contDiff.comp h

private lemma witnessW_cd : ContDiff ℝ 3 witnessW := by
  have h1 : ContDiff ℝ 3 fun y : ℝ ↦ 1 - y ^ 2 := contDiff_const.sub (contDiff_id.pow 2)
  have h2 : ContDiff ℝ 3 fun y : ℝ ↦ y * (1 - y ^ 2) := contDiff_id.mul h1
  exact (Complex.ofRealCLM.contDiff.comp h1).add
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp h2))

private lemma witnessU_cd (k_x k_z : ℝ) : ContDiff ℝ 3 (witnessU k_x k_z) := by
  have h1 : ContDiff ℝ 3 fun y : ℝ ↦ -(k_z / k_x) * (1 - y ^ 2) :=
    contDiff_const.mul (contDiff_const.sub (contDiff_id.pow 2))
  have h2 : ContDiff ℝ 3 fun y : ℝ ↦ (4 + k_z) / k_x * y * (1 - y ^ 2) :=
    (contDiff_const.mul contDiff_id).mul (contDiff_const.sub (contDiff_id.pow 2))
  exact (Complex.ofRealCLM.contDiff.comp h1).sub
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp h2))

private lemma witness_modeDiv {k_x : ℝ} (hkx : k_x ≠ 0) (k_z y : ℝ) :
    modeDiv (k_x, k_z) (fun s ↦ ![witnessU k_x k_z s, witnessV s, witnessW s]) y = 0 := by
  have hdv : deriv witnessV y = ((-4 * y * (1 - y ^ 2) : ℝ) : ℂ) := deriv_clampedQuartic y
  rw [modeDiv_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    show (fun s ↦ ![witnessU k_x k_z s, witnessV s, witnessW s] 1) = witnessV from rfl]
  change Complex.I * (k_x : ℂ) * witnessU k_x k_z y + deriv witnessV y +
    Complex.I * (k_z : ℂ) * witnessW y = 0
  rw [hdv]
  simp only [witnessU, witnessW, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_one,
    Complex.ofReal_ofNat]
  field_simp [Complex.ofReal_ne_zero.mpr hkx]
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma deriv2_witnessV_zero : deriv (deriv clampedQuartic) (0 : ℝ) = (-4 : ℂ) := by
  have hdv : deriv clampedQuartic = fun s : ℝ ↦ (-4 * (s : ℂ) + 4 * (s : ℂ) ^ 3) :=
    funext fun s ↦ by rw [deriv_clampedQuartic s]; push_cast; ring
  have hd0 : HasDerivAt (fun s : ℝ ↦ (-4 * (s : ℂ) + 4 * (s : ℂ) ^ 3)) (-4 : ℂ) (0 : ℝ) := by
    have h1 := ((hasDerivAt_id' (0 : ℝ)).ofReal_comp.const_mul (-4 : ℂ)).fun_add
      (((hasDerivAt_id' (0 : ℝ)).ofReal_comp.pow 3).const_mul (4 : ℂ))
    convert h1 using 1; simp
  rw [hdv, hd0.deriv]

private lemma witness_dPsiNum_eq (k_z y : ℝ) :
    obliqueStreakDPsiNum2kz k_z witnessV witnessW y =
      6 * y * (1 - y ^ 2) * (3 - 7 * y ^ 2) - (2 * k_z) ^ 2 * y * (1 - y ^ 2) ^ 3 -
        4 * k_z * y * (1 - y ^ 2) * (5 - 5 * y ^ 2 + 4 * y ^ 4) := by
  have hvw_fn : (fun s : ℝ ↦ (witnessV s * star (witnessW s)).im) =
      fun s : ℝ ↦ -s * (1 - s ^ 2) ^ 3 := funext fun s ↦ by
    simp only [witnessV, clampedQuartic_apply, witnessW, star_add, star_mul', Complex.star_def,
      Complex.conj_I, Complex.conj_ofReal, Complex.mul_im, Complex.add_im, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_im]
    ring
  have hd1 : (deriv fun s : ℝ ↦ -s * (1 - s ^ 2) ^ 3) =
      fun s : ℝ ↦ -(1 - s ^ 2) ^ 3 + 6 * s ^ 2 * (1 - s ^ 2) ^ 2 := funext fun s ↦ by
    have hds := (hasDerivAt_id' s).fun_neg.fun_mul
      (((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_pow 2 s)).fun_pow 3)
    rw [hds.deriv]; simp; ring
  have hd2 : deriv (deriv fun s : ℝ ↦ -s * (1 - s ^ 2) ^ 3) y =
      6 * y * (1 - y ^ 2) * (3 - 7 * y ^ 2) := by
    rw [hd1]
    have hds :=
      (((hasDerivAt_const y (1 : ℝ)).fun_sub (hasDerivAt_pow 2 y)).fun_pow 3).fun_neg.fun_add
        (((hasDerivAt_pow 2 y).const_mul (6 : ℝ)).fun_mul
          (((hasDerivAt_const y (1 : ℝ)).fun_sub (hasDerivAt_pow 2 y)).fun_pow 2))
    rw [hds.deriv]; simp; ring
  have hnorm_fn : (fun s : ℝ ↦ ‖witnessV s‖ ^ 2 + ‖witnessW s‖ ^ 2) =
      fun s : ℝ ↦ (1 - s ^ 2) ^ 4 + (1 - s ^ 2) ^ 2 + s ^ 2 * (1 - s ^ 2) ^ 2 :=
    funext fun s ↦ by
      have hv1 : ‖witnessV s‖ ^ 2 = (1 - s ^ 2) ^ 4 := by
        simp only [witnessV, clampedQuartic_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        ring
      have hw1 : ‖witnessW s‖ ^ 2 = (1 - s ^ 2) ^ 2 + s ^ 2 * (1 - s ^ 2) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [witnessW, Complex.add_re, Complex.add_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_mul_re, Complex.I_mul_im]
        ring
      rw [hv1, hw1]; ring
  have hd_norm : deriv (fun s : ℝ ↦
      (1 - s ^ 2) ^ 4 + (1 - s ^ 2) ^ 2 + s ^ 2 * (1 - s ^ 2) ^ 2) y =
      -2 * y * (1 - y ^ 2) * (5 - 5 * y ^ 2 + 4 * y ^ 4) := by
    have ha := ((hasDerivAt_const y (1 : ℝ)).fun_sub (hasDerivAt_pow 2 y)).fun_pow 4
    have hb := ((hasDerivAt_const y (1 : ℝ)).fun_sub (hasDerivAt_pow 2 y)).fun_pow 2
    have hc := (hasDerivAt_pow 2 y).fun_mul
      (((hasDerivAt_const y (1 : ℝ)).fun_sub (hasDerivAt_pow 2 y)).fun_pow 2)
    rw [((ha.fun_add hb).fun_add hc).deriv]; simp; ring
  have hvw_y : (witnessV y * star (witnessW y)).im = -y * (1 - y ^ 2) ^ 3 :=
    congrFun hvw_fn y
  simp only [obliqueStreakDPsiNum2kz_apply, hvw_fn, hd2, hnorm_fn, hd_norm, hvw_y]
  ring

private lemma witness_dU_eq {k_x : ℝ} (hkx : k_x ≠ 0) (k_z y : ℝ) :
    obliqueStreakDu2kz k_z (witnessU k_x k_z) witnessV witnessW y =
      (2 * k_z / k_x) * y * (1 - y ^ 2) ^ 2 := by
  have huv_fn : (fun s : ℝ ↦ (witnessU k_x k_z s * star (witnessV s)).re) =
      fun s : ℝ ↦ -(k_z / k_x) * (1 - s ^ 2) ^ 3 := funext fun s ↦ by
    simp only [witnessU, witnessV, clampedQuartic_apply, Complex.star_def, Complex.conj_ofReal,
      Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have hduv : deriv (fun s : ℝ ↦ -(k_z / k_x) * (1 - s ^ 2) ^ 3) y =
      6 * (k_z / k_x) * y * (1 - y ^ 2) ^ 2 := by
    have hd := (((hasDerivAt_const y (1 : ℝ)).fun_sub (hasDerivAt_pow 2 y)).fun_pow 3).const_mul
      (-(k_z / k_x))
    rw [hd.deriv]; simp; ring
  have huw : (witnessU k_x k_z y * star (witnessW y)).im = -(4 / k_x) * y * (1 - y ^ 2) ^ 2 := by
    simp only [witnessU, witnessW, star_add, star_mul', Complex.star_def, Complex.conj_I,
      Complex.conj_ofReal, Complex.mul_im, Complex.mul_re, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    field_simp [hkx]; ring
  simp only [obliqueStreakDu2kz_apply, huv_fn, hduv, huw]
  field_simp [hkx]; ring

private noncomputable def witnessPhiFn : ℝ → ℂ := fun y ↦ ((y * (1 - y ^ 2) ^ 2 : ℝ) : ℂ)

private noncomputable def witnessPhiExt : ℝ → ℂ :=
  fun y ↦ if y ∈ Set.Icc (-1 : ℝ) 1 then witnessPhiFn y else 0

private lemma witnessPhi_h2 : TauCeti.PDE.ChannelStokes.IsInH2ZeroInterval witnessPhiExt := by
  have hφ_eq : Set.EqOn witnessPhiFn witnessPhiExt (Set.Icc (-1 : ℝ) 1) :=
    fun _ hy ↦ (ite_eq_left_iff.mpr (fun h ↦ absurd hy h)).symm
  have hφ_cd : ContDiff ℝ 2 witnessPhiFn := by
    have hpoly : ContDiff ℝ 2 fun y : ℝ ↦ y * (1 - y ^ 2) ^ 2 :=
      contDiff_id.mul ((contDiff_const.sub (contDiff_id.pow 2)).pow 2)
    exact Complex.ofRealCLM.contDiff.comp hpoly
  have h2 : TauCeti.PDE.ChannelStokes.IsInH2Interval witnessPhiExt :=
    (TauCeti.PDE.ChannelStokes.isInH2Interval_of_contDiff hφ_cd).congr_on_Icc hφ_eq
  have hφ_deriv : ∀ y : ℝ, HasDerivAt witnessPhiFn (((1 - y ^ 2) * (1 - 5 * y ^ 2) : ℝ) : ℂ) y :=
    fun y ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ s) 1 y := hasDerivAt_id y
      have h2' : HasDerivAt (fun s : ℝ ↦ (1 - s ^ 2) ^ 2)
          (2 * (1 - y ^ 2) ^ (2 - 1) * (0 - 2 * y ^ (2 - 1))) y :=
        ((hasDerivAt_const y (1 : ℝ)).fun_sub (hasDerivAt_pow 2 y)).fun_pow 2
      have h3 : HasDerivAt (fun s : ℝ ↦ s * (1 - s ^ 2) ^ 2)
          ((1 - y ^ 2) * (1 - 5 * y ^ 2)) y := by
        convert h1.fun_mul h2' using 1; ring
      exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y h3
  have hdw : ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      derivWithin witnessPhiExt (Set.Icc (-1 : ℝ) 1) y =
        (((1 - y ^ 2) * (1 - 5 * y ^ 2) : ℝ) : ℂ) := fun y hy ↦ by
    rw [derivWithin_congr hφ_eq.symm (hφ_eq.symm hy)]
    exact (hφ_deriv y).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by norm_num) y hy)
  refine TauCeti.PDE.ChannelStokes.isInH2ZeroInterval_iff.2 ⟨h2, ?_, ?_, ?_, ?_⟩
  · simp [witnessPhiExt, witnessPhiFn]
  · simp [witnessPhiExt, witnessPhiFn]
  · rw [hdw (-1) (Set.left_mem_Icc.2 (by norm_num))]; norm_num
  · rw [hdw 1 (Set.right_mem_Icc.2 (by norm_num))]; norm_num

private noncomputable def witnessPhi : TauCeti.PDE.ChannelStokes.H2ZeroComplex :=
  ⟨witnessPhiExt, witnessPhi_h2, fun _ hy ↦ ite_eq_right_iff.mpr (fun h ↦ absurd h hy)⟩

private lemma osInv_witnessDPsi_ne_zero (dPsiNumL2 : TauCeti.PDE.ChannelStokes.CrossSectionL2)
    (hd_coe : (dPsiNumL2 : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] fun y ↦
      ((6 * y * (1 - y ^ 2) * (3 - 7 * y ^ 2) - (2 * (1.14 : ℝ)) ^ 2 * y * (1 - y ^ 2) ^ 3 -
        4 * (1.14 : ℝ) * y * (1 - y ^ 2) * (5 - 5 * y ^ 2 + 4 * y ^ 4) : ℝ) : ℂ)) :
    osInv (2 * 1.14) (streakDPsi2kzL2 1.14 dPsiNumL2) ≠ 0 := by
  intro h0
  let dPsi2kz := streakDPsi2kzL2 1.14 dPsiNumL2
  have hψ_ae : (osInvH2 (2 * 1.14) dPsi2kz).1 =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] 0 := by
    have h1 : (osInv (2 * 1.14) dPsi2kz : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] 0 := by
      rw [h0]; exact MeasureTheory.Lp.coeFn_zero _ _ _
    rw [osInv_apply] at h1
    exact (h2ZeroToCrossL2_coeFn (osInvH2 (2 * 1.14) dPsi2kz)).symm.trans h1
  have hψ0 : osInvH2 (2 * 1.14) dPsi2kz = 0 := by
    ext y
    by_cases hy : y ∈ Set.Icc (-1 : ℝ) 1
    · have hi : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, (osInvH2 (2 * 1.14) dPsi2kz).1 t = 0 := fun t ht ↦ by
        by_contra hne
        let S : Set ℝ := Set.Ioo (-1 : ℝ) 1 ∩ {r | (osInvH2 (2 * 1.14) dPsi2kz).1 r ≠ 0}
        have hS : IsOpen S := isOpen_iff_mem_nhds.2 fun r hr ↦ by
          have hr_Icc : Set.Icc (-1 : ℝ) 1 ∈ 𝓝 r := Icc_mem_nhds hr.1.1 hr.1.2
          have hcont : ContinuousAt (osInvH2 (2 * 1.14) dPsi2kz).1 r := by
            have hcon := (osInvH2 (2 * 1.14)
              dPsi2kz).2.isInH1ZeroInterval.isInH1Interval.continuousOn.continuousWithinAt
              (Ioo_subset_Icc_self hr.1)
            exact hcon.continuousAt hr_Icc
          exact Filter.inter_mem (isOpen_Ioo.mem_nhds hr.1) (hcont.eventually_ne hr.2)
        have hpos : 0 < volume S := hS.measure_pos volume ⟨t, ht, hne⟩
        have hzero : volume S = 0 := by
          have hsub : S = {a | a ∈ Set.Ioo (-1 : ℝ) 1 ∧
              ¬ (osInvH2 (2 * 1.14) dPsi2kz).1 a = 0} := by ext x; simp [S]
          rw [hsub]; simpa only [EventuallyEq, ae_restrict_iff' measurableSet_Ioo, ae_iff,
            Pi.zero_apply, not_imp] using hψ_ae
        exact hpos.ne' hzero
      rcases eq_or_lt_of_le hy.1 with rfl | hy1
      · exact (osInvH2 (2 * 1.14) dPsi2kz).2.isInH1ZeroInterval.left_eq_zero
      · rcases eq_or_lt_of_le hy.2 with rfl | hy2
        · exact (osInvH2 (2 * 1.14) dPsi2kz).2.isInH1ZeroInterval.right_eq_zero
        · exact hi y ⟨hy1, hy2⟩
    · exact (osInvH2 (2 * 1.14) dPsi2kz).3 y hy
  have horth_φ : ⟪dPsiNumL2, h2ZeroToCrossL2 witnessPhi⟫_ℂ = 0 := by
    have hspec := osInvH2_spec (2 * 1.14) dPsi2kz witnessPhi
    rw [hψ0, map_zero, inner_zero_left] at hspec
    rw [← inner_squireInv_osLapMap (2 * 1.14) dPsiNumL2 witnessPhi]
    exact hspec.symm
  let g : ℝ → ℝ := fun y ↦
    y ^ 2 * (1 - y ^ 2) ^ 3 * (9.9984 + 8.8032 * y ^ 2 + 23.4384 * y ^ 4)
  have hint_eq : ⟪dPsiNumL2, h2ZeroToCrossL2 witnessPhi⟫_ℂ =
      ∫ y in (-1 : ℝ)..1, ((-g y : ℝ) : ℂ) := by
    rw [crossSectionL2_inner_eq]
    refine intervalIntegral_congr_ae_Ioo ?_
    have hmem : ∀ᵐ y ∂(volume.restrict (Set.Ioo (-1 : ℝ) 1)), y ∈ Set.Icc (-1 : ℝ) 1 := by
      rw [ae_restrict_iff' measurableSet_Ioo]
      exact Eventually.of_forall fun y hy ↦ Ioo_subset_Icc_self hy
    filter_upwards [hd_coe, h2ZeroToCrossL2_coeFn witnessPhi, hmem] with y h1 h2 hyI
    rw [h1, h2]
    change star _ * witnessPhiExt y = _
    simp only [witnessPhiExt, ite_eq_left_iff.mpr (fun h ↦ absurd hyI h), witnessPhiFn,
      Complex.star_def, Complex.conj_ofReal]
    dsimp only [g]
    push_cast; ring
  have hint0 : ∫ y in Set.Ioc (-1 : ℝ) 1, g y = 0 := by
    have hre := congrArg (fun z : ℂ ↦ -z.re) horth_φ
    rw [hint_eq, intervalIntegral.integral_ofReal, Complex.ofReal_re,
      intervalIntegral.integral_neg, neg_neg, Complex.zero_re, neg_zero] at hre
    rw [← intervalIntegral.integral_of_le neg_one_le_one_channel]
    exact hre
  have hnn_ae : 0 ≤ᵐ[volume.restrict (Set.Ioc (-1 : ℝ) 1)] g := by
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
    refine Eventually.of_forall fun y hy ↦ ?_
    have h1y : 0 ≤ 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
    dsimp only [g]
    positivity
  have hi_g : IntegrableOn g (Set.Ioc (-1 : ℝ) 1) volume :=
    (by fun_prop : Continuous g).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hae0 : g =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] 0 :=
    MeasureTheory.ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioc_self
      ((MeasureTheory.integral_eq_zero_iff_of_nonneg_ae hnn_ae hi_g).1 hint0)
  have hhalf_zero : g (1 / 2) = 0 := by
    by_contra hne
    let S : Set ℝ := Set.Ioo (-1 : ℝ) 1 ∩ {t | g t ≠ 0}
    have hS : IsOpen S := isOpen_Ioo.inter
      ((by fun_prop : Continuous g).isOpen_preimage {0}ᶜ isOpen_compl_singleton)
    have hpos : 0 < volume S := hS.measure_pos volume ⟨1 / 2, ⟨by norm_num, by norm_num⟩, hne⟩
    have hzero : volume S = 0 := by
      have hsub : S = {a | a ∈ Set.Ioo (-1 : ℝ) 1 ∧ ¬ g a = 0} := by ext x; simp [S]
      rw [hsub]; simpa only [EventuallyEq, ae_restrict_iff' measurableSet_Ioo, ae_iff,
        Pi.zero_apply, not_imp] using hae0
    exact hpos.ne' hzero
  dsimp only [g] at hhalf_zero
  norm_num at hhalf_zero

/-- Non-vacuous intended-domain witness for Appendix C optimization (`app.optim`) on Poiseuille
channel flow (`U(y) = 1 - y²`, `c = 0.396`, `k_x = 0.74`, `k_z = 1.14`, any `0 < Re` and in
particular `Re = 2000`): constructs a smooth divergence-free clamped oblique mode
`(uHat, vHat, wHat)` and its exact normalized moving-frame linearized Poiseuille momentum forcing
`d1` (`‖d1‖ = 1`), showing that `IsFeasibleStreakOpt` is inhabited with strictly positive lift-up
forcing, direct forcing, and quartically scaling streak energy `0 < ‖us2‖²`. -/
theorem poiseuille_streakOpt_nonvacuous_witness {Re : ℝ} (hRe : 0 < Re) :
    let k_x : ℝ := 0.74
    let k_z : ℝ := 1.14
    let c_ph : ℝ := 0.396
    ∃ (d1 : WithLp 2 (Fin 3 → TauCeti.PDE.ChannelStokes.CrossSectionL2))
      (u1 : Fin 3 → ℝ → ℂ)
      (dPsiNumL2 dPsi2kz dUL2 us2 : TauCeti.PDE.ChannelStokes.CrossSectionL2),
      IsFeasibleStreakOpt Re k_x k_z c_ph d1 u1 dPsiNumL2 dPsi2kz dUL2 us2 ∧
      dPsi2kz ≠ 0 ∧ dUL2 ≠ 0 ∧
      poiseuilleSteadyStreakLiftUp2kz Re k_z dPsi2kz ≠ 0 ∧
      steadyStreakDirect2kz Re k_z dUL2 ≠ 0 ∧
      0 < ‖us2‖ ^ 2 := by
  intro k_x k_z c_ph
  have hRe_ne : Re ≠ 0 := hRe.ne'
  have hkx_ne : k_x ≠ 0 := by norm_num [k_x]
  have hkz_ne : k_z ≠ 0 := by norm_num [k_z]
  let vHat := witnessV
  let wHat := witnessW
  let uHat := witnessU k_x k_z
  let d_raw_fn : Fin 3 → ℝ → ℂ := fun j y ↦ match j with
    | 0 => -(((1 / Re : ℝ) : ℂ) * modeLaplacian (k_x, k_z) uHat y -
        Complex.I * (k_x : ℂ) * ((1 - y ^ 2 - c_ph : ℝ) : ℂ) * uHat y -
        ((-2 * y : ℝ) : ℂ) * vHat y)
    | 1 => -(((1 / Re : ℝ) : ℂ) * modeLaplacian (k_x, k_z) vHat y -
        Complex.I * (k_x : ℂ) * ((1 - y ^ 2 - c_ph : ℝ) : ℂ) * vHat y)
    | 2 => -(((1 / Re : ℝ) : ℂ) * modeLaplacian (k_x, k_z) wHat y -
        Complex.I * (k_x : ℂ) * ((1 - y ^ 2 - c_ph : ℝ) : ℂ) * wHat y)
  have hd_cont : ∀ j : Fin 3, Continuous (d_raw_fn j) := by
    intro j
    have hu2 : Continuous (deriv (deriv uHat)) :=
      (((witnessU_cd k_x k_z).deriv' (n := 2)).deriv' (n := 1)).continuous
    have hv2 : Continuous (deriv (deriv vHat)) :=
      ((witnessV_cd.deriv' (n := 3)).deriv' (n := 2)).continuous
    have hw2 : Continuous (deriv (deriv wHat)) :=
      ((witnessW_cd.deriv' (n := 2)).deriv' (n := 1)).continuous
    have hcu := (witnessU_cd k_x k_z).continuous
    have hcv := witnessV_cd.continuous
    have hcw := witnessW_cd.continuous
    have hcp : Continuous fun y : ℝ ↦ ((1 - y ^ 2 - c_ph : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (by fun_prop)
    have hcy : Continuous fun y : ℝ ↦ ((-2 * y : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (by fun_prop)
    fin_cases j <;>
      · simp only [d_raw_fn, modeLaplacian_apply]
        fun_prop
  have hd_diff : ∀ j : Fin 3, Differentiable ℝ (d_raw_fn j) := by
    intro j
    have hu2 : Differentiable ℝ (deriv (deriv uHat)) :=
      (((witnessU_cd k_x k_z).deriv' (n := 2)).deriv' (n := 1)).differentiable (by simp)
    have hv2 : Differentiable ℝ (deriv (deriv vHat)) :=
      ((witnessV_cd.deriv' (n := 3)).deriv' (n := 2)).differentiable (by simp)
    have hw2 : Differentiable ℝ (deriv (deriv wHat)) :=
      ((witnessW_cd.deriv' (n := 2)).deriv' (n := 1)).differentiable (by simp)
    have hdu := (witnessU_cd k_x k_z).differentiable (by simp)
    have hdv := witnessV_cd.differentiable (by simp)
    have hdw := witnessW_cd.differentiable (by simp)
    have hdp : Differentiable ℝ fun y : ℝ ↦ ((1 - y ^ 2 - c_ph : ℝ) : ℂ) :=
      Complex.ofRealCLM.differentiable.comp
        (((differentiable_const (1 : ℝ)).sub (differentiable_id.pow 2)).sub_const c_ph)
    have hdy : Differentiable ℝ fun y : ℝ ↦ ((-2 * y : ℝ) : ℂ) :=
      Complex.ofRealCLM.differentiable.comp (differentiable_id.const_mul (-2 : ℝ))
    fin_cases j <;>
      · simp only [d_raw_fn, modeLaplacian_apply]
        fun_prop
  have hd_l2 : ∀ j : Fin 3, TauCeti.IsInL2Interval (-1) 1 (d_raw_fn j) := fun j ↦
    TauCeti.isInL2Interval_of_continuousOn (hd_cont j).continuousOn
  let d_raw : WithLp 2 (Fin 3 → TauCeti.PDE.ChannelStokes.CrossSectionL2) :=
    WithLp.toLp 2 fun j ↦ toCrossSectionL2 (hd_l2 j)
  have hd_ne : d_raw ≠ 0 := by
    intro h0
    have h1 : toCrossSectionL2 (hd_l2 1) = 0 := congrFun (congrArg WithLp.ofLp h0) 1
    have hval := crossSectionL2_eq_zero_of_ae_zero (hd_cont 1).continuousOn (hd_l2 1) h1
      (y := (0 : ℝ)) ⟨by norm_num, by norm_num⟩
    have him := congrArg Complex.im hval
    simp only [d_raw_fn, modeLaplacian_apply, vHat, witnessV, deriv2_witnessV_zero,
      clampedQuartic_apply, Complex.zero_im, Complex.neg_im, Complex.sub_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      zero_pow two_ne_zero, sub_zero, one_pow] at him
    norm_num [k_x, c_ph] at him
  have hnorm_pos : 0 < ‖d_raw‖ := norm_pos_iff.mpr hd_ne
  let scale : ℝ := ‖d_raw‖⁻¹
  let d1 : WithLp 2 (Fin 3 → TauCeti.PDE.ChannelStokes.CrossSectionL2) := (scale : ℂ) • d_raw
  have hd1_norm : ‖d1‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
      inv_mul_cancel₀ hnorm_pos.ne']
  let u1_raw : Fin 3 → ℝ → ℂ := ![uHat, vHat, wHat]
  let u1 : Fin 3 → ℝ → ℂ := (scale : ℂ) • u1_raw
  have hlin_raw : IsPoiseuilleLinearizedResponse Re k_x k_z c_ph d_raw u1_raw := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, 0, d_raw_fn, differentiable_const 0, hd_diff, ?_, ?_, ?_, ?_⟩
    · intro j
      fin_cases j
      · exact witnessU_cd k_x k_z
      · exact witnessV_cd.of_le (by norm_num)
      · exact witnessW_cd
    · exact contDiff_clampedQuartic.of_le (by simp)
    · intro j
      fin_cases j
      · simp [u1_raw, uHat, witnessU]
      · simp [u1_raw, vHat, witnessV]
      · simp [u1_raw, wHat, witnessW]
    · change deriv clampedQuartic (-1) = 0
      rw [deriv_clampedQuartic]; norm_num
    · change deriv clampedQuartic 1 = 0
      rw [deriv_clampedQuartic]; norm_num
    · intro y
      exact witness_modeDiv hkx_ne k_z y
    · intro j
      exact toCrossSectionL2_coeFn (hd_l2 j)
    · intro y
      simp only [u1_raw, d_raw_fn, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply]
      rw [TauCeti.PDE.poiseuilleProfile_apply y]
      ring
    · intro y
      simp only [u1_raw, d_raw_fn, Matrix.cons_val_one, Matrix.cons_val_zero]
      have hd0 : deriv (0 : ℝ → ℂ) y = 0 := by simp [Pi.zero_def]
      rw [TauCeti.PDE.poiseuilleProfile_apply y, hd0]
      ring
    · intro y
      simp only [u1_raw, d_raw_fn, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        Pi.zero_apply]
      rw [TauCeti.PDE.poiseuilleProfile_apply y]
      ring
  have hlin_u1 : IsPoiseuilleLinearizedResponse Re k_x k_z c_ph d1 u1 :=
    isChannelLinearizedResponse_smul (scale : ℂ) hlin_raw
  let dPsiNum_raw : ℝ → ℂ := fun y ↦ (obliqueStreakDPsiNum2kz k_z vHat wHat y : ℂ)
  let dU_raw : ℝ → ℂ := fun y ↦ (obliqueStreakDu2kz k_z uHat vHat wHat y : ℂ)
  have hdPsiNum_eq : ∀ y, dPsiNum_raw y =
      ((6 * y * (1 - y ^ 2) * (3 - 7 * y ^ 2) - (2 * k_z) ^ 2 * y * (1 - y ^ 2) ^ 3 -
        4 * k_z * y * (1 - y ^ 2) * (5 - 5 * y ^ 2 + 4 * y ^ 4) : ℝ) : ℂ) := fun y ↦ by
    simp only [dPsiNum_raw, vHat, wHat, witness_dPsiNum_eq]
  have hdU_eq : ∀ y, dU_raw y = (((2 * k_z / k_x) * y * (1 - y ^ 2) ^ 2 : ℝ) : ℂ) := fun y ↦ by
    simp only [dU_raw, uHat, vHat, wHat, witness_dU_eq hkx_ne]
  have hdPsiNum_l2_raw : TauCeti.IsInL2Interval (-1) 1 dPsiNum_raw :=
    TauCeti.isInL2Interval_of_continuousOn (by
      have hc : Continuous dPsiNum_raw := by
        have heq : dPsiNum_raw = _ := funext hdPsiNum_eq
        rw [heq]; exact Complex.continuous_ofReal.comp (by fun_prop)
      exact hc.continuousOn)
  have hdU_l2_raw : TauCeti.IsInL2Interval (-1) 1 dU_raw :=
    TauCeti.isInL2Interval_of_continuousOn (by
      have hc : Continuous dU_raw := by
        have heq : dU_raw = _ := funext hdU_eq
        rw [heq]; exact Complex.continuous_ofReal.comp (by fun_prop)
      exact hc.continuousOn)
  let dPsiNumL2_raw := toCrossSectionL2 hdPsiNum_l2_raw
  let dPsi2kz_raw := streakDPsi2kzL2 k_z dPsiNumL2_raw
  let dUL2_raw := toCrossSectionL2 hdU_l2_raw
  let us1_raw := poiseuilleSteadyStreakLiftUp2kz Re k_z dPsi2kz_raw
  let us2_raw := steadyStreakDirect2kz Re k_z dUL2_raw
  let us_raw := poiseuilleSteadyStreak2kz Re k_z dPsi2kz_raw dUL2_raw
  have hdPsi_odd : crossReflectL dPsiNumL2_raw = -dPsiNumL2_raw := by
    apply MeasureTheory.Lp.ext
    filter_upwards [crossReflectL_coeFn dPsiNumL2_raw, toCrossSectionL2_coeFn hdPsiNum_l2_raw,
      MeasureTheory.Lp.coeFn_neg dPsiNumL2_raw,
      measurePreserving_neg_Ioo.quasiMeasurePreserving.ae (toCrossSectionL2_coeFn hdPsiNum_l2_raw)]
      with y h1 h2 h3 h4
    rw [h1, reflectFun_apply, h4, h3, Pi.neg_apply, h2, hdPsiNum_eq, hdPsiNum_eq]
    push_cast; ring
  have hdU_odd : crossReflectL dUL2_raw = -dUL2_raw := by
    apply MeasureTheory.Lp.ext
    filter_upwards [crossReflectL_coeFn dUL2_raw, toCrossSectionL2_coeFn hdU_l2_raw,
      MeasureTheory.Lp.coeFn_neg dUL2_raw,
      measurePreserving_neg_Ioo.quasiMeasurePreserving.ae (toCrossSectionL2_coeFn hdU_l2_raw)]
      with y h1 h2 h3 h4
    rw [h1, reflectFun_apply, h4, h3, Pi.neg_apply, h2, hdU_eq, hdU_eq]
    push_cast; ring
  have hus1_even : crossReflectL us1_raw = us1_raw := by
    simp only [us1_raw, poiseuilleSteadyStreakLiftUp2kz_apply, map_smul, squireInv_reflect,
      poiseuilleLiftUp_reflect, osInv_reflect, dPsi2kz_raw, streakDPsi2kzL2_apply, hdPsi_odd,
      map_neg, neg_neg]
  have hus2_odd : crossReflectL us2_raw = -us2_raw := by
    simp only [us2_raw, steadyStreakDirect2kz_apply, map_smul, squireInv_reflect, hdU_odd, map_neg,
      smul_neg]
  have horth : ⟪us1_raw, us2_raw⟫_ℂ = 0 := by
    have h1 : ⟪us1_raw, us2_raw⟫_ℂ = ⟪crossReflectL us1_raw, crossReflectL us2_raw⟫_ℂ := by
      rw [crossReflectL_inner, crossReflectL_involutive]
    rw [hus1_even, hus2_odd, inner_neg_right] at h1
    have h2 : ⟪us1_raw, us2_raw⟫_ℂ + ⟪us1_raw, us2_raw⟫_ℂ = 0 := by linear_combination h1
    simpa [two_mul] using h2
  have hdU_ne : dUL2_raw ≠ 0 := by
    intro hz
    have hcont : Continuous dU_raw := by
      rw [show dU_raw = _ from funext hdU_eq]
      exact Complex.continuous_ofReal.comp (by fun_prop)
    have hval := crossSectionL2_eq_zero_of_ae_zero hcont.continuousOn hdU_l2_raw hz
      (y := (1 / 2 : ℝ)) ⟨by norm_num, by norm_num⟩
    rw [hdU_eq] at hval
    have hre := congrArg Complex.re hval
    norm_num [k_x, k_z] at hre
  have hus2_ne : us2_raw ≠ 0 := by
    intro hz
    have h1 : squireInv (2 * k_z) dUL2_raw = 0 := by
      have : (-Re : ℂ) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hRe_ne)
      exact (smul_eq_zero.1 hz).resolve_left this
    exact hdU_ne (squireInv_injective (2 * k_z) (h1.trans (map_zero _).symm))
  have hdPsiNum_ne : dPsiNumL2_raw ≠ 0 := by
    intro hz
    have hcont : Continuous dPsiNum_raw := by
      rw [show dPsiNum_raw = _ from funext hdPsiNum_eq]
      exact Complex.continuous_ofReal.comp (by fun_prop)
    have hval := crossSectionL2_eq_zero_of_ae_zero hcont.continuousOn hdPsiNum_l2_raw hz
      (y := (1 / 2 : ℝ)) ⟨by norm_num, by norm_num⟩
    rw [hdPsiNum_eq] at hval
    have hre := congrArg Complex.re hval
    norm_num [k_z] at hre
  have hdPsi_ne : dPsi2kz_raw ≠ 0 := by
    intro hz
    exact hdPsiNum_ne (squireInv_injective (2 * k_z) (hz.trans (map_zero _).symm))
  have hos_ne : osInv (2 * k_z) dPsi2kz_raw ≠ 0 := by
    apply osInv_witnessDPsi_ne_zero dPsiNumL2_raw
    filter_upwards [toCrossSectionL2_coeFn hdPsiNum_l2_raw] with y hy
    rw [hy, hdPsiNum_eq]
  have hus1_ne : us1_raw ≠ 0 := by
    intro hz
    have h1 : squireInv (2 * k_z)
        (poiseuilleLiftUp (2 * k_z) (osInv (2 * k_z) dPsi2kz_raw)) = 0 := by
      have : (Re ^ 2 : ℂ) ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hRe_ne)
      exact (smul_eq_zero.1 hz).resolve_left this
    have h2 := squireInv_injective (2 * k_z) (h1.trans (map_zero _).symm)
    have h3 := poiseuilleLiftUp_injective (mul_ne_zero two_ne_zero hkz_ne)
      (h2.trans (map_zero _).symm)
    exact hos_ne h3
  have hus_pos : 0 < ‖us_raw‖ ^ 2 := by
    have hsq : ‖us_raw‖ ^ 2 = ‖us1_raw‖ ^ 2 + ‖us2_raw‖ ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ),
        ← inner_self_eq_norm_sq (𝕜 := ℂ)]
      change (⟪us1_raw + us2_raw, us1_raw + us2_raw⟫_ℂ).re =
        (⟪us1_raw, us1_raw⟫_ℂ).re + (⟪us2_raw, us2_raw⟫_ℂ).re
      have hrev : ⟪us2_raw, us1_raw⟫_ℂ = 0 := by
        rw [← inner_conj_symm, horth, map_zero]
      rw [inner_add_left, inner_add_right, inner_add_right, horth, hrev]
      simp
    have h2pos : 0 < ‖us2_raw‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hus2_ne)
    nlinarith [sq_nonneg ‖us1_raw‖]
  let dPsiNumL2 := (scale ^ 2 : ℂ) • dPsiNumL2_raw
  let dPsi2kz := (scale ^ 2 : ℂ) • dPsi2kz_raw
  let dUL2 := (scale ^ 2 : ℂ) • dUL2_raw
  let us2 := (scale ^ 2 : ℂ) • us_raw
  have hsc_pos : 0 < scale := inv_pos.mpr hnorm_pos
  have hsc2_ne : (scale ^ 2 : ℂ) ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hsc_pos.ne')
  refine ⟨d1, u1, dPsiNumL2, dPsi2kz, dUL2, us2, ⟨hd1_norm, hlin_u1, ?_, ?_, ?_, ?_⟩,
      ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [MeasureTheory.Lp.coeFn_smul (scale ^ 2 : ℂ) dPsiNumL2_raw,
      toCrossSectionL2_coeFn hdPsiNum_l2_raw] with y hy1 hy2
    rw [hy1, Pi.smul_apply, smul_eq_mul, hy2]
    change (scale : ℂ) ^ 2 * (obliqueStreakDPsiNum2kz k_z (u1_raw 1) (u1_raw 2) y : ℂ) =
      (obliqueStreakDPsiNum2kz k_z (fun s ↦ (scale : ℂ) * u1_raw 1 s)
        (fun s ↦ (scale : ℂ) * u1_raw 2 s) y : ℂ)
    rw [obliqueStreakDPsiNum2kz_smul]; push_cast; ring
  · change (scale ^ 2 : ℂ) • streakDPsi2kzL2 k_z dPsiNumL2_raw =
        streakDPsi2kzL2 k_z ((scale ^ 2 : ℂ) • dPsiNumL2_raw)
    rw [streakDPsi2kzL2_apply, streakDPsi2kzL2_apply, map_smul]
  · filter_upwards [MeasureTheory.Lp.coeFn_smul (scale ^ 2 : ℂ) dUL2_raw,
      toCrossSectionL2_coeFn hdU_l2_raw] with y hy1 hy2
    rw [hy1, Pi.smul_apply, smul_eq_mul, hy2]
    change (scale : ℂ) ^ 2 * (obliqueStreakDu2kz k_z (u1_raw 0) (u1_raw 1) (u1_raw 2) y : ℂ) =
      (obliqueStreakDu2kz k_z (fun s ↦ (scale : ℂ) * u1_raw 0 s)
        (fun s ↦ (scale : ℂ) * u1_raw 1 s) (fun s ↦ (scale : ℂ) * u1_raw 2 s) y : ℂ)
    rw [obliqueStreakDu2kz_smul]; push_cast; ring
  · simp only [us2, us_raw, poiseuilleSteadyStreak2kz_apply, poiseuilleSteadyStreakLiftUp2kz_apply,
      steadyStreakDirect2kz_apply, dPsi2kz, dUL2, map_smul, smul_add, smul_smul]
    congr 1 <;> congr 1 <;> ring
  · exact smul_ne_zero hsc2_ne hdPsi_ne
  · exact smul_ne_zero hsc2_ne hdU_ne
  · simp only [poiseuilleSteadyStreakLiftUp2kz_apply, dPsi2kz, map_smul]
    rw [smul_smul, mul_comm, ← smul_smul]
    exact smul_ne_zero hsc2_ne hus1_ne
  · simp only [steadyStreakDirect2kz_apply, dUL2, map_smul]
    rw [smul_smul, mul_comm, ← smul_smul]
    exact smul_ne_zero hsc2_ne hus2_ne
  · rw [norm_smul, Complex.norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsc_pos,
      mul_pow]
    exact mul_pos (pow_pos (sq_pos_of_pos hsc_pos) 2) hus_pos

end AppendixCOptimization

end Papers.arxiv_2602_09137

end
