module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rommel Tchinda Djeudjo, Gourab Kumar Sar,
   Timoteo Carletti, "The role of asymmetric time delay and its structure in 1D swarmalators",
   arXiv:2605.11713 (v1), https://arxiv.org/abs/2605.11713. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ConstantDelay
public import Papers.arxiv_2605_11713.Model

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Two-Cluster $\pi$-State Existence and Linear Stability for Symmetric Delay

Formalization of Appendix B ("Symmetric delay", `TCarlettiEtAl.tex`,
Eqs. (B1)–(B6)) of Tchinda Djeudjo, Sar,
and Carletti (2026), *"The role of asymmetric time delay and its structure in 1D swarmalators"*
(`arXiv:2605.11713v1`), under standard Lean axioms:

1. **Two-cluster $\pi$-state existence equations**: traveling two-cluster ansatz
   `symmTwoClusterTrajectory`, exact vector-field evaluation `symmDelayRHS_twoClusterTrajectory`,
   and global classical DDE solution characterization `symmTwoClusterTrajectory_isGlobalSol_iff`
   on $[-\tau, \infty)$ ($\tau > 0$).
2. **Coupled Fréchet linearization**: trigonometric interaction coefficients `symmPiCoeffC` ($C$)
   and `symmPiCoeffS` ($S$), coupled linearized operator `symmPiStateLinOp` (and continuous linear
   map `symmPiStateLinCLM`), and exact Fréchet derivative `hasFDerivAt_symmDelayRHS_twoCluster` of
   `symmDelayRHS` along the two-cluster trajectory.
3. **Zero-mode ($m = 0$) and nonzero-mode ($m \neq 0$) spectral equations**: uniform-mode
   characteristic quasipolynomial `symmPiZeroModeCharPoly` (`exists_nonzero_symmPiZeroMode_iff`),
   nonzero-mode reduction `symmPiStateLinOp_of_sum_eq_zero`, quadratic characteristic polynomial
   `symmPiNonzeroModeCharPoly` (`exists_nonzero_symmPiNonzeroMode_iff`), Routh–Hurwitz stability
   characterization `symmPiNonzeroMode_stable_iff`, and explicit static/active $\pi$-state
   witnesses.

## Main declarations

- Two-cluster ansatz and existence: `symmTwoClusterTrajectory`, `symmTwoClusterTrajectory_def`,
  `symmTwoClusterTrajectory_fst`, `symmTwoClusterTrajectory_snd`,
  `continuous_symmTwoClusterTrajectory`, `hasDerivAt_symmTwoClusterTrajectory`,
  `symmDelayRHS_twoClusterTrajectory`, `symmTwoClusterTrajectory_isGlobalSol_iff`.
- Coupled linearization: `symmPiCoeffC`, `symmPiCoeffC_def`, `symmPiCoeffS`, `symmPiCoeffS_def`,
  `symmPiStateLinOp`, `symmPiStateLinOp_def`, `symmPiStateLinOp_fst`, `symmPiStateLinOp_snd`,
  `symmPiStateLinCLM`, `symmPiStateLinCLM_apply`, `hasFDerivAt_symmDelayRHS_twoCluster`.
- Modal characteristic equations and stability: `symmPiZeroModeCharPoly`,
  `symmPiZeroModeCharPoly_def`, `exists_nonzero_symmPiZeroMode_iff`,
  `symmPiStateLinOp_of_sum_eq_zero`, `symmPiNonzeroModeCharPoly`, `symmPiNonzeroModeCharPoly_def`,
  `exists_nonzero_symmPiNonzeroMode_iff`, `symmPiNonzeroMode_stable_iff`.
- Concrete witnesses: `symmTwoClusterTrajectory_zero_freq_isGlobalSol`,
  `symmPiNonzeroMode_static_stable_iff`, `symmTwoClusterTrajectory_half_pi_isGlobalSol`.

## Source correspondence

- Appendix B (Eqs. (B1)–(B6)): all declarations in this module.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_11713

/-! ### 1. Two-Cluster Trajectory and Existence Equations -/

section TwoClusterExistence

/-- Traveling two-cluster $\pi$-state trajectory $x_i(t) = x_s + \omega_1 t + \chi_i$,
$\theta_i(t) = \theta_s + \omega_2 t + \chi_i$. -/
@[expose]
def symmTwoClusterTrajectory (N : ℕ) (xs θs : ℝ) (χ : Fin N → ℝ) (ω₁ ω₂ t : ℝ) : SwarmState N :=
  twoClusterState N (xs + ω₁ * t) (θs + ω₂ * t) χ

/-- Definitional unfolding of `symmTwoClusterTrajectory`. -/
theorem symmTwoClusterTrajectory_def (N : ℕ) (xs θs : ℝ) (χ : Fin N → ℝ) (ω₁ ω₂ t : ℝ) :
    symmTwoClusterTrajectory N xs θs χ ω₁ ω₂ t =
      twoClusterState N (xs + ω₁ * t) (θs + ω₂ * t) χ := rfl

/-- Spatial coordinate of `symmTwoClusterTrajectory`. -/
@[simp] theorem symmTwoClusterTrajectory_fst (N : ℕ) (xs θs : ℝ) (χ : Fin N → ℝ) (ω₁ ω₂ t : ℝ)
    (i : Fin N) : (symmTwoClusterTrajectory N xs θs χ ω₁ ω₂ t).1 i = xs + ω₁ * t + χ i := rfl

/-- Phase coordinate of `symmTwoClusterTrajectory`. -/
@[simp] theorem symmTwoClusterTrajectory_snd (N : ℕ) (xs θs : ℝ) (χ : Fin N → ℝ) (ω₁ ω₂ t : ℝ)
    (i : Fin N) : (symmTwoClusterTrajectory N xs θs χ ω₁ ω₂ t).2 i = θs + ω₂ * t + χ i := rfl

/-- Continuity in time of `symmTwoClusterTrajectory`. -/
theorem continuous_symmTwoClusterTrajectory (N : ℕ) (xs θs : ℝ) (χ : Fin N → ℝ) (ω₁ ω₂ : ℝ) :
    Continuous (symmTwoClusterTrajectory N xs θs χ ω₁ ω₂) := by
  refine Continuous.prodMk (continuous_pi fun i ↦ ?_) (continuous_pi fun i ↦ ?_) <;> fun_prop

/-- Time derivative of `symmTwoClusterTrajectory` is the uniform velocity $(\omega_1, \omega_2)$. -/
theorem hasDerivAt_symmTwoClusterTrajectory (N : ℕ) (xs θs : ℝ) (χ : Fin N → ℝ) (ω₁ ω₂ t : ℝ) :
    HasDerivAt (symmTwoClusterTrajectory N xs θs χ ω₁ ω₂) (fun _ ↦ ω₁, fun _ ↦ ω₂) t := by
  refine HasDerivAt.prodMk (hasDerivAt_pi.mpr fun i ↦ ?_) (hasDerivAt_pi.mpr fun i ↦ ?_)
  · simpa using (((hasDerivAt_id' t).const_mul ω₁).const_add xs).add_const (χ i)
  · simpa using (((hasDerivAt_id' t).const_mul ω₂).const_add θs).add_const (χ i)

private lemma sin_neg_add_cluster_diff (a x y : ℝ) (hx : x = 0 ∨ x = Real.pi)
    (hy : y = 0 ∨ y = Real.pi) :
    Real.sin (-a + (x - y)) = if x = y then -Real.sin a else Real.sin a := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · simp [Real.sin_neg]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm Real.pi_ne_zero)]
    have harg : -a + (0 - Real.pi) = -a - Real.pi := by ring
    rw [harg, Real.sin_sub_pi, Real.sin_neg, neg_neg]
  · simp [Real.sin_add_pi]
  · simp [Real.sin_neg]

private lemma cos_neg_add_cluster_diff (a x y : ℝ) (hx : x = 0 ∨ x = Real.pi)
    (hy : y = 0 ∨ y = Real.pi) :
    Real.cos (-a + (x - y)) = if x = y then Real.cos a else -Real.cos a := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · simp [Real.cos_neg]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm Real.pi_ne_zero)]
    have harg : -a + (0 - Real.pi) = -a - Real.pi := by ring
    rw [harg, Real.cos_sub_pi, Real.cos_neg]
  · simp [Real.cos_add_pi]
  · simp [Real.cos_neg]

private lemma sin_mul_cos_twoCluster_diff (a b x y : ℝ) (hx : x = 0 ∨ x = Real.pi)
    (hy : y = 0 ∨ y = Real.pi) :
    Real.sin (-a + (x - y)) * Real.cos (-b + (x - y)) = -Real.sin a * Real.cos b := by
  rw [sin_neg_add_cluster_diff a x y hx hy, cos_neg_add_cluster_diff b x y hx hy]
  split_ifs <;> ring

private lemma twoClusterTrajectory_diff_fst (N : ℕ) (xs θs : ℝ) (χ : Fin N → ℝ)
    (ω₁ ω₂ t τ : ℝ) (j i : Fin N) :
    (symmTwoClusterTrajectory N xs θs χ ω₁ ω₂ (t - τ)).1 j -
      (symmTwoClusterTrajectory N xs θs χ ω₁ ω₂ t).1 i = -(ω₁ * τ) + (χ j - χ i) := by
  simp only [symmTwoClusterTrajectory_fst]; ring

private lemma twoClusterTrajectory_diff_snd (N : ℕ) (xs θs : ℝ) (χ : Fin N → ℝ)
    (ω₁ ω₂ t τ : ℝ) (j i : Fin N) :
    (symmTwoClusterTrajectory N xs θs χ ω₁ ω₂ (t - τ)).2 j -
      (symmTwoClusterTrajectory N xs θs χ ω₁ ω₂ t).2 i = -(ω₂ * τ) + (χ j - χ i) := by
  simp only [symmTwoClusterTrajectory_snd]; ring

/-- Exact evaluation of `symmDelayRHS` along a two-cluster $\pi$-state trajectory with
$\chi_i \in \{0, \pi\}$ and $N \ge 1$. -/
theorem symmDelayRHS_twoClusterTrajectory {N : ℕ} (hN : 1 ≤ N) (J K xs θs τ ω₁ ω₂ t : ℝ)
    (χ : Fin N → ℝ) (hχ : ∀ i : Fin N, χ i = 0 ∨ χ i = Real.pi) :
    symmDelayRHS N J K (symmTwoClusterTrajectory N xs θs χ ω₁ ω₂ t)
      (symmTwoClusterTrajectory N xs θs χ ω₁ ω₂ (t - τ)) =
      (fun _ ↦ -J * Real.sin (ω₁ * τ) * Real.cos (ω₂ * τ),
       fun _ ↦ -K * Real.sin (ω₂ * τ) * Real.cos (ω₁ * τ)) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext i
  · simp only [symmDelayRHS_fst, twoClusterTrajectory_diff_fst, twoClusterTrajectory_diff_snd]
    have hsum :
        (∑ j : Fin N, Real.sin (-(ω₁ * τ) + (χ j - χ i)) * Real.cos (-(ω₂ * τ) + (χ j - χ i))) =
          (N : ℝ) * (-Real.sin (ω₁ * τ) * Real.cos (ω₂ * τ)) := by
      simp only [sin_mul_cos_twoCluster_diff (ω₁ * τ) (ω₂ * τ) (χ _) (χ i) (hχ _) (hχ i),
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum, div_mul_eq_mul_div, mul_comm J, mul_assoc, mul_div_cancel_left₀ _ hN_ne]
    ring
  · simp only [symmDelayRHS_snd, twoClusterTrajectory_diff_fst, twoClusterTrajectory_diff_snd]
    have hsum :
        (∑ j : Fin N, Real.sin (-(ω₂ * τ) + (χ j - χ i)) * Real.cos (-(ω₁ * τ) + (χ j - χ i))) =
          (N : ℝ) * (-Real.sin (ω₂ * τ) * Real.cos (ω₁ * τ)) := by
      simp only [sin_mul_cos_twoCluster_diff (ω₂ * τ) (ω₁ * τ) (χ _) (χ i) (hχ _) (hχ i),
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum, div_mul_eq_mul_div, mul_comm K, mul_assoc, mul_div_cancel_left₀ _ hN_ne]
    ring

/-- For $N \ge 1$ and $\tau > 0$, `symmTwoClusterTrajectory` is a global classical solution of
`symmDelayRHS N J K` on $[-\tau, \infty)$ if and only if the symmetric-delay existence equations
$\omega_1 = -J \sin(\omega_1 \tau) \cos(\omega_2 \tau)$ and
$\omega_2 = -K \sin(\omega_2 \tau) \cos(\omega_1 \tau)$ hold. -/
theorem symmTwoClusterTrajectory_isGlobalSol_iff {N : ℕ} (hN : 1 ≤ N) {τ : ℝ} (_hτ : 0 < τ)
    (J K xs θs ω₁ ω₂ : ℝ) (χ : Fin N → ℝ) (hχ : ∀ i : Fin N, χ i = 0 ∨ χ i = Real.pi) :
    ODE.IsGlobalConstantDelaySol τ (fun _ cur del ↦ symmDelayRHS N J K cur del)
      (symmTwoClusterTrajectory N xs θs χ ω₁ ω₂)
      (symmTwoClusterTrajectory N xs θs χ ω₁ ω₂) ↔
      ω₁ = -J * Real.sin (ω₁ * τ) * Real.cos (ω₂ * τ) ∧
        ω₂ = -K * Real.sin (ω₂ * τ) * Real.cos (ω₁ * τ) := by
  let i₀ : Fin N := ⟨0, hN⟩
  constructor
  · intro hsol
    have hd1 := hsol.hasDerivAt (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num)
    have hd2 := hasDerivAt_symmTwoClusterTrajectory N xs θs χ ω₁ ω₂ 1
    have heq := hd2.unique hd1
    change (fun _ ↦ ω₁, fun _ ↦ ω₂) =
      symmDelayRHS N J K (symmTwoClusterTrajectory N xs θs χ ω₁ ω₂ 1)
        (symmTwoClusterTrajectory N xs θs χ ω₁ ω₂ (1 - τ)) at heq
    rw [symmDelayRHS_twoClusterTrajectory hN J K xs θs τ ω₁ ω₂ 1 χ hχ] at heq
    exact ⟨congrFun (congrArg Prod.fst heq) i₀, congrFun (congrArg Prod.snd heq) i₀⟩
  · rintro ⟨hω₁, hω₂⟩
    refine ⟨Set.eqOn_refl _ _, (continuous_symmTwoClusterTrajectory N xs θs χ ω₁ ω₂).continuousOn,
      fun t _ ↦ ?_⟩
    change HasDerivAt (symmTwoClusterTrajectory N xs θs χ ω₁ ω₂)
      (symmDelayRHS N J K (symmTwoClusterTrajectory N xs θs χ ω₁ ω₂ t)
        (symmTwoClusterTrajectory N xs θs χ ω₁ ω₂ (t - τ))) t
    rw [symmDelayRHS_twoClusterTrajectory hN J K xs θs τ ω₁ ω₂ t χ hχ, ← hω₁, ← hω₂]
    exact hasDerivAt_symmTwoClusterTrajectory N xs θs χ ω₁ ω₂ t

end TwoClusterExistence

/-! ### 2. Coupled Linearization Around the Two-Cluster Trajectory -/

section Linearization

/-- Cosine product coefficient $C = \cos(\omega_1 \tau) \cos(\omega_2 \tau)$. -/
@[expose]
noncomputable def symmPiCoeffC (ω₁ ω₂ τ : ℝ) : ℝ :=
  Real.cos (ω₁ * τ) * Real.cos (ω₂ * τ)

/-- Definitional unfolding of `symmPiCoeffC`. -/
theorem symmPiCoeffC_def (ω₁ ω₂ τ : ℝ) :
    symmPiCoeffC ω₁ ω₂ τ = Real.cos (ω₁ * τ) * Real.cos (ω₂ * τ) := rfl

/-- Sine product coefficient $S = \sin(\omega_1 \tau) \sin(\omega_2 \tau)$. -/
@[expose]
noncomputable def symmPiCoeffS (ω₁ ω₂ τ : ℝ) : ℝ :=
  Real.sin (ω₁ * τ) * Real.sin (ω₂ * τ)

/-- Definitional unfolding of `symmPiCoeffS`. -/
theorem symmPiCoeffS_def (ω₁ ω₂ τ : ℝ) :
    symmPiCoeffS ω₁ ω₂ τ = Real.sin (ω₁ * τ) * Real.sin (ω₂ * τ) := rfl

/-- Coupled linearized operator of `symmDelayRHS` around the two-cluster $\pi$-state trajectory. -/
@[expose]
noncomputable def symmPiStateLinOp (N : ℕ) (J K τ ω₁ ω₂ : ℝ)
    (dcur ddel : SwarmState N) : SwarmState N :=
  let C := symmPiCoeffC ω₁ ω₂ τ
  let S := symmPiCoeffS ω₁ ω₂ τ
  (fun i ↦ (J / (N : ℝ)) *
     ∑ j : Fin N, (C * (ddel.1 j - dcur.1 i) - S * (ddel.2 j - dcur.2 i)),
   fun i ↦ (K / (N : ℝ)) *
     ∑ j : Fin N, (C * (ddel.2 j - dcur.2 i) - S * (ddel.1 j - dcur.1 i)))

/-- Definitional unfolding of `symmPiStateLinOp`. -/
theorem symmPiStateLinOp_def (N : ℕ) (J K τ ω₁ ω₂ : ℝ) (dcur ddel : SwarmState N) :
    symmPiStateLinOp N J K τ ω₁ ω₂ dcur ddel =
      let C := symmPiCoeffC ω₁ ω₂ τ
      let S := symmPiCoeffS ω₁ ω₂ τ
      (fun i ↦ (J / (N : ℝ)) *
         ∑ j : Fin N, (C * (ddel.1 j - dcur.1 i) - S * (ddel.2 j - dcur.2 i)),
       fun i ↦ (K / (N : ℝ)) *
         ∑ j : Fin N, (C * (ddel.2 j - dcur.2 i) - S * (ddel.1 j - dcur.1 i))) := rfl

/-- Spatial component of `symmPiStateLinOp`. -/
@[simp] theorem symmPiStateLinOp_fst (N : ℕ) (J K τ ω₁ ω₂ : ℝ) (dcur ddel : SwarmState N)
    (i : Fin N) : (symmPiStateLinOp N J K τ ω₁ ω₂ dcur ddel).1 i =
      (J / (N : ℝ)) * ∑ j : Fin N,
        (symmPiCoeffC ω₁ ω₂ τ * (ddel.1 j - dcur.1 i) -
          symmPiCoeffS ω₁ ω₂ τ * (ddel.2 j - dcur.2 i)) := rfl

/-- Phase component of `symmPiStateLinOp`. -/
@[simp] theorem symmPiStateLinOp_snd (N : ℕ) (J K τ ω₁ ω₂ : ℝ) (dcur ddel : SwarmState N)
    (i : Fin N) : (symmPiStateLinOp N J K τ ω₁ ω₂ dcur ddel).2 i =
      (K / (N : ℝ)) * ∑ j : Fin N,
        (symmPiCoeffC ω₁ ω₂ τ * (ddel.2 j - dcur.2 i) -
          symmPiCoeffS ω₁ ω₂ τ * (ddel.1 j - dcur.1 i)) := rfl

/-- Coordinate projection `(dcur, ddel) ↦ dcur.1 i` as a continuous linear map. -/
@[expose]
noncomputable def symmCurFstProj (N : ℕ) (i : Fin N) :
    (SwarmState N × SwarmState N) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i).comp
    ((ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin N → ℝ)).comp
      (ContinuousLinearMap.fst ℝ (SwarmState N) (SwarmState N)))

/-- Definitional unfolding of `symmCurFstProj`. -/
theorem symmCurFstProj_def (N : ℕ) (i : Fin N) :
    symmCurFstProj N i =
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i).comp
        ((ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin N → ℝ)).comp
          (ContinuousLinearMap.fst ℝ (SwarmState N) (SwarmState N))) := rfl

/-- Coordinate projection `(dcur, ddel) ↦ dcur.2 i` as a continuous linear map. -/
@[expose]
noncomputable def symmCurSndProj (N : ℕ) (i : Fin N) :
    (SwarmState N × SwarmState N) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i).comp
    ((ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin N → ℝ)).comp
      (ContinuousLinearMap.fst ℝ (SwarmState N) (SwarmState N)))

/-- Definitional unfolding of `symmCurSndProj`. -/
theorem symmCurSndProj_def (N : ℕ) (i : Fin N) :
    symmCurSndProj N i =
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i).comp
        ((ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin N → ℝ)).comp
          (ContinuousLinearMap.fst ℝ (SwarmState N) (SwarmState N))) := rfl

/-- Coordinate projection `(dcur, ddel) ↦ ddel.1 j` as a continuous linear map. -/
@[expose]
noncomputable def symmDelFstProj (N : ℕ) (j : Fin N) :
    (SwarmState N × SwarmState N) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) j).comp
    ((ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin N → ℝ)).comp
      (ContinuousLinearMap.snd ℝ (SwarmState N) (SwarmState N)))

/-- Definitional unfolding of `symmDelFstProj`. -/
theorem symmDelFstProj_def (N : ℕ) (j : Fin N) :
    symmDelFstProj N j =
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) j).comp
        ((ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin N → ℝ)).comp
          (ContinuousLinearMap.snd ℝ (SwarmState N) (SwarmState N))) := rfl

/-- Coordinate projection `(dcur, ddel) ↦ ddel.2 j` as a continuous linear map. -/
@[expose]
noncomputable def symmDelSndProj (N : ℕ) (j : Fin N) :
    (SwarmState N × SwarmState N) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) j).comp
    ((ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin N → ℝ)).comp
      (ContinuousLinearMap.snd ℝ (SwarmState N) (SwarmState N)))

/-- Definitional unfolding of `symmDelSndProj`. -/
theorem symmDelSndProj_def (N : ℕ) (j : Fin N) :
    symmDelSndProj N j =
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) j).comp
        ((ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin N → ℝ)).comp
          (ContinuousLinearMap.snd ℝ (SwarmState N) (SwarmState N))) := rfl

/-- Continuous linear map realizing `symmPiStateLinOp` on `SwarmState N × SwarmState N`. -/
@[expose]
noncomputable def symmPiStateLinCLM (N : ℕ) (J K τ ω₁ ω₂ : ℝ) :
    (SwarmState N × SwarmState N) →L[ℝ] SwarmState N :=
  let C := symmPiCoeffC ω₁ ω₂ τ
  let S := symmPiCoeffS ω₁ ω₂ τ
  ContinuousLinearMap.prod
    (ContinuousLinearMap.pi fun i : Fin N ↦
      (J / (N : ℝ)) • ∑ j : Fin N,
        (C • (symmDelFstProj N j - symmCurFstProj N i) -
          S • (symmDelSndProj N j - symmCurSndProj N i)))
    (ContinuousLinearMap.pi fun i : Fin N ↦
      (K / (N : ℝ)) • ∑ j : Fin N,
        (C • (symmDelSndProj N j - symmCurSndProj N i) -
          S • (symmDelFstProj N j - symmCurFstProj N i)))

/-- Evaluation of `symmPiStateLinCLM` agrees with `symmPiStateLinOp`. -/
@[simp] theorem symmPiStateLinCLM_apply (N : ℕ) (J K τ ω₁ ω₂ : ℝ) (dcur ddel : SwarmState N) :
    symmPiStateLinCLM N J K τ ω₁ ω₂ (dcur, ddel) =
      symmPiStateLinOp N J K τ ω₁ ω₂ dcur ddel := by
  ext i <;>
    simp only [symmPiStateLinCLM, symmPiStateLinOp, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.pi_apply, FunLike.coe_smul, FunLike.coe_sum,
      FunLike.coe_sub, Pi.smul_apply, Finset.sum_apply, Pi.sub_apply, smul_eq_mul] <;>
    rfl

private lemma cos_mul_cos_twoCluster_diff (a b x y : ℝ) (hx : x = 0 ∨ x = Real.pi)
    (hy : y = 0 ∨ y = Real.pi) :
    Real.cos (-a + (x - y)) * Real.cos (-b + (x - y)) = Real.cos a * Real.cos b := by
  rw [cos_neg_add_cluster_diff a x y hx hy, cos_neg_add_cluster_diff b x y hx hy]
  split_ifs <;> ring

private lemma sin_mul_sin_twoCluster_diff (a b x y : ℝ) (hx : x = 0 ∨ x = Real.pi)
    (hy : y = 0 ∨ y = Real.pi) :
    Real.sin (-a + (x - y)) * Real.sin (-b + (x - y)) = Real.sin a * Real.sin b := by
  rw [sin_neg_add_cluster_diff a x y hx hy, sin_neg_add_cluster_diff b x y hx hy]
  split_ifs <;> ring

private lemma hasFDerivAt_sin_mul_cos_linear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L₁ L₂ : E →L[ℝ] ℝ) (p₀ : E) :
    HasFDerivAt (fun p ↦ Real.sin (L₁ p) * Real.cos (L₂ p))
      ((Real.cos (L₁ p₀) * Real.cos (L₂ p₀)) • L₁ -
        (Real.sin (L₁ p₀) * Real.sin (L₂ p₀)) • L₂) p₀ := by
  have hsin : HasFDerivAt (fun p ↦ Real.sin (L₁ p)) (Real.cos (L₁ p₀) • L₁) p₀ := by
    simpa only [Function.comp_def] using
      (Real.hasDerivAt_sin (L₁ p₀)).comp_hasFDerivAt p₀ L₁.hasFDerivAt
  have hcos : HasFDerivAt (fun p ↦ Real.cos (L₂ p)) ((-Real.sin (L₂ p₀)) • L₂) p₀ := by
    simpa only [Function.comp_def] using
      (Real.hasDerivAt_cos (L₂ p₀)).comp_hasFDerivAt p₀ L₂.hasFDerivAt
  refine (hsin.mul hcos).congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
  change Real.sin (L₁ p₀) * (-Real.sin (L₂ p₀) * L₂ p) +
    Real.cos (L₂ p₀) * (Real.cos (L₁ p₀) * L₁ p) =
    (Real.cos (L₁ p₀) * Real.cos (L₂ p₀)) * L₁ p -
      (Real.sin (L₁ p₀) * Real.sin (L₂ p₀)) * L₂ p
  ring

private lemma hasFDerivAt_sin_sub_mul_cos_sub (N : ℕ) (p₀ : SwarmState N × SwarmState N)
    (i j : Fin N) :
    HasFDerivAt
      (fun p : SwarmState N × SwarmState N ↦
        Real.sin (p.2.1 j - p.1.1 i) * Real.cos (p.2.2 j - p.1.2 i))
      ((Real.cos (p₀.2.1 j - p₀.1.1 i) * Real.cos (p₀.2.2 j - p₀.1.2 i)) •
          (symmDelFstProj N j - symmCurFstProj N i) -
        (Real.sin (p₀.2.1 j - p₀.1.1 i) * Real.sin (p₀.2.2 j - p₀.1.2 i)) •
          (symmDelSndProj N j - symmCurSndProj N i))
      p₀ :=
  hasFDerivAt_sin_mul_cos_linear
    (symmDelFstProj N j - symmCurFstProj N i) (symmDelSndProj N j - symmCurSndProj N i) p₀

private lemma hasFDerivAt_sin_sub_snd_mul_cos_sub_fst (N : ℕ) (p₀ : SwarmState N × SwarmState N)
    (i j : Fin N) :
    HasFDerivAt
      (fun p : SwarmState N × SwarmState N ↦
        Real.sin (p.2.2 j - p.1.2 i) * Real.cos (p.2.1 j - p.1.1 i))
      ((Real.cos (p₀.2.2 j - p₀.1.2 i) * Real.cos (p₀.2.1 j - p₀.1.1 i)) •
          (symmDelSndProj N j - symmCurSndProj N i) -
        (Real.sin (p₀.2.2 j - p₀.1.2 i) * Real.sin (p₀.2.1 j - p₀.1.1 i)) •
          (symmDelFstProj N j - symmCurFstProj N i))
      p₀ :=
  hasFDerivAt_sin_mul_cos_linear
    (symmDelSndProj N j - symmCurSndProj N i) (symmDelFstProj N j - symmCurFstProj N i) p₀

/-- The Fréchet derivative of `fun p ↦ symmDelayRHS N J K p.1 p.2` at
`(symmTwoClusterTrajectory ... t, symmTwoClusterTrajectory ... (t - τ))` is
`symmPiStateLinCLM N J K τ ω₁ ω₂`. -/
theorem hasFDerivAt_symmDelayRHS_twoCluster (N : ℕ) (J K xs θs τ ω₁ ω₂ t : ℝ)
    (χ : Fin N → ℝ) (hχ : ∀ i : Fin N, χ i = 0 ∨ χ i = Real.pi) :
    HasFDerivAt (fun p : SwarmState N × SwarmState N ↦ symmDelayRHS N J K p.1 p.2)
      (symmPiStateLinCLM N J K τ ω₁ ω₂)
      (symmTwoClusterTrajectory N xs θs χ ω₁ ω₂ t,
       symmTwoClusterTrajectory N xs θs χ ω₁ ω₂ (t - τ)) := by
  let p₀ := (symmTwoClusterTrajectory N xs θs χ ω₁ ω₂ t,
    symmTwoClusterTrajectory N xs θs χ ω₁ ω₂ (t - τ))
  have hC12 (i j : Fin N) :
      Real.cos (p₀.2.1 j - p₀.1.1 i) * Real.cos (p₀.2.2 j - p₀.1.2 i) =
        symmPiCoeffC ω₁ ω₂ τ := by
    dsimp only [p₀]
    rw [twoClusterTrajectory_diff_fst, twoClusterTrajectory_diff_snd,
      cos_mul_cos_twoCluster_diff (ω₁ * τ) (ω₂ * τ) (χ j) (χ i) (hχ j) (hχ i), symmPiCoeffC_def]
  have hS12 (i j : Fin N) :
      Real.sin (p₀.2.1 j - p₀.1.1 i) * Real.sin (p₀.2.2 j - p₀.1.2 i) =
        symmPiCoeffS ω₁ ω₂ τ := by
    dsimp only [p₀]
    rw [twoClusterTrajectory_diff_fst, twoClusterTrajectory_diff_snd,
      sin_mul_sin_twoCluster_diff (ω₁ * τ) (ω₂ * τ) (χ j) (χ i) (hχ j) (hχ i), symmPiCoeffS_def]
  have hC21 (i j : Fin N) :
      Real.cos (p₀.2.2 j - p₀.1.2 i) * Real.cos (p₀.2.1 j - p₀.1.1 i) =
        symmPiCoeffC ω₁ ω₂ τ := by
    rw [mul_comm, hC12 i j]
  have hS21 (i j : Fin N) :
      Real.sin (p₀.2.2 j - p₀.1.2 i) * Real.sin (p₀.2.1 j - p₀.1.1 i) =
        symmPiCoeffS ω₁ ω₂ τ := by
    rw [mul_comm, hS12 i j]
  refine HasFDerivAt.prodMk (hasFDerivAt_pi.mpr fun i ↦ ?_) (hasFDerivAt_pi.mpr fun i ↦ ?_)
  · have hsum := HasFDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦
      hasFDerivAt_sin_sub_mul_cos_sub N p₀ i j
    simpa only [symmDelayRHS_fst, Finset.sum_apply, hC12, hS12] using hsum.const_mul (J / (N : ℝ))
  · have hsum := HasFDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦
      hasFDerivAt_sin_sub_snd_mul_cos_sub_fst N p₀ i j
    simpa only [symmDelayRHS_snd, Finset.sum_apply, hC21, hS21] using hsum.const_mul (K / (N : ℝ))

end Linearization

/-! ### 3. Zero-Mode ($m = 0$) and Nonzero-Mode ($m \neq 0$) Stability -/

section ModalStability

private lemma exists_nonzero_twoByTwo_iff {F : Type*} [Field F] (a b c d : F) :
    (∃ x y : F, (x, y) ≠ (0, 0) ∧ a * x + b * y = 0 ∧ c * x + d * y = 0) ↔
      a * d - b * c = 0 := by
  constructor
  · rintro ⟨x, y, hxy, h1, h2⟩
    have hx : (a * d - b * c) * x = 0 := by
      calc (a * d - b * c) * x = d * (a * x + b * y) - b * (c * x + d * y) := by ring
        _ = 0 := by rw [h1, h2]; ring
    have hy : (a * d - b * c) * y = 0 := by
      calc (a * d - b * c) * y = a * (c * x + d * y) - c * (a * x + b * y) := by ring
        _ = 0 := by rw [h1, h2]; ring
    by_cases hx0 : x = 0
    · have hy0 : y ≠ 0 := fun hy0 ↦ hxy (Prod.ext hx0 hy0)
      exact (mul_eq_zero.mp hy).resolve_right hy0
    · exact (mul_eq_zero.mp hx).resolve_right hx0
  · intro hdet
    by_cases hab : a = 0 ∧ b = 0
    · rcases hab with ⟨rfl, rfl⟩
      by_cases hcd : c = 0 ∧ d = 0
      · rcases hcd with ⟨rfl, rfl⟩
        exact ⟨1, 0, by simp, by ring, by ring⟩
      · refine ⟨-d, c, fun h ↦ hcd ⟨by simpa using congrArg Prod.snd h, ?_⟩, by ring, by ring⟩
        have h1 := congrArg Prod.fst h
        simp only [neg_eq_zero] at h1
        exact h1
    · refine ⟨-b, a, fun h ↦ hab ⟨by simpa using congrArg Prod.snd h, ?_⟩, by ring, ?_⟩
      · have h1 := congrArg Prod.fst h
        simp only [neg_eq_zero] at h1
        exact h1
      · linear_combination hdet

/-- Characteristic quasipolynomial for the zero mode ($m = 0$) of the symmetric-delay
$\pi$-state linearization (Eq. (B3)). -/
@[expose]
noncomputable def symmPiZeroModeCharPoly (J K τ ω₁ ω₂ : ℝ) (z : ℂ) : ℂ :=
  let C := (symmPiCoeffC ω₁ ω₂ τ : ℂ)
  let S := (symmPiCoeffS ω₁ ω₂ τ : ℂ)
  let x := Complex.exp (-z * τ)
  (z - (J : ℂ) * C * (x - 1)) * (z - (K : ℂ) * C * (x - 1)) -
    ((J * K : ℝ) : ℂ) * S ^ 2 * (x - 1) ^ 2

/-- Definitional unfolding of `symmPiZeroModeCharPoly`. -/
theorem symmPiZeroModeCharPoly_def (J K τ ω₁ ω₂ : ℝ) (z : ℂ) :
    symmPiZeroModeCharPoly J K τ ω₁ ω₂ z =
      let C := (symmPiCoeffC ω₁ ω₂ τ : ℂ)
      let S := (symmPiCoeffS ω₁ ω₂ τ : ℂ)
      let x := Complex.exp (-z * τ)
      (z - (J : ℂ) * C * (x - 1)) * (z - (K : ℂ) * C * (x - 1)) -
        ((J * K : ℝ) : ℂ) * S ^ 2 * (x - 1) ^ 2 := rfl

/-- The uniform-perturbation ($m = 0$) $2 \times 2$ eigenvalue system admits a nontrivial
solution $(\bar{x}, \bar{\theta}) \neq (0, 0)$ if and only if
`symmPiZeroModeCharPoly J K τ ω₁ ω₂ z = 0`. -/
theorem exists_nonzero_symmPiZeroMode_iff (J K τ ω₁ ω₂ : ℝ) (z : ℂ) :
    (∃ xbar θbar : ℂ, (xbar, θbar) ≠ (0, 0) ∧
      z * xbar = (J : ℂ) * (symmPiCoeffC ω₁ ω₂ τ : ℂ) * (Complex.exp (-z * τ) - 1) * xbar -
        (J : ℂ) * (symmPiCoeffS ω₁ ω₂ τ : ℂ) * (Complex.exp (-z * τ) - 1) * θbar ∧
      z * θbar = (K : ℂ) * (symmPiCoeffC ω₁ ω₂ τ : ℂ) * (Complex.exp (-z * τ) - 1) * θbar -
        (K : ℂ) * (symmPiCoeffS ω₁ ω₂ τ : ℂ) * (Complex.exp (-z * τ) - 1) * xbar) ↔
      symmPiZeroModeCharPoly J K τ ω₁ ω₂ z = 0 := by
  let C := (symmPiCoeffC ω₁ ω₂ τ : ℂ)
  let S := (symmPiCoeffS ω₁ ω₂ τ : ℂ)
  let x := Complex.exp (-z * τ)
  have hrew :
      (∃ xbar θbar : ℂ, (xbar, θbar) ≠ (0, 0) ∧
        z * xbar = (J : ℂ) * C * (x - 1) * xbar - (J : ℂ) * S * (x - 1) * θbar ∧
        z * θbar = (K : ℂ) * C * (x - 1) * θbar - (K : ℂ) * S * (x - 1) * xbar) ↔
        (∃ xbar θbar : ℂ, (xbar, θbar) ≠ (0, 0) ∧
          (z - (J : ℂ) * C * (x - 1)) * xbar + ((J : ℂ) * S * (x - 1)) * θbar = 0 ∧
          ((K : ℂ) * S * (x - 1)) * xbar + (z - (K : ℂ) * C * (x - 1)) * θbar = 0) := by
    refine exists_congr fun xbar ↦ exists_congr fun θbar ↦ and_congr_right fun _ ↦
      and_congr ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
        ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
  rw [hrew, exists_nonzero_twoByTwo_iff, symmPiZeroModeCharPoly_def]
  dsimp only [C, S, x]
  push_cast
  ring_nf

/-- On zero-mean perturbations ($\sum_j \delta x_j = 0$, $\sum_j \delta\theta_j = 0$) with
$N \ge 1$, the delayed sums cancel and `symmPiStateLinOp` reduces to a local $2 \times 2$ coupling
matrix at each node $i$. -/
theorem symmPiStateLinOp_of_sum_eq_zero {N : ℕ} (hN : 1 ≤ N) (J K τ ω₁ ω₂ : ℝ)
    (dcur ddel : SwarmState N) (hcur1 : ∑ j : Fin N, dcur.1 j = 0)
    (hcur2 : ∑ j : Fin N, dcur.2 j = 0) (hdel1 : ∑ j : Fin N, ddel.1 j = 0)
    (hdel2 : ∑ j : Fin N, ddel.2 j = 0) :
    symmPiStateLinOp N J K τ ω₁ ω₂ dcur ddel =
      (fun i ↦ -J * symmPiCoeffC ω₁ ω₂ τ * dcur.1 i + J * symmPiCoeffS ω₁ ω₂ τ * dcur.2 i,
       fun i ↦ -K * symmPiCoeffC ω₁ ω₂ τ * dcur.2 i + K * symmPiCoeffS ω₁ ω₂ τ * dcur.1 i) := by
  have _ := hcur1
  have _ := hcur2
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let C := symmPiCoeffC ω₁ ω₂ τ
  let S := symmPiCoeffS ω₁ ω₂ τ
  ext i
  · simp only [symmPiStateLinOp_fst, Finset.sum_sub_distrib, ← Finset.mul_sum, hdel1, hdel2,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc (J / (N : ℝ)) *
          (symmPiCoeffC ω₁ ω₂ τ * (0 - (N : ℝ) * dcur.1 i) -
            symmPiCoeffS ω₁ ω₂ τ * (0 - (N : ℝ) * dcur.2 i))
        = ((N : ℝ) / (N : ℝ)) * (-J * C * dcur.1 i + J * S * dcur.2 i) := by dsimp [C, S]; ring
      _ = -J * C * dcur.1 i + J * S * dcur.2 i := by rw [div_self hN_ne, one_mul]
  · simp only [symmPiStateLinOp_snd, Finset.sum_sub_distrib, ← Finset.mul_sum, hdel1, hdel2,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc (K / (N : ℝ)) *
          (symmPiCoeffC ω₁ ω₂ τ * (0 - (N : ℝ) * dcur.2 i) -
            symmPiCoeffS ω₁ ω₂ τ * (0 - (N : ℝ) * dcur.1 i))
        = ((N : ℝ) / (N : ℝ)) * (-K * C * dcur.2 i + K * S * dcur.1 i) := by dsimp [C, S]; ring
      _ = -K * C * dcur.2 i + K * S * dcur.1 i := by rw [div_self hN_ne, one_mul]

/-- Characteristic polynomial for the nonzero modes ($m \neq 0$) of the symmetric-delay
$\pi$-state linearization (Eq. (B5)). -/
@[expose]
noncomputable def symmPiNonzeroModeCharPoly (J K τ ω₁ ω₂ : ℝ) (z : ℂ) : ℂ :=
  z ^ 2 + ((J + K) * symmPiCoeffC ω₁ ω₂ τ : ℂ) * z +
    (J * K * (symmPiCoeffC ω₁ ω₂ τ ^ 2 - symmPiCoeffS ω₁ ω₂ τ ^ 2) : ℂ)

/-- Definitional unfolding of `symmPiNonzeroModeCharPoly`. -/
theorem symmPiNonzeroModeCharPoly_def (J K τ ω₁ ω₂ : ℝ) (z : ℂ) :
    symmPiNonzeroModeCharPoly J K τ ω₁ ω₂ z =
      z ^ 2 + ((J + K) * symmPiCoeffC ω₁ ω₂ τ : ℂ) * z +
        (J * K * (symmPiCoeffC ω₁ ω₂ τ ^ 2 - symmPiCoeffS ω₁ ω₂ τ ^ 2) : ℂ) := rfl

/-- The nonzero-mode ($m \neq 0$) $2 \times 2$ eigenvalue system from the zero-mean reduction
(`symmPiStateLinOp_of_sum_eq_zero`) admits a nontrivial solution
$(\delta x, \delta\theta) \neq (0, 0)$ if and only if
`symmPiNonzeroModeCharPoly J K τ ω₁ ω₂ z = 0`. -/
theorem exists_nonzero_symmPiNonzeroMode_iff (J K τ ω₁ ω₂ : ℝ) (z : ℂ) :
    (∃ δx δθ : ℂ, (δx, δθ) ≠ (0, 0) ∧
      z * δx = -(J : ℂ) * (symmPiCoeffC ω₁ ω₂ τ : ℂ) * δx +
        (J : ℂ) * (symmPiCoeffS ω₁ ω₂ τ : ℂ) * δθ ∧
      z * δθ = -(K : ℂ) * (symmPiCoeffC ω₁ ω₂ τ : ℂ) * δθ +
        (K : ℂ) * (symmPiCoeffS ω₁ ω₂ τ : ℂ) * δx) ↔
      symmPiNonzeroModeCharPoly J K τ ω₁ ω₂ z = 0 := by
  let C := (symmPiCoeffC ω₁ ω₂ τ : ℂ)
  let S := (symmPiCoeffS ω₁ ω₂ τ : ℂ)
  have hrew :
      (∃ δx δθ : ℂ, (δx, δθ) ≠ (0, 0) ∧
        z * δx = -(J : ℂ) * C * δx + (J : ℂ) * S * δθ ∧
        z * δθ = -(K : ℂ) * C * δθ + (K : ℂ) * S * δx) ↔
        (∃ δx δθ : ℂ, (δx, δθ) ≠ (0, 0) ∧
          (z + (J : ℂ) * C) * δx + (-(J : ℂ) * S) * δθ = 0 ∧
          (-(K : ℂ) * S) * δx + (z + (K : ℂ) * C) * δθ = 0) := by
    refine exists_congr fun δx ↦ exists_congr fun δθ ↦ and_congr_right fun _ ↦
      and_congr ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
        ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
  rw [hrew, exists_nonzero_twoByTwo_iff, symmPiNonzeroModeCharPoly_def]
  dsimp only [C, S]
  ring_nf

private lemma quad_root_iff_re_im (p q : ℝ) (z : ℂ) :
    z ^ 2 + (p : ℂ) * z + (q : ℂ) = 0 ↔
      z.re ^ 2 - z.im ^ 2 + p * z.re + q = 0 ∧ (2 * z.re + p) * z.im = 0 := by
  rw [Complex.ext_iff]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.zero_re, Complex.zero_im, sq]
  constructor
  · rintro ⟨hre, him⟩
    exact ⟨by linear_combination hre, by linear_combination him⟩
  · rintro ⟨hre, him⟩
    exact ⟨by linear_combination hre, by linear_combination him⟩

private lemma forall_quad_root_re_neg_iff (p q : ℝ) :
    (∀ z : ℂ, z ^ 2 + (p : ℂ) * z + (q : ℂ) = 0 → z.re < 0) ↔ 0 < p ∧ 0 < q := by
  constructor
  · intro hroots
    by_cases hdisc : 0 ≤ p ^ 2 - 4 * q
    · set d := Real.sqrt (p ^ 2 - 4 * q)
      have hd_sq : d ^ 2 = p ^ 2 - 4 * q := Real.sq_sqrt hdisc
      let r₁ : ℝ := (-p + d) / 2
      let r₂ : ℝ := (-p - d) / 2
      have hr₁_root : (r₁ : ℂ) ^ 2 + (p : ℂ) * (r₁ : ℂ) + (q : ℂ) = 0 := by
        rw [quad_root_iff_re_im]
        simp only [Complex.ofReal_re, Complex.ofReal_im, r₁]
        exact ⟨by linear_combination (1 / 4 : ℝ) * hd_sq, by ring⟩
      have hr₂_root : (r₂ : ℂ) ^ 2 + (p : ℂ) * (r₂ : ℂ) + (q : ℂ) = 0 := by
        rw [quad_root_iff_re_im]
        simp only [Complex.ofReal_re, Complex.ofReal_im, r₂]
        exact ⟨by linear_combination (1 / 4 : ℝ) * hd_sq, by ring⟩
      have hr₁ : r₁ < 0 := by simpa using hroots (r₁ : ℂ) hr₁_root
      have hr₂ : r₂ < 0 := by simpa using hroots (r₂ : ℂ) hr₂_root
      refine ⟨by linarith [show r₁ + r₂ = -p by dsimp [r₁, r₂]; ring], ?_⟩
      have hprod : r₁ * r₂ = q := by
        dsimp [r₁, r₂]
        linear_combination -(1 / 4 : ℝ) * hd_sq
      nlinarith
    · push Not at hdisc
      set d := Real.sqrt (4 * q - p ^ 2)
      have hd_sq : d ^ 2 = 4 * q - p ^ 2 := Real.sq_sqrt (by linarith)
      let z₀ : ℂ := ⟨-p / 2, d / 2⟩
      have hz₀_root : z₀ ^ 2 + (p : ℂ) * z₀ + (q : ℂ) = 0 := by
        rw [quad_root_iff_re_im]
        dsimp only [z₀]
        exact ⟨by linear_combination -(1 / 4 : ℝ) * hd_sq, by ring⟩
      have hz₀ : -p / 2 < 0 := hroots z₀ hz₀_root
      exact ⟨by linarith, by nlinarith⟩
  · rintro ⟨hp, hq⟩ z hz
    rw [quad_root_iff_re_im] at hz
    rcases mul_eq_zero.mp hz.2 with hlin | him
    · linarith
    · rw [him] at hz
      by_contra hge
      push Not at hge
      nlinarith

/-- Routh–Hurwitz stability criterion (Eq. (B6)): every root $z \in \mathbb{C}$ of
`symmPiNonzeroModeCharPoly J K τ ω₁ ω₂ z = 0` satisfies $\mathrm{Re}(z) < 0$ if and only if
$(J + K) C > 0$ and $J K (C^2 - S^2) > 0$. -/
theorem symmPiNonzeroMode_stable_iff (J K τ ω₁ ω₂ : ℝ) :
    (∀ z : ℂ, symmPiNonzeroModeCharPoly J K τ ω₁ ω₂ z = 0 → z.re < 0) ↔
      0 < (J + K) * symmPiCoeffC ω₁ ω₂ τ ∧
        0 < J * K * (symmPiCoeffC ω₁ ω₂ τ ^ 2 - symmPiCoeffS ω₁ ω₂ τ ^ 2) := by
  simp only [symmPiNonzeroModeCharPoly_def, ← Complex.ofReal_add, ← Complex.ofReal_mul,
    ← Complex.ofReal_pow, ← Complex.ofReal_sub]
  exact forall_quad_root_re_neg_iff ((J + K) * symmPiCoeffC ω₁ ω₂ τ)
    (J * K * (symmPiCoeffC ω₁ ω₂ τ ^ 2 - symmPiCoeffS ω₁ ω₂ τ ^ 2))

end ModalStability

/-! ### 4. Static and Active Two-Cluster $\pi$-State Witnesses -/

section Witnesses

/-- Every static two-cluster $\pi$-state ($\omega_1 = \omega_2 = 0$) is a global classical
solution of `symmDelayRHS N J K` for all $N \ge 1$ and $\tau > 0$. -/
theorem symmTwoClusterTrajectory_zero_freq_isGlobalSol {N : ℕ} (hN : 1 ≤ N) {τ : ℝ} (hτ : 0 < τ)
    (J K xs θs : ℝ) (χ : Fin N → ℝ) (hχ : ∀ i : Fin N, χ i = 0 ∨ χ i = Real.pi) :
    ODE.IsGlobalConstantDelaySol τ (fun _ cur del ↦ symmDelayRHS N J K cur del)
      (symmTwoClusterTrajectory N xs θs χ 0 0)
      (symmTwoClusterTrajectory N xs θs χ 0 0) :=
  (symmTwoClusterTrajectory_isGlobalSol_iff hN hτ J K xs θs 0 0 χ hχ).mpr ⟨by simp, by simp⟩

/-- For the static $\pi$-state ($\omega_1 = \omega_2 = 0$), the nonzero-mode stability
conditions reduce to $J + K > 0$ and $JK > 0$, i.e., $J > 0$ and $K > 0$. -/
theorem symmPiNonzeroMode_static_stable_iff (J K τ : ℝ) :
    (∀ z : ℂ, symmPiNonzeroModeCharPoly J K τ 0 0 z = 0 → z.re < 0) ↔ 0 < J ∧ 0 < K := by
  rw [symmPiNonzeroMode_stable_iff]
  simp only [symmPiCoeffC_def, symmPiCoeffS_def, zero_mul, Real.cos_zero, Real.sin_zero, mul_one,
    mul_zero, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
  constructor
  · rintro ⟨hadd, hmul⟩
    by_cases hJ : 0 < J
    · exact ⟨hJ, pos_of_mul_pos_right hmul hJ.le⟩
    · push Not at hJ
      have hK : K ≤ 0 := by nlinarith
      nlinarith
  · rintro ⟨hJ, hK⟩
    exact ⟨by linarith, by positivity⟩

/-- Explicit active two-cluster $\pi$-state solution with $\omega_1 = \pi / (2\tau) \neq 0$,
$\omega_2 = 0$, and $J = -\pi / (2\tau)$. -/
theorem symmTwoClusterTrajectory_half_pi_isGlobalSol {N : ℕ} (hN : 1 ≤ N) {τ : ℝ} (hτ : 0 < τ)
    (K xs θs : ℝ) (χ : Fin N → ℝ) (hχ : ∀ i : Fin N, χ i = 0 ∨ χ i = Real.pi) :
    ODE.IsGlobalConstantDelaySol τ
      (fun _ cur del ↦ symmDelayRHS N (-Real.pi / (2 * τ)) K cur del)
      (symmTwoClusterTrajectory N xs θs χ (Real.pi / (2 * τ)) 0)
      (symmTwoClusterTrajectory N xs θs χ (Real.pi / (2 * τ)) 0) := by
  rw [symmTwoClusterTrajectory_isGlobalSol_iff hN hτ (-Real.pi / (2 * τ)) K xs θs
    (Real.pi / (2 * τ)) 0 χ hχ]
  have harg : Real.pi / (2 * τ) * τ = Real.pi / 2 := by
    have hτ_ne : τ ≠ 0 := hτ.ne'
    field_simp [hτ_ne]
  constructor
  · rw [harg, zero_mul, Real.sin_pi_div_two, Real.cos_zero]
    ring
  · rw [harg, zero_mul, Real.sin_zero, Real.cos_pi_div_two]
    ring

end Witnesses

end Papers.arxiv_2605_11713
