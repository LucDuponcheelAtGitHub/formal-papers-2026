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

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Existence and Linear Stability of the Active $\pi$ State in 1D Swarmalators

This module formalizes Section III.B.3 ("Stability of the active $\pi$ state", Eqs. (56)–(74)) of
Tchinda Djeudjo, Sar, and Carletti (2026), *"The role of asymmetric time delay and its structure
in 1D swarmalators"* (`arXiv:2605.11713v1`), proved under standard Lean axioms:

1. **Two-cluster ansatz and nonlinear DDE existence (Eqs. (79)–(80))**: rotating two-cluster
   trajectories `twoClusterTrajectory`
   with $\chi_i \in \{0, \pi\}$, exact evaluation `sineDelayZeroFreqRHS_twoClusterTrajectory`, and
   the global classical DDE solution criterion `twoClusterTrajectory_isGlobalSol_iff`
   ($\omega_1 = -J \sin(\omega_1 \tau)$, $\omega_2 = -K \sin(\omega_2 \tau)$).
2. **Linearization around the active $\pi$ state**: decoupled linear variational operator
   `piStateLinOp` (and continuous linear map `piStateLinCLM`) and the Fréchet derivative theorem
   `hasFDerivAt_sineDelayZeroFreqRHS_twoCluster`.
3. **Nonuniform and uniform modal decomposition (Eqs. (85)–(89))**:
   eigenvalue reduction `piStateLinOp_nonuniform` ($\mu_m = -J \cos(\omega_1 \tau)$,
   $\lambda_m = -K \cos(\omega_2 \tau)$) and `nonuniform_modes_stable_iff` on zero-mean
   perturbations, uniform scalar delay reduction `piStateLinOp_uniform`, characteristic
   quasipolynomial `piStateUniformCharPoly` ($(\lambda + a)e^{\lambda\tau} = a$), and the Lambert
   $W$ branch characterization `piStateUniformMode_charEq_iff_lambertW`.
4. **Dimensionless branch existence and $(J, K)$ stability regions (Eqs. (90)–(95))**:
   dimensionless predicate `IsStablePiBranch1D`, complete
   existence characterization `exists_isStablePiBranch1D_iff`, higher-order coexisting branches
   `exists_coexisting_isStablePiBranch1D` for $\alpha < -(4n + 1)\pi/2$, dimensional stability
   regions `exists_stable_pi_freqX_iff`, `exists_stable_pi_freqTheta_iff`,
   `exists_stable_pi_state_iff`, and static $\pi$-state stability in the first quadrant
   `static_pi_state_stable_of_pos_couplings`.

## Main declarations

- Two-cluster trajectory & existence: `twoClusterTrajectory`, `twoClusterTrajectory_def`,
  `twoClusterTrajectory_fst`, `twoClusterTrajectory_snd`, `twoClusterTrajectory_zero`,
  `sineDelayZeroFreqRHS_twoClusterTrajectory`, `twoClusterTrajectory_isGlobalSol_iff`.
- Linearization: `piStateLinOp`, `piStateLinOp_def`, `piStateLinOp_fst`, `piStateLinOp_snd`,
  `piStateLinOp_zero`, `piStateLinCLM`, `piStateLinCLM_apply`,
  `hasFDerivAt_sineDelayZeroFreqRHS_twoCluster`.
- Modal analysis: `nonuniformEigX`, `nonuniformEigTheta`, `piStateLinOp_nonuniform`,
  `nonuniform_modes_stable_iff`, `piStateLinOp_uniform`, `piStateUniformCharPoly`,
  `scalarUniformDelay_exp_ansatz_iff`, `IsLambertWValue`,
  `piStateUniformMode_charEq_iff_lambertW`, `existsUnique_lambertW_branch_index`.
- Stability regions: `IsStablePiBranch1D`, `isStablePiBranch1D_zero_of_pos`,
  `exists_isStablePiBranch1D_in_interval`, `exists_coexisting_isStablePiBranch1D`,
  `exists_isStablePiBranch1D_iff`, `exists_stable_pi_freqX_iff`,
  `exists_stable_pi_freqTheta_iff`, `exists_stable_pi_state_iff`,
  `static_pi_state_stable_of_pos_couplings`.

## Source correspondence

- `TCarlettiEtAl.tex` (`arXiv:2605.11713v1`), Section III.B.3
  ("Stability of the active $\pi$ state", Eqs. (79)–(95), Remark 2).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_11713

/-! ### 1. Two-Cluster Ansatz and Nonlinear DDE Existence -/

section TwoClusterExistence

/-- Rotating two-cluster $\pi$-state trajectory
$(x_i(t), \theta_i(t)) = (x_s + \chi_i + \omega_1 t, \theta_s + \chi_i + \omega_2 t)$. -/
@[expose]
def twoClusterTrajectory (N : ℕ) (xs θs : ℝ) (χ : Fin N → ℝ)
    (ω₁ ω₂ t : ℝ) : SwarmState N :=
  twoClusterState N (xs + ω₁ * t) (θs + ω₂ * t) χ

/-- Definitional unfolding of `twoClusterTrajectory`. -/
theorem twoClusterTrajectory_def (N : ℕ) (xs θs : ℝ) (χ : Fin N → ℝ) (ω₁ ω₂ t : ℝ) :
    twoClusterTrajectory N xs θs χ ω₁ ω₂ t =
      twoClusterState N (xs + ω₁ * t) (θs + ω₂ * t) χ := rfl

/-- Spatial coordinate of `twoClusterTrajectory`. -/
@[simp] theorem twoClusterTrajectory_fst (N : ℕ) (xs θs : ℝ) (χ : Fin N → ℝ)
    (ω₁ ω₂ t : ℝ) (i : Fin N) :
    (twoClusterTrajectory N xs θs χ ω₁ ω₂ t).1 i = xs + ω₁ * t + χ i := rfl

/-- Phase coordinate of `twoClusterTrajectory`. -/
@[simp] theorem twoClusterTrajectory_snd (N : ℕ) (xs θs : ℝ) (χ : Fin N → ℝ)
    (ω₁ ω₂ t : ℝ) (i : Fin N) :
    (twoClusterTrajectory N xs θs χ ω₁ ω₂ t).2 i = θs + ω₂ * t + χ i := rfl

/-- At $t = 0$, `twoClusterTrajectory` reduces to `twoClusterState`. -/
@[simp] theorem twoClusterTrajectory_zero (N : ℕ) (xs θs : ℝ) (χ : Fin N → ℝ) (ω₁ ω₂ : ℝ) :
    twoClusterTrajectory N xs θs χ ω₁ ω₂ 0 = twoClusterState N xs θs χ := by
  ext i <;> simp

private lemma sin_neg_add_sub_mul_cos_sub {u a b : ℝ}
    (ha : a = 0 ∨ a = Real.pi) (hb : b = 0 ∨ b = Real.pi) :
    Real.sin (-u + (b - a)) * Real.cos (b - a) = -Real.sin u := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · simp [Real.sin_neg]
  · simp [Real.sin_add_pi, Real.sin_neg]
  · have hsin : Real.sin (-u + (0 - Real.pi)) = Real.sin u := by
      rw [show -u + (0 - Real.pi) = -u - Real.pi by ring, Real.sin_sub_pi, Real.sin_neg, neg_neg]
    have hcos : Real.cos (0 - Real.pi) = -1 := by simp
    rw [hsin, hcos]; ring
  · simp [Real.sin_neg]

/-- Evaluation of `sineDelayZeroFreqRHS` along a two-cluster $\pi$-state trajectory with
$\chi_i \in \{0, \pi\}$ and $N \ge 1$. -/
theorem sineDelayZeroFreqRHS_twoClusterTrajectory {N : ℕ} (hN : 1 ≤ N)
    (J K xs θs : ℝ) (χ : Fin N → ℝ) (hχ : ∀ i : Fin N, χ i = 0 ∨ χ i = Real.pi)
    (ω₁ ω₂ t τ : ℝ) :
    sineDelayZeroFreqRHS N J K
      (twoClusterTrajectory N xs θs χ ω₁ ω₂ t)
      (twoClusterTrajectory N xs θs χ ω₁ ω₂ (t - τ)) =
      (fun _ ↦ -J * Real.sin (ω₁ * τ), fun _ ↦ -K * Real.sin (ω₂ * τ)) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext i
  · simp only [sineDelayZeroFreqRHS_fst]
    have hterm : ∀ j : Fin N,
        Real.sin ((twoClusterTrajectory N xs θs χ ω₁ ω₂ (t - τ)).1 j -
          (twoClusterTrajectory N xs θs χ ω₁ ω₂ t).1 i) *
        Real.cos ((twoClusterTrajectory N xs θs χ ω₁ ω₂ t).2 j -
          (twoClusterTrajectory N xs θs χ ω₁ ω₂ t).2 i) = -Real.sin (ω₁ * τ) := by
      intro j
      have h1 : (twoClusterTrajectory N xs θs χ ω₁ ω₂ (t - τ)).1 j -
          (twoClusterTrajectory N xs θs χ ω₁ ω₂ t).1 i = -(ω₁ * τ) + (χ j - χ i) := by
        simp only [twoClusterTrajectory_fst]; ring
      have h2 : (twoClusterTrajectory N xs θs χ ω₁ ω₂ t).2 j -
          (twoClusterTrajectory N xs θs χ ω₁ ω₂ t).2 i = χ j - χ i := by
        simp only [twoClusterTrajectory_snd]; ring
      rw [h1, h2]; exact sin_neg_add_sub_mul_cos_sub (hχ i) (hχ j)
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, div_mul_eq_mul_div, mul_comm J (N : ℝ),
      mul_div_cancel_left₀ _ hN_ne]; ring
  · simp only [sineDelayZeroFreqRHS_snd]
    have hterm : ∀ j : Fin N,
        Real.sin ((twoClusterTrajectory N xs θs χ ω₁ ω₂ (t - τ)).2 j -
          (twoClusterTrajectory N xs θs χ ω₁ ω₂ t).2 i) *
        Real.cos ((twoClusterTrajectory N xs θs χ ω₁ ω₂ t).1 j -
          (twoClusterTrajectory N xs θs χ ω₁ ω₂ t).1 i) = -Real.sin (ω₂ * τ) := by
      intro j
      have h1 : (twoClusterTrajectory N xs θs χ ω₁ ω₂ (t - τ)).2 j -
          (twoClusterTrajectory N xs θs χ ω₁ ω₂ t).2 i = -(ω₂ * τ) + (χ j - χ i) := by
        simp only [twoClusterTrajectory_snd]; ring
      have h2 : (twoClusterTrajectory N xs θs χ ω₁ ω₂ t).1 j -
          (twoClusterTrajectory N xs θs χ ω₁ ω₂ t).1 i = χ j - χ i := by
        simp only [twoClusterTrajectory_fst]; ring
      rw [h1, h2]; exact sin_neg_add_sub_mul_cos_sub (hχ i) (hχ j)
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, div_mul_eq_mul_div, mul_comm K (N : ℝ),
      mul_div_cancel_left₀ _ hN_ne]; ring

private lemma hasDerivAt_twoClusterTrajectory (N : ℕ) (xs θs : ℝ) (χ : Fin N → ℝ)
    (ω₁ ω₂ t : ℝ) :
    HasDerivAt (twoClusterTrajectory N xs θs χ ω₁ ω₂) (fun _ ↦ ω₁, fun _ ↦ ω₂) t := by
  have h1 : HasFDerivAt (fun s ↦ (twoClusterTrajectory N xs θs χ ω₁ ω₂ s).1)
      (ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.toSpanSingleton ℝ ω₁) t :=
    hasFDerivAt_pi.2 fun i ↦ by
      have hd : HasDerivAt (fun s ↦ xs + ω₁ * s + χ i) ω₁ t := by
        simpa using (((hasDerivAt_id t).const_mul ω₁).const_add xs).add_const (χ i)
      exact hd.hasFDerivAt
  have h2 : HasFDerivAt (fun s ↦ (twoClusterTrajectory N xs θs χ ω₁ ω₂ s).2)
      (ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.toSpanSingleton ℝ ω₂) t :=
    hasFDerivAt_pi.2 fun i ↦ by
      have hd : HasDerivAt (fun s ↦ θs + ω₂ * s + χ i) ω₂ t := by
        simpa using (((hasDerivAt_id t).const_mul ω₂).const_add θs).add_const (χ i)
      exact hd.hasFDerivAt
  exact (h1.prodMk h2).hasDerivAt.congr_deriv (by ext <;> simp)

/-- **Nonlinear DDE existence condition (Eq. (80))**: for $N \ge 1$,
$\tau > 0$, and $\chi_i \in \{0, \pi\}$, `twoClusterTrajectory` is a global classical solution of
`sineDelayZeroFreqRHS N J K` on $[-\tau, \infty)$ if and only if
$\omega_1 = -J \sin(\omega_1 \tau)$ and $\omega_2 = -K \sin(\omega_2 \tau)$. -/
theorem twoClusterTrajectory_isGlobalSol_iff {N : ℕ} (hN : 1 ≤ N)
    {τ : ℝ} (_hτ : 0 < τ) (J K xs θs : ℝ)
    (χ : Fin N → ℝ) (hχ : ∀ i : Fin N, χ i = 0 ∨ χ i = Real.pi) (ω₁ ω₂ : ℝ) :
    ODE.IsGlobalConstantDelaySol τ
      (fun _ cur del ↦ sineDelayZeroFreqRHS N J K cur del)
      (twoClusterTrajectory N xs θs χ ω₁ ω₂)
      (twoClusterTrajectory N xs θs χ ω₁ ω₂) ↔
      ω₁ = -J * Real.sin (ω₁ * τ) ∧ ω₂ = -K * Real.sin (ω₂ * τ) := by
  let i₀ : Fin N := ⟨0, by omega⟩
  constructor
  · intro hsol
    have hd1 := hsol.hasDerivAt (t := 1) (by norm_num)
    have hd2 := hasDerivAt_twoClusterTrajectory N xs θs χ ω₁ ω₂ 1
    have heq := hd2.unique hd1
    rw [sineDelayZeroFreqRHS_twoClusterTrajectory hN J K xs θs χ hχ ω₁ ω₂ 1 τ] at heq
    exact ⟨congrFun (congrArg Prod.fst heq) i₀, congrFun (congrArg Prod.snd heq) i₀⟩
  · rintro ⟨hω₁, hω₂⟩
    refine ⟨Set.eqOn_refl _ _, ?_, fun t _ ↦ ?_⟩
    · have hcont : Continuous (twoClusterTrajectory N xs θs χ ω₁ ω₂) := by
        rw [show twoClusterTrajectory N xs θs χ ω₁ ω₂ =
            fun t ↦ (fun i ↦ xs + ω₁ * t + χ i, fun i ↦ θs + ω₂ * t + χ i) from rfl]
        exact (continuous_pi fun i ↦ by fun_prop).prodMk (continuous_pi fun i ↦ by fun_prop)
      exact hcont.continuousOn
    · dsimp only
      rw [sineDelayZeroFreqRHS_twoClusterTrajectory hN J K xs θs χ hχ ω₁ ω₂ t τ,
        ← hω₁, ← hω₂]
      exact hasDerivAt_twoClusterTrajectory N xs θs χ ω₁ ω₂ t

end TwoClusterExistence

/-! ### 2. Linearization Around the Active $\pi$ State -/

section Linearization

/-- Decoupled linear variational operator around the active $\pi$ state
(Eq. (85) precursor):
$\dot{\delta x}_i = \frac{J}{N}\cos(\omega_1\tau)\sum_j(\delta x_j(t-\tau) - \delta x_i(t))$ and
$\dot{\delta\theta}_i = \frac{K}{N}\cos(\omega_2\tau)
\sum_j(\delta\theta_j(t-\tau) - \delta\theta_i(t))$. -/
@[expose]
noncomputable def piStateLinOp (N : ℕ) (J K τ ω₁ ω₂ : ℝ)
    (dcur ddel : SwarmState N) : SwarmState N :=
  (fun i ↦ (J / (N : ℝ)) * Real.cos (ω₁ * τ) * ∑ j : Fin N, (ddel.1 j - dcur.1 i),
   fun i ↦ (K / (N : ℝ)) * Real.cos (ω₂ * τ) * ∑ j : Fin N, (ddel.2 j - dcur.2 i))

/-- Definitional unfolding of `piStateLinOp`. -/
theorem piStateLinOp_def (N : ℕ) (J K τ ω₁ ω₂ : ℝ) (dcur ddel : SwarmState N) :
    piStateLinOp N J K τ ω₁ ω₂ dcur ddel =
      (fun i ↦ (J / (N : ℝ)) * Real.cos (ω₁ * τ) * ∑ j : Fin N, (ddel.1 j - dcur.1 i),
       fun i ↦ (K / (N : ℝ)) * Real.cos (ω₂ * τ) * ∑ j : Fin N, (ddel.2 j - dcur.2 i)) := rfl

/-- Spatial component of `piStateLinOp`. -/
@[simp] theorem piStateLinOp_fst (N : ℕ) (J K τ ω₁ ω₂ : ℝ)
    (dcur ddel : SwarmState N) (i : Fin N) :
    (piStateLinOp N J K τ ω₁ ω₂ dcur ddel).1 i =
      (J / (N : ℝ)) * Real.cos (ω₁ * τ) * ∑ j : Fin N, (ddel.1 j - dcur.1 i) := rfl

/-- Phase component of `piStateLinOp`. -/
@[simp] theorem piStateLinOp_snd (N : ℕ) (J K τ ω₁ ω₂ : ℝ)
    (dcur ddel : SwarmState N) (i : Fin N) :
    (piStateLinOp N J K τ ω₁ ω₂ dcur ddel).2 i =
      (K / (N : ℝ)) * Real.cos (ω₂ * τ) * ∑ j : Fin N, (ddel.2 j - dcur.2 i) := rfl

/-- `piStateLinOp` vanishes at zero perturbations. -/
@[simp] theorem piStateLinOp_zero (N : ℕ) (J K τ ω₁ ω₂ : ℝ) :
    piStateLinOp N J K τ ω₁ ω₂ 0 0 = 0 := by
  ext i <;> simp

/-- Continuous linear map packaging `piStateLinOp` on `SwarmState N × SwarmState N`. -/
@[expose]
noncomputable def piStateLinCLM (N : ℕ) (J K τ ω₁ ω₂ : ℝ) :
    SwarmState N × SwarmState N →L[ℝ] SwarmState N where
  toFun p := piStateLinOp N J K τ ω₁ ω₂ p.1 p.2
  map_add' p q := by
    ext i
    · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, piStateLinOp_fst]
      rw [← mul_add, ← Finset.sum_add_distrib]; congr 1
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, piStateLinOp_snd]
      rw [← mul_add, ← Finset.sum_add_distrib]; congr 1
      refine Finset.sum_congr rfl fun j _ ↦ by ring
  map_smul' c p := by
    ext i
    · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
        RingHom.id_apply, piStateLinOp_fst]
      have hsum : (∑ j : Fin N, (c * p.2.1 j - c * p.1.1 i)) =
          c * ∑ j : Fin N, (p.2.1 j - p.1.1 i) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsum]; ring
    · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
        RingHom.id_apply, piStateLinOp_snd]
      have hsum : (∑ j : Fin N, (c * p.2.2 j - c * p.1.2 i)) =
          c * ∑ j : Fin N, (p.2.2 j - p.1.2 i) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsum]; ring
  cont := by
    refine Continuous.prodMk (continuous_pi fun i ↦ ?_) (continuous_pi fun i ↦ ?_) <;> fun_prop

/-- Evaluation of `piStateLinCLM` equals `piStateLinOp`. -/
@[simp] theorem piStateLinCLM_apply (N : ℕ) (J K τ ω₁ ω₂ : ℝ)
    (p : SwarmState N × SwarmState N) :
    piStateLinCLM N J K τ ω₁ ω₂ p = piStateLinOp N J K τ ω₁ ω₂ p.1 p.2 := rfl

private lemma cos_neg_add_sub_mul_cos_sub {u a b : ℝ}
    (ha : a = 0 ∨ a = Real.pi) (hb : b = 0 ∨ b = Real.pi) :
    Real.cos (-u + (b - a)) * Real.cos (b - a) = Real.cos u := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · simp
  · simp [Real.cos_add_pi]
  · have hcos1 : Real.cos (-u + (0 - Real.pi)) = -Real.cos u := by
      rw [show -u + (0 - Real.pi) = -u - Real.pi by ring, Real.cos_sub_pi, Real.cos_neg]
    have hcos2 : Real.cos (0 - Real.pi) = -1 := by simp
    rw [hcos1, hcos2]; ring
  · simp

private lemma sin_sub_eq_zero_of_zero_or_pi {a b : ℝ}
    (ha : a = 0 ∨ a = Real.pi) (hb : b = 0 ∨ b = Real.pi) :
    Real.sin (b - a) = 0 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp

/-- **Fréchet linearization of `sineDelayZeroFreqRHS` along the two-cluster trajectory**:
the derivative of `(cur, del) ↦ sineDelayZeroFreqRHS N J K cur del` at
`(twoClusterTrajectory ... t, twoClusterTrajectory ... (t - τ))` equals `piStateLinOp`. -/
theorem hasFDerivAt_sineDelayZeroFreqRHS_twoCluster (N : ℕ) (J K xs θs : ℝ)
    (χ : Fin N → ℝ) (hχ : ∀ i : Fin N, χ i = 0 ∨ χ i = Real.pi) (ω₁ ω₂ t τ : ℝ) :
    HasFDerivAt
      (fun p : SwarmState N × SwarmState N ↦ sineDelayZeroFreqRHS N J K p.1 p.2)
      (piStateLinCLM N J K τ ω₁ ω₂)
      (twoClusterTrajectory N xs θs χ ω₁ ω₂ t,
       twoClusterTrajectory N xs θs χ ω₁ ω₂ (t - τ)) := by
  let p₀ : SwarmState N × SwarmState N :=
    (twoClusterTrajectory N xs θs χ ω₁ ω₂ t, twoClusterTrajectory N xs θs χ ω₁ ω₂ (t - τ))
  let Lcur1 : Fin N → (SwarmState N × SwarmState N →L[ℝ] ℝ) := fun i ↦
    (ContinuousLinearMap.proj i).comp
      ((ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin N → ℝ)).comp
        (ContinuousLinearMap.fst ℝ (SwarmState N) (SwarmState N)))
  let Lcur2 : Fin N → (SwarmState N × SwarmState N →L[ℝ] ℝ) := fun i ↦
    (ContinuousLinearMap.proj i).comp
      ((ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin N → ℝ)).comp
        (ContinuousLinearMap.fst ℝ (SwarmState N) (SwarmState N)))
  let Ldel1 : Fin N → (SwarmState N × SwarmState N →L[ℝ] ℝ) := fun i ↦
    (ContinuousLinearMap.proj i).comp
      ((ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin N → ℝ)).comp
        (ContinuousLinearMap.snd ℝ (SwarmState N) (SwarmState N)))
  let Ldel2 : Fin N → (SwarmState N × SwarmState N →L[ℝ] ℝ) := fun i ↦
    (ContinuousLinearMap.proj i).comp
      ((ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin N → ℝ)).comp
        (ContinuousLinearMap.snd ℝ (SwarmState N) (SwarmState N)))
  have hd_pair (a b : SwarmState N × SwarmState N →L[ℝ] ℝ) :
      HasFDerivAt (fun p ↦ Real.sin (a p) * Real.cos (b p))
        (Real.sin (a p₀) • (-Real.sin (b p₀) • b) +
          Real.cos (b p₀) • (Real.cos (a p₀) • a)) p₀ :=
    (a.hasFDerivAt.sin).mul (b.hasFDerivAt.cos)
  have hf1 : ∀ i : Fin N,
      HasFDerivAt (fun p : SwarmState N × SwarmState N ↦ (sineDelayZeroFreqRHS N J K p.1 p.2).1 i)
        ((J / (N : ℝ)) • ∑ j : Fin N,
          (Real.sin ((Ldel1 j - Lcur1 i) p₀) •
              (-Real.sin ((Lcur2 j - Lcur2 i) p₀) • (Lcur2 j - Lcur2 i)) +
            Real.cos ((Lcur2 j - Lcur2 i) p₀) •
              (Real.cos ((Ldel1 j - Lcur1 i) p₀) • (Ldel1 j - Lcur1 i)))) p₀ := by
    intro i
    have hsum : HasFDerivAt
        (fun p ↦ ∑ j : Fin N, Real.sin (Ldel1 j p - Lcur1 i p) * Real.cos (Lcur2 j p - Lcur2 i p))
        (∑ j : Fin N,
          (Real.sin ((Ldel1 j - Lcur1 i) p₀) •
              (-Real.sin ((Lcur2 j - Lcur2 i) p₀) • (Lcur2 j - Lcur2 i)) +
            Real.cos ((Lcur2 j - Lcur2 i) p₀) •
              (Real.cos ((Ldel1 j - Lcur1 i) p₀) • (Ldel1 j - Lcur1 i)))) p₀ :=
      HasFDerivAt.fun_sum fun j _ ↦ hd_pair (Ldel1 j - Lcur1 i) (Lcur2 j - Lcur2 i)
    exact (hsum.const_mul (J / (N : ℝ))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun p ↦ by dsimp only; rw [sineDelayZeroFreqRHS_fst]; rfl)
  have hf2 : ∀ i : Fin N,
      HasFDerivAt (fun p : SwarmState N × SwarmState N ↦ (sineDelayZeroFreqRHS N J K p.1 p.2).2 i)
        ((K / (N : ℝ)) • ∑ j : Fin N,
          (Real.sin ((Ldel2 j - Lcur2 i) p₀) •
              (-Real.sin ((Lcur1 j - Lcur1 i) p₀) • (Lcur1 j - Lcur1 i)) +
            Real.cos ((Lcur1 j - Lcur1 i) p₀) •
              (Real.cos ((Ldel2 j - Lcur2 i) p₀) • (Ldel2 j - Lcur2 i)))) p₀ := by
    intro i
    have hsum : HasFDerivAt
        (fun p ↦ ∑ j : Fin N, Real.sin (Ldel2 j p - Lcur2 i p) * Real.cos (Lcur1 j p - Lcur1 i p))
        (∑ j : Fin N,
          (Real.sin ((Ldel2 j - Lcur2 i) p₀) •
              (-Real.sin ((Lcur1 j - Lcur1 i) p₀) • (Lcur1 j - Lcur1 i)) +
            Real.cos ((Lcur1 j - Lcur1 i) p₀) •
              (Real.cos ((Ldel2 j - Lcur2 i) p₀) • (Ldel2 j - Lcur2 i)))) p₀ :=
      HasFDerivAt.fun_sum fun j _ ↦ hd_pair (Ldel2 j - Lcur2 i) (Lcur1 j - Lcur1 i)
    exact (hsum.const_mul (K / (N : ℝ))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun p ↦ by dsimp only; rw [sineDelayZeroFreqRHS_snd]; rfl)
  refine ((hasFDerivAt_pi.2 hf1).prodMk (hasFDerivAt_pi.2 hf2)).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun dp ↦ ?_
  ext i
  · simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply,
      smul_apply, sum_apply, add_apply, sub_apply, smul_eq_mul,
      piStateLinCLM_apply, piStateLinOp_fst]
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hd1 : Ldel1 j p₀ - Lcur1 i p₀ = -(ω₁ * τ) + (χ j - χ i) := by
      change (twoClusterTrajectory N xs θs χ ω₁ ω₂ (t - τ)).1 j -
        (twoClusterTrajectory N xs θs χ ω₁ ω₂ t).1 i = -(ω₁ * τ) + (χ j - χ i)
      simp only [twoClusterTrajectory_fst]; ring
    have hc2 : Lcur2 j p₀ - Lcur2 i p₀ = χ j - χ i := by
      change (twoClusterTrajectory N xs θs χ ω₁ ω₂ t).2 j -
        (twoClusterTrajectory N xs θs χ ω₁ ω₂ t).2 i = χ j - χ i
      simp only [twoClusterTrajectory_snd]; ring
    have hL1 : Ldel1 j dp - Lcur1 i dp = dp.2.1 j - dp.1.1 i := rfl
    rw [hd1, hc2, hL1, sin_sub_eq_zero_of_zero_or_pi (hχ i) (hχ j)]
    have hcos := cos_neg_add_sub_mul_cos_sub (u := ω₁ * τ) (hχ i) (hχ j)
    linear_combination ((J / (N : ℝ)) * (dp.2.1 j - dp.1.1 i)) * hcos
  · simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply,
      smul_apply, sum_apply, add_apply, sub_apply, smul_eq_mul,
      piStateLinCLM_apply, piStateLinOp_snd]
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hd2 : Ldel2 j p₀ - Lcur2 i p₀ = -(ω₂ * τ) + (χ j - χ i) := by
      change (twoClusterTrajectory N xs θs χ ω₁ ω₂ (t - τ)).2 j -
        (twoClusterTrajectory N xs θs χ ω₁ ω₂ t).2 i = -(ω₂ * τ) + (χ j - χ i)
      simp only [twoClusterTrajectory_snd]; ring
    have hc1 : Lcur1 j p₀ - Lcur1 i p₀ = χ j - χ i := by
      change (twoClusterTrajectory N xs θs χ ω₁ ω₂ t).1 j -
        (twoClusterTrajectory N xs θs χ ω₁ ω₂ t).1 i = χ j - χ i
      simp only [twoClusterTrajectory_fst]; ring
    have hL2 : Ldel2 j dp - Lcur2 i dp = dp.2.2 j - dp.1.2 i := rfl
    rw [hd2, hc1, hL2, sin_sub_eq_zero_of_zero_or_pi (hχ i) (hχ j)]
    have hcos := cos_neg_add_sub_mul_cos_sub (u := ω₂ * τ) (hχ i) (hχ j)
    linear_combination ((K / (N : ℝ)) * (dp.2.2 j - dp.1.2 i)) * hcos

end Linearization

/-! ### 3. Nonuniform and Uniform Modal Decomposition -/

section ModalDecomposition

/-- Nonuniform ($m \neq 0$) spatial eigenvalue $\mu_m = -J \cos(\omega_1 \tau)$
(Eq. (85)). -/
@[expose]
noncomputable def nonuniformEigX (J τ ω₁ : ℝ) : ℝ := -J * Real.cos (ω₁ * τ)

/-- Definitional unfolding of `nonuniformEigX`. -/
theorem nonuniformEigX_def (J τ ω₁ : ℝ) : nonuniformEigX J τ ω₁ = -J * Real.cos (ω₁ * τ) := rfl

/-- Nonuniform ($m \neq 0$) phase eigenvalue $\lambda_m = -K \cos(\omega_2 \tau)$
(Eq. (85)). -/
@[expose]
noncomputable def nonuniformEigTheta (K τ ω₂ : ℝ) : ℝ := -K * Real.cos (ω₂ * τ)

/-- Definitional unfolding of `nonuniformEigTheta`. -/
theorem nonuniformEigTheta_def (K τ ω₂ : ℝ) :
    nonuniformEigTheta K τ ω₂ = -K * Real.cos (ω₂ * τ) := rfl

/-- **Nonuniform modes (Eq. (85))**: on zero-mean perturbations
($\sum_j \delta x_j = 0$, $\sum_j \delta \theta_j = 0$) with $N \ge 1$, `piStateLinOp` acts
diagonally by scalar multiplication with $\mu_m = -J \cos(\omega_1 \tau)$ and
$\lambda_m = -K \cos(\omega_2 \tau)$. -/
theorem piStateLinOp_nonuniform {N : ℕ} (hN : 1 ≤ N) (J K τ ω₁ ω₂ : ℝ)
    (dcur ddel : SwarmState N)
    (_hcur1 : ∑ j : Fin N, dcur.1 j = 0) (hdel1 : ∑ j : Fin N, ddel.1 j = 0)
    (_hcur2 : ∑ j : Fin N, dcur.2 j = 0) (hdel2 : ∑ j : Fin N, ddel.2 j = 0) :
    piStateLinOp N J K τ ω₁ ω₂ dcur ddel =
      (fun i ↦ nonuniformEigX J τ ω₁ * dcur.1 i,
       fun i ↦ nonuniformEigTheta K τ ω₂ * dcur.2 i) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext i
  · simp only [piStateLinOp_fst, nonuniformEigX_def, Finset.sum_sub_distrib, hdel1,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, zero_sub]
    calc (J / (N : ℝ)) * Real.cos (ω₁ * τ) * -((N : ℝ) * dcur.1 i)
        = -(((N : ℝ) * J / (N : ℝ)) * Real.cos (ω₁ * τ) * dcur.1 i) := by ring
      _ = -J * Real.cos (ω₁ * τ) * dcur.1 i := by rw [mul_div_cancel_left₀ _ hN_ne]; ring
  · simp only [piStateLinOp_snd, nonuniformEigTheta_def, Finset.sum_sub_distrib, hdel2,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, zero_sub]
    calc (K / (N : ℝ)) * Real.cos (ω₂ * τ) * -((N : ℝ) * dcur.2 i)
        = -(((N : ℝ) * K / (N : ℝ)) * Real.cos (ω₂ * τ) * dcur.2 i) := by ring
      _ = -K * Real.cos (ω₂ * τ) * dcur.2 i := by rw [mul_div_cancel_left₀ _ hN_ne]; ring

/-- **Nonuniform stability criterion (Eq. (86))**: both nonuniform
eigenvalues $\mu_m, \lambda_m$ are strictly negative if and only if
$J \cos(\omega_1 \tau) > 0$ and $K \cos(\omega_2 \tau) > 0$. -/
theorem nonuniform_modes_stable_iff (J K τ ω₁ ω₂ : ℝ) :
    nonuniformEigX J τ ω₁ < 0 ∧ nonuniformEigTheta K τ ω₂ < 0 ↔
      0 < J * Real.cos (ω₁ * τ) ∧ 0 < K * Real.cos (ω₂ * τ) := by
  simp only [nonuniformEigX_def, nonuniformEigTheta_def, neg_mul, Left.neg_neg_iff]

/-- **Uniform mode ($m = 0$) reduction**: on spatially and phase-uniform perturbations
$(\delta x_{\mathrm{cur}}, \delta \theta_{\mathrm{cur}})$ and
$(\delta x_{\mathrm{del}}, \delta \theta_{\mathrm{del}})$ with $N \ge 1$, `piStateLinOp` reduces to
decoupled scalar delay dynamics with rates $a_x = J \cos(\omega_1 \tau)$ and
$a_\theta = K \cos(\omega_2 \tau)$. -/
theorem piStateLinOp_uniform {N : ℕ} (hN : 1 ≤ N) (J K τ ω₁ ω₂ δx_cur δθ_cur δx_del δθ_del : ℝ) :
    piStateLinOp N J K τ ω₁ ω₂
      (fun _ ↦ δx_cur, fun _ ↦ δθ_cur) (fun _ ↦ δx_del, fun _ ↦ δθ_del) =
      (fun _ ↦ (J * Real.cos (ω₁ * τ)) * (δx_del - δx_cur),
       fun _ ↦ (K * Real.cos (ω₂ * τ)) * (δθ_del - δθ_cur)) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext i
  · simp only [piStateLinOp_fst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc (J / (N : ℝ)) * Real.cos (ω₁ * τ) * ((N : ℝ) * (δx_del - δx_cur))
        = ((N : ℝ) * J / (N : ℝ)) * Real.cos (ω₁ * τ) * (δx_del - δx_cur) := by ring
      _ = J * Real.cos (ω₁ * τ) * (δx_del - δx_cur) := by rw [mul_div_cancel_left₀ _ hN_ne]
  · simp only [piStateLinOp_snd, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc (K / (N : ℝ)) * Real.cos (ω₂ * τ) * ((N : ℝ) * (δθ_del - δθ_cur))
        = ((N : ℝ) * K / (N : ℝ)) * Real.cos (ω₂ * τ) * (δθ_del - δθ_cur) := by ring
      _ = K * Real.cos (ω₂ * τ) * (δθ_del - δθ_cur) := by rw [mul_div_cancel_left₀ _ hN_ne]

/-- Characteristic quasipolynomial $(\lambda + a)e^{\lambda\tau} - a$ of the uniform mode ($m = 0$)
scalar delay equation $\dot{z}(t) = a(z(t - \tau) - z(t))$. -/
@[expose]
noncomputable def piStateUniformCharPoly (a τ : ℝ) (lam : ℂ) : ℂ :=
  (lam + (a : ℂ)) * Complex.exp (lam * (τ : ℂ)) - (a : ℂ)

/-- Definitional unfolding of `piStateUniformCharPoly`. -/
theorem piStateUniformCharPoly_def (a τ : ℝ) (lam : ℂ) :
    piStateUniformCharPoly a τ lam =
      (lam + (a : ℂ)) * Complex.exp (lam * (τ : ℂ)) - (a : ℂ) := rfl

/-- $\lambda = 0$ is always a root of `piStateUniformCharPoly` (translational/phase-shift mode). -/
@[simp] theorem piStateUniformCharPoly_zero (a τ : ℝ) :
    piStateUniformCharPoly a τ 0 = 0 := by
  simp [piStateUniformCharPoly_def]

/-- An exponential ansatz $t \mapsto c e^{\lambda t}$ ($c \neq 0$) solves the uniform-mode scalar
delay equation $\dot{z}(t) = a(z(t - \tau) - z(t))$ if and only if
`piStateUniformCharPoly a τ lam = 0`, i.e., $(\lambda + a)e^{\lambda\tau} = a$. -/
theorem scalarUniformDelay_exp_ansatz_iff {a τ t : ℝ} {c lam : ℂ} (hc : c ≠ 0) :
    lam * (c * Complex.exp (lam * (t : ℂ))) =
      (a : ℂ) * (c * Complex.exp (lam * ((t - τ : ℝ) : ℂ)) -
        c * Complex.exp (lam * (t : ℂ))) ↔
      piStateUniformCharPoly a τ lam = 0 := by
  have hexp_t : Complex.exp (lam * (t : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hexp_τ : Complex.exp (lam * (τ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hinv : Complex.exp (-(lam * (τ : ℂ))) * Complex.exp (lam * (τ : ℂ)) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hsplit : Complex.exp (lam * ((t - τ : ℝ) : ℂ)) =
      Complex.exp (lam * (t : ℂ)) * Complex.exp (-(lam * (τ : ℂ))) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hsplit, piStateUniformCharPoly_def, sub_eq_zero]
  constructor
  · intro h
    have h1 : c * Complex.exp (lam * (t : ℂ)) *
        (lam - (a : ℂ) * (Complex.exp (-(lam * (τ : ℂ))) - 1)) = 0 := by
      linear_combination h
    have h2 : lam - (a : ℂ) * (Complex.exp (-(lam * (τ : ℂ))) - 1) = 0 :=
      (mul_eq_zero.mp h1).resolve_left (mul_ne_zero hc hexp_t)
    have h3 : (lam + (a : ℂ)) * Complex.exp (lam * (τ : ℂ)) - (a : ℂ) =
        (lam - (a : ℂ) * (Complex.exp (-(lam * (τ : ℂ))) - 1)) *
          Complex.exp (lam * (τ : ℂ)) := by
      linear_combination (a : ℂ) * hinv
    rw [h2, zero_mul] at h3
    exact sub_eq_zero.mp h3
  · intro h
    have hprod : (lam - (a : ℂ) * (Complex.exp (-(lam * (τ : ℂ))) - 1)) *
        Complex.exp (lam * (τ : ℂ)) = 0 := by
      linear_combination h - (a : ℂ) * hinv
    have h2 : lam - (a : ℂ) * (Complex.exp (-(lam * (τ : ℂ))) - 1) = 0 :=
      (mul_eq_zero.mp hprod).resolve_right hexp_τ
    linear_combination (c * Complex.exp (lam * (t : ℂ))) * h2

/-- Multivalued complex Lambert $W$ relation $w e^w = z$. -/
@[expose]
def IsLambertWValue (z w : ℂ) : Prop :=
  w * Complex.exp w = z

/-- Definitional unfolding of `IsLambertWValue`. -/
theorem isLambertWValue_def (z w : ℂ) : IsLambertWValue z w = (w * Complex.exp w = z) := rfl

/-- Equivalent characterization of `IsLambertWValue`. -/
@[grind =] theorem isLambertWValue_iff (z w : ℂ) : IsLambertWValue z w ↔ w * Complex.exp w = z :=
  Iff.rfl

/-- **Lambert $W$ characterization of uniform-mode characteristic roots (Eqs. (66)–(67))**:
for $\tau \neq 0$, $(\lambda + a)e^{\lambda\tau} = a$ holds if and only if
$\lambda = \frac{1}{\tau} w - a$ for some Lambert $W$ value $w$ of $a \tau e^{a \tau}$
($w e^w = a \tau e^{a \tau}$, i.e., $w = W_n(a \tau e^{a \tau})$). -/
theorem piStateUniformMode_charEq_iff_lambertW {a τ : ℝ} (hτ : τ ≠ 0) (lam : ℂ) :
    piStateUniformCharPoly a τ lam = 0 ↔
      ∃ w : ℂ, IsLambertWValue (((a * τ : ℝ) : ℂ) * Complex.exp ((a * τ : ℝ) : ℂ)) w ∧
        lam = w / (τ : ℂ) - (a : ℂ) := by
  have hτ_c : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ
  have hexp_aτ : Complex.exp ((a * τ : ℝ) : ℂ) ≠ 0 := Complex.exp_ne_zero _
  rw [piStateUniformCharPoly_def, sub_eq_zero]
  constructor
  · intro h
    refine ⟨(lam + (a : ℂ)) * (τ : ℂ), ?_, ?_⟩
    · rw [isLambertWValue_iff]
      have hexp : Complex.exp ((lam + (a : ℂ)) * (τ : ℂ)) =
          Complex.exp (lam * (τ : ℂ)) * Complex.exp ((a * τ : ℝ) : ℂ) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      calc ((lam + (a : ℂ)) * (τ : ℂ)) * Complex.exp ((lam + (a : ℂ)) * (τ : ℂ))
          = ((lam + (a : ℂ)) * Complex.exp (lam * (τ : ℂ))) *
              ((τ : ℂ) * Complex.exp ((a * τ : ℝ) : ℂ)) := by rw [hexp]; ring
        _ = (a : ℂ) * ((τ : ℂ) * Complex.exp ((a * τ : ℝ) : ℂ)) := by rw [h]
        _ = ((a * τ : ℝ) : ℂ) * Complex.exp ((a * τ : ℝ) : ℂ) := by push_cast; ring
    · rw [mul_div_cancel_right₀ _ hτ_c]; ring
  · rintro ⟨w, hw, rfl⟩
    rw [isLambertWValue_iff] at hw
    have hexp : Complex.exp ((w / (τ : ℂ) - (a : ℂ)) * (τ : ℂ)) *
        Complex.exp ((a * τ : ℝ) : ℂ) = Complex.exp w := by
      rw [← Complex.exp_add]; congr 1
      have hdiv : (w / (τ : ℂ) - (a : ℂ)) * (τ : ℂ) = w - (a : ℂ) * (τ : ℂ) := by
        rw [sub_mul, div_mul_cancel₀ _ hτ_c]
      rw [hdiv]; push_cast; ring
    have hmul : ((w / (τ : ℂ) - (a : ℂ) + (a : ℂ)) *
        Complex.exp ((w / (τ : ℂ) - (a : ℂ)) * (τ : ℂ))) *
        ((τ : ℂ) * Complex.exp ((a * τ : ℝ) : ℂ)) =
        (a : ℂ) * ((τ : ℂ) * Complex.exp ((a * τ : ℝ) : ℂ)) := by
      calc ((w / (τ : ℂ) - (a : ℂ) + (a : ℂ)) *
              Complex.exp ((w / (τ : ℂ) - (a : ℂ)) * (τ : ℂ))) *
              ((τ : ℂ) * Complex.exp ((a * τ : ℝ) : ℂ))
          = ((w / (τ : ℂ)) * (τ : ℂ)) *
              (Complex.exp ((w / (τ : ℂ) - (a : ℂ)) * (τ : ℂ)) *
                Complex.exp ((a * τ : ℝ) : ℂ)) := by ring
        _ = w * Complex.exp w := by rw [div_mul_cancel₀ _ hτ_c, hexp]
        _ = ((a * τ : ℝ) : ℂ) * Complex.exp ((a * τ : ℝ) : ℂ) := hw
        _ = (a : ℂ) * ((τ : ℂ) * Complex.exp ((a * τ : ℝ) : ℂ)) := by push_cast; ring
    exact mul_right_cancel₀ (mul_ne_zero hτ_c hexp_aτ) hmul

/-- Every nonzero Lambert $W$ value $w$ at $z$ corresponds to a unique integer branch index
$n \in \mathbb{Z}$ via $w + \log w = \log z + 2\pi \iota n$. -/
theorem existsUnique_lambertW_branch_index {z w : ℂ} (hw : w ≠ 0) (hW : IsLambertWValue z w) :
    ∃! n : ℤ, w + Complex.log w = Complex.log z + (n : ℂ) * (2 * Real.pi * Complex.I) := by
  have hz : z ≠ 0 := by
    rw [← (isLambertWValue_iff z w).mp hW]
    exact mul_ne_zero hw (Complex.exp_ne_zero w)
  have hexp : Complex.exp (w + Complex.log w) = Complex.exp (Complex.log z) := by
    rw [Complex.exp_add, Complex.exp_log hw, Complex.exp_log hz, mul_comm,
      (isLambertWValue_iff z w).mp hW]
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  refine ⟨n, hn, fun m hm ↦ ?_⟩
  have hdiff : ((m - n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) = 0 := by
    rw [Int.cast_sub]
    calc ((m : ℂ) - (n : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I)
        = (Complex.log z + (m : ℂ) * (2 * Real.pi * Complex.I)) -
            (Complex.log z + (n : ℂ) * (2 * Real.pi * Complex.I)) := by ring
      _ = (w + Complex.log w) - (w + Complex.log w) := by rw [← hm, ← hn]
      _ = 0 := sub_self _
  have hpiI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hmn : m - n = 0 := Int.cast_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hpiI)
  omega

end ModalDecomposition

/-! ### 4. Dimensionless Branch Existence and $(J, K)$ Stability Regions -/

section StabilityRegions

/-- Dimensionless 1D active $\pi$-state branch existence and nonuniform stability condition
(Eq. (90), Eq. (86)): $y + \alpha \sin y = 0$ and
$\alpha \cos y > 0$. -/
@[expose]
def IsStablePiBranch1D (α y : ℝ) : Prop :=
  y + α * Real.sin y = 0 ∧ 0 < α * Real.cos y

/-- Definitional unfolding of `IsStablePiBranch1D`. -/
theorem isStablePiBranch1D_def (α y : ℝ) :
    IsStablePiBranch1D α y = (y + α * Real.sin y = 0 ∧ 0 < α * Real.cos y) := rfl

/-- Equivalent characterization of `IsStablePiBranch1D`. -/
@[grind =] theorem isStablePiBranch1D_iff (α y : ℝ) :
    IsStablePiBranch1D α y ↔ y + α * Real.sin y = 0 ∧ 0 < α * Real.cos y := Iff.rfl

/-- For $\alpha > 0$, the static root $y = 0$ is always a stable branch. -/
theorem isStablePiBranch1D_zero_of_pos {α : ℝ} (hα : 0 < α) :
    IsStablePiBranch1D α 0 := by
  simp [IsStablePiBranch1D, hα]

/-- **Higher-order active branches (Remark 2)**: for every $n \in \mathbb{N}$ and
$\alpha < -\frac{(4n + 1)\pi}{2}$, there exists a stable branch
$y \in (2n\pi + \frac{\pi}{2}, 2n\pi + \pi)$. -/
theorem exists_isStablePiBranch1D_in_interval (n : ℕ) {α : ℝ}
    (hα : α < -(4 * (n : ℝ) + 1) * Real.pi / 2) :
    ∃ y ∈ Set.Ioo (2 * (n : ℝ) * Real.pi + Real.pi / 2) (2 * (n : ℝ) * Real.pi + Real.pi),
      IsStablePiBranch1D α y := by
  let a : ℝ := 2 * (n : ℝ) * Real.pi + Real.pi / 2
  let b : ℝ := 2 * (n : ℝ) * Real.pi + Real.pi
  let f : ℝ → ℝ := fun y ↦ y + α * Real.sin y
  have hab : a ≤ b := by dsimp only [a, b]; linarith [Real.pi_pos]
  have hsin_a : Real.sin a = 1 := by
    have ha : a = Real.pi / 2 + ((n : ℤ) : ℝ) * (2 * Real.pi) := by
      dsimp only [a]; push_cast; ring
    rw [ha, Real.sin_add_int_mul_two_pi, Real.sin_pi_div_two]
  have hsin_b : Real.sin b = 0 := by
    have hb : b = Real.pi + ((n : ℤ) : ℝ) * (2 * Real.pi) := by
      dsimp only [b]; push_cast; ring
    rw [hb, Real.sin_add_int_mul_two_pi, Real.sin_pi]
  have hfa : f a < 0 := by dsimp only [f]; rw [hsin_a]; dsimp only [a]; linarith
  have hfb : 0 < f b := by
    dsimp only [f]; rw [hsin_b]; dsimp only [b]; nlinarith [Real.pi_pos]
  obtain ⟨y, hy_mem, hy_zero⟩ := intermediate_value_Icc hab
    (by unfold f; fun_prop : ContinuousOn f (Set.Icc a b)) ⟨hfa.le, hfb.le⟩
  have hy_ne_a : y ≠ a := fun h ↦ by rw [h] at hy_zero; linarith
  have hy_ne_b : y ≠ b := fun h ↦ by rw [h] at hy_zero; linarith
  have hy_ioo : y ∈ Set.Ioo a b :=
    ⟨lt_of_le_of_ne hy_mem.1 hy_ne_a.symm, lt_of_le_of_ne hy_mem.2 hy_ne_b⟩
  let z : ℝ := y - ((n : ℤ) : ℝ) * (2 * Real.pi)
  have hz1 : Real.pi / 2 < z := by dsimp only [z, a] at hy_ioo ⊢; push_cast; linarith [hy_ioo.1]
  have hz2 : z < Real.pi + Real.pi / 2 := by
    dsimp only [z, b] at hy_ioo ⊢; push_cast; linarith [hy_ioo.2, Real.pi_pos]
  have hcos_neg : Real.cos y < 0 := by
    have hy_eq : y = z + ((n : ℤ) : ℝ) * (2 * Real.pi) := by dsimp only [z]; ring
    rw [hy_eq, Real.cos_add_int_mul_two_pi]
    exact Real.cos_neg_of_pi_div_two_lt_of_lt hz1 hz2
  have hpos_bound : 0 < (4 * (n : ℝ) + 1) * Real.pi / 2 := by positivity
  have hα_neg : α < 0 := by linarith
  exact ⟨y, hy_ioo, hy_zero, mul_pos_of_neg_of_neg hα_neg hcos_neg⟩

/-- **Coexistence of multiple stable branches (Remark 2)**: whenever
$\alpha < -\frac{(4n + 1)\pi}{2}$, there exist at least $n + 1$ strictly increasing stable
branches $y_0 < y_1 < \dots < y_n$. -/
theorem exists_coexisting_isStablePiBranch1D (n : ℕ) {α : ℝ}
    (hα : α < -(4 * (n : ℝ) + 1) * Real.pi / 2) :
    ∃ y : Fin (n + 1) → ℝ, StrictMono y ∧ ∀ k : Fin (n + 1), IsStablePiBranch1D α (y k) := by
  have hex : ∀ k : Fin (n + 1),
      ∃ yk ∈ Set.Ioo (2 * (k : ℝ) * Real.pi + Real.pi / 2)
        (2 * (k : ℝ) * Real.pi + Real.pi), IsStablePiBranch1D α yk := by
    intro k
    have hk_le : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_of_lt_succ k.2
    have hα_k : α < -(4 * (k : ℝ) + 1) * Real.pi / 2 := by nlinarith [Real.pi_pos]
    exact exists_isStablePiBranch1D_in_interval k.1 hα_k
  choose y hy_mem hy_st using hex
  refine ⟨y, fun i j hij ↦ ?_, hy_st⟩
  have hij1 : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hij
  have hi_ub := (hy_mem i).2
  have hj_lb := (hy_mem j).1
  nlinarith [Real.pi_pos]

/-- **Dimensionless stable branch existence (Eq. (90), Eq. (93))**:
a stable 1D branch $y$ satisfying $y + \alpha \sin y = 0$ and $\alpha \cos y > 0$ exists if and
only if $\alpha < -\frac{\pi}{2}$ or $\alpha > 0$. -/
theorem exists_isStablePiBranch1D_iff {α : ℝ} :
    (∃ y : ℝ, IsStablePiBranch1D α y) ↔ α < -(Real.pi / 2) ∨ 0 < α := by
  constructor
  · rintro ⟨y, hy_eq, hy_cos⟩
    have hα_ne : α ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hy_cos; exact lt_irrefl 0 hy_cos
    rcases lt_or_gt_of_ne hα_ne with hα_neg | hα_pos
    · left
      have hcos_neg : Real.cos y < 0 := by
        by_contra hge; push Not at hge
        exact not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hα_neg.le hge) hy_cos
      have hy_not_mem : y ∉ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := fun hm ↦
        not_lt_of_ge (Real.cos_nonneg_of_mem_Icc hm) hcos_neg
      have hpi_lt_abs : Real.pi / 2 < |y| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hy_not_mem
        rcases hy_not_mem with hlt | hgt
        · rw [abs_of_neg (by linarith [Real.pi_pos])]; linarith
        · rw [abs_of_pos (by linarith [Real.pi_pos])]; exact hgt
      have hy_val : y = (-α) * Real.sin y := by linarith
      have habs_y : |y| = (-α) * |Real.sin y| := by
        conv_lhs => rw [hy_val]
        rw [abs_mul, abs_of_pos (by linarith : 0 < -α)]
      have habs_le : (-α) * |Real.sin y| ≤ -α := by
        simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one y) (by linarith : 0 ≤ -α)
      linarith
    · exact Or.inr hα_pos
  · rintro (hα_lt | hα_pos)
    · have h0 : -(4 * ((0 : ℕ) : ℝ) + 1) * Real.pi / 2 = -(Real.pi / 2) := by ring
      obtain ⟨y, _, hy⟩ := exists_isStablePiBranch1D_in_interval 0 (h0 ▸ hα_lt)
      exact ⟨y, hy⟩
    · exact ⟨0, isStablePiBranch1D_zero_of_pos hα_pos⟩

/-- **Spatial coupling stability region (Eq. (93))**: for $\tau > 0$, there
exists a nonuniformly stable spatial frequency $\omega_1$ ($\omega_1 = -J\sin(\omega_1\tau)$ and
$J\cos(\omega_1\tau) > 0$) if and only if $J < -\frac{\pi}{2\tau}$ or $J > 0$. -/
theorem exists_stable_pi_freqX_iff {J τ : ℝ} (hτ : 0 < τ) :
    (∃ ω₁ : ℝ, ω₁ = -J * Real.sin (ω₁ * τ) ∧ 0 < J * Real.cos (ω₁ * τ)) ↔
      J < -Real.pi / (2 * τ) ∨ 0 < J := by
  have h1 : (∃ ω₁ : ℝ, ω₁ = -J * Real.sin (ω₁ * τ) ∧ 0 < J * Real.cos (ω₁ * τ)) ↔
      ∃ y : ℝ, IsStablePiBranch1D (J * τ) y := by
    constructor
    · rintro ⟨ω₁, hω₁, hcos⟩
      refine ⟨ω₁ * τ, ?_, ?_⟩
      · calc ω₁ * τ + (J * τ) * Real.sin (ω₁ * τ)
            = (ω₁ + J * Real.sin (ω₁ * τ)) * τ := by ring
          _ = (-J * Real.sin (ω₁ * τ) + J * Real.sin (ω₁ * τ)) * τ := by
              congr 1; exact congrArg (· + J * Real.sin (ω₁ * τ)) hω₁
          _ = 0 := by ring
      · calc 0 < (J * Real.cos (ω₁ * τ)) * τ := mul_pos hcos hτ
          _ = (J * τ) * Real.cos (ω₁ * τ) := by ring
    · rintro ⟨y, hy_eq, hy_cos⟩
      refine ⟨y / τ, ?_, ?_⟩
      · have hyt : y / τ * τ = y := div_mul_cancel₀ y hτ.ne'
        rw [hyt]
        have hzero : (y / τ + J * Real.sin y) * τ = 0 := by
          calc (y / τ + J * Real.sin y) * τ
              = y / τ * τ + (J * τ) * Real.sin y := by ring
            _ = y + (J * τ) * Real.sin y := by rw [hyt]
            _ = 0 := hy_eq
        have hsum0 : y / τ + J * Real.sin y = 0 := (mul_eq_zero.mp hzero).resolve_right hτ.ne'
        linarith
      · have hyt : y / τ * τ = y := div_mul_cancel₀ y hτ.ne'
        rw [hyt]
        have hpos : 0 < (J * Real.cos y) * τ := by
          calc 0 < (J * τ) * Real.cos y := hy_cos
            _ = (J * Real.cos y) * τ := by ring
        exact pos_of_mul_pos_left hpos hτ.le
  rw [h1, exists_isStablePiBranch1D_iff]
  have hlt_iff : J * τ < -(Real.pi / 2) ↔ J < -Real.pi / (2 * τ) := by
    rw [lt_div_iff₀ (mul_pos two_pos hτ)]
    constructor <;> intro h <;> linarith
  have hpos_iff : 0 < J * τ ↔ 0 < J :=
    ⟨fun h ↦ pos_of_mul_pos_left h hτ.le, fun h ↦ mul_pos h hτ⟩
  rw [hlt_iff, hpos_iff]

/-- **Phase coupling stability region (Eq. (94))**: for $\tau > 0$, there
exists a nonuniformly stable phase frequency $\omega_2$ ($\omega_2 = -K\sin(\omega_2\tau)$ and
$K\cos(\omega_2\tau) > 0$) if and only if $K < -\frac{\pi}{2\tau}$ or $K > 0$. -/
theorem exists_stable_pi_freqTheta_iff {K τ : ℝ} (hτ : 0 < τ) :
    (∃ ω₂ : ℝ, ω₂ = -K * Real.sin (ω₂ * τ) ∧ 0 < K * Real.cos (ω₂ * τ)) ↔
      K < -Real.pi / (2 * τ) ∨ 0 < K :=
  exists_stable_pi_freqX_iff hτ

/-- **Full $(J, K)$ stability region (Eq. (95))**: for $\tau > 0$, a pair
$(\omega_1, \omega_2)$ satisfying both existence equations (Eq. (80))
and nonuniform stability conditions (Eq. (86)) exists if and only if
$(J, K) \in \big((-\infty, -\frac{\pi}{2\tau}) \cup (0, \infty)\big) \times
\big((-\infty, -\frac{\pi}{2\tau}) \cup (0, \infty)\big)$. -/
theorem exists_stable_pi_state_iff {J K τ : ℝ} (hτ : 0 < τ) :
    (∃ ω₁ ω₂ : ℝ,
      (ω₁ = -J * Real.sin (ω₁ * τ) ∧ ω₂ = -K * Real.sin (ω₂ * τ)) ∧
      (0 < J * Real.cos (ω₁ * τ) ∧ 0 < K * Real.cos (ω₂ * τ))) ↔
      (J < -Real.pi / (2 * τ) ∨ 0 < J) ∧ (K < -Real.pi / (2 * τ) ∨ 0 < K) := by
  rw [← exists_stable_pi_freqX_iff hτ, ← exists_stable_pi_freqTheta_iff hτ]
  constructor
  · rintro ⟨ω₁, ω₂, ⟨hω₁, hω₂⟩, ⟨hc₁, hc₂⟩⟩
    exact ⟨⟨ω₁, hω₁, hc₁⟩, ⟨ω₂, hω₂, hc₂⟩⟩
  · rintro ⟨⟨ω₁, hω₁, hc₁⟩, ⟨ω₂, hω₂, hc₂⟩⟩
    exact ⟨ω₁, ω₂, ⟨hω₁, hω₂⟩, ⟨hc₁, hc₂⟩⟩

/-- **First quadrant ($J > 0, K > 0$) static $\pi$-state realization**: for $N \ge 1$, $\tau > 0$,
$J > 0$, and $K > 0$, the stationary $\pi$ state ($\omega_1 = \omega_2 = 0$) is a global classical
solution of `sineDelayZeroFreqRHS N J K` with strictly negative nonuniform eigenvalues. -/
theorem static_pi_state_stable_of_pos_couplings {N : ℕ} (hN : 1 ≤ N)
    {J K τ : ℝ} (hJ : 0 < J) (hK : 0 < K) (hτ : 0 < τ) (xs θs : ℝ)
    (χ : Fin N → ℝ) (hχ : ∀ i : Fin N, χ i = 0 ∨ χ i = Real.pi) :
    ODE.IsGlobalConstantDelaySol τ
      (fun _ cur del ↦ sineDelayZeroFreqRHS N J K cur del)
      (twoClusterTrajectory N xs θs χ 0 0)
      (twoClusterTrajectory N xs θs χ 0 0) ∧
    nonuniformEigX J τ 0 < 0 ∧ nonuniformEigTheta K τ 0 < 0 := by
  refine ⟨(twoClusterTrajectory_isGlobalSol_iff hN hτ J K xs θs χ hχ 0 0).mpr (by simp), ?_, ?_⟩
  · simp [nonuniformEigX_def, hJ]
  · simp [nonuniformEigTheta_def, hK]

end StabilityRegions

end Papers.arxiv_2605_11713
