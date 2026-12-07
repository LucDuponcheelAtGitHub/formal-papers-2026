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
public import Papers.arxiv_2605_11713.PhaseWaveStability

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Phase-Wave and $\pi$-State Stability for the Cosine-Delayed 1D Swarmalator Model

Formalization of Appendix A, Sections A.2–A.3 (Eqs. (A14)–(A39)) of
Tchinda Djeudjo, Sar, and Carletti (2026), *"The role of asymmetric time delay
and its structure in 1D swarmalators"* (`arXiv:2605.11713v1`), under standard Lean axioms
(see `Papers.arxiv_2605_11713.CosineAsync` for Section A.1):

1. **Phase wave state (Section A.2, Eqs. (A14)–(A30))**: steady-state property
   `cosinePhaseWaveState_steady`, Fréchet linearization `hasFDerivAt_cosineDelayRHS_phaseWaveState`,
   discrete Fourier modal decoupling (`cosinePhaseWaveLinOpC_fourierMode_fst`/`_snd`,
   `exists_nonzero_cosinePhaseWaveLinOpC_mode_iff`), non-exceptional modes ($k \neq 0, 2, N-2$,
   `cosinePhaseWaveNonExceptional_stable_iff`), mode $k = 0$ oscillatory crossings
   $\omega_c = \sqrt{-JK}$ and second-derivative multiplicity equivalence
   $\Delta_{0,\mathrm{cos}}''(0) = 0 \iff JK\tau^2 = 4$
   (`cosinePhaseWaveModeZeroCharPolySecondDeriv_zero_eq_zero_iff`), and modes $k = 2, N - 2$
   cubic Hopf equation and branch delays $\tau_{c,n}^{(2)}$.
2. **$\pi$ states (Section A.3, Eqs. (A31)–(A39))**: proof that every two-cluster $\pi$-state
   trajectory has $\omega_x = \omega_\theta = 0$ (`cosineTwoClusterTrajectory_isGlobalSol_iff`,
   absence of active $\pi$ states), Fréchet linearization around static $\pi$ states, and
   nonuniform-mode stability criterion $J > 0, K > 0$ (`cosineStaticPi_nonuniform_stable_iff`).

## Source correspondence

- Appendix A, Sections A.2–A.3 (Eqs. (A14)–(A39)): all declarations in this
  module (`CosineAsync` covers Section A.1).

## Formalization Notes

- In Section A.2 Eqs. (A29)–(A30), squaring to eliminate $r = \sqrt{-8 u_c / (JK)}$ from
  $2 J^2 K^2 r = 4 u_c (16 u_c + J^2 + 8JK + K^2)$ introduces spurious cubic roots with
  $16 u_c + J^2 + 8JK + K^2 < 0$ (e.g., $(J, K) = (1, -1)$, $u_c = 1/8$), so
  `cosinePhaseWaveMode2_hopf_branch_eq_zero` includes the necessary positive-branch condition
  $16\omega_c^2 + J^2 + 8JK + K^2 > 0$.
-/

public section

namespace Papers.arxiv_2605_11713

private lemma exp_neg_mul_I' (θ : ℝ) :
    Complex.exp (-((θ : ℂ) * Complex.I)) = Complex.cos θ - Complex.sin θ * Complex.I := by
  have harg : -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]; ring

private lemma exists_nonzero_two_by_two_iff' (a b c d : ℂ) :
    (∃ UV : ℂ × ℂ, UV ≠ 0 ∧ a * UV.1 = b * UV.2 ∧ d * UV.2 = c * UV.1) ↔
      a * d - b * c = 0 := by
  constructor
  · rintro ⟨⟨U, V⟩, hUV, h1, h2⟩
    have hU : (a * d - b * c) * U = 0 := by
      calc (a * d - b * c) * U = d * (a * U) - b * (c * U) := by ring
        _ = 0 := by rw [h1, ← h2]; ring
    have hV : (a * d - b * c) * V = 0 := by
      calc (a * d - b * c) * V = a * (d * V) - c * (b * V) := by ring
        _ = 0 := by rw [h2, ← h1]; ring
    by_cases hU0 : U = 0
    · by_cases hV0 : V = 0
      · exact False.elim (hUV (Prod.ext hU0 hV0))
      · exact (mul_eq_zero.mp hV).resolve_right hV0
    · exact (mul_eq_zero.mp hU).resolve_right hU0
  · intro hdet
    by_cases hba : (b, a) ≠ (0, 0)
    · exact ⟨(b, a), hba, by ring, by linear_combination hdet⟩
    · rw [not_ne_iff, Prod.mk.injEq] at hba; rcases hba with ⟨rfl, rfl⟩
      by_cases hdc : (d, c) ≠ (0, 0)
      · exact ⟨(d, c), hdc, by ring, by ring⟩
      · rw [not_ne_iff, Prod.mk.injEq] at hdc; rcases hdc with ⟨rfl, rfl⟩
        exact ⟨(1, 0), by simp, by ring, by ring⟩


section CosinePhaseWave

/-- The phase wave $x_i^{(0)} = \theta_i^{(0)} = 2\pi i / N$ is a steady state of
`cosineDelayRHS N J K` for all $N$ (Eq. (A14)). -/
theorem cosinePhaseWaveState_steady (N : ℕ) (J K : ℝ) :
    cosineDelayRHS N J K (phaseWaveState N) (phaseWaveState N) = 0 := by
  have heq : cosineDelayRHS N J K (phaseWaveState N) (phaseWaveState N) =
      sineDelayZeroFreqRHS N J K (phaseWaveState N) (phaseWaveState N) := by
    ext i <;> simp [cosineDelayRHS_fst, cosineDelayRHS_snd]
  rw [heq]; exact phaseWaveState_steady N J K

/-- Linearized discrete operator around `phaseWaveState N` for `cosineDelayRHS`
(Eqs. (A15)–(A16)). -/
@[expose]
noncomputable def cosinePhaseWaveLinOp (N : ℕ) (J K : ℝ)
    (dcur ddel : SwarmState N) : SwarmState N :=
  (fun i ↦ (J / (N : ℝ)) * ∑ j : Fin N,
     (Real.cos (2 * Real.pi * ((j : ℝ) - (i : ℝ)) / (N : ℝ)) ^ 2 * (dcur.1 j - dcur.1 i) -
      Real.sin (2 * Real.pi * ((j : ℝ) - (i : ℝ)) / (N : ℝ)) ^ 2 * (ddel.2 j - dcur.2 i)),
   fun i ↦ (K / (N : ℝ)) * ∑ j : Fin N,
     (Real.cos (2 * Real.pi * ((j : ℝ) - (i : ℝ)) / (N : ℝ)) ^ 2 * (dcur.2 j - dcur.2 i) -
      Real.sin (2 * Real.pi * ((j : ℝ) - (i : ℝ)) / (N : ℝ)) ^ 2 * (ddel.1 j - dcur.1 i)))

/-- Definitional unfolding of `cosinePhaseWaveLinOp`. -/
theorem cosinePhaseWaveLinOp_def (N : ℕ) (J K : ℝ) (dcur ddel : SwarmState N) :
    cosinePhaseWaveLinOp N J K dcur ddel =
      ((fun i : Fin N ↦ (J / (N : ℝ)) * ∑ j : Fin N,
         (Real.cos (2 * Real.pi * ((j : ℝ) - (i : ℝ)) / (N : ℝ)) ^ 2 * (dcur.1 j - dcur.1 i) -
          Real.sin (2 * Real.pi * ((j : ℝ) - (i : ℝ)) / (N : ℝ)) ^ 2 * (ddel.2 j - dcur.2 i)),
        fun i : Fin N ↦ (K / (N : ℝ)) * ∑ j : Fin N,
         (Real.cos (2 * Real.pi * ((j : ℝ) - (i : ℝ)) / (N : ℝ)) ^ 2 * (dcur.2 j - dcur.2 i) -
          Real.sin (2 * Real.pi * ((j : ℝ) - (i : ℝ)) / (N : ℝ)) ^ 2 * (ddel.1 j - dcur.1 i))) :
        SwarmState N) := rfl

/-- Spatial component of `cosinePhaseWaveLinOp`. -/
@[simp] theorem cosinePhaseWaveLinOp_fst (N : ℕ) (J K : ℝ) (dcur ddel : SwarmState N) (i : Fin N) :
    (cosinePhaseWaveLinOp N J K dcur ddel).1 i = (J / (N : ℝ)) * ∑ j : Fin N,
      (Real.cos (2 * Real.pi * ((j : ℝ) - (i : ℝ)) / (N : ℝ)) ^ 2 * (dcur.1 j - dcur.1 i) -
       Real.sin (2 * Real.pi * ((j : ℝ) - (i : ℝ)) / (N : ℝ)) ^ 2 * (ddel.2 j - dcur.2 i)) := rfl

/-- Phase component of `cosinePhaseWaveLinOp`. -/
@[simp] theorem cosinePhaseWaveLinOp_snd (N : ℕ) (J K : ℝ) (dcur ddel : SwarmState N) (i : Fin N) :
    (cosinePhaseWaveLinOp N J K dcur ddel).2 i = (K / (N : ℝ)) * ∑ j : Fin N,
      (Real.cos (2 * Real.pi * ((j : ℝ) - (i : ℝ)) / (N : ℝ)) ^ 2 * (dcur.2 j - dcur.2 i) -
       Real.sin (2 * Real.pi * ((j : ℝ) - (i : ℝ)) / (N : ℝ)) ^ 2 * (ddel.1 j - dcur.1 i)) := rfl

/-- Continuous linear map packaging `cosinePhaseWaveLinOp N J K`. -/
@[expose]
noncomputable def cosinePhaseWaveLinCLM (N : ℕ) (J K : ℝ) :
    SwarmState N × SwarmState N →L[ℝ] SwarmState N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ cosinePhaseWaveLinOp N J K p.1 p.2
      map_add' := fun p q ↦ by
        ext i <;> simp only [cosinePhaseWaveLinOp_fst, cosinePhaseWaveLinOp_snd, Prod.fst_add,
          Prod.snd_add, Pi.add_apply, ← Finset.sum_add_distrib, ← mul_add] <;>
          congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ by ring
      map_smul' := fun r p ↦ by
        ext i <;> simp only [cosinePhaseWaveLinOp_fst, cosinePhaseWaveLinOp_snd, Prod.smul_fst,
          Prod.smul_snd, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum] <;>
          refine Finset.sum_congr rfl fun j _ ↦ by ring }

/-- Evaluation of `cosinePhaseWaveLinCLM` on `(dcur, ddel)`. -/
@[simp] theorem cosinePhaseWaveLinCLM_apply (N : ℕ) (J K : ℝ) (dcur ddel : SwarmState N) :
    cosinePhaseWaveLinCLM N J K (dcur, ddel) = cosinePhaseWaveLinOp N J K dcur ddel := rfl

private lemma hasFDerivAt_sin_mul_cos_coord' {N : ℕ}
    (L₁ L₂ : SwarmState N × SwarmState N →L[ℝ] ℝ) (x₀ : SwarmState N × SwarmState N)
    (α : ℝ) (h₁ : L₁ x₀ = α) (h₂ : L₂ x₀ = α) :
    HasFDerivAt (fun p ↦ Real.sin (L₁ p) * Real.cos (L₂ p))
      ((Real.cos α ^ 2) • L₁ - (Real.sin α ^ 2) • L₂) x₀ := by
  have hd₁ : HasFDerivAt (fun p ↦ Real.sin (L₁ p)) (Real.cos α • L₁) x₀ := by
    have h := (L₁.hasFDerivAt (x := x₀)).sin; rwa [h₁] at h
  have hd₂ : HasFDerivAt (fun p ↦ Real.cos (L₂ p)) ((-Real.sin α) • L₂) x₀ := by
    have h := (L₂.hasFDerivAt (x := x₀)).cos; rwa [h₂] at h
  refine (hd₁.mul hd₂).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [h₁, h₂, add_apply, sub_apply, smul_apply, smul_eq_mul]; ring

private lemma hasFDerivAt_cosinePhaseWaveComp {N : ℕ} (c : ℝ)
    (P Q₁ Q₂ D : SwarmState N × SwarmState N →L[ℝ] (Fin N → ℝ))
    (x₀ : SwarmState N × SwarmState N)
    (hP : ∀ j : Fin N, P x₀ j = 2 * Real.pi * (j : ℝ) / (N : ℝ))
    (hQ₁ : ∀ j : Fin N, Q₁ x₀ j = 2 * Real.pi * (j : ℝ) / (N : ℝ))
    (hQ₂ : ∀ j : Fin N, Q₂ x₀ j = 2 * Real.pi * (j : ℝ) / (N : ℝ))
    (hD : ∀ (v : SwarmState N × SwarmState N) (i : Fin N),
      D v i = (c / (N : ℝ)) * ∑ j : Fin N,
        (Real.cos (2 * Real.pi * ((j : ℝ) - (i : ℝ)) / (N : ℝ)) ^ 2 * (P v j - P v i) -
         Real.sin (2 * Real.pi * ((j : ℝ) - (i : ℝ)) / (N : ℝ)) ^ 2 * (Q₂ v j - Q₁ v i))) :
    HasFDerivAt
      (fun p : SwarmState N × SwarmState N ↦ fun i : Fin N ↦
        (c / (N : ℝ)) * ∑ j : Fin N,
          Real.sin (P p j - P p i) * Real.cos (Q₂ p j - Q₁ p i)) D x₀ := by
  refine ((hasFDerivAt_pi (𝕜 := ℝ)
    (φ := fun (i : Fin N) (p : SwarmState N × SwarmState N) ↦
      (c / (N : ℝ)) * ∑ j : Fin N, Real.sin (P p j - P p i) * Real.cos (Q₂ p j - Q₁ p i))
    (φ' := fun i ↦ (ContinuousLinearMap.proj i).comp D)).mpr fun i ↦ ?_).congr_fderiv
    (ContinuousLinearMap.ext fun _ ↦ rfl)
  have hsum := HasFDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦
    hasFDerivAt_sin_mul_cos_coord'
      ((ContinuousLinearMap.proj j).comp P - (ContinuousLinearMap.proj i).comp P)
      ((ContinuousLinearMap.proj j).comp Q₂ - (ContinuousLinearMap.proj i).comp Q₁)
      x₀ (2 * Real.pi * ((j : ℝ) - (i : ℝ)) / (N : ℝ))
      (by simp [hP j, hP i]; ring) (by simp [hQ₂ j, hQ₁ i]; ring)
  convert (hsum.const_mul (c / (N : ℝ))).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_) using 1
  · ext p; simp
  · simp only [smul_apply, sum_apply, sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, hD]

/-- The total Fréchet derivative of `cosineDelayRHS N J K` at
`(phaseWaveState N, phaseWaveState N)` is `cosinePhaseWaveLinCLM N J K`
(Eqs. (A15)–(A16)). -/
theorem hasFDerivAt_cosineDelayRHS_phaseWaveState (N : ℕ) (J K : ℝ) :
    HasFDerivAt (fun p : SwarmState N × SwarmState N ↦ cosineDelayRHS N J K p.1 p.2)
      (cosinePhaseWaveLinCLM N J K) (phaseWaveState N, phaseWaveState N) := by
  let x₀ : SwarmState N × SwarmState N := (phaseWaveState N, phaseWaveState N)
  let fstN := ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin N → ℝ)
  let sndN := ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin N → ℝ)
  let fstS := ContinuousLinearMap.fst ℝ (SwarmState N) (SwarmState N)
  let sndS := ContinuousLinearMap.snd ℝ (SwarmState N) (SwarmState N)
  have hf1 := hasFDerivAt_cosinePhaseWaveComp J (fstN.comp fstS) (sndN.comp fstS) (sndN.comp sndS)
    (fstN.comp (cosinePhaseWaveLinCLM N J K)) x₀ (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun v i ↦ by
      change (cosinePhaseWaveLinOp N J K v.1 v.2).1 i = _; rw [cosinePhaseWaveLinOp_fst]; rfl)
  have hf2 := hasFDerivAt_cosinePhaseWaveComp K (sndN.comp fstS) (fstN.comp fstS) (fstN.comp sndS)
    (sndN.comp (cosinePhaseWaveLinCLM N J K)) x₀ (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun v i ↦ by
      change (cosinePhaseWaveLinOp N J K v.1 v.2).2 i = _; rw [cosinePhaseWaveLinOp_snd]; rfl)
  have hfun : (fun p : SwarmState N × SwarmState N ↦ cosineDelayRHS N J K p.1 p.2) =
      fun p ↦ (fun i ↦ (J / (N : ℝ)) * ∑ j : Fin N,
          Real.sin (((fstN.comp fstS) p j) - ((fstN.comp fstS) p i)) *
            Real.cos (((sndN.comp sndS) p j) - ((sndN.comp fstS) p i)),
        fun i ↦ (K / (N : ℝ)) * ∑ j : Fin N,
          Real.sin (((sndN.comp fstS) p j) - ((sndN.comp fstS) p i)) *
            Real.cos (((fstN.comp sndS) p j) - ((fstN.comp fstS) p i))) := by
    ext p i <;> simp [cosineDelayRHS_fst, cosineDelayRHS_snd, fstN, sndN, fstS, sndS]
  rw [hfun]; exact (hf1.prodMk hf2).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)

/-- Complexified linearized operator acting on complex Fourier perturbations around
`phaseWaveState N` for `cosineDelayRHS` (Eqs. (A15)–(A16)). -/
@[expose]
noncomputable def cosinePhaseWaveLinOpC (N : ℕ) (J K : ℝ)
    (dcur ddel : (Fin N → ℂ) × (Fin N → ℂ)) : (Fin N → ℂ) × (Fin N → ℂ) :=
  (fun i ↦ ((J : ℂ) / (N : ℂ)) * ∑ j : Fin N,
     (((Real.cos (2 * Real.pi * ((j : ℝ) - (i : ℝ)) / (N : ℝ)) ^ 2 : ℝ) : ℂ) *
        (dcur.1 j - dcur.1 i) -
      ((Real.sin (2 * Real.pi * ((j : ℝ) - (i : ℝ)) / (N : ℝ)) ^ 2 : ℝ) : ℂ) *
        (ddel.2 j - dcur.2 i)),
   fun i ↦ ((K : ℂ) / (N : ℂ)) * ∑ j : Fin N,
     (((Real.cos (2 * Real.pi * ((j : ℝ) - (i : ℝ)) / (N : ℝ)) ^ 2 : ℝ) : ℂ) *
        (dcur.2 j - dcur.2 i) -
      ((Real.sin (2 * Real.pi * ((j : ℝ) - (i : ℝ)) / (N : ℝ)) ^ 2 : ℝ) : ℂ) *
        (ddel.1 j - dcur.1 i)))

/-- Definitional unfolding of `cosinePhaseWaveLinOpC`. -/
theorem cosinePhaseWaveLinOpC_def (N : ℕ) (J K : ℝ)
    (dcur ddel : (Fin N → ℂ) × (Fin N → ℂ)) :
    cosinePhaseWaveLinOpC N J K dcur ddel =
      (fun i : Fin N ↦ ((J : ℂ) / (N : ℂ)) * ∑ j : Fin N,
         (((Real.cos (2 * Real.pi * ((j : ℝ) - (i : ℝ)) / (N : ℝ)) ^ 2 : ℝ) : ℂ) *
            (dcur.1 j - dcur.1 i) -
          ((Real.sin (2 * Real.pi * ((j : ℝ) - (i : ℝ)) / (N : ℝ)) ^ 2 : ℝ) : ℂ) *
            (ddel.2 j - dcur.2 i)),
       fun i : Fin N ↦ ((K : ℂ) / (N : ℂ)) * ∑ j : Fin N,
         (((Real.cos (2 * Real.pi * ((j : ℝ) - (i : ℝ)) / (N : ℝ)) ^ 2 : ℝ) : ℂ) *
            (dcur.2 j - dcur.2 i) -
          ((Real.sin (2 * Real.pi * ((j : ℝ) - (i : ℝ)) / (N : ℝ)) ^ 2 : ℝ) : ℂ) *
            (ddel.1 j - dcur.1 i))) := rfl

/-- On real perturbations, `cosinePhaseWaveLinOpC` coincides with `cosinePhaseWaveLinOp`. -/
theorem cosinePhaseWaveLinOpC_ofReal (N : ℕ) (J K : ℝ) (dcur ddel : SwarmState N) :
    cosinePhaseWaveLinOpC N J K
      (fun i ↦ (dcur.1 i : ℂ), fun i ↦ (dcur.2 i : ℂ))
      (fun i ↦ (ddel.1 i : ℂ), fun i ↦ (ddel.2 i : ℂ)) =
      (fun i ↦ ((cosinePhaseWaveLinOp N J K dcur ddel).1 i : ℂ),
       fun i ↦ ((cosinePhaseWaveLinOp N J K dcur ddel).2 i : ℂ)) := by
  ext i <;> simp [cosinePhaseWaveLinOpC, cosinePhaseWaveLinOp_fst, cosinePhaseWaveLinOp_snd]

private def finShiftEquiv' {N : ℕ} (hN : 0 < N) (i : Fin N) : Fin N ≃ Fin N where
  toFun m := ⟨(m.1 + i.1) % N, Nat.mod_lt _ hN⟩
  invFun j := ⟨(j.1 + (N - i.1)) % N, Nat.mod_lt _ hN⟩
  left_inv m := by
    ext; dsimp; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show m.1 + i.1 + (N - i.1) = m.1 + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt m.2]
  right_inv j := by
    ext; dsimp; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show j.1 + (N - i.1) + i.1 = j.1 + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]

private lemma sum_periodic_mul_fourierMode' {N : ℕ} (hN : 3 ≤ N) (g : ℝ → ℝ)
    (hg : ∀ (x : ℝ) (q : ℤ), g (x + (q : ℝ) * (2 * Real.pi)) = g x) (k : ℤ) (i : Fin N) :
    ((1 : ℂ) / (N : ℂ)) *
      ∑ j : Fin N, ((g (2 * Real.pi * ((j : ℝ) - (i : ℝ)) / (N : ℝ)) : ℝ) : ℂ) *
        discreteFourierMode N k j =
      (((1 : ℂ) / (N : ℂ)) * ∑ m : Fin N, ((g (2 * Real.pi * (m : ℝ) / (N : ℝ)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((2 * Real.pi * (k : ℝ) * (m : ℝ) / (N : ℝ) : ℝ) : ℂ))) *
        discreteFourierMode N k i := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNc_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Finset.mul_sum, ← Equiv.sum_comp (finShiftEquiv' (by omega) i), mul_assoc, Finset.sum_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  let q : ℤ := (((m.1 + i.1) / N : ℕ) : ℤ)
  have hdiv : m.1 + i.1 = (m.1 + i.1) % N + N * ((m.1 + i.1) / N) :=
    (Nat.mod_add_div (m.1 + i.1) N).symm
  have hsub : (((finShiftEquiv' (by omega) i m : Fin N).1 : ℝ)) =
      (m.1 : ℝ) + (i.1 : ℝ) + ((-q : ℤ) : ℝ) * (N : ℝ) := by
    have hnat : ((m.1 + i.1 : ℕ) : ℝ) = (((m.1 + i.1) % N : ℕ) : ℝ) +
        (N : ℝ) * (((m.1 + i.1) / N : ℕ) : ℝ) := by exact_mod_cast hdiv
    have hq_cast : ((-q : ℤ) : ℝ) = -(((m.1 + i.1) / N : ℕ) : ℝ) := by
      dsimp only [q]; rw [Int.cast_neg, Int.cast_natCast]
    rw [Nat.cast_add] at hnat
    change (((m.1 + i.1) % N : ℕ) : ℝ) = _
    rw [hq_cast]; linarith
  have hq : 2 * Real.pi * (((finShiftEquiv' (by omega) i m : Fin N).1 : ℝ) - (i.1 : ℝ)) /
      (N : ℝ) = 2 * Real.pi * (m.1 : ℝ) / (N : ℝ) + ((-q : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [hsub]; field_simp [hN_ne]; ring
  rw [hq, hg]
  have hmode : discreteFourierMode N k (finShiftEquiv' (by omega) i m) =
      Complex.exp (Complex.I * ((2 * Real.pi * (k : ℝ) * (m : ℝ) / (N : ℝ) : ℝ) : ℂ)) *
        discreteFourierMode N k i := by
    simp only [discreteFourierMode_def, ← Complex.exp_add]
    have harg : Complex.I *
        ((2 * Real.pi * (k : ℝ) * (((finShiftEquiv' (by omega) i m : Fin N).1 : ℝ)) /
          (N : ℝ) : ℝ) : ℂ) =
        (Complex.I * ((2 * Real.pi * (k : ℝ) * (m : ℝ) / (N : ℝ) : ℝ) : ℂ) +
         Complex.I * ((2 * Real.pi * (k : ℝ) * (i : ℝ) / (N : ℝ) : ℝ) : ℂ)) +
         ((k * (-q) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [hsub]; push_cast; field_simp [hNc_ne]
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hmode]; ring

/-- Spatial discrete Fourier modal action of `cosinePhaseWaveLinOpC` (Eq. (A19)). -/
theorem cosinePhaseWaveLinOpC_fourierMode_fst {N : ℕ} (hN : 3 ≤ N) (J K τ : ℝ) (k : ℤ)
    (lam ξ_hat φ_hat : ℂ) (i : Fin N) :
    (cosinePhaseWaveLinOpC N J K
      (fun j ↦ ξ_hat * discreteFourierMode N k j, fun j ↦ φ_hat * discreteFourierMode N k j)
      (fun j ↦ Complex.exp (-lam * (τ : ℂ)) * ξ_hat * discreteFourierMode N k j,
       fun j ↦ Complex.exp (-lam * (τ : ℂ)) * φ_hat * discreteFourierMode N k j)).1 i =
      ((J : ℂ) * (phaseWaveFourierCosSq N k - 1 / 2) * ξ_hat -
       (J : ℂ) * (Complex.exp (-lam * (τ : ℂ)) * phaseWaveFourierSinSq N k - 1 / 2) * φ_hat) *
        discreteFourierMode N k i := by
  let C (j : Fin N) : ℂ := ((Real.cos (2 * Real.pi * ((j : ℝ) - (i : ℝ)) / (N : ℝ)) ^ 2 : ℝ) : ℂ)
  let S (j : Fin N) : ℂ := ((Real.sin (2 * Real.pi * ((j : ℝ) - (i : ℝ)) / (N : ℝ)) ^ 2 : ℝ) : ℂ)
  have hcos_avg : ((1 : ℂ) / (N : ℂ)) * ∑ j : Fin N, C j = 1 / 2 := by
    simpa [C] using congrArg (fun r : ℝ ↦ (r : ℂ)) (sum_cos_sq_phaseWave_diff hN i)
  have hsin_avg : ((1 : ℂ) / (N : ℂ)) * ∑ j : Fin N, S j = 1 / 2 := by
    simpa [S] using congrArg (fun r : ℝ ↦ (r : ℂ)) (sum_sin_sq_phaseWave_diff hN i)
  have hcos_k : ((1 : ℂ) / (N : ℂ)) * ∑ j : Fin N, C j * discreteFourierMode N k j =
      phaseWaveFourierCosSq N k * discreteFourierMode N k i :=
    sum_periodic_mul_fourierMode' hN (fun x ↦ Real.cos x ^ 2)
      (fun x q ↦ by rw [Real.cos_add_int_mul_two_pi]) k i
  have hsin_k : ((1 : ℂ) / (N : ℂ)) * ∑ j : Fin N, S j * discreteFourierMode N k j =
      phaseWaveFourierSinSq N k * discreteFourierMode N k i :=
    sum_periodic_mul_fourierMode' hN (fun x ↦ Real.sin x ^ 2)
      (fun x q ↦ by rw [Real.sin_add_int_mul_two_pi]) k i
  have hsplit : (∑ j : Fin N,
      (C j * (ξ_hat * discreteFourierMode N k j - ξ_hat * discreteFourierMode N k i) -
       S j * (Complex.exp (-lam * (τ : ℂ)) * φ_hat * discreteFourierMode N k j -
         φ_hat * discreteFourierMode N k i))) =
      ξ_hat * (∑ j : Fin N, C j * discreteFourierMode N k j) -
      (ξ_hat * discreteFourierMode N k i) * (∑ j : Fin N, C j) -
      (Complex.exp (-lam * (τ : ℂ)) * φ_hat) * (∑ j : Fin N, S j * discreteFourierMode N k j) +
      (φ_hat * discreteFourierMode N k i) * (∑ j : Fin N, S j) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  change ((J : ℂ) / (N : ℂ)) * _ = _; rw [hsplit]
  linear_combination (J : ℂ) * ξ_hat * hcos_k -
    (J : ℂ) * ξ_hat * discreteFourierMode N k i * hcos_avg -
    (J : ℂ) * Complex.exp (-lam * (τ : ℂ)) * φ_hat * hsin_k +
    (J : ℂ) * φ_hat * discreteFourierMode N k i * hsin_avg

/-- Phase discrete Fourier modal action of `cosinePhaseWaveLinOpC` (Eq. (A20)). -/
theorem cosinePhaseWaveLinOpC_fourierMode_snd {N : ℕ} (hN : 3 ≤ N) (J K τ : ℝ) (k : ℤ)
    (lam ξ_hat φ_hat : ℂ) (i : Fin N) :
    (cosinePhaseWaveLinOpC N J K
      (fun j ↦ ξ_hat * discreteFourierMode N k j, fun j ↦ φ_hat * discreteFourierMode N k j)
      (fun j ↦ Complex.exp (-lam * (τ : ℂ)) * ξ_hat * discreteFourierMode N k j,
       fun j ↦ Complex.exp (-lam * (τ : ℂ)) * φ_hat * discreteFourierMode N k j)).2 i =
      ((K : ℂ) * (phaseWaveFourierCosSq N k - 1 / 2) * φ_hat -
       (K : ℂ) * (Complex.exp (-lam * (τ : ℂ)) * phaseWaveFourierSinSq N k - 1 / 2) * ξ_hat) *
        discreteFourierMode N k i :=
  cosinePhaseWaveLinOpC_fourierMode_fst hN K J τ k lam φ_hat ξ_hat i

/-- Nontrivial modal eigenvector existence for Eqs. (A19)–(A20) is equivalent to vanishing of the
$2 \times 2$ modal characteristic determinant. -/
theorem exists_nonzero_cosinePhaseWaveMode_eigenvector_iff
    (N : ℕ) (J K τ : ℝ) (k : ℤ) (lam : ℂ) :
    (∃ ξ_hat φ_hat : ℂ, (ξ_hat ≠ 0 ∨ φ_hat ≠ 0) ∧
      lam * ξ_hat =
        (J : ℂ) * (phaseWaveFourierCosSq N k - 1 / 2) * ξ_hat -
        (J : ℂ) * (Complex.exp (-lam * (τ : ℂ)) * phaseWaveFourierSinSq N k - 1 / 2) * φ_hat ∧
      lam * φ_hat =
        (K : ℂ) * (phaseWaveFourierCosSq N k - 1 / 2) * φ_hat -
        (K : ℂ) * (Complex.exp (-lam * (τ : ℂ)) * phaseWaveFourierSinSq N k - 1 / 2) * ξ_hat) ↔
      lam ^ 2 - ((J + K : ℝ) : ℂ) * (phaseWaveFourierCosSq N k - 1 / 2) * lam +
        ((J * K : ℝ) : ℂ) *
          ((phaseWaveFourierCosSq N k - 1 / 2) ^ 2 -
           (Complex.exp (-lam * (τ : ℂ)) * phaseWaveFourierSinSq N k - 1 / 2) ^ 2) = 0 := by
  set α : ℂ := phaseWaveFourierCosSq N k - 1 / 2
  set β : ℂ := Complex.exp (-lam * (τ : ℂ)) * phaseWaveFourierSinSq N k - 1 / 2
  have heq : ∀ ξ φ : ℂ,
      (lam * ξ = (J : ℂ) * α * ξ - (J : ℂ) * β * φ ∧
        lam * φ = (K : ℂ) * α * φ - (K : ℂ) * β * ξ) ↔
      ((lam - (J : ℂ) * α) * ξ = -((J : ℂ) * β) * φ ∧
        (lam - (K : ℂ) * α) * φ = -((K : ℂ) * β) * ξ) := fun _ _ ↦
    ⟨fun ⟨h1, h2⟩ ↦ ⟨by linear_combination h1, by linear_combination h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linear_combination h1, by linear_combination h2⟩⟩
  have hne : ∀ ξ φ : ℂ, (ξ ≠ 0 ∨ φ ≠ 0) ↔ (ξ, φ) ≠ (0, 0) := fun _ _ ↦ by
    simp only [ne_eq, Prod.ext_iff]; tauto
  have hbridge : (∃ UV : ℂ × ℂ, UV ≠ 0 ∧
      (lam - (J : ℂ) * α) * UV.1 = -((J : ℂ) * β) * UV.2 ∧
      (lam - (K : ℂ) * α) * UV.2 = -((K : ℂ) * β) * UV.1) ↔
      (∃ ξ φ : ℂ, (ξ ≠ 0 ∨ φ ≠ 0) ∧
        lam * ξ = (J : ℂ) * α * ξ - (J : ℂ) * β * φ ∧
        lam * φ = (K : ℂ) * α * φ - (K : ℂ) * β * ξ) :=
    ⟨fun ⟨⟨ξ, φ⟩, h0, h1, h2⟩ ↦ ⟨ξ, φ, (hne ξ φ).mpr h0, (heq ξ φ).mpr ⟨h1, h2⟩⟩,
      fun ⟨ξ, φ, h0, h1, h2⟩ ↦ ⟨(ξ, φ), (hne ξ φ).mp h0, (heq ξ φ).mp ⟨h1, h2⟩⟩⟩
  rw [← hbridge, exists_nonzero_two_by_two_iff']
  have hdet : (lam - (J : ℂ) * α) * (lam - (K : ℂ) * α) - -((J : ℂ) * β) * -((K : ℂ) * β) =
      lam ^ 2 - ((J + K : ℝ) : ℂ) * α * lam + ((J * K : ℝ) : ℂ) * (α ^ 2 - β ^ 2) := by
    push_cast; ring
  rw [hdet]

/-- Operator-level Fourier modal equivalence for `cosinePhaseWaveLinOpC`: for $N \ge 3$, a
nontrivial Fourier mode at wave number $k$ solves the eigenvalue problem at `lam` iff the modal
characteristic determinant vanishes. -/
theorem exists_nonzero_cosinePhaseWaveLinOpC_mode_iff {N : ℕ} (hN : 3 ≤ N) (J K τ : ℝ) (k : ℤ)
    (lam : ℂ) :
    (∃ ξ_hat φ_hat : ℂ, (ξ_hat ≠ 0 ∨ φ_hat ≠ 0) ∧
      (fun i ↦ lam * (ξ_hat * discreteFourierMode N k i),
       fun i ↦ lam * (φ_hat * discreteFourierMode N k i)) =
        cosinePhaseWaveLinOpC N J K
          (fun j ↦ ξ_hat * discreteFourierMode N k j, fun j ↦ φ_hat * discreteFourierMode N k j)
          (fun j ↦ Complex.exp (-lam * (τ : ℂ)) * ξ_hat * discreteFourierMode N k j,
           fun j ↦ Complex.exp (-lam * (τ : ℂ)) * φ_hat * discreteFourierMode N k j)) ↔
      lam ^ 2 - ((J + K : ℝ) : ℂ) * (phaseWaveFourierCosSq N k - 1 / 2) * lam +
        ((J * K : ℝ) : ℂ) *
          ((phaseWaveFourierCosSq N k - 1 / 2) ^ 2 -
           (Complex.exp (-lam * (τ : ℂ)) * phaseWaveFourierSinSq N k - 1 / 2) ^ 2) = 0 := by
  rw [← exists_nonzero_cosinePhaseWaveMode_eigenvector_iff N J K τ k lam]
  have hi₀ : Fin N := ⟨0, by omega⟩
  have hmode0 : discreteFourierMode N k hi₀ ≠ 0 := Complex.exp_ne_zero _
  refine exists_congr fun ξ_hat ↦ exists_congr fun φ_hat ↦ and_congr_right fun _ ↦ ?_
  simp only [Prod.ext_iff, funext_iff, cosinePhaseWaveLinOpC_fourierMode_fst hN,
    cosinePhaseWaveLinOpC_fourierMode_snd hN]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' := h1 hi₀; have h2' := h2 hi₀
    rw [show lam * (ξ_hat * discreteFourierMode N k hi₀) =
      (lam * ξ_hat) * discreteFourierMode N k hi₀ by ring] at h1'
    rw [show lam * (φ_hat * discreteFourierMode N k hi₀) =
      (lam * φ_hat) * discreteFourierMode N k hi₀ by ring] at h2'
    exact ⟨mul_right_cancel₀ hmode0 h1', mul_right_cancel₀ hmode0 h2'⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [← mul_assoc, h1]
    · rw [← mul_assoc, h2]

/-- Characteristic polynomial $\lambda(\lambda + (J+K)/2)$ for non-exceptional modes
$k \notin \{0, 2, N - 2\}$ of the cosine-delayed phase wave (Eq. (A21)). -/
@[expose]
noncomputable def cosinePhaseWaveNonExceptionalCharPoly (J K : ℝ) (z : ℂ) : ℂ :=
  z * (z + (((J + K : ℝ) / 2 : ℝ) : ℂ))

/-- Definitional unfolding of `cosinePhaseWaveNonExceptionalCharPoly`. -/
theorem cosinePhaseWaveNonExceptionalCharPoly_def (J K : ℝ) (z : ℂ) :
    cosinePhaseWaveNonExceptionalCharPoly J K z =
      z * (z + (((J + K : ℝ) / 2 : ℝ) : ℂ)) := rfl

/-- For $N \ge 5$ and $k \notin \{0, 2, N - 2\}$, the modal characteristic determinant reduces to
`cosinePhaseWaveNonExceptionalCharPoly J K z` (Eqs. (A20)–(A21)). -/
theorem cosinePhaseWaveNonExceptional_charPoly_eq {N : ℕ} (hN : 5 ≤ N) (J K τ : ℝ)
    (k : Fin N) (hk0 : k.1 ≠ 0) (hk2 : k.1 ≠ 2) (hkN2 : k.1 ≠ N - 2) (z : ℂ) :
    z ^ 2 - ((J + K : ℝ) : ℂ) * (phaseWaveFourierCosSq N k - 1 / 2) * z +
      ((J * K : ℝ) : ℂ) *
        ((phaseWaveFourierCosSq N k - 1 / 2) ^ 2 -
         (Complex.exp (-z * (τ : ℂ)) * phaseWaveFourierSinSq N k - 1 / 2) ^ 2) =
      cosinePhaseWaveNonExceptionalCharPoly J K z := by
  rw [phaseWaveFourierCosSq_eq hN k, phaseWaveFourierSinSq_eq hN k,
    cosinePhaseWaveNonExceptionalCharPoly]
  simp only [hk0, hk2, hkN2, ↓reduceIte, add_zero, zero_sub]; push_cast; ring

/-- For $N \ge 5$ and $k \notin \{0, 2, N - 2\}$, `cosinePhaseWaveLinOpC` at mode $k$ admits a
nontrivial eigenvector at eigenvalue `lam` iff
`cosinePhaseWaveNonExceptionalCharPoly J K lam = 0`. -/
theorem cosinePhaseWaveNonExceptional_eigenvector_iff {N : ℕ} (hN : 5 ≤ N) (J K τ : ℝ)
    (k : Fin N) (hk0 : k.1 ≠ 0) (hk2 : k.1 ≠ 2) (hkN2 : k.1 ≠ N - 2) (lam : ℂ) :
    (∃ ξ_hat φ_hat : ℂ, (ξ_hat ≠ 0 ∨ φ_hat ≠ 0) ∧
      (fun i ↦ lam * (ξ_hat * discreteFourierMode N k i),
       fun i ↦ lam * (φ_hat * discreteFourierMode N k i)) =
        cosinePhaseWaveLinOpC N J K
          (fun j ↦ ξ_hat * discreteFourierMode N k j, fun j ↦ φ_hat * discreteFourierMode N k j)
          (fun j ↦ Complex.exp (-lam * (τ : ℂ)) * ξ_hat * discreteFourierMode N k j,
           fun j ↦ Complex.exp (-lam * (τ : ℂ)) * φ_hat * discreteFourierMode N k j)) ↔
      cosinePhaseWaveNonExceptionalCharPoly J K lam = 0 := by
  rw [exists_nonzero_cosinePhaseWaveLinOpC_mode_iff (by omega),
    cosinePhaseWaveNonExceptional_charPoly_eq hN J K τ k hk0 hk2 hkN2]

/-- Roots of `cosinePhaseWaveNonExceptionalCharPoly` are $\lambda_1 = 0$ and
$\lambda_2 = -(J+K)/2$ (Eq. (A21)). -/
theorem cosinePhaseWaveNonExceptional_roots_iff (J K : ℝ) (z : ℂ) :
    cosinePhaseWaveNonExceptionalCharPoly J K z = 0 ↔
      z = 0 ∨ z = -(((J + K : ℝ) / 2 : ℝ) : ℂ) := by
  rw [cosinePhaseWaveNonExceptionalCharPoly, mul_eq_zero, add_eq_zero_iff_eq_neg]

/-- Nonzero eigenvalue $\lambda_2 = -(J+K)/2$ of non-exceptional modes has negative real part iff
$J + K > 0$ (Eq. (A21)). -/
theorem cosinePhaseWaveNonExceptional_stable_iff (J K : ℝ) :
    (-(((J + K : ℝ) / 2 : ℝ) : ℂ)).re < 0 ↔ 0 < J + K := by
  simp only [Complex.neg_re, Complex.ofReal_re]; constructor <;> intro h <;> linarith

/-- Characteristic quasipolynomial for mode $k = 0$ of the cosine-delayed phase wave
$\Delta_{0,\mathrm{cos}}(\lambda) = \lambda^2 - \frac{JK}{4}(1 - e^{-\lambda\tau})^2$
(Eq. (A22)). -/
@[expose]
noncomputable def cosinePhaseWaveModeZeroCharPoly (J K τ : ℝ) (z : ℂ) : ℂ :=
  z ^ 2 - ((J * K : ℝ) : ℂ) / 4 * (1 - Complex.exp (-z * τ)) ^ 2

/-- Definitional unfolding of `cosinePhaseWaveModeZeroCharPoly`. -/
theorem cosinePhaseWaveModeZeroCharPoly_def (J K τ : ℝ) (z : ℂ) :
    cosinePhaseWaveModeZeroCharPoly J K τ z =
      z ^ 2 - ((J * K : ℝ) : ℂ) / 4 * (1 - Complex.exp (-z * τ)) ^ 2 := rfl

/-- $\lambda = 0$ is always a root of `cosinePhaseWaveModeZeroCharPoly`. -/
@[simp] theorem cosinePhaseWaveModeZeroCharPoly_zero (J K τ : ℝ) :
    cosinePhaseWaveModeZeroCharPoly J K τ 0 = 0 := by
  simp [cosinePhaseWaveModeZeroCharPoly_def]

/-- For $N \ge 3$ and mode $k = 0$, the modal characteristic determinant reduces to
`cosinePhaseWaveModeZeroCharPoly J K τ z` (Eq. (A22)). -/
theorem cosinePhaseWaveModeZero_charPoly_eq {N : ℕ} (hN : 3 ≤ N) (J K τ : ℝ) (z : ℂ) :
    z ^ 2 - ((J + K : ℝ) : ℂ) * (phaseWaveFourierCosSq N 0 - 1 / 2) * z +
      ((J * K : ℝ) : ℂ) *
        ((phaseWaveFourierCosSq N 0 - 1 / 2) ^ 2 -
         (Complex.exp (-z * (τ : ℂ)) * phaseWaveFourierSinSq N 0 - 1 / 2) ^ 2) =
      cosinePhaseWaveModeZeroCharPoly J K τ z := by
  rw [phaseWaveFourierCosSq_mode_zero hN, phaseWaveFourierSinSq_mode_zero hN,
    cosinePhaseWaveModeZeroCharPoly_def]
  push_cast; ring

/-- For $N \ge 3$, `cosinePhaseWaveLinOpC` at mode $k = 0$ admits a nontrivial eigenvector at
eigenvalue `lam` iff `cosinePhaseWaveModeZeroCharPoly J K τ lam = 0`. -/
theorem cosinePhaseWaveModeZero_eigenvector_iff {N : ℕ} (hN : 3 ≤ N) (J K τ : ℝ) (lam : ℂ) :
    (∃ ξ_hat φ_hat : ℂ, (ξ_hat ≠ 0 ∨ φ_hat ≠ 0) ∧
      (fun i ↦ lam * (ξ_hat * discreteFourierMode N 0 i),
       fun i ↦ lam * (φ_hat * discreteFourierMode N 0 i)) =
        cosinePhaseWaveLinOpC N J K
          (fun j ↦ ξ_hat * discreteFourierMode N 0 j, fun j ↦ φ_hat * discreteFourierMode N 0 j)
          (fun j ↦ Complex.exp (-lam * (τ : ℂ)) * ξ_hat * discreteFourierMode N 0 j,
           fun j ↦ Complex.exp (-lam * (τ : ℂ)) * φ_hat * discreteFourierMode N 0 j)) ↔
      cosinePhaseWaveModeZeroCharPoly J K τ lam = 0 := by
  rw [exists_nonzero_cosinePhaseWaveLinOpC_mode_iff hN, cosinePhaseWaveModeZero_charPoly_eq hN]

/-- Mode $k = 0$ Hopf crossings for $JK < 0$, $\omega > 0$, and $\tau > 0$ (Eq. (A23)):
$\Delta_{0,\mathrm{cos}}(\iota\omega) = 0$ holds if and only if $\omega = \sqrt{-JK}$ and
$\tau = \frac{(2n + 1)\pi}{\sqrt{-JK}}$ for some $n \in \mathbb{N}$. -/
theorem cosinePhaseWaveModeZero_hopf_iff {J K τ ω : ℝ} (hJK : J * K < 0)
    (hω : 0 < ω) (hτ : 0 < τ) :
    cosinePhaseWaveModeZeroCharPoly J K τ (Complex.I * (ω : ℂ)) = 0 ↔
      ω = Real.sqrt (-J * K) ∧ ∃ n : ℕ, τ = (2 * (n : ℝ) + 1) * Real.pi / Real.sqrt (-J * K) := by
  have hexp : Complex.exp (-(Complex.I * (ω : ℂ)) * (τ : ℂ)) =
      (Real.cos (ω * τ) : ℂ) - (Real.sin (ω * τ) : ℂ) * Complex.I := by
    have harg : -(Complex.I * (ω : ℂ)) * (τ : ℂ) = -(((ω * τ : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [harg, exp_neg_mul_I', Complex.ofReal_cos, Complex.ofReal_sin]
  have hI2 : (Complex.I * (ω : ℂ)) ^ 2 = -((ω ^ 2 : ℝ) : ℂ) := by
    calc (Complex.I * (ω : ℂ)) ^ 2 = Complex.I ^ 2 * (ω : ℂ) ^ 2 := by ring
      _ = -((ω ^ 2 : ℝ) : ℂ) := by rw [Complex.I_sq]; push_cast; ring
  have h1sub : (1 : ℂ) - ((Real.cos (ω * τ) : ℂ) - (Real.sin (ω * τ) : ℂ) * Complex.I) =
      ((1 - Real.cos (ω * τ) : ℝ) : ℂ) + (Real.sin (ω * τ) : ℂ) * Complex.I := by
    push_cast; ring
  have hre_val : (cosinePhaseWaveModeZeroCharPoly J K τ (Complex.I * (ω : ℂ))).re =
      -ω ^ 2 - J * K / 4 * ((1 - Real.cos (ω * τ)) ^ 2 - Real.sin (ω * τ) ^ 2) := by
    rw [cosinePhaseWaveModeZeroCharPoly_def, hI2, hexp, h1sub]
    simp only [sq, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.neg_re,
      Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have him_val : (cosinePhaseWaveModeZeroCharPoly J K τ (Complex.I * (ω : ℂ))).im =
      -J * K / 2 * (1 - Real.cos (ω * τ)) * Real.sin (ω * τ) := by
    rw [cosinePhaseWaveModeZeroCharPoly_def, hI2, hexp, h1sub]
    simp only [sq, Complex.add_re, Complex.add_im, Complex.sub_im, Complex.neg_im,
      Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hre_im :
      cosinePhaseWaveModeZeroCharPoly J K τ (Complex.I * (ω : ℂ)) = 0 ↔
        -ω ^ 2 - J * K / 4 * ((1 - Real.cos (ω * τ)) ^ 2 - Real.sin (ω * τ) ^ 2) = 0 ∧
          -J * K / 2 * (1 - Real.cos (ω * τ)) * Real.sin (ω * τ) = 0 := by
    rw [Complex.ext_iff, hre_val, him_val, Complex.zero_re, Complex.zero_im]
  rw [hre_im]
  have hsqrt_pos : 0 < Real.sqrt (-J * K) := Real.sqrt_pos.mpr (by linarith)
  have hsq : Real.sqrt (-J * K) ^ 2 = -J * K := Real.sq_sqrt (by linarith)
  constructor
  · rintro ⟨hre, him⟩
    have hJK_ne : J * K ≠ 0 := hJK.ne
    have hprod : (1 - Real.cos (ω * τ)) * Real.sin (ω * τ) = 0 := by
      have : (J * K / 2) * ((1 - Real.cos (ω * τ)) * Real.sin (ω * τ)) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left (by positivity [hJK_ne])
    rcases mul_eq_zero.mp hprod with hc1 | hs0
    · have hcos1 : Real.cos (ω * τ) = 1 := by linarith
      have hsin0 : Real.sin (ω * τ) = 0 := by
        have := Real.cos_sq_add_sin_sq (ω * τ); rw [hcos1] at this
        nlinarith [sq_nonneg (Real.sin (ω * τ))]
      rw [hcos1, hsin0] at hre; norm_num at hre; nlinarith
    · have hcos_cases : Real.cos (ω * τ) = 1 ∨ Real.cos (ω * τ) = -1 := by
        have := Real.cos_sq_add_sin_sq (ω * τ); rw [hs0] at this
        have h1 : (Real.cos (ω * τ) - 1) * (Real.cos (ω * τ) + 1) = 0 := by linarith
        rcases mul_eq_zero.mp h1 with h | h
        · exact Or.inl (sub_eq_zero.mp h)
        · exact Or.inr (eq_neg_of_add_eq_zero_left h)
      rcases hcos_cases with hcos1 | hcos_neg1
      · rw [hcos1, hs0] at hre; norm_num at hre; nlinarith
      · rw [hcos_neg1, hs0] at hre
        have hω_sq : ω ^ 2 = -J * K := by linarith
        have hω_eq : ω = Real.sqrt (-J * K) := by
          rw [← hω_sq, Real.sqrt_sq hω.le]
        obtain ⟨m, hm⟩ := Real.cos_eq_neg_one_iff.mp hcos_neg1
        have hm_nonneg : 0 ≤ m := by
          by_contra hlt; push Not at hlt
          have hm_le : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
          have : 0 < ω * τ := mul_pos hω hτ
          nlinarith [Real.pi_pos]
        refine ⟨hω_eq, m.toNat, ?_⟩
        have hm_cast : (m.toNat : ℝ) = (m : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hm_nonneg
        rw [hω_eq] at hm
        have hdiv : (Real.pi + (m : ℝ) * (2 * Real.pi)) / Real.sqrt (-J * K) = τ :=
          (div_eq_iff hsqrt_pos.ne').mpr (by linarith)
        rw [← hdiv, hm_cast]; ring
  · rintro ⟨rfl, n, rfl⟩
    have hωτ : Real.sqrt (-J * K) * ((2 * (n : ℝ) + 1) * Real.pi / Real.sqrt (-J * K)) =
        Real.pi + ((n : ℤ) : ℝ) * (2 * Real.pi) := by
      rw [mul_div_cancel₀ _ hsqrt_pos.ne']; push_cast; ring
    rw [hωτ, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi, Real.cos_pi, Real.sin_pi]
    constructor <;> linarith

/-- Complex first derivative $\Delta_{0,\mathrm{cos}}'(\lambda) = 2\lambda -
\frac{JK\tau}{2}(1 - e^{-\lambda\tau})e^{-\lambda\tau}$ of `cosinePhaseWaveModeZeroCharPoly`. -/
@[expose]
noncomputable def cosinePhaseWaveModeZeroCharPolyDeriv (J K τ : ℝ) (z : ℂ) : ℂ :=
  2 * z - ((J * K * τ : ℝ) : ℂ) / 2 * (1 - Complex.exp (-z * τ)) * Complex.exp (-z * τ)

/-- Definitional unfolding of `cosinePhaseWaveModeZeroCharPolyDeriv`. -/
theorem cosinePhaseWaveModeZeroCharPolyDeriv_def (J K τ : ℝ) (z : ℂ) :
    cosinePhaseWaveModeZeroCharPolyDeriv J K τ z =
      2 * z - ((J * K * τ : ℝ) : ℂ) / 2 * (1 - Complex.exp (-z * τ)) * Complex.exp (-z * τ) :=
  rfl

/-- Complex second derivative $\Delta_{0,\mathrm{cos}}''(\lambda) =
2 + \frac{JK\tau^2}{2}e^{-\lambda\tau} - JK\tau^2 e^{-2\lambda\tau}$ of
`cosinePhaseWaveModeZeroCharPoly`. -/
@[expose]
noncomputable def cosinePhaseWaveModeZeroCharPolySecondDeriv (J K τ : ℝ) (z : ℂ) : ℂ :=
  2 + ((J * K * τ ^ 2 : ℝ) : ℂ) / 2 * Complex.exp (-z * τ) -
    ((J * K * τ ^ 2 : ℝ) : ℂ) * Complex.exp (-2 * z * τ)

/-- Definitional unfolding of `cosinePhaseWaveModeZeroCharPolySecondDeriv`. -/
theorem cosinePhaseWaveModeZeroCharPolySecondDeriv_def (J K τ : ℝ) (z : ℂ) :
    cosinePhaseWaveModeZeroCharPolySecondDeriv J K τ z =
      2 + ((J * K * τ ^ 2 : ℝ) : ℂ) / 2 * Complex.exp (-z * τ) -
        ((J * K * τ ^ 2 : ℝ) : ℂ) * Complex.exp (-2 * z * τ) := rfl

/-- Complex differentiability of `cosinePhaseWaveModeZeroCharPoly`. -/
theorem hasDerivAt_cosinePhaseWaveModeZeroCharPoly (J K τ : ℝ) (z : ℂ) :
    HasDerivAt (cosinePhaseWaveModeZeroCharPoly J K τ)
      (cosinePhaseWaveModeZeroCharPolyDeriv J K τ z) z := by
  have hd1 : HasDerivAt (fun w : ℂ ↦ w ^ 2) (2 * z) z :=
    (hasDerivAt_pow 2 z).congr_deriv (by ring)
  have hdexp : HasDerivAt (fun w : ℂ ↦ Complex.exp (-w * (τ : ℂ)))
      (Complex.exp (-z * (τ : ℂ)) * -(τ : ℂ)) z :=
    (Complex.hasDerivAt_exp (-z * (τ : ℂ))).comp z
      (((hasDerivAt_id z).neg.mul_const (τ : ℂ)).congr_deriv (by ring))
  have hd2 : HasDerivAt
      (fun w : ℂ ↦ ((J * K : ℝ) : ℂ) / 4 * (1 - Complex.exp (-w * (τ : ℂ))) ^ 2)
      (((J * K : ℝ) : ℂ) / 4 *
        (2 * (1 - Complex.exp (-z * (τ : ℂ))) *
          (0 - Complex.exp (-z * (τ : ℂ)) * -(τ : ℂ)))) z := by
    have hd1sub : HasDerivAt (fun w : ℂ ↦ 1 - Complex.exp (-w * (τ : ℂ)))
        (0 - Complex.exp (-z * (τ : ℂ)) * -(τ : ℂ)) z :=
      (hasDerivAt_const z (1 : ℂ)).sub hdexp
    have hd_sq : HasDerivAt (fun w : ℂ ↦ (1 - Complex.exp (-w * (τ : ℂ))) ^ 2)
        ((2 : ℕ) * (1 - Complex.exp (-z * (τ : ℂ))) ^ (2 - 1) *
          (0 - Complex.exp (-z * (τ : ℂ)) * -(τ : ℂ))) z :=
      hd1sub.pow 2
    simpa [Nat.cast_ofNat] using hd_sq.const_mul (((J * K : ℝ) : ℂ) / 4)
  exact (hd1.sub hd2).congr_deriv (by
    rw [cosinePhaseWaveModeZeroCharPolyDeriv]; push_cast; ring)

/-- Complex differentiability of `cosinePhaseWaveModeZeroCharPolyDeriv`. -/
theorem hasDerivAt_cosinePhaseWaveModeZeroCharPolyDeriv (J K τ : ℝ) (z : ℂ) :
    HasDerivAt (cosinePhaseWaveModeZeroCharPolyDeriv J K τ)
      (cosinePhaseWaveModeZeroCharPolySecondDeriv J K τ z) z := by
  have hfun : cosinePhaseWaveModeZeroCharPolyDeriv J K τ = fun w : ℂ ↦
      2 * w - ((J * K * τ : ℝ) : ℂ) / 2 * Complex.exp (-w * τ) +
        ((J * K * τ : ℝ) : ℂ) / 2 * Complex.exp (-2 * w * τ) := by
    funext w
    have hmul : (1 - Complex.exp (-w * (τ : ℂ))) * Complex.exp (-w * (τ : ℂ)) =
        Complex.exp (-w * (τ : ℂ)) - Complex.exp (-2 * w * (τ : ℂ)) := by
      rw [sub_mul, one_mul, ← Complex.exp_add]
      congr 2; ring
    rw [cosinePhaseWaveModeZeroCharPolyDeriv,
      mul_assoc (((J * K * τ : ℝ) : ℂ) / 2), hmul]
    ring
  rw [hfun]
  have hd1 : HasDerivAt (fun w : ℂ ↦ 2 * w) 2 z := by
    simpa using (hasDerivAt_id z).const_mul (2 : ℂ)
  have hd2 : HasDerivAt (fun w : ℂ ↦ Complex.exp (-w * (τ : ℂ)))
      (Complex.exp (-z * (τ : ℂ)) * -(τ : ℂ)) z :=
    (Complex.hasDerivAt_exp (-z * (τ : ℂ))).comp z
      (((hasDerivAt_id z).neg.mul_const (τ : ℂ)).congr_deriv (by ring))
  have hd3 : HasDerivAt (fun w : ℂ ↦ Complex.exp (-2 * w * (τ : ℂ)))
      (Complex.exp (-2 * z * (τ : ℂ)) * (-2 * (τ : ℂ))) z :=
    (Complex.hasDerivAt_exp (-2 * z * (τ : ℂ))).comp z
      ((((hasDerivAt_id z).const_mul (-2 : ℂ)).mul_const (τ : ℂ)).congr_deriv (by ring))
  exact ((hd1.sub (hd2.const_mul (((J * K * τ : ℝ) : ℂ) / 2))).add
    (hd3.const_mul (((J * K * τ : ℝ) : ℂ) / 2))).congr_deriv (by
      rw [cosinePhaseWaveModeZeroCharPolySecondDeriv]; push_cast; ring)

/-- Mode $k = 0$ first derivative vanishes at $\lambda = 0$. -/
@[simp] theorem cosinePhaseWaveModeZeroCharPolyDeriv_zero (J K τ : ℝ) :
    cosinePhaseWaveModeZeroCharPolyDeriv J K τ 0 = 0 := by
  simp [cosinePhaseWaveModeZeroCharPolyDeriv]

/-- Evaluation of $\Delta_{0,\mathrm{cos}}''(0) = 2 - \frac{1}{2}JK\tau^2$. -/
@[simp] theorem cosinePhaseWaveModeZeroCharPolySecondDeriv_zero (J K τ : ℝ) :
    cosinePhaseWaveModeZeroCharPolySecondDeriv J K τ 0 =
      2 - ((J * K * τ ^ 2 : ℝ) : ℂ) / 2 := by
  simp [cosinePhaseWaveModeZeroCharPolySecondDeriv]; ring

/-- Zero-root multiplicity equivalence for mode $k = 0$ (Eq. (A24)):
$\Delta_{0,\mathrm{cos}}''(0) = 0 \iff JK\tau^2 = 4$. -/
theorem cosinePhaseWaveModeZeroCharPolySecondDeriv_zero_eq_zero_iff (J K τ : ℝ) :
    cosinePhaseWaveModeZeroCharPolySecondDeriv J K τ 0 = 0 ↔ J * K * τ ^ 2 = 4 := by
  rw [cosinePhaseWaveModeZeroCharPolySecondDeriv_zero]
  have heq : (2 : ℂ) - ((J * K * τ ^ 2 : ℝ) : ℂ) / 2 =
      (((4 - J * K * τ ^ 2) / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [heq, Complex.ofReal_eq_zero]
  constructor <;> intro h <;> linarith

/-- Zero-root multiplicity boundary for mode $k = 0$ when $JK > 0$ (Eq. (A24)): the second
derivative $\Delta_{0,\mathrm{cos}}''(0) = 2 - \frac{1}{2}JK\tau^2$ vanishes if and only if
$JK\tau^2 = 4$, and when $JK\tau^2 > 4$ ($\tau > 0$) there exists a strictly positive real
unstable root $r > 0$. -/
theorem exists_pos_root_cosinePhaseWaveModeZero_of_gt_four {J K τ : ℝ}
    (hJK : 0 < J * K) (hτ : 0 < τ) (hgt : 4 < J * K * τ ^ 2) :
    ∃ r : ℝ, 0 < r ∧ cosinePhaseWaveModeZeroCharPoly J K τ (r : ℂ) = 0 := by
  let f : ℝ → ℝ := fun r ↦ r ^ 2 - J * K / 4 * (1 - Real.exp (-r * τ)) ^ 2
  have hf_eq : ∀ r : ℝ, ((f r : ℝ) : ℂ) = cosinePhaseWaveModeZeroCharPoly J K τ (r : ℂ) := by
    intro r; rw [cosinePhaseWaveModeZeroCharPoly_def]; simp only [f]; push_cast; ring
  set c : ℝ := Real.sqrt (4 / (J * K * τ ^ 2))
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hc_lt_one : c < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by positivity) ((div_lt_one (by positivity)).mpr hgt)
  have hc_sq : c ^ 2 = 4 / (J * K * τ ^ 2) := Real.sq_sqrt (by positivity)
  have hlim : Filter.Tendsto (fun r : ℝ ↦ (Real.exp (-r * τ) - 1) / r) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (-τ)) := by
    have hd : HasDerivAt (fun r : ℝ ↦ Real.exp (-r * τ)) (-τ) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).neg.mul_const τ).exp
    convert hd.tendsto_slope_zero_right using 1
    ext r; simp; ring
  have hev : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0), (Real.exp (-r * τ) - 1) / r < -c * τ :=
    hlim (Iio_mem_nhds (by nlinarith))
  obtain ⟨r₁, hr₁_pos, hr₁_ineq⟩ :=
    (@Filter.Eventually.exists _ _ _ (nhdsWithin_Ioi_neBot le_rfl)
      (Filter.Eventually.and self_mem_nhdsWithin hev))
  have h1_sub : c * r₁ * τ < 1 - Real.exp (-r₁ * τ) := by
    have hmul := (div_lt_iff₀ hr₁_pos).mp hr₁_ineq
    linarith
  have hr₁_neg : f r₁ < 0 := by
    have hsq1 : (c * r₁ * τ) ^ 2 < (1 - Real.exp (-r₁ * τ)) ^ 2 := by
      nlinarith [mul_pos (mul_pos hc_pos hr₁_pos) hτ]
    have h4 : J * K / 4 * (c * r₁ * τ) ^ 2 = r₁ ^ 2 := by
      have hJKτ_ne : J * K * τ ^ 2 ≠ 0 := by positivity
      calc J * K / 4 * (c * r₁ * τ) ^ 2
          = (J * K * τ ^ 2 * c ^ 2) / 4 * r₁ ^ 2 := by ring
        _ = (J * K * τ ^ 2 * (4 / (J * K * τ ^ 2))) / 4 * r₁ ^ 2 := by rw [hc_sq]
        _ = r₁ ^ 2 := by rw [mul_div_cancel₀ _ hJKτ_ne]; ring
    simp only [f]; nlinarith
  let r₂ : ℝ := max (r₁ + 1) (Real.sqrt (J * K) + 2)
  have hr₁₂ : r₁ < r₂ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hexp_nonneg : 0 ≤ Real.exp (-r₂ * τ) := Real.exp_nonneg _
  have hexp_le_one : Real.exp (-r₂ * τ) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [lt_trans hr₁_pos hr₁₂])
  have hsq_le : (1 - Real.exp (-r₂ * τ)) ^ 2 ≤ 1 := by nlinarith
  have hr₂_ge : Real.sqrt (J * K) + 2 ≤ r₂ := le_max_right _ _
  have hr₂_sq : J * K < r₂ ^ 2 := by
    have hsq_JK : Real.sqrt (J * K) ^ 2 = J * K := Real.sq_sqrt hJK.le
    have hsp : 0 ≤ Real.sqrt (J * K) := Real.sqrt_nonneg _
    nlinarith
  have hr₂_pos_val : 0 < f r₂ := by simp only [f]; nlinarith
  obtain ⟨r, hr_mem, hr_root⟩ := intermediate_value_Icc hr₁₂.le
    (by unfold f; fun_prop : ContinuousOn f (Set.Icc r₁ r₂)) ⟨hr₁_neg.le, hr₂_pos_val.le⟩
  exact ⟨r, lt_of_lt_of_le hr₁_pos hr_mem.1, by rw [← hf_eq r, hr_root, Complex.ofReal_zero]⟩

/-- Characteristic quasipolynomial for modes $k = 2$ and $k = N - 2$ of the cosine-delayed
phase wave: $(\lambda + \frac{J}{4})(\lambda + \frac{K}{4}) -
JK(\frac{1}{2} + \frac{1}{4}e^{-\lambda\tau})^2$ (Eq. (A26)). -/
@[expose]
noncomputable def cosinePhaseWaveMode2CharPoly (J K τ : ℝ) (z : ℂ) : ℂ :=
  (z + (J : ℂ) / 4) * (z + (K : ℂ) / 4) -
    ((J * K : ℝ) : ℂ) * (1 / 2 + Complex.exp (-z * τ) / 4) ^ 2

/-- Definitional unfolding of `cosinePhaseWaveMode2CharPoly`. -/
theorem cosinePhaseWaveMode2CharPoly_def (J K τ : ℝ) (z : ℂ) :
    cosinePhaseWaveMode2CharPoly J K τ z =
      (z + (J : ℂ) / 4) * (z + (K : ℂ) / 4) -
        ((J * K : ℝ) : ℂ) * (1 / 2 + Complex.exp (-z * τ) / 4) ^ 2 := rfl

/-- For $N \ge 5$ and $k \in \{2, N - 2\}$, the modal characteristic determinant reduces to
`cosinePhaseWaveMode2CharPoly J K τ z` (Eqs. (A25)–(A26)). -/
theorem cosinePhaseWaveMode2_charPoly_eq {N : ℕ} (hN : 5 ≤ N) (J K τ : ℝ)
    (k : Fin N) (hk : k.1 = 2 ∨ k.1 = N - 2) (z : ℂ) :
    z ^ 2 - ((J + K : ℝ) : ℂ) * (phaseWaveFourierCosSq N k - 1 / 2) * z +
      ((J * K : ℝ) : ℂ) *
        ((phaseWaveFourierCosSq N k - 1 / 2) ^ 2 -
         (Complex.exp (-z * (τ : ℂ)) * phaseWaveFourierSinSq N k - 1 / 2) ^ 2) =
      cosinePhaseWaveMode2CharPoly J K τ z := by
  have h2N : (2 : ℕ) ≠ N - 2 := by omega
  have hN0 : N - 2 ≠ 0 := by omega
  have hcos : phaseWaveFourierCosSq N k = 1 / 4 := by
    rw [phaseWaveFourierCosSq_eq hN k]; rcases hk with h2 | hN2
    · rw [h2]; simp [h2N]
    · rw [hN2]; simp [hN0, h2N.symm]
  have hsin : phaseWaveFourierSinSq N k = -1 / 4 := by
    rw [phaseWaveFourierSinSq_eq hN k]; rcases hk with h2 | hN2
    · rw [h2]; simp [h2N]; norm_num
    · rw [hN2]; simp [hN0, h2N.symm]; norm_num
  rw [hcos, hsin, cosinePhaseWaveMode2CharPoly_def]; push_cast; ring

/-- For $N \ge 5$ and $k \in \{2, N - 2\}$, `cosinePhaseWaveLinOpC` admits a nontrivial Fourier mode
eigenvector at eigenvalue `lam` iff `cosinePhaseWaveMode2CharPoly J K τ lam = 0`. -/
theorem cosinePhaseWaveMode2_eigenvector_iff {N : ℕ} (hN : 5 ≤ N) (J K τ : ℝ)
    (k : Fin N) (hk : k.1 = 2 ∨ k.1 = N - 2) (lam : ℂ) :
    (∃ ξ_hat φ_hat : ℂ, (ξ_hat ≠ 0 ∨ φ_hat ≠ 0) ∧
      (fun i ↦ lam * (ξ_hat * discreteFourierMode N k i),
       fun i ↦ lam * (φ_hat * discreteFourierMode N k i)) =
        cosinePhaseWaveLinOpC N J K
          (fun j ↦ ξ_hat * discreteFourierMode N k j, fun j ↦ φ_hat * discreteFourierMode N k j)
          (fun j ↦ Complex.exp (-lam * (τ : ℂ)) * ξ_hat * discreteFourierMode N k j,
           fun j ↦ Complex.exp (-lam * (τ : ℂ)) * φ_hat * discreteFourierMode N k j)) ↔
      cosinePhaseWaveMode2CharPoly J K τ lam = 0 := by
  rw [exists_nonzero_cosinePhaseWaveLinOpC_mode_iff (by omega),
    cosinePhaseWaveMode2_charPoly_eq hN J K τ k hk lam]

/-- At $\tau = 0$, `cosinePhaseWaveMode2CharPoly` reduces to
$\lambda^2 + \frac{J+K}{4}\lambda - \frac{JK}{2}$ (Eq. (A27)). -/
@[simp] theorem cosinePhaseWaveMode2CharPoly_zero_delay (J K : ℝ) (z : ℂ) :
    cosinePhaseWaveMode2CharPoly J K 0 z =
      z ^ 2 + (((J + K : ℝ) / 4 : ℝ) : ℂ) * z - (((J * K : ℝ) / 2 : ℝ) : ℂ) := by
  rw [cosinePhaseWaveMode2CharPoly_def]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]; push_cast; ring

/-- Non-delayed stability criterion for modes $k = 2, N - 2$ under cosine delay (Eq. (A28)):
$J + K > 0$ and $JK < 0$. -/
theorem cosinePhaseWaveMode2_tau_zero_stable_iff (J K : ℝ) :
    (∀ z : ℂ, cosinePhaseWaveMode2CharPoly J K 0 z = 0 → z.re < 0) ↔ 0 < J + K ∧ J * K < 0 := by
  simp only [cosinePhaseWaveMode2CharPoly_zero_delay, ← phaseWaveMode2CharPoly_zero_delay]
  exact phaseWaveMode2_tau_zero_stable_iff J K

/-- Cubic polynomial in $u_c = \omega_c^2$ governing Hopf crossings of modes $k = 2, N - 2$
under cosine delay (Eq. (A29)). -/
@[expose]
def cosinePhaseWaveMode2HopfCubic (J K u : ℝ) : ℝ :=
  256 * u ^ 3 + 32 * (J ^ 2 + 8 * J * K + K ^ 2) * u ^ 2 +
    (J ^ 4 + 16 * J ^ 3 * K + 66 * J ^ 2 * K ^ 2 + 16 * J * K ^ 3 + K ^ 4) * u +
    2 * J ^ 3 * K ^ 3

/-- Definitional unfolding of `cosinePhaseWaveMode2HopfCubic`. -/
theorem cosinePhaseWaveMode2HopfCubic_def (J K u : ℝ) :
    cosinePhaseWaveMode2HopfCubic J K u =
      256 * u ^ 3 + 32 * (J ^ 2 + 8 * J * K + K ^ 2) * u ^ 2 +
        (J ^ 4 + 16 * J ^ 3 * K + 66 * J ^ 2 * K ^ 2 + 16 * J * K ^ 3 + K ^ 4) * u +
        2 * J ^ 3 * K ^ 3 := rfl

/-- Critical cosine $c_c = -1 + \sqrt{-8u_c / (JK)}$ for modes $k = 2, N - 2$ (Eq. (A30)). -/
@[expose]
noncomputable def cosinePhaseWaveMode2HopfCos (J K uc : ℝ) : ℝ :=
  -1 + Real.sqrt (-8 * uc / (J * K))

/-- Definitional unfolding of `cosinePhaseWaveMode2HopfCos`. -/
theorem cosinePhaseWaveMode2HopfCos_def (J K uc : ℝ) :
    cosinePhaseWaveMode2HopfCos J K uc = -1 + Real.sqrt (-8 * uc / (J * K)) := rfl

/-- Critical sine $s_c = -\frac{2(J + K)\omega_c}{JK(2 + c_c)}$ for modes $k = 2, N - 2$
(Eq. (A30)). -/
@[expose]
noncomputable def cosinePhaseWaveMode2HopfSin (J K ωc : ℝ) : ℝ :=
  -(2 * (J + K) * ωc) / (J * K * (2 + cosinePhaseWaveMode2HopfCos J K (ωc ^ 2)))

/-- Definitional unfolding of `cosinePhaseWaveMode2HopfSin`. -/
theorem cosinePhaseWaveMode2HopfSin_def (J K ωc : ℝ) :
    cosinePhaseWaveMode2HopfSin J K ωc =
      -(2 * (J + K) * ωc) / (J * K * (2 + cosinePhaseWaveMode2HopfCos J K (ωc ^ 2))) := rfl

/-- Real and imaginary separation of $\Delta_{2,\mathrm{cos}}(\iota\omega) = 0$. -/
theorem cosinePhaseWaveMode2CharPoly_I_mul_eq_zero_iff (J K τ ω : ℝ) :
    cosinePhaseWaveMode2CharPoly J K τ (Complex.I * (ω : ℂ)) = 0 ↔
      -ω ^ 2 - J * K / 8 * (Real.cos (ω * τ) + 1) ^ 2 = 0 ∧
        (J + K) / 4 * ω + J * K / 8 * (2 + Real.cos (ω * τ)) * Real.sin (ω * τ) = 0 := by
  have hexp : Complex.exp (-(Complex.I * (ω : ℂ)) * (τ : ℂ)) =
      (Real.cos (ω * τ) : ℂ) - (Real.sin (ω * τ) : ℂ) * Complex.I := by
    have harg : -(Complex.I * (ω : ℂ)) * (τ : ℂ) = -(((ω * τ : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [harg, exp_neg_mul_I', Complex.ofReal_cos, Complex.ofReal_sin]
  have hre_im :
      cosinePhaseWaveMode2CharPoly J K τ (Complex.I * (ω : ℂ)) = 0 ↔
        -ω ^ 2 + J * K / 16 -
          J * K / 16 * ((2 + Real.cos (ω * τ)) ^ 2 - Real.sin (ω * τ) ^ 2) = 0 ∧
        (J + K) / 4 * ω +
          J * K / 8 * (2 + Real.cos (ω * τ)) * Real.sin (ω * τ) = 0 := by
    rw [Complex.ext_iff, cosinePhaseWaveMode2CharPoly_def, hexp]
    simp only [sq, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.zero_re, Complex.zero_im,
      Complex.one_re, Complex.one_im]
    norm_num; constructor <;> rintro ⟨hre, him⟩ <;> exact ⟨by linarith, by linarith⟩
  rw [hre_im]
  have hpyth : Real.sin (ω * τ) ^ 2 = 1 - Real.cos (ω * τ) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (ω * τ)]
  rw [hpyth]
  constructor <;> rintro ⟨hre, him⟩ <;> exact ⟨by linarith, him⟩

/-- **Hopf crossing necessity for modes $k = 2, N - 2$ (Eqs. (A29)–(A30))**: any purely
imaginary root $\lambda = \iota\omega$ ($\omega > 0$, $JK \neq 0$) requires $JK < 0$,
$u_c = \omega^2$ to be a positive root of `cosinePhaseWaveMode2HopfCubic`,
$\cos(\omega\tau) = c_c$, $\sin(\omega\tau) = s_c$, and
$\tau = (\mathrm{Arg}(c_c + \iota s_c) + 2\pi n) / \omega$ for some $n \in \mathbb{Z}$. -/
theorem cosinePhaseWaveMode2_hopf_necessary {J K τ ω : ℝ} (hJK : J * K ≠ 0) (hω : 0 < ω)
    (hzero : cosinePhaseWaveMode2CharPoly J K τ (Complex.I * (ω : ℂ)) = 0) :
    let uc := ω ^ 2
    let cc := cosinePhaseWaveMode2HopfCos J K uc
    let sc := cosinePhaseWaveMode2HopfSin J K ω
    J * K < 0 ∧
      cosinePhaseWaveMode2HopfCubic J K uc = 0 ∧
      0 < 16 * uc + J ^ 2 + 8 * J * K + K ^ 2 ∧
      Real.cos (ω * τ) = cc ∧
      Real.sin (ω * τ) = sc ∧
      ∃ n : ℤ, τ = (Complex.arg ((cc : ℂ) + Complex.I * (sc : ℂ)) + 2 * Real.pi * (n : ℝ)) / ω := by
  intro uc cc sc
  obtain ⟨hRe, hIm⟩ := (cosinePhaseWaveMode2CharPoly_I_mul_eq_zero_iff J K τ ω).mp hzero
  have hc1_nonneg : 0 ≤ Real.cos (ω * τ) + 1 := by linarith [Real.neg_one_le_cos (ω * τ)]
  have hc1_ne : Real.cos (ω * τ) + 1 ≠ 0 := by
    intro h0; rw [h0] at hRe; norm_num at hRe; nlinarith
  have hJK_neg : J * K < 0 := by
    have hsq_pos : 0 < (Real.cos (ω * τ) + 1) ^ 2 := sq_pos_of_ne_zero hc1_ne
    nlinarith
  have hr_sq : (Real.cos (ω * τ) + 1) ^ 2 = -8 * uc / (J * K) := by
    have h1 : (Real.cos (ω * τ) + 1) ^ 2 * (J * K) = -8 * uc := by
      dsimp only [uc]; linarith
    rw [eq_div_iff hJK, h1]
  have hcos_eq : Real.cos (ω * τ) = cc := by
    dsimp only [cc, cosinePhaseWaveMode2HopfCos]
    rw [← hr_sq, Real.sqrt_sq hc1_nonneg]; ring
  have hc2_pos : 0 < 2 + cc := by
    have : 0 ≤ Real.sqrt (-8 * uc / (J * K)) := Real.sqrt_nonneg _
    dsimp only [cc, cosinePhaseWaveMode2HopfCos]; linarith
  have hsin_eq : Real.sin (ω * τ) = sc := by
    dsimp only [sc, cosinePhaseWaveMode2HopfSin]
    change Real.sin (ω * τ) = -(2 * (J + K) * ω) / (J * K * (2 + cc))
    have h1 : Real.sin (ω * τ) * (J * K * (2 + cc)) = -(2 * (J + K) * ω) := by
      rw [← hcos_eq]; linarith
    rw [eq_div_iff (mul_ne_zero hJK hc2_pos.ne'), h1]
  have hunit : cc ^ 2 + sc ^ 2 = 1 := by
    rw [← hcos_eq, ← hsin_eq]; exact Real.cos_sq_add_sin_sq (ω * τ)
  set r : ℝ := Real.sqrt (-8 * uc / (J * K))
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq' : r ^ 2 = -8 * uc / (J * K) :=
    Real.sq_sqrt (div_nonneg_iff.mpr (Or.inr ⟨by dsimp only [uc]; nlinarith, hJK_neg.le⟩))
  have hJ : J ≠ 0 := left_ne_zero_of_mul hJK; have hK : K ≠ 0 := right_ne_zero_of_mul hJK
  have hlin_r : 2 * J ^ 2 * K ^ 2 * r = 64 * uc ^ 2 + 4 * (J ^ 2 + 8 * J * K + K ^ 2) * uc := by
    have hu_clean : ((-1 + r) ^ 2 - 1) * (J ^ 2 * K ^ 2 * (1 + r) ^ 2) +
        4 * (J + K) ^ 2 * uc = 0 := by
      have hu1 := hunit
      change (-1 + r) ^ 2 + (-(2 * (J + K) * ω) / (J * K * (2 + (-1 + r)))) ^ 2 = 1 at hu1
      have h2r : 2 + (-1 + r) = 1 + r := by ring
      rw [h2r] at hu1
      field_simp [hJK, show 1 + r ≠ 0 by linarith] at hu1
      dsimp only [uc]; linarith
    have hr3 : r ^ 3 = (-8 * uc / (J * K)) * r := by
      calc r ^ 3 = r ^ 2 * r := by ring
        _ = (-8 * uc / (J * K)) * r := by rw [hr_sq']
    have hr4 : r ^ 4 = (-8 * uc / (J * K)) ^ 2 := by
      calc r ^ 4 = (r ^ 2) ^ 2 := by ring
        _ = (-8 * uc / (J * K)) ^ 2 := by rw [hr_sq']
    have hexp_poly : ((-1 + r) ^ 2 - 1) * (J ^ 2 * K ^ 2 * (1 + r) ^ 2) =
        J ^ 2 * K ^ 2 * (r ^ 4 - 3 * r ^ 2 - 2 * r) := by ring
    rw [hexp_poly, hr4, hr_sq'] at hu_clean
    field_simp [hJ, hK] at hu_clean ⊢; linarith
  have hbranch_pos : 0 < 16 * uc + J ^ 2 + 8 * J * K + K ^ 2 := by
    have huc_pos : 0 < uc := by dsimp only [uc]; positivity
    have hr_pos : 0 < r := by
      by_contra h0; push Not at h0
      have hr0 : r = 0 := le_antisymm h0 hr_nonneg
      rw [hr0] at hr_sq'; field_simp [hJK] at hr_sq'; linarith
    have hlhs_pos : 0 < 2 * J ^ 2 * K ^ 2 * r := by positivity
    nlinarith
  have hcubic : cosinePhaseWaveMode2HopfCubic J K uc = 0 := by
    have hsq_both : (2 * J ^ 2 * K ^ 2 * r) ^ 2 =
        (64 * uc ^ 2 + 4 * (J ^ 2 + 8 * J * K + K ^ 2) * uc) ^ 2 := by rw [hlin_r]
    have hlhs_sq : (2 * J ^ 2 * K ^ 2 * r) ^ 2 = -32 * J ^ 3 * K ^ 3 * uc := by
      calc (2 * J ^ 2 * K ^ 2 * r) ^ 2 = 4 * J ^ 4 * K ^ 4 * r ^ 2 := by ring
        _ = 4 * J ^ 4 * K ^ 4 * (-8 * uc / (J * K)) := by rw [hr_sq']
        _ = -32 * J ^ 3 * K ^ 3 * uc := by field_simp [hJ, hK]; ring
    rw [hlhs_sq] at hsq_both
    have huc_ne : uc ≠ 0 := by dsimp only [uc]; positivity
    have hfac : 16 * uc * cosinePhaseWaveMode2HopfCubic J K uc = 0 := by
      rw [cosinePhaseWaveMode2HopfCubic]; linarith
    exact (mul_eq_zero.mp hfac).resolve_left (by positivity)
  have hnorm : ‖(cc : ℂ) + Complex.I * (sc : ℂ)‖ = 1 := by
    have hsq : ‖(cc : ℂ) + Complex.I * (sc : ℂ)‖ ^ 2 = 1 := by
      rw [Complex.sq_norm]; simp [Complex.normSq_apply]; linarith
    exact (sq_eq_one_iff.mp hsq).resolve_right
      (by linarith [norm_nonneg ((cc : ℂ) + Complex.I * (sc : ℂ))])
  have hexp_arg : (cc : ℂ) + Complex.I * (sc : ℂ) =
      Complex.exp (Complex.I * ((Complex.arg ((cc : ℂ) + Complex.I * (sc : ℂ)) : ℝ) : ℂ)) := by
    have h0 := Complex.norm_mul_exp_arg_mul_I ((cc : ℂ) + Complex.I * (sc : ℂ))
    rw [hnorm, Complex.ofReal_one, one_mul] at h0
    calc (cc : ℂ) + Complex.I * (sc : ℂ)
        = Complex.exp ((Complex.arg ((cc : ℂ) + Complex.I * (sc : ℂ)) : ℂ) * Complex.I) := h0.symm
      _ = Complex.exp (Complex.I * ((Complex.arg ((cc : ℂ) + Complex.I * (sc : ℂ)) : ℝ) : ℂ)) := by
          ring_nf
  have hexp_eq : Complex.exp (Complex.I * ((ω * τ : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((Complex.arg ((cc : ℂ) + Complex.I * (sc : ℂ)) : ℝ) : ℂ)) := by
    rw [← hexp_arg, mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, hcos_eq, hsin_eq]; ring
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
  have hm_eq : Complex.I * ((ω * τ : ℝ) : ℂ) =
      Complex.I * (((Complex.arg ((cc : ℂ) + Complex.I * (sc : ℂ)) +
        2 * Real.pi * (m : ℝ) : ℝ) : ℂ)) := by
    rw [hm]; push_cast; ring
  have hm_real : ω * τ = Complex.arg ((cc : ℂ) + Complex.I * (sc : ℂ)) + 2 * Real.pi * (m : ℝ) :=
    Complex.ofReal_inj.mp (mul_left_cancel₀ Complex.I_ne_zero hm_eq)
  exact ⟨hJK_neg, hcubic, hbranch_pos, hcos_eq, hsin_eq, m, (eq_div_iff hω.ne').mpr (by linarith)⟩

/-- **Hopf crossing sufficiency for modes $k = 2, N - 2$ (Eq. (A30))**: whenever $JK < 0$,
$\omega_c > 0$ satisfies `cosinePhaseWaveMode2HopfCubic J K (ωc ^ 2) = 0` on the positive branch
$16\omega_c^2 + J^2 + 8JK + K^2 > 0$, every delay
$\tau_{c,n}^{(2)} = (\mathrm{Arg}(c_c + \iota s_c) + 2\pi n) / \omega_c$ ($n \in \mathbb{Z}$)
gives $\Delta_{2,\mathrm{cos}}(\iota\omega_c) = 0$. -/
theorem cosinePhaseWaveMode2_hopf_branch_eq_zero {J K ωc : ℝ} (hJK : J * K < 0) (hωc : 0 < ωc)
    (hcubic : cosinePhaseWaveMode2HopfCubic J K (ωc ^ 2) = 0)
    (hbranch : 0 < 16 * ωc ^ 2 + J ^ 2 + 8 * J * K + K ^ 2) (n : ℤ) :
    let cc := cosinePhaseWaveMode2HopfCos J K (ωc ^ 2)
    let sc := cosinePhaseWaveMode2HopfSin J K ωc
    cosinePhaseWaveMode2CharPoly J K
      ((Complex.arg ((cc : ℂ) + Complex.I * (sc : ℂ)) + 2 * Real.pi * (n : ℝ)) / ωc)
      (Complex.I * (ωc : ℂ)) = 0 := by
  intro cc sc
  have hJK_ne : J * K ≠ 0 := hJK.ne
  have hJ : J ≠ 0 := left_ne_zero_of_mul hJK_ne; have hK : K ≠ 0 := right_ne_zero_of_mul hJK_ne
  set uc : ℝ := ωc ^ 2
  set r : ℝ := Real.sqrt (-8 * uc / (J * K))
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = -8 * uc / (J * K) :=
    Real.sq_sqrt (div_nonneg_iff.mpr (Or.inr ⟨by dsimp only [uc]; nlinarith, hJK.le⟩))
  have hsq_eq : (2 * J ^ 2 * K ^ 2 * r) ^ 2 =
      (64 * uc ^ 2 + 4 * (J ^ 2 + 8 * J * K + K ^ 2) * uc) ^ 2 := by
    have hlhs : (2 * J ^ 2 * K ^ 2 * r) ^ 2 = -32 * J ^ 3 * K ^ 3 * uc := by
      calc (2 * J ^ 2 * K ^ 2 * r) ^ 2 = 4 * J ^ 4 * K ^ 4 * r ^ 2 := by ring
        _ = 4 * J ^ 4 * K ^ 4 * (-8 * uc / (J * K)) := by rw [hr_sq]
        _ = -32 * J ^ 3 * K ^ 3 * uc := by field_simp [hJ, hK]; ring
    rw [hlhs]
    have hfac : 16 * uc * cosinePhaseWaveMode2HopfCubic J K uc = 0 := by rw [hcubic, mul_zero]
    rw [cosinePhaseWaveMode2HopfCubic] at hfac; dsimp only [uc] at hfac ⊢; linarith
  have hlin_r : 2 * J ^ 2 * K ^ 2 * r = 64 * uc ^ 2 + 4 * (J ^ 2 + 8 * J * K + K ^ 2) * uc := by
    have h1 : 0 ≤ 2 * J ^ 2 * K ^ 2 * r := by positivity
    have h2 : 0 ≤ 64 * uc ^ 2 + 4 * (J ^ 2 + 8 * J * K + K ^ 2) * uc := by
      have hpos_br : 0 < 16 * uc + J ^ 2 + 8 * J * K + K ^ 2 := hbranch
      have hpos_uc : 0 < uc := sq_pos_of_pos hωc
      nlinarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with heq | hneg
    · exact heq
    · linarith
  have hc2_pos : 0 < 2 + cc := by dsimp only [cc, cosinePhaseWaveMode2HopfCos]; linarith
  have hunit : cc ^ 2 + sc ^ 2 = 1 := by
    dsimp only [cc, sc, cosinePhaseWaveMode2HopfCos, cosinePhaseWaveMode2HopfSin]
    have h2r : 2 + (-1 + r) = 1 + r := by ring
    change (-1 + r) ^ 2 + (-(2 * (J + K) * ωc) / (J * K * (2 + (-1 + r)))) ^ 2 = 1
    rw [h2r]
    have hr3 : r ^ 3 = (-8 * uc / (J * K)) * r := by
      calc r ^ 3 = r ^ 2 * r := by ring
        _ = (-8 * uc / (J * K)) * r := by rw [hr_sq]
    have hr4 : r ^ 4 = (-8 * uc / (J * K)) ^ 2 := by
      calc r ^ 4 = (r ^ 2) ^ 2 := by ring
        _ = (-8 * uc / (J * K)) ^ 2 := by rw [hr_sq]
    have hnum : ((-1 + r) ^ 2 - 1) * (J ^ 2 * K ^ 2 * (1 + r) ^ 2) + 4 * (J + K) ^ 2 * uc = 0 := by
      have hexp_poly : ((-1 + r) ^ 2 - 1) * (J ^ 2 * K ^ 2 * (1 + r) ^ 2) =
          J ^ 2 * K ^ 2 * (r ^ 4 - 3 * r ^ 2 - 2 * r) := by ring
      rw [hexp_poly, hr4, hr_sq]; field_simp [hJ, hK] at hlin_r ⊢; linarith
    field_simp [hJ, hK, show 1 + r ≠ 0 by linarith]; dsimp only [uc] at hnum; linarith
  set θ : ℝ := Complex.arg ((cc : ℂ) + Complex.I * (sc : ℂ))
  set τn : ℝ := (θ + 2 * Real.pi * (n : ℝ)) / ωc
  have hnorm : ‖(cc : ℂ) + Complex.I * (sc : ℂ)‖ = 1 := by
    have hsq : ‖(cc : ℂ) + Complex.I * (sc : ℂ)‖ ^ 2 = 1 := by
      rw [Complex.sq_norm]; simp [Complex.normSq_apply]; linarith
    exact (sq_eq_one_iff.mp hsq).resolve_right
      (by linarith [norm_nonneg ((cc : ℂ) + Complex.I * (sc : ℂ))])
  have hexp_arg : (cc : ℂ) + Complex.I * (sc : ℂ) =
      Complex.exp (Complex.I * (θ : ℂ)) := by
    have h := Complex.norm_mul_exp_arg_mul_I ((cc : ℂ) + Complex.I * (sc : ℂ))
    rw [hnorm, Complex.ofReal_one, one_mul] at h
    calc (cc : ℂ) + Complex.I * (sc : ℂ) = Complex.exp ((θ : ℂ) * Complex.I) := h.symm
      _ = Complex.exp (Complex.I * (θ : ℂ)) := by ring_nf
  have hωτ : ωc * τn = θ + (n : ℝ) * (2 * Real.pi) := by
    dsimp only [τn]; rw [mul_div_cancel₀ _ hωc.ne']; ring
  have hcos_n : Real.cos (ωc * τn) = cc := by
    rw [hωτ, Real.cos_add_int_mul_two_pi]; have hre := congrArg Complex.re hexp_arg
    rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I] at hre
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at hre; linarith
  have hsin_n : Real.sin (ωc * τn) = sc := by
    rw [hωτ, Real.sin_add_int_mul_two_pi]; have him := congrArg Complex.im hexp_arg
    rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I] at him
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at him; linarith
  rw [cosinePhaseWaveMode2CharPoly_I_mul_eq_zero_iff, hcos_n, hsin_n]
  refine ⟨?_, ?_⟩
  · dsimp only [cc, cosinePhaseWaveMode2HopfCos]
    have h1 : -1 + r + 1 = r := by ring
    change -ωc ^ 2 - J * K / 8 * (-1 + r + 1) ^ 2 = 0
    rw [h1, hr_sq]; dsimp only [uc]; field_simp [hJK]; ring
  · dsimp only [sc, cosinePhaseWaveMode2HopfSin]
    change (J + K) / 4 * ωc + J * K / 8 * (2 + cc) * (-(2 * (J + K) * ωc) / (J * K * (2 + cc))) = 0
    field_simp [hJK, hc2_pos.ne']; ring

end CosinePhaseWave

/-! ### 3. $\pi$ States under Cosine Delay (Section A.3) -/

section CosinePiStates

private lemma sin_sub_twoCluster_eq_zero {a b : ℝ} (ha : a = 0 ∨ a = Real.pi)
    (hb : b = 0 ∨ b = Real.pi) : Real.sin (b - a) = 0 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp

/-- Along any two-cluster $\pi$-state trajectory with $\chi_i \in \{0, \pi\}$, `cosineDelayRHS`
vanishes identically (Eq. (A34)). -/
theorem cosineDelayRHS_twoClusterTrajectory (N : ℕ) (J K xs θs ωx ωθ t τ : ℝ)
    (χ : Fin N → ℝ) (hχ : ∀ i : Fin N, χ i = 0 ∨ χ i = Real.pi) :
    cosineDelayRHS N J K
      (twoClusterState N (xs + ωx * t) (θs + ωθ * t) χ)
      (twoClusterState N (xs + ωx * (t - τ)) (θs + ωθ * (t - τ)) χ) = 0 := by
  ext i
  · simp only [cosineDelayRHS_fst, Prod.fst_zero, Pi.zero_apply, mul_eq_zero]; right
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hd : (twoClusterState N (xs + ωx * t) (θs + ωθ * t) χ).1 j -
        (twoClusterState N (xs + ωx * t) (θs + ωθ * t) χ).1 i = χ j - χ i := by
      simp [twoClusterState_fst]
    rw [hd, sin_sub_twoCluster_eq_zero (hχ i) (hχ j), zero_mul]
  · simp only [cosineDelayRHS_snd, Prod.snd_zero, Pi.zero_apply, mul_eq_zero]; right
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hd : (twoClusterState N (xs + ωx * t) (θs + ωθ * t) χ).2 j -
        (twoClusterState N (xs + ωx * t) (θs + ωθ * t) χ).2 i = χ j - χ i := by
      simp [twoClusterState_snd]
    rw [hd, sin_sub_twoCluster_eq_zero (hχ i) (hχ j), zero_mul]

/-- **Absence of active two-cluster $\pi$ states under cosine delay (Eqs. (A34)–(A35))**:
for $N \ge 1$, $\tau > 0$, and $\chi_i \in \{0, \pi\}$, a rotating two-cluster trajectory is a
global classical solution of `cosineDelayRHS N J K` if and only if $\omega_x = 0$ and
$\omega_\theta = 0$. -/
theorem cosineTwoClusterTrajectory_isGlobalSol_iff {N : ℕ} (hN : 1 ≤ N) {τ : ℝ} (_hτ : 0 < τ)
    (J K xs θs ωx ωθ : ℝ) (χ : Fin N → ℝ) (hχ : ∀ i : Fin N, χ i = 0 ∨ χ i = Real.pi) :
    ODE.IsGlobalConstantDelaySol τ (fun _ cur del ↦ cosineDelayRHS N J K cur del)
      (fun t ↦ twoClusterState N (xs + ωx * t) (θs + ωθ * t) χ)
      (fun t ↦ twoClusterState N (xs + ωx * t) (θs + ωθ * t) χ) ↔
      ωx = 0 ∧ ωθ = 0 := by
  let traj : ℝ → SwarmState N := fun t ↦ twoClusterState N (xs + ωx * t) (θs + ωθ * t) χ
  have hcont : Continuous traj := by
    refine Continuous.prodMk (continuous_pi fun i ↦ ?_) (continuous_pi fun i ↦ ?_) <;> fun_prop
  have hderiv : ∀ t : ℝ, HasDerivAt traj (fun _ ↦ ωx, fun _ ↦ ωθ) t := by
    intro t
    refine HasDerivAt.prodMk (hasDerivAt_pi.mpr fun i ↦ ?_) (hasDerivAt_pi.mpr fun i ↦ ?_)
    · simpa [traj] using (((hasDerivAt_id' t).const_mul ωx).const_add xs).add_const (χ i)
    · simpa [traj] using (((hasDerivAt_id' t).const_mul ωθ).const_add θs).add_const (χ i)
  let i₀ : Fin N := ⟨0, hN⟩
  constructor
  · intro hsol
    have hd1 := hsol.hasDerivAt (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num)
    have hd2 := hderiv 1
    have heq := hd2.unique hd1
    change (fun _ ↦ ωx, fun _ ↦ ωθ) = cosineDelayRHS N J K (traj 1) (traj (1 - τ)) at heq
    rw [cosineDelayRHS_twoClusterTrajectory N J K xs θs ωx ωθ 1 τ χ hχ] at heq
    exact ⟨congrFun (congrArg Prod.fst heq) i₀, congrFun (congrArg Prod.snd heq) i₀⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨Set.eqOn_refl _ _, hcont.continuousOn, fun t _ ↦ ?_⟩
    convert hderiv t using 1
    dsimp only
    rw [cosineDelayRHS_twoClusterTrajectory N J K xs θs 0 0 t τ χ hχ]; rfl

/-- Linearized discrete operator around a static two-cluster $\pi$ equilibrium
$x_i^* = x_s + \chi_i$, $\theta_i^* = \theta_s + \chi_i$ ($\chi_i \in \{0, \pi\}$) for
`cosineDelayRHS` (Eq. (A37)). -/
@[expose]
noncomputable def cosineStaticPiLinOp (N : ℕ) (J K : ℝ) (dcur _ddel : SwarmState N) :
    SwarmState N :=
  (fun i ↦ (J / (N : ℝ)) * ∑ j : Fin N, (dcur.1 j - dcur.1 i),
   fun i ↦ (K / (N : ℝ)) * ∑ j : Fin N, (dcur.2 j - dcur.2 i))

/-- Definitional unfolding of `cosineStaticPiLinOp`. -/
theorem cosineStaticPiLinOp_def (N : ℕ) (J K : ℝ) (dcur ddel : SwarmState N) :
    cosineStaticPiLinOp N J K dcur ddel =
      (fun i ↦ (J / (N : ℝ)) * ∑ j : Fin N, (dcur.1 j - dcur.1 i),
       fun i ↦ (K / (N : ℝ)) * ∑ j : Fin N, (dcur.2 j - dcur.2 i)) := rfl

/-- Spatial component of `cosineStaticPiLinOp`. -/
@[simp] theorem cosineStaticPiLinOp_fst (N : ℕ) (J K : ℝ) (dcur ddel : SwarmState N) (i : Fin N) :
    (cosineStaticPiLinOp N J K dcur ddel).1 i =
      (J / (N : ℝ)) * ∑ j : Fin N, (dcur.1 j - dcur.1 i) := rfl

/-- Phase component of `cosineStaticPiLinOp`. -/
@[simp] theorem cosineStaticPiLinOp_snd (N : ℕ) (J K : ℝ) (dcur ddel : SwarmState N) (i : Fin N) :
    (cosineStaticPiLinOp N J K dcur ddel).2 i =
      (K / (N : ℝ)) * ∑ j : Fin N, (dcur.2 j - dcur.2 i) := rfl

/-- Continuous linear map packaging `cosineStaticPiLinOp N J K`. -/
@[expose]
noncomputable def cosineStaticPiLinCLM (N : ℕ) (J K : ℝ) :
    SwarmState N × SwarmState N →L[ℝ] SwarmState N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ cosineStaticPiLinOp N J K p.1 p.2
      map_add' := fun p q ↦ by
        ext i <;> simp only [cosineStaticPiLinOp_fst, cosineStaticPiLinOp_snd, Prod.fst_add,
          Prod.snd_add, Pi.add_apply, ← Finset.sum_add_distrib, ← mul_add] <;>
          congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ by ring
      map_smul' := fun r p ↦ by
        ext i <;> simp only [cosineStaticPiLinOp_fst, cosineStaticPiLinOp_snd, Prod.smul_fst,
          Prod.smul_snd, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum] <;>
          refine Finset.sum_congr rfl fun j _ ↦ by ring }

/-- Evaluation of `cosineStaticPiLinCLM` on `(dcur, ddel)`. -/
@[simp] theorem cosineStaticPiLinCLM_apply (N : ℕ) (J K : ℝ) (dcur ddel : SwarmState N) :
    cosineStaticPiLinCLM N J K (dcur, ddel) = cosineStaticPiLinOp N J K dcur ddel := rfl

private lemma cos_sq_twoCluster_diff {a b : ℝ} (ha : a = 0 ∨ a = Real.pi)
    (hb : b = 0 ∨ b = Real.pi) : Real.cos (b - a) ^ 2 = 1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp

private lemma sin_sq_twoCluster_diff {a b : ℝ} (ha : a = 0 ∨ a = Real.pi)
    (hb : b = 0 ∨ b = Real.pi) : Real.sin (b - a) ^ 2 = 0 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp

/-- The total Fréchet derivative of `cosineDelayRHS N J K` at any static two-cluster $\pi$
equilibrium `(twoClusterState N xs θs χ, twoClusterState N xs θs χ)` is
`cosineStaticPiLinCLM N J K` (Eq. (A37)). -/
theorem hasFDerivAt_cosineDelayRHS_staticPi (N : ℕ) (J K xs θs : ℝ) (χ : Fin N → ℝ)
    (hχ : ∀ i : Fin N, χ i = 0 ∨ χ i = Real.pi) :
    HasFDerivAt (fun p : SwarmState N × SwarmState N ↦ cosineDelayRHS N J K p.1 p.2)
      (cosineStaticPiLinCLM N J K)
      (twoClusterState N xs θs χ, twoClusterState N xs θs χ) := by
  let x₀ := (twoClusterState N xs θs χ, twoClusterState N xs θs χ)
  let fstN := ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin N → ℝ)
  let sndN := ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin N → ℝ)
  let fstS := ContinuousLinearMap.fst ℝ (SwarmState N) (SwarmState N)
  let sndS := ContinuousLinearMap.snd ℝ (SwarmState N) (SwarmState N)
  have hf1 : HasFDerivAt
      (fun p : SwarmState N × SwarmState N ↦ fun i : Fin N ↦
        (J / (N : ℝ)) * ∑ j : Fin N,
          Real.sin (((fstN.comp fstS) p j) - ((fstN.comp fstS) p i)) *
            Real.cos (((sndN.comp sndS) p j) - ((sndN.comp fstS) p i)))
      ((fstN.comp (cosineStaticPiLinCLM N J K))) x₀ := by
    refine ((hasFDerivAt_pi (𝕜 := ℝ)
      (φ := fun (i : Fin N) (p : SwarmState N × SwarmState N) ↦
        (J / (N : ℝ)) * ∑ j : Fin N,
          Real.sin (((fstN.comp fstS) p j) - ((fstN.comp fstS) p i)) *
            Real.cos (((sndN.comp sndS) p j) - ((sndN.comp fstS) p i)))
      (φ' := fun i ↦ (ContinuousLinearMap.proj i).comp
        (fstN.comp (cosineStaticPiLinCLM N J K)))).mpr fun i ↦ ?_).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ rfl)
    have hsum := HasFDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦
      hasFDerivAt_sin_mul_cos_coord'
        ((ContinuousLinearMap.proj j).comp (fstN.comp fstS) -
          (ContinuousLinearMap.proj i).comp (fstN.comp fstS))
        ((ContinuousLinearMap.proj j).comp (sndN.comp sndS) -
          (ContinuousLinearMap.proj i).comp (sndN.comp fstS))
        x₀ (χ j - χ i)
        (by simp [x₀, fstN, fstS, twoClusterState_fst])
        (by simp [x₀, sndN, fstS, sndS, twoClusterState_snd])
    convert (hsum.const_mul (J / (N : ℝ))).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      using 1
    · ext p; simp
    · simp only [smul_apply, sum_apply, sub_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, cos_sq_twoCluster_diff (hχ i) (hχ _),
        sin_sq_twoCluster_diff (hχ i) (hχ _), one_mul, zero_mul, sub_zero]
      change _ = (cosineStaticPiLinOp N J K v.1 v.2).1 i; rw [cosineStaticPiLinOp_fst]; rfl
  have hf2 : HasFDerivAt
      (fun p : SwarmState N × SwarmState N ↦ fun i : Fin N ↦
        (K / (N : ℝ)) * ∑ j : Fin N,
          Real.sin (((sndN.comp fstS) p j) - ((sndN.comp fstS) p i)) *
            Real.cos (((fstN.comp sndS) p j) - ((fstN.comp fstS) p i)))
      ((sndN.comp (cosineStaticPiLinCLM N J K))) x₀ := by
    refine ((hasFDerivAt_pi (𝕜 := ℝ)
      (φ := fun (i : Fin N) (p : SwarmState N × SwarmState N) ↦
        (K / (N : ℝ)) * ∑ j : Fin N,
          Real.sin (((sndN.comp fstS) p j) - ((sndN.comp fstS) p i)) *
            Real.cos (((fstN.comp sndS) p j) - ((fstN.comp fstS) p i)))
      (φ' := fun i ↦ (ContinuousLinearMap.proj i).comp
        (sndN.comp (cosineStaticPiLinCLM N J K)))).mpr fun i ↦ ?_).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ rfl)
    have hsum := HasFDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦
      hasFDerivAt_sin_mul_cos_coord'
        ((ContinuousLinearMap.proj j).comp (sndN.comp fstS) -
          (ContinuousLinearMap.proj i).comp (sndN.comp fstS))
        ((ContinuousLinearMap.proj j).comp (fstN.comp sndS) -
          (ContinuousLinearMap.proj i).comp (fstN.comp fstS))
        x₀ (χ j - χ i)
        (by simp [x₀, sndN, fstS, twoClusterState_snd])
        (by simp [x₀, fstN, fstS, sndS, twoClusterState_fst])
    convert (hsum.const_mul (K / (N : ℝ))).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      using 1
    · ext p; simp
    · simp only [smul_apply, sum_apply, sub_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, cos_sq_twoCluster_diff (hχ i) (hχ _),
        sin_sq_twoCluster_diff (hχ i) (hχ _), one_mul, zero_mul, sub_zero]
      change _ = (cosineStaticPiLinOp N J K v.1 v.2).2 i; rw [cosineStaticPiLinOp_snd]; rfl
  have hfun : (fun p : SwarmState N × SwarmState N ↦ cosineDelayRHS N J K p.1 p.2) =
      fun p ↦ (fun i ↦ (J / (N : ℝ)) * ∑ j : Fin N,
          Real.sin (((fstN.comp fstS) p j) - ((fstN.comp fstS) p i)) *
            Real.cos (((sndN.comp sndS) p j) - ((sndN.comp fstS) p i)),
        fun i ↦ (K / (N : ℝ)) * ∑ j : Fin N,
          Real.sin (((sndN.comp fstS) p j) - ((sndN.comp fstS) p i)) *
            Real.cos (((fstN.comp sndS) p j) - ((fstN.comp fstS) p i))) := by
    ext p i <;> simp [cosineDelayRHS_fst, cosineDelayRHS_snd, fstN, sndN, fstS, sndS]
  rw [hfun]; exact (hf1.prodMk hf2).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)

/-- Nonuniform-mode reduction for `cosineStaticPiLinOp` (Eqs. (A38)–(A39)): on zero-mean
perturbations ($\sum_j \xi_j = 0$, $\sum_j \eta_j = 0$) with $N \ge 1$, the eigenvalues are
$\lambda_x = -J$ and $\lambda_\theta = -K$. -/
theorem cosineStaticPiLinOp_nonuniform {N : ℕ} (hN : 1 ≤ N) (J K : ℝ) (dcur ddel : SwarmState N)
    (hcur1 : ∑ j : Fin N, dcur.1 j = 0) (hcur2 : ∑ j : Fin N, dcur.2 j = 0) :
    cosineStaticPiLinOp N J K dcur ddel =
      (fun i ↦ -J * dcur.1 i, fun i ↦ -K * dcur.2 i) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext i
  · simp only [cosineStaticPiLinOp_fst, Finset.sum_sub_distrib, hcur1, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, zero_sub]
    calc (J / (N : ℝ)) * -((N : ℝ) * dcur.1 i)
        = -(((N : ℝ) * J / (N : ℝ)) * dcur.1 i) := by ring
      _ = -J * dcur.1 i := by rw [mul_div_cancel_left₀ _ hN_ne]; ring
  · simp only [cosineStaticPiLinOp_snd, Finset.sum_sub_distrib, hcur2, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, zero_sub]
    calc (K / (N : ℝ)) * -((N : ℝ) * dcur.2 i)
        = -(((N : ℝ) * K / (N : ℝ)) * dcur.2 i) := by ring
      _ = -K * dcur.2 i := by rw [mul_div_cancel_left₀ _ hN_ne]; ring

/-- Linear stability criterion for the static $\pi$ state under cosine delay (Eq. (A39)):
for $N \ge 1$, the nonuniform eigenvalues $\lambda_x = -J$ and $\lambda_\theta = -K$ of
`cosineStaticPiLinOp` satisfy $\lambda_x < 0$ and $\lambda_\theta < 0$ if and only if
$J > 0$ and $K > 0$. -/
theorem cosineStaticPi_nonuniform_stable_iff {N : ℕ} (hN : 1 ≤ N) (J K : ℝ) :
    (∀ dcur ddel : SwarmState N,
      (∑ j : Fin N, dcur.1 j = 0) → (∑ j : Fin N, dcur.2 j = 0) →
      cosineStaticPiLinOp N J K dcur ddel =
        (fun i ↦ -J * dcur.1 i, fun i ↦ -K * dcur.2 i)) ∧
      (-J < 0 ∧ -K < 0) ↔ 0 < J ∧ 0 < K := by
  refine ⟨fun ⟨_, h⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨hJ, hK⟩ ↦ ?_⟩
  exact ⟨fun dcur ddel h1 h2 ↦ cosineStaticPiLinOp_nonuniform hN J K dcur ddel h1 h2,
    ⟨by linarith, by linarith⟩⟩

end CosinePiStates

end Papers.arxiv_2605_11713
