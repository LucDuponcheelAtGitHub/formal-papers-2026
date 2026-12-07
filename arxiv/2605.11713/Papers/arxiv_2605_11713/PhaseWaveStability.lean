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

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2605_11713.Model

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Linear Stability of the Phase Wave State in 1D Swarmalators with Asymmetric Delay

Formalization of Section III.B.2 (*"Stability of the phase wave"*, Eqs. (37)–(55)) of Tchinda
Djeudjo, Sar, and Carletti (2026), *"The role of asymmetric time delay and its structure in 1D
swarmalators"* (`arXiv:2605.11713v1`), proved under standard Lean axioms:

1. **Steady-state property**: `phaseWaveState_steady` proves that
   $x_i^* = \theta_i^* = 2\pi i / N$ is a steady state of `sineDelayZeroFreqRHS` for all $N$.
2. **Linearized operator & Fréchet derivative**:
   `phaseWaveLinOp` and `phaseWaveLinCLM` define the discrete linearized operator around
   `phaseWaveState N`, and `hasFDerivAt_sineDelayZeroFreqRHS_phaseWaveState` proves it equals
   the total Fréchet derivative of `sineDelayZeroFreqRHS` at `(phaseWaveState N, phaseWaveState N)`.
3. **Discrete Fourier sums & modal decoupling (Eqs. (46)–(51))**:
   Closed-form evaluation of $S_k^c$ (`phaseWaveFourierCosSq_eq`) and $S_k^s$
   (`phaseWaveFourierSinSq_eq`) for $N \ge 5$, average identity `sum_cos_sq_phaseWave_diff`, and
   modal action on `discreteFourierMode`.
4. **Mode stability & Hopf boundary (Eqs. (61)–(78))**:
   Non-exceptional modes ($k \neq 0, 2, N-2$, `phaseWaveNonExceptional_stable_iff`), mode $k = 0$
   Lambert $W$ branch characterization, and modes $k = 2, N-2$ ($\tau = 0$ stability, zero crossing
   $JK = 0$, Hopf frequency $\omega_c$, and principal critical delay $\tau_c(J, K)$).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_11713

/-! ### 1. Roots-of-Unity Sums and Steady-State Property -/

section SteadyState

private lemma sum_fin_exp_two_pi_mul_div_of_dvd {N : ℕ} {k : ℤ} (hdvd : (N : ℤ) ∣ k) :
    (∑ j : Fin N, Complex.exp (Complex.I *
      ((2 * Real.pi * (k : ℝ) * (j : ℝ) / (N : ℝ) : ℝ) : ℂ))) = (N : ℂ) := by
  by_cases hN : N = 0
  · subst hN; simp
  · obtain ⟨m, rfl⟩ := hdvd; have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    have hterm : ∀ j : Fin N, Complex.exp (Complex.I *
        ((2 * Real.pi * (((N : ℤ) * m : ℤ) : ℝ) * (j : ℝ) / (N : ℝ) : ℝ) : ℂ)) = 1 := by
      intro j
      have harg : Complex.I *
          ((2 * Real.pi * (((N : ℤ) * m : ℤ) : ℝ) * (j : ℝ) / (N : ℝ) : ℝ) : ℂ) =
          ((m * (j : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; field_simp [hNc]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

private lemma sum_fin_exp_two_pi_mul_div_eq_zero {N : ℕ} {k : ℤ} (hk : ¬ (N : ℤ) ∣ k) :
    (∑ j : Fin N, Complex.exp (Complex.I *
      ((2 * Real.pi * (k : ℝ) * (j : ℝ) / (N : ℝ) : ℝ) : ℂ))) = 0 := by
  by_cases hN : N = 0
  · subst hN; simp
  · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    let z : ℂ := Complex.exp (Complex.I * ((2 * Real.pi * (k : ℝ) / (N : ℝ) : ℝ) : ℂ))
    have hterm : (∑ j : Fin N, Complex.exp (Complex.I *
        ((2 * Real.pi * (k : ℝ) * (j : ℝ) / (N : ℝ) : ℝ) : ℂ))) = ∑ j ∈ Finset.range N, z ^ j := by
      rw [← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [z]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hzN : z ^ N = 1 := by
      dsimp only [z]; rw [← Complex.exp_nat_mul]
      have harg : (N : ℂ) * (Complex.I * ((2 * Real.pi * (k : ℝ) / (N : ℝ) : ℝ) : ℂ)) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; field_simp [hNc]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have hz_ne : z ≠ 1 := by
      intro hz1; obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hz1
      have hmul : Complex.I * ((2 * Real.pi * (k : ℝ) / (N : ℝ) : ℝ) : ℂ) =
          Complex.I * (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by rw [hm]; push_cast; ring
      have hdiv := (div_eq_iff hN_pos.ne').mp
        (Complex.ofReal_inj.mp (mul_left_cancel₀ Complex.I_ne_zero hmul))
      have hm_int : (k : ℝ) = ((N : ℤ) * m : ℤ) := by
        push_cast; exact mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)
      exact hk ⟨m, Int.cast_inj.mp hm_int⟩
    have hgeom := geom_sum_mul z N; rw [hzN, sub_self, mul_eq_zero] at hgeom
    rw [hterm]; exact hgeom.resolve_right (sub_ne_zero.mpr hz_ne)

private lemma sum_fin_sin_cos_phaseWave_eq_zero (N : ℕ) (i : Fin N) :
    (∑ j : Fin N, Real.sin ((phaseWaveState N).1 j - (phaseWaveState N).1 i) *
      Real.cos ((phaseWaveState N).2 j - (phaseWaveState N).2 i)) = 0 := by
  have hrew : (∑ j : Fin N, Real.sin ((phaseWaveState N).1 j - (phaseWaveState N).1 i) *
      Real.cos ((phaseWaveState N).2 j - (phaseWaveState N).2 i)) =
      (1 / 2 : ℝ) * ∑ j : Fin N,
        Real.sin (2 * ((phaseWaveState N).1 j - (phaseWaveState N).1 i)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [phaseWaveState_fst, phaseWaveState_snd, Real.sin_two_mul]; ring
  rw [hrew, mul_eq_zero]; right
  by_cases hN3 : N < 3
  · interval_cases N
    · exact Fin.elim0 i
    · fin_cases i; simp [phaseWaveState_fst]
    · fin_cases i <;> simp [Fin.sum_univ_two, phaseWaveState_fst, Real.sin_two_pi]
  · have hndvd : ¬ (N : ℤ) ∣ (2 : ℤ) := by
      intro hdvd; have hle : N ≤ 2 := Nat.le_of_dvd (by decide) (Int.ofNat_dvd.mp hdvd); omega
    have hcsum : (∑ j : Fin N, Complex.exp (Complex.I *
        ((2 * ((phaseWaveState N).1 j - (phaseWaveState N).1 i) : ℝ) : ℂ))) = 0 := by
      have hfact : (∑ j : Fin N, Complex.exp (Complex.I *
          ((2 * ((phaseWaveState N).1 j - (phaseWaveState N).1 i) : ℝ) : ℂ))) =
          Complex.exp (-Complex.I * ((4 * Real.pi * (i : ℝ) / (N : ℝ) : ℝ) : ℂ)) *
            ∑ j : Fin N, Complex.exp (Complex.I *
              ((2 * Real.pi * ((2 : ℤ) : ℝ) * (j : ℝ) / (N : ℝ) : ℝ) : ℂ)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Complex.exp_add]; congr 1
        simp only [phaseWaveState_fst, Int.cast_ofNat]; push_cast; ring
      rw [hfact, sum_fin_exp_two_pi_mul_div_eq_zero hndvd, mul_zero]
    have him := congrArg Complex.im hcsum; rw [Complex.im_sum] at him
    have hterm_im : ∀ j : Fin N, (Complex.exp (Complex.I *
        ((2 * ((phaseWaveState N).1 j - (phaseWaveState N).1 i) : ℝ) : ℂ))).im =
        Real.sin (2 * ((phaseWaveState N).1 j - (phaseWaveState N).1 i)) := fun j ↦ by
      rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]
    simp_rw [hterm_im] at him; exact him

/-- Proposition (Section III.B.2): the phase wave state
$x_i^* = \theta_i^* = 2\pi i / N$ is a steady state of `sineDelayZeroFreqRHS` for all $N$. -/
theorem phaseWaveState_steady (N : ℕ) (J K : ℝ) :
    sineDelayZeroFreqRHS N J K (phaseWaveState N) (phaseWaveState N) = 0 := by
  have h12 : (phaseWaveState N).2 = (phaseWaveState N).1 := rfl
  ext i <;> simp only [sineDelayZeroFreqRHS_fst, sineDelayZeroFreqRHS_snd, Prod.fst_zero,
    Prod.snd_zero, Pi.zero_apply]
  · rw [sum_fin_sin_cos_phaseWave_eq_zero, mul_zero]
  · have hsum2 : (∑ j : Fin N, Real.sin ((phaseWaveState N).2 j - (phaseWaveState N).2 i) *
        Real.cos ((phaseWaveState N).1 j - (phaseWaveState N).1 i)) = 0 := by
      rw [h12]; exact sum_fin_sin_cos_phaseWave_eq_zero N i
    rw [hsum2, mul_zero]

end SteadyState

/-! ### 2. Linearized Discrete Operator and Fréchet Derivative -/

section Linearization

/-- Linearized discrete operator around `phaseWaveState N` (Eqs. (43)–(44)). -/
@[expose]
noncomputable def phaseWaveLinOp (N : ℕ) (J K : ℝ) (dcur ddel : SwarmState N) : SwarmState N :=
  (fun i ↦ (J / (N : ℝ)) * ∑ j : Fin N,
     (Real.cos (2 * Real.pi * ((j : ℝ) - (i : ℝ)) / (N : ℝ)) ^ 2 * (ddel.1 j - dcur.1 i) -
      Real.sin (2 * Real.pi * ((j : ℝ) - (i : ℝ)) / (N : ℝ)) ^ 2 * (dcur.2 j - dcur.2 i)),
   fun i ↦ (K / (N : ℝ)) * ∑ j : Fin N,
     (Real.cos (2 * Real.pi * ((j : ℝ) - (i : ℝ)) / (N : ℝ)) ^ 2 * (ddel.2 j - dcur.2 i) -
      Real.sin (2 * Real.pi * ((j : ℝ) - (i : ℝ)) / (N : ℝ)) ^ 2 * (dcur.1 j - dcur.1 i)))

/-- Definitional unfolding of `phaseWaveLinOp`. -/
theorem phaseWaveLinOp_def (N : ℕ) (J K : ℝ) (dcur ddel : SwarmState N) :
    phaseWaveLinOp N J K dcur ddel =
      ((fun i : Fin N ↦ (J / (N : ℝ)) * ∑ j : Fin N,
         (Real.cos (2 * Real.pi * ((j : ℝ) - (i : ℝ)) / (N : ℝ)) ^ 2 * (ddel.1 j - dcur.1 i) -
          Real.sin (2 * Real.pi * ((j : ℝ) - (i : ℝ)) / (N : ℝ)) ^ 2 * (dcur.2 j - dcur.2 i)),
        fun i : Fin N ↦ (K / (N : ℝ)) * ∑ j : Fin N,
         (Real.cos (2 * Real.pi * ((j : ℝ) - (i : ℝ)) / (N : ℝ)) ^ 2 * (ddel.2 j - dcur.2 i) -
          Real.sin (2 * Real.pi * ((j : ℝ) - (i : ℝ)) / (N : ℝ)) ^ 2 * (dcur.1 j - dcur.1 i))) :
        SwarmState N) := rfl

/-- Spatial component of `phaseWaveLinOp`. -/
@[simp] theorem phaseWaveLinOp_fst (N : ℕ) (J K : ℝ) (dcur ddel : SwarmState N) (i : Fin N) :
    (phaseWaveLinOp N J K dcur ddel).1 i = (J / (N : ℝ)) * ∑ j : Fin N,
      (Real.cos (2 * Real.pi * ((j : ℝ) - (i : ℝ)) / (N : ℝ)) ^ 2 * (ddel.1 j - dcur.1 i) -
       Real.sin (2 * Real.pi * ((j : ℝ) - (i : ℝ)) / (N : ℝ)) ^ 2 * (dcur.2 j - dcur.2 i)) := rfl

/-- Phase component of `phaseWaveLinOp`. -/
@[simp] theorem phaseWaveLinOp_snd (N : ℕ) (J K : ℝ) (dcur ddel : SwarmState N) (i : Fin N) :
    (phaseWaveLinOp N J K dcur ddel).2 i = (K / (N : ℝ)) * ∑ j : Fin N,
      (Real.cos (2 * Real.pi * ((j : ℝ) - (i : ℝ)) / (N : ℝ)) ^ 2 * (ddel.2 j - dcur.2 i) -
       Real.sin (2 * Real.pi * ((j : ℝ) - (i : ℝ)) / (N : ℝ)) ^ 2 * (dcur.1 j - dcur.1 i)) := rfl

/-- `phaseWaveLinOp` vanishes on `(0, 0)`. -/
@[simp] theorem phaseWaveLinOp_zero (N : ℕ) (J K : ℝ) : phaseWaveLinOp N J K 0 0 = 0 := by
  ext i <;> simp

/-- Continuous linear map packaging `phaseWaveLinOp N J K` on `SwarmState N × SwarmState N`. -/
@[expose]
noncomputable def phaseWaveLinCLM (N : ℕ) (J K : ℝ) :
    SwarmState N × SwarmState N →L[ℝ] SwarmState N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ phaseWaveLinOp N J K p.1 p.2
      map_add' := fun p q ↦ by
        ext i <;> simp only [phaseWaveLinOp_fst, phaseWaveLinOp_snd, Prod.fst_add, Prod.snd_add,
          Pi.add_apply, ← Finset.sum_add_distrib, ← mul_add] <;> congr 1 <;>
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      map_smul' := fun r p ↦ by
        ext i <;> simp only [phaseWaveLinOp_fst, phaseWaveLinOp_snd, Prod.smul_fst, Prod.smul_snd,
          Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum] <;>
          refine Finset.sum_congr rfl fun j _ ↦ by ring }

/-- Evaluation of `phaseWaveLinCLM` on `(dcur, ddel)`. -/
@[simp] theorem phaseWaveLinCLM_apply (N : ℕ) (J K : ℝ) (dcur ddel : SwarmState N) :
    phaseWaveLinCLM N J K (dcur, ddel) = phaseWaveLinOp N J K dcur ddel := rfl

private lemma hasFDerivAt_sin_mul_cos_coord {N : ℕ}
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

private lemma hasFDerivAt_phaseWaveComp {N : ℕ} (c : ℝ)
    (P₁ P₂ Q₁ D : SwarmState N × SwarmState N →L[ℝ] (Fin N → ℝ))
    (x₀ : SwarmState N × SwarmState N)
    (hP₁ : ∀ j : Fin N, P₁ x₀ j = 2 * Real.pi * (j : ℝ) / (N : ℝ))
    (hP₂ : ∀ j : Fin N, P₂ x₀ j = 2 * Real.pi * (j : ℝ) / (N : ℝ))
    (hQ₁ : ∀ j : Fin N, Q₁ x₀ j = 2 * Real.pi * (j : ℝ) / (N : ℝ))
    (hD : ∀ (v : SwarmState N × SwarmState N) (i : Fin N),
      D v i = (c / (N : ℝ)) * ∑ j : Fin N,
        (Real.cos (2 * Real.pi * ((j : ℝ) - (i : ℝ)) / (N : ℝ)) ^ 2 * (P₂ v j - P₁ v i) -
         Real.sin (2 * Real.pi * ((j : ℝ) - (i : ℝ)) / (N : ℝ)) ^ 2 * (Q₁ v j - Q₁ v i))) :
    HasFDerivAt
      (fun p : SwarmState N × SwarmState N ↦ fun i : Fin N ↦
        (c / (N : ℝ)) * ∑ j : Fin N,
          Real.sin (P₂ p j - P₁ p i) * Real.cos (Q₁ p j - Q₁ p i)) D x₀ := by
  refine ((hasFDerivAt_pi (𝕜 := ℝ)
    (φ := fun (i : Fin N) (p : SwarmState N × SwarmState N) ↦
      (c / (N : ℝ)) * ∑ j : Fin N, Real.sin (P₂ p j - P₁ p i) * Real.cos (Q₁ p j - Q₁ p i))
    (φ' := fun i ↦ (ContinuousLinearMap.proj i).comp D)).mpr fun i ↦ ?_).congr_fderiv
    (ContinuousLinearMap.ext fun _ ↦ rfl)
  have hsum := HasFDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦
    hasFDerivAt_sin_mul_cos_coord
      ((ContinuousLinearMap.proj j).comp P₂ - (ContinuousLinearMap.proj i).comp P₁)
      ((ContinuousLinearMap.proj j).comp Q₁ - (ContinuousLinearMap.proj i).comp Q₁)
      x₀ (2 * Real.pi * ((j : ℝ) - (i : ℝ)) / (N : ℝ))
      (by simp [hP₂ j, hP₁ i]; ring) (by simp [hQ₁ j, hQ₁ i]; ring)
  convert (hsum.const_mul (c / (N : ℝ))).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_) using 1
  · ext p; simp
  · simp only [smul_apply, sum_apply, sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, hD]

/-- The total Fréchet derivative of `sineDelayZeroFreqRHS N J K` at
`(phaseWaveState N, phaseWaveState N)` is `phaseWaveLinCLM N J K` (Eqs. (43)–(44)). -/
theorem hasFDerivAt_sineDelayZeroFreqRHS_phaseWaveState (N : ℕ) (J K : ℝ) :
    HasFDerivAt (fun p : SwarmState N × SwarmState N ↦ sineDelayZeroFreqRHS N J K p.1 p.2)
      (phaseWaveLinCLM N J K) (phaseWaveState N, phaseWaveState N) := by
  let x₀ : SwarmState N × SwarmState N := (phaseWaveState N, phaseWaveState N)
  let fstN := ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin N → ℝ)
  let sndN := ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin N → ℝ)
  let fstS := ContinuousLinearMap.fst ℝ (SwarmState N) (SwarmState N)
  let sndS := ContinuousLinearMap.snd ℝ (SwarmState N) (SwarmState N)
  have hf1 := hasFDerivAt_phaseWaveComp J (fstN.comp fstS) (fstN.comp sndS) (sndN.comp fstS)
    (fstN.comp (phaseWaveLinCLM N J K)) x₀ (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun v i ↦ by change (phaseWaveLinOp N J K v.1 v.2).1 i = _; rw [phaseWaveLinOp_fst]; rfl)
  have hf2 := hasFDerivAt_phaseWaveComp K (sndN.comp fstS) (sndN.comp sndS) (fstN.comp fstS)
    (sndN.comp (phaseWaveLinCLM N J K)) x₀ (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun v i ↦ by change (phaseWaveLinOp N J K v.1 v.2).2 i = _; rw [phaseWaveLinOp_snd]; rfl)
  have hfun : (fun p : SwarmState N × SwarmState N ↦ sineDelayZeroFreqRHS N J K p.1 p.2) =
      fun p ↦ (fun i ↦ (J / (N : ℝ)) * ∑ j : Fin N,
          Real.sin (((fstN.comp sndS) p j) - ((fstN.comp fstS) p i)) *
            Real.cos (((sndN.comp fstS) p j) - ((sndN.comp fstS) p i)),
        fun i ↦ (K / (N : ℝ)) * ∑ j : Fin N,
          Real.sin (((sndN.comp sndS) p j) - ((sndN.comp fstS) p i)) *
            Real.cos (((fstN.comp fstS) p j) - ((fstN.comp fstS) p i))) := by
    ext p i <;> simp [sineDelayZeroFreqRHS_fst, sineDelayZeroFreqRHS_snd, fstN, sndN, fstS, sndS]
  rw [hfun]; exact (hf1.prodMk hf2).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)

end Linearization

/-! ### 3. Discrete Fourier Sums and Modal Decoupling (Eqs. (46)–(51)) -/

section FourierDecomposition

/-- Discrete Fourier mode $e_k(i) = e^{2\pi \iota k i / N}$. -/
@[expose]
noncomputable def discreteFourierMode (N : ℕ) (k : ℤ) (i : Fin N) : ℂ :=
  Complex.exp (Complex.I * ((2 * Real.pi * (k : ℝ) * (i : ℝ) / (N : ℝ) : ℝ) : ℂ))

/-- Definitional unfolding of `discreteFourierMode`. -/
theorem discreteFourierMode_def (N : ℕ) (k : ℤ) (i : Fin N) :
    discreteFourierMode N k i =
      Complex.exp (Complex.I * ((2 * Real.pi * (k : ℝ) * (i : ℝ) / (N : ℝ) : ℝ) : ℂ)) := rfl

/-- Mode $k = 0$ is identically $1$. -/
@[simp] theorem discreteFourierMode_zero (N : ℕ) (i : Fin N) :
    discreteFourierMode N 0 i = 1 := by simp [discreteFourierMode]

/-- Discrete cosine-squared Fourier sum $S_k^c$. -/
@[expose]
noncomputable def phaseWaveFourierCosSq (N : ℕ) (k : ℤ) : ℂ :=
  ((1 : ℂ) / (N : ℂ)) * ∑ m : Fin N, ((Real.cos (2 * Real.pi * (m : ℝ) / (N : ℝ)) ^ 2 : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((2 * Real.pi * (k : ℝ) * (m : ℝ) / (N : ℝ) : ℝ) : ℂ))

/-- Definitional unfolding of `phaseWaveFourierCosSq`. -/
theorem phaseWaveFourierCosSq_def (N : ℕ) (k : ℤ) :
    phaseWaveFourierCosSq N k = ((1 : ℂ) / (N : ℂ)) * ∑ m : Fin N,
      ((Real.cos (2 * Real.pi * (m : ℝ) / (N : ℝ)) ^ 2 : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((2 * Real.pi * (k : ℝ) * (m : ℝ) / (N : ℝ) : ℝ) : ℂ)) := rfl

/-- Discrete sine-squared Fourier sum $S_k^s$. -/
@[expose]
noncomputable def phaseWaveFourierSinSq (N : ℕ) (k : ℤ) : ℂ :=
  ((1 : ℂ) / (N : ℂ)) * ∑ m : Fin N, ((Real.sin (2 * Real.pi * (m : ℝ) / (N : ℝ)) ^ 2 : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((2 * Real.pi * (k : ℝ) * (m : ℝ) / (N : ℝ) : ℝ) : ℂ))

/-- Definitional unfolding of `phaseWaveFourierSinSq`. -/
theorem phaseWaveFourierSinSq_def (N : ℕ) (k : ℤ) :
    phaseWaveFourierSinSq N k = ((1 : ℂ) / (N : ℂ)) * ∑ m : Fin N,
      ((Real.sin (2 * Real.pi * (m : ℝ) / (N : ℝ)) ^ 2 : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((2 * Real.pi * (k : ℝ) * (m : ℝ) / (N : ℝ) : ℝ) : ℂ)) := rfl

private lemma cos_sq_eq_exp (α : ℝ) :
    ((Real.cos α ^ 2 : ℝ) : ℂ) = 1 / 2 +
      Complex.exp (Complex.I * ((2 * α : ℝ) : ℂ)) / 4 +
      Complex.exp (Complex.I * ((-2 * α : ℝ) : ℂ)) / 4 := by
  have hcos2 : Complex.cos (2 * (α : ℂ)) = 2 * Complex.cos (α : ℂ) ^ 2 - 1 := by
    exact_mod_cast Real.cos_two_mul α
  have hsin2 : Complex.sin (-2 * (α : ℂ)) = -Complex.sin (2 * (α : ℂ)) := by
    rw [show -2 * (α : ℂ) = -(2 * (α : ℂ)) by ring, Complex.sin_neg]
  have hcos_neg : Complex.cos (-2 * (α : ℂ)) = Complex.cos (2 * (α : ℂ)) := by
    rw [show -2 * (α : ℂ) = -(2 * (α : ℂ)) by ring, Complex.cos_neg]
  rw [mul_comm Complex.I, Complex.exp_mul_I, mul_comm Complex.I, Complex.exp_mul_I]
  push_cast; rw [hcos2, hcos_neg, hcos2, hsin2]; ring

private lemma sum_fin_exp_two_pi_mul_div_ite (N : ℕ) (k : ℤ) :
    (∑ j : Fin N, Complex.exp (Complex.I *
      ((2 * Real.pi * (k : ℝ) * (j : ℝ) / (N : ℝ) : ℝ) : ℂ))) =
      if (N : ℤ) ∣ k then (N : ℂ) else 0 := by
  split_ifs with hdvd
  · exact sum_fin_exp_two_pi_mul_div_of_dvd hdvd
  · exact sum_fin_exp_two_pi_mul_div_eq_zero hdvd

private lemma phaseWaveFourierCosSq_dvd_formula {N : ℕ} (hN : 0 < N) (k : ℤ) :
    phaseWaveFourierCosSq N k =
      (if (N : ℤ) ∣ k then (1 / 2 : ℂ) else 0) +
      (if (N : ℤ) ∣ k + 2 then (1 / 4 : ℂ) else 0) +
      (if (N : ℤ) ∣ k - 2 then (1 / 4 : ℂ) else 0) := by
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [phaseWaveFourierCosSq_def]
  let E (r : ℤ) (m : Fin N) : ℂ :=
    Complex.exp (Complex.I * ((2 * Real.pi * (r : ℝ) * (m : ℝ) / (N : ℝ) : ℝ) : ℂ))
  have hsplit : (∑ m : Fin N, ((Real.cos (2 * Real.pi * (m : ℝ) / (N : ℝ)) ^ 2 : ℝ) : ℂ) * E k m) =
      (1 / 2 : ℂ) * (∑ m : Fin N, E k m) + (1 / 4 : ℂ) * (∑ m : Fin N, E (k + 2) m) +
      (1 / 4 : ℂ) * (∑ m : Fin N, E (k - 2) m) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [cos_sq_eq_exp]
    have he1 : Complex.exp (Complex.I * ((2 * (2 * Real.pi * (m : ℝ) / (N : ℝ)) : ℝ) : ℂ)) *
        E k m = E (k + 2) m := by dsimp only [E]; rw [← Complex.exp_add]; congr 1; push_cast; ring
    have he2 : Complex.exp (Complex.I * ((-2 * (2 * Real.pi * (m : ℝ) / (N : ℝ)) : ℝ) : ℂ)) *
        E k m = E (k - 2) m := by dsimp only [E]; rw [← Complex.exp_add]; congr 1; push_cast; ring
    linear_combination (he1 + he2) / 4
  rw [hsplit]; dsimp only [E]
  rw [sum_fin_exp_two_pi_mul_div_ite, sum_fin_exp_two_pi_mul_div_ite,
    sum_fin_exp_two_pi_mul_div_ite]; split_ifs <;> field_simp [hNc] <;> ring

private lemma phaseWaveFourierSinSq_dvd_formula {N : ℕ} (hN : 0 < N) (k : ℤ) :
    phaseWaveFourierSinSq N k =
      (if (N : ℤ) ∣ k then (1 / 2 : ℂ) else 0) -
      (if (N : ℤ) ∣ k + 2 then (1 / 4 : ℂ) else 0) -
      (if (N : ℤ) ∣ k - 2 then (1 / 4 : ℂ) else 0) := by
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  let E (m : Fin N) : ℂ :=
    Complex.exp (Complex.I * ((2 * Real.pi * (k : ℝ) * (m : ℝ) / (N : ℝ) : ℝ) : ℂ))
  have hsum_one : phaseWaveFourierCosSq N k + phaseWaveFourierSinSq N k =
      if (N : ℤ) ∣ k then 1 else 0 := by
    rw [phaseWaveFourierCosSq_def, phaseWaveFourierSinSq_def, ← mul_add, ← Finset.sum_add_distrib]
    have htrig : ∀ m : Fin N, ((Real.cos (2 * Real.pi * (m : ℝ) / (N : ℝ)) ^ 2 : ℝ) : ℂ) * E m +
        ((Real.sin (2 * Real.pi * (m : ℝ) / (N : ℝ)) ^ 2 : ℝ) : ℂ) * E m = E m := by
      intro m
      have h1 : ((Real.cos (2 * Real.pi * (m : ℝ) / (N : ℝ)) ^ 2 : ℝ) : ℂ) +
          ((Real.sin (2 * Real.pi * (m : ℝ) / (N : ℝ)) ^ 2 : ℝ) : ℂ) = 1 := by
        exact_mod_cast Real.cos_sq_add_sin_sq _
      linear_combination h1 * E m
    dsimp only [E] at htrig
    simp_rw [htrig]; rw [sum_fin_exp_two_pi_mul_div_ite]; split_ifs <;> simp [hNc]
  have hsub : phaseWaveFourierSinSq N k =
      (if (N : ℤ) ∣ k then (1 : ℂ) else 0) - phaseWaveFourierCosSq N k := by
    linear_combination hsum_one
  rw [hsub, phaseWaveFourierCosSq_dvd_formula hN k]; split_ifs <;> ring

private lemma nat_dvd_fin_iff_eq_zero {N : ℕ} (k : Fin N) : (N : ℤ) ∣ (k.1 : ℤ) ↔ k.1 = 0 := by
  rw [Int.ofNat_dvd]; exact ⟨fun h ↦ Nat.eq_zero_of_dvd_of_lt h k.2, fun h ↦ h ▸ dvd_zero N⟩

private lemma nat_dvd_fin_add_two_iff {N : ℕ} (hN : 3 ≤ N) (k : Fin N) :
    (N : ℤ) ∣ ((k.1 : ℤ) + 2) ↔ k.1 = N - 2 := by
  have hcast : ((k.1 : ℤ) + 2) = ((k.1 + 2 : ℕ) : ℤ) := by push_cast; ring
  rw [hcast, Int.ofNat_dvd]; refine ⟨?_, fun hk ↦ ⟨1, by omega⟩⟩
  rintro ⟨m, hm⟩; rcases m with _ | _ | m
  · omega
  · omega
  · have hge : N * (m + 1 + 1) ≥ N * 2 := Nat.mul_le_mul_left N (by omega); omega

private lemma nat_dvd_fin_sub_two_iff {N : ℕ} (hN : 3 ≤ N) (k : Fin N) :
    (N : ℤ) ∣ ((k.1 : ℤ) - 2) ↔ k.1 = 2 := by
  refine ⟨?_, fun hk ↦ by rw [hk]; simp⟩
  rintro ⟨m, hm⟩; rcases le_or_gt m (-1) with hm1 | hm1
  · have : (N : ℤ) * m ≤ (N : ℤ) * (-1) := Int.mul_le_mul_of_nonneg_left hm1 (by positivity); omega
  · rcases eq_or_lt_of_le (Int.add_one_le_iff.mpr hm1) with hm0 | hmpos
    · have : m = 0 := (by omega); subst this; omega
    · have : (N : ℤ) * m ≥ (N : ℤ) * 1 := Int.mul_le_mul_of_nonneg_left (by omega) (by positivity)
      omega

private lemma not_nat_dvd_two {N : ℕ} (hN : 3 ≤ N) : ¬ (N : ℤ) ∣ (2 : ℤ) := by
  intro hdvd; have hle : N ≤ 2 := Nat.le_of_dvd (by decide) (Int.ofNat_dvd.mp hdvd); omega

/-- Exact evaluation of $S_k^c$ for $N \ge 5$. -/
theorem phaseWaveFourierCosSq_eq {N : ℕ} (hN : 5 ≤ N) (k : Fin N) :
    phaseWaveFourierCosSq N k =
      (if k.1 = 0 then (1 / 2 : ℂ) else 0) +
      (if k.1 = 2 then (1 / 4 : ℂ) else 0) +
      (if k.1 = N - 2 then (1 / 4 : ℂ) else 0) := by
  rw [phaseWaveFourierCosSq_dvd_formula (by omega) k]
  simp_rw [nat_dvd_fin_iff_eq_zero k, nat_dvd_fin_add_two_iff (by omega) k,
    nat_dvd_fin_sub_two_iff (by omega) k]; ring

/-- Exact evaluation of $S_k^s$ for $N \ge 5$. -/
theorem phaseWaveFourierSinSq_eq {N : ℕ} (hN : 5 ≤ N) (k : Fin N) :
    phaseWaveFourierSinSq N k =
      (if k.1 = 0 then (1 / 2 : ℂ) else 0) -
      (if k.1 = 2 then (1 / 4 : ℂ) else 0) -
      (if k.1 = N - 2 then (1 / 4 : ℂ) else 0) := by
  rw [phaseWaveFourierSinSq_dvd_formula (by omega) k]
  simp_rw [nat_dvd_fin_iff_eq_zero k, nat_dvd_fin_add_two_iff (by omega) k,
    nat_dvd_fin_sub_two_iff (by omega) k]; ring

/-- For $N \ge 3$, $S_0^c = 1/2$. -/
theorem phaseWaveFourierCosSq_mode_zero {N : ℕ} (hN : 3 ≤ N) :
    phaseWaveFourierCosSq N 0 = 1 / 2 := by
  rw [phaseWaveFourierCosSq_dvd_formula (by omega) 0]; simp [not_nat_dvd_two hN]

/-- For $N \ge 3$, $S_0^s = 1/2$. -/
theorem phaseWaveFourierSinSq_mode_zero {N : ℕ} (hN : 3 ≤ N) :
    phaseWaveFourierSinSq N 0 = 1 / 2 := by
  rw [phaseWaveFourierSinSq_dvd_formula (by omega) 0]; simp [not_nat_dvd_two hN]

private def finShiftEquiv {N : ℕ} (hN : 0 < N) (i : Fin N) : Fin N ≃ Fin N where
  toFun m := ⟨(m.1 + i.1) % N, Nat.mod_lt _ hN⟩
  invFun j := ⟨(j.1 + (N - i.1)) % N, Nat.mod_lt _ hN⟩
  left_inv m := by
    ext; dsimp; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show m.1 + i.1 + (N - i.1) = m.1 + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt m.2]
  right_inv j := by
    ext; dsimp; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show j.1 + (N - i.1) + i.1 = j.1 + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]

private lemma finShift_diff_two_pi {N : ℕ} (hN : 0 < N) (i m : Fin N) :
    ∃ q : ℤ,
      2 * Real.pi * (((finShiftEquiv hN i m : Fin N).1 : ℝ) - (i.1 : ℝ)) / (N : ℝ) =
        2 * Real.pi * (m.1 : ℝ) / (N : ℝ) + (q : ℝ) * (2 * Real.pi) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  refine ⟨-((m.1 + i.1) / N : ℕ), ?_⟩
  have hval : (((finShiftEquiv hN i m : Fin N).1 : ℝ) - (i.1 : ℝ)) =
      (m.1 : ℝ) + (-((m.1 + i.1) / N : ℕ) : ℤ) * (N : ℝ) := by
    have hnat : (((m.1 + i.1) % N : ℕ) : ℝ) + (N : ℝ) * (((m.1 + i.1) / N : ℕ) : ℝ) =
        (m.1 : ℝ) + (i.1 : ℝ) := by exact_mod_cast Nat.mod_add_div (m.1 + i.1) N
    simp only [finShiftEquiv, Equiv.coe_fn_mk, Int.cast_neg, Int.cast_natCast]; linarith
  rw [hval]; field_simp [hN_ne]

/-- Average of $\cos^2 \Delta_{ji}$ over $j$ equals $1/2$ for $N \ge 3$. -/
theorem sum_cos_sq_phaseWave_diff {N : ℕ} (hN : 3 ≤ N) (i : Fin N) :
    ((1 : ℝ) / (N : ℝ)) *
      ∑ j : Fin N, Real.cos (2 * Real.pi * ((j : ℝ) - (i : ℝ)) / (N : ℝ)) ^ 2 = 1 / 2 := by
  have hcast : phaseWaveFourierCosSq N 0 = ((((1 : ℝ) / (N : ℝ)) *
      ∑ m : Fin N, Real.cos (2 * Real.pi * (m : ℝ) / (N : ℝ)) ^ 2 : ℝ) : ℂ) := by
    rw [phaseWaveFourierCosSq_def]; simp [Complex.ofReal_sum]
  have hre : (((1 : ℝ) / (N : ℝ)) *
      ∑ j : Fin N, Real.cos (2 * Real.pi * ((j : ℝ) - (i : ℝ)) / (N : ℝ)) ^ 2) =
      (phaseWaveFourierCosSq N 0).re := by
    rw [hcast, Complex.ofReal_re, ← Equiv.sum_comp (finShiftEquiv (by omega) i)]
    congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
    obtain ⟨q, hq⟩ := finShift_diff_two_pi (by omega) i m; rw [hq, Real.cos_add_int_mul_two_pi]
  rw [hre, phaseWaveFourierCosSq_mode_zero hN]; norm_num

/-- Average of $\sin^2 \Delta_{ji}$ over $j$ equals $1/2$ for $N \ge 3$. -/
theorem sum_sin_sq_phaseWave_diff {N : ℕ} (hN : 3 ≤ N) (i : Fin N) :
    ((1 : ℝ) / (N : ℝ)) *
      ∑ j : Fin N, Real.sin (2 * Real.pi * ((j : ℝ) - (i : ℝ)) / (N : ℝ)) ^ 2 = 1 / 2 := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum1 : ((1 : ℝ) / (N : ℝ)) *
      (∑ j : Fin N, (Real.cos (2 * Real.pi * ((j : ℝ) - (i : ℝ)) / (N : ℝ)) ^ 2 +
        Real.sin (2 * Real.pi * ((j : ℝ) - (i : ℝ)) / (N : ℝ)) ^ 2)) = 1 := by
    simp only [Real.cos_sq_add_sin_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]; field_simp [hN_ne]
  rw [Finset.sum_add_distrib, mul_add] at hsum1; linarith [sum_cos_sq_phaseWave_diff hN i]

/-- Complexified linearized operator acting on complex Fourier perturbations. -/
@[expose]
noncomputable def phaseWaveLinOpC (N : ℕ) (J K : ℝ)
    (dcur ddel : (Fin N → ℂ) × (Fin N → ℂ)) : (Fin N → ℂ) × (Fin N → ℂ) :=
  (fun i ↦ ((J : ℂ) / (N : ℂ)) * ∑ j : Fin N,
     (((Real.cos (2 * Real.pi * ((j : ℝ) - (i : ℝ)) / (N : ℝ)) ^ 2 : ℝ) : ℂ) *
        (ddel.1 j - dcur.1 i) -
      ((Real.sin (2 * Real.pi * ((j : ℝ) - (i : ℝ)) / (N : ℝ)) ^ 2 : ℝ) : ℂ) *
        (dcur.2 j - dcur.2 i)),
   fun i ↦ ((K : ℂ) / (N : ℂ)) * ∑ j : Fin N,
     (((Real.cos (2 * Real.pi * ((j : ℝ) - (i : ℝ)) / (N : ℝ)) ^ 2 : ℝ) : ℂ) *
        (ddel.2 j - dcur.2 i) -
      ((Real.sin (2 * Real.pi * ((j : ℝ) - (i : ℝ)) / (N : ℝ)) ^ 2 : ℝ) : ℂ) *
        (dcur.1 j - dcur.1 i)))

/-- Definitional unfolding of `phaseWaveLinOpC`. -/
theorem phaseWaveLinOpC_def (N : ℕ) (J K : ℝ)
    (dcur ddel : (Fin N → ℂ) × (Fin N → ℂ)) :
    phaseWaveLinOpC N J K dcur ddel =
      (fun i : Fin N ↦ ((J : ℂ) / (N : ℂ)) * ∑ j : Fin N,
         (((Real.cos (2 * Real.pi * ((j : ℝ) - (i : ℝ)) / (N : ℝ)) ^ 2 : ℝ) : ℂ) *
            (ddel.1 j - dcur.1 i) -
          ((Real.sin (2 * Real.pi * ((j : ℝ) - (i : ℝ)) / (N : ℝ)) ^ 2 : ℝ) : ℂ) *
            (dcur.2 j - dcur.2 i)),
       fun i : Fin N ↦ ((K : ℂ) / (N : ℂ)) * ∑ j : Fin N,
         (((Real.cos (2 * Real.pi * ((j : ℝ) - (i : ℝ)) / (N : ℝ)) ^ 2 : ℝ) : ℂ) *
            (ddel.2 j - dcur.2 i) -
          ((Real.sin (2 * Real.pi * ((j : ℝ) - (i : ℝ)) / (N : ℝ)) ^ 2 : ℝ) : ℂ) *
            (dcur.1 j - dcur.1 i))) := rfl

/-- On real perturbations, `phaseWaveLinOpC` coincides with `phaseWaveLinOp`. -/
theorem phaseWaveLinOpC_ofReal (N : ℕ) (J K : ℝ) (dcur ddel : SwarmState N) :
    phaseWaveLinOpC N J K
      (fun i ↦ (dcur.1 i : ℂ), fun i ↦ (dcur.2 i : ℂ))
      (fun i ↦ (ddel.1 i : ℂ), fun i ↦ (ddel.2 i : ℂ)) =
      (fun i ↦ ((phaseWaveLinOp N J K dcur ddel).1 i : ℂ),
       fun i ↦ ((phaseWaveLinOp N J K dcur ddel).2 i : ℂ)) := by
  ext i <;> simp [phaseWaveLinOpC, phaseWaveLinOp_fst, phaseWaveLinOp_snd]

private lemma sum_periodic_mul_fourierMode {N : ℕ} (hN : 3 ≤ N) (g : ℝ → ℝ)
    (hg : ∀ (x : ℝ) (q : ℤ), g (x + (q : ℝ) * (2 * Real.pi)) = g x) (k : ℤ) (i : Fin N) :
    ((1 : ℂ) / (N : ℂ)) *
      ∑ j : Fin N, ((g (2 * Real.pi * ((j : ℝ) - (i : ℝ)) / (N : ℝ)) : ℝ) : ℂ) *
        discreteFourierMode N k j =
      (((1 : ℂ) / (N : ℂ)) * ∑ m : Fin N, ((g (2 * Real.pi * (m : ℝ) / (N : ℝ)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((2 * Real.pi * (k : ℝ) * (m : ℝ) / (N : ℝ) : ℝ) : ℂ))) *
        discreteFourierMode N k i := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNc_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Finset.mul_sum, ← Equiv.sum_comp (finShiftEquiv (by omega) i), mul_assoc, Finset.sum_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  obtain ⟨q, hq⟩ := finShift_diff_two_pi (by omega) i m
  rw [hq, hg]
  have hmode : discreteFourierMode N k (finShiftEquiv (by omega) i m) =
      Complex.exp (Complex.I * ((2 * Real.pi * (k : ℝ) * (m : ℝ) / (N : ℝ) : ℝ) : ℂ)) *
        discreteFourierMode N k i := by
    simp only [discreteFourierMode_def, ← Complex.exp_add]
    have hmul := congrArg (· * (N : ℝ)) hq
    rw [div_mul_cancel₀ _ hN_ne, add_mul, div_mul_cancel₀ _ hN_ne] at hmul
    have hsub : (((finShiftEquiv (by omega) i m : Fin N).1 : ℝ)) =
        (m.1 : ℝ) + (i.1 : ℝ) + (q : ℝ) * (N : ℝ) :=
      mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)
    have harg : Complex.I *
        ((2 * Real.pi * (k : ℝ) * (((finShiftEquiv (by omega) i m : Fin N).1 : ℝ)) /
          (N : ℝ) : ℝ) : ℂ) =
        (Complex.I * ((2 * Real.pi * (k : ℝ) * (m : ℝ) / (N : ℝ) : ℝ) : ℂ) +
         Complex.I * ((2 * Real.pi * (k : ℝ) * (i : ℝ) / (N : ℝ) : ℝ) : ℂ)) +
         ((k * q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [hsub]; push_cast; field_simp [hNc_ne]
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hmode]; ring

/-- Spatial modal action of `phaseWaveLinOpC` on the Fourier ansatz. -/
theorem phaseWaveLinOpC_fourierMode_fst {N : ℕ} (hN : 3 ≤ N) (J K τ : ℝ) (k : ℤ)
    (lam ξ_hat φ_hat : ℂ) (i : Fin N) :
    (phaseWaveLinOpC N J K
      (fun j ↦ ξ_hat * discreteFourierMode N k j, fun j ↦ φ_hat * discreteFourierMode N k j)
      (fun j ↦ Complex.exp (-lam * (τ : ℂ)) * ξ_hat * discreteFourierMode N k j,
       fun j ↦ Complex.exp (-lam * (τ : ℂ)) * φ_hat * discreteFourierMode N k j)).1 i =
      ((J : ℂ) * (phaseWaveFourierCosSq N k * Complex.exp (-lam * (τ : ℂ)) - 1 / 2) * ξ_hat -
       (J : ℂ) * (phaseWaveFourierSinSq N k - 1 / 2) * φ_hat) * discreteFourierMode N k i := by
  let C (j : Fin N) : ℂ := ((Real.cos (2 * Real.pi * ((j : ℝ) - (i : ℝ)) / (N : ℝ)) ^ 2 : ℝ) : ℂ)
  let S (j : Fin N) : ℂ := ((Real.sin (2 * Real.pi * ((j : ℝ) - (i : ℝ)) / (N : ℝ)) ^ 2 : ℝ) : ℂ)
  have hcos_avg : ((1 : ℂ) / (N : ℂ)) * ∑ j : Fin N, C j = 1 / 2 := by
    simpa [C] using congrArg (fun r : ℝ ↦ (r : ℂ)) (sum_cos_sq_phaseWave_diff hN i)
  have hsin_avg : ((1 : ℂ) / (N : ℂ)) * ∑ j : Fin N, S j = 1 / 2 := by
    simpa [S] using congrArg (fun r : ℝ ↦ (r : ℂ)) (sum_sin_sq_phaseWave_diff hN i)
  have hcos_k : ((1 : ℂ) / (N : ℂ)) * ∑ j : Fin N, C j * discreteFourierMode N k j =
      phaseWaveFourierCosSq N k * discreteFourierMode N k i :=
    sum_periodic_mul_fourierMode hN (fun x ↦ Real.cos x ^ 2)
      (fun x q ↦ by rw [Real.cos_add_int_mul_two_pi]) k i
  have hsin_k : ((1 : ℂ) / (N : ℂ)) * ∑ j : Fin N, S j * discreteFourierMode N k j =
      phaseWaveFourierSinSq N k * discreteFourierMode N k i :=
    sum_periodic_mul_fourierMode hN (fun x ↦ Real.sin x ^ 2)
      (fun x q ↦ by rw [Real.sin_add_int_mul_two_pi]) k i
  have hsplit : (∑ j : Fin N,
      (C j * (Complex.exp (-lam * (τ : ℂ)) * ξ_hat * discreteFourierMode N k j -
         ξ_hat * discreteFourierMode N k i) -
       S j * (φ_hat * discreteFourierMode N k j - φ_hat * discreteFourierMode N k i))) =
      (Complex.exp (-lam * (τ : ℂ)) * ξ_hat) * (∑ j : Fin N, C j * discreteFourierMode N k j) -
      (ξ_hat * discreteFourierMode N k i) * (∑ j : Fin N, C j) -
      φ_hat * (∑ j : Fin N, S j * discreteFourierMode N k j) +
      (φ_hat * discreteFourierMode N k i) * (∑ j : Fin N, S j) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  change ((J : ℂ) / (N : ℂ)) * _ = _; rw [hsplit]
  linear_combination (J : ℂ) * Complex.exp (-lam * (τ : ℂ)) * ξ_hat * hcos_k -
    (J : ℂ) * ξ_hat * discreteFourierMode N k i * hcos_avg -
    (J : ℂ) * φ_hat * hsin_k + (J : ℂ) * φ_hat * discreteFourierMode N k i * hsin_avg

/-- Phase modal action of `phaseWaveLinOpC` on the Fourier ansatz. -/
theorem phaseWaveLinOpC_fourierMode_snd {N : ℕ} (hN : 3 ≤ N) (J K τ : ℝ) (k : ℤ)
    (lam ξ_hat φ_hat : ℂ) (i : Fin N) :
    (phaseWaveLinOpC N J K
      (fun j ↦ ξ_hat * discreteFourierMode N k j, fun j ↦ φ_hat * discreteFourierMode N k j)
      (fun j ↦ Complex.exp (-lam * (τ : ℂ)) * ξ_hat * discreteFourierMode N k j,
       fun j ↦ Complex.exp (-lam * (τ : ℂ)) * φ_hat * discreteFourierMode N k j)).2 i =
      ((K : ℂ) * (phaseWaveFourierCosSq N k * Complex.exp (-lam * (τ : ℂ)) - 1 / 2) * φ_hat -
       (K : ℂ) * (phaseWaveFourierSinSq N k - 1 / 2) * ξ_hat) * discreteFourierMode N k i :=
  phaseWaveLinOpC_fourierMode_fst hN K J τ k lam φ_hat ξ_hat i

/-- Nontrivial modal eigenvector existence for Eqs. (50)–(51)
is equivalent to the vanishing of the $2 \times 2$ characteristic determinant. -/
theorem exists_nonzero_phaseWaveMode_eigenvector_iff (N : ℕ) (J K τ : ℝ) (k : ℤ) (lam : ℂ) :
    (∃ ξ_hat φ_hat : ℂ, (ξ_hat ≠ 0 ∨ φ_hat ≠ 0) ∧
      lam * ξ_hat =
        (J : ℂ) * (phaseWaveFourierCosSq N k * Complex.exp (-lam * (τ : ℂ)) - 1 / 2) * ξ_hat -
        (J : ℂ) * (phaseWaveFourierSinSq N k - 1 / 2) * φ_hat ∧
      lam * φ_hat =
        (K : ℂ) * (phaseWaveFourierCosSq N k * Complex.exp (-lam * (τ : ℂ)) - 1 / 2) * φ_hat -
        (K : ℂ) * (phaseWaveFourierSinSq N k - 1 / 2) * ξ_hat) ↔
      lam ^ 2 -
        ((J + K : ℝ) : ℂ) * (phaseWaveFourierCosSq N k * Complex.exp (-lam * (τ : ℂ)) - 1 / 2) *
          lam +
        ((J * K : ℝ) : ℂ) *
          ((phaseWaveFourierCosSq N k * Complex.exp (-lam * (τ : ℂ)) - 1 / 2) ^ 2 -
           (phaseWaveFourierSinSq N k - 1 / 2) ^ 2) = 0 := by
  set α : ℂ := phaseWaveFourierCosSq N k * Complex.exp (-lam * (τ : ℂ)) - 1 / 2
  set β : ℂ := phaseWaveFourierSinSq N k - 1 / 2
  set a : ℂ := lam - (J : ℂ) * α; set b : ℂ := (J : ℂ) * β
  set c : ℂ := (K : ℂ) * β; set d : ℂ := lam - (K : ℂ) * α
  have hdet : a * d - b * c =
      lam ^ 2 - ((J + K : ℝ) : ℂ) * α * lam + ((J * K : ℝ) : ℂ) * (α ^ 2 - β ^ 2) := by
    simp only [a, b, c, d]; push_cast; ring
  rw [← hdet]; constructor
  · rintro ⟨ξ, φ, hne, h1, h2⟩
    have heq1 : a * ξ + b * φ = 0 := by linear_combination h1
    have heq2 : c * ξ + d * φ = 0 := by linear_combination h2
    rcases hne with hξ | hφ
    · exact (mul_eq_zero.mp (by linear_combination d * heq1 - b * heq2)).resolve_right hξ
    · exact (mul_eq_zero.mp (by linear_combination -c * heq1 + a * heq2)).resolve_right hφ
  · intro hzero; by_cases hab : a = 0 ∧ b = 0
    · by_cases hcd : c = 0 ∧ d = 0
      · exact ⟨1, 0, Or.inl one_ne_zero, by linear_combination hab.1, by linear_combination hcd.1⟩
      · refine ⟨d, -c, ?_, by linear_combination hab.1 * d - hab.2 * c, by ring⟩
        by_contra hboth; push Not at hboth; exact hcd ⟨neg_eq_zero.mp hboth.2, hboth.1⟩
    · refine ⟨b, -a, ?_, by ring, by linear_combination -hzero⟩
      by_contra hboth; push Not at hboth; exact hab ⟨neg_eq_zero.mp hboth.2, hboth.1⟩

end FourierDecomposition

/-! ### 4. Non-Exceptional Modes ($k \neq 0, 2, N-2$) and Mode $k = 0$ -/

section NonExceptionalAndZeroModes

/-- Characteristic polynomial $\lambda(\lambda + (J+K)/2)$ for modes $k \neq 0, 2, N-2$. -/
@[expose]
noncomputable def phaseWaveNonExceptionalCharPoly (J K : ℝ) (z : ℂ) : ℂ :=
  z * (z + (((J + K : ℝ) / 2 : ℝ) : ℂ))

/-- Definitional unfolding of `phaseWaveNonExceptionalCharPoly`. -/
theorem phaseWaveNonExceptionalCharPoly_def (J K : ℝ) (z : ℂ) :
    phaseWaveNonExceptionalCharPoly J K z = z * (z + (((J + K : ℝ) / 2 : ℝ) : ℂ)) := rfl

/-- For $N \ge 5$ and $k \notin \{0, 2, N-2\}$, the modal characteristic determinant reduces to
`phaseWaveNonExceptionalCharPoly J K z`. -/
theorem phaseWaveNonExceptional_charPoly_eq {N : ℕ} (hN : 5 ≤ N) (J K τ : ℝ)
    (k : Fin N) (hk0 : k.1 ≠ 0) (hk2 : k.1 ≠ 2) (hkN2 : k.1 ≠ N - 2) (z : ℂ) :
    z ^ 2 -
      ((J + K : ℝ) : ℂ) * (phaseWaveFourierCosSq N k * Complex.exp (-z * (τ : ℂ)) - 1 / 2) * z +
      ((J * K : ℝ) : ℂ) *
        ((phaseWaveFourierCosSq N k * Complex.exp (-z * (τ : ℂ)) - 1 / 2) ^ 2 -
         (phaseWaveFourierSinSq N k - 1 / 2) ^ 2) = phaseWaveNonExceptionalCharPoly J K z := by
  rw [phaseWaveFourierCosSq_eq hN k, phaseWaveFourierSinSq_eq hN k, phaseWaveNonExceptionalCharPoly]
  simp only [hk0, hk2, hkN2, ↓reduceIte, add_zero, zero_mul, zero_sub]; push_cast; ring

/-- Roots of `phaseWaveNonExceptionalCharPoly` are $\lambda_1 = 0$ and $\lambda_2 = -(J+K)/2$. -/
theorem phaseWaveNonExceptional_roots_iff (J K : ℝ) (z : ℂ) :
    phaseWaveNonExceptionalCharPoly J K z = 0 ↔ z = 0 ∨ z = -(((J + K : ℝ) / 2 : ℝ) : ℂ) := by
  rw [phaseWaveNonExceptionalCharPoly, mul_eq_zero, add_eq_zero_iff_eq_neg]

/-- Nonzero eigenvalue $\lambda_2 = -(J+K)/2$ has negative real part iff $J + K > 0$. -/
theorem phaseWaveNonExceptional_stable_iff (J K : ℝ) :
    (-(((J + K : ℝ) / 2 : ℝ) : ℂ)).re < 0 ↔ 0 < J + K := by
  simp only [Complex.neg_re, Complex.ofReal_re]; constructor <;> intro h <;> linarith

/-- Decoupled spatial modal equation at $k = 0$ for $N \ge 3$. -/
theorem phaseWaveModeZero_charEq_fst {N : ℕ} (hN : 3 ≤ N) (J τ : ℝ) (lam ξ_hat φ_hat : ℂ) :
    (J : ℂ) * (phaseWaveFourierCosSq N 0 * Complex.exp (-lam * (τ : ℂ)) - 1 / 2) * ξ_hat -
      (J : ℂ) * (phaseWaveFourierSinSq N 0 - 1 / 2) * φ_hat =
      ((J / 2 : ℝ) : ℂ) * (Complex.exp (-lam * (τ : ℂ)) - 1) * ξ_hat := by
  rw [phaseWaveFourierCosSq_mode_zero hN, phaseWaveFourierSinSq_mode_zero hN]; push_cast; ring

/-- Decoupled phase modal equation at $k = 0$ for $N \ge 3$. -/
theorem phaseWaveModeZero_charEq_snd {N : ℕ} (hN : 3 ≤ N) (K τ : ℝ) (lam ξ_hat φ_hat : ℂ) :
    (K : ℂ) * (phaseWaveFourierCosSq N 0 * Complex.exp (-lam * (τ : ℂ)) - 1 / 2) * φ_hat -
      (K : ℂ) * (phaseWaveFourierSinSq N 0 - 1 / 2) * ξ_hat =
      ((K / 2 : ℝ) : ℂ) * (Complex.exp (-lam * (τ : ℂ)) - 1) * φ_hat := by
  rw [phaseWaveFourierCosSq_mode_zero hN, phaseWaveFourierSinSq_mode_zero hN]; push_cast; ring

/-- Lambert $W$ branch characterization for $(\lambda + a)e^{\lambda\tau} = a$ ($\tau \neq 0$). -/
theorem phaseWaveModeZero_charEq_iff_lambertW (a τ : ℝ) (hτ : τ ≠ 0) (lam : ℂ) :
    (lam + (a : ℂ)) * Complex.exp (lam * (τ : ℂ)) = (a : ℂ) ↔
      ∃ w : ℂ, w * Complex.exp w = ((a * τ : ℝ) : ℂ) * Complex.exp ((a * τ : ℝ) : ℂ) ∧
        lam = w / (τ : ℂ) - (a : ℂ) := by
  have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ
  constructor
  · intro heq; refine ⟨(lam + (a : ℂ)) * (τ : ℂ), ?_, by field_simp [hτc]; ring⟩
    have hexp : Complex.exp ((lam + (a : ℂ)) * (τ : ℂ)) =
        Complex.exp (lam * (τ : ℂ)) * Complex.exp ((a : ℂ) * (τ : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [hexp]; push_cast; linear_combination (τ : ℂ) * Complex.exp ((a : ℂ) * (τ : ℂ)) * heq
  · rintro ⟨w, hw, rfl⟩
    have hw' : w = ((w / (τ : ℂ) - (a : ℂ)) + (a : ℂ)) * (τ : ℂ) := by field_simp [hτc]; ring
    have hexp : Complex.exp w =
        Complex.exp ((w / (τ : ℂ) - (a : ℂ)) * (τ : ℂ)) * Complex.exp ((a * τ : ℝ) : ℂ) := by
      conv_lhs => rw [hw']
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hprod : ((w / (τ : ℂ) - (a : ℂ) + (a : ℂ)) *
        Complex.exp ((w / (τ : ℂ) - (a : ℂ)) * (τ : ℂ))) *
        ((τ : ℂ) * Complex.exp ((a * τ : ℝ) : ℂ)) =
        (a : ℂ) * ((τ : ℂ) * Complex.exp ((a * τ : ℝ) : ℂ)) := by
      calc _ = (((w / (τ : ℂ) - (a : ℂ)) + (a : ℂ)) * (τ : ℂ)) *
              (Complex.exp ((w / (τ : ℂ) - (a : ℂ)) * (τ : ℂ)) *
                Complex.exp ((a * τ : ℝ) : ℂ)) := by ring
        _ = (a : ℂ) * ((τ : ℂ) * Complex.exp ((a * τ : ℝ) : ℂ)) := by
          rw [← hw', ← hexp, hw]; push_cast; ring
    exact mul_right_cancel₀ (mul_ne_zero hτc (Complex.exp_ne_zero _)) hprod

end NonExceptionalAndZeroModes

/-! ### 5. Modes $k = 2$ and $k = N-2$: Stability at $\tau = 0$ and Hopf Boundary -/

section ModeTwoAndHopf

/-- Auxiliary function $\mu(\lambda) = \frac{1}{4} e^{-\lambda\tau} - \frac{1}{2}$. -/
@[expose]
noncomputable def phaseWaveMu (τ : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-z * (τ : ℂ)) / 4 - 1 / 2

/-- Definitional unfolding of `phaseWaveMu`. -/
theorem phaseWaveMu_def (τ : ℝ) (z : ℂ) :
    phaseWaveMu τ z = Complex.exp (-z * (τ : ℂ)) / 4 - 1 / 2 := rfl

/-- Characteristic quasipolynomial $\Delta_2(\lambda)$ for modes $k = 2$ and $k = N-2$. -/
@[expose]
noncomputable def phaseWaveMode2CharPoly (J K τ : ℝ) (z : ℂ) : ℂ :=
  z ^ 2 - ((J + K : ℝ) : ℂ) * phaseWaveMu τ z * z +
    ((J * K : ℝ) : ℂ) * (phaseWaveMu τ z ^ 2 - 9 / 16)

/-- Definitional unfolding of `phaseWaveMode2CharPoly`. -/
theorem phaseWaveMode2CharPoly_def (J K τ : ℝ) (z : ℂ) :
    phaseWaveMode2CharPoly J K τ z =
      z ^ 2 - ((J + K : ℝ) : ℂ) * phaseWaveMu τ z * z +
        ((J * K : ℝ) : ℂ) * (phaseWaveMu τ z ^ 2 - 9 / 16) := rfl

/-- For $N \ge 5$ and $k \in \{2, N-2\}$, the modal characteristic determinant reduces to
`phaseWaveMode2CharPoly J K τ z`. -/
theorem phaseWaveMode2_charPoly_eq {N : ℕ} (hN : 5 ≤ N) (J K τ : ℝ)
    (k : Fin N) (hk : k.1 = 2 ∨ k.1 = N - 2) (z : ℂ) :
    z ^ 2 -
      ((J + K : ℝ) : ℂ) * (phaseWaveFourierCosSq N k * Complex.exp (-z * (τ : ℂ)) - 1 / 2) * z +
      ((J * K : ℝ) : ℂ) *
        ((phaseWaveFourierCosSq N k * Complex.exp (-z * (τ : ℂ)) - 1 / 2) ^ 2 -
         (phaseWaveFourierSinSq N k - 1 / 2) ^ 2) = phaseWaveMode2CharPoly J K τ z := by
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
  rw [hcos, hsin, phaseWaveMode2CharPoly_def, phaseWaveMu_def]; ring

/-- Non-delayed ($\tau = 0$) polynomial reduction (Eq. (64)). -/
theorem phaseWaveMode2CharPoly_zero_delay (J K : ℝ) (z : ℂ) :
    phaseWaveMode2CharPoly J K 0 z =
      z ^ 2 + (((J + K : ℝ) / 4 : ℝ) : ℂ) * z - (((J * K : ℝ) / 2 : ℝ) : ℂ) := by
  rw [phaseWaveMode2CharPoly_def, phaseWaveMu_def]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]; push_cast; ring

/-- Non-delayed stability criterion: all roots of $\Delta_2(\lambda)$
at $\tau = 0$ satisfy $\mathrm{Re}(\lambda) < 0$ if and only if $J + K > 0$ and $JK < 0$. -/
theorem phaseWaveMode2_tau_zero_stable_iff (J K : ℝ) :
    (∀ z : ℂ, phaseWaveMode2CharPoly J K 0 z = 0 → z.re < 0) ↔ 0 < J + K ∧ J * K < 0 := by
  simp only [phaseWaveMode2CharPoly_zero_delay]
  set b : ℝ := (J + K) / 4; set c : ℝ := -(J * K) / 2
  have hrew : ∀ z : ℂ, z ^ 2 + (((J + K : ℝ) / 4 : ℝ) : ℂ) * z - (((J * K : ℝ) / 2 : ℝ) : ℂ) =
      z ^ 2 + (b : ℂ) * z + (c : ℂ) := fun z ↦ by simp only [b, c]; push_cast; ring
  have hbc : (0 < b ∧ 0 < c) ↔ 0 < J + K ∧ J * K < 0 := by
    simp only [b, c]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hreal_root : ∀ {δ : ℝ}, δ ^ 2 = b ^ 2 - 4 * c → ∀ s : ℝ, s ^ 2 = 1 →
      ((((-b + s * δ) / 2 : ℝ) : ℂ)) ^ 2 + (b : ℂ) * (((-b + s * δ) / 2 : ℝ) : ℂ) +
        (c : ℂ) = 0 := fun hδ s hs ↦ by
    norm_cast; linear_combination (s ^ 2 * hδ + (b ^ 2 - 4 * c) * hs) / 4
  rw [← hbc]; constructor
  · intro hstab
    have hb_pos : 0 < b := by
      by_cases hdisc : 0 ≤ b ^ 2 - 4 * c
      · set δ : ℝ := Real.sqrt (b ^ 2 - 4 * c); have hδ := Real.sq_sqrt hdisc
        let z₁ : ℂ := (((-b + 1 * δ) / 2 : ℝ) : ℂ); let z₂ : ℂ := (((-b + (-1) * δ) / 2 : ℝ) : ℂ)
        have h1 := hstab z₁ ((hrew z₁).trans (hreal_root hδ 1 (by norm_num)))
        have h2 := hstab z₂ ((hrew z₂).trans (hreal_root hδ (-1) (by norm_num)))
        simp only [z₁, z₂, Complex.ofReal_re] at h1 h2; linarith
      · push Not at hdisc; set δ : ℝ := Real.sqrt (4 * c - b ^ 2)
        have hδ : δ ^ 2 = 4 * c - b ^ 2 := Real.sq_sqrt (by linarith)
        let z₁ : ℂ := ((-b / 2 : ℝ) : ℂ) + Complex.I * ((δ / 2 : ℝ) : ℂ)
        have hz₁ : z₁ ^ 2 + (b : ℂ) * z₁ + (c : ℂ) = 0 := by
          dsimp only [z₁]; have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
          have hδc : ((δ ^ 2 : ℝ) : ℂ) = ((4 * c - b ^ 2 : ℝ) : ℂ) := by exact_mod_cast hδ
          push_cast at hδc ⊢; linear_combination ((δ : ℂ) ^ 2 / 4) * hI2 - hδc / 4
        have h1 := hstab z₁ ((hrew z₁).trans hz₁)
        simp only [z₁, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
          zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero] at h1; linarith
    refine ⟨hb_pos, ?_⟩; by_contra hc_le; push Not at hc_le
    set δ : ℝ := Real.sqrt (b ^ 2 - 4 * c)
    have hδ : δ ^ 2 = b ^ 2 - 4 * c := Real.sq_sqrt (by nlinarith)
    let z₁ : ℂ := (((-b + 1 * δ) / 2 : ℝ) : ℂ)
    have h1 := hstab z₁ ((hrew z₁).trans (hreal_root hδ 1 (by norm_num)))
    have hδ_ge : b ≤ δ := by rw [← Real.sqrt_sq hb_pos.le]; exact Real.sqrt_le_sqrt (by linarith)
    simp only [z₁, Complex.ofReal_re] at h1; linarith
  · rintro ⟨hb, hc⟩ z hz; rw [hrew] at hz
    have hre_eq : z.re ^ 2 - z.im ^ 2 + b * z.re + c = 0 := by
      have := congrArg Complex.re hz; simpa [sq, Complex.mul_re, Complex.add_re] using this
    have him_eq : z.im * (2 * z.re + b) = 0 := by
      have := congrArg Complex.im hz
      have him0 : z.re * z.im + z.im * z.re + b * z.im = 0 := by
        simpa [sq, Complex.mul_im, Complex.add_im] using this
      linarith
    rcases mul_eq_zero.mp him_eq with hy | hx
    · by_contra hx_ge; push Not at hx_ge
      have hsq : 0 ≤ z.re ^ 2 := sq_nonneg _; have hprod : 0 ≤ b * z.re := mul_nonneg hb.le hx_ge
      rw [hy] at hre_eq; norm_num at hre_eq; linarith
    · linarith

/-- Evaluation of $\Delta_2(0) = -JK/2$. -/
@[simp] theorem phaseWaveMode2CharPoly_zero (J K τ : ℝ) :
    phaseWaveMode2CharPoly J K τ 0 = -(((J * K : ℝ) / 2 : ℝ) : ℂ) := by
  rw [phaseWaveMode2CharPoly_def, phaseWaveMu_def]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_mul,
    Complex.exp_zero]; push_cast; ring

/-- Stationary zero-crossing boundary: $\Delta_2(0) = 0 \iff JK = 0$. -/
theorem phaseWaveMode2CharPoly_zero_eq_zero_iff (J K τ : ℝ) :
    phaseWaveMode2CharPoly J K τ 0 = 0 ↔ J * K = 0 := by
  rw [phaseWaveMode2CharPoly_zero]
  have heq : -(((J * K : ℝ) / 2 : ℝ) : ℂ) = (((-(J * K) / 2 : ℝ) : ℂ)) := by push_cast; ring
  rw [heq, Complex.ofReal_eq_zero]; constructor <;> intro h <;> linarith

/-- Separation of $\Delta_2(\iota\omega) = 0$ into real and imaginary parts
(Eqs. (68)–(69)). -/
theorem phaseWaveMode2CharPoly_I_mul_eq_zero_iff (J K τ ω : ℝ) :
    phaseWaveMode2CharPoly J K τ (Complex.I * (ω : ℂ)) = 0 ↔
      -ω ^ 2 - (J + K) * ω * (Real.sin (ω * τ) / 4) +
        J * K * (((Real.cos (ω * τ) - 2) / 4) ^ 2 - (Real.sin (ω * τ) / 4) ^ 2 - 9 / 16) = 0 ∧
      -(J + K) * ω * ((Real.cos (ω * τ) - 2) / 4) -
        2 * J * K * ((Real.cos (ω * τ) - 2) / 4) * (Real.sin (ω * τ) / 4) = 0 := by
  set μR : ℝ := (Real.cos (ω * τ) - 2) / 4; set μI : ℝ := Real.sin (ω * τ) / 4
  have hmu : phaseWaveMu τ (Complex.I * (ω : ℂ)) = (μR : ℂ) - Complex.I * (μI : ℂ) := by
    rw [phaseWaveMu_def]
    have hexp : Complex.exp (-(Complex.I * (ω : ℂ)) * (τ : ℂ)) =
        Complex.exp (((-(ω * τ) : ℝ) : ℂ) * Complex.I) := by congr 1; push_cast; ring
    rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]; simp only [μR, μI]; push_cast; ring
  rw [Complex.ext_iff, phaseWaveMode2CharPoly_def, hmu]
  simp only [sq, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
    Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.zero_re, Complex.zero_im]
  norm_num; constructor <;> rintro ⟨hre, him⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Imaginary-part relation (Eq. (70)): $\sin(\omega\tau) = -\frac{2(J+K)}{JK}\omega$. -/
theorem sin_mul_delay_eq_of_phaseWaveMode2_hopf {J K τ ω : ℝ} (hJK : J * K ≠ 0)
    (hzero : phaseWaveMode2CharPoly J K τ (Complex.I * (ω : ℂ)) = 0) :
    Real.sin (ω * τ) = -(2 * (J + K) / (J * K)) * ω := by
  have hJ : J ≠ 0 := left_ne_zero_of_mul hJK; have hK : K ≠ 0 := right_ne_zero_of_mul hJK
  obtain ⟨_, him⟩ := (phaseWaveMode2CharPoly_I_mul_eq_zero_iff J K τ ω).mp hzero
  have hμR_ne : (Real.cos (ω * τ) - 2) / 4 ≠ 0 := by linarith [Real.cos_le_one (ω * τ)]
  have hfac : ((Real.cos (ω * τ) - 2) / 4) *
      (-(J + K) * ω - 2 * J * K * (Real.sin (ω * τ) / 4)) = 0 := by linarith
  have hlin : -(J + K) * ω - 2 * J * K * (Real.sin (ω * τ) / 4) = 0 :=
    (mul_eq_zero.mp hfac).resolve_left hμR_ne
  field_simp [hJ, hK]; linarith

/-- Quadratic relation Eq. (71) in $c = \cos(\omega\tau)$. -/
theorem cos_mul_delay_quad_of_phaseWaveMode2_hopf {J K τ ω : ℝ} (hJK : J * K ≠ 0)
    (hzero : phaseWaveMode2CharPoly J K τ (Complex.I * (ω : ℂ)) = 0) :
    Real.cos (ω * τ) ^ 2 - 2 * Real.cos (ω * τ) - 3 +
      4 * (J ^ 2 + K ^ 2) / (J ^ 2 * K ^ 2) * ω ^ 2 = 0 := by
  have hJ : J ≠ 0 := left_ne_zero_of_mul hJK; have hK : K ≠ 0 := right_ne_zero_of_mul hJK
  obtain ⟨hre, _⟩ := (phaseWaveMode2CharPoly_I_mul_eq_zero_iff J K τ ω).mp hzero
  have hsin := sin_mul_delay_eq_of_phaseWaveMode2_hopf hJK hzero
  have hpyth : Real.sin (ω * τ) ^ 2 = 1 - Real.cos (ω * τ) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (ω * τ)]
  have hre_exp : -16 * ω ^ 2 - 4 * (J + K) * ω * Real.sin (ω * τ) +
      J * K * ((Real.cos (ω * τ) - 2) ^ 2 - Real.sin (ω * τ) ^ 2 - 9) = 0 := by linarith
  rw [hpyth, hsin] at hre_exp; field_simp [hJ, hK] at hre_exp ⊢; linarith

/-- Linearized cosine relation (Eq. (72)):
$\cos(\omega\tau) = -1 - \frac{4\omega^2}{JK}$. -/
theorem cos_mul_delay_eq_of_phaseWaveMode2_hopf {J K τ ω : ℝ} (hJK : J * K ≠ 0)
    (hzero : phaseWaveMode2CharPoly J K τ (Complex.I * (ω : ℂ)) = 0) :
    Real.cos (ω * τ) = -1 - 4 * ω ^ 2 / (J * K) := by
  have hJ : J ≠ 0 := left_ne_zero_of_mul hJK; have hK : K ≠ 0 := right_ne_zero_of_mul hJK
  have hquad := cos_mul_delay_quad_of_phaseWaveMode2_hopf hJK hzero
  have hsin := sin_mul_delay_eq_of_phaseWaveMode2_hopf hJK hzero
  have hpyth : Real.cos (ω * τ) ^ 2 + Real.sin (ω * τ) ^ 2 - 1 = 0 := by
    linarith [Real.cos_sq_add_sin_sq (ω * τ)]
  rw [hsin] at hpyth
  have hdiff : (Real.cos (ω * τ) ^ 2 - 2 * Real.cos (ω * τ) - 3 +
      4 * (J ^ 2 + K ^ 2) / (J ^ 2 * K ^ 2) * ω ^ 2) -
      (Real.cos (ω * τ) ^ 2 + (-(2 * (J + K) / (J * K)) * ω) ^ 2 - 1) = 0 := by linarith
  have hgoal : (Real.cos (ω * τ) - (-1 - 4 * ω ^ 2 / (J * K))) * (2 * J ^ 2 * K ^ 2) = 0 := by
    field_simp [hJ, hK] at hdiff ⊢; ring_nf at hdiff ⊢; linarith
  linarith [(mul_eq_zero.mp hgoal).resolve_right (by positivity)]

/-- Hopf discriminant $\tilde{A} = -(J^2 + 4JK + K^2) = -((J+K)^2 + 2JK)$. -/
@[expose]
def phaseWaveHopfDisc (J K : ℝ) : ℝ := -(J ^ 2 + 4 * J * K + K ^ 2)

/-- Definitional unfolding of `phaseWaveHopfDisc`. -/
theorem phaseWaveHopfDisc_def (J K : ℝ) :
    phaseWaveHopfDisc J K = -(J ^ 2 + 4 * J * K + K ^ 2) := rfl

/-- Principal Hopf frequency $\omega_c = \frac{\sqrt{\tilde{A}}}{2}$. -/
@[expose]
noncomputable def phaseWaveHopfFreq (J K : ℝ) : ℝ := Real.sqrt (phaseWaveHopfDisc J K) / 2

/-- Definitional unfolding of `phaseWaveHopfFreq`. -/
theorem phaseWaveHopfFreq_def (J K : ℝ) :
    phaseWaveHopfFreq J K = Real.sqrt (phaseWaveHopfDisc J K) / 2 := rfl

/-- Principal ($n = 0$) critical delay $\tau_c(J, K)$. -/
@[expose]
noncomputable def phaseWaveCritDelay (J K : ℝ) : ℝ :=
  (4 / Real.sqrt (phaseWaveHopfDisc J K)) *
    Real.arctan ((J + K) / Real.sqrt (phaseWaveHopfDisc J K))

/-- Definitional unfolding of `phaseWaveCritDelay`. -/
theorem phaseWaveCritDelay_def (J K : ℝ) :
    phaseWaveCritDelay J K =
      (4 / Real.sqrt (phaseWaveHopfDisc J K)) *
        Real.arctan ((J + K) / Real.sqrt (phaseWaveHopfDisc J K)) := rfl

/-- Any purely imaginary root $\lambda = \iota\omega$ with $\omega > 0$ and $JK \neq 0$ requires
$\tilde{A} > 0$ and $\omega = \omega_c = \sqrt{\tilde{A}}/2$. -/
theorem phaseWaveMode2_hopf_freq_eq {J K τ ω : ℝ} (hJK : J * K ≠ 0) (hω : 0 < ω)
    (hzero : phaseWaveMode2CharPoly J K τ (Complex.I * (ω : ℂ)) = 0) :
    0 < phaseWaveHopfDisc J K ∧ ω = phaseWaveHopfFreq J K := by
  have hJ : J ≠ 0 := left_ne_zero_of_mul hJK; have hK : K ≠ 0 := right_ne_zero_of_mul hJK
  have hcos := cos_mul_delay_eq_of_phaseWaveMode2_hopf hJK hzero
  have hsin := sin_mul_delay_eq_of_phaseWaveMode2_hopf hJK hzero
  have hpyth : (-1 - 4 * ω ^ 2 / (J * K)) ^ 2 + (-(2 * (J + K) / (J * K)) * ω) ^ 2 - 1 = 0 := by
    rw [← hcos, ← hsin]; linarith [Real.cos_sq_add_sin_sq (ω * τ)]
  field_simp [hJ, hK] at hpyth
  have hpoly : 4 * ω ^ 2 * (4 * ω ^ 2 - phaseWaveHopfDisc J K) = 0 := by
    rw [phaseWaveHopfDisc]; linarith
  have hdisc_eq : 4 * ω ^ 2 = phaseWaveHopfDisc J K := by
    have := (mul_eq_zero.mp hpoly).resolve_left (by positivity); linarith
  refine ⟨by rw [← hdisc_eq]; positivity, ?_⟩
  rw [phaseWaveHopfFreq, ← hdisc_eq,
    show 4 * ω ^ 2 = (2 * ω) ^ 2 by ring, Real.sqrt_sq (by positivity)]; ring

private lemma arg_unit_complex_eq_two_arctan {c s : ℝ} (hunit : c ^ 2 + s ^ 2 = 1)
    (hc1 : 0 < 1 + c) :
    Complex.arg ((c : ℂ) + Complex.I * (s : ℂ)) = 2 * Real.arctan (s / (1 + c)) ∧
      (c : ℂ) + Complex.I * (s : ℂ) =
        Complex.exp (Complex.I * ((Complex.arg ((c : ℂ) + Complex.I * (s : ℂ)) : ℝ) : ℂ)) := by
  set α : ℝ := Real.arctan (s / (1 + c))
  have hα_lo : -Real.pi < 2 * α := by linarith [Real.neg_pi_div_two_lt_arctan (s / (1 + c))]
  have hα_hi : 2 * α < Real.pi := by linarith [Real.arctan_lt_pi_div_two (s / (1 + c))]
  have hcos_pos : 0 < Real.cos α := Real.cos_arctan_pos (s / (1 + c))
  have hsin_eq : Real.sin α = (s / (1 + c)) * Real.cos α := by
    refine (div_eq_iff hcos_pos.ne').mp ?_; rw [← Real.tan_eq_sin_div_cos]; exact Real.tan_arctan _
  have hcos_sq : Real.cos α ^ 2 = (1 + c) / 2 := by
    have hpyth := Real.sin_sq_add_cos_sq α; rw [hsin_eq] at hpyth
    have hc1_ne : 1 + c ≠ 0 := hc1.ne'
    have hmul : ((1 + c) ^ 2 + s ^ 2) * Real.cos α ^ 2 = (1 + c) ^ 2 := by
      have := congrArg (fun x ↦ x * (1 + c) ^ 2) hpyth; field_simp [hc1_ne] at this ⊢; linarith
    have hnum : (1 + c) ^ 2 + s ^ 2 = 2 * (1 + c) := by linear_combination hunit
    rw [hnum] at hmul; nlinarith
  have hcos2 : Real.cos (2 * α) = c := by rw [Real.cos_two_mul, hcos_sq]; ring
  have hsin2 : Real.sin (2 * α) = s := by
    have hmul_sin : Real.sin (2 * α) = 2 * (s / (1 + c)) * Real.cos α ^ 2 := by
      rw [Real.sin_two_mul, hsin_eq]; ring
    rw [hmul_sin, hcos_sq]; field_simp [hc1.ne']
  have hcs_eq : (c : ℂ) + Complex.I * (s : ℂ) =
      Complex.cos ((2 * α : ℝ) : ℂ) + Complex.sin ((2 * α : ℝ) : ℂ) * Complex.I := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos2, hsin2]; ring
  have harg : Complex.arg ((c : ℂ) + Complex.I * (s : ℂ)) = 2 * α := by
    rw [hcs_eq]; exact Complex.arg_cos_add_sin_mul_I ⟨hα_lo, hα_hi.le⟩
  refine ⟨harg, ?_⟩
  conv_rhs => rw [harg, mul_comm Complex.I, Complex.exp_mul_I]
  exact hcs_eq

/-- Principal Hopf branch theorem (Eqs. (74)–(78)):
for $J + K > 0$, $JK < 0$, and $\tilde{A} > 0$, the critical unit phasor $c_c + \iota s_c$ has
principal argument $2\arctan((J+K)/\sqrt{\tilde{A}})$, every branch delay
$\tau_c^{(n)} = (\mathrm{Arg}(c_c + \iota s_c) + 2\pi n)/\omega_c$ ($n \in \mathbb{Z}$) is a
Hopf crossing delay of $\Delta_2(\iota\omega_c) = 0$, and the principal ($n = 0$) delay equals
$\tau_c(J, K) = \frac{4}{\sqrt{\tilde{A}}}\arctan\bigl(\frac{J+K}{\sqrt{\tilde{A}}}\bigr) > 0$. -/
theorem phaseWaveMode2_hopf_principal_branch {J K : ℝ} (hsum : 0 < J + K) (hprod : J * K < 0)
    (hdisc : 0 < phaseWaveHopfDisc J K) :
    let ωc := phaseWaveHopfFreq J K
    let cc := -1 - 4 * ωc ^ 2 / (J * K)
    let sc := -(2 * (J + K) / (J * K)) * ωc
    0 < ωc ∧ 0 < sc ∧ cc ^ 2 + sc ^ 2 = 1 ∧
      ((cc : ℂ) + Complex.I * (sc : ℂ) =
        Complex.exp (Complex.I * ((Complex.arg ((cc : ℂ) + Complex.I * (sc : ℂ)) : ℝ) : ℂ))) ∧
      Complex.arg ((cc : ℂ) + Complex.I * (sc : ℂ)) =
        2 * Real.arctan ((J + K) / Real.sqrt (phaseWaveHopfDisc J K)) ∧
      Complex.arg ((cc : ℂ) + Complex.I * (sc : ℂ)) / ωc = phaseWaveCritDelay J K ∧
      0 < phaseWaveCritDelay J K ∧
      (∀ n : ℤ,
        phaseWaveMode2CharPoly J K
          ((Complex.arg ((cc : ℂ) + Complex.I * (sc : ℂ)) + 2 * Real.pi * (n : ℝ)) / ωc)
          (Complex.I * (ωc : ℂ)) = 0) ∧
      phaseWaveMode2CharPoly J K (phaseWaveCritDelay J K) (Complex.I * (ωc : ℂ)) = 0 := by
  intro ωc cc sc
  have hJK_ne : J * K ≠ 0 := hprod.ne
  have hJ : J ≠ 0 := left_ne_zero_of_mul hJK_ne; have hK : K ≠ 0 := right_ne_zero_of_mul hJK_ne
  have hsqA : Real.sqrt (phaseWaveHopfDisc J K) ^ 2 = phaseWaveHopfDisc J K := Real.sq_sqrt hdisc.le
  have hsqrt_pos : 0 < Real.sqrt (phaseWaveHopfDisc J K) := Real.sqrt_pos.mpr hdisc
  have hωc_pos : 0 < ωc := by dsimp only [ωc, phaseWaveHopfFreq]; positivity
  have h4ωc2 : 4 * ωc ^ 2 = phaseWaveHopfDisc J K := by
    dsimp only [ωc, phaseWaveHopfFreq]; rw [div_pow, hsqA]; ring
  have hωc2 : ωc ^ 2 = phaseWaveHopfDisc J K / 4 := by linarith
  have hsc_pos : 0 < sc := by
    dsimp only [sc]
    have hdiv_neg : 2 * (J + K) / (J * K) < 0 := div_neg_of_pos_of_neg (by positivity) hprod
    nlinarith
  have hunit : cc ^ 2 + sc ^ 2 = 1 := by
    dsimp only [cc, sc]; field_simp [hJ, hK]; rw [hωc2, phaseWaveHopfDisc]; ring
  have heq_c : 1 + cc = -(phaseWaveHopfDisc J K) / (J * K) := by dsimp only [cc]; rw [h4ωc2]; ring
  have hc1 : 0 < 1 + cc := by rw [heq_c]; exact div_pos_of_neg_of_neg (by linarith) hprod
  have hratio : sc / (1 + cc) = (J + K) / Real.sqrt (phaseWaveHopfDisc J K) := by
    have heq_s : sc = -((J + K) * Real.sqrt (phaseWaveHopfDisc J K)) / (J * K) := by
      dsimp only [sc, ωc, phaseWaveHopfFreq]; ring
    rw [heq_s, heq_c]; field_simp [hJ, hK, hsqrt_pos.ne', hdisc.ne']; nlinarith [hsqA]
  obtain ⟨harg_raw, hexp_arg⟩ := arg_unit_complex_eq_two_arctan hunit hc1
  have harg : Complex.arg ((cc : ℂ) + Complex.I * (sc : ℂ)) =
      2 * Real.arctan ((J + K) / Real.sqrt (phaseWaveHopfDisc J K)) := by rw [harg_raw, hratio]
  have hcrit_eq : Complex.arg ((cc : ℂ) + Complex.I * (sc : ℂ)) / ωc = phaseWaveCritDelay J K := by
    rw [harg, phaseWaveCritDelay]; dsimp only [ωc, phaseWaveHopfFreq]
    field_simp [hsqrt_pos.ne']; ring
  have hcrit_pos : 0 < phaseWaveCritDelay J K := by
    rw [phaseWaveCritDelay]
    have := Real.arctan_pos.mpr (div_pos hsum hsqrt_pos); positivity
  have hbranch : ∀ n : ℤ,
      phaseWaveMode2CharPoly J K
        ((Complex.arg ((cc : ℂ) + Complex.I * (sc : ℂ)) + 2 * Real.pi * (n : ℝ)) / ωc)
        (Complex.I * (ωc : ℂ)) = 0 := by
    intro n; set θ : ℝ := Complex.arg ((cc : ℂ) + Complex.I * (sc : ℂ))
    set τn : ℝ := (θ + 2 * Real.pi * (n : ℝ)) / ωc
    have hωτ : ωc * τn = θ + (n : ℝ) * (2 * Real.pi) := by
      dsimp only [τn]; rw [mul_div_cancel₀ _ hωc_pos.ne']; ring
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
    rw [phaseWaveMode2CharPoly_I_mul_eq_zero_iff, hcos_n, hsin_n]
    exact ⟨by dsimp only [cc, sc]; field_simp [hJ, hK]; rw [hωc2, phaseWaveHopfDisc]; ring,
      by dsimp only [cc, sc]; field_simp [hJ, hK]; ring⟩
  exact ⟨hωc_pos, hsc_pos, hunit, hexp_arg, harg, hcrit_eq, hcrit_pos, hbranch,
    by have h0 := hbranch 0; simpa [hcrit_eq] using h0⟩

end ModeTwoAndHopf

end Papers.arxiv_2605_11713
