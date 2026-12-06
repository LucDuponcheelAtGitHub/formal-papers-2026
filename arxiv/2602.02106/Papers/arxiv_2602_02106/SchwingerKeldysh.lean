module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeff Murugan, Hendrik J. R. van Zyl, "A
   Schwinger-Keldysh Formulation of Semiclassical Operator Dynamics", arXiv:2602.02106 (v2),
   https://arxiv.org/abs/2602.02106. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2602_02106.TightBinding
public import TauCeti.Analysis.Matrix.Normed

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Schwinger--Keldysh Closed-Time Generating Functional and Keldysh Rotation

Formalization of Section 3 (*A brief review of the Schwinger-Keldysh formalism*), the Section 4
introduction and Figure 1 (`SK-contour.png`), and the Section 5.1 final-time counting-field
insertion of Murugan and van Zyl (`arXiv:2602.02106v2`), under standard Lean axioms:
* **In--In Trace & Amplitude Decomposition**: `trace_heisenberg_eq_amplitude_sum_general`,
  `trace_heisenberg_eq_amplitude_sum`, and `trace_heisenbergOp_eq_amplitude_sum`.
* **Generating Functional & Duhamel Source Variation**: `krylovPosMatrix`, `skGenFun`,
  `skGenFun_zero_source`, `skGenFun_unitary_eq_one`, `hasDerivAt_skGenFun_quantumSource`,
  `neg_I_mul_deriv_skGenFun_quantumSource`, `hasDerivAt_log_skGenFun_quantumSource`,
  `neg_I_mul_deriv_log_skGenFun_quantumSource`, `skGenFun_classicalSource_const`, and
  `deriv_skGenFun_classicalSource_eq_zero`.
* **Final-Time Counting-Field Kick**: `skGenFun_finalTimeKick`,
  `hasDerivAt_skGenFun_finalTimeKick`, `neg_I_mul_deriv_skGenFun_finalTimeKick`, and
  `skGenFun_reversedFinalKick_eq_timeZero`.
* **Keldysh Rotation & Closed-Contour Mechanical Actions**: `keldyshClassical`, `keldyshQuantum`,
  `keldysh_kinetic_eq`, `keldysh_source_eq`, `freeParticleAction`,
  `freeParticle_sk_action_diff`, `harmonicOscillatorAction`, and
  `harmonicOscillator_sk_action_diff`.
-/

public section

namespace Papers.arxiv_2602_02106

open scoped ComplexConjugate Matrix

/-! ## 1. In--In Expectation Values and Amplitude Decomposition -/

/-- Matrix-element expansion of the in--in trace `Tr(ρ₀ U† X U)` into double initial indices
and double final indices, expressing forward and conjugate-backward transition amplitudes. -/
theorem trace_heisenberg_eq_amplitude_sum_general {d : ℕ}
    (U ρ₀ X : Matrix (Fin d) (Fin d) ℂ) :
    Matrix.trace (ρ₀ * Uᴴ * X * U) =
      ∑ xf : Fin d, ∑ xf' : Fin d, ∑ xi : Fin d, ∑ xi' : Fin d,
        ρ₀ xi xi' * U xf xi * starRingEnd ℂ (U xf' xi') * X xf' xf := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun xf _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun xf' _ ↦ ?_
  refine Finset.sum_congr rfl fun xi _ ↦ ?_
  refine Finset.sum_congr rfl fun xi' _ ↦ ?_
  ring

/-- Amplitude-times-amplitude decomposition of `Tr(ρ₀ U† X U)` for a diagonal observable `X`:
`∑ xf, ∑ xi, ∑ xi', ρ₀ xi xi' * U xf xi * conj(U xf xi') * X xf xf`. -/
theorem trace_heisenberg_eq_amplitude_sum {d : ℕ} (U ρ₀ X : Matrix (Fin d) (Fin d) ℂ)
    (hX : ∀ i j : Fin d, i ≠ j → X i j = 0) :
    Matrix.trace (ρ₀ * Uᴴ * X * U) =
      ∑ xf : Fin d, ∑ xi : Fin d, ∑ xi' : Fin d,
        ρ₀ xi xi' * U xf xi * starRingEnd ℂ (U xf xi') * X xf xf := by
  rw [trace_heisenberg_eq_amplitude_sum_general]
  refine Finset.sum_congr rfl fun xf _ ↦ ?_
  refine Finset.sum_eq_single xf (fun xf' _ hne ↦ ?_) (fun h ↦ absurd (Finset.mem_univ xf) h)
  refine Finset.sum_eq_zero fun xi _ ↦ Finset.sum_eq_zero fun xi' _ ↦ ?_
  rw [hX xf' xf hne, mul_zero]

/-- Amplitude-times-amplitude decomposition for the Heisenberg-evolved diagonal observable
`heisenbergOp H X t` under Hermitian Hamiltonian `H`. -/
theorem trace_heisenbergOp_eq_amplitude_sum {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : Hᴴ = H) (ρ₀ X : Matrix (Fin d) (Fin d) ℂ)
    (hX : ∀ i j : Fin d, i ≠ j → X i j = 0) (t : ℝ) :
    Matrix.trace (ρ₀ * heisenbergOp H X t) =
      ∑ xf : Fin d, ∑ xi : Fin d, ∑ xi' : Fin d,
        ρ₀ xi xi' * NormedSpace.exp ((-Complex.I * t) • H) xf xi *
          starRingEnd ℂ (NormedSpace.exp ((-Complex.I * t) • H) xf xi') * X xf xf := by
  have hHc : ((-Complex.I * (t : ℂ)) • H)ᴴ = (Complex.I * (t : ℂ)) • H := by
    simp [Matrix.conjTranspose_smul, hH]
  rw [heisenbergOp_apply, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hHc,
    Matrix.exp_conjTranspose]
  exact trace_heisenberg_eq_amplitude_sum _ ρ₀ X hX

/-! ## 2. Schwinger--Keldysh Generating Functional and Duhamel Source Variation -/

/-- Krylov position operator `n̂ = diag(0, 1, ..., d - 1)` on `Fin d`. -/
@[nolint defsWithUnderscore]
def krylovPosMatrix (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.diagonal (fun n : Fin d ↦ (n : ℂ))
theorem krylovPosMatrix_def (d : ℕ) :
    krylovPosMatrix d = Matrix.diagonal (fun n : Fin d ↦ (n : ℂ)) := by rw [krylovPosMatrix]
@[simp] theorem krylovPosMatrix_apply (d : ℕ) (i j : Fin d) :
    krylovPosMatrix d i j = if i = j then (i : ℂ) else 0 := by
  rw [krylovPosMatrix_def, Matrix.diagonal_apply]
theorem krylovPosMatrix_isHermitian (d : ℕ) : (krylovPosMatrix d)ᴴ = krylovPosMatrix d := by
  rw [krylovPosMatrix_def, Matrix.diagonal_conjTranspose]
  congr 1; ext n; simp

/-- Schwinger--Keldysh closed-contour generating functional `Z_SK[U₊, U₋] = Tr(U₊ ρ₀ U₋†)`. -/
@[nolint defsWithUnderscore]
def skGenFun {d : ℕ} (UPlus UMinus ρ₀ : Matrix (Fin d) (Fin d) ℂ) : ℂ :=
  Matrix.trace (UPlus * ρ₀ * UMinusᴴ)
theorem skGenFun_def {d : ℕ} :
    (skGenFun (d := d)) = fun UPlus UMinus ρ₀ ↦ Matrix.trace (UPlus * ρ₀ * UMinusᴴ) := by
  funext UPlus UMinus ρ₀; rw [skGenFun]
@[simp] theorem skGenFun_apply {d : ℕ} (UPlus UMinus ρ₀ : Matrix (Fin d) (Fin d) ℂ) :
    skGenFun UPlus UMinus ρ₀ = Matrix.trace (UPlus * ρ₀ * UMinusᴴ) := by rw [skGenFun]

theorem skGenFun_zero_source {d : ℕ} {U ρ₀ : Matrix (Fin d) (Fin d) ℂ}
    (hU : Uᴴ * U = 1) (hρ : Matrix.trace ρ₀ = 1) : skGenFun U U ρ₀ = 1 := by
  rw [skGenFun_apply, Matrix.trace_mul_comm (U * ρ₀) Uᴴ, ← Matrix.mul_assoc, hU,
    Matrix.one_mul, hρ]

theorem skGenFun_zero_source' {d : ℕ} {U ρ₀ : Matrix (Fin d) (Fin d) ℂ}
    (hU : U * Uᴴ = 1) (hρ : Matrix.trace ρ₀ = 1) : skGenFun U U ρ₀ = 1 :=
  skGenFun_zero_source ((Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin d))).mp hU) hρ

theorem exp_neg_I_smul_unitary {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : Hᴴ = H) (t : ℝ) :
    (NormedSpace.exp ((-Complex.I * t) • H))ᴴ * NormedSpace.exp ((-Complex.I * t) • H) = 1 := by
  rw [← Matrix.exp_conjTranspose,
    show ((-Complex.I * (t : ℂ)) • H)ᴴ = -((-Complex.I * (t : ℂ)) • H) by
      simp [Matrix.conjTranspose_smul, hH], Matrix.exp_neg_mul_exp]

theorem skGenFun_unitary_eq_one {d : ℕ} {H ρ₀ : Matrix (Fin d) (Fin d) ℂ}
    (hH : Hᴴ = H) (hρ : Matrix.trace ρ₀ = 1) (t : ℝ) :
    skGenFun (NormedSpace.exp ((-Complex.I * t) • H))
      (NormedSpace.exp ((-Complex.I * t) • H)) ρ₀ = 1 :=
  skGenFun_zero_source (exp_neg_I_smul_unitary hH t) hρ

/-- Classical-source normalization contrast: when forward and backward branches carry the same
unitary evolution `U J_c`, the generating functional is identically `1` independent of `J_c`. -/
theorem skGenFun_classicalSource_const {d : ℕ}
    (U : ℝ → Matrix (Fin d) (Fin d) ℂ) {ρ₀ : Matrix (Fin d) (Fin d) ℂ}
    (hU : ∀ J_c : ℝ, (U J_c)ᴴ * U J_c = 1) (hρ : Matrix.trace ρ₀ = 1) :
    (fun J_c : ℝ ↦ skGenFun (U J_c) (U J_c) ρ₀) = fun _ ↦ 1 :=
  funext fun J_c ↦ skGenFun_zero_source (hU J_c) hρ

/-- Differentiating with respect to a purely classical source `J_c` vanishes identically on
`Z_SK[J_c, J_c]`. -/
theorem deriv_skGenFun_classicalSource_eq_zero {d : ℕ}
    (U : ℝ → Matrix (Fin d) (Fin d) ℂ) {ρ₀ : Matrix (Fin d) (Fin d) ℂ}
    (hU : ∀ J_c : ℝ, (U J_c)ᴴ * U J_c = 1) (hρ : Matrix.trace ρ₀ = 1) (J₀ : ℝ) :
    deriv (fun J_c : ℝ ↦ skGenFun (U J_c) (U J_c) ρ₀) J₀ = 0 := by
  rw [skGenFun_classicalSource_const U hU hρ, deriv_const]

section SKDuhamel
open scoped Matrix.Norms.Operator
attribute [local instance] Matrix.linftyOpTopologicalSpace

private lemma hasDerivAt_exp_c_smul {d : ℕ} (c : ℂ) (H : Matrix (Fin d) (Fin d) ℂ) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((c * u) • H))
      ((c • H) * NormedSpace.exp ((c * t) • H)) t := by
  rw [show (fun u : ℝ ↦ NormedSpace.exp ((c * (u : ℂ)) • H)) =
    fun u : ℝ ↦ NormedSpace.exp (u • (c • H)) from funext fun u ↦ by
      rw [← Complex.coe_smul, smul_smul, mul_comm (u : ℂ) c]]
  have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (c • H) t
  rwa [← Complex.coe_smul, smul_smul, mul_comm (t : ℂ) c] at h

private lemma duhamel_integrand_eq {d : ℕ} (H N : Matrix (Fin d) (Fin d) ℂ)
    (η : ℝ → ℝ) {U : ℝ → ℝ → Matrix (Fin d) (Fin d) ℂ}
    (hUderiv : ∀ ε s, HasDerivAt (fun r ↦ U ε r)
      (-Complex.I • (H - ((ε * η s : ℝ) : ℂ) • N) * U ε s) s) (ε s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ NormedSpace.exp ((Complex.I * r) • H) * U ε r)
      (ε • (Complex.I • ((η s : ℝ) : ℂ) •
        (NormedSpace.exp ((Complex.I * s) • H) * N * U ε s))) s := by
  have hexp : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((Complex.I * u) • H))
      (NormedSpace.exp ((Complex.I * s) • H) * (Complex.I • H)) s := by
    rw [show (fun u : ℝ ↦ NormedSpace.exp ((Complex.I * (u : ℂ)) • H)) =
      fun u : ℝ ↦ NormedSpace.exp (u • (Complex.I • H)) from funext fun u ↦ by
        rw [← Complex.coe_smul, smul_smul, mul_comm (u : ℂ) Complex.I]]
    have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) (Complex.I • H) s
    rwa [← Complex.coe_smul, smul_smul, mul_comm (s : ℂ) Complex.I] at h
  refine (hexp.mul (hUderiv ε s)).congr_deriv ?_
  have h0 : NormedSpace.exp ((Complex.I * (s : ℂ)) • H) * (Complex.I • H) * U ε s +
      NormedSpace.exp ((Complex.I * (s : ℂ)) • H) * (-Complex.I • H * U ε s) = 0 := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, neg_smul, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.mul_assoc, add_neg_cancel]
  simp only [smul_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Complex.ofReal_mul, smul_smul, Matrix.mul_assoc] at h0 ⊢
  rw [← add_sub_assoc, h0, zero_sub]; ext i j; simp [Complex.real_smul]; ring

private lemma skPropagator_zero_source {d : ℕ} (H N : Matrix (Fin d) (Fin d) ℂ) (η : ℝ → ℝ)
    {U : ℝ → ℝ → Matrix (Fin d) (Fin d) ℂ}
    (hUderiv : ∀ ε s, HasDerivAt (fun r ↦ U ε r)
      (-Complex.I • (H - ((ε * η s : ℝ) : ℂ) • N) * U ε s) s)
    (hU0 : ∀ ε, U ε 0 = 1) (s : ℝ) :
    U 0 s = NormedSpace.exp ((-Complex.I * s) • H) := by
  have hd0 : ∀ r : ℝ,
      HasDerivAt (fun x : ℝ ↦ NormedSpace.exp ((Complex.I * (x : ℂ)) • H) * U 0 x) 0 r :=
    fun r ↦ by simpa using duhamel_integrand_eq H N η hUderiv 0 r
  have hEs : NormedSpace.exp ((Complex.I * (s : ℂ)) • H) * U 0 s = 1 :=
    (is_const_of_deriv_eq_zero (fun r ↦ (hd0 r).differentiableAt)
      (fun r ↦ (hd0 r).deriv) s 0).trans (by simp [hU0 0])
  have hneg : (-Complex.I * (s : ℂ)) • H = -((Complex.I * (s : ℂ)) • H) := by
    rw [← neg_smul, neg_mul]
  rw [← Matrix.one_mul (U 0 s), ← Matrix.exp_neg_mul_exp ((Complex.I * (s : ℂ)) • H),
    Matrix.mul_assoc]
  erw [hEs]
  rw [Matrix.mul_one, ← hneg]
  congr! 2

/-- Duhamel / Schwinger--Keldysh first-variation theorem: differentiating
`Z(ε) = Tr(U_{ε/2}(t, 0) ρ₀ U_{-ε/2}(t, 0)†)` at `ε = 0` gives `i ∫₀ᵗ η(s) Tr(ρ₀ N(s)) ds`. -/
theorem hasDerivAt_skGenFun_quantumSource {d : ℕ}
    {H N : Matrix (Fin d) (Fin d) ℂ} (hH : Hᴴ = H) (hN : Nᴴ = N)
    (ρ₀ : Matrix (Fin d) (Fin d) ℂ) {η : ℝ → ℝ} (hη : Continuous η)
    {U : ℝ → ℝ → Matrix (Fin d) (Fin d) ℂ} (hUc1 : ContDiff ℝ 1 (Function.uncurry U))
    (hUderiv : ∀ ε s, HasDerivAt (fun r ↦ U ε r)
      (-Complex.I • (H - ((ε * η s : ℝ) : ℂ) • N) * U ε s) s)
    (hU0 : ∀ ε, U ε 0 = 1) (t : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ skGenFun (U (ε / 2) t) (U (-ε / 2) t) ρ₀)
      (Complex.I * ∫ s in (0 : ℝ)..t,
        ((η s : ℝ) : ℂ) * Matrix.trace (ρ₀ * heisenbergOp H N s)) 0 := by
  let E : ℝ → Matrix (Fin d) (Fin d) ℂ := fun s ↦ NormedSpace.exp ((Complex.I * s) • H)
  let W : ℝ → ℝ → Matrix (Fin d) (Fin d) ℂ := fun ε s ↦ E s * U ε s
  let G : ℝ → ℝ → Matrix (Fin d) (Fin d) ℂ :=
    fun ε s ↦ Complex.I • (((η s : ℝ) : ℂ) • (E s * N * U ε s))
  let F : ℝ → Matrix (Fin d) (Fin d) ℂ := fun ε ↦ ∫ s in (0 : ℝ)..t, G ε s
  have hE_cont : Continuous E := NormedSpace.exp_continuous.comp
    ((continuous_const.mul Complex.continuous_ofReal).smul continuous_const)
  have hU_cont : Continuous (Function.uncurry U) := by
    rw [Matrix.linftyOpTopologicalSpace_eq]; exact hUc1.continuous
  have hW0 : ∀ s, U 0 s = NormedSpace.exp ((-Complex.I * s) • H) :=
    skPropagator_zero_source H N η hUderiv hU0
  have hW_diff : ∀ ε, W ε t - 1 = ε • F ε := fun ε ↦ by
    have hG_cont : Continuous (fun s ↦ G ε s) :=
      ((Complex.continuous_ofReal.comp hη).smul ((hE_cont.mul continuous_const).mul
        (hU_cont.comp (continuous_const.prodMk continuous_id)))).const_smul Complex.I
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ duhamel_integrand_eq H N η hUderiv ε s)
      ((hG_cont.const_smul ε).intervalIntegrable 0 t)
    change ∫ y in (0 : ℝ)..t, ε • G ε y = W ε t - W ε 0 at hftc
    rw [show W ε 0 = 1 by simp [W, E, hU0 ε], intervalIntegral.integral_smul] at hftc
    exact hftc.symm
  have hF_cont : Continuous F :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := MeasureTheory.volume)
      (((Complex.continuous_ofReal.comp (hη.comp continuous_snd)).smul
        (((hE_cont.comp continuous_snd).mul continuous_const).mul hU_cont)).const_smul Complex.I)
      0 t
  have hW_deriv : HasDerivAt (fun ε ↦ W ε t) (F 0) 0 := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have hW0t : W 0 t = 1 := by
      dsimp [W, E]; rw [hW0 t, show (-Complex.I * (t : ℂ)) • H = -((Complex.I * (t : ℂ)) • H) by
        rw [← neg_smul, neg_mul]]; exact Matrix.exp_mul_exp_neg ((Complex.I * (t : ℂ)) • H)
    rw [show (fun ε : ℝ ↦ W (0 + ε) t - W 0 t - ε • F 0) = fun ε : ℝ ↦ ε • (F ε - F 0) from
      funext fun ε ↦ by rw [zero_add, hW0t, hW_diff ε, smul_sub], Asymptotics.isLittleO_iff]
    intro c hc
    have htend : Filter.Tendsto (fun ε : ℝ ↦ ‖F ε - F 0‖) (nhds 0) (nhds 0) := by
      simpa using ((hF_cont.continuousAt.tendsto (x := (0 : ℝ))).sub_const (F 0)).norm
    filter_upwards [htend (Metric.ball_mem_nhds 0 hc)] with ε hε
    change dist ‖F ε - F 0‖ 0 < c at hε
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hε
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right hε.le (abs_nonneg ε)
  let U₀ : Matrix (Fin d) (Fin d) ℂ := NormedSpace.exp ((-Complex.I * t) • H)
  have hU_deriv0 : HasDerivAt (fun ε ↦ U ε t) (U₀ * F 0) 0 := by
    have hfn : (fun ε ↦ U ε t) = fun ε ↦ U₀ * W ε t := funext fun ε ↦ by
      have hneg : (-Complex.I * (t : ℂ)) • H = -((Complex.I * (t : ℂ)) • H) := by
        rw [← neg_smul, neg_mul]
      rw [← Matrix.one_mul (U ε t), ← Matrix.exp_neg_mul_exp ((Complex.I * (t : ℂ)) • H)]
      change (NormedSpace.exp (-((Complex.I * (t : ℂ)) • H)) * E t) * U ε t = _
      rw [Matrix.mul_assoc, ← hneg]
    rw [hfn]; exact hW_deriv.const_mul U₀
  let I₀ : Matrix (Fin d) (Fin d) ℂ := ∫ s in (0 : ℝ)..t, ((η s : ℝ) : ℂ) • heisenbergOp H N s
  have hF0_eq : F 0 = Complex.I • I₀ := by
    have hG0 : (fun s ↦ G 0 s) = fun s ↦ Complex.I • (((η s : ℝ) : ℂ) • heisenbergOp H N s) :=
      funext fun s ↦ by dsimp only [G, E]; rw [hW0 s]; rfl
    simp only [F, hG0, intervalIntegral.integral_smul, I₀]
  have hintI : IntervalIntegrable (fun s ↦ ((η s : ℝ) : ℂ) • heisenbergOp H N s)
      MeasureTheory.volume 0 t :=
    ((Complex.continuous_ofReal.comp hη).smul ((hE_cont.mul continuous_const).mul
      (NormedSpace.exp_continuous.comp ((continuous_const.mul Complex.continuous_ofReal).smul
        continuous_const)))).intervalIntegrable 0 t
  let conjL : Matrix (Fin d) (Fin d) ℂ →L[ℝ] Matrix (Fin d) (Fin d) ℂ :=
    { toLinearMap :=
        { toFun := Matrix.conjTranspose, map_add' := Matrix.conjTranspose_add
          map_smul' := fun r A ↦ by simp [Matrix.conjTranspose_smul] }
      cont := by rw [Matrix.linftyOpTopologicalSpace_eq]; exact continuous_star }
  have hI₀_herm : I₀ᴴ = I₀ := by
    change conjL I₀ = I₀; rw [← conjL.intervalIntegral_comp_comm hintI]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    change (((η s : ℝ) : ℂ) • heisenbergOp H N s)ᴴ = ((η s : ℝ) : ℂ) • heisenbergOp H N s
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      heisenbergOp_isHermitian hH hN s]
  have hUplus : HasDerivAt (fun ε : ℝ ↦ U (ε / 2) t)
      ((1 / 2 : ℝ) • (U₀ * (Complex.I • I₀))) 0 :=
    (hU_deriv0.scomp_of_eq 0 ((hasDerivAt_id (0 : ℝ)).div_const 2) (by norm_num)).congr_deriv
      (by rw [hF0_eq])
  have hUminus : HasDerivAt (fun ε : ℝ ↦ (U (-ε / 2) t)ᴴ)
      ((1 / 2 : ℝ) • ((Complex.I • I₀) * U₀ᴴ)) 0 := by
    refine ((conjL.hasFDerivAt.comp_hasDerivAt 0 hU_deriv0).scomp_of_eq 0
      ((hasDerivAt_id (0 : ℝ)).neg.div_const 2) (by norm_num)).congr_deriv ?_
    have hc_val : conjL (U₀ * F 0) = -((Complex.I • I₀) * U₀ᴴ) := by
      change (U₀ * F 0)ᴴ = -((Complex.I • I₀) * U₀ᴴ)
      rw [hF0_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, Complex.star_def,
        Complex.conj_I, hI₀_herm, neg_smul, Matrix.neg_mul]
    rw [hc_val, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, neg_smul, smul_neg, neg_neg]
  let trL : Matrix (Fin d) (Fin d) ℂ →L[ℂ] ℂ :=
    { toLinearMap := Matrix.traceLinearMap (Fin d) ℂ ℂ, cont := continuous_id.matrix_trace }
  have hprod : HasDerivAt (fun ε : ℝ ↦ U (ε / 2) t * ρ₀ * (U (-ε / 2) t)ᴴ)
      (((1 / 2 : ℝ) • (U₀ * (Complex.I • I₀))) * ρ₀ * U₀ᴴ +
        U₀ * ρ₀ * ((1 / 2 : ℝ) • ((Complex.I • I₀) * U₀ᴴ))) 0 := by
    have hp := (hUplus.mul_const ρ₀).mul hUminus
    rwa [show U (0 / 2) t = U₀ by simp [U₀, hW0 t],
      show (U (-0 / 2) t)ᴴ = U₀ᴴ by simp [U₀, hW0 t]] at hp
  have hZ := (trL.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hprod
  refine (hZ.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  have hunit : U₀ᴴ * U₀ = 1 := exp_neg_I_smul_unitary hH t
  have ht1 : Matrix.trace (U₀ * I₀ * ρ₀ * U₀ᴴ) = Matrix.trace (ρ₀ * I₀) := by
    rw [Matrix.trace_mul_comm _ U₀ᴴ, ← Matrix.mul_assoc U₀ᴴ, ← Matrix.mul_assoc U₀ᴴ, hunit,
      Matrix.one_mul, Matrix.trace_mul_comm I₀ ρ₀]
  have ht2 : Matrix.trace (U₀ * ρ₀ * (I₀ * U₀ᴴ)) = Matrix.trace (ρ₀ * I₀) := by
    rw [← Matrix.mul_assoc (U₀ * ρ₀), Matrix.trace_mul_comm _ U₀ᴴ, ← Matrix.mul_assoc U₀ᴴ,
      ← Matrix.mul_assoc U₀ᴴ, hunit, Matrix.one_mul]
  have htr_eq : (trL.restrictScalars ℝ)
      (((1 / 2 : ℝ) • (U₀ * (Complex.I • I₀))) * ρ₀ * U₀ᴴ +
        U₀ * ρ₀ * ((1 / 2 : ℝ) • ((Complex.I • I₀) * U₀ᴴ))) =
      Complex.I * Matrix.trace (ρ₀ * I₀) := by
    change Matrix.trace (((1 / 2 : ℝ) • (U₀ * (Complex.I • I₀))) * ρ₀ * U₀ᴴ +
      U₀ * ρ₀ * ((1 / 2 : ℝ) • ((Complex.I • I₀) * U₀ᴴ))) = Complex.I * Matrix.trace (ρ₀ * I₀)
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
      Complex.real_smul, smul_eq_mul]; rw [ht1, ht2]; push_cast; ring
  rw [htr_eq]; congr 1
  have hint_eq := ((trL.comp (ContinuousLinearMap.mul ℂ (Matrix (Fin d) (Fin d) ℂ) ρ₀)
    ).intervalIntegral_comp_comm hintI).symm
  change Matrix.trace (ρ₀ * I₀) = ∫ s in (0 : ℝ)..t,
    Matrix.trace (ρ₀ * (((η s : ℝ) : ℂ) • heisenbergOp H N s)) at hint_eq
  refine hint_eq.trans (intervalIntegral.integral_congr fun s _ ↦ ?_)
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

theorem neg_I_mul_deriv_skGenFun_quantumSource {d : ℕ}
    {H N : Matrix (Fin d) (Fin d) ℂ} (hH : Hᴴ = H) (hN : Nᴴ = N)
    (ρ₀ : Matrix (Fin d) (Fin d) ℂ) {η : ℝ → ℝ} (hη : Continuous η)
    {U : ℝ → ℝ → Matrix (Fin d) (Fin d) ℂ} (hUc1 : ContDiff ℝ 1 (Function.uncurry U))
    (hUderiv : ∀ ε s, HasDerivAt (fun r ↦ U ε r)
      (-Complex.I • (H - ((ε * η s : ℝ) : ℂ) • N) * U ε s) s)
    (hU0 : ∀ ε, U ε 0 = 1) (t : ℝ) :
    (-Complex.I) * deriv (fun ε : ℝ ↦ skGenFun (U (ε / 2) t) (U (-ε / 2) t) ρ₀) 0 =
      ∫ s in (0 : ℝ)..t, ((η s : ℝ) : ℂ) * Matrix.trace (ρ₀ * heisenbergOp H N s) := by
  rw [(hasDerivAt_skGenFun_quantumSource hH hN ρ₀ hη hUc1 hUderiv hU0 t).deriv, ← mul_assoc]; simp

/-- Logarithmic quantum-source derivative at normalized `Z_SK(0) = Tr(ρ₀) = 1`:
`d/dε|_{ε=0} log Z_SK(ε) = i ∫₀ᵗ η(s) Tr(ρ₀ N(s)) ds`. -/
theorem hasDerivAt_log_skGenFun_quantumSource {d : ℕ}
    {H N : Matrix (Fin d) (Fin d) ℂ} (hH : Hᴴ = H) (hN : Nᴴ = N)
    {ρ₀ : Matrix (Fin d) (Fin d) ℂ} (hρ : Matrix.trace ρ₀ = 1)
    {η : ℝ → ℝ} (hη : Continuous η)
    {U : ℝ → ℝ → Matrix (Fin d) (Fin d) ℂ} (hUc1 : ContDiff ℝ 1 (Function.uncurry U))
    (hUderiv : ∀ ε s, HasDerivAt (fun r ↦ U ε r)
      (-Complex.I • (H - ((ε * η s : ℝ) : ℂ) • N) * U ε s) s)
    (hU0 : ∀ ε, U ε 0 = 1) (t : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ Complex.log (skGenFun (U (ε / 2) t) (U (-ε / 2) t) ρ₀))
      (Complex.I * ∫ s in (0 : ℝ)..t,
        ((η s : ℝ) : ℂ) * Matrix.trace (ρ₀ * heisenbergOp H N s)) 0 := by
  have hZ := hasDerivAt_skGenFun_quantumSource hH hN ρ₀ hη hUc1 hUderiv hU0 t
  have hZ0 : skGenFun (U ((0 : ℝ) / 2) t) (U (-(0 : ℝ) / 2) t) ρ₀ = 1 := by
    have hUzero := skPropagator_zero_source H N η hUderiv hU0 t
    rw [zero_div, neg_zero, zero_div, hUzero]
    exact skGenFun_unitary_eq_one hH hρ t
  have hcl := hZ.clog_real (by rw [hZ0]; exact Complex.one_mem_slitPlane)
  rwa [hZ0, div_one] at hcl

/-- Schwinger--Keldysh expectation-value extraction from the normalized generating functional:
`-i d/dε|_{ε=0} log Z_SK(ε) = ∫₀ᵗ η(s) Tr(ρ₀ N(s)) ds`. -/
theorem neg_I_mul_deriv_log_skGenFun_quantumSource {d : ℕ}
    {H N : Matrix (Fin d) (Fin d) ℂ} (hH : Hᴴ = H) (hN : Nᴴ = N)
    {ρ₀ : Matrix (Fin d) (Fin d) ℂ} (hρ : Matrix.trace ρ₀ = 1)
    {η : ℝ → ℝ} (hη : Continuous η)
    {U : ℝ → ℝ → Matrix (Fin d) (Fin d) ℂ} (hUc1 : ContDiff ℝ 1 (Function.uncurry U))
    (hUderiv : ∀ ε s, HasDerivAt (fun r ↦ U ε r)
      (-Complex.I • (H - ((ε * η s : ℝ) : ℂ) • N) * U ε s) s)
    (hU0 : ∀ ε, U ε 0 = 1) (t : ℝ) :
    (-Complex.I) *
        deriv (fun ε : ℝ ↦ Complex.log (skGenFun (U (ε / 2) t) (U (-ε / 2) t) ρ₀)) 0 =
      ∫ s in (0 : ℝ)..t, ((η s : ℝ) : ℂ) * Matrix.trace (ρ₀ * heisenbergOp H N s) := by
  rw [(hasDerivAt_log_skGenFun_quantumSource hH hN hρ hη hUc1 hUderiv hU0 t).deriv,
    ← mul_assoc]
  simp
end SKDuhamel

/-! ## 3. Final-Time Counting-Field Representation -/

/-- Time-ordered final-time counting-field representation:
`Z(χ) = Tr(e^{i(χ/2)N} e^{-itH} ρ₀ (e^{-i(χ/2)N} e^{-itH})†) = Tr(ρ₀ e^{itH} e^{iχN} e^{-itH})`.
-/
theorem skGenFun_finalTimeKick {d : ℕ} {H N : Matrix (Fin d) (Fin d) ℂ}
    (hH : Hᴴ = H) (hN : Nᴴ = N) (ρ₀ : Matrix (Fin d) (Fin d) ℂ) (t χ : ℝ) :
    skGenFun
      (NormedSpace.exp ((Complex.I * (χ / 2)) • N) * NormedSpace.exp ((-Complex.I * t) • H))
      (NormedSpace.exp ((-Complex.I * (χ / 2)) • N) * NormedSpace.exp ((-Complex.I * t) • H)) ρ₀ =
      Matrix.trace (ρ₀ * NormedSpace.exp ((Complex.I * t) • H) *
        NormedSpace.exp ((Complex.I * χ) • N) * NormedSpace.exp ((-Complex.I * t) • H)) := by
  rw [skGenFun_apply, Matrix.conjTranspose_mul, ← Matrix.exp_conjTranspose,
    ← Matrix.exp_conjTranspose]
  have hHc : ((-Complex.I * (t : ℂ)) • H)ᴴ = (Complex.I * (t : ℂ)) • H := by
    simp [Matrix.conjTranspose_smul, hH]
  have hNc : ((-Complex.I * (↑χ / 2 : ℂ)) • N)ᴴ = (Complex.I * (↑χ / 2 : ℂ)) • N := by
    simp [Matrix.conjTranspose_smul, hN]
  have hadd : (Complex.I * (↑χ / 2 : ℂ)) • N + (Complex.I * (↑χ / 2 : ℂ)) • N =
      (Complex.I * (χ : ℂ)) • N := by rw [← add_smul]; congr 1; ring
  rw [hHc, hNc, Matrix.trace_mul_comm _ (NormedSpace.exp ((Complex.I * (t : ℂ)) • H) *
    NormedSpace.exp ((Complex.I * (↑χ / 2 : ℂ)) • N))]
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm (NormedSpace.exp ((Complex.I * (t : ℂ)) • H)) _]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (NormedSpace.exp ((Complex.I * (↑χ / 2 : ℂ)) • N))
    (NormedSpace.exp ((Complex.I * (↑χ / 2 : ℂ)) • N)),
    ← Matrix.exp_add_of_commute _ _ (Commute.refl _), hadd,
    Matrix.trace_mul_comm (NormedSpace.exp ((Complex.I * (χ : ℂ)) • N)) _]
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H)) _]
  simp only [Matrix.mul_assoc]

section FinalTimeDeriv
open scoped Matrix.Norms.Operator
attribute [local instance] Matrix.linftyOpTopologicalSpace

theorem hasDerivAt_skGenFun_finalTimeKick {d : ℕ} {H N : Matrix (Fin d) (Fin d) ℂ}
    (hH : Hᴴ = H) (hN : Nᴴ = N) (ρ₀ : Matrix (Fin d) (Fin d) ℂ) (t : ℝ) :
    HasDerivAt (fun χ : ℝ ↦ skGenFun
      (NormedSpace.exp ((Complex.I * (χ / 2)) • N) * NormedSpace.exp ((-Complex.I * t) • H))
      (NormedSpace.exp ((-Complex.I * (χ / 2)) • N) * NormedSpace.exp ((-Complex.I * t) • H)) ρ₀)
      (Complex.I * Matrix.trace (ρ₀ * heisenbergOp H N t)) 0 := by
  have heq : (fun χ : ℝ ↦ skGenFun
      (NormedSpace.exp ((Complex.I * (χ / 2)) • N) * NormedSpace.exp ((-Complex.I * t) • H))
      (NormedSpace.exp ((-Complex.I * (χ / 2)) • N) * NormedSpace.exp ((-Complex.I * t) • H)) ρ₀) =
      fun χ : ℝ ↦ Matrix.trace (ρ₀ * NormedSpace.exp ((Complex.I * t) • H) *
        NormedSpace.exp ((Complex.I * χ) • N) * NormedSpace.exp ((-Complex.I * t) • H)) :=
    funext fun χ ↦ skGenFun_finalTimeKick hH hN ρ₀ t χ
  rw [heq]
  have hexp : HasDerivAt (fun χ : ℝ ↦ NormedSpace.exp ((Complex.I * (χ : ℂ)) • N))
      (Complex.I • N) 0 := by
    simpa using hasDerivAt_exp_c_smul Complex.I N 0
  let trL : Matrix (Fin d) (Fin d) ℂ →L[ℂ] ℂ :=
    { toLinearMap := Matrix.traceLinearMap (Fin d) ℂ ℂ, cont := continuous_id.matrix_trace }
  have hz := (trL.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
    ((hexp.const_mul (ρ₀ * NormedSpace.exp ((Complex.I * t) • H))).mul_const
      (NormedSpace.exp ((-Complex.I * t) • H)))
  change HasDerivAt (fun χ : ℝ ↦ Matrix.trace (ρ₀ * NormedSpace.exp ((Complex.I * t) • H) *
    NormedSpace.exp ((Complex.I * χ) • N) * NormedSpace.exp ((-Complex.I * t) • H)))
    (Matrix.trace ((ρ₀ * NormedSpace.exp ((Complex.I * t) • H) * (Complex.I • N)) *
      NormedSpace.exp ((-Complex.I * t) • H))) 0 at hz
  refine hz.congr_deriv ?_
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (NormedSpace.exp ((Complex.I * (t : ℂ)) • H)) N]
  exact congrArg (Complex.I * Matrix.trace ·) rfl

theorem neg_I_mul_deriv_skGenFun_finalTimeKick {d : ℕ} {H N : Matrix (Fin d) (Fin d) ℂ}
    (hH : Hᴴ = H) (hN : Nᴴ = N) (ρ₀ : Matrix (Fin d) (Fin d) ℂ) (t : ℝ) :
    (-Complex.I) * deriv (fun χ : ℝ ↦ skGenFun
      (NormedSpace.exp ((Complex.I * (χ / 2)) • N) * NormedSpace.exp ((-Complex.I * t) • H))
      (NormedSpace.exp ((-Complex.I * (χ / 2)) • N) * NormedSpace.exp ((-Complex.I * t) • H))
      ρ₀) 0 = Matrix.trace (ρ₀ * heisenbergOp H N t) := by
  rw [(hasDerivAt_skGenFun_finalTimeKick hH hN ρ₀ t).deriv, ← mul_assoc]; simp
end FinalTimeDeriv

/-- With reversed factor ordering `exp(-i t H) exp(±i (χ/2) N)`, the `exp(±i t H)` factors
cancel under the trace, yielding the initial-time expectation `Tr(ρ₀ exp(i χ N))`. -/
theorem skGenFun_reversedFinalKick_eq_timeZero {d : ℕ} {H N : Matrix (Fin d) (Fin d) ℂ}
    (hH : Hᴴ = H) (hN : Nᴴ = N) (ρ₀ : Matrix (Fin d) (Fin d) ℂ) (t χ : ℝ) :
    skGenFun
      (NormedSpace.exp ((-Complex.I * t) • H) * NormedSpace.exp ((Complex.I * (χ / 2)) • N))
      (NormedSpace.exp ((-Complex.I * t) • H) * NormedSpace.exp ((-Complex.I * (χ / 2)) • N))
      ρ₀ = Matrix.trace (ρ₀ * NormedSpace.exp ((Complex.I * χ) • N)) := by
  rw [skGenFun_apply, Matrix.conjTranspose_mul, ← Matrix.exp_conjTranspose,
    ← Matrix.exp_conjTranspose]
  have hHc : ((-Complex.I * (t : ℂ)) • H)ᴴ = (Complex.I * (t : ℂ)) • H := by
    simp [Matrix.conjTranspose_smul, hH]
  have hNc : ((-Complex.I * (↑χ / 2 : ℂ)) • N)ᴴ = (Complex.I * (↑χ / 2 : ℂ)) • N := by
    simp [Matrix.conjTranspose_smul, hN]
  have hadd : (Complex.I * (↑χ / 2 : ℂ)) • N + (Complex.I * (↑χ / 2 : ℂ)) • N =
      (Complex.I * (χ : ℂ)) • N := by rw [← add_smul]; congr 1; ring
  rw [hHc, hNc, Matrix.trace_mul_comm _ (NormedSpace.exp ((Complex.I * (↑χ / 2 : ℂ)) • N) *
    NormedSpace.exp ((Complex.I * (t : ℂ)) • H))]
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm (NormedSpace.exp ((Complex.I * (↑χ / 2 : ℂ)) • N)) _]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (NormedSpace.exp ((Complex.I * (t : ℂ)) • H))
    (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H)),
    show (-Complex.I * (t : ℂ)) • H = -((Complex.I * (t : ℂ)) • H) by rw [← neg_smul, neg_mul],
    Matrix.exp_mul_exp_neg, Matrix.one_mul,
    ← Matrix.mul_assoc (NormedSpace.exp ((Complex.I * (↑χ / 2 : ℂ)) • N)) ρ₀,
    Matrix.trace_mul_comm (NormedSpace.exp ((Complex.I * (↑χ / 2 : ℂ)) • N) * ρ₀)
      (NormedSpace.exp ((Complex.I * (↑χ / 2 : ℂ)) • N)),
    ← Matrix.mul_assoc, ← Matrix.exp_add_of_commute _ _ (Commute.refl _), hadd,
    Matrix.trace_mul_comm _ ρ₀]

/-! ## 4. Keldysh Rotation and Closed-Contour Mechanical Actions -/

/-- Classical (average) Keldysh field `x_c = (x₊ + x₋) / 2`. -/
@[nolint defsWithUnderscore]
def keldyshClassical {α : Type*} [Add α] [Div α] [OfNat α 2] (xPlus xMinus : α) : α :=
  (xPlus + xMinus) / 2
theorem keldyshClassical_def {α : Type*} [Add α] [Div α] [OfNat α 2] :
    (keldyshClassical (α := α)) = fun xPlus xMinus ↦ (xPlus + xMinus) / 2 := by
  funext xPlus xMinus; rw [keldyshClassical]
@[simp]
theorem keldyshClassical_apply {α : Type*} [Add α] [Div α] [OfNat α 2] (xPlus xMinus : α) :
    keldyshClassical xPlus xMinus = (xPlus + xMinus) / 2 := by rw [keldyshClassical]

/-- Quantum (difference) Keldysh field `x_q = x₊ - x₋`. -/
@[nolint defsWithUnderscore]
def keldyshQuantum {α : Type*} [Sub α] (xPlus xMinus : α) : α := xPlus - xMinus
theorem keldyshQuantum_def {α : Type*} [Sub α] :
    (keldyshQuantum (α := α)) = fun xPlus xMinus ↦ xPlus - xMinus := by
  funext xPlus xMinus; rw [keldyshQuantum]
@[simp] theorem keldyshQuantum_apply {α : Type*} [Sub α] (xPlus xMinus : α) :
    keldyshQuantum xPlus xMinus = xPlus - xMinus := by rw [keldyshQuantum]

theorem keldyshClassical_add_half_quantum {α : Type*} [Field α] [CharZero α] (xPlus xMinus : α) :
    keldyshClassical xPlus xMinus + keldyshQuantum xPlus xMinus / 2 = xPlus := by
  simp only [keldyshClassical_apply, keldyshQuantum_apply]; ring

theorem keldyshClassical_sub_half_quantum {α : Type*} [Field α] [CharZero α] (xPlus xMinus : α) :
    keldyshClassical xPlus xMinus - keldyshQuantum xPlus xMinus / 2 = xMinus := by
  simp only [keldyshClassical_apply, keldyshQuantum_apply]; ring

/-- Keldysh kinetic identity `p₊ n₊' - p₋ n₋' = p_q n_c' + p_c n_q'`. -/
theorem keldysh_kinetic_eq {α : Type*} [Field α] [CharZero α] (pPlus pMinus nPlus' nMinus' : α) :
    pPlus * nPlus' - pMinus * nMinus' =
      keldyshQuantum pPlus pMinus * keldyshClassical nPlus' nMinus' +
        keldyshClassical pPlus pMinus * keldyshQuantum nPlus' nMinus' := by
  simp only [keldyshClassical_apply, keldyshQuantum_apply]; ring

/-- Keldysh source identity `J₊ n₊ - J₋ n₋ = J_q n_c + J_c n_q`. -/
theorem keldysh_source_eq {α : Type*} [Field α] [CharZero α] (JPlus JMinus nPlus nMinus : α) :
    JPlus * nPlus - JMinus * nMinus =
      keldyshQuantum JPlus JMinus * keldyshClassical nPlus nMinus +
        keldyshClassical JPlus JMinus * keldyshQuantum nPlus nMinus := by
  simp only [keldyshClassical_apply, keldyshQuantum_apply]; ring

/-- Free-particle classical action `S[x] = ∫₀ᵀ (m / 2) x'(t)² dt`. -/
@[nolint defsWithUnderscore]
noncomputable def freeParticleAction (m : ℝ) (x : ℝ → ℝ) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, (m / 2) * deriv x t ^ 2
theorem freeParticleAction_def :
    freeParticleAction = fun m x T ↦ ∫ t in (0 : ℝ)..T, (m / 2) * deriv x t ^ 2 := by
  funext m x T; rw [freeParticleAction]
@[simp] theorem freeParticleAction_apply (m : ℝ) (x : ℝ → ℝ) (T : ℝ) :
    freeParticleAction m x T = ∫ t in (0 : ℝ)..T, (m / 2) * deriv x t ^ 2 := by
  rw [freeParticleAction]

/-- Keldysh kinetic rewrite before contour integration by parts:
`S_free[x₊] - S_free[x₋] = m ∫₀ᵀ x_c'(t) x_q'(t) dt`. -/
theorem freeParticle_sk_action_eq_keldysh {m : ℝ} {xPlus xMinus : ℝ → ℝ} {T : ℝ}
    (hxPlus : ContDiff ℝ 1 xPlus) (hxMinus : ContDiff ℝ 1 xMinus) :
    freeParticleAction m xPlus T - freeParticleAction m xMinus T =
      m * ∫ t in (0 : ℝ)..T,
        deriv (keldyshClassical xPlus xMinus) t * deriv (keldyshQuantum xPlus xMinus) t := by
  have hintPlus : IntervalIntegrable (fun t ↦ (m / 2) * deriv xPlus t ^ 2)
      MeasureTheory.volume 0 T :=
    (continuous_const.mul ((hxPlus.continuous_deriv le_rfl).pow 2)).intervalIntegrable 0 T
  have hintMinus : IntervalIntegrable (fun t ↦ (m / 2) * deriv xMinus t ^ 2)
      MeasureTheory.volume 0 T :=
    (continuous_const.mul ((hxMinus.continuous_deriv le_rfl).pow 2)).intervalIntegrable 0 T
  have hc_eq : keldyshClassical xPlus xMinus = fun t ↦ (xPlus t + xMinus t) / 2 := by
    ext t; simp [keldyshClassical_apply]
  have hq_eq : keldyshQuantum xPlus xMinus = fun t ↦ xPlus t - xMinus t := by
    ext t; simp [keldyshQuantum_apply]
  have hdc : ∀ t, deriv (keldyshClassical xPlus xMinus) t =
      (deriv xPlus t + deriv xMinus t) / 2 := fun t ↦ by
    rw [hc_eq]
    exact (((hxPlus.differentiable one_ne_zero t).hasDerivAt.add
      (hxMinus.differentiable one_ne_zero t).hasDerivAt).div_const 2).deriv
  have hdq : ∀ t, deriv (keldyshQuantum xPlus xMinus) t = deriv xPlus t - deriv xMinus t :=
    fun t ↦ by
      rw [hq_eq]
      exact ((hxPlus.differentiable one_ne_zero t).hasDerivAt.sub
        (hxMinus.differentiable one_ne_zero t).hasDerivAt).deriv
  rw [freeParticleAction_apply, freeParticleAction_apply,
    ← intervalIntegral.integral_sub hintPlus hintMinus, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [hdc t, hdq t]; ring

/-- Closed-contour free-particle Schwinger--Keldysh action difference: under `x₊(0) = x₋(0)` and
`x₊(T) = x₋(T)` (vanishing quantum fluctuations at contour endpoints),
`S_free[x₊] - S_free[x₋] = -m ∫₀ᵀ x_q(t) x_c''(t) dt`. -/
theorem freeParticle_sk_action_diff {m : ℝ} {xPlus xMinus : ℝ → ℝ} {T : ℝ}
    (hxPlus : ContDiff ℝ 2 xPlus) (hxMinus : ContDiff ℝ 2 xMinus)
    (h0 : xPlus 0 = xMinus 0) (hT : xPlus T = xMinus T) :
    freeParticleAction m xPlus T - freeParticleAction m xMinus T =
      -m * ∫ t in (0 : ℝ)..T,
        keldyshQuantum xPlus xMinus t * iteratedDeriv 2 (keldyshClassical xPlus xMinus) t := by
  have hxPlus1 : ContDiff ℝ 1 xPlus := hxPlus.of_le (by norm_num)
  have hxMinus1 : ContDiff ℝ 1 xMinus := hxMinus.of_le (by norm_num)
  have hc_eq : keldyshClassical xPlus xMinus = fun t ↦ (xPlus t + xMinus t) / 2 := by
    ext t; simp [keldyshClassical_apply]
  have hq_eq : keldyshQuantum xPlus xMinus = fun t ↦ xPlus t - xMinus t := by
    ext t; simp [keldyshQuantum_apply]
  have hc2 : ContDiff ℝ 2 (keldyshClassical xPlus xMinus) := by
    rw [hc_eq]; exact (hxPlus.add hxMinus).div_const 2
  have hq1 : ContDiff ℝ 1 (keldyshQuantum xPlus xMinus) := by
    rw [hq_eq]; exact hxPlus1.sub hxMinus1
  have hdc1 : ContDiff ℝ 1 (deriv (keldyshClassical xPlus xMinus)) :=
    (contDiff_succ_iff_deriv.mp hc2).2.2
  have hiter : ∀ t, deriv (deriv (keldyshClassical xPlus xMinus)) t =
      iteratedDeriv 2 (keldyshClassical xPlus xMinus) t := fun t ↦ by
    rw [iteratedDeriv_succ', iteratedDeriv_one]
  have hint_dc' : IntervalIntegrable (iteratedDeriv 2 (keldyshClassical xPlus xMinus))
      MeasureTheory.volume 0 T :=
    (hc2.continuous_iteratedDeriv 2 le_rfl).intervalIntegrable 0 T
  have hint_dq : IntervalIntegrable (deriv (keldyshQuantum xPlus xMinus))
      MeasureTheory.volume 0 T :=
    (hq1.continuous_deriv le_rfl).intervalIntegrable 0 T
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := deriv (keldyshClassical xPlus xMinus))
    (u' := iteratedDeriv 2 (keldyshClassical xPlus xMinus))
    (v := keldyshQuantum xPlus xMinus)
    (v' := deriv (keldyshQuantum xPlus xMinus))
    (fun t _ ↦ by
      rw [← hiter t]
      exact (hdc1.differentiable one_ne_zero t).hasDerivAt)
    (fun t _ ↦ (hq1.differentiable one_ne_zero t).hasDerivAt)
    hint_dc' hint_dq
  have hq0 : keldyshQuantum xPlus xMinus 0 = 0 := by simp [keldyshQuantum_apply, h0]
  have hqT : keldyshQuantum xPlus xMinus T = 0 := by simp [keldyshQuantum_apply, hT]
  rw [hq0, hqT, mul_zero, mul_zero, sub_zero, zero_sub] at hibp
  rw [freeParticle_sk_action_eq_keldysh hxPlus1 hxMinus1, hibp, neg_mul, mul_neg]
  congr 1; congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [mul_comm]

/-- Harmonic-oscillator classical action `S[x] = ∫₀ᵀ (m / 2) (x'(t)² - ω² x(t)²) dt`. -/
@[nolint defsWithUnderscore]
noncomputable def harmonicOscillatorAction (m ω : ℝ) (x : ℝ → ℝ) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, (m / 2) * (deriv x t ^ 2 - ω ^ 2 * x t ^ 2)
theorem harmonicOscillatorAction_def :
    harmonicOscillatorAction =
      fun m ω x T ↦ ∫ t in (0 : ℝ)..T, (m / 2) * (deriv x t ^ 2 - ω ^ 2 * x t ^ 2) := by
  funext m ω x T; rw [harmonicOscillatorAction]
@[simp] theorem harmonicOscillatorAction_apply (m ω : ℝ) (x : ℝ → ℝ) (T : ℝ) :
    harmonicOscillatorAction m ω x T =
      ∫ t in (0 : ℝ)..T, (m / 2) * (deriv x t ^ 2 - ω ^ 2 * x t ^ 2) := by
  rw [harmonicOscillatorAction]

/-- Closed-contour harmonic-oscillator Schwinger--Keldysh action difference: under `x₊(0) = x₋(0)`
and `x₊(T) = x₋(T)`,
`S_HO[x₊] - S_HO[x₋] = -m ∫₀ᵀ x_q(t) (x_c''(t) + ω² x_c(t)) dt`. -/
theorem harmonicOscillator_sk_action_diff {m ω : ℝ} {xPlus xMinus : ℝ → ℝ} {T : ℝ}
    (hxPlus : ContDiff ℝ 2 xPlus) (hxMinus : ContDiff ℝ 2 xMinus)
    (h0 : xPlus 0 = xMinus 0) (hT : xPlus T = xMinus T) :
    harmonicOscillatorAction m ω xPlus T - harmonicOscillatorAction m ω xMinus T =
      -m * ∫ t in (0 : ℝ)..T,
        keldyshQuantum xPlus xMinus t *
          (iteratedDeriv 2 (keldyshClassical xPlus xMinus) t +
            ω ^ 2 * keldyshClassical xPlus xMinus t) := by
  have hxPlus1 : ContDiff ℝ 1 xPlus := hxPlus.of_le (by norm_num)
  have hxMinus1 : ContDiff ℝ 1 xMinus := hxMinus.of_le (by norm_num)
  have hkP : IntervalIntegrable (fun t ↦ (m / 2) * deriv xPlus t ^ 2) MeasureTheory.volume 0 T :=
    (continuous_const.mul ((hxPlus1.continuous_deriv le_rfl).pow 2)).intervalIntegrable 0 T
  have hkM : IntervalIntegrable (fun t ↦ (m / 2) * deriv xMinus t ^ 2)
      MeasureTheory.volume 0 T :=
    (continuous_const.mul ((hxMinus1.continuous_deriv le_rfl).pow 2)).intervalIntegrable 0 T
  have hvP : IntervalIntegrable (fun t ↦ (m / 2) * (ω ^ 2 * xPlus t ^ 2))
      MeasureTheory.volume 0 T :=
    (continuous_const.mul (continuous_const.mul (hxPlus.continuous.pow 2))).intervalIntegrable 0 T
  have hvM : IntervalIntegrable (fun t ↦ (m / 2) * (ω ^ 2 * xMinus t ^ 2))
      MeasureTheory.volume 0 T :=
    (continuous_const.mul (continuous_const.mul (hxMinus.continuous.pow 2))).intervalIntegrable 0 T
  have hP : harmonicOscillatorAction m ω xPlus T =
      freeParticleAction m xPlus T - ∫ t in (0 : ℝ)..T, (m / 2) * (ω ^ 2 * xPlus t ^ 2) := by
    rw [harmonicOscillatorAction_apply, freeParticleAction_apply,
      ← intervalIntegral.integral_sub hkP hvP]
    refine intervalIntegral.integral_congr fun t _ ↦ by ring
  have hM : harmonicOscillatorAction m ω xMinus T =
      freeParticleAction m xMinus T - ∫ t in (0 : ℝ)..T, (m / 2) * (ω ^ 2 * xMinus t ^ 2) := by
    rw [harmonicOscillatorAction_apply, freeParticleAction_apply,
      ← intervalIntegral.integral_sub hkM hvM]
    refine intervalIntegral.integral_congr fun t _ ↦ by ring
  have hpot : (∫ t in (0 : ℝ)..T, (m / 2) * (ω ^ 2 * xPlus t ^ 2)) -
      (∫ t in (0 : ℝ)..T, (m / 2) * (ω ^ 2 * xMinus t ^ 2)) =
      m * ∫ t in (0 : ℝ)..T,
        keldyshQuantum xPlus xMinus t * (ω ^ 2 * keldyshClassical xPlus xMinus t) := by
    rw [← intervalIntegral.integral_sub hvP hvM, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [keldyshQuantum_apply, keldyshClassical_apply, Pi.sub_apply, Pi.div_apply,
      Pi.add_apply, Pi.ofNat_apply]
    ring
  have hc_eq : keldyshClassical xPlus xMinus = fun t ↦ (xPlus t + xMinus t) / 2 := by
    ext t; simp [keldyshClassical_apply]
  have hq_eq : keldyshQuantum xPlus xMinus = fun t ↦ xPlus t - xMinus t := by
    ext t; simp [keldyshQuantum_apply]
  have hc2 : ContDiff ℝ 2 (keldyshClassical xPlus xMinus) := by
    rw [hc_eq]; exact (hxPlus.add hxMinus).div_const 2
  have hq_cont : Continuous (keldyshQuantum xPlus xMinus) := by
    rw [hq_eq]; exact hxPlus.continuous.sub hxMinus.continuous
  have hint_acc : IntervalIntegrable
      (fun t ↦ keldyshQuantum xPlus xMinus t * iteratedDeriv 2 (keldyshClassical xPlus xMinus) t)
      MeasureTheory.volume 0 T :=
    (hq_cont.mul (hc2.continuous_iteratedDeriv 2 le_rfl)).intervalIntegrable 0 T
  have hint_pot : IntervalIntegrable
      (fun t ↦ keldyshQuantum xPlus xMinus t * (ω ^ 2 * keldyshClassical xPlus xMinus t))
      MeasureTheory.volume 0 T :=
    (hq_cont.mul (continuous_const.mul hc2.continuous)).intervalIntegrable 0 T
  rw [hP, hM, show (freeParticleAction m xPlus T -
      ∫ t in (0 : ℝ)..T, (m / 2) * (ω ^ 2 * xPlus t ^ 2)) -
      (freeParticleAction m xMinus T - ∫ t in (0 : ℝ)..T, (m / 2) * (ω ^ 2 * xMinus t ^ 2)) =
      (freeParticleAction m xPlus T - freeParticleAction m xMinus T) -
      ((∫ t in (0 : ℝ)..T, (m / 2) * (ω ^ 2 * xPlus t ^ 2)) -
      (∫ t in (0 : ℝ)..T, (m / 2) * (ω ^ 2 * xMinus t ^ 2))) by ring,
    freeParticle_sk_action_diff hxPlus hxMinus h0 hT, hpot,
    show -m * (∫ t in (0 : ℝ)..T, keldyshQuantum xPlus xMinus t *
        iteratedDeriv 2 (keldyshClassical xPlus xMinus) t) -
      m * (∫ t in (0 : ℝ)..T, keldyshQuantum xPlus xMinus t *
        (ω ^ 2 * keldyshClassical xPlus xMinus t)) =
      -m * ((∫ t in (0 : ℝ)..T, keldyshQuantum xPlus xMinus t *
        iteratedDeriv 2 (keldyshClassical xPlus xMinus) t) +
      (∫ t in (0 : ℝ)..T, keldyshQuantum xPlus xMinus t *
        (ω ^ 2 * keldyshClassical xPlus xMinus t))) by ring,
    ← intervalIntegral.integral_add hint_acc hint_pot]
  congr 1; refine intervalIntegral.integral_congr fun t _ ↦ by ring

end Papers.arxiv_2602_02106
