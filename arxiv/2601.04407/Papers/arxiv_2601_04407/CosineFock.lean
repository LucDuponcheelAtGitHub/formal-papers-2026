module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustafa Bakr, Robin Wopalenski, "Exact
   Multimode Quantization of Superconducting Circuits via Boundary Admittance and Continued
   Fractions", arXiv:2601.04407 (v3), https://arxiv.org/abs/2601.04407. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Determinant.Condensation
public import PaperLib.Probability.RandomMatrixUniversality.BBP.LaguerrePoly
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Basic

import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Ladder
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Orthonormal

/-!
# Normal Modes, Fock-Basis Cosine Matrix Elements, Squeezed Variational Bounds, and Two-Mode
Transmon Structure

Formalizes Sections 6.1–6.4 and 11.5 of `arXiv:2601.04407v3`:
- Classical circuit Legendre transform and
  simultaneous diagonalization of positive-definite `(C, L⁻¹)`.
- Fock-basis displacement and cosine matrix elements directly on `TauCeti.hermiteFunction`,
  closed-form Laguerre formulas (`ProbabilityTheory.laguerrePoly`),
  parity selection rules (Corollary 6.4), and multimode factorization with total excitation parity
  conservation.
- Two-mode transmon coordinate equivalence
  and block-tridiagonal charge-basis Hamiltonian.

## Formalization Notes

In `arXiv:2601.04407v3`, `\label{eq:H_twomode_mode}` uses sum/difference phases `φ₁ ± φ₂` with
charging energies `E_C ± E_p/2` without stating charge normalization: coefficient `4(E_C ± E_p/2)`
holds for orthonormal charges `(n₁ ± n₂)/√2` (`twoModeTransmon_charging_ortho`), whereas canonical
conjugates `(n₁ ± n₂)/2` give `8(E_C ± E_p/2)` (`twoModeTransmon_charging_canonical`).
-/

@[expose] public section

namespace Papers.arxiv_2601_04407

open Matrix MeasureTheory Filter Topology

/-! ## Section 1: Circuit Legendre Transform and Generalized Eigenvalue Problem -/

/-- Classical Lagrangian of an `M`-node circuit with a Josephson junction at node `J`. -/
noncomputable def classicalLagrangian {M : ℕ} (C L_inv : Matrix (Fin M) (Fin M) ℝ)
    (EJ φ0 : ℝ) (J : Fin M) (Φ Φ_dot : Fin M → ℝ) : ℝ :=
  (1 / 2) * (Φ_dot ⬝ᵥ (C *ᵥ Φ_dot)) - (1 / 2) * (Φ ⬝ᵥ (L_inv *ᵥ Φ)) + EJ * Real.cos (Φ J / φ0)

/-- Classical Hamiltonian of an `M`-node circuit with a Josephson junction at node `J`. -/
noncomputable def classicalHamiltonian {M : ℕ} (C L_inv : Matrix (Fin M) (Fin M) ℝ)
    (EJ φ0 : ℝ) (J : Fin M) (Φ Q : Fin M → ℝ) : ℝ :=
  (1 / 2) * (Q ⬝ᵥ (C⁻¹ *ᵥ Q)) + (1 / 2) * (Φ ⬝ᵥ (L_inv *ᵥ Φ)) - EJ * Real.cos (Φ J / φ0)

/-- Legendre transformation from the circuit Lagrangian to the Hamiltonian for positive-definite
capacitance matrix `C` and conjugate charges `Q = C *ᵥ Φ_dot`. -/
theorem legendre_transform_circuit {M : ℕ} {C L_inv : Matrix (Fin M) (Fin M) ℝ}
    (hC : C.PosDef) (EJ φ0 : ℝ) (J : Fin M) (Φ Φ_dot : Fin M → ℝ) :
    (C *ᵥ Φ_dot) ⬝ᵥ Φ_dot - classicalLagrangian C L_inv EJ φ0 J Φ Φ_dot =
      classicalHamiltonian C L_inv EJ φ0 J Φ (C *ᵥ Φ_dot) := by
  have hinv : C⁻¹ * C = 1 :=
    Matrix.nonsing_inv_mul C ((Matrix.isUnit_iff_isUnit_det C).mp hC.isUnit)
  have hQ : (C *ᵥ Φ_dot) ⬝ᵥ (C⁻¹ *ᵥ (C *ᵥ Φ_dot)) = Φ_dot ⬝ᵥ (C *ᵥ Φ_dot) := by
    rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec, dotProduct_comm]
  simp only [classicalLagrangian, classicalHamiltonian, hQ, dotProduct_comm (C *ᵥ Φ_dot)]
  ring

/-- Proposition 6.1: Simultaneous diagonalization of real symmetric positive-definite matrices
`C` and `L_inv` into strictly positive squared frequencies `ω_sq` and a `C`-orthonormal real
modal matrix `Ψ`. -/
theorem gep_simultaneous_diagonalization {M : ℕ} {C L_inv : Matrix (Fin M) (Fin M) ℝ}
    (hC : C.PosDef) (hL : L_inv.PosDef) :
    ∃ (ω_sq : Fin M → ℝ) (Ψ : Matrix (Fin M) (Fin M) ℝ),
      (∀ n, 0 < ω_sq n) ∧
      (∀ n, L_inv *ᵥ (fun i ↦ Ψ i n) = ω_sq n • (C *ᵥ (fun i ↦ Ψ i n))) ∧
      Ψᵀ * C * Ψ = 1 ∧
      Ψᵀ * L_inv * Ψ = Matrix.diagonal ω_sq := by
  let U : Matrix (Fin M) (Fin M) ℝ := hC.1.eigenvectorUnitary
  let d : Fin M → ℝ := hC.1.eigenvalues
  have hUtU : Uᵀ * U = 1 := by
    simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hC.1.eigenvectorUnitary
  have hUUt : U * Uᵀ = 1 := by
    simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hC.1.eigenvectorUnitary
  have hC_spec : C = U * Matrix.diagonal d * Uᵀ := by
    simpa [U, d, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, Function.comp_def] using hC.1.spectral_theorem
  let Dinv := Matrix.diagonal fun i ↦ (Real.sqrt (d i))⁻¹
  let S : Matrix (Fin M) (Fin M) ℝ := U * Dinv * Uᵀ
  have hS_sym : Sᵀ = S := by simp [S, Dinv, Matrix.transpose_mul, Matrix.mul_assoc]
  have hS_mul : S * (U * (Matrix.diagonal fun i ↦ Real.sqrt (d i)) * Uᵀ) = 1 := by
    have hD : Dinv * (Matrix.diagonal fun i ↦ Real.sqrt (d i)) = 1 := by
      rw [Matrix.diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
      · subst hij; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
        exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hC.eigenvalues_pos i)).ne'
      · simp [hij]
    calc S * (U * (Matrix.diagonal fun i ↦ Real.sqrt (d i)) * Uᵀ)
        = U * Dinv * (Uᵀ * U) * (Matrix.diagonal fun i ↦ Real.sqrt (d i)) * Uᵀ := by
          simp [S, Matrix.mul_assoc]
      _ = U * (Dinv * (Matrix.diagonal fun i ↦ Real.sqrt (d i))) * Uᵀ := by
          rw [hUtU]; simp [Matrix.mul_assoc]
      _ = 1 := by rw [hD, Matrix.mul_one, hUUt]
  have hSCS : Sᵀ * C * S = 1 := by
    have hD : Dinv * Matrix.diagonal d * Dinv = 1 := by
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      ext i j; by_cases hij : i = j
      · subst hij; have hp : 0 < d i := hC.eigenvalues_pos i
        simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
        field_simp [(Real.sqrt_pos.mpr hp).ne']; rw [Real.sq_sqrt hp.le]
      · simp [hij]
    calc Sᵀ * C * S = U * Dinv * (Uᵀ * U) * Matrix.diagonal d * (Uᵀ * U) * Dinv * Uᵀ := by
          rw [hS_sym, hC_spec]; simp [S, Matrix.mul_assoc]
      _ = U * (Dinv * Matrix.diagonal d * Dinv) * Uᵀ := by rw [hUtU]; simp [Matrix.mul_assoc]
      _ = 1 := by rw [hD, Matrix.mul_one, hUUt]
  let A : Matrix (Fin M) (Fin M) ℝ := Sᵀ * L_inv * S
  have hA : A.PosDef := by
    simpa [A, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      (Matrix.IsUnit.posDef_star_left_conjugate_iff
        ⟨⟨S, _, hS_mul, mul_eq_one_comm.mp hS_mul⟩, rfl⟩).mpr hL
  let V : Matrix (Fin M) (Fin M) ℝ := hA.1.eigenvectorUnitary
  let ω_sq : Fin M → ℝ := hA.1.eigenvalues
  have hVtV : Vᵀ * V = 1 := by
    simpa [V, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hA.1.eigenvectorUnitary
  have hV_diag : Vᵀ * A * V = Matrix.diagonal ω_sq := by
    simpa [V, ω_sq, Unitary.conjStarAlgAut_star_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, Function.comp_def] using
      hA.1.conjStarAlgAut_star_eigenvectorUnitary
  let Ψ : Matrix (Fin M) (Fin M) ℝ := S * V
  have hΨCΨ : Ψᵀ * C * Ψ = 1 := by
    calc Ψᵀ * C * Ψ = Vᵀ * (Sᵀ * C * S) * V := by simp [Ψ, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hSCS, Matrix.mul_one, hVtV]
  have hΨLΨ : Ψᵀ * L_inv * Ψ = Matrix.diagonal ω_sq := by
    simpa [Ψ, A, Matrix.transpose_mul, Matrix.mul_assoc] using hV_diag
  have hCΨΨT : C * Ψ * Ψᵀ = 1 := by
    have h2 : Ψ * (Ψᵀ * C) = 1 :=
      mul_eq_one_comm.mp (by simpa [Matrix.mul_assoc] using hΨCΨ)
    have hC_sym : Cᵀ = C := by
      simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hC.1
    simpa [Matrix.transpose_mul, hC_sym, Matrix.mul_assoc] using congrArg Matrix.transpose h2
  have hLΨ : L_inv * Ψ = C * Ψ * Matrix.diagonal ω_sq := by
    calc L_inv * Ψ = (C * Ψ * Ψᵀ) * (L_inv * Ψ) := by rw [hCΨΨT, Matrix.one_mul]
      _ = C * Ψ * (Ψᵀ * L_inv * Ψ) := by simp [Matrix.mul_assoc]
      _ = C * Ψ * Matrix.diagonal ω_sq := by rw [hΨLΨ]
  refine ⟨ω_sq, Ψ, fun n ↦ hA.eigenvalues_pos n, fun n ↦ ?_, hΨCΨ, hΨLΨ⟩
  have hcol : Ψ *ᵥ Pi.single n (1 : ℝ) = fun i ↦ Ψ i n := by ext i; simp [Matrix.mulVec_single]
  have hsing : Pi.single n (ω_sq n * (1 : ℝ)) = ω_sq n • Pi.single n (1 : ℝ) := by
    ext i; by_cases hi : i = n <;> simp [hi]
  rw [← hcol, Matrix.mulVec_mulVec, hLΨ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.diagonal_mulVec_single, hsing, Matrix.mulVec_smul, Matrix.mulVec_smul]

/-- Under `Φ = Ψ *ᵥ ξ`, `C`-orthonormality and `L_inv`-diagonalization diagonalize both
quadratic forms. -/
theorem gep_normal_mode_quadratic {M : ℕ} {C L_inv Ψ : Matrix (Fin M) (Fin M) ℝ}
    {ω_sq : Fin M → ℝ} (hC : Ψᵀ * C * Ψ = 1) (hL : Ψᵀ * L_inv * Ψ = Matrix.diagonal ω_sq)
    (ξ : Fin M → ℝ) :
    (Ψ *ᵥ ξ) ⬝ᵥ (C *ᵥ (Ψ *ᵥ ξ)) = ∑ n, (ξ n) ^ 2 ∧
      (Ψ *ᵥ ξ) ⬝ᵥ (L_inv *ᵥ (Ψ *ᵥ ξ)) = ∑ n, ω_sq n * (ξ n) ^ 2 := by
  have hquad : ∀ B : Matrix (Fin M) (Fin M) ℝ,
      (Ψ *ᵥ ξ) ⬝ᵥ (B *ᵥ (Ψ *ᵥ ξ)) = ξ ⬝ᵥ ((Ψᵀ * B * Ψ) *ᵥ ξ) := fun B ↦ by
    conv_rhs => rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose]
  refine ⟨by rw [hquad C, hC, Matrix.one_mulVec]; simp [dotProduct, sq], ?_⟩
  rw [hquad L_inv, hL]; simp only [dotProduct, Matrix.mulVec_diagonal]; congr 1; ext n; ring

/-! ## Section 2: Fock-Basis Displacement and Cosine Matrix Elements -/

/-- Fock-basis displacement matrix element `⟨n | exp(i lam (a + a†)) | m⟩` on
`TauCeti.hermiteFunction`. -/
noncomputable def displacementMatrixElem (lam : ℝ) (n m : ℕ) : ℂ :=
  ∫ x : ℝ, ((TauCeti.hermiteFunction n x : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((Real.sqrt 2 * lam * x : ℝ) : ℂ)) *
    ((TauCeti.hermiteFunction m x : ℝ) : ℂ)

/-- Fock-basis cosine matrix element `⟨n | cos(lam (a + a†)) | m⟩` on
`TauCeti.hermiteFunction`. -/
noncomputable def cosineMatrixElem (lam : ℝ) (n m : ℕ) : ℝ :=
  ∫ x : ℝ, TauCeti.hermiteFunction n x * Real.cos (Real.sqrt 2 * lam * x) *
    TauCeti.hermiteFunction m x

private lemma integrable_hermite_mul_hermite (n m : ℕ) :
    Integrable (fun x : ℝ ↦ TauCeti.hermiteFunction n x * TauCeti.hermiteFunction m x) :=
  (TauCeti.memLp_two_hermiteFunction n).integrable_mul (TauCeti.memLp_two_hermiteFunction m)

private lemma integrable_dispIntegrand (lam : ℝ) (n m : ℕ) :
    Integrable (fun x : ℝ ↦ ((TauCeti.hermiteFunction n x : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((Real.sqrt 2 * lam * x : ℝ) : ℂ)) *
      ((TauCeti.hermiteFunction m x : ℝ) : ℂ)) := by
  refine Integrable.mono' (integrable_hermite_mul_hermite n m).norm ?_ ?_
  · exact (((Complex.continuous_ofReal.comp (TauCeti.continuous_hermiteFunction n)).mul
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.mul continuous_id))))).mul
      (Complex.continuous_ofReal.comp
        (TauCeti.continuous_hermiteFunction m))).aestronglyMeasurable
  · filter_upwards with x
    rw [norm_mul, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_mul]

private lemma integrable_cosIntegrand (lam : ℝ) (n m : ℕ) :
    Integrable (fun x : ℝ ↦ TauCeti.hermiteFunction n x *
      Real.cos (Real.sqrt 2 * lam * x) * TauCeti.hermiteFunction m x) := by
  refine Integrable.mono' (integrable_hermite_mul_hermite n m).norm ?_ ?_
  · exact (((TauCeti.continuous_hermiteFunction n).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).mul
      (TauCeti.continuous_hermiteFunction m)).aestronglyMeasurable
  · filter_upwards with x
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
    calc |TauCeti.hermiteFunction n x| * |Real.cos (Real.sqrt 2 * lam * x)| *
            |TauCeti.hermiteFunction m x|
        ≤ |TauCeti.hermiteFunction n x| * 1 * |TauCeti.hermiteFunction m x| := by
          gcongr; exact Real.abs_cos_le_one _
      _ = |TauCeti.hermiteFunction n x| * |TauCeti.hermiteFunction m x| := by ring

/-- Symmetry of `displacementMatrixElem` in Fock indices. -/
theorem displacementMatrixElem_symm (lam : ℝ) (n m : ℕ) :
    displacementMatrixElem lam n m = displacementMatrixElem lam m n := by
  simp only [displacementMatrixElem]; congr 1; ext x; ring

/-- Sign-flip parity identity `D_{nm}(-i lam) = (-1)^{n+m} D_{nm}(i lam)`. -/
theorem displacementMatrixElem_neg_lam (lam : ℝ) (n m : ℕ) :
    displacementMatrixElem (-lam) n m = (-1 : ℂ) ^ (n + m) * displacementMatrixElem lam n m := by
  simp only [displacementMatrixElem]
  rw [← MeasureTheory.integral_neg_eq_self, ← integral_const_mul]; congr 1; ext x
  rw [TauCeti.hermiteFunction_neg, TauCeti.hermiteFunction_neg,
    show Real.sqrt 2 * (-lam) * (-x) = Real.sqrt 2 * lam * x by ring, pow_add]
  push_cast; ring

/-- Symmetry of `cosineMatrixElem` in Fock indices. -/
theorem cosineMatrixElem_symm (lam : ℝ) (n m : ℕ) :
    cosineMatrixElem lam n m = cosineMatrixElem lam m n := by
  simp only [cosineMatrixElem]; congr 1; ext x; ring

/-- Uniform bound `|⟨n | cos(lam (a + a†)) | m⟩| ≤ 1`. -/
theorem abs_cosineMatrixElem_le_one (lam : ℝ) (n m : ℕ) :
    |cosineMatrixElem lam n m| ≤ 1 := by
  have hsq : ∀ k, Integrable (fun x : ℝ ↦ (TauCeti.hermiteFunction k x) ^ 2) := fun k ↦ by
    simpa [sq] using integrable_hermite_mul_hermite k k
  calc |cosineMatrixElem lam n m|
      ≤ ∫ x : ℝ, ‖TauCeti.hermiteFunction n x * Real.cos (Real.sqrt 2 * lam * x) *
          TauCeti.hermiteFunction m x‖ := by
        simpa only [cosineMatrixElem, Real.norm_eq_abs] using
          MeasureTheory.norm_integral_le_integral_norm (fun x : ℝ ↦
            TauCeti.hermiteFunction n x * Real.cos (Real.sqrt 2 * lam * x) *
              TauCeti.hermiteFunction m x)
    _ ≤ ∫ x : ℝ, ((TauCeti.hermiteFunction n x) ^ 2 + (TauCeti.hermiteFunction m x) ^ 2) / 2 :=
        MeasureTheory.integral_mono (integrable_cosIntegrand lam n m).norm
          (((hsq n).add (hsq m)).div_const 2) fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          have h1 : |TauCeti.hermiteFunction n x| * |Real.cos (Real.sqrt 2 * lam * x)| *
              |TauCeti.hermiteFunction m x| ≤
              |TauCeti.hermiteFunction n x| * |TauCeti.hermiteFunction m x| := by
            calc _ ≤ |TauCeti.hermiteFunction n x| * 1 * |TauCeti.hermiteFunction m x| := by
                  gcongr; exact Real.abs_cos_le_one _
              _ = _ := by ring
          nlinarith [sq_nonneg (|TauCeti.hermiteFunction n x| - |TauCeti.hermiteFunction m x|),
            sq_abs (TauCeti.hermiteFunction n x), sq_abs (TauCeti.hermiteFunction m x)]
    _ = 1 := by
        rw [integral_div, integral_add (hsq n) (hsq m)]
        simp only [sq, TauCeti.integral_hermiteFunction_mul_hermiteFunction, ↓reduceIte]; norm_num

/-- Average-of-displacements representation of the cosine matrix element. -/
theorem cosineMatrixElem_eq_avg_displacement (lam : ℝ) (n m : ℕ) :
    (cosineMatrixElem lam n m : ℂ) =
      (displacementMatrixElem lam n m + displacementMatrixElem (-lam) n m) / 2 := by
  have hof := Complex.ofRealCLM.integral_comp_comm (integrable_cosIntegrand lam n m)
  simp only [Complex.ofRealCLM_apply] at hof
  rw [cosineMatrixElem, ← hof, displacementMatrixElem, displacementMatrixElem,
    ← integral_add (integrable_dispIntegrand lam n m) (integrable_dispIntegrand (-lam) n m),
    ← integral_div]
  congr 1; ext x
  rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_cos, Complex.cos,
    show Complex.I * ((Real.sqrt 2 * -lam * x : ℝ) : ℂ) =
      -((Real.sqrt 2 * lam * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    show Complex.I * ((Real.sqrt 2 * lam * x : ℝ) : ℂ) =
      ((Real.sqrt 2 * lam * x : ℝ) : ℂ) * Complex.I by ring]
  ring

/-- Vacuum expectation value of the displacement operator: `⟨0 | e^{i √2 λ x} | 0⟩ = e^{-λ²/2}`. -/
theorem displacementMatrixElem_zero_zero (lam : ℝ) :
    displacementMatrixElem lam 0 0 = (Real.exp (-(lam ^ 2 / 2)) : ℂ) := by
  simp only [displacementMatrixElem, TauCeti.hermiteFunction_zero]
  have hfun : (fun x : ℝ ↦
      ((Real.exp (-(x ^ 2 / 2)) / Real.sqrt (Real.sqrt Real.pi) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((Real.sqrt 2 * lam * x : ℝ) : ℂ)) *
      ((Real.exp (-(x ^ 2 / 2)) / Real.sqrt (Real.sqrt Real.pi) : ℝ) : ℂ)) =
      fun x : ℝ ↦ (Complex.exp (Complex.I * ((Real.sqrt 2 * lam : ℝ) : ℂ) * (x : ℂ)) *
        Complex.exp (-(1 : ℂ) * (x : ℂ) ^ 2)) / ((Real.sqrt Real.pi : ℝ) : ℂ) := by
    ext x
    have hexp : Complex.exp (-(1 : ℂ) * (x : ℂ) ^ 2) =
        ((Real.exp (-(x ^ 2 / 2)) : ℝ) : ℂ) * ((Real.exp (-(x ^ 2 / 2)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.exp_add, Complex.ofReal_exp]; congr 1; push_cast; ring
    have hmul : (Real.sqrt (Real.sqrt Real.pi) : ℂ) * (Real.sqrt (Real.sqrt Real.pi) : ℂ) =
        (Real.sqrt Real.pi : ℂ) := by exact_mod_cast Real.mul_self_sqrt (Real.sqrt_nonneg Real.pi)
    rw [hexp, show Complex.I * ((Real.sqrt 2 * lam * x : ℝ) : ℂ) =
      Complex.I * ((Real.sqrt 2 * lam : ℝ) : ℂ) * (x : ℂ) by push_cast; ring, ← hmul]
    push_cast; ring
  rw [hfun, integral_div, fourierIntegral_gaussian (by norm_num : (0 : ℝ) < (1 : ℂ).re),
    show ((Real.pi : ℂ) / 1) ^ (1 / 2 : ℂ) = (Real.sqrt Real.pi : ℂ) by
      rw [div_one, Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]; norm_num,
    mul_div_cancel_left₀ _ (by exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'),
    Complex.ofReal_exp]
  congr 1
  have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  push_cast; rw [mul_pow, hsq2]; ring

private lemma displacementMatrixElem_step (lam : ℝ) (n m : ℕ) :
    ((Real.sqrt ((m : ℝ) + 1) : ℝ) : ℂ) * displacementMatrixElem lam n (m + 1) =
      Complex.I * (lam : ℂ) * displacementMatrixElem lam n m +
        ((Real.sqrt (n : ℝ) : ℝ) : ℂ) * displacementMatrixElem lam (n - 1) m := by
  let e : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * ((Real.sqrt 2 * lam * x : ℝ) : ℂ))
  let f : ℝ → ℂ := fun x ↦
    ((TauCeti.hermiteFunction n x : ℝ) : ℂ) * e x * ((TauCeti.hermiteFunction m x : ℝ) : ℂ)
  let f' : ℝ → ℂ := fun x ↦
    ((deriv (TauCeti.hermiteFunction n) x : ℝ) : ℂ) * e x *
        ((TauCeti.hermiteFunction m x : ℝ) : ℂ) +
      Complex.I * ((Real.sqrt 2 * lam : ℝ) : ℂ) * f x +
      ((TauCeti.hermiteFunction n x : ℝ) : ℂ) * e x *
        ((deriv (TauCeti.hermiteFunction m) x : ℝ) : ℂ)
  have hderiv : ∀ x, HasDerivAt f (f' x) x := fun x ↦ by
    have hψ : ∀ k, HasDerivAt (fun t ↦ ((TauCeti.hermiteFunction k t : ℝ) : ℂ))
        ((deriv (TauCeti.hermiteFunction k) x : ℝ) : ℂ) x := fun k ↦ by
      simpa only [TauCeti.deriv_hermiteFunction] using
        (TauCeti.hasDerivAt_hermiteFunction k x).ofReal_comp
    have he : HasDerivAt e (Complex.I * ((Real.sqrt 2 * lam : ℝ) : ℂ) * e x) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ Real.sqrt 2 * lam * t) (Real.sqrt 2 * lam) x := by
        simpa only [mul_one] using (hasDerivAt_id' x).const_mul (Real.sqrt 2 * lam)
      simpa only [e, mul_comm] using (h1.ofReal_comp.const_mul Complex.I).cexp
    convert (((hψ n).fun_mul he).fun_mul (hψ m)) using 1; simp only [f', f]; ring
  have hint_d : ∀ a b, Integrable (fun x : ℝ ↦ ((deriv (TauCeti.hermiteFunction a) x : ℝ) : ℂ) *
      e x * ((TauCeti.hermiteFunction b x : ℝ) : ℂ)) := fun a b ↦ by
    have heq : (fun x : ℝ ↦ ((deriv (TauCeti.hermiteFunction a) x : ℝ) : ℂ) * e x *
          ((TauCeti.hermiteFunction b x : ℝ) : ℂ)) =
        fun x ↦ ((Real.sqrt ((a : ℝ) / 2) : ℝ) : ℂ) *
            (((TauCeti.hermiteFunction (a - 1) x : ℝ) : ℂ) * e x *
              ((TauCeti.hermiteFunction b x : ℝ) : ℂ)) -
          ((Real.sqrt (((a : ℝ) + 1) / 2) : ℝ) : ℂ) *
            (((TauCeti.hermiteFunction (a + 1) x : ℝ) : ℂ) * e x *
              ((TauCeti.hermiteFunction b x : ℝ) : ℂ)) := by
      ext x; rw [TauCeti.deriv_hermiteFunction]; push_cast; ring
    rw [heq]; exact ((integrable_dispIntegrand lam (a - 1) b).const_mul _).sub
      ((integrable_dispIntegrand lam (a + 1) b).const_mul _)
  have hf'_int : Integrable f' :=
    ((hint_d n m).add ((integrable_dispIntegrand lam n m).const_mul _)).add
      (by convert hint_d m n using 1; ext x; ring)
  have hibp : ∫ x : ℝ, f' x = 0 :=
    MeasureTheory.integral_eq_zero_of_hasDerivAt_of_integrable hderiv hf'_int
      (integrable_dispIntegrand lam n m)
  have hint_eq :
      ((Real.sqrt (2 * ((m : ℝ) + 1)) : ℝ) : ℂ) * displacementMatrixElem lam n (m + 1) =
        Complex.I * ((Real.sqrt 2 * lam : ℝ) : ℂ) * displacementMatrixElem lam n m +
          ((Real.sqrt (2 * (n : ℝ)) : ℝ) : ℂ) * displacementMatrixElem lam (n - 1) m := by
    rw [displacementMatrixElem, displacementMatrixElem, displacementMatrixElem,
      ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((integrable_dispIntegrand lam n m).const_mul _)
        ((integrable_dispIntegrand lam (n - 1) m).const_mul _)]
    have hl : (∫ x : ℝ, ((Real.sqrt (2 * ((m : ℝ) + 1)) : ℝ) : ℂ) *
        (((TauCeti.hermiteFunction n x : ℝ) : ℂ) * e x *
          ((TauCeti.hermiteFunction (m + 1) x : ℝ) : ℂ))) + ∫ x : ℝ, f' x =
        ∫ x : ℝ, (((Real.sqrt (2 * ((m : ℝ) + 1)) : ℝ) : ℂ) *
          (((TauCeti.hermiteFunction n x : ℝ) : ℂ) * e x *
            ((TauCeti.hermiteFunction (m + 1) x : ℝ) : ℂ)) + f' x) :=
      (integral_add ((integrable_dispIntegrand lam n (m + 1)).const_mul _) hf'_int).symm
    rw [hibp, add_zero] at hl; change (∫ x : ℝ, _) = _; rw [hl]; congr 1; ext x
    have hcre := congrArg (fun r : ℝ ↦ (r : ℂ)) (TauCeti.mul_sub_deriv_hermiteFunction m x)
    have hann := congrArg (fun r : ℝ ↦ (r : ℂ)) (TauCeti.mul_add_deriv_hermiteFunction n x)
    push_cast at hcre hann; simp only [f', f]
    linear_combination -((TauCeti.hermiteFunction n x : ℝ) : ℂ) * e x * hcre +
      ((TauCeti.hermiteFunction m x : ℝ) : ℂ) * e x * hann
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    at hint_eq
  push_cast at hint_eq
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  apply mul_left_cancel₀ hs2
  linear_combination hint_eq

private lemma displacementMatrixElem_add (lam : ℝ) (k d : ℕ) :
    displacementMatrixElem lam k (k + d) =
      ((Real.exp (-(lam ^ 2 / 2)) *
        Real.sqrt ((k.factorial : ℝ) / ((k + d).factorial : ℝ)) *
        ProbabilityTheory.laguerrePoly d k (lam ^ 2) : ℝ) : ℂ) *
      (Complex.I * (lam : ℂ)) ^ d := by
  set E : ℂ := ((Real.exp (-(lam ^ 2 / 2)) : ℝ) : ℂ)
  induction k generalizing d with
  | zero =>
    simp only [zero_add, Nat.factorial_zero, Nat.cast_one, ProbabilityTheory.laguerrePoly_zero,
      mul_one]
    induction d with
    | zero =>
      simp only [Nat.factorial_zero, Nat.cast_one, div_one, Real.sqrt_one, mul_one, pow_zero]
      exact displacementMatrixElem_zero_zero lam
    | succ d ih =>
      have hstep := displacementMatrixElem_step lam 0 d
      simp only [Nat.cast_zero, Real.sqrt_zero, Complex.ofReal_zero, zero_mul, add_zero] at hstep
      have hpos : 0 < (d : ℝ) + 1 := by positivity
      have hne : ((Real.sqrt ((d : ℝ) + 1) : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
      apply mul_left_cancel₀ hne; rw [hstep, ih, pow_succ _ d]
      have hfac : Real.sqrt (1 / ((d + 1).factorial : ℝ)) =
          (Real.sqrt ((d : ℝ) + 1))⁻¹ * Real.sqrt (1 / (d.factorial : ℝ)) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
          Real.sqrt_div (by norm_num), Real.sqrt_div (by norm_num), Real.sqrt_mul hpos.le,
          Real.sqrt_one]; field_simp
      rw [hfac, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_inv]
      linear_combination -(E * ((Real.sqrt (1 / (d.factorial : ℝ)) : ℝ) : ℂ) *
        (Complex.I * (lam : ℂ)) ^ d * (Complex.I * (lam : ℂ))) * (mul_inv_cancel₀ hne)
  | succ k ih =>
    have hstep : ((Real.sqrt ((k : ℝ) + 1) : ℝ) : ℂ) *
        displacementMatrixElem lam (k + 1) (k + 1 + d) =
        Complex.I * (lam : ℂ) * displacementMatrixElem lam k (k + 1 + d) +
          ((Real.sqrt ((k + 1 + d : ℕ) : ℝ) : ℝ) : ℂ) * displacementMatrixElem lam k (k + d) := by
      have h := displacementMatrixElem_step lam (k + 1 + d) k
      rwa [displacementMatrixElem_symm lam (k + 1 + d) (k + 1),
        displacementMatrixElem_symm lam (k + 1 + d) k, show k + 1 + d - 1 = k + d by omega,
        displacementMatrixElem_symm lam (k + d) k] at h
    have hposk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hnek : ((Real.sqrt ((k : ℝ) + 1) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr hposk).ne'
    apply mul_left_cancel₀ hnek
    rw [hstep, ih d, show k + 1 + d = k + (d + 1) by omega, ih (d + 1)]
    have hlag := congrArg (fun r : ℝ ↦ (r : ℂ))
      (ProbabilityTheory.mul_neg_laguerrePoly_succ d k (lam ^ 2))
    rw [show k + 1 + d = k + (d + 1) by omega] at hlag
    have hs1c := congrArg (fun r : ℝ ↦ (r : ℂ)) (show Real.sqrt ((k : ℝ) + 1) *
        Real.sqrt (((k + 1).factorial : ℝ) / ((k + (d + 1)).factorial : ℝ)) =
        ((k + 1 : ℕ) : ℝ) * Real.sqrt ((k.factorial : ℝ) / ((k + (d + 1)).factorial : ℝ)) by
      rw [Real.sqrt_div (by positivity), Real.sqrt_div (by positivity), Nat.factorial_succ,
        Nat.cast_mul, Nat.cast_add, Nat.cast_one, Real.sqrt_mul hposk.le]
      field_simp; rw [Real.sq_sqrt hposk.le])
    have hs2c := congrArg (fun r : ℝ ↦ (r : ℂ)) (show Real.sqrt ((k + (d + 1) : ℕ) : ℝ) *
        Real.sqrt ((k.factorial : ℝ) / ((k + d).factorial : ℝ)) =
        ((k + (d + 1) : ℕ) : ℝ) * Real.sqrt ((k.factorial : ℝ) / ((k + (d + 1)).factorial : ℝ)) by
      have hp : (0 : ℝ) < ((k + (d + 1) : ℕ) : ℝ) := by positivity
      have hfac : (k + (d + 1)).factorial = (k + (d + 1)) * (k + d).factorial := by
        rw [show k + (d + 1) = (k + d) + 1 by omega, Nat.factorial_succ]
      rw [Real.sqrt_div (by positivity), Real.sqrt_div (by positivity), hfac, Nat.cast_mul,
        Real.sqrt_mul hp.le]
      field_simp [(Real.sqrt_pos.mpr hp).ne', (Real.sqrt_pos.mpr (by positivity)).ne']
      rw [Real.sq_sqrt hp.le])
    have hI2 : Complex.I * (lam : ℂ) * (Complex.I * (lam : ℂ)) ^ (d + 1) =
        -((lam : ℂ) ^ 2) * (Complex.I * (lam : ℂ)) ^ d := by
      rw [pow_succ _ d]
      calc _ = Complex.I ^ 2 * (lam : ℂ) ^ 2 * (Complex.I * (lam : ℂ)) ^ d := by ring
        _ = _ := by rw [Complex.I_sq]; ring
    simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_pow,
      Complex.ofReal_natCast] at hlag hs1c hs2c ⊢
    linear_combination
      -(E * (ProbabilityTheory.laguerrePoly d (k + 1) (lam ^ 2) : ℂ) *
        (Complex.I * (lam : ℂ)) ^ d * hs1c) +
      E * (ProbabilityTheory.laguerrePoly d k (lam ^ 2) : ℂ) *
        (Complex.I * (lam : ℂ)) ^ d * hs2c +
      E * (Real.sqrt ((k.factorial : ℝ) / ((k + (d + 1)).factorial : ℝ)) : ℂ) *
        (ProbabilityTheory.laguerrePoly (d + 1) k (lam ^ 2) : ℂ) * hI2 +
      E * (Real.sqrt ((k.factorial : ℝ) / ((k + (d + 1)).factorial : ℝ)) : ℂ) *
        (Complex.I * (lam : ℂ)) ^ d * hlag

/-- Exact closed-form Laguerre expression for the Fock-basis displacement matrix element. -/
theorem displacementMatrixElem_eq_laguerre (lam : ℝ) (n m : ℕ) :
    displacementMatrixElem lam n m =
      ((Real.exp (-(lam ^ 2 / 2)) *
        Real.sqrt (((min n m).factorial : ℝ) / ((max n m).factorial : ℝ)) *
        ProbabilityTheory.laguerrePoly (max n m - min n m) (min n m) (lam ^ 2) : ℝ) : ℂ) *
      (Complex.I * (lam : ℂ)) ^ (max n m - min n m) := by
  rcases le_total n m with h | h
  · rw [min_eq_left h, max_eq_right h]
    simpa only [Nat.add_sub_cancel' h] using displacementMatrixElem_add lam n (m - n)
  · rw [min_eq_right h, max_eq_left h, displacementMatrixElem_symm]
    simpa only [Nat.add_sub_cancel' h] using displacementMatrixElem_add lam m (n - m)

/-- Proposition 6.3: Exact Fock-basis matrix elements of `cos(lam (a + a†))` in terms of
associated Laguerre polynomials. -/
theorem cosineMatrixElem_eq_laguerre (lam : ℝ) (n m : ℕ) :
    cosineMatrixElem lam n m =
      if Even (max n m - min n m) then
        Real.exp (-(lam ^ 2 / 2)) *
          Real.sqrt (((min n m).factorial : ℝ) / ((max n m).factorial : ℝ)) *
          lam ^ (max n m - min n m) *
          ProbabilityTheory.laguerrePoly (max n m - min n m) (min n m) (lam ^ 2) *
          (-1 : ℝ) ^ ((max n m - min n m) / 2)
      else 0 := by
  apply Complex.ofReal_injective
  rw [cosineMatrixElem_eq_avg_displacement, displacementMatrixElem_eq_laguerre,
    displacementMatrixElem_eq_laguerre]
  set d := max n m - min n m
  rw [neg_sq, show (Complex.I * ((-lam : ℝ) : ℂ)) ^ d =
    (-1 : ℂ) ^ d * (Complex.I * (lam : ℂ)) ^ d by rw [← mul_pow]; congr 1; push_cast; ring]
  split_ifs with hev
  · obtain ⟨k, hk⟩ := hev
    rw [show (-1 : ℂ) ^ d = 1 by rw [hk, ← two_mul, pow_mul]; norm_num, one_mul,
      show d / 2 = k by omega,
      show (Complex.I * (lam : ℂ)) ^ d = ((lam ^ d * (-1 : ℝ) ^ k : ℝ) : ℂ) by
        rw [mul_pow, hk, ← two_mul, pow_mul, Complex.I_sq]; push_cast; ring]
    push_cast; ring
  · obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hev
    rw [show (-1 : ℂ) ^ d = -1 by rw [hk, pow_succ, pow_mul]; norm_num]; push_cast; ring

/-- Corollary 6.4: Parity selection rule for the single-mode cosine operator. -/
theorem cosineMatrixElem_eq_zero_of_odd_sub {lam : ℝ} {n m : ℕ}
    (h : ¬ Even (max n m - min n m)) : cosineMatrixElem lam n m = 0 := by
  rw [cosineMatrixElem_eq_laguerre, ite_eq_right]; exact fun hc ↦ absurd hc h

/-- Multimode Fock-basis cosine matrix element formula (Eq. 1519). -/
theorem multimode_cosineMatrixElem_eq {M : ℕ} (lam : Fin M → ℝ) (m n : Fin M → ℕ) :
    (∫ x : Fin M → ℝ, (∏ j, TauCeti.hermiteFunction (m j) (x j)) *
        Real.cos (∑ j, Real.sqrt 2 * lam j * x j) *
        (∏ j, TauCeti.hermiteFunction (n j) (x j))) =
      ((∏ j, displacementMatrixElem (lam j) (m j) (n j) +
        ∏ j, displacementMatrixElem (-lam j) (m j) (n j)) / 2).re := by
  let fp : Fin M → ℝ → ℂ := fun j t ↦ ((TauCeti.hermiteFunction (m j) t : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((Real.sqrt 2 * lam j * t : ℝ) : ℂ)) *
    ((TauCeti.hermiteFunction (n j) t : ℝ) : ℂ)
  let fn : Fin M → ℝ → ℂ := fun j t ↦ ((TauCeti.hermiteFunction (m j) t : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((Real.sqrt 2 * (-lam j) * t : ℝ) : ℂ)) *
    ((TauCeti.hermiteFunction (n j) t : ℝ) : ℂ)
  have hip : Integrable (fun x : Fin M → ℝ ↦ ∏ j, fp j (x j)) :=
    Integrable.fintype_prod fun j ↦ integrable_dispIntegrand (lam j) (m j) (n j)
  have hin : Integrable (fun x : Fin M → ℝ ↦ ∏ j, fn j (x j)) :=
    Integrable.fintype_prod fun j ↦ integrable_dispIntegrand (-lam j) (m j) (n j)
  have hpp : ∏ j, displacementMatrixElem (lam j) (m j) (n j) =
      ∫ x : Fin M → ℝ, ∏ j, fp j (x j) :=
    (MeasureTheory.integral_fintype_prod_volume_eq_prod fp).symm
  have hpn : ∏ j, displacementMatrixElem (-lam j) (m j) (n j) =
      ∫ x : Fin M → ℝ, ∏ j, fn j (x j) :=
    (MeasureTheory.integral_fintype_prod_volume_eq_prod fn).symm
  have hre := Complex.reCLM.integral_comp_comm ((hip.add hin).div_const 2)
  simp only [Pi.add_apply, Complex.reCLM_apply] at hre
  rw [hpp, hpn, ← integral_add hip hin, ← integral_div, ← hre]
  congr 1; ext x
  have hp : ∏ j, fp j (x j) = ((∏ j, TauCeti.hermiteFunction (m j) (x j) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((∑ j, Real.sqrt 2 * lam j * x j : ℝ) : ℂ)) *
      ((∏ j, TauCeti.hermiteFunction (n j) (x j) : ℝ) : ℂ) := by
    simp only [fp, Finset.prod_mul_distrib, Complex.ofReal_prod, Complex.ofReal_sum,
      Finset.mul_sum, Complex.exp_sum]
  have hn : ∏ j, fn j (x j) = ((∏ j, TauCeti.hermiteFunction (m j) (x j) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * ((∑ j, Real.sqrt 2 * lam j * x j : ℝ) : ℂ)) *
      ((∏ j, TauCeti.hermiteFunction (n j) (x j) : ℝ) : ℂ) := by
    simp only [fn, Finset.prod_mul_distrib, Complex.ofReal_prod, Complex.ofReal_sum,
      Finset.mul_sum, Complex.exp_sum]
    congr 2; exact Finset.prod_congr rfl fun j _ ↦ by congr 1; push_cast; ring
  rw [hp, hn, show ∀ a b c d : ℂ, (a * b * d + a * c * d) / 2 = a * ((b + c) / 2) * d from
      fun _ _ _ _ ↦ by ring,
    show (Complex.exp (Complex.I * ((∑ j, Real.sqrt 2 * lam j * x j : ℝ) : ℂ)) +
      Complex.exp (-Complex.I * ((∑ j, Real.sqrt 2 * lam j * x j : ℝ) : ℂ))) / 2 =
      ((Real.cos (∑ j, Real.sqrt 2 * lam j * x j) : ℝ) : ℂ) by
      rw [Complex.ofReal_cos, Complex.cos]; congr 1; ring_nf]
  norm_cast

/-- Total excitation parity conservation for the multimode cosine matrix element. -/
theorem multimode_cosineMatrixElem_eq_zero_of_odd_parity {M : ℕ} (lam : Fin M → ℝ)
    {m n : Fin M → ℕ} (hpar : (∑ j, m j) % 2 ≠ (∑ j, n j) % 2) :
    (∫ x : Fin M → ℝ, (∏ j, TauCeti.hermiteFunction (m j) (x j)) *
        Real.cos (∑ j, Real.sqrt 2 * lam j * x j) *
        (∏ j, TauCeti.hermiteFunction (n j) (x j))) = 0 := by
  rw [multimode_cosineMatrixElem_eq]
  have hneg : ∏ j, displacementMatrixElem (-lam j) (m j) (n j) =
      (-1 : ℂ) ^ (∑ j, (m j + n j)) * ∏ j, displacementMatrixElem (lam j) (m j) (n j) := by
    simp_rw [displacementMatrixElem_neg_lam, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  obtain ⟨k, hk⟩ : Odd (∑ j, (m j + n j)) := by rw [Finset.sum_add_distrib, Nat.odd_iff]; omega
  rw [hneg, hk, pow_succ, pow_mul]; norm_num

/-! ## Section 4: Two-Mode Transmon Coordinate Equivalence and Charge-Basis Structure -/

/-- Exact trigonometric equivalence between the junction-basis and mode-basis Josephson potentials
of the two-mode transmon (Eqs. 2917 and 2925–2930). -/
theorem twoModeTransmon_potential_equiv (EJ1 EJ2 φ1 φ2 : ℝ) :
    let phiS := φ1 + φ2; let phiD := φ1 - φ2;
    let Ebar := (EJ1 + EJ2) / 2; let δEJ := (EJ1 - EJ2) / 2;
    -EJ1 * Real.cos φ1 - EJ2 * Real.cos φ2 =
      -2 * Ebar * Real.cos (phiS / 2) * Real.cos (phiD / 2) +
        2 * δEJ * Real.sin (phiS / 2) * Real.sin (phiD / 2) := by
  dsimp only
  rw [show Real.cos φ1 = Real.cos ((φ1 + φ2) / 2 + (φ1 - φ2) / 2) by congr 1; ring,
    show Real.cos φ2 = Real.cos ((φ1 + φ2) / 2 - (φ1 - φ2) / 2) by congr 1; ring,
    Real.cos_add, Real.cos_sub]
  ring

/-- Two-mode transmon charging energy in orthonormal charge coordinates
`nS = (n1 + n2) / √2`, `nD = (n1 - n2) / √2`. -/
theorem twoModeTransmon_charging_ortho (EC Ep n1 n2 : ℝ) :
    let nS := (n1 + n2) / Real.sqrt 2; let nD := (n1 - n2) / Real.sqrt 2;
    4 * EC * (n1 ^ 2 + n2 ^ 2) + 4 * Ep * n1 * n2 =
      4 * (EC + Ep / 2) * nS ^ 2 + 4 * (EC - Ep / 2) * nD ^ 2 := by
  dsimp only; rw [div_pow, div_pow, Real.sq_sqrt (by norm_num)]; ring

/-- Two-mode transmon charging energy in the canonical conjugate charges
`nS = (n1 + n2) / 2`, `nD = (n1 - n2) / 2` to `phiS = φ1 + φ2`, `phiD = φ1 - φ2`. -/
theorem twoModeTransmon_charging_canonical (EC Ep n1 n2 : ℝ) :
    let nS := (n1 + n2) / 2; let nD := (n1 - n2) / 2;
    4 * EC * (n1 ^ 2 + n2 ^ 2) + 4 * Ep * n1 * n2 =
      8 * (EC + Ep / 2) * nS ^ 2 + 8 * (EC - Ep / 2) * nD ^ 2 := by
  dsimp only; ring

/-- Centered integer Cooper-pair charge in `{-K, ..., K}` indexed by `Fin (2 * K + 1)`. -/
def chargeVal (K : ℕ) (i : Fin (2 * K + 1)) : ℤ := (i.val : ℤ) - (K : ℤ)

/-- Diagonal block `A_k` of the truncated two-mode charge-basis Hamiltonian (Eq. 3006). -/
noncomputable def twoModeDiagBlock (EC Ep EJ2 : ℝ) (K : ℕ) (k : ℤ) :
    Matrix (Fin (2 * K + 1)) (Fin (2 * K + 1)) ℝ :=
  Matrix.of fun i j ↦
    let n2 : ℝ := (chargeVal K i : ℝ)
    (if i = j then 4 * EC * ((k : ℝ) ^ 2 + n2 ^ 2) + 4 * Ep * (k : ℝ) * n2 else 0) -
      (EJ2 / 2) * (if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0)

/-- Truncated two-mode transmon Hamiltonian in the junction charge basis on
`Fin (2 * K + 1) × Fin (2 * K + 1)` (Eqs. 2995–3011). -/
noncomputable def twoModeChargeHamiltonian (EC Ep EJ1 EJ2 : ℝ) (K : ℕ) :
    Matrix (Fin (2 * K + 1) × Fin (2 * K + 1)) (Fin (2 * K + 1) × Fin (2 * K + 1)) ℝ :=
  Matrix.of fun p q ↦
    let n1 : ℝ := (chargeVal K p.1 : ℝ)
    let n2 : ℝ := (chargeVal K p.2 : ℝ)
    (if p = q then 4 * EC * (n1 ^ 2 + n2 ^ 2) + 4 * Ep * n1 * n2 else 0) -
      (EJ1 / 2) * (if (p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val) ∧ p.2 = q.2 then 1 else 0) -
      (EJ2 / 2) * (if p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val) then 1 else 0)

/-- Each diagonal block `A_k` is real symmetric (Hermitian). -/
theorem twoModeDiagBlock_isHermitian (EC Ep EJ2 : ℝ) (K : ℕ) (k : ℤ) :
    (twoModeDiagBlock EC Ep EJ2 K k).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, twoModeDiagBlock, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij, or_comm]

/-- Each diagonal block `A_k` is tridiagonal. -/
theorem twoModeDiagBlock_isTridiagonal (EC Ep EJ2 : ℝ) (K : ℕ) (k : ℤ) :
    (twoModeDiagBlock EC Ep EJ2 K k).IsTridiagonal := by
  rw [Matrix.isTridiagonal_iff]; intro i j hfar
  have hne : i ≠ j := by intro h; subst h; omega
  have hna : ¬ (i.val + 1 = j.val ∨ j.val + 1 = i.val) := by omega
  simp [twoModeDiagBlock, Matrix.of_apply, hne, hna]

/-- The truncated two-mode charge-basis Hamiltonian is real symmetric (Hermitian). -/
theorem twoModeChargeHamiltonian_isHermitian (EC Ep EJ1 EJ2 : ℝ) (K : ℕ) :
    (twoModeChargeHamiltonian EC Ep EJ1 EJ2 K).IsHermitian := by
  ext p q
  simp only [Matrix.conjTranspose_apply, star_trivial, twoModeChargeHamiltonian, Matrix.of_apply]
  have h1 : ((q.1.val + 1 = p.1.val ∨ p.1.val + 1 = q.1.val) ∧ q.2 = p.2) ↔
      ((p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val) ∧ p.2 = q.2) :=
    ⟨fun ⟨h, he⟩ ↦ ⟨h.symm, he.symm⟩, fun ⟨h, he⟩ ↦ ⟨h.symm, he.symm⟩⟩
  have h2 : (q.1 = p.1 ∧ (q.2.val + 1 = p.2.val ∨ p.2.val + 1 = q.2.val)) ↔
      (p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val)) :=
    ⟨fun ⟨he, h⟩ ↦ ⟨he.symm, h.symm⟩, fun ⟨he, h⟩ ↦ ⟨he.symm, h.symm⟩⟩
  by_cases hpq : p = q
  · subst hpq; simp
  · simp [hpq, Ne.symm hpq, h1, h2]

/-- The `(i1, i1)` block equals the tridiagonal diagonal block `A_k` with `k = chargeVal K i1`. -/
theorem twoModeChargeHamiltonian_block_diag (EC Ep EJ1 EJ2 : ℝ) (K : ℕ) (i1 : Fin (2 * K + 1)) :
    (Matrix.of fun i2 j2 ↦ twoModeChargeHamiltonian EC Ep EJ1 EJ2 K (i1, i2) (i1, j2)) =
      twoModeDiagBlock EC Ep EJ2 K (chargeVal K i1) := by
  ext i2 j2; simp [Matrix.of_apply, twoModeChargeHamiltonian, twoModeDiagBlock]

/-- Adjacent off-diagonal blocks `|i1 - j1| = 1` equal `-(EJ1 / 2) • 1`. -/
theorem twoModeChargeHamiltonian_block_adj (EC Ep EJ1 EJ2 : ℝ) (K : ℕ)
    {i1 j1 : Fin (2 * K + 1)} (hadj : i1.val + 1 = j1.val ∨ j1.val + 1 = i1.val) :
    (Matrix.of fun i2 j2 ↦ twoModeChargeHamiltonian EC Ep EJ1 EJ2 K (i1, i2) (j1, j2)) =
      -(EJ1 / 2) • (1 : Matrix (Fin (2 * K + 1)) (Fin (2 * K + 1)) ℝ) := by
  ext i2 j2
  have hne : i1 ≠ j1 := by intro h; subst h; omega
  simp only [Matrix.of_apply, twoModeChargeHamiltonian, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, Prod.mk.injEq, hne, false_and, ↓reduceIte, hadj, true_and]
  by_cases h2 : i2 = j2 <;> simp [h2]

/-- Far off-diagonal blocks `|i1 - j1| > 1` vanish identically (block-tridiagonal structure). -/
theorem twoModeChargeHamiltonian_block_far (EC Ep EJ1 EJ2 : ℝ) (K : ℕ)
    {i1 j1 : Fin (2 * K + 1)} (hfar : i1.val + 1 < j1.val ∨ j1.val + 1 < i1.val) :
    (Matrix.of fun i2 j2 ↦ twoModeChargeHamiltonian EC Ep EJ1 EJ2 K (i1, i2) (j1, j2)) = 0 := by
  ext i2 j2
  have hne : i1 ≠ j1 := by intro h; subst h; omega
  have hna : ¬ (i1.val + 1 = j1.val ∨ j1.val + 1 = i1.val) := by omega
  simp [Matrix.of_apply, twoModeChargeHamiltonian, hne, hna]

end Papers.arxiv_2601_04407
