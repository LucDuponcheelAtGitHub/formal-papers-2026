module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Xuekang Liu, Bruno Clerckx,
   "Analog Computing with Hybrid Couplers and Phase Shifters", arXiv:2603.24604 (v2),
   https://arxiv.org/abs/2603.24604. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2603_24604.Interconnection
import Mathlib.Tactic

/-!
# Analog Computing with Hybrid Couplers and Phase Shifters: Characterization Theorem

This module formalizes Theorem 1, its sufficiency synthesis and necessity
structural decomposition (Section IV), reciprocity and unitarity of all
implementable networks, and a concrete non-degenerate $8$-port implementability example from
*"Analog Computing with Hybrid Couplers and Phase Shifters"* (`arXiv:2603.24604v2`), in Lean with
standard Lean axioms.

## Main declarations
- `couplerPhaseBlock_synthesis`: Synthesis of a general $2 \times 2$ coupler-phase block from one
  hybrid coupler and three phase shifters (Eqs. `eq:alpha`–`eq:gamma`).
- `hybridCouplerTransmission_eq_couplerPhaseBlock`, `couplerPhaseBlock_erratum_counterexample`:
  Exact coupler-phase block parameters for the hybrid coupler and compiling counterexample to
  the swapped phase assignment in the necessity proof (`main.tex:782`).
- `isLayerBlockDiag_of_layerBlockDiag`, `IsLayerBlockDiag.mem_unitaryGroup`,
  `alternatingLayerProd_succ_right`, `HasCouplerPhaseDecomposition.mul`,
  `HasCouplerPhaseDecomposition.of_diagBlock`, `HasCouplerPhaseDecomposition.mem_unitaryGroup`,
  `hasCouplerPhaseDecomposition_iff_pos`: Structural closure and unitarity of layered
  decompositions.
- `IsImplementableNetwork.matchedReciprocal_of_hasCouplerPhaseDecomposition`,
  `IsImplementableNetwork.exists_hasCouplerPhaseDecomposition`, `isImplementableNetwork_iff`,
  `isImplementableNetwork_matchedReciprocal_iff`: Necessary and sufficient characterization of
  implementable microwave networks (Theorem 1).
- `IsImplementableNetwork.transpose_eq`, `IsImplementableNetwork.mem_unitaryGroup`: Reciprocity
  and unitarity of every implementable $2N$-port scattering matrix.
- `nondegenerate_eightPort_implementable`: Non-vacuity witness of a nontrivial implementable
  $8$-port network.

## Source correspondence
- Section III, Theorem 1, Eqs. (`eq:theor`), (`eq:Dell`),
  (`eq:Dellc`): `isImplementableNetwork_iff`, `isImplementableNetwork_matchedReciprocal_iff`.
- Section IV (`\label{sec:proof}`, `main.tex:631–783`), Eqs. (`eq:alpha`)–(`eq:gamma`):
  `couplerPhaseBlock_synthesis`,
  `IsImplementableNetwork.matchedReciprocal_of_hasCouplerPhaseDecomposition`,
  `IsImplementableNetwork.exists_hasCouplerPhaseDecomposition`.

## Formalization Notes
- `main.tex:782` (Section IV.B, Proof of Necessity): the proof writes
  $\theta_{\ell,c,11} = \theta_{\ell,c,22} = 0$ and $\theta_{\ell,c,12} = \theta_{\ell,c,21} =
  \pi/2$ for the hybrid coupler block $\mathbf{D} = [[j, 1]^T, [1, j]^T]/\sqrt{2}$; these
  diagonal and off-diagonal phase assignments are swapped and should be $\theta_{\ell,c,11} =
  \theta_{\ell,c,22} = \pi/2$ and $\theta_{\ell,c,12} = \theta_{\ell,c,21} = 0$ (verified in
  `couplerPhaseBlock_erratum_counterexample` and `hybridCouplerTransmission_eq_couplerPhaseBlock`).
-/
@[expose] public section
namespace Papers.arxiv_2603_24604

open Matrix
open scoped Matrix Kronecker

/-! ### Section IV.A: Coupler-Phase Synthesis & Layer Block-Diagonal Unitarity -/

private theorem diagBlock_one_one (A B : Matrix (Fin 1) (Fin 1) ℂ) :
    diagBlock A B = ![![A 0 0, 0], ![0, B 0 0]] := by
  ext i k; fin_cases i <;> fin_cases k <;> simp [diagBlock_apply]

private theorem exp_I_mul_pi_div_two : Complex.exp (Complex.I * (Real.pi / 2 : ℝ)) = Complex.I := by
  have h : Complex.I * (Real.pi / 2 : ℂ) = (Real.pi / 2 : ℂ) * Complex.I := mul_comm _ _
  rw [Complex.ofReal_div, Complex.ofReal_ofNat, h, Complex.exp_pi_div_two_mul_I]

private theorem exp_I_mul_add (x y : ℝ) :
    Complex.exp (Complex.I * (x : ℂ)) * Complex.exp (Complex.I * (y : ℂ)) =
      Complex.exp (Complex.I * ((x + y : ℝ) : ℂ)) := by
  rw [← Complex.exp_add, Complex.ofReal_add, mul_add]

/-- Synthesis of a $2 \times 2$ `couplerPhaseBlock` from a hybrid coupler and three phase
shifters. -/
theorem couplerPhaseBlock_synthesis (θ₁₁ θ₁₂ θ₂₁ : ℝ) :
    diagBlock (phaseShifterTransmission (θ₁₁ - θ₂₁ - Real.pi / 2)) interconnectionTransmission *
        hybridCouplerTransmission *
        diagBlock (phaseShifterTransmission θ₂₁)
          (phaseShifterTransmission (Real.pi / 2 - θ₁₁ + θ₁₂ + θ₂₁)) =
      couplerPhaseBlock θ₁₁ θ₁₂ θ₂₁ := by
  ext (i : Fin 2) (k : Fin 2)
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply,
    Fin.sum_univ_two, diagBlock_one_one, diagBlock_one_one]
  simp only [hybridCouplerTransmission_apply, couplerPhaseBlock_apply,
    phaseShifterTransmission_apply, interconnectionTransmission_def, Matrix.one_apply_eq]
  fin_cases i <;> fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul]
  · calc Complex.exp (Complex.I * ↑(θ₁₁ - θ₂₁ - Real.pi / 2)) * ((1 / ↑√2) * Complex.I) *
          Complex.exp (Complex.I * ↑θ₂₁)
      _ = (1 / ↑√2) * (Complex.exp (Complex.I * ↑(θ₁₁ - θ₂₁ - Real.pi / 2)) *
            Complex.exp (Complex.I * ↑(Real.pi / 2)) * Complex.exp (Complex.I * ↑θ₂₁)) := by
          rw [exp_I_mul_pi_div_two]; ring
      _ = (1 / ↑√2) * Complex.exp (Complex.I * ↑θ₁₁) := by
          rw [exp_I_mul_add, exp_I_mul_add]; congr 2; push_cast; ring
  · calc Complex.exp (Complex.I * ↑(θ₁₁ - θ₂₁ - Real.pi / 2)) * (1 / ↑√2) *
          Complex.exp (Complex.I * ↑(Real.pi / 2 - θ₁₁ + θ₁₂ + θ₂₁))
      _ = (1 / ↑√2) * (Complex.exp (Complex.I * ↑(θ₁₁ - θ₂₁ - Real.pi / 2)) *
            Complex.exp (Complex.I * ↑(Real.pi / 2 - θ₁₁ + θ₁₂ + θ₂₁))) := by ring
      _ = (1 / ↑√2) * Complex.exp (Complex.I * ↑θ₁₂) := by
          rw [exp_I_mul_add]; congr 2; push_cast; ring
  · calc (1 / ↑√2) * Complex.I * Complex.exp (Complex.I * ↑(Real.pi / 2 - θ₁₁ + θ₁₂ + θ₂₁))
      _ = (1 / ↑√2) * (Complex.exp (Complex.I * ↑(Real.pi / 2)) *
            Complex.exp (Complex.I * ↑(Real.pi / 2 - θ₁₁ + θ₁₂ + θ₂₁))) := by
          rw [exp_I_mul_pi_div_two]; ring
      _ = (1 / ↑√2) * Complex.exp (Complex.I * ↑(Real.pi - θ₁₁ + θ₁₂ + θ₂₁)) := by
          rw [exp_I_mul_add]; congr 2; push_cast; ring

private theorem conjTranspose_mul_three {N : ℕ} {A B C : Matrix (Fin N) (Fin N) ℂ}
    (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) (hC : Cᴴ * C = 1) :
    (A * B * C)ᴴ * (A * B * C) = 1 := by
  calc (A * B * C)ᴴ * (A * B * C)
    _ = Cᴴ * (Bᴴ * (Aᴴ * A) * B) * C := by simp [Matrix.mul_assoc]
    _ = 1 := by rw [hA, Matrix.mul_one, hB, Matrix.mul_one, hC]

private theorem mul_conjTranspose_three {N : ℕ} {A B C : Matrix (Fin N) (Fin N) ℂ}
    (hA : A * Aᴴ = 1) (hB : B * Bᴴ = 1) (hC : C * Cᴴ = 1) :
    (A * B * C) * (A * B * C)ᴴ = 1 := by
  calc (A * B * C) * (A * B * C)ᴴ
    _ = A * (B * (C * Cᴴ) * Bᴴ) * Aᴴ := by simp [Matrix.mul_assoc]
    _ = 1 := by rw [hC, Matrix.mul_one, hB, Matrix.mul_one, hA]

@[simp] theorem couplerPhaseBlock_conjTranspose_mul (θ₁₁ θ₁₂ θ₂₁ : ℝ) :
    (couplerPhaseBlock θ₁₁ θ₁₂ θ₂₁)ᴴ * couplerPhaseBlock θ₁₁ θ₁₂ θ₂₁ = 1 := by
  rw [← couplerPhaseBlock_synthesis]
  refine conjTranspose_mul_three ?_ hybridCouplerTransmission_conjTranspose_mul ?_
  · rw [diagBlock_conjTranspose, diagBlock_mul, phaseShifterTransmission_conjTranspose_mul,
      interconnectionTransmission_def, conjTranspose_one, mul_one, diagBlock_one]
  · rw [diagBlock_conjTranspose, diagBlock_mul, phaseShifterTransmission_conjTranspose_mul,
      phaseShifterTransmission_conjTranspose_mul, diagBlock_one]

@[simp] theorem couplerPhaseBlock_mul_conjTranspose (θ₁₁ θ₁₂ θ₂₁ : ℝ) :
    couplerPhaseBlock θ₁₁ θ₁₂ θ₂₁ * (couplerPhaseBlock θ₁₁ θ₁₂ θ₂₁)ᴴ = 1 := by
  rw [← couplerPhaseBlock_synthesis]
  refine mul_conjTranspose_three ?_ hybridCouplerTransmission_mul_conjTranspose ?_
  · rw [diagBlock_conjTranspose, diagBlock_mul, phaseShifterTransmission_mul_conjTranspose,
      interconnectionTransmission_def, conjTranspose_one, mul_one, diagBlock_one]
  · rw [diagBlock_conjTranspose, diagBlock_mul, phaseShifterTransmission_mul_conjTranspose,
      phaseShifterTransmission_mul_conjTranspose, diagBlock_one]

theorem couplerPhaseBlock_mem_unitaryGroup (θ₁₁ θ₁₂ θ₂₁ : ℝ) :
    couplerPhaseBlock θ₁₁ θ₁₂ θ₂₁ ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  Matrix.mem_unitaryGroup_iff.mpr (couplerPhaseBlock_mul_conjTranspose θ₁₁ θ₁₂ θ₂₁)

/-- Representation of `hybridCouplerTransmission` as `couplerPhaseBlock (Real.pi / 2) 0 0`,
showing that diagonal phases equal $\pi/2$ and off-diagonal phases equal $0$. -/
theorem hybridCouplerTransmission_eq_couplerPhaseBlock :
    hybridCouplerTransmission = couplerPhaseBlock (Real.pi / 2) 0 0 := by
  have h : (Real.pi - Real.pi / 2 + 0 + 0 : ℝ) = Real.pi / 2 := by ring
  ext i k; simp only [hybridCouplerTransmission_apply, couplerPhaseBlock_apply]
  rw [h, exp_I_mul_pi_div_two]
  fin_cases i <;> fin_cases k <;> simp

/-- Counterexample showing that the swapped phase assignment
$\theta_{11} = 0$, $\theta_{12} = \theta_{21} = \pi/2$ yields
$\frac{1}{\sqrt{2}}\begin{bmatrix} 1 & j \\ j & 1 \end{bmatrix} \neq \mathbf{D}$ and gives
$\theta_{22} = \pi - \theta_{11} + \theta_{12} + \theta_{21} = 2\pi \neq 0$, whereas the true
parameters for a hybrid coupler are $\theta_{11} = \pi/2$ and $\theta_{12} = \theta_{21} = 0$. -/
theorem couplerPhaseBlock_erratum_counterexample :
    couplerPhaseBlock 0 (Real.pi / 2) (Real.pi / 2) ≠ hybridCouplerTransmission ∧
      (Real.pi - 0 + Real.pi / 2 + Real.pi / 2 : ℝ) = 2 * Real.pi := by
  refine ⟨fun hEq ↦ ?_, by ring⟩
  have h00 := congr_fun (congr_fun hEq 0) 0
  simp only [couplerPhaseBlock_apply, hybridCouplerTransmission_apply, Matrix.cons_val_zero,
    Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h00
  have hsqrt : (1 / Real.sqrt 2 : ℂ) ≠ 0 := by
    have : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    exact one_div_ne_zero (by exact_mod_cast this)
  have hI : (1 : ℂ) = Complex.I := mul_left_cancel₀ hsqrt (by simpa using h00)
  have him := congr_arg Complex.im hI
  simp at him

private theorem star_exp_I_mul_real' (θ : ℝ) :
    star (Complex.exp (Complex.I * θ)) = Complex.exp (Complex.I * (-θ : ℝ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]; congr 1; simp [mul_comm]

@[simp] theorem phaseShiftDiag_zero (S : ℕ) : phaseShiftDiag S (fun _ ↦ 0) = 1 := by
  rw [phaseShiftDiag_def]; simp

@[simp] theorem phaseShiftDiag_conjTranspose_mul (S : ℕ) (θ : Fin S → ℝ) :
    (phaseShiftDiag S θ)ᴴ * phaseShiftDiag S θ = 1 := by
  rw [phaseShiftDiag_def]
  ext i k; simp only [diagonal_conjTranspose, diagonal_mul_diagonal]
  by_cases h : i = k
  · subst h; simp only [diagonal_apply_eq, Pi.star_apply, star_exp_I_mul_real', Matrix.one_apply_eq]
    rw [exp_I_mul_add, neg_add_cancel, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  · simp [diagonal_apply_ne _ h, Matrix.one_apply_ne h]

@[simp] theorem phaseShiftDiag_mul_conjTranspose (S : ℕ) (θ : Fin S → ℝ) :
    phaseShiftDiag S θ * (phaseShiftDiag S θ)ᴴ = 1 := by
  rw [phaseShiftDiag_def]
  ext i k; simp only [diagonal_conjTranspose, diagonal_mul_diagonal]
  by_cases h : i = k
  · subst h; simp only [diagonal_apply_eq, Pi.star_apply, star_exp_I_mul_real', Matrix.one_apply_eq]
    rw [exp_I_mul_add, add_neg_cancel, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  · simp [diagonal_apply_ne _ h, Matrix.one_apply_ne h]

theorem diagBlock_phaseShiftDiag {S M : ℕ} (θ₁ : Fin S → ℝ) (θ₂ : Fin M → ℝ) :
    diagBlock (phaseShiftDiag S θ₁) (phaseShiftDiag M θ₂) =
      phaseShiftDiag (S + M) (Sum.elim θ₁ θ₂ ∘ finSumFinEquiv.symm) := by
  ext i k; rcases h₁ : finSumFinEquiv.symm i with i₁ | i₂ <;>
    rcases h₂ : finSumFinEquiv.symm k with k₁ | k₂ <;>
    simp [diagBlock_def, phaseShiftDiag_def, h₁, h₂, diagonal_apply,
      ← finSumFinEquiv.symm.injective.eq_iff]

@[simp] theorem layerBlockDiag_conjTranspose_mul {N : ℕ} (C S : ℕ) (h : 2 * C + S = N)
    (θ₁₁ θ₁₂ θ₂₁ : Fin C → ℝ) (θ : Fin S → ℝ) :
    (layerBlockDiag C S h θ₁₁ θ₁₂ θ₂₁ θ)ᴴ * layerBlockDiag C S h θ₁₁ θ₁₂ θ₂₁ θ = 1 := by
  subst h; rw [layerBlockDiag_def]
  simp only [castDim_rfl, diagBlock_conjTranspose, diagBlock_mul, blockDiagTwo_conjTranspose,
    blockDiagTwo_mul, couplerPhaseBlock_conjTranspose_mul, phaseShiftDiag_conjTranspose_mul]
  rw [blockDiagTwo_const, kroneckerFin_one, castDim_one, diagBlock_one]

@[simp] theorem layerBlockDiag_mul_conjTranspose {N : ℕ} (C S : ℕ) (h : 2 * C + S = N)
    (θ₁₁ θ₁₂ θ₂₁ : Fin C → ℝ) (θ : Fin S → ℝ) :
    layerBlockDiag C S h θ₁₁ θ₁₂ θ₂₁ θ * (layerBlockDiag C S h θ₁₁ θ₁₂ θ₂₁ θ)ᴴ = 1 := by
  subst h; rw [layerBlockDiag_def]
  simp only [castDim_rfl, diagBlock_conjTranspose, diagBlock_mul, blockDiagTwo_conjTranspose,
    blockDiagTwo_mul, couplerPhaseBlock_mul_conjTranspose, phaseShiftDiag_mul_conjTranspose]
  rw [blockDiagTwo_const, kroneckerFin_one, castDim_one, diagBlock_one]

theorem angleModTwoPi_mem_Ico (x : ℝ) : angleModTwoPi x ∈ Set.Ico 0 (2 * Real.pi) := by
  rw [angleModTwoPi_def]; have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have h1 := (le_div_iff₀' hpi).mp (Int.floor_le (x / (2 * Real.pi)))
  have h2 := (div_lt_iff₀' hpi).mp (Int.lt_floor_add_one (x / (2 * Real.pi)))
  exact ⟨by linarith, by linarith⟩

@[simp] theorem exp_I_mul_angleModTwoPi (x : ℝ) :
    Complex.exp (Complex.I * (angleModTwoPi x : ℂ)) = Complex.exp (Complex.I * (x : ℂ)) := by
  let k : ℤ := -⌊x / (2 * Real.pi)⌋
  have h : Complex.I * (angleModTwoPi x : ℂ) =
      Complex.I * (x : ℂ) + (k : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    rw [angleModTwoPi_def]; dsimp [k]; push_cast; ring
  rw [h, Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, _root_.one_zpow, mul_one]

@[simp] theorem couplerPhaseBlock_angleModTwoPi (θ₁₁ θ₁₂ θ₂₁ : ℝ) :
    couplerPhaseBlock (angleModTwoPi θ₁₁) (angleModTwoPi θ₁₂) (angleModTwoPi θ₂₁) =
      couplerPhaseBlock θ₁₁ θ₁₂ θ₂₁ := by
  have h : ∀ a b c : ℝ, Complex.exp (Complex.I * ((Real.pi - a + b + c : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (Real.pi : ℂ)) * (Complex.exp (Complex.I * (a : ℂ)))⁻¹ *
        Complex.exp (Complex.I * (b : ℂ)) * Complex.exp (Complex.I * (c : ℂ)) := by
    intro a b c; rw [← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  ext i k; simp only [couplerPhaseBlock_apply]
  fin_cases i <;> fin_cases k
  · simp [exp_I_mul_angleModTwoPi]
  · simp [exp_I_mul_angleModTwoPi]
  · simp [exp_I_mul_angleModTwoPi]
  · rw [h, h]; simp [exp_I_mul_angleModTwoPi]

/-- Any `layerBlockDiag` satisfies `IsLayerBlockDiag` after reducing angles modulo $2\pi$. -/
theorem isLayerBlockDiag_of_layerBlockDiag {N : ℕ} (C S : ℕ) (h : 2 * C + S = N)
    (θ₁₁ θ₁₂ θ₂₁ : Fin C → ℝ) (θ : Fin S → ℝ) :
    IsLayerBlockDiag (layerBlockDiag C S h θ₁₁ θ₁₂ θ₂₁ θ) := by
  refine ⟨C, S, h, fun c ↦ angleModTwoPi (θ₁₁ c), fun c ↦ angleModTwoPi (θ₁₂ c),
    fun c ↦ angleModTwoPi (θ₂₁ c), fun s ↦ angleModTwoPi (θ s),
    fun c ↦ ⟨angleModTwoPi_mem_Ico _, angleModTwoPi_mem_Ico _, angleModTwoPi_mem_Ico _⟩,
    fun s ↦ angleModTwoPi_mem_Ico _, ?_⟩
  simp only [layerBlockDiag_def, couplerPhaseBlock_angleModTwoPi]
  congr 2; ext i k; simp [phaseShiftDiag_apply]

@[simp] theorem IsLayerBlockDiag.one {N : ℕ} : IsLayerBlockDiag (1 : Matrix (Fin N) (Fin N) ℂ) := by
  have h : (1 : Matrix (Fin N) (Fin N) ℂ) =
      layerBlockDiag 0 N (Nat.zero_add N) Fin.elim0 Fin.elim0 Fin.elim0 (fun _ ↦ 0) := by
    ext i k
    simp [layerBlockDiag_def, diagBlock_apply, Matrix.one_apply, Fin.ext_iff]
  rw [h]; exact isLayerBlockDiag_of_layerBlockDiag 0 N _ _ _ _ _

theorem IsLayerBlockDiag.conjTranspose_mul {N : ℕ} {D : Matrix (Fin N) (Fin N) ℂ}
    (hD : IsLayerBlockDiag D) : Dᴴ * D = 1 := by
  rcases hD with ⟨C, S, h, θ₁₁, θ₁₂, θ₂₁, θ, _, _, rfl⟩
  exact layerBlockDiag_conjTranspose_mul C S h θ₁₁ θ₁₂ θ₂₁ θ

theorem IsLayerBlockDiag.mul_conjTranspose {N : ℕ} {D : Matrix (Fin N) (Fin N) ℂ}
    (hD : IsLayerBlockDiag D) : D * Dᴴ = 1 := by
  rcases hD with ⟨C, S, h, θ₁₁, θ₁₂, θ₂₁, θ, _, _, rfl⟩
  exact layerBlockDiag_mul_conjTranspose C S h θ₁₁ θ₁₂ θ₂₁ θ

/-- Every `IsLayerBlockDiag` matrix lies in `Matrix.unitaryGroup (Fin N) ℂ`. -/
theorem IsLayerBlockDiag.mem_unitaryGroup {N : ℕ} {D : Matrix (Fin N) (Fin N) ℂ}
    (hD : IsLayerBlockDiag D) : D ∈ Matrix.unitaryGroup (Fin N) ℂ :=
  Matrix.mem_unitaryGroup_iff.mpr hD.mul_conjTranspose

theorem IsLayerBlockDiag.castDim {K N : ℕ} (h : K = N) {D : Matrix (Fin K) (Fin K) ℂ}
    (hD : IsLayerBlockDiag D) : IsLayerBlockDiag (castDim h D) := by subst h; exact hD

theorem IsLayerBlockDiag.diagBlock_one {N M : ℕ} {D : Matrix (Fin N) (Fin N) ℂ}
    (hD : IsLayerBlockDiag D) : IsLayerBlockDiag (diagBlock D (1 : Matrix (Fin M) (Fin M) ℂ)) := by
  rcases hD with ⟨C, S, h, θ₁₁, θ₁₂, θ₂₁, θ, _, _, rfl⟩; subst h
  have hEq : diagBlock (layerBlockDiag C S rfl θ₁₁ θ₁₂ θ₂₁ θ) (1 : Matrix (Fin M) (Fin M) ℂ) =
      layerBlockDiag C (S + M) (Nat.add_assoc (2 * C) S M).symm θ₁₁ θ₁₂ θ₂₁
        (Sum.elim θ (fun _ ↦ 0) ∘ finSumFinEquiv.symm) := by
    rw [layerBlockDiag_def, layerBlockDiag_def, castDim_rfl, ← phaseShiftDiag_zero M,
      diagBlock_assoc, diagBlock_phaseShiftDiag]
  rw [hEq]; exact isLayerBlockDiag_of_layerBlockDiag _ _ _ _ _ _ _

/-! ### Layered Product Closure & Unitarity -/

/-- Right-unfolding recursion for `alternatingLayerProd`. -/
theorem alternatingLayerProd_succ_right {N : ℕ} (L : ℕ) (P D : ℕ → Matrix (Fin N) (Fin N) ℂ) :
    alternatingLayerProd (L + 1) P D =
      alternatingLayerProd L (fun ℓ ↦ P (ℓ + 1)) (fun ℓ ↦ D (ℓ + 1)) * (D 1 * P 0) := by
  induction L with
  | zero => simp [Matrix.mul_assoc]
  | succ m ih =>
    rw [alternatingLayerProd_succ, ih, alternatingLayerProd_succ]; simp only [Matrix.mul_assoc]

theorem alternatingLayerProd_congr {N : ℕ} (L : ℕ) {P₁ P₂ D₁ D₂ : ℕ → Matrix (Fin N) (Fin N) ℂ}
    (hP : ∀ ℓ ≤ L, P₁ ℓ = P₂ ℓ) (hD : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ L → D₁ ℓ = D₂ ℓ) :
    alternatingLayerProd L P₁ D₁ = alternatingLayerProd L P₂ D₂ := by
  induction L with
  | zero => exact hP 0 (le_refl 0)
  | succ m ih =>
    simp only [alternatingLayerProd_succ]
    rw [hP (m + 1) (le_refl _), hD (m + 1) (by omega) (le_refl _),
      ih (fun ℓ hℓ ↦ hP ℓ (by omega)) (fun ℓ h1 h2 ↦ hD ℓ h1 (by omega))]

/-- Equivalent positive-depth ($L \ge 1$) formulation of `HasCouplerPhaseDecomposition`. -/
theorem hasCouplerPhaseDecomposition_iff_pos {N : ℕ} (Sbar : Matrix (Fin N) (Fin N) ℂ) :
    HasCouplerPhaseDecomposition Sbar ↔
      ∃ (L : ℕ) (P D : ℕ → Matrix (Fin N) (Fin N) ℂ), 1 ≤ L ∧
        (∀ ℓ ≤ L, Matrix.IsPermutationMatrix (P ℓ)) ∧
        (∀ ℓ, 1 ≤ ℓ → ℓ ≤ L → IsLayerBlockDiag (D ℓ)) ∧
        Sbar = alternatingLayerProd L P D := by
  constructor
  · rintro ⟨L, P, D, hP, hD, rfl⟩
    rcases L with _ | m
    · refine ⟨1, fun ℓ ↦ if ℓ = 0 then P 0 else 1, fun _ ↦ 1, le_refl 1, ?_, ?_, by simp⟩
      · intro ℓ _; by_cases h : ℓ = 0
        · simp [h, hP 0 (le_refl 0)]
        · simp [h, isPermutationMatrix_one]
      · intro _ _ _; exact IsLayerBlockDiag.one
    · exact ⟨m + 1, P, D, by omega, hP, hD, rfl⟩
  · rintro ⟨L, P, D, _, hP, hD, hEq⟩; exact ⟨L, P, D, hP, hD, hEq⟩

theorem HasCouplerPhaseDecomposition.of_isPermutationMatrix {N : ℕ}
    {P : Matrix (Fin N) (Fin N) ℂ} (hP : Matrix.IsPermutationMatrix P) :
    HasCouplerPhaseDecomposition P :=
  ⟨0, fun _ ↦ P, fun _ ↦ 1, fun _ _ ↦ hP, fun _ h1 h2 ↦ by omega, rfl⟩

theorem HasCouplerPhaseDecomposition.one {N : ℕ} :
    HasCouplerPhaseDecomposition (1 : Matrix (Fin N) (Fin N) ℂ) :=
  HasCouplerPhaseDecomposition.of_isPermutationMatrix isPermutationMatrix_one

theorem HasCouplerPhaseDecomposition.of_isLayerBlockDiag {N : ℕ} {D : Matrix (Fin N) (Fin N) ℂ}
    (hD : IsLayerBlockDiag D) : HasCouplerPhaseDecomposition D :=
  ⟨1, fun _ ↦ 1, fun _ ↦ D, fun _ _ ↦ isPermutationMatrix_one, fun _ _ _ ↦ hD, by simp⟩

theorem HasCouplerPhaseDecomposition.perm_mul {N : ℕ} {P B : Matrix (Fin N) (Fin N) ℂ}
    (hP : Matrix.IsPermutationMatrix P) (hB : HasCouplerPhaseDecomposition B) :
    HasCouplerPhaseDecomposition (P * B) := by
  rcases hB with ⟨L, P₂, D₂, hP₂, hD₂, rfl⟩
  let P₂' : ℕ → Matrix (Fin N) (Fin N) ℂ := fun ℓ ↦ if ℓ = L then P * P₂ L else P₂ ℓ
  refine ⟨L, P₂', D₂, ?_, hD₂, ?_⟩
  · intro ℓ hℓ; by_cases h : ℓ = L
    · subst h; simp [P₂', isPermutationMatrix_mul hP (hP₂ ℓ (le_refl ℓ))]
    · simp [P₂', h, hP₂ ℓ hℓ]
  · rcases L with _ | m
    · simp [P₂']
    · simp only [alternatingLayerProd_succ]
      have hcongr : alternatingLayerProd m P₂' D₂ = alternatingLayerProd m P₂ D₂ :=
        alternatingLayerProd_congr m
          (fun ℓ hℓ ↦ by dsimp [P₂']; exact ite_eq_right (by omega)) (fun _ _ _ ↦ rfl)
      have htop : P₂' (m + 1) = P * P₂ (m + 1) := by simp [P₂']
      rw [hcongr, htop, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]

/-- Closure of `HasCouplerPhaseDecomposition` under matrix multiplication. -/
theorem HasCouplerPhaseDecomposition.mul {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℂ}
    (hA : HasCouplerPhaseDecomposition A) (hB : HasCouplerPhaseDecomposition B) :
    HasCouplerPhaseDecomposition (A * B) := by
  rcases hA with ⟨L₁, P₁, D₁, hP₁, hD₁, rfl⟩
  induction L₁ with
  | zero => exact HasCouplerPhaseDecomposition.perm_mul (hP₁ 0 (le_refl 0)) hB
  | succ m ih =>
    rw [alternatingLayerProd_succ, Matrix.mul_assoc, Matrix.mul_assoc]
    have hm : HasCouplerPhaseDecomposition (alternatingLayerProd m P₁ D₁ * B) :=
      ih (fun ℓ hℓ ↦ hP₁ ℓ (by omega)) (fun ℓ h1 h2 ↦ hD₁ ℓ h1 (by omega))
    rcases hm with ⟨L₂, P₂, D₂, hP₂, hD₂, hEq⟩
    let P' : ℕ → Matrix (Fin N) (Fin N) ℂ := fun ℓ ↦ if ℓ = L₂ + 1 then P₁ (m + 1) else P₂ ℓ
    let D' : ℕ → Matrix (Fin N) (Fin N) ℂ := fun ℓ ↦ if ℓ = L₂ + 1 then D₁ (m + 1) else D₂ ℓ
    refine ⟨L₂ + 1, P', D', ?_, ?_, ?_⟩
    · intro ℓ hℓ; dsimp [P']; split_ifs with h
      · exact hP₁ (m + 1) (le_refl _)
      · exact hP₂ ℓ (by omega)
    · intro ℓ h1 h2; dsimp [D']; split_ifs with h
      · exact hD₁ (m + 1) (by omega) (le_refl _)
      · exact hD₂ ℓ h1 (by omega)
    · simp only [alternatingLayerProd_succ]
      have hcongr : alternatingLayerProd L₂ P' D' = alternatingLayerProd L₂ P₂ D₂ :=
        alternatingLayerProd_congr L₂
          (fun ℓ hℓ ↦ by dsimp [P']; exact ite_eq_right (by omega))
          (fun ℓ _ h2 ↦ by dsimp [D']; exact ite_eq_right (by omega))
      have hPtop : P' (L₂ + 1) = P₁ (m + 1) := by simp [P']
      have hDtop : D' (L₂ + 1) = D₁ (m + 1) := by simp [D']
      rw [hcongr, hPtop, hDtop, ← hEq, Matrix.mul_assoc]

theorem HasCouplerPhaseDecomposition.mul_perm {N : ℕ} {A P : Matrix (Fin N) (Fin N) ℂ}
    (hA : HasCouplerPhaseDecomposition A) (hP : Matrix.IsPermutationMatrix P) :
    HasCouplerPhaseDecomposition (A * P) :=
  hA.mul (HasCouplerPhaseDecomposition.of_isPermutationMatrix hP)

theorem HasCouplerPhaseDecomposition.castDim {K N : ℕ} (h : K = N) {A : Matrix (Fin K) (Fin K) ℂ}
    (hA : HasCouplerPhaseDecomposition A) : HasCouplerPhaseDecomposition (castDim h A) := by
  subst h; exact hA

private theorem diagBlock_alternatingLayerProd_one {N M : ℕ} (L : ℕ)
    (P D : ℕ → Matrix (Fin N) (Fin N) ℂ) :
    diagBlock (alternatingLayerProd L P D) (1 : Matrix (Fin M) (Fin M) ℂ) =
      alternatingLayerProd L (fun ℓ ↦ diagBlock (P ℓ) (1 : Matrix (Fin M) (Fin M) ℂ))
        (fun ℓ ↦ diagBlock (D ℓ) (1 : Matrix (Fin M) (Fin M) ℂ)) := by
  induction L with
  | zero => rfl
  | succ m ih =>
    rw [alternatingLayerProd_succ, alternatingLayerProd_succ, ← ih, diagBlock_mul, diagBlock_mul,
      Matrix.mul_one, Matrix.mul_one]

theorem HasCouplerPhaseDecomposition.diagBlock_one {N M : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : HasCouplerPhaseDecomposition A) :
    HasCouplerPhaseDecomposition (diagBlock A (1 : Matrix (Fin M) (Fin M) ℂ)) := by
  rcases hA with ⟨L, P, D, hP, hD, rfl⟩
  refine ⟨L, fun ℓ ↦ diagBlock (P ℓ) 1, fun ℓ ↦ diagBlock (D ℓ) 1,
    fun ℓ hℓ ↦ isPermutationMatrix_diagBlock (hP ℓ hℓ) isPermutationMatrix_one,
    fun ℓ h1 h2 ↦ (hD ℓ h1 h2).diagBlock_one, diagBlock_alternatingLayerProd_one L P D⟩

private theorem one_diagBlock_eq_perm_conj {N M : ℕ} (B : Matrix (Fin M) (Fin M) ℂ) :
    let e : Equiv.Perm (Fin (N + M)) := finAddFlip.trans (finCongr (Nat.add_comm M N));
    diagBlock (1 : Matrix (Fin N) (Fin N) ℂ) B =
      e.permMatrix ℂ * castDim (Nat.add_comm M N) (diagBlock B (1 : Matrix (Fin N) (Fin N) ℂ)) *
        (e.permMatrix ℂ)ᵀ := by
  intro e
  have hconj : e.permMatrix ℂ *
      castDim (Nat.add_comm M N) (diagBlock B (1 : Matrix (Fin N) (Fin N) ℂ)) *
      (e.permMatrix ℂ)ᵀ =
      (castDim (Nat.add_comm M N) (diagBlock B (1 : Matrix (Fin N) (Fin N) ℂ))).submatrix e e := by
    ext i k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Equiv.Perm.permMatrix,
      PEquiv.toMatrix_toPEquiv_apply, Pi.single_apply, submatrix_apply]
    have hL : ∀ j : Fin (N + M), ∑ x : Fin (N + M),
        (if x = e i then (1 : ℂ) else 0) *
          (castDim (Nat.add_comm M N) (diagBlock B (1 : Matrix (Fin N) (Fin N) ℂ))) x j =
        (castDim (Nat.add_comm M N) (diagBlock B (1 : Matrix (Fin N) (Fin N) ℂ))) (e i) j := by
      intro j; simp
    simp_rw [hL]; simp
  rw [hconj]; ext i k
  have heValLt : ∀ x : Fin (N + M), x.val < N → (e x).val = M + x.val := fun x hx ↦ by
    have hx' : finAddFlip (⟨x.val, x.isLt⟩ : Fin (N + M)) = ⟨M + x.val, by omega⟩ :=
      finAddFlip_apply_mk_left hx
    change (finCongr (Nat.add_comm M N) (finAddFlip x)).val = M + x.val
    rw [finCongr_apply, Fin.val_cast]; exact congrArg Fin.val hx'
  have heValGe : ∀ x : Fin (N + M), ¬ x.val < N → (e x).val = x.val - N := fun x hx ↦ by
    have hx' : finAddFlip (⟨x.val, x.isLt⟩ : Fin (N + M)) = ⟨x.val - N, by omega⟩ :=
      finAddFlip_apply_mk_right (Nat.le_of_not_lt hx) x.isLt
    change (finCongr (Nat.add_comm M N) (finAddFlip x)).val = x.val - N
    rw [finCongr_apply, Fin.val_cast]; exact congrArg Fin.val hx'
  simp only [submatrix_apply, castDim_apply, diagBlock_apply, Fin.val_cast]
  by_cases hi : i.val < N <;> by_cases hk : k.val < N
  · have hei : ¬ (e i).val < M := by rw [heValLt i hi]; omega
    have hek : ¬ (e k).val < M := by rw [heValLt k hk]; omega
    have hiEq : (⟨i.val, hi⟩ : Fin N) = ⟨(e i).val - M, by omega⟩ :=
      Fin.ext (by dsimp; rw [heValLt i hi]; omega)
    have hkEq : (⟨k.val, hk⟩ : Fin N) = ⟨(e k).val - M, by omega⟩ :=
      Fin.ext (by dsimp; rw [heValLt k hk]; omega)
    simp only [hi, hk, hei, hek, ↓reduceDIte]
    rw [hiEq, hkEq]; rfl
  · have hei : ¬ (e i).val < M := by rw [heValLt i hi]; omega
    have hek : (e k).val < M := by rw [heValGe k hk]; omega
    simp [hi, hk, hei, hek]
  · have hei : (e i).val < M := by rw [heValGe i hi]; omega
    have hek : ¬ (e k).val < M := by rw [heValLt k hk]; omega
    simp [hi, hk, hei, hek]
  · have hei : (e i).val < M := by rw [heValGe i hi]; omega
    have hek : (e k).val < M := by rw [heValGe k hk]; omega
    have hiEq : (⟨i.val - N, by omega⟩ : Fin M) = ⟨(e i).val, hei⟩ :=
      Fin.ext (by dsimp; rw [heValGe i hi])
    have hkEq : (⟨k.val - N, by omega⟩ : Fin M) = ⟨(e k).val, hek⟩ :=
      Fin.ext (by dsimp; rw [heValGe k hk])
    simp only [hi, hk, hei, hek, ↓reduceDIte]
    rw [hiEq, hkEq]

theorem HasCouplerPhaseDecomposition.one_diagBlock {N M : ℕ} {B : Matrix (Fin M) (Fin M) ℂ}
    (hB : HasCouplerPhaseDecomposition B) :
    HasCouplerPhaseDecomposition (diagBlock (1 : Matrix (Fin N) (Fin N) ℂ) B) := by
  rw [one_diagBlock_eq_perm_conj B]
  refine ((hB.diagBlock_one.castDim (Nat.add_comm M N)).perm_mul
    (isPermutationMatrix_permMatrix _)).mul_perm
    (isPermutationMatrix_transpose (isPermutationMatrix_permMatrix _))

/-- Closure of `HasCouplerPhaseDecomposition` under block-diagonal direct sum `diagBlock`. -/
theorem HasCouplerPhaseDecomposition.of_diagBlock {N M : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    {B : Matrix (Fin M) (Fin M) ℂ} (hA : HasCouplerPhaseDecomposition A)
    (hB : HasCouplerPhaseDecomposition B) : HasCouplerPhaseDecomposition (diagBlock A B) := by
  have hEq : diagBlock A B =
      diagBlock A (1 : Matrix (Fin M) (Fin M) ℂ) * diagBlock (1 : Matrix (Fin N) (Fin N) ℂ) B := by
    rw [diagBlock_mul, Matrix.mul_one, Matrix.one_mul]
  rw [hEq]; exact hA.diagBlock_one.mul hB.one_diagBlock

/-- Unitarity ($\bar{\mathbf{S}}^H \bar{\mathbf{S}} = \mathbf{I}_N$) of every transmission
matrix admitting `HasCouplerPhaseDecomposition`. -/
theorem HasCouplerPhaseDecomposition.conjTranspose_mul {N : ℕ} {Sbar : Matrix (Fin N) (Fin N) ℂ}
    (h : HasCouplerPhaseDecomposition Sbar) : Sbarᴴ * Sbar = 1 := by
  rcases h with ⟨L, P, D, hP, hD, rfl⟩
  induction L with
  | zero => exact isPermutationMatrix_conjTranspose_mul (hP 0 (le_refl 0))
  | succ m ih =>
    rw [alternatingLayerProd_succ]
    exact conjTranspose_mul_three (isPermutationMatrix_conjTranspose_mul (hP (m + 1) (le_refl _)))
      (hD (m + 1) (by omega) (le_refl _)).conjTranspose_mul
      (ih (fun ℓ hℓ ↦ hP ℓ (by omega)) (fun ℓ h1 h2 ↦ hD ℓ h1 (by omega)))

/-- Unitarity ($\bar{\mathbf{S}} \bar{\mathbf{S}}^H = \mathbf{I}_N$) of every transmission
matrix admitting `HasCouplerPhaseDecomposition`. -/
theorem HasCouplerPhaseDecomposition.mul_conjTranspose {N : ℕ} {Sbar : Matrix (Fin N) (Fin N) ℂ}
    (h : HasCouplerPhaseDecomposition Sbar) : Sbar * Sbarᴴ = 1 := by
  rcases h with ⟨L, P, D, hP, hD, rfl⟩
  induction L with
  | zero => exact isPermutationMatrix_mul_conjTranspose (hP 0 (le_refl 0))
  | succ m ih =>
    rw [alternatingLayerProd_succ]
    exact mul_conjTranspose_three (isPermutationMatrix_mul_conjTranspose (hP (m + 1) (le_refl _)))
      (hD (m + 1) (by omega) (le_refl _)).mul_conjTranspose
      (ih (fun ℓ hℓ ↦ hP ℓ (by omega)) (fun ℓ h1 h2 ↦ hD ℓ h1 (by omega)))

/-- Every matrix admitting `HasCouplerPhaseDecomposition` lies in `Matrix.unitaryGroup`. -/
theorem HasCouplerPhaseDecomposition.mem_unitaryGroup {N : ℕ} {Sbar : Matrix (Fin N) (Fin N) ℂ}
    (h : HasCouplerPhaseDecomposition Sbar) : Sbar ∈ Matrix.unitaryGroup (Fin N) ℂ :=
  Matrix.mem_unitaryGroup_iff.mpr h.mul_conjTranspose

/-! ### Theorem 1: Necessary and Sufficient Characterization -/

theorem IsImplementableNetwork.matchedReciprocal_of_isPermutationMatrix {N : ℕ}
    {P : Matrix (Fin N) (Fin N) ℂ} (hP : Matrix.IsPermutationMatrix P) :
    IsImplementableNetwork (matchedReciprocalScattering P) :=
  IsImplementableNetwork.permNetwork P hP

theorem IsImplementableNetwork.matchedReciprocal_mul {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℂ}
    (hA : IsImplementableNetwork (matchedReciprocalScattering A))
    (hB : IsImplementableNetwork (matchedReciprocalScattering B)) :
    IsImplementableNetwork (matchedReciprocalScattering (A * B)) := by
  rw [← seriesScattering_matchedReciprocalScattering B A]
  exact IsImplementableNetwork.series hB hA

theorem IsImplementableNetwork.matchedReciprocal_diagBlock {N M : ℕ}
    {A : Matrix (Fin N) (Fin N) ℂ} {B : Matrix (Fin M) (Fin M) ℂ}
    (hA : IsImplementableNetwork (matchedReciprocalScattering A))
    (hB : IsImplementableNetwork (matchedReciprocalScattering B)) :
    IsImplementableNetwork (matchedReciprocalScattering (diagBlock A B)) := by
  rw [← parallelScattering_matchedReciprocalScattering A B]
  exact IsImplementableNetwork.parallel hA hB

theorem IsImplementableNetwork.matchedReciprocal_castDim {K N : ℕ} (h : K = N)
    {A : Matrix (Fin K) (Fin K) ℂ}
    (hA : IsImplementableNetwork (matchedReciprocalScattering A)) :
    IsImplementableNetwork (matchedReciprocalScattering (castDim h A)) := by subst h; exact hA

theorem IsImplementableNetwork.matchedReciprocal_fin_zero (A : Matrix (Fin 0) (Fin 0) ℂ) :
    IsImplementableNetwork (matchedReciprocalScattering A) := by
  rw [Subsingleton.elim A 1]
  exact IsImplementableNetwork.matchedReciprocal_of_isPermutationMatrix isPermutationMatrix_one

theorem IsImplementableNetwork.matchedReciprocal_phaseShifterTransmission (θ : ℝ) :
    IsImplementableNetwork (matchedReciprocalScattering (phaseShifterTransmission θ)) := by
  have hEq : phaseShifterTransmission θ = phaseShifterTransmission (angleModTwoPi θ) := by
    ext; simp [exp_I_mul_angleModTwoPi]
  rw [hEq, ← phaseShifterScattering_eq_matchedReciprocal]
  exact IsImplementableNetwork.phaseShifter (angleModTwoPi θ) (angleModTwoPi_mem_Ico θ)

theorem IsImplementableNetwork.matchedReciprocal_couplerPhaseBlock (θ₁₁ θ₁₂ θ₂₁ : ℝ) :
    IsImplementableNetwork (matchedReciprocalScattering (couplerPhaseBlock θ₁₁ θ₁₂ θ₂₁)) := by
  rw [← couplerPhaseBlock_synthesis]
  refine IsImplementableNetwork.matchedReciprocal_mul
    (IsImplementableNetwork.matchedReciprocal_mul ?_ IsImplementableNetwork.hybridCoupler)
    (IsImplementableNetwork.matchedReciprocal_diagBlock
      (IsImplementableNetwork.matchedReciprocal_phaseShifterTransmission _)
      (IsImplementableNetwork.matchedReciprocal_phaseShifterTransmission _))
  refine IsImplementableNetwork.matchedReciprocal_diagBlock
    (IsImplementableNetwork.matchedReciprocal_phaseShifterTransmission _) ?_
  rw [← interconnectionScattering_eq_matchedReciprocal]; exact .interconnection

private theorem blockDiagTwo_succ (C : ℕ) (B : Fin (C + 1) → Matrix (Fin 2) (Fin 2) ℂ) :
    blockDiagTwo (C + 1) B =
      castDim (by omega : 2 * C + 2 = 2 * (C + 1))
        (diagBlock (blockDiagTwo C (fun c ↦ B c.castSucc)) (B (Fin.last C))) := by
  ext i k; simp only [blockDiagTwo_apply, castDim_apply, diagBlock_apply, Fin.val_cast]
  by_cases hi : i.val < 2 * C <;> by_cases hk : k.val < 2 * C
  · simp only [hi, hk, ↓reduceDIte]; rfl
  · have hne : i.val / 2 ≠ k.val / 2 := by omega
    simp [hi, hk, hne]
  · have hne : i.val / 2 ≠ k.val / 2 := by omega
    simp [hi, hk, hne]
  · have hid : i.val / 2 = C := by omega
    have hkd : k.val / 2 = C := by omega
    have him : (⟨i.val % 2, by omega⟩ : Fin 2) = ⟨i.val - 2 * C, by omega⟩ := by
      ext; dsimp; omega
    have hkm : (⟨k.val % 2, by omega⟩ : Fin 2) = ⟨k.val - 2 * C, by omega⟩ := by
      ext; dsimp; omega
    have hlast : (⟨C, by omega⟩ : Fin (C + 1)) = Fin.last C := rfl
    simp only [hi, hk, hid, hkd, ↓reduceIte, ↓reduceDIte, him, hkm, hlast]

theorem IsImplementableNetwork.matchedReciprocal_blockDiagTwo_couplerPhaseBlock (C : ℕ)
    (θ₁₁ θ₁₂ θ₂₁ : Fin C → ℝ) :
    IsImplementableNetwork
      (matchedReciprocalScattering (blockDiagTwo C (fun c ↦ couplerPhaseBlock (θ₁₁ c) (θ₁₂ c)
        (θ₂₁ c)))) := by
  induction C with
  | zero => exact IsImplementableNetwork.matchedReciprocal_fin_zero _
  | succ m ih =>
    rw [blockDiagTwo_succ]
    exact IsImplementableNetwork.matchedReciprocal_castDim _
      (IsImplementableNetwork.matchedReciprocal_diagBlock
        (ih (fun c ↦ θ₁₁ c.castSucc) (fun c ↦ θ₁₂ c.castSucc) (fun c ↦ θ₂₁ c.castSucc))
        (IsImplementableNetwork.matchedReciprocal_couplerPhaseBlock _ _ _))

private theorem phaseShiftDiag_succ (S : ℕ) (θ : Fin (S + 1) → ℝ) :
    phaseShiftDiag (S + 1) θ =
      diagBlock (phaseShiftDiag S (fun s ↦ θ s.castSucc))
        (phaseShifterTransmission (θ (Fin.last S))) := by
  ext i k
  simp only [phaseShiftDiag_apply, diagBlock_apply, phaseShifterTransmission_apply, Fin.ext_iff]
  by_cases hi : i.val < S <;> by_cases hk : k.val < S
  · have hi' : (⟨i.val, hi⟩ : Fin S).castSucc = i := by ext; rfl
    simp only [hi, hk, ↓reduceDIte, hi']
  · have hne : i.val ≠ k.val := by omega
    simp [hi, hk, hne]
  · have hne : i.val ≠ k.val := by omega
    simp [hi, hk, hne]
  · have hiS : i.val = S := by omega
    have hkS : k.val = S := by omega
    have hlast : i = Fin.last S := Fin.ext hiS; simp [hlast, hkS]

theorem IsImplementableNetwork.matchedReciprocal_phaseShiftDiag (S : ℕ) (θ : Fin S → ℝ) :
    IsImplementableNetwork (matchedReciprocalScattering (phaseShiftDiag S θ)) := by
  induction S with
  | zero => exact IsImplementableNetwork.matchedReciprocal_fin_zero _
  | succ m ih =>
    rw [phaseShiftDiag_succ]
    exact IsImplementableNetwork.matchedReciprocal_diagBlock (ih (fun s ↦ θ s.castSucc))
      (IsImplementableNetwork.matchedReciprocal_phaseShifterTransmission _)

theorem IsImplementableNetwork.matchedReciprocal_of_isLayerBlockDiag {N : ℕ}
    {D : Matrix (Fin N) (Fin N) ℂ} (hD : IsLayerBlockDiag D) :
    IsImplementableNetwork (matchedReciprocalScattering D) := by
  rcases hD with ⟨C, S, h, θ₁₁, θ₁₂, θ₂₁, θ, _, _, rfl⟩
  rw [layerBlockDiag_def]
  exact IsImplementableNetwork.matchedReciprocal_castDim h
    (IsImplementableNetwork.matchedReciprocal_diagBlock
      (IsImplementableNetwork.matchedReciprocal_blockDiagTwo_couplerPhaseBlock C θ₁₁ θ₁₂ θ₂₁)
      (IsImplementableNetwork.matchedReciprocal_phaseShiftDiag S θ))

/-- Sufficiency direction of the characterization theorem: every matched reciprocal network whose
transmission matrix admits `HasCouplerPhaseDecomposition` is implementable. -/
theorem IsImplementableNetwork.matchedReciprocal_of_hasCouplerPhaseDecomposition {N : ℕ}
    {Sbar : Matrix (Fin N) (Fin N) ℂ} (h : HasCouplerPhaseDecomposition Sbar) :
    IsImplementableNetwork (matchedReciprocalScattering Sbar) := by
  rcases h with ⟨L, P, D, hP, hD, rfl⟩
  induction L with
  | zero =>
    exact IsImplementableNetwork.matchedReciprocal_of_isPermutationMatrix (hP 0 (le_refl 0))
  | succ m ih =>
    rw [alternatingLayerProd_succ]
    exact IsImplementableNetwork.matchedReciprocal_mul
      (IsImplementableNetwork.matchedReciprocal_mul
        (IsImplementableNetwork.matchedReciprocal_of_isPermutationMatrix (hP (m + 1) (le_refl _)))
        (IsImplementableNetwork.matchedReciprocal_of_isLayerBlockDiag
          (hD (m + 1) (by omega) (le_refl _))))
      (ih (fun ℓ hℓ ↦ hP ℓ (by omega)) (fun ℓ h1 h2 ↦ hD ℓ h1 (by omega)))

/-- Necessity direction of the characterization theorem: every implementable network is a matched
reciprocal network whose transmission matrix admits a coupler-phase layered decomposition. -/
theorem IsImplementableNetwork.exists_hasCouplerPhaseDecomposition {N : ℕ}
    {S : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ} (hS : IsImplementableNetwork S) :
    ∃ Sbar : Matrix (Fin N) (Fin N) ℂ,
      S = matchedReciprocalScattering Sbar ∧ HasCouplerPhaseDecomposition Sbar := by
  induction hS with
  | hybridCoupler =>
    refine ⟨hybridCouplerTransmission, rfl, HasCouplerPhaseDecomposition.of_isLayerBlockDiag ?_⟩
    have hEq : hybridCouplerTransmission =
        layerBlockDiag 1 0 rfl (fun _ ↦ Real.pi / 2) (fun _ ↦ 0) (fun _ ↦ 0) Fin.elim0 := by
      ext i k; rw [hybridCouplerTransmission_eq_couplerPhaseBlock]
      fin_cases i <;> fin_cases k <;> simp [layerBlockDiag_def, diagBlock_apply]
    rw [hEq]; exact isLayerBlockDiag_of_layerBlockDiag 1 0 rfl _ _ _ _
  | phaseShifter θ _ =>
    refine ⟨phaseShifterTransmission θ, rfl, HasCouplerPhaseDecomposition.of_isLayerBlockDiag ?_⟩
    have hEq : phaseShifterTransmission θ =
        layerBlockDiag 0 1 rfl Fin.elim0 Fin.elim0 Fin.elim0 (fun _ ↦ θ) := by
      ext i k; fin_cases i; fin_cases k
      simp [layerBlockDiag_def, diagBlock_apply, phaseShiftDiag_apply]
    rw [hEq]; exact isLayerBlockDiag_of_layerBlockDiag 0 1 rfl _ _ _ _
  | interconnection =>
    refine ⟨interconnectionTransmission, interconnectionScattering_eq_matchedReciprocal, ?_⟩
    rw [interconnectionTransmission_def]; exact HasCouplerPhaseDecomposition.one
  | permNetwork P hP =>
    exact ⟨P, rfl, HasCouplerPhaseDecomposition.of_isPermutationMatrix hP⟩
  | series _ _ ihQ ihR =>
    rcases ihQ with ⟨Qbar, rfl, hQbar⟩; rcases ihR with ⟨Rbar, rfl, hRbar⟩
    exact ⟨Rbar * Qbar, seriesScattering_matchedReciprocalScattering Qbar Rbar, hRbar.mul hQbar⟩
  | parallel _ _ ihQ ihR =>
    rcases ihQ with ⟨Qbar, rfl, hQbar⟩; rcases ihR with ⟨Rbar, rfl, hRbar⟩
    exact ⟨diagBlock Qbar Rbar, parallelScattering_matchedReciprocalScattering Qbar Rbar,
      hQbar.of_diagBlock hRbar⟩

/-- Main characterization theorem: a $2N$-port network is implementable with hybrid couplers and
phase shifters if and only if it is matched, reciprocal, and its transmission matrix admits a
layered coupler-phase decomposition. -/
theorem isImplementableNetwork_iff {N : ℕ} (S : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) :
    IsImplementableNetwork S ↔
      ∃ Sbar : Matrix (Fin N) (Fin N) ℂ,
        S = matchedReciprocalScattering Sbar ∧ HasCouplerPhaseDecomposition Sbar := by
  refine ⟨IsImplementableNetwork.exists_hasCouplerPhaseDecomposition, ?_⟩
  rintro ⟨Sbar, rfl, hSbar⟩
  exact IsImplementableNetwork.matchedReciprocal_of_hasCouplerPhaseDecomposition hSbar

/-- Characterization of implementable matched reciprocal $2N$-port networks by
`HasCouplerPhaseDecomposition`. -/
theorem isImplementableNetwork_matchedReciprocal_iff {N : ℕ} (Sbar : Matrix (Fin N) (Fin N) ℂ) :
    IsImplementableNetwork (matchedReciprocalScattering Sbar) ↔
      HasCouplerPhaseDecomposition Sbar := by
  rw [isImplementableNetwork_iff]; constructor
  · rintro ⟨Sbar', hEq, hDecomp⟩
    have hSbar : Sbar = Sbar' := by have := congr_arg transmissionMatrix hEq; simpa using this
    rwa [hSbar]
  · intro h; exact ⟨Sbar, rfl, h⟩

/-- Every implementable $2N$-port scattering matrix is symmetric (reciprocal). -/
theorem IsImplementableNetwork.transpose_eq {N : ℕ}
    {S : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ} (hS : IsImplementableNetwork S) : Sᵀ = S := by
  rcases hS.exists_hasCouplerPhaseDecomposition with ⟨Sbar, rfl, _⟩
  exact matchedReciprocalScattering_transpose Sbar

/-- Every implementable scattering matrix satisfies $\mathbf{S}^H \mathbf{S} = \mathbf{I}$. -/
theorem IsImplementableNetwork.conjTranspose_mul {N : ℕ}
    {S : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ} (hS : IsImplementableNetwork S) :
    Sᴴ * S = 1 := by
  rcases hS.exists_hasCouplerPhaseDecomposition with ⟨Sbar, rfl, hSbar⟩
  exact matchedReciprocalScattering_conjTranspose_mul hSbar.conjTranspose_mul
    hSbar.mul_conjTranspose

/-- Every implementable scattering matrix satisfies $\mathbf{S} \mathbf{S}^H = \mathbf{I}$. -/
theorem IsImplementableNetwork.mul_conjTranspose {N : ℕ}
    {S : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ} (hS : IsImplementableNetwork S) :
    S * Sᴴ = 1 := by
  rcases hS.exists_hasCouplerPhaseDecomposition with ⟨Sbar, rfl, hSbar⟩
  exact matchedReciprocalScattering_mul_conjTranspose hSbar.conjTranspose_mul
    hSbar.mul_conjTranspose

/-- Every implementable $2N$-port scattering matrix belongs to `Matrix.unitaryGroup`. -/
theorem IsImplementableNetwork.mem_unitaryGroup {N : ℕ}
    {S : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ} (hS : IsImplementableNetwork S) :
    S ∈ Matrix.unitaryGroup (Fin N ⊕ Fin N) ℂ :=
  Matrix.mem_unitaryGroup_iff.mpr hS.mul_conjTranspose

/-- Concrete intended-domain non-vacuity check: a coupled $8$-port ($N = 4$) network with cyclic
permutation `examplePermMatrix4` and a nontrivial coupler-phase block is implementable, unitary,
and distinct from the identity. -/
theorem nondegenerate_eightPort_implementable :
    let D := layerBlockDiag 1 2 rfl (fun _ ↦ Real.pi / 4) (fun _ ↦ Real.pi / 3)
      (fun _ ↦ Real.pi / 6) ![Real.pi / 2, Real.pi];
    let Sbar := examplePermMatrix4 * D;
    IsImplementableNetwork (matchedReciprocalScattering Sbar) ∧
      matchedReciprocalScattering Sbar ∈ Matrix.unitaryGroup (Fin 4 ⊕ Fin 4) ℂ ∧
      Sbar ≠ 1 := by
  intro D Sbar
  have hD : IsLayerBlockDiag D := isLayerBlockDiag_of_layerBlockDiag 1 2 rfl _ _ _ _
  have hDec : HasCouplerPhaseDecomposition Sbar :=
    (HasCouplerPhaseDecomposition.of_isLayerBlockDiag hD).perm_mul
      isPermutationMatrix_examplePermMatrix4
  have hImpl : IsImplementableNetwork (matchedReciprocalScattering Sbar) :=
    (isImplementableNetwork_matchedReciprocal_iff Sbar).mpr hDec
  refine ⟨hImpl, hImpl.mem_unitaryGroup, ?_⟩
  intro hEq
  have h00 := congr_fun (congr_fun hEq 0) 0
  have hD30 : D 3 0 = 0 := by
    simp [D, layerBlockDiag_def, diagBlock_apply]
  have hS00 : Sbar 0 0 = 0 := by
    change (examplePermMatrix4 * D) 0 0 = 0
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    simp [examplePermMatrix4_def, hD30]
  rw [hS00, Matrix.one_apply_eq] at h00
  exact zero_ne_one h00

end Papers.arxiv_2603_24604
