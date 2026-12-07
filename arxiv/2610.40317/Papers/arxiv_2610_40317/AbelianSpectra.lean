module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamed Ghaemi-Dizicheh, Shahram Dehdashti,
   Janis Nötzel, "Transport in spinful non-Hermitian gauge lattices", arXiv:2610.40317 (v2),
   https://arxiv.org/abs/2610.40317. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Trace.UnimodularTrace.ChebyshevPower
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Papers.arxiv_2610_40317.SpinfulAlgebra
public import Papers.arxiv_2610_40317.SpinfulModel

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Abelian Limit: Exact PBC and OBC Spectra and Bipolar NHSE

This module formalizes Section III.A.1 (*Abelian limit: exact PBC and OBC spectra*) of
Ghaemi-Dizicheh, Dehdashti, and Nötzel, *Transport in spinful non-Hermitian gauge lattices*
(`arXiv:2610.40317v2`, `V3.tex` lines 1062–1462), using standard
Lean axioms.

## Main definitions and results

* `spinSign`, `spinBasisVec`, `spinDiagUnitary`, `spinSectorVal`: Pauli-axis spin eigenbasis
  `σ_μ |s⟩ = s |s⟩`, unitary diagonalizer `spinDiagUnitary μ ∈ U(2)`, and onsite diagonalization
  `spinDiagUnitary_conj_of_commute` when `[V, σ_μ] = 0`.
* `abelianCoeffA`, `abelianCoeffB`, `abelianSectorTransfer`, `spinSectorSwap`,
  `abelianDecouplingUnitary`: decoupling `oneSiteTransfer_abelian_decoupling` (`M_A ≃ M_+ ⊕ M_-`),
  determinant `det_oneSiteTransfer_abelian`, unimodularity `det_oneSiteTransfer_unimodular`,
  spinor decoupling `abelian_spinor_recursion_decouples`, and `abelianSectorTransfer_mulVec_iff`.
* `det_abelianSectorTransfer_sub_smul`, `nonBloch_dispersion_iff_det_eq_zero`,
  `abelianPBCEnergy`, `abelianPBCEnergy_iff_det_eq_zero`: characteristic equation, non-Bloch
  dispersion equivalence, and PBC spectral loops `E_s^PBC(k)`.
* `abelianTransfer_roots_of_discriminant`, `abelianGBZRadius`, `abelianGrowthExponent`,
  `abelianLocalizationExponent`, `norm_eq_abelianGBZRadius_of_equal_modulus`,
  `abelianGBZRadius_mul_eq_one`, `transfer_pow_mulVec_eigenvector`, `bipolar_nhse_fig2_witness`:
  quadratic roots, GBZ radii `r_s`, reciprocal relation `r_+ r_- = 1`, growth/decay exponents,
  and the Fig. 2 unimodular bipolar NHSE witness (`t₁ = t₂ = 1, θ = 0.3i, φ = 1.5`).
* `abelianNormalizedTransfer`, `abelianSectorTransfer_pow_eq_chebyshevU`,
  `abelianSectorTransfer_pow_entries`, `chebyshevU_complex_eval_eq_zero_iff`, `abelianOBCEnergy`,
  `abelianSectorTransfer_obc_iff`, `oneSiteTransfer_abelian_obc_iff`, `abelianOBCEigenstate`,
  `abelianOBCEigenstate_recursion`, `abelianOBCEigenstate_transfer_pow`: Chebyshev-`U` transfer
  power formula, all complex roots of `U_N`, exact finite-chain OBC eigenvalues, and eigenstates.
-/

public section

namespace Papers.arxiv_2610_40317

open Matrix Complex Polynomial
open scoped ComplexConjugate

/-! ### Spin-sector eigenbasis and unitary block diagonalization -/

/-- Spin eigenvalue sign `±1 : ℝ` indexed by `Bool` (`true ↦ 1`, `false ↦ -1`). -/
def spinSign (s : Bool) : ℝ := if s then 1 else -1
/-- Definitional equation for `spinSign`. -/
theorem spinSign_def :
    spinSign = fun s : Bool => if s then (1 : ℝ) else -1 := by unfold spinSign; rfl
@[simp] theorem spinSign_true : spinSign true = 1 := by unfold spinSign; rfl
@[simp] theorem spinSign_false : spinSign false = -1 := by unfold spinSign; rfl

/-- Normalized eigenstate `|s⟩` of `pauliMat μ` with eigenvalue `spinSign s`. -/
noncomputable def spinBasisVec (μ : SpinAxis) (s : Bool) : Fin 2 → ℂ :=
  let r : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  match μ, s with
  | .x, true => ![r, r]   | .x, false => ![r, -r]
  | .y, true => ![r, I * r] | .y, false => ![r, -(I * r)]
  | .z, true => ![1, 0]   | .z, false => ![0, 1]
/-- Definitional equation for `spinBasisVec`. -/
theorem spinBasisVec_def : spinBasisVec = fun (μ : SpinAxis) (s : Bool) =>
    let r : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
    match μ, s with
    | .x, true => ![r, r]   | .x, false => ![r, -r]
    | .y, true => ![r, I * r] | .y, false => ![r, -(I * r)]
    | .z, true => ![1, 0]   | .z, false => ![0, 1] := by unfold spinBasisVec; rfl

/-- Eigenvalue equation `σ_μ |s⟩ = s |s⟩`. -/
theorem pauliMat_mulVec_spinBasisVec (μ : SpinAxis) (s : Bool) :
    pauliMat μ *ᵥ spinBasisVec μ s = ((spinSign s : ℝ) : ℂ) • spinBasisVec μ s := by
  ext i; cases μ
  · rw [pauliMat_x]; cases s <;> fin_cases i <;>
      simp [spinBasisVec, mulVec, dotProduct, Fin.sum_univ_two]
  · rw [pauliMat_y]; cases s <;> fin_cases i <;>
      simp [spinBasisVec, mulVec, dotProduct, Fin.sum_univ_two]
    all_goals ring_nf; simp [I_sq]
  · rw [pauliMat_z]; cases s <;> fin_cases i <;>
      simp [spinBasisVec, mulVec, dotProduct, Fin.sum_univ_two]

/-- Orthonormality `⟨s | t⟩ = δ_{st}` of the spin eigenstates. -/
theorem spinBasisVec_orthonormal (μ : SpinAxis) (s t : Bool) :
    star (spinBasisVec μ s) ⬝ᵥ spinBasisVec μ t = if s = t then 1 else 0 := by
  have h2 : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by
    rw [inv_pow]; congr 1; exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  cases μ <;> cases s <;> cases t <;>
    simp [spinBasisVec, dotProduct, Fin.sum_univ_two, conj_ofReal]
  all_goals ring_nf; simp [I_sq, h2]
  all_goals norm_num

/-- Unitary matrix `U_μ` whose columns are `|+⟩` and `|-⟩`, diagonalizing `σ_μ`. -/
noncomputable def spinDiagUnitary (μ : SpinAxis) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => spinBasisVec μ (decide (j = 0)) i
/-- Definitional equation for `spinDiagUnitary`. -/
theorem spinDiagUnitary_def : spinDiagUnitary = fun μ : SpinAxis =>
    Matrix.of fun i j : Fin 2 => spinBasisVec μ (decide (j = 0)) i := by
  unfold spinDiagUnitary; rfl
@[simp] theorem spinDiagUnitary_apply (μ : SpinAxis) (i j : Fin 2) :
    spinDiagUnitary μ i j = spinBasisVec μ (decide (j = 0)) i := by unfold spinDiagUnitary; rfl

/-- `U_μᴴ U_μ = I₂`. -/
@[simp] theorem spinDiagUnitary_conjTranspose_mul_self (μ : SpinAxis) :
    (spinDiagUnitary μ)ᴴ * spinDiagUnitary μ = 1 := by
  ext i j; have h := spinBasisVec_orthonormal μ (decide (i = 0)) (decide (j = 0))
  change star (spinBasisVec μ (decide (i = 0))) ⬝ᵥ spinBasisVec μ (decide (j = 0)) = _
  rw [h]; fin_cases i <;> fin_cases j <;> simp

/-- `U_μ` belongs to the unitary group `U(2)`. -/
theorem spinDiagUnitary_mem_unitaryGroup (μ : SpinAxis) :
    spinDiagUnitary μ ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose]; exact spinDiagUnitary_conjTranspose_mul_self μ

/-- `U_μ U_μᴴ = I₂`. -/
@[simp] theorem spinDiagUnitary_mul_conjTranspose (μ : SpinAxis) :
    spinDiagUnitary μ * (spinDiagUnitary μ)ᴴ = 1 := by
  have h := spinDiagUnitary_mem_unitaryGroup μ
  rwa [mem_unitaryGroup_iff, star_eq_conjTranspose] at h

/-- `U_μ` diagonalizes `σ_μ`: `U_μᴴ σ_μ U_μ = diag(1, -1)`. -/
theorem spinDiagUnitary_conj_pauliMat (μ : SpinAxis) :
    (spinDiagUnitary μ)ᴴ * pauliMat μ * spinDiagUnitary μ = Matrix.diagonal ![1, -1] := by
  ext i j; rw [Matrix.mul_assoc, Matrix.mul_apply]
  have hcol : ∀ k : Fin 2, (pauliMat μ * spinDiagUnitary μ) k j =
      ((spinSign (decide (j = 0)) : ℝ) : ℂ) * spinBasisVec μ (decide (j = 0)) k := fun k => by
    simpa [Matrix.mul_apply, mulVec, dotProduct] using
      congrFun (pauliMat_mulVec_spinBasisVec μ (decide (j = 0))) k
  simp_rw [conjTranspose_apply, spinDiagUnitary_apply, hcol, ← mul_assoc,
    mul_comm _ ((spinSign (decide (j = 0)) : ℝ) : ℂ), mul_assoc, ← Finset.mul_sum]
  have h := spinBasisVec_orthonormal μ (decide (i = 0)) (decide (j = 0))
  change ((spinSign (decide (j = 0)) : ℝ) : ℂ) *
      (star (spinBasisVec μ (decide (i = 0))) ⬝ᵥ spinBasisVec μ (decide (j = 0))) = _
  rw [h]; fin_cases i <;> fin_cases j <;> simp

/-- `U_μ` diagonalizes `T_μ(θ)`: `U_μᴴ T_μ(θ) U_μ = diag(e^{iθ}, e^{-iθ})`. -/
theorem spinDiagUnitary_conj_gaugeMatrix (μ : SpinAxis) (θ : ℂ) :
    (spinDiagUnitary μ)ᴴ * gaugeMatrix μ θ * spinDiagUnitary μ =
      Matrix.diagonal ![Complex.exp (I * θ), Complex.exp (-I * θ)] := by
  rw [gaugeMatrix_eq_cos_add_sin, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, spinDiagUnitary_conjTranspose_mul_self, Matrix.mul_smul,
    Matrix.smul_mul, spinDiagUnitary_conj_pauliMat]
  have h1 : Complex.exp (I * θ) = Complex.cos θ + I * Complex.sin θ := by
    rw [mul_comm, Complex.exp_mul_I]; ring
  have h2 : Complex.exp (-I * θ) = Complex.cos θ - I * Complex.sin θ := by
    rw [show -I * θ = (-θ) * I by ring, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring
  rw [h1, h2]; ext i j; fin_cases i <;> fin_cases j <;> simp; ring

/-- Spin-sector onsite projection `V_s = ⟨s | V | s⟩`. -/
noncomputable def spinSectorVal (μ : SpinAxis) (V : Matrix (Fin 2) (Fin 2) ℂ) (s : Bool) : ℂ :=
  star (spinBasisVec μ s) ⬝ᵥ (V *ᵥ spinBasisVec μ s)
/-- Definitional equation for `spinSectorVal`. -/
theorem spinSectorVal_def : spinSectorVal = fun (μ : SpinAxis) (V : Matrix (Fin 2) (Fin 2) ℂ)
    (s : Bool) => star (spinBasisVec μ s) ⬝ᵥ (V *ᵥ spinBasisVec μ s) := by
  unfold spinSectorVal; rfl

/-- If `[V, σ_μ] = 0`, then `U_μᴴ V U_μ = diag(V_+, V_-)`. -/
theorem spinDiagUnitary_conj_of_commute {μ : SpinAxis} {V : Matrix (Fin 2) (Fin 2) ℂ}
    (hcomm : Commute V (pauliMat μ)) : (spinDiagUnitary μ)ᴴ * V * spinDiagUnitary μ =
      Matrix.diagonal ![spinSectorVal μ V true, spinSectorVal μ V false] := by
  set U := spinDiagUnitary μ; set W := Uᴴ * V * U
  set D : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, -1]
  have hmul : ∀ A B : Matrix (Fin 2) (Fin 2) ℂ,
      (Uᴴ * A * U) * (Uᴴ * B * U) = Uᴴ * (A * B) * U := fun A B => by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U, spinDiagUnitary_mul_conjTranspose, Matrix.one_mul]
  have hWD : W * D = D * W := by
    dsimp [D]; rw [← spinDiagUnitary_conj_pauliMat μ, hmul, hmul, hcomm.eq]
  have h01 : W 0 1 = 0 := by
    have h : -(W 0 1) = W 0 1 := by
      simpa [D, Matrix.mul_apply, Fin.sum_univ_two] using congr_fun₂ hWD 0 1
    linear_combination -(1 / 2 : ℂ) * h
  have h10 : W 1 0 = 0 := by
    have h : W 1 0 = -(W 1 0) := by
      simpa [D, Matrix.mul_apply, Fin.sum_univ_two] using congr_fun₂ hWD 1 0
    linear_combination (1 / 2 : ℂ) * h
  have hdiag : ∀ i : Fin 2, W i i = spinSectorVal μ V (decide (i = 0)) := fun i => by
    unfold spinSectorVal
    simp only [W, Matrix.mul_assoc, Matrix.mul_apply, conjTranspose_apply, mulVec, dotProduct]; rfl
  ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h10, hdiag]

/-- Forward hopping amplitude `a_s = t₁ exp(i s θ)` in spin sector `s`. -/
noncomputable def abelianCoeffA (t₁ θ : ℂ) (s : Bool) : ℂ :=
  t₁ * Complex.exp (I * ((spinSign s : ℝ) : ℂ) * θ)
/-- Definitional equation for `abelianCoeffA`. -/
theorem abelianCoeffA_def : abelianCoeffA = fun (t₁ θ : ℂ) (s : Bool) =>
    t₁ * Complex.exp (I * ((spinSign s : ℝ) : ℂ) * θ) := by unfold abelianCoeffA; rfl

/-- Backward hopping amplitude `b_s = t₂ exp(i s φ)` in spin sector `s`. -/
noncomputable def abelianCoeffB (t₂ φ : ℂ) (s : Bool) : ℂ :=
  t₂ * Complex.exp (I * ((spinSign s : ℝ) : ℂ) * φ)
/-- Definitional equation for `abelianCoeffB`. -/
theorem abelianCoeffB_def : abelianCoeffB = fun (t₂ φ : ℂ) (s : Bool) =>
    t₂ * Complex.exp (I * ((spinSign s : ℝ) : ℂ) * φ) := by unfold abelianCoeffB; rfl

theorem abelianCoeffA_ne_zero {t₁ : ℂ} (ht₁ : t₁ ≠ 0) (θ : ℂ) (s : Bool) :
    abelianCoeffA t₁ θ s ≠ 0 := mul_ne_zero ht₁ (Complex.exp_ne_zero _)
theorem abelianCoeffB_ne_zero {t₂ : ℂ} (ht₂ : t₂ ≠ 0) (φ : ℂ) (s : Bool) :
    abelianCoeffB t₂ φ s ≠ 0 := mul_ne_zero ht₂ (Complex.exp_ne_zero _)

/-- Product `a_s b_s = t₁ t₂ exp(i s (θ + φ))`. -/
theorem abelianCoeffA_mul_abelianCoeffB (t₁ t₂ θ φ : ℂ) (s : Bool) :
    abelianCoeffA t₁ θ s * abelianCoeffB t₂ φ s =
      t₁ * t₂ * Complex.exp (I * ((spinSign s : ℝ) : ℂ) * (θ + φ)) := by
  unfold abelianCoeffA abelianCoeffB; rw [mul_mul_mul_comm, ← Complex.exp_add]; congr 2; ring

/-- Ratio `b_s / a_s = (t₂ / t₁) exp(i s (φ - θ))`. -/
theorem abelianCoeffB_div_abelianCoeffA (t₁ t₂ θ φ : ℂ) (s : Bool) :
    abelianCoeffB t₂ φ s / abelianCoeffA t₁ θ s =
      (t₂ / t₁) * Complex.exp (I * ((spinSign s : ℝ) : ℂ) * (φ - θ)) := by
  unfold abelianCoeffA abelianCoeffB
  rw [div_eq_mul_inv, mul_inv, mul_mul_mul_comm, ← Complex.exp_neg, ← Complex.exp_add,
    ← div_eq_mul_inv]; congr 2; ring

/-- Spin-resolved `2 × 2` one-site transfer matrix `M_s(E)`. -/
noncomputable def abelianSectorTransfer (E a b V : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![(E - V) / a, -(b / a)], ![1, 0]]
/-- Definitional equation for `abelianSectorTransfer`. -/
theorem abelianSectorTransfer_def : abelianSectorTransfer = fun (E a b V : ℂ) =>
    Matrix.of ![![(E - V) / a, -(b / a)], ![1, 0]] := by unfold abelianSectorTransfer; rfl
@[simp] theorem det_abelianSectorTransfer (E a b V : ℂ) :
    (abelianSectorTransfer E a b V).det = b / a := by
  unfold abelianSectorTransfer; rw [det_fin_two]; simp
@[simp] theorem trace_abelianSectorTransfer (E a b V : ℂ) :
    (abelianSectorTransfer E a b V).trace = (E - V) / a := by
  unfold abelianSectorTransfer; rw [trace_fin_two]; simp

/-- Sector-reordering permutation on `Fin 2 ⊕ Fin 2` grouping `(+)` then `(-)`. -/
def spinSectorSwap : Equiv.Perm (Fin 2 ⊕ Fin 2) where
  toFun | .inl 0 => .inl 0 | .inl 1 => .inr 0 | .inr 0 => .inl 1 | .inr 1 => .inr 1
  invFun | .inl 0 => .inl 0 | .inl 1 => .inr 0 | .inr 0 => .inl 1 | .inr 1 => .inr 1
  left_inv x := by rcases x with i | i <;> fin_cases i <;> rfl
  right_inv x := by rcases x with i | i <;> fin_cases i <;> rfl
/-- Definitional equation for `spinSectorSwap`. -/
theorem spinSectorSwap_def : spinSectorSwap =
    { toFun := fun | .inl 0 => .inl 0 | .inl 1 => .inr 0 | .inr 0 => .inl 1 | .inr 1 => .inr 1
      invFun := fun | .inl 0 => .inl 0 | .inl 1 => .inr 0 | .inr 0 => .inl 1 | .inr 1 => .inr 1
      left_inv := fun x => by rcases x with i | i <;> fin_cases i <;> rfl
      right_inv := fun x => by rcases x with i | i <;> fin_cases i <;> rfl } := by
  unfold spinSectorSwap; rfl

/-- Full `4 × 4` unitary matrix decoupling `oneSiteTransfer` into `M_+ ⊕ M_-`. -/
noncomputable def abelianDecouplingUnitary (μ : SpinAxis) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  Matrix.fromBlocks (spinDiagUnitary μ) 0 0 (spinDiagUnitary μ) * spinSectorSwap.permMatrix ℂ
/-- Definitional equation for `abelianDecouplingUnitary`. -/
theorem abelianDecouplingUnitary_def : abelianDecouplingUnitary = fun μ : SpinAxis =>
    Matrix.fromBlocks (spinDiagUnitary μ) 0 0 (spinDiagUnitary μ) *
      spinSectorSwap.permMatrix ℂ := by unfold abelianDecouplingUnitary; rfl

/-- `abelianDecouplingUnitary μ` is unitary in `U(4)`. -/
theorem abelianDecouplingUnitary_mem_unitaryGroup (μ : SpinAxis) :
    abelianDecouplingUnitary μ ∈ unitaryGroup (Fin 2 ⊕ Fin 2) ℂ := by
  have hblk : Matrix.fromBlocks (spinDiagUnitary μ) 0 0 (spinDiagUnitary μ) ∈
      unitaryGroup (Fin 2 ⊕ Fin 2) ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, fromBlocks_conjTranspose,
      conjTranspose_zero, fromBlocks_multiply]; simp [← fromBlocks_one]
  have hperm : spinSectorSwap.permMatrix ℂ ∈ unitaryGroup (Fin 2 ⊕ Fin 2) ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_permMatrix, ← permMatrix_mul,
      inv_mul_cancel, permMatrix_one]
  exact Submonoid.mul_mem _ hblk hperm

private theorem spinDiagUnitary_conj_hopL_inv (t₁ : ℂ) (μ : SpinAxis) (θ : ℂ) :
    (spinDiagUnitary μ)ᴴ * (hopL t₁ μ θ)⁻¹ * spinDiagUnitary μ =
      Matrix.diagonal ![(abelianCoeffA t₁ θ true)⁻¹, (abelianCoeffA t₁ θ false)⁻¹] := by
  rw [hopL_inv, Matrix.mul_smul, Matrix.smul_mul, spinDiagUnitary_conj_gaugeMatrix]
  ext i j; fin_cases i <;> fin_cases j <;> simp [abelianCoeffA, Complex.exp_neg, mul_comm]

private theorem spinDiagUnitary_conj_hopR (t₂ : ℂ) (μ : SpinAxis) (φ : ℂ) :
    (spinDiagUnitary μ)ᴴ * hopR t₂ μ φ * spinDiagUnitary μ =
      Matrix.diagonal ![abelianCoeffB t₂ φ true, abelianCoeffB t₂ φ false] := by
  rw [hopR_eq, Matrix.mul_smul, Matrix.smul_mul, spinDiagUnitary_conj_gaugeMatrix]
  ext i j; fin_cases i <;> fin_cases j <;> simp [abelianCoeffB]

private theorem spinSectorSwap_inv : spinSectorSwap⁻¹ = spinSectorSwap := by
  ext x; rcases x with i | i <;> fin_cases i <;> rfl

private theorem permMatrix_conj_fromBlocks_diag (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    spinSectorSwap.permMatrix ℂ * Matrix.fromBlocks A 0 0 B * (spinSectorSwap.permMatrix ℂ)ᴴ =
      Matrix.fromBlocks (Matrix.diagonal ![A 0 0, B 0 0]) (Matrix.diagonal ![A 0 1, B 0 1])
        (Matrix.diagonal ![A 1 0, B 1 0]) (Matrix.diagonal ![A 1 1, B 1 1]) := by
  rw [conjTranspose_permMatrix, spinSectorSwap_inv]
  ext (x | x) (y | y) <;> fin_cases x <;> fin_cases y <;>
    simp [Matrix.mul_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
      Equiv.toPEquiv_apply, spinSectorSwap]

private theorem unitary_conj_det {n : Type*} [Fintype n] [DecidableEq n]
    {U M : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) : (Uᴴ * M * U).det = M.det := by
  have hU1 : Uᴴ * U = 1 := by rwa [mem_unitaryGroup_iff', star_eq_conjTranspose] at hU
  have hdetU : Uᴴ.det * U.det = 1 := by rw [← det_mul, hU1, det_one]
  rw [det_mul, det_mul, mul_right_comm, hdetU, one_mul]

/-- Exact block diagonalization `U_Aᴴ M_A U_A = M_+ ⊕ M_-` in the Abelian limit. -/
theorem oneSiteTransfer_abelian_decoupling (E t₁ : ℂ) (μ : SpinAxis) (θ t₂ φ : ℂ)
    {V : Matrix (Fin 2) (Fin 2) ℂ} (hcomm : Commute V (pauliMat μ)) :
    (abelianDecouplingUnitary μ)ᴴ * oneSiteTransfer E t₁ μ θ t₂ μ φ V *
        abelianDecouplingUnitary μ = Matrix.fromBlocks
      (abelianSectorTransfer E (abelianCoeffA t₁ θ true) (abelianCoeffB t₂ φ true)
        (spinSectorVal μ V true)) 0 0
      (abelianSectorTransfer E (abelianCoeffA t₁ θ false) (abelianCoeffB t₂ φ false)
        (spinSectorVal μ V false)) := by
  set U := spinDiagUnitary μ; set U₂ := Matrix.fromBlocks U 0 0 U
  set P := spinSectorSwap.permMatrix ℂ
  have hmul : ∀ A B : Matrix (Fin 2) (Fin 2) ℂ,
      Uᴴ * (A * B) * U = (Uᴴ * A * U) * (Uᴴ * B * U) := fun A B => by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U, spinDiagUnitary_mul_conjTranspose, Matrix.one_mul]
  have hEV : Uᴴ * (E • 1 - V) * U =
      Matrix.diagonal ![E - spinSectorVal μ V true, E - spinSectorVal μ V false] := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      spinDiagUnitary_conjTranspose_mul_self, spinDiagUnitary_conj_of_commute hcomm]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hU₂ : U₂ᴴ * oneSiteTransfer E t₁ μ θ t₂ μ φ V * U₂ = P * Matrix.fromBlocks
      (abelianSectorTransfer E (abelianCoeffA t₁ θ true) (abelianCoeffB t₂ φ true)
        (spinSectorVal μ V true)) 0 0
      (abelianSectorTransfer E (abelianCoeffA t₁ θ false) (abelianCoeffB t₂ φ false)
        (spinSectorVal μ V false)) * Pᴴ := by
    rw [permMatrix_conj_fromBlocks_diag, oneSiteTransfer_eq]
    simp only [U₂, fromBlocks_conjTranspose, conjTranspose_zero, fromBlocks_multiply,
      Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_one, Matrix.mul_neg,
      Matrix.neg_mul]
    rw [hmul, hmul, hEV, spinDiagUnitary_conj_hopL_inv, spinDiagUnitary_conj_hopR,
      spinDiagUnitary_conjTranspose_mul_self]
    congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [abelianSectorTransfer, div_eq_mul_inv, mul_comm]
  have hP1 : Pᴴ * P = 1 := by
    rw [conjTranspose_permMatrix, ← permMatrix_mul, mul_inv_cancel, permMatrix_one]
  rw [abelianDecouplingUnitary, conjTranspose_mul]
  calc (Pᴴ * U₂ᴴ) * oneSiteTransfer E t₁ μ θ t₂ μ φ V * (U₂ * P)
      = Pᴴ * (U₂ᴴ * oneSiteTransfer E t₁ μ θ t₂ μ φ V * U₂) * P := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hU₂]; simp only [Matrix.mul_assoc]
        rw [hP1, Matrix.mul_one, ← Matrix.mul_assoc, hP1, Matrix.one_mul]

/-- Determinant factoring `det M_A = det M_+ * det M_- = (t₂ / t₁)²`. -/
theorem det_oneSiteTransfer_abelian (E t₁ : ℂ) (μ : SpinAxis) (θ t₂ φ : ℂ)
    {V : Matrix (Fin 2) (Fin 2) ℂ} (hcomm : Commute V (pauliMat μ)) :
    (oneSiteTransfer E t₁ μ θ t₂ μ φ V).det =
      (abelianSectorTransfer E (abelianCoeffA t₁ θ true) (abelianCoeffB t₂ φ true)
          (spinSectorVal μ V true)).det *
        (abelianSectorTransfer E (abelianCoeffA t₁ θ false) (abelianCoeffB t₂ φ false)
          (spinSectorVal μ V false)).det ∧
      (oneSiteTransfer E t₁ μ θ t₂ μ φ V).det = (t₂ / t₁) ^ 2 := by
  have hfac := (unitary_conj_det (M := oneSiteTransfer E t₁ μ θ t₂ μ φ V)
    (abelianDecouplingUnitary_mem_unitaryGroup μ)).symm
  rw [oneSiteTransfer_abelian_decoupling E t₁ μ θ t₂ φ hcomm, det_fromBlocks_zero₁₂] at hfac
  exact ⟨hfac, det_oneSiteTransfer E t₁ μ θ t₂ μ φ V⟩

/-- For `t₁ = t₂ ≠ 0`, the full `4 × 4` Abelian transfer matrix is unimodular. -/
theorem det_oneSiteTransfer_unimodular (E : ℂ) {t₁ : ℂ} (ht₁ : t₁ ≠ 0) (μ : SpinAxis) (θ : ℂ)
    (ν : SpinAxis) (φ : ℂ) (V : Matrix (Fin 2) (Fin 2) ℂ) :
    (oneSiteTransfer E t₁ μ θ t₁ ν φ V).det = 1 := by
  rw [det_oneSiteTransfer, div_self ht₁, one_pow]

/-- Spinor tight-binding recursion decouples into two scalar spin-sector recursions. -/
theorem abelian_spinor_recursion_decouples (E t₁ : ℂ) (μ : SpinAxis) (θ t₂ φ : ℂ)
    {V : Matrix (Fin 2) (Fin 2) ℂ} (hcomm : Commute V (pauliMat μ))
    (ψprev ψcurr ψnext : Fin 2 → ℂ) :
    (E • ψcurr = V *ᵥ ψcurr + hopL t₁ μ θ *ᵥ ψnext + hopR t₂ μ φ *ᵥ ψprev) ↔
      ∀ s : Bool, let c := fun ψ : Fin 2 → ℂ => star (spinBasisVec μ s) ⬝ᵥ ψ
        E * c ψcurr = spinSectorVal μ V s * c ψcurr +
          abelianCoeffA t₁ θ s * c ψnext + abelianCoeffB t₂ φ s * c ψprev := by
  set U := spinDiagUnitary μ
  have hinj : ∀ u v : Fin 2 → ℂ, Uᴴ *ᵥ u = Uᴴ *ᵥ v ↔ u = v := fun u v =>
    ⟨fun h => by simpa [U, Matrix.mulVec_mulVec] using congrArg (U *ᵥ ·) h, congrArg (Uᴴ *ᵥ ·)⟩
  have hcomp : ∀ (A : Matrix (Fin 2) (Fin 2) ℂ) (ψ : Fin 2 → ℂ),
      Uᴴ *ᵥ (A *ᵥ ψ) = (Uᴴ * A * U) *ᵥ (Uᴴ *ᵥ ψ) := fun A ψ => by
    calc Uᴴ *ᵥ (A *ᵥ ψ) = (Uᴴ * A) *ᵥ ((U * Uᴴ) *ᵥ ψ) := by
          rw [spinDiagUnitary_mul_conjTranspose, Matrix.one_mulVec, Matrix.mulVec_mulVec]
      _ = _ := by simp only [← Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hL : Uᴴ * hopL t₁ μ θ * U =
      Matrix.diagonal ![abelianCoeffA t₁ θ true, abelianCoeffA t₁ θ false] := by
    rw [hopL_eq, Matrix.mul_smul, Matrix.smul_mul, spinDiagUnitary_conj_gaugeMatrix]
    ext i j; fin_cases i <;> fin_cases j <;> simp [abelianCoeffA]
  have hc : ∀ (ψ : Fin 2 → ℂ) (i : Fin 2),
      (Uᴴ *ᵥ ψ) i = star (spinBasisVec μ (decide (i = 0))) ⬝ᵥ ψ := fun _ _ => rfl
  rw [← hinj (E • ψcurr), Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, hcomp V,
    hcomp (hopL t₁ μ θ), hcomp (hopR t₂ μ φ), spinDiagUnitary_conj_of_commute hcomm, hL,
    spinDiagUnitary_conj_hopR, funext_iff]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec_diagonal]
  refine ⟨fun h s => by cases s <;> [simpa [hc] using h 1; simpa [hc] using h 0],
    fun h i => by fin_cases i <;> [simpa [hc] using h true; simpa [hc] using h false]⟩

/-- Equivalence between the scalar spin-sector recursion and `abelianSectorTransfer`. -/
theorem abelianSectorTransfer_mulVec_iff (E : ℂ) {a : ℂ} (ha : a ≠ 0) (b V : ℂ)
    (ψprev ψcurr ψnext : ℂ) : E * ψcurr = V * ψcurr + a * ψnext + b * ψprev ↔
      ![ψnext, ψcurr] = abelianSectorTransfer E a b V *ᵥ ![ψcurr, ψprev] := by
  unfold abelianSectorTransfer; constructor
  · intro h; ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
    field_simp [ha]; linear_combination -h
  · intro h
    have h0 : ψnext = (E - V) / a * ψcurr + -(b / a) * ψprev := by
      simpa [mulVec, dotProduct, Fin.sum_univ_two] using congrFun h 0
    have h0' := congrArg (a * ·) h0; field_simp [ha] at h0'; linear_combination -h0'

/-! ### Characteristic equation, non-Bloch dispersion, PBC, and GBZ -/

/-- Characteristic polynomial `det(M_s(E) - β I₂) = β² - ((E - V_s) / a_s) β + b_s / a_s`. -/
theorem det_abelianSectorTransfer_sub_smul (E a b V β : ℂ) :
    (abelianSectorTransfer E a b V - β • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det =
      β ^ 2 - ((E - V) / a) * β + b / a := by
  unfold abelianSectorTransfer; rw [det_fin_two]; simp; ring

/-- Polynomial form `det(M_s(E) - β I₂) = 0 ↔ a_s β² - (E - V_s) β + b_s = 0` for `a_s ≠ 0`. -/
theorem det_abelianSectorTransfer_sub_smul_eq_zero_iff (E : ℂ) {a : ℂ} (ha : a ≠ 0) (b V β : ℂ) :
    (abelianSectorTransfer E a b V - β • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0 ↔
      a * β ^ 2 - (E - V) * β + b = 0 := by
  rw [det_abelianSectorTransfer_sub_smul,
    show β ^ 2 - (E - V) / a * β + b / a = (a * β ^ 2 - (E - V) * β + b) / a by field_simp [ha],
    div_eq_zero_iff]; simp [ha]

/-- `det(M_s(E) - β I₂) = 0` iff `β` is an eigenvalue of `M_s(E)`. -/
theorem det_abelianSectorTransfer_sub_smul_eq_zero_iff_exists_eigenvector (E a b V β : ℂ) :
    (abelianSectorTransfer E a b V - β • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0 ↔
      ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ abelianSectorTransfer E a b V *ᵥ v = β • v := by
  constructor
  · intro hdet; refine ⟨![β, 1], fun h => by simpa using congrFun h 1, ?_⟩
    rw [det_abelianSectorTransfer_sub_smul] at hdet
    ext i; fin_cases i <;> simp [abelianSectorTransfer, mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination -hdet
  · rintro ⟨v, hv0, hv⟩; rw [det_abelianSectorTransfer_sub_smul]
    have h0 := congrFun hv 0; have h1 := congrFun hv 1
    simp only [abelianSectorTransfer, mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, add_zero, Pi.smul_apply,
      smul_eq_mul] at h0 h1
    have hv1 : v 1 ≠ 0 := fun h => by
      rw [h, mul_zero] at h1; exact hv0 (funext fun i => by fin_cases i <;> simp [h, h1])
    exact (mul_eq_zero.mp (show (β ^ 2 - (E - V) / a * β + b / a) * v 1 = 0 by
      linear_combination ((E - V) / a - β) * h1 - h0)).resolve_right hv1

/-- Equivalence of non-Bloch dispersion `E = V_s + a_s β + b_s β⁻¹` and `det(M_s(E) - β I₂) = 0`. -/
theorem nonBloch_dispersion_iff_det_eq_zero (E : ℂ) {a : ℂ} (ha : a ≠ 0) (b V : ℂ)
    {β : ℂ} (hβ : β ≠ 0) : E = V + a * β + b * β⁻¹ ↔
      (abelianSectorTransfer E a b V - β • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0 := by
  rw [det_abelianSectorTransfer_sub_smul_eq_zero_iff E ha b V β]
  refine ⟨fun hE => by rw [hE]; field_simp [hβ]; ring, fun hpoly => ?_⟩
  have hmul : β * (E - (V + a * β + b * β⁻¹)) = -(a * β ^ 2 - (E - V) * β + b) := by
    field_simp [hβ]; ring
  rw [hpoly, neg_zero, mul_eq_zero] at hmul; exact sub_eq_zero.mp (hmul.resolve_left hβ)

/-- Spin-resolved PBC band energy `E_s^PBC(k) = V_s + t₁ e^{i(k+sθ)} + t₂ e^{-ik+isφ}`. -/
noncomputable def abelianPBCEnergy (V t₁ t₂ θ φ : ℂ) (s : Bool) (k : ℂ) : ℂ :=
  V + t₁ * Complex.exp (I * (k + ((spinSign s : ℝ) : ℂ) * θ)) +
    t₂ * Complex.exp (-I * k + I * ((spinSign s : ℝ) : ℂ) * φ)
/-- Definitional equation for `abelianPBCEnergy`. -/
theorem abelianPBCEnergy_def : abelianPBCEnergy = fun (V t₁ t₂ θ φ : ℂ) (s : Bool) (k : ℂ) =>
    V + t₁ * Complex.exp (I * (k + ((spinSign s : ℝ) : ℂ) * θ)) +
      t₂ * Complex.exp (-I * k + I * ((spinSign s : ℝ) : ℂ) * φ) := by
  unfold abelianPBCEnergy; rfl

/-- Transfer-matrix PBC condition `det(M_s(E) - e^{ik} I₂) = 0 ↔ E = E_s^PBC(k)`. -/
theorem abelianPBCEnergy_iff_det_eq_zero (E V : ℂ) {t₁ : ℂ} (ht₁ : t₁ ≠ 0) (t₂ θ φ : ℂ)
    (s : Bool) (k : ℂ) : (abelianSectorTransfer E (abelianCoeffA t₁ θ s)
      (abelianCoeffB t₂ φ s) V - Complex.exp (I * k) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0 ↔
      E = abelianPBCEnergy V t₁ t₂ θ φ s k := by
  rw [← nonBloch_dispersion_iff_det_eq_zero E (abelianCoeffA_ne_zero ht₁ θ s)
    (abelianCoeffB t₂ φ s) V (Complex.exp_ne_zero _)]
  unfold abelianPBCEnergy abelianCoeffA abelianCoeffB
  rw [← Complex.exp_neg, mul_assoc t₁, ← Complex.exp_add, mul_assoc t₂, ← Complex.exp_add,
    show I * ((spinSign s : ℝ) : ℂ) * θ + I * k = I * (k + ((spinSign s : ℝ) : ℂ) * θ) by ring,
    show I * ((spinSign s : ℝ) : ℂ) * φ + -(I * k) =
      -I * k + I * ((spinSign s : ℝ) : ℂ) * φ by ring]

/-- Quantized PBC Bloch factor `β = exp(i 2π m / N)` satisfies `β^N = 1`. -/
theorem abelianPBC_bloch_periodic {N : ℕ} (hN : N ≠ 0) (m n : ℕ) :
    let β := Complex.exp (I * (2 * Real.pi * (m : ℂ) / (N : ℂ)))
    β ^ N = 1 ∧ β ^ (n + N) = β ^ n := by
  intro β; have hpow : β ^ N = 1 := by
    dsimp [β]; rw [← Complex.exp_nat_mul]; have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    rw [show (N : ℂ) * (I * (2 * Real.pi * (m : ℂ) / (N : ℂ))) =
        (m : ℂ) * (2 * Real.pi * I) by field_simp [hN0]]
    exact Complex.exp_nat_mul_two_pi_mul_I m
  exact ⟨hpow, by rw [pow_add, hpow, mul_one]⟩

/-- Full `4 × 4` Abelian characteristic polynomial splits across the two spin sectors. -/
theorem det_oneSiteTransfer_sub_smul_abelian (E t₁ : ℂ) (μ : SpinAxis) (θ t₂ φ β : ℂ)
    {V : Matrix (Fin 2) (Fin 2) ℂ} (hcomm : Commute V (pauliMat μ)) :
    (oneSiteTransfer E t₁ μ θ t₂ μ φ V -
        β • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)).det =
      (abelianSectorTransfer E (abelianCoeffA t₁ θ true) (abelianCoeffB t₂ φ true)
          (spinSectorVal μ V true) - β • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det *
        (abelianSectorTransfer E (abelianCoeffA t₁ θ false) (abelianCoeffB t₂ φ false)
          (spinSectorVal μ V false) - β • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det := by
  set U := abelianDecouplingUnitary μ; have hU := abelianDecouplingUnitary_mem_unitaryGroup μ
  have hU1 : Uᴴ * U = 1 := by rwa [mem_unitaryGroup_iff', star_eq_conjTranspose] at hU
  have hdet := (unitary_conj_det (M := oneSiteTransfer E t₁ μ θ t₂ μ φ V - β • 1) hU).symm
  have hconj : Uᴴ * (oneSiteTransfer E t₁ μ θ t₂ μ φ V - β • 1) * U = Matrix.fromBlocks
      (abelianSectorTransfer E (abelianCoeffA t₁ θ true) (abelianCoeffB t₂ φ true)
        (spinSectorVal μ V true) - β • 1) 0 0
      (abelianSectorTransfer E (abelianCoeffA t₁ θ false) (abelianCoeffB t₂ φ false)
        (spinSectorVal μ V false) - β • 1) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU1,
      oneSiteTransfer_abelian_decoupling E t₁ μ θ t₂ φ hcomm, ← fromBlocks_one, fromBlocks_smul,
      smul_zero, sub_eq_add_neg, fromBlocks_neg, neg_zero, fromBlocks_add, add_zero]
    simp_rw [← sub_eq_add_neg]
  rw [hconj, det_fromBlocks_zero₁₂] at hdet; exact hdet

/-- Quadratic root factorization and Vieta identities `β_+ + β_- = (E - V)/a`, `β_+ β_- = b/a`. -/
theorem abelianTransfer_roots_of_discriminant (E : ℂ) {a : ℂ} (ha : a ≠ 0) (b V Δ : ℂ)
    (hΔ : Δ ^ 2 = (E - V) ^ 2 - 4 * a * b) :
    let β₁ := ((E - V) + Δ) / (2 * a); let β₂ := ((E - V) - Δ) / (2 * a)
    (∀ β : ℂ, (abelianSectorTransfer E a b V - β • 1).det = (β - β₁) * (β - β₂)) ∧
      (abelianSectorTransfer E a b V - β₁ • 1).det = 0 ∧
      (abelianSectorTransfer E a b V - β₂ • 1).det = 0 ∧
      β₁ + β₂ = (E - V) / a ∧ β₁ * β₂ = b / a := by
  intro β₁ β₂
  have hsum : β₁ + β₂ = (E - V) / a := by dsimp [β₁, β₂]; field_simp [ha]; ring
  have hprod : β₁ * β₂ = b / a := by
    have h1 : ((E - V) + Δ) * ((E - V) - Δ) = 4 * a * b := by linear_combination -hΔ
    calc β₁ * β₂ = ((E - V + Δ) * (E - V - Δ)) / (4 * a ^ 2) := by dsimp [β₁, β₂]; ring
      _ = (4 * a * b) / (4 * a ^ 2) := by rw [h1]
      _ = b / a := by field_simp [ha]
  have hfac : ∀ β : ℂ, (abelianSectorTransfer E a b V - β • 1).det = (β - β₁) * (β - β₂) :=
    fun β => by rw [det_abelianSectorTransfer_sub_smul, ← hsum, ← hprod]; ring
  exact ⟨hfac, by rw [hfac, sub_self, zero_mul], by rw [hfac, sub_self, mul_zero], hsum, hprod⟩

/-- Spin-resolved GBZ circle radius `r_s = √‖t₂ / t₁‖ exp((s / 2)(Im θ - Im φ))`. -/
noncomputable def abelianGBZRadius (t₁ t₂ θ φ : ℂ) (s : Bool) : ℝ :=
  Real.sqrt ‖t₂ / t₁‖ * Real.exp ((spinSign s / 2) * (θ.im - φ.im))
/-- Definitional equation for `abelianGBZRadius`. -/
theorem abelianGBZRadius_def : abelianGBZRadius = fun (t₁ t₂ θ φ : ℂ) (s : Bool) =>
    Real.sqrt ‖t₂ / t₁‖ * Real.exp ((spinSign s / 2) * (θ.im - φ.im)) := by
  unfold abelianGBZRadius; rfl

/-- Identification `r_s = √‖b_s / a_s‖`. -/
theorem abelianGBZRadius_eq_sqrt_norm_div (t₁ t₂ θ φ : ℂ) (s : Bool) :
    abelianGBZRadius t₁ t₂ θ φ s = Real.sqrt ‖abelianCoeffB t₂ φ s / abelianCoeffA t₁ θ s‖ := by
  unfold abelianGBZRadius
  rw [abelianCoeffB_div_abelianCoeffA, norm_mul, Complex.norm_exp,
    show (I * ((spinSign s : ℝ) : ℂ) * (φ - θ)).re = spinSign s * (θ.im - φ.im) by
      simp [mul_assoc, Complex.mul_re, Complex.mul_im]; ring,
    Real.sqrt_mul (norm_nonneg _), ← Real.exp_half]; congr 2; ring

/-- Equal-modulus GBZ condition `|β₁| = |β₂|` forces `|β₁| = |β₂| = r_s`. -/
theorem norm_eq_abelianGBZRadius_of_equal_modulus (t₁ t₂ θ φ : ℂ) (s : Bool) {β₁ β₂ : ℂ}
    (hprod : β₁ * β₂ = abelianCoeffB t₂ φ s / abelianCoeffA t₁ θ s) (heq : ‖β₁‖ = ‖β₂‖) :
    ‖β₁‖ = abelianGBZRadius t₁ t₂ θ φ s ∧ ‖β₂‖ = abelianGBZRadius t₁ t₂ θ φ s := by
  have hr : ‖β₁‖ = Real.sqrt ‖abelianCoeffB t₂ φ s / abelianCoeffA t₁ θ s‖ := by
    rw [← Real.sqrt_sq (norm_nonneg _), sq]; nth_rw 2 [heq]; rw [← norm_mul, hprod]
  rw [← abelianGBZRadius_eq_sqrt_norm_div] at hr; exact ⟨hr, heq.symm.trans hr⟩

private theorem abelianGBZRadius_of_norm_eq {t₁ t₂ : ℂ} (ht₁ : t₁ ≠ 0) (hnorm : ‖t₁‖ = ‖t₂‖)
    (θ φ : ℂ) (s : Bool) :
    abelianGBZRadius t₁ t₂ θ φ s = Real.exp ((spinSign s / 2) * (θ.im - φ.im)) := by
  unfold abelianGBZRadius
  rw [norm_div, ← hnorm, div_self (norm_ne_zero_iff.mpr ht₁), Real.sqrt_one, one_mul]

/-- Reciprocal GBZ radii `r_+ r_- = 1` when `‖t₁‖ = ‖t₂‖` and `t₁ ≠ 0`. -/
theorem abelianGBZRadius_mul_eq_one {t₁ t₂ : ℂ} (ht₁ : t₁ ≠ 0) (hnorm : ‖t₁‖ = ‖t₂‖)
    (θ φ : ℂ) : abelianGBZRadius t₁ t₂ θ φ true * abelianGBZRadius t₁ t₂ θ φ false = 1 := by
  rw [abelianGBZRadius_of_norm_eq ht₁ hnorm, abelianGBZRadius_of_norm_eq ht₁ hnorm,
    spinSign_true, spinSign_false, ← Real.exp_add]; ring_nf; exact Real.exp_zero

/-- Bipolar NHSE splitting `r_+ > 1 > r_-` when `‖t₁‖ = ‖t₂‖ ≠ 0` and `Im θ > Im φ`. -/
theorem abelianGBZRadius_bipolar_of_im_gt {t₁ t₂ : ℂ} (ht₁ : t₁ ≠ 0) (hnorm : ‖t₁‖ = ‖t₂‖)
    {θ φ : ℂ} (him : φ.im < θ.im) :
    1 < abelianGBZRadius t₁ t₂ θ φ true ∧ abelianGBZRadius t₁ t₂ θ φ false < 1 := by
  rw [abelianGBZRadius_of_norm_eq ht₁ hnorm, abelianGBZRadius_of_norm_eq ht₁ hnorm,
    spinSign_true, spinSign_false, Real.one_lt_exp_iff, Real.exp_lt_one_iff]
  exact ⟨by linarith, by linarith⟩

/-- Reversed bipolar NHSE splitting `r_+ < 1 < r_-` when `‖t₁‖ = ‖t₂‖ ≠ 0` and `Im θ < Im φ`. -/
theorem abelianGBZRadius_bipolar_of_im_lt {t₁ t₂ : ℂ} (ht₁ : t₁ ≠ 0) (hnorm : ‖t₁‖ = ‖t₂‖)
    {θ φ : ℂ} (him : θ.im < φ.im) :
    abelianGBZRadius t₁ t₂ θ φ true < 1 ∧ 1 < abelianGBZRadius t₁ t₂ θ φ false := by
  rw [abelianGBZRadius_of_norm_eq ht₁ hnorm, abelianGBZRadius_of_norm_eq ht₁ hnorm,
    spinSign_true, spinSign_false, Real.exp_lt_one_iff, Real.one_lt_exp_iff]
  exact ⟨by linarith, by linarith⟩

/-- Spatial growth exponent `γ_s = ln r_s`. -/
noncomputable def abelianGrowthExponent (t₁ t₂ θ φ : ℂ) (s : Bool) : ℝ :=
  Real.log (abelianGBZRadius t₁ t₂ θ φ s)
/-- Definitional equation for `abelianGrowthExponent`. -/
theorem abelianGrowthExponent_def : abelianGrowthExponent = fun (t₁ t₂ θ φ : ℂ) (s : Bool) =>
    Real.log (abelianGBZRadius t₁ t₂ θ φ s) := by unfold abelianGrowthExponent; rfl

/-- Spatial localization exponent `κ_s = -γ_s`. -/
noncomputable def abelianLocalizationExponent (t₁ t₂ θ φ : ℂ) (s : Bool) : ℝ :=
  -abelianGrowthExponent t₁ t₂ θ φ s
/-- Definitional equation for `abelianLocalizationExponent`. -/
theorem abelianLocalizationExponent_def : abelianLocalizationExponent =
    fun (t₁ t₂ θ φ : ℂ) (s : Bool) => -abelianGrowthExponent t₁ t₂ θ φ s := by
  unfold abelianLocalizationExponent; rfl

/-- Explicit exponent formula `γ_s = (1 / 2) ln ‖t₂ / t₁‖ + (s / 2)(Im θ - Im φ)`. -/
theorem abelianGrowthExponent_eq {t₁ t₂ : ℂ} (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0) (θ φ : ℂ) (s : Bool) :
    abelianGrowthExponent t₁ t₂ θ φ s =
      (1 / 2 : ℝ) * Real.log ‖t₂ / t₁‖ + (spinSign s / 2) * (θ.im - φ.im) := by
  have hpos : 0 < ‖t₂ / t₁‖ := norm_pos_iff.mpr (div_ne_zero ht₂ ht₁)
  unfold abelianGrowthExponent abelianGBZRadius
  rw [Real.log_mul (Real.sqrt_pos.mpr hpos).ne' (Real.exp_ne_zero _),
    Real.sqrt_eq_rpow, Real.log_rpow hpos, Real.log_exp]

/-- Eigenmode propagation `M^n Φ = β^n Φ`. -/
theorem transfer_pow_mulVec_eigenvector {m : Type*} [Fintype m] [DecidableEq m]
    (M : Matrix m m ℂ) {Φ : m → ℂ} {β : ℂ} (hΦ : M *ᵥ Φ = β • Φ) (n : ℕ) :
    (M ^ n) *ᵥ Φ = (β ^ n) • Φ := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hΦ, smul_smul, ← pow_succ]

/-- Fig. 2 bipolar NHSE witness: `t₁ = t₂ = 1, θ = (3/10)i, φ = 3/2` gives `det M_A = 1`
yet `r_+ > 1 > r_-` with `r_+ r_- = 1`, `r_+ > 23/20`, and `r_- < 87/100`. -/
theorem bipolar_nhse_fig2_witness (E : ℂ) (μ : SpinAxis) (V : Matrix (Fin 2) (Fin 2) ℂ) :
    let θ : ℂ := (3 / 10 : ℂ) * I; let φ : ℂ := (3 / 2 : ℂ)
    (oneSiteTransfer E 1 μ θ 1 μ φ V).det = 1 ∧
      abelianGBZRadius 1 1 θ φ true = Real.exp (3 / 20) ∧
      abelianGBZRadius 1 1 θ φ false = Real.exp (-(3 / 20)) ∧
      abelianGBZRadius 1 1 θ φ true * abelianGBZRadius 1 1 θ φ false = 1 ∧
      (23 / 20 : ℝ) < abelianGBZRadius 1 1 θ φ true ∧ 1 < abelianGBZRadius 1 1 θ φ true ∧
      0 < abelianGBZRadius 1 1 θ φ false ∧
      abelianGBZRadius 1 1 θ φ false < (87 / 100 : ℝ) ∧
      abelianGBZRadius 1 1 θ φ false < 1 := by
  intro θ φ
  have hrp : abelianGBZRadius 1 1 θ φ true = Real.exp (3 / 20) := by
    unfold abelianGBZRadius; simp [θ, φ]; norm_num
  have hrm : abelianGBZRadius 1 1 θ φ false = Real.exp (-(3 / 20)) := by
    unfold abelianGBZRadius; simp [θ, φ]; norm_num
  have hlb : (23 / 20 : ℝ) < Real.exp (3 / 20) := by
    have h := Real.add_one_lt_exp (by norm_num : (3 / 20 : ℝ) ≠ 0); linarith
  have hub : Real.exp (-(3 / 20)) < (87 / 100 : ℝ) := by
    rw [Real.exp_neg]; have h := (inv_strictAnti₀ (by norm_num : (0 : ℝ) < 23 / 20)) hlb; linarith
  exact ⟨det_oneSiteTransfer_unimodular E one_ne_zero μ θ μ φ V, hrp, hrm,
    abelianGBZRadius_mul_eq_one one_ne_zero rfl θ φ,
    by linarith, by linarith, by rw [hrm]; positivity, by linarith, by linarith⟩

/-! ### Chebyshev transfer-matrix power and exact finite-chain OBC recovery -/

/-- Existence of consistent square-root data `δ, q : ℂ` with `δ² = b / a`, `q = a δ`, `q² = a b`. -/
theorem exists_consistent_sqrt_data {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ δ q : ℂ, δ ≠ 0 ∧ q ≠ 0 ∧ δ ^ 2 = b / a ∧ q = a * δ ∧ q ^ 2 = a * b := by
  let δ : ℂ := Complex.exp (Complex.log (b / a) / 2)
  have hδ2 : δ ^ 2 = b / a := by
    dsimp [δ]; rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log (div_ne_zero hb ha)]
  refine ⟨δ, a * δ, Complex.exp_ne_zero _, mul_ne_zero ha (Complex.exp_ne_zero _), hδ2, rfl, ?_⟩
  rw [mul_pow, hδ2]; field_simp [ha]

/-- Normalized unimodular transfer matrix `M̃_s = δ_s⁻¹ M_s`. -/
noncomputable def abelianNormalizedTransfer (E a b V δ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  δ⁻¹ • abelianSectorTransfer E a b V
/-- Definitional equation for `abelianNormalizedTransfer`. -/
theorem abelianNormalizedTransfer_def : abelianNormalizedTransfer = fun (E a b V δ : ℂ) =>
    δ⁻¹ • abelianSectorTransfer E a b V := by unfold abelianNormalizedTransfer; rfl

/-- `det M̃_s = 1` when `δ² = b / a` and `δ ≠ 0`. -/
theorem det_abelianNormalizedTransfer (E a b V : ℂ) {δ : ℂ} (hδ : δ ≠ 0)
    (hδ_sq : δ ^ 2 = b / a) : (abelianNormalizedTransfer E a b V δ).det = 1 := by
  unfold abelianNormalizedTransfer
  rw [det_smul, Fintype.card_fin, det_abelianSectorTransfer, ← hδ_sq, inv_pow,
    inv_mul_cancel₀ (pow_ne_zero 2 hδ)]

/-- `tr M̃_s = 2 z_s` where `z_s = (E - V_s) / (2 q_s)` and `q_s = a_s δ_s`. -/
theorem trace_abelianNormalizedTransfer (E : ℂ) {a : ℂ} (ha : a ≠ 0) (b V : ℂ)
    {δ q : ℂ} (hδ : δ ≠ 0) (hq : q = a * δ) :
    (abelianNormalizedTransfer E a b V δ).trace = 2 * ((E - V) / (2 * q)) := by
  unfold abelianNormalizedTransfer
  rw [trace_smul, trace_abelianSectorTransfer, smul_eq_mul, hq]; field_simp [ha, hδ]

/-- Bridge identity `S_m(2 z) = U_m(z)` from `Polynomial.Chebyshev.S_comp_two_mul_X`. -/
theorem chebyshevS_eval_two_mul (m : ℤ) (z : ℂ) :
    (Polynomial.Chebyshev.S ℂ m).eval (2 * z) = (Polynomial.Chebyshev.U ℂ m).eval z := by
  simpa [Polynomial.eval_comp] using
    congrArg (Polynomial.eval z) (Polynomial.Chebyshev.S_comp_two_mul_X ℂ m)

/-- Chebyshev-`U` matrix power identity `M_s^N = δ_s^N (U_{N-1}(z_s) M̃_s - U_{N-2}(z_s) I₂)`. -/
theorem abelianSectorTransfer_pow_eq_chebyshevU (E : ℂ) {a : ℂ} (ha : a ≠ 0) (b V : ℂ)
    {δ q : ℂ} (hδ : δ ≠ 0) (hδ_sq : δ ^ 2 = b / a) (hq : q = a * δ) (N : ℕ) :
    let z := (E - V) / (2 * q)
    abelianSectorTransfer E a b V ^ N = δ ^ N •
      ((Polynomial.Chebyshev.U ℂ ((N : ℤ) - 1)).eval z • abelianNormalizedTransfer E a b V δ -
        (Polynomial.Chebyshev.U ℂ ((N : ℤ) - 2)).eval z • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  intro z
  have hM : abelianSectorTransfer E a b V = δ • abelianNormalizedTransfer E a b V δ := by
    unfold abelianNormalizedTransfer; rw [smul_smul, mul_inv_cancel₀ hδ, one_smul]
  have hpow := PaperLib.Matrix.pow_eq_chebyshevS_smul_sub
    (det_abelianNormalizedTransfer E a b V hδ hδ_sq) N
  rw [trace_abelianNormalizedTransfer E ha b V hδ hq, chebyshevS_eval_two_mul,
    chebyshevS_eval_two_mul] at hpow
  conv_lhs => rw [hM, smul_pow, hpow]

/-- Exact Chebyshev-`U` matrix entries of `M_s^N` for every `N : ℕ`. -/
theorem abelianSectorTransfer_pow_entries (E : ℂ) {a : ℂ} (ha : a ≠ 0) (b V : ℂ)
    {δ q : ℂ} (hδ : δ ≠ 0) (hδ_sq : δ ^ 2 = b / a) (hq : q = a * δ) (N : ℕ) :
    let z := (E - V) / (2 * q)
    abelianSectorTransfer E a b V ^ N = δ ^ N • Matrix.of
      ![![(Polynomial.Chebyshev.U ℂ (N : ℤ)).eval z,
          -δ * (Polynomial.Chebyshev.U ℂ ((N : ℤ) - 1)).eval z],
        ![δ⁻¹ * (Polynomial.Chebyshev.U ℂ ((N : ℤ) - 1)).eval z,
          -(Polynomial.Chebyshev.U ℂ ((N : ℤ) - 2)).eval z]] := by
  intro z; rw [abelianSectorTransfer_pow_eq_chebyshevU E ha b V hδ hδ_sq hq N]; congr 1
  have hrec : (Polynomial.Chebyshev.U ℂ (N : ℤ)).eval z =
      2 * z * (Polynomial.Chebyshev.U ℂ ((N : ℤ) - 1)).eval z -
        (Polynomial.Chebyshev.U ℂ ((N : ℤ) - 2)).eval z := by
    simpa using congrArg (Polynomial.eval z) (Polynomial.Chebyshev.U_eq ℂ (N : ℤ))
  have h00 : abelianNormalizedTransfer E a b V δ 0 0 = 2 * z := by
    unfold abelianNormalizedTransfer abelianSectorTransfer; simp [hq, z]; field_simp [ha, hδ]
  have h01 : abelianNormalizedTransfer E a b V δ 0 1 = -δ := by
    unfold abelianNormalizedTransfer abelianSectorTransfer; simp [← hδ_sq]; field_simp [hδ]
  have h10 : abelianNormalizedTransfer E a b V δ 1 0 = δ⁻¹ := by
    unfold abelianNormalizedTransfer abelianSectorTransfer; simp
  have h11 : abelianNormalizedTransfer E a b V δ 1 1 = 0 := by
    unfold abelianNormalizedTransfer abelianSectorTransfer; simp
  ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11, hrec] <;> ring

/-- Finite-chain OBC condition `(M_s^N)₀₀ = 0 ↔ U_N(z_s) = 0`. -/
theorem abelianSectorTransfer_pow_zero_zero_eq_zero_iff (E : ℂ) {a : ℂ} (ha : a ≠ 0) (b V : ℂ)
    {δ q : ℂ} (hδ : δ ≠ 0) (hδ_sq : δ ^ 2 = b / a) (hq : q = a * δ) (N : ℕ) :
    (abelianSectorTransfer E a b V ^ N) 0 0 = 0 ↔
      (Polynomial.Chebyshev.U ℂ (N : ℤ)).eval ((E - V) / (2 * q)) = 0 := by
  rw [abelianSectorTransfer_pow_entries E ha b V hδ hδ_sq hq N]; simp [pow_ne_zero N hδ]

/-- The quantized angles `m π / (N + 1)` for `m ∈ Icc 1 N` have strictly decreasing cosines. -/
theorem cos_quantized_strictAntiOn (N : ℕ) :
    StrictAntiOn (fun m : ℕ => Real.cos ((m : ℝ) * Real.pi / ((N : ℝ) + 1)))
      (Finset.Icc 1 N : Set ℕ) := by
  intro m hm n hn hmn; have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  refine Real.strictAntiOn_cos ⟨by positivity, ?_⟩ ⟨by positivity, ?_⟩
    (div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hmn) Real.pi_pos) hN)
  · have hm' : (m : ℝ) ≤ (N : ℝ) + 1 := by
      exact_mod_cast (Finset.mem_Icc.mp hm).2.trans (Nat.le_succ N)
    exact (div_le_iff₀ hN).mpr (by nlinarith [Real.pi_pos])
  · have hn' : (n : ℝ) ≤ (N : ℝ) + 1 := by
      exact_mod_cast (Finset.mem_Icc.mp hn).2.trans (Nat.le_succ N)
    exact (div_le_iff₀ hN).mpr (by nlinarith [Real.pi_pos])

/-- Classification of all complex zeros of `U_N`:
`(U ℂ N).eval z = 0 ↔ ∃ m ∈ Finset.Icc 1 N, z = Real.cos (m π / (N + 1))`. -/
theorem chebyshevU_complex_eval_eq_zero_iff (N : ℕ) (z : ℂ) :
    (Polynomial.Chebyshev.U ℂ (N : ℤ)).eval z = 0 ↔
      ∃ m ∈ Finset.Icc 1 N, z = (Real.cos ((m : ℝ) * Real.pi / ((N : ℝ) + 1)) : ℂ) := by
  let f : ℕ → ℂ := fun m => (Real.cos ((m : ℝ) * Real.pi / ((N : ℝ) + 1)) : ℂ)
  have hf_root : ∀ m ∈ Finset.Icc 1 N, (Polynomial.Chebyshev.U ℂ (N : ℤ)).eval (f m) = 0 := by
    intro m hm; obtain ⟨hm1, hmN⟩ := Finset.mem_Icc.mp hm
    have hmem : Real.cos (((m - 1 : ℕ) + 1 : ℝ) * Real.pi / ((N : ℝ) + 1)) ∈
        (Polynomial.Chebyshev.U ℝ (N : ℤ)).roots := by
      rw [Polynomial.Chebyshev.roots_U_real N]
      exact Finset.mem_val.mpr (Finset.mem_image.mpr ⟨m - 1, Finset.mem_range.mpr (by omega), rfl⟩)
    have hUreal : (Polynomial.Chebyshev.U ℝ (N : ℤ)).eval
        (Real.cos ((m : ℝ) * Real.pi / ((N : ℝ) + 1))) = 0 := by
      rw [← (by exact_mod_cast Nat.sub_add_cancel hm1 : ((m - 1 : ℕ) + 1 : ℝ) = m)]
      exact Polynomial.isRoot_of_mem_roots hmem
    have hmap := Polynomial.Chebyshev.complex_ofReal_eval_U
      (Real.cos ((m : ℝ) * Real.pi / ((N : ℝ) + 1))) (N : ℤ)
    rw [hUreal, Complex.ofReal_zero] at hmap; exact hmap.symm
  constructor
  · intro hz; have hU_ne : Polynomial.Chebyshev.U ℂ (N : ℤ) ≠ 0 :=
      Polynomial.Chebyshev.U_ne_zero ℂ N (by omega)
    let S : Finset ℂ := (Finset.Icc 1 N).image f
    have hsub : S.val ≤ (Polynomial.Chebyshev.U ℂ (N : ℤ)).roots := by
      rw [Multiset.le_iff_subset S.nodup]
      intro w hw; obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp hw)
      exact (Polynomial.mem_roots hU_ne).mpr (hf_root m hm)
    have hinj : Set.InjOn f (Finset.Icc 1 N : Set ℕ) := fun m hm n hn hmn =>
      (cos_quantized_strictAntiOn N).injOn hm hn (Complex.ofReal_injective hmn)
    have hcard : (Polynomial.Chebyshev.U ℂ (N : ℤ)).roots.card ≤ S.val.card := by
      rw [Finset.card_val, Finset.card_image_of_injOn hinj, Nat.card_Icc,
        show N + 1 - 1 = N by omega]
      exact (Polynomial.card_roots' _).trans
        (le_of_eq (Polynomial.Chebyshev.natDegree_U_natCast ℂ N))
    have hzmem : z ∈ S := by
      rw [← Finset.mem_val, Multiset.eq_of_le_of_card_le hsub hcard]
      exact (Polynomial.mem_roots hU_ne).mpr hz
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hzmem; exact ⟨m, hm, rfl⟩
  · rintro ⟨m, hm, rfl⟩; exact hf_root m hm

/-- Exact finite-chain OBC eigenvalue `E_{m,s}^OBC = V_s + 2 q_s cos(mπ / (N + 1))`. -/
noncomputable def abelianOBCEnergy (V q : ℂ) (N m : ℕ) : ℂ :=
  V + 2 * q * (Real.cos ((m : ℝ) * Real.pi / ((N : ℝ) + 1)) : ℂ)
/-- Definitional equation for `abelianOBCEnergy`. -/
theorem abelianOBCEnergy_def : abelianOBCEnergy = fun (V q : ℂ) (N m : ℕ) =>
    V + 2 * q * (Real.cos ((m : ℝ) * Real.pi / ((N : ℝ) + 1)) : ℂ) := by
  unfold abelianOBCEnergy; rfl

/-- Finite-chain OBC condition recovers exact eigenvalues `E_{m,s}^OBC` (`m ∈ Icc 1 N`). -/
theorem abelianSectorTransfer_obc_iff (E : ℂ) {a : ℂ} (ha : a ≠ 0) (b V : ℂ)
    {δ q : ℂ} (hδ : δ ≠ 0) (hδ_sq : δ ^ 2 = b / a) (hq : q = a * δ) (N : ℕ) :
    (abelianSectorTransfer E a b V ^ N) 0 0 = 0 ↔
      ∃ m ∈ Finset.Icc 1 N, E = abelianOBCEnergy V q N m := by
  have h2q : (2 : ℂ) * q ≠ 0 := mul_ne_zero two_ne_zero (hq ▸ mul_ne_zero ha hδ)
  rw [abelianSectorTransfer_pow_zero_zero_eq_zero_iff E ha b V hδ hδ_sq hq N,
    chebyshevU_complex_eval_eq_zero_iff]
  refine exists_congr fun m => and_congr_right fun _ => ?_
  unfold abelianOBCEnergy; rw [div_eq_iff h2q]
  exact ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩

private theorem conj_pow_of_unitary {n : Type*} [Fintype n] [DecidableEq n]
    {U M : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) (N : ℕ) :
    (Uᴴ * M * U) ^ N = Uᴴ * M ^ N * U := by
  have hU1 : Uᴴ * U = 1 := by rwa [mem_unitaryGroup_iff', star_eq_conjTranspose] at hU
  have hU2 : U * Uᴴ = 1 := by rwa [mem_unitaryGroup_iff, star_eq_conjTranspose] at hU
  induction N with
  | zero => simpa using hU1.symm
  | succ k ih =>
    calc (Uᴴ * M * U) ^ (k + 1) = (Uᴴ * M ^ k * U) * (Uᴴ * M * U) := by rw [pow_succ, ih]
      _ = Uᴴ * M ^ k * (U * Uᴴ) * M * U := by simp only [Matrix.mul_assoc]
      _ = Uᴴ * M ^ (k + 1) * U := by
        rw [hU2, Matrix.mul_one, pow_succ]; simp only [Matrix.mul_assoc]

private theorem fromBlocks_diag_pow (A B : Matrix (Fin 2) (Fin 2) ℂ) (N : ℕ) :
    Matrix.fromBlocks A 0 0 B ^ N = Matrix.fromBlocks (A ^ N) 0 0 (B ^ N) := by
  induction N with
  | zero => simp [← fromBlocks_one]
  | succ k ih => rw [pow_succ, ih, fromBlocks_multiply]; simp [← pow_succ]

/-- Full `4 × 4` Abelian OBC condition `det [M_A^N]₁₁ = 0` splits over the two spin sectors. -/
theorem oneSiteTransfer_abelian_obc_iff (E : ℂ) {t₁ : ℂ} (ht₁ : t₁ ≠ 0) (μ : SpinAxis)
    (θ t₂ φ : ℂ) {V : Matrix (Fin 2) (Fin 2) ℂ} (hcomm : Commute V (pauliMat μ))
    {δp qp δm qm : ℂ} (hδp : δp ≠ 0)
    (hδp_sq : δp ^ 2 = abelianCoeffB t₂ φ true / abelianCoeffA t₁ θ true)
    (hqp : qp = abelianCoeffA t₁ θ true * δp) (hδm : δm ≠ 0)
    (hδm_sq : δm ^ 2 = abelianCoeffB t₂ φ false / abelianCoeffA t₁ θ false)
    (hqm : qm = abelianCoeffA t₁ θ false * δm) (N : ℕ) :
    ((oneSiteTransfer E t₁ μ θ t₂ μ φ V ^ N).toBlocks₁₁).det = 0 ↔
      (∃ m ∈ Finset.Icc 1 N, E = abelianOBCEnergy (spinSectorVal μ V true) qp N m) ∨
        (∃ m ∈ Finset.Icc 1 N, E = abelianOBCEnergy (spinSectorVal μ V false) qm N m) := by
  set U := abelianDecouplingUnitary μ; set M := oneSiteTransfer E t₁ μ θ t₂ μ φ V
  set Mp := abelianSectorTransfer E (abelianCoeffA t₁ θ true) (abelianCoeffB t₂ φ true)
    (spinSectorVal μ V true)
  set Mm := abelianSectorTransfer E (abelianCoeffA t₁ θ false) (abelianCoeffB t₂ φ false)
    (spinSectorVal μ V false)
  have hU := abelianDecouplingUnitary_mem_unitaryGroup μ
  have hU2 : U * Uᴴ = 1 := by rwa [mem_unitaryGroup_iff, star_eq_conjTranspose] at hU
  have htop : (M ^ N).toBlocks₁₁ = spinDiagUnitary μ *
      Matrix.diagonal ![(Mp ^ N) 0 0, (Mm ^ N) 0 0] * (spinDiagUnitary μ)ᴴ := by
    have hpow := conj_pow_of_unitary (M := M) hU N
    rw [oneSiteTransfer_abelian_decoupling E t₁ μ θ t₂ φ hcomm, fromBlocks_diag_pow] at hpow
    have hMpow : M ^ N = Matrix.fromBlocks (spinDiagUnitary μ) 0 0 (spinDiagUnitary μ) *
        (spinSectorSwap.permMatrix ℂ * Matrix.fromBlocks (Mp ^ N) 0 0 (Mm ^ N) *
          (spinSectorSwap.permMatrix ℂ)ᴴ) *
        (Matrix.fromBlocks (spinDiagUnitary μ) 0 0 (spinDiagUnitary μ))ᴴ := by
      calc M ^ N = (U * Uᴴ) * M ^ N * (U * Uᴴ) := by rw [hU2, Matrix.one_mul, Matrix.mul_one]
        _ = U * (Uᴴ * M ^ N * U) * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * Matrix.fromBlocks (Mp ^ N) 0 0 (Mm ^ N) * Uᴴ := by rw [← hpow]
        _ = _ := by simp only [U, abelianDecouplingUnitary, conjTranspose_mul, Matrix.mul_assoc]
    rw [hMpow, permMatrix_conj_fromBlocks_diag, fromBlocks_conjTranspose, conjTranspose_zero,
      fromBlocks_multiply, fromBlocks_multiply]; simp
  have hdetU : (spinDiagUnitary μ).det * ((spinDiagUnitary μ)ᴴ).det = 1 := by
    rw [← det_mul, spinDiagUnitary_mul_conjTranspose, det_one]
  have hdet : (M ^ N).toBlocks₁₁.det = (Mp ^ N) 0 0 * (Mm ^ N) 0 0 := by
    rw [htop, det_mul, det_mul, mul_right_comm, hdetU, one_mul, det_diagonal]
    simp [Fin.prod_univ_two]
  rw [hdet, mul_eq_zero,
    abelianSectorTransfer_obc_iff E (abelianCoeffA_ne_zero ht₁ θ true) _ _ hδp hδp_sq hqp N,
    abelianSectorTransfer_obc_iff E (abelianCoeffA_ne_zero ht₁ θ false) _ _ hδm hδm_sq hqm N]

/-- Direct OBC generalized-Bloch parametrization `β_s^(±)(k) = δ_s e^{±ik}` and dispersion
`E_s^OBC(k) = V_s + 2 q_s cos k`. -/
theorem abelianOBC_bloch_pair_dispersion {a : ℂ} (ha : a ≠ 0) (b V : ℂ)
    {δ q : ℂ} (hδ : δ ≠ 0) (hδ_sq : δ ^ 2 = b / a) (hq : q = a * δ) (k : ℂ) :
    let βp := δ * Complex.exp (I * k); let βm := δ * Complex.exp (-I * k)
    let E := V + 2 * q * Complex.cos k
    E = V + a * βp + b * βp⁻¹ ∧ E = V + a * βm + b * βm⁻¹ ∧ βp * βm = b / a := by
  intro βp βm E
  have hba : b = a * δ ^ 2 := by rw [hδ_sq]; field_simp [ha]
  have hsq : δ ^ 2 * δ⁻¹ = δ := by rw [sq, mul_assoc, mul_inv_cancel₀ hδ, mul_one]
  have hcos : 2 * Complex.cos k = Complex.exp (I * k) + Complex.exp (-I * k) := by
    rw [Complex.cos, show k * I = I * k by ring, show -k * I = -I * k by ring]; ring
  have hexp : (Complex.exp (I * k))⁻¹ = Complex.exp (-I * k) := by
    rw [← Complex.exp_neg]; congr 1; ring
  have hexpm : (Complex.exp (-I * k))⁻¹ = Complex.exp (I * k) := by
    rw [← Complex.exp_neg]; congr 1; ring
  refine ⟨?_, ?_, ?_⟩
  · dsimp [E, βp]; rw [hq, hba, mul_inv, hexp]
    linear_combination (a * δ) * hcos - (a * Complex.exp (-I * k)) * hsq
  · dsimp [E, βm]; rw [hq, hba, mul_inv, hexpm]
    linear_combination (a * δ) * hcos - (a * Complex.exp (I * k)) * hsq
  · dsimp [βp, βm]; rw [mul_mul_mul_comm, ← Complex.exp_add, show I * k + -I * k = 0 by ring,
      Complex.exp_zero, mul_one, ← sq, hδ_sq]

/-- Exact finite-chain OBC spatial profile `ψ_n = δ_s^n sin(mπ n / (N + 1))`. -/
noncomputable def abelianOBCEigenstate (δ : ℂ) (N m n : ℕ) : ℂ :=
  δ ^ n * (Real.sin ((m : ℝ) * Real.pi * (n : ℝ) / ((N : ℝ) + 1)) : ℂ)
/-- Definitional equation for `abelianOBCEigenstate`. -/
theorem abelianOBCEigenstate_def : abelianOBCEigenstate = fun (δ : ℂ) (N m n : ℕ) =>
    δ ^ n * (Real.sin ((m : ℝ) * Real.pi * (n : ℝ) / ((N : ℝ) + 1)) : ℂ) := by
  unfold abelianOBCEigenstate; rfl
/-- Left Dirichlet boundary condition `ψ_0 = 0`. -/
@[simp] theorem abelianOBCEigenstate_zero (δ : ℂ) (N m : ℕ) : abelianOBCEigenstate δ N m 0 = 0 := by
  simp [abelianOBCEigenstate]
/-- Right Dirichlet boundary condition `ψ_{N+1} = 0`. -/
@[simp] theorem abelianOBCEigenstate_succ (δ : ℂ) (N m : ℕ) :
    abelianOBCEigenstate δ N m (N + 1) = 0 := by
  unfold abelianOBCEigenstate; have hN : (N : ℝ) + 1 ≠ 0 := by positivity
  rw [show (m : ℝ) * Real.pi * ((N + 1 : ℕ) : ℝ) / ((N : ℝ) + 1) = (m : ℝ) * Real.pi by
    push_cast; field_simp [hN], Real.sin_nat_mul_pi, Complex.ofReal_zero, mul_zero]

/-- Nontriviality: `ψ_1 ≠ 0` whenever `δ ≠ 0` and `1 ≤ m ≤ N`. -/
theorem abelianOBCEigenstate_one_ne_zero {δ : ℂ} (hδ : δ ≠ 0) {N m : ℕ}
    (hm : m ∈ Finset.Icc 1 N) : abelianOBCEigenstate δ N m 1 ≠ 0 := by
  obtain ⟨hm1, hmN⟩ := Finset.mem_Icc.mp hm
  unfold abelianOBCEigenstate; rw [pow_one, Nat.cast_one, mul_one]
  refine mul_ne_zero hδ (Complex.ofReal_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi ?_ ?_).ne')
  · have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm1; positivity
  · have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hmN' : (m : ℝ) < (N : ℝ) + 1 := by exact_mod_cast Nat.lt_succ_of_le hmN
    exact (div_lt_iff₀ hN).mpr (by nlinarith [Real.pi_pos])

/-- Exact bulk tight-binding recursion for `ψ_n = δ^n sin(mπ n / (N + 1))` at `0 < n`. -/
theorem abelianOBCEigenstate_recursion {a : ℂ} (ha : a ≠ 0) (b V : ℂ) {δ q : ℂ}
    (hδ_sq : δ ^ 2 = b / a) (hq : q = a * δ) (N m : ℕ) {n : ℕ} (hn : 0 < n) :
    abelianOBCEnergy V q N m * abelianOBCEigenstate δ N m n =
      V * abelianOBCEigenstate δ N m n + a * abelianOBCEigenstate δ N m (n + 1) +
        b * abelianOBCEigenstate δ N m (n - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  let θ : ℝ := (m : ℝ) * Real.pi / ((N : ℝ) + 1)
  let s : ℕ → ℝ := fun j => Real.sin ((m : ℝ) * Real.pi * (j : ℝ) / ((N : ℝ) + 1))
  have hsinC : (s (k + 2) : ℂ) + (s k : ℂ) = 2 * (s (k + 1) : ℂ) * (Real.cos θ : ℂ) := by
    exact_mod_cast show s (k + 2) + s k = 2 * s (k + 1) * Real.cos θ by
      dsimp [s]
      rw [show (m : ℝ) * Real.pi * ((k + 2 : ℕ) : ℝ) / ((N : ℝ) + 1) = (k + 1 : ℝ) * θ + θ by
          dsimp [θ]; push_cast; ring,
        show (m : ℝ) * Real.pi * (k : ℝ) / ((N : ℝ) + 1) = (k + 1 : ℝ) * θ - θ by
          dsimp [θ]; ring,
        show (m : ℝ) * Real.pi * ((k + 1 : ℕ) : ℝ) / ((N : ℝ) + 1) = (k + 1 : ℝ) * θ by
          dsimp [θ]; push_cast; ring,
        Real.sin_add, Real.sin_sub]; ring
  have hba : b = a * δ ^ 2 := by rw [hδ_sq]; field_simp [ha]
  have hδp : a * δ ^ (k + 1 + 1) = q * δ ^ (k + 1) := by rw [hq, pow_succ]; ring
  have hδm : b * δ ^ k = q * δ ^ (k + 1) := by rw [hba, hq]; ring
  change (V + 2 * q * (Real.cos θ : ℂ)) * (δ ^ (k + 1) * (s (k + 1) : ℂ)) =
    V * (δ ^ (k + 1) * (s (k + 1) : ℂ)) + a * (δ ^ (k + 1 + 1) * (s (k + 1 + 1) : ℂ)) +
      b * (δ ^ k * (s k : ℂ))
  linear_combination -(q * δ ^ (k + 1)) * hsinC - (s (k + 2) : ℂ) * hδp - (s k : ℂ) * hδm

/-- Transfer-matrix propagation `M_s^n (ψ_1, 0)ᵀ = (ψ_{n+1}, ψ_n)ᵀ` of the OBC eigenstate. -/
theorem abelianOBCEigenstate_transfer_pow {a : ℂ} (ha : a ≠ 0) (b V : ℂ) {δ q : ℂ}
    (hδ_sq : δ ^ 2 = b / a) (hq : q = a * δ) (N m n : ℕ) :
    (abelianSectorTransfer (abelianOBCEnergy V q N m) a b V ^ n) *ᵥ
        ![abelianOBCEigenstate δ N m 1, 0] =
      ![abelianOBCEigenstate δ N m (n + 1), abelianOBCEigenstate δ N m n] := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih]
    have hrec := abelianOBCEigenstate_recursion ha b V hδ_sq hq N m (Nat.succ_pos k)
    rw [Nat.succ_sub_one] at hrec
    exact ((abelianSectorTransfer_mulVec_iff _ ha b V _ _ _).mp hrec).symm

end Papers.arxiv_2610_40317
