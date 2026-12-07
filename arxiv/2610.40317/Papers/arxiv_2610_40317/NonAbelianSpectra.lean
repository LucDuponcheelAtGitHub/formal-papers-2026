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

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Papers.arxiv_2610_40317.SpinfulAlgebra
public import Papers.arxiv_2610_40317.SpinfulModel

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Non-Abelian Spinful Spectra and Transfer-Matrix Reduction

Formalizes Section III.A.2 (*Non-Abelian limit: PBC and OBC spectra from the transfer matrix*) of
Ghaemi-Dizicheh, Dehdashti, and Nötzel (`arXiv:2610.40317v2`), using standard Lean axioms.

## Main definitions and results
* `nonBlochH`, `nonBlochH0`, `nonBlochHVec`, `nonBlochBranch`, `nonBlochPBCBranch`:
  `nonBlochH_onsiteMatrix_eq` (`B + h(β)` Zeeman shift), `det_nonBlochH_sub_scalar`,
  `nonBlochHVec_dot_self`, and PBC bands `det_nonBlochH_pbc_eq_zero_iff`.
* `nonBlochQuartic`, `det_oneSiteTransfer_sub_smul_scalar`: identity
  `det (M(E) - β I₄) = (1 / t₁^2) * P(E, β)` for all `β : ℂ`, `nonBlochQuartic_splits`,
  `nonBlochQuartic_abelian_factorization`, and `oneSiteTransfer_eigenmode_iff`.
* `nonBlochAnsatz`, `nonAbelianBoundaryMatrix`, `det_pow_sub_one_eq_prod_det`,
  `det_pow_toBlocks₁₁_eq_zero_iff`, `transferReconstructedState`, `transferBlockRec`: ring PBC
  `det (M^N - I₄) = 0`, finite OBC `det ((M^N)₁₁) = 0`, reconstruction, and `F_{N+1} = (M^N)₁₁`.
* `orthoMaxTransfer`, `orthoOBCDispersion`, `orthoPBCDispersion`: orthogonal limit (`μ ≠ ν`,
  `θ = φ = π/2`, `t₁, t₂ > 0`), `det_orthoMaxTransfer_sub_smul`, `orthoGBZ_modulus_eq`,
  `det_orthoMaxTransfer_gbz_iff_obcDispersion`, `det_orthoMaxTransfer_pbc_iff_pbcDispersion`.

## Source correspondence
* `eq:nonabelian_commutator`, `eq:Hbeta_new`--`eq:nonabelian_PBC_new`: `hopL_hopR_not_commute`,
  `nonBlochH`, `nonBlochH_mulVec_eq_zero_iff`, `nonBlochH_onsiteMatrix_eq`, `nonBlochPBCBranch`
* `eq:nonabelian_quartic_new`--`eq:nonabelian_OBC_transfer_exact`: `nonBlochQuartic`,
  `nonBlochQuartic_splits`, `nonAbelianBoundaryMatrix`, `oneSiteTransfer_eigenmode_iff`,
  `det_oneSiteTransfer_sub_smul_scalar`, `det_oneSiteTransfer_pow_sub_one_iff`
* `eq:maximal_nonabelian_limit`--`eq:nonabelian_benchmark_boundary_block`: `orthoMaxTransfer`,
  `orthoGBZ_modulus_eq`, `orthoOBCDispersion`, `orthoPBCDispersion`, `benchmark_nonCommute_hop`,
  `transferBlockRec`, `oneSiteTransfer_pow_toBlocks₁₁`

## Formalization notes
None.
-/

public section

namespace Papers.arxiv_2610_40317

open Matrix Complex

/-! ### Non-Bloch Hamiltonian and Pauli-vector decomposition -/

/-- Left and right hopping matrices on distinct axes fail to commute for `t₁ t₂ sin θ sin φ ≠ 0`. -/
theorem hopL_hopR_not_commute {μ ν : SpinAxis} (hμν : μ ≠ ν) {t₁ t₂ θ φ : ℂ} (ht₁ : t₁ ≠ 0)
    (ht₂ : t₂ ≠ 0) (hsin : Complex.sin θ * Complex.sin φ ≠ 0) :
    ¬Commute (hopL t₁ μ θ) (hopR t₂ ν φ) := by
  intro hc
  rw [Commute, SemiconjBy, hopL_eq, hopR_eq, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, smul_smul, mul_comm t₂ t₁] at hc
  exact not_commute_of_ne_axis hμν hsin (smul_right_injective _ (mul_ne_zero ht₁ ht₂) hc)

/-- Non-Bloch Hamiltonian `H(β) = V + t₁ β T_μ(θ) + t₂ β⁻¹ T_ν(φ)` of a uniform spinful chain. -/
noncomputable def nonBlochH (V : Matrix (Fin 2) (Fin 2) ℂ) (t₁ : ℂ) (μ : SpinAxis) (θ t₂ : ℂ)
    (ν : SpinAxis) (φ β : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  V + (t₁ * β) • gaugeMatrix μ θ + (t₂ * β⁻¹) • gaugeMatrix ν φ

/-- Definitional equation for `nonBlochH`. -/
theorem nonBlochH_def : nonBlochH = fun V t₁ μ θ t₂ ν φ β =>
    V + (t₁ * β) • gaugeMatrix μ θ + (t₂ * β⁻¹) • gaugeMatrix ν φ := by unfold nonBlochH; rfl

/-- Unfolding lemma for `nonBlochH`. -/
theorem nonBlochH_eq (V : Matrix (Fin 2) (Fin 2) ℂ) (t₁ : ℂ) (μ : SpinAxis) (θ t₂ : ℂ)
    (ν : SpinAxis) (φ β : ℂ) : nonBlochH V t₁ μ θ t₂ ν φ β =
      V + (t₁ * β) • gaugeMatrix μ θ + (t₂ * β⁻¹) • gaugeMatrix ν φ := by unfold nonBlochH; rfl

/-- Generalized Bloch ansatz `ψ_n = β^n u` solves the bulk recursion iff `(H(β) - E I₂) u = 0`. -/
theorem nonBlochH_mulVec_eq_zero_iff (E : ℂ) (V : Matrix (Fin 2) (Fin 2) ℂ) (t₁ : ℂ)
    (μ : SpinAxis) (θ t₂ : ℂ) (ν : SpinAxis) (φ : ℂ) {β : ℂ} (hβ : β ≠ 0)
    (u : Fin 2 → ℂ) (n : ℕ) : (nonBlochH V t₁ μ θ t₂ ν φ β - E • 1) *ᵥ u = 0 ↔
      E • (β ^ (n + 1) • u) = V *ᵥ (β ^ (n + 1) • u) +
        hopL t₁ μ θ *ᵥ (β ^ (n + 2) • u) + hopR t₂ ν φ *ᵥ (β ^ n • u) := by
  have hL : hopL t₁ μ θ *ᵥ (β ^ (n + 2) • u) =
      β ^ (n + 1) • ((t₁ * β) • gaugeMatrix μ θ *ᵥ u) := by
    simp only [hopL_eq, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul]; congr 1; ring
  have hR : hopR t₂ ν φ *ᵥ (β ^ n • u) =
      β ^ (n + 1) • ((t₂ * β⁻¹) • gaugeMatrix ν φ *ᵥ u) := by
    simp only [hopR_eq, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul]
    congr 1; rw [pow_succ]; linear_combination -(β ^ n * t₂) * mul_inv_cancel₀ hβ
  have hsum : V *ᵥ (β ^ (n + 1) • u) + hopL t₁ μ θ *ᵥ (β ^ (n + 2) • u) +
        hopR t₂ ν φ *ᵥ (β ^ n • u) - E • (β ^ (n + 1) • u) =
      β ^ (n + 1) • ((nonBlochH V t₁ μ θ t₂ ν φ β - E • 1) *ᵥ u) := by
    simp only [Matrix.mulVec_smul, hL, hR, nonBlochH_eq, Matrix.sub_mulVec, Matrix.add_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, smul_comm E (β ^ (n + 1))]; module
  rw [show (E • (β ^ (n + 1) • u) = V *ᵥ (β ^ (n + 1) • u) + hopL t₁ μ θ *ᵥ (β ^ (n + 2) • u) +
      hopR t₂ ν φ *ᵥ (β ^ n • u)) ↔ (V *ᵥ (β ^ (n + 1) • u) + hopL t₁ μ θ *ᵥ (β ^ (n + 2) • u) +
        hopR t₂ ν φ *ᵥ (β ^ n • u) - E • (β ^ (n + 1) • u) = 0) from
    eq_comm.trans sub_eq_zero.symm, hsum, smul_eq_zero, or_iff_right (pow_ne_zero (n + 1) hβ)]

/-- Scalar part `h₀(β) = V₀ + t₁ β cos θ + t₂ β⁻¹ cos φ` of `H(β)`. -/
noncomputable def nonBlochH0 (V₀ t₁ θ t₂ φ β : ℂ) : ℂ :=
  V₀ + t₁ * β * Complex.cos θ + t₂ * β⁻¹ * Complex.cos φ

/-- Definitional equation for `nonBlochH0`. -/
theorem nonBlochH0_def : nonBlochH0 = fun V₀ t₁ θ t₂ φ β =>
    V₀ + t₁ * β * Complex.cos θ + t₂ * β⁻¹ * Complex.cos φ := by unfold nonBlochH0; rfl

/-- Unfolding lemma for `nonBlochH0`. -/
theorem nonBlochH0_eq (V₀ t₁ θ t₂ φ β : ℂ) : nonBlochH0 V₀ t₁ θ t₂ φ β =
    V₀ + t₁ * β * Complex.cos θ + t₂ * β⁻¹ * Complex.cos φ := by unfold nonBlochH0; rfl

/-- Pauli-vector part `h(β) = i t₁ β sin θ e_μ + i t₂ β⁻¹ sin φ e_ν` of `H(β)`. -/
noncomputable def nonBlochHVec (t₁ : ℂ) (μ : SpinAxis) (θ t₂ : ℂ) (ν : SpinAxis) (φ β : ℂ) :
    Fin 3 → ℂ :=
  (I * t₁ * β * Complex.sin θ) • μ.unitVecC + (I * t₂ * β⁻¹ * Complex.sin φ) • ν.unitVecC

/-- Definitional equation for `nonBlochHVec`. -/
theorem nonBlochHVec_def : nonBlochHVec = fun t₁ μ θ t₂ ν φ β => (I * t₁ * β * Complex.sin θ) •
    μ.unitVecC + (I * t₂ * β⁻¹ * Complex.sin φ) • ν.unitVecC := by unfold nonBlochHVec; rfl

/-- Unfolding lemma for `nonBlochHVec`. -/
theorem nonBlochHVec_eq (t₁ : ℂ) (μ : SpinAxis) (θ t₂ : ℂ) (ν : SpinAxis) (φ β : ℂ) :
    nonBlochHVec t₁ μ θ t₂ ν φ β = (I * t₁ * β * Complex.sin θ) • μ.unitVecC +
      (I * t₂ * β⁻¹ * Complex.sin φ) • ν.unitVecC := by unfold nonBlochHVec; rfl

/-- Pauli-vector decomposition of `H(β)` with Zeeman field `V₀ I₂ + B · σ` (`h(β) ↦ B + h(β)`). -/
theorem nonBlochH_onsiteMatrix_eq (V₀ : ℂ) (B : Fin 3 → ℂ) (t₁ : ℂ) (μ : SpinAxis) (θ t₂ : ℂ)
    (ν : SpinAxis) (φ β : ℂ) : nonBlochH (onsiteMatrix V₀ B) t₁ μ θ t₂ ν φ β =
      nonBlochH0 V₀ t₁ θ t₂ φ β • 1 + pauliVec (B + nonBlochHVec t₁ μ θ t₂ ν φ β) := by
  rw [nonBlochH_eq, onsiteMatrix_apply, gaugeMatrix_eq_cos_add_sin, gaugeMatrix_eq_cos_add_sin,
    ← pauliVec_unitVecC μ, ← pauliVec_unitVecC ν, nonBlochH0_eq, nonBlochHVec_eq, pauliVec_add,
    pauliVec_add, pauliVec_smul, pauliVec_smul]
  simp only [smul_add, smul_smul, add_smul,
    show t₁ * β * (I * Complex.sin θ) = I * t₁ * β * Complex.sin θ by ring,
    show t₂ * β⁻¹ * (I * Complex.sin φ) = I * t₂ * β⁻¹ * Complex.sin φ by ring]; module

/-- Pauli-vector decomposition `H(β) = h₀(β) I₂ + h(β) · σ` for `V = V₀ I₂`. -/
theorem nonBlochH_scalar_eq (V₀ t₁ : ℂ) (μ : SpinAxis) (θ t₂ : ℂ) (ν : SpinAxis) (φ β : ℂ) :
    nonBlochH (V₀ • 1) t₁ μ θ t₂ ν φ β =
      nonBlochH0 V₀ t₁ θ t₂ φ β • 1 + pauliVec (nonBlochHVec t₁ μ θ t₂ ν φ β) := by
  rw [show (V₀ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = onsiteMatrix V₀ 0 by
    rw [onsiteMatrix_apply, pauliVec_zero, add_zero], nonBlochH_onsiteMatrix_eq, zero_add]

/-- Characteristic determinant of `H(β) - E I₂` with Zeeman onsite matrix `V₀ I₂ + B · σ`. -/
theorem det_nonBlochH_sub_onsiteMatrix (E V₀ : ℂ) (B : Fin 3 → ℂ) (t₁ : ℂ) (μ : SpinAxis)
    (θ t₂ : ℂ) (ν : SpinAxis) (φ β : ℂ) :
    (nonBlochH (onsiteMatrix V₀ B) t₁ μ θ t₂ ν φ β - E • 1).det =
      (nonBlochH0 V₀ t₁ θ t₂ φ β - E) ^ 2 -
        (B + nonBlochHVec t₁ μ θ t₂ ν φ β) ⬝ᵥ (B + nonBlochHVec t₁ μ θ t₂ ν φ β) := by
  rw [nonBlochH_onsiteMatrix_eq,
    show nonBlochH0 V₀ t₁ θ t₂ φ β • 1 + pauliVec (B + nonBlochHVec t₁ μ θ t₂ ν φ β) - E • 1 =
      (nonBlochH0 V₀ t₁ θ t₂ φ β - E) • 1 +
        (1 : ℂ) • pauliVec (B + nonBlochHVec t₁ μ θ t₂ ν φ β) by module,
    det_smul_one_add_smul_pauliVec, one_pow, one_mul]

/-- Characteristic determinant identity `det [H(β) - E I₂] = (h₀(β) - E)² - h(β) · h(β)`. -/
theorem det_nonBlochH_sub_scalar (E V₀ t₁ : ℂ) (μ : SpinAxis) (θ t₂ : ℂ) (ν : SpinAxis)
    (φ β : ℂ) : (nonBlochH (V₀ • 1) t₁ μ θ t₂ ν φ β - E • 1).det =
      (nonBlochH0 V₀ t₁ θ t₂ φ β - E) ^ 2 -
        nonBlochHVec t₁ μ θ t₂ ν φ β ⬝ᵥ nonBlochHVec t₁ μ θ t₂ ν φ β := by
  rw [show (V₀ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = onsiteMatrix V₀ 0 by
    rw [onsiteMatrix_apply, pauliVec_zero, add_zero], det_nonBlochH_sub_onsiteMatrix, zero_add]

/-- Algebraic dot product expansion of `h(β) · h(β)` for `β ≠ 0`. -/
theorem nonBlochHVec_dot_self (t₁ : ℂ) (μ : SpinAxis) (θ t₂ : ℂ) (ν : SpinAxis) (φ : ℂ)
    {β : ℂ} (hβ : β ≠ 0) : nonBlochHVec t₁ μ θ t₂ ν φ β ⬝ᵥ nonBlochHVec t₁ μ θ t₂ ν φ β =
      -t₁ ^ 2 * β ^ 2 * Complex.sin θ ^ 2 - t₂ ^ 2 * β⁻¹ ^ 2 * Complex.sin φ ^ 2 -
        2 * t₁ * t₂ * (μ.unitVecC ⬝ᵥ ν.unitVecC) * Complex.sin θ * Complex.sin φ := by
  rw [nonBlochHVec_eq]; simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, SpinAxis.unitVecC_dot_self]
  rw [dotProduct_comm ν.unitVecC μ.unitVecC]; field_simp [hβ]; ring_nf; simp only [I_sq]; ring

/-- Along distinct axes `μ ≠ ν`, `h(β) · h(β) = -t₁² β² sin² θ - t₂² β⁻² sin² φ`. -/
theorem nonBlochHVec_dot_self_of_ne_axis {μ ν : SpinAxis} (hμν : μ ≠ ν) (t₁ θ t₂ φ : ℂ)
    {β : ℂ} (hβ : β ≠ 0) : nonBlochHVec t₁ μ θ t₂ ν φ β ⬝ᵥ nonBlochHVec t₁ μ θ t₂ ν φ β =
      -t₁ ^ 2 * β ^ 2 * Complex.sin θ ^ 2 - t₂ ^ 2 * β⁻¹ ^ 2 * Complex.sin φ ^ 2 := by
  rw [nonBlochHVec_dot_self t₁ μ θ t₂ ν φ hβ, SpinAxis.unitVecC_dot_unitVecC]; simp [hμν]

private lemma sub_sq_eq_zero_iff_pm (E h d : ℂ) : (h - E) ^ 2 - d = 0 ↔
    E = h + 1 * d ^ ((2 : ℕ)⁻¹ : ℂ) ∨ E = h + (-1) * d ^ ((2 : ℕ)⁻¹ : ℂ) := by
  have hr : (d ^ ((2 : ℕ)⁻¹ : ℂ)) ^ 2 = d := Complex.cpow_nat_inv_pow d (by norm_num)
  have hfac : (h - E) ^ 2 - d = (E - (h + 1 * d ^ ((2 : ℕ)⁻¹ : ℂ))) *
      (E - (h + (-1) * d ^ ((2 : ℕ)⁻¹ : ℂ))) := by
    conv_lhs => rw [← hr]
    ring
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

private lemma sub_sq_add_eq_zero_iff_pm_I (E V₀ z : ℂ) : (E - V₀) ^ 2 + z = 0 ↔
    E = V₀ + 1 * I * z ^ ((2 : ℕ)⁻¹ : ℂ) ∨ E = V₀ + (-1) * I * z ^ ((2 : ℕ)⁻¹ : ℂ) := by
  have hr : (z ^ ((2 : ℕ)⁻¹ : ℂ)) ^ 2 = z := Complex.cpow_nat_inv_pow z (by norm_num)
  have hfac : (E - V₀) ^ 2 + z = (E - (V₀ + 1 * I * z ^ ((2 : ℕ)⁻¹ : ℂ))) *
      (E - (V₀ + (-1) * I * z ^ ((2 : ℕ)⁻¹ : ℂ))) := by
    conv_lhs => rw [← hr]
    ring_nf; rw [I_sq]; ring
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Non-Bloch energy branch `E_s(β) = h₀(β) + s (h(β) · h(β))^{1/2}` (`s = ±1`). -/
noncomputable def nonBlochBranch (s V₀ t₁ : ℂ) (μ : SpinAxis) (θ t₂ : ℂ) (ν : SpinAxis)
    (φ β : ℂ) : ℂ := nonBlochH0 V₀ t₁ θ t₂ φ β +
  s * (nonBlochHVec t₁ μ θ t₂ ν φ β ⬝ᵥ nonBlochHVec t₁ μ θ t₂ ν φ β) ^ ((2 : ℕ)⁻¹ : ℂ)

/-- Definitional equation for `nonBlochBranch`. -/
theorem nonBlochBranch_def : nonBlochBranch = fun s V₀ t₁ μ θ t₂ ν φ β =>
    nonBlochH0 V₀ t₁ θ t₂ φ β + s * (nonBlochHVec t₁ μ θ t₂ ν φ β ⬝ᵥ
      nonBlochHVec t₁ μ θ t₂ ν φ β) ^ ((2 : ℕ)⁻¹ : ℂ) := by unfold nonBlochBranch; rfl

/-- Characterization of non-Bloch spectral pairs `(E, β)` via `E_±(β)`. -/
theorem det_nonBlochH_sub_eq_zero_iff_branch (E V₀ t₁ : ℂ) (μ : SpinAxis) (θ t₂ : ℂ)
    (ν : SpinAxis) (φ β : ℂ) : (nonBlochH (V₀ • 1) t₁ μ θ t₂ ν φ β - E • 1).det = 0 ↔
      E = nonBlochBranch 1 V₀ t₁ μ θ t₂ ν φ β ∨ E = nonBlochBranch (-1) V₀ t₁ μ θ t₂ ν φ β := by
  rw [det_nonBlochH_sub_scalar]; exact sub_sq_eq_zero_iff_pm E _ _

/-- Continuous PBC dispersion branch `E_±^{PBC}(k) = E_±(e^{i k})`. -/
noncomputable def nonBlochPBCBranch (s V₀ t₁ : ℂ) (μ : SpinAxis) (θ t₂ : ℂ) (ν : SpinAxis)
    (φ k : ℂ) : ℂ := nonBlochBranch s V₀ t₁ μ θ t₂ ν φ (Complex.exp (I * k))

/-- Definitional equation for `nonBlochPBCBranch`. -/
theorem nonBlochPBCBranch_def : nonBlochPBCBranch = fun s V₀ t₁ μ θ t₂ ν φ k =>
    nonBlochBranch s V₀ t₁ μ θ t₂ ν φ (Complex.exp (I * k)) := by unfold nonBlochPBCBranch; rfl

/-- Exact PBC dispersion `det [H(e^{i k}) - E I₂] = 0 ↔ E = E_+^{PBC}(k) ∨ E_-^{PBC}(k)`. -/
theorem det_nonBlochH_pbc_eq_zero_iff (E V₀ t₁ : ℂ) (μ : SpinAxis) (θ t₂ : ℂ) (ν : SpinAxis)
    (φ k : ℂ) : (nonBlochH (V₀ • 1) t₁ μ θ t₂ ν φ (Complex.exp (I * k)) - E • 1).det = 0 ↔
      E = nonBlochPBCBranch 1 V₀ t₁ μ θ t₂ ν φ k ∨
        E = nonBlochPBCBranch (-1) V₀ t₁ μ θ t₂ ν φ k :=
  det_nonBlochH_sub_eq_zero_iff_branch E V₀ t₁ μ θ t₂ ν φ (Complex.exp (I * k))

/-- Discrete ring Bloch factor `e^{i k_m}` with `k_m = 2 π m / N`. -/
noncomputable def nonBlochRingWavefactor (N m : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * I * (m : ℂ) / (N : ℂ))

/-- Definitional equation for `nonBlochRingWavefactor`. -/
theorem nonBlochRingWavefactor_def : nonBlochRingWavefactor = fun (N m : ℕ) =>
    Complex.exp (2 * Real.pi * I * (m : ℂ) / (N : ℂ)) := by unfold nonBlochRingWavefactor; rfl

/-- Every discrete ring Bloch factor `e^{2 π i m / N}` satisfies `β ^ N = 1` for `N ≠ 0`. -/
theorem nonBlochRingWavefactor_pow {N : ℕ} (hN : N ≠ 0) (m : ℕ) :
    nonBlochRingWavefactor N m ^ N = 1 := by
  rw [nonBlochRingWavefactor_def, ← Complex.exp_nat_mul]
  rw [show (N : ℂ) * (2 * Real.pi * I * (m : ℂ) / (N : ℂ)) = ((m : ℕ) : ℂ) * (2 * Real.pi * I) by
    field_simp [Nat.cast_ne_zero.mpr hN], Complex.exp_nat_mul_two_pi_mul_I]

/-! ### Quartic characteristic polynomial and transfer-matrix identity -/

/-- Non-Bloch quartic polynomial `P(E, β) = β² det [H(β) - E I₂]` in terms of `ε = E - V₀`. -/
noncomputable def nonBlochQuartic (t₁ : ℂ) (μ : SpinAxis) (θ t₂ : ℂ) (ν : SpinAxis)
    (φ ε β : ℂ) : ℂ :=
  t₁ ^ 2 * β ^ 4 - 2 * t₁ * ε * Complex.cos θ * β ^ 3 +
    (ε ^ 2 + 2 * t₁ * t₂ * (Complex.cos θ * Complex.cos φ +
      (μ.unitVecC ⬝ᵥ ν.unitVecC) * Complex.sin θ * Complex.sin φ)) * β ^ 2 -
    2 * t₂ * ε * Complex.cos φ * β + t₂ ^ 2

/-- Definitional equation for `nonBlochQuartic`. -/
theorem nonBlochQuartic_def : nonBlochQuartic = fun t₁ μ θ t₂ ν φ ε β =>
    t₁ ^ 2 * β ^ 4 - 2 * t₁ * ε * Complex.cos θ * β ^ 3 + (ε ^ 2 + 2 * t₁ * t₂ *
      (Complex.cos θ * Complex.cos φ + (μ.unitVecC ⬝ᵥ ν.unitVecC) *
        Complex.sin θ * Complex.sin φ)) * β ^ 2 - 2 * t₂ * ε * Complex.cos φ * β + t₂ ^ 2 := by
  unfold nonBlochQuartic; rfl

/-- Unfolding lemma for `nonBlochQuartic`. -/
theorem nonBlochQuartic_eq (t₁ : ℂ) (μ : SpinAxis) (θ t₂ : ℂ) (ν : SpinAxis) (φ ε β : ℂ) :
    nonBlochQuartic t₁ μ θ t₂ ν φ ε β = t₁ ^ 2 * β ^ 4 - 2 * t₁ * ε * Complex.cos θ * β ^ 3 +
      (ε ^ 2 + 2 * t₁ * t₂ * (Complex.cos θ * Complex.cos φ + (μ.unitVecC ⬝ᵥ ν.unitVecC) *
        Complex.sin θ * Complex.sin φ)) * β ^ 2 - 2 * t₂ * ε * Complex.cos φ * β + t₂ ^ 2 := by
  unfold nonBlochQuartic; rfl

/-- Constant term evaluation `P(E, 0) = t₂²`. -/
@[simp] theorem nonBlochQuartic_zero (t₁ : ℂ) (μ : SpinAxis) (θ t₂ : ℂ) (ν : SpinAxis)
    (φ ε : ℂ) : nonBlochQuartic t₁ μ θ t₂ ν φ ε 0 = t₂ ^ 2 := by unfold nonBlochQuartic; ring

/-- When `t₂ ≠ 0`, every root `β` of `nonBlochQuartic` is nonzero. -/
theorem ne_zero_of_nonBlochQuartic_eq_zero {t₁ : ℂ} (μ : SpinAxis) (θ : ℂ) {t₂ : ℂ}
    (ht₂ : t₂ ≠ 0) (ν : SpinAxis) (φ ε β : ℂ)
    (h : nonBlochQuartic t₁ μ θ t₂ ν φ ε β = 0) : β ≠ 0 := by
  intro hβ; rw [hβ, nonBlochQuartic_zero] at h; exact ht₂ (eq_zero_of_pow_eq_zero h)

/-- Relation `P(E, β) = β² det [H(β) - E I₂]` for `β ≠ 0`. -/
theorem nonBlochQuartic_eq_mul_det_nonBlochH (E V₀ t₁ : ℂ) (μ : SpinAxis) (θ t₂ : ℂ)
    (ν : SpinAxis) (φ : ℂ) {β : ℂ} (hβ : β ≠ 0) : nonBlochQuartic t₁ μ θ t₂ ν φ (E - V₀) β =
      β ^ 2 * (nonBlochH (V₀ • 1) t₁ μ θ t₂ ν φ β - E • 1).det := by
  rw [det_nonBlochH_sub_scalar, nonBlochH0_eq, nonBlochHVec_dot_self t₁ μ θ t₂ ν φ hβ,
    nonBlochQuartic_eq,
    show Complex.sin θ ^ 2 = 1 - Complex.cos θ ^ 2 by
      linear_combination Complex.cos_sq_add_sin_sq θ,
    show Complex.sin φ ^ 2 = 1 - Complex.cos φ ^ 2 by
      linear_combination Complex.cos_sq_add_sin_sq φ]; field_simp [hβ]; ring

/-- Block Schur reduction for `oneSiteTransfer` with arbitrary `2 × 2` onsite `V` (`t₁, β ≠ 0`). -/
theorem det_oneSiteTransfer_sub_smul_eq (E : ℂ) {t₁ : ℂ} (ht₁ : t₁ ≠ 0) (μ : SpinAxis) (θ t₂ : ℂ)
    (ν : SpinAxis) (φ : ℂ) (V : Matrix (Fin 2) (Fin 2) ℂ) {β : ℂ} (hβ : β ≠ 0) :
    (oneSiteTransfer E t₁ μ θ t₂ ν φ V - β • 1).det =
      (β ^ 2 / (hopL t₁ μ θ).det) * (nonBlochH V t₁ μ θ t₂ ν φ β - E • 1).det := by
  let L := hopL t₁ μ θ; let R := hopR t₂ ν φ; let D : Matrix (Fin 2) (Fin 2) ℂ := (-β) • 1
  let invD : Invertible D := ⟨(-β⁻¹) • 1,
    by dsimp [D]; rw [smul_mul_smul_comm, neg_mul_neg, inv_mul_cancel₀ hβ, one_smul, mul_one],
    by dsimp [D]; rw [smul_mul_smul_comm, neg_mul_neg, mul_inv_cancel₀ hβ, one_smul, mul_one]⟩
  have hblk : oneSiteTransfer E t₁ μ θ t₂ ν φ V - β • 1 =
      fromBlocks (L⁻¹ * (E • 1 - V) - β • 1) (-(L⁻¹ * R)) 1 D := by
    rw [oneSiteTransfer_eq, ← fromBlocks_one, fromBlocks_smul, sub_eq_add_neg, fromBlocks_neg,
      fromBlocks_add]; congr 1
    · simp only [smul_zero, neg_zero, add_zero]; rfl
    · simp only [smul_zero, neg_zero, add_zero]
    · simp only [D, zero_add, neg_smul]
  have hschur : (L⁻¹ * (E • 1 - V) - β • 1) - (-(L⁻¹ * R)) * ⅟D * 1 =
      -(L⁻¹ * (nonBlochH V t₁ μ θ t₂ ν φ β - E • 1)) := by
    rw [show ⅟D = (-β⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℂ) from rfl, Matrix.mul_one,
      Matrix.neg_mul, Matrix.mul_smul, Matrix.mul_one, ← neg_smul, neg_neg, nonBlochH_eq]
    simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one]
    rw [show L⁻¹ * gaugeMatrix μ θ = t₁⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) by
        dsimp [L]
        rw [hopL_inv, Matrix.smul_mul, ← gaugeMatrix_inv, Matrix.nonsing_inv_mul _ (by simp)],
      show L⁻¹ * R = t₂ • (L⁻¹ * gaugeMatrix ν φ) by dsimp [R]; rw [hopR_eq, Matrix.mul_smul],
      smul_smul, smul_smul, show (t₁ * β) * t₁⁻¹ = β by field_simp [ht₁],
      show t₂ * β⁻¹ = β⁻¹ * t₂ by ring]; module
  rw [hblk, det_fromBlocks₂₂, show D.det = β ^ 2 by
    dsimp [D]; rw [det_smul, Fintype.card_fin, det_one, mul_one]; ring,
    hschur, det_neg, Fintype.card_fin]
  dsimp [L]; simp only [show Even 2 by decide, Even.neg_pow, one_pow, one_mul, det_mul, det_hopL,
    Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; ring

/-- Exact identity `det [M(E) - β I₄] = (1 / t₁²) P(E, β)` for all `β : ℂ` (`t₁ ≠ 0`). -/
theorem det_oneSiteTransfer_sub_smul_scalar (E V₀ : ℂ) {t₁ : ℂ} (ht₁ : t₁ ≠ 0) (μ : SpinAxis)
    (θ t₂ : ℂ) (ν : SpinAxis) (φ β : ℂ) :
    (oneSiteTransfer E t₁ μ θ t₂ ν φ (V₀ • 1) - β • 1).det =
      (1 / t₁ ^ 2) * nonBlochQuartic t₁ μ θ t₂ ν φ (E - V₀) β := by
  by_cases hβ : β = 0
  · subst hβ; rw [zero_smul, sub_zero, det_oneSiteTransfer, nonBlochQuartic_zero]; ring
  · rw [det_oneSiteTransfer_sub_smul_eq E ht₁ μ θ t₂ ν φ (V₀ • 1) hβ, det_hopL,
      nonBlochQuartic_eq_mul_det_nonBlochH E V₀ t₁ μ θ t₂ ν φ hβ]; ring

/-- In the Abelian limit `μ = ν`, `P(E, β)` factorizes into the two spin-resolved quadratics. -/
theorem nonBlochQuartic_abelian_factorization (t₁ : ℂ) (μ : SpinAxis) (θ t₂ φ ε β : ℂ) :
    nonBlochQuartic t₁ μ θ t₂ μ φ ε β =
      (t₁ * Complex.exp (I * θ) * β ^ 2 - ε * β + t₂ * Complex.exp (I * φ)) *
        (t₁ * Complex.exp (-I * θ) * β ^ 2 - ε * β + t₂ * Complex.exp (-I * φ)) := by
  have hp : ∀ a : ℂ, Complex.exp (I * a) = Complex.cos a + Complex.sin a * I := fun a => by
    rw [mul_comm, Complex.exp_mul_I]
  have hm : ∀ a : ℂ, Complex.exp (-I * a) = Complex.cos a - Complex.sin a * I := fun a => by
    rw [show -I * a = (-a) * I by ring, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring
  rw [nonBlochQuartic_eq, SpinAxis.unitVecC_dot_self, one_mul, hp θ, hm θ, hp φ, hm φ]
  ring_nf; simp only [I_sq]
  linear_combination -(t₁ ^ 2 * β ^ 4) * Complex.cos_sq_add_sin_sq θ -
    (t₂ ^ 2) * Complex.cos_sq_add_sin_sq φ

private lemma list_ofFn_prod_eq_fin_prod {M : Type*} [CommMonoid M] :
    ∀ {n : ℕ} (f : Fin n → M), (List.ofFn f).prod = ∏ i : Fin n, f i
  | 0, f => by simp
  | n + 1, f => by
    rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ, list_ofFn_prod_eq_fin_prod]

/-- Over `ℂ`, when `t₁ t₂ ≠ 0`, `nonBlochQuartic` has four nonzero roots with multiplicity. -/
theorem nonBlochQuartic_splits {t₁ : ℂ} (ht₁ : t₁ ≠ 0) (μ : SpinAxis) (θ : ℂ) {t₂ : ℂ}
    (ht₂ : t₂ ≠ 0) (ν : SpinAxis) (φ ε : ℂ) : ∃ β : Fin 4 → ℂ, (∀ j, β j ≠ 0) ∧
      ∀ z : ℂ, nonBlochQuartic t₁ μ θ t₂ ν φ ε z = t₁ ^ 2 * ∏ j : Fin 4, (z - β j) := by
  classical
  let c2 := ε ^ 2 + 2 * t₁ * t₂ * (Complex.cos θ * Complex.cos φ +
    (μ.unitVecC ⬝ᵥ ν.unitVecC) * Complex.sin θ * Complex.sin φ)
  let p : Polynomial ℂ := Polynomial.C (t₁ ^ 2) * Polynomial.X ^ 4 +
    Polynomial.C (-(2 * t₁ * ε * Complex.cos θ)) * Polynomial.X ^ 3 +
    Polynomial.C c2 * Polynomial.X ^ 2 +
    Polynomial.C (-(2 * t₂ * ε * Complex.cos φ)) * Polynomial.X + Polynomial.C (t₂ ^ 2)
  have hc4 : p.coeff 4 = t₁ ^ 2 := by
    dsimp [p]; simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X,
      Polynomial.coeff_C]; norm_num
  have hnatDeg : p.natDegree = 4 := by
    refine le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_)
      (Polynomial.le_natDegree_of_ne_zero (by rw [hc4]; exact pow_ne_zero 2 ht₁))
    dsimp [p]; simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X,
      Polynomial.coeff_C]; split_ifs <;> first | omega | ring
  have hsplits := IsAlgClosed.splits p
  have hcard : p.roots.card = 4 := by rw [← hsplits.natDegree_eq_card_roots, hnatDeg]
  let β : Fin 4 → ℂ := fun j =>
    p.roots.toList[j.val]'(by rw [Multiset.length_toList, hcard]; exact j.isLt)
  have heval : ∀ z : ℂ, p.eval z = nonBlochQuartic t₁ μ θ t₂ ν φ ε z := fun z => by
    dsimp [p, c2]; simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, nonBlochQuartic_eq]; ring
  refine ⟨β, fun j hj => ?_, fun z => ?_⟩
  · have hmem : β j ∈ p.roots := Multiset.mem_toList.mp (List.getElem_mem _)
    have hroot := Polynomial.isRoot_of_mem_roots hmem
    rw [Polynomial.IsRoot, hj, heval, nonBlochQuartic_zero] at hroot
    exact ht₂ (eq_zero_of_pow_eq_zero hroot)
  · rw [← heval z]
    conv_lhs => rw [show p = Polynomial.C (t₁ ^ 2) *
      (p.roots.map (Polynomial.X - Polynomial.C ·)).prod from by
        simpa only [Polynomial.leadingCoeff, hnatDeg, hc4] using hsplits.eq_prod_roots]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
      Multiset.map_map, Function.comp_def, Polynomial.eval_sub, Polynomial.eval_X]
    congr 1; rw [show (p.roots.map (fun x => z - x)).prod = (p.roots.toList.map (z - ·)).prod by
        rw [← Multiset.prod_toList]; simp,
      show p.roots.toList.map (z - ·) = List.ofFn fun j : Fin 4 => z - β j from
        List.ext_getElem (by simp [hcard]) fun i _ _ => by
          simp only [List.getElem_map, List.getElem_ofFn]; rfl, list_ofFn_prod_eq_fin_prod]

/-- Collective product `∏ j, β_j = (t₂ / t₁)²` of the four roots of `nonBlochQuartic`. -/
theorem nonBlochQuartic_root_prod {t₁ : ℂ} (ht₁ : t₁ ≠ 0) (μ : SpinAxis) (θ t₂ : ℂ)
    (ν : SpinAxis) (φ ε : ℂ) {β : Fin 4 → ℂ}
    (hfac : ∀ z : ℂ, nonBlochQuartic t₁ μ θ t₂ ν φ ε z = t₁ ^ 2 * ∏ j : Fin 4, (z - β j)) :
    ∏ j : Fin 4, β j = (t₂ / t₁) ^ 2 := by
  have h0 := hfac 0
  simp only [nonBlochQuartic_zero, zero_sub, Finset.prod_neg, Finset.card_univ, Fintype.card_fin,
    show Even 4 by decide, Even.neg_one_pow, one_mul] at h0
  field_simp [pow_ne_zero 2 ht₁]; linear_combination -h0

/-- Eigenmode equivalence: `(β u, u)^T` is a right eigenvector of `M(E)` with eigenvalue `β` iff
`(H(β) - E I₂) u = 0` (`t₁, β ≠ 0`). -/
theorem oneSiteTransfer_eigenmode_iff (E : ℂ) {t₁ : ℂ} (ht₁ : t₁ ≠ 0) (μ : SpinAxis) (θ t₂ : ℂ)
    (ν : SpinAxis) (φ : ℂ) (V : Matrix (Fin 2) (Fin 2) ℂ) {β : ℂ} (hβ : β ≠ 0)
    (u : Fin 2 → ℂ) : oneSiteTransfer E t₁ μ θ t₂ ν φ V *ᵥ Sum.elim (β • u) u =
      β • Sum.elim (β • u) u ↔ (nonBlochH V t₁ μ θ t₂ ν φ β - E • 1) *ᵥ u = 0 := by
  have hblk : Sum.elim (β • (β • u)) (β • u) = β • Sum.elim (β • u) u := by ext (i | i) <;> simp
  rw [← hblk, eq_comm, ← oneSiteTransfer_mulVec_iff E ht₁ μ θ t₂ ν φ V u (β • u) (β • (β • u)),
    nonBlochH_mulVec_eq_zero_iff E V t₁ μ θ t₂ ν φ hβ u 0]; simp [pow_zero, pow_one, sq, smul_smul]

/-- Determinant equivalence `det [M(E) - β I₄] = 0 ↔ det [H(β) - E I₂] = 0` (`t₁, β ≠ 0`). -/
theorem det_oneSiteTransfer_sub_eq_zero_iff_det_nonBlochH (E : ℂ) {t₁ : ℂ} (ht₁ : t₁ ≠ 0)
    (μ : SpinAxis) (θ t₂ : ℂ) (ν : SpinAxis) (φ : ℂ) (V : Matrix (Fin 2) (Fin 2) ℂ)
    {β : ℂ} (hβ : β ≠ 0) : (oneSiteTransfer E t₁ μ θ t₂ ν φ V - β • 1).det = 0 ↔
      (nonBlochH V t₁ μ θ t₂ ν φ β - E • 1).det = 0 := by
  rw [det_oneSiteTransfer_sub_smul_eq E ht₁ μ θ t₂ ν φ V hβ, mul_eq_zero, div_eq_zero_iff, det_hopL]
  simp [ht₁, hβ]

/-! ### Boundary matrix, finite-chain PBC/OBC secular equations, and recurrence `F_{n+1}` -/

/-- Four-mode bulk ansatz `ψ_n = ∑ j, c_j β_j^n u_j`. -/
def nonBlochAnsatz (β : Fin 4 → ℂ) (u : Fin 4 → Fin 2 → ℂ) (c : Fin 4 → ℂ) (n : ℕ) :
    Fin 2 → ℂ := ∑ j : Fin 4, c j • (β j ^ n • u j)

/-- Definitional equation for `nonBlochAnsatz`. -/
theorem nonBlochAnsatz_def : nonBlochAnsatz = fun β u c n =>
    ∑ j : Fin 4, c j • (β j ^ n • u j) := by unfold nonBlochAnsatz; rfl

/-- Evaluation formula for `nonBlochAnsatz`. -/
theorem nonBlochAnsatz_apply (β : Fin 4 → ℂ) (u : Fin 4 → Fin 2 → ℂ) (c : Fin 4 → ℂ) (n : ℕ) :
    nonBlochAnsatz β u c n = ∑ j : Fin 4, c j • (β j ^ n • u j) := by unfold nonBlochAnsatz; rfl

/-- Any four-mode ansatz from null spinors `(H(β_j) - E I₂) u_j = 0` satisfies the bulk
tight-binding recursion at every site `n + 1`. -/
theorem nonBlochAnsatz_bulk_recursion (E : ℂ) (V : Matrix (Fin 2) (Fin 2) ℂ) (t₁ : ℂ)
    (μ : SpinAxis) (θ t₂ : ℂ) (ν : SpinAxis) (φ : ℂ) {β : Fin 4 → ℂ} (hβ : ∀ j, β j ≠ 0)
    {u : Fin 4 → Fin 2 → ℂ} (hu : ∀ j, (nonBlochH V t₁ μ θ t₂ ν φ (β j) - E • 1) *ᵥ u j = 0)
    (c : Fin 4 → ℂ) (n : ℕ) : E • nonBlochAnsatz β u c (n + 1) =
      V *ᵥ nonBlochAnsatz β u c (n + 1) + hopL t₁ μ θ *ᵥ nonBlochAnsatz β u c (n + 2) +
        hopR t₂ ν φ *ᵥ nonBlochAnsatz β u c n := by
  simp only [nonBlochAnsatz_apply, Finset.smul_sum, Matrix.mulVec_sum, Matrix.mulVec_smul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj := (nonBlochH_mulVec_eq_zero_iff E V t₁ μ θ t₂ ν φ (hβ j) (u j) n).mp (hu j)
  rw [smul_comm E (c j), hj, smul_add, smul_add]; simp only [Matrix.mulVec_smul]

/-- Direct `4 × 4` finite-chain OBC boundary matrix `B_N(E)` stacking `u_j` and `β_j^{N+1} u_j`. -/
def nonAbelianBoundaryMatrix (β : Fin 4 → ℂ) (u : Fin 4 → Fin 2 → ℂ) (N : ℕ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun r j => ((finSumFinEquiv (m := 2) (n := 2)).symm r).elim
    (fun i => u j i) (fun i => β j ^ (N + 1) * u j i)

/-- Definitional equation for `nonAbelianBoundaryMatrix`. -/
theorem nonAbelianBoundaryMatrix_def : nonAbelianBoundaryMatrix = fun β u N =>
    Matrix.of fun r j => ((finSumFinEquiv (m := 2) (n := 2)).symm r).elim
      (fun i => u j i) (fun i => β j ^ (N + 1) * u j i) := by unfold nonAbelianBoundaryMatrix; rfl

/-- Imposing `ψ_0 = ψ_{N+1} = 0` on the four-mode ansatz is equivalent to `B_N(E) c = 0`. -/
theorem nonAbelianBoundaryMatrix_mulVec_eq_zero_iff (β : Fin 4 → ℂ) (u : Fin 4 → Fin 2 → ℂ)
    (N : ℕ) (c : Fin 4 → ℂ) : nonAbelianBoundaryMatrix β u N *ᵥ c = 0 ↔
      nonBlochAnsatz β u c 0 = 0 ∧ nonBlochAnsatz β u c (N + 1) = 0 := by
  constructor
  · intro h; refine ⟨funext fun i => ?_, funext fun i => ?_⟩
    · simpa [nonAbelianBoundaryMatrix, nonBlochAnsatz, Matrix.mulVec, dotProduct,
        Finset.sum_apply, mul_comm] using congrFun h (finSumFinEquiv (m := 2) (n := 2) (.inl i))
    · simpa [nonAbelianBoundaryMatrix, nonBlochAnsatz, Matrix.mulVec, dotProduct,
        Finset.sum_apply, mul_comm, mul_assoc] using
          congrFun h (finSumFinEquiv (m := 2) (n := 2) (.inr i))
  · rintro ⟨h0, hN⟩; ext r
    obtain ⟨i | i, rfl⟩ := (finSumFinEquiv (m := 2) (n := 2)).surjective r
    · simpa [nonAbelianBoundaryMatrix, nonBlochAnsatz, Matrix.mulVec, dotProduct,
        Finset.sum_apply, mul_comm] using congrFun h0 i
    · simpa [nonAbelianBoundaryMatrix, nonBlochAnsatz, Matrix.mulVec, dotProduct,
        Finset.sum_apply, mul_comm, mul_assoc] using congrFun hN i

/-- Exact four-mode finite-chain OBC secular equation `det B_N(E) = 0`. -/
theorem det_nonAbelianBoundaryMatrix_eq_zero_iff (β : Fin 4 → ℂ) (u : Fin 4 → Fin 2 → ℂ)
    (N : ℕ) : (nonAbelianBoundaryMatrix β u N).det = 0 ↔
      ∃ c : Fin 4 → ℂ, c ≠ 0 ∧ nonBlochAnsatz β u c 0 = 0 ∧ nonBlochAnsatz β u c (N + 1) = 0 := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]; simp_rw [nonAbelianBoundaryMatrix_mulVec_eq_zero_iff]

/-- If `M *ᵥ v = β • v` (`v ≠ 0`) and `β ^ N = 1`, then `det (M ^ N - 1) = 0`. -/
theorem det_pow_sub_one_eq_zero_of_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) {v : n → ℂ} (hv : v ≠ 0) {β : ℂ} {N : ℕ}
    (heig : M *ᵥ v = β • v) (hpow : β ^ N = 1) : (M ^ N - 1).det = 0 := by
  have hpowVec : ∀ m : ℕ, M ^ m *ᵥ v = β ^ m • v := fun m => by
    induction m with | zero => simp | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, heig, smul_smul, pow_succ]
  exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hpowVec N, hpow, one_smul, sub_self]⟩

/-- If `β ^ N = 1` and `det (M - β I) = 0`, then `det (M ^ N - I) = 0`. -/
theorem det_pow_sub_one_eq_zero_of_det_sub_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) {β : ℂ} {N : ℕ} (hpow : β ^ N = 1) (hdet : (M - β • 1).det = 0) :
    (M ^ N - 1).det = 0 := by
  obtain ⟨v, hv, hnull⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hnull
  exact det_pow_sub_one_eq_zero_of_mulVec M hv hnull hpow

private lemma list_prod_det {n : Type*} [Fintype n] [DecidableEq n] :
    ∀ L : List (Matrix n n ℂ), L.prod.det = (L.map Matrix.det).prod
  | [] => by simp | A :: L => by simp [Matrix.det_mul, list_prod_det L]

/-- Factorization `det (M ^ N - 1) = ∏_{m=0}^{N-1} det (M - e^{2 π i m / N} I)` for `N ≥ 1`. -/
theorem det_pow_sub_one_eq_prod_det {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) {N : ℕ} (hN : N ≠ 0) :
    (M ^ N - 1).det = ∏ m : Fin N, (M - nonBlochRingWavefactor N m • 1).det := by
  have hinj : Function.Injective (fun m : Fin N => nonBlochRingWavefactor N m) := by
    have hle_case : ∀ x y : Fin N, x ≤ y →
        nonBlochRingWavefactor N x = nonBlochRingWavefactor N y → x = y := fun x y hle hxy => by
      have hdiv : nonBlochRingWavefactor N (y.val - x.val) = 1 := by
        simp only [nonBlochRingWavefactor_def, Nat.cast_sub (Fin.val_le_of_le hle)]
        rw [show 2 * Real.pi * I * ((y.val : ℂ) - x.val) / (N : ℂ) =
            2 * Real.pi * I * (y.val : ℂ) / N - 2 * Real.pi * I * (x.val : ℂ) / N by ring,
          Complex.exp_sub, show Complex.exp (2 * Real.pi * I * (y.val : ℂ) / N) =
            Complex.exp (2 * Real.pi * I * (x.val : ℂ) / N) by
              simpa only [nonBlochRingWavefactor_def] using hxy.symm,
          div_self (Complex.exp_ne_zero _)]
      rw [nonBlochRingWavefactor_def, Complex.exp_two_pi_mul_I_mul_div_eq_one_iff hN] at hdiv
      exact Fin.ext (by
        have := Nat.eq_zero_of_dvd_of_lt hdiv (lt_of_le_of_lt (Nat.sub_le _ _) y.isLt); omega)
    intro a b hab; rcases le_total a b with h | h
    · exact hle_case a b h hab
    · exact (hle_case b a h hab.symm).symm
  have hpoly : (Polynomial.X ^ N - 1 : Polynomial ℂ) =
      (List.ofFn fun m : Fin N =>
        Polynomial.X - Polynomial.C (nonBlochRingWavefactor N m)).prod := by
    rw [list_ofFn_prod_eq_fin_prod]
    let Q : Polynomial ℂ := ∏ m : Fin N, (Polynomial.X - Polynomial.C (nonBlochRingWavefactor N m))
    have hcop : Pairwise fun a b : Fin N =>
        IsCoprime (Polynomial.X - Polynomial.C (nonBlochRingWavefactor N a))
          (Polynomial.X - Polynomial.C (nonBlochRingWavefactor N b)) := fun a b hab =>
      Polynomial.isCoprime_X_sub_C_of_isUnit_sub <| (sub_ne_zero.mpr (hinj.ne hab)).isUnit
    have hdvd : Q ∣ (Polynomial.X ^ N - 1 : Polynomial ℂ) :=
      Finset.prod_dvd_of_coprime (hcop.set_pairwise _) fun m _ => by
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_one, nonBlochRingWavefactor_pow hN m.val, sub_self]
    have hmonic₁ : (Polynomial.X ^ N - 1 : Polynomial ℂ).Monic := by
      simpa only [map_one] using Polynomial.monic_X_pow_sub_C (1 : ℂ) hN
    have hmonic₂ : Q.Monic :=
      Polynomial.monic_prod_of_monic _ _ fun m _ => Polynomial.monic_X_sub_C _
    rcases hdvd with ⟨r, hr⟩
    have hr_deg : r.natDegree = 0 := by
      have hr_ne : r ≠ 0 := fun h0 => hmonic₁.ne_zero (by simpa [h0] using hr)
      have h := congrArg Polynomial.natDegree hr
      rw [Polynomial.natDegree_mul hmonic₂.ne_zero hr_ne,
        show (Polynomial.X ^ N - 1 : Polynomial ℂ).natDegree = N by
          simpa only [map_one] using Polynomial.natDegree_X_pow_sub_C (n := N) (a := (1 : ℂ)),
        show Q.natDegree = N by
          rw [Polynomial.natDegree_prod_of_monic _ _ fun m _ => Polynomial.monic_X_sub_C _]; simp]
        at h; omega
    have hr_eq_C := Polynomial.eq_C_of_natDegree_eq_zero hr_deg
    have hlead := congrArg Polynomial.leadingCoeff hr
    rw [hmonic₁.leadingCoeff, Polynomial.leadingCoeff_mul, hmonic₂.leadingCoeff, one_mul,
      hr_eq_C, Polynomial.leadingCoeff_C] at hlead
    rw [hr, hr_eq_C, ← hlead, map_one, mul_one]
  have haeval : M ^ N - 1 =
      (List.ofFn fun m : Fin N => M - nonBlochRingWavefactor N m • 1).prod := by
    simpa [map_sub, map_pow, Polynomial.aeval_X, map_one, map_list_prod, List.map_ofFn,
      Function.comp_def, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one] using
      congrArg (Polynomial.aeval M) hpoly
  rw [haeval, list_prod_det, List.map_ofFn, Function.comp_def, list_ofFn_prod_eq_fin_prod]

/-- Exact ring PBC `det [M(E)^N - I₄] = 0 ↔ ∃ m : Fin N, det [H(e^{i k_m}) - E I₂] = 0`. -/
theorem det_oneSiteTransfer_pow_sub_one_iff (E : ℂ) {t₁ : ℂ} (ht₁ : t₁ ≠ 0) (μ : SpinAxis)
    (θ t₂ : ℂ) (ν : SpinAxis) (φ : ℂ) (V : Matrix (Fin 2) (Fin 2) ℂ) {N : ℕ} (hN : N ≠ 0) :
    (oneSiteTransfer E t₁ μ θ t₂ ν φ V ^ N - 1).det = 0 ↔
      ∃ m : Fin N, (nonBlochH V t₁ μ θ t₂ ν φ (nonBlochRingWavefactor N m) - E • 1).det = 0 := by
  rw [det_pow_sub_one_eq_prod_det _ hN, Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and]
  exact exists_congr fun m =>
    det_oneSiteTransfer_sub_eq_zero_iff_det_nonBlochH E ht₁ μ θ t₂ ν φ V (Complex.exp_ne_zero _)

/-- Exact finite-chain OBC secular condition `det [(M^N)₁₁] = 0 ↔ ∃ u ≠ 0, (M^N)₁₁ u = 0`. -/
theorem det_pow_toBlocks₁₁_eq_zero_iff (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (N : ℕ) :
    (M ^ N).toBlocks₁₁.det = 0 ↔ ∃ u : Fin 2 → ℂ, u ≠ 0 ∧ (M ^ N).toBlocks₁₁ *ᵥ u = 0 :=
  Matrix.exists_mulVec_eq_zero_iff.symm

/-- Reconstructed finite-chain OBC spinor profile `ψ_n` generated from `(ψ₁, ψ₀)ᵀ = (u, 0)ᵀ`. -/
def transferReconstructedState (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (u : Fin 2 → ℂ) :
    ℕ → Fin 2 → ℂ
  | 0 => 0
  | n + 1 => (M ^ n).toBlocks₁₁ *ᵥ u

/-- Left-boundary condition `ψ_0 = 0` for `transferReconstructedState`. -/
@[simp] theorem transferReconstructedState_zero (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
    (u : Fin 2 → ℂ) : transferReconstructedState M u 0 = 0 := by
  unfold transferReconstructedState; rfl

/-- Initial boundary value `ψ_1 = u` for `transferReconstructedState`. -/
theorem transferReconstructedState_one (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
    (u : Fin 2 → ℂ) : transferReconstructedState M u 1 = u := by
  unfold transferReconstructedState; simp [pow_zero, ← fromBlocks_one, Matrix.one_mulVec]

/-- Successor formula `ψ_{n+1} = (M^n)₁₁ u` for `transferReconstructedState`. -/
@[simp] theorem transferReconstructedState_succ (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
    (u : Fin 2 → ℂ) (n : ℕ) : transferReconstructedState M u (n + 1) =
      (M ^ n).toBlocks₁₁ *ᵥ u := by unfold transferReconstructedState; rfl

/-- Iterating `oneSiteTransfer^n` on `(u, 0)ᵀ` produces `(ψ_{n+1}, ψ_n)ᵀ`. -/
theorem oneSiteTransfer_pow_mulVec_elim (E t₁ : ℂ) (μ : SpinAxis) (θ t₂ : ℂ) (ν : SpinAxis)
    (φ : ℂ) (V : Matrix (Fin 2) (Fin 2) ℂ) (u : Fin 2 → ℂ) (n : ℕ) :
    oneSiteTransfer E t₁ μ θ t₂ ν φ V ^ n *ᵥ Sum.elim u 0 =
      Sum.elim (transferReconstructedState (oneSiteTransfer E t₁ μ θ t₂ ν φ V) u (n + 1))
        (transferReconstructedState (oneSiteTransfer E t₁ μ θ t₂ ν φ V) u n) := by
  set M := oneSiteTransfer E t₁ μ θ t₂ ν φ V
  induction n with
  | zero => rw [pow_zero, Matrix.one_mulVec, transferReconstructedState_one,
      transferReconstructedState_zero]
  | succ k ih =>
    have htop : (M ^ (k + 1) *ᵥ Sum.elim u 0) ∘ Sum.inl =
        transferReconstructedState M u (k + 2) := by
      ext i; rw [← fromBlocks_toBlocks (M ^ (k + 1)), fromBlocks_mulVec]
      simp [transferReconstructedState_succ]
    have hbot : (M ^ (k + 1) *ᵥ Sum.elim u 0) ∘ Sum.inr =
        transferReconstructedState M u (k + 1) := by
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih]; dsimp only [M]
      rw [oneSiteTransfer_eq, fromBlocks_mulVec]; ext i; simp
    ext (i | i) <;> [exact congrFun htop i; exact congrFun hbot i]

/-- The reconstructed profile solves the bulk tight-binding recursion at every step (`t₁ ≠ 0`). -/
theorem transferReconstructedState_recursion (E : ℂ) {t₁ : ℂ} (ht₁ : t₁ ≠ 0) (μ : SpinAxis)
    (θ t₂ : ℂ) (ν : SpinAxis) (φ : ℂ) (V : Matrix (Fin 2) (Fin 2) ℂ) (u : Fin 2 → ℂ)
    (n : ℕ) : let ψ := transferReconstructedState (oneSiteTransfer E t₁ μ θ t₂ ν φ V) u
    E • ψ (n + 1) = V *ᵥ ψ (n + 1) + hopL t₁ μ θ *ᵥ ψ (n + 2) + hopR t₂ ν φ *ᵥ ψ n := by
  intro ψ; rw [oneSiteTransfer_mulVec_iff E ht₁ μ θ t₂ ν φ V]
  have hn := oneSiteTransfer_pow_mulVec_elim E t₁ μ θ t₂ ν φ V u n
  have hsucc := oneSiteTransfer_pow_mulVec_elim E t₁ μ θ t₂ ν φ V u (n + 1)
  rw [pow_succ', ← Matrix.mulVec_mulVec, hn] at hsucc; exact hsucc.symm

/-- Finite-chain OBC condition `det [(M^N)₁₁] = 0` holds iff there is `u ≠ 0` whose
reconstructed bulk profile satisfies `ψ₀ = ψ_{N+1} = 0` and the bulk recursion. -/
theorem transferReconstructedState_obc_iff (E : ℂ) {t₁ : ℂ} (ht₁ : t₁ ≠ 0) (μ : SpinAxis)
    (θ t₂ : ℂ) (ν : SpinAxis) (φ : ℂ) (V : Matrix (Fin 2) (Fin 2) ℂ) (N : ℕ) :
    (oneSiteTransfer E t₁ μ θ t₂ ν φ V ^ N).toBlocks₁₁.det = 0 ↔
      ∃ u : Fin 2 → ℂ, u ≠ 0 ∧
        let ψ := transferReconstructedState (oneSiteTransfer E t₁ μ θ t₂ ν φ V) u
        ψ 0 = 0 ∧ ψ 1 = u ∧ ψ (N + 1) = 0 ∧
          ∀ n, E • ψ (n + 1) =
            V *ᵥ ψ (n + 1) + hopL t₁ μ θ *ᵥ ψ (n + 2) + hopR t₂ ν φ *ᵥ ψ n := by
  rw [det_pow_toBlocks₁₁_eq_zero_iff]; constructor
  · rintro ⟨u, hu, h0⟩
    exact ⟨u, hu, transferReconstructedState_zero _ u, transferReconstructedState_one _ u,
      by simpa [transferReconstructedState_succ] using h0,
      transferReconstructedState_recursion E ht₁ μ θ t₂ ν φ V u⟩
  · rintro ⟨u, hu, _, _, hN1, _⟩
    exact ⟨u, hu, by simpa [transferReconstructedState_succ] using hN1⟩

/-- Matrix polynomial recurrence `F₀ = 0₂`, `F₁ = I₂`, `F_{n+2} = A F_{n+1} + B F_n`. -/
def transferBlockRec (A B : Matrix (Fin 2) (Fin 2) ℂ) : ℕ → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 0 | 1 => 1 | n + 2 => A * transferBlockRec A B (n + 1) + B * transferBlockRec A B n

/-- Base case `F₀ = 0₂` of `transferBlockRec`. -/
@[simp] theorem transferBlockRec_zero (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    transferBlockRec A B 0 = 0 := by unfold transferBlockRec; rfl

/-- Initial case `F₁ = I₂` of `transferBlockRec`. -/
@[simp] theorem transferBlockRec_one (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    transferBlockRec A B 1 = 1 := by unfold transferBlockRec; rfl

/-- Step recurrence `F_{n+2} = A F_{n+1} + B F_n` of `transferBlockRec`. -/
@[simp] theorem transferBlockRec_succ_succ (A B : Matrix (Fin 2) (Fin 2) ℂ) (n : ℕ) :
    transferBlockRec A B (n + 2) =
      A * transferBlockRec A B (n + 1) + B * transferBlockRec A B n := by
  conv_lhs => unfold transferBlockRec

/-- Block formula `(fromBlocks A B 1 0)^(n+1) = fromBlocks F_{n+2} (F_{n+1} B) F_{n+1} (F_n B)`. -/
theorem fromBlocks_pow_succ_eq_transferBlockRec (A B : Matrix (Fin 2) (Fin 2) ℂ) (n : ℕ) :
    (fromBlocks A B (1 : Matrix (Fin 2) (Fin 2) ℂ) 0) ^ (n + 1) =
      fromBlocks (transferBlockRec A B (n + 2)) (transferBlockRec A B (n + 1) * B)
        (transferBlockRec A B (n + 1)) (transferBlockRec A B n * B) := by
  induction n with
  | zero => simp [pow_one]
  | succ k ih =>
    rw [pow_succ', ih, fromBlocks_multiply]
    congr 1 <;> simp [transferBlockRec_succ_succ, Matrix.add_mul, Matrix.mul_assoc]

/-- Exact block formula for `(fromBlocks A B 1 0) ^ N` for `N ≥ 1`. -/
theorem fromBlocks_pow_eq_transferBlockRec (A B : Matrix (Fin 2) (Fin 2) ℂ) {N : ℕ}
    (hN : 1 ≤ N) : (fromBlocks A B (1 : Matrix (Fin 2) (Fin 2) ℂ) 0) ^ N =
      fromBlocks (transferBlockRec A B (N + 1)) (transferBlockRec A B N * B)
        (transferBlockRec A B N) (transferBlockRec A B (N - 1) * B) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hN
  exact fromBlocks_pow_succ_eq_transferBlockRec A B k

/-- The `(1, 1)` block of `M(E)^N` equals `F_{N+1}(E)` generated by `transferBlockRec`. -/
theorem oneSiteTransfer_pow_toBlocks₁₁ (E t₁ : ℂ) (μ : SpinAxis) (θ t₂ : ℂ) (ν : SpinAxis)
    (φ : ℂ) (V : Matrix (Fin 2) (Fin 2) ℂ) (N : ℕ) :
    (oneSiteTransfer E t₁ μ θ t₂ ν φ V ^ N).toBlocks₁₁ =
      transferBlockRec ((hopL t₁ μ θ)⁻¹ * (E • 1 - V))
        (-((hopL t₁ μ θ)⁻¹ * hopR t₂ ν φ)) (N + 1) := by
  cases N with
  | zero => simp [pow_zero, ← fromBlocks_one]
  | succ k =>
    rw [oneSiteTransfer_eq, fromBlocks_pow_succ_eq_transferBlockRec, toBlocks_fromBlocks₁₁]

/-! ### Solvable orthogonal maximal non-Abelian limit -/

/-- Explicit transfer matrix `M_⊥(E)` in the orthogonal maximal non-Abelian limit `θ = φ = π/2`. -/
noncomputable def orthoMaxTransfer (E V₀ t₁ : ℂ) (μ : SpinAxis) (t₂ : ℂ) (ν : SpinAxis) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  fromBlocks (-(I * (E - V₀) / t₁) • pauliMat μ) (-(t₂ / t₁) • (pauliMat μ * pauliMat ν)) 1 0

/-- Definitional equation for `orthoMaxTransfer`. -/
theorem orthoMaxTransfer_def : orthoMaxTransfer = fun E V₀ t₁ μ t₂ ν =>
    fromBlocks (-(I * (E - V₀) / t₁) • pauliMat μ)
      (-(t₂ / t₁) • (pauliMat μ * pauliMat ν)) 1 0 := by unfold orthoMaxTransfer; rfl

/-- Reduction of `oneSiteTransfer` at `θ = φ = π / 2` and `V = V₀ I₂` to `orthoMaxTransfer`. -/
theorem oneSiteTransfer_orthoMax_eq (E V₀ t₁ : ℂ) (μ : SpinAxis) (t₂ : ℂ) (ν : SpinAxis) :
    oneSiteTransfer E t₁ μ (Real.pi / 2 : ℂ) t₂ ν (Real.pi / 2 : ℂ) (V₀ • 1) =
      orthoMaxTransfer E V₀ t₁ μ t₂ ν := by
  rw [oneSiteTransfer_eq, orthoMaxTransfer_def, hopL_inv, hopR_eq,
    show gaugeMatrix μ (-(Real.pi / 2 : ℂ)) = (-I) • pauliMat μ by
      rw [gaugeMatrix_eq_cos_add_sin, Complex.cos_neg, Complex.sin_neg, Complex.cos_pi_div_two,
        Complex.sin_pi_div_two]; module,
    show gaugeMatrix ν (Real.pi / 2 : ℂ) = I • pauliMat ν by
      rw [gaugeMatrix_eq_cos_add_sin, Complex.cos_pi_div_two, Complex.sin_pi_div_two]; module]
  congr 1
  · rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.mul_one, ← sub_smul, smul_smul, smul_smul, div_eq_mul_inv]; congr 1; ring
  · simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← neg_smul]; congr 1
    rw [show -(t₂ * I * (t₁⁻¹ * -I)) = (t₂ * t₁⁻¹) * I ^ 2 by ring, I_sq]; ring

/-- Hopping matrices at `θ = φ = π / 2` along `μ ≠ ν` fail to commute (`t₁, t₂ ≠ 0`). -/
theorem orthoMax_not_commute_hop {μ ν : SpinAxis} (hμν : μ ≠ ν) {t₁ t₂ : ℂ} (ht₁ : t₁ ≠ 0)
    (ht₂ : t₂ ≠ 0) : ¬Commute (hopL t₁ μ (Real.pi / 2 : ℂ)) (hopR t₂ ν (Real.pi / 2 : ℂ)) :=
  hopL_hopR_not_commute hμν ht₁ ht₂ (by simp [Complex.sin_pi_div_two])

/-- Reduced biquadratic polynomial `t₁² β⁴ + (E - V₀)² β² + t₂²` in the orthogonal limit. -/
theorem nonBlochQuartic_orthoMax {μ ν : SpinAxis} (hμν : μ ≠ ν) (E V₀ t₁ t₂ β : ℂ) :
    nonBlochQuartic t₁ μ (Real.pi / 2 : ℂ) t₂ ν (Real.pi / 2 : ℂ) (E - V₀) β =
      t₁ ^ 2 * β ^ 4 + (E - V₀) ^ 2 * β ^ 2 + t₂ ^ 2 := by
  rw [nonBlochQuartic_eq, SpinAxis.unitVecC_dot_unitVecC]
  simp [hμν, Complex.cos_pi_div_two, Complex.sin_pi_div_two]

/-- Characteristic determinant of `M_⊥(E)` for all `β : ℂ` (`t₁ ≠ 0`, `μ ≠ ν`). -/
theorem det_orthoMaxTransfer_sub_smul (E V₀ : ℂ) {t₁ : ℂ} (ht₁ : t₁ ≠ 0) {μ ν : SpinAxis}
    (hμν : μ ≠ ν) (t₂ β : ℂ) : (orthoMaxTransfer E V₀ t₁ μ t₂ ν - β • 1).det =
      (1 / t₁ ^ 2) * (t₁ ^ 2 * β ^ 4 + (E - V₀) ^ 2 * β ^ 2 + t₂ ^ 2) := by
  rw [← oneSiteTransfer_orthoMax_eq, det_oneSiteTransfer_sub_smul_scalar E V₀ ht₁,
    nonBlochQuartic_orthoMax hμν]

/-- Vieta relations `y₁ y₂ = (t₂ / t₁)²` and `y₁ + y₂ = -ε² / t₁²` (`t₁ > 0`). -/
theorem orthoQuadratic_vieta {t₁ : ℝ} (ht₁ : 0 < t₁) (t₂ : ℝ) (ε y₁ y₂ : ℂ)
    (hfac : ∀ y : ℂ, (t₁ : ℂ) ^ 2 * y ^ 2 + ε ^ 2 * y + (t₂ : ℂ) ^ 2 =
      (t₁ : ℂ) ^ 2 * (y - y₁) * (y - y₂)) :
    y₁ * y₂ = ((t₂ / t₁ : ℝ) : ℂ) ^ 2 ∧ y₁ + y₂ = -(ε ^ 2 / (t₁ : ℂ) ^ 2) := by
  have ht1c : (t₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht₁.ne'
  have h0 := hfac 0; have h1 := hfac 1
  refine ⟨by push_cast; field_simp [ht1c]; linear_combination -h0, ?_⟩
  have hsum : (t₁ : ℂ) ^ 2 * (y₁ + y₂) = -ε ^ 2 := by linear_combination h1 - h0
  field_simp [pow_ne_zero 2 ht1c]; linear_combination hsum

/-- Equal-modulus GBZ condition `‖y₁‖ = ‖y₂‖` fixes `‖y₁‖ = ‖y₂‖ = t₂ / t₁` and
`‖β‖ = √(t₂ / t₁)` when `β² = y₁`. -/
theorem orthoGBZ_modulus_eq {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) {y₁ y₂ β : ℂ}
    (hprod : y₁ * y₂ = ((t₂ / t₁ : ℝ) : ℂ) ^ 2) (heq : ‖y₁‖ = ‖y₂‖) (hβ : β ^ 2 = y₁) :
    ‖y₁‖ = t₂ / t₁ ∧ ‖y₂‖ = t₂ / t₁ ∧ ‖β‖ = Real.sqrt (t₂ / t₁) := by
  have hrp : 0 ≤ t₂ / t₁ := (div_pos ht₂ ht₁).le
  have hnorm : ‖y₁‖ * ‖y₁‖ = (t₂ / t₁) * (t₂ / t₁) := by
    calc ‖y₁‖ * ‖y₁‖ = ‖y₁‖ * ‖y₂‖ := congrArg (‖y₁‖ * ·) heq
      _ = ‖y₁ * y₂‖ := (norm_mul y₁ y₂).symm
      _ = (t₂ / t₁) * (t₂ / t₁) := by rw [hprod, norm_pow, Complex.norm_of_nonneg hrp, sq]
  have hy1 : ‖y₁‖ = t₂ / t₁ := by nlinarith [norm_nonneg y₁, hrp]
  exact ⟨hy1, heq.symm.trans hy1, (Real.sqrt_eq_iff_mul_self_eq hrp (norm_nonneg β)).mpr
    (by rw [← sq, ← norm_pow, hβ, hy1]) |>.symm⟩

/-- Thermodynamic OBC dispersion branch `E_±^{OBC}(k) = V₀ ± √(-2 t₁ t₂ cos(2 k))`. -/
noncomputable def orthoOBCDispersion (s V₀ : ℂ) (t₁ t₂ : ℝ) (k : ℂ) : ℂ :=
  V₀ + s * (-2 * (t₁ : ℂ) * (t₂ : ℂ) * Complex.cos (2 * k)) ^ ((2 : ℕ)⁻¹ : ℂ)

/-- Definitional equation for `orthoOBCDispersion`. -/
theorem orthoOBCDispersion_def : orthoOBCDispersion = fun (s V₀ : ℂ) (t₁ t₂ : ℝ) (k : ℂ) =>
    V₀ + s * (-2 * (t₁ : ℂ) * (t₂ : ℂ) * Complex.cos (2 * k)) ^ ((2 : ℕ)⁻¹ : ℂ) := by
  unfold orthoOBCDispersion; rfl

/-- Any GBZ Bloch factor `β = √(t₂ / t₁) e^{i k}` (`t₁, t₂, k : ℝ`) has modulus `√(t₂ / t₁)`. -/
theorem orthoGBZ_wavefactor_norm (t₁ t₂ : ℝ) (k : ℝ) :
    ‖(Real.sqrt (t₂ / t₁) : ℂ) * Complex.exp (I * k)‖ = Real.sqrt (t₂ / t₁) := by
  rw [norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _), mul_comm I (k : ℂ),
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Biquadratic equivalence on the orthogonal GBZ `β² = (t₂ / t₁) e^{2 i k}`. -/
theorem orthoBiquadratic_gbz_iff {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (E V₀ k β : ℂ)
    (hβ : β ^ 2 = ((t₂ / t₁ : ℝ) : ℂ) * Complex.exp (2 * I * k)) :
    (t₁ : ℂ) ^ 2 * β ^ 4 + (E - V₀) ^ 2 * β ^ 2 + (t₂ : ℂ) ^ 2 = 0 ↔
      (E - V₀) ^ 2 = -2 * (t₁ : ℂ) * (t₂ : ℂ) * Complex.cos (2 * k) := by
  have ht1c : (t₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht₁.ne'
  have ht2c : (t₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht₂.ne'
  have hcos : Complex.cos (2 * k) = (Complex.exp (2 * I * k) + Complex.exp (-(2 * I * k))) / 2 := by
    rw [Complex.cos, show 2 * k * I = 2 * I * k by ring, show -(2 * k) * I = -(2 * I * k) by ring]
  have hexp : Complex.exp (2 * I * k) * Complex.exp (-(2 * I * k)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hfac : (t₁ : ℂ) ^ 2 * β ^ 4 + (E - V₀) ^ 2 * β ^ 2 + (t₂ : ℂ) ^ 2 =
      ((t₂ : ℂ) / (t₁ : ℂ) * Complex.exp (2 * I * k)) *
        ((E - V₀) ^ 2 + 2 * (t₁ : ℂ) * (t₂ : ℂ) * Complex.cos (2 * k)) := by
    rw [show β ^ 4 = (β ^ 2) ^ 2 by ring, hβ, Complex.ofReal_div, hcos]
    have h1 : (t₁ : ℂ) ^ 2 * ((t₂ : ℂ) / (t₁ : ℂ) * Complex.exp (2 * I * k)) ^ 2 +
        (E - V₀) ^ 2 * ((t₂ : ℂ) / (t₁ : ℂ) * Complex.exp (2 * I * k)) + (t₂ : ℂ) ^ 2 =
        ((t₂ : ℂ) / (t₁ : ℂ) * Complex.exp (2 * I * k)) *
          ((E - V₀) ^ 2 + (t₂ : ℂ) * (t₁ : ℂ) * Complex.exp (2 * I * k)) + (t₂ : ℂ) ^ 2 * 1 := by
      field_simp [ht1c]; ring
    rw [h1, ← hexp]; field_simp [ht1c]; ring
  rw [hfac, mul_eq_zero, or_iff_right (mul_ne_zero (div_ne_zero ht2c ht1c) (Complex.exp_ne_zero _)),
    add_eq_zero_iff_eq_neg, show -(2 * (t₁ : ℂ) * (t₂ : ℂ) * Complex.cos (2 * k)) =
      -2 * (t₁ : ℂ) * (t₂ : ℂ) * Complex.cos (2 * k) by ring]

/-- Exact thermodynamic OBC continuum from `det [M_⊥(E) - β I₄] = 0` on the orthogonal GBZ. -/
theorem det_orthoMaxTransfer_gbz_iff_obcDispersion {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    {μ ν : SpinAxis} (hμν : μ ≠ ν) (E V₀ k β : ℂ)
    (hβ : β ^ 2 = ((t₂ / t₁ : ℝ) : ℂ) * Complex.exp (2 * I * k)) :
    (orthoMaxTransfer E V₀ t₁ μ t₂ ν - β • 1).det = 0 ↔
      E = orthoOBCDispersion 1 V₀ t₁ t₂ k ∨ E = orthoOBCDispersion (-1) V₀ t₁ t₂ k := by
  have ht1c : (t₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht₁.ne'
  rw [det_orthoMaxTransfer_sub_smul E V₀ ht1c hμν (t₂ : ℂ) β, mul_eq_zero, div_eq_zero_iff,
    or_iff_right (by simp [ht1c]), orthoBiquadratic_gbz_iff ht₁ ht₂ E V₀ k β hβ,
    show ((E - V₀) ^ 2 = -2 * (t₁ : ℂ) * (t₂ : ℂ) * Complex.cos (2 * k)) ↔
      (V₀ - E) ^ 2 - (-2 * (t₁ : ℂ) * (t₂ : ℂ) * Complex.cos (2 * k)) = 0 by
      rw [sub_eq_zero]; constructor <;> intro h <;> linear_combination h]
  exact sub_sq_eq_zero_iff_pm E V₀ _

/-- Orthogonal PBC dispersion branch `E_±^{PBC}(k) = V₀ ± i √(t₁² e^{2 i k} + t₂² e^{-2 i k})`. -/
noncomputable def orthoPBCDispersion (s V₀ t₁ t₂ k : ℂ) : ℂ :=
  V₀ + s * I * (t₁ ^ 2 * Complex.exp (2 * I * k) + t₂ ^ 2 * Complex.exp (-2 * I * k)) ^
    ((2 : ℕ)⁻¹ : ℂ)

/-- Definitional equation for `orthoPBCDispersion`. -/
theorem orthoPBCDispersion_def : orthoPBCDispersion = fun s V₀ t₁ t₂ k =>
    V₀ + s * I * (t₁ ^ 2 * Complex.exp (2 * I * k) + t₂ ^ 2 * Complex.exp (-2 * I * k)) ^
      ((2 : ℕ)⁻¹ : ℂ) := by unfold orthoPBCDispersion; rfl

/-- Exact PBC dispersion bands from `det [M_⊥(E) - e^{i k} I₄] = 0` (`t₁ ≠ 0`, `μ ≠ ν`). -/
theorem det_orthoMaxTransfer_pbc_iff_pbcDispersion (E V₀ : ℂ) {t₁ : ℂ} (ht₁ : t₁ ≠ 0)
    {μ ν : SpinAxis} (hμν : μ ≠ ν) (t₂ k : ℂ) :
    (orthoMaxTransfer E V₀ t₁ μ t₂ ν - Complex.exp (I * k) • 1).det = 0 ↔
      E = orthoPBCDispersion 1 V₀ t₁ t₂ k ∨ E = orthoPBCDispersion (-1) V₀ t₁ t₂ k := by
  rw [det_orthoMaxTransfer_sub_smul E V₀ ht₁ hμν t₂ (Complex.exp (I * k)), mul_eq_zero,
    div_eq_zero_iff, or_iff_right (by simp [ht₁])]
  have hexp2 : Complex.exp (I * k) ^ 2 = Complex.exp (2 * I * k) := by
    rw [← Complex.exp_nat_mul]; congr 1; ring
  have hneg : Complex.exp (2 * I * k) * Complex.exp (-2 * I * k) = 1 := by
    rw [← Complex.exp_add, show 2 * I * k + -2 * I * k = 0 by ring, Complex.exp_zero]
  have hfac : t₁ ^ 2 * Complex.exp (I * k) ^ 4 + (E - V₀) ^ 2 * Complex.exp (I * k) ^ 2 + t₂ ^ 2 =
      Complex.exp (2 * I * k) * ((E - V₀) ^ 2 +
        (t₁ ^ 2 * Complex.exp (2 * I * k) + t₂ ^ 2 * Complex.exp (-2 * I * k))) := by
    rw [show Complex.exp (I * k) ^ 4 = (Complex.exp (I * k) ^ 2) ^ 2 by ring, hexp2, sq]
    linear_combination -t₂ ^ 2 * hneg
  rw [hfac, mul_eq_zero, or_iff_right (Complex.exp_ne_zero _)]
  exact sub_sq_add_eq_zero_iff_pm_I E V₀ _

/-- Agreement between `nonBlochPBCBranch` (`μ ≠ ν`, `θ = φ = π/2`) and `orthoPBCDispersion`. -/
theorem nonBlochPBCBranch_orthoMax_iff (E V₀ t₁ : ℂ) {μ ν : SpinAxis} (hμν : μ ≠ ν) (t₂ k : ℂ) :
    (E = nonBlochPBCBranch 1 V₀ t₁ μ (Real.pi / 2 : ℂ) t₂ ν (Real.pi / 2 : ℂ) k ∨
      E = nonBlochPBCBranch (-1) V₀ t₁ μ (Real.pi / 2 : ℂ) t₂ ν (Real.pi / 2 : ℂ) k) ↔
      (E = orthoPBCDispersion 1 V₀ t₁ t₂ k ∨ E = orthoPBCDispersion (-1) V₀ t₁ t₂ k) := by
  rw [← det_nonBlochH_pbc_eq_zero_iff, det_nonBlochH_sub_scalar, nonBlochH0_eq,
    Complex.cos_pi_div_two, nonBlochHVec_dot_self_of_ne_axis hμν t₁ (Real.pi / 2 : ℂ) t₂
      (Real.pi / 2 : ℂ) (Complex.exp_ne_zero _), Complex.sin_pi_div_two,
    show Complex.exp (I * k) ^ 2 = Complex.exp (2 * I * k) by
      rw [← Complex.exp_nat_mul]; congr 1; ring,
    show (Complex.exp (I * k))⁻¹ ^ 2 = Complex.exp (-2 * I * k) by
      rw [← Complex.exp_neg, ← Complex.exp_nat_mul]; congr 1; ring,
    show (V₀ + t₁ * Complex.exp (I * k) * 0 + t₂ * (Complex.exp (I * k))⁻¹ * 0 - E) ^ 2 -
        (-t₁ ^ 2 * Complex.exp (2 * I * k) * 1 ^ 2 - t₂ ^ 2 * Complex.exp (-2 * I * k) * 1 ^ 2) =
      (E - V₀) ^ 2 + (t₁ ^ 2 * Complex.exp (2 * I * k) + t₂ ^ 2 * Complex.exp (-2 * I * k)) by
        ring]
  exact sub_sq_add_eq_zero_iff_pm_I E V₀ _

/-- Non-Abelian benchmark (`L = J_L exp(i θ_L σ_y)`, `R = J_R exp(i θ_R σ_x)`): non-commutativity
whenever `J_L J_R sin θ_L sin θ_R ≠ 0`. -/
theorem benchmark_nonCommute_hop {J_L J_R θ_L θ_R : ℂ} (hL : J_L ≠ 0) (hR : J_R ≠ 0)
    (hsin : Complex.sin θ_L * Complex.sin θ_R ≠ 0) :
    ¬Commute (hopL J_L .y θ_L) (hopR J_R .x θ_R) := hopL_hopR_not_commute (by decide) hL hR hsin

/-- At `θ_L = θ_R = π / 2`, the benchmark transfer matrix reduces to `orthoMaxTransfer`. -/
theorem benchmark_orthoMax_eq (E V₀ J_L J_R : ℂ) :
    oneSiteTransfer E J_L .y (Real.pi / 2 : ℂ) J_R .x (Real.pi / 2 : ℂ) (V₀ • 1) =
      orthoMaxTransfer E V₀ J_L .y J_R .x := oneSiteTransfer_orthoMax_eq E V₀ J_L .y J_R .x

end Papers.arxiv_2610_40317
