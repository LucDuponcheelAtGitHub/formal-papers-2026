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
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2603_24604.DFT
import Mathlib.Tactic

/-!
# Analog Computing with Hybrid Couplers and Phase Shifters: DFT Circuit Examples

This module formalizes Section VI of
*"Analog Computing with Hybrid Couplers and Phase Shifters"* by Matteo Nerini, Xuekang Liu, and
Bruno Clerckx (`arXiv:2603.24604v2`), in Lean with standard Lean axioms.

## Main declarations
- `dftPerm_one_zero`, `dftPerm_one_one`, `dftDiag_one_one`, `dftMatrix_two_eq_F2`: Explicit
  layered decomposition $\mathbf{F}_2 = \mathbf{I}_2 \tilde{\mathbf{D}}_2 \mathbf{I}_2$
  (`eq:F2`).
- `dft2Stage1Scattering`, `dft2Stage3Scattering`, `dft2CircuitScattering`,
  `isImplementableNetwork_dft2Circuit`, `dft2Circuit_transmission_mul`,
  `dft2CircuitScattering_eq`, `dft2Circuit_milac_computes`: Explicit three-stage microwave circuit
  computing $\mathbf{F}_2$ (`figs/fig-DFT2-v1.pdf`).
- `dftPerm_two_zero`, `dftPerm_two_one`, `dftPerm_two_two`, `dftDiag_two_one`, `dftDiag_two_two`,
  `dftMatrix_four_eq_F4`, `dftMatrix_four_from_two`, `dftDiag_two_one_layerBlockDiag`,
  `dftDiag_two_two_layerBlockDiag`, `dft4_layer1_synthesis`, `dft4_layer2_synthesis`,
  `dftCouplerStageScattering`, `dft4Layer1Scattering`, `dft4Layer2Scattering`,
  `dft4CircuitScattering`, `isImplementableNetwork_dft4Circuit`, `dft4CircuitScattering_eq`,
  `dft4Circuit_milac_computes`: Explicit decomposition, layer phase parameters, and circuit
  synthesis for $\mathbf{F}_4$ (`eq:F4`, `figs/fig-DFT4-v1.pdf`).
- `dftPerm_three_zero`, `dftPerm_three_one`, `dftPerm_three_two`, `dftPerm_three_three`,
  `dftDiag_three_one`, `dftDiag_three_two`, `dftDiag_three_three`, `dftMatrix_eight_eq_F8`,
  `dftMatrix_eight_from_four`: Explicit layered decomposition of $\mathbf{F}_8$ (`eq:F8`).
- `dftPerm_four_zero`, `dftPerm_four_one`, `dftPerm_four_two`, `dftPerm_four_three`,
  `dftPerm_four_four`, `dftDiag_four_one`, `dftDiag_four_two`, `dftDiag_four_three`,
  `dftDiag_four_four`, `dftMatrix_sixteen_eq_F16`, `dftMatrix_sixteen_from_eight`: Explicit
  layered decomposition of $\mathbf{F}_{16}$ (`eq:F16`).
- `dftCouplerCount_examples`, `dftCouplerCount_eq_logb`: Concrete coupler counts $(1, 4, 12, 32)$
  and the scaling identity $C^{\mathrm{DFT}} = \frac{N}{2}\log_2 N$ (`main.tex:1099`).

## Source correspondence
- Section VI, Eq. (`eq:F2`), `figs/fig-DFT2-v1.pdf`:
  `dftPerm_one_zero`, `dftPerm_one_one`, `dftDiag_one_one`, `dftMatrix_two_eq_F2`,
  `dft2Stage1Scattering`, `dft2Stage3Scattering`, `dft2CircuitScattering`,
  `isImplementableNetwork_dft2Circuit`, `dft2Circuit_transmission_mul`,
  `dft2CircuitScattering_eq`, `dft2Circuit_milac_computes`.
- Section VI, Eq. (`eq:F4`), `figs/fig-DFT4-v1.pdf`: `dftMatrix_four_eq_F4`,
  `dftMatrix_four_from_two`, `dftDiag_two_one_layerBlockDiag`, `dftDiag_two_two_layerBlockDiag`,
  `dft4_layer1_synthesis`, `dft4_layer2_synthesis`, `dft4CircuitScattering`,
  `isImplementableNetwork_dft4Circuit`, `dft4CircuitScattering_eq`, `dft4Circuit_milac_computes`.
- Section VI, Eq. (`eq:F8`): `dftMatrix_eight_eq_F8`, `dftMatrix_eight_from_four`.
- Section VI, Eq. (`eq:F16`): `dftMatrix_sixteen_eq_F16`, `dftMatrix_sixteen_from_eight`.
- Section VI (`main.tex:1099`): `dftCouplerCount_examples`, `dftCouplerCount_eq_logb`.

## Formalization Notes
None.
-/
@[expose] public section
namespace Papers.arxiv_2603_24604

open Matrix
open scoped Matrix Kronecker

private theorem kronIdPow_refl' (L : ℕ) (A : Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) ℂ) :
    kronIdPow (le_refl L) A = A := by
  rw [kronIdPow_def]
  have hpow : 2 ^ (L - L) = 1 := by simp
  have he : 2 ^ (L - L) * 2 ^ L = 2 ^ L := by rw [← pow_add, Nat.sub_add_cancel (le_refl L)]
  have h0 : ∀ x : Fin (2 ^ (L - L)), x.val = 0 := fun x ↦ by
    have hlt : x.val < 1 := hpow ▸ x.isLt; omega
  ext i k; simp only [castDim_apply, kroneckerFin_apply]
  rw [show (Fin.cast he.symm i).divNat = (Fin.cast he.symm k).divNat from
      Fin.ext ((h0 _).trans (h0 _).symm), Matrix.one_apply_eq, one_mul,
    show (Fin.cast he.symm i).modNat = i from Fin.ext (Nat.mod_eq_of_lt i.isLt),
    show (Fin.cast he.symm k).modNat = k from Fin.ext (Nat.mod_eq_of_lt k.isLt)]

private theorem kronIdPow_one' {L m : ℕ} (h : m ≤ L) :
    kronIdPow h (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) = 1 := by
  rw [kronIdPow_def, kroneckerFin_one, castDim_one]

private theorem kronIdPow_eq_kroneckerFin {L m k : ℕ} (h : m ≤ L) (hk : 2 ^ (L - m) = k)
    (hL : k * 2 ^ m = 2 ^ L) (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) :
    kronIdPow h A = castDim hL (kroneckerFin (1 : Matrix (Fin k) (Fin k) ℂ) A) := by
  rw [kronIdPow_def]; subst hk; rfl

private theorem kroneckerFin_one_mul' {K N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    kroneckerFin (1 : Matrix (Fin K) (Fin K) ℂ) (A * B) =
      kroneckerFin (1 : Matrix (Fin K) (Fin K) ℂ) A *
        kroneckerFin (1 : Matrix (Fin K) (Fin K) ℂ) B := by
  rw [kroneckerFin_mul, Matrix.mul_one]

private theorem oddEvenPerm_pow_one : oddEvenPerm (2 ^ 1) = 1 := oddEvenPerm_two

private theorem oddEvenPerm_pow_succ_zero : oddEvenPerm (2 ^ (0 + 1)) = 1 := oddEvenPerm_two

private theorem exp_neg_I_mul_pi_div_two' :
    Complex.exp (-Complex.I * (Real.pi / 2 : ℂ)) = -Complex.I := by
  have h : -Complex.I * (Real.pi / 2 : ℂ) = -((Real.pi / 2 : ℂ) * Complex.I) := by ring
  rw [h, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]

private theorem three_pi_div_two_mem_Ico : 3 * Real.pi / 2 ∈ Set.Ico 0 (2 * Real.pi) :=
  ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

private theorem pi_div_two_mem_Ico : Real.pi / 2 ∈ Set.Ico 0 (2 * Real.pi) :=
  ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

private theorem zero_mem_Ico_two_pi : (0 : ℝ) ∈ Set.Ico 0 (2 * Real.pi) :=
  ⟨le_rfl, by linarith [Real.pi_pos]⟩

private theorem layerBlockDiag_zero_right {C : ℕ} (θ₁₁ θ₁₂ θ₂₁ : Fin C → ℝ) :
    layerBlockDiag C 0 (Nat.add_zero (2 * C)) θ₁₁ θ₁₂ θ₂₁ Fin.elim0 =
      blockDiagTwo C (fun c ↦ couplerPhaseBlock (θ₁₁ c) (θ₁₂ c) (θ₂₁ c)) := by
  rw [layerBlockDiag_def]
  ext i k
  have hi : i.val < 2 * C := i.isLt
  have hk : k.val < 2 * C := k.isLt
  simp [castDim_apply, diagBlock_apply, hi, hk]

private theorem blockDiagTwo_two (B : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) :
    blockDiagTwo 2 B = diagBlock (B 0) (B 1) := by
  ext i k
  fin_cases i <;> fin_cases k <;> simp [blockDiagTwo_apply, diagBlock_apply]

/-! ### Two-Point DFT Example -/

/-- The initial permutation factor for the two-point DFT is the $2 \times 2$ identity. -/
theorem dftPerm_one_zero : dftPerm 1 0 = 1 := by
  rw [dftPerm_zero, dftPermZero_succ, dftPermZero_zero, kroneckerFin_one, castDim_one,
    oddEvenPerm_pow_succ_zero, Matrix.mul_one]

/-- The final permutation factor for the two-point DFT is the $2 \times 2$ identity. -/
theorem dftPerm_one_one : dftPerm 1 1 = 1 := by
  rw [dftPerm_self (le_refl 1)]; exact oddEvenPerm_two

/-- The single butterfly diagonal layer for the two-point DFT is $\tilde{\mathbf{D}}_2$. -/
theorem dftDiag_one_one : dftDiag 1 1 = dftLayerBlock 2 :=
  dftDiag_self (le_refl 1)

/-- Layered decomposition $\mathbf{F}_2 = \mathbf{I}_2 \tilde{\mathbf{D}}_2 \mathbf{I}_2$ of the
$2 \times 2$ DFT matrix. -/
theorem dftMatrix_two_eq_F2 : Matrix.dftMatrix 2 = 1 * dftLayerBlock 2 * 1 := by
  change Matrix.dftMatrix (2 ^ 1) = 1 * dftLayerBlock 2 * 1
  rw [dftMatrix_eq_alternatingLayerProd 1 (le_refl 1), alternatingLayerProd_one,
    dftPerm_one_one, dftDiag_one_one, dftPerm_one_zero]

/-- Input stage of the two-point DFT microwave circuit: parallel interconnection of an ideal
two-port interconnection and a $\pi/2$ phase shifter. -/
noncomputable def dft2Stage1Scattering : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  parallelScattering interconnectionScattering (phaseShifterScattering (Real.pi / 2))

theorem dft2Stage1Scattering_def :
    dft2Stage1Scattering =
      parallelScattering interconnectionScattering (phaseShifterScattering (Real.pi / 2)) := rfl

/-- Output stage of the two-point DFT microwave circuit: parallel interconnection of a
$3\pi/2$ (equivalently $-\pi/2$) phase shifter and an ideal two-port interconnection. -/
noncomputable def dft2Stage3Scattering : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  parallelScattering (phaseShifterScattering (3 * Real.pi / 2)) interconnectionScattering

theorem dft2Stage3Scattering_def :
    dft2Stage3Scattering =
      parallelScattering (phaseShifterScattering (3 * Real.pi / 2))
        interconnectionScattering := rfl

/-- Equivalence of the output stage phase shifter $3\pi/2$ with $-\pi/2$ by $2\pi$-periodicity. -/
theorem dft2Stage3Scattering_eq_neg_pi_div_two :
    dft2Stage3Scattering =
      parallelScattering (phaseShifterScattering (-Real.pi / 2)) interconnectionScattering := by
  rw [dft2Stage3Scattering_def,
    show (3 * Real.pi / 2 : ℝ) = -Real.pi / 2 + 2 * Real.pi by ring,
    phaseShifterScattering_add_two_pi]

/-- Explicit four-port microwave circuit implementing the $2 \times 2$ DFT as the series
connection of `dft2Stage1Scattering`, `hybridCouplerScattering`, and `dft2Stage3Scattering`. -/
noncomputable def dft2CircuitScattering : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  seriesScattering (seriesScattering dft2Stage1Scattering hybridCouplerScattering)
    dft2Stage3Scattering

theorem dft2CircuitScattering_def :
    dft2CircuitScattering =
      seriesScattering (seriesScattering dft2Stage1Scattering hybridCouplerScattering)
        dft2Stage3Scattering := rfl

/-- The explicit four-port two-point DFT circuit is implementable with hybrid couplers and phase
shifters. -/
theorem isImplementableNetwork_dft2Circuit : IsImplementableNetwork dft2CircuitScattering := by
  rw [dft2CircuitScattering_def, dft2Stage1Scattering_def, dft2Stage3Scattering_def]
  exact IsImplementableNetwork.series
    (IsImplementableNetwork.series
      (IsImplementableNetwork.parallel IsImplementableNetwork.interconnection
        (IsImplementableNetwork.phaseShifter (Real.pi / 2) pi_div_two_mem_Ico))
      IsImplementableNetwork.hybridCoupler)
    (IsImplementableNetwork.parallel
      (IsImplementableNetwork.phaseShifter (3 * Real.pi / 2) three_pi_div_two_mem_Ico)
      IsImplementableNetwork.interconnection)

/-- Direct $2 \times 2$ transmission matrix product for the three stages of the two-point DFT
circuit, yielding $\mathbf{F}_2$. -/
theorem dft2Circuit_transmission_mul :
    Matrix.of ![![Complex.exp (-Complex.I * (Real.pi / 2 : ℂ)), 0], ![0, 1]] *
        ((1 / (Real.sqrt 2 : ℂ)) • Matrix.of ![![Complex.I, 1], ![1, Complex.I]]) *
        Matrix.of ![![1, 0], ![0, Complex.exp (Complex.I * (Real.pi / 2 : ℂ))]] =
      (1 / (Real.sqrt 2 : ℂ)) • Matrix.of ![![1, 1], ![1, -1]] := by
  have h1 : Complex.exp (Complex.I * (Real.pi / 2 : ℂ)) = Complex.I := by
    rw [mul_comm]; exact Complex.exp_pi_div_two_mul_I
  have h2 : Complex.exp (-Complex.I * (Real.pi / 2 : ℂ)) = -Complex.I :=
    exp_neg_I_mul_pi_div_two'
  rw [h1, h2]
  ext i k
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.mul_apply, Fin.sum_univ_two]
  change _ = (1 / (Real.sqrt 2 : ℂ)) * ![![1, 1], ![1, -1]] i k
  fin_cases i <;> fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_mul, add_zero,
      zero_add, mul_one, one_mul, neg_mul, mul_neg]
  · rw [mul_left_comm, Complex.I_mul_I]; ring
  · rw [mul_right_comm, Complex.I_mul_I]; ring
  · rw [mul_assoc, Complex.I_mul_I]; ring

private theorem dft2Stage1Scattering_eq_matchedReciprocal :
    dft2Stage1Scattering =
      matchedReciprocalScattering
        (Matrix.of ![![1, 0], ![0, Complex.exp (Complex.I * (Real.pi / 2 : ℂ))]]) := by
  rw [dft2Stage1Scattering_def, interconnectionScattering_eq_matchedReciprocal,
    phaseShifterScattering_eq_matchedReciprocal, parallelScattering_matchedReciprocalScattering]
  congr 1; ext i k
  fin_cases i <;> fin_cases k <;>
    simp [diagBlock_apply, interconnectionTransmission_def, phaseShifterTransmission_apply]

private theorem dft2Stage3Scattering_eq_matchedReciprocal :
    dft2Stage3Scattering =
      matchedReciprocalScattering
        (Matrix.of ![![Complex.exp (-Complex.I * (Real.pi / 2 : ℂ)), 0], ![0, 1]]) := by
  rw [dft2Stage3Scattering_eq_neg_pi_div_two, phaseShifterScattering_eq_matchedReciprocal,
    interconnectionScattering_eq_matchedReciprocal,
    parallelScattering_matchedReciprocalScattering]
  congr 1; ext i k
  fin_cases i <;> fin_cases k <;>
    simp [diagBlock_apply, interconnectionTransmission_def, phaseShifterTransmission_apply]
  congr 1; ring

/-- The explicit three-stage microwave circuit `dft2CircuitScattering` has the matched
reciprocal scattering matrix of $\mathbf{F}_2$. -/
theorem dft2CircuitScattering_eq :
    dft2CircuitScattering = matchedReciprocalScattering (Matrix.dftMatrix 2) := by
  rw [dft2CircuitScattering_def, dft2Stage1Scattering_eq_matchedReciprocal,
    dft2Stage3Scattering_eq_matchedReciprocal, hybridCouplerScattering_eq_matchedReciprocal,
    seriesScattering_matchedReciprocalScattering, seriesScattering_matchedReciprocalScattering,
    ← Matrix.mul_assoc, hybridCouplerTransmission_def]
  change matchedReciprocalScattering
      (Matrix.of ![![Complex.exp (-Complex.I * (Real.pi / 2 : ℂ)), 0], ![0, 1]] *
        ((1 / (Real.sqrt 2 : ℂ)) • Matrix.of ![![Complex.I, 1], ![1, Complex.I]]) *
        Matrix.of ![![1, 0], ![0, Complex.exp (Complex.I * (Real.pi / 2 : ℂ))]]) =
    matchedReciprocalScattering (Matrix.dftMatrix 2)
  rw [dft2Circuit_transmission_mul, dftMatrix_two]
  rfl

/-- The explicit four-port two-point DFT circuit is implementable and computes
$\mathbf{v}_2 = \frac{1}{2} \mathbf{F}_2 \mathbf{u}$ in the MiLAC model. -/
theorem dft2Circuit_milac_computes {Z₀ : ℂ} (hZ₀ : Z₀ ≠ 0)
    {v₁ v₂ i₁ i₂ a₁ a₂ b₁ b₂ u : Fin 2 → ℂ}
    (hv₁ : v₁ = portVoltage a₁ b₁) (hi₁ : i₁ = portCurrent Z₀ a₁ b₁)
    (hOhm₁ : v₁ = u - Z₀ • i₁) (hv₂ : v₂ = portVoltage a₂ b₂)
    (hi₂ : i₂ = portCurrent Z₀ a₂ b₂) (hOhm₂ : v₂ = -(Z₀ • i₂))
    (hS : Sum.elim b₁ b₂ = dft2CircuitScattering.mulVec (Sum.elim a₁ a₂)) :
    IsImplementableNetwork dft2CircuitScattering ∧
      v₂ = (2 : ℂ)⁻¹ • (Matrix.dftMatrix 2).mulVec u := by
  refine ⟨isImplementableNetwork_dft2Circuit, ?_⟩
  rw [dft2CircuitScattering_eq] at hS
  simpa [← transmissionMatrix_def, transmissionMatrix_matchedReciprocalScattering] using
    milac_outputVoltage_eq hZ₀ (matchedReciprocalScattering (Matrix.dftMatrix 2))
      hv₁ hi₁ hOhm₁ hv₂ hi₂ hOhm₂ hS

/-! ### Four-Point DFT Example -/

/-- Explicit initial permutation $\mathbf{P}_0 = \tilde{\mathbf{P}}_4$ for $L = 2$. -/
theorem dftPerm_two_zero : dftPerm 2 0 = oddEvenPerm 4 := by
  rw [dftPerm_zero, dftPermZero_succ 1, dftPermZero_succ 0, dftPermZero_zero, kroneckerFin_one,
    castDim_one, oddEvenPerm_pow_succ_zero, Matrix.mul_one, kroneckerFin_one, castDim_one,
    Matrix.one_mul]
  rfl

/-- Explicit middle permutation $\mathbf{P}_1 = \tilde{\mathbf{P}}_4^T$ for $L = 2$. -/
theorem dftPerm_two_one : dftPerm 2 1 = (oddEvenPerm 4)ᵀ := by
  rw [dftPerm_of_lt (by norm_num) (by norm_num : 1 < 2), kronIdPow_refl',
    oddEvenPerm_pow_one, kronIdPow_one', Matrix.mul_one]
  rfl

/-- Explicit final permutation $\mathbf{P}_2 = \tilde{\mathbf{P}}_4$ for $L = 2$. -/
theorem dftPerm_two_two : dftPerm 2 2 = oddEvenPerm 4 :=
  dftPerm_self (by norm_num)

/-- Explicit first diagonal layer $\mathbf{D}_1 = \mathbf{I}_2 \otimes \tilde{\mathbf{D}}_2$
for $L = 2$. -/
theorem dftDiag_two_one :
    dftDiag 2 1 = kroneckerFin (1 : Matrix (Fin 2) (Fin 2) ℂ) (dftLayerBlock 2) := by
  rw [dftDiag_of_mem (by norm_num) (by norm_num : 1 ≤ 2),
    kronIdPow_eq_kroneckerFin (L := 2) (m := 1) (k := 2) (by norm_num) rfl rfl, castDim_rfl]
  rfl

/-- Explicit second diagonal layer $\mathbf{D}_2 = \tilde{\mathbf{D}}_4$ for $L = 2$. -/
theorem dftDiag_two_two : dftDiag 2 2 = dftLayerBlock 4 :=
  dftDiag_self (by norm_num)

/-- Layered decomposition
$\mathbf{F}_4 = \tilde{\mathbf{P}}_4 \tilde{\mathbf{D}}_4 \tilde{\mathbf{P}}_4^T
(\mathbf{I}_2 \otimes \tilde{\mathbf{D}}_2) \tilde{\mathbf{P}}_4$. -/
theorem dftMatrix_four_eq_F4 :
    Matrix.dftMatrix 4 =
      oddEvenPerm 4 * dftLayerBlock 4 * (oddEvenPerm 4)ᵀ *
        kroneckerFin (1 : Matrix (Fin 2) (Fin 2) ℂ) (dftLayerBlock 2) * oddEvenPerm 4 := by
  change Matrix.dftMatrix (2 ^ 2) = _
  rw [dftMatrix_eq_alternatingLayerProd 2 (by norm_num), alternatingLayerProd_succ,
    alternatingLayerProd_one, dftPerm_two_two, dftDiag_two_two, dftPerm_two_one, dftDiag_two_one,
    dftPerm_two_zero]
  simp only [Matrix.mul_assoc]

/-- Alternative derivation of the $4 \times 4$ DFT decomposition from the recursive identity
for $\mathbf{F}_4$ and the $2 \times 2$ decomposition. -/
theorem dftMatrix_four_from_two :
    Matrix.dftMatrix 4 =
      oddEvenPerm 4 * dftLayerBlock 4 * (oddEvenPerm 4)ᵀ *
        kroneckerFin (1 : Matrix (Fin 2) (Fin 2) ℂ) (dftLayerBlock 2) * oddEvenPerm 4 := by
  change Matrix.dftMatrix (2 ^ (1 + 1)) = _
  have hF2 : Matrix.dftMatrix (2 ^ 1) = 1 * dftLayerBlock 2 * 1 := dftMatrix_two_eq_F2
  rw [dftMatrix_pow_two_succ 1, castDim_rfl, hF2, Matrix.one_mul, Matrix.mul_one]
  rfl

/-- Layer block-diagonal parameterization of $\mathbf{D}_1$ for $N = 4$, showing zero phase
offsets $\theta_{1,c,11} = \theta_{1,c,12} = \theta_{1,c,21} = 0$. -/
theorem dftDiag_two_one_layerBlockDiag :
    dftDiag 2 1 =
      layerBlockDiag 2 0 rfl (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) Fin.elim0 := by
  rw [dftDiag_eq_layerBlockDiag 2 1 (by norm_num) (by norm_num)]
  have hfun : (fun c : Fin (2 ^ (2 - 1)) ↦
      -2 * Real.pi * ((c.val % 2 ^ (1 - 1) : ℕ) : ℝ) / (2 ^ 1 : ℝ)) = fun _ ↦ 0 := by
    ext c; simp [Nat.mod_one]
  rw [hfun]
  rfl

/-- Layer block-diagonal parameterization of $\mathbf{D}_2$ for $N = 4$, showing
$\theta_{2,0,12} = 0$ and $\theta_{2,1,12} = -\pi/2$. -/
theorem dftDiag_two_two_layerBlockDiag :
    dftDiag 2 2 =
      layerBlockDiag 2 0 rfl (fun _ ↦ 0) ![0, -Real.pi / 2] (fun _ ↦ 0) Fin.elim0 := by
  rw [dftDiag_eq_layerBlockDiag 2 2 (by norm_num) (by norm_num)]
  have hfun : (fun c : Fin (2 ^ (2 - 1)) ↦
      -2 * Real.pi * ((c.val % 2 ^ (2 - 1) : ℕ) : ℝ) / (2 ^ 2 : ℝ)) = ![0, -Real.pi / 2] := by
    ext c; fin_cases c <;> simp [neg_div]; ring
  rw [hfun]
  rfl

/-- Microwave coupler-phase synthesis of the first diagonal layer $\mathbf{D}_1$ for $N = 4$,
with $\alpha = 0$, $\beta_{1,c} = \pi/2$, and $\gamma = -\pi/2$. -/
theorem dft4_layer1_synthesis :
    dftDiag 2 1 =
      blockDiagTwo 2 (fun _ ↦
        diagBlock (phaseShifterTransmission (-Real.pi / 2)) interconnectionTransmission *
          hybridCouplerTransmission *
          diagBlock (phaseShifterTransmission 0) (phaseShifterTransmission (Real.pi / 2))) := by
  rw [dftDiag_two_one_layerBlockDiag, layerBlockDiag_zero_right]
  refine congrArg (blockDiagTwo 2) (funext fun c ↦ ?_)
  have hc := dftCouplerBlock_synthesis 1 c.val
  simpa [Nat.mod_one] using hc.symm

/-- Microwave coupler-phase synthesis of the second diagonal layer $\mathbf{D}_2$ for $N = 4$,
with $\alpha = 0$, $\beta_{2,0} = \pi/2$, $\beta_{2,1} = 0$, and $\gamma = -\pi/2$. -/
theorem dft4_layer2_synthesis :
    dftDiag 2 2 =
      blockDiagTwo 2 (fun c ↦
        diagBlock (phaseShifterTransmission (-Real.pi / 2)) interconnectionTransmission *
          hybridCouplerTransmission *
          diagBlock (phaseShifterTransmission 0)
            (phaseShifterTransmission (![Real.pi / 2, 0] c))) := by
  rw [dftDiag_two_two_layerBlockDiag, layerBlockDiag_zero_right]
  refine congrArg (blockDiagTwo 2) (funext fun c ↦ ?_)
  have hc := dftCouplerBlock_synthesis 2 c.val
  fin_cases c
  · simpa using hc.symm
  · have hsub : Real.pi / 2 - 2 * Real.pi * ((1 % 2 ^ (2 - 1) : ℕ) : ℝ) / (2 ^ 2 : ℝ) = 0 := by
      norm_num; ring
    have h12 : -2 * Real.pi * ((1 % 2 ^ (2 - 1) : ℕ) : ℝ) / (2 ^ 2 : ℝ) = -Real.pi / 2 := by
      norm_num; ring
    rw [hsub, h12] at hc
    simpa [Fin.isValue] using hc.symm

/-- Four-port coupler-phase subnetwork with $\alpha = 0$, input phase $\beta$, and output phase
$3\pi/2$ (representing $-\pi/2$). -/
noncomputable def dftCouplerStageScattering (β : ℝ) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  seriesScattering
    (seriesScattering
      (parallelScattering (phaseShifterScattering 0) (phaseShifterScattering β))
      hybridCouplerScattering)
    (parallelScattering (phaseShifterScattering (3 * Real.pi / 2)) interconnectionScattering)

theorem dftCouplerStageScattering_def (β : ℝ) :
    dftCouplerStageScattering β =
      seriesScattering
        (seriesScattering
          (parallelScattering (phaseShifterScattering 0) (phaseShifterScattering β))
          hybridCouplerScattering)
        (parallelScattering (phaseShifterScattering (3 * Real.pi / 2))
          interconnectionScattering) := rfl

private theorem isImplementableNetwork_dftCouplerStage {β : ℝ}
    (hβ : β ∈ Set.Ico 0 (2 * Real.pi)) :
    IsImplementableNetwork (dftCouplerStageScattering β) := by
  rw [dftCouplerStageScattering_def]
  exact IsImplementableNetwork.series
    (IsImplementableNetwork.series
      (IsImplementableNetwork.parallel
        (IsImplementableNetwork.phaseShifter 0 zero_mem_Ico_two_pi)
        (IsImplementableNetwork.phaseShifter β hβ))
      IsImplementableNetwork.hybridCoupler)
    (IsImplementableNetwork.parallel
      (IsImplementableNetwork.phaseShifter (3 * Real.pi / 2) three_pi_div_two_mem_Ico)
      IsImplementableNetwork.interconnection)

private theorem dftCouplerStageScattering_eq (β : ℝ) :
    dftCouplerStageScattering β =
      matchedReciprocalScattering (couplerPhaseBlock 0 (β - Real.pi / 2) 0) := by
  rw [dftCouplerStageScattering_def,
    show (3 * Real.pi / 2 : ℝ) = -Real.pi / 2 + 2 * Real.pi by ring,
    phaseShifterScattering_add_two_pi, phaseShifterScattering_eq_matchedReciprocal,
    phaseShifterScattering_eq_matchedReciprocal, phaseShifterScattering_eq_matchedReciprocal,
    interconnectionScattering_eq_matchedReciprocal, hybridCouplerScattering_eq_matchedReciprocal,
    parallelScattering_matchedReciprocalScattering,
    parallelScattering_matchedReciprocalScattering,
    seriesScattering_matchedReciprocalScattering, seriesScattering_matchedReciprocalScattering,
    ← Matrix.mul_assoc]
  have h := couplerPhaseBlock_synthesis 0 (β - Real.pi / 2) 0
  have h1 : (0 - 0 - Real.pi / 2 : ℝ) = -Real.pi / 2 := by ring
  have h2 : (Real.pi / 2 - 0 + (β - Real.pi / 2) + 0 : ℝ) = β := by ring
  rw [h1, h2] at h
  rw [h]

/-- First diagonal layer network realizing $\mathbf{D}_1$ for the $4 \times 4$ DFT. -/
noncomputable def dft4Layer1Scattering : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℂ :=
  parallelScattering (dftCouplerStageScattering (Real.pi / 2))
    (dftCouplerStageScattering (Real.pi / 2))

theorem dft4Layer1Scattering_def :
    dft4Layer1Scattering =
      parallelScattering (dftCouplerStageScattering (Real.pi / 2))
        (dftCouplerStageScattering (Real.pi / 2)) := rfl

/-- Second diagonal layer network realizing $\mathbf{D}_2$ for the $4 \times 4$ DFT. -/
noncomputable def dft4Layer2Scattering : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℂ :=
  parallelScattering (dftCouplerStageScattering (Real.pi / 2))
    (dftCouplerStageScattering 0)

theorem dft4Layer2Scattering_def :
    dft4Layer2Scattering =
      parallelScattering (dftCouplerStageScattering (Real.pi / 2))
        (dftCouplerStageScattering 0) := rfl

/-- Explicit eight-port microwave circuit computing the $4 \times 4$ DFT. -/
noncomputable def dft4CircuitScattering : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℂ :=
  seriesScattering
    (seriesScattering
      (seriesScattering
        (seriesScattering (permNetworkScattering (oddEvenPerm 4)) dft4Layer1Scattering)
        (permNetworkScattering (oddEvenPerm 4)ᵀ))
      dft4Layer2Scattering)
    (permNetworkScattering (oddEvenPerm 4))

theorem dft4CircuitScattering_def :
    dft4CircuitScattering =
      seriesScattering
        (seriesScattering
          (seriesScattering
            (seriesScattering (permNetworkScattering (oddEvenPerm 4)) dft4Layer1Scattering)
            (permNetworkScattering (oddEvenPerm 4)ᵀ))
          dft4Layer2Scattering)
        (permNetworkScattering (oddEvenPerm 4)) := rfl

/-- The explicit eight-port four-point DFT circuit is implementable with hybrid couplers and phase
shifters. -/
theorem isImplementableNetwork_dft4Circuit : IsImplementableNetwork dft4CircuitScattering := by
  rw [dft4CircuitScattering_def, dft4Layer1Scattering_def, dft4Layer2Scattering_def]
  refine IsImplementableNetwork.series
    (IsImplementableNetwork.series
      (IsImplementableNetwork.series
        (IsImplementableNetwork.series
          (IsImplementableNetwork.permNetwork _ (isPermutationMatrix_oddEvenPerm 4))
          (IsImplementableNetwork.parallel
            (isImplementableNetwork_dftCouplerStage pi_div_two_mem_Ico)
            (isImplementableNetwork_dftCouplerStage pi_div_two_mem_Ico)))
        (IsImplementableNetwork.permNetwork _
          (isPermutationMatrix_transpose (isPermutationMatrix_oddEvenPerm 4))))
      (IsImplementableNetwork.parallel
        (isImplementableNetwork_dftCouplerStage pi_div_two_mem_Ico)
        (isImplementableNetwork_dftCouplerStage zero_mem_Ico_two_pi)))
    (IsImplementableNetwork.permNetwork _ (isPermutationMatrix_oddEvenPerm 4))

/-- The explicit eight-port four-point DFT circuit has the matched reciprocal scattering matrix
of $\mathbf{F}_4$. -/
theorem dft4CircuitScattering_eq :
    dft4CircuitScattering = matchedReciprocalScattering (Matrix.dftMatrix 4) := by
  have hL1 : dft4Layer1Scattering = matchedReciprocalScattering (dftDiag 2 1) := by
    rw [dft4Layer1Scattering_def, dftCouplerStageScattering_eq, sub_self,
      parallelScattering_matchedReciprocalScattering, dftDiag_two_one_layerBlockDiag,
      layerBlockDiag_zero_right, blockDiagTwo_two]
  have hL2 : dft4Layer2Scattering = matchedReciprocalScattering (dftDiag 2 2) := by
    rw [dft4Layer2Scattering_def, dftCouplerStageScattering_eq, dftCouplerStageScattering_eq,
      sub_self, show (0 - Real.pi / 2 : ℝ) = -Real.pi / 2 by ring,
      parallelScattering_matchedReciprocalScattering, dftDiag_two_two_layerBlockDiag,
      layerBlockDiag_zero_right, blockDiagTwo_two]
    rfl
  rw [dft4CircuitScattering_def, hL1, hL2]
  simp only [permNetworkScattering_eq_matchedReciprocal,
    seriesScattering_matchedReciprocalScattering]
  rw [dftMatrix_four_eq_F4, dftDiag_two_one, dftDiag_two_two]
  simp only [Matrix.mul_assoc]

/-- The explicit eight-port four-point DFT circuit is implementable and computes
$\mathbf{v}_2 = \frac{1}{2} \mathbf{F}_4 \mathbf{u}$ in the MiLAC model. -/
theorem dft4Circuit_milac_computes {Z₀ : ℂ} (hZ₀ : Z₀ ≠ 0)
    {v₁ v₂ i₁ i₂ a₁ a₂ b₁ b₂ u : Fin 4 → ℂ}
    (hv₁ : v₁ = portVoltage a₁ b₁) (hi₁ : i₁ = portCurrent Z₀ a₁ b₁)
    (hOhm₁ : v₁ = u - Z₀ • i₁) (hv₂ : v₂ = portVoltage a₂ b₂)
    (hi₂ : i₂ = portCurrent Z₀ a₂ b₂) (hOhm₂ : v₂ = -(Z₀ • i₂))
    (hS : Sum.elim b₁ b₂ = dft4CircuitScattering.mulVec (Sum.elim a₁ a₂)) :
    IsImplementableNetwork dft4CircuitScattering ∧
      v₂ = (2 : ℂ)⁻¹ • (Matrix.dftMatrix 4).mulVec u := by
  refine ⟨isImplementableNetwork_dft4Circuit, ?_⟩
  rw [dft4CircuitScattering_eq] at hS
  simpa [← transmissionMatrix_def, transmissionMatrix_matchedReciprocalScattering] using
    milac_outputVoltage_eq hZ₀ (matchedReciprocalScattering (Matrix.dftMatrix 4))
      hv₁ hi₁ hOhm₁ hv₂ hi₂ hOhm₂ hS

/-! ### Eight-Point DFT Example -/

/-- Explicit initial permutation $\mathbf{P}_0 = (\mathbf{I}_2 \otimes \tilde{\mathbf{P}}_4)
\tilde{\mathbf{P}}_8$ for $L = 3$. -/
theorem dftPerm_three_zero :
    dftPerm 3 0 =
      kroneckerFin (1 : Matrix (Fin 2) (Fin 2) ℂ) (oddEvenPerm 4) * oddEvenPerm 8 := by
  rw [dftPerm_zero, dftPermZero_succ 2, ← dftPerm_zero 2, dftPerm_two_zero, castDim_rfl]
  rfl

/-- Explicit permutation $\mathbf{P}_1 = \mathbf{I}_2 \otimes \tilde{\mathbf{P}}_4^T$ for
$L = 3$. -/
theorem dftPerm_three_one :
    dftPerm 3 1 = kroneckerFin (1 : Matrix (Fin 2) (Fin 2) ℂ) (oddEvenPerm 4)ᵀ := by
  rw [dftPerm_of_lt (by norm_num) (by norm_num : 1 < 3), oddEvenPerm_pow_one, kronIdPow_one',
    Matrix.mul_one, kronIdPow_eq_kroneckerFin (L := 3) (m := 2) (k := 2) (by norm_num) rfl rfl,
    castDim_rfl]
  rfl

/-- Explicit permutation $\mathbf{P}_2 = \tilde{\mathbf{P}}_8^T (\mathbf{I}_2 \otimes
\tilde{\mathbf{P}}_4)$ for $L = 3$. -/
theorem dftPerm_three_two :
    dftPerm 3 2 =
      (oddEvenPerm 8)ᵀ * kroneckerFin (1 : Matrix (Fin 2) (Fin 2) ℂ) (oddEvenPerm 4) := by
  rw [dftPerm_of_lt (by norm_num) (by norm_num : 2 < 3), kronIdPow_refl',
    kronIdPow_eq_kroneckerFin (L := 3) (m := 2) (k := 2) (by norm_num) rfl rfl, castDim_rfl]
  rfl

/-- Explicit final permutation $\mathbf{P}_3 = \tilde{\mathbf{P}}_8$ for $L = 3$. -/
theorem dftPerm_three_three : dftPerm 3 3 = oddEvenPerm 8 :=
  dftPerm_self (by norm_num)

/-- Explicit first diagonal layer $\mathbf{D}_1 = \mathbf{I}_4 \otimes \tilde{\mathbf{D}}_2$
for $L = 3$. -/
theorem dftDiag_three_one :
    dftDiag 3 1 = kroneckerFin (1 : Matrix (Fin 4) (Fin 4) ℂ) (dftLayerBlock 2) := by
  rw [dftDiag_of_mem (by norm_num) (by norm_num : 1 ≤ 3),
    kronIdPow_eq_kroneckerFin (L := 3) (m := 1) (k := 4) (by norm_num) rfl rfl, castDim_rfl]
  rfl

/-- Explicit second diagonal layer $\mathbf{D}_2 = \mathbf{I}_2 \otimes \tilde{\mathbf{D}}_4$
for $L = 3$. -/
theorem dftDiag_three_two :
    dftDiag 3 2 = kroneckerFin (1 : Matrix (Fin 2) (Fin 2) ℂ) (dftLayerBlock 4) := by
  rw [dftDiag_of_mem (by norm_num) (by norm_num : 2 ≤ 3),
    kronIdPow_eq_kroneckerFin (L := 3) (m := 2) (k := 2) (by norm_num) rfl rfl, castDim_rfl]
  rfl

/-- Explicit third diagonal layer $\mathbf{D}_3 = \tilde{\mathbf{D}}_8$ for $L = 3$. -/
theorem dftDiag_three_three : dftDiag 3 3 = dftLayerBlock 8 :=
  dftDiag_self (by norm_num)

/-- Layered decomposition of the $8 \times 8$ DFT matrix $\mathbf{F}_8$. -/
theorem dftMatrix_eight_eq_F8 :
    Matrix.dftMatrix 8 =
      oddEvenPerm 8 * dftLayerBlock 8 *
        ((oddEvenPerm 8)ᵀ * kroneckerFin (1 : Matrix (Fin 2) (Fin 2) ℂ) (oddEvenPerm 4)) *
        kroneckerFin (1 : Matrix (Fin 2) (Fin 2) ℂ) (dftLayerBlock 4) *
        kroneckerFin (1 : Matrix (Fin 2) (Fin 2) ℂ) (oddEvenPerm 4)ᵀ *
        kroneckerFin (1 : Matrix (Fin 4) (Fin 4) ℂ) (dftLayerBlock 2) *
        (kroneckerFin (1 : Matrix (Fin 2) (Fin 2) ℂ) (oddEvenPerm 4) * oddEvenPerm 8) := by
  change Matrix.dftMatrix (2 ^ 3) = _
  rw [dftMatrix_eq_alternatingLayerProd 3 (by norm_num), alternatingLayerProd_succ,
    alternatingLayerProd_succ, alternatingLayerProd_one, dftPerm_three_three, dftDiag_three_three,
    dftPerm_three_two, dftDiag_three_two, dftPerm_three_one, dftDiag_three_one,
    dftPerm_three_zero]
  simp only [Matrix.mul_assoc]

/-- Alternative derivation of the $8 \times 8$ DFT decomposition from the recursive Kronecker
identity for $\mathbf{F}_8$, the decomposition of $\mathbf{F}_4$, and the mixed-product
property. -/
theorem dftMatrix_eight_from_four :
    Matrix.dftMatrix 8 =
      oddEvenPerm 8 * dftLayerBlock 8 *
        ((oddEvenPerm 8)ᵀ * kroneckerFin (1 : Matrix (Fin 2) (Fin 2) ℂ) (oddEvenPerm 4)) *
        kroneckerFin (1 : Matrix (Fin 2) (Fin 2) ℂ) (dftLayerBlock 4) *
        kroneckerFin (1 : Matrix (Fin 2) (Fin 2) ℂ) (oddEvenPerm 4)ᵀ *
        kroneckerFin (1 : Matrix (Fin 4) (Fin 4) ℂ) (dftLayerBlock 2) *
        (kroneckerFin (1 : Matrix (Fin 2) (Fin 2) ℂ) (oddEvenPerm 4) * oddEvenPerm 8) := by
  change Matrix.dftMatrix (2 ^ (2 + 1)) = _
  rw [dftMatrix_pow_two_succ 2, castDim_rfl]
  change oddEvenPerm 8 * dftLayerBlock 8 * (oddEvenPerm 8)ᵀ *
      kroneckerFin (1 : Matrix (Fin 2) (Fin 2) ℂ) (Matrix.dftMatrix 4) * oddEvenPerm 8 = _
  rw [dftMatrix_four_eq_F4]
  simp only [kroneckerFin_one_mul', kroneckerFin_one_kroneckerFin_one, castDim_rfl,
    Matrix.mul_assoc]

/-! ### Sixteen-Point DFT Example -/

/-- Explicit initial permutation $\mathbf{P}_0 = (\mathbf{I}_4 \otimes \tilde{\mathbf{P}}_4)
(\mathbf{I}_2 \otimes \tilde{\mathbf{P}}_8) \tilde{\mathbf{P}}_{16}$ for $L = 4$. -/
theorem dftPerm_four_zero :
    dftPerm 4 0 =
      kroneckerFin (1 : Matrix (Fin 4) (Fin 4) ℂ) (oddEvenPerm 4) *
        kroneckerFin (1 : Matrix (Fin 2) (Fin 2) ℂ) (oddEvenPerm 8) *
        oddEvenPerm 16 := by
  rw [dftPerm_zero, dftPermZero_succ 3, ← dftPerm_zero 3, dftPerm_three_zero, castDim_rfl,
    kroneckerFin_one_mul', kroneckerFin_one_kroneckerFin_one, castDim_rfl]
  rfl

/-- Explicit permutation $\mathbf{P}_1 = \mathbf{I}_4 \otimes \tilde{\mathbf{P}}_4^T$ for
$L = 4$. -/
theorem dftPerm_four_one :
    dftPerm 4 1 = kroneckerFin (1 : Matrix (Fin 4) (Fin 4) ℂ) (oddEvenPerm 4)ᵀ := by
  rw [dftPerm_of_lt (by norm_num) (by norm_num : 1 < 4), oddEvenPerm_pow_one, kronIdPow_one',
    Matrix.mul_one, kronIdPow_eq_kroneckerFin (L := 4) (m := 2) (k := 4) (by norm_num) rfl rfl,
    castDim_rfl]
  rfl

/-- Explicit permutation $\mathbf{P}_2 = (\mathbf{I}_2 \otimes \tilde{\mathbf{P}}_8^T)
(\mathbf{I}_4 \otimes \tilde{\mathbf{P}}_4)$ for $L = 4$. -/
theorem dftPerm_four_two :
    dftPerm 4 2 =
      kroneckerFin (1 : Matrix (Fin 2) (Fin 2) ℂ) (oddEvenPerm 8)ᵀ *
        kroneckerFin (1 : Matrix (Fin 4) (Fin 4) ℂ) (oddEvenPerm 4) := by
  rw [dftPerm_of_lt (by norm_num) (by norm_num : 2 < 4),
    kronIdPow_eq_kroneckerFin (L := 4) (m := 3) (k := 2) (by norm_num) rfl rfl,
    kronIdPow_eq_kroneckerFin (L := 4) (m := 2) (k := 4) (by norm_num) rfl rfl, castDim_rfl,
    castDim_rfl]
  rfl

/-- Explicit permutation $\mathbf{P}_3 = \tilde{\mathbf{P}}_{16}^T (\mathbf{I}_2 \otimes
\tilde{\mathbf{P}}_8)$ for $L = 4$. -/
theorem dftPerm_four_three :
    dftPerm 4 3 =
      (oddEvenPerm 16)ᵀ * kroneckerFin (1 : Matrix (Fin 2) (Fin 2) ℂ) (oddEvenPerm 8) := by
  rw [dftPerm_of_lt (by norm_num) (by norm_num : 3 < 4), kronIdPow_refl',
    kronIdPow_eq_kroneckerFin (L := 4) (m := 3) (k := 2) (by norm_num) rfl rfl, castDim_rfl]
  rfl

/-- Explicit final permutation $\mathbf{P}_4 = \tilde{\mathbf{P}}_{16}$ for $L = 4$. -/
theorem dftPerm_four_four : dftPerm 4 4 = oddEvenPerm 16 :=
  dftPerm_self (by norm_num)

/-- Explicit first diagonal layer $\mathbf{D}_1 = \mathbf{I}_8 \otimes \tilde{\mathbf{D}}_2$
for $L = 4$. -/
theorem dftDiag_four_one :
    dftDiag 4 1 = kroneckerFin (1 : Matrix (Fin 8) (Fin 8) ℂ) (dftLayerBlock 2) := by
  rw [dftDiag_of_mem (by norm_num) (by norm_num : 1 ≤ 4),
    kronIdPow_eq_kroneckerFin (L := 4) (m := 1) (k := 8) (by norm_num) rfl rfl, castDim_rfl]
  rfl

/-- Explicit second diagonal layer $\mathbf{D}_2 = \mathbf{I}_4 \otimes \tilde{\mathbf{D}}_4$
for $L = 4$. -/
theorem dftDiag_four_two :
    dftDiag 4 2 = kroneckerFin (1 : Matrix (Fin 4) (Fin 4) ℂ) (dftLayerBlock 4) := by
  rw [dftDiag_of_mem (by norm_num) (by norm_num : 2 ≤ 4),
    kronIdPow_eq_kroneckerFin (L := 4) (m := 2) (k := 4) (by norm_num) rfl rfl, castDim_rfl]
  rfl

/-- Explicit third diagonal layer $\mathbf{D}_3 = \mathbf{I}_2 \otimes \tilde{\mathbf{D}}_8$
for $L = 4$. -/
theorem dftDiag_four_three :
    dftDiag 4 3 = kroneckerFin (1 : Matrix (Fin 2) (Fin 2) ℂ) (dftLayerBlock 8) := by
  rw [dftDiag_of_mem (by norm_num) (by norm_num : 3 ≤ 4),
    kronIdPow_eq_kroneckerFin (L := 4) (m := 3) (k := 2) (by norm_num) rfl rfl, castDim_rfl]
  rfl

/-- Explicit fourth diagonal layer $\mathbf{D}_4 = \tilde{\mathbf{D}}_{16}$ for $L = 4$. -/
theorem dftDiag_four_four : dftDiag 4 4 = dftLayerBlock 16 :=
  dftDiag_self (by norm_num)

/-- Layered decomposition of the $16 \times 16$ DFT matrix $\mathbf{F}_{16}$. -/
theorem dftMatrix_sixteen_eq_F16 :
    Matrix.dftMatrix 16 =
      oddEvenPerm 16 * dftLayerBlock 16 *
        ((oddEvenPerm 16)ᵀ * kroneckerFin (1 : Matrix (Fin 2) (Fin 2) ℂ) (oddEvenPerm 8)) *
        kroneckerFin (1 : Matrix (Fin 2) (Fin 2) ℂ) (dftLayerBlock 8) *
        (kroneckerFin (1 : Matrix (Fin 2) (Fin 2) ℂ) (oddEvenPerm 8)ᵀ *
          kroneckerFin (1 : Matrix (Fin 4) (Fin 4) ℂ) (oddEvenPerm 4)) *
        kroneckerFin (1 : Matrix (Fin 4) (Fin 4) ℂ) (dftLayerBlock 4) *
        kroneckerFin (1 : Matrix (Fin 4) (Fin 4) ℂ) (oddEvenPerm 4)ᵀ *
        kroneckerFin (1 : Matrix (Fin 8) (Fin 8) ℂ) (dftLayerBlock 2) *
        (kroneckerFin (1 : Matrix (Fin 4) (Fin 4) ℂ) (oddEvenPerm 4) *
          kroneckerFin (1 : Matrix (Fin 2) (Fin 2) ℂ) (oddEvenPerm 8) * oddEvenPerm 16) := by
  change Matrix.dftMatrix (2 ^ 4) = _
  rw [dftMatrix_eq_alternatingLayerProd 4 (by norm_num), alternatingLayerProd_succ,
    alternatingLayerProd_succ, alternatingLayerProd_succ, alternatingLayerProd_one,
    dftPerm_four_four, dftDiag_four_four, dftPerm_four_three, dftDiag_four_three,
    dftPerm_four_two, dftDiag_four_two, dftPerm_four_one, dftDiag_four_one, dftPerm_four_zero]
  simp only [Matrix.mul_assoc]

/-- Alternative derivation of the $16 \times 16$ DFT decomposition from the recursive Kronecker
identity for $\mathbf{F}_{16}$, the decomposition of $\mathbf{F}_8$, and the mixed-product
property. -/
theorem dftMatrix_sixteen_from_eight :
    Matrix.dftMatrix 16 =
      oddEvenPerm 16 * dftLayerBlock 16 *
        ((oddEvenPerm 16)ᵀ * kroneckerFin (1 : Matrix (Fin 2) (Fin 2) ℂ) (oddEvenPerm 8)) *
        kroneckerFin (1 : Matrix (Fin 2) (Fin 2) ℂ) (dftLayerBlock 8) *
        (kroneckerFin (1 : Matrix (Fin 2) (Fin 2) ℂ) (oddEvenPerm 8)ᵀ *
          kroneckerFin (1 : Matrix (Fin 4) (Fin 4) ℂ) (oddEvenPerm 4)) *
        kroneckerFin (1 : Matrix (Fin 4) (Fin 4) ℂ) (dftLayerBlock 4) *
        kroneckerFin (1 : Matrix (Fin 4) (Fin 4) ℂ) (oddEvenPerm 4)ᵀ *
        kroneckerFin (1 : Matrix (Fin 8) (Fin 8) ℂ) (dftLayerBlock 2) *
        (kroneckerFin (1 : Matrix (Fin 4) (Fin 4) ℂ) (oddEvenPerm 4) *
          kroneckerFin (1 : Matrix (Fin 2) (Fin 2) ℂ) (oddEvenPerm 8) * oddEvenPerm 16) := by
  change Matrix.dftMatrix (2 ^ (3 + 1)) = _
  rw [dftMatrix_pow_two_succ 3, castDim_rfl]
  change oddEvenPerm 16 * dftLayerBlock 16 * (oddEvenPerm 16)ᵀ *
      kroneckerFin (1 : Matrix (Fin 2) (Fin 2) ℂ) (Matrix.dftMatrix 8) * oddEvenPerm 16 = _
  rw [dftMatrix_eight_eq_F8]
  simp only [kroneckerFin_one_mul', kroneckerFin_one_kroneckerFin_one, castDim_rfl,
    Matrix.mul_assoc]

/-! ### Coupler-Count Scaling -/

/-- Explicit hybrid coupler counts $(1, 4, 12, 32)$ for the $2$-, $4$-, $8$-, and $16$-point
DFT circuits. -/
theorem dftCouplerCount_examples :
    dftCouplerCount 1 = 1 ∧ dftCouplerCount 2 = 4 ∧
      dftCouplerCount 3 = 12 ∧ dftCouplerCount 4 = 32 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [dftCouplerCount_def] <;> norm_num

/-- Logarithmic coupler-count formula $C^{\mathrm{DFT}} = 2^{L-1} L = \frac{N}{2}\log_2 N$ for
$N = 2^L$. -/
theorem dftCouplerCount_eq_logb (L : ℕ) :
    (dftCouplerCount L : ℝ) = ((2 ^ L : ℕ) : ℝ) / 2 * Real.logb 2 (2 ^ L : ℕ) := by
  have hlog : Real.logb 2 ((2 ^ L : ℕ) : ℝ) = L := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    exact Real.logb_rpow (by norm_num) (by norm_num)
  rw [hlog]
  rcases L with _ | m
  · simp [dftCouplerCount_def]
  · rw [dftCouplerCount_def]
    simp only [Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add,
      Nat.cast_one]
    rw [pow_succ']
    ring

end Papers.arxiv_2603_24604
