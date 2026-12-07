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

public import PaperLib.NumericalAnalysis.Approximation.GaussianQuadrature.Defs
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2601_04407.CauerExpansion
public import Papers.arxiv_2601_04407.CauerJacobiEquivalence
public import Papers.arxiv_2601_04407.JacobiResolvent

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Solgun–DiVincenzo Symmetrization, Type II Boundary Conditions, and Uniform Ladder Spectrum

Establishes the Solgun–DiVincenzo alternating-sign gauge congruence for node-flux capacitance and
stiffness matrices of Josephson-junction-terminated Cauer Type II ladders, positive definiteness of
the augmented `(N + 1) × (N + 1)` Jacobi matrix `J_aug`, Type I and Type II imaginary-axis
boundary-condition equivalences, strict interlacing of the `N + 1` dressed eigenvalues with the `N`
bare ladder eigenvalues, and the exact standing-wave spectrum of the uniform tight-binding ladder.

## Main declarations

- `cauerLadderCapMatrix`, `cauerLadderStiffnessMatrix`, `cauerTypeIIAugDiag`,
  `cauerTypeIIAugOffDiag`, `isStrictJacobiParams_cauerTypeIIAugOffDiag`,
  `solgunDiVincenzoScale`, `solgunDiVincenzo_similarity`, `posDef_cauerTypeIIAugMatrix`,
  `solgunDiVincenzo_det_zero_iff`, `cauerTypeI_boundaryCondition_iff_jacobiResolvent`,
  `cauerTypeII_imagAxis_boundaryCondition_eq_cfDenom`,
  `cauerTypeII_dressed_strict_interlacing`
- `uniformJacobiMatrix`, `uniformStandingWave`, `uniformJacobiMatrix_mulVec_standingWave`,
  `uniformJacobiMatrix_eigenvaluesInc`

## Source correspondence

Corresponds to `arXiv:2601.04407v3`:
- `\label{thm:network_spectral}`(iii), `\label{eq:boundary_condition_thm}`:
  `cauerTypeI_boundaryCondition_iff_jacobiResolvent`,
  `cauerTypeII_imagAxis_boundaryCondition_eq_cfDenom`,
  `cauerTypeII_dressed_strict_interlacing`.
- `\label{app:sd_connection}`, `\label{eq:sd_eigenvalue}`:
  `cauerLadderCapMatrix`, `cauerLadderStiffnessMatrix`, `solgunDiVincenzoScale`,
  `solgunDiVincenzo_similarity`, `posDef_cauerTypeIIAugMatrix`, `solgunDiVincenzo_det_zero_iff`.
- `\label{eq:uniform_jacobi}`, `\label{eq:uniform_eigenvalues}`:
  `uniformJacobiMatrix`, `uniformStandingWave`, `uniformJacobiMatrix_mulVec_standingWave`,
  `uniformJacobiMatrix_eigenvaluesInc`.

## Formalization Notes

In `arXiv:2601.04407v3`:
1. In `\label{thm:network_spectral}`(iii), a pure Type I ladder (`C0 = 0`) yields `N` positive
   dressed roots, whereas under `\label{assumption:cj_convention}` (`C0 > 0`, Type II ladder) the
   coupled circuit is governed by the `(N + 1) × (N + 1)` augmented Solgun–DiVincenzo Jacobi
   matrix `J_aug`, yielding `N + 1` positive dressed frequencies strictly interlacing the `N`
   bare frequencies.
2. Because the LC chain stiffness matrix has negative off-diagonal entries `-L_k⁻¹`, the diagonal
   congruence `\label{eq:jacobi_from_sd}` producing positive Jacobi off-diagonals incorporates the
   alternating sign gauge `(-1)^i * C_i^(-1/2)`.
-/

public section

namespace Papers.arxiv_2601_04407

open Matrix
open scoped Matrix

noncomputable section

private lemma sum_fin_eq_single {N : ℕ} {f : Fin N → ℝ} (a : Fin N)
    (h : ∀ i, i ≠ a → f i = 0) : ∑ i : Fin N, f i = f a :=
  Finset.sum_eq_single a (fun i _ hi ↦ h i hi) (by simp)

private lemma sum_fin_eq_add {N : ℕ} {f : Fin N → ℝ} (a b : Fin N) (hab : a ≠ b)
    (h : ∀ i, i ≠ a → i ≠ b → f i = 0) : ∑ i : Fin N, f i = f a + f b := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
    Finset.sum_eq_single b (fun i hi hib ↦ h i (Finset.ne_of_mem_erase hi) hib)
      (fun hb ↦ absurd (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩) hb)]

private lemma inv_sqrt_mul_self {x : ℝ} (hx : 0 ≤ x) :
    (Real.sqrt x)⁻¹ * (Real.sqrt x)⁻¹ = x⁻¹ := by
  rw [← mul_inv, Real.mul_self_sqrt hx]

private lemma inv_sqrt_cauer_offdiag {l₁ c l₂ : ℝ} (hl₁ : 0 ≤ l₁) (hc : 0 ≤ c) :
    (Real.sqrt (l₁ * c))⁻¹ * (Real.sqrt (c * l₂))⁻¹ = (c * Real.sqrt (l₁ * l₂))⁻¹ := by
  rw [← mul_inv, ← Real.sqrt_mul (mul_nonneg hl₁ hc)]
  congr 1
  calc Real.sqrt (l₁ * c * (c * l₂))
      = Real.sqrt (c ^ 2 * (l₁ * l₂)) := by ring_nf
    _ = c * Real.sqrt (l₁ * l₂) := by rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

private lemma cauerBidiagFactor_diag {N : ℕ} (L cap : Fin N → ℝ) (i : Fin N) :
    cauerBidiagFactor L cap i i = (Real.sqrt (L i * cap i))⁻¹ := by
  simp [cauerBidiagFactor_apply]

private lemma cauerBidiagFactor_succ {N : ℕ} (L cap : Fin N → ℝ) {i j : Fin N}
    (h : i.1 + 1 = j.1) :
    cauerBidiagFactor L cap i j = (Real.sqrt (cap i * L j))⁻¹ := by
  simp [cauerBidiagFactor_apply, show i.1 ≠ j.1 by omega, h]

private lemma cauerBidiagFactor_eq_zero {N : ℕ} (L cap : Fin N → ℝ) {i j : Fin N}
    (h1 : i.1 ≠ j.1) (h2 : i.1 + 1 ≠ j.1) : cauerBidiagFactor L cap i j = 0 := by
  simp [cauerBidiagFactor_apply, h1, h2]

/-! ### Section 1: Solgun–DiVincenzo Symmetrization and Dressed Interlacing -/

/-- Node-flux capacitance matrix `C = diag(C0, cap 0, ..., cap (N - 1))` of the coupled Cauer
Type II ladder with leading port capacitance `C0`. -/
def cauerLadderCapMatrix {N : ℕ} (C0 : ℝ) (cap : Fin N → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.diagonal (Fin.cons C0 cap)

theorem cauerLadderCapMatrix_apply {N : ℕ} (C0 : ℝ) (cap : Fin N → ℝ) (i j : Fin (N + 1)) :
    cauerLadderCapMatrix C0 cap i j = Matrix.diagonal (Fin.cons C0 cap) i j := by rfl

/-- Tridiagonal node-flux stiffness matrix `M_0` of the coupled Josephson–Cauer ladder with
junction inductance `LJ` and ladder inductances `L`. -/
def cauerLadderStiffnessMatrix {N : ℕ} (LJ : ℝ) (L : Fin N → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = j.1 then
      (if h0 : i.1 = 0 then LJ⁻¹ else (L ⟨i.1 - 1, by omega⟩)⁻¹) +
        if h : i.1 < N then (L ⟨i.1, h⟩)⁻¹ else 0
    else if h1 : i.1 + 1 = j.1 then -(L ⟨i.1, by omega⟩)⁻¹
    else if h2 : j.1 + 1 = i.1 then -(L ⟨j.1, by omega⟩)⁻¹
    else 0

theorem cauerLadderStiffnessMatrix_apply {N : ℕ} (LJ : ℝ) (L : Fin N → ℝ)
    (i j : Fin (N + 1)) :
    cauerLadderStiffnessMatrix LJ L i j =
      if i.1 = j.1 then
        (if h0 : i.1 = 0 then LJ⁻¹ else (L ⟨i.1 - 1, by omega⟩)⁻¹) +
          if h : i.1 < N then (L ⟨i.1, h⟩)⁻¹ else 0
      else if h1 : i.1 + 1 = j.1 then -(L ⟨i.1, by omega⟩)⁻¹
      else if h2 : j.1 + 1 = i.1 then -(L ⟨j.1, by omega⟩)⁻¹
      else 0 := by rfl

/-- Diagonal entries of the `(N + 1) × (N + 1)` augmented Type II Jacobi matrix `J_aug`. -/
def cauerTypeIIAugDiag {N : ℕ} (C0 LJ : ℝ) (L cap : Fin N → ℝ) (n : ℕ) : ℝ :=
  if hn : n < N + 1 then
    if h0 : n = 0 then (C0 * LJ)⁻¹ + if h : 0 < N then (C0 * L ⟨0, h⟩)⁻¹ else 0
    else (cap ⟨n - 1, by omega⟩ * L ⟨n - 1, by omega⟩)⁻¹ +
      if h : n < N then (cap ⟨n - 1, by omega⟩ * L ⟨n, h⟩)⁻¹ else 0
  else 0

theorem cauerTypeIIAugDiag_apply {N : ℕ} (C0 LJ : ℝ) (L cap : Fin N → ℝ) (n : ℕ) :
    cauerTypeIIAugDiag C0 LJ L cap n =
      if hn : n < N + 1 then
        if h0 : n = 0 then (C0 * LJ)⁻¹ + if h : 0 < N then (C0 * L ⟨0, h⟩)⁻¹ else 0
        else (cap ⟨n - 1, by omega⟩ * L ⟨n - 1, by omega⟩)⁻¹ +
          if h : n < N then (cap ⟨n - 1, by omega⟩ * L ⟨n, h⟩)⁻¹ else 0
      else 0 := by rfl

/-- Off-diagonal entries of the `(N + 1) × (N + 1)` augmented Type II Jacobi matrix `J_aug`. -/
def cauerTypeIIAugOffDiag {N : ℕ} (C0 : ℝ) (L cap : Fin N → ℝ) (n : ℕ) : ℝ :=
  if hn : 1 ≤ n ∧ n < N + 1 then
    (L ⟨n - 1, by omega⟩ * Real.sqrt
      ((Fin.cons C0 cap : Fin (N + 1) → ℝ) ⟨n - 1, by omega⟩ *
        (Fin.cons C0 cap : Fin (N + 1) → ℝ) ⟨n, hn.2⟩))⁻¹
  else 0

theorem cauerTypeIIAugOffDiag_apply {N : ℕ} (C0 : ℝ) (L cap : Fin N → ℝ) (n : ℕ) :
    cauerTypeIIAugOffDiag C0 L cap n =
      if hn : 1 ≤ n ∧ n < N + 1 then
        (L ⟨n - 1, by omega⟩ * Real.sqrt
          ((Fin.cons C0 cap : Fin (N + 1) → ℝ) ⟨n - 1, by omega⟩ *
            (Fin.cons C0 cap : Fin (N + 1) → ℝ) ⟨n, hn.2⟩))⁻¹
      else 0 := by rfl

/-- Strict positivity of the augmented Type II Jacobi off-diagonal parameters. -/
theorem isStrictJacobiParams_cauerTypeIIAugOffDiag {N : ℕ} {C0 : ℝ} {L cap : Fin N → ℝ}
    (hC0 : 0 < C0) (hL : ∀ k, 0 < L k) (hcap : ∀ k, 0 < cap k) :
    IsStrictJacobiParams (cauerTypeIIAugOffDiag C0 L cap) (N + 1) := by
  rw [isStrictJacobiParams_iff]
  intro k hk1 hkN
  simp only [cauerTypeIIAugOffDiag_apply, hk1, hkN, and_self, ↓reduceDIte]
  have hc : ∀ r : Fin (N + 1), 0 < (Fin.cons C0 cap : Fin (N + 1) → ℝ) r := Fin.cases hC0 hcap
  have h1 := hL ⟨k - 1, by omega⟩
  have h2 := hc ⟨k - 1, by omega⟩
  have h3 := hc ⟨k, hkN⟩
  positivity

/-- Alternating-sign Solgun–DiVincenzo gauge scaling matrix `diag((-1)^i * (C_i)^(-1/2))`. -/
def solgunDiVincenzoScale {N : ℕ} (C0 : ℝ) (cap : Fin N → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.diagonal fun i ↦ (-1 : ℝ) ^ i.1 *
    (Real.sqrt ((Fin.cons C0 cap : Fin (N + 1) → ℝ) i))⁻¹

theorem solgunDiVincenzoScale_apply {N : ℕ} (C0 : ℝ) (cap : Fin N → ℝ) (i j : Fin (N + 1)) :
    solgunDiVincenzoScale C0 cap i j =
      Matrix.diagonal (fun k ↦ (-1 : ℝ) ^ k.1 *
        (Real.sqrt ((Fin.cons C0 cap : Fin (N + 1) → ℝ) k))⁻¹) i j := by rfl

private lemma fin_cons_succ_val {N : ℕ} (C0 : ℝ) (cap : Fin N → ℝ) {n : ℕ} (h1 : 1 ≤ n)
    (hn : n < N + 1) : (Fin.cons C0 cap : Fin (N + 1) → ℝ) ⟨n, hn⟩ = cap ⟨n - 1, by omega⟩ := by
  have heq : (⟨n, hn⟩ : Fin (N + 1)) = Fin.succ ⟨n - 1, by omega⟩ := Fin.ext (by simp; omega)
  rw [heq, Fin.cons_succ]

private lemma neg_one_pow_mul_self (n : ℕ) : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
  rw [← sq, ← pow_mul, mul_comm, pow_mul]; norm_num

private lemma neg_one_pow_mul_succ (n : ℕ) : (-1 : ℝ) ^ n * (-1 : ℝ) ^ (n + 1) = -1 := by
  rw [pow_succ, ← mul_assoc, neg_one_pow_mul_self, one_mul]

private lemma cauerTypeIIAugDiag_zero {N : ℕ} (C0 LJ : ℝ) (L cap : Fin N → ℝ) :
    cauerTypeIIAugDiag C0 LJ L cap 0 =
      (C0 * LJ)⁻¹ + if h : 0 < N then (C0 * L ⟨0, h⟩)⁻¹ else 0 := by
  simp [cauerTypeIIAugDiag_apply]

private lemma cauerTypeIIAugDiag_succ {N : ℕ} (C0 LJ : ℝ) (L cap : Fin N → ℝ)
    {k : ℕ} (hk : k < N) :
    cauerTypeIIAugDiag C0 LJ L cap (k + 1) =
      (cap ⟨k, hk⟩ * L ⟨k, hk⟩)⁻¹ +
        if h : k + 1 < N then (cap ⟨k, hk⟩ * L ⟨k + 1, h⟩)⁻¹ else 0 := by
  simp [cauerTypeIIAugDiag_apply, show k + 1 < N + 1 by omega]

private lemma cauerTypeIIAugOffDiag_succ {N : ℕ} (C0 : ℝ) (L cap : Fin N → ℝ)
    {k : ℕ} (hk : k < N) :
    cauerTypeIIAugOffDiag C0 L cap (k + 1) =
      (L ⟨k, hk⟩ * Real.sqrt
        ((Fin.cons C0 cap : Fin (N + 1) → ℝ) ⟨k, by omega⟩ * cap ⟨k, hk⟩))⁻¹ := by
  simp only [cauerTypeIIAugOffDiag_apply, show 1 ≤ k + 1 ∧ k + 1 < N + 1 from ⟨by omega, by omega⟩,
    and_self, ↓reduceDIte, Nat.add_sub_cancel]
  have hs : (Fin.cons C0 cap : Fin (N + 1) → ℝ) ⟨k + 1, by omega⟩ = cap ⟨k, hk⟩ := by
    rw [show (⟨k + 1, by omega⟩ : Fin (N + 1)) = Fin.succ ⟨k, hk⟩ from Fin.ext rfl, Fin.cons_succ]
  rw [hs]

/-- Solgun–DiVincenzo gauge congruence `S * M_0 * S = J_aug` transforming the node-flux
stiffness matrix into the augmented Type II Jacobi matrix. -/
theorem solgunDiVincenzo_similarity {N : ℕ} {C0 LJ : ℝ} {L cap : Fin N → ℝ}
    (hC0 : 0 < C0) (hcap : ∀ k, 0 < cap k) :
    solgunDiVincenzoScale C0 cap * cauerLadderStiffnessMatrix LJ L *
        solgunDiVincenzoScale C0 cap =
      Polynomial.jacobiMatrix (cauerTypeIIAugDiag C0 LJ L cap)
        (cauerTypeIIAugOffDiag C0 L cap) (N + 1) := by
  have hc : ∀ r : Fin (N + 1), 0 < (Fin.cons C0 cap : Fin (N + 1) → ℝ) r := Fin.cases hC0 hcap
  let s : Fin (N + 1) → ℝ := fun i ↦
    (-1 : ℝ) ^ i.1 * (Real.sqrt ((Fin.cons C0 cap : Fin (N + 1) → ℝ) i))⁻¹
  have hs_sq : ∀ i : Fin (N + 1), s i * s i = ((Fin.cons C0 cap : Fin (N + 1) → ℝ) i)⁻¹ :=
    fun i ↦ by
      calc s i * s i = ((-1 : ℝ) ^ i.1 * (-1 : ℝ) ^ i.1) *
            ((Real.sqrt ((Fin.cons C0 cap : Fin (N + 1) → ℝ) i))⁻¹ *
              (Real.sqrt ((Fin.cons C0 cap : Fin (N + 1) → ℝ) i))⁻¹) := by dsimp [s]; ring
        _ = ((Fin.cons C0 cap : Fin (N + 1) → ℝ) i)⁻¹ := by
          rw [neg_one_pow_mul_self, one_mul, inv_sqrt_mul_self (hc i).le]
  have hSMS : ∀ i j : Fin (N + 1),
      (solgunDiVincenzoScale C0 cap * cauerLadderStiffnessMatrix LJ L *
        solgunDiVincenzoScale C0 cap) i j = s i * cauerLadderStiffnessMatrix LJ L i j * s j :=
    fun i j ↦ by
      dsimp only [solgunDiVincenzoScale]
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  ext i j
  rw [hSMS i j, cauerLadderStiffnessMatrix_apply, Polynomial.jacobiMatrix_apply]
  by_cases hij : i.1 = j.1
  · have heq : i = j := Fin.ext hij; subst heq
    rw [ite_eq_left rfl, ite_eq_left rfl]
    rw [show s i * ((if h0 : i.1 = 0 then LJ⁻¹ else (L ⟨i.1 - 1, by omega⟩)⁻¹) +
          if h : i.1 < N then (L ⟨i.1, h⟩)⁻¹ else 0) * s i =
        (s i * s i) * ((if h0 : i.1 = 0 then LJ⁻¹ else (L ⟨i.1 - 1, by omega⟩)⁻¹) +
          if h : i.1 < N then (L ⟨i.1, h⟩)⁻¹ else 0) by ring, hs_sq i]
    by_cases hi0 : i.1 = 0
    · have hi_eq : i = 0 := Fin.ext hi0; subst hi_eq
      simp only [Fin.val_zero, ↓reduceDIte, Fin.cons_zero]
      rw [cauerTypeIIAugDiag_zero]
      by_cases hN : 0 < N
      · simp only [hN, ↓reduceDIte, mul_add, mul_inv]
      · simp only [hN, ↓reduceDIte, add_zero, mul_inv]
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hi0
      have hkN : k < N := by omega
      have hi_eq : i = Fin.succ ⟨k, hkN⟩ := Fin.ext hk
      subst hi_eq
      simp only [Fin.val_succ, cauerTypeIIAugDiag_succ C0 LJ L cap hkN,
        Nat.succ_ne_zero, ↓reduceDIte, Fin.cons_succ, mul_add, mul_inv]
      have hprev : (⟨k + 1 - 1, by omega⟩ : Fin N) = ⟨k, hkN⟩ := Fin.ext (by simp)
      rw [hprev]
      by_cases h1 : k + 1 < N
      · rw [dite_eq_left h1, dite_eq_left h1]
      · rw [dite_eq_right h1, dite_eq_right h1, mul_zero]
  · by_cases hsucc : i.1 + 1 = j.1
    · rw [ite_eq_right hij, dite_eq_left hsucc, ite_eq_right hij, ite_eq_left hsucc]
      have hiN : i.1 < N := by omega
      have hj_eq : j = Fin.succ ⟨i.1, hiN⟩ := Fin.ext (by simp; omega)
      have hj_val : j.1 = i.1 + 1 := hsucc.symm
      rw [hj_val, cauerTypeIIAugOffDiag_succ C0 L cap hiN]
      have hcj : (Fin.cons C0 cap : Fin (N + 1) → ℝ) j = cap ⟨i.1, hiN⟩ := by
        rw [hj_eq, Fin.cons_succ]
      have hci : (Fin.cons C0 cap : Fin (N + 1) → ℝ) i =
          (Fin.cons C0 cap : Fin (N + 1) → ℝ) ⟨i.1, by omega⟩ := rfl
      have hsqrt : (Real.sqrt ((Fin.cons C0 cap : Fin (N + 1) → ℝ) i))⁻¹ *
          (Real.sqrt ((Fin.cons C0 cap : Fin (N + 1) → ℝ) j))⁻¹ =
          (Real.sqrt ((Fin.cons C0 cap : Fin (N + 1) → ℝ) ⟨i.1, by omega⟩ *
            cap ⟨i.1, hiN⟩))⁻¹ := by
        rw [← mul_inv, ← Real.sqrt_mul (hc i).le, hcj, hci]
      calc s i * -(L ⟨i.1, by omega⟩)⁻¹ * s j
          = -((-1 : ℝ) ^ i.1 * (-1 : ℝ) ^ (i.1 + 1)) * (L ⟨i.1, hiN⟩)⁻¹ *
              ((Real.sqrt ((Fin.cons C0 cap : Fin (N + 1) → ℝ) i))⁻¹ *
                (Real.sqrt ((Fin.cons C0 cap : Fin (N + 1) → ℝ) j))⁻¹) := by
            dsimp [s]; rw [hj_val]; ring
        _ = (L ⟨i.1, hiN⟩ * Real.sqrt
              ((Fin.cons C0 cap : Fin (N + 1) → ℝ) ⟨i.1, by omega⟩ * cap ⟨i.1, hiN⟩))⁻¹ := by
            rw [neg_one_pow_mul_succ, hsqrt, neg_neg, one_mul, ← mul_inv]
    · by_cases hpred : j.1 + 1 = i.1
      · rw [ite_eq_right hij, dite_eq_right hsucc, dite_eq_left hpred,
          ite_eq_right hij, ite_eq_right hsucc, ite_eq_left hpred]
        have hjN : j.1 < N := by omega
        have hi_eq : i = Fin.succ ⟨j.1, hjN⟩ := Fin.ext (by simp; omega)
        have hi_val : i.1 = j.1 + 1 := hpred.symm
        rw [hi_val, cauerTypeIIAugOffDiag_succ C0 L cap hjN]
        have hci : (Fin.cons C0 cap : Fin (N + 1) → ℝ) i = cap ⟨j.1, hjN⟩ := by
          rw [hi_eq, Fin.cons_succ]
        have hcj : (Fin.cons C0 cap : Fin (N + 1) → ℝ) j =
            (Fin.cons C0 cap : Fin (N + 1) → ℝ) ⟨j.1, by omega⟩ := rfl
        have hsqrt : (Real.sqrt ((Fin.cons C0 cap : Fin (N + 1) → ℝ) i))⁻¹ *
            (Real.sqrt ((Fin.cons C0 cap : Fin (N + 1) → ℝ) j))⁻¹ =
            (Real.sqrt ((Fin.cons C0 cap : Fin (N + 1) → ℝ) ⟨j.1, by omega⟩ *
              cap ⟨j.1, hjN⟩))⁻¹ := by
          rw [← mul_inv, mul_comm (Real.sqrt _), ← Real.sqrt_mul (hc j).le, hci, hcj]
        calc s i * -(L ⟨j.1, by omega⟩)⁻¹ * s j
            = -((-1 : ℝ) ^ j.1 * (-1 : ℝ) ^ (j.1 + 1)) * (L ⟨j.1, hjN⟩)⁻¹ *
                ((Real.sqrt ((Fin.cons C0 cap : Fin (N + 1) → ℝ) i))⁻¹ *
                  (Real.sqrt ((Fin.cons C0 cap : Fin (N + 1) → ℝ) j))⁻¹) := by
              dsimp [s]; rw [hi_val]; ring
          _ = (L ⟨j.1, hjN⟩ * Real.sqrt
                ((Fin.cons C0 cap : Fin (N + 1) → ℝ) ⟨j.1, by omega⟩ * cap ⟨j.1, hjN⟩))⁻¹ := by
              rw [neg_one_pow_mul_succ, hsqrt, neg_neg, one_mul, ← mul_inv]
      · rw [ite_eq_right hij, dite_eq_right hsucc, dite_eq_right hpred,
          ite_eq_right hij, ite_eq_right hsucc, ite_eq_right hpred]; ring

private def cauerStiffnessFactor {N : ℕ} (LJ : ℝ) (L : Fin N → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun i j ↦
    if h0 : i.1 = 0 then if j.1 = 0 then (Real.sqrt LJ)⁻¹ else 0
    else if hj : j.1 + 1 = i.1 then -(Real.sqrt (L ⟨j.1, by omega⟩))⁻¹
    else if hi : i.1 = j.1 then (Real.sqrt (L ⟨i.1 - 1, by omega⟩))⁻¹
    else 0

private lemma cauerStiffnessFactor_zero_zero {N : ℕ} (LJ : ℝ) (L : Fin N → ℝ) :
    cauerStiffnessFactor LJ L 0 0 = (Real.sqrt LJ)⁻¹ := by
  simp [cauerStiffnessFactor]

private lemma cauerStiffnessFactor_diag_of_pos {N : ℕ} (LJ : ℝ) (L : Fin N → ℝ)
    {i : Fin (N + 1)} (hi : 0 < i.1) :
    cauerStiffnessFactor LJ L i i = (Real.sqrt (L ⟨i.1 - 1, by omega⟩))⁻¹ := by
  dsimp [cauerStiffnessFactor]
  rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left rfl]

private lemma cauerStiffnessFactor_subdiag {N : ℕ} (LJ : ℝ) (L : Fin N → ℝ)
    {i j : Fin (N + 1)} (h : j.1 + 1 = i.1) :
    cauerStiffnessFactor LJ L i j = -(Real.sqrt (L ⟨j.1, by omega⟩))⁻¹ := by
  dsimp [cauerStiffnessFactor]
  rw [dite_eq_right (by omega), dite_eq_left h]

private lemma cauerStiffnessFactor_eq_zero {N : ℕ} (LJ : ℝ) (L : Fin N → ℝ)
    {i j : Fin (N + 1)} (h1 : i.1 ≠ j.1) (h2 : j.1 + 1 ≠ i.1) :
    cauerStiffnessFactor LJ L i j = 0 := by
  dsimp [cauerStiffnessFactor]
  by_cases hi0 : i.1 = 0
  · rw [dite_eq_left hi0, ite_eq_right (by omega)]
  · rw [dite_eq_right hi0, dite_eq_right h2, dite_eq_right h1]

private lemma transpose_mul_cauerStiffnessFactor {N : ℕ} {LJ : ℝ} {L : Fin N → ℝ}
    (hLJ : 0 < LJ) (hL : ∀ k, 0 < L k) :
    (cauerStiffnessFactor LJ L)ᵀ * cauerStiffnessFactor LJ L =
      cauerLadderStiffnessMatrix LJ L := by
  ext j k
  rw [Matrix.mul_apply, cauerLadderStiffnessMatrix_apply]
  simp only [Matrix.transpose_apply]
  by_cases hjk : j.1 = k.1
  · have heq : j = k := Fin.ext hjk; subst heq
    rw [ite_eq_left rfl]
    by_cases hjn : j.1 < N
    · let js : Fin (N + 1) := ⟨j.1 + 1, by omega⟩
      have hjs1 : j.1 + 1 = js.1 := rfl
      rw [sum_fin_eq_add j js (Fin.ne_of_val_ne (by dsimp [js]; omega)) fun i hi1 hi2 ↦ by
        rw [cauerStiffnessFactor_eq_zero LJ L (Fin.val_ne_of_ne hi1)
          (fun h ↦ hi2 (Fin.ext (by dsimp [js]; omega))), zero_mul]]
      rw [cauerStiffnessFactor_subdiag LJ L hjs1, neg_mul_neg, inv_sqrt_mul_self (hL _).le,
        dite_eq_left hjn]
      by_cases hj0 : j.1 = 0
      · have hj_eq : j = 0 := Fin.ext hj0; subst hj_eq
        rw [cauerStiffnessFactor_zero_zero, inv_sqrt_mul_self hLJ.le]
        simp only [Fin.val_zero, ↓reduceDIte]
      · rw [cauerStiffnessFactor_diag_of_pos LJ L (by omega), inv_sqrt_mul_self (hL _).le,
          dite_eq_right hj0, add_comm]
    · rw [sum_fin_eq_single j fun i hi ↦ by
        rw [cauerStiffnessFactor_eq_zero LJ L (Fin.val_ne_of_ne hi)
          (by have := i.2; omega), zero_mul], dite_eq_right hjn, add_zero]
      by_cases hj0 : j.1 = 0
      · have hj_eq : j = 0 := Fin.ext hj0; subst hj_eq
        rw [cauerStiffnessFactor_zero_zero, inv_sqrt_mul_self hLJ.le]
        simp only [Fin.val_zero, ↓reduceDIte]
      · rw [cauerStiffnessFactor_diag_of_pos LJ L (by omega), inv_sqrt_mul_self (hL _).le,
          dite_eq_right hj0]
  · by_cases hsucc : j.1 + 1 = k.1
    · rw [ite_eq_right hjk, dite_eq_left hsucc, sum_fin_eq_single k fun i hi ↦ by
        by_cases hki : k.1 + 1 = i.1
        · rw [cauerStiffnessFactor_eq_zero LJ L (i := i) (j := j) (by omega) (by omega), zero_mul]
        · rw [cauerStiffnessFactor_eq_zero LJ L (i := i) (j := k) (Fin.val_ne_of_ne hi) hki,
            mul_zero]]
      rw [cauerStiffnessFactor_subdiag LJ L hsucc,
        cauerStiffnessFactor_diag_of_pos LJ L (by omega), neg_mul,
        show (⟨k.1 - 1, by omega⟩ : Fin N) = ⟨j.1, by omega⟩ from Fin.ext (by simp; omega),
        inv_sqrt_mul_self (hL _).le]
    · by_cases hpred : k.1 + 1 = j.1
      · rw [ite_eq_right hjk, dite_eq_right hsucc, dite_eq_left hpred,
          sum_fin_eq_single j fun i hi ↦ by
            by_cases hji : j.1 + 1 = i.1
            · rw [cauerStiffnessFactor_eq_zero LJ L (i := i) (j := k) (by omega) (by omega),
                mul_zero]
            · rw [cauerStiffnessFactor_eq_zero LJ L (i := i) (j := j) (Fin.val_ne_of_ne hi) hji,
                zero_mul]]
        rw [cauerStiffnessFactor_diag_of_pos LJ L (by omega),
          cauerStiffnessFactor_subdiag LJ L hpred, mul_neg,
          show (⟨j.1 - 1, by omega⟩ : Fin N) = ⟨k.1, by omega⟩ from Fin.ext (by simp; omega),
          inv_sqrt_mul_self (hL _).le]
      · rw [ite_eq_right hjk, dite_eq_right hsucc, dite_eq_right hpred]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        by_cases hij : i.1 = j.1
        · rw [cauerStiffnessFactor_eq_zero LJ L (i := i) (j := k) (by omega) (by omega), mul_zero]
        · by_cases hji : j.1 + 1 = i.1
          · rw [cauerStiffnessFactor_eq_zero LJ L (i := i) (j := k) (by omega) (by omega), mul_zero]
          · rw [cauerStiffnessFactor_eq_zero LJ L (i := i) (j := j) hij hji, zero_mul]

private lemma mulVec_cauerStiffnessFactor_injective {N : ℕ} {LJ : ℝ} {L : Fin N → ℝ}
    (hLJ : 0 < LJ) (hL : ∀ k, 0 < L k) :
    Function.Injective (cauerStiffnessFactor LJ L).mulVec := by
  intro u v huv
  let w := u - v
  have hw0 : cauerStiffnessFactor LJ L *ᵥ w = 0 := by simp [w, mulVec_sub, huv]
  suffices h : ∀ n (hn : n < N + 1), w ⟨n, hn⟩ = 0 by
    ext i; exact sub_eq_zero.mp (h i.1 i.2)
  intro n
  induction n with
  | zero =>
    intro hn
    have hrow := congrFun hw0 0
    rw [mulVec, dotProduct, sum_fin_eq_single (0 : Fin (N + 1)) fun j hj ↦ by
      rw [cauerStiffnessFactor_eq_zero LJ L (Fin.val_ne_of_ne hj.symm)
        (by simp), zero_mul],
      cauerStiffnessFactor_zero_zero, Pi.zero_apply] at hrow
    exact (mul_eq_zero.mp hrow).resolve_left (inv_ne_zero (Real.sqrt_ne_zero'.mpr hLJ))
  | succ m ih =>
    intro hm
    have hwm : w ⟨m, by omega⟩ = 0 := ih (by omega)
    have hrow := congrFun hw0 ⟨m + 1, hm⟩
    rw [mulVec, dotProduct, sum_fin_eq_add ⟨m, by omega⟩ ⟨m + 1, hm⟩
      (Fin.ne_of_val_ne (by simp)) fun j hj1 hj2 ↦ by
        rw [cauerStiffnessFactor_eq_zero LJ L (Fin.val_ne_of_ne hj2.symm)
          (fun h ↦ hj1 (Fin.ext (by dsimp at h ⊢; omega))), zero_mul],
      hwm, mul_zero, zero_add,
      cauerStiffnessFactor_diag_of_pos LJ L (by simp), Pi.zero_apply] at hrow
    exact (mul_eq_zero.mp hrow).resolve_left
      (inv_ne_zero (Real.sqrt_ne_zero'.mpr (hL ⟨m, by omega⟩)))

/-- Positive definiteness of the `(N + 1) × (N + 1)` augmented Type II Jacobi matrix `J_aug`. -/
theorem posDef_cauerTypeIIAugMatrix {N : ℕ} {C0 LJ : ℝ} {L cap : Fin N → ℝ}
    (hC0 : 0 < C0) (hLJ : 0 < LJ) (hL : ∀ k, 0 < L k) (hcap : ∀ k, 0 < cap k) :
    (Polynomial.jacobiMatrix (cauerTypeIIAugDiag C0 LJ L cap)
      (cauerTypeIIAugOffDiag C0 L cap) (N + 1)).PosDef := by
  have hM0 : (cauerLadderStiffnessMatrix LJ L).PosDef := by
    rw [← transpose_mul_cauerStiffnessFactor hLJ hL, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.PosDef.conjTranspose_mul_self _ (mulVec_cauerStiffnessFactor_injective hLJ hL)
  rw [← solgunDiVincenzo_similarity hC0 hcap]
  have hc : ∀ r : Fin (N + 1), 0 < (Fin.cons C0 cap : Fin (N + 1) → ℝ) r := Fin.cases hC0 hcap
  have hS_herm : (solgunDiVincenzoScale C0 cap)ᴴ = solgunDiVincenzoScale C0 cap := by
    dsimp only [solgunDiVincenzoScale]
    rw [Matrix.diagonal_conjTranspose]; rfl
  have hS_inj : Function.Injective (solgunDiVincenzoScale C0 cap).mulVec := by
    intro u v huv; ext i
    have hi := congrFun huv i
    dsimp only [solgunDiVincenzoScale] at hi
    rw [Matrix.mulVec_diagonal, Matrix.mulVec_diagonal] at hi
    exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ (by norm_num))
      (inv_ne_zero (Real.sqrt_ne_zero'.mpr (hc i)))) hi
  rw [show solgunDiVincenzoScale C0 cap * cauerLadderStiffnessMatrix LJ L *
      solgunDiVincenzoScale C0 cap =
    (solgunDiVincenzoScale C0 cap)ᴴ * cauerLadderStiffnessMatrix LJ L *
      solgunDiVincenzoScale C0 cap by rw [hS_herm]]
  exact hM0.conjTranspose_mul_mul_same hS_inj

/-- Generalized eigenvalue equivalence `det(z C - M_0) = 0 ↔ det(z I - J_aug) = 0`. -/
theorem solgunDiVincenzo_det_zero_iff {N : ℕ} {C0 LJ : ℝ} {L cap : Fin N → ℝ}
    (hC0 : 0 < C0) (hcap : ∀ k, 0 < cap k) (z : ℝ) :
    (z • cauerLadderCapMatrix C0 cap - cauerLadderStiffnessMatrix LJ L).det = 0 ↔
      (z • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) -
        Polynomial.jacobiMatrix (cauerTypeIIAugDiag C0 LJ L cap)
          (cauerTypeIIAugOffDiag C0 L cap) (N + 1)).det = 0 := by
  let S := solgunDiVincenzoScale C0 cap
  have hc : ∀ r : Fin (N + 1), 0 < (Fin.cons C0 cap : Fin (N + 1) → ℝ) r := Fin.cases hC0 hcap
  have hSCS : S * cauerLadderCapMatrix C0 cap * S = 1 := by
    ext i j
    dsimp only [S, solgunDiVincenzoScale, cauerLadderCapMatrix]
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · subst h
      calc ((-1 : ℝ) ^ i.1 * (Real.sqrt ((Fin.cons C0 cap : Fin (N + 1) → ℝ) i))⁻¹) *
            (Fin.cons C0 cap : Fin (N + 1) → ℝ) i *
            ((-1 : ℝ) ^ i.1 * (Real.sqrt ((Fin.cons C0 cap : Fin (N + 1) → ℝ) i))⁻¹)
          = ((-1 : ℝ) ^ i.1 * (-1 : ℝ) ^ i.1) *
              ((Real.sqrt ((Fin.cons C0 cap : Fin (N + 1) → ℝ) i))⁻¹ *
                (Real.sqrt ((Fin.cons C0 cap : Fin (N + 1) → ℝ) i))⁻¹) *
              (Fin.cons C0 cap : Fin (N + 1) → ℝ) i := by ring
        _ = 1 := by
          rw [neg_one_pow_mul_self, one_mul, inv_sqrt_mul_self (hc i).le,
            inv_mul_cancel₀ (hc i).ne']
    · simp
  have hconj : S * (z • cauerLadderCapMatrix C0 cap - cauerLadderStiffnessMatrix LJ L) * S =
      z • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) -
        Polynomial.jacobiMatrix (cauerTypeIIAugDiag C0 LJ L cap)
          (cauerTypeIIAugOffDiag C0 L cap) (N + 1) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hSCS,
      solgunDiVincenzo_similarity hC0 hcap]
  have hSdet : S.det ≠ 0 := by
    dsimp only [S, solgunDiVincenzoScale]
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦
      mul_ne_zero (pow_ne_zero _ (by norm_num)) (inv_ne_zero (Real.sqrt_ne_zero'.mpr (hc i)))
  rw [← hconj, Matrix.det_mul, Matrix.det_mul]
  simp [hSdet]

/-- Type I boundary condition equivalence along the imaginary axis:
`I * ω * Y_I(I * ω) + LJ⁻¹ = 0 ↔ G₀₀(ω^2) = -(L 0) / (ω^2 * LJ)`. -/
theorem cauerTypeI_boundaryCondition_iff_jacobiResolvent {N : ℕ} [NeZero N] {LJ : ℝ}
    {L cap : Fin N → ℝ} (hLJ : LJ ≠ 0) (hL : ∀ k, 0 < L k) (hcap : ∀ k, 0 < cap k)
    {ω : ℝ} (hω : ω ≠ 0)
    (hu_shifted : ∀ k, k < N →
      IsUnit (((ω : ℂ) ^ 2) • (1 : Matrix (Fin (N - k)) (Fin (N - k)) ℂ) -
        (Polynomial.jacobiMatrix (fun j ↦ cauerJacobiDiag L cap (j + k))
          (fun j ↦ cauerJacobiOffDiag L cap (j + k)) (N - k)).map Complex.ofReal))
    (hu_unshifted : ∀ k, k < N →
      IsUnit (((ω : ℂ) ^ 2) • (1 : Matrix (Fin (N - k)) (Fin (N - k)) ℂ) -
        (Polynomial.jacobiMatrix
          (cauerJacobiDiag (fun j : Fin (N - k) ↦ L ⟨j.1 + k, by omega⟩)
            (fun j : Fin (N - k) ↦ cap ⟨j.1 + k, by omega⟩))
          (cauerJacobiOffDiag (fun j : Fin (N - k) ↦ L ⟨j.1 + k, by omega⟩)
            (fun j : Fin (N - k) ↦ cap ⟨j.1 + k, by omega⟩))
          (N - k)).map Complex.ofReal)) :
    Complex.I * (ω : ℂ) * cauerTypeI L cap (Complex.I * (ω : ℂ)) + (LJ⁻¹ : ℂ) = 0 ↔
      jacobiResolvent (cauerJacobiDiag L cap) (cauerJacobiOffDiag L cap) N ((ω : ℂ) ^ 2) 0 0 =
        -(L 0 : ℂ) / ((ω : ℂ) ^ 2 * (LJ : ℂ)) := by
  have hres := cauerTypeI_imagAxis_eq_jacobiResolvent hL hcap hω hu_shifted hu_unshifted
  have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  have hL0 : (L 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hL 0).ne'
  have hLJ' : (LJ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hLJ
  have hbc : Complex.I * (ω : ℂ) * cauerTypeI L cap (Complex.I * (ω : ℂ)) =
      ((ω : ℂ) ^ 2 / (L 0 : ℂ)) *
        jacobiResolvent (cauerJacobiDiag L cap) (cauerJacobiOffDiag L cap) N ((ω : ℂ) ^ 2) 0 0 := by
    rw [← hres]; field_simp [hωc, hL0]; simp [Complex.I_sq]
  rw [hbc]
  constructor
  · intro h; field_simp [hωc, hL0, hLJ'] at h ⊢; linear_combination h
  · intro h; rw [h]; field_simp [hωc, hL0, hLJ']; ring

private lemma cauerTypeIIAugDiag_succ_shift {m : ℕ} (C0 LJ : ℝ) (L cap : Fin (m + 2) → ℝ)
    {j : ℕ} (hj : j < m + 1) :
    cauerTypeIIAugDiag C0 LJ (L ∘ Fin.succ) (cap ∘ Fin.succ) (j + 1) =
      cauerTypeIIAugDiag C0 LJ L cap (j + 2) := by
  rw [cauerTypeIIAugDiag_succ C0 LJ (L ∘ Fin.succ) (cap ∘ Fin.succ) hj,
    cauerTypeIIAugDiag_succ C0 LJ L cap (show j + 1 < m + 2 by omega)]
  have h0 : (⟨j, hj⟩ : Fin (m + 1)).succ = ⟨j + 1, by omega⟩ := Fin.ext rfl
  simp only [Function.comp_apply, h0]
  by_cases hj1 : j + 1 < m + 1
  · rw [dite_eq_left hj1, dite_eq_left (show j + 1 + 1 < m + 2 by omega)]
    have h1 : (⟨j + 1, hj1⟩ : Fin (m + 1)).succ = ⟨j + 1 + 1, by omega⟩ := Fin.ext rfl
    rw [h1]
  · rw [dite_eq_right hj1, dite_eq_right (show ¬ j + 1 + 1 < m + 2 by omega)]

private lemma cauerTypeIIAugOffDiag_succ_shift {m : ℕ} (C0 : ℝ) (L cap : Fin (m + 2) → ℝ)
    {j : ℕ} (hj1 : 1 ≤ j) (hj : j < m + 1) :
    cauerTypeIIAugOffDiag C0 (L ∘ Fin.succ) (cap ∘ Fin.succ) (j + 1) =
      cauerTypeIIAugOffDiag C0 L cap (j + 2) := by
  rw [cauerTypeIIAugOffDiag_succ C0 (L ∘ Fin.succ) (cap ∘ Fin.succ) hj,
    cauerTypeIIAugOffDiag_succ C0 L cap (show j + 1 < m + 2 by omega)]
  have hs1 : (⟨j, by omega⟩ : Fin (m + 2)) = Fin.succ ⟨j - 1, by omega⟩ :=
    Fin.ext (by simp; omega)
  have hs2 : (⟨j + 1, by omega⟩ : Fin (m + 3)) = Fin.succ ⟨j, by omega⟩ := Fin.ext rfl
  have hs3 : (⟨j, hj⟩ : Fin (m + 1)).succ = ⟨j + 1, by omega⟩ := Fin.ext rfl
  have hs4 : (⟨j - 1, by omega⟩ : Fin (m + 1)).succ = ⟨j, by omega⟩ :=
    Fin.ext (by simp; omega)
  rw [hs1, Fin.cons_succ, hs2, Fin.cons_succ]
  simp only [Function.comp_apply, hs3, hs4]

private lemma cauerTypeI_mul_s_eq_augTrailDenom :
    ∀ {N : ℕ} [NeZero N] {L cap : Fin N → ℝ} (_hL : ∀ k, 0 < L k) (_hcap : ∀ k, 0 < cap k)
      (C0 LJ : ℝ) {s : ℂ} (_hs : s ≠ 0)
      (_hD : ∀ k < N, jacobiCFDenom
        (fun j ↦ cauerTypeIIAugDiag C0 LJ L cap (j + k + 1))
        (fun j ↦ cauerTypeIIAugOffDiag C0 L cap (j + k + 1)) (N - k) (-s ^ 2) ≠ 0)
      (_hE : ∀ k (hk : k < N), jacobiCFDenom
        (fun j ↦ cauerTypeIIAugDiag C0 LJ L cap (j + k + 1))
        (fun j ↦ cauerTypeIIAugOffDiag C0 L cap (j + k + 1)) (N - k) (-s ^ 2) +
          (((cap ⟨k, hk⟩ * L ⟨k, hk⟩)⁻¹ : ℝ) : ℂ) ≠ 0),
      s * (L 0 : ℂ) * cauerTypeI L cap s =
        (jacobiCFDenom (fun j ↦ cauerTypeIIAugDiag C0 LJ L cap (j + 1))
          (fun j ↦ cauerTypeIIAugOffDiag C0 L cap (j + 1)) N (-s ^ 2) +
            (((cap 0 * L 0)⁻¹ : ℝ) : ℂ)) /
        jacobiCFDenom (fun j ↦ cauerTypeIIAugDiag C0 LJ L cap (j + 1))
          (fun j ↦ cauerTypeIIAugOffDiag C0 L cap (j + 1)) N (-s ^ 2)
  | 0, _, _, _, _, _, _, _, _, _, _, _ => absurd rfl (NeZero.ne (0 : ℕ))
  | 1, _, L, cap, hL, hcap, C0, LJ, s, hs, hD, _ => by
    set D1 := jacobiCFDenom (fun j ↦ cauerTypeIIAugDiag C0 LJ L cap (j + 1))
      (fun j ↦ cauerTypeIIAugOffDiag C0 L cap (j + 1)) 1 (-s ^ 2)
    have hD0 : D1 ≠ 0 := hD 0 (by omega)
    have hD1_eq : D1 = -s ^ 2 - (((cap 0 * L 0)⁻¹ : ℝ) : ℂ) := by
      dsimp only [D1]
      rw [jacobiCFDenom_one, cauerTypeIIAugDiag_succ C0 LJ L cap (by omega),
        dite_eq_right (by omega), add_zero]; rfl
    have hL0 : (L 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hL 0).ne'
    have hC0 : (cap 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hcap 0).ne'
    have hden : s * (L 0 : ℂ) + (s * (cap 0 : ℂ))⁻¹ = -((L 0 : ℂ) / s) * D1 := by
      rw [hD1_eq]; push_cast; field_simp [hs, hL0, hC0]; ring
    have hnum : D1 + (((cap 0 * L 0)⁻¹ : ℝ) : ℂ) = -s ^ 2 := by rw [hD1_eq]; ring
    rw [cauerTypeI_succ, cauerTypeI_zero, add_zero]
    change s * (L 0 : ℂ) * (s * (L 0 : ℂ) + (s * (cap 0 : ℂ))⁻¹)⁻¹ =
      (D1 + (((cap 0 * L 0)⁻¹ : ℝ) : ℂ)) / D1
    rw [hden, hnum]; field_simp [hs, hL0, hD0]
  | m + 2, _, L, cap, hL, hcap, C0, LJ, s, hs, hD, hE => by
    let L' : Fin (m + 1) → ℝ := L ∘ Fin.succ
    let cap' : Fin (m + 1) → ℝ := cap ∘ Fin.succ
    have hD_congr : ∀ k (hk : k < m + 1),
        jacobiCFDenom (fun j ↦ cauerTypeIIAugDiag C0 LJ L' cap' (j + k + 1))
          (fun j ↦ cauerTypeIIAugOffDiag C0 L' cap' (j + k + 1)) (m + 1 - k) (-s ^ 2) =
        jacobiCFDenom (fun j ↦ cauerTypeIIAugDiag C0 LJ L cap (j + (k + 1) + 1))
          (fun j ↦ cauerTypeIIAugOffDiag C0 L cap (j + (k + 1) + 1))
          (m + 2 - (k + 1)) (-s ^ 2) := fun k hk ↦ by
      rw [show m + 1 - k = m + 2 - (k + 1) from by omega]
      refine jacobiCFDenom_congr _ _ (fun j hj ↦ ?_) (fun j hj1 hj ↦ ?_)
      · simpa only [add_assoc] using
          cauerTypeIIAugDiag_succ_shift C0 LJ L cap (j := j + k) (by omega)
      · simpa only [add_assoc] using
          cauerTypeIIAugOffDiag_succ_shift C0 L cap (j := j + k) (by omega) (by omega)
    have hD' : ∀ k < m + 1, jacobiCFDenom (fun j ↦ cauerTypeIIAugDiag C0 LJ L' cap' (j + k + 1))
        (fun j ↦ cauerTypeIIAugOffDiag C0 L' cap' (j + k + 1)) (m + 1 - k) (-s ^ 2) ≠ 0 :=
      fun k hk ↦ (hD_congr k hk) ▸ hD (k + 1) (by omega)
    have hE' : ∀ k (hk : k < m + 1), jacobiCFDenom
        (fun j ↦ cauerTypeIIAugDiag C0 LJ L' cap' (j + k + 1))
        (fun j ↦ cauerTypeIIAugOffDiag C0 L' cap' (j + k + 1)) (m + 1 - k) (-s ^ 2) +
          (((cap' ⟨k, hk⟩ * L' ⟨k, hk⟩)⁻¹ : ℝ) : ℂ) ≠ 0 := fun k hk ↦ by
      rw [hD_congr k hk]
      have hsucc : (⟨k, hk⟩ : Fin (m + 1)).succ = ⟨k + 1, by omega⟩ := Fin.ext rfl
      simpa only [L', cap', Function.comp_apply, hsucc] using hE (k + 1) (by omega)
    have hIH := cauerTypeI_mul_s_eq_augTrailDenom (L := L') (cap := cap')
      (fun k ↦ hL k.succ) (fun k ↦ hcap k.succ) C0 LJ hs hD' hE'
    set D_t := jacobiCFDenom (fun j ↦ cauerTypeIIAugDiag C0 LJ L cap (j + 1))
      (fun j ↦ cauerTypeIIAugOffDiag C0 L cap (j + 1)) (m + 2) (-s ^ 2)
    set D' := jacobiCFDenom (fun j ↦ cauerTypeIIAugDiag C0 LJ L' cap' (j + 1))
      (fun j ↦ cauerTypeIIAugOffDiag C0 L' cap' (j + 1)) (m + 1) (-s ^ 2)
    have hDt_ne : D_t ≠ 0 := hD 0 (by omega)
    have hE0_ne : D_t + (((cap 0 * L 0)⁻¹ : ℝ) : ℂ) ≠ 0 := hE 0 (by omega)
    have hD'_ne : D' ≠ 0 := hD' 0 (by omega)
    have hDt_eq : D_t = -s ^ 2 - (((cap 0 * L 0)⁻¹ : ℝ) : ℂ) -
        (((cap 0 * L 1)⁻¹ : ℝ) : ℂ) - (((L 1 ^ 2 * cap 0 * cap 1)⁻¹ : ℝ) : ℂ) / D' := by
      dsimp only [D_t]; rw [jacobiCFDenom_succ_succ]
      have ha0 : cauerTypeIIAugDiag C0 LJ L cap (0 + 1) = (cap 0 * L 0)⁻¹ + (cap 0 * L 1)⁻¹ := by
        rw [cauerTypeIIAugDiag_succ C0 LJ L cap (by omega), dite_eq_left (by omega)]
        rfl
      have hb1 : (cauerTypeIIAugOffDiag C0 L cap (1 + 1)) ^ 2 = (L 1 ^ 2 * cap 0 * cap 1)⁻¹ := by
        rw [cauerTypeIIAugOffDiag_succ C0 L cap (by omega), fin_cons_succ_val _ _ le_rfl (by omega)]
        have h1 : (⟨1, by omega⟩ : Fin (m + 2)) = 1 := rfl
        have h0 : (⟨1 - 1, by omega⟩ : Fin (m + 2)) = 0 := rfl
        rw [h1, h0, inv_pow, mul_pow, Real.sq_sqrt (mul_pos (hcap 0) (hcap 1)).le]; ring
      have htail : jacobiCFDenom (fun k ↦ cauerTypeIIAugDiag C0 LJ L cap (k + 1 + 1))
            (fun k ↦ cauerTypeIIAugOffDiag C0 L cap (k + 1 + 1)) (m + 1) (-s ^ 2) = D' :=
        (hD_congr 0 (by omega)).symm
      rw [ha0, ← Complex.ofReal_pow, hb1, htail]; push_cast; ring
    have hL0 : (L 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hL 0).ne'
    have hL1 : (L 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hL 1).ne'
    have hC0 : (cap 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hcap 0).ne'
    have hC1 : (cap 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hcap 1).ne'
    have hY' : cauerTypeI L' cap' s =
        (D' + (((cap 1 * L 1)⁻¹ : ℝ) : ℂ)) / (s * (L 1 : ℂ) * D') := by
      change s * (L 1 : ℂ) * cauerTypeI L' cap' s =
        (D' + (((cap 1 * L 1)⁻¹ : ℝ) : ℂ)) / D' at hIH
      calc cauerTypeI L' cap' s
          = (s * (L 1 : ℂ) * cauerTypeI L' cap' s) / (s * (L 1 : ℂ)) := by field_simp [hs, hL1]
        _ = (D' + (((cap 1 * L 1)⁻¹ : ℝ) : ℂ)) / (s * (L 1 : ℂ) * D') := by
          rw [hIH, div_div, mul_comm D']
    set E₀ : ℂ := D_t + (((cap 0 * L 0)⁻¹ : ℝ) : ℂ)
    have hstep1 : s * (cap 0 : ℂ) + cauerTypeI L' cap' s = -(cap 0 : ℂ) / s * E₀ := by
      dsimp only [E₀]; rw [hY', hDt_eq]; push_cast
      field_simp [hs, hL0, hL1, hC0, hC1, hD'_ne]; ring
    have hE_mul : s * (L 0 : ℂ) + (-(cap 0 : ℂ) / s * E₀)⁻¹ =
        s * (L 0 : ℂ) * (E₀ - (((cap 0 * L 0)⁻¹ : ℝ) : ℂ)) / E₀ := by
      push_cast; field_simp [hs, hL0, hC0, hE0_ne]; ring
    have hstep2 : s * (L 0 : ℂ) + (s * (cap 0 : ℂ) + cauerTypeI L' cap' s)⁻¹ =
        s * (L 0 : ℂ) * D_t / E₀ := by
      rw [hstep1, hE_mul, show E₀ - (((cap 0 * L 0)⁻¹ : ℝ) : ℂ) = D_t by dsimp [E₀]; ring]
    rw [cauerTypeI_succ]
    change s * (L 0 : ℂ) * (s * (L 0 : ℂ) + (s * (cap 0 : ℂ) + cauerTypeI L' cap' s)⁻¹)⁻¹ =
      E₀ / D_t
    rw [hstep2, inv_div]; field_simp [hs, hL0, hDt_ne]

/-- Type II imaginary-axis boundary condition in terms of `jacobiCFDenom` of the augmented
`(N + 1) × (N + 1)` Jacobi matrix `J_aug`. -/
theorem cauerTypeII_imagAxis_boundaryCondition_eq_cfDenom {N : ℕ} {C0 LJ : ℝ}
    {L cap : Fin N → ℝ} (hC0 : 0 < C0) (hLJ : 0 < LJ) (hL : ∀ k, 0 < L k)
    (hcap : ∀ k, 0 < cap k) {ω : ℝ} (hω : ω ≠ 0)
    (hD : ∀ k < N, jacobiCFDenom
      (fun j ↦ cauerTypeIIAugDiag C0 LJ L cap (j + k + 1))
      (fun j ↦ cauerTypeIIAugOffDiag C0 L cap (j + k + 1)) (N - k) ((ω : ℂ) ^ 2) ≠ 0)
    (hE : ∀ k (hk : k < N), jacobiCFDenom
      (fun j ↦ cauerTypeIIAugDiag C0 LJ L cap (j + k + 1))
      (fun j ↦ cauerTypeIIAugOffDiag C0 L cap (j + k + 1)) (N - k) ((ω : ℂ) ^ 2) +
        (((cap ⟨k, hk⟩ * L ⟨k, hk⟩)⁻¹ : ℝ) : ℂ) ≠ 0) :
    Complex.I * (ω : ℂ) * cauerTypeII C0 L cap (Complex.I * (ω : ℂ)) + (LJ⁻¹ : ℂ) =
      -(C0 : ℂ) * jacobiCFDenom (cauerTypeIIAugDiag C0 LJ L cap)
        (cauerTypeIIAugOffDiag C0 L cap) (N + 1) ((ω : ℂ) ^ 2) := by
  set s : ℂ := Complex.I * (ω : ℂ)
  have hsq : -s ^ 2 = (ω : ℂ) ^ 2 := by dsimp only [s]; ring_nf; simp [Complex.I_sq]
  have hC0' : (C0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hC0.ne'
  have hLJ' : (LJ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hLJ.ne'
  have hss : s * (s * (C0 : ℂ)) = -(C0 : ℂ) * (ω : ℂ) ^ 2 := by
    calc s * (s * (C0 : ℂ)) = s ^ 2 * (C0 : ℂ) := by ring
      _ = -(ω : ℂ) ^ 2 * (C0 : ℂ) := by rw [neg_eq_iff_eq_neg.mp hsq]
      _ = -(C0 : ℂ) * (ω : ℂ) ^ 2 := by ring
  cases N with
  | zero =>
    rw [cauerTypeII_apply, cauerTypeI_zero, add_zero, jacobiCFDenom_one,
      cauerTypeIIAugDiag_zero, dite_eq_right (by omega), add_zero, hss]
    push_cast; field_simp [hC0', hLJ']; ring
  | succ m =>
    have hs_ne : s ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω)
    have hmul := cauerTypeI_mul_s_eq_augTrailDenom hL hcap C0 LJ hs_ne
      (fun k hk ↦ hsq.symm ▸ hD k hk) (fun k hk ↦ hsq.symm ▸ hE k hk)
    rw [hsq] at hmul
    set D_t := jacobiCFDenom (fun j ↦ cauerTypeIIAugDiag C0 LJ L cap (j + 1))
      (fun j ↦ cauerTypeIIAugOffDiag C0 L cap (j + 1)) (m + 1) ((ω : ℂ) ^ 2)
    have hDt_ne : D_t ≠ 0 := hD 0 (by omega)
    have hL0 : (L 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hL 0).ne'
    have hcap0 : (cap 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hcap 0).ne'
    have hY : s * cauerTypeI L cap s = (D_t + (((cap 0 * L 0)⁻¹ : ℝ) : ℂ)) / ((L 0 : ℂ) * D_t) := by
      calc s * cauerTypeI L cap s
          = (s * (L 0 : ℂ) * cauerTypeI L cap s) / (L 0 : ℂ) := by field_simp [hL0]
        _ = (D_t + (((cap 0 * L 0)⁻¹ : ℝ) : ℂ)) / ((L 0 : ℂ) * D_t) := by
          rw [hmul, div_div, mul_comm D_t]
    rw [cauerTypeII_apply, mul_add, hY, jacobiCFDenom_succ_succ]
    have ha0 : cauerTypeIIAugDiag C0 LJ L cap 0 = (C0 * LJ)⁻¹ + (C0 * L 0)⁻¹ := by
      rw [cauerTypeIIAugDiag_zero, dite_eq_left (by omega)]; rfl
    have hb1 : (((cauerTypeIIAugOffDiag C0 L cap 1 : ℝ) : ℂ)) ^ 2 =
        (((L 0 ^ 2 * C0 * cap 0)⁻¹ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow]
      congr 1
      change (cauerTypeIIAugOffDiag C0 L cap (0 + 1)) ^ 2 = (L 0 ^ 2 * C0 * cap 0)⁻¹
      rw [cauerTypeIIAugOffDiag_succ C0 L cap (by omega)]
      have h0' : (⟨0, by omega⟩ : Fin (m + 2)) = 0 := rfl
      have h0 : (⟨0, by omega⟩ : Fin (m + 1)) = 0 := rfl
      rw [h0', Fin.cons_zero, h0, inv_pow, mul_pow, Real.sq_sqrt (mul_pos hC0 (hcap 0)).le]; ring
    have hD_fold : jacobiCFDenom (fun k ↦ cauerTypeIIAugDiag C0 LJ L cap (k + 1))
        (fun k ↦ cauerTypeIIAugOffDiag C0 L cap (k + 1)) (m + 1) ((ω : ℂ) ^ 2) = D_t := rfl
    rw [ha0, hb1, hss, hD_fold]; push_cast
    field_simp [hL0, hC0', hcap0, hLJ', hDt_ne]; ring

private lemma cauerBidiagFactor_mul_transpose {N : ℕ} {L cap : Fin N → ℝ}
    (hL : ∀ k, 0 < L k) (hcap : ∀ k, 0 < cap k) (C0 LJ : ℝ) :
    cauerBidiagFactor L cap * (cauerBidiagFactor L cap)ᵀ =
      Polynomial.jacobiMatrix (fun j ↦ cauerTypeIIAugDiag C0 LJ L cap (j + 1))
        (fun j ↦ cauerTypeIIAugOffDiag C0 L cap (j + 1)) N := by
  ext j k
  rw [Matrix.mul_apply, Polynomial.jacobiMatrix_apply]
  simp only [Matrix.transpose_apply]
  by_cases hjk : j.1 = k.1
  · have heq : j = k := Fin.ext hjk; subst heq
    rw [ite_eq_left rfl, cauerTypeIIAugDiag_succ C0 LJ L cap j.2]
    by_cases hjn : j.1 + 1 < N
    · let jn : Fin N := ⟨j.1 + 1, hjn⟩
      rw [sum_fin_eq_add j jn (Fin.ne_of_val_ne (by dsimp [jn]; omega)) fun i hi1 hi2 ↦ by
        rw [cauerBidiagFactor_eq_zero L cap (Fin.val_ne_of_ne hi1.symm)
          (fun h ↦ hi2 (Fin.ext (by dsimp [jn]; omega))), zero_mul]]
      rw [cauerBidiagFactor_diag, cauerBidiagFactor_succ L cap (show j.1 + 1 = jn.1 by dsimp [jn]),
        inv_sqrt_mul_self (mul_nonneg (hL j).le (hcap j).le),
        inv_sqrt_mul_self (mul_nonneg (hcap j).le (hL jn).le), dite_eq_left hjn]
      simp [jn, mul_comm]
    · rw [sum_fin_eq_single j fun i hi ↦ by
        rw [cauerBidiagFactor_eq_zero L cap (Fin.val_ne_of_ne hi.symm)
          (by have := i.2; omega), zero_mul],
        cauerBidiagFactor_diag, inv_sqrt_mul_self (mul_nonneg (hL j).le (hcap j).le),
        dite_eq_right hjn, add_zero, mul_comm]
  · by_cases hsucc : j.1 + 1 = k.1
    · rw [ite_eq_right hjk, ite_eq_left hsucc, sum_fin_eq_single k fun i hi ↦ by
        by_cases hki : k.1 + 1 = i.1
        · rw [cauerBidiagFactor_eq_zero L cap (i := j) (j := i) (by omega) (by omega), zero_mul]
        · rw [cauerBidiagFactor_eq_zero L cap (i := k) (j := i) (Fin.val_ne_of_ne hi.symm) hki,
            mul_zero],
        cauerBidiagFactor_succ L cap hsucc, cauerBidiagFactor_diag,
        inv_sqrt_cauer_offdiag (hcap j).le (hL k).le,
        cauerTypeIIAugOffDiag_succ C0 L cap k.2,
        fin_cons_succ_val C0 cap (by omega) (by omega)]
      have hj_eq : (⟨k.1 - 1, by omega⟩ : Fin N) = j := Fin.ext (by simp; omega)
      have hk_eq : (⟨k.1, k.2⟩ : Fin N) = k := rfl
      rw [hj_eq, hk_eq]
    · by_cases hpred : k.1 + 1 = j.1
      · rw [ite_eq_right hjk, ite_eq_right hsucc, ite_eq_left hpred,
          sum_fin_eq_single j fun i hi ↦ by
            by_cases hji : j.1 + 1 = i.1
            · rw [cauerBidiagFactor_eq_zero L cap (i := k) (j := i) (by omega) (by omega), mul_zero]
            · rw [cauerBidiagFactor_eq_zero L cap (i := j) (j := i) (Fin.val_ne_of_ne hi.symm) hji,
                zero_mul],
          cauerBidiagFactor_diag, cauerBidiagFactor_succ L cap hpred, mul_comm,
          inv_sqrt_cauer_offdiag (hcap k).le (hL j).le,
          cauerTypeIIAugOffDiag_succ C0 L cap j.2,
          fin_cons_succ_val C0 cap (by omega) (by omega)]
        have hk_eq : (⟨j.1 - 1, by omega⟩ : Fin N) = k := Fin.ext (by simp; omega)
        have hj_eq : (⟨j.1, j.2⟩ : Fin N) = j := rfl
        rw [hk_eq, hj_eq]
      · rw [ite_eq_right hjk, ite_eq_right hsucc, ite_eq_right hpred]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        by_cases hji : j.1 = i.1
        · rw [cauerBidiagFactor_eq_zero L cap (i := k) (j := i) (by omega) (by omega), mul_zero]
        · by_cases hji1 : j.1 + 1 = i.1
          · rw [cauerBidiagFactor_eq_zero L cap (i := k) (j := i) (by omega) (by omega), mul_zero]
          · rw [cauerBidiagFactor_eq_zero L cap (i := j) (j := i) hji hji1, zero_mul]

private lemma eigenvaluesInc_eq_eigenvalues' {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (i : Fin (Fintype.card (Fin n))) :
    hA.eigenvaluesInc i = hA.eigenvalues (Fintype.equivOfCardEq (Fintype.card_fin _) i.rev) := by
  simp [Matrix.IsHermitian.eigenvalues, Matrix.IsHermitian.eigenvaluesInc_def]

/-- **Strict interlacing of dressed and bare Type II eigenvalues**: the `N + 1` positive dressed
eigenvalues of the augmented Jacobi matrix `J_aug` strictly interlace the `N` positive bare
eigenvalues of the Cauer Type I Jacobi matrix `J_I`. -/
theorem cauerTypeII_dressed_strict_interlacing {N : ℕ} {C0 LJ : ℝ} {L cap : Fin N → ℝ}
    (hC0 : 0 < C0) (hLJ : 0 < LJ) (hL : ∀ k, 0 < L k) (hcap : ∀ k, 0 < cap k) :
    let hI := Polynomial.jacobiMatrix_isHermitian (cauerJacobiDiag L cap)
      (cauerJacobiOffDiag L cap) N
    let hAug := Polynomial.jacobiMatrix_isHermitian (cauerTypeIIAugDiag C0 LJ L cap)
      (cauerTypeIIAugOffDiag C0 L cap) (N + 1)
    StrictMono hI.eigenvaluesInc ∧ StrictMono hAug.eigenvaluesInc ∧
      (∀ k : Fin (Fintype.card (Fin (N + 1))), 0 < hAug.eigenvaluesInc k) ∧
      (∀ k : Fin (Fintype.card (Fin N)),
        0 < hAug.eigenvaluesInc (Fin.cast (by simp) k.castSucc) ∧
        hAug.eigenvaluesInc (Fin.cast (by simp) k.castSucc) < hI.eigenvaluesInc k ∧
        hI.eigenvaluesInc k < hAug.eigenvaluesInc (Fin.cast (by simp) k.succ)) := by
  intro hI hAug
  set hTrail := Polynomial.jacobiMatrix_isHermitian
    (fun j ↦ cauerTypeIIAugDiag C0 LJ L cap (j + 1))
    (fun j ↦ cauerTypeIIAugOffDiag C0 L cap (j + 1)) N
  have hchar : (Polynomial.jacobiMatrix (cauerJacobiDiag L cap)
        (cauerJacobiOffDiag L cap) N).charpoly =
      (Polynomial.jacobiMatrix (fun j ↦ cauerTypeIIAugDiag C0 LJ L cap (j + 1))
        (fun j ↦ cauerTypeIIAugOffDiag C0 L cap (j + 1)) N).charpoly := by
    rw [← transpose_mul_cauerBidiagFactor hL hcap, Matrix.charpoly_mul_comm,
      cauerBidiagFactor_mul_transpose hL hcap C0 LJ]
  have heig : hI.eigenvalues = hTrail.eigenvalues :=
    (Matrix.IsHermitian.eigenvalues_eq_eigenvalues_iff hI hTrail).mpr hchar
  have heigInc : ∀ k : Fin (Fintype.card (Fin N)),
      hI.eigenvaluesInc k = hTrail.eigenvaluesInc k := fun k ↦ by
    rw [eigenvaluesInc_eq_eigenvalues' hI k, eigenvaluesInc_eq_eigenvalues' hTrail k, heig]
  have hb_I := (isStrictJacobiParams_iff _ _).mp (isStrictJacobiParams_cauerJacobiOffDiag hL hcap)
  have hb_Aug := (isStrictJacobiParams_iff _ _).mp
    (isStrictJacobiParams_cauerTypeIIAugOffDiag hC0 hL hcap)
  have hAug_pos : ∀ k : Fin (Fintype.card (Fin (N + 1))), 0 < hAug.eigenvaluesInc k := fun k ↦ by
    rw [eigenvaluesInc_eq_eigenvalues' hAug k]
    exact (posDef_cauerTypeIIAugMatrix hC0 hLJ hL hcap).eigenvalues_pos _
  refine ⟨jacobi_eigenvalues_strictMono fun k hk1 hk ↦ (hb_I k hk1 hk).ne',
    jacobi_eigenvalues_strictMono fun k hk1 hk ↦ (hb_Aug k hk1 hk).ne', hAug_pos, fun k ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := jacobi_strict_interlacing (a := cauerTypeIIAugDiag C0 LJ L cap)
    (b := cauerTypeIIAugOffDiag C0 L cap) (fun k hk1 hk ↦ (hb_Aug k hk1 hk).ne') k
  rw [← heigInc k] at hlo hhi
  exact ⟨hAug_pos _, hlo, hhi⟩

/-! ### Section 2: Tight-Binding Uniform Ladder Spectrum -/

/-- Tight-binding uniform Jacobi matrix with diagonal `2 * ω0 ^ 2` and off-diagonal `ω0 ^ 2`. -/
def uniformJacobiMatrix (N : ℕ) (ω0 : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Polynomial.jacobiMatrix (fun _ ↦ 2 * ω0 ^ 2) (fun _ ↦ ω0 ^ 2) N

theorem uniformJacobiMatrix_apply (N : ℕ) (ω0 : ℝ) (i j : Fin N) :
    uniformJacobiMatrix N ω0 i j =
      Polynomial.jacobiMatrix (fun _ ↦ 2 * ω0 ^ 2) (fun _ ↦ ω0 ^ 2) N i j := by rfl

/-- Standing-wave eigenvector `(-1)^j * sin((k + 1)(j + 1)π / (N + 1))` of the uniform `N × N`
tight-binding Jacobi matrix. -/
def uniformStandingWave (N : ℕ) (k j : Fin N) : ℝ :=
  (-1 : ℝ) ^ j.1 *
    Real.sin (((k.1 + 1 : ℕ) : ℝ) * ((j.1 + 1 : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ))

theorem uniformStandingWave_apply (N : ℕ) (k j : Fin N) :
    uniformStandingWave N k j = (-1 : ℝ) ^ j.1 *
      Real.sin (((k.1 + 1 : ℕ) : ℝ) * ((j.1 + 1 : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ)) := by
  rfl

/-- Exact standing-wave eigenvector equation for the uniform tight-binding Jacobi matrix. -/
theorem uniformJacobiMatrix_mulVec_standingWave (N : ℕ) (ω0 : ℝ) (k : Fin N) :
    uniformJacobiMatrix N ω0 *ᵥ uniformStandingWave N k =
      (2 * ω0 ^ 2 * (1 - Real.cos (((k.1 + 1 : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ)))) •
        uniformStandingWave N k := by
  ext j
  set θ : ℝ := ((k.1 + 1 : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ)
  set φ : ℝ := ((j.1 + 1 : ℕ) : ℝ) * θ
  have hmul : (uniformJacobiMatrix N ω0 *ᵥ uniformStandingWave N k) j =
      (if h : 0 < j.1 then ω0 ^ 2 * uniformStandingWave N k ⟨j.1 - 1, by omega⟩ else 0) +
        2 * ω0 ^ 2 * uniformStandingWave N k j +
        (if h : j.1 + 1 < N then ω0 ^ 2 * uniformStandingWave N k ⟨j.1 + 1, h⟩ else 0) :=
    jacobiMatrix_mulVec_apply _ _ (uniformStandingWave N k) j
  have hleft : (if h : 0 < j.1 then ω0 ^ 2 * uniformStandingWave N k ⟨j.1 - 1, by omega⟩ else 0) =
      -(ω0 ^ 2 * (-1 : ℝ) ^ j.1 * Real.sin ((j.1 : ℝ) * θ)) := by
    by_cases hj0 : 0 < j.1
    · rw [dite_eq_left hj0, uniformStandingWave_apply]
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j.1 ≠ 0)
      have hpow : (-1 : ℝ) ^ (⟨j.1 - 1, by omega⟩ : Fin N).1 = -((-1 : ℝ) ^ j.1) := by
        have hidx : (⟨j.1 - 1, by omega⟩ : Fin N).1 = m := by simp [hm]
        rw [hidx, hm, pow_succ]; ring
      have harg : ((⟨j.1 - 1, by omega⟩ : Fin N).1 + 1 : ℕ) = j.1 := by simp [hm]
      rw [hpow, harg]
      dsimp only [θ]; ring
    · have hj_eq : j.1 = 0 := by omega
      rw [dite_eq_right hj0, hj_eq]; simp
  have hright : (if h : j.1 + 1 < N then
        ω0 ^ 2 * uniformStandingWave N k ⟨j.1 + 1, h⟩ else 0) =
      -(ω0 ^ 2 * (-1 : ℝ) ^ j.1 * Real.sin (((j.1 + 2 : ℕ) : ℝ) * θ)) := by
    by_cases hjn : j.1 + 1 < N
    · rw [dite_eq_left hjn, uniformStandingWave_apply, pow_succ]
      dsimp only [θ]; push_cast; ring_nf
    · rw [dite_eq_right hjn]
      have hjN : j.1 + 2 = N + 1 := by omega
      have hN0 : ((N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
      have harg : (((j.1 + 2 : ℕ) : ℝ) * θ) = ((k.1 + 1 : ℕ) : ℝ) * Real.pi := by
        rw [hjN]; dsimp only [θ]; field_simp [hN0]
      rw [harg, Real.sin_nat_mul_pi, mul_zero, neg_zero]
  have hphi_sub : ((j.1 : ℝ) * θ) = φ - θ := by dsimp only [φ]; push_cast; ring
  have hphi_add : (((j.1 + 2 : ℕ) : ℝ) * θ) = φ + θ := by dsimp only [φ]; push_cast; ring
  have htrig : Real.sin (φ - θ) + Real.sin (φ + θ) = 2 * Real.sin φ * Real.cos θ := by
    rw [Real.sin_sub, Real.sin_add]; ring
  rw [hmul, hleft, hright, hphi_sub, hphi_add]
  simp only [Pi.smul_apply, smul_eq_mul, uniformStandingWave_apply]
  have hu : Real.sin (((k.1 + 1 : ℕ) : ℝ) * ((j.1 + 1 : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ)) =
      Real.sin φ := by dsimp only [φ, θ]; ring_nf
  rw [hu]
  linear_combination -((-1 : ℝ) ^ j.1 * ω0 ^ 2) * htrig

private lemma uniformStandingWave_ne_zero {N : ℕ} (k : Fin N) :
    uniformStandingWave N k ≠ 0 := by
  intro h0
  have hN : 0 < N := k.pos
  have h0_eq := congrFun h0 ⟨0, hN⟩
  rw [uniformStandingWave_apply, pow_zero, one_mul, Pi.zero_apply] at h0_eq
  have hpos : 0 < ((k.1 + 1 : ℕ) : ℝ) * ((0 + 1 : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ) := by
    positivity
  have hlt : ((k.1 + 1 : ℕ) : ℝ) * ((0 + 1 : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ) < Real.pi := by
    have hkn : (((k.1 + 1 : ℕ) : ℝ)) < ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_lt_succ k.2
    have hNpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    rw [Nat.cast_one, mul_one, div_lt_iff₀ hNpos, mul_comm Real.pi]
    exact mul_lt_mul_of_pos_right hkn Real.pi_pos
  exact (Real.sin_pos_of_pos_of_lt_pi hpos hlt).ne' h0_eq

private lemma strictMono_fin_id {N : ℕ} (φ : Fin N → Fin N) (hφ : StrictMono φ) :
    ∀ i : Fin N, φ i = i := by
  have hlo : ∀ n (hn : n < N), n ≤ (φ ⟨n, hn⟩).1 := by
    intro n
    induction n with
    | zero => intro _; exact Nat.zero_le _
    | succ m ih =>
      intro hm
      have hlt : φ ⟨m, by omega⟩ < φ ⟨m + 1, hm⟩ := hφ (by simp [Fin.lt_def])
      have := ih (by omega)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt this hlt)
  have hhi : ∀ d (i : Fin N), N - 1 - i.1 = d → (φ i).1 ≤ i.1 := by
    intro d
    induction d with
    | zero => intro i hd; have := (φ i).2; omega
    | succ d ih =>
      intro i hd
      have hi1 : i.1 + 1 < N := by have := i.2; omega
      have hlt : φ i < φ ⟨i.1 + 1, hi1⟩ := hφ (by simp [Fin.lt_def])
      have hstep := ih ⟨i.1 + 1, hi1⟩ (by simp; omega)
      exact Nat.le_of_lt_succ (lt_of_lt_of_le hlt hstep)
  intro i
  exact Fin.ext (le_antisymm (hhi (N - 1 - i.1) i rfl) (hlo i.1 i.2))

/-- Exact tight-binding eigenvalues `2 * ω0 ^ 2 * (1 - cos ((k + 1) * π / (N + 1)))` of the
uniform `N × N` Jacobi matrix `uniformJacobiMatrix N ω0`, listed in strictly increasing order. -/
theorem uniformJacobiMatrix_eigenvaluesInc (N : ℕ) (ω0 : ℝ)
    (k : Fin (Fintype.card (Fin N))) :
    (Polynomial.jacobiMatrix_isHermitian (fun _ ↦ 2 * ω0 ^ 2) (fun _ ↦ ω0 ^ 2) N).eigenvaluesInc
        k =
      2 * ω0 ^ 2 * (1 - Real.cos (((k.1 + 1 : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ))) := by
  by_cases hω : ω0 = 0
  · subst hω
    set hJ := Polynomial.jacobiMatrix_isHermitian (fun _ ↦ 2 * (0 : ℝ) ^ 2) (fun _ ↦ (0 : ℝ) ^ 2) N
    rw [eigenvaluesInc_eq_eigenvalues' hJ k]
    have hmul : Polynomial.jacobiMatrix (fun _ ↦ 2 * (0 : ℝ) ^ 2) (fun _ ↦ (0 : ℝ) ^ 2) N *ᵥ
        ⇑(hJ.eigenvectorBasis (Fintype.equivOfCardEq (Fintype.card_fin _) k.rev)) = 0 := by
      ext i; simp [jacobiMatrix_mulVec_apply]
    have heig := hJ.mulVec_eigenvectorBasis (Fintype.equivOfCardEq (Fintype.card_fin _) k.rev)
    rw [hmul] at heig
    have hv : (⇑(hJ.eigenvectorBasis (Fintype.equivOfCardEq (Fintype.card_fin _) k.rev)) :
        Fin N → ℝ) ≠ 0 :=
      (WithLp.ofLp_eq_zero 2).ne.mpr (hJ.eigenvectorBasis.orthonormal.ne_zero _)
    have h0 := (smul_eq_zero.mp heig.symm).resolve_right hv
    rw [h0]; simp
  · set hJ := Polynomial.jacobiMatrix_isHermitian (fun _ ↦ 2 * ω0 ^ 2) (fun _ ↦ ω0 ^ 2) N
    let lam : Fin N → ℝ := fun r ↦
      2 * ω0 ^ 2 * (1 - Real.cos (((r.1 + 1 : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ)))
    have hmem : ∀ r : Fin N, ∃ m : Fin (Fintype.card (Fin N)), lam r = hJ.eigenvaluesInc m := by
      intro r
      have hv := uniformJacobiMatrix_mulVec_standingWave N ω0 r
      dsimp only [uniformJacobiMatrix] at hv
      have hker : (lam r • (1 : Matrix (Fin N) (Fin N) ℝ) -
          Polynomial.jacobiMatrix (fun _ ↦ 2 * ω0 ^ 2) (fun _ ↦ ω0 ^ 2) N) *ᵥ
            uniformStandingWave N r = 0 := by
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hv, sub_self]
      have hdet_r : (lam r • (1 : Matrix (Fin N) (Fin N) ℝ) -
          Polynomial.jacobiMatrix (fun _ ↦ 2 * ω0 ^ 2) (fun _ ↦ ω0 ^ 2) N).det = 0 :=
        Matrix.exists_mulVec_eq_zero_iff.mp ⟨uniformStandingWave N r,
          uniformStandingWave_ne_zero r, hker⟩
      have hdet_c : ((lam r : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) -
          (Polynomial.jacobiMatrix (fun _ ↦ 2 * ω0 ^ 2) (fun _ ↦ ω0 ^ 2) N).map
            Complex.ofReal).det = 0 := by
        have hm : (Complex.ofRealHom.mapMatrix (lam r • (1 : Matrix (Fin N) (Fin N) ℝ) -
            Polynomial.jacobiMatrix (fun _ ↦ 2 * ω0 ^ 2) (fun _ ↦ ω0 ^ 2) N)) =
            ((lam r : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) -
              (Polynomial.jacobiMatrix (fun _ ↦ 2 * ω0 ^ 2) (fun _ ↦ ω0 ^ 2) N).map
                Complex.ofReal) := by
          ext i j; simp [Matrix.one_apply]; split_ifs <;> simp
        rw [← hm, ← RingHom.map_det Complex.ofRealHom, hdet_r, map_zero]
      exact (det_smul_one_sub_jacobiMatrix_eq_zero_iff_eigenvaluesInc _ _ N (lam r)).mp hdet_c
    have hlam_mono : StrictMono lam := fun a b hab ↦ by
      have ha0 : 0 ≤ ((a.1 + 1 : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ) := by positivity
      have hb0 : 0 ≤ ((b.1 + 1 : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ) := by positivity
      have ha_le : ((a.1 + 1 : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_succ a.2.le
      have hb_le : ((b.1 + 1 : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_succ b.2.le
      have ha_pi : ((a.1 + 1 : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ) ≤ Real.pi := by
        have hNpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
        rw [div_le_iff₀ hNpos, mul_comm Real.pi]
        exact mul_le_mul_of_nonneg_right ha_le Real.pi_pos.le
      have hb_pi : ((b.1 + 1 : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ) ≤ Real.pi := by
        have hNpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
        rw [div_le_iff₀ hNpos, mul_comm Real.pi]
        exact mul_le_mul_of_nonneg_right hb_le Real.pi_pos.le
      have hlt : ((a.1 + 1 : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ) <
          ((b.1 + 1 : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ) := by
        have hNpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
        exact div_lt_div_of_pos_right
          (mul_lt_mul_of_pos_right (by exact_mod_cast Nat.succ_lt_succ hab) Real.pi_pos) hNpos
      have hcos := Real.strictAntiOn_cos ⟨ha0, ha_pi⟩ ⟨hb0, hb_pi⟩ hlt
      have h2w : 0 < 2 * ω0 ^ 2 := mul_pos two_pos (sq_pos_of_ne_zero hω)
      dsimp [lam]; nlinarith
    have hJ_mono : StrictMono hJ.eigenvaluesInc :=
      jacobi_eigenvalues_strictMono fun _ _ _ ↦ sq_pos_of_ne_zero hω |>.ne'
    choose φ hφ using hmem
    let e : Fin (Fintype.card (Fin N)) ≃o Fin N :=
      Fin.castOrderIso (Fintype.card_fin N)
    let ψ : Fin N → Fin N := fun r ↦ e (φ r)
    have hψ_mono : StrictMono ψ := fun a b hab ↦ by
      have hlt : hJ.eigenvaluesInc (φ a) < hJ.eigenvaluesInc (φ b) := by
        rw [← hφ a, ← hφ b]; exact hlam_mono hab
      exact e.strictMono (hJ_mono.lt_iff_lt.mp hlt)
    have hψ_id := strictMono_fin_id ψ hψ_mono (e k)
    have hφ_eq : φ (e k) = k := by
      have h1 : e (φ (e k)) = e k := hψ_id
      exact e.injective h1
    have hres := hφ (e k)
    rw [hφ_eq] at hres
    simpa [lam, e] using hres.symm

end

end Papers.arxiv_2601_04407

end
