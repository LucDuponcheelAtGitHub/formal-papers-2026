module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pravesh K. Kothari, Andrew D. Lin, "An
   Approximate Cauchy-Schwarz Inequality and Improved Bounds for Sherali-Adams Refutation of
   Semirandom CSPs", arXiv:2608.18048v1, https://arxiv.org/abs/2608.18048. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18048.KikuchiMatrices

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# O'Donnell–Schramm $2$-XOR Sherali–Adams Spectral Refutation

This module formalizes the core O'Donnell–Schramm $2$-XOR Sherali–Adams spectral refutation
theorem (`os19_two_xor_refutation`, Fact A.3 / `[OS19, Theorem 3.6, Corollary 3.7]`) under
standard Lean axioms, building on `Papers.arxiv_2608_18048.KikuchiMatrices`.

The counterexample to the unscaled threshold $\eta > \min(\pi_*^{-1/2}, \rho)$ is in
`Papers.arxiv_2608_18048.OS19Counterexample`, and zero-row / tensor-power extensions are in
`Papers.arxiv_2608_18048.OS19TensorRefutation`.

## Main declarations

- `mem_spectrum_complex_matrix_iff`, `realMatrixSpectralRadius_normWalkMatrix_pos_of_symm`.
- `os19StepCount`, `one_le_os19StepCount`, `os19StepCount_eq_ceil`, `os19StepCount_le_of_le`,
  `os19SampleCount`, `os19SampleCount_mono`, `os19Locality`, `two_le_os19Locality`,
  `os19_two_xor_refutation`.

## Source correspondence

- `main.tex` (`arXiv:2608.18048v1`):
  - Appendix A, Fact A.3 (lines 721–728, citing O'Donnell–Schramm
    `[OS19, Theorem 3.6, Corollary 3.7]`):
    `os19StepCount`, `os19SampleCount`, `os19Locality`, `os19_two_xor_refutation`.
-/

public section
noncomputable section

namespace Papers.arxiv_2608_18048

open Finset Cslib.BitString
open scoped BigOperators ENNReal NNReal Matrix Matrix.Norms.L2Operator

local notation "σ" => Cslib.BitString.signVal
local notation "Ω[" ι "]" => (ι → Bool)

/-! ### 1. Complex Matrix Spectrum Helper and Step / Sample / Locality Parameters -/

/-- Eigenvalue characterization of the complex spectrum of a finite matrix. -/
lemma mem_spectrum_complex_matrix_iff {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℂ) (μ : ℂ) :
    μ ∈ spectrum ℂ M ↔ ∃ v : α → ℂ, v ≠ 0 ∧ M *ᵥ v = μ • v := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨fun ⟨v, hv, h0⟩ ↦ ⟨v, hv, ?_⟩, fun ⟨v, hv, hmv⟩ ↦ ⟨v, hv, ?_⟩⟩
  · have hsub : (algebraMap ℂ (Matrix α α ℂ) μ) *ᵥ v - M *ᵥ v = 0 := by
      rwa [← Matrix.sub_mulVec]
    have halg : (algebraMap ℂ (Matrix α α ℂ) μ) *ᵥ v = μ • v := by
      ext i; simp [Matrix.algebraMap_eq_diagonal, Matrix.mulVec_diagonal]
    exact (sub_eq_zero.mp (halg ▸ hsub)).symm
  · rw [Matrix.sub_mulVec, hmv]
    ext i; simp [Matrix.algebraMap_eq_diagonal, Matrix.mulVec_diagonal]

/-- Step count $\ell := \max(1, \lceil \frac{1}{4} \log(4 \eta^2 \pi_* / 25) /
\log(5 \rho / (2 \eta)) \rceil_+)$ for the O'Donnell–Schramm spectral walk decomposition. -/
@[expose] def os19StepCount (π_star ρ η : ℝ) : ℕ :=
  max 1 ⌈(1 / 4 : ℝ) * Real.log (4 * η ^ 2 * π_star / 25) / Real.log (5 * ρ / (2 * η))⌉₊

lemma one_le_os19StepCount (π_star ρ η : ℝ) : 1 ≤ os19StepCount π_star ρ η :=
  le_max_left 1 _

/-- When $0 < \pi_* \le 1$, $0 < \rho$, $0 < \eta \le 1$, and $\frac{5}{2} \rho < \eta$, the
log-ratio is strictly positive so `os19StepCount` equals the unguarded ceiling directly. -/
lemma os19StepCount_eq_ceil {π_star ρ η : ℝ} (hπ0 : 0 < π_star) (hπ1 : π_star ≤ 1)
    (hρ0 : 0 < ρ) (hη0 : 0 < η) (hη1 : η ≤ 1) (hρ : (5 / 2 : ℝ) * ρ < η) :
    os19StepCount π_star ρ η =
      ⌈(1 / 4 : ℝ) * Real.log (4 * η ^ 2 * π_star / 25) / Real.log (5 * ρ / (2 * η))⌉₊ := by
  have hnum_lt : 4 * η ^ 2 * π_star / 25 < 1 := by
    have h1 : η ^ 2 ≤ 1 := by nlinarith
    have h2 : η ^ 2 * π_star ≤ 1 := by nlinarith
    linarith
  have hnum : Real.log (4 * η ^ 2 * π_star / 25) < 0 :=
    Real.log_neg (by positivity) hnum_lt
  have hden : Real.log (5 * ρ / (2 * η)) < 0 :=
    Real.log_neg (by positivity) ((div_lt_one (by positivity)).mpr (by linarith))
  have hpos : 0 < (1 / 4 : ℝ) * Real.log (4 * η ^ 2 * π_star / 25) / Real.log (5 * ρ / (2 * η)) :=
    div_pos_of_neg_of_neg (by linarith) hden
  exact max_eq_right (Nat.ceil_pos.mpr hpos)

/-- Monotonicity of `os19StepCount` with respect to a lower bound on $\pi_*$ and an upper bound
on $\rho$. -/
lemma os19StepCount_le_of_le {π_star π_lb ρ ρ_ub η : ℝ} (hπ0 : 0 < π_lb) (hπ : π_lb ≤ π_star)
    (hπ1 : π_star ≤ 1) (hρ0 : 0 < ρ) (hρ_le : ρ ≤ ρ_ub) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hρ_ub : (5 / 2 : ℝ) * ρ_ub < η) :
    os19StepCount π_star ρ η ≤ os19StepCount π_lb ρ_ub η := by
  have hnum_lt : 4 * η ^ 2 * π_star / 25 < 1 := by
    have h1 : η ^ 2 ≤ 1 := by nlinarith
    have h2 : η ^ 2 * π_star ≤ 1 := by nlinarith
    linarith
  have hπ_star_pos : 0 < π_star := hπ0.trans_le hπ
  have hρ_ub_pos : 0 < ρ_ub := hρ0.trans_le hρ_le
  have hnum_le : Real.log (4 * η ^ 2 * π_lb / 25) ≤ Real.log (4 * η ^ 2 * π_star / 25) :=
    Real.log_le_log (by positivity) (by gcongr)
  have hnum_neg : Real.log (4 * η ^ 2 * π_star / 25) < 0 :=
    Real.log_neg (by positivity) hnum_lt
  have hden_ub_lt : 5 * ρ_ub / (2 * η) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hden_le : Real.log (5 * ρ / (2 * η)) ≤ Real.log (5 * ρ_ub / (2 * η)) :=
    Real.log_le_log (by positivity) (by gcongr)
  have hden_ub_neg : Real.log (5 * ρ_ub / (2 * η)) < 0 :=
    Real.log_neg (by positivity) hden_ub_lt
  have hratio_le :
      (1 / 4 : ℝ) * Real.log (4 * η ^ 2 * π_star / 25) / Real.log (5 * ρ / (2 * η)) ≤
      (1 / 4 : ℝ) * Real.log (4 * η ^ 2 * π_lb / 25) / Real.log (5 * ρ_ub / (2 * η)) := by
    have hneg_num : -(1 / 4 : ℝ) * Real.log (4 * η ^ 2 * π_star / 25) ≤
        -(1 / 4 : ℝ) * Real.log (4 * η ^ 2 * π_lb / 25) := by linarith
    have hpos_den : 0 < -Real.log (5 * ρ_ub / (2 * η)) := by linarith
    have hden_pos_le : -Real.log (5 * ρ_ub / (2 * η)) ≤ -Real.log (5 * ρ / (2 * η)) := by
      linarith
    have hrew1 :
        (1 / 4 : ℝ) * Real.log (4 * η ^ 2 * π_star / 25) / Real.log (5 * ρ / (2 * η)) =
        (-(1 / 4 : ℝ) * Real.log (4 * η ^ 2 * π_star / 25)) / (-Real.log (5 * ρ / (2 * η))) := by
      field_simp
    have hrew2 :
        (1 / 4 : ℝ) * Real.log (4 * η ^ 2 * π_lb / 25) / Real.log (5 * ρ_ub / (2 * η)) =
        (-(1 / 4 : ℝ) * Real.log (4 * η ^ 2 * π_lb / 25)) / (-Real.log (5 * ρ_ub / (2 * η))) := by
      field_simp
    rw [hrew1, hrew2]
    exact (div_le_div_of_nonneg_right hneg_num (by linarith)).trans
      (div_le_div_of_nonneg_left (by linarith) hpos_den hden_pos_le)
  exact max_le_max_left 1 (Nat.ceil_mono hratio_le)

/-- Sample count $p := \lceil (5 / (2 \eta))^{2 \ell} \rceil_+$ for the approximate Cauchy–Schwarz
linear-form rounding in O'Donnell–Schramm spectral refutation. -/
@[expose] def os19SampleCount (η : ℝ) (ℓ : ℕ) : ℕ :=
  ⌈(5 / (2 * η)) ^ (2 * ℓ)⌉₊

/-- Monotonicity of `os19SampleCount` in the step count $\ell$ when $0 < \eta \le 1$. -/
lemma os19SampleCount_mono {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) {ℓ₁ ℓ₂ : ℕ} (h : ℓ₁ ≤ ℓ₂) :
    os19SampleCount η ℓ₁ ≤ os19SampleCount η ℓ₂ := by
  unfold os19SampleCount
  refine Nat.ceil_mono (pow_le_pow_right₀ ?_ (by omega))
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- Sherali–Adams locality $R(A, \eta) := p \ell + 1$ for $2$-XOR spectral refutation. -/
@[expose] def os19Locality {α : Type*} [Fintype α] [DecidableEq α] (A : Matrix α α ℝ) (η : ℝ) :
    ℕ :=
  let π_star := minRowL1Norm A / matrixL1Norm A
  let ℓ := os19StepCount π_star (realMatrixSpectralRadius (normWalkMatrix A)) η
  os19SampleCount η ℓ * ℓ + 1

/-- For any positive threshold $\eta > 0$, `os19Locality A η ≥ 2`. -/
lemma two_le_os19Locality {α : Type*} [Fintype α] [DecidableEq α] (A : Matrix α α ℝ)
    {η : ℝ} (hη0 : 0 < η) : 2 ≤ os19Locality A η := by
  unfold os19Locality
  dsimp only
  have hℓ : 1 ≤ os19StepCount (minRowL1Norm A / matrixL1Norm A)
      (realMatrixSpectralRadius (normWalkMatrix A)) η :=
    one_le_os19StepCount _ _ _
  have hp : 1 ≤ os19SampleCount η (os19StepCount (minRowL1Norm A / matrixL1Norm A)
      (realMatrixSpectralRadius (normWalkMatrix A)) η) := by
    unfold os19SampleCount
    exact Nat.ceil_pos.mpr (by positivity)
  have hmul : 1 ≤ os19SampleCount η (os19StepCount (minRowL1Norm A / matrixL1Norm A)
      (realMatrixSpectralRadius (normWalkMatrix A)) η) *
      os19StepCount (minRowL1Norm A / matrixL1Norm A)
        (realMatrixSpectralRadius (normWalkMatrix A)) η := Nat.mul_pos hp hℓ
  omega

private lemma os19_poly_sos_succ (m : ℕ) (a : ℝ) :
    (Polynomial.X : Polynomial ℝ) ^ (2 * m + 2) -
        Polynomial.C (2 * ((m : ℝ) + 1) * a ^ (2 * m + 1)) * Polynomial.X +
        Polynomial.C ((2 * (m : ℝ) + 1) * a ^ (2 * m + 2)) =
      (∑ r ∈ Finset.range m,
          Polynomial.C ((r : ℝ) + 1) *
            (Polynomial.C (a ^ r) * Polynomial.X ^ (m - 1 - r) *
              (Polynomial.X ^ 2 - Polynomial.C (a ^ 2))) ^ 2) +
        Polynomial.C ((m : ℝ) +
          1) * (Polynomial.C (a ^ m) * (Polynomial.X - Polynomial.C a)) ^ 2 := by
  induction m with
  | zero =>
    simp only [mul_zero, zero_add, Finset.range_zero, Finset.sum_empty, Nat.cast_zero,
      pow_zero, pow_one, mul_one, one_mul, map_one, map_pow, map_mul, map_ofNat]
    ring
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hshift :
        (∑ x ∈ Finset.range m,
            Polynomial.C ((x : ℝ) + 1) *
              (Polynomial.C (a ^ x) * Polynomial.X ^ (m - x) *
                (Polynomial.X ^ 2 - Polynomial.C (a ^ 2))) ^ 2) =
          Polynomial.X ^ 2 *
            ∑ x ∈ Finset.range m,
              Polynomial.C ((x : ℝ) + 1) *
                (Polynomial.C (a ^ x) * Polynomial.X ^ (m - 1 - x) *
                  (Polynomial.X ^ 2 - Polynomial.C (a ^ 2))) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hsub : m - r = m - 1 - r + 1 := by
        have hlt : r < m := Finset.mem_range.mp hr
        omega
      rw [hsub, pow_succ]
      ring
    have hsum_eq :
        Polynomial.X ^ 2 *
          (∑ x ∈ Finset.range m,
              Polynomial.C ((x : ℝ) + 1) *
                (Polynomial.C (a ^ x) * Polynomial.X ^ (m - 1 - x) *
                  (Polynomial.X ^ 2 - Polynomial.C (a ^ 2))) ^ 2) =
          Polynomial.X ^ 2 *
            (Polynomial.X ^ (2 * m + 2) -
              Polynomial.C (2 * ((m : ℝ) + 1) * a ^ (2 * m + 1)) * Polynomial.X +
              Polynomial.C ((2 * (m : ℝ) + 1) * a ^ (2 * m + 2)) -
              Polynomial.C ((m : ℝ) + 1) *
                (Polynomial.C (a ^ m) * (Polynomial.X - Polynomial.C a)) ^ 2) := by
      congr 1; linear_combination -ih
    simp only [Nat.add_sub_cancel]
    rw [hshift, hsum_eq, Nat.sub_self, pow_zero]
    have ha1 : a ^ (2 * (m + 1) + 1) = a ^ (2 * m + 1) * a ^ 2 := by ring
    have ha2 : a ^ (2 * (m + 1) + 2) = a ^ (2 * m + 2) * a ^ 2 := by ring
    have ha3 : a ^ (2 * m + 2) = a ^ (2 * m + 1) * a := by ring
    have ha4 : a ^ (2 * m + 1) = (a ^ m) ^ 2 * a := by
      rw [← pow_mul, Nat.mul_comm m 2, pow_succ]
    simp only [ha1, ha2, ha3, ha4, Nat.cast_add, Nat.cast_one, pow_succ a m,
      map_add, map_mul, map_pow, map_ofNat, map_one]
    ring

private lemma walk_reversible_pow {α : Type*} [Fintype α] [DecidableEq α]
    {π : α → ℝ} {K : Matrix α α ℝ} (hrev : ∀ u v, π u * K u v = π v * K v u) :
    ∀ (n : ℕ) (u v : α), π u * (K ^ n) u v = π v * (K ^ n) v u
  | 0, u, v => by
    by_cases h : u = v
    · subst h; simp
    · simp [h, Ne.symm h]
  | n + 1, u, v => by
    calc π u * (K ^ (n + 1)) u v
        = π u * (K ^ n * K) u v := by rw [pow_succ]
      _ = ∑ w : α, (π u * (K ^ n) u w) * K w v := by
          rw [Matrix.mul_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun w _ ↦ by ring
      _ = ∑ w : α, (K ^ n) w u * (π v * K v w) := by
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [walk_reversible_pow hrev n u w]
          calc π w * (K ^ n) w u * K w v = (K ^ n) w u * (π w * K w v) := by ring
            _ = (K ^ n) w u * (π v * K v w) := by rw [hrev w v]
      _ = π v * (K * K ^ n) v u := by
          rw [Matrix.mul_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun w _ ↦ by ring
      _ = π v * (K ^ (n + 1)) v u := by rw [← pow_succ']

private lemma rowL1Norm_walk_pow_le_one {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℝ) : ∀ (m : ℕ) (u : α), rowL1Norm (normWalkMatrix A ^ m) u ≤ 1
  | 0, u => by
    rw [pow_zero, rowL1Norm_def, Finset.sum_eq_single u]
    · simp
    · intro v _ hv; simp [Ne.symm hv]
    · intro hnot; exact absurd (Finset.mem_univ u) hnot
  | m + 1, u => by
    rw [pow_succ', rowL1Norm_def]
    calc (∑ v : α, |(normWalkMatrix A * normWalkMatrix A ^ m) u v|)
        = ∑ v : α, |∑ w : α, normWalkMatrix A u w * (normWalkMatrix A ^ m) w v| := by
          refine Finset.sum_congr rfl fun v _ ↦ by rw [Matrix.mul_apply]
      _ ≤ ∑ v : α, ∑ w : α, |normWalkMatrix A u w| * |(normWalkMatrix A ^ m) w v| :=
          Finset.sum_le_sum fun v _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun w _ ↦ le_of_eq (abs_mul _ _))
      _ = ∑ w : α, |normWalkMatrix A u w| * rowL1Norm (normWalkMatrix A ^ m) w := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w _ ↦ by rw [← Finset.mul_sum, rowL1Norm_def]
      _ ≤ ∑ w : α, |normWalkMatrix A u w| * 1 :=
          Finset.sum_le_sum fun w _ ↦
            mul_le_mul_of_nonneg_left (rowL1Norm_walk_pow_le_one A m w) (abs_nonneg _)
      _ ≤ 1 := by
          simp_rw [mul_one, normWalkMatrix_apply, abs_mul, abs_inv,
            abs_of_nonneg (rowL1Norm_nonneg A u), ← Finset.mul_sum, ← rowL1Norm_def]
          by_cases hu : rowL1Norm A u = 0
          · simp [hu]
          · rw [inv_mul_cancel₀ hu]

private lemma norm_symm_le_realMatrixSpectralRadius {α : Type*} [Fintype α] [DecidableEq α]
    {B : Matrix α α ℝ} (hB : B.IsSymm) : ‖B‖ ≤ realMatrixSpectralRadius B := by
  by_cases hne : Nonempty α
  · have : Nonempty α := hne
    let hH : B.IsHermitian := by
      ext i j; simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using hB.apply i j
    rw [hH.l2_opNorm_eq_norm_eigenvalues]
    refine (pi_norm_le_iff_of_nonneg (realMatrixSpectralRadius_nonneg B)).mpr fun i ↦ ?_
    let μ : ℝ := hH.eigenvalues i
    have hmemC : (μ : ℂ) ∈ spectrum ℂ (B.map (Complex.ofRealHom : ℝ →+* ℂ)) := by
      rw [mem_spectrum_complex_matrix_iff]
      let v : α → ℂ := fun j ↦ ((hH.eigenvectorBasis i : EuclideanSpace ℝ α) j : ℂ)
      have hv0 : v ≠ 0 := by
        intro h0
        have hnorm : ‖(hH.eigenvectorBasis i : EuclideanSpace ℝ α)‖ = 1 :=
          hH.eigenvectorBasis.orthonormal.1 i
        have hzero : (hH.eigenvectorBasis i : EuclideanSpace ℝ α) = 0 := by
          ext j
          exact Complex.ofReal_eq_zero.mp (congrFun h0 j)
        rw [hzero, norm_zero] at hnorm; norm_num at hnorm
      refine ⟨v, hv0, ?_⟩
      ext j
      have heig := congrFun (hH.mulVec_eigenvectorBasis i) j
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at heig
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul, v, μ]
      simpa [Complex.ofRealHom_eq_coe, Complex.ofReal_sum, Complex.ofReal_mul] using
        congrArg Complex.ofReal heig
    have hle : ENNReal.ofReal ‖μ‖ ≤ spectralRadius ℂ (B.map (Complex.ofRealHom : ℝ →+* ℂ)) := by
      rw [spectralRadius_eq_of_unital]
      refine le_trans ?_ (le_iSup₂ (μ : ℂ) hmemC)
      rw [ENNReal.ofReal_eq_coe_nnreal (norm_nonneg μ)]
      exact ENNReal.coe_le_coe.mpr (by exact_mod_cast (by simp : ‖μ‖ ≤ ‖(μ : ℂ)‖))
    have hne_top : spectralRadius ℂ (B.map (Complex.ofRealHom : ℝ →+* ℂ)) ≠ ⊤ :=
      lt_of_le_of_lt (spectralRadius_le_nnNorm _) ENNReal.coe_lt_top |>.ne
    rw [realMatrixSpectralRadius_def]
    exact (ENNReal.toReal_ofReal (norm_nonneg μ)).symm ▸ ENNReal.toReal_mono hne_top hle
  · have : IsEmpty α := not_nonempty_iff.mp hne
    have h0 : B = 0 := Subsingleton.elim _ _
    subst h0; simp

private lemma spectralRadius_conj_symmWalk {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℝ) (hpos : ∀ u : α, 0 < rowL1Norm A u) :
    let d := rowL1Norm A
    let B := Matrix.diagonal (fun u ↦ (Real.sqrt (d u))⁻¹) * A *
      Matrix.diagonal (fun u ↦ (Real.sqrt (d u))⁻¹)
    realMatrixSpectralRadius (normWalkMatrix A) = realMatrixSpectralRadius B := by
  intro d B
  let S := Matrix.diagonal fun u ↦ Real.sqrt (d u)
  let Sinv := Matrix.diagonal fun u ↦ (Real.sqrt (d u))⁻¹
  have hSinvS : Sinv * S = 1 := by
    ext u v
    by_cases huv : u = v
    · subst huv
      simp only [S, Sinv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq,
        Matrix.one_apply_eq]
      exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hpos u)).ne'
    · simp [S, Sinv, huv]
  have hconj : S * normWalkMatrix A * Sinv = B := by
    ext u v
    simp only [B, S, Sinv, Matrix.diagonal_mul, Matrix.mul_diagonal, normWalkMatrix_apply, d]
    have hsq : Real.sqrt (rowL1Norm A u) * (rowL1Norm A u)⁻¹ =
        (Real.sqrt (rowL1Norm A u))⁻¹ := by
      have hne : Real.sqrt (rowL1Norm A u) ≠ 0 := (Real.sqrt_pos.mpr (hpos u)).ne'
      have hmul : Real.sqrt (rowL1Norm A u) * Real.sqrt (rowL1Norm A u) = rowL1Norm A u :=
        Real.mul_self_sqrt (hpos u).le
      calc Real.sqrt (rowL1Norm A u) * (rowL1Norm A u)⁻¹
          = Real.sqrt (rowL1Norm A u) *
              (Real.sqrt (rowL1Norm A u) * Real.sqrt (rowL1Norm A u))⁻¹ := by rw [hmul]
        _ = (Real.sqrt (rowL1Norm A u))⁻¹ := by field_simp [hne]
    calc Real.sqrt (rowL1Norm A u) * ((rowL1Norm A u)⁻¹ * A u v) * (Real.sqrt (rowL1Norm A v))⁻¹
        = (Real.sqrt (rowL1Norm A u) * (rowL1Norm A u)⁻¹) * A u v *
            (Real.sqrt (rowL1Norm A v))⁻¹ := by ring
      _ = (Real.sqrt (rowL1Norm A u))⁻¹ * A u v * (Real.sqrt (rowL1Norm A v))⁻¹ := by rw [hsq]
  rw [← hconj]
  exact (realMatrixSpectralRadius_conj (normWalkMatrix A) hSinvS).symm

private lemma quadForm_diag_mul_sq_of_rev {α : Type*} [Fintype α] [DecidableEq α]
    {π : α → ℝ} {M : Matrix α α ℝ} (hrev : ∀ u v, π u * M u v = π v * M v u) (y : α → ℝ) :
    matrixQuadForm (Matrix.diagonal π * M ^ 2) y =
      ∑ u : α, π u * (∑ v : α, M u v * y v) ^ 2 := by
  rw [matrixQuadForm_def]
  simp_rw [Matrix.diagonal_mul, sq, Matrix.mul_apply]
  calc (∑ a : α, ∑ b : α, y a * (π a * ∑ w : α, M a w * M w b) * y b)
      = ∑ a : α, ∑ b : α, ∑ w : α, y a * (π a * (M a w * M w b)) * y b := by
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        simp_rw [Finset.mul_sum, Finset.sum_mul]
    _ = ∑ a : α, ∑ w : α, ∑ b : α, y a * (π a * (M a w * M w b)) * y b :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ w : α, ∑ a : α, ∑ b : α, y a * (π a * (M a w * M w b)) * y b := Finset.sum_comm
    _ = ∑ w : α, π w * ((∑ v : α, M w v * y v) * (∑ v : α, M w v * y v)) := by
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        have hwa : π w * M w a = π a * M a w := (hrev a w).symm
        calc y a * (π a * (M a w * M w b)) * y b
            = y a * ((π a * M a w) * M w b) * y b := by ring
          _ = y a * ((π w * M w a) * M w b) * y b := by rw [hwa]
          _ = π w * (M w a * y a * (M w b * y b)) := by ring

private lemma aeval_poly_rev {α : Type*} [Fintype α] [DecidableEq α]
    {π : α → ℝ} {K : Matrix α α ℝ} (hrev : ∀ u v, π u * K u v = π v * K v u) :
    ∀ (p : Polynomial ℝ) (u v : α),
      π u * (Polynomial.aeval K p) u v = π v * (Polynomial.aeval K p) v u := by
  intro p
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    intro u v
    rw [map_add, Matrix.add_apply, Matrix.add_apply, mul_add, mul_add, hp u v, hq u v]
  | monomial n a =>
    intro u v
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow,
      Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
      Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
    have hpow := walk_reversible_pow hrev n u v
    calc π u * (a * (K ^ n) u v) = a * (π u * (K ^ n) u v) := by ring
      _ = a * (π v * (K ^ n) v u) := by rw [hpow]
      _ = π v * (a * (K ^ n) v u) := by ring

private lemma pseudoExpect_linearForm_sq_ge {α : Type*} [Fintype α] [DecidableEq α] (c : α → ℝ)
    {p : ℕ} (hp : 2 ≤ p) {D : Ω[α] → ℝ} (hD : IsLocalPseudoDist p D) :
    pseudoExpect D (fun x ↦ (∑ v : α, c v * boolSignVec x v) ^ 2) ≥
      -(1 / ((p : ℝ) - 1)) * (∑ v : α, |c v|) ^ 2 := by
  classical
  let f : Ω[α] → ℝ := fun x ↦ ∑ v : α, c v * boolSignVec x v
  have hf_char : f = fun x ↦ ∑ v : α, c v * chi ℝ ({v} : Finset α) x := funext fun x ↦
    Finset.sum_congr rfl fun v _ ↦ by simp [boolSignVec_apply, chi_singleton]
  have hdeg : f ∈ lowDegree ℝ α 1 := by
    rw [mem_lowDegree_iff_fourierCoeff_eq_zero]
    intro S hS
    rw [hf_char, fourierCoeff_finset_sum]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    rw [fourierCoeff_const_mul, fourierCoeff_chi]
    have hne : ({v} : Finset α) ≠ S := fun h ↦ by
      have hc := congrArg Finset.card h
      rw [Finset.card_singleton] at hc
      omega
    simp [hne]
  have hL1 : fourierL1Norm f ≤ ∑ v : α, |c v| := by
    have hpt : ∀ S : Finset α,
        |fourierCoeff f S| =
          if S.card = 1 then
            |∑ v ∈ Finset.univ.filter (fun v : α ↦ ({v} : Finset α) = S), c v|
          else 0 := fun S ↦ by
      rw [hf_char, fourierCoeff_finset_sum]
      simp_rw [fourierCoeff_const_mul, fourierCoeff_chi]
      split_ifs with h1
      · simp [mul_ite, mul_one, mul_zero, Finset.sum_filter]
      · have hzero : ∀ v : α, c v * (if ({v} : Finset α) = S then 1 else 0) = 0 := fun v ↦ by
          have hne : ({v} : Finset α) ≠ S := fun h ↦ h1 (h ▸ Finset.card_singleton v)
          simp [hne]
        simp [hzero]
    rw [fourierL1Norm_def]
    calc (∑ S : Finset α, |fourierCoeff f S|)
        = ∑ S : Finset α,
            if S.card = 1 then
              |∑ v ∈ Finset.univ.filter (fun v : α ↦ ({v} : Finset α) = S), c v|
            else 0 := Finset.sum_congr rfl fun S _ ↦ hpt S
      _ ≤ ∑ S : Finset α,
            ∑ v ∈ Finset.univ.filter (fun v : α ↦ ({v} : Finset α) = S), |c v| :=
          Finset.sum_le_sum fun S _ ↦ by
            split_ifs
            · exact Finset.abs_sum_le_sum_abs _ _
            · exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      _ = ∑ v : α, |c v| :=
          Finset.sum_fiberwise_of_maps_to (fun v _ ↦ Finset.mem_univ ({v} : Finset α)) _
  have hrad := approx_cs_radicand_nonneg hdeg hD (s := p) (by omega) (by omega)
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  have hp0 : (0 : ℝ) < (p : ℝ) := by positivity
  have hmul : (p : ℝ) * ((1 - 1 / (p : ℝ)) * pseudoExpect D (fun x ↦ f x ^ 2) +
      (1 / (p : ℝ)) * fourierL1Norm f ^ 2) ≥ 0 :=
    mul_nonneg hp0.le hrad
  have hid : (p : ℝ) * ((1 - 1 / (p : ℝ)) * pseudoExpect D (fun x ↦ f x ^ 2) +
      (1 / (p : ℝ)) * fourierL1Norm f ^ 2) =
      ((p : ℝ) - 1) * pseudoExpect D (fun x ↦ f x ^ 2) + fourierL1Norm f ^ 2 := by
    field_simp [hp0.ne']
  rw [hid] at hmul
  have hsqL : fourierL1Norm f ^ 2 ≤ (∑ v : α, |c v|) ^ 2 :=
    pow_le_pow_left₀ (fourierL1Norm_nonneg f) hL1 2
  have hge : ((p : ℝ) - 1) * pseudoExpect D (fun x ↦ f x ^ 2) ≥ -(∑ v : α, |c v|) ^ 2 := by
    linarith
  have hdiv := div_le_div_of_nonneg_right hge hp1.le
  rw [mul_div_cancel_left₀ _ hp1.ne'] at hdiv
  linarith [show -(∑ v : α, |c v|) ^ 2 / ((p : ℝ) - 1) =
    -(1 / ((p : ℝ) - 1)) * (∑ v : α, |c v|) ^ 2 by ring]

private lemma os19_poly_div_bound (n : ℕ) (hn : 2 ≤ n) :
    (7 / 6 : ℝ) * ((3 / 2 : ℝ) * (n : ℝ) ^ 2 + 4 * (n : ℝ)) ≤ (11 / 10 : ℝ) * (4 : ℝ) ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hstep_le :
        (7 / 6 : ℝ) * ((3 / 2 : ℝ) * ((k : ℝ) + 1) ^ 2 + 4 * ((k : ℝ) + 1)) ≤
          4 * ((7 / 6 : ℝ) * ((3 / 2 : ℝ) * (k : ℝ) ^ 2 + 4 * (k : ℝ))) := by
      have hsq_step : ((k : ℝ) + 1) ^ 2 ≤ 4 * (k : ℝ) ^ 2 := by
        have h1 : (4 : ℝ) ≤ 3 * (k : ℝ) - 2 := by linarith
        have h2 : (8 : ℝ) ≤ (k : ℝ) * (3 * (k : ℝ) - 2) :=
          (by norm_num : (8 : ℝ) = 2 * 4).trans_le (mul_le_mul hk2 h1 (by norm_num) (by linarith))
        nlinarith
      linarith
    rw [Nat.cast_add, Nat.cast_one, pow_succ (4 : ℝ) k]
    linarith [mul_le_mul_of_nonneg_left ih (by norm_num : (0 : ℝ) ≤ 4)]

private lemma os19_sum_err_le {a : ℝ} (ha_pos : 0 < a) (ha_lt : a < 4 / 5) {m ℓ : ℕ}
    (hm : ℓ = m + 1) :
    (∑ r ∈ Finset.range m, ((r : ℝ) + 1) * (a ^ r * (1 + a ^ 2)) ^ 2) +
      ((m : ℝ) + 1) * (a ^ m * (1 + a)) ^ 2 ≤
      (3 / 2 : ℝ) * (ℓ : ℝ) ^ 2 + 4 * (ℓ : ℝ) := by
  have ha_le1 : a ≤ 1 := ha_lt.le.trans (by norm_num)
  have hterm1 : ∀ r ∈ Finset.range m,
      ((r : ℝ) + 1) * (a ^ r * (1 + a ^ 2)) ^ 2 ≤ 3 * ((r : ℝ) + 1) := fun r _ ↦ by
    have ha_pow : a ^ r ≤ 1 := pow_le_one₀ ha_pos.le ha_le1
    have h1a2 : 1 + a ^ 2 ≤ 41 / 25 := by
      have : a ^ 2 ≤ (4 / 5 : ℝ) ^ 2 := pow_le_pow_left₀ ha_pos.le ha_lt.le 2
      linarith
    have hsq : (a ^ r * (1 + a ^ 2)) ^ 2 ≤ (41 / 25 : ℝ) ^ 2 := by
      have h1 : 0 ≤ a ^ r * (1 + a ^ 2) := by positivity
      have h2 : a ^ r * (1 + a ^ 2) ≤ 41 / 25 :=
        (mul_le_mul_of_nonneg_right ha_pow (by positivity)).trans (by rw [one_mul]; exact h1a2)
      exact pow_le_pow_left₀ h1 h2 2
    have hsq3 : (41 / 25 : ℝ) ^ 2 ≤ 3 := by norm_num
    have hmul3 := mul_le_mul_of_nonneg_left (hsq.trans hsq3) (by positivity : (0 : ℝ) ≤ (r : ℝ) + 1)
    linarith
  have hsum1 :
      (∑ r ∈ Finset.range m, ((r : ℝ) + 1) * (a ^ r * (1 + a ^ 2)) ^ 2) ≤
        (3 / 2 : ℝ) * (ℓ : ℝ) ^ 2 := by
    have hid_sum : ∀ k : ℕ, ∑ r ∈ Finset.range k, (3 : ℝ) * ((r : ℝ) + 1) =
        3 * ((k : ℝ) * ((k : ℝ) + 1) / 2) := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [Finset.sum_range_succ, ihk]
        push_cast; ring
    calc (∑ r ∈ Finset.range m, ((r : ℝ) + 1) * (a ^ r * (1 + a ^ 2)) ^ 2)
        ≤ ∑ r ∈ Finset.range m, 3 * ((r : ℝ) + 1) :=
          Finset.sum_le_sum fun r hr ↦ hterm1 r hr
      _ = 3 * ((m : ℝ) * ((m : ℝ) + 1) / 2) := hid_sum m
      _ ≤ (3 / 2 : ℝ) * (ℓ : ℝ) ^ 2 := by
          have hm_le : (m : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (by omega : m ≤ ℓ)
          have hm1_eq : (m : ℝ) + 1 = (ℓ : ℝ) := by exact_mod_cast hm.symm
          rw [hm1_eq]
          have hmul_l := mul_le_mul_of_nonneg_right hm_le (by positivity : (0 : ℝ) ≤ (ℓ : ℝ))
          linarith [show (ℓ : ℝ) * (ℓ : ℝ) = (ℓ : ℝ) ^ 2 from (sq _).symm]
  have hterm2 : ((m : ℝ) + 1) * (a ^ m * (1 + a)) ^ 2 ≤ 4 * (ℓ : ℝ) := by
    have ha_pow : a ^ m ≤ 1 := pow_le_one₀ ha_pos.le ha_le1
    have h1a : 1 + a ≤ 9 / 5 := by linarith
    have hsq : (a ^ m * (1 + a)) ^ 2 ≤ 4 := by
      have h1 : 0 ≤ a ^ m * (1 + a) := by positivity
      have h2 : a ^ m * (1 + a) ≤ 9 / 5 :=
        (mul_le_mul_of_nonneg_right ha_pow (by positivity)).trans (by rw [one_mul]; exact h1a)
      have h3 := pow_le_pow_left₀ h1 h2 2
      linarith [show (9 / 5 : ℝ) ^ 2 ≤ 4 by norm_num]
    have hm1_eq : (m : ℝ) + 1 = (ℓ : ℝ) := by exact_mod_cast hm.symm
    rw [hm1_eq]
    have h4 := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ (ℓ : ℝ))
    linarith
  linarith

private lemma os19_rhs_err_le {a : ℝ} (ha_pos : 0 < a) (ha_lt : a < 4 / 5) {m ℓ p : ℕ}
    (hm : ℓ = m + 1) (hinv_p_bound : 1 / ((p : ℝ) - 1) ≤ (7 / 6 : ℝ) * (a / 2) ^ (2 * ℓ)) :
    ((1 / ((p : ℝ) - 1)) * (
      (∑ r ∈ Finset.range m, ((r : ℝ) + 1) * (a ^ r * (1 + a ^ 2)) ^ 2) +
      ((m : ℝ) + 1) * (a ^ m * (1 + a)) ^ 2)) ≤
      ((1 / 2 : ℝ) * (ℓ : ℝ) + 3 / 5) * a ^ (2 * ℓ) := by
  have hsum_err_le := os19_sum_err_le ha_pos ha_lt hm
  by_cases hm0 : m = 0
  · have hl1 : ℓ = 1 := by omega
    have hS0 :
        (∑ r ∈ Finset.range m, ((r : ℝ) + 1) * (a ^ r * (1 + a ^ 2)) ^ 2) +
          ((m : ℝ) + 1) * (a ^ m * (1 + a)) ^ 2 = (1 + a) ^ 2 := by
      simp [hm0]
    have hsq1 : (1 + a) ^ 2 ≤ (9 / 5 : ℝ) ^ 2 := by
      have h1a : 1 + a ≤ 9 / 5 := by linarith
      exact pow_le_pow_left₀ (by linarith) h1a 2
    have hmul1 : (1 / ((p : ℝ) - 1)) * (1 + a) ^ 2 ≤
        ((7 / 6 : ℝ) * (a / 2) ^ (2 * ℓ)) * (9 / 5 : ℝ) ^ 2 :=
      mul_le_mul hinv_p_bound hsq1 (by positivity) (by positivity)
    have hsimp1 : ((7 / 6 : ℝ) * (a / 2) ^ (2 * ℓ)) * (9 / 5 : ℝ) ^ 2 =
        (567 / 600 : ℝ) * a ^ (2 * ℓ) := by
      rw [hl1]; ring
    have hl1_coeff : (567 / 600 : ℝ) ≤ (1 / 2 : ℝ) * (ℓ : ℝ) + 3 / 5 := by
      rw [hl1]; norm_num
    rw [hS0]
    calc (1 / ((p : ℝ) - 1)) * (1 + a) ^ 2
        ≤ (567 / 600 : ℝ) * a ^ (2 * ℓ) := hsimp1 ▸ hmul1
      _ ≤ ((1 / 2 : ℝ) * (ℓ : ℝ) + 3 / 5) * a ^ (2 * ℓ) :=
          mul_le_mul_of_nonneg_right hl1_coeff (by positivity)
  · have hℓ2 : 2 ≤ ℓ := by omega
    have hcomb := mul_le_mul hinv_p_bound hsum_err_le (by positivity) (by positivity)
    have hsplit : (7 / 6 : ℝ) * (a / 2) ^ (2 * ℓ) * ((3 / 2 : ℝ) * (ℓ : ℝ) ^ 2 + 4 * (ℓ : ℝ)) =
        ((7 / 6 : ℝ) * ((3 / 2 : ℝ) * (ℓ : ℝ) ^ 2 +
          4 * (ℓ : ℝ)) / (4 : ℝ) ^ ℓ) * a ^ (2 * ℓ) := by
      rw [div_pow, show (2 : ℝ) ^ (2 * ℓ) = (4 : ℝ) ^ ℓ by rw [pow_mul]; norm_num]
      ring
    have h4l_pos : (0 : ℝ) < (4 : ℝ) ^ ℓ := by positivity
    have hdiv_le : (7 / 6 : ℝ) * ((3 / 2 : ℝ) * (ℓ : ℝ) ^ 2 + 4 * (ℓ : ℝ)) / (4 : ℝ) ^ ℓ ≤
        11 / 10 :=
      (div_le_iff₀ h4l_pos).mpr (os19_poly_div_bound ℓ hℓ2)
    have hℓ2_r : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ2
    have hcoeff_le : (11 / 10 : ℝ) ≤ (1 / 2 : ℝ) * (ℓ : ℝ) + 3 / 5 := by linarith
    have hmul_a := mul_le_mul_of_nonneg_right (hdiv_le.trans hcoeff_le)
      (by positivity : (0 : ℝ) ≤ a ^ (2 * ℓ))
    linarith [hcomb, hsplit, hmul_a]

private lemma os19_symm_pow_row_sq_le {α : Type*} [Fintype α] [DecidableEq α]
    {B : Matrix α α ℝ} (hB_symm : B.IsSymm) {ρ : ℝ} (hB_norm_le : ‖B‖ ≤ ρ) {ℓ : ℕ}
    (hℓ_ge : 1 ≤ ℓ) (u : α) :
    ∑ v : α, |(B ^ (2 * ℓ)) u v| ^ 2 ≤ ρ ^ (4 * ℓ) := by
  let eu : EuclideanSpace ℝ α := EuclideanSpace.single u 1
  have heu_norm : ‖eu‖ = 1 := by simp [eu]
  have hcol : ∀ v : α, ((Matrix.toEuclideanCLM (n := α) (𝕜 := ℝ) (B ^ (2 * ℓ)) eu).ofLp v) =
      (B ^ (2 * ℓ)) v u := fun v ↦ by
    rw [Matrix.ofLp_toEuclideanCLM]
    simp [eu, Matrix.mulVec, dotProduct]
  have hsym_pow : (B ^ (2 * ℓ)).IsSymm := by
    ext x y
    have hT : (B ^ (2 * ℓ))ᵀ = (Bᵀ) ^ (2 * ℓ) := Matrix.transpose_pow B (2 * ℓ)
    simpa [Matrix.IsSymm, hB_symm.eq] using congrFun (congrFun hT x) y
  have hsum_sq : (∑ v : α, |(B ^ (2 * ℓ)) u v| ^ 2) =
      ‖Matrix.toEuclideanCLM (n := α) (𝕜 := ℝ) (B ^ (2 * ℓ)) eu‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [hcol v, Real.norm_eq_abs, hsym_pow.apply u v]
  rw [hsum_sq]
  have hop := (Matrix.toEuclideanCLM (n := α) (𝕜 := ℝ) (B ^ (2 * ℓ))).le_opNorm eu
  rw [Matrix.l2_opNorm_toEuclideanCLM, heu_norm, mul_one] at hop
  have hpow_norm : ‖B ^ (2 * ℓ)‖ ≤ ‖B‖ ^ (2 * ℓ) := norm_pow_le' B (by omega)
  have hle_ρ : ‖B ^ (2 * ℓ)‖ ≤ ρ ^ (2 * ℓ) :=
    hpow_norm.trans (pow_le_pow_left₀ (norm_nonneg B) hB_norm_le (2 * ℓ))
  calc ‖Matrix.toEuclideanCLM (n := α) (𝕜 := ℝ) (B ^ (2 * ℓ)) eu‖ ^ 2
      ≤ (ρ ^ (2 * ℓ)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hop.trans hle_ρ) 2
    _ = ρ ^ (4 * ℓ) := by rw [← pow_mul]; ring_nf

private lemma os19_quadForm_poly_bound {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] {A : Matrix α α ℝ} (hA : A.IsSymm) (hpos : ∀ u : α, 0 < rowL1Norm A u)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (hρ : (5 / 2 : ℝ) * realMatrixSpectralRadius (normWalkMatrix A) < η)
    {D : Ω[α] → ℝ}
    (hD : IsLocalPseudoDist
      (os19SampleCount η (os19StepCount (minRowL1Norm A / matrixL1Norm A)
        (realMatrixSpectralRadius (normWalkMatrix A)) η) *
        os19StepCount (minRowL1Norm A / matrixL1Norm A)
          (realMatrixSpectralRadius (normWalkMatrix A)) η + 1) D) :
    pseudoExpect D (fun x ↦ matrixQuadForm A (boolSignVec x)) ≤ η * matrixL1Norm A := by
  let W : ℝ := matrixL1Norm A
  let d : α → ℝ := rowL1Norm A
  let π : α → ℝ := fun u ↦ d u / W
  let π_star : ℝ := minRowL1Norm A / W
  let K : Matrix α α ℝ := normWalkMatrix A
  let ρ : ℝ := realMatrixSpectralRadius K
  let ℓ : ℕ := os19StepCount π_star ρ η
  let p : ℕ := os19SampleCount η ℓ
  let a : ℝ := (4 / 5 : ℝ) * η
  have hW_pos : 0 < W := by
    rw [show W = ∑ u : α, d u from matrixL1Norm_eq_sum_rowL1Norm A]
    exact Finset.sum_pos (fun u _ ↦ hpos u) Finset.univ_nonempty
  have hπ_pos : ∀ u : α, 0 < π u := fun u ↦ div_pos (hpos u) hW_pos
  have hπ_sum : (∑ u : α, π u) = 1 := by
    simp_rw [π, ← Finset.sum_div]
    rw [show (∑ u : α, d u) = W from (matrixL1Norm_eq_sum_rowL1Norm A).symm]
    exact div_self hW_pos.ne'
  have hπ_star_pos : 0 < π_star := by
    have hmin_pos : 0 < minRowL1Norm A := by
      simp only [minRowL1Norm_def, Finset.univ_nonempty, ↓reduceDIte]
      exact (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun u _ ↦ hpos u
    exact div_pos hmin_pos hW_pos
  have hπ_star_le : ∀ u : α, π_star ≤ π u := fun u ↦
    div_le_div_of_nonneg_right (minRowL1Norm_le A u) hW_pos.le
  have hπ_star_le_one : π_star ≤ 1 := by
    obtain ⟨u₀⟩ := ‹Nonempty α›
    refine (hπ_star_le u₀).trans ((div_le_one hW_pos).mpr ?_)
    rw [show W = ∑ u : α, d u from matrixL1Norm_eq_sum_rowL1Norm A]
    exact Finset.single_le_sum (fun u _ ↦ (hpos u).le) (Finset.mem_univ u₀)
  have hA_ne : A ≠ 0 := by
    intro h0
    obtain ⟨u₀⟩ := ‹Nonempty α›
    have hdu := hpos u₀
    simp [h0, rowL1Norm_def] at hdu
  let B : Matrix α α ℝ := Matrix.diagonal (fun u ↦ (Real.sqrt (d u))⁻¹) * A *
    Matrix.diagonal (fun u ↦ (Real.sqrt (d u))⁻¹)
  have hB_symm : B.IsSymm := by
    ext u v
    simp only [B, Matrix.transpose_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
    rw [hA.apply v u]; ring
  have hB_ne : B ≠ 0 := by
    intro h0
    apply hA_ne
    ext u v
    have huv := congrFun (congrFun h0 u) v
    simp only [B, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.zero_apply] at huv
    have hu : (Real.sqrt (d u))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr (hpos u)).ne'
    have hv : (Real.sqrt (d v))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr (hpos v)).ne'
    exact (mul_eq_zero.mp ((mul_eq_zero.mp huv).resolve_right hv)).resolve_left hu
  have hρ_eq_B : ρ = realMatrixSpectralRadius B := spectralRadius_conj_symmWalk A hpos
  have hB_norm_pos : 0 < ‖B‖ := norm_pos_iff.mpr hB_ne
  have hB_norm_le : ‖B‖ ≤ ρ := hρ_eq_B ▸ norm_symm_le_realMatrixSpectralRadius hB_symm
  have hρ_pos : 0 < ρ := lt_of_lt_of_le hB_norm_pos hB_norm_le
  have hrev : ∀ u v, π u * K u v = π v * K v u := fun u v ↦ by
    simp only [π, K, normWalkMatrix_apply, d]
    have hdu : d u ≠ 0 := (hpos u).ne'
    have hdv : d v ≠ 0 := (hpos v).ne'
    calc (d u / W) * ((d u)⁻¹ * A u v) = A u v / W := by field_simp [hdu]
      _ = A v u / W := by rw [hA.apply v u]
      _ = (d v / W) * ((d v)⁻¹ * A v u) := by field_simp [hdv]
  have hℓ_ge : 1 ≤ ℓ := one_le_os19StepCount π_star ρ η
  have hℓ_eq : ℓ = ⌈(1 / 4 : ℝ) * Real.log (4 * η ^ 2 * π_star / 25) /
      Real.log (5 * ρ / (2 * η))⌉₊ :=
    os19StepCount_eq_ceil hπ_star_pos hπ_star_le_one hρ_pos hη0 hη1.le hρ
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
  have hden_lt : 5 * ρ / (2 * η) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hden_neg : Real.log (5 * ρ / (2 * η)) < 0 := Real.log_neg (by positivity) hden_lt
  have hceil_le :
      (1 / 4 : ℝ) * Real.log (4 * η ^ 2 * π_star / 25) / Real.log (5 * ρ / (2 * η)) ≤ (ℓ : ℝ) := by
    rw [hℓ_eq]; exact Nat.le_ceil _
  have hlog_step :
      (ℓ : ℝ) * Real.log (5 * ρ / (2 * η)) ≤ (1 / 4 : ℝ) * Real.log (4 * η ^ 2 * π_star / 25) := by
    have h1 := mul_le_mul_of_nonpos_left hceil_le hden_neg.le
    rw [mul_div_cancel₀ _ hden_neg.ne, mul_comm] at h1
    exact h1
  have hlog_four :
      Real.log ((5 * ρ / (2 * η)) ^ (4 * ℓ)) ≤ Real.log (4 * η ^ 2 * π_star / 25) := by
    have h4 := mul_le_mul_of_nonneg_left hlog_step (by norm_num : (0 : ℝ) ≤ 4)
    have hpow : Real.log ((5 * ρ / (2 * η)) ^ (4 * ℓ)) =
        ((4 * ℓ : ℕ) : ℝ) * Real.log (5 * ρ / (2 * η)) := Real.log_pow _ _
    rw [hpow, Nat.cast_mul, Nat.cast_ofNat]
    linarith
  have hexp_four : (5 * ρ / (2 * η)) ^ (4 * ℓ) ≤ 4 * η ^ 2 * π_star / 25 := by
    rwa [Real.log_le_log_iff (by positivity) (by positivity)] at hlog_four
  have hpow_two : (5 * ρ / (2 * η)) ^ (2 * ℓ) ≤ (2 * η / 5) * Real.sqrt π_star := by
    have hsq_le : ((5 * ρ / (2 * η)) ^ (2 * ℓ)) ^ 2 ≤ ((2 * η / 5) * Real.sqrt π_star) ^ 2 := by
      calc ((5 * ρ / (2 * η)) ^ (2 * ℓ)) ^ 2
          = (5 * ρ / (2 * η)) ^ (4 * ℓ) := by rw [← pow_mul]; ring_nf
        _ ≤ 4 * η ^ 2 * π_star / 25 := hexp_four
        _ = ((2 * η / 5) * Real.sqrt π_star) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hπ_star_pos.le]; ring
    exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq_le
  have hwalk_bound : (Real.sqrt π_star)⁻¹ * ρ ^ (2 * ℓ) ≤ (2 * η / 5) ^ (2 * ℓ + 1) := by
    have h52 : (0 : ℝ) < (2 * η / 5) ^ (2 * ℓ) := by positivity
    have hsqrt_pos : 0 < Real.sqrt π_star := Real.sqrt_pos.mpr hπ_star_pos
    have hmul := mul_le_mul_of_nonneg_right hpow_two
      (mul_nonneg h52.le (inv_nonneg.mpr hsqrt_pos.le))
    have hLHS : (5 * ρ / (2 * η)) ^ (2 * ℓ) * ((2 * η / 5) ^ (2 * ℓ) * (Real.sqrt π_star)⁻¹) =
        (Real.sqrt π_star)⁻¹ * ρ ^ (2 * ℓ) := by
      rw [← mul_assoc, ← mul_pow,
        show (5 * ρ / (2 * η)) * (2 * η / 5) = ρ by field_simp [hη0.ne']]
      ring
    have hRHS : (2 * η / 5) * Real.sqrt π_star * ((2 * η / 5) ^ (2 * ℓ) * (Real.sqrt π_star)⁻¹) =
        (2 * η / 5) ^ (2 * ℓ + 1) := by
      rw [pow_succ']; field_simp [hsqrt_pos.ne']
    linarith [hmul, hLHS, hRHS]
  have hB_pow : ∀ u : α,
      ∑ v : α, |(B ^ (2 * ℓ)) u v| ^ 2 ≤ ρ ^ (4 * ℓ) :=
    os19_symm_pow_row_sq_le hB_symm hB_norm_le hℓ_ge
  have hK_conj : ∀ (r : ℕ) (u v : α),
      (K ^ r) u v = (Real.sqrt (π u))⁻¹ * (B ^ r) u v * Real.sqrt (π v) := by
    intro r
    let S := Matrix.diagonal fun u ↦ Real.sqrt (π u)
    let Sinv := Matrix.diagonal fun u ↦ (Real.sqrt (π u))⁻¹
    have hSSinv : S * Sinv = 1 := by
      ext u v; by_cases h : u = v
      · subst h; simp [S, Sinv, mul_inv_cancel₀ (Real.sqrt_pos.mpr (hπ_pos u)).ne']
      · simp [S, Sinv, h]
    have hSinvS : Sinv * S = 1 := by
      ext u v; by_cases h : u = v
      · subst h; simp [S, Sinv, inv_mul_cancel₀ (Real.sqrt_pos.mpr (hπ_pos u)).ne']
      · simp [S, Sinv, h]
    have hKB : K = Sinv * B * S := by
      ext u v
      simp only [K, B, S, Sinv, normWalkMatrix_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, π]
      have hWu : Real.sqrt (d u / W) = Real.sqrt (d u) / Real.sqrt W := Real.sqrt_div (hpos u).le W
      have hWv : Real.sqrt (d v / W) = Real.sqrt (d v) / Real.sqrt W := Real.sqrt_div (hpos v).le W
      have hsW : Real.sqrt W ≠ 0 := (Real.sqrt_pos.mpr hW_pos).ne'
      have hsu : Real.sqrt (d u) ≠ 0 := (Real.sqrt_pos.mpr (hpos u)).ne'
      have hsv : Real.sqrt (d v) ≠ 0 := (Real.sqrt_pos.mpr (hpos v)).ne'
      have hdu_sq : Real.sqrt (d u) ^ 2 = d u := Real.sq_sqrt (hpos u).le
      rw [hWu, hWv]
      field_simp [hsW, hsu, hsv]
      rw [hdu_sq]
      simp only [d]
      exact mul_div_cancel_right₀ _ (hpos u).ne'
    have hpow_conj : K ^ r = Sinv * B ^ r * S := by
      induction r with
      | zero => simp [hSinvS]
      | succ r ihr =>
        calc K ^ (r + 1) = K ^ r * K := pow_succ K r
          _ = (Sinv * B ^ r * S) * (Sinv * B * S) := by rw [ihr, hKB]
          _ = Sinv * B ^ r * (S * Sinv) * B * S := by simp only [Matrix.mul_assoc]
          _ = Sinv * (B ^ r * B) * S := by rw [hSSinv]; simp only [Matrix.mul_assoc, Matrix.mul_one]
          _ = Sinv * B ^ (r + 1) * S := by rw [← pow_succ]
    intro u v
    rw [hpow_conj]
    simp [S, Sinv, Matrix.diagonal_mul, Matrix.mul_diagonal]
  have hrow_2l : ∀ u : α, rowL1Norm (K ^ (2 * ℓ)) u ≤ (2 * η / 5) ^ (2 * ℓ + 1) := fun u ↦ by
    rw [rowL1Norm_def]
    calc (∑ v : α, |(K ^ (2 * ℓ)) u v|)
        = (Real.sqrt (π u))⁻¹ * ∑ v : α, |(B ^ (2 * ℓ)) u v| * Real.sqrt (π v) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [hK_conj (2 * ℓ) u v, abs_mul, abs_mul,
            abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
            abs_of_nonneg (Real.sqrt_nonneg _)]
          ring
      _ ≤ (Real.sqrt (π u))⁻¹ *
            (Real.sqrt (∑ v : α, |(B ^ (2 * ℓ)) u v| ^ 2) *
              Real.sqrt (∑ v : α, Real.sqrt (π v) ^ 2)) := by
          gcongr
          exact Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
            (fun v ↦ |(B ^ (2 * ℓ)) u v|) (fun v ↦ Real.sqrt (π v))
      _ ≤ (Real.sqrt π_star)⁻¹ * (Real.sqrt (ρ ^ (4 * ℓ)) * Real.sqrt 1) := by
          have hpi_inv : (Real.sqrt (π u))⁻¹ ≤ (Real.sqrt π_star)⁻¹ :=
            inv_anti₀ (Real.sqrt_pos.mpr hπ_star_pos) (Real.sqrt_le_sqrt (hπ_star_le u))
          have hpi_sum_sq : (∑ v : α, Real.sqrt (π v) ^ 2) = 1 := by
            rw [Finset.sum_congr rfl fun v _ ↦ Real.sq_sqrt (hπ_pos v).le, hπ_sum]
          rw [hpi_sum_sq]
          exact mul_le_mul hpi_inv
            (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hB_pow u)) (Real.sqrt_nonneg 1))
            (by positivity) (by positivity)
      _ = (Real.sqrt π_star)⁻¹ * ρ ^ (2 * ℓ) := by
          rw [Real.sqrt_one, mul_one, show ρ ^ (4 * ℓ) = (ρ ^ (2 * ℓ)) ^ 2 by
            rw [← pow_mul]; ring_nf, Real.sqrt_sq (by positivity)]
      _ ≤ (2 * η / 5) ^ (2 * ℓ + 1) := hwalk_bound
  have hp_pos_real : (0 : ℝ) < (5 / (2 * η)) ^ (2 * ℓ) := by positivity
  have hp_gt6 : (6 : ℝ) < (5 / (2 * η)) ^ (2 * ℓ) := by
    have hbase : (5 / 2 : ℝ) < 5 / (2 * η) := by
      have : (5 : ℝ) / 2 * (2 * η) < 5 := by nlinarith
      exact (lt_div_iff₀ (by positivity)).mpr this
    have hpow2 : (5 / 2 : ℝ) ^ 2 ≤ (5 / (2 * η)) ^ (2 * ℓ) := by
      have h1 : (5 / 2 : ℝ) ^ 2 ≤ (5 / (2 * η)) ^ 2 := by nlinarith
      have h2 : (5 / (2 * η)) ^ 2 ≤ (5 / (2 * η)) ^ (2 * ℓ) := by
        refine pow_le_pow_right₀ (by linarith) (by omega)
      exact h1.trans h2
    linarith
  have hp_ge7 : 7 ≤ p := by
    have h6_lt : (6 : ℝ) < (p : ℝ) := hp_gt6.trans_le (Nat.le_ceil _)
    exact_mod_cast (by
      by_contra! hle
      have : (p : ℝ) ≤ 6 := by exact_mod_cast hle
      linarith : 6 < p)
  let rhsPoly : Polynomial ℝ :=
    (∑ r ∈ Finset.range m,
        Polynomial.C ((r : ℝ) + 1) *
          (Polynomial.C (a ^ r) * Polynomial.X ^ (m - 1 - r) *
            (Polynomial.X ^ 2 - Polynomial.C (a ^ 2))) ^ 2) +
      Polynomial.C ((m : ℝ) + 1) * (Polynomial.C (a ^ m) * (Polynomial.X - Polynomial.C a)) ^ 2
  have hpoly : Polynomial.X ^ (2 * m + 2) -
      Polynomial.C (2 * ((m : ℝ) + 1) * a ^ (2 * m + 1)) * Polynomial.X +
      Polynomial.C ((2 * (m : ℝ) + 1) * a ^ (2 * m + 2)) = rhsPoly :=
    os19_poly_sos_succ m a
  have hmat := congrArg (fun q : Polynomial ℝ ↦ Matrix.diagonal π * Polynomial.aeval K q) hpoly
  have hmat_lhs : Matrix.diagonal π * Polynomial.aeval K
      (Polynomial.X ^ (2 * m + 2) -
        Polynomial.C (2 * ((m : ℝ) + 1) * a ^ (2 * m + 1)) * Polynomial.X +
        Polynomial.C ((2 * (m : ℝ) + 1) * a ^ (2 * m + 2))) =
      Matrix.diagonal π * K ^ (2 * ℓ) -
        (2 * (ℓ : ℝ) * a ^ (2 * ℓ - 1)) • (Matrix.diagonal π * K) +
        ((2 * (ℓ : ℝ) - 1) * a ^ (2 * ℓ)) • Matrix.diagonal π := by
    have h2l : 2 * m + 2 = 2 * ℓ := by omega
    have h2lm1 : 2 * m + 1 = 2 * ℓ - 1 := by omega
    have hlcast : (m : ℝ) + 1 = (ℓ : ℝ) := by exact_mod_cast hm.symm
    have hm_sub : 2 * (m : ℝ) + 1 = 2 * (ℓ : ℝ) - 1 := by linarith
    simp only [map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, Matrix.mul_add, Matrix.mul_sub, smul_mul_assoc,
      mul_smul_comm, smul_pow, one_pow, one_mul, mul_one, h2l, h2lm1, hlcast, hm_sub]
    ext u v; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hAK : Matrix.diagonal π * K = (1 / W) • A := by
    ext u v
    simp only [Matrix.diagonal_mul, π, K, normWalkMatrix_apply, d, Matrix.smul_apply, smul_eq_mul]
    field_simp [(hpos u).ne']
  let q_r : ℕ → Polynomial ℝ := fun r ↦
    Polynomial.C (a ^ r) * Polynomial.X ^ (m - 1 - r) *
      (Polynomial.X ^ 2 - Polynomial.C (a ^ 2))
  let q_last : Polynomial ℝ := Polynomial.C (a ^ m) * (Polynomial.X - Polynomial.C a)
  have hmat_rhs : Matrix.diagonal π * Polynomial.aeval K rhsPoly =
      (∑ r ∈ Finset.range m, ((r : ℝ) +
        1) • (Matrix.diagonal π * (Polynomial.aeval K (q_r r)) ^ 2)) +
      ((m : ℝ) + 1) • (Matrix.diagonal π * (Polynomial.aeval K q_last) ^ 2) := by
    dsimp only [rhsPoly]
    rw [map_add, map_sum, Matrix.mul_add, Matrix.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, map_pow,
        smul_mul_assoc, one_mul, mul_smul_comm]
    · rw [map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, map_pow,
        smul_mul_assoc, one_mul, mul_smul_comm]
  have hRHS_lb :
      pseudoExpect D (fun x ↦ matrixQuadForm (Matrix.diagonal π * Polynomial.aeval K rhsPoly)
        (boolSignVec x)) ≥
      -((1 / ((p : ℝ) - 1)) * (
        (∑ r ∈ Finset.range m, ((r : ℝ) + 1) *
          (a ^ r * (1 + a ^ 2)) ^ 2) +
        ((m : ℝ) + 1) * (a ^ m * (1 + a)) ^ 2)) := by
    have hadd : ∀ M₁ M₂ : Matrix α α ℝ, ∀ x : Ω[α],
        matrixQuadForm (M₁ + M₂) (boolSignVec x) =
          matrixQuadForm M₁ (boolSignVec x) + matrixQuadForm M₂ (boolSignVec x) := fun M₁ M₂ x ↦ by
      simp_rw [matrixQuadForm_def, Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
    have hsmul : ∀ (c : ℝ) (M : Matrix α α ℝ), ∀ x : Ω[α],
        matrixQuadForm (c • M) (boolSignVec x) = c * matrixQuadForm M (boolSignVec x) :=
      fun c M x ↦ by
        simp_rw [matrixQuadForm_def, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
    have h_row_qr : ∀ (r : ℕ) (hr : r ∈ Finset.range m) (u : α),
        rowL1Norm (Polynomial.aeval K (q_r r)) u ≤ a ^ r * (1 + a ^ 2) := fun r hr u ↦ by
      have hm_lt : r < m := Finset.mem_range.mp hr
      have hqr_eval : Polynomial.aeval K (q_r r) =
          (a ^ r) • (K ^ (m + 1 - r) - (a ^ 2) • K ^ (m - 1 - r)) := by
        simp only [q_r, map_mul, map_sub, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
          Algebra.algebraMap_eq_smul_one, smul_mul_assoc, mul_smul_comm, smul_pow, one_pow,
          one_mul, mul_one, mul_sub]
        rw [smul_sub, smul_comm (a ^ 2) (a ^ r), ← pow_add, show m - 1 - r + 2 = m + 1 - r by omega]
      rw [hqr_eval, rowL1Norm_def]
      calc (∑ v : α, |((a ^ r) • (K ^ (m + 1 - r) - (a ^ 2) • K ^ (m - 1 - r))) u v|)
          = |a ^ r| * ∑ v : α, |(K ^ (m + 1 - r)) u v - a ^ 2 * (K ^ (m - 1 - r)) u v| := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            simp [Matrix.smul_apply, Matrix.sub_apply, abs_mul]
        _ ≤ a ^ r * ∑ v : α, (|(K ^ (m + 1 - r)) u v| + a ^ 2 * |(K ^ (m - 1 - r)) u v|) := by
            rw [abs_of_nonneg (by positivity)]
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ ↦ ?_) (by positivity)
            calc |(K ^ (m + 1 - r)) u v - a ^ 2 * (K ^ (m - 1 - r)) u v|
                ≤ |(K ^ (m + 1 - r)) u v| + |-(a ^ 2 * (K ^ (m - 1 - r)) u v)| := abs_add_le _ _
              _ = |(K ^ (m + 1 - r)) u v| + a ^ 2 * |(K ^ (m - 1 - r)) u v| := by
                  rw [abs_neg, abs_mul, abs_of_nonneg (sq_nonneg a)]
        _ = a ^ r * (rowL1Norm (K ^ (m + 1 - r)) u + a ^ 2 * rowL1Norm (K ^ (m - 1 - r)) u) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, rowL1Norm_def, rowL1Norm_def]
        _ ≤ a ^ r * (1 + a ^ 2 * 1) := by
            gcongr
            · exact rowL1Norm_walk_pow_le_one A (m + 1 - r) u
            · exact rowL1Norm_walk_pow_le_one A (m - 1 - r) u
        _ = a ^ r * (1 + a ^ 2) := by ring
    have h_row_qlast : ∀ u : α, rowL1Norm (Polynomial.aeval K q_last) u ≤ a ^ m * (1 + a) :=
        fun u ↦ by
      have hql_eval : Polynomial.aeval K q_last =
          (a ^ m) • (K - a • (1 : Matrix α α ℝ)) := by
        simp [q_last, map_mul, map_sub, Polynomial.aeval_C, Polynomial.aeval_X,
          Algebra.algebraMap_eq_smul_one, smul_pow, one_pow]
      rw [hql_eval, rowL1Norm_def]
      calc (∑ v : α, |((a ^ m) • (K - a • (1 : Matrix α α ℝ))) u v|)
          = a ^ m * ∑ v : α, |K u v - a * (1 : Matrix α α ℝ) u v| := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            simp [Matrix.smul_apply, Matrix.sub_apply, abs_mul,
              abs_of_nonneg (by positivity : 0 ≤ a ^ m)]
        _ ≤ a ^ m * ∑ v : α, (|K u v| + a * |(1 : Matrix α α ℝ) u v|) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ ↦ ?_) (by positivity)
            calc |K u v - a * (1 : Matrix α α ℝ) u v|
                ≤ |K u v| + |-(a * (1 : Matrix α α ℝ) u v)| := abs_add_le _ _
              _ = |K u v| + a * |(1 : Matrix α α ℝ) u v| := by
                  rw [abs_neg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ a)]
        _ = a ^ m * (rowL1Norm (K ^ 1) u + a * rowL1Norm (K ^ 0) u) := by
            rw [pow_one, pow_zero, Finset.sum_add_distrib, ← Finset.mul_sum, rowL1Norm_def,
              rowL1Norm_def]
        _ ≤ a ^ m * (1 + a * 1) := by
            gcongr
            · exact rowL1Norm_walk_pow_le_one A 1 u
            · exact rowL1Norm_walk_pow_le_one A 0 u
        _ = a ^ m * (1 + a) := by ring
    have hpe_sq : ∀ (M : Matrix α α ℝ) (Bbd : ℝ),
        (∀ u v, π u * M u v = π v * M v u) → (∀ u, rowL1Norm M u ≤ Bbd) → 0 ≤ Bbd →
        pseudoExpect D (fun x ↦ matrixQuadForm (Matrix.diagonal π * M ^ 2) (boolSignVec x)) ≥
          -(1 / ((p : ℝ) - 1)) * Bbd ^ 2 := fun M Bbd hMrev hMB hB0 ↦ by
      have hp_le : p ≤ p * ℓ + 1 := by
        calc p = p * 1 := (mul_one p).symm
          _ ≤ p * ℓ := Nat.mul_le_mul_left p hℓ_ge
          _ ≤ p * ℓ + 1 := Nat.le_succ _
      have hDp : IsLocalPseudoDist p D := hD.of_le hp_le
      have hid : (fun x : Ω[α] ↦ matrixQuadForm (Matrix.diagonal π * M ^ 2) (boolSignVec x)) =
          fun x ↦ ∑ u : α, π u * (∑ v : α, M u v * boolSignVec x v) ^ 2 :=
        funext fun x ↦ quadForm_diag_mul_sq_of_rev hMrev (boolSignVec x)
      rw [hid, pseudoExpect_sum]
      calc (∑ u : α, pseudoExpect D (fun x ↦ π u * (∑ v : α, M u v * boolSignVec x v) ^ 2))
          = ∑ u : α, π u * pseudoExpect D (fun x ↦ (∑ v : α, M u v * boolSignVec x v) ^ 2) :=
            Finset.sum_congr rfl fun u _ ↦ pseudoExpect_smul D (π u) _
        _ ≥ ∑ u : α, π u * (-(1 / ((p : ℝ) - 1)) * (rowL1Norm M u) ^ 2) :=
            Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left
              (by
                rw [rowL1Norm_def]
                exact pseudoExpect_linearForm_sq_ge (fun v ↦ M u v) (by omega) hDp)
              (hπ_pos u).le
        _ ≥ ∑ u : α, π u * (-(1 / ((p : ℝ) - 1)) * Bbd ^ 2) :=
            Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left (by
              have hsq : (rowL1Norm M u) ^ 2 ≤ Bbd ^ 2 :=
                pow_le_pow_left₀ (rowL1Norm_nonneg M u) (hMB u) 2
              have hp_sub_pos : (0 : ℝ) ≤ (p : ℝ) - 1 := by
                have : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge7
                linarith
              have hdiv_nn : (0 : ℝ) ≤ 1 / ((p : ℝ) - 1) := div_nonneg zero_le_one hp_sub_pos
              nlinarith) (hπ_pos u).le
        _ = (∑ u : α, π u) * (-(1 / ((p : ℝ) - 1)) * Bbd ^ 2) := (Finset.sum_mul _ _ _).symm
        _ = -(1 / ((p : ℝ) - 1)) * Bbd ^ 2 := by rw [hπ_sum, one_mul]
    have hfun_rhs :
        (fun x : Ω[α] ↦
          matrixQuadForm (Matrix.diagonal π * Polynomial.aeval K rhsPoly) (boolSignVec x)) =
        fun x ↦ (∑ r ∈ Finset.range m, ((r : ℝ) + 1) *
            matrixQuadForm (Matrix.diagonal π * (Polynomial.aeval K (q_r r)) ^ 2) (boolSignVec x)) +
          ((m : ℝ) + 1) *
            matrixQuadForm (Matrix.diagonal π * (Polynomial.aeval K q_last) ^ 2) (boolSignVec x) :=
      funext fun x ↦ by
        rw [hmat_rhs, hadd, matrixQuadForm_sum, hsmul]
        congr 1
        exact Finset.sum_congr rfl fun r _ ↦ hsmul _ _ x
    rw [hfun_rhs]
    rw [pseudoExpect_add, pseudoExpect_sum, pseudoExpect_smul]
    simp_rw [pseudoExpect_smul]
    have hsum_ge :
        (∑ r ∈ Finset.range m, ((r : ℝ) + 1) * pseudoExpect D
          (fun x ↦ matrixQuadForm (Matrix.diagonal π * (Polynomial.aeval K (q_r r)) ^ 2)
            (boolSignVec x))) ≥
        ∑ r ∈ Finset.range m, ((r : ℝ) + 1) *
          (-(1 / ((p : ℝ) - 1)) * (a ^ r * (1 + a ^ 2)) ^ 2) :=
      Finset.sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_left
        (hpe_sq (Polynomial.aeval K (q_r r)) (a ^ r * (1 + a ^ 2))
          (aeval_poly_rev hrev (q_r r)) (h_row_qr r hr) (by positivity))
        (by positivity)
    have hlast_ge := mul_le_mul_of_nonneg_left
      (hpe_sq (Polynomial.aeval K q_last) (a ^ m * (1 + a))
        (aeval_poly_rev hrev q_last) h_row_qlast (by positivity))
      (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)
    have hid_sum :
        (∑ r ∈ Finset.range m, ((r : ℝ) + 1) *
          (-(1 / ((p : ℝ) - 1)) * (a ^ r * (1 + a ^ 2)) ^ 2)) +
        ((m : ℝ) + 1) * (-(1 / ((p : ℝ) - 1)) * (a ^ m * (1 + a)) ^ 2) =
        -((1 / ((p : ℝ) - 1)) * (
          (∑ r ∈ Finset.range m, ((r : ℝ) + 1) * (a ^ r * (1 + a ^ 2)) ^ 2) +
          ((m : ℝ) + 1) * (a ^ m * (1 + a)) ^ 2)) := by
      simp_rw [show ∀ r : ℕ, ((r : ℝ) + 1) *
          (-(1 / ((p : ℝ) - 1)) * (a ^ r * (1 + a ^ 2)) ^ 2) =
          -(1 / ((p : ℝ) - 1)) * (((r : ℝ) + 1) * (a ^ r * (1 + a ^ 2)) ^ 2) from
        fun r ↦ by ring, ← Finset.mul_sum]
      ring
    linarith
  have hLHS_2l_ub :
      pseudoExpect D (fun x ↦ matrixQuadForm (Matrix.diagonal π * K ^ (2 * ℓ)) (boolSignVec x)) ≤
        (2 * η / 5) ^ (2 * ℓ + 1) := by
    have hL1_2l : matrixL1Norm (Matrix.diagonal π * K ^ (2 * ℓ)) ≤ (2 * η / 5) ^ (2 * ℓ + 1) := by
      calc matrixL1Norm (Matrix.diagonal π * K ^ (2 * ℓ))
          = ∑ u : α, π u * rowL1Norm (K ^ (2 * ℓ)) u := by
            rw [matrixL1Norm_def]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [rowL1Norm_def, Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            simp [Matrix.diagonal_mul, abs_mul, abs_of_nonneg (hπ_pos u).le]
        _ ≤ ∑ u : α, π u * (2 * η / 5) ^ (2 * ℓ + 1) :=
            Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left (hrow_2l u) (hπ_pos u).le
        _ = (2 * η / 5) ^ (2 * ℓ + 1) := by rw [← Finset.sum_mul, hπ_sum, one_mul]
    have hD2 : IsLocalPseudoDist 2 D := by
      refine hD.of_le ?_
      have h1 : 1 ≤ p := by omega
      have h2 : 1 ≤ p * ℓ := Nat.mul_pos h1 hℓ_ge
      exact Nat.succ_le_succ h2
    have hid_sum :
        (fun x : Ω[α] ↦ matrixQuadForm (Matrix.diagonal π * K ^ (2 * ℓ)) (boolSignVec x)) =
          fun x ↦ ∑ u : α, ∑ v : α,
            (π u * (K ^ (2 * ℓ)) u v) * chi ℝ (symmDiff ({u} : Finset α) {v}) x :=
        funext fun x ↦ by
      rw [matrixQuadForm_def]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      rw [← chi_mul_chi, chi_singleton, chi_singleton, Matrix.diagonal_mul]
      simp [boolSignVec_apply]; ring
    rw [hid_sum, pseudoExpect_sum]
    calc (∑ u : α, pseudoExpect D (fun x ↦ ∑ v : α,
          (π u * (K ^ (2 * ℓ)) u v) * chi ℝ (symmDiff ({u} : Finset α) {v}) x))
        = ∑ u : α, ∑ v : α, (π u * (K ^ (2 * ℓ)) u v) *
            pseudoExpect D (chi ℝ (symmDiff ({u} : Finset α) {v})) := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [pseudoExpect_sum]
          exact Finset.sum_congr rfl fun v _ ↦ pseudoExpect_smul D _ _
      _ ≤ ∑ u : α, ∑ v : α, |π u * (K ^ (2 * ℓ)) u v| := by
          refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
          have hcard2 : (symmDiff ({u} : Finset α) {v}).card ≤ 2 :=
            (Finset.card_le_card Finset.symmDiff_subset_union).trans
              ((Finset.card_union_le _ _).trans (by norm_num))
          have hw := hD2.abs_pseudoExpect_chi_le_one hcard2
          calc (π u * (K ^ (2 * ℓ)) u v) *
                pseudoExpect D (chi ℝ (symmDiff ({u} : Finset α) {v}))
              ≤ |(π u * (K ^ (2 * ℓ)) u v) *
                  pseudoExpect D (chi ℝ (symmDiff ({u} : Finset α) {v}))| := le_abs_self _
            _ = |π u * (K ^ (2 * ℓ)) u v| *
                  |pseudoExpect D (chi ℝ (symmDiff ({u} : Finset α) {v}))| := abs_mul _ _
            _ ≤ |π u * (K ^ (2 * ℓ)) u v| * 1 :=
                  mul_le_mul_of_nonneg_left hw (abs_nonneg _)
            _ = |π u * (K ^ (2 * ℓ)) u v| := mul_one _
      _ = matrixL1Norm (Matrix.diagonal π * K ^ (2 * ℓ)) := by
          rw [matrixL1Norm_def]
          exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
            simp [Matrix.diagonal_mul]
      _ ≤ (2 * η / 5) ^ (2 * ℓ + 1) := hL1_2l
  have hmain_comb :
      (2 * (ℓ : ℝ) * a ^ (2 * ℓ - 1)) *
        ((1 / W) * pseudoExpect D (fun x ↦ matrixQuadForm A (boolSignVec x))) ≤
        pseudoExpect D (fun x ↦ matrixQuadForm (Matrix.diagonal π * K ^ (2 * ℓ)) (boolSignVec x)) +
        ((2 * (ℓ : ℝ) - 1) * a ^ (2 * ℓ)) -
        pseudoExpect D (fun x ↦ matrixQuadForm (Matrix.diagonal π * Polynomial.aeval K rhsPoly)
          (boolSignVec x)) := by
    have hdiag_qf : ∀ x : Ω[α],
        matrixQuadForm (Matrix.diagonal π) (boolSignVec x) = 1 := fun x ↦ by
      rw [matrixQuadForm_def]
      calc (∑ u : α, ∑ v : α, boolSignVec x u * (Matrix.diagonal π u v) * boolSignVec x v)
          = ∑ u : α, boolSignVec x u * π u * boolSignVec x u := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [Finset.sum_eq_single u (fun v _ hv ↦ by simp [hv.symm])
              (fun hnot ↦ absurd (Finset.mem_univ u) hnot)]
            simp
        _ = ∑ u : α, π u := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            calc boolSignVec x u * π u * boolSignVec x u
                = π u * (boolSignVec x u ^ 2) := by ring
              _ = π u := by rw [boolSignVec_sq, mul_one]
        _ = 1 := hπ_sum
    have hid_qf : ∀ x : Ω[α],
        matrixQuadForm (Matrix.diagonal π * Polynomial.aeval K rhsPoly) (boolSignVec x) =
          matrixQuadForm (Matrix.diagonal π * K ^ (2 * ℓ)) (boolSignVec x) -
            (2 * (ℓ : ℝ) * a ^ (2 * ℓ - 1)) *
              ((1 / W) * matrixQuadForm A (boolSignVec x)) +
            ((2 * (ℓ : ℝ) - 1) * a ^ (2 * ℓ)) := fun x ↦ by
      rw [← hmat, hmat_lhs, hAK]
      have hsub_qf : ∀ M₁ M₂ : Matrix α α ℝ,
          matrixQuadForm (M₁ - M₂) (boolSignVec x) =
            matrixQuadForm M₁ (boolSignVec x) - matrixQuadForm M₂ (boolSignVec x) := fun M₁ M₂ ↦ by
        simp_rw [matrixQuadForm_def, Matrix.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]
      have hadd_qf : ∀ M₁ M₂ : Matrix α α ℝ,
          matrixQuadForm (M₁ + M₂) (boolSignVec x) =
            matrixQuadForm M₁ (boolSignVec x) + matrixQuadForm M₂ (boolSignVec x) := fun M₁ M₂ ↦ by
        simp_rw [matrixQuadForm_def, Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
      have hsmul_qf : ∀ (c : ℝ) (M : Matrix α α ℝ),
          matrixQuadForm (c • M) (boolSignVec x) =
            c * matrixQuadForm M (boolSignVec x) := fun c M ↦ by
        simp_rw [matrixQuadForm_def, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
      rw [hadd_qf, hsub_qf, hsmul_qf, hsmul_qf, hsmul_qf, hdiag_qf x, mul_one]
    have hpe := congrArg (pseudoExpect D) (funext hid_qf)
    rw [pseudoExpect_add, pseudoExpect_sub, pseudoExpect_smul, pseudoExpect_smul,
      hD.pseudoExpect_const] at hpe
    linarith
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have ha_lt : a < 4 / 5 := by dsimp [a]; linarith
  have h25_eq : 2 * η / 5 = a / 2 := by dsimp [a]; ring
  have hinv_p_bound : 1 / ((p : ℝ) - 1) ≤ (7 / 6 : ℝ) * (a / 2) ^ (2 * ℓ) := by
    have h7 : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge7
    have hfrac1 : 1 / ((p : ℝ) - 1) ≤ (7 / 6 : ℝ) * (1 / (p : ℝ)) := by
      rw [div_mul_div_comm, mul_one, div_le_div_iff₀ (by linarith) (by linarith)]
      linarith
    have h25_le_p : 1 / (p : ℝ) ≤ (a / 2) ^ (2 * ℓ) := by
      rw [← h25_eq]
      have hceil : (5 / (2 * η)) ^ (2 * ℓ) ≤ (p : ℝ) := Nat.le_ceil _
      have hinv := one_div_le_one_div_of_le hp_pos_real hceil
      have hinv_eq : 1 / (5 / (2 * η)) ^ (2 * ℓ) = (2 * η / 5) ^ (2 * ℓ) := by
        rw [one_div, ← inv_pow, inv_div]
      exact hinv.trans_eq hinv_eq
    exact hfrac1.trans (mul_le_mul_of_nonneg_left h25_le_p (by positivity))
  have h25_err_le : (2 * η / 5) ^ (2 * ℓ + 1) ≤ (1 / 10 : ℝ) * a ^ (2 * ℓ) := by
    rw [h25_eq, pow_succ, div_pow, show (2 : ℝ) ^ (2 * ℓ) = (4 : ℝ) ^ ℓ by rw [pow_mul]; norm_num]
    have h4l : (4 : ℝ) ≤ (4 : ℝ) ^ ℓ := by
      calc (4 : ℝ) = (4 : ℝ) ^ 1 := (pow_one 4).symm
        _ ≤ (4 : ℝ) ^ ℓ := pow_le_pow_right₀ (by norm_num) hℓ_ge
    have hfrac : (a / 2) / (4 : ℝ) ^ ℓ ≤ 1 / 10 := by
      rw [div_div]
      calc a / (2 * (4 : ℝ) ^ ℓ) ≤ (4 / 5) / (2 * 4) :=
            div_le_div₀ (by positivity) ha_lt.le (by positivity) (by linarith)
        _ = 1 / 10 := by norm_num
    calc (a ^ (2 * ℓ) / (4 : ℝ) ^ ℓ) * (a / 2)
        = (a / 2 / (4 : ℝ) ^ ℓ) * a ^ (2 * ℓ) := by ring
      _ ≤ (1 / 10 : ℝ) * a ^ (2 * ℓ) := mul_le_mul_of_nonneg_right hfrac (by positivity)
  have hcoeff_pos : 0 < 2 * (ℓ : ℝ) * a ^ (2 * ℓ - 1) := by positivity
  have hdiv_bound :
      (2 * (ℓ : ℝ) * a ^ (2 * ℓ - 1)) *
        ((1 / W) * pseudoExpect D (fun x ↦ matrixQuadForm A (boolSignVec x))) ≤
        (2 * (ℓ : ℝ) * a ^ (2 * ℓ - 1)) * η := by
    have ha_pow : a ^ (2 * ℓ) = a ^ (2 * ℓ - 1) * a := by
      rw [← pow_succ, show 2 * ℓ - 1 + 1 = 2 * ℓ by omega]
    have hrhs_target : (2 * (ℓ : ℝ) * a ^ (2 * ℓ - 1)) * η =
        (5 / 2 : ℝ) * (ℓ : ℝ) * a ^ (2 * ℓ) := by
      rw [ha_pow]; dsimp [a]; ring
    have hRHS_err_le :
        ((1 / ((p : ℝ) - 1)) * (
          (∑ r ∈ Finset.range m, ((r : ℝ) + 1) * (a ^ r * (1 + a ^ 2)) ^ 2) +
          ((m : ℝ) + 1) * (a ^ m * (1 + a)) ^ 2)) ≤
          ((1 / 2 : ℝ) * (ℓ : ℝ) + 3 / 5) * a ^ (2 * ℓ) :=
      os19_rhs_err_le ha_pos ha_lt hm hinv_p_bound
    have hsum_cmp :
        (2 * η / 5) ^ (2 * ℓ + 1) + ((2 * (ℓ : ℝ) - 1) * a ^ (2 * ℓ)) +
          ((1 / ((p : ℝ) - 1)) * (
            (∑ r ∈ Finset.range m, ((r : ℝ) + 1) * (a ^ r * (1 + a ^ 2)) ^ 2) +
            ((m : ℝ) + 1) * (a ^ m * (1 + a)) ^ 2)) ≤
          (5 / 2 : ℝ) * (ℓ : ℝ) * a ^ (2 * ℓ) := by
      have hid_rhs :
          (1 / 10 : ℝ) * a ^ (2 * ℓ) + ((2 * (ℓ : ℝ) - 1) * a ^ (2 * ℓ)) +
            ((1 / 2 : ℝ) * (ℓ : ℝ) + 3 / 5) * a ^ (2 * ℓ) =
            ((5 / 2 : ℝ) * (ℓ : ℝ) - 3 / 10) * a ^ (2 * ℓ) := by
        ring
      have hle_rhs : ((5 / 2 : ℝ) * (ℓ : ℝ) - 3 / 10) * a ^ (2 * ℓ) ≤
          (5 / 2 : ℝ) * (ℓ : ℝ) * a ^ (2 * ℓ) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith [h25_err_le, hRHS_err_le, hid_rhs, hle_rhs]
    linarith [hmain_comb, hLHS_2l_ub, hRHS_lb, hsum_cmp, hrhs_target]
  have h1W : (1 / W) * pseudoExpect D (fun x ↦ matrixQuadForm A (boolSignVec x)) ≤ η :=
    (mul_le_mul_iff_right₀ hcoeff_pos).mp hdiv_bound
  have hmulW := mul_le_mul_of_nonneg_left h1W hW_pos.le
  rw [← mul_assoc, mul_one_div_cancel hW_pos.ne', one_mul, mul_comm W η] at hmulW
  exact hmulW

/-- Repaired O'Donnell–Schramm $2$-XOR Sherali–Adams spectral refutation theorem (`[OS19,
Theorem 3.6, Corollary 3.7]`, proved in Lean under standard Lean axioms): for any nonempty finite
type `α`, symmetric matrix `A : Matrix α α ℝ` with strictly positive minimum row $\ell_1$ norm, and
threshold $\eta > \frac{5}{2} \rho(D^{-1} A)$, every $(p \ell + 1)$-local pseudo-distribution $D$
satisfies $|\tilde{\mathbb{E}}_D[y^\top A y]| \le \eta \sum_{u,v} |A_{u,v}|$. -/
theorem os19_two_xor_refutation {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {A : Matrix α α ℝ} (hA : A.IsSymm) (hmin : 0 < minRowL1Norm A) {η : ℝ}
    (hρ : (5 / 2 : ℝ) * realMatrixSpectralRadius (normWalkMatrix A) < η)
    {D : Ω[α] → ℝ} (hD : IsLocalPseudoDist (os19Locality A η) D) :
    |pseudoExpect D (fun x ↦ matrixQuadForm A (boolSignVec x))| ≤ η * matrixL1Norm A := by
  have hη0 : 0 < η := lt_of_le_of_lt
    (mul_nonneg (by norm_num) (realMatrixSpectralRadius_nonneg _)) hρ
  have hpos : ∀ u : α, 0 < rowL1Norm A u := fun u ↦ lt_of_lt_of_le hmin (minRowL1Norm_le A u)
  by_cases hη1 : η < 1
  · have hub : pseudoExpect D (fun x ↦ matrixQuadForm A (boolSignVec x)) ≤ η * matrixL1Norm A :=
      os19_quadForm_poly_bound hA hpos hη0 hη1 hρ hD
    have hneg_symm : (-A).IsSymm := hA.neg
    have hneg_row : ∀ u : α, rowL1Norm (-A) u = rowL1Norm A u := fun u ↦ by
      simp [rowL1Norm_def]
    have hneg_pos : ∀ u : α, 0 < rowL1Norm (-A) u := fun u ↦ by simpa [hneg_row u] using hpos u
    have hneg_min : minRowL1Norm (-A) = minRowL1Norm A := by
      simp [minRowL1Norm_def, hneg_row]
    have hneg_L1 : matrixL1Norm (-A) = matrixL1Norm A := by
      simp [matrixL1Norm_eq_sum_rowL1Norm, hneg_row]
    have hneg_walk : normWalkMatrix (-A) = -normWalkMatrix A := by
      ext u v; simp [normWalkMatrix_apply, hneg_row u]
    have hneg_spec : realMatrixSpectralRadius (normWalkMatrix (-A)) =
        realMatrixSpectralRadius (normWalkMatrix A) := by
      rw [hneg_walk]
      have hmap : (-normWalkMatrix A).map (Complex.ofRealHom : ℝ →+* ℂ) =
          -(normWalkMatrix A).map (Complex.ofRealHom : ℝ →+* ℂ) := by
        ext u v; simp
      have hspec : spectrum ℂ (-((normWalkMatrix A).map (Complex.ofRealHom : ℝ →+* ℂ))) =
          Neg.neg '' spectrum ℂ ((normWalkMatrix A).map (Complex.ofRealHom : ℝ →+* ℂ)) := by
        ext μ
        rw [Set.mem_image]
        simp only [mem_spectrum_complex_matrix_iff]
        constructor
        · rintro ⟨v, hv, hmv⟩
          refine ⟨-μ, ⟨v, hv, ?_⟩, neg_neg μ⟩
          ext i
          have hi := congrFun hmv i
          simp only [Matrix.neg_mulVec, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
          linear_combination -hi
        · rintro ⟨ν, ⟨v, hv, hmv⟩, rfl⟩
          refine ⟨v, hv, ?_⟩
          ext i
          have hi := congrFun hmv i
          simp only [Matrix.neg_mulVec, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
          linear_combination -hi
      rw [realMatrixSpectralRadius_def, realMatrixSpectralRadius_def, hmap,
        spectralRadius_eq_of_unital, spectralRadius_eq_of_unital, hspec]
      congr 1
      apply le_antisymm
      · refine iSup₂_le fun μ hμ ↦ ?_
        rcases hμ with ⟨ν, hν, rfl⟩
        simpa using le_iSup₂ (f := fun z (_ : z ∈ spectrum ℂ _) ↦ (‖z‖₊ : ℝ≥0∞)) ν hν
      · refine iSup₂_le fun ν hν ↦ ?_
        have hmem : -ν ∈
            Neg.neg '' spectrum ℂ ((normWalkMatrix A).map (Complex.ofRealHom : ℝ →+* ℂ)) :=
          ⟨ν, hν, rfl⟩
        simpa using le_iSup₂ (f := fun z (_ : z ∈ _) ↦ (‖z‖₊ : ℝ≥0∞)) (-ν) hmem
    have hD_neg : IsLocalPseudoDist (os19Locality (-A) η) D := by
      simpa [os19Locality, hneg_min, hneg_L1, hneg_spec] using hD
    have hρ_neg : (5 / 2 : ℝ) * realMatrixSpectralRadius (normWalkMatrix (-A)) < η := by
      simpa [hneg_spec] using hρ
    have hlb_neg := os19_quadForm_poly_bound hneg_symm hneg_pos hη0 hη1 hρ_neg hD_neg
    have hqf_neg : (fun x : Ω[α] ↦ matrixQuadForm (-A) (boolSignVec x)) =
        fun x ↦ -matrixQuadForm A (boolSignVec x) := funext fun x ↦ by
      simp [matrixQuadForm_def, Finset.sum_neg_distrib]
    rw [hqf_neg, pseudoExpect_neg, hneg_L1] at hlb_neg
    exact abs_le.mpr ⟨by linarith, hub⟩
  · have h1η : 1 ≤ η := le_of_not_gt hη1
    have hp1 : 0 < os19SampleCount η
        (os19StepCount (minRowL1Norm A / matrixL1Norm A)
          (realMatrixSpectralRadius (normWalkMatrix A)) η) := by
      rw [os19SampleCount, Nat.ceil_pos]
      positivity
    have hℓ1 : 0 < os19StepCount (minRowL1Norm A / matrixL1Norm A)
        (realMatrixSpectralRadius (normWalkMatrix A)) η :=
      lt_of_lt_of_le Nat.zero_lt_one (one_le_os19StepCount _ _ _)
    have hR2 : 2 ≤ os19Locality A η := by
      rw [os19Locality]
      have hmul : 1 ≤ os19SampleCount η _ * os19StepCount _ _ η := Nat.mul_pos hp1 hℓ1
      omega
    have hD2 : IsLocalPseudoDist 2 D := hD.of_le hR2
    have hid_sum : (fun x : Ω[α] ↦ matrixQuadForm A (boolSignVec x)) =
        fun x ↦ ∑ u : α, ∑ v : α, A u v * chi ℝ (symmDiff ({u} : Finset α) {v}) x :=
      funext fun x ↦ by
        rw [matrixQuadForm_def]
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
        rw [← chi_mul_chi, chi_singleton, chi_singleton]
        simp [boolSignVec_apply]; ring
    rw [hid_sum, pseudoExpect_sum]
    calc |∑ u : α, pseudoExpect D (fun x ↦ ∑ v : α,
          A u v * chi ℝ (symmDiff ({u} : Finset α) {v}) x)|
        ≤ ∑ u : α, |pseudoExpect D (fun x ↦ ∑ v : α,
            A u v * chi ℝ (symmDiff ({u} : Finset α) {v}) x)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ u : α, |∑ v : α, A u v * pseudoExpect D (chi ℝ (symmDiff ({u} : Finset α) {v}))| := by
          refine Finset.sum_congr rfl fun u _ ↦ congrArg abs ?_
          rw [pseudoExpect_sum]
          exact Finset.sum_congr rfl fun v _ ↦ pseudoExpect_smul D _ _
      _ ≤ ∑ u : α, ∑ v : α, |A u v * pseudoExpect D (chi ℝ (symmDiff ({u} : Finset α) {v}))| :=
          Finset.sum_le_sum fun u _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ u : α, ∑ v : α, |A u v| := by
          refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
          have hcard2 : (symmDiff ({u} : Finset α) {v}).card ≤ 2 :=
            (Finset.card_le_card Finset.symmDiff_subset_union).trans
              ((Finset.card_union_le _ _).trans (by norm_num))
          rw [abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (hD2.abs_pseudoExpect_chi_le_one hcard2)
      _ = matrixL1Norm A := (matrixL1Norm_def A).symm
      _ ≤ η * matrixL1Norm A := le_mul_of_one_le_left (matrixL1Norm_nonneg A) h1η

/-- Every symmetric matrix on a nonempty finite type with strictly positive row $\ell_1$ norms
has strictly positive walk-matrix spectral radius. -/
lemma realMatrixSpectralRadius_normWalkMatrix_pos_of_symm {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] {A : Matrix α α ℝ} (hA : A.IsSymm) (hpos : ∀ u : α, 0 < rowL1Norm A u) :
    0 < realMatrixSpectralRadius (normWalkMatrix A) := by
  let d := rowL1Norm A
  let B := Matrix.diagonal (fun u ↦ (Real.sqrt (d u))⁻¹) * A *
    Matrix.diagonal (fun u ↦ (Real.sqrt (d u))⁻¹)
  have hB_symm : B.IsSymm := by
    ext u v
    simp only [B, Matrix.transpose_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
    rw [hA.apply v u]; ring
  have hA_ne : A ≠ 0 := by
    intro h0
    obtain ⟨u₀⟩ := ‹Nonempty α›
    have hdu := hpos u₀
    simp [h0, rowL1Norm_def] at hdu
  have hB_ne : B ≠ 0 := by
    intro h0
    apply hA_ne
    ext u v
    have huv := congrFun (congrFun h0 u) v
    simp only [B, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.zero_apply] at huv
    have hu : (Real.sqrt (d u))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr (hpos u)).ne'
    have hv : (Real.sqrt (d v))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr (hpos v)).ne'
    exact (mul_eq_zero.mp ((mul_eq_zero.mp huv).resolve_right hv)).resolve_left hu
  rw [spectralRadius_conj_symmWalk A hpos]
  exact lt_of_lt_of_le (norm_pos_iff.mpr hB_ne) (norm_symm_le_realMatrixSpectralRadius hB_symm)

end Papers.arxiv_2608_18048
