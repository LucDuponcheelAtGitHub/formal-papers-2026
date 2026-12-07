module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katelynn Huneycutt, Samantha
   Sandberg-Clark, Liz Vivas, "A Non-Autonomous Model for Parabolic Implosion",
   arXiv:2601.16311, https://arxiv.org/abs/2601.16311. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_16311.PerturbedPolyLimits
public import Papers.arxiv_2601_16311.AdditiveChebyshev

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Difference Between Additive and Multiplicative Parabolic Implosion (Theorem C)

Section 5 and Introduction (`L189–196`, `L916–999`) formalization for `arXiv:2601.16311v1`
(*A Non-Autonomous Model for Parabolic Implosion*, by Katelynn Huneycutt, Samantha
Sandberg-Clark, and Liz Vivas), proved under standard Lean axioms.

We construct the explicit sequences `thmCTheta`, `thmCRho`, and `thmCEps` for all `N, k : ℕ`
(even and odd `N`), establish:
* `thmC_part1`: matrix and `OnePoint ℂ` conjugacy between
  `g_k(z) = z / (1 - z) + ε_k^2` and `f_k(z) = ρ_k z / (1 - z)` via `thmCConjGL` and the trace
  identity `exp_add_inv_eq_two_sub_sq`.
* `thmC_part2`: uniform convergence on compact subsets of `ℂ` of
  `g_N ∘ ⋯ ∘ g_1` to the identity via `tendsto_addPertQ_R_of_additive_paired`.
* `thmC_part3` (`\label{part3:thmC}`, repaired): non-convergence of `f_N ∘ ⋯ ∘ f_1(z)` to `z`
  for every `z ≠ 0` via `polyQ (thmCRho N) 0 N → -2 * I / π` and `∏ ρ_k → 1`.
* `thmC_at_zero_tendsto_zero`: explicit counterexample at `z = 0` to the literal phrasing in
  Introduction `L194` ("for any `z`"), since `z = 0` is fixed by every `f_k`.
* `thm_C`: combined existential theorem matching Section 5.
-/

public section

noncomputable section

open Complex Filter Finset Topology
open scoped OnePoint

namespace Papers.arxiv_2601_16311

/-! ### Construction of the Theorem C sequences and conjugacy -/

/-- Angle sequence `θ_k` for Theorem C: `π / (N - 1)` for `k ≤ N / 2` and `π / (N + 1)` for
`k > N / 2`. -/
def thmCTheta (N k : ℕ) : ℝ :=
  if k ≤ N / 2 then Real.pi / (N - 1) else Real.pi / (N + 1)

theorem thmCTheta_def (N k : ℕ) :
    thmCTheta N k = if k ≤ N / 2 then Real.pi / (N - 1) else Real.pi / (N + 1) := by rfl

lemma thmCTheta_le_half {N k : ℕ} (hk : k ≤ N / 2) :
    thmCTheta N k = Real.pi / (N - 1) := by
  simp [thmCTheta_def, hk]

lemma thmCTheta_gt_half {N k : ℕ} (hk : N / 2 < k) :
    thmCTheta N k = Real.pi / (N + 1) := by
  simp [thmCTheta_def, Nat.not_le.mpr hk]

/-- Multiplicative multiplier `ρ_k = exp (2 * I * θ_k)` for Theorem C. -/
def thmCRho (N k : ℕ) : ℂ :=
  Complex.exp (2 * Complex.I * thmCTheta N k)

theorem thmCRho_def (N k : ℕ) :
    thmCRho N k = Complex.exp (2 * Complex.I * thmCTheta N k) := by rfl

@[simp]
theorem thmCRho_ne_zero (N k : ℕ) : thmCRho N k ≠ 0 :=
  Complex.exp_ne_zero _

/-- Additive perturbation parameter `ε_k = 2 * sin (θ_k / 2)` for Theorem C. -/
def thmCEps (N k : ℕ) : ℂ :=
  (2 * Real.sin (thmCTheta N k / 2) : ℂ)

theorem thmCEps_def (N k : ℕ) :
    thmCEps N k = (2 * Real.sin (thmCTheta N k / 2) : ℂ) := by rfl

/-- Explicit affine conjugacy `P(z) = exp (I * θ) * z + (1 - exp (I * θ))` in `GL (Fin 2) ℂ`,
mapping `z = 1` to `1` and fixing `∞`. -/
def thmCConjGL (θ : ℂ) : GL (Fin 2) ℂ :=
  mobiusGL 1 ((Complex.exp (Complex.I * θ))⁻¹ - 1) 0 (Complex.exp (Complex.I * θ))⁻¹
    (by simp [Complex.exp_ne_zero])

theorem thmCConjGL_def (θ : ℂ) :
    thmCConjGL θ =
      mobiusGL 1 ((Complex.exp (Complex.I * θ))⁻¹ - 1) 0 (Complex.exp (Complex.I * θ))⁻¹
        (by simp [Complex.exp_ne_zero]) := by rfl

@[simp]
theorem thmCConjGL_coe (θ : ℂ) :
    (thmCConjGL θ : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => 1
        | 0, 1 => (Complex.exp (Complex.I * θ))⁻¹ - 1
        | 1, 0 => 0
        | 1, 1 => (Complex.exp (Complex.I * θ))⁻¹ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [thmCConjGL_def]

@[simp]
theorem thmCConjGL_smul_coe (θ z : ℂ) :
    thmCConjGL θ • (z : OnePoint ℂ) =
      ((Complex.exp (Complex.I * θ) * z + (1 - Complex.exp (Complex.I * θ)) : ℂ) :
        OnePoint ℂ) := by
  have hne : (Complex.exp (Complex.I * θ))⁻¹ ≠ 0 := inv_ne_zero (Complex.exp_ne_zero _)
  rw [thmCConjGL_def, mobiusGL_smul_coe]
  simp only [zero_mul, zero_add, one_mul, hne, ↓reduceIte]
  congr 1
  field_simp [Complex.exp_ne_zero]

@[simp]
theorem thmCConjGL_smul_infty (θ : ℂ) :
    thmCConjGL θ • (∞ : OnePoint ℂ) = ∞ := by
  rw [thmCConjGL_def, mobiusGL_smul_infty]
  simp

/-! ### Part 1: Individual conjugacy -/

private lemma two_mul_sin_half_sq (θ : ℂ) :
    (2 * Complex.sin (θ / 2)) ^ 2 =
      2 - Complex.exp (Complex.I * θ) - (Complex.exp (Complex.I * θ))⁻¹ := by
  rw [Complex.sin]
  set u := Complex.exp (Complex.I * θ)
  have h1 : Complex.exp (-(θ / 2) * Complex.I) * Complex.exp (θ / 2 * Complex.I) = 1 := by
    rw [← Complex.exp_add]; simp
  have h2 : Complex.exp (θ / 2 * Complex.I) ^ 2 = u := by
    rw [sq, ← Complex.exp_add]; congr 1; ring
  have h3 : Complex.exp (-(θ / 2) * Complex.I) ^ 2 = u⁻¹ := by
    rw [← h2, ← inv_pow]; congr 1; rw [← Complex.exp_neg]; congr 1; ring
  calc
    (2 * ((Complex.exp (-(θ / 2) * Complex.I) - Complex.exp (θ / 2 * Complex.I)) *
        Complex.I / 2)) ^ 2
      = (Complex.exp (-(θ / 2) * Complex.I) - Complex.exp (θ / 2 * Complex.I)) ^ 2 *
          Complex.I ^ 2 := by ring
    _ = (Complex.exp (-(θ / 2) * Complex.I) ^ 2 -
          2 * (Complex.exp (-(θ / 2) * Complex.I) * Complex.exp (θ / 2 * Complex.I)) +
          Complex.exp (θ / 2 * Complex.I) ^ 2) * (-1) := by rw [Complex.I_sq]; ring
    _ = (u⁻¹ - 2 * 1 + u) * (-1) := by rw [h1, h2, h3]
    _ = 2 - u - u⁻¹ := by ring

/-- Multiplier-perturbation trace identity
`exp (I * θ) + exp (-I * θ) = 2 - (2 sin (θ / 2))^2`. -/
theorem exp_add_inv_eq_two_sub_sq (θ : ℂ) :
    Complex.exp (Complex.I * θ) + (Complex.exp (Complex.I * θ))⁻¹ =
      2 - (2 * Complex.sin (θ / 2)) ^ 2 := by
  rw [two_mul_sin_half_sq]; ring

/-- Matrix intertwining identity for `thmCConjGL θ` conjugating `g(z) = z / (1 - z) + ε^2`
to `f(z) = exp (2 * I * θ) * z / (1 - z)`. -/
theorem thmCConjGL_matrix_conj (θ : ℂ) :
    Complex.exp (Complex.I * θ) •
        ((thmCConjGL θ : Matrix (Fin 2) (Fin 2) ℂ) *
          (parabolicPerturbGL 1 (2 * Complex.sin (θ / 2)) one_ne_zero :
            Matrix (Fin 2) (Fin 2) ℂ)) =
      (parabolicPerturbGL (Complex.exp (2 * Complex.I * θ)) 0 (Complex.exp_ne_zero _) :
          Matrix (Fin 2) (Fin 2) ℂ) *
        (thmCConjGL θ : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hu : Complex.exp (Complex.I * θ) ≠ 0 := Complex.exp_ne_zero _
  have hu2 : Complex.exp (2 * Complex.I * θ) = Complex.exp (Complex.I * θ) ^ 2 := by
    rw [sq, ← Complex.exp_add]; congr 1; ring
  have hsq : (2 * Complex.sin (θ / 2)) ^ 2 =
      2 - Complex.exp (Complex.I * θ) - (Complex.exp (Complex.I * θ))⁻¹ :=
    two_mul_sin_half_sq θ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.zero_eta, Fin.mk_one, Fin.isValue, thmCConjGL_coe, Matrix.of_apply,
      parabolicPerturbGL_coe, parabolicPerturbMatrix_zero_zero, parabolicPerturbMatrix_zero_one,
      parabolicPerturbMatrix_one_zero, parabolicPerturbMatrix_one_one,
      zero_pow (by decide : 2 ≠ 0), sub_zero, mul_zero, add_zero, zero_mul]
  · rw [hsq, hu2]; field_simp [hu]; ring
  · rw [hsq, hu2]; field_simp [hu]; ring
  · field_simp [hu]; ring
  · field_simp [hu]; ring

private lemma smul_eq_of_matrix_eq_smul {G₁ G₂ : GL (Fin 2) ℂ} {c : ℂ} (hc : c ≠ 0)
    (hmat : c • (G₁ : Matrix (Fin 2) (Fin 2) ℂ) = (G₂ : Matrix (Fin 2) (Fin 2) ℂ))
    (z : OnePoint ℂ) : G₁ • z = G₂ • z := by
  have h00 : G₂ 0 0 = c * G₁ 0 0 := (congrFun (congrFun hmat 0) 0).symm
  have h01 : G₂ 0 1 = c * G₁ 0 1 := (congrFun (congrFun hmat 0) 1).symm
  have h10 : G₂ 1 0 = c * G₁ 1 0 := (congrFun (congrFun hmat 1) 0).symm
  have h11 : G₂ 1 1 = c * G₁ 1 1 := (congrFun (congrFun hmat 1) 1).symm
  cases z with
  | infty =>
    rw [OnePoint.smul_infty_eq_ite, OnePoint.smul_infty_eq_ite, h00, h10]
    simp only [mul_eq_zero, hc, false_or]
    split_ifs with h
    · rfl
    · congr 1; field_simp [hc]
  | coe w =>
    rw [OnePoint.smul_some_eq_ite, OnePoint.smul_some_eq_ite, h00, h01, h10, h11]
    have hden : c * G₁ 1 0 * w + c * G₁ 1 1 = c * (G₁ 1 0 * w + G₁ 1 1) := by ring
    have hnum : c * G₁ 0 0 * w + c * G₁ 0 1 = c * (G₁ 0 0 * w + G₁ 0 1) := by ring
    simp only [hden, hnum, mul_eq_zero, hc, false_or]
    split_ifs with h
    · rfl
    · congr 1; field_simp [hc]

/-- Projective conjugacy on `OnePoint ℂ` for general `θ : ℂ`. -/
theorem thmCConjGL_smul_conj (θ : ℂ) (z : OnePoint ℂ) :
    thmCConjGL θ • (parabolicPerturbGL 1 (2 * Complex.sin (θ / 2)) one_ne_zero • z) =
      parabolicPerturbGL (Complex.exp (2 * Complex.I * θ)) 0 (Complex.exp_ne_zero _) •
        (thmCConjGL θ • z) := by
  rw [← mul_smul, ← mul_smul]
  refine smul_eq_of_matrix_eq_smul (Complex.exp_ne_zero (Complex.I * θ)) ?_ z
  simpa [Units.val_mul] using thmCConjGL_matrix_conj θ

/-- **Theorem C, Part (1)**: for all `N, k : ℕ`, `P = thmCConjGL θ_k`
conjugates `g_k(z) = z / (1 - z) + ε_k^2` to `f_k(z) = ρ_k z / (1 - z)` both as matrices and as
Möbius transformations on `OnePoint ℂ`, acting on `ℂ` as
`z ↦ exp (I * θ_k) * z + (1 - exp ...)`. -/
theorem thmC_part1 (N k : ℕ) :
    let θ : ℂ := (thmCTheta N k : ℂ)
    let P := thmCConjGL θ
    let g := parabolicPerturbGL 1 (thmCEps N k) one_ne_zero
    let f := parabolicPerturbGL (thmCRho N k) 0 (thmCRho_ne_zero N k)
    (Complex.exp (Complex.I * θ) • ((P : Matrix (Fin 2) (Fin 2) ℂ) *
        (g : Matrix (Fin 2) (Fin 2) ℂ)) =
      (f : Matrix (Fin 2) (Fin 2) ℂ) * (P : Matrix (Fin 2) (Fin 2) ℂ)) ∧
    (∀ z : OnePoint ℂ, P • (g • z) = f • (P • z)) ∧
    (∀ z : ℂ, P • (z : OnePoint ℂ) =
      ((Complex.exp (Complex.I * θ) * z + (1 - Complex.exp (Complex.I * θ)) : ℂ) :
        OnePoint ℂ)) ∧
    (P • (∞ : OnePoint ℂ) = ∞) := by
  dsimp only
  have heps : thmCEps N k = 2 * Complex.sin ((thmCTheta N k : ℂ) / 2) := by
    rw [thmCEps_def]; push_cast; rfl
  have hrho : thmCRho N k = Complex.exp (2 * Complex.I * (thmCTheta N k : ℂ)) := by
    rw [thmCRho_def]
  refine ⟨?_, ?_, fun z ↦ thmCConjGL_smul_coe _ z, thmCConjGL_smul_infty _⟩
  · simpa [heps, hrho] using thmCConjGL_matrix_conj (thmCTheta N k : ℂ)
  · intro z
    simpa [heps, hrho] using thmCConjGL_smul_conj (thmCTheta N k : ℂ) z

/-! ### Part 2: Uniform convergence of the additive composition -/

private lemma polyQ_one_eq_addPertQ (ε : ℕ → ℂ) (k : ℕ) :
    polyQ (fun _ ↦ 1) ε k = addPertQ 2 (fun j ↦ -(ε j) ^ 2) k := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 => simp only [polyQ_add_two, addPertQ_add_two, ih0, ih1]; ring

private lemma polyR_one_eq_addPertR (ε : ℕ → ℂ) (k : ℕ) :
    polyR (fun _ ↦ 1) ε k = addPertR 2 (fun j ↦ -(ε j) ^ 2) k := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 => simp only [polyR_add_two, addPertR_add_two, ih0, ih1]; ring

private lemma norm_thmCEps_c_sub_pi_le {N : ℕ} (hN : 2 ≤ N) :
    let c : ℕ → ℕ → ℂ := fun N k ↦ (N : ℂ) ^ 2 * (thmCEps N k - (Real.pi / N : ℂ))
    (∀ k, k ≤ N / 2 →
      ‖c N k - (Real.pi : ℂ)‖ ≤ (Real.pi ^ 3 / 3 + 2 * Real.pi) / N) ∧
    (∀ k, N / 2 < k →
      ‖c N k + (Real.pi : ℂ)‖ ≤ (Real.pi ^ 3 / 3 + 2 * Real.pi) / N) := by
  dsimp only
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hNp1_pos : (0 : ℝ) < (N : ℝ) + 1 := by linarith
  have hN_le_2Nm1 : (N : ℝ) ≤ 2 * ((N : ℝ) - 1) := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNm1c : (N : ℂ) - 1 ≠ 0 := by exact_mod_cast hNm1_pos.ne'
  have hNp1c : (N : ℂ) + 1 ≠ 0 := by exact_mod_cast hNp1_pos.ne'
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · set t : ℝ := Real.pi / ((N : ℝ) - 1)
    have ht_nonneg : 0 ≤ t := div_nonneg Real.pi_pos.le hNm1_pos.le
    have hsin := abs_two_mul_sin_half_sub_le ht_nonneg
    have hθ : thmCTheta N k = t := thmCTheta_le_half hk
    have hreal_id : (N : ℝ) ^ 2 * (2 * Real.sin (t / 2) - Real.pi / N) - Real.pi =
        (N : ℝ) ^ 2 * (2 * Real.sin (t / 2) - t) + Real.pi / ((N : ℝ) - 1) := by
      dsimp [t]; field_simp [hNpos.ne', hNm1_pos.ne']; ring
    have hid : (N : ℂ) ^ 2 * (thmCEps N k - (Real.pi / N : ℂ)) - (Real.pi : ℂ) =
        ((N : ℝ) ^ 2 * (2 * Real.sin (t / 2) - t) + Real.pi / ((N : ℝ) - 1) : ℝ) := by
      rw [thmCEps_def, hθ, ← hreal_id]
      push_cast; rfl
    rw [hid, Complex.norm_real, Real.norm_eq_abs]
    have hpow_le : (N : ℝ) ^ 2 / ((N : ℝ) - 1) ^ 3 ≤ 8 / N := by
      rw [div_le_div_iff₀ (pow_pos hNm1_pos 3) hNpos]
      calc (N : ℝ) ^ 2 * N = (N : ℝ) ^ 3 := by ring
        _ ≤ (2 * ((N : ℝ) - 1)) ^ 3 := pow_le_pow_left₀ hNpos.le hN_le_2Nm1 3
        _ = 8 * ((N : ℝ) - 1) ^ 3 := by ring
    have h1 : |(N : ℝ) ^ 2 * (2 * Real.sin (t / 2) - t)| ≤ (Real.pi ^ 3 / 3) / N := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      calc (N : ℝ) ^ 2 * |2 * Real.sin (t / 2) - t|
        ≤ (N : ℝ) ^ 2 * (t ^ 3 / 24) :=
            mul_le_mul_of_nonneg_left hsin (sq_nonneg _)
        _ = (Real.pi ^ 3 / 24) * ((N : ℝ) ^ 2 / ((N : ℝ) - 1) ^ 3) := by
            dsimp [t]; rw [div_pow]; ring
        _ ≤ (Real.pi ^ 3 / 24) * (8 / N) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ = (Real.pi ^ 3 / 3) / N := by ring
    have h2 : |Real.pi / ((N : ℝ) - 1)| ≤ 2 * Real.pi / N := by
      rw [abs_of_pos (div_pos Real.pi_pos hNm1_pos), div_le_div_iff₀ hNm1_pos hNpos]
      nlinarith [Real.pi_pos]
    calc |(N : ℝ) ^ 2 * (2 * Real.sin (t / 2) - t) + Real.pi / ((N : ℝ) - 1)|
      ≤ |(N : ℝ) ^ 2 * (2 * Real.sin (t / 2) - t)| + |Real.pi / ((N : ℝ) - 1)| :=
          abs_add_le _ _
      _ ≤ (Real.pi ^ 3 / 3) / N + 2 * Real.pi / N := add_le_add h1 h2
      _ = (Real.pi ^ 3 / 3 + 2 * Real.pi) / N := by ring
  · set t : ℝ := Real.pi / ((N : ℝ) + 1)
    have ht_nonneg : 0 ≤ t := div_nonneg Real.pi_pos.le hNp1_pos.le
    have hsin := abs_two_mul_sin_half_sub_le ht_nonneg
    have hθ : thmCTheta N k = t := thmCTheta_gt_half hk
    have hreal_id : (N : ℝ) ^ 2 * (2 * Real.sin (t / 2) - Real.pi / N) + Real.pi =
        (N : ℝ) ^ 2 * (2 * Real.sin (t / 2) - t) + Real.pi / ((N : ℝ) + 1) := by
      dsimp [t]; field_simp [hNpos.ne', hNp1_pos.ne']; ring
    have hid : (N : ℂ) ^ 2 * (thmCEps N k - (Real.pi / N : ℂ)) + (Real.pi : ℂ) =
        ((N : ℝ) ^ 2 * (2 * Real.sin (t / 2) - t) + Real.pi / ((N : ℝ) + 1) : ℝ) := by
      rw [thmCEps_def, hθ, ← hreal_id]
      push_cast; rfl
    rw [hid, Complex.norm_real, Real.norm_eq_abs]
    have hpow_le : (N : ℝ) ^ 2 / ((N : ℝ) + 1) ^ 3 ≤ 8 / N := by
      rw [div_le_div_iff₀ (pow_pos hNp1_pos 3) hNpos]
      have hN_le_p1 : (N : ℝ) ≤ (N : ℝ) + 1 := by linarith
      calc (N : ℝ) ^ 2 * N = (N : ℝ) ^ 3 := by ring
        _ ≤ ((N : ℝ) + 1) ^ 3 := pow_le_pow_left₀ hNpos.le hN_le_p1 3
        _ ≤ 8 * ((N : ℝ) + 1) ^ 3 := by linarith [pow_pos hNp1_pos 3]
    have h1 : |(N : ℝ) ^ 2 * (2 * Real.sin (t / 2) - t)| ≤ (Real.pi ^ 3 / 3) / N := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      calc (N : ℝ) ^ 2 * |2 * Real.sin (t / 2) - t|
        ≤ (N : ℝ) ^ 2 * (t ^ 3 / 24) :=
            mul_le_mul_of_nonneg_left hsin (sq_nonneg _)
        _ = (Real.pi ^ 3 / 24) * ((N : ℝ) ^ 2 / ((N : ℝ) + 1) ^ 3) := by
            dsimp [t]; rw [div_pow]; ring
        _ ≤ (Real.pi ^ 3 / 24) * (8 / N) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ = (Real.pi ^ 3 / 3) / N := by ring
    have h2 : |Real.pi / ((N : ℝ) + 1)| ≤ 2 * Real.pi / N := by
      rw [abs_of_pos (div_pos Real.pi_pos hNp1_pos), div_le_div_iff₀ hNp1_pos hNpos]
      nlinarith [Real.pi_pos]
    calc |(N : ℝ) ^ 2 * (2 * Real.sin (t / 2) - t) + Real.pi / ((N : ℝ) + 1)|
      ≤ |(N : ℝ) ^ 2 * (2 * Real.sin (t / 2) - t)| + |Real.pi / ((N : ℝ) + 1)| :=
          abs_add_le _ _
      _ ≤ (Real.pi ^ 3 / 3) / N + 2 * Real.pi / N := add_le_add h1 h2
      _ = (Real.pi ^ 3 / 3 + 2 * Real.pi) / N := by ring

/-- **Theorem C, Part (2)**: for the additive sequence
`g_k(z) = z / (1 - z) + (thmCEps N k)^2`, the `N`-fold composition `g_N ∘ ⋯ ∘ g_1` avoids `∞`
and converges uniformly on every compact subset `K ⊆ ℂ` to the identity as `N → ∞` (for both
even and odd `N`). -/
theorem thmC_part2 {K : Set ℂ} (hK : IsCompact K) :
    (∀ᶠ N in atTop, ∀ z ∈ K,
      parabolicCompMap (fun _ ↦ 1) (thmCEps N) (fun _ ↦ one_ne_zero) N (z : OnePoint ℂ) ≠ ∞) ∧
    TendstoUniformlyOn
      (fun N (z : ℂ) ↦ OnePoint.affineChart
        (parabolicCompMap (fun _ ↦ 1) (thmCEps N) (fun _ ↦ one_ne_zero) N (z : OnePoint ℂ)))
      id atTop K := by
  let ε' : ℕ → ℕ → ℂ := fun N k ↦ if N = 0 then 0 else thmCEps N k
  let c : ℕ → ℕ → ℂ := fun N k ↦ (N : ℂ) ^ 2 * (ε' N k - (Real.pi / N : ℂ))
  have hε' : ∀ N k, ε' N k = (Real.pi / N : ℂ) + c N k / (N : ℂ) ^ 2 := by
    intro N k
    by_cases hN : N = 0
    · subst hN; simp [ε', c]
    · have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
      dsimp [ε', c]
      simp only [hN, ↓reduceIte]
      field_simp [hNc]
      ring
  let M : ℝ := Real.pi ^ 3 / 3 + 2 * Real.pi
  let C : ℝ := Real.pi + 2 * M
  have hM : 0 ≤ M := by positivity
  have hC : 0 ≤ C := by positivity
  have hc : ∃ C' ≥ 0, ∀ᶠ N : ℕ in atTop, ∃ k_ex : ℕ,
      (∀ k ∈ Finset.Icc 1 N, ‖c N k‖ ≤ C') ∧
      (∀ k ∈ Finset.Icc 1 (N - 1), k ≠ k_ex → ‖c N k + c N (N - k)‖ ≤ C' / N) := by
    refine ⟨C, hC, ?_⟩
    filter_upwards [eventually_ge_atTop 2] with N hN2
    have hN0 : N ≠ 0 := by omega
    have hN_ge : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    have hNpos : (0 : ℝ) < N := by linarith
    have hc_eq : ∀ k, c N k = (N : ℂ) ^ 2 * (thmCEps N k - (Real.pi / N : ℂ)) := fun k ↦ by
      simp [c, ε', hN0]
    obtain ⟨hbd1, hbd2⟩ := norm_thmCEps_c_sub_pi_le hN2
    have herr_bd : ∀ k, (k ≤ N / 2 → ‖c N k - (Real.pi : ℂ)‖ ≤ M / N) ∧
        (N / 2 < k → ‖c N k + (Real.pi : ℂ)‖ ≤ M / N) := fun k ↦ by
      rw [hc_eq]; exact ⟨hbd1 k, hbd2 k⟩
    refine ⟨N / 2, fun k _ ↦ ?_, fun k hk hne ↦ ?_⟩
    · by_cases hle : k ≤ N / 2
      · have htri := norm_add_le (c N k - (Real.pi : ℂ)) (Real.pi : ℂ)
        rw [sub_add_cancel] at htri
        have hpi_norm : ‖(Real.pi : ℂ)‖ = Real.pi := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
        have hMN : M / N ≤ M := div_le_self hM (by linarith)
        have h1 := (herr_bd k).1 hle
        linarith [show M ≤ 2 * M by linarith]
      · have hgt : N / 2 < k := Nat.lt_of_not_ge hle
        have htri := norm_add_le (c N k + (Real.pi : ℂ)) (-(Real.pi : ℂ))
        rw [show c N k + (Real.pi : ℂ) + -(Real.pi : ℂ) = c N k by ring] at htri
        have hpi_norm : ‖-(Real.pi : ℂ)‖ = Real.pi := by
          rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
        have hMN : M / N ≤ M := div_le_self hM (by linarith)
        have h1 := (herr_bd k).2 hgt
        linarith [show M ≤ 2 * M by linarith]
    · have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkN : k ≤ N - 1 := (Finset.mem_Icc.mp hk).2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : ‖c N k - (Real.pi : ℂ)‖ ≤ M / N := (herr_bd k).1 hlt.le
        have hnk : N / 2 < N - k := by omega
        have h2 : ‖c N (N - k) + (Real.pi : ℂ)‖ ≤ M / N := (herr_bd (N - k)).2 hnk
        have hid : c N k + c N (N - k) =
            (c N k - (Real.pi : ℂ)) + (c N (N - k) + (Real.pi : ℂ)) := by ring
        rw [hid]
        calc ‖(c N k - (Real.pi : ℂ)) + (c N (N - k) + (Real.pi : ℂ))‖
          ≤ ‖c N k - (Real.pi : ℂ)‖ + ‖c N (N - k) + (Real.pi : ℂ)‖ := norm_add_le _ _
          _ ≤ M / N + M / N := add_le_add h1 h2
          _ = (2 * M) / N := by ring
          _ ≤ C / N := div_le_div_of_nonneg_right (by dsimp [C]; linarith [Real.pi_pos]) hNpos.le
      · have h1 : ‖c N k + (Real.pi : ℂ)‖ ≤ M / N := (herr_bd k).2 hgt
        have hnk : N - k ≤ N / 2 := by omega
        have h2 : ‖c N (N - k) - (Real.pi : ℂ)‖ ≤ M / N := (herr_bd (N - k)).1 hnk
        have hid : c N k + c N (N - k) =
            (c N k + (Real.pi : ℂ)) + (c N (N - k) - (Real.pi : ℂ)) := by ring
        rw [hid]
        calc ‖(c N k + (Real.pi : ℂ)) + (c N (N - k) - (Real.pi : ℂ))‖
          ≤ ‖c N k + (Real.pi : ℂ)‖ + ‖c N (N - k) - (Real.pi : ℂ)‖ := norm_add_le _ _
          _ ≤ M / N + M / N := add_le_add h1 h2
          _ = (2 * M) / N := by ring
          _ ≤ C / N := div_le_div_of_nonneg_right (by dsimp [C]; linarith [Real.pi_pos]) hNpos.le
  obtain ⟨hqN', hqN1', hrN', hrN1'⟩ := tendsto_addPertQ_R_of_additive_paired ε' c hε' hc
  have hε_eq : ∀ᶠ N in atTop, ε' N = thmCEps N := by
    filter_upwards [eventually_ge_atTop 1] with N hN1
    have hN0 : N ≠ 0 := by omega
    ext k; simp [ε', hN0]
  have hqN : Tendsto (fun N ↦ polyQ (fun _ ↦ 1) (thmCEps N) N) atTop (𝓝 0) := by
    refine hqN'.congr' ?_
    filter_upwards [hε_eq] with N hN
    rw [polyQ_one_eq_addPertQ, hN]
  have hqN1 : Tendsto (fun N ↦ polyQ (fun _ ↦ 1) (thmCEps N) (N + 1)) atTop (𝓝 (-1)) := by
    refine hqN1'.congr' ?_
    filter_upwards [hε_eq] with N hN
    rw [polyQ_one_eq_addPertQ, hN]
  have hrN : Tendsto (fun N ↦ polyR (fun _ ↦ 1) (thmCEps N) N) atTop (𝓝 (-1)) := by
    refine hrN'.congr' ?_
    filter_upwards [hε_eq] with N hN
    rw [polyR_one_eq_addPertR, hN]
  have hrN1 : Tendsto (fun N ↦ polyR (fun _ ↦ 1) (thmCEps N) (N + 1)) atTop (𝓝 (-1)) := by
    refine hrN1'.congr' ?_
    filter_upwards [hε_eq] with N hN
    rw [polyR_one_eq_addPertR, hN]
  exact tendstoUniformlyOn_id_of_polyQ_polyR (fun _ _ ↦ 1) thmCEps (fun _ _ ↦ one_ne_zero)
    (by norm_num : (-1 : ℂ) ≠ 0) hqN hqN1 hrN hrN1 hK

/-! ### Part 3: Non-convergence of the multiplicative composition -/

private lemma polyQ_zero_eq_sum_prod (ρ : ℕ → ℂ) (n : ℕ) :
    polyQ ρ 0 n = ∑ k ∈ Finset.range n, ∏ j ∈ Finset.Icc 1 k, ρ j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, ← polyQ_diff_zero_eps ρ n]
    ring

private lemma thmCRho_eq_ite (N j : ℕ) :
    thmCRho N j =
      if j ≤ N / 2 then Complex.exp (2 * Real.pi * Complex.I / ((N : ℂ) - 1))
      else Complex.exp (2 * Real.pi * Complex.I / ((N : ℂ) + 1)) := by
  rw [thmCRho_def, thmCTheta_def]
  split_ifs <;> · push_cast; congr 1; ring

private lemma prod_Icc_thmCRho_le_half {N k : ℕ} (hk : k ≤ N / 2) :
    ∏ j ∈ Finset.Icc 1 k, thmCRho N j =
      Complex.exp (2 * Real.pi * Complex.I / ((N : ℂ) - 1)) ^ k := by
  have hcongr : ∏ j ∈ Finset.Icc 1 k, thmCRho N j =
      ∏ _j ∈ Finset.Icc 1 k, Complex.exp (2 * Real.pi * Complex.I / ((N : ℂ) - 1)) := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hle : j ≤ N / 2 := le_trans (Finset.mem_Icc.mp hj).2 hk
    rw [thmCRho_eq_ite, ite_eq_left_iff.mpr (fun h ↦ absurd hle h)]
  rw [hcongr, Finset.prod_const, Nat.card_Icc, add_tsub_cancel_right]

private lemma prod_Icc_thmCRho_ge_half {N k : ℕ} (hk : N / 2 ≤ k) :
    ∏ j ∈ Finset.Icc 1 k, thmCRho N j =
      Complex.exp (2 * Real.pi * Complex.I / ((N : ℂ) - 1)) ^ (N / 2) *
        Complex.exp (2 * Real.pi * Complex.I / ((N : ℂ) + 1)) ^ (k - N / 2) := by
  have hIcc : Finset.Icc 1 k = Finset.Icc 1 (N / 2) ∪ Finset.Icc (N / 2 + 1) k := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 (N / 2)) (Finset.Icc (N / 2 + 1) k) := by
    rw [Finset.disjoint_left]; intro j hj1 hj2
    rw [Finset.mem_Icc] at hj1 hj2; omega
  rw [hIcc, Finset.prod_union hdisj, prod_Icc_thmCRho_le_half le_rfl]
  congr 1
  have hcongr : ∏ j ∈ Finset.Icc (N / 2 + 1) k, thmCRho N j =
      ∏ _j ∈ Finset.Icc (N / 2 + 1) k,
        Complex.exp (2 * Real.pi * Complex.I / ((N : ℂ) + 1)) := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hnot : ¬ j ≤ N / 2 := by have := (Finset.mem_Icc.mp hj).1; omega
    rw [thmCRho_eq_ite, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
  rw [hcongr, Finset.prod_const, Nat.card_Icc,
    show k + 1 - (N / 2 + 1) = k - N / 2 by omega]

/-- Exact split of `∏_{k=1}^N ρ_k` into the first `N / 2` and remaining `N - N / 2` factors. -/
theorem prod_thmCRho_eq (N : ℕ) :
    ∏ k ∈ Finset.Icc 1 N, thmCRho N k =
      Complex.exp (2 * Real.pi * Complex.I / ((N : ℂ) - 1)) ^ (N / 2) *
        Complex.exp (2 * Real.pi * Complex.I / ((N : ℂ) + 1)) ^ (N - N / 2) :=
  prod_Icc_thmCRho_ge_half (Nat.div_le_self N 2)

/-- Exact split of `polyQ (thmCRho N) 0 N` in terms of `unpertT` on the two blocks of length
`N / 2` and `N - N / 2` (valid for all `N : ℕ`, both even and odd). -/
theorem polyQ_thmCRho_eq (N : ℕ) :
    let s := Complex.exp (2 * Real.pi * Complex.I / ((N : ℂ) - 1))
    let t := Complex.exp (2 * Real.pi * Complex.I / ((N : ℂ) + 1))
    polyQ (thmCRho N) 0 N = unpertT s (N / 2) + s ^ (N / 2) * unpertT t (N - N / 2) := by
  dsimp only
  set s := Complex.exp (2 * Real.pi * Complex.I / ((N : ℂ) - 1))
  set t := Complex.exp (2 * Real.pi * Complex.I / ((N : ℂ) + 1))
  have hN_split : N = N / 2 + (N - N / 2) := by omega
  rw [polyQ_zero_eq_sum_prod]
  have hsum : ∑ k ∈ Finset.range N, ∏ j ∈ Finset.Icc 1 k, thmCRho N j =
      ∑ k ∈ Finset.range (N / 2 + (N - N / 2)), ∏ j ∈ Finset.Icc 1 k, thmCRho N j := by
    rw [← hN_split]
  have h1 : ∑ k ∈ Finset.range (N / 2), ∏ j ∈ Finset.Icc 1 k, thmCRho N j =
      unpertT s (N / 2) := by
    rw [unpertT_eq_geom_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    exact prod_Icc_thmCRho_le_half (Finset.mem_range.mp hk).le
  have h2 : ∑ r ∈ Finset.range (N - N / 2), ∏ j ∈ Finset.Icc 1 (N / 2 + r), thmCRho N j =
      s ^ (N / 2) * unpertT t (N - N / 2) := by
    rw [unpertT_eq_geom_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [prod_Icc_thmCRho_ge_half (by omega : N / 2 ≤ N / 2 + r), Nat.add_sub_cancel_left]
  rw [hsum, Finset.sum_range_add, h1, h2]

private lemma norm_inv_exp_I_sub_one_add_half_add_I_div_le {φ : ℝ}
    (hφ0 : 0 < φ) (hφpi : φ ≤ Real.pi) :
    Complex.exp (Complex.I * φ) ≠ 1 ∧
    ‖(Complex.exp (Complex.I * φ) - 1)⁻¹ + 1 / 2 + Complex.I / φ‖ ≤ Real.pi / 16 * φ := by
  set x : ℝ := φ / 2
  have hx0 : 0 < x := by positivity
  have hxpi2 : x ≤ Real.pi / 2 := by dsimp [x]; linarith
  have hsin_pos : 0 < Real.sin x :=
    Real.sin_pos_of_pos_of_lt_pi hx0 (by linarith [Real.pi_pos])
  have hφx : (φ : ℂ) = 2 * (x : ℂ) := by dsimp [x]; push_cast; ring
  have hsin_c : 2 * Complex.I * (Real.sin x : ℂ) =
      Complex.exp ((x : ℂ) * Complex.I) - Complex.exp (-(x : ℂ) * Complex.I) := by
    rw [Complex.ofReal_sin, Complex.sin]
    calc 2 * Complex.I * ((Complex.exp (-(x : ℂ) * Complex.I) -
          Complex.exp ((x : ℂ) * Complex.I)) * Complex.I / 2)
      = (Complex.exp (-(x : ℂ) * Complex.I) - Complex.exp ((x : ℂ) * Complex.I)) *
          Complex.I ^ 2 := by ring
      _ = Complex.exp ((x : ℂ) * Complex.I) - Complex.exp (-(x : ℂ) * Complex.I) := by
          rw [Complex.I_sq]; ring
  have hcos_c : 2 * (Real.cos x : ℂ) =
      Complex.exp ((x : ℂ) * Complex.I) + Complex.exp (-(x : ℂ) * Complex.I) := by
    rw [Complex.ofReal_cos, Complex.cos]; ring
  have hexp_sub : Complex.exp (Complex.I * φ) - 1 =
      Complex.exp (Complex.I * x) * (2 * Complex.I * Real.sin x) := by
    rw [hsin_c, mul_sub, ← Complex.exp_add, ← Complex.exp_add, hφx]
    have h1 : Complex.I * (x : ℂ) + (x : ℂ) * Complex.I = Complex.I * (2 * (x : ℂ)) := by ring
    have h2 : Complex.I * (x : ℂ) + -(x : ℂ) * Complex.I = 0 := by ring
    rw [h1, h2, Complex.exp_zero]
  have hexp_add : Complex.exp (Complex.I * φ) + 1 =
      Complex.exp (Complex.I * x) * (2 * Real.cos x) := by
    rw [hcos_c, mul_add, ← Complex.exp_add, ← Complex.exp_add, hφx]
    have h1 : Complex.I * (x : ℂ) + (x : ℂ) * Complex.I = Complex.I * (2 * (x : ℂ)) := by ring
    have h2 : Complex.I * (x : ℂ) + -(x : ℂ) * Complex.I = 0 := by ring
    rw [h1, h2, Complex.exp_zero]
  have hne_one : Complex.exp (Complex.I * φ) ≠ 1 := by
    intro heq
    have h0 : Complex.exp (Complex.I * φ) - 1 = 0 := sub_eq_zero.mpr heq
    rw [hexp_sub] at h0
    have hsin_ne : (Real.sin x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin_pos.ne'
    exact absurd h0 (mul_ne_zero (Complex.exp_ne_zero _)
      (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hsin_ne))
  refine ⟨hne_one, ?_⟩
  have hsub_ne : Complex.exp (Complex.I * φ) - 1 ≠ 0 := sub_ne_zero.mpr hne_one
  have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
  have hsin_ne : (Real.sin x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin_pos.ne'
  have hid : (Complex.exp (Complex.I * φ) - 1)⁻¹ + 1 / 2 + Complex.I / φ =
      Complex.I * (((Real.sin x - x * Real.cos x) / (2 * x * Real.sin x) : ℝ) : ℂ) := by
    have h1 : (Complex.exp (Complex.I * φ) - 1)⁻¹ + 1 / 2 =
        (Complex.exp (Complex.I * φ) + 1) / (2 * (Complex.exp (Complex.I * φ) - 1)) := by
      field_simp [hsub_ne]; ring
    rw [h1, hexp_add, hexp_sub, hφx]
    push_cast
    have hex_ne : Complex.exp (Complex.I * (x : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    have hsin_ne' : Complex.sin (x : ℂ) ≠ 0 := by simpa [Complex.ofReal_sin] using hsin_ne
    field_simp [hex_ne, hsin_ne', hx_ne, Complex.I_ne_zero]
    ring_nf
    simp only [Complex.I_sq]
    ring
  rw [hid, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hsin_le : Real.sin x ≤ x := Real.sin_le hx0.le
  have hsin_ge : x - x ^ 3 / 6 ≤ Real.sin x := Real.sin_ge_sub_cube hx0.le
  have hcos_le : Real.cos x ≤ 1 := Real.cos_le_one x
  have hcos_ge : 1 - x ^ 2 / 2 ≤ Real.cos x := Real.one_sub_sq_div_two_le_cos
  have hnum_abs : |Real.sin x - x * Real.cos x| ≤ x ^ 3 / 2 := by
    rw [abs_le]
    have hmul_le : x * Real.cos x ≤ x * 1 := mul_le_mul_of_nonneg_left hcos_le hx0.le
    have hmul_ge : x * (1 - x ^ 2 / 2) ≤ x * Real.cos x :=
      mul_le_mul_of_nonneg_left hcos_ge hx0.le
    constructor <;> nlinarith [pow_pos hx0 3]
  have hJ : 2 / Real.pi * x ≤ Real.sin x := Real.mul_le_sin hx0.le hxpi2
  have hden_ge : 4 / Real.pi * x ^ 2 ≤ 2 * x * Real.sin x := by
    calc 4 / Real.pi * x ^ 2 = 2 * x * (2 / Real.pi * x) := by ring
      _ ≤ 2 * x * Real.sin x := mul_le_mul_of_nonneg_left hJ (by positivity)
  have hden_pos : 0 < 4 / Real.pi * x ^ 2 := by positivity
  rw [abs_div, abs_of_pos (by positivity : 0 < 2 * x * Real.sin x)]
  calc |Real.sin x - x * Real.cos x| / (2 * x * Real.sin x)
    ≤ (x ^ 3 / 2) / (4 / Real.pi * x ^ 2) := div_le_div₀ (by positivity) hnum_abs hden_pos hden_ge
    _ = Real.pi / 8 * x := by field_simp [hx0.ne', Real.pi_pos.ne']; ring
    _ = Real.pi / 16 * φ := by dsimp [x]; ring

private lemma thmCRho_half_pow_eq {N : ℕ} (hN : 2 ≤ N) :
    let d : ℕ := 2 * (N / 2) + 1 - N
    Complex.exp (2 * Real.pi * Complex.I / ((N : ℂ) - 1)) ^ (N / 2) =
      -Complex.exp (Real.pi * Complex.I * (d : ℂ) / ((N : ℂ) - 1)) := by
  dsimp only
  have hNm1 : ((N : ℂ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    exact_mod_cast (by linarith : (N : ℝ) - 1 ≠ 0)
  have hnat : 2 * (N / 2) + 1 = N + (2 * (N / 2) + 1 - N) := by omega
  have hc : (2 : ℂ) * ((N / 2 : ℕ) : ℂ) + 1 =
      (N : ℂ) + ((2 * (N / 2) + 1 - N : ℕ) : ℂ) := by
    exact_mod_cast hnat
  have hd_eq : (2 : ℂ) * ((N / 2 : ℕ) : ℂ) =
      ((N : ℂ) - 1) + ((2 * (N / 2) + 1 - N : ℕ) : ℂ) := by
    linear_combination hc
  rw [← Complex.exp_nat_mul]
  have harg : ((N / 2 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / ((N : ℂ) - 1)) =
      Real.pi * Complex.I +
        Real.pi * Complex.I * ((2 * (N / 2) + 1 - N : ℕ) : ℂ) / ((N : ℂ) - 1) := by
    calc ((N / 2 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / ((N : ℂ) - 1))
      = Real.pi * Complex.I * ((2 : ℂ) * ((N / 2 : ℕ) : ℂ)) / ((N : ℂ) - 1) := by ring
      _ = Real.pi * Complex.I * (((N : ℂ) - 1) + ((2 * (N / 2) + 1 - N : ℕ) : ℂ)) /
            ((N : ℂ) - 1) := by rw [hd_eq]
      _ = Real.pi * Complex.I +
            Real.pi * Complex.I * ((2 * (N / 2) + 1 - N : ℕ) : ℂ) / ((N : ℂ) - 1) := by
          field_simp [hNm1]
  rw [harg, Complex.exp_add, Complex.exp_pi_mul_I, neg_one_mul]

private lemma thmCRho_tail_pow_eq {N : ℕ} (hN : 1 ≤ N) :
    let d : ℕ := 2 * (N / 2) + 1 - N
    Complex.exp (2 * Real.pi * Complex.I / ((N : ℂ) + 1)) ^ (N - N / 2) =
      -Complex.exp (-(Real.pi * Complex.I * (d : ℂ) / ((N : ℂ) + 1))) := by
  dsimp only
  have hNp1 : ((N : ℂ) + 1) ≠ 0 := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    exact_mod_cast (by linarith : (N : ℝ) + 1 ≠ 0)
  have hnat : 2 * (N - N / 2) + (2 * (N / 2) + 1 - N) = N + 1 := by omega
  have hc : (2 : ℂ) * ((N - N / 2 : ℕ) : ℂ) + ((2 * (N / 2) + 1 - N : ℕ) : ℂ) =
      (N : ℂ) + 1 := by
    exact_mod_cast hnat
  have hd_eq : (2 : ℂ) * ((N - N / 2 : ℕ) : ℂ) =
      ((N : ℂ) + 1) - ((2 * (N / 2) + 1 - N : ℕ) : ℂ) := by
    linear_combination hc
  rw [← Complex.exp_nat_mul]
  have harg : ((N - N / 2 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / ((N : ℂ) + 1)) =
      Real.pi * Complex.I +
        (-(Real.pi * Complex.I * ((2 * (N / 2) + 1 - N : ℕ) : ℂ) / ((N : ℂ) + 1))) := by
    calc ((N - N / 2 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / ((N : ℂ) + 1))
      = Real.pi * Complex.I * ((2 : ℂ) * ((N - N / 2 : ℕ) : ℂ)) / ((N : ℂ) + 1) := by ring
      _ = Real.pi * Complex.I * (((N : ℂ) + 1) - ((2 * (N / 2) + 1 - N : ℕ) : ℂ)) /
            ((N : ℂ) + 1) := by rw [hd_eq]
      _ = Real.pi * Complex.I +
            (-(Real.pi * Complex.I * ((2 * (N / 2) + 1 - N : ℕ) : ℂ) / ((N : ℂ) + 1))) := by
          field_simp [hNp1]; ring
  rw [harg, Complex.exp_add, Complex.exp_pi_mul_I, neg_one_mul]

/-- The determinant product `∏_{k=1}^N ρ_k` converges to `1` as `N → ∞` (for both even and odd
`N`). -/
theorem tendsto_prod_thmCRho :
    Tendsto (fun N ↦ ∏ k ∈ Finset.Icc 1 N, thmCRho N k) atTop (𝓝 1) := by
  have harg : Tendsto (fun N : ℕ ↦
      Real.pi * Complex.I * (2 * (N / 2) + 1 - N : ℕ) / ((N : ℂ) - 1) -
        Real.pi * Complex.I * (2 * (N / 2) + 1 - N : ℕ) / ((N : ℂ) + 1)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun N : ℕ ↦ (4 * Real.pi) / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine squeeze_zero' (by filter_upwards with N; exact norm_nonneg _) ?_ hlim
    filter_upwards [eventually_ge_atTop 2] with N hN2
    have hN_ge : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    have hNpos : (0 : ℝ) < N := by linarith
    have hNm1_ge : (N : ℝ) / 2 ≤ (N : ℝ) - 1 := by linarith
    have hd_le : ((2 * (N / 2) + 1 - N : ℕ) : ℝ) ≤ 1 := by
      exact_mod_cast (by omega : 2 * (N / 2) + 1 - N ≤ 1)
    have h1 : ‖Real.pi * Complex.I * (2 * (N / 2) + 1 - N : ℕ) / ((N : ℂ) - 1)‖ ≤
        2 * Real.pi / N := by
      rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, Complex.norm_natCast,
        show ((N : ℂ) - 1) = (((N : ℝ) - 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      calc Real.pi * ((2 * (N / 2) + 1 - N : ℕ) : ℝ) / ((N : ℝ) - 1)
        ≤ (Real.pi * 1) / ((N : ℝ) / 2) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hd_le Real.pi_pos.le)
              (by positivity) hNm1_ge
        _ = 2 * Real.pi / N := by ring
    have h2 : ‖Real.pi * Complex.I * (2 * (N / 2) + 1 - N : ℕ) / ((N : ℂ) + 1)‖ ≤
        2 * Real.pi / N := by
      rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, Complex.norm_natCast,
        show ((N : ℂ) + 1) = (((N : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      calc Real.pi * ((2 * (N / 2) + 1 - N : ℕ) : ℝ) / ((N : ℝ) + 1)
        ≤ (Real.pi * 1) / N :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hd_le Real.pi_pos.le)
              hNpos (by linarith)
        _ ≤ 2 * Real.pi / N :=
            div_le_div_of_nonneg_right (by linarith only [Real.pi_pos]) hNpos.le
    calc ‖Real.pi * Complex.I * (2 * (N / 2) + 1 - N : ℕ) / ((N : ℂ) - 1) -
          Real.pi * Complex.I * (2 * (N / 2) + 1 - N : ℕ) / ((N : ℂ) + 1)‖
      ≤ ‖Real.pi * Complex.I * (2 * (N / 2) + 1 - N : ℕ) / ((N : ℂ) - 1)‖ +
          ‖Real.pi * Complex.I * (2 * (N / 2) + 1 - N : ℕ) / ((N : ℂ) + 1)‖ := norm_sub_le _ _
      _ ≤ 2 * Real.pi / N + 2 * Real.pi / N := add_le_add h1 h2
      _ = 4 * Real.pi / N := by ring
  have hexp := (Complex.continuous_exp.tendsto 0).comp harg
  rw [Complex.exp_zero] at hexp
  refine hexp.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN2
  dsimp only [Function.comp_def]
  rw [prod_thmCRho_eq, thmCRho_half_pow_eq hN2, thmCRho_tail_pow_eq (by omega),
    neg_mul_neg, ← Complex.exp_add, sub_eq_add_neg]

private lemma norm_exp_half_error {x : ℂ} (hx : ‖x‖ ≤ 1) :
    ‖(-Complex.exp x) - (-1 - x)‖ ≤ ‖x‖ ^ 2 := by
  rw [show (-Complex.exp x) - (-1 - x) = -(Complex.exp x - 1 - x) by ring, norm_neg]
  exact Complex.norm_exp_sub_one_sub_id_le hx

private lemma thmC_halg_tail_bound {N : ℕ} (hN_ge : (5 : ℝ) ≤ N) :
    let d : ℕ := 2 * (N / 2) + 1 - N
    ‖(2 * (d : ℂ) - Complex.I * Real.pi * (d : ℂ) * (1 + (d : ℂ)) / 2) / ((N : ℂ) - 1) +
        (Complex.I * Real.pi * (d : ℂ) / 2) / ((N : ℂ) + 1) -
        (Real.pi ^ 2 * (d : ℂ) ^ 2 / 2) / (((N : ℂ) - 1) * ((N : ℂ) + 1))‖ ≤
      ((4 + 3 * Real.pi + Real.pi ^ 2) + Real.pi ^ 2) / N := by
  dsimp only
  set d : ℕ := 2 * (N / 2) + 1 - N
  have hd_le : (d : ℝ) ≤ 1 := by exact_mod_cast (by omega : d ≤ 1)
  have hNpos : (0 : ℝ) < N := by linarith only [hN_ge]
  have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith only [hN_ge]
  have hNp1_pos : (0 : ℝ) < (N : ℝ) + 1 := by linarith only [hN_ge]
  have hNm1_ge : (N : ℝ) / 2 ≤ (N : ℝ) - 1 := by linarith only [hN_ge]
  have h1 : ‖(2 * (d : ℂ) - Complex.I * Real.pi * (d : ℂ) * (1 + (d : ℂ)) / 2) /
      ((N : ℂ) - 1)‖ ≤ (4 + 2 * Real.pi) / N := by
    rw [norm_div,
      show ((N : ℂ) - 1) = (((N : ℝ) - 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hNm1_pos]
    have hnum : ‖2 * (d : ℂ) - Complex.I * Real.pi * (d : ℂ) * (1 + (d : ℂ)) / 2‖ ≤
        2 + Real.pi := by
      have h1a : ‖2 * (d : ℂ)‖ ≤ 2 := by
        rw [norm_mul, Complex.norm_ofNat, Complex.norm_natCast]
        linarith only [hd_le]
      have h1b : ‖Complex.I * Real.pi * (d : ℂ) * (1 + (d : ℂ)) / 2‖ ≤ Real.pi := by
        rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_natCast,
          Complex.norm_ofNat]
        have h1d : ‖1 + (d : ℂ)‖ ≤ 2 := by
          have := norm_add_le (1 : ℂ) (d : ℂ)
          rw [norm_one, Complex.norm_natCast] at this
          linarith only [this, hd_le]
        have hcalc : Real.pi * (d : ℝ) * ‖1 + (d : ℂ)‖ / 2 ≤ Real.pi * 1 * 2 / 2 := by gcongr
        linarith only [hcalc]
      linarith only [norm_sub_le (2 * (d : ℂ))
        (Complex.I * Real.pi * (d : ℂ) * (1 + (d : ℂ)) / 2), h1a, h1b]
    exact (div_le_div₀ (by positivity) hnum (by positivity) hNm1_ge).trans_eq (by ring)
  have h2 : ‖(Complex.I * Real.pi * (d : ℂ) / 2) / ((N : ℂ) + 1)‖ ≤ Real.pi / N := by
    rw [norm_div,
      show ((N : ℂ) + 1) = (((N : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hNp1_pos]
    have hnum : ‖Complex.I * Real.pi * (d : ℂ) / 2‖ ≤ Real.pi := by
      rw [norm_div, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_natCast, Complex.norm_ofNat]
      linarith only [mul_le_of_le_one_right Real.pi_pos.le hd_le, Real.pi_pos]
    exact div_le_div₀ (by positivity) hnum hNpos (by linarith only [hN_ge])
  have h3 : ‖(Real.pi ^ 2 * (d : ℂ) ^ 2 / 2) / (((N : ℂ) - 1) * ((N : ℂ) + 1))‖ ≤
      Real.pi ^ 2 / N := by
    rw [norm_div, norm_mul,
      show ((N : ℂ) - 1) = (((N : ℝ) - 1 : ℝ) : ℂ) by push_cast; rfl,
      show ((N : ℂ) + 1) = (((N : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hNm1_pos,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hNp1_pos]
    have hnum : ‖(Real.pi : ℂ) ^ 2 * (d : ℂ) ^ 2 / 2‖ ≤ Real.pi ^ 2 / 2 := by
      rw [norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos, Complex.norm_natCast, Complex.norm_ofNat]
      have hd2 : (d : ℝ) ^ 2 ≤ 1 := by
        have hd01 : d = 0 ∨ d = 1 := by omega
        rcases hd01 with h0 | h1
        · simp [h0]
        · simp [h1]
      exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_right (by positivity) hd2) zero_le_two
    have hden : (N : ℝ) / 2 ≤ ((N : ℝ) - 1) * ((N : ℝ) + 1) := by
      nlinarith only [hN_ge]
    exact (div_le_div₀ (by positivity) hnum (by positivity) hden).trans_eq (by ring)
  have h12 : ‖(2 * (d : ℂ) - Complex.I * Real.pi * (d : ℂ) * (1 + (d : ℂ)) / 2) /
      ((N : ℂ) - 1) + (Complex.I * Real.pi * (d : ℂ) / 2) / ((N : ℂ) + 1)‖ ≤
      (4 + 2 * Real.pi) / N + Real.pi / N :=
    (norm_add_le _ _).trans (add_le_add h1 h2)
  have h123 : ‖(2 * (d : ℂ) - Complex.I * Real.pi * (d : ℂ) * (1 + (d : ℂ)) / 2) /
      ((N : ℂ) - 1) + (Complex.I * Real.pi * (d : ℂ) / 2) / ((N : ℂ) + 1) -
      (Real.pi ^ 2 * (d : ℂ) ^ 2 / 2) / (((N : ℂ) - 1) * ((N : ℂ) + 1))‖ ≤
      (4 + 2 * Real.pi) / N + Real.pi / N + Real.pi ^ 2 / N :=
    (norm_sub_le _ _).trans (add_le_add h12 h3)
  have hpi2_nonneg : 0 ≤ Real.pi ^ 2 / N := by positivity
  have hring : (4 + 2 * Real.pi) / N + Real.pi / N + Real.pi ^ 2 / N + Real.pi ^ 2 / N =
      ((4 + 3 * Real.pi + Real.pi ^ 2) + Real.pi ^ 2) / N := by ring
  linarith only [h123, hpi2_nonneg, hring]

/-- Convergence `polyQ (thmCRho N) 0 N → -2 * I / π` as `N → ∞` (for both even and odd `N`). -/
theorem tendsto_polyQ_thmCRho :
    Tendsto (fun N ↦ polyQ (thmCRho N) 0 N) atTop (𝓝 (-(2 * Complex.I / Real.pi))) := by
  let M : ℝ := (2 + Real.pi) * Real.pi ^ 2 / 4 + 2 * Real.pi ^ 2 * 4 +
      (1 + Real.pi) * ((2 + Real.pi) * Real.pi ^ 2 / 8 + 2 * Real.pi ^ 2) +
      4 * Real.pi ^ 2 + (4 + 3 * Real.pi + Real.pi ^ 2) + Real.pi ^ 2
  have hM : 0 ≤ M := by positivity
  have hlim : Tendsto (fun N : ℕ ↦ M / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  rw [← tendsto_sub_nhds_zero_iff, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (by filter_upwards with N; exact norm_nonneg _) ?_ hlim
  have hpi2 : (2 : ℝ) ≤ Real.pi := by
    have h := Real.sin_le (by positivity : 0 ≤ Real.pi / 2)
    rw [Real.sin_pi_div_two] at h
    linarith
  filter_upwards [eventually_ge_atTop (Nat.ceil Real.pi + 5)] with N hN5
  rw [sub_zero, sub_neg_eq_add, polyQ_thmCRho_eq]
  have hpi_le_N : Real.pi + 5 ≤ (N : ℝ) := by
    have := Nat.le_ceil Real.pi
    have hN' : ((Nat.ceil Real.pi + 5 : ℕ) : ℝ) ≤ N := by exact_mod_cast hN5
    push_cast at hN'
    linarith
  have hN_ge : (5 : ℝ) ≤ N := by linarith [Real.pi_pos]
  have hNpos : (0 : ℝ) < N := by linarith
  have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hNp1_pos : (0 : ℝ) < (N : ℝ) + 1 := by linarith
  have hNm1_ge : (N : ℝ) / 2 ≤ (N : ℝ) - 1 := by linarith
  have hNm1_ge_pi : Real.pi ≤ (N : ℝ) - 1 := by linarith
  have hNm1c : ((N : ℂ) - 1) ≠ 0 := by exact_mod_cast hNm1_pos.ne'
  have hNp1c : ((N : ℂ) + 1) ≠ 0 := by exact_mod_cast hNp1_pos.ne'
  have hpic : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  let m : ℕ := N / 2
  let r : ℕ := N - N / 2
  let d : ℕ := 2 * (N / 2) + 1 - N
  have hd_le : (d : ℝ) ≤ 1 := by exact_mod_cast (by omega : d ≤ 1)
  have hd_norm : ‖(d : ℂ)‖ ≤ 1 := by simpa [Complex.norm_natCast] using hd_le
  set s := Complex.exp (2 * Real.pi * Complex.I / ((N : ℂ) - 1))
  set t := Complex.exp (2 * Real.pi * Complex.I / ((N : ℂ) + 1))
  set φs : ℝ := 2 * Real.pi / ((N : ℝ) - 1)
  set φt : ℝ := 2 * Real.pi / ((N : ℝ) + 1)
  have hφs0 : 0 < φs := div_pos (by positivity) hNm1_pos
  have hφspi : φs ≤ Real.pi := by
    rw [div_le_iff₀ hNm1_pos]; nlinarith [Real.pi_pos, hN_ge]
  have hφt0 : 0 < φt := div_pos (by positivity) hNp1_pos
  have hφtpi : φt ≤ Real.pi := by
    rw [div_le_iff₀ hNp1_pos]; nlinarith [Real.pi_pos, hN_ge]
  have hs_arg : Complex.I * (φs : ℂ) = 2 * Real.pi * Complex.I / ((N : ℂ) - 1) := by
    dsimp [φs]; push_cast; ring
  have ht_arg : Complex.I * (φt : ℂ) = 2 * Real.pi * Complex.I / ((N : ℂ) + 1) := by
    dsimp [φt]; push_cast; ring
  obtain ⟨hs_ne, hEs_bd⟩ := norm_inv_exp_I_sub_one_add_half_add_I_div_le hφs0 hφspi
  obtain ⟨ht_ne, hEt_bd⟩ := norm_inv_exp_I_sub_one_add_half_add_I_div_le hφt0 hφtpi
  rw [hs_arg] at hs_ne hEs_bd
  rw [ht_arg] at ht_ne hEt_bd
  let As : ℂ := -(1 / 2) - Complex.I * ((N : ℂ) - 1) / (2 * Real.pi)
  let At : ℂ := -(1 / 2) - Complex.I * ((N : ℂ) + 1) / (2 * Real.pi)
  let Es : ℂ := (s - 1)⁻¹ - As
  let Et : ℂ := (t - 1)⁻¹ - At
  have hEs_eq : Es = (s - 1)⁻¹ + 1 / 2 + Complex.I / φs := by
    dsimp [Es, As, φs]; push_cast; field_simp [hNm1c, hpic]; ring
  have hEt_eq : Et = (t - 1)⁻¹ + 1 / 2 + Complex.I / φt := by
    dsimp [Et, At, φt]; push_cast; field_simp [hNp1c, hpic]; ring
  have hEs_le : ‖Es‖ ≤ Real.pi ^ 2 / (4 * N) := by
    rw [hEs_eq]
    calc ‖(s - 1)⁻¹ + 1 / 2 + Complex.I / φs‖
      ≤ Real.pi / 16 * φs := hEs_bd
      _ = Real.pi ^ 2 / (8 * ((N : ℝ) - 1)) := by dsimp [φs]; field_simp; ring
      _ ≤ Real.pi ^ 2 / (8 * ((N : ℝ) / 2)) := by gcongr
      _ = Real.pi ^ 2 / (4 * N) := by ring
  have hEt_le : ‖Et‖ ≤ Real.pi ^ 2 / (8 * N) := by
    rw [hEt_eq]
    calc ‖(t - 1)⁻¹ + 1 / 2 + Complex.I / φt‖
      ≤ Real.pi / 16 * φt := hEt_bd
      _ = Real.pi ^ 2 / (8 * ((N : ℝ) + 1)) := by dsimp [φt]; field_simp; ring
      _ ≤ Real.pi ^ 2 / (8 * N) := by gcongr; linarith
  let S0 : ℂ := -1 - Real.pi * Complex.I * (d : ℂ) / ((N : ℂ) - 1)
  let Bs : ℂ := -2 - Real.pi * Complex.I * (d : ℂ) / ((N : ℂ) - 1)
  let Bt : ℂ := -2 + Real.pi * Complex.I * (d : ℂ) / ((N : ℂ) + 1)
  let Rs : ℂ := s ^ m - S0
  let Rt : ℂ := t ^ r - (-1 + Real.pi * Complex.I * (d : ℂ) / ((N : ℂ) + 1))
  have hxs_le : ‖Real.pi * Complex.I * (d : ℂ) / ((N : ℂ) - 1)‖ ≤ Real.pi / ((N : ℝ) - 1) := by
    rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, Complex.norm_natCast,
      show ((N : ℂ) - 1) = (((N : ℝ) - 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hNm1_pos]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right Real.pi_pos.le hd_le) hNm1_pos.le
  have hxt_pos_le : ‖Real.pi * Complex.I * (d : ℂ) / ((N : ℂ) + 1)‖ ≤
      Real.pi / ((N : ℝ) + 1) := by
    rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, Complex.norm_natCast,
      show ((N : ℂ) + 1) = (((N : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hNp1_pos]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right Real.pi_pos.le hd_le) hNp1_pos.le
  have hxt_le : ‖-(Real.pi * Complex.I * (d : ℂ) / ((N : ℂ) + 1))‖ ≤
      Real.pi / ((N : ℝ) + 1) := by
    rw [norm_neg]; exact hxt_pos_le
  have hRs_le : ‖Rs‖ ≤ 4 * Real.pi ^ 2 / (N : ℝ) ^ 2 := by
    have hle1 : ‖Real.pi * Complex.I * (d : ℂ) / ((N : ℂ) - 1)‖ ≤ 1 :=
      le_trans hxs_le (by rw [div_le_one hNm1_pos]; exact hNm1_ge_pi)
    have hsm : s ^ m = -Complex.exp (Real.pi * Complex.I * (d : ℂ) / ((N : ℂ) - 1)) :=
      thmCRho_half_pow_eq (by omega)
    have hbd : ‖Rs‖ ≤ ‖Real.pi * Complex.I * (d : ℂ) / ((N : ℂ) - 1)‖ ^ 2 := by
      simpa [Rs, S0, hsm] using norm_exp_half_error hle1
    calc ‖Rs‖ ≤ (Real.pi / ((N : ℝ) - 1)) ^ 2 :=
          le_trans hbd (pow_le_pow_left₀ (norm_nonneg _) hxs_le 2)
      _ ≤ (Real.pi / ((N : ℝ) / 2)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left Real.pi_pos.le
            (by positivity) hNm1_ge) 2
      _ = 4 * Real.pi ^ 2 / (N : ℝ) ^ 2 := by ring
  have hRt_le : ‖Rt‖ ≤ Real.pi ^ 2 / (N : ℝ) ^ 2 := by
    have hle1 : ‖-(Real.pi * Complex.I * (d : ℂ) / ((N : ℂ) + 1))‖ ≤ 1 :=
      le_trans hxt_le (by rw [div_le_one hNp1_pos]; linarith)
    have htr : t ^ r = -Complex.exp (-(Real.pi * Complex.I * (d : ℂ) / ((N : ℂ) + 1))) :=
      thmCRho_tail_pow_eq (by omega)
    have hbd : ‖Rt‖ ≤ ‖-(Real.pi * Complex.I * (d : ℂ) / ((N : ℂ) + 1))‖ ^ 2 := by
      have heq : Rt = (-Complex.exp (-(Real.pi * Complex.I * (d : ℂ) / ((N : ℂ) + 1)))) -
          (-1 - (-(Real.pi * Complex.I * (d : ℂ) / ((N : ℂ) + 1)))) := by
        dsimp [Rt]; rw [htr]; ring
      rw [heq]
      exact norm_exp_half_error hle1
    calc ‖Rt‖ ≤ (Real.pi / ((N : ℝ) + 1)) ^ 2 :=
          le_trans hbd (pow_le_pow_left₀ (norm_nonneg _) hxt_le 2)
      _ ≤ (Real.pi / N) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left Real.pi_pos.le hNpos
            (by linarith)) 2
      _ = Real.pi ^ 2 / (N : ℝ) ^ 2 := by ring
  have hT_s : unpertT s m = (Bs + Rs) * (As + Es) := by
    rw [unpertT_eq_div_of_ne_one hs_ne]
    have hs1 : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr hs_ne.symm
    have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs_ne
    have hsm1 : s ^ m - 1 = Bs + Rs := by dsimp [Bs, Rs, S0]; ring
    have hs_inv : (s - 1)⁻¹ = As + Es := by dsimp [Es]; ring
    rw [← hsm1, ← hs_inv]
    field_simp [hs1, hs1']; ring
  have hT_t : unpertT t r = (Bt + Rt) * (As + (At - As) + Et) := by
    rw [unpertT_eq_div_of_ne_one ht_ne]
    have ht1 : (1 : ℂ) - t ≠ 0 := sub_ne_zero.mpr ht_ne.symm
    have ht1' : t - 1 ≠ 0 := sub_ne_zero.mpr ht_ne
    have htr1 : t ^ r - 1 = Bt + Rt := by dsimp [Bt, Rt]; ring
    have ht_inv : (t - 1)⁻¹ = As + (At - As) + Et := by dsimp [Et]; ring
    rw [← htr1, ← ht_inv]
    field_simp [ht1, ht1']; ring
  have hT_t' : unpertT t r = (Bt + Rt) * (At + Et) := by
    simpa [add_sub_cancel] using hT_t
  have hsm_eq : s ^ m = S0 + Rs := by dsimp [Rs]; ring
  have hBs_le : ‖Bs‖ ≤ 2 + Real.pi := by
    have h1 : ‖(-2 : ℂ)‖ = 2 := by simp
    have h2 : Real.pi / ((N : ℝ) - 1) ≤ Real.pi :=
      div_le_self Real.pi_pos.le (by linarith only [hN_ge])
    have htri := norm_sub_le (-2 : ℂ) (Real.pi * Complex.I * (d : ℂ) / ((N : ℂ) - 1))
    dsimp [Bs]; linarith only [htri, h1, h2, hxs_le]
  have hBt_le : ‖Bt‖ ≤ 2 + Real.pi := by
    have h1 : ‖(-2 : ℂ)‖ = 2 := by simp
    have h2 : Real.pi / ((N : ℝ) + 1) ≤ Real.pi :=
      div_le_self Real.pi_pos.le (by linarith only [hN_ge])
    have htri := norm_add_le (-2 : ℂ) (Real.pi * Complex.I * (d : ℂ) / ((N : ℂ) + 1))
    dsimp [Bt]; linarith only [htri, h1, h2, hxt_pos_le]
  have hS0_le : ‖S0‖ ≤ 1 + Real.pi := by
    have h1 : ‖(-1 : ℂ)‖ = 1 := by simp
    have h2 : Real.pi / ((N : ℝ) - 1) ≤ Real.pi :=
      div_le_self Real.pi_pos.le (by linarith only [hN_ge])
    have htri := norm_sub_le (-1 : ℂ) (Real.pi * Complex.I * (d : ℂ) / ((N : ℂ) - 1))
    dsimp [S0]; linarith only [htri, h1, h2, hxs_le]
  have hAs_le : ‖As‖ ≤ N := by
    have h1 : ‖-(1 / 2 : ℂ)‖ = 1 / 2 := by simp
    have h2 : ‖Complex.I * ((N : ℂ) - 1) / (2 * Real.pi)‖ = ((N : ℝ) - 1) / (2 * Real.pi) := by
      rw [norm_div, norm_mul, Complex.norm_I, one_mul,
        show ((N : ℂ) - 1) = (((N : ℝ) - 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hNm1_pos,
        show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hdiv : ((N : ℝ) - 1) / (2 * Real.pi) ≤ (N : ℝ) / 2 := by
      rw [div_le_div_iff₀ (by positivity) zero_lt_two]
      nlinarith only [hpi2, hN_ge]
    have htri := norm_sub_le (-(1 / 2 : ℂ)) (Complex.I * ((N : ℂ) - 1) / (2 * Real.pi))
    dsimp [As]; linarith only [htri, h1, h2, hdiv, hN_ge]
  have hAt_le : ‖At‖ ≤ N := by
    have h1 : ‖-(1 / 2 : ℂ)‖ = 1 / 2 := by simp
    have h2 : ‖Complex.I * ((N : ℂ) + 1) / (2 * Real.pi)‖ = ((N : ℝ) + 1) / (2 * Real.pi) := by
      rw [norm_div, norm_mul, Complex.norm_I, one_mul,
        show ((N : ℂ) + 1) = (((N : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hNp1_pos,
        show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hdiv : ((N : ℝ) + 1) / (2 * Real.pi) ≤ (N : ℝ) / 2 := by
      rw [div_le_div_iff₀ (by positivity) zero_lt_two]
      nlinarith only [hpi2, hN_ge]
    have htri := norm_sub_le (-(1 / 2 : ℂ)) (Complex.I * ((N : ℂ) + 1) / (2 * Real.pi))
    dsimp [At]; linarith only [htri, h1, h2, hdiv, hN_ge]
  have hEs_1 : ‖Es‖ ≤ N := le_trans hEs_le (by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hpi_le_N, hN_ge, Real.pi_pos])
  have hEt_1 : ‖Et‖ ≤ N := le_trans hEt_le (by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hpi_le_N, hN_ge, Real.pi_pos])
  have hT_t_bd : ‖unpertT t r‖ ≤ N := by
    have ht_norm : ‖t‖ = 1 := by
      rw [show t = Complex.exp (((φt : ℝ) : ℂ) * Complex.I) by
        rw [mul_comm, ht_arg]]
      exact Complex.norm_exp_ofReal_mul_I φt
    have h1 := norm_unpertT_le_of_norm_eq_one ht_norm r
    have hrN : (r : ℝ) ≤ N := by exact_mod_cast (by omega : r ≤ N)
    exact h1.trans hrN
  have halg : Bs * As + S0 * (Bt * At) + 2 * Complex.I / Real.pi =
      (2 * (d : ℂ) - Complex.I * Real.pi * (d : ℂ) * (1 + (d : ℂ)) / 2) / ((N : ℂ) - 1) +
        (Complex.I * Real.pi * (d : ℂ) / 2) / ((N : ℂ) + 1) -
        (Real.pi ^ 2 * (d : ℂ) ^ 2 / 2) / (((N : ℂ) - 1) * ((N : ℂ) + 1)) := by
    dsimp [Bs, As, S0, Bt, At]
    field_simp [hNm1c, hNp1c, hpic]
    have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
    ring_nf
    simp only [Complex.I_sq, hI3]
    ring
  have halg_bd : ‖Bs * As + S0 * (Bt * At) + 2 * Complex.I / Real.pi‖ ≤
      ((4 + 3 * Real.pi + Real.pi ^ 2) + Real.pi ^ 2) / N := by
    rw [halg]
    exact thmC_halg_tail_bound hN_ge
  have hmain_id : unpertT s m + s ^ m * unpertT t r + 2 * Complex.I / Real.pi =
      (Bs * As + S0 * (Bt * At) + 2 * Complex.I / Real.pi) +
        (Bs * Es + Rs * (As + Es)) +
        S0 * (Bt * Et + Rt * (At + Et)) +
        Rs * unpertT t r := by
    rw [hT_s, hT_t', hsm_eq]; ring
  have hb1 : ‖Bs * Es + Rs * (As + Es)‖ ≤
      ((2 + Real.pi) * Real.pi ^ 2 / 4 + 2 * Real.pi ^ 2 * 4) / N := by
    have h1 : ‖Bs * Es‖ ≤ ((2 + Real.pi) * Real.pi ^ 2 / 4) / N := by
      rw [norm_mul]
      calc ‖Bs‖ * ‖Es‖ ≤ (2 + Real.pi) * (Real.pi ^ 2 / (4 * N)) :=
            mul_le_mul hBs_le hEs_le (norm_nonneg _) (by positivity)
        _ = ((2 + Real.pi) * Real.pi ^ 2 / 4) / N := by ring
    have h2 : ‖Rs * (As + Es)‖ ≤ (2 * Real.pi ^ 2 * 4) / N := by
      rw [norm_mul]
      have hAE : ‖As + Es‖ ≤ 2 * N := by linarith only [norm_add_le As Es, hAs_le, hEs_1]
      calc ‖Rs‖ * ‖As + Es‖ ≤ (4 * Real.pi ^ 2 / (N : ℝ) ^ 2) * (2 * N) :=
            mul_le_mul hRs_le hAE (norm_nonneg _) (by positivity)
        _ = (2 * Real.pi ^ 2 * 4) / N := by field_simp [hNpos.ne']
    calc ‖Bs * Es + Rs * (As + Es)‖
      ≤ ‖Bs * Es‖ + ‖Rs * (As + Es)‖ := norm_add_le _ _
      _ ≤ ((2 + Real.pi) * Real.pi ^ 2 / 4) / N + (2 * Real.pi ^ 2 * 4) / N := add_le_add h1 h2
      _ = ((2 + Real.pi) * Real.pi ^ 2 / 4 + 2 * Real.pi ^ 2 * 4) / N := by ring
  have hb2 : ‖S0 * (Bt * Et + Rt * (At + Et))‖ ≤
      ((1 + Real.pi) * ((2 + Real.pi) * Real.pi ^ 2 / 8 + 2 * Real.pi ^ 2)) / N := by
    have h1 : ‖Bt * Et‖ ≤ ((2 + Real.pi) * Real.pi ^ 2 / 8) / N := by
      rw [norm_mul]
      calc ‖Bt‖ * ‖Et‖ ≤ (2 + Real.pi) * (Real.pi ^ 2 / (8 * N)) :=
            mul_le_mul hBt_le hEt_le (norm_nonneg _) (by positivity)
        _ = ((2 + Real.pi) * Real.pi ^ 2 / 8) / N := by ring
    have h2 : ‖Rt * (At + Et)‖ ≤ (2 * Real.pi ^ 2) / N := by
      rw [norm_mul]
      have hAE : ‖At + Et‖ ≤ 2 * N := by linarith only [norm_add_le At Et, hAt_le, hEt_1]
      calc ‖Rt‖ * ‖At + Et‖ ≤ (Real.pi ^ 2 / (N : ℝ) ^ 2) * (2 * N) :=
            mul_le_mul hRt_le hAE (norm_nonneg _) (by positivity)
        _ = (2 * Real.pi ^ 2) / N := by field_simp [hNpos.ne']
    have hsum : ‖Bt * Et + Rt * (At + Et)‖ ≤
        ((2 + Real.pi) * Real.pi ^ 2 / 8 + 2 * Real.pi ^ 2) / N := by
      calc ‖Bt * Et + Rt * (At + Et)‖
        ≤ ‖Bt * Et‖ + ‖Rt * (At + Et)‖ := norm_add_le _ _
        _ ≤ ((2 + Real.pi) * Real.pi ^ 2 / 8) / N + (2 * Real.pi ^ 2) / N := add_le_add h1 h2
        _ = ((2 + Real.pi) * Real.pi ^ 2 / 8 + 2 * Real.pi ^ 2) / N := by ring
    rw [norm_mul]
    calc ‖S0‖ * ‖Bt * Et + Rt * (At + Et)‖
      ≤ (1 + Real.pi) * (((2 + Real.pi) * Real.pi ^ 2 / 8 + 2 * Real.pi ^ 2) / N) :=
          mul_le_mul hS0_le hsum (norm_nonneg _) (by positivity)
      _ = ((1 + Real.pi) * ((2 + Real.pi) * Real.pi ^ 2 / 8 + 2 * Real.pi ^ 2)) / N := by ring
  have hb3 : ‖Rs * unpertT t r‖ ≤ (4 * Real.pi ^ 2) / N := by
    rw [norm_mul]
    calc ‖Rs‖ * ‖unpertT t r‖ ≤ (4 * Real.pi ^ 2 / (N : ℝ) ^ 2) * N :=
          mul_le_mul hRs_le hT_t_bd (norm_nonneg _) (by positivity)
      _ = (4 * Real.pi ^ 2) / N := by field_simp [hNpos.ne']
  rw [hmain_id]
  have htri4 : ‖(Bs * As + S0 * (Bt * At) + 2 * Complex.I / Real.pi) +
        (Bs * Es + Rs * (As + Es)) +
        S0 * (Bt * Et + Rt * (At + Et)) +
        Rs * unpertT t r‖ ≤
      ‖Bs * As + S0 * (Bt * At) + 2 * Complex.I / Real.pi‖ +
        ‖Bs * Es + Rs * (As + Es)‖ +
        ‖S0 * (Bt * Et + Rt * (At + Et))‖ +
        ‖Rs * unpertT t r‖ :=
    (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
  calc ‖(Bs * As + S0 * (Bt * At) + 2 * Complex.I / Real.pi) +
        (Bs * Es + Rs * (As + Es)) +
        S0 * (Bt * Et + Rt * (At + Et)) +
        Rs * unpertT t r‖
    ≤ ((4 + 3 * Real.pi + Real.pi ^ 2) + Real.pi ^ 2) / N +
        ((2 + Real.pi) * Real.pi ^ 2 / 4 + 2 * Real.pi ^ 2 * 4) / N +
        ((1 + Real.pi) * ((2 + Real.pi) * Real.pi ^ 2 / 8 + 2 * Real.pi ^ 2)) / N +
        (4 * Real.pi ^ 2) / N :=
        htri4.trans (add_le_add (add_le_add (add_le_add halg_bd hb1) hb2) hb3)
    _ = M / N := by dsimp [M]; ring

/-- **Theorem C, Part (3) (`\label{part3:thmC}`, repaired)**: for every nonzero `z : ℂ`, the
purely multiplicative composition `f_N ∘ ⋯ ∘ f_1(z)` does not converge to `z` in `OnePoint ℂ`,
nor does its `OnePoint.affineChart` projection converge to `z` in `ℂ` (valid for all `N`, both
even and odd). -/
theorem thmC_part3 :
    ∀ z : ℂ, z ≠ 0 →
      ¬ Tendsto (fun N ↦ parabolicCompMap (thmCRho N) 0 (thmCRho_ne_zero N) N (z : OnePoint ℂ))
          atTop (𝓝 (z : OnePoint ℂ)) ∧
        ¬ Tendsto (fun N ↦ OnePoint.affineChart
            (parabolicCompMap (thmCRho N) 0 (thmCRho_ne_zero N) N (z : OnePoint ℂ)))
          atTop (𝓝 z) := by
  intro z hz
  let g : ℕ → GL (Fin 2) ℂ := fun N ↦ parabolicCompGL (thmCRho N) 0 (thmCRho_ne_zero N) N
  let L : ℂ := 2 * Complex.I / Real.pi
  have hL : L ≠ 0 := by
    simp [L, Real.pi_ne_zero, Complex.I_ne_zero]
  have h00 : Tendsto (fun N ↦ g N 0 0) atTop (𝓝 1) := by
    have heq : (fun N ↦ g N 0 0) = fun N ↦ ∏ k ∈ Finset.Icc 1 N, thmCRho N k := by
      funext N
      have h := onlyRho_composition (thmCRho N) (thmCRho_ne_zero N) N
      rw [h.2.2.1, h.2.1]
    rw [heq]
    exact tendsto_prod_thmCRho
  have h01 : ∀ N, g N 0 1 = 0 := fun N ↦
    (onlyRho_composition (thmCRho N) (thmCRho_ne_zero N) N).2.2.2.1
  have h10 : Tendsto (fun N ↦ g N 1 0) atTop (𝓝 L) := by
    have heq : (fun N ↦ g N 1 0) = fun N ↦ -polyQ (thmCRho N) 0 N := by
      funext N
      exact (onlyRho_composition (thmCRho N) (thmCRho_ne_zero N) N).2.2.2.2.1
    rw [heq]
    simpa [L] using tendsto_polyQ_thmCRho.neg
  have h11 : ∀ N, g N 1 1 = 1 := fun N ↦
    (onlyRho_composition (thmCRho N) (thmCRho_ne_zero N) N).2.2.2.2.2.1
  simpa [g, parabolicCompMap_def] using
    not_tendsto_pureMult_of_tendsto_ne_zero g hL h00 h01 h10 h11 hz

/-- **Counterexample at `z = 0` to the literal phrasing in Introduction `L194`**: because every
`f_k(z) = ρ_k z / (1 - z)` fixes `z = 0`, the composition `f_N ∘ ⋯ ∘ f_1(0)` equals `0` for
every `N : ℕ` and therefore converges to `0` (both in `OnePoint ℂ` and in `OnePoint.affineChart`),
contradicting the unconditional claim "for any `z`" at `L194`. -/
theorem thmC_at_zero_tendsto_zero :
    (∀ N : ℕ,
      parabolicCompMap (thmCRho N) 0 (thmCRho_ne_zero N) N ((0 : ℂ) : OnePoint ℂ) =
        ((0 : ℂ) : OnePoint ℂ)) ∧
    Tendsto (fun N ↦ parabolicCompMap (thmCRho N) 0 (thmCRho_ne_zero N) N ((0 : ℂ) : OnePoint ℂ))
      atTop (𝓝 ((0 : ℂ) : OnePoint ℂ)) ∧
    Tendsto (fun N ↦ OnePoint.affineChart
        (parabolicCompMap (thmCRho N) 0 (thmCRho_ne_zero N) N ((0 : ℂ) : OnePoint ℂ)))
      atTop (𝓝 (0 : ℂ)) := by
  have hfix : ∀ N : ℕ,
      parabolicCompMap (thmCRho N) 0 (thmCRho_ne_zero N) N ((0 : ℂ) : OnePoint ℂ) =
        ((0 : ℂ) : OnePoint ℂ) := by
    intro N
    have h := (onlyRho_composition (thmCRho N) (thmCRho_ne_zero N) N).2.2.2.2.2.2 0
    simpa using h
  refine ⟨hfix, ?_, ?_⟩
  · simp [hfix]
  · simp [hfix]

/-- **Theorem C (`\label{thm:C}`, Section 5)**: there exist sequences `ε, ρ : ℕ → ℕ → ℂ`
(with `ρ N k ≠ 0`) and Möbius conjugacies `P : ℕ → ℕ → GL (Fin 2) ℂ` such that
(1) each `P N k` conjugates `g_k(z) = z / (1 - z) + (ε N k)^2` to `f_k(z) = ρ N k * z / (1 - z)`;
(2) `g_N ∘ ⋯ ∘ g_1` converges uniformly on compact subsets of `ℂ` to `id`;
(3) `f_N ∘ ⋯ ∘ f_1(z)` does not converge to `z` for any `z ≠ 0`. -/
theorem thm_C :
    ∃ (ε ρ : ℕ → ℕ → ℂ) (hρ : ∀ N k, ρ N k ≠ 0) (P : ℕ → ℕ → GL (Fin 2) ℂ),
      (∀ N k (z : OnePoint ℂ),
        P N k • (parabolicPerturbGL 1 (ε N k) one_ne_zero • z) =
          parabolicPerturbGL (ρ N k) 0 (hρ N k) • (P N k • z)) ∧
      (∀ {K : Set ℂ}, IsCompact K →
        (∀ᶠ N in atTop, ∀ z ∈ K,
          parabolicCompMap (fun _ ↦ 1) (ε N) (fun _ ↦ one_ne_zero) N (z : OnePoint ℂ) ≠ ∞) ∧
        TendstoUniformlyOn
          (fun N (z : ℂ) ↦ OnePoint.affineChart
            (parabolicCompMap (fun _ ↦ 1) (ε N) (fun _ ↦ one_ne_zero) N (z : OnePoint ℂ)))
          id atTop K) ∧
      (∀ z : ℂ, z ≠ 0 →
        ¬ Tendsto (fun N ↦ parabolicCompMap (ρ N) 0 (hρ N) N (z : OnePoint ℂ))
            atTop (𝓝 (z : OnePoint ℂ)) ∧
          ¬ Tendsto (fun N ↦ OnePoint.affineChart
              (parabolicCompMap (ρ N) 0 (hρ N) N (z : OnePoint ℂ)))
            atTop (𝓝 z)) :=
  ⟨thmCEps, thmCRho, thmCRho_ne_zero, fun N k ↦ thmCConjGL (thmCTheta N k : ℂ),
    fun N k z ↦ (thmC_part1 N k).2.1 z, fun hK ↦ thmC_part2 hK, thmC_part3⟩

end Papers.arxiv_2601_16311

end

