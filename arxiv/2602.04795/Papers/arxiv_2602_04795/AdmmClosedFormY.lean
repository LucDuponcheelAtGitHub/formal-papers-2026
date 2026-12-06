module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Vu Thanh, Nicolas Gillis,
   "Maximum-Volume Nonnegative Matrix Factorization", arXiv:2602.04795 (v1),
   https://arxiv.org/abs/2602.04795. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2602_04795.AdgradAndTitan
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.Analysis.Matrix.LogDet
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Matrix.PosDef

/-!
# Closed-Form ADMM `Y`-Update and Dual Multiplier Update

Formalization under standard Lean axioms of the closed-form spectral proximal update for the
auxiliary symmetric matrix variable `Y` and the dual multiplier update in Section 3.2 of
Olivier Vu Thanh and Nicolas Gillis,
*Maximum-Volume Nonnegative Matrix Factorization* (`arXiv:2602.04795v1`).

## Main declarations

- **Strict global optimality predicates**: `IsStrictMinOn`, `IsStrictMinOn.isMinOn`,
  `IsStrictMinOn.eq_of_isMinOn`.
- **Spectral log-det proximal operator**: `phiGammaPlus`, `phiGammaPlus_pos`,
  `phiGammaPlus_sq_sub_mul`, `PhiGammaPlus`, `PhiGammaPlus_eq_of_isSymm`, `isSymm_PhiGammaPlus`,
  `posDef_PhiGammaPlus`, `PhiGammaPlus_mul_self_sub_mul`, `smul_inv_PhiGammaPlus`, and
  `isStrictMinOn_logDetProx_PhiGammaPlus`.
- **ADMM `Y` and `Λ` updates**: `admmYUpdate`, `admmYUpdate_isSymm`,
  `admmYUpdate_add_smul_one_posDef`, `isStrictMinOn_admmYSubproblem`, `isMinOn_admmYSubproblem`,
  `existsUnique_isMinOn_admmYSubproblem`, `admmLambdaUpdate`, and `admmLambdaUpdate_isSymm`.

## Source correspondence

- `MaxVol-NMF-arXiv.tex` (`arXiv:2602.04795v1`, Section 3.2):
  - Spectral log-det proximal operator and closed-form ADMM `Y`-update: `phiGammaPlus`,
    `PhiGammaPlus`, `posDef_PhiGammaPlus`, `PhiGammaPlus_mul_self_sub_mul`,
    `smul_inv_PhiGammaPlus`, `isStrictMinOn_logDetProx_PhiGammaPlus`, `admmYUpdate`,
    `isStrictMinOn_admmYSubproblem`, `isMinOn_admmYSubproblem`,
    `existsUnique_isMinOn_admmYSubproblem`.
  - Dual multiplier update: `admmLambdaUpdate`, `admmLambdaUpdate_isSymm`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_04795

open Filter Set Topology
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### 5. Closed-Form `Y`-Update and Dual Multiplier Update -/

section ClosedFormYUpdate

/-- Strict global minimum of `f` on `s` at `a`: `f a < f b` for every `b ∈ s` with `b ≠ a`. -/
def IsStrictMinOn {α β : Type*} [LT β] (f : α → β) (s : Set α) (a : α) : Prop :=
  ∀ b ∈ s, b ≠ a → f a < f b

/-- Definitional unfolding of `IsStrictMinOn`. -/
theorem isStrictMinOn_def {α β : Type*} [LT β] (f : α → β) (s : Set α) (a : α) :
    IsStrictMinOn f s a = (∀ b ∈ s, b ≠ a → f a < f b) :=
  rfl

@[simp, grind =]
theorem isStrictMinOn_iff {α β : Type*} [LT β] {f : α → β} {s : Set α} {a : α} :
    IsStrictMinOn f s a ↔ ∀ b ∈ s, b ≠ a → f a < f b :=
  Iff.rfl

/-- Every strict minimizer on `s` is a minimizer on `s`. -/
theorem IsStrictMinOn.isMinOn {α β : Type*} [Preorder β] {f : α → β} {s : Set α} {a : α}
    (h : IsStrictMinOn f s a) : IsMinOn f s a := fun b hb ↦ by
  rcases eq_or_ne b a with rfl | hne
  · exact le_rfl
  · exact (h b hb hne).le

/-- Uniqueness of minimizers at a strict minimizer on `s`. -/
theorem IsStrictMinOn.eq_of_isMinOn {α β : Type*} [Preorder β] {f : α → β} {s : Set α} {a b : α}
    (ha : IsStrictMinOn f s a) (hb : b ∈ s) (hmin : IsMinOn f s b) (ha_mem : a ∈ s) :
    b = a := by
  by_contra hne
  exact (ha b hb hne).not_ge (hmin ha_mem)

/-- Scalar proximal operator `Φ_γ^+(x) = (1 / 2) * (√(x² + 4γ) + x)` for `-γ log(·)`. -/
noncomputable def phiGammaPlus (gamma x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (Real.sqrt (x ^ 2 + 4 * gamma) + x)

/-- Definitional unfolding of `phiGammaPlus`. -/
theorem phiGammaPlus_def (gamma x : ℝ) :
    phiGammaPlus gamma x = (1 / 2 : ℝ) * (Real.sqrt (x ^ 2 + 4 * gamma) + x) :=
  rfl

/-- For `0 < gamma` and all `x : ℝ`, `0 < phiGammaPlus gamma x`. -/
theorem phiGammaPlus_pos {gamma : ℝ} (hgamma : 0 < gamma) (x : ℝ) :
    0 < phiGammaPlus gamma x := by
  rw [phiGammaPlus_def]
  have hlt : |x| < Real.sqrt (x ^ 2 + 4 * gamma) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg x) (by linarith)
  linarith [neg_le_abs x]

/-- Characteristic quadratic identity `Φ_γ^+(x)² - x Φ_γ^+(x) = γ` for `0 < gamma`. -/
theorem phiGammaPlus_sq_sub_mul {gamma : ℝ} (hgamma : 0 < gamma) (x : ℝ) :
    phiGammaPlus gamma x * phiGammaPlus gamma x - x * phiGammaPlus gamma x = gamma := by
  rw [phiGammaPlus_def]
  have hsq : Real.sqrt (x ^ 2 + 4 * gamma) ^ 2 = x ^ 2 + 4 * gamma :=
    Real.sq_sqrt (by positivity)
  linear_combination (1 / 4 : ℝ) * hsq

/-- Spectral matrix proximal operator `Φ_γ^+(A) = U diag(Φ_γ^+(d)) Uᵀ` for real symmetric `A`
via its orthogonal eigenvector basis `A.isHermitian.eigenvectorUnitary`. -/
noncomputable def PhiGammaPlus {r : ℕ} (gamma : ℝ)
    (A : Matrix (Fin r) (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ := by
  classical
  exact if hA : A.IsSymm then
    let hH := Matrix.isHermitian_iff_isSymm.mpr hA
    let U : Matrix (Fin r) (Fin r) ℝ := hH.eigenvectorUnitary
    U * Matrix.diagonal (fun i ↦ phiGammaPlus gamma (hH.eigenvalues i)) * Uᵀ
  else 0

/-- Definitional unfolding of `PhiGammaPlus`. -/
theorem PhiGammaPlus_def {r : ℕ} (gamma : ℝ) (A : Matrix (Fin r) (Fin r) ℝ) :
    PhiGammaPlus gamma A =
      by classical
         exact if hA : A.IsSymm then
           let hH := Matrix.isHermitian_iff_isSymm.mpr hA
           let U : Matrix (Fin r) (Fin r) ℝ := hH.eigenvectorUnitary
           U * Matrix.diagonal (fun i ↦ phiGammaPlus gamma (hH.eigenvalues i)) * Uᵀ
         else 0 :=
  rfl

/-- Explicit spectral decomposition formula for `PhiGammaPlus gamma A` when `A` is symmetric. -/
theorem PhiGammaPlus_eq_of_isSymm {r : ℕ} (gamma : ℝ)
    {A : Matrix (Fin r) (Fin r) ℝ} (hA : A.IsSymm) :
    let hH := Matrix.isHermitian_iff_isSymm.mpr hA
    let U : Matrix (Fin r) (Fin r) ℝ := hH.eigenvectorUnitary
    PhiGammaPlus gamma A =
      U * Matrix.diagonal (fun i ↦ phiGammaPlus gamma (hH.eigenvalues i)) * Uᵀ := by
  classical
  simp only [PhiGammaPlus_def, hA, ↓reduceDIte]

/-- `PhiGammaPlus gamma A` is symmetric for every `A`. -/
theorem isSymm_PhiGammaPlus {r : ℕ} (gamma : ℝ) (A : Matrix (Fin r) (Fin r) ℝ) :
    (PhiGammaPlus gamma A).IsSymm := by
  classical
  by_cases hA : A.IsSymm
  · rw [PhiGammaPlus_eq_of_isSymm gamma hA, Matrix.IsSymm, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]
  · rw [PhiGammaPlus_def]
    split_ifs
    exact Matrix.transpose_zero

/-- For `0 < gamma` and symmetric `A`, `PhiGammaPlus gamma A` is positive definite. -/
theorem posDef_PhiGammaPlus {r : ℕ} {gamma : ℝ} (hgamma : 0 < gamma)
    {A : Matrix (Fin r) (Fin r) ℝ} (hA : A.IsSymm) :
    (PhiGammaPlus gamma A).PosDef := by
  set hH := Matrix.isHermitian_iff_isSymm.mpr hA
  set U : Matrix (Fin r) (Fin r) ℝ := ↑hH.eigenvectorUnitary
  set D : Matrix (Fin r) (Fin r) ℝ :=
    Matrix.diagonal (fun i ↦ phiGammaPlus gamma (hH.eigenvalues i))
  have hD : D.PosDef := Matrix.PosDef.diagonal fun i ↦ phiGammaPlus_pos hgamma _
  have hUUT : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hUinj : Function.Injective (fun v : Fin r → ℝ ↦ v ᵥ* U) := by
    intro x y hxy
    have h := congrArg (· ᵥ* Uᵀ) hxy
    simpa [Matrix.vecMul_vecMul, hUUT] using h
  rw [PhiGammaPlus_eq_of_isSymm gamma hA]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hD.mul_mul_conjTranspose_same hUinj

/-- Characteristic matrix quadratic identity
`PhiGammaPlus gamma A * PhiGammaPlus gamma A - A * PhiGammaPlus gamma A = gamma • 1`
for `0 < gamma` and symmetric `A`. -/
theorem PhiGammaPlus_mul_self_sub_mul {r : ℕ} {gamma : ℝ} (hgamma : 0 < gamma)
    {A : Matrix (Fin r) (Fin r) ℝ} (hA : A.IsSymm) :
    PhiGammaPlus gamma A * PhiGammaPlus gamma A - A * PhiGammaPlus gamma A = gamma • 1 := by
  set hH := Matrix.isHermitian_iff_isSymm.mpr hA
  set U : Matrix (Fin r) (Fin r) ℝ := ↑hH.eigenvectorUnitary
  set D : Matrix (Fin r) (Fin r) ℝ :=
    Matrix.diagonal (fun i ↦ phiGammaPlus gamma (hH.eigenvalues i))
  set DA : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal hH.eigenvalues
  have hUTU : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hUUT : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hspec : A = U * DA * Uᵀ := by
    have hs := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    simpa [U, DA, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Function.comp_def] using hs
  rw [PhiGammaPlus_eq_of_isSymm gamma hA]
  have h1 : (U * D * Uᵀ) * (U * D * Uᵀ) = U * (D * D) * Uᵀ := by
    calc (U * D * Uᵀ) * (U * D * Uᵀ)
        = U * D * (Uᵀ * U) * D * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * (D * D) * Uᵀ := by rw [hUTU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have h2 : A * (U * D * Uᵀ) = U * (DA * D) * Uᵀ := by
    rw [hspec]
    calc (U * DA * Uᵀ) * (U * D * Uᵀ)
        = U * DA * (Uᵀ * U) * D * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * (DA * D) * Uᵀ := by rw [hUTU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hdiag : D * D - DA * D = gamma • (1 : Matrix (Fin r) (Fin r) ℝ) := by
    ext i j
    rcases eq_or_ne i j with rfl | hne
    · simp [D, DA, phiGammaPlus_sq_sub_mul hgamma]
    · simp [D, DA, hne]
  rw [h1, h2, ← Matrix.sub_mul, ← Matrix.mul_sub, hdiag, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, hUUT]

/-- Resolvent optimality identity `gamma • (PhiGammaPlus gamma A)⁻¹ = PhiGammaPlus gamma A - A`
for `0 < gamma` and symmetric `A`. -/
theorem smul_inv_PhiGammaPlus {r : ℕ} {gamma : ℝ} (hgamma : 0 < gamma)
    {A : Matrix (Fin r) (Fin r) ℝ} (hA : A.IsSymm) :
    gamma • (PhiGammaPlus gamma A)⁻¹ = PhiGammaPlus gamma A - A := by
  set Z : Matrix (Fin r) (Fin r) ℝ := PhiGammaPlus gamma A
  have hZ : Z.PosDef := posDef_PhiGammaPlus hgamma hA
  have hmul : Z * Z⁻¹ = 1 := Matrix.mul_nonsing_inv Z (isUnit_iff_ne_zero.mpr hZ.det_pos.ne')
  have hquad : (Z - A) * Z = gamma • 1 := by
    rw [Matrix.sub_mul]
    exact PhiGammaPlus_mul_self_sub_mul hgamma hA
  calc gamma • Z⁻¹
      = ((gamma • (1 : Matrix (Fin r) (Fin r) ℝ)) * Z⁻¹) := by
          rw [Matrix.smul_mul, Matrix.one_mul]
    _ = ((Z - A) * Z) * Z⁻¹ := by rw [hquad]
    _ = (Z - A) * (Z * Z⁻¹) := Matrix.mul_assoc _ _ _
    _ = Z - A := by rw [hmul, Matrix.mul_one]

/-- Strict global optimality of `PhiGammaPlus gamma A` on the positive-definite cone
`{Z | Z.PosDef}` for `-gamma * log det Z + (1 / 2) * ‖Z - A‖_F ^ 2`. -/
theorem isStrictMinOn_logDetProx_PhiGammaPlus {r : ℕ} {gamma : ℝ} (hgamma : 0 < gamma)
    {A : Matrix (Fin r) (Fin r) ℝ} (hA : A.IsSymm) :
    IsStrictMinOn (fun Z : Matrix (Fin r) (Fin r) ℝ ↦
        -gamma * Real.log Z.det + (1 / 2 : ℝ) * ‖Z - A‖ ^ 2)
      {Z : Matrix (Fin r) (Fin r) ℝ | Z.PosDef} (PhiGammaPlus gamma A) := by
  intro Z hZ hne
  set Zstar : Matrix (Fin r) (Fin r) ℝ := PhiGammaPlus gamma A
  have hZstar : Zstar.PosDef := posDef_PhiGammaPlus hgamma hA
  have hlog : Real.log Z.det < Real.log Zstar.det + (Zstar⁻¹ * (Z - Zstar)).trace :=
    Matrix.log_det_lt_add_trace_mul_sub hZstar hZ hne.symm
  have htr : gamma * (Zstar⁻¹ * (Z - Zstar)).trace = ⟪Zstar - A, Z - Zstar⟫_ℝ := by
    have hsym : (Zstar - A)ᵀ = Zstar - A := by
      rw [Matrix.transpose_sub, (isSymm_PhiGammaPlus gamma A).eq, hA.eq]
    rw [← smul_eq_mul, ← Matrix.trace_smul, ← Matrix.smul_mul,
      smul_inv_PhiGammaPlus hgamma hA, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, hsym]
  have hnorm : (1 / 2 : ℝ) * ‖Z - A‖ ^ 2 =
      (1 / 2 : ℝ) * ‖Zstar - A‖ ^ 2 + ⟪Zstar - A, Z - Zstar⟫_ℝ +
        (1 / 2 : ℝ) * ‖Z - Zstar‖ ^ 2 := by
    rw [show Z - A = (Zstar - A) + (Z - Zstar) by abel, norm_add_sq_real]
    ring
  have hpos : 0 < (1 / 2 : ℝ) * ‖Z - Zstar‖ ^ 2 :=
    mul_pos (by positivity) (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
  nlinarith

/-- Closed-form ADMM update `Y^{k+1} = Φ_{λ/ρ}^+(H Hᵀ + δ I - ρ⁻¹ Λ) - δ I`. -/
noncomputable def admmYUpdate {r n : ℕ} (lam delta rho : ℝ)
    (H : Matrix (Fin r) (Fin n) ℝ) (Lam : Matrix (Fin r) (Fin r) ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  PhiGammaPlus (lam / rho) (H * Hᵀ + delta • 1 - (1 / rho) • Lam) - delta • 1

/-- Definitional unfolding of `admmYUpdate`. -/
theorem admmYUpdate_def {r n : ℕ} (lam delta rho : ℝ)
    (H : Matrix (Fin r) (Fin n) ℝ) (Lam : Matrix (Fin r) (Fin r) ℝ) :
    admmYUpdate lam delta rho H Lam =
      PhiGammaPlus (lam / rho) (H * Hᵀ + delta • 1 - (1 / rho) • Lam) - delta • 1 :=
  rfl

/-- `admmYUpdate` produces a symmetric matrix. -/
theorem admmYUpdate_isSymm {r n : ℕ} (lam delta rho : ℝ)
    (H : Matrix (Fin r) (Fin n) ℝ) (Lam : Matrix (Fin r) (Fin r) ℝ) :
    (admmYUpdate lam delta rho H Lam).IsSymm := by
  rw [admmYUpdate_def, Matrix.IsSymm, Matrix.transpose_sub,
    (isSymm_PhiGammaPlus _ _).eq, Matrix.transpose_smul, Matrix.transpose_one]

/-- When `0 < lam`, `0 < rho`, and `Lam` is symmetric, `admmYUpdate lam delta rho H Lam + delta • 1`
is positive definite. -/
theorem admmYUpdate_add_smul_one_posDef {r n : ℕ} {lam rho : ℝ}
    (hlam : 0 < lam) (hrho : 0 < rho) (delta : ℝ)
    (H : Matrix (Fin r) (Fin n) ℝ) {Lam : Matrix (Fin r) (Fin r) ℝ} (hLam : Lam.IsSymm) :
    (admmYUpdate lam delta rho H Lam + delta • 1).PosDef := by
  have hA : (H * Hᵀ + delta • 1 - (1 / rho) • Lam).IsSymm := by
    simp only [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_smul, Matrix.transpose_one, hLam.eq]
  rw [admmYUpdate_def, sub_add_cancel]
  exact posDef_PhiGammaPlus (div_pos hlam hrho) hA

/-- Strict global optimality of `admmYUpdate` for the ADMM `Y`-subproblem over
`{Y | (Y + delta • 1).PosDef}`. -/
theorem isStrictMinOn_admmYSubproblem {m n r : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) {lam rho : ℝ} (hlam : 0 < lam) (hrho : 0 < rho)
    (delta : ℝ) (W : Matrix (Fin m) (Fin r) ℝ) (H : Matrix (Fin r) (Fin n) ℝ)
    {Lam : Matrix (Fin r) (Fin r) ℝ} (hLam : Lam.IsSymm) :
    IsStrictMinOn (fun Y ↦ admmLagrangian X lam delta rho W H Y Lam)
      {Y : Matrix (Fin r) (Fin r) ℝ | (Y + delta • 1).PosDef}
      (admmYUpdate lam delta rho H Lam) := by
  set A : Matrix (Fin r) (Fin r) ℝ := H * Hᵀ + delta • 1 - (1 / rho) • Lam
  have hA : A.IsSymm := by
    simp only [A, Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_smul, Matrix.transpose_one, hLam.eq]
  have hprox := isStrictMinOn_logDetProx_PhiGammaPlus (div_pos hlam hrho) hA
  have hid : ∀ Y : Matrix (Fin r) (Fin r) ℝ,
      admmLagrangian X lam delta rho W H Y Lam =
        (1 / 2 : ℝ) * ‖X - W * H‖ ^ 2 - (1 / (2 * rho)) * ‖Lam‖ ^ 2 +
          rho * (-(lam / rho) * Real.log (Y + delta • 1).det +
            (1 / 2 : ℝ) * ‖(Y + delta • 1) - A‖ ^ 2) := by
    intro Y
    have hsplit : (Y + delta • 1) - A = (Y - H * Hᵀ) + (1 / rho) • Lam := by
      simp only [A]
      abel
    have hn : ‖(Y - H * Hᵀ) + (1 / rho) • Lam‖ ^ 2 =
        ‖Y - H * Hᵀ‖ ^ 2 + 2 * ⟪Y - H * Hᵀ, (1 / rho) • Lam⟫_ℝ + ‖(1 / rho) • Lam‖ ^ 2 :=
      norm_add_sq_real _ _
    have hnsm : ‖(1 / rho) • Lam‖ ^ 2 = (1 / rho ^ 2) * ‖Lam‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    have hin : ⟪Y - H * Hᵀ, (1 / rho) • Lam⟫_ℝ = (1 / rho) * ⟪Y - H * Hᵀ, Lam⟫_ℝ := by
      simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [admmLagrangian_def, hsplit, hn, hin, hnsm]
    field_simp [hrho.ne']
    ring
  intro Y hY hne
  have hZne : Y + delta • 1 ≠ PhiGammaPlus (lam / rho) A := by
    intro heq
    apply hne
    rw [admmYUpdate_def, ← heq, add_sub_cancel_right]
  have hlt := hprox (Y + delta • 1) hY hZne
  dsimp only
  rw [hid (admmYUpdate lam delta rho H Lam), hid Y]
  simp only [admmYUpdate_def, sub_add_cancel]
  nlinarith

/-- Global minimality of `admmYUpdate` for the ADMM `Y`-subproblem over
`{Y | (Y + delta • 1).PosDef}`. -/
theorem isMinOn_admmYSubproblem {m n r : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) {lam rho : ℝ} (hlam : 0 < lam) (hrho : 0 < rho)
    (delta : ℝ) (W : Matrix (Fin m) (Fin r) ℝ) (H : Matrix (Fin r) (Fin n) ℝ)
    {Lam : Matrix (Fin r) (Fin r) ℝ} (hLam : Lam.IsSymm) :
    IsMinOn (fun Y ↦ admmLagrangian X lam delta rho W H Y Lam)
      {Y : Matrix (Fin r) (Fin r) ℝ | (Y + delta • 1).PosDef}
      (admmYUpdate lam delta rho H Lam) :=
  (isStrictMinOn_admmYSubproblem X hlam hrho delta W H hLam).isMinOn

/-- Existence and uniqueness of the global minimizer of the ADMM `Y`-subproblem over
`{Y | (Y + delta • 1).PosDef}`. -/
theorem existsUnique_isMinOn_admmYSubproblem {m n r : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) {lam rho : ℝ} (hlam : 0 < lam) (hrho : 0 < rho)
    (delta : ℝ) (W : Matrix (Fin m) (Fin r) ℝ) (H : Matrix (Fin r) (Fin n) ℝ)
    {Lam : Matrix (Fin r) (Fin r) ℝ} (hLam : Lam.IsSymm) :
    ∃! Y : Matrix (Fin r) (Fin r) ℝ,
      (Y + delta • 1).PosDef ∧
        IsMinOn (fun Y' ↦ admmLagrangian X lam delta rho W H Y' Lam)
          {Y' : Matrix (Fin r) (Fin r) ℝ | (Y' + delta • 1).PosDef} Y := by
  refine ⟨admmYUpdate lam delta rho H Lam,
    ⟨admmYUpdate_add_smul_one_posDef hlam hrho delta H hLam,
      isMinOn_admmYSubproblem X hlam hrho delta W H hLam⟩,
    fun Y ⟨hYpos, hYmin⟩ ↦ ?_⟩
  exact (isStrictMinOn_admmYSubproblem X hlam hrho delta W H hLam).eq_of_isMinOn
    hYpos hYmin (admmYUpdate_add_smul_one_posDef hlam hrho delta H hLam)

/-- ADMM dual multiplier update `Λ^{k+1} = Λ^k + ρ (Y^{k+1} - H^{k+1} {H^{k+1}}ᵀ)`. -/
def admmLambdaUpdate {r n : ℕ} (rho : ℝ)
    (H : Matrix (Fin r) (Fin n) ℝ) (Y Lam : Matrix (Fin r) (Fin r) ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  Lam + rho • (Y - H * Hᵀ)

/-- Definitional unfolding of `admmLambdaUpdate`. -/
theorem admmLambdaUpdate_def {r n : ℕ} (rho : ℝ)
    (H : Matrix (Fin r) (Fin n) ℝ) (Y Lam : Matrix (Fin r) (Fin r) ℝ) :
    admmLambdaUpdate rho H Y Lam = Lam + rho • (Y - H * Hᵀ) :=
  rfl

/-- `admmLambdaUpdate` preserves symmetry whenever `Y` and `Lam` are symmetric. -/
theorem admmLambdaUpdate_isSymm {r n : ℕ} (rho : ℝ)
    (H : Matrix (Fin r) (Fin n) ℝ) {Y Lam : Matrix (Fin r) (Fin r) ℝ}
    (hY : Y.IsSymm) (hLam : Lam.IsSymm) :
    (admmLambdaUpdate rho H Y Lam).IsSymm := by
  rw [admmLambdaUpdate_def, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose, hY.eq, hLam.eq]

end ClosedFormYUpdate

end Papers.arxiv_2602_04795
