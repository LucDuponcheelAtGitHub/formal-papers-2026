module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luigi Romano, Ole Morten Aamo, "The role of
   distributed friction dynamics on heave-induced motion of offshore drilling systems:
   modelling, analysis, and simulations", arXiv:2610.22189 (v3),
   https://arxiv.org/abs/2610.22189. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2610_22189.Characteristics

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.SpecialFunctions.Sqrt

/-!
# Friction Model Dissipation, Lyapunov Bounds, and Exponential Fading Memory

Formalization of Lemma 3.1 (, lines 623–664, Eqs. (41)–(45)) and
Appendix A.3.1 (, lines 1612–1689, Eqs. (119)–(130d)) of Luigi
Romano and Ole Morten Aamo, `arXiv:2610.22189v3`, together with the exponential fading-memory
ISS bound for `ε > 0`.
-/

public section
noncomputable section
namespace Papers.arxiv_2610_22189
open Set Real Matrix MeasureTheory
open scoped InnerProductSpace
namespace KelvinVoigtRheology

variable {n₁ n₂ : ℕ} (R : KelvinVoigtRheology n₁ n₂)

/-! ### 1. Symmetric positive-definite matrix `Q(z)` and Lyapunov storage functions -/

/-- Symmetric positive-definite dissipation matrix `Q(z)` of Lemma 3.1 (Eqs. (44a)–(44e),
lines 643–649). -/
@[expose] def QMatrix (z : ℝ) : Matrix (FrBDIdx n₁ n₂) (FrBDIdx n₁ n₂) ℝ :=
  Matrix.of fun r c ↦ match r, c with
    | .inl (), .inl () =>
        R.k₀ z + (∑ i : Fin n₁, R.k₀ z / R.c₁ i z) + (∑ j : Fin n₂, R.k₀ z / R.c₂ j z)
    | .inl (), .inr (.inl i) | .inr (.inl i), .inl () => -√(R.k₀ z / (R.c₁ i z * R.τ₁ i z))
    | .inl (), .inr (.inr j) | .inr (.inr j), .inl () => √(R.k₀ z / (R.c₂ j z * R.τ₂ j z))
    | .inr (.inl i), .inr (.inl i') => if i = i' then 1 / R.τ₁ i z else 0
    | .inr (.inr j), .inr (.inr j') => if j = j' then 1 / R.τ₂ j z else 0
    | _, _ => 0

theorem QMatrix_def (z : ℝ) : R.QMatrix z =
    Matrix.of fun r c ↦ match r, c with
      | .inl (), .inl () =>
          R.k₀ z + (∑ i : Fin n₁, R.k₀ z / R.c₁ i z) + (∑ j : Fin n₂, R.k₀ z / R.c₂ j z)
      | .inl (), .inr (.inl i) | .inr (.inl i), .inl () => -√(R.k₀ z / (R.c₁ i z * R.τ₁ i z))
      | .inl (), .inr (.inr j) | .inr (.inr j), .inl () => √(R.k₀ z / (R.c₂ j z * R.τ₂ j z))
      | .inr (.inl i), .inr (.inl i') => if i = i' then 1 / R.τ₁ i z else 0
      | .inr (.inr j), .inr (.inr j') => if j = j' then 1 / R.τ₂ j z else 0
      | _, _ => 0 := rfl

/-- `Q(z)` is real symmetric (`Q(z)ᵀ = Q(z)`). -/
theorem isSymm_QMatrix (z : ℝ) : (R.QMatrix z).IsSymm := by
  ext r c; rcases r with ⟨⟩ | i | j <;> rcases c with ⟨⟩ | i' | j' <;>
    simp only [transpose_apply, QMatrix, of_apply] <;> split_ifs <;> simp_all

/-- `Q(z)` is Hermitian as a real symmetric matrix. -/
theorem isHermitian_QMatrix (z : ℝ) : (R.QMatrix z).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (R.isSymm_QMatrix z)

/-- Lyapunov storage function `V(X, z)` (, Eq. (119), line 1620). -/
@[expose] def lyapunovV (X : FrBDIdx n₁ n₂ → ℝ) (z : ℝ) : ℝ :=
  1 / 2 * (X (.inl ()) ^ 2 / R.k₀ z +
    (∑ i : Fin n₁, R.c₁ i z / R.τ₁ i z * X (.inr (.inl i)) ^ 2) +
    (∑ j : Fin n₂, R.c₂ j z / R.τ₂ j z * X (.inr (.inr j)) ^ 2))

theorem lyapunovV_def (X : FrBDIdx n₁ n₂ → ℝ) (z : ℝ) : R.lyapunovV X z =
    1 / 2 * (X (.inl ()) ^ 2 / R.k₀ z +
      (∑ i : Fin n₁, R.c₁ i z / R.τ₁ i z * X (.inr (.inl i)) ^ 2) +
      (∑ j : Fin n₂, R.c₂ j z / R.τ₂ j z * X (.inr (.inr j)) ^ 2)) := rfl

/-- Square-root Lyapunov function `W(X, z) = √(V(X, z))` (Appendix A.3.1, line 1641). -/
@[expose] def lyapunovW (X : FrBDIdx n₁ n₂ → ℝ) (z : ℝ) : ℝ := √(R.lyapunovV X z)
/-- Weighted state coordinate `y(X, z)` satisfying `2 V(X, z) = y ⬝ᵥ y`. -/
@[expose] def normedStateY (X : FrBDIdx n₁ n₂ → ℝ) (z : ℝ) : FrBDIdx n₁ n₂ → ℝ
  | .inl () => X (.inl ()) / √(R.k₀ z)
  | .inr (.inl i) => √(R.c₁ i z / R.τ₁ i z) * X (.inr (.inl i))
  | .inr (.inr j) => √(R.c₂ j z / R.τ₂ j z) * X (.inr (.inr j))

theorem normedStateY_def (X : FrBDIdx n₁ n₂ → ℝ) (z : ℝ) : R.normedStateY X z = fun
    | .inl () => X (.inl ()) / √(R.k₀ z)
    | .inr (.inl i) => √(R.c₁ i z / R.τ₁ i z) * X (.inr (.inl i))
    | .inr (.inr j) => √(R.c₂ j z / R.τ₂ j z) * X (.inr (.inr j)) := by
  ext k; rcases k with ⟨⟩ | i | j <;> rfl

private theorem branch_nonneg (X : FrBDIdx n₁ n₂ → ℝ) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    (0 ≤ ∑ i : Fin n₁, R.c₁ i z / R.τ₁ i z * X (.inr (.inl i)) ^ 2) ∧
    (0 ≤ ∑ j : Fin n₂, R.c₂ j z / R.τ₂ j z * X (.inr (.inr j)) ^ 2) ∧
    (0 ≤ ∑ i : Fin n₁, R.c₁ i z * (-X (.inr (.inl i)) / R.τ₁ i z + X (.inl ()) / R.c₁ i z) ^ 2) ∧
    (0 ≤ ∑ j : Fin n₂, R.c₂ j z * (-X (.inr (.inr j)) / R.τ₂ j z - X (.inl ()) / R.c₂ j z) ^ 2) :=
  ⟨Finset.sum_nonneg fun i _ ↦ by have := R.hc₁_pos i z hz; have := R.hτ₁_pos i z hz; positivity,
   Finset.sum_nonneg fun j _ ↦ by have := R.hc₂_pos j z hz; have := R.hτ₂_pos j z hz; positivity,
   Finset.sum_nonneg fun i _ ↦ mul_nonneg (R.hc₁_pos i z hz).le (sq_nonneg _),
   Finset.sum_nonneg fun j _ ↦ mul_nonneg (R.hc₂_pos j z hz).le (sq_nonneg _)⟩

/-- Nonnegativity of `V(X, z)` for `z ∈ [0, 1]`. -/
theorem lyapunovV_nonneg (X : FrBDIdx n₁ n₂ → ℝ) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    0 ≤ R.lyapunovV X z := by
  obtain ⟨h1, h2, _, _⟩ := R.branch_nonneg X hz
  have := div_nonneg (sq_nonneg (X (.inl ()))) (R.hk₀_pos z hz).le; unfold lyapunovV; linarith
/-- Nonnegativity of `W(X, z) = √(V(X, z))`. -/
theorem lyapunovW_nonneg (X : FrBDIdx n₁ n₂ → ℝ) (z : ℝ) : 0 ≤ R.lyapunovW X z := sqrt_nonneg _
/-- Squared identity `W(X, z)^2 = V(X, z)` for `z ∈ [0, 1]`. -/
theorem lyapunovW_sq (X : FrBDIdx n₁ n₂ → ℝ) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    R.lyapunovW X z ^ 2 = R.lyapunovV X z := sq_sqrt (R.lyapunovV_nonneg X hz)
/-- Pointwise friction-force bound `|f| ≤ √(2 k̄_0(z)) W(X, z)` for `z ∈ [0, 1]`. -/
theorem abs_friction_le_sqrt_two_k0_mul_lyapunovW (X : FrBDIdx n₁ n₂ → ℝ) {z : ℝ}
    (hz : z ∈ Icc (0 : ℝ) 1) : |X (.inl ())| ≤ √(2 * R.k₀ z) * R.lyapunovW X z := by
  have hk₀ := R.hk₀_pos z hz; obtain ⟨h1, h2, _, _⟩ := R.branch_nonneg X hz
  rw [← sq_le_sq₀ (abs_nonneg _) (mul_nonneg (sqrt_nonneg _) (R.lyapunovW_nonneg X z)),
    sq_abs, mul_pow, sq_sqrt (by linarith), R.lyapunovW_sq X hz, lyapunovV]
  have : X (.inl ()) ^ 2 = 2 * R.k₀ z * (1 / 2 * (X (.inl ()) ^ 2 / R.k₀ z)) := by
    field_simp [hk₀.ne']
  nlinarith

/-- Exact weighted-norm identity `2 V(X, z) = y(X, z) ⬝ᵥ y(X, z)` for `z ∈ [0, 1]`. -/
theorem two_mul_lyapunovV_eq_dotProduct (X : FrBDIdx n₁ n₂ → ℝ) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    2 * R.lyapunovV X z = dotProduct (R.normedStateY X z) (R.normedStateY X z) := by
  rw [dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sum_type, lyapunovV]
  simp only [← sq, normedStateY, div_pow, mul_pow, sq_sqrt (R.hk₀_pos z hz).le]
  have sc {m : ℕ} {c τ x : Fin m → ℝ} (hc : ∀ i, 0 < c i) (hτ : ∀ i, 0 < τ i) :
      (∑ i, √(c i / τ i) ^ 2 * x i ^ 2) = ∑ i, c i / τ i * x i ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [sq_sqrt (div_nonneg (hc i).le (hτ i).le)]
  rw [sc (R.hc₁_pos · z hz) (R.hτ₁_pos · z hz), sc (R.hc₂_pos · z hz) (R.hτ₂_pos · z hz)]; ring

/-- Exact quadratic-form identity relating `yᵀ Q(z) y` to the dissipation rate (lines 1624–1634). -/
theorem dotProduct_QMatrix_normedStateY (X : FrBDIdx n₁ n₂ → ℝ) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    dotProduct (R.normedStateY X z) (R.QMatrix z *ᵥ R.normedStateY X z) = X (.inl ()) ^ 2 +
      (∑ i : Fin n₁, R.c₁ i z * (-X (.inr (.inl i)) / R.τ₁ i z + X (.inl ()) / R.c₁ i z) ^ 2) +
      (∑ j : Fin n₂, R.c₂ j z * (-X (.inr (.inr j)) / R.τ₂ j z - X (.inl ()) / R.c₂ j z) ^ 2) := by
  have hk₀ := R.hk₀_pos z hz; set f := X (.inl ()); set y0 := f / √(R.k₀ z)
  have bsum {m : ℕ} {c τ x : Fin m → ℝ} {s : ℝ} (hc : ∀ i, 0 < c i) (hτ : ∀ i, 0 < τ i)
      (hs : s = 1 ∨ s = -1) : (∑ i : Fin m, (y0 * (R.k₀ z / c i * y0) +
        y0 * (s * √(R.k₀ z / (c i * τ i)) * (√(c i / τ i) * x i)) +
        ((√(c i / τ i) * x i) * (s * √(R.k₀ z / (c i * τ i)) * y0) +
          (√(c i / τ i) * x i) * (1 / τ i * (√(c i / τ i) * x i))))) =
      ∑ i : Fin m, c i * (-x i / τ i - s * (f / c i)) ^ 2 := Finset.sum_congr rfl fun i _ ↦ by
    have hci := hc i; have hτi := hτ i
    have hcr : √(R.k₀ z / (c i * τ i)) * (y0 * (√(c i / τ i) * x i)) = f * x i / τ i := by
      rw [show √(R.k₀ z / (c i * τ i)) * (y0 * (√(c i / τ i) * x i)) =
          (√(R.k₀ z / (c i * τ i)) * √(c i / τ i) / √(R.k₀ z)) * (f * x i) by dsimp [y0]; ring,
        ← sqrt_mul (by positivity), ← sqrt_div (by positivity),
        show R.k₀ z / (c i * τ i) * (c i / τ i) / R.k₀ z = (1 / τ i) ^ 2 by
          field_simp [hk₀.ne', hci.ne', hτi.ne'], sqrt_sq (by positivity)]; ring
    rw [show y0 * (R.k₀ z / c i * y0) + y0 * (s * √(R.k₀ z / (c i * τ i)) * (√(c i / τ i) * x i))
          + ((√(c i / τ i) * x i) * (s * √(R.k₀ z / (c i * τ i)) * y0) +
            (√(c i / τ i) * x i) * (1 / τ i * (√(c i / τ i) * x i))) = R.k₀ z / c i * y0 ^ 2 +
          2 * s * (√(R.k₀ z / (c i * τ i)) * (y0 * (√(c i / τ i) * x i))) +
          1 / τ i * (√(c i / τ i) * x i) ^ 2 by ring,
        div_pow, mul_pow, sq_sqrt hk₀.le, sq_sqrt (div_nonneg hci.le hτi.le), hcr]
    rcases hs with rfl | rfl <;> field_simp [hk₀.ne', hci.ne', hτi.ne'] <;> ring
  have h0 : y0 * (R.k₀ z * y0) = f ^ 2 := by
    rw [show y0 * (R.k₀ z * y0) = R.k₀ z * y0 ^ 2 by ring, div_pow, sq_sqrt hk₀.le]
    field_simp [hk₀.ne']
  have h1 := bsum (R.hc₁_pos · z hz) (R.hτ₁_pos · z hz) (x := fun i ↦ X (.inr (.inl i))) (.inr rfl)
  have h2 := bsum (R.hc₂_pos · z hz) (R.hτ₂_pos · z hz) (x := fun j ↦ X (.inr (.inr j))) (.inl rfl)
  simp only [neg_one_mul, sub_neg_eq_add, one_mul] at h1 h2
  rw [dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sum_type]
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, QMatrix, of_apply,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero,
    add_zero, zero_add, normedStateY, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
  rw [← h0, ← h1, ← h2]; simp only [Finset.sum_add_distrib]; ring

/-- `Q(z)` is strictly positive definite (`Q(z) ≻ 0`) for every `z ∈ [0, 1]` (Lemma 3.1). -/
theorem posDef_QMatrix {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) : (R.QMatrix z).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (R.isHermitian_QMatrix z) fun y hy ↦ ?_
  let X : FrBDIdx n₁ n₂ → ℝ := fun
    | .inl () => √(R.k₀ z) * y (.inl ())
    | .inr (.inl i) => y (.inr (.inl i)) / √(R.c₁ i z / R.τ₁ i z)
    | .inr (.inr j) => y (.inr (.inr j)) / √(R.c₂ j z / R.τ₂ j z)
  have hy_eq : R.normedStateY X z = y := by
    ext k; rcases k with ⟨⟩ | i | j
    · exact mul_div_cancel_left₀ _ (sqrt_pos.mpr (R.hk₀_pos z hz)).ne'
    · exact mul_div_cancel₀ _ (sqrt_pos.mpr (div_pos (R.hc₁_pos i z hz) (R.hτ₁_pos i z hz))).ne'
    · exact mul_div_cancel₀ _ (sqrt_pos.mpr (div_pos (R.hc₂_pos j z hz) (R.hτ₂_pos j z hz))).ne'
  change 0 < dotProduct y (R.QMatrix z *ᵥ y); rw [← hy_eq, R.dotProduct_QMatrix_normedStateY X hz]
  obtain ⟨_, _, h1, h2⟩ := R.branch_nonneg X hz
  refine lt_of_le_of_ne (by linarith [sq_nonneg (X (.inl ()))]) fun hzero ↦ hy ?_
  have hf0 : X (.inl ()) = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (X (.inl ()))])
  simp only [hf0, zero_div, add_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow] at hzero h1 h2
  have bz {m : ℕ} {c τ x : Fin m → ℝ} (hc : ∀ i, 0 < c i) (hτ : ∀ i, 0 < τ i)
      (hS : (∑ i : Fin m, c i * (-x i / τ i) ^ 2) = 0) (i : Fin m) : x i = 0 :=
    neg_eq_zero.mp ((div_eq_zero_iff.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_nonneg (hc j).le (sq_nonneg _)).mp hS i
        (Finset.mem_univ i))).resolve_left (hc i).ne'))).resolve_right (hτ i).ne')
  rw [← hy_eq]; ext k; rcases k with ⟨⟩ | i | j <;> simp [normedStateY, hf0,
    bz (R.hc₁_pos · z hz) (R.hτ₁_pos · z hz) (le_antisymm (by linarith) h1),
    bz (R.hc₂_pos · z hz) (R.hτ₂_pos · z hz) (le_antisymm (by linarith) h2)]

/-! ### 2. Minimum eigenvalue, spectral dissipation rate `q_f(z)`, and continuity on `[0, 1]` -/

/-- Smallest eigenvalue `λ_{min}(Q(z))` of `Q(z)`. -/
@[expose] def minEigenvalueQ (z : ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (R.isHermitian_QMatrix z).eigenvalues

theorem minEigenvalueQ_def (z : ℝ) : R.minEigenvalueQ z =
    Finset.univ.inf' Finset.univ_nonempty (R.isHermitian_QMatrix z).eigenvalues := rfl

/-- Spectral dissipation rate `q_f(z) = 2 λ_{min}(Q(z))` (Lemma 3.1, line 640). -/
@[expose] def qfRate (z : ℝ) : ℝ := 2 * R.minEigenvalueQ z

theorem qfRate_def (z : ℝ) : R.qfRate z = 2 * R.minEigenvalueQ z := rfl

private theorem minEigenvalueQ_eq_last (z : ℝ) :
    R.minEigenvalueQ z = (R.isHermitian_QMatrix z).eigenvalues₀
      ⟨Fintype.card (FrBDIdx n₁ n₂) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  set hQ := R.isHermitian_QMatrix z
  set e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (FrBDIdx n₁ n₂)))
  refine le_antisymm ?_ (Finset.le_inf' Finset.univ_nonempty hQ.eigenvalues fun k _ ↦ by
    rw [← Equiv.apply_symm_apply e k, hQ.eigenvalues_apply_equivOfCardEq]
    exact hQ.eigenvalues₀_antitone (by rw [Fin.le_def]; dsimp; omega))
  have h := Finset.inf'_le hQ.eigenvalues
    (Finset.mem_univ (e ⟨Fintype.card _ - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩))
  rwa [hQ.eigenvalues_apply_equivOfCardEq] at h

/-- Strict positivity `q_f(z) > 0` for all `z ∈ [0, 1]` (Lemma 3.1, line 640). -/
theorem qfRate_pos {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) : 0 < R.qfRate z := by
  have := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦
    (R.posDef_QMatrix hz).eigenvalues_pos k
  unfold qfRate minEigenvalueQ; linarith

/-- Rayleigh-quotient lower bound `q_f(z) V(X, z) ≤ y(X, z)ᵀ Q(z) y(X, z)` for `z ∈ [0, 1]`. -/
theorem qfRate_mul_lyapunovV_le (X : FrBDIdx n₁ n₂ → ℝ) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    R.qfRate z * R.lyapunovV X z ≤
      dotProduct (R.normedStateY X z) (R.QMatrix z *ᵥ R.normedStateY X z) := by
  set hQ := R.isHermitian_QMatrix z; set y := R.normedStateY X z
  set x : EuclideanSpace ℝ (FrBDIdx n₁ n₂) := WithLp.toLp 2 y
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hQ
  set b := hT.eigenvectorBasis finrank_euclideanSpace
  have hquad := hT.re_inner_apply_self_eq_sum_eigenvalues_mul_sq finrank_euclideanSpace x
  rw [show RCLike.re ⟪(R.QMatrix z).toEuclideanLin x, x⟫_ℝ = dotProduct y (R.QMatrix z *ᵥ y) by
    rw [RCLike.re_to_real, real_inner_comm]
    simpa [x] using Matrix.inner_toEuclideanCLM (R.QMatrix z) x x] at hquad
  have hnorm : dotProduct y y = ∑ i : Fin (Fintype.card (FrBDIdx n₁ n₂)), ‖b.repr x i‖ ^ 2 := by
    rw [show dotProduct y y = ‖x‖ ^ 2 by
      rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun i _ ↦ by simp [x, sq]]
    simpa only [b.repr_apply_apply] using (b.sum_sq_norm_inner_right x).symm
  rw [show R.qfRate z * R.lyapunovV X z = R.minEigenvalueQ z * dotProduct y y by
    rw [← R.two_mul_lyapunovV_eq_dotProduct X hz, qfRate]; ring, hnorm, Finset.mul_sum, hquad]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (by
    rw [R.minEigenvalueQ_eq_last z]
    exact hQ.eigenvalues₀_antitone (by rw [Fin.le_def]; dsimp; omega)) (sq_nonneg _)

/-- Continuity of `q_f(z) = 2 λ_{min}(Q(z))` on `[0, 1]` via Weyl's perturbation bound. -/
theorem continuousOn_qfRate : ContinuousOn R.qfRate (Icc 0 1) := by
  have hQ_cont : ∀ r c : FrBDIdx n₁ n₂, ContinuousOn (fun z ↦ R.QMatrix z r c) (Icc 0 1) := by
    have h1 (i) := (R.hk₀_cont.div ((R.hc₁_cont i).mul (R.hτ₁_cont i)) fun z hz ↦
      (mul_pos (R.hc₁_pos i z hz) (R.hτ₁_pos i z hz)).ne').sqrt.neg
    have h2 (j) := (R.hk₀_cont.div ((R.hc₂_cont j).mul (R.hτ₂_cont j)) fun z hz ↦
      (mul_pos (R.hc₂_pos j z hz) (R.hτ₂_pos j z hz)).ne').sqrt
    intro r c; rcases r with ⟨⟩ | i | j <;> rcases c with ⟨⟩ | i' | j' <;>
      simp only [QMatrix, of_apply] <;> first
      | exact continuousOn_const | exact h1 _ | exact h2 _
      | (split_ifs; exact continuousOn_const.div (R.hτ₁_cont i) fun z hz ↦ (R.hτ₁_pos i z hz).ne';
          exact continuousOn_const)
      | (split_ifs; exact continuousOn_const.div (R.hτ₂_cont j) fun z hz ↦ (R.hτ₂_pos j z hz).ne';
          exact continuousOn_const)
      | exact (R.hk₀_cont.add (continuousOn_finsetSum _ fun i _ ↦ R.hk₀_cont.div (R.hc₁_cont i)
          fun z hz ↦ (R.hc₁_pos i z hz).ne')).add (continuousOn_finsetSum _ fun j _ ↦
          R.hk₀_cont.div (R.hc₂_cont j) fun z hz ↦ (R.hc₂_pos j z hz).ne')
  refine continuousOn_const.mul fun z₀ hz₀ ↦ Metric.continuousWithinAt_iff.mpr fun ε hε ↦ ?_
  have hcard : (0 : ℝ) < (Fintype.card (FrBDIdx n₁ n₂) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  set η : ℝ := ε / (2 * (Fintype.card (FrBDIdx n₁ n₂) : ℝ))
  choose δ hδ_pos hδ_b using fun p : FrBDIdx n₁ n₂ × FrBDIdx n₁ n₂ ↦
    Metric.continuousWithinAt_iff.mp (hQ_cont p.1 p.2 z₀ hz₀) η (by positivity)
  refine ⟨Finset.univ.inf' Finset.univ_nonempty δ,
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun p _ ↦ hδ_pos p, fun z hz hdist ↦ ?_⟩
  have hweyl := (R.isHermitian_QMatrix z).abs_eigenvalues₀_sub_le_of_entry_le
    (R.isHermitian_QMatrix z₀) (fun i j ↦ by simpa only [Real.dist_eq, Real.norm_eq_abs] using
      (hδ_b (i, j) hz (lt_of_lt_of_le hdist (Finset.inf'_le δ (Finset.mem_univ (i, j))))).le)
    ⟨Fintype.card (FrBDIdx n₁ n₂) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  rw [Real.dist_eq, R.minEigenvalueQ_eq_last z, R.minEigenvalueQ_eq_last z₀]
  have : (Fintype.card (FrBDIdx n₁ n₂) : ℝ) * η = ε / 2 := by dsimp [η]; field_simp [hcard.ne']
  linarith

/-! ### 3. Time-derivative dissipation inequality and singularity-free comparison bound -/

/-- Exact Lyapunov dissipation balance `dV(X, v, z)` along the fibre ODE (Appendix A.3.1). -/
@[expose] def lyapunovVDeriv (X : FrBDIdx n₁ n₂ → ℝ) (v z : ℝ) : ℝ :=
  -X (.inl ()) * v - R.gRate v z * X (.inl ()) ^ 2 -
    (∑ i : Fin n₁, R.c₁ i z * (-X (.inr (.inl i)) / R.τ₁ i z + X (.inl ()) / R.c₁ i z) ^ 2) -
    (∑ j : Fin n₂, R.c₂ j z * (-X (.inr (.inr j)) / R.τ₂ j z - X (.inl ()) / R.c₂ j z) ^ 2)

private theorem odeRHS_inl (X : FrBDIdx n₁ n₂ → ℝ) (v z : ℝ) : R.odeRHS X v z (.inl ()) =
    -R.k₀ z * R.gRate v z * X (.inl ()) - R.k₀ z * v -
      R.k₀ z * (∑ i : Fin n₁, (-X (.inr (.inl i)) / R.τ₁ i z + X (.inl ()) / R.c₁ i z)) +
      R.k₀ z * (∑ j : Fin n₂, (-X (.inr (.inr j)) / R.τ₂ j z - X (.inl ()) / R.c₂ j z)) := rfl
private theorem odeRHS_inr_inl (X : FrBDIdx n₁ n₂ → ℝ) (v z : ℝ) (i : Fin n₁) :
    R.odeRHS X v z (.inr (.inl i)) = -X (.inr (.inl i)) / R.τ₁ i z + X (.inl ()) / R.c₁ i z := rfl
private theorem odeRHS_inr_inr (X : FrBDIdx n₁ n₂ → ℝ) (v z : ℝ) (j : Fin n₂) :
    R.odeRHS X v z (.inr (.inr j)) = -X (.inr (.inr j)) / R.τ₂ j z - X (.inl ()) / R.c₂ j z := rfl
private theorem gRate_eq (v z : ℝ) : R.gRate v z = regAbs R.ε v / R.μ v z := rfl

/-- Along any differentiable fibre ODE trajectory, the time derivative of `V(X(z, t), z)` equals
the exact dissipative balance `lyapunovVDeriv (X t) (v t) z`. -/
theorem hasDerivWithinAt_lyapunovV (X : ℝ → FrBDIdx n₁ n₂ → ℝ) (v : ℝ → ℝ) {z T t : ℝ}
    (hz : z ∈ Icc (0 : ℝ) 1) (hode : ∀ k : FrBDIdx n₁ n₂,
      HasDerivWithinAt (fun s ↦ X s k) (R.odeRHS (X t) (v t) z k) (Icc 0 T) t) :
    HasDerivWithinAt (fun s ↦ R.lyapunovV (X s) z) (R.lyapunovVDeriv (X t) (v t) z)
      (Icc 0 T) t := by
  have hd (k) : HasDerivWithinAt (fun s ↦ X s k ^ 2)
      (2 * X t k * R.odeRHS (X t) (v t) z k) (Icc 0 T) t :=
    ((hode k).pow 2).congr_deriv (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one])
  refine (((((hd (.inl ())).div_const (R.k₀ z)).add (HasDerivWithinAt.fun_sum fun i _ ↦
    (hd (.inr (.inl i))).const_mul _)).add (HasDerivWithinAt.fun_sum fun j _ ↦
    (hd (.inr (.inr j))).const_mul _)).const_mul (1 / 2 : ℝ)).congr_deriv ?_
  have hk₀ := R.hk₀_pos z hz; set f := X t (.inl ())
  simp only [R.odeRHS_inl, R.odeRHS_inr_inl, R.odeRHS_inr_inr, lyapunovVDeriv]
  have hb {m : ℕ} {c τ x : Fin m → ℝ} {s : ℝ} (hc : ∀ i, 0 < c i) (hτ : ∀ i, 0 < τ i)
      (hs : s = 1 ∨ s = -1) :
      (∑ i : Fin m, c i / τ i * (2 * x i * (-x i / τ i - s * (f / c i)))) +
        s * (2 * f * ∑ i : Fin m, (-x i / τ i - s * (f / c i))) =
        -(2 * ∑ i : Fin m, c i * (-x i / τ i - s * (f / c i)) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rcases hs with rfl | rfl <;> field_simp [(hc i).ne', (hτ i).ne'] <;> ring
  have h1 := hb (R.hc₁_pos · z hz) (R.hτ₁_pos · z hz) (x := fun i ↦ X t (.inr (.inl i))) (.inr rfl)
  have h2 := hb (R.hc₂_pos · z hz) (R.hτ₂_pos · z hz) (x := fun j ↦ X t (.inr (.inr j))) (.inl rfl)
  simp only [neg_one_mul, sub_neg_eq_add, one_mul] at h1 h2
  have h0 : 2 * f * (-R.k₀ z * R.gRate (v t) z * f - R.k₀ z * v t -
      R.k₀ z * (∑ i : Fin n₁, (-X t (.inr (.inl i)) / R.τ₁ i z + f / R.c₁ i z)) +
      R.k₀ z * (∑ j : Fin n₂, (-X t (.inr (.inr j)) / R.τ₂ j z - f / R.c₂ j z))) / R.k₀ z =
      2 * (-R.gRate (v t) z * f ^ 2 - f * v t) -
        2 * f * (∑ i : Fin n₁, (-X t (.inr (.inl i)) / R.τ₁ i z + f / R.c₁ i z)) +
        2 * f * (∑ j : Fin n₂, (-X t (.inr (.inr j)) / R.τ₂ j z - f / R.c₂ j z)) := by
    field_simp [hk₀.ne']
  linarith

/-- Pointwise upper bound on `lyapunovVDeriv` (sharp `|v|` form refining line 1636,
Eq. (121)). -/
theorem deriv_lyapunovV_le_sharp (X : FrBDIdx n₁ n₂ → ℝ) (v : ℝ) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    R.lyapunovVDeriv X v z ≤ |v| * √(2 * R.k₀ z) * √(R.lyapunovV X z) -
      min (R.gRate v z) 1 * R.qfRate z * R.lyapunovV X z := by
  have hf := mul_le_mul_of_nonneg_left
    (R.abs_friction_le_sqrt_two_k0_mul_lyapunovW X hz) (abs_nonneg v)
  have hfv : -X (.inl ()) * v ≤ |v| * |X (.inl ())| := by
    simpa [abs_mul, abs_neg, mul_comm] using le_abs_self (-X (.inl ()) * v)
  obtain ⟨_, _, hbr1, hbr2⟩ := R.branch_nonneg X hz
  have h1 := mul_le_mul_of_nonneg_left (R.qfRate_mul_lyapunovV_le X hz)
    (le_min (R.gRate_nonneg v hz) zero_le_one)
  rw [R.dotProduct_QMatrix_normedStateY X hz] at h1
  have := mul_le_mul_of_nonneg_right (min_le_left (R.gRate v z) 1) (sq_nonneg (X (.inl ())))
  have := mul_le_mul_of_nonneg_right (min_le_right (R.gRate v z) 1) hbr1
  have := mul_le_mul_of_nonneg_right (min_le_right (R.gRate v z) 1) hbr2
  unfold lyapunovW at hf; unfold lyapunovVDeriv; linarith

/-- Dissipation inequality Eq. (121) (line 1636) of Appendix A.3.1:
`d/dt V(z, t) ≤ |v|_ε √(2 k̄_0(z)) √V - |v|_ε q_f(z) min(1/μ(v, z), 1/|v|_ε) V`. -/
theorem deriv_lyapunovV_le (X : FrBDIdx n₁ n₂ → ℝ) (v : ℝ) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    R.lyapunovVDeriv X v z ≤ regAbs R.ε v * √(2 * R.k₀ z) * √(R.lyapunovV X z) -
      regAbs R.ε v * R.qfRate z * min (1 / R.μ v z) (1 / regAbs R.ε v) * R.lyapunovV X z := by
  have h1 : 0 ≤ √(2 * R.k₀ z) * √(R.lyapunovV X z) := by positivity
  have hmin : regAbs R.ε v * min (1 / R.μ v z) (1 / regAbs R.ε v) ≤ min (R.gRate v z) 1 := by
    by_cases hv : regAbs R.ε v = 0
    · rw [hv, zero_mul]; exact le_min (R.gRate_nonneg v hz) zero_le_one
    · rw [mul_min_of_nonneg _ _ (regAbs_nonneg R.ε v),
        show regAbs R.ε v * (1 / R.μ v z) = R.gRate v z by rw [R.gRate_eq]; ring,
        show regAbs R.ε v * (1 / regAbs R.ε v) = 1 by field_simp [hv]]
  have := mul_le_mul_of_nonneg_right hmin
    (mul_nonneg (R.qfRate_pos hz).le (R.lyapunovV_nonneg X hz))
  nlinarith [R.deriv_lyapunovV_le_sharp X v hz, abs_le_regAbs R.hε_nonneg v]

/-- Every generalised solution (`IsGeneralisedSolutionOn`) with `F = frbdRiemannSource R`
differentiates classically along every fibre `z ∈ [0, 1]` on `[0, T]` with velocity
`v(z, t) = (w_4^+(z, t) + w_4^-(z, t)) / 2`. -/
theorem isFrBDODESolution_of_isGeneralisedSolutionOn {nU : ℕ} {lam : Fin 4 → ℝ}
    {Gsrc : (FrBDIdx n₁ n₂ → ℝ) → (Fin 8 → ℝ) → ℝ → (Fin 8 → ℝ)}
    {H : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin nU → ℝ) → (Fin 8 → ℝ)} {U : ℝ → Fin nU → ℝ}
    {X₀ : ℝ → FrBDIdx n₁ n₂ → ℝ} {w₀ : ℝ → Fin 8 → ℝ}
    {X : ℝ → ℝ → FrBDIdx n₁ n₂ → ℝ} {w : ℝ → ℝ → Fin 8 → ℝ} {T : ℝ}
    (hsol : IsGeneralisedSolutionOn lam (frbdRiemannSource R) Gsrc H U X₀ w₀ X w T) :
    R.IsFrBDODESolution X (fun z t ↦ (w z t 3 + w z t 7) / 2) T := by
  intro z hz t ht k; have hT : 0 ≤ T := ht.1.trans ht.2
  have hmap : MapsTo (fun s : ℝ ↦ (z, s)) (Icc 0 T) (Icc 0 1 ×ˢ Icc 0 T) := fun _ hs ↦ ⟨hz, hs⟩
  have hX (j) := (hsol.cont_X j).comp (continuousOn_const.prodMk continuousOn_id) hmap
  have hv := (((hsol.cont_w 3).add (hsol.cont_w 7)).div_const 2).comp
    (continuousOn_const.prodMk continuousOn_id) hmap
  set g : ℝ → ℝ := fun s ↦ R.odeRHS (X z s) ((w z s 3 + w z s 7) / 2) z k
  have hg_cont : ContinuousOn g (Icc 0 T) := by
    rcases k with ⟨⟩ | i | j
    · have hgR := ((lipschitzWith_one_regAbs R.hε_nonneg).continuous.comp_continuousOn hv).div
        (R.hμ_cont.comp (hv.prodMk continuousOn_const) fun _ _ ↦ ⟨mem_univ _, hz⟩)
        fun s _ ↦ (R.hμ_pos _ hz).ne'
      simp only [g, R.odeRHS_inl]
      exact (((continuousOn_const.mul hgR).mul (hX (.inl ()))).sub (continuousOn_const.mul hv)).sub
        (continuousOn_const.mul (continuousOn_finsetSum _ fun i _ ↦
          ((hX (.inr (.inl i))).neg.div_const _).add ((hX (.inl ())).div_const _))) |>.add
        (continuousOn_const.mul (continuousOn_finsetSum _ fun j _ ↦
          ((hX (.inr (.inr j))).neg.div_const _).sub ((hX (.inl ())).div_const _)))
    · exact ((hX (.inr (.inl i))).neg.div_const _).add ((hX (.inl ())).div_const _)
    · exact ((hX (.inr (.inr j))).neg.div_const _).sub ((hX (.inl ())).div_const _)
  set gExt : ℝ → ℝ := fun s ↦ g (Set.projIcc 0 T hT s : ℝ)
  have hgExt : Continuous gExt := hg_cont.comp_continuous
    (continuous_subtype_val.comp continuous_projIcc) fun s ↦ (Set.projIcc 0 T hT s).2
  have hftc := (hasDerivAt_const t (X₀ z k)).add (intervalIntegral.integral_hasDerivAt_right
    (hgExt.intervalIntegrable 0 t) hgExt.aestronglyMeasurable.stronglyMeasurableAtFilter
    hgExt.continuousAt)
  rw [zero_add, show gExt t = g t by simp only [gExt, Set.projIcc_of_mem hT ht]] at hftc
  have heq : ∀ s ∈ Icc (0 : ℝ) T, X₀ z k + ∫ u in (0 : ℝ)..s, gExt u = X z s k := fun s hs ↦ by
    rw [hsol.ode_eq z hz s hs k]; congr 1
    exact intervalIntegral.integral_congr fun u hu ↦ by
      rw [uIcc_of_le hs.1] at hu; change g (Set.projIcc 0 T hT u : ℝ) = g u
      rw [Set.projIcc_of_mem hT ⟨hu.1, hu.2.trans hs.2⟩]
  exact hftc.hasDerivWithinAt.congr (fun s hs ↦ (heq s hs).symm) (heq t ht).symm

/-- Singularity-free comparison bound (, Eq. (123), line 1650) valid for ALL
`ε ≥ 0`. -/
theorem lyapunovW_le_max_of_ode (X : ℝ → FrBDIdx n₁ n₂ → ℝ) (v : ℝ → ℝ) {z T t M : ℝ}
    (hz : z ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) T) (hM_nonneg : 0 ≤ M)
    (hM : ∀ s ∈ Icc (0 : ℝ) t, max (R.μ (v s) z) (regAbs R.ε (v s)) ≤ M)
    (hode : ∀ s ∈ Icc (0 : ℝ) T, ∀ k : FrBDIdx n₁ n₂,
      HasDerivWithinAt (fun u ↦ X u k) (R.odeRHS (X s) (v s) z k) (Icc 0 T) s) :
    R.lyapunovW (X t) z ≤ max (R.lyapunovW (X 0) z) (√(2 * R.k₀ z) / R.qfRate z * M) := by
  set B := max (R.lyapunovW (X 0) z) (√(2 * R.k₀ z) / R.qfRate z * M)
  have hB0 : 0 ≤ B := (sqrt_nonneg _).trans (le_max_left _ _); have hqf := R.qfRate_pos hz
  have hVd := fun s hs ↦ R.hasDerivWithinAt_lyapunovV X v hz (hode s hs)
  have hVc : ContinuousOn (fun s ↦ R.lyapunovV (X s) z) (Icc 0 t) := fun s hs ↦
    ((hVd s ⟨hs.1, hs.2.trans ht.2⟩).mono (Icc_subset_Icc_right ht.2)).continuousWithinAt
  suffices hV_le : R.lyapunovV (X t) z ≤ B ^ 2 by
    rw [lyapunovW, ← sqrt_sq hB0]; exact sqrt_le_sqrt hV_le
  by_contra hgt; push Not at hgt
  set S : Set ℝ := {s ∈ Icc (0 : ℝ) t | R.lyapunovV (X s) z ≤ B ^ 2}
  have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, ht.1⟩, by
    rw [← R.lyapunovW_sq (X 0) hz]; exact pow_le_pow_left₀ (sqrt_nonneg _) (le_max_left _ _) 2⟩
  have hSb : BddAbove S := ⟨t, fun _ hs ↦ hs.1.2⟩; set s₀ : ℝ := sSup S
  have hs₀ : s₀ ∈ S :=
    (hVc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).csSup_mem ⟨0, h0S⟩ hSb
  have hs₀_lt : s₀ < t := lt_of_le_of_ne hs₀.1.2 fun h ↦ not_le_of_gt hgt (h ▸ hs₀.2)
  have hanti : AntitoneOn (fun s ↦ R.lyapunovV (X s) z) (Icc s₀ t) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun s ↦ R.lyapunovVDeriv (X s) (v s) z)
      (convex_Icc s₀ t) (hVc.mono (Icc_subset_Icc_left hs₀.1.1)) (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · rw [interior_Icc] at hs ⊢
      exact (hVd s ⟨hs₀.1.1.trans hs.1.le, hs.2.le.trans ht.2⟩).mono
        (Subset.trans Ioo_subset_Icc_self (Icc_subset_Icc hs₀.1.1 ht.2))
    · rw [interior_Icc] at hs; have hst : s ∈ Icc (0 : ℝ) t := ⟨hs₀.1.1.trans hs.1.le, hs.2.le⟩
      have hB_le : B ≤ √(R.lyapunovV (X s) z) := by
        rw [← sqrt_sq hB0]
        exact sqrt_le_sqrt (lt_of_not_ge fun hle ↦ not_lt_of_ge (le_csSup hSb ⟨hst, hle⟩) hs.1).le
      have hratio : |v s| ≤ min (R.gRate (v s) z) 1 * M := by
        rw [min_mul_of_nonneg _ _ hM_nonneg, one_mul]
        exact le_min ((abs_le_regAbs R.hε_nonneg _).trans <|
          (show regAbs R.ε (v s) = R.gRate (v s) z * R.μ (v s) z by
            rw [R.gRate_eq]; field_simp [(R.hμ_pos (v s) hz).ne']).le.trans
          (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (hM s hst)) (R.gRate_nonneg _ hz)))
          ((abs_le_regAbs R.hε_nonneg _).trans ((le_max_right _ _).trans (hM s hst)))
      have hmul := mul_le_mul_of_nonneg_right (((mul_le_mul_of_nonneg_right hratio
        (sqrt_nonneg (2 * R.k₀ z))).trans_eq (show min (R.gRate (v s) z) 1 * M * √(2 * R.k₀ z) =
          min (R.gRate (v s) z) 1 * R.qfRate z * (√(2 * R.k₀ z) / R.qfRate z * M) by
            field_simp [hqf.ne'])).trans (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hB_le)
          (mul_nonneg (le_min (R.gRate_nonneg (v s) hz) zero_le_one) hqf.le)))
        (sqrt_nonneg (R.lyapunovV (X s) z))
      rw [mul_assoc (min (R.gRate (v s) z) 1 * R.qfRate z),
        mul_self_sqrt (R.lyapunovV_nonneg (X s) hz)] at hmul
      linarith [R.deriv_lyapunovV_le_sharp (X s) (v s) hz]
  exact not_lt_of_ge ((hanti ⟨le_rfl, hs₀_lt.le⟩ ⟨hs₀_lt.le, le_rfl⟩ hs₀_lt.le).trans hs₀.2) hgt

/-- Pointwise friction comparison bound (, Eq. (124), line 1654). -/
theorem abs_friction_le_max_of_ode (X : ℝ → FrBDIdx n₁ n₂ → ℝ) (v : ℝ → ℝ) {z T t M : ℝ}
    (hz : z ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) T) (hM_nonneg : 0 ≤ M)
    (hM : ∀ s ∈ Icc (0 : ℝ) t, max (R.μ (v s) z) (regAbs R.ε (v s)) ≤ M)
    (hode : ∀ s ∈ Icc (0 : ℝ) T, ∀ k : FrBDIdx n₁ n₂,
      HasDerivWithinAt (fun u ↦ X u k) (R.odeRHS (X s) (v s) z k) (Icc 0 T) s) :
    |X t (.inl ())| ≤
      max (√(2 * R.k₀ z * R.lyapunovV (X 0) z)) (2 * R.k₀ z / R.qfRate z * M) := by
  have hk₀ := R.hk₀_pos z hz
  have hmul := mul_le_mul_of_nonneg_left
    (R.lyapunovW_le_max_of_ode X v hz ht hM_nonneg hM hode) (sqrt_nonneg (2 * R.k₀ z))
  rw [mul_max_of_nonneg _ _ (sqrt_nonneg _),
    show √(2 * R.k₀ z) * R.lyapunovW (X 0) z = √(2 * R.k₀ z * R.lyapunovV (X 0) z) from
      (sqrt_mul (by linarith) _).symm,
    show √(2 * R.k₀ z) * (√(2 * R.k₀ z) / R.qfRate z * M) =
      (√(2 * R.k₀ z) * √(2 * R.k₀ z)) / R.qfRate z * M by ring,
    mul_self_sqrt (by linarith)] at hmul
  exact (R.abs_friction_le_sqrt_two_k0_mul_lyapunovW (X t) hz).trans hmul

/-! ### 4. Explicit constants and Lemma 3.1 -/

/-- Explicit constant `C_{W1}(X₀)` of Eq. (130a), line 1682. -/
@[expose] def constCW1 (μ₁ μ₂ : ℝ → ℝ) (X₀ : ℝ → FrBDIdx n₁ n₂ → ℝ) : ℝ :=
  sSup ((fun z ↦ max (R.lyapunovW (X₀ z) z)
    (√(2 * R.k₀ z) / R.qfRate z * (μ₁ z + max (μ₂ z) 1 * √R.ε))) '' Icc 0 1)
/-- Explicit constant `C_{W2}` of Eq. (130b), line 1683. -/
@[expose] def constCW2 (μ₂ : ℝ → ℝ) : ℝ :=
  sSup ((fun z ↦ √(2 * R.k₀ z) / R.qfRate z * max (μ₂ z) 1) '' Icc 0 1)
/-- Explicit constant `C_{f1}(X₀)` of Eq. (130c), line 1684. -/
@[expose] def constCf1 (μ₁ μ₂ : ℝ → ℝ) (X₀ : ℝ → FrBDIdx n₁ n₂ → ℝ) : ℝ :=
  sSup ((fun z ↦ max (√(2 * R.k₀ z * R.lyapunovV (X₀ z) z))
    (2 * R.k₀ z / R.qfRate z * (μ₁ z + max (μ₂ z) 1 * √R.ε))) '' Icc 0 1)

theorem constCf1_def (μ₁ μ₂ : ℝ → ℝ) (X₀ : ℝ → FrBDIdx n₁ n₂ → ℝ) :
    R.constCf1 μ₁ μ₂ X₀ = sSup ((fun z ↦ max (√(2 * R.k₀ z * R.lyapunovV (X₀ z) z))
      (2 * R.k₀ z / R.qfRate z * (μ₁ z + max (μ₂ z) 1 * √R.ε))) '' Icc 0 1) := rfl

/-- Explicit constant `C_{f2}` of Eqs. (43) and (130d), lines 638 and 1685. -/
@[expose] def constCf2 (μ₂ : ℝ → ℝ) : ℝ :=
  sSup ((fun z ↦ 2 * R.k₀ z / R.qfRate z * max (μ₂ z) 1) '' Icc 0 1)

theorem constCf2_def (μ₂ : ℝ → ℝ) : R.constCf2 μ₂ =
    sSup ((fun z ↦ 2 * R.k₀ z / R.qfRate z * max (μ₂ z) 1) '' Icc 0 1) := rfl
/-- Spatial norm-equivalence factor `α_X(z)` bounding `‖X‖_{ℓ^1} ≤ α_X(z) W(X, z)` on `[0, 1]`. -/
@[expose] def stateNormFactor (z : ℝ) : ℝ :=
  √(2 * R.k₀ z) + (∑ i : Fin n₁, √(2 * R.τ₁ i z / R.c₁ i z)) +
    (∑ j : Fin n₂, √(2 * R.τ₂ j z / R.c₂ j z))
/-- Explicit constant `C_{X1}(X₀)` for the full state `ℓ^1` bound Eq. (42b), line 632. -/
@[expose] def constCX1 (μ₁ μ₂ : ℝ → ℝ) (X₀ : ℝ → FrBDIdx n₁ n₂ → ℝ) : ℝ :=
  sSup (R.stateNormFactor '' Icc 0 1) * R.constCW1 μ₁ μ₂ X₀
/-- Explicit constant `C_{X2}` for the full state `ℓ^1` bound Eq. (42b), line 632. -/
@[expose] def constCX2 (μ₂ : ℝ → ℝ) : ℝ := sSup (R.stateNormFactor '' Icc 0 1) * R.constCW2 μ₂

/-- Norm-equivalence bound `∑ k, |X k| ≤ stateNormFactor z * W(X, z)` for `z ∈ [0, 1]`. -/
theorem sum_abs_le_stateNormFactor_mul_lyapunovW (X : FrBDIdx n₁ n₂ → ℝ) {z : ℝ}
    (hz : z ∈ Icc (0 : ℝ) 1) :
    (∑ k : FrBDIdx n₁ n₂, |X k|) ≤ R.stateNormFactor z * R.lyapunovW X z := by
  have bsum {m : ℕ} {c τ x : Fin m → ℝ} (hc : ∀ i, 0 < c i) (hτ : ∀ i, 0 < τ i)
      (hS : 1 / 2 * (∑ i : Fin m, c i / τ i * x i ^ 2) ≤ R.lyapunovV X z) :
      (∑ i : Fin m, |x i|) ≤ (∑ i : Fin m, √(2 * τ i / c i)) * R.lyapunovW X z := by
    rw [Finset.sum_mul]; refine Finset.sum_le_sum fun i _ ↦ ?_
    have hci := hc i; have hτi := hτ i
    rw [← sq_le_sq₀ (abs_nonneg _) (mul_nonneg (sqrt_nonneg _) (R.lyapunovW_nonneg X z)),
      sq_abs, mul_pow, sq_sqrt (by positivity), R.lyapunovW_sq X hz,
      show x i ^ 2 = (2 * τ i / c i) * (1 / 2 * (c i / τ i * x i ^ 2)) by
        field_simp [hci.ne', hτi.ne']]
    have hle := Finset.single_le_sum (f := fun j ↦ c j / τ j * x j ^ 2)
      (fun j _ ↦ by have := hc j; have := hτ j; positivity) (Finset.mem_univ i)
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  obtain ⟨hb1, hb2, _, _⟩ := R.branch_nonneg X hz
  have h0 := div_nonneg (sq_nonneg (X (.inl ()))) (R.hk₀_pos z hz).le
  have hs1 := bsum (R.hc₁_pos · z hz) (R.hτ₁_pos · z hz) (x := fun i ↦ X (.inr (.inl i)))
    (by unfold lyapunovV; linarith)
  have hs2 := bsum (R.hc₂_pos · z hz) (R.hτ₂_pos · z hz) (x := fun j ↦ X (.inr (.inr j)))
    (by unfold lyapunovV; linarith)
  rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sum_type]
  unfold stateNormFactor; linarith [R.abs_friction_le_sqrt_two_k0_mul_lyapunovW X hz]

private theorem bddAbove_consts {μ₁ μ₂ : ℝ → ℝ} {X₀ : ℝ → FrBDIdx n₁ n₂ → ℝ}
    (hμ₁ : ContinuousOn μ₁ (Icc 0 1)) (hμ₂ : ContinuousOn μ₂ (Icc 0 1))
    (hX₀ : ∀ k, ContinuousOn (fun z ↦ X₀ z k) (Icc 0 1)) :
    BddAbove ((fun z ↦ max (R.lyapunovW (X₀ z) z)
      (√(2 * R.k₀ z) / R.qfRate z * (μ₁ z + max (μ₂ z) 1 * √R.ε))) '' Icc 0 1) ∧
    BddAbove ((fun z ↦ √(2 * R.k₀ z) / R.qfRate z * max (μ₂ z) 1) '' Icc 0 1) ∧
    BddAbove ((fun z ↦ max (√(2 * R.k₀ z * R.lyapunovV (X₀ z) z))
      (2 * R.k₀ z / R.qfRate z * (μ₁ z + max (μ₂ z) 1 * √R.ε))) '' Icc 0 1) ∧
    BddAbove ((fun z ↦ 2 * R.k₀ z / R.qfRate z * max (μ₂ z) 1) '' Icc 0 1) ∧
    BddAbove (R.stateNormFactor '' Icc 0 1) := by
  have mk {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :=
    (isCompact_Icc.image_of_continuousOn hf).bddAbove
  have hq : ∀ z ∈ Icc (0 : ℝ) 1, R.qfRate z ≠ 0 := fun _ hz ↦ (R.qfRate_pos hz).ne'
  have h2k := continuousOn_const (c := (2 : ℝ)).mul R.hk₀_cont
  have hm2 := hμ₂.sup (continuousOn_const (c := (1 : ℝ)))
  have hlin := hμ₁.add (hm2.mul (continuousOn_const (c := √R.ε)))
  have hV : ContinuousOn (fun z ↦ R.lyapunovV (X₀ z) z) (Icc 0 1) := continuousOn_const.mul <|
    ((((hX₀ (.inl ())).pow 2).div R.hk₀_cont fun z hz ↦ (R.hk₀_pos z hz).ne').add
      (continuousOn_finsetSum _ fun i _ ↦ ((R.hc₁_cont i).div (R.hτ₁_cont i) fun z hz ↦
        (R.hτ₁_pos i z hz).ne').mul ((hX₀ (.inr (.inl i))).pow 2))).add
      (continuousOn_finsetSum _ fun j _ ↦ ((R.hc₂_cont j).div (R.hτ₂_cont j) fun z hz ↦
        (R.hτ₂_pos j z hz).ne').mul ((hX₀ (.inr (.inr j))).pow 2))
  exact ⟨mk (hV.sqrt.sup ((h2k.sqrt.div R.continuousOn_qfRate hq).mul hlin)),
    mk ((h2k.sqrt.div R.continuousOn_qfRate hq).mul hm2),
    mk ((h2k.mul hV).sqrt.sup ((h2k.div R.continuousOn_qfRate hq).mul hlin)),
    mk ((h2k.div R.continuousOn_qfRate hq).mul hm2),
    mk ((h2k.sqrt.add (continuousOn_finsetSum _ fun i _ ↦ ((continuousOn_const.mul
        (R.hτ₁_cont i)).div (R.hc₁_cont i) fun z hz ↦ (R.hc₁_pos i z hz).ne').sqrt)).add
      (continuousOn_finsetSum _ fun j _ ↦ ((continuousOn_const.mul (R.hτ₂_cont j)).div
        (R.hc₂_cont j) fun z hz ↦ (R.hc₂_pos j z hz).ne').sqrt))⟩

/-- Nonnegativity of the Lemma 3.1 constants `C_{W1}, C_{W2}, C_{f1}, C_{f2}, C_{X1}, C_{X2}`. -/
theorem consts_nonneg {μ₁ μ₂ : ℝ → ℝ} {X₀ : ℝ → FrBDIdx n₁ n₂ → ℝ}
    (hμ₁_cont : ContinuousOn μ₁ (Icc 0 1)) (hμ₂_cont : ContinuousOn μ₂ (Icc 0 1))
    (hX₀_cont : ∀ k, ContinuousOn (fun z ↦ X₀ z k) (Icc 0 1)) :
    0 ≤ R.constCW1 μ₁ μ₂ X₀ ∧ 0 ≤ R.constCW2 μ₂ ∧ 0 ≤ R.constCf1 μ₁ μ₂ X₀ ∧
    0 ≤ R.constCf2 μ₂ ∧ 0 ≤ R.constCX1 μ₁ μ₂ X₀ ∧ 0 ≤ R.constCX2 μ₂ := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨hB1, hB2, hB3, hB4, hBα⟩ := R.bddAbove_consts hμ₁_cont hμ₂_cont hX₀_cont
  have le0 {f : ℝ → ℝ} (hB : BddAbove (f '' Icc 0 1)) (hf : 0 ≤ f 0) :=
    hf.trans (le_csSup hB ⟨0, h0, rfl⟩)
  have h1 := le0 hB1 ((R.lyapunovW_nonneg (X₀ 0) 0).trans (le_max_left _ _))
  have h2 := le0 hB2 (mul_nonneg (div_nonneg (sqrt_nonneg _) (R.qfRate_pos h0).le)
    (zero_le_one.trans (le_max_right _ _)))
  have hα := le0 hBα (add_nonneg (add_nonneg (sqrt_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ sqrt_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sqrt_nonneg _))
  exact ⟨h1, h2, le0 hB3 ((sqrt_nonneg _).trans (le_max_left _ _)),
    le0 hB4 (mul_nonneg (div_nonneg (by linarith [R.hk₀_pos 0 h0]) (R.qfRate_pos h0).le)
      (zero_le_one.trans (le_max_right _ _))), mul_nonneg hα h1, mul_nonneg hα h2⟩

/-- **Lemma 3.1** — stability and explicit gain bounds
(Eqs. (42a)–(42b), lines 631–632; Eqs. (129a)–(129b), lines 1675–1676) on `[0, 1] × [0, T]`
for all `ε ≥ 0`. -/
theorem lemma_friction_stability {μ₁ μ₂ : ℝ → ℝ}
    {X : ℝ → ℝ → FrBDIdx n₁ n₂ → ℝ} {v : ℝ → ℝ → ℝ} {T : ℝ}
    (hμ₁_cont : ContinuousOn μ₁ (Icc 0 1)) (hμ₂_cont : ContinuousOn μ₂ (Icc 0 1))
    (hμ₁_nonneg : ∀ z ∈ Icc (0 : ℝ) 1, 0 ≤ μ₁ z)
    (hgrowth : ∀ val, ∀ z ∈ Icc (0 : ℝ) 1, R.μ val z ≤ μ₁ z + μ₂ z * regAbs R.ε val)
    (hX₀_cont : ∀ k, ContinuousOn (fun z ↦ X z 0 k) (Icc 0 1))
    (hv_cont : ContinuousOn (Function.uncurry v) (Icc 0 1 ×ˢ Icc 0 T))
    (hode : R.IsFrBDODESolution X v T) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    let vSup := sSup ((fun p : ℝ × ℝ ↦ |v p.1 p.2|) '' (Icc 0 1 ×ˢ Icc 0 t))
    (∀ z ∈ Icc (0 : ℝ) 1, R.lyapunovW (X z t) z ≤
      R.constCW1 μ₁ μ₂ (fun ζ ↦ X ζ 0) + R.constCW2 μ₂ * vSup) ∧
    (∀ z ∈ Icc (0 : ℝ) 1, |X z t (.inl ())| ≤
      R.constCf1 μ₁ μ₂ (fun ζ ↦ X ζ 0) + R.constCf2 μ₂ * vSup) ∧
    (∀ z ∈ Icc (0 : ℝ) 1, (∑ k : FrBDIdx n₁ n₂, |X z t k|) ≤
      R.constCX1 μ₁ μ₂ (fun ζ ↦ X ζ 0) + R.constCX2 μ₂ * vSup) := by
  intro vSup
  have hbdd_v : BddAbove ((fun p : ℝ × ℝ ↦ |v p.1 p.2|) '' (Icc 0 1 ×ˢ Icc 0 t)) :=
    ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      ((hv_cont.mono (prod_mono Subset.rfl (Icc_subset_Icc_right ht.2))).abs)).bddAbove
  have hvSup0 : 0 ≤ vSup := (abs_nonneg (v 0 0)).trans
    (le_csSup hbdd_v ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, ht.1⟩⟩, rfl⟩)
  obtain ⟨hCW1_b, hCW2_b, hCf1_b, hCf2_b, hα_b⟩ := R.bddAbove_consts hμ₁_cont hμ₂_cont hX₀_cont
  have hMz {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
      0 ≤ μ₁ z + max (μ₂ z) 1 * √R.ε + max (μ₂ z) 1 * vSup ∧
      ∀ s ∈ Icc (0 : ℝ) t, max (R.μ (v z s) z) (regAbs R.ε (v z s)) ≤
        μ₁ z + max (μ₂ z) 1 * √R.ε + max (μ₂ z) 1 * vSup := by
    have hm2 : 1 ≤ max (μ₂ z) 1 := le_max_right _ _; have hm2_0 := zero_le_one.trans hm2
    refine ⟨by linarith [hμ₁_nonneg z hz, mul_nonneg hm2_0 (sqrt_nonneg R.ε),
        mul_nonneg hm2_0 hvSup0], fun s hs ↦ ?_⟩
    have hreg := regAbs_le_abs_add_sqrt R.hε_nonneg (v z s)
    have hvs : |v z s| ≤ vSup := le_csSup hbdd_v ⟨(z, s), ⟨hz, hs⟩, rfl⟩
    refine max_le ((hgrowth (v z s) z hz).trans ?_)
      (by nlinarith [hμ₁_nonneg z hz, sqrt_nonneg R.ε])
    have := mul_le_mul_of_nonneg_right (le_max_left (μ₂ z) 1) (regAbs_nonneg R.ε (v z s)); nlinarith
  have hscale {a p C1 C2 z : ℝ} (hp : 0 ≤ p) (h1 : max a (p * (μ₁ z + max (μ₂ z) 1 * √R.ε)) ≤ C1)
      (h2 : p * max (μ₂ z) 1 ≤ C2) :
      max a (p * (μ₁ z + max (μ₂ z) 1 * √R.ε + max (μ₂ z) 1 * vSup)) ≤ C1 + C2 * vSup := by
    have := mul_nonneg hp (zero_le_one.trans (le_max_right (μ₂ z) 1))
    rw [show p * (μ₁ z + max (μ₂ z) 1 * √R.ε + max (μ₂ z) 1 * vSup) =
        p * (μ₁ z + max (μ₂ z) 1 * √R.ε) + (p * max (μ₂ z) 1) * vSup by ring]
    exact max_le (by nlinarith [le_max_left a (p * (μ₁ z + max (μ₂ z) 1 * √R.ε))])
      (by nlinarith [le_max_right a (p * (μ₁ z + max (μ₂ z) 1 * √R.ε))])
  have hW : ∀ z ∈ Icc (0 : ℝ) 1, R.lyapunovW (X z t) z ≤
      R.constCW1 μ₁ μ₂ (fun ζ ↦ X ζ 0) + R.constCW2 μ₂ * vSup := fun z hz ↦
    (R.lyapunovW_le_max_of_ode (X z) (v z) hz ht (hMz hz).1 (hMz hz).2 (hode z hz)).trans
      (hscale (div_nonneg (sqrt_nonneg _) (R.qfRate_pos hz).le)
        (le_csSup hCW1_b ⟨z, hz, rfl⟩) (le_csSup hCW2_b ⟨z, hz, rfl⟩))
  refine ⟨hW, fun z hz ↦ (R.abs_friction_le_max_of_ode (X z) (v z) hz ht (hMz hz).1 (hMz hz).2
      (hode z hz)).trans (hscale (div_nonneg (by linarith [R.hk₀_pos z hz]) (R.qfRate_pos hz).le)
        (le_csSup hCf1_b ⟨z, hz, rfl⟩) (le_csSup hCf2_b ⟨z, hz, rfl⟩)), fun z hz ↦ ?_⟩
  have hα_le := le_csSup hα_b ⟨z, hz, rfl⟩
  have hα0 : 0 ≤ R.stateNormFactor z := add_nonneg (add_nonneg (sqrt_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ sqrt_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sqrt_nonneg _)
  exact ((R.sum_abs_le_stateNormFactor_mul_lyapunovW (X z t) hz).trans
    (mul_le_mul_of_nonneg_right hα_le (R.lyapunovW_nonneg (X z t) z))).trans
    ((mul_le_mul_of_nonneg_left (hW z hz) (hα0.trans hα_le)).trans_eq
      (by unfold constCX1 constCX2; ring))

/-- Friction bound Eq. (45), line 662 in terms of the structural
Riemann pair `w_4 = riemannPair w 3`, connecting `IsGeneralisedSolutionOn` with
`riemannVelCoeff = 1 / √2`. -/
theorem lemma_friction_riemann_bound {nU : ℕ} (G : WellboreGeometry) {μ₁ μ₂ : ℝ → ℝ}
    {lam : Fin 4 → ℝ} {Gsrc : (FrBDIdx n₁ n₂ → ℝ) → (Fin 8 → ℝ) → ℝ → (Fin 8 → ℝ)}
    {H : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin nU → ℝ) → (Fin 8 → ℝ)} {U : ℝ → Fin nU → ℝ}
    {X₀ : ℝ → FrBDIdx n₁ n₂ → ℝ} {w₀ : ℝ → Fin 8 → ℝ}
    {X : ℝ → ℝ → FrBDIdx n₁ n₂ → ℝ} {w : ℝ → ℝ → Fin 8 → ℝ} {T : ℝ}
    (hμ₁_cont : ContinuousOn μ₁ (Icc 0 1)) (hμ₂_cont : ContinuousOn μ₂ (Icc 0 1))
    (hμ₁_nonneg : ∀ z ∈ Icc (0 : ℝ) 1, 0 ≤ μ₁ z)
    (hgrowth : ∀ val, ∀ z ∈ Icc (0 : ℝ) 1, R.μ val z ≤ μ₁ z + μ₂ z * regAbs R.ε val)
    (hsol : IsGeneralisedSolutionOn lam (frbdRiemannSource R) Gsrc H U X₀ w₀ X w T)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    let w4Sup := sSup ((fun p : ℝ × ℝ ↦ ‖riemannPair (w p.1 p.2) 3‖) '' (Icc 0 1 ×ˢ Icc 0 t))
    (∀ z ∈ Icc (0 : ℝ) 1, |X z t (.inl ())| ≤
      R.constCf1 μ₁ μ₂ (fun ζ ↦ X ζ 0) + R.constCf2 μ₂ * riemannVelCoeff * w4Sup) ∧
    (∀ z ∈ Icc (0 : ℝ) 1, (∑ k : FrBDIdx n₁ n₂, |X z t k|) ≤
      R.constCX1 μ₁ μ₂ (fun ζ ↦ X ζ 0) + R.constCX2 μ₂ * riemannVelCoeff * w4Sup) := by
  intro w4Sup
  have hX₀ (k) : ContinuousOn (fun z ↦ X z 0 k) (Icc 0 1) := (hsol.cont_X k).comp
    (continuousOn_id.prodMk continuousOn_const) fun z hz ↦ ⟨hz, ⟨le_rfl, ht.1.trans ht.2⟩⟩
  have hv_cont : ContinuousOn (Function.uncurry fun z s ↦ (w z s 3 + w z s 7) / 2)
      (Icc 0 1 ×ˢ Icc 0 T) := ((hsol.cont_w 3).add (hsol.cont_w 7)).div_const 2
  obtain ⟨_, hf, hX⟩ := R.lemma_friction_stability hμ₁_cont hμ₂_cont hμ₁_nonneg hgrowth hX₀
    hv_cont (R.isFrBDODESolution_of_isGeneralisedSolutionOn hsol) ht
  have hsub : Icc (0 : ℝ) 1 ×ˢ Icc 0 t ⊆ Icc 0 1 ×ˢ Icc 0 T :=
    prod_mono Subset.rfl (Icc_subset_Icc_right ht.2)
  have hbdd_w4 : BddAbove
      ((fun p : ℝ × ℝ ↦ ‖riemannPair (w p.1 p.2) 3‖) '' (Icc 0 1 ×ˢ Icc 0 t)) :=
    ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      (((((hsol.cont_w 3).mono hsub).pow 2).add (((hsol.cont_w 7).mono hsub).pow 2)).sqrt.congr
        fun p _ ↦ by
          have hn : ‖riemannPair (w p.1 p.2) 3‖ ^ 2 = w p.1 p.2 3 ^ 2 + w p.1 p.2 7 ^ 2 :=
            norm_riemannPair_sq (w p.1 p.2) 3
          rw [← sqrt_sq (norm_nonneg _), hn]; rfl)).bddAbove
  have hvSup : sSup ((fun p : ℝ × ℝ ↦ |(w p.1 p.2 3 + w p.1 p.2 7) / 2|) ''
      (Icc 0 1 ×ˢ Icc 0 t)) ≤ riemannVelCoeff * w4Sup :=
    csSup_le ⟨_, ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, ht.1⟩⟩, rfl⟩⟩ fun _ ⟨p, hp, hpe⟩ ↦ by
      rw [← hpe]; dsimp only; rw [← (G.LMatrix_mulVec_apply p.1 (w p.1 p.2)).2.2.2.2.2.2.2]
      exact (abs_vel_le_riemannVelCoeff_mul_norm G p.1 (w p.1 p.2)).trans
        (mul_le_mul_of_nonneg_left (le_csSup hbdd_w4 ⟨p, hp, rfl⟩)
          (div_nonneg zero_le_one (sqrt_nonneg 2)))
  have hc := R.consts_nonneg hμ₁_cont hμ₂_cont hX₀
  exact ⟨fun z hz ↦ (hf z hz).trans (by
      rw [mul_assoc]; exact add_le_add_right (mul_le_mul_of_nonneg_left hvSup hc.2.2.2.1) _),
    fun z hz ↦ (hX z hz).trans (by
      rw [mul_assoc]; exact add_le_add_right (mul_le_mul_of_nonneg_left hvSup hc.2.2.2.2.2) _)⟩

/-! ### 5. Exponential fading-memory ISS bound for `ε > 0` -/

/-- Strict exponential fading-memory ISS bound for `ε > 0` under bounded velocity `|v| ≤ vBar`. -/
theorem lemma_friction_exponential_iss_of_eps_pos {μ₁ μ₂ : ℝ → ℝ} {vBar : ℝ}
    (hε_pos : 0 < R.ε)
    (hμ₁_cont : ContinuousOn μ₁ (Icc 0 1)) (hμ₂_cont : ContinuousOn μ₂ (Icc 0 1))
    (hgrowth : ∀ val, ∀ z ∈ Icc (0 : ℝ) 1, R.μ val z ≤ μ₁ z + μ₂ z * regAbs R.ε val) :
    ∃ κf > 0, ∃ C₀ ≥ 0, ∃ CvGain ≥ 0,
      ∀ {X : ℝ → ℝ → FrBDIdx n₁ n₂ → ℝ} {v : ℝ → ℝ → ℝ} {T : ℝ},
        ContinuousOn (Function.uncurry v) (Icc 0 1 ×ˢ Icc 0 T) →
        (∀ z ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) T, |v z s| ≤ vBar) →
        R.IsFrBDODESolution X v T →
        ∀ z ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T,
          |X z t (.inl ())| ≤ C₀ * R.lyapunovW (X z 0) z * exp (-κf * t) +
            CvGain * sSup ((fun s ↦ exp (-κf * (t - s)) * |v z s|) '' Icc 0 t) := by
  have hne : (Icc (0 : ℝ) 1).Nonempty := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
  obtain ⟨z_q, hz_q, hq_min⟩ := isCompact_Icc.exists_isMinOn hne R.continuousOn_qfRate
  obtain ⟨z_k, hz_k, hk_max⟩ := isCompact_Icc.exists_isMaxOn hne R.hk₀_cont
  obtain ⟨z_m, _, hm_max⟩ := isCompact_Icc.exists_isMaxOn hne (hμ₁_cont.add
    ((hμ₂_cont.sup (continuousOn_const (c := (0 : ℝ)))).mul
      (continuousOn_const (c := regAbs R.ε vBar))))
  set qMin := R.qfRate z_q; set kMax := R.k₀ z_k
  set μMax := max (μ₁ z_m + max (μ₂ z_m) 0 * regAbs R.ε vBar) R.μMin
  have hqMin := R.qfRate_pos hz_q; have hkMax := R.hk₀_pos z_k hz_k
  have hμMax : 0 < μMax := R.hμMin_pos.trans_le (le_max_right _ _)
  set cMin := min (√R.ε / μMax) 1; have hcMin : 0 < cMin := lt_min (by positivity) one_pos
  set rate := qMin * cMin; have hrate : 0 < rate := mul_pos hqMin hcMin
  set α := rate / 2; set β := rate / 4; set κf := rate / 8
  have hα : 0 < α := by positivity
  have hβ : 0 < β := by positivity
  refine ⟨κf, by positivity, √(2 * kMax), sqrt_nonneg _, √(2 * kMax) * √(kMax / (rate * β)),
    by positivity, fun {X v T} hv_cont hv_bdd hode z hz t ht ↦ ?_⟩
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hkz : R.k₀ z ≤ kMax := hk_max hz
  set S := sSup ((fun s ↦ exp (-κf * (t - s)) * |v z s|) '' Icc 0 t)
  have hφ_bdd : BddAbove ((fun s ↦ exp (-κf * (t - s)) * |v z s|) '' Icc 0 t) :=
    (isCompact_Icc.image_of_continuousOn ((continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn.mul
      ((hv_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun _ hs ↦ ⟨hz, hs⟩).mono hsub).abs)).bddAbove
  have hS0 : 0 ≤ S :=
    (mul_nonneg (exp_nonneg _) (abs_nonneg _)).trans (le_csSup hφ_bdd ⟨0, ⟨le_rfl, ht.1⟩, rfl⟩)
  set CI := kMax / (rate * β) * exp (α * t) * S ^ 2
  set H : ℝ → ℝ := fun s ↦ exp (α * s) * R.lyapunovV (X z s) z - CI * exp (-β * (t - s))
  set dH : ℝ → ℝ := fun s ↦ exp (α * s) * α * R.lyapunovV (X z s) z +
    exp (α * s) * R.lyapunovVDeriv (X z s) (v z s) z - CI * (exp (-β * (t - s)) * β)
  have hHd : ∀ s ∈ Icc (0 : ℝ) t, HasDerivWithinAt H (dH s) (Icc 0 t) s := fun s hs ↦
    ((((((hasDerivWithinAt_id s (Icc 0 T)).const_mul α).congr_deriv (mul_one α)).exp).mul
      (R.hasDerivWithinAt_lyapunovV (X z) (v z) hz (hode z hz s (hsub hs)))).mono hsub).sub
      (((((hasDerivAt_const s t).sub (hasDerivAt_id s)).const_mul (-β)).congr_deriv
        (by ring)).exp.const_mul CI).hasDerivWithinAt
  have hH_anti : AntitoneOn H (Icc 0 t) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := dH) (convex_Icc 0 t)
      (fun s hs ↦ (hHd s hs).continuousWithinAt)
      (fun s hs ↦ (hHd s (interior_subset hs)).mono interior_subset) fun s hs ↦ ?_
    rw [interior_Icc] at hs; have hst := Ioo_subset_Icc_self hs
    have hV0 := R.lyapunovV_nonneg (X z s) hz; have hk0 := R.hk₀_pos z hz
    have hreg : regAbs R.ε (v z s) ≤ regAbs R.ε vBar := sqrt_le_sqrt <| by
      have := pow_le_pow_left₀ (abs_nonneg (v z s)) (hv_bdd z hz s (hsub hst)) 2
      rw [sq_abs] at this; linarith
    have hg_ge : √R.ε / μMax ≤ R.gRate (v z s) z :=
      (div_le_div_of_nonneg_right (sqrt_le_sqrt (by nlinarith [sq_nonneg (v z s)]))
        hμMax.le).trans (div_le_div_of_nonneg_left (regAbs_nonneg R.ε _) (R.hμ_pos _ hz)
        (((hgrowth (v z s) z hz).trans (add_le_add_right ((mul_le_mul_of_nonneg_right
          (le_max_left _ _) (regAbs_nonneg R.ε _)).trans (mul_le_mul_of_nonneg_left hreg
          (le_max_right _ _))) _)).trans ((hm_max hz).trans (le_max_left _ _))))
    have hrate_s := (mul_comm qMin cMin).le.trans (mul_le_mul (min_le_min_right 1 hg_ge)
      (hq_min hz) hqMin.le (hcMin.le.trans (min_le_min_right 1 hg_ge)))
    have hsq := sq_nonneg (√α * √(R.lyapunovV (X z s) z) - |v z s| * √(2 * R.k₀ z) / (2 * √α))
    rw [sub_sq, mul_pow, sq_sqrt hα.le, sq_sqrt hV0, div_pow, mul_pow, mul_pow, sq_abs,
      sq_sqrt (by linarith), sq_sqrt hα.le,
      show 2 * (√α * √(R.lyapunovV (X z s) z)) * (|v z s| * √(2 * R.k₀ z) / (2 * √α)) =
        |v z s| * √(2 * R.k₀ z) * √(R.lyapunovV (X z s) z) by field_simp [(sqrt_pos.mpr hα).ne'],
      show v z s ^ 2 * (2 * R.k₀ z) / (2 ^ 2 * α) = R.k₀ z / rate * v z s ^ 2 by
        dsimp [α]; field_simp [hrate.ne']] at hsq
    have hbr : α * R.lyapunovV (X z s) z + R.lyapunovVDeriv (X z s) (v z s) z ≤
        kMax / rate * v z s ^ 2 := by
      have : R.k₀ z / rate * v z s ^ 2 ≤ kMax / rate * v z s ^ 2 := by gcongr
      have := mul_le_mul_of_nonneg_right hrate_s hV0
      have : (α + α) * R.lyapunovV (X z s) z = rate * R.lyapunovV (X z s) z := by dsimp [α]; ring
      linarith [R.deriv_lyapunovV_le_sharp (X z s) (v z s) hz]
    have hsq_le : exp (-β * (t - s)) * v z s ^ 2 ≤ S ^ 2 := by
      have h1 := pow_le_pow_left₀ (mul_nonneg (exp_nonneg _) (abs_nonneg _))
        (le_csSup hφ_bdd ⟨s, hst, rfl⟩) 2
      rwa [mul_pow, sq_abs, show exp (-κf * (t - s)) ^ 2 = exp (-β * (t - s)) by
        rw [sq, ← exp_add]; congr 1; dsimp [β, κf]; ring] at h1
    have hrhs : kMax / rate * exp (α * s) * v z s ^ 2 ≤ CI * (exp (-β * (t - s)) * β) := by
      rw [show CI * (exp (-β * (t - s)) * β) =
          kMax / rate * exp (α * t) * exp (-β * (t - s)) * S ^ 2 by
            dsimp [CI]; field_simp [hrate.ne', hβ.ne'],
        show exp (α * s) = exp (α * t) * exp (-β * (t - s)) * exp (-β * (t - s)) by
          rw [← exp_add, ← exp_add]; congr 1; dsimp [α, β]; ring]
      nlinarith [mul_le_mul_of_nonneg_left hsq_le
        (show 0 ≤ kMax / rate * exp (α * t) * exp (-β * (t - s)) by positivity)]
    have := exp_nonneg (α * s); dsimp [dH] at *; nlinarith
  have hVt : R.lyapunovV (X z t) z ≤
      exp (-α * t) * R.lyapunovV (X z 0) z + kMax / (rate * β) * S ^ 2 := by
    have hHt := hH_anti ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1
    simp only [H, sub_self, mul_zero, exp_zero, mul_one] at hHt
    have hcan : exp (-α * t) * exp (α * t) = 1 := by rw [← exp_add]; simp
    have hCI0 : 0 ≤ CI * exp (-β * (t - 0)) := by dsimp [CI]; positivity
    have hmul := mul_le_mul_of_nonneg_left
      (show exp (α * t) * R.lyapunovV (X z t) z ≤ R.lyapunovV (X z 0) z + CI by linarith)
      (exp_nonneg (-α * t))
    rwa [← mul_assoc, hcan, one_mul, mul_add, show exp (-α * t) * CI = kMax / (rate * β) * S ^ 2 by
      dsimp [CI]; rw [show exp (-α * t) * (kMax / (rate * β) * exp (α * t) * S ^ 2) =
        kMax / (rate * β) * (exp (-α * t) * exp (α * t)) * S ^ 2 by ring, hcan, mul_one]] at hmul
  have hW : R.lyapunovW (X z t) z ≤
      R.lyapunovW (X z 0) z * exp (-κf * t) + √(kMax / (rate * β)) * S := by
    have h1 := (sqrt_le_sqrt hVt).trans (sqrt_add_le_add_sqrt _ _)
    rw [← lyapunovW, sqrt_mul (exp_nonneg _), sqrt_mul (by positivity), sqrt_sq hS0,
      ← show exp (-β * t) ^ 2 = exp (-α * t) by rw [sq, ← exp_add]; congr 1; dsimp [α, β]; ring,
      sqrt_sq (exp_nonneg _)] at h1
    have ht1 := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by dsimp [β, κf]; nlinarith [ht.1] :
      -β * t ≤ -κf * t)) (R.lyapunovW_nonneg (X z 0) z)
    unfold lyapunovW at h1 ht1 ⊢; linarith
  refine (R.abs_friction_le_sqrt_two_k0_mul_lyapunovW (X z t) hz).trans
    ((mul_le_mul_of_nonneg_right (sqrt_le_sqrt (by linarith : 2 * R.k₀ z ≤ 2 * kMax))
      (R.lyapunovW_nonneg (X z t) z)).trans ((mul_le_mul_of_nonneg_left hW (sqrt_nonneg _)).trans_eq
        (by ring)))

end KelvinVoigtRheology
end Papers.arxiv_2610_22189
