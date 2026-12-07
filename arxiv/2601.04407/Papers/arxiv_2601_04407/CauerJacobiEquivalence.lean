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
public import Papers.arxiv_2601_04407.JacobiResolvent
public import Papers.arxiv_2601_04407.PositiveReal

import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Network-Spectral Equivalence Between Cauer Ladders and Jacobi Matrices

Establishes the bidirectional mapping between Cauer Type I ladder networks and positive-definite
Jacobi tridiagonal matrices, exact Stieltjes continued-fraction contraction to the `(0, 0)` Jacobi
resolvent on the open right half-plane and imaginary axis, and Cholesky-pivot inverse synthesis
parameterized by the leading port inductance.

## Main declarations

- `cauerJacobiDiag`, `cauerJacobiOffDiag`, `isStrictJacobiParams_cauerJacobiOffDiag`,
  `cauerBidiagFactor`, `transpose_mul_cauerBidiagFactor`, `posDef_cauerJacobiMatrix`,
  `posDef_cauerJacobiMatrix_trailing`, `cauerJacobiMatrix_eigenvaluesInc_pos`
- `cauerTypeI_eq_inv_jacobiCFDenom`, `cauerTypeI_eq_jacobiResolvent_on_openRHP`,
  `cauerTypeI_imagAxis_eq_jacobiResolvent`
- `jacobiCholeskyPivot`, `jacobiCholeskyPivot_pos`, `jacobiToCauerLSeq`, `jacobiToCauerL`,
  `jacobiToCauerCap`, `jacobiToCauerL_pos`, `jacobiToCauerCap_pos`, `jacobiToCauer_of_cauer`,
  `cauerJacobi_of_jacobiToCauer`

## Source correspondence

Corresponds to `arXiv:2601.04407v3`:
- `\label{thm:network_spectral}`(i)–(ii): `posDef_cauerJacobiMatrix`,
  `cauerJacobiMatrix_eigenvaluesInc_pos`, `cauerTypeI_eq_jacobiResolvent_on_openRHP`,
  `cauerTypeI_imagAxis_eq_jacobiResolvent`, `jacobiToCauer_of_cauer`,
  `cauerJacobi_of_jacobiToCauer`.
- `\label{app:lc_jacobi}`, `\label{eq:jacobi_offdiag_alt}`:
  `cauerJacobiDiag`, `cauerJacobiOffDiag`, `cauerBidiagFactor`, `posDef_cauerJacobiMatrix`.
- `\label{app:jacobi_to_cauer}`, `\label{eq:C1_from_jacobi}`:
  `jacobiCholeskyPivot`, `jacobiToCauerL`, `jacobiToCauerCap`, `jacobiToCauer_of_cauer`,
  `cauerJacobi_of_jacobiToCauer`.

## Formalization Notes

In `arXiv:2601.04407v3`:
1. Because `cauerTypeI L cap s ~ (L 0 * s)⁻¹` whereas `jacobiResolvent a b N z 0 0 ~ z⁻¹` as
   `z → ∞` (with normalized eigenvector weights summing to `1`), the exact identity in
   `\label{thm:network_spectral}`(ii) and `\label{eq:G_def_app}` includes the leading port
   inductance factor `L 0`: `-(L 0) * Y(s) / s = [(z I - J)⁻¹]₀₀` at `z = -s²`, and the inverse
   map in `\label{app:jacobi_to_cauer}`
   is bijective once the port inductance scale `L_lead = L 0 > 0` is fixed.
2. For 0-indexed rungs `(L k, cap k)` without an extra input shunt capacitor, the exact diagonal
   entries in `\label{app:cauer_to_jacobi}` are `a 0 = (L 0 * cap 0)⁻¹` and
   `a n = (cap (n - 1) * L n)⁻¹ + (L n * cap n)⁻¹` for `1 ≤ n < N` (whereas
   `\label{eq:jacobi_diag_middle}`–`\label{eq:jacobi_diag_last}` shifted the rung index by `1`),
   and the off-diagonal entries match `\label{eq:jacobi_offdiag_alt}`,
   `b n = (cap (n - 1) * sqrt (L (n - 1) * L n))⁻¹` (whereas `\label{eq:jacobi_offdiag}` included
   an extraneous `(1 + C_{n+1}/C_n)⁻²` factor).
-/

public section

namespace Papers.arxiv_2601_04407

open Matrix
open scoped Matrix

noncomputable section

/-! ### Section 1: Cauer Type I to Jacobi Parameters and Cholesky Positivity -/

/-- Diagonal sequence `a_n` of the `N × N` Jacobi matrix associated with an `N`-rung Cauer Type I
ladder `(L, cap)`. -/
def cauerJacobiDiag {N : ℕ} (L cap : Fin N → ℝ) (n : ℕ) : ℝ :=
  if hn : n < N then
    if n = 0 then (L ⟨n, hn⟩ * cap ⟨n, hn⟩)⁻¹
    else (cap ⟨n - 1, by omega⟩ * L ⟨n, hn⟩)⁻¹ + (L ⟨n, hn⟩ * cap ⟨n, hn⟩)⁻¹
  else 0

theorem cauerJacobiDiag_apply {N : ℕ} (L cap : Fin N → ℝ) (n : ℕ) :
    cauerJacobiDiag L cap n =
      if hn : n < N then
        if n = 0 then (L ⟨n, hn⟩ * cap ⟨n, hn⟩)⁻¹
        else (cap ⟨n - 1, by omega⟩ * L ⟨n, hn⟩)⁻¹ + (L ⟨n, hn⟩ * cap ⟨n, hn⟩)⁻¹
      else 0 := by rfl

/-- Leading diagonal entry `a 0 = (L 0 * cap 0)⁻¹` for a nonempty Cauer Type I ladder. -/
theorem cauerJacobiDiag_zero {N : ℕ} [NeZero N] (L cap : Fin N → ℝ) :
    cauerJacobiDiag L cap 0 = (L 0 * cap 0)⁻¹ := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  simp [cauerJacobiDiag_apply, hN, show (⟨0, hN⟩ : Fin N) = 0 from rfl]

/-- Interior diagonal entry `a n = (cap (n - 1) * L n)⁻¹ + (L n * cap n)⁻¹` for `1 ≤ n < N`. -/
theorem cauerJacobiDiag_of_one_le {N : ℕ} (L cap : Fin N → ℝ) {n : ℕ}
    (h1 : 1 ≤ n) (hn : n < N) :
    cauerJacobiDiag L cap n =
      (cap ⟨n - 1, by omega⟩ * L ⟨n, hn⟩)⁻¹ + (L ⟨n, hn⟩ * cap ⟨n, hn⟩)⁻¹ := by
  simp [cauerJacobiDiag_apply, hn, show n ≠ 0 by omega]

/-- Off-diagonal sequence `b_n` (`1 ≤ n < N`) of the `N × N` Jacobi matrix associated with an
`N`-rung Cauer Type I ladder `(L, cap)`. -/
def cauerJacobiOffDiag {N : ℕ} (L cap : Fin N → ℝ) (n : ℕ) : ℝ :=
  if hn : 1 ≤ n ∧ n < N then
    (cap ⟨n - 1, by omega⟩ * Real.sqrt (L ⟨n - 1, by omega⟩ * L ⟨n, hn.2⟩))⁻¹
  else 0

theorem cauerJacobiOffDiag_apply {N : ℕ} (L cap : Fin N → ℝ) (n : ℕ) :
    cauerJacobiOffDiag L cap n =
      if hn : 1 ≤ n ∧ n < N then
        (cap ⟨n - 1, by omega⟩ * Real.sqrt (L ⟨n - 1, by omega⟩ * L ⟨n, hn.2⟩))⁻¹
      else 0 := by rfl

/-- Explicit formula for `cauerJacobiOffDiag` in the active band `1 ≤ n < N`. -/
theorem cauerJacobiOffDiag_of_one_le {N : ℕ} (L cap : Fin N → ℝ) {n : ℕ}
    (h1 : 1 ≤ n) (hn : n < N) :
    cauerJacobiOffDiag L cap n =
      (cap ⟨n - 1, by omega⟩ * Real.sqrt (L ⟨n - 1, by omega⟩ * L ⟨n, hn⟩))⁻¹ := by
  simp [cauerJacobiOffDiag_apply, h1, hn]

/-- Positive Cauer inductances and capacitances yield strictly positive Jacobi off-diagonals. -/
theorem isStrictJacobiParams_cauerJacobiOffDiag {N : ℕ} {L cap : Fin N → ℝ}
    (hL : ∀ k, 0 < L k) (hcap : ∀ k, 0 < cap k) :
    IsStrictJacobiParams (cauerJacobiOffDiag L cap) N := by
  rw [isStrictJacobiParams_iff]
  intro k hk1 hkN
  rw [cauerJacobiOffDiag_of_one_le L cap hk1 hkN]
  have h1 := hL ⟨k - 1, by omega⟩
  have h2 := hL ⟨k, hkN⟩
  have h3 := hcap ⟨k - 1, by omega⟩
  positivity

/-- Upper-bidiagonal Cholesky factor `B` of the Cauer Type I Jacobi matrix, with diagonal
`(sqrt (L k * cap k))⁻¹` and superdiagonal `(sqrt (cap k * L (k + 1)))⁻¹`. -/
def cauerBidiagFactor {N : ℕ} (L cap : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = j.1 then (Real.sqrt (L i * cap i))⁻¹
    else if i.1 + 1 = j.1 then (Real.sqrt (cap i * L j))⁻¹
    else 0

theorem cauerBidiagFactor_apply {N : ℕ} (L cap : Fin N → ℝ) (i j : Fin N) :
    cauerBidiagFactor L cap i j =
      if i.1 = j.1 then (Real.sqrt (L i * cap i))⁻¹
      else if i.1 + 1 = j.1 then (Real.sqrt (cap i * L j))⁻¹
      else 0 := by rfl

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

/-- Exact Cholesky factorization `Bᵀ * B = J` of the Cauer Type I Jacobi matrix. -/
theorem transpose_mul_cauerBidiagFactor {N : ℕ} {L cap : Fin N → ℝ}
    (hL : ∀ k, 0 < L k) (hcap : ∀ k, 0 < cap k) :
    (cauerBidiagFactor L cap)ᵀ * cauerBidiagFactor L cap =
      Polynomial.jacobiMatrix (cauerJacobiDiag L cap) (cauerJacobiOffDiag L cap) N := by
  ext j k
  rw [Matrix.mul_apply, Polynomial.jacobiMatrix_apply]
  simp only [Matrix.transpose_apply]
  by_cases hjk : j.1 = k.1
  · have heq : j = k := Fin.ext hjk; subst heq
    rw [ite_eq_left rfl]
    by_cases hj0 : j.1 = 0
    · rw [sum_fin_eq_single j fun i hi ↦ by
        rw [cauerBidiagFactor_eq_zero L cap (Fin.val_ne_of_ne hi) (by omega), zero_mul]]
      have : NeZero N := ⟨by omega⟩
      have hj_eq : j = 0 := Fin.ext hj0
      subst hj_eq
      rw [cauerBidiagFactor_diag, inv_sqrt_mul_self (mul_nonneg (hL 0).le (hcap 0).le),
        Fin.val_zero, cauerJacobiDiag_zero]
    · let jp : Fin N := ⟨j.1 - 1, by omega⟩
      have hjp : jp.1 + 1 = j.1 := by dsimp [jp]; omega
      rw [sum_fin_eq_add jp j (Fin.ne_of_val_ne (by dsimp [jp]; omega)) fun i hi1 hi2 ↦ by
        rw [cauerBidiagFactor_eq_zero L cap (Fin.val_ne_of_ne hi2)
          (fun h ↦ hi1 (Fin.ext (by dsimp [jp]; omega))), zero_mul]]
      rw [cauerBidiagFactor_succ L cap hjp, cauerBidiagFactor_diag,
        inv_sqrt_mul_self (mul_nonneg (hcap jp).le (hL j).le),
        inv_sqrt_mul_self (mul_nonneg (hL j).le (hcap j).le),
        cauerJacobiDiag_of_one_le L cap (by omega) j.2]
  · by_cases hsucc : j.1 + 1 = k.1
    · rw [ite_eq_right hjk, ite_eq_left hsucc, sum_fin_eq_single j fun i hi ↦ by
        by_cases hi1 : i.1 + 1 = j.1
        · rw [cauerBidiagFactor_eq_zero L cap (i := i) (j := k) (by omega) (by omega), mul_zero]
        · rw [cauerBidiagFactor_eq_zero L cap (i := i) (j := j) (Fin.val_ne_of_ne hi) hi1,
            zero_mul]]
      rw [cauerBidiagFactor_diag, cauerBidiagFactor_succ L cap hsucc,
        inv_sqrt_cauer_offdiag (hL j).le (hcap j).le,
        cauerJacobiOffDiag_of_one_le L cap (by omega) k.2]
      have hj_eq : (⟨k.1 - 1, by omega⟩ : Fin N) = j := Fin.ext (by simp; omega)
      rw [hj_eq]
    · by_cases hpred : k.1 + 1 = j.1
      · rw [ite_eq_right hjk, ite_eq_right hsucc, ite_eq_left hpred,
          sum_fin_eq_single k fun i hi ↦ by
            by_cases hi1 : i.1 + 1 = k.1
            · rw [cauerBidiagFactor_eq_zero L cap (i := i) (j := j) (by omega) (by omega), zero_mul]
            · rw [cauerBidiagFactor_eq_zero L cap (i := i) (j := k) (Fin.val_ne_of_ne hi) hi1,
                mul_zero]]
        rw [cauerBidiagFactor_succ L cap hpred, cauerBidiagFactor_diag, mul_comm,
          inv_sqrt_cauer_offdiag (hL k).le (hcap k).le,
          cauerJacobiOffDiag_of_one_le L cap (by omega) j.2]
        have hk_eq : (⟨j.1 - 1, by omega⟩ : Fin N) = k := Fin.ext (by simp; omega)
        rw [hk_eq]
      · rw [ite_eq_right hjk, ite_eq_right hsucc, ite_eq_right hpred]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        by_cases hij : i.1 = j.1
        · rw [cauerBidiagFactor_eq_zero L cap (i := i) (j := k) (by omega) (by omega), mul_zero]
        · by_cases hij1 : i.1 + 1 = j.1
          · rw [cauerBidiagFactor_eq_zero L cap (i := i) (j := k) (by omega) (by omega), mul_zero]
          · rw [cauerBidiagFactor_eq_zero L cap (i := i) (j := j) hij hij1, zero_mul]

private lemma mulVec_cauerBidiagFactor_injective {N : ℕ} {L cap : Fin N → ℝ}
    (hL : ∀ k, 0 < L k) (hcap : ∀ k, 0 < cap k) :
    Function.Injective (cauerBidiagFactor L cap).mulVec := by
  intro u v huv
  let w := u - v
  have hw0 : cauerBidiagFactor L cap *ᵥ w = 0 := by simp [w, mulVec_sub, huv]
  suffices h : ∀ d : ℕ, ∀ i : Fin N, N - 1 - i.1 = d → w i = 0 by
    ext i; exact sub_eq_zero.mp (h (N - 1 - i.1) i rfl)
  intro d
  induction d with
  | zero =>
    intro i hd
    have hrow := congrFun hw0 i
    rw [mulVec, dotProduct, sum_fin_eq_single i fun j hj ↦ by
      rw [cauerBidiagFactor_eq_zero L cap (Fin.val_ne_of_ne hj.symm)
        (by have := j.2; omega), zero_mul],
      cauerBidiagFactor_diag, Pi.zero_apply] at hrow
    exact (mul_eq_zero.mp hrow).resolve_left
      (inv_ne_zero (Real.sqrt_ne_zero'.mpr (mul_pos (hL i) (hcap i))))
  | succ d ih =>
    intro i hd
    let isucc : Fin N := ⟨i.1 + 1, by have := i.2; omega⟩
    have hw_succ : w isucc = 0 := ih isucc (by dsimp [isucc]; omega)
    have hrow := congrFun hw0 i
    rw [mulVec, dotProduct, sum_fin_eq_add i isucc (Fin.ne_of_val_ne (by dsimp [isucc]; omega))
      fun j hj1 hj2 ↦ by
        rw [cauerBidiagFactor_eq_zero L cap (Fin.val_ne_of_ne hj1.symm)
          (fun h ↦ hj2 (Fin.ext (by dsimp [isucc]; omega))), zero_mul],
      cauerBidiagFactor_diag, hw_succ, mul_zero, add_zero, Pi.zero_apply] at hrow
    exact (mul_eq_zero.mp hrow).resolve_left
      (inv_ne_zero (Real.sqrt_ne_zero'.mpr (mul_pos (hL i) (hcap i))))

/-- Positive definiteness of the Cauer Type I Jacobi matrix for positive `L` and `cap`. -/
theorem posDef_cauerJacobiMatrix {N : ℕ} {L cap : Fin N → ℝ}
    (hL : ∀ k, 0 < L k) (hcap : ∀ k, 0 < cap k) :
    (Polynomial.jacobiMatrix (cauerJacobiDiag L cap) (cauerJacobiOffDiag L cap) N).PosDef := by
  rw [← transpose_mul_cauerBidiagFactor hL hcap, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.PosDef.conjTranspose_mul_self _ (mulVec_cauerBidiagFactor_injective hL hcap)

/-- Positive definiteness of every trailing principal submatrix of the Cauer Type I Jacobi
matrix. -/
theorem posDef_cauerJacobiMatrix_trailing {N : ℕ} {L cap : Fin N → ℝ}
    (hL : ∀ k, 0 < L k) (hcap : ∀ k, 0 < cap k) (m : ℕ) :
    (Polynomial.jacobiMatrix (fun j ↦ cauerJacobiDiag L cap (j + m))
      (fun j ↦ cauerJacobiOffDiag L cap (j + m)) (N - m)).PosDef := by
  rw [← jacobiMatrix_submatrix_add]
  exact (posDef_cauerJacobiMatrix hL hcap).submatrix fun i j hij ↦ by
    have h := congrArg Fin.val hij; exact Fin.ext (by dsimp at h; omega)

/-- Strict positivity of all eigenvalues `eigenvaluesInc` of the Cauer Type I Jacobi matrix. -/
theorem cauerJacobiMatrix_eigenvaluesInc_pos {N : ℕ} {L cap : Fin N → ℝ}
    (hL : ∀ k, 0 < L k) (hcap : ∀ k, 0 < cap k) (k : Fin (Fintype.card (Fin N))) :
    0 < (Polynomial.jacobiMatrix_isHermitian
      (cauerJacobiDiag L cap) (cauerJacobiOffDiag L cap) N).eigenvaluesInc k := by
  set hJ := Polynomial.jacobiMatrix_isHermitian
    (cauerJacobiDiag L cap) (cauerJacobiOffDiag L cap) N
  rw [Matrix.IsHermitian.eigenvaluesInc_def]
  have heq : hJ.eigenvalues₀ k.rev =
      hJ.eigenvalues (Fintype.equivOfCardEq (Fintype.card_fin _) k.rev) := by
    simp [Matrix.IsHermitian.eigenvalues]
  rw [heq]
  exact (posDef_cauerJacobiMatrix hL hcap).eigenvalues_pos _

/-! ### Section 2: Exact Stieltjes Continued-Fraction Contraction -/

private lemma cauerJacobi_tail_cfDenom {m : ℕ} (L cap : Fin (m + 2) → ℝ) (z : ℂ) :
    jacobiCFDenom (fun j ↦ cauerJacobiDiag L cap (j + 1))
        (fun j ↦ cauerJacobiOffDiag L cap (j + 1)) (m + 1) z =
      jacobiCFDenom (cauerJacobiDiag (L ∘ Fin.succ) (cap ∘ Fin.succ))
        (cauerJacobiOffDiag (L ∘ Fin.succ) (cap ∘ Fin.succ)) (m + 1) z -
        (((cap 0 * L 1)⁻¹ : ℝ) : ℂ) := by
  set a' := cauerJacobiDiag (L ∘ Fin.succ) (cap ∘ Fin.succ)
  set b' := cauerJacobiOffDiag (L ∘ Fin.succ) (cap ∘ Fin.succ)
  rw [← jacobiCFDenom_shift_head a' b' (m + 1) (cap 0 * L 1)⁻¹ z (by omega)]
  refine jacobiCFDenom_congr (m + 1) z (fun k hk ↦ ?_) (fun k hk1 hk ↦ ?_)
  · by_cases hk0 : k = 0
    · subst hk0
      simp only [zero_add, ↓reduceIte]; dsimp only [a']
      rw [cauerJacobiDiag_of_one_le L cap le_rfl (by omega), cauerJacobiDiag_zero]
      have h0 : (⟨0, by omega⟩ : Fin (m + 2)) = 0 := rfl
      have h1 : (⟨1, by omega⟩ : Fin (m + 2)) = 1 := rfl
      have hs0 : (Fin.succ (0 : Fin (m + 1))) = 1 := rfl
      simp only [Function.comp_apply, h0, h1, hs0]; ring
    · simp only [hk0, ↓reduceIte]; dsimp only [a']
      rw [cauerJacobiDiag_of_one_le L cap (by omega) (by omega),
        cauerJacobiDiag_of_one_le _ _ (by omega) hk]
      have hp : (⟨k + 1 - 1, by omega⟩ : Fin (m + 2)) = Fin.succ ⟨k - 1, by omega⟩ :=
        Fin.ext (by simp; omega)
      have hc : (⟨k + 1, by omega⟩ : Fin (m + 2)) = Fin.succ ⟨k, hk⟩ := Fin.ext (by simp)
      simp only [Function.comp_apply, hp, hc]
  · dsimp only [b']
    rw [cauerJacobiOffDiag_of_one_le L cap (by omega) (by omega),
      cauerJacobiOffDiag_of_one_le _ _ hk1 hk]
    have hp : (⟨k + 1 - 1, by omega⟩ : Fin (m + 2)) = Fin.succ ⟨k - 1, by omega⟩ :=
      Fin.ext (by simp; omega)
    have hc : (⟨k + 1, by omega⟩ : Fin (m + 2)) = Fin.succ ⟨k, hk⟩ := Fin.ext (by simp)
    simp only [Function.comp_apply, hp, hc]

private lemma jacobiCFDenom_cauer_zero_shift {N : ℕ} [NeZero N] (L cap : Fin N → ℝ) (z : ℂ) :
    jacobiCFDenom
        (cauerJacobiDiag (fun j : Fin (N - 0) ↦ L ⟨j.1 + 0, by omega⟩)
          (fun j : Fin (N - 0) ↦ cap ⟨j.1 + 0, by omega⟩))
        (cauerJacobiOffDiag (fun j : Fin (N - 0) ↦ L ⟨j.1 + 0, by omega⟩)
          (fun j : Fin (N - 0) ↦ cap ⟨j.1 + 0, by omega⟩))
        (N - 0) z =
      jacobiCFDenom (cauerJacobiDiag L cap) (cauerJacobiOffDiag L cap) N z := by
  let L₀ : Fin (N - 0) → ℝ := fun j ↦ L ⟨j.1 + 0, by omega⟩
  let C₀ : Fin (N - 0) → ℝ := fun j ↦ cap ⟨j.1 + 0, by omega⟩
  refine (congrArg (jacobiCFDenom (cauerJacobiDiag L₀ C₀) (cauerJacobiOffDiag L₀ C₀) · z)
    (Nat.sub_zero N)).trans (jacobiCFDenom_congr N z (fun k hk ↦ ?_) (fun k hk1 hk ↦ ?_))
  · by_cases hk0 : k = 0
    · subst hk0
      have : NeZero (N - 0) := ⟨by rw [Nat.sub_zero]; exact NeZero.ne N⟩
      rw [cauerJacobiDiag_zero, cauerJacobiDiag_zero]; rfl
    · rw [cauerJacobiDiag_of_one_le _ _ (by omega) (by omega),
        cauerJacobiDiag_of_one_le L cap (by omega) hk]; rfl
  · rw [cauerJacobiOffDiag_of_one_le _ _ hk1 (by omega),
      cauerJacobiOffDiag_of_one_le L cap hk1 hk]; rfl

private lemma cauerJacobiDiag_tail_succ_eq {m : ℕ} (L cap : Fin (m + 2) → ℝ)
    (k j : ℕ) (hk : k < m + 1) (hj : j < m + 1 - k) :
    cauerJacobiDiag (fun r : Fin (m + 1 - k) ↦ (L ∘ Fin.succ) ⟨r.1 + k, by omega⟩)
        (fun r : Fin (m + 1 - k) ↦ (cap ∘ Fin.succ) ⟨r.1 + k, by omega⟩) j =
      cauerJacobiDiag (fun r : Fin (m + 2 - (k + 1)) ↦ L ⟨r.1 + (k + 1), by omega⟩)
        (fun r : Fin (m + 2 - (k + 1)) ↦ cap ⟨r.1 + (k + 1), by omega⟩) j := by
  by_cases hj0 : j = 0
  · subst hj0
    have : NeZero (m + 1 - k) := ⟨by omega⟩
    have : NeZero (m + 2 - (k + 1)) := ⟨by omega⟩
    rw [cauerJacobiDiag_zero, cauerJacobiDiag_zero]; rfl
  · rw [cauerJacobiDiag_of_one_le _ _ (by omega) hj,
      cauerJacobiDiag_of_one_le _ _ (by omega) (by omega)]
    have h1 : (⟨j - 1 + k, by omega⟩ : Fin (m + 1)).succ = ⟨j - 1 + (k + 1), by omega⟩ :=
      Fin.ext (by simp; omega)
    have h2 : (⟨j + k, by omega⟩ : Fin (m + 1)).succ = ⟨j + (k + 1), by omega⟩ :=
      Fin.ext (by simp; omega)
    simp only [Function.comp_apply, h1, h2]

private lemma cauerJacobiOffDiag_tail_succ_eq {m : ℕ} (L cap : Fin (m + 2) → ℝ)
    (k j : ℕ) (hk : k < m + 1) (hj1 : 1 ≤ j) (hj : j < m + 1 - k) :
    cauerJacobiOffDiag (fun r : Fin (m + 1 - k) ↦ (L ∘ Fin.succ) ⟨r.1 + k, by omega⟩)
        (fun r : Fin (m + 1 - k) ↦ (cap ∘ Fin.succ) ⟨r.1 + k, by omega⟩) j =
      cauerJacobiOffDiag (fun r : Fin (m + 2 - (k + 1)) ↦ L ⟨r.1 + (k + 1), by omega⟩)
        (fun r : Fin (m + 2 - (k + 1)) ↦ cap ⟨r.1 + (k + 1), by omega⟩) j := by
  rw [cauerJacobiOffDiag_of_one_le _ _ hj1 hj,
    cauerJacobiOffDiag_of_one_le _ _ hj1 (by omega)]
  have h1 : (⟨j - 1 + k, by omega⟩ : Fin (m + 1)).succ = ⟨j - 1 + (k + 1), by omega⟩ :=
    Fin.ext (by simp; omega)
  have h2 : (⟨j + k, by omega⟩ : Fin (m + 1)).succ = ⟨j + (k + 1), by omega⟩ :=
    Fin.ext (by simp; omega)
  simp only [Function.comp_apply, h1, h2]

/-- Exact Stieltjes continued-fraction contraction from an `N`-rung Cauer Type I ladder to
`jacobiCFDenom` at `z = -s ^ 2`. -/
theorem cauerTypeI_eq_inv_jacobiCFDenom :
    ∀ {N : ℕ} [NeZero N] {L cap : Fin N → ℝ} (_hL : ∀ k, 0 < L k) (_hcap : ∀ k, 0 < cap k)
      {s : ℂ} (_hs : s ≠ 0)
      (_hD_unshifted : ∀ k, k < N →
        jacobiCFDenom
          (cauerJacobiDiag (fun j : Fin (N - k) ↦ L ⟨j.1 + k, by omega⟩)
            (fun j : Fin (N - k) ↦ cap ⟨j.1 + k, by omega⟩))
          (cauerJacobiOffDiag (fun j : Fin (N - k) ↦ L ⟨j.1 + k, by omega⟩)
            (fun j : Fin (N - k) ↦ cap ⟨j.1 + k, by omega⟩))
          (N - k) (-s ^ 2) ≠ 0)
      (_hD_shifted : ∀ k, 1 ≤ k → k < N →
        jacobiCFDenom (fun j ↦ cauerJacobiDiag L cap (j + k))
          (fun j ↦ cauerJacobiOffDiag L cap (j + k)) (N - k) (-s ^ 2) ≠ 0),
      jacobiCFDenom (cauerJacobiDiag L cap) (cauerJacobiOffDiag L cap) N (-s ^ 2) ≠ 0 ∧
      -(L 0 : ℂ) * (cauerTypeI L cap s / s) =
        (jacobiCFDenom (cauerJacobiDiag L cap) (cauerJacobiOffDiag L cap) N (-s ^ 2))⁻¹
  | 0, _, _, _, _, _, _, _, _, _ => absurd rfl (NeZero.ne (0 : ℕ))
  | 1, _, L, cap, hL, hcap, s, hs, hD_unshifted, _ => by
    have hD0 : jacobiCFDenom (cauerJacobiDiag L cap) (cauerJacobiOffDiag L cap) 1 (-s ^ 2) ≠ 0 := by
      simpa only [jacobiCFDenom_cauer_zero_shift L cap (-s ^ 2)] using hD_unshifted 0 (by omega)
    refine ⟨hD0, ?_⟩
    rw [cauerTypeI_succ, cauerTypeI_zero, add_zero, jacobiCFDenom_one, cauerJacobiDiag_zero]
    have hL0 : (L 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hL 0).ne'
    have hC0 : (cap 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hcap 0).ne'
    have hden : s * (L 0 : ℂ) + (s * (cap 0 : ℂ))⁻¹ =
        -((L 0 : ℂ) / s) * (-s ^ 2 - (((L 0 * cap 0)⁻¹ : ℝ) : ℂ)) := by
      push_cast; field_simp [hs, hL0, hC0]; ring
    rw [hden, mul_inv]; field_simp [hs, hL0]
  | m + 2, _, L, cap, hL, hcap, s, hs, hD_unshifted, hD_shifted => by
    have hD0 : jacobiCFDenom (cauerJacobiDiag L cap) (cauerJacobiOffDiag L cap)
        (m + 2) (-s ^ 2) ≠ 0 := by
      simpa only [jacobiCFDenom_cauer_zero_shift L cap (-s ^ 2)] using hD_unshifted 0 (by omega)
    let L' : Fin (m + 1) → ℝ := L ∘ Fin.succ
    let cap' : Fin (m + 1) → ℝ := cap ∘ Fin.succ
    have hD_unshifted' : ∀ k, k < m + 1 →
        jacobiCFDenom
          (cauerJacobiDiag (fun j : Fin (m + 1 - k) ↦ L' ⟨j.1 + k, by omega⟩)
            (fun j : Fin (m + 1 - k) ↦ cap' ⟨j.1 + k, by omega⟩))
          (cauerJacobiOffDiag (fun j : Fin (m + 1 - k) ↦ L' ⟨j.1 + k, by omega⟩)
            (fun j : Fin (m + 1 - k) ↦ cap' ⟨j.1 + k, by omega⟩))
          (m + 1 - k) (-s ^ 2) ≠ 0 := fun k hk ↦ by
      let L'' : Fin (m + 1 - k) → ℝ := fun j ↦ L' ⟨j.1 + k, by omega⟩
      let cap'' : Fin (m + 1 - k) → ℝ := fun j ↦ cap' ⟨j.1 + k, by omega⟩
      have heq : jacobiCFDenom (cauerJacobiDiag L'' cap'') (cauerJacobiOffDiag L'' cap'')
            (m + 1 - k) (-s ^ 2) =
          jacobiCFDenom
            (cauerJacobiDiag (fun j : Fin (m + 2 - (k + 1)) ↦ L ⟨j.1 + (k + 1), by omega⟩)
              (fun j : Fin (m + 2 - (k + 1)) ↦ cap ⟨j.1 + (k + 1), by omega⟩))
            (cauerJacobiOffDiag (fun j : Fin (m + 2 - (k + 1)) ↦ L ⟨j.1 + (k + 1), by omega⟩)
              (fun j : Fin (m + 2 - (k + 1)) ↦ cap ⟨j.1 + (k + 1), by omega⟩))
            (m + 2 - (k + 1)) (-s ^ 2) := by
        refine (congrArg (jacobiCFDenom (cauerJacobiDiag L'' cap'')
            (cauerJacobiOffDiag L'' cap'') · (-s ^ 2)) (by omega)).trans
          (jacobiCFDenom_congr (m + 2 - (k + 1)) (-s ^ 2)
            (fun j hj ↦ cauerJacobiDiag_tail_succ_eq L cap k j hk (by omega))
            (fun j hj1 hj ↦ cauerJacobiOffDiag_tail_succ_eq L cap k j hk hj1 (by omega)))
      rw [heq]; exact hD_unshifted (k + 1) (by omega)
    have hD_shifted' : ∀ k, 1 ≤ k → k < m + 1 →
        jacobiCFDenom (fun j ↦ cauerJacobiDiag L' cap' (j + k))
          (fun j ↦ cauerJacobiOffDiag L' cap' (j + k)) (m + 1 - k) (-s ^ 2) ≠ 0 :=
      fun k hk1 hkm ↦ by
        have heq : jacobiCFDenom (fun j ↦ cauerJacobiDiag L' cap' (j + k))
              (fun j ↦ cauerJacobiOffDiag L' cap' (j + k)) (m + 1 - k) (-s ^ 2) =
            jacobiCFDenom (fun j ↦ cauerJacobiDiag L cap (j + (k + 1)))
              (fun j ↦ cauerJacobiOffDiag L cap (j + (k + 1))) (m + 2 - (k + 1)) (-s ^ 2) := by
          rw [show m + 1 - k = m + 2 - (k + 1) from by omega]
          refine jacobiCFDenom_congr (m + 2 - (k + 1)) (-s ^ 2) (fun j hj ↦ ?_)
            (fun j hj1 hj ↦ ?_)
          · rw [cauerJacobiDiag_of_one_le L' cap' (by omega) (by omega),
              cauerJacobiDiag_of_one_le L cap (by omega) (by omega)]
            have hp : (⟨j + k - 1, by omega⟩ : Fin (m + 1)).succ = ⟨j + (k + 1) - 1, by omega⟩ :=
              Fin.ext (by simp; omega)
            have hc : (⟨j + k, by omega⟩ : Fin (m + 1)).succ = ⟨j + (k + 1), by omega⟩ :=
              Fin.ext (by simp; omega)
            simp only [L', cap', Function.comp_apply, hp, hc]
          · rw [cauerJacobiOffDiag_of_one_le L' cap' (by omega) (by omega),
              cauerJacobiOffDiag_of_one_le L cap (by omega) (by omega)]
            have hp : (⟨j + k - 1, by omega⟩ : Fin (m + 1)).succ = ⟨j + (k + 1) - 1, by omega⟩ :=
              Fin.ext (by simp; omega)
            have hc : (⟨j + k, by omega⟩ : Fin (m + 1)).succ = ⟨j + (k + 1), by omega⟩ :=
              Fin.ext (by simp; omega)
            simp only [L', cap', Function.comp_apply, hp, hc]
        rw [heq]; exact hD_shifted (k + 1) (by omega) (by omega)
    obtain ⟨hD', hY'⟩ := cauerTypeI_eq_inv_jacobiCFDenom (L := L') (cap := cap')
      (fun k ↦ hL k.succ) (fun k ↦ hcap k.succ) hs hD_unshifted' hD_shifted'
    have hD1 : jacobiCFDenom (fun j ↦ cauerJacobiDiag L cap (j + 1))
        (fun j ↦ cauerJacobiOffDiag L cap (j + 1)) (m + 1) (-s ^ 2) ≠ 0 :=
      hD_shifted 1 le_rfl (by omega)
    set D' : ℂ := jacobiCFDenom (cauerJacobiDiag L' cap') (cauerJacobiOffDiag L' cap')
      (m + 1) (-s ^ 2)
    set D₁ : ℂ := jacobiCFDenom (fun j ↦ cauerJacobiDiag L cap (j + 1))
      (fun j ↦ cauerJacobiOffDiag L cap (j + 1)) (m + 1) (-s ^ 2)
    set D₀ : ℂ := jacobiCFDenom (cauerJacobiDiag L cap) (cauerJacobiOffDiag L cap)
      (m + 2) (-s ^ 2)
    have hD1_eq : D₁ = D' - (((cap 0 * L 1)⁻¹ : ℝ) : ℂ) := cauerJacobi_tail_cfDenom L cap (-s ^ 2)
    have hD'_eq : D' = D₁ + (((cap 0 * L 1)⁻¹ : ℝ) : ℂ) := by linear_combination -hD1_eq
    have hL0 : (L 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hL 0).ne'
    have hL1 : (L 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hL 1).ne'
    have hC0 : (cap 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hcap 0).ne'
    have hY'_val : cauerTypeI L' cap' s = -s / ((L 1 : ℂ) * D') := by
      have h := congrArg (fun x ↦ x * (-s / (L 1 : ℂ))) hY'
      change -(L 1 : ℂ) * (cauerTypeI L' cap' s / s) * (-s / (L 1 : ℂ)) =
        D'⁻¹ * (-s / (L 1 : ℂ)) at h
      have h1 : -(L 1 : ℂ) * (cauerTypeI L' cap' s / s) * (-s / (L 1 : ℂ)) =
          cauerTypeI L' cap' s := by field_simp [hs, hL1]
      rw [h1] at h; rw [h]; ring
    have hD0_eq : D₀ = -s ^ 2 - (((L 0 * cap 0)⁻¹ : ℝ) : ℂ) -
        (((cap 0 ^ 2 * L 0 * L 1)⁻¹ : ℝ) : ℂ) / D₁ := by
      dsimp only [D₀]
      rw [jacobiCFDenom_succ_succ, cauerJacobiDiag_zero,
        cauerJacobiOffDiag_of_one_le L cap le_rfl (by omega)]
      have h0 : (⟨1 - 1, by omega⟩ : Fin (m + 2)) = 0 := rfl
      have h1 : (⟨1, by omega⟩ : Fin (m + 2)) = 1 := rfl
      rw [h0, h1, show (((cap 0 * Real.sqrt (L 0 * L 1))⁻¹ : ℝ) : ℂ) ^ 2 =
          (((cap 0 ^ 2 * L 0 * L 1)⁻¹ : ℝ) : ℂ) by
        rw [← Complex.ofReal_pow, inv_pow, mul_pow, Real.sq_sqrt (mul_pos (hL 0) (hL 1)).le]
        congr 1; ring_nf]
    have hstep : s * (cap 0 : ℂ) + cauerTypeI L' cap' s = s * (cap 0 : ℂ) * D₁ / D' := by
      rw [hY'_val, hD1_eq]; push_cast; field_simp [hs, hL1, hC0, hD']; ring
    have hden : s * (L 0 : ℂ) + (s * (cap 0 : ℂ) + cauerTypeI L' cap' s)⁻¹ =
        -((L 0 : ℂ) / s) * D₀ := by
      rw [hstep, inv_div, hD0_eq, hD'_eq]; push_cast; field_simp [hs, hL0, hL1, hC0, hD1]; ring
    refine ⟨hD0, ?_⟩
    rw [cauerTypeI_succ]
    change -(L 0 : ℂ) *
        ((s * (L 0 : ℂ) + (s * (cap 0 : ℂ) + cauerTypeI L' cap' s)⁻¹)⁻¹ / s) = D₀⁻¹
    rw [hden]; field_simp [hs, hL0, hD0]

private lemma isUnit_neg_sq_smul_one_sub_jacobi_of_openRHP (a b : ℕ → ℝ) (n : ℕ)
    (hJ : (Polynomial.jacobiMatrix a b n).PosDef) {s : ℂ} (hs : s ∈ Complex.openRightHalfPlane) :
    IsUnit ((-s ^ 2) • (1 : Matrix (Fin n) (Fin n) ℂ) -
      (Polynomial.jacobiMatrix a b n).map Complex.ofReal) := by
  by_cases him : s.im = 0
  · have hre : 0 < s.re := Complex.mem_openRightHalfPlane_iff.mp hs
    have hs_eq : -s ^ 2 = ((-(s.re ^ 2) : ℝ) : ℂ) := by apply Complex.ext <;> simp [sq, him]
    rw [isUnit_smul_one_sub_jacobiMatrix_iff]
    intro k heq
    rw [hs_eq] at heq
    have hreal := Complex.ofReal_injective heq
    have hpos := hJ.eigenvalues_pos k
    nlinarith
  · have hsq_im : (-s ^ 2).im ≠ 0 := by
      simp only [Complex.neg_im, sq, Complex.mul_im]
      have hre : s.re ≠ 0 := (Complex.mem_openRightHalfPlane_iff.mp hs).ne'
      intro h0
      exact him ((mul_eq_zero.mp (by linarith)).resolve_left (mul_ne_zero two_ne_zero hre))
    exact isUnit_smul_one_sub_jacobiMatrix_of_im_ne_zero a b n hsq_im

private lemma cauerJacobiDiag_sub_tail_eq {N : ℕ} (L cap : Fin N → ℝ)
    {k m j : ℕ} (hk : k < N) (hm1 : 1 ≤ m) (hjm : j < N - k - m) :
    cauerJacobiDiag (fun r : Fin (N - k) ↦ L ⟨r.1 + k, by omega⟩)
        (fun r : Fin (N - k) ↦ cap ⟨r.1 + k, by omega⟩) (j + m) =
      cauerJacobiDiag L cap (j + (k + m)) := by
  rw [cauerJacobiDiag_of_one_le _ _ (by omega) (by omega),
    cauerJacobiDiag_of_one_le L cap (by omega) (by omega)]
  have h1 : (⟨j + m - 1 + k, by omega⟩ : Fin N) = ⟨j + (k + m) - 1, by omega⟩ :=
    Fin.ext (by simp; omega)
  have h2 : (⟨j + m + k, by omega⟩ : Fin N) = ⟨j + (k + m), by omega⟩ :=
    Fin.ext (by simp; omega)
  simp only [h1, h2]

private lemma cauerJacobiOffDiag_sub_tail_eq {N : ℕ} (L cap : Fin N → ℝ)
    {k m j : ℕ} (hk : k < N) (hm1 : 1 ≤ m) (hjm : j < N - k - m) (hj1 : 1 ≤ j) :
    cauerJacobiOffDiag (fun r : Fin (N - k) ↦ L ⟨r.1 + k, by omega⟩)
        (fun r : Fin (N - k) ↦ cap ⟨r.1 + k, by omega⟩) (j + m) =
      cauerJacobiOffDiag L cap (j + (k + m)) := by
  rw [cauerJacobiOffDiag_of_one_le _ _ (by omega) (by omega),
    cauerJacobiOffDiag_of_one_le L cap (by omega) (by omega)]
  have h1 : (⟨j + m - 1 + k, by omega⟩ : Fin N) = ⟨j + (k + m) - 1, by omega⟩ :=
    Fin.ext (by simp; omega)
  have h2 : (⟨j + m + k, by omega⟩ : Fin N) = ⟨j + (k + m), by omega⟩ :=
    Fin.ext (by simp; omega)
  simp only [h1, h2]

private lemma isUnit_sub_jacobi_congr {n₁ n₂ : ℕ} (hn : n₁ = n₂) {a₁ b₁ a₂ b₂ : ℕ → ℝ} (z : ℂ)
    (ha : ∀ i < n₁, a₁ i = a₂ i) (hb : ∀ i, 1 ≤ i → i < n₁ → b₁ i = b₂ i)
    (hu : IsUnit (z • (1 : Matrix (Fin n₂) (Fin n₂) ℂ) -
      (Polynomial.jacobiMatrix a₂ b₂ n₂).map Complex.ofReal)) :
    IsUnit (z • (1 : Matrix (Fin n₁) (Fin n₁) ℂ) -
      (Polynomial.jacobiMatrix a₁ b₁ n₁).map Complex.ofReal) := by
  subst hn
  have hJ : Polynomial.jacobiMatrix a₁ b₁ n₁ = Polynomial.jacobiMatrix a₂ b₂ n₁ := by
    ext i j; simp only [Polynomial.jacobiMatrix_apply]
    split_ifs with h0 h1 h2
    · exact ha _ i.2
    · exact hb _ (by omega) j.2
    · exact hb _ (by omega) i.2
    · rfl
  rwa [hJ]

private lemma cauerTypeI_eq_jacobiResolvent_of_isUnit {N : ℕ} [NeZero N] {L cap : Fin N → ℝ}
    (hL : ∀ k, 0 < L k) (hcap : ∀ k, 0 < cap k) {s : ℂ} (hs : s ≠ 0)
    (hu_shifted : ∀ k, k < N →
      IsUnit ((-s ^ 2) • (1 : Matrix (Fin (N - k)) (Fin (N - k)) ℂ) -
        (Polynomial.jacobiMatrix (fun j ↦ cauerJacobiDiag L cap (j + k))
          (fun j ↦ cauerJacobiOffDiag L cap (j + k)) (N - k)).map Complex.ofReal))
    (hu_unshifted : ∀ k, k < N →
      IsUnit ((-s ^ 2) • (1 : Matrix (Fin (N - k)) (Fin (N - k)) ℂ) -
        (Polynomial.jacobiMatrix
          (cauerJacobiDiag (fun j : Fin (N - k) ↦ L ⟨j.1 + k, by omega⟩)
            (fun j : Fin (N - k) ↦ cap ⟨j.1 + k, by omega⟩))
          (cauerJacobiOffDiag (fun j : Fin (N - k) ↦ L ⟨j.1 + k, by omega⟩)
            (fun j : Fin (N - k) ↦ cap ⟨j.1 + k, by omega⟩))
          (N - k)).map Complex.ofReal)) :
    -(L 0 : ℂ) * (cauerTypeI L cap s / s) =
      jacobiResolvent (cauerJacobiDiag L cap) (cauerJacobiOffDiag L cap) N (-s ^ 2) 0 0 := by
  have hD_unshifted : ∀ k, k < N →
      jacobiCFDenom
        (cauerJacobiDiag (fun j : Fin (N - k) ↦ L ⟨j.1 + k, by omega⟩)
          (fun j : Fin (N - k) ↦ cap ⟨j.1 + k, by omega⟩))
        (cauerJacobiOffDiag (fun j : Fin (N - k) ↦ L ⟨j.1 + k, by omega⟩)
          (fun j : Fin (N - k) ↦ cap ⟨j.1 + k, by omega⟩)) (N - k) (-s ^ 2) ≠ 0 := by
    intro k hk
    have : NeZero (N - k) := ⟨by omega⟩
    let Lk : Fin (N - k) → ℝ := fun j ↦ L ⟨j.1 + k, by omega⟩
    let capk : Fin (N - k) → ℝ := fun j ↦ cap ⟨j.1 + k, by omega⟩
    refine (jacobiResolvent_zero_zero_eq_inv_cfDenom (cauerJacobiDiag Lk capk)
      (cauerJacobiOffDiag Lk capk) fun m hm ↦ ?_).1
    cases m with
    | zero => exact hu_unshifted k hk
    | succ m' =>
      exact isUnit_sub_jacobi_congr (by omega) (-s ^ 2)
        (fun i hi ↦ cauerJacobiDiag_sub_tail_eq L cap hk (by omega) hi)
        (fun i hi1 hi ↦ cauerJacobiOffDiag_sub_tail_eq L cap hk (by omega) hi hi1)
        (hu_shifted (k + (m' + 1)) (by omega))
  have hD_shifted : ∀ k, 1 ≤ k → k < N →
      jacobiCFDenom (fun j ↦ cauerJacobiDiag L cap (j + k))
        (fun j ↦ cauerJacobiOffDiag L cap (j + k)) (N - k) (-s ^ 2) ≠ 0 := by
    intro k hk1 hkN
    have : NeZero (N - k) := ⟨by omega⟩
    refine (jacobiResolvent_zero_zero_eq_inv_cfDenom (fun j ↦ cauerJacobiDiag L cap (j + k))
      (fun j ↦ cauerJacobiOffDiag L cap (j + k)) fun m hm ↦ ?_).1
    exact isUnit_sub_jacobi_congr (by omega) (-s ^ 2)
      (fun i _ ↦ by rw [add_assoc, add_comm m k])
      (fun i _ _ ↦ by rw [add_assoc, add_comm m k])
      (hu_shifted (k + m) (by omega))
  exact (cauerTypeI_eq_inv_jacobiCFDenom hL hcap hs hD_unshifted hD_shifted).2.trans
    (jacobiResolvent_zero_zero_eq_inv_cfDenom
      (cauerJacobiDiag L cap) (cauerJacobiOffDiag L cap) hu_shifted).2.symm

/-- Contraction from `cauerTypeI` to the `(0, 0)` Jacobi resolvent at `z = -s ^ 2` on the entire
open right half-plane `Complex.openRightHalfPlane`. -/
theorem cauerTypeI_eq_jacobiResolvent_on_openRHP {N : ℕ} [NeZero N] {L cap : Fin N → ℝ}
    (hL : ∀ k, 0 < L k) (hcap : ∀ k, 0 < cap k) {s : ℂ} (hs : s ∈ Complex.openRightHalfPlane) :
    -(L 0 : ℂ) * (cauerTypeI L cap s / s) =
      jacobiResolvent (cauerJacobiDiag L cap) (cauerJacobiOffDiag L cap) N (-s ^ 2) 0 0 :=
  cauerTypeI_eq_jacobiResolvent_of_isUnit hL hcap
    (fun h ↦ (Complex.mem_openRightHalfPlane_iff.mp hs).ne' (by simp [h]))
    (fun k _ ↦ isUnit_neg_sq_smul_one_sub_jacobi_of_openRHP _ _ (N - k)
      (posDef_cauerJacobiMatrix_trailing hL hcap k) hs)
    (fun k _ ↦ isUnit_neg_sq_smul_one_sub_jacobi_of_openRHP _ _ (N - k)
      (posDef_cauerJacobiMatrix (fun j ↦ hL _) (fun j ↦ hcap _)) hs)

/-- Contraction from `cauerTypeI` to the `(0, 0)` Jacobi resolvent along the imaginary axis
`s = I * ω` (`ω ≠ 0`) away from the poles of the shifted and unshifted Jacobi submatrices. -/
theorem cauerTypeI_imagAxis_eq_jacobiResolvent {N : ℕ} [NeZero N] {L cap : Fin N → ℝ}
    (hL : ∀ k, 0 < L k) (hcap : ∀ k, 0 < cap k) {ω : ℝ} (hω : ω ≠ 0)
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
    -(L 0 : ℂ) * (cauerTypeI L cap (Complex.I * (ω : ℂ)) / (Complex.I * (ω : ℂ))) =
      jacobiResolvent (cauerJacobiDiag L cap) (cauerJacobiOffDiag L cap) N ((ω : ℂ) ^ 2) 0 0 := by
  have hsq : -(Complex.I * (ω : ℂ)) ^ 2 = (ω : ℂ) ^ 2 := by ring_nf; simp [Complex.I_sq]
  rw [← hsq]
  exact cauerTypeI_eq_jacobiResolvent_of_isUnit hL hcap
    (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω))
    (fun k hk ↦ hsq ▸ hu_shifted k hk) (fun k hk ↦ hsq ▸ hu_unshifted k hk)

/-! ### Section 3: Inverse Mapping (Jacobi Matrix to Cauer Ladder) -/

/-- Schur-complement / Stieltjes Cholesky pivots `d_0 = a_0`, `d_{k+1} = a_{k+1} - b_{k+1}^2 / d_k`
of a Jacobi matrix `(a, b)`. -/
def jacobiCholeskyPivot (a b : ℕ → ℝ) : ℕ → ℝ
  | 0 => a 0
  | k + 1 => a (k + 1) - (b (k + 1)) ^ 2 / jacobiCholeskyPivot a b k

@[simp]
theorem jacobiCholeskyPivot_zero (a b : ℕ → ℝ) : jacobiCholeskyPivot a b 0 = a 0 := by rfl

@[simp]
theorem jacobiCholeskyPivot_succ (a b : ℕ → ℝ) (k : ℕ) :
    jacobiCholeskyPivot a b (k + 1) = a (k + 1) - (b (k + 1)) ^ 2 / jacobiCholeskyPivot a b k := by
  rfl

private lemma exists_cholesky_test_vec (a b : ℕ → ℝ) (N : ℕ) :
    ∀ m (hm : m < N), (∀ j < m, 0 < jacobiCholeskyPivot a b j) →
      ∃ v : Fin N → ℝ, v ⟨m, hm⟩ = 1 ∧ (∀ i : Fin N, m < i.1 → v i = 0) ∧
        (∀ i : Fin N, i.1 < m → (Polynomial.jacobiMatrix a b N *ᵥ v) i = 0) ∧
        (Polynomial.jacobiMatrix a b N *ᵥ v) ⟨m, hm⟩ = jacobiCholeskyPivot a b m
  | 0, hm, _ => by
    refine ⟨Pi.single ⟨0, hm⟩ 1, by simp, fun i hi ↦ ?_, fun i hi ↦ absurd hi (by omega), ?_⟩
    · simp [Fin.ext_iff, show i.1 ≠ 0 by omega]
    · rw [jacobiMatrix_mulVec_apply, dite_eq_right (by simp)]
      simp only [Pi.single_apply, ↓reduceIte, mul_one, zero_add]
      by_cases h1 : 1 < N
      · rw [dite_eq_left h1]
        simp [Fin.ext_iff, jacobiCholeskyPivot_zero]
      · rw [dite_eq_right h1, add_zero, jacobiCholeskyPivot_zero]
  | k + 1, hk1, hd => by
    have hk : k < N := by omega
    obtain ⟨u, hu1, hu_hi, hu_lo, huk⟩ :=
      exists_cholesky_test_vec a b N k hk fun j hj ↦ hd j (by omega)
    have hdk : 0 < jacobiCholeskyPivot a b k := hd k (Nat.lt_succ_self k)
    let α : ℝ := -b (k + 1) / jacobiCholeskyPivot a b k
    let e : Fin N → ℝ := Pi.single ⟨k + 1, hk1⟩ 1
    let v : Fin N → ℝ := e + α • u
    have hJv : ∀ i : Fin N, (Polynomial.jacobiMatrix a b N *ᵥ v) i =
        Polynomial.jacobiMatrix a b N i ⟨k + 1, hk1⟩ +
          α * (Polynomial.jacobiMatrix a b N *ᵥ u) i := fun i ↦ by
      have hmul : Polynomial.jacobiMatrix a b N *ᵥ v =
          Polynomial.jacobiMatrix a b N *ᵥ e + α • (Polynomial.jacobiMatrix a b N *ᵥ u) := by
        simp only [v, Matrix.mulVec_add, Matrix.mulVec_smul]
      rw [hmul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      congr 1
      simp only [e, mulVec, dotProduct, Pi.single_apply]
      rw [Finset.sum_eq_single ⟨k + 1, hk1⟩ (fun j _ hj ↦ by simp [hj]) (by simp)]
      simp
    refine ⟨v, ?_, ?_, ?_, ?_⟩
    · simp only [v, e, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, ↓reduceIte,
        hu_hi ⟨k + 1, hk1⟩ (by simp), mul_zero, add_zero]
    · intro i hi
      have hne : i ≠ ⟨k + 1, hk1⟩ := Fin.ne_of_val_ne (by simp; omega)
      simp only [v, e, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, hne, ↓reduceIte,
        hu_hi i (by omega), mul_zero, add_zero]
    · intro i hi
      rw [hJv i]
      by_cases hik : i.1 < k
      · have hJ0 : Polynomial.jacobiMatrix a b N i ⟨k + 1, hk1⟩ = 0 :=
          Polynomial.jacobiMatrix_apply_eq_zero a b (by simp; omega) (by simp; omega)
            (by simp; omega)
        rw [hJ0, hu_lo i hik, mul_zero, add_zero]
      · have heq : i = ⟨k, hk⟩ := Fin.ext (show i.1 = k by omega)
        subst heq
        rw [Polynomial.jacobiMatrix_apply_succ_right a b (by simp), huk]
        dsimp [α]; field_simp [hdk.ne']; ring
    · rw [hJv ⟨k + 1, hk1⟩, Polynomial.jacobiMatrix_apply_diag]
      have hJu : (Polynomial.jacobiMatrix a b N *ᵥ u) ⟨k + 1, hk1⟩ = b (k + 1) := by
        rw [jacobiMatrix_mulVec_apply, dite_eq_left (by simp)]
        have h0 : (⟨k + 1 - 1, by omega⟩ : Fin N) = ⟨k, hk⟩ := Fin.ext (by simp)
        rw [h0, hu1, hu_hi ⟨k + 1, hk1⟩ (by simp), mul_one, mul_zero, add_zero]
        split_ifs with h2
        · simp [hu_hi ⟨k + 2, h2⟩ (by simp)]
        · simp
      rw [hJu, jacobiCholeskyPivot_succ]
      dsimp [α]; ring

/-- Every Cholesky pivot `jacobiCholeskyPivot a b k` (`k < N`) of a positive-definite Jacobi
matrix is strictly positive. -/
theorem jacobiCholeskyPivot_pos {a b : ℕ → ℝ} {N : ℕ}
    (hJ : (Polynomial.jacobiMatrix a b N).PosDef) :
    ∀ k < N, 0 < jacobiCholeskyPivot a b k := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    obtain ⟨v, hv1, hv_hi, hv_lo, hvk⟩ :=
      exists_cholesky_test_vec a b N k hk fun j hj ↦ ih j hj (by omega)
    have hv0 : v ≠ 0 := fun h ↦ by simp [h] at hv1
    have hpos := hJ.dotProduct_mulVec_pos hv0
    have hdot : star v ⬝ᵥ (Polynomial.jacobiMatrix a b N *ᵥ v) = jacobiCholeskyPivot a b k := by
      rw [star_trivial, dotProduct, Finset.sum_eq_single ⟨k, hk⟩]
      · rw [hv1, hvk, one_mul]
      · intro i _ hi
        rcases lt_trichotomy i.1 k with hlt | heq | hgt
        · rw [hv_lo i hlt, mul_zero]
        · exact absurd (Fin.ext heq) hi
        · rw [hv_hi i hgt, zero_mul]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    rwa [hdot] at hpos

/-- Recursive inductance sequence `L_k` reconstructed from Jacobi parameters `(a, b)` and leading
port inductance `L_lead`. -/
def jacobiToCauerLSeq (a b : ℕ → ℝ) (L_lead : ℝ) : ℕ → ℝ
  | 0 => L_lead
  | k + 1 => jacobiToCauerLSeq a b L_lead k *
      (jacobiCholeskyPivot a b k) ^ 2 / (b (k + 1)) ^ 2

@[simp]
theorem jacobiToCauerLSeq_zero (a b : ℕ → ℝ) (L_lead : ℝ) :
    jacobiToCauerLSeq a b L_lead 0 = L_lead := by rfl

@[simp]
theorem jacobiToCauerLSeq_succ (a b : ℕ → ℝ) (L_lead : ℝ) (k : ℕ) :
    jacobiToCauerLSeq a b L_lead (k + 1) = jacobiToCauerLSeq a b L_lead k *
      (jacobiCholeskyPivot a b k) ^ 2 / (b (k + 1)) ^ 2 := by rfl

/-- Cauer Type I rung inductances reconstructed from `(a, b)` and leading inductance `L_lead`. -/
def jacobiToCauerL {N : ℕ} (a b : ℕ → ℝ) (L_lead : ℝ) (k : Fin N) : ℝ :=
  jacobiToCauerLSeq a b L_lead k.1

theorem jacobiToCauerL_apply {N : ℕ} (a b : ℕ → ℝ) (L_lead : ℝ) (k : Fin N) :
    jacobiToCauerL a b L_lead k = jacobiToCauerLSeq a b L_lead k.1 := by rfl

/-- Cauer Type I rung capacitances reconstructed from `(a, b)` and leading inductance `L_lead`. -/
def jacobiToCauerCap {N : ℕ} (a b : ℕ → ℝ) (L_lead : ℝ) (k : Fin N) : ℝ :=
  (jacobiToCauerLSeq a b L_lead k.1 * jacobiCholeskyPivot a b k.1)⁻¹

theorem jacobiToCauerCap_apply {N : ℕ} (a b : ℕ → ℝ) (L_lead : ℝ) (k : Fin N) :
    jacobiToCauerCap a b L_lead k =
      (jacobiToCauerLSeq a b L_lead k.1 * jacobiCholeskyPivot a b k.1)⁻¹ := by rfl

private lemma jacobiToCauerLSeq_pos {a b : ℕ → ℝ} {N : ℕ} {L_lead : ℝ} (hL : 0 < L_lead)
    (hJ : (Polynomial.jacobiMatrix a b N).PosDef) (hb : IsStrictJacobiParams b N) :
    ∀ k < N, 0 < jacobiToCauerLSeq a b L_lead k
  | 0, _ => hL
  | k + 1, hk => by
    have hk_pos := jacobiToCauerLSeq_pos hL hJ hb k (by omega)
    have hd_pos := jacobiCholeskyPivot_pos hJ k (by omega)
    have hb_pos := (isStrictJacobiParams_iff b N).mp hb (k + 1) (by omega) hk
    rw [jacobiToCauerLSeq_succ]
    positivity

/-- Positivity of reconstructed Cauer inductances for positive-definite strict Jacobi matrices. -/
theorem jacobiToCauerL_pos {a b : ℕ → ℝ} {N : ℕ} {L_lead : ℝ} (hL : 0 < L_lead)
    (hJ : (Polynomial.jacobiMatrix a b N).PosDef) (hb : IsStrictJacobiParams b N)
    (k : Fin N) : 0 < jacobiToCauerL a b L_lead k :=
  jacobiToCauerLSeq_pos hL hJ hb k.1 k.2

/-- Positivity of reconstructed Cauer capacitances for positive-definite strict Jacobi matrices. -/
theorem jacobiToCauerCap_pos {a b : ℕ → ℝ} {N : ℕ} {L_lead : ℝ} (hL : 0 < L_lead)
    (hJ : (Polynomial.jacobiMatrix a b N).PosDef) (hb : IsStrictJacobiParams b N)
    (k : Fin N) : 0 < jacobiToCauerCap a b L_lead k := by
  rw [jacobiToCauerCap_apply]
  exact inv_pos.mpr (mul_pos (jacobiToCauerLSeq_pos hL hJ hb k.1 k.2)
    (jacobiCholeskyPivot_pos hJ k.1 k.2))

private lemma cauer_jacobiCholeskyPivot_eq {N : ℕ} {L cap : Fin N → ℝ}
    (hL : ∀ k, 0 < L k) (hcap : ∀ k, 0 < cap k) :
    ∀ k (hk : k < N),
      jacobiCholeskyPivot (cauerJacobiDiag L cap) (cauerJacobiOffDiag L cap) k =
        (L ⟨k, hk⟩ * cap ⟨k, hk⟩)⁻¹
  | 0, hk => by
    have : NeZero N := ⟨by omega⟩
    rw [jacobiCholeskyPivot_zero, cauerJacobiDiag_zero]; rfl
  | k + 1, hk => by
    have hk' : k < N := by omega
    have ih := cauer_jacobiCholeskyPivot_eq hL hcap k hk'
    rw [jacobiCholeskyPivot_succ, ih, cauerJacobiDiag_of_one_le L cap (by omega) hk,
      cauerJacobiOffDiag_of_one_le L cap (by omega) hk]
    have hL0 : L ⟨k, hk'⟩ ≠ 0 := (hL _).ne'
    have hL1 : L ⟨k + 1, hk⟩ ≠ 0 := (hL _).ne'
    have hC0 : cap ⟨k, hk'⟩ ≠ 0 := (hcap _).ne'
    have hC1 : cap ⟨k + 1, hk⟩ ≠ 0 := (hcap _).ne'
    have hsq : Real.sqrt (L ⟨k, hk'⟩ * L ⟨k + 1, hk⟩) ^ 2 = L ⟨k, hk'⟩ * L ⟨k + 1, hk⟩ :=
      Real.sq_sqrt (mul_pos (hL _) (hL _)).le
    have hsub : (⟨k + 1 - 1, by omega⟩ : Fin N) = ⟨k, hk'⟩ := Fin.ext (by simp)
    rw [hsub, inv_pow, mul_pow, hsq]
    field_simp [hL0, hL1, hC0, hC1]
    ring

private lemma cauer_jacobiToCauerLSeq_eq {N : ℕ} [NeZero N] {L cap : Fin N → ℝ}
    (hL : ∀ k, 0 < L k) (hcap : ∀ k, 0 < cap k) :
    ∀ k (hk : k < N),
      jacobiToCauerLSeq (cauerJacobiDiag L cap) (cauerJacobiOffDiag L cap) (L 0) k = L ⟨k, hk⟩
  | 0, hk => by
    rw [jacobiToCauerLSeq_zero]
    exact congrArg L (Fin.ext rfl)
  | k + 1, hk => by
    have hk' : k < N := by omega
    rw [jacobiToCauerLSeq_succ, cauer_jacobiToCauerLSeq_eq hL hcap k hk',
      cauer_jacobiCholeskyPivot_eq hL hcap k hk',
      cauerJacobiOffDiag_of_one_le L cap (by omega) hk]
    have hsub : (⟨k + 1 - 1, by omega⟩ : Fin N) = ⟨k, hk'⟩ := Fin.ext (by simp)
    have hsq : Real.sqrt (L ⟨k, hk'⟩ * L ⟨k + 1, hk⟩) ^ 2 = L ⟨k, hk'⟩ * L ⟨k + 1, hk⟩ :=
      Real.sq_sqrt (mul_pos (hL _) (hL _)).le
    have hL0 : L ⟨k, hk'⟩ ≠ 0 := (hL _).ne'
    have hL1 : L ⟨k + 1, hk⟩ ≠ 0 := (hL _).ne'
    have hC0 : cap ⟨k, hk'⟩ ≠ 0 := (hcap _).ne'
    simp only [hsub, inv_pow, mul_pow, hsq]
    field_simp [hL0, hL1, hC0]

/-- Left inverse of the Cauer-to-Jacobi correspondence given leading port inductance `L 0`. -/
theorem jacobiToCauer_of_cauer {N : ℕ} [NeZero N] {L cap : Fin N → ℝ}
    (hL : ∀ k, 0 < L k) (hcap : ∀ k, 0 < cap k) :
    jacobiToCauerL (cauerJacobiDiag L cap) (cauerJacobiOffDiag L cap) (L 0) = L ∧
      jacobiToCauerCap (cauerJacobiDiag L cap) (cauerJacobiOffDiag L cap) (L 0) = cap := by
  refine ⟨funext fun k ↦ ?_, funext fun k ↦ ?_⟩
  · exact cauer_jacobiToCauerLSeq_eq hL hcap k.1 k.2
  · rw [jacobiToCauerCap_apply, cauer_jacobiToCauerLSeq_eq hL hcap k.1 k.2,
      cauer_jacobiCholeskyPivot_eq hL hcap k.1 k.2]
    have hLk : L k ≠ 0 := (hL k).ne'
    have hCk : cap k ≠ 0 := (hcap k).ne'
    field_simp [hLk, hCk]

/-- Right inverse of the Cauer-to-Jacobi correspondence for positive-definite strict Jacobi
matrices. -/
theorem cauerJacobi_of_jacobiToCauer {N : ℕ} {a b : ℕ → ℝ} {L_lead : ℝ}
    (hL : 0 < L_lead) (hJ : (Polynomial.jacobiMatrix a b N).PosDef)
    (hb : IsStrictJacobiParams b N) :
    (∀ k < N, cauerJacobiDiag (N := N) (jacobiToCauerL a b L_lead)
        (jacobiToCauerCap a b L_lead) k = a k) ∧
      (∀ k, 1 ≤ k → k < N → cauerJacobiOffDiag (N := N) (jacobiToCauerL a b L_lead)
        (jacobiToCauerCap a b L_lead) k = b k) := by
  let L' : Fin N → ℝ := jacobiToCauerL a b L_lead
  let C' : Fin N → ℝ := jacobiToCauerCap a b L_lead
  refine ⟨fun k hk ↦ ?_, fun k hk1 hk ↦ ?_⟩
  · cases k with
    | zero =>
      have : NeZero N := ⟨by omega⟩
      rw [cauerJacobiDiag_zero]
      simp only [jacobiToCauerL_apply, jacobiToCauerCap_apply, Fin.val_zero,
        jacobiToCauerLSeq_zero, jacobiCholeskyPivot_zero]
      have ha0 : 0 < a 0 := by simpa using jacobiCholeskyPivot_pos hJ 0 hk
      field_simp [hL.ne', ha0.ne']
    | succ m =>
      rw [cauerJacobiDiag_of_one_le L' C' (by omega) hk]
      have hm : m < N := by omega
      have hsub : (⟨m + 1 - 1, by omega⟩ : Fin N) = ⟨m, hm⟩ := Fin.ext (by simp)
      rw [hsub]
      simp only [L', C', jacobiToCauerL_apply, jacobiToCauerCap_apply, jacobiToCauerLSeq_succ,
        jacobiCholeskyPivot_succ]
      have hLm : jacobiToCauerLSeq a b L_lead m ≠ 0 :=
        (jacobiToCauerLSeq_pos hL hJ hb m hm).ne'
      have hdm : jacobiCholeskyPivot a b m ≠ 0 := (jacobiCholeskyPivot_pos hJ m hm).ne'
      have hdm1 : jacobiCholeskyPivot a b (m + 1) ≠ 0 := (jacobiCholeskyPivot_pos hJ (m + 1) hk).ne'
      have hbm1 : b (m + 1) ≠ 0 := ((isStrictJacobiParams_iff b N).mp hb (m + 1) (by omega) hk).ne'
      rw [jacobiCholeskyPivot_succ] at hdm1
      field_simp [hLm, hdm, hdm1, hbm1]
      ring
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [cauerJacobiOffDiag_of_one_le L' C' hk1 hk]
    have hm : m < N := by omega
    have hsub : (⟨m + 1 - 1, by omega⟩ : Fin N) = ⟨m, hm⟩ := Fin.ext (by simp)
    rw [hsub]
    simp only [L', C', jacobiToCauerL_apply, jacobiToCauerCap_apply, jacobiToCauerLSeq_succ]
    have hLm_pos : 0 < jacobiToCauerLSeq a b L_lead m := jacobiToCauerLSeq_pos hL hJ hb m hm
    have hdm_pos : 0 < jacobiCholeskyPivot a b m := jacobiCholeskyPivot_pos hJ m hm
    have hbm1_pos : 0 < b (m + 1) := (isStrictJacobiParams_iff b N).mp hb (m + 1) hk1 hk
    have hsq_eq : jacobiToCauerLSeq a b L_lead m *
        (jacobiToCauerLSeq a b L_lead m * jacobiCholeskyPivot a b m ^ 2 / b (m + 1) ^ 2) =
        (jacobiToCauerLSeq a b L_lead m * jacobiCholeskyPivot a b m / b (m + 1)) ^ 2 := by ring
    rw [hsq_eq, Real.sqrt_sq (by positivity)]
    field_simp [hLm_pos.ne', hdm_pos.ne', hbm1_pos.ne']

end

end Papers.arxiv_2601_04407

end
