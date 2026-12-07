module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shota Kawakami, Daisuke Takahashi,
   "Improved Scaling for Fast Mode of Ozaki Scheme II", arXiv:2606.29129 (v2),
   https://arxiv.org/abs/2606.29129. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_29129.OzakiScheme

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theoretical Analysis of Limitations in Fast Mode Scaling

This module formalizes Section 3.1 of Kawakami and Takahashi, *Improved
Scaling for Fast Mode of Ozaki Scheme II* (`arXiv:2606.29129v2`). We prove the exact effective
precision formula for fast mode scaling, demonstrate its lack of scale invariance under dyadic
scalings `A = 2^s • Â`, prove that for all-ones matrices `Â = 1` and `α ≤ k^(-1/2)` the scaled
integer product entries equal `k * 2^(2 * ⌊P'_{fast} - 1⌋)` and violate the CRT uniqueness
condition for sufficiently large `k`, and verify the concrete `N = 20` GEMMul8 moduli family
(`k ∈ {1024, 16384}`).

## Main declarations

- `Papers.arxiv_2606_29129.effectivePrecision_fastModeMu`.
- `Papers.arxiv_2606_29129.IsScaleInvariantScaling`,
  `Papers.arxiv_2606_29129.IsEffectivePrecisionScaleInvariant`.
- `Papers.arxiv_2606_29129.effectivePrecision_fastModeMu_zpow_smul`,
  `Papers.arxiv_2606_29129.fastMode_not_scaleInvariant`.
- `Papers.arxiv_2606_29129.allOnesMatrix`,
  `Papers.arxiv_2606_29129.fastMode_allOnes_scaled_prod_entry`,
  `Papers.arxiv_2606_29129.fastMode_allOnes_crt_failure`.
- `Papers.arxiv_2606_29129.gemmul8Moduli20`,
  `Papers.arxiv_2606_29129.gemmul8Moduli20_pairwise_coprime`,
  `Papers.arxiv_2606_29129.gemmul8Moduli20_allOnes_crt_failure_1024`,
  `Papers.arxiv_2606_29129.gemmul8Moduli20_allOnes_crt_failure_16384`.

## Source correspondence

- Section 3.1:
  - Effective bit width: `effectivePrecision_fastModeMu`.
  - Scale invariance: `IsScaleInvariantScaling`,
    `IsEffectivePrecisionScaleInvariant`.
  - Scaled precision formula (Equation (13)) and failure of scale
    invariance: `effectivePrecision_fastModeMu_zpow_smul`,
    `fastMode_not_scaleInvariant`.
  - All-ones CRT failure analysis: `allOnesMatrix`,
    `fastMode_allOnes_scaled_prod_entry`, `fastMode_allOnes_crt_failure`.
  - Concrete `N = 20` moduli (Equation (14), Fig. 1):
    `gemmul8Moduli20`, `gemmul8Moduli20_pairwise_coprime`,
    `gemmul8Moduli20_allOnes_crt_failure_1024`, `gemmul8Moduli20_allOnes_crt_failure_16384`.
-/

public section

namespace Papers.arxiv_2606_29129

open FloatingPoint Function Matrix

/-! ### Effective precision and scale invariance predicates -/

section ScaleInvariance

/-- A row-scaling rule `μ` is scale-invariant if the scaled integer matrix
`A' = trunc(diag(μ(α Â)) (α Â))` is independent of dyadic scaling `α = 2^s` (`s ∈ ℤ`). -/
def IsScaleInvariantScaling {m k : Type*}
    (μ : Matrix m k ℝ → m → ℝ) : Prop :=
  ∀ (Ahat : Matrix m k ℝ) (s₀ s₁ : ℤ),
    os2ScaleLeft (μ ((2 : ℝ) ^ s₀ • Ahat)) ((2 : ℝ) ^ s₀ • Ahat) =
      os2ScaleLeft (μ ((2 : ℝ) ^ s₁ • Ahat)) ((2 : ℝ) ^ s₁ • Ahat)

theorem isScaleInvariantScaling_def {m k : Type*}
    (μ : Matrix m k ℝ → m → ℝ) :
    IsScaleInvariantScaling μ =
      ∀ (Ahat : Matrix m k ℝ) (s₀ s₁ : ℤ),
        os2ScaleLeft (μ ((2 : ℝ) ^ s₀ • Ahat)) ((2 : ℝ) ^ s₀ • Ahat) =
          os2ScaleLeft (μ ((2 : ℝ) ^ s₁ • Ahat)) ((2 : ℝ) ^ s₁ • Ahat) := by rfl

/-- A row-scaling rule `μ` has scale-invariant effective precision if the row bit width
`effectivePrecision (μ (2^s • Â) i) (2^s • Â) i` is independent of `s ∈ ℤ` on nonzero rows. -/
def IsEffectivePrecisionScaleInvariant {m k : Type*} [Fintype k]
    (μ : Matrix m k ℝ → m → ℝ) : Prop :=
  ∀ (Ahat : Matrix m k ℝ) (i : m), (∃ h, Ahat i h ≠ 0) →
    ∀ (s₀ s₁ : ℤ),
      effectivePrecision (μ ((2 : ℝ) ^ s₀ • Ahat) i) ((2 : ℝ) ^ s₀ • Ahat) i =
        effectivePrecision (μ ((2 : ℝ) ^ s₁ • Ahat) i) ((2 : ℝ) ^ s₁ • Ahat) i

theorem isEffectivePrecisionScaleInvariant_def {m k : Type*} [Fintype k]
    (μ : Matrix m k ℝ → m → ℝ) :
    IsEffectivePrecisionScaleInvariant μ =
      ∀ (Ahat : Matrix m k ℝ) (i : m), (∃ h, Ahat i h ≠ 0) →
        ∀ (s₀ s₁ : ℤ),
          effectivePrecision (μ ((2 : ℝ) ^ s₀ • Ahat) i) ((2 : ℝ) ^ s₀ • Ahat) i =
            effectivePrecision (μ ((2 : ℝ) ^ s₁ • Ahat) i) ((2 : ℝ) ^ s₁ • Ahat) i := by rfl

/-- Exact effective precision formula for original fast mode (`main.tex:294-299`):
`effectivePrecision (fastModeMu log2f P A i) A i` equals
`⌊P'_{fast} - max(1, δ * flog2(∑_h A_{i,h}^2))⌋ + 1`. -/
theorem effectivePrecision_fastModeMu {m k : Type*} [Fintype k]
    (log2f : ℝ → ℝ) (P : ℕ) (A : Matrix m k ℝ) (i : m) :
    effectivePrecision (fastModeMu log2f P A i) A i =
      ⌊pPrimeFast P - max 1 (deltaConst * flog2 log2f (rowSqNorm A i))⌋ + 1 := by
  rw [effectivePrecision_def, fastModeMu_def, binadeExponent_zpow_two, fastModeExp_def]
  ring

/-- Dyadic scaling shifts `binadeExponent` additively on the left:
`binadeExponent (2^r * x) = binadeExponent x + r` for `x ≠ 0`. -/
theorem binadeExponent_zpow_two_mul {x : ℝ} (hx : x ≠ 0) (r : ℤ) :
    binadeExponent ((2 : ℝ) ^ r * x) = binadeExponent x + r := by
  rw [mul_comm]
  exact binadeExponent_mul_zpow_two hx r

/-- Normalized mantissa `x / 2 ^ binadeExponent x` is invariant under scaling by `2 ^ r`. -/
theorem zpow_mul_div_binadeExponent {x : ℝ} (hx : x ≠ 0) (r : ℤ) :
    ((2 : ℝ) ^ r * x) / (2 : ℝ) ^ binadeExponent ((2 : ℝ) ^ r * x) =
      x / (2 : ℝ) ^ binadeExponent x := by
  rw [binadeExponent_zpow_two_mul hx r, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  have h2r : (2 : ℝ) ^ r ≠ 0 := by positivity
  calc ((2 : ℝ) ^ r * x) / ((2 : ℝ) ^ binadeExponent x * (2 : ℝ) ^ r)
      = ((2 : ℝ) ^ r * x) / ((2 : ℝ) ^ r * (2 : ℝ) ^ binadeExponent x) := by ring
    _ = x / (2 : ℝ) ^ binadeExponent x := mul_div_mul_left x _ h2r

/-- For exact `Real.logb 2`, `flog2 (Real.logb 2) (2^r * x) = flog2 (Real.logb 2) x + r`
whenever `singleUp` distributes over `+ r`. -/
theorem flog2_real_logb_zpow_two_mul_of_singleUp_add {x : ℝ} (hx : 0 < x) (r : ℤ)
    (hup : singleUp (Real.logb 2 (x / (2 : ℝ) ^ binadeExponent x) +
        (binadeExponent x : ℝ) + (r : ℝ)) =
      singleUp (Real.logb 2 (x / (2 : ℝ) ^ binadeExponent x) +
        (binadeExponent x : ℝ)) + (r : ℝ)) :
    flog2 (Real.logb 2) ((2 : ℝ) ^ r * x) = flog2 (Real.logb 2) x + (r : ℝ) := by
  rw [flog2_def, flog2_def, zpow_mul_div_binadeExponent hx.ne' r,
    binadeExponent_zpow_two_mul hx.ne' r, Int.cast_add, ← add_assoc]
  exact hup

/-- Scaled effective precision formula (Equation (13), `main.tex:310`):
when `flog2` shifts by `+ 2s` under `A = 2^s • Â`, the effective precision of row `i` is
`⌊P'_{fast} - max(1, δ * (flog2(∑_h Â_{i,h}^2) + 2s))⌋ + 1`. -/
theorem effectivePrecision_fastModeMu_zpow_smul {m k : Type*} [Fintype k]
    (log2f : ℝ → ℝ) (P : ℕ) (Ahat : Matrix m k ℝ) (i : m) (s : ℤ)
    (hflog : flog2 log2f (rowSqNorm ((2 : ℝ) ^ s • Ahat) i) =
      flog2 log2f (rowSqNorm Ahat i) + 2 * (s : ℝ)) :
    effectivePrecision (fastModeMu log2f P ((2 : ℝ) ^ s • Ahat) i) ((2 : ℝ) ^ s • Ahat) i =
      ⌊pPrimeFast P - max 1 (deltaConst * (flog2 log2f (rowSqNorm Ahat i) + 2 * (s : ℝ)))⌋ + 1 := by
  rw [effectivePrecision_fastModeMu, hflog]

/-- **Failure of scale invariance in fast mode** (`main.tex` lines 313–317):
for `P ≥ 33` (so `0 ≤ ⌊P'_{fast} - 1⌋`), fast mode neither preserves effective bit width nor
preserves the scaled integer matrix `A' = trunc(diag(μ) A)` under dyadic scalings `A = 2^s • Â`. -/
theorem fastMode_not_scaleInvariant {P : ℕ} (hP : 33 ≤ P) :
    ¬ IsEffectivePrecisionScaleInvariant
        (fastModeMu (Real.logb 2) P : Matrix (Fin 1) (Fin 1) ℝ → Fin 1 → ℝ) ∧
      ¬ IsScaleInvariantScaling
        (fastModeMu (Real.logb 2) P : Matrix (Fin 1) (Fin 1) ℝ → Fin 1 → ℝ) := by
  let Ahat : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  have hrow_ne : ∃ h : Fin 1, Ahat 0 h ≠ 0 := ⟨0, by simp [Ahat]⟩
  have hsq_hat : rowSqNorm Ahat 0 = 1 := by simp [rowSqNorm_def, Ahat]
  have hflog_one : flog2 (Real.logb 2) 1 = 0 := by
    rw [flog2_def, binadeExponent_one, zpow_zero, div_one, Real.logb_one, Int.cast_zero,
      zero_add, singleUp_zero]
  have hflog_two_pow : ∀ M : ℕ,
      flog2 (Real.logb 2) ((2 : ℝ) ^ (2 * ((2 : ℤ) ^ M))) = (2 : ℝ) ^ ((M + 1 : ℕ) : ℤ) := by
    intro M
    have hexp : 2 * ((2 : ℤ) ^ M) = ((2 : ℤ) ^ (M + 1)) := by ring
    rw [hexp, flog2_def, binadeExponent_zpow_two, div_self (by positivity), Real.logb_one,
      zero_add]
    have hcast : (((2 : ℤ) ^ (M + 1) : ℤ) : ℝ) = (2 : ℝ) ^ ((M + 1 : ℕ) : ℤ) := by
      push_cast; rfl
    rw [hcast, singleUp_zpow_two]
  have hsq_scaled : ∀ s : ℤ, rowSqNorm ((2 : ℝ) ^ s • Ahat) 0 = (2 : ℝ) ^ (2 * s) := by
    intro s
    rw [rowSqNorm_smul, hsq_hat, mul_one, ← zpow_natCast, ← _root_.zpow_mul]
    congr 1; ring
  have hδpos : 0 < deltaConst := deltaConst_pos
  obtain ⟨M, hM⟩ := exists_nat_gt ((max 1 (|pPrimeFast P| + 2)) / deltaConst)
  let s₁ : ℤ := (2 : ℤ) ^ M
  have hpowM : (M : ℝ) ≤ (2 : ℝ) ^ ((M + 1 : ℕ) : ℤ) := by
    have hnat : M ≤ 2 ^ (M + 1) := le_trans (Nat.le_succ M) Nat.lt_two_pow_self.le
    have hreal : (M : ℝ) ≤ ((2 ^ (M + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hreal
    rw [zpow_natCast]
    exact hreal
  have hs₁_large : 1 < deltaConst * ((2 : ℝ) ^ ((M + 1 : ℕ) : ℤ)) := by
    have h1 : max 1 (|pPrimeFast P| + 2) < deltaConst * (M : ℝ) :=
      (div_lt_iff₀' hδpos).mp hM
    have h2 : deltaConst * (M : ℝ) ≤ deltaConst * ((2 : ℝ) ^ ((M + 1 : ℕ) : ℤ)) :=
      mul_le_mul_of_nonneg_left hpowM hδpos.le
    have hmaxl : (1 : ℝ) ≤ max 1 (|pPrimeFast P| + 2) := le_max_left _ _
    linarith
  have heff0 :
      effectivePrecision (fastModeMu (Real.logb 2) P ((2 : ℝ) ^ (0 : ℤ) • Ahat) 0)
        ((2 : ℝ) ^ (0 : ℤ) • Ahat) 0 =
      ⌊pPrimeFast P - 1⌋ + 1 := by
    rw [effectivePrecision_fastModeMu, hsq_scaled 0, mul_zero, zpow_zero, hflog_one, mul_zero,
      max_eq_left (by norm_num : (0 : ℝ) ≤ 1)]
  have heff1 :
      effectivePrecision (fastModeMu (Real.logb 2) P ((2 : ℝ) ^ s₁ • Ahat) 0)
        ((2 : ℝ) ^ s₁ • Ahat) 0 =
      ⌊pPrimeFast P - deltaConst * ((2 : ℝ) ^ ((M + 1 : ℕ) : ℤ))⌋ + 1 := by
    rw [effectivePrecision_fastModeMu, hsq_scaled s₁]
    dsimp only [s₁]
    rw [hflog_two_pow M, max_eq_right hs₁_large.le]
  have hfl_lt :
      ⌊pPrimeFast P - deltaConst * ((2 : ℝ) ^ ((M + 1 : ℕ) : ℤ))⌋ < ⌊pPrimeFast P - 1⌋ := by
    have h1 : max 1 (|pPrimeFast P| + 2) < deltaConst * (M : ℝ) :=
      (div_lt_iff₀' hδpos).mp hM
    have h2 : deltaConst * (M : ℝ) ≤ deltaConst * ((2 : ℝ) ^ ((M + 1 : ℕ) : ℤ)) :=
      mul_le_mul_of_nonneg_left hpowM hδpos.le
    have hmaxr : |pPrimeFast P| + 2 ≤ max 1 (|pPrimeFast P| + 2) := le_max_right _ _
    have habs_nn : (0 : ℝ) ≤ |pPrimeFast P| := abs_nonneg _
    have hsub : (pPrimeFast P - 1) - 1 < (⌊pPrimeFast P - 1⌋ : ℝ) := Int.sub_one_lt_floor _
    rw [Int.floor_lt]
    linarith
  have hnot_eff : ¬ IsEffectivePrecisionScaleInvariant
      (fastModeMu (Real.logb 2) P : Matrix (Fin 1) (Fin 1) ℝ → Fin 1 → ℝ) := by
    intro hinv
    have heq := hinv Ahat 0 hrow_ne 0 s₁
    rw [heff0, heff1] at heq
    linarith
  refine ⟨hnot_eff, ?_⟩
  intro hmat_inv
  have hmat := hmat_inv Ahat 0 s₁
  have hentry := congr_fun (congr_fun hmat 0) 0
  simp only [os2ScaleLeft_apply, Matrix.smul_apply, smul_eq_mul, Ahat, Matrix.of_apply,
    mul_one] at hentry
  have hmax_s : ∀ s : ℤ, rowMaxAbs ((2 : ℝ) ^ s • Ahat) 0 = (2 : ℝ) ^ s := by
    intro s
    rw [rowMaxAbs_smul_nonneg (by positivity)]
    have hmax1 : rowMaxAbs Ahat 0 = 1 := by
      rw [rowMaxAbs_def]
      simp [Ahat]
    rw [hmax1, mul_one]
  have hμ0 : fastModeMu (Real.logb 2) P ((2 : ℝ) ^ (0 : ℤ) • Ahat) 0 * (2 : ℝ) ^ (0 : ℤ) =
      (2 : ℝ) ^ ⌊pPrimeFast P - 1⌋ := by
    have h0 := hmax_s 0
    rw [fastModeMu_def, fastModeExp_def, hsq_scaled 0, mul_zero, zpow_zero, hflog_one, mul_zero,
      max_eq_left (by norm_num : (0 : ℝ) ≤ 1)]
    rw [zpow_zero] at h0
    rw [h0, binadeExponent_one, sub_zero, mul_one]
  have hμ1 : fastModeMu (Real.logb 2) P ((2 : ℝ) ^ s₁ • Ahat) 0 * (2 : ℝ) ^ s₁ =
      (2 : ℝ) ^ ⌊pPrimeFast P - deltaConst * ((2 : ℝ) ^ ((M + 1 : ℕ) : ℤ))⌋ := by
    rw [fastModeMu_def, fastModeExp_def, hsq_scaled s₁]
    dsimp only [s₁]
    rw [hflog_two_pow M, max_eq_right hs₁_large.le, hmax_s ((2 : ℤ) ^ M),
      binadeExponent_zpow_two, sub_eq_add_neg, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), neg_add_cancel, zpow_zero, mul_one]
  rw [hμ0, hμ1] at hentry
  have hpFast_ge_one : 1 ≤ pPrimeFast P := by
    have hP32 : (32 : ℝ) ≤ (P : ℝ) - 1 := by
      have : (33 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
      linarith
    have hlog5 : (5 : ℝ) ≤ Real.logb 2 ((P : ℝ) - 1) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by linarith)]
      norm_num at hP32 ⊢
      exact hP32
    rw [pPrimeFast_def]
    exact le_singleDown_of_isBinaryFloat (isBinaryFloat_one (by norm_num)) zero_lt_one
      (by linarith)
  have hlhs_ge_one : 1 ≤ truncTowardZero ((2 : ℝ) ^ ⌊pPrimeFast P - 1⌋) := by
    have h0 : 0 ≤ ⌊pPrimeFast P - 1⌋ := Int.floor_nonneg.mpr (by linarith)
    rw [truncTowardZero_zpow_two_of_nonneg h0]
    exact one_le_pow₀ (by norm_num)
  have hneg1 : pPrimeFast P - deltaConst * ((2 : ℝ) ^ ((M + 1 : ℕ) : ℤ)) < 0 := by
    have h1 : max 1 (|pPrimeFast P| + 2) < deltaConst * (M : ℝ) :=
      (div_lt_iff₀' hδpos).mp hM
    have h2 : deltaConst * (M : ℝ) ≤ deltaConst * ((2 : ℝ) ^ ((M + 1 : ℕ) : ℤ)) :=
      mul_le_mul_of_nonneg_left hpowM hδpos.le
    have hmaxr : |pPrimeFast P| + 2 ≤ max 1 (|pPrimeFast P| + 2) := le_max_right _ _
    have habs : pPrimeFast P ≤ |pPrimeFast P| := le_abs_self _
    linarith
  have hrhs0 :
      truncTowardZero ((2 : ℝ) ^ ⌊pPrimeFast P - deltaConst * ((2 : ℝ) ^ ((M + 1 : ℕ) : ℤ))⌋) =
        0 := by
    have hfl_neg : ⌊pPrimeFast P - deltaConst * ((2 : ℝ) ^ ((M + 1 : ℕ) : ℤ))⌋ < 0 :=
      Int.floor_lt.mpr (by exact_mod_cast hneg1)
    rw [truncTowardZero_eq_floor_of_nonneg (by positivity)]
    exact Int.floor_eq_zero_iff.mpr ⟨by positivity, zpow_lt_one_of_neg₀ (by norm_num) hfl_neg⟩
  omega

end ScaleInvariance

/-! ### All-Ones Matrix Counterexample and CRT Recovery Failure (Section 3.1) -/

section AllOnesFailure

/-- All-ones matrix `Â_{i,j} = 1` (`main.tex` line 335). -/
def allOnesMatrix (m k : Type*) : Matrix m k ℝ := Matrix.of fun _ _ ↦ 1

theorem allOnesMatrix_def (m k : Type*) :
    allOnesMatrix m k = Matrix.of fun _ _ ↦ 1 := by rfl

@[simp, grind =] theorem allOnesMatrix_apply {m k : Type*} (i : m) (j : k) :
    allOnesMatrix m k i j = 1 := by rfl

/-- For `A = α • 1_{m×k}` and `B = α • 1_{k×n}` with `α = 2^s` in the clamped regime
`δ * flog2(k α²) ≤ 1` and `0 ≤ ⌊P'_{fast} - 1⌋`, every entry of `A' * B'` equals
`k * 2^(2 * ⌊P'_{fast} - 1⌋)` (`main.tex` line 349). -/
theorem fastMode_allOnes_scaled_prod_entry {m k n : Type*} [Fintype k] [Nonempty k]
    (log2f : ℝ → ℝ) (P : ℕ) (s : ℤ)
    (hpFast : 0 ≤ ⌊pPrimeFast P - 1⌋)
    (hclamp : deltaConst * flog2 log2f ((Fintype.card k : ℝ) * ((2 : ℝ) ^ s) ^ 2) ≤ 1)
    (i : m) (j : n) :
    ((os2ScaleLeft (fastModeMu log2f P ((2 : ℝ) ^ s • allOnesMatrix m k))
        ((2 : ℝ) ^ s • allOnesMatrix m k)) *
      (os2ScaleRight (fastModeNu log2f P ((2 : ℝ) ^ s • allOnesMatrix k n))
        ((2 : ℝ) ^ s • allOnesMatrix k n))) i j =
      (Fintype.card k : ℤ) * (2 : ℤ) ^ (2 * ⌊pPrimeFast P - 1⌋.toNat) := by
  set α : ℝ := (2 : ℝ) ^ s
  have hαpos : 0 < α := by positivity
  have hrowMax : rowMaxAbs (α • allOnesMatrix m k) i = α := by
    rw [rowMaxAbs_smul_nonneg hαpos.le, rowMaxAbs_def]
    simp
  have hcolMax : colMaxAbs (α • allOnesMatrix k n) j = α := by
    rw [colMaxAbs_def, Matrix.transpose_smul, rowMaxAbs_smul_nonneg hαpos.le, rowMaxAbs_def]
    simp
  have hrowSq : rowSqNorm (α • allOnesMatrix m k) i = (Fintype.card k : ℝ) * α ^ 2 := by
    rw [rowSqNorm_smul]
    simp [rowSqNorm_def, mul_comm]
  have hcolSq : colSqNorm (α • allOnesMatrix k n) j = (Fintype.card k : ℝ) * α ^ 2 := by
    rw [colSqNorm_def, Matrix.transpose_smul, rowSqNorm_smul]
    simp [rowSqNorm_def, mul_comm]
  have hμ : fastModeMu log2f P (α • allOnesMatrix m k) i =
      (2 : ℝ) ^ (⌊pPrimeFast P - 1⌋ - s) := by
    rw [fastModeMu_def, fastModeExp_def, hrowSq, max_eq_left hclamp, hrowMax,
      binadeExponent_zpow_two]
  have hν : fastModeNu log2f P (α • allOnesMatrix k n) j =
      (2 : ℝ) ^ (⌊pPrimeFast P - 1⌋ - s) := by
    rw [fastModeNu_def, fastModeExp_def, hcolSq, max_eq_left hclamp, hcolMax,
      binadeExponent_zpow_two]
  have hA' : ∀ h : k, os2ScaleLeft (fastModeMu log2f P (α • allOnesMatrix m k))
      (α • allOnesMatrix m k) i h = (2 : ℤ) ^ ⌊pPrimeFast P - 1⌋.toNat := by
    intro h
    rw [os2ScaleLeft_apply, hμ, Matrix.smul_apply, smul_eq_mul, allOnesMatrix_apply, mul_one,
      sub_eq_add_neg, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), mul_assoc,
      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), neg_add_cancel, zpow_zero, mul_one]
    exact truncTowardZero_zpow_two_of_nonneg hpFast
  have hB' : ∀ h : k, os2ScaleRight (fastModeNu log2f P (α • allOnesMatrix k n))
      (α • allOnesMatrix k n) h j = (2 : ℤ) ^ ⌊pPrimeFast P - 1⌋.toNat := by
    intro h
    rw [os2ScaleRight_apply, hν, Matrix.smul_apply, smul_eq_mul, allOnesMatrix_apply, mul_one,
      sub_eq_add_neg, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), mul_assoc,
      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), neg_add_cancel, zpow_zero, mul_one]
    exact truncTowardZero_zpow_two_of_nonneg hpFast
  rw [Matrix.mul_apply]
  simp only [hA', hB', Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← pow_add, two_mul]

/-- **CRT Recovery Failure in Fast Mode** (`main.tex:350`): when
`k * 2^(2 * ⌊P'_{fast} - 1⌋) > P / 2`, the CRT uniqueness condition (Equation (1), `main.tex:162`)
fails and `os2CDoublePrime` fails to recover `A' * B'`. -/
theorem fastMode_allOnes_crt_failure {ι m k n : Type*} [Fintype ι] [Fintype k]
    [Nonempty m] [Nonempty k] [Nonempty n]
    {p : ι → ℕ} (hp : ∀ r, 2 ≤ p r) (q : ι → ℤ)
    (log2f : ℝ → ℝ) (s : ℤ)
    (hpFast : 0 ≤ ⌊pPrimeFast (os2ModulusProduct p) - 1⌋)
    (hclamp : deltaConst * flog2 log2f ((Fintype.card k : ℝ) * ((2 : ℝ) ^ s) ^ 2) ≤ 1)
    (hlarge : (os2ModulusProduct p : ℤ) <
      2 * ((Fintype.card k : ℤ) * (2 : ℤ) ^ (2 * ⌊pPrimeFast (os2ModulusProduct p) - 1⌋.toNat))) :
    let P := os2ModulusProduct p
    let A := (2 : ℝ) ^ s • allOnesMatrix m k
    let B := (2 : ℝ) ^ s • allOnesMatrix k n
    let A' := os2ScaleLeft (fastModeMu log2f P A) A
    let B' := os2ScaleRight (fastModeNu log2f P B) B
    ¬ os2Condition P A' B' ∧ os2CDoublePrime p q A' B' ≠ A' * B' := by
  intro P A B A' B'
  obtain ⟨i₀⟩ := ‹Nonempty m›
  obtain ⟨j₀⟩ := ‹Nonempty n›
  have hentry := fastMode_allOnes_scaled_prod_entry log2f P s hpFast hclamp i₀ j₀
  have hnot_cond : ¬ os2Condition P A' B' := by
    intro hcond
    have h1 := hcond i₀ j₀
    have habs : (A' * B') i₀ j₀ ≤ ∑ h : k, |A' i₀ h| * |B' h j₀| := by
      rw [Matrix.mul_apply]
      exact Finset.univ.sum_le_sum fun h _ ↦ by
        rw [← abs_mul]; exact le_abs_self _
    linarith
  refine ⟨hnot_cond, ?_⟩
  intro hrec
  have hrec_entry : os2CDoublePrime p q A' B' i₀ j₀ = (A' * B') i₀ j₀ :=
    congr_fun (congr_fun hrec i₀) j₀
  have hPpos : (0 : ℤ) < (P : ℤ) := Int.ofNat_lt.mpr (os2ModulusProduct_pos hp)
  have hbound : 2 * |os2CDoublePrime p q A' B' i₀ j₀| ≤ (P : ℤ) := by
    rw [os2CDoublePrime_def, rmodMatrix_apply]
    exact two_mul_abs_rmod_le hPpos
  rw [hrec_entry, hentry] at hbound
  have hpos_val : 0 < (Fintype.card k : ℤ) * (2 : ℤ) ^ (2 * ⌊pPrimeFast P - 1⌋.toNat) := by
    have hk : 0 < (Fintype.card k : ℤ) := Int.ofNat_lt.mpr Fintype.card_pos
    positivity
  rw [abs_of_pos hpos_val] at hbound
  linarith

end AllOnesFailure

/-! ### Concrete GEMMul8 `N = 20` Moduli Demonstration (Equation (14), Fig. 1) -/

section Gemmul8Benchmark

/-- The `N = 20` pairwise coprime moduli used in GEMMul8 (Equation (14), `main.tex:360`):
`256, 255, 253, 251, 247, 241, 239, 233, 229, 227, 223, 217, 211, 199, 197, 193, 191, 181, 179,`
and `173`. -/
@[expose] def gemmul8Moduli20 : Fin 20 → ℕ :=
  ![256, 255, 253, 251, 247, 241, 239, 233, 229, 227,
    223, 217, 211, 199, 197, 193, 191, 181, 179, 173]

theorem gemmul8Moduli20_def :
    gemmul8Moduli20 =
      ![256, 255, 253, 251, 247, 241, 239, 233, 229, 227,
        223, 217, 211, 199, 197, 193, 191, 181, 179, 173] := by rfl

theorem gemmul8Moduli20_ge_two : ∀ i : Fin 20, 2 ≤ gemmul8Moduli20 i := by
  decide

theorem gemmul8Moduli20_pairwise_coprime : Pairwise (Nat.Coprime on gemmul8Moduli20) := by
  intro i j hij
  revert i j
  decide

/-- Exact value of `P = ∏_{i=1}^{20} p_i ≈ 5.91 × 10^46` for the 20 GEMMul8 moduli. -/
theorem gemmul8Moduli20_product_eq :
    os2ModulusProduct gemmul8Moduli20 =
      59079700598002655956659983298716520937586883840 := by
  decide

private lemma isBinaryFloat_76 : IsBinaryFloat 24 76 := by
  rw [isBinaryFloat_iff]
  right
  refine ⟨6, 19 * 2 ^ 19, by decide, by decide, by norm_num⟩

/-- For `gemmul8Moduli20`, `⌊P'_{fast} - 1⌋ = 75` (`2^155 < P - 1 < 2^156`). -/
theorem gemmul8Moduli20_floor_pPrimeFast_sub_one :
    ⌊pPrimeFast (os2ModulusProduct gemmul8Moduli20) - 1⌋ = 75 := by
  have hP : (os2ModulusProduct gemmul8Moduli20 : ℝ) =
      (59079700598002655956659983298716520937586883840 : ℝ) := by
    exact_mod_cast gemmul8Moduli20_product_eq
  have hlo_pow : (2 : ℝ) ^ (155 : ℝ) ≤ (os2ModulusProduct gemmul8Moduli20 : ℝ) - 1 := by
    rw [hP]; norm_num
  have hhi_pow : (os2ModulusProduct gemmul8Moduli20 : ℝ) - 1 < (2 : ℝ) ^ (156 : ℝ) := by
    rw [hP]; norm_num
  have hP1_pos : (0 : ℝ) < (os2ModulusProduct gemmul8Moduli20 : ℝ) - 1 := by linarith
  have hlog_lo : (155 : ℝ) ≤ Real.logb 2 ((os2ModulusProduct gemmul8Moduli20 : ℝ) - 1) :=
    (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hP1_pos).mpr hlo_pow
  have hlog_hi : Real.logb 2 ((os2ModulusProduct gemmul8Moduli20 : ℝ) - 1) < (156 : ℝ) :=
    (Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2) hP1_pos).mpr hhi_pow
  have hx_lo : (76 : ℝ) ≤ Real.logb 2 ((os2ModulusProduct gemmul8Moduli20 : ℝ) - 1) / 2 - 1.5 := by
    linarith
  have hx_hi :
      Real.logb 2 ((os2ModulusProduct gemmul8Moduli20 : ℝ) - 1) / 2 - 1.5 < (76.5 : ℝ) := by
    linarith
  have hdown_hi : pPrimeFast (os2ModulusProduct gemmul8Moduli20) < 76.5 := by
    rw [pPrimeFast_def]
    exact lt_of_le_of_lt (singleDown_le _) hx_hi
  have hdown_lo : (76 : ℝ) ≤ pPrimeFast (os2ModulusProduct gemmul8Moduli20) := by
    rw [pPrimeFast_def]
    exact le_singleDown_of_isBinaryFloat isBinaryFloat_76 (by norm_num) hx_lo
  rw [Int.floor_eq_iff]
  push_cast
  constructor <;> linarith

/-- Concrete CRT recovery failure for `gemmul8Moduli20` and `k = 1024 = 2^10` at `α = 2^(-5)`
(`α ≤ k^(-1/2)`, matching `main.tex` lines 358–367 and Fig. 1). -/
theorem gemmul8Moduli20_allOnes_crt_failure_1024
    {m n : Type*} [Nonempty m] [Nonempty n]
    (q : Fin 20 → ℤ) :
    let P := os2ModulusProduct gemmul8Moduli20
    let A := (2 : ℝ) ^ (-5 : ℤ) • allOnesMatrix m (Fin 1024)
    let B := (2 : ℝ) ^ (-5 : ℤ) • allOnesMatrix (Fin 1024) n
    let A' := os2ScaleLeft (fastModeMu (Real.logb 2) P A) A
    let B' := os2ScaleRight (fastModeNu (Real.logb 2) P B) B
    ¬ os2Condition P A' B' ∧ os2CDoublePrime gemmul8Moduli20 q A' B' ≠ A' * B' := by
  have hfl := gemmul8Moduli20_floor_pPrimeFast_sub_one
  have hpFast : 0 ≤ ⌊pPrimeFast (os2ModulusProduct gemmul8Moduli20) - 1⌋ := by omega
  have hclamp : deltaConst *
      flog2 (Real.logb 2) ((Fintype.card (Fin 1024) : ℝ) * ((2 : ℝ) ^ (-5 : ℤ)) ^ 2) ≤ 1 := by
    have harg : (Fintype.card (Fin 1024) : ℝ) * ((2 : ℝ) ^ (-5 : ℤ)) ^ 2 = 1 := by norm_num
    rw [harg, flog2_def, binadeExponent_one, zpow_zero, div_one, Real.logb_one, Int.cast_zero,
      zero_add, singleUp_zero, mul_zero]
    norm_num
  have hlarge : (os2ModulusProduct gemmul8Moduli20 : ℤ) <
      2 * ((Fintype.card (Fin 1024) : ℤ) *
        (2 : ℤ) ^ (2 * ⌊pPrimeFast (os2ModulusProduct gemmul8Moduli20) - 1⌋.toNat)) := by
    have hfl' := hfl
    have hP' := gemmul8Moduli20_product_eq
    rw [hfl', hP']
    norm_num
  exact fastMode_allOnes_crt_failure gemmul8Moduli20_ge_two q (Real.logb 2) (-5)
    hpFast hclamp hlarge

/-- Concrete CRT recovery failure for `gemmul8Moduli20` and `k = 16384 = 2^14` at `α = 2^(-7)`
(`α ≤ k^(-1/2)`, matching `main.tex` lines 358–367 and Fig. 1). -/
theorem gemmul8Moduli20_allOnes_crt_failure_16384
    {m n : Type*} [Nonempty m] [Nonempty n]
    (q : Fin 20 → ℤ) :
    let P := os2ModulusProduct gemmul8Moduli20
    let A := (2 : ℝ) ^ (-7 : ℤ) • allOnesMatrix m (Fin 16384)
    let B := (2 : ℝ) ^ (-7 : ℤ) • allOnesMatrix (Fin 16384) n
    let A' := os2ScaleLeft (fastModeMu (Real.logb 2) P A) A
    let B' := os2ScaleRight (fastModeNu (Real.logb 2) P B) B
    ¬ os2Condition P A' B' ∧ os2CDoublePrime gemmul8Moduli20 q A' B' ≠ A' * B' := by
  have hfl := gemmul8Moduli20_floor_pPrimeFast_sub_one
  have hpFast : 0 ≤ ⌊pPrimeFast (os2ModulusProduct gemmul8Moduli20) - 1⌋ := by omega
  have hclamp : deltaConst *
      flog2 (Real.logb 2) ((Fintype.card (Fin 16384) : ℝ) * ((2 : ℝ) ^ (-7 : ℤ)) ^ 2) ≤ 1 := by
    have harg : (Fintype.card (Fin 16384) : ℝ) * ((2 : ℝ) ^ (-7 : ℤ)) ^ 2 = 1 := by norm_num
    rw [harg, flog2_def, binadeExponent_one, zpow_zero, div_one, Real.logb_one, Int.cast_zero,
      zero_add, singleUp_zero, mul_zero]
    norm_num
  have hlarge : (os2ModulusProduct gemmul8Moduli20 : ℤ) <
      2 * ((Fintype.card (Fin 16384) : ℤ) *
        (2 : ℤ) ^ (2 * ⌊pPrimeFast (os2ModulusProduct gemmul8Moduli20) - 1⌋.toNat)) := by
    have hfl' := hfl
    have hP' := gemmul8Moduli20_product_eq
    rw [hfl', hP']
    norm_num
  exact fastMode_allOnes_crt_failure gemmul8Moduli20_ge_two q (Real.logb 2) (-7)
    hpFast hclamp hlarge

end Gemmul8Benchmark

end Papers.arxiv_2606_29129
