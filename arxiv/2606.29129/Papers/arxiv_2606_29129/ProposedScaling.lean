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

public import Papers.arxiv_2606_29129.FastModeLimitation

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proposed Scale-Invariant Fast Mode Scaling for Ozaki Scheme II

This module formalizes Section 4 of Kawakami and Takahashi, *Improved
Scaling for Fast Mode of Ozaki Scheme II* (`arXiv:2606.29129v2`). We define the proposed scaling
factors `propModeMu` and `propModeNu` (Equations (17)–(18)) and
Algorithm 2, prove the sharp Cauchy–Schwarz upper bound
`μ_i ≤ √((P - 1) / (2 ‖a_{i,:}‖₂²))` (algebraically equivalent to `√((P - 1) / 2) / ‖a_{i,:}‖₂` in
Equations (16)–(18)), prove that the CRT uniqueness condition and exact CRT
recovery hold unconditionally for all input matrices, prove exact scale invariance of both the
scaled integer matrices and their effective bit widths under dyadic scalings `A = 2^r • Â`, record
counterexamples confirming that an un-squared norm inside the square root fails, and verify joint
non-vacuity on `gemmul8Moduli20` with FP32 `single (Real.logb 2 ·)`.

## Main declarations

- `Papers.arxiv_2606_29129.pPrimeProp`, `Papers.arxiv_2606_29129.propModeExp`,
  `Papers.arxiv_2606_29129.propModeMu`, `Papers.arxiv_2606_29129.propModeNu`,
  `Papers.arxiv_2606_29129.algPropExp`, `Papers.arxiv_2606_29129.algPropMu`,
  `Papers.arxiv_2606_29129.algPropNu`.
- `Papers.arxiv_2606_29129.propModeMu_le_sqrt_bound`,
  `Papers.arxiv_2606_29129.algPropExp_zpow_le_sqrt_bound`.
- `Papers.arxiv_2606_29129.propMode_os2Condition`,
  `Papers.arxiv_2606_29129.algProp_os2Condition`,
  `Papers.arxiv_2606_29129.propMode_exact_crt_recovery`.
- `Papers.arxiv_2606_29129.algProp_t_zpow_two_mul`,
  `Papers.arxiv_2606_29129.algProp_scale_invariant_entries`,
  `Papers.arxiv_2606_29129.algProp_effectivePrecision_scale_invariant`,
  `Papers.arxiv_2606_29129.propMode_effectivePrecision_zpow_smul`.
- `Papers.arxiv_2606_29129.errata_unSquared_norm_counterexample`,
  `Papers.arxiv_2606_29129.errata_unSquared_norm_insufficient`.
- `Papers.arxiv_2606_29129.proposedMethod_joint_nonvacuity`.

## Source correspondence

- Section 4:
  - Proposed scaling formulas (Equations (16)–(18)): `pPrimeProp`, `propModeExp`,
    `propModeMu`, `propModeNu`, `propModeMu_le_sqrt_bound`.
  - Algorithm 2: `algPropExp`, `algPropMu`,
    `algPropNu`, `algPropExp_zpow_le_sqrt_bound`.
  - Unconditional CRT uniqueness and recovery:
    `propMode_os2Condition`, `algProp_os2Condition`, `propMode_exact_crt_recovery`.
  - Scale invariance of scaled matrices and effective bit width:
    `algProp_t_zpow_two_mul`, `algProp_scale_invariant_entries`,
    `algProp_effectivePrecision_scale_invariant`, `propMode_effectivePrecision_zpow_smul`.
-/

public section

namespace Papers.arxiv_2606_29129

open FloatingPoint Function Matrix

/-! ### Proposed Scaling Formulas and Algorithm 2 (Section 4) -/

section ProposedDefinitions

variable {m k n : Type*}

/-- Precomputed constant `P'_{prop} := single_▽(log₂(P - 1) / 2 - 0.5)` (`main.tex:455`). -/
noncomputable def pPrimeProp (P : ℕ) : ℝ :=
  singleDown (Real.logb 2 ((P : ℝ) - 1) / 2 - 0.5)

theorem pPrimeProp_def (P : ℕ) :
    pPrimeProp P = singleDown (Real.logb 2 ((P : ℝ) - 1) / 2 - 0.5) := by rfl

/-- Exponent of `μ_i` in the proposed method (Equation (17), `main.tex:445`):
`⌊P'_{prop} - 0.5 * (flog2(aNorm) + 4 u₃₂)⌋`. -/
noncomputable def propModeExp (log2f : ℝ → ℝ) (P : ℕ) (aNorm : ℝ) : ℤ :=
  ⌊pPrimeProp P - 0.5 * (flog2 log2f aNorm + 4 * u32)⌋

theorem propModeExp_def (log2f : ℝ → ℝ) (P : ℕ) (aNorm : ℝ) :
    propModeExp log2f P aNorm =
      ⌊pPrimeProp P - 0.5 * (flog2 log2f aNorm + 4 * u32)⌋ := by rfl

/-- Proposed row scaling factor `μ_i` (Equation (17), `main.tex:445`). -/
noncomputable def propModeMu [Fintype k] (log2f : ℝ → ℝ) (P : ℕ) (A : Matrix m k ℝ) (i : m) : ℝ :=
  (2 : ℝ) ^ propModeExp log2f P (rowSqNorm A i)

theorem propModeMu_def [Fintype k] (log2f : ℝ → ℝ) (P : ℕ) (A : Matrix m k ℝ) (i : m) :
    propModeMu log2f P A i = (2 : ℝ) ^ propModeExp log2f P (rowSqNorm A i) := by rfl

theorem propModeMu_pos [Fintype k] (log2f : ℝ → ℝ) (P : ℕ) (A : Matrix m k ℝ) (i : m) :
    0 < propModeMu log2f P A i := by
  rw [propModeMu_def]; positivity

/-- Proposed column scaling factor `ν_j` (Equation (18), `main.tex:450`). -/
noncomputable def propModeNu [Fintype k] (log2f : ℝ → ℝ) (P : ℕ) (B : Matrix k n ℝ) (j : n) : ℝ :=
  (2 : ℝ) ^ propModeExp log2f P (colSqNorm B j)

theorem propModeNu_def [Fintype k] (log2f : ℝ → ℝ) (P : ℕ) (B : Matrix k n ℝ) (j : n) :
    propModeNu log2f P B j = (2 : ℝ) ^ propModeExp log2f P (colSqNorm B j) := by rfl

theorem propModeNu_pos [Fintype k] (log2f : ℝ → ℝ) (P : ℕ) (B : Matrix k n ℝ) (j : n) :
    0 < propModeNu log2f P B j := by
  rw [propModeNu_def]; positivity

/-- **Algorithm 2** (`main.tex:469-481`): step-by-step computation of
`log₂(μ_i) ∈ ℤ` from `a_norm` (rounded-up row squared norm) and `P'_{prop}`. -/
noncomputable def algPropExp (log2f : ℝ → ℝ) (P : ℕ) (aNorm : ℝ) : ℤ :=
  let s : ℤ := binadeExponent aNorm
  let t : ℝ := singleUp (0.5 * log2f (aNorm / (2 : ℝ) ^ s) + 2 * u32)
  let w : ℝ := singleDown (pPrimeProp P - 0.5 * (s : ℝ))
  ⌊w - t⌋

theorem algPropExp_def (log2f : ℝ → ℝ) (P : ℕ) (aNorm : ℝ) :
    algPropExp log2f P aNorm =
      let s : ℤ := binadeExponent aNorm
      let t : ℝ := singleUp (0.5 * log2f (aNorm / (2 : ℝ) ^ s) + 2 * u32)
      let w : ℝ := singleDown (pPrimeProp P - 0.5 * (s : ℝ))
      ⌊w - t⌋ := by rfl

/-- Algorithm 2 row scaling factor `μ_i := 2 ^ (algPropExp log2f P (rowSqNorm A i))`. -/
noncomputable def algPropMu [Fintype k] (log2f : ℝ → ℝ) (P : ℕ) (A : Matrix m k ℝ) (i : m) : ℝ :=
  (2 : ℝ) ^ algPropExp log2f P (rowSqNorm A i)

theorem algPropMu_def [Fintype k] (log2f : ℝ → ℝ) (P : ℕ) (A : Matrix m k ℝ) (i : m) :
    algPropMu log2f P A i = (2 : ℝ) ^ algPropExp log2f P (rowSqNorm A i) := by rfl

theorem algPropMu_pos [Fintype k] (log2f : ℝ → ℝ) (P : ℕ) (A : Matrix m k ℝ) (i : m) :
    0 < algPropMu log2f P A i := by
  rw [algPropMu_def]; positivity

/-- Algorithm 2 column scaling factor `ν_j := 2 ^ (algPropExp log2f P (colSqNorm B j))`. -/
noncomputable def algPropNu [Fintype k] (log2f : ℝ → ℝ) (P : ℕ) (B : Matrix k n ℝ) (j : n) : ℝ :=
  (2 : ℝ) ^ algPropExp log2f P (colSqNorm B j)

theorem algPropNu_def [Fintype k] (log2f : ℝ → ℝ) (P : ℕ) (B : Matrix k n ℝ) (j : n) :
    algPropNu log2f P B j = (2 : ℝ) ^ algPropExp log2f P (colSqNorm B j) := by rfl

theorem algPropNu_pos [Fintype k] (log2f : ℝ → ℝ) (P : ℕ) (B : Matrix k n ℝ) (j : n) :
    0 < algPropNu log2f P B j := by
  rw [algPropNu_def]; positivity

end ProposedDefinitions

/-! ### Sharp Cauchy–Schwarz Upper Bounds and Unconditional CRT Recovery -/

section ProposedBounds

private lemma zpow_le_sqrt_div_of_exp_le {P : ℕ} (hP : 2 ≤ P) {aNorm : ℝ} (ha : 0 < aNorm)
    {e : ℤ} (he : (e : ℝ) ≤ Real.logb 2 ((P : ℝ) - 1) / 2 - 0.5 - 0.5 * Real.logb 2 aNorm) :
    (2 : ℝ) ^ e ≤ Real.sqrt (((P : ℝ) - 1) / (2 * aNorm)) := by
  have hP1_pos : (0 : ℝ) < (P : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
    linarith
  have hpow_le : (2 : ℝ) ^ e ≤
      (2 : ℝ) ^ (Real.logb 2 ((P : ℝ) - 1) / 2 - 0.5 - 0.5 * Real.logb 2 aNorm) := by
    rw [← Real.rpow_intCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) he
  have hsq_eq :
      ((2 : ℝ) ^ (Real.logb 2 ((P : ℝ) - 1) / 2 - 0.5 - 0.5 * Real.logb 2 aNorm)) ^ 2 =
        ((P : ℝ) - 1) / (2 * aNorm) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hexp_eq :
        (Real.logb 2 ((P : ℝ) - 1) / 2 - 0.5 - 0.5 * Real.logb 2 aNorm) * ((2 : ℕ) : ℝ) =
          Real.logb 2 ((P : ℝ) - 1) - 1 - Real.logb 2 aNorm := by
      push_cast; ring
    rw [hexp_eq, Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
      Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
      Real.rpow_logb (by norm_num) (by norm_num) hP1_pos,
      Real.rpow_logb (by norm_num) (by norm_num) ha, Real.rpow_one, div_div]
  calc (2 : ℝ) ^ e
      ≤ (2 : ℝ) ^ (Real.logb 2 ((P : ℝ) - 1) / 2 - 0.5 - 0.5 * Real.logb 2 aNorm) := hpow_le
    _ = Real.sqrt
          (((2 : ℝ) ^ (Real.logb 2 ((P : ℝ) - 1) / 2 - 0.5 - 0.5 * Real.logb 2 aNorm)) ^ 2) :=
        (Real.sqrt_sq (Real.rpow_nonneg (by norm_num) _)).symm
    _ = Real.sqrt (((P : ℝ) - 1) / (2 * aNorm)) := by rw [hsq_eq]

/-- Sharp upper bound for `propModeExp` (Equation (17), `main.tex:446`, corrected with `‖a‖₂²`):
`2 ^ propModeExp ≤ √((P - 1) / (2 * aNorm))` for all `aNorm > 0`. -/
theorem propModeExp_zpow_le_sqrt_bound {log2f : ℝ → ℝ} (hlog : Log2fApprox log2f)
    {P : ℕ} (hP : 2 ≤ P) {aNorm : ℝ} (ha : 0 < aNorm) :
    (2 : ℝ) ^ propModeExp log2f P aNorm ≤ Real.sqrt (((P : ℝ) - 1) / (2 * aNorm)) := by
  have hp_le : pPrimeProp P ≤ Real.logb 2 ((P : ℝ) - 1) / 2 - 0.5 := singleDown_le _
  have hlog_le : Real.logb 2 aNorm ≤ flog2 log2f aNorm + 4 * u32 :=
    logb_two_le_flog2_add_four_u32 hlog ha
  have he : (propModeExp log2f P aNorm : ℝ) ≤
      Real.logb 2 ((P : ℝ) - 1) / 2 - 0.5 - 0.5 * Real.logb 2 aNorm := by
    calc (propModeExp log2f P aNorm : ℝ)
        ≤ pPrimeProp P - 0.5 * (flog2 log2f aNorm + 4 * u32) := Int.floor_le _
      _ ≤ Real.logb 2 ((P : ℝ) - 1) / 2 - 0.5 - 0.5 * Real.logb 2 aNorm := by linarith
  exact zpow_le_sqrt_div_of_exp_le hP ha he

/-- Sharp upper bound for **Algorithm 2** (`main.tex:469-481`):
`2 ^ algPropExp ≤ √((P - 1) / (2 * aNorm))` for all `aNorm > 0`, accounting for both directed
FP32 roundings `w = single_▽(…)` and `t = single_△(…)`. -/
theorem algPropExp_zpow_le_sqrt_bound {log2f : ℝ → ℝ} (hlog : Log2fApprox log2f)
    {P : ℕ} (hP : 2 ≤ P) {aNorm : ℝ} (ha : 0 < aNorm) :
    (2 : ℝ) ^ algPropExp log2f P aNorm ≤ Real.sqrt (((P : ℝ) - 1) / (2 * aNorm)) := by
  set s : ℤ := binadeExponent aNorm
  set m : ℝ := aNorm / (2 : ℝ) ^ s
  have hm_mem : m ∈ Set.Ico (1 : ℝ) 2 := div_zpow_binadeExponent_mem_Ico ha
  have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one hm_mem.1
  have ha_eq : aNorm = m * (2 : ℝ) ^ s := (div_mul_cancel₀ aNorm (by positivity)).symm
  have hlog_split : Real.logb 2 aNorm = Real.logb 2 m + (s : ℝ) := by
    rw [ha_eq, Real.logb_mul hm_pos.ne' (by positivity), ← Real.rpow_intCast,
      Real.logb_rpow (by norm_num) (by norm_num)]
  have herr : |log2f m - Real.logb 2 m| ≤ 4 * u32 :=
    (log2fApprox_def log2f).mp hlog m hm_mem
  have hm_le : Real.logb 2 m ≤ log2f m + 4 * u32 := by linarith [(abs_le.mp herr).1]
  have hp_le : pPrimeProp P ≤ Real.logb 2 ((P : ℝ) - 1) / 2 - 0.5 := singleDown_le _
  have hw_le : singleDown (pPrimeProp P - 0.5 * (s : ℝ)) ≤ pPrimeProp P - 0.5 * (s : ℝ) :=
    singleDown_le _
  have ht_ge : 0.5 * log2f m + 2 * u32 ≤ singleUp (0.5 * log2f m + 2 * u32) := le_singleUp _
  have he : (algPropExp log2f P aNorm : ℝ) ≤
      Real.logb 2 ((P : ℝ) - 1) / 2 - 0.5 - 0.5 * Real.logb 2 aNorm := by
    calc (algPropExp log2f P aNorm : ℝ)
        ≤ singleDown (pPrimeProp P - 0.5 * (s : ℝ)) -
            singleUp (0.5 * log2f m + 2 * u32) := Int.floor_le _
      _ ≤ (pPrimeProp P - 0.5 * (s : ℝ)) - (0.5 * log2f m + 2 * u32) := by linarith
      _ ≤ Real.logb 2 ((P : ℝ) - 1) / 2 - 0.5 - 0.5 * Real.logb 2 aNorm := by linarith
  exact zpow_le_sqrt_div_of_exp_le hP ha he

/-- Proposed row scaling factor satisfies `μ_i ≤ √((P - 1) / (2 ‖a_{i,:}‖₂²))`
(Equation (17), `main.tex:446`). -/
theorem propModeMu_le_sqrt_bound {m k : Type*} [Fintype k]
    {log2f : ℝ → ℝ} (hlog : Log2fApprox log2f) {P : ℕ} (hP : 2 ≤ P)
    (A : Matrix m k ℝ) (i : m) (hrow : ∃ h, A i h ≠ 0) :
    propModeMu log2f P A i ≤ Real.sqrt (((P : ℝ) - 1) / (2 * rowSqNorm A i)) :=
  propModeExp_zpow_le_sqrt_bound hlog hP (rowSqNorm_pos_of_ne_zero A i hrow)

/-- Proposed column scaling factor satisfies `ν_j ≤ √((P - 1) / (2 ‖b_{:,j}‖₂²))`
(Equation (18), `main.tex:451`). -/
theorem propModeNu_le_sqrt_bound {k n : Type*} [Fintype k]
    {log2f : ℝ → ℝ} (hlog : Log2fApprox log2f) {P : ℕ} (hP : 2 ≤ P)
    (B : Matrix k n ℝ) (j : n) (hcol : ∃ h, B h j ≠ 0) :
    propModeNu log2f P B j ≤ Real.sqrt (((P : ℝ) - 1) / (2 * colSqNorm B j)) :=
  propModeExp_zpow_le_sqrt_bound hlog hP (colSqNorm_pos_of_ne_zero B j hcol)

/-- **Unconditional CRT Uniqueness Condition for Proposed Method** (`main.tex` lines 430–437, 500):
for ALL matrices `A` and `B` and ALL `P ≥ 2`, the proposed scaling factors satisfy
`os2Condition P A' B'`. -/
theorem propMode_os2Condition {m k n : Type*} [Fintype k]
    {log2f : ℝ → ℝ} (hlog : Log2fApprox log2f) {P : ℕ} (hP : 2 ≤ P)
    (A : Matrix m k ℝ) (B : Matrix k n ℝ) :
    os2Condition P (os2ScaleLeft (propModeMu log2f P A) A)
      (os2ScaleRight (propModeNu log2f P B) B) := by
  intro i j
  have hPpos : (0 : ℝ) < (P : ℝ) := by
    have : (2 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
    linarith
  have hP1_nonneg : (0 : ℝ) ≤ (P : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
    linarith
  have hcs := two_mul_sum_abs_mul_le_cauchySchwarz
    (fun r ↦ (propModeMu_pos log2f P A r).le)
    (fun c ↦ (propModeNu_pos log2f P B c).le) A B i j
  have hreal_lt : ((2 * ∑ h : k, |os2ScaleLeft (propModeMu log2f P A) A i h| *
      |os2ScaleRight (propModeNu log2f P B) B h j| : ℤ) : ℝ) < (P : ℝ) := by
    by_cases hrow : ∃ h, A i h ≠ 0
    · by_cases hcol : ∃ h, B h j ≠ 0
      · have ha_pos : 0 < rowSqNorm A i := rowSqNorm_pos_of_ne_zero A i hrow
        have hb_pos : 0 < colSqNorm B j := colSqNorm_pos_of_ne_zero B j hcol
        have hμ := propModeMu_le_sqrt_bound hlog hP A i hrow
        have hν := propModeNu_le_sqrt_bound hlog hP B j hcol
        have hprod_le : propModeMu log2f P A i * Real.sqrt (rowSqNorm A i) *
            Real.sqrt (colSqNorm B j) * propModeNu log2f P B j ≤ ((P : ℝ) - 1) / 2 := by
          have h1 : propModeMu log2f P A i * Real.sqrt (rowSqNorm A i) ≤
              Real.sqrt (((P : ℝ) - 1) / 2) := by
            calc propModeMu log2f P A i * Real.sqrt (rowSqNorm A i)
                ≤ Real.sqrt (((P : ℝ) - 1) / (2 * rowSqNorm A i)) * Real.sqrt (rowSqNorm A i) :=
                  mul_le_mul_of_nonneg_right hμ (Real.sqrt_nonneg _)
              _ = Real.sqrt ((((P : ℝ) - 1) / (2 * rowSqNorm A i)) * rowSqNorm A i) :=
                  (Real.sqrt_mul (by positivity) _).symm
              _ = Real.sqrt (((P : ℝ) - 1) / 2) := by
                  congr 1; field_simp
          have h2 : Real.sqrt (colSqNorm B j) * propModeNu log2f P B j ≤
              Real.sqrt (((P : ℝ) - 1) / 2) := by
            calc Real.sqrt (colSqNorm B j) * propModeNu log2f P B j
                ≤ Real.sqrt (colSqNorm B j) * Real.sqrt (((P : ℝ) - 1) / (2 * colSqNorm B j)) :=
                  mul_le_mul_of_nonneg_left hν (Real.sqrt_nonneg _)
              _ = Real.sqrt (colSqNorm B j * (((P : ℝ) - 1) / (2 * colSqNorm B j))) :=
                  (Real.sqrt_mul (colSqNorm_nonneg B j) _).symm
              _ = Real.sqrt (((P : ℝ) - 1) / 2) := by
                  congr 1; field_simp
          calc propModeMu log2f P A i * Real.sqrt (rowSqNorm A i) *
                Real.sqrt (colSqNorm B j) * propModeNu log2f P B j
              = (propModeMu log2f P A i * Real.sqrt (rowSqNorm A i)) *
                  (Real.sqrt (colSqNorm B j) * propModeNu log2f P B j) := by ring
            _ ≤ Real.sqrt (((P : ℝ) - 1) / 2) * Real.sqrt (((P : ℝ) - 1) / 2) :=
                mul_le_mul h1 h2 (mul_nonneg (Real.sqrt_nonneg _) (propModeNu_pos log2f P B j).le)
                  (Real.sqrt_nonneg _)
            _ = ((P : ℝ) - 1) / 2 := Real.mul_self_sqrt (by positivity)
        linarith
      · push Not at hcol
        have hsq0 : colSqNorm B j = 0 := by
          simp [colSqNorm_def, rowSqNorm_def, hcol]
        rw [hsq0, Real.sqrt_zero, mul_zero, zero_mul] at hcs
        linarith
    · push Not at hrow
      have hsq0 : rowSqNorm A i = 0 := by
        simp [rowSqNorm_def, hrow]
      rw [hsq0, Real.sqrt_zero, mul_zero, zero_mul, zero_mul] at hcs
      linarith
  exact_mod_cast hreal_lt

/-- **Unconditional CRT Uniqueness Condition for Algorithm 2** (`main.tex:469-481`), even when
row/column squared norms are computed with floating-point rounding-up (`a_norm ≥ ∑_h a_{ih}²`,
`b_norm ≥ ∑_h b_{hj}²`, `main.tex:473`). -/
theorem algProp_os2Condition {m k n : Type*} [Fintype k]
    {log2f : ℝ → ℝ} (hlog : Log2fApprox log2f) {P : ℕ} (hP : 2 ≤ P)
    (A : Matrix m k ℝ) (B : Matrix k n ℝ)
    (aNorm : m → ℝ) (bNorm : n → ℝ)
    (haNorm : ∀ i, rowSqNorm A i ≤ aNorm i)
    (hbNorm : ∀ j, colSqNorm B j ≤ bNorm j) :
    let μ : m → ℝ := fun i ↦ (2 : ℝ) ^ algPropExp log2f P (aNorm i)
    let ν : n → ℝ := fun j ↦ (2 : ℝ) ^ algPropExp log2f P (bNorm j)
    os2Condition P (os2ScaleLeft μ A) (os2ScaleRight ν B) := by
  intro μ ν i j
  have hPpos : (0 : ℝ) < (P : ℝ) := by
    have : (2 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
    linarith
  have hP1_nonneg : (0 : ℝ) ≤ (P : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
    linarith
  have hμ_nn : ∀ r, 0 ≤ μ r := fun r ↦ by dsimp only [μ]; positivity
  have hν_nn : ∀ c, 0 ≤ ν c := fun c ↦ by dsimp only [ν]; positivity
  have hcs := two_mul_sum_abs_mul_le_cauchySchwarz hμ_nn hν_nn A B i j
  have hreal_lt : ((2 * ∑ h : k, |os2ScaleLeft μ A i h| * |os2ScaleRight ν B h j| : ℤ) : ℝ) <
      (P : ℝ) := by
    by_cases hrow : ∃ h, A i h ≠ 0
    · by_cases hcol : ∃ h, B h j ≠ 0
      · have ha_pos : 0 < rowSqNorm A i := rowSqNorm_pos_of_ne_zero A i hrow
        have hb_pos : 0 < colSqNorm B j := colSqNorm_pos_of_ne_zero B j hcol
        have haN_pos : 0 < aNorm i := lt_of_lt_of_le ha_pos (haNorm i)
        have hbN_pos : 0 < bNorm j := lt_of_lt_of_le hb_pos (hbNorm j)
        have hμ := algPropExp_zpow_le_sqrt_bound hlog hP haN_pos
        have hν := algPropExp_zpow_le_sqrt_bound hlog hP hbN_pos
        have hsqrtA : Real.sqrt (rowSqNorm A i) ≤ Real.sqrt (aNorm i) :=
          Real.sqrt_le_sqrt (haNorm i)
        have hsqrtB : Real.sqrt (colSqNorm B j) ≤ Real.sqrt (bNorm j) :=
          Real.sqrt_le_sqrt (hbNorm j)
        have h1 : μ i * Real.sqrt (rowSqNorm A i) ≤ Real.sqrt (((P : ℝ) - 1) / 2) := by
          calc μ i * Real.sqrt (rowSqNorm A i)
              ≤ Real.sqrt (((P : ℝ) - 1) / (2 * aNorm i)) * Real.sqrt (aNorm i) :=
                mul_le_mul hμ hsqrtA (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
            _ = Real.sqrt ((((P : ℝ) - 1) / (2 * aNorm i)) * aNorm i) :=
                (Real.sqrt_mul (by positivity) _).symm
            _ = Real.sqrt (((P : ℝ) - 1) / 2) := by congr 1; field_simp
        have h2 : Real.sqrt (colSqNorm B j) * ν j ≤ Real.sqrt (((P : ℝ) - 1) / 2) := by
          calc Real.sqrt (colSqNorm B j) * ν j
              ≤ Real.sqrt (bNorm j) * Real.sqrt (((P : ℝ) - 1) / (2 * bNorm j)) :=
                mul_le_mul hsqrtB hν (hν_nn j) (Real.sqrt_nonneg _)
            _ = Real.sqrt (bNorm j * (((P : ℝ) - 1) / (2 * bNorm j))) :=
                (Real.sqrt_mul hbN_pos.le _).symm
            _ = Real.sqrt (((P : ℝ) - 1) / 2) := by congr 1; field_simp
        have hprod_le : μ i * Real.sqrt (rowSqNorm A i) * Real.sqrt (colSqNorm B j) * ν j ≤
            ((P : ℝ) - 1) / 2 := by
          calc μ i * Real.sqrt (rowSqNorm A i) * Real.sqrt (colSqNorm B j) * ν j
              = (μ i * Real.sqrt (rowSqNorm A i)) * (Real.sqrt (colSqNorm B j) * ν j) := by ring
            _ ≤ Real.sqrt (((P : ℝ) - 1) / 2) * Real.sqrt (((P : ℝ) - 1) / 2) :=
                mul_le_mul h1 h2 (mul_nonneg (Real.sqrt_nonneg _) (hν_nn j)) (Real.sqrt_nonneg _)
            _ = ((P : ℝ) - 1) / 2 := Real.mul_self_sqrt (by positivity)
        linarith
      · push Not at hcol
        have hsq0 : colSqNorm B j = 0 := by simp [colSqNorm_def, rowSqNorm_def, hcol]
        rw [hsq0, Real.sqrt_zero, mul_zero, zero_mul] at hcs
        linarith
    · push Not at hrow
      have hsq0 : rowSqNorm A i = 0 := by simp [rowSqNorm_def, hrow]
      rw [hsq0, Real.sqrt_zero, mul_zero, zero_mul, zero_mul] at hcs
      linarith
  exact_mod_cast hreal_lt

/-- **Exact CRT Recovery for Proposed Method** (`main.tex` line 500): for any pairwise coprime
moduli `p_1, …, p_N ≥ 2` (`N ≥ 1`), `Log2fApprox log2f`, and arbitrary input matrices `A, B`,
Ozaki Scheme II with `propModeMu` and `propModeNu` recovers `A' * B'` identically. -/
theorem propMode_exact_crt_recovery {ι m k n : Type*} [Fintype ι] [Nonempty ι] [Fintype k]
    {p : ι → ℕ} (hp : ∀ r, 2 ≤ p r) (hcop : Pairwise (Nat.Coprime on p))
    {q : ι → ℤ} (hq : ∀ r, (os2Cofactor p r : ℤ) * q r ≡ 1 [ZMOD (p r : ℤ)])
    {log2f : ℝ → ℝ} (hlog : Log2fApprox log2f)
    (A : Matrix m k ℝ) (B : Matrix k n ℝ) :
    let P := os2ModulusProduct p
    let A' := os2ScaleLeft (propModeMu log2f P A) A
    let B' := os2ScaleRight (propModeNu log2f P B) B
    os2CDoublePrime p q A' B' = A' * B' :=
  os2CDoublePrime_eq_mul_of_os2Condition hp hcop hq
    (propMode_os2Condition hlog (two_le_os2ModulusProduct hp) A B)

end ProposedBounds

/-! ### Exact Scale Invariance of Proposed Method (Section 4) -/

section ProposedScaleInvariance

/-- In Algorithm 2 (`main.tex:477`), `t := single_△(0.5 * log2f(a_norm / 2^s) + 2 u₃₂)` is
strictly invariant under dyadic scaling `a_norm ↦ 2^(2r) * a_norm` (`r ∈ ℤ`) for all `a_norm > 0`.
-/
theorem algProp_t_zpow_two_mul (log2f : ℝ → ℝ) {aNorm : ℝ} (ha : 0 < aNorm) (r : ℤ) :
    let s₁ := binadeExponent ((2 : ℝ) ^ (2 * r) * aNorm)
    let s₀ := binadeExponent aNorm
    singleUp (0.5 * log2f (((2 : ℝ) ^ (2 * r) * aNorm) / (2 : ℝ) ^ s₁) + 2 * u32) =
      singleUp (0.5 * log2f (aNorm / (2 : ℝ) ^ s₀) + 2 * u32) := by
  dsimp only
  rw [zpow_mul_div_binadeExponent ha.ne' (2 * r)]

/-- When `singleDown` shifts by `-r` on `P'_{prop} - 0.5 * (s + 2r)` (which holds automatically
whenever `P'_{prop} - 0.5 s` and `P'_{prop} - 0.5 s - r` lie in the exact FP32 integer-addition
range), `algPropExp` shifts by `-r` under `a_norm ↦ 2^(2r) * a_norm`. -/
theorem algPropExp_zpow_two_mul (log2f : ℝ → ℝ) (P : ℕ) {aNorm : ℝ} (ha : 0 < aNorm) (r : ℤ)
    (hw : singleDown (pPrimeProp P - 0.5 * ((binadeExponent aNorm + 2 * r : ℤ) : ℝ)) =
      singleDown (pPrimeProp P - 0.5 * (binadeExponent aNorm : ℝ)) - (r : ℝ)) :
    algPropExp log2f P ((2 : ℝ) ^ (2 * r) * aNorm) = algPropExp log2f P aNorm - r := by
  rw [algPropExp_def, algPropExp_def]
  dsimp only
  rw [zpow_mul_div_binadeExponent ha.ne' (2 * r), binadeExponent_zpow_two_mul ha.ne' (2 * r), hw]
  set t := singleUp (0.5 * log2f (aNorm / (2 : ℝ) ^ binadeExponent aNorm) + 2 * u32)
  set w := singleDown (pPrimeProp P - 0.5 * (binadeExponent aNorm : ℝ))
  have hsub : w - (r : ℝ) - t = (w - t) - (r : ℝ) := by ring
  rw [hsub, Int.floor_sub_intCast]

/-- Under `A = 2^r • Â` on a nonzero row `i`, `algPropMu` scales by `2^(-r)`. -/
theorem algPropMu_zpow_smul {m k : Type*} [Fintype k]
    (log2f : ℝ → ℝ) (P : ℕ) (Ahat : Matrix m k ℝ) (i : m) (hrow : ∃ h, Ahat i h ≠ 0) (r : ℤ)
    (hw : singleDown (pPrimeProp P - 0.5 * ((binadeExponent (rowSqNorm Ahat i) + 2 * r : ℤ) : ℝ)) =
      singleDown (pPrimeProp P - 0.5 * (binadeExponent (rowSqNorm Ahat i) : ℝ)) - (r : ℝ)) :
    algPropMu log2f P ((2 : ℝ) ^ r • Ahat) i = (2 : ℝ) ^ (-r) * algPropMu log2f P Ahat i := by
  have ha : 0 < rowSqNorm Ahat i := rowSqNorm_pos_of_ne_zero Ahat i hrow
  have hsq : rowSqNorm ((2 : ℝ) ^ r • Ahat) i = (2 : ℝ) ^ (2 * r) * rowSqNorm Ahat i := by
    rw [rowSqNorm_smul, ← zpow_natCast, ← _root_.zpow_mul]
    congr 2; norm_cast; ring
  rw [algPropMu_def, algPropMu_def, hsq, algPropExp_zpow_two_mul log2f P ha r hw,
    sub_eq_add_neg, add_comm, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]

/-- **Exact Scale Invariance of Scaled Integer Matrices in Algorithm 2** (`main.tex` lines 305,
499): for `A = 2^r • Â`,
`os2ScaleLeft (algPropMu log2f P A) A = os2ScaleLeft (algPropMu log2f P Â) Â`. -/
theorem algProp_scale_invariant_entries {m k : Type*} [Fintype k]
    (log2f : ℝ → ℝ) (P : ℕ) (Ahat : Matrix m k ℝ)
    (hrows : ∀ i, ∃ h, Ahat i h ≠ 0) (r : ℤ)
    (hw : ∀ i,
      singleDown (pPrimeProp P - 0.5 * ((binadeExponent (rowSqNorm Ahat i) + 2 * r : ℤ) : ℝ)) =
        singleDown (pPrimeProp P - 0.5 * (binadeExponent (rowSqNorm Ahat i) : ℝ)) - (r : ℝ)) :
    os2ScaleLeft (algPropMu log2f P ((2 : ℝ) ^ r • Ahat)) ((2 : ℝ) ^ r • Ahat) =
      os2ScaleLeft (algPropMu log2f P Ahat) Ahat := by
  ext i h
  simp only [os2ScaleLeft_apply, Matrix.smul_apply, smul_eq_mul]
  rw [algPropMu_zpow_smul log2f P Ahat i (hrows i) r (hw i)]
  have hcancel : (2 : ℝ) ^ (-r) * algPropMu log2f P Ahat i * ((2 : ℝ) ^ r * Ahat i h) =
      algPropMu log2f P Ahat i * Ahat i h := by
    calc (2 : ℝ) ^ (-r) * algPropMu log2f P Ahat i * ((2 : ℝ) ^ r * Ahat i h)
        = ((2 : ℝ) ^ (-r) * (2 : ℝ) ^ r) * (algPropMu log2f P Ahat i * Ahat i h) := by ring
      _ = 1 * (algPropMu log2f P Ahat i * Ahat i h) := by
          rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), neg_add_cancel, zpow_zero]
      _ = algPropMu log2f P Ahat i * Ahat i h := one_mul _
  rw [hcancel]

/-- **Exact Scale Invariance of Effective Bit Width in Algorithm 2** (`main.tex` lines 489–499):
`effectivePrecision (algPropMu log2f P (2^r • Â) i) (2^r • Â) i` equals
`effectivePrecision (algPropMu log2f P Â i) Â i`. -/
theorem algProp_effectivePrecision_scale_invariant {m k : Type*} [Fintype k]
    (log2f : ℝ → ℝ) (P : ℕ) (Ahat : Matrix m k ℝ) (i : m) (hrow : ∃ h, Ahat i h ≠ 0) (r : ℤ)
    (hw : singleDown (pPrimeProp P - 0.5 * ((binadeExponent (rowSqNorm Ahat i) + 2 * r : ℤ) : ℝ)) =
      singleDown (pPrimeProp P - 0.5 * (binadeExponent (rowSqNorm Ahat i) : ℝ)) - (r : ℝ)) :
    effectivePrecision (algPropMu log2f P ((2 : ℝ) ^ r • Ahat) i) ((2 : ℝ) ^ r • Ahat) i =
      effectivePrecision (algPropMu log2f P Ahat i) Ahat i := by
  have hmax_pos : 0 < rowMaxAbs Ahat i := rowMaxAbs_pos_of_ne_zero Ahat i hrow
  have hmax_scaled : rowMaxAbs ((2 : ℝ) ^ r • Ahat) i = rowMaxAbs Ahat i * (2 : ℝ) ^ r := by
    rw [rowMaxAbs_smul_nonneg (by positivity), mul_comm]
  rw [effectivePrecision_def, effectivePrecision_def,
    algPropMu_zpow_smul log2f P Ahat i hrow r hw, algPropMu_def,
    ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), binadeExponent_zpow_two, binadeExponent_zpow_two,
    hmax_scaled, binadeExponent_mul_zpow_two hmax_pos.ne' r]
  ring

/-- **Exact Scale Invariance of Effective Bit Width for `propModeMu`** (`main.tex` lines 489–499):
the `- r` shift in `log₂(μ_i)` cancels the `+ r` shift in `⌊log₂ max_h |A_{i,h}|⌋`. -/
theorem propMode_effectivePrecision_zpow_smul {m k : Type*} [Fintype k]
    (log2f : ℝ → ℝ) (P : ℕ) (Ahat : Matrix m k ℝ) (i : m) (hrow : ∃ h, Ahat i h ≠ 0) (r : ℤ)
    (hflog : flog2 log2f (rowSqNorm ((2 : ℝ) ^ r • Ahat) i) =
      flog2 log2f (rowSqNorm Ahat i) + 2 * (r : ℝ)) :
    effectivePrecision (propModeMu log2f P ((2 : ℝ) ^ r • Ahat) i) ((2 : ℝ) ^ r • Ahat) i =
      effectivePrecision (propModeMu log2f P Ahat i) Ahat i := by
  have hmax_pos : 0 < rowMaxAbs Ahat i := rowMaxAbs_pos_of_ne_zero Ahat i hrow
  have hmax_scaled : rowMaxAbs ((2 : ℝ) ^ r • Ahat) i = rowMaxAbs Ahat i * (2 : ℝ) ^ r := by
    rw [rowMaxAbs_smul_nonneg (by positivity), mul_comm]
  rw [effectivePrecision_def, effectivePrecision_def, propModeMu_def, propModeMu_def,
    binadeExponent_zpow_two, binadeExponent_zpow_two, propModeExp_def, propModeExp_def, hflog,
    hmax_scaled, binadeExponent_mul_zpow_two hmax_pos.ne' r]
  have hexp_eq :
      pPrimeProp P - 0.5 * (flog2 log2f (rowSqNorm Ahat i) + 2 * (r : ℝ) + 4 * u32) =
        (pPrimeProp P - 0.5 * (flog2 log2f (rowSqNorm Ahat i) + 4 * u32)) - (r : ℝ) := by
    ring
  rw [hexp_eq, Int.floor_sub_intCast]
  ring

end ProposedScaleInvariance

/-! ### Un-Squared Radical Counterexamples and Joint Intended-Domain Non-Vacuity -/

section ErrataAndSanity

/-- **Counterexample to placing an un-squared norm inside the square root** (contrast with
Equations (16)–(18), which write `√((P - 1) / 2) / ‖a_{i,:}‖₂ = √((P - 1) / (2 ‖a_{i,:}‖₂²))`):
for `P = 3` and `A = !![(2 : ℝ) ^ (-10 : ℤ)]` (`‖a_{0,:}‖₂ = 2⁻¹⁰ > 0`), the un-squared radical
`√((P - 1) / (2 * ‖a_{0,:}‖₂)) = 2^5` is strictly smaller than
`propModeMu (Real.logb 2) 3 A 0 ≥ 2^9`. -/
theorem errata_unSquared_norm_counterexample :
    let P : ℕ := 3
    let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (2 : ℝ) ^ (-10 : ℤ)
    Real.sqrt (((P : ℝ) - 1) / (2 * Real.sqrt (rowSqNorm A 0))) <
      propModeMu (Real.logb 2) P A 0 := by
  intro P A
  have hsq : rowSqNorm A 0 = (2 : ℝ) ^ (-20 : ℤ) := by
    simp only [rowSqNorm_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      A, Matrix.of_apply]
    rw [← zpow_natCast, ← _root_.zpow_mul]
    norm_num
  have hsqrt : Real.sqrt (rowSqNorm A 0) = (2 : ℝ) ^ (-10 : ℤ) := by
    rw [hsq]
    have hsplit : (2 : ℝ) ^ (-20 : ℤ) = (2 : ℝ) ^ (-10 : ℤ) * (2 : ℝ) ^ (-10 : ℤ) := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      norm_num
    rw [hsplit, Real.sqrt_mul_self (by positivity)]
  have hlhs : Real.sqrt (((P : ℝ) - 1) / (2 * Real.sqrt (rowSqNorm A 0))) = (2 : ℝ) ^ (5 : ℤ) := by
    rw [hsqrt]
    dsimp only [P]; norm_num
    rw [show (1024 : ℝ) = 32 * 32 by norm_num, Real.sqrt_mul_self (by norm_num)]
  have hpProp_ge : (0 : ℝ) ≤ pPrimeProp P := by
    have hlog : Real.logb 2 ((P : ℝ) - 1) / 2 - 0.5 = 0 := by
      dsimp only [P]
      norm_num
    rw [pPrimeProp_def, hlog, singleDown_def, rdBinade_zero]
  have hflog : flog2 (Real.logb 2) (rowSqNorm A 0) = -20 := by
    rw [hsq, flog2_def, binadeExponent_zpow_two, div_self (by positivity), Real.logb_one,
      zero_add]
    have hneg20 : ((-20 : ℤ) : ℝ) = -((20 : ℝ)) := by norm_num
    have hbin : IsBinaryFloat 24 (-20) := by
      rw [isBinaryFloat_iff]
      right
      refine ⟨4, -(5 * 2 ^ 21), by decide, by decide, by norm_num⟩
    rw [hneg20, singleUp_def]
    exact ruBinade_eq_self_of_isBinaryFloat (by norm_num) hbin
  have hexp_ge : (9 : ℤ) ≤ propModeExp (Real.logb 2) P (rowSqNorm A 0) := by
    rw [propModeExp_def, hflog, Int.le_floor]
    have hu : 4 * u32 < 1 := four_mul_u32_lt_one
    push_cast
    linarith
  have hrhs : (2 : ℝ) ^ (9 : ℤ) ≤ propModeMu (Real.logb 2) P A 0 := by
    rw [propModeMu_def]
    exact zpow_le_zpow_right₀ (by norm_num) hexp_ge
  rw [hlhs]
  linarith [show (2 : ℝ) ^ (5 : ℤ) < (2 : ℝ) ^ (9 : ℤ) by norm_num]

/-- **Counterexample showing an un-squared radical bound is insufficient for the Cauchy–Schwarz
CRT condition** (contrast with Equation (16), which places `‖a‖₂` and `‖b‖₂` outside the square
root): for `P = 3` and `‖a‖₂ = ‖b‖₂ = 4`, setting `μ = √((P - 1) / (2 ‖a‖₂)) = 1/2` and
`ν = √((P - 1) / (2 ‖b‖₂)) = 1/2` gives `2 μ ‖a‖₂ ‖b‖₂ ν = 8 > 2 = P - 1`. -/
theorem errata_unSquared_norm_insufficient :
    let P : ℕ := 3
    let normA : ℝ := 4
    let normB : ℝ := 4
    let μ : ℝ := Real.sqrt (((P : ℝ) - 1) / (2 * normA))
    let ν : ℝ := Real.sqrt (((P : ℝ) - 1) / (2 * normB))
    μ ≤ Real.sqrt (((P : ℝ) - 1) / (2 * normA)) ∧
      ν ≤ Real.sqrt (((P : ℝ) - 1) / (2 * normB)) ∧
      (P : ℝ) - 1 < 2 * μ * normA * normB * ν := by
  intro P normA normB μ ν
  refine ⟨le_rfl, le_rfl, ?_⟩
  have hμ : μ = 1 / 2 := by
    dsimp only [μ, P, normA]
    norm_num
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.sqrt_mul_self (by norm_num)]
    norm_num
  have hν : ν = 1 / 2 := by
    dsimp only [ν, P, normB]
    norm_num
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.sqrt_mul_self (by norm_num)]
    norm_num
  rw [hμ, hν]
  dsimp only [P, normA, normB]
  norm_num

/-- **Joint Intended-Domain Non-Vacuity**: end-to-end instantiation of Ozaki Scheme II with the
20 GEMMul8 moduli (`gemmul8Moduli20`), constructive modular inverses (`os2ModularInverse`), FP32
rounded `log₂` (`fun x ↦ single (Real.logb 2 x)`), and a concrete non-degenerate `2 × 2` matrix
pair `A, B` with mixed signs and scales, certifying that all hypotheses of
`propMode_exact_crt_recovery` hold simultaneously and `os2CDoublePrime` recovers `A' * B'`
identically. -/
theorem proposedMethod_joint_nonvacuity :
    let p := gemmul8Moduli20
    let P := os2ModulusProduct p
    let q := os2ModularInverse p
    let log2f := fun x : ℝ ↦ single (Real.logb 2 x)
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, (2 : ℝ) ^ (-3 : ℤ); (2 : ℝ) ^ (4 : ℤ), -3]
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![2, -1; (1 / 2 : ℝ), 4]
    let A' := os2ScaleLeft (propModeMu log2f P A) A
    let B' := os2ScaleRight (propModeNu log2f P B) B
    (∀ r, 2 ≤ p r) ∧
      Pairwise (Nat.Coprime on p) ∧
      Log2fApprox log2f ∧
      os2Condition P A' B' ∧
      os2CDoublePrime p q A' B' = A' * B' := by
  refine ⟨gemmul8Moduli20_ge_two, gemmul8Moduli20_pairwise_coprime, log2fApprox_single_logb, ?_, ?_⟩
  · exact propMode_os2Condition log2fApprox_single_logb
      (two_le_os2ModulusProduct gemmul8Moduli20_ge_two) _ _
  · exact propMode_exact_crt_recovery gemmul8Moduli20_ge_two gemmul8Moduli20_pairwise_coprime
      (os2Cofactor_mul_modularInverse_modEq gemmul8Moduli20_ge_two gemmul8Moduli20_pairwise_coprime)
      log2fApprox_single_logb _ _

end ErrataAndSanity

end Papers.arxiv_2606_29129
