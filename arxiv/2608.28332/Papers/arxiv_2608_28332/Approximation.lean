module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yotam Svoray, "The Algebraicity Problem for
   Hard-Core Entropy Constants on the Discrete Hypertori", arXiv:2608.28332v2,
   https://arxiv.org/abs/2608.28332. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Height.PolyEval
public import Papers.arxiv_2608_28332.Asymptotics
public import TauCeti.NumberTheory.Height.Absolute
public import TauCeti.NumberTheory.Height.MahlerMeasure
public import TauCeti.NumberTheory.Height.NumberField

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import TauCeti.NumberTheory.Height.FiniteOrder

/-!
# Weil Height Approximation Bounds and Transcendence Criteria for `κ_d`

Mahler-measure Liouville lower bounds, exact Weil heights of normalized discrete-torus roots
`γ_n = a_d(n)^{1 / n^d}`, Northcott unboundedness across dimensions, quantitative Archimedean gap
and degree-growth bounds for algebraic hard-core entropy constants `κ_d`, and resulting
transcendence criteria (`arXiv:2608.28332v2`), verified under standard Lean axioms.

## Main declarations

- **Mahler measure, Weil height, and Liouville's inequality**:
  `absLogHeight₁_eq_log_mahlerMeasure_div_finrank`, `one_le_norm_mul_mahlerMeasure`,
  `neg_log_norm_le_natDegree_mul_absLogHeight₁`, `neg_log_norm_le_finrank_mul_absLogHeight₁`,
  `neg_log_abs_le_natDegree_mul_absLogHeight₁`, `neg_log_abs_le_finrank_mul_absLogHeight₁`.
- **Integrality, conjugates, and Weil height of `γ_n`**:
  `torusRoot_pow`, `one_lt_torusRoot`, `torusRoot_le_two`, `torusRoot_mem_Ioc`,
  `isIntegral_torusRoot`, `isAlgebraic_torusRoot`, `norm_eq_torusRoot_of_mem_aroots`,
  `norm_conjugate_torusRoot_eq`, `mahlerMeasure_torusRoot`, `absLogHeight₁_torusRoot`,
  `absLogHeight₁_torusRoot_mem_Ioc`.
- **Northcott unboundedness across dimensions**:
  `finite_setOf_absLogHeight₁_le`, `sqrt_two_lt_hardCoreConst`,
  `not_bounded_degree_and_height_hardCoreConst`,
  `not_bounded_finrank_and_height_hardCoreConst`.
- **Master approximation bounds and degree growth**:
  `neg_div_log_abs_indepCountTorus_sub_pow_le`,
  `neg_div_log_abs_indepCountTorus_sub_pow_le_finrank`,
  `div_neg_log_abs_torusRoot_sub_le_natDegree`, `abs_torusRoot_sub_hardCoreConst_le`,
  `div_log_sub_le_div_neg_log_abs_torusRoot_sub`, `div_log_sub_le_natDegree_torusRoot`,
  `div_log_sub_le_natDegree_torusRoot_finrank`, `tendsto_natDegree_torusRoot_atTop`.
- **Transcendence criteria for `κ_d`**:
  `transcendental_hardCoreConst_of_tendsto_neg_div_log`,
  `transcendental_hardCoreConst_of_exists_natDegree_le`,
  `transcendental_hardCoreConst_of_bddAbove_natDegree`,
  `transcendental_hardCoreConst_of_tendsto_or_bddAbove`.

## Source correspondence

Corresponds to `v6.tex`:
- Mahler measure & logarithmic Weil height definition and remark (`v6.tex:1097–1107`): realized
  directly on canonical `TauCeti.mahlerMeasure` and `NumberField.absLogHeight₁` via
  `TauCeti.mahlerMeasure_eq_leadingCoeff_mul_prod`,
  `TauCeti.log_mahlerMeasure_eq_mul_absLogHeight₁`, `NumberField.zero_le_absLogHeight₁`,
  `NumberField.absLogHeight₁_add_le`, `NumberField.absLogHeight₁_sub_le`, and
  `absLogHeight₁_eq_log_mahlerMeasure_div_finrank`.
- `\label{lem:liouville}` (`v6.tex:1110–1119`): `one_le_norm_mul_mahlerMeasure`,
  `neg_log_norm_le_natDegree_mul_absLogHeight₁`, `neg_log_norm_le_finrank_mul_absLogHeight₁`,
  `neg_log_abs_le_natDegree_mul_absLogHeight₁`, `neg_log_abs_le_finrank_mul_absLogHeight₁`.
- `\label{lem:betaheight}` (`v6.tex:1121–1131`): `one_lt_torusRoot`, `torusRoot_le_two`,
  `torusRoot_mem_Ioc`, `isIntegral_torusRoot`, `norm_eq_torusRoot_of_mem_aroots`,
  `norm_conjugate_torusRoot_eq`, `mahlerMeasure_torusRoot`, `absLogHeight₁_torusRoot`,
  `absLogHeight₁_torusRoot_mem_Ioc`.
- Northcott remark (`v6.tex:1133–1135`): `finite_setOf_absLogHeight₁_le`,
  `sqrt_two_lt_hardCoreConst`, `not_bounded_degree_and_height_hardCoreConst`,
  `not_bounded_finrank_and_height_hardCoreConst`.
- `\label{thm:master}` (`v6.tex:1139–1168`): `neg_div_log_abs_indepCountTorus_sub_pow_le`,
  `neg_div_log_abs_indepCountTorus_sub_pow_le_finrank`,
  `div_neg_log_abs_torusRoot_sub_le_natDegree`, `abs_torusRoot_sub_hardCoreConst_le`,
  `div_log_sub_le_div_neg_log_abs_torusRoot_sub`, `div_log_sub_le_natDegree_torusRoot`,
  `div_log_sub_le_natDegree_torusRoot_finrank`, `tendsto_natDegree_torusRoot_atTop`.
- Transcendence corollary (`v6.tex:1173–1180`):
  `transcendental_hardCoreConst_of_tendsto_neg_div_log`,
  `transcendental_hardCoreConst_of_exists_natDegree_le`,
  `transcendental_hardCoreConst_of_bddAbove_natDegree`,
  `transcendental_hardCoreConst_of_tendsto_or_bddAbove`.
-/

public section

namespace Papers.arxiv_2608_28332

open Filter IntermediateField Module NumberField Polynomial Topology

/-! ### 1. Mahler Measure, Logarithmic Weil Height, and Liouville's Inequality -/

/-- For every `ℚ`-algebraic element `γ` of a characteristic-zero field, the absolute logarithmic
Weil height equals `(1 / [ℚ(γ) : ℚ]) * log M(γ)`. -/
theorem absLogHeight₁_eq_log_mahlerMeasure_div_finrank {F : Type*} [Field F] [CharZero F]
    {γ : F} (hγ : IsAlgebraic ℚ γ) :
    absLogHeight₁ γ = Real.log (TauCeti.mahlerMeasure γ) / (finrank ℚ ℚ⟮γ⟯ : ℝ) := by
  have hint : IsIntegral ℚ γ := hγ.isIntegral
  have hdeg_pos : 0 < (minpoly ℚ γ).natDegree := minpoly.natDegree_pos hint
  have hdeg_ne : ((minpoly ℚ γ).natDegree : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdeg_pos.ne'
  rw [IntermediateField.adjoin.finrank hint, TauCeti.log_mahlerMeasure_eq_mul_absLogHeight₁,
    mul_div_cancel_left₀ _ hdeg_ne]

private theorem multiset_prod_norm_le_prod_max_one (s : Multiset ℂ) :
    (s.map norm).prod ≤ (s.map fun z : ℂ ↦ max 1 ‖z‖).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    refine mul_le_mul (le_max_right 1 ‖a‖) ih ?_ (by positivity)
    exact Multiset.prod_nonneg fun r hr ↦ by
      rcases Multiset.mem_map.mp hr with ⟨z, _, rfl⟩
      exact norm_nonneg z

/-- For every nonzero `ℚ`-algebraic complex number `γ`, its complex norm and Mahler measure
satisfy `1 ≤ ‖γ‖ * M(γ)`. -/
theorem one_le_norm_mul_mahlerMeasure {γ : ℂ} (hγ : IsAlgebraic ℚ γ) (hγ0 : γ ≠ 0) :
    1 ≤ ‖γ‖ * TauCeti.mahlerMeasure γ := by
  have hint : IsIntegral ℚ γ := hγ.isIntegral
  let P : ℂ[X] := (minpoly ℚ γ).map (algebraMap ℚ ℂ)
  have hP_monic : P.Monic := (minpoly.monic hint).map (algebraMap ℚ ℂ)
  have hP_splits : P.Splits := IsAlgClosed.splits P
  have hcoeff_rat := TauCeti.coeff_primitiveMinpoly hγ 0
  have hcoeff_cpx : (((TauCeti.primitiveMinpoly γ).coeff 0 : ℤ) : ℂ) =
      ((TauCeti.primitiveMinpoly γ).leadingCoeff : ℂ) * P.coeff 0 := by
    have hcast := congr_arg (algebraMap ℚ ℂ) hcoeff_rat
    simpa [P, Polynomial.coeff_map] using hcast
  have hc0_ne : (TauCeti.primitiveMinpoly γ).coeff 0 ≠ 0 :=
    TauCeti.coeff_zero_primitiveMinpoly_ne_zero hγ0
  have hc0_ge : (1 : ℝ) ≤ ‖(((TauCeti.primitiveMinpoly γ).coeff 0 : ℤ) : ℂ)‖ := by
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hc0_ne
  have hlc_pos : 0 < (TauCeti.primitiveMinpoly γ).leadingCoeff :=
    TauCeti.leadingCoeff_primitiveMinpoly_pos γ
  have hnorm_P0 : ‖P.coeff 0‖ = (((minpoly ℚ γ).aroots ℂ).map norm).prod := by
    rw [hP_splits.coeff_zero_eq_prod_roots_of_monic hP_monic, norm_mul, norm_pow, norm_neg,
      norm_one, one_pow, one_mul, Multiset.norm_prod, Polynomial.aroots_def]
  have hnorm_eq : ‖(((TauCeti.primitiveMinpoly γ).coeff 0 : ℤ) : ℂ)‖ =
      ((TauCeti.primitiveMinpoly γ).leadingCoeff : ℝ) *
        (((minpoly ℚ γ).aroots ℂ).map norm).prod := by
    rw [hcoeff_cpx, norm_mul, Complex.norm_intCast, abs_of_pos (by exact_mod_cast hlc_pos),
      hnorm_P0]
  have hmem : γ ∈ (minpoly ℚ γ).aroots ℂ :=
    Polynomial.mem_aroots.mpr ⟨minpoly.ne_zero hint, minpoly.aeval ℚ γ⟩
  let R : Multiset ℂ := (minpoly ℚ γ).aroots ℂ
  have hcons : γ ::ₘ R.erase γ = R := Multiset.cons_erase hmem
  have hprod_le : (R.map norm).prod ≤ ‖γ‖ * (R.map fun z : ℂ ↦ max 1 ‖z‖).prod := by
    rw [← hcons, Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
      ← mul_assoc, mul_comm ‖γ‖ (max 1 ‖γ‖), mul_assoc]
    have hrest_le := multiset_prod_norm_le_prod_max_one (R.erase γ)
    have hrest_nn : 0 ≤ ((R.erase γ).map fun z : ℂ ↦ max 1 ‖z‖).prod :=
      Multiset.prod_nonneg fun r hr ↦ by
        rcases Multiset.mem_map.mp hr with ⟨z, _, rfl⟩
        positivity
    calc ‖γ‖ * ((R.erase γ).map norm).prod
        ≤ ‖γ‖ * ((R.erase γ).map fun z : ℂ ↦ max 1 ‖z‖).prod :=
          mul_le_mul_of_nonneg_left hrest_le (norm_nonneg γ)
      _ = 1 * (‖γ‖ * ((R.erase γ).map fun z : ℂ ↦ max 1 ‖z‖).prod) := (one_mul _).symm
      _ ≤ max 1 ‖γ‖ * (‖γ‖ * ((R.erase γ).map fun z : ℂ ↦ max 1 ‖z‖).prod) :=
          mul_le_mul_of_nonneg_right (le_max_left 1 ‖γ‖) (mul_nonneg (norm_nonneg γ) hrest_nn)
  calc (1 : ℝ) ≤ ((TauCeti.primitiveMinpoly γ).leadingCoeff : ℝ) * (R.map norm).prod :=
        hnorm_eq ▸ hc0_ge
    _ ≤ ((TauCeti.primitiveMinpoly γ).leadingCoeff : ℝ) *
          (‖γ‖ * (R.map fun z : ℂ ↦ max 1 ‖z‖).prod) :=
        mul_le_mul_of_nonneg_left hprod_le (by exact_mod_cast hlc_pos.le)
    _ = ‖γ‖ * TauCeti.mahlerMeasure γ := by
        rw [TauCeti.mahlerMeasure_eq_leadingCoeff_mul_prod]
        dsimp [R]
        ring

/-- Liouville lower bound in logarithmic Weil-height form on `ℂ`: every nonzero `ℚ`-algebraic
complex number `γ` satisfies `-log ‖γ‖ ≤ deg(γ) * h(γ)`. -/
theorem neg_log_norm_le_natDegree_mul_absLogHeight₁ {γ : ℂ} (hγ : IsAlgebraic ℚ γ)
    (hγ0 : γ ≠ 0) :
    -Real.log ‖γ‖ ≤ ((minpoly ℚ γ).natDegree : ℝ) * absLogHeight₁ γ := by
  have hmul := one_le_norm_mul_mahlerMeasure hγ hγ0
  have hM_pos : 0 < TauCeti.mahlerMeasure γ :=
    zero_lt_one.trans_le (TauCeti.one_le_mahlerMeasure γ)
  have hlog := Real.log_le_log zero_lt_one hmul
  rw [Real.log_one, Real.log_mul (norm_pos_iff.mpr hγ0).ne' hM_pos.ne',
    TauCeti.log_mahlerMeasure_eq_mul_absLogHeight₁] at hlog
  linarith

/-- Liouville lower bound on `ℂ` written in terms of the field extension degree `[ℚ(γ) : ℚ]`:
every nonzero `ℚ`-algebraic complex number `γ` satisfies `-log ‖γ‖ ≤ [ℚ(γ) : ℚ] * h(γ)`. -/
theorem neg_log_norm_le_finrank_mul_absLogHeight₁ {γ : ℂ} (hγ : IsAlgebraic ℚ γ) (hγ0 : γ ≠ 0) :
    -Real.log ‖γ‖ ≤ (finrank ℚ ℚ⟮γ⟯ : ℝ) * absLogHeight₁ γ := by
  rw [IntermediateField.adjoin.finrank hγ.isIntegral]
  exact neg_log_norm_le_natDegree_mul_absLogHeight₁ hγ hγ0

/-- Liouville lower bound in logarithmic Weil-height form on `ℝ`: every nonzero `ℚ`-algebraic real
number `γ` satisfies `-log |γ| ≤ deg(γ) * h(γ)`. -/
theorem neg_log_abs_le_natDegree_mul_absLogHeight₁ {γ : ℝ} (hγ : IsAlgebraic ℚ γ) (hγ0 : γ ≠ 0) :
    -Real.log |γ| ≤ ((minpoly ℚ γ).natDegree : ℝ) * absLogHeight₁ γ := by
  have hγ_cpx : IsAlgebraic ℚ (algebraMap ℝ ℂ γ) := by
    rw [isAlgebraic_iff_isIntegral]
    exact IsIntegral.map (IsScalarTower.toAlgHom ℚ ℝ ℂ) hγ.isIntegral
  have hγ0_cpx : algebraMap ℝ ℂ γ ≠ 0 :=
    (map_ne_zero_iff (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective).mpr hγ0
  have h := neg_log_norm_le_natDegree_mul_absLogHeight₁ hγ_cpx hγ0_cpx
  have hmin : minpoly ℚ (algebraMap ℝ ℂ γ) = minpoly ℚ γ :=
    minpoly.algebraMap_eq (algebraMap ℝ ℂ).injective γ
  rw [hmin, absLogHeight₁_map] at h
  simpa [Complex.norm_real] using h

/-- Liouville lower bound on `ℝ` written in terms of the field extension degree `[ℚ(γ) : ℚ]`:
every nonzero `ℚ`-algebraic real number `γ` satisfies `-log |γ| ≤ [ℚ(γ) : ℚ] * h(γ)`. -/
theorem neg_log_abs_le_finrank_mul_absLogHeight₁ {γ : ℝ} (hγ : IsAlgebraic ℚ γ) (hγ0 : γ ≠ 0) :
    -Real.log |γ| ≤ (finrank ℚ ℚ⟮γ⟯ : ℝ) * absLogHeight₁ γ := by
  rw [IntermediateField.adjoin.finrank hγ.isIntegral]
  exact neg_log_abs_le_natDegree_mul_absLogHeight₁ hγ hγ0

/-! ### 2. Integrality, Conjugates, and Weil Height of Torus Approximants `γ_n` -/

/-- For `n ≥ 1`, raising `γ_n = a_d(n)^{1 / n^d}` to the power `n^d` recovers `a_d(n)`. -/
theorem torusRoot_pow {d n : ℕ} (hn : 1 ≤ n) :
    torusRoot d n ^ (n ^ d) = indepCountTorus d n := by
  have hnd_ne : n ^ d ≠ 0 := (pow_pos hn d).ne'
  rw [torusRoot_def, one_div, ← Nat.cast_pow]
  exact Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) hnd_ne

/-- For `n ≥ 1`, the normalized torus root `γ_n = a_d(n)^{1 / n^d}` satisfies `1 < γ_n`. -/
theorem one_lt_torusRoot {d n : ℕ} (hn : 1 ≤ n) : 1 < torusRoot d n := by
  have ha : (1 : ℝ) < indepCountTorus d n :=
    lt_of_lt_of_le one_lt_two (by exact_mod_cast two_le_indepCountTorus (d := d) hn)
  rw [torusRoot_def]
  exact Real.one_lt_rpow ha (by positivity)

/-- For `n ≥ 1`, the normalized torus root `γ_n` is strictly positive. -/
theorem torusRoot_pos {d n : ℕ} (hn : 1 ≤ n) : 0 < torusRoot d n :=
  zero_lt_one.trans (one_lt_torusRoot hn)

/-- For `n ≥ 1`, the normalized torus root `γ_n = a_d(n)^{1 / n^d}` satisfies `γ_n ≤ 2`. -/
theorem torusRoot_le_two {d n : ℕ} (hn : 1 ≤ n) : torusRoot d n ≤ 2 := by
  have hnd_pos : (0 : ℝ) < (n : ℝ) ^ d := by positivity
  rw [torusRoot_def]
  calc (indepCountTorus d n : ℝ) ^ (1 / ((n : ℝ) ^ d))
      ≤ ((2 ^ (n ^ d) : ℕ) : ℝ) ^ (1 / ((n : ℝ) ^ d)) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _)
          (Nat.cast_le.mpr (indepCountTorus_le_two_pow d n)) (by positivity)
    _ = 2 := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          Nat.cast_pow, one_div, mul_inv_cancel₀ hnd_pos.ne', Real.rpow_one]

/-- For `n ≥ 1`, the normalized torus root `γ_n` lies in `(1, 2]`. -/
theorem torusRoot_mem_Ioc {d n : ℕ} (hn : 1 ≤ n) : torusRoot d n ∈ Set.Ioc 1 2 :=
  ⟨one_lt_torusRoot hn, torusRoot_le_two hn⟩

/-- For `n ≥ 1`, `γ_n = a_d(n)^{1 / n^d}` is an algebraic integer (`IsIntegral ℤ`). -/
theorem isIntegral_torusRoot {d n : ℕ} (hn : 1 ≤ n) : IsIntegral ℤ (torusRoot d n) := by
  refine ⟨X ^ (n ^ d) - C (indepCountTorus d n : ℤ),
    Polynomial.monic_X_pow_sub_C _ (pow_pos hn d).ne', ?_⟩
  simp [torusRoot_pow hn]

/-- For `n ≥ 1`, `γ_n = a_d(n)^{1 / n^d}` is algebraic over `ℚ`. -/
theorem isAlgebraic_torusRoot {d n : ℕ} (hn : 1 ≤ n) : IsAlgebraic ℚ (torusRoot d n) := by
  rw [isAlgebraic_iff_isIntegral]
  refine ⟨X ^ (n ^ d) - C (indepCountTorus d n : ℚ),
    Polynomial.monic_X_pow_sub_C _ (pow_pos hn d).ne', ?_⟩
  simp [torusRoot_pow hn]

/-- For `n ≥ 1`, every complex root `z` of `minpoly ℚ (torusRoot d n)` in `aroots ℂ` has complex
norm equal to `torusRoot d n`. -/
theorem norm_eq_torusRoot_of_mem_aroots {d n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : z ∈ (minpoly ℚ (torusRoot d n)).aroots ℂ) : ‖z‖ = torusRoot d n := by
  let Q : ℚ[X] := X ^ (n ^ d) - C (indepCountTorus d n : ℚ)
  have hQ_root : Polynomial.aeval (torusRoot d n) Q = 0 := by
    simp [Q, torusRoot_pow hn]
  have hdvd : minpoly ℚ (torusRoot d n) ∣ Q := minpoly.dvd ℚ (torusRoot d n) hQ_root
  have hz_Q : Polynomial.aeval z Q = 0 :=
    aeval_eq_zero_of_dvd_aeval_eq_zero hdvd (Polynomial.mem_aroots.mp hz).2
  have hz_pow : z ^ (n ^ d) = (indepCountTorus d n : ℂ) := by
    simpa [Q, sub_eq_zero] using hz_Q
  have hnorm_pow : ‖z‖ ^ (n ^ d) = torusRoot d n ^ (n ^ d) := by
    calc ‖z‖ ^ (n ^ d) = ‖z ^ (n ^ d)‖ := (norm_pow z (n ^ d)).symm
      _ = ‖(indepCountTorus d n : ℂ)‖ := by rw [hz_pow]
      _ = (indepCountTorus d n : ℝ) := Complex.norm_natCast _
      _ = torusRoot d n ^ (n ^ d) := (torusRoot_pow hn).symm
  exact (pow_left_inj₀ (norm_nonneg z) (torusRoot_nonneg d n) (pow_pos hn d).ne').mp hnorm_pow

/-- For `n ≥ 1`, every complex Galois conjugate `z ∈ (minpoly ℚ (torusRoot d n)).rootSet ℂ` has
complex norm equal to `torusRoot d n`. -/
theorem norm_conjugate_torusRoot_eq {d n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : z ∈ (minpoly ℚ (torusRoot d n)).rootSet ℂ) : ‖z‖ = torusRoot d n :=
  norm_eq_torusRoot_of_mem_aroots hn
    (Polynomial.mem_aroots.mpr (Polynomial.mem_rootSet.mp hz))

/-- For `n ≥ 1`, the Mahler measure of `γ_n` equals `γ_n ^ deg(γ_n)`. -/
theorem mahlerMeasure_torusRoot {d n : ℕ} (hn : 1 ≤ n) :
    TauCeti.mahlerMeasure (torusRoot d n) =
      torusRoot d n ^ (minpoly ℚ (torusRoot d n)).natDegree := by
  let γ := torusRoot d n
  have hintℤ : IsIntegral ℤ γ := isIntegral_torusRoot hn
  have hlc : (TauCeti.primitiveMinpoly γ).leadingCoeff = 1 := by
    rw [TauCeti.primitiveMinpoly_eq_minpoly_int hintℤ]
    exact (minpoly.monic hintℤ).leadingCoeff
  have hsplits : ((minpoly ℚ γ).map (algebraMap ℚ ℂ)).Splits := IsAlgClosed.splits _
  have hcard : ((minpoly ℚ γ).aroots ℂ).card = (minpoly ℚ γ).natDegree := by
    rw [Polynomial.aroots_def, ← hsplits.natDegree_eq_card_roots, Polynomial.natDegree_map]
  have hmap : (((minpoly ℚ γ).aroots ℂ).map fun z : ℂ ↦ max 1 ‖z‖) =
      Multiset.replicate (minpoly ℚ γ).natDegree γ := by
    have hcongr : (((minpoly ℚ γ).aroots ℂ).map fun z : ℂ ↦ max 1 ‖z‖) =
        (((minpoly ℚ γ).aroots ℂ).map fun _ : ℂ ↦ γ) :=
      Multiset.map_congr rfl fun z hz ↦ by
        rw [norm_eq_torusRoot_of_mem_aroots hn hz, max_eq_right (one_lt_torusRoot hn).le]
    rw [hcongr, Multiset.map_const', hcard]
  rw [TauCeti.mahlerMeasure_eq_leadingCoeff_mul_prod, hlc, Int.cast_one, one_mul, hmap,
    Multiset.prod_replicate]

/-- For `n ≥ 1`, the absolute logarithmic Weil height of `γ_n` equals `log γ_n`. -/
theorem absLogHeight₁_torusRoot {d n : ℕ} (hn : 1 ≤ n) :
    absLogHeight₁ (torusRoot d n) = Real.log (torusRoot d n) := by
  have hdeg_pos : 0 < (minpoly ℚ (torusRoot d n)).natDegree :=
    minpoly.natDegree_pos (isAlgebraic_torusRoot hn).isIntegral
  have hdeg_ne : ((minpoly ℚ (torusRoot d n)).natDegree : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hdeg_pos.ne'
  have hlog := TauCeti.log_mahlerMeasure_eq_mul_absLogHeight₁ (torusRoot d n)
  rw [mahlerMeasure_torusRoot hn, Real.log_pow] at hlog
  exact mul_left_cancel₀ hdeg_ne hlog.symm

/-- For `n ≥ 1`, the absolute logarithmic Weil height `h(γ_n)` lies in `(0, log 2]`. -/
theorem absLogHeight₁_torusRoot_mem_Ioc {d n : ℕ} (hn : 1 ≤ n) :
    absLogHeight₁ (torusRoot d n) ∈ Set.Ioc 0 (Real.log 2) := by
  rw [absLogHeight₁_torusRoot hn]
  exact ⟨Real.log_pos (one_lt_torusRoot hn),
    Real.log_le_log (torusRoot_pos hn) (torusRoot_le_two hn)⟩

/-! ### 3. Northcott Unboundedness Across Dimensions -/

/-- Northcott's finiteness theorem in logarithmic Weil-height form: in any characteristic-zero
field, there are only finitely many `ℚ`-algebraic elements of degree at most `D` and absolute
logarithmic Weil height at most `H`. -/
theorem finite_setOf_absLogHeight₁_le {F : Type*} [Field F] [CharZero F] (D : ℕ) (H : ℝ) :
    {x : F | IsAlgebraic ℚ x ∧ (minpoly ℚ x).natDegree ≤ D ∧ absLogHeight₁ x ≤ H}.Finite := by
  refine (TauCeti.finite_setOf_absMulHeight₁_le (F := F) D (Real.exp H)).subset ?_
  rintro x ⟨hx, hdeg, hH⟩
  refine ⟨hx, hdeg, ?_⟩
  have hpos : 0 < absMulHeight₁ x := zero_lt_one.trans_le (one_le_absMulHeight₁ x)
  rw [← Real.exp_log hpos]
  exact Real.exp_le_exp.mpr hH

/-- For every finite dimension `d ≥ 1`, the hard-core entropy constant strictly exceeds `√2`. -/
theorem sqrt_two_lt_hardCoreConst {d : ℕ} (hd : 1 ≤ d) : Real.sqrt 2 < hardCoreConst d :=
  (sqrt_two_lt_conflictLowerBound hd).trans_le (conflictLowerBound_le_hardCoreConst hd)

/-- If `κ_d` is algebraic over `ℚ` along an infinite set `S` of dimensions, then the algebraic
degrees `deg(κ_d)` and absolute logarithmic Weil heights `h(κ_d)` cannot both remain bounded on
`S`. -/
theorem not_bounded_degree_and_height_hardCoreConst {S : Set ℕ} (hS : S.Infinite)
    (halg : ∀ d ∈ S, IsAlgebraic ℚ (hardCoreConst d)) :
    ¬ ∃ (D : ℕ) (H : ℝ), ∀ d ∈ S,
        (minpoly ℚ (hardCoreConst d)).natDegree ≤ D ∧ absLogHeight₁ (hardCoreConst d) ≤ H := by
  rintro ⟨D, H, hDH⟩
  let A : Set ℝ :=
    {x : ℝ | IsAlgebraic ℚ x ∧ (minpoly ℚ x).natDegree ≤ D ∧ absLogHeight₁ x ≤ H}
  have hA_fin : (A \ {Real.sqrt 2}).Finite := (finite_setOf_absLogHeight₁_le D H).sdiff
  have hU_open : IsOpen (A \ {Real.sqrt 2})ᶜ := hA_fin.isClosed.isOpen_compl
  have hsqrt_mem : Real.sqrt 2 ∈ (A \ {Real.sqrt 2})ᶜ := by simp
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (tendsto_hardCoreConst_sqrt_two.eventually (hU_open.mem_nhds hsqrt_mem))
  obtain ⟨d, hd_mem⟩ := (hS.sdiff (Finset.finite_toSet (Finset.range (max N 1)))).nonempty
  rcases hd_mem with ⟨hdS, hd_not_range⟩
  have hd_ge_max : max N 1 ≤ d := not_lt.mp (by simpa [Finset.mem_range] using hd_not_range)
  have hdN : N ≤ d := (le_max_left N 1).trans hd_ge_max
  have hd1 : 1 ≤ d := (le_max_right N 1).trans hd_ge_max
  have hκ_mem_A : hardCoreConst d ∈ A := ⟨halg d hdS, (hDH d hdS).1, (hDH d hdS).2⟩
  have hκ_ne : hardCoreConst d ≠ Real.sqrt 2 := (sqrt_two_lt_hardCoreConst hd1).ne'
  exact hN d hdN ⟨hκ_mem_A, hκ_ne⟩

/-- Extension-degree formulation of Northcott unboundedness: if `κ_d` is `ℚ`-algebraic along an
infinite set `S` of dimensions, `[ℚ(κ_d) : ℚ]` and `h(κ_d)` cannot both remain bounded on `S`. -/
theorem not_bounded_finrank_and_height_hardCoreConst {S : Set ℕ} (hS : S.Infinite)
    (halg : ∀ d ∈ S, IsAlgebraic ℚ (hardCoreConst d)) :
    ¬ ∃ (D : ℕ) (H : ℝ), ∀ d ∈ S,
        finrank ℚ ℚ⟮hardCoreConst d⟯ ≤ D ∧ absLogHeight₁ (hardCoreConst d) ≤ H := by
  rintro ⟨D, H, hDH⟩
  refine not_bounded_degree_and_height_hardCoreConst hS halg ⟨D, H, fun d hdS ↦ ?_⟩
  rw [← IntermediateField.adjoin.finrank (halg d hdS).isIntegral]
  exact hDH d hdS

/-! ### 4. Master Approximation Theorem and Quantitative Degree Growth -/

private theorem isAlgebraic_and_natDegree_le_of_mem_adjoin {F : Type*} [Field F] [CharZero F]
    {x y : F} (hx : IsAlgebraic ℚ x) (hy : y ∈ ℚ⟮x⟯) :
    IsAlgebraic ℚ y ∧ (minpoly ℚ y).natDegree ≤ (minpoly ℚ x).natDegree := by
  have hx_int : IsIntegral ℚ x := hx.isIntegral
  have : FiniteDimensional ℚ ℚ⟮x⟯ := IntermediateField.adjoin.finiteDimensional hx_int
  let y' : ℚ⟮x⟯ := ⟨y, hy⟩
  have hy'_int : IsIntegral ℚ y' := Algebra.IsIntegral.isIntegral y'
  have hy_int : IsIntegral ℚ y := IsIntegral.map ℚ⟮x⟯.val hy'_int
  have hmin : minpoly ℚ y = minpoly ℚ y' := minpoly.algebraMap_eq ℚ⟮x⟯.val.injective y'
  refine ⟨hy_int.isAlgebraic, ?_⟩
  rw [hmin, ← IntermediateField.adjoin.finrank hx_int]
  exact Nat.le_of_dvd Module.finrank_pos (minpoly.degree_dvd hy'_int)

private theorem isAlgebraic_sub_and_natDegree_le_mul {F : Type*} [Field F] [CharZero F]
    {x y : F} (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y) :
    IsAlgebraic ℚ (x - y) ∧
      (minpoly ℚ (x - y)).natDegree ≤ (minpoly ℚ x).natDegree * (minpoly ℚ y).natDegree := by
  have hx_int : IsIntegral ℚ x := hx.isIntegral
  have hy_int : IsIntegral ℚ y := hy.isIntegral
  have : FiniteDimensional ℚ ℚ⟮x⟯ := IntermediateField.adjoin.finiteDimensional hx_int
  have : FiniteDimensional ℚ ℚ⟮y⟯ := IntermediateField.adjoin.finiteDimensional hy_int
  let K : IntermediateField ℚ F := ℚ⟮x⟯ ⊔ ℚ⟮y⟯
  have hxK : x ∈ K := (le_sup_left : ℚ⟮x⟯ ≤ K) (IntermediateField.mem_adjoin_simple_self ℚ x)
  have hyK : y ∈ K := (le_sup_right : ℚ⟮y⟯ ≤ K) (IntermediateField.mem_adjoin_simple_self ℚ y)
  let z : K := ⟨x - y, K.sub_mem hxK hyK⟩
  have hz_int : IsIntegral ℚ z := Algebra.IsIntegral.isIntegral z
  have hxy_int : IsIntegral ℚ (x - y) := IsIntegral.map K.val hz_int
  have hmin : minpoly ℚ (x - y) = minpoly ℚ z := minpoly.algebraMap_eq K.val.injective z
  refine ⟨hxy_int.isAlgebraic, ?_⟩
  rw [hmin, ← IntermediateField.adjoin.finrank hx_int, ← IntermediateField.adjoin.finrank hy_int]
  exact (Nat.le_of_dvd Module.finrank_pos (minpoly.degree_dvd hz_int)).trans
    (IntermediateField.finrank_sup_le ℚ⟮x⟯ ℚ⟮y⟯)

private theorem abs_exp_sub_one_le_two_mul_abs {t : ℝ} (ht : |t| ≤ 1) :
    |Real.exp t - 1| ≤ 2 * |t| := by
  rcases le_or_gt 0 t with ht0 | ht_neg
  · have ht1 : t ≤ 1 := (le_abs_self t).trans ht
    have hexp_ge : 1 ≤ Real.exp t := Real.one_le_exp ht0
    have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
      (sub_nonneg.mpr ht1) ht0 (by ring)
    rw [Real.exp_zero] at hconv
    simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at hconv
    have hexp1 : Real.exp 1 < 3 := Real.exp_one_lt_three
    rw [abs_of_nonneg (sub_nonneg.mpr hexp_ge), abs_of_nonneg ht0]
    nlinarith
  · have hexp_le : Real.exp t ≤ 1 := Real.exp_le_one_iff.mpr ht_neg.le
    have hexp_ge : t + 1 ≤ Real.exp t := Real.add_one_le_exp t
    rw [abs_of_nonpos (sub_nonpos.mpr hexp_le), abs_of_neg ht_neg]
    linarith

/-- Archimedean gap bound: if `κ_d` is algebraic over `ℚ` of degree `D = deg(κ_d)` and logarithmic
Weil height `h₀ = h(κ_d)`, then for every `n ≥ 1` with `a_d(n) ≠ κ_d^{n^d}`,
`-(1 / n^d) * log |a_d(n) - κ_d^{n^d}| ≤ D * (log 2 + h₀) + D * log 2 / n^d`. -/
theorem neg_div_log_abs_indepCountTorus_sub_pow_le {d n : ℕ}
    (halg : IsAlgebraic ℚ (hardCoreConst d)) (hn : 1 ≤ n)
    (hne : (indepCountTorus d n : ℝ) ≠ hardCoreConst d ^ (n ^ d)) :
    -(1 / ((n : ℝ) ^ d)) * Real.log |(indepCountTorus d n : ℝ) - hardCoreConst d ^ (n ^ d)| ≤
      ((minpoly ℚ (hardCoreConst d)).natDegree : ℝ) *
          (Real.log 2 + absLogHeight₁ (hardCoreConst d)) +
        ((minpoly ℚ (hardCoreConst d)).natDegree : ℝ) * Real.log 2 / ((n : ℝ) ^ d) := by
  let α : ℝ := (indepCountTorus d n : ℝ) - hardCoreConst d ^ (n ^ d)
  let D : ℕ := (minpoly ℚ (hardCoreConst d)).natDegree
  have hα_ne : α ≠ 0 := sub_ne_zero.mpr hne
  have hα_mem : α ∈ ℚ⟮hardCoreConst d⟯ :=
    ℚ⟮hardCoreConst d⟯.sub_mem
      (by simp)
      (ℚ⟮hardCoreConst d⟯.pow_mem (IntermediateField.mem_adjoin_simple_self ℚ _) (n ^ d))
  obtain ⟨hα_alg, hα_deg⟩ := isAlgebraic_and_natDegree_le_of_mem_adjoin halg hα_mem
  have hliouv := neg_log_abs_le_natDegree_mul_absLogHeight₁ hα_alg hα_ne
  have hdeg_enlarge : ((minpoly ℚ α).natDegree : ℝ) * absLogHeight₁ α ≤
      (D : ℝ) * absLogHeight₁ α :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hα_deg) (zero_le_absLogHeight₁ α)
  have ha_alg : IsAlgebraic ℚ (indepCountTorus d n : ℝ) :=
    (isIntegral_natCast (R := ℚ) (B := ℝ) (indepCountTorus d n)).isAlgebraic
  have hpow_alg : IsAlgebraic ℚ (hardCoreConst d ^ (n ^ d)) :=
    (halg.isIntegral.pow (n ^ d)).isAlgebraic
  have hh_sub := absLogHeight₁_sub_le ha_alg hpow_alg
  rw [absLogHeight₁_natCast, absLogHeight₁_pow, Nat.cast_pow] at hh_sub
  have ha_pos : (0 : ℝ) < indepCountTorus d n := Nat.cast_pos.mpr (indepCountTorus_pos hn)
  have hlog_a : Real.log (indepCountTorus d n) ≤ ((n : ℝ) ^ d) * Real.log 2 := by
    have hle := Real.log_le_log ha_pos
      (show (indepCountTorus d n : ℝ) ≤ (2 : ℝ) ^ (n ^ d) by
        exact_mod_cast indepCountTorus_le_two_pow d n)
    rwa [Real.log_pow, Nat.cast_pow] at hle
  have hh_le : absLogHeight₁ α ≤
      ((n : ℝ) ^ d) * (Real.log 2 + absLogHeight₁ (hardCoreConst d)) + Real.log 2 := by
    dsimp [α]
    linarith
  have hmain : -Real.log |α| ≤
      (D : ℝ) * (((n : ℝ) ^ d) * (Real.log 2 + absLogHeight₁ (hardCoreConst d)) + Real.log 2) :=
    (hliouv.trans hdeg_enlarge).trans (mul_le_mul_of_nonneg_left hh_le (Nat.cast_nonneg D))
  have hnd_pos : (0 : ℝ) < (n : ℝ) ^ d := by positivity
  have hdiv := div_le_div_of_nonneg_right hmain hnd_pos.le
  calc -(1 / ((n : ℝ) ^ d)) * Real.log |α|
      = (-Real.log |α|) / ((n : ℝ) ^ d) := by ring
    _ ≤ ((D : ℝ) * (((n : ℝ) ^ d) * (Real.log 2 + absLogHeight₁ (hardCoreConst d)) +
          Real.log 2)) / ((n : ℝ) ^ d) := hdiv
    _ = (D : ℝ) * (Real.log 2 + absLogHeight₁ (hardCoreConst d)) +
          (D : ℝ) * Real.log 2 / ((n : ℝ) ^ d) := by
        field_simp [hnd_pos.ne']

/-- Extension-degree formulation of the Archimedean gap bound in terms of `[ℚ(κ_d) : ℚ]`. -/
theorem neg_div_log_abs_indepCountTorus_sub_pow_le_finrank {d n : ℕ}
    (halg : IsAlgebraic ℚ (hardCoreConst d)) (hn : 1 ≤ n)
    (hne : (indepCountTorus d n : ℝ) ≠ hardCoreConst d ^ (n ^ d)) :
    -(1 / ((n : ℝ) ^ d)) * Real.log |(indepCountTorus d n : ℝ) - hardCoreConst d ^ (n ^ d)| ≤
      (finrank ℚ ℚ⟮hardCoreConst d⟯ : ℝ) *
          (Real.log 2 + absLogHeight₁ (hardCoreConst d)) +
        (finrank ℚ ℚ⟮hardCoreConst d⟯ : ℝ) * Real.log 2 / ((n : ℝ) ^ d) := by
  rw [IntermediateField.adjoin.finrank halg.isIntegral]
  exact neg_div_log_abs_indepCountTorus_sub_pow_le halg hn hne

/-- Quantitative degree lower bound in terms of `|γ_n - κ_d|`: if `κ_d` is `ℚ`-algebraic, then for
every `n ≥ 1` with `a_d(n) ≠ κ_d^{n^d}`,
`-log |γ_n - κ_d| / (deg(κ_d) * (h(κ_d) + 2 * log 2)) ≤ deg(γ_n)`. -/
theorem div_neg_log_abs_torusRoot_sub_le_natDegree {d n : ℕ}
    (halg : IsAlgebraic ℚ (hardCoreConst d)) (hn : 1 ≤ n)
    (hne : (indepCountTorus d n : ℝ) ≠ hardCoreConst d ^ (n ^ d)) :
    -Real.log |torusRoot d n - hardCoreConst d| /
        (((minpoly ℚ (hardCoreConst d)).natDegree : ℝ) *
          (absLogHeight₁ (hardCoreConst d) + 2 * Real.log 2)) ≤
      ((minpoly ℚ (torusRoot d n)).natDegree : ℝ) := by
  let δ : ℝ := torusRoot d n - hardCoreConst d
  let D : ℕ := (minpoly ℚ (hardCoreConst d)).natDegree
  let C₁ : ℝ := absLogHeight₁ (hardCoreConst d) + 2 * Real.log 2
  have hδ_ne : δ ≠ 0 := by
    refine sub_ne_zero.mpr fun heq ↦ hne ?_
    rw [← heq, torusRoot_pow hn]
  have hγ_alg : IsAlgebraic ℚ (torusRoot d n) := isAlgebraic_torusRoot hn
  obtain ⟨hδ_alg, hδ_deg⟩ := isAlgebraic_sub_and_natDegree_le_mul hγ_alg halg
  have hliouv := neg_log_abs_le_natDegree_mul_absLogHeight₁ hδ_alg hδ_ne
  have hdeg_enlarge : ((minpoly ℚ δ).natDegree : ℝ) * absLogHeight₁ δ ≤
      (((minpoly ℚ (torusRoot d n)).natDegree : ℝ) * (D : ℝ)) * absLogHeight₁ δ := by
    refine mul_le_mul_of_nonneg_right ?_ (zero_le_absLogHeight₁ δ)
    exact_mod_cast hδ_deg
  have hh_δ : absLogHeight₁ δ ≤ C₁ := by
    have hsub := absLogHeight₁_sub_le hγ_alg halg
    have hγ_h := (absLogHeight₁_torusRoot_mem_Ioc (d := d) hn).2
    dsimp [δ, C₁]
    linarith
  have hD_pos : (0 : ℝ) < D :=
    Nat.cast_pos.mpr (minpoly.natDegree_pos halg.isIntegral)
  have hC₁_pos : 0 < C₁ := by
    have hh0 : 0 ≤ absLogHeight₁ (hardCoreConst d) := zero_le_absLogHeight₁ _
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    dsimp [C₁]
    linarith
  have hprod_le : -Real.log |δ| ≤
      ((minpoly ℚ (torusRoot d n)).natDegree : ℝ) * ((D : ℝ) * C₁) := by
    calc -Real.log |δ|
        ≤ (((minpoly ℚ (torusRoot d n)).natDegree : ℝ) * (D : ℝ)) * absLogHeight₁ δ :=
          hliouv.trans hdeg_enlarge
      _ ≤ (((minpoly ℚ (torusRoot d n)).natDegree : ℝ) * (D : ℝ)) * C₁ :=
          mul_le_mul_of_nonneg_left hh_δ (by positivity)
      _ = ((minpoly ℚ (torusRoot d n)).natDegree : ℝ) * ((D : ℝ) * C₁) := mul_assoc _ _ _
  exact (div_le_iff₀ (mul_pos hD_pos hC₁_pos)).mpr hprod_le

/-- Effective approximation bound `|γ_n - κ_d| ≤ 2 * √3 * d * log 2 / n` for all `d ≥ 1` and
`n ≥ 1`. -/
theorem abs_torusRoot_sub_hardCoreConst_le {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) :
    |torusRoot d n - hardCoreConst d| ≤
      2 * Real.sqrt 3 * (d : ℝ) * Real.log 2 / (n : ℝ) := by
  by_cases hsmall : (d : ℝ) * Real.log 2 / (n : ℝ) ≤ 1
  · let t : ℝ := Real.log (torusRoot d n) - Real.log (hardCoreConst d)
    have ha_pos : (0 : ℝ) < indepCountTorus d n := Nat.cast_pos.mpr (indepCountTorus_pos hn)
    have hlog_γ : Real.log (torusRoot d n) =
        (1 / ((n : ℝ) ^ d)) * Real.log (indepCountTorus d n) := by
      rw [torusRoot_def, Real.log_rpow ha_pos]
    have ht_le : |t| ≤ (d : ℝ) * Real.log 2 / (n : ℝ) := by
      dsimp [t]
      rw [hlog_γ]
      exact abs_div_log_indepCountTorus_sub_log_hardCoreConst_le hd hn
    have hexp_le : |Real.exp t - 1| ≤ 2 * |t| :=
      abs_exp_sub_one_le_two_mul_abs (ht_le.trans hsmall)
    have hκ_pos : 0 < hardCoreConst d := hardCoreConst_pos hd
    have hγ_pos : 0 < torusRoot d n := torusRoot_pos hn
    have hdiff_eq : torusRoot d n - hardCoreConst d = hardCoreConst d * (Real.exp t - 1) := by
      have hγ_exp : torusRoot d n = hardCoreConst d * Real.exp t := by
        dsimp [t]
        rw [Real.exp_sub, Real.exp_log hγ_pos, Real.exp_log hκ_pos,
          mul_div_cancel₀ _ hκ_pos.ne']
      linarith
    rw [hdiff_eq, abs_mul, abs_of_pos hκ_pos]
    calc hardCoreConst d * |Real.exp t - 1|
        ≤ Real.sqrt 3 * (2 * |t|) :=
          mul_le_mul (hardCoreConst_le_sqrt_three hd) hexp_le (abs_nonneg _)
            (Real.sqrt_nonneg 3)
      _ ≤ Real.sqrt 3 * (2 * ((d : ℝ) * Real.log 2 / (n : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht_le zero_le_two)
            (Real.sqrt_nonneg 3)
      _ = 2 * Real.sqrt 3 * (d : ℝ) * Real.log 2 / (n : ℝ) := by ring
  · push Not at hsmall
    have hγ1 : 1 < torusRoot d n := one_lt_torusRoot hn
    have hγ2 : torusRoot d n ≤ 2 := torusRoot_le_two hn
    have hκ1 : 1 < hardCoreConst d := one_lt_hardCoreConst hd
    have hκ2 : hardCoreConst d ≤ 2 := hardCoreConst_le_two hd
    have habs_le_one : |torusRoot d n - hardCoreConst d| ≤ 1 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have hsqrt3_gt : 1 < Real.sqrt 3 := (Real.lt_sqrt zero_le_one).mpr (by norm_num)
    have htwo_sqrt3 : 2 * Real.sqrt 3 <
        (2 * Real.sqrt 3) * ((d : ℝ) * Real.log 2 / (n : ℝ)) :=
      lt_mul_of_one_lt_right (by linarith) hsmall
    calc |torusRoot d n - hardCoreConst d|
        ≤ 1 := habs_le_one
      _ ≤ 2 * Real.sqrt 3 := by linarith
      _ ≤ 2 * Real.sqrt 3 * (d : ℝ) * Real.log 2 / (n : ℝ) := by
          linarith [show (2 * Real.sqrt 3) * ((d : ℝ) * Real.log 2 / (n : ℝ)) =
            2 * Real.sqrt 3 * (d : ℝ) * Real.log 2 / (n : ℝ) by ring]

/-- Lower bound comparing the explicit logarithmic growth rate to `-log |γ_n - κ_d|` in the
quantitative degree-growth chain (`d ≥ 1`, `n ≥ 1`, `a_d(n) ≠ κ_d^{n^d}`). -/
theorem div_log_sub_le_div_neg_log_abs_torusRoot_sub {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (hne : (indepCountTorus d n : ℝ) ≠ hardCoreConst d ^ (n ^ d)) :
    (Real.log (n : ℝ) - Real.log (2 * Real.sqrt 3 * (d : ℝ) * Real.log 2)) /
        (((minpoly ℚ (hardCoreConst d)).natDegree : ℝ) *
          (absLogHeight₁ (hardCoreConst d) + 2 * Real.log 2)) ≤
      -Real.log |torusRoot d n - hardCoreConst d| /
        (((minpoly ℚ (hardCoreConst d)).natDegree : ℝ) *
          (absLogHeight₁ (hardCoreConst d) + 2 * Real.log 2)) := by
  have hδ_ne : torusRoot d n - hardCoreConst d ≠ 0 := by
    refine sub_ne_zero.mpr fun heq ↦ hne ?_
    rw [← heq, torusRoot_pow hn]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hnum_pos : 0 < 2 * Real.sqrt 3 * (d : ℝ) * Real.log 2 := by positivity
  have hlog_le := Real.log_le_log (abs_pos.mpr hδ_ne) (abs_torusRoot_sub_hardCoreConst_le hd hn)
  rw [Real.log_div hnum_pos.ne' hn_pos.ne'] at hlog_le
  have hD_nn : 0 ≤ ((minpoly ℚ (hardCoreConst d)).natDegree : ℝ) := Nat.cast_nonneg _
  have hC₁_nn : 0 ≤ absLogHeight₁ (hardCoreConst d) + 2 * Real.log 2 := by
    have hh0 := zero_le_absLogHeight₁ (hardCoreConst d)
    linarith
  exact div_le_div_of_nonneg_right (by linarith) (mul_nonneg hD_nn hC₁_nn)

/-- Quantitative logarithmic degree lower bound: if `d ≥ 1` and `κ_d` is `ℚ`-algebraic, then for
every `n ≥ 1` with `a_d(n) ≠ κ_d^{n^d}`,
`(log n - log(2 * √3 * d * log 2)) / (deg(κ_d) * (h(κ_d) + 2 * log 2)) ≤ deg(γ_n)`. -/
theorem div_log_sub_le_natDegree_torusRoot {d n : ℕ} (hd : 1 ≤ d)
    (halg : IsAlgebraic ℚ (hardCoreConst d)) (hn : 1 ≤ n)
    (hne : (indepCountTorus d n : ℝ) ≠ hardCoreConst d ^ (n ^ d)) :
    (Real.log (n : ℝ) - Real.log (2 * Real.sqrt 3 * (d : ℝ) * Real.log 2)) /
        (((minpoly ℚ (hardCoreConst d)).natDegree : ℝ) *
          (absLogHeight₁ (hardCoreConst d) + 2 * Real.log 2)) ≤
      ((minpoly ℚ (torusRoot d n)).natDegree : ℝ) :=
  (div_log_sub_le_div_neg_log_abs_torusRoot_sub hd hn hne).trans
    (div_neg_log_abs_torusRoot_sub_le_natDegree halg hn hne)

/-- Extension-degree formulation of the quantitative logarithmic degree lower bound for `γ_n` in
terms of `[ℚ(κ_d) : ℚ]`. -/
theorem div_log_sub_le_natDegree_torusRoot_finrank {d n : ℕ} (hd : 1 ≤ d)
    (halg : IsAlgebraic ℚ (hardCoreConst d)) (hn : 1 ≤ n)
    (hne : (indepCountTorus d n : ℝ) ≠ hardCoreConst d ^ (n ^ d)) :
    (Real.log (n : ℝ) - Real.log (2 * Real.sqrt 3 * (d : ℝ) * Real.log 2)) /
        ((finrank ℚ ℚ⟮hardCoreConst d⟯ : ℝ) *
          (absLogHeight₁ (hardCoreConst d) + 2 * Real.log 2)) ≤
      ((minpoly ℚ (torusRoot d n)).natDegree : ℝ) := by
  rw [IntermediateField.adjoin.finrank halg.isIntegral]
  exact div_log_sub_le_natDegree_torusRoot hd halg hn hne

/-- If `d ≥ 1` and `κ_d` is `ℚ`-algebraic, then `deg(γ_n) → ∞` along non-exceptional side lengths
`n ∉ E_d`. -/
theorem tendsto_natDegree_torusRoot_atTop {d : ℕ} (hd : 1 ≤ d)
    (halg : IsAlgebraic ℚ (hardCoreConst d)) :
    Tendsto (fun n : ℕ ↦ (minpoly ℚ (torusRoot d n)).natDegree)
      (atTop ⊓ 𝓟 (exceptionalSet d)ᶜ) atTop := by
  let denom : ℝ :=
    ((minpoly ℚ (hardCoreConst d)).natDegree : ℝ) *
      (absLogHeight₁ (hardCoreConst d) + 2 * Real.log 2)
  have hD_pos : (0 : ℝ) < (minpoly ℚ (hardCoreConst d)).natDegree :=
    Nat.cast_pos.mpr (minpoly.natDegree_pos halg.isIntegral)
  have hdenom_pos : 0 < denom := by
    have hh0 : 0 ≤ absLogHeight₁ (hardCoreConst d) := zero_le_absLogHeight₁ _
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    dsimp [denom]
    exact mul_pos hD_pos (by linarith)
  have hlog_atTop : Tendsto (fun n : ℕ ↦
      (Real.log (n : ℝ) - Real.log (2 * Real.sqrt 3 * (d : ℝ) * Real.log 2)) / denom)
      atTop atTop := by
    have h1 : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun n : ℕ ↦
        Real.log (n : ℝ) - Real.log (2 * Real.sqrt 3 * (d : ℝ) * Real.log 2)) atTop atTop :=
      Filter.Tendsto.atTop_add h1 tendsto_const_nhds
    exact h2.atTop_div_const hdenom_pos
  refine tendsto_natCast_atTop_iff.mp
    (tendsto_atTop_mono' _ ?_ (hlog_atTop.mono_left inf_le_left))
  have hev1 : ∀ᶠ n : ℕ in atTop ⊓ 𝓟 (exceptionalSet d)ᶜ, 1 ≤ n :=
    (eventually_ge_atTop 1).filter_mono inf_le_left
  have hev2 : ∀ᶠ n : ℕ in atTop ⊓ 𝓟 (exceptionalSet d)ᶜ, n ∈ (exceptionalSet d)ᶜ :=
    (Filter.eventually_mem_set.mpr (Filter.mem_principal_self _)).filter_mono inf_le_right
  filter_upwards [hev1, hev2] with n hn hnotMem
  have hne : (indepCountTorus d n : ℝ) ≠ hardCoreConst d ^ (n ^ d) := fun heq ↦
    hnotMem (mem_exceptionalSet_iff.mpr ⟨hn, heq⟩)
  exact div_log_sub_le_natDegree_torusRoot hd halg hn hne

/-! ### 5. Transcendence Criteria for `κ_d` -/

/-- First transcendence criterion: if `a_d(n) ≠ κ_d^{n^d}` for every `n ≥ 1` and
`-(1 / n^d) * log |a_d(n) - κ_d^{n^d}| → ∞` as `n → ∞`, then `κ_d` is transcendental over `ℚ`. -/
theorem transcendental_hardCoreConst_of_tendsto_neg_div_log {d : ℕ}
    (hne : ∀ n : ℕ, 1 ≤ n → (indepCountTorus d n : ℝ) ≠ hardCoreConst d ^ (n ^ d))
    (hlim : Tendsto (fun n : ℕ ↦
        -(1 / ((n : ℝ) ^ d)) * Real.log |(indepCountTorus d n : ℝ) - hardCoreConst d ^ (n ^ d)|)
      atTop atTop) :
    Transcendental ℚ (hardCoreConst d) := by
  intro halg
  let D : ℝ := (minpoly ℚ (hardCoreConst d)).natDegree
  let B : ℝ := D * (Real.log 2 + absLogHeight₁ (hardCoreConst d)) + D * Real.log 2
  have hev_gt : ∀ᶠ n : ℕ in atTop,
      B < -(1 / ((n : ℝ) ^ d)) *
        Real.log |(indepCountTorus d n : ℝ) - hardCoreConst d ^ (n ^ d)| :=
    hlim.eventually_gt_atTop B
  obtain ⟨n, hn1, hgt⟩ := (eventually_ge_atTop 1 |>.and hev_gt).exists
  have hgap := neg_div_log_abs_indepCountTorus_sub_pow_le halg hn1 (hne n hn1)
  have hnd_ge_one : (1 : ℝ) ≤ (n : ℝ) ^ d := one_le_pow₀ (by exact_mod_cast hn1)
  have htail : D * Real.log 2 / ((n : ℝ) ^ d) ≤ D * Real.log 2 :=
    div_le_self (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg one_le_two)) hnd_ge_one
  dsimp [D, B] at hgt htail
  linarith

/-- Second transcendence criterion (explicit bound for `n ≥ 1`): for `d ≥ 1`, if
`a_d(n) ≠ κ_d^{n^d}` for every `n ≥ 1` and `deg(γ_n)` is bounded above for `n ≥ 1`, then `κ_d` is
transcendental over `ℚ`. -/
theorem transcendental_hardCoreConst_of_exists_natDegree_le {d : ℕ} (hd : 1 ≤ d)
    (hne : ∀ n : ℕ, 1 ≤ n → (indepCountTorus d n : ℝ) ≠ hardCoreConst d ^ (n ^ d))
    (hbdd : ∃ B : ℕ, ∀ n : ℕ, 1 ≤ n → (minpoly ℚ (torusRoot d n)).natDegree ≤ B) :
    Transcendental ℚ (hardCoreConst d) := by
  intro halg
  obtain ⟨B, hB⟩ := hbdd
  have hdiv : Tendsto (fun n : ℕ ↦ (minpoly ℚ (torusRoot d n)).natDegree) atTop atTop := by
    have hempty : exceptionalSet d = ∅ := by
      ext n
      simp only [mem_exceptionalSet_iff, Set.mem_empty_iff_false, iff_false, not_and]
      exact hne n
    have h := tendsto_natDegree_torusRoot_atTop hd halg
    simpa [hempty] using h
  obtain ⟨n, hn1, hgt⟩ := (eventually_ge_atTop 1 |>.and (hdiv.eventually_gt_atTop B)).exists
  exact (hB n hn1).not_gt hgt

/-- Second transcendence criterion (`BddAbove` form): for `d ≥ 1`, if `a_d(n) ≠ κ_d^{n^d}` for
every `n ≥ 1` and the sequence `n ↦ deg(γ_n)` is bounded above, then `κ_d` is transcendental over
`ℚ`. -/
theorem transcendental_hardCoreConst_of_bddAbove_natDegree {d : ℕ} (hd : 1 ≤ d)
    (hne : ∀ n : ℕ, 1 ≤ n → (indepCountTorus d n : ℝ) ≠ hardCoreConst d ^ (n ^ d))
    (hbdd : BddAbove (Set.range fun n : ℕ ↦ (minpoly ℚ (torusRoot d n)).natDegree)) :
    Transcendental ℚ (hardCoreConst d) := by
  obtain ⟨B, hB⟩ := hbdd
  exact transcendental_hardCoreConst_of_exists_natDegree_le hd hne
    ⟨B, fun n _ ↦ hB ⟨n, rfl⟩⟩

/-- Combined transcendence corollary: for `d ≥ 1`, assuming `a_d(n) ≠ κ_d^{n^d}` for every
`n ≥ 1`, if either `-(1 / n^d) * log |a_d(n) - κ_d^{n^d}| → ∞` or `{deg(γ_n)}` is bounded above,
then `κ_d` is transcendental over `ℚ`. -/
theorem transcendental_hardCoreConst_of_tendsto_or_bddAbove {d : ℕ} (hd : 1 ≤ d)
    (hne : ∀ n : ℕ, 1 ≤ n → (indepCountTorus d n : ℝ) ≠ hardCoreConst d ^ (n ^ d))
    (h : Tendsto (fun n : ℕ ↦
          -(1 / ((n : ℝ) ^ d)) *
            Real.log |(indepCountTorus d n : ℝ) - hardCoreConst d ^ (n ^ d)|) atTop atTop ∨
        BddAbove (Set.range fun n : ℕ ↦ (minpoly ℚ (torusRoot d n)).natDegree)) :
    Transcendental ℚ (hardCoreConst d) :=
  h.elim (transcendental_hardCoreConst_of_tendsto_neg_div_log hne)
    (transcendental_hardCoreConst_of_bddAbove_natDegree hd hne)

end Papers.arxiv_2608_28332
