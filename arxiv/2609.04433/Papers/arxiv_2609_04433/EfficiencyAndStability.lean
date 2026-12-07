module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alicia Cordero, Juan R. Torregrosa,
   "Improving the efficiency of a Hyperpower method for approximating inverse matrices",
   arXiv:2609.04433 (v1), https://arxiv.org/abs/2609.04433v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Complex.FatouJulia
public import PaperLib.Dynamics.Complex.Multiplier.Basin
public import PaperLib.Dynamics.Complex.Multiplier.Defs
public import Papers.arxiv_2609_04433.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Ostrowski Efficiency Indices and Discrete Dynamical Stability Analysis

This module formalizes Section 3 and Section 4
of Cordero and Torregrosa, *Improving the efficiency of a Hyperpower method for approximating
inverse matrices* (`arXiv:2609.04433v1`).

## Main declarations

- `Papers.arxiv_2609_04433.newtonSchulzEfficiencyIndex_eq_sqrt_two`,
  `Papers.arxiv_2609_04433.hyperpowerEfficiencyIndex_four_eq`, and
  `Papers.arxiv_2609_04433.ctmUnconditionalEfficiencyIndex_eq`:
  `EI_{NS} = EI_{HP4} = 4^(1 / 4) = √2`.
- `Papers.arxiv_2609_04433.hyperpowerEfficiencyIndex_two_lt_three` and
  `Papers.arxiv_2609_04433.hyperpowerEfficiencyIndex_strictAntiOn`:
  `2^(1 / 2) < 3^(1 / 3)` (monotonicity fails at `p = 2`) and strict decrease of
  `p ↦ p^(1 / p)` for `p ≥ 3`.
- `Papers.arxiv_2609_04433.hyperpowerEfficiencyIndex_lt_ctmEfficiencyIndex`: proof that
  `EI_{CTM} = 6^(1 / 4) > p^(1 / p)` for every integer `p ≥ 2` (conditional on the `p = 6`
  convergence regime).
- `Papers.arxiv_2609_04433.isFixedPt_ctmRationalMap_iff`: classification of all real fixed
  points of `T(x) = -((-2 + x) x (3 - 6x + 7x² - 4x³ + x⁴))` as `{0, 1}`.
- `Papers.arxiv_2609_04433.isSuperattractingFixedPt_ctmRationalMap_one`,
  `Papers.arxiv_2609_04433.isRepellingFixedPt_ctmRationalMap_zero`, and
  `isSuperattractingFixedPt_ctmInversionMap_zero`: Theorem 4.2 (`ex_article.tex:235-237`)
  classifying `x = 1` as superattracting, `x = 0` as a repelling strange fixed point
  (`|T'(0)| = 6 > 1`), and `x = ∞` (via `In(x) = 1 / T(1 / x)`) as superattracting.
- `Papers.arxiv_2609_04433.attractingBasin_ctmRationalMap_one`,
  `Papers.arxiv_2609_04433.fatouSet_ctmComplexMap`, and
  `Papers.arxiv_2609_04433.juliaSet_ctmComplexMap`: exact basin of attraction `(0, 2)` on `ℝ`
  and complex Fatou/Julia decomposition (`ball 1 1 ∪ {z | 1 < ‖1 - z‖}` and `sphere 1 1`).

## Source correspondence

- Eq. `(3.1)`–`(3.3)` (`ex_article.tex:180-194`): `newtonSchulzEfficiencyIndex_eq_sqrt_two`,
  `hyperpowerEfficiencyIndex_four_eq`, `ctmUnconditionalEfficiencyIndex_eq`,
  `hyperpowerEfficiencyIndex_two_lt_three`, `hyperpowerEfficiencyIndex_strictAntiOn`,
  `hyperpowerEfficiencyIndex_lt_ctmEfficiencyIndex`.
- Theorem 4.2 (`ex_article.tex:235-237`, Eq. `(4.1)` at `ex_article.tex:230-232`):
  `ctmRationalMap_eq_one_sub_pow`, `isFixedPt_ctmRationalMap_iff`, `deriv_ctmRationalMap`,
  `isSuperattractingFixedPt_ctmRationalMap_one`, `isRepellingFixedPt_ctmRationalMap_zero`,
  `ctmInversionMap_eq_inv_ctmRationalMap_inv`, `isSuperattractingFixedPt_ctmInversionMap_zero`.
- Section 4 critical points and basins (`ex_article.tex:253-264`):
  `deriv_ctmRationalMap_eq_zero_iff`, `attractingBasin_ctmRationalMap_one`,
  `tendsto_abs_ctmRationalMap_iterate_atTop`, `fatouSet_ctmComplexMap`,
  `juliaSet_ctmComplexMap`, `attractingBasin_ctmComplexMap_one`.

## Formalization Notes

- Section 3 (`ex_article.tex:189`) asserts that `EI_{HPp} = p^(1 / p)` monotonically decreases as
  `p` increases. In fact `2^(1 / 2) < 3^(1 / 3)` (`hyperpowerEfficiencyIndex_two_lt_three`, since
  `2³ = 8 < 9 = 3²`) and `4^(1 / 4) = 2^(1 / 2)` (`hyperpowerEfficiencyIndex_four_eq`), so strict
  monotonicity holds only for `p ≥ 3` (`hyperpowerEfficiencyIndex_strictAntiOn`).
- Section 3 (`ex_article.tex:191-194`, Eq. `(3.3)`) sets `EI_{CTM} = 6^(1 / 4)` using `p = 6`
  from Theorem 2.1. As proved in `OrderAndErrata.lean`, `p = 6` holds conditionally when
  `ν_k I = R_k²` (such as `1 × 1` real residuals), whereas for general matrix dimension `n ≥ 2`
  the unconditional convergence order is `p = 4`, giving unconditional efficiency index
  `4^(1 / 4) = √2 = EI_{HP4} = EI_{NS}` (`ctmUnconditionalEfficiencyIndex_eq`).
- In Section 4, the cited classical Fatou–Julia theorem (Theorem 4.1, `ex_article.tex:223-225`)
  serves as prose context and is not needed for Theorem 4.2, while the complete basin and
  Fatou/Julia characterization for `T` is proved unconditionally here.
-/

public section

namespace Papers.arxiv_2609_04433

section EfficiencyAnalysis

/-- The Newton–Schulz efficiency index `2^(1 / 2)` equals `√2`. -/
theorem newtonSchulzEfficiencyIndex_eq_sqrt_two :
    newtonSchulzEfficiencyIndex = Real.sqrt 2 := by
  rw [newtonSchulzEfficiencyIndex_def, hyperpowerEfficiencyIndex_def, ostrowskiEfficiencyIndex_def,
    Real.sqrt_eq_rpow]
  norm_num

/-- The fourth-order Hyperpower method has the same efficiency index `4^(1 / 4) = 2^(1 / 2)` as
Newton–Schulz. -/
theorem hyperpowerEfficiencyIndex_four_eq :
    hyperpowerEfficiencyIndex 4 = newtonSchulzEfficiencyIndex := by
  rw [hyperpowerEfficiencyIndex_def, newtonSchulzEfficiencyIndex_def, hyperpowerEfficiencyIndex_def,
    ostrowskiEfficiencyIndex_def, ostrowskiEfficiencyIndex_def]
  have h4 : ((4 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
  rw [h4, ← Real.rpow_mul (by norm_num)]
  norm_num

/-- In the general matrix regime (`n ≥ 2`), where unconditional convergence order is `p = 4`
at cost `M = 4`, the CTM efficiency index `4^(1 / 4)` equals `EI_{NS} = EI_{HP4} = √2`. -/
theorem ctmUnconditionalEfficiencyIndex_eq :
    ctmUnconditionalEfficiencyIndex = newtonSchulzEfficiencyIndex := by
  rw [ctmUnconditionalEfficiencyIndex_def]
  simpa [hyperpowerEfficiencyIndex_def] using hyperpowerEfficiencyIndex_four_eq

/-- Counterexample to decreasing monotonicity at `p = 2`: `2^(1 / 2) < 3^(1 / 3)`
(since `2³ = 8 < 9 = 3²`). -/
theorem hyperpowerEfficiencyIndex_two_lt_three :
    hyperpowerEfficiencyIndex 2 < hyperpowerEfficiencyIndex 3 := by
  rw [hyperpowerEfficiencyIndex_def, hyperpowerEfficiencyIndex_def,
    ostrowskiEfficiencyIndex_def, ostrowskiEfficiencyIndex_def]
  have h6 : (0 : ℝ) < 6 := by norm_num
  rw [← Real.rpow_lt_rpow_iff (Real.rpow_nonneg (by norm_num) _)
    (Real.rpow_nonneg (by norm_num) _) h6]
  rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
  norm_num

private lemma four_pow_lt_six_pow (p : ℕ) (hp : 2 ≤ p) : p ^ 4 < 6 ^ p := by
  induction p, hp using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep : (k + 1) ^ 4 < 6 * k ^ 4 := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
      have hdiff : 6 * (2 + m) ^ 4 =
          (2 + m + 1) ^ 4 + (5 * m ^ 4 + 36 * m ^ 3 + 90 * m ^ 2 + 84 * m + 15) := by ring
      omega
    have hmul : 6 * k ^ 4 < 6 * 6 ^ k := (Nat.mul_lt_mul_left (by norm_num)).mpr ih
    rw [pow_succ' 6 k]
    linarith

/-- For every integer order `p ≥ 2`, the conditional `p = 6` CTM efficiency index
`ctmEfficiencyIndex = 6^(1 / 4)` strictly exceeds the `p`-th order Hyperpower efficiency index
`p^(1 / p)`. Note that `p = 6` requires the balanced residual condition `ν_k I = R_k²` (for
unconditional `n ≥ 2` matrix order `p = 4`, see `ctmUnconditionalEfficiencyIndex_eq`). -/
theorem hyperpowerEfficiencyIndex_lt_ctmEfficiencyIndex {p : ℕ} (hp : 2 ≤ p) :
    hyperpowerEfficiencyIndex p < ctmEfficiencyIndex := by
  rw [hyperpowerEfficiencyIndex_def, ctmEfficiencyIndex_def,
    ostrowskiEfficiencyIndex_def, ostrowskiEfficiencyIndex_def]
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have h4p_pos : (0 : ℝ) < 4 * (p : ℝ) := by positivity
  rw [← Real.rpow_lt_rpow_iff (Real.rpow_nonneg (Nat.cast_nonneg p) _)
    (Real.rpow_nonneg (by norm_num) _) h4p_pos]
  rw [← Real.rpow_mul (Nat.cast_nonneg p), ← Real.rpow_mul (by norm_num)]
  have hleft : (1 / (p : ℝ)) * (4 * (p : ℝ)) = (4 : ℝ) := by field_simp
  have hright : (1 / (4 : ℝ)) * (4 * (p : ℝ)) = (p : ℝ) := by field_simp
  rw [hleft, hright]
  have hnat : ((p ^ 4 : ℕ) : ℝ) < ((6 ^ p : ℕ) : ℝ) := Nat.cast_lt.mpr (four_pow_lt_six_pow p hp)
  simpa [Real.rpow_natCast] using hnat

private lemma succ_pow_lt_mul_pow {p k : ℕ} (hp : 3 ≤ p) (hpk : p ≤ k) :
    (k + 1) ^ p < p * k ^ p := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hp
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hpk
  induction m generalizing d with
  | zero =>
    have hdiff : 3 * (3 + 0 + d) ^ 3 =
        (3 + 0 + d + 1) ^ 3 + (2 * d ^ 3 + 15 * d ^ 2 + 33 * d + 17) := by ring
    have hpos : 0 < 2 * d ^ 3 + 15 * d ^ 2 + 33 * d + 17 := by positivity
    simp only [Nat.add_zero] at hdiff ⊢
    linarith
  | succ m ih =>
    set A := 3 + m + d
    have hA1_eq : 3 + (m + 1) + d = A + 1 := by
      dsimp only [A]
      omega
    have hsub : (A + 2) ^ (3 + m) < (3 + m) * (A + 1) ^ (3 + m) := by
      have h := ih (d := d + 1) (by omega) (by omega)
      have hA2 : 3 + m + (d + 1) + 1 = A + 2 := by
        dsimp only [A]
        omega
      have hA1 : 3 + m + (d + 1) = A + 1 := by
        dsimp only [A]
        omega
      rwa [hA2, hA1] at h
    have hstep1 : (3 + (m + 1) + d + 1) ^ (3 + (m + 1)) =
        (A + 2) * (A + 2) ^ (3 + m) := by
      have h1 : 3 + (m + 1) + d + 1 = A + 2 := by
        dsimp only [A]
        omega
      have h2 : 3 + (m + 1) = (3 + m) + 1 := by ring
      rw [h1, h2, pow_succ']
    have h1 : (A + 2) * (A + 2) ^ (3 + m) < (A + 2) * ((3 + m) * (A + 1) ^ (3 + m)) :=
      Nat.mul_lt_mul_left (by omega) |>.mpr hsub
    have h2 : (A + 2) * (3 + m) < (3 + (m + 1)) * (A + 1) := by
      have hdiff : (3 + (m + 1)) * (A + 1) =
          (A + 2) * (3 + m) + (d + 1) := by
        dsimp only [A]
        ring
      linarith
    have hpow_pos : 0 < (A + 1) ^ (3 + m) := Nat.pow_pos (by omega)
    have h3 : (A + 2) * ((3 + m) * (A + 1) ^ (3 + m)) <
        (3 + (m + 1)) * (3 + (m + 1) + d) ^ (3 + (m + 1)) := by
      have h3m : 3 + (m + 1) = (3 + m) + 1 := by ring
      rw [hA1_eq, h3m, pow_succ', ← mul_assoc, ← mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right h2 hpow_pos
    linarith

private lemma pow_lt_pow_of_three_le {p q : ℕ} (hp : 3 ≤ p) (hpq : p < q) :
    q ^ p < p ^ q := by
  induction q, hpq using Nat.le_induction with
  | base =>
    simpa [Nat.succ_eq_add_one, pow_succ'] using succ_pow_lt_mul_pow hp (le_refl p)
  | succ k hpk ih =>
    have h1 : (k + 1) ^ p < p * k ^ p := succ_pow_lt_mul_pow hp (le_of_lt hpk)
    have h2 : p * k ^ p < p * p ^ k := (Nat.mul_lt_mul_left (by omega)).mpr ih
    rw [pow_succ' p k]
    linarith

/-- The Hyperpower efficiency index `p ↦ p^(1 / p)` is strictly decreasing for `p ≥ 3`
(note that `2^(1 / 2) < 3^(1 / 3)`, see `hyperpowerEfficiencyIndex_two_lt_three`, so
monotonicity fails at `p = 2`). -/
theorem hyperpowerEfficiencyIndex_strictAntiOn :
    StrictAntiOn (fun p : ℕ ↦ hyperpowerEfficiencyIndex p) {p : ℕ | 3 ≤ p} := by
  intro p hp q hq hpq
  dsimp only
  have hp3 : 3 ≤ p := hp
  have hq3 : 3 ≤ q := hq
  rw [hyperpowerEfficiencyIndex_def, hyperpowerEfficiencyIndex_def,
    ostrowskiEfficiencyIndex_def, ostrowskiEfficiencyIndex_def]
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpq_pos : (0 : ℝ) < (p : ℝ) * (q : ℝ) := mul_pos hp_pos hq_pos
  rw [← Real.rpow_lt_rpow_iff (Real.rpow_nonneg (Nat.cast_nonneg q) _)
    (Real.rpow_nonneg (Nat.cast_nonneg p) _) hpq_pos]
  rw [← Real.rpow_mul (Nat.cast_nonneg q), ← Real.rpow_mul (Nat.cast_nonneg p)]
  have hleft : (1 / (q : ℝ)) * ((p : ℝ) * (q : ℝ)) = (p : ℝ) := by field_simp
  have hright : (1 / (p : ℝ)) * ((p : ℝ) * (q : ℝ)) = (q : ℝ) := by field_simp
  rw [hleft, hright]
  have hnat : ((q ^ p : ℕ) : ℝ) < ((p ^ q : ℕ) : ℝ) :=
    Nat.cast_lt.mpr (pow_lt_pow_of_three_le hp hpq)
  simpa [Real.rpow_natCast] using hnat

end EfficiencyAnalysis

section StabilityAnalysis

/-- Algebraic factorization `T(x) = 1 - (1 - x)⁶` of the scalar rational test map. -/
theorem ctmRationalMap_eq_one_sub_pow (x : ℝ) :
    ctmRationalMap x = 1 - (1 - x) ^ 6 := by
  rw [ctmRationalMap_def]
  ring

/-- Complex algebraic factorization `T(z) = 1 - (1 - z)⁶`. -/
theorem ctmComplexMap_eq_one_sub_pow (z : ℂ) :
    ctmComplexMap z = 1 - (1 - z) ^ 6 := by
  rw [ctmComplexMap_def]
  ring

/-- Closed-form `k`-th iterate `T^[k](x) = 1 - (1 - x)^(6^k)` on `ℝ`. -/
theorem ctmRationalMap_iterate (x : ℝ) (k : ℕ) :
    (ctmRationalMap^[k]) x = 1 - (1 - x) ^ (6 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, ctmRationalMap_eq_one_sub_pow, sub_sub_cancel,
      ← pow_mul, pow_succ]

/-- Closed-form `k`-th iterate `T^[k](z) = 1 - (1 - z)^(6^k)` on `ℂ`. -/
theorem ctmComplexMap_iterate (z : ℂ) (k : ℕ) :
    (ctmComplexMap^[k]) z = 1 - (1 - z) ^ (6 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, ctmComplexMap_eq_one_sub_pow, sub_sub_cancel,
      ← pow_mul, pow_succ]

/-- Characterization of real fixed points: `T(x) = x ↔ x = 0 ∨ x = 1`. -/
theorem isFixedPt_ctmRationalMap_iff (x : ℝ) :
    Function.IsFixedPt ctmRationalMap x ↔ x = 0 ∨ x = 1 := by
  rw [Function.IsFixedPt, ctmRationalMap_eq_one_sub_pow]
  constructor
  · intro h
    by_cases hx1 : x = 1
    · exact Or.inr hx1
    · left
      set y := 1 - x
      have hy0 : y ≠ 0 := sub_ne_zero.mpr (Ne.symm hx1)
      have h1y : 1 - y ^ 6 = 1 - y := by
        have : 1 - y ^ 6 = x := h
        linarith
      have heq : y * (y ^ 5 - 1) = 0 := by
        linarith [show y * (y ^ 5 - 1) = y ^ 6 - y by ring]
      have hy5 : y ^ 5 - 1 = 0 := (mul_eq_zero.mp heq).resolve_left hy0
      have hfactor : (y - 1) * (y ^ 4 + y ^ 3 + y ^ 2 + y + 1) = 0 := by
        linarith [show (y - 1) * (y ^ 4 + y ^ 3 + y ^ 2 + y + 1) = y ^ 5 - 1 by ring]
      have hpos : 0 < y ^ 4 + y ^ 3 + y ^ 2 + y + 1 := by
        have hsq : y ^ 4 + y ^ 3 + y ^ 2 + y + 1 =
            (y ^ 2 + y / 2) ^ 2 + (3 / 4 : ℝ) * (y + 2 / 3) ^ 2 + 2 / 3 := by ring
        nlinarith [sq_nonneg (y ^ 2 + y / 2), sq_nonneg (y + 2 / 3)]
      have hy1 : y - 1 = 0 := (mul_eq_zero.mp hfactor).resolve_right (ne_of_gt hpos)
      linarith
  · rintro (rfl | rfl) <;> norm_num

/-- Exact derivative `T'(x) = -6 (-1 + x)⁵` of the scalar test map. -/
theorem hasDerivAt_ctmRationalMap (x : ℝ) :
    HasDerivAt ctmRationalMap (-6 * (-1 + x) ^ 5) x := by
  have hfun : ctmRationalMap = fun t : ℝ ↦ 1 - (1 - t) ^ 6 :=
    funext ctmRationalMap_eq_one_sub_pow
  rw [hfun]
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
  have h2 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ 6) (6 * (1 - x) ^ 5 * (-1)) x :=
    h1.pow 6
  have h3 : HasDerivAt (fun t : ℝ ↦ 1 - (1 - t) ^ 6) (-(6 * (1 - x) ^ 5 * (-1))) x :=
    h2.const_sub (1 : ℝ)
  convert h3 using 1
  ring

/-- Derivative value `deriv T x = -6 (-1 + x)⁵`. -/
theorem deriv_ctmRationalMap (x : ℝ) :
    deriv ctmRationalMap x = -6 * (-1 + x) ^ 5 :=
  (hasDerivAt_ctmRationalMap x).deriv

/-- `x = 1` is the unique finite real critical point of `T`: `T'(x) = 0 ↔ x = 1`. -/
theorem deriv_ctmRationalMap_eq_zero_iff (x : ℝ) :
    deriv ctmRationalMap x = 0 ↔ x = 1 := by
  rw [deriv_ctmRationalMap]
  constructor
  · intro h
    have hpow : (-1 + x) ^ 5 = 0 := by linarith
    have hlin : -1 + x = 0 := (pow_eq_zero_iff (by decide : 5 ≠ 0)).mp hpow
    linarith
  · rintro rfl
    norm_num

/-- Theorem 4.2 (`ex_article.tex:235-237`, part 1): `x = 1` is a superattracting fixed point
of `T`. -/
theorem isSuperattractingFixedPt_ctmRationalMap_one :
    Dynamics.IsSuperattractingFixedPt ctmRationalMap 1 := by
  rw [Dynamics.isSuperattractingFixedPt_iff]
  refine ⟨(isFixedPt_ctmRationalMap_iff 1).mpr (Or.inr rfl),
    (hasDerivAt_ctmRationalMap 1).differentiableAt, ?_⟩
  rw [deriv_ctmRationalMap]
  norm_num

/-- Theorem 4.2 (`ex_article.tex:235-237`, part 2): `x = 0` is a repulsive strange fixed point
of `T` with `|T'(0)| = 6 > 1`. -/
theorem isRepellingFixedPt_ctmRationalMap_zero :
    Dynamics.IsRepellingFixedPt ctmRationalMap 0 := by
  rw [Dynamics.isRepellingFixedPt_iff]
  refine ⟨(isFixedPt_ctmRationalMap_iff 0).mpr (Or.inl rfl),
    (hasDerivAt_ctmRationalMap 0).differentiableAt, ?_⟩
  rw [deriv_ctmRationalMap]
  norm_num

/-- On `ℝ \ {0, 1 / 2}`, the auxiliary chart `In(x) = x⁶ / (x⁶ - (x - 1)⁶)` equals
`1 / T(1 / x)`. -/
theorem ctmInversionMap_eq_inv_ctmRationalMap_inv {x : ℝ} (hx0 : x ≠ 0) (hx2 : x ≠ 1 / 2) :
    ctmInversionMap x = 1 / ctmRationalMap (1 / x) := by
  rw [ctmInversionMap_def, ctmRationalMap_eq_one_sub_pow]
  have hden : x ^ 6 - (x - 1) ^ 6 ≠ 0 := by
    intro h0
    have hfac : (2 * x - 1) * ((3 * x ^ 2 - 3 * x + 1) * (x ^ 2 - x + 1)) = 0 := by
      linarith [show (2 * x - 1) * ((3 * x ^ 2 - 3 * x + 1) * (x ^ 2 - x + 1)) =
        x ^ 6 - (x - 1) ^ 6 by ring]
    have hpos1 : 0 < 3 * x ^ 2 - 3 * x + 1 := by
      have hsq : 3 * x ^ 2 - 3 * x + 1 = 3 * (x - 1 / 2) ^ 2 + 1 / 4 := by ring
      nlinarith [sq_nonneg (x - 1 / 2)]
    have hpos2 : 0 < x ^ 2 - x + 1 := by
      have hsq : x ^ 2 - x + 1 = (x - 1 / 2) ^ 2 + 3 / 4 := by ring
      nlinarith [sq_nonneg (x - 1 / 2)]
    have hlin : 2 * x - 1 = 0 :=
      (mul_eq_zero.mp hfac).resolve_right (mul_ne_zero (ne_of_gt hpos1) (ne_of_gt hpos2))
    exact hx2 (by linarith)
  field_simp [hx0, hden]

/-- `In(0) = 0`, confirming that `x = ∞` is a fixed point of `T` on the extended real line. -/
theorem isFixedPt_ctmInversionMap_zero :
    Function.IsFixedPt ctmInversionMap 0 := by
  rw [Function.IsFixedPt, ctmInversionMap_def]
  norm_num

/-- `HasDerivAt In 0 0` (`|In'(0)| = 0`), confirming that `x = ∞` is superattracting. -/
theorem hasDerivAt_ctmInversionMap_zero :
    HasDerivAt ctmInversionMap 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hcont : ContinuousAt (fun t : ℝ ↦ t ^ 5 / (t ^ 6 - (t - 1) ^ 6)) 0 := by
    refine ContinuousAt.div (continuous_pow 5).continuousAt ?_ (by norm_num)
    exact ((continuous_pow 6).sub ((continuous_id.sub continuous_const).pow 6)).continuousAt
  have hlim0 : Filter.Tendsto (fun t : ℝ ↦ t ^ 5 / (t ^ 6 - (t - 1) ^ 6)) (nhdsWithin 0 {0}ᶜ)
      (nhds ((0 : ℝ) ^ 5 / ((0 : ℝ) ^ 6 - ((0 : ℝ) - 1) ^ 6))) :=
    hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hlim : Filter.Tendsto (fun t : ℝ ↦ t ^ 5 / (t ^ 6 - (t - 1) ^ 6)) (nhdsWithin 0 {0}ᶜ)
      (nhds 0) := by
    simpa using hlim0
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := ht
  rw [ctmInversionMap_def, isFixedPt_ctmInversionMap_zero, zero_add, sub_zero, smul_eq_mul]
  field_simp [ht0]

/-- Theorem 4.2 (`ex_article.tex:235-237`, part 3): `0` is a superattracting fixed point of the
chart `In(x) = 1 / T(1 / x)` at infinity (`|In'(0)| = 0`). -/
theorem isSuperattractingFixedPt_ctmInversionMap_zero :
    Dynamics.IsSuperattractingFixedPt ctmInversionMap 0 := by
  rw [Dynamics.isSuperattractingFixedPt_iff]
  refine ⟨isFixedPt_ctmInversionMap_zero, hasDerivAt_ctmInversionMap_zero.differentiableAt, ?_⟩
  exact hasDerivAt_ctmInversionMap_zero.deriv

/-- Exact real basin of attraction of `x = 1`:
`attractingBasin T 1 = (0, 2)`. -/
theorem attractingBasin_ctmRationalMap_one :
    Dynamics.attractingBasin ctmRationalMap 1 = Set.Ioo (0 : ℝ) 2 := by
  ext x
  rw [Dynamics.mem_attractingBasin_iff, Set.mem_Ioo]
  have hdiff : ∀ k : ℕ, (ctmRationalMap^[k]) x - 1 = -((1 - x) ^ (6 ^ k)) := by
    intro k
    rw [ctmRationalMap_iterate]
    ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp_rw [hdiff, norm_neg, Real.norm_eq_abs]
  have h6 : Filter.Tendsto (fun k : ℕ ↦ 6 ^ k) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  constructor
  · intro hlim
    by_contra hnot
    have hge : 1 ≤ |1 - x| := by
      rw [le_abs]
      by_cases hx0 : x ≤ 0
      · left; linarith
      · push Not at hx0
        have hx2 : 2 ≤ x := by
          by_contra hlt
          push Not at hlt
          exact hnot ⟨hx0, hlt⟩
        right; linarith
    have hge1 : ∀ k : ℕ, 1 ≤ |(1 - x) ^ (6 ^ k)| := fun k ↦ by
      rw [abs_pow]
      exact one_le_pow₀ hge
    have hlim_ge : (1 : ℝ) ≤ 0 :=
      ge_of_tendsto (x := Filter.atTop) (a := (0 : ℝ)) hlim (Filter.Eventually.of_forall hge1)
    linarith
  · rintro ⟨hx0, hx2⟩
    have habs : |1 - x| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    simp_rw [abs_pow]
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg _) habs).comp h6

/-- Outside `[0, 2]`, every real orbit `|T^[k](x)|` diverges to `+∞`. -/
theorem tendsto_abs_ctmRationalMap_iterate_atTop {x : ℝ} (hx : x < 0 ∨ 2 < x) :
    Filter.Tendsto (fun k ↦ |ctmRationalMap^[k] x|) Filter.atTop Filter.atTop := by
  have h1lt : 1 < |1 - x| := by
    rw [lt_abs]
    rcases hx with hx0 | hx2
    · left; linarith
    · right; linarith
  have h6 : Filter.Tendsto (fun k : ℕ ↦ 6 ^ k) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hpow : Filter.Tendsto (fun k : ℕ ↦ |1 - x| ^ (6 ^ k)) Filter.atTop Filter.atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt h1lt).comp h6
  have hsub : Filter.Tendsto (fun k : ℕ ↦ |1 - x| ^ (6 ^ k) - 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right Filter.atTop (-1) hpow
  refine Filter.tendsto_atTop_mono (fun k ↦ ?_) hsub
  rw [ctmRationalMap_iterate]
  have habs_eq : |1 - x| ^ (6 ^ k) = |(1 - (1 - x) ^ (6 ^ k)) - 1| := by
    rw [← abs_pow]
    have hsub1 : (1 - (1 - x) ^ (6 ^ k)) - 1 = -((1 - x) ^ (6 ^ k)) := by ring
    rw [hsub1, abs_neg]
  have htri : |1 - x| ^ (6 ^ k) ≤ |1 - (1 - x) ^ (6 ^ k)| + |1| := by
    rw [habs_eq]
    exact abs_sub _ _
  have habs1 : |(1 : ℝ)| = 1 := abs_one
  linarith

/-- Exact complex Fatou set of `T(z) = 1 - (1 - z)⁶`: the union of the open unit disk around `1`
and the exterior `{z : ℂ | 1 < ‖1 - z‖}`. -/
theorem fatouSet_ctmComplexMap :
    Dynamics.fatouSet ctmComplexMap = Metric.ball (1 : ℂ) 1 ∪ {z : ℂ | 1 < ‖1 - z‖} := by
  have hconj : ∀ z : ℂ, (-1 : ℂ) * ctmComplexMap z + 1 = ((-1 : ℂ) * z + 1) ^ 6 := by
    intro z
    rw [ctmComplexMap_eq_one_sub_pow]
    ring
  have hpre := Dynamics.fatouSet_affine_conj (f := ctmComplexMap) (g := fun w : ℂ ↦ w ^ 6)
    (a := (-1 : ℂ)) (b := (1 : ℂ)) (by norm_num) hconj
  rw [Dynamics.fatouSet_pow (by decide : 2 ≤ 6)] at hpre
  ext z
  simp only [← hpre, Set.mem_preimage, Set.mem_union, Metric.mem_ball, Set.mem_ofPred_eq,
    dist_eq_norm, sub_zero, norm_sub_rev z 1]
  have hnorm : (-1 : ℂ) * z + 1 = 1 - z := by ring
  rw [hnorm]

/-- Exact complex Julia set of `T(z) = 1 - (1 - z)⁶`: the unit circle `sphere 1 1`. -/
theorem juliaSet_ctmComplexMap :
    Dynamics.juliaSet ctmComplexMap = Metric.sphere (1 : ℂ) 1 := by
  rw [Dynamics.juliaSet_def, fatouSet_ctmComplexMap]
  ext z
  simp only [Set.mem_compl_iff, Set.mem_union, Metric.mem_ball, Set.mem_ofPred_eq,
    Metric.mem_sphere, dist_eq_norm, norm_sub_rev z 1]
  push Not
  constructor
  · rintro ⟨h1, h2⟩
    exact le_antisymm h2 h1
  · intro h
    exact ⟨by linarith, by linarith⟩

/-- Exact complex basin of attraction of `1` under `T(z) = 1 - (1 - z)⁶`: the open disk
`Metric.ball 1 1`. -/
theorem attractingBasin_ctmComplexMap_one :
    Dynamics.attractingBasin ctmComplexMap 1 = Metric.ball (1 : ℂ) 1 := by
  ext z
  rw [Dynamics.mem_attractingBasin_iff, Metric.mem_ball, dist_eq_norm, norm_sub_rev z 1]
  have hdiff : ∀ k : ℕ, (ctmComplexMap^[k]) z - 1 = -((1 - z) ^ (6 ^ k)) := by
    intro k
    rw [ctmComplexMap_iterate]
    ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp_rw [hdiff, norm_neg, norm_pow]
  have h6 : Filter.Tendsto (fun k : ℕ ↦ 6 ^ k) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  constructor
  · intro hlim
    by_contra hnot
    push Not at hnot
    have hge1 : ∀ k : ℕ, 1 ≤ ‖1 - z‖ ^ (6 ^ k) := fun k ↦ one_le_pow₀ hnot
    have hlim_ge : (1 : ℝ) ≤ 0 :=
      ge_of_tendsto (x := Filter.atTop) (a := (0 : ℝ)) hlim (Filter.Eventually.of_forall hge1)
    linarith
  · intro hlt
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hlt).comp h6

end StabilityAnalysis

end Papers.arxiv_2609_04433
