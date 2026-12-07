module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Tselishchev, "A new example of
   crystalline-type measure with unit masses and an application to tiling of the real line by
   translates of a function", arXiv:2608.09354v1, https://arxiv.org/abs/2608.09354. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import PaperLib.Analysis.SeipSamplingInterpolation.BeurlingDensity.UniformlyDiscrete
public import PaperLib.Analysis.TranslationalTiling.Periodicity

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Parameters, Discrete Sets, and Spectral Coefficients for `arXiv:2608.09354v1`

Core definitions, arithmetic independence properties, counting bounds, and Diophantine coefficient
estimates for Anton Tselishchev's crystalline-type measure with unit masses (`arXiv:2608.09354v1`).

## Main declarations

* `Papers.«arxiv-2608.09354».omega1`, `omega2`, `omega3`, `shiftA`, `paramP`, `paramQ`: the base
  frequencies `1`, `√2`, `√3`, offset `a = (1 + √2 + √3) / 2`, product `P = √6`, and sum of
  squares `Q = 6`.
* `Papers.«arxiv-2608.09354».lambdaOne`, `lambdaSet`, `spectrumS`: the positive octant lattice
  cone `Λ₁`, symmetric support `Λ = Λ₁ ∪ (-Λ₁)`, and spectral support
  `S = ℤ ∪ (1/√2)ℤ ∪ (1/√3)ℤ`.
* `Papers.«arxiv-2608.09354».HasBoundedDensity`, `TilesRealAtLevel`,
  `TilesRealEverywhereAtLevel`: bounded density and translational tiling (uniform discreteness uses
  canonical `Metric.IsUniformlyDiscrete`).
* `Papers.«arxiv-2608.09354».ncard_lambdaSet_inter_Icc_le`,
  `not_isUniformlyDiscrete_lambdaSet`, `not_hasBoundedDensity_lambdaSet`,
  `not_isPeriodicSet_lambdaSet`: cubic growth `O(R³)` and failure of uniform discreteness,
  bounded density, and periodicity for `Λ`.
* `Papers.«arxiv-2608.09354».coeffB`, `coeffC`, `coeffD`, `abs_coeffB_le`, `abs_coeffC_le`,
  `abs_coeffD_le`: spectral atom weights `b_k`, `c_k`, `d_k` (`k ≠ 0`), non-vanishing, and
  quadratic growth bounds `|b_k|, |c_k|, |d_k| ≤ 130 k²`.

## Source correspondence

From `cryst_and_tiling_v5.tex` (`arXiv:2608.09354v1`):
* Section 1.1 (lines 191–218): `Metric.IsUniformlyDiscrete`, `HasBoundedDensity`, `omega1`,
  `omega2`, `omega3`, `shiftA`, `lambdaOne`, `lambdaSet` (`\label{eq:lambdadef}`), `paramP`,
  `paramQ` (`\label{eq:P_and_Q}`), and `ncard_lambdaSet_inter_Icc_le` (`\label{eq:lambdagrowth}`).
* Theorem 1.1 (`\label{thm:cryst}`, lines 220–237): `coeffB` (`\label{eq:b_k}`), `coeffC`
  (`\label{eq:c_k}`), `coeffD` (`\label{eq:d_k}`), and `spectrumS` (`\label{eq:Sdef}`).
* Section 1.2 (lines 249–253): `TilesRealAtLevel` and `TilesRealEverywhereAtLevel`.
* Section 2.1 (lines 285–311): `abs_coeffB_le`, `abs_coeffC_le`, `abs_coeffD_le`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped Topology Pointwise

namespace Papers.arxiv_2608_09354

/-! ### 1. Frequencies, Constants, and Point Sets -/

/-- First base frequency `ω₁ = 1`. -/
def omega1 : ℝ := 1

/-- Second base frequency `ω₂ = √2`. -/
def omega2 : ℝ := Real.sqrt 2

/-- Third base frequency `ω₃ = √3`. -/
def omega3 : ℝ := Real.sqrt 3

/-- Half-sum offset `a = (ω₁ + ω₂ + ω₃) / 2`. -/
def shiftA : ℝ := (omega1 + omega2 + omega3) / 2

/-- Product of base frequencies `P = ω₁ ω₂ ω₃ = √6`. -/
def paramP : ℝ := omega1 * omega2 * omega3

/-- Sum of squares of base frequencies `Q = ω₁² + ω₂² + ω₃² = 6`. -/
def paramQ : ℝ := omega1 ^ 2 + omega2 ^ 2 + omega3 ^ 2

/-- Definitional equation for `omega1`. -/
theorem omega1_def : omega1 = 1 := rfl

/-- Definitional equation for `omega2`. -/
theorem omega2_def : omega2 = Real.sqrt 2 := rfl

/-- Definitional equation for `omega3`. -/
theorem omega3_def : omega3 = Real.sqrt 3 := rfl

/-- Definitional equation for `shiftA`. -/
theorem shiftA_def : shiftA = (omega1 + omega2 + omega3) / 2 := rfl

/-- Definitional equation for `paramP`. -/
theorem paramP_def : paramP = omega1 * omega2 * omega3 := rfl

/-- Definitional equation for `paramQ`. -/
theorem paramQ_def : paramQ = omega1 ^ 2 + omega2 ^ 2 + omega3 ^ 2 := rfl

/-- Exact evaluation `P = √6`. -/
theorem paramP_eq_sqrt_six : paramP = Real.sqrt 6 := by
  rw [paramP_def, omega1_def, omega2_def, omega3_def, one_mul, ← Real.sqrt_mul (by norm_num)]
  norm_num

/-- Positivity `0 < P`. -/
theorem paramP_pos : 0 < paramP := by
  rw [paramP_eq_sqrt_six]
  exact Real.sqrt_pos.mpr (by norm_num)

/-- Exact evaluation `Q = 6`. -/
theorem paramQ_eq_six : paramQ = 6 := by
  rw [paramQ_def, omega1_def, omega2_def, omega3_def, one_pow,
    Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
  norm_num

/-- Positivity `0 < Q`. -/
theorem paramQ_pos : 0 < paramQ := by
  rw [paramQ_eq_six]
  norm_num

/-- Positivity of `ω₁`, `ω₂`, `ω₃`, and `a`. -/
theorem omega_pos : 0 < omega1 ∧ 0 < omega2 ∧ 0 < omega3 ∧ 0 < shiftA := by
  have h1 : 0 < omega1 := by rw [omega1_def]; exact zero_lt_one
  have h2 : 0 < omega2 := by rw [omega2_def]; exact Real.sqrt_pos.mpr (by norm_num)
  have h3 : 0 < omega3 := by rw [omega3_def]; exact Real.sqrt_pos.mpr (by norm_num)
  exact ⟨h1, h2, h3, by rw [shiftA_def]; linarith⟩

/-- Lower bounds `1 ≤ ω₁`, `1 ≤ ω₂`, `1 ≤ ω₃`, and `1 ≤ a`. -/
theorem one_le_omega : 1 ≤ omega1 ∧ 1 ≤ omega2 ∧ 1 ≤ omega3 ∧ 1 ≤ shiftA := by
  have h1 : 1 ≤ omega1 := by rw [omega1_def]
  have h2 : 1 ≤ omega2 := by rw [omega2_def]; exact Real.one_le_sqrt.mpr (by norm_num)
  have h3 : 1 ≤ omega3 := by rw [omega3_def]; exact Real.one_le_sqrt.mpr (by norm_num)
  exact ⟨h1, h2, h3, by rw [shiftA_def]; linarith⟩

/-- The positive-cone point set `Λ₁ = {a + n₁ ω₁ + n₂ ω₂ + n₃ ω₃ : n₁, n₂, n₃ ∈ ℕ}`. -/
def lambdaOne : Set ℝ :=
  {x : ℝ | ∃ n1 n2 n3 : ℕ,
    x = shiftA + (n1 : ℝ) * omega1 + (n2 : ℝ) * omega2 + (n3 : ℝ) * omega3}

/-- The symmetric support set `Λ = Λ₁ ∪ (-Λ₁)`. -/
def lambdaSet : Set ℝ := lambdaOne ∪ (-lambdaOne)

/-- The spectral support set `S = (1/ω₁)ℤ ∪ (1/ω₂)ℤ ∪ (1/ω₃)ℤ`. -/
def spectrumS : Set ℝ :=
  {x : ℝ | ∃ k : ℤ, x = (k : ℝ) / omega1} ∪
    {x : ℝ | ∃ k : ℤ, x = (k : ℝ) / omega2} ∪
    {x : ℝ | ∃ k : ℤ, x = (k : ℝ) / omega3}

/-- Membership characterization for `lambdaOne`. -/
@[simp, grind =]
theorem mem_lambdaOne_iff {x : ℝ} :
    x ∈ lambdaOne ↔ ∃ n1 n2 n3 : ℕ,
      x = shiftA + (n1 : ℝ) * omega1 + (n2 : ℝ) * omega2 + (n3 : ℝ) * omega3 := Iff.rfl

/-- Membership characterization for `lambdaSet`. -/
@[simp, grind =]
theorem mem_lambdaSet_iff {x : ℝ} : x ∈ lambdaSet ↔ x ∈ lambdaOne ∨ -x ∈ lambdaOne := Iff.rfl

/-- Membership characterization for `spectrumS`. -/
@[simp, grind =]
theorem mem_spectrumS_iff {x : ℝ} :
    x ∈ spectrumS ↔
      (∃ k : ℤ, x = (k : ℝ) / omega1) ∨
      (∃ k : ℤ, x = (k : ℝ) / omega2) ∨
      (∃ k : ℤ, x = (k : ℝ) / omega3) := by
  simp only [spectrumS, Set.mem_union, mem_ofPred_eq, or_assoc]

/-- Symmetry `-Λ = Λ`. -/
@[simp]
theorem neg_lambdaSet_eq : -lambdaSet = lambdaSet := by
  ext x
  simp only [Set.mem_neg, mem_lambdaSet_iff, neg_neg]
  exact or_comm

/-- Symmetry `-S = S`. -/
@[simp]
theorem neg_spectrumS_eq : -spectrumS = spectrumS := by
  ext x
  simp only [Set.mem_neg, mem_spectrumS_iff]
  refine ⟨?_, ?_⟩ <;>
  · rintro (⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, hk⟩)
    · exact Or.inl ⟨-k, by
        push_cast; linarith [show (-k : ℝ) / omega1 = -((k : ℝ) / omega1) by ring]⟩
    · exact Or.inr (Or.inl ⟨-k, by
        push_cast; linarith [show (-k : ℝ) / omega2 = -((k : ℝ) / omega2) by ring]⟩)
    · exact Or.inr (Or.inr ⟨-k, by
        push_cast; linarith [show (-k : ℝ) / omega3 = -((k : ℝ) / omega3) by ring]⟩)

/-! ### 2. Bounded Density and Translational Tiling Predicates -/

/-- A subset `Λ ⊆ ℝ` has bounded density if `Λ ∩ [x, x + 1)` has uniformly bounded cardinality
for all `x ∈ ℝ`. -/
def HasBoundedDensity (Λ : Set ℝ) : Prop :=
  ∃ C : ℕ, ∀ x : ℝ, (Λ ∩ Set.Ico x (x + 1)).Finite ∧ (Λ ∩ Set.Ico x (x + 1)).ncard ≤ C

/-- A function `f : ℝ → ℂ` tiles `ℝ` at level `w ∈ ℂ` with translation set `Λ ⊆ ℝ` if the
translated sum `∑' λ : Λ, f (x - λ)` converges and equals `w` almost everywhere on `ℝ`. -/
def TilesRealAtLevel (f : ℝ → ℂ) (Λ : Set ℝ) (w : ℂ) : Prop :=
  ∀ᵐ x ∂volume, Summable (fun l : Λ ↦ f (x - l.1)) ∧ (∑' l : Λ, f (x - l.1)) = w

/-- Pointwise everywhere translational tiling of `ℝ` at level `w ∈ ℂ` along `Λ ⊆ ℝ`. -/
def TilesRealEverywhereAtLevel (f : ℝ → ℂ) (Λ : Set ℝ) (w : ℂ) : Prop :=
  ∀ x : ℝ, Summable (fun l : Λ ↦ f (x - l.1)) ∧ (∑' l : Λ, f (x - l.1)) = w

/-- Every everywhere tiling is also an almost-everywhere tiling. -/
theorem TilesRealEverywhereAtLevel.tilesRealAtLevel {f : ℝ → ℂ} {Λ : Set ℝ} {w : ℂ}
    (h : TilesRealEverywhereAtLevel f Λ w) : TilesRealAtLevel f Λ w :=
  Filter.Eventually.of_forall h

/-! ### 3. Rational Independence and Structure of `Λ` and `S` -/

private lemma irrational_sqrt_nat {n : ℕ} (hn : ¬ IsSquare n) : Irrational (Real.sqrt n) := by
  simpa using irrational_sqrt_natCast_iff.mpr hn

private lemma not_isSquare_two : ¬ IsSquare (2 : ℕ) := fun ⟨r, hr⟩ ↦ by
  rcases le_or_gt r 1 with h | h
  · interval_cases r <;> omega
  · nlinarith

private lemma not_isSquare_three : ¬ IsSquare (3 : ℕ) := fun ⟨r, hr⟩ ↦ by
  rcases le_or_gt r 1 with h | h
  · interval_cases r <;> omega
  · nlinarith

private lemma not_isSquare_six : ¬ IsSquare (6 : ℕ) := fun ⟨r, hr⟩ ↦ by
  rcases le_or_gt r 2 with h | h
  · interval_cases r <;> omega
  · nlinarith

/-- Irrationality of `√2`. -/
theorem irrational_sqrt_two : Irrational (Real.sqrt 2) :=
  irrational_sqrt_nat not_isSquare_two

/-- Irrationality of `√3`. -/
theorem irrational_sqrt_three : Irrational (Real.sqrt 3) :=
  irrational_sqrt_nat not_isSquare_three

/-- Irrationality of `√6`. -/
theorem irrational_sqrt_six : Irrational (Real.sqrt 6) :=
  irrational_sqrt_nat not_isSquare_six

/-- Rational linear independence of `{1, √2, √3}`. -/
theorem rat_linear_indep_one_sqrt2_sqrt3 {q1 q2 q3 : ℚ}
    (h : (q1 : ℝ) + (q2 : ℝ) * Real.sqrt 2 + (q3 : ℝ) * Real.sqrt 3 = 0) :
    q1 = 0 ∧ q2 = 0 ∧ q3 = 0 := by
  have hsq : ((q1 : ℝ) + (q2 : ℝ) * Real.sqrt 2) ^ 2 = ((q3 : ℝ) * Real.sqrt 3) ^ 2 := by
    have : (q1 : ℝ) + (q2 : ℝ) * Real.sqrt 2 = -((q3 : ℝ) * Real.sqrt 3) := by linarith
    rw [this, neg_sq]
  have hexp : ((q1 ^ 2 + 2 * q2 ^ 2 - 3 * q3 ^ 2 : ℚ) : ℝ) +
      ((2 * q1 * q2 : ℚ) : ℝ) * Real.sqrt 2 = 0 := by
    push_cast
    calc ((q1 : ℝ) ^ 2 + 2 * (q2 : ℝ) ^ 2 - 3 * (q3 : ℝ) ^ 2) +
          2 * (q1 : ℝ) * (q2 : ℝ) * Real.sqrt 2
        = ((q1 : ℝ) + (q2 : ℝ) * Real.sqrt 2) ^ 2 - ((q3 : ℝ) * Real.sqrt 3) ^ 2 +
            (q2 : ℝ) ^ 2 * (2 - Real.sqrt 2 ^ 2) - (q3 : ℝ) ^ 2 * (3 - Real.sqrt 3 ^ 2) := by
          ring
      _ = 0 := by
          rw [hsq, sub_self, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
          ring
  have hq12 : q1 * q2 = 0 := by
    by_contra hne
    have h2ne : ((2 * q1 * q2 : ℚ) : ℝ) ≠ 0 :=
      Rat.cast_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero (left_ne_zero_of_mul hne))
        (right_ne_zero_of_mul hne))
    refine irrational_sqrt_two ⟨-(q1 ^ 2 + 2 * q2 ^ 2 - 3 * q3 ^ 2) / (2 * q1 * q2), ?_⟩
    rw [Rat.cast_div, Rat.cast_neg, div_eq_iff h2ne]
    linarith
  have hq3_zero : q3 = 0 := by
    rcases mul_eq_zero.mp hq12 with rfl | rfl
    · simp only [Rat.cast_zero, zero_add] at h
      by_contra hq3
      have hsq2 : ((q2 : ℝ) * Real.sqrt 2) ^ 2 = ((q3 : ℝ) * Real.sqrt 3) ^ 2 := by
        have : (q2 : ℝ) * Real.sqrt 2 = -((q3 : ℝ) * Real.sqrt 3) := by linarith
        rw [this, neg_sq]
      have hrat : (2 * q2 ^ 2 : ℚ) = 3 * q3 ^ 2 := by
        have hreal : (2 : ℝ) * (q2 : ℝ) ^ 2 = 3 * (q3 : ℝ) ^ 2 := by
          calc (2 : ℝ) * (q2 : ℝ) ^ 2 = ((q2 : ℝ) * Real.sqrt 2) ^ 2 := by
                rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
            _ = ((q3 : ℝ) * Real.sqrt 3) ^ 2 := hsq2
            _ = 3 * (q3 : ℝ) ^ 2 := by
                rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
        exact_mod_cast hreal
      have hq2_ne : q2 ≠ 0 := fun hq2 ↦ by
        rw [hq2] at hrat
        have hq3_sq : q3 ^ 2 = 0 := by linarith
        exact hq3 (sq_eq_zero_iff.mp hq3_sq)
      have hsq_cases := sq_eq_sq_iff_eq_or_eq_neg.mp hsq2
      have hsqrt6_eq : Real.sqrt 6 = (3 * (q3 : ℝ)) / (q2 : ℝ) ∨
          Real.sqrt 6 = -((3 * (q3 : ℝ)) / (q2 : ℝ)) := by
        have h6_mul : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
          rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.sqrt_mul (by norm_num)]
        have hq2_rne : ((q2 : ℚ) : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hq2_ne
        rcases hsq_cases with hpos | hneg
        · left
          rw [eq_div_iff hq2_rne, mul_comm, h6_mul, ← mul_assoc, hpos]
          calc ((q3 : ℝ) * Real.sqrt 3) * Real.sqrt 3
              = (q3 : ℝ) * (Real.sqrt 3 * Real.sqrt 3) := by ring
            _ = (q3 : ℝ) * 3 := by rw [Real.mul_self_sqrt (by norm_num)]
            _ = 3 * (q3 : ℝ) := by ring
        · right
          rw [← neg_div, eq_div_iff hq2_rne, mul_comm, h6_mul, ← mul_assoc, hneg]
          calc (-((q3 : ℝ) * Real.sqrt 3)) * Real.sqrt 3
              = -((q3 : ℝ) * (Real.sqrt 3 * Real.sqrt 3)) := by ring
            _ = -((q3 : ℝ) * 3) := by rw [Real.mul_self_sqrt (by norm_num)]
            _ = -(3 * (q3 : ℝ)) := by ring
      rcases hsqrt6_eq with hpos | hneg
      · exact irrational_sqrt_six ⟨3 * q3 / q2, by push_cast; exact hpos.symm⟩
      · exact irrational_sqrt_six ⟨-(3 * q3 / q2), by push_cast; exact hneg.symm⟩
    · simp only [Rat.cast_zero, zero_mul, add_zero] at h
      by_contra hq3
      have h3ne : ((q3 : ℚ) : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hq3
      refine irrational_sqrt_three ⟨-q1 / q3, ?_⟩
      rw [Rat.cast_div, Rat.cast_neg, div_eq_iff h3ne]
      linarith
  subst hq3_zero
  simp only [Rat.cast_zero, zero_mul, add_zero] at h
  rcases mul_eq_zero.mp hq12 with rfl | rfl
  · simp only [Rat.cast_zero, zero_add] at h
    have hq2_zero : q2 = 0 := by
      have hprod0 := mul_eq_zero.mp h
      have hsq2_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
      exact_mod_cast hprod0.resolve_right hsq2_ne
    exact ⟨rfl, hq2_zero, rfl⟩
  · simp only [Rat.cast_zero, zero_mul, add_zero] at h
    exact ⟨by exact_mod_cast h, rfl, rfl⟩

/-- Injectivity of the lattice cone parametrization `(n₁, n₂, n₃) ↦ a + n₁ ω₁ + n₂ ω₂ + n₃ ω₃`. -/
theorem lambdaOne_coord_injective :
    Function.Injective (fun p : ℕ × ℕ × ℕ ↦
      shiftA + (p.1 : ℝ) * omega1 + (p.2.1 : ℝ) * omega2 + (p.2.2 : ℝ) * omega3) := by
  rintro ⟨n1, n2, n3⟩ ⟨m1, m2, m3⟩ heq
  obtain ⟨h1, h2, h3⟩ := rat_linear_indep_one_sqrt2_sqrt3
    (q1 := (n1 : ℚ) - (m1 : ℚ)) (q2 := (n2 : ℚ) - (m2 : ℚ)) (q3 := (n3 : ℚ) - (m3 : ℚ))
    (by
      push_cast
      rw [omega1_def, omega2_def, omega3_def] at heq
      linarith)
  have hn1 : n1 = m1 := by exact_mod_cast sub_eq_zero.mp h1
  have hn2 : n2 = m2 := by exact_mod_cast sub_eq_zero.mp h2
  have hn3 : n3 = m3 := by exact_mod_cast sub_eq_zero.mp h3
  simp [hn1, hn2, hn3]

/-- Every element of `Λ₁` is at least `a ≥ 1 > 0`. -/
theorem shiftA_le_of_mem_lambdaOne {x : ℝ} (hx : x ∈ lambdaOne) : shiftA ≤ x := by
  obtain ⟨n1, n2, n3, rfl⟩ := hx
  obtain ⟨h1, h2, h3, _⟩ := omega_pos
  have : 0 ≤ (n1 : ℝ) * omega1 := mul_nonneg (Nat.cast_nonneg _) h1.le
  have : 0 ≤ (n2 : ℝ) * omega2 := mul_nonneg (Nat.cast_nonneg _) h2.le
  have : 0 ≤ (n3 : ℝ) * omega3 := mul_nonneg (Nat.cast_nonneg _) h3.le
  linarith

/-- Every element of `Λ₁` is strictly positive (`≥ 1`). -/
theorem one_le_of_mem_lambdaOne {x : ℝ} (hx : x ∈ lambdaOne) : 1 ≤ x :=
  one_le_omega.2.2.2.trans (shiftA_le_of_mem_lambdaOne hx)

/-- `Λ₁` and `-Λ₁` are disjoint. -/
theorem disjoint_lambdaOne_neg_lambdaOne : Disjoint lambdaOne (-lambdaOne) := by
  rw [Set.disjoint_left]
  intro x hx hnx
  have h1 := one_le_of_mem_lambdaOne hx
  have h2 := one_le_of_mem_lambdaOne (Set.mem_neg.mp hnx)
  linarith

/-- `0 ∉ Λ`. -/
theorem zero_notMem_lambdaSet : (0 : ℝ) ∉ lambdaSet := by
  rw [mem_lambdaSet_iff]
  rintro (h | h) <;> linarith [one_le_of_mem_lambdaOne h]

/-- Counting bound `#(Λ ∩ [-R, R]) ≤ 2 (⌊R⌋₊ + 1)³` for `R : ℝ`. -/
theorem ncard_lambdaSet_inter_Icc_le (R : ℝ) :
    (lambdaSet ∩ Set.Icc (-R) R).Finite ∧
      (lambdaSet ∩ Set.Icc (-R) R).ncard ≤ 2 * (⌊R⌋₊ + 1) ^ 3 := by
  set N : ℕ := ⌊R⌋₊ + 1
  let box : Finset (ℕ × ℕ × ℕ) :=
    Finset.range N ×ˢ (Finset.range N ×ˢ Finset.range N)
  let φ : ℕ × ℕ × ℕ → ℝ := fun p ↦
    shiftA + (p.1 : ℝ) * omega1 + (p.2.1 : ℝ) * omega2 + (p.2.2 : ℝ) * omega3
  have hsub1 : lambdaOne ∩ Set.Icc (-R) R ⊆ (box.image φ : Set ℝ) := by
    rintro x ⟨⟨n1, n2, n3, rfl⟩, _, hhi⟩
    obtain ⟨hw1, hw2, hw3, ha⟩ := one_le_omega
    have hn1 : (n1 : ℝ) ≤ R := by
      have : 0 ≤ (n2 : ℝ) * omega2 := mul_nonneg (Nat.cast_nonneg _) (by linarith)
      have : 0 ≤ (n3 : ℝ) * omega3 := mul_nonneg (Nat.cast_nonneg _) (by linarith)
      nlinarith
    have hn2 : (n2 : ℝ) ≤ R := by
      have : 0 ≤ (n1 : ℝ) * omega1 := mul_nonneg (Nat.cast_nonneg _) (by linarith)
      have : 0 ≤ (n3 : ℝ) * omega3 := mul_nonneg (Nat.cast_nonneg _) (by linarith)
      nlinarith
    have hn3 : (n3 : ℝ) ≤ R := by
      have : 0 ≤ (n1 : ℝ) * omega1 := mul_nonneg (Nat.cast_nonneg _) (by linarith)
      have : 0 ≤ (n2 : ℝ) * omega2 := mul_nonneg (Nat.cast_nonneg _) (by linarith)
      nlinarith
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨(n1, n2, n3), ?_, rfl⟩
    simp only [box, Finset.mem_product, Finset.mem_range, N]
    exact ⟨Nat.lt_succ_of_le (Nat.le_floor hn1),
      Nat.lt_succ_of_le (Nat.le_floor hn2),
      Nat.lt_succ_of_le (Nat.le_floor hn3)⟩
  have hsub2 : (-lambdaOne) ∩ Set.Icc (-R) R ⊆ ((box.image φ).image Neg.neg : Set ℝ) := by
    rintro x ⟨hx, hlo, hhi⟩
    have hmem : -x ∈ lambdaOne ∩ Set.Icc (-R) R :=
      ⟨Set.mem_neg.mp hx, by linarith, by linarith⟩
    have hy_mem := hsub1 hmem
    rw [Finset.mem_coe, Finset.mem_image] at hy_mem ⊢
    obtain ⟨y, hy, hyx⟩ := hy_mem
    exact ⟨φ y, Finset.mem_image.mpr ⟨y, hy, rfl⟩, by linarith⟩
  have hunion : lambdaSet ∩ Set.Icc (-R) R =
      (lambdaOne ∩ Set.Icc (-R) R) ∪ ((-lambdaOne) ∩ Set.Icc (-R) R) := by
    rw [lambdaSet, Set.union_inter_distrib_right]
  have hfin1 : (lambdaOne ∩ Set.Icc (-R) R).Finite := (Finset.finite_toSet _).subset hsub1
  have hfin2 : ((-lambdaOne) ∩ Set.Icc (-R) R).Finite := (Finset.finite_toSet _).subset hsub2
  have hbox_card : box.card ≤ N ^ 3 := by
    simp only [box, Finset.card_product, Finset.card_range]
    ring_nf
    exact le_rfl
  refine ⟨hunion ▸ hfin1.union hfin2, ?_⟩
  rw [hunion]
  calc ((lambdaOne ∩ Set.Icc (-R) R) ∪ ((-lambdaOne) ∩ Set.Icc (-R) R)).ncard
      ≤ (lambdaOne ∩ Set.Icc (-R) R).ncard + ((-lambdaOne) ∩ Set.Icc (-R) R).ncard :=
        Set.ncard_union_le _ _
    _ ≤ (box.image φ : Set ℝ).ncard + ((box.image φ).image Neg.neg : Set ℝ).ncard :=
        Nat.add_le_add (Set.ncard_le_ncard hsub1 (Finset.finite_toSet _))
          (Set.ncard_le_ncard hsub2 (Finset.finite_toSet _))
    _ ≤ box.card + box.card := by
        rw [Set.ncard_coe_finset, Set.ncard_coe_finset]
        exact Nat.add_le_add Finset.card_image_le
          (Finset.card_image_le.trans Finset.card_image_le)
    _ ≤ N ^ 3 + N ^ 3 := Nat.add_le_add hbox_card hbox_card
    _ = 2 * (⌊R⌋₊ + 1) ^ 3 := by dsimp only [N]; ring

/-- Cubic growth bound `#(Λ ∩ [-R, R]) ≤ 16 R³` for `1 ≤ R`. -/
theorem ncard_lambdaSet_inter_Icc_le_sixteen_mul_cube {R : ℝ} (hR : 1 ≤ R) :
    (lambdaSet ∩ Set.Icc (-R) R).ncard ≤ 16 * R ^ 3 := by
  have h1 := (ncard_lambdaSet_inter_Icc_le R).2
  have hfl : (⌊R⌋₊ : ℝ) ≤ R := Nat.floor_le (zero_le_one.trans hR)
  have hcast : ((lambdaSet ∩ Set.Icc (-R) R).ncard : ℝ) ≤ 2 * ((⌊R⌋₊ : ℝ) + 1) ^ 3 := by
    exact_mod_cast h1
  have hstep : (⌊R⌋₊ : ℝ) + 1 ≤ 2 * R := by linarith
  calc ((lambdaSet ∩ Set.Icc (-R) R).ncard : ℝ)
      ≤ 2 * ((⌊R⌋₊ : ℝ) + 1) ^ 3 := hcast
    _ ≤ 2 * (2 * R) ^ 3 := by gcongr
    _ = 16 * R ^ 3 := by ring

/-- `Λ` does not have bounded density. -/
theorem not_hasBoundedDensity_lambdaSet : ¬ HasBoundedDensity lambdaSet := by
  rintro ⟨C, hC⟩
  let N : ℕ := C + 1
  let M : ℕ := ⌊(N : ℝ) * omega2⌋₊ + 1
  let x0 : ℝ := shiftA + (M : ℝ)
  let m : Fin N → ℕ := fun j ↦ ⌊((j.1 : ℕ) : ℝ) * omega2⌋₊
  let f : Fin N → ℝ := fun j ↦ shiftA + ((M - m j : ℕ) : ℝ) * omega1 + ((j.1 : ℕ) : ℝ) * omega2
  have hm_le (j : Fin N) : m j ≤ M := by
    have hj_lt : ((j.1 : ℕ) : ℝ) * omega2 ≤ (N : ℝ) * omega2 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast j.2.le) omega_pos.2.1.le
    exact (Nat.floor_mono hj_lt).trans (Nat.le_succ _)
  have hf_inj : Function.Injective f := by
    intro i j hij
    obtain ⟨_, h2, _⟩ := rat_linear_indep_one_sqrt2_sqrt3
      (q1 := ((M - m i : ℕ) : ℚ) - ((M - m j : ℕ) : ℚ))
      (q2 := ((i.1 : ℕ) : ℚ) - ((j.1 : ℕ) : ℚ))
      (q3 := 0)
      (by
        push_cast
        dsimp only [f] at hij
        rw [omega1_def, omega2_def] at hij
        linarith)
    exact Fin.ext (by exact_mod_cast sub_eq_zero.mp h2)
  have hf_mem (j : Fin N) : f j ∈ lambdaSet ∩ Set.Ico x0 (x0 + 1) := by
    have hnonneg : 0 ≤ ((j.1 : ℕ) : ℝ) * omega2 :=
      mul_nonneg (Nat.cast_nonneg _) omega_pos.2.1.le
    have hm_le_real : (m j : ℝ) ≤ ((j.1 : ℕ) : ℝ) * omega2 := Nat.floor_le hnonneg
    have hlt_m : ((j.1 : ℕ) : ℝ) * omega2 < (m j : ℝ) + 1 := Nat.lt_floor_add_one _
    have hsub : ((M - m j : ℕ) : ℝ) = (M : ℝ) - (m j : ℝ) := Nat.cast_sub (hm_le j)
    refine ⟨Or.inl ⟨M - m j, j.1, 0, by simp [f]⟩, ?_, ?_⟩
    · dsimp only [f, x0]
      rw [omega1_def, hsub]
      linarith
    · dsimp only [f, x0]
      rw [omega1_def, hsub]
      linarith
  obtain ⟨hfin, hcard⟩ := hC x0
  have himg_sub : ((Finset.univ.image f : Finset ℝ) : Set ℝ) ⊆ lambdaSet ∩ Set.Ico x0 (x0 + 1) := by
    rintro y hy
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨j, -, rfl⟩
    exact hf_mem j
  have hle := Set.ncard_le_ncard himg_sub hfin
  rw [Set.ncard_coe_finset, Finset.card_image_of_injective _ hf_inj, Finset.card_fin] at hle
  omega

/-- `Λ` is not uniformly discrete. -/
theorem not_isUniformlyDiscrete_lambdaSet : ¬ Metric.IsUniformlyDiscrete lambdaSet := by
  rw [Metric.isUniformlyDiscrete_iff]
  simp only [Real.dist_eq]
  rintro ⟨δ, hδ, hsep⟩
  refine not_hasBoundedDensity_lambdaSet ⟨⌊1 / δ⌋₊ + 1, fun x ↦ ?_⟩
  have hfin_Icc : (lambdaSet ∩ Set.Icc (- (|x| + 1)) (|x| + 1)).Finite :=
    (ncard_lambdaSet_inter_Icc_le (|x| + 1)).1
  have hsub_Icc : lambdaSet ∩ Set.Ico x (x + 1) ⊆
      lambdaSet ∩ Set.Icc (- (|x| + 1)) (|x| + 1) := by
    rintro y ⟨hy, hlo, hhi⟩
    exact ⟨hy, by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
  have hfin : (lambdaSet ∩ Set.Ico x (x + 1)).Finite := hfin_Icc.subset hsub_Icc
  refine ⟨hfin, ?_⟩
  let K : ℕ := ⌊1 / δ⌋₊ + 1
  let bucket : Fin K → Set ℝ := fun i ↦
    (lambdaSet ∩ Set.Ico x (x + 1)) ∩ Set.Ico (x + (i.1 : ℝ) * δ) (x + ((i.1 : ℝ) + 1) * δ)
  have hbucket_fin (i : Fin K) : (bucket i).Finite := hfin.subset Set.inter_subset_left
  have hsub_union : lambdaSet ∩ Set.Ico x (x + 1) ⊆ ⋃ i : Fin K, bucket i := by
    rintro y ⟨hy, hlo, hhi⟩
    have hyx : 0 ≤ y - x := sub_nonneg.mpr hlo
    set idx : ℕ := ⌊(y - x) / δ⌋₊
    have hidx_lt : idx < K := by
      have hdiv_lt : (y - x) / δ < 1 / δ :=
        div_lt_div_of_pos_right (by linarith) hδ
      exact Nat.lt_succ_of_le (Nat.floor_mono hdiv_lt.le)
    refine Set.mem_iUnion.mpr ⟨⟨idx, hidx_lt⟩, ⟨hy, hlo, hhi⟩, ?_, ?_⟩
    · have := (le_div_iff₀ hδ).mp (Nat.floor_le (div_nonneg hyx hδ.le))
      linarith
    · have := (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one ((y - x) / δ))
      linarith
  have hbucket_card (i : Fin K) : (bucket i).ncard ≤ 1 := by
    rw [Set.ncard_le_one_iff (hs := hbucket_fin i)]
    intro a b ha hb
    by_contra hne
    have hge := hsep a ha.1.1 b hb.1.1 hne
    have ha1 := ha.2.1; have ha2 := ha.2.2
    have hb1 := hb.2.1; have hb2 := hb.2.2
    rcases le_or_gt a b with hab | hba
    · rw [abs_of_nonpos (sub_nonpos.mpr hab)] at hge; linarith
    · rw [abs_of_pos (sub_pos.mpr hba)] at hge; linarith
  have hunion_fin : (⋃ i : Fin K, bucket i).Finite := Set.finite_iUnion hbucket_fin
  have hcard_union : (⋃ i : Fin K, bucket i).ncard ≤ ∑ i : Fin K, (bucket i).ncard := by
    have heq : (hunion_fin.toFinset : Set ℝ) = ⋃ i : Fin K, bucket i := hunion_fin.coe_toFinset
    have hsub_fin : hunion_fin.toFinset ⊆
        Finset.univ.biUnion (fun i : Fin K ↦ (hbucket_fin i).toFinset) := by
      intro y hy
      rw [Set.Finite.mem_toFinset, Set.mem_iUnion] at hy
      obtain ⟨i, hi⟩ := hy
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, (hbucket_fin i).mem_toFinset.mpr hi⟩
    rw [← heq, Set.ncard_coe_finset]
    calc hunion_fin.toFinset.card
        ≤ (Finset.univ.biUnion fun i : Fin K ↦ (hbucket_fin i).toFinset).card :=
          Finset.card_le_card hsub_fin
      _ ≤ ∑ i : Fin K, (hbucket_fin i).toFinset.card := Finset.card_biUnion_le
      _ = ∑ i : Fin K, (bucket i).ncard := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Set.ncard_coe_finset, (hbucket_fin i).coe_toFinset]
  calc (lambdaSet ∩ Set.Ico x (x + 1)).ncard
      ≤ (⋃ i : Fin K, bucket i).ncard := Set.ncard_le_ncard hsub_union hunion_fin
    _ ≤ ∑ i : Fin K, (bucket i).ncard := hcard_union
    _ ≤ ∑ _i : Fin K, 1 := Finset.sum_le_sum fun i _ ↦ hbucket_card i
    _ = K := by simp

/-- `Λ` is not a periodic set on `ℝ`. -/
theorem not_isPeriodicSet_lambdaSet : ¬ MeasureTheory.IsPeriodicSet lambdaSet :=
  fun hper ↦ not_isUniformlyDiscrete_lambdaSet hper.exists_pos_le_abs_sub

/-- `Λ` is not a finite disjoint union of arithmetic progressions. -/
theorem not_isDisjointUnionArithProg_lambdaSet :
    ¬ MeasureTheory.IsDisjointUnionArithProg lambdaSet := by
  rintro ⟨N, a, b, ha, -, hEq⟩
  refine not_hasBoundedDensity_lambdaSet ⟨∑ j : Fin N, (⌊1 / a j⌋₊ + 2), fun x ↦ ?_⟩
  let ap : Fin N → Set ℝ := fun j ↦ {y : ℝ | ∃ k : ℤ, y = a j * (k : ℝ) + b j}
  have hap_bound (j : Fin N) :
      (ap j ∩ Set.Ico x (x + 1)).Finite ∧ (ap j ∩ Set.Ico x (x + 1)).ncard ≤ ⌊1 / a j⌋₊ + 2 := by
    have haj : 0 < a j := ha j
    let lo : ℤ := ⌈(x - b j) / a j⌉
    let hi : ℤ := ⌊(x + 1 - b j) / a j⌋
    have hsub : ap j ∩ Set.Ico x (x + 1) ⊆
        (Finset.Icc lo hi : Set ℤ).image (fun k : ℤ ↦ a j * (k : ℝ) + b j) := by
      rintro y ⟨⟨k, rfl⟩, hxlo, hxhi⟩
      refine ⟨k, ?_, rfl⟩
      simp only [Finset.coe_Icc, Set.mem_Icc, lo, hi, Int.ceil_le, Int.le_floor]
      constructor
      · rw [div_le_iff₀ haj]
        linarith [mul_comm (a j) (k : ℝ)]
      · rw [le_div_iff₀ haj]
        linarith [mul_comm (a j) (k : ℝ)]
    have hfin_img : ((Finset.Icc lo hi : Set ℤ).image (fun k : ℤ ↦ a j * (k : ℝ) + b j)).Finite :=
      (Finset.finite_toSet _).image _
    refine ⟨hfin_img.subset hsub, ?_⟩
    calc (ap j ∩ Set.Ico x (x + 1)).ncard
        ≤ ((Finset.Icc lo hi : Set ℤ).image (fun k : ℤ ↦ a j * (k : ℝ) + b j)).ncard :=
          Set.ncard_le_ncard hsub hfin_img
      _ ≤ (Finset.Icc lo hi : Set ℤ).ncard := Set.ncard_image_le (Finset.finite_toSet _)
      _ = (Finset.Icc lo hi).card := Set.ncard_coe_finset _
      _ = (hi + 1 - lo).toNat := Int.card_Icc lo hi
      _ ≤ ⌊1 / a j⌋₊ + 2 := by
          have hlo_ge : (x - b j) / a j ≤ (lo : ℝ) := Int.le_ceil _
          have hhi_le : (hi : ℝ) ≤ (x + 1 - b j) / a j := Int.floor_le _
          have hdiff : ((hi + 1 - lo : ℤ) : ℝ) ≤ 1 / a j + 1 := by
            push_cast
            have h1 : (x + 1 - b j) / a j - (x - b j) / a j = 1 / a j := by
              rw [← sub_div]; ring_nf
            linarith
          have hnat : ((hi + 1 - lo).toNat : ℝ) ≤ (⌊1 / a j⌋₊ : ℝ) + 2 := by
            by_cases hnonneg : 0 ≤ hi + 1 - lo
            · have hcast_eq : (((hi + 1 - lo).toNat : ℤ) : ℝ) = ((hi + 1 - lo : ℤ) : ℝ) := by
                exact_mod_cast Int.toNat_of_nonneg hnonneg
              rw [Int.cast_natCast] at hcast_eq
              rw [hcast_eq]
              have hfl : 1 / a j < (⌊1 / a j⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
              linarith
            · push Not at hnonneg
              have h0 : (hi + 1 - lo).toNat = 0 := Int.toNat_of_nonpos hnonneg.le
              rw [h0, Nat.cast_zero]
              positivity
          exact_mod_cast hnat
  have hunion_eq : lambdaSet ∩ Set.Ico x (x + 1) = ⋃ j : Fin N, (ap j ∩ Set.Ico x (x + 1)) := by
    rw [hEq, Set.iUnion_inter]
  rw [hunion_eq]
  let S_fin : Fin N → Finset ℝ := fun j ↦ (hap_bound j).1.toFinset
  have hsub_fin : (⋃ j : Fin N, (ap j ∩ Set.Ico x (x + 1))) ⊆
      ((Finset.univ.biUnion S_fin : Finset ℝ) : Set ℝ) := by
    intro y hy
    rcases Set.mem_iUnion.mp hy with ⟨j, hj⟩
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
      ⟨j, Finset.mem_univ j, (hap_bound j).1.mem_toFinset.mpr hj⟩)
  refine ⟨(Finset.finite_toSet _).subset hsub_fin, ?_⟩
  calc (⋃ j : Fin N, (ap j ∩ Set.Ico x (x + 1))).ncard
      ≤ ((Finset.univ.biUnion S_fin : Finset ℝ) : Set ℝ).ncard :=
          Set.ncard_le_ncard hsub_fin (Finset.finite_toSet _)
    _ = (Finset.univ.biUnion S_fin).card := Set.ncard_coe_finset _
    _ ≤ ∑ j : Fin N, (S_fin j).card := Finset.card_biUnion_le
    _ = ∑ j : Fin N, (ap j ∩ Set.Ico x (x + 1)).ncard := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Set.ncard_coe_finset, (hap_bound j).1.coe_toFinset]
    _ ≤ ∑ j : Fin N, (⌊1 / a j⌋₊ + 2) := Finset.sum_le_sum fun j _ ↦ (hap_bound j).2

/-! ### 4. Local Counting Bound on `S` -/

private lemma arithProg_inter_Icc_unit_ncard_le {ω : ℝ} (hω : 1 ≤ ω) (hω_le : ω ≤ 2) (N : ℕ) :
    ({x : ℝ | ∃ k : ℤ, x = (k : ℝ) / ω} ∩ Set.Icc (N : ℝ) ((N : ℝ) + 1)).Finite ∧
      ({x : ℝ | ∃ k : ℤ, x = (k : ℝ) / ω} ∩ Set.Icc (N : ℝ) ((N : ℝ) + 1)).ncard ≤ 3 := by
  have hω_pos : 0 < ω := zero_lt_one.trans_le hω
  let a : ℤ := ⌊(N : ℝ) * ω⌋
  let S0 : Finset ℝ := ({a, a + 1, a + 2} : Finset ℤ).image (fun k : ℤ ↦ (k : ℝ) / ω)
  have hsub :
      {x : ℝ | ∃ k : ℤ, x = (k : ℝ) / ω} ∩ Set.Icc (N : ℝ) ((N : ℝ) + 1) ⊆ (S0 : Set ℝ) := by
    rintro x ⟨⟨k, rfl⟩, hlo, hhi⟩
    have hk_lo_real : (N : ℝ) * ω ≤ (k : ℝ) := (le_div_iff₀ hω_pos).mp hlo
    have hk_hi_real : (k : ℝ) ≤ ((N : ℝ) + 1) * ω := (div_le_iff₀ hω_pos).mp hhi
    have ha_le : a ≤ k := Int.floor_le_iff.mpr (by linarith)
    have hlt_a : (N : ℝ) * ω < (a : ℝ) + 1 := Int.lt_floor_add_one _
    have hk_lt : k < a + 3 := by
      have h1 : (k : ℝ) < (a : ℝ) + 3 := by linarith
      have h2 : (k : ℝ) < ((a + 3 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast h2
    have hk_mem : k ∈ ({a, a + 1, a + 2} : Finset ℤ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨k, hk_mem, rfl⟩)
  refine ⟨(Finset.finite_toSet S0).subset hsub, ?_⟩
  calc ({x : ℝ | ∃ k : ℤ, x = (k : ℝ) / ω} ∩ Set.Icc (N : ℝ) ((N : ℝ) + 1)).ncard
      ≤ (S0 : Set ℝ).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet S0)
    _ = S0.card := Set.ncard_coe_finset S0
    _ ≤ ({a, a + 1, a + 2} : Finset ℤ).card := Finset.card_image_le
    _ ≤ 3 := by
        refine (Finset.card_insert_le _ _).trans ?_
        have h2 : ({a + 1, a + 2} : Finset ℤ).card ≤ 2 :=
          (Finset.card_insert_le _ _).trans (by simp)
        omega

/-- Every unit interval `[N, N + 1]` (`N : ℕ`) contains at most `8` points of `S`. -/
theorem spectrumS_inter_Icc_unit_ncard_le (N : ℕ) :
    (spectrumS ∩ Set.Icc (N : ℝ) ((N : ℝ) + 1)).Finite ∧
      (spectrumS ∩ Set.Icc (N : ℝ) ((N : ℝ) + 1)).ncard ≤ 8 := by
  let I := Set.Icc (N : ℝ) ((N : ℝ) + 1)
  let A1 := {x : ℝ | ∃ k : ℤ, x = (k : ℝ) / omega1} ∩ I
  let A2 := {x : ℝ | ∃ k : ℤ, x = (k : ℝ) / omega2} ∩ I
  let A3 := {x : ℝ | ∃ k : ℤ, x = (k : ℝ) / omega3} ∩ I
  have hA1 : A1.Finite ∧ A1.ncard ≤ 2 := by
    have hsub : A1 ⊆ ({(N : ℝ), (N : ℝ) + 1} : Set ℝ) := by
      rintro x ⟨⟨k, rfl⟩, hlo, hhi⟩
      rw [omega1_def, div_one] at hlo hhi ⊢
      have hk_lo : (N : ℤ) ≤ k := by exact_mod_cast hlo
      have hk_hi : k ≤ (N : ℤ) + 1 := by exact_mod_cast hhi
      have hcases : k = (N : ℤ) ∨ k = (N : ℤ) + 1 := by omega
      rcases hcases with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (by push_cast; rfl)
    refine ⟨((Set.finite_singleton _).insert _).subset hsub, ?_⟩
    calc A1.ncard ≤ ({(N : ℝ), (N : ℝ) + 1} : Set ℝ).ncard :=
          Set.ncard_le_ncard hsub ((Set.finite_singleton _).insert _)
      _ ≤ 2 := by
          refine (Set.ncard_insert_le _ _).trans ?_
          simp
  have homega2_le : omega2 ≤ 2 := by
    rw [omega2_def, show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have homega3_le : omega3 ≤ 2 := by
    rw [omega3_def, show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hA2 := arithProg_inter_Icc_unit_ncard_le one_le_omega.2.1 homega2_le N
  have hA3 := arithProg_inter_Icc_unit_ncard_le one_le_omega.2.2.1 homega3_le N
  have hunion : spectrumS ∩ I = A1 ∪ (A2 ∪ A3) := by
    rw [spectrumS, Set.union_inter_distrib_right, Set.union_inter_distrib_right, Set.union_assoc]
  refine ⟨hunion ▸ hA1.1.union (hA2.1.union hA3.1), ?_⟩
  rw [hunion]
  calc (A1 ∪ (A2 ∪ A3)).ncard ≤ A1.ncard + (A2 ∪ A3).ncard := Set.ncard_union_le _ _
    _ ≤ A1.ncard + (A2.ncard + A3.ncard) := Nat.add_le_add_left (Set.ncard_union_le _ _) _
    _ ≤ 2 + (3 + 3) := Nat.add_le_add hA1.2 (Nat.add_le_add hA2.2 hA3.2)

/-! ### 5. Spectral Coefficients `b_k`, `c_k`, `d_k` and Diophantine Growth Bounds -/

/-- Spectral coefficient `b_k` at `k ∈ ℤ \ {0}` (equation `\label{eq:b_k}`). -/
def coeffB (k : ℤ) : ℝ :=
  (-1 : ℝ) ^ (k + 1) /
    (4 * omega1 * Real.sin (Real.pi * (k : ℝ) * (omega2 / omega1)) *
      Real.sin (Real.pi * (k : ℝ) * (omega3 / omega1)))

/-- Spectral coefficient `c_k` at `k / √2` for `k ∈ ℤ \ {0}` (equation `\label{eq:c_k}`). -/
def coeffC (k : ℤ) : ℝ :=
  (-1 : ℝ) ^ (k + 1) /
    (4 * omega2 * Real.sin (Real.pi * (k : ℝ) * (omega1 / omega2)) *
      Real.sin (Real.pi * (k : ℝ) * (omega3 / omega2)))

/-- Spectral coefficient `d_k` at `k / √3` for `k ∈ ℤ \ {0}` (equation `\label{eq:d_k}`). -/
def coeffD (k : ℤ) : ℝ :=
  (-1 : ℝ) ^ (k + 1) /
    (4 * omega3 * Real.sin (Real.pi * (k : ℝ) * (omega1 / omega3)) *
      Real.sin (Real.pi * (k : ℝ) * (omega2 / omega3)))

/-- Definitional equation for `coeffB`. -/
theorem coeffB_def (k : ℤ) :
    coeffB k = (-1 : ℝ) ^ (k + 1) /
      (4 * omega1 * Real.sin (Real.pi * (k : ℝ) * (omega2 / omega1)) *
        Real.sin (Real.pi * (k : ℝ) * (omega3 / omega1))) := rfl

/-- Definitional equation for `coeffC`. -/
theorem coeffC_def (k : ℤ) :
    coeffC k = (-1 : ℝ) ^ (k + 1) /
      (4 * omega2 * Real.sin (Real.pi * (k : ℝ) * (omega1 / omega2)) *
        Real.sin (Real.pi * (k : ℝ) * (omega3 / omega2))) := rfl

/-- Definitional equation for `coeffD`. -/
theorem coeffD_def (k : ℤ) :
    coeffD k = (-1 : ℝ) ^ (k + 1) /
      (4 * omega3 * Real.sin (Real.pi * (k : ℝ) * (omega1 / omega3)) *
        Real.sin (Real.pi * (k : ℝ) * (omega2 / omega3))) := rfl

/-- Jordan-type lower bound `2 |x - m| ≤ |sin(π x)|` when `|x - m| ≤ 1/2`. -/
theorem two_mul_abs_sub_le_abs_sin_pi {x : ℝ} {m : ℤ} (hm : |x - (m : ℝ)| ≤ 1 / 2) :
    2 * |x - (m : ℝ)| ≤ |Real.sin (Real.pi * x)| := by
  have hper : |Real.sin (Real.pi * x)| = |Real.sin (Real.pi * (x - (m : ℝ)))| := by
    have heq : Real.pi * x = Real.pi * (x - (m : ℝ)) + (m : ℝ) * Real.pi := by ring
    rw [heq, Real.sin_add_int_mul_pi, abs_mul, abs_zpow (-1 : ℝ) m, abs_neg, abs_one, one_zpow,
      one_mul]
  rw [hper]
  set t : ℝ := x - (m : ℝ)
  have ht_abs : |t| ≤ 1 / 2 := hm
  have hpi_t : 0 ≤ Real.pi * |t| := mul_nonneg Real.pi_pos.le (abs_nonneg t)
  have hpi_le : Real.pi * |t| ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hsin_abs : |Real.sin (Real.pi * t)| = Real.sin (Real.pi * |t|) := by
    rcases le_or_gt 0 t with ht | ht
    · have habs : |t| = t := abs_of_nonneg ht
      rw [habs, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (habs ▸ hpi_t)
        (by linarith [habs ▸ hpi_le]))]
    · have habs : |t| = -t := abs_of_neg ht
      have hneg_eq : Real.pi * t = -(Real.pi * (-t)) := by ring
      rw [habs, hneg_eq, Real.sin_neg, abs_neg,
        abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (habs ▸ hpi_t)
          (by linarith [habs ▸ hpi_le]))]
  rw [hsin_abs]
  have hj := Real.mul_le_sin hpi_t hpi_le
  have hsimp : 2 / Real.pi * (Real.pi * |t|) = 2 * |t| := by
    field_simp [Real.pi_ne_zero]
  linarith

/-- Uniform Diophantine lower bound for `|k * (√D / M) - m|` when `D ≤ 6` is non-square
and `1 ≤ M ≤ 3`. -/
private lemma diophantine_sqrt_div_lower {D M : ℕ} (hD : ¬ IsSquare D) (hD_le : D ≤ 6)
    (hM : 1 ≤ M) (hM_le : M ≤ 3) {k : ℤ} (hk : k ≠ 0) (m : ℤ) :
    1 / (45 * |(k : ℝ)|) ≤ |(k : ℝ) * (Real.sqrt D / (M : ℝ)) - (m : ℝ)| := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hD_pos : (0 : ℝ) < (D : ℝ) := by
    have : 0 < D := Nat.pos_of_ne_zero fun h0 ↦ hD ⟨0, by simp [h0]⟩
    exact_mod_cast this
  have hsqrt_pos : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD_pos
  have hk_abs_pos : (0 : ℝ) < |(k : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk)
  have hk_ge_one : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
  by_cases hclose : |(k : ℝ) * (Real.sqrt D / (M : ℝ)) - (m : ℝ)| ≤ 1
  · have hnum_int : (1 : ℝ) ≤ |(D : ℝ) * (k : ℝ) ^ 2 - (M : ℝ) ^ 2 * (m : ℝ) ^ 2| := by
      have hne_int : (D : ℤ) * k ^ 2 - (M : ℤ) ^ 2 * m ^ 2 ≠ 0 := by
        intro hzero
        have heq : (D : ℤ) * k ^ 2 = (M : ℤ) ^ 2 * m ^ 2 := sub_eq_zero.mp hzero
        have hirr : Irrational (Real.sqrt D) := irrational_sqrt_nat hD
        have hk_ne : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
        have hsq : ((M : ℝ) * (m : ℝ)) ^ 2 = ((k : ℝ) * Real.sqrt D) ^ 2 := by
          calc ((M : ℝ) * (m : ℝ)) ^ 2 = ((M : ℤ) ^ 2 * m ^ 2 : ℤ) := by push_cast; ring
            _ = ((D : ℤ) * k ^ 2 : ℤ) := by exact_mod_cast heq.symm
            _ = (k : ℝ) ^ 2 * (Real.sqrt D) ^ 2 := by
                push_cast; rw [Real.sq_sqrt hD_pos.le]; ring
            _ = ((k : ℝ) * Real.sqrt D) ^ 2 := by ring
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
        · refine hirr ⟨((M : ℚ) * (m : ℚ)) / (k : ℚ), ?_⟩
          rw [Rat.cast_div, Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast, Rat.cast_intCast,
            div_eq_iff hk_ne]
          linarith
        · refine hirr ⟨-((M : ℚ) * (m : ℚ)) / (k : ℚ), ?_⟩
          rw [Rat.cast_div, Rat.cast_neg, Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast,
            Rat.cast_intCast, div_eq_iff hk_ne]
          linarith
      have hcast : (1 : ℤ) ≤ |(D : ℤ) * k ^ 2 - (M : ℤ) ^ 2 * m ^ 2| := Int.one_le_abs hne_int
      exact_mod_cast hcast
    have hsqrt_le : Real.sqrt D ≤ 3 := by
      calc Real.sqrt D ≤ Real.sqrt 9 := Real.sqrt_le_sqrt (by exact_mod_cast (by omega : D ≤ 9))
        _ = 3 := by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hM_le_real : (M : ℝ) ≤ 3 := by exact_mod_cast hM_le
    have hM_ge_one : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hm_le : |(m : ℝ)| ≤ 4 * |(k : ℝ)| := by
      have hsub_abs : |(m : ℝ)| - |(k : ℝ) * (Real.sqrt D / (M : ℝ))| ≤ 1 :=
        (abs_sub_abs_le_abs_sub (m : ℝ) ((k : ℝ) * (Real.sqrt D / (M : ℝ)))).trans
          (by rwa [abs_sub_comm])
      have hratio : Real.sqrt D / (M : ℝ) ≤ 3 := (div_le_iff₀ hM_pos).mpr (by nlinarith)
      rw [abs_mul, abs_of_pos (div_pos hsqrt_pos hM_pos)] at hsub_abs
      nlinarith
    have hdenom_le : |(M : ℝ) * ((k : ℝ) * Real.sqrt D + (M : ℝ) * (m : ℝ))| ≤ 45 * |(k : ℝ)| := by
      rw [abs_mul, abs_of_pos hM_pos]
      have htri : |(k : ℝ) * Real.sqrt D + (M : ℝ) * (m : ℝ)| ≤
          |(k : ℝ)| * Real.sqrt D + (M : ℝ) * |(m : ℝ)| := by
        calc |(k : ℝ) * Real.sqrt D + (M : ℝ) * (m : ℝ)|
            ≤ |(k : ℝ) * Real.sqrt D| + |(M : ℝ) * (m : ℝ)| := abs_add_le _ _
          _ = |(k : ℝ)| * Real.sqrt D + (M : ℝ) * |(m : ℝ)| := by
              rw [abs_mul, abs_mul, abs_of_pos hsqrt_pos, abs_of_pos hM_pos]
      calc (M : ℝ) * |(k : ℝ) * Real.sqrt D + (M : ℝ) * (m : ℝ)|
          ≤ (M : ℝ) * (|(k : ℝ)| * Real.sqrt D + (M : ℝ) * |(m : ℝ)|) :=
            mul_le_mul_of_nonneg_left htri hM_pos.le
        _ ≤ 3 * (|(k : ℝ)| * 3 + 3 * (4 * |(k : ℝ)|)) := by gcongr
        _ = 45 * |(k : ℝ)| := by ring
    have hprod_eq : |(k : ℝ) * (Real.sqrt D / (M : ℝ)) - (m : ℝ)| *
        |(M : ℝ) * ((k : ℝ) * Real.sqrt D + (M : ℝ) * (m : ℝ))| =
        |(D : ℝ) * (k : ℝ) ^ 2 - (M : ℝ) ^ 2 * (m : ℝ) ^ 2| := by
      rw [← abs_mul]
      congr 1
      have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
      calc ((k : ℝ) * (Real.sqrt D / (M : ℝ)) - (m : ℝ)) *
            ((M : ℝ) * ((k : ℝ) * Real.sqrt D + (M : ℝ) * (m : ℝ)))
          = ((k : ℝ) * Real.sqrt D - (M : ℝ) * (m : ℝ)) *
              ((k : ℝ) * Real.sqrt D + (M : ℝ) * (m : ℝ)) := by field_simp
        _ = (k : ℝ) ^ 2 * (Real.sqrt D) ^ 2 - (M : ℝ) ^ 2 * (m : ℝ) ^ 2 := by ring
        _ = (D : ℝ) * (k : ℝ) ^ 2 - (M : ℝ) ^ 2 * (m : ℝ) ^ 2 := by
            rw [Real.sq_sqrt hD_pos.le]; ring
    rw [div_le_iff₀ (by positivity)]
    calc (1 : ℝ) ≤ |(D : ℝ) * (k : ℝ) ^ 2 - (M : ℝ) ^ 2 * (m : ℝ) ^ 2| := hnum_int
      _ = |(k : ℝ) * (Real.sqrt D / (M : ℝ)) - (m : ℝ)| *
            |(M : ℝ) * ((k : ℝ) * Real.sqrt D + (M : ℝ) * (m : ℝ))| := hprod_eq.symm
      _ ≤ |(k : ℝ) * (Real.sqrt D / (M : ℝ)) - (m : ℝ)| * (45 * |(k : ℝ)|) :=
            mul_le_mul_of_nonneg_left hdenom_le (abs_nonneg _)
  · push Not at hclose
    have h45 : 1 / (45 * |(k : ℝ)|) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    exact h45.trans hclose.le

private lemma abs_sin_pi_mul_sqrt_div_ge {D M : ℕ} (hD : ¬ IsSquare D) (hD_le : D ≤ 6)
    (hM : 1 ≤ M) (hM_le : M ≤ 3) {k : ℤ} (hk : k ≠ 0) :
    2 / (45 * |(k : ℝ)|) ≤ |Real.sin (Real.pi * (k : ℝ) * (Real.sqrt D / (M : ℝ)))| := by
  set x : ℝ := (k : ℝ) * (Real.sqrt D / (M : ℝ))
  let m : ℤ := round x
  have hm_half : |x - (m : ℝ)| ≤ 1 / 2 := abs_sub_round x
  have h1 := two_mul_abs_sub_le_abs_sin_pi hm_half
  have h2 := diophantine_sqrt_div_lower hD hD_le hM hM_le hk m
  calc 2 / (45 * |(k : ℝ)|) = 2 * (1 / (45 * |(k : ℝ)|)) := by ring
    _ ≤ 2 * |x - (m : ℝ)| := mul_le_mul_of_nonneg_left h2 (by norm_num)
    _ ≤ |Real.sin (Real.pi * x)| := h1
    _ = |Real.sin (Real.pi * (k : ℝ) * (Real.sqrt D / (M : ℝ)))| := by
        dsimp only [x]; ring_nf

private lemma abs_sin_pi_ratio_12_ge {k : ℤ} (hk : k ≠ 0) :
    2 / (45 * |(k : ℝ)|) ≤ |Real.sin (Real.pi * (k : ℝ) * (omega2 / omega1))| := by
  have h := abs_sin_pi_mul_sqrt_div_ge (D := 2) (M := 1)
    not_isSquare_two (by norm_num) le_rfl (by norm_num) hk
  convert h using 3
  rw [omega1_def, omega2_def]
  push_cast
  ring

private lemma abs_sin_pi_ratio_13_ge {k : ℤ} (hk : k ≠ 0) :
    2 / (45 * |(k : ℝ)|) ≤ |Real.sin (Real.pi * (k : ℝ) * (omega3 / omega1))| := by
  have h := abs_sin_pi_mul_sqrt_div_ge (D := 3) (M := 1)
    not_isSquare_three (by norm_num) le_rfl (by norm_num) hk
  convert h using 3
  rw [omega1_def, omega3_def]
  push_cast
  ring

private lemma abs_sin_pi_ratio_21_ge {k : ℤ} (hk : k ≠ 0) :
    2 / (45 * |(k : ℝ)|) ≤ |Real.sin (Real.pi * (k : ℝ) * (omega1 / omega2))| := by
  have h := abs_sin_pi_mul_sqrt_div_ge (D := 2) (M := 2)
    not_isSquare_two (by norm_num) (by norm_num) (by norm_num) hk
  convert h using 3
  rw [omega1_def, omega2_def]
  push_cast
  field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
  ring_nf
  rw [Real.sq_sqrt (by norm_num)]

private lemma abs_sin_pi_ratio_31_ge {k : ℤ} (hk : k ≠ 0) :
    2 / (45 * |(k : ℝ)|) ≤ |Real.sin (Real.pi * (k : ℝ) * (omega1 / omega3))| := by
  have h := abs_sin_pi_mul_sqrt_div_ge (D := 3) (M := 3)
    not_isSquare_three (by norm_num) (by norm_num) (by norm_num) hk
  convert h using 3
  rw [omega1_def, omega3_def]
  push_cast
  field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 3)]
  ring_nf
  rw [Real.sq_sqrt (by norm_num)]

private lemma abs_sin_pi_ratio_23_ge {k : ℤ} (hk : k ≠ 0) :
    2 / (45 * |(k : ℝ)|) ≤ |Real.sin (Real.pi * (k : ℝ) * (omega3 / omega2))| := by
  have h := abs_sin_pi_mul_sqrt_div_ge (D := 6) (M := 2)
    not_isSquare_six (by norm_num) (by norm_num) (by norm_num) hk
  convert h using 3
  rw [omega2_def, omega3_def]
  push_cast
  have h6 : Real.sqrt 6 = Real.sqrt 3 * Real.sqrt 2 := by
    rw [show (6 : ℝ) = 3 * 2 by norm_num, Real.sqrt_mul (by norm_num)]
  rw [h6]
  field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
  rw [Real.sq_sqrt (by norm_num)]

private lemma abs_sin_pi_ratio_32_ge {k : ℤ} (hk : k ≠ 0) :
    2 / (45 * |(k : ℝ)|) ≤ |Real.sin (Real.pi * (k : ℝ) * (omega2 / omega3))| := by
  have h := abs_sin_pi_mul_sqrt_div_ge (D := 6) (M := 3)
    not_isSquare_six (by norm_num) (by norm_num) (by norm_num) hk
  convert h using 3
  rw [omega2_def, omega3_def]
  push_cast
  have h6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.sqrt_mul (by norm_num)]
  rw [h6]
  field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 3)]
  rw [Real.sq_sqrt (by norm_num)]

private lemma inv_four_mul_sin_prod_le {ω s1 s2 : ℝ} (hω : 1 ≤ ω) {k : ℤ} (hk : k ≠ 0)
    (hs1 : 2 / (45 * |(k : ℝ)|) ≤ |s1|) (hs2 : 2 / (45 * |(k : ℝ)|) ≤ |s2|) :
    |(-1 : ℝ) ^ (k + 1) / (4 * ω * s1 * s2)| ≤ 130 * (k : ℝ) ^ 2 := by
  have hk_pos : (0 : ℝ) < |(k : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk)
  have h1_pos : 0 < |s1| := lt_of_lt_of_le (by positivity) hs1
  have h2_pos : 0 < |s2| := lt_of_lt_of_le (by positivity) hs2
  have hdenom_pos : 0 < 16 / (2025 * (k : ℝ) ^ 2) := by
    have hk2_pos : 0 < (k : ℝ) ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hk)
    positivity
  have hdenom_ge : 16 / (2025 * (k : ℝ) ^ 2) ≤ |4 * ω * s1 * s2| := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_of_pos (zero_lt_one.trans_le hω)]
    have hprod : (2 / (45 * |(k : ℝ)|)) * (2 / (45 * |(k : ℝ)|)) ≤ |s1| * |s2| :=
      mul_le_mul hs1 hs2 (by positivity) (by positivity)
    have hsq_abs : |(k : ℝ)| ^ 2 = (k : ℝ) ^ 2 := sq_abs _
    calc 16 / (2025 * (k : ℝ) ^ 2)
        = 4 * 1 * ((2 / (45 * |(k : ℝ)|)) * (2 / (45 * |(k : ℝ)|))) := by
          have : |(k : ℝ)| ^ 2 = (k : ℝ) ^ 2 := hsq_abs
          field_simp; linarith
      _ ≤ 4 * ω * (|s1| * |s2|) := by nlinarith
      _ = 4 * ω * |s1| * |s2| := by ring
  rw [abs_div, abs_zpow (-1 : ℝ) (k + 1), abs_neg, abs_one, one_zpow,
    div_le_iff₀ (hdenom_pos.trans_le hdenom_ge)]
  calc (1 : ℝ) ≤ (130 * (k : ℝ) ^ 2) * (16 / (2025 * (k : ℝ) ^ 2)) := by
        have hk2_ne : (k : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Int.cast_ne_zero.mpr hk)
        field_simp
        norm_num
    _ ≤ (130 * (k : ℝ) ^ 2) * |4 * ω * s1 * s2| :=
        mul_le_mul_of_nonneg_left hdenom_ge (by positivity)

/-- Polynomial growth bound `|b_k| ≤ 130 k²` for `k ≠ 0`. -/
theorem abs_coeffB_le {k : ℤ} (hk : k ≠ 0) : |coeffB k| ≤ 130 * (k : ℝ) ^ 2 := by
  rw [coeffB_def]
  exact inv_four_mul_sin_prod_le one_le_omega.1 hk
    (abs_sin_pi_ratio_12_ge hk) (abs_sin_pi_ratio_13_ge hk)

/-- Polynomial growth bound `|c_k| ≤ 130 k²` for `k ≠ 0`. -/
theorem abs_coeffC_le {k : ℤ} (hk : k ≠ 0) : |coeffC k| ≤ 130 * (k : ℝ) ^ 2 := by
  rw [coeffC_def]
  exact inv_four_mul_sin_prod_le one_le_omega.2.1 hk
    (abs_sin_pi_ratio_21_ge hk) (abs_sin_pi_ratio_23_ge hk)

/-- Polynomial growth bound `|d_k| ≤ 130 k²` for `k ≠ 0`. -/
theorem abs_coeffD_le {k : ℤ} (hk : k ≠ 0) : |coeffD k| ≤ 130 * (k : ℝ) ^ 2 := by
  rw [coeffD_def]
  exact inv_four_mul_sin_prod_le one_le_omega.2.2.1 hk
    (abs_sin_pi_ratio_31_ge hk) (abs_sin_pi_ratio_32_ge hk)

/-- Non-vanishing of `b_k` for `k ≠ 0`. -/
theorem coeffB_ne_zero {k : ℤ} (hk : k ≠ 0) : coeffB k ≠ 0 := by
  rw [coeffB_def, ne_eq, div_eq_zero_iff]
  push Not
  refine ⟨zpow_ne_zero _ (by norm_num), ?_⟩
  have hk_pos : (0 : ℝ) < |(k : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk)
  have hpos : 0 < 2 / (45 * |(k : ℝ)|) := by positivity
  have hs1 : Real.sin (Real.pi * (k : ℝ) * (omega2 / omega1)) ≠ 0 := by
    intro h0; have := abs_sin_pi_ratio_12_ge hk; rw [h0, abs_zero] at this; linarith
  have hs2 : Real.sin (Real.pi * (k : ℝ) * (omega3 / omega1)) ≠ 0 := by
    intro h0; have := abs_sin_pi_ratio_13_ge hk; rw [h0, abs_zero] at this; linarith
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) omega_pos.1.ne') hs1) hs2

/-- Non-vanishing of `c_k` for `k ≠ 0`. -/
theorem coeffC_ne_zero {k : ℤ} (hk : k ≠ 0) : coeffC k ≠ 0 := by
  rw [coeffC_def, ne_eq, div_eq_zero_iff]
  push Not
  refine ⟨zpow_ne_zero _ (by norm_num), ?_⟩
  have hk_pos : (0 : ℝ) < |(k : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk)
  have hpos : 0 < 2 / (45 * |(k : ℝ)|) := by positivity
  have hs1 : Real.sin (Real.pi * (k : ℝ) * (omega1 / omega2)) ≠ 0 := by
    intro h0; have := abs_sin_pi_ratio_21_ge hk; rw [h0, abs_zero] at this; linarith
  have hs2 : Real.sin (Real.pi * (k : ℝ) * (omega3 / omega2)) ≠ 0 := by
    intro h0; have := abs_sin_pi_ratio_23_ge hk; rw [h0, abs_zero] at this; linarith
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) omega_pos.2.1.ne') hs1) hs2

/-- Non-vanishing of `d_k` for `k ≠ 0`. -/
theorem coeffD_ne_zero {k : ℤ} (hk : k ≠ 0) : coeffD k ≠ 0 := by
  rw [coeffD_def, ne_eq, div_eq_zero_iff]
  push Not
  refine ⟨zpow_ne_zero _ (by norm_num), ?_⟩
  have hk_pos : (0 : ℝ) < |(k : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk)
  have hpos : 0 < 2 / (45 * |(k : ℝ)|) := by positivity
  have hs1 : Real.sin (Real.pi * (k : ℝ) * (omega1 / omega3)) ≠ 0 := by
    intro h0; have := abs_sin_pi_ratio_31_ge hk; rw [h0, abs_zero] at this; linarith
  have hs2 : Real.sin (Real.pi * (k : ℝ) * (omega2 / omega3)) ≠ 0 := by
    intro h0; have := abs_sin_pi_ratio_32_ge hk; rw [h0, abs_zero] at this; linarith
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) omega_pos.2.2.1.ne') hs1) hs2

end Papers.arxiv_2608_09354

