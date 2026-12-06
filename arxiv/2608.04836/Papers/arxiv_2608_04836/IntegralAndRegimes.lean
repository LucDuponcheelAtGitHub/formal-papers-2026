module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Otten, Nam Nguyen, Thomas Watts,
   "Preservation of Positive-Definiteness by Bernstein Operators on the Circle",
   arXiv:2608.04836, https://arxiv.org/abs/2608.04836v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_04836.CoefficientFormula

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integral Representation and Two-Regime Nonnegativity of $\widehat{Q}_{n,m}(k)$

Formalizes Section 3 of Otten, Nguyen, and Watts (`arXiv:2608.04836v1`):

- `Papers.arxiv_2608_04836.rescaledCosineCoeff_QFun_eq_integral`: the integral representation
  $\widehat{Q}_{n,m}(k) = \frac{4n}{k\pi}\int_0^1 (1-u)^{n-1}\cosh(au)\sin(bu)\,du$ for
  $1 \le m \le n$, $k \ge 1$ with $k + m$ even, where $\theta = m\pi/(2n)$, $b = k\pi/2$, and
  $a = b\cot\theta$.
- `Papers.arxiv_2608_04836.rescaledCosineCoeff_QFun_nonneg_of_le`: nonnegativity
  $\widehat{Q}_{n,m}(k) \ge 0$ in the regime $k \ge m$ via coefficient monotonicity and Abel
  summation.
- `Papers.arxiv_2608_04836.rescaledCosineCoeff_QFun_nonneg_of_lt`: nonnegativity
  $\widehat{Q}_{n,m}(k) \ge 0$ in the regime $1 \le k < m$ via decreasing weight monotonicity and
  oscillating period-block decomposition.

## Source correspondence

* `main.tex` (`arXiv:2608.04836v1`):
  - `\label{prop:integral-representation}`, `\label{eq:integral-rep}`:
    `rescaledCosineCoeff_QFun_eq_integral`.
  - `\label{lem:k-ge-m}`: `rescaledCosineCoeff_QFun_nonneg_of_le`.
  - `\label{lem:m-gt-k}`: `rescaledCosineCoeff_QFun_nonneg_of_lt`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_04836

open scoped Real
open Complex MeasureTheory Set

/-! ### Abel summation and the regime $k \ge m$ -/

private lemma abel_summation_range (J : ℕ) (c s : ℕ → ℝ) :
    (∑ j ∈ Finset.range (J + 1), c j * s j) =
      c J * (∑ r ∈ Finset.range (J + 1), s r) +
        ∑ j ∈ Finset.range J, (c j - c (j + 1)) * (∑ r ∈ Finset.range (j + 1), s r) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (fun j ↦ (c j - c (j + 1)) * _),
      Finset.sum_range_succ (fun r ↦ s r) (J + 1)]
    ring

private lemma sin_mul_sum_odd_sin (θ : ℝ) (j : ℕ) :
    Real.sin θ * (∑ r ∈ Finset.range (j + 1), Real.sin (((2 * r + 1 : ℕ) : ℝ) * θ)) =
      (Real.sin (((j + 1 : ℕ) : ℝ) * θ)) ^ 2 := by
  induction j with
  | zero =>
    simp only [Finset.range_one, Finset.sum_singleton, Nat.mul_zero, zero_add, Nat.cast_one,
      one_mul, sq]
  | succ j ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have htrig : Real.sin θ * Real.sin (((2 * (j + 1) + 1 : ℕ) : ℝ) * θ) =
        (Real.sin (((j + 2 : ℕ) : ℝ) * θ)) ^ 2 - (Real.sin (((j + 1 : ℕ) : ℝ) * θ)) ^ 2 := by
      have hc1 : Real.cos (((2 * (j + 1) : ℕ) : ℝ) * θ) =
          1 - 2 * (Real.sin (((j + 1 : ℕ) : ℝ) * θ)) ^ 2 := by
        have h2 : (((2 * (j + 1) : ℕ) : ℝ) * θ) = 2 * (((j + 1 : ℕ) : ℝ) * θ) := by
          push_cast; ring
        rw [h2, Real.cos_two_mul']
        linarith [Real.sin_sq_add_cos_sq (((j + 1 : ℕ) : ℝ) * θ)]
      have hc2 : Real.cos (((2 * (j + 2) : ℕ) : ℝ) * θ) =
          1 - 2 * (Real.sin (((j + 2 : ℕ) : ℝ) * θ)) ^ 2 := by
        have h2 : (((2 * (j + 2) : ℕ) : ℝ) * θ) = 2 * (((j + 2 : ℕ) : ℝ) * θ) := by
          push_cast; ring
        rw [h2, Real.cos_two_mul']
        linarith [Real.sin_sq_add_cos_sq (((j + 2 : ℕ) : ℝ) * θ)]
      have hdiff : Real.cos (((2 * (j + 1) : ℕ) : ℝ) * θ) -
          Real.cos (((2 * (j + 2) : ℕ) : ℝ) * θ) =
          2 * Real.sin θ * Real.sin (((2 * (j + 1) + 1 : ℕ) : ℝ) * θ) := by
        have h1 : (((2 * (j + 1) : ℕ) : ℝ) * θ) =
            (((2 * (j + 1) + 1 : ℕ) : ℝ) * θ) - θ := by push_cast; ring
        have h2 : (((2 * (j + 2) : ℕ) : ℝ) * θ) =
            (((2 * (j + 1) + 1 : ℕ) : ℝ) * θ) + θ := by push_cast; ring
        rw [h1, h2, Real.cos_sub, Real.cos_add]
        ring
      linarith
    have hcast : (((j + 1 + 1 : ℕ) : ℝ) * θ) = (((j + 2 : ℕ) : ℝ) * θ) := by
      push_cast; ring
    rw [hcast]
    linarith

private lemma sum_odd_sin_nonneg {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2) (j : ℕ) :
    0 ≤ ∑ r ∈ Finset.range (j + 1), Real.sin (((2 * r + 1 : ℕ) : ℝ) * θ) := by
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
  have hprod : Real.sin θ * (∑ r ∈ Finset.range (j + 1), Real.sin (((2 * r + 1 : ℕ) : ℝ) * θ)) =
      (Real.sin (((j + 1 : ℕ) : ℝ) * θ)) ^ 2 := sin_mul_sum_odd_sin θ j
  have hsq_nonneg : 0 ≤ Real.sin θ *
      (∑ r ∈ Finset.range (j + 1), Real.sin (((2 * r + 1 : ℕ) : ℝ) * θ)) := by
    rw [hprod]; positivity
  exact nonneg_of_mul_nonneg_right hsq_nonneg hsin_pos

/-- **Regime $k \ge m$**:
for $n \ge 1$, $1 \le m \le n$, and $k \ge m$ with $k + m$ even, $\widehat{Q}_{n,m}(k) \ge 0$. -/
theorem rescaledCosineCoeff_QFun_nonneg_of_le {n : ℕ} (hn : 1 ≤ n) {m k : ℕ}
    (hm1 : 1 ≤ m) (hmn : m ≤ n) (hmk : m ≤ k) (heven : Even ((k : ℤ) + (m : ℤ))) :
    0 ≤ rescaledCosineCoeff (QFun n m) k := by
  have hk1 : 1 ≤ k := le_trans hm1 hmk
  rw [rescaledCosineCoeff_QFun_eq_sum hn (m : ℤ) hk1 heven]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  set θ : ℝ := ((m : ℤ) : ℝ) * Real.pi / (2 * (n : ℝ))
  have hθ_eq : θ = (m : ℝ) * Real.pi / (2 * (n : ℝ)) := by dsimp only [θ]; push_cast; rfl
  have hθ_pos : 0 < θ := by rw [hθ_eq]; positivity
  have hθ_le : θ ≤ Real.pi / 2 := by
    rw [hθ_eq]
    have hm_le : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
    calc (m : ℝ) * Real.pi / (2 * (n : ℝ))
        ≤ (n : ℝ) * Real.pi / (2 * (n : ℝ)) := by gcongr
      _ = Real.pi / 2 := by field_simp [hn_pos.ne']
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith)
  set J : ℕ := (n + 1) / 2 - 1
  have hJ_succ : J + 1 = (n + 1) / 2 := by omega
  let c : ℕ → ℝ := fun r ↦
    (2 * Real.sin θ) ^ (2 * r + 1) /
      (((n - (2 * r + 1)).factorial : ℝ) * ((k : ℝ) * Real.pi) ^ (2 * r + 2))
  let s : ℕ → ℝ := fun r ↦ Real.sin (((2 * r + 1 : ℕ) : ℝ) * θ)
  have hc_nonneg : ∀ r : ℕ, 0 ≤ c r := by
    intro r
    dsimp only [c]
    positivity
  have hsum_rew :
      (∑ r ∈ Finset.range ((n + 1) / 2),
        ((2 * Real.sin θ) ^ (2 * r + 1) * Real.sin (((2 * r + 1 : ℕ) : ℝ) * θ)) /
          (((n - (2 * r + 1)).factorial : ℝ) * ((k : ℝ) * Real.pi) ^ (2 * r + 2))) =
      ∑ r ∈ Finset.range (J + 1), c r * s r := by
    rw [hJ_succ]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    dsimp only [c, s]
    ring
  rw [hsum_rew, abel_summation_range]
  have hc_anti : ∀ r ∈ Finset.range J, c (r + 1) ≤ c r := by
    intro r hr
    rw [Finset.mem_range] at hr
    have h2r3_le : 2 * r + 3 ≤ n := by omega
    have hsin_le_θ : Real.sin θ ≤ θ := Real.sin_le hθ_pos.le
    have h2sin_le : 2 * Real.sin θ ≤ (k : ℝ) * Real.pi / (n : ℝ) := by
      have hm_le_k : (m : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hmk
      calc 2 * Real.sin θ ≤ 2 * θ := by linarith
        _ = (m : ℝ) * Real.pi / (n : ℝ) := by rw [hθ_eq]; field_simp [hn_pos.ne']
        _ ≤ (k : ℝ) * Real.pi / (n : ℝ) := by gcongr
    have hratio_sq : (2 * Real.sin θ) ^ 2 ≤ ((k : ℝ) * Real.pi) ^ 2 / (n : ℝ) ^ 2 := by
      calc (2 * Real.sin θ) ^ 2 ≤ ((k : ℝ) * Real.pi / (n : ℝ)) ^ 2 := by gcongr
        _ = ((k : ℝ) * Real.pi) ^ 2 / (n : ℝ) ^ 2 := by ring
    have hfac_eq : ((n - (2 * r + 1)).factorial : ℝ) =
        ((n - (2 * r + 1) : ℕ) : ℝ) * ((n - (2 * r + 2) : ℕ) : ℝ) *
          ((n - (2 * r + 3)).factorial : ℝ) := by
      have h1 : n - (2 * r + 1) = (n - (2 * r + 2)) + 1 := by omega
      have h2 : n - (2 * r + 2) = (n - (2 * r + 3)) + 1 := by omega
      rw [h1, Nat.factorial_succ, h2, Nat.factorial_succ]
      push_cast
      ring
    have hprod_le : ((n - (2 * r + 1) : ℕ) : ℝ) * ((n - (2 * r + 2) : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
      have ha : ((n - (2 * r + 1) : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
      have hb : ((n - (2 * r + 2) : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
      nlinarith [show (0 : ℝ) ≤ ((n - (2 * r + 1) : ℕ) : ℝ) by positivity,
        show (0 : ℝ) ≤ ((n - (2 * r + 2) : ℕ) : ℝ) by positivity]
    dsimp only [c]
    have hpow_num : (2 * Real.sin θ) ^ (2 * (r + 1) + 1) =
        (2 * Real.sin θ) ^ (2 * r + 1) * (2 * Real.sin θ) ^ 2 := by
      rw [show 2 * (r + 1) + 1 = (2 * r + 1) + 2 by omega, pow_add]
    have hpow_den : ((k : ℝ) * Real.pi) ^ (2 * (r + 1) + 2) =
        ((k : ℝ) * Real.pi) ^ (2 * r + 2) * ((k : ℝ) * Real.pi) ^ 2 := by
      rw [show 2 * (r + 1) + 2 = (2 * r + 2) + 2 by omega, pow_add]
    rw [hpow_num, hpow_den]
    conv_rhs => rw [hfac_eq]
    have ha : (0 : ℝ) < ((n - (2 * r + 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hb : (0 : ℝ) < ((n - (2 * r + 2) : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hden1 : 0 < ((n - (2 * (r + 1) + 1)).factorial : ℝ) *
        (((k : ℝ) * Real.pi) ^ (2 * r + 2) * ((k : ℝ) * Real.pi) ^ 2) := by
      have : (0 : ℝ) < ((n - (2 * (r + 1) + 1)).factorial : ℝ) :=
        Nat.cast_pos.mpr (Nat.factorial_pos _)
      positivity
    have hden2 : 0 < ((n - (2 * r + 1) : ℕ) : ℝ) * ((n - (2 * r + 2) : ℕ) : ℝ) *
        ((n - (2 * r + 3)).factorial : ℝ) * ((k : ℝ) * Real.pi) ^ (2 * r + 2) := by positivity
    rw [div_le_div_iff₀ hden1 hden2]
    have hidx : n - (2 * (r + 1) + 1) = n - (2 * r + 3) := by omega
    rw [hidx]
    calc (2 * Real.sin θ) ^ (2 * r + 1) * (2 * Real.sin θ) ^ 2 *
          (((n - (2 * r + 1) : ℕ) : ℝ) * ((n - (2 * r + 2) : ℕ) : ℝ) *
            ((n - (2 * r + 3)).factorial : ℝ) * ((k : ℝ) * Real.pi) ^ (2 * r + 2))
        = (2 * Real.sin θ) ^ (2 * r + 1) * ((n - (2 * r + 3)).factorial : ℝ) *
            ((k : ℝ) * Real.pi) ^ (2 * r + 2) *
            ((2 * Real.sin θ) ^ 2 *
              (((n - (2 * r + 1) : ℕ) : ℝ) * ((n - (2 * r + 2) : ℕ) : ℝ))) := by ring
      _ ≤ (2 * Real.sin θ) ^ (2 * r + 1) * ((n - (2 * r + 3)).factorial : ℝ) *
            ((k : ℝ) * Real.pi) ^ (2 * r + 2) *
            ((((k : ℝ) * Real.pi) ^ 2 / (n : ℝ) ^ 2) * (n : ℝ) ^ 2) := by
          gcongr
      _ = (2 * Real.sin θ) ^ (2 * r + 1) *
            (((n - (2 * r + 3)).factorial : ℝ) *
              (((k : ℝ) * Real.pi) ^ (2 * r + 2) * ((k : ℝ) * Real.pi) ^ 2)) := by
          field_simp [hn_pos.ne']
  have hS_nonneg : ∀ j : ℕ, 0 ≤ ∑ r ∈ Finset.range (j + 1), s r :=
    fun j ↦ sum_odd_sin_nonneg hθ_pos hθ_le j
  have hterm1 : 0 ≤ c J * ∑ r ∈ Finset.range (J + 1), s r :=
    mul_nonneg (hc_nonneg J) (hS_nonneg J)
  have hterm2 : 0 ≤ ∑ j ∈ Finset.range J, (c j - c (j + 1)) * ∑ r ∈ Finset.range (j + 1), s r :=
    Finset.sum_nonneg fun j hj ↦ mul_nonneg (sub_nonneg.mpr (hc_anti j hj)) (hS_nonneg j)
  have hpref : 0 ≤ 4 * (n.factorial : ℝ) := by positivity
  exact mul_nonneg hpref (add_nonneg hterm1 hterm2)

/-! ### Integral representation for parity-compatible modes -/

private lemma exp_sub_taylor_sum_eq_integral (m : ℕ) (hm : 1 ≤ m) (w : ℂ) :
    Complex.exp w -
      ∑ s ∈ Finset.range m, w ^ s / (s.factorial : ℂ) =
      (w ^ m / ((m - 1).factorial : ℂ)) *
        ∫ u in (0 : ℝ)..1,
          ((1 - u : ℝ) : ℂ) ^ (m - 1) * Complex.exp ((u : ℂ) * w) := by
  have hftc : ∀ k : ℕ, 1 ≤ k →
      Complex.exp w -
        ∑ s ∈ Finset.range k, w ^ s / (s.factorial : ℂ) =
        (w ^ k / ((k - 1).factorial : ℂ)) *
          ∫ u in (0 : ℝ)..1,
            ((1 - u : ℝ) : ℂ) ^ (k - 1) * Complex.exp ((u : ℂ) * w) := by
    intro k hk
    let F : ℕ → ℝ → ℂ := fun r u ↦
      Complex.exp ((u : ℂ) * w) *
        ∑ s ∈ Finset.range r,
          (((1 - u : ℝ) : ℂ) ^ s * w ^ s) / (s.factorial : ℂ)
    have hderiv : ∀ r : ℕ, 1 ≤ r → ∀ u : ℝ,
        HasDerivAt (F r)
          (Complex.exp ((u : ℂ) * w) *
            ((((1 - u : ℝ) : ℂ) ^ (r - 1) * w ^ r) / ((r - 1).factorial : ℂ))) u := by
      intro r hr
      induction r, hr using Nat.le_induction with
      | base =>
        intro u
        have hF1 : F 1 = fun t : ℝ ↦ Complex.exp ((t : ℂ) * w) := by
          ext t
          simp [F]
        rw [hF1]
        have hu : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * w) (1 * w) u :=
          (Complex.ofRealCLM.hasDerivAt (x := u)).mul_const w
        convert hu.cexp using 1
        simp [mul_comm]
      | succ r hr ih =>
        intro u
        have hF_succ : F (r + 1) = fun t : ℝ ↦
            F r t +
              Complex.exp ((t : ℂ) * w) *
                ((((1 - t : ℝ) : ℂ) ^ r * w ^ r) / (r.factorial : ℂ)) := by
          ext t
          simp only [F, Finset.sum_range_succ, mul_add]
        rw [hF_succ]
        have h1C : HasDerivAt (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ)) (-1 : ℂ) u := by
          have hsub : HasDerivAt (fun t : ℝ ↦ (1 : ℂ) - (t : ℂ)) (0 - Complex.ofRealCLM 1) u :=
            (hasDerivAt_const u (1 : ℂ)).sub (Complex.ofRealCLM.hasDerivAt (x := u))
          convert hsub using 1
          · ext t; simp
          · simp
        have hpow : HasDerivAt (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) ^ r)
            ((r : ℂ) * ((1 - u : ℝ) : ℂ) ^ (r - 1) * (-1 : ℂ)) u :=
          h1C.pow r
        have hterm_deriv : HasDerivAt
            (fun t : ℝ ↦ (((1 - t : ℝ) : ℂ) ^ r * w ^ r) / (r.factorial : ℂ))
            ((((r : ℂ) * ((1 - u : ℝ) : ℂ) ^ (r - 1) * (-1 : ℂ)) * w ^ r) /
              (r.factorial : ℂ)) u :=
          (hpow.mul_const _).div_const _
        have hexp_deriv : HasDerivAt (fun t : ℝ ↦ Complex.exp ((t : ℂ) * w))
            (Complex.exp ((u : ℂ) * w) * w) u := by
          have hu : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * w) (1 * w) u :=
            (Complex.ofRealCLM.hasDerivAt (x := u)).mul_const w
          convert hu.cexp using 1
          ring
        have hprod := hexp_deriv.mul hterm_deriv
        convert (ih u).add hprod using 1
        simp only [Nat.add_sub_cancel]
        have hr_ne : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hfac_ne : ((r - 1).factorial : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hfac_r : (r.factorial : ℂ) = (r : ℂ) * ((r - 1).factorial : ℂ) := by
          have hsub : r = (r - 1) + 1 := by omega
          have hr_cast : ((r - 1 : ℕ) : ℂ) + 1 = (r : ℂ) := by
            exact_mod_cast (by omega : (r - 1) + 1 = r)
          conv_lhs => rw [hsub, Nat.factorial_succ]
          push_cast
          rw [hr_cast, mul_comm]
        rw [hfac_r, pow_succ]
        field_simp [hr_ne, hfac_ne]
        ring
    have hint_eq : ∫ u in (0 : ℝ)..1,
        Complex.exp ((u : ℂ) * w) *
          ((((1 - u : ℝ) : ℂ) ^ (k - 1) * w ^ k) / ((k - 1).factorial : ℂ)) =
        F k 1 - F k 0 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hderiv k hk u) ?_
      exact (by fun_prop : Continuous fun u : ℝ ↦
        Complex.exp ((u : ℂ) * w) *
          ((((1 - u : ℝ) : ℂ) ^ (k - 1) * w ^ k) / ((k - 1).factorial : ℂ))).intervalIntegrable 0 1
    have hF1 : F k 1 = Complex.exp w := by
      dsimp only [F]
      simp only [Complex.ofReal_one, one_mul, sub_self, Complex.ofReal_zero]
      have hsum1 : ∑ s ∈ Finset.range k,
          ((0 : ℂ) ^ s * w ^ s) / (s.factorial : ℂ) = 1 := by
        rw [Finset.sum_eq_single 0]
        · simp
        · intro s _ hs0
          simp [zero_pow hs0]
        · intro h0
          exact absurd (Finset.mem_range.mpr (by omega)) h0
      rw [hsum1, mul_one]
    have hF0 : F k 0 = ∑ s ∈ Finset.range k, w ^ s / (s.factorial : ℂ) := by
      dsimp only [F]
      simp
    have hpull : (∫ u in (0 : ℝ)..1,
        Complex.exp ((u : ℂ) * w) *
          ((((1 - u : ℝ) : ℂ) ^ (k - 1) * w ^ k) / ((k - 1).factorial : ℂ))) =
        (w ^ k / ((k - 1).factorial : ℂ)) *
          ∫ u in (0 : ℝ)..1,
            ((1 - u : ℝ) : ℂ) ^ (k - 1) * Complex.exp ((u : ℂ) * w) := by
      have hrew : ∀ u : ℝ,
          Complex.exp ((u : ℂ) * w) *
            ((((1 - u : ℝ) : ℂ) ^ (k - 1) * w ^ k) / ((k - 1).factorial : ℂ)) =
          (w ^ k / ((k - 1).factorial : ℂ)) *
            (((1 - u : ℝ) : ℂ) ^ (k - 1) * Complex.exp ((u : ℂ) * w)) := fun u ↦ by ring
      simp_rw [hrew]
      exact intervalIntegral.integral_const_mul _ _
    rw [← hpull, hint_eq, hF1, hF0]
  exact hftc m hm

private lemma parity_comb_exp_sub_taylor (n : ℕ) (hn : 1 ≤ n) (w : ℂ) :
    ((Complex.exp w + (-1 : ℂ) ^ (n + 1) * Complex.exp (-w)) / 2) -
      ∑ s ∈ Finset.range n,
        ((1 + (-1 : ℂ) ^ (n + 1 + s)) / 2) * (w ^ s / (s.factorial : ℂ)) =
      (w ^ n / ((n - 1).factorial : ℂ)) *
        ∫ u in (0 : ℝ)..1,
          ((1 - u : ℝ) : ℂ) ^ (n - 1) * Complex.sinh ((u : ℂ) * w) := by
  have hp := exp_sub_taylor_sum_eq_integral n hn w
  have hm := exp_sub_taylor_sum_eq_integral n hn (-w)
  have hcomb :
      ((Complex.exp w + (-1 : ℂ) ^ (n + 1) * Complex.exp (-w)) / 2) -
        ∑ s ∈ Finset.range n,
          ((1 + (-1 : ℂ) ^ (n + 1 + s)) / 2) * (w ^ s / (s.factorial : ℂ)) =
      ((Complex.exp w - ∑ s ∈ Finset.range n, w ^ s / (s.factorial : ℂ)) +
        (-1 : ℂ) ^ (n + 1) *
          (Complex.exp (-w) - ∑ s ∈ Finset.range n, (-w) ^ s / (s.factorial : ℂ))) / 2 := by
    have hsum_eq :
        (∑ s ∈ Finset.range n,
          ((1 + (-1 : ℂ) ^ (n + 1 + s)) / 2) * (w ^ s / (s.factorial : ℂ))) =
        (∑ s ∈ Finset.range n,
          (w ^ s / (s.factorial : ℂ) +
            (-1 : ℂ) ^ (n + 1) * ((-w) ^ s / (s.factorial : ℂ)))) / 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [neg_pow w s, pow_add]
      ring
    rw [hsum_eq, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [hcomb, hp, hm]
  have hint_comb :
      (∫ u in (0 : ℝ)..1, ((1 - u : ℝ) : ℂ) ^ (n - 1) * Complex.exp ((u : ℂ) * w)) -
        (∫ u in (0 : ℝ)..1, ((1 - u : ℝ) : ℂ) ^ (n - 1) * Complex.exp ((u : ℂ) * -w)) =
      2 * ∫ u in (0 : ℝ)..1, ((1 - u : ℝ) : ℂ) ^ (n - 1) * Complex.sinh ((u : ℂ) * w) := by
    have h1 : IntervalIntegrable
        (fun u : ℝ ↦ ((1 - u : ℝ) : ℂ) ^ (n - 1) * Complex.exp ((u : ℂ) * w)) volume 0 1 :=
      (by fun_prop : Continuous fun u : ℝ ↦
        ((1 - u : ℝ) : ℂ) ^ (n - 1) * Complex.exp ((u : ℂ) * w)).intervalIntegrable 0 1
    have h2 : IntervalIntegrable
        (fun u : ℝ ↦ ((1 - u : ℝ) : ℂ) ^ (n - 1) * Complex.exp ((u : ℂ) * -w)) volume 0 1 :=
      (by fun_prop : Continuous fun u : ℝ ↦
        ((1 - u : ℝ) : ℂ) ^ (n - 1) * Complex.exp ((u : ℂ) * -w)).intervalIntegrable 0 1
    rw [← intervalIntegral.integral_sub h1 h2, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    change ((1 - u : ℝ) : ℂ) ^ (n - 1) * Complex.exp ((u : ℂ) * w) -
        ((1 - u : ℝ) : ℂ) ^ (n - 1) * Complex.exp ((u : ℂ) * -w) =
      2 * (((1 - u : ℝ) : ℂ) ^ (n - 1) *
        ((Complex.exp ((u : ℂ) * w) - Complex.exp (-((u : ℂ) * w))) / 2))
    rw [mul_neg]
    ring
  have hneg_sign : (-1 : ℂ) ^ (n + 1) * ((-w) ^ n / ((n - 1).factorial : ℂ)) =
      -(w ^ n / ((n - 1).factorial : ℂ)) := by
    rw [neg_pow w n, pow_succ (-1 : ℂ) n]
    have hsq : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
      rw [← pow_add]
      exact Even.neg_one_pow ⟨n, rfl⟩
    calc (-1 : ℂ) ^ n * -1 * ((-1 : ℂ) ^ n * w ^ n / ((n - 1).factorial : ℂ))
        = -(((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) * (w ^ n / ((n - 1).factorial : ℂ))) := by ring
      _ = -(w ^ n / ((n - 1).factorial : ℂ)) := by rw [hsq, one_mul]
  rw [← mul_assoc, hneg_sign]
  calc ((w ^ n / ((n - 1).factorial : ℂ)) *
          (∫ u in (0 : ℝ)..1, ((1 - u : ℝ) : ℂ) ^ (n - 1) * Complex.exp ((u : ℂ) * w)) +
        -(w ^ n / ((n - 1).factorial : ℂ)) *
          (∫ u in (0 : ℝ)..1, ((1 - u : ℝ) : ℂ) ^ (n - 1) * Complex.exp ((u : ℂ) * -w))) / 2
      = ((w ^ n / ((n - 1).factorial : ℂ)) *
          ((∫ u in (0 : ℝ)..1, ((1 - u : ℝ) : ℂ) ^ (n - 1) * Complex.exp ((u : ℂ) * w)) -
            (∫ u in (0 : ℝ)..1,
              ((1 - u : ℝ) : ℂ) ^ (n - 1) * Complex.exp ((u : ℂ) * -w)))) / 2 := by
        ring
    _ = (w ^ n / ((n - 1).factorial : ℂ)) *
          ∫ u in (0 : ℝ)..1, ((1 - u : ℝ) : ℂ) ^ (n - 1) * Complex.sinh ((u : ℂ) * w) := by
        rw [hint_comb]
        ring

/-- **Integral representation for parity-compatible modes**: for $n \ge 1$, $1 \le m \le n$, and
$k \ge 1$ with $k + m$ even,
setting $\theta := m\pi/(2n)$, $b := k\pi/2$, and $a := b\cot\theta$,
$\widehat{Q}_{n,m}(k) = \frac{4n}{k\pi} \int_0^1 (1-u)^{n-1} \cosh(au) \sin(bu)\,du$. -/
theorem rescaledCosineCoeff_QFun_eq_integral {n : ℕ} (hn : 1 ≤ n) {m k : ℕ}
    (hm1 : 1 ≤ m) (hmn : m ≤ n) (hk1 : 1 ≤ k) (heven : Even ((k : ℤ) + (m : ℤ))) :
    let θ : ℝ := (m : ℝ) * Real.pi / (2 * (n : ℝ))
    let b : ℝ := (k : ℝ) * Real.pi / 2
    let a : ℝ := b * Real.cot θ
    rescaledCosineCoeff (QFun n m) k =
      (4 * (n : ℝ) / ((k : ℝ) * Real.pi)) *
        ∫ u in (0 : ℝ)..1, (1 - u) ^ (n - 1) * Real.cosh (a * u) * Real.sin (b * u) := by
  intro θ b a
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hθ_pos : 0 < θ := by dsimp only [θ]; positivity
  have hθ_le : θ ≤ Real.pi / 2 := by
    dsimp only [θ]
    have hm_le : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
    calc (m : ℝ) * Real.pi / (2 * (n : ℝ))
        ≤ (n : ℝ) * Real.pi / (2 * (n : ℝ)) := by gcongr
      _ = Real.pi / 2 := by field_simp [hn_pos.ne']
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith)
  have hkpi_ne : ((k : ℝ) * Real.pi) ≠ 0 := by positivity
  let z : ℂ := (((2 * Real.sin θ) / ((k : ℝ) * Real.pi) : ℝ) : ℂ) *
    Complex.exp ((θ : ℂ) * Complex.I)
  let w : ℂ := (a : ℂ) - (b : ℂ) * Complex.I
  have hzw : z * w = 1 := by
    have hw_polar : w =
        ((((k : ℝ) * Real.pi) / (2 * Real.sin θ) : ℝ) : ℂ) *
          Complex.exp (-((θ : ℂ) * Complex.I)) := by
      dsimp only [w, a, b]
      have hneg_arg : -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [Real.cot_eq_cos_div_sin, hneg_arg, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
      apply Complex.ext <;>
        simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
          Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_one, mul_zero, sub_zero, zero_add, add_zero]
      · field_simp [hsin_pos.ne']; ring
      · field_simp [hsin_pos.ne']; ring
    rw [hw_polar]
    dsimp only [z]
    have hexp1 : Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-((θ : ℂ) * Complex.I)) = 1 := by
      rw [← Complex.exp_add]; simp
    calc (((2 * Real.sin θ) / ((k : ℝ) * Real.pi) : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) *
          (((((k : ℝ) * Real.pi) / (2 * Real.sin θ) : ℝ) : ℂ) *
            Complex.exp (-((θ : ℂ) * Complex.I)))
        = ((((2 * Real.sin θ) / ((k : ℝ) * Real.pi)) *
            (((k : ℝ) * Real.pi) / (2 * Real.sin θ)) : ℝ) : ℂ) *
            (Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-((θ : ℂ) * Complex.I))) := by
          push_cast; ring
      _ = 1 := by
          rw [hexp1, mul_one]
          have h1 : ((2 * Real.sin θ) / ((k : ℝ) * Real.pi)) *
              (((k : ℝ) * Real.pi) / (2 * Real.sin θ)) = 1 := by
            field_simp [hsin_pos.ne', hkpi_ne]
          rw [h1, Complex.ofReal_one]
  let R : ℂ := ∑ r ∈ Finset.range ((n + 1) / 2),
    z ^ (2 * r + 1) / ((n - (2 * r + 1)).factorial : ℂ)
  have hQ_eq_R : rescaledCosineCoeff (QFun n m) k =
      (4 * (n.factorial : ℝ) / ((k : ℝ) * Real.pi)) * R.im := by
    rw [rescaledCosineCoeff_QFun_eq_sum hn (m : ℤ) hk1 heven]
    dsimp only [R]
    rw [Complex.im_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hz_pow : (z ^ (2 * r + 1) / ((n - (2 * r + 1)).factorial : ℂ)).im =
        ((2 * Real.sin θ) ^ (2 * r + 1) /
          (((n - (2 * r + 1)).factorial : ℝ) * ((k : ℝ) * Real.pi) ^ (2 * r + 1))) *
          Real.sin (((2 * r + 1 : ℕ) : ℝ) * θ) := by
      dsimp only [z]
      rw [mul_pow, ← Complex.exp_nat_mul]
      have harg : ((2 * r + 1 : ℕ) : ℂ) * ((θ : ℂ) * Complex.I) =
          ((((2 * r + 1 : ℕ) : ℝ) * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.exp_ofReal_mul_I]
      have hcast :
          ((((2 * Real.sin θ) / ((k : ℝ) * Real.pi) : ℝ) : ℂ) ^ (2 * r + 1) *
            ((Real.cos (((2 * r + 1 : ℕ) : ℝ) * θ) : ℂ) +
              (Real.sin (((2 * r + 1 : ℕ) : ℝ) * θ) : ℂ) * Complex.I)) /
            ((n - (2 * r + 1)).factorial : ℂ) =
          (((2 * Real.sin θ) ^ (2 * r + 1) /
              (((n - (2 * r + 1)).factorial : ℝ) * ((k : ℝ) * Real.pi) ^ (2 * r + 1)) : ℝ) : ℂ) *
            ((Real.cos (((2 * r + 1 : ℕ) : ℝ) * θ) : ℂ) +
              (Real.sin (((2 * r + 1 : ℕ) : ℝ) * θ) : ℂ) * Complex.I) := by
        push_cast
        rw [div_pow]
        ring
      rw [hcast, Complex.im_ofReal_mul]
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_one, mul_zero, zero_add, add_zero]
    have hθ_cast : ((m : ℤ) : ℝ) * Real.pi / (2 * (n : ℝ)) = θ := by
      dsimp only [θ]; push_cast; rfl
    rw [hθ_cast, hz_pow]
    have hpow_succ : ((k : ℝ) * Real.pi) ^ (2 * r + 2) =
        ((k : ℝ) * Real.pi) * ((k : ℝ) * Real.pi) ^ (2 * r + 1) := by
      rw [show 2 * r + 2 = (2 * r + 1) + 1 by omega, pow_succ']
    rw [hpow_succ]
    field_simp [hkpi_ne]
  let G : ℂ := (Complex.exp w + (-1 : ℂ) ^ (n + 1) * Complex.exp (-w)) / 2
  let H : ℂ := ∑ s ∈ Finset.range n,
    ((1 + (-1 : ℂ) ^ (n + 1 + s)) / 2) * (w ^ s / (s.factorial : ℂ))
  have hR_eq_znH : R = z ^ n * H := by
    dsimp only [R, H]
    rw [Finset.mul_sum]
    have hsplit_zero :
        (∑ s ∈ Finset.range n,
          z ^ n * (((1 + (-1 : ℂ) ^ (n + 1 + s)) / 2) * (w ^ s / (s.factorial : ℂ)))) =
        ∑ s ∈ (Finset.range n).filter (fun s ↦ Odd (n + s)),
          z ^ n * (w ^ s / (s.factorial : ℂ)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases hodd : Odd (n + s)
      · simp only [hodd, ↓reduceIte]
        have hexp_even : Even (n + 1 + s) := by
          rcases hodd with ⟨q, hq⟩
          exact ⟨q + 1, by omega⟩
        rw [hexp_even.neg_one_pow]
        ring
      · simp only [hodd, ↓reduceIte]
        have hexp_odd : Odd (n + 1 + s) := by
          have hev : Even (n + s) := Nat.not_odd_iff_even.mp hodd
          rcases hev with ⟨q, hq⟩
          exact ⟨q, by omega⟩
        rw [hexp_odd.neg_one_pow]
        ring
    rw [hsplit_zero]
    refine Finset.sum_bij (fun r _ ↦ n - (2 * r + 1)) ?_ ?_ ?_ ?_
    · intro r hr
      rw [Finset.mem_range] at hr
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ⟨n - r - 1, by omega⟩⟩
    · intro r₁ hr₁ r₂ hr₂ h
      rw [Finset.mem_range] at hr₁ hr₂
      omega
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_range] at hs
      rcases hs.2 with ⟨q, hq⟩
      refine ⟨(n - s - 1) / 2, Finset.mem_range.mpr (by omega), by omega⟩
    · intro r hr
      rw [Finset.mem_range] at hr
      have h2r_le : 2 * r + 1 ≤ n := by omega
      have hpow_zn : z ^ n * w ^ (n - (2 * r + 1)) = z ^ (2 * r + 1) := by
        calc z ^ n * w ^ (n - (2 * r + 1))
            = (z ^ (2 * r + 1) * z ^ (n - (2 * r + 1))) * w ^ (n - (2 * r + 1)) := by
              rw [← pow_add, Nat.add_sub_of_le h2r_le]
          _ = z ^ (2 * r + 1) * (z * w) ^ (n - (2 * r + 1)) := by
              rw [mul_assoc, ← mul_pow]
          _ = z ^ (2 * r + 1) := by rw [hzw, one_pow, mul_one]
      calc z ^ (2 * r + 1) / ((n - (2 * r + 1)).factorial : ℂ)
          = (z ^ n * w ^ (n - (2 * r + 1))) / ((n - (2 * r + 1)).factorial : ℂ) := by rw [hpow_zn]
        _ = z ^ n * (w ^ (n - (2 * r + 1)) / ((n - (2 * r + 1)).factorial : ℂ)) := by ring
  have hzn_zw : z ^ n * w ^ n = 1 := by rw [← mul_pow, hzw, one_pow]
  have hR_taylor : R = z ^ n * G -
      (1 / ((n - 1).factorial : ℂ)) *
        ∫ u in (0 : ℝ)..1,
          ((1 - u : ℝ) : ℂ) ^ (n - 1) * Complex.sinh ((u : ℂ) * w) := by
    have ht := parity_comb_exp_sub_taylor n hn w
    have hG_sub : H = G - (w ^ n / ((n - 1).factorial : ℂ)) *
        ∫ u in (0 : ℝ)..1,
          ((1 - u : ℝ) : ℂ) ^ (n - 1) * Complex.sinh ((u : ℂ) * w) := by
      dsimp only [G, H] at ht ⊢
      linear_combination -ht
    rw [hR_eq_znH, hG_sub, mul_sub]
    congr 1
    calc z ^ n * ((w ^ n / ((n - 1).factorial : ℂ)) *
          ∫ u in (0 : ℝ)..1, ((1 - u : ℝ) : ℂ) ^ (n - 1) * Complex.sinh ((u : ℂ) * w))
        = (z ^ n * w ^ n) * (1 / ((n - 1).factorial : ℂ)) *
            ∫ u in (0 : ℝ)..1, ((1 - u : ℝ) : ℂ) ^ (n - 1) * Complex.sinh ((u : ℂ) * w) := by
          ring
      _ = (1 / ((n - 1).factorial : ℂ)) *
            ∫ u in (0 : ℝ)..1, ((1 - u : ℝ) : ℂ) ^ (n - 1) * Complex.sinh ((u : ℂ) * w) := by
          rw [hzn_zw, one_mul]
  have hznG_im : (z ^ n * G).im = 0 := by
    have hcos_s : ∀ s : ℕ, Complex.cos ((s : ℂ) * (Real.pi / 2)) +
        Complex.sin ((s : ℂ) * (Real.pi / 2)) * Complex.I = Complex.I ^ s := by
      intro s
      induction s with
      | zero => simp
      | succ s ih =>
        rw [Nat.cast_succ, add_mul, one_mul, Complex.cos_add, Complex.sin_add,
          Complex.cos_pi_div_two, Complex.sin_pi_div_two, pow_succ']
        calc Complex.cos ((s : ℂ) * (Real.pi / 2)) * 0 -
              Complex.sin ((s : ℂ) * (Real.pi / 2)) * 1 +
              (Complex.sin ((s : ℂ) * (Real.pi / 2)) * 0 +
                Complex.cos ((s : ℂ) * (Real.pi / 2)) * 1) * Complex.I
            = Complex.I * (Complex.cos ((s : ℂ) * (Real.pi / 2)) +
                Complex.sin ((s : ℂ) * (Real.pi / 2)) * Complex.I) := by
              rw [mul_add, mul_left_comm Complex.I _ Complex.I, Complex.I_mul_I]
              ring
          _ = Complex.I * Complex.I ^ s := by rw [ih]
    have hzn_polar : z ^ n =
        ((((2 * Real.sin θ) / ((k : ℝ) * Real.pi)) ^ n : ℝ) : ℂ) * Complex.I ^ m := by
      dsimp only [z]
      rw [mul_pow, ← Complex.exp_nat_mul]
      have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have harg : (n : ℂ) * ((θ : ℂ) * Complex.I) =
          ((m : ℂ) * (Real.pi / 2)) * Complex.I := by
        dsimp only [θ]
        push_cast
        field_simp [hnC]
      rw [harg, Complex.exp_mul_I, hcos_s m]
      push_cast
      rfl
    have hG_split : G =
        ((((Real.exp a + (-1 : ℝ) ^ (n + 1) * Real.exp (-a)) / 2) * Real.cos b : ℝ) : ℂ) -
          ((((Real.exp a - (-1 : ℝ) ^ (n + 1) * Real.exp (-a)) / 2) * Real.sin b : ℝ) : ℂ) *
            Complex.I := by
      dsimp only [G, w]
      have hexp_p : Complex.exp ((a : ℂ) - (b : ℂ) * Complex.I) =
          (Real.exp a : ℂ) * ((Real.cos b : ℂ) - (Real.sin b : ℂ) * Complex.I) := by
        have harg : (a : ℂ) - (b : ℂ) * Complex.I = (a : ℂ) + ((-b : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [harg, Complex.exp_add, ← Complex.ofReal_exp,
          Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
        push_cast
        ring
      have hexp_m : Complex.exp (-((a : ℂ) - (b : ℂ) * Complex.I)) =
          (Real.exp (-a) : ℂ) * ((Real.cos b : ℂ) + (Real.sin b : ℂ) * Complex.I) := by
        have harg : -((a : ℂ) - (b : ℂ) * Complex.I) = ((-a : ℝ) : ℂ) + (b : ℂ) * Complex.I := by
          push_cast; ring
        rw [harg, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_ofReal_mul_I]
      rw [hexp_p, hexp_m]
      push_cast
      ring
    rw [hzn_polar, mul_assoc, Complex.im_ofReal_mul, mul_eq_zero]
    right
    rw [hG_split]
    by_cases hkeven : Even k
    · have hmeven : Even m := by
        rcases heven with ⟨q, hq⟩
        rcases hkeven with ⟨qk, hqk⟩
        exact ⟨(q - (qk : ℤ)).toNat, by omega⟩
      have hsinb : Real.sin b = 0 := by
        rcases hkeven with ⟨qk, rfl⟩
        have hb_eq : b = (qk : ℕ) * Real.pi := by dsimp only [b]; push_cast; ring
        rw [hb_eq, Real.sin_nat_mul_pi]
      rcases hmeven with ⟨qm, rfl⟩
      have hIp : Complex.I ^ (qm + qm) = ((((-1 : ℝ) ^ qm : ℝ)) : ℂ) := by
        rw [← two_mul, pow_mul, Complex.I_sq, ← Complex.ofReal_one, ← Complex.ofReal_neg,
          ← Complex.ofReal_pow]
      rw [hIp, hsinb, mul_zero, Complex.ofReal_zero, zero_mul, sub_zero, ← Complex.ofReal_mul,
        Complex.ofReal_im]
    · have hkodd : Odd k := Nat.not_even_iff_odd.mp hkeven
      have hmodd : Odd m := by
        rcases heven with ⟨q, hq⟩
        rcases hkodd with ⟨qk, hqk⟩
        exact ⟨(q - (qk : ℤ) - 1).toNat, by omega⟩
      have hcosb : Real.cos b = 0 := by
        rcases hkodd with ⟨qk, rfl⟩
        have hb_eq : b = (qk : ℕ) * Real.pi + Real.pi / 2 := by dsimp only [b]; push_cast; ring
        rw [hb_eq, Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero]
      rcases hmodd with ⟨qm, rfl⟩
      have hIp : Complex.I ^ (2 * qm + 1) = ((((-1 : ℝ) ^ qm : ℝ)) : ℂ) * Complex.I := by
        rw [pow_succ, pow_mul, Complex.I_sq, ← Complex.ofReal_one, ← Complex.ofReal_neg,
          ← Complex.ofReal_pow]
      rw [hIp, hcosb, mul_zero, Complex.ofReal_zero, zero_sub, mul_neg, mul_assoc,
        mul_left_comm Complex.I _ Complex.I, Complex.I_mul_I, mul_neg_one, mul_neg, neg_neg,
        ← Complex.ofReal_mul, Complex.ofReal_im]
  have hR_im : R.im =
      (1 / (((n - 1).factorial : ℝ))) *
        ∫ u in (0 : ℝ)..1, (1 - u) ^ (n - 1) * Real.cosh (a * u) * Real.sin (b * u) := by
    rw [hR_taylor, Complex.sub_im, hznG_im, zero_sub]
    have hcoeff_cast : (1 / ((n - 1).factorial : ℂ)) =
        (((1 / (((n - 1).factorial : ℝ)) : ℝ) : ℂ)) := by push_cast; rfl
    rw [hcoeff_cast, Complex.im_ofReal_mul]
    have hint_im : (∫ u in (0 : ℝ)..1,
        ((1 - u : ℝ) : ℂ) ^ (n - 1) * Complex.sinh ((u : ℂ) * w)).im =
        -(∫ u in (0 : ℝ)..1, (1 - u) ^ (n - 1) * Real.cosh (a * u) * Real.sin (b * u)) := by
      have hint_int : IntervalIntegrable
          (fun u : ℝ ↦ ((1 - u : ℝ) : ℂ) ^ (n - 1) * Complex.sinh ((u : ℂ) * w)) volume 0 1 :=
        (by fun_prop : Continuous fun u : ℝ ↦
          ((1 - u : ℝ) : ℂ) ^ (n - 1) * Complex.sinh ((u : ℂ) * w)).intervalIntegrable 0 1
      change Complex.imCLM (∫ u in (0 : ℝ)..1,
          ((1 - u : ℝ) : ℂ) ^ (n - 1) * Complex.sinh ((u : ℂ) * w)) =
        -(∫ u in (0 : ℝ)..1, (1 - u) ^ (n - 1) * Real.cosh (a * u) * Real.sin (b * u))
      rw [← Complex.imCLM.intervalIntegral_comp_comm hint_int]
      have hcongr : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
          Complex.imCLM (((1 - u : ℝ) : ℂ) ^ (n - 1) * Complex.sinh ((u : ℂ) * w)) =
          -((1 - u) ^ (n - 1) * Real.cosh (a * u) * Real.sin (b * u)) := by
        intro u _
        dsimp only [Complex.imCLM_apply]
        rw [← Complex.ofReal_pow, Complex.im_ofReal_mul]
        have hsinh_im : (Complex.sinh ((u : ℂ) * w)).im =
            -(Real.cosh (a * u) * Real.sin (b * u)) := by
          have huw : (u : ℂ) * w = ((a * u : ℝ) : ℂ) - ((b * u : ℝ) : ℂ) * Complex.I := by
            dsimp only [w]; push_cast; ring
          rw [huw, Complex.sinh_sub, Complex.sinh_mul_I, Complex.cosh_mul_I,
            ← Complex.ofReal_sinh, ← Complex.ofReal_cosh, ← Complex.ofReal_sin,
            ← Complex.ofReal_cos]
          simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, mul_one, mul_zero, zero_mul, add_zero]
          ring
        rw [hsinh_im]
        ring
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_neg]
    rw [hint_im]
    ring
  rw [hQ_eq_R, hR_im, ← mul_assoc]
  congr 1
  have hfac_n : (n.factorial : ℝ) = (n : ℝ) * (((n - 1).factorial : ℝ)) := by
    have hfac_nat : n.factorial = n * (n - 1).factorial := by
      have hsub : n = (n - 1) + 1 := by omega
      conv_lhs => rw [hsub, Nat.factorial_succ, ← hsub]
    exact_mod_cast hfac_nat
  have hfac_ne : (((n - 1).factorial : ℝ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hfac_n]
  field_simp [hkpi_ne, hfac_ne]

/-! ### Oscillating period-block bound and the regime $m > k$ -/

private lemma antitone_weight_nonneg {n : ℕ} (hn2 : 2 ≤ n) {a : ℝ} (ha0 : 0 ≤ a)
    (ha_le : a ≤ (n : ℝ) - 1) :
    AntitoneOn (fun u : ℝ ↦ (1 - u) ^ (n - 1) * Real.cosh (a * u)) (Set.Icc 0 1) := by
  have hderiv_pt : ∀ u : ℝ,
      HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (n - 1) * Real.cosh (a * t))
        (((n - 1 : ℕ) : ℝ) * (1 - u) ^ (n - 2) * (-1) * Real.cosh (a * u) +
          (1 - u) ^ (n - 1) * (Real.sinh (a * u) * a)) u := by
    intro u
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (n - 1))
        (((n - 1 : ℕ) : ℝ) * (1 - u) ^ (n - 2) * (-1)) u := by
      have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) u := (hasDerivAt_id u).const_sub 1
      exact hsub.pow (n - 1)
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.cosh (a * t)) (Real.sinh (a * u) * a) u := by
      have hmul : HasDerivAt (fun t : ℝ ↦ a * t) (a * 1) u := (hasDerivAt_id u).const_mul a
      have hcomp : HasDerivAt (fun t : ℝ ↦ Real.cosh (a * t)) (Real.sinh (a * u) * (a * 1)) u :=
        (Real.hasDerivAt_cosh (a * u)).comp u hmul
      simpa only [mul_one] using hcomp
    exact h1.mul h2
  refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    (fun u _ ↦ (hderiv_pt u).continuousAt.continuousWithinAt)
    (fun u _ ↦ (hderiv_pt u).differentiableAt.differentiableWithinAt)
    ?_
  intro u hu
  rw [interior_Icc] at hu
  rw [(hderiv_pt u).deriv]
  have hpow_split : (1 - u) ^ (n - 1) = (1 - u) ^ (n - 2) * (1 - u) := by
    have hsub : n - 1 = (n - 2) + 1 := by omega
    rw [hsub, pow_succ]
  have hcast_n1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  rw [hpow_split, hcast_n1]
  have hsinh_le : Real.sinh (a * u) ≤ Real.cosh (a * u) :=
    (Real.sinh_lt_cosh (a * u)).le
  have hsinh_nonneg : 0 ≤ Real.sinh (a * u) :=
    Real.sinh_nonneg_iff.mpr (mul_nonneg ha0 hu.1.le)
  have hcosh_pos : 0 < Real.cosh (a * u) := Real.cosh_pos _
  have h1u_nonneg : 0 ≤ 1 - u := by linarith [hu.2]
  have h1u_le1 : 1 - u ≤ 1 := by linarith [hu.1]
  have hpow_nonneg : 0 ≤ (1 - u) ^ (n - 2) := pow_nonneg h1u_nonneg _
  have hbracket :
      ((n : ℝ) - 1) * (1 - u) ^ (n - 2) * (-1) * Real.cosh (a * u) +
        (1 - u) ^ (n - 2) * (1 - u) * (Real.sinh (a * u) * a) =
      (1 - u) ^ (n - 2) *
        ((1 - u) * a * Real.sinh (a * u) - ((n : ℝ) - 1) * Real.cosh (a * u)) := by ring
  rw [hbracket]
  have hn1_nonneg : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn2
    linarith
  have hinner_le : (1 - u) * a * Real.sinh (a * u) ≤ ((n : ℝ) - 1) * Real.cosh (a * u) := by
    calc (1 - u) * a * Real.sinh (a * u)
        ≤ 1 * ((n : ℝ) - 1) * Real.cosh (a * u) := by
          gcongr
      _ = ((n : ℝ) - 1) * Real.cosh (a * u) := by ring
  exact mul_nonpos_of_nonneg_of_nonpos hpow_nonneg (sub_nonpos.mpr hinner_le)

private lemma integral_antitone_mul_sin_nonneg (k : ℕ) (hk : 1 ≤ k) :
    ∀ {W : ℝ → ℝ},
      AntitoneOn W (Set.Icc 0 ((k : ℝ) * Real.pi / 2)) →
      (∀ t ∈ Set.Icc 0 ((k : ℝ) * Real.pi / 2), 0 ≤ W t) →
      0 ≤ ∫ t in (0 : ℝ)..((k : ℝ) * Real.pi / 2), W t * Real.sin t := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro W hW_anti hW_nonneg
    have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
    rcases eq_or_lt_of_le hk with rfl | hk2
    · simp only [Nat.cast_one, one_mul] at hW_nonneg ⊢
      refine intervalIntegral.integral_nonneg (by positivity) fun t ht ↦ ?_
      exact mul_nonneg (hW_nonneg t ht)
        (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2]))
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk2) with rfl | hk3
    · have h2 : ((2 : ℕ) : ℝ) * Real.pi / 2 = Real.pi := by push_cast; ring
      rw [h2] at hW_nonneg ⊢
      refine intervalIntegral.integral_nonneg hpi_pos.le fun t ht ↦ ?_
      exact mul_nonneg (hW_nonneg t ht) (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2)
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk3) with rfl | hk4
    · have h3 : ((3 : ℕ) : ℝ) * Real.pi / 2 = 3 * Real.pi / 2 := by push_cast; ring
      rw [h3] at hW_anti hW_nonneg ⊢
      have hint_all : IntervalIntegrable (fun t : ℝ ↦ W t * Real.sin t)
          volume 0 (3 * Real.pi / 2) :=
        (Set.uIcc_of_le (a := (0 : ℝ)) (b := 3 * Real.pi / 2)
          (by positivity) ▸ hW_anti).intervalIntegrable.mul_continuousOn
          Real.continuous_sin.continuousOn
      have hint_0_half : IntervalIntegrable (fun t : ℝ ↦ W t * Real.sin t)
          volume 0 (Real.pi / 2) :=
        hint_all.mono_set (Set.uIcc_subset_uIcc_left
          (Set.mem_uIcc_of_le (by positivity) (by linarith)))
      have hint_half_end : IntervalIntegrable (fun t : ℝ ↦ W t * Real.sin t)
          volume (Real.pi / 2) (3 * Real.pi / 2) :=
        hint_all.mono_set (Set.uIcc_subset_uIcc_right
          (Set.mem_uIcc_of_le (by positivity) (by linarith)))
      rw [← intervalIntegral.integral_add_adjacent_intervals hint_0_half hint_half_end]
      have hfirst : 0 ≤ ∫ t in (0 : ℝ)..(Real.pi / 2), W t * Real.sin t := by
        refine intervalIntegral.integral_nonneg (by positivity) fun t ht ↦ ?_
        exact mul_nonneg (hW_nonneg t ⟨ht.1, by linarith [ht.2]⟩)
          (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2]))
      have hsecond : 0 ≤ ∫ t in (Real.pi / 2)..(3 * Real.pi / 2), W t * Real.sin t := by
        have hshift := intervalIntegral.integral_comp_add_right
          (fun t : ℝ ↦ W t * Real.sin t) (Real.pi / 2) (a := 0) (b := Real.pi)
        have hb_eq : Real.pi + Real.pi / 2 = 3 * Real.pi / 2 := by ring
        rw [zero_add, hb_eq] at hshift
        rw [← hshift]
        have hanti_s : AntitoneOn (fun t : ℝ ↦ W (t + Real.pi / 2)) (Set.Icc 0 Real.pi) := by
          intro t₁ ht₁ t₂ ht₂ hle
          exact hW_anti ⟨by linarith [ht₁.1], by linarith [ht₁.2]⟩
            ⟨by linarith [ht₂.1], by linarith [ht₂.2]⟩ (by linarith)
        have hint_cos : IntervalIntegrable (fun t : ℝ ↦ W (t + Real.pi / 2) * Real.cos t)
            volume 0 Real.pi :=
          (Set.uIcc_of_le hpi_pos.le ▸ hanti_s).intervalIntegrable.mul_continuousOn
            Real.continuous_cos.continuousOn
        have hcongr_cos : ∀ t ∈ Set.uIcc (0 : ℝ) Real.pi,
            W (t + Real.pi / 2) * Real.sin (t + Real.pi / 2) =
            W (t + Real.pi / 2) * Real.cos t := by
          intro t _
          rw [Real.sin_add_pi_div_two]
        rw [intervalIntegral.integral_congr hcongr_cos]
        have hint_c1 : IntervalIntegrable (fun t : ℝ ↦ W (t + Real.pi / 2) * Real.cos t)
            volume 0 (Real.pi / 2) :=
          hint_cos.mono_set (Set.uIcc_subset_uIcc_left
            (Set.mem_uIcc_of_le (by positivity) (by linarith)))
        have hint_c2 : IntervalIntegrable (fun t : ℝ ↦ W (t + Real.pi / 2) * Real.cos t)
            volume (Real.pi / 2) Real.pi :=
          hint_cos.mono_set (Set.uIcc_subset_uIcc_right
            (Set.mem_uIcc_of_le (by positivity) (by linarith)))
        rw [← intervalIntegral.integral_add_adjacent_intervals hint_c1 hint_c2]
        have hrefl := intervalIntegral.integral_comp_sub_left
          (fun t : ℝ ↦ W (t + Real.pi / 2) * Real.cos t) Real.pi
          (a := 0) (b := Real.pi / 2)
        have hsub_eq : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
        rw [sub_zero, hsub_eq] at hrefl
        rw [← hrefl]
        have hmono_r : MonotoneOn (fun t : ℝ ↦ W (Real.pi - t + Real.pi / 2))
            (Set.Icc 0 (Real.pi / 2)) := by
          intro t₁ ht₁ t₂ ht₂ hle
          exact hW_anti ⟨by linarith [ht₂.2], by linarith [ht₂.1]⟩
            ⟨by linarith [ht₁.2], by linarith [ht₁.1]⟩ (by linarith)
        have hint_c2' : IntervalIntegrable
            (fun t : ℝ ↦ W (Real.pi - t + Real.pi / 2) * Real.cos (Real.pi - t))
            volume 0 (Real.pi / 2) :=
          (Set.uIcc_of_le (a := (0 : ℝ)) (b := Real.pi / 2)
            (by positivity) ▸ hmono_r).intervalIntegrable.mul_continuousOn
            (Real.continuous_cos.comp (continuous_const.sub continuous_id)).continuousOn
        rw [← intervalIntegral.integral_add hint_c1 hint_c2']
        refine intervalIntegral.integral_nonneg (by positivity) fun t ht ↦ ?_
        rw [Real.cos_pi_sub]
        have hdiff : W (t + Real.pi / 2) * Real.cos t +
            W (Real.pi - t + Real.pi / 2) * -Real.cos t =
            (W (t + Real.pi / 2) - W (Real.pi - t + Real.pi / 2)) * Real.cos t := by ring
        rw [hdiff]
        exact mul_nonneg
          (sub_nonneg.mpr (hW_anti
            ⟨by linarith [ht.1], by linarith [ht.2]⟩
            ⟨by linarith [ht.2], by linarith [ht.1]⟩
            (by linarith [ht.2])))
          (Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1], ht.2⟩)
      exact add_nonneg hfirst hsecond
    · have hk4_ge : 4 ≤ k :=
        Nat.succ_le_of_lt (by simpa only [Nat.succ_eq_add_one] using hk4)
      rcases eq_or_lt_of_le hk4_ge with rfl | hk5
      · have h4 : ((4 : ℕ) : ℝ) * Real.pi / 2 = 2 * Real.pi := by push_cast; ring
        rw [h4] at hW_anti ⊢
        have hint_all : IntervalIntegrable (fun t : ℝ ↦ W t * Real.sin t)
            volume 0 (2 * Real.pi) :=
          (Set.uIcc_of_le (a := (0 : ℝ)) (b := 2 * Real.pi)
            (by positivity) ▸ hW_anti).intervalIntegrable.mul_continuousOn
            Real.continuous_sin.continuousOn
        have hint1 : IntervalIntegrable (fun t : ℝ ↦ W t * Real.sin t) volume 0 Real.pi :=
          hint_all.mono_set (Set.uIcc_subset_uIcc_left
            (Set.mem_uIcc_of_le hpi_pos.le (by linarith)))
        have hint_pi_2pi : IntervalIntegrable (fun t : ℝ ↦ W t * Real.sin t)
            volume Real.pi (2 * Real.pi) :=
          hint_all.mono_set (Set.uIcc_subset_uIcc_right
            (Set.mem_uIcc_of_le hpi_pos.le (by linarith)))
        rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint_pi_2pi]
        have hshift := intervalIntegral.integral_comp_add_right
          (fun t : ℝ ↦ W t * Real.sin t) Real.pi (a := 0) (b := Real.pi)
        simp only [zero_add, two_mul] at hshift ⊢
        rw [← hshift]
        have hint2 : IntervalIntegrable (fun t : ℝ ↦ W (t + Real.pi) * Real.sin (t + Real.pi))
            volume 0 Real.pi := by
          have hanti2 : AntitoneOn (fun t : ℝ ↦ W (t + Real.pi)) (Set.Icc 0 Real.pi) := by
            intro t₁ ht₁ t₂ ht₂ hle
            exact hW_anti ⟨by linarith [ht₁.1], by linarith [ht₁.2]⟩
              ⟨by linarith [ht₂.1], by linarith [ht₂.2]⟩ (by linarith)
          exact (Set.uIcc_of_le hpi_pos.le ▸ hanti2).intervalIntegrable.mul_continuousOn
            (Real.continuous_sin.comp (continuous_id.add continuous_const)).continuousOn
        rw [← intervalIntegral.integral_add hint1 hint2]
        refine intervalIntegral.integral_nonneg hpi_pos.le fun t ht ↦ ?_
        rw [Real.sin_add_pi]
        have hdiff : W t * Real.sin t + W (t + Real.pi) * -Real.sin t =
            (W t - W (t + Real.pi)) * Real.sin t := by ring
        rw [hdiff]
        exact mul_nonneg
          (sub_nonneg.mpr (hW_anti
            ⟨ht.1, by linarith [ht.2]⟩ ⟨by linarith [ht.1], by linarith [ht.2]⟩ (by linarith)))
          (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2)
      · have hk5_ge : 5 ≤ k := Nat.succ_le_of_lt hk5
        obtain ⟨k', hk'_def⟩ : ∃ k', k' = k - 4 := ⟨k - 4, rfl⟩
        have hk_nat : k = k' + 4 := by omega
        have hk'_ge1 : 1 ≤ k' :=
          hk'_def ▸ Nat.le_sub_of_add_le (show 1 + 4 ≤ k from hk5_ge)
        have hk'_lt : k' < k := hk'_def ▸ Nat.sub_lt (lt_of_lt_of_le (by decide) hk5_ge) (by decide)
        have hk_eq : (k : ℝ) * Real.pi / 2 =
            2 * Real.pi + (k' : ℝ) * Real.pi / 2 := by
          have hk_cast : (k : ℝ) = (k' : ℝ) + 4 := by exact_mod_cast hk_nat
          rw [hk_cast]
          ring
        have hk'_pos : (0 : ℝ) < (k' : ℝ) * Real.pi / 2 := by
          have : (0 : ℝ) < (k' : ℝ) := Nat.cast_pos.mpr hk'_ge1
          positivity
        have hint_all : IntervalIntegrable (fun t : ℝ ↦ W t * Real.sin t)
            volume 0 ((k : ℝ) * Real.pi / 2) := by
          rw [hk_eq] at hW_anti ⊢
          exact (Set.uIcc_of_le (a := (0 : ℝ)) (b := 2 * Real.pi + (k' : ℝ) * Real.pi / 2)
            (by positivity) ▸ hW_anti).intervalIntegrable.mul_continuousOn
            Real.continuous_sin.continuousOn
        have hint_0_pi : IntervalIntegrable (fun t : ℝ ↦ W t * Real.sin t) volume 0 Real.pi :=
          hint_all.mono_set (Set.uIcc_subset_uIcc_left
            (Set.mem_uIcc_of_le hpi_pos.le (by rw [hk_eq]; linarith)))
        have hint_pi_2pi : IntervalIntegrable (fun t : ℝ ↦ W t * Real.sin t)
            volume Real.pi (2 * Real.pi) :=
          hint_all.mono_set (Set.uIcc_subset_uIcc
            (Set.mem_uIcc_of_le hpi_pos.le (by rw [hk_eq]; linarith))
            (Set.mem_uIcc_of_le (by positivity) (by rw [hk_eq]; linarith)))
        have hint_2pi_end : IntervalIntegrable (fun t : ℝ ↦ W t * Real.sin t)
            volume (2 * Real.pi) ((k : ℝ) * Real.pi / 2) :=
          hint_all.mono_set (Set.uIcc_subset_uIcc_right
            (Set.mem_uIcc_of_le (by positivity) (by rw [hk_eq]; linarith)))
        have hsplit : ∫ t in (0 : ℝ)..((k : ℝ) * Real.pi / 2), W t * Real.sin t =
            ((∫ t in (0 : ℝ)..Real.pi, W t * Real.sin t) +
              (∫ t in Real.pi..(2 * Real.pi), W t * Real.sin t)) +
              (∫ t in (2 * Real.pi)..((k : ℝ) * Real.pi / 2), W t * Real.sin t) := by
          rw [← intervalIntegral.integral_add_adjacent_intervals
                (hint_0_pi.trans hint_pi_2pi) hint_2pi_end,
              ← intervalIntegral.integral_add_adjacent_intervals hint_0_pi hint_pi_2pi]
        have hpair_nonneg :
            0 ≤ (∫ t in (0 : ℝ)..Real.pi, W t * Real.sin t) +
              (∫ t in Real.pi..(2 * Real.pi), W t * Real.sin t) := by
          have hshift := intervalIntegral.integral_comp_add_right
            (fun t : ℝ ↦ W t * Real.sin t) Real.pi (a := 0) (b := Real.pi)
          simp only [zero_add, two_mul] at hshift ⊢
          rw [← hshift]
          have hint1 : IntervalIntegrable (fun t : ℝ ↦ W t * Real.sin t) volume 0 Real.pi :=
            hint_0_pi
          have hint2 : IntervalIntegrable (fun t : ℝ ↦ W (t + Real.pi) * Real.sin (t + Real.pi))
              volume 0 Real.pi := by
            have hanti2 : AntitoneOn (fun t : ℝ ↦ W (t + Real.pi)) (Set.Icc 0 Real.pi) := by
              intro t₁ ht₁ t₂ ht₂ hle
              exact hW_anti ⟨by linarith [ht₁.1], by rw [hk_eq]; linarith [ht₁.2]⟩
                ⟨by linarith [ht₂.1], by rw [hk_eq]; linarith [ht₂.2]⟩ (by linarith)
            exact (Set.uIcc_of_le hpi_pos.le ▸ hanti2).intervalIntegrable.mul_continuousOn
              (Real.continuous_sin.comp (continuous_id.add continuous_const)).continuousOn
          rw [← intervalIntegral.integral_add hint1 hint2]
          refine intervalIntegral.integral_nonneg hpi_pos.le fun t ht ↦ ?_
          rw [Real.sin_add_pi]
          have hdiff : W t * Real.sin t + W (t + Real.pi) * -Real.sin t =
              (W t - W (t + Real.pi)) * Real.sin t := by ring
          rw [hdiff]
          have ht1 : t ∈ Set.Icc 0 ((k : ℝ) * Real.pi / 2) :=
            ⟨ht.1, by rw [hk_eq]; linarith [ht.2]⟩
          have ht2 : t + Real.pi ∈ Set.Icc 0 ((k : ℝ) * Real.pi / 2) :=
            ⟨by linarith [ht.1], by rw [hk_eq]; linarith [ht.2]⟩
          exact mul_nonneg
            (sub_nonneg.mpr (hW_anti ht1 ht2 (by linarith)))
            (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2)
        have htail_nonneg :
            0 ≤ ∫ t in (2 * Real.pi)..((k : ℝ) * Real.pi / 2), W t * Real.sin t := by
          have hshift := intervalIntegral.integral_comp_add_left
            (fun t : ℝ ↦ W t * Real.sin t) (2 * Real.pi)
            (a := 0) (b := (k' : ℝ) * Real.pi / 2)
          simp only [add_zero] at hshift
          rw [hk_eq, ← hshift]
          have hcongr : ∀ t ∈ Set.uIcc (0 : ℝ) ((k' : ℝ) * Real.pi / 2),
              W (2 * Real.pi + t) * Real.sin (2 * Real.pi + t) =
              W (2 * Real.pi + t) * Real.sin t := by
            intro t _
            rw [add_comm (2 * Real.pi) t, Real.sin_add_two_pi]
          rw [intervalIntegral.integral_congr hcongr]
          refine ih k' hk'_lt hk'_ge1 ?_ ?_
          · intro t₁ ht₁ t₂ ht₂ hle
            refine hW_anti ⟨by linarith [ht₁.1], by rw [hk_eq]; linarith [ht₁.2]⟩
              ⟨by linarith [ht₂.1], by rw [hk_eq]; linarith [ht₂.2]⟩ (by linarith)
          · intro t ht
            exact hW_nonneg (2 * Real.pi + t)
              ⟨by linarith [ht.1], by rw [hk_eq]; linarith [ht.2]⟩
        rw [hsplit]
        exact add_nonneg hpair_nonneg htail_nonneg

/-- **Regime $m > k$**: for $n \ge 1$, $1 \le m \le n$,
and $1 \le k < m$ with $k + m$ even, $\widehat{Q}_{n,m}(k) \ge 0$. -/
theorem rescaledCosineCoeff_QFun_nonneg_of_lt {n : ℕ} (hn : 1 ≤ n) {m k : ℕ}
    (hm1 : 1 ≤ m) (hmn : m ≤ n) (hk1 : 1 ≤ k) (hkm : k < m) (heven : Even ((k : ℤ) + (m : ℤ))) :
    0 ≤ rescaledCosineCoeff (QFun n m) k := by
  have hn2 : 2 ≤ n := by omega
  rw [rescaledCosineCoeff_QFun_eq_integral hn hm1 hmn hk1 heven]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  set θ : ℝ := (m : ℝ) * Real.pi / (2 * (n : ℝ))
  set b : ℝ := (k : ℝ) * Real.pi / 2
  set a : ℝ := b * Real.cot θ
  have hθ_pos : 0 < θ := by dsimp only [θ]; positivity
  have hθ_le : θ ≤ Real.pi / 2 := by
    dsimp only [θ]
    have hm_le : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
    calc (m : ℝ) * Real.pi / (2 * (n : ℝ))
        ≤ (n : ℝ) * Real.pi / (2 * (n : ℝ)) := by gcongr
      _ = Real.pi / 2 := by field_simp [hn_pos.ne']
  have hb_pos : 0 < b := by dsimp only [b]; positivity
  have ha_nonneg : 0 ≤ a := by
    dsimp only [a]
    rw [Real.cot_eq_cos_div_sin]
    have hcos_nonneg : 0 ≤ Real.cos θ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith, hθ_le⟩
    have hsin_nonneg : 0 ≤ Real.sin θ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hθ_pos.le (by linarith)
    positivity
  have ha_le : a ≤ (n : ℝ) - 1 := by
    rcases eq_or_lt_of_le hθ_le with hpi2 | hlt
    · have ha0 : a = 0 := by
        dsimp only [a]
        rw [hpi2, Real.cot_eq_cos_div_sin, Real.cos_pi_div_two, zero_div, mul_zero]
      rw [ha0]
      have : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn2
      linarith
    · have hθ_lt_tan : θ ≤ Real.tan θ := (Real.lt_tan hθ_pos hlt).le
      have hcot_le : Real.cot θ ≤ 1 / θ := by
        rw [Real.cot_eq_cos_div_sin, ← one_div_div, ← Real.tan_eq_sin_div_cos]
        exact one_div_le_one_div_of_le hθ_pos hθ_lt_tan
      have ha_knm : a ≤ (k : ℝ) * (n : ℝ) / (m : ℝ) := by
        calc a = b * Real.cot θ := rfl
          _ ≤ b * (1 / θ) := mul_le_mul_of_nonneg_left hcot_le hb_pos.le
          _ = (k : ℝ) * (n : ℝ) / (m : ℝ) := by
              dsimp only [b, θ]
              field_simp [hn_pos.ne', hm_pos.ne', hpi_pos.ne']
      have hm_ge : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ m)
      have hk_le : (k : ℝ) ≤ (n : ℝ) - 1 := by
        have : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ n)
        linarith
      calc a ≤ (k : ℝ) * (n : ℝ) / (m : ℝ) := ha_knm
        _ ≤ (k : ℝ) * (n : ℝ) / ((k : ℝ) + 1) := by gcongr
        _ ≤ (n : ℝ) - 1 := by
            rw [div_le_iff₀ (by positivity)]
            nlinarith
  let w : ℝ → ℝ := fun u ↦ (1 - u) ^ (n - 1) * Real.cosh (a * u)
  let W : ℝ → ℝ := fun t ↦ w (t / b)
  have hw_anti : AntitoneOn w (Set.Icc 0 1) := antitone_weight_nonneg hn2 ha_nonneg ha_le
  have hW_anti : AntitoneOn W (Set.Icc 0 ((k : ℝ) * Real.pi / 2)) := by
    intro t₁ ht₁ t₂ ht₂ hle
    refine hw_anti ⟨div_nonneg ht₁.1 hb_pos.le, (div_le_one hb_pos).mpr ht₁.2⟩
      ⟨div_nonneg ht₂.1 hb_pos.le, (div_le_one hb_pos).mpr ht₂.2⟩
      (div_le_div_of_nonneg_right hle hb_pos.le)
  have hW_nonneg : ∀ t ∈ Set.Icc 0 ((k : ℝ) * Real.pi / 2), 0 ≤ W t := by
    intro t ht
    dsimp only [W, w]
    have h1 : 0 ≤ 1 - t / b := sub_nonneg.mpr ((div_le_one hb_pos).mpr ht.2)
    have h2 : 0 ≤ Real.cosh (a * (t / b)) := (Real.cosh_pos _).le
    exact mul_nonneg (pow_nonneg h1 _) h2
  have hchange : ∫ u in (0 : ℝ)..1, w u * Real.sin (b * u) =
      (1 / b) * ∫ t in (0 : ℝ)..((k : ℝ) * Real.pi / 2), W t * Real.sin t := by
    have hsub := intervalIntegral.integral_comp_mul_left
      (fun t : ℝ ↦ W t * Real.sin t) hb_pos.ne' (a := 0) (b := 1)
    simp only [mul_zero, mul_one, smul_eq_mul] at hsub
    have hcongr : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        W (b * u) * Real.sin (b * u) = w u * Real.sin (b * u) := by
      intro u _
      dsimp only [W]
      rw [mul_div_cancel_left₀ u hb_pos.ne']
    rw [intervalIntegral.integral_congr hcongr] at hsub
    rw [hsub]
    dsimp only [b]
    field_simp [hb_pos.ne']
  have hint_nonneg :
      0 ≤ ∫ u in (0 : ℝ)..1, (1 - u) ^ (n - 1) * Real.cosh (a * u) * Real.sin (b * u) := by
    change 0 ≤ ∫ u in (0 : ℝ)..1, w u * Real.sin (b * u)
    rw [hchange]
    exact mul_nonneg (by positivity) (integral_antitone_mul_sin_nonneg k hk1 hW_anti hW_nonneg)
  exact mul_nonneg (by positivity) hint_nonneg

end Papers.arxiv_2608_04836
