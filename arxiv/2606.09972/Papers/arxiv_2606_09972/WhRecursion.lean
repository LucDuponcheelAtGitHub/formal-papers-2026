module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeny Sobko, "Maximal Transcendentality of
   the Double-Scaled PCM", arXiv:2606.09972 (v2), https://arxiv.org/abs/2606.09972v2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Papers.arxiv_2606_09972.Factorization
public import Papers.arxiv_2606_09972.MatrixInverse
public import Papers.arxiv_2606_09972.ZetaRing

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.SqrtQuadratic

/-!
# Wiener–Hopf Recursion, Proposition 1 (Uniform Transcendentality), and Energy Mode Selection

Formalization of half-integer Gamma ratios, the `(b, w)`-series encoding of `\eqref{EpsExp}` and
`\eqref{WHeqn}`, exact equivalence with `\eqref{WH_iteration}`, the recursive solution `whBetaWith`
and its specializations to $R_+$, $e^{ip\log 2} V$, and $V$, Proposition 1 (uniform weight `l + j`
in $\mathbb{Q}[\log 2, \pi^2, \zeta(3), \zeta(5), \ldots]$), and the large-`b` energy mode selection
from Evgeny Sobko, *Maximal Transcendentality of the Double-Scaled PCM* (`arXiv:2606.09972v2`,
`MTDSPCM.tex:131-133, 145-170, 220-255`).

## Formalization Notes
None in `MTDSPCM.tex:131-133, 145-170, 220-255` (using the repaired inverse `whMatrixInv` from
`Papers.arxiv_2606_09972.MatrixInverse`).
-/

public section

namespace Papers.arxiv_2606_09972

open Matrix Polynomial
open scoped PowerSeries Topology

/-! ### 1. Gamma Half-Integer Ratios and Formal $\rho_l$ Basis -/

/-- Rational ratio $\Gamma(1/2 + k) / \Gamma(1/2)$ for $k \in \mathbb{Z}$. -/
noncomputable def gammaHalfShiftRatio : ℤ → ℚ
  | Int.ofNat m => (ascPochhammer ℚ m).eval (1 / 2)
  | Int.negSucc m => ((ascPochhammer ℚ (m + 1)).eval (1 / 2 - (m + 1 : ℚ)))⁻¹
theorem gammaHalfShiftRatio_def (k : ℤ) : gammaHalfShiftRatio k = match k with
    | Int.ofNat m => (ascPochhammer ℚ m).eval (1 / 2)
    | Int.negSucc m => ((ascPochhammer ℚ (m + 1)).eval (1 / 2 - (m + 1 : ℚ)))⁻¹ := by rfl
theorem gammaHalfShiftRatio_natCast (m : ℕ) :
    gammaHalfShiftRatio (m : ℤ) = (ascPochhammer ℚ m).eval (1 / 2) := by rfl
theorem gammaHalfShiftRatio_negSucc (m : ℕ) : gammaHalfShiftRatio (Int.negSucc m) =
    ((ascPochhammer ℚ (m + 1)).eval (1 / 2 - (m + 1 : ℚ)))⁻¹ := by rfl
@[simp] theorem gammaHalfShiftRatio_zero : gammaHalfShiftRatio 0 = 1 := by
  rw [← Int.natCast_zero, gammaHalfShiftRatio_natCast, ascPochhammer_zero, eval_one]

private lemma one_half_add_intCast_ne_zero (k : ℤ) : (1 / 2 : ℚ) + (k : ℚ) ≠ 0 := by
  intro h; have h2z : (1 : ℤ) + 2 * k = 0 := by exact_mod_cast (by linarith : (1 : ℚ) + 2 * k = 0)
  omega

private lemma ascPochhammer_eval_half_add_int_ne_zero (n : ℕ) (k : ℤ) :
    (ascPochhammer ℚ n).eval (1 / 2 + (k : ℚ)) ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval]; refine mul_ne_zero ih ?_
    rw [add_assoc, show (k : ℚ) + (n : ℚ) = ((k + (n : ℤ) : ℤ) : ℚ) by push_cast; rfl]
    exact one_half_add_intCast_ne_zero (k + n)

theorem gammaHalfShiftRatio_ne_zero (k : ℤ) : gammaHalfShiftRatio k ≠ 0 := by
  cases k with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, gammaHalfShiftRatio_natCast]
    simpa using ascPochhammer_eval_half_add_int_ne_zero m 0
  | negSucc m =>
    rw [gammaHalfShiftRatio_negSucc]; refine inv_ne_zero ?_
    rw [show (1 / 2 : ℚ) - (m + 1 : ℚ) = 1 / 2 + ((-(m + 1 : ℤ)) : ℚ) by push_cast; ring]
    exact ascPochhammer_eval_half_add_int_ne_zero (m + 1) (-(m + 1 : ℤ))

private lemma real_gamma_add_nat_eq_ascPochhammer (n : ℕ) (x : ℝ)
    (hx : ∀ j < n, x + (j : ℝ) ≠ 0) :
    Real.Gamma (x + (n : ℝ)) = ((ascPochhammer ℝ n).eval x) * Real.Gamma x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one (hx n (Nat.lt_succ_self n)),
      ih (fun j hj ↦ hx j (Nat.lt_succ_of_lt hj)), ascPochhammer_succ_eval]; ring

private lemma ratCast_ascPochhammer_eval (n : ℕ) (q : ℚ) :
    (((ascPochhammer ℚ n).eval q : ℚ) : ℝ) = (ascPochhammer ℝ n).eval (q : ℝ) := by
  induction n with | zero => simp | succ n ih => simp [ascPochhammer_succ_eval, ih]

/-- Exact half-integer Gamma shift formula $\Gamma(1/2 + k) = \mathrm{ratio}(k) \Gamma(1/2)$. -/
theorem real_gamma_one_half_add_intCast (k : ℤ) :
    Real.Gamma (1 / 2 + (k : ℝ)) = (gammaHalfShiftRatio k : ℝ) * Real.Gamma (1 / 2) := by
  cases k with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, Int.cast_natCast, gammaHalfShiftRatio_natCast,
      ratCast_ascPochhammer_eval]; push_cast
    exact real_gamma_add_nat_eq_ascPochhammer m (1 / 2) fun j _ ↦ by positivity
  | negSucc m =>
    rw [gammaHalfShiftRatio_negSucc, Rat.cast_inv, ratCast_ascPochhammer_eval]
    have hx : ∀ j < m + 1, (1 / 2 - ((m : ℝ) + 1)) + (j : ℝ) ≠ 0 := fun j _ ↦ by
      have hr : (((1 / 2 : ℚ) + (((j : ℤ) - ((m : ℤ) + 1) : ℤ) : ℚ) : ℚ) : ℝ) ≠ 0 :=
        Rat.cast_ne_zero.mpr (one_half_add_intCast_ne_zero ((j : ℤ) - ((m : ℤ) + 1)))
      push_cast at hr; convert hr using 1; ring
    have hshift := real_gamma_add_nat_eq_ascPochhammer (m + 1) (1 / 2 - ((m : ℝ) + 1)) hx
    rw [show (1 / 2 - ((m : ℝ) + 1)) + ((m + 1 : ℕ) : ℝ) = 1 / 2 by push_cast; ring] at hshift
    have hne : (ascPochhammer ℝ (m + 1)).eval (1 / 2 - ((m : ℝ) + 1)) ≠ 0 := by
      rw [show (1 / 2 - ((m : ℝ) + 1)) = ((1 / 2 - (m + 1 : ℚ) : ℚ) : ℝ) by push_cast; ring,
        ← ratCast_ascPochhammer_eval, Rat.cast_ne_zero,
        show (1 / 2 : ℚ) - (m + 1 : ℚ) = 1 / 2 + ((-(m + 1 : ℤ)) : ℚ) by push_cast; ring]
      exact ascPochhammer_eval_half_add_int_ne_zero (m + 1) (-(m + 1 : ℤ))
    push_cast; rw [← sub_eq_add_neg, eq_inv_mul_iff_mul_eq₀ hne, hshift]

/-- Complex half-integer Gamma shift formula $\Gamma(1/2 + k) = \mathrm{ratio}(k) \Gamma(1/2)$. -/
theorem complex_gamma_one_half_add_intCast (k : ℤ) :
    Complex.Gamma (1 / 2 + (k : ℂ)) = (gammaHalfShiftRatio k : ℂ) * Complex.Gamma (1 / 2) := by
  rw [show (1 / 2 + (k : ℂ)) = (((1 / 2 + (k : ℝ)) : ℝ) : ℂ) by push_cast; rfl,
    show (1 / 2 : ℂ) = (((1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; rfl,
    Complex.Gamma_ofReal, Complex.Gamma_ofReal, real_gamma_one_half_add_intCast k]
  push_cast; rfl

/-- Rational value of the Gamma ratio $\Gamma(p + 3/2) / \Gamma(s + 1/2 - N)$. -/
noncomputable def whGammaRatio (p N s : ℕ) : ℚ :=
  gammaHalfShiftRatio ((p : ℤ) + 1) / gammaHalfShiftRatio ((s : ℤ) - (N : ℤ))
theorem whGammaRatio_def : whGammaRatio = fun p N s : ℕ ↦
    gammaHalfShiftRatio ((p : ℤ) + 1) / gammaHalfShiftRatio ((s : ℤ) - (N : ℤ)) := by rfl
@[simp] theorem whGammaRatio_apply (p N s : ℕ) : whGammaRatio p N s =
    gammaHalfShiftRatio ((p : ℤ) + 1) / gammaHalfShiftRatio ((s : ℤ) - (N : ℤ)) := by rfl

theorem real_gamma_div_gamma_eq_whGammaRatio (p N s : ℕ) :
    Real.Gamma ((p : ℝ) + 3 / 2) / Real.Gamma ((s : ℝ) + 1 / 2 - (N : ℝ)) =
      (whGammaRatio p N s : ℝ) := by
  have h1 : (p : ℝ) + 3 / 2 = 1 / 2 + (((p : ℤ) + 1 : ℤ) : ℝ) := by push_cast; ring
  have h2 : (s : ℝ) + 1 / 2 - (N : ℝ) = 1 / 2 + (((s : ℤ) - (N : ℤ) : ℤ) : ℝ) := by
    push_cast; ring
  have hpi : Real.Gamma (1 / 2) ≠ 0 := by
    rw [Real.Gamma_one_half_eq]; exact Real.sqrt_ne_zero'.mpr Real.pi_pos
  have hden : (gammaHalfShiftRatio ((s : ℤ) - (N : ℤ)) : ℝ) ≠ 0 :=
    Rat.cast_ne_zero.mpr (gammaHalfShiftRatio_ne_zero _)
  rw [h1, h2, real_gamma_one_half_add_intCast, real_gamma_one_half_add_intCast,
    whGammaRatio_apply, Rat.cast_div]; field_simp [hpi, hden]

theorem complex_gamma_div_gamma_eq_whGammaRatio (p N s : ℕ) :
    Complex.Gamma ((p : ℂ) + 3 / 2) / Complex.Gamma ((s : ℂ) + 1 / 2 - (N : ℂ)) =
      (whGammaRatio p N s : ℂ) := by
  rw [show (p : ℂ) + 3 / 2 = (((p : ℝ) + 3 / 2 : ℝ) : ℂ) by push_cast; rfl,
    show (s : ℂ) + 1 / 2 - (N : ℂ) = (((s : ℝ) + 1 / 2 - (N : ℝ) : ℝ) : ℂ) by push_cast; rfl,
    Complex.Gamma_ofReal, Complex.Gamma_ofReal, ← Complex.ofReal_div,
    real_gamma_div_gamma_eq_whGammaRatio]
  push_cast; rfl

/-- Normalized rational coefficient of $(-ik)^{-3/2+l-n} / b^{l+n-1/2}$ in $\rho_l(k)$
after factoring out $\sqrt{2\pi}$. -/
noncomputable def rhoNormCoeff (l n : ℕ) : ℚ :=
  gammaHalfShiftRatio ((n : ℤ) + 1 - (l : ℤ)) *
    ((ascPochhammer ℚ n).eval ((l : ℚ) - 1 / 2)) / ((n.factorial : ℚ) * (2 : ℚ) ^ (n + l))
theorem rhoNormCoeff_def : rhoNormCoeff = fun l n : ℕ ↦
    gammaHalfShiftRatio ((n : ℤ) + 1 - (l : ℤ)) *
      ((ascPochhammer ℚ n).eval ((l : ℚ) - 1 / 2)) / ((n.factorial : ℚ) * (2 : ℚ) ^ (n + l)) := by
  rfl
@[simp] theorem rhoNormCoeff_apply (l n : ℕ) : rhoNormCoeff l n =
    gammaHalfShiftRatio ((n : ℤ) + 1 - (l : ℤ)) *
      ((ascPochhammer ℚ n).eval ((l : ℚ) - 1 / 2)) / ((n.factorial : ℚ) * (2 : ℚ) ^ (n + l)) := by
  rfl

theorem rhoNormCoeff_zero_ne_zero (l : ℕ) : rhoNormCoeff l 0 ≠ 0 := by
  rw [rhoNormCoeff_apply]
  exact div_ne_zero (mul_ne_zero (gammaHalfShiftRatio_ne_zero _) (by simp)) (by positivity)

private lemma rhoNormCoeff_whMatrix_rel {N s j : ℕ} (hj : j ≤ s) (hs : s ≤ N) :
    rhoNormCoeff (N + 1 - j) (s - j) =
      (-1 : ℚ) ^ (N - s) * gammaHalfShiftRatio ((s : ℤ) - (N : ℤ)) *
        whMatrix N ⟨s, Nat.lt_succ_of_le hs⟩ ⟨j, Nat.lt_succ_of_le (hj.trans hs)⟩ := by
  have hjN : j ≤ N + 1 := by omega
  rw [rhoNormCoeff_apply, whMatrix_apply_of_le hj,
    show ((s - j : ℕ) : ℤ) + 1 - ((N + 1 - j : ℕ) : ℤ) = (s : ℤ) - (N : ℤ) by omega,
    show ((N + 1 - j : ℕ) : ℚ) - 1 / 2 = (N : ℚ) + 1 / 2 - (j : ℚ) by push_cast [hjN]; ring,
    show (s - j) + (N + 1 - j) = N + s + 1 - 2 * j by omega]
  have hsign : (-1 : ℚ) ^ (N - s) * (-1 : ℚ) ^ (N - s) = 1 := by
    rcases neg_one_pow_eq_or ℚ (N - s) with h | h <;> simp [h]
  calc gammaHalfShiftRatio ((s : ℤ) - (N : ℤ)) *
        (ascPochhammer ℚ (s - j)).eval ((N : ℚ) + 1 / 2 - (j : ℚ)) /
        (((s - j).factorial : ℚ) * (2 : ℚ) ^ (N + s + 1 - 2 * j))
      = ((-1 : ℚ) ^ (N - s) * (-1 : ℚ) ^ (N - s)) * (gammaHalfShiftRatio ((s : ℤ) - (N : ℤ)) *
          (ascPochhammer ℚ (s - j)).eval ((N : ℚ) + 1 / 2 - (j : ℚ)) /
          (((s - j).factorial : ℚ) * (2 : ℚ) ^ (N + s + 1 - 2 * j))) := by rw [hsign, one_mul]
    _ = _ := by ring

private lemma rhoNormCoeff_whGammaRatio_rel (p l N s : ℕ) :
    rhoNormCoeff l (p + l) = gammaHalfShiftRatio ((s : ℤ) - (N : ℤ)) * whGammaRatio p N s *
      ((ascPochhammer ℚ (p + l)).eval ((l : ℚ) - 1 / 2) /
        (((p + l).factorial : ℚ) * (2 : ℚ) ^ (p + 2 * l))) := by
  rw [rhoNormCoeff_apply, whGammaRatio_apply, show ((p + l : ℕ) : ℤ) + 1 - (l : ℤ) =
    (p : ℤ) + 1 by omega, show p + l + l = p + 2 * l by omega,
    mul_div_cancel₀ _ (gammaHalfShiftRatio_ne_zero _)]; ring

/-! ### 2. Formal `(b, w)`-Series and Wiener–Hopf Equivalence -/

/-- Formal double series indexed by `s : ℕ` ($b^{1/2-s}$) and `m : ℤ` ($(-ik)^{-3/2+m}$). -/
abbrev EpsCoeffSeries (R : Type*) : Type _ := ℕ → ℤ → R

/-- Formal `(b, w)`-series expansion `\eqref{EpsExp}` associated with coefficients `β l j`. -/
noncomputable def epsSeriesFromBeta {R : Type*} [CommRing R] [Algebra ℚ R]
    (β : ℕ → ℕ → R) (s : ℕ) (m : ℤ) : R :=
  ∑ n ∈ Finset.range (s + 1), if 0 ≤ m + (n : ℤ) then
    algebraMap ℚ R (rhoNormCoeff (m + (n : ℤ)).toNat n) * β (m + (n : ℤ)).toNat (s - n) else 0
theorem epsSeriesFromBeta_def {R : Type*} [CommRing R] [Algebra ℚ R] (β : ℕ → ℕ → R) :
    epsSeriesFromBeta β = fun (s : ℕ) (m : ℤ) ↦ ∑ n ∈ Finset.range (s + 1),
      if 0 ≤ m + (n : ℤ) then
        algebraMap ℚ R (rhoNormCoeff (m + (n : ℤ)).toNat n) * β (m + (n : ℤ)).toNat (s - n)
      else 0 := by rfl
@[simp] theorem epsSeriesFromBeta_apply {R : Type*} [CommRing R] [Algebra ℚ R]
    (β : ℕ → ℕ → R) (s : ℕ) (m : ℤ) : epsSeriesFromBeta β s m = ∑ n ∈ Finset.range (s + 1),
      if 0 ≤ m + (n : ℤ) then
        algebraMap ℚ R (rhoNormCoeff (m + (n : ℤ)).toNat n) * β (m + (n : ℤ)).toNat (s - n)
      else 0 := by rfl

theorem epsSeriesFromBeta_eq_zero_of_lt {R : Type*} [CommRing R] [Algebra ℚ R]
    (β : ℕ → ℕ → R) {s : ℕ} {m : ℤ} (hm : m < -(s : ℤ)) : epsSeriesFromBeta β s m = 0 := by
  rw [epsSeriesFromBeta_apply]
  exact Finset.sum_eq_zero fun n hn ↦ ite_eq_right_iff.mpr fun h ↦ by
    have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn); omega

theorem epsSeriesFromBeta_injective {R : Type*} [CommRing R] [Algebra ℚ R] :
    Function.Injective (epsSeriesFromBeta (R := R)) := by
  intro β₁ β₂ h
  have hrec : ∀ j l : ℕ, β₁ l j = β₂ l j := by
    intro j; induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro l; have hpt := congrFun (congrFun h j) (l : ℤ)
      rw [epsSeriesFromBeta_apply, epsSeriesFromBeta_apply, Finset.sum_range_succ',
        Finset.sum_range_succ'] at hpt
      have hrest :
          (∑ x ∈ Finset.range j, if 0 ≤ (l : ℤ) + ((x + 1 : ℕ) : ℤ) then
            algebraMap ℚ R (rhoNormCoeff ((l : ℤ) + ((x + 1 : ℕ) : ℤ)).toNat (x + 1)) *
              β₁ ((l : ℤ) + ((x + 1 : ℕ) : ℤ)).toNat (j - (x + 1)) else 0) =
          (∑ x ∈ Finset.range j, if 0 ≤ (l : ℤ) + ((x + 1 : ℕ) : ℤ) then
            algebraMap ℚ R (rhoNormCoeff ((l : ℤ) + ((x + 1 : ℕ) : ℤ)).toNat (x + 1)) *
              β₂ ((l : ℤ) + ((x + 1 : ℕ) : ℤ)).toNat (j - (x + 1)) else 0) :=
        Finset.sum_congr rfl fun x hx ↦ by
          have hxj := Finset.mem_range.mp hx
          have hxpos : 0 ≤ (l : ℤ) + ((x + 1 : ℕ) : ℤ) := by positivity
          simp only [hxpos, ↓reduceIte]; rw [ih (j - (x + 1)) (by omega)]
      have h0 : algebraMap ℚ R (rhoNormCoeff l 0) * β₁ l j =
          algebraMap ℚ R (rhoNormCoeff l 0) * β₂ l j := add_left_cancel (by
        simpa only [Nat.cast_zero, add_zero, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast,
          Nat.sub_zero, hrest] using hpt)
      simpa only [← mul_assoc, ← map_mul, inv_mul_cancel₀ (rhoNormCoeff_zero_ne_zero l), map_one,
        one_mul] using congrArg (algebraMap ℚ R (rhoNormCoeff l 0)⁻¹ * ·) h0
  ext l j; exact hrec j l

/-- Finite truncation of $(\sum_{d \ge 0} (-1)^d r_d w^d) \cdot a(b, w)$, exact when
`a s m = 0` for `m < -s`. -/
def mulWSeries {R : Type*} [CommRing R] (r : ℕ → R) (a : ℕ → ℤ → R) (s : ℕ) (m : ℤ) : R :=
  ∑ d ∈ Finset.range (m + (s : ℤ) + 1).toNat, (-1 : R) ^ d * r d * a s (m - (d : ℤ))
theorem mulWSeries_def {R : Type*} [CommRing R] (r : ℕ → R) (a : ℕ → ℤ → R) :
    mulWSeries r a = fun (s : ℕ) (m : ℤ) ↦
      ∑ d ∈ Finset.range (m + (s : ℤ) + 1).toNat, (-1 : R) ^ d * r d * a s (m - (d : ℤ)) := by
  rfl
@[simp] theorem mulWSeries_apply {R : Type*} [CommRing R] (r : ℕ → R) (a : ℕ → ℤ → R)
    (s : ℕ) (m : ℤ) : mulWSeries r a s m =
    ∑ d ∈ Finset.range (m + (s : ℤ) + 1).toNat, (-1 : R) ^ d * r d * a s (m - (d : ℤ)) := by rfl

theorem mulWSeries_eq_zero_of_lt {R : Type*} [CommRing R] (r : ℕ → R) (a : ℕ → ℤ → R)
    {s : ℕ} {m : ℤ} (hm : m < -(s : ℤ)) : mulWSeries r a s m = 0 := by
  rw [mulWSeries_apply, show (m + (s : ℤ) + 1).toNat = 0 by omega, Finset.range_zero,
    Finset.sum_empty]

theorem mulWSeries_add_right {R : Type*} [CommRing R] (r : ℕ → R) (a b : ℕ → ℤ → R)
    (s : ℕ) (m : ℤ) : mulWSeries r (a + b) s m = mulWSeries r a s m + mulWSeries r b s m := by
  simp only [mulWSeries_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem mulWSeries_smul_right {R : Type*} [CommRing R] (r : ℕ → R) (c : R) (a : ℕ → ℤ → R)
    (s : ℕ) (m : ℤ) : mulWSeries r (fun s m ↦ c * a s m) s m = c * mulWSeries r a s m := by
  simp only [mulWSeries_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ ↦ by ring

/-- Cauchy convolution of coefficient sequences `ℕ → R`. -/
def convSeq {R : Type*} [CommRing R] (f g : ℕ → R) (n : ℕ) : R :=
  ∑ i ∈ Finset.range (n + 1), f i * g (n - i)
theorem convSeq_def {R : Type*} [CommRing R] (f g : ℕ → R) :
    convSeq f g = fun n ↦ ∑ i ∈ Finset.range (n + 1), f i * g (n - i) := by rfl
@[simp] theorem convSeq_apply {R : Type*} [CommRing R] (f g : ℕ → R) (n : ℕ) :
    convSeq f g n = ∑ i ∈ Finset.range (n + 1), f i * g (n - i) := by rfl

theorem coeff_mk_mul_mk {R : Type*} [CommRing R] (f g : ℕ → R) (n : ℕ) :
    (PowerSeries.mk f * PowerSeries.mk g).coeff n = convSeq f g n := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ (PowerSeries.mk f).coeff i * (PowerSeries.mk g).coeff j), convSeq_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]

theorem mulWSeries_mulWSeries {R : Type*} [CommRing R]
    (f g : ℕ → R) (a : ℕ → ℤ → R) (s : ℕ) (m : ℤ) :
    mulWSeries f (mulWSeries g a) s m = mulWSeries (convSeq f g) a s m := by
  by_cases hm : m < -(s : ℤ)
  · rw [mulWSeries_eq_zero_of_lt _ _ hm, mulWSeries_eq_zero_of_lt _ _ hm]
  · set K : ℕ := (m + (s : ℤ) + 1).toNat
    have hK : (K : ℤ) = m + (s : ℤ) + 1 := by omega
    have h1 : mulWSeries f (mulWSeries g a) s m =
        ∑ p ∈ (Finset.range K).sigma (fun d₁ ↦ Finset.range (K - d₁)),
          (-1 : R) ^ (p.1 + p.2) * (f p.1 * g p.2) * a s (m - ((p.1 + p.2 : ℕ) : ℤ)) := by
      rw [Finset.sum_sigma, mulWSeries_apply]; refine Finset.sum_congr rfl fun d₁ hd₁ ↦ ?_
      have hd₁K : d₁ < K := Finset.mem_range.mp hd₁
      rw [mulWSeries_apply, show (m - (d₁ : ℤ) + (s : ℤ) + 1).toNat = K - d₁ by omega,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun d₂ _ ↦ by rw [pow_add]; push_cast; rw [sub_sub]; ring
    have h2 : mulWSeries (convSeq f g) a s m =
        ∑ q ∈ (Finset.range K).sigma (fun d ↦ Finset.range (d + 1)),
          (-1 : R) ^ q.1 * (f q.2 * g (q.1 - q.2)) * a s (m - (q.1 : ℤ)) := by
      rw [Finset.sum_sigma, mulWSeries_apply]; refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [convSeq_apply, Finset.mul_sum, Finset.sum_mul]
    rw [h1, h2]
    refine Finset.sum_bij' (fun p _ ↦ ⟨p.1 + p.2, p.1⟩) (fun q _ ↦ ⟨q.2, q.1 - q.2⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨d₁, d₂⟩ hp; simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢; omega
    · rintro ⟨d, i⟩ hq; simp only [Finset.mem_sigma, Finset.mem_range] at hq ⊢; omega
    · rintro ⟨d₁, d₂⟩ _; simp
    · rintro ⟨d, i⟩ hq; simp only [Finset.mem_sigma, Finset.mem_range] at hq
      exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl)
    · rintro ⟨d₁, d₂⟩ _; dsimp; rw [Nat.add_sub_cancel_left]

theorem mulWSeries_one {R : Type*} [CommRing R]
    {a : ℕ → ℤ → R} (ha : ∀ (s : ℕ) (m : ℤ), m < -(s : ℤ) → a s m = 0) (s : ℕ) (m : ℤ) :
    mulWSeries (fun n ↦ if n = 0 then 1 else 0) a s m = a s m := by
  by_cases hm : m < -(s : ℤ)
  · rw [mulWSeries_eq_zero_of_lt _ a hm, ha s m hm]
  · rw [mulWSeries_apply, Finset.sum_eq_single 0]
    · simp
    · intro d _ hd; simp [hd]
    · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0

/-- Residue projection $\mathop{\mathrm{res}}_{p=0}[\frac{1}{k-p}\cdots]$, keeping `m ≤ 0`. -/
def whProj {R : Type*} [Zero R] (a : ℕ → ℤ → R) (s : ℕ) (m : ℤ) : R :=
  if m ≤ 0 then a s m else 0
theorem whProj_def {R : Type*} [Zero R] (a : ℕ → ℤ → R) :
    whProj a = fun (s : ℕ) (m : ℤ) ↦ if m ≤ 0 then a s m else 0 := by rfl
@[simp] theorem whProj_apply {R : Type*} [Zero R] (a : ℕ → ℤ → R) (s : ℕ) (m : ℤ) :
    whProj a s m = if m ≤ 0 then a s m else 0 := by rfl

/-- Formal Wiener–Hopf equation `\eqref{WHeqn}` on `(b, w)`-series. -/
def SatisfiesWhEqn {R : Type*} [CommRing R] (r rInv : ℕ → R) (a : ℕ → ℤ → R) : Prop :=
  ∀ s m, a s m = mulWSeries r (whProj (mulWSeries rInv a)) s m
theorem satisfiesWhEqn_def {R : Type*} [CommRing R] (r rInv : ℕ → R) (a : ℕ → ℤ → R) :
    SatisfiesWhEqn r rInv a ↔ ∀ s m, a s m = mulWSeries r (whProj (mulWSeries rInv a)) s m := by
  rfl

theorem satisfiesWhEqn_of_le_zero {R : Type*} [CommRing R]
    {r rInv : ℕ → R} (hinv : PowerSeries.mk r * PowerSeries.mk rInv = 1)
    {a : ℕ → ℤ → R} (ha : ∀ (s : ℕ) (m : ℤ), m < -(s : ℤ) → a s m = 0)
    (s : ℕ) {m : ℤ} (hm : m ≤ 0) :
    a s m = mulWSeries r (whProj (mulWSeries rInv a)) s m := by
  have hproj :
      mulWSeries r (whProj (mulWSeries rInv a)) s m = mulWSeries r (mulWSeries rInv a) s m :=
    Finset.sum_congr rfl fun d _ ↦ by
      rw [whProj_apply, ite_eq_left_iff.mpr fun h ↦ absurd (by omega : m - (d : ℤ) ≤ 0) h]
  rw [hproj, mulWSeries_mulWSeries, show convSeq r rInv = fun n ↦ if n = 0 then 1 else 0 from
    funext fun n ↦ by rw [← coeff_mk_mul_mk, hinv, PowerSeries.coeff_one], mulWSeries_one ha]

/-- Right-hand side $B_s^{(N)}$ of `\eqref{WH_iteration}` (`MTDSPCM.tex:238-240`). -/
noncomputable def whRHSWith {R : Type*} [CommRing R] [Algebra ℚ R]
    (r rInv : ℕ → R) (β : ℕ → ℕ → R) (N s : ℕ) : R :=
  ∑ h ∈ Finset.range (s + 1), ∑ p ∈ Finset.Icc h s,
    (-1 : R) ^ (p + 1) * rInv (p - h) * r (h + N - s + 1) * algebraMap ℚ R (whGammaRatio p N s) *
      ∑ l ∈ Finset.range (s - p + 1),
        algebraMap ℚ R ((ascPochhammer ℚ (p + l)).eval ((l : ℚ) - 1 / 2) /
          (((p + l).factorial : ℚ) * (2 : ℚ) ^ (p + 2 * l))) * β l (s - p - l)
theorem whRHSWith_def {R : Type*} [CommRing R] [Algebra ℚ R] (r rInv : ℕ → R) (β : ℕ → ℕ → R) :
    whRHSWith r rInv β = fun N s ↦ ∑ h ∈ Finset.range (s + 1), ∑ p ∈ Finset.Icc h s,
      (-1 : R) ^ (p + 1) * rInv (p - h) * r (h + N - s + 1) *
        algebraMap ℚ R (whGammaRatio p N s) * ∑ l ∈ Finset.range (s - p + 1),
          algebraMap ℚ R ((ascPochhammer ℚ (p + l)).eval ((l : ℚ) - 1 / 2) /
            (((p + l).factorial : ℚ) * (2 : ℚ) ^ (p + 2 * l))) * β l (s - p - l) := by rfl
@[simp] theorem whRHSWith_apply {R : Type*} [CommRing R] [Algebra ℚ R]
    (r rInv : ℕ → R) (β : ℕ → ℕ → R) (N s : ℕ) : whRHSWith r rInv β N s =
    ∑ h ∈ Finset.range (s + 1), ∑ p ∈ Finset.Icc h s,
      (-1 : R) ^ (p + 1) * rInv (p - h) * r (h + N - s + 1) * algebraMap ℚ R (whGammaRatio p N s) *
        ∑ l ∈ Finset.range (s - p + 1),
          algebraMap ℚ R ((ascPochhammer ℚ (p + l)).eval ((l : ℚ) - 1 / 2) /
            (((p + l).factorial : ℚ) * (2 : ℚ) ^ (p + 2 * l))) * β l (s - p - l) := by rfl

theorem whRHSWith_congr {R : Type*} [CommRing R] [Algebra ℚ R]
    (r rInv : ℕ → R) {β₁ β₂ : ℕ → ℕ → R} {N s : ℕ}
    (hβ : ∀ a b, a + b ≤ s → β₁ a b = β₂ a b) :
    whRHSWith r rInv β₁ N s = whRHSWith r rInv β₂ N s := by
  simp only [whRHSWith_apply]
  refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun p hp ↦ congrArg _ ?_
  refine Finset.sum_congr rfl fun l hl ↦ congrArg _ (hβ l (s - p - l) (by
    have := (Finset.mem_Icc.mp hp).2; have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl); omega))

private lemma epsSeriesFromBeta_neg {R : Type*} [CommRing R] [Algebra ℚ R]
    (β : ℕ → ℕ → R) {s p : ℕ} (hp : p ≤ s) :
    epsSeriesFromBeta β s (-(p : ℤ)) = ∑ l ∈ Finset.range (s - p + 1),
      algebraMap ℚ R (rhoNormCoeff l (p + l)) * β l (s - p - l) := by
  rw [epsSeriesFromBeta_apply, show s + 1 = p + (s - p + 1) by omega, Finset.sum_range_add]
  have hzero : (∑ x ∈ Finset.range p, if 0 ≤ -(p : ℤ) + (x : ℤ) then
      algebraMap ℚ R (rhoNormCoeff (-(p : ℤ) + (x : ℤ)).toNat x) *
        β (-(p : ℤ) + (x : ℤ)).toNat (s - x) else 0) = 0 :=
    Finset.sum_eq_zero fun x hx ↦ ite_eq_right_iff.mpr fun h ↦
      absurd h (by have := Finset.mem_range.mp hx; omega)
  rw [hzero, zero_add]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : 0 ≤ -(p : ℤ) + ((p + l : ℕ) : ℤ)) h),
    show (-(p : ℤ) + ((p + l : ℕ) : ℤ)).toNat = l by omega, show s - (p + l) = s - p - l by omega]

private lemma sum_fin_eq_sum_range_lt {M : Type*} [AddCommMonoid M] {n : ℕ} (f : ∀ j < n, M) :
    (∑ j : Fin n, f j.1 j.2) = ∑ j ∈ Finset.range n, if hj : j < n then f j hj else 0 :=
  Finset.sum_bij (fun j _ ↦ j.1) (fun j _ ↦ Finset.mem_range.mpr j.2)
    (fun _ _ _ _ h ↦ Fin.ext h) (fun j hj ↦ ⟨⟨j, Finset.mem_range.mp hj⟩, Finset.mem_univ _, rfl⟩)
    fun j _ ↦ (dite_eq_left_iff.mpr fun h ↦ absurd j.2 h).symm

private lemma sum_range_eq_sum_Icc_sub {M : Type*} [AddCommMonoid M] (h s : ℕ) (f : ℕ → M)
    (hhs : h ≤ s) : (∑ i ∈ Finset.range (s - h + 1), f i) = ∑ p ∈ Finset.Icc h s, f (p - h) :=
  Finset.sum_bij (fun i _ ↦ h + i)
    (fun i hi ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩)
    (fun _ _ _ _ hab ↦ by omega)
    (fun p hp ↦ ⟨p - h, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hp; omega),
      by have := Finset.mem_Icc.mp hp; omega⟩)
    (fun i _ ↦ by rw [Nat.add_sub_cancel_left])

theorem whEqn_pointwise_iff_whSystem {R : Type*} [CommRing R] [Algebra ℚ R]
    (r rInv : ℕ → R) (β : ℕ → ℕ → R) {N s : ℕ} (hsN : s ≤ N) :
    epsSeriesFromBeta β s ((N + 1 : ℤ) - (s : ℤ)) =
        mulWSeries r (whProj (mulWSeries rInv (epsSeriesFromBeta β))) s
          ((N + 1 : ℤ) - (s : ℤ)) ↔
      ∑ j : Fin (s + 1),
          algebraMap ℚ R (whMatrix N ⟨s, Nat.lt_succ_of_le hsN⟩ ⟨j.1, by omega⟩) *
            β (N + 1 - j.1) j.1 =
        whRHSWith r rInv β N s := by
  let c : ℚ := (-1 : ℚ) ^ (N - s) * gammaHalfShiftRatio ((s : ℤ) - (N : ℤ))
  have hc_ne : c ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) (gammaHalfShiftRatio_ne_zero _)
  have hlhs : epsSeriesFromBeta β s ((N + 1 : ℤ) - (s : ℤ)) = algebraMap ℚ R c *
      ∑ j : Fin (s + 1), algebraMap ℚ R (whMatrix N ⟨s, Nat.lt_succ_of_le hsN⟩ ⟨j.1, by omega⟩) *
        β (N + 1 - j.1) j.1 := by
    rw [sum_fin_eq_sum_range_lt (fun j hj ↦
        algebraMap ℚ R (whMatrix N ⟨s, Nat.lt_succ_of_le hsN⟩ ⟨j, by omega⟩) * β (N + 1 - j) j),
      epsSeriesFromBeta_apply, ← Finset.sum_range_reflect (fun n ↦
        if 0 ≤ (N + 1 : ℤ) - (s : ℤ) + (n : ℤ) then
          algebraMap ℚ R (rhoNormCoeff ((N + 1 : ℤ) - (s : ℤ) + (n : ℤ)).toNat n) *
            β ((N + 1 : ℤ) - (s : ℤ) + (n : ℤ)).toNat (s - n) else 0) (s + 1), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjlt : j < s + 1 := Finset.mem_range.mp hj; have hjs : j ≤ s := Nat.lt_succ_iff.mp hjlt
    have hpos : 0 ≤ (N + 1 : ℤ) - (s : ℤ) + ((s - j : ℕ) : ℤ) := by omega
    simp only [hjlt, ↓reduceDIte, show s + 1 - 1 - j = s - j by omega, hpos, ↓reduceIte,
      show ((N + 1 : ℤ) - (s : ℤ) + ((s - j : ℕ) : ℤ)).toNat = N + 1 - j by omega,
      show s - (s - j) = j by omega]
    rw [rhoNormCoeff_whMatrix_rel hjs hsN, map_mul, mul_assoc]
  have hrhs : mulWSeries r (whProj (mulWSeries rInv (epsSeriesFromBeta β))) s
        ((N + 1 : ℤ) - (s : ℤ)) = algebraMap ℚ R c * whRHSWith r rInv β N s := by
    rw [mulWSeries_apply, show ((N + 1 : ℤ) - (s : ℤ) + (s : ℤ) + 1).toNat =
      (N + 1 - s) + (s + 1) by omega, Finset.sum_range_add]
    have hfirst : (∑ d ∈ Finset.range (N + 1 - s), (-1 : R) ^ d * r d *
        whProj (mulWSeries rInv (epsSeriesFromBeta β)) s ((N + 1 : ℤ) - (s : ℤ) - (d : ℤ))) = 0 :=
      Finset.sum_eq_zero fun d hd ↦ by
        rw [whProj_apply, ite_eq_right_iff.mpr fun h ↦
          absurd h (by have := Finset.mem_range.mp hd; omega), mul_zero]
    rw [hfirst, zero_add, whRHSWith_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h hh ↦ ?_
    have hhs : h ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hh)
    have hproj : whProj (mulWSeries rInv (epsSeriesFromBeta β)) s
        ((N + 1 : ℤ) - (s : ℤ) - ((N + 1 - s + h : ℕ) : ℤ)) =
        mulWSeries rInv (epsSeriesFromBeta β) s (-(h : ℤ)) := by
      rw [show (N + 1 : ℤ) - (s : ℤ) - ((N + 1 - s + h : ℕ) : ℤ) = -(h : ℤ) by omega,
        whProj_apply, ite_eq_left_iff.mpr fun h0 ↦ absurd (by omega : -(h : ℤ) ≤ 0) h0]
    rw [hproj, mulWSeries_apply, show (-(h : ℤ) + (s : ℤ) + 1).toNat = s - h + 1 by omega,
      Finset.mul_sum, Finset.mul_sum, sum_range_eq_sum_Icc_sub h s _ hhs]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    obtain ⟨hhp, hps⟩ := Finset.mem_Icc.mp hp
    have hpow : (-1 : R) ^ (h + N - s + 1) * (-1 : R) ^ (p - h) =
        algebraMap ℚ R ((-1 : ℚ) ^ (N - s)) * (-1 : R) ^ (p + 1) := by
      rw [show algebraMap ℚ R ((-1 : ℚ) ^ (N - s)) = (-1 : R) ^ (N - s) by simp [map_pow],
        ← pow_add, ← pow_add, show (h + N - s + 1) + (p - h) = (N - s) + (p + 1) by omega]
    rw [show (-(h : ℤ) - ((p - h : ℕ) : ℤ)) = -(p : ℤ) by omega, epsSeriesFromBeta_neg β hps,
      show N + 1 - s + h = h + N - s + 1 by omega, Finset.mul_sum, Finset.mul_sum]
    conv_rhs => rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [rhoNormCoeff_whGammaRatio_rel p l N s, map_mul, map_mul,
      show algebraMap ℚ R c = algebraMap ℚ R ((-1 : ℚ) ^ (N - s)) *
        algebraMap ℚ R (gammaHalfShiftRatio ((s : ℤ) - (N : ℤ))) by simp [c]]
    calc _ = ((-1 : R) ^ (h + N - s + 1) * (-1 : R) ^ (p - h)) *
        algebraMap ℚ R (gammaHalfShiftRatio ((s : ℤ) - (N : ℤ))) *
        (rInv (p - h) * r (h + N - s + 1) * algebraMap ℚ R (whGammaRatio p N s) *
          (algebraMap ℚ R ((ascPochhammer ℚ (p + l)).eval ((l : ℚ) - 1 / 2) /
            (((p + l).factorial : ℚ) * (2 : ℚ) ^ (p + 2 * l))) * β l (s - p - l))) := by ring
      _ = _ := by rw [hpow]; ring
  rw [hlhs, hrhs]
  exact ⟨fun heq ↦ by simpa only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc_ne, map_one,
    one_mul] using congrArg (algebraMap ℚ R c⁻¹ * ·) heq, fun heq ↦ by rw [heq]⟩

theorem whEqn_iff_whSystem {R : Type*} [CommRing R] [Algebra ℚ R]
    {r rInv : ℕ → R} (hinv : PowerSeries.mk r * PowerSeries.mk rInv = 1) (β : ℕ → ℕ → R) :
    SatisfiesWhEqn r rInv (epsSeriesFromBeta β) ↔
      ∀ N (s : Fin (N + 1)), ∑ j : Fin (s.1 + 1),
          algebraMap ℚ R (whMatrix N s ⟨j.1, by omega⟩) * β (N + 1 - j.1) j.1 =
        whRHSWith r rInv β N s.1 := by
  refine ⟨fun hwh N s ↦ (whEqn_pointwise_iff_whSystem r rInv β (Nat.lt_succ_iff.mp s.2)).mp
      (hwh s.1 ((N + 1 : ℤ) - (s.1 : ℤ))), fun hsys s m ↦ ?_⟩
  by_cases hm : m ≤ 0
  · exact satisfiesWhEqn_of_le_zero hinv (fun _ _ hlt ↦ epsSeriesFromBeta_eq_zero_of_lt β hlt) s hm
  · set N : ℕ := s + m.toNat - 1; have hsN : s ≤ N := by omega
    rw [show m = (N + 1 : ℤ) - (s : ℤ) by omega]
    exact (whEqn_pointwise_iff_whSystem r rInv β hsN).mpr (hsys N ⟨s, Nat.lt_succ_of_le hsN⟩)

/-! ### 3. Parameterized Wiener–Hopf Recursion and Proposition 1 -/

/-- Parameterized recursive solution $\beta_{\frac{1}{2}-l,\,l-j}$ to `\eqref{WH_iteration}`
with boundary series `(r, rInv)`. -/
noncomputable def whBetaWith {R : Type*} [CommRing R] [Algebra ℚ R]
    (r rInv : ℕ → R) (l j : ℕ) : R :=
  match l, j with
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | l' + 1, j =>
    let N := l' + j
    ∑ s : Fin (N + 1), algebraMap ℚ R (whMatrixInv N ⟨j, by omega⟩ s) *
      whRHSWith r rInv (fun a b ↦ if _ : a + b ≤ N then whBetaWith r rInv a b else 0) N s.1
termination_by l + j
decreasing_by omega

@[simp] theorem whBetaWith_zero_zero {R : Type*} [CommRing R] [Algebra ℚ R] (r rInv : ℕ → R) :
    whBetaWith r rInv 0 0 = 1 := by rw [whBetaWith]
@[simp] theorem whBetaWith_zero_succ {R : Type*} [CommRing R] [Algebra ℚ R] (r rInv : ℕ → R)
    (j : ℕ) : whBetaWith r rInv 0 (j + 1) = 0 := by rw [whBetaWith]

theorem whBetaWith_succ {R : Type*} [CommRing R] [Algebra ℚ R] (r rInv : ℕ → R) (l j : ℕ) :
    whBetaWith r rInv (l + 1) j = ∑ s : Fin (l + j + 1),
      algebraMap ℚ R (whMatrixInv (l + j) ⟨j, by omega⟩ s) *
        whRHSWith r rInv (whBetaWith r rInv) (l + j) s.1 := by
  rw [whBetaWith]
  exact Finset.sum_congr rfl fun s _ ↦ congrArg _ (whRHSWith_congr r rInv fun a b hab ↦
    dite_eq_left_iff.mpr fun h ↦ absurd (hab.trans (Nat.lt_succ_iff.mp s.2)) h)

theorem whBetaWith_eq_sum_of_add_eq {R : Type*} [CommRing R] [Algebra ℚ R]
    (r rInv : ℕ → R) {l j N : ℕ} (hl : 1 ≤ l) (hN : l + j = N + 1) :
    whBetaWith r rInv l j = ∑ s : Fin (N + 1),
      algebraMap ℚ R (whMatrixInv N ⟨j, by omega⟩ s) *
        whRHSWith r rInv (whBetaWith r rInv) N s.1 := by
  obtain ⟨l', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  obtain rfl : N = l' + j := by omega
  exact whBetaWith_succ r rInv l' j

theorem whBetaWith_def {R : Type*} [CommRing R] [Algebra ℚ R] (r rInv : ℕ → R) (l j : ℕ) :
    whBetaWith r rInv l j = match l, j with
      | 0, 0 => 1 | 0, _ + 1 => 0
      | l' + 1, j => ∑ s : Fin (l' + j + 1),
          algebraMap ℚ R (whMatrixInv (l' + j) ⟨j, by omega⟩ s) *
            whRHSWith r rInv (whBetaWith r rInv) (l' + j) s.1 := by
  cases l with | zero => cases j <;> simp | succ l' => exact whBetaWith_succ r rInv l' j

private lemma whMatrix_map_mul_whMatrixInv_map {R : Type*} [CommRing R] [Algebra ℚ R] (N : ℕ) :
    (whMatrix N).map (algebraMap ℚ R) * (whMatrixInv N).map (algebraMap ℚ R) = 1 := by
  rw [← Matrix.map_mul, whMatrix_mul_whMatrixInv, Matrix.map_one _ (map_zero _) (map_one _)]

private lemma whMatrixInv_map_mul_whMatrix_map {R : Type*} [CommRing R] [Algebra ℚ R] (N : ℕ) :
    (whMatrixInv N).map (algebraMap ℚ R) * (whMatrix N).map (algebraMap ℚ R) = 1 := by
  rw [← Matrix.map_mul, whMatrixInv_mul_whMatrix, Matrix.map_one _ (map_zero _) (map_one _)]

private lemma whMatrix_map_mulVec_eq_sum {R : Type*} [CommRing R] [Algebra ℚ R]
    (N : ℕ) (x : ℕ → ℕ → R) (s : Fin (N + 1)) :
    ((whMatrix N).map (algebraMap ℚ R) *ᵥ fun j : Fin (N + 1) ↦ x (N + 1 - j.1) j.1) s =
      ∑ j : Fin (s.1 + 1),
        algebraMap ℚ R (whMatrix N s ⟨j.1, by omega⟩) * x (N + 1 - j.1) j.1 := by
  have hsN : s.1 ≤ N := Nat.lt_succ_iff.mp s.2
  have hsplit := Finset.sum_range_add (fun j ↦ if hj : j < N + 1 then
      (whMatrix N).map (algebraMap ℚ R) s ⟨j, hj⟩ * x (N + 1 - j) j else 0) (s.1 + 1) (N - s.1)
  rw [show (s.1 + 1) + (N - s.1) = N + 1 by omega] at hsplit
  have htail : (∑ k ∈ Finset.range (N - s.1), if hj : s.1 + 1 + k < N + 1 then
      (whMatrix N).map (algebraMap ℚ R) s ⟨s.1 + 1 + k, hj⟩ * x (N + 1 - (s.1 + 1 + k))
        (s.1 + 1 + k) else 0) = 0 := Finset.sum_eq_zero fun k hk ↦ by
    have hklt : s.1 + 1 + k < N + 1 := by have := Finset.mem_range.mp hk; omega
    simp only [hklt, ↓reduceDIte, Matrix.map_apply]
    rw [whMatrix_apply_of_gt (show s.1 < (⟨s.1 + 1 + k, hklt⟩ : Fin (N + 1)).1 by dsimp; omega),
      map_zero, zero_mul]
  rw [Matrix.mulVec, dotProduct, sum_fin_eq_sum_range_lt (fun j hj ↦
      (whMatrix N).map (algebraMap ℚ R) s ⟨j, hj⟩ * x (N + 1 - j) j),
    hsplit, htail, add_zero, sum_fin_eq_sum_range_lt (fun j hj ↦
      algebraMap ℚ R (whMatrix N s ⟨j, by omega⟩) * x (N + 1 - j) j)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjlt : j < s.1 + 1 := Finset.mem_range.mp hj; have hjN : j < N + 1 := by omega
  simp only [hjlt, hjN, ↓reduceDIte, Matrix.map_apply]

theorem whBetaWith_mulVec_system {R : Type*} [CommRing R] [Algebra ℚ R]
    (r rInv : ℕ → R) (N : ℕ) (s : Fin (N + 1)) :
    ((whMatrix N).map (algebraMap ℚ R) *ᵥ
        fun j : Fin (N + 1) ↦ whBetaWith r rInv (N + 1 - j.1) j.1) s =
      whRHSWith r rInv (whBetaWith r rInv) N s.1 := by
  have hx : (fun j : Fin (N + 1) ↦ whBetaWith r rInv (N + 1 - j.1) j.1) =
      (whMatrixInv N).map (algebraMap ℚ R) *ᵥ
        fun t : Fin (N + 1) ↦ whRHSWith r rInv (whBetaWith r rInv) N t.1 := by
    ext j; have hj : j.1 ≤ N := Nat.lt_succ_iff.mp j.2
    rw [whBetaWith_eq_sum_of_add_eq r rInv (by omega : 1 ≤ N + 1 - j.1)
      (by omega : N + 1 - j.1 + j.1 = N + 1), Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun t _ ↦ by simp [Matrix.map_apply]
  rw [hx, Matrix.mulVec_mulVec, whMatrix_map_mul_whMatrixInv_map, Matrix.one_mulVec]

theorem whBetaWith_system {R : Type*} [CommRing R] [Algebra ℚ R]
    (r rInv : ℕ → R) (N : ℕ) (s : Fin (N + 1)) :
    ∑ j : Fin (s.1 + 1),
        algebraMap ℚ R (whMatrix N s ⟨j.1, by omega⟩) * whBetaWith r rInv (N + 1 - j.1) j.1 =
      whRHSWith r rInv (whBetaWith r rInv) N s.1 := by
  rw [← whMatrix_map_mulVec_eq_sum]; exact whBetaWith_mulVec_system r rInv N s

theorem whBetaWith_unique {R : Type*} [CommRing R] [Algebra ℚ R]
    (r rInv : ℕ → R) {β : ℕ → ℕ → R} (h00 : β 0 0 = 1) (h0s : ∀ j, β 0 (j + 1) = 0)
    (hsys : ∀ N (s : Fin (N + 1)), ∑ j : Fin (s.1 + 1),
        algebraMap ℚ R (whMatrix N s ⟨j.1, by omega⟩) * β (N + 1 - j.1) j.1 =
        whRHSWith r rInv β N s.1) :
    ∀ l j, β l j = whBetaWith r rInv l j := by
  have hmain : ∀ n l j, l + j = n → β l j = whBetaWith r rInv l j := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro l j hlj
      cases l with
      | zero =>
        cases j with
        | zero => rw [h00, whBetaWith_zero_zero] | succ k => rw [h0s k, whBetaWith_zero_succ]
      | succ l' =>
        set N := l' + j
        have hvec : (whMatrix N).map (algebraMap ℚ R) *ᵥ
            (fun k : Fin (N + 1) ↦ β (N + 1 - k.1) k.1) =
            fun s : Fin (N + 1) ↦ whRHSWith r rInv (whBetaWith r rInv) N s.1 := by
          ext s; rw [whMatrix_map_mulVec_eq_sum, hsys N s]
          exact whRHSWith_congr r rInv fun a b hab ↦ ih (a + b) (by omega) a b rfl
        have hmul := congrArg ((whMatrixInv N).map (algebraMap ℚ R) *ᵥ ·) hvec
        rw [Matrix.mulVec_mulVec, whMatrixInv_map_mul_whMatrix_map, Matrix.one_mulVec] at hmul
        have hj := congrFun hmul ⟨j, by omega⟩
        dsimp only at hj; rw [show N + 1 - j = l' + 1 by omega] at hj
        rw [hj, whBetaWith_succ, Matrix.mulVec, dotProduct]
        exact Finset.sum_congr rfl fun s _ ↦ by dsimp only [N]; simp [Matrix.map_apply]
  exact fun l j ↦ hmain (l + j) l j rfl

private lemma ringHom_algebraMap_rat {R S : Type*} [CommRing R] [Algebra ℚ R]
    [CommRing S] [Algebra ℚ S] (f : R →+* S) (q : ℚ) :
    f (algebraMap ℚ R q) = algebraMap ℚ S q :=
  RingHom.congr_fun (Subsingleton.elim (f.comp (algebraMap ℚ R)) (algebraMap ℚ S)) q

theorem map_whBetaWith {R S : Type*} [CommRing R] [Algebra ℚ R]
    [CommRing S] [Algebra ℚ S] (f : R →+* S) (r rInv : ℕ → R) (l j : ℕ) :
    f (whBetaWith r rInv l j) = whBetaWith (fun n ↦ f (r n)) (fun n ↦ f (rInv n)) l j := by
  have hmain : ∀ n l j, l + j = n →
      f (whBetaWith r rInv l j) = whBetaWith (fun n ↦ f (r n)) (fun n ↦ f (rInv n)) l j := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro l j hlj
      cases l with
      | zero => cases j <;> simp
      | succ l' =>
        rw [whBetaWith_succ, whBetaWith_succ, map_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [map_mul, ringHom_algebraMap_rat, whRHSWith_apply, whRHSWith_apply, map_sum]
        congr 1; refine Finset.sum_congr rfl fun h _ ↦ ?_; rw [map_sum]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        rw [map_mul, map_mul, map_mul, map_mul, map_pow, map_neg, map_one, ringHom_algebraMap_rat,
          map_sum]
        congr 1; refine Finset.sum_congr rfl fun a ha ↦ ?_
        rw [map_mul, ringHom_algebraMap_rat]
        have hps : p ≤ s.1 := (Finset.mem_Icc.mp hp).2
        have has : a ≤ s.1 - p := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        have hsN : s.1 ≤ l' + j := Nat.lt_succ_iff.mp s.2
        rw [ih (s.1 - p) (by omega) a (s.1 - p - a) (by omega)]
  exact hmain (l + j) l j rfl

theorem satisfiesWhEqn_epsSeriesFromBeta_whBetaWith {R : Type*} [CommRing R] [Algebra ℚ R]
    {r rInv : ℕ → R} (hinv : PowerSeries.mk r * PowerSeries.mk rInv = 1) :
    SatisfiesWhEqn r rInv (epsSeriesFromBeta (whBetaWith r rInv)) :=
  (whEqn_iff_whSystem hinv _).mpr (whBetaWith_system r rInv)

/-- Symbolic $\beta_{\frac{1}{2}-l, l-j}$ coefficients generated from $R_+(X)$. -/
noncomputable def symBeta (l j : ℕ) : ZetaPoly := whBetaWith symRCoeff symRInvCoeff l j
theorem symBeta_def : symBeta = whBetaWith symRCoeff symRInvCoeff := by rfl
theorem symBeta_apply (l j : ℕ) : symBeta l j = whBetaWith symRCoeff symRInvCoeff l j := by rfl
@[simp] theorem symBeta_zero_zero : symBeta 0 0 = 1 := whBetaWith_zero_zero _ _
@[simp] theorem symBeta_zero_succ (j : ℕ) : symBeta 0 (j + 1) = 0 := whBetaWith_zero_succ _ _ j

/-- Real numerical $\beta_{\frac{1}{2}-l, l-j}$ coefficients. -/
noncomputable def whBeta (l j : ℕ) : ℝ := zetaEval (symBeta l j)
theorem whBeta_def : whBeta = fun l j ↦ zetaEval (symBeta l j) := by rfl
theorem whBeta_apply (l j : ℕ) : whBeta l j = zetaEval (symBeta l j) := by rfl
@[simp] theorem whBeta_zero_zero : whBeta 0 0 = 1 := by simp [whBeta_apply]
@[simp] theorem whBeta_zero_succ (j : ℕ) : whBeta 0 (j + 1) = 0 := by simp [whBeta_apply]

/-- Symbolic $\tilde\beta_{\frac{1}{2}-l, l-j}$ coefficients from $e^{ip\log 2} V(p)$. -/
noncomputable def symBetaTilde (l j : ℕ) : ZetaPoly :=
  whBetaWith symExpVLogTwoCoeff symExpVLogTwoInvCoeff l j
theorem symBetaTilde_def :
    symBetaTilde = whBetaWith symExpVLogTwoCoeff symExpVLogTwoInvCoeff := by rfl
theorem symBetaTilde_apply (l j : ℕ) :
    symBetaTilde l j = whBetaWith symExpVLogTwoCoeff symExpVLogTwoInvCoeff l j := by rfl
@[simp] theorem symBetaTilde_zero_zero : symBetaTilde 0 0 = 1 := whBetaWith_zero_zero _ _
@[simp] theorem symBetaTilde_zero_succ (j : ℕ) : symBetaTilde 0 (j + 1) = 0 :=
  whBetaWith_zero_succ _ _ j

/-- Real numerical $\tilde\beta_{\frac{1}{2}-l, l-j}$ coefficients. -/
noncomputable def whBetaTilde (l j : ℕ) : ℝ := zetaEval (symBetaTilde l j)
theorem whBetaTilde_def : whBetaTilde = fun l j ↦ zetaEval (symBetaTilde l j) := by rfl
theorem whBetaTilde_apply (l j : ℕ) : whBetaTilde l j = zetaEval (symBetaTilde l j) := by rfl
@[simp] theorem whBetaTilde_zero_zero : whBetaTilde 0 0 = 1 := by simp [whBetaTilde_apply]
@[simp] theorem whBetaTilde_zero_succ (j : ℕ) : whBetaTilde 0 (j + 1) = 0 := by
  simp [whBetaTilde_apply]

/-- Symbolic $\beta^V_{\frac{1}{2}-l, l-j}$ coefficients generated from $V(p)$. -/
noncomputable def symBetaV (l j : ℕ) : ZetaPoly := whBetaWith symVCoeff symVInvCoeff l j
theorem symBetaV_def : symBetaV = whBetaWith symVCoeff symVInvCoeff := by rfl
theorem symBetaV_apply (l j : ℕ) : symBetaV l j = whBetaWith symVCoeff symVInvCoeff l j := by rfl
@[simp] theorem symBetaV_zero_zero : symBetaV 0 0 = 1 := whBetaWith_zero_zero _ _
@[simp] theorem symBetaV_zero_succ (j : ℕ) : symBetaV 0 (j + 1) = 0 := whBetaWith_zero_succ _ _ j

/-- Real numerical $\beta^V_{\frac{1}{2}-l, l-j}$ coefficients. -/
noncomputable def whBetaV (l j : ℕ) : ℝ := zetaEval (symBetaV l j)
theorem whBetaV_def : whBetaV = fun l j ↦ zetaEval (symBetaV l j) := by rfl
theorem whBetaV_apply (l j : ℕ) : whBetaV l j = zetaEval (symBetaV l j) := by rfl
@[simp] theorem whBetaV_zero_zero : whBetaV 0 0 = 1 := by simp [whBetaV_apply]
@[simp] theorem whBetaV_zero_succ (j : ℕ) : whBetaV 0 (j + 1) = 0 := by simp [whBetaV_apply]

theorem killLogTwo_symBetaTilde (l j : ℕ) : killLogTwo (symBetaTilde l j) = symBetaV l j := by
  rw [symBetaTilde_apply, symBetaV_apply, map_whBetaWith]
  simp_rw [killLogTwo_symExpVLogTwoCoeff, killLogTwo_symExpVLogTwoInvCoeff]

theorem whBeta_eq_whBetaWith_zetaEval (l j : ℕ) : whBeta l j =
    whBetaWith (fun n ↦ zetaEval (symRCoeff n)) (fun n ↦ zetaEval (symRInvCoeff n)) l j := by
  rw [whBeta_apply, symBeta_apply, map_whBetaWith]

private lemma powerSeries_mk_coeff {R : Type*} [CommRing R] (f : R⟦X⟧) :
    PowerSeries.mk (fun n ↦ f.coeff n) = f := by ext n; simp

theorem satisfiesWhEqn_symBeta :
    SatisfiesWhEqn symRCoeff symRInvCoeff (epsSeriesFromBeta symBeta) := by
  rw [symBeta_def]; refine satisfiesWhEqn_epsSeriesFromBeta_whBetaWith ?_
  simpa only [symRCoeff_def, symRInvCoeff_def, powerSeries_mk_coeff] using
    symRSeries_mul_symRInvSeries

theorem satisfiesWhEqn_symBetaTilde :
    SatisfiesWhEqn symExpVLogTwoCoeff symExpVLogTwoInvCoeff (epsSeriesFromBeta symBetaTilde) := by
  rw [symBetaTilde_def]; refine satisfiesWhEqn_epsSeriesFromBeta_whBetaWith ?_
  simpa only [symExpVLogTwoCoeff_def, symExpVLogTwoInvCoeff_def, powerSeries_mk_coeff] using
    symExpVLogTwoSeries_mul_symExpVLogTwoInvSeries

theorem satisfiesWhEqn_symBetaV :
    SatisfiesWhEqn symVCoeff symVInvCoeff (epsSeriesFromBeta symBetaV) := by
  rw [symBetaV_def]; refine satisfiesWhEqn_epsSeriesFromBeta_whBetaWith ?_
  simpa only [symVCoeff_def, symVInvCoeff_def, powerSeries_mk_coeff] using
    symVSeries_mul_symVInvSeries

private lemma isWeightedHomogeneous_sum {σ R : Type*} [CommRing R] {w : σ → ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial σ R) {m : ℕ}
    (hf : ∀ i ∈ s, MvPolynomial.IsWeightedHomogeneous w (f i) m) :
    MvPolynomial.IsWeightedHomogeneous w (∑ i ∈ s, f i) m := by
  classical induction s using Finset.induction_on with
  | empty => simpa using MvPolynomial.isWeightedHomogeneous_zero R w m
  | insert a s has ih =>
    rw [Finset.sum_insert has]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- General uniform transcendentality of the recursive Wiener–Hopf coefficients. -/
theorem isWeightedHomogeneous_whBetaWith {σ : Type*} (w : σ → ℕ)
    {r rInv : ℕ → MvPolynomial σ ℚ} (hr : ∀ n, MvPolynomial.IsWeightedHomogeneous w (r n) n)
    (hrInv : ∀ n, MvPolynomial.IsWeightedHomogeneous w (rInv n) n) (l j : ℕ) :
    MvPolynomial.IsWeightedHomogeneous w (whBetaWith r rInv l j) (l + j) := by
  have hmain : ∀ n l j, l + j = n →
      MvPolynomial.IsWeightedHomogeneous w (whBetaWith r rInv l j) n := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro l j hlj
      cases l with
      | zero => cases j with
        | zero => subst hlj; simpa using MvPolynomial.isWeightedHomogeneous_one ℚ w
        | succ k => rw [whBetaWith_zero_succ]; exact MvPolynomial.isWeightedHomogeneous_zero ℚ w n
      | succ l' =>
        rw [whBetaWith_succ]; refine isWeightedHomogeneous_sum _ _ fun s _ ↦ ?_
        rw [MvPolynomial.algebraMap_eq]; refine MvPolynomial.IsWeightedHomogeneous.C_mul ?_ _
        rw [whRHSWith_apply]
        refine isWeightedHomogeneous_sum _ _ fun h hh ↦ isWeightedHomogeneous_sum _ _ fun p hp ↦ ?_
        have hhs : h ≤ s.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hh)
        obtain ⟨hhp, hps⟩ := Finset.mem_Icc.mp hp
        have hsN : s.1 ≤ l' + j := Nat.lt_succ_iff.mp s.2
        have hinner : MvPolynomial.IsWeightedHomogeneous w (∑ a ∈ Finset.range (s.1 - p + 1),
            algebraMap ℚ (MvPolynomial σ ℚ) ((ascPochhammer ℚ (p + a)).eval ((a : ℚ) - 1 / 2) /
              (((p + a).factorial : ℚ) * (2 : ℚ) ^ (p + 2 * a))) *
            whBetaWith r rInv a (s.1 - p - a)) (s.1 - p) :=
          isWeightedHomogeneous_sum _ _ fun a ha ↦ by
            have has : a ≤ s.1 - p := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
            rw [MvPolynomial.algebraMap_eq]
            exact (ih (s.1 - p) (by omega) a (s.1 - p - a) (by omega)).C_mul _
        have hpow : (-1 : MvPolynomial σ ℚ) ^ (p + 1) * rInv (p - h) *
            r (h + (l' + j) - s.1 + 1) * algebraMap ℚ (MvPolynomial σ ℚ)
              (whGammaRatio p (l' + j) s.1) =
            MvPolynomial.C ((-1 : ℚ) ^ (p + 1) * whGammaRatio p (l' + j) s.1) *
              (rInv (p - h) * r (h + (l' + j) - s.1 + 1)) := by
          rw [MvPolynomial.algebraMap_eq, map_mul, map_pow, map_neg, map_one]; ring
        rw [hpow, mul_assoc]; refine MvPolynomial.IsWeightedHomogeneous.C_mul ?_ _
        have hmul := ((hrInv (p - h)).mul (hr (h + (l' + j) - s.1 + 1))).mul hinner
        rwa [show p - h + (h + (l' + j) - s.1 + 1) + (s.1 - p) = n by omega] at hmul
  exact hmain (l + j) l j rfl

/-- Proposition 1 (`MTDSPCM.tex:245-255`): `symBeta l j` is uniformly transcendental of
weight `l + j`. -/
theorem isWeightedHomogeneous_symBeta (l j : ℕ) :
    MvPolynomial.IsWeightedHomogeneous zetaWeight (symBeta l j) (l + j) :=
  isWeightedHomogeneous_whBetaWith zetaWeight isWeightedHomogeneous_symRCoeff
    isWeightedHomogeneous_symRInvCoeff l j

/-- Proposition 1 (`MTDSPCM.tex:245-255`): `whBeta l j ∈ ℚ[log 2, π², ζ(3), ζ(5), ...]`. -/
theorem whBeta_mem_zetaSubring (l j : ℕ) : whBeta l j ∈ zetaSubring :=
  mem_zetaSubring_iff.mpr ⟨symBeta l j, rfl⟩

/-- Energy-sector uniform transcendentality (`MTDSPCM.tex:255`): `w(β_{-1/2, 1-j}) = j + 1`. -/
theorem isWeightedHomogeneous_symBeta_energy (j : ℕ) :
    MvPolynomial.IsWeightedHomogeneous zetaWeight (symBeta 1 j) (j + 1) := by
  simpa [Nat.add_comm] using isWeightedHomogeneous_symBeta 1 j

theorem isWeightedHomogeneous_symBetaTilde (l j : ℕ) :
    MvPolynomial.IsWeightedHomogeneous zetaWeight (symBetaTilde l j) (l + j) :=
  isWeightedHomogeneous_whBetaWith zetaWeight isWeightedHomogeneous_symExpVLogTwoCoeff
    isWeightedHomogeneous_symExpVLogTwoInvCoeff l j

theorem isWeightedHomogeneous_symBetaV (l j : ℕ) :
    MvPolynomial.IsWeightedHomogeneous zetaWeight (symBetaV l j) (l + j) :=
  isWeightedHomogeneous_whBetaWith zetaWeight isWeightedHomogeneous_symVCoeff
    isWeightedHomogeneous_symVInvCoeff l j

theorem piDeg_symBeta_le (l j : ℕ) : piDeg (symBeta l j) ≤ l + j :=
  piDeg_le_of_isWeightedHomogeneous (isWeightedHomogeneous_symBeta l j)

private theorem degreeOf_whBetaWith_eq_zero (v : ZetaVar) {r rInv : ℕ → ZetaPoly}
    (hr : ∀ n, MvPolynomial.degreeOf v (r n) = 0)
    (hrInv : ∀ n, MvPolynomial.degreeOf v (rInv n) = 0) (l j : ℕ) :
    MvPolynomial.degreeOf v (whBetaWith r rInv l j) = 0 := by
  have hdeg_C (q : ℚ) : MvPolynomial.degreeOf v (algebraMap ℚ ZetaPoly q) = 0 := by
    rw [MvPolynomial.algebraMap_eq, MvPolynomial.degreeOf_C]
  have hdeg_sum {ι : Type} (t : Finset ι) (f : ι → ZetaPoly)
      (hf : ∀ i ∈ t, MvPolynomial.degreeOf v (f i) = 0) :
      MvPolynomial.degreeOf v (∑ i ∈ t, f i) = 0 :=
    Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_sum_le _ t f).trans
      (Finset.sup_le fun i hi ↦ le_of_eq (hf i hi)))
  have hdeg_mul {a b : ZetaPoly} (ha : MvPolynomial.degreeOf v a = 0)
      (hb : MvPolynomial.degreeOf v b = 0) : MvPolynomial.degreeOf v (a * b) = 0 :=
    Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_mul_le v a b).trans (by omega))
  have hmain : ∀ n l j, l + j = n → MvPolynomial.degreeOf v (whBetaWith r rInv l j) = 0 := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro l j hlj
      cases l with
      | zero => cases j <;> simp
      | succ l' =>
        rw [whBetaWith_succ]; refine hdeg_sum _ _ fun s _ ↦ hdeg_mul (hdeg_C _) ?_
        rw [whRHSWith_apply]
        refine hdeg_sum _ _ fun h hh ↦ hdeg_sum _ _ fun p hp ↦ ?_
        have hsN : s.1 ≤ l' + j := Nat.lt_succ_iff.mp s.2
        have hhs : h ≤ s.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hh)
        obtain ⟨hhp, hps⟩ := Finset.mem_Icc.mp hp
        refine hdeg_mul (hdeg_mul (hdeg_mul (hdeg_mul
          (by simpa using hdeg_C ((-1 : ℚ) ^ (p + 1))) (hrInv _)) (hr _)) (hdeg_C _)) ?_
        refine hdeg_sum _ _ fun a ha ↦ hdeg_mul (hdeg_C _) ?_
        have has : a ≤ s.1 - p := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        exact ih (s.1 - p) (by omega) a (s.1 - p - a) (by omega)
  exact hmain (l + j) l j rfl

theorem isPiFree_symBetaTilde (l j : ℕ) : IsPiFree (symBetaTilde l j) :=
  (isPiFree_def _).mpr (degreeOf_whBetaWith_eq_zero .piSq
    (fun n ↦ (isPiFree_def _).mp (isPiFree_symExpVLogTwoCoeff n))
    (fun n ↦ (isPiFree_def _).mp (isPiFree_symExpVLogTwoInvCoeff n)) l j)

theorem isPureOddZeta_symBetaV (l j : ℕ) : IsPureOddZeta (symBetaV l j) := by
  have h1 := fun n ↦ (isPureOddZeta_def _).mp (isPureOddZeta_symVCoeff n)
  have h2 := fun n ↦ (isPureOddZeta_def _).mp (isPureOddZeta_symVInvCoeff n)
  exact (isPureOddZeta_def _).mpr
    ⟨(isPiFree_def _).mpr (degreeOf_whBetaWith_eq_zero .piSq
        (fun n ↦ (isPiFree_def _).mp (h1 n).1) (fun n ↦ (isPiFree_def _).mp (h2 n).1) l j),
      (isLogTwoFree_def _).mpr (degreeOf_whBetaWith_eq_zero .logTwo
        (fun n ↦ (isLogTwoFree_def _).mp (h1 n).2)
        (fun n ↦ (isLogTwoFree_def _).mp (h2 n).2) l j)⟩

theorem whBetaV_mem_oddZetaSubring (l j : ℕ) : whBetaV l j ∈ oddZetaSubring :=
  (isPureOddZeta_symBetaV l j).zetaEval_mem_oddZetaSubring

/-! ### 4. Energy Integral Mode Selection -/

/-- Bulk integral of the leading mode $(b^2 - t^2)^{1/2}$ on $[-b, b]$. -/
theorem integral_sqrt_b_sq_sub_sq (b : ℝ) (hb : 0 < b) :
    ∫ t in (-b)..b, (b ^ 2 - t ^ 2) ^ (1 / 2 : ℝ) = Real.pi * b ^ 2 / 2 := by
  have hscale := intervalIntegral.integral_comp_mul_left (fun t ↦ √(b ^ 2 - t ^ 2)) hb.ne'
    (a := (-1 : ℝ)) (b := 1)
  have hsub : (∫ x in (-1 : ℝ)..1, √(b ^ 2 - (b * x) ^ 2)) = b * (Real.pi / 2) := by
    simp_rw [show ∀ x : ℝ, √(b ^ 2 - (b * x) ^ 2) = b * √(1 - x ^ 2) from fun x ↦ by
      rw [show b ^ 2 - (b * x) ^ 2 = b ^ 2 * (1 - x ^ 2) by ring, Real.sqrt_mul (sq_nonneg b),
        Real.sqrt_sq hb.le]]
    rw [intervalIntegral.integral_const_mul, integral_sqrt_one_sub_sq]
  rw [intervalIntegral.integral_congr fun t _ ↦ (Real.sqrt_eq_rpow (b ^ 2 - t ^ 2)).symm]
  have hres :
      b * ∫ x in (-1 : ℝ)..1, √(b ^ 2 - (b * x) ^ 2) = ∫ t in (-b)..b, √(b ^ 2 - t ^ 2) := by
    rw [hscale, smul_eq_mul, mul_neg, mul_one, ← mul_assoc, mul_inv_cancel₀ hb.ne', one_mul]
  rw [← hres, hsub]; ring

/-- Bulk integral of the subleading mode $(b^2 - t^2)^{-1/2}$ on $[-b, b]$. -/
theorem integral_inv_sqrt_b_sq_sub_sq (b : ℝ) (hb : 0 < b) :
    ∫ t in (-b)..b, (b ^ 2 - t ^ 2) ^ (-(1 / 2 : ℝ)) = Real.pi := by
  have hcongr : ∫ t in (-b)..b, (b ^ 2 - t ^ 2) ^ (-(1 / 2 : ℝ)) =
      ∫ t in (-b)..b, 1 / √((t - (-b)) * (b - t)) :=
    intervalIntegral.integral_congr fun t _ ↦ by
      rw [show (t - (-b)) * (b - t) = b ^ 2 - t ^ 2 by ring, Real.rpow_neg_eq_inv_rpow,
        ← Real.sqrt_eq_rpow, Real.sqrt_inv, one_div]
  rw [hcongr, TauCeti.integral_one_div_sqrt_mul_sub_mul_sub (by linarith)]

/-- Beta-integral evaluation of $\int_{-b}^b (b^2 - t^2)^{1/2 - \nu}\,dt$ for $\nu < 3/2$. -/
theorem integral_b_sq_sub_sq_rpow {b ν : ℝ} (hb : 0 < b) (hν : ν < 3 / 2) :
    ∫ t in (-b)..b, (b ^ 2 - t ^ 2) ^ (1 / 2 - ν) =
      b ^ (2 - 2 * ν) * Real.sqrt Real.pi * Real.Gamma (3 / 2 - ν) / Real.Gamma (2 - ν) := by
  have ha : 0 < 3 / 2 - ν := by linarith
  have hscale :
      b * ∫ x in (-1 : ℝ)..1, (b ^ 2 - (b * x) ^ 2) ^ (1 / 2 - ν) =
        ∫ t in (-b)..b, (b ^ 2 - t ^ 2) ^ (1 / 2 - ν) := by
    simpa [mul_neg, mul_one] using
      intervalIntegral.mul_integral_comp_mul_left
        (f := fun t : ℝ ↦ (b ^ 2 - t ^ 2) ^ (1 / 2 - ν)) (a := (-1 : ℝ)) (b := 1) b
  have hcongr :
      ∫ x in (-1 : ℝ)..1, (b ^ 2 - (b * x) ^ 2) ^ (1 / 2 - ν) =
        ∫ x in (-1 : ℝ)..1, b ^ (1 - 2 * ν) * (1 - x ^ 2) ^ (1 / 2 - ν) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (by norm_num)] at hx
    have hx_sq : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    rw [show b ^ 2 - (b * x) ^ 2 = b ^ 2 * (1 - x ^ 2) by ring,
      Real.mul_rpow (sq_nonneg b) hx_sq, ← Real.rpow_two b, ← Real.rpow_mul hb.le,
      show (2 : ℝ) * (1 / 2 - ν) = 1 - 2 * ν by ring]
  have hbeta :
      ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ (1 / 2 - ν) =
        ProbabilityTheory.beta (1 / 2) (3 / 2 - ν) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    simpa [show (3 / 2 - ν) - 1 = 1 / 2 - ν by ring] using
      TauCeti.integral_Ioo_one_sub_sq_rpow ha
  have hbpow : b * b ^ (1 - 2 * ν) = b ^ (2 - 2 * ν) := by
    calc
      b * b ^ (1 - 2 * ν) = b ^ (1 : ℝ) * b ^ (1 - 2 * ν) := by rw [Real.rpow_one]
      _ = b ^ ((1 : ℝ) + (1 - 2 * ν)) := (Real.rpow_add hb 1 (1 - 2 * ν)).symm
      _ = b ^ (2 - 2 * ν) := by rw [show (1 : ℝ) + (1 - 2 * ν) = 2 - 2 * ν by ring]
  rw [← hscale, hcongr, intervalIntegral.integral_const_mul, hbeta, ProbabilityTheory.beta,
    Real.Gamma_one_half_eq, show (1 / 2 : ℝ) + (3 / 2 - ν) = 2 - ν by ring, ← mul_assoc, hbpow]
  ring

/-- Euler reflection rewriting of the analytic energy mode factor away from integers. -/
theorem analyticEnergyModeFactor_eq_reflection {b ν : ℝ} (hν : ∀ k : ℤ, ν ≠ k) :
    b ^ (2 - 2 * ν) * Real.sqrt Real.pi * Real.Gamma (3 / 2 - ν) / Real.Gamma (2 - ν) =
      b ^ (2 - 2 * ν) * Real.sqrt Real.pi * Real.Gamma (3 / 2 - ν) *
        (Real.sin (Real.pi * (2 - ν)) * Real.Gamma (ν - 1) / Real.pi) := by
  have hsin : Real.sin (Real.pi * (2 - ν)) ≠ 0 := by
    intro h
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp h
    refine hν (2 - k) ?_
    have hk' : (k : ℝ) = 2 - ν := mul_right_cancel₀ Real.pi_ne_zero (by linarith)
    push_cast; linarith
  have hrefl :
      Real.Gamma (2 - ν) * Real.Gamma (ν - 1) = Real.pi / Real.sin (Real.pi * (2 - ν)) := by
    have h := Real.Gamma_mul_Gamma_one_sub (2 - ν)
    rwa [show (1 : ℝ) - (2 - ν) = ν - 1 by ring] at h
  have hinv : (Real.Gamma (2 - ν))⁻¹ =
      Real.sin (Real.pi * (2 - ν)) * Real.Gamma (ν - 1) / Real.pi := by
    have hmul : Real.Gamma (2 - ν) *
        (Real.sin (Real.pi * (2 - ν)) * Real.Gamma (ν - 1) / Real.pi) = 1 := by
      calc
        Real.Gamma (2 - ν) * (Real.sin (Real.pi * (2 - ν)) * Real.Gamma (ν - 1) / Real.pi)
            = Real.Gamma (2 - ν) * Real.Gamma (ν - 1) *
                (Real.sin (Real.pi * (2 - ν)) / Real.pi) := by ring
        _ = (Real.pi / Real.sin (Real.pi * (2 - ν))) *
              (Real.sin (Real.pi * (2 - ν)) / Real.pi) := by rw [hrefl]
        _ = 1 := by field_simp [hsin, Real.pi_ne_zero]
    exact inv_eq_of_mul_eq_one_right hmul
  rw [div_eq_mul_inv, hinv]

/-- Punctured limit of the analytic energy mode factor at integer orders $l \ge 2$. -/
theorem tendsto_analyticEnergyModeFactor_zero {b : ℝ} (hb : 0 < b) {l : ℕ} (hl : 2 ≤ l) :
    Filter.Tendsto
      (fun ν : ℝ ↦
        b ^ (2 - 2 * ν) * Real.sqrt Real.pi * Real.Gamma (3 / 2 - ν) / Real.Gamma (2 - ν))
      (𝓝[≠] (l : ℝ)) (𝓝 0) := by
  let g : ℝ → ℝ := fun ν ↦
    b ^ (2 - 2 * ν) * Real.sqrt Real.pi * Real.Gamma (3 / 2 - ν) *
      (Real.sin (Real.pi * (2 - ν)) * Real.Gamma (ν - 1) / Real.pi)
  have hmem : Metric.ball (l : ℝ) (1 / 2) \ {(l : ℝ)} ∈ 𝓝[≠] (l : ℝ) :=
    Filter.inter_mem_inf (Metric.ball_mem_nhds _ (by norm_num)) (Filter.mem_principal_self _)
  have heq :
      g =ᶠ[𝓝[≠] (l : ℝ)] fun ν : ℝ ↦
        b ^ (2 - 2 * ν) * Real.sqrt Real.pi * Real.Gamma (3 / 2 - ν) / Real.Gamma (2 - ν) := by
    refine Filter.mem_of_superset hmem fun ν hν ↦ ?_
    rcases hν with ⟨hball, hne⟩
    have hν_nonint : ∀ k : ℤ, ν ≠ (k : ℝ) := by
      intro k hk
      have hkl : k ≠ (l : ℤ) := by
        intro heq_int
        apply hne
        rw [hk, heq_int]
        simp
      have hdist : |ν - (l : ℝ)| < 1 / 2 := by
        simpa [Real.dist_eq] using Metric.mem_ball.mp hball
      rcases lt_or_gt_of_ne hkl with hlt | hgt
      · have hle : (k : ℝ) ≤ (l : ℝ) - 1 := by exact_mod_cast (by omega : k ≤ (l : ℤ) - 1)
        linarith [(abs_lt.mp hdist).1]
      · have hge : (l : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (by omega : (l : ℤ) + 1 ≤ k)
        linarith [(abs_lt.mp hdist).2]
    exact (analyticEnergyModeFactor_eq_reflection hν_nonint).symm
  have hGamma1 : ContinuousAt (fun ν : ℝ ↦ Real.Gamma (3 / 2 - ν)) (l : ℝ) := by
    have hdiff : DifferentiableAt ℝ Real.Gamma (3 / 2 - (l : ℝ)) := by
      refine Real.differentiableAt_Gamma fun m hm ↦ ?_
      have h2 : (3 : ℤ) = 2 * ((l : ℤ) - (m : ℤ)) := by
        exact_mod_cast (by linarith : (3 : ℝ) = 2 * ((l : ℝ) - (m : ℝ)))
      omega
    exact hdiff.continuousAt.comp (continuousAt_const.sub continuousAt_id)
  have hGamma2 : ContinuousAt (fun ν : ℝ ↦ Real.Gamma (ν - 1)) (l : ℝ) := by
    have hdiff : DifferentiableAt ℝ Real.Gamma ((l : ℝ) - 1) := by
      refine Real.differentiableAt_Gamma fun m hm ↦ ?_
      have hpos : (0 : ℝ) < (l : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
        linarith
      linarith [Nat.cast_nonneg (α := ℝ) m]
    exact hdiff.continuousAt.comp (f := fun ν : ℝ ↦ ν - 1)
      (continuousAt_id.sub continuousAt_const)
  have hpow : ContinuousAt (fun ν : ℝ ↦ b ^ (2 - 2 * ν)) (l : ℝ) :=
    (Real.continuous_const_rpow hb.ne').continuousAt.comp
      (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))
  have hsin : ContinuousAt (fun ν : ℝ ↦ Real.sin (Real.pi * (2 - ν))) (l : ℝ) :=
    Real.continuous_sin.continuousAt.comp
      (continuousAt_const.mul (continuousAt_const.sub continuousAt_id))
  have hg_cont : ContinuousAt g (l : ℝ) :=
    ((hpow.mul continuousAt_const).mul hGamma1).mul ((hsin.mul hGamma2).div_const Real.pi)
  have hg_zero : g (l : ℝ) = 0 := by
    have hsin_zero : Real.sin (Real.pi * (2 - (l : ℝ))) = 0 := by
      rw [show Real.pi * (2 - (l : ℝ)) = (((2 - (l : ℤ) : ℤ) : ℝ) * Real.pi) by push_cast; ring]
      exact Real.sin_int_mul_pi (2 - (l : ℤ))
    dsimp only [g]
    rw [hsin_zero, zero_mul, zero_div, mul_zero]
  have htend_g : Filter.Tendsto g (𝓝[≠] (l : ℝ)) (𝓝 0) := by
    rw [← hg_zero]
    exact hg_cont.tendsto.mono_left nhdsWithin_le_nhds
  exact htend_g.congr' heq

/-- Energy-expansion coefficient $c_{j+1} = 2 \beta_{-\frac{1}{2}, 1-j}$
(`MTDSPCM.tex:169, 338`). -/
def energyCoeff {R : Type*} [Semiring R] (β : ℕ → ℕ → R) (j : ℕ) : R := 2 * β 1 j
theorem energyCoeff_def {R : Type*} [Semiring R] (β : ℕ → ℕ → R) :
    energyCoeff β = fun j ↦ 2 * β 1 j := by rfl
@[simp] theorem energyCoeff_apply {R : Type*} [Semiring R] (β : ℕ → ℕ → R) (j : ℕ) :
    energyCoeff β j = 2 * β 1 j := by rfl

/-- Truncated large-$b$ vacuum energy expansion `\eqref{energy}` (`MTDSPCM.tex:169`). -/
noncomputable def energyPartialSum (b : ℝ) (N : ℕ) : ℝ :=
  b ^ 2 / (8 * Real.pi ^ 2) * (1 + 2 * ∑ j ∈ Finset.range N, whBeta 1 j * b ^ (-(j : ℤ) - 1))
theorem energyPartialSum_def : energyPartialSum = fun (b : ℝ) (N : ℕ) ↦
    b ^ 2 / (8 * Real.pi ^ 2) *
      (1 + 2 * ∑ j ∈ Finset.range N, whBeta 1 j * b ^ (-(j : ℤ) - 1)) := by rfl
@[simp] theorem energyPartialSum_apply (b : ℝ) (N : ℕ) : energyPartialSum b N =
    b ^ 2 / (8 * Real.pi ^ 2) *
      (1 + 2 * ∑ j ∈ Finset.range N, whBeta 1 j * b ^ (-(j : ℤ) - 1)) := by rfl

/-- Mode-selection identity equating `\eqref{DSenergy}` restricted to $(b^2 - t^2)^{\pm 1/2}$
with `\eqref{energy}` (`MTDSPCM.tex:131-133, 167-170`). -/
theorem energyPartialSum_eq_integral (b : ℝ) (hb : 0 < b) (N : ℕ) :
    energyPartialSum b N = (4 * Real.pi ^ 3)⁻¹ *
      (whBeta 0 0 * (∫ t in (-b)..b, (b ^ 2 - t ^ 2) ^ (1 / 2 : ℝ)) +
        ∑ j ∈ Finset.range N, whBeta 1 j * b ^ (1 - (j : ℤ)) *
          (∫ t in (-b)..b, (b ^ 2 - t ^ 2) ^ (-(1 / 2 : ℝ)))) := by
  rw [energyPartialSum_apply, whBeta_zero_zero, one_mul,
    integral_sqrt_b_sq_sub_sq b hb, integral_inv_sqrt_b_sq_sub_sq b hb]
  have hbpow (j : ℕ) : b ^ (1 - (j : ℤ)) = b ^ 2 * b ^ (-(j : ℤ) - 1) := by
    rw [← zpow_natCast b 2, ← zpow_add₀ hb.ne']; congr 1; omega
  have hsum : (∑ j ∈ Finset.range N, whBeta 1 j * b ^ (1 - (j : ℤ)) * Real.pi) =
      (Real.pi * b ^ 2 / 2) * (2 * ∑ j ∈ Finset.range N, whBeta 1 j * b ^ (-(j : ℤ) - 1)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hbpow j]; ring
  rw [hsum, ← mul_one_add, ← mul_assoc]; congr 1; field_simp [Real.pi_ne_zero]; norm_num

end Papers.arxiv_2606_09972
