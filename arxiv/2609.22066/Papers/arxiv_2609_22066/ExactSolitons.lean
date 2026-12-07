module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Pazarci, Nadir Ghazanfari, Ilmar
   Gahramanov, "Generalized Hamiltonian formalism for spatially nonlocal nonlinear differential
   equations", arXiv:2609.22066 (v1), https://arxiv.org/abs/2609.22066. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Schwartz
public import Papers.arxiv_2609_22066.JetSpaces

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Basic
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Exact Hyperbolic-Secant Solitons and Non-Symmetric Schwartz Test Witnesses

This module constructs smooth Schwartz-class hyperbolic-secant soliton profiles, exact complex and
two-component real soliton solutions for the Ablowitz–Musslimani (AM), LN1, and LN2 spatially
nonlocal nonlinear Schrödinger equations, and non-parity-symmetric Hermite–Schwartz test fields
for Sections 3–5 of Pazarci, Ghazanfari, and Gahramanov (`arXiv:2609.22066v1`).

## Main declarations

* `Papers.arxiv_2609_22066.sech`, `Papers.arxiv_2609_22066.sechSchwartz`: hyperbolic secant
  on `ℝ`, smoothness, derivatives, exponential tail bounds, Schwartz-space membership, and
  positive `L^p` integrals.
* `Papers.arxiv_2609_22066.sechSoliton`, `Papers.arxiv_2609_22066.sechSolitonRealField`: exact
  parity-even standing-wave soliton `sech(x) e^{-i t}` and its two-component real field
  `(sech(x) cos t, -sech(x) sin t)`, with space/time derivatives and verification of the focusing
  AM (`σ = -1`), LN1, and LN2 equations.
* `Papers.arxiv_2609_22066.asymSchwartz`, `Papers.arxiv_2609_22066.asymField`:
  non-parity-symmetric Schwartz test function `ψ_0 + ψ_1` built from `TauCeti.hermiteSchwartzMap`
  and its two-component field witness separating local and spatially reflected densities.

## Source correspondence

Supports the concrete field decompositions, equations of motion, and parity-symmetry analyses of
Sections 3–5 of `article_arxiv.tex` (`arXiv:2609.22066v1`):

* Section 3 (Eqs. (17), (21), (23)–(24)): `sechSoliton`, `sechSolitonRealField`,
  `sechSoliton_nls_identity`, `sechSoliton_am_solution`, `sechSolitonRealField_eom_first`,
  `sechSolitonRealField_eom_second`.
* Section 4 (Eqs. (59), (63)–(64)): `sechSoliton_ln1_solution`, `asymSchwartz`, `asymField`.
* Section 5 (Eqs. (77), (80)–(81), (93)): `sechSoliton_ln2_solution`,
  `asymSchwartz_sq_neg_ne`, `asymField_normSq_neg_ne`, `integral_asymSchwartz_sq_ne_reflected`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff SchwartzMap

namespace Papers.arxiv_2609_22066

/-! ### Hyperbolic Secant and Schwartz Membership -/

/-- The hyperbolic secant function `sech x = (cosh x)⁻¹` on `ℝ`. -/
def sech (x : ℝ) : ℝ := (Real.cosh x)⁻¹

theorem sech_def (x : ℝ) : sech x = (Real.cosh x)⁻¹ := (rfl)

@[simp] theorem sech_neg (x : ℝ) : sech (-x) = sech x := by simp only [sech_def, Real.cosh_neg]

theorem sech_pos (x : ℝ) : 0 < sech x := inv_pos.mpr (Real.cosh_pos x)
theorem sech_nonneg (x : ℝ) : 0 ≤ sech x := (sech_pos x).le
theorem sech_ne_zero (x : ℝ) : sech x ≠ 0 := (sech_pos x).ne'

@[simp] theorem sech_zero : sech 0 = 1 := by simp [sech_def]

/-- `sech x ≤ 1` for all `x : ℝ`. -/
theorem sech_le_one (x : ℝ) : sech x ≤ 1 := by
  have hc : 1 ≤ Real.cosh x := by
    nlinarith [Real.cosh_sq_sub_sinh_sq x, Real.cosh_pos x, sq_nonneg (Real.sinh x)]
  exact inv_le_one_of_one_le₀ hc

/-- Exponential decay bound `sech x ≤ 2 * exp (-|x|)`. -/
theorem sech_le_two_mul_exp_neg_abs (x : ℝ) : sech x ≤ 2 * Real.exp (-|x|) := by
  have hexp : Real.exp |x| ≤ 2 * Real.cosh x := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx, Real.cosh_eq]; linarith [Real.exp_pos (-x)]
    · rw [abs_of_nonpos hx, Real.cosh_eq]; linarith [Real.exp_pos x]
  have hinv : (2 * Real.cosh x)⁻¹ ≤ (Real.exp |x|)⁻¹ := inv_anti₀ (Real.exp_pos |x|) hexp
  rw [mul_inv, ← sech_def, ← Real.exp_neg] at hinv
  linarith

/-- Hyperbolic identity `1 - tanh² x = sech² x`. -/
theorem one_sub_tanh_sq_eq_sech_sq (x : ℝ) : 1 - Real.tanh x ^ 2 = sech x ^ 2 := by
  rw [Real.one_sub_tanh_sq, sech_def, one_div, inv_pow]

/-- `sech` is `C^∞`-smooth on `ℝ`. -/
theorem contDiff_sech : ContDiff ℝ ∞ sech :=
  Real.contDiff_cosh.inv fun x ↦ (Real.cosh_pos x).ne'

/-- First derivative of `sech` at `x`: `(sech)'(x) = -sech x * tanh x`. -/
theorem hasDerivAt_sech (x : ℝ) : HasDerivAt sech (-sech x * Real.tanh x) x := by
  have h : HasDerivAt (fun y : ℝ ↦ (Real.cosh y)⁻¹) (-Real.tanh x * (Real.cosh x)⁻¹) x :=
    Real.hasDerivAt_inv_cosh x
  change HasDerivAt sech (-Real.tanh x * sech x) x at h
  convert h using 1
  ring

@[simp] theorem deriv_sech (x : ℝ) : deriv sech x = -sech x * Real.tanh x :=
  (hasDerivAt_sech x).deriv

/-- First derivative of `Real.tanh` at `x`: `(tanh)'(x) = sech² x`. -/
theorem hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh (sech x ^ 2) x := by
  convert Real.hasDerivAt_tanh x using 1
  simp only [sech_def, one_div, inv_pow]

theorem deriv_tanh (x : ℝ) : deriv Real.tanh x = sech x ^ 2 :=
  (hasDerivAt_tanh x).deriv

private lemma hasDerivAt_neg_sech_mul_tanh (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ -sech y * Real.tanh y) (sech x - 2 * sech x ^ 3) x := by
  have heq : -(-sech x * Real.tanh x) * Real.tanh x + -sech x * sech x ^ 2 =
      sech x - 2 * sech x ^ 3 := by
    have hsq : Real.tanh x ^ 2 = 1 - sech x ^ 2 := by linarith [one_sub_tanh_sq_eq_sech_sq x]
    calc
      -(-sech x * Real.tanh x) * Real.tanh x + -sech x * sech x ^ 2
          = sech x * Real.tanh x ^ 2 - sech x ^ 3 := by ring
      _ = sech x * (1 - sech x ^ 2) - sech x ^ 3 := by rw [hsq]
      _ = sech x - 2 * sech x ^ 3 := by ring
  rw [← heq]
  exact (hasDerivAt_sech x).neg.mul (hasDerivAt_tanh x)

/-- Second derivative of `sech`: `(sech)''(x) = sech x - 2 * sech³ x`. -/
theorem second_deriv_sech (x : ℝ) : iteratedDeriv 2 sech x = sech x - 2 * sech x ^ 3 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ', iteratedDeriv_one]
  rw [show deriv sech = fun y : ℝ ↦ -sech y * Real.tanh y from funext deriv_sech]
  exact (hasDerivAt_neg_sech_mul_tanh x).deriv

private inductive IsSechComb : (ℝ → ℝ) → Prop
  | monomial (a b : ℕ) (hb : 1 ≤ b) : IsSechComb (fun x ↦ Real.tanh x ^ a * sech x ^ b)
  | smul (c : ℝ) {f : ℝ → ℝ} (hf : IsSechComb f) : IsSechComb (fun x ↦ c * f x)
  | add {f g : ℝ → ℝ} (hf : IsSechComb f) (hg : IsSechComb g) : IsSechComb (fun x ↦ f x + g x)

private lemma IsSechComb.contDiff {f : ℝ → ℝ} (hf : IsSechComb f) : ContDiff ℝ ∞ f := by
  induction hf with
  | monomial a b _ => exact (Real.contDiff_tanh.pow a).mul (contDiff_sech.pow b)
  | smul c _ ih => exact contDiff_const.mul ih
  | add _ _ ih1 ih2 => exact ih1.add ih2

private lemma IsSechComb.hasDeriv {f : ℝ → ℝ} (hf : IsSechComb f) : IsSechComb (deriv f) := by
  induction hf with
  | monomial a b hb =>
    have hb_pow : ∀ x : ℝ, sech x ^ (b - 1) * sech x = sech x ^ b := fun x ↦ by
      rw [← pow_succ, Nat.sub_add_cancel hb]
    cases a with
    | zero =>
      have hd : deriv (fun x ↦ Real.tanh x ^ 0 * sech x ^ b) =
          fun x ↦ -(b : ℝ) * (Real.tanh x ^ 1 * sech x ^ b) := by
        ext x
        have hpow : HasDerivAt (fun y : ℝ ↦ sech y ^ b)
            ((b : ℝ) * sech x ^ (b - 1) * (-sech x * Real.tanh x)) x :=
          (hasDerivAt_pow b (sech x)).comp x (hasDerivAt_sech x)
        have h : HasDerivAt (fun y : ℝ ↦ Real.tanh y ^ 0 * sech y ^ b)
            ((b : ℝ) * sech x ^ (b - 1) * (-sech x * Real.tanh x)) x := by
          simpa only [pow_zero, one_mul] using hpow
        rw [h.deriv]
        have hbp := hb_pow x
        calc (b : ℝ) * sech x ^ (b - 1) * (-sech x * Real.tanh x)
            = -(b : ℝ) * (Real.tanh x * (sech x ^ (b - 1) * sech x)) := by ring
          _ = -(b : ℝ) * (Real.tanh x ^ 1 * sech x ^ b) := by rw [hbp, pow_one]
      rw [hd]; exact IsSechComb.smul (-(b : ℝ)) (IsSechComb.monomial 1 b hb)
    | succ a =>
      have hd : deriv (fun x ↦ Real.tanh x ^ (a + 1) * sech x ^ b) =
          fun x ↦ ((a + 1 : ℕ) : ℝ) * (Real.tanh x ^ a * sech x ^ (b + 2)) +
            (-(b : ℝ)) * (Real.tanh x ^ (a + 2) * sech x ^ b) := by
        ext x
        have h1 : HasDerivAt (fun y : ℝ ↦ Real.tanh y ^ (a + 1))
            (((a + 1 : ℕ) : ℝ) * Real.tanh x ^ a * sech x ^ 2) x :=
          (hasDerivAt_pow (a + 1) (Real.tanh x)).comp x (hasDerivAt_tanh x)
        have h2 : HasDerivAt (fun y : ℝ ↦ sech y ^ b)
            ((b : ℝ) * sech x ^ (b - 1) * (-sech x * Real.tanh x)) x :=
          (hasDerivAt_pow b (sech x)).comp x (hasDerivAt_sech x)
        have hmul := (h1.mul h2).deriv
        change deriv (fun y ↦ Real.tanh y ^ (a + 1) * sech y ^ b) x = _ at hmul
        rw [hmul]
        have hbp := hb_pow x
        calc
          ((a + 1 : ℕ) : ℝ) * Real.tanh x ^ a * sech x ^ 2 * sech x ^ b +
              Real.tanh x ^ (a + 1) * ((b : ℝ) * sech x ^ (b - 1) * (-sech x * Real.tanh x))
              = ((a + 1 : ℕ) : ℝ) * (Real.tanh x ^ a * sech x ^ (b + 2)) +
                (-(b : ℝ)) * (Real.tanh x ^ (a + 2) * (sech x ^ (b - 1) * sech x)) := by ring
          _ = ((a + 1 : ℕ) : ℝ) * (Real.tanh x ^ a * sech x ^ (b + 2)) +
                (-(b : ℝ)) * (Real.tanh x ^ (a + 2) * sech x ^ b) := by rw [hbp]
      rw [hd]
      exact IsSechComb.add
        (IsSechComb.smul _ (IsSechComb.monomial a (b + 2) (by omega)))
        (IsSechComb.smul _ (IsSechComb.monomial (a + 2) b hb))
  | @smul c f hf ih =>
    have hd : deriv (fun x ↦ c * f x) = fun x ↦ c * deriv f x :=
      funext fun x ↦ ((hf.contDiff.differentiable (by simp) x).hasDerivAt.const_mul c).deriv
    rw [hd]; exact ih.smul c
  | @add f g hf hg ih1 ih2 =>
    have hd : deriv (fun x ↦ f x + g x) = fun x ↦ deriv f x + deriv g x :=
      funext fun x ↦ deriv_fun_add
        (hf.contDiff.differentiable (by simp) x) (hg.contDiff.differentiable (by simp) x)
    rw [hd]; exact ih1.add ih2

private lemma IsSechComb.exp_bound {f : ℝ → ℝ} (hf : IsSechComb f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |f x| ≤ C * Real.exp (-|x|) := by
  induction hf with
  | monomial a b hb =>
    refine ⟨(2 : ℝ) ^ b, by positivity, fun x ↦ ?_⟩
    have ht : |Real.tanh x| ^ a ≤ 1 := pow_le_one₀ (abs_nonneg _) (Real.abs_tanh_lt_one x).le
    have hs1 : |sech x| ^ b ≤ (2 * Real.exp (-|x|)) ^ b := by
      rw [abs_of_nonneg (sech_nonneg x)]
      exact pow_le_pow_left₀ (sech_nonneg x) (sech_le_two_mul_exp_neg_abs x) b
    have hexp_le : Real.exp (-|x|) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg x))
    have hs2 : Real.exp (-|x|) ^ b ≤ Real.exp (-|x|) :=
      (pow_le_pow_of_le_one (Real.exp_nonneg _) hexp_le hb).trans_eq (pow_one _)
    calc
      |Real.tanh x ^ a * sech x ^ b| = |Real.tanh x| ^ a * |sech x| ^ b := by
        rw [abs_mul, abs_pow, abs_pow]
      _ ≤ 1 * (2 * Real.exp (-|x|)) ^ b := by gcongr
      _ = (2 : ℝ) ^ b * Real.exp (-|x|) ^ b := by ring
      _ ≤ (2 : ℝ) ^ b * Real.exp (-|x|) := by gcongr
  | @smul c f _ ih =>
    rcases ih with ⟨C, hC0, hC⟩
    refine ⟨|c| * C, by positivity, fun x ↦ ?_⟩
    rw [abs_mul]
    calc |c| * |f x| ≤ |c| * (C * Real.exp (-|x|)) := by gcongr; exact hC x
      _ = |c| * C * Real.exp (-|x|) := by ring
  | @add f g _ _ ih1 ih2 =>
    rcases ih1 with ⟨C₁, hC₁, h₁⟩; rcases ih2 with ⟨C₂, hC₂, h₂⟩
    refine ⟨C₁ + C₂, by positivity, fun x ↦ ?_⟩
    calc |f x + g x| ≤ |f x| + |g x| := abs_add_le _ _
      _ ≤ C₁ * Real.exp (-|x|) + C₂ * Real.exp (-|x|) := add_le_add (h₁ x) (h₂ x)
      _ = (C₁ + C₂) * Real.exp (-|x|) := by ring

private lemma isSechComb_iteratedDeriv (k : ℕ) : IsSechComb (iteratedDeriv k sech) := by
  induction k with
  | zero => simpa [iteratedDeriv_zero] using IsSechComb.monomial 0 1 le_rfl
  | succ k ih =>
    have heq : iteratedDeriv (k + 1) sech = deriv (iteratedDeriv k sech) := iteratedDeriv_succ
    rw [heq]; exact ih.hasDeriv

/-- Exponential tail bound for every `k`-th derivative of `sech`. -/
theorem iteratedDeriv_sech_exp_bound (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |iteratedDeriv k sech x| ≤ C * Real.exp (-|x|) :=
  (isSechComb_iteratedDeriv k).exp_bound

/-- Rapid polynomial-weight decay `|x|^m |sech^{(k)}(x)| ≤ C` for all `m, k : ℕ`. -/
theorem iteratedDeriv_sech_decay (m k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |x| ^ m * |iteratedDeriv k sech x| ≤ C := by
  obtain ⟨C₀, hC₀, hbound⟩ := iteratedDeriv_sech_exp_bound k
  refine ⟨C₀ * (m.factorial : ℝ), by positivity, fun x ↦ ?_⟩
  have hfac : |x| ^ m * Real.exp (-|x|) ≤ (m.factorial : ℝ) := by
    have h1 := Real.pow_div_factorial_le_exp (x := |x|) (abs_nonneg x) m
    have hpos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have h2 : |x| ^ m ≤ (m.factorial : ℝ) * Real.exp |x| := by
      have := (div_le_iff₀ hpos).mp h1; linarith
    calc |x| ^ m * Real.exp (-|x|) ≤ (m.factorial : ℝ) * Real.exp |x| * Real.exp (-|x|) := by gcongr
      _ = (m.factorial : ℝ) * (Real.exp |x| * Real.exp (-|x|)) := by ring
      _ = (m.factorial : ℝ) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  calc |x| ^ m * |iteratedDeriv k sech x| ≤ |x| ^ m * (C₀ * Real.exp (-|x|)) := by
        gcongr; exact hbound x
    _ = C₀ * (|x| ^ m * Real.exp (-|x|)) := by ring
    _ ≤ C₀ * (m.factorial : ℝ) := by gcongr

/-- The hyperbolic secant as an element of the real Schwartz space `𝓢(ℝ, ℝ)`. -/
def sechSchwartz : 𝓢(ℝ, ℝ) where
  toFun := sech
  smooth' := contDiff_sech
  decay' m k := by
    obtain ⟨C, _, hC⟩ := iteratedDeriv_sech_decay m k
    refine ⟨C, fun x ↦ ?_⟩
    simpa only [Real.norm_eq_abs, norm_iteratedFDeriv_eq_norm_iteratedDeriv] using hC x

@[simp] theorem sechSchwartz_apply (x : ℝ) : sechSchwartz x = sech x := (rfl)
theorem coe_sechSchwartz : (⇑sechSchwartz : ℝ → ℝ) = sech := (rfl)

/-- `sech` is Bochner integrable on `ℝ`. -/
theorem integrable_sech : Integrable sech := sechSchwartz.integrable

/-- Every power `sech^p` (`1 ≤ p`) is Bochner integrable on `ℝ`. -/
theorem integrable_sech_pow {p : ℕ} (hp : 1 ≤ p) : Integrable (fun x : ℝ ↦ sech x ^ p) := by
  refine integrable_sech.mono' (contDiff_sech.pow p).continuous.aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (sech_nonneg x) p)]
  exact (pow_le_pow_of_le_one (sech_nonneg x) (sech_le_one x) hp).trans_eq (pow_one _)

/-- `sech²` is Bochner integrable on `ℝ`. -/
theorem integrable_sech_sq : Integrable (fun x : ℝ ↦ sech x ^ 2) := integrable_sech_pow (by decide)

/-- `(sech')²` is Bochner integrable on `ℝ`. -/
theorem integrable_deriv_sech_sq : Integrable (fun x : ℝ ↦ deriv sech x ^ 2) := by
  have hcont : Continuous (fun x : ℝ ↦ deriv sech x ^ 2) := by
    rw [show (fun x : ℝ ↦ deriv sech x ^ 2) = fun x : ℝ ↦ (-sech x * Real.tanh x) ^ 2 from
      funext fun x ↦ by rw [deriv_sech]]
    exact (contDiff_sech.continuous.neg.mul Real.continuous_tanh).pow 2
  refine integrable_sech_sq.mono' hcont.aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), deriv_sech]
  have ht : Real.tanh x ^ 2 ≤ 1 := by
    simpa using (pow_le_one₀ (abs_nonneg (Real.tanh x)) (Real.abs_tanh_lt_one x).le :
      |Real.tanh x| ^ 2 ≤ 1)
  calc (-sech x * Real.tanh x) ^ 2 = sech x ^ 2 * Real.tanh x ^ 2 := by ring
    _ ≤ sech x ^ 2 * 1 := by gcongr
    _ = sech x ^ 2 := mul_one _

/-- Positivity of `∫ x, sech x`. -/
theorem integral_sech_pos : 0 < ∫ x : ℝ, sech x :=
  integral_pos_of_integrable_nonneg_ne_zero contDiff_sech.continuous integrable_sech sech_nonneg
    (x := 0) (by simp)

/-- Positivity of `∫ x, sech x ^ p` for `1 ≤ p`. -/
theorem integral_sech_pow_pos {p : ℕ} (hp : 1 ≤ p) : 0 < ∫ x : ℝ, sech x ^ p :=
  integral_pos_of_integrable_nonneg_ne_zero (contDiff_sech.pow p).continuous
    (integrable_sech_pow hp) (fun x ↦ pow_nonneg (sech_nonneg x) p) (x := 0) (by simp)

theorem integral_sech_sq_pos : 0 < ∫ x : ℝ, sech x ^ 2 := integral_sech_pow_pos (by decide)
theorem integral_sech_four_pos : 0 < ∫ x : ℝ, sech x ^ 4 := integral_sech_pow_pos (by decide)

theorem sechSchwartz_ne_zero : sechSchwartz ≠ 0 := by
  intro h; have h0 := DFunLike.congr_fun h 0; simp at h0

/-! ### Exact Complex and Two-Component Real Sech Solitons -/

/-- Exact standing-wave complex soliton `q(x, t) = sech(x) e^{-i t}`. -/
def sechSoliton (x t : ℝ) : ℂ := (sech x : ℂ) * Complex.exp (-Complex.I * t)

theorem sechSoliton_def (x t : ℝ) :
    sechSoliton x t = (sech x : ℂ) * Complex.exp (-Complex.I * t) := (rfl)

private lemma exp_neg_I_mul (t : ℝ) :
    Complex.exp (-Complex.I * (t : ℂ)) = (Real.cos t : ℂ) - (Real.sin t : ℂ) * Complex.I := by
  rw [show -Complex.I * (t : ℂ) = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
  simp [Complex.ofReal_cos, Complex.ofReal_sin, sub_eq_add_neg]

private lemma hasDerivAt_ofReal {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y : ℝ ↦ (f y : ℂ)) (f' : ℂ) x := by
  have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hf
  simpa only [Function.comp_def, Complex.ofRealCLM_apply] using h

/-- Real part of `sechSoliton x t`: `Re(sech(x) e^{-i t}) = sech(x) cos t`. -/
theorem sechSoliton_re (x t : ℝ) : (sechSoliton x t).re = sech x * Real.cos t := by
  rw [sechSoliton_def, Complex.re_ofReal_mul, exp_neg_I_mul]
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

/-- Imaginary part of `sechSoliton x t`: `Im(sech(x) e^{-i t}) = -sech(x) sin t`. -/
theorem sechSoliton_im (x t : ℝ) : (sechSoliton x t).im = -sech x * Real.sin t := by
  rw [sechSoliton_def, Complex.im_ofReal_mul, exp_neg_I_mul]
  simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

@[simp] theorem sechSoliton_neg_x (x t : ℝ) : sechSoliton (-x) t = sechSoliton x t := by
  simp only [sechSoliton_def, sech_neg]

/-- Modulus squared of `sechSoliton x t`: `‖sechSoliton x t‖² = sech² x`. -/
theorem normSq_sechSoliton (x t : ℝ) : ‖sechSoliton x t‖ ^ 2 = sech x ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sechSoliton_re, sechSoliton_im]
  linear_combination sech x ^ 2 * Real.cos_sq_add_sin_sq t

/-- Two-component real field `(φ, ψ) = (sech(x) cos t, -sech(x) sin t)` of `sechSoliton`. -/
def sechSolitonRealField (x t : ℝ) : Fin 2 → ℝ :=
  ![sech x * Real.cos t, -sech x * Real.sin t]

@[simp] theorem sechSolitonRealField_zero (x t : ℝ) :
    sechSolitonRealField x t 0 = sech x * Real.cos t := by simp [sechSolitonRealField]

@[simp] theorem sechSolitonRealField_one (x t : ℝ) :
    sechSolitonRealField x t 1 = -sech x * Real.sin t := by simp [sechSolitonRealField]

@[simp] theorem sechSolitonRealField_neg_x (x t : ℝ) :
    sechSolitonRealField (-x) t = sechSolitonRealField x t := by
  ext i; fin_cases i <;> simp

/-- `sechSolitonRealField` is jointly `C^∞`-smooth on `ℝ × ℝ`. -/
theorem contDiff_sechSolitonRealField : ContDiff ℝ ∞ (Function.uncurry sechSolitonRealField) := by
  refine contDiff_pi' fun i ↦ ?_
  fin_cases i
  · exact (contDiff_sech.comp contDiff_fst).mul (Real.contDiff_cos.comp contDiff_snd)
  · exact ((contDiff_sech.comp contDiff_fst).neg).mul (Real.contDiff_sin.comp contDiff_snd)

/-- Time derivative of `sechSoliton` at `(x, t)`: `∂_t q(x, t) = -i q(x, t)`. -/
theorem hasDerivAt_t_sechSoliton (x t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ sechSoliton x s) (-Complex.I * sechSoliton x t) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ -Complex.I * (s : ℂ)) (-Complex.I) t := by
    simpa using (hasDerivAt_ofReal (hasDerivAt_id t)).const_mul (-Complex.I)
  have h2 := h1.cexp.const_mul (sech x : ℂ)
  rw [show (fun s : ℝ ↦ (sech x : ℂ) * Complex.exp (-Complex.I * (s : ℂ))) =
    fun s : ℝ ↦ sechSoliton x s from rfl] at h2
  convert h2 using 1
  rw [sechSoliton_def]; ring

theorem deriv_t_sechSoliton (x t : ℝ) :
    deriv (fun s : ℝ ↦ sechSoliton x s) t = -Complex.I * sechSoliton x t :=
  (hasDerivAt_t_sechSoliton x t).deriv

/-- First spatial derivative of `sechSoliton`: `∂_x q(x, t) = (-sech x * tanh x) e^{-i t}`. -/
theorem deriv_x_sechSoliton (x t : ℝ) :
    deriv (fun y : ℝ ↦ sechSoliton y t) x =
      (-sech x * Real.tanh x : ℂ) * Complex.exp (-Complex.I * t) := by
  have h := (hasDerivAt_ofReal (hasDerivAt_sech x)).mul_const (Complex.exp (-Complex.I * t))
  rw [show (fun y : ℝ ↦ sechSoliton y t) =
    fun y : ℝ ↦ (sech y : ℂ) * Complex.exp (-Complex.I * t) from rfl, h.deriv]
  push_cast; ring

/-- Second spatial derivative of `sechSoliton`:
`∂_x^2 q(x, t) = (sech x - 2 * sech³ x) e^{-i t}`. -/
theorem iteratedDeriv_two_x_sechSoliton (x t : ℝ) :
    iteratedDeriv 2 (fun y : ℝ ↦ sechSoliton y t) x =
      ((sech x - 2 * sech x ^ 3 : ℝ) : ℂ) * Complex.exp (-Complex.I * t) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ', iteratedDeriv_one]
  have hfun : deriv (fun y : ℝ ↦ sechSoliton y t) =
      fun y : ℝ ↦ (((-sech y * Real.tanh y : ℝ) : ℂ) * Complex.exp (-Complex.I * t)) := by
    ext y; rw [deriv_x_sechSoliton]; push_cast; ring
  rw [hfun]
  exact ((hasDerivAt_ofReal (hasDerivAt_neg_sech_mul_tanh x)).mul_const
    (Complex.exp (-Complex.I * t))).deriv

/-- Exact cubic NLS identity `i q_t - q_{xx} - 2 sech³(x) e^{-i t} = 0` for `sechSoliton`. -/
theorem sechSoliton_nls_identity (x t : ℝ) :
    Complex.I * deriv (fun s : ℝ ↦ sechSoliton x s) t -
      iteratedDeriv 2 (fun y : ℝ ↦ sechSoliton y t) x -
      2 * (sech x ^ 3 : ℂ) * Complex.exp (-Complex.I * t) = 0 := by
  rw [deriv_t_sechSoliton, iteratedDeriv_two_x_sechSoliton, sechSoliton_def]
  push_cast
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination -(sech x : ℂ) * Complex.exp (-Complex.I * t) * hI

private lemma sechSoliton_sq_mul_star (x t : ℝ) :
    sechSoliton x t ^ 2 * star (sechSoliton x t) =
      (sech x ^ 3 : ℂ) * Complex.exp (-Complex.I * t) := by
  rw [sechSoliton_def, RCLike.star_def, map_mul, Complex.conj_ofReal]
  have hexp : Complex.exp (-Complex.I * t) * (starRingEnd ℂ) (Complex.exp (-Complex.I * t)) =
      (1 : ℂ) := by
    rw [← Complex.exp_conj, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal,
      ← Complex.exp_add]
    rw [show -Complex.I * (t : ℂ) + -(-Complex.I) * (t : ℂ) = 0 by ring, Complex.exp_zero]
  calc
    ((sech x : ℂ) * Complex.exp (-Complex.I * t)) ^ 2 *
        ((sech x : ℂ) * (starRingEnd ℂ) (Complex.exp (-Complex.I * t)))
        = (sech x : ℂ) ^ 3 * Complex.exp (-Complex.I * t) *
          (Complex.exp (-Complex.I * t) * (starRingEnd ℂ) (Complex.exp (-Complex.I * t))) := by
          ring
    _ = (sech x ^ 3 : ℂ) * Complex.exp (-Complex.I * t) := by rw [hexp, mul_one]

/-- `sechSoliton` solves the focusing (`σ = -1`) Ablowitz–Musslimani equation. -/
theorem sechSoliton_am_solution (x t : ℝ) :
    Complex.I * deriv (fun s : ℝ ↦ sechSoliton x s) t -
      iteratedDeriv 2 (fun y : ℝ ↦ sechSoliton y t) x +
      2 * (-1 : ℂ) * sechSoliton x t ^ 2 * star (sechSoliton (-x) t) = 0 := by
  rw [sechSoliton_neg_x]
  have h := sechSoliton_nls_identity x t
  have hnl := sechSoliton_sq_mul_star x t
  linear_combination h - 2 * hnl

/-- `sechSoliton` solves the LN1 nonlocal NLS equation. -/
theorem sechSoliton_ln1_solution (x t : ℝ) :
    Complex.I * deriv (fun s : ℝ ↦ sechSoliton x s) t -
      iteratedDeriv 2 (fun y : ℝ ↦ sechSoliton y t) x -
      (1 / 2 : ℂ) * sechSoliton x t ^ 2 * star (sechSoliton (-x) t) -
      (((‖sechSoliton x t‖ ^ 2 + 1 / 2 * ‖sechSoliton (-x) t‖ ^ 2 : ℝ) : ℂ) *
        sechSoliton (-x) t) = 0 := by
  have h := sechSoliton_nls_identity x t
  have hnl := sechSoliton_sq_mul_star x t
  rw [sechSoliton_neg_x, normSq_sechSoliton,
    show (1 / 2 : ℂ) * sechSoliton x t ^ 2 * star (sechSoliton x t) =
      (1 / 2 : ℂ) * (sechSoliton x t ^ 2 * star (sechSoliton x t)) by ring, hnl, sechSoliton_def]
  push_cast
  linear_combination h

/-- `sechSoliton` solves the LN2 nonlocal NLS equation. -/
theorem sechSoliton_ln2_solution (x t : ℝ) :
    Complex.I * deriv (fun s : ℝ ↦ sechSoliton x s) t -
      iteratedDeriv 2 (fun y : ℝ ↦ sechSoliton y t) x -
      (((‖sechSoliton x t‖ ^ 2 + ‖sechSoliton (-x) t‖ ^ 2 : ℝ) : ℂ) * sechSoliton x t) = 0 := by
  have h := sechSoliton_nls_identity x t
  rw [sechSoliton_neg_x, normSq_sechSoliton, sechSoliton_def]
  push_cast
  linear_combination h

/-- Time derivative of the real component `φ(x, t) = sech(x) cos t`. -/
theorem timeDeriv_sechSolitonRealField_zero (x t : ℝ) :
    timeDeriv sechSolitonRealField 0 x t = -sech x * Real.sin t := by
  simp only [timeDeriv_def, sechSolitonRealField_zero]
  rw [((Real.hasDerivAt_cos t).const_mul (sech x)).deriv]; ring

/-- Time derivative of the imaginary component `ψ(x, t) = -sech(x) sin t`. -/
theorem timeDeriv_sechSolitonRealField_one (x t : ℝ) :
    timeDeriv sechSolitonRealField 1 x t = -sech x * Real.cos t := by
  simp only [timeDeriv_def, sechSolitonRealField_one]
  rw [((Real.hasDerivAt_sin t).const_mul (-sech x)).deriv]

/-- First spatial derivative of `φ(x, t) = sech(x) cos t`. -/
theorem spaceIterDeriv_one_sechSolitonRealField_zero (x t : ℝ) :
    spaceIterDeriv 1 sechSolitonRealField 0 x t = -sech x * Real.tanh x * Real.cos t := by
  simp only [spaceIterDeriv_one, sechSolitonRealField_zero]
  exact ((hasDerivAt_sech x).mul_const (Real.cos t)).deriv

/-- First spatial derivative of `ψ(x, t) = -sech(x) sin t`. -/
theorem spaceIterDeriv_one_sechSolitonRealField_one (x t : ℝ) :
    spaceIterDeriv 1 sechSolitonRealField 1 x t = sech x * Real.tanh x * Real.sin t := by
  simp only [spaceIterDeriv_one, sechSolitonRealField_one]
  have hd : HasDerivAt (fun y : ℝ ↦ -sech y * Real.sin t)
      (-(-sech x * Real.tanh x) * Real.sin t) x :=
    (hasDerivAt_sech x).neg.mul_const (Real.sin t)
  rw [hd.deriv]; ring

/-- Second spatial derivative of `φ(x, t) = sech(x) cos t`. -/
theorem spaceIterDeriv_two_sechSolitonRealField_zero (x t : ℝ) :
    spaceIterDeriv 2 sechSolitonRealField 0 x t = (sech x - 2 * sech x ^ 3) * Real.cos t := by
  rw [spaceIterDeriv_succ 1]
  simp only [spaceIterDeriv_one_sechSolitonRealField_zero]
  exact ((hasDerivAt_neg_sech_mul_tanh x).mul_const (Real.cos t)).deriv

/-- Second spatial derivative of `ψ(x, t) = -sech(x) sin t`. -/
theorem spaceIterDeriv_two_sechSolitonRealField_one (x t : ℝ) :
    spaceIterDeriv 2 sechSolitonRealField 1 x t = -(sech x - 2 * sech x ^ 3) * Real.sin t := by
  rw [spaceIterDeriv_succ 1]
  simp only [spaceIterDeriv_one_sechSolitonRealField_one]
  rw [show (fun y : ℝ ↦ sech y * Real.tanh y * Real.sin t) =
    fun y : ℝ ↦ -((-sech y * Real.tanh y) * Real.sin t) from funext fun y ↦ by ring]
  have hd : HasDerivAt (fun y : ℝ ↦ -((-sech y * Real.tanh y) * Real.sin t))
      (-((sech x - 2 * sech x ^ 3) * Real.sin t)) x :=
    ((hasDerivAt_neg_sech_mul_tanh x).mul_const (Real.sin t)).neg
  rw [hd.deriv]; ring

/-- Squared Euclidean norm `φ² + ψ² = sech² x` of `sechSolitonRealField`. -/
theorem sechSolitonRealField_normSq (x t : ℝ) :
    sechSolitonRealField x t 0 ^ 2 + sechSolitonRealField x t 1 ^ 2 = sech x ^ 2 := by
  simp only [sechSolitonRealField_zero, sechSolitonRealField_one]
  linear_combination sech x ^ 2 * Real.cos_sq_add_sin_sq t

/-- First real coupled equation `ψ_t + φ_{xx} + 2 φ (φ² + ψ²) = 0` for `sechSolitonRealField`. -/
theorem sechSolitonRealField_eom_first (x t : ℝ) :
    timeDeriv sechSolitonRealField 1 x t + spaceIterDeriv 2 sechSolitonRealField 0 x t +
      2 * sechSolitonRealField x t 0 *
        (sechSolitonRealField x t 0 ^ 2 + sechSolitonRealField x t 1 ^ 2) = 0 := by
  rw [timeDeriv_sechSolitonRealField_one, spaceIterDeriv_two_sechSolitonRealField_zero,
    sechSolitonRealField_normSq, sechSolitonRealField_zero]; ring

/-- Second real coupled equation `φ_t - ψ_{xx} - 2 ψ (φ² + ψ²) = 0` for `sechSolitonRealField`. -/
theorem sechSolitonRealField_eom_second (x t : ℝ) :
    timeDeriv sechSolitonRealField 0 x t - spaceIterDeriv 2 sechSolitonRealField 1 x t -
      2 * sechSolitonRealField x t 1 *
        (sechSolitonRealField x t 0 ^ 2 + sechSolitonRealField x t 1 ^ 2) = 0 := by
  rw [timeDeriv_sechSolitonRealField_zero, spaceIterDeriv_two_sechSolitonRealField_one,
    sechSolitonRealField_normSq, sechSolitonRealField_one]; ring

/-! ### Non-Parity-Symmetric Hermite–Schwartz Test Witnesses -/

/-- Asymmetric Schwartz test function `ψ_0 + ψ_1 ∈ 𝓢(ℝ, ℝ)` combining the zeroth (even) and
first (odd) Hermite functions. -/
def asymSchwartz : 𝓢(ℝ, ℝ) :=
  TauCeti.hermiteSchwartzMap 0 + TauCeti.hermiteSchwartzMap 1

theorem asymSchwartz_apply (x : ℝ) :
    asymSchwartz x = TauCeti.hermiteFunction 0 x + TauCeti.hermiteFunction 1 x := by
  simp [asymSchwartz]

/-- Factored Gaussian form `asymSchwartz x = (1 + √2 x) exp(-x² / 2) / √(√π)`. -/
theorem asymSchwartz_eq_factor (x : ℝ) :
    asymSchwartz x =
      (1 + Real.sqrt 2 * x) * (Real.exp (-(x ^ 2 / 2)) / Real.sqrt (Real.sqrt Real.pi)) := by
  rw [asymSchwartz_apply, TauCeti.hermiteFunction_one, TauCeti.hermiteFunction_zero]; ring

/-- Spatial reflection of `asymSchwartz`: `asymSchwartz (-x) = ψ_0(x) - ψ_1(x)`. -/
theorem asymSchwartz_neg (x : ℝ) :
    asymSchwartz (-x) = TauCeti.hermiteFunction 0 x - TauCeti.hermiteFunction 1 x := by
  simp [asymSchwartz, TauCeti.hermiteFunction_neg, sub_eq_add_neg]

theorem asymSchwartz_contDiff : ContDiff ℝ ∞ asymSchwartz := asymSchwartz.smooth'

@[simp] theorem asymSchwartz_zero : asymSchwartz 0 = (Real.sqrt (Real.sqrt Real.pi))⁻¹ := by
  rw [asymSchwartz_eq_factor]; simp

theorem asymSchwartz_value_at_one_ne : asymSchwartz 1 ≠ 0 := by
  rw [asymSchwartz_eq_factor]
  have hpi : 0 < Real.sqrt (Real.sqrt Real.pi) :=
    Real.sqrt_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)
  positivity

theorem asymSchwartz_neg_one_ne : asymSchwartz (-1) ≠ 0 := by
  rw [asymSchwartz_eq_factor]
  have hpi : 0 < Real.sqrt (Real.sqrt Real.pi) :=
    Real.sqrt_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)
  have h1 : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have hfac : 1 + Real.sqrt 2 * (-1 : ℝ) < 0 := by linarith
  have hexp : 0 < Real.exp (-((-1 : ℝ) ^ 2 / 2)) / Real.sqrt (Real.sqrt Real.pi) := by positivity
  exact (mul_neg_of_neg_of_pos hfac hexp).ne

theorem asymSchwartz_neg_one_ne_one : asymSchwartz (-1) ≠ asymSchwartz 1 := by
  intro h
  have hdiff : asymSchwartz 1 - asymSchwartz (-1) = 0 := sub_eq_zero.mpr h.symm
  rw [asymSchwartz_apply, asymSchwartz_neg] at hdiff
  have h1 : TauCeti.hermiteFunction 1 1 = 0 := by linarith
  rw [TauCeti.hermiteFunction_one_eq] at h1
  have hpi : 0 < Real.sqrt (Real.sqrt Real.pi) :=
    Real.sqrt_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)
  have hpos : 0 < Real.sqrt 2 * (1 : ℝ) * Real.exp (-((1 : ℝ) ^ 2 / 2)) /
      Real.sqrt (Real.sqrt Real.pi) := by positivity
  exact hpos.ne' h1

/-- `asymSchwartz` breaks squared-modulus parity: `asymSchwartz (-1)² ≠ asymSchwartz 1²`. -/
theorem asymSchwartz_sq_neg_ne : asymSchwartz (-1) ^ 2 ≠ asymSchwartz 1 ^ 2 := by
  intro h
  have hdiff : asymSchwartz 1 ^ 2 - asymSchwartz (-1) ^ 2 = 0 := sub_eq_zero.mpr h.symm
  rw [asymSchwartz_apply, asymSchwartz_neg] at hdiff
  have hprod : 4 * (TauCeti.hermiteFunction 0 1 * TauCeti.hermiteFunction 1 1) = 0 := by
    linear_combination hdiff
  rw [TauCeti.hermiteFunction_zero, TauCeti.hermiteFunction_one_eq] at hprod
  have hpi : 0 < Real.sqrt (Real.sqrt Real.pi) :=
    Real.sqrt_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)
  have hpos : 0 < 4 * ((Real.exp (-((1 : ℝ) ^ 2 / 2)) / Real.sqrt (Real.sqrt Real.pi)) *
      (Real.sqrt 2 * (1 : ℝ) * Real.exp (-((1 : ℝ) ^ 2 / 2)) /
        Real.sqrt (Real.sqrt Real.pi))) := by positivity
  exact hpos.ne' hprod

private lemma hasDerivAt_asymSchwartz (x : ℝ) :
    HasDerivAt asymSchwartz
      (((Real.sqrt 2 - x - Real.sqrt 2 * x ^ 2) * Real.exp (-(x ^ 2 / 2))) /
        Real.sqrt (Real.sqrt Real.pi)) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ 1 + Real.sqrt 2 * y) (Real.sqrt 2) x := by
    simpa using ((hasDerivAt_id x).const_mul (Real.sqrt 2)).const_add (1 : ℝ)
  have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-(y ^ 2 / 2)))
      ((-x) * Real.exp (-(x ^ 2 / 2))) x := by
    have hq : HasDerivAt (fun y : ℝ ↦ -(y ^ 2 / 2)) (-x) x := by
      convert ((hasDerivAt_pow 2 x).div_const 2).neg using 1; ring
    simpa [mul_comm] using hq.exp
  have heq : (fun y : ℝ ↦
      ((1 + Real.sqrt 2 * y) * Real.exp (-(y ^ 2 / 2))) / Real.sqrt (Real.sqrt Real.pi)) =
      asymSchwartz :=
    funext fun y ↦ by rw [asymSchwartz_eq_factor y]; ring
  have hmul : HasDerivAt (fun y : ℝ ↦
      ((1 + Real.sqrt 2 * y) * Real.exp (-(y ^ 2 / 2))) / Real.sqrt (Real.sqrt Real.pi))
      (((Real.sqrt 2 * Real.exp (-(x ^ 2 / 2)) +
        (1 + Real.sqrt 2 * x) * (-x * Real.exp (-(x ^ 2 / 2))))) /
        Real.sqrt (Real.sqrt Real.pi)) x :=
    (hlin.mul hexp).div_const (Real.sqrt (Real.sqrt Real.pi))
  rw [heq] at hmul
  convert hmul using 1
  congr 1; ring

theorem asymSchwartz_deriv_at_zero :
    deriv asymSchwartz 0 = Real.sqrt 2 / Real.sqrt (Real.sqrt Real.pi) := by
  simpa using (hasDerivAt_asymSchwartz 0).deriv

theorem asymSchwartz_second_deriv_at_zero :
    iteratedDeriv 2 asymSchwartz 0 = -(1 / Real.sqrt (Real.sqrt Real.pi)) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ', iteratedDeriv_one]
  rw [show deriv asymSchwartz = fun y : ℝ ↦
    ((Real.sqrt 2 - y - Real.sqrt 2 * y ^ 2) * Real.exp (-(y ^ 2 / 2))) /
      Real.sqrt (Real.sqrt Real.pi) from funext fun y ↦ (hasDerivAt_asymSchwartz y).deriv]
  have hpoly : HasDerivAt (fun y : ℝ ↦ Real.sqrt 2 - y - Real.sqrt 2 * y ^ 2) (-1) 0 := by
    have h1 : HasDerivAt (fun y : ℝ ↦ Real.sqrt 2 - y) (-1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_sub (Real.sqrt 2)
    have h2 : HasDerivAt (fun y : ℝ ↦ Real.sqrt 2 * y ^ 2) 0 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_mul (Real.sqrt 2)
    convert h1.sub h2 using 1; norm_num
  have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-(y ^ 2 / 2))) 0 0 := by
    have hq : HasDerivAt (fun y : ℝ ↦ -(y ^ 2 / 2)) 0 0 := by
      convert ((hasDerivAt_pow 2 (0 : ℝ)).div_const 2).neg using 1; norm_num
    simpa using hq.exp
  have hd := ((hpoly.mul hexp).div_const (Real.sqrt (Real.sqrt Real.pi))).deriv
  simpa [neg_div] using hd

theorem integrable_asymSchwartz : Integrable asymSchwartz := asymSchwartz.integrable

theorem integrable_asymSchwartz_sq : Integrable (fun x : ℝ ↦ asymSchwartz x ^ 2) :=
  (asymSchwartz.memLp 2).integrable_sq

theorem integral_asymSchwartz_sq_pos : 0 < ∫ x : ℝ, asymSchwartz x ^ 2 := by
  refine integral_pos_of_integrable_nonneg_ne_zero (asymSchwartz.continuous.pow 2)
    integrable_asymSchwartz_sq (fun x ↦ sq_nonneg _) (x := 0) ?_
  rw [asymSchwartz_zero]; positivity

/-- The local `L^2` integral `∫ asymSchwartz(x)² dx` differs from the reflected pairing
`∫ asymSchwartz(x) asymSchwartz(-x) dx`. -/
theorem integral_asymSchwartz_sq_ne_reflected :
    (∫ x : ℝ, asymSchwartz x ^ 2) ≠ (∫ x : ℝ, asymSchwartz x * asymSchwartz (-x)) := by
  let h₀ : 𝓢(ℝ, ℝ) := TauCeti.hermiteSchwartzMap 0
  let h₁ : 𝓢(ℝ, ℝ) := TauCeti.hermiteSchwartzMap 1
  have ih₀ : Integrable (fun x : ℝ ↦ h₀ x ^ 2) := (h₀.memLp 2).integrable_sq
  have ih₁ : Integrable (fun x : ℝ ↦ h₁ x ^ 2) := (h₁.memLp 2).integrable_sq
  have ih₀₁ : Integrable (fun x : ℝ ↦ h₀ x * h₁ x) := (h₀.memLp 2).integrable_mul (h₁.memLp 2)
  have hodd : ∫ x : ℝ, h₀ x * h₁ x = 0 := by
    refine integral_eq_zero_of_odd fun x ↦ ?_
    simp only [h₀, h₁, TauCeti.hermiteSchwartzMap_apply, TauCeti.hermiteFunction_neg]; ring
  have hsq : (∫ x : ℝ, asymSchwartz x ^ 2) = (∫ x : ℝ, h₀ x ^ 2) + (∫ x : ℝ, h₁ x ^ 2) := by
    have hfun : (fun x : ℝ ↦ asymSchwartz x ^ 2) =
        fun x : ℝ ↦ (h₀ x ^ 2 + h₁ x ^ 2) + 2 * (h₀ x * h₁ x) := by
      ext x; simp only [h₀, h₁, asymSchwartz_apply, TauCeti.hermiteSchwartzMap_apply]; ring
    rw [hfun, integral_add (f := fun x ↦ h₀ x ^ 2 + h₁ x ^ 2) (g := fun x ↦ 2 * (h₀ x * h₁ x))
        (ih₀.add ih₁) (ih₀₁.const_mul 2),
      integral_add (f := fun x ↦ h₀ x ^ 2) (g := fun x ↦ h₁ x ^ 2) ih₀ ih₁,
      integral_const_mul, hodd, mul_zero, add_zero]
  have hrefl : (∫ x : ℝ, asymSchwartz x * asymSchwartz (-x)) =
      (∫ x : ℝ, h₀ x ^ 2) - (∫ x : ℝ, h₁ x ^ 2) := by
    have hfun : (fun x : ℝ ↦ asymSchwartz x * asymSchwartz (-x)) =
        fun x : ℝ ↦ h₀ x ^ 2 - h₁ x ^ 2 := by
      ext x
      rw [asymSchwartz_apply, asymSchwartz_neg]
      simp only [h₀, h₁, TauCeti.hermiteSchwartzMap_apply]; ring
    rw [hfun, integral_sub (f := fun x ↦ h₀ x ^ 2) (g := fun x ↦ h₁ x ^ 2) ih₀ ih₁]
  have hpos : 0 < ∫ x : ℝ, h₁ x ^ 2 := by
    refine integral_pos_of_integrable_nonneg_ne_zero (h₁.continuous.pow 2) ih₁
      (fun x ↦ sq_nonneg _) (x := 1) ?_
    simp only [h₁, TauCeti.hermiteSchwartzMap_apply, TauCeti.hermiteFunction_one_eq]
    have hpi : 0 < Real.sqrt (Real.sqrt Real.pi) :=
      Real.sqrt_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)
    positivity
  linarith

/-- Non-parity-symmetric two-component real space-time field witness
`(asymSchwartz(x) cos t, -asymSchwartz(x) sin t)`. -/
def asymField (x t : ℝ) : Fin 2 → ℝ :=
  ![asymSchwartz x * Real.cos t, -asymSchwartz x * Real.sin t]

@[simp] theorem asymField_zero (x t : ℝ) :
    asymField x t 0 = asymSchwartz x * Real.cos t := by simp [asymField]

@[simp] theorem asymField_one (x t : ℝ) :
    asymField x t 1 = -asymSchwartz x * Real.sin t := by simp [asymField]

theorem contDiff_asymField : ContDiff ℝ ∞ (Function.uncurry asymField) := by
  refine contDiff_pi' fun i ↦ ?_
  fin_cases i
  · exact (asymSchwartz.smooth'.comp contDiff_fst).mul (Real.contDiff_cos.comp contDiff_snd)
  · exact ((asymSchwartz.smooth'.comp contDiff_fst).neg).mul (Real.contDiff_sin.comp contDiff_snd)

theorem asymField_normSq (x t : ℝ) :
    asymField x t 0 ^ 2 + asymField x t 1 ^ 2 = asymSchwartz x ^ 2 := by
  simp only [asymField_zero, asymField_one]
  linear_combination asymSchwartz x ^ 2 * Real.cos_sq_add_sin_sq t

theorem asymField_normSq_neg_ne (t : ℝ) :
    asymField (-1) t 0 ^ 2 + asymField (-1) t 1 ^ 2 ≠
      asymField 1 t 0 ^ 2 + asymField 1 t 1 ^ 2 := by
  rw [asymField_normSq, asymField_normSq]; exact asymSchwartz_sq_neg_ne

theorem asymField_neg_one_ne_one (t : ℝ) : asymField (-1) t ≠ asymField 1 t := by
  intro h
  exact asymField_normSq_neg_ne t (by rw [congrFun h 0, congrFun h 1])

theorem timeDeriv_asymField_zero (x t : ℝ) :
    timeDeriv asymField 0 x t = -asymSchwartz x * Real.sin t := by
  simp only [timeDeriv_def, asymField_zero]
  rw [((Real.hasDerivAt_cos t).const_mul (asymSchwartz x)).deriv]; ring

theorem timeDeriv_asymField_one (x t : ℝ) :
    timeDeriv asymField 1 x t = -asymSchwartz x * Real.cos t := by
  simp only [timeDeriv_def, asymField_one]
  rw [((Real.hasDerivAt_sin t).const_mul (-asymSchwartz x)).deriv]

theorem spaceIterDeriv_one_asymField_zero (x t : ℝ) :
    spaceIterDeriv 1 asymField 0 x t = deriv asymSchwartz x * Real.cos t := by
  simp only [spaceIterDeriv_one, asymField_zero]
  exact ((asymSchwartz.differentiableAt (x := x)).hasDerivAt.mul_const (Real.cos t)).deriv

theorem spaceIterDeriv_one_asymField_one (x t : ℝ) :
    spaceIterDeriv 1 asymField 1 x t = -deriv asymSchwartz x * Real.sin t := by
  simp only [spaceIterDeriv_one, asymField_one]
  have hd : HasDerivAt (fun y : ℝ ↦ -asymSchwartz y * Real.sin t)
      (-deriv asymSchwartz x * Real.sin t) x :=
    (asymSchwartz.differentiableAt (x := x)).hasDerivAt.neg.mul_const (Real.sin t)
  rw [hd.deriv]

theorem spaceIterDeriv_two_asymField_zero (x t : ℝ) :
    spaceIterDeriv 2 asymField 0 x t = iteratedDeriv 2 asymSchwartz x * Real.cos t := by
  rw [spaceIterDeriv_succ 1]
  simp only [spaceIterDeriv_one_asymField_zero]
  have hfun : (fun y : ℝ ↦ deriv asymSchwartz y * Real.cos t) =
      fun y : ℝ ↦ (SchwartzMap.derivCLM ℝ ℝ asymSchwartz) y * Real.cos t := by
    ext y; rw [SchwartzMap.derivCLM_apply]
  have hd : HasDerivAt (fun y : ℝ ↦ (SchwartzMap.derivCLM ℝ ℝ asymSchwartz) y * Real.cos t)
      (deriv (SchwartzMap.derivCLM ℝ ℝ asymSchwartz) x * Real.cos t) x :=
    ((SchwartzMap.derivCLM ℝ ℝ asymSchwartz).differentiableAt (x := x)).hasDerivAt.mul_const
      (Real.cos t)
  rw [hfun, hd.deriv,
    show ⇑(SchwartzMap.derivCLM ℝ ℝ asymSchwartz) = deriv asymSchwartz from
      funext fun y ↦ by rw [SchwartzMap.derivCLM_apply],
    show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ', iteratedDeriv_one]

theorem spaceIterDeriv_two_asymField_one (x t : ℝ) :
    spaceIterDeriv 2 asymField 1 x t = -iteratedDeriv 2 asymSchwartz x * Real.sin t := by
  rw [spaceIterDeriv_succ 1]
  simp only [spaceIterDeriv_one_asymField_one]
  have hfun : (fun y : ℝ ↦ -deriv asymSchwartz y * Real.sin t) =
      fun y : ℝ ↦ -((SchwartzMap.derivCLM ℝ ℝ asymSchwartz) y * Real.sin t) := by
    ext y; rw [SchwartzMap.derivCLM_apply]; ring
  have hd : HasDerivAt (fun y : ℝ ↦ -((SchwartzMap.derivCLM ℝ ℝ asymSchwartz) y * Real.sin t))
      (-(deriv (SchwartzMap.derivCLM ℝ ℝ asymSchwartz) x * Real.sin t)) x :=
    (((SchwartzMap.derivCLM ℝ ℝ asymSchwartz).differentiableAt
      (x := x)).hasDerivAt.mul_const (Real.sin t)).neg
  rw [hfun, hd.deriv,
    show ⇑(SchwartzMap.derivCLM ℝ ℝ asymSchwartz) = deriv asymSchwartz from
      funext fun y ↦ by rw [SchwartzMap.derivCLM_apply],
    show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ', iteratedDeriv_one]; ring

end Papers.arxiv_2609_22066
