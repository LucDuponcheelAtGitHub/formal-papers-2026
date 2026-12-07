module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans Werner Schürmann, Valery Serov, "On
   hyperbolic and rational solutions of the cubically nonlinear Schrödinger equation",
   arXiv:2604.13838 (v2), https://arxiv.org/abs/2604.13838v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Polynomial.QuarticResolvent
public import PaperLib.Analysis.PDE.DispersiveSolitaryModulation.VirialIdentity
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Basic.Real.Sign

/-!
# Definitions and Canonical Profiles for Cubic NLSE Breather Solutions

Core definitions, quartic ODE polynomials, Weierstrass invariants, consistency residuals,
and closed-form hyperbolic and rational breather profiles for the cubically nonlinear
Schrödinger equation
$$i \Psi_z(t, z) + \Psi_{tt}(t, z) + a \Psi(t, z) \lvert \Psi(t, z) \rvert^2 = 0.$$

## Main declarations

- `Papers.arxiv_2604_13838.CondC1`, `CondC2`, `CondC2Star`
- `Papers.arxiv_2604_13838.r1Poly`, `r1Eval`, `r2Poly`, `r2Eval`, `r2Radicand`, `r2Delta`
- `Papers.arxiv_2604_13838.weierstrassG2`, `weierstrassG3`, `weierstrassDisc`
- `Papers.arxiv_2604_13838.g2h`, `g3h`, `g3hPaperErratum`, `g2t`, `g3t`
- `Papers.arxiv_2604_13838.psiAnsatz`, `consistencyResidual`, `literalEq5Residual`,
  `repairedEq5Residual`
- `Papers.arxiv_2604_13838.biermannWeierstrass`, `wpBranch`, `wpBranchPaperErratum`
- `Papers.arxiv_2604_13838.kCriterion`, `kCriterionSharp`
- `Papers.arxiv_2604_13838.hSol`, `hEq9`, `dSol`, `dSolSmooth`, `phiSol`, `f0Sol`, `fSol`,
  `psiSol`, `brightHSol`
- `Papers.arxiv_2604_13838.rationalHSol`, `rationalDSol`, `rationalPhiSol`,
  `rationalFSol`, `rationalPsiSol`

## Source correspondence

- Equations (1)–(6) in `Breather_solutions_26.tex`:
  `psiAnsatz`, `r1Poly`, `r1Eval`, `r2Poly`, `r2Eval`, `consistencyResidual`.
- Conditions `(C₁)`, `(C₂)`, `(C₂^*)` and Equations (7)–(17), (26)–(27), (33):
  `CondC1`, `CondC2`, `CondC2Star`, `hEq9`, `hSol`, `g2h`, `g3h`, `phiSol`,
  `biermannWeierstrass`, `g2t`, `g3t`, `wpBranch`, `kCriterion`, `f0Sol`, `fSol`, `psiSol`,
  `brightHSol`, `rationalHSol`.

## Formalization Notes

- Equation (5) uses `+\mathrm{sign}(z)\sqrt{h(z)}` (via `- \mathrm{sign}(z) \sqrt{h(z)}`)
  whereas Equation (4) chooses `\delta_2 \le 0`, forcing `d_z = 2\delta_2 \le 0` and
  `d(z) = -\mathrm{sign}(z)\sqrt{h(z)}` as used in Equation (31).
- Equation (10) prints `g_{3h} = -c_1^6/256` instead of `-c_1^6/216` needed for `\Delta_h = 0`.
- For `c_1 > 0`, the Weierstrass `\wp` formula after Equation (13) uses `\sinh^{-2}` (and
  argument `z`) instead of trigonometric `\sin^{-2}` (and argument `t`).
- Equation (17) drops the factor `2` in `2\wp(t)` from Equation (16).
-/

public section
noncomputable section

namespace Papers.arxiv_2604_13838

open Polynomial Real Complex

/-! ### Algebraic parameter conditions -/

/-- Condition `(C₁)`: vanishing initial squared imaginary amplitude `h₀ = 0` (`d(0) = 0`). -/
def CondC1 (h₀ : ℝ) : Prop :=
  h₀ = 0

/-- Definitional unfolding of `CondC1`. -/
lemma condC1_def (h₀ : ℝ) : CondC1 h₀ = (h₀ = 0) := by rfl

/-- Equivalence characterization of `CondC1`. -/
@[simp, grind =] lemma condC1_iff {h₀ : ℝ} : CondC1 h₀ ↔ h₀ = 0 := by exact Iff.rfl

/-- Condition `(C₂)`: algebraic constraint `c₁² = 16 a c₂` and `c₃ = 2 c₁ c₂ > 0`. -/
def CondC2 (a c₁ c₂ c₃ : ℝ) : Prop :=
  c₁ ^ 2 = 16 * a * c₂ ∧ c₃ = 2 * c₁ * c₂ ∧ 0 < c₃

/-- Definitional unfolding of `CondC2`. -/
lemma condC2_def (a c₁ c₂ c₃ : ℝ) :
    CondC2 a c₁ c₂ c₃ = (c₁ ^ 2 = 16 * a * c₂ ∧ c₃ = 2 * c₁ * c₂ ∧ 0 < c₃) := by rfl

/-- Equivalence characterization of `CondC2`. -/
@[simp, grind =] lemma condC2_iff {a c₁ c₂ c₃ : ℝ} :
    CondC2 a c₁ c₂ c₃ ↔ c₁ ^ 2 = 16 * a * c₂ ∧ c₃ = 2 * c₁ * c₂ ∧ 0 < c₃ := by exact Iff.rfl

/-- Condition `(C₂^*)`: rational-branch constraint `a = c₁² / (12 c₂)` and
`c₃ = (16 / 9) c₁ c₂ > 0`. -/
def CondC2Star (a c₁ c₂ c₃ : ℝ) : Prop :=
  a = c₁ ^ 2 / (12 * c₂) ∧ c₃ = (16 / 9) * c₁ * c₂ ∧ 0 < c₃

/-- Definitional unfolding of `CondC2Star`. -/
lemma condC2Star_def (a c₁ c₂ c₃ : ℝ) :
    CondC2Star a c₁ c₂ c₃ =
      (a = c₁ ^ 2 / (12 * c₂) ∧ c₃ = (16 / 9) * c₁ * c₂ ∧ 0 < c₃) := by rfl

/-- Equivalence characterization of `CondC2Star`. -/
@[simp, grind =] lemma condC2Star_iff {a c₁ c₂ c₃ : ℝ} :
    CondC2Star a c₁ c₂ c₃ ↔ a = c₁ ^ 2 / (12 * c₂) ∧ c₃ = (16 / 9) * c₁ * c₂ ∧ 0 < c₃ := by
  exact Iff.rfl

section CondLemmas

lemma condC2_c1_ne_zero {a c₁ c₂ c₃ : ℝ} (hC : CondC2 a c₁ c₂ c₃) : c₁ ≠ 0 := by
  obtain ⟨_, hc₃, hpos⟩ := condC2_iff.mp hC
  intro h0
  rw [h0, mul_zero, zero_mul] at hc₃
  linarith

lemma condC2_c2_ne_zero {a c₁ c₂ c₃ : ℝ} (hC : CondC2 a c₁ c₂ c₃) : c₂ ≠ 0 := by
  obtain ⟨_, hc₃, hpos⟩ := condC2_iff.mp hC
  intro h0
  rw [h0, mul_zero] at hc₃
  linarith

lemma condC2_a_ne_zero {a c₁ c₂ c₃ : ℝ} (hC : CondC2 a c₁ c₂ c₃) : a ≠ 0 := by
  have hc₁ := condC2_c1_ne_zero hC
  obtain ⟨hc₁sq, _, _⟩ := condC2_iff.mp hC
  intro h0
  rw [h0, mul_zero, zero_mul] at hc₁sq
  exact hc₁ (sq_eq_zero_iff.mp hc₁sq)

lemma condC2_c1_mul_c2_pos {a c₁ c₂ c₃ : ℝ} (hC : CondC2 a c₁ c₂ c₃) : 0 < c₁ * c₂ := by
  obtain ⟨_, hc₃, hpos⟩ := condC2_iff.mp hC
  linarith

lemma condC2_c2_div_c1_pos {a c₁ c₂ c₃ : ℝ} (hC : CondC2 a c₁ c₂ c₃) : 0 < c₂ / c₁ := by
  have hc₁ := condC2_c1_ne_zero hC
  have hmul := condC2_c1_mul_c2_pos hC
  have heq : c₂ / c₁ = (c₁ * c₂) / c₁ ^ 2 := by field_simp
  rw [heq]
  exact div_pos hmul (sq_pos_of_ne_zero hc₁)

lemma condC2_eight_c2_div_c1_eq {a c₁ c₂ c₃ : ℝ} (hC : CondC2 a c₁ c₂ c₃) :
    8 * c₂ / c₁ = c₁ / (2 * a) := by
  have hc₁ := condC2_c1_ne_zero hC
  have ha := condC2_a_ne_zero hC
  obtain ⟨hc₁sq, _, _⟩ := condC2_iff.mp hC
  field_simp
  linarith

lemma condC2_a_eq {a c₁ c₂ c₃ : ℝ} (hC : CondC2 a c₁ c₂ c₃) :
    a = c₁ ^ 2 / (16 * c₂) := by
  have hc₂ := condC2_c2_ne_zero hC
  obtain ⟨hc₁sq, _, _⟩ := condC2_iff.mp hC
  field_simp
  linarith

lemma condC2_c1_mul_a_pos {a c₁ c₂ c₃ : ℝ} (hC : CondC2 a c₁ c₂ c₃) : 0 < c₁ * a := by
  have heq : c₁ * a = c₁ ^ 2 / (16 * (c₂ / c₁)) := by
    have h8 : 16 * (c₂ / c₁) = 2 * (8 * c₂ / c₁) := by ring
    rw [h8, condC2_eight_c2_div_c1_eq hC]
    have ha := condC2_a_ne_zero hC
    field_simp
  rw [heq]
  have hc₁ := condC2_c1_ne_zero hC
  have hpos := condC2_c2_div_c1_pos hC
  exact div_pos (sq_pos_of_ne_zero hc₁) (by linarith)

lemma condC2Star_c1_ne_zero {a c₁ c₂ c₃ : ℝ} (hC : CondC2Star a c₁ c₂ c₃) : c₁ ≠ 0 := by
  obtain ⟨_, hc₃, hpos⟩ := condC2Star_iff.mp hC
  intro h0
  rw [h0, mul_zero, zero_mul] at hc₃
  linarith

lemma condC2Star_c2_ne_zero {a c₁ c₂ c₃ : ℝ} (hC : CondC2Star a c₁ c₂ c₃) : c₂ ≠ 0 := by
  obtain ⟨_, hc₃, hpos⟩ := condC2Star_iff.mp hC
  intro h0
  rw [h0, mul_zero] at hc₃
  linarith

lemma condC2Star_a_ne_zero {a c₁ c₂ c₃ : ℝ} (hC : CondC2Star a c₁ c₂ c₃) : a ≠ 0 := by
  have hc₁ := condC2Star_c1_ne_zero hC
  have hc₂ := condC2Star_c2_ne_zero hC
  obtain ⟨ha, _, _⟩ := condC2Star_iff.mp hC
  rw [ha]
  exact div_ne_zero (pow_ne_zero 2 hc₁) (mul_ne_zero (by norm_num) hc₂)

lemma condC2Star_c1_mul_c2_pos {a c₁ c₂ c₃ : ℝ} (hC : CondC2Star a c₁ c₂ c₃) :
    0 < c₁ * c₂ := by
  obtain ⟨_, hc₃, hpos⟩ := condC2Star_iff.mp hC
  linarith

lemma condC2Star_c2_div_c1_pos {a c₁ c₂ c₃ : ℝ} (hC : CondC2Star a c₁ c₂ c₃) :
    0 < c₂ / c₁ := by
  have hc₁ := condC2Star_c1_ne_zero hC
  have hmul := condC2Star_c1_mul_c2_pos hC
  have heq : c₂ / c₁ = (c₁ * c₂) / c₁ ^ 2 := by field_simp
  rw [heq]
  exact div_pos hmul (sq_pos_of_ne_zero hc₁)

lemma condC2Star_c1_sq_eq {a c₁ c₂ c₃ : ℝ} (hC : CondC2Star a c₁ c₂ c₃) :
    c₁ ^ 2 = 12 * a * c₂ := by
  have hc₂ := condC2Star_c2_ne_zero hC
  obtain ⟨ha, _, _⟩ := condC2Star_iff.mp hC
  rw [ha]
  field_simp

end CondLemmas

/-! ### Coupled quartic polynomials `R₁` and `R₂` -/

/-- Leading coefficient `α₁ = -16 a²` of the quartic polynomial `R₁(h)`. -/
def r1Alpha (a : ℝ) : ℝ := -16 * a ^ 2

/-- Definitional unfolding of `r1Alpha`. -/
lemma r1Alpha_def (a : ℝ) : r1Alpha a = -16 * a ^ 2 := by rfl

/-- Evaluation of `r1Alpha`. -/
@[simp, grind =] lemma r1Alpha_apply (a : ℝ) : r1Alpha a = -16 * a ^ 2 := by rfl

/-- Binomial cubic coefficient `β₁ = 4 a c₁` of `R₁(h)`. -/
def r1Beta (a c₁ : ℝ) : ℝ := 4 * a * c₁

/-- Definitional unfolding of `r1Beta`. -/
lemma r1Beta_def (a c₁ : ℝ) : r1Beta a c₁ = 4 * a * c₁ := by rfl

/-- Evaluation of `r1Beta`. -/
@[simp, grind =] lemma r1Beta_apply (a c₁ : ℝ) : r1Beta a c₁ = 4 * a * c₁ := by rfl

/-- Binomial quadratic coefficient `γ₁ = -(2 c₁² + 8 a c₂) / 3` of `R₁(h)`. -/
def r1Gamma (a c₁ c₂ : ℝ) : ℝ := -(1 / 3 : ℝ) * (2 * c₁ ^ 2 + 8 * a * c₂)

/-- Definitional unfolding of `r1Gamma`. -/
lemma r1Gamma_def (a c₁ c₂ : ℝ) :
    r1Gamma a c₁ c₂ = -(1 / 3 : ℝ) * (2 * c₁ ^ 2 + 8 * a * c₂) := by rfl

/-- Evaluation of `r1Gamma`. -/
@[simp, grind =] lemma r1Gamma_apply (a c₁ c₂ : ℝ) :
    r1Gamma a c₁ c₂ = -(1 / 3 : ℝ) * (2 * c₁ ^ 2 + 8 * a * c₂) := by rfl

/-- Binomial linear coefficient `δ₁ = c₃` of `R₁(h)`. -/
def r1Delta (c₃ : ℝ) : ℝ := c₃

/-- Definitional unfolding of `r1Delta`. -/
lemma r1Delta_def (c₃ : ℝ) : r1Delta c₃ = c₃ := by rfl

/-- Evaluation of `r1Delta`. -/
@[simp, grind =] lemma r1Delta_apply (c₃ : ℝ) : r1Delta c₃ = c₃ := by rfl

/-- The quartic polynomial `R₁(h)` in `ℝ[X]`, built via `Polynomial.quarticPoly`. -/
def r1Poly (a c₁ c₂ c₃ : ℝ) : ℝ[X] :=
  quarticPoly (r1Alpha a) (4 * r1Beta a c₁) (6 * r1Gamma a c₁ c₂) (4 * r1Delta c₃) 0

/-- Definitional unfolding of `r1Poly`. -/
lemma r1Poly_def (a c₁ c₂ c₃ : ℝ) :
    r1Poly a c₁ c₂ c₃ =
      quarticPoly (r1Alpha a) (4 * r1Beta a c₁) (6 * r1Gamma a c₁ c₂) (4 * r1Delta c₃) 0 := by
  rfl

/-- Pointwise evaluation of `R₁(h) = α₁ h⁴ + 4 β₁ h³ + 6 γ₁ h² + 4 δ₁ h`. -/
def r1Eval (a c₁ c₂ c₃ h : ℝ) : ℝ :=
  r1Alpha a * h ^ 4 + 4 * r1Beta a c₁ * h ^ 3 + 6 * r1Gamma a c₁ c₂ * h ^ 2 +
    4 * r1Delta c₃ * h

/-- Definitional unfolding of `r1Eval`. -/
lemma r1Eval_def (a c₁ c₂ c₃ h : ℝ) :
    r1Eval a c₁ c₂ c₃ h =
      r1Alpha a * h ^ 4 + 4 * r1Beta a c₁ * h ^ 3 + 6 * r1Gamma a c₁ c₂ * h ^ 2 +
        4 * r1Delta c₃ * h := by rfl

@[simp, grind =] lemma r1Poly_eval (a c₁ c₂ c₃ h : ℝ) :
    (r1Poly a c₁ c₂ c₃).eval h = r1Eval a c₁ c₂ c₃ h := by
  simp only [r1Poly_def, r1Eval_def, quarticPoly_def, eval_add, eval_mul, eval_C, eval_pow,
    eval_X, add_zero]

/-- Leading coefficient `α₂ = -a / 2` of the quartic polynomial `R₂(f, z)`. -/
def r2Alpha (a : ℝ) : ℝ := -a / 2

/-- Definitional unfolding of `r2Alpha`. -/
lemma r2Alpha_def (a : ℝ) : r2Alpha a = -a / 2 := by rfl

/-- Evaluation of `r2Alpha`. -/
@[simp, grind =] lemma r2Alpha_apply (a : ℝ) : r2Alpha a = -a / 2 := by rfl

/-- Binomial quadratic coefficient `γ₂ = (c₁ - 3 a h) / 6` of `R₂(f, z)`. -/
def r2Gamma (a c₁ h : ℝ) : ℝ := (c₁ - 3 * a * h) / 6

/-- Definitional unfolding of `r2Gamma`. -/
lemma r2Gamma_def (a c₁ h : ℝ) : r2Gamma a c₁ h = (c₁ - 3 * a * h) / 6 := by rfl

/-- Evaluation of `r2Gamma`. -/
@[simp, grind =] lemma r2Gamma_apply (a c₁ h : ℝ) :
    r2Gamma a c₁ h = (c₁ - 3 * a * h) / 6 := by rfl

/-- Radicand inside `δ₂` in Equation (4): `c₃ - (c₁² + 4 a c₂) h + 4 a c₁ h² - 4 a² h³`. -/
def r2Radicand (a c₁ c₂ c₃ h : ℝ) : ℝ :=
  c₃ - (c₁ ^ 2 + 4 * a * c₂) * h + 4 * a * c₁ * h ^ 2 - 4 * a ^ 2 * h ^ 3

/-- Definitional unfolding of `r2Radicand`. -/
lemma r2Radicand_def (a c₁ c₂ c₃ h : ℝ) :
    r2Radicand a c₁ c₂ c₃ h =
      c₃ - (c₁ ^ 2 + 4 * a * c₂) * h + 4 * a * c₁ * h ^ 2 - 4 * a ^ 2 * h ^ 3 := by rfl

/-- Binomial linear coefficient `δ₂ = -(1/2) √(r2Radicand)` of `R₂(f, z)`. -/
def r2Delta (a c₁ c₂ c₃ h : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * Real.sqrt (r2Radicand a c₁ c₂ c₃ h)

/-- Definitional unfolding of `r2Delta`. -/
lemma r2Delta_def (a c₁ c₂ c₃ h : ℝ) :
    r2Delta a c₁ c₂ c₃ h = -(1 / 2 : ℝ) * Real.sqrt (r2Radicand a c₁ c₂ c₃ h) := by rfl

/-- Constant coefficient `ε₂ = 2 c₂ - c₁ h + (3/2) a h²` of `R₂(f, z)`. -/
def r2Epsilon (a c₁ c₂ h : ℝ) : ℝ :=
  2 * c₂ - c₁ * h + (3 / 2 : ℝ) * a * h ^ 2

/-- Definitional unfolding of `r2Epsilon`. -/
lemma r2Epsilon_def (a c₁ c₂ h : ℝ) :
    r2Epsilon a c₁ c₂ h = 2 * c₂ - c₁ * h + (3 / 2 : ℝ) * a * h ^ 2 := by rfl

/-- Evaluation of `r2Epsilon`. -/
@[simp, grind =] lemma r2Epsilon_apply (a c₁ c₂ h : ℝ) :
    r2Epsilon a c₁ c₂ h = 2 * c₂ - c₁ * h + (3 / 2 : ℝ) * a * h ^ 2 := by rfl

/-- The quartic polynomial `R₂(f, z)` in `ℝ[X]` parameterized by `h = h(z)`. -/
def r2Poly (a c₁ c₂ c₃ h : ℝ) : ℝ[X] :=
  quarticPoly (r2Alpha a) 0 (6 * r2Gamma a c₁ h) (4 * r2Delta a c₁ c₂ c₃ h)
    (r2Epsilon a c₁ c₂ h)

/-- Definitional unfolding of `r2Poly`. -/
lemma r2Poly_def (a c₁ c₂ c₃ h : ℝ) :
    r2Poly a c₁ c₂ c₃ h =
      quarticPoly (r2Alpha a) 0 (6 * r2Gamma a c₁ h) (4 * r2Delta a c₁ c₂ c₃ h)
        (r2Epsilon a c₁ c₂ h) := by rfl

/-- Pointwise evaluation of `R₂(f, z)` at value `f` given `h = h(z)`. -/
def r2Eval (a c₁ c₂ c₃ h f : ℝ) : ℝ :=
  r2Alpha a * f ^ 4 + 6 * r2Gamma a c₁ h * f ^ 2 + 4 * r2Delta a c₁ c₂ c₃ h * f +
    r2Epsilon a c₁ c₂ h

/-- Definitional unfolding of `r2Eval`. -/
lemma r2Eval_def (a c₁ c₂ c₃ h f : ℝ) :
    r2Eval a c₁ c₂ c₃ h f =
      r2Alpha a * f ^ 4 + 6 * r2Gamma a c₁ h * f ^ 2 + 4 * r2Delta a c₁ c₂ c₃ h * f +
        r2Epsilon a c₁ c₂ h := by rfl

@[simp, grind =] lemma r2Poly_eval (a c₁ c₂ c₃ h f : ℝ) :
    (r2Poly a c₁ c₂ c₃ h).eval f = r2Eval a c₁ c₂ c₃ h f := by
  simp only [r2Poly_def, r2Eval_def, quarticPoly_def, eval_add, eval_mul, eval_C, eval_pow,
    eval_X, zero_mul, add_zero]

/-! ### Weierstrass quartic invariants -/

/-- The Weierstrass invariant `g₂` of a quartic polynomial `p ∈ ℝ[X]`, normalized from
`Polynomial.quarticPolyI p / 12`. -/
def weierstrassG2 (p : ℝ[X]) : ℝ :=
  p.quarticPolyI / 12

/-- Definitional unfolding of `weierstrassG2`. -/
lemma weierstrassG2_def (p : ℝ[X]) : weierstrassG2 p = p.quarticPolyI / 12 := by rfl

/-- The Weierstrass invariant `g₃` of a quartic polynomial `p ∈ ℝ[X]`, normalized from
`Polynomial.quarticPolyJ p / 432`. -/
def weierstrassG3 (p : ℝ[X]) : ℝ :=
  p.quarticPolyJ / 432

/-- Definitional unfolding of `weierstrassG3`. -/
lemma weierstrassG3_def (p : ℝ[X]) : weierstrassG3 p = p.quarticPolyJ / 432 := by rfl

/-- The Weierstrass discriminant `Δ = g₂³ - 27 g₃²` of a quartic polynomial `p ∈ ℝ[X]`. -/
def weierstrassDisc (p : ℝ[X]) : ℝ :=
  weierstrassG2 p ^ 3 - 27 * weierstrassG3 p ^ 2

/-- Definitional unfolding of `weierstrassDisc`. -/
lemma weierstrassDisc_def (p : ℝ[X]) :
    weierstrassDisc p = weierstrassG2 p ^ 3 - 27 * weierstrassG3 p ^ 2 := by rfl

/-- Relation between `weierstrassDisc` and `Polynomial.quarticPolyDisc`. -/
theorem weierstrassDisc_eq_quarticPolyDisc (p : ℝ[X]) :
    weierstrassDisc p = p.quarticPolyDisc / 256 := by
  rw [weierstrassDisc_def, weierstrassG2_def, weierstrassG3_def]
  have hsyz := Polynomial.twenty_seven_mul_quarticPolyDisc p
  linarith [show (p.quarticPolyI / 12) ^ 3 - 27 * (p.quarticPolyJ / 432) ^ 2 =
      (4 * p.quarticPolyI ^ 3 - p.quarticPolyJ ^ 2) / 6912 by ring, hsyz]

/-- Explicit `g₂` formula `α ε - 4 β δ + 3 γ²` for a binomial quartic. -/
theorem weierstrassG2_binomial (α β γ δ ε : ℝ) :
    weierstrassG2 (quarticPoly α (4 * β) (6 * γ) (4 * δ) ε) =
      α * ε - 4 * β * δ + 3 * γ ^ 2 := by
  rw [weierstrassG2_def, quarticPolyI_quarticPoly, quarticI_def]
  ring

/-- Explicit `g₃` formula `α γ ε + 2 β γ δ - α δ² - β² ε - γ³` for a binomial quartic. -/
theorem weierstrassG3_binomial (α β γ δ ε : ℝ) :
    weierstrassG3 (quarticPoly α (4 * β) (6 * γ) (4 * δ) ε) =
      α * γ * ε + 2 * β * γ * δ - α * δ ^ 2 - β ^ 2 * ε - γ ^ 3 := by
  rw [weierstrassG3_def, quarticPolyJ_quarticPoly, quarticJ_def]
  ring

/-- Invariant `g₂ₕ = c₁⁴ / 12` of `R₁` under `(C₂)`. -/
def g2h (c₁ : ℝ) : ℝ := c₁ ^ 4 / 12

/-- Definitional unfolding of `g2h`. -/
lemma g2h_def (c₁ : ℝ) : g2h c₁ = c₁ ^ 4 / 12 := by rfl

/-- Evaluation of `g2h`. -/
@[simp, grind =] lemma g2h_apply (c₁ : ℝ) : g2h c₁ = c₁ ^ 4 / 12 := by rfl

/-- Corrected invariant `g₃ₕ = -c₁⁶ / 216` of `R₁` under `(C₂)`. -/
def g3h (c₁ : ℝ) : ℝ := -c₁ ^ 6 / 216

/-- Definitional unfolding of `g3h`. -/
lemma g3h_def (c₁ : ℝ) : g3h c₁ = -c₁ ^ 6 / 216 := by rfl

/-- Evaluation of `g3h`. -/
@[simp, grind =] lemma g3h_apply (c₁ : ℝ) : g3h c₁ = -c₁ ^ 6 / 216 := by rfl

/-- Printed value `-c₁⁶ / 256` from Equation (10) (recorded for errata verification). -/
def g3hPaperErratum (c₁ : ℝ) : ℝ := -c₁ ^ 6 / 256

/-- Definitional unfolding of `g3hPaperErratum`. -/
lemma g3hPaperErratum_def (c₁ : ℝ) : g3hPaperErratum c₁ = -c₁ ^ 6 / 256 := by rfl

/-- Evaluation of `g3hPaperErratum`. -/
@[simp, grind =] lemma g3hPaperErratum_apply (c₁ : ℝ) :
    g3hPaperErratum c₁ = -c₁ ^ 6 / 256 := by rfl

/-- Invariant `g₂ₜ = c₁² / 48` of `R₂` under `(C₂)`. -/
def g2t (c₁ : ℝ) : ℝ := c₁ ^ 2 / 48

/-- Definitional unfolding of `g2t`. -/
lemma g2t_def (c₁ : ℝ) : g2t c₁ = c₁ ^ 2 / 48 := by rfl

/-- Evaluation of `g2t`. -/
@[simp, grind =] lemma g2t_apply (c₁ : ℝ) : g2t c₁ = c₁ ^ 2 / 48 := by rfl

/-- Invariant `g₃ₜ = c₁³ / 1728` of `R₂` under `(C₂)`. -/
def g3t (c₁ : ℝ) : ℝ := c₁ ^ 3 / 1728

/-- Definitional unfolding of `g3t`. -/
lemma g3t_def (c₁ : ℝ) : g3t c₁ = c₁ ^ 3 / 1728 := by rfl

/-- Evaluation of `g3t`. -/
@[simp, grind =] lemma g3t_apply (c₁ : ℝ) : g3t c₁ = c₁ ^ 3 / 1728 := by rfl

/-! ### NLSE ansatz, consistency residuals, and Biermann–Weierstrass expression -/

/-- Ansatz `Ψ(t, z) = (f(t, z) + i d(z)) exp(i φ(z))` of Equation (1). -/
def psiAnsatz (f : ℝ → ℝ → ℝ) (d phi : ℝ → ℝ) (t z : ℝ) : ℂ :=
  ((f t z : ℂ) + Complex.I * (d z : ℂ)) * Complex.exp (Complex.I * (phi z : ℂ))

/-- Definitional unfolding of `psiAnsatz`. -/
lemma psiAnsatz_def (f : ℝ → ℝ → ℝ) (d phi : ℝ → ℝ) (t z : ℝ) :
    psiAnsatz f d phi t z =
      ((f t z : ℂ) + Complex.I * (d z : ℂ)) * Complex.exp (Complex.I * (phi z : ℂ)) := by rfl

/-- General compatibility residual `f_z(t, z) - d(z) (c₁ - 3 a h(z) - a f(t, z)²)`. -/
def consistencyResidual (a c₁ : ℝ) (f : ℝ → ℝ → ℝ) (d h : ℝ → ℝ)
    (t z : ℝ) : ℝ :=
  deriv (fun s ↦ f t s) z - d z * (c₁ - 3 * a * h z - a * f t z ^ 2)

/-- Definitional unfolding of `consistencyResidual`. -/
lemma consistencyResidual_def (a c₁ : ℝ) (f : ℝ → ℝ → ℝ) (d h : ℝ → ℝ) (t z : ℝ) :
    consistencyResidual a c₁ f d h t z =
      deriv (fun s ↦ f t s) z - d z * (c₁ - 3 * a * h z - a * f t z ^ 2) := by rfl

/-- Literal Equation (5) residual `T` using `d(z) = sign(z) √(h(z))`. -/
def literalEq5Residual (a c₁ : ℝ) (f : ℝ → ℝ → ℝ) (h : ℝ → ℝ)
    (t z : ℝ) : ℝ :=
  consistencyResidual a c₁ f (fun s ↦ Real.sign s * Real.sqrt (h s)) h t z

/-- Definitional unfolding of `literalEq5Residual`. -/
lemma literalEq5Residual_def (a c₁ : ℝ) (f : ℝ → ℝ → ℝ) (h : ℝ → ℝ) (t z : ℝ) :
    literalEq5Residual a c₁ f h t z =
      deriv (fun s ↦ f t s) z -
        Real.sign z * Real.sqrt (h z) * (c₁ - 3 * a * h z - a * f t z ^ 2) := by rfl

/-- Sign-repaired Equation (5) residual `T_corr` using `d(z) = -sign(z) √(h(z))`. -/
def repairedEq5Residual (a c₁ : ℝ) (f : ℝ → ℝ → ℝ) (h : ℝ → ℝ)
    (t z : ℝ) : ℝ :=
  consistencyResidual a c₁ f (fun s ↦ -Real.sign s * Real.sqrt (h s)) h t z

/-- Definitional unfolding of `repairedEq5Residual`. -/
lemma repairedEq5Residual_def (a c₁ : ℝ) (f : ℝ → ℝ → ℝ) (h : ℝ → ℝ) (t z : ℝ) :
    repairedEq5Residual a c₁ f h t z =
      deriv (fun s ↦ f t s) z +
        Real.sign z * Real.sqrt (h z) * (c₁ - 3 * a * h z - a * f t z ^ 2) := by
  rw [repairedEq5Residual, consistencyResidual_def]; ring

/-- Biermann–Weierstrass solution formula of Equation (12) for `(f_t)² = R₂(f, z)`. -/
def biermannWeierstrass (a c₁ c₂ c₃ : ℝ) (h f₀ wp wp' : ℝ → ℝ)
    (t z : ℝ) : ℝ :=
  let α₂ := r2Alpha a
  let γ₂ := r2Gamma a c₁ (h z)
  let δ₂ := r2Delta a c₁ c₂ c₃ (h z)
  let ε₂ := r2Epsilon a c₁ c₂ (h z)
  let r₂₀ := r2Eval a c₁ c₂ c₃ (h z) (f₀ z)
  let num := -2 * γ₂ * δ₂ - (5 * γ₂ ^ 2 - α₂ * ε₂) * f₀ z +
    2 * α₂ * δ₂ * f₀ z ^ 2 +
    4 * wp t * (δ₂ + 2 * γ₂ * f₀ z + wp t * f₀ z) +
    2 * wp' t * Real.sqrt r₂₀
  let den := (2 * wp t - γ₂ - α₂ * f₀ z ^ 2) ^ 2 - α₂ * r₂₀
  num / den

/-- Definitional unfolding of `biermannWeierstrass`. -/
lemma biermannWeierstrass_def (a c₁ c₂ c₃ : ℝ) (h f₀ wp wp' : ℝ → ℝ) (t z : ℝ) :
    biermannWeierstrass a c₁ c₂ c₃ h f₀ wp wp' t z =
      (-2 * r2Gamma a c₁ (h z) * r2Delta a c₁ c₂ c₃ (h z) -
        (5 * r2Gamma a c₁ (h z) ^ 2 - r2Alpha a * r2Epsilon a c₁ c₂ (h z)) * f₀ z +
        2 * r2Alpha a * r2Delta a c₁ c₂ c₃ (h z) * f₀ z ^ 2 +
        4 * wp t * (r2Delta a c₁ c₂ c₃ (h z) + 2 * r2Gamma a c₁ (h z) * f₀ z + wp t * f₀ z) +
        2 * wp' t * Real.sqrt (r2Eval a c₁ c₂ c₃ (h z) (f₀ z))) /
      ((2 * wp t - r2Gamma a c₁ (h z) - r2Alpha a * f₀ z ^ 2) ^ 2 -
        r2Alpha a * r2Eval a c₁ c₂ c₃ (h z) (f₀ z)) := by rfl

/-- Degenerate Weierstrass function `℘(t; g₂ₜ, g₃ₜ)`: hyperbolic `sinh⁻²` for `c₁ < 0`
and corrected trigonometric `sin⁻²` for `c₁ > 0`. -/
def wpBranch (c₁ t : ℝ) : ℝ :=
  if c₁ < 0 then
    Real.sqrt (g2t c₁ / 12) *
      (1 + 3 * (Real.sinh (Real.sqrt (3 * Real.sqrt (g2t c₁ / 12)) * t))⁻¹ ^ 2)
  else
    -Real.sqrt (g2t c₁ / 12) *
      (1 - 3 * (Real.sin (Real.sqrt (3 * Real.sqrt (g2t c₁ / 12)) * t))⁻¹ ^ 2)

/-- Definitional unfolding of `wpBranch`. -/
lemma wpBranch_def (c₁ t : ℝ) :
    wpBranch c₁ t =
      if c₁ < 0 then
        Real.sqrt (g2t c₁ / 12) *
          (1 + 3 * (Real.sinh (Real.sqrt (3 * Real.sqrt (g2t c₁ / 12)) * t))⁻¹ ^ 2)
      else
        -Real.sqrt (g2t c₁ / 12) *
          (1 - 3 * (Real.sin (Real.sqrt (3 * Real.sqrt (g2t c₁ / 12)) * t))⁻¹ ^ 2) := by rfl

/-- Printed hyperbolic `sinh⁻²` branch for `c₁ > 0` after Equation (13) (recorded for errata
verification). -/
def wpBranchPaperErratum (c₁ t : ℝ) : ℝ :=
  -Real.sqrt (g2t c₁ / 12) *
    (1 - 3 * (Real.sinh (Real.sqrt (3 * Real.sqrt (g2t c₁ / 12)) * t))⁻¹ ^ 2)

/-- Definitional unfolding of `wpBranchPaperErratum`. -/
lemma wpBranchPaperErratum_def (c₁ t : ℝ) :
    wpBranchPaperErratum c₁ t =
      -Real.sqrt (g2t c₁ / 12) *
        (1 - 3 * (Real.sinh (Real.sqrt (3 * Real.sqrt (g2t c₁ / 12)) * t))⁻¹ ^ 2) := by rfl

/-- Sufficient denominator criterion `K` from Equation (17):
`α₂ f₀(z)² + γ₂(z) - √(g₂ₜ / 12)`. -/
def kCriterion (a c₁ : ℝ) (h f₀ : ℝ → ℝ) (z : ℝ) : ℝ :=
  r2Alpha a * f₀ z ^ 2 + r2Gamma a c₁ (h z) - Real.sqrt (g2t c₁ / 12)

/-- Definitional unfolding of `kCriterion`. -/
lemma kCriterion_def (a c₁ : ℝ) (h f₀ : ℝ → ℝ) (z : ℝ) :
    kCriterion a c₁ h f₀ z =
      r2Alpha a * f₀ z ^ 2 + r2Gamma a c₁ (h z) - Real.sqrt (g2t c₁ / 12) := by rfl

/-- Sharper denominator criterion `α₂ f₀(z)² + γ₂(z) - 2 √(g₂ₜ / 12)` ensuring Equation (16)
when `℘(t) ≥ √(g₂ₜ / 12)`. -/
def kCriterionSharp (a c₁ : ℝ) (h f₀ : ℝ → ℝ) (z : ℝ) : ℝ :=
  r2Alpha a * f₀ z ^ 2 + r2Gamma a c₁ (h z) - 2 * Real.sqrt (g2t c₁ / 12)

/-- Definitional unfolding of `kCriterionSharp`. -/
lemma kCriterionSharp_def (a c₁ : ℝ) (h f₀ : ℝ → ℝ) (z : ℝ) :
    kCriterionSharp a c₁ h f₀ z =
      r2Alpha a * f₀ z ^ 2 + r2Gamma a c₁ (h z) - 2 * Real.sqrt (g2t c₁ / 12) := by rfl

/-! ### Explicit hyperbolic breather profiles on `P_C` -/

/-- Simplified hyperbolic amplitude `h(z) = (8 c₂ / c₁) sinh²(c₁ z / 2) / cosh(c₁ z)` of
Equation (9). -/
def hSol (c₁ c₂ z : ℝ) : ℝ :=
  (8 * c₂ / c₁) * Real.sinh (c₁ * z / 2) ^ 2 / Real.cosh (c₁ * z)

/-- Definitional unfolding of `hSol`. -/
lemma hSol_def (c₁ c₂ z : ℝ) :
    hSol c₁ c₂ z =
      (8 * c₂ / c₁) * Real.sinh (c₁ * z / 2) ^ 2 / Real.cosh (c₁ * z) := by rfl

/-- Unsimplified hyperbolic formula of Equation (9) in terms of `g₂ₕ`. -/
def hEq9 (c₁ c₂ z : ℝ) : ℝ :=
  (24 * c₁ * c₂) /
    (5 * c₁ ^ 2 + Real.sqrt (12 * g2h c₁) *
      (1 + 3 * (Real.sinh (Real.sqrt (3 * Real.sqrt (g2h c₁ / 12)) * z))⁻¹ ^ 2))

/-- Definitional unfolding of `hEq9`. -/
lemma hEq9_def (c₁ c₂ z : ℝ) :
    hEq9 c₁ c₂ z =
      (24 * c₁ * c₂) /
        (5 * c₁ ^ 2 + Real.sqrt (12 * g2h c₁) *
          (1 + 3 * (Real.sinh (Real.sqrt (3 * Real.sqrt (g2h c₁ / 12)) * z))⁻¹ ^ 2)) := by
  rfl

/-- Imaginary amplitude `d(z) = -sign(z) √(h(z))` compatible with `d_z = 2 δ₂ ≤ 0`. -/
def dSol (c₁ c₂ z : ℝ) : ℝ :=
  -Real.sign z * Real.sqrt (hSol c₁ c₂ z)

/-- Definitional unfolding of `dSol`. -/
lemma dSol_def (c₁ c₂ z : ℝ) :
    dSol c₁ c₂ z = -Real.sign z * Real.sqrt (hSol c₁ c₂ z) := by rfl

/-- Smooth representation of `dSol` via `sinh(|c₁| z / 2) / √(cosh(c₁ z))`. -/
def dSolSmooth (c₁ c₂ z : ℝ) : ℝ :=
  -Real.sqrt (8 * c₂ / c₁) * Real.sinh (|c₁| * z / 2) / Real.sqrt (Real.cosh (c₁ * z))

/-- Definitional unfolding of `dSolSmooth`. -/
lemma dSolSmooth_def (c₁ c₂ z : ℝ) :
    dSolSmooth c₁ c₂ z =
      -Real.sqrt (8 * c₂ / c₁) * Real.sinh (|c₁| * z / 2) /
        Real.sqrt (Real.cosh (c₁ * z)) := by rfl

/-- Phase function `φ(z) = c₁ z / 2 + arctan(tanh(c₁ z / 2))` of Equation (11). -/
def phiSol (c₁ z : ℝ) : ℝ :=
  c₁ * z / 2 + Real.arctan (Real.tanh (c₁ * z / 2))

/-- Definitional unfolding of `phiSol`. -/
lemma phiSol_def (c₁ z : ℝ) :
    phiSol c₁ z = c₁ * z / 2 + Real.arctan (Real.tanh (c₁ * z / 2)) := by rfl

/-- Initial profile `f₀(z)` selected by condition `(C₃)`, Equations (26)–(27). -/
def f0Sol (c₁ c₂ z : ℝ) : ℝ :=
  if c₁ < 0 then
    2 * Real.sqrt (c₂ / c₁) *
      ((Real.sqrt (1 + Real.cosh (c₁ * z)) - 2) / Real.sqrt (Real.cosh (c₁ * z)))
  else
    -2 * Real.sqrt (c₂ / c₁) *
      ((Real.sqrt (1 + Real.cosh (c₁ * z)) + 2) / Real.sqrt (Real.cosh (c₁ * z)))

/-- Definitional unfolding of `f0Sol`. -/
lemma f0Sol_def (c₁ c₂ z : ℝ) :
    f0Sol c₁ c₂ z =
      if c₁ < 0 then
        2 * Real.sqrt (c₂ / c₁) *
          ((Real.sqrt (1 + Real.cosh (c₁ * z)) - 2) / Real.sqrt (Real.cosh (c₁ * z)))
      else
        -2 * Real.sqrt (c₂ / c₁) *
          ((Real.sqrt (1 + Real.cosh (c₁ * z)) + 2) / Real.sqrt (Real.cosh (c₁ * z))) := by
  rfl

/-- Closed-form real breather profile `f(t, z)` for all `(a, c₁, c₂, c₃) ∈ P_C`. -/
def fSol (c₁ c₂ t z : ℝ) : ℝ :=
  let ω := Real.sqrt (|c₁| / 2)
  let amp := Real.sqrt (8 * c₂ / c₁)
  if c₁ < 0 then
    amp * (-Real.cosh (ω * t) * Real.cosh (c₁ * z / 2) +
      Real.sqrt 2 * Real.sinh (c₁ * z / 2) ^ 2) /
      (Real.sqrt (Real.cosh (c₁ * z)) *
        (Real.cosh (ω * t) + Real.sqrt 2 * Real.cosh (c₁ * z / 2)))
  else
    amp * (Real.cos (ω * t) * Real.cosh (c₁ * z / 2) +
      Real.sqrt 2 * Real.sinh (c₁ * z / 2) ^ 2) /
      (Real.sqrt (Real.cosh (c₁ * z)) *
        (Real.cos (ω * t) - Real.sqrt 2 * Real.cosh (c₁ * z / 2)))

/-- Definitional unfolding of `fSol`. -/
lemma fSol_def (c₁ c₂ t z : ℝ) :
    fSol c₁ c₂ t z =
      if c₁ < 0 then
        Real.sqrt (8 * c₂ / c₁) *
          (-Real.cosh (Real.sqrt (|c₁| / 2) * t) * Real.cosh (c₁ * z / 2) +
            Real.sqrt 2 * Real.sinh (c₁ * z / 2) ^ 2) /
          (Real.sqrt (Real.cosh (c₁ * z)) *
            (Real.cosh (Real.sqrt (|c₁| / 2) * t) + Real.sqrt 2 * Real.cosh (c₁ * z / 2)))
      else
        Real.sqrt (8 * c₂ / c₁) *
          (Real.cos (Real.sqrt (|c₁| / 2) * t) * Real.cosh (c₁ * z / 2) +
            Real.sqrt 2 * Real.sinh (c₁ * z / 2) ^ 2) /
          (Real.sqrt (Real.cosh (c₁ * z)) *
            (Real.cos (Real.sqrt (|c₁| / 2) * t) - Real.sqrt 2 * Real.cosh (c₁ * z / 2))) := by
  rfl

/-- Closed-form simplified NLSE breather wave function `Ψ(t, z)` for all parameters in `P_C`. -/
def psiSol (c₁ c₂ t z : ℝ) : ℂ :=
  let ω := Real.sqrt (|c₁| / 2)
  let amp : ℂ := (Real.sqrt (8 * c₂ / c₁) : ℂ)
  let phase := Complex.exp (Complex.I * ((c₁ * z / 2 : ℝ) : ℂ))
  if c₁ < 0 then
    amp *
      (((-Real.cosh (ω * t) : ℝ) : ℂ) +
        Complex.I * ((Real.sqrt 2 * Real.sinh (c₁ * z / 2) : ℝ) : ℂ)) /
      (((Real.cosh (ω * t) + Real.sqrt 2 * Real.cosh (c₁ * z / 2) : ℝ) : ℂ)) * phase
  else
    amp *
      (((Real.cos (ω * t) : ℝ) : ℂ) +
        Complex.I * ((Real.sqrt 2 * Real.sinh (c₁ * z / 2) : ℝ) : ℂ)) /
      (((Real.cos (ω * t) - Real.sqrt 2 * Real.cosh (c₁ * z / 2) : ℝ) : ℂ)) * phase

/-- Definitional unfolding of `psiSol`. -/
lemma psiSol_def (c₁ c₂ t z : ℝ) :
    psiSol c₁ c₂ t z =
      if c₁ < 0 then
        (Real.sqrt (8 * c₂ / c₁) : ℂ) *
          (((-Real.cosh (Real.sqrt (|c₁| / 2) * t) : ℝ) : ℂ) +
            Complex.I * ((Real.sqrt 2 * Real.sinh (c₁ * z / 2) : ℝ) : ℂ)) /
          (((Real.cosh (Real.sqrt (|c₁| / 2) * t) +
            Real.sqrt 2 * Real.cosh (c₁ * z / 2) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((c₁ * z / 2 : ℝ) : ℂ))
      else
        (Real.sqrt (8 * c₂ / c₁) : ℂ) *
          (((Real.cos (Real.sqrt (|c₁| / 2) * t) : ℝ) : ℂ) +
            Complex.I * ((Real.sqrt 2 * Real.sinh (c₁ * z / 2) : ℝ) : ℂ)) /
          (((Real.cos (Real.sqrt (|c₁| / 2) * t) -
            Real.sqrt 2 * Real.cosh (c₁ * z / 2) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((c₁ * z / 2 : ℝ) : ℂ)) := by rfl

/-- Bright-solitary profile `h(z) = cosh²(z) / cosh(2 z)` for `h₀ = 1` in Example 2,
Equation (33). -/
def brightHSol (z : ℝ) : ℝ :=
  Real.cosh z ^ 2 / Real.cosh (2 * z)

/-- Definitional unfolding of `brightHSol`. -/
lemma brightHSol_def (z : ℝ) : brightHSol z = Real.cosh z ^ 2 / Real.cosh (2 * z) := by rfl

/-! ### Rational `(C₂^*)` Peregrine breather profiles (Section 5) -/

/-- Rational squared imaginary amplitude `h(z) = 16 c₁ c₂ z² / (9 + 4 c₁² z²)` associated with
condition `(C₂^*)`. -/
def rationalHSol (c₁ c₂ z : ℝ) : ℝ :=
  16 * c₁ * c₂ * z ^ 2 / (9 + 4 * c₁ ^ 2 * z ^ 2)

/-- Definitional unfolding of `rationalHSol`. -/
lemma rationalHSol_def (c₁ c₂ z : ℝ) :
    rationalHSol c₁ c₂ z = 16 * c₁ * c₂ * z ^ 2 / (9 + 4 * c₁ ^ 2 * z ^ 2) := by rfl

/-- Smooth imaginary amplitude `d(z)` for the rational `(C₂^*)` Peregrine family (`c₁ > 0`). -/
def rationalDSol (c₁ c₂ z : ℝ) : ℝ :=
  -Real.sqrt (4 * c₂ / c₁) * (2 * (c₁ / 3) * z) /
    Real.sqrt (1 + 4 * (c₁ / 3) ^ 2 * z ^ 2)

/-- Definitional unfolding of `rationalDSol`. -/
lemma rationalDSol_def (c₁ c₂ z : ℝ) :
    rationalDSol c₁ c₂ z =
      -Real.sqrt (4 * c₂ / c₁) * (2 * (c₁ / 3) * z) /
        Real.sqrt (1 + 4 * (c₁ / 3) ^ 2 * z ^ 2) := by rfl

/-- Phase function `φ(z) = (c₁ / 3) z + arctan((2 / 3) c₁ z)` for the `(C₂^*)` Peregrine
family. -/
def rationalPhiSol (c₁ z : ℝ) : ℝ :=
  c₁ * z / 3 + Real.arctan (2 * c₁ * z / 3)

/-- Definitional unfolding of `rationalPhiSol`. -/
lemma rationalPhiSol_def (c₁ z : ℝ) :
    rationalPhiSol c₁ z = c₁ * z / 3 + Real.arctan (2 * c₁ * z / 3) := by rfl

/-- Real profile `f(t, z)` for the rational `(C₂^*)` Peregrine breather (`c₁ > 0`). -/
def rationalFSol (c₁ c₂ t z : ℝ) : ℝ :=
  let β := c₁ / 3
  let u := 2 * β * t ^ 2
  let v := 4 * β ^ 2 * z ^ 2
  Real.sqrt (4 * c₂ / c₁) * (u - 3 * v - 3) /
    (Real.sqrt (1 + v) * (1 + u + v))

/-- Definitional unfolding of `rationalFSol`. -/
lemma rationalFSol_def (c₁ c₂ t z : ℝ) :
    rationalFSol c₁ c₂ t z =
      Real.sqrt (4 * c₂ / c₁) *
        (2 * (c₁ / 3) * t ^ 2 - 12 * (c₁ / 3) ^ 2 * z ^ 2 - 3) /
        (Real.sqrt (1 + 4 * (c₁ / 3) ^ 2 * z ^ 2) *
          (1 + 2 * (c₁ / 3) * t ^ 2 + 4 * (c₁ / 3) ^ 2 * z ^ 2)) := by
  rw [rationalFSol]; ring

/-- Closed-form Peregrine rational breather `Ψ(t, z)` for `c₁ > 0` under `(C₂^*)`. -/
def rationalPsiSol (c₁ c₂ t z : ℝ) : ℂ :=
  let β := c₁ / 3
  let den : ℝ := 1 + 2 * β * t ^ 2 + 4 * β ^ 2 * z ^ 2
  (Real.sqrt (4 * c₂ / c₁) : ℂ) *
    (1 - 4 * (1 + 2 * Complex.I * ((β * z : ℝ) : ℂ)) / (den : ℂ)) *
    Complex.exp (Complex.I * ((β * z : ℝ) : ℂ))

/-- Definitional unfolding of `rationalPsiSol`. -/
lemma rationalPsiSol_def (c₁ c₂ t z : ℝ) :
    rationalPsiSol c₁ c₂ t z =
      (Real.sqrt (4 * c₂ / c₁) : ℂ) *
        (1 - 4 * (1 + 2 * Complex.I * (((c₁ / 3) * z : ℝ) : ℂ)) /
          ((1 + 2 * (c₁ / 3) * t ^ 2 + 4 * (c₁ / 3) ^ 2 * z ^ 2 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (((c₁ / 3) * z : ℝ) : ℂ)) := by rfl

end Papers.arxiv_2604_13838

end
end
