module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milan Korda, "Lyapunov stability of
   polynomial vector fields is undecidable", arXiv:2609.22058 (v2),
   https://arxiv.org/abs/2609.22058. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.CompactExit
public import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
public import PaperLib.Computability.EffectiveAlgebra.Polynomial.Multivariate
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2609_22058.LyapunovLift
public import Papers.arxiv_2609_22058.MonitorBase
public import Papers.arxiv_2609_22058.MonitorODE
public import Papers.arxiv_2609_22058.RegisterMachine

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Formula AST, Uniform Smoothing, and Smoothed Monitor ODE

Formalization of the formula representation, uniform smoothing (`\label{lem:smooth}`), and
smoothed monitor ODE `(f̂, ô)` (`\eqref{eq:smooth}`) from Section 5 (`\label{sec:roots}`) of
Milan Korda, *"Lyapunov stability of polynomial vector fields is undecidable"*
(`arXiv:2609.22058v2`), under standard Lean axioms.

## Main declarations

* **Formula AST & evaluation**: `Formula`, `Formula.eval`, `Formula.smooth`, `Formula.upperPoly`,
  `Formula.errPoly`, `Formula.smooth_bounds`, `Formula.contDiff_smooth`, `FormulaFamily`.
* **Monitor formulas & smoothing**: `monitorFieldFormula`, `monitorOutputFormula`,
  `monitorEpsilon`, `monitorErrPoly`, `monitorScalePoly`, `smoothedMonitorField`,
  `smoothedMonitorOutput`, `halting_bound_smoothedMonitor`, `nonhalt_diverges_smoothedMonitor`.

## Source correspondence

- `arnold_arxiv_v2.tex` (`arXiv:2609.22058v2`), Section 5:
  - Formula smoothing (`\label{lem:smooth}`): `Formula`, `Formula.smooth`, `Formula.upperPoly`,
    `Formula.errPoly`, `Formula.smooth_bounds`.
  - Smoothed monitor ODE (`\eqref{eq:smooth}`): `monitorScalePoly`, `smoothedMonitorField`,
    `smoothedMonitorOutput`, `halting_bound_smoothedMonitor`, `nonhalt_diverges_smoothedMonitor`.

-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2609_22058

/-! ### 1. Formula AST, Smoothing, and Lemma `lem:smooth` -/

section FormulaAST

/-- Symbolic real-arithmetic formula in `d` variables built from coordinates, rational constants,
addition, multiplication, and absolute value. -/
inductive Formula (d : ℕ) : Type
  /-- Variable coordinate `x_i`. -/
  | var (i : Fin d) : Formula d
  /-- Rational constant `c`. -/
  | const (c : ℚ) : Formula d
  /-- Sum `e₁ + e₂`. -/
  | add (e₁ e₂ : Formula d) : Formula d
  /-- Product `e₁ * e₂`. -/
  | mul (e₁ e₂ : Formula d) : Formula d
  /-- Absolute value `|e|`. -/
  | abs (e : Formula d) : Formula d

namespace Formula

/-- Number of absolute-value nodes in a formula. -/
def numAbs {d : ℕ} : Formula d → ℕ
  | .var _ => 0
  | .const _ => 0
  | .add e₁ e₂ => e₁.numAbs + e₂.numAbs
  | .mul e₁ e₂ => e₁.numAbs + e₂.numAbs
  | .abs e => e.numAbs + 1

@[simp] lemma numAbs_var {d : ℕ} (i : Fin d) : (var i).numAbs = 0 := rfl
@[simp] lemma numAbs_const {d : ℕ} (c : ℚ) : (const (d := d) c).numAbs = 0 := rfl
@[simp] lemma numAbs_add {d : ℕ} (e₁ e₂ : Formula d) :
    (add e₁ e₂).numAbs = e₁.numAbs + e₂.numAbs := rfl
@[simp] lemma numAbs_mul {d : ℕ} (e₁ e₂ : Formula d) :
    (mul e₁ e₂).numAbs = e₁.numAbs + e₂.numAbs := rfl
@[simp] lemma numAbs_abs {d : ℕ} (e : Formula d) : (abs e).numAbs = e.numAbs + 1 := rfl

/-- Negation `-e = (-1) * e` as a formula. -/
def neg {d : ℕ} (e : Formula d) : Formula d := mul (const (-1)) e
/-- Subtraction `e₁ - e₂ = e₁ + (-e₂)` as a formula. -/
def sub {d : ℕ} (e₁ e₂ : Formula d) : Formula d := add e₁ (neg e₂)
/-- Rational scalar multiple `q * e` as a formula. -/
def smulQ {d : ℕ} (q : ℚ) (e : Formula d) : Formula d := mul (const q) e
/-- Square `e * e` as a formula. -/
def sq {d : ℕ} (e : Formula d) : Formula d := mul e e
/-- Cube `e * (e * e)` as a formula. -/
def cube {d : ℕ} (e : Formula d) : Formula d := mul e (mul e e)
/-- Positive part `[e]_+ = (1/2) * (e + |e|)` as a formula. -/
def posPartF {d : ℕ} (e : Formula d) : Formula d := smulQ (1 / 2) (add e (abs e))
/-- Saturation `sat(e) = (1/2) * ((|e| - |e - 1|) + 1)` as a formula. -/
def satF {d : ℕ} (e : Formula d) : Formula d :=
  smulQ (1 / 2) (add (sub (abs e) (abs (sub e (const 1)))) (const 1))
/-- Bump `χ(e) = sat(2 - 8 * |e|)` as a formula. -/
def bumpF {d : ℕ} (e : Formula d) : Formula d := satF (sub (const 2) (smulQ 8 (abs e)))
/-- Zero test `Z(e) = sat(3/2 - 2 * e)` as a formula. -/
def zeroTestF {d : ℕ} (e : Formula d) : Formula d := satF (sub (const (3 / 2)) (smulQ 2 e))

/-- Finite sum `∑ i : Fin n, f i` as a formula. -/
def sumFin {d : ℕ} : {n : ℕ} → (Fin n → Formula d) → Formula d
  | 0, _ => const 0
  | _ + 1, f => add (f 0) (sumFin fun i ↦ f i.succ)

lemma neg_def {d : ℕ} (e : Formula d) : neg e = mul (const (-1)) e := rfl
lemma sub_def {d : ℕ} (e₁ e₂ : Formula d) : sub e₁ e₂ = add e₁ (neg e₂) := rfl
lemma smulQ_def {d : ℕ} (q : ℚ) (e : Formula d) : smulQ q e = mul (const q) e := rfl
lemma sq_def {d : ℕ} (e : Formula d) : sq e = mul e e := rfl
lemma cube_def {d : ℕ} (e : Formula d) : cube e = mul e (mul e e) := rfl
lemma posPartF_def {d : ℕ} (e : Formula d) : posPartF e = smulQ (1 / 2) (add e (abs e)) := rfl
lemma satF_def {d : ℕ} (e : Formula d) :
    satF e = smulQ (1 / 2) (add (sub (abs e) (abs (sub e (const 1)))) (const 1)) := rfl
lemma bumpF_def {d : ℕ} (e : Formula d) : bumpF e = satF (sub (const 2) (smulQ 8 (abs e))) := rfl
lemma zeroTestF_def {d : ℕ} (e : Formula d) :
    zeroTestF e = satF (sub (const (3 / 2)) (smulQ 2 e)) := rfl

/-- Exact evaluation `Formula.eval e x` on `Fin d → ℝ`. -/
def eval {d : ℕ} : Formula d → (Fin d → ℝ) → ℝ
  | .var i, x => x i
  | .const c, _ => (c : ℝ)
  | .add e₁ e₂, x => e₁.eval x + e₂.eval x
  | .mul e₁ e₂, x => e₁.eval x * e₂.eval x
  | .abs e, x => |e.eval x|

@[simp] lemma eval_var {d : ℕ} (i : Fin d) (x : Fin d → ℝ) : (var i).eval x = x i := rfl
@[simp] lemma eval_const {d : ℕ} (c : ℚ) (x : Fin d → ℝ) :
    (const (d := d) c).eval x = (c : ℝ) := rfl
@[simp] lemma eval_add {d : ℕ} (e₁ e₂ : Formula d) (x : Fin d → ℝ) :
    (add e₁ e₂).eval x = e₁.eval x + e₂.eval x := rfl
@[simp] lemma eval_mul {d : ℕ} (e₁ e₂ : Formula d) (x : Fin d → ℝ) :
    (mul e₁ e₂).eval x = e₁.eval x * e₂.eval x := rfl
@[simp] lemma eval_abs {d : ℕ} (e : Formula d) (x : Fin d → ℝ) :
    (abs e).eval x = |e.eval x| := rfl
@[simp] lemma eval_neg {d : ℕ} (e : Formula d) (x : Fin d → ℝ) :
    (neg e).eval x = -(e.eval x) := by simp [neg_def]
@[simp] lemma eval_sub {d : ℕ} (e₁ e₂ : Formula d) (x : Fin d → ℝ) :
    (sub e₁ e₂).eval x = e₁.eval x - e₂.eval x := by simp [sub_def, sub_eq_add_neg]
@[simp] lemma eval_smulQ {d : ℕ} (q : ℚ) (e : Formula d) (x : Fin d → ℝ) :
    (smulQ q e).eval x = (q : ℝ) * e.eval x := by simp [smulQ_def]
@[simp] lemma eval_sq {d : ℕ} (e : Formula d) (x : Fin d → ℝ) :
    (sq e).eval x = (e.eval x) ^ 2 := by simp [sq_def, pow_two]
@[simp] lemma eval_cube {d : ℕ} (e : Formula d) (x : Fin d → ℝ) :
    (cube e).eval x = (e.eval x) ^ 3 := by simp [cube_def]; ring
@[simp] lemma eval_posPartF {d : ℕ} (e : Formula d) (x : Fin d → ℝ) :
    (posPartF e).eval x = posPart (e.eval x) := by
  rw [posPartF_def, eval_smulQ, eval_add, eval_abs, posPart_eq_half]; push_cast; ring
@[simp] lemma eval_satF {d : ℕ} (e : Formula d) (x : Fin d → ℝ) :
    (satF e).eval x = sat (e.eval x) := by
  rw [satF_def, sat_eq_half]; simp only [eval_smulQ, eval_add, eval_sub, eval_abs, eval_const]
  push_cast; ring
@[simp] lemma eval_bumpF {d : ℕ} (e : Formula d) (x : Fin d → ℝ) :
    (bumpF e).eval x = bump (e.eval x) := by
  rw [bumpF_def, eval_satF, bump_def]; simp only [eval_sub, eval_const, eval_smulQ, eval_abs]
  push_cast; rfl
@[simp] lemma eval_zeroTestF {d : ℕ} (e : Formula d) (x : Fin d → ℝ) :
    (zeroTestF e).eval x = zeroTest (e.eval x) := by
  rw [zeroTestF_def, eval_satF, zeroTest_def]; simp only [eval_sub, eval_const, eval_smulQ]
  push_cast; rfl
@[simp] lemma eval_sumFin {d : ℕ} : {n : ℕ} → (f : Fin n → Formula d) → (x : Fin d → ℝ) →
    (sumFin f).eval x = ∑ i : Fin n, (f i).eval x
  | 0, _, _ => by simp [sumFin]
  | _ + 1, f, x => by simp [sumFin, Fin.sum_univ_succ, eval_sumFin]

/-- Smoothed formula `Ê(x)` replacing each `|E'|` inside out by `√(Ê'^2 + L(x)^{-2})`. -/
noncomputable def smooth {d : ℕ} (L : (Fin d → ℝ) → ℝ) : Formula d → (Fin d → ℝ) → ℝ
  | .var i, x => x i
  | .const c, _ => (c : ℝ)
  | .add e₁ e₂, x => e₁.smooth L x + e₂.smooth L x
  | .mul e₁ e₂, x => e₁.smooth L x * e₂.smooth L x
  | .abs e, x => Real.sqrt ((e.smooth L x) ^ 2 + (L x)⁻¹ ^ 2)

@[simp] lemma smooth_var {d : ℕ} (L : (Fin d → ℝ) → ℝ) (i : Fin d) (x : Fin d → ℝ) :
    (var i).smooth L x = x i := rfl
@[simp] lemma smooth_const {d : ℕ} (L : (Fin d → ℝ) → ℝ) (c : ℚ) (x : Fin d → ℝ) :
    (const (d := d) c).smooth L x = (c : ℝ) := rfl
@[simp] lemma smooth_add {d : ℕ} (L : (Fin d → ℝ) → ℝ) (e₁ e₂ : Formula d) (x : Fin d → ℝ) :
    (add e₁ e₂).smooth L x = e₁.smooth L x + e₂.smooth L x := rfl
@[simp] lemma smooth_mul {d : ℕ} (L : (Fin d → ℝ) → ℝ) (e₁ e₂ : Formula d) (x : Fin d → ℝ) :
    (mul e₁ e₂).smooth L x = e₁.smooth L x * e₂.smooth L x := rfl
@[simp] lemma smooth_abs {d : ℕ} (L : (Fin d → ℝ) → ℝ) (e : Formula d) (x : Fin d → ℝ) :
    (abs e).smooth L x = Real.sqrt ((e.smooth L x) ^ 2 + (L x)⁻¹ ^ 2) := rfl
lemma smooth_eq_eval_of_numAbs_zero {d : ℕ} (L : (Fin d → ℝ) → ℝ) :
    ∀ {e : Formula d}, e.numAbs = 0 → ∀ x, e.smooth L x = e.eval x
  | .var _, _, _ => rfl
  | .const _, _, _ => rfl
  | .add e₁ e₂, h, x => by
    simp only [numAbs_add, Nat.add_eq_zero_iff] at h
    simp [smooth_eq_eval_of_numAbs_zero L h.1 x, smooth_eq_eval_of_numAbs_zero L h.2 x]
  | .mul e₁ e₂, h, x => by
    simp only [numAbs_mul, Nat.add_eq_zero_iff] at h
    simp [smooth_eq_eval_of_numAbs_zero L h.1 x, smooth_eq_eval_of_numAbs_zero L h.2 x]
  | .abs _, h, _ => by simp at h

/-- Polynomial upper bound `U_E ∈ ℚ[x]` for `|E|` and `|Ê|`. -/
noncomputable def upperPoly {d : ℕ} : Formula d → MvPolynomial (Fin d) ℚ
  | .var i => 1 + MvPolynomial.X i ^ 2
  | .const c => 1 + MvPolynomial.C |c|
  | .add e₁ e₂ => e₁.upperPoly + e₂.upperPoly
  | .mul e₁ e₂ => e₁.upperPoly * e₂.upperPoly
  | .abs e => e.upperPoly + 1

/-- Polynomial error bound `V_E ∈ ℚ[x]` for `|Ê - E| ≤ V_E / L`. -/
noncomputable def errPoly {d : ℕ} : Formula d → MvPolynomial (Fin d) ℚ
  | .var _ => 0
  | .const _ => 0
  | .add e₁ e₂ => e₁.errPoly + e₂.errPoly
  | .mul e₁ e₂ => e₁.errPoly * e₂.upperPoly + e₁.upperPoly * e₂.errPoly
  | .abs e => e.errPoly + 1

@[simp] lemma upperPoly_var {d : ℕ} (i : Fin d) :
    (var i).upperPoly = 1 + MvPolynomial.X i ^ 2 := rfl
@[simp] lemma upperPoly_const {d : ℕ} (c : ℚ) :
    (const (d := d) c).upperPoly = 1 + MvPolynomial.C |c| := rfl
@[simp] lemma upperPoly_add {d : ℕ} (e₁ e₂ : Formula d) :
    (add e₁ e₂).upperPoly = e₁.upperPoly + e₂.upperPoly := rfl
@[simp] lemma upperPoly_mul {d : ℕ} (e₁ e₂ : Formula d) :
    (mul e₁ e₂).upperPoly = e₁.upperPoly * e₂.upperPoly := rfl
@[simp] lemma upperPoly_abs {d : ℕ} (e : Formula d) : (abs e).upperPoly = e.upperPoly + 1 := rfl
@[simp] lemma errPoly_var {d : ℕ} (i : Fin d) : (var i).errPoly = 0 := rfl
@[simp] lemma errPoly_const {d : ℕ} (c : ℚ) : (const (d := d) c).errPoly = 0 := rfl
@[simp] lemma errPoly_add {d : ℕ} (e₁ e₂ : Formula d) :
    (add e₁ e₂).errPoly = e₁.errPoly + e₂.errPoly := rfl
@[simp] lemma errPoly_mul {d : ℕ} (e₁ e₂ : Formula d) :
    (mul e₁ e₂).errPoly = e₁.errPoly * e₂.upperPoly + e₁.upperPoly * e₂.errPoly := rfl
@[simp] lemma errPoly_abs {d : ℕ} (e : Formula d) : (abs e).errPoly = e.errPoly + 1 := rfl

private lemma sqrt_sq_add_inv_sq_sub_abs_le {t l : ℝ} (hl : 1 ≤ l) :
    0 ≤ Real.sqrt (t ^ 2 + l⁻¹ ^ 2) - |t| ∧ Real.sqrt (t ^ 2 + l⁻¹ ^ 2) - |t| ≤ l⁻¹ := by
  have hl_pos : 0 < l := zero_lt_one.trans_le hl
  have h1 : |t| ^ 2 ≤ t ^ 2 + l⁻¹ ^ 2 := by rw [sq_abs]; linarith [sq_nonneg l⁻¹]
  have h2 : t ^ 2 + l⁻¹ ^ 2 ≤ (|t| + l⁻¹) ^ 2 := by
    rw [add_sq, sq_abs]
    linarith [mul_nonneg (mul_nonneg zero_le_two (abs_nonneg t)) (inv_nonneg.mpr hl_pos.le)]
  have hsq1 : |t| ≤ Real.sqrt (t ^ 2 + l⁻¹ ^ 2) :=
    (Real.sqrt_sq (abs_nonneg t)).symm.trans_le (Real.sqrt_le_sqrt h1)
  have hsq2 : Real.sqrt (t ^ 2 + l⁻¹ ^ 2) ≤ |t| + l⁻¹ :=
    (Real.sqrt_le_sqrt h2).trans_eq
      (Real.sqrt_sq (add_nonneg (abs_nonneg t) (inv_nonneg.mpr hl_pos.le)))
  exact ⟨sub_nonneg.mpr hsq1, sub_le_iff_le_add'.mpr hsq2⟩

/-- Lemma `lem:smooth`: polynomial upper and smoothing-error bounds on `|E|`, `|Ê|`, and
`|Ê - E|`. -/
theorem smooth_bounds {d : ℕ} (e : Formula d) (L : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ)
    (hL : 1 ≤ L x) :
    0 ≤ MvPolynomial.aeval x e.upperPoly ∧
    0 ≤ MvPolynomial.aeval x e.errPoly ∧
    |e.eval x| ≤ MvPolynomial.aeval x e.upperPoly ∧
    |e.smooth L x| ≤ MvPolynomial.aeval x e.upperPoly ∧
    |e.smooth L x - e.eval x| ≤ MvPolynomial.aeval x e.errPoly / L x := by
  have hL_pos : 0 < L x := zero_lt_one.trans_le hL
  have hLinv_le : (L x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL
  induction e with
  | var i =>
    have hvar : |x i| ≤ 1 + x i ^ 2 := by
      nlinarith [sq_nonneg (1 - |x i|), sq_abs (x i), abs_nonneg (x i)]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [upperPoly_var, map_add, map_one, map_pow, MvPolynomial.aeval_X]; positivity
    · simp only [errPoly_var, map_zero, le_rfl]
    · simpa [upperPoly_var] using hvar
    · simpa [upperPoly_var] using hvar
    · simp [errPoly_var]
  | const c =>
    have hc_le : |(c : ℝ)| ≤ 1 + |(c : ℝ)| := by linarith
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [upperPoly_const, map_add, map_one, MvPolynomial.aeval_C, eq_ratCast]
      positivity
    · simp only [errPoly_const, map_zero, le_rfl]
    · simp [upperPoly_const]
    · simp [upperPoly_const]
    · simp [errPoly_const]
  | add e₁ e₂ ih₁ ih₂ =>
    obtain ⟨hu1, hv1, he1, hs1, hd1⟩ := ih₁
    obtain ⟨hu2, hv2, he2, hs2, hd2⟩ := ih₂
    refine ⟨by simp; linarith, by simp; linarith, ?_, ?_, ?_⟩
    · simp only [eval_add, upperPoly_add, map_add]
      exact (abs_add_le _ _).trans (add_le_add he1 he2)
    · simp only [smooth_add, upperPoly_add, map_add]
      exact (abs_add_le _ _).trans (add_le_add hs1 hs2)
    · simp only [smooth_add, eval_add, errPoly_add, map_add, add_div]
      rw [show e₁.smooth L x + e₂.smooth L x - (e₁.eval x + e₂.eval x) =
        (e₁.smooth L x - e₁.eval x) + (e₂.smooth L x - e₂.eval x) by ring]
      exact (abs_add_le _ _).trans (add_le_add hd1 hd2)
  | mul e₁ e₂ ih₁ ih₂ =>
    obtain ⟨hu1, hv1, he1, hs1, hd1⟩ := ih₁
    obtain ⟨hu2, hv2, he2, hs2, hd2⟩ := ih₂
    refine ⟨by simp only [upperPoly_mul, map_mul]; exact mul_nonneg hu1 hu2,
      by simp only [errPoly_mul, map_add, map_mul]
         exact add_nonneg (mul_nonneg hv1 hu2) (mul_nonneg hu1 hv2), ?_, ?_, ?_⟩
    · simp only [eval_mul, upperPoly_mul, map_mul, abs_mul]
      exact mul_le_mul he1 he2 (abs_nonneg _) hu1
    · simp only [smooth_mul, upperPoly_mul, map_mul, abs_mul]
      exact mul_le_mul hs1 hs2 (abs_nonneg _) hu1
    · simp only [smooth_mul, eval_mul, errPoly_mul, map_add, map_mul]
      rw [show e₁.smooth L x * e₂.smooth L x - e₁.eval x * e₂.eval x =
        (e₁.smooth L x - e₁.eval x) * e₂.smooth L x + e₁.eval x * (e₂.smooth L x - e₂.eval x)
          by ring]
      calc |(e₁.smooth L x - e₁.eval x) * e₂.smooth L x +
              e₁.eval x * (e₂.smooth L x - e₂.eval x)|
          ≤ |e₁.smooth L x - e₁.eval x| * |e₂.smooth L x| +
              |e₁.eval x| * |e₂.smooth L x - e₂.eval x| := by
            grw [abs_add_le, abs_mul, abs_mul]
        _ ≤ (MvPolynomial.aeval x e₁.errPoly / L x) * MvPolynomial.aeval x e₂.upperPoly +
              MvPolynomial.aeval x e₁.upperPoly * (MvPolynomial.aeval x e₂.errPoly / L x) := by
            gcongr
        _ = (MvPolynomial.aeval x e₁.errPoly * MvPolynomial.aeval x e₂.upperPoly +
              MvPolynomial.aeval x e₁.upperPoly * MvPolynomial.aeval x e₂.errPoly) / L x := by ring
  | abs e ih =>
    obtain ⟨hu, hv, he, hs, hd⟩ := ih
    obtain ⟨hdiff_nn, hdiff_le⟩ := sqrt_sq_add_inv_sq_sub_abs_le (t := e.smooth L x) hL
    have hsqrt_nn : 0 ≤ Real.sqrt (e.smooth L x ^ 2 + (L x)⁻¹ ^ 2) := Real.sqrt_nonneg _
    refine ⟨by simp; linarith, by simp; linarith, ?_, ?_, ?_⟩
    · simp only [eval_abs, abs_abs, upperPoly_abs, map_add, map_one]; linarith
    · simp only [smooth_abs, abs_of_nonneg hsqrt_nn, upperPoly_abs, map_add, map_one]; linarith
    · simp only [smooth_abs, eval_abs, errPoly_abs, map_add, map_one]
      rw [show Real.sqrt (e.smooth L x ^ 2 + (L x)⁻¹ ^ 2) - |e.eval x| =
        (Real.sqrt (e.smooth L x ^ 2 + (L x)⁻¹ ^ 2) - |e.smooth L x|) +
        (|e.smooth L x| - |e.eval x|) by ring]
      calc |(Real.sqrt (e.smooth L x ^ 2 + (L x)⁻¹ ^ 2) - |e.smooth L x|) +
              (|e.smooth L x| - |e.eval x|)|
          ≤ |(Real.sqrt (e.smooth L x ^ 2 + (L x)⁻¹ ^ 2) - |e.smooth L x|)| +
              |(|e.smooth L x| - |e.eval x|)| := abs_add_le _ _
        _ ≤ (L x)⁻¹ + |e.smooth L x - e.eval x| := by
            rw [abs_of_nonneg hdiff_nn]
            exact add_le_add hdiff_le (abs_abs_sub_abs_le_abs_sub _ _)
        _ ≤ (L x)⁻¹ + MvPolynomial.aeval x e.errPoly / L x := add_le_add le_rfl hd
        _ = MvPolynomial.aeval x e.errPoly / L x + 1 / L x := by rw [inv_eq_one_div]; ring
        _ = (MvPolynomial.aeval x e.errPoly + 1) / L x := by rw [add_div]

/-- Smoothness (`C^∞`) of `e.smooth L` on `EuclideanSpace ℝ (Fin d)` when `L` is `C^∞` and bounded
below by `1`. -/
theorem contDiff_smooth {d : ℕ} (e : Formula d) {L : (Fin d → ℝ) → ℝ}
    (hL_diff : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin d) ↦ L (WithLp.ofLp x)))
    (hL_ge : ∀ x : EuclideanSpace ℝ (Fin d), 1 ≤ L (WithLp.ofLp x)) :
    ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin d) ↦ e.smooth L (WithLp.ofLp x)) := by
  induction e with
  | var i => exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) i).contDiff
  | const c => exact contDiff_const
  | add _ _ ih₁ ih₂ => exact ih₁.add ih₂
  | mul _ _ ih₁ ih₂ => exact ih₁.mul ih₂
  | abs e ih =>
    have hL_ne : ∀ x : EuclideanSpace ℝ (Fin d), L (WithLp.ofLp x) ≠ 0 :=
      fun x ↦ (zero_lt_one.trans_le (hL_ge x)).ne'
    have hinv : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin d) ↦ (L (WithLp.ofLp x))⁻¹) :=
      hL_diff.inv hL_ne
    have harg : ContDiff ℝ ⊤
        (fun x : EuclideanSpace ℝ (Fin d) ↦
          (e.smooth L (WithLp.ofLp x)) ^ 2 + (L (WithLp.ofLp x))⁻¹ ^ 2) :=
      (ih.pow 2).add (hinv.pow 2)
    have harg_ne : ∀ x : EuclideanSpace ℝ (Fin d),
        (e.smooth L (WithLp.ofLp x)) ^ 2 + (L (WithLp.ofLp x))⁻¹ ^ 2 ≠ 0 := fun x ↦ by
      have hpos : 0 < (L (WithLp.ofLp x))⁻¹ ^ 2 :=
        pow_pos (inv_pos.mpr (zero_lt_one.trans_le (hL_ge x))) 2
      linarith [sq_nonneg (e.smooth L (WithLp.ofLp x))]
    exact ContDiff.sqrt harg harg_ne

/-- Inductive certificate that an `ℕ`-indexed family of formulas varies only at computable
rational constants, preserving AST shape and `numAbs`. -/
inductive FormulaFamily {d : ℕ} : (ℕ → Formula d) → Prop
  /-- Constant variable leaf. -/
  | var (i : Fin d) : FormulaFamily (fun _ ↦ .var i)
  /-- Computable rational constant leaf. -/
  | const (c : ℕ → ℚ) (hc : Computable c) : FormulaFamily (fun n ↦ .const (c n))
  /-- Addition of two computable families. -/
  | add {e₁ e₂ : ℕ → Formula d} : FormulaFamily e₁ → FormulaFamily e₂ →
      FormulaFamily (fun n ↦ .add (e₁ n) (e₂ n))
  /-- Multiplication of two computable families. -/
  | mul {e₁ e₂ : ℕ → Formula d} : FormulaFamily e₁ → FormulaFamily e₂ →
      FormulaFamily (fun n ↦ .mul (e₁ n) (e₂ n))
  /-- Absolute value of a computable family. -/
  | abs {e : ℕ → Formula d} : FormulaFamily e → FormulaFamily (fun n ↦ .abs (e n))

namespace FormulaFamily

lemma const_fixed {d : ℕ} (c : ℚ) :
    FormulaFamily (fun _ : ℕ ↦ Formula.const (d := d) c) :=
  FormulaFamily.const (fun _ ↦ c) (Computable.const c)
lemma neg {d : ℕ} {e : ℕ → Formula d} (he : FormulaFamily e) :
    FormulaFamily (fun n ↦ (e n).neg) := (const_fixed (-1)).mul he
lemma sub {d : ℕ} {e₁ e₂ : ℕ → Formula d} (h₁ : FormulaFamily e₁) (h₂ : FormulaFamily e₂) :
    FormulaFamily (fun n ↦ (e₁ n).sub (e₂ n)) := h₁.add h₂.neg
lemma smulQ {d : ℕ} (q : ℚ) {e : ℕ → Formula d} (he : FormulaFamily e) :
    FormulaFamily (fun n ↦ (e n).smulQ q) := (const_fixed q).mul he
lemma sq {d : ℕ} {e : ℕ → Formula d} (he : FormulaFamily e) :
    FormulaFamily (fun n ↦ (e n).sq) := he.mul he
lemma cube {d : ℕ} {e : ℕ → Formula d} (he : FormulaFamily e) :
    FormulaFamily (fun n ↦ (e n).cube) := he.mul (he.mul he)
lemma posPartF {d : ℕ} {e : ℕ → Formula d} (he : FormulaFamily e) :
    FormulaFamily (fun n ↦ (e n).posPartF) := smulQ (1 / 2) (he.add he.abs)
lemma satF {d : ℕ} {e : ℕ → Formula d} (he : FormulaFamily e) :
    FormulaFamily (fun n ↦ (e n).satF) :=
  smulQ (1 / 2) ((he.abs.sub (he.sub (const_fixed 1)).abs).add (const_fixed 1))
lemma bumpF {d : ℕ} {e : ℕ → Formula d} (he : FormulaFamily e) :
    FormulaFamily (fun n ↦ (e n).bumpF) :=
  satF ((const_fixed 2).sub (smulQ 8 he.abs))
lemma zeroTestF {d : ℕ} {e : ℕ → Formula d} (he : FormulaFamily e) :
    FormulaFamily (fun n ↦ (e n).zeroTestF) :=
  satF ((const_fixed (3 / 2)).sub (smulQ 2 he))

lemma sumFin {d : ℕ} : {m : ℕ} → {f : ℕ → Fin m → Formula d} →
    (∀ i : Fin m, FormulaFamily (fun n ↦ f n i)) →
    FormulaFamily (fun n ↦ Formula.sumFin (f n))
  | 0, _, _ => const_fixed 0
  | _ + 1, _, hf => (hf 0).add (sumFin fun i ↦ hf i.succ)

/-- Every `FormulaFamily` has constant `numAbs` independent of `n`. -/
theorem numAbs_eq {d : ℕ} {e : ℕ → Formula d} (he : FormulaFamily e) (n : ℕ) :
    (e n).numAbs = (e 0).numAbs := by
  induction he with
  | var _ => rfl
  | const _ _ => rfl
  | add _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | mul _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | abs _ ih => simp [ih]

/-- `n ↦ (e n).upperPoly` is computable with degree bounded independently of `n`. -/
theorem computable_upperPoly {d : ℕ} {e : ℕ → Formula d} (he : FormulaFamily e) :
    Computable (fun n ↦ (e n).upperPoly) ∧ ∃ B : ℕ, ∀ n : ℕ, (e n).upperPoly.totalDegree ≤ B := by
  induction he with
  | var i => exact ⟨Computable.const _, 2, fun _ ↦ by
      refine (MvPolynomial.totalDegree_add _ _).trans ?_; simp⟩
  | const c hc =>
    refine ⟨?_, 0, fun n ↦ ?_⟩
    · exact ((Computable.const (1 : MvPolynomial (Fin d) ℚ)).add
        ((MvPolynomial.computable_C_fin d).comp (Computability.computable_rat_abs.comp hc))).of_eq
        fun n ↦ (upperPoly_const (c n)).symm
    · exact (MvPolynomial.totalDegree_add _ _).trans (by simp)
  | add _ _ ih₁ ih₂ =>
    obtain ⟨hc₁, B₁, hB₁⟩ := ih₁; obtain ⟨hc₂, B₂, hB₂⟩ := ih₂
    exact ⟨Computable.add hc₁ hc₂, max B₁ B₂, fun n ↦
      (MvPolynomial.totalDegree_add _ _).trans (max_le_max (hB₁ n) (hB₂ n))⟩
  | mul _ _ ih₁ ih₂ =>
    obtain ⟨hc₁, B₁, hB₁⟩ := ih₁; obtain ⟨hc₂, B₂, hB₂⟩ := ih₂
    exact ⟨Computable.mul hc₁ hc₂, B₁ + B₂, fun n ↦
      (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hB₁ n) (hB₂ n))⟩
  | abs _ ih =>
    obtain ⟨hc, B, hB⟩ := ih
    exact ⟨Computable.add hc (Computable.const 1), B, fun n ↦
      (MvPolynomial.totalDegree_add _ _).trans (by simpa using hB n)⟩

/-- `n ↦ (e n).errPoly` is computable with degree bounded independently of `n`. -/
theorem computable_errPoly {d : ℕ} {e : ℕ → Formula d} (he : FormulaFamily e) :
    Computable (fun n ↦ (e n).errPoly) ∧ ∃ B : ℕ, ∀ n : ℕ, (e n).errPoly.totalDegree ≤ B := by
  induction he with
  | var _ => exact ⟨Computable.const 0, 0, fun _ ↦ by simp⟩
  | const _ _ => exact ⟨Computable.const 0, 0, fun _ ↦ by simp⟩
  | add _ _ ih₁ ih₂ =>
    obtain ⟨hc₁, B₁, hB₁⟩ := ih₁; obtain ⟨hc₂, B₂, hB₂⟩ := ih₂
    exact ⟨Computable.add hc₁ hc₂, max B₁ B₂, fun n ↦
      (MvPolynomial.totalDegree_add _ _).trans (max_le_max (hB₁ n) (hB₂ n))⟩
  | mul h₁ h₂ ih₁ ih₂ =>
    obtain ⟨hc₁, B₁, hB₁⟩ := ih₁; obtain ⟨hc₂, B₂, hB₂⟩ := ih₂
    obtain ⟨hcu₁, Bu₁, hBu₁⟩ := h₁.computable_upperPoly
    obtain ⟨hcu₂, Bu₂, hBu₂⟩ := h₂.computable_upperPoly
    refine ⟨Computable.add (Computable.mul hc₁ hcu₂) (Computable.mul hcu₁ hc₂),
      max (B₁ + Bu₂) (Bu₁ + B₂), fun n ↦ ?_⟩
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le_max
      ((MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hB₁ n) (hBu₂ n)))
      ((MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hBu₁ n) (hB₂ n))))
  | abs _ ih =>
    obtain ⟨hc, B, hB⟩ := ih
    exact ⟨Computable.add hc (Computable.const 1), B, fun n ↦
      (MvPolynomial.totalDegree_add _ _).trans (by simpa using hB n)⟩

end FormulaFamily

end Formula

end FormulaAST

/-! ### 2. Monitor Formulas and Scaling Polynomial `monitorScalePoly` -/

section MonitorFormulas

/-- Symbolic version of `mkState` in `Formula d`. -/
def mkStateF {d k : ℕ} (h c : Formula d) (r : Fin k → Formula d) (q : Formula d) :
    Fin (k + 3) → Formula d
  | ⟨0, _⟩ => h
  | ⟨1, _⟩ => c
  | ⟨i + 2, _⟩ => if hlt : i < k then r ⟨i, hlt⟩ else q

lemma mkStateF_def {d k : ℕ} (h c : Formula d) (r : Fin k → Formula d) (q : Formula d) :
    mkStateF h c r q = fun j : Fin (k + 3) ↦ match j with
      | ⟨0, _⟩ => h
      | ⟨1, _⟩ => c
      | ⟨i + 2, _⟩ => if hlt : i < k then r ⟨i, hlt⟩ else q := by
  funext j; rcases j with ⟨_ | _ | i, hj⟩ <;> rfl

private lemma eval_mkStateF {d k : ℕ} (h c : Formula d) (r : Fin k → Formula d) (q : Formula d)
    (x : Fin d → ℝ) :
    ∀ j : Fin (k + 3), (mkStateF h c r q j).eval x =
      mkState (h.eval x) (c.eval x) (fun ν ↦ (r ν).eval x) (q.eval x) j :=
  forall_state_idx rfl rfl
    (fun ν ↦ by
      rw [mkState_idxR]
      have hν : mkStateF h c r q (idxR ν) = r ν := by
        change (if hlt : ν.val < k then r ⟨ν.val, hlt⟩ else q) = r ν
        rw [dite_eq_left ν.isLt]
      rw [hν])
    (by
      rw [mkState_idxQ]
      have hq : mkStateF h c r q idxQ = q := by
        change (if hlt : k < k then r ⟨k, hlt⟩ else q) = q
        rw [dite_eq_right (lt_irrefl k)]
      rw [hq])

private lemma formulaFamily_mkStateF {d k : ℕ} {h c : ℕ → Formula d}
    {r : ℕ → Fin k → Formula d} {q : ℕ → Formula d}
    (hh : Formula.FormulaFamily h) (hc : Formula.FormulaFamily c)
    (hr : ∀ ν : Fin k, Formula.FormulaFamily (fun n ↦ r n ν)) (hq : Formula.FormulaFamily q)
    (j : Fin (k + 3)) :
    Formula.FormulaFamily (fun n ↦ mkStateF (h n) (c n) (r n) (q n) j) := by
  rcases j with ⟨_ | _ | m, hm⟩
  · exact hh
  · exact hc
  · dsimp [mkStateF]; split_ifs with hlt
    · exact hr ⟨m, hlt⟩
    · exact hq

/-- Symbolic branch formula for an active instruction `instr : RegInstr k S`. -/
def branchInstrF {d k S : ℕ} (instr : RegInstr k S) (a : Fin (k + 3) → Formula d) :
    Fin (k + 3) → Formula d :=
  let ζ := (a idxC).zeroTestF
  match instr with
  | .inc ν q' =>
    mkStateF (a idxH) ((a idxC).sub (Formula.const 1))
      (fun μ ↦ if μ = ν then (a (idxR μ)).add ((Formula.const 1).sub ζ) else a (idxR μ))
      (((Formula.const 1).sub ζ).mul (Formula.const ((q'.val + 1 : ℕ) : ℚ)))
  | .dec ν q0 qpos =>
    let ζν := (a (idxR ν)).zeroTestF
    mkStateF (a idxH) ((a idxC).sub (Formula.const 1))
      (fun μ ↦ if μ = ν then (a (idxR μ)).sub (((Formula.const 1).sub ζ).mul
        ((Formula.const 1).sub ζν)) else a (idxR μ))
      (((Formula.const 1).sub ζ).mul
        ((ζν.mul (Formula.const ((q0.val + 1 : ℕ) : ℚ))).add
          (((Formula.const 1).sub ζν).mul (Formula.const ((qpos.val + 1 : ℕ) : ℚ)))))

lemma branchInstrF_def {d k S : ℕ} (instr : RegInstr k S) (a : Fin (k + 3) → Formula d) :
    branchInstrF instr a =
      let ζ := (a idxC).zeroTestF
      match instr with
      | .inc ν q' =>
        mkStateF (a idxH) ((a idxC).sub (Formula.const 1))
          (fun μ ↦ if μ = ν then (a (idxR μ)).add ((Formula.const 1).sub ζ) else a (idxR μ))
          (((Formula.const 1).sub ζ).mul (Formula.const ((q'.val + 1 : ℕ) : ℚ)))
      | .dec ν q0 qpos =>
        let ζν := (a (idxR ν)).zeroTestF
        mkStateF (a idxH) ((a idxC).sub (Formula.const 1))
          (fun μ ↦ if μ = ν then (a (idxR μ)).sub (((Formula.const 1).sub ζ).mul
            ((Formula.const 1).sub ζν)) else a (idxR μ))
          (((Formula.const 1).sub ζ).mul
            ((ζν.mul (Formula.const ((q0.val + 1 : ℕ) : ℚ))).add
              (((Formula.const 1).sub ζν).mul (Formula.const ((qpos.val + 1 : ℕ) : ℚ))))) :=
  rfl

private lemma eval_branchInstrF {d k S : ℕ} (instr : RegInstr k S) (a : Fin (k + 3) → Formula d)
    (x : Fin d → ℝ) (j : Fin (k + 3)) :
    (branchInstrF instr a j).eval x = branchInstrMap instr (fun m ↦ (a m).eval x) j := by
  cases instr with
  | inc ν q' =>
    dsimp [branchInstrF]; rw [eval_mkStateF, branchInstrMap_def]
    simp only [Formula.eval_sub, Formula.eval_const, Formula.eval_mul, Formula.eval_zeroTestF,
      Rat.cast_one, Rat.cast_natCast]
    congr 1; funext μ; split_ifs with hμ
    · subst hμ; simp
    · simp
  | dec ν q0 qpos =>
    dsimp [branchInstrF]; rw [eval_mkStateF, branchInstrMap_def]
    simp only [Formula.eval_sub, Formula.eval_const, Formula.eval_mul, Formula.eval_add,
      Formula.eval_zeroTestF, Rat.cast_one, Rat.cast_natCast]
    congr 1; funext μ; split_ifs with hμ
    · subst hμ; simp
    · simp

private lemma formulaFamily_branchInstrF {d k S : ℕ} (instr : RegInstr k S)
    {a : ℕ → Fin (k + 3) → Formula d}
    (ha : ∀ m : Fin (k + 3), Formula.FormulaFamily (fun n ↦ a n m)) (j : Fin (k + 3)) :
    Formula.FormulaFamily (fun n ↦ branchInstrF instr (a n) j) := by
  cases instr with
  | inc ν q' =>
    dsimp [branchInstrF]
    refine formulaFamily_mkStateF (ha idxH)
      ((ha idxC).sub (Formula.FormulaFamily.const_fixed 1)) ?_
      (((Formula.FormulaFamily.const_fixed 1).sub (ha idxC).zeroTestF).mul
        (Formula.FormulaFamily.const_fixed _)) j
    intro μ; split_ifs
    · exact (ha (idxR μ)).add ((Formula.FormulaFamily.const_fixed 1).sub (ha idxC).zeroTestF)
    · exact ha (idxR μ)
  | dec ν q0 qpos =>
    dsimp [branchInstrF]
    refine formulaFamily_mkStateF (ha idxH)
      ((ha idxC).sub (Formula.FormulaFamily.const_fixed 1)) ?_
      (((Formula.FormulaFamily.const_fixed 1).sub (ha idxC).zeroTestF).mul
        (((ha (idxR ν)).zeroTestF.mul (Formula.FormulaFamily.const_fixed _)).add
          (((Formula.FormulaFamily.const_fixed 1).sub (ha (idxR ν)).zeroTestF).mul
            (Formula.FormulaFamily.const_fixed _)))) j
    intro μ; split_ifs
    · exact (ha (idxR μ)).sub
        (((Formula.FormulaFamily.const_fixed 1).sub (ha idxC).zeroTestF).mul
          ((Formula.FormulaFamily.const_fixed 1).sub (ha (idxR ν)).zeroTestF))
    · exact ha (idxR μ)

/-- Symbolic branch map `M_i` in `Formula d`. -/
def branchMapF {d k S : ℕ} (U : RegMachine k S) (n : ℕ) (i : Fin (S + 2))
    (a : Fin (k + 3) → Formula d) : Fin (k + 3) → Formula d :=
  if _h0 : i.val = 0 then
    mkStateF ((a idxH).posPartF.add (Formula.const 1))
      ((a idxH).posPartF.add (Formula.const 1))
      (fun ν ↦ Formula.const (initReg k n ν : ℚ)) (Formula.const 1)
  else if _hle : i.val ≤ S then
    branchInstrF (U.prog ⟨i.val - 1, by omega⟩) a
  else
    mkStateF (a idxH) (a idxC) (fun μ ↦ a (idxR μ)) (Formula.const ((S + 1 : ℕ) : ℚ))

lemma branchMapF_def {d k S : ℕ} (U : RegMachine k S) (n : ℕ) (i : Fin (S + 2))
    (a : Fin (k + 3) → Formula d) :
    branchMapF U n i a =
      if _h0 : i.val = 0 then
        mkStateF ((a idxH).posPartF.add (Formula.const 1))
          ((a idxH).posPartF.add (Formula.const 1))
          (fun ν ↦ Formula.const (initReg k n ν : ℚ)) (Formula.const 1)
      else if _hle : i.val ≤ S then
        branchInstrF (U.prog ⟨i.val - 1, by omega⟩) a
      else
        mkStateF (a idxH) (a idxC) (fun μ ↦ a (idxR μ)) (Formula.const ((S + 1 : ℕ) : ℚ)) :=
  rfl

private lemma eval_branchMapF {d k S : ℕ} (U : RegMachine k S) (n : ℕ) (i : Fin (S + 2))
    (a : Fin (k + 3) → Formula d) (x : Fin d → ℝ) (j : Fin (k + 3)) :
    (branchMapF U n i a j).eval x = branchMap U n i (fun m ↦ (a m).eval x) j := by
  dsimp [branchMapF, branchMap_def]
  split_ifs with h0 hle
  · rw [eval_mkStateF]
    simp only [Formula.eval_add, Formula.eval_posPartF, Formula.eval_const,
      Rat.cast_one, Rat.cast_natCast]
  · exact eval_branchInstrF _ a x j
  · rw [eval_mkStateF]; simp

private lemma computable_initReg_rat (k : ℕ) (ν : Fin k) :
    Computable (fun n ↦ (initReg k n ν : ℚ)) := by
  by_cases hν : ν.val = 0
  · exact Computability.computable_rat_ofNat.of_eq fun n ↦ by simp [initReg_def, hν]
  · exact (Computable.const 0).of_eq fun n ↦ by simp [initReg_def, hν]

private lemma formulaFamily_branchMapF {d k S : ℕ} (U : RegMachine k S) (i : Fin (S + 2))
    {a : ℕ → Fin (k + 3) → Formula d}
    (ha : ∀ m : Fin (k + 3), Formula.FormulaFamily (fun n ↦ a n m)) (j : Fin (k + 3)) :
    Formula.FormulaFamily (fun n ↦ branchMapF U n i (a n) j) := by
  dsimp [branchMapF]
  split_ifs with h0 hle
  · exact formulaFamily_mkStateF ((ha idxH).posPartF.add (Formula.FormulaFamily.const_fixed 1))
      ((ha idxH).posPartF.add (Formula.FormulaFamily.const_fixed 1))
      (fun ν ↦ Formula.FormulaFamily.const _ (computable_initReg_rat k ν))
      (Formula.FormulaFamily.const_fixed 1) j
  · exact formulaFamily_branchInstrF _ ha j
  · exact formulaFamily_mkStateF (ha idxH) (ha idxC) (fun μ ↦ ha (idxR μ))
      (Formula.FormulaFamily.const_fixed _) j

/-- Symbolic formula for the real extension `realStepH U n · j`. -/
def realStepHF {d k S : ℕ} (U : RegMachine k S) (n : ℕ)
    (a : Fin (k + 3) → Formula d) (j : Fin (k + 3)) : Formula d :=
  (branchMapF U n (Fin.last (S + 1)) a j).add
    (Formula.sumFin fun i : Fin (S + 1) ↦
      ((a idxQ).sub (Formula.const (i.val : ℚ))).bumpF.mul
        ((branchMapF U n (Fin.castSucc i) a j).sub
          (branchMapF U n (Fin.last (S + 1)) a j)))

lemma realStepHF_def {d k S : ℕ} (U : RegMachine k S) (n : ℕ)
    (a : Fin (k + 3) → Formula d) (j : Fin (k + 3)) :
    realStepHF U n a j =
      (branchMapF U n (Fin.last (S + 1)) a j).add
        (Formula.sumFin fun i : Fin (S + 1) ↦
          ((a idxQ).sub (Formula.const (i.val : ℚ))).bumpF.mul
            ((branchMapF U n (Fin.castSucc i) a j).sub
              (branchMapF U n (Fin.last (S + 1)) a j))) :=
  rfl

private lemma eval_realStepHF {d k S : ℕ} (U : RegMachine k S) (n : ℕ)
    (a : Fin (k + 3) → Formula d) (x : Fin d → ℝ) (j : Fin (k + 3)) :
    (realStepHF U n a j).eval x = realStepH U n (fun m ↦ (a m).eval x) j := by
  rw [realStepHF, Formula.eval_add, Formula.eval_sumFin, realStepH_def]
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    Formula.eval_mul, Formula.eval_bumpF, Formula.eval_sub, Formula.eval_const,
    Rat.cast_natCast, eval_branchMapF]

private lemma formulaFamily_realStepHF {d k S : ℕ} (U : RegMachine k S)
    {a : ℕ → Fin (k + 3) → Formula d}
    (ha : ∀ m : Fin (k + 3), Formula.FormulaFamily (fun n ↦ a n m)) (j : Fin (k + 3)) :
    Formula.FormulaFamily (fun n ↦ realStepHF U n (a n) j) :=
  (formulaFamily_branchMapF U (Fin.last (S + 1)) ha j).add
    (Formula.FormulaFamily.sumFin fun i ↦
      ((ha idxQ).sub (Formula.FormulaFamily.const_fixed _)).bumpF.mul
        ((formulaFamily_branchMapF U (Fin.castSucc i) ha j).sub
          (formulaFamily_branchMapF U (Fin.last (S + 1)) ha j)))

/-- Symbolic formula for `kappa (monTheta x) = 2 ^ 20 * (1 + θ ^ 2) ^ 2`. -/
def monKappaF (k : ℕ) : Formula (3 + 2 * (k + 3)) :=
  .smulQ (2 ^ 20 : ℚ) (.sq (.add (.const 1) (.sq (.var ⟨0, by omega⟩))))

lemma monKappaF_def (k : ℕ) :
    monKappaF k = .smulQ (2 ^ 20 : ℚ) (.sq (.add (.const 1) (.sq (.var ⟨0, by omega⟩)))) :=
  rfl

private lemma eval_monKappaF (k : ℕ) (x : MonitorState k) :
    (monKappaF k).eval (WithLp.ofLp x) = kappa (monTheta x) := by
  simp [monKappaF, kappa_def, monitorK_def, monTheta_def]

private lemma numAbs_monKappaF (k : ℕ) : (monKappaF k).numAbs = 0 := by
  simp [monKappaF, Formula.smulQ, Formula.sq]

/-- Symbolic formula for `monitorMu e = [1 - 2 * |e - 1|]_+`. -/
def monitorMuF {d : ℕ} (e : Formula d) : Formula d :=
  ((Formula.const 1).sub (.smulQ 2 (e.sub (.const 1)).abs)).posPartF

lemma monitorMuF_def {d : ℕ} (e : Formula d) :
    monitorMuF e = ((Formula.const 1).sub (.smulQ 2 (e.sub (.const 1)).abs)).posPartF :=
  rfl

private lemma eval_monitorMuF {d : ℕ} (e : Formula d) (x : Fin d → ℝ) :
    (monitorMuF e).eval x = monitorMu (e.eval x) := by
  simp [monitorMuF, monitorMu_def]

/-- Symbolic formula vector representing all `3 + 2 * (k + 3)` components of `monitorField U n`. -/
def monitorFieldFormula {k S : ℕ} (U : RegMachine k S) (n : ℕ) :
    Fin (3 + 2 * (k + 3)) → Formula (3 + 2 * (k + 3))
  | ⟨0, _⟩ => Formula.const 1
  | ⟨1, _⟩ => (Formula.var ⟨2, by omega⟩).neg
  | ⟨2, _⟩ => Formula.var ⟨1, by omega⟩
  | ⟨j + 3, hj⟩ =>
    if hlt : j < k + 3 then
      ((monKappaF k).mul (Formula.var ⟨1, by omega⟩).neg.posPartF).mul
        ((Formula.var ⟨3 + (k + 3) + j, by omega⟩).sub (Formula.var ⟨3 + j, by omega⟩)).cube
    else
      let i : Fin (k + 3) := ⟨j - (k + 3), by omega⟩
      ((monKappaF k).mul (Formula.var ⟨1, by omega⟩).posPartF).mul
        ((realStepHF U n (fun m ↦ Formula.var ⟨3 + m.val, by omega⟩) i).sub
          (Formula.var ⟨3 + (k + 3) + i.val, by omega⟩)).cube

lemma monitorFieldFormula_def {k S : ℕ} (U : RegMachine k S) (n : ℕ) :
    monitorFieldFormula U n = fun idx : Fin (3 + 2 * (k + 3)) ↦ match idx with
      | ⟨0, _⟩ => Formula.const 1
      | ⟨1, _⟩ => (Formula.var ⟨2, by omega⟩).neg
      | ⟨2, _⟩ => Formula.var ⟨1, by omega⟩
      | ⟨j + 3, hj⟩ =>
        if hlt : j < k + 3 then
          ((monKappaF k).mul (Formula.var ⟨1, by omega⟩).neg.posPartF).mul
            ((Formula.var ⟨3 + (k + 3) + j, by omega⟩).sub (Formula.var ⟨3 + j, by omega⟩)).cube
        else
          let i : Fin (k + 3) := ⟨j - (k + 3), by omega⟩
          ((monKappaF k).mul (Formula.var ⟨1, by omega⟩).posPartF).mul
            ((realStepHF U n (fun m ↦ Formula.var ⟨3 + m.val, by omega⟩) i).sub
              (Formula.var ⟨3 + (k + 3) + i.val, by omega⟩)).cube := by
  funext idx; rcases idx with ⟨_ | _ | _ | j, hj⟩ <;> rfl

/-- Evaluation of `monitorFieldFormula U n` recovers `monitorField U n`. -/
theorem eval_monitorFieldFormula {k S : ℕ} (U : RegMachine k S) (n : ℕ) (x : MonitorState k)
    (idx : Fin (3 + 2 * (k + 3))) :
    (monitorFieldFormula U n idx).eval (WithLp.ofLp x) = monitorField U n x idx := by
  rcases idx with ⟨v, hj⟩
  match v, hj with
  | 0, hj =>
    have h0 := monTheta_monitorForcedField U n (fun _ ↦ (0, 0)) 0 x
    rw [monTheta_def, ← monitorField_def] at h0
    rw [show (⟨0, hj⟩ : Fin (3 + 2 * (k + 3))) = ⟨0, by omega⟩ from rfl, h0]
    simp [monitorFieldFormula]
  | 1, hj =>
    have h1 := monU_monitorForcedField U n (fun _ ↦ (0, 0)) 0 x
    rw [monU_def, ← monitorField_def] at h1
    rw [show (⟨1, hj⟩ : Fin (3 + 2 * (k + 3))) = ⟨1, by omega⟩ from rfl, h1]
    simp [monitorFieldFormula, monV_def]
  | 2, hj =>
    have h2 := monV_monitorForcedField U n (fun _ ↦ (0, 0)) 0 x
    rw [monV_def, ← monitorField_def] at h2
    rw [show (⟨2, hj⟩ : Fin (3 + 2 * (k + 3))) = ⟨2, by omega⟩ from rfl, h2]
    simp [monitorFieldFormula, monU_def]
  | j + 3, hj =>
    dsimp [monitorFieldFormula]
    split_ifs with hlt
    · have hA := congrFun (monA_monitorForcedField U n (fun _ ↦ (0, 0)) 0 x) ⟨j, hlt⟩
      rw [monitorField_def]
      simpa only [Formula.eval_mul, Formula.eval_cube, Formula.eval_sub, Formula.eval_var,
        Formula.eval_posPartF, Formula.eval_neg, eval_monKappaF, Pi.zero_apply,
        add_zero, monA_def, monB_def, monU_def] using
        (by
          change kappa (monTheta x) * posPart (-x ⟨1, by omega⟩) *
              (x ⟨3 + (k + 3) + j, by omega⟩ - x ⟨3 + j, by omega⟩) ^ 3 =
            monitorForcedField U n (fun _ ↦ (0, 0)) 0 x ⟨j + 3, hj⟩
          have heq_idx : (⟨j + 3, hj⟩ : Fin (3 + 2 * (k + 3))) =
              ⟨3 + (⟨j, hlt⟩ : Fin (k + 3)).val, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [heq_idx]; change _ = monA (monitorForcedField U n (fun _ ↦ (0, 0)) 0 x) ⟨j, hlt⟩
          rw [hA]; simp [monA_def, monB_def, monU_def, add_comm 3 j])
    · let i : Fin (k + 3) := ⟨j - (k + 3), by omega⟩
      have heq_idx : (⟨j + 3, hj⟩ : Fin (3 + 2 * (k + 3))) =
          ⟨3 + (k + 3) + i.val, by omega⟩ := Fin.ext (by dsimp [i]; omega)
      have hB := congrFun (monB_monitorForcedField U n (fun _ ↦ (0, 0)) 0 x) i
      rw [Formula.eval_mul, Formula.eval_mul, Formula.eval_cube, Formula.eval_sub, Formula.eval_var,
        Formula.eval_posPartF, Formula.eval_var, eval_monKappaF, eval_realStepHF,
        monitorField_def, heq_idx]
      change kappa (monTheta x) * posPart (x ⟨1, by omega⟩) *
          (realStepH U n (fun m ↦ x ⟨3 + m.val, by omega⟩) i -
            x ⟨3 + (k + 3) + i.val, by omega⟩) ^ 3 =
        monB (monitorForcedField U n (fun _ ↦ (0, 0)) 0 x) i
      rw [hB]; simp [monU_def, monA_def, monB_def]

/-- `n ↦ monitorFieldFormula U n idx` is a `FormulaFamily` for every coordinate `idx`. -/
theorem formulaFamily_monitorFieldFormula {k S : ℕ} (U : RegMachine k S)
    (idx : Fin (3 + 2 * (k + 3))) :
    Formula.FormulaFamily (fun n ↦ monitorFieldFormula U n idx) := by
  have hK : Formula.FormulaFamily (fun _ : ℕ ↦ monKappaF k) :=
    ((Formula.FormulaFamily.const_fixed 1).add
      ((Formula.FormulaFamily.var (d := 3 + 2 * (k + 3)) ⟨0, by omega⟩).sq)).sq.smulQ _
  rcases idx with ⟨v, hj⟩
  match v, hj with
  | 0, hj => exact Formula.FormulaFamily.const_fixed 1
  | 1, hj => exact (Formula.FormulaFamily.var (d := 3 + 2 * (k + 3)) ⟨2, by omega⟩).neg
  | 2, hj => exact Formula.FormulaFamily.var (d := 3 + 2 * (k + 3)) ⟨1, by omega⟩
  | j + 3, hj =>
    dsimp [monitorFieldFormula]; split_ifs with hlt
    · exact (hK.mul (Formula.FormulaFamily.var (d := 3 + 2 * (k + 3))
          ⟨1, by omega⟩).neg.posPartF).mul
        ((Formula.FormulaFamily.var (d := 3 + 2 * (k + 3)) ⟨3 + (k + 3) + j, by omega⟩).sub
          (Formula.FormulaFamily.var (d := 3 + 2 * (k + 3)) ⟨3 + j, by omega⟩)).cube
    · exact (hK.mul (Formula.FormulaFamily.var (d := 3 + 2 * (k + 3))
          ⟨1, by omega⟩).posPartF).mul
        ((formulaFamily_realStepHF U
            (fun m ↦ Formula.FormulaFamily.var ⟨3 + m.val, by omega⟩) _).sub
          (Formula.FormulaFamily.var (d := 3 + 2 * (k + 3))
            ⟨3 + (k + 3) + (j - (k + 3)), by omega⟩)).cube

/-- The clock coordinates `0, 1, 2` of `monitorFieldFormula` contain zero absolute values. -/
theorem numAbs_monitorFieldFormula_lt_three {k S : ℕ} (U : RegMachine k S) (n : ℕ)
    {idx : Fin (3 + 2 * (k + 3))} (hidx : idx.val < 3) :
    (monitorFieldFormula U n idx).numAbs = 0 := by
  rcases idx with ⟨v, hj⟩
  revert hidx
  match v, hj with
  | 0, _ => intro _; rfl
  | 1, _ => intro _; rfl
  | 2, _ => intro _; rfl
  | j + 3, _ => intro hidx; simp only at hidx; omega

/-- Symbolic formula representing the monitor output `monitorOutput k`. -/
def monitorOutputFormula (k : ℕ) : Formula (3 + 2 * (k + 3)) :=
  ((monitorMuF ((Formula.var ⟨1, by omega⟩).sq.add (Formula.var ⟨2, by omega⟩).sq)).mul
    (Formula.var ⟨1, by omega⟩).posPartF).mul
    ((Formula.var ⟨3 + (k + 2), by omega⟩).smulQ 4).bumpF

lemma monitorOutputFormula_def (k : ℕ) :
    monitorOutputFormula k =
      ((monitorMuF ((Formula.var ⟨1, by omega⟩).sq.add (Formula.var ⟨2, by omega⟩).sq)).mul
        (Formula.var ⟨1, by omega⟩).posPartF).mul
        ((Formula.var ⟨3 + (k + 2), by omega⟩).smulQ 4).bumpF :=
  rfl

/-- Evaluation of `monitorOutputFormula k` recovers `monitorOutput k`. -/
theorem eval_monitorOutputFormula (k : ℕ) (x : MonitorState k) :
    (monitorOutputFormula k).eval (WithLp.ofLp x) = monitorOutput k x := by
  rw [monitorOutputFormula, monitorOutput_def, monU_def, monV_def, monA_def,
    show (⟨3 + (k + 2), by omega⟩ : Fin (3 + 2 * (k + 3))) =
      ⟨3 + (idxQ (k := k)).val, by omega⟩ from Fin.ext (by simp only [idxQ_val])]
  simp [eval_monitorMuF]

/-- `fun _ ↦ monitorOutputFormula k` is a constant `FormulaFamily`. -/
theorem formulaFamily_monitorOutputFormula (k : ℕ) :
    Formula.FormulaFamily (fun _ : ℕ ↦ monitorOutputFormula k) :=
  (((((Formula.FormulaFamily.const_fixed 1).sub
    (((((Formula.FormulaFamily.var ⟨1, by omega⟩).sq).add
      ((Formula.FormulaFamily.var ⟨2, by omega⟩).sq)).sub
        (Formula.FormulaFamily.const_fixed 1)).abs.smulQ 2)).posPartF).mul
    (Formula.FormulaFamily.var ⟨1, by omega⟩).posPartF).mul
    ((Formula.FormulaFamily.var ⟨3 + (k + 2), by omega⟩).smulQ 4).bumpF)

/-- Smoothing accuracy parameter `ε_* = 2 ^ (-10)`. -/
def monitorEpsilon : ℚ := 2 ^ (-10 : ℤ)

lemma monitorEpsilon_def : monitorEpsilon = 2 ^ (-10 : ℤ) := rfl
lemma monitorEpsilon_pos : (0 : ℝ) < (monitorEpsilon : ℝ) := by
  rw [monitorEpsilon_def]; norm_num

/-- Total smoothing error bound polynomial `V = 1 + ∑ V_{f_j} + V_o` in `ℚ[x]`. -/
noncomputable def monitorErrPoly {k S : ℕ} (U : RegMachine k S) (n : ℕ) :
    MvPolynomial (Fin (3 + 2 * (k + 3))) ℚ :=
  1 + (∑ j : Fin (3 + 2 * (k + 3)), (monitorFieldFormula U n j).errPoly) +
    (monitorOutputFormula k).errPoly

lemma monitorErrPoly_def {k S : ℕ} (U : RegMachine k S) (n : ℕ) :
    monitorErrPoly U n =
      1 + (∑ j : Fin (3 + 2 * (k + 3)), (monitorFieldFormula U n j).errPoly) +
        (monitorOutputFormula k).errPoly := rfl

/-- Smoothing denominator polynomial `L(x) = ε_*⁻¹ * (1 + θ^2) * V(x)`. -/
noncomputable def monitorScalePoly {k S : ℕ} (U : RegMachine k S) (n : ℕ) :
    MvPolynomial (Fin (3 + 2 * (k + 3))) ℚ :=
  MvPolynomial.C monitorEpsilon⁻¹ * (1 + MvPolynomial.X ⟨0, by omega⟩ ^ 2) * monitorErrPoly U n

lemma monitorScalePoly_def {k S : ℕ} (U : RegMachine k S) (n : ℕ) :
    monitorScalePoly U n = MvPolynomial.C monitorEpsilon⁻¹ *
      (1 + MvPolynomial.X ⟨0, by omega⟩ ^ 2) * monitorErrPoly U n := rfl

/-- Integrable smoothing error envelope `σ(θ) = ε_* / (1 + θ ^ 2)`. -/
noncomputable def monitorSigma (θ : ℝ) : ℝ := (monitorEpsilon : ℝ) / (1 + θ ^ 2)

lemma monitorSigma_def (θ : ℝ) : monitorSigma θ = (monitorEpsilon : ℝ) / (1 + θ ^ 2) := rfl
lemma monitorSigma_pos (θ : ℝ) : 0 < monitorSigma θ :=
  div_pos monitorEpsilon_pos (by positivity)

lemma one_le_aeval_monitorErrPoly {k S : ℕ} (U : RegMachine k S) (n : ℕ)
    (x : Fin (3 + 2 * (k + 3)) → ℝ) :
    1 ≤ MvPolynomial.aeval x (monitorErrPoly U n) := by
  have hf_nn : ∀ j, 0 ≤ MvPolynomial.aeval x (monitorFieldFormula U n j).errPoly := fun j ↦
    (Formula.smooth_bounds _ (fun _ ↦ 1) x le_rfl).2.1
  have ho_nn : 0 ≤ MvPolynomial.aeval x (monitorOutputFormula k).errPoly :=
    (Formula.smooth_bounds _ (fun _ ↦ 1) x le_rfl).2.1
  have hsum_nn : 0 ≤ ∑ j, MvPolynomial.aeval x (monitorFieldFormula U n j).errPoly :=
    Finset.sum_nonneg fun j _ ↦ hf_nn j
  rw [monitorErrPoly_def, map_add, map_add, map_one, map_sum]; linarith

lemma aeval_errPoly_monitorFieldFormula_le {k S : ℕ} (U : RegMachine k S) (n : ℕ)
    (x : Fin (3 + 2 * (k + 3)) → ℝ) (j : Fin (3 + 2 * (k + 3))) :
    MvPolynomial.aeval x (monitorFieldFormula U n j).errPoly ≤
      MvPolynomial.aeval x (monitorErrPoly U n) := by
  have hf_nn : ∀ i, 0 ≤ MvPolynomial.aeval x (monitorFieldFormula U n i).errPoly := fun i ↦
    (Formula.smooth_bounds _ (fun _ ↦ 1) x le_rfl).2.1
  have ho_nn : 0 ≤ MvPolynomial.aeval x (monitorOutputFormula k).errPoly :=
    (Formula.smooth_bounds _ (fun _ ↦ 1) x le_rfl).2.1
  have hle_sum : MvPolynomial.aeval x (monitorFieldFormula U n j).errPoly ≤
      ∑ i, MvPolynomial.aeval x (monitorFieldFormula U n i).errPoly :=
    Finset.single_le_sum (fun i _ ↦ hf_nn i) (Finset.mem_univ j)
  rw [monitorErrPoly_def, map_add, map_add, map_one, map_sum]; linarith

lemma aeval_errPoly_monitorOutputFormula_le {k S : ℕ} (U : RegMachine k S) (n : ℕ)
    (x : Fin (3 + 2 * (k + 3)) → ℝ) :
    MvPolynomial.aeval x (monitorOutputFormula k).errPoly ≤
      MvPolynomial.aeval x (monitorErrPoly U n) := by
  have hsum_nn : 0 ≤ ∑ i, MvPolynomial.aeval x (monitorFieldFormula U n i).errPoly :=
    Finset.sum_nonneg fun i _ ↦ (Formula.smooth_bounds _ (fun _ ↦ 1) x le_rfl).2.1
  rw [monitorErrPoly_def, map_add, map_add, map_one, map_sum]; linarith

lemma one_le_aeval_monitorScalePoly {k S : ℕ} (U : RegMachine k S) (n : ℕ)
    (x : Fin (3 + 2 * (k + 3)) → ℝ) :
    1 ≤ MvPolynomial.aeval x (monitorScalePoly U n) := by
  rw [monitorScalePoly_def, map_mul, map_mul, MvPolynomial.aeval_C, eq_ratCast, map_add, map_one,
    map_pow, MvPolynomial.aeval_X]
  have hV := one_le_aeval_monitorErrPoly U n x
  have hθ : 1 ≤ 1 + x ⟨0, by omega⟩ ^ 2 := by linarith [sq_nonneg (x ⟨0, by omega⟩)]
  have heps : (1 : ℝ) ≤ ((monitorEpsilon⁻¹ : ℚ) : ℝ) := by
    rw [Rat.cast_inv, monitorEpsilon_def]; norm_num
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le heps hθ) hV

private lemma computable_fin_sum {R : Type*} [CommRing R] [Primcodable R]
    [IsComputableRing R] : {m : ℕ} → {f : Fin m → ℕ → R} →
    (∀ j, Computable (f j)) → Computable (fun n ↦ ∑ j : Fin m, f j n)
  | 0, _, _ => (Computable.const 0).of_eq fun _ ↦ by simp
  | _ + 1, f, hf =>
    ((hf 0).add (computable_fin_sum (f := fun j ↦ f j.succ) fun j ↦ hf j.succ)).of_eq
      fun n ↦ (Fin.sum_univ_succ (fun j ↦ f j n)).symm

private lemma degree_fin_sum_le {σ R : Type*} [CommSemiring R] :
    {m : ℕ} → {f : Fin m → ℕ → MvPolynomial σ R} →
    (∀ j, ∃ B : ℕ, ∀ n, (f j n).totalDegree ≤ B) →
    ∃ B : ℕ, ∀ n, (∑ j : Fin m, f j n).totalDegree ≤ B
  | 0, _, _ => ⟨0, fun _ ↦ by simp⟩
  | _ + 1, f, hf => by
    obtain ⟨B₀, hB₀⟩ := hf 0
    obtain ⟨B₁, hB₁⟩ := degree_fin_sum_le (f := fun j ↦ f j.succ) fun j ↦ hf j.succ
    refine ⟨max B₀ B₁, fun n ↦ ?_⟩
    rw [Fin.sum_univ_succ]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le_max (hB₀ n) (hB₁ n))

/-- `n ↦ monitorErrPoly U n` is computable with degree bounded independently of `n`. -/
theorem computable_monitorErrPoly {k S : ℕ} (U : RegMachine k S) :
    Computable (monitorErrPoly U) ∧ ∃ B : ℕ, ∀ n : ℕ, (monitorErrPoly U n).totalDegree ≤ B := by
  have hf := fun j ↦ (formulaFamily_monitorFieldFormula U j).computable_errPoly
  have hsum_c : Computable
      (fun n ↦ ∑ j : Fin (3 + 2 * (k + 3)), (monitorFieldFormula U n j).errPoly) :=
    computable_fin_sum fun j ↦ (hf j).1
  obtain ⟨Bf, hBf⟩ := degree_fin_sum_le fun j ↦ (hf j).2
  refine ⟨((Computable.const 1).add hsum_c).add (Computable.const _),
    max Bf (monitorOutputFormula k).errPoly.totalDegree, fun n ↦ ?_⟩
  rw [monitorErrPoly_def]
  exact (MvPolynomial.totalDegree_add _ _).trans
    (max_le_max ((MvPolynomial.totalDegree_add _ _).trans (by simpa using hBf n)) le_rfl)

/-- `n ↦ monitorScalePoly U n` is computable with degree bounded independently of `n`. -/
theorem computable_monitorScalePoly {k S : ℕ} (U : RegMachine k S) :
    Computable (monitorScalePoly U) ∧
      ∃ B : ℕ, ∀ n : ℕ, (monitorScalePoly U n).totalDegree ≤ B := by
  obtain ⟨hc, B, hB⟩ := computable_monitorErrPoly U
  refine ⟨Computable.mul (Computable.const _) hc, 2 + B, fun n ↦ ?_⟩
  rw [monitorScalePoly_def]
  refine (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add ?_ (hB n))
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have h0 : (MvPolynomial.C monitorEpsilon⁻¹ : MvPolynomial (Fin (3 + 2 * (k + 3))) ℚ).totalDegree =
      0 := MvPolynomial.totalDegree_C _
  have h1 : (1 + MvPolynomial.X (R := ℚ) (⟨0, by omega⟩ : Fin (3 + 2 * (k + 3))) ^ 2).totalDegree ≤
      2 := (MvPolynomial.totalDegree_add _ _).trans (by simp)
  omega

end MonitorFormulas

/-! ### 3. Smoothed Monitor Field `(f̂, ô)`, Halting Bound, and Non-Halting Divergence -/

section SmoothedMonitor

/-- Smoothed monitor vector field `f̂` obtained by smoothing every coordinate formula with scale
`monitorScalePoly U n`. -/
noncomputable def smoothedMonitorField {k S : ℕ} (U : RegMachine k S) (n : ℕ)
    (x : MonitorState k) : MonitorState k :=
  WithLp.toLp 2 fun j ↦
    (monitorFieldFormula U n j).smooth
      (fun y ↦ MvPolynomial.aeval y (monitorScalePoly U n)) (WithLp.ofLp x)

/-- Smoothed monitor scalar output `ô`. -/
noncomputable def smoothedMonitorOutput {k S : ℕ} (U : RegMachine k S) (n : ℕ)
    (x : MonitorState k) : ℝ :=
  (monitorOutputFormula k).smooth
    (fun y ↦ MvPolynomial.aeval y (monitorScalePoly U n)) (WithLp.ofLp x)

lemma smoothedMonitorField_apply {k S : ℕ} (U : RegMachine k S) (n : ℕ)
    (x : MonitorState k) (j : Fin (3 + 2 * (k + 3))) :
    smoothedMonitorField U n x j =
      (monitorFieldFormula U n j).smooth
        (fun y ↦ MvPolynomial.aeval y (monitorScalePoly U n)) (WithLp.ofLp x) := rfl

lemma smoothedMonitorOutput_def {k S : ℕ} (U : RegMachine k S) (n : ℕ) (x : MonitorState k) :
    smoothedMonitorOutput U n x =
      (monitorOutputFormula k).smooth
        (fun y ↦ MvPolynomial.aeval y (monitorScalePoly U n)) (WithLp.ofLp x) := rfl

private lemma contDiff_aeval_euclidean {n : ℕ} (p : MvPolynomial (Fin n) ℚ) :
    ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.aeval (WithLp.ofLp x) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.aeval_C] using contDiff_const
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp =>
    have hi : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) i).contDiff
    simpa only [map_mul, MvPolynomial.aeval_X] using hp.mul hi

/-- `smoothedMonitorField U n` is `C^∞` on `MonitorState k`. -/
theorem contDiff_smoothedMonitorField {k S : ℕ} (U : RegMachine k S) (n : ℕ) :
    ContDiff ℝ ⊤ (smoothedMonitorField U n) :=
  (contDiff_piLp 2).mpr fun j ↦ Formula.contDiff_smooth (monitorFieldFormula U n j)
    (contDiff_aeval_euclidean (monitorScalePoly U n))
    fun x ↦ one_le_aeval_monitorScalePoly U n (WithLp.ofLp x)

/-- `smoothedMonitorField U n` is locally Lipschitz on `MonitorState k`. -/
theorem locallyLipschitz_smoothedMonitorField {k S : ℕ} (U : RegMachine k S) (n : ℕ) :
    LocallyLipschitz (smoothedMonitorField U n) :=
  ((contDiff_smoothedMonitorField U n).of_le le_top).locallyLipschitz

/-- `smoothedMonitorOutput U n` is `C^∞` on `MonitorState k`. -/
theorem contDiff_smoothedMonitorOutput {k S : ℕ} (U : RegMachine k S) (n : ℕ) :
    ContDiff ℝ ⊤ (smoothedMonitorOutput U n) :=
  Formula.contDiff_smooth _ (contDiff_aeval_euclidean (monitorScalePoly U n))
    fun x ↦ one_le_aeval_monitorScalePoly U n (WithLp.ofLp x)

/-- `smoothedMonitorOutput U n` is continuous on `MonitorState k`. -/
theorem continuous_smoothedMonitorOutput {k S : ℕ} (U : RegMachine k S) (n : ℕ) :
    Continuous (smoothedMonitorOutput U n) :=
  (contDiff_smoothedMonitorOutput U n).continuous

lemma smoothedMonitorField_head_eq {k S : ℕ} (U : RegMachine k S) (n : ℕ) (x : MonitorState k) :
    monTheta (smoothedMonitorField U n x) = 1 ∧
    monU (smoothedMonitorField U n x) = -monV x ∧
    monV (smoothedMonitorField U n x) = monU x := by
  refine ⟨?_, ?_, ?_⟩
  · rw [monTheta_def, smoothedMonitorField_apply,
      show monitorFieldFormula U n ⟨0, by omega⟩ = Formula.const 1 from rfl,
      Formula.smooth_const, Rat.cast_one]
  · rw [monU_def, monV_def, smoothedMonitorField_apply,
      show monitorFieldFormula U n ⟨1, by omega⟩ = (Formula.var ⟨2, by omega⟩).neg from rfl,
      Formula.neg_def, Formula.smooth_mul, Formula.smooth_const, Formula.smooth_var]
    simp only [Rat.cast_neg, Rat.cast_one, neg_one_mul]
  · rw [monV_def, monU_def, smoothedMonitorField_apply,
      show monitorFieldFormula U n ⟨2, by omega⟩ = Formula.var ⟨1, by omega⟩ from rfl,
      Formula.smooth_var]

private lemma div_monitorScalePoly_le_monitorSigma {k S : ℕ} (U : RegMachine k S) (n : ℕ)
    {p : MvPolynomial (Fin (3 + 2 * (k + 3))) ℚ} {x : MonitorState k}
    (hp_le : MvPolynomial.aeval (WithLp.ofLp x) p ≤
      MvPolynomial.aeval (WithLp.ofLp x) (monitorErrPoly U n)) :
    MvPolynomial.aeval (WithLp.ofLp x) p /
        MvPolynomial.aeval (WithLp.ofLp x) (monitorScalePoly U n) ≤
      monitorSigma (monTheta x) := by
  set V := MvPolynomial.aeval (WithLp.ofLp x) (monitorErrPoly U n)
  have hV_pos : 0 < V := lt_of_lt_of_le zero_lt_one (one_le_aeval_monitorErrPoly U n _)
  have hθ_pos : 0 < 1 + monTheta x ^ 2 := by positivity
  have hL_eq : MvPolynomial.aeval (WithLp.ofLp x) (monitorScalePoly U n) =
      (monitorEpsilon : ℝ)⁻¹ * (1 + monTheta x ^ 2) * V := by
    simp [monitorScalePoly_def, monTheta_def, V]
  rw [hL_eq, monitorSigma_def]
  calc MvPolynomial.aeval (WithLp.ofLp x) p / ((monitorEpsilon : ℝ)⁻¹ * (1 + monTheta x ^ 2) * V)
      ≤ V / ((monitorEpsilon : ℝ)⁻¹ * (1 + monTheta x ^ 2) * V) :=
        div_le_div_of_nonneg_right hp_le
          (mul_nonneg (mul_nonneg (inv_nonneg.mpr monitorEpsilon_pos.le) hθ_pos.le) hV_pos.le)
    _ = (monitorEpsilon : ℝ) / (1 + monTheta x ^ 2) := by
        field_simp [hV_pos.ne', monitorEpsilon_pos.ne', hθ_pos.ne']

/-- Pointwise coordinate error `\nrm{\hat f(x) - f(x)} \le \sigma(\theta)` (`\eqref{eq:smooth}`). -/
theorem norm_smoothedMonitorField_sub_le {k S : ℕ} (U : RegMachine k S) (n : ℕ)
    (x : MonitorState k) (j : Fin (3 + 2 * (k + 3))) :
    |smoothedMonitorField U n x j - monitorField U n x j| ≤ monitorSigma (monTheta x) := by
  have hb := Formula.smooth_bounds (monitorFieldFormula U n j)
    (fun y ↦ MvPolynomial.aeval y (monitorScalePoly U n)) (WithLp.ofLp x)
    (one_le_aeval_monitorScalePoly U n _)
  rw [smoothedMonitorField_apply, ← eval_monitorFieldFormula U n x j]
  exact hb.2.2.2.2.trans (div_monitorScalePoly_le_monitorSigma U n
    (aeval_errPoly_monitorFieldFormula_le U n _ j))

/-- Pointwise output error `|\hat o(x) - o(x)| \le \sigma(\theta)` (`\eqref{eq:smooth}`). -/
theorem abs_smoothedMonitorOutput_sub_le {k S : ℕ} (U : RegMachine k S) (n : ℕ)
    (x : MonitorState k) :
    |smoothedMonitorOutput U n x - monitorOutput k x| ≤ monitorSigma (monTheta x) := by
  have hb := Formula.smooth_bounds (monitorOutputFormula k)
    (fun y ↦ MvPolynomial.aeval y (monitorScalePoly U n)) (WithLp.ofLp x)
    (one_le_aeval_monitorScalePoly U n _)
  rw [smoothedMonitorOutput_def, ← eval_monitorOutputFormula k x]
  exact hb.2.2.2.2.trans (div_monitorScalePoly_le_monitorSigma U n
    (aeval_errPoly_monitorOutputFormula_le U n _))

/-- Integral bound `\int_{t_0}^{t_1} \sigma(\theta_0 + (t - t_0)) dt \le \pi \epsilon_*`. -/
theorem integral_monitorSigma_le (θ₀ : ℝ) {t₀ t₁ : ℝ} :
    ∫ t in t₀..t₁, monitorSigma (θ₀ + (t - t₀)) ≤ Real.pi * (monitorEpsilon : ℝ) := by
  have hcont : Continuous fun t : ℝ ↦ (1 + (θ₀ + (t - t₀)) ^ 2)⁻¹ :=
    (continuous_const.add ((continuous_const.add (continuous_id.sub continuous_const)).pow 2)).inv₀
      fun _ ↦ by dsimp; positivity
  have hder : ∀ t ∈ uIcc t₀ t₁, HasDerivAt (fun s ↦ Real.arctan (θ₀ + (s - t₀)))
      ((1 + (θ₀ + (t - t₀)) ^ 2)⁻¹) t := fun t _ ↦ by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_arctan' (θ₀ + (t - t₀))).comp t
        (((hasDerivAt_id' t).sub_const t₀).const_add θ₀)
  have hint : ∫ t in t₀..t₁, (1 + (θ₀ + (t - t₀)) ^ 2)⁻¹ =
      Real.arctan (θ₀ + (t₁ - t₀)) - Real.arctan θ₀ := by
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hcont.intervalIntegrable t₀ t₁)
  have heq : ∫ t in t₀..t₁, monitorSigma (θ₀ + (t - t₀)) =
      (monitorEpsilon : ℝ) * (Real.arctan (θ₀ + (t₁ - t₀)) - Real.arctan θ₀) := by
    simp_rw [monitorSigma_def, div_eq_mul_inv, intervalIntegral.integral_const_mul, hint]
  have hpi : Real.arctan (θ₀ + (t₁ - t₀)) - Real.arctan θ₀ ≤ Real.pi := by
    linarith [Real.arctan_lt_pi_div_two (θ₀ + (t₁ - t₀)), Real.neg_pi_div_two_lt_arctan θ₀]
  rw [heq]
  exact (mul_le_mul_of_nonneg_left hpi monitorEpsilon_pos.le).trans_eq (mul_comm _ _)

/-- `\pi \epsilon_* < \delta = 2^{-8}`. -/
theorem pi_mul_monitorEpsilon_lt_monitorDelta :
    Real.pi * (monitorEpsilon : ℝ) < monitorDelta := by
  have hpi := Real.pi_lt_four
  have heps : (monitorEpsilon : ℝ) = 1 / 1024 := by rw [monitorEpsilon_def]; norm_num
  have hdel : (monitorDelta : ℝ) = 1 / 256 := by rw [monitorDelta_def]; norm_num
  rw [heps, hdel]; linarith

/-- Explicit forcing `φ = (\hat f - f)_{a, b}` along a curve `x : ℝ → MonitorState k`. -/
noncomputable def smoothedForcing {k S : ℕ} (U : RegMachine k S) (n : ℕ)
    (x : ℝ → MonitorState k) (t : ℝ) : (Fin (k + 3) → ℝ) × (Fin (k + 3) → ℝ) :=
  (fun i ↦ smoothedMonitorField U n (x t) ⟨3 + i.val, by omega⟩ -
      monitorField U n (x t) ⟨3 + i.val, by omega⟩,
   fun i ↦ smoothedMonitorField U n (x t) ⟨3 + (k + 3) + i.val, by omega⟩ -
      monitorField U n (x t) ⟨3 + (k + 3) + i.val, by omega⟩)

private lemma monitorForcedField_smoothedForcing {k S : ℕ} (U : RegMachine k S) (n : ℕ)
    (x : ℝ → MonitorState k) (t : ℝ) :
    monitorForcedField U n (smoothedForcing U n x) t (x t) = smoothedMonitorField U n (x t) := by
  have hhead := smoothedMonitorField_head_eq U n (x t)
  refine monitor_ext ?_ ?_ ?_ ?_ ?_
  · simp [hhead.1]
  · simp [hhead.2.1]
  · simp [hhead.2.2]
  · ext i
    rw [monA_monitorForcedField]
    have h0 := congrFun (monA_monitorForcedField U n (fun _ ↦ (0, 0)) 0 (x t)) i
    simp only [Pi.zero_apply, add_zero] at h0
    dsimp only
    rw [← h0, ← monitorField_def, smoothedForcing]
    change monA (monitorField U n (x t)) i +
      (smoothedMonitorField U n (x t) ⟨3 + i.val, by omega⟩ -
        monitorField U n (x t) ⟨3 + i.val, by omega⟩) = _
    simp [monA_def]
  · ext i
    rw [monB_monitorForcedField]
    have h0 := congrFun (monB_monitorForcedField U n (fun _ ↦ (0, 0)) 0 (x t)) i
    simp only [Pi.zero_apply, add_zero] at h0
    dsimp only
    rw [← h0, ← monitorField_def, smoothedForcing]
    change monB (monitorField U n (x t)) i +
      (smoothedMonitorField U n (x t) ⟨3 + (k + 3) + i.val, by omega⟩ -
        monitorField U n (x t) ⟨3 + (k + 3) + i.val, by omega⟩) = _
    simp [monB_def]

private lemma continuousOn_smoothedForcing {k S : ℕ} (U : RegMachine k S) (n : ℕ)
    {x : ℝ → MonitorState k} {s : Set ℝ} (hx : ContinuousOn x s) :
    ContinuousOn (smoothedForcing U n x) s := by
  have hsf := (contDiff_smoothedMonitorField U n).continuous
  have hf := continuous_monitorField U n
  refine ContinuousOn.prodMk (continuousOn_pi.mpr fun i ↦ ?_) (continuousOn_pi.mpr fun i ↦ ?_)
  · exact ((PiLp.continuous_apply (2 : ℝ≥0∞) (fun _ : Fin (3 + 2 * (k + 3)) ↦ ℝ)
        ⟨3 + i.val, by omega⟩).comp hsf).comp_continuousOn hx |>.sub
      (((PiLp.continuous_apply (2 : ℝ≥0∞) (fun _ : Fin (3 + 2 * (k + 3)) ↦ ℝ)
        ⟨3 + i.val, by omega⟩).comp hf).comp_continuousOn hx)
  · exact ((PiLp.continuous_apply (2 : ℝ≥0∞) (fun _ : Fin (3 + 2 * (k + 3)) ↦ ℝ)
        ⟨3 + (k + 3) + i.val, by omega⟩).comp hsf).comp_continuousOn hx |>.sub
      (((PiLp.continuous_apply (2 : ℝ≥0∞) (fun _ : Fin (3 + 2 * (k + 3)) ↦ ℝ)
        ⟨3 + (k + 3) + i.val, by omega⟩).comp hf).comp_continuousOn hx)

private lemma forcingNorm_smoothedForcing_le {k S : ℕ} (U : RegMachine k S) (n : ℕ)
    (x : ℝ → MonitorState k) (t : ℝ) :
    forcingNorm (smoothedForcing U n x t) ≤ monitorSigma (monTheta (x t)) := by
  rw [forcingNorm_def]
  refine max_le ?_ ?_ <;> rw [pi_norm_le_iff_of_nonneg (monitorSigma_pos _).le] <;> intro i
  · exact norm_smoothedMonitorField_sub_le U n (x t) ⟨3 + i.val, by omega⟩
  · exact norm_smoothedMonitorField_sub_le U n (x t) ⟨3 + (k + 3) + i.val, by omega⟩

/-- Every local forward trajectory of `smoothedMonitorField U n` is a forced monitor trajectory on
`[0, T]` with forcing mass `< monitorDelta`. -/
theorem isMonitorSol_of_isLocalForwardODESol_smoothedMonitorField {k S : ℕ} (U : RegMachine k S)
    (n : ℕ) {x₀ : MonitorState k} {T : ℝ} {x : ℝ → MonitorState k}
    (hx : ODE.IsLocalForwardODESol (smoothedMonitorField U n) univ x₀ T x) :
    IsMonitorSol U n (smoothedForcing U n x) 0 T x ∧
    ContinuousOn (smoothedForcing U n x) (Icc 0 T) ∧
    ∫ t in (0 : ℝ)..T, forcingNorm (smoothedForcing U n x t) ≤
      Real.pi * (monitorEpsilon : ℝ) := by
  have hx_mon : IsMonitorSol U n (smoothedForcing U n x) 0 T x :=
    ⟨hx.nonneg, hx.continuousOn, fun t ht ↦
      (hx.hasDerivWithinAt ht).congr_deriv (monitorForcedField_smoothedForcing U n x t).symm⟩
  have hcont := continuousOn_smoothedForcing U n hx.continuousOn
  have hfn_int : IntervalIntegrable (fun t ↦ forcingNorm (smoothedForcing U n x t)) volume 0 T :=
    ((continuous_forcingNorm.comp_continuousOn hcont).mono
      (by rw [uIcc_of_le hx.nonneg])).intervalIntegrable
  have hsig_cont : Continuous fun t : ℝ ↦ monitorSigma (monTheta (x 0) + (t - 0)) :=
    continuous_const.div (continuous_const.add ((continuous_const.add
      (continuous_id.sub continuous_const)).pow 2)) fun _ ↦ by dsimp; positivity
  have hle : ∫ t in (0 : ℝ)..T, forcingNorm (smoothedForcing U n x t) ≤
      ∫ t in (0 : ℝ)..T, monitorSigma (monTheta (x 0) + (t - 0)) := by
    refine intervalIntegral.integral_mono_on hx.nonneg hfn_int (hsig_cont.intervalIntegrable 0 T)
      fun t ht ↦ ?_
    have hθ := monTheta_eq_of_isMonitorSol hx_mon t ht
    rw [← hθ]; exact forcingNorm_smoothedForcing_le U n x t
  exact ⟨hx_mon, hcont, hle.trans (integral_monitorSigma_le (monTheta (x 0)))⟩

/-- Uniform halting bound for the smoothed monitor ODE `(f̂, ô)`:
`\int_0^T ô(x(t)) dt ≤ A_n + (A_n / δ + 1) π ε_*`. -/
theorem halting_bound_smoothedMonitor {k S : ℕ} {U : RegMachine k S} {n T_halt : ℕ}
    (hT : U.HaltsIn n T_halt) (x₀ : MonitorState k) (T : ℝ) (x : ℝ → MonitorState k)
    (hx : ODE.IsLocalForwardODESol (smoothedMonitorField U n) univ x₀ T x) :
    ∫ t in (0 : ℝ)..T, smoothedMonitorOutput U n (x t) ≤
      monBound T_halt +
        (monBound T_halt / monitorDelta + 1) * (Real.pi * (monitorEpsilon : ℝ)) := by
  obtain ⟨hx_mon, hφ_cont, hφ_mass⟩ :=
    isMonitorSol_of_isLocalForwardODESol_smoothedMonitorField U n hx
  have ho_bound := integral_monitorOutput_le_of_halting hT hx_mon hφ_cont
  have hs_int : IntervalIntegrable (fun t ↦ smoothedMonitorOutput U n (x t)) volume 0 T :=
    (((continuous_smoothedMonitorOutput U n).comp_continuousOn hx.continuousOn).mono
      (by rw [uIcc_of_le hx.nonneg])).intervalIntegrable
  have ho_int : IntervalIntegrable (fun t ↦ monitorOutput k (x t)) volume 0 T :=
    (((continuous_monitorOutput k).comp_continuousOn hx.continuousOn).mono
      (by rw [uIcc_of_le hx.nonneg])).intervalIntegrable
  have hsig_cont : Continuous fun t : ℝ ↦ monitorSigma (monTheta (x 0) + (t - 0)) :=
    continuous_const.div (continuous_const.add ((continuous_const.add
      (continuous_id.sub continuous_const)).pow 2)) fun _ ↦ by dsimp; positivity
  have hdiff_le : ∫ t in (0 : ℝ)..T, (smoothedMonitorOutput U n (x t) - monitorOutput k (x t)) ≤
      Real.pi * (monitorEpsilon : ℝ) := by
    have h1 := intervalIntegral.integral_mono_on hx.nonneg (hs_int.sub ho_int)
      (hsig_cont.intervalIntegrable 0 T) fun t ht ↦ by
        have hθ := monTheta_eq_of_isMonitorSol hx_mon t ht
        rw [← hθ]
        exact (le_abs_self _).trans (abs_smoothedMonitorOutput_sub_le U n (x t))
    exact h1.trans (integral_monitorSigma_le (monTheta (x 0)))
  have hsub_eq : (∫ t in (0 : ℝ)..T, smoothedMonitorOutput U n (x t)) -
      (∫ t in (0 : ℝ)..T, monitorOutput k (x t)) =
      ∫ t in (0 : ℝ)..T, (smoothedMonitorOutput U n (x t) - monitorOutput k (x t)) :=
    (intervalIntegral.integral_sub hs_int ho_int).symm
  have h1 : monBound T_halt / monitorDelta *
      ∫ t in (0 : ℝ)..T, forcingNorm (smoothedForcing U n x t) ≤
      monBound T_halt / monitorDelta * (Real.pi * (monitorEpsilon : ℝ)) :=
    mul_le_mul_of_nonneg_left hφ_mass (div_nonneg (monBound_nonneg T_halt) monitorDelta_pos.le)
  linarith

/-- Whenever `U` halts on `n`,
`accumulatedOutput (smoothedMonitorField U n) (smoothedMonitorOutput U n) < ⊤`. -/
theorem accumulatedOutput_smoothedMonitor_lt_top_of_halting {k S : ℕ} {U : RegMachine k S}
    {n T_halt : ℕ} (hT : U.HaltsIn n T_halt) :
    accumulatedOutput (smoothedMonitorField U n) (smoothedMonitorOutput U n) < ⊤ :=
  (accumulatedOutput_lt_top_iff' _ _).mpr ⟨_, fun x₀ T x hx ↦
    halting_bound_smoothedMonitor hT x₀ T x hx⟩

/-- Global existence of the `smoothedMonitorField U n` trajectory starting at
`monitorInitState k n`. -/
theorem exists_globalForwardODESol_smoothedMonitor {k S : ℕ} (U : RegMachine k S) (n : ℕ)
    (x₀ : MonitorState k) :
    ∃ x : ℝ → MonitorState k,
      ODE.IsGlobalForwardODESol (smoothedMonitorField U n) univ x₀ x := by
  rcases ODE.exists_globalForwardODESol_or_compact_exit isOpen_univ
    (locallyLipschitz_smoothedMonitorField U n).locallyLipschitzOn (mem_univ x₀) with
    ⟨x, hx, _⟩ | ⟨T_max, hT_pos, x, _, hx, _, hexit⟩
  · exact ⟨x, hx⟩
  · exfalso
    have hcont_x : ContinuousOn x (Ico 0 T_max) := hx.continuousOn
    have hφ_cont : ContinuousOn (smoothedForcing U n x) (Ico 0 T_max) :=
      continuousOn_smoothedForcing U n hcont_x
    have hderiv : ∀ t ∈ Ico 0 T_max, HasDerivWithinAt x
        (monitorForcedField U n (smoothedForcing U n x) t (x t)) (Ico 0 T_max) t :=
      fun t ht ↦ (hx.hasDerivWithinAt ht).congr_deriv
        (monitorForcedField_smoothedForcing U n x t).symm
    have hφ_bd : ∀ t ∈ Ico 0 T_max, ∫ s in (0 : ℝ)..t, forcingNorm (smoothedForcing U n x s) ≤
        monitorDelta := fun t ht ↦ by
      have hx_loc : ODE.IsLocalForwardODESol (smoothedMonitorField U n) univ x₀ t x :=
        hx.restrict_Icc ht.1 ht.2
      exact (isMonitorSol_of_isLocalForwardODESol_smoothedMonitorField U n hx_loc).2.2.trans
        pi_mul_monitorEpsilon_lt_monitorDelta.le
    obtain ⟨R, hR⟩ := bounded_on_Ico_of_forcing_bdd hT_pos hcont_x hderiv hφ_cont hφ_bd
    have hblow := ODE.tendsto_norm_atTop_of_compact_exit (E := MonitorState k) fun K hK ↦
      hexit K hK (subset_univ _)
    obtain ⟨t, hgt, ht⟩ :=
      ((Filter.tendsto_atTop.mp hblow (R + 1)).and
        (Ico_mem_nhdsLT hT_pos)).exists
    linarith [hR t ht]

/-- When `U` diverges on `n`, the global trajectory of `smoothedMonitorField U n` from `x_n^*` has
divergent smoothed output (`\int_0^T ô(x(t)) dt → +∞`). -/
theorem nonhalt_diverges_smoothedMonitor {k S : ℕ} {U : RegMachine k S} {n : ℕ}
    (hdiv : ¬ U.HaltsOn n) :
    ∃ x : ℝ → MonitorState k,
      ODE.IsGlobalForwardODESol (smoothedMonitorField U n) univ (monitorInitState k n) x ∧
      Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T, smoothedMonitorOutput U n (x t)) atTop atTop := by
  obtain ⟨x, hx⟩ := exists_globalForwardODESol_smoothedMonitor U n (monitorInitState k n)
  have hx_mon : IsGlobalMonitorSol U n (smoothedForcing U n x) 0 x :=
    ⟨hx.continuousOn, fun t ht ↦
      (hx.hasDerivWithinAt ht).congr_deriv (monitorForcedField_smoothedForcing U n x t).symm⟩
  have hφ_cont : ContinuousOn (smoothedForcing U n x) (Ici 0) :=
    continuousOn_smoothedForcing U n hx.continuousOn
  have hφ_mass : ∀ T ≥ 0, ∫ t in (0 : ℝ)..T, forcingNorm (smoothedForcing U n x t) ≤ monitorDelta :=
    fun T hT ↦
      (isMonitorSol_of_isLocalForwardODESol_smoothedMonitorField U n
        (hx.restrict_Icc hT)).2.2.trans pi_mul_monitorEpsilon_lt_monitorDelta.le
  have hdiv_o := tendsto_integral_monitorOutput_atTop_of_nonhalt hdiv hφ_cont hφ_mass
    hx.apply_zero hx_mon
  refine ⟨x, hx, Filter.tendsto_atTop_mono' atTop ?_
    (hdiv_o.atTop_add (tendsto_const_nhds (x := -(Real.pi * (monitorEpsilon : ℝ)))))⟩
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with T hT
  have hx_loc := hx.restrict_Icc hT
  obtain ⟨hx_seg, _, _⟩ := isMonitorSol_of_isLocalForwardODESol_smoothedMonitorField U n hx_loc
  have hs_int : IntervalIntegrable (fun t ↦ smoothedMonitorOutput U n (x t)) volume 0 T :=
    (((continuous_smoothedMonitorOutput U n).comp_continuousOn hx_loc.continuousOn).mono
      (by rw [uIcc_of_le hT])).intervalIntegrable
  have ho_int : IntervalIntegrable (fun t ↦ monitorOutput k (x t)) volume 0 T :=
    (((continuous_monitorOutput k).comp_continuousOn hx_loc.continuousOn).mono
      (by rw [uIcc_of_le hT])).intervalIntegrable
  have hsig_cont : Continuous fun t : ℝ ↦ monitorSigma (monTheta (x 0) + (t - 0)) :=
    continuous_const.div (continuous_const.add ((continuous_const.add
      (continuous_id.sub continuous_const)).pow 2)) fun _ ↦ by dsimp; positivity
  have hdiff_le : ∫ t in (0 : ℝ)..T, (monitorOutput k (x t) - smoothedMonitorOutput U n (x t)) ≤
      Real.pi * (monitorEpsilon : ℝ) := by
    have h1 := intervalIntegral.integral_mono_on hT (ho_int.sub hs_int)
      (hsig_cont.intervalIntegrable 0 T) fun t ht ↦ by
        have hθ := monTheta_eq_of_isMonitorSol hx_seg t ht
        rw [← hθ]
        exact (le_abs_self _).trans
          (by rw [abs_sub_comm]; exact abs_smoothedMonitorOutput_sub_le U n (x t))
    exact h1.trans (integral_monitorSigma_le (monTheta (x 0)))
  have hsub_eq : (∫ t in (0 : ℝ)..T, monitorOutput k (x t)) -
      (∫ t in (0 : ℝ)..T, smoothedMonitorOutput U n (x t)) =
      ∫ t in (0 : ℝ)..T, (monitorOutput k (x t) - smoothedMonitorOutput U n (x t)) :=
    (intervalIntegral.integral_sub ho_int hs_int).symm
  linarith

/-- Whenever `U` does not halt on `n`,
`accumulatedOutput (smoothedMonitorField U n) (smoothedMonitorOutput U n) = ⊤`. -/
theorem accumulatedOutput_smoothedMonitor_eq_top_of_nonhalt {k S : ℕ} {U : RegMachine k S} {n : ℕ}
    (hdiv : ¬ U.HaltsOn n) :
    accumulatedOutput (smoothedMonitorField U n) (smoothedMonitorOutput U n) = ⊤ := by
  rw [eq_top_iff]; refine le_of_not_gt fun hlt ↦ ?_
  obtain ⟨M, _, hM⟩ := (accumulatedOutput_lt_top_iff _ _).mp hlt
  obtain ⟨x, hx, hlim⟩ := nonhalt_diverges_smoothedMonitor hdiv
  obtain ⟨T, hT0, hT⟩ := ((Filter.tendsto_atTop.mp hlim (M + 1)).and
    (Filter.eventually_ge_atTop (0 : ℝ))).exists
  linarith [hM (monitorInitState k n) T x (hx.restrict_Icc hT)]

/-- Halting witness for smoothed monitor: `toyMachine` on input `1` stays uniformly bounded. -/
theorem toyMachine_halt_smoothedMonitor_bound :
    accumulatedOutput (smoothedMonitorField toyMachine 1) (smoothedMonitorOutput toyMachine 1) <
      ⊤ := by
  have h1 : toyMachine.HaltsIn 1 1 := by
    rw [RegMachine.haltsIn_def, Function.iterate_one,
      show (0 : Fin 2) = Fin.castSucc (0 : Fin 1) from rfl, RegMachine.step_castSucc,
      show toyMachine.prog 0 = .dec 0 0 1 from rfl, RegInstr.evalStep_dec, initReg_zero]
    simp
  exact accumulatedOutput_smoothedMonitor_lt_top_of_halting h1

/-- Non-halting witness for smoothed monitor: `toyMachine` on input `0` diverges to `⊤`. -/
theorem toyMachine_nonhalt_smoothedMonitor_diverges :
    accumulatedOutput (smoothedMonitorField toyMachine 0) (smoothedMonitorOutput toyMachine 0) =
      ⊤ :=
  accumulatedOutput_smoothedMonitor_eq_top_of_nonhalt toyMachine_not_haltsOn_zero

end SmoothedMonitor

end Papers.arxiv_2609_22058
