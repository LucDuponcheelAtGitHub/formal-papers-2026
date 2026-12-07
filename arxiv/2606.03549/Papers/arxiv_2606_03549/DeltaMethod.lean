module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vadim A. Porvatov, Andrey A. Dukhovny, and Andrey M. Lange, "How Many Trees in a Random Forest?
A Revisited Approach With Plateau Search and Optuna Integration", arXiv:2606.03549 (v2),
https://arxiv.org/abs/2606.03549 (IEEE Access 14, 2026, pp. 93670-93693, DOI:
10.1109/ACCESS.2026.3705574). Original paper copyright (c) 2026 the authors, licensed under CC BY
4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Delta-Method Approximations for the Signed Relative Plateau Difference

This module formalizes Lemma 1 (Delta-method approximations) and the higher-order Taylor remainder
bounds for `g(x, y) = (y - x) / x` from Section 3.3 and the Appendix of Porvatov, Dukhovny, and
Lange, *How Many Trees in a Random Forest? A Revisited Approach With Plateau Search and Optuna
Integration* (`arXiv:2606.03549v2`).

## Main declarations

- `Papers.«arxiv-2606.03549».relDiff`: bivariate relative difference `g(x, y) = (y - x) / x`.
- `Papers.«arxiv-2606.03549».taylor1RelDiff`, `Papers.«arxiv-2606.03549».taylor2RelDiff`: first- and
  second-order Taylor polynomials of `g` around `(μ_B, μ_R)`.
- `Papers.«arxiv-2606.03549».hasFDerivAt_relDiff`: Fréchet derivative of `g` at `(μ_B, μ_R)`
  (`μ_B ≠ 0`).
- `Papers.«arxiv-2606.03549».relDiff_sub_taylor1RelDiff`,
  `Papers.«arxiv-2606.03549».relDiff_sub_taylor2RelDiff`: exact algebraic Taylor remainder
  identities.
- `Papers.«arxiv-2606.03549».integral_taylor1RelDiff`,
  `Papers.«arxiv-2606.03549».integral_taylor2RelDiff`: exact conditional expectations of
  `T_1(S_B, S_R)` and `T_2(S_B, S_R)`.
- `Papers.«arxiv-2606.03549».variance_taylor1RelDiff`: exact first-order delta-method conditional
  variance formula for `T_1(S_B, S_R)`.
- `Papers.«arxiv-2606.03549».abs_integral_mul_le_sqrt_mul_sqrt`,
  `Papers.«arxiv-2606.03549».abs_covariance_le_sqrt_mul_sqrt`: Cauchy–Schwarz inequalities for
  `L²(P)` integrals and covariances.
- `Papers.«arxiv-2606.03549».isLittleO_integral_relDiff_sub_taylor2`,
  `Papers.«arxiv-2606.03549».isLittleO_variance_relDiff_sub_taylor1`: rigorous `o(B⁻¹)` asymptotic
  delta-method error bounds when `|S_B|` is bounded away from `0`, variances are `O(B⁻¹)`, and
  fourth central moments decay as `o(B⁻¹)`.

## Source correspondence

- `main.tex`:
  - Section 3.3 (`\label{lemma:delta}`, `\eqref{eq:delta_mean_G}`, `\eqref{eq:delta_var_G}`,
    lines 1029–1078) and Appendix (lines 1716–1840).
-/

@[expose] public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace Papers.arxiv_2606_03549

/-- Relative difference function `g(x, y) = (y - x) / x`. -/
def relDiff (x y : ℝ) : ℝ :=
  (y - x) / x

/-- Unfolding formula for `relDiff`. -/
theorem relDiff_def (x y : ℝ) : relDiff x y = (y - x) / x :=
  rfl

/-- Equivalent quotient representation `y / x - 1` when `x ≠ 0`. -/
theorem relDiff_eq_div_sub_one {x : ℝ} (hx : x ≠ 0) (y : ℝ) :
    relDiff x y = y / x - 1 := by
  rw [relDiff_def]
  field_simp [hx]

/-- First-order Taylor expansion of `g(x, y) = (y - x) / x` around `(μ_B, μ_R)`. -/
def taylor1RelDiff (μB μR x y : ℝ) : ℝ :=
  (μR - μB) / μB - (μR / μB ^ 2) * (x - μB) + (1 / μB) * (y - μR)

/-- Unfolding formula for `taylor1RelDiff`. -/
theorem taylor1RelDiff_def (μB μR x y : ℝ) :
    taylor1RelDiff μB μR x y =
      (μR - μB) / μB - (μR / μB ^ 2) * (x - μB) + (1 / μB) * (y - μR) :=
  rfl

/-- At the expansion point `(μ_B, μ_R)`, `taylor1RelDiff` equals `relDiff μ_B μ_R`. -/
@[simp, grind =]
theorem taylor1RelDiff_self (μB μR : ℝ) :
    taylor1RelDiff μB μR μB μR = relDiff μB μR := by
  simp [taylor1RelDiff_def, relDiff_def]

/-- Second-order Taylor expansion of `g(x, y) = (y - x) / x` around `(μ_B, μ_R)`. -/
def taylor2RelDiff (μB μR x y : ℝ) : ℝ :=
  taylor1RelDiff μB μR x y + (μR / μB ^ 3) * (x - μB) ^ 2 -
    (1 / μB ^ 2) * (x - μB) * (y - μR)

/-- Unfolding formula for `taylor2RelDiff`. -/
theorem taylor2RelDiff_def (μB μR x y : ℝ) :
    taylor2RelDiff μB μR x y =
      taylor1RelDiff μB μR x y + (μR / μB ^ 3) * (x - μB) ^ 2 -
        (1 / μB ^ 2) * (x - μB) * (y - μR) :=
  rfl

/-- At the expansion point `(μ_B, μ_R)`, `taylor2RelDiff` equals `relDiff μ_B μ_R`. -/
@[simp, grind =]
theorem taylor2RelDiff_self (μB μR : ℝ) :
    taylor2RelDiff μB μR μB μR = relDiff μB μR := by
  simp [taylor2RelDiff_def]

/-- Fréchet derivative of `(x, y) ↦ (y - x) / x` at `(μ_B, μ_R)` when `μ_B ≠ 0`. -/
theorem hasFDerivAt_relDiff {μB μR : ℝ} (hμB : μB ≠ 0) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ relDiff p.1 p.2)
      ((-μR / μB ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (1 / μB) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (μB, μR) := by
  have hfst : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (μB, μR) :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (μB, μR) :=
    hasFDerivAt_snd
  have hsub : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2 - p.1)
      (ContinuousLinearMap.snd ℝ ℝ ℝ - ContinuousLinearMap.fst ℝ ℝ ℝ) (μB, μR) :=
    hsnd.sub hfst
  have hinv : HasFDerivAt (fun p : ℝ × ℝ ↦ (p.1)⁻¹)
      ((-ContinuousLinearMap.mulLeftRight ℝ ℝ μB⁻¹ μB⁻¹).comp
        (ContinuousLinearMap.fst ℝ ℝ ℝ)) (μB, μR) :=
    (hasFDerivAt_inv' hμB).comp (μB, μR) hfst
  have hmul := hsub.mul hinv
  have h_eq : (fun p : ℝ × ℝ ↦ relDiff p.1 p.2) =
      (fun p : ℝ × ℝ ↦ p.2 - p.1) * fun p : ℝ × ℝ ↦ (p.1)⁻¹ := by
    ext p
    simp [relDiff_def, div_eq_mul_inv]
  rw [← h_eq] at hmul
  refine hmul.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [add_apply, sub_apply, smul_apply, neg_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.mulLeftRight_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul]
  field_simp [hμB]
  ring

/-- Exact algebraic remainder for the first-order Taylor expansion of `relDiff`. -/
theorem relDiff_sub_taylor1RelDiff {μB μR x y : ℝ} (hμB : μB ≠ 0) (hx : x ≠ 0) :
    relDiff x y - taylor1RelDiff μB μR x y =
      (μR * (x - μB) ^ 2 - μB * (x - μB) * (y - μR)) / (x * μB ^ 2) := by
  rw [relDiff_def, taylor1RelDiff_def]
  field_simp [hμB, hx]
  ring

/-- Exact algebraic remainder for the second-order Taylor expansion of `relDiff`. -/
theorem relDiff_sub_taylor2RelDiff {μB μR x y : ℝ} (hμB : μB ≠ 0) (hx : x ≠ 0) :
    relDiff x y - taylor2RelDiff μB μR x y =
      (x - μB) ^ 2 * (μB * (y - μR) - μR * (x - μB)) / (x * μB ^ 3) := by
  rw [relDiff_def, taylor2RelDiff_def, taylor1RelDiff_def]
  field_simp [hμB, hx]
  ring

/-- Exact expectation of the first-order Taylor expansion around `(𝔼[S_B], 𝔼[S_R])`. -/
theorem integral_taylor1RelDiff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {S_B S_R : Ω → ℝ} (hB : Integrable S_B P) (hR : Integrable S_R P) :
    P[fun ω ↦ taylor1RelDiff P[S_B] P[S_R] (S_B ω) (S_R ω)] =
      (P[S_R] - P[S_B]) / P[S_B] := by
  simp_rw [taylor1RelDiff_def]
  have hBc : Integrable (fun ω ↦ S_B ω - P[S_B]) P := hB.sub (integrable_const _)
  have hRc : Integrable (fun ω ↦ S_R ω - P[S_R]) P := hR.sub (integrable_const _)
  have h1 : Integrable (fun ω ↦ (P[S_R] - P[S_B]) / P[S_B] -
      (P[S_R] / P[S_B] ^ 2) * (S_B ω - P[S_B])) P :=
    (integrable_const _).sub (hBc.const_mul _)
  have h2 : Integrable (fun ω ↦ (1 / P[S_B]) * (S_R ω - P[S_R])) P :=
    hRc.const_mul _
  rw [integral_add h1 h2, integral_sub (integrable_const _) (hBc.const_mul _),
    integral_const, integral_const_mul, integral_const_mul,
    integral_sub hB (integrable_const _), integral_sub hR (integrable_const _),
    integral_const, integral_const]
  simp

/-- Exact conditional expectation of the second-order Taylor approximation `T_2(S_B, S_R)` around
`(𝔼[S_B], 𝔼[S_R])`. -/
theorem integral_taylor2RelDiff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {S_B S_R : Ω → ℝ} (hB : MemLp S_B 2 P) (hR : MemLp S_R 2 P) :
    P[fun ω ↦ taylor2RelDiff P[S_B] P[S_R] (S_B ω) (S_R ω)] =
      (P[S_R] - P[S_B]) / P[S_B] + (P[S_R] / P[S_B] ^ 3) * Var[S_B; P] -
        (1 / P[S_B] ^ 2) * cov[S_B, S_R; P] := by
  have hB1 : Integrable S_B P := hB.integrable one_le_two
  have hR1 : Integrable S_R P := hR.integrable one_le_two
  have hBc : MemLp (fun ω ↦ S_B ω - P[S_B]) 2 P := hB.sub (memLp_const _)
  have hRc : MemLp (fun ω ↦ S_R ω - P[S_R]) 2 P := hR.sub (memLp_const _)
  have hT1 : Integrable (fun ω ↦ taylor1RelDiff P[S_B] P[S_R] (S_B ω) (S_R ω)) P := by
    simp_rw [taylor1RelDiff_def]
    exact ((integrable_const _).sub ((hB1.sub (integrable_const _)).const_mul _)).add
      ((hR1.sub (integrable_const _)).const_mul _)
  have hQuad : Integrable (fun ω ↦ (P[S_R] / P[S_B] ^ 3) * (S_B ω - P[S_B]) ^ 2) P :=
    hBc.integrable_sq.const_mul _
  have hT1Q : Integrable (fun ω ↦ taylor1RelDiff P[S_B] P[S_R] (S_B ω) (S_R ω) +
      (P[S_R] / P[S_B] ^ 3) * (S_B ω - P[S_B]) ^ 2) P :=
    hT1.add hQuad
  have hCross : Integrable (fun ω ↦ (1 / P[S_B] ^ 2) * (S_B ω - P[S_B]) * (S_R ω - P[S_R])) P := by
    have hmul : Integrable (fun ω ↦ (S_B ω - P[S_B]) * (S_R ω - P[S_R])) P :=
      hBc.integrable_mul hRc
    simpa only [mul_assoc] using hmul.const_mul (1 / P[S_B] ^ 2)
  have h_eq : (fun ω ↦ taylor2RelDiff P[S_B] P[S_R] (S_B ω) (S_R ω)) =
      fun ω ↦ (taylor1RelDiff P[S_B] P[S_R] (S_B ω) (S_R ω) +
        (P[S_R] / P[S_B] ^ 3) * (S_B ω - P[S_B]) ^ 2) -
        (1 / P[S_B] ^ 2) * (S_B ω - P[S_B]) * (S_R ω - P[S_R]) := by
    ext ω
    rw [taylor2RelDiff_def]
  rw [h_eq, integral_sub hT1Q hCross, integral_add hT1 hQuad,
    integral_taylor1RelDiff P hB1 hR1, integral_const_mul,
    ← variance_eq_integral hB.aemeasurable]
  have hCross_eq : P[fun ω ↦ (1 / P[S_B] ^ 2) * (S_B ω - P[S_B]) * (S_R ω - P[S_R])] =
      (1 / P[S_B] ^ 2) * cov[S_B, S_R; P] := by
    rw [covariance]
    simpa only [mul_assoc] using
      integral_const_mul (1 / P[S_B] ^ 2) (fun ω ↦ (S_B ω - P[S_B]) * (S_R ω - P[S_R]))
  rw [hCross_eq]

/-- Exact conditional variance of the first-order Taylor approximation `T_1(S_B, S_R)` around
`(𝔼[S_B], 𝔼[S_R])`. -/
theorem variance_taylor1RelDiff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {S_B S_R : Ω → ℝ} (hB : MemLp S_B 2 P) (hR : MemLp S_R 2 P) :
    Var[fun ω ↦ taylor1RelDiff P[S_B] P[S_R] (S_B ω) (S_R ω); P] =
      (P[S_R] ^ 2 / P[S_B] ^ 4) * Var[S_B; P] + (1 / P[S_B] ^ 2) * Var[S_R; P] -
        2 * (P[S_R] / P[S_B] ^ 3) * cov[S_B, S_R; P] := by
  have hBc : MemLp (fun ω ↦ S_B ω - P[S_B]) 2 P := hB.sub (memLp_const _)
  have hRc : MemLp (fun ω ↦ S_R ω - P[S_R]) 2 P := hR.sub (memLp_const _)
  let f1 : Ω → ℝ := fun ω ↦ -(P[S_R] / P[S_B] ^ 2) * (S_B ω - P[S_B])
  let f2 : Ω → ℝ := fun ω ↦ (1 / P[S_B]) * (S_R ω - P[S_R])
  have h1 : MemLp f1 2 P := hBc.const_mul _
  have h2 : MemLp f2 2 P := hRc.const_mul _
  have h12 : MemLp (fun ω ↦ f1 ω + f2 ω) 2 P := h1.add h2
  have h_eq : (fun ω ↦ taylor1RelDiff P[S_B] P[S_R] (S_B ω) (S_R ω)) =
      fun ω ↦ (P[S_R] - P[S_B]) / P[S_B] + (f1 ω + f2 ω) := by
    ext ω
    simp only [f1, f2]
    rw [taylor1RelDiff_def]
    ring
  rw [h_eq, variance_const_add h12.aestronglyMeasurable, variance_fun_add h1 h2]
  simp only [f1, f2, variance_const_mul, covariance_const_mul_left, covariance_const_mul_right,
    variance_sub_const hB.aestronglyMeasurable, variance_sub_const hR.aestronglyMeasurable,
    covariance_sub_const_left (hB.integrable one_le_two),
    covariance_sub_const_right (hR.integrable one_le_two)]
  ring

/-- Cauchy–Schwarz inequality for `L²(P)` integrals of real-valued random variables. -/
theorem abs_integral_mul_le_sqrt_mul_sqrt {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    |P[fun ω ↦ X ω * Y ω]| ≤ √(P[fun ω ↦ X ω ^ 2]) * √(P[fun ω ↦ Y ω ^ 2]) := by
  have hXY : Integrable (fun ω ↦ X ω * Y ω) P := hX.integrable_mul hY
  have hX2 : Integrable (fun ω ↦ X ω ^ 2) P := hX.integrable_sq
  have hY2 : Integrable (fun ω ↦ Y ω ^ 2) P := hY.integrable_sq
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * P[fun ω ↦ X ω ^ 2] + 2 * t * P[fun ω ↦ X ω * Y ω] +
      P[fun ω ↦ Y ω ^ 2] := by
    intro t
    have hnn : 0 ≤ P[fun ω ↦ (t * X ω + Y ω) ^ 2] := integral_nonneg fun ω ↦ sq_nonneg _
    have h12 : Integrable (fun ω ↦ t ^ 2 * X ω ^ 2 + 2 * t * (X ω * Y ω)) P :=
      (hX2.const_mul _).add (hXY.const_mul _)
    have hexp : (fun ω ↦ (t * X ω + Y ω) ^ 2) =
        fun ω ↦ (t ^ 2 * X ω ^ 2 + 2 * t * (X ω * Y ω)) + Y ω ^ 2 := by
      ext ω
      ring
    rw [hexp, integral_add h12 hY2, integral_add (hX2.const_mul _) (hXY.const_mul _),
      integral_const_mul, integral_const_mul] at hnn
    exact hnn
  have hsq : P[fun ω ↦ X ω * Y ω] ^ 2 ≤ P[fun ω ↦ X ω ^ 2] * P[fun ω ↦ Y ω ^ 2] := by
    by_cases hA : P[fun ω ↦ X ω ^ 2] = 0
    · by_contra! hpos
      have hne : P[fun ω ↦ X ω * Y ω] ≠ 0 := by
        intro hz
        rw [hA, zero_mul, hz, sq, zero_mul] at hpos
        exact lt_irrefl 0 hpos
      have hbad := hquad (-(P[fun ω ↦ Y ω ^ 2] + 1) / (2 * P[fun ω ↦ X ω * Y ω]))
      rw [hA, mul_zero, zero_add] at hbad
      have hsimp : 2 * (-(P[fun ω ↦ Y ω ^ 2] + 1) / (2 * P[fun ω ↦ X ω * Y ω])) *
          P[fun ω ↦ X ω * Y ω] + P[fun ω ↦ Y ω ^ 2] = -1 := by
        field_simp [hne]
        ring
      linarith
    · have hA_pos : 0 < P[fun ω ↦ X ω ^ 2] :=
        lt_of_le_of_ne (integral_nonneg fun _ ↦ sq_nonneg _) (Ne.symm hA)
      have hbad := hquad (-P[fun ω ↦ X ω * Y ω] / P[fun ω ↦ X ω ^ 2])
      have hsimp : (-P[fun ω ↦ X ω * Y ω] / P[fun ω ↦ X ω ^ 2]) ^ 2 * P[fun ω ↦ X ω ^ 2] +
          2 * (-P[fun ω ↦ X ω * Y ω] / P[fun ω ↦ X ω ^ 2]) * P[fun ω ↦ X ω * Y ω] +
          P[fun ω ↦ Y ω ^ 2] =
          (P[fun ω ↦ X ω ^ 2] * P[fun ω ↦ Y ω ^ 2] - P[fun ω ↦ X ω * Y ω] ^ 2) /
            P[fun ω ↦ X ω ^ 2] := by
        field_simp [hA_pos.ne']
        ring
      rw [hsimp] at hbad
      have hnum : 0 ≤ P[fun ω ↦ X ω ^ 2] * P[fun ω ↦ Y ω ^ 2] - P[fun ω ↦ X ω * Y ω] ^ 2 := by
        by_contra! hlt
        have : (P[fun ω ↦ X ω ^ 2] * P[fun ω ↦ Y ω ^ 2] - P[fun ω ↦ X ω * Y ω] ^ 2) /
            P[fun ω ↦ X ω ^ 2] < 0 := div_neg_of_neg_of_pos hlt hA_pos
        linarith
      linarith
  dsimp only at hsq ⊢
  rw [← Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _)]
  exact Real.le_sqrt_of_sq_le (by simpa only [sq_abs] using hsq)

/-- Cauchy–Schwarz inequality for covariance: `|cov[X, Y; P]| ≤ √Var[X; P] * √Var[Y; P]`. -/
theorem abs_covariance_le_sqrt_mul_sqrt {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    |cov[X, Y; P]| ≤ √Var[X; P] * √Var[Y; P] := by
  rw [covariance, variance_eq_integral hX.aemeasurable, variance_eq_integral hY.aemeasurable]
  exact abs_integral_mul_le_sqrt_mul_sqrt P (hX.sub (memLp_const _)) (hY.sub (memLp_const _))

/-- Helper: squaring an `L⁴(P)` real function produces an `L²(P)` function. -/
private theorem memLp_sq_of_memLp_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hf : MemLp f 4 P) : MemLp (fun ω ↦ f ω ^ 2) 2 P := by
  have haesm : AEStronglyMeasurable (fun ω ↦ f ω ^ 2) P := hf.aestronglyMeasurable.pow 2
  rw [memLp_two_iff_integrable_sq haesm]
  have hint : Integrable (fun ω ↦ ‖f ω‖ ^ (4 : ℝ)) P :=
    hf.integrable_norm_rpow (by norm_num) (by norm_num)
  refine hint.congr (ae_of_all P fun ω ↦ ?_)
  dsimp only
  rw [Real.norm_eq_abs, ← Real.rpow_natCast]
  norm_num
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs]

/-- Helper: if `f =O[atTop] (·⁻¹)` and `g =o[atTop] (·⁻¹)` are nonnegative, then
`fun B ↦ √(f B) * √(g B) =o[atTop] (·⁻¹)`. -/
theorem sqrt_mul_sqrt_isLittleO_inv {f g : ℕ → ℝ} (hf_nn : ∀ B, 0 ≤ f B)
    (hg_nn : ∀ B, 0 ≤ g B) (hf : f =O[atTop] (fun B : ℕ ↦ (B : ℝ)⁻¹))
    (hg : g =o[atTop] (fun B : ℕ ↦ (B : ℝ)⁻¹)) :
    (fun B : ℕ ↦ √(f B) * √(g B)) =o[atTop] (fun B : ℕ ↦ (B : ℝ)⁻¹) := by
  rw [isLittleO_iff]
  intro c hc
  obtain ⟨C, hC_pos, hCf⟩ := hf.exists_pos
  rw [isBigOWith_iff] at hCf
  rw [isLittleO_iff] at hg
  have hc2 : 0 < c ^ 2 / C := by positivity
  filter_upwards [hCf, hg hc2, eventually_ge_atTop 1] with B hBf hBg hB1
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hB1)
  have hB_inv_nn : 0 ≤ (B : ℝ)⁻¹ := inv_nonneg.mpr hB_pos.le
  rw [Real.norm_of_nonneg (hf_nn B), Real.norm_of_nonneg hB_inv_nn] at hBf
  rw [Real.norm_of_nonneg (hg_nn B), Real.norm_of_nonneg hB_inv_nn] at hBg
  rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
    Real.norm_of_nonneg hB_inv_nn]
  have hprod : f B * g B ≤ (c * (B : ℝ)⁻¹) ^ 2 := by
    calc
      f B * g B ≤ (C * (B : ℝ)⁻¹) * (c ^ 2 / C * (B : ℝ)⁻¹) :=
        mul_le_mul hBf hBg (hg_nn B) (mul_nonneg hC_pos.le hB_inv_nn)
      _ = (c * (B : ℝ)⁻¹) ^ 2 := by
        field_simp [hC_pos.ne']
  rw [← Real.sqrt_mul (hf_nn B)]
  exact Real.sqrt_le_iff.mpr ⟨mul_nonneg hc.le hB_inv_nn, hprod⟩

/-- Rigorous `o(B⁻¹)` asymptotic bound for the second-order delta-method mean approximation:
when `|S_B|` is bounded away from `0` a.e., `𝔼[S_B] → S_∞ ≠ 0`, `𝔼[S_R] → S_∞`, variances are
`O(B⁻¹)`, and fourth central moments decay as `o(B⁻¹)`, we have
`𝔼[(S_R - S_B) / S_B] - 𝔼[T_2(S_B, S_R)] = o(B⁻¹)`. -/
theorem isLittleO_integral_relDiff_sub_taylor2
    {Ω : ℕ → Type*} [∀ B, MeasurableSpace (Ω B)] (P : (B : ℕ) → Measure (Ω B))
    [∀ B, IsProbabilityMeasure (P B)] (S_B S_R : (B : ℕ) → Ω B → ℝ)
    {S_inf δ : ℝ} (hS : S_inf ≠ 0) (hδ : 0 < δ)
    (hLB : ∀ B, ∀ᵐ ω ∂(P B), δ ≤ |S_B B ω|)
    (hB4 : ∀ B, MemLp (S_B B) 4 (P B)) (hR4 : ∀ B, MemLp (S_R B) 4 (P B))
    (hμB : Tendsto (fun B ↦ (P B)[S_B B]) atTop (nhds S_inf))
    (hμR : Tendsto (fun B ↦ (P B)[S_R B]) atTop (nhds S_inf))
    (hVarB : (fun B ↦ Var[S_B B; P B]) =O[atTop] (fun B : ℕ ↦ (B : ℝ)⁻¹))
    (hVarR : (fun B ↦ Var[S_R B; P B]) =O[atTop] (fun B : ℕ ↦ (B : ℝ)⁻¹))
    (hm4B : (fun B ↦ (P B)[fun ω ↦ (S_B B ω - (P B)[S_B B]) ^ 4]) =o[atTop]
      (fun B : ℕ ↦ (B : ℝ)⁻¹)) :
    (fun B ↦ (P B)[fun ω ↦ relDiff (S_B B ω) (S_R B ω)] -
        (P B)[fun ω ↦ taylor2RelDiff (P B)[S_B B] (P B)[S_R B] (S_B B ω) (S_R B ω)]) =o[atTop]
      (fun B : ℕ ↦ (B : ℝ)⁻¹) := by
  have hB2 : ∀ B, MemLp (S_B B) 2 (P B) := fun B ↦ (hB4 B).mono_exponent (by norm_num)
  have hR2 : ∀ B, MemLp (S_R B) 2 (P B) := fun B ↦ (hR4 B).mono_exponent (by norm_num)
  have hBc2 : ∀ B, MemLp (fun ω ↦ S_B B ω - (P B)[S_B B]) 2 (P B) := fun B ↦
    (hB2 B).sub (memLp_const _)
  have hRc2 : ∀ B, MemLp (fun ω ↦ S_R B ω - (P B)[S_R B]) 2 (P B) := fun B ↦
    (hR2 B).sub (memLp_const _)
  have hBcSq2 : ∀ B, MemLp (fun ω ↦ (S_B B ω - (P B)[S_B B]) ^ 2) 2 (P B) := fun B ↦
    memLp_sq_of_memLp_four ((hB4 B).sub (memLp_const _))
  have hRcSq2 : ∀ B, MemLp (fun ω ↦ (S_R B ω - (P B)[S_R B]) ^ 2) 2 (P B) := fun B ↦
    memLp_sq_of_memLp_four ((hR4 B).sub (memLp_const _))
  have hg_mem : ∀ B, MemLp (fun ω ↦ relDiff (S_B B ω) (S_R B ω)) 2 (P B) := fun B ↦ by
    have h_eq : (fun ω ↦ relDiff (S_B B ω) (S_R B ω)) =ᵐ[P B]
        fun ω ↦ (S_B B ω)⁻¹ * (S_R B ω - S_B B ω) := by
      filter_upwards [hLB B] with ω hω
      rw [relDiff_def]
      ring
    refine MemLp.ae_eq h_eq.symm ?_
    have hinv : MemLp (fun ω ↦ (S_B B ω)⁻¹) ⊤ (P B) :=
      memLp_top_of_bound ((hB2 B).aestronglyMeasurable.aemeasurable.inv.aestronglyMeasurable)
        δ⁻¹ <| by
          filter_upwards [hLB B] with ω hω
          rw [Real.norm_eq_abs, abs_inv]
          exact inv_anti₀ hδ hω
    exact hinv.mul ((hR2 B).sub (hB2 B))
  have hT2_int : ∀ B, Integrable (fun ω ↦ taylor2RelDiff (P B)[S_B B] (P B)[S_R B]
      (S_B B ω) (S_R B ω)) (P B) := fun B ↦ by
    simp_rw [taylor2RelDiff_def, taylor1RelDiff_def]
    have h2 : Integrable (fun ω ↦ S_B B ω - (P B)[S_B B]) (P B) :=
      (hB2 B).integrable one_le_two |>.sub (integrable_const _)
    have h3 : Integrable (fun ω ↦ S_R B ω - (P B)[S_R B]) (P B) :=
      (hR2 B).integrable one_le_two |>.sub (integrable_const _)
    have h4 : Integrable (fun ω ↦ (S_B B ω - (P B)[S_B B]) ^ 2) (P B) :=
      (hBc2 B).integrable_sq
    have h5 : Integrable (fun ω ↦ (S_B B ω - (P B)[S_B B]) * (S_R B ω - (P B)[S_R B])) (P B) :=
      (hBc2 B).integrable_mul (hRc2 B)
    exact ((((integrable_const _).sub (h2.const_mul _)).add (h3.const_mul _)).add
      (h4.const_mul _)).sub (by simpa only [mul_assoc] using h5.const_mul _)
  have h_diff_eq : (fun B ↦ (P B)[fun ω ↦ relDiff (S_B B ω) (S_R B ω)] -
        (P B)[fun ω ↦ taylor2RelDiff (P B)[S_B B] (P B)[S_R B] (S_B B ω) (S_R B ω)]) =
      fun B ↦ (P B)[fun ω ↦ relDiff (S_B B ω) (S_R B ω) -
        taylor2RelDiff (P B)[S_B B] (P B)[S_R B] (S_B B ω) (S_R B ω)] := by
    ext B
    exact (integral_sub ((hg_mem B).integrable one_le_two) (hT2_int B)).symm
  rw [h_diff_eq]
  have h_bound : ∀ᶠ B in atTop,
      ‖(P B)[fun ω ↦ relDiff (S_B B ω) (S_R B ω) -
          taylor2RelDiff (P B)[S_B B] (P B)[S_R B] (S_B B ω) (S_R B ω)]‖ ≤
        (δ⁻¹ / |S_inf| ^ 3 * 8) *
          ((|S_inf| * 2) * (√((P B)[fun ω ↦ (S_B B ω - (P B)[S_B B]) ^ 4]) *
              √(Var[S_R B; P B])) +
            (|S_inf| * 2) * (√((P B)[fun ω ↦ (S_B B ω - (P B)[S_B B]) ^ 4]) *
              √(Var[S_B B; P B]))) := by
    have hS_pos : 0 < |S_inf| := abs_pos.mpr hS
    have hμB_lb : ∀ᶠ B in atTop, |S_inf| / 2 ≤ |(P B)[S_B B]| := by
      have hdist : ∀ᶠ B in atTop, |(P B)[S_B B] - S_inf| < |S_inf| / 2 :=
        (tendsto_iff_norm_sub_tendsto_zero.mp hμB).eventually (gt_mem_nhds (by positivity))
      filter_upwards [hdist] with B hB
      have htri : |S_inf| - |(P B)[S_B B]| ≤ |(P B)[S_B B] - S_inf| := by
        rw [abs_sub_comm]
        exact abs_sub_abs_le_abs_sub _ _
      linarith
    have hμB_ub : ∀ᶠ B in atTop, |(P B)[S_B B]| ≤ |S_inf| * 2 := by
      have hdist : ∀ᶠ B in atTop, |(P B)[S_B B] - S_inf| < |S_inf| :=
        (tendsto_iff_norm_sub_tendsto_zero.mp hμB).eventually (gt_mem_nhds hS_pos)
      filter_upwards [hdist] with B hB
      have htri : |(P B)[S_B B]| - |S_inf| ≤ |(P B)[S_B B] - S_inf| :=
        abs_sub_abs_le_abs_sub _ _
      linarith
    have hμR_ub : ∀ᶠ B in atTop, |(P B)[S_R B]| ≤ |S_inf| * 2 := by
      have hdist : ∀ᶠ B in atTop, |(P B)[S_R B] - S_inf| < |S_inf| :=
        (tendsto_iff_norm_sub_tendsto_zero.mp hμR).eventually (gt_mem_nhds hS_pos)
      filter_upwards [hdist] with B hB
      have htri : |(P B)[S_R B]| - |S_inf| ≤ |(P B)[S_R B] - S_inf| :=
        abs_sub_abs_le_abs_sub _ _
      linarith
    filter_upwards [hμB.eventually_ne hS, hμB_lb, hμB_ub, hμR_ub] with B hμB_ne hlb hB_ub hR_ub
    set μB := (P B)[S_B B]
    set μR := (P B)[S_R B]
    have h_ae : (fun ω ↦ relDiff (S_B B ω) (S_R B ω) -
          taylor2RelDiff μB μR (S_B B ω) (S_R B ω)) =ᵐ[P B]
        fun ω ↦ (S_B B ω)⁻¹ * μB⁻¹ ^ 3 *
          (μB * ((S_B B ω - μB) ^ 2 * (S_R B ω - μR)) -
            μR * ((S_B B ω - μB) ^ 2 * (S_B B ω - μB))) := by
      filter_upwards [hLB B] with ω hω
      have hS_ne : S_B B ω ≠ 0 := abs_pos.mp (lt_of_lt_of_le hδ hω)
      rw [relDiff_sub_taylor2RelDiff hμB_ne hS_ne]
      ring
    have h_int1 : Integrable (fun ω ↦ (S_B B ω - μB) ^ 2 * |S_R B ω - μR|) (P B) :=
      (hBcSq2 B).integrable_mul (hRc2 B).abs
    have h_int2 : Integrable (fun ω ↦ (S_B B ω - μB) ^ 2 * |S_B B ω - μB|) (P B) :=
      (hBcSq2 B).integrable_mul (hBc2 B).abs
    have h_maj : Integrable (fun ω ↦ (δ⁻¹ / |μB| ^ 3) *
        (|μB| * ((S_B B ω - μB) ^ 2 * |S_R B ω - μR|) +
          |μR| * ((S_B B ω - μB) ^ 2 * |S_B B ω - μB|))) (P B) :=
      ((h_int1.const_mul _).add (h_int2.const_mul _)).const_mul _
    have hs1 : |(P B)[fun ω ↦ relDiff (S_B B ω) (S_R B ω) -
          taylor2RelDiff μB μR (S_B B ω) (S_R B ω)]| ≤
        (P B)[fun ω ↦ |(S_B B ω)⁻¹ * μB⁻¹ ^ 3 *
            (μB * ((S_B B ω - μB) ^ 2 * (S_R B ω - μR)) -
              μR * ((S_B B ω - μB) ^ 2 * (S_B B ω - μB)))|] := by
      rw [integral_congr_ae h_ae]
      exact abs_integral_le_integral_abs
    have hs2 : (P B)[fun ω ↦ |(S_B B ω)⁻¹ * μB⁻¹ ^ 3 *
            (μB * ((S_B B ω - μB) ^ 2 * (S_R B ω - μR)) -
              μR * ((S_B B ω - μB) ^ 2 * (S_B B ω - μB)))|] ≤
        (δ⁻¹ / |μB| ^ 3) *
          (|μB| * (P B)[fun ω ↦ (S_B B ω - μB) ^ 2 * |S_R B ω - μR|] +
            |μR| * (P B)[fun ω ↦ (S_B B ω - μB) ^ 2 * |S_B B ω - μB|]) := by
      have hm := integral_mono_ae
        (((hg_mem B).integrable one_le_two).sub (hT2_int B) |>.congr h_ae).abs h_maj
        (by
          filter_upwards [hLB B] with ω hω
          have hS_inv : |S_B B ω|⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ hω
          rw [abs_mul, abs_mul, abs_pow, abs_inv, abs_inv]
          have htri : |μB * ((S_B B ω - μB) ^ 2 * (S_R B ω - μR)) -
              μR * ((S_B B ω - μB) ^ 2 * (S_B B ω - μB))| ≤
              |μB| * ((S_B B ω - μB) ^ 2 * |S_R B ω - μR|) +
              |μR| * ((S_B B ω - μB) ^ 2 * |S_B B ω - μB|) := by
            calc
              |μB * ((S_B B ω - μB) ^ 2 * (S_R B ω - μR)) -
                  μR * ((S_B B ω - μB) ^ 2 * (S_B B ω - μB))|
                ≤ |μB * ((S_B B ω - μB) ^ 2 * (S_R B ω - μR))| +
                  |μR * ((S_B B ω - μB) ^ 2 * (S_B B ω - μB))| := abs_sub _ _
              _ = |μB| * ((S_B B ω - μB) ^ 2 * |S_R B ω - μR|) +
                  |μR| * ((S_B B ω - μB) ^ 2 * |S_B B ω - μB|) := by
                simp only [abs_mul, abs_sq]
          calc
            |S_B B ω|⁻¹ * |μB|⁻¹ ^ 3 *
                |μB * ((S_B B ω - μB) ^ 2 * (S_R B ω - μR)) -
                  μR * ((S_B B ω - μB) ^ 2 * (S_B B ω - μB))|
              ≤ δ⁻¹ * |μB|⁻¹ ^ 3 *
                (|μB| * ((S_B B ω - μB) ^ 2 * |S_R B ω - μR|) +
                  |μR| * ((S_B B ω - μB) ^ 2 * |S_B B ω - μB|)) := by
                gcongr
            _ = (δ⁻¹ / |μB| ^ 3) *
                (|μB| * ((S_B B ω - μB) ^ 2 * |S_R B ω - μR|) +
                  |μR| * ((S_B B ω - μB) ^ 2 * |S_B B ω - μB|)) := by
                ring)
      rw [integral_const_mul, integral_add (h_int1.const_mul _) (h_int2.const_mul _),
        integral_const_mul, integral_const_mul] at hm
      exact hm
    have hcs1 : (P B)[fun ω ↦ (S_B B ω - μB) ^ 2 * |S_R B ω - μR|] ≤
        √((P B)[fun ω ↦ (S_B B ω - μB) ^ 4]) * √(Var[S_R B; P B]) := by
      have hRc_abs : MemLp (fun ω ↦ |S_R B ω - μR|) 2 (P B) := (hRc2 B).abs
      have h := abs_integral_mul_le_sqrt_mul_sqrt (P B) (hBcSq2 B) hRc_abs
      have hnn : 0 ≤ (P B)[fun ω ↦ (S_B B ω - μB) ^ 2 * |S_R B ω - μR|] :=
        integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (abs_nonneg _)
      rw [abs_of_nonneg hnn] at h
      rw [variance_eq_integral (hR2 B).aemeasurable]
      simpa only [← pow_mul, sq_abs] using h
    have hcs2 : (P B)[fun ω ↦ (S_B B ω - μB) ^ 2 * |S_B B ω - μB|] ≤
        √((P B)[fun ω ↦ (S_B B ω - μB) ^ 4]) * √(Var[S_B B; P B]) := by
      have hBc_abs : MemLp (fun ω ↦ |S_B B ω - μB|) 2 (P B) := (hBc2 B).abs
      have h := abs_integral_mul_le_sqrt_mul_sqrt (P B) (hBcSq2 B) hBc_abs
      have hnn : 0 ≤ (P B)[fun ω ↦ (S_B B ω - μB) ^ 2 * |S_B B ω - μB|] :=
        integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (abs_nonneg _)
      rw [abs_of_nonneg hnn] at h
      rw [variance_eq_integral (hB2 B).aemeasurable]
      simpa only [← pow_mul, sq_abs] using h
    have hs3 : (δ⁻¹ / |μB| ^ 3) *
          (|μB| * (P B)[fun ω ↦ (S_B B ω - μB) ^ 2 * |S_R B ω - μR|] +
            |μR| * (P B)[fun ω ↦ (S_B B ω - μB) ^ 2 * |S_B B ω - μB|]) ≤
        (δ⁻¹ / |μB| ^ 3) *
          (|μB| * (√((P B)[fun ω ↦ (S_B B ω - μB) ^ 4]) * √(Var[S_R B; P B])) +
            |μR| * (√((P B)[fun ω ↦ (S_B B ω - μB) ^ 4]) * √(Var[S_B B; P B]))) := by
      gcongr
    have hcube : (|S_inf| / 2) ^ 3 ≤ |μB| ^ 3 := pow_le_pow_left₀ (by positivity) hlb 3
    have hinv_cube : δ⁻¹ / |μB| ^ 3 ≤ δ⁻¹ / |S_inf| ^ 3 * 8 := by
      have h1 : δ⁻¹ / |μB| ^ 3 ≤ δ⁻¹ / (|S_inf| / 2) ^ 3 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hcube
      have h2 : δ⁻¹ / (|S_inf| / 2) ^ 3 = δ⁻¹ / |S_inf| ^ 3 * 8 := by ring
      linarith
    have hs4 : (δ⁻¹ / |μB| ^ 3) *
          (|μB| * (√((P B)[fun ω ↦ (S_B B ω - μB) ^ 4]) * √(Var[S_R B; P B])) +
            |μR| * (√((P B)[fun ω ↦ (S_B B ω - μB) ^ 4]) * √(Var[S_B B; P B]))) ≤
        (δ⁻¹ / |S_inf| ^ 3 * 8) *
          ((|S_inf| * 2) * (√((P B)[fun ω ↦ (S_B B ω - μB) ^ 4]) * √(Var[S_R B; P B])) +
            (|S_inf| * 2) * (√((P B)[fun ω ↦ (S_B B ω - μB) ^ 4]) * √(Var[S_B B; P B]))) := by
      gcongr
    rw [Real.norm_eq_abs]
    exact hs1.trans (hs2.trans (hs3.trans hs4))
  have hoR : (fun B ↦ √((P B)[fun ω ↦ (S_B B ω - (P B)[S_B B]) ^ 4]) * √(Var[S_R B; P B])) =o[atTop]
      (fun B : ℕ ↦ (B : ℝ)⁻¹) := by
    have h := sqrt_mul_sqrt_isLittleO_inv (fun _ ↦ variance_nonneg _ _)
      (fun _ ↦ integral_nonneg fun _ ↦ by positivity) hVarR hm4B
    simpa only [mul_comm] using h
  have hoB : (fun B ↦ √((P B)[fun ω ↦ (S_B B ω - (P B)[S_B B]) ^ 4]) * √(Var[S_B B; P B])) =o[atTop]
      (fun B : ℕ ↦ (B : ℝ)⁻¹) := by
    have h := sqrt_mul_sqrt_isLittleO_inv (fun _ ↦ variance_nonneg _ _)
      (fun _ ↦ integral_nonneg fun _ ↦ by positivity) hVarB hm4B
    simpa only [mul_comm] using h
  have ho_rhs : (fun B ↦ (δ⁻¹ / |S_inf| ^ 3 * 8) *
        ((|S_inf| * 2) * (√((P B)[fun ω ↦ (S_B B ω - (P B)[S_B B]) ^ 4]) * √(Var[S_R B; P B])) +
          (|S_inf| * 2) * (√((P B)[fun ω ↦ (S_B B ω - (P B)[S_B B]) ^ 4]) *
            √(Var[S_B B; P B])))) =o[atTop]
      (fun B : ℕ ↦ (B : ℝ)⁻¹) :=
    ((hoR.const_mul_left _).add (hoB.const_mul_left _)).const_mul_left _
  exact IsBigO.trans_isLittleO (isBigO_iff.mpr ⟨1, by
    filter_upwards [h_bound] with B hB
    rw [one_mul]
    exact hB.trans (le_abs_self _)⟩) ho_rhs

/-- Rigorous `o(B⁻¹)` asymptotic bound for the first-order delta-method variance approximation:
when `|S_B|` is bounded away from `0` a.e., `𝔼[S_B] → S_∞ ≠ 0`, `𝔼[S_R] → S_∞`, variances are
`O(B⁻¹)`, and fourth central moments decay as `o(B⁻¹)`, we have
`Var[(S_R - S_B) / S_B] - Var[T_1(S_B, S_R)] = o(B⁻¹)`. -/
theorem isLittleO_variance_relDiff_sub_taylor1
    {Ω : ℕ → Type*} [∀ B, MeasurableSpace (Ω B)] (P : (B : ℕ) → Measure (Ω B))
    [∀ B, IsProbabilityMeasure (P B)] (S_B S_R : (B : ℕ) → Ω B → ℝ)
    {S_inf δ : ℝ} (hS : S_inf ≠ 0) (hδ : 0 < δ)
    (hLB : ∀ B, ∀ᵐ ω ∂(P B), δ ≤ |S_B B ω|)
    (hB4 : ∀ B, MemLp (S_B B) 4 (P B)) (hR4 : ∀ B, MemLp (S_R B) 4 (P B))
    (hμB : Tendsto (fun B ↦ (P B)[S_B B]) atTop (nhds S_inf))
    (hμR : Tendsto (fun B ↦ (P B)[S_R B]) atTop (nhds S_inf))
    (hVarB : (fun B ↦ Var[S_B B; P B]) =O[atTop] (fun B : ℕ ↦ (B : ℝ)⁻¹))
    (hVarR : (fun B ↦ Var[S_R B; P B]) =O[atTop] (fun B : ℕ ↦ (B : ℝ)⁻¹))
    (hm4B : (fun B ↦ (P B)[fun ω ↦ (S_B B ω - (P B)[S_B B]) ^ 4]) =o[atTop]
      (fun B : ℕ ↦ (B : ℝ)⁻¹))
    (hm4R : (fun B ↦ (P B)[fun ω ↦ (S_R B ω - (P B)[S_R B]) ^ 4]) =o[atTop]
      (fun B : ℕ ↦ (B : ℝ)⁻¹)) :
    (fun B ↦ Var[fun ω ↦ relDiff (S_B B ω) (S_R B ω); P B] -
        Var[fun ω ↦ taylor1RelDiff (P B)[S_B B] (P B)[S_R B] (S_B B ω) (S_R B ω); P B]) =o[atTop]
      (fun B : ℕ ↦ (B : ℝ)⁻¹) := by
  have hB2 : ∀ B, MemLp (S_B B) 2 (P B) := fun B ↦ (hB4 B).mono_exponent (by norm_num)
  have hR2 : ∀ B, MemLp (S_R B) 2 (P B) := fun B ↦ (hR4 B).mono_exponent (by norm_num)
  have hBc2 : ∀ B, MemLp (fun ω ↦ S_B B ω - (P B)[S_B B]) 2 (P B) := fun B ↦
    (hB2 B).sub (memLp_const _)
  have hRc2 : ∀ B, MemLp (fun ω ↦ S_R B ω - (P B)[S_R B]) 2 (P B) := fun B ↦
    (hR2 B).sub (memLp_const _)
  have hBcSq2 : ∀ B, MemLp (fun ω ↦ (S_B B ω - (P B)[S_B B]) ^ 2) 2 (P B) := fun B ↦
    memLp_sq_of_memLp_four ((hB4 B).sub (memLp_const _))
  have hRcSq2 : ∀ B, MemLp (fun ω ↦ (S_R B ω - (P B)[S_R B]) ^ 2) 2 (P B) := fun B ↦
    memLp_sq_of_memLp_four ((hR4 B).sub (memLp_const _))
  let G : (B : ℕ) → Ω B → ℝ := fun B ω ↦ relDiff (S_B B ω) (S_R B ω)
  let T1 : (B : ℕ) → Ω B → ℝ := fun B ω ↦
    taylor1RelDiff (P B)[S_B B] (P B)[S_R B] (S_B B ω) (S_R B ω)
  let R1 : (B : ℕ) → Ω B → ℝ := fun B ω ↦ G B ω - T1 B ω
  have hG2 : ∀ B, MemLp (G B) 2 (P B) := fun B ↦ by
    have h_eq : G B =ᵐ[P B] fun ω ↦ (S_B B ω)⁻¹ * (S_R B ω - S_B B ω) := by
      filter_upwards [hLB B] with ω hω
      simp only [G, relDiff_def]
      ring
    refine MemLp.ae_eq h_eq.symm ?_
    have hinv : MemLp (fun ω ↦ (S_B B ω)⁻¹) ⊤ (P B) :=
      memLp_top_of_bound ((hB2 B).aestronglyMeasurable.aemeasurable.inv.aestronglyMeasurable)
        δ⁻¹ <| by
          filter_upwards [hLB B] with ω hω
          rw [Real.norm_eq_abs, abs_inv]
          exact inv_anti₀ hδ hω
    exact hinv.mul ((hR2 B).sub (hB2 B))
  have hT12 : ∀ B, MemLp (T1 B) 2 (P B) := fun B ↦ by
    simp only [T1, taylor1RelDiff_def]
    exact (((memLp_const _).sub ((hBc2 B).const_mul _)).add ((hRc2 B).const_mul _))
  have hR12 : ∀ B, MemLp (R1 B) 2 (P B) := fun B ↦ (hG2 B).sub (hT12 B)
  have h_cross_m4 :
      (fun B ↦ (P B)[fun ω ↦ (S_B B ω - (P B)[S_B B]) ^ 2 * (S_R B ω - (P B)[S_R B]) ^ 2]) =o[atTop]
        (fun B : ℕ ↦ (B : ℝ)⁻¹) := by
    have hle : ∀ B,
        |(P B)[fun ω ↦ (S_B B ω - (P B)[S_B B]) ^ 2 * (S_R B ω - (P B)[S_R B]) ^ 2]| ≤
          √((P B)[fun ω ↦ (S_B B ω - (P B)[S_B B]) ^ 4]) *
            √((P B)[fun ω ↦ (S_R B ω - (P B)[S_R B]) ^ 4]) := fun B ↦ by
      have h1 := abs_integral_mul_le_sqrt_mul_sqrt (P B) (hBcSq2 B) (hRcSq2 B)
      simpa only [← pow_mul] using h1
    have hprod := sqrt_mul_sqrt_isLittleO_inv
      (fun _ ↦ integral_nonneg fun _ ↦ by positivity)
      (fun _ ↦ integral_nonneg fun _ ↦ by positivity) hm4B.isBigO hm4R
    refine IsBigO.trans_isLittleO (isBigO_iff.mpr ⟨1, ?_⟩) hprod
    filter_upwards with B
    rw [one_mul, Real.norm_eq_abs,
      Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    exact hle B
  have hS_pos : 0 < |S_inf| := abs_pos.mpr hS
  have hμB_lb : ∀ᶠ B in atTop, |S_inf| / 2 ≤ |(P B)[S_B B]| := by
    have hdist : ∀ᶠ B in atTop, |(P B)[S_B B] - S_inf| < |S_inf| / 2 :=
      (tendsto_iff_norm_sub_tendsto_zero.mp hμB).eventually (gt_mem_nhds (by positivity))
    filter_upwards [hdist] with B hB
    have htri : |S_inf| - |(P B)[S_B B]| ≤ |(P B)[S_B B] - S_inf| := by
      rw [abs_sub_comm]
      exact abs_sub_abs_le_abs_sub _ _
    linarith
  have hμB_ub : ∀ᶠ B in atTop, |(P B)[S_B B]| ≤ |S_inf| * 2 := by
    have hdist : ∀ᶠ B in atTop, |(P B)[S_B B] - S_inf| < |S_inf| :=
      (tendsto_iff_norm_sub_tendsto_zero.mp hμB).eventually (gt_mem_nhds hS_pos)
    filter_upwards [hdist] with B hB
    have htri : |(P B)[S_B B]| - |S_inf| ≤ |(P B)[S_B B] - S_inf| := abs_sub_abs_le_abs_sub _ _
    linarith
  have hμR_ub : ∀ᶠ B in atTop, |(P B)[S_R B]| ≤ |S_inf| * 2 := by
    have hdist : ∀ᶠ B in atTop, |(P B)[S_R B] - S_inf| < |S_inf| :=
      (tendsto_iff_norm_sub_tendsto_zero.mp hμR).eventually (gt_mem_nhds hS_pos)
    filter_upwards [hdist] with B hB
    have htri : |(P B)[S_R B]| - |S_inf| ≤ |(P B)[S_R B] - S_inf| := abs_sub_abs_le_abs_sub _ _
    linarith
  have h_varR1 : (fun B ↦ Var[R1 B; P B]) =o[atTop] (fun B : ℕ ↦ (B : ℝ)⁻¹) := by
    have h_ev : ∀ᶠ B in atTop,
        ‖Var[R1 B; P B]‖ ≤ (δ⁻¹ / (|S_inf| / 2) ^ 2) ^ 2 *
          (2 * (|S_inf| * 2) ^ 2 * (P B)[fun ω ↦ (S_B B ω - (P B)[S_B B]) ^ 4] +
            2 * (|S_inf| * 2) ^ 2 *
              (P B)[fun ω ↦ (S_B B ω - (P B)[S_B B]) ^ 2 * (S_R B ω - (P B)[S_R B]) ^ 2]) := by
      filter_upwards [hμB.eventually_ne hS, hμB_lb, hμB_ub, hμR_ub] with B hμB_ne hlb hB_ub hR_ub
      set μB := (P B)[S_B B]
      set μR := (P B)[S_R B]
      have h_ae : (fun ω ↦ R1 B ω ^ 2) =ᵐ[P B]
          fun ω ↦ ((S_B B ω)⁻¹ * μB⁻¹ ^ 2) ^ 2 *
            (μR * (S_B B ω - μB) ^ 2 - μB * ((S_B B ω - μB) * (S_R B ω - μR))) ^ 2 := by
        filter_upwards [hLB B] with ω hω
        have hS_ne : S_B B ω ≠ 0 := abs_pos.mp (lt_of_lt_of_le hδ hω)
        simp only [R1, G, T1]
        rw [relDiff_sub_taylor1RelDiff hμB_ne hS_ne]
        ring
      have h_int_maj : Integrable (fun ω ↦ (δ⁻¹ / (|S_inf| / 2) ^ 2) ^ 2 *
          (2 * (|S_inf| * 2) ^ 2 * (S_B B ω - μB) ^ 4 +
            2 * (|S_inf| * 2) ^ 2 * ((S_B B ω - μB) ^ 2 * (S_R B ω - μR) ^ 2))) (P B) := by
        have h4 : Integrable (fun ω ↦ (S_B B ω - μB) ^ 4) (P B) := by
          simpa only [← pow_mul] using (hBcSq2 B).integrable_sq
        have h22 : Integrable (fun ω ↦ (S_B B ω - μB) ^ 2 * (S_R B ω - μR) ^ 2) (P B) :=
          (hBcSq2 B).integrable_mul (hRcSq2 B)
        exact ((h4.const_mul _).add (h22.const_mul _)).const_mul _
      rw [Real.norm_of_nonneg (variance_nonneg _ _)]
      have hint_eq : (P B)[fun ω ↦ R1 B ω ^ 2] =
          (P B)[fun ω ↦ ((S_B B ω)⁻¹ * μB⁻¹ ^ 2) ^ 2 *
            (μR * (S_B B ω - μB) ^ 2 - μB * ((S_B B ω - μB) * (S_R B ω - μR))) ^ 2] :=
        integral_congr_ae h_ae
      calc
        Var[R1 B; P B] ≤ (P B)[fun ω ↦ R1 B ω ^ 2] :=
          variance_le_expectation_sq (hR12 B).aestronglyMeasurable
        _ = (P B)[fun ω ↦ ((S_B B ω)⁻¹ * μB⁻¹ ^ 2) ^ 2 *
              (μR * (S_B B ω - μB) ^ 2 - μB * ((S_B B ω - μB) * (S_R B ω - μR))) ^ 2] :=
            hint_eq
        _ ≤ (P B)[fun ω ↦ (δ⁻¹ / (|S_inf| / 2) ^ 2) ^ 2 *
              (2 * (|S_inf| * 2) ^ 2 * (S_B B ω - μB) ^ 4 +
                2 * (|S_inf| * 2) ^ 2 * ((S_B B ω - μB) ^ 2 * (S_R B ω - μR) ^ 2))] := by
            refine integral_mono_ae ((hR12 B).integrable_sq.congr h_ae) h_int_maj ?_
            filter_upwards [hLB B] with ω hω
            have hinv1 : ((S_B B ω)⁻¹ * μB⁻¹ ^ 2) ^ 2 ≤ (δ⁻¹ / (|S_inf| / 2) ^ 2) ^ 2 := by
              have hS_inv : |(S_B B ω)⁻¹| ≤ δ⁻¹ := by
                rw [abs_inv]
                exact inv_anti₀ hδ hω
              have hμ_inv : |μB⁻¹ ^ 2| ≤ ((|S_inf| / 2) ^ 2)⁻¹ := by
                rw [abs_pow, abs_inv, inv_pow]
                exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hlb 2)
              have hmul : |(S_B B ω)⁻¹ * μB⁻¹ ^ 2| ≤ δ⁻¹ / (|S_inf| / 2) ^ 2 := by
                rw [abs_mul, div_eq_mul_inv]
                exact mul_le_mul hS_inv hμ_inv (abs_nonneg _) (by positivity)
              have hsq := pow_le_pow_left₀ (abs_nonneg _) hmul 2
              simpa only [sq_abs] using hsq
            have hsub_sq_bound :
                (μR * (S_B B ω - μB) ^ 2 - μB * ((S_B B ω - μB) * (S_R B ω - μR))) ^ 2 ≤
                  2 * (|S_inf| * 2) ^ 2 * (S_B B ω - μB) ^ 4 +
                    2 * (|S_inf| * 2) ^ 2 * ((S_B B ω - μB) ^ 2 * (S_R B ω - μR) ^ 2) := by
              set a := μR * (S_B B ω - μB) ^ 2
              set b := μB * ((S_B B ω - μB) * (S_R B ω - μR))
              have h2ab : (a - b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a + b)]
              have ha2 : a ^ 2 ≤ (|S_inf| * 2) ^ 2 * (S_B B ω - μB) ^ 4 := by
                have hμR_sq : μR ^ 2 ≤ (|S_inf| * 2) ^ 2 := by
                  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hR_ub 2
                calc
                  a ^ 2 = μR ^ 2 * (S_B B ω - μB) ^ 4 := by simp only [a]; ring
                  _ ≤ (|S_inf| * 2) ^ 2 * (S_B B ω - μB) ^ 4 := by gcongr
              have hb2 : b ^ 2 ≤ (|S_inf| * 2) ^ 2 * ((S_B B ω - μB) ^ 2 * (S_R B ω - μR) ^ 2) := by
                have hμB_sq : μB ^ 2 ≤ (|S_inf| * 2) ^ 2 := by
                  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hB_ub 2
                calc
                  b ^ 2 = μB ^ 2 * ((S_B B ω - μB) ^ 2 * (S_R B ω - μR) ^ 2) := by
                    simp only [b]; ring
                  _ ≤ (|S_inf| * 2) ^ 2 * ((S_B B ω - μB) ^ 2 * (S_R B ω - μR) ^ 2) := by gcongr
              linarith
            exact mul_le_mul hinv1 hsub_sq_bound (sq_nonneg _) (by positivity)
        _ = (δ⁻¹ / (|S_inf| / 2) ^ 2) ^ 2 *
              (2 * (|S_inf| * 2) ^ 2 * (P B)[fun ω ↦ (S_B B ω - μB) ^ 4] +
                2 * (|S_inf| * 2) ^ 2 *
                  (P B)[fun ω ↦ (S_B B ω - μB) ^ 2 * (S_R B ω - μR) ^ 2]) := by
            have h4 : Integrable (fun ω ↦ (S_B B ω - μB) ^ 4) (P B) := by
              simpa only [← pow_mul] using (hBcSq2 B).integrable_sq
            have h22 : Integrable (fun ω ↦ (S_B B ω - μB) ^ 2 * (S_R B ω - μR) ^ 2) (P B) :=
              (hBcSq2 B).integrable_mul (hRcSq2 B)
            rw [integral_const_mul, integral_add (h4.const_mul _) (h22.const_mul _),
              integral_const_mul, integral_const_mul]
    have ho_maj : (fun B ↦ (δ⁻¹ / (|S_inf| / 2) ^ 2) ^ 2 *
          (2 * (|S_inf| * 2) ^ 2 * (P B)[fun ω ↦ (S_B B ω - (P B)[S_B B]) ^ 4] +
            2 * (|S_inf| * 2) ^ 2 *
              (P B)[fun ω ↦ (S_B B ω - (P B)[S_B B]) ^ 2 * (S_R B ω - (P B)[S_R B]) ^ 2])) =o[atTop]
        (fun B : ℕ ↦ (B : ℝ)⁻¹) :=
      ((hm4B.const_mul_left _).add (h_cross_m4.const_mul_left _)).const_mul_left _
    exact IsBigO.trans_isLittleO (isBigO_iff.mpr ⟨1, by
      filter_upwards [h_ev] with B hB
      rw [one_mul]
      exact hB.trans (le_abs_self _)⟩) ho_maj
  have h_varT1_O : (fun B ↦ Var[T1 B; P B]) =O[atTop] (fun B : ℕ ↦ (B : ℝ)⁻¹) := by
    have h_ev : ∀ᶠ B in atTop,
        ‖Var[T1 B; P B]‖ ≤
          ((|S_inf| * 2) ^ 2 / (|S_inf| / 2) ^ 4) * Var[S_B B; P B] +
            (1 / (|S_inf| / 2) ^ 2) * Var[S_R B; P B] +
            2 * ((|S_inf| * 2) / (|S_inf| / 2) ^ 3) * (√Var[S_B B; P B] * √Var[S_R B; P B]) := by
      filter_upwards [hμB_lb, hμB_ub, hμR_ub] with B hlb hB_ub hR_ub
      set μB := (P B)[S_B B]
      set μR := (P B)[S_R B]
      rw [Real.norm_of_nonneg (variance_nonneg _ _)]
      have hT1_eq := variance_taylor1RelDiff (P B) (hB2 B) (hR2 B)
      change Var[T1 B; P B] = _ at hT1_eq
      have hcov : |cov[S_B B, S_R B; P B]| ≤ √Var[S_B B; P B] * √Var[S_R B; P B] :=
        abs_covariance_le_sqrt_mul_sqrt (P B) (hB2 B) (hR2 B)
      have hc1 : μR ^ 2 / μB ^ 4 ≤ (|S_inf| * 2) ^ 2 / (|S_inf| / 2) ^ 4 := by
        have h1 : μR ^ 2 ≤ (|S_inf| * 2) ^ 2 := by
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hR_ub 2
        have hsq : (|S_inf| / 2) ^ 2 ≤ μB ^ 2 := by
          simpa only [sq_abs] using pow_le_pow_left₀ (by positivity) hlb 2
        have h2 : (|S_inf| / 2) ^ 4 ≤ μB ^ 4 := by
          simpa only [← pow_mul] using pow_le_pow_left₀ (by positivity) hsq 2
        exact div_le_div₀ (by positivity) h1 (by positivity) h2
      have hc2 : 1 / μB ^ 2 ≤ 1 / (|S_inf| / 2) ^ 2 := by
        have h2 : (|S_inf| / 2) ^ 2 ≤ μB ^ 2 := by
          simpa only [sq_abs] using pow_le_pow_left₀ (by positivity) hlb 2
        exact div_le_div₀ zero_le_one le_rfl (by positivity) h2
      have hc3 : |μR / μB ^ 3| ≤ (|S_inf| * 2) / (|S_inf| / 2) ^ 3 := by
        rw [abs_div, abs_pow]
        have h2 : (|S_inf| / 2) ^ 3 ≤ |μB| ^ 3 := pow_le_pow_left₀ (by positivity) hlb 3
        exact div_le_div₀ (by positivity) hR_ub (by positivity) h2
      have hterm3 : -(2 * (μR / μB ^ 3) * cov[S_B B, S_R B; P B]) ≤
          2 * ((|S_inf| * 2) / (|S_inf| / 2) ^ 3) * (√Var[S_B B; P B] * √Var[S_R B; P B]) := by
        calc
          -(2 * (μR / μB ^ 3) * cov[S_B B, S_R B; P B])
            ≤ |2 * (μR / μB ^ 3) * cov[S_B B, S_R B; P B]| := neg_le_abs _
          _ = 2 * |μR / μB ^ 3| * |cov[S_B B, S_R B; P B]| := by
              rw [abs_mul, abs_mul, abs_of_pos two_pos]
          _ ≤ 2 * ((|S_inf| * 2) / (|S_inf| / 2) ^ 3) *
                (√Var[S_B B; P B] * √Var[S_R B; P B]) := by
              gcongr
      have hterm1 : (μR ^ 2 / μB ^ 4) * Var[S_B B; P B] ≤
          ((|S_inf| * 2) ^ 2 / (|S_inf| / 2) ^ 4) * Var[S_B B; P B] :=
        mul_le_mul_of_nonneg_right hc1 (variance_nonneg _ _)
      have hterm2 : (1 / μB ^ 2) * Var[S_R B; P B] ≤
          (1 / (|S_inf| / 2) ^ 2) * Var[S_R B; P B] :=
        mul_le_mul_of_nonneg_right hc2 (variance_nonneg _ _)
      linarith
    have h_sqrt_O : (fun B ↦ √Var[S_B B; P B] * √Var[S_R B; P B]) =O[atTop]
        (fun B : ℕ ↦ (B : ℝ)⁻¹) := by
      obtain ⟨CB, hCB, hB_ev⟩ := hVarB.exists_pos
      obtain ⟨CR, hCR, hR_ev⟩ := hVarR.exists_pos
      rw [isBigOWith_iff] at hB_ev hR_ev
      refine isBigO_iff.mpr ⟨√CB * √CR, ?_⟩
      filter_upwards [hB_ev, hR_ev, eventually_ge_atTop 1] with B hB_b hR_b hB1
      have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hB1)
      rw [Real.norm_of_nonneg (variance_nonneg _ _),
        Real.norm_of_nonneg (by positivity)] at hB_b hR_b
      rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
        Real.norm_of_nonneg (by positivity)]
      calc
        √Var[S_B B; P B] * √Var[S_R B; P B]
          ≤ √(CB * (B : ℝ)⁻¹) * √(CR * (B : ℝ)⁻¹) := by gcongr
        _ = (√CB * √CR) * (√(B : ℝ)⁻¹ * √(B : ℝ)⁻¹) := by
            rw [Real.sqrt_mul hCB.le, Real.sqrt_mul hCR.le]
            ring
        _ = (√CB * √CR) * (B : ℝ)⁻¹ := by
            rw [Real.mul_self_sqrt (by positivity)]
    have hO_maj : (fun B ↦ ((|S_inf| * 2) ^ 2 / (|S_inf| / 2) ^ 4) * Var[S_B B; P B] +
          (1 / (|S_inf| / 2) ^ 2) * Var[S_R B; P B] +
          2 * ((|S_inf| * 2) / (|S_inf| / 2) ^ 3) * (√Var[S_B B; P B] * √Var[S_R B; P B])) =O[atTop]
        (fun B : ℕ ↦ (B : ℝ)⁻¹) :=
      ((hVarB.const_mul_left _).add (hVarR.const_mul_left _)).add (h_sqrt_O.const_mul_left _)
    exact IsBigO.trans (isBigO_iff.mpr ⟨1, by
      filter_upwards [h_ev] with B hB
      rw [one_mul]
      exact hB.trans (le_abs_self _)⟩) hO_maj
  have h_cov_o : (fun B ↦ cov[T1 B, R1 B; P B]) =o[atTop] (fun B : ℕ ↦ (B : ℝ)⁻¹) := by
    have hprod := sqrt_mul_sqrt_isLittleO_inv
      (fun _ ↦ variance_nonneg _ _) (fun _ ↦ variance_nonneg _ _) h_varT1_O h_varR1
    refine IsBigO.trans_isLittleO (isBigO_iff.mpr ⟨1, ?_⟩) hprod
    filter_upwards with B
    rw [one_mul, Real.norm_eq_abs,
      Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    exact abs_covariance_le_sqrt_mul_sqrt (P B) (hT12 B) (hR12 B)
  have h_eq : (fun B ↦ Var[G B; P B] - Var[T1 B; P B]) =
      fun B ↦ 2 * cov[T1 B, R1 B; P B] + Var[R1 B; P B] := by
    ext B
    have hG_eq : G B = fun ω ↦ T1 B ω + R1 B ω := by
      ext ω
      simp only [R1]
      ring
    rw [hG_eq, variance_fun_add (hT12 B) (hR12 B)]
    ring
  change (fun B ↦ Var[G B; P B] - Var[T1 B; P B]) =o[atTop] (fun B : ℕ ↦ (B : ℝ)⁻¹)
  rw [h_eq]
  exact (h_cov_o.const_mul_left 2).add h_varR1

end Papers.arxiv_2606_03549
