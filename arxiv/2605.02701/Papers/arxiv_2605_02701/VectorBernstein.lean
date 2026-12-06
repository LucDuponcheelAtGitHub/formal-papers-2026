module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Nobile, Philipp Grohs, "Robust and
   Fast Training via Per-Sample Clipping", arXiv:2605.02701, https://arxiv.org/abs/2605.02701.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.Concentration.VectorBernstein
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Vector Bernstein Concentration and Truncated Squared-Excess MGF Bounds

This module proves the Euclidean vector Bernstein concentration inequalities for empirical
averages of mutually independent zero-mean bounded random vectors, together with the sharp
Pinelis–Gross empirical-average excess tail bound and a layer-cake exponential moment bound for
truncated squared excess under sub-gamma / Bernstein tail decay:

1. **Kohler–Lucchi vector Bernstein inequality**: deduced across the full deviation range `ε > 0`
   from the Pinelis–Gross Hilbert-space vector Bernstein inequality via an explicit sum-of-squares
   dominance certificate, together with its logarithmic high-probability threshold corollary at
   confidence level `δ * exp (1 / 4)` for `δ ∈ (0, 1)`.
2. **Sharp Pinelis–Gross empirical-average tail & truncated squared-excess MGF bound**:
   empirical-average excess tail bound above `√v`, explicit sub-gamma threshold inversion
   `u = b₀ * L + √(2 * v * L)`, and layer-cake moment-generating-function bound for
   `min (U ω ^ 2) M` under Bernstein tail decay.

## Main declarations

- Kohler–Lucchi vector Bernstein concentration:
  `measureReal_norm_average_ge_le_exp_add_quarter`,
  `measureReal_norm_average_ge_log_bound_le`.
- Pinelis–Gross empirical-average excess tail and truncated squared-excess MGF bounds:
  `measureReal_norm_average_sub_sqrt_ge_le_bernstein`,
  `bernstein_tail_le_of_threshold`,
  `integral_exp_min_sq_le_of_bernstein_tail`.

## Source correspondence

- `neurips_2026.tex`:
  - `Lemma A.1` (lines 495–514):
    `measureReal_norm_average_ge_le_exp_add_quarter`,
    `measureReal_norm_average_ge_log_bound_le`.
  - Auxiliary concentration and exponential moment bounds for high-probability convergence:
    `measureReal_norm_average_sub_sqrt_ge_le_bernstein`,
    `bernstein_tail_le_of_threshold`,
    `integral_exp_min_sq_le_of_bernstein_tail`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Set Filter
open scoped ENNReal

namespace Papers.arxiv_2605_02701

/-! ### 1. Kohler–Lucchi vector Bernstein inequality on Euclidean space -/

section KohlerLucchiVectorBernstein

private lemma kohler_lucchi_exponent_ge_of_gt {s z nr c u : ℝ} (hs : 0 < s) (hnr : 0 < nr)
    (hc : 0 < c) (h_lt : s < z) (hu_eq : u = z - s) (hcu : c * u ≤ nr) :
    -(u ^ 2) / (2 * (s ^ 2 + c * u / 3)) ≤ -(z ^ 2) / (8 * s ^ 2 + nr) + 1 / 4 := by
  have hu_pos : 0 < u := by linarith
  have hd1 : 0 < 2 * (s ^ 2 + c * u / 3) := by positivity
  have hd2 : 0 < 6 * s ^ 2 + 2 * nr := by positivity
  have hd3 : 0 < 8 * s ^ 2 + nr := by positivity
  have h_step1 : -(u ^ 2) / (2 * (s ^ 2 + c * u / 3)) ≤ -3 * u ^ 2 / (6 * s ^ 2 + 2 * nr) := by
    have h_denom : 2 * (s ^ 2 + c * u / 3) ≤ (6 * s ^ 2 + 2 * nr) / 3 := by linarith
    have h_div : u ^ 2 / ((6 * s ^ 2 + 2 * nr) / 3) ≤ u ^ 2 / (2 * (s ^ 2 + c * u / 3)) :=
      div_le_div_of_nonneg_left (sq_nonneg u) hd1 h_denom
    have h_eq : -(u ^ 2 / ((6 * s ^ 2 + 2 * nr) / 3)) = -3 * u ^ 2 / (6 * s ^ 2 + 2 * nr) := by
      field_simp
    rw [neg_div]
    linarith
  have h_sos : 0 ≤ 12 * (8 * s ^ 2 + nr) * (z - s) ^ 2 +
      (6 * s ^ 2 + 2 * nr) * (8 * s ^ 2 + nr) - 4 * (6 * s ^ 2 + 2 * nr) * z ^ 2 := by
    have h_id : 12 * (8 * s ^ 2 + nr) * (z - s) ^ 2 +
        (6 * s ^ 2 + 2 * nr) * (8 * s ^ 2 + nr) - 4 * (6 * s ^ 2 + 2 * nr) * z ^ 2 =
        8 * s ^ 2 * (3 * z - 4 * s) ^ 2 + 4 * nr * (z - 3 * s) ^ 2 +
          (4 * s ^ 2 - nr / 4) ^ 2 + 31 / 16 * nr ^ 2 := by ring
    rw [h_id]
    positivity
  have h_step2 : -3 * u ^ 2 / (6 * s ^ 2 + 2 * nr) ≤ -(z ^ 2) / (8 * s ^ 2 + nr) + 1 / 4 := by
    rw [hu_eq]
    have hd2_ne : 6 * s ^ 2 + 2 * nr ≠ 0 := hd2.ne'
    have hd3_ne : 8 * s ^ 2 + nr ≠ 0 := hd3.ne'
    have h_diff : (-(z ^ 2) / (8 * s ^ 2 + nr) + 1 / 4) -
        (-3 * (z - s) ^ 2 / (6 * s ^ 2 + 2 * nr)) =
        (12 * (8 * s ^ 2 + nr) * (z - s) ^ 2 + (6 * s ^ 2 + 2 * nr) * (8 * s ^ 2 + nr) -
          4 * (6 * s ^ 2 + 2 * nr) * z ^ 2) /
          (4 * (6 * s ^ 2 + 2 * nr) * (8 * s ^ 2 + nr)) := by
      field_simp
      ring
    have h_diff_nonneg : 0 ≤ (-(z ^ 2) / (8 * s ^ 2 + nr) + 1 / 4) -
        (-3 * (z - s) ^ 2 / (6 * s ^ 2 + 2 * nr)) := by
      rw [h_diff]
      exact div_nonneg h_sos (by positivity)
    linarith
  exact h_step1.trans h_step2

/-- **Kohler–Lucchi vector Bernstein inequality for empirical averages.** For `n ≥ 1` mutually
independent zero-mean random vectors `X i` in `EuclideanSpace ℝ (Fin d)` satisfying `‖X i ω‖ ≤ c`
a.e. and `∫ ω, ‖X i ω‖ ^ 2 ∂P ≤ σ ^ 2` with `c > 0` and `σ > 0`, every `ε > 0` satisfies
`P.real {ω | ε ≤ ‖(n : ℝ)⁻¹ • ∑ i, X i ω‖} ≤ exp (-n * ε ^ 2 / (8 * σ ^ 2 + c * ε) + 1 / 4)`. -/
theorem measureReal_norm_average_ge_le_exp_add_quarter
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n d : ℕ} (hn : 1 ≤ n)
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} (h_indep : iIndepFun X P)
    (h_meas : ∀ i, AEMeasurable (X i) P) {c σ ε : ℝ} (hc : 0 < c) (hσ : 0 < σ) (hε : 0 < ε)
    (h_mean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (h_bound : ∀ i, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ c)
    (h_sq : ∀ i, ∫ ω, ‖X i ω‖ ^ 2 ∂P ≤ σ ^ 2) :
    P.real {ω | ε ≤ ‖(n : ℝ)⁻¹ • ∑ i : Fin n, X i ω‖} ≤
      Real.exp (-(n : ℝ) * ε ^ 2 / (8 * σ ^ 2 + c * ε) + 1 / 4) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set s₀ : ℝ := Real.sqrt ((n : ℝ) * σ ^ 2)
  have hs₀_pos : 0 < s₀ := Real.sqrt_pos.mpr (by positivity)
  have hs₀_sq : s₀ ^ 2 = (n : ℝ) * σ ^ 2 := Real.sq_sqrt (by positivity)
  set z : ℝ := (n : ℝ) * ε
  have hz_pos : 0 < z := by positivity
  rcases le_or_gt z s₀ with h_le | h_lt
  · have hz_sq : z ^ 2 ≤ s₀ ^ 2 := pow_le_pow_left₀ hz_pos.le h_le 2
    have hnε_le : (n : ℝ) * ε ^ 2 ≤ σ ^ 2 := by
      have h1 : (n : ℝ) * ((n : ℝ) * ε ^ 2) ≤ (n : ℝ) * σ ^ 2 := by
        calc
          (n : ℝ) * ((n : ℝ) * ε ^ 2) = z ^ 2 := by dsimp [z]; ring
          _ ≤ s₀ ^ 2 := hz_sq
          _ = (n : ℝ) * σ ^ 2 := hs₀_sq
      exact le_of_mul_le_mul_left h1 hn_pos
    have h_div_le : (n : ℝ) * ε ^ 2 / (8 * σ ^ 2 + c * ε) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [mul_pos hc hε]
    have h_exp_nonneg : 0 ≤ -(n : ℝ) * ε ^ 2 / (8 * σ ^ 2 + c * ε) + 1 / 4 := by
      have h_eq : -(n : ℝ) * ε ^ 2 / (8 * σ ^ 2 + c * ε) =
          -((n : ℝ) * ε ^ 2 / (8 * σ ^ 2 + c * ε)) := by ring
      linarith
    exact ((measureReal_mono (h₂ := measure_ne_top P _) (Set.subset_univ _)).trans_eq
      probReal_univ).trans (Real.one_le_exp h_exp_nonneg)
  · set u : ℝ := z - s₀
    have hu_pos : 0 < u := sub_pos.mpr h_lt
    have hV_eq : (#(Finset.univ : Finset (Fin n)) : ℝ) * σ ^ 2 = (n : ℝ) * σ ^ 2 := by
      simp only [card_univ, Fintype.card_fin]
    have hV_pos : 0 < (#(Finset.univ : Finset (Fin n)) : ℝ) * σ ^ 2 := by
      rw [hV_eq]; positivity
    have h_set_eq : {ω | ε ≤ ‖(n : ℝ)⁻¹ • ∑ i : Fin n, X i ω‖} =
        {ω | Real.sqrt ((#(Finset.univ : Finset (Fin n)) : ℝ) * σ ^ 2) + u ≤
          ‖∑ i ∈ (Finset.univ : Finset (Fin n)), X i ω‖} := by
      ext ω
      simp only [mem_ofPred_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le),
        le_inv_mul_iff₀ hn_pos, hV_eq]
      change z ≤ ‖∑ i : Fin n, X i ω‖ ↔ s₀ + u ≤ ‖∑ i : Fin n, X i ω‖
      constructor <;> intro h <;> linarith
    rw [h_set_eq]
    refine
      (PaperLib.ProbabilityTheory.iIndepFun.measureReal_norm_sum_ge_sqrt_add_le_bernstein
        h_indep h_meas (fun i _ ↦ h_mean i) (fun i _ ↦ h_bound i) (fun i _ ↦ h_sq i)
        hV_pos hu_pos.le).trans (Real.exp_le_exp.mpr ?_)
    rw [hV_eq, ← hs₀_sq]
    set nr : ℝ := c * z
    have hnr_pos : 0 < nr := by positivity
    have hcu_le : c * u ≤ nr := mul_le_mul_of_nonneg_left (by dsimp [u]; linarith) hc.le
    have h_frac : -(z ^ 2) / (8 * s₀ ^ 2 + nr) = -(n : ℝ) * ε ^ 2 / (8 * σ ^ 2 + c * ε) := by
      have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
      have hd_ne : 8 * σ ^ 2 + c * ε ≠ 0 := (by positivity : 0 < 8 * σ ^ 2 + c * ε).ne'
      have hd'_ne : 8 * ((n : ℝ) * σ ^ 2) + c * ((n : ℝ) * ε) ≠ 0 :=
        (by positivity : 0 < 8 * ((n : ℝ) * σ ^ 2) + c * ((n : ℝ) * ε)).ne'
      rw [hs₀_sq]
      dsimp [nr, z]
      field_simp
    exact (kohler_lucchi_exponent_ge_of_gt hs₀_pos hnr_pos hc h_lt rfl hcu_le).trans_eq
      (by rw [h_frac])

/-- **Logarithmic high-probability form of the Kohler–Lucchi vector Bernstein inequality.** For
`n ≥ 1` mutually independent zero-mean random vectors `X i` in `EuclideanSpace ℝ (Fin d)` with
`‖X i ω‖ ≤ c` a.e. and `∫ ω, ‖X i ω‖ ^ 2 ∂P ≤ σ ^ 2` (`c > 0`, `σ > 0`), and any `δ ∈ (0, 1)`,
the empirical average exceeds `c * log (1 / δ) / n + √(8 * σ ^ 2 * log (1 / δ) / n)` with
probability at most `δ * exp (1 / 4)`. -/
theorem measureReal_norm_average_ge_log_bound_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n d : ℕ} (hn : 1 ≤ n)
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} (h_indep : iIndepFun X P)
    (h_meas : ∀ i, AEMeasurable (X i) P) {c σ δ : ℝ} (hc : 0 < c) (hσ : 0 < σ)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (h_mean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (h_bound : ∀ i, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ c)
    (h_sq : ∀ i, ∫ ω, ‖X i ω‖ ^ 2 ∂P ≤ σ ^ 2) :
    P.real {ω | c * Real.log (1 / δ) / (n : ℝ) +
        Real.sqrt (8 * σ ^ 2 * Real.log (1 / δ) / (n : ℝ)) ≤
          ‖(n : ℝ)⁻¹ • ∑ i : Fin n, X i ω‖} ≤
      δ * Real.exp (1 / 4) := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set L : ℝ := Real.log (1 / δ)
  have hL_pos : 0 < L := Real.log_pos (one_lt_one_div hδ₀ hδ₁)
  set A : ℝ := c * L / (n : ℝ)
  set B : ℝ := Real.sqrt (8 * σ ^ 2 * L / (n : ℝ))
  have hA_pos : 0 < A := by positivity
  have hB_pos : 0 < B := Real.sqrt_pos.mpr (by positivity)
  set ε : ℝ := A + B
  have hε_pos : 0 < ε := by positivity
  refine (measureReal_norm_average_ge_le_exp_add_quarter hn h_indep h_meas hc hσ hε_pos
    h_mean h_bound h_sq).trans ?_
  have hnA : (n : ℝ) * A = c * L := by
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    dsimp [A]; field_simp
  have hnB_sq : (n : ℝ) * B ^ 2 = 8 * σ ^ 2 * L := by
    have hB_sq : B ^ 2 = 8 * σ ^ 2 * L / (n : ℝ) := Real.sq_sqrt (by positivity)
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    rw [hB_sq]; field_simp
  have h_num_ge : L * (8 * σ ^ 2 + c * ε) ≤ (n : ℝ) * ε ^ 2 := by
    have h_ident : (n : ℝ) * ε ^ 2 - L * (8 * σ ^ 2 + c * ε) = c * L * B := by
      dsimp [ε]
      linear_combination A * hnA + 2 * B * hnA + hnB_sq
    linarith [show 0 < c * L * B by positivity]
  have h_div_le : -(n : ℝ) * ε ^ 2 / (8 * σ ^ 2 + c * ε) ≤ Real.log δ := by
    have hD_pos : 0 < 8 * σ ^ 2 + c * ε := by positivity
    have h_le_L : L ≤ (n : ℝ) * ε ^ 2 / (8 * σ ^ 2 + c * ε) :=
      (le_div_iff₀ hD_pos).mpr h_num_ge
    have hL_eq : L = -Real.log δ := by
      dsimp [L]; rw [one_div, Real.log_inv]
    have h_neg : -(n : ℝ) * ε ^ 2 / (8 * σ ^ 2 + c * ε) =
        -((n : ℝ) * ε ^ 2 / (8 * σ ^ 2 + c * ε)) := by ring
    linarith
  calc
    Real.exp (-(n : ℝ) * ε ^ 2 / (8 * σ ^ 2 + c * ε) + 1 / 4) ≤
        Real.exp (Real.log δ + 1 / 4) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (Real.log δ) * Real.exp (1 / 4) := Real.exp_add _ _
    _ = δ * Real.exp (1 / 4) := by rw [Real.exp_log hδ₀]

end KohlerLucchiVectorBernstein

/-! ### 2. Sharp Pinelis–Gross empirical-average tail and truncated squared-excess MGF bound -/

section PinelisGrossAndTruncatedMGF

/-- **Pinelis–Gross empirical-average excess tail bound.** For `n ≥ 1` mutually independent
zero-mean random vectors `X i` in `EuclideanSpace ℝ (Fin d)` satisfying `‖X i ω‖ ≤ n * b` a.e.
and `∫ ω, ‖X i ω‖ ^ 2 ∂P ≤ n * v` (`b > 0`, `v > 0`), every `u ≥ 0` satisfies
`P.real {ω | √v + u ≤ ‖(n : ℝ)⁻¹ • ∑ i, X i ω‖} ≤ exp (-u ^ 2 / (2 * v + 2 / 3 * b * u))`. -/
theorem measureReal_norm_average_sub_sqrt_ge_le_bernstein
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n d : ℕ} (hn : 1 ≤ n)
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} (h_indep : iIndepFun X P)
    (h_meas : ∀ i, AEMeasurable (X i) P) {b v u : ℝ} (hb : 0 < b) (hv : 0 < v) (hu : 0 ≤ u)
    (h_mean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (h_bound : ∀ i, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ (n : ℝ) * b)
    (h_sq : ∀ i, ∫ ω, ‖X i ω‖ ^ 2 ∂P ≤ (n : ℝ) * v) :
    P.real {ω | Real.sqrt v + u ≤ ‖(n : ℝ)⁻¹ • ∑ i : Fin n, X i ω‖} ≤
      Real.exp (-(u ^ 2) / (2 * v + 2 / 3 * b * u)) := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set σ₀ : ℝ := Real.sqrt ((n : ℝ) * v)
  have hσ₀_sq : σ₀ ^ 2 = (n : ℝ) * v := Real.sq_sqrt (by positivity)
  have hV_eq : (#(Finset.univ : Finset (Fin n)) : ℝ) * σ₀ ^ 2 = (n : ℝ) ^ 2 * v := by
    rw [card_univ, Fintype.card_fin, hσ₀_sq]; ring
  have hV_pos : 0 < (#(Finset.univ : Finset (Fin n)) : ℝ) * σ₀ ^ 2 := by
    rw [hV_eq]; positivity
  have h_sqrt_V : Real.sqrt ((#(Finset.univ : Finset (Fin n)) : ℝ) * σ₀ ^ 2) =
      (n : ℝ) * Real.sqrt v := by
    rw [hV_eq, show (n : ℝ) ^ 2 * v = ((n : ℝ) * Real.sqrt v) ^ 2 by
      rw [mul_pow, Real.sq_sqrt hv.le]]
    exact Real.sqrt_sq (by positivity)
  have h_set_eq : {ω | Real.sqrt v + u ≤ ‖(n : ℝ)⁻¹ • ∑ i : Fin n, X i ω‖} =
      {ω | Real.sqrt ((#(Finset.univ : Finset (Fin n)) : ℝ) * σ₀ ^ 2) + (n : ℝ) * u ≤
        ‖∑ i ∈ (Finset.univ : Finset (Fin n)), X i ω‖} := by
    ext ω
    simp only [mem_ofPred_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le),
      le_inv_mul_iff₀ hn_pos, h_sqrt_V]
    constructor <;> intro h <;> linarith
  rw [h_set_eq]
  have h_exp_eq : -(((n : ℝ) * u) ^ 2) /
      (2 * ((#(Finset.univ : Finset (Fin n)) : ℝ) * σ₀ ^ 2 + (n : ℝ) * b * ((n : ℝ) * u) / 3)) =
      -(u ^ 2) / (2 * v + 2 / 3 * b * u) := by
    rw [hV_eq]
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    have hd_ne : 2 * v + 2 / 3 * b * u ≠ 0 := (by positivity : 0 < 2 * v + 2 / 3 * b * u).ne'
    field_simp
  exact
    (PaperLib.ProbabilityTheory.iIndepFun.measureReal_norm_sum_ge_sqrt_add_le_bernstein
      h_indep h_meas (μ := (n : ℝ) * b) (σ := σ₀) (u := (n : ℝ) * u)
      (fun i _ ↦ h_mean i) (fun i _ ↦ h_bound i)
      (fun i _ ↦ (h_sq i).trans_eq hσ₀_sq.symm) hV_pos (by positivity)).trans_eq
    (congrArg Real.exp h_exp_eq)

/-- **Sub-gamma Bernstein threshold inversion.** For `v > 0`, `b₀ > 0`, and `L > 0`, the threshold
`u = b₀ * L + √(2 * v * L)` is strictly positive and satisfies
`exp (-u ^ 2 / (2 * v + b₀ * u)) ≤ exp (-L)`. -/
theorem bernstein_tail_le_of_threshold {v b₀ L : ℝ} (hv : 0 < v) (hb₀ : 0 < b₀) (hL : 0 < L) :
    0 < b₀ * L + Real.sqrt (2 * v * L) ∧
      Real.exp (-((b₀ * L + Real.sqrt (2 * v * L)) ^ 2) /
        (2 * v + b₀ * (b₀ * L + Real.sqrt (2 * v * L)))) ≤ Real.exp (-L) := by
  set s : ℝ := Real.sqrt (2 * v * L)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = 2 * v * L := Real.sq_sqrt (by positivity)
  set u : ℝ := b₀ * L + s
  have hu_pos : 0 < u := by positivity
  refine ⟨hu_pos, Real.exp_le_exp.mpr ?_⟩
  have hD_pos : 0 < 2 * v + b₀ * u := by positivity
  have h_num : L * (2 * v + b₀ * u) ≤ u ^ 2 := by
    have h_id : u ^ 2 - L * (2 * v + b₀ * u) = b₀ * L * s := by
      dsimp [u]; linear_combination hs_sq
    linarith [show 0 < b₀ * L * s by positivity]
  have h_le : L ≤ u ^ 2 / (2 * v + b₀ * u) := (le_div_iff₀ hD_pos).mpr h_num
  rw [neg_div]
  linarith

private lemma exp_add_sub_bernstein_le {v b₀ M a y : ℝ}
    (hv : 0 < v) (hb₀ : 0 < b₀) (ha_small : a * (2 * v + b₀ * Real.sqrt M) ≤ 1 / 2)
    (hy₀ : 0 < y) (hyM : y ≤ M) :
    Real.exp (a * y - y / (2 * v + b₀ * Real.sqrt y)) ≤
      Real.exp (-y / (8 * v)) + Real.exp (-Real.sqrt y / (4 * b₀)) := by
  set s : ℝ := Real.sqrt y
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hy₀
  have hs_sq : s ^ 2 = y := Real.sq_sqrt hy₀.le
  set D : ℝ := 2 * v + b₀ * s
  have hD_pos : 0 < D := by positivity
  have haD : a * D ≤ 1 / 2 := by
    rcases le_or_gt a 0 with ha_le | ha_pos
    · have : a * D ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha_le hD_pos.le
      linarith
    · have hs_le : s ≤ Real.sqrt M := Real.sqrt_le_sqrt hyM
      have hD_le : D ≤ 2 * v + b₀ * Real.sqrt M := by dsimp [D]; nlinarith
      exact (mul_le_mul_of_nonneg_left hD_le ha_pos.le).trans ha_small
  have h_exp1 : a * y - y / D ≤ -y / (2 * D) := by
    have hD_ne : D ≠ 0 := hD_pos.ne'
    have h_diff : -y / (2 * D) - (a * y - y / D) = y * (1 - 2 * (a * D)) / (2 * D) := by
      field_simp; ring
    have h_nonneg : 0 ≤ -y / (2 * D) - (a * y - y / D) := by
      rw [h_diff]
      exact div_nonneg (mul_nonneg hy₀.le (by linarith)) (by positivity)
    linarith
  rcases le_or_gt (b₀ * s) (2 * v) with h_dom | h_dom
  · have h2D_le : 2 * D ≤ 8 * v := by dsimp [D]; linarith
    have h_le : -y / (2 * D) ≤ -y / (8 * v) := by
      have h_div : y / (8 * v) ≤ y / (2 * D) :=
        div_le_div_of_nonneg_left hy₀.le (by positivity) h2D_le
      linarith [show -y / (2 * D) = -(y / (2 * D)) by ring,
        show -y / (8 * v) = -(y / (8 * v)) by ring]
    exact (Real.exp_le_exp.mpr (h_exp1.trans h_le)).trans
      (le_add_of_nonneg_right (Real.exp_pos _).le)
  · have h2D_le : 2 * D ≤ 4 * b₀ * s := by dsimp [D]; linarith
    have h_le : -y / (2 * D) ≤ -s / (4 * b₀) := by
      have h_div : y / (4 * b₀ * s) ≤ y / (2 * D) :=
        div_le_div_of_nonneg_left hy₀.le (by positivity) h2D_le
      have h_eq : y / (4 * b₀ * s) = s / (4 * b₀) := by
        rw [← hs_sq]
        have hs_ne : s ≠ 0 := hs_pos.ne'
        have hb₀_ne : b₀ ≠ 0 := hb₀.ne'
        field_simp
      linarith [show -y / (2 * D) = -(y / (2 * D)) by ring,
        show -s / (4 * b₀) = -(s / (4 * b₀)) by ring]
    exact (Real.exp_le_exp.mpr (h_exp1.trans h_le)).trans
      (le_add_of_nonneg_left (Real.exp_pos _).le)

private lemma intervalIntegral_exp_neg_div_eight_le {v M : ℝ} (hv : 0 < v) :
    ∫ y in (0 : ℝ)..M, Real.exp (-y / (8 * v)) ≤ 8 * v := by
  let F : ℝ → ℝ := fun y ↦ -8 * v * Real.exp (-y / (8 * v))
  have h_deriv : ∀ y ∈ uIcc 0 M, HasDerivAt F (Real.exp (-y / (8 * v))) y := by
    intro y _
    have h_lin : HasDerivAt (fun t : ℝ ↦ -t / (8 * v)) (-1 / (8 * v)) y :=
      HasDerivAt.div_const (HasDerivAt.neg (hasDerivAt_id y)) (8 * v)
    have h_exp := HasDerivAt.const_mul (-8 * v) (HasDerivAt.exp h_lin)
    refine h_exp.congr_deriv ?_
    have hv_ne : v ≠ 0 := hv.ne'
    field_simp
  have h_int : IntervalIntegrable (fun y ↦ Real.exp (-y / (8 * v))) volume 0 M :=
    (Real.continuous_exp.comp (continuous_id.neg.div_const (8 * v))).intervalIntegrable 0 M
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv h_int]
  dsimp [F]
  simp only [neg_zero, zero_div, Real.exp_zero, mul_one]
  have h_nonneg : 0 ≤ 8 * v * Real.exp (-M / (8 * v)) := by positivity
  linarith

private lemma intervalIntegral_exp_neg_sqrt_div_four_le {b₀ M : ℝ} (hb₀ : 0 < b₀) (hM : 0 < M) :
    ∫ y in (0 : ℝ)..M, Real.exp (-Real.sqrt y / (4 * b₀)) ≤ 32 * b₀ ^ 2 := by
  let G : ℝ → ℝ := fun y ↦ -8 * b₀ * (Real.sqrt y + 4 * b₀) * Real.exp (-Real.sqrt y / (4 * b₀))
  have hG_cont : Continuous G := by
    have h1 : Continuous (fun y : ℝ ↦ -8 * b₀ * (Real.sqrt y + 4 * b₀)) :=
      continuous_const.mul (Real.continuous_sqrt.add continuous_const)
    have h2 : Continuous (fun y : ℝ ↦ Real.exp (-Real.sqrt y / (4 * b₀))) :=
      Real.continuous_exp.comp (Real.continuous_sqrt.neg.div_const (4 * b₀))
    exact h1.mul h2
  have hG_deriv : ∀ y ∈ Ioo 0 M, HasDerivAt G (Real.exp (-Real.sqrt y / (4 * b₀))) y := by
    intro y hy
    have hy_pos : 0 < y := hy.1
    have hs_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy_pos
    have h_sqrt := Real.hasDerivAt_sqrt hy_pos.ne'
    have h1 : HasDerivAt (fun t : ℝ ↦ -8 * b₀ * (Real.sqrt t + 4 * b₀))
        (-8 * b₀ * (1 / (2 * Real.sqrt y))) y :=
      HasDerivAt.const_mul (-8 * b₀) (h_sqrt.add_const (4 * b₀))
    have h_arg : HasDerivAt (fun t : ℝ ↦ -Real.sqrt t / (4 * b₀))
        (-(1 / (2 * Real.sqrt y)) / (4 * b₀)) y :=
      HasDerivAt.div_const (HasDerivAt.neg h_sqrt) (4 * b₀)
    have h2 := HasDerivAt.exp h_arg
    refine (HasDerivAt.mul h1 h2).congr_deriv ?_
    have hs_ne : Real.sqrt y ≠ 0 := hs_pos.ne'
    have hb₀_ne : b₀ ≠ 0 := hb₀.ne'
    field_simp
    ring
  have h_int : IntervalIntegrable (fun y ↦ Real.exp (-Real.sqrt y / (4 * b₀))) volume 0 M :=
    (Real.continuous_exp.comp
      (Real.continuous_sqrt.neg.div_const (4 * b₀))).intervalIntegrable 0 M
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hM.le hG_cont.continuousOn
    hG_deriv h_int]
  dsimp [G]
  simp only [Real.sqrt_zero, zero_add, neg_zero, zero_div, Real.exp_zero, mul_one]
  have h_nonneg : 0 ≤ 8 * b₀ * (Real.sqrt M + 4 * b₀) * Real.exp (-Real.sqrt M / (4 * b₀)) := by
    positivity
  linarith [show -(-8 * b₀ * (4 * b₀)) = 32 * b₀ ^ 2 by ring]

/-- **Truncated squared-excess exponential moment bound under Bernstein tail decay.** For an
a.e. measurable nonnegative random variable `U : Ω → ℝ` on a probability space satisfying
`P.real {ω | u ≤ U ω} ≤ exp (-u ^ 2 / (2 * v + b₀ * u))` for all `u > 0` (`v > 0`, `b₀ > 0`),
any truncation level `M > 0` and parameter `a ≥ 0` with `a * (2 * v + b₀ * √M) ≤ 1 / 2` satisfy
`∫ ω, exp (a * min (U ω ^ 2) M) ∂P ≤ exp (a * (8 * v + 32 * b₀ ^ 2))`. -/
theorem integral_exp_min_sq_le_of_bernstein_tail
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → ℝ} (hU_meas : AEMeasurable U P) (hU_nonneg : ∀ ω, 0 ≤ U ω)
    {v b₀ M a : ℝ} (hv : 0 < v) (hb₀ : 0 < b₀) (hM : 0 < M)
    (ha : 0 ≤ a) (ha_small : a * (2 * v + b₀ * Real.sqrt M) ≤ 1 / 2)
    (htail : ∀ u : ℝ, 0 < u →
      P.real {ω | u ≤ U ω} ≤ Real.exp (-(u ^ 2) / (2 * v + b₀ * u))) :
    ∫ ω, Real.exp (a * min (U ω ^ 2) M) ∂P ≤ Real.exp (a * (8 * v + 32 * b₀ ^ 2)) := by
  set Y : Ω → ℝ := fun ω ↦ min (U ω ^ 2) M
  have hY_meas : AEMeasurable Y P := (hU_meas.pow_const 2).min aemeasurable_const
  have hY_nn : ∀ ω, 0 ≤ Y ω := fun ω ↦ le_min (sq_nonneg _) hM.le
  have hY_le : ∀ ω, Y ω ≤ M := fun ω ↦ min_le_right _ _
  have h_exp_int : Integrable (fun ω ↦ Real.exp (a * Y ω)) P := by
    refine (integrable_const (Real.exp (a * M))).mono'
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).comp_aestronglyMeasurable
        hY_meas.aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hY_le ω) ha)
  have h_sub_int : Integrable (fun ω ↦ Real.exp (a * Y ω) - 1) P :=
    h_exp_int.sub (integrable_const 1)
  have h_sub_nn : ∀ ω, 0 ≤ Real.exp (a * Y ω) - 1 := fun ω ↦
    sub_nonneg.mpr (Real.one_le_exp (mul_nonneg ha (hY_nn ω)))
  have h_ftc : ∀ r : ℝ, ∫ y in (0 : ℝ)..r, a * Real.exp (a * y) = Real.exp (a * r) - 1 := by
    intro r
    have h_der : ∀ y ∈ uIcc 0 r,
        HasDerivAt (fun t : ℝ ↦ Real.exp (a * t)) (a * Real.exp (a * y)) y := by
      intro y _
      exact (HasDerivAt.exp (HasDerivAt.const_mul a (hasDerivAt_id y))).congr_deriv
        (by dsimp; ring)
    have h_int : IntervalIntegrable (fun y ↦ a * Real.exp (a * y)) volume 0 r :=
      (continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 r
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h_der h_int]
    simp
  have h_layer : ∫⁻ ω, ENNReal.ofReal (Real.exp (a * Y ω) - 1) ∂P =
      ∫⁻ y in Ioc 0 M, P {ω | y ≤ Y ω} * ENNReal.ofReal (a * Real.exp (a * y)) := by
    have h1 := lintegral_comp_eq_lintegral_meas_le_mul P (Eventually.of_forall hY_nn) hY_meas
      (g := fun y ↦ a * Real.exp (a * y))
      (fun t _ ↦ (continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 t)
      (Eventually.of_forall fun y ↦ mul_nonneg ha (Real.exp_pos _).le)
    simp_rw [h_ftc] at h1
    rw [h1, ← Ioc_union_Ioi_eq_Ioi hM.le,
      lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]
    have h_zero : ∫⁻ y in Ioi M, P {ω | y ≤ Y ω} * ENNReal.ofReal (a * Real.exp (a * y)) = 0 := by
      have h_eq0 : ∀ y ∈ Ioi M,
          P {ω | y ≤ Y ω} * ENNReal.ofReal (a * Real.exp (a * y)) = 0 := by
        intro y hy
        have h_empty : {ω : Ω | y ≤ Y ω} = ∅ := by
          ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
          exact (hY_le ω).trans_lt hy
        simp [h_empty]
      rw [setLIntegral_congr_fun measurableSet_Ioi h_eq0, lintegral_zero]
    rw [h_zero, add_zero]
  set H : ℝ → ℝ := fun y ↦ a * (Real.exp (-y / (8 * v)) + Real.exp (-Real.sqrt y / (4 * b₀)))
  have hH_cont : Continuous H := by
    refine continuous_const.mul ?_
    exact (Real.continuous_exp.comp (continuous_id.neg.div_const (8 * v))).add
      (Real.continuous_exp.comp (Real.continuous_sqrt.neg.div_const (4 * b₀)))
  have hH_nn : ∀ y, 0 ≤ H y := fun y ↦ mul_nonneg ha (by positivity)
  have h_ptwise : ∀ y ∈ Ioc 0 M,
      P {ω | y ≤ Y ω} * ENNReal.ofReal (a * Real.exp (a * y)) ≤ ENNReal.ofReal (H y) := by
    intro y hy
    have hy₀ : 0 < y := hy.1
    have hyM : y ≤ M := hy.2
    have h_ev : {ω : Ω | y ≤ Y ω} = {ω : Ω | Real.sqrt y ≤ U ω} := by
      ext ω
      simp only [mem_ofPred_eq, Y, le_min_iff, and_iff_left hyM]
      constructor
      · intro h
        exact (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq (hU_nonneg ω))
      · intro h
        exact (Real.sq_sqrt hy₀.le).symm.trans_le
          (pow_le_pow_left₀ (Real.sqrt_nonneg y) h 2)
    rw [h_ev, ← ofReal_measureReal,
      ← ENNReal.ofReal_mul' (mul_nonneg ha (Real.exp_pos _).le)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h_tail_y := htail (Real.sqrt y) (Real.sqrt_pos.mpr hy₀)
    rw [Real.sq_sqrt hy₀.le] at h_tail_y
    calc
      P.real {ω | Real.sqrt y ≤ U ω} * (a * Real.exp (a * y)) ≤
          Real.exp (-y / (2 * v + b₀ * Real.sqrt y)) * (a * Real.exp (a * y)) :=
        mul_le_mul_of_nonneg_right h_tail_y (mul_nonneg ha (Real.exp_pos _).le)
      _ = a * Real.exp (a * y - y / (2 * v + b₀ * Real.sqrt y)) := by
        rw [show Real.exp (-y / (2 * v + b₀ * Real.sqrt y)) * (a * Real.exp (a * y)) =
          a * (Real.exp (a * y) * Real.exp (-y / (2 * v + b₀ * Real.sqrt y))) by ring,
          ← Real.exp_add, sub_eq_add_neg]
        congr 2; ring
      _ ≤ H y := mul_le_mul_of_nonneg_left
        (exp_add_sub_bernstein_le hv hb₀ ha_small hy₀ hyM) ha
  have h_lint_le : ∫⁻ ω, ENNReal.ofReal (Real.exp (a * Y ω) - 1) ∂P ≤
      ∫⁻ y in Ioc 0 M, ENNReal.ofReal (H y) := by
    rw [h_layer]
    exact setLIntegral_mono' measurableSet_Ioc h_ptwise
  have h_lhs : ENNReal.ofReal (∫ ω, (Real.exp (a * Y ω) - 1) ∂P) =
      ∫⁻ ω, ENNReal.ofReal (Real.exp (a * Y ω) - 1) ∂P :=
    ofReal_integral_eq_lintegral_ofReal h_sub_int (Eventually.of_forall h_sub_nn)
  have h_rhs : ENNReal.ofReal (∫ y in (0 : ℝ)..M, H y) =
      ∫⁻ y in Ioc 0 M, ENNReal.ofReal (H y) := by
    rw [intervalIntegral.integral_of_le hM.le]
    exact ofReal_integral_eq_lintegral_ofReal (hH_cont.intervalIntegrable 0 M).1
      (Eventually.of_forall hH_nn)
  rw [← h_lhs, ← h_rhs] at h_lint_le
  have h_int_H_nn : 0 ≤ ∫ y in (0 : ℝ)..M, H y :=
    intervalIntegral.integral_nonneg hM.le fun y _ ↦ hH_nn y
  have h_real_le : ∫ ω, (Real.exp (a * Y ω) - 1) ∂P ≤ ∫ y in (0 : ℝ)..M, H y :=
    (ENNReal.ofReal_le_ofReal_iff h_int_H_nn).mp h_lint_le
  have h_H_bound : ∫ y in (0 : ℝ)..M, H y ≤ a * (8 * v + 32 * b₀ ^ 2) := by
    have h1_int : IntervalIntegrable (fun y ↦ Real.exp (-y / (8 * v))) volume 0 M :=
      (Real.continuous_exp.comp (continuous_id.neg.div_const (8 * v))).intervalIntegrable 0 M
    have h2_int : IntervalIntegrable (fun y ↦ Real.exp (-Real.sqrt y / (4 * b₀))) volume 0 M :=
      (Real.continuous_exp.comp
        (Real.continuous_sqrt.neg.div_const (4 * b₀))).intervalIntegrable 0 M
    dsimp only [H]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add h1_int h2_int]
    exact mul_le_mul_of_nonneg_left
      (add_le_add (intervalIntegral_exp_neg_div_eight_le hv)
        (intervalIntegral_exp_neg_sqrt_div_four_le hb₀ hM)) ha
  have h_sub_eq : ∫ ω, (Real.exp (a * Y ω) - 1) ∂P = (∫ ω, Real.exp (a * Y ω) ∂P) - 1 := by
    rw [integral_sub h_exp_int (integrable_const 1), integral_const, probReal_univ, one_smul]
  have h_le_one_add : ∫ ω, Real.exp (a * Y ω) ∂P ≤ 1 + a * (8 * v + 32 * b₀ ^ 2) := by
    linarith [h_real_le.trans h_H_bound]
  exact h_le_one_add.trans (by linarith [Real.add_one_le_exp (a * (8 * v + 32 * b₀ ^ 2))])

end PinelisGrossAndTruncatedMGF

end Papers.arxiv_2605_02701

end

end
