module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weiyang Li, Fanheng Xu, "Interior gradient
   estimates for mean curvature equations on Riemannian manifolds", arXiv:2610.24745,
   https://arxiv.org/abs/2610.24745. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
public import Papers.arxiv_2610_24745.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Papers.arxiv_2610_24745.DistanceCutoff
import Papers.arxiv_2610_24745.MasterInequality
import Papers.arxiv_2610_24745.StructuralCalculus

/-!
# Exponential Interior Gradient Estimates

Oscillation-dependent exponential interior gradient estimates for prescribed mean curvature
equations under bounded vertical-derivative control and for minimal graphs on complete Riemannian
manifolds from `arXiv:2610.24745v2` (*Interior gradient estimates for mean curvature equations on
Riemannian manifolds*, by Weiyang Li and Fanheng Xu), formalized under standard Lean axioms on
canonical `Mathlib`, `TauCeti`, and `PaperLib` Riemannian carriers.

## Main declarations

All declarations live in `Papers.«arxiv-2610.24745»`:
- Explicit constants: `gradConstMainIV`, `gradConstMainIV_pos`, `gradConstMainIV_nonneg`,
  `gradConstMainV`, `gradConstMainV_pos`, `gradConstMainV_nonneg`.
- Bounded vertical-derivative exponential estimates (`ℝ` and unconditional `ℝ≥0∞`, classical and
  weak): `log_one_add_gradNormSq_le_part_iv`, `gradNormSq_le_part_iv`, `egradNormSq_le_part_iv`,
  `gradNormSq_le_part_iv_of_weak`, `egradNormSq_le_part_iv_of_weak`.
- Minimal-graph (`f ≡ 0`) exponential estimates (`ℝ` and unconditional `ℝ≥0∞`, classical and
  weak): `log_one_add_gradNormSq_le_part_v_minimal`, `log_one_add_gradNormSq_le_part_v`,
  `gradNormSq_le_part_v_minimal`, `gradNormSq_le_part_v`, `egradNormSq_le_part_v_minimal`,
  `egradNormSq_le_part_v`, `gradNormSq_le_part_v_minimal_of_weak`,
  `egradNormSq_le_part_v_minimal_of_weak`, `gradNormSq_le_part_v_of_weak`,
  `egradNormSq_le_part_v_of_weak`.

## Source correspondence (`arXiv:2610.24745v2`)

- `mean_curvature_equation.tex`:
  - Theorem 1.4(iv) (`\label{thm-main}`, `\eqref{A4}`, `\eqref{eq:d-grad}`, Section 3.5
    L2904–3189, L3480–3494).
  - Theorem 1.4(v) (`\label{thm-main}`, `\eqref{eq:e-grad}`, Section 3.6 L3303–3418, L3480–3494).

## Formalization notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2610_24745

open Bundle CovariantDerivative Filter Function Manifold Metric Set TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace Topology

/-! ### 1. Explicit closed-form constants -/

section Constants

/-- Explicit constant `C(n, m₁, m₂)` in the bounded vertical-derivative exponential estimate,
`16 (3 + 2n / m₁ + n)² (24n + 58 + 32n / m₁ + 4m₂)`. -/
def gradConstMainIV (n : ℕ) (m₁ m₂ : ℝ) : ℝ :=
  16 * (3 + 2 * (n : ℝ) / m₁ + (n : ℝ)) ^ 2 * (24 * (n : ℝ) + 58 + 32 * (n : ℝ) / m₁ + 4 * m₂)

theorem gradConstMainIV_def : gradConstMainIV = fun (n : ℕ) (m₁ m₂ : ℝ) ↦
    16 * (3 + 2 * (n : ℝ) / m₁ + (n : ℝ)) ^ 2 *
      (24 * (n : ℝ) + 58 + 32 * (n : ℝ) / m₁ + 4 * m₂) := by rfl

@[simp, grind =] theorem gradConstMainIV_apply (n : ℕ) (m₁ m₂ : ℝ) : gradConstMainIV n m₁ m₂ =
    16 * (3 + 2 * (n : ℝ) / m₁ + (n : ℝ)) ^ 2 *
      (24 * (n : ℝ) + 58 + 32 * (n : ℝ) / m₁ + 4 * m₂) := by rfl

/-- Strict positivity `0 < gradConstMainIV n m₁ m₂` for `0 < m₁` and `0 < m₂`. -/
theorem gradConstMainIV_pos (n : ℕ) {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    0 < gradConstMainIV n m₁ m₂ := by rw [gradConstMainIV_apply]; positivity

/-- Nonnegativity `0 ≤ gradConstMainIV n m₁ m₂` for `0 ≤ m₁` and `0 ≤ m₂`. -/
theorem gradConstMainIV_nonneg (n : ℕ) {m₁ m₂ : ℝ} (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂) :
    0 ≤ gradConstMainIV n m₁ m₂ := by rw [gradConstMainIV_apply]; positivity

/-- Dimensional constant `C(n) = 144 (24n + 56)` in the minimal-graph exponential estimate. -/
def gradConstMainV (n : ℕ) : ℝ := 144 * (24 * (n : ℝ) + 56)

theorem gradConstMainV_def : gradConstMainV = fun n : ℕ ↦ 144 * (24 * (n : ℝ) + 56) := by rfl

@[simp, grind =] theorem gradConstMainV_apply (n : ℕ) :
    gradConstMainV n = 144 * (24 * (n : ℝ) + 56) := by rfl

/-- Strict positivity `0 < gradConstMainV n` for every dimension `n : ℕ`. -/
theorem gradConstMainV_pos (n : ℕ) : 0 < gradConstMainV n := by
  rw [gradConstMainV_apply]; positivity

/-- Nonnegativity `0 ≤ gradConstMainV n` for every dimension `n : ℕ`. -/
theorem gradConstMainV_nonneg (n : ℕ) : 0 ≤ gradConstMainV n := (gradConstMainV_pos n).le

end Constants

/-! ### 2. Shared profile calculus and master-term estimates -/

section SharedHelpers

private lemma add_add_nonneg_of_sq_le_four_mul {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : c ^ 2 ≤ 4 * a * b) : 0 ≤ a + b + c := by
  have hsq : c ^ 2 ≤ (a + b) ^ 2 := by nlinarith [sq_nonneg (a - b)]
  linarith [neg_abs_le c, (by simpa [abs_of_nonneg (add_nonneg ha hb)] using sq_le_sq.mp hsq :
    |c| ≤ a + b)]

private lemma deriv_log_one_add {s : ℝ} (hs : 0 < s) :
    deriv (fun t : ℝ ↦ Real.log (1 + t)) s = (1 + s)⁻¹ := by
  have h : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 s := by simpa using (hasDerivAt_id s).const_add 1
  simpa only [one_div] using (h.log (by linarith : 1 + s ≠ 0)).deriv

private lemma eReal_exp_toEReal_ofReal_sub_one {x : ℝ} :
    EReal.exp (ENNReal.toEReal (ENNReal.ofReal x)) - 1 = ENNReal.ofReal (Real.exp x - 1) := by
  by_cases h : 0 ≤ x
  · rw [show ENNReal.toEReal (ENNReal.ofReal x) = (x : EReal) from by
      rw [ENNReal.ofReal_eq_coe_nnreal h]; rfl, EReal.exp_coe, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub _ zero_le_one]
  · push Not at h
    rw [show ENNReal.toEReal (ENNReal.ofReal x) = ((0 : ℝ) : EReal) from by
      rw [ENNReal.ofReal_of_nonpos h.le]; rfl, EReal.exp_coe, Real.exp_zero,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ zero_le_one, sub_self, ENNReal.ofReal_zero,
      ENNReal.ofReal_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr h.le))]

private lemma eReal_exp_ofReal_mul_sub_one {a : ℝ} {e : ℝ≥0∞} {C Λ : ℝ} (ha : 0 ≤ a)
    (he : e = ENNReal.ofReal a) (hC : 0 ≤ C) :
    EReal.exp (ENNReal.toEReal (ENNReal.ofReal C * e * ENNReal.ofReal Λ)) - 1 =
      ENNReal.ofReal (Real.exp (C * a * Λ) - 1) := by
  rw [he, ← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_mul (mul_nonneg hC ha),
    eReal_exp_toEReal_ofReal_sub_one]

private lemma egradNormSq_le_of_real_max {M : Type*} {u : M → ℝ} {s : Set M} {z C Λ₁ Λ₂ : ℝ}
    (hC : 0 < C) (hΛ₁ : 0 < Λ₁) (hreal : Bornology.IsBounded (u '' s) →
      z ≤ max (Real.exp (C * (oscillationOn u s + 1) ^ 2 * Λ₁) - 1)
        (Real.exp (C * (oscillationOn u s + 1) ^ 2 * Λ₂) - 1)) :
    ENNReal.ofReal z ≤ max
      (EReal.exp (ENNReal.toEReal (ENNReal.ofReal C * (eoscillationOn u s + 1) ^ 2 *
        ENNReal.ofReal Λ₁)) - 1)
      (EReal.exp (ENNReal.toEReal (ENNReal.ofReal C * (eoscillationOn u s + 1) ^ 2 *
        ENNReal.ofReal Λ₂)) - 1) := by
  by_cases htop : eoscillationOn u s = ⊤
  · refine le_trans ?_ (le_max_left _ _); rw [htop, top_add, sq,
      ENNReal.top_mul ENNReal.top_ne_zero, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC).ne',
      ENNReal.top_mul (ENNReal.ofReal_pos.mpr hΛ₁).ne']; simp
  · have hbdd := isBounded_image_of_eoscillationOn_ne_top htop
    have he : (eoscillationOn u s + 1) ^ 2 = ENNReal.ofReal ((oscillationOn u s + 1) ^ 2) := by
      rw [eoscillationOn_eq_ofReal_oscillationOn hbdd, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_add (oscillationOn_nonneg hbdd) zero_le_one,
        ← ENNReal.ofReal_pow (by linarith [oscillationOn_nonneg hbdd])]
    rw [eReal_exp_ofReal_mul_sub_one (sq_nonneg _) he hC.le,
      eReal_exp_ofReal_mul_sub_one (sq_nonneg _) he hC.le, ← ENNReal.ofReal_max]
    exact ENNReal.ofReal_le_ofReal (hreal hbdd)

private lemma egradNormSq_le_of_real_single {M : Type*} {u : M → ℝ} {s : Set M} {z C Λ : ℝ}
    (hC : 0 < C) (hΛ : 0 < Λ)
    (hreal : Bornology.IsBounded (u '' s) → z ≤ Real.exp (C * oscillationOn u s ^ 2 * Λ) - 1) :
    ENNReal.ofReal z ≤ EReal.exp (ENNReal.toEReal
      (ENNReal.ofReal C * eoscillationOn u s ^ 2 * ENNReal.ofReal Λ)) - 1 := by
  by_cases htop : eoscillationOn u s = ⊤
  · rw [htop, sq, ENNReal.top_mul ENNReal.top_ne_zero,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC).ne',
      ENNReal.top_mul (ENNReal.ofReal_pos.mpr hΛ).ne']; simp
  · have hbdd := isBounded_image_of_eoscillationOn_ne_top htop
    have he : eoscillationOn u s ^ 2 = ENNReal.ofReal (oscillationOn u s ^ 2) := by
      rw [eoscillationOn_eq_ofReal_oscillationOn hbdd,
        ← ENNReal.ofReal_pow (oscillationOn_nonneg hbdd)]
    rw [eReal_exp_ofReal_mul_sub_one (sq_nonneg _) he hC.le]
    exact ENNReal.ofReal_le_ofReal (hreal hbdd)

private lemma distanceCutoff_two_rpow_neg_one {M : Type*} [PseudoMetricSpace M] (p : M) (R₀ : ℝ)
    (q : M) : distanceCutoff p R₀ 2 q ^ (-(2 / (2 : ℝ))) = (distanceCutoff p R₀ 2 q)⁻¹ := by
  rw [show (-(2 / (2 : ℝ))) = (-1 : ℝ) by norm_num, Real.rpow_neg_one]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

private lemma masterTerm5_add_6_add_7_ge_log_one_add {u : M → ℝ} {q : M}
    (hq_pos : 0 < gradNormSq I u q) {A B b : ℝ} (hA : 0 < A) (hb : 0 < b)
    (huq : 0 ≤ 1 * (u q - B)) {φLoc : M → ℝ}
    (hgrad_z : mgradient I (gradNormSq I u) q = -(Real.log (1 + gradNormSq I u q) /
      deriv (fun s : ℝ ↦ Real.log (1 + s)) (gradNormSq I u q)) •
        ((deriv (oscShiftProfile A B 1 b) (u q) / oscShiftProfile A B 1 b (u q)) •
          mgradient I u q + (φLoc q)⁻¹ • mgradient I φLoc q)) :
    (b - 2 + Real.log (1 + gradNormSq I u q) / 2) *
        (deriv (oscShiftProfile A B 1 b) (u q) / oscShiftProfile A B 1 b (u q)) ^ 2 *
        (gradNormSq I u q / (1 + gradNormSq I u q)) - 2 * ‖(φLoc q)⁻¹ • mgradient I φLoc q‖ ^ 2 ≤
      masterTerm5 I u (oscShiftProfile A B 1 b) q +
        masterTerm6 I u (fun s : ℝ ↦ Real.log (1 + s)) q +
        masterTerm7 I u (fun s : ℝ ↦ Real.log (1 + s)) q := by
  set zq := gradNormSq I u q; set logq := Real.log (1 + zq); set U := mgradient I u q
  set τ := deriv (oscShiftProfile A B 1 b) (u q) / oscShiftProfile A B 1 b (u q)
  set Φ := (φLoc q)⁻¹ • mgradient I φLoc q; set s := inner ℝ U Φ
  have h1z : 0 < 1 + zq := by linarith
  have hlog : 0 < logq := Real.log_pos (by linarith)
  have hgz : mgradient I (gradNormSq I u) q = -((1 + zq) * logq) • (τ • U + Φ) := by
    rw [hgrad_z, deriv_log_one_add hq_pos, div_inv_eq_mul, mul_comm]
  have hI5 : masterTerm5 I u (oscShiftProfile A B 1 b) q = b * τ ^ 2 * (zq / (1 + zq)) := by
    rw [masterTerm5_apply I, deriv_deriv_oscShiftProfile_div_self_sub_sq hA hb huq, areaFactor_sq]
  have hI6 : masterTerm6 I u (fun t : ℝ ↦ Real.log (1 + t)) q =
      ((logq - 2 * (1 + zq)) / (2 * (1 + zq))) * (τ ^ 2 * zq + 2 * τ * s + ‖Φ‖ ^ 2) := by
    rw [masterTerm6_apply I, masterCoeffP_log_one_add hq_pos, hgz, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      ← gradNormSq_def, real_inner_smul_left]
    dsimp only [zq, logq, s] at h1z hlog ⊢; field_simp [h1z.ne', hlog.ne']
  have hI7 : masterTerm7 I u (fun t : ℝ ↦ Real.log (1 + t)) q = (τ * zq + s) ^ 2 / (1 + zq) := by
    rw [masterTerm7_apply I, masterCoeffQ_log_one_add hq_pos, hgz, real_inner_smul_left,
      inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, ← gradNormSq_def,
      real_inner_comm U Φ, areaFactor_sq]
    dsimp only [zq, logq, s] at h1z hlog ⊢; field_simp [h1z.ne', hlog.ne']
  have hlog2_sq : (logq - 2) ^ 2 ≤ 4 * (1 + zq) := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (abs_log_one_add_sub_two_le_two_sqrt hq_pos.le) 2
    rw [sq_abs, mul_pow, Real.sq_sqrt h1z.le] at h; linarith
  have hs_sq : s ^ 2 ≤ zq * ‖Φ‖ ^ 2 := by
    dsimp only [s, zq, U]; rw [gradNormSq_def, ← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm U Φ) 2
  have hcross_nn : 0 ≤ τ ^ 2 * zq + (1 + zq) * ‖Φ‖ ^ 2 + τ * (logq - 2) * s := by
    refine add_add_nonneg_of_sq_le_four_mul (by positivity) (by positivity) ?_
    calc (τ * (logq - 2) * s) ^ 2 = τ ^ 2 * ((logq - 2) ^ 2 * s ^ 2) := by ring
      _ ≤ τ ^ 2 * (4 * (1 + zq) * (zq * ‖Φ‖ ^ 2)) := mul_le_mul_of_nonneg_left
          (mul_le_mul hlog2_sq hs_sq (sq_nonneg _) (by positivity)) (sq_nonneg τ)
      _ = 4 * (τ ^ 2 * zq) * ((1 + zq) * ‖Φ‖ ^ 2) := by ring
  have hid : masterTerm5 I u (oscShiftProfile A B 1 b) q +
      masterTerm6 I u (fun t : ℝ ↦ Real.log (1 + t)) q +
      masterTerm7 I u (fun t : ℝ ↦ Real.log (1 + t)) q -
      ((b - 2 + logq / 2) * τ ^ 2 * (zq / (1 + zq)) - 2 * ‖Φ‖ ^ 2) =
      (τ ^ 2 * zq + (1 + zq) * ‖Φ‖ ^ 2 + τ * (logq - 2) * s) / (1 + zq) +
        (logq / (2 * (1 + zq))) * ‖Φ‖ ^ 2 + s ^ 2 / (1 + zq) := by
    rw [hI5, hI6, hI7]; field_simp [h1z.ne']; ring
  linarith [show 0 ≤ (τ ^ 2 * zq + (1 + zq) * ‖Φ‖ ^ 2 + τ * (logq - 2) * s) / (1 + zq) +
    (logq / (2 * (1 + zq))) * ‖Φ‖ ^ 2 + s ^ 2 / (1 + zq) by positivity]

private lemma masterTerm9_log_one_add_le {u : M → ℝ} {q : M} (hn : 1 ≤ Module.finrank ℝ E)
    (hq_pos : 0 < gradNormSq I u q) (κ : ℝ) :
    masterTerm9 I u (fun s : ℝ ↦ Real.log (1 + s)) κ q ≤
      2 * ((Module.finrank ℝ E : ℝ) - 1) * κ ^ 2 := by
  set zq := gradNormSq I u q; have h1z : 0 < 1 + zq := by linarith
  have hlog : 0 < Real.log (1 + zq) := Real.log_pos (by linarith)
  have hn1 : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hn)
  have hdiv_le : zq * (1 / ((1 + zq) * Real.log (1 + zq))) ≤ 1 := by
    rw [mul_one_div, div_le_one (mul_pos h1z hlog)]
    linarith [(div_le_iff₀ h1z).mp (div_one_add_le_log_one_add hq_pos.le)]
  rw [masterTerm9_apply I, deriv_log_one_add_div_self hq_pos, mul_assoc]
  exact mul_le_of_le_one_right (by positivity) hdiv_le

private lemma pullback_log_one_add_of_absorbed {u : M → ℝ} {p q : M} {R₀ A B b Mval : ℝ}
    (hA : 0 < A) (hb : 1 ≤ b) (hup₀ : 0 ≤ 1 * (u p - B)) (hup₁ : 1 * (u p - B) ≤ A)
    (huq₀ : 0 ≤ 1 * (u q - B)) (huq₁ : 1 * (u q - B) ≤ A) (hq_pos : 0 < gradNormSq I u q)
    (hφ_pos : 0 < distanceCutoff p R₀ 2 q)
    (hΨ_le : bernsteinTest I u p R₀ 2 (oscShiftProfile A B 1 b) (fun s ↦ Real.log (1 + s)) p ≤
      bernsteinTest I u p R₀ 2 (oscShiftProfile A B 1 b) (fun s ↦ Real.log (1 + s)) q)
    (habsorb_φ : ((1 + Real.log (1 + gradNormSq I u q) / 2) *
        (deriv (oscShiftProfile A B 1 b) (u q) / oscShiftProfile A B 1 b (u q)) ^ 2 *
        (gradNormSq I u q / (1 + gradNormSq I u q))) * distanceCutoff p R₀ 2 q ≤ Mval) :
    Real.log (1 + gradNormSq I u p) ≤ 16 * b ^ 2 * A ^ 2 * Mval := by
  have hb_pos : 0 < b := by linarith
  set T := oscShiftProfile A B 1 b; set zq := gradNormSq I u q; set logq := Real.log (1 + zq)
  set τ := deriv T (u q) / T (u q); set φ := distanceCutoff p R₀ 2 q
  have hlog_pos : 0 < logq := Real.log_pos (by linarith)
  have hτ_sq : (2 * b * A)⁻¹ ^ 2 ≤ τ ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (by positivity)
      (inv_two_mul_le_abs_deriv_oscShiftProfile_div_self hA hb_pos (Or.inl rfl) huq₀ huq₁) 2
  have hlhs_φ : (8 * b ^ 2 * A ^ 2)⁻¹ * (logq * φ) ≤
      ((1 + logq / 2) * τ ^ 2 * (zq / (1 + zq))) * φ := by
    have hprod := mul_le_mul hτ_sq (one_add_half_log_mul_div_ge_half_log hq_pos.le)
      (by positivity) (sq_nonneg τ)
    calc (8 * b ^ 2 * A ^ 2)⁻¹ * (logq * φ) = ((2 * b * A)⁻¹ ^ 2 * (logq / 2)) * φ := by
          field_simp [hb_pos.ne', hA.ne']; ring
      _ ≤ (τ ^ 2 * ((1 + logq / 2) * (zq / (1 + zq)))) * φ :=
          mul_le_mul_of_nonneg_right hprod hφ_pos.le
      _ = ((1 + logq / 2) * τ ^ 2 * (zq / (1 + zq))) * φ := by ring
  have hlogq_φ : logq * φ ≤ 8 * b ^ 2 * A ^ 2 * Mval := by
    have hmul := mul_le_mul_of_nonneg_left (hlhs_φ.trans habsorb_φ)
      (by positivity : 0 ≤ 8 * b ^ 2 * A ^ 2)
    rwa [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at hmul
  have hTp_pos : 0 < T (u p) := oscShiftProfile_pos hA hup₀
  have hratio : T (u q) / T (u p) ≤ 2 :=
    (oscShiftProfile_div_le_two_rpow hA hb_pos huq₀ hup₀ hup₁).trans
      ((Real.rpow_le_rpow_of_exponent_le one_le_two (div_le_one_of_le₀ hb hb_pos.le)).trans_eq
        (Real.rpow_one 2))
  rw [bernsteinTest_apply I, bernsteinTest_apply I, distanceCutoff_self, mul_one] at hΨ_le
  have hp_div : Real.log (1 + gradNormSq I u p) ≤ (T (u q) / T (u p)) * (logq * φ) := by
    have hle := (div_le_div_iff_of_pos_right hTp_pos).mpr hΨ_le
    rw [show (T (u p) * Real.log (1 + gradNormSq I u p)) / T (u p) =
      Real.log (1 + gradNormSq I u p) by field_simp [hTp_pos.ne']] at hle
    exact hle.trans_eq (by ring)
  linarith [hp_div.trans (mul_le_mul_of_nonneg_right hratio (by positivity))]

private lemma exists_maximizer_oscShift_log [I.Boundaryless]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
    [CompleteSpace M] (hn : 1 ≤ Module.finrank ℝ E) {u : M → ℝ} {f : TangentBundle I M → ℝ}
    {p : M} {R₀ R μ κ A b : ℝ} (hR₀ : 0 < R₀) (hR₀R : R₀ < R) (hμ : 0 ≤ μ) (hA : 0 < A)
    (hcomp : DistanceHessianComparison I p R μ) (hric : ∀ x ∈ ball p R, ∀ X : TangentSpace I x,
      -(((Module.finrank ℝ E : ℝ) - 1) * κ ^ 2 * ‖X‖ ^ 2) ≤
        (leviCivitaConnection I M).ricciTensor x X X)
    (hf : ContMDiffOn I.tangent 𝓘(ℝ) 1 f (slitTangentBundle I M))
    (hu1 : ContMDiffOn I 𝓘(ℝ) 1 u (ball p R))
    (hu3 : ContMDiffOn I 𝓘(ℝ) 3 u (nonvanishingGradSet I u (ball p R)))
    (hsol : ∀ x ∈ nonvanishingGradSet I u (ball p R),
      divergence I (meanCurvatureFlux I u) x = f (TotalSpace.mk' E x (mgradient I u x)))
    (hbdd : Bornology.IsBounded (u '' ball p R)) (hzp : 0 < gradNormSq I u p) :
    let B := sInf (u '' ball p R); let T := oscShiftProfile A B 1 b
    let F : ℝ → ℝ := fun s ↦ Real.log (1 + s)
    ∃ (q : M) (φLoc : M → ℝ), q ∈ activeGradComponent I u p R₀ ∧
      bernsteinTest I u p R₀ 2 T F p ≤ bernsteinTest I u p R₀ 2 T F q ∧
      φLoc q = distanceCutoff p R₀ 2 q ∧ (0 < φLoc q ∧ φLoc q ≤ 1) ∧
      ‖(φLoc q)⁻¹ • mgradient I φLoc q‖ ^ 2 ≤
        cutoffGradConst 2 * cutoffScale R₀ μ * distanceCutoff p R₀ 2 q ^ (-(2 / (2 : ℝ))) ∧
      mgradient I (gradNormSq I u) q = -(F (gradNormSq I u q) / deriv F (gradNormSq I u q)) •
        ((deriv T (u q) / T (u q)) • mgradient I u q + (φLoc q)⁻¹ • mgradient I φLoc q) ∧
      masterTerm1 I u f F q + masterTerm2 I u f F q + masterTerm3 I u f F q +
        masterTerm4 I u f T q + masterTerm5 I u T q + masterTerm6 I u F q + masterTerm7 I u F q ≤
        masterTerm8 I u f φLoc q + masterTerm9 I u F κ q +
          masterTerm10 (Module.finrank ℝ E) p R₀ 2 μ q := by
  have hcb_sub : closedBall p R₀ ⊆ ball p R := closedBall_subset_ball hR₀R
  have hu_ge : ∀ x ∈ ball p R, 0 ≤ 1 * (u x - sInf (u '' ball p R)) := fun x hx ↦ by
    rw [one_mul, sub_nonneg]; exact csInf_le hbdd.bddBelow ⟨x, hx, rfl⟩
  exact exists_maximizer_satisfying_master_inequality hn hR₀ hR₀R (by norm_num : (0 : ℝ) < 2)
    hμ hcomp hric hf hu1 hu3
    (fun y hy ↦ (divergence_meanCurvatureFlux_eq_iff
      (((hu3 y hy).contMDiffAt ((isOpen_nonvanishingGradSet isOpen_ball hu1).mem_nhds hy)).of_le
        (by norm_num))).mp (hsol y hy))
    hzp ((continuousOn_oscShiftProfile hA).mono fun _ ⟨x, hx, hux⟩ ↦ hux ▸ hu_ge x (hcb_sub hx))
    (fun x hx ↦ oscShiftProfile_pos hA (hu_ge x (hcb_sub hx)))
    (fun y hy ↦ contDiffAt_oscShiftProfile hA
      (hu_ge y (ball_subset_ball hR₀R.le (activeGradComponent_subset_ball u p R₀ hy))))
    ((continuousOn_const.add continuousOn_id).log fun x hx ↦ by change 1 + x ≠ 0; linarith [hx.out])
    (by simp) (fun _ hs ↦ Real.log_pos (by linarith))
    (fun _ hs ↦ by rw [deriv_log_one_add hs]; exact inv_pos.mpr (by linarith))
    (fun s hs ↦ (Real.contDiffAt_log.mpr (by linarith : 1 + s ≠ 0)).comp s
      (contDiffAt_const.add contDiffAt_id))

end SharedHelpers

/-! ### 3. Bounded vertical-derivative exponential estimates -/

section PartIV

private lemma part_iv_rhs_mul_cutoff_le {n : ℕ} (hn : 2 ≤ n) {M : Type*} [PseudoMetricSpace M]
    {p q : M} (R₀ μ κ σh m₁ m₂ normΦ : ℝ) (hR₀ : 0 < R₀) (hμ : 0 ≤ μ) (hm₁ : 0 < m₁)
    (hm₂ : 0 < m₂) (hnormΦ : 0 ≤ normΦ) (hφ_pos : 0 < distanceCutoff p R₀ 2 q)
    (hφ_le : distanceCutoff p R₀ 2 q ≤ 1)
    (hΦ_sq : normΦ ^ 2 ≤ 16 * cutoffScale R₀ μ * (distanceCutoff p R₀ 2 q)⁻¹) :
    (m₂ * normΦ + (2 + 2 * (n : ℝ) / m₁) * normΦ ^ 2 + 2 * (n : ℝ) * σh ^ 2 +
        2 * ((n : ℝ) - 1) * κ ^ 2 +
        24 * ((n : ℝ) + 1) * cutoffScale R₀ μ * (distanceCutoff p R₀ 2 q)⁻¹) *
        distanceCutoff p R₀ 2 q ≤ (24 * (n : ℝ) + 58 + 32 * (n : ℝ) / m₁ + 4 * m₂) *
      max (geomAnalyticScale n R₀ μ κ σh) (geomAnalyticScale n R₀ μ κ σh ^ (1 / (2 : ℝ))) := by
  set Λ₀ := geomAnalyticScale n R₀ μ κ σh; set φ := distanceCutoff p R₀ 2 q
  have hΛ₀_pos := geomAnalyticScale_pos (κ := κ) (σh := σh) hn hR₀ hμ
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast le_trans (by decide) hn)
  have hK_le_Λ := cutoffScale_le_geomAnalyticScale (by omega : 1 ≤ n) R₀ μ κ σh
  have hΦ2_mul_φ : normΦ ^ 2 * φ ≤ 16 * Λ₀ := calc
    normΦ ^ 2 * φ ≤ (16 * cutoffScale R₀ μ * φ⁻¹) * φ := mul_le_mul_of_nonneg_right hΦ_sq hφ_pos.le
    _ = 16 * cutoffScale R₀ μ := by field_simp [hφ_pos.ne']
    _ ≤ 16 * Λ₀ := mul_le_mul_of_nonneg_left hK_le_Λ (by norm_num)
  have hΦ_mul_φ : normΦ * φ ≤ 4 * Λ₀ ^ (1 / (2 : ℝ)) := by
    have h1 : (normΦ * φ) ^ 2 ≤ 16 * Λ₀ := calc
      (normΦ * φ) ^ 2 = (normΦ ^ 2 * φ) * φ := by ring
      _ ≤ (16 * Λ₀) * 1 := mul_le_mul hΦ2_mul_φ hφ_le hφ_pos.le (by positivity)
      _ = 16 * Λ₀ := mul_one _
    have hsq_rhs : (4 * Λ₀ ^ (1 / (2 : ℝ))) ^ 2 = 16 * Λ₀ := by
      calc (4 * Λ₀ ^ (1 / (2 : ℝ))) ^ 2 = 16 * (Λ₀ ^ (1 / (2 : ℝ))) ^ (2 : ℕ) := by ring
        _ = 16 * Λ₀ := by
            rw [← Real.rpow_natCast (Λ₀ ^ (1 / (2 : ℝ))) 2, ← Real.rpow_mul hΛ₀_pos.le]
            norm_num; rfl
    have habs := sq_le_sq.mp (h1.trans_eq hsq_rhs.symm)
    rwa [abs_of_nonneg (mul_nonneg hnormΦ hφ_pos.le),
      abs_of_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hΛ₀_pos.le _))] at habs
  have hterm1 : m₂ * normΦ * φ ≤ 4 * m₂ * Λ₀ ^ (1 / (2 : ℝ)) := by
    linarith [mul_le_mul_of_nonneg_left hΦ_mul_φ hm₂.le]
  have hterm2 : (2 + 2 * (n : ℝ) / m₁) * normΦ ^ 2 * φ ≤ (32 + 32 * (n : ℝ) / m₁) * Λ₀ := by
    rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left hΦ2_mul_φ (by positivity)).trans_eq (by ring)
  have hterm3 : (2 * (n : ℝ) * σh ^ 2 + 2 * ((n : ℝ) - 1) * κ ^ 2) * φ ≤ 2 * Λ₀ :=
    (mul_le_of_le_one_right (by positivity) hφ_le).trans (by
      have := cutoffScale_pos hR₀ hμ; dsimp only [Λ₀]; rw [geomAnalyticScale_def]; linarith)
  have hterm4 : 24 * ((n : ℝ) + 1) * cutoffScale R₀ μ * φ⁻¹ * φ ≤ (24 * (n : ℝ) + 24) * Λ₀ := by
    rw [show 24 * ((n : ℝ) + 1) * cutoffScale R₀ μ * φ⁻¹ * φ =
      (24 * (n : ℝ) + 24) * cutoffScale R₀ μ by field_simp [hφ_pos.ne']]
    exact mul_le_mul_of_nonneg_left hK_le_Λ (by positivity)
  have hmax1 := mul_le_mul_of_nonneg_left (le_max_left Λ₀ (Λ₀ ^ (1 / (2 : ℝ))))
    (by positivity : 0 ≤ 24 * (n : ℝ) + 58 + 32 * (n : ℝ) / m₁)
  have hmax2 := mul_le_mul_of_nonneg_left (le_max_right Λ₀ (Λ₀ ^ (1 / (2 : ℝ))))
    (by positivity : 0 ≤ 4 * m₂)
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

omit [I.Boundaryless] [IsRiemannianManifold I M] [CompleteSpace M] in
private lemma part_iv_masterTerm1_ge {u : M → ℝ} {f : TangentBundle I M → ℝ} {q : M}
    {σh : ℝ} (hn_pos : 0 < (Module.finrank ℝ E : ℝ)) (hq_pos : 0 < gradNormSq I u q)
    (hfh : -σh * ‖mgradient I u q‖ * |f (TotalSpace.mk' E q (mgradient I u q))| ≤
      inner ℝ (horizontalGradient I f q (mgradient I u q)) (mgradient I u q)) :
    -(1 / (2 * (Module.finrank ℝ E : ℝ))) *
        (f (TotalSpace.mk' E q (mgradient I u q)) ^ 2 / Real.log (1 + gradNormSq I u q)) -
      2 * (Module.finrank ℝ E : ℝ) * σh ^ 2 ≤ masterTerm1 I u f (fun s ↦ Real.log (1 + s)) q := by
  set zq := gradNormSq I u q; set Wq := areaFactor I u q; set logq := Real.log (1 + zq)
  set U := mgradient I u q; set fq := f (TotalSpace.mk' E q U)
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  have h1z_pos : 0 < 1 + zq := by linarith
  have hlog_pos : 0 < logq := Real.log_pos (by linarith)
  have hWq_sq : Wq ^ 2 = 1 + zq := areaFactor_sq u q
  have hlow1 : 2 * (1 / ((1 + zq) * logq)) * Wq * (-σh * ‖U‖ * |fq|) ≤
      masterTerm1 I u f (fun s ↦ Real.log (1 + s)) q := by
    have := areaFactor_pos (I := I) u q
    rw [masterTerm1_apply I, deriv_log_one_add_div_self hq_pos]
    exact mul_le_mul_of_nonneg_left hfh (by positivity)
  have hyoung : 0 ≤ (1 / (2 * n)) * fq ^ 2 + 2 * n * σh ^ 2 * logq +
      2 * Wq * (-σh * ‖U‖ * |fq|) / (1 + zq) := by
    refine add_add_nonneg_of_sq_le_four_mul (by positivity) (by positivity) ?_
    calc (2 * Wq * (-σh * ‖U‖ * |fq|) / (1 + zq)) ^ 2
        = 4 * fq ^ 2 * σh ^ 2 * (‖U‖ ^ 2 * Wq ^ 2 / (1 + zq) ^ 2) := by
            rw [div_pow]
            linear_combination 4 * σh ^ 2 * ‖U‖ ^ 2 * Wq ^ 2 * (sq_abs fq) / (1 + zq) ^ 2
      _ = 4 * fq ^ 2 * σh ^ 2 * (zq / (1 + zq)) := by
            rw [← gradNormSq_def, hWq_sq]; dsimp only [zq]; field_simp [h1z_pos.ne']
      _ ≤ 4 * fq ^ 2 * σh ^ 2 * logq :=
            mul_le_mul_of_nonneg_left (div_one_add_le_log_one_add hq_pos.le) (by positivity)
      _ = 4 * ((1 / (2 * n)) * fq ^ 2) * (2 * n * σh ^ 2 * logq) := by field_simp [hn_pos.ne']
  have hrew : ((1 / (2 * n)) * fq ^ 2 + 2 * n * σh ^ 2 * logq +
        2 * Wq * (-σh * ‖U‖ * |fq|) / (1 + zq)) / logq = (1 / (2 * n)) * (fq ^ 2 / logq) +
      2 * n * σh ^ 2 + 2 * (1 / ((1 + zq) * logq)) * Wq * (-σh * ‖U‖ * |fq|) := by
    field_simp [h1z_pos.ne', hlog_pos.ne', hn_pos.ne']
  linarith [div_nonneg hyoung hlog_pos.le]

omit [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M] in
private lemma part_iv_masterTerm2_ge {u : M → ℝ} {f : TangentBundle I M → ℝ} {q : M}
    {m₁ A B b : ℝ} {φLoc : M → ℝ} (hn_pos : 0 < (Module.finrank ℝ E : ℝ)) (hm₁ : 0 < m₁)
    (hq_pos : 0 < gradNormSq I u q)
    (hA4_1 : 0 ≤ f (TotalSpace.mk' E q (mgradient I u q)) ^ 2 -
      m₁ * (1 + ‖mgradient I u q‖ ^ 2) ^ 2 * Real.log (1 + ‖mgradient I u q‖ ^ 2) *
        ‖verticalGradient I f q (mgradient I u q)‖ ^ 2)
    (hgrad_z : mgradient I (gradNormSq I u) q = -(Real.log (1 + gradNormSq I u q) /
      deriv (fun s : ℝ ↦ Real.log (1 + s)) (gradNormSq I u q)) •
        ((deriv (oscShiftProfile A B 1 b) (u q) / oscShiftProfile A B 1 b (u q)) •
          mgradient I u q + (φLoc q)⁻¹ • mgradient I φLoc q)) :
    -(1 / (4 * (Module.finrank ℝ E : ℝ))) *
        (f (TotalSpace.mk' E q (mgradient I u q)) ^ 2 / Real.log (1 + gradNormSq I u q)) -
      (2 * (Module.finrank ℝ E : ℝ) / m₁) *
        (deriv (oscShiftProfile A B 1 b) (u q) / oscShiftProfile A B 1 b (u q)) ^ 2 *
        (gradNormSq I u q / (1 + gradNormSq I u q)) -
      (2 * (Module.finrank ℝ E : ℝ) / m₁) * ‖(φLoc q)⁻¹ • mgradient I φLoc q‖ ^ 2 ≤
      masterTerm2 I u f (fun s ↦ Real.log (1 + s)) q := by
  set zq := gradNormSq I u q; set Wq := areaFactor I u q; set logq := Real.log (1 + zq)
  set U := mgradient I u q; set fq := f (TotalSpace.mk' E q U)
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  set τ := deriv (oscShiftProfile A B 1 b) (u q) / oscShiftProfile A B 1 b (u q)
  set Φ := (φLoc q)⁻¹ • mgradient I φLoc q; set Vf := verticalGradient I f q U
  set ε₂ := m₁ / (4 * n)
  have h1z_pos : 0 < 1 + zq := by linarith
  have hlog_pos : 0 < logq := Real.log_pos (by linarith)
  have hWq_sq : Wq ^ 2 = 1 + zq := areaFactor_sq u q
  have hε₂_pos : 0 < ε₂ := by positivity
  have hI2_eq : masterTerm2 I u f (fun s ↦ Real.log (1 + s)) q = -Wq * inner ℝ Vf (τ • U + Φ) := by
    rw [masterTerm2_apply I, deriv_log_one_add_div_self hq_pos, hgrad_z,
      deriv_log_one_add hq_pos, div_inv_eq_mul, mul_comm, real_inner_smul_right]
    dsimp only [zq, logq, Wq, Vf, U] at h1z_pos hlog_pos ⊢; field_simp [h1z_pos.ne', hlog_pos.ne']
  have hy1 : 0 ≤ ε₂ * (1 + zq) ^ 2 * ‖Vf‖ ^ 2 +
      (1 / (4 * ε₂ * (1 + zq))) * ‖τ • U + Φ‖ ^ 2 + (-Wq * inner ℝ Vf (τ • U + Φ)) := by
    refine add_add_nonneg_of_sq_le_four_mul (by positivity) (by positivity) ?_
    have hcs_sq : inner ℝ Vf (τ • U + Φ) ^ 2 ≤ ‖Vf‖ ^ 2 * ‖τ • U + Φ‖ ^ 2 := by
      simpa only [sq_abs, mul_pow] using
        pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm Vf (τ • U + Φ)) 2
    calc (-Wq * inner ℝ Vf (τ • U + Φ)) ^ 2 = (1 + zq) * inner ℝ Vf (τ • U + Φ) ^ 2 := by
          rw [neg_mul, neg_sq, mul_pow, hWq_sq]
      _ ≤ (1 + zq) * (‖Vf‖ ^ 2 * ‖τ • U + Φ‖ ^ 2) := mul_le_mul_of_nonneg_left hcs_sq h1z_pos.le
      _ = 4 * (ε₂ * (1 + zq) ^ 2 * ‖Vf‖ ^ 2) * ((1 / (4 * ε₂ * (1 + zq))) * ‖τ • U + Φ‖ ^ 2) := by
          field_simp [hε₂_pos.ne', h1z_pos.ne']
  have hvf_bound : ε₂ * (1 + zq) ^ 2 * ‖Vf‖ ^ 2 ≤ (1 / (4 * n)) * (fq ^ 2 / logq) := by
    have hA4' : m₁ * (1 + zq) ^ 2 * logq * ‖Vf‖ ^ 2 ≤ fq ^ 2 := by
      dsimp only [zq, logq, U, fq, Vf] at *; rw [← gradNormSq_def] at hA4_1; linarith
    have h2 : (1 + zq) ^ 2 * ‖Vf‖ ^ 2 ≤ fq ^ 2 / (m₁ * logq) :=
      (le_div_iff₀ (mul_pos hm₁ hlog_pos)).mpr (by linarith)
    calc ε₂ * (1 + zq) ^ 2 * ‖Vf‖ ^ 2 = ε₂ * ((1 + zq) ^ 2 * ‖Vf‖ ^ 2) := by ring
      _ ≤ ε₂ * (fq ^ 2 / (m₁ * logq)) := mul_le_mul_of_nonneg_left h2 hε₂_pos.le
      _ = (1 / (4 * n)) * (fq ^ 2 / logq) := by
          dsimp only [ε₂]; field_simp [hm₁.ne', hn_pos.ne', hlog_pos.ne']
  have hsum_sq : ‖τ • U + Φ‖ ^ 2 ≤ 2 * τ ^ 2 * zq + 2 * ‖Φ‖ ^ 2 := by
    have hdiff : 0 ≤ ‖τ • U - Φ‖ ^ 2 := sq_nonneg _; rw [norm_sub_sq_real] at hdiff
    have hnormU : ‖τ • U‖ ^ 2 = τ ^ 2 * zq := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← gradNormSq_def]
    linarith [norm_add_sq_real (τ • U) Φ]
  have hvec_bound : (1 / (4 * ε₂ * (1 + zq))) * ‖τ • U + Φ‖ ^ 2 ≤
      (2 * n / m₁) * τ ^ 2 * (zq / (1 + zq)) + (2 * n / m₁) * ‖Φ‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hsum_sq (by positivity : 0 ≤ 1 / (4 * ε₂ * (1 + zq)))
    have h2 : (1 / (4 * ε₂ * (1 + zq))) * (2 * τ ^ 2 * zq + 2 * ‖Φ‖ ^ 2) =
        (2 * n / m₁) * τ ^ 2 * (zq / (1 + zq)) + (2 * n / m₁) * (‖Φ‖ ^ 2 / (1 + zq)) := by
      dsimp only [ε₂]; field_simp [hm₁.ne', hn_pos.ne', h1z_pos.ne']
    have h3 := mul_le_mul_of_nonneg_left
      (div_le_self (sq_nonneg ‖Φ‖) (by linarith : (1 : ℝ) ≤ 1 + zq))
      (by positivity : 0 ≤ 2 * n / m₁)
    linarith
  rw [hI2_eq]; linarith

private lemma log_one_add_gradNormSq_le_part_iv_at_radius (hn : 2 ≤ Module.finrank ℝ E)
    {u : M → ℝ} {f : TangentBundle I M → ℝ} {p : M} {R₀ R μ κ σh m₁ m₂ : ℝ} (hR₀ : 0 < R₀)
    (hR₀R : R₀ < R) (hμ : 0 ≤ μ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hcomp : DistanceHessianComparison I p R μ) (hric : ∀ x ∈ ball p R, ∀ X : TangentSpace I x,
      -(((Module.finrank ℝ E : ℝ) - 1) * κ ^ 2 * ‖X‖ ^ 2) ≤
        (leviCivitaConnection I M).ricciTensor x X X)
    (hf : ContMDiffOn I.tangent 𝓘(ℝ) 1 f (slitTangentBundle I M))
    (hfh : ∀ x ∈ ball p R, ∀ ξ : TangentSpace I x, ξ ≠ 0 → -σh * ‖ξ‖ *
      |f (TotalSpace.mk' E x ξ)| ≤ inner ℝ (horizontalGradient I f x ξ) ξ)
    (hA4 : ∀ x ∈ ball p R, ∀ ξ : TangentSpace I x, ξ ≠ 0 → 0 ≤ f (TotalSpace.mk' E x ξ) ^ 2 -
        m₁ * (1 + ‖ξ‖ ^ 2) ^ 2 * Real.log (1 + ‖ξ‖ ^ 2) * ‖verticalGradient I f x ξ‖ ^ 2 ∧
      |f (TotalSpace.mk' E x ξ)| ≤ m₂) (hu1 : ContMDiffOn I 𝓘(ℝ) 1 u (ball p R))
    (hu3 : ContMDiffOn I 𝓘(ℝ) 3 u (nonvanishingGradSet I u (ball p R)))
    (hsol : ∀ x ∈ nonvanishingGradSet I u (ball p R),
      divergence I (meanCurvatureFlux I u) x = f (TotalSpace.mk' E x (mgradient I u x)))
    (hbdd : Bornology.IsBounded (u '' ball p R)) : Real.log (1 + gradNormSq I u p) ≤
      gradConstMainIV (Module.finrank ℝ E) m₁ m₂ * (oscillationOn u (ball p R) + 1) ^ 2 *
        max (geomAnalyticScale (Module.finrank ℝ E) R₀ μ κ σh)
          (geomAnalyticScale (Module.finrank ℝ E) R₀ μ κ σh ^ (1 / (2 : ℝ))) := by
  set n := Module.finrank ℝ E; set L := oscillationOn u (ball p R)
  set Λ₀ := geomAnalyticScale n R₀ μ κ σh
  have hΛ₀_pos := geomAnalyticScale_pos (κ := κ) (σh := σh) hn hR₀ hμ
  have hC_pos := gradConstMainIV_pos n hm₁ hm₂
  by_cases hzp : 0 < gradNormSq I u p
  · set A := L + 1; set B := sInf (u '' ball p R); set b : ℝ := 3 + 2 * (n : ℝ) / m₁ + (n : ℝ)
    set T := oscShiftProfile A B 1 b; set F : ℝ → ℝ := fun s ↦ Real.log (1 + s)
    have hn_pos : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hA_pos : 0 < A := by linarith [oscillationOn_nonneg hbdd]
    have hb_ge_one : 1 ≤ b := by
      have : 0 ≤ 2 * (n : ℝ) / m₁ + (n : ℝ) := by positivity
      linarith
    have hb_pos : 0 < b := by linarith
    have hu_ge : ∀ x ∈ ball p R, 0 ≤ 1 * (u x - B) := fun x hx ↦ by
      rw [one_mul, sub_nonneg]; exact csInf_le hbdd.bddBelow ⟨x, hx, rfl⟩
    have hu_le : ∀ x ∈ ball p R, 1 * (u x - B) ≤ A := fun x hx ↦ by
      rw [one_mul]; linarith [sub_sInf_le_oscillationOn hbdd hx]
    obtain ⟨q, φLoc, hq, hΨ_le, hφ_eq, ⟨hφLoc_pos, hφLoc_le⟩, hgrad_φ, hgrad_z, hmaster⟩ :=
      exists_maximizer_oscShift_log (b := b) (by omega) hR₀ hR₀R hμ hA_pos hcomp hric hf hu1 hu3
        hsol hbdd hzp
    have hq_ballR := ball_subset_ball hR₀R.le (activeGradComponent_subset_ball u p R₀ hq)
    have hq_pos := gradNormSq_pos_of_mem_activeGradComponent hq
    set zq := gradNormSq I u q; set Wq := areaFactor I u q; set logq := Real.log (1 + zq)
    set U := mgradient I u q; set fq := f (TotalSpace.mk' E q U); set τ := deriv T (u q) / T (u q)
    set Φ := (φLoc q)⁻¹ • mgradient I φLoc q; set φ := distanceCutoff p R₀ 2 q
    have hφ_pos : 0 < φ := hφ_eq ▸ hφLoc_pos; have hφ_le_one : φ ≤ 1 := hφ_eq ▸ hφLoc_le
    have hU_ne : U ≠ 0 := gradNormSq_pos_iff.mp hq_pos
    have h1z_pos : 0 < 1 + zq := by linarith
    have hlog_pos : 0 < logq := Real.log_pos (by linarith)
    have hWq_pos : 0 < Wq := areaFactor_pos (I := I) u q
    have hWq_sq : Wq ^ 2 = 1 + zq := areaFactor_sq u q
    have hA4_q := hA4 q hq_ballR U hU_ne
    have hI1 := part_iv_masterTerm1_ge hn_pos hq_pos (hfh q hq_ballR U hU_ne)
    have hI2 := part_iv_masterTerm2_ge hn_pos hm₁ hq_pos hA4_q.1 hgrad_z
    have hI3 : masterTerm3 I u f F q = (2 / (n : ℝ)) * (fq ^ 2 / logq) := by
      rw [masterTerm3_apply I, deriv_log_one_add_div_self hq_pos, hWq_sq]
      dsimp only [zq, logq, fq, n, U] at h1z_pos hlog_pos hn_pos ⊢
      field_simp [h1z_pos.ne', hlog_pos.ne', hn_pos.ne']
    have hI4 : -(1 / (4 * (n : ℝ))) * (fq ^ 2 / logq) - (n : ℝ) * τ ^ 2 * (zq / (1 + zq)) ≤
        masterTerm4 I u f T q := by
      have hy4 : 0 ≤ (1 / (4 * (n : ℝ))) * (fq ^ 2 / logq) +
          (n : ℝ) * τ ^ 2 * (logq / (1 + zq)) + τ * (fq / Wq) := by
        refine add_add_nonneg_of_sq_le_four_mul (by positivity) (by positivity) (le_of_eq ?_)
        calc (τ * (fq / Wq)) ^ 2 = τ ^ 2 * fq ^ 2 / (1 + zq) := by
              rw [mul_pow, div_pow fq Wq 2, hWq_sq, mul_div_assoc]
          _ = 4 * ((1 / (4 * (n : ℝ))) * (fq ^ 2 / logq)) *
                ((n : ℝ) * τ ^ 2 * (logq / (1 + zq))) := by
              field_simp [hn_pos.ne', hlog_pos.ne', h1z_pos.ne']
      have hlog_le_z := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (log_one_add_le_self hq_pos.le) h1z_pos.le)
        (by positivity : 0 ≤ (n : ℝ) * τ ^ 2)
      rw [masterTerm4_apply I]; dsimp only [τ, fq, Wq]; linarith
    have hI567 := masterTerm5_add_6_add_7_ge_log_one_add hq_pos hA_pos hb_pos
      (hu_ge q hq_ballR) hgrad_z
    have hI8 : masterTerm8 I u f φLoc q ≤ m₂ * ‖Φ‖ := by
      have hU_le_W : ‖U‖ ≤ Wq := by
        have hsq : ‖U‖ ^ 2 ≤ Wq ^ 2 := by rw [← gradNormSq_def, hWq_sq]; linarith
        simpa [abs_of_nonneg (norm_nonneg U), abs_of_pos hWq_pos] using sq_le_sq.mp hsq
      calc masterTerm8 I u f φLoc q = (fq / Wq) * inner ℝ U Φ := masterTerm8_apply I u f φLoc q
        _ ≤ |(fq / Wq) * inner ℝ U Φ| := le_abs_self _
        _ = (|fq| / Wq) * |inner ℝ U Φ| := by rw [abs_mul, abs_div, abs_of_pos hWq_pos]
        _ ≤ (m₂ / Wq) * (‖U‖ * ‖Φ‖) := mul_le_mul (div_le_div_of_nonneg_right hA4_q.2 hWq_pos.le)
            (abs_real_inner_le_norm U Φ) (abs_nonneg _) (by positivity)
        _ ≤ (m₂ / Wq) * (Wq * ‖Φ‖) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hU_le_W (norm_nonneg Φ)) (by positivity)
        _ = m₂ * ‖Φ‖ := by field_simp [hWq_pos.ne']
    have hI9 := masterTerm9_log_one_add_le (by omega) hq_pos κ
    have hI10 : masterTerm10 n p R₀ 2 μ q = 24 * ((n : ℝ) + 1) * cutoffScale R₀ μ * φ⁻¹ := by
      rw [masterTerm10_apply, cutoffOpConst_apply, distanceCutoff_two_rpow_neg_one]; ring
    have hΦ_sq : ‖Φ‖ ^ 2 ≤ 16 * cutoffScale R₀ μ * φ⁻¹ := by
      rw [cutoffGradConst_apply, distanceCutoff_two_rpow_neg_one] at hgrad_φ; linarith
    have habsorb : (1 + logq / 2) * τ ^ 2 * (zq / (1 + zq)) ≤ m₂ * ‖Φ‖ +
        (2 + 2 * (n : ℝ) / m₁) * ‖Φ‖ ^ 2 + 2 * (n : ℝ) * σh ^ 2 + 2 * ((n : ℝ) - 1) * κ ^ 2 +
        24 * ((n : ℝ) + 1) * cutoffScale R₀ μ * φ⁻¹ := by
      have hf2_nn : 0 ≤ (1 / (n : ℝ)) * (fq ^ 2 / logq) := by positivity
      have hcf : -(1 / (2 * (n : ℝ))) - 1 / (4 * (n : ℝ)) + 2 / (n : ℝ) - 1 / (4 * (n : ℝ)) =
          1 / (n : ℝ) := by field_simp [hn_pos.ne']; ring
      have hcτ : -(2 * (n : ℝ) / m₁) - (n : ℝ) + (b - 2 + logq / 2) = 1 + logq / 2 := by
        dsimp only [b]; ring
      have hlhs : (1 / (n : ℝ)) * (fq ^ 2 / logq) + (1 + logq / 2) * τ ^ 2 * (zq / (1 + zq)) -
            (2 + 2 * (n : ℝ) / m₁) * ‖Φ‖ ^ 2 - 2 * (n : ℝ) * σh ^ 2 ≤
          masterTerm1 I u f F q + masterTerm2 I u f F q + masterTerm3 I u f F q +
            masterTerm4 I u f T q + masterTerm5 I u T q + masterTerm6 I u F q +
            masterTerm7 I u F q := by
        linear_combination hI1 + hI2 - hI3 + hI4 + hI567 -
          (fq ^ 2 / logq) * hcf - (τ ^ 2 * (zq / (1 + zq))) * hcτ
      linarith [hmaster, hlhs, hI8, hI9, hI10, hf2_nn]
    have hrhs_φ := part_iv_rhs_mul_cutoff_le hn R₀ μ κ σh m₁ m₂ ‖Φ‖ hR₀ hμ hm₁ hm₂
      (norm_nonneg Φ) hφ_pos hφ_le_one hΦ_sq
    have hp_ballR : p ∈ ball p R := mem_ball_self (hR₀.trans hR₀R)
    refine (pullback_log_one_add_of_absorbed hA_pos hb_ge_one (hu_ge p hp_ballR)
      (hu_le p hp_ballR) (hu_ge q hq_ballR) (hu_le q hq_ballR) hq_pos hφ_pos hΨ_le
      ((mul_le_mul_of_nonneg_right habsorb hφ_pos.le).trans hrhs_φ)).trans_eq ?_
    rw [gradConstMainIV_apply]; dsimp only [b]; ring
  · rw [le_antisymm (not_lt.mp hzp) (gradNormSq_nonneg (I := I) u p), add_zero, Real.log_one]
    exact mul_nonneg (mul_nonneg hC_pos.le (sq_nonneg _)) (le_trans hΛ₀_pos.le (le_max_left _ _))

/-- Intermediate logarithmic interior gradient estimate under bounded vertical-derivative control
on `TB_R(p) \ 0_M` and boundedness of `u` on `B_R(p)`. -/
theorem log_one_add_gradNormSq_le_part_iv (hn : 2 ≤ Module.finrank ℝ E) {u : M → ℝ}
    {f : TangentBundle I M → ℝ} {p : M} {R μ κ σh m₁ m₂ : ℝ} (hR : 0 < R) (hμ : 0 ≤ μ)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hcomp : DistanceHessianComparison I p R μ)
    (hric : ∀ x ∈ ball p R, ∀ X : TangentSpace I x, -(((Module.finrank ℝ E : ℝ) - 1) * κ ^ 2 *
      ‖X‖ ^ 2) ≤ (leviCivitaConnection I M).ricciTensor x X X)
    (hf : ContMDiffOn I.tangent 𝓘(ℝ) 1 f (slitTangentBundle I M))
    (hfh : ∀ x ∈ ball p R, ∀ ξ : TangentSpace I x, ξ ≠ 0 → -σh * ‖ξ‖ *
      |f (TotalSpace.mk' E x ξ)| ≤ inner ℝ (horizontalGradient I f x ξ) ξ)
    (hA4 : ∀ x ∈ ball p R, ∀ ξ : TangentSpace I x, ξ ≠ 0 → 0 ≤ f (TotalSpace.mk' E x ξ) ^ 2 -
        m₁ * (1 + ‖ξ‖ ^ 2) ^ 2 * Real.log (1 + ‖ξ‖ ^ 2) * ‖verticalGradient I f x ξ‖ ^ 2 ∧
      |f (TotalSpace.mk' E x ξ)| ≤ m₂) (hu1 : ContMDiffOn I 𝓘(ℝ) 1 u (ball p R))
    (hu3 : ContMDiffOn I 𝓘(ℝ) 3 u (nonvanishingGradSet I u (ball p R)))
    (hsol : ∀ x ∈ nonvanishingGradSet I u (ball p R),
      divergence I (meanCurvatureFlux I u) x = f (TotalSpace.mk' E x (mgradient I u x)))
    (hbdd : Bornology.IsBounded (u '' ball p R)) : Real.log (1 + gradNormSq I u p) ≤
      gradConstMainIV (Module.finrank ℝ E) m₁ m₂ * (oscillationOn u (ball p R) + 1) ^ 2 *
        max (geomAnalyticScale (Module.finrank ℝ E) R μ κ σh)
          (geomAnalyticScale (Module.finrank ℝ E) R μ κ σh ^ (1 / (2 : ℝ))) := by
  have hlim_Λ := tendsto_geomAnalyticScale_nhdsLT (Module.finrank ℝ E) hR μ κ σh
  have hlim_rpow := ((Real.continuous_rpow_const
    (by norm_num : (0 : ℝ) ≤ 1 / 2)).continuousAt).tendsto.comp hlim_Λ
  refine ge_of_tendsto ((hlim_Λ.max hlim_rpow).const_mul _) ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_Ioi.mem_nhds hR), self_mem_nhdsWithin]
    with r hr₀ hrR
  exact log_one_add_gradNormSq_le_part_iv_at_radius hn hr₀ hrR hμ hm₁ hm₂ hcomp hric hf hfh hA4
    hu1 hu3 hsol hbdd

/-- Exponential interior gradient estimate under bounded vertical-derivative control on
`TB_R(p) \ 0_M` and boundedness of `u` on `B_R(p)` (real-valued oscillation form). -/
theorem gradNormSq_le_part_iv (hn : 2 ≤ Module.finrank ℝ E) {u : M → ℝ}
    {f : TangentBundle I M → ℝ} {p : M} {R μ κ σh m₁ m₂ : ℝ} (hR : 0 < R) (hμ : 0 ≤ μ)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hcomp : DistanceHessianComparison I p R μ)
    (hric : ∀ x ∈ ball p R, ∀ X : TangentSpace I x, -(((Module.finrank ℝ E : ℝ) - 1) * κ ^ 2 *
      ‖X‖ ^ 2) ≤ (leviCivitaConnection I M).ricciTensor x X X)
    (hf : ContMDiffOn I.tangent 𝓘(ℝ) 1 f (slitTangentBundle I M))
    (hfh : ∀ x ∈ ball p R, ∀ ξ : TangentSpace I x, ξ ≠ 0 → -σh * ‖ξ‖ *
      |f (TotalSpace.mk' E x ξ)| ≤ inner ℝ (horizontalGradient I f x ξ) ξ)
    (hA4 : ∀ x ∈ ball p R, ∀ ξ : TangentSpace I x, ξ ≠ 0 → 0 ≤ f (TotalSpace.mk' E x ξ) ^ 2 -
        m₁ * (1 + ‖ξ‖ ^ 2) ^ 2 * Real.log (1 + ‖ξ‖ ^ 2) * ‖verticalGradient I f x ξ‖ ^ 2 ∧
      |f (TotalSpace.mk' E x ξ)| ≤ m₂) (hu1 : ContMDiffOn I 𝓘(ℝ) 1 u (ball p R))
    (hu3 : ContMDiffOn I 𝓘(ℝ) 3 u (nonvanishingGradSet I u (ball p R)))
    (hsol : ∀ x ∈ nonvanishingGradSet I u (ball p R),
      divergence I (meanCurvatureFlux I u) x = f (TotalSpace.mk' E x (mgradient I u x)))
    (hbdd : Bornology.IsBounded (u '' ball p R)) : gradNormSq I u p ≤ max
      (Real.exp (gradConstMainIV (Module.finrank ℝ E) m₁ m₂ * (oscillationOn u (ball p R) + 1) ^ 2 *
        geomAnalyticScale (Module.finrank ℝ E) R μ κ σh) - 1)
      (Real.exp (gradConstMainIV (Module.finrank ℝ E) m₁ m₂ * (oscillationOn u (ball p R) + 1) ^ 2 *
        geomAnalyticScale (Module.finrank ℝ E) R μ κ σh ^ (1 / (2 : ℝ))) - 1) := by
  have hlog := log_one_add_gradNormSq_le_part_iv hn hR hμ hm₁ hm₂ hcomp hric hf hfh hA4 hu1 hu3
    hsol hbdd
  set K := gradConstMainIV (Module.finrank ℝ E) m₁ m₂ * (oscillationOn u (ball p R) + 1) ^ 2
  set Λ := geomAnalyticScale (Module.finrank ℝ E) R μ κ σh
  have hK_nn : 0 ≤ K := mul_nonneg (gradConstMainIV_nonneg _ hm₁.le hm₂.le) (sq_nonneg _)
  have h1z_pos : 0 < 1 + gradNormSq I u p := by linarith [gradNormSq_nonneg (I := I) u p]
  have hexp : 1 + gradNormSq I u p ≤ max (Real.exp (K * Λ)) (Real.exp (K * Λ ^ (1 / (2 : ℝ)))) := by
    rw [← Real.exp_log h1z_pos, ← Real.exp_monotone.map_max]
    exact Real.exp_le_exp.mpr ((mul_max_of_nonneg Λ (Λ ^ (1 / (2 : ℝ))) hK_nn).symm ▸ hlog)
  exact (show gradNormSq I u p ≤ max (Real.exp (K * Λ)) (Real.exp (K * Λ ^ (1 / (2 : ℝ)))) - 1 by
    linarith).trans_eq (Monotone.map_max fun _ _ h ↦ sub_le_sub_right h 1)

/-- Unconditional `ℝ≥0∞` exponential interior gradient estimate under bounded vertical-derivative
control on `TB_R(p) \ 0_M`, requiring no boundedness hypothesis on `u`. -/
theorem egradNormSq_le_part_iv (hn : 2 ≤ Module.finrank ℝ E) {u : M → ℝ}
    {f : TangentBundle I M → ℝ} {p : M} {R μ κ σh m₁ m₂ : ℝ} (hR : 0 < R) (hμ : 0 ≤ μ)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hcomp : DistanceHessianComparison I p R μ)
    (hric : ∀ x ∈ ball p R, ∀ X : TangentSpace I x, -(((Module.finrank ℝ E : ℝ) - 1) * κ ^ 2 *
      ‖X‖ ^ 2) ≤ (leviCivitaConnection I M).ricciTensor x X X)
    (hf : ContMDiffOn I.tangent 𝓘(ℝ) 1 f (slitTangentBundle I M))
    (hfh : ∀ x ∈ ball p R, ∀ ξ : TangentSpace I x, ξ ≠ 0 → -σh * ‖ξ‖ *
      |f (TotalSpace.mk' E x ξ)| ≤ inner ℝ (horizontalGradient I f x ξ) ξ)
    (hA4 : ∀ x ∈ ball p R, ∀ ξ : TangentSpace I x, ξ ≠ 0 → 0 ≤ f (TotalSpace.mk' E x ξ) ^ 2 -
        m₁ * (1 + ‖ξ‖ ^ 2) ^ 2 * Real.log (1 + ‖ξ‖ ^ 2) * ‖verticalGradient I f x ξ‖ ^ 2 ∧
      |f (TotalSpace.mk' E x ξ)| ≤ m₂) (hu1 : ContMDiffOn I 𝓘(ℝ) 1 u (ball p R))
    (hu3 : ContMDiffOn I 𝓘(ℝ) 3 u (nonvanishingGradSet I u (ball p R)))
    (hsol : ∀ x ∈ nonvanishingGradSet I u (ball p R),
      divergence I (meanCurvatureFlux I u) x = f (TotalSpace.mk' E x (mgradient I u x))) :
    ENNReal.ofReal (gradNormSq I u p) ≤ max
      (EReal.exp (ENNReal.toEReal (ENNReal.ofReal (gradConstMainIV (Module.finrank ℝ E) m₁ m₂) *
        (eoscillationOn u (ball p R) + 1) ^ 2 *
        ENNReal.ofReal (geomAnalyticScale (Module.finrank ℝ E) R μ κ σh))) - 1)
      (EReal.exp (ENNReal.toEReal (ENNReal.ofReal (gradConstMainIV (Module.finrank ℝ E) m₁ m₂) *
        (eoscillationOn u (ball p R) + 1) ^ 2 *
        ENNReal.ofReal (geomAnalyticScale (Module.finrank ℝ E) R μ κ σh ^ (1 / (2 : ℝ))))) - 1) :=
  egradNormSq_le_of_real_max (gradConstMainIV_pos _ hm₁ hm₂) (geomAnalyticScale_pos hn hR hμ)
    (fun hbdd ↦ gradNormSq_le_part_iv hn hR hμ hm₁ hm₂ hcomp hric hf hfh hA4 hu1 hu3 hsol hbdd)

/-- Weak-solution corollary of `gradNormSq_le_part_iv`. -/
theorem gradNormSq_le_part_iv_of_weak [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] (hn : 2 ≤ Module.finrank ℝ E)
    {u : M → ℝ} {f : TangentBundle I M → ℝ} {p : M} {R μ κ σh m₁ m₂ : ℝ} (hR : 0 < R) (hμ : 0 ≤ μ)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hcomp : DistanceHessianComparison I p R μ)
    (hric : ∀ x ∈ ball p R, ∀ X : TangentSpace I x, -(((Module.finrank ℝ E : ℝ) - 1) * κ ^ 2 *
      ‖X‖ ^ 2) ≤ (leviCivitaConnection I M).ricciTensor x X X)
    (hf : ContMDiffOn I.tangent 𝓘(ℝ) 1 f (slitTangentBundle I M))
    (hfh : ∀ x ∈ ball p R, ∀ ξ : TangentSpace I x, ξ ≠ 0 → -σh * ‖ξ‖ *
      |f (TotalSpace.mk' E x ξ)| ≤ inner ℝ (horizontalGradient I f x ξ) ξ)
    (hA4 : ∀ x ∈ ball p R, ∀ ξ : TangentSpace I x, ξ ≠ 0 → 0 ≤ f (TotalSpace.mk' E x ξ) ^ 2 -
        m₁ * (1 + ‖ξ‖ ^ 2) ^ 2 * Real.log (1 + ‖ξ‖ ^ 2) * ‖verticalGradient I f x ξ‖ ^ 2 ∧
      |f (TotalSpace.mk' E x ξ)| ≤ m₂) (hu1 : ContMDiffOn I 𝓘(ℝ) 1 u (ball p R))
    (hu3 : ContMDiffOn I 𝓘(ℝ) 3 u (nonvanishingGradSet I u (ball p R)))
    (hweak : IsWeakMeanCurvatureSol I u f (ball p R))
    (hbdd : Bornology.IsBounded (u '' ball p R)) : gradNormSq I u p ≤ max
      (Real.exp (gradConstMainIV (Module.finrank ℝ E) m₁ m₂ * (oscillationOn u (ball p R) + 1) ^ 2 *
        geomAnalyticScale (Module.finrank ℝ E) R μ κ σh) - 1)
      (Real.exp (gradConstMainIV (Module.finrank ℝ E) m₁ m₂ * (oscillationOn u (ball p R) + 1) ^ 2 *
        geomAnalyticScale (Module.finrank ℝ E) R μ κ σh ^ (1 / (2 : ℝ))) - 1) :=
  gradNormSq_le_part_iv hn hR hμ hm₁ hm₂ hcomp hric hf hfh hA4 hu1 hu3
    (divergence_meanCurvatureFlux_eq_of_isWeakMeanCurvatureSol_contMDiffOn
      isOpen_ball hu1 hu3 hf hweak) hbdd

/-- Weak-solution corollary of `egradNormSq_le_part_iv`. -/
theorem egradNormSq_le_part_iv_of_weak [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] (hn : 2 ≤ Module.finrank ℝ E)
    {u : M → ℝ} {f : TangentBundle I M → ℝ} {p : M} {R μ κ σh m₁ m₂ : ℝ} (hR : 0 < R) (hμ : 0 ≤ μ)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hcomp : DistanceHessianComparison I p R μ)
    (hric : ∀ x ∈ ball p R, ∀ X : TangentSpace I x, -(((Module.finrank ℝ E : ℝ) - 1) * κ ^ 2 *
      ‖X‖ ^ 2) ≤ (leviCivitaConnection I M).ricciTensor x X X)
    (hf : ContMDiffOn I.tangent 𝓘(ℝ) 1 f (slitTangentBundle I M))
    (hfh : ∀ x ∈ ball p R, ∀ ξ : TangentSpace I x, ξ ≠ 0 → -σh * ‖ξ‖ *
      |f (TotalSpace.mk' E x ξ)| ≤ inner ℝ (horizontalGradient I f x ξ) ξ)
    (hA4 : ∀ x ∈ ball p R, ∀ ξ : TangentSpace I x, ξ ≠ 0 → 0 ≤ f (TotalSpace.mk' E x ξ) ^ 2 -
        m₁ * (1 + ‖ξ‖ ^ 2) ^ 2 * Real.log (1 + ‖ξ‖ ^ 2) * ‖verticalGradient I f x ξ‖ ^ 2 ∧
      |f (TotalSpace.mk' E x ξ)| ≤ m₂) (hu1 : ContMDiffOn I 𝓘(ℝ) 1 u (ball p R))
    (hu3 : ContMDiffOn I 𝓘(ℝ) 3 u (nonvanishingGradSet I u (ball p R)))
    (hweak : IsWeakMeanCurvatureSol I u f (ball p R)) : ENNReal.ofReal (gradNormSq I u p) ≤ max
      (EReal.exp (ENNReal.toEReal (ENNReal.ofReal (gradConstMainIV (Module.finrank ℝ E) m₁ m₂) *
        (eoscillationOn u (ball p R) + 1) ^ 2 *
        ENNReal.ofReal (geomAnalyticScale (Module.finrank ℝ E) R μ κ σh))) - 1)
      (EReal.exp (ENNReal.toEReal (ENNReal.ofReal (gradConstMainIV (Module.finrank ℝ E) m₁ m₂) *
        (eoscillationOn u (ball p R) + 1) ^ 2 *
        ENNReal.ofReal (geomAnalyticScale (Module.finrank ℝ E) R μ κ σh ^ (1 / (2 : ℝ))))) - 1) :=
  egradNormSq_le_part_iv hn hR hμ hm₁ hm₂ hcomp hric hf hfh hA4 hu1 hu3
    (divergence_meanCurvatureFlux_eq_of_isWeakMeanCurvatureSol_contMDiffOn
      isOpen_ball hu1 hu3 hf hweak)

end PartIV

/-! ### 4. Minimal-graph (`f ≡ 0`) exponential estimates -/

section PartVHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

private lemma osc_pos_of_gradNormSq_pos {u : M → ℝ} {p : M} {R : ℝ} (hR : 0 < R)
    (hbdd : Bornology.IsBounded (u '' ball p R)) (hzp : 0 < gradNormSq I u p) :
    0 < oscillationOn u (ball p R) := by
  by_contra hle; push Not at hle; have hp_ball : p ∈ ball p R := mem_ball_self hR
  have hev : u =ᶠ[𝓝 p] fun _ : M ↦ u p :=
    Filter.eventually_of_mem ((isOpen_ball : IsOpen (ball p R)).mem_nhds hp_ball) fun x hx ↦
      sub_eq_zero.mp (abs_nonpos_iff.mp ((abs_sub_le_oscillationOn hbdd hx hp_ball).trans hle))
  have hgrad_zero : mgradient I u p = 0 := ext_inner_right ℝ fun X ↦ by
    rw [inner_mgradient, hev.mvfderiv_eq, mvfderiv_const, zero_apply, inner_zero_left]
  exact (gradNormSq_pos_iff.mp hzp) hgrad_zero

private lemma divergence_eq_zero_of_weak_eq_zero [I.Boundaryless] [SigmaCompactSpace M]
    [MeasurableSpace M] [BorelSpace M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {u : M → ℝ} {f : TangentBundle I M → ℝ} {p : M} {R : ℝ}
    (hf0 : ∀ x ∈ ball p R, ∀ ξ : TangentSpace I x, ξ ≠ 0 → f (TotalSpace.mk' E x ξ) = 0)
    (hu1 : ContMDiffOn I 𝓘(ℝ) 1 u (ball p R))
    (hu3 : ContMDiffOn I 𝓘(ℝ) 3 u (nonvanishingGradSet I u (ball p R)))
    (hweak : IsWeakMeanCurvatureSol I u f (ball p R)) :
    ∀ x ∈ nonvanishingGradSet I u (ball p R), divergence I (meanCurvatureFlux I u) x = 0 := by
  set Ωs := nonvanishingGradSet I u (ball p R)
  have hweak0 : IsWeakMeanCurvatureSol I u 0 Ωs := by
    rw [isWeakMeanCurvatureSol_iff]; intro φ hφ hφc hsupp
    have heq := (isWeakMeanCurvatureSol_iff.mp (hweak.mono (nonvanishingGradSet_subset u _))) φ hφ
      hφc hsupp
    have hrhs : (fun x ↦ f (TotalSpace.mk' E x (mgradient I u x)) * φ x) =
        fun x ↦ (0 : TangentBundle I M → ℝ) (TotalSpace.mk' E x (mgradient I u x)) * φ x := by
      ext x; by_cases hx : x ∈ tsupport φ
      · obtain ⟨hx_b, hx_ne⟩ := mem_nonvanishingGradSet_iff_mgradient_ne_zero.mp (hsupp hx)
        simp [hf0 x hx_b (mgradient I u x) hx_ne]
      · simp [image_eq_zero_of_notMem_tsupport hx]
    rw [← hrhs]; exact heq
  have hidem : nonvanishingGradSet I u Ωs = Ωs := by ext x; simp [Ωs, mem_nonvanishingGradSet_iff]
  have hdiv := divergence_meanCurvatureFlux_eq_of_isWeakMeanCurvatureSol
    (isOpen_nonvanishingGradSet isOpen_ball hu1) (hu1.mono (nonvanishingGradSet_subset u _))
    (by rw [hidem]; exact hu3.of_le (by norm_num)) continuousOn_const hweak0
  intro x hx; exact (hdiv x (by rwa [hidem])).trans rfl

end PartVHelpers

section PartV

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

private lemma log_one_add_gradNormSq_le_part_v_at_radius (hn : 2 ≤ Module.finrank ℝ E)
    {u : M → ℝ} {p : M} {R₀ R μ κ : ℝ} (hR₀ : 0 < R₀) (hR₀R : R₀ < R) (hμ : 0 ≤ μ)
    (hcomp : DistanceHessianComparison I p R μ) (hric : ∀ x ∈ ball p R, ∀ X : TangentSpace I x,
      -(((Module.finrank ℝ E : ℝ) - 1) * κ ^ 2 * ‖X‖ ^ 2) ≤
        (leviCivitaConnection I M).ricciTensor x X X) (hu1 : ContMDiffOn I 𝓘(ℝ) 1 u (ball p R))
    (hu3 : ContMDiffOn I 𝓘(ℝ) 3 u (nonvanishingGradSet I u (ball p R)))
    (hsol : ∀ x ∈ nonvanishingGradSet I u (ball p R), divergence I (meanCurvatureFlux I u) x = 0)
    (hbdd : Bornology.IsBounded (u '' ball p R)) : Real.log (1 + gradNormSq I u p) ≤
      gradConstMainV (Module.finrank ℝ E) * oscillationOn u (ball p R) ^ 2 *
        geomAnalyticScale (Module.finrank ℝ E) R₀ μ κ 0 := by
  set n := Module.finrank ℝ E; set L := oscillationOn u (ball p R)
  set Λ₀ := geomAnalyticScale n R₀ μ κ 0
  have hΛ₀_pos := geomAnalyticScale_pos (κ := κ) (σh := 0) hn hR₀ hμ
  by_cases hzp : 0 < gradNormSq I u p
  · have hL_pos := osc_pos_of_gradNormSq_pos (hR₀.trans hR₀R) hbdd hzp
    set B := sInf (u '' ball p R); set T := oscShiftProfile L B 1 3
    set F : ℝ → ℝ := fun s ↦ Real.log (1 + s)
    have hu_ge : ∀ x ∈ ball p R, 0 ≤ 1 * (u x - B) := fun x hx ↦ by
      rw [one_mul, sub_nonneg]; exact csInf_le hbdd.bddBelow ⟨x, hx, rfl⟩
    have hu_le : ∀ x ∈ ball p R, 1 * (u x - B) ≤ L := fun x hx ↦ by
      rw [one_mul]; exact sub_sInf_le_oscillationOn hbdd hx
    obtain ⟨q, φLoc, hq, hΨ_le, hφ_eq, ⟨hφLoc_pos, hφLoc_le⟩, hgrad_φ, hgrad_z, hmaster⟩ :=
      exists_maximizer_oscShift_log (f := 0) (b := 3) (by omega) hR₀ hR₀R hμ hL_pos hcomp hric
        contMDiffOn_const hu1 hu3 (fun x hx ↦ by simpa using hsol x hx) hbdd hzp
    have hq_ballR := ball_subset_ball hR₀R.le (activeGradComponent_subset_ball u p R₀ hq)
    have hq_pos := gradNormSq_pos_of_mem_activeGradComponent hq
    set zq := gradNormSq I u q; set logq := Real.log (1 + zq); set τ := deriv T (u q) / T (u q)
    set Φ := (φLoc q)⁻¹ • mgradient I φLoc q; set φ := distanceCutoff p R₀ 2 q
    have hφ_pos : 0 < φ := hφ_eq ▸ hφLoc_pos; have hφ_le_one : φ ≤ 1 := hφ_eq ▸ hφLoc_le
    have hhz : horizontalGradient I (0 : TangentBundle I M → ℝ) q (mgradient I u q) = 0 :=
      (eq_horizontalGradient_iff.mpr fun X ↦ by
        change inner ℝ (0 : TangentSpace I q) X = mvfderiv I.tangent
          (fun _ : TangentBundle I M ↦ (0 : ℝ)) (TotalSpace.mk' E q (mgradient I u q)) _
        rw [inner_zero_left, mvfderiv_const, zero_apply]).symm
    have hvz : verticalGradient I (0 : TangentBundle I M → ℝ) q (mgradient I u q) = 0 :=
      (eq_verticalGradient_iff.mpr fun Y ↦ by
        rw [inner_zero_left]; change (0 : ℝ) = fderiv ℝ
          (fun _ : TangentSpace I q ↦ (0 : ℝ)) (mgradient I u q) Y; simp).symm
    have hI1 : masterTerm1 I u 0 F q = 0 := by
      rw [masterTerm1_apply I, hhz, inner_zero_left, mul_zero]
    have hI2 : masterTerm2 I u 0 F q = 0 := by
      rw [masterTerm2_apply I, hvz, inner_zero_left, mul_zero]
    have hI567 := masterTerm5_add_6_add_7_ge_log_one_add hq_pos hL_pos (by norm_num : (0 : ℝ) < 3)
      (hu_ge q hq_ballR) hgrad_z
    have hI9 := masterTerm9_log_one_add_le (by omega) hq_pos κ
    have hI10 : masterTerm10 n p R₀ 2 μ q = 24 * ((n : ℝ) + 1) * cutoffScale R₀ μ * φ⁻¹ := by
      rw [masterTerm10_apply, cutoffOpConst_apply, distanceCutoff_two_rpow_neg_one]; ring
    have hΦ_sq : ‖Φ‖ ^ 2 ≤ 16 * cutoffScale R₀ μ * φ⁻¹ := by
      rw [cutoffGradConst_apply, distanceCutoff_two_rpow_neg_one] at hgrad_φ; linarith
    have habsorb : (1 + logq / 2) * τ ^ 2 * (zq / (1 + zq)) ≤ 2 * ‖Φ‖ ^ 2 +
        2 * ((n : ℝ) - 1) * κ ^ 2 + 24 * ((n : ℝ) + 1) * cutoffScale R₀ μ * φ⁻¹ := by
      simp only [masterTerm3_apply, masterTerm4_apply, masterTerm8_apply, Pi.zero_apply, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div] at hmaster
      rw [hI1, hI2] at hmaster; linarith [hmaster, hI567, hI9, hI10]
    have hrhs_φ : (2 * ‖Φ‖ ^ 2 + 2 * ((n : ℝ) - 1) * κ ^ 2 +
          24 * ((n : ℝ) + 1) * cutoffScale R₀ μ * φ⁻¹) * φ ≤ (24 * (n : ℝ) + 56) * Λ₀ := by
      have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast le_trans (by decide) hn)
      have h1 : 2 * ‖Φ‖ ^ 2 * φ ≤ 32 * cutoffScale R₀ μ := calc
        2 * ‖Φ‖ ^ 2 * φ ≤ 2 * (16 * cutoffScale R₀ μ * φ⁻¹) * φ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΦ_sq two_pos.le) hφ_pos.le
        _ = 32 * cutoffScale R₀ μ := by field_simp [hφ_pos.ne']; ring
      have h2 := mul_le_of_le_one_right (by positivity : 0 ≤ 2 * ((n : ℝ) - 1) * κ ^ 2) hφ_le_one
      have h3 : 24 * ((n : ℝ) + 1) * cutoffScale R₀ μ * φ⁻¹ * φ =
          (24 * (n : ℝ) + 24) * cutoffScale R₀ μ := by field_simp [hφ_pos.ne']
      have hΛ_eq : Λ₀ = cutoffScale R₀ μ + ((n : ℝ) - 1) * κ ^ 2 := by
        dsimp only [Λ₀]; rw [geomAnalyticScale_def]; ring
      have hdiff_nn : 0 ≤ (24 * (n : ℝ) + 54) * (((n : ℝ) - 1) * κ ^ 2) := by positivity
      linarith [show (24 * (n : ℝ) + 56) * Λ₀ -
        ((24 * (n : ℝ) + 56) * cutoffScale R₀ μ + 2 * ((n : ℝ) - 1) * κ ^ 2) =
        (24 * (n : ℝ) + 54) * (((n : ℝ) - 1) * κ ^ 2) by rw [hΛ_eq]; ring]
    have hp_ballR : p ∈ ball p R := mem_ball_self (hR₀.trans hR₀R)
    refine (pullback_log_one_add_of_absorbed hL_pos (by norm_num : (1 : ℝ) ≤ 3)
      (hu_ge p hp_ballR) (hu_le p hp_ballR) (hu_ge q hq_ballR) (hu_le q hq_ballR) hq_pos hφ_pos
      hΨ_le ((mul_le_mul_of_nonneg_right habsorb hφ_pos.le).trans hrhs_φ)).trans_eq ?_
    rw [gradConstMainV_apply]; ring
  · rw [le_antisymm (not_lt.mp hzp) (gradNormSq_nonneg (I := I) u p), add_zero, Real.log_one]
    exact mul_nonneg (mul_nonneg (gradConstMainV_nonneg n) (sq_nonneg _)) hΛ₀_pos.le

/-- Intermediate logarithmic interior gradient estimate for minimal graphs (`div(∇u / W) = 0`)
when `u` is bounded on `B_R(p)`. -/
theorem log_one_add_gradNormSq_le_part_v_minimal (hn : 2 ≤ Module.finrank ℝ E) {u : M → ℝ}
    {p : M} {R μ κ : ℝ} (hR : 0 < R) (hμ : 0 ≤ μ) (hcomp : DistanceHessianComparison I p R μ)
    (hric : ∀ x ∈ ball p R, ∀ X : TangentSpace I x, -(((Module.finrank ℝ E : ℝ) - 1) * κ ^ 2 *
      ‖X‖ ^ 2) ≤ (leviCivitaConnection I M).ricciTensor x X X)
    (hu1 : ContMDiffOn I 𝓘(ℝ) 1 u (ball p R))
    (hu3 : ContMDiffOn I 𝓘(ℝ) 3 u (nonvanishingGradSet I u (ball p R)))
    (hsol : ∀ x ∈ nonvanishingGradSet I u (ball p R), divergence I (meanCurvatureFlux I u) x = 0)
    (hbdd : Bornology.IsBounded (u '' ball p R)) : Real.log (1 + gradNormSq I u p) ≤
      gradConstMainV (Module.finrank ℝ E) * oscillationOn u (ball p R) ^ 2 *
        geomAnalyticScale (Module.finrank ℝ E) R μ κ 0 := by
  refine ge_of_tendsto ((tendsto_geomAnalyticScale_nhdsLT (Module.finrank ℝ E) hR μ κ 0).const_mul
    (gradConstMainV (Module.finrank ℝ E) * oscillationOn u (ball p R) ^ 2)) ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_Ioi.mem_nhds hR), self_mem_nhdsWithin]
    with r hr₀ hrR
  exact log_one_add_gradNormSq_le_part_v_at_radius hn hr₀ hrR hμ hcomp hric hu1 hu3 hsol hbdd

/-- Intermediate logarithmic interior gradient estimate when `f ≡ 0` on `TB_R(p) \ 0_M` and `u`
is bounded on `B_R(p)`. -/
theorem log_one_add_gradNormSq_le_part_v (hn : 2 ≤ Module.finrank ℝ E) {u : M → ℝ}
    {f : TangentBundle I M → ℝ} {p : M} {R μ κ : ℝ} (hR : 0 < R) (hμ : 0 ≤ μ)
    (hcomp : DistanceHessianComparison I p R μ) (hric : ∀ x ∈ ball p R, ∀ X : TangentSpace I x,
      -(((Module.finrank ℝ E : ℝ) - 1) * κ ^ 2 * ‖X‖ ^ 2) ≤
        (leviCivitaConnection I M).ricciTensor x X X)
    (hf0 : ∀ x ∈ ball p R, ∀ ξ : TangentSpace I x, ξ ≠ 0 → f (TotalSpace.mk' E x ξ) = 0)
    (hu1 : ContMDiffOn I 𝓘(ℝ) 1 u (ball p R))
    (hu3 : ContMDiffOn I 𝓘(ℝ) 3 u (nonvanishingGradSet I u (ball p R)))
    (hsol : ∀ x ∈ nonvanishingGradSet I u (ball p R),
      divergence I (meanCurvatureFlux I u) x = f (TotalSpace.mk' E x (mgradient I u x)))
    (hbdd : Bornology.IsBounded (u '' ball p R)) : Real.log (1 + gradNormSq I u p) ≤
      gradConstMainV (Module.finrank ℝ E) * oscillationOn u (ball p R) ^ 2 *
        geomAnalyticScale (Module.finrank ℝ E) R μ κ 0 :=
  log_one_add_gradNormSq_le_part_v_minimal hn hR hμ hcomp hric hu1 hu3 (fun x hx ↦ by
    obtain ⟨hx_b, hx_ne⟩ := mem_nonvanishingGradSet_iff_mgradient_ne_zero.mp hx
    rw [hsol x hx, hf0 x hx_b (mgradient I u x) hx_ne]) hbdd

/-- Exponential interior gradient estimate for minimal graphs (`div(∇u / W) = 0`) when `u` is
bounded on `B_R(p)` (real-valued oscillation form). -/
theorem gradNormSq_le_part_v_minimal (hn : 2 ≤ Module.finrank ℝ E) {u : M → ℝ} {p : M}
    {R μ κ : ℝ} (hR : 0 < R) (hμ : 0 ≤ μ) (hcomp : DistanceHessianComparison I p R μ)
    (hric : ∀ x ∈ ball p R, ∀ X : TangentSpace I x, -(((Module.finrank ℝ E : ℝ) - 1) * κ ^ 2 *
      ‖X‖ ^ 2) ≤ (leviCivitaConnection I M).ricciTensor x X X)
    (hu1 : ContMDiffOn I 𝓘(ℝ) 1 u (ball p R))
    (hu3 : ContMDiffOn I 𝓘(ℝ) 3 u (nonvanishingGradSet I u (ball p R)))
    (hsol : ∀ x ∈ nonvanishingGradSet I u (ball p R), divergence I (meanCurvatureFlux I u) x = 0)
    (hbdd : Bornology.IsBounded (u '' ball p R)) : gradNormSq I u p ≤ Real.exp
      (gradConstMainV (Module.finrank ℝ E) * oscillationOn u (ball p R) ^ 2 *
        geomAnalyticScale (Module.finrank ℝ E) R μ κ 0) - 1 := by
  have hexp := Real.exp_le_exp.mpr
    (log_one_add_gradNormSq_le_part_v_minimal hn hR hμ hcomp hric hu1 hu3 hsol hbdd)
  rw [Real.exp_log (by linarith [gradNormSq_nonneg (I := I) u p])] at hexp; linarith

/-- Exponential interior gradient estimate when `f ≡ 0` on `TB_R(p) \ 0_M` and `u` is bounded on
`B_R(p)` (real-valued oscillation form). -/
theorem gradNormSq_le_part_v (hn : 2 ≤ Module.finrank ℝ E) {u : M → ℝ}
    {f : TangentBundle I M → ℝ} {p : M} {R μ κ : ℝ} (hR : 0 < R) (hμ : 0 ≤ μ)
    (hcomp : DistanceHessianComparison I p R μ) (hric : ∀ x ∈ ball p R, ∀ X : TangentSpace I x,
      -(((Module.finrank ℝ E : ℝ) - 1) * κ ^ 2 * ‖X‖ ^ 2) ≤
        (leviCivitaConnection I M).ricciTensor x X X)
    (hf0 : ∀ x ∈ ball p R, ∀ ξ : TangentSpace I x, ξ ≠ 0 → f (TotalSpace.mk' E x ξ) = 0)
    (hu1 : ContMDiffOn I 𝓘(ℝ) 1 u (ball p R))
    (hu3 : ContMDiffOn I 𝓘(ℝ) 3 u (nonvanishingGradSet I u (ball p R)))
    (hsol : ∀ x ∈ nonvanishingGradSet I u (ball p R),
      divergence I (meanCurvatureFlux I u) x = f (TotalSpace.mk' E x (mgradient I u x)))
    (hbdd : Bornology.IsBounded (u '' ball p R)) : gradNormSq I u p ≤ Real.exp
      (gradConstMainV (Module.finrank ℝ E) * oscillationOn u (ball p R) ^ 2 *
        geomAnalyticScale (Module.finrank ℝ E) R μ κ 0) - 1 :=
  gradNormSq_le_part_v_minimal hn hR hμ hcomp hric hu1 hu3 (fun x hx ↦ by
    obtain ⟨hx_b, hx_ne⟩ := mem_nonvanishingGradSet_iff_mgradient_ne_zero.mp hx
    rw [hsol x hx, hf0 x hx_b (mgradient I u x) hx_ne]) hbdd

/-- Unconditional `ℝ≥0∞` exponential interior gradient estimate for minimal graphs
(`div(∇u / W) = 0`), requiring no boundedness hypothesis on `u`. -/
theorem egradNormSq_le_part_v_minimal (hn : 2 ≤ Module.finrank ℝ E) {u : M → ℝ} {p : M}
    {R μ κ : ℝ} (hR : 0 < R) (hμ : 0 ≤ μ) (hcomp : DistanceHessianComparison I p R μ)
    (hric : ∀ x ∈ ball p R, ∀ X : TangentSpace I x, -(((Module.finrank ℝ E : ℝ) - 1) * κ ^ 2 *
      ‖X‖ ^ 2) ≤ (leviCivitaConnection I M).ricciTensor x X X)
    (hu1 : ContMDiffOn I 𝓘(ℝ) 1 u (ball p R))
    (hu3 : ContMDiffOn I 𝓘(ℝ) 3 u (nonvanishingGradSet I u (ball p R)))
    (hsol : ∀ x ∈ nonvanishingGradSet I u (ball p R), divergence I (meanCurvatureFlux I u) x = 0) :
    ENNReal.ofReal (gradNormSq I u p) ≤ EReal.exp (ENNReal.toEReal
      (ENNReal.ofReal (gradConstMainV (Module.finrank ℝ E)) * eoscillationOn u (ball p R) ^ 2 *
        ENNReal.ofReal (geomAnalyticScale (Module.finrank ℝ E) R μ κ 0))) - 1 :=
  egradNormSq_le_of_real_single (gradConstMainV_pos _) (geomAnalyticScale_pos hn hR hμ)
    (fun hbdd ↦ gradNormSq_le_part_v_minimal hn hR hμ hcomp hric hu1 hu3 hsol hbdd)

/-- Unconditional `ℝ≥0∞` exponential interior gradient estimate when `f ≡ 0` on `TB_R(p) \ 0_M`,
requiring no boundedness hypothesis on `u`. -/
theorem egradNormSq_le_part_v (hn : 2 ≤ Module.finrank ℝ E) {u : M → ℝ}
    {f : TangentBundle I M → ℝ} {p : M} {R μ κ : ℝ} (hR : 0 < R) (hμ : 0 ≤ μ)
    (hcomp : DistanceHessianComparison I p R μ) (hric : ∀ x ∈ ball p R, ∀ X : TangentSpace I x,
      -(((Module.finrank ℝ E : ℝ) - 1) * κ ^ 2 * ‖X‖ ^ 2) ≤
        (leviCivitaConnection I M).ricciTensor x X X)
    (hf0 : ∀ x ∈ ball p R, ∀ ξ : TangentSpace I x, ξ ≠ 0 → f (TotalSpace.mk' E x ξ) = 0)
    (hu1 : ContMDiffOn I 𝓘(ℝ) 1 u (ball p R))
    (hu3 : ContMDiffOn I 𝓘(ℝ) 3 u (nonvanishingGradSet I u (ball p R)))
    (hsol : ∀ x ∈ nonvanishingGradSet I u (ball p R),
      divergence I (meanCurvatureFlux I u) x = f (TotalSpace.mk' E x (mgradient I u x))) :
    ENNReal.ofReal (gradNormSq I u p) ≤ EReal.exp (ENNReal.toEReal
      (ENNReal.ofReal (gradConstMainV (Module.finrank ℝ E)) * eoscillationOn u (ball p R) ^ 2 *
        ENNReal.ofReal (geomAnalyticScale (Module.finrank ℝ E) R μ κ 0))) - 1 :=
  egradNormSq_le_part_v_minimal hn hR hμ hcomp hric hu1 hu3 fun x hx ↦ by
    obtain ⟨hx_b, hx_ne⟩ := mem_nonvanishingGradSet_iff_mgradient_ne_zero.mp hx
    rw [hsol x hx, hf0 x hx_b (mgradient I u x) hx_ne]

/-- Weak-solution corollary of `gradNormSq_le_part_v_minimal`. -/
theorem gradNormSq_le_part_v_minimal_of_weak [SigmaCompactSpace M] [MeasurableSpace M]
    [BorelSpace M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hn : 2 ≤ Module.finrank ℝ E) {u : M → ℝ} {p : M} {R μ κ : ℝ} (hR : 0 < R) (hμ : 0 ≤ μ)
    (hcomp : DistanceHessianComparison I p R μ) (hric : ∀ x ∈ ball p R, ∀ X : TangentSpace I x,
      -(((Module.finrank ℝ E : ℝ) - 1) * κ ^ 2 * ‖X‖ ^ 2) ≤
        (leviCivitaConnection I M).ricciTensor x X X)
    (hu1 : ContMDiffOn I 𝓘(ℝ) 1 u (ball p R))
    (hu3 : ContMDiffOn I 𝓘(ℝ) 3 u (nonvanishingGradSet I u (ball p R)))
    (hweak : IsWeakMeanCurvatureSol I u 0 (ball p R)) (hbdd : Bornology.IsBounded (u '' ball p R)) :
    gradNormSq I u p ≤ Real.exp (gradConstMainV (Module.finrank ℝ E) *
      oscillationOn u (ball p R) ^ 2 * geomAnalyticScale (Module.finrank ℝ E) R μ κ 0) - 1 :=
  gradNormSq_le_part_v_minimal hn hR hμ hcomp hric hu1 hu3
    (divergence_eq_zero_of_weak_eq_zero (fun _ _ _ _ ↦ rfl) hu1 hu3 hweak) hbdd

/-- Weak-solution corollary of `egradNormSq_le_part_v_minimal`. -/
theorem egradNormSq_le_part_v_minimal_of_weak [SigmaCompactSpace M] [MeasurableSpace M]
    [BorelSpace M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hn : 2 ≤ Module.finrank ℝ E) {u : M → ℝ} {p : M} {R μ κ : ℝ} (hR : 0 < R) (hμ : 0 ≤ μ)
    (hcomp : DistanceHessianComparison I p R μ) (hric : ∀ x ∈ ball p R, ∀ X : TangentSpace I x,
      -(((Module.finrank ℝ E : ℝ) - 1) * κ ^ 2 * ‖X‖ ^ 2) ≤
        (leviCivitaConnection I M).ricciTensor x X X)
    (hu1 : ContMDiffOn I 𝓘(ℝ) 1 u (ball p R))
    (hu3 : ContMDiffOn I 𝓘(ℝ) 3 u (nonvanishingGradSet I u (ball p R)))
    (hweak : IsWeakMeanCurvatureSol I u 0 (ball p R)) : ENNReal.ofReal (gradNormSq I u p) ≤
      EReal.exp (ENNReal.toEReal (ENNReal.ofReal (gradConstMainV (Module.finrank ℝ E)) *
        eoscillationOn u (ball p R) ^ 2 *
        ENNReal.ofReal (geomAnalyticScale (Module.finrank ℝ E) R μ κ 0))) - 1 :=
  egradNormSq_le_part_v_minimal hn hR hμ hcomp hric hu1 hu3
    (divergence_eq_zero_of_weak_eq_zero (fun _ _ _ _ ↦ rfl) hu1 hu3 hweak)

/-- Weak-solution corollary of `gradNormSq_le_part_v`. -/
theorem gradNormSq_le_part_v_of_weak [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] (hn : 2 ≤ Module.finrank ℝ E)
    {u : M → ℝ} {f : TangentBundle I M → ℝ} {p : M} {R μ κ : ℝ} (hR : 0 < R) (hμ : 0 ≤ μ)
    (hcomp : DistanceHessianComparison I p R μ) (hric : ∀ x ∈ ball p R, ∀ X : TangentSpace I x,
      -(((Module.finrank ℝ E : ℝ) - 1) * κ ^ 2 * ‖X‖ ^ 2) ≤
        (leviCivitaConnection I M).ricciTensor x X X)
    (hf0 : ∀ x ∈ ball p R, ∀ ξ : TangentSpace I x, ξ ≠ 0 → f (TotalSpace.mk' E x ξ) = 0)
    (hu1 : ContMDiffOn I 𝓘(ℝ) 1 u (ball p R))
    (hu3 : ContMDiffOn I 𝓘(ℝ) 3 u (nonvanishingGradSet I u (ball p R)))
    (hweak : IsWeakMeanCurvatureSol I u f (ball p R)) (hbdd : Bornology.IsBounded (u '' ball p R)) :
    gradNormSq I u p ≤ Real.exp (gradConstMainV (Module.finrank ℝ E) *
      oscillationOn u (ball p R) ^ 2 * geomAnalyticScale (Module.finrank ℝ E) R μ κ 0) - 1 :=
  gradNormSq_le_part_v_minimal hn hR hμ hcomp hric hu1 hu3
    (divergence_eq_zero_of_weak_eq_zero hf0 hu1 hu3 hweak) hbdd

/-- Weak-solution corollary of `egradNormSq_le_part_v`. -/
theorem egradNormSq_le_part_v_of_weak [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] (hn : 2 ≤ Module.finrank ℝ E)
    {u : M → ℝ} {f : TangentBundle I M → ℝ} {p : M} {R μ κ : ℝ} (hR : 0 < R) (hμ : 0 ≤ μ)
    (hcomp : DistanceHessianComparison I p R μ) (hric : ∀ x ∈ ball p R, ∀ X : TangentSpace I x,
      -(((Module.finrank ℝ E : ℝ) - 1) * κ ^ 2 * ‖X‖ ^ 2) ≤
        (leviCivitaConnection I M).ricciTensor x X X)
    (hf0 : ∀ x ∈ ball p R, ∀ ξ : TangentSpace I x, ξ ≠ 0 → f (TotalSpace.mk' E x ξ) = 0)
    (hu1 : ContMDiffOn I 𝓘(ℝ) 1 u (ball p R))
    (hu3 : ContMDiffOn I 𝓘(ℝ) 3 u (nonvanishingGradSet I u (ball p R)))
    (hweak : IsWeakMeanCurvatureSol I u f (ball p R)) : ENNReal.ofReal (gradNormSq I u p) ≤
      EReal.exp (ENNReal.toEReal (ENNReal.ofReal (gradConstMainV (Module.finrank ℝ E)) *
        eoscillationOn u (ball p R) ^ 2 *
        ENNReal.ofReal (geomAnalyticScale (Module.finrank ℝ E) R μ κ 0))) - 1 :=
  egradNormSq_le_part_v_minimal hn hR hμ hcomp hric hu1 hu3
    (divergence_eq_zero_of_weak_eq_zero hf0 hu1 hu3 hweak)

end PartV

end Papers.arxiv_2610_24745
