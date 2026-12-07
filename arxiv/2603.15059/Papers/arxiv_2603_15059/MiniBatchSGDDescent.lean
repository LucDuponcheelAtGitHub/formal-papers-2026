module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hideaki Iiduka, "Muon Converges under
   Heavy-Tailed Noise: Nonconvex Hölder-Smooth Empirical Risk Minimization", arXiv:2603.15059
   (v2), https://arxiv.org/abs/2603.15059. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_15059.MiniBatchProperties

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Mini-Batch SGD Recursion, Mixed Moment Inequality, and Descent Lemma (`arXiv:2603.15059v2`)

Formalizes the mini-batch SGD recursion (`\eqref{SGD}`), the Hilbert-space `(q, p)`-moment
expansion inequality (`1 ≤ q ≤ p ≤ 2`), automatic trajectory integrability, and Lemma 3.1
(`\label{lem:sgd_descent}`, `\eqref{eq:1}`, `\eqref{comp_d_t_1}`, `\eqref{ineq_sgd}`) from Section
3.1 of Hideaki Iiduka's *"Muon Converges under Heavy-Tailed Noise: Nonconvex Hölder-Smooth
Empirical Risk Minimization"* (`arXiv:2603.15059v2`) under standard Lean axioms.

## Main declarations

- `sgdDir`, `sgdDir_def`, `sgdDir_apply`, `sgdSeq`, `sgdSeq_zero`, `sgdSeq_succ`,
  `sgdSeq_succ_sgdDir`, `sgdSeq_stochasticBatchProcess`
- `hilbert_norm_add_rpow_le_mixed`, `sgd_integrable_erm_and_grad`
- `sgd_descent_dir_slice`, `sgd_descent_dir_integrable`, `sgd_descent_dir_condExp`,
  `sgd_descent_dir_condExp_lt_zero`, `sgd_condExp_dir_rpow_le`, `sgd_condExp_erm_succ_le`,
  `sgd_condExp_erm_succ_lt`, `sgd_eventually_condExp_erm_succ_lt_add`

## Source correspondence

- `\eqref{SGD}` (`L472–480`), `\label{lem:sgd_descent}` (`L488–509`), `\eqref{eq:1}` (`L515–523`),
  `\eqref{comp_d_t_1}` (`L576–580`), and `\eqref{ineq_sgd}` (`L582–596`) in
  `iiduka2026_v1.tex` (`arXiv:2603.15059v2`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_15059

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace Matrix Matrix.Norms.Frobenius
open scoped Papers.arxiv_2603_15059

/-! ### Mini-batch SGD update rule and canonical process (`\eqref{SGD}`, `L472–481`) -/

section SgdSequence

/-- Mini-batch SGD search direction `-miniBatchGrad b g ξ W`. -/
def sgdDir {m n Ξ : Type*} (b : ℕ) (g : Ξ → Matrix m n ℝ → Matrix m n ℝ)
    (ξ : Fin b → Ξ) (W : Matrix m n ℝ) : Matrix m n ℝ :=
  -miniBatchGrad b g ξ W

/-- Definitional unfolding of `sgdDir`. -/
theorem sgdDir_def {m n Ξ : Type*} (b : ℕ) (g : Ξ → Matrix m n ℝ → Matrix m n ℝ) :
    sgdDir (m := m) (n := n) b g = fun ξ W ↦ -miniBatchGrad b g ξ W := by rfl

/-- Evaluation of `sgdDir`. -/
@[simp, grind =]
theorem sgdDir_apply {m n Ξ : Type*} (b : ℕ) (g : Ξ → Matrix m n ℝ → Matrix m n ℝ)
    (ξ : Fin b → Ξ) (W : Matrix m n ℝ) :
    sgdDir b g ξ W = -miniBatchGrad b g ξ W := by rfl

/-- Canonical iterate sequence of mini-batch SGD starting from deterministic `W₀` with step sizes
`η` and mini-batch samples `ξ`. -/
def sgdSeq {m n Ω Ξ : Type*} (W₀ : Matrix m n ℝ) (η : ℕ → ℝ) (b : ℕ → ℕ)
    (g : Ξ → Matrix m n ℝ → Matrix m n ℝ) (ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ) :
    ℕ → Ω → Matrix m n ℝ
  | 0 => fun _ ↦ W₀
  | t + 1 => fun ω ↦ sgdSeq W₀ η b g ξ t ω -
      η t • miniBatchGrad (b t) g (ξ t ω) (sgdSeq W₀ η b g ξ t ω)

/-- Initial iterate of `sgdSeq`. -/
@[simp, grind =]
theorem sgdSeq_zero {m n Ω Ξ : Type*} (W₀ : Matrix m n ℝ) (η : ℕ → ℝ) (b : ℕ → ℕ)
    (g : Ξ → Matrix m n ℝ → Matrix m n ℝ) (ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ) (ω : Ω) :
    sgdSeq W₀ η b g ξ 0 ω = W₀ := by rfl

/-- One-step recursion of `sgdSeq`. -/
@[simp, grind =]
theorem sgdSeq_succ {m n Ω Ξ : Type*} (W₀ : Matrix m n ℝ) (η : ℕ → ℝ) (b : ℕ → ℕ)
    (g : Ξ → Matrix m n ℝ → Matrix m n ℝ) (ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ) (t : ℕ) (ω : Ω) :
    sgdSeq W₀ η b g ξ (t + 1) ω =
      sgdSeq W₀ η b g ξ t ω -
        η t • miniBatchGrad (b t) g (ξ t ω) (sgdSeq W₀ η b g ξ t ω) := by rfl

/-- Equivalent update formula for `sgdSeq` in terms of `sgdDir`. -/
theorem sgdSeq_succ_sgdDir {m n Ω Ξ : Type*} (W₀ : Matrix m n ℝ) (η : ℕ → ℝ) (b : ℕ → ℕ)
    (g : Ξ → Matrix m n ℝ → Matrix m n ℝ) (ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ) (t : ℕ) (ω : Ω) :
    sgdSeq W₀ η b g ξ (t + 1) ω =
      sgdSeq W₀ η b g ξ t ω +
        η t • sgdDir (b t) g (ξ t ω) (sgdSeq W₀ η b g ξ t ω) := by
  rw [sgdSeq_succ, sgdDir_apply, smul_neg, sub_eq_add_neg]

private lemma measurable_sgdStep {m n Ω Ξ : Type*} {m' : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {b : ℕ} {c : ℝ} {g : Ξ → Matrix m n ℝ → Matrix m n ℝ}
    (hg : Measurable (fun q : Ξ × Matrix m n ℝ ↦ g q.1 q.2))
    {Y : Ω → Fin b → Ξ} {X : Ω → Matrix m n ℝ}
    (hY : Measurable Y) (hX : Measurable X) :
    Measurable (fun ω ↦ X ω - c • miniBatchGrad b g (Y ω) (X ω)) := by
  refine Measurable.of_eval_matrix _ fun a b' ↦ ?_
  have heq : (fun ω ↦ (X ω - c • miniBatchGrad b g (Y ω) (X ω)) a b') =
      fun ω ↦ X ω a b' - c * ((b : ℝ)⁻¹ * ∑ i : Fin b, g (Y ω i) (X ω) a b') := by
    ext ω; simp [miniBatchGrad_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply,
      smul_eq_mul]
  rw [heq]
  refine hX.eval_matrix.sub (measurable_const.mul (measurable_const.mul ?_))
  exact Finset.measurable_fun_sum _ fun i _ ↦
    (hg.comp (((measurable_pi_apply i).comp hY).prodMk hX)).eval_matrix

/-- The canonical mini-batch SGD sequence `sgdSeq` satisfies `StochasticBatchProcess` whenever the
filtration `ℱ` and mini-batch sample process `ξ` satisfy the sample-level independence and
`StochasticGradAssumption` conditions. -/
theorem sgdSeq_stochasticBatchProcess {m n Ω Ξ : Type*} [Fintype m] [Fintype n]
    {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) {p σ : ℝ}
    (W₀ : Matrix m n ℝ) (η : ℕ → ℝ) (b : ℕ → ℕ)
    (gradF : Matrix m n ℝ → Matrix m n ℝ) (g : Ξ → Matrix m n ℝ → Matrix m n ℝ)
    (ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ)
    (hisProb : IsProbabilityMeasure μ) (hb_pos : ∀ t : ℕ, 0 < b t)
    (hmeas_g : Measurable (fun q : Ξ × Matrix m n ℝ ↦ g q.1 q.2))
    (hcont_gradF : Continuous gradF) (hmeas_xi : ∀ t : ℕ, Measurable[ℱ t] (ξ t))
    (hxi_indep : ∀ t : ℕ, iIndepFun (fun i ω ↦ ξ t ω i) μ)
    (hxi_ident : ∀ t : ℕ, ∀ i : Fin (b t),
      μ.map (fun ω ↦ ξ t ω i) = μ.map (fun ω ↦ ξ t ω ⟨0, hb_pos t⟩))
    (hcoord : ∀ t : ℕ, StochasticGradAssumption μ p σ gradF g (fun ω ↦ ξ t ω ⟨0, hb_pos t⟩))
    (hindep_past : ∀ t : ℕ, Indep (MeasurableSpace.comap (ξ (t + 1)) inferInstance) (ℱ t) μ) :
    StochasticBatchProcess μ ℱ p σ b gradF g (sgdSeq W₀ η b g ξ) ξ := by
  have hW_meas : ∀ t : ℕ, Measurable[ℱ t] (sgdSeq W₀ η b g ξ (t + 1)) := fun t ↦ by
    induction t with
    | zero =>
      rw [show sgdSeq W₀ η b g ξ 1 = fun ω ↦ W₀ - η 0 • miniBatchGrad (b 0) g (ξ 0 ω) W₀ from
        funext fun ω ↦ by rw [sgdSeq_succ, sgdSeq_zero]]
      exact measurable_sgdStep (m' := ℱ 0) hmeas_g (hmeas_xi 0) measurable_const
    | succ t ih =>
      rw [funext (sgdSeq_succ W₀ η b g ξ (t + 1))]
      exact measurable_sgdStep (m' := ℱ (t + 1)) hmeas_g (hmeas_xi (t + 1))
        (ih.mono (ℱ.mono (Nat.le_succ t)) le_rfl)
  exact ⟨hisProb, hb_pos, hmeas_g, hcont_gradF, hmeas_xi, ⟨W₀, sgdSeq_zero W₀ η b g ξ⟩,
    hW_meas, hxi_indep, hxi_ident, hcoord, hindep_past⟩

end SgdSequence

/-! ### Pointwise Hilbert-space `(q, p)`-moment inequality -/

section HilbertMixedMoment

private lemma rpow_le_tangent_aux {t t₀ q : ℝ} (ht : 0 ≤ t) (ht₀ : 0 < t₀)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    t ^ q ≤ t₀ ^ q + q * t₀ ^ (q - 1) * (t - t₀) := by
  have hgm := Real.geom_mean_le_arith_mean2_weighted hq0 (sub_nonneg.mpr hq1) ht ht₀.le (by ring)
  have hmul := mul_le_mul_of_nonneg_right hgm (Real.rpow_nonneg ht₀.le (q - 1))
  have hlhs : t ^ q * t₀ ^ (1 - q) * t₀ ^ (q - 1) = t ^ q := by
    rw [mul_assoc, ← Real.rpow_add ht₀, show (1 - q) + (q - 1) = (0 : ℝ) by ring,
      Real.rpow_zero, mul_one]
  have ht0_pow : t₀ * t₀ ^ (q - 1) = t₀ ^ q := by
    simpa only [Real.rpow_one] using
      (Real.rpow_add ht₀ 1 (q - 1)).symm.trans (by rw [add_sub_cancel])
  have hrhs : (q * t + (1 - q) * t₀) * t₀ ^ (q - 1) =
      t₀ ^ q + q * t₀ ^ (q - 1) * (t - t₀) := by
    rw [show (q * t + (1 - q) * t₀) * t₀ ^ (q - 1) =
      t₀ * t₀ ^ (q - 1) + q * t₀ ^ (q - 1) * (t - t₀) by ring, ht0_pow]
  rwa [hlhs, hrhs] at hmul

private lemma rpow_base_le_secant {a u : ℝ} (ha : 1 ≤ a) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    a ^ u ≤ 1 + (a - 1) * u := by
  have hgm := Real.geom_mean_le_arith_mean2_weighted hu0 (sub_nonneg.mpr hu1)
    (zero_le_one.trans ha) zero_le_one (by ring)
  simp only [Real.one_rpow, mul_one] at hgm; linarith

private lemma one_sub_le_exp_cubic {x : ℝ} (hx0 : 0 ≤ x) (_hx1 : x ≤ 1) :
    1 - x ≤ Real.exp (-x - x ^ 2 / 2 - x ^ 3 / 3) := by
  let P : ℝ → ℝ := fun z ↦ z + z ^ 2 / 2 + z ^ 3 / 3
  let g : ℝ → ℝ := fun z ↦ (1 - z) * Real.exp (P z)
  have hP_deriv : ∀ z : ℝ, HasDerivAt P (1 + z + z ^ 2) z := fun z ↦
    ((hasDerivAt_id z).fun_add (by simpa using (hasDerivAt_pow 2 z).div_const 2)).fun_add
      (by convert (hasDerivAt_pow 3 z).div_const 3 using 1; ring)
  have hg_deriv : ∀ z : ℝ, HasDerivAt g (-(z ^ 3) * Real.exp (P z)) z := fun z ↦ by
    have hd_sub : HasDerivAt (fun z : ℝ ↦ 1 - z) (-1) z := by
      simpa using (hasDerivAt_const z (1 : ℝ)).fun_sub (hasDerivAt_id z)
    convert hd_sub.mul (hP_deriv z).exp using 1; ring
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (fun z _ ↦ (hg_deriv z).continuousAt.continuousWithinAt)
    (fun z _ ↦ (hg_deriv z).hasDerivWithinAt) (fun z hz ↦ by
      rw [interior_Ici] at hz
      exact mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (pow_nonneg (Set.mem_Ioi.mp hz).le 3)) (Real.exp_pos _).le)
  have hgx : g x ≤ 1 := by
    simpa [g, P] using hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx0) hx0
  have hmul := mul_le_mul_of_nonneg_right hgx (Real.exp_pos (-P x)).le
  have hexp_cancel : g x * Real.exp (-P x) = 1 - x := by
    dsimp only [g]; rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  rw [hexp_cancel, one_mul, show -P x = -x - x ^ 2 / 2 - x ^ 3 / 3 by dsimp [P]; ring] at hmul
  exact hmul

private lemma cubic_le_exp_of_nonneg {z : ℝ} (hz : 0 ≤ z) :
    1 + z + z ^ 2 / 2 + z ^ 3 / 6 ≤ Real.exp z := by
  have hquad : ∀ w ≥ (0 : ℝ), 1 + w + w ^ 2 / 2 ≤ Real.exp w := fun w hw ↦ by
    let f : ℝ → ℝ := fun u ↦ Real.exp u - 1 - u - u ^ 2 / 2
    have hf_d : ∀ u : ℝ, HasDerivAt f (Real.exp u - 1 - u) u := fun u ↦
      (((Real.hasDerivAt_exp u).sub_const 1).fun_sub (hasDerivAt_id u)).fun_sub
        (by simpa using (hasDerivAt_pow 2 u).div_const 2)
    have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun u _ ↦ (hf_d u).continuousAt.continuousWithinAt)
      (fun u _ ↦ (hf_d u).hasDerivWithinAt) (fun u _ ↦ by linarith [Real.add_one_le_exp u])
    have h0 : f 0 ≤ f w := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hw) hw
    have hf0 : f 0 = 0 := by simp [f]
    rw [hf0] at h0; dsimp only [f] at h0; linarith
  let h : ℝ → ℝ := fun w ↦ Real.exp w - 1 - w - w ^ 2 / 2 - w ^ 3 / 6
  have hh_d : ∀ w : ℝ, HasDerivAt h (Real.exp w - 1 - w - w ^ 2 / 2) w := fun w ↦
    ((((Real.hasDerivAt_exp w).sub_const 1).fun_sub (hasDerivAt_id w)).fun_sub
      (by simpa using (hasDerivAt_pow 2 w).div_const 2)).fun_sub
      (by convert (hasDerivAt_pow 3 w).div_const 6 using 1; ring)
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (fun w _ ↦ (hh_d w).continuousAt.continuousWithinAt)
    (fun w _ ↦ (hh_d w).hasDerivWithinAt) (fun w hw ↦ by
      rw [interior_Ici] at hw; linarith [hquad w (Set.mem_Ioi.mp hw).le])
  have h0 : h 0 ≤ h z := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hz) hz
  have hh0 : h 0 = 0 := by simp [h]
  rw [hh0] at h0; dsimp only [h] at h0; linarith

private lemma log_two_gt_two_thirds : (2 / 3 : ℝ) ≤ Real.log 2 := by
  have hc := one_sub_le_exp_cubic (x := 1 / 2) (by norm_num) (by norm_num)
  rw [show -(1 / 2 : ℝ) - (1 / 2) ^ 2 / 2 - (1 / 2) ^ 3 / 3 = -(2 / 3) by norm_num] at hc
  have h2 : Real.exp (2 / 3) ≤ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hc (mul_nonneg zero_le_two (Real.exp_pos (2 / 3)).le)
    have hl : 2 * Real.exp (2 / 3) * (1 - 1 / 2 : ℝ) = Real.exp (2 / 3) := by ring
    have hr : 2 * Real.exp (2 / 3) * Real.exp (-(2 / 3)) = 2 := by
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    rwa [hl, hr] at hmul
  rw [← Real.log_exp (2 / 3)]; exact Real.log_le_log (Real.exp_pos _) h2

private lemma log_ten_le : Real.log 10 ≤ 2.325 := by
  have hlog2 : Real.log 2 ≤ 7 / 10 := by
    rw [← Real.log_exp (7 / 10)]; exact Real.log_le_log zero_lt_two
      (by linarith [cubic_le_exp_of_nonneg (show (0 : ℝ) ≤ 7 / 10 by norm_num)])
  have hlog54 : Real.log (5 / 4) ≤ 9 / 40 := by
    rw [← Real.log_exp (9 / 40)]; exact Real.log_le_log (by norm_num)
      (by linarith [cubic_le_exp_of_nonneg (show (0 : ℝ) ≤ 9 / 40 by norm_num)])
  rw [show (10 : ℝ) = 2 ^ 3 * (5 / 4) by norm_num, Real.log_mul (by norm_num) (by norm_num),
    Real.log_pow]
  push_cast; linarith

private lemma one_add_nine_half_le {q : ℝ} (hq1 : 1 ≤ q) (hq2 : q ≤ 2) :
    1 + 9 * q / 2 ≤ (1 + (18 / q) * 2 ^ (2 - q)) ^ (q / 2) := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq1
  set t : ℝ := 2 / q
  have ht1 : 1 ≤ t := by dsimp [t]; rw [one_le_div hq_pos]; exact hq2
  have ht2 : t ≤ 2 := by dsimp [t]; rw [div_le_iff₀ hq_pos]; linarith
  have ht_pos : 0 < t := zero_lt_one.trans_le ht1
  suffices hmain : (1 + 9 * q / 2) ^ t ≤ 1 + (18 / q) * 2 ^ (2 - q) by
    have hbase_pos : 0 ≤ 1 + 9 * q / 2 := by positivity
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hbase_pos t) hmain (by positivity : 0 ≤ q / 2)
    rwa [← Real.rpow_mul hbase_pos, show t * (q / 2) = 1 by dsimp [t]; field_simp [hq_pos.ne'],
      Real.rpow_one] at hpow
  have hrew_lhs : 1 + 9 * q / 2 = 1 + 9 / t := by dsimp [t]; field_simp [hq_pos.ne']
  have hrew_rhs : 1 + (18 / q) * 2 ^ (2 - q) = 1 + 9 * t * 2 ^ (2 - 2 / t) := by
    dsimp [t]
    rw [show 18 / q = 9 * (2 / q) by ring, show 2 - 2 / (2 / q) = 2 - q by field_simp [hq_pos.ne']]
  rw [hrew_lhs, hrew_rhs]
  set y : ℝ := (t - 1) / t
  have hy0 : 0 ≤ y := div_nonneg (sub_nonneg.mpr ht1) ht_pos.le
  have hy_half : y ≤ 1 / 2 := by dsimp [y]; rw [div_le_iff₀ ht_pos]; linarith
  have h1_sub_y : 1 - y = 1 / t := by dsimp [y]; field_simp [ht_pos.ne']; ring
  have hgm := Real.geom_mean_le_arith_mean2_weighted (p₁ := 1) (p₂ := t * 2 ^ (2 - 2 / t))
    (show (0 : ℝ) ≤ 1 / 10 by norm_num) (show (0 : ℝ) ≤ 9 / 10 by norm_num)
    zero_le_one (mul_nonneg ht_pos.le (Real.rpow_nonneg zero_le_two _)) (by norm_num)
  simp only [Real.one_rpow, one_mul, mul_one] at hgm
  have hrhs_amgm : 10 * ((t * 2 ^ (2 - 2 / t)) ^ (9 / 10 : ℝ)) ≤
      1 + 9 * t * 2 ^ (2 - 2 / t) := by
    linarith [mul_le_mul_of_nonneg_left hgm (show (0 : ℝ) ≤ 10 by norm_num)]
  have hlhs_split : (1 + 9 / t) ^ t = 10 ^ t * (1 - (9 / 10) * y) ^ t := by
    have hbase : 1 + 9 / t = 10 * (1 - (9 / 10) * y) := by dsimp [y]; field_simp [ht_pos.ne']; ring
    rw [hbase, Real.mul_rpow (by norm_num) (by linarith)]
  have hx_bound := one_sub_le_exp_cubic (x := (9 / 10) * y) (by linarith) (by linarith)
  have hx_pow : (1 - (9 / 10) * y) ^ t ≤
      Real.exp (t * (-(9 / 10 * y) - ((9 / 10) * y) ^ 2 / 2 - ((9 / 10) * y) ^ 3 / 3)) :=
    (Real.rpow_le_rpow (by linarith) hx_bound ht_pos.le).trans_eq (by rw [← Real.exp_mul, mul_comm])
  have h10_pow : (10 : ℝ) ^ t = 10 * Real.exp ((t - 1) * Real.log 10) := by
    rw [show (10 : ℝ) ^ t = (10 : ℝ) ^ (1 + (t - 1)) by ring_nf, Real.rpow_add (by norm_num),
      Real.rpow_one, Real.rpow_def_of_pos (by norm_num), mul_comm (Real.log 10)]
  have hlhs_exp : (1 + 9 / t) ^ t ≤
      10 * Real.exp ((t - 1) *
        (Real.log 10 - 9 / 10 - (81 / 200) * y - (243 / 1000) * y ^ 2)) := by
    rw [hlhs_split, h10_pow, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hx_pow
      (Real.exp_pos _).le).trans_eq ?_) (by norm_num)
    rw [← Real.exp_add]; congr 1
    have hty : t * y = t - 1 := mul_div_cancel₀ _ ht_pos.ne'
    calc (t - 1) * Real.log 10 +
          t * (-(9 / 10 * y) - (9 / 10 * y) ^ 2 / 2 - (9 / 10 * y) ^ 3 / 3)
        = (t - 1) * Real.log 10 - (9 / 10) * (t * y) -
            (81 / 200) * (t * y) * y - (243 / 1000) * (t * y) * y ^ 2 := by ring
      _ = (t - 1) * (Real.log 10 - 9 / 10 - (81 / 200) * y - (243 / 1000) * y ^ 2) := by
            rw [hty]; ring
  have hy_bound := one_sub_le_exp_cubic hy0 (by linarith)
  rw [h1_sub_y] at hy_bound
  have ht_ge_exp : Real.exp (y + y ^ 2 / 2 + y ^ 3 / 3) ≤ t := by
    have hmul := mul_le_mul_of_nonneg_left hy_bound
      (mul_nonneg ht_pos.le (Real.exp_pos (y + y ^ 2 / 2 + y ^ 3 / 3)).le)
    have hl : t * Real.exp (y + y ^ 2 / 2 + y ^ 3 / 3) * (1 / t) =
        Real.exp (y + y ^ 2 / 2 + y ^ 3 / 3) := by field_simp [ht_pos.ne']
    have hr : t * Real.exp (y + y ^ 2 / 2 + y ^ 3 / 3) * Real.exp (-y - y ^ 2 / 2 - y ^ 3 / 3) =
        t := by
      rw [mul_assoc, ← Real.exp_add, show (y + y ^ 2 / 2 + y ^ 3 / 3) +
        (-y - y ^ 2 / 2 - y ^ 3 / 3) = 0 by ring, Real.exp_zero, mul_one]
    rwa [hl, hr] at hmul
  have hrhs_exp : 10 * Real.exp ((t - 1) * ((1 - y) *
      ((9 / 10) * (1 + y / 2 + y ^ 2 / 3) + (9 / 5) * Real.log 2))) ≤
      10 * ((t * 2 ^ (2 - 2 / t)) ^ (9 / 10 : ℝ)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [Real.mul_rpow ht_pos.le (Real.rpow_nonneg zero_le_two _), ← Real.rpow_mul zero_le_two]
    have ht9 : Real.exp ((9 / 10) * (y + y ^ 2 / 2 + y ^ 3 / 3)) ≤ t ^ (9 / 10 : ℝ) := by
      rw [mul_comm, Real.exp_mul]
      exact Real.rpow_le_rpow (Real.exp_pos _).le ht_ge_exp (by norm_num)
    have h2_eq : (2 : ℝ) ^ ((2 - 2 / t) * (9 / 10)) =
        Real.exp ((9 / 5) * y * Real.log 2) := by
      rw [Real.rpow_def_of_pos zero_lt_two]; congr 1
      have h2t : 2 - 2 / t = 2 * y := by dsimp [y]; field_simp [ht_pos.ne']
      rw [h2t]; ring
    rw [h2_eq]
    refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_right ht9 (Real.exp_pos _).le)
    rw [← Real.exp_add]; congr 1
    have hy_rel : y = (t - 1) * (1 - y) := by rw [h1_sub_y]; dsimp [y]; ring
    calc (t - 1) * ((1 - y) * ((9 / 10) * (1 + y / 2 + y ^ 2 / 3) + (9 / 5) * Real.log 2))
        = ((t - 1) * (1 - y)) *
            ((9 / 10) * (1 + y / 2 + y ^ 2 / 3) + (9 / 5) * Real.log 2) := by ring
      _ = y * ((9 / 10) * (1 + y / 2 + y ^ 2 / 3) + (9 / 5) * Real.log 2) := by rw [← hy_rel]
      _ = (9 / 10) * (y + y ^ 2 / 2 + y ^ 3 / 3) + (9 / 5) * y * Real.log 2 := by ring
  refine hlhs_exp.trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)).trans
    (hrhs_exp.trans hrhs_amgm))
  refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr ht1)
  have hlog10 := log_ten_le
  have hlog2 := log_two_gt_two_thirds
  have hy3 : y ^ 3 ≤ (1 / 8 : ℝ) := by
    have h1 : y ^ 3 ≤ (1 / 2 : ℝ) ^ 3 := pow_le_pow_left₀ hy0 hy_half 3
    norm_num at h1; exact h1
  nlinarith [sq_nonneg y]

private lemma two_rpow_mul_rpow_le_quad {q r : ℝ} (hq1 : 1 ≤ q) (hq2 : q ≤ 2) (hr0 : 0 ≤ r) :
    2 ^ (2 - q) * r ^ q ≤ (2 - q) / 2 + 2 ^ (2 - q) * r ^ 2 := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq1
  set u : ℝ := (2 - q) ^ 2 / q
  have hu0 : 0 ≤ u := div_nonneg (sq_nonneg _) hq_pos.le
  have hu_le : u ≤ 2 / q - 1 := by
    dsimp [u]
    rw [le_sub_iff_add_le, div_add_one hq_pos.ne', div_le_div_iff_of_pos_right hq_pos]
    nlinarith
  have hu1 : u ≤ 1 := hu_le.trans (by rw [sub_le_iff_le_add, div_le_iff₀ hq_pos]; linarith)
  have h2u : (2 : ℝ) ^ u ≤ 2 / q := by linarith [rpow_base_le_secant one_le_two hu0 hu1]
  have hbase_ge : (2 : ℝ) ^ (2 - q) ≤ ((2 / q) * 2 ^ (2 - q)) ^ (q / 2) := by
    have hmul : (2 : ℝ) ^ (u + (2 - q)) ≤ (2 / q) * 2 ^ (2 - q) := by
      rw [Real.rpow_add zero_lt_two]
      exact mul_le_mul_of_nonneg_right h2u (Real.rpow_nonneg zero_le_two _)
    have hp := Real.rpow_le_rpow (Real.rpow_nonneg zero_le_two _) hmul
      (by positivity : 0 ≤ q / 2)
    rwa [← Real.rpow_mul zero_le_two,
      show (u + (2 - q)) * (q / 2) = 2 - q by dsimp [u]; field_simp [hq_pos.ne']; ring] at hp
  have hgm := Real.geom_mean_le_arith_mean2_weighted (p₁ := (2 / q) * 2 ^ (2 - q) * r ^ 2) (p₂ := 1)
    (by positivity : 0 ≤ q / 2) (by linarith : 0 ≤ (2 - q) / 2)
    (by positivity) zero_le_one (by ring)
  simp only [Real.one_rpow, mul_one] at hgm
  have hlhs_gm : (((2 / q) * 2 ^ (2 - q) * r ^ 2) ^ (q / 2)) =
      ((2 / q) * 2 ^ (2 - q)) ^ (q / 2) * r ^ q := by
    rw [Real.mul_rpow (by positivity) (sq_nonneg r), ← Real.rpow_two r,
      ← Real.rpow_mul hr0, show 2 * (q / 2) = q by ring]
  have hrhs_gm : q / 2 * (2 / q * 2 ^ (2 - q) * r ^ 2) + (2 - q) / 2 =
      (2 - q) / 2 + 2 ^ (2 - q) * r ^ 2 := by field_simp [hq_pos.ne']; ring
  rw [hlhs_gm, hrhs_gm] at hgm
  exact (mul_le_mul_of_nonneg_right hbase_ge (Real.rpow_nonneg hr0 q)).trans hgm

private lemma subcase_large_r_ge_three_halves {q a r : ℝ} (hq_lo : 3 / 2 ≤ q) (hq2 : q ≤ 2)
    (ha0 : 0 ≤ a) (har : 3 * a ≤ r) (hr1 : r ≤ 1) :
    a ^ q + 2 ^ (2 - q) * r ^ q ≤ (q / 2) * a ^ 2 + (2 - q) / 2 + 2 ^ (2 - q) * r ^ 2 := by
  have hq_pos : 0 < q := by linarith
  have hr0 : 0 ≤ r := by linarith
  have ha_le_r3 : a ≤ r / 3 := by linarith
  have hr3_le_one : r / 3 ≤ 1 := by linarith
  have ha_mono : a ^ q - (q / 2) * a ^ 2 ≤ (r / 3) ^ q - (q / 2) * (r / 3) ^ 2 := by
    let g : ℝ → ℝ := fun x ↦ x ^ q - (q / 2) * x ^ 2
    let g' : ℝ → ℝ := fun x ↦ q * (x ^ (q - 1) - x)
    have hcont : ContinuousOn g (Set.Icc 0 1) :=
      (Real.continuous_rpow_const hq_pos.le).continuousOn.sub
        (continuousOn_const.mul (continuousOn_pow 2))
    have hderiv : ∀ x ∈ interior (Set.Icc (0 : ℝ) 1),
        HasDerivWithinAt g (g' x) (interior (Set.Icc 0 1)) x := fun x hx ↦ by
      rw [interior_Icc] at hx
      have hd := (Real.hasDerivAt_rpow_const (p := q) (Or.inl hx.1.ne')).fun_sub
        ((hasDerivAt_pow 2 x).const_mul (q / 2))
      rw [show q * x ^ (q - 1) - q / 2 * ((2 : ℕ) * x ^ (2 - 1)) = g' x by dsimp [g']; ring] at hd
      exact hd.hasDerivWithinAt
    have hd_nonneg : ∀ x ∈ interior (Set.Icc (0 : ℝ) 1), 0 ≤ g' x := fun x hx ↦ by
      rw [interior_Icc] at hx
      have hx_le := Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2.le (by linarith : q - 1 ≤ 1)
      rw [Real.rpow_one] at hx_le
      exact mul_nonneg hq_pos.le (sub_nonneg.mpr hx_le)
    have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1) hcont hderiv hd_nonneg
    exact hmono ⟨ha0, ha_le_r3.trans hr3_le_one⟩ ⟨by positivity, hr3_le_one⟩ ha_le_r3
  suffices hr3_bound : (3 ^ (-q) + 2 ^ (2 - q)) * r ^ q ≤
      (q / 18 + 2 ^ (2 - q)) * r ^ 2 + (2 - q) / 2 by
    have hr3_pow : (r / 3) ^ q = 3 ^ (-q) * r ^ q := by
      rw [div_eq_mul_inv, Real.mul_rpow hr0 (by norm_num), Real.inv_rpow (by norm_num),
        ← Real.rpow_neg (by norm_num), mul_comm]
    have hr3_sq : (q / 2) * (r / 3) ^ 2 = (q / 18) * r ^ 2 := by ring
    linarith
  set u : ℝ := (2 - q) / q
  have hu0 : 0 ≤ u := div_nonneg (by linarith) hq_pos.le
  have hu_third : u ≤ 1 / 3 := by
    dsimp [u]; rw [div_le_iff₀ hq_pos]; linarith
  have h2q : 2 / q = 1 + u := by dsimp [u]; field_simp [hq_pos.ne']; ring
  have hconv := convexOn_rpow (p := 2 / q) (by rw [h2q]; linarith)
  have hcomb : (3 : ℝ) ^ (-q) + 2 ^ (2 - q) =
      (1 / 10 : ℝ) * (10 * 3 ^ (-q)) + (9 / 10 : ℝ) * ((10 / 9) * 2 ^ (2 - q)) := by ring
  have hj := hconv.2 (Set.mem_Ici.mpr (by positivity : (0 : ℝ) ≤ 10 * 3 ^ (-q)))
    (Set.mem_Ici.mpr (by positivity : (0 : ℝ) ≤ (10 / 9) * 2 ^ (2 - q)))
    (show (0 : ℝ) ≤ 1 / 10 by norm_num) (show (0 : ℝ) ≤ 9 / 10 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hj
  rw [← hcomb] at hj
  have hterm1 : (1 / 10 : ℝ) * (10 * 3 ^ (-q)) ^ (2 / q) ≤ 1 / 9 + (7 / 18) * u := by
    have heq : (1 / 10 : ℝ) * (10 * 3 ^ (-q)) ^ (2 / q) = (1 / 9) * (10 : ℝ) ^ u := by
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg (by norm_num) _),
        ← Real.rpow_mul (by norm_num), show -q * (2 / q) = (-2 : ℝ) by field_simp [hq_pos.ne'],
        h2q, Real.rpow_add (by norm_num), Real.rpow_one]
      have h3 : (3 : ℝ) ^ (-2 : ℝ) = 1 / 9 := by norm_num
      rw [h3]; ring
    rw [heq]
    have h10_le : (10 : ℝ) ≤ (13 / 6 : ℝ) ^ (3 : ℝ) := by norm_num
    have h10u : (10 : ℝ) ^ u ≤ (13 / 6 : ℝ) ^ (3 * u) := by
      refine (Real.rpow_le_rpow (by norm_num) h10_le hu0).trans_eq ?_
      rw [← Real.rpow_mul (by norm_num)]
    have hsec := rpow_base_le_secant (a := 13 / 6) (u := 3 * u) (by norm_num)
      (by linarith) (by linarith)
    linarith
  have hterm2 : (9 / 10 : ℝ) * ((10 / 9) * 2 ^ (2 - q)) ^ (2 / q) ≤
      2 ^ (2 - q) * (1 + (3 / 5) * u) := by
    have hbase_pos : (0 : ℝ) < (10 / 9) * 2 ^ (2 - q) := by positivity
    have heq : (9 / 10 : ℝ) * ((10 / 9) * 2 ^ (2 - q)) ^ (2 / q) =
        2 ^ (2 - q) * ((10 / 9) * 2 ^ (2 - q)) ^ u := by
      rw [h2q, Real.rpow_add hbase_pos, Real.rpow_one]; ring
    rw [heq]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg zero_le_two _)
    have h2_half : (2 : ℝ) ^ (2 - q) ≤ 2 ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    have h53_sq : ((10 / 9 : ℝ) * 2 ^ (1 / 2 : ℝ)) ^ (2 : ℝ) ≤ (5 / 3 : ℝ) ^ (2 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg zero_le_two _),
        ← Real.rpow_mul zero_le_two]
      norm_num
    have hbase_le_53 : (10 / 9 : ℝ) * 2 ^ (2 - q) ≤ 5 / 3 := by
      have h1 : (10 / 9 : ℝ) * 2 ^ (1 / 2 : ℝ) ≤ 5 / 3 := by
        have hp := Real.rpow_le_rpow (by positivity) h53_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)
        simpa only [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (10 / 9) * 2 ^ (1 / 2 : ℝ)),
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5 / 3),
          show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one] using hp
      linarith
    have h53_cube : (5 / 3 : ℝ) ≤ (6 / 5 : ℝ) ^ (3 : ℝ) := by norm_num
    have hbu : ((10 / 9 : ℝ) * 2 ^ (2 - q)) ^ u ≤ (6 / 5 : ℝ) ^ (3 * u) := by
      refine (Real.rpow_le_rpow hbase_pos.le (hbase_le_53.trans h53_cube) hu0).trans_eq ?_
      rw [← Real.rpow_mul (by norm_num)]
    have hsec := rpow_base_le_secant (a := 6 / 5) (u := 3 * u) (by norm_num)
      (by linarith) (by linarith)
    linarith
  have h1_le_2 : (1 : ℝ) ≤ 2 ^ (2 - q) := Real.one_le_rpow one_le_two (by linarith)
  have hcoef_2q : (3 ^ (-q) + 2 ^ (2 - q)) ^ (2 / q) ≤ 1 / 9 + (2 / q) * 2 ^ (2 - q) := by
    calc (3 ^ (-q) + 2 ^ (2 - q)) ^ (2 / q)
        ≤ (1 / 10 : ℝ) * (10 * 3 ^ (-q)) ^ (2 / q) +
            (9 / 10 : ℝ) * ((10 / 9) * 2 ^ (2 - q)) ^ (2 / q) := hj
      _ ≤ (1 / 9 + (7 / 18) * u) + 2 ^ (2 - q) * (1 + (3 / 5) * u) :=
            add_le_add hterm1 hterm2
      _ ≤ 1 / 9 + (1 + u) * 2 ^ (2 - q) := by
            nlinarith [mul_le_mul_of_nonneg_left h1_le_2 hu0]
      _ = 1 / 9 + (2 / q) * 2 ^ (2 - q) := by rw [h2q]
  have hcoef_q2 : 3 ^ (-q) + 2 ^ (2 - q) ≤ (1 / 9 + (2 / q) * 2 ^ (2 - q)) ^ (q / 2) := by
    have hp := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hcoef_2q
      (by positivity : 0 ≤ q / 2)
    rwa [← Real.rpow_mul (by positivity), show (2 / q) * (q / 2) = 1 by field_simp [hq_pos.ne'],
      Real.rpow_one] at hp
  have hgm := Real.geom_mean_le_arith_mean2_weighted
    (p₁ := (1 / 9 + (2 / q) * 2 ^ (2 - q)) * r ^ 2) (p₂ := 1)
    (by positivity : 0 ≤ q / 2) (by linarith : 0 ≤ (2 - q) / 2)
    (by positivity) zero_le_one (by ring)
  simp only [Real.one_rpow, mul_one] at hgm
  have hlhs_gm : (((1 / 9 + (2 / q) * 2 ^ (2 - q)) * r ^ 2) ^ (q / 2)) =
      (1 / 9 + (2 / q) * 2 ^ (2 - q)) ^ (q / 2) * r ^ q := by
    rw [Real.mul_rpow (by positivity) (sq_nonneg r), ← Real.rpow_two r,
      ← Real.rpow_mul hr0, show 2 * (q / 2) = q by ring]
  have hrhs_gm : q / 2 * ((1 / 9 + 2 / q * 2 ^ (2 - q)) * r ^ 2) + (2 - q) / 2 =
      (q / 18 + 2 ^ (2 - q)) * r ^ 2 + (2 - q) / 2 := by
    field_simp [hq_pos.ne']; ring
  rw [hlhs_gm, hrhs_gm] at hgm
  exact (mul_le_mul_of_nonneg_right hcoef_q2 (Real.rpow_nonneg hr0 q)).trans hgm

private lemma rpow_sub_one_add_mul_le_strong {q x : ℝ} (hq1 : 1 ≤ q) (hq_hi : q ≤ 3 / 2)
    (hx2 : 2 ≤ x) :
    (x - 1) ^ q + q * x ≤ 2 ^ (2 - q) * x ^ q := by
  let ψ : ℝ → ℝ := fun z ↦ 2 ^ (2 - q) * z ^ q - (z - 1) ^ q - q * z
  let ψ' : ℝ → ℝ := fun z ↦ q * (2 ^ (2 - q) * z ^ (q - 1) - (z - 1) ^ (q - 1) - 1)
  have hcont : ContinuousOn ψ (Set.Ici 2) := by
    refine ContinuousOn.sub (ContinuousOn.sub ?_ ?_) (continuousOn_const.mul continuousOn_id)
    · exact continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun z hz ↦
        Or.inl (by linarith [Set.mem_Ici.mp hz]))
    · exact ContinuousOn.rpow_const (continuousOn_id.sub continuousOn_const) fun z hz ↦
        Or.inl (by linarith [Set.mem_Ici.mp hz])
  have hderiv : ∀ z ∈ interior (Set.Ici (2 : ℝ)),
      HasDerivWithinAt ψ (ψ' z) (interior (Set.Ici 2)) z := by
    intro z hz
    rw [interior_Ici] at hz
    have hz_pos : (0 : ℝ) < z := by linarith [Set.mem_Ioi.mp hz]
    have hz1_pos : (0 : ℝ) < z - 1 := by linarith [Set.mem_Ioi.mp hz]
    have hd1 := (Real.hasDerivAt_rpow_const (p := q) (Or.inl hz_pos.ne')).const_mul (2 ^ (2 - q))
    have hd2 := (Real.hasDerivAt_rpow_const (p := q) (Or.inl hz1_pos.ne')).comp z
      ((hasDerivAt_id z).sub_const 1)
    have hd3 := (hasDerivAt_id z).const_mul q
    have hd := (hd1.fun_sub hd2).fun_sub hd3
    have hval : 2 ^ (2 - q) * (q * z ^ (q - 1)) - q * (z - 1) ^ (q - 1) * 1 - q * 1 = ψ' z := by
      dsimp [ψ']; ring
    rw [hval] at hd
    exact hd.hasDerivWithinAt
  have hd_nonneg : ∀ z ∈ interior (Set.Ici (2 : ℝ)), 0 ≤ ψ' z := by
    intro z hz
    rw [interior_Ici] at hz
    have hz2 : (2 : ℝ) < z := Set.mem_Ioi.mp hz
    have hconc := Real.concaveOn_rpow (by linarith : 0 ≤ q - 1) (by linarith : q - 1 ≤ 1)
    have hj := hconc.2 (Set.mem_Ici.mpr (by linarith : 0 ≤ z - 1))
      (Set.mem_Ici.mpr zero_le_one) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    simp only [smul_eq_mul, Real.one_rpow, mul_one] at hj
    have hmid : 1 / 2 * (z - 1) + 1 / 2 = z / 2 := by ring
    rw [hmid, Real.div_rpow (by linarith) zero_le_two] at hj
    have hmul2 := mul_le_mul_of_nonneg_left hj zero_le_two
    have hrhs_eq : 2 * (z ^ (q - 1) / 2 ^ (q - 1)) = 2 ^ (2 - q) * z ^ (q - 1) := by
      have h2pow : (2 : ℝ) ^ (2 - q) * 2 ^ (q - 1) = 2 := by
        rw [← Real.rpow_add zero_lt_two, show (2 - q) + (q - 1) = (1 : ℝ) by ring, Real.rpow_one]
      have h2ne : (2 : ℝ) ^ (q - 1) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
      calc 2 * (z ^ (q - 1) / 2 ^ (q - 1))
          = (2 ^ (2 - q) * 2 ^ (q - 1)) * (z ^ (q - 1) / 2 ^ (q - 1)) := by rw [h2pow]
        _ = 2 ^ (2 - q) * z ^ (q - 1) := by field_simp [h2ne]
    rw [hrhs_eq] at hmul2
    exact mul_nonneg (by linarith) (by linarith)
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 2) hcont hderiv hd_nonneg
  have hψ2 : 0 ≤ ψ 2 := by
    dsimp [ψ]
    have h2q : (2 : ℝ) ^ (2 - q) * 2 ^ q = 4 := by
      rw [← Real.rpow_add zero_lt_two, show (2 - q) + q = (2 : ℝ) by ring]; norm_num
    have h1q : (2 - 1 : ℝ) ^ q = 1 := by norm_num
    linarith
  have hψx : 0 ≤ ψ x := hψ2.trans (hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx2) hx2)
  dsimp [ψ] at hψx
  linarith

/-- Mixed `(q, p)`-moment expansion inequality in any real inner product space `E` for
`1 ≤ q ≤ p ≤ 2`: bounds `‖u + v‖ ^ q` in terms of `‖u‖ ^ 2`, `‖v‖ ^ p`, the additive constant
`(2 - q) / 2`, and `q * ‖u‖ ^ (q - 2) * ⟪u, v⟫_ℝ` without losing the `p`-th moment exponent when
`‖v‖ < 1` (valid at `u = 0` since `⟪0, v⟫_ℝ = 0`). -/
theorem hilbert_norm_add_rpow_le_mixed {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {q p : ℝ} (hq1 : 1 ≤ q) (hqp : q ≤ p) (hp2 : p ≤ 2) (u v : E) :
    ‖u + v‖ ^ q ≤
      (q / 2) * ‖u‖ ^ 2 + (2 - q) / 2 + 2 ^ (2 - q) * ‖v‖ ^ p +
        q * ‖u‖ ^ (q - 2) * ⟪u, v⟫_ℝ := by
  classical
  have h_ite : ⟪if u = 0 then (0 : E) else (q * ‖u‖ ^ (q - 2)) • u, v⟫_ℝ =
      q * ‖u‖ ^ (q - 2) * ⟪u, v⟫_ℝ := by
    split_ifs with hu0
    · rw [hu0, inner_zero_left, mul_zero]
    · rw [real_inner_smul_left]
  rw [← h_ite]
  have hq2 : q ≤ 2 := hqp.trans hp2
  have hq_pos : 0 < q := zero_lt_one.trans_le hq1
  set a : ℝ := ‖u‖
  set r : ℝ := ‖v‖
  have ha0 : 0 ≤ a := norm_nonneg u
  have hr0 : 0 ≤ r := norm_nonneg v
  have hyoung_a : a ^ q ≤ (q / 2) * a ^ 2 + (2 - q) / 2 := by
    have h := rpow_one_add_le_sq (r := a) (ν := q - 1) ha0 (by linarith) (by linarith)
    ring_nf at h ⊢
    exact h
  by_cases hr1 : 1 ≤ r
  · have hunif := hilbert_norm_add_rpow_le_unified hq1 hq2 u v
    have hr_qp : r ^ q ≤ r ^ p := Real.rpow_le_rpow_of_exponent_le hr1 hqp
    have hscaled := mul_le_mul_of_nonneg_left hr_qp (Real.rpow_nonneg zero_le_two (2 - q))
    linarith
  · have hr_le_one : r ≤ 1 := le_of_not_ge hr1
    rcases hr0.eq_or_lt with hr_eq | hr_pos
    · have hv0 : v = 0 := norm_eq_zero.mp hr_eq.symm
      rw [hv0, add_zero, ← hr_eq, Real.zero_rpow (by linarith : p ≠ 0), mul_zero, add_zero,
        inner_zero_right, add_zero]
      exact hyoung_a
    · have hr2_le_rp : r ^ 2 ≤ r ^ p := by
        rw [← Real.rpow_two r]
        exact Real.rpow_le_rpow_of_exponent_ge hr_pos hr_le_one hp2
      suffices hp2_case : ‖u + v‖ ^ q ≤
          (q / 2) * a ^ 2 + (2 - q) / 2 + 2 ^ (2 - q) * r ^ 2 +
            ⟪if u = 0 then 0 else (q * a ^ (q - 2)) • u, v⟫_ℝ by
        have hscaled := mul_le_mul_of_nonneg_left hr2_le_rp (Real.rpow_nonneg zero_le_two (2 - q))
        linarith
      by_cases hr_3a : r ≤ 3 * a
      · have ha_pos : 0 < a := by linarith
        have hu_ne : u ≠ 0 := norm_pos_iff.mp ha_pos
        simp only [hu_ne, ↓reduceIte, real_inner_smul_left]
        have hsq : ‖u + v‖ ^ 2 = a ^ 2 + 2 * ⟪u, v⟫_ℝ + r ^ 2 := norm_add_sq_real u v
        have ht_nn : 0 ≤ a ^ 2 + 2 * ⟪u, v⟫_ℝ + r ^ 2 := by rw [← hsq]; exact sq_nonneg _
        have htan := rpow_le_tangent_aux ht_nn (sq_pos_of_pos ha_pos)
          (q := q / 2) (by positivity) (by linarith)
        have hlhs_eq : ‖u + v‖ ^ q = (a ^ 2 + 2 * ⟪u, v⟫_ℝ + r ^ 2) ^ (q / 2) := by
          rw [← hsq, ← Real.rpow_two ‖u + v‖, ← Real.rpow_mul (norm_nonneg _)]
          congr 1; ring
        have ha2_q : (a ^ 2) ^ (q / 2) = a ^ q := by
          rw [← Real.rpow_two a, ← Real.rpow_mul ha_pos.le, show 2 * (q / 2) = q by ring]
        have ha2_qm1 : (a ^ 2) ^ (q / 2 - 1) = a ^ (q - 2) := by
          rw [← Real.rpow_two a, ← Real.rpow_mul ha_pos.le, show 2 * (q / 2 - 1) = q - 2 by ring]
        rw [ha2_q, ha2_qm1, show a ^ 2 + 2 * ⟪u, v⟫_ℝ + r ^ 2 - a ^ 2 =
          2 * ⟪u, v⟫_ℝ + r ^ 2 by ring] at htan
        rw [hlhs_eq]
        suffices hquad : a ^ q + (q / 2) * a ^ (q - 2) * r ^ 2 ≤
            (q / 2) * a ^ 2 + (2 - q) / 2 + 2 ^ (2 - q) * r ^ 2 by linarith
        set θ : ℝ := r ^ 2 / (9 * a ^ 2)
        have hθ0 : 0 ≤ θ := by positivity
        have hθ1 : θ ≤ 1 := by
          dsimp [θ]
          rw [div_le_one (by positivity)]
          nlinarith
        have hr2_eq : r ^ 2 = θ * (9 * a ^ 2) := by
          dsimp [θ]; exact (div_mul_cancel₀ _ (by positivity)).symm
        have hend9 : (1 + 9 * q / 2) * a ^ q ≤
            (q / 2 + 9 * 2 ^ (2 - q)) * a ^ 2 + (2 - q) / 2 := by
          have hc := one_add_nine_half_le hq1 hq2
          have hgm := Real.geom_mean_le_arith_mean2_weighted
            (p₁ := (1 + (18 / q) * 2 ^ (2 - q)) * a ^ 2) (p₂ := 1)
            (by positivity : 0 ≤ q / 2) (by linarith : 0 ≤ (2 - q) / 2)
            (by positivity) zero_le_one (by ring)
          simp only [Real.one_rpow, mul_one] at hgm
          have hlhs_gm : (((1 + (18 / q) * 2 ^ (2 - q)) * a ^ 2) ^ (q / 2)) =
              (1 + (18 / q) * 2 ^ (2 - q)) ^ (q / 2) * a ^ q := by
            rw [Real.mul_rpow (by positivity) (sq_nonneg a), ← Real.rpow_two a,
              ← Real.rpow_mul ha_pos.le, show 2 * (q / 2) = q by ring]
          have hrhs_gm : q / 2 * ((1 + 18 / q * 2 ^ (2 - q)) * a ^ 2) + (2 - q) / 2 =
              (q / 2 + 9 * 2 ^ (2 - q)) * a ^ 2 + (2 - q) / 2 := by
            field_simp [hq_pos.ne']; ring
          rw [hlhs_gm, hrhs_gm] at hgm
          exact (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg ha_pos.le q)).trans hgm
        have ha_q2_mul : a ^ (q - 2) * a ^ 2 = a ^ q := by
          rw [← Real.rpow_two a, ← Real.rpow_add ha_pos, show q - 2 + 2 = q by ring]
        rw [hr2_eq]
        have hlhs_comb : a ^ q + (q / 2) * a ^ (q - 2) * (θ * (9 * a ^ 2)) =
            (1 - θ) * a ^ q + θ * ((1 + 9 * q / 2) * a ^ q) := by
          calc a ^ q + (q / 2) * a ^ (q - 2) * (θ * (9 * a ^ 2))
              = a ^ q + (9 * q / 2) * θ * (a ^ (q - 2) * a ^ 2) := by ring
            _ = (1 - θ) * a ^ q + θ * ((1 + 9 * q / 2) * a ^ q) := by
                  rw [ha_q2_mul]; ring
        have hrhs_comb : (q / 2) * a ^ 2 + (2 - q) / 2 + 2 ^ (2 - q) * (θ * (9 * a ^ 2)) =
            (1 - θ) * ((q / 2) * a ^ 2 + (2 - q) / 2) +
              θ * ((q / 2 + 9 * 2 ^ (2 - q)) * a ^ 2 + (2 - q) / 2) := by ring
        rw [hlhs_comb, hrhs_comb]
        exact add_le_add (mul_le_mul_of_nonneg_left hyoung_a (sub_nonneg.mpr hθ1))
          (mul_le_mul_of_nonneg_left hend9 hθ0)
      · have h3a_lt : 3 * a < r := lt_of_not_ge hr_3a
        by_cases hq_32 : 3 / 2 ≤ q
        · have hunif := hilbert_norm_add_rpow_le_unified hq1 hq2 u v
          have hsub := subcase_large_r_ge_three_halves hq_32 hq2 ha0 h3a_lt.le hr_le_one
          linarith
        · have hq_le_32 : q ≤ 3 / 2 := le_of_not_ge hq_32
          have hr_quad := two_rpow_mul_rpow_le_quad hq1 hq2 hr0
          by_cases hu0 : u = 0
          · simp only [hu0, ↓reduceIte, zero_add, inner_zero_left, add_zero]
            have ha_zero : a = 0 := by simp [a, hu0]
            rw [ha_zero]
            have h1_le_2 : (1 : ℝ) ≤ 2 ^ (2 - q) := Real.one_le_rpow one_le_two (by linarith)
            have hrq_le : r ^ q ≤ 2 ^ (2 - q) * r ^ q := by
              simpa only [one_mul] using
                mul_le_mul_of_nonneg_right h1_le_2 (Real.rpow_nonneg hr0 q)
            linarith
          · simp only [hu0, ↓reduceIte, real_inner_smul_left]
            have ha_pos : 0 < a := norm_pos_iff.mpr hu0
            let x : E := a⁻¹ • u
            let y : E := a⁻¹ • v
            have hx_norm : ‖x‖ = 1 := by
              dsimp [x]
              rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha_pos.le),
                inv_mul_cancel₀ ha_pos.ne']
            set rx : ℝ := ‖y‖
            have hrx_eq : rx = r / a := by
              dsimp [rx, y]
              rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha_pos.le), div_eq_inv_mul]
            have hrx2 : 2 ≤ rx := by
              rw [hrx_eq, le_div_iff₀ ha_pos]; linarith
            have hrx1_pos : 0 < rx - 1 := by linarith
            have hsq : ‖x + y‖ ^ 2 = 1 + 2 * ⟪x, y⟫_ℝ + rx ^ 2 := by
              rw [norm_add_sq_real, hx_norm]; ring
            have ht_nn : 0 ≤ 1 + 2 * ⟪x, y⟫_ℝ + rx ^ 2 := by rw [← hsq]; exact sq_nonneg _
            have htan := rpow_le_tangent_aux ht_nn (sq_pos_of_pos hrx1_pos)
              (q := q / 2) (by positivity) (by linarith)
            have hlhs_xy : ‖x + y‖ ^ q = (1 + 2 * ⟪x, y⟫_ℝ + rx ^ 2) ^ (q / 2) := by
              rw [← hsq, ← Real.rpow_two ‖x + y‖, ← Real.rpow_mul (norm_nonneg _)]
              congr 1; ring
            have ht0_q : ((rx - 1) ^ 2) ^ (q / 2) = (rx - 1) ^ q := by
              rw [← Real.rpow_two (rx - 1), ← Real.rpow_mul hrx1_pos.le,
                show 2 * (q / 2) = q by ring]
            have ht0_qm1 : ((rx - 1) ^ 2) ^ (q / 2 - 1) = (rx - 1) ^ (q - 2) := by
              rw [← Real.rpow_two (rx - 1), ← Real.rpow_mul hrx1_pos.le,
                show 2 * (q / 2 - 1) = q - 2 by ring]
            rw [ht0_q, ht0_qm1, show 1 + 2 * ⟪x, y⟫_ℝ + rx ^ 2 - (rx - 1) ^ 2 =
              2 * (⟪x, y⟫_ℝ + rx) by ring] at htan
            have hcs : -rx ≤ ⟪x, y⟫_ℝ := by
              have habs : |⟪x, y⟫_ℝ| ≤ 1 * rx := by
                rw [← hx_norm]; exact abs_real_inner_le_norm x y
              linarith [neg_abs_le ⟪x, y⟫_ℝ]
            have hrx1_pow_le : (rx - 1) ^ (q - 2) ≤ 1 := by
              have h1_le : 1 ≤ (rx - 1) ^ (2 - q) := Real.one_le_rpow (by linarith) (by linarith)
              have hinv : ((rx - 1) ^ (2 - q))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1_le
              rwa [← Real.rpow_neg hrx1_pos.le, show -(2 - q) = q - 2 by ring] at hinv
            have hlin_le : q / 2 * (rx - 1) ^ (q - 2) * (2 * (⟪x, y⟫_ℝ + rx)) ≤
                q * ⟪x, y⟫_ℝ + q * rx := by
              have h1 : q / 2 * (rx - 1) ^ (q - 2) * (2 * (⟪x, y⟫_ℝ + rx)) =
                  q * (⟪x, y⟫_ℝ + rx) * (rx - 1) ^ (q - 2) := by ring
              have h2 := mul_le_mul_of_nonneg_left hrx1_pow_le
                (mul_nonneg hq_pos.le (by linarith : 0 ≤ ⟪x, y⟫_ℝ + rx))
              linarith
            have htail := rpow_sub_one_add_mul_le_strong hq1 hq_le_32 hrx2
            have hunit_strong : ‖x + y‖ ^ q ≤ 2 ^ (2 - q) * rx ^ q + q * ⟪x, y⟫_ℝ := by
              rw [hlhs_xy]; linarith
            have hmul_aq := mul_le_mul_of_nonneg_left hunit_strong (Real.rpow_nonneg ha_pos.le q)
            have hlhs_scale : a ^ q * ‖x + y‖ ^ q = ‖u + v‖ ^ q := by
              have hxy : x + y = a⁻¹ • (u + v) := (smul_add a⁻¹ u v).symm
              rw [hxy, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha_pos.le),
                Real.mul_rpow (inv_nonneg.mpr ha_pos.le) (norm_nonneg _),
                Real.inv_rpow ha_pos.le, ← mul_assoc,
                mul_inv_cancel₀ (Real.rpow_pos_of_pos ha_pos q).ne', one_mul]
            have hrx_scale : a ^ q * rx ^ q = r ^ q := by
              rw [hrx_eq, div_eq_inv_mul, Real.mul_rpow (inv_nonneg.mpr ha_pos.le) hr0,
                Real.inv_rpow ha_pos.le, ← mul_assoc,
                mul_inv_cancel₀ (Real.rpow_pos_of_pos ha_pos q).ne', one_mul]
            have hinner_scale : a ^ q * (q * ⟪x, y⟫_ℝ) = q * a ^ (q - 2) * ⟪u, v⟫_ℝ := by
              dsimp [x, y]
              rw [real_inner_smul_left, real_inner_smul_right]
              have ha_split : a ^ q * (a⁻¹ * a⁻¹) = a ^ (q - 2) := by
                have ha2 : a ^ (q - 2) * a ^ (2 : ℝ) = a ^ q := by
                  rw [← Real.rpow_add ha_pos, show q - 2 + 2 = q by ring]
                rw [Real.rpow_two] at ha2
                rw [← ha2]; field_simp [ha_pos.ne']
              calc a ^ q * (q * (a⁻¹ * (a⁻¹ * ⟪u, v⟫_ℝ)))
                  = q * (a ^ q * (a⁻¹ * a⁻¹)) * ⟪u, v⟫_ℝ := by ring
                _ = q * a ^ (q - 2) * ⟪u, v⟫_ℝ := by rw [ha_split]
            have hstrong : ‖u + v‖ ^ q ≤ 2 ^ (2 - q) * r ^ q + q * a ^ (q - 2) * ⟪u, v⟫_ℝ := by
              calc ‖u + v‖ ^ q
                  = a ^ q * ‖x + y‖ ^ q := hlhs_scale.symm
                _ ≤ a ^ q * (2 ^ (2 - q) * rx ^ q + q * ⟪x, y⟫_ℝ) := hmul_aq
                _ = 2 ^ (2 - q) * (a ^ q * rx ^ q) + a ^ q * (q * ⟪x, y⟫_ℝ) := by ring
                _ = 2 ^ (2 - q) * r ^ q + q * a ^ (q - 2) * ⟪u, v⟫_ℝ := by
                      rw [hrx_scale, hinner_scale]
            have hqa2_nn : 0 ≤ (q / 2) * a ^ 2 := by positivity
            linarith

end HilbertMixedMoment

/-! ### Automatic trajectory integrability and Lemma 3.1 -/

section SgdDescentProperty

private def frobeniusInnerCLM {m n : Type*} [Fintype m] [Fintype n] :
    Matrix m n ℝ →L[ℝ] Matrix m n ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun A ↦
        { toFun := fun B ↦ ⟪A, B⟫_ℝ
          map_add' := fun B₁ B₂ ↦ inner_add_right A B₁ B₂
          map_smul' := fun c B ↦ by
            simp only [RingHom.id_apply, smul_eq_mul, frobenius_inner_smul_right] }
      map_add' := fun A₁ A₂ ↦ by
        ext B
        exact inner_add_left A₁ A₂ B
      map_smul' := fun c A ↦ by
        ext B
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          smul_eq_mul, frobenius_inner_smul_left] }
    1 (fun A B ↦ by
      rw [Real.norm_eq_abs, one_mul]
      exact abs_real_inner_le_norm A B)

private lemma frobeniusInnerCLM_apply {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) : frobeniusInnerCLM A B = ⟪A, B⟫_ℝ := rfl

private lemma rpow_le_one_add_rpow_of_le_exp {r q p : ℝ} (hr : 0 ≤ r) (hq : 0 ≤ q) (hqp : q ≤ p) :
    r ^ q ≤ 1 + r ^ p := by
  by_cases hr1 : r ≤ 1
  · linarith [Real.rpow_le_one hr hr1 hq, Real.rpow_nonneg hr p]
  · linarith [Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hr1) hqp]

private lemma norm_add_rpow_le_two_mul {E : Type*} [SeminormedAddCommGroup E]
    {q : ℝ} (hq0 : 0 ≤ q) (u v : E) :
    ‖u + v‖ ^ q ≤ 2 ^ q * (‖u‖ ^ q + ‖v‖ ^ q) := by
  rcases le_total ‖u‖ ‖v‖ with huv | hvu
  · have h2 := Real.rpow_le_rpow (norm_nonneg _)
      (by linarith [norm_add_le u v] : ‖u + v‖ ≤ 2 * ‖v‖) hq0
    rw [Real.mul_rpow zero_le_two (norm_nonneg _)] at h2
    linarith [mul_nonneg (Real.rpow_nonneg zero_le_two q) (Real.rpow_nonneg (norm_nonneg u) q)]
  · have h2 := Real.rpow_le_rpow (norm_nonneg _)
      (by linarith [norm_add_le u v] : ‖u + v‖ ≤ 2 * ‖u‖) hq0
    rw [Real.mul_rpow zero_le_two (norm_nonneg _)] at h2
    linarith [mul_nonneg (Real.rpow_nonneg zero_le_two q) (Real.rpow_nonneg (norm_nonneg v) q)]

private def subgradPhi {m n : Type*} [Fintype m] [Fintype n] (q : ℝ)
    (M : Matrix m n ℝ) : Matrix m n ℝ :=
  (q * ‖M‖ ^ (q - 2)) • M

private lemma measurable_subgradPhi {m n : Type*} [Fintype m] [Fintype n] (q : ℝ) :
    Measurable (subgradPhi (m := m) (n := n) q) := by
  have hcoef_m : Measurable (fun M : Matrix m n ℝ ↦ q * ‖M‖ ^ (q - 2)) :=
    measurable_const.mul
      (((stronglyMeasurable_of_measurable_matrix measurable_id).norm.measurable).pow_const (q - 2))
  exact Measurable.of_eval_matrix _ fun _ _ ↦ hcoef_m.mul Matrix.measurable_apply

private lemma norm_subgradPhi {m n : Type*} [Fintype m] [Fintype n] {q : ℝ} (hq : 1 < q)
    (M : Matrix m n ℝ) : ‖subgradPhi q M‖ = q * ‖M‖ ^ (q - 1) := by
  dsimp only [subgradPhi]
  by_cases hM : M = 0
  · rw [hM, smul_zero, norm_zero, Real.zero_rpow (by linarith : q - 1 ≠ 0), mul_zero]
  · have hM_pos : 0 < ‖M‖ := norm_pos_iff.mpr hM
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc]; congr 1
    simpa only [Real.rpow_one] using
      (Real.rpow_add hM_pos (q - 2) 1).symm.trans (by congr 1; ring)

variable {m n Ω Ξ : Type*} [Fintype m] [Fintype n]

private lemma integrable_and_condExp_inner_past_zero {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {p σ : ℝ} {b : ℕ → ℕ}
    {gradF : Matrix m n ℝ → Matrix m n ℝ} {g : Ξ → Matrix m n ℝ → Matrix m n ℝ}
    {W : ℕ → Ω → Matrix m n ℝ} {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ}
    (hP : StochasticBatchProcess μ ℱ p σ b gradF g W ξ) (t : ℕ)
    {U : Ω → Matrix m n ℝ} (hU_meas : Measurable[pastSigma ℱ t] U) (hU_int : Integrable U μ) :
    Integrable (fun ω ↦
        ⟪U ω, miniBatchGrad (b t) g (ξ t ω) (W t ω) - gradF (W t ω)⟫_ℝ) μ ∧
      μ[fun ω ↦ ⟪U ω, miniBatchGrad (b t) g (ξ t ω) (W t ω) - gradF (W t ω)⟫_ℝ |
          pastSigma ℱ t] =ᵐ[μ] 0 := by
  have _ : IsProbabilityMeasure μ := hP.isProb
  let α := Matrix m n ℝ × Matrix m n ℝ
  let X : Ω → α := fun ω ↦ (U ω, W t ω)
  have hX_meas : Measurable[pastSigma ℱ t] X := hU_meas.prodMk (hP.measurable_W_past t)
  have hX_amb : Measurable X := hX_meas.mono (pastSigma_le ℱ t) le_rfl
  let φ : α × (Fin (b t) → Ξ) → ℝ :=
    fun q ↦ ⟪q.1.1, miniBatchGrad (b t) g q.2 q.1.2 - gradF q.1.2⟫_ℝ
  have hφ_sm : StronglyMeasurable φ := by
    have hm11 : Measurable (fun q : α × (Fin (b t) → Ξ) ↦ q.1.1) :=
      measurable_fst.comp measurable_fst
    have hm12 : Measurable (fun q : α × (Fin (b t) → Ξ) ↦ q.1.2) :=
      measurable_snd.comp measurable_fst
    have hmb_meas : Measurable (fun q : α × (Fin (b t) → Ξ) ↦
        miniBatchGrad (b t) g q.2 q.1.2 - gradF q.1.2) := by
      refine Measurable.of_eval_matrix _ fun a b' ↦ ?_
      have heq : (fun q : α × (Fin (b t) → Ξ) ↦
          (miniBatchGrad (b t) g q.2 q.1.2 - gradF q.1.2) a b') =
          fun q ↦ (b t : ℝ)⁻¹ * (∑ i : Fin (b t), g (q.2 i) q.1.2 a b') - gradF q.1.2 a b' := by
        ext q; simp [miniBatchGrad_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply,
          smul_eq_mul]
      rw [heq]
      refine (measurable_const.mul (Finset.measurable_fun_sum _ fun i _ ↦ ?_)).sub
        ((hP.continuous_gradF.measurable.comp hm12).eval_matrix)
      exact (hP.measurable_g_uncurry.comp (((measurable_pi_apply i).comp measurable_snd).prodMk
        hm12)).eval_matrix
    exact (stronglyMeasurable_of_measurable_matrix hm11).inner
      (stronglyMeasurable_of_measurable_matrix hmb_meas)
  have hint_y : ∀ x : α, Integrable (fun ω' ↦ φ (x, ξ t ω')) μ := fun x ↦
    (frobeniusInnerCLM x.1).integrable_comp ((miniBatchGrad_integrable (hP.b_pos t)
      (hP.measurable_xi_amb t) (hP.xi_identDistrib t) (hP.coord_assum t) x.2).sub
      (integrable_const (gradF x.2)))
  let C : ℝ := 2 ^ ((2 - p) / p) * σ / (b t : ℝ) ^ ((p - 1) / p)
  have hint_x : Integrable (fun ω ↦ ∫ ω', ‖φ (X ω, ξ t ω')‖ ∂μ) μ := by
    have hξ : Measurable (ξ t) := hP.measurable_xi_amb t
    have _ : IsProbabilityMeasure (μ.map (ξ t)) :=
      (Measure.isProbabilityMeasure_map_iff hξ.aemeasurable).mpr hP.isProb
    let ψ : α → ℝ := fun x ↦ ∫ y, ‖φ (x, y)‖ ∂(μ.map (ξ t))
    have hψ_sm : StronglyMeasurable ψ := hφ_sm.norm.integral_prod_right'
    have hψ_eq : (fun ω ↦ ∫ ω', ‖φ (X ω, ξ t ω')‖ ∂μ) = fun ω ↦ ψ (X ω) := funext fun ω ↦
      (integral_map hξ.aemeasurable (hφ_sm.norm.comp_measurable
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable).symm
    rw [hψ_eq]
    refine Integrable.mono' (hU_int.norm.const_mul (max C 0))
      (hψ_sm.comp_measurable hX_amb).aestronglyMeasurable (ae_of_all μ fun ω ↦ ?_)
    have hnn : 0 ≤ ψ (X ω) := integral_nonneg fun _ ↦ norm_nonneg _
    rw [Real.norm_of_nonneg hnn, ← congr_fun hψ_eq ω]
    have hnoise_int := ((miniBatchGrad_integrable (hP.b_pos t) (hP.measurable_xi_amb t)
      (hP.xi_identDistrib t) (hP.coord_assum t) (W t ω)).sub
        (integrable_const (gradF (W t ω)))).norm
    calc (∫ ω', ‖φ (X ω, ξ t ω')‖ ∂μ)
        ≤ ∫ ω', ‖U ω‖ * ‖miniBatchGrad (b t) g (ξ t ω') (W t ω) - gradF (W t ω)‖ ∂μ :=
          integral_mono (hint_y (X ω)).norm (hnoise_int.const_mul _) fun _ ↦ by
            rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _
      _ = ‖U ω‖ * ∫ ω', ‖miniBatchGrad (b t) g (ξ t ω') (W t ω) - gradF (W t ω)‖ ∂μ :=
          integral_const_mul _ _
      _ ≤ ‖U ω‖ * C := mul_le_mul_of_nonneg_left
          (miniBatchGrad_norm_noise_integral_le (hP.b_pos t) (hP.measurable_xi_amb t)
            (hP.xi_iIndepFun t) (hP.xi_identDistrib t) (hP.coord_assum t) (W t ω)) (norm_nonneg _)
      _ ≤ max C 0 * ‖U ω‖ := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _)
  have hint_φ : Integrable (fun ω ↦ φ (X ω, ξ t ω)) μ :=
    hP.integrable_comp_past t hX_meas hφ_sm hint_y hint_x
  refine ⟨hint_φ, (hP.condExp_comp_past_ae_eq t hX_meas hφ_sm hint_φ).trans
    (ae_of_all μ fun ω ↦ ?_)⟩
  have hmin_int := miniBatchGrad_integrable (hP.b_pos t) (hP.measurable_xi_amb t)
    (hP.xi_identDistrib t) (hP.coord_assum t) (W t ω)
  refine ((frobeniusInnerCLM (U ω)).integral_comp_comm
    (hmin_int.sub (integrable_const (gradF (W t ω))))).trans ?_
  dsimp only [Pi.zero_apply]
  change ⟪U ω, ∫ ω', (miniBatchGrad (b t) g (ξ t ω') (W t ω) - gradF (W t ω)) ∂μ⟫_ℝ = 0
  rw [integral_sub hmin_int (integrable_const _),
    miniBatchGrad_unbiased (hP.b_pos t) (hP.measurable_xi_amb t) (hP.xi_identDistrib t)
      (hP.coord_assum t) (W t ω),
    integral_const, probReal_univ, one_smul, sub_self, inner_zero_right]

private lemma integrable_grad_and_sq_of_erm {N : ℕ} {ν p σ : ℝ} {L fStar : Fin N → ℝ}
    {f : Fin N → Matrix m n ℝ → ℝ} {grad : Fin N → Matrix m n ℝ → Matrix m n ℝ}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ] {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {b : ℕ → ℕ} {g : Ξ → Matrix m n ℝ → Matrix m n ℝ}
    {W : ℕ → Ω → Matrix m n ℝ} {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ}
    (hA : HolderErmAssumption ν L f grad fStar)
    (hP : StochasticBatchProcess μ ℱ p σ b (ermGrad grad) g W ξ) (t : ℕ)
    (herm_int : Integrable (fun ω ↦ erm f (W t ω)) μ) :
    Integrable (fun ω ↦ ‖ermGrad grad (W t ω)‖ ^ 2) μ ∧
      Integrable (fun ω ↦ ermGrad grad (W t ω)) μ := by
  have _ : IsProbabilityMeasure μ := hP.isProb
  have hsm_grad : StronglyMeasurable (fun ω ↦ ermGrad grad (W t ω)) :=
    stronglyMeasurable_of_measurable_matrix
      (hA.continuous_ermGrad.measurable.comp (hP.measurable_W t))
  let C : ℝ := ((1 + ν) / ν) * (avgHolderConst L) ^ (1 / ν)
  have hdom_sq : Integrable
      (fun ω ↦ (1 : ℝ) + C * (erm f (W t ω) - avgLowerBound fStar)) μ :=
    (integrable_const 1).add ((herm_int.sub (integrable_const _)).const_mul C)
  have hsq_int : Integrable (fun ω ↦ ‖ermGrad grad (W t ω)‖ ^ 2) μ := by
    refine Integrable.mono' hdom_sq (hsm_grad.norm.pow 2).aestronglyMeasurable
      (ae_of_all μ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact ermGrad_norm_sq_le hA (W t ω)
  have hgrad_int : Integrable (fun ω ↦ ermGrad grad (W t ω)) μ := by
    refine Integrable.mono' ((integrable_const (1 : ℝ)).add hsq_int)
      hsm_grad.aestronglyMeasurable (ae_of_all μ fun ω ↦ ?_)
    simp only [Pi.add_apply]
    nlinarith [norm_nonneg (ermGrad grad (W t ω)), sq_nonneg (‖ermGrad grad (W t ω)‖ - 1)]
  exact ⟨hsq_int, hgrad_int⟩

private lemma integrable_miniBatchGrad_rpow_of_sq {N : ℕ} {ν p σ : ℝ} {L fStar : Fin N → ℝ}
    {f : Fin N → Matrix m n ℝ → ℝ} {grad : Fin N → Matrix m n ℝ → Matrix m n ℝ}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ] {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {b : ℕ → ℕ} {g : Ξ → Matrix m n ℝ → Matrix m n ℝ}
    {W : ℕ → Ω → Matrix m n ℝ} {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ}
    (hA : HolderErmAssumption ν L f grad fStar)
    (hP : StochasticBatchProcess μ ℱ p σ b (ermGrad grad) g W ξ)
    (h1νp : 1 + ν ≤ p) (t : ℕ)
    (hsq_int : Integrable (fun ω ↦ ‖ermGrad grad (W t ω)‖ ^ 2) μ) :
    Integrable (fun ω ↦ ‖miniBatchGrad (b t) g (ξ t ω) (W t ω)‖ ^ (1 + ν)) μ := by
  have _ : IsProbabilityMeasure μ := hP.isProb
  have h1ν_nn : 0 ≤ 1 + ν := by linarith [hA.nu_pos]
  have h1ν_le2 : 1 + ν ≤ 2 := by linarith [hA.nu_le_one]
  have hmb_meas : Measurable (fun ω ↦ miniBatchGrad (b t) g (ξ t ω) (W t ω)) :=
    hP.measurable_miniBatchGrad_of_measurable t (hP.measurable_xi_amb t) (hP.measurable_W t)
  have hasm : AEStronglyMeasurable
      (fun ω ↦ ‖miniBatchGrad (b t) g (ξ t ω) (W t ω)‖ ^ (1 + ν)) μ :=
    (((stronglyMeasurable_of_measurable_matrix hmb_meas).norm.measurable).pow_const
      (1 + ν)).stronglyMeasurable.aestronglyMeasurable
  have hdom : Integrable (fun ω ↦ 2 ^ (1 + ν) *
      (((1 : ℝ) + ‖ermGrad grad (W t ω)‖ ^ 2) +
        ((1 : ℝ) + ‖miniBatchGrad (b t) g (ξ t ω) (W t ω) - ermGrad grad (W t ω)‖ ^ p))) μ :=
    (((integrable_const 1).add hsq_int).add
      ((integrable_const 1).add (hP.integrable_miniBatchGrad_noise_rpow t))).const_mul _
  refine Integrable.mono' hdom hasm (ae_of_all μ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  set u := ermGrad grad (W t ω)
  set v := miniBatchGrad (b t) g (ξ t ω) (W t ω) - u
  have htri : ‖miniBatchGrad (b t) g (ξ t ω) (W t ω)‖ ^ (1 + ν) ≤
      2 ^ (1 + ν) * (‖u‖ ^ (1 + ν) + ‖v‖ ^ (1 + ν)) := by
    rw [show miniBatchGrad (b t) g (ξ t ω) (W t ω) = u + v from (add_sub_cancel _ _).symm]
    exact norm_add_rpow_le_two_mul h1ν_nn u v
  have hu_le : ‖u‖ ^ (1 + ν) ≤ 1 + ‖u‖ ^ 2 := by
    simpa only [Real.rpow_two] using
      rpow_le_one_add_rpow_of_le_exp (norm_nonneg u) h1ν_nn h1ν_le2
  have hv_le : ‖v‖ ^ (1 + ν) ≤ 1 + ‖v‖ ^ p :=
    rpow_le_one_add_rpow_of_le_exp (norm_nonneg v) h1ν_nn h1νp
  linarith [mul_le_mul_of_nonneg_left (add_le_add hu_le hv_le)
    (Real.rpow_nonneg zero_le_two (1 + ν))]

/-- Automatic trajectory integrability for mini-batch SGD (`\eqref{SGD}`): under
`HolderErmAssumption`, `StochasticBatchProcess`, and `1 + ν ≤ p`, for every step `t : ℕ`,
`erm f (W t ·)`, `‖ermGrad grad (W t ·)‖ ^ 2`, and `ermGrad grad (W t ·)` are unconditionally
`μ`-integrable. -/
theorem sgd_integrable_erm_and_grad {N : ℕ} {ν p σ : ℝ} {L fStar : Fin N → ℝ}
    {f : Fin N → Matrix m n ℝ → ℝ} {grad : Fin N → Matrix m n ℝ → Matrix m n ℝ}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ] {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {b : ℕ → ℕ} {η : ℕ → ℝ} {g : Ξ → Matrix m n ℝ → Matrix m n ℝ}
    {W : ℕ → Ω → Matrix m n ℝ} {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ}
    (hA : HolderErmAssumption ν L f grad fStar)
    (hP : StochasticBatchProcess μ ℱ p σ b (ermGrad grad) g W ξ)
    (hW : ∀ t : ℕ, ∀ ω : Ω,
      W (t + 1) ω = W t ω - η t • miniBatchGrad (b t) g (ξ t ω) (W t ω))
    (h1νp : 1 + ν ≤ p) (t : ℕ) :
    Integrable (fun ω ↦ erm f (W t ω)) μ ∧
      Integrable (fun ω ↦ ‖ermGrad grad (W t ω)‖ ^ 2) μ ∧
      Integrable (fun ω ↦ ermGrad grad (W t ω)) μ := by
  have _ : IsProbabilityMeasure μ := hP.isProb
  suffices herm : ∀ s : ℕ, Integrable (fun ω ↦ erm f (W s ω)) μ by
    obtain ⟨hsq, hgr⟩ := integrable_grad_and_sq_of_erm hA hP t (herm t)
    exact ⟨herm t, hsq, hgr⟩
  intro s
  induction s with
  | zero =>
    obtain ⟨W₀, hW₀⟩ := hP.W_zero_const
    rw [show (fun ω ↦ erm f (W 0 ω)) = fun _ ↦ erm f W₀ from funext fun ω ↦ by rw [hW₀ ω]]
    exact integrable_const _
  | succ s ih =>
    obtain ⟨hsq_s, hgrad_s⟩ := integrable_grad_and_sq_of_erm hA hP s ih
    have hmb_rpow_int := integrable_miniBatchGrad_rpow_of_sq hA hP h1νp s hsq_s
    have hgrad_past : Measurable[pastSigma ℱ s] (fun ω ↦ ermGrad grad (W s ω)) :=
      hA.continuous_ermGrad.measurable.comp (hP.measurable_W_past s)
    have hcross_int := (integrable_and_condExp_inner_past_zero hP s hgrad_past hgrad_s).1
    have hasm_gap : AEStronglyMeasurable (fun ω ↦ erm f (W (s + 1) ω) - avgLowerBound fStar) μ :=
      ((hA.continuous_erm.measurable.comp
        (hP.measurable_W (s + 1))).stronglyMeasurable.sub
        stronglyMeasurable_const).aestronglyMeasurable
    let cCurv : ℝ := (avgHolderConst L / (1 + ν)) * |η s| ^ (1 + ν)
    have hdom : Integrable (fun ω ↦
        (erm f (W s ω) - avgLowerBound fStar) +
          (-η s) * ‖ermGrad grad (W s ω)‖ ^ 2 +
          (-η s) * ⟪ermGrad grad (W s ω),
            miniBatchGrad (b s) g (ξ s ω) (W s ω) - ermGrad grad (W s ω)⟫_ℝ +
          cCurv * ‖miniBatchGrad (b s) g (ξ s ω) (W s ω)‖ ^ (1 + ν)) μ :=
      (((ih.sub (integrable_const _)).add (hsq_s.const_mul (-η s))).add
        (hcross_int.const_mul (-η s))).add (hmb_rpow_int.const_mul cCurv)
    have hgap_int : Integrable (fun ω ↦ erm f (W (s + 1) ω) - avgLowerBound fStar) μ := by
      refine Integrable.mono' hdom hasm_gap (ae_of_all μ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (sub_nonneg.mpr (hA.avgLowerBound_le (W (s + 1) ω)))]
      have hdesc := erm_descent_ineq hA (W (s + 1) ω) (W s ω)
      have hstep : W (s + 1) ω - W s ω = (-η s) • miniBatchGrad (b s) g (ξ s ω) (W s ω) := by
        rw [hW s ω, sub_sub_cancel_left, neg_smul]
      have hinner : ⟪ermGrad grad (W s ω), W (s + 1) ω - W s ω⟫_ℝ =
          (-η s) * ‖ermGrad grad (W s ω)‖ ^ 2 +
            (-η s) * ⟪ermGrad grad (W s ω),
              miniBatchGrad (b s) g (ξ s ω) (W s ω) - ermGrad grad (W s ω)⟫_ℝ := by
        rw [hstep, frobenius_inner_smul_right]
        conv_lhs => rw [show miniBatchGrad (b s) g (ξ s ω) (W s ω) = ermGrad grad (W s ω) +
          (miniBatchGrad (b s) g (ξ s ω) (W s ω) - ermGrad grad (W s ω)) from
          (add_sub_cancel _ _).symm]
        rw [inner_add_right, real_inner_self_eq_norm_sq]; ring
      have hcurv : (avgHolderConst L / (1 + ν)) * ‖W (s + 1) ω - W s ω‖ ^ (1 + ν) =
          cCurv * ‖miniBatchGrad (b s) g (ξ s ω) (W s ω)‖ ^ (1 + ν) := by
        rw [hstep, norm_smul, Real.norm_eq_abs, abs_neg,
          Real.mul_rpow (abs_nonneg _) (norm_nonneg _)]
        dsimp only [cCurv]; ring
      linarith
    rw [show (fun ω ↦ erm f (W (s + 1) ω)) =
      fun ω ↦ (erm f (W (s + 1) ω) - avgLowerBound fStar) + avgLowerBound fStar from
      funext fun ω ↦ (sub_add_cancel _ _).symm]
    exact hgap_int.add (integrable_const _)

/-- Slice descent-direction expectation identity (`\eqref{eq:1}`): at any step `t` and sample `ω`
of a `StochasticBatchProcess` (without requiring `1 + ν ≤ p`), integrating
`⟪ermGrad grad (W t ω), -miniBatchGrad (b t) g (ξ t ω') (W t ω)⟫_ℝ` over `ω'` yields
`-‖ermGrad grad (W t ω)‖ ^ 2`, which is strictly negative whenever `ermGrad grad (W t ω) ≠ 0`. -/
theorem sgd_descent_dir_slice {N : ℕ} {p σ : ℝ}
    {grad : Fin N → Matrix m n ℝ → Matrix m n ℝ}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ] {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {b : ℕ → ℕ} {g : Ξ → Matrix m n ℝ → Matrix m n ℝ}
    {W : ℕ → Ω → Matrix m n ℝ} {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ}
    (hP : StochasticBatchProcess μ ℱ p σ b (ermGrad grad) g W ξ) (t : ℕ) (ω : Ω) :
    (∫ ω', ⟪ermGrad grad (W t ω), -miniBatchGrad (b t) g (ξ t ω') (W t ω)⟫_ℝ ∂μ) =
        -‖ermGrad grad (W t ω)‖ ^ 2 ∧
      (ermGrad grad (W t ω) ≠ 0 →
        (∫ ω', ⟪ermGrad grad (W t ω), -miniBatchGrad (b t) g (ξ t ω') (W t ω)⟫_ℝ ∂μ) < 0) := by
  have hmb_int := miniBatchGrad_integrable (hP.b_pos t) (hP.measurable_xi_amb t)
    (hP.xi_identDistrib t) (hP.coord_assum t) (W t ω)
  have heval : (∫ ω', ⟪ermGrad grad (W t ω), -miniBatchGrad (b t) g (ξ t ω') (W t ω)⟫_ℝ ∂μ) =
      -‖ermGrad grad (W t ω)‖ ^ 2 := by
    have hneg : (fun ω' ↦ ⟪ermGrad grad (W t ω), -miniBatchGrad (b t) g (ξ t ω') (W t ω)⟫_ℝ) =
        fun ω' ↦ -(frobeniusInnerCLM (ermGrad grad (W t ω))
          (miniBatchGrad (b t) g (ξ t ω') (W t ω))) :=
      funext fun _ ↦ by rw [inner_neg_right, frobeniusInnerCLM_apply]
    rw [hneg, integral_neg, neg_inj]
    refine ((frobeniusInnerCLM (ermGrad grad (W t ω))).integral_comp_comm hmb_int).trans ?_
    change ⟪ermGrad grad (W t ω), ∫ ω', miniBatchGrad (b t) g (ξ t ω') (W t ω) ∂μ⟫_ℝ =
      ‖ermGrad grad (W t ω)‖ ^ 2
    rw [miniBatchGrad_unbiased (hP.b_pos t) (hP.measurable_xi_amb t) (hP.xi_identDistrib t)
        (hP.coord_assum t) (W t ω),
      real_inner_self_eq_norm_sq]
  refine ⟨heval, fun hne ↦ ?_⟩
  rw [heval]; exact neg_lt_zero.mpr (sq_pos_of_pos (norm_pos_iff.mpr hne))

private lemma sgd_descent_dir_integrable_and_condExp {N : ℕ} {p σ : ℝ}
    {grad : Fin N → Matrix m n ℝ → Matrix m n ℝ}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ] {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {b : ℕ → ℕ} {g : Ξ → Matrix m n ℝ → Matrix m n ℝ}
    {W : ℕ → Ω → Matrix m n ℝ} {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ}
    (hP : StochasticBatchProcess μ ℱ p σ b (ermGrad grad) g W ξ) (t : ℕ)
    (hsq_int : Integrable (fun ω ↦ ‖ermGrad grad (W t ω)‖ ^ 2) μ) :
    Integrable (fun ω ↦ ⟪ermGrad grad (W t ω), -miniBatchGrad (b t) g (ξ t ω) (W t ω)⟫_ℝ) μ ∧
      μ[fun ω ↦ ⟪ermGrad grad (W t ω), -miniBatchGrad (b t) g (ξ t ω) (W t ω)⟫_ℝ |
          pastSigma ℱ t] =ᵐ[μ] fun ω ↦ -‖ermGrad grad (W t ω)‖ ^ 2 := by
  have _ : IsProbabilityMeasure μ := hP.isProb
  have hgrad_past : Measurable[pastSigma ℱ t] (fun ω ↦ ermGrad grad (W t ω)) :=
    hP.continuous_gradF.measurable.comp (hP.measurable_W_past t)
  have hgrad_sm : StronglyMeasurable (fun ω ↦ ermGrad grad (W t ω)) :=
    stronglyMeasurable_of_measurable_matrix
      (hP.continuous_gradF.measurable.comp (hP.measurable_W t))
  have hgrad_int : Integrable (fun ω ↦ ermGrad grad (W t ω)) μ := by
    refine Integrable.mono' ((integrable_const (1 : ℝ)).add hsq_int)
      hgrad_sm.aestronglyMeasurable (ae_of_all μ fun ω ↦ ?_)
    simp only [Pi.add_apply]
    nlinarith [norm_nonneg (ermGrad grad (W t ω)), sq_nonneg (‖ermGrad grad (W t ω)‖ - 1)]
  obtain ⟨hcross_int, hcross_zero⟩ :=
    integrable_and_condExp_inner_past_zero hP t hgrad_past hgrad_int
  let negSq : Ω → ℝ := fun ω ↦ -‖ermGrad grad (W t ω)‖ ^ 2
  have hnegSq_int : Integrable negSq μ := hsq_int.neg
  have hsplit : (fun ω ↦ ⟪ermGrad grad (W t ω), -miniBatchGrad (b t) g (ξ t ω) (W t ω)⟫_ℝ) =
      negSq - fun ω ↦ ⟪ermGrad grad (W t ω),
        miniBatchGrad (b t) g (ξ t ω) (W t ω) - ermGrad grad (W t ω)⟫_ℝ := by
    ext ω
    conv_lhs => rw [show miniBatchGrad (b t) g (ξ t ω) (W t ω) = ermGrad grad (W t ω) +
      (miniBatchGrad (b t) g (ξ t ω) (W t ω) - ermGrad grad (W t ω)) from
      (add_sub_cancel _ _).symm]
    rw [neg_add, inner_add_right, inner_neg_right, inner_neg_right, real_inner_self_eq_norm_sq]
    dsimp only [negSq, Pi.sub_apply]; ring
  rw [hsplit]
  refine ⟨hnegSq_int.sub hcross_int, ?_⟩
  have hneg_sq_sm : StronglyMeasurable[pastSigma ℱ t] negSq :=
    ((stronglyMeasurable_of_measurable_matrix hgrad_past).norm.pow 2).neg
  have hsub := condExp_sub hnegSq_int hcross_int (pastSigma ℱ t)
  have hconst := condExp_of_stronglyMeasurable (pastSigma_le ℱ t) hneg_sq_sm hnegSq_int
  filter_upwards [hsub, hcross_zero] with ω hω1 hω2
  simp only [Pi.sub_apply, Pi.zero_apply] at hω1 hω2 ⊢
  rw [hω1, hconst, hω2, sub_zero]

/-- Integrability of `ω ↦ ⟪ermGrad grad (W t ω), -miniBatchGrad (b t) g (ξ t ω) (W t ω)⟫_ℝ`
whenever `‖ermGrad grad (W t ·)‖ ^ 2` is integrable (without requiring `1 + ν ≤ p`). -/
theorem sgd_descent_dir_integrable {N : ℕ} {p σ : ℝ}
    {grad : Fin N → Matrix m n ℝ → Matrix m n ℝ}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ] {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {b : ℕ → ℕ} {g : Ξ → Matrix m n ℝ → Matrix m n ℝ}
    {W : ℕ → Ω → Matrix m n ℝ} {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ}
    (hP : StochasticBatchProcess μ ℱ p σ b (ermGrad grad) g W ξ) (t : ℕ)
    (hsq_int : Integrable (fun ω ↦ ‖ermGrad grad (W t ω)‖ ^ 2) μ) :
    Integrable (fun ω ↦ ⟪ermGrad grad (W t ω), -miniBatchGrad (b t) g (ξ t ω) (W t ω)⟫_ℝ) μ :=
  (sgd_descent_dir_integrable_and_condExp hP t hsq_int).1

/-- Conditional descent-direction expectation identity (`\label{lem:sgd_descent}`(i),
`\eqref{eq:1}`): whenever `‖ermGrad grad (W t ·)‖ ^ 2` is integrable (in particular without
requiring `1 + ν ≤ p`),
`μ[fun ω ↦ ⟪ermGrad grad (W t ω), -miniBatchGrad (b t) g (ξ t ω) (W t ω)⟫_ℝ | pastSigma ℱ t] =ᵐ[μ]
  fun ω ↦ -‖ermGrad grad (W t ω)‖ ^ 2`. -/
theorem sgd_descent_dir_condExp {N : ℕ} {p σ : ℝ}
    {grad : Fin N → Matrix m n ℝ → Matrix m n ℝ}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ] {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {b : ℕ → ℕ} {g : Ξ → Matrix m n ℝ → Matrix m n ℝ}
    {W : ℕ → Ω → Matrix m n ℝ} {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ}
    (hP : StochasticBatchProcess μ ℱ p σ b (ermGrad grad) g W ξ) (t : ℕ)
    (hsq_int : Integrable (fun ω ↦ ‖ermGrad grad (W t ω)‖ ^ 2) μ) :
    μ[fun ω ↦ ⟪ermGrad grad (W t ω), -miniBatchGrad (b t) g (ξ t ω) (W t ω)⟫_ℝ |
        pastSigma ℱ t] =ᵐ[μ]
      fun ω ↦ -‖ermGrad grad (W t ω)‖ ^ 2 :=
  (sgd_descent_dir_integrable_and_condExp hP t hsq_int).2

/-- Lemma 3.1(i) (`\label{lem:sgd_descent}`(i)) along the mini-batch SGD trajectory under
`1 + ν ≤ p`: `μ[fun ω ↦ ⟪ermGrad grad (W t ω), sgdDir (b t) g (ξ t ω) (W t ω)⟫_ℝ | pastSigma ℱ t]`
equals `-‖ermGrad grad (W t ·)‖ ^ 2` a.e., and is strictly negative a.e. whenever
`∀ᵐ ω ∂μ, ermGrad grad (W t ω) ≠ 0`. -/
theorem sgd_descent_dir_condExp_lt_zero {N : ℕ} {ν p σ : ℝ} {L fStar : Fin N → ℝ}
    {f : Fin N → Matrix m n ℝ → ℝ} {grad : Fin N → Matrix m n ℝ → Matrix m n ℝ}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ] {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {b : ℕ → ℕ} {η : ℕ → ℝ} {g : Ξ → Matrix m n ℝ → Matrix m n ℝ}
    {W : ℕ → Ω → Matrix m n ℝ} {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ}
    (hA : HolderErmAssumption ν L f grad fStar)
    (hP : StochasticBatchProcess μ ℱ p σ b (ermGrad grad) g W ξ)
    (hW : ∀ t : ℕ, ∀ ω : Ω,
      W (t + 1) ω = W t ω - η t • miniBatchGrad (b t) g (ξ t ω) (W t ω))
    (h1νp : 1 + ν ≤ p) (t : ℕ)
    (hne : ∀ᵐ ω ∂μ, ermGrad grad (W t ω) ≠ 0) :
    (μ[fun ω ↦ ⟪ermGrad grad (W t ω), sgdDir (b t) g (ξ t ω) (W t ω)⟫_ℝ |
        pastSigma ℱ t] =ᵐ[μ] fun ω ↦ -‖ermGrad grad (W t ω)‖ ^ 2) ∧
      (∀ᵐ ω ∂μ,
        μ[fun ω' ↦ ⟪ermGrad grad (W t ω'), sgdDir (b t) g (ξ t ω') (W t ω')⟫_ℝ |
          pastSigma ℱ t] ω < 0) := by
  have hsq_int := (sgd_integrable_erm_and_grad hA hP hW h1νp t).2.1
  have hcond : μ[fun ω ↦ ⟪ermGrad grad (W t ω), sgdDir (b t) g (ξ t ω) (W t ω)⟫_ℝ |
      pastSigma ℱ t] =ᵐ[μ] fun ω ↦ -‖ermGrad grad (W t ω)‖ ^ 2 := by
    simpa only [sgdDir_apply] using sgd_descent_dir_condExp hP t hsq_int
  refine ⟨hcond, ?_⟩
  filter_upwards [hcond, hne] with ω hω hneω
  rw [hω]; exact neg_lt_zero.mpr (sq_pos_of_pos (norm_pos_iff.mpr hneω))

/-- Conditional `(1 + ν)`-th moment bound (`\eqref{comp_d_t_1}`) for the mini-batch SGD search
direction under `1 + ν ≤ p`:
`μ[fun ω ↦ ‖sgdDir (b t) g (ξ t ω) (W t ω)‖ ^ (1 + ν) | pastSigma ℱ t] ≤ᵐ[μ]
  fun ω ↦ (1 + ν) / 2 * ‖ermGrad grad (W t ω)‖ ^ 2 + (1 - ν) / 2 +
    2 ^ (3 - (ν + p)) * σ ^ p / (b t : ℝ) ^ (p - 1)`. -/
theorem sgd_condExp_dir_rpow_le {N : ℕ} {ν p σ : ℝ} {L fStar : Fin N → ℝ}
    {f : Fin N → Matrix m n ℝ → ℝ} {grad : Fin N → Matrix m n ℝ → Matrix m n ℝ}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ] {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {b : ℕ → ℕ} {η : ℕ → ℝ} {g : Ξ → Matrix m n ℝ → Matrix m n ℝ}
    {W : ℕ → Ω → Matrix m n ℝ} {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ}
    (hA : HolderErmAssumption ν L f grad fStar)
    (hP : StochasticBatchProcess μ ℱ p σ b (ermGrad grad) g W ξ)
    (hW : ∀ t : ℕ, ∀ ω : Ω,
      W (t + 1) ω = W t ω - η t • miniBatchGrad (b t) g (ξ t ω) (W t ω))
    (h1νp : 1 + ν ≤ p) (t : ℕ) :
    μ[fun ω ↦ ‖sgdDir (b t) g (ξ t ω) (W t ω)‖ ^ (1 + ν) | pastSigma ℱ t] ≤ᵐ[μ]
      fun ω ↦ (1 + ν) / 2 * ‖ermGrad grad (W t ω)‖ ^ 2 + (1 - ν) / 2 +
        2 ^ (3 - (ν + p)) * σ ^ p / (b t : ℝ) ^ (p - 1) := by
  have _ : IsProbabilityMeasure μ := hP.isProb
  have h1ν_ge1 : 1 ≤ 1 + ν := by linarith [hA.nu_pos]
  have h1ν_gt1 : 1 < 1 + ν := by linarith [hA.nu_pos]
  have hp2 : p ≤ 2 := (hP.coord_assum t).p_le_two
  obtain ⟨_, hsq_int, _⟩ := sgd_integrable_erm_and_grad hA hP hW h1νp t
  have hlhs_int : Integrable (fun ω ↦ ‖sgdDir (b t) g (ξ t ω) (W t ω)‖ ^ (1 + ν)) μ := by
    simpa only [sgdDir_apply, norm_neg] using
      integrable_miniBatchGrad_rpow_of_sq hA hP h1νp t hsq_int
  let U : Ω → Matrix m n ℝ := fun ω ↦ subgradPhi (1 + ν) (ermGrad grad (W t ω))
  have hU_meas : Measurable[pastSigma ℱ t] U :=
    (measurable_subgradPhi (1 + ν)).comp
      (hA.continuous_ermGrad.measurable.comp (hP.measurable_W_past t))
  have hU_int : Integrable U μ := by
    have hasm : AEStronglyMeasurable U μ :=
      (stronglyMeasurable_of_measurable_matrix
        (hU_meas.mono (pastSigma_le ℱ t) le_rfl)).aestronglyMeasurable
    have hdomU : Integrable (fun ω ↦ (1 + ν) * ((1 : ℝ) + ‖ermGrad grad (W t ω)‖ ^ 2)) μ :=
      ((integrable_const (1 : ℝ)).add hsq_int).const_mul (1 + ν)
    refine Integrable.mono' hdomU hasm (ae_of_all μ fun ω ↦ ?_)
    rw [norm_subgradPhi h1ν_gt1]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have hle := rpow_le_one_add_rpow_of_le_exp (q := ν) (p := 2)
      (norm_nonneg (ermGrad grad (W t ω))) hA.nu_pos.le (by linarith [hA.nu_le_one])
    rwa [show 1 + ν - 1 = ν by ring, ← Real.rpow_two]
  obtain ⟨hcross_int, hcross_zero⟩ :=
    integrable_and_condExp_inner_past_zero hP t hU_meas hU_int
  let A : Ω → ℝ := fun ω ↦ (1 + ν) / 2 * ‖ermGrad grad (W t ω)‖ ^ 2 + (1 - ν) / 2
  let Zp : Ω → ℝ := fun ω ↦
    ‖miniBatchGrad (b t) g (ξ t ω) (W t ω) - ermGrad grad (W t ω)‖ ^ p
  let B : Ω → ℝ := (2 ^ (1 - ν) : ℝ) • Zp
  let C : Ω → ℝ := fun ω ↦
    ⟪U ω, miniBatchGrad (b t) g (ξ t ω) (W t ω) - ermGrad grad (W t ω)⟫_ℝ
  have hA_int : Integrable A μ :=
    (hsq_int.const_mul ((1 + ν) / 2)).add (integrable_const _)
  have hA_sm : StronglyMeasurable[pastSigma ℱ t] A :=
    (stronglyMeasurable_const.mul
      ((stronglyMeasurable_of_measurable_matrix
        (hA.continuous_ermGrad.measurable.comp (hP.measurable_W_past t))).norm.pow 2)).add
      stronglyMeasurable_const
  have hB_int : Integrable B μ :=
    (hP.integrable_miniBatchGrad_noise_rpow t).smul (2 ^ (1 - ν))
  have hpt : ∀ ω : Ω, ‖sgdDir (b t) g (ξ t ω) (W t ω)‖ ^ (1 + ν) ≤ (A + B + C) ω := fun ω ↦ by
    simp only [Pi.add_apply, B, Pi.smul_apply, smul_eq_mul, sgdDir_apply, norm_neg]
    let u := ermGrad grad (W t ω)
    let v := miniBatchGrad (b t) g (ξ t ω) (W t ω) - u
    have hmix := hilbert_norm_add_rpow_le_mixed h1ν_ge1 h1νp hp2 u v
    rw [add_sub_cancel, show 2 - (1 + ν) = 1 - ν by ring] at hmix
    have hC1 : C ω = (1 + ν) * ‖u‖ ^ (1 + ν - 2) * ⟪u, v⟫_ℝ := by
      dsimp only [C, U, subgradPhi, u, v]
      rw [frobenius_inner_smul_left]
    dsimp only [A, Zp, u, v] at hmix hC1 ⊢
    linarith
  have hmono := condExp_mono (m := pastSigma ℱ t) hlhs_int ((hA_int.add hB_int).add hcross_int)
    (ae_of_all μ hpt)
  have hadd1 := condExp_add (hA_int.add hB_int) hcross_int (pastSigma ℱ t)
  have hadd2 := condExp_add hA_int hB_int (pastSigma ℱ t)
  have hA_cond := condExp_of_stronglyMeasurable (pastSigma_le ℱ t) hA_sm hA_int
  have hB_scale := condExp_smul (2 ^ (1 - ν) : ℝ) Zp (pastSigma ℱ t) (μ := μ)
  have hB_pv := miniBatchGrad_condPVariance_le hP t
  have h2comb : (2 : ℝ) ^ (1 - ν) * (2 ^ (2 - p) * σ ^ p / (b t : ℝ) ^ (p - 1)) =
      2 ^ (3 - (ν + p)) * σ ^ p / (b t : ℝ) ^ (p - 1) := by
    rw [← mul_div_assoc, ← mul_assoc, ← Real.rpow_add zero_lt_two,
      show (1 - ν) + (2 - p) = 3 - (ν + p) by ring]
  filter_upwards [hmono, hadd1, hadd2, hB_scale, hB_pv, hcross_zero] with ω hm ha1 ha2 hbs hbpv hc0
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at ha1 ha2 hbs hc0 ⊢
  have hB_le : μ[B | pastSigma ℱ t] ω ≤ 2 ^ (3 - (ν + p)) * σ ^ p / (b t : ℝ) ^ (p - 1) := by
    dsimp only [B]; rw [hbs, ← h2comb]
    exact mul_le_mul_of_nonneg_left hbpv (Real.rpow_nonneg zero_le_two _)
  have hA_val : μ[A | pastSigma ℱ t] ω = A ω := congr_fun hA_cond ω
  dsimp only [A] at hA_val
  linarith

/-- Quantitative conditional descent inequality (`\eqref{ineq_sgd}`) for mini-batch SGD under
`0 < η t` and `1 + ν ≤ p`. -/
theorem sgd_condExp_erm_succ_le {N : ℕ} {ν p σ : ℝ} {L fStar : Fin N → ℝ}
    {f : Fin N → Matrix m n ℝ → ℝ} {grad : Fin N → Matrix m n ℝ → Matrix m n ℝ}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ] {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {b : ℕ → ℕ} {η : ℕ → ℝ} {g : Ξ → Matrix m n ℝ → Matrix m n ℝ}
    {W : ℕ → Ω → Matrix m n ℝ} {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ}
    (hA : HolderErmAssumption ν L f grad fStar)
    (hP : StochasticBatchProcess μ ℱ p σ b (ermGrad grad) g W ξ)
    (hW : ∀ t : ℕ, ∀ ω : Ω,
      W (t + 1) ω = W t ω - η t • miniBatchGrad (b t) g (ξ t ω) (W t ω))
    (hη : ∀ t : ℕ, 0 < η t) (h1νp : 1 + ν ≤ p) (t : ℕ) :
    μ[fun ω ↦ erm f (W (t + 1) ω) | pastSigma ℱ t] ≤ᵐ[μ]
      fun ω ↦ erm f (W t ω) - η t * (1 - avgHolderConst L * (η t) ^ ν / 2) *
          ‖ermGrad grad (W t ω)‖ ^ 2 +
        (1 - ν) * avgHolderConst L * (η t) ^ (1 + ν) / (2 * (1 + ν)) +
        2 ^ (3 - (ν + p)) * avgHolderConst L * σ ^ p * (η t) ^ (1 + ν) /
          ((1 + ν) * (b t : ℝ) ^ (p - 1)) := by
  have _ : IsProbabilityMeasure μ := hP.isProb
  have h1ν_pos : 0 < 1 + ν := by linarith [hA.nu_pos]
  have hL_pos : 0 < avgHolderConst L := hA.avgHolderConst_pos
  have hηt : 0 < η t := hη t
  obtain ⟨herm_t_int, hsq_int, _⟩ := sgd_integrable_erm_and_grad hA hP hW h1νp t
  have herm_t1_int := (sgd_integrable_erm_and_grad hA hP hW h1νp (t + 1)).1
  let D_fn : Ω → ℝ := fun ω ↦ ‖sgdDir (b t) g (ξ t ω) (W t ω)‖ ^ (1 + ν)
  have hdir_rpow_int : Integrable D_fn μ := by
    simpa only [D_fn, sgdDir_apply, norm_neg] using
      integrable_miniBatchGrad_rpow_of_sq hA hP h1νp t hsq_int
  let I_fn : Ω → ℝ := fun ω ↦ ⟪ermGrad grad (W t ω), -miniBatchGrad (b t) g (ξ t ω) (W t ω)⟫_ℝ
  have hI_int : Integrable I_fn μ := sgd_descent_dir_integrable hP t hsq_int
  let cCurv : ℝ := avgHolderConst L * (η t) ^ (1 + ν) / (1 + ν)
  have hcCurv_nn : 0 ≤ cCurv := by dsimp only [cCurv]; positivity
  let F_fn : Ω → ℝ := fun ω ↦ erm f (W t ω)
  have hpt : ∀ ω : Ω, erm f (W (t + 1) ω) ≤ (F_fn + η t • I_fn + cCurv • D_fn) ω := fun ω ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, F_fn, D_fn]
    have hdesc := erm_descent_ineq hA (W (t + 1) ω) (W t ω)
    have hstep : W (t + 1) ω - W t ω = η t • (-miniBatchGrad (b t) g (ξ t ω) (W t ω)) := by
      rw [hW t ω, sub_sub_cancel_left, smul_neg]
    have hinner : ⟪ermGrad grad (W t ω), W (t + 1) ω - W t ω⟫_ℝ = η t * I_fn ω := by
      rw [hstep, frobenius_inner_smul_right]
    have hcurv : (avgHolderConst L / (1 + ν)) * ‖W (t + 1) ω - W t ω‖ ^ (1 + ν) =
        cCurv * ‖sgdDir (b t) g (ξ t ω) (W t ω)‖ ^ (1 + ν) := by
      rw [hstep, ← sgdDir_apply, norm_smul, Real.norm_of_nonneg hηt.le,
        Real.mul_rpow hηt.le (norm_nonneg _)]
      dsimp only [cCurv]; ring
    linarith
  have hrhs_int : Integrable (F_fn + η t • I_fn + cCurv • D_fn) μ :=
    (herm_t_int.add (hI_int.smul (η t))).add (hdir_rpow_int.smul cCurv)
  have hmono := condExp_mono (m := pastSigma ℱ t) herm_t1_int hrhs_int (ae_of_all μ hpt)
  have hadd1 := condExp_add (herm_t_int.add (hI_int.smul (η t)))
    (hdir_rpow_int.smul cCurv) (pastSigma ℱ t)
  have hadd2 := condExp_add herm_t_int (hI_int.smul (η t)) (pastSigma ℱ t)
  have herm_sm : StronglyMeasurable[pastSigma ℱ t] F_fn :=
    (hA.continuous_erm.measurable.comp (hP.measurable_W_past t)).stronglyMeasurable
  have herm_cond := condExp_of_stronglyMeasurable (pastSigma_le ℱ t) herm_sm herm_t_int
  have hI_scale := condExp_smul (η t) I_fn (pastSigma ℱ t) (μ := μ)
  have hI_cond := sgd_descent_dir_condExp hP t hsq_int
  have hD_scale := condExp_smul cCurv D_fn (pastSigma ℱ t) (μ := μ)
  have hD_cond := sgd_condExp_dir_rpow_le hA hP hW h1νp t
  have hη_split : (η t) ^ (1 + ν) = η t * (η t) ^ ν := by
    rw [Real.rpow_add hηt, Real.rpow_one]
  filter_upwards [hmono, hadd1, hadd2, hI_scale, hI_cond, hD_scale, hD_cond] with ω hm ha1 ha2 his
    hic hds hdc
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha1 ha2 his hds ⊢
  have herm_val : μ[F_fn | pastSigma ℱ t] ω = erm f (W t ω) := congr_fun herm_cond ω
  have hI_val : μ[I_fn | pastSigma ℱ t] ω = -‖ermGrad grad (W t ω)‖ ^ 2 := hic
  have hD_mul : cCurv * μ[D_fn | pastSigma ℱ t] ω ≤
      cCurv * ((1 + ν) / 2 * ‖ermGrad grad (W t ω)‖ ^ 2 + (1 - ν) / 2 +
        2 ^ (3 - (ν + p)) * σ ^ p / (b t : ℝ) ^ (p - 1)) :=
    mul_le_mul_of_nonneg_left hdc hcCurv_nn
  have halg : (erm f (W t ω) + η t * (-‖ermGrad grad (W t ω)‖ ^ 2)) +
      cCurv * ((1 + ν) / 2 * ‖ermGrad grad (W t ω)‖ ^ 2 + (1 - ν) / 2 +
        2 ^ (3 - (ν + p)) * σ ^ p / (b t : ℝ) ^ (p - 1)) =
      erm f (W t ω) - η t * (1 - avgHolderConst L * (η t) ^ ν / 2) *
          ‖ermGrad grad (W t ω)‖ ^ 2 +
        (1 - ν) * avgHolderConst L * (η t) ^ (1 + ν) / (2 * (1 + ν)) +
        2 ^ (3 - (ν + p)) * avgHolderConst L * σ ^ p * (η t) ^ (1 + ν) /
          ((1 + ν) * (b t : ℝ) ^ (p - 1)) := by
    dsimp only [cCurv]
    have hb_ne : (b t : ℝ) ^ (p - 1) ≠ 0 :=
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (hP.b_pos t)) _).ne'
    rw [hη_split]
    field_simp [h1ν_pos.ne', hb_ne]
    ring
  calc μ[fun ω' ↦ erm f (W (t + 1) ω') | pastSigma ℱ t] ω
      ≤ μ[F_fn + η t • I_fn + cCurv • D_fn | pastSigma ℱ t] ω := hm
    _ = (μ[F_fn | pastSigma ℱ t] ω + η t * μ[I_fn | pastSigma ℱ t] ω) +
          cCurv * μ[D_fn | pastSigma ℱ t] ω := by
          rw [ha1, ha2, his, hds]
    _ ≤ (erm f (W t ω) + η t * (-‖ermGrad grad (W t ω)‖ ^ 2)) +
          cCurv * ((1 + ν) / 2 * ‖ermGrad grad (W t ω)‖ ^ 2 + (1 - ν) / 2 +
            2 ^ (3 - (ν + p)) * σ ^ p / (b t : ℝ) ^ (p - 1)) := by
          rw [herm_val, hI_val]; linarith
    _ = _ := halg

/-- Lemma 3.1(ii) (`\label{lem:sgd_descent}`(ii)): strict conditional expectation descent inequality
when `0 < η t`, `1 + ν ≤ p`, `(η t) ^ ν < 2 / avgHolderConst L`, and
`∀ᵐ ω ∂μ, ermGrad grad (W t ω) ≠ 0`. -/
theorem sgd_condExp_erm_succ_lt {N : ℕ} {ν p σ : ℝ} {L fStar : Fin N → ℝ}
    {f : Fin N → Matrix m n ℝ → ℝ} {grad : Fin N → Matrix m n ℝ → Matrix m n ℝ}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ] {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {b : ℕ → ℕ} {η : ℕ → ℝ} {g : Ξ → Matrix m n ℝ → Matrix m n ℝ}
    {W : ℕ → Ω → Matrix m n ℝ} {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ}
    (hA : HolderErmAssumption ν L f grad fStar)
    (hP : StochasticBatchProcess μ ℱ p σ b (ermGrad grad) g W ξ)
    (hW : ∀ t : ℕ, ∀ ω : Ω,
      W (t + 1) ω = W t ω - η t • miniBatchGrad (b t) g (ξ t ω) (W t ω))
    (hη : ∀ t : ℕ, 0 < η t) (h1νp : 1 + ν ≤ p) {t : ℕ}
    (hη_small : (η t) ^ ν < 2 / avgHolderConst L)
    (hne : ∀ᵐ ω ∂μ, ermGrad grad (W t ω) ≠ 0) :
    ∀ᵐ ω ∂μ,
      μ[fun ω' ↦ erm f (W (t + 1) ω') | pastSigma ℱ t] ω <
        erm f (W t ω) +
          (1 - ν) * avgHolderConst L * (η t) ^ (1 + ν) / (2 * (1 + ν)) +
          2 ^ (3 - (ν + p)) * avgHolderConst L * σ ^ p * (η t) ^ (1 + ν) /
            ((1 + ν) * (b t : ℝ) ^ (p - 1)) := by
  have hL_pos : 0 < avgHolderConst L := hA.avgHolderConst_pos
  have hcoef_pos : 0 < 1 - avgHolderConst L * (η t) ^ ν / 2 := by
    linarith [(lt_div_iff₀' hL_pos).mp hη_small]
  filter_upwards [sgd_condExp_erm_succ_le hA hP hW hη h1νp t, hne] with ω hle hneω
  have hdrop_pos : 0 < η t * (1 - avgHolderConst L * (η t) ^ ν / 2) *
      ‖ermGrad grad (W t ω)‖ ^ 2 :=
    mul_pos (mul_pos (hη t) hcoef_pos) (sq_pos_of_pos (norm_pos_iff.mpr hneω))
  linarith

/-- Asymptotic `ε`-descent corollary of Lemma 3.1 (`\label{lem:sgd_descent}`, `L508`): if
`1 + ν ≤ p`, `(η t) ^ (1 + ν) → 0`, `(η t) ^ (1 + ν) / (b t) ^ (p - 1) → 0`, and
`∀ t, ∀ᵐ ω ∂μ, ermGrad grad (W t ω) ≠ 0`, then for every `ε > 0` there exists `t₀ : ℕ` such that
for all `t ≥ t₀`, `(η t) ^ ν < 2 / avgHolderConst L` and
`μ[erm f (W (t + 1)) | pastSigma ℱ t] < erm f (W t) + ε` almost surely. -/
theorem sgd_eventually_condExp_erm_succ_lt_add {N : ℕ} {ν p σ : ℝ} {L fStar : Fin N → ℝ}
    {f : Fin N → Matrix m n ℝ → ℝ} {grad : Fin N → Matrix m n ℝ → Matrix m n ℝ}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ] {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {b : ℕ → ℕ} {η : ℕ → ℝ} {g : Ξ → Matrix m n ℝ → Matrix m n ℝ}
    {W : ℕ → Ω → Matrix m n ℝ} {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ}
    (hA : HolderErmAssumption ν L f grad fStar)
    (hP : StochasticBatchProcess μ ℱ p σ b (ermGrad grad) g W ξ)
    (hW : ∀ t : ℕ, ∀ ω : Ω,
      W (t + 1) ω = W t ω - η t • miniBatchGrad (b t) g (ξ t ω) (W t ω))
    (hη : ∀ t : ℕ, 0 < η t) (h1νp : 1 + ν ≤ p)
    (hη_tendsto : Tendsto (fun t ↦ (η t) ^ (1 + ν)) atTop (𝓝 0))
    (hbatch_tendsto : Tendsto (fun t ↦ (η t) ^ (1 + ν) / (b t : ℝ) ^ (p - 1)) atTop (𝓝 0))
    (hne : ∀ t : ℕ, ∀ᵐ ω ∂μ, ermGrad grad (W t ω) ≠ 0) :
    ∀ ε > 0, ∃ t₀ : ℕ, ∀ t ≥ t₀,
      (η t) ^ ν < 2 / avgHolderConst L ∧
        ∀ᵐ ω ∂μ, μ[fun ω' ↦ erm f (W (t + 1) ω') | pastSigma ℱ t] ω < erm f (W t ω) + ε := by
  intro ε hε
  have h1ν_pos : 0 < 1 + ν := by linarith [hA.nu_pos]
  have hL_pos : 0 < avgHolderConst L := hA.avgHolderConst_pos
  have hη_nu_tendsto : Tendsto (fun t ↦ (η t) ^ ν) atTop (𝓝 0) := by
    have hexp_pos : 0 < ν / (1 + ν) := div_pos hA.nu_pos h1ν_pos
    have hc := ((Real.continuous_rpow_const hexp_pos.le).tendsto 0).comp hη_tendsto
    rw [Real.zero_rpow hexp_pos.ne'] at hc
    refine hc.congr fun t ↦ ?_
    dsimp only [Function.comp_def]
    rw [← Real.rpow_mul (hη t).le, mul_div_cancel₀ _ h1ν_pos.ne']
  let c₁ : ℝ := (1 - ν) * avgHolderConst L / (2 * (1 + ν))
  let c₂ : ℝ := 2 ^ (3 - (ν + p)) * avgHolderConst L * σ ^ p / (1 + ν)
  have herr_tendsto : Tendsto
      (fun t ↦ c₁ * (η t) ^ (1 + ν) + c₂ * ((η t) ^ (1 + ν) / (b t : ℝ) ^ (p - 1)))
      atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      (hη_tendsto.const_mul c₁).add (hbatch_tendsto.const_mul c₂)
  have hev1 : ∀ᶠ t in atTop, (η t) ^ ν < 2 / avgHolderConst L :=
    hη_nu_tendsto.eventually (Iio_mem_nhds (div_pos zero_lt_two hL_pos))
  have hev2 : ∀ᶠ t in atTop,
      c₁ * (η t) ^ (1 + ν) + c₂ * ((η t) ^ (1 + ν) / (b t : ℝ) ^ (p - 1)) < ε :=
    herr_tendsto.eventually (Iio_mem_nhds hε)
  obtain ⟨t₀, ht₀⟩ := Filter.eventually_atTop.mp (hev1.and hev2)
  refine ⟨t₀, fun t ht ↦ ?_⟩
  obtain ⟨hsmall, herr_lt⟩ := ht₀ t ht
  refine ⟨hsmall, ?_⟩
  filter_upwards [sgd_condExp_erm_succ_lt hA hP hW hη h1νp hsmall (hne t)] with ω hlt
  have hb_ne : (b t : ℝ) ^ (p - 1) ≠ 0 :=
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (hP.b_pos t)) _).ne'
  have herr_eq : (1 - ν) * avgHolderConst L * (η t) ^ (1 + ν) / (2 * (1 + ν)) +
      2 ^ (3 - (ν + p)) * avgHolderConst L * σ ^ p * (η t) ^ (1 + ν) /
        ((1 + ν) * (b t : ℝ) ^ (p - 1)) =
      c₁ * (η t) ^ (1 + ν) + c₂ * ((η t) ^ (1 + ν) / (b t : ℝ) ^ (p - 1)) := by
    dsimp only [c₁, c₂]
    field_simp [h1ν_pos.ne', hb_ne]
  linarith

end SgdDescentProperty

end Papers.arxiv_2603_15059

end
