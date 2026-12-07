module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Alekseev, "Spectral Structure of the
   Mixed Hessian of the Dispersionless Toda $τ$-Function", arXiv:2603.23424 (v2),
   https://arxiv.org/abs/2603.23424. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_23424.InverseMap
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Order.IntermediateValue

/-!
# Trigonometric Raney Integral Representation and Probability Measure

Constructive proof under standard Lean axioms of `\label{lem:raney-moment-input}` in
`\ref{sec:regime-2}` of `arXiv:2603.23424v2`: trigonometric parametrization (`tauS`, `raneyCurveR`,
`raneyCurveT`, `raneyCurveTExt`, `raneyCurveU`, `raneyTheta`), Laurent residue evaluation
(`trig_integral_raneyCoeff`), signed Raney density (`raneyDensity`,
`integral_pow_mul_raneyDensity`), and Borel probability measure (`raneyMeasure`,
`raneyProbMeasure`, `integral_pow_raneyProbMeasure`).
-/

@[expose] public section
open Filter MeasureTheory Topology
open scoped ENNReal Real Topology
namespace Papers.arxiv_2603_23424

section TrigParametrization

/-- Right endpoint $\tau_s := \zeta_c^{-1} = \frac{s^s}{(s-1)^{s-1}}$ of the Raney support. -/
noncomputable def tauS (s : ℕ) : ℝ := (zetaC s)⁻¹
theorem tauS_eq (s : ℕ) : tauS s = (s : ℝ) ^ s / (s - 1 : ℝ) ^ (s - 1) := inv_zetaC_eq s
theorem tauS_pos {s : ℕ} (hs : 2 ≤ s) : 0 < tauS s := inv_pos.mpr (zetaC_pos hs)
/-- Trigonometric radius $r_s(\theta) := \frac{\sin(s\theta)}{\sin((s-1)\theta)}$. -/
noncomputable def raneyCurveR (s : ℕ) (θ : ℝ) : ℝ :=
  Real.sin ((s : ℝ) * θ) / Real.sin (((s - 1 : ℕ) : ℝ) * θ)
theorem raneyCurveR_def (s : ℕ) (θ : ℝ) :
    raneyCurveR s θ = Real.sin ((s : ℝ) * θ) / Real.sin (((s - 1 : ℕ) : ℝ) * θ) := by rfl
/-- Trigonometric parametrization $T_s(\theta)$. -/
noncomputable def raneyCurveT (s : ℕ) (θ : ℝ) : ℝ :=
  (Real.sin ((s : ℝ) * θ)) ^ s / (Real.sin θ * (Real.sin (((s - 1 : ℕ) : ℝ) * θ)) ^ (s - 1))
theorem raneyCurveT_def (s : ℕ) (θ : ℝ) :
    raneyCurveT s θ =
      (Real.sin ((s : ℝ) * θ)) ^ s / (Real.sin θ * (Real.sin (((s - 1 : ℕ) : ℝ) * θ)) ^ (s - 1)) :=
  by rfl
/-- Continuous extension of `raneyCurveT s` to $[0, \pi/s]$ taking $\tau_s$ at $0$. -/
noncomputable def raneyCurveTExt (s : ℕ) (θ : ℝ) : ℝ := if θ = 0 then tauS s else raneyCurveT s θ
@[simp] theorem raneyCurveTExt_zero (s : ℕ) : raneyCurveTExt s 0 = tauS s := by
  simp [raneyCurveTExt]
theorem raneyCurveTExt_eq_of_ne_zero (s : ℕ) {θ : ℝ} (hθ : θ ≠ 0) :
    raneyCurveTExt s θ = raneyCurveT s θ := by simp [raneyCurveTExt, hθ]
/-- Complex curve $u_s(\theta) := r_s(\theta) e^{i\theta}$. -/
noncomputable def raneyCurveU (s : ℕ) (θ : ℝ) : ℂ :=
  (raneyCurveR s θ : ℂ) * Complex.exp (Complex.I * θ)

private lemma pow_pred {α : Type*} [Monoid α] (x : α) {n : ℕ} (hn : 1 ≤ n) :
    x ^ n = x * x ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
private lemma sub_one_cast {s : ℕ} (hs : 2 ≤ s) : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
  rw [Nat.cast_sub (by omega), Nat.cast_one]
private lemma sin_pos_on_Ioo {s : ℕ} (hs : 2 ≤ s) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / s)) :
    0 < Real.sin θ ∧ 0 < Real.sin (((s - 1 : ℕ) : ℝ) * θ) ∧
      0 < Real.sin ((s : ℝ) * θ) ∧ Real.sin θ ≤ Real.sin (((s - 1 : ℕ) : ℝ) * θ) := by
  have hs0 : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  have hs2 : (2 : ℝ) ≤ s := Nat.ofNat_le_cast.mpr hs
  have hst : (s : ℝ) * θ < Real.pi := (lt_div_iff₀' hs0).mp hθ.2
  have hm : ((s - 1 : ℕ) : ℝ) * θ = (s : ℝ) * θ - θ := by rw [sub_one_cast hs]; ring
  have h2θ : 2 * θ ≤ (s : ℝ) * θ := mul_le_mul_of_nonneg_right hs2 hθ.1.le
  refine ⟨Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.1, Real.pi_pos]),
    Real.sin_pos_of_pos_of_lt_pi (by rw [hm]; linarith [hθ.1]) (by rw [hm]; linarith [hθ.1]),
    Real.sin_pos_of_pos_of_lt_pi (mul_pos hs0 hθ.1) hst, ?_⟩
  rcases le_or_gt (((s - 1 : ℕ) : ℝ) * θ) (Real.pi / 2) with h | h
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hθ.1, Real.pi_pos]) h
      (by rw [hm]; linarith)
  · rw [← Real.sin_pi_sub (((s - 1 : ℕ) : ℝ) * θ)]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hθ.1, Real.pi_pos])
      (by rw [hm]; linarith) (by linarith)
theorem raneyCurveR_pos {s : ℕ} (hs : 2 ≤ s) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / s)) :
    0 < raneyCurveR s θ := div_pos (sin_pos_on_Ioo hs hθ).2.2.1 (sin_pos_on_Ioo hs hθ).2.1
theorem raneyCurveT_pos {s : ℕ} (hs : 2 ≤ s) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / s)) :
    0 < raneyCurveT s θ := by
  obtain ⟨_, _, _, _⟩ := sin_pos_on_Ioo hs hθ; rw [raneyCurveT]; positivity
theorem raneyCurveT_eq_raneyCurveR_pow {s : ℕ} (hs : 2 ≤ s) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / s)) :
    raneyCurveT s θ = raneyCurveR s θ ^ s * (Real.sin (((s - 1 : ℕ) : ℝ) * θ) / Real.sin θ) := by
  obtain ⟨h1, h2, _, _⟩ := sin_pos_on_Ioo hs hθ
  set a := Real.sin θ; set b := Real.sin (((s - 1 : ℕ) : ℝ) * θ)
  rw [raneyCurveT, raneyCurveR, div_pow, pow_pred b (n := s) (by omega)]
  change _ / (a * b ^ (s - 1)) = _ / (b * b ^ (s - 1)) * (b / a)
  field_simp [h1.ne', h2.ne', pow_ne_zero (s - 1) h2.ne']
theorem raneyCurveR_pow_le_raneyCurveT {s : ℕ} (hs : 2 ≤ s) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / s)) : raneyCurveR s θ ^ s ≤ raneyCurveT s θ := by
  obtain ⟨h1, _, _, hle⟩ := sin_pos_on_Ioo hs hθ; rw [raneyCurveT_eq_raneyCurveR_pow hs hθ]
  exact le_mul_of_one_le_right (pow_nonneg (raneyCurveR_pos hs hθ).le s) ((one_le_div h1).mpr hle)
private lemma hasDerivAt_sin_mul (c θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sin (c * t)) (c * Real.cos (c * θ)) θ := by
  simpa [Function.comp_def, mul_comm] using
    (Real.hasDerivAt_sin (c * θ)).comp θ ((hasDerivAt_id θ).const_mul c)
private lemma differentiableAt_raneyCurveT {s : ℕ} {θ : ℝ}
    (h1 : Real.sin θ ≠ 0) (h2 : Real.sin (((s - 1 : ℕ) : ℝ) * θ) ≠ 0) :
    DifferentiableAt ℝ (raneyCurveT s) θ :=
  ((hasDerivAt_sin_mul s θ).pow s).differentiableAt.div
    (Real.differentiable_sin.differentiableAt.mul
      ((hasDerivAt_sin_mul ((s - 1 : ℕ) : ℝ) θ).pow (s - 1)).differentiableAt)
    (mul_ne_zero h1 (pow_ne_zero _ h2))
/-- Exact logarithmic derivative identity for `raneyCurveT s` on `(0, π/s)`. -/
theorem raneyCurveT_deriv_identity {s : ℕ} (hs : 2 ≤ s) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / s)) :
    Real.sin θ * Real.sin (((s - 1 : ℕ) : ℝ) * θ) * Real.sin ((s : ℝ) * θ) *
        deriv (raneyCurveT s) θ / raneyCurveT s θ =
      -((s : ℝ) ^ 2 * Real.sin (((s - 1 : ℕ) : ℝ) * θ) ^ 2 * Real.sin θ ^ 2 +
        (((s : ℝ) - 1) * Real.cos (((s - 1 : ℕ) : ℝ) * θ) * Real.sin θ -
          Real.sin (((s - 1 : ℕ) : ℝ) * θ) * Real.cos θ) ^ 2) := by
  obtain ⟨h1, h2, h3, _⟩ := sin_pos_on_Ioo hs hθ
  have hd : HasDerivAt (raneyCurveT s) _ θ := (((hasDerivAt_sin_mul s θ).pow s).div
    ((Real.hasDerivAt_sin θ).mul ((hasDerivAt_sin_mul ((s - 1 : ℕ) : ℝ) θ).pow (s - 1)))
    (mul_ne_zero h1.ne' (pow_ne_zero _ h2.ne'))).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)
  simp only [Pi.mul_apply, Pi.pow_apply] at hd; rw [hd.deriv, raneyCurveT]
  have hsp : (s : ℝ) * θ = θ + ((s - 1 : ℕ) : ℝ) * θ := by rw [sub_one_cast hs]; ring
  set A := Real.sin θ; set C₁ := Real.cos θ; set B := Real.sin (((s - 1 : ℕ) : ℝ) * θ)
  set C₂ := Real.cos (((s - 1 : ℕ) : ℝ) * θ); set S := Real.sin ((s : ℝ) * θ)
  have hS : S = A * C₂ + C₁ * B := by change Real.sin ((s : ℝ) * θ) = _; rw [hsp, Real.sin_add]
  have hC : Real.cos ((s : ℝ) * θ) = C₁ * C₂ - A * B := by rw [hsp, Real.cos_add]
  rw [pow_pred S (n := s) (by omega), pow_pred B (n := s - 1) (by omega)]
  field_simp [h1.ne', h2.ne', h3.ne', pow_ne_zero (s - 1) h3.ne', pow_ne_zero (s - 1 - 1) h2.ne']
  rw [sub_one_cast hs, hS, hC]; ring
/-- Negativity of `deriv (raneyCurveT s) θ` on `(0, π/s)`. -/
theorem deriv_raneyCurveT_neg {s : ℕ} (hs : 2 ≤ s) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / s)) : deriv (raneyCurveT s) θ < 0 := by
  obtain ⟨h1, h2, h3, _⟩ := sin_pos_on_Ioo hs hθ; have hT := raneyCurveT_pos hs hθ
  have hmul : Real.sin θ * Real.sin (((s - 1 : ℕ) : ℝ) * θ) * Real.sin ((s : ℝ) * θ) *
      deriv (raneyCurveT s) θ < 0 := by
    rw [(div_eq_iff hT.ne').mp (raneyCurveT_deriv_identity hs hθ)]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) hT
  exact (mul_neg_iff.mp hmul).elim (·.2) fun h ↦ absurd (by positivity) h.1.not_gt
private lemma tendsto_sin_mul_div (c : ℝ) :
    Tendsto (fun θ : ℝ ↦ Real.sin (c * θ) / θ) (𝓝[≠] 0) (𝓝 c) :=
  ((hasDerivAt_sin_mul c 0).tendsto_slope.congr fun _ ↦ by
    simp [slope_def_field]).trans_eq (by simp)
theorem tendsto_raneyCurveR_zero {s : ℕ} (hs : 2 ≤ s) :
    Tendsto (raneyCurveR s) (𝓝[≠] 0) (𝓝 (MVal s)) := by
  rw [← show (s : ℝ) / ((s - 1 : ℕ) : ℝ) = MVal s by rw [sub_one_cast hs, MVal_def]]
  exact ((tendsto_sin_mul_div (s : ℝ)).div (tendsto_sin_mul_div ((s - 1 : ℕ) : ℝ))
    (Nat.cast_ne_zero.mpr (by omega))).congr' (eventually_of_mem self_mem_nhdsWithin fun _ hθ ↦ by
      dsimp; rw [raneyCurveR, div_div_div_cancel_right₀ hθ])
theorem tendsto_raneyCurveT_zero {s : ℕ} (hs : 2 ≤ s) :
    Tendsto (raneyCurveT s) (𝓝[≠] 0) (𝓝 (tauS s)) := by
  rw [← show (s : ℝ) ^ s / (1 * ((s - 1 : ℕ) : ℝ) ^ (s - 1)) = tauS s by
    rw [one_mul, sub_one_cast hs, tauS_eq]]
  refine (((tendsto_sin_mul_div (s : ℝ)).pow s).div ((tendsto_sin_mul_div 1).mul
    ((tendsto_sin_mul_div ((s - 1 : ℕ) : ℝ)).pow (s - 1))) (mul_ne_zero one_ne_zero
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))))).congr'
    (eventually_of_mem self_mem_nhdsWithin fun θ (hθ : θ ≠ 0) ↦ ?_)
  dsimp; rw [raneyCurveT, one_mul, div_pow, div_pow, pow_pred θ (n := s) (by omega)]
  field_simp [hθ, pow_ne_zero (s - 1) hθ]
private lemma pi_div_sin_pos {s : ℕ} (hs : 2 ≤ s) :
    0 < Real.sin (Real.pi / s) ∧ Real.sin (((s - 1 : ℕ) : ℝ) * (Real.pi / s)) ≠ 0 := by
  have hs0 : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  have hpos := Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hs0)
    (div_lt_self Real.pi_pos (Nat.one_lt_cast.mpr hs))
  exact ⟨hpos, by rw [show ((s - 1 : ℕ) : ℝ) * (Real.pi / s) = Real.pi - Real.pi / s by
    rw [sub_one_cast hs]; field_simp [hs0.ne'], Real.sin_pi_sub]; exact hpos.ne'⟩
theorem continuousAt_raneyCurveR_pi_div {s : ℕ} (hs : 2 ≤ s) :
    ContinuousAt (raneyCurveR s) (Real.pi / s) ∧ raneyCurveR s (Real.pi / s) = 0 :=
  ⟨(hasDerivAt_sin_mul s _).continuousAt.div
      (hasDerivAt_sin_mul ((s - 1 : ℕ) : ℝ) _).continuousAt (pi_div_sin_pos hs).2,
    by rw [raneyCurveR, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega)), Real.sin_pi, zero_div]⟩
theorem continuousAt_raneyCurveT_pi_div {s : ℕ} (hs : 2 ≤ s) :
    ContinuousAt (raneyCurveT s) (Real.pi / s) ∧ raneyCurveT s (Real.pi / s) = 0 :=
  ⟨((hasDerivAt_sin_mul s _).continuousAt.pow s).div (Real.continuous_sin.continuousAt.mul
      ((hasDerivAt_sin_mul ((s - 1 : ℕ) : ℝ) _).continuousAt.pow (s - 1)))
      (mul_ne_zero (pi_div_sin_pos hs).1.ne' (pow_ne_zero _ (pi_div_sin_pos hs).2)),
    by rw [raneyCurveT, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega)), Real.sin_pi,
      zero_pow (by omega), zero_div]⟩
@[simp] theorem raneyCurveTExt_pi_div {s : ℕ} (hs : 2 ≤ s) :
    raneyCurveTExt s (Real.pi / s) = 0 := by
  rw [raneyCurveTExt_eq_of_ne_zero s (by positivity), (continuousAt_raneyCurveT_pi_div hs).2]
/-- Continuity of `raneyCurveTExt s` on `[0, π / s]`. -/
theorem continuousOn_raneyCurveTExt {s : ℕ} (hs : 2 ≤ s) :
    ContinuousOn (raneyCurveTExt s) (Set.Icc 0 (Real.pi / s)) := fun θ hθ ↦ by
  rcases eq_or_ne θ 0 with rfl | hθ0
  · rw [ContinuousWithinAt, raneyCurveTExt_zero, Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    obtain ⟨δ, hδ0, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp (tendsto_raneyCurveT_zero hs) ε hε
    exact ⟨δ, hδ0, fun {t} _ ht ↦ if ht0 : t = 0 then by subst ht0; simpa using hε
      else by simpa [raneyCurveTExt_eq_of_ne_zero s ht0] using hδ ht0 ht⟩
  · have hpos : 0 < θ := lt_of_le_of_ne hθ.1 hθ0.symm
    have hev : raneyCurveTExt s =ᶠ[𝓝 θ] raneyCurveT s :=
      eventually_of_mem (isOpen_Ioi.mem_nhds hpos) fun _ ht ↦ raneyCurveTExt_eq_of_ne_zero s ht.ne'
    rcases lt_or_eq_of_le hθ.2 with hlt | rfl
    · exact ((differentiableAt_raneyCurveT (sin_pos_on_Ioo hs ⟨hpos, hlt⟩).1.ne'
        (sin_pos_on_Ioo hs ⟨hpos, hlt⟩).2.1.ne').continuousAt.congr hev.symm).continuousWithinAt
    · exact ((continuousAt_raneyCurveT_pi_div hs).1.congr hev.symm).continuousWithinAt
/-- Strict decreasing monotonicity of `raneyCurveTExt s` on `[0, π / s]`. -/
theorem strictAntiOn_raneyCurveTExt {s : ℕ} (hs : 2 ≤ s) :
    StrictAntiOn (raneyCurveTExt s) (Set.Icc 0 (Real.pi / s)) :=
  strictAntiOn_of_deriv_neg (convex_Icc 0 (Real.pi / s)) (continuousOn_raneyCurveTExt hs)
    fun θ hθ ↦ by
      rw [interior_Icc] at hθ
      have hev : raneyCurveTExt s =ᶠ[𝓝 θ] raneyCurveT s :=
        eventually_of_mem (isOpen_Ioi.mem_nhds hθ.1) fun _ ht ↦
          raneyCurveTExt_eq_of_ne_zero s ht.ne'
      rw [hev.deriv_eq]
      exact deriv_raneyCurveT_neg hs hθ
theorem strictAntiOn_raneyCurveT {s : ℕ} (hs : 2 ≤ s) :
    StrictAntiOn (raneyCurveT s) (Set.Ioo 0 (Real.pi / s)) := fun _ h₁ _ h₂ hlt ↦ by
  simpa only [raneyCurveTExt_eq_of_ne_zero s h₁.1.ne', raneyCurveTExt_eq_of_ne_zero s h₂.1.ne']
    using strictAntiOn_raneyCurveTExt hs (Set.Ioo_subset_Icc_self h₁)
      (Set.Ioo_subset_Icc_self h₂) hlt
theorem image_Icc_raneyCurveTExt {s : ℕ} (hs : 2 ≤ s) :
    raneyCurveTExt s '' Set.Icc 0 (Real.pi / s) = Set.Icc 0 (tauS s) := by
  simpa [raneyCurveTExt_zero, raneyCurveTExt_pi_div hs] using
    (continuousOn_raneyCurveTExt hs).image_Icc_of_antitoneOn (by positivity)
      (strictAntiOn_raneyCurveTExt hs).antitoneOn
/-- Bijection `(0, π / s) ↔ (0, τ_s)` via `raneyCurveT s`. -/
theorem bijOn_raneyCurveT {s : ℕ} (hs : 2 ≤ s) :
    Set.BijOn (raneyCurveT s) (Set.Ioo 0 (Real.pi / s)) (Set.Ioo 0 (tauS s)) := by
  have himg := (continuousOn_raneyCurveTExt hs).image_Ioo_of_strictAntiOn (by positivity)
    (strictAntiOn_raneyCurveTExt hs)
  rw [raneyCurveTExt_zero, raneyCurveTExt_pi_div hs] at himg
  rw [← (Set.EqOn.image_eq fun _ (hθ : _ ∈ Set.Ioo 0 (Real.pi / s)) ↦
    (raneyCurveTExt_eq_of_ne_zero s hθ.1.ne').symm).trans himg]
  exact (strictAntiOn_raneyCurveT hs).injOn.bijOn_image
/-- Continuous inverse angle $\theta_s : [0, \tau_s] \to [0, \pi/s]$ to $T_s$. -/
noncomputable def raneyTheta (s : ℕ) (x : ℝ) : ℝ :=
  Function.invFunOn (raneyCurveTExt s) (Set.Icc 0 (Real.pi / s)) x
theorem raneyTheta_mem_Icc {s : ℕ} (hs : 2 ≤ s) {x : ℝ} (hx : x ∈ Set.Icc 0 (tauS s)) :
    raneyTheta s x ∈ Set.Icc 0 (Real.pi / s) :=
  Function.invFunOn_mem (by rw [← image_Icc_raneyCurveTExt hs] at hx; exact hx)
theorem raneyCurveTExt_raneyTheta {s : ℕ} (hs : 2 ≤ s) {x : ℝ} (hx : x ∈ Set.Icc 0 (tauS s)) :
    raneyCurveTExt s (raneyTheta s x) = x :=
  Function.invFunOn_eq (by rw [← image_Icc_raneyCurveTExt hs] at hx; exact hx)
theorem raneyTheta_raneyCurveTExt {s : ℕ} (hs : 2 ≤ s) {θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 (Real.pi / s)) : raneyTheta s (raneyCurveTExt s θ) = θ :=
  (strictAntiOn_raneyCurveTExt hs).injOn.leftInvOn_invFunOn hθ
theorem raneyTheta_raneyCurveT {s : ℕ} (hs : 2 ≤ s) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / s)) :
    raneyTheta s (raneyCurveT s θ) = θ :=
  raneyCurveTExt_eq_of_ne_zero s hθ.1.ne' ▸
    raneyTheta_raneyCurveTExt hs (Set.Ioo_subset_Icc_self hθ)
theorem raneyTheta_mem_Ioo {s : ℕ} (hs : 2 ≤ s) {x : ℝ} (hx : x ∈ Set.Ioo 0 (tauS s)) :
    raneyTheta s x ∈ Set.Ioo 0 (Real.pi / s) := by
  obtain ⟨θ, hθ, rfl⟩ := (bijOn_raneyCurveT hs).surjOn hx; rwa [raneyTheta_raneyCurveT hs hθ]
theorem raneyCurveT_raneyTheta {s : ℕ} (hs : 2 ≤ s) {x : ℝ} (hx : x ∈ Set.Ioo 0 (tauS s)) :
    raneyCurveT s (raneyTheta s x) = x := by
  obtain ⟨θ, hθ, rfl⟩ := (bijOn_raneyCurveT hs).surjOn hx; rw [raneyTheta_raneyCurveT hs hθ]
/-- Continuity of the inverse parametrization `raneyTheta s` on `[0, τ_s]`. -/
theorem continuousOn_raneyTheta {s : ℕ} (hs : 2 ≤ s) :
    ContinuousOn (raneyTheta s) (Set.Icc 0 (tauS s)) := by
  refine continuousOn_iff_isClosed.2 fun C hC ↦
    ⟨_, ((isCompact_Icc.inter_left hC).image_of_continuousOn
      ((continuousOn_raneyCurveTExt hs).mono Set.inter_subset_right)).isClosed, ?_⟩
  ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image]
  exact ⟨fun ⟨hxC, hxI⟩ ↦ ⟨⟨raneyTheta s x, ⟨hxC, raneyTheta_mem_Icc hs hxI⟩,
      raneyCurveTExt_raneyTheta hs hxI⟩, hxI⟩,
    fun ⟨⟨_, ⟨hθC, hθK⟩, h⟩, hxI⟩ ↦ ⟨by rwa [← h, raneyTheta_raneyCurveTExt hs hθK], hxI⟩⟩
theorem strictAntiOn_raneyTheta {s : ℕ} (hs : 2 ≤ s) :
    StrictAntiOn (raneyTheta s) (Set.Icc 0 (tauS s)) := fun _ hx _ hy hxy ↦
  not_le.mp fun hle ↦ hxy.not_ge <| by
    simpa [raneyCurveTExt_raneyTheta hs hx, raneyCurveTExt_raneyTheta hs hy] using
      (strictAntiOn_raneyCurveTExt hs).antitoneOn (raneyTheta_mem_Icc hs hx)
        (raneyTheta_mem_Icc hs hy) hle

end TrigParametrization

section ComplexIntegral

/-- Exact complex factor identity $u_s(\theta) - 1 = \frac{\sin\theta}{\sin((s-1)\theta)}
e^{i s \theta}$. -/
theorem raneyCurveU_sub_one {s : ℕ} (hs : 2 ≤ s) {θ : ℝ}
    (hθ : Real.sin (((s - 1 : ℕ) : ℝ) * θ) ≠ 0) :
    raneyCurveU s θ - 1 = ((Real.sin θ / Real.sin (((s - 1 : ℕ) : ℝ) * θ) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((s : ℂ) * θ)) := by
  have hs_split : (s : ℝ) * θ = θ + ((s - 1 : ℕ) : ℝ) * θ := by rw [sub_one_cast hs]; ring
  rw [raneyCurveU, raneyCurveR, mul_comm Complex.I (θ : ℂ), mul_comm Complex.I ((s : ℂ) * θ),
    show ((s : ℂ) * θ) = (((s : ℝ) * θ : ℝ) : ℂ) by push_cast; rfl]
  have hsin := hs_split ▸ Real.sin_add θ (((s - 1 : ℕ) : ℝ) * θ)
  have hcos := hs_split ▸ Real.cos_add θ (((s - 1 : ℕ) : ℝ) * θ)
  set S₁ := Real.sin θ; set C₁ := Real.cos θ; set S₂ := Real.sin (((s - 1 : ℕ) : ℝ) * θ)
  set S₃ := Real.sin ((s : ℝ) * θ); set C₃ := Real.cos ((s : ℝ) * θ)
  apply Complex.ext <;> simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, zero_mul, add_zero,
    sub_zero, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  · change S₃ / S₂ * C₁ - 1 = S₁ / S₂ * C₃
    field_simp [hθ]; rw [hsin, hcos]; linear_combination S₂ * Real.sin_sq_add_cos_sq θ
  · change S₃ / S₂ * S₁ = S₁ / S₂ * S₃; ring
/-- Identity $u_s(\theta)^s / (u_s(\theta) - 1) = T_s(\theta)$ on `(0, π/s)`. -/
theorem raneyCurveU_pow_div_sub_one {s : ℕ} (hs : 2 ≤ s) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / s)) :
    raneyCurveU s θ ^ s / (raneyCurveU s θ - 1) = (raneyCurveT s θ : ℂ) := by
  obtain ⟨_, h2, _, _⟩ := sin_pos_on_Ioo hs hθ
  rw [raneyCurveU_sub_one hs h2.ne', raneyCurveU, mul_pow, ← Complex.exp_nat_mul,
    show ((s : ℕ) : ℂ) * (Complex.I * θ) = Complex.I * ((s : ℂ) * θ) by ring,
    mul_div_mul_right _ _ (Complex.exp_ne_zero _), ← Complex.ofReal_pow, ← Complex.ofReal_div]
  congr 1; rw [raneyCurveT_eq_raneyCurveR_pow hs hθ, div_eq_mul_inv, inv_div]
theorem raneyCurveU_ne_zero {s : ℕ} (hs : 2 ≤ s) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / s)) :
    raneyCurveU s θ ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr (raneyCurveR_pos hs hθ).ne') (Complex.exp_ne_zero _)
theorem raneyCurveU_ne_one {s : ℕ} (hs : 2 ≤ s) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / s)) :
    raneyCurveU s θ ≠ 1 := fun h ↦ by
  obtain ⟨h1, h2, _, _⟩ := sin_pos_on_Ioo hs hθ
  have heq := raneyCurveU_sub_one hs h2.ne'; rw [h, sub_self] at heq
  exact (div_pos h1 h2).ne' (Complex.ofReal_eq_zero.mp
    ((mul_eq_zero.mp heq.symm).resolve_right (Complex.exp_ne_zero _)))
private lemma differentiableAt_raneyCurveR {s : ℕ} {θ : ℝ}
    (h2 : Real.sin (((s - 1 : ℕ) : ℝ) * θ) ≠ 0) : DifferentiableAt ℝ (raneyCurveR s) θ :=
  (hasDerivAt_sin_mul s θ).differentiableAt.div
    (hasDerivAt_sin_mul ((s - 1 : ℕ) : ℝ) θ).differentiableAt h2
private lemma differentiableAt_raneyCurveU {s : ℕ} {θ : ℝ}
    (h2 : Real.sin (((s - 1 : ℕ) : ℝ) * θ) ≠ 0) : DifferentiableAt ℝ (raneyCurveU s) θ :=
  (differentiableAt_raneyCurveR h2).hasDerivAt.ofReal_comp.differentiableAt.mul
    ((Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul Complex.I).cexp.differentiableAt
/-- Exact imaginary logarithmic derivative $\mathrm{Im}\!\bigl(\frac{u_s'(\theta)}
{u_s(\theta) - 1}\bigr) = s$ on `(0, π/s)`. -/
theorem im_deriv_raneyCurveU_div_sub_one {s : ℕ} (hs : 2 ≤ s) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / s)) :
    Complex.im (deriv (raneyCurveU s) θ / (raneyCurveU s θ - 1)) = s := by
  obtain ⟨h1, h2, _, _⟩ := sin_pos_on_Ioo hs hθ
  let φ : ℝ → ℝ := fun t ↦ Real.sin t / Real.sin (((s - 1 : ℕ) : ℝ) * t)
  let E : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * ((s : ℂ) * t))
  have hφd : DifferentiableAt ℝ φ θ := Real.differentiable_sin.differentiableAt.div
    (hasDerivAt_sin_mul ((s - 1 : ℕ) : ℝ) θ).differentiableAt h2.ne'
  have hEd : HasDerivAt E (Complex.I * (s : ℂ) * E θ) θ := by
    simpa [E, Complex.ofRealCLM_apply, mul_comm, mul_assoc] using
      (((Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (s : ℂ)).const_mul Complex.I).cexp
  have heq := (by simpa using (differentiableAt_raneyCurveU h2.ne').hasDerivAt.sub_const (1 : ℂ) :
    HasDerivAt (fun t ↦ raneyCurveU s t - 1) (deriv (raneyCurveU s) θ) θ).unique
    ((hφd.hasDerivAt.ofReal_comp.mul hEd).congr_of_eventuallyEq (eventually_of_mem
      (isOpen_Ioo.mem_nhds hθ) fun _ ht ↦ raneyCurveU_sub_one hs (sin_pos_on_Ioo hs ht).2.1.ne'))
  have hφ0 : (φ θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (div_pos h1 h2).ne'
  have hE0 : E θ ≠ 0 := Complex.exp_ne_zero _
  rw [show deriv (raneyCurveU s) θ / (raneyCurveU s θ - 1) =
      ((deriv φ θ / φ θ : ℝ) : ℂ) + (s : ℂ) * Complex.I by
    rw [raneyCurveU_sub_one hs h2.ne', heq]
    change (((deriv φ θ : ℝ) : ℂ) * E θ + (φ θ : ℂ) * (Complex.I * (s : ℂ) * E θ)) /
        ((φ θ : ℂ) * E θ) = _; push_cast; field_simp [hφ0, hE0]]; simp
private lemma continuous_exp_I : Continuous fun θ : ℝ ↦ Complex.exp (Complex.I * θ) := by fun_prop
private lemma tendsto_raneyCurveU_zero {s : ℕ} (hs : 2 ≤ s) :
    Tendsto (raneyCurveU s) (𝓝[>] 0) (𝓝 (MVal s : ℂ)) := by
  rw [show raneyCurveU s = fun θ ↦ (raneyCurveR s θ : ℂ) * Complex.exp (Complex.I * θ) from rfl]
  simpa only [Function.comp_def, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] using
    ((Complex.continuous_ofReal.tendsto (MVal s)).comp ((tendsto_raneyCurveR_zero hs).mono_left
      (nhdsWithin_mono 0 fun _ h ↦ ne_of_gt h))).mul
      ((continuous_exp_I.tendsto 0).mono_left nhdsWithin_le_nhds)
private lemma tendsto_raneyCurveU_pi_div {s : ℕ} (hs : 2 ≤ s) :
    Tendsto (raneyCurveU s) (𝓝[<] (Real.pi / s)) (𝓝 0) := by
  obtain ⟨hc, hv⟩ := continuousAt_raneyCurveR_pi_div hs
  rw [show raneyCurveU s = fun θ ↦ (raneyCurveR s θ : ℂ) * Complex.exp (Complex.I * θ) from rfl]
  simpa only [Function.comp_def, hv, Complex.ofReal_zero, zero_mul] using
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp hc.tendsto).mono_left
      nhdsWithin_le_nhds).mul ((continuous_exp_I.tendsto _).mono_left nhdsWithin_le_nhds)

private noncomputable def raneyPoly (s p n : ℕ) : Polynomial ℤ :=
  (1 + Polynomial.X) ^ (s * n + p - 1) * (1 - Polynomial.C ((s : ℤ) - 1) * Polynomial.X)
private lemma raneyPoly_coeff_n {s p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    (raneyPoly s p n).coeff n = raneyCoeff s (p : ℤ) n := by
  let N := s * n + p - 1; have hN1 : N + 1 = s * n + p := by omega
  have hbin : ∀ k, ((1 + Polynomial.X : Polynomial ℤ) ^ N).coeff k = (N.choose k : ℤ) := fun k ↦ by
    rw [add_comm (1 : Polynomial ℤ), Polynomial.coeff_X_add_one_pow]
  rw [show raneyPoly s p n = (1 + Polynomial.X : Polynomial ℤ) ^ N - Polynomial.C ((s : ℤ) - 1) *
      (Polynomial.X * (1 + Polynomial.X : Polynomial ℤ) ^ N) by dsimp only [raneyPoly, N]; ring,
    Polynomial.coeff_sub, Polynomial.coeff_C_mul, hbin]
  rcases n with _ | m
  · simp [raneyCoeff_zero_right]
  · rw [Polynomial.coeff_X_mul, hbin m]
    have hpas : (N.choose (m + 1) : ℤ) = ((N + 1).choose (m + 1) : ℤ) - (N.choose m : ℤ) := by
      have h := congrArg (Nat.cast (R := ℤ)) (Nat.choose_succ_succ' N m); push_cast at h; linarith
    have hch : ((N + 1 : ℕ) : ℤ) * (N.choose m : ℤ) =
        ((m + 1 : ℕ) : ℤ) * ((N + 1).choose (m + 1) : ℤ) := by
      exact_mod_cast (Nat.add_one_mul_choose_eq N m).trans (mul_comm _ _)
    have hr := mul_raneyCoeff_eq_choose s hp (m + 1); rw [← hN1] at hr
    have hN_eq : ((N + 1 : ℕ) : ℤ) = (s : ℤ) * ((m + 1 : ℕ) : ℤ) + (p : ℤ) := by exact_mod_cast hN1
    apply mul_left_cancel₀ (by positivity : ((N + 1 : ℕ) : ℤ) ≠ 0)
    linear_combination ((N + 1 : ℕ) : ℤ) * hpas - (s : ℤ) * hch +
      ((N + 1).choose (m + 1) : ℤ) * hN_eq - hr
private noncomputable def raneyLaurentAntideriv (s p n : ℕ) (u : ℂ) : ℂ :=
  ∑ k ∈ (Finset.range (s * n + p + 1)).erase n, (((raneyPoly s p n).coeff k : ℂ) /
    (((k : ℤ) - (n : ℤ) : ℤ) : ℂ)) * (u - 1) ^ ((k : ℤ) - (n : ℤ))
private lemma raneyLaurentAntideriv_im_ofReal (s p n : ℕ) (x : ℝ) :
    (raneyLaurentAntideriv s p n (x : ℂ)).im = 0 := by
  rw [raneyLaurentAntideriv, Complex.im_sum]; refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [← Complex.ofReal_intCast, ← Complex.ofReal_intCast, ← Complex.ofReal_div,
    ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_zpow, ← Complex.ofReal_mul,
    Complex.ofReal_im]
private lemma raneyLaurentAntideriv_hasDerivAt {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) (n : ℕ)
    {u : ℂ} (hu : u ≠ 1) : HasDerivAt (raneyLaurentAntideriv s p n) (u ^ (s * n + p - 1) *
      ((s : ℂ) - ((s : ℂ) - 1) * u) / (u - 1) ^ (n + 1) -
      (raneyCoeff s (p : ℤ) n : ℂ) / (u - 1)) u := by
  have hsub : u - 1 ≠ 0 := sub_ne_zero.mpr hu
  have hsum : HasDerivAt (raneyLaurentAntideriv s p n) (∑ k ∈ (Finset.range (s * n + p + 1)).erase
      n, ((raneyPoly s p n).coeff k : ℂ) * (u - 1) ^ ((k : ℤ) - (n : ℤ) - 1)) u :=
    HasDerivAt.fun_sum fun k hk ↦ by
      have hm : ((k : ℤ) - (n : ℤ) : ℤ) ≠ 0 := by have := (Finset.mem_erase.mp hk).1; omega
      refine (((hasDerivAt_zpow ((k : ℤ) - (n : ℤ)) (u - 1) (Or.inl hsub)).comp u
        ((hasDerivAt_id u).sub_const 1)).const_mul (((raneyPoly s p n).coeff k : ℂ) /
          (((k : ℤ) - (n : ℤ) : ℤ) : ℂ))).congr_deriv ?_
      simp only [mul_one]; field_simp [Int.cast_ne_zero.mpr hm]
  have h1 : (1 + Polynomial.X : Polynomial ℤ).natDegree ≤ 1 := by compute_degree!
  have h2 : (1 - Polynomial.C ((s : ℤ) - 1) * Polynomial.X : Polynomial ℤ).natDegree ≤ 1 := by
    compute_degree!
  have h3 : ((1 + Polynomial.X : Polynomial ℤ) ^ (s * n + p - 1)).natDegree ≤ s * n + p - 1 :=
    Polynomial.natDegree_pow_le.trans (by nlinarith)
  have hdeg : (raneyPoly s p n).natDegree ≤ s * n + p :=
    Polynomial.natDegree_mul_le.trans (by omega)
  have heval : u ^ (s * n + p - 1) * ((s : ℂ) - ((s : ℂ) - 1) * u) =
      ∑ k ∈ Finset.range (s * n + p + 1), ((raneyPoly s p n).coeff k : ℂ) * (u - 1) ^ k := by
    have hP := Polynomial.eval₂_eq_sum_range' (f := Int.castRingHom ℂ) (x := u - 1)
      (Nat.lt_succ_of_le hdeg)
    simp only [Int.coe_castRingHom] at hP; rw [← hP, raneyPoly]
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_add,
      Polynomial.eval₂_sub, Polynomial.eval₂_one, Polynomial.eval₂_C, Polynomial.eval₂_X]
    simp only [Int.coe_castRingHom, Int.cast_sub, Int.cast_natCast, Int.cast_one]
    rw [show 1 + (u - 1) = u by ring,
      show 1 - ((s : ℂ) - 1) * (u - 1) = (s : ℂ) - ((s : ℂ) - 1) * u by ring]
  rwa [← show u ^ (s * n + p - 1) * ((s : ℂ) - ((s : ℂ) - 1) * u) / (u - 1) ^ (n + 1) -
      (raneyCoeff s (p : ℤ) n : ℂ) / (u - 1) = ∑ k ∈ (Finset.range (s * n + p + 1)).erase n,
      ((raneyPoly s p n).coeff k : ℂ) * (u - 1) ^ ((k : ℤ) - (n : ℤ) - 1) by
    rw [heval, Finset.sum_div, Finset.sum_congr rfl fun k _ ↦ by
        rw [mul_div_assoc, ← zpow_natCast (u - 1) k, ← zpow_natCast (u - 1) (n + 1),
          ← zpow_sub₀ hsub, show (k : ℤ) - ((n + 1 : ℕ) : ℤ) = (k : ℤ) - (n : ℤ) - 1 by
          push_cast; ring],
      ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by nlinarith)), raneyPoly_coeff_n hp n,
      show (n : ℤ) - (n : ℤ) - 1 = -1 by ring, zpow_neg_one, ← div_eq_mul_inv,
      add_sub_cancel_left]] at hsum

private noncomputable def raneyIntegrand (s p n : ℕ) (θ : ℝ) : ℝ :=
  (raneyCurveT s θ) ^ n * (-(deriv (raneyCurveT s) θ) / raneyCurveT s θ) *
    (raneyCurveR s θ) ^ p * Real.sin (p * θ)
private lemma raneyIntegrand_hasDerivAt_im {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) (n : ℕ) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / s)) : HasDerivAt (fun t ↦ (raneyLaurentAntideriv s p n
      (raneyCurveU s t)).im) (raneyIntegrand s p n θ - (raneyCoeff s (p : ℤ) n : ℝ) * s) θ := by
  obtain ⟨h1, h2, _, _⟩ := sin_pos_on_Ioo hs hθ
  set u := raneyCurveU s θ; set T := (raneyCurveT s θ : ℂ)
  let Q := u ^ (s * n + p - 1) * ((s : ℂ) - ((s : ℂ) - 1) * u) / (u - 1) ^ (n + 1)
  have hu_ne1 := raneyCurveU_ne_one hs hθ; have hu_ne0 : u ≠ 0 := raneyCurveU_ne_zero hs hθ
  have hsub_ne : u - 1 ≠ 0 := sub_ne_zero.mpr hu_ne1
  have hT_ne : T ≠ 0 := Complex.ofReal_ne_zero.mpr (raneyCurveT_pos hs hθ).ne'
  have hu_diff := differentiableAt_raneyCurveU h2.ne'
  have him : HasDerivAt (fun t ↦ (raneyLaurentAntideriv s p n (raneyCurveU s t)).im)
      ((Q - (raneyCoeff s (p : ℤ) n : ℂ) / (u - 1)) * deriv (raneyCurveU s) θ).im θ := by
    simpa [Function.comp_def, Complex.imCLM_apply] using Complex.imCLM.hasFDerivAt.comp_hasDerivAt
      θ ((raneyLaurentAntideriv_hasDerivAt hs hp n hu_ne1).comp θ hu_diff.hasDerivAt)
  have hTeq := (differentiableAt_raneyCurveT h1.ne' h2.ne').hasDerivAt.ofReal_comp.unique
    (((hu_diff.hasDerivAt.pow s).div (hu_diff.hasDerivAt.sub_const 1)
      hsub_ne).congr_of_eventuallyEq (eventually_of_mem (isOpen_Ioo.mem_nhds hθ)
      fun _ ht ↦ by simpa using (raneyCurveU_pow_div_sub_one hs ht).symm))
  simp only [Pi.pow_apply] at hTeq
  change ((deriv (raneyCurveT s) θ : ℝ) : ℂ) = ((s : ℂ) * u ^ (s - 1) * deriv (raneyCurveU s) θ *
    (u - 1) - u ^ s * deriv (raneyCurveU s) θ) / (u - 1) ^ 2 at hTeq
  have hT_val : T = u ^ s / (u - 1) := (raneyCurveU_pow_div_sub_one hs hθ).symm
  have hTdT : -((deriv (raneyCurveT s) θ : ℝ) : ℂ) / T =
      ((s : ℂ) - ((s : ℂ) - 1) * u) * deriv (raneyCurveU s) θ / (u * (u - 1)) := by
    rw [div_eq_div_iff hT_ne (mul_ne_zero hu_ne0 hsub_ne), hTeq, hT_val,
      pow_pred u (n := s) (by omega)]; field_simp [hsub_ne]; ring
  have hQ_eq : Q * deriv (raneyCurveU s) θ =
      T ^ n * (-((deriv (raneyCurveT s) θ : ℝ) : ℂ) / T) * u ^ p := by
    have hu_pow : u ^ (s * n + p - 1) * u = u ^ (s * n) * u ^ p := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega), pow_add]
    dsimp only [Q]; rw [hTdT, hT_val, div_pow, ← pow_mul, pow_succ (u - 1) n]
    field_simp [hsub_ne, hu_ne0]
    linear_combination ((s : ℂ) - ((s : ℂ) - 1) * u) * deriv (raneyCurveU s) θ * hu_pow
  have him_Q : (Q * deriv (raneyCurveU s) θ).im = raneyIntegrand s p n θ := by
    have hUp : u ^ p = (raneyCurveR s θ ^ p : ℝ) *
        Complex.exp (((p * θ : ℝ) : ℂ) * Complex.I) := by
      rw [show u = (raneyCurveR s θ : ℂ) * Complex.exp (Complex.I * θ) from rfl, mul_pow,
        ← Complex.exp_nat_mul]; push_cast; congr 2; ring
    rw [hQ_eq, hUp, ← mul_assoc, show T ^ n * (-((deriv (raneyCurveT s) θ : ℝ) : ℂ) / T) *
        (raneyCurveR s θ ^ p : ℝ) = (((raneyCurveT s θ) ^ n * (-(deriv (raneyCurveT s) θ) /
        raneyCurveT s θ) * (raneyCurveR s θ) ^ p : ℝ) : ℂ) by push_cast; rfl,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.exp_ofReal_mul_I_im]; rfl
  have him_res : ((raneyCoeff s (p : ℤ) n : ℂ) / (u - 1) * deriv (raneyCurveU s) θ).im =
      (raneyCoeff s (p : ℤ) n : ℝ) * s := by
    rw [show (raneyCoeff s (p : ℤ) n : ℂ) / (u - 1) * deriv (raneyCurveU s) θ =
      ((raneyCoeff s (p : ℤ) n : ℝ) : ℂ) * (deriv (raneyCurveU s) θ / (u - 1)) by push_cast; ring]
    simp [u, im_deriv_raneyCurveU_div_sub_one hs hθ]
  convert him using 1; rw [sub_mul, Complex.sub_im, him_Q, him_res]
private lemma raneyIntegrand_eq_explicit {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) (n : ℕ) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / s)) : raneyIntegrand s p n θ = (raneyCurveT s θ) ^ n *
      (((s : ℝ) ^ 2 * Real.sin (((s - 1 : ℕ) : ℝ) * θ) ^ 2 * Real.sin θ ^ 2 +
        (((s : ℝ) - 1) * Real.cos (((s - 1 : ℕ) : ℝ) * θ) * Real.sin θ -
          Real.sin (((s - 1 : ℕ) : ℝ) * θ) * Real.cos θ) ^ 2) /
        (Real.sin θ * Real.sin (((s - 1 : ℕ) : ℝ) * θ) ^ 2)) *
      (raneyCurveR s θ) ^ (p - 1) * Real.sin (p * θ) := by
  obtain ⟨h1, h2, h3, _⟩ := sin_pos_on_Ioo hs hθ
  rw [raneyIntegrand, show -(deriv (raneyCurveT s) θ) / raneyCurveT s θ =
      ((s : ℝ) ^ 2 * Real.sin (((s - 1 : ℕ) : ℝ) * θ) ^ 2 * Real.sin θ ^ 2 + (((s : ℝ) - 1) *
        Real.cos (((s - 1 : ℕ) : ℝ) * θ) * Real.sin θ - Real.sin (((s - 1 : ℕ) : ℝ) * θ) *
        Real.cos θ) ^ 2) / (Real.sin θ * Real.sin (((s - 1 : ℕ) : ℝ) * θ) *
        Real.sin ((s : ℝ) * θ)) by
    rw [eq_div_iff (mul_ne_zero (mul_ne_zero h1.ne' h2.ne') h3.ne')]
    linear_combination -(raneyCurveT_deriv_identity hs hθ),
    pow_pred (raneyCurveR s θ) (n := p) hp, raneyCurveR]
  field_simp [h1.ne', h2.ne', h3.ne']
private lemma integrableOn_raneyIntegrand {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) (n : ℕ) :
    IntegrableOn (raneyIntegrand s p n) (Set.Ioo 0 (Real.pi / s)) := by
  have hcont : ContinuousOn (raneyIntegrand s p n) (Set.Ioo 0 (Real.pi / s)) :=
    ContinuousOn.congr (fun θ hθ ↦ by
      obtain ⟨h1, h2, _, _⟩ := sin_pos_on_Ioo hs hθ
      have := (differentiableAt_raneyCurveT h1.ne' h2.ne').continuousAt
      have := (differentiableAt_raneyCurveR h2.ne').continuousAt
      exact (by fun_prop (disch := first | exact mul_ne_zero h1.ne' (pow_ne_zero 2 h2.ne') |
        exact h2.ne') : ContinuousAt _ θ).continuousWithinAt)
      fun θ hθ ↦ raneyIntegrand_eq_explicit hs hp n hθ
  have hs0 : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  have hs1 : (0 : ℝ) ≤ (s : ℝ) - 1 := by have : (2 : ℝ) ≤ s := Nat.ofNat_le_cast.mpr hs; linarith
  let M := max 1 (tauS s); let K := (s : ℝ) ^ 2 + 4 * ((s : ℝ) - 1) ^ 2 * (Real.pi / 2) ^ 3 * p
  have hK_nn : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨hcont.aestronglyMeasurable measurableSet_Ioo, HasFiniteIntegral.restrict_of_bounded
    (tauS s ^ n * K * M ^ (p - 1)) (by simp [Real.volume_Ioo]) ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
  rw [raneyIntegrand_eq_explicit hs hp n hθ, Real.norm_eq_abs]
  obtain ⟨h1, h2, _, hle_sin⟩ := sin_pos_on_Ioo hs hθ
  set a := Real.sin θ; set b := Real.sin (((s - 1 : ℕ) : ℝ) * θ); have hθ0 : 0 < θ := hθ.1
  have hT_pos := raneyCurveT_pos hs hθ; have hR_pos := raneyCurveR_pos hs hθ
  have hT_le : raneyCurveT s θ ≤ tauS s := by
    rw [← raneyCurveTExt_eq_of_ne_zero s hθ0.ne', ← raneyCurveTExt_zero s]
    exact (strictAntiOn_raneyCurveTExt hs).antitoneOn (by simp [div_nonneg Real.pi_pos.le hs0.le])
      (Set.Ioo_subset_Icc_self hθ) hθ0.le
  have hR_le : raneyCurveR s θ ≤ M := (le_or_gt (raneyCurveR s θ) 1).elim
    (·.trans (le_max_left _ _)) fun h ↦ ((le_self_pow₀ h.le (by omega)).trans
      ((raneyCurveR_pow_le_raneyCurveT hs hθ).trans hT_le)).trans (le_max_right _ _)
  set G := ((s : ℝ) - 1) * Real.cos (((s - 1 : ℕ) : ℝ) * θ) * a - b * Real.cos θ
  set mid := ((s : ℝ) ^ 2 * b ^ 2 * a ^ 2 + G ^ 2) / (a * b ^ 2)
  have hden_lb : (2 / Real.pi) ^ 3 * θ ^ 3 ≤ a * b ^ 2 := by
    have h2pi := Real.mul_le_sin hθ0.le (hθ.2.le.trans (div_le_div_of_nonneg_left Real.pi_pos.le
      (by positivity) (Nat.ofNat_le_cast.mpr hs)))
    exact (show (2 / Real.pi) ^ 3 * θ ^ 3 = (2 / Real.pi * θ) ^ 3 by ring) ▸
      (pow_le_pow_left₀ (by positivity) h2pi 3).trans
        (by rw [show a ^ 3 = a * a ^ 2 by ring]; gcongr)
  have ha : |a| ≤ θ := Real.abs_sin_le_abs.trans_eq (abs_of_nonneg hθ0.le)
  have hb : |b| ≤ ((s : ℝ) - 1) * θ := Real.abs_sin_le_abs.trans_eq <| by
    rw [abs_of_nonneg (by positivity), sub_one_cast hs]
  have hG_sq : G ^ 2 ≤ (2 * ((s : ℝ) - 1) * θ) ^ 2 := (sq_abs G) ▸ pow_le_pow_left₀ (abs_nonneg G)
    ((abs_sub _ _).trans (by simp only [abs_mul, abs_of_nonneg hs1]; exact (by
      gcongr; exacts [Real.abs_cos_le_one _, Real.abs_cos_le_one _] :
      ((s : ℝ) - 1) * |Real.cos (((s - 1 : ℕ) : ℝ) * θ)| * |a| + |b| * |Real.cos θ| ≤
        ((s : ℝ) - 1) * 1 * θ + ((s : ℝ) - 1) * θ * 1).trans_eq (by ring))) 2
  have hsinp : |Real.sin ((p : ℝ) * θ)| ≤ (p : ℝ) * θ :=
    Real.abs_sin_le_abs.trans_eq (abs_of_nonneg (by positivity))
  have hmid_sin : mid * |Real.sin ((p : ℝ) * θ)| ≤ K := by
    rw [show mid * |Real.sin ((p : ℝ) * θ)| = (s : ℝ) ^ 2 * a * |Real.sin ((p : ℝ) * θ)| +
        G ^ 2 * |Real.sin ((p : ℝ) * θ)| / (a * b ^ 2) by
      dsimp only [mid]; field_simp [h1.ne', h2.ne']]
    exact (by gcongr; exacts [Real.sin_le_one _, Real.abs_sin_le_one _] : _ ≤ (s : ℝ) ^ 2 * 1 * 1 +
      (2 * ((s : ℝ) - 1) * θ) ^ 2 * ((p : ℝ) * θ) / ((2 / Real.pi) ^ 3 * θ ^ 3)).trans_eq
      (by dsimp only [K]; field_simp [hθ0.ne', Real.pi_ne_zero]; ring)
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hT_pos.le n),
    abs_of_nonneg (by dsimp only [mid]; positivity), abs_of_nonneg (pow_nonneg hR_pos.le (p - 1)),
    show raneyCurveT s θ ^ n * mid * raneyCurveR s θ ^ (p - 1) * |Real.sin ((p : ℝ) * θ)| =
      raneyCurveT s θ ^ n * (mid * |Real.sin ((p : ℝ) * θ)|) *
        raneyCurveR s θ ^ (p - 1) by ring]
  have hT_pow_nn : 0 ≤ tauS s ^ n := pow_nonneg (tauS_pos hs).le n
  gcongr

/-- **Trigonometric Raney integral representation** for all `2 ≤ s`, `1 ≤ p`, and `n ≥ 0`. -/
theorem trig_integral_raneyCoeff {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) (n : ℕ) :
    (Real.pi)⁻¹ * ∫ θ in Set.Ioo 0 (Real.pi / s),
        (raneyCurveT s θ) ^ n * (-(deriv (raneyCurveT s) θ) / raneyCurveT s θ) *
          (raneyCurveR s θ) ^ p * Real.sin (p * θ) =
      (raneyCoeff s (p : ℤ) n : ℝ) := by
  have hs0 : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  have hpi_div : 0 < Real.pi / s := div_pos Real.pi_pos hs0
  have hint : IntervalIntegrable (raneyIntegrand s p n) volume 0 (Real.pi / s) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hpi_div.le).mpr
      (integrableOn_raneyIntegrand hs hp n)
  have hlim : ∀ {x : ℝ} {l : Filter ℝ}, (x : ℂ) ≠ 1 → Tendsto (raneyCurveU s) l (𝓝 (x : ℂ)) →
      Tendsto (fun t ↦ (raneyLaurentAntideriv s p n (raneyCurveU s t)).im) l (𝓝 0) := fun hx hl ↦ by
    simpa [Function.comp_def, raneyLaurentAntideriv_im_ofReal] using
      Complex.continuous_im.continuousAt.tendsto.comp
        ((raneyLaurentAntideriv_hasDerivAt hs hp n hx).continuousAt.tendsto.comp hl)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hpi_div
    (fun _ hθ ↦ raneyIntegrand_hasDerivAt_im hs hp n hθ) (hint.sub intervalIntegrable_const)
    (hlim (by exact_mod_cast (one_lt_MVal hs).ne') (tendsto_raneyCurveU_zero hs))
    (hlim (Complex.ofReal_zero ▸ zero_ne_one) (tendsto_raneyCurveU_pi_div hs))
  rw [intervalIntegral.integral_sub hint intervalIntegrable_const, intervalIntegral.integral_const,
    sub_self, smul_eq_mul, sub_zero, intervalIntegral.integral_of_le hpi_div.le,
    integral_Ioc_eq_integral_Ioo, mul_left_comm, div_mul_cancel₀ _ hs0.ne', sub_eq_zero] at hftc
  change (Real.pi)⁻¹ * ∫ θ in Set.Ioo 0 (Real.pi / s), raneyIntegrand s p n θ = _
  rw [hftc]; field_simp [Real.pi_ne_zero]

end ComplexIntegral

section DensityAndMeasure

/-- Signed Raney spectral density $\omega_{s,p}(x)$ supported on $(0, \tau_s)$. -/
noncomputable def raneyDensity (s p : ℕ) (x : ℝ) : ℝ :=
  if x ∈ Set.Ioo 0 (tauS s) then
    1 / (Real.pi * x) * (raneyCurveR s (raneyTheta s x)) ^ p * Real.sin ((p : ℝ) * raneyTheta s x)
  else 0
theorem raneyDensity_def (s p : ℕ) (x : ℝ) :
    raneyDensity s p x =
      if x ∈ Set.Ioo 0 (tauS s) then
        1 / (Real.pi * x) * (raneyCurveR s (raneyTheta s x)) ^ p *
          Real.sin ((p : ℝ) * raneyTheta s x)
      else 0 := by rfl
theorem raneyDensity_eq_zero_of_not_mem (s p : ℕ) {x : ℝ} (hx : x ∉ Set.Ioo 0 (tauS s)) :
    raneyDensity s p x = 0 := by simp [raneyDensity, hx]
theorem continuousOn_raneyDensity {s : ℕ} (hs : 2 ≤ s) (p : ℕ) :
    ContinuousOn (raneyDensity s p) (Set.Ioo 0 (tauS s)) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ 1 / (Real.pi * x) *
      (raneyCurveR s (raneyTheta s x)) ^ p * Real.sin ((p : ℝ) * raneyTheta s x))
      (Set.Ioo 0 (tauS s)) := fun x hx ↦ by
    have hθ := (continuousOn_raneyTheta hs x (Set.Ioo_subset_Icc_self hx)).mono
      Set.Ioo_subset_Icc_self
    have hR := (differentiableAt_raneyCurveR
      (sin_pos_on_Ioo hs (raneyTheta_mem_Ioo hs hx)).2.1.ne').continuousAt
    exact (((continuousAt_const.div (continuousAt_const.mul continuousAt_id)
      (mul_ne_zero Real.pi_ne_zero hx.1.ne')).continuousWithinAt).mul
      ((hR.comp_continuousWithinAt hθ).pow p)).mul
      (Real.continuous_sin.continuousAt.comp_continuousWithinAt (continuousWithinAt_const.mul hθ))
  exact hcont.congr fun x hx ↦ by simp [raneyDensity, hx]
theorem measurable_raneyDensity {s : ℕ} (hs : 2 ≤ s) (p : ℕ) : Measurable (raneyDensity s p) := by
  classical
  exact (funext fun x ↦ by by_cases hx : x ∈ Set.Ioo 0 (tauS s) <;>
    simp [Set.piecewise, hx, raneyDensity_eq_zero_of_not_mem] :
    Set.piecewise (Set.Ioo 0 (tauS s)) (raneyDensity s p) (fun _ ↦ 0) = raneyDensity s p) ▸
    (continuousOn_raneyDensity hs p).measurable_piecewise continuousOn_const measurableSet_Ioo
theorem raneyDensity_pos_on_Ioo {s p : ℕ} (hs : 2 ≤ s) (hp1 : 1 ≤ p) (hps : p ≤ s)
    {x : ℝ} (hx : x ∈ Set.Ioo 0 (tauS s)) : 0 < raneyDensity s p x := by
  have hθ := raneyTheta_mem_Ioo hs hx; have hR := raneyCurveR_pos hs hθ
  have hs0 : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  have hsin := Real.sin_pos_of_pos_of_lt_pi (mul_pos (by positivity) hθ.1)
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hps) hθ.1.le).trans_lt
      ((mul_lt_mul_of_pos_left hθ.2 hs0).trans_eq (mul_div_cancel₀ Real.pi hs0.ne')))
  simp only [raneyDensity, hx, ↓reduceIte]; have hx0 := hx.1; positivity
theorem raneyDensity_nonneg {s p : ℕ} (hs : 2 ≤ s) (hp1 : 1 ≤ p) (hps : p ≤ s) (x : ℝ) :
    0 ≤ raneyDensity s p x :=
  if hx : x ∈ Set.Ioo 0 (tauS s) then (raneyDensity_pos_on_Ioo hs hp1 hps hx).le
  else (raneyDensity_eq_zero_of_not_mem s p hx).ge

private lemma raneyCurveT_hasDerivWithinAt {s : ℕ} (hs : 2 ≤ s) : ∀ θ ∈ Set.Ioo 0 (Real.pi / s),
    HasDerivWithinAt (raneyCurveT s) (deriv (raneyCurveT s) θ) (Set.Ioo 0 (Real.pi / s)) θ :=
  fun _ hθ ↦ (differentiableAt_raneyCurveT (sin_pos_on_Ioo hs hθ).1.ne'
    (sin_pos_on_Ioo hs hθ).2.1.ne').hasDerivAt.hasDerivWithinAt
private lemma pullback_raneyDensity_eq {s p : ℕ} (hs : 2 ≤ s) (n : ℕ) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / s)) : |deriv (raneyCurveT s) θ| *
      (raneyCurveT s θ ^ n * raneyDensity s p (raneyCurveT s θ)) =
      Real.pi⁻¹ * raneyIntegrand s p n θ := by
  have hT_pos := raneyCurveT_pos hs hθ
  simp only [abs_of_neg (deriv_raneyCurveT_neg hs hθ), raneyDensity,
    (bijOn_raneyCurveT hs).mapsTo hθ, ↓reduceIte, raneyTheta_raneyCurveT hs hθ, raneyIntegrand]
  field_simp [Real.pi_ne_zero, hT_pos.ne']
theorem integrableOn_pow_mul_raneyDensity {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) (n : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ n * raneyDensity s p x) (Set.Ioo 0 (tauS s)) := by
  have hbij := bijOn_raneyCurveT hs
  rw [← hbij.image_eq, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (raneyCurveT_hasDerivWithinAt hs) hbij.injOn]
  exact IntegrableOn.congr_fun ((integrableOn_raneyIntegrand hs hp n).const_mul Real.pi⁻¹)
    (fun θ hθ ↦ by simpa only [smul_eq_mul] using (pullback_raneyDensity_eq hs n hθ).symm)
    measurableSet_Ioo
theorem integrable_pow_mul_raneyDensity {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n * raneyDensity s p x) := by
  rw [← integrableOn_univ, ← Set.union_compl_self (Set.Ioo 0 (tauS s))]
  exact (integrableOn_pow_mul_raneyDensity hs hp n).union
    ((integrableOn_zero (μ := volume) (s := (Set.Ioo 0 (tauS s))ᶜ)).congr_fun
      (fun x hx ↦ by rw [raneyDensity_eq_zero_of_not_mem s p hx, mul_zero])
      measurableSet_Ioo.compl)
theorem integrable_raneyDensity {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) :
    Integrable (raneyDensity s p) := by
  simpa only [pow_zero, one_mul] using integrable_pow_mul_raneyDensity hs hp 0
/-- **Signed Raney moment identity** on `(0, τ_s)` for all `2 ≤ s`, `1 ≤ p`, and `n ≥ 0`. -/
theorem setIntegral_pow_mul_raneyDensity {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) (n : ℕ) :
    ∫ x in Set.Ioo 0 (tauS s), x ^ n * raneyDensity s p x = (raneyCoeff s (p : ℤ) n : ℝ) := by
  have hbij := bijOn_raneyCurveT hs
  rw [← hbij.image_eq, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (raneyCurveT_hasDerivWithinAt hs) hbij.injOn, setIntegral_congr_fun measurableSet_Ioo
    fun θ hθ ↦ by simpa only [smul_eq_mul] using pullback_raneyDensity_eq hs n hθ,
    integral_const_mul]
  exact trig_integral_raneyCoeff hs hp n
/-- **Global signed Raney moment identity** on `ℝ` for all `2 ≤ s`, `1 ≤ p`, and `n ≥ 0`. -/
theorem integral_pow_mul_raneyDensity {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) (n : ℕ) :
    ∫ x : ℝ, x ^ n * raneyDensity s p x = (raneyCoeff s (p : ℤ) n : ℝ) := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
    rw [raneyDensity_eq_zero_of_not_mem s p hx, mul_zero]]
  exact setIntegral_pow_mul_raneyDensity hs hp n

/-- The representing Borel measure $\nu_{s,p}$ on $\mathbb{R}$, given by $\delta_0$ at $p = 0$
and $\omega_{s,p}(x)\,dx$ for $p \ge 1$. -/
noncomputable def raneyMeasure (s p : ℕ) : Measure ℝ :=
  if p = 0 then Measure.dirac 0
  else volume.withDensity (fun x ↦ ENNReal.ofReal (raneyDensity s p x))
theorem isProbabilityMeasure_raneyMeasure {s p : ℕ} (hs : 2 ≤ s) (hp : p ≤ s) :
    IsProbabilityMeasure (raneyMeasure s p) := by
  rw [raneyMeasure]; split_ifs with hp0
  · exact Measure.dirac.isProbabilityMeasure
  · have hp1 : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr hp0
    refine ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_raneyDensity hs hp1)
        (ae_of_all _ (raneyDensity_nonneg hs hp1 hp)), show ∫ x : ℝ, raneyDensity s p x = 1 by
        simpa only [pow_zero, one_mul, raneyCoeff_zero_right, Int.cast_one] using
          integral_pow_mul_raneyDensity hs hp1 0, ENNReal.ofReal_one]⟩
/-- **Constructive Raney probability measure (`\label{lem:raney-moment-input}`)** for `2 ≤ s`
and `0 ≤ p ≤ s`. -/
noncomputable def raneyProbMeasure (s p : ℕ) (hs : 2 ≤ s) (hp : p ≤ s) : ProbabilityMeasure ℝ :=
  ⟨raneyMeasure s p, isProbabilityMeasure_raneyMeasure hs hp⟩
@[simp] theorem raneyProbMeasure_toMeasure (s p : ℕ) (hs : 2 ≤ s) (hp : p ≤ s) :
    ((raneyProbMeasure s p hs hp : ProbabilityMeasure ℝ) : Measure ℝ) = raneyMeasure s p := rfl
/-- Support localization: `raneyProbMeasure s p` assigns zero measure outside `[0, τ_s]`. -/
theorem raneyProbMeasure_compl_Icc_eq_zero {s p : ℕ} (hs : 2 ≤ s) (hp : p ≤ s) :
    ((raneyProbMeasure s p hs hp : ProbabilityMeasure ℝ) : Measure ℝ)
      (Set.Icc 0 (tauS s))ᶜ = 0 := by
  rw [raneyProbMeasure_toMeasure, raneyMeasure]; split_ifs with hp0
  · rw [Measure.dirac_apply' _ measurableSet_Icc.compl, Set.indicator_of_notMem
      (by simpa using (⟨le_rfl, (tauS_pos hs).le⟩ : (0 : ℝ) ∈ Set.Icc 0 (tauS s)))]
  · rw [withDensity_apply _ measurableSet_Icc.compl]
    exact setLIntegral_eq_zero measurableSet_Icc.compl fun x hx ↦ by
      simp [raneyDensity_eq_zero_of_not_mem s p (fun h ↦ hx (Set.Ioo_subset_Icc_self h))]
/-- **Constructive Raney moment representation (`\label{lem:raney-moment-input}`):**
for `2 ≤ s`, `0 ≤ p ≤ s`, and every `n ≥ 0`,
$R_{s,p}(n) = \int_0^{\tau_s} x^n\,d\nu_{s,p}(x)$. -/
theorem integral_pow_raneyProbMeasure {s p : ℕ} (hs : 2 ≤ s) (hp : p ≤ s) (n : ℕ) :
    ∫ x : ℝ, x ^ n ∂((raneyProbMeasure s p hs hp : ProbabilityMeasure ℝ) : Measure ℝ) =
      (raneyCoeff s (p : ℤ) n : ℝ) := by
  rw [raneyProbMeasure_toMeasure, raneyMeasure]; split_ifs with hp0
  · subst hp0; rw [integral_dirac, Nat.cast_zero, raneyCoeff_zero_left]; cases n <;> simp
  · have hp1 : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr hp0
    refine (integral_withDensity_eq_integral_toReal_smul (ENNReal.measurable_ofReal.comp
      (measurable_raneyDensity hs p)) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)
      (fun x : ℝ ↦ x ^ n)).trans ?_
    simpa [Function.comp_apply, ENNReal.toReal_ofReal (raneyDensity_nonneg hs hp1 hp _),
      mul_comm] using integral_pow_mul_raneyDensity hs hp1 n

end DensityAndMeasure
end Papers.arxiv_2603_23424
