module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Wiggins, "From Transition-State
   Geometry to Gap Times: What Lagrangian Betweenness Measures in Chemical Reaction Dynamics",
   arXiv:2609.14378 (v2), https://arxiv.org/abs/2609.14378. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2609_14378.CoupledPeriodicOrbit
public import Papers.arxiv_2609_14378.QuarticAsymptotics

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Spatial Averages, Relative Contrast `C_LB(δ)`, and Local Flattening

Formalizes the spatial average, variance, relative contrast `C_LB(δ)` scaling (Eqs. 444-460)
for both the 1-DOF hyperbolic subsystem and the full 2-DOF quartic energy section of Section 4.1
(`\label{sec:benchmarks}`), together with the general local flattening theorem as `δ → 0⁺` and
its Section 4.2 application (`\label{sec:floquetcheck}`, Eq. 527) on the coupled periodic-orbit
energy section `E = 1 / 2`, from Stephen Wiggins, *From Transition-State Geometry to Gap Times:
What Lagrangian Betweenness Measures in Chemical Reaction Dynamics* (`arXiv:2609.14378v2`), under
standard Lean axioms.

## Source correspondence

- `LB_HCN_arxiv_v2.tex` (v1):
  - Sec. 4.1, Eqs. (444)-(460): `squareAvg`, `lbSpatialContrast`, `squareAvg_sq_left`,
    `squareAvg_sq_right`, `squareAvg_quad_var`, `lbSpatialContrast_quartic_asymptotic`,
    `lbSpatialContrast_quarticFull_asymptotic`.
  - Local flattening mechanism: `tendsto_lbSpatialContrast_zero_of_continuousOn`,
    `tendsto_lbSpatialContrast_zero_of_continuousAt`.
  - Sec. 4.2, Eq. (527): `lbSpatialContrast_coupled_tendsto_zero`,
    `lbSpatialContrast_coupled_tendsto_zero_uncut`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2609_14378

/-! ### Square Averages, Polynomial Moments, and Spatial Contrast `C_LB(δ)` (Eqs. 444-460) -/

/-- Phase-plane constructor `toHyp x p = (x, p) ∈ HypPhase`. -/
noncomputable def toHyp (x p : ℝ) : HypPhase := hypPairCLE (x, p)

theorem toHyp_def (x p : ℝ) : toHyp x p = hypPairCLE (x, p) := by rw [toHyp]

@[simp] theorem toHyp_ofLp_zero (x p : ℝ) : (toHyp x p).ofLp 0 = x := by simp [toHyp_def]
@[simp] theorem toHyp_ofLp_one (x p : ℝ) : (toHyp x p).ofLp 1 = p := by simp [toHyp_def]

/-- Uniform area average `⟨F⟩_δ = (4 δ²)⁻¹ ∫_{-δ}^δ ∫_{-δ}^δ F(x, p) dp dx` (Eq. 444). -/
noncomputable def squareAvg (δ : ℝ) (F : ℝ → ℝ → ℝ) : ℝ :=
  (4 * δ ^ 2)⁻¹ * ∫ x in (-δ)..δ, ∫ p in (-δ)..δ, F x p

theorem squareAvg_def (δ : ℝ) (F : ℝ → ℝ → ℝ) :
    squareAvg δ F = (4 * δ ^ 2)⁻¹ * ∫ x in (-δ)..δ, ∫ p in (-δ)..δ, F x p := by rw [squareAvg]

/-- Relative spatial contrast `C_LB(δ) = ⟨(F - ⟨F⟩_δ)²⟩_δ^{1/2} / ⟨F⟩_δ` (Eq. 450). -/
noncomputable def lbSpatialContrast (F : ℝ → ℝ → ℝ) (δ : ℝ) : ℝ :=
  Real.sqrt (squareAvg δ (fun x p ↦ (F x p - squareAvg δ F) ^ 2)) / squareAvg δ F

theorem lbSpatialContrast_def (F : ℝ → ℝ → ℝ) (δ : ℝ) :
    lbSpatialContrast F δ =
      Real.sqrt (squareAvg δ (fun x p ↦ (F x p - squareAvg δ F) ^ 2)) / squareAvg δ F := by
  rw [lbSpatialContrast]

theorem squareAvg_congr {δ : ℝ} (hδ : 0 ≤ δ) {F G : ℝ → ℝ → ℝ}
    (h : ∀ x ∈ Set.Icc (-δ) δ, ∀ p ∈ Set.Icc (-δ) δ, F x p = G x p) :
    squareAvg δ F = squareAvg δ G := by
  rw [squareAvg_def, squareAvg_def]
  congr 1
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [Set.uIcc_of_le (by linarith)] at hx
  refine intervalIntegral.integral_congr fun p hp ↦ ?_
  rw [Set.uIcc_of_le (by linarith)] at hp
  exact h x hx p hp

theorem lbSpatialContrast_congr {δ : ℝ} (hδ : 0 ≤ δ) {F G : ℝ → ℝ → ℝ}
    (h : ∀ x ∈ Set.Icc (-δ) δ, ∀ p ∈ Set.Icc (-δ) δ, F x p = G x p) :
    lbSpatialContrast F δ = lbSpatialContrast G δ := by
  have havg := squareAvg_congr hδ h
  rw [lbSpatialContrast_def, lbSpatialContrast_def, havg]
  congr 2
  refine squareAvg_congr hδ fun x hx p hp ↦ ?_
  rw [h x hx p hp]

theorem squareAvg_const {δ : ℝ} (hδ : δ ≠ 0) (c : ℝ) : squareAvg δ (fun _ _ ↦ c) = c := by
  rw [squareAvg_def]; simp only [intervalIntegral.integral_const, sub_neg_eq_add, smul_eq_mul]
  field_simp [hδ]; ring

private lemma squareAvg_integrable_of_cont {δ : ℝ} (hδ : 0 < δ) {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun q : ℝ × ℝ ↦ f q.1 q.2) (Set.Icc (-δ) δ ×ˢ Set.Icc (-δ) δ)) :
    (∀ x ∈ Set.Icc (-δ) δ, IntervalIntegrable (f x) volume (-δ) δ) ∧
      IntervalIntegrable (fun x ↦ ∫ p in (-δ)..δ, f x p) volume (-δ) δ := by
  have hint (x : ℝ) (hx : x ∈ Set.Icc (-δ) δ) : IntervalIntegrable (f x) volume (-δ) δ :=
    (hf.comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ hp ↦ ⟨hx, hp⟩).intervalIntegrable_of_Icc (by linarith)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image hf.norm
  have hcont : ContinuousOn (fun x ↦ ∫ p in (-δ)..δ, f x p) (Set.Icc (-δ) δ) := fun x₀ hx₀ ↦
    intervalIntegral.continuousWithinAt_of_dominated_interval (bound := fun _ ↦ max M 0)
      (by filter_upwards [self_mem_nhdsWithin] with x hx
          exact (hf.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hp ↦
            ⟨hx, (Set.uIoc_subset_uIcc.trans (by rw [Set.uIcc_of_le (by linarith)])) hp⟩
            ).aestronglyMeasurable measurableSet_uIoc)
      (by filter_upwards [self_mem_nhdsWithin] with x hx
          refine Eventually.of_forall fun p hp ↦ ?_
          rw [Set.uIoc_of_le (by linarith)] at hp
          exact (hM ⟨(x, p), ⟨hx, ⟨hp.1.le, hp.2⟩⟩, rfl⟩).trans (le_max_left _ _))
      intervalIntegrable_const
      (Eventually.of_forall fun p hp ↦ by
        rw [Set.uIoc_of_le (by linarith)] at hp
        exact (hf.comp (continuous_id.prodMk continuous_const).continuousOn
          fun _ hx ↦ ⟨hx, ⟨hp.1.le, hp.2⟩⟩) x₀ hx₀)
  exact ⟨hint, hcont.intervalIntegrable_of_Icc (by linarith)⟩

theorem squareAvg_const_mul (δ c : ℝ) (F : ℝ → ℝ → ℝ) :
    squareAvg δ (fun x p ↦ c * F x p) = c * squareAvg δ F := by
  rw [squareAvg_def, squareAvg_def]; simp_rw [intervalIntegral.integral_const_mul]; ring

theorem squareAvg_add {δ : ℝ} (hδ : 0 < δ) {f g : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun q : ℝ × ℝ ↦ f q.1 q.2) (Set.Icc (-δ) δ ×ˢ Set.Icc (-δ) δ))
    (hg : ContinuousOn (fun q : ℝ × ℝ ↦ g q.1 q.2) (Set.Icc (-δ) δ ×ˢ Set.Icc (-δ) δ)) :
    squareAvg δ (fun x p ↦ f x p + g x p) = squareAvg δ f + squareAvg δ g := by
  obtain ⟨hf_in, hf_out⟩ := squareAvg_integrable_of_cont hδ hf
  obtain ⟨hg_in, hg_out⟩ := squareAvg_integrable_of_cont hδ hg
  rw [squareAvg_def, squareAvg_def, squareAvg_def, ← mul_add,
    ← intervalIntegral.integral_add hf_out hg_out]
  congr 1; refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [Set.uIcc_of_le (by linarith)] at hx
  exact intervalIntegral.integral_add (hf_in x hx) (hg_in x hx)

theorem squareAvg_sub {δ : ℝ} (hδ : 0 < δ) {f g : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun q : ℝ × ℝ ↦ f q.1 q.2) (Set.Icc (-δ) δ ×ˢ Set.Icc (-δ) δ))
    (hg : ContinuousOn (fun q : ℝ × ℝ ↦ g q.1 q.2) (Set.Icc (-δ) δ ×ˢ Set.Icc (-δ) δ)) :
    squareAvg δ (fun x p ↦ f x p - g x p) = squareAvg δ f - squareAvg δ g := by
  rw [show (fun x p ↦ f x p - g x p) = fun x p ↦ f x p + (-1 : ℝ) * g x p from by ext; ring,
    squareAvg_add hδ hf (continuousOn_const.mul hg), squareAvg_const_mul]; ring

theorem squareAvg_nonneg {δ : ℝ} (hδ : 0 < δ) {f : ℝ → ℝ → ℝ}
    (hf : ∀ x ∈ Set.Icc (-δ) δ, ∀ p ∈ Set.Icc (-δ) δ, 0 ≤ f x p) : 0 ≤ squareAvg δ f :=
  mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by linarith) fun x hx ↦
    intervalIntegral.integral_nonneg (by linarith) fun p hp ↦ hf x hx p hp)

theorem squareAvg_mono {δ : ℝ} (hδ : 0 < δ) {f g : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun q : ℝ × ℝ ↦ f q.1 q.2) (Set.Icc (-δ) δ ×ˢ Set.Icc (-δ) δ))
    (hg : ContinuousOn (fun q : ℝ × ℝ ↦ g q.1 q.2) (Set.Icc (-δ) δ ×ˢ Set.Icc (-δ) δ))
    (hle : ∀ x ∈ Set.Icc (-δ) δ, ∀ p ∈ Set.Icc (-δ) δ, f x p ≤ g x p) :
    squareAvg δ f ≤ squareAvg δ g := by
  rw [← sub_nonneg, ← squareAvg_sub hδ hg hf]
  exact squareAvg_nonneg hδ fun x hx p hp ↦ sub_nonneg.mpr (hle x hx p hp)

theorem squareAvg_abs_le {δ M : ℝ} (hδ : 0 < δ) {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun q : ℝ × ℝ ↦ f q.1 q.2) (Set.Icc (-δ) δ ×ˢ Set.Icc (-δ) δ))
    (hbd : ∀ x ∈ Set.Icc (-δ) δ, ∀ p ∈ Set.Icc (-δ) δ, |f x p| ≤ M) : |squareAvg δ f| ≤ M :=
  abs_le.mpr
    ⟨by rw [← squareAvg_const hδ.ne' (-M)]
        exact squareAvg_mono hδ continuousOn_const hf fun x hx p hp ↦
          (abs_le.mp (hbd x hx p hp)).1,
     by rw [← squareAvg_const hδ.ne' M]
        exact squareAvg_mono hδ hf continuousOn_const fun x hx p hp ↦
          (abs_le.mp (hbd x hx p hp)).2⟩

theorem sqrt_squareAvg_sub_abs_le {δ : ℝ} (hδ : 0 < δ) {f g : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun q : ℝ × ℝ ↦ f q.1 q.2) (Set.Icc (-δ) δ ×ˢ Set.Icc (-δ) δ))
    (hg : ContinuousOn (fun q : ℝ × ℝ ↦ g q.1 q.2) (Set.Icc (-δ) δ ×ˢ Set.Icc (-δ) δ)) :
    |Real.sqrt (squareAvg δ (fun x p ↦ (f x p - g x p) ^ 2)) -
        Real.sqrt (squareAvg δ (fun x p ↦ f x p ^ 2))| ≤
      Real.sqrt (squareAvg δ (fun x p ↦ g x p ^ 2)) := by
  let a := squareAvg δ (fun x p ↦ f x p ^ 2); let b := squareAvg δ (fun x p ↦ f x p * g x p)
  let c := squareAvg δ (fun x p ↦ g x p ^ 2)
  have ha0 : 0 ≤ a := squareAvg_nonneg hδ fun _ _ _ _ ↦ sq_nonneg _
  have hc0 : 0 ≤ c := squareAvg_nonneg hδ fun _ _ _ _ ↦ sq_nonneg _
  have hexp (t : ℝ) : squareAvg δ (fun x p ↦ (t * f x p - g x p) ^ 2) =
      t ^ 2 * a - 2 * t * b + c := by
    rw [show (fun x p ↦ (t * f x p - g x p) ^ 2) = fun x p ↦ t ^ 2 * f x p ^ 2 +
          ((-2 * t) * (f x p * g x p) + g x p ^ 2) from by ext; ring,
      squareAvg_add hδ (continuousOn_const.mul (hf.pow 2))
        ((continuousOn_const.mul (hf.mul hg)).add (hg.pow 2)),
      squareAvg_add hδ (continuousOn_const.mul (hf.mul hg)) (hg.pow 2),
      squareAvg_const_mul, squareAvg_const_mul]; dsimp [a, b, c]; ring
  have hpoly (t : ℝ) : 0 ≤ t ^ 2 * a - 2 * t * b + c := by
    rw [← hexp t]; exact squareAvg_nonneg hδ fun _ _ _ _ ↦ sq_nonneg _
  have hcs : b ^ 2 ≤ a * c := by
    rcases eq_or_lt_of_le ha0 with ha | ha
    · have hb0 : b = 0 := by
        by_contra hb
        linarith [hpoly ((c + 1) / (2 * b)),
          show ((c + 1) / (2 * b)) ^ 2 * a - 2 * ((c + 1) / (2 * b)) * b + c = -1 by
            rw [← ha]; field_simp [hb]; ring]
      rw [hb0, ← ha]; ring_nf; rfl
    · have ht := hpoly (b / a)
      rw [show (b / a) ^ 2 * a - 2 * (b / a) * b + c = (a * c - b ^ 2) / a by
        field_simp [ha.ne']; ring, div_nonneg_iff] at ht
      rcases ht with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
  have hab : |b| ≤ Real.sqrt a * Real.sqrt c :=
    (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg c))).mp
      (by rw [sq_abs, mul_pow, Real.sq_sqrt ha0, Real.sq_sqrt hc0]; exact hcs)
  rw [show squareAvg δ (fun x p ↦ (f x p - g x p) ^ 2) = a - 2 * b + c by simpa using hexp 1]
  have hd0 : 0 ≤ a - 2 * b + c := by simpa using hpoly 1
  have h1 : Real.sqrt (a - 2 * b + c) - Real.sqrt a ≤ Real.sqrt c := by
    rw [sub_le_iff_le_add]; refine (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp ?_
    rw [Real.sq_sqrt hd0, add_sq, Real.sq_sqrt ha0, Real.sq_sqrt hc0]; linarith [abs_le.mp hab]
  have h2 : Real.sqrt a - Real.sqrt (a - 2 * b + c) ≤ Real.sqrt c := by
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
    rcases le_total (Real.sqrt a - Real.sqrt c) 0 with h | h
    · exact h.trans (Real.sqrt_nonneg _)
    · refine (sq_le_sq₀ h (Real.sqrt_nonneg _)).mp ?_
      rw [Real.sq_sqrt hd0, sub_sq, Real.sq_sqrt ha0, Real.sq_sqrt hc0]; linarith [abs_le.mp hab]
  exact abs_le.mpr ⟨by linarith, h1⟩

private lemma squareAvg_left_eq {δ : ℝ} (hδ : δ ≠ 0) (f : ℝ → ℝ) :
    squareAvg δ (fun x _ ↦ f x) = (2 * δ)⁻¹ * ∫ x in (-δ)..δ, f x := by
  rw [squareAvg_def]; simp only [intervalIntegral.integral_const, sub_neg_eq_add, smul_eq_mul,
    show δ + δ = 2 * δ by ring, intervalIntegral.integral_const_mul]; field_simp [hδ]; ring

private lemma squareAvg_right_eq {δ : ℝ} (hδ : δ ≠ 0) (f : ℝ → ℝ) :
    squareAvg δ (fun _ p ↦ f p) = (2 * δ)⁻¹ * ∫ p in (-δ)..δ, f p := by
  rw [squareAvg_def, intervalIntegral.integral_const, sub_neg_eq_add, smul_eq_mul]
  field_simp [hδ]; ring

/-- Exact square average `⟨x²⟩_δ = δ² / 3` (Sec. 4.1). -/
theorem squareAvg_sq_left {δ : ℝ} (hδ : δ ≠ 0) : squareAvg δ (fun x _ ↦ x ^ 2) = δ ^ 2 / 3 := by
  rw [squareAvg_left_eq hδ, integral_pow]; field_simp [hδ]; ring

/-- Exact square average `⟨p_x²⟩_δ = δ² / 3` (Sec. 4.1). -/
theorem squareAvg_sq_right {δ : ℝ} (hδ : δ ≠ 0) : squareAvg δ (fun _ p ↦ p ^ 2) = δ ^ 2 / 3 := by
  rw [squareAvg_right_eq hδ, integral_pow]; field_simp [hδ]; ring

private lemma integral_quad_var (δ : ℝ) :
    ∫ x in (-δ)..δ, (x ^ 2 - δ ^ 2 / 3) ^ 2 = 8 * δ ^ 5 / 45 := by
  rw [show (fun x : ℝ ↦ (x ^ 2 - δ ^ 2 / 3) ^ 2) =
      fun x ↦ x ^ 4 - (2 * δ ^ 2 / 3) * x ^ 2 + δ ^ 4 / 9 from funext fun _ ↦ by ring,
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) (-δ) δ)
      intervalIntegrable_const,
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) (-δ) δ)
      (Continuous.intervalIntegrable (by fun_prop) (-δ) δ),
    intervalIntegral.integral_const_mul, integral_pow, integral_pow,
    intervalIntegral.integral_const, sub_neg_eq_add, smul_eq_mul]; ring

/-- Exact square variance `⟨(x² - δ² / 3)²⟩_δ = 4 δ⁴ / 45` (Sec. 4.1). -/
theorem squareAvg_quad_var {δ : ℝ} (hδ : δ ≠ 0) :
    squareAvg δ (fun x _ ↦ (x ^ 2 - δ ^ 2 / 3) ^ 2) = 4 * δ ^ 4 / 45 := by
  rw [squareAvg_left_eq hδ, integral_quad_var]; field_simp [hδ]; ring

private lemma squareAvg_quad_var_right {δ : ℝ} (hδ : δ ≠ 0) :
    squareAvg δ (fun _ p ↦ (p ^ 2 - δ ^ 2 / 3) ^ 2) = 4 * δ ^ 4 / 45 := by
  rw [squareAvg_right_eq hδ, integral_quad_var]; field_simp [hδ]; ring

/-- Continuity of `z ↦ autoLagrangianBetweenness (quarticHypFlow 1) z τ` on `Metric.ball 0 1`. -/
theorem continuousOn_autoLagrangianBetweenness_quartic {τ : ℝ} (hτ : 0 ≤ τ) :
    ContinuousOn (fun z : HypPhase ↦ autoLagrangianBetweenness (quarticHypFlow 1) z τ)
      (Metric.ball 0 1) := by
  intro _ _
  simp_rw [autoLagrangianBetweenness_def]
  refine (intervalIntegral.continuousWithinAt_of_dominated_interval
    (bound := fun _ ↦ Real.exp (26 * τ)) ?_ ?_ intervalIntegrable_const ?_).const_mul τ⁻¹
  · filter_upwards [self_mem_nhdsWithin] with z hz
    rw [Metric.mem_ball, dist_zero_right] at hz; simp_rw [autoSplitProduct_def]
    exact ((continuous_autoStretchBwd hz.le).mul
      ((continuous_autoStretchFwd hz.le).comp (continuous_const.sub continuous_id))
      ).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    refine Eventually.of_forall fun s hs ↦ ?_
    rw [Set.uIoc_of_le hτ] at hs
    have hf : autoStretchFwd (quarticHypFlow 1) z (τ - s) ≤ Real.exp (13 * τ) := by
      rw [autoStretchFwd_def, autoTangentMap_def, ← toEuclideanCLM_hypTangentMatrix, sigmaMax_def,
        Matrix.l2_opNorm_toEuclideanCLM]
      exact norm_hypTangentMatrix_le hz.le ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hb : autoStretchBwd (quarticHypFlow 1) z s ≤ Real.exp (13 * τ) := by
      rw [autoStretchBwd_quarticHyp_eq_fwd_timeRev (quarticHypHam_le_one_of_norm_le_one hz.le) s,
        autoStretchFwd_def, autoTangentMap_def, ← toEuclideanCLM_hypTangentMatrix, sigmaMax_def,
        Matrix.l2_opNorm_toEuclideanCLM]
      exact norm_hypTangentMatrix_le
        (by simpa [quarticTimeRev.norm_map] using hz.le) ⟨hs.1.le, hs.2⟩
    rw [Real.norm_of_nonneg (autoSplitProduct_nonneg _ z s τ), autoSplitProduct_def]
    exact (mul_le_mul hb hf (by rw [autoStretchFwd_def]; exact sigmaMax_nonneg _)
      (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add]; ring_nf)
  · refine Eventually.of_forall fun s _ ↦ ?_
    have hc (u : ℝ) : Continuous fun z : HypPhase ↦ autoStretchFwd (quarticHypFlow 1) z u := by
      simp_rw [autoStretchFwd_def, autoTangentMap_def, sigmaMax_def]
      exact continuous_norm.comp ((contDiff_quarticHypFlow_apply 1 0 u).continuous_fderiv
        one_ne_zero)
    have hb : Continuous fun z : HypPhase ↦ autoStretchBwd (quarticHypFlow 1) z s := by
      simp_rw [autoStretchBwd_def, autoTangentMap_def, sigmaMax_def]
      exact continuous_norm.comp ((contDiff_quarticHypFlow_apply 1 0 (-s)).continuous_fderiv
        one_ne_zero)
    simp_rw [autoSplitProduct_def]; exact (hb.mul (hc (τ - s))).continuousWithinAt

/-- Leading-order spatial contrast scaling `C_LB(δ) = (2 / √45) √(c_x² + c_p²) δ² + O(δ⁴)`
for the quartic saddle model (Eq. 459). -/
theorem lbSpatialContrast_quartic_asymptotic {τ : ℝ} (hτ : 0 < τ) :
    (fun δ : ℝ ↦
      lbSpatialContrast
        (fun x p ↦ autoLagrangianBetweenness (quarticHypFlow 1) (toHyp x p) τ) δ -
      (2 / Real.sqrt 45) * Real.sqrt (quarticCx τ ^ 2 + quarticCp τ ^ 2) * δ ^ 2)
    =O[𝓝[>] 0] (fun δ ↦ δ ^ 4) := by
  obtain ⟨C, hC, r₀, hr₀, _, hbd⟩ := abs_autoLagrangianBetweenness_div_exp_sub_quad_le hτ
  let S_cp := quarticCx τ + quarticCp τ
  have hS_cp : 0 < S_cp := add_pos (quarticCx_pos hτ) (quarticCp_pos hτ)
  let δ₀ : ℝ := min (1 / (2 * Real.sqrt 2)) (min (r₀ / Real.sqrt 2)
    (min 1 (1 / (2 * (S_cp / 3 + 4 * C + 1)))))
  have hδ₀ : 0 < δ₀ := lt_min (by positivity) (lt_min (by positivity)
    (lt_min zero_lt_one (by positivity)))
  let A_lead := (2 / Real.sqrt 45) * Real.sqrt (quarticCx τ ^ 2 + quarticCp τ ^ 2)
  let K : ℝ := 16 * C + 2 * A_lead * (S_cp / 3 + 4 * C)
  refine Asymptotics.isBigO_iff.mpr ⟨K, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ ⟨hδ_pos, hδ_lt⟩
  have hδ1 : δ ≤ 1 := hδ_lt.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    (min_le_left _ _)))
  have hmem_ball : ∀ x ∈ Set.Icc (-δ) δ, ∀ p ∈ Set.Icc (-δ) δ,
      toHyp x p ∈ Metric.ball (0 : HypPhase) 1 := fun x hx p hp ↦ by
    rw [Metric.mem_ball, dist_zero_right]; refine (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [norm_sq_hypPhase_eq, toHyp_ofLp_zero, toHyp_ofLp_one, one_pow]
    have hsq := pow_lt_pow_left₀ (hδ_lt.trans_le (min_le_left _ _)) hδ_pos.le two_ne_zero
    rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num)] at hsq
    nlinarith [hx.1, hx.2, hp.1, hp.2]
  have hmem_r₀ : ∀ x ∈ Set.Icc (-δ) δ, ∀ p ∈ Set.Icc (-δ) δ, ‖toHyp x p‖ ≤ r₀ :=
    fun x hx p hp ↦ by
    refine (sq_le_sq₀ (norm_nonneg _) hr₀.le).mp ?_
    rw [norm_sq_hypPhase_eq, toHyp_ofLp_zero, toHyp_ofLp_one]
    have hsq := pow_le_pow_left₀ hδ_pos.le
      (hδ_lt.le.trans ((min_le_right _ _).trans (min_le_left _ _))) 2
    rw [div_pow, Real.sq_sqrt (by norm_num)] at hsq; nlinarith [hx.1, hx.2, hp.1, hp.2]
  let F : ℝ → ℝ → ℝ := fun x p ↦ autoLagrangianBetweenness (quarticHypFlow 1) (toHyp x p) τ
  let G : ℝ → ℝ → ℝ := fun x p ↦ F x p / Real.exp τ
  let Q : ℝ → ℝ → ℝ := fun x p ↦ quarticCx τ * x ^ 2 + quarticCp τ * p ^ 2
  let E : ℝ → ℝ → ℝ := fun x p ↦ G x p - (1 - Q x p)
  have hG_cont : ContinuousOn (fun q : ℝ × ℝ ↦ G q.1 q.2) (Set.Icc (-δ) δ ×ˢ Set.Icc (-δ) δ) :=
    ((continuousOn_autoLagrangianBetweenness_quartic hτ.le).comp
      hypPairCLE.continuous.continuousOn fun ⟨x, p⟩ ⟨hx, hp⟩ ↦ hmem_ball x hx p hp).div_const _
  have hQ_cont : ContinuousOn (fun q : ℝ × ℝ ↦ Q q.1 q.2) (Set.Icc (-δ) δ ×ˢ Set.Icc (-δ) δ) :=
    by dsimp [Q]; fun_prop
  have hE_cont : ContinuousOn (fun q : ℝ × ℝ ↦ E q.1 q.2) (Set.Icc (-δ) δ ×ˢ Set.Icc (-δ) δ) :=
    hG_cont.sub (continuousOn_const.sub hQ_cont)
  have hscale : lbSpatialContrast F δ = lbSpatialContrast G δ := by
    rw [lbSpatialContrast_def, lbSpatialContrast_def,
      show F = fun x p ↦ Real.exp τ * G x p from by
        ext x p; dsimp [G]; field_simp [(Real.exp_pos τ).ne'], squareAvg_const_mul,
      show (fun x p ↦ (Real.exp τ * G x p - Real.exp τ * squareAvg δ G) ^ 2) =
        fun x p ↦ Real.exp τ ^ 2 * (G x p - squareAvg δ G) ^ 2 from by ext; ring,
      squareAvg_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos τ).le,
      mul_div_mul_left _ _ (Real.exp_pos τ).ne']
  have hE_bd : ∀ x ∈ Set.Icc (-δ) δ, ∀ p ∈ Set.Icc (-δ) δ, |E x p| ≤ 4 * C * δ ^ 4 :=
    fun x hx p hp ↦ by
    have h : |E x p| ≤ C * ‖toHyp x p‖ ^ 4 := by
      simpa [E, G, F, Q, sub_add_eq_sub_sub] using hbd (toHyp x p) (hmem_r₀ x hx p hp)
    have hsq : ‖toHyp x p‖ ^ 2 ≤ 2 * δ ^ 2 := by
      rw [norm_sq_hypPhase_eq, toHyp_ofLp_zero, toHyp_ofLp_one]
      nlinarith [hx.1, hx.2, hp.1, hp.2]
    have h4 : ‖toHyp x p‖ ^ 4 ≤ 4 * δ ^ 4 := by
      calc ‖toHyp x p‖ ^ 4 = (‖toHyp x p‖ ^ 2) ^ 2 := by ring
        _ ≤ (2 * δ ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hsq 2
        _ = 4 * δ ^ 4 := by ring
    exact h.trans ((mul_le_mul_of_nonneg_left h4 hC.le).trans_eq (by ring))
  have hmean_E := squareAvg_abs_le hδ_pos hE_cont hE_bd
  have hmean_Q : squareAvg δ Q = S_cp * (δ ^ 2 / 3) := by
    rw [show Q = fun x p ↦ quarticCx τ * x ^ 2 + quarticCp τ * p ^ 2 from rfl,
      squareAvg_add hδ_pos (by fun_prop) (by fun_prop), squareAvg_const_mul,
      squareAvg_const_mul, squareAvg_sq_left hδ_pos.ne', squareAvg_sq_right hδ_pos.ne']
    dsimp [S_cp]; ring
  have hmean_G : squareAvg δ G = 1 - S_cp * (δ ^ 2 / 3) + squareAvg δ E := by
    rw [show G = fun x p ↦ (1 : ℝ) + (-Q x p + E x p) from by ext x p; dsimp [E]; ring,
      squareAvg_add hδ_pos continuousOn_const (hQ_cont.neg.add hE_cont),
      squareAvg_const hδ_pos.ne' 1, squareAvg_add hδ_pos hQ_cont.neg hE_cont,
      show (fun x p ↦ -Q x p) = fun x p ↦ (-1 : ℝ) * Q x p from by ext; ring,
      squareAvg_const_mul, hmean_Q]; ring
  have hmean_G_ge : 1 / 2 ≤ squareAvg δ G := by
    have hδr : δ ≤ 1 / (2 * (S_cp / 3 + 4 * C + 1)) :=
      hδ_lt.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hbd1 : S_cp * (δ ^ 2 / 3) + |squareAvg δ E| ≤ 1 / 2 := by
      have hd2 : δ ^ 2 ≤ δ := by nlinarith
      have hd4 : δ ^ 4 ≤ δ := by nlinarith [sq_nonneg δ]
      calc S_cp * (δ ^ 2 / 3) + |squareAvg δ E| ≤ (S_cp / 3 + 4 * C + 1) * δ := by nlinarith
        _ ≤ (S_cp / 3 + 4 * C + 1) * (1 / (2 * (S_cp / 3 + 4 * C + 1))) := by gcongr
        _ = 1 / 2 := by field_simp [show S_cp / 3 + 4 * C + 1 ≠ 0 by positivity]
    linarith [neg_abs_le (squareAvg δ E)]
  have hvar_Q : squareAvg δ (fun x p ↦ (Q x p - squareAvg δ Q) ^ 2) =
      (quarticCx τ ^ 2 + quarticCp τ ^ 2) * (4 * δ ^ 4 / 45) := by
    let dx : ℝ → ℝ → ℝ := fun x _ ↦ x ^ 2 - δ ^ 2 / 3
    let dp : ℝ → ℝ → ℝ := fun _ p ↦ p ^ 2 - δ ^ 2 / 3
    have hdx_c : ContinuousOn (fun q : ℝ × ℝ ↦ dx q.1 q.2) (Set.Icc (-δ) δ ×ˢ Set.Icc (-δ) δ) :=
      by dsimp [dx]; fun_prop
    have hdp_c : ContinuousOn (fun q : ℝ × ℝ ↦ dp q.1 q.2) (Set.Icc (-δ) δ ×ˢ Set.Icc (-δ) δ) :=
      by dsimp [dp]; fun_prop
    have hcross : squareAvg δ (fun x p ↦ dx x p * dp x p) = 0 := by
      rw [squareAvg_def]
      have hin (x : ℝ) : ∫ p in (-δ)..δ, dx x p * dp x p = 0 := by
        simp only [dx, dp, intervalIntegral.integral_const_mul]
        rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) (-δ) δ)
            intervalIntegrable_const, integral_pow, intervalIntegral.integral_const,
          sub_neg_eq_add, smul_eq_mul]; ring_nf
      simp [hin]
    rw [show (fun x p ↦ (Q x p - squareAvg δ Q) ^ 2) = fun x p ↦ quarticCx τ ^ 2 * dx x p ^ 2 +
        ((2 * quarticCx τ * quarticCp τ) * (dx x p * dp x p) + quarticCp τ ^ 2 * dp x p ^ 2) from
        by ext x p; rw [hmean_Q]; dsimp [Q, S_cp, dx, dp]; ring,
      squareAvg_add hδ_pos (continuousOn_const.mul (hdx_c.pow 2))
        ((continuousOn_const.mul (hdx_c.mul hdp_c)).add (continuousOn_const.mul (hdp_c.pow 2))),
      squareAvg_add hδ_pos (continuousOn_const.mul (hdx_c.mul hdp_c))
        (continuousOn_const.mul (hdp_c.pow 2)),
      squareAvg_const_mul, squareAvg_const_mul, squareAvg_const_mul, hcross,
      show squareAvg δ (fun x p ↦ dx x p ^ 2) = 4 * δ ^ 4 / 45 from squareAvg_quad_var hδ_pos.ne',
      show squareAvg δ (fun x p ↦ dp x p ^ 2) = 4 * δ ^ 4 / 45 from
        squareAvg_quad_var_right hδ_pos.ne']; ring
  have hsqrt_Q : Real.sqrt (squareAvg δ (fun x p ↦ (Q x p - squareAvg δ Q) ^ 2)) =
      A_lead * δ ^ 2 := by
    rw [hvar_Q, show (quarticCx τ ^ 2 + quarticCp τ ^ 2) * (4 * δ ^ 4 / 45) =
        ((4 : ℝ) / 45) * (quarticCx τ ^ 2 + quarticCp τ ^ 2) * (δ ^ 2) ^ 2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_div (by norm_num),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      Real.sqrt_sq (sq_nonneg δ)]
  let Qf : ℝ → ℝ → ℝ := fun x p ↦ Q x p - squareAvg δ Q
  let Ef : ℝ → ℝ → ℝ := fun x p ↦ E x p - squareAvg δ E
  have hnum_sub :
      |Real.sqrt (squareAvg δ (fun x p ↦ (G x p - squareAvg δ G) ^ 2)) - A_lead * δ ^ 2| ≤
        8 * C * δ ^ 4 := by
    rw [show squareAvg δ (fun x p ↦ (G x p - squareAvg δ G) ^ 2) =
        squareAvg δ (fun x p ↦ (Qf x p - Ef x p) ^ 2) by
        congr 1; ext x p; dsimp [Qf, Ef, E]; rw [hmean_G, hmean_Q]; ring, ← hsqrt_Q]
    refine (sqrt_squareAvg_sub_abs_le hδ_pos (hQ_cont.sub continuousOn_const)
      (hE_cont.sub continuousOn_const)).trans ?_
    have hmono := squareAvg_mono hδ_pos (f := fun x p ↦ Ef x p ^ 2)
      (g := fun _ _ ↦ (8 * C * δ ^ 4) ^ 2) ((hE_cont.sub continuousOn_const).pow 2)
      continuousOn_const fun x hx p hp ↦ by
      rw [← sq_abs (Ef x p)]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((abs_sub _ _).trans (by linarith [hE_bd x hx p hp, hmean_E])) 2
    rw [squareAvg_const hδ_pos.ne'] at hmono
    exact (Real.sqrt_le_sqrt hmono).trans_eq (Real.sqrt_sq (by positivity))
  have hden_sub : |1 - squareAvg δ G| ≤ (S_cp / 3 + 4 * C) * δ ^ 2 := by
    have h21 : δ ^ 2 ≤ 1 := by nlinarith
    have h42 : δ ^ 4 ≤ δ ^ 2 := by nlinarith [sq_nonneg δ, h21]
    rw [hmean_G, show 1 - (1 - S_cp * (δ ^ 2 / 3) + squareAvg δ E) =
        S_cp * (δ ^ 2 / 3) - squareAvg δ E by ring]
    exact (abs_sub _ _).trans (by
      rw [abs_of_nonneg (by positivity : 0 ≤ S_cp * (δ ^ 2 / 3))]; nlinarith [abs_le.mp hmean_E])
  let numG := Real.sqrt (squareAvg δ (fun x p ↦ (G x p - squareAvg δ G) ^ 2))
  have hG_ne : squareAvg δ G ≠ 0 := by linarith
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg hδ_pos.le 4), hscale,
    lbSpatialContrast_def]
  change |numG / squareAvg δ G - A_lead * δ ^ 2| ≤ K * δ ^ 4
  rw [show numG / squareAvg δ G - A_lead * δ ^ 2 = (numG - A_lead * δ ^ 2) / squareAvg δ G +
      A_lead * δ ^ 2 * (1 - squareAvg δ G) / squareAvg δ G by field_simp [hG_ne]; ring]
  have h1 : |(numG - A_lead * δ ^ 2) / squareAvg δ G| ≤ 16 * C * δ ^ 4 := by
    rw [abs_div, abs_of_pos (by linarith : 0 < squareAvg δ G), div_le_iff₀ (by linarith)]
    calc |numG - A_lead * δ ^ 2| ≤ 8 * C * δ ^ 4 := hnum_sub
      _ = 16 * C * δ ^ 4 * (1 / 2) := by ring
      _ ≤ 16 * C * δ ^ 4 * squareAvg δ G := by gcongr
  have h2 : |A_lead * δ ^ 2 * (1 - squareAvg δ G) / squareAvg δ G| ≤
      2 * A_lead * (S_cp / 3 + 4 * C) * δ ^ 4 := by
    rw [abs_div, abs_mul, abs_mul, abs_of_pos (by linarith : 0 < squareAvg δ G),
      abs_of_nonneg (by dsimp [A_lead]; positivity : 0 ≤ A_lead),
      abs_of_nonneg (sq_nonneg δ), div_le_iff₀ (by linarith)]
    calc A_lead * δ ^ 2 * |1 - squareAvg δ G| ≤ A_lead * δ ^ 2 * ((S_cp / 3 + 4 * C) * δ ^ 2) :=
          by gcongr
      _ = 2 * A_lead * (S_cp / 3 + 4 * C) * δ ^ 4 * (1 / 2) := by ring
      _ ≤ 2 * A_lead * (S_cp / 3 + 4 * C) * δ ^ 4 * squareAvg δ G := by gcongr
  exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by dsimp [K]; ring))

/-- Leading-order spatial contrast scaling on the full 2-DOF energy section `y = 0, p_y > 0`
for any `0 < E` (in particular `E = 1 / 2`, Sec. 4.1 Eqs. 359, 365, 459). -/
theorem lbSpatialContrast_quarticFull_asymptotic {E τ : ℝ} (hE : 0 < E) (hτ : 0 < τ) :
    (fun δ : ℝ ↦
      lbSpatialContrast
        (fun x p ↦ autoLagrangianBetweenness (quarticFullFlow E)
          (quarticSectionLift E (toHyp x p)) τ) δ -
      (2 / Real.sqrt 45) * Real.sqrt (quarticCx τ ^ 2 + quarticCp τ ^ 2) * δ ^ 2)
    =O[𝓝[>] 0] (fun δ ↦ δ ^ 4) := by
  refine (lbSpatialContrast_quartic_asymptotic hτ).congr' ?_ EventuallyEq.rfl
  filter_upwards [Ioo_mem_nhdsGT (lt_min (by norm_num : (0 : ℝ) < 1 / 2) (Real.sqrt_pos.mpr hE))]
    with δ ⟨hδ0, hδ1⟩
  have hδ_half : δ < 1 / 2 := hδ1.trans_le (min_le_left _ _)
  have hδ_sqrt : δ < Real.sqrt E := hδ1.trans_le (min_le_right _ _)
  have hδ_sq_E : δ ^ 2 < E := by
    calc δ ^ 2 < Real.sqrt E ^ 2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg E]) hδ_sqrt
      _ = E := Real.sq_sqrt hE.le
  congr 1
  refine lbSpatialContrast_congr hδ0.le fun x hx p hp ↦ ?_
  have hx2 : x ^ 2 ≤ δ ^ 2 := by nlinarith [hx.1, hx.2]
  have hp2 : p ^ 2 ≤ δ ^ 2 := by nlinarith [hp.1, hp.2]
  have hδ_sq_quarter : δ ^ 2 < 1 / 4 := by nlinarith
  have hx4 : x ^ 4 ≤ x ^ 2 / 4 := by nlinarith [sq_nonneg x]
  have hham_E : quarticHypHam (toHyp x p) < E := by
    rw [quarticHypHam_def, toHyp_ofLp_zero, toHyp_ofLp_one]
    linarith [sq_nonneg x, hE]
  have hham_one : quarticHypHam (toHyp x p) < 1 + 1 / 2 := by
    rw [quarticHypHam_def, toHyp_ofLp_zero, toHyp_ofLp_one]
    linarith [sq_nonneg x]
  rw [autoLagrangianBetweenness_quarticFull_eq_hyp, quarticSectionLift_def,
    quarticHypProj_quarticPairCLE]
  exact autoLagrangianBetweenness_quarticHyp_eq_of_lt hham_one (by linarith) τ

/-! ### General Local Spatial-Contrast Flattening Theorem -/

/-- Local spatial flattening: if `F` is continuous on a square `[-r, r]²` (`r > 0`) and
`F 0 0 ≠ 0`, then `lbSpatialContrast F δ → 0` as `δ → 0⁺`. -/
theorem tendsto_lbSpatialContrast_zero_of_continuousOn {F : ℝ → ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hcont : ContinuousOn (fun q : ℝ × ℝ ↦ F q.1 q.2) (Set.Icc (-r) r ×ˢ Set.Icc (-r) r))
    (h0 : F 0 0 ≠ 0) :
    Tendsto (lbSpatialContrast F) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let m : ℝ := |F 0 0|
  have hm : 0 < m := abs_pos.mpr h0
  let η : ℝ := min (m / 2) (ε * m / 8)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hmem_nhd : Set.Icc (-r) r ×ˢ Set.Icc (-r) r ∈ 𝓝 ((0 : ℝ), (0 : ℝ)) :=
    Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds
      ⟨⟨neg_lt_zero.mpr hr, hr⟩, ⟨neg_lt_zero.mpr hr, hr⟩⟩) fun q hq ↦
      ⟨Ioo_subset_Icc_self hq.1, Ioo_subset_Icc_self hq.2⟩
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt hmem_nhd) η hη
  let δ₀ : ℝ := min r δ₁
  have hδ₀ : 0 < δ₀ := lt_min hr hδ₁_pos
  filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ ⟨hδ_pos, hδ_lt⟩
  have hδr : δ ≤ r := hδ_lt.le.trans (min_le_left _ _)
  have hδ1 : δ < δ₁ := hδ_lt.trans_le (min_le_right _ _)
  have hsq_sub : Set.Icc (-δ) δ ×ˢ Set.Icc (-δ) δ ⊆ Set.Icc (-r) r ×ˢ Set.Icc (-r) r :=
    Set.prod_mono (Set.Icc_subset_Icc (neg_le_neg hδr) hδr)
      (Set.Icc_subset_Icc (neg_le_neg hδr) hδr)
  have hF_cont : ContinuousOn (fun q : ℝ × ℝ ↦ F q.1 q.2) (Set.Icc (-δ) δ ×ˢ Set.Icc (-δ) δ) :=
    hcont.mono hsq_sub
  have hclose : ∀ x ∈ Set.Icc (-δ) δ, ∀ p ∈ Set.Icc (-δ) δ, |F x p - F 0 0| ≤ η :=
    fun x hx p hp ↦ by
    have hdist : dist (x, p) ((0 : ℝ), (0 : ℝ)) < δ₁ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
      exact max_lt ((abs_le.mpr hx).trans_lt hδ1) ((abs_le.mpr hp).trans_lt hδ1)
    exact le_of_lt (by simpa [Real.dist_eq] using hδ₁ hdist)
  have havg_close : |squareAvg δ F - F 0 0| ≤ η := by
    rw [show squareAvg δ F - F 0 0 = squareAvg δ (fun x p ↦ F x p - F 0 0) from by
      rw [squareAvg_sub hδ_pos hF_cont continuousOn_const, squareAvg_const hδ_pos.ne']]
    exact squareAvg_abs_le hδ_pos (hF_cont.sub continuousOn_const) hclose
  have havg_ge : m / 2 ≤ |squareAvg δ F| := by
    have htri : m ≤ |squareAvg δ F| + |squareAvg δ F - F 0 0| := by
      calc m = |F 0 0| := rfl
        _ = |squareAvg δ F - (squareAvg δ F - F 0 0)| := by ring_nf
        _ ≤ |squareAvg δ F| + |squareAvg δ F - F 0 0| := abs_sub _ _
    have hηm : η ≤ m / 2 := min_le_left _ _
    linarith
  have hvar_bd : ∀ x ∈ Set.Icc (-δ) δ, ∀ p ∈ Set.Icc (-δ) δ,
      (F x p - squareAvg δ F) ^ 2 ≤ (2 * η) ^ 2 := fun x hx p hp ↦ by
    rw [← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    calc |F x p - squareAvg δ F|
        = |(F x p - F 0 0) - (squareAvg δ F - F 0 0)| := by ring_nf
      _ ≤ |F x p - F 0 0| + |squareAvg δ F - F 0 0| := abs_sub _ _
      _ ≤ η + η := add_le_add (hclose x hx p hp) havg_close
      _ = 2 * η := by ring
  have hvar_avg : squareAvg δ (fun x p ↦ (F x p - squareAvg δ F) ^ 2) ≤ (2 * η) ^ 2 := by
    have hle := squareAvg_mono hδ_pos ((hF_cont.sub continuousOn_const).pow 2)
      continuousOn_const hvar_bd
    rwa [squareAvg_const hδ_pos.ne'] at hle
  have hnum_bd : Real.sqrt (squareAvg δ (fun x p ↦ (F x p - squareAvg δ F) ^ 2)) ≤ 2 * η :=
    (Real.sqrt_le_sqrt hvar_avg).trans_eq (Real.sqrt_sq (by positivity))
  rw [Real.dist_eq, sub_zero, lbSpatialContrast_def, abs_div,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  calc Real.sqrt (squareAvg δ (fun x p ↦ (F x p - squareAvg δ F) ^ 2)) / |squareAvg δ F|
      ≤ (2 * η) / (m / 2) := div_le_div₀ (by positivity) hnum_bd (by positivity) havg_ge
    _ = 4 * η / m := by ring
    _ ≤ 4 * (ε * m / 8) / m := by gcongr; exact min_le_right _ _
    _ = ε / 2 := by field_simp [hm.ne']; ring
    _ < ε := half_lt_self hε

/-- Local spatial flattening: if `F` is continuous on a neighborhood of `(0, 0)` and
`F 0 0 ≠ 0`, then `lbSpatialContrast F δ → 0` as `δ → 0⁺`. -/
theorem tendsto_lbSpatialContrast_zero_of_continuousAt {F : ℝ → ℝ → ℝ}
    (hcont : ∀ᶠ q in 𝓝 ((0 : ℝ), (0 : ℝ)), ContinuousAt (fun q : ℝ × ℝ ↦ F q.1 q.2) q)
    (h0 : F 0 0 ≠ 0) :
    Tendsto (lbSpatialContrast F) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hcont
  refine tendsto_lbSpatialContrast_zero_of_continuousOn (by positivity : 0 < r / 2) ?_ h0
  intro q hq
  refine (hball ?_).continuousWithinAt
  rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
  exact max_lt ((abs_le.mpr hq.1).trans_lt (by linarith))
    ((abs_le.mpr hq.2).trans_lt (by linarith))

/-- Local spatial-contrast flattening `C_LB(δ) → 0` as `δ → 0⁺` on the fixed-energy section
`E = 1 / 2` around the hyperbolic periodic orbit of the coupled 2-DOF model (Eq. 527). -/
theorem lbSpatialContrast_coupled_tendsto_zero (eps eta R : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (lbSpatialContrast fun x p ↦
        autoLagrangianBetweenness (coupledCutoffFlow eps eta R)
          (coupledSectionLift eps eta (1 / 2) (toHyp x p)) τ)
      (𝓝[>] 0) (𝓝 0) :=
  tendsto_lbSpatialContrast_zero_of_continuousAt
    (Eventually.of_forall fun _ ↦
      (continuous_autoLagrangianBetweenness_coupledSection eps eta R (1 / 2) τ).continuousAt)
    (pos_autoLagrangianBetweenness_coupledSection_zero eps eta R hτ).ne'

/-- Combined Eq. (527) coupled-model flattening theorem: for cutoff radius `1 < R` and
`0 < τ`, on a neighborhood of `(0, 0)` the section trajectories evolve as exact solutions of the
uncut coupled Hamiltonian ODE (Eq. 483) at energy `1 / 2` over `[-τ, τ]`, and their spatial
contrast satisfies `C_LB(δ) → 0` as `δ → 0⁺`. -/
theorem lbSpatialContrast_coupled_tendsto_zero_uncut {eps eta R τ : ℝ} (hR : 1 < R)
    (hτ : 0 < τ) :
    (∀ᶠ q : ℝ × ℝ in 𝓝 ((0 : ℝ), (0 : ℝ)), ∀ t ∈ Set.Icc (-τ) τ,
      HasDerivAt (fun s ↦ coupledCutoffFlow eps eta R s
          (coupledSectionLift eps eta (1 / 2) (toHyp q.1 q.2)))
        (coupledHamiltonianVF eps eta (coupledCutoffFlow eps eta R t
          (coupledSectionLift eps eta (1 / 2) (toHyp q.1 q.2)))) t ∧
      coupledHam eps eta (coupledCutoffFlow eps eta R t
        (coupledSectionLift eps eta (1 / 2) (toHyp q.1 q.2))) = 1 / 2) ∧
      Tendsto (lbSpatialContrast fun x p ↦
          autoLagrangianBetweenness (coupledCutoffFlow eps eta R)
            (coupledSectionLift eps eta (1 / 2) (toHyp x p)) τ)
        (𝓝[>] 0) (𝓝 0) := by
  refine ⟨?_, lbSpatialContrast_coupled_tendsto_zero eps eta R hτ⟩
  filter_upwards [coupledCutoffFlow_section_solves_coupledHamiltonianVF (eps := eps) (eta := eta)
    hR τ] with q hq t ht
  rw [toHyp_def, Prod.mk.eta]
  exact hq t (by rwa [abs_of_pos hτ])

end Papers.arxiv_2609_14378
