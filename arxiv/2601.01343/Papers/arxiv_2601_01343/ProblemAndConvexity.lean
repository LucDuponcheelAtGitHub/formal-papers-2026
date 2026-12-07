module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenjie Zhong, Zhipeng Li, Shangzhi Xu,
   Xiaohu Li, Luodan Zhang, Jianjun Yuan, "A Globally Convergent Variational Framework for Mode
   Number Detection via Spectral Cutting Curves", arXiv:2601.01343 (v3),
   https://arxiv.org/abs/2601.01343. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpOrder
public import Papers.arxiv_2601_01343.SobolevInterval

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Variational Supporting Baseline Problem and Lemma 1 (Convexity)

Formalizes the variational formulation for finding the supporting baseline `g ∈ H²(a, b)` of a
nonnegative spectrum `f` on a bounded open interval `(a, b)` (`a < b`) in `arXiv:2601.01343v3`
(Section 2.2 and Supplementary Section 2.1):

- Problem record `VariationalBaseline`, the weighted curvature bilinear form `curvatureBilin`,
  the general clamped quadratic functional `clampedQuadratic`, the primal objective `primalObj`,
  and the clamped constrained feasible set `feasibleSet` (`0 ≤ g ≤ f` a.e. on `(a, b)`).
- **Lemma 1** (`convexOn_primalObj`, `convex_feasibleSet`): exact quadratic expansion
  `primalObj_convex_comb` establishing convexity of `O(g) = ∫ α (g'')² - ∫ β g` and
  convexity/norm-closedness of `feasibleSet`.

## Main declarations

* `Papers.arxiv_2601_01343.VariationalBaseline`,
  `Papers.arxiv_2601_01343.VariationalBaseline.ofH2Spectrum`: problem setup.
* `Papers.arxiv_2601_01343.VariationalBaseline.curvatureBilin`,
  `Papers.arxiv_2601_01343.VariationalBaseline.clampedQuadratic`,
  `Papers.arxiv_2601_01343.VariationalBaseline.primalObj`,
  `Papers.arxiv_2601_01343.VariationalBaseline.feasibleSet`: objectives and feasible set.
* `Papers.arxiv_2601_01343.VariationalBaseline.convexOn_primalObj`,
  `Papers.arxiv_2601_01343.VariationalBaseline.convex_feasibleSet`: Lemma 1.

## Source correspondence

* `main.tex` (`arXiv:2601.01343v3`):
  * Eqs. `(\ref{opt})`, `(\ref{std})` (lines 123–149): `VariationalBaseline.primalObj`,
    `VariationalBaseline.feasibleSet`.
  * Eq. `(\ref{con})` (lines 196–200): `VariationalBaseline.ofH2Spectrum`.
  * Lemma 1 (lines 243–245): `VariationalBaseline.convexOn_primalObj`,
    `VariationalBaseline.convex_feasibleSet`.
* `ex_supplement.tex`:
  * Section 2.1 (`\label{Proof_of_convexity}`, lines 101–113 and lines 177–178):
    `VariationalBaseline.primalObj_convex_comb`, `VariationalBaseline.convexOn_primalObj`,
    `VariationalBaseline.convex_feasibleSet`.

## Formalization Notes

None for the results in this module (`P.g0` witnesses nonemptiness of `feasibleSet`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2601_01343

/-- The constrained variational supporting-baseline problem on `(a, b)`:
minimize `∫ α (g'')² - ∫ β g` over clamped `g ∈ H²(a, b)` satisfying `0 ≤ g ≤ f` a.e.,
with `g0` supplying a feasible clamped boundary lift (`h2ClampedTraceL hab g0 = bc`). -/
structure VariationalBaseline (a b : ℝ) where
  /-- Left endpoint strictly below right endpoint. -/
  hab : a < b
  /-- Target nonnegative spectrum `f ∈ L²(a, b)`. -/
  f : L2Interval a b
  /-- Nonnegativity `0 ≤ f` almost everywhere on `(a, b)`. -/
  f_nonneg : 0 ≤ f
  /-- Curvature penalty weight `α : ℝ → ℝ`. -/
  α : ℝ → ℝ
  /-- Strict positive lower bound `α₀ > 0` for `α`. -/
  α₀ : ℝ
  /-- Upper bound `α₁` for `α`. -/
  α₁ : ℝ
  /-- Positivity `0 < α₀`. -/
  hα₀ : 0 < α₀
  /-- Strong measurability of `α` on `(a, b)`. -/
  hα_meas : AEStronglyMeasurable α (volume.restrict (Ioo a b))
  /-- Almost-everywhere bounds `α₀ ≤ α x ≤ α₁` on `(a, b)`. -/
  hα_bound : ∀ᵐ x ∂volume.restrict (Ioo a b), α₀ ≤ α x ∧ α x ≤ α₁
  /-- Supporting-area linear weight `β ∈ L²(a, b)`. -/
  β : L2Interval a b
  /-- Almost-everywhere positivity `0 < β x` on `(a, b)`. -/
  β_pos : ∀ᵐ x ∂volume.restrict (Ioo a b), 0 < β x
  /-- Prescribed clamped boundary tuple `((g(a), g(b)), (g'(a), g'(b)))`. -/
  bc : (ℝ × ℝ) × (ℝ × ℝ)
  /-- Feasible clamped boundary representative `g0 ∈ H²(a, b)`. -/
  g0 : H2Interval a b
  /-- Clamped boundary match `h2ClampedTraceL hab g0 = bc`. -/
  g0_trace : h2ClampedTraceL hab g0 = bc
  /-- Feasible nonnegativity `0 ≤ g0` in `L²(a, b)`. -/
  g0_nonneg : 0 ≤ h2ValL a b g0
  /-- Feasible upper bound `g0 ≤ f` in `L²(a, b)`. -/
  g0_le_f : h2ValL a b g0 ≤ f

namespace VariationalBaseline

section ProblemDefs

variable {a b : ℝ} (P : VariationalBaseline a b)

/-- Upper bound `α₀ ≤ α₁` from the nonempty restricted measure on `(a, b)`. -/
theorem α₀_le_α₁ : P.α₀ ≤ P.α₁ := by
  have : (ae (volume.restrict (Ioo a b))).NeBot :=
    ae_restrict_neBot.2 (by simp [P.hab])
  obtain ⟨x, hx⟩ := P.hα_bound.exists
  exact hx.1.trans hx.2

/-- Upper bound `0 < α₁`. -/
theorem hα₁ : 0 < P.α₁ :=
  lt_of_lt_of_le P.hα₀ P.α₀_le_α₁

/-- Canonical constructor when the target spectrum `f` itself lies in `H²(a, b)` and `0 ≤ f`
(setting `bc = h2ClampedTraceL hab f` and `g0 = f`, as in `\ref{con}`). -/
def ofH2Spectrum {a b : ℝ} (hab : a < b) (f : H2Interval a b)
    (hf_nn : 0 ≤ h2ValL a b f) (α : ℝ → ℝ) (α₀ α₁ : ℝ) (hα₀ : 0 < α₀)
    (hα_meas : AEStronglyMeasurable α (volume.restrict (Ioo a b)))
    (hα_bound : ∀ᵐ x ∂volume.restrict (Ioo a b), α₀ ≤ α x ∧ α x ≤ α₁)
    (β : L2Interval a b) (β_pos : ∀ᵐ x ∂volume.restrict (Ioo a b), 0 < β x) :
    VariationalBaseline a b where
  hab := hab
  f := h2ValL a b f
  f_nonneg := hf_nn
  α := α
  α₀ := α₀
  α₁ := α₁
  hα₀ := hα₀
  hα_meas := hα_meas
  hα_bound := hα_bound
  β := β
  β_pos := β_pos
  bc := h2ClampedTraceL hab f
  g0 := f
  g0_trace := rfl
  g0_nonneg := hf_nn
  g0_le_f := le_rfl

/-- Integrability of `x ↦ P.α x * (u x * v x)` on `(a, b)` for `u, v ∈ L²(a, b)`. -/
theorem integrable_α_mul (u v : L2Interval a b) :
    Integrable (fun x ↦ P.α x * (u x * v x)) (volume.restrict (Ioo a b)) := by
  have huv : Integrable (fun x ↦ u x * v x) (volume.restrict (Ioo a b)) := by
    have h0 : Integrable (fun x ↦ ⟪u x, v x⟫) (volume.restrict (Ioo a b)) :=
      L2.integrable_inner u v
    refine h0.congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [RCLike.inner_apply, conj_trivial, mul_comm]
  refine (huv.norm.const_mul P.α₁).mono'
    (P.hα_meas.mul ((Lp.aestronglyMeasurable u).mul (Lp.aestronglyMeasurable v))) ?_
  filter_upwards [P.hα_bound] with x hx
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (P.hα₀.le.trans hx.1)]
  exact mul_le_mul_of_nonneg_right hx.2 (norm_nonneg _)

/-- Weighted curvature bilinear energy `B(u, v) = ∫_{(a, b)} α(x) u''(x) v''(x) dx`. -/
def curvatureBilin (u v : H2Interval a b) : ℝ :=
  ∫ x in Ioo a b, P.α x * (h2D2L a b u x * h2D2L a b v x)

/-- Defining formula for `curvatureBilin`. -/
theorem curvatureBilin_def (u v : H2Interval a b) :
    P.curvatureBilin u v = ∫ x in Ioo a b, P.α x * (h2D2L a b u x * h2D2L a b v x) :=
  rfl

/-- Symmetry of `curvatureBilin`. -/
theorem curvatureBilin_symm (u v : H2Interval a b) :
    P.curvatureBilin u v = P.curvatureBilin v u := by
  simp only [curvatureBilin_def]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ by ring)

/-- Additivity in the left argument for `curvatureBilin`. -/
theorem curvatureBilin_add_left (u₁ u₂ v : H2Interval a b) :
    P.curvatureBilin (u₁ + u₂) v = P.curvatureBilin u₁ v + P.curvatureBilin u₂ v := by
  simp only [curvatureBilin_def]
  rw [← integral_add (P.integrable_α_mul (h2D2L a b u₁) (h2D2L a b v))
    (P.integrable_α_mul (h2D2L a b u₂) (h2D2L a b v))]
  refine integral_congr_ae ?_
  have hadd : (h2D2L a b (u₁ + u₂) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ h2D2L a b u₁ x + h2D2L a b u₂ x := by
    rw [map_add]
    exact Lp.coeFn_add (h2D2L a b u₁) (h2D2L a b u₂)
  filter_upwards [hadd] with x hx
  rw [hx]
  ring

/-- Scalar linearity in the left argument for `curvatureBilin`. -/
theorem curvatureBilin_smul_left (c : ℝ) (u v : H2Interval a b) :
    P.curvatureBilin (c • u) v = c * P.curvatureBilin u v := by
  simp only [curvatureBilin_def]
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  have hsmul : (h2D2L a b (c • u) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ c * h2D2L a b u x := by
    rw [map_smul]
    exact Lp.coeFn_smul c (h2D2L a b u)
  filter_upwards [hsmul] with x hx
  rw [hx]
  ring

/-- Additivity in the right argument for `curvatureBilin`. -/
theorem curvatureBilin_add_right (u v₁ v₂ : H2Interval a b) :
    P.curvatureBilin u (v₁ + v₂) = P.curvatureBilin u v₁ + P.curvatureBilin u v₂ := by
  rw [P.curvatureBilin_symm, P.curvatureBilin_add_left,
    P.curvatureBilin_symm v₁ u, P.curvatureBilin_symm v₂ u]

/-- Scalar linearity in the right argument for `curvatureBilin`. -/
theorem curvatureBilin_smul_right (c : ℝ) (u v : H2Interval a b) :
    P.curvatureBilin u (c • v) = c * P.curvatureBilin u v := by
  rw [P.curvatureBilin_symm, P.curvatureBilin_smul_left, P.curvatureBilin_symm]

/-- Subtraction in the left argument for `curvatureBilin`. -/
theorem curvatureBilin_sub_left (u₁ u₂ v : H2Interval a b) :
    P.curvatureBilin (u₁ - u₂) v = P.curvatureBilin u₁ v - P.curvatureBilin u₂ v := by
  have hm : u₁ - u₂ = u₁ + (-1 : ℝ) • u₂ := by rw [neg_one_smul, sub_eq_add_neg]
  rw [hm, P.curvatureBilin_add_left, P.curvatureBilin_smul_left]
  ring

/-- Subtraction in the right argument for `curvatureBilin`. -/
theorem curvatureBilin_sub_right (u v₁ v₂ : H2Interval a b) :
    P.curvatureBilin u (v₁ - v₂) = P.curvatureBilin u v₁ - P.curvatureBilin u v₂ := by
  rw [P.curvatureBilin_symm, P.curvatureBilin_sub_left,
    P.curvatureBilin_symm v₁ u, P.curvatureBilin_symm v₂ u]

/-- Lower and upper quadratic bounds `α₀ ‖u''‖² ≤ B(u, u) ≤ α₁ ‖u''‖²`. -/
theorem curvatureBilin_bounds (u : H2Interval a b) :
    P.α₀ * ‖h2D2L a b u‖ ^ 2 ≤ P.curvatureBilin u u ∧
      P.curvatureBilin u u ≤ P.α₁ * ‖h2D2L a b u‖ ^ 2 := by
  have hsq : ∫ x in Ioo a b, h2D2L a b u x * h2D2L a b u x = ‖h2D2L a b u‖ ^ 2 := by
    have h := Lp.integral_norm_sq_eq_norm_sq (h2D2L a b u)
    have h' : ∫ x in Ioo a b, h2D2L a b u x ^ 2 = ‖h2D2L a b u‖ ^ 2 := by
      simpa only [Real.norm_eq_abs, sq_abs] using h
    simpa only [sq] using h'
  have hint_sq : Integrable (fun x ↦ h2D2L a b u x * h2D2L a b u x)
      (volume.restrict (Ioo a b)) := by
    have h0 : Integrable (fun x ↦ ⟪h2D2L a b u x, h2D2L a b u x⟫)
        (volume.restrict (Ioo a b)) := L2.integrable_inner (h2D2L a b u) (h2D2L a b u)
    refine h0.congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [RCLike.inner_apply, conj_trivial]
  have hlo : P.α₀ * ‖h2D2L a b u‖ ^ 2 ≤ P.curvatureBilin u u := by
    rw [← hsq, ← integral_const_mul, curvatureBilin_def]
    refine integral_mono_ae (hint_sq.const_mul P.α₀)
      (P.integrable_α_mul (h2D2L a b u) (h2D2L a b u)) ?_
    filter_upwards [P.hα_bound] with x hx
    exact mul_le_mul_of_nonneg_right hx.1 (mul_self_nonneg _)
  have hhi : P.curvatureBilin u u ≤ P.α₁ * ‖h2D2L a b u‖ ^ 2 := by
    rw [← hsq, ← integral_const_mul, curvatureBilin_def]
    refine integral_mono_ae (P.integrable_α_mul (h2D2L a b u) (h2D2L a b u))
      (hint_sq.const_mul P.α₁) ?_
    filter_upwards [P.hα_bound] with x hx
    exact mul_le_mul_of_nonneg_right hx.2 (mul_self_nonneg _)
  exact ⟨hlo, hhi⟩

/-- Nonnegativity of the diagonal curvature form `B(u, u) ≥ 0`. -/
theorem curvatureBilin_nonneg (u : H2Interval a b) : 0 ≤ P.curvatureBilin u u :=
  le_trans (mul_nonneg P.hα₀.le (sq_nonneg _)) (P.curvatureBilin_bounds u).1

/-- Cauchy–Schwarz bound `|B(u, v)| ≤ α₁ ‖u''‖ ‖v''‖`. -/
theorem abs_curvatureBilin_le (u v : H2Interval a b) :
    |P.curvatureBilin u v| ≤ P.α₁ * ‖h2D2L a b u‖ * ‖h2D2L a b v‖ := by
  rw [curvatureBilin_def, ← Real.norm_eq_abs]
  have hnorm := MeasureTheory.norm_integral_le_integral_norm
    (μ := volume.restrict (Ioo a b))
    (fun x ↦ P.α x * (h2D2L a b u x * h2D2L a b v x))
  have huv_int : Integrable (fun x ↦ |h2D2L a b u x| * |h2D2L a b v x|)
      (volume.restrict (Ioo a b)) := by
    have h0 : Integrable (fun x ↦ ⟪h2D2L a b u x, h2D2L a b v x⟫)
        (volume.restrict (Ioo a b)) := L2.integrable_inner (h2D2L a b u) (h2D2L a b v)
    refine h0.norm.congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, RCLike.inner_apply, conj_trivial, abs_mul, mul_comm]
  have hbound : ∫ x in Ioo a b, ‖P.α x * (h2D2L a b u x * h2D2L a b v x)‖ ≤
      P.α₁ * ∫ x in Ioo a b, |h2D2L a b u x| * |h2D2L a b v x| := by
    rw [← integral_const_mul]
    refine integral_mono_ae (P.integrable_α_mul _ _).norm (huv_int.const_mul P.α₁) ?_
    filter_upwards [P.hα_bound] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.hα₀.le.trans hx.1), abs_mul]
    exact mul_le_mul_of_nonneg_right hx.2 (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hint_cs : ∫ x in Ioo a b, |h2D2L a b u x| * |h2D2L a b v x| ≤
      ‖h2D2L a b u‖ * ‖h2D2L a b v‖ := by
    have h0 := abs_real_inner_le_norm |h2D2L a b u| |h2D2L a b v|
    have hl : ∫ x in Ioo a b, |h2D2L a b u x| * |h2D2L a b v x| =
        ⟪|h2D2L a b u|, |h2D2L a b v|⟫ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_abs (h2D2L a b u), Lp.coeFn_abs (h2D2L a b v)] with x hx1 hx2
      rw [RCLike.inner_apply, conj_trivial, hx1, hx2, mul_comm]
    have hn1 : ‖|h2D2L a b u|‖ = ‖h2D2L a b u‖ := by
      rw [Lp.norm_def, Lp.norm_def]
      congr 1
      refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
      filter_upwards [Lp.coeFn_abs (h2D2L a b u)] with x hx
      rw [hx, Real.norm_eq_abs, abs_abs, Real.norm_eq_abs]
    have hn2 : ‖|h2D2L a b v|‖ = ‖h2D2L a b v‖ := by
      rw [Lp.norm_def, Lp.norm_def]
      congr 1
      refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
      filter_upwards [Lp.coeFn_abs (h2D2L a b v)] with x hx
      rw [hx, Real.norm_eq_abs, abs_abs, Real.norm_eq_abs]
    rw [hl, ← hn1, ← hn2]
    exact (le_abs_self _).trans h0
  calc ‖∫ x in Ioo a b, P.α x * (h2D2L a b u x * h2D2L a b v x)‖
      ≤ P.α₁ * ∫ x in Ioo a b, |h2D2L a b u x| * |h2D2L a b v x| := hnorm.trans hbound
    _ ≤ P.α₁ * (‖h2D2L a b u‖ * ‖h2D2L a b v‖) :=
        mul_le_mul_of_nonneg_left hint_cs P.hα₁.le
    _ = P.α₁ * ‖h2D2L a b u‖ * ‖h2D2L a b v‖ := by ring

/-- Continuity of `u ↦ curvatureBilin u u` on `H²(a, b)`. -/
theorem continuous_curvatureBilin_diag :
    Continuous (fun u : H2Interval a b ↦ P.curvatureBilin u u) := by
  refine continuous_iff_continuousAt.2 fun u ↦ Metric.continuousAt_iff.2 fun ε hε ↦ ?_
  set K : ℝ := P.α₁ * ‖h2D2L a b‖ ^ 2 * (2 * ‖u‖ + 1) + 1
  have hK : 0 < K := add_pos_of_nonneg_of_pos
    (mul_nonneg (mul_nonneg P.hα₁.le (sq_nonneg _)) (by linarith [norm_nonneg u])) zero_lt_one
  refine ⟨min 1 (ε / K), lt_min zero_lt_one (div_pos hε hK), fun v hv ↦ ?_⟩
  have hdiff : P.curvatureBilin v v - P.curvatureBilin u u =
      P.curvatureBilin (v - u) (v + u) := by
    rw [P.curvatureBilin_sub_left, P.curvatureBilin_add_right, P.curvatureBilin_add_right,
      P.curvatureBilin_symm u v]
    ring
  have hd1 : ‖h2D2L a b (v - u)‖ ≤ ‖h2D2L a b‖ * ‖v - u‖ := (h2D2L a b).le_opNorm _
  have hd2 : ‖h2D2L a b (v + u)‖ ≤ ‖h2D2L a b‖ * (2 * ‖u‖ + 1) := by
    have hvu : ‖v - u‖ < 1 := by simpa [dist_eq_norm] using hv.trans_le (min_le_left _ _)
    have hv_le : ‖v + u‖ ≤ 2 * ‖u‖ + 1 := by
      calc ‖v + u‖ = ‖(v - u) + (2 : ℝ) • u‖ := by congr 1; module
        _ ≤ ‖v - u‖ + ‖(2 : ℝ) • u‖ := norm_add_le _ _
        _ ≤ 1 + 2 * ‖u‖ := by
          rw [norm_smul, Real.norm_of_nonneg zero_le_two]
          linarith
        _ = 2 * ‖u‖ + 1 := by ring
    exact ((h2D2L a b).le_opNorm (v + u)).trans
      (mul_le_mul_of_nonneg_left hv_le (norm_nonneg _))
  rw [Real.dist_eq, hdiff]
  have h0 := mul_le_mul hd1 hd2 (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hcs := P.abs_curvatureBilin_le (v - u) (v + u)
  have h1 : P.α₁ * ‖h2D2L a b (v - u)‖ * ‖h2D2L a b (v + u)‖ ≤
      (P.α₁ * ‖h2D2L a b‖ ^ 2 * (2 * ‖u‖ + 1)) * dist v u := by
    have h2 : P.α₁ * (‖h2D2L a b (v - u)‖ * ‖h2D2L a b (v + u)‖) ≤
        P.α₁ * (‖h2D2L a b‖ * dist v u * (‖h2D2L a b‖ * (2 * ‖u‖ + 1))) := by
      simpa [dist_eq_norm] using mul_le_mul_of_nonneg_left h0 P.hα₁.le
    nlinarith
  have hv_eps : dist v u < ε / K := hv.trans_le (min_le_right _ _)
  have h2 : (P.α₁ * ‖h2D2L a b‖ ^ 2 * (2 * ‖u‖ + 1)) * dist v u < K * (ε / K) := by
    have hdnn : 0 ≤ dist v u := dist_nonneg
    nlinarith
  exact (hcs.trans h1).trans_lt ((mul_div_cancel₀ ε hK.ne') ▸ h2)

/-- General clamped quadratic functional `J_ℓ(g) = ∫ α (g'')² - ∫ ℓ g` for `ℓ ∈ L²(a, b)`.
Specializes to `P.primalObj` at `ℓ = P.β` and governs the Lagrangian subproblem at
`ℓ = P.β - λ + μ`. -/
def clampedQuadratic (ℓ : L2Interval a b) (g : H2Interval a b) : ℝ :=
  P.curvatureBilin g g - ⟪ℓ, h2ValL a b g⟫

/-- Defining formula for `clampedQuadratic`. -/
theorem clampedQuadratic_def (ℓ : L2Interval a b) (g : H2Interval a b) :
    P.clampedQuadratic ℓ g = P.curvatureBilin g g - ⟪ℓ, h2ValL a b g⟫ :=
  rfl

/-- Objective functional `O(g) = ∫ α (g'')² - ∫ β g` of `(\ref{std})` / `(\ref{proposal})`. -/
def primalObj (g : H2Interval a b) : ℝ :=
  P.clampedQuadratic P.β g

/-- Defining formula for `primalObj`. -/
theorem primalObj_def (g : H2Interval a b) :
    P.primalObj g = P.curvatureBilin g g - ⟪P.β, h2ValL a b g⟫ :=
  rfl

/-- Relating `primalObj` to `clampedQuadratic P.β`. -/
theorem primalObj_eq_clampedQuadratic (g : H2Interval a b) :
    P.primalObj g = P.clampedQuadratic P.β g :=
  rfl

/-- Continuity of `P.clampedQuadratic ℓ` on `H²(a, b)`. -/
theorem continuous_clampedQuadratic (ℓ : L2Interval a b) :
    Continuous (P.clampedQuadratic ℓ) :=
  P.continuous_curvatureBilin_diag.sub (continuous_const.inner (h2ValL a b).continuous)

/-- Continuity of `P.primalObj` on `H²(a, b)`. -/
theorem continuous_primalObj : Continuous P.primalObj :=
  P.continuous_clampedQuadratic P.β

/-- Feasible set `{g ∈ H²(a, b) | g ∈ clampedSet P.hab P.bc ∧ 0 ≤ g ≤ f}` of `(\ref{std})`. -/
def feasibleSet : Set (H2Interval a b) :=
  clampedSet P.hab P.bc ∩ {g | 0 ≤ h2ValL a b g ∧ h2ValL a b g ≤ P.f}

/-- Membership characterization for `feasibleSet`. -/
@[grind =]
theorem mem_feasibleSet_iff {g : H2Interval a b} :
    g ∈ P.feasibleSet ↔ g ∈ clampedSet P.hab P.bc ∧ 0 ≤ h2ValL a b g ∧ h2ValL a b g ≤ P.f :=
  Iff.rfl

/-- Nonemptiness of `feasibleSet` (witnessed by `P.g0`). -/
theorem nonempty_feasibleSet : P.feasibleSet.Nonempty :=
  ⟨P.g0, P.g0_trace, P.g0_nonneg, P.g0_le_f⟩

/-- Norm-closedness of `feasibleSet` in `H²(a, b)`. -/
theorem isClosed_feasibleSet : IsClosed P.feasibleSet := by
  refine (isClosed_clampedSet P.hab P.bc).inter ?_
  have hIcc : {g : H2Interval a b | 0 ≤ h2ValL a b g ∧ h2ValL a b g ≤ P.f} =
      h2ValL a b ⁻¹' Icc 0 P.f := by
    ext g
    rfl
  rw [hIcc]
  exact isClosed_Icc.preimage (h2ValL a b).continuous

/-- **Lemma 1 (convexity of the feasible set, `main.tex:244`)**: `P.feasibleSet` is convex. -/
theorem convex_feasibleSet : Convex ℝ P.feasibleSet := by
  refine (convex_clampedSet P.hab P.bc).inter ?_
  intro g₁ hg₁ g₂ hg₂ s t hs ht hst
  have hlin : h2ValL a b (s • g₁ + t • g₂) = s • h2ValL a b g₁ + t • h2ValL a b g₂ := by
    rw [map_add, map_smul, map_smul]
  have h1 : 0 ≤ h2ValL a b (s • g₁ + t • g₂) := by
    rw [hlin, ← Lp.coeFn_nonneg]
    filter_upwards [Lp.coeFn_add (s • h2ValL a b g₁) (t • h2ValL a b g₂),
      Lp.coeFn_smul s (h2ValL a b g₁), Lp.coeFn_smul t (h2ValL a b g₂),
      (Lp.coeFn_nonneg _).mpr hg₁.1, (Lp.coeFn_nonneg _).mpr hg₂.1] with x ha hs1 hs2 hnn1 hnn2
    rw [ha, Pi.add_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    exact add_nonneg (mul_nonneg hs hnn1) (mul_nonneg ht hnn2)
  have h2 : h2ValL a b (s • g₁ + t • g₂) ≤ P.f := by
    rw [hlin, ← Lp.coeFn_le]
    filter_upwards [Lp.coeFn_add (s • h2ValL a b g₁) (t • h2ValL a b g₂),
      Lp.coeFn_smul s (h2ValL a b g₁), Lp.coeFn_smul t (h2ValL a b g₂),
      (Lp.coeFn_le _ _).mpr hg₁.2, (Lp.coeFn_le _ _).mpr hg₂.2] with x ha hs1 hs2 hle1 hle2
    rw [ha, Pi.add_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    calc s * h2ValL a b g₁ x + t * h2ValL a b g₂ x
        ≤ s * P.f x + t * P.f x :=
          add_le_add (mul_le_mul_of_nonneg_left hle1 hs) (mul_le_mul_of_nonneg_left hle2 ht)
      _ = P.f x := by linear_combination P.f x * hst
  exact ⟨h1, h2⟩

/-- Exact convex-combination identity for `clampedQuadratic`. -/
theorem clampedQuadratic_convex_comb (ℓ : L2Interval a b) (g₁ g₂ : H2Interval a b) (t : ℝ) :
    t * P.clampedQuadratic ℓ g₁ + (1 - t) * P.clampedQuadratic ℓ g₂ -
        P.clampedQuadratic ℓ (t • g₁ + (1 - t) • g₂) =
      t * (1 - t) * P.curvatureBilin (g₁ - g₂) (g₁ - g₂) := by
  simp only [clampedQuadratic_def]
  have hlin : ⟪ℓ, h2ValL a b (t • g₁ + (1 - t) • g₂)⟫ =
      t * ⟪ℓ, h2ValL a b g₁⟫ + (1 - t) * ⟪ℓ, h2ValL a b g₂⟫ := by
    rw [map_add, map_smul, map_smul, inner_add_right, real_inner_smul_right,
      real_inner_smul_right]
  have hcomb : P.curvatureBilin (t • g₁ + (1 - t) • g₂) (t • g₁ + (1 - t) • g₂) =
      t ^ 2 * P.curvatureBilin g₁ g₁ + 2 * t * (1 - t) * P.curvatureBilin g₁ g₂ +
        (1 - t) ^ 2 * P.curvatureBilin g₂ g₂ := by
    simp only [P.curvatureBilin_add_left, P.curvatureBilin_add_right,
      P.curvatureBilin_smul_left, P.curvatureBilin_smul_right, P.curvatureBilin_symm g₂ g₁]
    ring
  have hsub : P.curvatureBilin (g₁ - g₂) (g₁ - g₂) =
      P.curvatureBilin g₁ g₁ - 2 * P.curvatureBilin g₁ g₂ + P.curvatureBilin g₂ g₂ := by
    simp only [P.curvatureBilin_sub_left, P.curvatureBilin_sub_right,
      P.curvatureBilin_symm g₂ g₁]
    ring
  rw [hlin, hcomb, hsub]
  ring

/-- Exact convex-combination identity (`ex_supplement.tex:104-106`) for `primalObj`. -/
theorem primalObj_convex_comb (g₁ g₂ : H2Interval a b) (t : ℝ) :
    t * P.primalObj g₁ + (1 - t) * P.primalObj g₂ - P.primalObj (t • g₁ + (1 - t) • g₂) =
      t * (1 - t) * P.curvatureBilin (g₁ - g₂) (g₁ - g₂) :=
  P.clampedQuadratic_convex_comb P.β g₁ g₂ t

/-- Global convexity of `P.clampedQuadratic ℓ` on `H²(a, b)`. -/
theorem convexOn_clampedQuadratic (ℓ : L2Interval a b) :
    ConvexOn ℝ univ (P.clampedQuadratic ℓ) := by
  refine ⟨convex_univ, fun g₁ _ g₂ _ s t hs ht hst ↦ ?_⟩
  have ht_eq : t = 1 - s := by linarith
  subst ht_eq
  have hid := P.clampedQuadratic_convex_comb ℓ g₁ g₂ s
  have hrhs : 0 ≤ s * (1 - s) * P.curvatureBilin (g₁ - g₂) (g₁ - g₂) :=
    mul_nonneg (mul_nonneg hs ht) (P.curvatureBilin_nonneg _)
  simp only [smul_eq_mul]
  linarith

/-- **Lemma 1 (convexity of objective, `main.tex:244`)**: `P.primalObj` is globally convex. -/
theorem convexOn_primalObj : ConvexOn ℝ univ P.primalObj :=
  P.convexOn_clampedQuadratic P.β

end ProblemDefs

end VariationalBaseline

end Papers.arxiv_2601_01343
