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

public import Papers.arxiv_2610_24745.Defs

import PaperLib.Geometry.Riemannian.CutDomain
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.Hessian.ChainRule

/-!
# Distance Cutoff Function and Second-Order Support Estimates

Upper-support gradient bounds, radial distance cutoffs, and second-order elliptic operator estimates
on geodesic balls for `arXiv:2610.24745v2` (*Interior gradient estimates for mean curvature
equations on Riemannian manifolds*, by Weiyang Li and Fanheng Xu), formalized under standard Lean
axioms on canonical `Mathlib`, `TauCeti`, and `PaperLib` Riemannian carriers.

## Main declarations and source correspondence (`arXiv:2610.24745v2`)

All declarations live in `Papers.«arxiv-2610.24745»`:
- `\label{rem1}`: `norm_mgradient_upperSupport_le_one`, `inner_mgradient_upperSupport_sq_le`,
  `sub_inner_mgradient_upperSupport_sq_nonneg`, `sub_inner_mgradient_upperSupport_sq_le`.
- `\label{s25}`: `radialEta`, `distanceCutoff`, `supportedRadialEta`, `supportedDistanceCutoff`,
  `cutoffOpConst`, `cutoffGradConst`, `continuous_distanceCutoff`, `distanceCutoff_self`,
  `distanceCutoff_pos_of_mem_ball`, `distanceCutoff_eq_zero_of_le_dist`.
- `\label{lem:cutoff}`, `\eqref{eq:cutoff-L}`, `\eqref{eq:cutoff-grad}`,
  `\eqref{eq:supported-cutoff-L}`, `\eqref{eq:supported-cutoff-gradient}`:
  `contMDiffAt_distanceCutoff_of_notMem_cutLocus`, `contMDiffAt_distanceCutoff_self`,
  `contMDiffOn_distanceCutoff_ball_sdiff_cutLocus`, `mgradient_distanceCutoff_self`,
  `hessian_distanceCutoff_self`, `principalOp_log_distanceCutoff_ge_of_notMem_cutLocus`,
  `norm_mgradient_distanceCutoff_sq_div_le_of_notMem_cutLocus`,
  `principalOp_log_distanceCutoff_ge_self`, `norm_mgradient_distanceCutoff_sq_div_le_self`,
  `exists_supportedDistanceCutoff_of_mem_cutLocus`, `exists_localSmoothCutoff_of_mem_ball`.

## Formalization notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2610_24745

open Bundle CovariantDerivative Filter Function Manifold Metric Set TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace Topology

/-! ### 1. Upper-support gradient bound (`\label{rem1}`) -/

section UpperSupportAlgebraic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Upper bound `‖X‖² - ⟪∇rSupp(q), X⟫² ≤ ‖X‖²` of `g - drSupp ⊗ drSupp`. -/
theorem sub_inner_mgradient_upperSupport_sq_le (rSupp : M → ℝ) (q : M) (X : TangentSpace I q) :
    ‖X‖ ^ 2 - inner ℝ (mgradient I rSupp q) X ^ 2 ≤ ‖X‖ ^ 2 :=
  sub_le_self _ (sq_nonneg _)

end UpperSupportAlgebraic

section UpperSupportGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private lemma notMem_cutLocus_self (p : M) : p ∉ cutLocus I M p :=
  fun hp ↦ hp ⟨0, zero_mem_cutDomain p, riemannianExp_zero p⟩

private lemma hasDerivAt_comp_riemannianExp_smul_zero {q : M} {rSupp : M → ℝ}
    (hr : MDifferentiableAt I 𝓘(ℝ) rSupp q) (X : TangentSpace I q) :
    HasDerivAt (fun t : ℝ ↦ rSupp (riemannianExp I M q (t • X)))
      (inner ℝ (mgradient I rSupp q) X) 0 := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let γ : ℝ → M := fun t ↦ riemannianExp I M q (t • X)
  have hγ0 : γ 0 = q := by simp [γ, riemannianExp_zero]
  have hγ_md : MDifferentiableAt 𝓘(ℝ) I γ 0 :=
    (contMDiffAt_riemannianExp_smul_zero q X).mdifferentiableAt (by simp)
  have haux : ∀ (y : M) (hy : γ 0 = y) (hr' : MDifferentiableAt I 𝓘(ℝ) rSupp y),
      HasDerivAt (rSupp ∘ γ) (inner ℝ (mgradient I rSupp y) (hy ▸ curveVelocity I γ 0)) 0 := by
    intro y hy hr'; subst hy; rw [inner_mgradient]
    exact hasDerivAt_comp_curve hr' (hasMFDerivAt_curveVelocity hγ_md)
  have hd := haux q hγ0 hr
  have hvel : (hγ0 ▸ curveVelocity I γ 0 : TangentSpace I q) = X := by
    have hv := curveVelocity_riemannianExp_smul_zero (I := I) q X
    change curveVelocity I γ 0 = X at hv
    exact eq_of_heq ((eqRec_heq hγ0 (curveVelocity I γ 0)).trans (heq_of_eq hv))
  rwa [hvel] at hd

variable [IsRiemannianManifold I M]

private lemma neg_norm_le_inner_mgradient_upperSupport {p q : M} {U : Set M} (hU : IsOpen U)
    (hq : q ∈ U) {rSupp : M → ℝ} (hr : MDifferentiableAt I 𝓘(ℝ) rSupp q)
    (hge : ∀ x ∈ U, dist p x ≤ rSupp x) (heq : rSupp q = dist p q) (X : TangentSpace I q) :
    -‖X‖ ≤ inner ℝ (mgradient I rSupp q) X := by
  let γ : ℝ → M := fun t ↦ riemannianExp I M q (t • X)
  have hγ0 : γ 0 = q := by simp [γ, riemannianExp_zero]
  have hcont : ContinuousAt γ 0 :=
    ((contMDiffAt_riemannianExp_smul_zero (I := I) q X).mdifferentiableAt (by simp)).continuousAt
  have hslope : Tendsto (slope (rSupp ∘ γ) 0) (𝓝[>] (0 : ℝ))
      (𝓝 (inner ℝ (mgradient I rSupp q) X)) :=
    (hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_comp_riemannianExp_smul_zero hr X)).mono_left
      (nhdsWithin_mono 0 fun _ (ht : (0 : ℝ) < _) ↦ ht.ne')
  refine ge_of_tendsto hslope ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (hcont.eventually (hU.mem_nhds (hγ0 ▸ hq)))] with t (ht : 0 < t) htU
  rw [slope_def_field, Function.comp_apply, Function.comp_apply, sub_zero, hγ0, heq, le_div_iff₀ ht]
  have h3 : dist q (γ t) ≤ t * ‖X‖ :=
    (dist_riemannianExp_le q (t • X)).trans_eq (by rw [norm_smul, Real.norm_of_nonneg ht.le])
  linarith [hge (γ t) htU, dist_triangle p (γ t) q, dist_comm (γ t) q]

/-- If a differentiable function `rSupp` on an open neighborhood `U` of `q` bounds `dist p` from
above on `U` and touches `dist p` at `q`, then `‖∇rSupp(q)‖ ≤ 1`. -/
theorem norm_mgradient_upperSupport_le_one {p q : M} {U : Set M} (hU : IsOpen U) (hq : q ∈ U)
    {rSupp : M → ℝ} (hr : MDifferentiableAt I 𝓘(ℝ) rSupp q)
    (hge : ∀ x ∈ U, dist p x ≤ rSupp x) (heq : rSupp q = dist p q) :
    ‖mgradient I rSupp q‖ ≤ 1 := by
  have h := neg_norm_le_inner_mgradient_upperSupport hU hq hr hge heq (-mgradient I rSupp q)
  rw [norm_neg, inner_neg_right, real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (mgradient I rSupp q)]

/-- Upper-support directional derivative bound `⟪∇rSupp(q), X⟫² ≤ ‖X‖²`. -/
theorem inner_mgradient_upperSupport_sq_le {p q : M} {U : Set M} (hU : IsOpen U) (hq : q ∈ U)
    {rSupp : M → ℝ} (hr : MDifferentiableAt I 𝓘(ℝ) rSupp q)
    (hge : ∀ x ∈ U, dist p x ≤ rSupp x) (heq : rSupp q = dist p q) (X : TangentSpace I q) :
    inner ℝ (mgradient I rSupp q) X ^ 2 ≤ ‖X‖ ^ 2 := by
  have habs : |inner ℝ (mgradient I rSupp q) X| ≤ ‖X‖ := (abs_real_inner_le_norm _ _).trans
    (mul_le_of_le_one_left (norm_nonneg X) (norm_mgradient_upperSupport_le_one hU hq hr hge heq))
  exact sq_le_sq.mpr (by rwa [abs_norm])

/-- Nonnegativity `0 ≤ ‖X‖² - ⟪∇rSupp(q), X⟫²` of `g - drSupp ⊗ drSupp` at an upper-support
touching point `q`. -/
theorem sub_inner_mgradient_upperSupport_sq_nonneg {p q : M} {U : Set M} (hU : IsOpen U)
    (hq : q ∈ U) {rSupp : M → ℝ} (hr : MDifferentiableAt I 𝓘(ℝ) rSupp q)
    (hge : ∀ x ∈ U, dist p x ≤ rSupp x) (heq : rSupp q = dist p q) (X : TangentSpace I q) :
    0 ≤ ‖X‖ ^ 2 - inner ℝ (mgradient I rSupp q) X ^ 2 :=
  sub_nonneg.mpr (inner_mgradient_upperSupport_sq_le hU hq hr hge heq X)

end UpperSupportGradient

/-! ### 2. Radial distance cutoff and explicit constants (`\label{s25}`) -/

section DistanceCutoffDefs

/-- Radial quadratic profile `η(x) = 1 - d(p, x)² / R₀²` on a pseudo-metric space. -/
def radialEta {M : Type*} [PseudoMetricSpace M] (p : M) (R₀ : ℝ) (x : M) : ℝ :=
  1 - dist p x ^ 2 / R₀ ^ 2
theorem radialEta_def {M : Type*} [PseudoMetricSpace M] (p : M) (R₀ : ℝ) :
    radialEta p R₀ = fun x ↦ 1 - dist p x ^ 2 / R₀ ^ 2 := by rfl
@[simp, grind =] theorem radialEta_apply {M : Type*} [PseudoMetricSpace M] (p : M) (R₀ : ℝ)
    (x : M) : radialEta p R₀ x = 1 - dist p x ^ 2 / R₀ ^ 2 := by rfl

/-- Truncated power distance cutoff `φ(x) = max(0, 1 - d(p, x)² / R₀²)^α`. -/
def distanceCutoff {M : Type*} [PseudoMetricSpace M] (p : M) (R₀ α : ℝ) (x : M) : ℝ :=
  max 0 (radialEta p R₀ x) ^ α
theorem distanceCutoff_def {M : Type*} [PseudoMetricSpace M] (p : M) (R₀ α : ℝ) :
    distanceCutoff p R₀ α = fun x ↦ max 0 (radialEta p R₀ x) ^ α := by rfl
@[simp, grind =] theorem distanceCutoff_apply {M : Type*} [PseudoMetricSpace M] (p : M) (R₀ α : ℝ)
    (x : M) : distanceCutoff p R₀ α x = max 0 (radialEta p R₀ x) ^ α := by rfl

/-- Radial profile `η_{q,ε}(x) = 1 - rSupp(x)² / R₀²` for an upper-support function `rSupp`. -/
def supportedRadialEta {M : Type*} (R₀ : ℝ) (rSupp : M → ℝ) (x : M) : ℝ := 1 - rSupp x ^ 2 / R₀ ^ 2
theorem supportedRadialEta_def {M : Type*} (R₀ : ℝ) (rSupp : M → ℝ) :
    supportedRadialEta R₀ rSupp = fun x ↦ 1 - rSupp x ^ 2 / R₀ ^ 2 := by rfl
@[simp, grind =] theorem supportedRadialEta_apply {M : Type*} (R₀ : ℝ) (rSupp : M → ℝ) (x : M) :
    supportedRadialEta R₀ rSupp x = 1 - rSupp x ^ 2 / R₀ ^ 2 := by rfl

/-- Smooth lower-support distance cutoff `φ_{q,ε}(x) = (1 - rSupp(x)² / R₀²)^α`. -/
def supportedDistanceCutoff {M : Type*} (R₀ α : ℝ) (rSupp : M → ℝ) (x : M) : ℝ :=
  supportedRadialEta R₀ rSupp x ^ α
theorem supportedDistanceCutoff_def {M : Type*} (R₀ α : ℝ) (rSupp : M → ℝ) :
    supportedDistanceCutoff R₀ α rSupp = fun x ↦ supportedRadialEta R₀ rSupp x ^ α := by rfl
@[simp, grind =] theorem supportedDistanceCutoff_apply {M : Type*} (R₀ α : ℝ) (rSupp : M → ℝ)
    (x : M) : supportedDistanceCutoff R₀ α rSupp x = supportedRadialEta R₀ rSupp x ^ α := by rfl

/-- Explicit constant `C_{n,α} = 6 α (n + 1)` in the logarithmic `principalOp` cutoff estimate. -/
def cutoffOpConst (n : ℕ) (α : ℝ) : ℝ := 6 * α * ((n : ℝ) + 1)
theorem cutoffOpConst_def : cutoffOpConst = fun (n : ℕ) (α : ℝ) ↦ 6 * α * ((n : ℝ) + 1) := by rfl
@[simp, grind =] theorem cutoffOpConst_apply (n : ℕ) (α : ℝ) :
    cutoffOpConst n α = 6 * α * ((n : ℝ) + 1) := by rfl

/-- Strict positivity `0 < C_{n,α}` for `0 < α`. -/
theorem cutoffOpConst_pos (n : ℕ) {α : ℝ} (hα : 0 < α) : 0 < cutoffOpConst n α := by
  rw [cutoffOpConst_apply]; positivity

/-- Nonnegativity `0 ≤ C_{n,α}` for `0 ≤ α`. -/
theorem cutoffOpConst_nonneg (n : ℕ) {α : ℝ} (hα : 0 ≤ α) : 0 ≤ cutoffOpConst n α := by
  rw [cutoffOpConst_apply]; positivity

/-- Explicit constant `C_α = 4 α²` in the logarithmic gradient cutoff estimate. -/
def cutoffGradConst (α : ℝ) : ℝ := 4 * α ^ 2
theorem cutoffGradConst_def : cutoffGradConst = fun α : ℝ ↦ 4 * α ^ 2 := by rfl
@[simp, grind =] theorem cutoffGradConst_apply (α : ℝ) : cutoffGradConst α = 4 * α ^ 2 := by rfl

/-- Strict positivity `0 < C_α` for `0 < α`. -/
theorem cutoffGradConst_pos {α : ℝ} (hα : 0 < α) : 0 < cutoffGradConst α := by
  rw [cutoffGradConst_apply]; positivity

/-- Nonnegativity `0 ≤ C_α` for every real exponent `α`. -/
theorem cutoffGradConst_nonneg (α : ℝ) : 0 ≤ cutoffGradConst α := by
  rw [cutoffGradConst_apply]; positivity

variable {M : Type*} [PseudoMetricSpace M]

/-- At the center `p`, `radialEta p R₀ p = 1`. -/
theorem radialEta_self (p : M) (R₀ : ℝ) : radialEta p R₀ p = 1 := by simp

/-- Continuity of `radialEta p R₀` on any pseudo-metric space. -/
theorem continuous_radialEta (p : M) (R₀ : ℝ) : Continuous (radialEta p R₀) := by
  rw [radialEta_def]
  exact continuous_const.sub (((continuous_const.dist continuous_id).pow 2).div_const _)

/-- Continuity of `distanceCutoff p R₀ α` on `M` for `0 ≤ α`. -/
theorem continuous_distanceCutoff (p : M) (R₀ : ℝ) {α : ℝ} (hα : 0 ≤ α) :
    Continuous (distanceCutoff p R₀ α) := by
  rw [distanceCutoff_def]
  exact (Real.continuous_rpow_const hα).comp (continuous_const.max (continuous_radialEta p R₀))

/-- At the center `p`, `distanceCutoff p R₀ α p = 1`. -/
theorem distanceCutoff_self (p : M) (R₀ α : ℝ) : distanceCutoff p R₀ α p = 1 := by simp

/-- Nonnegativity `0 ≤ distanceCutoff p R₀ α x`. -/
theorem distanceCutoff_nonneg (p : M) (R₀ α : ℝ) (x : M) : 0 ≤ distanceCutoff p R₀ α x :=
  Real.rpow_nonneg (le_max_left 0 _) α

/-- Strict positivity `0 < η(x)` for `x ∈ B_{R₀}(p)`. -/
theorem radialEta_pos_of_mem_ball {p x : M} {R₀ : ℝ} (hx : x ∈ Metric.ball p R₀) :
    0 < radialEta p R₀ x := by
  have hd : dist p x < R₀ := by rw [dist_comm]; exact Metric.mem_ball.mp hx
  have hR₀ : 0 < R₀ := lt_of_le_of_lt dist_nonneg hd
  rw [radialEta_apply, sub_pos, div_lt_one (sq_pos_of_pos hR₀)]
  exact sq_lt_sq.mpr (by rwa [abs_of_nonneg dist_nonneg, abs_of_pos hR₀])

/-- Global upper bound `η(x) ≤ 1`. -/
theorem radialEta_le_one (p : M) (R₀ : ℝ) (x : M) : radialEta p R₀ x ≤ 1 := by
  rw [radialEta_apply]; exact sub_le_self 1 (div_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Inside `B_{R₀}(p)`, `distanceCutoff p R₀ α x = radialEta p R₀ x ^ α`. -/
theorem distanceCutoff_eq_rpow_of_mem_ball {p x : M} {R₀ : ℝ} (α : ℝ)
    (hx : x ∈ Metric.ball p R₀) : distanceCutoff p R₀ α x = radialEta p R₀ x ^ α := by
  rw [distanceCutoff_apply, max_eq_right (radialEta_pos_of_mem_ball hx).le]

/-- Strict positivity `0 < φ(x)` for `x ∈ B_{R₀}(p)`. -/
theorem distanceCutoff_pos_of_mem_ball {p x : M} {R₀ : ℝ} (α : ℝ) (hx : x ∈ Metric.ball p R₀) :
    0 < distanceCutoff p R₀ α x := by
  rw [distanceCutoff_eq_rpow_of_mem_ball α hx]
  exact Real.rpow_pos_of_pos (radialEta_pos_of_mem_ball hx) α

/-- Global upper bound `φ(x) ≤ 1` for `0 ≤ α`. -/
theorem distanceCutoff_le_one (p : M) (R₀ : ℝ) {α : ℝ} (hα : 0 ≤ α) (x : M) :
    distanceCutoff p R₀ α x ≤ 1 := by
  rw [distanceCutoff_apply]
  exact Real.rpow_le_one (le_max_left 0 _) (max_le zero_le_one (radialEta_le_one p R₀ x)) hα

/-- Vanishing of `distanceCutoff` outside `B_{R₀}(p)` when `0 < R₀`, `0 < α`, and `R₀ ≤ d(p, x)`. -/
theorem distanceCutoff_eq_zero_of_le_dist {p x : M} {R₀ α : ℝ} (hR₀ : 0 < R₀) (hα : 0 < α)
    (hd : R₀ ≤ dist p x) : distanceCutoff p R₀ α x = 0 := by
  have hη : radialEta p R₀ x ≤ 0 := by
    rw [radialEta_apply, sub_nonpos, one_le_div (sq_pos_of_pos hR₀)]
    exact pow_le_pow_left₀ hR₀.le hd 2
  rw [distanceCutoff_apply, max_eq_left hη, Real.zero_rpow hα.ne']

/-- Vanishing of `distanceCutoff` on `∂B_{R₀}(p)` for `0 < R₀` and `0 < α`. -/
theorem distanceCutoff_eq_zero_of_mem_sphere {p x : M} {R₀ α : ℝ} (hR₀ : 0 < R₀) (hα : 0 < α)
    (hx : x ∈ Metric.sphere p R₀) : distanceCutoff p R₀ α x = 0 :=
  distanceCutoff_eq_zero_of_le_dist hR₀ hα (by rw [dist_comm]; exact (Metric.mem_sphere.mp hx).ge)

/-- Algebraic power identity `φ(x)^{-2/α} = (η(x)²)⁻¹` for `x ∈ B_{R₀}(p)` and `α ≠ 0`. -/
theorem distanceCutoff_rpow_neg_two_div {p x : M} {R₀ α : ℝ} (hα : α ≠ 0)
    (hx : x ∈ Metric.ball p R₀) :
    distanceCutoff p R₀ α x ^ (-(2 / α)) = (radialEta p R₀ x ^ 2)⁻¹ := by
  have hη : 0 < radialEta p R₀ x := radialEta_pos_of_mem_ball hx
  rw [distanceCutoff_eq_rpow_of_mem_ball α hx, ← Real.rpow_mul hη.le,
    show α * -(2 / α) = -(2 : ℝ) by field_simp [hα], Real.rpow_neg hη.le, Real.rpow_two]

end DistanceCutoffDefs

/-! ### 3. Operator contraction and radial-profile calculus helpers -/

private lemma hasDerivAt_one_sub_sq_div (R₀ s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2 / R₀ ^ 2) (-(2 * s / R₀ ^ 2)) s :=
  (((hasDerivAt_pow 2 s).div_const (R₀ ^ 2)).const_sub 1).congr_deriv (by ring)

private lemma hasDerivAt_one_sub_div (R₀ s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 1 - t / R₀ ^ 2) (-(1 / R₀ ^ 2)) s :=
  (((hasDerivAt_id s).div_const (R₀ ^ 2)).const_sub 1).congr_deriv (by ring)

private lemma supportedDistanceCutoff_rpow_neg_two_div {M : Type*} {R₀ α : ℝ} (hα : α ≠ 0)
    {rfn : M → ℝ} {q : M} (hη : 0 < supportedRadialEta R₀ rfn q) :
    supportedDistanceCutoff R₀ α rfn q ^ (-(2 / α)) = (supportedRadialEta R₀ rfn q ^ 2)⁻¹ := by
  rw [supportedDistanceCutoff_apply, ← Real.rpow_mul hη.le,
    show α * -(2 / α) = -(2 : ℝ) by field_simp [hα], Real.rpow_neg hη.le, Real.rpow_two]

section RadialProfileCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private lemma contMDiffAt_supportedRadialEta {k : ℕ∞ω} {R₀ : ℝ} {rfn : M → ℝ} {q : M}
    (hr : ContMDiffAt I 𝓘(ℝ) k rfn q) : ContMDiffAt I 𝓘(ℝ) k (supportedRadialEta R₀ rfn) q := by
  rw [supportedRadialEta_def]; exact contMDiffAt_const.sub ((hr.pow 2).div_const (R₀ ^ 2))

private lemma contMDiffAt_supportedDistanceCutoff {k : WithTop ℕ∞} {R₀ : ℝ} (α : ℝ)
    {rfn : M → ℝ} {q : M} (hr : ContMDiffAt I 𝓘(ℝ) (k : ℕ∞ω) rfn q)
    (hη : supportedRadialEta R₀ rfn q ≠ 0) :
    ContMDiffAt I 𝓘(ℝ) (k : ℕ∞ω) (supportedDistanceCutoff R₀ α rfn) q := by
  change ContMDiffAt I 𝓘(ℝ) (k : ℕ∞ω) ((fun s : ℝ ↦ s ^ α) ∘ supportedRadialEta R₀ rfn) q
  exact (Real.contDiffAt_rpow_const_of_ne (p := α) (n := k) hη).comp_contMDiffAt
    (contMDiffAt_supportedRadialEta hr)

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

private lemma mgradient_congr_nhds {f₁ f₂ : M → ℝ} {q : M} (heq : f₁ =ᶠ[𝓝 q] f₂) :
    mgradient I f₁ q = mgradient I f₂ q :=
  ext_inner_right ℝ fun X ↦ by rw [inner_mgradient, inner_mgradient, heq.mvfderiv_eq]

private lemma norm_mgradient_supportedRadialEta_sq_le {R₀ : ℝ} (hR₀ : 0 < R₀) {rfn : M → ℝ}
    {q : M} (hr : MDifferentiableAt I 𝓘(ℝ) rfn q) (hr_nonneg : 0 ≤ rfn q) (hr_le : rfn q ≤ R₀)
    (hgrad : ‖mgradient I rfn q‖ ≤ 1) :
    ‖mgradient I (supportedRadialEta R₀ rfn) q‖ ^ 2 ≤ 4 / R₀ ^ 2 := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hgrad_η : mgradient I (supportedRadialEta R₀ rfn) q =
      (-(2 * rfn q / R₀ ^ 2)) • mgradient I rfn q := by
    change mgradient I ((fun t : ℝ ↦ 1 - t ^ 2 / R₀ ^ 2) ∘ rfn) q = _
    exact mgradient_comp_hasDerivAt (hasDerivAt_one_sub_sq_div R₀ (rfn q)) hr
  have hg_sq : ‖mgradient I rfn q‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (mgradient I rfn q)]
  have hr_sq : rfn q ^ 2 ≤ R₀ ^ 2 := pow_le_pow_left₀ hr_nonneg hr_le 2
  rw [hgrad_η, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, neg_sq]
  calc
    (2 * rfn q / R₀ ^ 2) ^ 2 * ‖mgradient I rfn q‖ ^ 2 ≤ (2 * rfn q / R₀ ^ 2) ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left hg_sq (sq_nonneg _)
    _ = 4 * rfn q ^ 2 / R₀ ^ 4 := by ring
    _ ≤ 4 * R₀ ^ 2 / R₀ ^ 4 := by gcongr
    _ = 4 / R₀ ^ 2 := by field_simp [hR₀.ne']

private lemma norm_mgradient_supportedDistanceCutoff_sq_div_le {R₀ α μ : ℝ} (hR₀ : 0 < R₀)
    (hα : α ≠ 0) (hμ : 0 ≤ μ) {rfn : M → ℝ} {q : M} (hr : MDifferentiableAt I 𝓘(ℝ) rfn q)
    (hr_nonneg : 0 ≤ rfn q) (hr_lt : rfn q < R₀) (hgrad : ‖mgradient I rfn q‖ ≤ 1) :
    ‖mgradient I (supportedDistanceCutoff R₀ α rfn) q‖ ^ 2 /
        supportedDistanceCutoff R₀ α rfn q ^ 2 ≤
      cutoffGradConst α * cutoffScale R₀ μ *
        supportedDistanceCutoff R₀ α rfn q ^ (-(2 / α)) := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  set η := supportedRadialEta R₀ rfn; set φ := supportedDistanceCutoff R₀ α rfn
  have hη_pos : 0 < η q := by
    dsimp only [η]; rw [supportedRadialEta_apply, sub_pos, div_lt_one (sq_pos_of_pos hR₀)]
    exact sq_lt_sq.mpr (by rwa [abs_of_nonneg hr_nonneg, abs_of_pos hR₀])
  have hη_md : MDifferentiableAt I 𝓘(ℝ) η q := by
    change MDifferentiableAt I 𝓘(ℝ) ((fun t : ℝ ↦ 1 - t ^ 2 / R₀ ^ 2) ∘ rfn) q
    exact (hasDerivAt_one_sub_sq_div R₀ (rfn q)).differentiableAt.mdifferentiableAt.comp q hr
  have hφ_grad : mgradient I φ q = (α * η q ^ (α - 1)) • mgradient I η q := by
    change mgradient I ((fun s : ℝ ↦ s ^ α) ∘ η) q = _
    exact mgradient_comp_hasDerivAt (Real.hasDerivAt_rpow_const (Or.inl hη_pos.ne')) hη_md
  have hpow_div : (α * η q ^ (α - 1)) ^ 2 / φ q ^ 2 = α ^ 2 / η q ^ 2 := by
    rw [show φ q = η q ^ (α - 1) * η q by
      rw [show φ q = η q ^ ((α - 1) + 1) by
        dsimp only [φ]; rw [supportedDistanceCutoff_apply]; congr 1; ring,
        Real.rpow_add hη_pos, Real.rpow_one]]
    field_simp [(Real.rpow_pos_of_pos hη_pos (α - 1)).ne', hη_pos.ne']
  have hη_grad := norm_mgradient_supportedRadialEta_sq_le hR₀ hr hr_nonneg hr_lt.le hgrad
  have hK_ge : 1 / R₀ ^ 2 ≤ cutoffScale R₀ μ := by
    rw [cutoffScale_def]; exact div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg R₀)
  rw [hφ_grad, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_div_right_comm, hpow_div,
    supportedDistanceCutoff_rpow_neg_two_div hα hη_pos, cutoffGradConst_apply]
  refine (mul_le_mul_of_nonneg_left hη_grad (div_nonneg (sq_nonneg α) (sq_nonneg (η q)))).trans ?_
  rw [show α ^ 2 / η q ^ 2 * (4 / R₀ ^ 2) = 4 * α ^ 2 * (1 / R₀ ^ 2) * (η q ^ 2)⁻¹ by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK_ge (by positivity))
    (inv_nonneg.mpr (sq_nonneg (η q)))

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private lemma hessian_congr_nhds {f₁ f₂ : M → ℝ} {q : M} (hf₁ : ContMDiffAt I 𝓘(ℝ) 2 f₁ q)
    (heq : f₁ =ᶠ[𝓝 q] f₂) (X Y : TangentSpace I q) :
    hessian I f₁ q X Y = hessian I f₂ q X Y := by
  let _ : IsManifold I ((1 : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have hf₂ : ContMDiffAt I 𝓘(ℝ) 2 f₂ q := hf₁.congr_of_eventuallyEq heq.symm
  have hg₁ : MDiffAt (T% (mgradient I f₁)) q :=
    (contMDiffAt_mgradient (n := 1) (by simpa only [one_add_one_eq_two] using hf₁))
      |>.mdifferentiableAt one_ne_zero
  have hg₂ : MDiffAt (T% (mgradient I f₂)) q :=
    (contMDiffAt_mgradient (n := 1) (by simpa only [one_add_one_eq_two] using hf₂))
      |>.mdifferentiableAt one_ne_zero
  rw [hessian_def, hessian_def,
    (leviCivitaConnection I M).isCovariantDerivativeOnUniv.congr_of_eventuallyEq hg₁ hg₂
      Filter.univ_mem (heq.eventuallyEq_nhds.mono fun _ hy ↦ mgradient_congr_nhds hy)]

private lemma principalOp_le_of_hessian_le (u v : M → ℝ) {q : M} {C_H : ℝ} (hC : 0 ≤ C_H)
    (hhess : ∀ X : TangentSpace I q, hessian I v q X X ≤ C_H * ‖X‖ ^ 2) :
    principalOp I u v q ≤ (Module.finrank ℝ E : ℝ) * C_H := by
  classical
  by_cases hg : mgradient I u q = 0
  · let b := stdOrthonormalBasis ℝ (TangentSpace I q)
    rw [principalOp_def, hg, hessian_zero_left, zero_div, sub_zero,
      laplaceBeltrami_eq_sum_hessian I v q b]
    refine (Finset.sum_le_sum fun i _ ↦ hhess (b i)).trans_eq ?_
    simp_rw [b.norm_eq_one, one_pow, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Fintype.card_fin]
    exact congrArg (· * C_H) (by exact_mod_cast TauCeti.finrank_tangentSpace (I := I) q)
  · have hgn : 0 < ‖mgradient I u q‖ := norm_pos_iff.mpr hg
    let e : TangentSpace I q := ‖mgradient I u q‖⁻¹ • mgradient I u q
    have he : ‖e‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hgn, inv_mul_cancel₀ hgn.ne']
    have horth : Orthonormal ℝ ((↑) : ({e} : Set (TangentSpace I q)) → TangentSpace I q) :=
      ⟨fun z ↦ by rwa [Set.mem_singleton_iff.mp z.2], fun z₁ z₂ hne ↦
        absurd (Subtype.ext ((Set.mem_singleton_iff.mp z₁.2).trans
          (Set.mem_singleton_iff.mp z₂.2).symm)) hne⟩
    obtain ⟨s, b, hes, hb⟩ := horth.exists_orthonormalBasis_extension
    let i₀ : s := ⟨e, hes (Set.mem_singleton e)⟩
    have horth_g : ∀ k : s, k ≠ i₀ → inner ℝ (mgradient I u q) (b k) = 0 := fun k hk ↦ by
      have hge : mgradient I u q = ‖mgradient I u q‖ • b i₀ := by
        rw [congrFun hb i₀]; exact (smul_inv_smul₀ hgn.ne' _).symm
      rw [hge, real_inner_smul_left, b.orthonormal.2 hk.symm, mul_zero]
    have hdiag : ∀ i : s, ∑ j : s, principalForm I u q (b i) (b j) * hessian I v q (b i) (b j) =
        principalForm I u q (b i) (b i) * hessian I v q (b i) (b i) := fun i ↦ by
      refine Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun hi ↦ absurd (Finset.mem_univ i) hi)
      have hprod : inner ℝ (mgradient I u q) (b i) * inner ℝ (mgradient I u q) (b j) = 0 := by
        by_cases hi₀ : i = i₀
        · rw [horth_g j (hi₀ ▸ hji), mul_zero]
        · rw [horth_g i hi₀, zero_mul]
      rw [principalForm_def, b.orthonormal.2 hji.symm, hprod, zero_div, sub_zero, zero_mul]
    rw [principalOp_eq_sum_orthonormalBasis u v q b]; simp_rw [hdiag]
    refine (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      ((hhess (b i)).trans_eq (by rw [b.norm_eq_one, one_pow, mul_one]))
      (principalForm_self_nonneg u q (b i))).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (sum_principalForm_orthonormalBasis_le u q b) hC

private lemma supportedDistanceCutoff_log_ge_of_hessian_le (u : M → ℝ) {R₀ α μ δ : ℝ}
    (hR₀ : 0 < R₀) (hα : 0 < α) (hμ : 0 ≤ μ) (hδ : 0 ≤ δ) {rfn : M → ℝ} {q : M}
    (hr_c2 : ContMDiffAt I 𝓘(ℝ) 2 rfn q) (hr_pos : 0 < rfn q) (hr_lt : rfn q < R₀)
    (hgrad : ‖mgradient I rfn q‖ ≤ 1)
    (hhess : ∀ X : TangentSpace I q,
      hessian I rfn q X X ≤ (comparisonCot μ (rfn q) + 2 * δ) * ‖X‖ ^ 2) :
    -cutoffOpConst (Module.finrank ℝ E) α * (cutoffScale R₀ μ + δ * (1 + R₀) / R₀ ^ 2) *
        supportedDistanceCutoff R₀ α rfn q ^ (-(2 / α)) ≤
      principalOp I u (supportedDistanceCutoff R₀ α rfn) q /
          supportedDistanceCutoff R₀ α rfn q -
        principalForm I u q (mgradient I (supportedDistanceCutoff R₀ α rfn) q)
          (mgradient I (supportedDistanceCutoff R₀ α rfn) q) /
          supportedDistanceCutoff R₀ α rfn q ^ 2 := by
  set n : ℝ := (Module.finrank ℝ E : ℝ); set η := supportedRadialEta R₀ rfn
  set φ := supportedDistanceCutoff R₀ α rfn; have hn_nonneg : 0 ≤ n := Nat.cast_nonneg _
  have hη_pos : 0 < η q := by
    dsimp only [η]; rw [supportedRadialEta_apply, sub_pos, div_lt_one (sq_pos_of_pos hR₀)]
    exact sq_lt_sq.mpr (by rwa [abs_of_nonneg hr_pos.le, abs_of_pos hR₀])
  have hη_le_one : η q ≤ 1 := by
    dsimp only [η]; rw [supportedRadialEta_apply]
    exact sub_le_self 1 (div_nonneg (sq_nonneg _) (sq_nonneg _))
  have hφ_pos : 0 < φ q := Real.rpow_pos_of_pos hη_pos α
  have hη_c2 : ContMDiffAt I 𝓘(ℝ) 2 η q := contMDiffAt_supportedRadialEta hr_c2
  have hφ_c2 : ContMDiffAt I 𝓘(ℝ) 2 φ q :=
    contMDiffAt_supportedDistanceCutoff (k := (2 : ℕ∞)) α hr_c2 hη_pos.ne'
  have hL_r : principalOp I u rfn q ≤ n * (comparisonCot μ (rfn q) + 2 * δ) :=
    principalOp_le_of_hessian_le u rfn (by linarith [comparisonCot_pos (μ := μ) hr_pos]) hhess
  have hL_r2 : principalOp I u (fun x ↦ rfn x ^ 2) q ≤
      2 * (n + 1) * (1 + μ * R₀) + 4 * n * δ * R₀ := by
    have hpform : principalForm I u q (mgradient I rfn q) (mgradient I rfn q) ≤ 1 :=
      (principalForm_self_le u q (mgradient I rfn q)).trans
        (by nlinarith [norm_nonneg (mgradient I rfn q)])
    have hrcot := (mul_comparisonCot_le hμ hr_pos).trans (by nlinarith : 1 + μ * rfn q ≤ 1 + μ * R₀)
    rw [show (fun x ↦ rfn x ^ 2) = rfn * rfn from funext fun x ↦ sq (rfn x),
      principalOp_mul u hr_c2 hr_c2]
    have hmul : rfn q * principalOp I u rfn q ≤ n * (1 + μ * R₀ + 2 * δ * R₀) :=
      (mul_le_mul_of_nonneg_left hL_r hr_pos.le).trans (by
        rw [show rfn q * (n * (comparisonCot μ (rfn q) + 2 * δ)) =
          n * (rfn q * comparisonCot μ (rfn q) + 2 * δ * rfn q) by ring]
        exact mul_le_mul_of_nonneg_left (by nlinarith) hn_nonneg)
    nlinarith
  have hL_η : -(2 * (n + 1) * cutoffScale R₀ μ + 4 * n * (δ * (1 + R₀) / R₀ ^ 2)) ≤
      principalOp I u η q := by
    have hη_eq : η = (fun _ : M ↦ (1 : ℝ)) - ((R₀ ^ 2)⁻¹ • fun x : M ↦ rfn x ^ 2) := by
      ext x; simp [η, supportedRadialEta_apply, div_eq_mul_inv, mul_comm]
    have hsr2_c2 : ContMDiffAt I 𝓘(ℝ) 2 ((R₀ ^ 2)⁻¹ • fun x : M ↦ rfn x ^ 2) q :=
      contMDiffAt_const.mul (hr_c2.pow 2)
    have hL_η_eq : principalOp I u η q = -principalOp I u (fun x ↦ rfn x ^ 2) q / R₀ ^ 2 := by
      rw [hη_eq, principalOp_sub u contMDiffAt_const hsr2_c2, principalOp_const,
        principalOp_smul u (R₀ ^ 2)⁻¹ (hr_c2.pow 2)]; ring
    have hδ_le : 4 * n * δ * R₀ / R₀ ^ 2 ≤ 4 * n * (δ * (1 + R₀) / R₀ ^ 2) := by
      rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg R₀)
    have hdiv : principalOp I u (fun x ↦ rfn x ^ 2) q / R₀ ^ 2 ≤
        2 * (n + 1) * cutoffScale R₀ μ + 4 * n * δ * R₀ / R₀ ^ 2 := by
      rw [cutoffScale_def]
      exact (div_le_div_of_nonneg_right hL_r2 (sq_nonneg R₀)).trans_eq (by ring)
    rw [hL_η_eq, neg_div]; linarith
  have hlogφ_c2 : ContMDiffAt I 𝓘(ℝ) 2 (fun x ↦ Real.log (φ x)) q :=
    (Real.contDiffAt_log.mpr hφ_pos.ne').comp_contMDiffAt hφ_c2
  have hlogη_c2 : ContMDiffAt I 𝓘(ℝ) 2 (fun x ↦ Real.log (η x)) q :=
    (Real.contDiffAt_log.mpr hη_pos.ne').comp_contMDiffAt hη_c2
  have hlog_ev : (fun x ↦ Real.log (φ x)) =ᶠ[𝓝 q] α • (fun x ↦ Real.log (η x)) := by
    filter_upwards [hη_c2.continuousAt.eventually (Ioi_mem_nhds hη_pos)] with x hx
    exact Real.log_rpow hx α
  have hlog_rel : principalOp I u φ q / φ q -
      principalForm I u q (mgradient I φ q) (mgradient I φ q) / φ q ^ 2 =
      α * (principalOp I u η q / η q -
        principalForm I u q (mgradient I η q) (mgradient I η q) / η q ^ 2) := by
    rw [← principalOp_log u hφ_c2 hφ_pos, principalOp_congr_nhds u hlogφ_c2 hlog_ev,
      principalOp_smul u α hlogη_c2, principalOp_log u hη_c2 hη_pos]
  have hpform_η : principalForm I u q (mgradient I η q) (mgradient I η q) ≤
      4 * cutoffScale R₀ μ := by
    have h2 := norm_mgradient_supportedRadialEta_sq_le hR₀
      (hr_c2.mdifferentiableAt (by norm_num)) hr_pos.le hr_lt.le hgrad
    have h3 : 4 / R₀ ^ 2 ≤ 4 * cutoffScale R₀ μ := by
      rw [cutoffScale_def]
      exact (div_le_div_of_nonneg_right (by nlinarith : (4 : ℝ) ≤ 4 * (1 + μ * R₀))
        (sq_nonneg R₀)).trans_eq (by ring)
    exact (principalForm_self_le u q (mgradient I η q)).trans (h2.trans h3)
  have hinv_le : (η q)⁻¹ ≤ (η q ^ 2)⁻¹ := by
    rw [inv_le_inv₀ hη_pos (sq_pos_of_pos hη_pos)]; nlinarith
  set K := cutoffScale R₀ μ; set Eδ := δ * (1 + R₀) / R₀ ^ 2
  have hK_pos : 0 < K := cutoffScale_pos hR₀ hμ
  have hEδ_nonneg : 0 ≤ Eδ := div_nonneg (by positivity) (sq_nonneg R₀)
  have hterm1 : -(2 * (n + 1) * K + 4 * n * Eδ) * (η q ^ 2)⁻¹ ≤ principalOp I u η q / η q :=
    (mul_le_mul_of_nonpos_left hinv_le (neg_nonpos.mpr (by positivity))).trans
      (by rw [← div_eq_mul_inv]; exact div_le_div_of_nonneg_right hL_η hη_pos.le)
  have hterm2 : -(4 * K) * (η q ^ 2)⁻¹ ≤
      -(principalForm I u q (mgradient I η q) (mgradient I η q) / η q ^ 2) := by
    rw [← neg_div, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (neg_le_neg hpform_η) (inv_nonneg.mpr (sq_nonneg (η q)))
  rw [hlog_rel, supportedDistanceCutoff_rpow_neg_two_div hα.ne' hη_pos, cutoffOpConst_apply,
    ← show n = (Module.finrank ℝ E : ℝ) from rfl]
  have hmul_α := mul_le_mul_of_nonneg_left (by linarith :
    -((2 * (n + 1) + 4) * K + 4 * n * Eδ) * (η q ^ 2)⁻¹ ≤
      principalOp I u η q / η q -
        principalForm I u q (mgradient I η q) (mgradient I η q) / η q ^ 2) hα.le
  have hcoeff : α * ((2 * (n + 1) + 4) * K + 4 * n * Eδ) ≤ 6 * α * (n + 1) * (K + Eδ) := by
    nlinarith [mul_nonneg hα.le (mul_nonneg hn_nonneg hK_pos.le),
      mul_nonneg hα.le (mul_nonneg hn_nonneg hEδ_nonneg), mul_nonneg hα.le hEδ_nonneg]
  refine le_trans ?_ hmul_α
  rw [show -(6 * α * (n + 1)) * (K + Eδ) * (η q ^ 2)⁻¹ =
      -(6 * α * (n + 1) * (K + Eδ)) * (η q ^ 2)⁻¹ by ring,
    show α * (-((2 * (n + 1) + 4) * K + 4 * n * Eδ) * (η q ^ 2)⁻¹) =
      -(α * ((2 * (n + 1) + 4) * K + 4 * n * Eδ)) * (η q ^ 2)⁻¹ by ring]
  exact mul_le_mul_of_nonneg_right (neg_le_neg hcoeff) (inv_nonneg.mpr (sq_nonneg (η q)))

end RadialProfileCalculus

/-! ### 4. Smooth-locus, base-point, and cut-locus cutoff estimates (`\label{lem:cutoff}`) -/

section DistanceCutoffEstimates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

private lemma distanceCutoff_eventuallyEq_supported_of_mem_ball {p q : M} {R₀ : ℝ} (α : ℝ)
    (hq : q ∈ Metric.ball p R₀) :
    distanceCutoff p R₀ α =ᶠ[𝓝 q] supportedDistanceCutoff R₀ α (dist p) := by
  filter_upwards [Metric.isOpen_ball.mem_nhds hq] with x hx
  rw [distanceCutoff_eq_rpow_of_mem_ball α hx, supportedDistanceCutoff_apply,
    supportedRadialEta_apply, radialEta_apply]

/-! #### Part (ii) at the base point `p` -/

/-- Smoothness `C^∞` of `distanceCutoff p R₀ α` at the center `p` for `0 < R₀`. -/
theorem contMDiffAt_distanceCutoff_self {p : M} {R₀ : ℝ} (hR₀ : 0 < R₀) (α : ℝ) :
    ContMDiffAt I 𝓘(ℝ) ∞ (distanceCutoff p R₀ α) p := by
  have hη : ContMDiffAt I 𝓘(ℝ) ∞ (radialEta p R₀) p := by
    rw [radialEta_def]
    exact contMDiffAt_const.sub ((Manifold.contMDiffAt_dist_sq_self p).div_const (R₀ ^ 2))
  have hne : radialEta p R₀ p ≠ 0 := by rw [radialEta_self]; exact one_ne_zero
  refine ((Real.contDiffAt_rpow_const_of_ne (p := α) (n := ∞) hne).comp_contMDiffAt
    hη).congr_of_eventuallyEq ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR₀)] with x hx
  exact distanceCutoff_eq_rpow_of_mem_ball α hx

/-- Vanishing gradient `∇φ(p) = 0` of `distanceCutoff p R₀ α` at `p` for `0 < R₀`. -/
theorem mgradient_distanceCutoff_self {p : M} {R₀ : ℝ} (hR₀ : 0 < R₀) (α : ℝ) :
    mgradient I (distanceCutoff p R₀ α) p = 0 := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let dsq : M → ℝ := fun x ↦ dist p x ^ 2
  have hdsq_md : MDifferentiableAt I 𝓘(ℝ) dsq p :=
    (Manifold.contMDiffAt_dist_sq_self p).mdifferentiableAt (by simp)
  have h1 : 1 - dsq p / R₀ ^ 2 = 1 := by simp [dsq]
  have hne1 : 1 - dsq p / R₀ ^ 2 ≠ 0 := by simp [dsq]
  have hψ_deriv : HasDerivAt (fun t : ℝ ↦ (1 - t / R₀ ^ 2) ^ α) (-(α / R₀ ^ 2)) (dsq p) := by
    refine ((Real.hasDerivAt_rpow_const (p := α) (Or.inl hne1)).comp (dsq p)
      (hasDerivAt_one_sub_div R₀ (dsq p))).congr_deriv ?_
    rw [h1, Real.one_rpow]; ring
  have hev : distanceCutoff p R₀ α =ᶠ[𝓝 p] (fun t : ℝ ↦ (1 - t / R₀ ^ 2) ^ α) ∘ dsq := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR₀)] with x hx
    exact distanceCutoff_eq_rpow_of_mem_ball α hx
  rw [mgradient_congr_nhds hev, mgradient_comp_hasDerivAt hψ_deriv hdsq_md,
    Manifold.mgradient_dist_sq_self p, smul_zero]

/-- Exact Hessian `Hess φ(p)(X, Y) = -(2 α / R₀²) ⟪X, Y⟫` of `distanceCutoff p R₀ α` at `p` for
`0 < R₀`. -/
theorem hessian_distanceCutoff_self {p : M} {R₀ : ℝ} (hR₀ : 0 < R₀) (α : ℝ)
    (X Y : TangentSpace I p) :
    hessian I (distanceCutoff p R₀ α) p X Y = -(2 * α / R₀ ^ 2) * inner ℝ X Y := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let dsq : M → ℝ := fun x ↦ dist p x ^ 2
  let ψ : ℝ → ℝ := fun t ↦ (1 - t / R₀ ^ 2) ^ α
  have h1 : 1 - dsq p / R₀ ^ 2 = 1 := by simp [dsq]
  have hne1 : 1 - dsq p / R₀ ^ 2 ≠ 0 := by simp [dsq]
  have hdsq_c2 : ContMDiffAt I 𝓘(ℝ) 2 dsq p :=
    (Manifold.contMDiffAt_dist_sq_self p).of_le (by simp)
  have hψ_c2 : ContDiffAt ℝ 2 ψ (dsq p) :=
    (Real.contDiffAt_rpow_const_of_ne (p := α) (n := (2 : ℕ∞)) hne1).comp (dsq p)
      (contDiffAt_const.sub (contDiffAt_id.div_const (R₀ ^ 2)))
  have hψ_deriv : deriv ψ (dsq p) = -(α / R₀ ^ 2) := by
    refine (((Real.hasDerivAt_rpow_const (p := α) (Or.inl hne1)).comp (dsq p)
      (hasDerivAt_one_sub_div R₀ (dsq p))).congr_deriv ?_).deriv
    rw [h1, Real.one_rpow]; ring
  have hmv_dsq : ∀ Z : TangentSpace I p, mvfderiv I dsq p Z = 0 := fun Z ↦ by
    rw [← inner_mgradient, Manifold.mgradient_dist_sq_self p, inner_zero_left]
  have hev : distanceCutoff p R₀ α =ᶠ[𝓝 p] ψ ∘ dsq := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR₀)] with x hx
    exact distanceCutoff_eq_rpow_of_mem_ball α hx
  rw [hessian_congr_nhds ((contMDiffAt_distanceCutoff_self hR₀ α).of_le (by simp)) hev X Y,
    hessian_comp hψ_c2 hdsq_c2 X Y, hψ_deriv, Manifold.hessian_dist_sq_self p X Y,
    hmv_dsq X, hmv_dsq Y]; ring

/-- Logarithmic `principalOp` lower bound for `distanceCutoff p R₀ α` at the center `p`. -/
theorem principalOp_log_distanceCutoff_ge_self (u : M → ℝ) (p : M) {R₀ α μ : ℝ} (hR₀ : 0 < R₀)
    (hα : 0 ≤ α) (hμ : 0 ≤ μ) :
    -cutoffOpConst (Module.finrank ℝ E) α * cutoffScale R₀ μ *
        distanceCutoff p R₀ α p ^ (-(2 / α)) ≤
      principalOp I u (distanceCutoff p R₀ α) p / distanceCutoff p R₀ α p -
        principalForm I u p (mgradient I (distanceCutoff p R₀ α) p)
          (mgradient I (distanceCutoff p R₀ α) p) / distanceCutoff p R₀ α p ^ 2 := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I p)
  have hlap : laplaceBeltrami I (distanceCutoff p R₀ α) p =
      -(2 * α / R₀ ^ 2) * (Module.finrank ℝ E : ℝ) := by
    rw [laplaceBeltrami_eq_sum_hessian I _ p b]
    simp_rw [hessian_distanceCutoff_self hR₀ α, real_inner_self_eq_norm_sq, b.norm_eq_one, one_pow,
      mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fin]
    rw [show (Module.finrank ℝ (TangentSpace I p) : ℝ) = (Module.finrank ℝ E : ℝ) by
      exact_mod_cast TauCeti.finrank_tangentSpace (I := I) p]; ring
  have hsub : hessian I (distanceCutoff p R₀ α) p (mgradient I u p) (mgradient I u p) /
      areaFactor I u p ^ 2 ≤ 0 := by
    rw [hessian_distanceCutoff_self hR₀ α, real_inner_self_eq_norm_sq]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg (by positivity) (sq_nonneg R₀)))
        (sq_nonneg _)) (sq_nonneg _)
  have hK_ge : 1 / R₀ ^ 2 ≤ cutoffScale R₀ μ := by
    rw [cutoffScale_def]; exact div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg R₀)
  have h2 : 2 * α * (Module.finrank ℝ E : ℝ) * (1 / R₀ ^ 2) ≤
      6 * α * ((Module.finrank ℝ E : ℝ) + 1) * cutoffScale R₀ μ :=
    (mul_le_mul_of_nonneg_left hK_ge (by positivity)).trans
      (mul_le_mul_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)])
        (cutoffScale_pos hR₀ hμ).le)
  rw [distanceCutoff_self, Real.one_rpow, mul_one, div_one, mgradient_distanceCutoff_self hR₀ α,
    principalForm_zero_left, zero_div, sub_zero, principalOp_def, hlap, cutoffOpConst_apply]
  linarith [show -(2 * α / R₀ ^ 2) * (Module.finrank ℝ E : ℝ) =
    -(2 * α * (Module.finrank ℝ E : ℝ) * (1 / R₀ ^ 2)) by ring]

/-- Logarithmic gradient upper bound for `distanceCutoff p R₀ α` at the center `p`. -/
theorem norm_mgradient_distanceCutoff_sq_div_le_self (p : M) {R₀ α μ : ℝ} (hR₀ : 0 < R₀)
    (hμ : 0 ≤ μ) :
    ‖mgradient I (distanceCutoff p R₀ α) p‖ ^ 2 / distanceCutoff p R₀ α p ^ 2 ≤
      cutoffGradConst α * cutoffScale R₀ μ * distanceCutoff p R₀ α p ^ (-(2 / α)) := by
  rw [distanceCutoff_self, mgradient_distanceCutoff_self hR₀ α, norm_zero, zero_pow two_ne_zero,
    zero_div, Real.one_rpow, mul_one]
  exact mul_nonneg (cutoffGradConst_nonneg α) (cutoffScale_pos hR₀ hμ).le

/-! #### Part (iii) on `Cut(p) ∩ B_{R₀}(p)` -/

/-- At every cut point `q ∈ B_{R₀}(p) ∩ Cut(p)` and for all sufficiently small `ε > 0`, the upper
support `rSupp` from `DistanceHessianComparison` induces a smooth positive lower-support cutoff
`supportedDistanceCutoff R₀ α rSupp` on an open neighborhood `V ⊆ B_{R₀}(p)` of `q` touching
`distanceCutoff p R₀ α` at `q` and satisfying logarithmic `principalOp` and gradient bounds. -/
theorem exists_supportedDistanceCutoff_of_mem_cutLocus (u : M → ℝ) {p q : M} {R₀ R α μ : ℝ}
    (hR : R₀ ≤ R) (hα : 0 < α) (hμ : 0 ≤ μ) (hcomp : DistanceHessianComparison I p R μ)
    (hq : q ∈ Metric.ball p R₀ ∩ cutLocus I M p) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ (V : Set M) (rSupp : M → ℝ),
      IsOpen V ∧ q ∈ V ∧ V ⊆ Metric.ball p R₀ ∧
      ContMDiffOn I 𝓘(ℝ) ∞ (supportedDistanceCutoff R₀ α rSupp) V ∧
      (∀ x ∈ V, 0 < supportedDistanceCutoff R₀ α rSupp x ∧
        supportedDistanceCutoff R₀ α rSupp x ≤ distanceCutoff p R₀ α x) ∧
      supportedDistanceCutoff R₀ α rSupp q = distanceCutoff p R₀ α q ∧
      -cutoffOpConst (Module.finrank ℝ E) α * (cutoffScale R₀ μ + ε * (1 + R₀) / R₀ ^ 2) *
          distanceCutoff p R₀ α q ^ (-(2 / α)) ≤
        principalOp I u (supportedDistanceCutoff R₀ α rSupp) q /
            supportedDistanceCutoff R₀ α rSupp q -
          principalForm I u q (mgradient I (supportedDistanceCutoff R₀ α rSupp) q)
            (mgradient I (supportedDistanceCutoff R₀ α rSupp) q) /
            supportedDistanceCutoff R₀ α rSupp q ^ 2 ∧
      ‖mgradient I (supportedDistanceCutoff R₀ α rSupp) q‖ ^ 2 /
          supportedDistanceCutoff R₀ α rSupp q ^ 2 ≤
        cutoffGradConst α * cutoffScale R₀ μ * distanceCutoff p R₀ α q ^ (-(2 / α)) ∧
      (ε * (1 + R₀) ≤ 1 + μ * R₀ →
        -(2 * cutoffOpConst (Module.finrank ℝ E) α) * cutoffScale R₀ μ *
            distanceCutoff p R₀ α q ^ (-(2 / α)) ≤
          principalOp I u (supportedDistanceCutoff R₀ α rSupp) q /
              supportedDistanceCutoff R₀ α rSupp q -
            principalForm I u q (mgradient I (supportedDistanceCutoff R₀ α rSupp) q)
              (mgradient I (supportedDistanceCutoff R₀ α rSupp) q) /
              supportedDistanceCutoff R₀ α rSupp q ^ 2) := by
  have hr_pos : 0 < dist p q := dist_pos.mpr fun h ↦ notMem_cutLocus_self p (h.symm ▸ hq.2)
  have hr_lt : dist p q < R₀ := by rw [dist_comm]; exact Metric.mem_ball.mp hq.1
  have hR₀ : 0 < R₀ := hr_pos.trans hr_lt
  filter_upwards [self_mem_nhdsWithin, (hcomp.mono_radius hR).exists_upperSupport hq]
    with ε (hε : 0 < ε) ⟨U, rSupp, hU_open, hqU, hU_sub, hr_smooth, hr_ge, hr_eq, hr_hess⟩
  let V : Set M := U ∩ rSupp ⁻¹' Iio R₀
  let φSupp : M → ℝ := supportedDistanceCutoff R₀ α rSupp
  have hV_open : IsOpen V := hr_smooth.continuousOn.isOpen_inter_preimage hU_open isOpen_Iio
  have hqV : q ∈ V := ⟨hqU, by simp [hr_eq, hr_lt]⟩
  have hV_sub : V ⊆ Metric.ball p R₀ := inter_subset_left.trans hU_sub
  have hη_pos_on : ∀ x ∈ V, 0 < supportedRadialEta R₀ rSupp x := fun x hx ↦ by
    have hx_ge : 0 ≤ rSupp x := dist_nonneg.trans (hr_ge x hx.1)
    rw [supportedRadialEta_apply, sub_pos, div_lt_one (sq_pos_of_pos hR₀)]
    exact sq_lt_sq.mpr (by rw [abs_of_nonneg hx_ge, abs_of_pos hR₀]; exact hx.2)
  have hφ_smooth : ContMDiffOn I 𝓘(ℝ) ∞ φSupp V := fun x hx ↦
    (contMDiffAt_supportedDistanceCutoff (k := ∞) α
      ((hr_smooth x hx.1).contMDiffAt (hU_open.mem_nhds hx.1)) (hη_pos_on x hx).ne')
      |>.contMDiffWithinAt
  have hφ_bounds : ∀ x ∈ V, 0 < φSupp x ∧ φSupp x ≤ distanceCutoff p R₀ α x := fun x hx ↦ by
    refine ⟨Real.rpow_pos_of_pos (hη_pos_on x hx) α, ?_⟩
    dsimp only [φSupp]
    rw [supportedDistanceCutoff_apply, distanceCutoff_eq_rpow_of_mem_ball α (hV_sub hx)]
    exact Real.rpow_le_rpow (hη_pos_on x hx).le (by
      rw [supportedRadialEta_apply, radialEta_apply]
      exact sub_le_sub_left (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ dist_nonneg (hr_ge x hx.1) 2) (sq_nonneg R₀)) 1) hα.le
  have hφ_eq : φSupp q = distanceCutoff p R₀ α q := by
    dsimp only [φSupp]
    rw [supportedDistanceCutoff_apply, supportedRadialEta_apply, hr_eq,
      distanceCutoff_eq_rpow_of_mem_ball α hq.1, radialEta_apply]
  have hr_c2 : ContMDiffAt I 𝓘(ℝ) 2 rSupp q :=
    ((hr_smooth q hqU).contMDiffAt (hU_open.mem_nhds hqU)).of_le (by simp)
  have hr_md : MDifferentiableAt I 𝓘(ℝ) rSupp q := hr_c2.mdifferentiableAt (by norm_num)
  have hgrad_le := norm_mgradient_upperSupport_le_one hU_open hqU hr_md hr_ge hr_eq
  have hhess_le : ∀ X : TangentSpace I q,
      hessian I rSupp q X X ≤ (comparisonCot μ (rSupp q) + 2 * ε) * ‖X‖ ^ 2 := fun X ↦ by
    have hcot_pos : 0 < comparisonCot μ (dist p q) + ε :=
      by linarith [comparisonCot_pos (μ := μ) hr_pos]
    rw [hr_eq]; linarith [hr_hess X, mul_le_mul_of_nonneg_left
      (sub_inner_mgradient_upperSupport_sq_le rSupp q X) hcot_pos.le]
  have hL_est : -cutoffOpConst (Module.finrank ℝ E) α *
        (cutoffScale R₀ μ + ε * (1 + R₀) / R₀ ^ 2) * distanceCutoff p R₀ α q ^ (-(2 / α)) ≤
      principalOp I u φSupp q / φSupp q -
        principalForm I u q (mgradient I φSupp q) (mgradient I φSupp q) / φSupp q ^ 2 := by
    rw [← hφ_eq]
    exact supportedDistanceCutoff_log_ge_of_hessian_le u hR₀ hα hμ hε.le hr_c2
      (hr_eq ▸ hr_pos) (hr_eq ▸ hr_lt) hgrad_le hhess_le
  have hgrad_est : ‖mgradient I φSupp q‖ ^ 2 / φSupp q ^ 2 ≤
      cutoffGradConst α * cutoffScale R₀ μ * distanceCutoff p R₀ α q ^ (-(2 / α)) := by
    rw [← hφ_eq]
    exact norm_mgradient_supportedDistanceCutoff_sq_div_le hR₀ hα.ne' hμ hr_md
      (hr_eq ▸ hr_pos.le) (hr_eq ▸ hr_lt) hgrad_le
  refine ⟨V, rSupp, hV_open, hqV, hV_sub, hφ_smooth, hφ_bounds, hφ_eq, hL_est, hgrad_est,
    fun hε_small ↦ ?_⟩
  have hE_le : ε * (1 + R₀) / R₀ ^ 2 ≤ cutoffScale R₀ μ := by
    rw [cutoffScale_def]; exact div_le_div_of_nonneg_right hε_small (sq_nonneg R₀)
  refine le_trans (mul_le_mul_of_nonneg_right ?_
    (Real.rpow_nonneg (distanceCutoff_nonneg p R₀ α q) (-(2 / α)))) hL_est
  nlinarith [cutoffOpConst_nonneg (Module.finrank ℝ E) hα.le]

/-! #### Part (i) outside `{p} ∪ Cut(p)` and unified local smooth lower-support packaging -/

section CompleteManifold

variable [CompleteSpace M]

/-- Smoothness `C^∞` of `distanceCutoff p R₀ α` at any `q ∈ B_{R₀}(p) \ ({p} ∪ Cut(p))`. -/
theorem contMDiffAt_distanceCutoff_of_notMem_cutLocus {p q : M} {R₀ : ℝ} (α : ℝ)
    (hq : q ∈ Metric.ball p R₀ \ ({p} ∪ cutLocus I M p)) :
    ContMDiffAt I 𝓘(ℝ) ∞ (distanceCutoff p R₀ α) q := by
  have hr_smooth := Manifold.contMDiffAt_dist_of_notMem_cutLocus
    (fun h ↦ hq.2 (Or.inl h)) (fun h ↦ hq.2 (Or.inr h))
  have hη_ne : supportedRadialEta R₀ (dist p) q ≠ 0 := by
    rw [supportedRadialEta_apply, ← radialEta_apply]; exact (radialEta_pos_of_mem_ball hq.1).ne'
  exact (contMDiffAt_supportedDistanceCutoff (k := ∞) α hr_smooth hη_ne).congr_of_eventuallyEq
    (distanceCutoff_eventuallyEq_supported_of_mem_ball α hq.1)

/-- Smoothness `C^∞` of `distanceCutoff p R₀ α` on `B_{R₀}(p) \ Cut(p)` (including `p`). -/
theorem contMDiffOn_distanceCutoff_ball_sdiff_cutLocus (p : M) (R₀ α : ℝ) :
    ContMDiffOn I 𝓘(ℝ) ∞ (distanceCutoff p R₀ α) (Metric.ball p R₀ \ cutLocus I M p) := by
  intro x hx; rcases eq_or_ne x p with rfl | hne
  · exact (contMDiffAt_distanceCutoff_self (by simpa using Metric.mem_ball.mp hx.1) α)
      |>.contMDiffWithinAt
  · exact (contMDiffAt_distanceCutoff_of_notMem_cutLocus α
      ⟨hx.1, fun h ↦ h.elim hne hx.2⟩).contMDiffWithinAt

/-- Logarithmic `principalOp` lower bound for `distanceCutoff` on `B_{R₀}(p) \ ({p} ∪ Cut(p))`. -/
theorem principalOp_log_distanceCutoff_ge_of_notMem_cutLocus (u : M → ℝ) {p q : M}
    {R₀ R α μ : ℝ} (hR : R₀ ≤ R) (hα : 0 < α) (hμ : 0 ≤ μ)
    (hcomp : DistanceHessianComparison I p R μ)
    (hq : q ∈ Metric.ball p R₀ \ ({p} ∪ cutLocus I M p)) :
    -cutoffOpConst (Module.finrank ℝ E) α * cutoffScale R₀ μ *
        distanceCutoff p R₀ α q ^ (-(2 / α)) ≤
      principalOp I u (distanceCutoff p R₀ α) q / distanceCutoff p R₀ α q -
        principalForm I u q (mgradient I (distanceCutoff p R₀ α) q)
          (mgradient I (distanceCutoff p R₀ α) q) / distanceCutoff p R₀ α q ^ 2 := by
  have hne : q ≠ p := fun h ↦ hq.2 (Or.inl h)
  have hq_cut : q ∉ cutLocus I M p := fun h ↦ hq.2 (Or.inr h)
  have hr_lt : dist p q < R₀ := by rw [dist_comm]; exact Metric.mem_ball.mp hq.1
  have hr_pos : 0 < dist p q := dist_pos.mpr hne.symm
  have hr_c2 : ContMDiffAt I 𝓘(ℝ) 2 (dist p) q :=
    (Manifold.contMDiffAt_dist_of_notMem_cutLocus hne hq_cut).of_le (by simp)
  have hhess : ∀ X : TangentSpace I q,
      hessian I (dist p) q X X ≤ (comparisonCot μ (dist p q) + 2 * 0) * ‖X‖ ^ 2 := fun X ↦ by
    rw [mul_zero, add_zero]
    exact ((hcomp.mono_radius hR).hessian_dist_le hq X).trans
      (mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (comparisonCot_pos hr_pos).le)
  have hmain := supportedDistanceCutoff_log_ge_of_hessian_le u (hr_pos.trans hr_lt) hα hμ le_rfl
    hr_c2 hr_pos hr_lt (Manifold.norm_mgradient_dist_of_notMem_cutLocus hne hq_cut).le hhess
  have hev := distanceCutoff_eventuallyEq_supported_of_mem_ball α hq.1
  have hφ_c2 : ContMDiffAt I 𝓘(ℝ) 2 (distanceCutoff p R₀ α) q :=
    (contMDiffAt_distanceCutoff_of_notMem_cutLocus α hq).of_le (by simp)
  rwa [zero_mul, zero_div, add_zero, hev.eq_of_nhds.symm, ← principalOp_congr_nhds u hφ_c2 hev,
    ← mgradient_congr_nhds hev] at hmain

/-- Logarithmic gradient upper bound for `distanceCutoff` on `B_{R₀}(p) \ ({p} ∪ Cut(p))`. -/
theorem norm_mgradient_distanceCutoff_sq_div_le_of_notMem_cutLocus {p q : M} {R₀ α μ : ℝ}
    (hα : 0 < α) (hμ : 0 ≤ μ) (hq : q ∈ Metric.ball p R₀ \ ({p} ∪ cutLocus I M p)) :
    ‖mgradient I (distanceCutoff p R₀ α) q‖ ^ 2 / distanceCutoff p R₀ α q ^ 2 ≤
      cutoffGradConst α * cutoffScale R₀ μ * distanceCutoff p R₀ α q ^ (-(2 / α)) := by
  have hne : q ≠ p := fun h ↦ hq.2 (Or.inl h)
  have hq_cut : q ∉ cutLocus I M p := fun h ↦ hq.2 (Or.inr h)
  have hr_lt : dist p q < R₀ := by rw [dist_comm]; exact Metric.mem_ball.mp hq.1
  have hr_md : MDifferentiableAt I 𝓘(ℝ) (dist p) q :=
    (Manifold.contMDiffAt_dist_of_notMem_cutLocus hne hq_cut).mdifferentiableAt (by simp)
  have hmain := norm_mgradient_supportedDistanceCutoff_sq_div_le (lt_of_le_of_lt dist_nonneg hr_lt)
    hα.ne' hμ hr_md dist_nonneg hr_lt
    (Manifold.norm_mgradient_dist_of_notMem_cutLocus hne hq_cut).le
  have hev := distanceCutoff_eventuallyEq_supported_of_mem_ball α hq.1
  rwa [hev.eq_of_nhds.symm, ← mgradient_congr_nhds hev] at hmain

/-- Unified local smooth lower-support cutoff on `B_{R₀}(p)` with constants `2 C_{n,α}` and
`C_α`. -/
theorem exists_localSmoothCutoff_of_mem_ball (u : M → ℝ) {p q : M} {R₀ R α μ : ℝ}
    (hR : R₀ ≤ R) (hα : 0 < α) (hμ : 0 ≤ μ) (hcomp : DistanceHessianComparison I p R μ)
    (hq : q ∈ Metric.ball p R₀) :
    ∃ (V : Set M) (φLoc : M → ℝ),
      IsOpen V ∧ q ∈ V ∧ V ⊆ Metric.ball p R₀ ∧ ContMDiffOn I 𝓘(ℝ) ∞ φLoc V ∧
      (∀ x ∈ V, 0 < φLoc x ∧ φLoc x ≤ distanceCutoff p R₀ α x) ∧
      φLoc q = distanceCutoff p R₀ α q ∧
      -(2 * cutoffOpConst (Module.finrank ℝ E) α) * cutoffScale R₀ μ *
          distanceCutoff p R₀ α q ^ (-(2 / α)) ≤
        principalOp I u (fun x ↦ Real.log (φLoc x)) q ∧
      ‖mgradient I φLoc q‖ ^ 2 / φLoc q ^ 2 ≤
        cutoffGradConst α * cutoffScale R₀ μ * distanceCutoff p R₀ α q ^ (-(2 / α)) := by
  have hR₀ : 0 < R₀ := lt_of_le_of_lt dist_nonneg (Metric.mem_ball.mp hq)
  by_cases hq_cut : q ∈ cutLocus I M p
  · obtain ⟨ε, ⟨V, rSupp, hV_open, hqV, hV_sub, hφ_smooth, hφ_bounds, hφ_eq, -, hgrad_est,
        hL_imp⟩, hε_Ioo⟩ := ((exists_supportedDistanceCutoff_of_mem_cutLocus u hR hα hμ hcomp
        ⟨hq, hq_cut⟩).and (Ioo_mem_nhdsGT (div_pos (by nlinarith) (by linarith) :
          0 < (1 + μ * R₀) / (1 + R₀)))).exists
    have hφ_c2 : ContMDiffAt I 𝓘(ℝ) 2 (supportedDistanceCutoff R₀ α rSupp) q :=
      ((hφ_smooth q hqV).contMDiffAt (hV_open.mem_nhds hqV)).of_le (by simp)
    refine ⟨V, supportedDistanceCutoff R₀ α rSupp, hV_open, hqV, hV_sub, hφ_smooth, hφ_bounds,
      hφ_eq, ?_, hgrad_est⟩
    rw [principalOp_log u hφ_c2 (hφ_bounds q hqV).1]
    exact hL_imp ((lt_div_iff₀ (by linarith : 0 < 1 + R₀)).mp hε_Ioo.2).le
  · let V : Set M := Metric.ball p R₀ \ cutLocus I M p
    have hV_open : IsOpen V := Metric.isOpen_ball.sdiff (Manifold.isClosed_cutLocus (I := I) p)
    have hφ_smooth := contMDiffOn_distanceCutoff_ball_sdiff_cutLocus (I := I) p R₀ α
    have hφ_c2 : ContMDiffAt I 𝓘(ℝ) 2 (distanceCutoff p R₀ α) q :=
      ((hφ_smooth q ⟨hq, hq_cut⟩).contMDiffAt (hV_open.mem_nhds ⟨hq, hq_cut⟩)).of_le (by simp)
    have hφ_pos : 0 < distanceCutoff p R₀ α q := distanceCutoff_pos_of_mem_ball α hq
    have hC_nonneg : 0 ≤ cutoffOpConst (Module.finrank ℝ E) α * cutoffScale R₀ μ *
        distanceCutoff p R₀ α q ^ (-(2 / α)) :=
      mul_nonneg (mul_nonneg (cutoffOpConst_nonneg _ hα.le) (cutoffScale_pos hR₀ hμ).le)
        (Real.rpow_nonneg hφ_pos.le _)
    refine ⟨V, distanceCutoff p R₀ α, hV_open, ⟨hq, hq_cut⟩, sdiff_subset, hφ_smooth,
      fun x hx ↦ ⟨distanceCutoff_pos_of_mem_ball α hx.1, le_rfl⟩, rfl, ?_, ?_⟩
    · rw [principalOp_log u hφ_c2 hφ_pos]; rcases eq_or_ne q p with rfl | hne
      · linarith [principalOp_log_distanceCutoff_ge_self (I := I) u q hR₀ hα.le hμ]
      · linarith [principalOp_log_distanceCutoff_ge_of_notMem_cutLocus u hR hα hμ hcomp
          ⟨hq, fun h ↦ h.elim hne hq_cut⟩]
    · rcases eq_or_ne q p with rfl | hne
      · exact norm_mgradient_distanceCutoff_sq_div_le_self q hR₀ hμ
      · exact norm_mgradient_distanceCutoff_sq_div_le_of_notMem_cutLocus hα hμ
          ⟨hq, fun h ↦ h.elim hne hq_cut⟩

end CompleteManifold

end DistanceCutoffEstimates

end Papers.arxiv_2610_24745
