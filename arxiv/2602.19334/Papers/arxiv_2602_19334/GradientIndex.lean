module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Zuyev, Victoria Grushkovskaya,
   Sebastian Eisner, "Implementation of Time-Varying Controllers for a Nonholonomic Mobile
   Robot: Experimental Studies", arXiv:2602.19334, https://arxiv.org/abs/2602.19334, DOI:
   https://doi.org/10.1007/978-3-032-32210-4_16. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19334.UnicycleKinematics
public import PaperLib.Analysis.BrouwerDegree.Basic
public import TauCeti.Dynamics.Flow.OfLipschitz
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Gradient Index Theorem and Radial Retraction Flow Helpers

This module provides radial-retraction Lipschitz extension helpers, flow continuity and integral
homotopy lemmas, and the $C^1$ Poincaré–Hopf / Krasnosel'skii gradient index theorem on
$\mathbb{R}^n$, supporting the Brockett and control-Lyapunov obstruction proofs in
`Papers.arxiv_2602_19334.BrockettAndLyapunovObstruction`.

## Main declarations

- `Papers.arxiv_2602_19334.exists_lipschitzExtension_closedBall`:
  globally Lipschitz extension of a $C^1$ vector field from a closed ball $\overline{B_r(0)}$
  via radial retraction.
- `Papers.arxiv_2602_19334.continuous_flow_const_time`,
  `Papers.arxiv_2602_19334.continuous_flow_const_point`,
  `Papers.arxiv_2602_19334.continuousOn_flowIntegralHomotopy`,
  `Papers.arxiv_2602_19334.flowIntegralHomotopy_zero`,
  `Papers.arxiv_2602_19334.flowIntegralHomotopy_pos`:
  continuity and endpoint identities for the flow-integral homotopy between a vector field and
  its time-$T$ displacement.
- `Papers.arxiv_2602_19334.brouwerDegree_gradient_eq_one_of_contDiffOn_one_of_strictLocalMin`:
  Poincaré–Hopf / Krasnosel'skii gradient index theorem showing that $\deg(\nabla V, B_r(0), 0) = 1$
  for any $C^1$ potential $V$ with a strict local minimum at $0$ and no other critical points on
  $\overline{B_r(0)}$.

## Source correspondence

- `PCC_arxiv.tex` (`arXiv:2602.19334`):
  - Section 3, remarks following Eq. `\eqref{V_alpha}` (line 253): topological gradient index
    machinery underpinning the non-existence of $C^1$ control-Lyapunov functions for `\eqref{uni}`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2602_19334

open scoped RealInnerProductSpace NNReal

section RadialRetractionAndFlows

/-- Radial retraction onto the closed ball `Metric.closedBall 0 r` in a real inner product
space. -/
private noncomputable def radialRetract
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (r : ℝ) (x : E) : E :=
  if ‖x‖ ≤ r then x else (r / ‖x‖) • x

private lemma radialRetract_of_norm_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : ℝ} {x : E} (hx : ‖x‖ ≤ r) :
    radialRetract r x = x := by
  simp [radialRetract, hx]

private lemma norm_radialRetract_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : ℝ} (hr : 0 < r) (x : E) :
    ‖radialRetract r x‖ ≤ r := by
  by_cases hx : ‖x‖ ≤ r
  · rwa [radialRetract_of_norm_le hx]
  · have hpos : 0 < ‖x‖ := hr.trans (lt_of_not_ge hx)
    simp only [radialRetract, hx, ↓reduceIte, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hr hpos)]
    rw [div_mul_cancel₀ _ hpos.ne']

private lemma inner_sub_radialRetract_le_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r : ℝ} (hr : 0 < r) (x : E) {y : E} (hy : ‖y‖ ≤ r) :
    ⟪x - radialRetract r x, y - radialRetract r x⟫ ≤ 0 := by
  by_cases hx : ‖x‖ ≤ r
  · simp [radialRetract_of_norm_le hx]
  · have hpos : 0 < ‖x‖ := hr.trans (lt_of_not_ge hx)
    have hcoeff : 0 ≤ 1 - r / ‖x‖ := sub_nonneg.mpr ((div_le_one hpos).mpr (le_of_not_ge hx))
    have hdiff : x - radialRetract r x = (1 - r / ‖x‖) • x := by
      simp only [radialRetract, hx, ↓reduceIte, sub_smul, one_smul]
    rw [hdiff, real_inner_smul_left]
    refine mul_nonpos_of_nonneg_of_nonpos hcoeff ?_
    simp only [radialRetract, hx, ↓reduceIte, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    have hcs : ⟪x, y⟫ ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
    have hmul : r / ‖x‖ * ‖x‖ ^ 2 = r * ‖x‖ := by field_simp [hpos.ne']
    nlinarith

private lemma lipschitzWith_radialRetract
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : ℝ} (hr : 0 < r) :
    LipschitzWith 1 (radialRetract (E := E) r) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  set px := radialRetract r x
  set py := radialRetract r y
  have h1 : ⟪x - px, py - px⟫ ≤ 0 :=
    inner_sub_radialRetract_le_zero hr x (norm_radialRetract_le (E := E) hr y)
  have h2 : ⟪y - py, px - py⟫ ≤ 0 :=
    inner_sub_radialRetract_le_zero hr y (norm_radialRetract_le (E := E) hr x)
  have hsq : ‖px - py‖ ^ 2 ≤ ⟪px - py, x - y⟫ := by
    have hid : ⟪px - py, px - py⟫ =
        ⟪px - py, x - y⟫ + ⟪x - px, py - px⟫ + ⟪y - py, px - py⟫ := by
      simp only [inner_sub_left, inner_sub_right, real_inner_comm y px, real_inner_comm y py,
        real_inner_comm x py, real_inner_comm x px]
      ring
    exact (real_inner_self_eq_norm_sq (px - py)).symm.le.trans (by linarith)
  have hcs : ⟪px - py, x - y⟫ ≤ ‖px - py‖ * ‖x - y‖ :=
    @real_inner_le_norm E _ _ (px - py) (x - y)
  by_cases h0 : ‖px - py‖ = 0
  · rw [h0]; exact norm_nonneg _
  · have hpos : 0 < ‖px - py‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

/-- Extend a $C^1$ vector field `v` on an open neighborhood `Ω` of `Metric.closedBall 0 r`
(`r > 0`) to a globally Lipschitz vector field `w : E → E` agreeing with `v` on
`Metric.closedBall 0 r`. -/
lemma exists_lipschitzExtension_closedBall
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω : Set E} (hΩ : IsOpen Ω) {v : E → E} (hv : ContDiffOn ℝ 1 v Ω)
    {r : ℝ} (hr : 0 < r) (hrΩ : Metric.closedBall 0 r ⊆ Ω) :
    ∃ (K : ℝ≥0) (w : E → E), LipschitzWith K w ∧ Set.EqOn w v (Metric.closedBall 0 r) := by
  have hfderiv_cont : ContinuousOn (fun x ↦ fderiv ℝ v x) (Metric.closedBall 0 r) :=
    (hv.continuousOn_fderiv_of_isOpen hΩ le_rfl).mono hrΩ
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) r).exists_bound_of_continuousOn hfderiv_cont
  let K : ℝ≥0 := Real.toNNReal (max C 0)
  have hlipOn : LipschitzOnWith K v (Metric.closedBall 0 r) := by
    refine (convex_closedBall (0 : E) r).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun x hx ↦ (hv.differentiableOn one_ne_zero x (hrΩ hx)).differentiableAt
        (hΩ.mem_nhds (hrΩ hx)))
      (fun x hx ↦ ?_)
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    exact (hC x hx).trans ((le_max_left C 0).trans (Real.le_coe_toNNReal _))
  refine ⟨K * 1, v ∘ radialRetract r, ?_, fun x hx ↦ ?_⟩
  · rw [← lipschitzOnWith_univ]
    exact hlipOn.comp (lipschitzWith_radialRetract hr).lipschitzOnWith fun x _ ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using norm_radialRetract_le hr x
  · simp [radialRetract_of_norm_le (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)]

/-- Continuity in the initial state of the global Lipschitz flow at a fixed time `t`. -/
lemma continuous_flow_const_time
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {w : E → E} {K : ℝ≥0} (hw : LipschitzWith K w) (t : ℝ) :
    Continuous (fun x : E ↦ TauCeti.flowOfLipschitz w hw t x) :=
  (TauCeti.flowOfLipschitz w hw).continuous continuous_const continuous_id

/-- Continuity in time of the global Lipschitz flow at a fixed initial state `x`. -/
lemma continuous_flow_const_point
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {w : E → E} {K : ℝ≥0} (hw : LipschitzWith K w) (x : E) :
    Continuous (fun t : ℝ ↦ TauCeti.flowOfLipschitz w hw t x) :=
  (TauCeti.flowOfLipschitz w hw).continuous continuous_id continuous_const

/-- Continuity on `[0, 1] × s` of the integral homotopy averaging `w` along the flow of `w`. -/
lemma continuousOn_flowIntegralHomotopy
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {w : E → E} {K : ℝ≥0} (hw : LipschitzWith K w) (T : ℝ) (s : Set E) :
    ContinuousOn
      (fun px : ℝ × E ↦ ∫ θ in (0 : ℝ)..1, w (TauCeti.flowOfLipschitz w hw (px.1 * T * θ) px.2))
      (Set.Icc (0 : ℝ) 1 ×ˢ s) := by
  let φ := TauCeti.flowOfLipschitz w hw
  have hjoint : Continuous (Function.uncurry
      (fun (px : ℝ × E) (θ : ℝ) ↦ w (φ (px.1 * T * θ) px.2))) :=
    hw.continuous.comp (φ.continuous
      (((continuous_fst.comp continuous_fst).mul continuous_const).mul continuous_snd)
      (continuous_snd.comp continuous_fst))
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    hjoint 0 1).continuousOn

/-- At homotopy parameter `s = 0`, the flow-integral homotopy evaluates to `w x`. -/
lemma flowIntegralHomotopy_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {w : E → E} {K : ℝ≥0} (hw : LipschitzWith K w) (T : ℝ) (x : E) :
    (∫ θ in (0 : ℝ)..1, w (TauCeti.flowOfLipschitz w hw (0 * T * θ) x)) = w x := by
  simp

/-- For `s > 0` and `T > 0`, the flow-integral homotopy equals the scaled displacement
`(s * T)⁻¹ • (φ (s * T) x - x)`. -/
lemma flowIntegralHomotopy_pos
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {w : E → E} {K : ℝ≥0} (hw : LipschitzWith K w) {s T : ℝ} (hs : 0 < s) (hT : 0 < T) (x : E) :
    (∫ θ in (0 : ℝ)..1, w (TauCeti.flowOfLipschitz w hw (s * T * θ) x)) =
      (s * T)⁻¹ • (TauCeti.flowOfLipschitz w hw (s * T) x - x) := by
  have hst : s * T ≠ 0 := (mul_pos hs hT).ne'
  rw [intervalIntegral.integral_comp_mul_left (f := fun τ ↦ w (TauCeti.flowOfLipschitz w hw τ x))
    hst]
  simp only [mul_zero, mul_one]
  rw [TauCeti.flowOfLipschitz_eq_add_integral hw x (s * T), add_sub_cancel_left]

end RadialRetractionAndFlows

section GradientIndexTheorem

private lemma exists_sublevel_separation
    {n : ℕ} {V : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {r : ℝ} (hr : 0 < r) (hV_cont : ContinuousOn V (Metric.closedBall 0 r))
    (hV0 : V 0 = 0) (hVpos : ∀ x ∈ Metric.closedBall 0 r, x ≠ 0 → 0 < V x) :
    ∃ r₁ μ : ℝ, 0 < r₁ ∧ r₁ < r ∧ 0 < μ ∧
      (∀ x ∈ Metric.closedBall 0 r₁, V x < μ) ∧
      (∀ x ∈ Metric.sphere 0 r, μ < V x) := by
  have hsphere_ne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) r).Nonempty := by
    refine ⟨r • EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ), ?_⟩
    simp [norm_smul, Real.norm_of_nonneg hr.le]
  have hsphere_comp : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) r) :=
    isCompact_sphere 0 r
  obtain ⟨y₀, hy₀_mem, hy₀_min⟩ := hsphere_comp.exists_isMinOn hsphere_ne
    (hV_cont.mono Metric.sphere_subset_closedBall)
  have hy₀_ne : y₀ ≠ 0 := by
    intro h0; subst h0; simp at hy₀_mem; linarith
  have hmin_pos : 0 < V y₀ := hVpos y₀ (Metric.sphere_subset_closedBall hy₀_mem) hy₀_ne
  let μ : ℝ := V y₀ / 2
  have hμ_pos : 0 < μ := half_pos hmin_pos
  have hμ_lt : μ < V y₀ := half_lt_self hmin_pos
  have hcont0 : ContinuousAt V 0 :=
    (hV_cont.continuousWithinAt (Metric.mem_closedBall_self hr.le)).continuousAt
      (Metric.closedBall_mem_nhds 0 hr)
  obtain ⟨δ, hδ, hball_δ⟩ := Metric.tendsto_nhds_nhds.mp hcont0 μ hμ_pos
  let r₁ : ℝ := min (r / 2) (δ / 2)
  have hr₁_pos : 0 < r₁ := lt_min (half_pos hr) (half_pos hδ)
  have hr₁_lt : r₁ < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  refine ⟨r₁, μ, hr₁_pos, hr₁_lt, hμ_pos, fun x hx ↦ ?_, fun y hy ↦ hμ_lt.trans_le (hy₀_min hy)⟩
  have hx_dist : dist x 0 < δ := by
    rw [Metric.mem_closedBall] at hx
    exact hx.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ))
  have hVx := hball_δ hx_dist
  rw [hV0, Real.dist_eq, sub_zero] at hVx
  exact (le_abs_self (V x)).trans_lt hVx

private lemma lyapunov_strict_decrease_along_flow
    {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : ContDiffOn ℝ 1 V U)
    {r r₁ c : ℝ} (hrU : Metric.closedBall 0 r ⊆ U)
    {w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {K : ℝ≥0} (hw : LipschitzWith K w)
    (hdec : ∀ x ∈ Metric.closedBall 0 r \ Metric.ball 0 r₁, ⟪gradient V x, w x⟫ ≤ -c)
    {x : EuclideanSpace ℝ (Fin n)} {a b : ℝ} (hab : a ≤ b)
    (horb : ∀ τ ∈ Set.Icc a b,
      TauCeti.flowOfLipschitz w hw τ x ∈ Metric.closedBall 0 r \ Metric.ball 0 r₁) :
    V (TauCeti.flowOfLipschitz w hw b x) - V (TauCeti.flowOfLipschitz w hw a x) ≤ -c * (b - a) := by
  let φ := TauCeti.flowOfLipschitz w hw
  let g : ℝ → ℝ := fun τ ↦ V (φ τ x)
  have hg_deriv : ∀ τ ∈ Set.Icc a b, HasDerivAt g (⟪gradient V (φ τ x), w (φ τ x)⟫) τ := by
    intro τ hτ
    have hmemU : φ τ x ∈ U := hrU (horb τ hτ).1
    have hV_diff : DifferentiableAt ℝ V (φ τ x) :=
      (hV.differentiableOn one_ne_zero (φ τ x) hmemU).differentiableAt (hU.mem_nhds hmemU)
    have hg : HasFDerivAt V
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradient V (φ τ x))) (φ τ x) :=
      hV_diff.hasGradientAt
    have hcomp := hg.comp_hasDerivAt τ (TauCeti.hasDerivAt_flowOfLipschitz hw x τ)
    rw [InnerProductSpace.toDual_apply_apply] at hcomp
    exact hcomp
  have hg_cont : ContinuousOn (fun τ ↦ -g τ) (Set.Icc a b) :=
    fun τ hτ ↦ (hg_deriv τ hτ).neg.continuousAt.continuousWithinAt
  have hg_bound : ∀ τ ∈ interior (Set.Icc a b), c ≤ deriv (fun s ↦ -g s) τ := by
    intro τ hτ
    have hτ_mem : τ ∈ Set.Icc a b := interior_subset hτ
    change c ≤ deriv (-g) τ
    rw [(hg_deriv τ hτ_mem).neg.deriv]
    linarith [hdec (φ τ x) (horb τ hτ_mem)]
  have hmvt := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc a b) hg_cont
    (fun τ hτ ↦ (hg_deriv τ (interior_subset hτ)).neg.differentiableAt.differentiableWithinAt)
    hg_bound a (Set.left_mem_Icc.mpr hab) b (Set.right_mem_Icc.mpr hab) hab
  linarith

private lemma sublevel_short_time_mem
    {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : ContDiffOn ℝ 1 V U)
    {r r₁ μ c : ℝ} (hrU : Metric.closedBall 0 r ⊆ U)
    (hV_small : ∀ x ∈ Metric.closedBall 0 r₁, V x < μ)
    (hc : 0 < c) {w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {K : ℝ≥0}
    (hw : LipschitzWith K w)
    (hdec : ∀ x ∈ Metric.closedBall 0 r \ Metric.ball 0 r₁, ⟪gradient V x, w x⟫ ≤ -c)
    {y : EuclideanSpace ℝ (Fin n)} (hy_ball : y ∈ Metric.ball 0 r) (hy_le : V y ≤ μ) :
    ∃ δ > 0, ∀ s : ℝ, 0 < s → s < δ →
      TauCeti.flowOfLipschitz w hw s y ∈
        Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r ∩ V ⁻¹' Set.Iio μ := by
  let W := Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r ∩ V ⁻¹' Set.Iio μ
  have hV_cont : ContinuousOn V (Metric.closedBall 0 r) := hV.continuousOn.mono hrU
  have hW_open : IsOpen W :=
    (hV_cont.mono Metric.ball_subset_closedBall).isOpen_inter_preimage Metric.isOpen_ball isOpen_Iio
  let φ := TauCeti.flowOfLipschitz w hw
  have hφ0 : φ 0 y = y := Flow.map_zero_apply φ y
  rcases lt_or_eq_of_le hy_le with hy_lt | hy_eq
  · obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.mp hW_open y ⟨hy_ball, hy_lt⟩
    obtain ⟨δ, hδ, hδ_orb⟩ := Metric.tendsto_nhds_nhds.mp
      ((continuous_flow_const_point hw y).continuousAt (x := 0)) ε hε
    refine ⟨δ, hδ, fun s hs0 hsδ ↦ ?_⟩
    have hs_dist : dist s 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs0]
      exact hsδ
    have hball_s : dist (φ s y) (φ 0 y) < ε := hδ_orb hs_dist
    rw [hφ0] at hball_s
    exact hεW hball_s
  · have hy_ann : y ∈ Metric.ball 0 r \ Metric.closedBall 0 r₁ :=
      ⟨hy_ball, fun hcb ↦ by linarith [hV_small y hcb, hy_eq]⟩
    have hann_open :
        IsOpen (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r \ Metric.closedBall 0 r₁) :=
      Metric.isOpen_ball.sdiff Metric.isClosed_closedBall
    obtain ⟨ε, hε, hε_sub⟩ := Metric.isOpen_iff.mp hann_open y hy_ann
    obtain ⟨δ, hδ, hδ_orb⟩ := Metric.tendsto_nhds_nhds.mp
      ((continuous_flow_const_point hw y).continuousAt (x := 0)) ε hε
    refine ⟨δ, hδ, fun s hs0 hsδ ↦ ?_⟩
    have hsub : ∀ τ ∈ Set.Icc (0 : ℝ) s, φ τ y ∈ Metric.closedBall 0 r \ Metric.ball 0 r₁ := by
      intro τ hτ
      have hτ_dist : dist τ 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hτ.1]
        exact hτ.2.trans_lt hsδ
      have hball_τ : dist (φ τ y) (φ 0 y) < ε := hδ_orb hτ_dist
      rw [hφ0] at hball_τ
      have hmem : φ τ y ∈ Metric.ball 0 r \ Metric.closedBall 0 r₁ := hε_sub hball_τ
      exact ⟨Metric.ball_subset_closedBall (x := (0 : EuclideanSpace ℝ (Fin n))) hmem.1,
        fun hb ↦ hmem.2 (Metric.ball_subset_closedBall (x := (0 : EuclideanSpace ℝ (Fin n))) hb)⟩
    have hdec_step := lyapunov_strict_decrease_along_flow hU hV hrU hw hdec hs0.le hsub
    change V (φ s y) - V (φ 0 y) ≤ -c * (s - 0) at hdec_step
    rw [hφ0, hy_eq, sub_zero] at hdec_step
    have hVs_lt : V (φ s y) < μ := by
      have hpos_c : 0 < c * s := mul_pos hc hs0
      linarith
    have hs_dist : dist s 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs0]
      exact hsδ
    have hball_s : dist (φ s y) (φ 0 y) < ε := hδ_orb hs_dist
    rw [hφ0] at hball_s
    exact ⟨(hε_sub hball_s).1, hVs_lt⟩

private lemma sublevel_positively_invariant
    {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : ContDiffOn ℝ 1 V U)
    {r r₁ μ c : ℝ} (hrU : Metric.closedBall 0 r ⊆ U)
    (hV_small : ∀ x ∈ Metric.closedBall 0 r₁, V x < μ)
    (hV_sphere : ∀ x ∈ Metric.sphere 0 r, μ < V x)
    (hc : 0 < c) {w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {K : ℝ≥0}
    (hw : LipschitzWith K w)
    (hdec : ∀ x ∈ Metric.closedBall 0 r \ Metric.ball 0 r₁, ⟪gradient V x, w x⟫ ≤ -c) :
    let W := Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r ∩ V ⁻¹' Set.Iio μ
    (∀ x ∈ closure W, x ∈ Metric.ball 0 r ∧ V x ≤ μ) ∧
    (∀ x ∈ closure W, ∀ t : ℝ, 0 < t → TauCeti.flowOfLipschitz w hw t x ∈ W) := by
  intro W
  have hV_cont : ContinuousOn V (Metric.closedBall 0 r) := hV.continuousOn.mono hrU
  have hcl_sub_Iic : closure W ⊆ Metric.closedBall 0 r ∩ V ⁻¹' Set.Iic μ :=
    closure_minimal (fun y hy ↦ ⟨Metric.ball_subset_closedBall hy.1, le_of_lt hy.2⟩)
      (hV_cont.preimage_isClosed_of_isClosed Metric.isClosed_closedBall isClosed_Iic)
  have hcl_ball : ∀ x ∈ closure W, x ∈ Metric.ball 0 r ∧ V x ≤ μ := by
    intro x hx
    have hle : V x ≤ μ := (hcl_sub_Iic hx).2
    refine ⟨?_, hle⟩
    have hx_cb := (hcl_sub_Iic hx).1
    rw [Metric.mem_closedBall, dist_zero_right] at hx_cb
    rw [Metric.mem_ball, dist_zero_right]
    refine lt_of_le_of_ne hx_cb fun heq ↦ ?_
    have hsp : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) r := by
      simpa [Metric.mem_sphere, dist_zero_right] using heq
    linarith [hV_sphere x hsp]
  refine ⟨hcl_ball, fun x hx t ht ↦ ?_⟩
  let φ := TauCeti.flowOfLipschitz w hw
  have hW_open : IsOpen W :=
    (hV_cont.mono Metric.ball_subset_closedBall).isOpen_inter_preimage Metric.isOpen_ball isOpen_Iio
  by_contra hnotW
  obtain ⟨hx_ball, hx_le⟩ := hcl_ball x hx
  obtain ⟨δ₀, hδ₀, hδ₀_W⟩ :=
    sublevel_short_time_mem hU hV hrU hV_small hc hw hdec hx_ball hx_le
  let a : ℝ := min (t / 2) (δ₀ / 2)
  have ha_pos : 0 < a := lt_min (half_pos ht) (half_pos hδ₀)
  have ha_le : a ≤ t := (min_le_left _ _).trans (half_lt_self ht).le
  have ha_lt_δ₀ : a < δ₀ := (min_le_right _ _).trans_lt (half_lt_self hδ₀)
  let S : Set ℝ := {τ ∈ Set.Icc a t | φ τ x ∉ W}
  have hS_comp : IsCompact S :=
    isCompact_Icc.inter_right (hW_open.isClosed_compl.preimage (continuous_flow_const_point hw x))
  have hS_ne : S.Nonempty := ⟨t, ⟨ha_le, le_rfl⟩, hnotW⟩
  obtain ⟨t₀, ht₀_mem, ht₀_min⟩ := hS_comp.exists_isMinOn hS_ne continuousOn_id
  have ht₀_pos : 0 < t₀ := ha_pos.trans_le ht₀_mem.1.1
  have hleft : ∀ τ ∈ Set.Ioo (0 : ℝ) t₀, φ τ x ∈ W := by
    intro τ ⟨hτ0, hτ1⟩
    rcases lt_or_ge τ a with hτa | hτa
    · exact hδ₀_W τ hτ0 (hτa.trans ha_lt_δ₀)
    · by_contra hτW
      exact not_lt_of_ge (ht₀_min ⟨⟨hτa, (hτ1.trans_le ht₀_mem.1.2).le⟩, hτW⟩) hτ1
  have ht₀_cl : φ t₀ x ∈ closure W := by
    have hseq : Filter.Tendsto (fun k : ℕ ↦ t₀ - t₀ / ((k : ℝ) + 2)) Filter.atTop (nhds t₀) := by
      have h0 : Filter.Tendsto (fun k : ℕ ↦ t₀ / ((k : ℝ) + 2)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.sub h0
    refine mem_closure_of_tendsto ((continuous_flow_const_point hw x).tendsto t₀ |>.comp hseq) ?_
    filter_upwards with k
    have hk_pos : 0 < t₀ / ((k : ℝ) + 2) := div_pos ht₀_pos (by positivity)
    have hk_lt : t₀ / ((k : ℝ) + 2) < t₀ := div_lt_self ht₀_pos (by linarith)
    exact hleft _ ⟨sub_pos.mpr hk_lt, sub_lt_self t₀ hk_pos⟩
  obtain ⟨ht₀_ball, ht₀_le⟩ := hcl_ball (φ t₀ x) ht₀_cl
  have ht₀_eq : V (φ t₀ x) = μ := by
    refine le_antisymm ht₀_le (le_of_not_gt fun hlt ↦ ht₀_mem.2 ⟨ht₀_ball, hlt⟩)
  have ht₀_ann : φ t₀ x ∈ Metric.ball 0 r \ Metric.closedBall 0 r₁ :=
    ⟨ht₀_ball, fun hcb ↦ by linarith [hV_small (φ t₀ x) hcb, ht₀_eq]⟩
  have hann_open : IsOpen (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r \ Metric.closedBall 0 r₁) :=
    Metric.isOpen_ball.sdiff Metric.isClosed_closedBall
  obtain ⟨ε, hε, hε_sub⟩ := Metric.isOpen_iff.mp hann_open (φ t₀ x) ht₀_ann
  obtain ⟨δ, hδ, hδ_orb⟩ := Metric.tendsto_nhds_nhds.mp
    ((continuous_flow_const_point hw x).continuousAt (x := t₀)) ε hε
  let τ := max (t₀ / 2) (t₀ - δ / 2)
  have hτ_pos : 0 < τ := lt_max_of_lt_left (half_pos ht₀_pos)
  have hτ_lt : τ < t₀ := max_lt (half_lt_self ht₀_pos) (by linarith)
  have hsub : ∀ s ∈ Set.Icc τ t₀, φ s x ∈ Metric.closedBall 0 r \ Metric.ball 0 r₁ := by
    intro s hs
    have hs_dist : dist s t₀ < δ := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.2), neg_sub]
      linarith [hs.1, le_max_right (t₀ / 2) (t₀ - δ / 2)]
    have hmem := hε_sub (hδ_orb hs_dist)
    exact ⟨Metric.ball_subset_closedBall (x := (0 : EuclideanSpace ℝ (Fin n))) hmem.1,
      fun hb ↦ hmem.2 (Metric.ball_subset_closedBall (x := (0 : EuclideanSpace ℝ (Fin n))) hb)⟩
  have hdec_step := lyapunov_strict_decrease_along_flow hU hV hrU hw hdec hτ_lt.le hsub
  change V (φ t₀ x) - V (φ τ x) ≤ -c * (t₀ - τ) at hdec_step
  change V (φ t₀ x) = μ at ht₀_eq
  have hVτ_lt : V (φ τ x) < μ := (hleft τ ⟨hτ_pos, hτ_lt⟩).2
  have hpos_c : 0 < c * (t₀ - τ) := mul_pos hc (sub_pos.mpr hτ_lt)
  linarith

private lemma exists_smoothMap_real_abs_sub_lt
    {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContinuousOn f K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ⊤ q ∧ ∀ x ∈ K, |q x - f x| < δ := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let coord : Fin n → C(K, ℝ) := fun i ↦
    ⟨fun x : K ↦ x.1 i,
      (PiLp.continuous_apply (p := 2) (β := fun _ ↦ ℝ) i).comp continuous_subtype_val⟩
  let S : Subalgebra ℝ C(K, ℝ) := Algebra.adjoin ℝ (Set.range coord)
  have hsep : S.SeparatesPoints := by
    intro x y hxy
    have hxy' : x.1 ≠ y.1 := Subtype.coe_ne_coe.mpr hxy
    have hcoord : ∃ i : Fin n, x.1 i ≠ y.1 i := by
      by_contra h
      push Not at h
      exact hxy' (PiLp.ext h)
    obtain ⟨i, hi⟩ := hcoord
    exact ⟨coord i, ⟨coord i, Algebra.subset_adjoin ⟨i, rfl⟩, rfl⟩, hi⟩
  let fK : C(K, ℝ) := ⟨fun x : K ↦ f x.1, hf.domRestrict⟩
  have hcl : S.topologicalClosure = ⊤ :=
    ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints S hsep
  have hf_mem : fK ∈ S.topologicalClosure := by rw [hcl]; simp
  obtain ⟨g, hgS, hg_dist⟩ := Metric.mem_closure_iff.mp hf_mem δ hδ
  have hex : ∀ h : C(K, ℝ), h ∈ S →
      ∃ q : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ⊤ q ∧ ∀ x : K, q x.1 = h x := by
    intro h hh
    refine Algebra.adjoin_induction (s := Set.range coord)
      (p := fun h _ ↦
        ∃ q : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ⊤ q ∧ ∀ x : K, q x.1 = h x)
      ?_ ?_ ?_ ?_ hh
    · rintro _ ⟨i, rfl⟩
      exact ⟨EuclideanSpace.proj (𝕜 := ℝ) i, (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff,
        fun _ ↦ rfl⟩
    · intro r
      exact ⟨fun _ ↦ r, contDiff_const, fun _ ↦ by simp⟩
    · rintro h₁ h₂ _ _ ⟨q₁, hq₁, heq₁⟩ ⟨q₂, hq₂, heq₂⟩
      exact ⟨fun x ↦ q₁ x + q₂ x, hq₁.add hq₂, fun x ↦ by simp [heq₁ x, heq₂ x]⟩
    · rintro h₁ h₂ _ _ ⟨q₁, hq₁, heq₁⟩ ⟨q₂, hq₂, heq₂⟩
      exact ⟨fun x ↦ q₁ x * q₂ x, hq₁.mul hq₂, fun x ↦ by simp [heq₁ x, heq₂ x]⟩
  obtain ⟨q, hq_cd, hq_eq⟩ := hex g hgS
  refine ⟨q, hq_cd, fun x hx ↦ ?_⟩
  have hdist_pt := (ContinuousMap.dist_lt_iff hδ).mp (dist_comm fK g ▸ hg_dist) ⟨x, hx⟩
  rw [Real.dist_eq, ← hq_eq ⟨x, hx⟩] at hdist_pt
  exact hdist_pt

private lemma exists_smoothMap_norm_sub_lt
    {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ContinuousOn f K) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      ContDiff ℝ ⊤ p ∧ ∀ x ∈ K, ‖p x - f x‖ < ε := by
  let δ : ℝ := ε / ((n : ℝ) + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hcoord : ∀ i : Fin n, ∃ q : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ⊤ q ∧ ∀ x ∈ K, |q x - f x i| < δ := by
    intro i
    have hfi : ContinuousOn (fun x ↦ f x i) K :=
      (PiLp.continuous_apply (p := 2) (β := fun _ ↦ ℝ) i).comp_continuousOn hf
    exact exists_smoothMap_real_abs_sub_lt hK hfi hδ
  choose q hq_cd hq_approx using hcoord
  refine ⟨fun x ↦ WithLp.toLp 2 (fun i ↦ q i x), contDiff_piLp' 2 fun i ↦ hq_cd i,
    fun x hx ↦ ?_⟩
  have hsq_lt : ‖WithLp.toLp 2 (fun i ↦ q i x) - f x‖ ^ 2 < ε ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      ∑ i : Fin n, ‖(WithLp.toLp 2 (fun i ↦ q i x) - f x) i‖ ^ 2
        = ∑ i : Fin n, |q i x - f x i| ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [Real.norm_eq_abs]
      _ ≤ ∑ _i : Fin n, δ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hi := hq_approx i x hx
          nlinarith [abs_nonneg (q i x - f x i)]
      _ = (n : ℝ) * δ ^ 2 := by simp
      _ < ε ^ 2 := by
          dsimp only [δ]
          have hn1 : 0 < (n : ℝ) + 1 := by positivity
          have hnum : (n : ℝ) < ((n : ℝ) + 1) ^ 2 := by nlinarith
          have hdiv : (n : ℝ) / ((n : ℝ) + 1) ^ 2 < 1 := (div_lt_one (sq_pos_of_pos hn1)).mpr hnum
          calc
            (n : ℝ) * (ε / ((n : ℝ) + 1)) ^ 2
              = ((n : ℝ) / ((n : ℝ) + 1) ^ 2) * ε ^ 2 := by rw [div_pow]; ring
            _ < 1 * ε ^ 2 := mul_lt_mul_of_pos_right hdiv (sq_pos_of_pos hε)
            _ = ε ^ 2 := one_mul _
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq_lt

/-- **$C^1$ Gradient Index Theorem**: if $V : \mathbb{R}^n \to \mathbb{R}$ is $C^1$ on an open
neighborhood $U$ of $\overline{B_r(0)}$ ($r > 0$), attains a strict local minimum $V(0) = 0$ with
$V(x) > 0$ for all $x \in U \setminus \{0\}$, and has no critical points in
$\overline{B_r(0)} \setminus \{0\}$, then $\deg(\nabla V, B_r(0), 0) = 1$. -/
theorem brouwerDegree_gradient_eq_one_of_contDiffOn_one_of_strictLocalMin
    {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : ContDiffOn ℝ 1 V U)
    {r : ℝ} (hr : 0 < r) (hrU : Metric.closedBall 0 r ⊆ U)
    (hV0 : V 0 = 0) (hVpos : ∀ x ∈ U, x ≠ 0 → 0 < V x)
    (hgrad : ∀ x ∈ Metric.closedBall 0 r, x ≠ 0 → gradient V x ≠ 0) :
    TauCeti.brouwerDegree (gradient V) (Metric.ball 0 r) 0 = 1 := by
  cases n with
  | zero =>
    have heq : Set.EqOn (gradient V) id (Metric.ball (0 : EuclideanSpace ℝ (Fin 0)) r) := by
      intro x _; exact Subsingleton.elim _ _
    rw [TauCeti.brouwerDegree_congr_on heq]
    exact TauCeti.brouwerDegree_id_of_mem Metric.isOpen_ball (Metric.mem_ball_self hr)
  | succ m =>
    let E := EuclideanSpace ℝ (Fin (m + 1))
    have hV_cont : ContinuousOn V (Metric.closedBall 0 r) := hV.continuousOn.mono hrU
    have hVpos_cb : ∀ x ∈ Metric.closedBall 0 r, x ≠ 0 → 0 < V x :=
      fun x hx hx0 ↦ hVpos x (hrU hx) hx0
    obtain ⟨r₁, μ, hr₁, hr₁r, hμ_pos, hV_r₁, hV_sp⟩ :=
      exists_sublevel_separation hr hV_cont hV0 hVpos_cb
    obtain ⟨r₂, μ₁, hr₂, hr₂r₁, _, hV_r₂, hV_sp₁⟩ :=
      exists_sublevel_separation hr₁ (hV_cont.mono (Metric.closedBall_subset_closedBall hr₁r.le))
        hV0 (fun x hx hx0 ↦ hVpos_cb x (Metric.closedBall_subset_closedBall hr₁r.le hx) hx0)
    have hsingle : ‖EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)‖ = 1 := by
      rw [EuclideanSpace.single, PiLp.norm_single, norm_one]
    have hμ₁_lt_μ : μ₁ < μ := by
      let y₁ : E := r₁ • EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)
      have hy₁_sp : y₁ ∈ Metric.sphere (0 : E) r₁ := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg hr₁.le,
          hsingle, mul_one]
      exact (hV_sp₁ y₁ hy₁_sp).trans (hV_r₁ y₁ (Metric.sphere_subset_closedBall hy₁_sp))
    let A : Set E := Metric.closedBall 0 r \ Metric.ball 0 r₂
    have hA_comp : IsCompact A := (isCompact_closedBall (0 : E) r).diff Metric.isOpen_ball
    have hA_ne : A.Nonempty := by
      refine ⟨r • EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ), ?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hr.le,
          hsingle, mul_one]
      · rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hr.le,
          hsingle, mul_one, not_lt]
        linarith [hr₂r₁.trans hr₁r]
    have hgrad_cont : ContinuousOn (gradient V) (Metric.closedBall 0 r) :=
      (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
        ((hV.continuousOn_fderiv_of_isOpen hU le_rfl).mono hrU)
    obtain ⟨y_min, hy_min_mem, hy_min⟩ := hA_comp.exists_isMinOn hA_ne
      (continuous_norm.comp_continuousOn (hgrad_cont.mono Set.sdiff_subset))
    have hy_min_ne : y_min ≠ 0 := by
      intro h0; subst h0; simp [A, Metric.mem_ball, hr₂] at hy_min_mem
    let c : ℝ := ‖gradient V y_min‖
    have hc_pos : 0 < c := norm_pos_iff.mpr (hgrad y_min hy_min_mem.1 hy_min_ne)
    obtain ⟨p, hp_cd, hp_approx⟩ := exists_smoothMap_norm_sub_lt
      (isCompact_closedBall (0 : E) r) hgrad_cont (half_pos hc_pos)
    have hdec_p : ∀ x ∈ A, ⟪gradient V x, -p x⟫ ≤ -(c ^ 2 / 2) := by
      intro x hxA
      have hgx_ge : c ≤ ‖gradient V x‖ := hy_min hxA
      have hpx_lt : ‖p x - gradient V x‖ < c / 2 := hp_approx x hxA.1
      have hdecomp : ⟪gradient V x, -p x⟫ =
          -‖gradient V x‖ ^ 2 - ⟪gradient V x, p x - gradient V x⟫ := by
        rw [inner_neg_right, inner_sub_right, real_inner_self_eq_norm_sq]
        ring
      have hcs : -⟪gradient V x, p x - gradient V x⟫ ≤ ‖gradient V x‖ * ‖p x - gradient V x‖ :=
        (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
      have hprod : ‖gradient V x‖ * ‖p x - gradient V x‖ ≤ ‖gradient V x‖ * (c / 2) :=
        mul_le_mul_of_nonneg_left hpx_lt.le (norm_nonneg _)
      nlinarith
    obtain ⟨K, w, hw_lip, hw_eq⟩ := exists_lipschitzExtension_closedBall isOpen_univ
      (hp_cd.neg.of_le le_top).contDiffOn hr (Set.subset_univ _)
    have hw_eq' : ∀ x ∈ Metric.closedBall 0 r, w x = -p x := fun x hx ↦ hw_eq hx
    have hdec_w : ∀ x ∈ A, ⟪gradient V x, w x⟫ ≤ -(c ^ 2 / 2) := by
      intro x hxA
      rw [hw_eq' x hxA.1]
      exact hdec_p x hxA
    let W : Set E := Metric.ball 0 r ∩ V ⁻¹' Set.Iio μ
    let W₁ : Set E := Metric.ball 0 r₁ ∩ V ⁻¹' Set.Iio μ₁
    have hW_open : IsOpen W :=
      (hV_cont.mono Metric.ball_subset_closedBall).isOpen_inter_preimage
        Metric.isOpen_ball isOpen_Iio
    have hW₁_open : IsOpen W₁ :=
      (hV_cont.mono (Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall hr₁r.le))).isOpen_inter_preimage
        Metric.isOpen_ball isOpen_Iio
    have hdec_w₁ : ∀ x ∈ Metric.closedBall 0 r₁ \ Metric.ball 0 r₂,
        ⟪gradient V x, w x⟫ ≤ -(c ^ 2 / 2) :=
      fun x hx ↦ hdec_w x ⟨Metric.closedBall_subset_closedBall hr₁r.le hx.1, hx.2⟩
    obtain ⟨hclW, hinvW⟩ := sublevel_positively_invariant hU hV hrU hV_r₁ hV_sp
      (by positivity) hw_lip
      fun x hx ↦ hdec_w x ⟨hx.1, fun hb ↦ hx.2 (Metric.ball_subset_ball hr₂r₁.le hb)⟩
    obtain ⟨_, hinvW₁⟩ := sublevel_positively_invariant hU hV
      ((Metric.closedBall_subset_closedBall hr₁r.le).trans hrU) hV_r₂ hV_sp₁
      (by positivity) hw_lip hdec_w₁
    let φ := TauCeti.flowOfLipschitz w hw_lip
    let T : ℝ := μ / (c ^ 2 / 2) + 1
    have hT_pos : 0 < T := by positivity
    have hφT_in_W₁ : ∀ x ∈ closure W, φ T x ∈ W₁ := by
      intro x hx
      have hnot_all_A : ¬ ∀ τ ∈ Set.Icc (0 : ℝ) T, φ τ x ∈ A := by
        intro hall
        have hdecT := lyapunov_strict_decrease_along_flow hU hV hrU hw_lip hdec_w hT_pos.le hall
        have hVT_ge : 0 ≤ V (φ T x) := by
          rcases eq_or_ne (φ T x) 0 with h0 | hne
          · rw [h0, hV0]
          · exact (hVpos_cb (φ T x) (hall T ⟨hT_pos.le, le_rfl⟩).1 hne).le
        have hx_le : V x ≤ μ := (hclW x hx).2
        have hcalc : (c ^ 2 / 2) * T > μ := by
          dsimp only [T]
          have hc2 : 0 < c ^ 2 / 2 := by positivity
          calc (c ^ 2 / 2) * (μ / (c ^ 2 / 2) + 1) = μ + c ^ 2 / 2 := by field_simp [hc2.ne']
            _ > μ := by linarith
        have hφ0 : φ 0 x = x := Flow.map_zero_apply φ x
        rw [hφ0] at hdecT
        linarith
      push Not at hnot_all_A
      obtain ⟨t₀, ht₀_mem, ht₀_notA⟩ := hnot_all_A
      have ht₀_ball_r : φ t₀ x ∈ Metric.ball 0 r := by
        rcases eq_or_lt_of_le ht₀_mem.1 with rfl | ht₀_pos
        · simpa [φ] using (hclW x hx).1
        · exact (hinvW x hx t₀ ht₀_pos).1
      have ht₀_ball_r₂ : φ t₀ x ∈ Metric.ball 0 r₂ := by
        by_contra hnot
        exact ht₀_notA ⟨Metric.ball_subset_closedBall ht₀_ball_r, hnot⟩
      have ht₀_in_W₁ : φ t₀ x ∈ W₁ :=
        ⟨Metric.ball_subset_ball hr₂r₁.le ht₀_ball_r₂,
          hV_r₂ (φ t₀ x) (Metric.ball_subset_closedBall ht₀_ball_r₂)⟩
      rcases eq_or_lt_of_le ht₀_mem.2 with rfl | ht₀_lt
      · exact ht₀_in_W₁
      · have hsplit : φ T x = φ (T - t₀) (φ t₀ x) := by
          rw [← Flow.map_add, sub_add_cancel]
        rw [hsplit]
        exact hinvW₁ (φ t₀ x) (subset_closure ht₀_in_W₁) (T - t₀) (sub_pos.mpr ht₀_lt)
    have hdeg_grad_p :
        TauCeti.brouwerDegree (gradient V) (Metric.ball 0 r) 0 =
          TauCeti.brouwerDegree p (Metric.ball 0 r) 0 := by
      refine TauCeti.brouwerDegree_eq_of_norm_sub_lt Metric.isOpen_ball Metric.isBounded_ball
        (hgrad_cont.mono Metric.closure_ball_subset_closedBall)
        hp_cd.continuous.continuousOn fun x hx ↦ ?_
      rw [Metric.isOpen_ball.frontier_eq, closure_ball 0 hr.ne'] at hx
      have hx_ge : c ≤ ‖gradient V x‖ := hy_min
        ⟨hx.1, fun hb ↦ hx.2 (Metric.ball_subset_ball (hr₂r₁.trans hr₁r).le hb)⟩
      rw [sub_zero]
      exact (hp_approx x hx.1).trans_le (by linarith)
    have hdeg_p_W :
        TauCeti.brouwerDegree p (Metric.ball 0 r) 0 = TauCeti.brouwerDegree p W 0 := by
      refine (TauCeti.brouwerDegree_subset_of_zeros_subset hW_open Metric.isOpen_ball
        Set.inter_subset_left Metric.isBounded_ball hp_cd.continuous.continuousOn
        fun x hx hpx ↦ ?_).symm
      rw [closure_ball 0 hr.ne'] at hx
      by_contra hxW
      have hxA : x ∈ A :=
        ⟨hx, fun hbr₂ ↦ hxW ⟨Metric.ball_subset_ball (hr₂r₁.trans hr₁r).le hbr₂,
          (hV_r₂ x (Metric.ball_subset_closedBall hbr₂)).trans hμ₁_lt_μ⟩⟩
      have hx_ge : c ≤ ‖gradient V x‖ := hy_min hxA
      have hlt := hp_approx x hx
      rw [hpx, zero_sub, norm_neg] at hlt
      linarith
    let H : ℝ × E → E := fun sx ↦ ∫ θ in (0 : ℝ)..1, -w (φ (sx.1 * T * θ) sx.2)
    have hH_cont : ContinuousOn H (Set.Icc (0 : ℝ) 1 ×ˢ closure W) := by
      have hcont := (continuousOn_flowIntegralHomotopy hw_lip T (closure W)).neg
      convert hcont using 1
      ext ⟨s, x⟩ i
      dsimp only [H]
      rw [Pi.neg_apply, intervalIntegral.integral_neg]
    have hH0 : ∀ x ∈ closure W, H (0, x) = p x := by
      intro x hx
      dsimp only [H]
      rw [intervalIntegral.integral_neg, flowIntegralHomotopy_zero hw_lip T x,
        hw_eq' x (Metric.ball_subset_closedBall (hclW x hx).1), neg_neg]
    have hH1 : ∀ x ∈ closure W, H (1, x) = T⁻¹ • (x - φ T x) := by
      intro x _
      dsimp only [H]
      rw [intervalIntegral.integral_neg, flowIntegralHomotopy_pos hw_lip zero_lt_one hT_pos x,
        one_mul, ← smul_neg, neg_sub]
    have hH_fr : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ frontier W, H (s, x) ≠ 0 := by
      intro s hs x hx
      rw [hW_open.frontier_eq] at hx
      have hx_eq : V x = μ := le_antisymm (hclW x hx.1).2
        (le_of_not_gt fun hlt ↦ hx.2 ⟨(hclW x hx.1).1, hlt⟩)
      rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
      · rw [hH0 x hx.1]
        have hxA : x ∈ A := ⟨Metric.ball_subset_closedBall (hclW x hx.1).1, fun hbr₂ ↦ by
          have : V x < μ := (hV_r₂ x (Metric.ball_subset_closedBall hbr₂)).trans hμ₁_lt_μ
          linarith⟩
        intro hpx
        have hlt := hp_approx x hxA.1
        rw [hpx, zero_sub, norm_neg] at hlt
        have hy := hy_min hxA
        simp only [Set.mem_ofPred_eq, Function.comp_apply] at hy
        dsimp only [c] at hlt hc_pos
        linarith
      · dsimp only [H]
        rw [intervalIntegral.integral_neg, flowIntegralHomotopy_pos hw_lip hs_pos hT_pos x,
          neg_ne_zero, ne_eq, smul_eq_zero, sub_eq_zero]
        rintro (hinv | heq)
        · exact inv_ne_zero (mul_pos hs_pos hT_pos).ne' hinv
        · have hV_lt : V (φ (s * T) x) < μ := (hinvW x hx.1 (s * T) (mul_pos hs_pos hT_pos)).2
          rw [heq, hx_eq] at hV_lt
          exact lt_irrefl μ hV_lt
    have hdeg_p_scaled :
        TauCeti.brouwerDegree p W 0 =
          TauCeti.brouwerDegree (fun x ↦ T⁻¹ • (x - φ T x)) W 0 := by
      have hhom := TauCeti.brouwerDegree_eq_of_homotopyOn hW_open
        (Metric.isBounded_ball.subset Set.inter_subset_left) hH_cont hH_fr
      rw [TauCeti.brouwerDegree_congr_on (fun x hx ↦ hH0 x (subset_closure hx)),
        TauCeti.brouwerDegree_congr_on (fun x hx ↦ hH1 x (subset_closure hx))] at hhom
      exact hhom
    have hdeg_scaled_id :
        TauCeti.brouwerDegree (fun x ↦ T⁻¹ • (x - φ T x)) W 0 =
          TauCeti.brouwerDegree (fun x ↦ x - φ T x) W 0 := by
      refine TauCeti.brouwerDegree_eq_of_segment_ne hW_open
        (Metric.isBounded_ball.subset Set.inter_subset_left)
        (ContinuousOn.smul (f := fun _ : E ↦ T⁻¹) (g := fun x : E ↦ x - φ T x)
          continuousOn_const
          (continuousOn_id.sub (continuous_flow_const_time hw_lip T).continuousOn))
        (continuousOn_id.sub (continuous_flow_const_time hw_lip T).continuousOn)
        fun t ht x hx heq ↦ ?_
      have hcomb : (1 - t) • (T⁻¹ • (x - φ T x)) + t • (x - φ T x) =
          ((1 - t) * T⁻¹ + t) • (x - φ T x) := by module
      rw [hcomb, smul_eq_zero, sub_eq_zero] at heq
      rcases heq with hcoeff | hfix
      · have hpos : 0 < (1 - t) * T⁻¹ + t := by
          rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
          · simp [inv_pos.mpr hT_pos]
          · linarith [mul_nonneg (sub_nonneg.mpr ht.2) (inv_nonneg.mpr hT_pos.le)]
        exact hpos.ne' hcoeff
      · have hxW₁ : φ T x ∈ W₁ := hφT_in_W₁ x (frontier_subset_closure hx)
        rw [hW_open.frontier_eq] at hx
        have hW₁_sub_W : W₁ ⊆ W :=
          fun y hy ↦ ⟨Metric.ball_subset_ball hr₁r.le hy.1, hy.2.trans hμ₁_lt_μ⟩
        exact hx.2 (hW₁_sub_W (hfix ▸ hxW₁))
    have hdeg_W_W₁ :
        TauCeti.brouwerDegree (fun x ↦ x - φ T x) W 0 =
          TauCeti.brouwerDegree (fun x ↦ x - φ T x) W₁ 0 := by
      refine (TauCeti.brouwerDegree_subset_of_zeros_subset hW₁_open hW_open
        (fun y hy ↦ ⟨Metric.ball_subset_ball hr₁r.le hy.1, hy.2.trans hμ₁_lt_μ⟩)
        (Metric.isBounded_ball.subset Set.inter_subset_left)
        (continuousOn_id.sub (continuous_flow_const_time hw_lip T).continuousOn)
        fun x hx hfix ↦ ?_).symm
      have hfix' : x - φ T x = 0 := hfix
      rw [sub_eq_zero] at hfix'
      rw [hfix']
      exact hφT_in_W₁ x hx
    have hdeg_W₁_ball :
        TauCeti.brouwerDegree (fun x ↦ x - φ T x) W₁ 0 =
          TauCeti.brouwerDegree (fun x ↦ x - φ T x) (Metric.ball 0 r₁) 0 := by
      refine TauCeti.brouwerDegree_subset_of_zeros_subset hW₁_open Metric.isOpen_ball
        Set.inter_subset_left Metric.isBounded_ball
        (continuousOn_id.sub (continuous_flow_const_time hw_lip T).continuousOn)
        fun x hx hfix ↦ ?_
      rw [closure_ball 0 hr₁.ne'] at hx
      have hfix' : x - φ T x = 0 := hfix
      rw [sub_eq_zero] at hfix'
      have hx_clW : x ∈ closure W := subset_closure
        ⟨Metric.closedBall_subset_ball hr₁r hx, hV_r₁ x hx⟩
      rw [hfix']
      exact hφT_in_W₁ x hx_clW
    have hdeg_ball_one :
        TauCeti.brouwerDegree (fun x ↦ x - φ T x) (Metric.ball 0 r₁) 0 = 1 := by
      refine TauCeti.brouwerDegree_sub_eq_one_of_norm_lt hr₁
        (continuous_flow_const_time hw_lip T).continuousOn
        fun x hx ↦ ?_
      have hx_clW : x ∈ closure W := subset_closure
        ⟨Metric.closedBall_subset_ball hr₁r (Metric.sphere_subset_closedBall hx),
          hV_r₁ x (Metric.sphere_subset_closedBall hx)⟩
      simpa [Metric.mem_ball, dist_zero_right] using (hφT_in_W₁ x hx_clW).1
    rw [hdeg_grad_p, hdeg_p_W, hdeg_p_scaled, hdeg_scaled_id, hdeg_W_W₁, hdeg_W₁_ball,
      hdeg_ball_one]

end GradientIndexTheorem

end Papers.arxiv_2602_19334

end
