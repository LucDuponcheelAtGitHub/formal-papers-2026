module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zeyi Xu and Long Chen, "Adaptive Accelerated Gradient Descent Methods for Convex Optimization",
arXiv:2601.19013v2 (2026-02-08), https://arxiv.org/abs/2601.19013. Original paper copyright (c) 2026
Zeyi Xu and Long Chen, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2601_19013.PerturbedDescent
public import Papers.arxiv_2601_19013.AcceleratedIdentity
public import Papers.arxiv_2601_19013.OuterSchedule

/-!
# Composite Adaptive Accelerated Gradient Descent (`A²GD`)

Formalization of Appendix C (Algorithm 3 and Theorem 4.7) of Zeyi Xu and Long Chen,
*Adaptive Accelerated Gradient Descent Methods for Convex Optimization* (`arXiv:2601.19013v2`,
2026-02-08), together with an executable composite inner-stage solver.

## Main declarations

- **Composite strong-convexity subgradient Bregman bound**:
  `half_mul_norm_sub_sq_le_bregman_add_subgradBregman`.
- **Composite perturbations and one-step Lyapunov bounds**: `compA2gdRadiusSq`,
  `compA2gdRadiusSqPos`, `compA2gdPerturbOne`, `compA2gdPerturbTwo`,
  `compA2gdPerturbTwo_nonpos_of_radiusSq_nonpos`, `compA2gdStepPerturb`,
  `compositeLyapunov_step_convex_le`, `compositeLyapunov_step_strongConvex_le`,
  `compositeLyapunov_step_strongConvex_of_eps_le`.
- **Single-stage and multi-stage composite convergence**: `compA2gdStepCond`, `compA2gdStageCond`,
  `compA2gd_single_inner_iter_conv`, `compA2gd_single_inner_iter_conv_fixed_mu`,
  `compA2gd_convex_sublinear_rate_general`, `compA2gd_convex_sublinear_rate`,
  `compA2gd_convex_complexity_sqrt_inv_tol`, `compA2gd_strongly_convex_linear_rate`,
  `compA2gd_strongly_convex_multistage_complexity`.
- **Executable composite inner stage**: `CompA2gdState`, `compA2gdBacktrackStep`,
  `compA2gdBacktrackIter`, `compA2gdBacktrack`, `compA2gdInnerStep`, `compA2gdInnerRun`,
  `compA2gdInnerRun_invariants`.

## Source correspondence

- `appendix_AGD_identity.tex`: Algorithm 3 (`CompA2gdState`,
  `compA2gdBacktrack`, `compA2gdInnerStep`, `compA2gdInnerRun`) and Appendix C
  Theorem 4.7 (`compA2gd_single_inner_iter_conv`,
  `compA2gd_convex_sublinear_rate_general`, `compA2gd_convex_sublinear_rate`,
  `compA2gd_convex_complexity_sqrt_inv_tol`, `compA2gd_strongly_convex_linear_rate`,
  `compA2gd_strongly_convex_multistage_complexity`).

## Formalization Notes

- In Theorem 4.7 (part 1), the normalized `(R ^ 2 + 1)` numerator
  requires `1 ≤ s` and `1 ≤ E₀` (`compA2gd_convex_sublinear_rate`); for general `s ≥ 0` and
  `E₀ ≥ 0`, the scale-invariant bound with numerator `2 * R ^ 2 + E₀ / ε₀` holds
  (`compA2gd_convex_sublinear_rate_general`). Both parts explicitly state the `m₀` stage-budget
  lower bound, and `compA2gd_strongly_convex_multistage_complexity` assumes `μ ≤ ε₀` for
  pre-terminal halving.
- In the strongly convex regime, the effective squared radius is clamped to `compA2gdRadiusSqPos`.
- The executable helper `compA2gdBacktrackStep` uses `compA2gdRadiusSq ε cur.2 R` and
  `max ε (cur.2 / 2)` for finite termination, and `compA2gdInnerStep` keeps `(used.1, used.2)`;
  none of the main convergence theorems depend on these helpers. See `ErrataWitnesses` and
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2601_19013

open Set Optimization
open scoped InnerProductSpace NNReal Topology

/-! ### 1. Composite strong-convexity subgradient Bregman lower bound -/

section CompositeSubgradBregman

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Composite strong-convexity Bregman lower bound on any real inner product space. -/
theorem half_mul_norm_sub_sq_le_bregman_add_subgradBregman {μ : ℝ} {h g : E → ℝ} {gh : E → E}
    {x q : E} (hfg : StrongConvexOn univ μ (fun z ↦ h z + g z))
    (hh : HasFDerivAt h (innerSL ℝ (gh x)) x) (hq : q ∈ hilbertSubdiff g x) (y : E) :
    (μ / 2) * ‖y - x‖ ^ 2 ≤ bregmanDivergence h y x + subgradBregmanDiv g q y x := by
  let φ : ℝ → ℝ := fun t ↦ h (x + t • (y - x))
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
  have hh0 : HasFDerivAt h (innerSL ℝ (gh x)) (x + (0 : ℝ) • (y - x)) := by
    rwa [zero_smul, add_zero]
  have hφ : HasDerivAt φ ⟪gh x, y - x⟫_ℝ 0 := by
    simpa only [Function.comp_def, innerSL_apply_apply] using hh0.comp_hasDerivAt (0 : ℝ) hline
  have ht_slope : Filter.Tendsto (fun t : ℝ ↦ t⁻¹ * (φ t - φ 0)) (𝓝[>] 0)
      (𝓝 ⟪gh x, y - x⟫_ℝ) := by
    simpa only [zero_add, smul_eq_mul] using hφ.tendsto_slope_zero_right
  have ht_lin : Filter.Tendsto (fun t : ℝ ↦ (μ / 2) * (1 - t) * ‖y - x‖ ^ 2) (𝓝[>] 0)
      (𝓝 ((μ / 2) * ‖y - x‖ ^ 2)) := by
    have hc : Continuous (fun t : ℝ ↦ (μ / 2) * (1 - t) * ‖y - x‖ ^ 2) := by fun_prop
    simpa only [sub_zero, mul_one] using
      (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, (μ / 2) * (1 - t) * ‖y - x‖ ^ 2 + t⁻¹ * (φ t - φ 0) ≤
      h y - h x + g y - g x - ⟪q, y - x⟫_ℝ := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
    have hxt : (1 - t) • x + t • y = x + t • (y - x) := by module
    have hsc := hfg.2 (mem_univ x) (mem_univ y) (by linarith : 0 ≤ 1 - t) ht0.le (by ring)
    simp only [smul_eq_mul, hxt, norm_sub_rev x y] at hsc
    have hsub := mem_hilbertSubdiff_iff.mp hq (x + t • (y - x))
    rw [add_sub_cancel_left, real_inner_smul_right] at hsub
    have hcomb : t * ((μ / 2) * (1 - t) * ‖y - x‖ ^ 2) + (φ t - φ 0) ≤
        t * (h y - h x + g y - g x - ⟪q, y - x⟫_ℝ) := by
      dsimp only [φ]; rw [zero_smul, add_zero]; linarith
    have hm := mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr ht0.le)
    simp only [mul_add, ← mul_assoc, inv_mul_cancel₀ ht0.ne', one_mul] at hm
    exact hm
  have hlim := le_of_tendsto (ht_lin.add ht_slope) hev
  rw [bregmanDivergence_eq_inner hh y, subgradBregmanDiv_def]; linarith

end CompositeSubgradBregman

/-! ### 2. Composite perturbation definitions -/

section CompositePerturbations

/-- Effective squared radius `(1 - μ / μ_k) * R ^ 2`. -/
noncomputable def compA2gdRadiusSq (μ μ_k R : ℝ) : ℝ := (1 - μ / μ_k) * R ^ 2
theorem compA2gdRadiusSq_def (μ μ_k : ℝ) :
    compA2gdRadiusSq μ μ_k = fun R ↦ (1 - μ / μ_k) * R ^ 2 := by rfl
@[simp, grind =] theorem compA2gdRadiusSq_apply (μ μ_k R : ℝ) :
    compA2gdRadiusSq μ μ_k R = (1 - μ / μ_k) * R ^ 2 := by rfl

/-- Clamped nonnegative effective squared radius `max (1 - μ / μ_k) 0 * R ^ 2`. -/
noncomputable def compA2gdRadiusSqPos (μ μ_k R : ℝ) : ℝ := max (1 - μ / μ_k) 0 * R ^ 2
theorem compA2gdRadiusSqPos_def (μ μ_k : ℝ) :
    compA2gdRadiusSqPos μ μ_k = fun R ↦ max (1 - μ / μ_k) 0 * R ^ 2 := by rfl
@[simp, grind =] theorem compA2gdRadiusSqPos_apply (μ μ_k R : ℝ) :
    compA2gdRadiusSqPos μ μ_k R = max (1 - μ / μ_k) 0 * R ^ 2 := by rfl

variable {E : Type*} [NormedAddCommGroup E]

/-- Second composite perturbation component `b_k^(2)`. -/
noncomputable def compA2gdPerturbTwo (L_k μ_k R_sq : ℝ) (gh : E → E)
    (x xNext yNext qNext : E) : ℝ :=
  -(1 / (2 * L_k)) * ‖gh x + qNext‖ ^ 2 + (Real.sqrt (μ_k / L_k) * μ_k / 2) *
    (R_sq - (1 + Real.sqrt (μ_k / L_k)) * ‖xNext - yNext‖ ^ 2)
theorem compA2gdPerturbTwo_def (L_k μ_k R_sq : ℝ) (gh : E → E) (x xNext yNext : E) :
    compA2gdPerturbTwo L_k μ_k R_sq gh x xNext yNext = fun qNext ↦
      -(1 / (2 * L_k)) * ‖gh x + qNext‖ ^ 2 + (Real.sqrt (μ_k / L_k) * μ_k / 2) *
        (R_sq - (1 + Real.sqrt (μ_k / L_k)) * ‖xNext - yNext‖ ^ 2) := by rfl
@[simp, grind =] theorem compA2gdPerturbTwo_apply (L_k μ_k R_sq : ℝ) (gh : E → E)
    (x xNext yNext qNext : E) : compA2gdPerturbTwo L_k μ_k R_sq gh x xNext yNext qNext =
      -(1 / (2 * L_k)) * ‖gh x + qNext‖ ^ 2 + (Real.sqrt (μ_k / L_k) * μ_k / 2) *
        (R_sq - (1 + Real.sqrt (μ_k / L_k)) * ‖xNext - yNext‖ ^ 2) := by rfl

/-- Nonpositivity of `compA2gdPerturbTwo` whenever `0 < L_k`, `0 ≤ μ_k`, and `R_sq ≤ 0`. -/
theorem compA2gdPerturbTwo_nonpos_of_radiusSq_nonpos {L_k μ_k R_sq : ℝ}
    (hL : 0 < L_k) (hμ : 0 ≤ μ_k) (hR : R_sq ≤ 0) (gh : E → E) (x xNext yNext qNext : E) :
    compA2gdPerturbTwo L_k μ_k R_sq gh x xNext yNext qNext ≤ 0 := by
  rw [compA2gdPerturbTwo_apply]
  have h1 : 0 ≤ 1 / (2 * L_k) * ‖gh x + qNext‖ ^ 2 := by positivity
  have h2 : 0 ≤ Real.sqrt (μ_k / L_k) * μ_k / 2 := by positivity
  have h3 : 0 ≤ (1 + Real.sqrt (μ_k / L_k)) * ‖xNext - yNext‖ ^ 2 := by positivity
  nlinarith

variable [InnerProductSpace ℝ E]

/-- First composite perturbation component `b_k^(1) = gdPerturbOne L_k h gh x xNext`. -/
noncomputable def compA2gdPerturbOne (L_k : ℝ) (h : E → ℝ) (gh : E → E) (x xNext : E) : ℝ :=
  gdPerturbOne L_k h gh x xNext
theorem compA2gdPerturbOne_def (L_k : ℝ) (h : E → ℝ) (gh : E → E) (x : E) :
    compA2gdPerturbOne L_k h gh x = gdPerturbOne L_k h gh x := by rfl
@[simp, grind =] theorem compA2gdPerturbOne_apply (L_k : ℝ) (h : E → ℝ) (gh : E → E)
    (x xNext : E) : compA2gdPerturbOne L_k h gh x xNext =
      1 / (2 * L_k) * ‖gh xNext - gh x‖ ^ 2 - bregmanDivergence h x xNext := by
  rw [compA2gdPerturbOne, gdPerturbOne_apply]

/-- Total one-step composite perturbation `b_k^(1) + b_k^(2)` at `(L_k, μ_k, ε, R)`. -/
noncomputable def compA2gdStepPerturb (L_k μ_k ε R : ℝ) (h g : E → ℝ) (gh : E → E)
    (x y : E) : ℝ :=
  let α := Real.sqrt (μ_k / L_k)
  let xNext := compositeStepX α L_k gh g x y
  let qNext := compositeSubgrad α L_k gh g x y
  let yNext := compositeStepY α μ_k gh qNext xNext y
  compA2gdPerturbOne L_k h gh x xNext +
    compA2gdPerturbTwo L_k μ_k (compA2gdRadiusSq ε μ_k R) gh x xNext yNext qNext
theorem compA2gdStepPerturb_def (L_k μ_k ε R : ℝ) (h g : E → ℝ) (gh : E → E) (x y : E) :
    compA2gdStepPerturb L_k μ_k ε R h g gh x y =
      let α := Real.sqrt (μ_k / L_k)
      let xNext := compositeStepX α L_k gh g x y
      let qNext := compositeSubgrad α L_k gh g x y
      let yNext := compositeStepY α μ_k gh qNext xNext y
      compA2gdPerturbOne L_k h gh x xNext +
        compA2gdPerturbTwo L_k μ_k (compA2gdRadiusSq ε μ_k R) gh x xNext yNext qNext := by rfl

end CompositePerturbations

/-! ### 3. One-step proximal-HNAG Lyapunov inequalities -/

section OneStepCompositeLyapunov

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma composite_proximal_lyapunov_subgrad_le_sqrt {h g : E → ℝ} {gh : E → E} (xStar : E)
    {x y yNext : E} {α L_k μ_k : ℝ} (hL : 0 < L_k) (hμ : 0 < μ_k)
    (hα : α = Real.sqrt (μ_k / L_k)) (hg_conv : ConvexOn ℝ univ g) (hg_lsc : LowerSemicontinuous g)
    (hy : yNext = compositeStepY α μ_k gh (compositeSubgrad α L_k gh g x y)
      (compositeStepX α L_k gh g x y) y)
    (hh : HasFDerivAt h (innerSL ℝ (gh (compositeStepX α L_k gh g x y)))
      (compositeStepX α L_k gh g x y)) :
    let xNext := compositeStepX α L_k gh g x y
    let qNext := compositeSubgrad α L_k gh g x y
    (1 + α) * compositeLyapunov h g xStar μ_k xNext yNext - compositeLyapunov h g xStar μ_k x y ≤
      compA2gdPerturbOne L_k h gh x xNext +
        (-(1 / (2 * L_k)) * ‖gh x + qNext‖ ^ 2 + (α * μ_k / 2) * (‖xNext - xStar‖ ^ 2 -
          (2 / μ_k) * (bregmanDivergence h xStar xNext + subgradBregmanDiv g qNext xStar xNext) -
          (1 + α) * ‖xNext - yNext‖ ^ 2)) := by
  have hbase := composite_proximal_lyapunov_subgrad_le xStar
    (hα ▸ Real.sqrt_pos.mpr (div_pos hμ hL)) hL hμ hg_conv hg_lsc hy hh
  have hI : α ^ 2 / μ_k - 1 / L_k = 0 := by
    rw [hα, Real.sq_sqrt (div_nonneg hμ.le hL.le)]; field_simp [hL.ne', hμ.ne']; ring
  dsimp only at hbase ⊢; rw [compA2gdPerturbOne_apply]; rw [hI] at hbase; linarith

/-- One-step convex composite proximal-HNAG Lyapunov inequality with floor `ε` and radius `R`. -/
theorem compositeLyapunov_step_convex_le {h g : E → ℝ} {gh : E → E}
    {xStar x y xNext yNext qNext : E} {α L_k μ_k μNext ε R : ℝ}
    (hL : 0 < L_k) (hε : 0 < ε) (hεμ : ε ≤ μ_k) (hμNext : μNext ≤ μ_k) (hR : 0 ≤ R)
    (hh_conv : ConvexOn ℝ univ h) (hg_conv : ConvexOn ℝ univ g) (hg_lsc : LowerSemicontinuous g)
    (hh : HasFDerivAt h (innerSL ℝ (gh xNext)) xNext) (hα : α = Real.sqrt (μ_k / L_k))
    (hx : xNext = compositeStepX α L_k gh g x y) (hq : qNext = compositeSubgrad α L_k gh g x y)
    (hy : yNext = compositeStepY α μ_k gh qNext xNext y) (hdist : ‖xNext - xStar‖ ≤ R) :
    compositeLyapunov h g xStar μNext xNext yNext ≤
      (1 + α)⁻¹ * (compositeLyapunov h g xStar μ_k x y +
        (compA2gdPerturbOne L_k h gh x xNext +
          compA2gdPerturbTwo L_k μ_k (compA2gdRadiusSq ε μ_k R) gh x xNext yNext qNext)) +
      (1 - (1 + α)⁻¹) * ((ε / 2) * R ^ 2) := by
  subst hx; subst hq
  have hμ : 0 < μ_k := hε.trans_le hεμ
  have hα_pos : 0 < α := hα ▸ Real.sqrt_pos.mpr (div_pos hμ hL)
  have hbase := composite_proximal_lyapunov_subgrad_le_sqrt xStar hL hμ hα hg_conv hg_lsc hy hh
  dsimp only at hbase
  have hDh : 0 ≤ bregmanDivergence h xStar (compositeStepX α L_k gh g x y) := by
    rw [bregmanDivergence_eq_inner hh xStar]
    linarith [hh_conv.add_inner_le_of_hasFDerivAt hh xStar]
  have hDg : 0 ≤ subgradBregmanDiv g (compositeSubgrad α L_k gh g x y) xStar
      (compositeStepX α L_k gh g x y) := subgradBregmanDiv_nonneg_of_mem_hilbertSubdiff
    (compositeSubgrad_mem_hilbertSubdiff hα_pos.le hL hg_conv hg_lsc x y)
  have hsq := (sq_le_sq₀ (norm_nonneg _) hR).mpr hdist
  have hsplit : (α * μ_k / 2) * R ^ 2 =
      (α * μ_k / 2) * compA2gdRadiusSq ε μ_k R + α * ((ε / 2) * R ^ 2) := by
    rw [compA2gdRadiusSq_apply]; field_simp [hμ.ne']; ring
  have hcoef : 0 ≤ α * μ_k / 2 := by positivity
  have hd_nn : 0 ≤ (2 / μ_k) * (bregmanDivergence h xStar (compositeStepX α L_k gh g x y) +
      subgradBregmanDiv g (compositeSubgrad α L_k gh g x y) xStar
        (compositeStepX α L_k gh g x y)) := by positivity
  have hstep : (1 + α) * compositeLyapunov h g xStar μ_k (compositeStepX α L_k gh g x y) yNext ≤
      compositeLyapunov h g xStar μ_k x y +
        (compA2gdPerturbOne L_k h gh x (compositeStepX α L_k gh g x y) +
          compA2gdPerturbTwo L_k μ_k (compA2gdRadiusSq ε μ_k R) gh x
            (compositeStepX α L_k gh g x y) yNext (compositeSubgrad α L_k gh g x y)) +
        α * ((ε / 2) * R ^ 2) := by rw [compA2gdPerturbTwo_apply, ← hα]; nlinarith
  have h1α : 0 < 1 + α := by linarith
  have hdiv := mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr h1α.le)
  rw [← mul_assoc, inv_mul_cancel₀ h1α.ne', one_mul, mul_add] at hdiv
  have hfrac : (1 + α)⁻¹ * (α * ((ε / 2) * R ^ 2)) = (1 - (1 + α)⁻¹) * ((ε / 2) * R ^ 2) := by
    field_simp [h1α.ne']; ring
  rw [hfrac] at hdiv; exact (compositeLyapunov_mono_mu h g xStar hμNext _ _).trans hdiv

/-- One-step strongly convex composite proximal-HNAG Lyapunov inequality with zero additive
error. -/
theorem compositeLyapunov_step_strongConvex_le {h g : E → ℝ} {gh : E → E}
    {xStar x y xNext yNext qNext : E} {α L_k μ μ_k μNext R : ℝ}
    (hL : 0 < L_k) (hμk : 0 < μ_k) (hμNext : μNext ≤ μ_k) (hR : 0 ≤ R)
    (hfg : StrongConvexOn univ μ (fun z ↦ h z + g z)) (hg_conv : ConvexOn ℝ univ g)
    (hg_lsc : LowerSemicontinuous g) (hh : HasFDerivAt h (innerSL ℝ (gh xNext)) xNext)
    (hα : α = Real.sqrt (μ_k / L_k)) (hx : xNext = compositeStepX α L_k gh g x y)
    (hq : qNext = compositeSubgrad α L_k gh g x y)
    (hy : yNext = compositeStepY α μ_k gh qNext xNext y) (hdist : ‖xNext - xStar‖ ≤ R) :
    compositeLyapunov h g xStar μNext xNext yNext ≤
      (1 + α)⁻¹ * (compositeLyapunov h g xStar μ_k x y +
        (compA2gdPerturbOne L_k h gh x xNext +
          compA2gdPerturbTwo L_k μ_k (compA2gdRadiusSqPos μ μ_k R) gh x xNext yNext qNext)) := by
  subst hx; subst hq
  have hα_pos : 0 < α := hα ▸ Real.sqrt_pos.mpr (div_pos hμk hL)
  have hbase := composite_proximal_lyapunov_subgrad_le_sqrt xStar hL hμk hα hg_conv hg_lsc hy hh
  dsimp only at hbase
  have hlow := half_mul_norm_sub_sq_le_bregman_add_subgradBregman hfg hh
    (compositeSubgrad_mem_hilbertSubdiff hα_pos.le hL hg_conv hg_lsc x y) xStar
  rw [norm_sub_rev xStar] at hlow
  have hdiv2 : (μ / μ_k) * ‖compositeStepX α L_k gh g x y - xStar‖ ^ 2 ≤
      (2 / μ_k) * (bregmanDivergence h xStar (compositeStepX α L_k gh g x y) +
        subgradBregmanDiv g (compositeSubgrad α L_k gh g x y) xStar
          (compositeStepX α L_k gh g x y)) := by
    have hm := mul_le_mul_of_nonneg_left hlow (by positivity : 0 ≤ 2 / μ_k)
    have hid : 2 / μ_k * (μ / 2 * ‖compositeStepX α L_k gh g x y - xStar‖ ^ 2) =
        μ / μ_k * ‖compositeStepX α L_k gh g x y - xStar‖ ^ 2 := by field_simp [hμk.ne']
    linarith
  have hrad : (1 - μ / μ_k) * ‖compositeStepX α L_k gh g x y - xStar‖ ^ 2 ≤
      compA2gdRadiusSqPos μ μ_k R := by
    rw [compA2gdRadiusSqPos_apply]
    exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) hR).mpr hdist) (le_max_right _ _))
  have hcoef : 0 ≤ α * μ_k / 2 := by positivity
  have hstep : (1 + α) * compositeLyapunov h g xStar μ_k (compositeStepX α L_k gh g x y) yNext ≤
      compositeLyapunov h g xStar μ_k x y +
        (compA2gdPerturbOne L_k h gh x (compositeStepX α L_k gh g x y) +
          compA2gdPerturbTwo L_k μ_k (compA2gdRadiusSqPos μ μ_k R) gh x
            (compositeStepX α L_k gh g x y) yNext (compositeSubgrad α L_k gh g x y)) := by
    rw [compA2gdPerturbTwo_apply, ← hα]; nlinarith
  have h1α : 0 < 1 + α := by linarith
  have hdiv := mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr h1α.le)
  rw [← mul_assoc, inv_mul_cancel₀ h1α.ne', one_mul] at hdiv
  exact (compositeLyapunov_mono_mu h g xStar hμNext _ _).trans hdiv

/-- Zero-error one-step strongly convex contraction with `compA2gdRadiusSq ε μ_k R`. -/
theorem compositeLyapunov_step_strongConvex_of_eps_le {h g : E → ℝ} {gh : E → E}
    {xStar x y xNext yNext qNext : E} {α L_k μ μ_k μNext ε R : ℝ}
    (hL : 0 < L_k) (hε : 0 < ε) (hεμ : ε ≤ μ) (hεμk : ε ≤ μ_k) (hμNext : μNext ≤ μ_k)
    (hR : 0 ≤ R) (hfg : StrongConvexOn univ μ (fun z ↦ h z + g z))
    (hg_conv : ConvexOn ℝ univ g) (hg_lsc : LowerSemicontinuous g)
    (hh : HasFDerivAt h (innerSL ℝ (gh xNext)) xNext) (hα : α = Real.sqrt (μ_k / L_k))
    (hx : xNext = compositeStepX α L_k gh g x y) (hq : qNext = compositeSubgrad α L_k gh g x y)
    (hy : yNext = compositeStepY α μ_k gh qNext xNext y) (hdist : ‖xNext - xStar‖ ≤ R) :
    compositeLyapunov h g xStar μNext xNext yNext ≤
      (1 + α)⁻¹ * (compositeLyapunov h g xStar μ_k x y +
        (compA2gdPerturbOne L_k h gh x xNext +
          compA2gdPerturbTwo L_k μ_k (compA2gdRadiusSq ε μ_k R) gh x xNext yNext qNext)) := by
  have hμk : 0 < μ_k := hε.trans_le hεμk
  have hbase := compositeLyapunov_step_strongConvex_le hL hμk hμNext hR hfg hg_conv hg_lsc hh hα
    hx hq hy hdist
  have hmax : max (1 - μ / μ_k) 0 ≤ 1 - ε / μ_k := max_le
    (by linarith [div_le_div_of_nonneg_right hεμ hμk.le]) (by linarith [(div_le_one hμk).mpr hεμk])
  have hpert : compA2gdPerturbTwo L_k μ_k (compA2gdRadiusSqPos μ μ_k R) gh x xNext yNext qNext ≤
      compA2gdPerturbTwo L_k μ_k (compA2gdRadiusSq ε μ_k R) gh x xNext yNext qNext := by
    rw [compA2gdPerturbTwo_apply, compA2gdPerturbTwo_apply]
    have hc : 0 ≤ Real.sqrt (μ_k / L_k) * μ_k / 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hmax (sq_nonneg R),
      compA2gdRadiusSqPos_apply μ μ_k R, compA2gdRadiusSq_apply ε μ_k R]
  have hα_nn : 0 ≤ α := hα ▸ Real.sqrt_nonneg _
  exact hbase.trans (mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr (by linarith)))

end OneStepCompositeLyapunov

/-! ### 4. Composite single-stage and multi-stage convergence -/

section CompositeConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {h g : E → ℝ} {gh : E → E} {xStar : E}

/-- Admissible single-step condition for composite `A²GD` iterates `(x, y)`. -/
noncomputable def compA2gdStepCond (r L ε R : ℝ) (g : E → ℝ) (gh : E → E) (xStar : E)
    (x y : ℕ → E) (L_seq μ_seq : ℕ → ℝ) (i : ℕ) : Prop :=
  0 < L_seq i ∧ L_seq i ≤ r * L ∧ ε ≤ μ_seq i ∧ μ_seq (i + 1) ≤ μ_seq i ∧
    ‖x (i + 1) - xStar‖ ≤ R ∧
    x (i + 1) = compositeStepX (Real.sqrt (μ_seq i / L_seq i)) (L_seq i) gh g (x i) (y i) ∧
    y (i + 1) = compositeStepY (Real.sqrt (μ_seq i / L_seq i)) (μ_seq i) gh
      (compositeSubgrad (Real.sqrt (μ_seq i / L_seq i)) (L_seq i) gh g (x i) (y i))
      (x (i + 1)) (y i)

@[grind =] theorem compA2gdStepCond_iff (r L ε R : ℝ) (g : E → ℝ) (gh : E → E) (xStar : E)
    (x y : ℕ → E) (L_seq μ_seq : ℕ → ℝ) (i : ℕ) :
    compA2gdStepCond r L ε R g gh xStar x y L_seq μ_seq i ↔
      0 < L_seq i ∧ L_seq i ≤ r * L ∧ ε ≤ μ_seq i ∧ μ_seq (i + 1) ≤ μ_seq i ∧
        ‖x (i + 1) - xStar‖ ≤ R ∧
        x (i + 1) = compositeStepX (Real.sqrt (μ_seq i / L_seq i)) (L_seq i) gh g (x i) (y i) ∧
        y (i + 1) = compositeStepY (Real.sqrt (μ_seq i / L_seq i)) (μ_seq i) gh
          (compositeSubgrad (Real.sqrt (μ_seq i / L_seq i)) (L_seq i) gh g (x i) (y i))
          (x (i + 1)) (y i) := Iff.rfl

/-- Admissible outer-stage transition and inner-stage trajectory condition for stage `j`. -/
noncomputable def compA2gdStageCond (r L ε₀ R : ℝ) (m₀ : ℕ) (h g : E → ℝ) (gh : E → E) (xStar : E)
    (x y : ℕ → ℕ → E) (L_seq μ_seq : ℕ → ℕ → ℝ) (nStage : ℕ → ℕ) (j : ℕ) : Prop :=
  x (j + 1) 0 = x j (nStage j) ∧ y (j + 1) 0 = y j (nStage j) ∧
    μ_seq (j + 1) 0 ≤ μ_seq j (nStage j) ∧ nStage j ≤ stageBudget m₀ j ∧
    (∀ i < nStage j, compA2gdStepCond r L (stageEps ε₀ j) R g gh xStar (x j) (y j)
      (L_seq j) (μ_seq j) i) ∧
    cumPerturbFrom (fun i ↦ (1 + Real.sqrt (μ_seq j i / L_seq j i))⁻¹)
      (fun i ↦ compA2gdStepPerturb (L_seq j i) (μ_seq j i) (stageEps ε₀ j) R h g gh
        (x j i) (y j i)) 0 (nStage j) ≤ 0

@[grind =] theorem compA2gdStageCond_iff (r L ε₀ R : ℝ) (m₀ : ℕ) (h g : E → ℝ) (gh : E → E)
    (xStar : E) (x y : ℕ → ℕ → E) (L_seq μ_seq : ℕ → ℕ → ℝ) (nStage : ℕ → ℕ) (j : ℕ) :
    compA2gdStageCond r L ε₀ R m₀ h g gh xStar x y L_seq μ_seq nStage j ↔
      x (j + 1) 0 = x j (nStage j) ∧ y (j + 1) 0 = y j (nStage j) ∧
        μ_seq (j + 1) 0 ≤ μ_seq j (nStage j) ∧ nStage j ≤ stageBudget m₀ j ∧
        (∀ i < nStage j, compA2gdStepCond r L (stageEps ε₀ j) R g gh xStar (x j) (y j)
          (L_seq j) (μ_seq j) i) ∧
        cumPerturbFrom (fun i ↦ (1 + Real.sqrt (μ_seq j i / L_seq j i))⁻¹)
          (fun i ↦ compA2gdStepPerturb (L_seq j i) (μ_seq j i) (stageEps ε₀ j) R h g gh
            (x j i) (y j i)) 0 (nStage j) ≤ 0 := Iff.rfl

variable [CompleteSpace E]

/-- Composite single-inner-stage convergence at rate `(1 + √(ε / (r * L)))⁻¹`. -/
theorem compA2gd_single_inner_iter_conv {L r ε R p₀ : ℝ} {k : ℕ}
    (hL : 0 < L) (hr : 0 < r) (hε : 0 < ε) (hR : 0 ≤ R) (hp₀ : p₀ ≤ 0)
    (hh_conv : ConvexOn ℝ univ h) (hh_diff : ∀ z, HasFDerivAt h (innerSL ℝ (gh z)) z)
    (hg_conv : ConvexOn ℝ univ g) (hg_lsc : LowerSemicontinuous g)
    (hmin : IsMinOn (fun z ↦ h z + g z) univ xStar) {x y : ℕ → E} {L_seq μ_seq : ℕ → ℝ}
    (hstep : ∀ i < k, compA2gdStepCond r L ε R g gh xStar x y L_seq μ_seq i)
    (hp : cumPerturbFrom (fun i ↦ (1 + Real.sqrt (μ_seq i / L_seq i))⁻¹)
      (fun i ↦ compA2gdStepPerturb (L_seq i) (μ_seq i) ε R h g gh (x i) (y i)) p₀ k ≤ 0) :
    compositeLyapunov h g xStar (μ_seq k) (x k) (y k) ≤
      ((1 + Real.sqrt (ε / (r * L)))⁻¹) ^ k *
        (compositeLyapunov h g xStar (μ_seq 0) (x 0) (y 0) - p₀) + (ε / 2) * R ^ 2 := by
  cases k with
  | zero => have hC : 0 ≤ (ε / 2) * R ^ 2 := by positivity
            simp only [pow_zero, one_mul]; linarith
  | succ k =>
    have hE₀ : 0 ≤ compositeLyapunov h g xStar (μ_seq 0) (x 0) (y 0) - p₀ := by
      have h0 := (compA2gdStepCond_iff ..).mp (hstep 0 (Nat.succ_pos k))
      linarith [compositeLyapunov_nonneg_of_isMin (hε.le.trans h0.2.2.1) hmin (x 0) (y 0)]
    refine le_pow_mul_add_const_of_cumPerturbFrom_nonpos
      (E_seq := fun i ↦ compositeLyapunov h g xStar (μ_seq i) (x i) (y i))
      (δ := fun i ↦ (1 + Real.sqrt (μ_seq i / L_seq i))⁻¹)
      (b := fun i ↦ compA2gdStepPerturb (L_seq i) (μ_seq i) ε R h g gh (x i) (y i))
      (p₀ := p₀) (C := (ε / 2) * R ^ 2) (ρ := (1 + Real.sqrt (ε / (r * L)))⁻¹)
      (fun i _ ↦ by positivity) (fun i hi ↦ ?_) hE₀ (by positivity) (fun i hi ↦ ?_) hp
    · obtain ⟨hLp, hLu, hμl, _⟩ := (compA2gdStepCond_iff ..).mp (hstep i hi)
      have hdiv := (div_le_div_of_nonneg_left hε.le hLp hLu).trans
        (div_le_div_of_nonneg_right hμl hLp.le)
      exact inv_anti₀ (by positivity) (by linarith [Real.sqrt_le_sqrt hdiv])
    · obtain ⟨hLp, _, hμl, hμa, hRb, hx, hy⟩ := (compA2gdStepCond_iff ..).mp (hstep i hi)
      rw [compA2gdStepPerturb_def]; dsimp only; rw [← hx, ← hy]
      exact compositeLyapunov_step_convex_le hLp hε hμl hμa hR hh_conv hg_conv hg_lsc
        (hh_diff _) rfl hx rfl hy hRb

/-- Specialization of `compA2gd_single_inner_iter_conv` to fixed `μ_k = ε` and `p₀ = 0`. -/
theorem compA2gd_single_inner_iter_conv_fixed_mu {L r ε R : ℝ} {k : ℕ}
    (hL : 0 < L) (hr : 0 < r) (hε : 0 < ε) (hR : 0 ≤ R)
    (hh_conv : ConvexOn ℝ univ h) (hh_diff : ∀ z, HasFDerivAt h (innerSL ℝ (gh z)) z)
    (hg_conv : ConvexOn ℝ univ g) (hg_lsc : LowerSemicontinuous g)
    (hmin : IsMinOn (fun z ↦ h z + g z) univ xStar) {x y : ℕ → E} {L_seq : ℕ → ℝ}
    (hstep : ∀ i < k, 0 < L_seq i ∧ L_seq i ≤ r * L ∧ ‖x (i + 1) - xStar‖ ≤ R ∧
      x (i + 1) = compositeStepX (Real.sqrt (ε / L_seq i)) (L_seq i) gh g (x i) (y i) ∧
      y (i + 1) = compositeStepY (Real.sqrt (ε / L_seq i)) ε gh
        (compositeSubgrad (Real.sqrt (ε / L_seq i)) (L_seq i) gh g (x i) (y i))
        (x (i + 1)) (y i))
    (hp : cumPerturbFrom (fun i ↦ (1 + Real.sqrt (ε / L_seq i))⁻¹)
      (fun i ↦ compA2gdPerturbOne (L_seq i) h gh (x i) (x (i + 1)) +
        compA2gdPerturbTwo (L_seq i) ε 0 gh (x i) (x (i + 1)) (y (i + 1))
          (compositeSubgrad (Real.sqrt (ε / L_seq i)) (L_seq i) gh g (x i) (y i)))
      0 k ≤ 0) :
    compositeLyapunov h g xStar ε (x k) (y k) ≤
      ((1 + Real.sqrt (ε / (r * L)))⁻¹) ^ k * compositeLyapunov h g xStar ε (x 0) (y 0) +
        (ε / 2) * R ^ 2 := by
  have hrad : compA2gdRadiusSq ε ε R = 0 := by
    rw [compA2gdRadiusSq_apply, div_self hε.ne', sub_self, zero_mul]
  have hp_eq : ∀ n ≤ k,
      cumPerturbFrom (fun i ↦ (1 + Real.sqrt (ε / L_seq i))⁻¹)
        (fun i ↦ compA2gdStepPerturb (L_seq i) ε ε R h g gh (x i) (y i)) 0 n =
      cumPerturbFrom (fun i ↦ (1 + Real.sqrt (ε / L_seq i))⁻¹)
        (fun i ↦ compA2gdPerturbOne (L_seq i) h gh (x i) (x (i + 1)) +
          compA2gdPerturbTwo (L_seq i) ε 0 gh (x i) (x (i + 1)) (y (i + 1))
            (compositeSubgrad (Real.sqrt (ε / L_seq i)) (L_seq i) gh g (x i) (y i))) 0 n := by
    intro n hn; induction n with
    | zero => simp only [cumPerturbFrom_zero]
    | succ n ih =>
      obtain ⟨_, _, _, hx, hy⟩ := hstep n (Nat.lt_of_succ_le hn)
      rw [cumPerturbFrom_succ, cumPerturbFrom_succ, ih (Nat.le_of_succ_le hn),
        compA2gdStepPerturb_def]; dsimp only; rw [hrad, ← hx, ← hy]
  simpa only [sub_zero] using compA2gd_single_inner_iter_conv (μ_seq := fun _ ↦ ε) hL hr hε hR
    le_rfl hh_conv hh_diff hg_conv hg_lsc hmin
    (fun i hi ↦ let ⟨h1, h2, h3, h4, h5⟩ := hstep i hi
      (compA2gdStepCond_iff ..).mpr ⟨h1, h2, le_rfl, le_rfl, h3, h4, h5⟩)
    (by rw [hp_eq k le_rfl]; exact hp)

private lemma compA2gd_stage_full_bound {L r ε₀ R q : ℝ} {m₀ j : ℕ}
    (hL : 0 < L) (hr : 0 < r) (hε₀ : 0 < ε₀) (hR : 0 ≤ R) (hq : 0 < q)
    (hm₀ : (1 + Real.sqrt (r * L / ε₀)) * Real.log (1 / q) ≤ (m₀ : ℝ))
    (hh_conv : ConvexOn ℝ univ h) (hh_diff : ∀ z, HasFDerivAt h (innerSL ℝ (gh z)) z)
    (hg_conv : ConvexOn ℝ univ g) (hg_lsc : LowerSemicontinuous g)
    (hmin : IsMinOn (fun z ↦ h z + g z) univ xStar)
    {x y : ℕ → ℕ → E} {L_seq μ_seq : ℕ → ℕ → ℝ} {nStage : ℕ → ℕ}
    (hstg : compA2gdStageCond r L ε₀ R m₀ h g gh xStar x y L_seq μ_seq nStage j)
    (hμ_nn : 0 ≤ μ_seq j 0) (hn_eq : nStage j = stageBudget m₀ j) :
    compositeLyapunov h g xStar (μ_seq (j + 1) 0) (x (j + 1) 0) (y (j + 1) 0) ≤
      q * compositeLyapunov h g xStar (μ_seq j 0) (x j 0) (y j 0) +
        (stageEps ε₀ j / 2) * R ^ 2 := by
  obtain ⟨hjx, hjy, hjμ, _, hstep, hp⟩ := (compA2gdStageCond_iff ..).mp hstg
  have hs := compA2gd_single_inner_iter_conv hL hr (stageEps_pos hε₀ j) hR le_rfl hh_conv hh_diff
    hg_conv hg_lsc hmin hstep hp
  have hmono : compositeLyapunov h g xStar (μ_seq (j + 1) 0) (x (j + 1) 0) (y (j + 1) 0) ≤
      compositeLyapunov h g xStar (μ_seq j (nStage j)) (x j (nStage j)) (y j (nStage j)) := by
    rw [hjx, hjy]; exact compositeLyapunov_mono_mu h g xStar hjμ _ _
  rw [sub_zero, hn_eq, ← stageRate_def] at hs; rw [hn_eq] at hmono
  linarith [mul_le_mul_of_nonneg_right (stageRate_pow_stageBudget_le hr hL hε₀ hq hm₀ j)
    (compositeLyapunov_nonneg_of_isMin hμ_nn hmin (x j 0) (y j 0))]

private lemma compositeLyapunov_step_convex_of_strongConvex {x y xNext yNext qNext : E}
    {α L_k μ μ_k μNext ε R : ℝ}
    (hL : 0 < L_k) (hμ : 0 < μ) (hε : 0 < ε) (hεμk : ε ≤ μ_k) (hμNext : μNext ≤ μ_k) (hR : 0 ≤ R)
    (hfg : StrongConvexOn univ μ (fun z ↦ h z + g z))
    (hg_conv : ConvexOn ℝ univ g) (hg_lsc : LowerSemicontinuous g)
    (hh : HasFDerivAt h (innerSL ℝ (gh xNext)) xNext) (hα : α = Real.sqrt (μ_k / L_k))
    (hx : xNext = compositeStepX α L_k gh g x y) (hq : qNext = compositeSubgrad α L_k gh g x y)
    (hy : yNext = compositeStepY α μ_k gh qNext xNext y) (hdist : ‖xNext - xStar‖ ≤ R) :
    compositeLyapunov h g xStar μNext xNext yNext ≤
      (1 + α)⁻¹ * (compositeLyapunov h g xStar μ_k x y +
        (compA2gdPerturbOne L_k h gh x xNext +
          compA2gdPerturbTwo L_k μ_k (compA2gdRadiusSq ε μ_k R) gh x xNext yNext qNext)) +
      (1 - (1 + α)⁻¹) * ((ε / 2) * R ^ 2) := by
  have hμk : 0 < μ_k := hε.trans_le hεμk
  have hα_nn : 0 ≤ α := hα ▸ Real.sqrt_nonneg _
  have h1α : 0 < 1 + α := by linarith
  have hbase := compositeLyapunov_step_strongConvex_le hL hμk hμNext hR hfg hg_conv hg_lsc hh hα
    hx hq hy hdist
  have hrad : compA2gdRadiusSqPos μ μ_k R ≤ compA2gdRadiusSq ε μ_k R + (ε / μ_k) * R ^ 2 := by
    rw [compA2gdRadiusSqPos_apply, compA2gdRadiusSq_apply]
    have hmax : max (1 - μ / μ_k) 0 ≤ 1 := max_le (by linarith [div_pos hμ hμk]) zero_le_one
    linarith [mul_le_mul_of_nonneg_right hmax (sq_nonneg R)]
  have hpert : compA2gdPerturbTwo L_k μ_k (compA2gdRadiusSqPos μ μ_k R) gh x xNext yNext qNext ≤
      compA2gdPerturbTwo L_k μ_k (compA2gdRadiusSq ε μ_k R) gh x xNext yNext qNext +
        α * ((ε / 2) * R ^ 2) := by
    rw [compA2gdPerturbTwo_apply, compA2gdPerturbTwo_apply, ← hα]
    have hmul := mul_le_mul_of_nonneg_left hrad (by positivity : 0 ≤ α * μ_k / 2)
    have heq : α * μ_k / 2 * (ε / μ_k * R ^ 2) = α * ((ε / 2) * R ^ 2) := by field_simp [hμk.ne']
    linarith
  have hfrac : (1 + α)⁻¹ * (α * ((ε / 2) * R ^ 2)) = (1 - (1 + α)⁻¹) * ((ε / 2) * R ^ 2) := by
    field_simp [h1α.ne']; ring
  have hsum_le : compositeLyapunov h g xStar μ_k x y +
      (compA2gdPerturbOne L_k h gh x xNext +
        compA2gdPerturbTwo L_k μ_k (compA2gdRadiusSqPos μ μ_k R) gh x xNext yNext qNext) ≤
      compositeLyapunov h g xStar μ_k x y +
        (compA2gdPerturbOne L_k h gh x xNext +
          compA2gdPerturbTwo L_k μ_k (compA2gdRadiusSq ε μ_k R) gh x xNext yNext qNext) +
      α * ((ε / 2) * R ^ 2) := by linarith
  have hinv := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr h1α.le)
  have hrhs : (1 + α)⁻¹ * (compositeLyapunov h g xStar μ_k x y +
      (compA2gdPerturbOne L_k h gh x xNext +
        compA2gdPerturbTwo L_k μ_k (compA2gdRadiusSq ε μ_k R) gh x xNext yNext qNext) +
      α * ((ε / 2) * R ^ 2)) =
      (1 + α)⁻¹ * (compositeLyapunov h g xStar μ_k x y +
        (compA2gdPerturbOne L_k h gh x xNext +
          compA2gdPerturbTwo L_k μ_k (compA2gdRadiusSq ε μ_k R) gh x xNext yNext qNext)) +
      (1 - (1 + α)⁻¹) * ((ε / 2) * R ^ 2) := by rw [mul_add, hfrac]
  linarith

private lemma compA2gd_stage_full_bound_of_strongConvex {L μ r ε₀ R : ℝ} {m₀ j : ℕ}
    (hL : 0 < L) (hμ : 0 < μ) (hr : 0 < r) (hε₀ : 0 < ε₀) (hR : 0 ≤ R)
    (hm₀ : (1 + Real.sqrt (r * L / ε₀)) * Real.log 4 ≤ (m₀ : ℝ))
    (hfg : StrongConvexOn univ μ (fun z ↦ h z + g z))
    (hh_diff : ∀ z, HasFDerivAt h (innerSL ℝ (gh z)) z)
    (hg_conv : ConvexOn ℝ univ g) (hg_lsc : LowerSemicontinuous g)
    (hmin : IsMinOn (fun z ↦ h z + g z) univ xStar)
    {x y : ℕ → ℕ → E} {L_seq μ_seq : ℕ → ℕ → ℝ} {nStage : ℕ → ℕ}
    (hstg : compA2gdStageCond r L ε₀ R m₀ h g gh xStar x y L_seq μ_seq nStage j)
    (hn_eq : nStage j = stageBudget m₀ j) :
    compositeLyapunov h g xStar (μ_seq (j + 1) 0) (x (j + 1) 0) (y (j + 1) 0) ≤
      (1 / 4 : ℝ) * compositeLyapunov h g xStar (μ_seq j 0) (x j 0) (y j 0) +
        (stageEps ε₀ j / 2) * R ^ 2 := by
  obtain ⟨hjx, hjy, hjμ, _, hstep, hp⟩ := (compA2gdStageCond_iff ..).mp hstg
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hm₀_pos : 0 < m₀ := by
    have hpos : (0 : ℝ) < (m₀ : ℝ) := lt_of_lt_of_le (by positivity) hm₀
    exact_mod_cast hpos
  have hbud_pos : 0 < nStage j := by
    rw [hn_eq]; cases j with
    | zero => simpa only [stageBudget_zero] using hm₀_pos
    | succ _ => rw [stageBudget_succ]; exact Nat.succ_pos _
  have hεj : 0 < stageEps ε₀ j := stageEps_pos hε₀ j
  have hE0_nn : 0 ≤ compositeLyapunov h g xStar (μ_seq j 0) (x j 0) (y j 0) :=
    compositeLyapunov_nonneg_of_isMin
      (hεj.le.trans ((compA2gdStepCond_iff ..).mp (hstep 0 hbud_pos)).2.2.1) hmin _ _
  have hinner : compositeLyapunov h g xStar (μ_seq j (nStage j)) (x j (nStage j))
      (y j (nStage j)) ≤
      ((1 + Real.sqrt (stageEps ε₀ j / (r * L)))⁻¹) ^ nStage j *
        compositeLyapunov h g xStar (μ_seq j 0) (x j 0) (y j 0) + (stageEps ε₀ j / 2) * R ^ 2 := by
    simpa only [sub_zero] using le_pow_mul_add_const_of_cumPerturbFrom_nonpos
      (E_seq := fun i ↦ compositeLyapunov h g xStar (μ_seq j i) (x j i) (y j i))
      (δ := fun i ↦ (1 + Real.sqrt (μ_seq j i / L_seq j i))⁻¹)
      (b := fun i ↦ compA2gdStepPerturb (L_seq j i) (μ_seq j i) (stageEps ε₀ j) R h g gh
        (x j i) (y j i))
      (p₀ := 0) (C := (stageEps ε₀ j / 2) * R ^ 2)
      (ρ := (1 + Real.sqrt (stageEps ε₀ j / (r * L)))⁻¹) (fun _ _ ↦ by positivity)
      (fun i hi ↦ by
        obtain ⟨hLp, hLu, hμl, _⟩ := (compA2gdStepCond_iff ..).mp (hstep i hi)
        have hdiv := (div_le_div_of_nonneg_left hεj.le hLp hLu).trans
          (div_le_div_of_nonneg_right hμl hLp.le)
        exact inv_anti₀ (by positivity) (by linarith [Real.sqrt_le_sqrt hdiv]))
      (by simpa only [sub_zero] using hE0_nn) (by positivity)
      (fun i hi ↦ by
        obtain ⟨hLp, _, hμl, hμa, hRb, hx, hy⟩ := (compA2gdStepCond_iff ..).mp (hstep i hi)
        rw [compA2gdStepPerturb_def]; dsimp only; rw [← hx, ← hy]
        exact compositeLyapunov_step_convex_of_strongConvex hLp hμ hεj hμl hμa hR hfg hg_conv
          hg_lsc (hh_diff _) rfl hx rfl hy hRb) hp
  have hmono : compositeLyapunov h g xStar (μ_seq (j + 1) 0) (x (j + 1) 0) (y (j + 1) 0) ≤
      compositeLyapunov h g xStar (μ_seq j (nStage j)) (x j (nStage j)) (y j (nStage j)) := by
    rw [hjx, hjy]; exact compositeLyapunov_mono_mu h g xStar hjμ _ _
  have hm₀' : (1 + Real.sqrt (r * L / ε₀)) * Real.log (1 / (1 / 4 : ℝ)) ≤ (m₀ : ℝ) := by
    simpa only [one_div_one_div] using hm₀
  rw [hn_eq, ← stageRate_def] at hinner; rw [hn_eq] at hmono
  linarith [mul_le_mul_of_nonneg_right
    (stageRate_pow_stageBudget_le hr hL hε₀ (by norm_num : (0 : ℝ) < 1 / 4) hm₀' j) hE0_nn]

/-- Scale-invariant multi-stage `O(1 / k_s^2)` composite convergence rate valid for all `s ≥ 0`
and `E₀ ≥ 0`. -/
theorem compA2gd_convex_sublinear_rate_general {L r ε₀ R : ℝ} {m₀ s : ℕ}
    (hL : 0 < L) (hr : 0 < r) (hε₀ : 0 < ε₀) (hR : 0 ≤ R)
    (hh_conv : ConvexOn ℝ univ h) (hh_diff : ∀ z, HasFDerivAt h (innerSL ℝ (gh z)) z)
    (hg_conv : ConvexOn ℝ univ g) (hg_lsc : LowerSemicontinuous g)
    (hmin : IsMinOn (fun z ↦ h z + g z) univ xStar)
    (hm₀ : (1 + Real.sqrt (r * L / ε₀)) * Real.log 4 ≤ (m₀ : ℝ))
    {x y : ℕ → ℕ → E} {L_seq μ_seq : ℕ → ℕ → ℝ} {nStage : ℕ → ℕ}
    (hμ_nn : ∀ j ≤ s, 0 ≤ μ_seq j 0)
    (hstage : ∀ j < s, compA2gdStageCond r L ε₀ R m₀ h g gh xStar x y L_seq μ_seq nStage j ∧
      (compositeLyapunov h g xStar (μ_seq (j + 1) 0) (x (j + 1) 0) (y (j + 1) 0) ≤
        (2 * R ^ 2 + compositeLyapunov h g xStar (μ_seq 0 0) (x 0 0) (y 0 0) / ε₀) *
          stageEps ε₀ (j + 1) ∨ nStage j = stageBudget m₀ j)) :
    let E₀ := compositeLyapunov h g xStar (μ_seq 0 0) (x 0 0) (y 0 0)
    let k_s := ∑ j ∈ Finset.range s, nStage j
    compositeLyapunov h g xStar (μ_seq s 0) (x s 0) (y s 0) ≤
      (2 * R ^ 2 + E₀ / ε₀) / (stageConst m₀ ε₀ * (k_s : ℝ) + (Real.sqrt ε₀)⁻¹) ^ 2 := by
  intro E₀ k_s
  have hE₀_nn : 0 ≤ E₀ := compositeLyapunov_nonneg_of_isMin (hμ_nn 0 (Nat.zero_le s)) hmin _ _
  have hm₀' : (1 + Real.sqrt (r * L / ε₀)) * Real.log (1 / (1 / 4 : ℝ)) ≤ (m₀ : ℝ) := by
    simpa only [one_div_one_div] using hm₀
  have hE_eps := multistage_energy_bound_all
    (E_stage := fun j ↦ compositeLyapunov h g xStar (μ_seq j 0) (x j 0) (y j 0))
    (E₀ := E₀) (R := R) (ε₀ := ε₀) rfl hE₀_nn hε₀ fun j hj ↦
      (hstage j hj).2.imp_right fun hfull ↦ compA2gd_stage_full_bound hL hr hε₀ hR (by norm_num)
        hm₀' hh_conv hh_diff hg_conv hg_lsc hmin (hstage j hj).1 (hμ_nn j hj.le) hfull
  have hk_le : (k_s : ℝ) ≤ ∑ j ∈ Finset.range s, (stageBudget m₀ j : ℝ) := by
    dsimp only [k_s]; rw [Nat.cast_sum]
    exact Finset.sum_le_sum fun j hj ↦ Nat.cast_le.mpr (hstage j (Finset.mem_range.mp hj)).1.2.2.2.1
  calc compositeLyapunov h g xStar (μ_seq s 0) (x s 0) (y s 0)
      ≤ (2 * R ^ 2 + E₀ / ε₀) * stageEps ε₀ s := hE_eps
    _ ≤ (2 * R ^ 2 + E₀ / ε₀) * (1 / (stageConst m₀ ε₀ * (k_s : ℝ) + (Real.sqrt ε₀)⁻¹) ^ 2) :=
        mul_le_mul_of_nonneg_left (stageEps_le_inv_sq_of_sum_le hε₀ hk_le) (by positivity)
    _ = _ := mul_one_div _ _

/-- Normalized multi-stage composite sublinear rate
`E_{k_s} / E₀ ≤ (R ^ 2 + 1) / (stageConst m₀ ε₀ * k_s + (√ε₀)⁻¹) ^ 2` for `1 ≤ s` and
`1 ≤ E₀`, under the paper's exact early-decay trigger
`E_{k_{j+1}} / E₀ ≤ (R ^ 2 + 1) * stageEps ε₀ (j + 1)`. -/
theorem compA2gd_convex_sublinear_rate {L r ε₀ R : ℝ} {m₀ s : ℕ} (hs : 1 ≤ s)
    (hL : 0 < L) (hr : 0 < r) (hε₀ : 0 < ε₀) (hR : 0 ≤ R)
    (hh_conv : ConvexOn ℝ univ h) (hh_diff : ∀ z, HasFDerivAt h (innerSL ℝ (gh z)) z)
    (hg_conv : ConvexOn ℝ univ g) (hg_lsc : LowerSemicontinuous g)
    (hmin : IsMinOn (fun z ↦ h z + g z) univ xStar)
    {x y : ℕ → ℕ → E} {L_seq μ_seq : ℕ → ℕ → ℝ} {nStage : ℕ → ℕ}
    (hE₀_ge : 1 ≤ compositeLyapunov h g xStar (μ_seq 0 0) (x 0 0) (y 0 0))
    (hm₀ : (1 + Real.sqrt (r * L / ε₀)) * Real.log (1 / min (ε₀ / 2)
      (1 / (2 * (R ^ 2 + 1)))) ≤ (m₀ : ℝ))
    (hμ_nn : ∀ j < s, 0 ≤ μ_seq j 0)
    (hstage : ∀ j < s, compA2gdStageCond r L ε₀ R m₀ h g gh xStar x y L_seq μ_seq nStage j ∧
      (compositeLyapunov h g xStar (μ_seq (j + 1) 0) (x (j + 1) 0) (y (j + 1) 0) /
          compositeLyapunov h g xStar (μ_seq 0 0) (x 0 0) (y 0 0) ≤
        (R ^ 2 + 1) * stageEps ε₀ (j + 1) ∨ nStage j = stageBudget m₀ j)) :
    let E₀ := compositeLyapunov h g xStar (μ_seq 0 0) (x 0 0) (y 0 0)
    let k_s := ∑ j ∈ Finset.range s, nStage j
    compositeLyapunov h g xStar (μ_seq s 0) (x s 0) (y s 0) / E₀ ≤
      (R ^ 2 + 1) / (stageConst m₀ ε₀ * (k_s : ℝ) + (Real.sqrt ε₀)⁻¹) ^ 2 := by
  intro E₀ k_s
  have hE₀_pos : 0 < E₀ := zero_lt_one.trans_le hE₀_ge
  set q : ℝ := min (ε₀ / 2) (1 / (2 * (R ^ 2 + 1)))
  have hq_pos : 0 < q := lt_min (by positivity) (by positivity)
  have hE_eps := multistage_energy_bound_unit_normalized hs
    (E_stage := fun j ↦ compositeLyapunov h g xStar (μ_seq j 0) (x j 0) (y j 0))
    (E₀ := E₀) (R := R) (ε₀ := ε₀) (q := q) rfl hE₀_ge hε₀ hq_pos.le
    (min_le_left _ _) (min_le_right _ _) fun j hj ↦ by
      rcases (hstage j hj).2 with hearly | hfull
      · left
        have h := (div_le_iff₀ hE₀_pos).mp hearly
        linarith
      · right
        exact compA2gd_stage_full_bound hL hr hε₀ hR hq_pos hm₀ hh_conv hh_diff hg_conv hg_lsc
          hmin (hstage j hj).1 (hμ_nn j hj) hfull
  have hk_le : (k_s : ℝ) ≤ ∑ j ∈ Finset.range s, (stageBudget m₀ j : ℝ) := by
    dsimp only [k_s]; rw [Nat.cast_sum]
    exact Finset.sum_le_sum fun j hj ↦ Nat.cast_le.mpr (hstage j (Finset.mem_range.mp hj)).1.2.2.2.1
  have hdiv : compositeLyapunov h g xStar (μ_seq s 0) (x s 0) (y s 0) / E₀ ≤
      (R ^ 2 + 1) * stageEps ε₀ s := (div_le_iff₀ hE₀_pos).mpr (by linarith)
  calc compositeLyapunov h g xStar (μ_seq s 0) (x s 0) (y s 0) / E₀
      ≤ (R ^ 2 + 1) * stageEps ε₀ s := hdiv
    _ ≤ (R ^ 2 + 1) * (1 / (stageConst m₀ ε₀ * (k_s : ℝ) + (Real.sqrt ε₀)⁻¹) ^ 2) :=
        mul_le_mul_of_nonneg_left (stageEps_le_inv_sq_of_sum_le hε₀ hk_le) (by positivity)
    _ = _ := mul_one_div _ _

/-- Explicit `O(√(1 / tol))` convex composite iteration complexity. -/
theorem compA2gd_convex_complexity_sqrt_inv_tol {L r ε₀ R tol : ℝ} {m₀ : ℕ}
    (hL : 0 < L) (hr : 0 < r) (hε₀ : 0 < ε₀) (hR : 0 ≤ R) (htol : 0 < tol)
    (hh_conv : ConvexOn ℝ univ h) (hh_diff : ∀ z, HasFDerivAt h (innerSL ℝ (gh z)) z)
    (hg_conv : ConvexOn ℝ univ g) (hg_lsc : LowerSemicontinuous g)
    (hmin : IsMinOn (fun z ↦ h z + g z) univ xStar)
    (hm₀ : (1 + Real.sqrt (r * L / ε₀)) * Real.log 4 ≤ (m₀ : ℝ))
    {x y : ℕ → ℕ → E} {L_seq μ_seq : ℕ → ℕ → ℝ} {nStage : ℕ → ℕ}
    (hA_pos : 0 < 2 * R ^ 2 + compositeLyapunov h g xStar (μ_seq 0 0) (x 0 0) (y 0 0) / ε₀)
    (hμ_nn : ∀ j : ℕ, 0 ≤ μ_seq j 0)
    (hstage : ∀ j : ℕ, compA2gdStageCond r L ε₀ R m₀ h g gh xStar x y L_seq μ_seq nStage j ∧
      (compositeLyapunov h g xStar (μ_seq (j + 1) 0) (x (j + 1) 0) (y (j + 1) 0) ≤
        (2 * R ^ 2 + compositeLyapunov h g xStar (μ_seq 0 0) (x 0 0) (y 0 0) / ε₀) *
          stageEps ε₀ (j + 1) ∨ nStage j = stageBudget m₀ j)) :
    let E₀ := compositeLyapunov h g xStar (μ_seq 0 0) (x 0 0) (y 0 0)
    ∃ s : ℕ, compositeLyapunov h g xStar (μ_seq s 0) (x s 0) (y s 0) ≤ tol ∧
      ((∑ j ∈ Finset.range s, nStage j : ℕ) : ℝ) ≤
        ((m₀ : ℝ) + Real.sqrt 2 + 1) * (Real.sqrt 2 + 1) *
          Real.sqrt (2 * (2 * R ^ 2 + E₀ / ε₀) * ε₀ / tol) := by
  intro E₀
  obtain ⟨s, htol_s, hsteps⟩ := exists_stage_le_tol_and_steps_le_sqrt m₀ hA_pos hε₀ htol
  have hE₀_nn : 0 ≤ E₀ := compositeLyapunov_nonneg_of_isMin (hμ_nn 0) hmin _ _
  have hm₀' : (1 + Real.sqrt (r * L / ε₀)) * Real.log (1 / (1 / 4 : ℝ)) ≤ (m₀ : ℝ) := by
    simpa only [one_div_one_div] using hm₀
  refine ⟨s, (multistage_energy_bound_all (s := s)
    (E_stage := fun j ↦ compositeLyapunov h g xStar (μ_seq j 0) (x j 0) (y j 0))
    (E₀ := E₀) (R := R) (ε₀ := ε₀) rfl hE₀_nn hε₀ fun j _ ↦
      (hstage j).2.imp_right fun hfull ↦ compA2gd_stage_full_bound hL hr hε₀ hR (by norm_num)
        hm₀' hh_conv hh_diff hg_conv hg_lsc hmin (hstage j).1 (hμ_nn j) hfull).trans htol_s, ?_⟩
  rw [Nat.cast_sum]
  exact (Finset.sum_le_sum fun j _ ↦ Nat.cast_le.mpr (hstage j).1.2.2.2.1).trans hsteps

/-- Terminal strongly convex linear convergence rate and `O(√(L / μ) ln(1 / tol))` complexity
for composite `A²GD`. -/
theorem compA2gd_strongly_convex_linear_rate {L μ r ε R p₀ : ℝ}
    (hL : 0 < L) (hμ : 0 < μ) (hr : 1 ≤ r) (hε_lb : μ / 2 ≤ ε) (hε_ub : ε ≤ μ)
    (hR : 0 ≤ R) (hp₀ : p₀ ≤ 0) (hfg : StrongConvexOn univ μ (fun z ↦ h z + g z))
    (hh_diff : ∀ z, HasFDerivAt h (innerSL ℝ (gh z)) z)
    (hg_conv : ConvexOn ℝ univ g) (hg_lsc : LowerSemicontinuous g)
    (hmin : IsMinOn (fun z ↦ h z + g z) univ xStar) {x y : ℕ → E} {L_seq μ_seq : ℕ → ℝ}
    (hstep : ∀ i : ℕ, compA2gdStepCond r L ε R g gh xStar x y L_seq μ_seq i)
    (hp : ∀ k : ℕ, cumPerturbFrom (fun i ↦ (1 + Real.sqrt (μ_seq i / L_seq i))⁻¹)
      (fun i ↦ compA2gdStepPerturb (L_seq i) (μ_seq i) ε R h g gh (x i) (y i)) p₀ k ≤ 0) :
    (∀ k : ℕ, compositeLyapunov h g xStar (μ_seq k) (x k) (y k) ≤
      ((1 + Real.sqrt (μ / (2 * r * L)))⁻¹) ^ k *
        (compositeLyapunov h g xStar (μ_seq 0) (x 0) (y 0) - p₀)) ∧
    (∀ tol : ℝ, 0 < tol → tol < 1 →
      let K := Nat.ceil (Real.log (1 / tol) / Real.log (1 + Real.sqrt (μ / (2 * r * L))))
      compositeLyapunov h g xStar (μ_seq K) (x K) (y K) ≤
        tol * (compositeLyapunov h g xStar (μ_seq 0) (x 0) (y 0) - p₀) ∧
      (K : ℝ) ≤ (1 + Real.sqrt (2 * r * L / μ)) * Real.log (1 / tol) + 1) := by
  have hε : 0 < ε := lt_of_lt_of_le (by positivity) hε_lb
  have hE₀ : 0 ≤ compositeLyapunov h g xStar (μ_seq 0) (x 0) (y 0) - p₀ := by
    have h0 := (compA2gdStepCond_iff ..).mp (hstep 0)
    linarith [compositeLyapunov_nonneg_of_isMin (hε.le.trans h0.2.2.1) hmin (x 0) (y 0)]
  have hrate : ∀ k : ℕ, compositeLyapunov h g xStar (μ_seq k) (x k) (y k) ≤
      ((1 + Real.sqrt (μ / (2 * r * L)))⁻¹) ^ k *
        (compositeLyapunov h g xStar (μ_seq 0) (x 0) (y 0) - p₀) := fun k ↦
    le_pow_mul_of_cumPerturbFrom_nonpos
      (E_seq := fun i ↦ compositeLyapunov h g xStar (μ_seq i) (x i) (y i))
      (δ := fun i ↦ (1 + Real.sqrt (μ_seq i / L_seq i))⁻¹)
      (b := fun i ↦ compA2gdStepPerturb (L_seq i) (μ_seq i) ε R h g gh (x i) (y i))
      (p₀ := p₀) (ρ := (1 + Real.sqrt (μ / (2 * r * L)))⁻¹) (fun i _ ↦ by positivity)
      (fun i _ ↦ by
        obtain ⟨hLp, hLu, hμl, _⟩ := (compA2gdStepCond_iff ..).mp (hstep i)
        have hdiv : μ / (2 * r * L) ≤ μ_seq i / L_seq i := by
          rw [show μ / (2 * r * L) = (μ / 2) / (r * L) by ring]
          exact (div_le_div_of_nonneg_left (by positivity) hLp hLu).trans
            (div_le_div_of_nonneg_right (hε_lb.trans hμl) hLp.le)
        exact inv_anti₀ (by positivity) (by linarith [Real.sqrt_le_sqrt hdiv]))
      hE₀
      (fun i _ ↦ by
        obtain ⟨hLp, _, hμl, hμa, hRb, hx, hy⟩ := (compA2gdStepCond_iff ..).mp (hstep i)
        rw [compA2gdStepPerturb_def]; dsimp only; rw [← hx, ← hy]
        exact compositeLyapunov_step_strongConvex_of_eps_le hLp hε hε_ub hμl hμa hR hfg hg_conv
          hg_lsc (hh_diff _) rfl hx rfl hy hRb)
      (hp k)
  refine ⟨hrate, fun tol htol htol1 ↦ ?_⟩
  obtain ⟨hpow, hK⟩ := inv_one_add_sqrt_pow_le_tol hμ hL hr htol htol1
  dsimp only at hpow hK ⊢; exact ⟨(hrate _).trans (mul_le_mul_of_nonneg_right hpow hE₀), hK⟩

/-- Full multi-stage strongly convex `O(√(L / μ) ln(M / tol))` complexity for composite `A²GD`:
pre-terminal halving reaches `sStar` (`μ / 2 < stageEps ε₀ sStar ≤ μ`) in `O(√(ε₀ / μ))` steps
with `E(sStar, 0) ≤ M * E₀`, after which the terminal stage contracts linearly to
`E(sStar, K) / E₀ ≤ tol`. -/
theorem compA2gd_strongly_convex_multistage_complexity {L μ r ε₀ R tol : ℝ} {m₀ : ℕ}
    (hL : 0 < L) (hμ : 0 < μ) (hr : 1 ≤ r) (hμε : μ ≤ ε₀) (hR : 0 ≤ R)
    (htol : 0 < tol) (htol1 : tol < 1) (hfg : StrongConvexOn univ μ (fun z ↦ h z + g z))
    (hh_diff : ∀ z, HasFDerivAt h (innerSL ℝ (gh z)) z)
    (hg_conv : ConvexOn ℝ univ g) (hg_lsc : LowerSemicontinuous g)
    (hmin : IsMinOn (fun z ↦ h z + g z) univ xStar)
    (hm₀ : (1 + Real.sqrt (r * L / ε₀)) * Real.log 4 ≤ (m₀ : ℝ))
    {x y : ℕ → ℕ → E} {L_seq μ_seq : ℕ → ℕ → ℝ} {nStage : ℕ → ℕ}
    (hE₀_pos : 0 < compositeLyapunov h g xStar (μ_seq 0 0) (x 0 0) (y 0 0))
    (hpre : ∀ j : ℕ, μ < stageEps ε₀ j →
      compA2gdStageCond r L ε₀ R m₀ h g gh xStar x y L_seq μ_seq nStage j ∧
      (compositeLyapunov h g xStar (μ_seq (j + 1) 0) (x (j + 1) 0) (y (j + 1) 0) /
          compositeLyapunov h g xStar (μ_seq 0 0) (x 0 0) (y 0 0) ≤
        (R ^ 2 + 1) * stageEps ε₀ (j + 1) ∨ nStage j = stageBudget m₀ j))
    (hstep : ∀ s : ℕ, μ / 2 < stageEps ε₀ s → stageEps ε₀ s ≤ μ →
      ∀ i : ℕ, compA2gdStepCond r L (stageEps ε₀ s) R g gh xStar (x s) (y s)
        (L_seq s) (μ_seq s) i)
    (hp : ∀ s : ℕ, μ / 2 < stageEps ε₀ s → stageEps ε₀ s ≤ μ →
      ∀ k : ℕ, cumPerturbFrom (fun i ↦ (1 + Real.sqrt (μ_seq s i / L_seq s i))⁻¹)
        (fun i ↦ compA2gdStepPerturb (L_seq s i) (μ_seq s i) (stageEps ε₀ s) R h g gh
          (x s i) (y s i)) 0 k ≤ 0) :
    let E₀ := compositeLyapunov h g xStar (μ_seq 0 0) (x 0 0) (y 0 0)
    let M := max 1 (max ((R ^ 2 + 1) * μ) ((2 * R ^ 2 / E₀ + 1 / ε₀) * μ))
    ∃ sStar K : ℕ,
      μ / 2 < stageEps ε₀ sStar ∧ stageEps ε₀ sStar ≤ μ ∧
      compositeLyapunov h g xStar (μ_seq sStar K) (x sStar K) (y sStar K) / E₀ ≤ tol ∧
      (((∑ j ∈ Finset.range sStar, nStage j) + K : ℕ) : ℝ) ≤
        ((m₀ : ℝ) + Real.sqrt 2 + 1) * (Real.sqrt 2 + 1) * Real.sqrt (2 * ε₀ / μ) +
          (1 + Real.sqrt (2 * r * L / μ)) * Real.log (M / tol) + 1 := by
  intro E₀ M
  have hε₀ : 0 < ε₀ := hμ.trans_le hμε
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  obtain ⟨sStar, hgt, hle, hpre_lt, hpre_sum⟩ := exists_terminal_stage_of_pos m₀ hμ hμε
  have hEs_le_max :
      compositeLyapunov h g xStar (μ_seq sStar 0) (x sStar 0) (y sStar 0) ≤
        max ((R ^ 2 + 1) * E₀) (2 * R ^ 2 + E₀ / ε₀) * stageEps ε₀ sStar :=
    multistage_energy_bound_paper_trigger
      (E_stage := fun j ↦ compositeLyapunov h g xStar (μ_seq j 0) (x j 0) (y j 0))
      rfl hE₀_pos.le hε₀ fun j hj ↦ by
        rcases (hpre j (hpre_lt j hj)).2 with hearly | hfull
        · left
          have h := (div_le_iff₀ hE₀_pos).mp hearly
          linarith
        · right
          exact compA2gd_stage_full_bound_of_strongConvex hL hμ hr_pos hε₀ hR hm₀ hfg hh_diff
            hg_conv hg_lsc hmin (hpre j (hpre_lt j hj)).1 hfull
  have hM_ge : 1 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := zero_lt_one.trans_le hM_ge
  have hEs_le_M :
      compositeLyapunov h g xStar (μ_seq sStar 0) (x sStar 0) (y sStar 0) ≤ M * E₀ := by
    have hA_nn : 0 ≤ max ((R ^ 2 + 1) * E₀) (2 * R ^ 2 + E₀ / ε₀) :=
      le_trans (by positivity) (le_max_left _ _)
    have h1 : max ((R ^ 2 + 1) * E₀) (2 * R ^ 2 + E₀ / ε₀) * stageEps ε₀ sStar ≤
        max ((R ^ 2 + 1) * E₀) (2 * R ^ 2 + E₀ / ε₀) * μ :=
      mul_le_mul_of_nonneg_left hle hA_nn
    have h2 : max ((R ^ 2 + 1) * E₀) (2 * R ^ 2 + E₀ / ε₀) * μ ≤ M * E₀ := by
      rw [max_mul_of_nonneg _ _ hμ.le]
      refine max_le ?_ ?_
      · have hle1 : (R ^ 2 + 1) * μ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
        nlinarith
      · have hle2 : (2 * R ^ 2 / E₀ + 1 / ε₀) * μ ≤ M :=
          (le_max_right _ _).trans (le_max_right _ _)
        have hmul := mul_le_mul_of_nonneg_right hle2 hE₀_pos.le
        have heq : (2 * R ^ 2 / E₀ + 1 / ε₀) * μ * E₀ = (2 * R ^ 2 + E₀ / ε₀) * μ := by
          have hE₀_ne : E₀ ≠ 0 := hE₀_pos.ne'
          field_simp [hE₀_ne, hε₀.ne']
        linarith
    exact hEs_le_max.trans (h1.trans h2)
  have htolM_pos : 0 < tol / M := div_pos htol hM_pos
  have htolM_lt : tol / M < 1 := (div_le_self htol.le hM_ge).trans_lt htol1
  have hdiv_eq : (1 : ℝ) / (tol / M) = M / tol := by field_simp [htol.ne', hM_pos.ne']
  have hlin := (compA2gd_strongly_convex_linear_rate hL hμ hr hgt.le hle hR le_rfl hfg hh_diff
    hg_conv hg_lsc hmin (hstep sStar hgt hle) (hp sStar hgt hle)).2 (tol / M) htolM_pos htolM_lt
  dsimp only at hlin
  rw [hdiv_eq, sub_zero] at hlin
  set K : ℕ := Nat.ceil (Real.log (M / tol) / Real.log (1 + Real.sqrt (μ / (2 * r * L))))
  have hfinal : compositeLyapunov h g xStar (μ_seq sStar K) (x sStar K) (y sStar K) ≤ tol * E₀ := by
    calc compositeLyapunov h g xStar (μ_seq sStar K) (x sStar K) (y sStar K)
        ≤ (tol / M) * compositeLyapunov h g xStar (μ_seq sStar 0) (x sStar 0) (y sStar 0) := hlin.1
      _ ≤ (tol / M) * (M * E₀) := mul_le_mul_of_nonneg_left hEs_le_M htolM_pos.le
      _ = tol * E₀ := by field_simp [hM_pos.ne']
  refine ⟨sStar, K, hgt, hle, (div_le_iff₀ hE₀_pos).mpr hfinal, ?_⟩
  rw [Nat.cast_add, Nat.cast_sum]
  have hsum : (∑ j ∈ Finset.range sStar, (nStage j : ℝ)) ≤
      ∑ j ∈ Finset.range sStar, (stageBudget m₀ j : ℝ) :=
    Finset.sum_le_sum fun j hj ↦
      Nat.cast_le.mpr (hpre j (hpre_lt j (Finset.mem_range.mp hj))).1.2.2.2.1
  linarith [hsum.trans hpre_sum, hlin.2]

end CompositeConvergence

/-! ### 5. Executable composite `A²GD` inner stage -/

section ExecutableCompositeInner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Iterate state of an inner stage of composite `A²GD`. -/
@[ext]
structure CompA2gdState (E : Type*) where
  /-- Current primal proximal iterate `x_k`. -/
  x : E
  /-- Current auxiliary momentum iterate `y_k`. -/
  y : E
  /-- Candidate smoothness estimate `L_k` entering the step. -/
  lipCand : ℝ
  /-- Adaptive strong-convexity estimate `μ_k` entering the step. -/
  muEst : ℝ
  /-- Carried cumulative perturbation `p_k`. -/
  cumPert : ℝ

/-- One backtracking update on candidate `(L_cur, μ_cur)`. -/
noncomputable def compA2gdBacktrackStep (r ε R : ℝ) (h g : E → ℝ) (gh : E → E)
    (s : CompA2gdState E) (cur : ℝ × ℝ) : ℝ × ℝ :=
  let α := Real.sqrt (cur.2 / cur.1)
  let xNext := compositeStepX α cur.1 gh g s.x s.y
  let qNext := compositeSubgrad α cur.1 gh g s.x s.y
  let yNext := compositeStepY α cur.2 gh qNext xNext s.y
  let b1 := compA2gdPerturbOne cur.1 h gh s.x xNext
  let b2 := compA2gdPerturbTwo cur.1 cur.2 (compA2gdRadiusSq ε cur.2 R) gh s.x xNext yNext qNext
  if (1 + α)⁻¹ * (s.cumPert + compA2gdStepPerturb cur.1 cur.2 ε R h g gh s.x s.y) ≤ 0 then cur
  else (if b1 ≤ 0 then cur.1
          else adaptiveBacktrackStep r cur.1 (bregmanLineSearchRatio cur.1 h gh s.x xNext),
        if b2 ≤ 0 then cur.2 else max ε (cur.2 / 2))

theorem compA2gdBacktrackStep_def (r ε R : ℝ) (h g : E → ℝ) (gh : E → E)
    (s : CompA2gdState E) (cur : ℝ × ℝ) :
    compA2gdBacktrackStep r ε R h g gh s cur =
      let α := Real.sqrt (cur.2 / cur.1)
      let xNext := compositeStepX α cur.1 gh g s.x s.y
      let qNext := compositeSubgrad α cur.1 gh g s.x s.y
      let yNext := compositeStepY α cur.2 gh qNext xNext s.y
      let b1 := compA2gdPerturbOne cur.1 h gh s.x xNext
      let b2 := compA2gdPerturbTwo cur.1 cur.2 (compA2gdRadiusSq ε cur.2 R) gh s.x xNext yNext
        qNext
      if (1 + α)⁻¹ * (s.cumPert + compA2gdStepPerturb cur.1 cur.2 ε R h g gh s.x s.y) ≤ 0 then cur
      else (if b1 ≤ 0 then cur.1
              else adaptiveBacktrackStep r cur.1 (bregmanLineSearchRatio cur.1 h gh s.x xNext),
            if b2 ≤ 0 then cur.2 else max ε (cur.2 / 2)) := by rfl

/-- Backtracking trial sequence starting from `(s.lipCand, s.muEst)`. -/
noncomputable def compA2gdBacktrackIter (r ε R : ℝ) (h g : E → ℝ) (gh : E → E)
    (s : CompA2gdState E) : ℕ → ℝ × ℝ
  | 0 => (s.lipCand, s.muEst)
  | n + 1 => compA2gdBacktrackStep r ε R h g gh s (compA2gdBacktrackIter r ε R h g gh s n)

@[simp, grind =] theorem compA2gdBacktrackIter_zero (r ε R : ℝ) (h g : E → ℝ) (gh : E → E)
    (s : CompA2gdState E) : compA2gdBacktrackIter r ε R h g gh s 0 = (s.lipCand, s.muEst) := by rfl
@[simp, grind =] theorem compA2gdBacktrackIter_succ (r ε R : ℝ) (h g : E → ℝ) (gh : E → E)
    (s : CompA2gdState E) (n : ℕ) : compA2gdBacktrackIter r ε R h g gh s (n + 1) =
      compA2gdBacktrackStep r ε R h g gh s (compA2gdBacktrackIter r ε R h g gh s n) := by rfl

/-- Selected `(L_used, μ_used)` pair returned by the composite backtracking search at state `s`. -/
noncomputable def compA2gdBacktrack (r ε R : ℝ) (h g : E → ℝ) (gh : E → E)
    (s : CompA2gdState E) : ℝ × ℝ := by
  classical
  exact if hex : ∃ n : ℕ,
      let cur := compA2gdBacktrackIter r ε R h g gh s n
      (1 + Real.sqrt (cur.2 / cur.1))⁻¹ *
        (s.cumPert + compA2gdStepPerturb cur.1 cur.2 ε R h g gh s.x s.y) ≤ 0
    then compA2gdBacktrackIter r ε R h g gh s (Nat.find hex) else (s.lipCand, s.muEst)

theorem compA2gdBacktrack_def (r ε R : ℝ) (h g : E → ℝ) (gh : E → E) (s : CompA2gdState E) :
    compA2gdBacktrack r ε R h g gh s =
      (by classical
          exact if hex : ∃ n : ℕ,
              let cur := compA2gdBacktrackIter r ε R h g gh s n
              (1 + Real.sqrt (cur.2 / cur.1))⁻¹ *
                (s.cumPert + compA2gdStepPerturb cur.1 cur.2 ε R h g gh s.x s.y) ≤ 0
            then compA2gdBacktrackIter r ε R h g gh s (Nat.find hex)
            else (s.lipCand, s.muEst)) := by rfl

/-- One complete inner-stage iteration of composite `A²GD`. -/
noncomputable def compA2gdInnerStep (r ε R : ℝ) (h g : E → ℝ) (gh : E → E)
    (s : CompA2gdState E) : CompA2gdState E :=
  let used := compA2gdBacktrack r ε R h g gh s
  let α := Real.sqrt (used.2 / used.1)
  let xNext := compositeStepX α used.1 gh g s.x s.y
  let yNext := compositeStepY α used.2 gh (compositeSubgrad α used.1 gh g s.x s.y) xNext s.y
  { x := xNext, y := yNext, lipCand := used.1, muEst := used.2,
    cumPert := (1 + α)⁻¹ * (s.cumPert + compA2gdStepPerturb used.1 used.2 ε R h g gh s.x s.y) }

theorem compA2gdInnerStep_def (r ε R : ℝ) (h g : E → ℝ) (gh : E → E) (s : CompA2gdState E) :
    compA2gdInnerStep r ε R h g gh s =
      let used := compA2gdBacktrack r ε R h g gh s
      let α := Real.sqrt (used.2 / used.1)
      let xNext := compositeStepX α used.1 gh g s.x s.y
      let yNext := compositeStepY α used.2 gh (compositeSubgrad α used.1 gh g s.x s.y) xNext s.y
      { x := xNext, y := yNext, lipCand := used.1, muEst := used.2,
        cumPert := (1 + α)⁻¹ *
          (s.cumPert + compA2gdStepPerturb used.1 used.2 ε R h g gh s.x s.y) } := by rfl
theorem compA2gdInnerStep_x (r ε R : ℝ) (h g : E → ℝ) (gh : E → E) (s : CompA2gdState E) :
    (compA2gdInnerStep r ε R h g gh s).x = compositeStepX
      (Real.sqrt ((compA2gdBacktrack r ε R h g gh s).2 / (compA2gdBacktrack r ε R h g gh s).1))
      (compA2gdBacktrack r ε R h g gh s).1 gh g s.x s.y := by rfl
theorem compA2gdInnerStep_y (r ε R : ℝ) (h g : E → ℝ) (gh : E → E) (s : CompA2gdState E) :
    (compA2gdInnerStep r ε R h g gh s).y =
      let used := compA2gdBacktrack r ε R h g gh s
      compositeStepY (Real.sqrt (used.2 / used.1)) used.2 gh
        (compositeSubgrad (Real.sqrt (used.2 / used.1)) used.1 gh g s.x s.y)
        (compA2gdInnerStep r ε R h g gh s).x s.y := by rfl
@[simp, grind =] theorem compA2gdInnerStep_lipCand (r ε R : ℝ) (h g : E → ℝ) (gh : E → E)
    (s : CompA2gdState E) :
    (compA2gdInnerStep r ε R h g gh s).lipCand = (compA2gdBacktrack r ε R h g gh s).1 := by rfl
@[simp, grind =] theorem compA2gdInnerStep_muEst (r ε R : ℝ) (h g : E → ℝ) (gh : E → E)
    (s : CompA2gdState E) :
    (compA2gdInnerStep r ε R h g gh s).muEst = (compA2gdBacktrack r ε R h g gh s).2 := by rfl
theorem compA2gdInnerStep_cumPert (r ε R : ℝ) (h g : E → ℝ) (gh : E → E) (s : CompA2gdState E) :
    (compA2gdInnerStep r ε R h g gh s).cumPert =
      let used := compA2gdBacktrack r ε R h g gh s
      (1 + Real.sqrt (used.2 / used.1))⁻¹ *
        (s.cumPert + compA2gdStepPerturb used.1 used.2 ε R h g gh s.x s.y) := by rfl

/-- Trajectory of inner-stage composite `A²GD` iterates starting from `(x₀, y₀, L₀, μ₀, 0)`. -/
noncomputable def compA2gdInnerRun (r ε R L₀ μ₀ : ℝ) (h g : E → ℝ) (gh : E → E)
    (x₀ y₀ : E) : ℕ → CompA2gdState E
  | 0 => ⟨x₀, y₀, L₀, μ₀, 0⟩
  | k + 1 => compA2gdInnerStep r ε R h g gh (compA2gdInnerRun r ε R L₀ μ₀ h g gh x₀ y₀ k)

@[simp, grind =] theorem compA2gdInnerRun_zero (r ε R L₀ μ₀ : ℝ) (h g : E → ℝ) (gh : E → E)
    (x₀ y₀ : E) : compA2gdInnerRun r ε R L₀ μ₀ h g gh x₀ y₀ 0 = ⟨x₀, y₀, L₀, μ₀, 0⟩ := by rfl
@[simp, grind =] theorem compA2gdInnerRun_succ (r ε R L₀ μ₀ : ℝ) (h g : E → ℝ) (gh : E → E)
    (x₀ y₀ : E) (k : ℕ) : compA2gdInnerRun r ε R L₀ μ₀ h g gh x₀ y₀ (k + 1) =
      compA2gdInnerStep r ε R h g gh (compA2gdInnerRun r ε R L₀ μ₀ h g gh x₀ y₀ k) := by rfl

private lemma exists_lt_pow_of_one_lt {r : ℝ} (hr : 1 < r) (M : ℝ) : ∃ N : ℕ, M < r ^ N := by
  obtain ⟨N, hN⟩ := exists_nat_gt (M / (r - 1))
  have hbern := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ r - 1) N
  rw [add_sub_cancel] at hbern; exact ⟨N, by linarith [(div_lt_iff₀ (sub_pos.mpr hr)).mp hN]⟩

private lemma cavalcanti_step_of_perturbOne_pos {L r L_cur : ℝ} {h : E → ℝ} {gh : E → E}
    {x xNext : E} (hL : 0 < L) (hr : 1 < r) (hLcur : 0 < L_cur) (hh_conv : ConvexOn ℝ univ h)
    (hsmooth : TauCeti.HasLipschitzGrad L h gh) (hp : 0 < compA2gdPerturbOne L_cur h gh x xNext) :
    r * L_cur < adaptiveBacktrackStep r L_cur (bregmanLineSearchRatio L_cur h gh x xNext) ∧
      adaptiveBacktrackStep r L_cur (bregmanLineSearchRatio L_cur h gh x xNext) ≤ r * L := by
  rw [compA2gdPerturbOne_apply] at hp
  have hconv_breg : 0 ≤ bregmanDivergence h x xNext := by
    rw [bregmanDivergence_eq_inner (hsmooth.hasFDerivAt xNext) x]
    linarith [hh_conv.add_inner_le_of_hasFDerivAt (hsmooth.hasFDerivAt xNext) x]
  have hgnorm_pos : 0 < ‖gh xNext - gh x‖ ^ 2 := lt_of_not_ge fun hgn ↦ by
    rw [le_antisymm hgn (sq_nonneg _), mul_zero] at hp; linarith
  have hg_ne : gh xNext ≠ gh x := fun heq ↦ by
    rw [heq, sub_self, norm_zero, sq, mul_zero] at hgnorm_pos; exact lt_irrefl 0 hgnorm_pos
  have hbreg_pos : 0 < bregmanDivergence h x xNext := lt_of_lt_of_le (by positivity)
    (div_two_mul_norm_grad_sub_sq_le_bregmanDivergence_of_le hL hh_conv hsmooth le_rfl x xNext)
  have hv_lt : bregmanLineSearchRatio L_cur h gh x xNext < 1 := by
    rw [bregmanLineSearchRatio_apply, div_lt_one hgnorm_pos]
    have hm := mul_lt_mul_of_pos_left (sub_pos.1 hp) (by positivity : 0 < 2 * L_cur)
    rwa [← mul_assoc, mul_one_div_cancel (by positivity : 2 * L_cur ≠ 0), one_mul] at hm
  exact adaptiveBacktrackStep_gt_and_le_of_ratio_lt_one hL hr hLcur hh_conv hsmooth hg_ne
    hbreg_pos hv_lt

private lemma compA2gdBacktrack_spec {L r ε R : ℝ} {h g : E → ℝ} {gh : E → E}
    (hL : 0 < L) (hr : 1 < r) (hε : 0 < ε) (hh_conv : ConvexOn ℝ univ h)
    (hsmooth : TauCeti.HasLipschitzGrad L h gh) {s : CompA2gdState E}
    (hL_pos : 0 < s.lipCand) (hμ_ge : ε ≤ s.muEst) (hp_le : s.cumPert ≤ 0) :
    let used := compA2gdBacktrack r ε R h g gh s
    0 < used.1 ∧ used.1 ≤ max s.lipCand (r * L) ∧ ε ≤ used.2 ∧ used.2 ≤ s.muEst ∧
      (1 + Real.sqrt (used.2 / used.1))⁻¹ *
        (s.cumPert + compA2gdStepPerturb used.1 used.2 ε R h g gh s.x s.y) ≤ 0 := by
  classical
  let iter := compA2gdBacktrackIter r ε R h g gh s
  let stop : ℕ → Prop := fun n ↦
    (1 + Real.sqrt ((iter n).2 / (iter n).1))⁻¹ *
      (s.cumPert + compA2gdStepPerturb (iter n).1 (iter n).2 ε R h g gh s.x s.y) ≤ 0
  let b1Of : ℕ → ℝ := fun n ↦ compA2gdPerturbOne (iter n).1 h gh s.x
    (compositeStepX (Real.sqrt ((iter n).2 / (iter n).1)) (iter n).1 gh g s.x s.y)
  let b2Of : ℕ → ℝ := fun n ↦
    let α := Real.sqrt ((iter n).2 / (iter n).1)
    let xN := compositeStepX α (iter n).1 gh g s.x s.y
    compA2gdPerturbTwo (iter n).1 (iter n).2 (compA2gdRadiusSq ε (iter n).2 R) gh s.x xN
      (compositeStepY α (iter n).2 gh (compositeSubgrad α (iter n).1 gh g s.x s.y) xN s.y)
      (compositeSubgrad α (iter n).1 gh g s.x s.y)
  have hinv : ∀ n : ℕ, 0 < (iter n).1 ∧ (iter n).1 ≤ max s.lipCand (r * L) ∧
      ε ≤ (iter n).2 ∧ (iter n).2 ≤ s.muEst := by
    intro n; induction n with
    | zero => exact ⟨hL_pos, le_max_left _ _, hμ_ge, le_rfl⟩
    | succ n ih =>
      obtain ⟨hL1, hL2, hμ1, hμ2⟩ := ih
      dsimp only [iter]; rw [compA2gdBacktrackIter_succ, compA2gdBacktrackStep_def]; dsimp only
      split_ifs with hstop hb1 hb2
      · exact ⟨hL1, hL2, hμ1, hμ2⟩
      · exact ⟨hL1, hL2, hμ1, hμ2⟩
      · exact ⟨hL1, hL2, le_max_left _ _, max_le hμ_ge (by linarith)⟩
      · obtain ⟨hgt, hle⟩ := cavalcanti_step_of_perturbOne_pos hL hr hL1 hh_conv hsmooth
          (not_le.1 hb1)
        exact ⟨(mul_pos (zero_lt_one.trans hr) hL1).trans hgt, hle.trans (le_max_right _ _),
          hμ1, hμ2⟩
      · obtain ⟨hgt, hle⟩ := cavalcanti_step_of_perturbOne_pos hL hr hL1 hh_conv hsmooth
          (not_le.1 hb1)
        exact ⟨(mul_pos (zero_lt_one.trans hr) hL1).trans hgt, hle.trans (le_max_right _ _),
          le_max_left _ _, max_le hμ_ge (by linarith)⟩
  obtain ⟨N_L, hNL⟩ := exists_lt_pow_of_one_lt hr (L / s.lipCand)
  obtain ⟨N_μ, hNμ⟩ := exists_lt_pow_of_one_lt (by norm_num : (1 : ℝ) < 2) (s.muEst / ε)
  let cL : ℕ → ℕ := Nat.rec 0 fun n acc ↦ if ¬ stop n ∧ 0 < b1Of n then acc + 1 else acc
  let cμ : ℕ → ℕ := Nat.rec 0 fun n acc ↦ if ¬ stop n ∧ 0 < b2Of n then acc + 1 else acc
  have hcount : ∀ n : ℕ, r ^ cL n * s.lipCand ≤ (iter n).1 ∧
      (iter n).2 ≤ max ε (s.muEst / (2 : ℝ) ^ cμ n) ∧ cL n ≤ N_L ∧ cμ n ≤ N_μ := by
    intro n; induction n with
    | zero => exact ⟨by simp [cL, iter], by simp [cμ, iter], Nat.zero_le _, Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨hLr, hμr, hcL, hcμ⟩ := ih; obtain ⟨hL1, _, hμ1, _⟩ := hinv n
      have hL_step : r ^ cL (n + 1) * s.lipCand ≤ (iter (n + 1)).1 ∧ cL (n + 1) ≤ N_L := by
        by_cases h1 : ¬ stop n ∧ 0 < b1Of n
        · have hcL_lt : cL n < N_L := lt_of_not_ge fun hge ↦ by
            have hLle : L ≤ (iter n).1 := (((div_lt_iff₀ hL_pos).mp hNL).le).trans
              ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr.le hge) hL_pos.le).trans hLr)
            have hb1_le := div_two_mul_norm_grad_sub_sq_le_bregmanDivergence_of_le hL hh_conv
              hsmooth hLle s.x
              (compositeStepX (Real.sqrt ((iter n).2 / (iter n).1)) (iter n).1 gh g s.x s.y)
            have hp1 := h1.2; dsimp only [b1Of] at hp1; rw [compA2gdPerturbOne_apply] at hp1
            linarith
          have hiter_eq : (iter (n + 1)).1 = adaptiveBacktrackStep r (iter n).1
              (bregmanLineSearchRatio (iter n).1 h gh s.x
                (compositeStepX (Real.sqrt ((iter n).2 / (iter n).1)) (iter n).1
                  gh g s.x s.y)) := by
            dsimp only [iter]; rw [compA2gdBacktrackIter_succ, compA2gdBacktrackStep_def]
            have hst : ¬ stop n := h1.1; have hnb1 : ¬ b1Of n ≤ 0 := not_le.2 h1.2
            simp only [hst, hnb1, ↓reduceIte, stop, b1Of, iter]
          obtain ⟨hgt, _⟩ := cavalcanti_step_of_perturbOne_pos hL hr hL1 hh_conv hsmooth h1.2
          rw [show cL (n + 1) = cL n + 1 by simp [cL, h1], hiter_eq, pow_succ']
          exact ⟨by nlinarith [mul_le_mul_of_nonneg_left hLr (zero_lt_one.trans hr).le],
            Nat.succ_le_of_lt hcL_lt⟩
        · have hiter_eq : (iter (n + 1)).1 = (iter n).1 := by
            dsimp only [iter]; rw [compA2gdBacktrackIter_succ, compA2gdBacktrackStep_def]
            by_cases hst : stop n
            · simp only [hst, ↓reduceIte, stop, iter]
            · have hb1_le : b1Of n ≤ 0 := not_lt.1 fun hp1 ↦ h1 ⟨hst, hp1⟩
              simp only [hst, hb1_le, ↓reduceIte, stop, b1Of, iter]
          rw [show cL (n + 1) = cL n by simp [cL, h1], hiter_eq]; exact ⟨hLr, hcL⟩
      have hμ_step : (iter (n + 1)).2 ≤ max ε (s.muEst / (2 : ℝ) ^ cμ (n + 1)) ∧
          cμ (n + 1) ≤ N_μ := by
        by_cases h2 : ¬ stop n ∧ 0 < b2Of n
        · have hcμ_lt : cμ n < N_μ := lt_of_not_ge fun hge ↦ by
            have hpow := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hge
            have hdiv : s.muEst / (2 : ℝ) ^ cμ n ≤ ε := (div_le_iff₀ (by positivity)).mpr
              ((((div_lt_iff₀ hε).mp hNμ).le).trans
                ((mul_le_mul_of_nonneg_right hpow hε.le).trans_eq (mul_comm _ _)))
            have hμeq : (iter n).2 = ε := le_antisymm (hμr.trans (max_le le_rfl hdiv)) hμ1
            have hrad0 : compA2gdRadiusSq ε (iter n).2 R = 0 := by
              rw [hμeq, compA2gdRadiusSq_apply, div_self hε.ne', sub_self, zero_mul]
            have hb2_le : b2Of n ≤ 0 := compA2gdPerturbTwo_nonpos_of_radiusSq_nonpos hL1
              (hε.le.trans hμ1) hrad0.le gh s.x _ _ _
            linarith [h2.2]
          have hiter_eq : (iter (n + 1)).2 = max ε ((iter n).2 / 2) := by
            dsimp only [iter]; rw [compA2gdBacktrackIter_succ, compA2gdBacktrackStep_def]
            have hst : ¬ stop n := h2.1; have hnb2 : ¬ b2Of n ≤ 0 := not_le.2 h2.2
            simp only [hst, hnb2, ↓reduceIte, stop, b2Of, iter]
          rw [show cμ (n + 1) = cμ n + 1 by simp [cμ, h2], hiter_eq, pow_succ]
          refine ⟨max_le (le_max_left _ _) ?_, Nat.succ_le_of_lt hcμ_lt⟩
          rcases le_max_iff.mp hμr with hle_eps | hle_pow
          · exact (by linarith : (iter n).2 / 2 ≤ ε).trans (le_max_left _ _)
          · rw [← div_div]; exact (div_le_div_of_nonneg_right hle_pow (by norm_num)).trans
              (le_max_right _ _)
        · have hiter_eq : (iter (n + 1)).2 = (iter n).2 := by
            dsimp only [iter]; rw [compA2gdBacktrackIter_succ, compA2gdBacktrackStep_def]
            by_cases hst : stop n
            · simp only [hst, ↓reduceIte, stop, iter]
            · have hb2_le : b2Of n ≤ 0 := not_lt.1 fun hp2 ↦ h2 ⟨hst, hp2⟩
              simp only [hst, hb2_le, ↓reduceIte, stop, b2Of, iter]
          rw [show cμ (n + 1) = cμ n by simp [cμ, h2], hiter_eq]; exact ⟨hμr, hcμ⟩
      exact ⟨hL_step.1, hμ_step.1, hL_step.2, hμ_step.2⟩
  have hex : ∃ n : ℕ, stop n := by
    by_contra hno; push Not at hno
    have hsum_ge : ∀ n : ℕ, n ≤ cL n + cμ n := by
      intro n; induction n with
      | zero => exact Nat.zero_le _
      | succ n ih =>
        have hpos : 0 < b1Of n ∨ 0 < b2Of n := by
          by_contra hboth; push Not at hboth
          have hst := hno n; dsimp only [stop] at hst; rw [compA2gdStepPerturb_def] at hst
          exact hst (mul_nonpos_of_nonneg_of_nonpos (by positivity)
            (by dsimp only [b1Of, b2Of] at hboth; linarith))
        have h1 : cL n ≤ cL (n + 1) := by dsimp only [cL]; split_ifs <;> omega
        have h2 : cμ n ≤ cμ (n + 1) := by dsimp only [cμ]; split_ifs <;> omega
        rcases hpos with hb1 | hb2
        · have : cL (n + 1) = cL n + 1 := by simp [cL, hno n, hb1]
          omega
        · have : cμ (n + 1) = cμ n + 1 := by simp [cμ, hno n, hb2]
          omega
    have := hsum_ge (N_L + N_μ + 1); have := hcount (N_L + N_μ + 1); omega
  dsimp only; rw [compA2gdBacktrack_def]; split_ifs with hex'
  · obtain ⟨h1, h2, h3, h4⟩ := hinv (Nat.find hex'); exact ⟨h1, h2, h3, h4, Nat.find_spec hex'⟩
  · exact (hex' hex).elim

/-- Global invariants of `compA2gdInnerRun` along an inner stage. -/
theorem compA2gdInnerRun_invariants {L r ε R L₀ μ₀ : ℝ} {h g : E → ℝ} {gh : E → E}
    (hL : 0 < L) (hr : 1 < r) (hε : 0 < ε) (hL₀ : 0 < L₀) (hεμ₀ : ε ≤ μ₀)
    (hh_conv : ConvexOn ℝ univ h) (hsmooth : TauCeti.HasLipschitzGrad L h gh) (x₀ y₀ : E) (k : ℕ) :
    let run := compA2gdInnerRun r ε R L₀ μ₀ h g gh x₀ y₀
    let used := fun i ↦ compA2gdBacktrack r ε R h g gh (run i)
    0 < (run k).lipCand ∧ (run k).lipCand ≤ max L₀ (r * L) ∧
      0 < (used k).1 ∧ (used k).1 ≤ max L₀ (r * L) ∧
      ε ≤ (used k).2 ∧ (used k).2 ≤ (run k).muEst ∧ (run k).muEst ≤ μ₀ ∧
      (run (k + 1)).muEst ≤ (run k).muEst ∧ (run k).cumPert ≤ 0 ∧
      (run k).cumPert = cumPerturbFrom
        (fun i ↦ (1 + Real.sqrt ((used i).2 / (used i).1))⁻¹)
        (fun i ↦ compA2gdStepPerturb (used i).1 (used i).2 ε R h g gh (run i).x (run i).y)
        0 k := by
  let run := compA2gdInnerRun r ε R L₀ μ₀ h g gh x₀ y₀
  let used := fun i ↦ compA2gdBacktrack r ε R h g gh (run i)
  have hcore : ∀ n : ℕ, 0 < (run n).lipCand ∧ (run n).lipCand ≤ max L₀ (r * L) ∧
      ε ≤ (run n).muEst ∧ (run n).muEst ≤ μ₀ ∧ (run n).cumPert ≤ 0 ∧
      (run n).cumPert = cumPerturbFrom
        (fun i ↦ (1 + Real.sqrt ((used i).2 / (used i).1))⁻¹)
        (fun i ↦ compA2gdStepPerturb (used i).1 (used i).2 ε R h g gh (run i).x (run i).y)
        0 n := by
    intro n; induction n with
    | zero => exact ⟨hL₀, le_max_left _ _, hεμ₀, le_rfl, le_rfl, by simp [run]⟩
    | succ n ih =>
      obtain ⟨hLc_pos, hLc_le, hμ_ge, hμ_le, hp_le, hp_eq⟩ := ih
      obtain ⟨hLu_pos, hLu_le, hμu_ge, hμu_le, hp_next⟩ :=
        compA2gdBacktrack_spec (R := R) (g := g) hL hr hε hh_conv hsmooth hLc_pos hμ_ge hp_le
      exact ⟨hLu_pos, hLu_le.trans (max_le hLc_le (le_max_right _ _)), hμu_ge, hμu_le.trans hμ_le,
        by change (compA2gdInnerStep r ε R h g gh (run n)).cumPert ≤ 0
           rw [compA2gdInnerStep_cumPert]; exact hp_next,
        by rw [cumPerturbFrom_succ, ← hp_eq]; rfl⟩
  obtain ⟨hLc_pos, hLc_le, hμ_ge, hμ_le, hp_le, hp_eq⟩ := hcore k
  obtain ⟨hLu_pos, hLu_le, hμu_ge, hμu_le, _⟩ :=
    compA2gdBacktrack_spec (R := R) (g := g) hL hr hε hh_conv hsmooth hLc_pos hμ_ge hp_le
  exact ⟨hLc_pos, hLc_le, hLu_pos, hLu_le.trans (max_le hLc_le (le_max_right _ _)),
    hμu_ge, hμu_le, hμ_le, by simpa [run, compA2gdInnerRun_succ] using hμu_le, hp_le, hp_eq⟩

end ExecutableCompositeInner

end Papers.arxiv_2601_19013
