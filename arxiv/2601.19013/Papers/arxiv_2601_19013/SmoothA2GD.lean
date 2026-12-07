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
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Smooth Adaptive Accelerated Gradient Descent (`A²GD`)

Formalizes smooth adaptive accelerated gradient descent (`A²GD`) from Section 3 and Appendix B of
Zeyi Xu and Long Chen, *Adaptive Accelerated Gradient Descent Methods for Convex Optimization*
(`arXiv:2601.19013v2`, 2026-02-08): perturbations and adaptive `μ_k` scaling, one-step convex and
strongly convex Lyapunov bounds, single-inner-stage convergence, multi-stage `O(1 / k_s^2)`,
`O(√(1 / tol))`, and `O(√(L / μ) ln(1 / tol))` complexity, an executable inner-stage algorithm
with provably terminating backtracking, and non-degenerate 2D benchmarks on
`EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- **Perturbations and adaptive `μ_k` candidate**: `a2gdRadiusSq`, `a2gdRadiusSqPos`,
  `a2gdPerturbOne`, `a2gdPerturbTwo`, `a2gdPerturbTwo_nonpos_of_radiusSq_nonpos`,
  `a2gdMuCandidate`, `a2gdMuCandidate_lt_of_perturbTwo_pos`.
- **One-step Lyapunov inequalities**: `hnagLyapunov_step_convex_le`,
  `hnagLyapunov_step_strongConvex_le`, `hnagLyapunov_step_strongConvex_of_eps_le`.
- **Single-inner-stage convergence**: `a2gd_single_inner_iter_conv`,
  `a2gd_single_inner_iter_conv_fixed_mu`.
- **Multi-stage convex and strongly convex convergence**: `a2gdInnerStageCond`,
  `a2gd_convex_sublinear_rate_general`, `a2gd_convex_sublinear_rate`,
  `a2gd_convex_complexity_sqrt_inv_tol`, `a2gd_strongly_convex_linear_rate`,
  `a2gd_strongly_convex_multistage_complexity`.
- **Executable inner-stage algorithm and 2D benchmarks**: `A2gdState`, `a2gdTrialPert`,
  `a2gdBacktrackIter`, `a2gdBacktrackSteps`, `a2gdBacktrack`, `a2gdInnerStep`, `a2gdInnerRun`,
  `a2gdInnerRun_invariants`, `a2gdInnerRun_cumPert_eq`, `anisoQuad_a2gd_witness`,
  `anisoQuad_a2gd_multistage_witness`, `semiQuad`, `semiQuadGrad`, `semiQuad_a2gd_witness`.

## Source correspondence

- `section_HNAG.tex`: lines 151–176 (`a2gdRadiusSq`, `a2gdPerturbOne`, `a2gdPerturbTwo`,
  `a2gdMuCandidate`), Algorithm 1 (`A2gdState`, `a2gdBacktrack`,
  `a2gdInnerStep`, `a2gdInnerRun`), and Theorem 3.2
  (`a2gd_convex_sublinear_rate_general`, `a2gd_convex_sublinear_rate`,
  `a2gd_convex_complexity_sqrt_inv_tol`, `a2gd_strongly_convex_linear_rate`,
  `a2gd_strongly_convex_multistage_complexity`).
- `appendix_AGD_identity.tex`: Appendix B single-inner-stage lemma
  (Lemma 4.4; `a2gd_single_inner_iter_conv`,
  `a2gd_single_inner_iter_conv_fixed_mu`) and lines 178–214.

## Formalization Notes

- Builds on the corrected `-(2 / μ_k) D_f` identity from `AcceleratedIdentity`.
- In the Appendix B single-inner-stage lemma, when `μ₀ > ε`,
  the initial energy on the right-hand side must be `ℰ(z₀; μ₀)` (`a2gd_single_inner_iter_conv`),
  matching `ℰ(z₀; ε)` when `μ₀ = ε` (`a2gd_single_inner_iter_conv_fixed_mu`).
- In the strongly convex regime, the effective squared radius is clamped to `a2gdRadiusSqPos`
  so `0 < μ_k < μ` does not violate the one-step Lyapunov bound.
- In Theorem 3.2(1), the normalized `(R ^ 2 + 1)` numerator requires `1 ≤ s` and `1 ≤ E₀`
  (`a2gd_convex_sublinear_rate`); for general `0 < E₀`, the scale-invariant numerator
  `R ^ 2 / E₀ + 1` holds (`a2gd_convex_sublinear_rate_general`). Both Theorem 3.2(1) and
  Theorem 3.2(2) (`a2gd_strongly_convex_multistage_complexity`) explicitly state the `m₀`
  stage-budget lower bound, and Theorem 3.2(2) assumes `μ ≤ ε₀` for pre-terminal halving.
- The executable helper `a2gdBacktrackIter` uses `min (cur.2 / 2) ...` for finite termination,
  and `a2gdInnerStep` guards `secantCurvature` and `a2gdMuCandidate` against zero/nonpositive
  denominators; none of the main convergence theorems depend on these helpers. See
  `ErrataWitnesses` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2601_19013

open Set
open scoped InnerProductSpace

/-! ### 1. Perturbation components and adaptive `μ_k` scaling -/

section PerturbationsNormed

variable {E : Type*} [NormedAddCommGroup E]

/-- Effective squared radius `R_k^2 = (1 - μ / μ_k) * R^2` in smooth `A²GD`. -/
noncomputable def a2gdRadiusSq (μ μ_k R : ℝ) : ℝ := (1 - μ / μ_k) * R ^ 2
theorem a2gdRadiusSq_def : a2gdRadiusSq = fun μ μ_k R ↦ (1 - μ / μ_k) * R ^ 2 := by rfl
@[simp, grind =] theorem a2gdRadiusSq_apply (μ μ_k R : ℝ) :
    a2gdRadiusSq μ μ_k R = (1 - μ / μ_k) * R ^ 2 := by rfl

/-- Nonnegative-clamped effective squared radius `max (1 - μ / μ_k) 0 * R^2`. -/
noncomputable def a2gdRadiusSqPos (μ μ_k R : ℝ) : ℝ := max (1 - μ / μ_k) 0 * R ^ 2
theorem a2gdRadiusSqPos_def : a2gdRadiusSqPos = fun μ μ_k R ↦ max (1 - μ / μ_k) 0 * R ^ 2 := by rfl
@[simp, grind =] theorem a2gdRadiusSqPos_apply (μ μ_k R : ℝ) :
    a2gdRadiusSqPos μ μ_k R = max (1 - μ / μ_k) 0 * R ^ 2 := by rfl

/-- Second smooth `A²GD` perturbation `b_k^(2)` at squared radius `R_sq`. -/
noncomputable def a2gdPerturbTwo (L_k μ_k R_sq : ℝ) (g : E → E) (x xNext yNext : E) : ℝ :=
  -(1 / (2 * L_k)) * ‖g x‖ ^ 2 + (Real.sqrt (μ_k / L_k) * μ_k / 2) *
    (R_sq - (1 + Real.sqrt (μ_k / L_k)) * ‖xNext - yNext‖ ^ 2)

theorem a2gdPerturbTwo_def : a2gdPerturbTwo (E := E) = fun L_k μ_k R_sq g x xNext yNext ↦
    -(1 / (2 * L_k)) * ‖g x‖ ^ 2 + (Real.sqrt (μ_k / L_k) * μ_k / 2) *
      (R_sq - (1 + Real.sqrt (μ_k / L_k)) * ‖xNext - yNext‖ ^ 2) := by rfl

@[simp, grind =] theorem a2gdPerturbTwo_apply (L_k μ_k R_sq : ℝ) (g : E → E) (x xNext yNext : E) :
    a2gdPerturbTwo L_k μ_k R_sq g x xNext yNext = -(1 / (2 * L_k)) * ‖g x‖ ^ 2 +
      (Real.sqrt (μ_k / L_k) * μ_k / 2) *
        (R_sq - (1 + Real.sqrt (μ_k / L_k)) * ‖xNext - yNext‖ ^ 2) := by rfl

/-- Whenever `0 < L_k`, `0 < μ_k`, and `R_sq ≤ 0`, `a2gdPerturbTwo` is nonpositive. -/
theorem a2gdPerturbTwo_nonpos_of_radiusSq_nonpos {L_k μ_k R_sq : ℝ} (hL : 0 < L_k) (hμ : 0 < μ_k)
    (hR : R_sq ≤ 0) (g : E → E) (x xNext yNext : E) :
    a2gdPerturbTwo L_k μ_k R_sq g x xNext yNext ≤ 0 := by
  rw [a2gdPerturbTwo_apply]
  have h1 : 0 ≤ 1 / (2 * L_k) * ‖g x‖ ^ 2 := by positivity
  have h2 : 0 ≤ Real.sqrt (μ_k / L_k) * μ_k / 2 := by positivity
  have h3 : 0 ≤ (1 + Real.sqrt (μ_k / L_k)) * ‖xNext - yNext‖ ^ 2 := by positivity
  linarith [mul_nonpos_of_nonneg_of_nonpos h2 (show R_sq -
    (1 + Real.sqrt (μ_k / L_k)) * ‖xNext - yNext‖ ^ 2 ≤ 0 by linarith)]

/-- Adaptive strong-convexity candidate obtained by solving `b_k^(2) = 0` for `μ_k^(3/2)`. -/
noncomputable def a2gdMuCandidate (L_k μ_k R_sq : ℝ) (g : E → E) (x xNext yNext : E) : ℝ :=
  ‖g x‖ ^ (4 / 3 : ℝ) / (L_k ^ (1 / 3 : ℝ) *
    (R_sq - (1 + Real.sqrt (μ_k / L_k)) * ‖xNext - yNext‖ ^ 2) ^ (2 / 3 : ℝ))

theorem a2gdMuCandidate_def : a2gdMuCandidate (E := E) = fun L_k μ_k R_sq g x xNext yNext ↦
    ‖g x‖ ^ (4 / 3 : ℝ) / (L_k ^ (1 / 3 : ℝ) *
      (R_sq - (1 + Real.sqrt (μ_k / L_k)) * ‖xNext - yNext‖ ^ 2) ^ (2 / 3 : ℝ)) := by rfl

@[simp, grind =] theorem a2gdMuCandidate_apply (L_k μ_k R_sq : ℝ) (g : E → E) (x xNext yNext : E) :
    a2gdMuCandidate L_k μ_k R_sq g x xNext yNext = ‖g x‖ ^ (4 / 3 : ℝ) / (L_k ^ (1 / 3 : ℝ) *
      (R_sq - (1 + Real.sqrt (μ_k / L_k)) * ‖xNext - yNext‖ ^ 2) ^ (2 / 3 : ℝ)) := by rfl

/-- Strict contraction of `a2gdMuCandidate` whenever `0 < L_k`, `0 < μ_k`, and `b_k^(2) > 0`. -/
theorem a2gdMuCandidate_lt_of_perturbTwo_pos {L_k μ_k R_sq : ℝ} (hL : 0 < L_k) (hμ : 0 < μ_k)
    {g : E → E} {x xNext yNext : E} (hb2 : 0 < a2gdPerturbTwo L_k μ_k R_sq g x xNext yNext) :
    0 < R_sq - (1 + Real.sqrt (μ_k / L_k)) * ‖xNext - yNext‖ ^ 2 ∧
      a2gdMuCandidate L_k μ_k R_sq g x xNext yNext < μ_k := by
  set D : ℝ := R_sq - (1 + Real.sqrt (μ_k / L_k)) * ‖xNext - yNext‖ ^ 2
  rw [a2gdPerturbTwo_apply] at hb2
  have hgnn : 0 ≤ 1 / (2 * L_k) * ‖g x‖ ^ 2 := by positivity
  have hD_pos : 0 < D := by
    by_contra hD
    linarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ Real.sqrt (μ_k / L_k) * μ_k / 2)
      (not_lt.mp hD)]
  refine ⟨hD_pos, ?_⟩
  have hmul := mul_lt_mul_of_pos_left
    (show 1 / (2 * L_k) * ‖g x‖ ^ 2 < (Real.sqrt (μ_k / L_k) * μ_k / 2) * D by linarith)
    (by positivity : 0 < 2 * L_k)
  have hsqrt_eq : 2 * L_k * (Real.sqrt (μ_k / L_k) * μ_k / 2) =
      L_k ^ (1 / 2 : ℝ) * μ_k ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_div hμ.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
    have hL1 : L_k / L_k ^ (1 / 2 : ℝ) = L_k ^ (1 / 2 : ℝ) := by
      conv_lhs => arg 1; rw [← Real.rpow_one L_k]
      rw [← Real.rpow_sub hL]; norm_num
    have hμ1 : μ_k ^ (1 / 2 : ℝ) * μ_k = μ_k ^ (3 / 2 : ℝ) := by
      conv_lhs => arg 2; rw [← Real.rpow_one μ_k]
      rw [← Real.rpow_add hμ]; norm_num
    linear_combination (μ_k ^ (1 / 2 : ℝ) * μ_k) * hL1 + L_k ^ (1 / 2 : ℝ) * hμ1
  rw [show 2 * L_k * (1 / (2 * L_k) * ‖g x‖ ^ 2) = ‖g x‖ ^ 2 by field_simp [hL.ne'],
    ← mul_assoc, hsqrt_eq] at hmul
  have hrpow := Real.rpow_lt_rpow (sq_nonneg ‖g x‖) hmul (by norm_num : (0 : ℝ) < 2 / 3)
  rw [show (‖g x‖ ^ 2) ^ (2 / 3 : ℝ) = ‖g x‖ ^ (4 / 3 : ℝ) by
      rw [← Real.rpow_natCast ‖g x‖ 2, ← Real.rpow_mul (norm_nonneg _)]; norm_num,
    show (L_k ^ (1 / 2 : ℝ) * μ_k ^ (3 / 2 : ℝ) * D) ^ (2 / 3 : ℝ) =
      μ_k * (L_k ^ (1 / 3 : ℝ) * D ^ (2 / 3 : ℝ)) by
      rw [Real.mul_rpow (by positivity) hD_pos.le, Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hL.le, ← Real.rpow_mul hμ.le]; norm_num; ring] at hrpow
  rw [a2gdMuCandidate_apply, div_lt_iff₀ (by positivity)]; linarith

end PerturbationsNormed

section SmoothA2GDCore

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- First smooth `A²GD` perturbation `b_k^(1) = gdPerturbOne L_k f g x xNext`. -/
noncomputable def a2gdPerturbOne (L_k : ℝ) (f : E → ℝ) (g : E → E) (x xNext : E) : ℝ :=
  gdPerturbOne L_k f g x xNext
theorem a2gdPerturbOne_def :
    a2gdPerturbOne (E := E) = fun L_k f g x xNext ↦ gdPerturbOne L_k f g x xNext := by rfl
@[simp, grind =] theorem a2gdPerturbOne_apply (L_k : ℝ) (f : E → ℝ) (g : E → E) (x xNext : E) :
    a2gdPerturbOne L_k f g x xNext = gdPerturbOne L_k f g x xNext := by rfl

/-! ### 2. One-step convex and strongly convex Lyapunov inequalities -/

private lemma hnagLyapunov_step_of_rad_le {f : E → ℝ} {g : E → E} {xStar x y xNext yNext : E}
    {α L_k μ_k μNext R_sq err : ℝ} (hL : 0 < L_k) (hμ : 0 < μ_k) (hμNext : μNext ≤ μ_k)
    (hd : HasFDerivAt f (innerSL ℝ (g xNext)) xNext) (hα : α = Real.sqrt (μ_k / L_k))
    (hx : xNext = hnagStepX α L_k g x y) (hy : yNext = hnagStepY α μ_k g xNext y)
    (hrad : ‖xNext - xStar‖ ^ 2 - (2 / μ_k) * bregmanDivergence f xStar xNext ≤ R_sq + err) :
    hnagLyapunov f xStar μNext xNext yNext ≤
      (1 + α)⁻¹ * (hnagLyapunov f xStar μ_k x y + (a2gdPerturbOne L_k f g x xNext +
        a2gdPerturbTwo L_k μ_k R_sq g x xNext yNext)) + (1 - (1 + α)⁻¹) * ((μ_k / 2) * err) := by
  have hα_pos : 0 < α := hα ▸ Real.sqrt_pos.mpr (div_pos hμ hL)
  have hid := hnag_discrete_lyapunov_identity_sqrt xStar hL hμ hα hx hy hd
  have hsc := mul_le_mul_of_nonneg_left hrad (by positivity : 0 ≤ α * μ_k / 2)
  have hassoc : (α * μ_k / 2) * (R_sq + err) = (α * μ_k / 2) * R_sq + α * ((μ_k / 2) * err) := by
    ring
  have hmo := mul_le_mul_of_nonneg_left
    (hnagLyapunov_mono_mu f xStar hμNext xNext yNext) (by linarith : 0 ≤ 1 + α)
  have hmain : (1 + α) * hnagLyapunov f xStar μNext xNext yNext ≤ hnagLyapunov f xStar μ_k x y +
      (a2gdPerturbOne L_k f g x xNext + a2gdPerturbTwo L_k μ_k R_sq g x xNext yNext) +
      α * ((μ_k / 2) * err) := by
    simp only [a2gdPerturbOne_apply, gdPerturbOne_apply, a2gdPerturbTwo_apply, ← hα]; linarith
  have hdiv := mul_le_mul_of_nonneg_left hmain (inv_nonneg.mpr (by linarith : 0 ≤ 1 + α))
  rw [← mul_assoc, inv_mul_cancel₀ (by linarith : (1 + α : ℝ) ≠ 0), one_mul] at hdiv
  rw [← show (1 + α)⁻¹ * α = 1 - (1 + α)⁻¹ by field_simp [show (1 + α : ℝ) ≠ 0 by linarith]; ring]
  linarith

/-- One-step perturbed Lyapunov inequality for convex `f` with floor `0 < ε ≤ μ_k`, `μNext ≤ μ_k`,
`‖xNext - xStar‖ ≤ R`, and `α = √(μ_k / L_k)`. -/
theorem hnagLyapunov_step_convex_le {f : E → ℝ} {g : E → E} {xStar x y xNext yNext : E}
    {α L_k μ_k μNext ε R : ℝ} (hL : 0 < L_k) (hε : 0 < ε) (hεμ : ε ≤ μ_k)
    (hμNext : μNext ≤ μ_k) (hR : ‖xNext - xStar‖ ≤ R) (hf : ConvexOn ℝ univ f)
    (hd : HasFDerivAt f (innerSL ℝ (g xNext)) xNext) (hα : α = Real.sqrt (μ_k / L_k))
    (hx : xNext = hnagStepX α L_k g x y) (hy : yNext = hnagStepY α μ_k g xNext y) :
    hnagLyapunov f xStar μNext xNext yNext ≤
      (1 + α)⁻¹ * (hnagLyapunov f xStar μ_k x y + (a2gdPerturbOne L_k f g x xNext +
        a2gdPerturbTwo L_k μ_k (a2gdRadiusSq ε μ_k R) g x xNext yNext)) +
        (1 - (1 + α)⁻¹) * ((ε / 2) * R ^ 2) := by
  have hμ : 0 < μ_k := hε.trans_le hεμ
  have hbreg : 0 ≤ bregmanDivergence f xStar xNext := by
    rw [bregmanDivergence_eq_inner hd xStar]; linarith [hf.add_inner_le_of_hasFDerivAt hd xStar]
  have hbase := hnagLyapunov_step_of_rad_le (R_sq := a2gdRadiusSq ε μ_k R)
    (err := (ε / μ_k) * R ^ 2) hL hμ hμNext hd hα hx hy (by
      have hbd : 0 ≤ (2 / μ_k) * bregmanDivergence f xStar xNext := by positivity
      have hsq : ‖xNext - xStar‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hR 2
      have hsplit : a2gdRadiusSq ε μ_k R + ε / μ_k * R ^ 2 = R ^ 2 := by
        rw [a2gdRadiusSq_apply]; ring
      linarith)
  rwa [show (μ_k / 2) * ((ε / μ_k) * R ^ 2) = (ε / 2) * R ^ 2 by field_simp [hμ.ne']] at hbase

/-- Zero-error one-step perturbed Lyapunov inequality for `μ`-strongly convex `f` (`0 < μ`) using
the nonnegative-clamped squared radius `a2gdRadiusSqPos μ μ_k R`. -/
theorem hnagLyapunov_step_strongConvex_le {f : E → ℝ} {g : E → E} {xStar x y xNext yNext : E}
    {α L_k μ_k μNext μ R : ℝ} (hL : 0 < L_k) (hμ_k : 0 < μ_k) (hμ : 0 < μ)
    (hμNext : μNext ≤ μ_k) (hR : ‖xNext - xStar‖ ≤ R) (hf : StrongConvexOn univ μ f)
    (hd : HasFDerivAt f (innerSL ℝ (g xNext)) xNext) (hα : α = Real.sqrt (μ_k / L_k))
    (hx : xNext = hnagStepX α L_k g x y) (hy : yNext = hnagStepY α μ_k g xNext y) :
    hnagLyapunov f xStar μNext xNext yNext ≤
      (1 + α)⁻¹ * (hnagLyapunov f xStar μ_k x y + (a2gdPerturbOne L_k f g x xNext +
        a2gdPerturbTwo L_k μ_k (a2gdRadiusSqPos μ μ_k R) g x xNext yNext)) := by
  have hbreg := half_mul_norm_sub_sq_le_bregmanDivergence hf hd xStar
  rw [norm_sub_rev xStar xNext] at hbreg
  have hsc := mul_le_mul_of_nonneg_left hbreg (by positivity : 0 ≤ 2 / μ_k)
  rw [show 2 / μ_k * (μ / 2 * ‖xNext - xStar‖ ^ 2) = (μ / μ_k) * ‖xNext - xStar‖ ^ 2 by
    field_simp [hμ_k.ne']] at hsc
  have hbase := hnagLyapunov_step_of_rad_le (R_sq := a2gdRadiusSqPos μ μ_k R) (err := 0)
    hL hμ_k hμNext hd hα hx hy (by
      have h1 : ‖xNext - xStar‖ ^ 2 - (μ / μ_k) * ‖xNext - xStar‖ ^ 2 =
          (1 - μ / μ_k) * ‖xNext - xStar‖ ^ 2 := by ring
      have h2 := mul_le_mul_of_nonneg_right (le_max_left (1 - μ / μ_k) 0)
        (sq_nonneg ‖xNext - xStar‖)
      have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hR 2)
        (le_max_right (1 - μ / μ_k) 0)
      rw [a2gdRadiusSqPos_apply, add_zero]
      exact (sub_le_sub_left hsc _).trans (h1 ▸ h2.trans h3))
  simpa only [mul_zero, add_zero] using hbase

/-- Zero-error one-step Lyapunov contraction for `μ`-strongly convex `f` once the floor satisfies
`0 < ε ≤ μ` and `ε ≤ μ_k`, using `a2gdRadiusSq ε μ_k R`. -/
theorem hnagLyapunov_step_strongConvex_of_eps_le {f : E → ℝ} {g : E → E} {xStar x y xNext yNext : E}
    {α L_k μ_k μNext μ ε R : ℝ} (hL : 0 < L_k) (hε : 0 < ε) (hεμ : ε ≤ μ) (hεμk : ε ≤ μ_k)
    (hμNext : μNext ≤ μ_k) (hR : ‖xNext - xStar‖ ≤ R) (hf : StrongConvexOn univ μ f)
    (hd : HasFDerivAt f (innerSL ℝ (g xNext)) xNext) (hα : α = Real.sqrt (μ_k / L_k))
    (hx : xNext = hnagStepX α L_k g x y) (hy : yNext = hnagStepY α μ_k g xNext y) :
    hnagLyapunov f xStar μNext xNext yNext ≤
      (1 + α)⁻¹ * (hnagLyapunov f xStar μ_k x y + (a2gdPerturbOne L_k f g x xNext +
        a2gdPerturbTwo L_k μ_k (a2gdRadiusSq ε μ_k R) g x xNext yNext)) := by
  have hμ_k : 0 < μ_k := hε.trans_le hεμk
  have hα_pos : 0 < α := hα ▸ Real.sqrt_pos.mpr (div_pos hμ_k hL)
  have hbase := hnagLyapunov_step_strongConvex_le hL hμ_k (hε.trans_le hεμ) hμNext hR hf hd hα hx hy
  have hrad_le : a2gdRadiusSqPos μ μ_k R ≤ a2gdRadiusSq ε μ_k R := by
    rw [a2gdRadiusSqPos_apply, a2gdRadiusSq_apply]
    exact mul_le_mul_of_nonneg_right (max_le (by linarith [div_le_div_of_nonneg_right hεμ hμ_k.le])
      (by linarith [(div_le_one hμ_k).mpr hεμk])) (sq_nonneg R)
  have hb2_le : a2gdPerturbTwo L_k μ_k (a2gdRadiusSqPos μ μ_k R) g x xNext yNext ≤
      a2gdPerturbTwo L_k μ_k (a2gdRadiusSq ε μ_k R) g x xNext yNext := by
    rw [a2gdPerturbTwo_apply, a2gdPerturbTwo_apply]
    nlinarith [show 0 ≤ Real.sqrt (μ_k / L_k) * μ_k / 2 by positivity]
  exact hbase.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

private lemma inv_one_add_sqrt_le {a b c d : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 < c)
    (hcd : c ≤ d) : (1 + Real.sqrt (b / c))⁻¹ ≤ (1 + Real.sqrt (a / d))⁻¹ :=
  inv_anti₀ (by positivity) (by
    linarith [Real.sqrt_le_sqrt ((div_le_div_of_nonneg_left ha hc hcd).trans
      (div_le_div_of_nonneg_right hab hc.le))])

/-! ### 3. Single-inner-stage convergence -/

section SingleInnerStage

variable {L r ε R : ℝ} {f : E → ℝ} {g : E → E} {xStar : E} {x y : ℕ → E} {L_seq μ_seq : ℕ → ℝ}
  {k : ℕ} (hε : 0 < ε) (hf : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
  (hmin : IsMinOn f univ xStar)
  (hx : ∀ i < k, x (i + 1) = hnagStepX (Real.sqrt (μ_seq i / L_seq i)) (L_seq i) g (x i) (y i))
  (hy : ∀ i < k, y (i + 1) =
    hnagStepY (Real.sqrt (μ_seq i / L_seq i)) (μ_seq i) g (x (i + 1)) (y i))
  (hμ_ge : ∀ i ≤ k, ε ≤ μ_seq i) (hμ_mono : ∀ i < k, μ_seq (i + 1) ≤ μ_seq i)
  (hL_pos : ∀ i < k, 0 < L_seq i) (hL_le : ∀ i < k, L_seq i ≤ r * L)
  (hR : ∀ i < k, ‖x (i + 1) - xStar‖ ≤ R)
  (hp : cumPerturbFrom (fun i ↦ (1 + Real.sqrt (μ_seq i / L_seq i))⁻¹)
    (fun i ↦ a2gdPerturbOne (L_seq i) f g (x i) (x (i + 1)) +
      a2gdPerturbTwo (L_seq i) (μ_seq i) (a2gdRadiusSq ε (μ_seq i) R)
        g (x i) (x (i + 1)) (y (i + 1))) 0 k ≤ 0)

include hε hf hsmooth hmin hx hy hμ_ge hμ_mono hL_pos hL_le hR hp

/-- Single-inner-stage convergence of smooth `A²GD` at rate `(1 + √(ε / (r * L)))⁻¹` up to the
additive floor `(ε / 2) * R^2`. -/
theorem a2gd_single_inner_iter_conv :
    hnagLyapunov f xStar ε (x k) (y k) ≤ hnagLyapunov f xStar (μ_seq k) (x k) (y k) ∧
      hnagLyapunov f xStar (μ_seq k) (x k) (y k) ≤
        ((1 + Real.sqrt (ε / (r * L)))⁻¹) ^ k * hnagLyapunov f xStar (μ_seq 0) (x 0) (y 0) +
          (ε / 2) * R ^ 2 :=
  ⟨hnagLyapunov_mono_mu f xStar (hμ_ge k le_rfl) (x k) (y k), by
    simpa only [sub_zero] using le_pow_mul_add_const_of_cumPerturbFrom_nonpos
      (E_seq := fun i ↦ hnagLyapunov f xStar (μ_seq i) (x i) (y i))
      (C := (ε / 2) * R ^ 2) (ρ := (1 + Real.sqrt (ε / (r * L)))⁻¹)
      (fun i _ ↦ by positivity)
      (fun i hi ↦ inv_one_add_sqrt_le hε.le (hμ_ge i hi.le) (hL_pos i hi) (hL_le i hi))
      (by rw [sub_zero]
          exact hnagLyapunov_nonneg_of_isMin (hε.le.trans (hμ_ge 0 (Nat.zero_le k))) hmin _ _)
      (by positivity)
      (fun i hi ↦ hnagLyapunov_step_convex_le (hL_pos i hi) hε (hμ_ge i hi.le) (hμ_mono i hi)
        (hR i hi) hf (hsmooth.hasFDerivAt (x (i + 1))) rfl (hx i hi) (hy i hi)) hp⟩

/-- Fixed-`ε` specialization of single-inner-stage convergence when `μ_seq 0 = ε`. -/
theorem a2gd_single_inner_iter_conv_fixed_mu (hμ₀ : μ_seq 0 = ε) :
    hnagLyapunov f xStar ε (x k) (y k) ≤
      ((1 + Real.sqrt (ε / (r * L)))⁻¹) ^ k * hnagLyapunov f xStar ε (x 0) (y 0) +
        (ε / 2) * R ^ 2 := by
  have h := a2gd_single_inner_iter_conv hε hf hsmooth hmin hx hy hμ_ge hμ_mono hL_pos hL_le hR hp
  rw [hμ₀] at h; exact h.1.trans h.2

end SingleInnerStage

/-! ### 4. Multi-stage convergence and complexity -/

/-- An `m`-step smooth `A²GD` inner-stage IMEX trajectory on `[k₀, k₀ + m]`. -/
def a2gdInnerStageCond (L r ε R : ℝ) (f : E → ℝ) (g : E → E) (xStar : E)
    (x y : ℕ → E) (L_seq μ_seq : ℕ → ℝ) (k₀ m : ℕ) : Prop :=
  (∀ i < m, x (k₀ + i + 1) = hnagStepX (Real.sqrt (μ_seq (k₀ + i) / L_seq (k₀ + i)))
    (L_seq (k₀ + i)) g (x (k₀ + i)) (y (k₀ + i)) ∧
    y (k₀ + i + 1) = hnagStepY (Real.sqrt (μ_seq (k₀ + i) / L_seq (k₀ + i)))
      (μ_seq (k₀ + i)) g (x (k₀ + i + 1)) (y (k₀ + i)) ∧
    μ_seq (k₀ + i + 1) ≤ μ_seq (k₀ + i) ∧ 0 < L_seq (k₀ + i) ∧ L_seq (k₀ + i) ≤ r * L ∧
    ‖x (k₀ + i + 1) - xStar‖ ≤ R) ∧ (∀ i < m, ε ≤ μ_seq (k₀ + i)) ∧
  cumPerturbFrom (fun i ↦ (1 + Real.sqrt (μ_seq (k₀ + i) / L_seq (k₀ + i)))⁻¹)
    (fun i ↦ a2gdPerturbOne (L_seq (k₀ + i)) f g (x (k₀ + i)) (x (k₀ + i + 1)) +
      a2gdPerturbTwo (L_seq (k₀ + i)) (μ_seq (k₀ + i)) (a2gdRadiusSq ε (μ_seq (k₀ + i)) R)
        g (x (k₀ + i)) (x (k₀ + i + 1)) (y (k₀ + i + 1))) 0 m ≤ 0

@[grind =] theorem a2gdInnerStageCond_iff (L r ε R : ℝ) (f : E → ℝ) (g : E → E) (xStar : E)
    (x y : ℕ → E) (L_seq μ_seq : ℕ → ℝ) (k₀ m : ℕ) :
    a2gdInnerStageCond L r ε R f g xStar x y L_seq μ_seq k₀ m ↔
      ((∀ i < m, x (k₀ + i + 1) = hnagStepX (Real.sqrt (μ_seq (k₀ + i) / L_seq (k₀ + i)))
        (L_seq (k₀ + i)) g (x (k₀ + i)) (y (k₀ + i)) ∧
        y (k₀ + i + 1) = hnagStepY (Real.sqrt (μ_seq (k₀ + i) / L_seq (k₀ + i)))
          (μ_seq (k₀ + i)) g (x (k₀ + i + 1)) (y (k₀ + i)) ∧
        μ_seq (k₀ + i + 1) ≤ μ_seq (k₀ + i) ∧ 0 < L_seq (k₀ + i) ∧ L_seq (k₀ + i) ≤ r * L ∧
        ‖x (k₀ + i + 1) - xStar‖ ≤ R) ∧ (∀ i < m, ε ≤ μ_seq (k₀ + i)) ∧
      cumPerturbFrom (fun i ↦ (1 + Real.sqrt (μ_seq (k₀ + i) / L_seq (k₀ + i)))⁻¹)
        (fun i ↦ a2gdPerturbOne (L_seq (k₀ + i)) f g (x (k₀ + i)) (x (k₀ + i + 1)) +
          a2gdPerturbTwo (L_seq (k₀ + i)) (μ_seq (k₀ + i)) (a2gdRadiusSq ε (μ_seq (k₀ + i)) R)
            g (x (k₀ + i)) (x (k₀ + i + 1)) (y (k₀ + i + 1))) 0 m ≤ 0) := by rfl

private lemma a2gd_inner_stage_bound {L r ε R : ℝ} {f : E → ℝ} {g : E → E} {xStar : E}
    {x y : ℕ → E} {L_seq μ_seq : ℕ → ℝ} {k₀ m : ℕ} (hε : 0 < ε) (hf : ConvexOn ℝ univ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hmin : IsMinOn f univ xStar)
    (htr : a2gdInnerStageCond L r ε R f g xStar x y L_seq μ_seq k₀ m) :
    hnagLyapunov f xStar (μ_seq (k₀ + m)) (x (k₀ + m)) (y (k₀ + m)) ≤
      ((1 + Real.sqrt (ε / (r * L)))⁻¹) ^ m *
        hnagLyapunov f xStar (μ_seq k₀) (x k₀) (y k₀) + (ε / 2) * R ^ 2 := by
  cases m with
  | zero =>
    simp only [add_zero, pow_zero, one_mul]
    linarith [show (0 : ℝ) ≤ (ε / 2) * R ^ 2 by positivity]
  | succ m =>
    obtain ⟨hstep, hμ_ge, hp⟩ := (a2gdInnerStageCond_iff ..).mp htr
    have hE0_nn := hnagLyapunov_nonneg_of_isMin
      (hε.le.trans (by simpa only [add_zero] using hμ_ge 0 (Nat.succ_pos m))) hmin (x k₀) (y k₀)
    simpa only [add_zero, sub_zero] using le_pow_mul_add_const_of_cumPerturbFrom_nonpos
      (E_seq := fun i ↦ hnagLyapunov f xStar (μ_seq (k₀ + i)) (x (k₀ + i)) (y (k₀ + i)))
      (C := (ε / 2) * R ^ 2) (ρ := (1 + Real.sqrt (ε / (r * L)))⁻¹)
      (fun i _ ↦ by positivity)
      (fun i hi ↦ inv_one_add_sqrt_le hε.le (hμ_ge i hi)
        (hstep i hi).2.2.2.1 (hstep i hi).2.2.2.2.1)
      (by simpa only [add_zero, sub_zero] using hE0_nn) (by positivity)
      (fun i hi ↦ hnagLyapunov_step_convex_le (hstep i hi).2.2.2.1 hε (hμ_ge i hi)
        (hstep i hi).2.2.1 (hstep i hi).2.2.2.2.2 hf (hsmooth.hasFDerivAt (x (k₀ + i + 1)))
        rfl (hstep i hi).1 (hstep i hi).2.1) hp

private lemma a2gd_full_budget_step {L r ε₀ R q : ℝ} {m₀ j : ℕ} {f : E → ℝ} {g : E → E}
    {xStar : E} {x y : ℕ → E} {L_seq μ_seq : ℕ → ℝ} {k_stage : ℕ → ℕ}
    (hL : 0 < L) (hr : 0 < r) (hε₀ : 0 < ε₀) (hq : 0 < q) (hq_lt : q < 1)
    (hm₀ : (1 + Real.sqrt (r * L / ε₀)) * Real.log (1 / q) ≤ (m₀ : ℝ))
    (hf : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hmin : IsMinOn f univ xStar) (hk_eq : k_stage (j + 1) = k_stage j + stageBudget m₀ j)
    (htr : a2gdInnerStageCond L r (stageEps ε₀ j) R f g xStar x y L_seq μ_seq
      (k_stage j) (stageBudget m₀ j)) :
    hnagLyapunov f xStar (μ_seq (k_stage (j + 1))) (x (k_stage (j + 1))) (y (k_stage (j + 1))) ≤
      q * hnagLyapunov f xStar (μ_seq (k_stage j)) (x (k_stage j)) (y (k_stage j)) +
        (stageEps ε₀ j / 2) * R ^ 2 := by
  have hinner := a2gd_inner_stage_bound (stageEps_pos hε₀ j) hf hsmooth hmin htr
  have hrate := stageRate_pow_stageBudget_le hr hL hε₀ hq hm₀ j
  rw [stageRate_def] at hrate
  have hlog_pos : 0 < Real.log (1 / q) := Real.log_pos ((one_lt_div hq).mpr hq_lt)
  have hm₀_pos : 0 < m₀ := by
    have hpos : (0 : ℝ) < (m₀ : ℝ) := lt_of_lt_of_le (by positivity) hm₀
    exact_mod_cast hpos
  have hbud_pos : 0 < stageBudget m₀ j := by
    cases j with
    | zero => simpa only [stageBudget_zero] using hm₀_pos
    | succ j' => rw [stageBudget_succ]; exact Nat.succ_pos _
  have hμ0 : stageEps ε₀ j ≤ μ_seq (k_stage j) := by
    have h := ((a2gdInnerStageCond_iff ..).mp htr).2.1 0 hbud_pos
    simpa only [add_zero] using h
  have hEj_nn := hnagLyapunov_nonneg_of_isMin ((stageEps_pos hε₀ j).le.trans hμ0) hmin
    (x (k_stage j)) (y (k_stage j))
  rw [hk_eq]
  linarith [mul_le_mul_of_nonneg_right hrate hEj_nn]

private lemma stage_step_sum_le {k_stage : ℕ → ℕ} {m₀ : ℕ} (s : ℕ) (hk0 : k_stage 0 = 0)
    (hk_mono : ∀ j < s, k_stage j ≤ k_stage (j + 1))
    (hk_diff : ∀ j < s, k_stage (j + 1) - k_stage j ≤ stageBudget m₀ j) :
    (k_stage s : ℝ) ≤ ∑ j ∈ Finset.range s, (stageBudget m₀ j : ℝ) := by
  induction s with
  | zero => simp [hk0]
  | succ s ih =>
    have hle : k_stage (s + 1) ≤ k_stage s + stageBudget m₀ s := by
      have := hk_mono s (Nat.lt_succ_self s); have := hk_diff s (Nat.lt_succ_self s); omega
    rw [Finset.sum_range_succ]
    have : (k_stage (s + 1) : ℝ) ≤ (k_stage s : ℝ) + (stageBudget m₀ s : ℝ) := by exact_mod_cast hle
    linarith [ih (fun j hj ↦ hk_mono j (Nat.lt_succ_of_lt hj))
      (fun j hj ↦ hk_diff j (Nat.lt_succ_of_lt hj))]

section ConvexMultiStage

variable {L r ε₀ R q : ℝ} {m₀ : ℕ} {f : E → ℝ} {g : E → E} {xStar : E}
  {x y : ℕ → E} {L_seq μ_seq : ℕ → ℝ} {k_stage : ℕ → ℕ}
  (hL : 0 < L) (hr : 0 < r) (hε₀ : 0 < ε₀) (hq : 0 < q)
  (hf : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g) (hmin : IsMinOn f univ xStar)
  (hk0 : k_stage 0 = 0) (hq1 : q ≤ ε₀ / 2)
  (hq2 : q ≤ hnagLyapunov f xStar (μ_seq 0) (x 0) (y 0) /
    (2 * (R ^ 2 + hnagLyapunov f xStar (μ_seq 0) (x 0) (y 0))))
  (hm₀ : (1 + Real.sqrt (r * L / ε₀)) * Real.log (1 / q) ≤ (m₀ : ℝ))

include hL hr hε₀ hq hf hsmooth hmin hk0 hq1 hq2 hm₀

private lemma multistage_normalized_of_inner {s : ℕ} (hs : 1 ≤ s)
    (hE₀_pos : 0 < hnagLyapunov f xStar (μ_seq 0) (x 0) (y 0))
    (hstage : ∀ j < s,
      hnagLyapunov f xStar (μ_seq (k_stage (j + 1))) (x (k_stage (j + 1))) (y (k_stage (j + 1))) /
          hnagLyapunov f xStar (μ_seq 0) (x 0) (y 0) ≤
        (R ^ 2 / hnagLyapunov f xStar (μ_seq 0) (x 0) (y 0) + 1) * stageEps ε₀ (j + 1) ∨
      (k_stage (j + 1) = k_stage j + stageBudget m₀ j ∧
        a2gdInnerStageCond L r (stageEps ε₀ j) R f g xStar x y L_seq μ_seq
          (k_stage j) (stageBudget m₀ j))) :
    hnagLyapunov f xStar (μ_seq (k_stage s)) (x (k_stage s)) (y (k_stage s)) /
        hnagLyapunov f xStar (μ_seq 0) (x 0) (y 0) ≤
      (R ^ 2 / hnagLyapunov f xStar (μ_seq 0) (x 0) (y 0) + 1) * stageEps ε₀ s := by
  set E₀ : ℝ := hnagLyapunov f xStar (μ_seq 0) (x 0) (y 0)
  have hq_lt : q < 1 := lt_of_le_of_lt hq2
    ((div_lt_one (by positivity : 0 < 2 * (R ^ 2 + E₀))).mpr (by nlinarith [sq_nonneg R]))
  have hnorm : hnagLyapunov f xStar (μ_seq (k_stage s)) (x (k_stage s)) (y (k_stage s)) ≤
      (R ^ 2 + E₀) * stageEps ε₀ s := by
    refine multistage_energy_bound_normalized
      (E_stage := fun j ↦ hnagLyapunov f xStar (μ_seq (k_stage j)) (x (k_stage j)) (y (k_stage j)))
      hs (by rw [hk0]) hE₀_pos hε₀ hq.le hq1 hq2 fun j hj ↦ ?_
    rcases hstage j hj with hearly | ⟨hk_eq, htr⟩
    · left; have := (div_le_iff₀ hE₀_pos).mp hearly
      have : (R ^ 2 / E₀ + 1) * stageEps ε₀ (j + 1) * E₀ = (R ^ 2 + E₀) * stageEps ε₀ (j + 1) := by
        field_simp [hE₀_pos.ne']
      linarith
    · right
      exact a2gd_full_budget_step hL hr hε₀ hq hq_lt hm₀ hf hsmooth hmin hk_eq htr
  rw [div_le_iff₀ hE₀_pos]
  have : (R ^ 2 / E₀ + 1) * stageEps ε₀ s * E₀ = (R ^ 2 + E₀) * stageEps ε₀ s := by
    field_simp [hE₀_pos.ne']
  linarith

/-- Multi-stage convex sublinear rate with general initial Lyapunov normalization `0 < E_0`. -/
theorem a2gd_convex_sublinear_rate_general {s : ℕ} (hs : 1 ≤ s)
    (hk_mono : ∀ j < s, k_stage j ≤ k_stage (j + 1))
    (hk_diff : ∀ j < s, k_stage (j + 1) - k_stage j ≤ stageBudget m₀ j)
    (hstage : ∀ j < s,
      hnagLyapunov f xStar (μ_seq (k_stage (j + 1))) (x (k_stage (j + 1))) (y (k_stage (j + 1))) /
          hnagLyapunov f xStar (μ_seq 0) (x 0) (y 0) ≤
        (R ^ 2 / hnagLyapunov f xStar (μ_seq 0) (x 0) (y 0) + 1) * stageEps ε₀ (j + 1) ∨
      (k_stage (j + 1) = k_stage j + stageBudget m₀ j ∧
        a2gdInnerStageCond L r (stageEps ε₀ j) R f g xStar x y L_seq μ_seq
          (k_stage j) (stageBudget m₀ j)))
    (hE₀_pos : 0 < hnagLyapunov f xStar (μ_seq 0) (x 0) (y 0)) :
    hnagLyapunov f xStar (μ_seq (k_stage s)) (x (k_stage s)) (y (k_stage s)) /
        hnagLyapunov f xStar (μ_seq 0) (x 0) (y 0) ≤
      (R ^ 2 / hnagLyapunov f xStar (μ_seq 0) (x 0) (y 0) + 1) /
        (stageConst m₀ ε₀ * (k_stage s : ℝ) + (Real.sqrt ε₀)⁻¹) ^ 2 := by
  have hdiv := multistage_normalized_of_inner hL hr hε₀ hq hf hsmooth hmin hk0 hq1 hq2 hm₀
    hs hE₀_pos hstage
  have heps := stageEps_le_inv_sq_of_sum_le hε₀ (stage_step_sum_le s hk0 hk_mono hk_diff)
  exact hdiv.trans ((mul_le_mul_of_nonneg_left heps (by positivity)).trans_eq (by ring))

/-- Explicit `O(√(1 / tol))` multi-stage iteration complexity for convex `L`-smooth objectives. -/
theorem a2gd_convex_complexity_sqrt_inv_tol {tol : ℝ} (htol : 0 < tol)
    (hk_mono : ∀ j : ℕ, k_stage j ≤ k_stage (j + 1))
    (hk_diff : ∀ j : ℕ, k_stage (j + 1) - k_stage j ≤ stageBudget m₀ j)
    (hE₀_pos : 0 < hnagLyapunov f xStar (μ_seq 0) (x 0) (y 0))
    (htol_lt : tol < (R ^ 2 / hnagLyapunov f xStar (μ_seq 0) (x 0) (y 0) + 1) * ε₀)
    (hstage : ∀ j : ℕ,
      hnagLyapunov f xStar (μ_seq (k_stage (j + 1))) (x (k_stage (j + 1))) (y (k_stage (j + 1))) /
          hnagLyapunov f xStar (μ_seq 0) (x 0) (y 0) ≤
        (R ^ 2 / hnagLyapunov f xStar (μ_seq 0) (x 0) (y 0) + 1) * stageEps ε₀ (j + 1) ∨
      (k_stage (j + 1) = k_stage j + stageBudget m₀ j ∧
        a2gdInnerStageCond L r (stageEps ε₀ j) R f g xStar x y L_seq μ_seq
          (k_stage j) (stageBudget m₀ j))) :
    ∃ s : ℕ,
      hnagLyapunov f xStar (μ_seq (k_stage s)) (x (k_stage s)) (y (k_stage s)) /
          hnagLyapunov f xStar (μ_seq 0) (x 0) (y 0) ≤ tol ∧
        (k_stage s : ℝ) ≤ ((m₀ : ℝ) + Real.sqrt 2 + 1) * (Real.sqrt 2 + 1) *
          Real.sqrt (2 * (R ^ 2 / hnagLyapunov f xStar (μ_seq 0) (x 0) (y 0) + 1) * ε₀ / tol) := by
  set A : ℝ := R ^ 2 / hnagLyapunov f xStar (μ_seq 0) (x 0) (y 0) + 1
  obtain ⟨s, hs_tol, hs_sum⟩ := exists_stage_le_tol_and_steps_le_sqrt m₀ (A := A)
    (by dsimp only [A]; positivity) hε₀ htol
  have hs_pos : 1 ≤ s := by
    by_contra h0; have hs0 : s = 0 := by omega
    rw [hs0, stageEps_zero] at hs_tol; linarith
  exact ⟨s, (multistage_normalized_of_inner hL hr hε₀ hq hf hsmooth hmin hk0 hq1 hq2 hm₀
      hs_pos hE₀_pos (fun j _ ↦ hstage j)).trans hs_tol,
    (stage_step_sum_le s hk0 (fun j _ ↦ hk_mono j) (fun j _ ↦ hk_diff j)).trans hs_sum⟩

end ConvexMultiStage

/-- Multi-stage convex sublinear rate `E_{k_s} / E_0 ≤ (R ^ 2 + 1) / (C k_s + (√ε₀)⁻¹) ^ 2`
when `1 ≤ s` and `1 ≤ E_0`, under the paper's exact early-decay trigger
`E_{k_{j+1}} / E_0 ≤ (R ^ 2 + 1) * stageEps ε₀ (j + 1)`. -/
theorem a2gd_convex_sublinear_rate {L r ε₀ R q : ℝ} {m₀ s : ℕ} {f : E → ℝ} {g : E → E}
    {xStar : E} {x y : ℕ → E} {L_seq μ_seq : ℕ → ℝ} {k_stage : ℕ → ℕ}
    (hL : 0 < L) (hr : 0 < r) (hε₀ : 0 < ε₀) (hq : 0 < q) (hf : ConvexOn ℝ univ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hmin : IsMinOn f univ xStar)
    (hk0 : k_stage 0 = 0) (hq1 : q ≤ ε₀ / 2) (hq2 : q ≤ 1 / (2 * (R ^ 2 + 1)))
    (hm₀ : (1 + Real.sqrt (r * L / ε₀)) * Real.log (1 / q) ≤ (m₀ : ℝ))
    (hs : 1 ≤ s) (hk_mono : ∀ j < s, k_stage j ≤ k_stage (j + 1))
    (hk_diff : ∀ j < s, k_stage (j + 1) - k_stage j ≤ stageBudget m₀ j)
    (hE₀_ge : 1 ≤ hnagLyapunov f xStar (μ_seq 0) (x 0) (y 0))
    (hstage : ∀ j < s,
      hnagLyapunov f xStar (μ_seq (k_stage (j + 1))) (x (k_stage (j + 1))) (y (k_stage (j + 1))) /
          hnagLyapunov f xStar (μ_seq 0) (x 0) (y 0) ≤
        (R ^ 2 + 1) * stageEps ε₀ (j + 1) ∨
      (k_stage (j + 1) = k_stage j + stageBudget m₀ j ∧
        a2gdInnerStageCond L r (stageEps ε₀ j) R f g xStar x y L_seq μ_seq
          (k_stage j) (stageBudget m₀ j))) :
    hnagLyapunov f xStar (μ_seq (k_stage s)) (x (k_stage s)) (y (k_stage s)) /
        hnagLyapunov f xStar (μ_seq 0) (x 0) (y 0) ≤
      (R ^ 2 + 1) / (stageConst m₀ ε₀ * (k_stage s : ℝ) + (Real.sqrt ε₀)⁻¹) ^ 2 := by
  set E₀ : ℝ := hnagLyapunov f xStar (μ_seq 0) (x 0) (y 0)
  have hE₀_pos : 0 < E₀ := zero_lt_one.trans_le hE₀_ge
  have hq_lt : q < 1 := lt_of_le_of_lt hq2
    ((div_lt_one (by positivity : 0 < 2 * (R ^ 2 + 1))).mpr (by nlinarith [sq_nonneg R]))
  have hbound := multistage_energy_bound_unit_normalized
    (E_stage := fun j ↦ hnagLyapunov f xStar (μ_seq (k_stage j)) (x (k_stage j)) (y (k_stage j)))
    hs (by rw [hk0]) hE₀_ge hε₀ hq.le hq1 hq2 fun j hj ↦ by
      rcases hstage j hj with hearly | ⟨hk_eq, htr⟩
      · left
        have h := (div_le_iff₀ hE₀_pos).mp hearly
        linarith
      · right
        exact a2gd_full_budget_step hL hr hε₀ hq hq_lt hm₀ hf hsmooth hmin hk_eq htr
  have hdiv : hnagLyapunov f xStar (μ_seq (k_stage s)) (x (k_stage s)) (y (k_stage s)) / E₀ ≤
      (R ^ 2 + 1) * stageEps ε₀ s := (div_le_iff₀ hE₀_pos).mpr (by linarith)
  have heps := stageEps_le_inv_sq_of_sum_le hε₀ (stage_step_sum_le s hk0 hk_mono hk_diff)
  exact hdiv.trans ((mul_le_mul_of_nonneg_left heps (by positivity)).trans_eq (by ring))

/-- Strongly convex linear convergence rate and `O(√(L / μ) ln(1 / tol))` complexity. -/
theorem a2gd_strongly_convex_linear_rate {L μ r R : ℝ} {f : E → ℝ} {g : E → E} {xStar : E}
    (hL : 0 < L) (hμ : 0 < μ) (hr : 1 ≤ r) (hf : StrongConvexOn univ μ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hmin : IsMinOn f univ xStar)
    {x y : ℕ → E} {L_seq μ_seq : ℕ → ℝ}
    (hx : ∀ i : ℕ, x (i + 1) = hnagStepX (Real.sqrt (μ_seq i / L_seq i)) (L_seq i) g (x i) (y i))
    (hy : ∀ i : ℕ, y (i + 1) =
      hnagStepY (Real.sqrt (μ_seq i / L_seq i)) (μ_seq i) g (x (i + 1)) (y i))
    (hμ_ge : ∀ i : ℕ, μ / 2 ≤ μ_seq i) (hμ_mono : ∀ i : ℕ, μ_seq (i + 1) ≤ μ_seq i)
    (hL_pos : ∀ i : ℕ, 0 < L_seq i) (hL_le : ∀ i : ℕ, L_seq i ≤ r * L)
    (hR : ∀ i : ℕ, ‖x (i + 1) - xStar‖ ≤ R)
    (hp : ∀ k : ℕ, cumPerturbFrom (fun i ↦ (1 + Real.sqrt (μ_seq i / L_seq i))⁻¹)
      (fun i ↦ a2gdPerturbOne (L_seq i) f g (x i) (x (i + 1)) +
        a2gdPerturbTwo (L_seq i) (μ_seq i) (a2gdRadiusSqPos μ (μ_seq i) R)
          g (x i) (x (i + 1)) (y (i + 1))) 0 k ≤ 0) :
    (∀ k : ℕ, hnagLyapunov f xStar (μ_seq k) (x k) (y k) ≤
      ((1 + Real.sqrt (μ / (2 * r * L)))⁻¹) ^ k * hnagLyapunov f xStar (μ_seq 0) (x 0) (y 0)) ∧
    (∀ tol : ℝ, 0 < tol → tol < 1 →
      let t := Real.sqrt (μ / (2 * r * L))
      let K := Nat.ceil (Real.log (1 / tol) / Real.log (1 + t))
      hnagLyapunov f xStar (μ_seq K) (x K) (y K) ≤
          tol * hnagLyapunov f xStar (μ_seq 0) (x 0) (y 0) ∧
        (K : ℝ) ≤ (1 + Real.sqrt (2 * r * L / μ)) * Real.log (1 / tol) + 1) := by
  have hE₀_nn := hnagLyapunov_nonneg_of_isMin (μ := μ_seq 0) (by linarith [hμ_ge 0]) hmin
    (x 0) (y 0)
  have hlin : ∀ k : ℕ, hnagLyapunov f xStar (μ_seq k) (x k) (y k) ≤
      ((1 + Real.sqrt (μ / (2 * r * L)))⁻¹) ^ k * hnagLyapunov f xStar (μ_seq 0) (x 0) (y 0) :=
    fun k ↦ by
      rw [show μ / (2 * r * L) = (μ / 2) / (r * L) by ring]
      simpa only [sub_zero] using le_pow_mul_of_cumPerturbFrom_nonpos
        (E_seq := fun i ↦ hnagLyapunov f xStar (μ_seq i) (x i) (y i))
        (ρ := (1 + Real.sqrt ((μ / 2) / (r * L)))⁻¹) (fun i _ ↦ by positivity)
        (fun i _ ↦ inv_one_add_sqrt_le (by positivity) (hμ_ge i) (hL_pos i) (hL_le i))
        (by simpa only [sub_zero] using hE₀_nn)
        (fun i _ ↦ hnagLyapunov_step_strongConvex_le (hL_pos i) (by linarith [hμ_ge i]) hμ
          (hμ_mono i) (hR i) hf (hsmooth.hasFDerivAt (x (i + 1))) rfl (hx i) (hy i)) (hp k)
  refine ⟨hlin, fun tol htol htol1 ↦ ?_⟩
  obtain ⟨hpow, hK⟩ := inv_one_add_sqrt_pow_le_tol hμ hL hr htol htol1
  exact ⟨(hlin _).trans (mul_le_mul_of_nonneg_right hpow hE₀_nn), hK⟩

/-- Multi-stage strongly convex complexity when `0 < μ ≤ ε₀`: pre-terminal halving reaches `sStar`
(`μ / 2 < stageEps ε₀ sStar ≤ μ`) in `O(√(ε₀ / μ))` steps with `E(k_stage sStar) ≤ M * E₀`, after
which the terminal stage contracts linearly to `E(k_stage sStar + K) / E₀ ≤ tol` in
`O(√(L / μ) ln(M / tol))` steps. -/
theorem a2gd_strongly_convex_multistage_complexity {L μ ε₀ r R tol : ℝ} {m₀ : ℕ}
    {f : E → ℝ} {g : E → E} {xStar : E} (hL : 0 < L) (hμ : 0 < μ) (hμε : μ ≤ ε₀) (hr : 1 ≤ r)
    (htol : 0 < tol) (htol1 : tol < 1) (hf : StrongConvexOn univ μ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hmin : IsMinOn f univ xStar)
    (hm₀ : (1 + Real.sqrt (r * L / ε₀)) * Real.log 4 ≤ (m₀ : ℝ))
    {x y : ℕ → E} {L_seq μ_seq : ℕ → ℝ} {k_stage : ℕ → ℕ} (hk0 : k_stage 0 = 0)
    (hE₀_pos : 0 < hnagLyapunov f xStar (μ_seq 0) (x 0) (y 0))
    (hk_mono : ∀ j : ℕ, μ < stageEps ε₀ j → k_stage j ≤ k_stage (j + 1))
    (hk_diff : ∀ j : ℕ, μ < stageEps ε₀ j → k_stage (j + 1) - k_stage j ≤ stageBudget m₀ j)
    (hpre : ∀ j : ℕ, μ < stageEps ε₀ j →
      hnagLyapunov f xStar (μ_seq (k_stage (j + 1))) (x (k_stage (j + 1))) (y (k_stage (j + 1))) /
          hnagLyapunov f xStar (μ_seq 0) (x 0) (y 0) ≤
        (R ^ 2 + 1) * stageEps ε₀ (j + 1) ∨
      (k_stage (j + 1) = k_stage j + stageBudget m₀ j ∧
        a2gdInnerStageCond L r (stageEps ε₀ j) R f g xStar x y L_seq μ_seq
          (k_stage j) (stageBudget m₀ j)))
    (hterm : ∀ s : ℕ, μ / 2 < stageEps ε₀ s → stageEps ε₀ s ≤ μ →
      ∀ K : ℕ, a2gdInnerStageCond L r (stageEps ε₀ s) R f g xStar x y L_seq μ_seq
        (k_stage s) K) :
    let E₀ := hnagLyapunov f xStar (μ_seq 0) (x 0) (y 0)
    let M := max 1 (max ((R ^ 2 + 1) * μ) ((2 * R ^ 2 / E₀ + 1 / ε₀) * μ))
    ∃ sStar K : ℕ, μ / 2 < stageEps ε₀ sStar ∧ stageEps ε₀ sStar ≤ μ ∧
      (k_stage sStar : ℝ) ≤
        ((m₀ : ℝ) + Real.sqrt 2 + 1) * (Real.sqrt 2 + 1) * Real.sqrt (2 * ε₀ / μ) ∧
      (K : ℝ) ≤ (1 + Real.sqrt (2 * r * L / μ)) * Real.log (M / tol) + 1 ∧
      hnagLyapunov f xStar (μ_seq (k_stage sStar + K)) (x (k_stage sStar + K))
          (y (k_stage sStar + K)) / E₀ ≤ tol := by
  intro E₀ M
  have hε₀ : 0 < ε₀ := hμ.trans_le hμε
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hf_conv : ConvexOn ℝ univ f := hf.convexOn fun _ ↦ by positivity
  obtain ⟨sStar, hgt, hle, hpre_lt, hsum⟩ := exists_terminal_stage_of_pos m₀ hμ hμε
  have hm₀' : (1 + Real.sqrt (r * L / ε₀)) * Real.log (1 / (1 / 4 : ℝ)) ≤ (m₀ : ℝ) := by
    simpa only [one_div_one_div] using hm₀
  have hEs_le_max :
      hnagLyapunov f xStar (μ_seq (k_stage sStar)) (x (k_stage sStar)) (y (k_stage sStar)) ≤
        max ((R ^ 2 + 1) * E₀) (2 * R ^ 2 + E₀ / ε₀) * stageEps ε₀ sStar :=
    multistage_energy_bound_paper_trigger
      (E_stage := fun j ↦ hnagLyapunov f xStar (μ_seq (k_stage j)) (x (k_stage j)) (y (k_stage j)))
      (by rw [hk0]) hE₀_pos.le hε₀ fun j hj ↦ by
        rcases hpre j (hpre_lt j hj) with hearly | ⟨hk_eq, htr⟩
        · left
          have h := (div_le_iff₀ hE₀_pos).mp hearly
          linarith
        · right
          exact a2gd_full_budget_step hL hr_pos hε₀ (by norm_num) (by norm_num) hm₀' hf_conv
            hsmooth hmin hk_eq htr
  have hM_ge : 1 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := zero_lt_one.trans_le hM_ge
  have hEs_le_M :
      hnagLyapunov f xStar (μ_seq (k_stage sStar)) (x (k_stage sStar)) (y (k_stage sStar)) ≤
        M * E₀ := by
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
  set t : ℝ := Real.sqrt (μ / (2 * r * L))
  set K : ℕ := Nat.ceil (Real.log (M / tol) / Real.log (1 + t))
  obtain ⟨hstep, hμ_ge, hp⟩ := (a2gdInnerStageCond_iff ..).mp (hterm sStar hgt hle K)
  obtain ⟨hpow, hK⟩ := inv_one_add_sqrt_pow_le_tol hμ hL hr htolM_pos htolM_lt
  rw [hdiv_eq] at hpow hK
  have hεs_pos : 0 < stageEps ε₀ sStar := by linarith
  have hμs_ge : stageEps ε₀ sStar ≤ μ_seq (k_stage sStar) := by
    have h := ((a2gdInnerStageCond_iff ..).mp (hterm sStar hgt hle (K + 1))).2.1 0 (Nat.succ_pos K)
    simpa only [add_zero] using h
  have hEs_nn := hnagLyapunov_nonneg_of_isMin (hεs_pos.le.trans hμs_ge) hmin
    (x (k_stage sStar)) (y (k_stage sStar))
  have ht_eq : t = Real.sqrt ((μ / 2) / (r * L)) := by dsimp only [t]; congr 1; ring
  have hlin := le_pow_mul_of_cumPerturbFrom_nonpos
    (E_seq := fun i ↦ hnagLyapunov f xStar (μ_seq (k_stage sStar + i))
      (x (k_stage sStar + i)) (y (k_stage sStar + i)))
    (ρ := (1 + t)⁻¹) (fun i _ ↦ by positivity)
    (fun i hi ↦ ht_eq ▸ inv_one_add_sqrt_le (by positivity) (hgt.le.trans (hμ_ge i hi))
      (hstep i hi).2.2.2.1 (hstep i hi).2.2.2.2.1)
    (by simpa only [add_zero, sub_zero] using hEs_nn)
    (fun i hi ↦ hnagLyapunov_step_strongConvex_of_eps_le (hstep i hi).2.2.2.1 hεs_pos hle
      (hμ_ge i hi) (hstep i hi).2.2.1 (hstep i hi).2.2.2.2.2 hf
      (hsmooth.hasFDerivAt (x (k_stage sStar + i + 1))) rfl (hstep i hi).1 (hstep i hi).2.1) hp
  simp only [add_zero, sub_zero] at hlin
  have hfinal : hnagLyapunov f xStar (μ_seq (k_stage sStar + K)) (x (k_stage sStar + K))
      (y (k_stage sStar + K)) ≤ tol * E₀ := by
    calc hnagLyapunov f xStar (μ_seq (k_stage sStar + K)) (x (k_stage sStar + K))
            (y (k_stage sStar + K))
        ≤ ((1 + t)⁻¹) ^ K * hnagLyapunov f xStar (μ_seq (k_stage sStar))
            (x (k_stage sStar)) (y (k_stage sStar)) := hlin
      _ ≤ (tol / M) * (M * E₀) := mul_le_mul hpow hEs_le_M hEs_nn htolM_pos.le
      _ = tol * E₀ := by field_simp [hM_pos.ne']
  exact ⟨sStar, K, hgt, hle,
    (stage_step_sum_le sStar hk0 (fun j hj ↦ hk_mono j (hpre_lt j hj))
      (fun j hj ↦ hk_diff j (hpre_lt j hj))).trans hsum,
    hK, (div_le_iff₀ hE₀_pos).mpr hfinal⟩

/-! ### 5. Executable inner-stage `A²GD` and non-degenerate 2D benchmarks -/

/-- State of an inner-stage smooth `A²GD` iterate. -/
@[ext] structure A2gdState (E : Type*) where
  /-- Current primal iterate `x_k`. -/
  x : E
  /-- Current auxiliary iterate `y_k`. -/
  y : E
  /-- Candidate smoothness estimate `L_k`. -/
  lipCand : ℝ
  /-- Candidate strong-convexity estimate `μ_k`. -/
  muEst : ℝ
  /-- Carried cumulative perturbation `p_k`. -/
  cumPert : ℝ

/-- Tentative next cumulative perturbation `p_{k+1}` at trial `(L_cur, μ_cur)`. -/
noncomputable def a2gdTrialPert (ε R : ℝ) (f : E → ℝ) (g : E → E) (s : A2gdState E)
    (L_cur μ_cur : ℝ) : ℝ :=
  let α := Real.sqrt (μ_cur / L_cur); let xN := hnagStepX α L_cur g s.x s.y
  (1 + α)⁻¹ * (s.cumPert + (a2gdPerturbOne L_cur f g s.x xN +
    a2gdPerturbTwo L_cur μ_cur (a2gdRadiusSq ε μ_cur R) g s.x xN (hnagStepY α μ_cur g xN s.y)))

theorem a2gdTrialPert_def : a2gdTrialPert (E := E) = fun ε R f g s L_cur μ_cur ↦
    let α := Real.sqrt (μ_cur / L_cur); let xN := hnagStepX α L_cur g s.x s.y
    (1 + α)⁻¹ * (s.cumPert + (a2gdPerturbOne L_cur f g s.x xN +
      a2gdPerturbTwo L_cur μ_cur (a2gdRadiusSq ε μ_cur R) g s.x xN
        (hnagStepY α μ_cur g xN s.y))) := by rfl

@[simp, grind =] theorem a2gdTrialPert_apply (ε R : ℝ) (f : E → ℝ) (g : E → E) (s : A2gdState E)
    (L_cur μ_cur : ℝ) : a2gdTrialPert ε R f g s L_cur μ_cur =
      (1 + Real.sqrt (μ_cur / L_cur))⁻¹ * (s.cumPert +
        (a2gdPerturbOne L_cur f g s.x (hnagStepX (Real.sqrt (μ_cur / L_cur)) L_cur g s.x s.y) +
         a2gdPerturbTwo L_cur μ_cur (a2gdRadiusSq ε μ_cur R) g s.x
           (hnagStepX (Real.sqrt (μ_cur / L_cur)) L_cur g s.x s.y)
           (hnagStepY (Real.sqrt (μ_cur / L_cur)) μ_cur g
             (hnagStepX (Real.sqrt (μ_cur / L_cur)) L_cur g s.x s.y) s.y))) := by rfl

/-- Joint `(L_cur, μ_cur)` backtracking trajectory using Cavalcanti scaling when `b_k^(1) > 0`
and geometric floor-clamped reduction when `b_k^(2) > 0`. -/
noncomputable def a2gdBacktrackIter (r ε R : ℝ) (f : E → ℝ) (g : E → E) (s : A2gdState E) :
    ℕ → ℝ × ℝ
  | 0 => (s.lipCand, s.muEst)
  | n + 1 =>
    let cur := a2gdBacktrackIter r ε R f g s n; let α := Real.sqrt (cur.2 / cur.1)
    let xN := hnagStepX α cur.1 g s.x s.y; let yN := hnagStepY α cur.2 g xN s.y
    if a2gdTrialPert ε R f g s cur.1 cur.2 ≤ 0 then cur
    else if ¬ a2gdPerturbOne cur.1 f g s.x xN ≤ 0 then
      (adaptiveBacktrackStep r cur.1 (bregmanLineSearchRatio cur.1 f g s.x xN), cur.2)
    else (cur.1, max ε (min (cur.2 / 2)
      (a2gdMuCandidate cur.1 cur.2 (a2gdRadiusSq ε cur.2 R) g s.x xN yN)))

@[simp, grind =] theorem a2gdBacktrackIter_zero (r ε R : ℝ) (f : E → ℝ) (g : E → E)
    (s : A2gdState E) : a2gdBacktrackIter r ε R f g s 0 = (s.lipCand, s.muEst) := by rfl

@[simp, grind =] theorem a2gdBacktrackIter_succ (r ε R : ℝ) (f : E → ℝ) (g : E → E)
    (s : A2gdState E) (n : ℕ) : a2gdBacktrackIter r ε R f g s (n + 1) =
      let cur := a2gdBacktrackIter r ε R f g s n; let α := Real.sqrt (cur.2 / cur.1)
      let xN := hnagStepX α cur.1 g s.x s.y; let yN := hnagStepY α cur.2 g xN s.y
      if a2gdTrialPert ε R f g s cur.1 cur.2 ≤ 0 then cur
      else if ¬ a2gdPerturbOne cur.1 f g s.x xN ≤ 0 then
        (adaptiveBacktrackStep r cur.1 (bregmanLineSearchRatio cur.1 f g s.x xN), cur.2)
      else (cur.1, max ε (min (cur.2 / 2)
        (a2gdMuCandidate cur.1 cur.2 (a2gdRadiusSq ε cur.2 R) g s.x xN yN))) := by rfl

/-- First backtracking step index at which `a2gdTrialPert ≤ 0`. -/
noncomputable def a2gdBacktrackSteps (r ε R : ℝ) (f : E → ℝ) (g : E → E) (s : A2gdState E) : ℕ := by
  classical
  exact if h : ∃ n : ℕ, a2gdTrialPert ε R f g s
      (a2gdBacktrackIter r ε R f g s n).1 (a2gdBacktrackIter r ε R f g s n).2 ≤ 0
    then Nat.find h else 0

/-- Accepted `(L_used, μ_used)` pair returned by inner-stage backtracking. -/
noncomputable def a2gdBacktrack (r ε R : ℝ) (f : E → ℝ) (g : E → E) (s : A2gdState E) : ℝ × ℝ :=
  a2gdBacktrackIter r ε R f g s (a2gdBacktrackSteps r ε R f g s)

theorem a2gdBacktrack_def : a2gdBacktrack (E := E) = fun r ε R f g s ↦
    a2gdBacktrackIter r ε R f g s (a2gdBacktrackSteps r ε R f g s) := by rfl

@[simp, grind =] theorem a2gdBacktrack_apply (r ε R : ℝ) (f : E → ℝ) (g : E → E) (s : A2gdState E) :
    a2gdBacktrack r ε R f g s =
      a2gdBacktrackIter r ε R f g s (a2gdBacktrackSteps r ε R f g s) := by rfl

/-- One complete inner-stage iteration of smooth `A²GD`. -/
noncomputable def a2gdInnerStep (r ε R : ℝ) (f : E → ℝ) (g : E → E) (s : A2gdState E) :
    A2gdState E :=
  let bt := a2gdBacktrack r ε R f g s; let α := Real.sqrt (bt.2 / bt.1)
  let xN := hnagStepX α bt.1 g s.x s.y; let yN := hnagStepY α bt.2 g xN s.y
  let Rsq := a2gdRadiusSq ε bt.2 R
  { x := xN, y := yN
    lipCand := by
      classical
      exact if 0 < bregmanDivergence f s.x xN ∧ g xN ≠ g s.x then secantCurvature f g s.x xN
        else bt.1
    muEst := if 0 < Rsq - (1 + α) * ‖xN - yN‖ ^ 2 then
        max ε (min bt.2 (a2gdMuCandidate bt.1 bt.2 Rsq g s.x xN yN)) else bt.2
    cumPert := a2gdTrialPert ε R f g s bt.1 bt.2 }

@[simp, grind =] theorem a2gdInnerStep_x (r ε R : ℝ) (f : E → ℝ) (g : E → E) (s : A2gdState E) :
    (a2gdInnerStep r ε R f g s).x =
      hnagStepX (Real.sqrt ((a2gdBacktrack r ε R f g s).2 / (a2gdBacktrack r ε R f g s).1))
        (a2gdBacktrack r ε R f g s).1 g s.x s.y := by rfl

@[simp, grind =] theorem a2gdInnerStep_y (r ε R : ℝ) (f : E → ℝ) (g : E → E) (s : A2gdState E) :
    (a2gdInnerStep r ε R f g s).y =
      hnagStepY (Real.sqrt ((a2gdBacktrack r ε R f g s).2 / (a2gdBacktrack r ε R f g s).1))
        (a2gdBacktrack r ε R f g s).2 g (a2gdInnerStep r ε R f g s).x s.y := by rfl

@[simp, grind =] theorem a2gdInnerStep_cumPert (r ε R : ℝ) (f : E → ℝ) (g : E → E)
    (s : A2gdState E) : (a2gdInnerStep r ε R f g s).cumPert =
      a2gdTrialPert ε R f g s (a2gdBacktrack r ε R f g s).1 (a2gdBacktrack r ε R f g s).2 := by
  rfl

/-- Iterated inner-stage `A²GD` trajectory starting from `(x₀, y₀, L₀, μ₀, 0)`. -/
noncomputable def a2gdInnerRun (r ε R L₀ μ₀ : ℝ) (f : E → ℝ) (g : E → E) (x₀ y₀ : E) :
    ℕ → A2gdState E
  | 0 => ⟨x₀, y₀, L₀, μ₀, 0⟩
  | k + 1 => a2gdInnerStep r ε R f g (a2gdInnerRun r ε R L₀ μ₀ f g x₀ y₀ k)

@[simp, grind =] theorem a2gdInnerRun_zero (r ε R L₀ μ₀ : ℝ) (f : E → ℝ) (g : E → E) (x₀ y₀ : E) :
    a2gdInnerRun r ε R L₀ μ₀ f g x₀ y₀ 0 = ⟨x₀, y₀, L₀, μ₀, 0⟩ := by rfl

@[simp, grind =] theorem a2gdInnerRun_succ (r ε R L₀ μ₀ : ℝ) (f : E → ℝ) (g : E → E) (x₀ y₀ : E)
    (k : ℕ) : a2gdInnerRun r ε R L₀ μ₀ f g x₀ y₀ (k + 1) =
      a2gdInnerStep r ε R f g (a2gdInnerRun r ε R L₀ μ₀ f g x₀ y₀ k) := by rfl

private lemma a2gd_b1_step {L r L_cur : ℝ} {f : E → ℝ} {g : E → E} {x xN : E}
    (hL : 0 < L) (hr : 1 < r) (hLcur : 0 < L_cur) (hf : ConvexOn ℝ univ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hb1 : ¬ a2gdPerturbOne L_cur f g x xN ≤ 0) :
    L_cur < L ∧ r * L_cur < adaptiveBacktrackStep r L_cur (bregmanLineSearchRatio L_cur f g x xN) ∧
      adaptiveBacktrackStep r L_cur (bregmanLineSearchRatio L_cur f g x xN) ≤ r * L := by
  have hp_pos : 0 < 1 / (2 * L_cur) * ‖g xN - g x‖ ^ 2 - bregmanDivergence f x xN := by
    simpa only [a2gdPerturbOne_apply, gdPerturbOne_apply] using not_le.mp hb1
  have hlt_L : L_cur < L := by
    by_contra hge
    linarith [div_two_mul_norm_grad_sub_sq_le_bregmanDivergence_of_le hL hf hsmooth
      (not_lt.mp hge) x xN]
  have hconv : 0 ≤ bregmanDivergence f x xN := by
    rw [bregmanDivergence_eq_inner (hsmooth.hasFDerivAt xN) x]
    linarith [hf.add_inner_le_of_hasFDerivAt (hsmooth.hasFDerivAt xN) x]
  have hgn : 0 < ‖g xN - g x‖ ^ 2 := by
    by_contra h0; rw [le_antisymm (not_lt.mp h0) (sq_nonneg _), mul_zero] at hp_pos; linarith
  have hg_ne : g xN ≠ g x := fun h ↦ by
    rw [h, sub_self, norm_zero, sq, mul_zero] at hgn; exact lt_irrefl 0 hgn
  have hbreg : 0 < bregmanDivergence f x xN := lt_of_lt_of_le (by positivity)
    (div_two_mul_norm_grad_sub_sq_le_bregmanDivergence_of_le hL hf hsmooth le_rfl x xN)
  have hv_lt : bregmanLineSearchRatio L_cur f g x xN < 1 := by
    rw [bregmanLineSearchRatio_apply, div_lt_one hgn]
    have hm := mul_lt_mul_of_pos_left (sub_pos.mp hp_pos) (by positivity : 0 < 2 * L_cur)
    rwa [← mul_assoc, mul_one_div_cancel (by positivity : 2 * L_cur ≠ 0), one_mul] at hm
  exact ⟨hlt_L, adaptiveBacktrackStep_gt_and_le_of_ratio_lt_one hL hr hLcur hf hsmooth hg_ne
    hbreg hv_lt⟩

private lemma a2gdBacktrack_spec {L r ε R : ℝ} {f : E → ℝ} {g : E → E} {s : A2gdState E}
    (hL : 0 < L) (hr : 1 < r) (hε : 0 < ε) (hLs : 0 < s.lipCand) (hμs : ε ≤ s.muEst)
    (hps : s.cumPert ≤ 0) (hf : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g) :
    let bt := a2gdBacktrack r ε R f g s
    s.lipCand ≤ bt.1 ∧ bt.1 ≤ max s.lipCand (r * L) ∧ ε ≤ bt.2 ∧ bt.2 ≤ s.muEst ∧
      a2gdTrialPert ε R f g s bt.1 bt.2 ≤ 0 := by
  classical
  set iter := a2gdBacktrackIter r ε R f g s
  have hsucc : ∀ n, iter (n + 1) =
      let cur := iter n; let α := Real.sqrt (cur.2 / cur.1)
      let xN := hnagStepX α cur.1 g s.x s.y; let yN := hnagStepY α cur.2 g xN s.y
      if a2gdTrialPert ε R f g s cur.1 cur.2 ≤ 0 then cur
      else if ¬ a2gdPerturbOne cur.1 f g s.x xN ≤ 0 then
        (adaptiveBacktrackStep r cur.1 (bregmanLineSearchRatio cur.1 f g s.x xN), cur.2)
      else (cur.1, max ε (min (cur.2 / 2)
        (a2gdMuCandidate cur.1 cur.2 (a2gdRadiusSq ε cur.2 R) g s.x xN yN))) :=
    a2gdBacktrackIter_succ r ε R f g s
  have hbd : ∀ n : ℕ, s.lipCand ≤ (iter n).1 ∧ (iter n).1 ≤ max s.lipCand (r * L) ∧
      ε ≤ (iter n).2 ∧ (iter n).2 ≤ s.muEst := by
    intro n; induction n with
    | zero => exact ⟨le_rfl, le_max_left _ _, hμs, le_rfl⟩
    | succ n ih =>
      obtain ⟨hL1, hL2, hμ1, hμ2⟩ := ih; rw [hsucc n]; dsimp only
      by_cases ht : a2gdTrialPert ε R f g s (iter n).1 (iter n).2 ≤ 0
      · simp only [ht, ↓reduceIte]; exact ⟨hL1, hL2, hμ1, hμ2⟩
      · simp only [ht, ↓reduceIte]
        by_cases hb1 : a2gdPerturbOne (iter n).1 f g s.x
            (hnagStepX (Real.sqrt ((iter n).2 / (iter n).1)) (iter n).1 g s.x s.y) ≤ 0
        · simp only [hb1, not_true_eq_false, ↓reduceIte]
          exact ⟨hL1, hL2, le_max_left _ _,
            max_le hμs ((min_le_left _ _).trans (by linarith [hε.trans_le hμ1]))⟩
        · simp only [hb1, not_false_eq_true, ↓reduceIte]
          obtain ⟨_, hgt, hle⟩ := a2gd_b1_step hL hr (hLs.trans_le hL1) hf hsmooth hb1
          exact ⟨hL1.trans ((le_mul_of_one_le_left (hLs.trans_le hL1).le hr.le).trans hgt.le),
            hle.trans (le_max_right _ _), hμ1, hμ2⟩
  have hstop : ∃ n : ℕ, a2gdTrialPert ε R f g s (iter n).1 (iter n).2 ≤ 0 := by
    obtain ⟨NL, hNL⟩ := exists_nat_gt ((L / s.lipCand) / (r - 1))
    have hNL_ge : L ≤ r ^ NL * s.lipCand := by
      have h1 := (div_lt_iff₀ (show 0 < r - 1 by linarith)).mp hNL
      have h2 := one_add_mul_le_pow (show (-2 : ℝ) ≤ r - 1 by linarith) NL
      rw [show (1 : ℝ) + (r - 1) = r by ring] at h2
      exact (div_le_iff₀ hLs).mp (by linarith)
    obtain ⟨NM, hNM⟩ := exists_nat_gt (s.muEst / ε)
    have hNM_le : s.muEst / (2 : ℝ) ^ NM ≤ ε := by
      have hpow : (NM : ℝ) < (2 : ℝ) ^ NM := by exact_mod_cast Nat.lt_two_pow_self
      have hm := (div_lt_iff₀ hε).mp (hNM.trans hpow)
      rw [div_le_iff₀ (by positivity)]; linarith
    have hcnt : ∀ n : ℕ, (∀ m < n, ¬ a2gdTrialPert ε R f g s (iter m).1 (iter m).2 ≤ 0) →
        ∃ c1 c2 : ℕ, c1 + c2 = n ∧ c1 ≤ NL ∧ c2 ≤ NM ∧
          r ^ c1 * s.lipCand ≤ (iter n).1 ∧ (iter n).2 ≤ max ε (s.muEst / (2 : ℝ) ^ c2) := by
      intro n; induction n with
      | zero => exact fun _ ↦ ⟨0, 0, rfl, Nat.zero_le _, Nat.zero_le _,
          by simp [iter], by simp [iter]⟩
      | succ n ih =>
        intro hno
        obtain ⟨c1, c2, hsum, hN1, hN2, hLpow, hMpow⟩ := ih fun m hm ↦ hno m (Nat.lt_succ_of_lt hm)
        obtain ⟨hL1, _, hμ1, _⟩ := hbd n
        have hposL := hLs.trans_le hL1; have hposM := hε.trans_le hμ1
        have ht := hno n (Nat.lt_succ_self n)
        rw [hsucc n]; dsimp only; simp only [ht, ↓reduceIte]
        by_cases hb1 : a2gdPerturbOne (iter n).1 f g s.x
            (hnagStepX (Real.sqrt ((iter n).2 / (iter n).1)) (iter n).1 g s.x s.y) ≤ 0
        · simp only [hb1, not_true_eq_false, ↓reduceIte]
          have hb2 : ¬ a2gdPerturbTwo (iter n).1 (iter n).2 (a2gdRadiusSq ε (iter n).2 R) g s.x
              (hnagStepX (Real.sqrt ((iter n).2 / (iter n).1)) (iter n).1 g s.x s.y)
              (hnagStepY (Real.sqrt ((iter n).2 / (iter n).1)) (iter n).2 g
                (hnagStepX (Real.sqrt ((iter n).2 / (iter n).1)) (iter n).1 g s.x s.y) s.y) ≤ 0 :=
            fun hle ↦ ht (by
              rw [a2gdTrialPert_apply]
              exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
          have hlt2 : c2 < NM := by
            by_contra hge
            rw [le_antisymm hN2 (not_lt.mp hge), max_eq_left hNM_le] at hMpow
            exact hb2 (a2gdPerturbTwo_nonpos_of_radiusSq_nonpos hposL hposM
              (by rw [le_antisymm hMpow hμ1, a2gdRadiusSq_apply, div_self hε.ne', sub_self,
                zero_mul]) g _ _ _)
          refine ⟨c1, c2 + 1, by omega, hN1, hlt2, hLpow,
            max_le (le_max_left _ _) ((min_le_left _ _).trans ?_)⟩
          rcases max_cases ε (s.muEst / (2 : ℝ) ^ c2) with ⟨hm, _⟩ | ⟨hm, _⟩
          · rw [hm] at hMpow; exact (by linarith : (iter n).2 / 2 ≤ ε).trans (le_max_left _ _)
          · rw [hm] at hMpow
            exact (show (iter n).2 / 2 ≤ s.muEst / (2 : ℝ) ^ (c2 + 1) by
              rw [pow_succ, ← div_div]; linarith).trans (le_max_right _ _)
        · simp only [hb1, not_false_eq_true, ↓reduceIte]
          obtain ⟨hlt, hgt, _⟩ := a2gd_b1_step hL hr hposL hf hsmooth hb1
          have hlt1 : c1 < NL := by
            by_contra hge; rw [le_antisymm hN1 (not_lt.mp hge)] at hLpow; linarith
          refine ⟨c1 + 1, c2, by omega, hlt1, hN2, ?_, hMpow⟩
          rw [pow_succ, mul_comm (r ^ c1), mul_assoc]
          exact (mul_le_mul_of_nonneg_left hLpow (zero_lt_one.trans hr).le).trans hgt.le
    by_contra hall; push Not at hall
    obtain ⟨c1, c2, h1, h2, h3, _⟩ := hcnt (NL + NM + 1) fun m _ ↦ not_le.mpr (hall m); omega
  dsimp only; rw [a2gdBacktrack_apply]
  have hspec : a2gdTrialPert ε R f g s (iter (a2gdBacktrackSteps r ε R f g s)).1
      (iter (a2gdBacktrackSteps r ε R f g s)).2 ≤ 0 := by
    have hstop' : ∃ n : ℕ, a2gdTrialPert ε R f g s (a2gdBacktrackIter r ε R f g s n).1
        (a2gdBacktrackIter r ε R f g s n).2 ≤ 0 := hstop
    dsimp only [a2gdBacktrackSteps]
    simp only [hstop', ↓reduceDIte]
    exact Nat.find_spec hstop'
  obtain ⟨h1, h2, h3, h4⟩ := hbd (a2gdBacktrackSteps r ε R f g s)
  exact ⟨h1, h2, h3, h4, hspec⟩

/-- Core invariants of `a2gdInnerRun` on any convex `L`-smooth function (`0 < L`, `1 < r`, `0 < ε`,
`0 < L₀`, `ε ≤ μ₀`): `0 < L_used ≤ max L₀ (r * L)`, monotone `ε ≤ μ_used ≤ μ₀`, and `p_k ≤ 0`. -/
theorem a2gdInnerRun_invariants {L r ε R L₀ μ₀ : ℝ} {f : E → ℝ} {g : E → E}
    (hL : 0 < L) (hr : 1 < r) (hε : 0 < ε) (hL₀ : 0 < L₀) (hμ₀ : ε ≤ μ₀)
    (hf : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g) (x₀ y₀ : E) (k : ℕ) :
    let s := a2gdInnerRun r ε R L₀ μ₀ f g x₀ y₀
    let bt := fun i ↦ a2gdBacktrack r ε R f g (s i)
    0 < (s k).lipCand ∧ (s k).lipCand ≤ max L₀ (r * L) ∧ ε ≤ (s k).muEst ∧ (s k).muEst ≤ μ₀ ∧
      (s k).cumPert ≤ 0 ∧ 0 < (bt k).1 ∧ (bt k).1 ≤ max L₀ (r * L) ∧ ε ≤ (bt k).2 ∧
      (bt k).2 ≤ (s k).muEst ∧ (s (k + 1)).muEst ≤ (bt k).2 := by
  dsimp only
  have hstep_inv : ∀ s : A2gdState E, 0 < s.lipCand → s.lipCand ≤ max L₀ (r * L) → ε ≤ s.muEst →
      s.muEst ≤ μ₀ → s.cumPert ≤ 0 →
      let bt := a2gdBacktrack r ε R f g s; let sN := a2gdInnerStep r ε R f g s
      0 < bt.1 ∧ bt.1 ≤ max L₀ (r * L) ∧ ε ≤ bt.2 ∧ bt.2 ≤ s.muEst ∧ 0 < sN.lipCand ∧
        sN.lipCand ≤ max L₀ (r * L) ∧ ε ≤ sN.muEst ∧ sN.muEst ≤ bt.2 ∧ sN.cumPert ≤ 0 := by
    intro s hLp hLu hμl hμu hp
    obtain ⟨hb1, hb2, hb3, hb4, hb5⟩ := a2gdBacktrack_spec (R := R) hL hr hε hLp hμl hp hf hsmooth
    have hbt_pos := hLp.trans_le hb1
    have hbt_le := hb2.trans (max_le hLu (le_max_right _ _))
    refine ⟨hbt_pos, hbt_le, hb3, hb4, ?_, ?_, ?_, ?_, hb5⟩
    · dsimp only [a2gdInnerStep]; split_ifs with h
      · rw [secantCurvature_apply]
        have hgn : 0 < ‖g s.x - g _‖ ^ 2 :=
          sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm h.2)))
        have := h.1; positivity
      · exact hbt_pos
    · dsimp only [a2gdInnerStep]; split_ifs with h
      · rw [secantCurvature_apply, div_le_iff₀ (by linarith [h.1])]
        have hcc := div_two_mul_norm_grad_sub_sq_le_bregmanDivergence_of_le hL hf hsmooth le_rfl
          s.x (a2gdInnerStep r ε R f g s).x
        rw [a2gdInnerStep_x, norm_sub_rev] at hcc
        have hL_le : L ≤ max L₀ (r * L) :=
          (le_mul_of_one_le_left hL.le hr.le).trans (le_max_right _ _)
        have hm := mul_le_mul_of_nonneg_left hcc (by positivity : 0 ≤ 2 * L)
        rw [← mul_assoc, mul_one_div_cancel (by positivity : 2 * L ≠ 0), one_mul] at hm
        nlinarith [h.1]
      · exact hbt_le
    · dsimp only [a2gdInnerStep]; split_ifs; exacts [le_max_left _ _, hb3]
    · dsimp only [a2gdInnerStep]; split_ifs; exacts [max_le hb3 (min_le_left _ _), le_rfl]
  induction k with
  | zero =>
    obtain ⟨a, b, c, d, _, _, _, e, _⟩ :=
      hstep_inv ⟨x₀, y₀, L₀, μ₀, 0⟩ hL₀ (le_max_left _ _) hμ₀ le_rfl le_rfl
    exact ⟨hL₀, le_max_left _ _, hμ₀, le_rfl, le_rfl, a, b, c, d, e⟩
  | succ k ih =>
    obtain ⟨h1, h2, h3, h4, h5, _⟩ := ih
    obtain ⟨_, _, _, hb4, h6, h7, h8, h9, h10⟩ := hstep_inv _ h1 h2 h3 h4 h5
    obtain ⟨a, b, c, d, _, _, _, e, _⟩ := hstep_inv _ h6 h7 h8 (h9.trans (hb4.trans h4)) h10
    exact ⟨h6, h7, h8, h9.trans (hb4.trans h4), h10, a, b, c, d, e⟩

/-- The carried field `(a2gdInnerRun ... k).cumPert` equals `cumPerturbFrom` over steps `0..k-1`. -/
theorem a2gdInnerRun_cumPert_eq (r ε R L₀ μ₀ : ℝ) (f : E → ℝ) (g : E → E) (x₀ y₀ : E) (k : ℕ) :
    let s := a2gdInnerRun r ε R L₀ μ₀ f g x₀ y₀
    let bt := fun i ↦ a2gdBacktrack r ε R f g (s i)
    (s k).cumPert = cumPerturbFrom (fun i ↦ (1 + Real.sqrt ((bt i).2 / (bt i).1))⁻¹)
      (fun i ↦ a2gdPerturbOne (bt i).1 f g (s i).x (s (i + 1)).x +
        a2gdPerturbTwo (bt i).1 (bt i).2 (a2gdRadiusSq ε (bt i).2 R) g
          (s i).x (s (i + 1)).x (s (i + 1)).y) 0 k := by
  induction k with
  | zero => simp only [a2gdInnerRun_zero, cumPerturbFrom_zero]
  | succ k ih =>
    dsimp only at ih ⊢
    rw [a2gdInnerRun_succ, a2gdInnerStep_cumPert, a2gdTrialPert_apply, cumPerturbFrom_succ, ih]
    simp only [a2gdInnerRun_succ, a2gdInnerStep_x, a2gdInnerStep_y]

private lemma a2gdInnerRun_energy_le {r ε R L₀ μ₀ B : ℝ} {f : E → ℝ} {g : E → E} {xStar x₀ y₀ : E}
    (hmin : IsMinOn f univ xStar)
    (hL_pos : ∀ k, 0 < (a2gdBacktrack r ε R f g (a2gdInnerRun r ε R L₀ μ₀ f g x₀ y₀ k)).1)
    (hμ_pos : ∀ k, 0 < (a2gdBacktrack r ε R f g (a2gdInnerRun r ε R L₀ μ₀ f g x₀ y₀ k)).2)
    (hμ_mono : ∀ k, (a2gdBacktrack r ε R f g (a2gdInnerRun r ε R L₀ μ₀ f g x₀ y₀ (k + 1))).2 ≤
      (a2gdBacktrack r ε R f g (a2gdInnerRun r ε R L₀ μ₀ f g x₀ y₀ k)).2)
    (hp_le : ∀ k, (a2gdInnerRun r ε R L₀ μ₀ f g x₀ y₀ k).cumPert ≤ 0)
    (hd : ∀ k, HasFDerivAt f (innerSL ℝ (g (a2gdInnerRun r ε R L₀ μ₀ f g x₀ y₀ (k + 1)).x))
      (a2gdInnerRun r ε R L₀ μ₀ f g x₀ y₀ (k + 1)).x)
    (hrad : ∀ k, ‖(a2gdInnerRun r ε R L₀ μ₀ f g x₀ y₀ (k + 1)).x - xStar‖ ^ 2 -
      (2 / (a2gdBacktrack r ε R f g (a2gdInnerRun r ε R L₀ μ₀ f g x₀ y₀ k)).2) *
        bregmanDivergence f xStar (a2gdInnerRun r ε R L₀ μ₀ f g x₀ y₀ (k + 1)).x ≤
      a2gdRadiusSq ε (a2gdBacktrack r ε R f g (a2gdInnerRun r ε R L₀ μ₀ f g x₀ y₀ k)).2 R)
    (hE0 : hnagLyapunov f xStar (a2gdBacktrack r ε R f g ⟨x₀, y₀, L₀, μ₀, 0⟩).2 x₀ y₀ ≤ B)
    (k : ℕ) :
    hnagLyapunov f xStar (a2gdBacktrack r ε R f g (a2gdInnerRun r ε R L₀ μ₀ f g x₀ y₀ k)).2
      (a2gdInnerRun r ε R L₀ μ₀ f g x₀ y₀ k).x (a2gdInnerRun r ε R L₀ μ₀ f g x₀ y₀ k).y ≤ B := by
  set s := a2gdInnerRun r ε R L₀ μ₀ f g x₀ y₀
  set bt := fun i ↦ a2gdBacktrack r ε R f g (s i)
  have hsub : ∀ k, hnagLyapunov f xStar (bt k).2 (s k).x (s k).y - (s k).cumPert ≤ B := by
    intro k; induction k with
    | zero => simpa only [s, bt, a2gdInnerRun_zero, sub_zero] using hE0
    | succ k ih =>
      have hstep := hnagLyapunov_step_of_rad_le (err := 0) (hL_pos k) (hμ_pos k) (hμ_mono k) (hd k)
        rfl (a2gdInnerStep_x ..) (a2gdInnerStep_y ..) (by simpa only [add_zero] using hrad k)
      simp only [mul_zero, add_zero] at hstep
      change hnagLyapunov f xStar (bt (k + 1)).2 (s (k + 1)).x (s (k + 1)).y ≤
        (1 + Real.sqrt ((bt k).2 / (bt k).1))⁻¹ *
          (hnagLyapunov f xStar (bt k).2 (s k).x (s k).y +
            (a2gdPerturbOne (bt k).1 f g (s k).x (s (k + 1)).x +
              a2gdPerturbTwo (bt k).1 (bt k).2 (a2gdRadiusSq ε (bt k).2 R) g
                (s k).x (s (k + 1)).x (s (k + 1)).y)) at hstep
      have hp_eq : (s (k + 1)).cumPert = (1 + Real.sqrt ((bt k).2 / (bt k).1))⁻¹ * ((s k).cumPert +
          (a2gdPerturbOne (bt k).1 f g (s k).x (s (k + 1)).x +
           a2gdPerturbTwo (bt k).1 (bt k).2 (a2gdRadiusSq ε (bt k).2 R) g
             (s k).x (s (k + 1)).x (s (k + 1)).y)) := by
        simp only [s, bt, a2gdInnerRun_succ, a2gdInnerStep_cumPert, a2gdInnerStep_x,
          a2gdInnerStep_y, a2gdTrialPert_apply]
      have hnn : 0 ≤ hnagLyapunov f xStar (bt k).2 (s k).x (s k).y - (s k).cumPert := by
        linarith [hnagLyapunov_nonneg_of_isMin (hμ_pos k).le hmin (s k).x (s k).y, hp_le k]
      have hδ1 : (1 + Real.sqrt ((bt k).2 / (bt k).1))⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by linarith [Real.sqrt_nonneg ((bt k).2 / (bt k).1)])
      linarith [mul_le_mul_of_nonneg_right hδ1 hnn]
  linarith [hsub k, hp_le k]

end SmoothA2GDCore

section Benchmarks2D

private lemma plane_norm_sq' (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

/-- Non-degenerate 2D strongly convex benchmark (`anisoQuad`, `μ = 1`, `L = 4`, `r = 2`, `ε = 1`,
`L₀ = 1`, `μ₀ = 1`, `x₀ = y₀ = anisoQuadInit`) instantiating `a2gdInnerRun` and
`a2gd_strongly_convex_linear_rate` directly to achieve accelerated `(4 / 5)^k` convergence. -/
theorem anisoQuad_a2gd_witness :
    let s := a2gdInnerRun 2 1 4 1 1 anisoQuad anisoQuadGrad anisoQuadInit anisoQuadInit
    let bt := fun i ↦ a2gdBacktrack 2 1 4 anisoQuad anisoQuadGrad (s i)
    StrongConvexOn univ (1 : ℝ) anisoQuad ∧ TauCeti.HasLipschitzGrad (4 : ℝ) anisoQuad
      anisoQuadGrad ∧ IsMinOn anisoQuad univ 0 ∧
    (∀ k : ℕ, 1 ≤ (bt k).2 ∧ (s k).cumPert ≤ 0 ∧ 0 < (bt k).1 ∧ (bt k).1 ≤ 8 ∧
      hnagLyapunov anisoQuad 0 (bt k).2 (s k).x (s k).y ≤ (4 / 5 : ℝ) ^ k * (13 / 2)) := by
  obtain ⟨hsc, hsm, hmin, hgap, _, _⟩ := anisoQuad_adGdRun_witness
  have hconv : ConvexOn ℝ univ anisoQuad := hsc.convexOn fun _ ↦ by positivity
  set s := a2gdInnerRun 2 1 4 1 1 anisoQuad anisoQuadGrad anisoQuadInit anisoQuadInit
  set bt := fun i ↦ a2gdBacktrack 2 1 4 anisoQuad anisoQuadGrad (s i)
  have hinv := fun k ↦ a2gdInnerRun_invariants (L := 4) (r := 2) (ε := 1) (R := 4) (L₀ := 1)
    (μ₀ := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
    hconv hsm anisoQuadInit anisoQuadInit k
  have hμ_eq : ∀ k, (bt k).2 = 1 := fun k ↦
    le_antisymm ((hinv k).2.2.2.2.2.2.2.2.1.trans (hinv k).2.2.2.1) (hinv k).2.2.2.2.2.2.2.1
  have hE0 : hnagLyapunov anisoQuad 0 (bt 0).2 anisoQuadInit anisoQuadInit = 13 / 2 := by
    rw [hμ_eq 0, hnagLyapunov_apply, sub_zero, plane_norm_sq']
    have : anisoQuad anisoQuadInit - anisoQuad 0 = 4 := by
      rw [← objGap_apply]; exact hgap
    simp only [anisoQuadInit_def, anisoQuad_apply, PiLp.zero_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at this ⊢; norm_num
  have hEk : ∀ k, hnagLyapunov anisoQuad 0 (bt k).2 (s k).x (s k).y ≤ 13 / 2 := fun k ↦
    a2gdInnerRun_energy_le hmin (fun i ↦ (hinv i).2.2.2.2.2.1)
      (fun i ↦ by rw [hμ_eq i]; exact zero_lt_one) (fun i ↦ by rw [hμ_eq, hμ_eq])
      (fun i ↦ (hinv i).2.2.2.2.1) (fun i ↦ hsm.hasFDerivAt _)
      (fun i ↦ by
        rw [hμ_eq i, a2gdRadiusSq_apply]
        have hb := half_mul_norm_sub_sq_le_bregmanDivergence hsc (hsm.hasFDerivAt (s (i + 1)).x) 0
        rw [norm_sub_rev] at hb; linarith) hE0.le k
  have hR_bd : ∀ k, ‖(s k).x - 0‖ ≤ 4 := fun k ↦ by
    have hE := hEk k; rw [hnagLyapunov_apply, hμ_eq k] at hE
    have h0 : anisoQuad 0 = 0 := by simp [anisoQuad_apply]
    have hge : (1 / 2) * ‖(s k).x - 0‖ ^ 2 ≤ anisoQuad (s k).x := by
      rw [sub_zero, anisoQuad_apply, plane_norm_sq']; nlinarith [sq_nonneg ((s k).x 1)]
    nlinarith [norm_nonneg ((s k).x - 0), sq_nonneg ‖(s k).y - 0‖]
  have hlin := (a2gd_strongly_convex_linear_rate (L := 4) (μ := 1) (r := 2) (R := 4)
    (by norm_num) (by norm_num) (by norm_num) hsc hsm hmin (x := fun i ↦ (s i).x)
    (y := fun i ↦ (s i).y) (L_seq := fun i ↦ (bt i).1) (μ_seq := fun i ↦ (bt i).2)
    (fun _ ↦ a2gdInnerStep_x ..) (fun _ ↦ a2gdInnerStep_y ..)
    (fun i ↦ by rw [hμ_eq i]; norm_num) (fun _ ↦ by rw [hμ_eq, hμ_eq])
    (fun i ↦ (hinv i).2.2.2.2.2.1) (fun i ↦ (hinv i).2.2.2.2.2.2.1.trans (by norm_num))
    (fun i ↦ hR_bd (i + 1)) (fun k ↦ by
      have hpos : ∀ i, a2gdRadiusSqPos 1 (bt i).2 4 = a2gdRadiusSq 1 (bt i).2 4 := fun i ↦ by
        rw [hμ_eq i, a2gdRadiusSqPos_apply, a2gdRadiusSq_apply]; norm_num
      simp_rw [hpos]; rw [← a2gdInnerRun_cumPert_eq]; exact (hinv k).2.2.2.2.1)).1
  have hrate : (1 + Real.sqrt ((1 : ℝ) / (2 * 2 * 4)))⁻¹ = 4 / 5 := by
    rw [show (1 : ℝ) / (2 * 2 * 4) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  refine ⟨hsc, hsm, hmin, fun k ↦ ⟨(hinv k).2.2.2.2.2.2.2.1, (hinv k).2.2.2.2.1,
    (hinv k).2.2.2.2.2.1, (hinv k).2.2.2.2.2.2.1.trans (by norm_num), ?_⟩⟩
  simpa only [s, a2gdInnerRun_zero, hrate, hE0] using hlin k

/-- Joint non-vacuity witness for `a2gd_strongly_convex_multistage_complexity` on 2D `anisoQuad`
with `ε₀ = 2 > μ = 1` (`sStar = 1`, `M = 17`), concluding `E(K) / E₀ ≤ tol` and
`K ≤ 5 * log (17 / tol) + 1` for every `tol ∈ (0, 1)`. -/
theorem anisoQuad_a2gd_multistage_witness {tol : ℝ} (htol : 0 < tol) (htol1 : tol < 1) :
    let s := a2gdInnerRun 2 1 4 1 1 anisoQuad anisoQuadGrad anisoQuadInit anisoQuadInit
    let bt := fun i ↦ a2gdBacktrack 2 1 4 anisoQuad anisoQuadGrad (s i)
    ∃ K : ℕ, (K : ℝ) ≤ 5 * Real.log (17 / tol) + 1 ∧
      hnagLyapunov anisoQuad 0 (bt K).2 (s K).x (s K).y /
        hnagLyapunov anisoQuad 0 (bt 0).2 (s 0).x (s 0).y ≤ tol := by
  intro s bt
  obtain ⟨hsc, hsm, hmin, hwit⟩ := anisoQuad_a2gd_witness
  have hconv : ConvexOn ℝ univ anisoQuad := hsc.convexOn fun _ ↦ by positivity
  have hinv := fun k ↦ a2gdInnerRun_invariants (L := 4) (r := 2) (ε := 1) (R := 4) (L₀ := 1)
    (μ₀ := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
    hconv hsm anisoQuadInit anisoQuadInit k
  have hμ_eq : ∀ k, (bt k).2 = 1 := fun k ↦
    le_antisymm ((hinv k).2.2.2.2.2.2.2.2.1.trans (hinv k).2.2.2.1) (hinv k).2.2.2.2.2.2.2.1
  have hE0 : hnagLyapunov anisoQuad 0 (bt 0).2 (s 0).x (s 0).y = 13 / 2 := by
    rw [show (s 0).x = anisoQuadInit from rfl, show (s 0).y = anisoQuadInit from rfl, hμ_eq 0,
      hnagLyapunov_apply, sub_zero, plane_norm_sq']
    have hgap : anisoQuad anisoQuadInit - anisoQuad 0 = 4 := by
      rw [← objGap_apply]; exact anisoQuad_adGdRun_witness.2.2.2.1
    simp only [anisoQuadInit_def, anisoQuad_apply, PiLp.zero_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hgap ⊢; norm_num
  have hR_bd : ∀ k, ‖(s k).x - 0‖ ≤ 4 := fun k ↦ by
    have hE : hnagLyapunov anisoQuad 0 (bt k).2 (s k).x (s k).y ≤ 13 / 2 := by
      have hpow : ((4 / 5 : ℝ) ^ k) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith [(hwit k).2.2.2.2, mul_le_mul_of_nonneg_right hpow (by norm_num : (0 : ℝ) ≤ 13 / 2)]
    rw [hnagLyapunov_apply, hμ_eq k] at hE
    have h0 : anisoQuad 0 = 0 := by simp [anisoQuad_apply]
    have hge : (1 / 2) * ‖(s k).x - 0‖ ^ 2 ≤ anisoQuad (s k).x := by
      rw [sub_zero, anisoQuad_apply, plane_norm_sq']; nlinarith [sq_nonneg ((s k).x 1)]
    nlinarith [norm_nonneg ((s k).x - 0), sq_nonneg ‖(s k).y - 0‖]
  have hm₀ : (1 + Real.sqrt ((2 : ℝ) * 4 / 2)) * Real.log 4 ≤ ((10 : ℕ) : ℝ) := by
    have hsq : Real.sqrt ((2 : ℝ) * 4 / 2) = 2 := by
      rw [show (2 : ℝ) * 4 / 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hlog4 : Real.log 4 ≤ 3 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
    rw [hsq]; norm_num; linarith
  have hstage_eq : ∀ n : ℕ, (1 / 2 : ℝ) < stageEps 2 n → stageEps 2 n ≤ 1 → stageEps 2 n = 1 := by
    intro n hgt hle
    cases n with
    | zero => rw [stageEps_zero] at hle; linarith
    | succ n' =>
      cases n' with
      | zero => rw [stageEps_succ, stageEps_zero]; norm_num
      | succ n'' =>
        have hle2 : stageEps 2 (n'' + 2) ≤ 1 / 2 := by
          rw [stageEps_def, inv_pow, pow_add]
          have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n'' := one_le_pow₀ (by norm_num)
          have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ n'' * 2 ^ 2 := by nlinarith
          have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 4) h4
          linarith
        linarith
  obtain ⟨sStar, K, hgt, hle, _, hK, hE⟩ := a2gd_strongly_convex_multistage_complexity
    (L := 4) (μ := 1) (ε₀ := 2) (r := 2) (R := 4) (m₀ := 10) (tol := tol)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) htol htol1 hsc hsm hmin hm₀
    (x := fun i ↦ (s i).x) (y := fun i ↦ (s i).y) (L_seq := fun i ↦ (bt i).1)
    (μ_seq := fun i ↦ (bt i).2) (k_stage := fun _ ↦ 0) rfl (by rw [hE0]; norm_num)
    (fun _ _ ↦ le_rfl) (fun _ _ ↦ by simp)
    (fun j hj ↦ by
      left
      have hj0 : j = 0 := by
        cases j with
        | zero => rfl
        | succ j' =>
          have hle1 : stageEps 2 (j' + 1) ≤ 1 := by
            rw [stageEps_def, inv_pow, pow_succ]
            have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j' := one_le_pow₀ (by norm_num)
            have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ j' * 2 := by linarith
            have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 2) h2
            linarith
          linarith
      subst hj0; rw [div_self (by rw [hE0]; norm_num), stageEps_succ, stageEps_zero]; norm_num)
    (fun idx hgt' hle' K' ↦ by
      rw [hstage_eq idx hgt' hle', a2gdInnerStageCond_iff]
      simp only [zero_add]
      refine ⟨fun i _ ↦ ⟨a2gdInnerStep_x 2 1 4 anisoQuad anisoQuadGrad (s i),
        a2gdInnerStep_y 2 1 4 anisoQuad anisoQuadGrad (s i),
        by rw [hμ_eq, hμ_eq], (hinv i).2.2.2.2.2.1,
        (hinv i).2.2.2.2.2.2.1.trans (by norm_num), hR_bd (i + 1)⟩,
        fun i _ ↦ by rw [hμ_eq i], ?_⟩
      rw [← a2gdInnerRun_cumPert_eq]; exact (hinv K').2.2.2.2.1)
  have hM : max (1 : ℝ) (max (((4 : ℝ) ^ 2 + 1) * 1)
      ((2 * 4 ^ 2 / (13 / 2) + 1 / 2) * 1)) = 17 := by norm_num
  have hsq16 : Real.sqrt (2 * 2 * 4 / (1 : ℝ)) = 4 := by
    rw [show (2 : ℝ) * 2 * 4 / 1 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp only [zero_add, hE0] at hK hE
  rw [hM, hsq16] at hK
  exact ⟨K, by linarith, by simpa only [hE0] using hE⟩

/-- Purely convex (`μ = 0`, `L = 1`) 2D semidefinite quadratic `f(x) = (1 / 2) * (x 0)^2`. -/
noncomputable def semiQuad (x : EuclideanSpace ℝ (Fin 2)) : ℝ := (1 / 2) * (x 0) ^ 2
theorem semiQuad_def : semiQuad = fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2) * (x 0) ^ 2 := by rfl
@[simp, grind =] theorem semiQuad_apply (x : EuclideanSpace ℝ (Fin 2)) :
    semiQuad x = (1 / 2) * (x 0) ^ 2 := by rfl

/-- Gradient `g(x) = (x 0, 0)` of `semiQuad` on `EuclideanSpace ℝ (Fin 2)`. -/
def semiQuadGrad (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 0, 0]
theorem semiQuadGrad_def :
    semiQuadGrad = fun x : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![x 0, 0] := by rfl
@[simp, grind =] theorem semiQuadGrad_apply (x : EuclideanSpace ℝ (Fin 2)) :
    semiQuadGrad x = WithLp.toLp 2 ![x 0, 0] := by rfl

/-- Non-degenerate purely convex (`μ = 0`, `L = 1`) 2D benchmark instantiating `a2gdInnerRun`
and `a2gd_single_inner_iter_conv` directly on `EuclideanSpace ℝ (Fin 2)`. -/
theorem semiQuad_a2gd_witness :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    let s := a2gdInnerRun 2 (1 / 2) 3 (1 / 2) 1 semiQuad semiQuadGrad x₀ x₀
    let bt := fun i ↦ a2gdBacktrack 2 (1 / 2) 3 semiQuad semiQuadGrad (s i)
    ConvexOn ℝ univ semiQuad ∧ (∀ c : ℝ, 0 < c → ¬ StrongConvexOn univ c semiQuad) ∧
      TauCeti.HasLipschitzGrad (1 : ℝ) semiQuad semiQuadGrad ∧ IsMinOn semiQuad univ 0 ∧
      (∀ k : ℕ, 1 / 2 ≤ (bt k).2 ∧ (s k).cumPert ≤ 0 ∧ 0 < (bt k).1 ∧ (bt k).1 ≤ 2 ∧
        hnagLyapunov semiQuad 0 (1 / 2) (s k).x (s k).y ≤ (2 / 3 : ℝ) ^ k * 4 + 9 / 4) := by
  have hconv : ConvexOn ℝ univ semiQuad := ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    simp only [semiQuad_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith [sq_nonneg (x 0 - y 0), mul_nonneg ha hb]⟩
  have hnotsc : ∀ c : ℝ, 0 < c → ¬ StrongConvexOn univ c semiQuad := fun c hc hsc ↦ by
    have h := hsc.2 (mem_univ (0 : EuclideanSpace ℝ (Fin 2)))
      (mem_univ (WithLp.toLp 2 ![(0 : ℝ), 2])) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [semiQuad_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
      Matrix.cons_val_zero, mul_zero, add_zero, zero_pow (by norm_num : 2 ≠ 0)] at h
    have hn : ‖(0 : EuclideanSpace ℝ (Fin 2)) - WithLp.toLp 2 ![(0 : ℝ), 2]‖ ^ 2 = 4 := by
      rw [plane_norm_sq']; simp; norm_num
    rw [hn] at h; linarith
  have hsm : TauCeti.HasLipschitzGrad (1 : ℝ) semiQuad semiQuadGrad :=
    ⟨zero_le_one, fun x ↦ by
      let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
      refine (((hasFDerivAt_half_norm_sq (p0 x)).comp x p0.hasFDerivAt).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z ↦ ?_)).congr_fderiv ?_
      · dsimp only [Function.comp_apply, p0, EuclideanSpace.proj]
        rw [PiLp.proj_apply, semiQuad_apply, Real.norm_eq_abs, sq_abs]
      · ext v
        simp only [EuclideanSpace.proj, Fin.isValue, PiLp.proj_apply,
          ContinuousLinearMap.comp_apply, coe_innerSL_apply, PiLp.inner_apply, RCLike.inner_apply,
          conj_trivial, Fin.sum_univ_two, semiQuadGrad_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, p0]; ring,
     fun x y ↦ (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (by
      rw [plane_norm_sq', one_mul, plane_norm_sq']
      simp only [semiQuadGrad_apply, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, sub_self]; nlinarith [sq_nonneg (x 1 - y 1)])⟩
  have hmin : IsMinOn semiQuad univ 0 := fun x _ ↦ by
    change semiQuad 0 ≤ semiQuad x; rw [semiQuad_apply, semiQuad_apply]
    simp only [PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    positivity
  set x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
  set s := a2gdInnerRun 2 (1 / 2) 3 (1 / 2) 1 semiQuad semiQuadGrad x₀ x₀
  set bt := fun i ↦ a2gdBacktrack 2 (1 / 2) 3 semiQuad semiQuadGrad (s i)
  have hinv := fun k ↦ a2gdInnerRun_invariants (L := 1) (r := 2) (ε := 1 / 2) (R := 3)
    (L₀ := 1 / 2) (μ₀ := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hconv hsm x₀ x₀ k
  have hflat : ∀ k : ℕ, (s k).x 1 = 0 ∧ (s k).y 1 = 0 := by
    intro k; induction k with
    | zero => simp [s, x₀]
    | succ k ih =>
      have hx1 : (s (k + 1)).x 1 = 0 := by
        change (a2gdInnerStep 2 (1 / 2) 3 semiQuad semiQuadGrad (s k)).x 1 = 0
        rw [a2gdInnerStep_x, hnagStepX_apply]
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          semiQuadGrad_apply, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          ih.1, ih.2, mul_zero, add_zero, sub_zero]
      exact ⟨hx1, by
        change (a2gdInnerStep 2 (1 / 2) 3 semiQuad semiQuadGrad (s k)).y 1 = 0
        rw [a2gdInnerStep_y, hnagStepY_apply]
        have hx1' : (a2gdInnerStep 2 (1 / 2) 3 semiQuad semiQuadGrad (s k)).x 1 = 0 := hx1
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          semiQuadGrad_apply, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          hx1', ih.2, mul_zero, add_zero, sub_zero]⟩
  have hE0_le : hnagLyapunov semiQuad 0 (bt 0).2 x₀ x₀ ≤ 4 :=
    (hnagLyapunov_mono_mu semiQuad 0 (hinv 0).2.2.2.2.2.2.2.2.1 x₀ x₀).trans_eq (by
      rw [hnagLyapunov_apply, sub_zero, plane_norm_sq']; simp [semiQuad_apply, x₀]; norm_num)
  have hEk : ∀ k, hnagLyapunov semiQuad 0 (bt k).2 (s k).x (s k).y ≤ 4 := fun k ↦
    a2gdInnerRun_energy_le hmin (fun i ↦ (hinv i).2.2.2.2.2.1)
      (fun i ↦ by linarith [(hinv i).2.2.2.2.2.2.2.1])
      (fun i ↦ (hinv (i + 1)).2.2.2.2.2.2.2.2.1.trans (hinv i).2.2.2.2.2.2.2.2.2)
      (fun i ↦ (hinv i).2.2.2.2.1) (fun i ↦ hsm.hasFDerivAt _)
      (fun i ↦ by
        have hμ_pos : 0 < (bt i).2 := by linarith [(hinv i).2.2.2.2.2.2.2.1]
        have hμ_le1 : (bt i).2 ≤ 1 := (hinv i).2.2.2.2.2.2.2.2.1.trans (hinv i).2.2.2.1
        have hbreg : bregmanDivergence semiQuad 0 (s (i + 1)).x =
            (1 / 2) * ‖(s (i + 1)).x - 0‖ ^ 2 := by
          rw [bregmanDivergence_eq_inner (hsm.hasFDerivAt _) 0, sub_zero, plane_norm_sq',
            (hflat (i + 1)).1, semiQuad_apply, semiQuad_apply]
          simp only [PiLp.zero_apply, zero_sub, inner_neg_right, PiLp.inner_apply,
            RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, semiQuadGrad_apply, Fin.isValue,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, (hflat (i + 1)).1]
          ring
        change ‖(s (i + 1)).x - 0‖ ^ 2 - 2 / (bt i).2 * bregmanDivergence semiQuad 0 (s (i + 1)).x ≤
          a2gdRadiusSq (1 / 2) (bt i).2 3
        rw [hbreg, a2gdRadiusSq_apply]
        have hneg : (1 - 1 / (bt i).2) * ‖(s (i + 1)).x - 0‖ ^ 2 ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith [(one_le_div hμ_pos).mpr hμ_le1])
            (sq_nonneg _)
        have hpos : 0 ≤ (1 - (1 / 2) / (bt i).2) * 3 ^ 2 := by
          have := (div_le_one hμ_pos).mpr (hinv i).2.2.2.2.2.2.2.1; nlinarith
        have heq : ‖(s (i + 1)).x - 0‖ ^ 2 - 2 / (bt i).2 * ((1 / 2) * ‖(s (i + 1)).x - 0‖ ^ 2) =
            (1 - 1 / (bt i).2) * ‖(s (i + 1)).x - 0‖ ^ 2 := by field_simp [hμ_pos.ne']
        linarith) hE0_le k
  have hR_bd : ∀ k, ‖(s k).x - 0‖ ≤ 3 := fun k ↦ by
    have hE := hEk k; rw [hnagLyapunov_apply] at hE
    have h0 : semiQuad 0 = 0 := by simp [semiQuad_apply]
    have hy_nn : 0 ≤ (bt k).2 / 2 * ‖(s k).y - 0‖ ^ 2 := by
      have := (hinv k).2.2.2.2.2.2.2.1; positivity
    have hx_sq : ‖(s k).x - 0‖ ^ 2 ≤ 8 := by
      rw [sub_zero, plane_norm_sq', (hflat k).1]; rw [semiQuad_apply] at hE; nlinarith
    nlinarith [norm_nonneg ((s k).x - 0)]
  refine ⟨hconv, hnotsc, hsm, hmin, fun k ↦ ⟨(hinv k).2.2.2.2.2.2.2.1, (hinv k).2.2.2.2.1,
    (hinv k).2.2.2.2.2.1, (hinv k).2.2.2.2.2.2.1.trans (by norm_num), ?_⟩⟩
  have hconv_k := a2gd_single_inner_iter_conv (L := 1) (r := 2) (ε := 1 / 2) (R := 3)
    (by norm_num) hconv hsm hmin (x := fun i ↦ (s i).x) (y := fun i ↦ (s i).y)
    (L_seq := fun i ↦ (bt i).1) (μ_seq := fun i ↦ (bt i).2) (k := k)
    (fun _ _ ↦ a2gdInnerStep_x ..) (fun _ _ ↦ a2gdInnerStep_y ..)
    (fun i _ ↦ (hinv i).2.2.2.2.2.2.2.1)
    (fun i _ ↦ (hinv (i + 1)).2.2.2.2.2.2.2.2.1.trans (hinv i).2.2.2.2.2.2.2.2.2)
    (fun i _ ↦ (hinv i).2.2.2.2.2.1) (fun i _ ↦ (hinv i).2.2.2.2.2.2.1.trans (by norm_num))
    (fun i _ ↦ hR_bd (i + 1)) (by rw [← a2gdInnerRun_cumPert_eq]; exact (hinv k).2.2.2.2.1)
  have hrate : (1 + Real.sqrt ((1 / 2 : ℝ) / (2 * 1)))⁻¹ = 2 / 3 := by
    rw [show (1 / 2 : ℝ) / (2 * 1) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have hbd_k := hconv_k.1.trans hconv_k.2
  rw [hrate] at hbd_k; simp only [s, a2gdInnerRun_zero] at hbd_k
  change hnagLyapunov semiQuad 0 (1 / 2) (s k).x (s k).y ≤ (2 / 3 : ℝ) ^ k * 4 + 9 / 4
  linarith [mul_le_mul_of_nonneg_left hE0_le (by positivity : (0 : ℝ) ≤ (2 / 3) ^ k)]

end Benchmarks2D

end Papers.arxiv_2601_19013
