module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zeyi Xu and Long Chen, "Adaptive Accelerated Gradient Descent Methods for Convex Optimization",
arXiv:2601.19013v2 (2026-02-08), https://arxiv.org/abs/2601.19013. Original paper copyright (c) 2026
Zeyi Xu and Long Chen, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
public import PaperLib.Optimization.FirstOrder.Smoothness

import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Perturbed Lyapunov Analysis and Adaptive Gradient Descent

This module formalizes the inner-product Bregman background inequalities of Section 1, the gradient
descent Lyapunov analysis, adaptive Cavalcanti backtracking, Gautschi cumulative perturbation
stability, secant Bregman curvature estimation, and global linear convergence of the line-search
reduced adaptive gradient descent method (`Ad-GD`) from Section 2 and Appendix A of Zeyi Xu and
Long Chen, *Adaptive Accelerated Gradient Descent Methods for Convex Optimization*
(`arXiv:2601.19013v2`), together with the quadratic-majorant equivalence for Nesterov's stopping
criterion and a concrete two-dimensional anisotropic quadratic benchmark.

## Main declarations

- **Section 1 inner-product Bregman inequalities**:
  `bregmanDivergence_eq_inner`,
  `half_mul_norm_sub_sq_le_bregmanDivergence`,
  `bregmanDivergence_le_div_two_mul_norm_grad_sub_sq`,
  `bregmanDivergence_cocoercive_sandwich`,
  `two_mul_sub_le_norm_grad_sq_of_isMin`.
- **Section 2 gradient descent Lyapunov identity, pointwise contraction, and backtracking**:
  `gradDescentStep`, `objGap`,
  `objGap_gradDescentStep_sub`,
  `one_add_mul_objGap_gradDescentStep_le`,
  `gdPerturbOne`, `gdPerturbTwo`,
  `objGap_gradDescentStep_le_inv_mul_add_perturb`,
  `objGap_gradDescentStep_le_of_lineSearch`,
  `bregmanLineSearchRatio`, `adaptiveBacktrackStep`,
  `div_two_mul_norm_grad_sub_sq_le_bregmanDivergence_of_le`,
  `lt_adaptiveBacktrackStep_of_ratio_lt_one`,
  `adaptiveBacktrackStep_gt_and_le_of_ratio_lt_one`,
  `adaptiveBacktrackIter`, `adaptiveBacktrackSteps`,
  `adaptiveBacktrackL`,
  `adaptiveBacktrackSteps_le_ceil_abs_log`,
  `adaptiveBacktrackL_pos`, `adaptiveBacktrackL_le_max`,
  `gdPerturbOne_adaptiveBacktrackL_nonpos`.
- **Gautschi cumulative perturbation stability**:
  `cumPerturb`, `cumPerturb_zero`, `cumPerturb_succ`,
  `le_prod_mul_add_cumPerturb`, `le_prod_mul_add_cumPerturb_of_pos`,
  `le_prod_mul_of_cumPerturb_nonpos`,
  `cumPerturb_le_of_le_of_nonpos`.
- **Adaptive gradient descent (`Ad-GD`), secant curvature, and linear convergence**:
  `secantCurvature`, `bregmanDivergence_pos_of_strongConvexOn`,
  `secantCurvature_mem_Icc`, `min_secantCurvature_ge_and_le`,
  `agd_linear_convergence`, `agd_linear_convergence_adaptive_mu`,
  `AdGdIterate`, `adGdUsedL`, `adGdStep`,
  `adGdRun`, `adGdRun_linear_convergence`,
  `bregmanDivergence_add_symm_inner`,
  `anisoQuad`, `anisoQuadGrad`, `anisoQuadInit`,
  `anisoQuad_adGdRun_witness`.
- **Appendix A Nesterov stopping criterion equivalence**:
  `nesterovMajorant`, `isMinOn_nesterovMajorant_iff`,
  `gdNesterovPerturbOne`, `sub_sub_half_norm_grad_sq_eq`,
  `gdNesterovPerturbOne_eq_sub_nesterovMajorant`,
  `gdNesterovPerturbOne_nonpos_iff`.

## Source correspondence

- `section_introduction.tex`:
  - Eq. (3): `gradDescentStep`, `gradDescentStep_def`,
    `gradDescentStep_apply`.
  - Lines 98–121 (Eq. (5), Eq. (6)):
    `bregmanDivergence_eq_inner`,
    `half_mul_norm_sub_sq_le_bregmanDivergence`,
    `bregmanDivergence_le_div_two_mul_norm_grad_sub_sq`,
    `bregmanDivergence_cocoercive_sandwich`,
    `two_mul_sub_le_norm_grad_sq_of_isMin`.
- `section_GD.tex`:
  - Eq. (12) and lines 19–25: `objGap`,
    `objGap_nonneg_of_isMin`, `objGap_gradDescentStep_sub`.
  - Eq. (13): `one_add_mul_objGap_gradDescentStep_le`,
    `objGap_gradDescentStep_le_inv_mul_add_perturb`.
  - Eq. (14) and lines 46–53:
    `objGap_gradDescentStep_le_of_lineSearch`,
    `bregmanLineSearchRatio`, `adaptiveBacktrackStep`,
    `div_two_mul_norm_grad_sub_sq_le_bregmanDivergence_of_le`,
    `lt_adaptiveBacktrackStep_of_ratio_lt_one`,
    `adaptiveBacktrackStep_gt_and_le_of_ratio_lt_one`,
    `adaptiveBacktrackL`, `adaptiveBacktrackSteps_le_ceil_abs_log`,
    `adaptiveBacktrackL_pos`, `adaptiveBacktrackL_le_max`,
    `gdPerturbOne_adaptiveBacktrackL_nonpos`.
  - Lemma 2.1: `cumPerturb`, `cumPerturb_zero`,
    `cumPerturb_succ`, `le_prod_mul_add_cumPerturb`,
    `le_prod_mul_add_cumPerturb_of_pos`,
    `le_prod_mul_of_cumPerturb_nonpos`,
    `cumPerturb_le_of_le_of_nonpos`.
  - Lines 95–108 and Theorem 2.2:
    `gdPerturbOne`, `gdPerturbTwo`,
    `agd_linear_convergence`, `agd_linear_convergence_adaptive_mu`,
    `adGdRun_linear_convergence`, `anisoQuad_adGdRun_witness`.
  - Remark 2.1 (lines 188–201): `bregmanDivergence_add_symm_inner`.
- `appendix_adGD.tex`:
  - Algorithm 2: `secantCurvature`,
    `secantCurvature_mem_Icc`, `min_secantCurvature_ge_and_le`,
    `AdGdIterate`, `adGdUsedL`, `adGdStep`,
    `adGdRun`.
  - Proposition 4.1 (Eq. (22), lines 31–60): `nesterovMajorant`,
    `isMinOn_nesterovMajorant_iff`, `gdNesterovPerturbOne`,
    `sub_sub_half_norm_grad_sq_eq`,
    `gdNesterovPerturbOne_eq_sub_nesterovMajorant`,
    `gdNesterovPerturbOne_nonpos_iff`.

## Formalization Notes

None.
-/

public section

open Set
open scoped InnerProductSpace

namespace Papers.arxiv_2601_19013

/-! ### Objective gap, gradient step, and second perturbation component -/

section ObjectiveGap

variable {E : Type*}

/-- Objective suboptimality gap `E(x) = f x - f xStar` relative to `xStar`. -/
def objGap (f : E → ℝ) (xStar x : E) : ℝ := f x - f xStar

/-- Function-level unfolding of `objGap`. -/
theorem objGap_def (f : E → ℝ) (xStar : E) : objGap f xStar = fun x ↦ f x - f xStar := by rfl

@[simp, grind =]
theorem objGap_apply (f : E → ℝ) (xStar x : E) : objGap f xStar x = f x - f xStar := by rfl

/-- Nonnegativity of `objGap f xStar x` when `xStar` is a global minimizer of `f`. -/
theorem objGap_nonneg_of_isMin {f : E → ℝ} {xStar : E} (hmin : IsMinOn f univ xStar) (x : E) :
    0 ≤ objGap f xStar x :=
  sub_nonneg.2 (hmin (mem_univ x))

end ObjectiveGap

section GradDescentStep

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- One gradient descent update `x - α • g x` with step size `α` along gradient field `g`. -/
def gradDescentStep (α : ℝ) (g : E → E) (x : E) : E := x - α • g x

/-- Function-level unfolding of `gradDescentStep`. -/
theorem gradDescentStep_def (α : ℝ) (g : E → E) :
    gradDescentStep α g = fun x ↦ x - α • g x := by rfl

@[simp, grind =]
theorem gradDescentStep_apply (α : ℝ) (g : E → E) (x : E) :
    gradDescentStep α g x = x - α • g x := by rfl

end GradDescentStep

section GdPerturbTwo

variable {E : Type*} [NormedAddCommGroup E]

/-- Second perturbation component `b_k^(2) = -(1 / (2 * L_k)) * ‖g x‖ ^ 2`, which is nonpositive
whenever `0 ≤ L_k`. -/
noncomputable def gdPerturbTwo (L_k : ℝ) (g : E → E) (x : E) : ℝ := -(1 / (2 * L_k)) * ‖g x‖ ^ 2

/-- Function-level unfolding of `gdPerturbTwo`. -/
theorem gdPerturbTwo_def (L_k : ℝ) (g : E → E) :
    gdPerturbTwo L_k g = fun x ↦ -(1 / (2 * L_k)) * ‖g x‖ ^ 2 := by rfl

@[simp, grind =]
theorem gdPerturbTwo_apply (L_k : ℝ) (g : E → E) (x : E) :
    gdPerturbTwo L_k g x = -(1 / (2 * L_k)) * ‖g x‖ ^ 2 := by rfl

/-- Nonpositivity of `gdPerturbTwo L_k g x` for `0 ≤ L_k`. -/
theorem gdPerturbTwo_nonpos {L_k : ℝ} (hLk : 0 ≤ L_k) (g : E → E) (x : E) :
    gdPerturbTwo L_k g x ≤ 0 := by
  rw [gdPerturbTwo_apply]
  have hnn : 0 ≤ 1 / (2 * L_k) * ‖g x‖ ^ 2 := by positivity
  linarith

end GdPerturbTwo

/-! ### Gautschi cumulative perturbation stability -/

section CumPerturb

/-- Accumulated weighted perturbation `p_k = ∑_{i=0}^k (∏_{j=i}^k δ_j) * b_i`. -/
def cumPerturb (δ b : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), (∏ j ∈ Finset.Icc i k, δ j) * b i

/-- Definitional unfolding of `cumPerturb`. -/
theorem cumPerturb_def (δ b : ℕ → ℝ) (k : ℕ) :
    cumPerturb δ b k = ∑ i ∈ Finset.range (k + 1), (∏ j ∈ Finset.Icc i k, δ j) * b i := by rfl

/-- Base evaluation `cumPerturb δ b 0 = δ 0 * b 0`. -/
@[simp, grind =]
theorem cumPerturb_zero (δ b : ℕ → ℝ) : cumPerturb δ b 0 = δ 0 * b 0 := by
  simp [cumPerturb]

/-- One-step recurrence `cumPerturb δ b (k + 1) = δ (k + 1) * (cumPerturb δ b k + b (k + 1))`. -/
@[simp, grind =]
theorem cumPerturb_succ (δ b : ℕ → ℝ) (k : ℕ) :
    cumPerturb δ b (k + 1) = δ (k + 1) * (cumPerturb δ b k + b (k + 1)) := by
  rw [cumPerturb_def, Finset.sum_range_succ, Finset.Icc_self, Finset.prod_singleton]
  have hsum : ∑ i ∈ Finset.range (k + 1), (∏ j ∈ Finset.Icc i (k + 1), δ j) * b i =
      δ (k + 1) * cumPerturb δ b k := by
    rw [cumPerturb_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i ≤ k + 1 := Nat.le_succ_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
    rw [Finset.prod_Icc_succ_top hik]
    ring
  rw [hsum]
  ring

/-- Discrete perturbed contraction inequality: if `0 ≤ δ i` and `E (i + 1) ≤ δ i * (E i + b i)`
for all `i ≤ k`, then `E (k + 1) ≤ (∏_{i=0}^k δ i) * E 0 + cumPerturb δ b k`. -/
theorem le_prod_mul_add_cumPerturb {E_seq δ b : ℕ → ℝ} {k : ℕ}
    (hδ : ∀ i ≤ k, 0 ≤ δ i) (hstep : ∀ i ≤ k, E_seq (i + 1) ≤ δ i * (E_seq i + b i)) :
    E_seq (k + 1) ≤ (∏ i ∈ Finset.range (k + 1), δ i) * E_seq 0 + cumPerturb δ b k := by
  induction k with
  | zero =>
    simpa only [zero_add, Finset.range_one, Finset.prod_singleton, cumPerturb_zero, mul_add]
      using hstep 0 le_rfl
  | succ k ih =>
    have hprev := ih (fun i hi ↦ hδ i (Nat.le_succ_of_le hi))
      (fun i hi ↦ hstep i (Nat.le_succ_of_le hi))
    have hmul := mul_le_mul_of_nonneg_left
      (add_le_add_right hprev (b (k + 1))) (hδ (k + 1) le_rfl)
    rw [Finset.prod_range_succ, cumPerturb_succ]
    linarith [hstep (k + 1) le_rfl]

/-- Specialization of `le_prod_mul_add_cumPerturb` to globally positive contraction factors. -/
theorem le_prod_mul_add_cumPerturb_of_pos {E_seq δ b : ℕ → ℝ}
    (hδ : ∀ i : ℕ, 0 < δ i) (hstep : ∀ i : ℕ, E_seq (i + 1) ≤ δ i * (E_seq i + b i)) (k : ℕ) :
    E_seq (k + 1) ≤ (∏ i ∈ Finset.range (k + 1), δ i) * E_seq 0 + cumPerturb δ b k :=
  le_prod_mul_add_cumPerturb (fun i _ ↦ (hδ i).le) (fun i _ ↦ hstep i)

/-- Nonpositive cumulative perturbation yields pure multiplicative decay
`E (k + 1) ≤ (∏_{i=0}^k δ i) * E 0`. -/
theorem le_prod_mul_of_cumPerturb_nonpos {E_seq δ b : ℕ → ℝ} {k : ℕ}
    (hδ : ∀ i ≤ k, 0 ≤ δ i) (hstep : ∀ i ≤ k, E_seq (i + 1) ≤ δ i * (E_seq i + b i))
    (hp : cumPerturb δ b k ≤ 0) :
    E_seq (k + 1) ≤ (∏ i ∈ Finset.range (k + 1), δ i) * E_seq 0 := by
  linarith [le_prod_mul_add_cumPerturb hδ hstep]

/-- Monotonicity of `cumPerturb` under conservative contraction factors: if `0 < δ' i ≤ δ i` and
`cumPerturb δ' b i ≤ 0` for every `i ≤ k`, then `cumPerturb δ b k ≤ cumPerturb δ' b k`. -/
theorem cumPerturb_le_of_le_of_nonpos {δ δ' b : ℕ → ℝ} {k : ℕ}
    (hδ : ∀ i ≤ k, 0 < δ' i ∧ δ' i ≤ δ i) (hp : ∀ i ≤ k, cumPerturb δ' b i ≤ 0) :
    cumPerturb δ b k ≤ cumPerturb δ' b k := by
  induction k with
  | zero =>
    obtain ⟨hpos0, hle0⟩ := hδ 0 le_rfl
    have hp0 : δ' 0 * b 0 ≤ 0 := by simpa only [cumPerturb_zero] using hp 0 le_rfl
    simpa only [cumPerturb_zero] using
      mul_le_mul_of_nonpos_right hle0 (nonpos_of_mul_nonpos_right hp0 hpos0)
  | succ k ih =>
    have hprev := ih (fun i hi ↦ hδ i (Nat.le_succ_of_le hi))
      (fun i hi ↦ hp i (Nat.le_succ_of_le hi))
    obtain ⟨hpos1, hle1⟩ := hδ (k + 1) le_rfl
    have hp1 : δ' (k + 1) * (cumPerturb δ' b k + b (k + 1)) ≤ 0 := by
      simpa only [cumPerturb_succ] using hp (k + 1) le_rfl
    have hsum := nonpos_of_mul_nonpos_right hp1 hpos1
    rw [cumPerturb_succ, cumPerturb_succ]
    exact (mul_le_mul_of_nonneg_left (by linarith) (hpos1.le.trans hle1)).trans
      (mul_le_mul_of_nonpos_right hle1 hsum)

end CumPerturb

/-! ### Adaptive backtracking ratio scaling -/

section AdaptiveBacktrackStep

/-- Adaptive Cavalcanti smoothness update `r * L_k / v` scaling `L_k` inversely by ratio `v`. -/
noncomputable def adaptiveBacktrackStep (r L_k v : ℝ) : ℝ := r * L_k / v

/-- Function-level unfolding of `adaptiveBacktrackStep`. -/
theorem adaptiveBacktrackStep_def (r L_k : ℝ) :
    adaptiveBacktrackStep r L_k = fun v ↦ r * L_k / v := by rfl

@[simp, grind =]
theorem adaptiveBacktrackStep_apply (r L_k v : ℝ) :
    adaptiveBacktrackStep r L_k v = r * L_k / v := by rfl

end AdaptiveBacktrackStep

/-! ### Inner-product Bregman inequalities and gradient descent analysis -/

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- On a real inner product space, if `f` has gradient `g x` at `x`, then
`bregmanDivergence f y x = f y - f x - ⟪g x, y - x⟫_ℝ`. -/
theorem bregmanDivergence_eq_inner {f : E → ℝ} {g : E → E} {x : E}
    (hd : HasFDerivAt f (innerSL ℝ (g x)) x) (y : E) :
    bregmanDivergence f y x = f y - f x - ⟪g x, y - x⟫_ℝ := by
  simpa only [innerSL_apply_apply] using hd.bregmanDivergence_eq y

/-- Strong-convexity lower bound on the Bregman divergence: for any `μ : ℝ`, if `f` is
`μ`-strongly convex on `Set.univ` and has gradient `g x` at `x`, then
`μ / 2 * ‖y - x‖ ^ 2 ≤ bregmanDivergence f y x`. -/
theorem half_mul_norm_sub_sq_le_bregmanDivergence {μ : ℝ} {f : E → ℝ} {g : E → E} {x : E}
    (hf : StrongConvexOn univ μ f) (hd : HasFDerivAt f (innerSL ℝ (g x)) x) (y : E) :
    μ / 2 * ‖y - x‖ ^ 2 ≤ bregmanDivergence f y x := by
  rw [bregmanDivergence_eq_inner hd y]
  linarith [hf.add_inner_add_half_le_of_hasFDerivAt hd y]

/-- Strong-convexity upper bound on the Bregman divergence: if `0 < μ`, `f` is `μ`-strongly convex
on `Set.univ`, and `f` has gradients `g x` at `x` and `g y` at `y`, then
`bregmanDivergence f x y ≤ 1 / (2 * μ) * ‖g x - g y‖ ^ 2`. -/
theorem bregmanDivergence_le_div_two_mul_norm_grad_sub_sq {μ : ℝ} {f : E → ℝ} {g : E → E}
    {x y : E} (hμ : 0 < μ) (hf : StrongConvexOn univ μ f)
    (hdx : HasFDerivAt f (innerSL ℝ (g x)) x) (hdy : HasFDerivAt f (innerSL ℝ (g y)) y) :
    bregmanDivergence f x y ≤ 1 / (2 * μ) * ‖g x - g y‖ ^ 2 := by
  have hlow := hf.add_inner_add_half_le_of_hasFDerivAt hdx y
  rw [show y - x = -(x - y) by abel, inner_neg_right, norm_neg] at hlow
  have hsq_nonneg : 0 ≤ 1 / (2 * μ) * ‖(g x - g y) - μ • (x - y)‖ ^ 2 := by positivity
  have hexp : ‖(g x - g y) - μ • (x - y)‖ ^ 2 =
      ‖g x - g y‖ ^ 2 - 2 * μ * ⟪g x - g y, x - y⟫_ℝ + μ ^ 2 * ‖x - y‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hμ.le, mul_pow]
    ring
  have hident : 1 / (2 * μ) *
        (‖g x - g y‖ ^ 2 - 2 * μ * ⟪g x - g y, x - y⟫_ℝ + μ ^ 2 * ‖x - y‖ ^ 2) =
      1 / (2 * μ) * ‖g x - g y‖ ^ 2 - ⟪g x - g y, x - y⟫_ℝ + μ / 2 * ‖x - y‖ ^ 2 := by
    have hμ0 : μ ≠ 0 := hμ.ne'
    field_simp
  rw [hexp, hident, inner_sub_left] at hsq_nonneg
  rw [bregmanDivergence_eq_inner hdy x]
  linarith

/-- Two-sided gradient-norm sandwich for the Bregman divergence of a `μ`-strongly convex,
`L`-smooth function (`0 < L`, `0 < μ`):
`1 / (2 * L) * ‖g x - g y‖ ^ 2 ≤ bregmanDivergence f x y ≤ 1 / (2 * μ) * ‖g x - g y‖ ^ 2`. -/
theorem bregmanDivergence_cocoercive_sandwich {L μ : ℝ} {f : E → ℝ} {g : E → E}
    (hL : 0 < L) (hμ : 0 < μ) (hf : StrongConvexOn univ μ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (x y : E) :
    1 / (2 * L) * ‖g x - g y‖ ^ 2 ≤ bregmanDivergence f x y ∧
      bregmanDivergence f x y ≤ 1 / (2 * μ) * ‖g x - g y‖ ^ 2 := by
  refine ⟨?_, bregmanDivergence_le_div_two_mul_norm_grad_sub_sq hμ hf
    (hsmooth.hasFDerivAt x) (hsmooth.hasFDerivAt y)⟩
  have hconv : ConvexOn ℝ univ f := hf.convexOn fun _ ↦ by positivity
  have hlow := TauCeti.div_two_mul_norm_grad_sub_sq_le_bregman hL hconv hsmooth.hasFDerivAt
    hsmooth.apply_le_add_inner_add_div_norm_sq y x
  rwa [← bregmanDivergence_eq_inner (hsmooth.hasFDerivAt y) x] at hlow

private lemma grad_eq_zero_of_hasFDerivAt_of_isMinOn {f : E → ℝ} {g xStar : E}
    (hd : HasFDerivAt f (innerSL ℝ g) xStar) (hmin : IsMinOn f univ xStar) : g = 0 := by
  have hloc : IsLocalMin f xStar := Filter.Eventually.of_forall fun y ↦ hmin (mem_univ y)
  have h0 := DFunLike.congr_fun (hloc.hasFDerivAt_eq_zero hd) g
  simpa using h0

/-- Polyak–Łojasiewicz gradient lower bound: if `0 ≤ μ`, `f` is `μ`-strongly convex on `Set.univ`
with Fréchet gradient field `g`, and `xStar` is a global minimizer of `f`, then
`2 * μ * (f x - f xStar) ≤ ‖g x‖ ^ 2` for every `x : E`. -/
theorem two_mul_sub_le_norm_grad_sq_of_isMin {μ : ℝ} {f : E → ℝ} {g : E → E}
    (hμ : 0 ≤ μ) (hf : StrongConvexOn univ μ f)
    (hd : ∀ z : E, HasFDerivAt f (innerSL ℝ (g z)) z) {xStar : E}
    (hmin : IsMinOn f univ xStar) (x : E) :
    2 * μ * (f x - f xStar) ≤ ‖g x‖ ^ 2 := by
  rcases hμ.eq_or_lt with rfl | hμpos
  · simp
  · have hg0 : g xStar = 0 := grad_eq_zero_of_hasFDerivAt_of_isMinOn (hd xStar) hmin
    have hupp := bregmanDivergence_le_div_two_mul_norm_grad_sub_sq hμpos hf (hd x) (hd xStar)
    rw [bregmanDivergence_eq_inner (hd xStar) x, hg0, inner_zero_left, sub_zero, sub_zero] at hupp
    have hmul := mul_le_mul_of_nonneg_left hupp (by positivity : 0 ≤ 2 * μ)
    rwa [← mul_assoc, mul_one_div_cancel (by positivity : 2 * μ ≠ 0), one_mul] at hmul

/-- Symmetrized Bregman identity on a real inner product space:
`bregmanDivergence f x xNext + bregmanDivergence f xNext x = ⟪g xNext - g x, xNext - x⟫_ℝ`. -/
theorem bregmanDivergence_add_symm_inner {f : E → ℝ} {g : E → E} {x xNext : E}
    (hdx : HasFDerivAt f (innerSL ℝ (g x)) x)
    (hdy : HasFDerivAt f (innerSL ℝ (g xNext)) xNext) :
    bregmanDivergence f x xNext + bregmanDivergence f xNext x =
      ⟪g xNext - g x, xNext - x⟫_ℝ := by
  rw [hdx.bregmanDivergence_add_symm hdy]
  simp only [FunLike.coe_sub, Pi.sub_apply, innerSL_apply_apply]
  rw [← inner_sub_left, show g x - g xNext = -(g xNext - g x) by abel,
    show x - xNext = -(xNext - x) by abel, inner_neg_left, inner_neg_right, neg_neg]

/-! ### Gradient descent Lyapunov identity and perturbation decomposition -/

/-- Exact one-step objective-gap identity for `xNext = gradDescentStep α g x`:
`objGap f xStar xNext - objGap f xStar x = -(α / 2) * ‖g xNext‖ ^ 2 - (α / 2) * ‖g x‖ ^ 2 +
(α / 2) * ‖g xNext - g x‖ ^ 2 - bregmanDivergence f x xNext`. -/
theorem objGap_gradDescentStep_sub {α : ℝ} {f : E → ℝ} {g : E → E} {x : E}
    (hd : HasFDerivAt f (innerSL ℝ (g (gradDescentStep α g x))) (gradDescentStep α g x))
    (xStar : E) :
    objGap f xStar (gradDescentStep α g x) - objGap f xStar x =
      -(α / 2) * ‖g (gradDescentStep α g x)‖ ^ 2 - (α / 2) * ‖g x‖ ^ 2 +
        (α / 2) * ‖g (gradDescentStep α g x) - g x‖ ^ 2 -
        bregmanDivergence f x (gradDescentStep α g x) := by
  set xNext : E := gradDescentStep α g x
  have hbreg := bregmanDivergence_eq_inner hd x
  have hin : ⟪g xNext, x - xNext⟫_ℝ = α * ⟪g xNext, g x⟫_ℝ := by
    rw [show x - xNext = α • g x by dsimp only [xNext, gradDescentStep]; abel,
      real_inner_smul_right]
  rw [objGap_apply, objGap_apply, hbreg, hin, norm_sub_sq_real (g xNext) (g x)]
  ring

/-- Basic gradient descent Lyapunov inequality under `μ`-strong convexity (`0 ≤ α`, `0 ≤ μ`):
`(1 + μ * α) * objGap f xStar xNext ≤ objGap f xStar x - (α / 2) * ‖g x‖ ^ 2 +
(α / 2) * ‖g xNext - g x‖ ^ 2 - bregmanDivergence f x xNext`. -/
theorem one_add_mul_objGap_gradDescentStep_le {α μ : ℝ} {f : E → ℝ} {g : E → E}
    (hα : 0 ≤ α) (hμ : 0 ≤ μ) (hf : StrongConvexOn univ μ f)
    (hd : ∀ z : E, HasFDerivAt f (innerSL ℝ (g z)) z) {xStar : E}
    (hmin : IsMinOn f univ xStar) (x : E) :
    (1 + μ * α) * objGap f xStar (gradDescentStep α g x) ≤
      objGap f xStar x - (α / 2) * ‖g x‖ ^ 2 +
        (α / 2) * ‖g (gradDescentStep α g x) - g x‖ ^ 2 -
        bregmanDivergence f x (gradDescentStep α g x) := by
  set xNext : E := gradDescentStep α g x
  have hstep := objGap_gradDescentStep_sub (hd xNext) xStar
  have hpl := mul_le_mul_of_nonneg_left
    (two_mul_sub_le_norm_grad_sq_of_isMin hμ hf hd hmin xNext) (by positivity : 0 ≤ α / 2)
  rw [objGap_apply] at hstep ⊢
  linarith

/-- First perturbation component `b_k^(1) = 1 / (2 * L_k) * ‖g xNext - g x‖ ^ 2 -
bregmanDivergence f x xNext`. -/
noncomputable def gdPerturbOne (L_k : ℝ) (f : E → ℝ) (g : E → E) (x xNext : E) : ℝ :=
  1 / (2 * L_k) * ‖g xNext - g x‖ ^ 2 - bregmanDivergence f x xNext

/-- Function-level unfolding of `gdPerturbOne`. -/
theorem gdPerturbOne_def (L_k : ℝ) (f : E → ℝ) (g : E → E) (x : E) :
    gdPerturbOne L_k f g x =
      fun xNext ↦ 1 / (2 * L_k) * ‖g xNext - g x‖ ^ 2 - bregmanDivergence f x xNext := by rfl

@[simp, grind =]
theorem gdPerturbOne_apply (L_k : ℝ) (f : E → ℝ) (g : E → E) (x xNext : E) :
    gdPerturbOne L_k f g x xNext =
      1 / (2 * L_k) * ‖g xNext - g x‖ ^ 2 - bregmanDivergence f x xNext := by rfl

/-- Perturbed one-step contraction form of gradient descent with step size `1 / L_k` (`0 < L_k`):
`objGap f xStar xNext ≤ (1 + μ / L_k)⁻¹ * (objGap f xStar x + (gdPerturbOne + gdPerturbTwo))`. -/
theorem objGap_gradDescentStep_le_inv_mul_add_perturb {L_k μ : ℝ} {f : E → ℝ} {g : E → E}
    (hLk : 0 < L_k) (hμ : 0 ≤ μ) (hf : StrongConvexOn univ μ f)
    (hd : ∀ z : E, HasFDerivAt f (innerSL ℝ (g z)) z) {xStar : E}
    (hmin : IsMinOn f univ xStar) (x : E) :
    objGap f xStar (gradDescentStep (1 / L_k) g x) ≤
      (1 + μ / L_k)⁻¹ * (objGap f xStar x +
        (gdPerturbOne L_k f g x (gradDescentStep (1 / L_k) g x) + gdPerturbTwo L_k g x)) := by
  have hbase := one_add_mul_objGap_gradDescentStep_le (by positivity : 0 ≤ 1 / L_k) hμ hf hd hmin x
  have hfac : 0 < 1 + μ / L_k := by positivity
  rw [show 1 + μ * (1 / L_k) = 1 + μ / L_k by ring,
    show (1 / L_k) / 2 = 1 / (2 * L_k) by ring] at hbase
  have hmul := mul_le_mul_of_nonneg_left hbase (inv_nonneg.2 hfac.le)
  rw [← mul_assoc, inv_mul_cancel₀ hfac.ne', one_mul] at hmul
  refine hmul.trans_eq ?_
  rw [gdPerturbOne_apply, gdPerturbTwo_apply]
  ring

/-- Pointwise line-search contraction: when `0 < L_k`, `0 ≤ μ`, and
`1 / (2 * L_k) * ‖g xNext - g x‖ ^ 2 ≤ bregmanDivergence f x xNext` holds for
`xNext = gradDescentStep (1 / L_k) g x`, one has
`objGap f xStar xNext ≤ (1 + μ / L_k)⁻¹ * objGap f xStar x`. -/
theorem objGap_gradDescentStep_le_of_lineSearch {L_k μ : ℝ} {f : E → ℝ} {g : E → E}
    (hLk : 0 < L_k) (hμ : 0 ≤ μ) (hf : StrongConvexOn univ μ f)
    (hd : ∀ z : E, HasFDerivAt f (innerSL ℝ (g z)) z) {xStar : E}
    (hmin : IsMinOn f univ xStar) {x : E}
    (hls : 1 / (2 * L_k) * ‖g (gradDescentStep (1 / L_k) g x) - g x‖ ^ 2 ≤
      bregmanDivergence f x (gradDescentStep (1 / L_k) g x)) :
    objGap f xStar (gradDescentStep (1 / L_k) g x) ≤
      (1 + μ / L_k)⁻¹ * objGap f xStar x := by
  have hpert := objGap_gradDescentStep_le_inv_mul_add_perturb hLk hμ hf hd hmin x
  have hb1 : gdPerturbOne L_k f g x (gradDescentStep (1 / L_k) g x) ≤ 0 := by
    rw [gdPerturbOne_apply]; linarith
  have hb2 := gdPerturbTwo_nonpos hLk.le g x
  have hsum : objGap f xStar x +
      (gdPerturbOne L_k f g x (gradDescentStep (1 / L_k) g x) + gdPerturbTwo L_k g x) ≤
      objGap f xStar x := by linarith
  exact hpert.trans (mul_le_mul_of_nonneg_left hsum (by positivity))

/-! ### Adaptive Cavalcanti backtracking and finite termination -/

/-- Dimensionless line-search ratio
`v = 2 * L_k * bregmanDivergence f x xNext / ‖g xNext - g x‖ ^ 2`. -/
noncomputable def bregmanLineSearchRatio (L_k : ℝ) (f : E → ℝ) (g : E → E) (x xNext : E) : ℝ :=
  2 * L_k * bregmanDivergence f x xNext / ‖g xNext - g x‖ ^ 2

/-- Function-level unfolding of `bregmanLineSearchRatio`. -/
theorem bregmanLineSearchRatio_def (L_k : ℝ) (f : E → ℝ) (g : E → E) (x : E) :
    bregmanLineSearchRatio L_k f g x =
      fun xNext ↦ 2 * L_k * bregmanDivergence f x xNext / ‖g xNext - g x‖ ^ 2 := by rfl

@[simp, grind =]
theorem bregmanLineSearchRatio_apply (L_k : ℝ) (f : E → ℝ) (g : E → E) (x xNext : E) :
    bregmanLineSearchRatio L_k f g x xNext =
      2 * L_k * bregmanDivergence f x xNext / ‖g xNext - g x‖ ^ 2 := by rfl

/-- For any convex `L`-smooth function (`0 < L`), every estimate `L_k ≥ L` satisfies
`1 / (2 * L_k) * ‖g xNext - g x‖ ^ 2 ≤ bregmanDivergence f x xNext`. -/
theorem div_two_mul_norm_grad_sub_sq_le_bregmanDivergence_of_le {L L_k : ℝ} {f : E → ℝ}
    {g : E → E} (hL : 0 < L) (hf : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hLLk : L ≤ L_k) (x xNext : E) :
    1 / (2 * L_k) * ‖g xNext - g x‖ ^ 2 ≤ bregmanDivergence f x xNext := by
  have hlow := TauCeti.div_two_mul_norm_grad_sub_sq_le_bregman hL hf hsmooth.hasFDerivAt
    hsmooth.apply_le_add_inner_add_div_norm_sq xNext x
  rw [← bregmanDivergence_eq_inner (hsmooth.hasFDerivAt xNext) x,
    norm_sub_rev (g x) (g xNext)] at hlow
  have hdiv : 1 / (2 * L_k) ≤ 1 / (2 * L) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  exact (mul_le_mul_of_nonneg_right hdiv (sq_nonneg _)).trans hlow

/-- When `1 < r`, `0 < L_k`, `g xNext ≠ g x`, `0 < bregmanDivergence f x xNext`, and
`v = bregmanLineSearchRatio L_k f g x xNext < 1`, the adaptive update strictly exceeds `r * L_k`. -/
theorem lt_adaptiveBacktrackStep_of_ratio_lt_one {r L_k : ℝ} {f : E → ℝ} {g : E → E}
    {x xNext : E} (hr : 1 < r) (hLk : 0 < L_k) (hg : g xNext ≠ g x)
    (hbreg : 0 < bregmanDivergence f x xNext)
    (hv : bregmanLineSearchRatio L_k f g x xNext < 1) :
    r * L_k < adaptiveBacktrackStep r L_k (bregmanLineSearchRatio L_k f g x xNext) := by
  have hgnorm : 0 < ‖g xNext - g x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hg))
  have hv_pos : 0 < bregmanLineSearchRatio L_k f g x xNext := by
    rw [bregmanLineSearchRatio_apply]; positivity
  have hrLk : 0 < r * L_k := mul_pos (zero_lt_one.trans hr) hLk
  rw [adaptiveBacktrackStep_apply, lt_div_iff₀ hv_pos]
  nlinarith

/-- Two-sided bound for one adaptive Cavalcanti backtracking update on a convex `L`-smooth
potential (`0 < L`): whenever `1 < r`, `0 < L_k`, `g xNext ≠ g x`,
`0 < bregmanDivergence f x xNext`, and `v = bregmanLineSearchRatio L_k f g x xNext < 1`,
`r * L_k < adaptiveBacktrackStep r L_k v` and `adaptiveBacktrackStep r L_k v ≤ r * L`. -/
theorem adaptiveBacktrackStep_gt_and_le_of_ratio_lt_one {L r L_k : ℝ} {f : E → ℝ} {g : E → E}
    {x xNext : E} (hL : 0 < L) (hr : 1 < r) (hLk : 0 < L_k) (hf : ConvexOn ℝ univ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hg : g xNext ≠ g x)
    (hbreg : 0 < bregmanDivergence f x xNext)
    (hv : bregmanLineSearchRatio L_k f g x xNext < 1) :
    r * L_k < adaptiveBacktrackStep r L_k (bregmanLineSearchRatio L_k f g x xNext) ∧
      adaptiveBacktrackStep r L_k (bregmanLineSearchRatio L_k f g x xNext) ≤ r * L := by
  refine ⟨lt_adaptiveBacktrackStep_of_ratio_lt_one hr hLk hg hbreg hv, ?_⟩
  have hgnorm : 0 < ‖g xNext - g x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hg))
  have hcoco := div_two_mul_norm_grad_sub_sq_le_bregmanDivergence_of_le hL hf hsmooth le_rfl x xNext
  have hsq_le : ‖g xNext - g x‖ ^ 2 ≤ 2 * L * bregmanDivergence f x xNext := by
    have hmul := mul_le_mul_of_nonneg_left hcoco (by positivity : 0 ≤ 2 * L)
    rwa [← mul_assoc, mul_one_div_cancel (by positivity : 2 * L ≠ 0), one_mul] at hmul
  have hsimp : adaptiveBacktrackStep r L_k (bregmanLineSearchRatio L_k f g x xNext) =
      r * ‖g xNext - g x‖ ^ 2 / (2 * bregmanDivergence f x xNext) := by
    rw [adaptiveBacktrackStep_apply, bregmanLineSearchRatio_apply]
    have := hLk.ne'; have := hbreg.ne'; have := hgnorm.ne'
    field_simp
  rw [hsimp, div_le_iff₀ (by positivity)]
  have hmul := mul_le_mul_of_nonneg_left hsq_le (zero_lt_one.trans hr).le
  linarith

/-- Trajectory of adaptive backtracking smoothness candidates starting at `L_init`, updating via
`adaptiveBacktrackStep` until `gdPerturbOne ≤ 0` and stabilizing thereafter. -/
noncomputable def adaptiveBacktrackIter (r L_init : ℝ) (f : E → ℝ) (g : E → E) (x : E) :
    ℕ → ℝ
  | 0 => L_init
  | n + 1 =>
    let L_cur := adaptiveBacktrackIter r L_init f g x n
    let xNext := gradDescentStep (1 / L_cur) g x
    if gdPerturbOne L_cur f g x xNext ≤ 0 then L_cur
    else adaptiveBacktrackStep r L_cur (bregmanLineSearchRatio L_cur f g x xNext)

@[simp, grind =]
theorem adaptiveBacktrackIter_zero (r L_init : ℝ) (f : E → ℝ) (g : E → E) (x : E) :
    adaptiveBacktrackIter r L_init f g x 0 = L_init := by rfl

theorem adaptiveBacktrackIter_succ (r L_init : ℝ) (f : E → ℝ) (g : E → E) (x : E) (n : ℕ) :
    adaptiveBacktrackIter r L_init f g x (n + 1) =
      let L_cur := adaptiveBacktrackIter r L_init f g x n
      let xNext := gradDescentStep (1 / L_cur) g x
      if gdPerturbOne L_cur f g x xNext ≤ 0 then L_cur
      else adaptiveBacktrackStep r L_cur (bregmanLineSearchRatio L_cur f g x xNext) := by rfl

/-- Number of adaptive backtracking updates needed before `gdPerturbOne ≤ 0` first holds. -/
noncomputable def adaptiveBacktrackSteps (r L_init : ℝ) (f : E → ℝ) (g : E → E) (x : E) : ℕ := by
  classical
  exact if h : ∃ n : ℕ,
      gdPerturbOne (adaptiveBacktrackIter r L_init f g x n) f g x
        (gradDescentStep (1 / adaptiveBacktrackIter r L_init f g x n) g x) ≤ 0
    then Nat.find h else 0

/-- Smoothness parameter returned by adaptive Cavalcanti backtracking starting from `L_init`. -/
noncomputable def adaptiveBacktrackL (r L_init : ℝ) (f : E → ℝ) (g : E → E) (x : E) : ℝ :=
  adaptiveBacktrackIter r L_init f g x (adaptiveBacktrackSteps r L_init f g x)

/-- Definitional unfolding of `adaptiveBacktrackL`. -/
theorem adaptiveBacktrackL_def (r L_init : ℝ) (f : E → ℝ) (g : E → E) (x : E) :
    adaptiveBacktrackL r L_init f g x =
      adaptiveBacktrackIter r L_init f g x (adaptiveBacktrackSteps r L_init f g x) := by rfl

private lemma adaptiveBacktrackIter_step_of_pos {L r : ℝ} {f : E → ℝ} {g : E → E}
    (hL : 0 < L) (hr : 1 < r) (hf : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    {L_cur : ℝ} (hLcur : 0 < L_cur) {x : E}
    (hp : ¬ gdPerturbOne L_cur f g x (gradDescentStep (1 / L_cur) g x) ≤ 0) :
    L_cur < L ∧
      r * L_cur < adaptiveBacktrackStep r L_cur
        (bregmanLineSearchRatio L_cur f g x (gradDescentStep (1 / L_cur) g x)) ∧
      adaptiveBacktrackStep r L_cur
        (bregmanLineSearchRatio L_cur f g x (gradDescentStep (1 / L_cur) g x)) ≤ r * L := by
  set xNext := gradDescentStep (1 / L_cur) g x
  have hp_pos : 0 < gdPerturbOne L_cur f g x xNext := not_le.1 hp
  rw [gdPerturbOne_apply] at hp_pos
  have hlt_L : L_cur < L := by
    by_contra hge
    linarith [div_two_mul_norm_grad_sub_sq_le_bregmanDivergence_of_le hL hf hsmooth
      (not_lt.1 hge) x xNext]
  have hconv_breg : 0 ≤ bregmanDivergence f x xNext := by
    rw [bregmanDivergence_eq_inner (hsmooth.hasFDerivAt xNext) x]
    linarith [hf.add_inner_le_of_hasFDerivAt (hsmooth.hasFDerivAt xNext) x]
  have hgnorm_pos : 0 < ‖g xNext - g x‖ ^ 2 := by
    by_contra hgn
    rw [le_antisymm (not_lt.1 hgn) (sq_nonneg _), mul_zero] at hp_pos
    linarith
  have hg_ne : g xNext ≠ g x := fun heq ↦ by
    rw [heq, sub_self, norm_zero, sq, mul_zero] at hgnorm_pos; exact lt_irrefl 0 hgnorm_pos
  have hbreg_pos : 0 < bregmanDivergence f x xNext :=
    lt_of_lt_of_le (by positivity)
      (div_two_mul_norm_grad_sub_sq_le_bregmanDivergence_of_le hL hf hsmooth le_rfl x xNext)
  have hv_lt : bregmanLineSearchRatio L_cur f g x xNext < 1 := by
    rw [bregmanLineSearchRatio_apply, div_lt_one hgnorm_pos]
    have hmul := mul_lt_mul_of_pos_left (sub_pos.1 hp_pos) (by positivity : 0 < 2 * L_cur)
    rwa [← mul_assoc, mul_one_div_cancel (by positivity : 2 * L_cur ≠ 0), one_mul] at hmul
  exact ⟨hlt_L, adaptiveBacktrackStep_gt_and_le_of_ratio_lt_one hL hr hLcur hf hsmooth hg_ne
    hbreg_pos hv_lt⟩

private lemma adaptiveBacktrackIter_pos_and_le {L r L_init : ℝ} {f : E → ℝ} {g : E → E}
    (hL : 0 < L) (hr : 1 < r) (hLinit : 0 < L_init) (hf : ConvexOn ℝ univ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (x : E) (n : ℕ) :
    0 < adaptiveBacktrackIter r L_init f g x n ∧
      adaptiveBacktrackIter r L_init f g x n ≤ max L_init (r * L) := by
  induction n with
  | zero => exact ⟨hLinit, le_max_left _ _⟩
  | succ n ih =>
    rw [adaptiveBacktrackIter_succ]; dsimp only
    split_ifs with hstop
    · exact ih
    · obtain ⟨_, hgt, hle⟩ := adaptiveBacktrackIter_step_of_pos hL hr hf hsmooth ih.1 hstop
      exact ⟨(mul_pos (zero_lt_one.trans hr) ih.1).trans hgt, hle.trans (le_max_right _ _)⟩

private lemma adaptiveBacktrackIter_pow_le_of_not_stop {L r L_init : ℝ} {f : E → ℝ} {g : E → E}
    (hL : 0 < L) (hr : 1 < r) (hLinit : 0 < L_init) (hf : ConvexOn ℝ univ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (x : E) :
    ∀ n : ℕ,
      (∀ m < n, ¬ gdPerturbOne (adaptiveBacktrackIter r L_init f g x m) f g x
        (gradDescentStep (1 / adaptiveBacktrackIter r L_init f g x m) g x) ≤ 0) →
      r ^ n * L_init ≤ adaptiveBacktrackIter r L_init f g x n
  | 0, _ => by simp
  | n + 1, hnot => by
    have ih := adaptiveBacktrackIter_pow_le_of_not_stop hL hr hLinit hf hsmooth x n
      (fun m hm ↦ hnot m (Nat.lt_succ_of_lt hm))
    have hn_not := hnot n (Nat.lt_succ_self n)
    have hpos := (adaptiveBacktrackIter_pos_and_le hL hr hLinit hf hsmooth x n).1
    rw [adaptiveBacktrackIter_succ]; simp only [hn_not, ↓reduceIte]
    obtain ⟨_, hgt, _⟩ := adaptiveBacktrackIter_step_of_pos hL hr hf hsmooth hpos hn_not
    calc
      r ^ (n + 1) * L_init = r * (r ^ n * L_init) := by ring
      _ ≤ r * adaptiveBacktrackIter r L_init f g x n :=
          mul_le_mul_of_nonneg_left ih (zero_lt_one.trans hr).le
      _ ≤ _ := hgt.le

private lemma exists_adaptiveBacktrackIter_le_ceil_abs_log {L r L_init : ℝ} {f : E → ℝ}
    {g : E → E} (hL : 0 < L) (hr : 1 < r) (hLinit : 0 < L_init) (hf : ConvexOn ℝ univ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (x : E) :
    ∃ n ≤ ⌈|Real.log (L / L_init)| / Real.log r⌉₊,
      gdPerturbOne (adaptiveBacktrackIter r L_init f g x n) f g x
        (gradDescentStep (1 / adaptiveBacktrackIter r L_init f g x n) g x) ≤ 0 := by
  classical
  set N : ℕ := ⌈|Real.log (L / L_init)| / Real.log r⌉₊
  by_cases hex : ∃ m < N, gdPerturbOne (adaptiveBacktrackIter r L_init f g x m) f g x
      (gradDescentStep (1 / adaptiveBacktrackIter r L_init f g x m) g x) ≤ 0
  · obtain ⟨m, hm, hstop⟩ := hex; exact ⟨m, hm.le, hstop⟩
  · push Not at hex
    refine ⟨N, le_rfl, ?_⟩
    have hpow := adaptiveBacktrackIter_pow_le_of_not_stop hL hr hLinit hf hsmooth x N
      (fun m hm ↦ not_le.2 (hex m hm))
    have hN_log : Real.log (L / L_init) ≤ Real.log (r ^ N) := by
      have hmul : |Real.log (L / L_init)| ≤ (N : ℝ) * Real.log r :=
        (div_le_iff₀ (Real.log_pos hr)).1 (Nat.le_ceil _)
      rw [Real.log_pow]; exact (le_abs_self _).trans hmul
    have hdiv_le : L / L_init ≤ r ^ N := by
      have hexp := Real.exp_le_exp.2 hN_log
      rwa [Real.exp_log (div_pos hL hLinit),
        Real.exp_log (pow_pos (zero_lt_one.trans hr) N)] at hexp
    have hle := div_two_mul_norm_grad_sub_sq_le_bregmanDivergence_of_le hL hf hsmooth
      (((div_le_iff₀ hLinit).1 hdiv_le).trans hpow) x
      (gradDescentStep (1 / adaptiveBacktrackIter r L_init f g x N) g x)
    rw [gdPerturbOne_apply]; linarith

/-- Finite termination bound for adaptive Cavalcanti backtracking on a convex `L`-smooth function
(`0 < L`, `1 < r`, `0 < L_init`): the stopping criterion holds within at most
`⌈|Real.log (L / L_init)| / Real.log r⌉₊` backtracking updates. -/
theorem adaptiveBacktrackSteps_le_ceil_abs_log {L r L_init : ℝ} {f : E → ℝ} {g : E → E}
    (hL : 0 < L) (hr : 1 < r) (hLinit : 0 < L_init) (hf : ConvexOn ℝ univ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (x : E) :
    adaptiveBacktrackSteps r L_init f g x ≤ ⌈|Real.log (L / L_init)| / Real.log r⌉₊ := by
  classical
  obtain ⟨n, hn, hstop⟩ := exists_adaptiveBacktrackIter_le_ceil_abs_log hL hr hLinit hf hsmooth x
  have hex : ∃ m : ℕ, gdPerturbOne (adaptiveBacktrackIter r L_init f g x m) f g x
      (gradDescentStep (1 / adaptiveBacktrackIter r L_init f g x m) g x) ≤ 0 := ⟨n, hstop⟩
  simp only [adaptiveBacktrackSteps, hex, ↓reduceDIte]
  exact (Nat.find_min' hex hstop).trans hn

/-- Positivity of `adaptiveBacktrackL r L_init f g x` on a convex `L`-smooth potential. -/
theorem adaptiveBacktrackL_pos {L r L_init : ℝ} {f : E → ℝ} {g : E → E}
    (hL : 0 < L) (hr : 1 < r) (hLinit : 0 < L_init) (hf : ConvexOn ℝ univ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (x : E) :
    0 < adaptiveBacktrackL r L_init f g x :=
  (adaptiveBacktrackIter_pos_and_le hL hr hLinit hf hsmooth x _).1

/-- Upper bound `adaptiveBacktrackL r L_init f g x ≤ max L_init (r * L)` on a convex `L`-smooth
potential. -/
theorem adaptiveBacktrackL_le_max {L r L_init : ℝ} {f : E → ℝ} {g : E → E}
    (hL : 0 < L) (hr : 1 < r) (hLinit : 0 < L_init) (hf : ConvexOn ℝ univ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (x : E) :
    adaptiveBacktrackL r L_init f g x ≤ max L_init (r * L) :=
  (adaptiveBacktrackIter_pos_and_le hL hr hLinit hf hsmooth x _).2

/-- The smoothness parameter `L_used = adaptiveBacktrackL r L_init f g x` satisfies the Bregman
line-search stopping condition
`gdPerturbOne L_used f g x (gradDescentStep (1 / L_used) g x) ≤ 0`. -/
theorem gdPerturbOne_adaptiveBacktrackL_nonpos {L r L_init : ℝ} {f : E → ℝ} {g : E → E}
    (hL : 0 < L) (hr : 1 < r) (hLinit : 0 < L_init) (hf : ConvexOn ℝ univ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (x : E) :
    gdPerturbOne (adaptiveBacktrackL r L_init f g x) f g x
      (gradDescentStep (1 / adaptiveBacktrackL r L_init f g x) g x) ≤ 0 := by
  classical
  obtain ⟨n, _, hstop⟩ := exists_adaptiveBacktrackIter_le_ceil_abs_log hL hr hLinit hf hsmooth x
  have hex : ∃ m : ℕ, gdPerturbOne (adaptiveBacktrackIter r L_init f g x m) f g x
      (gradDescentStep (1 / adaptiveBacktrackIter r L_init f g x m) g x) ≤ 0 := ⟨n, hstop⟩
  rw [adaptiveBacktrackL_def]
  simp only [adaptiveBacktrackSteps, hex, ↓reduceDIte]
  exact Nat.find_spec hex

/-! ### Secant Bregman curvature, Ad-GD algorithm, and global linear convergence -/

/-- Directional secant Bregman curvature `‖g x - g y‖ ^ 2 / (2 * bregmanDivergence f x y)`. -/
noncomputable def secantCurvature (f : E → ℝ) (g : E → E) (x y : E) : ℝ :=
  ‖g x - g y‖ ^ 2 / (2 * bregmanDivergence f x y)

/-- Function-level unfolding of `secantCurvature`. -/
theorem secantCurvature_def (f : E → ℝ) (g : E → E) (x : E) :
    secantCurvature f g x = fun y ↦ ‖g x - g y‖ ^ 2 / (2 * bregmanDivergence f x y) := by rfl

@[simp, grind =]
theorem secantCurvature_apply (f : E → ℝ) (g : E → E) (x y : E) :
    secantCurvature f g x y = ‖g x - g y‖ ^ 2 / (2 * bregmanDivergence f x y) := by rfl

/-- Strict positivity of `bregmanDivergence f x y` for distinct points `x ≠ y` when `0 < μ` and `f`
is `μ`-strongly convex on `Set.univ` with gradient `g y` at `y`. -/
theorem bregmanDivergence_pos_of_strongConvexOn {μ : ℝ} {f : E → ℝ} {g : E → E} {x y : E}
    (hμ : 0 < μ) (hf : StrongConvexOn univ μ f)
    (hdy : HasFDerivAt f (innerSL ℝ (g y)) y) (hxy : x ≠ y) :
    0 < bregmanDivergence f x y := by
  have hnorm : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hxy))
  exact lt_of_lt_of_le (by positivity) (half_mul_norm_sub_sq_le_bregmanDivergence hf hdy x)

/-- For `0 < L`, `0 < μ`, a `μ`-strongly convex, `L`-smooth function `f` with gradient `g`, and
distinct points `x ≠ y`, the secant curvature lies in `[μ, L]`. -/
theorem secantCurvature_mem_Icc {L μ : ℝ} {f : E → ℝ} {g : E → E} {x y : E}
    (hL : 0 < L) (hμ : 0 < μ) (hf : StrongConvexOn univ μ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hxy : x ≠ y) :
    μ ≤ secantCurvature f g x y ∧ secantCurvature f g x y ≤ L := by
  have hbreg := bregmanDivergence_pos_of_strongConvexOn hμ hf (hsmooth.hasFDerivAt y) hxy
  obtain ⟨hlow, hupp⟩ := bregmanDivergence_cocoercive_sandwich hL hμ hf hsmooth x y
  rw [secantCurvature_apply]
  refine ⟨(le_div_iff₀ (by positivity)).2 ?_, (div_le_iff₀ (by positivity)).2 ?_⟩
  · have hmul := mul_le_mul_of_nonneg_left hupp (by positivity : 0 ≤ 2 * μ)
    rw [← mul_assoc, mul_one_div_cancel (by positivity : 2 * μ ≠ 0), one_mul] at hmul; linarith
  · have hmul := mul_le_mul_of_nonneg_left hlow (by positivity : 0 ≤ 2 * L)
    rw [← mul_assoc, mul_one_div_cancel (by positivity : 2 * L ≠ 0), one_mul] at hmul; linarith

/-- Running-minimum strong convexity update `min μ_k (secantCurvature f g x y)`: when `μ ≤ μ_k` and
`x ≠ y`, the updated estimate remains bounded below by `μ` and decreases monotonically. -/
theorem min_secantCurvature_ge_and_le {L μ μ_k : ℝ} {f : E → ℝ} {g : E → E} {x y : E}
    (hL : 0 < L) (hμ : 0 < μ) (hf : StrongConvexOn univ μ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hμk : μ ≤ μ_k) (hxy : x ≠ y) :
    μ ≤ min μ_k (secantCurvature f g x y) ∧ min μ_k (secantCurvature f g x y) ≤ μ_k :=
  ⟨le_min hμk (secantCurvature_mem_Icc hL hμ hf hsmooth hxy).1, min_le_left _ _⟩

/-- Global linear convergence of gradient descent under cumulative perturbation control: for
`0 < μ`, `StrongConvexOn univ μ f`, `TauCeti.HasLipschitzGrad L f g`, global minimizer `xStar`,
step-size sequence `1 / L_seq i` (`0 < L_seq i ≤ c_r * L`), and nonpositive accumulated
perturbations `p_i ≤ 0` at true modulus `μ`, every iterate `k` satisfies both the product rate and
the uniform geometric bound `((1 + μ / (c_r * L))⁻¹) ^ k * objGap f xStar (x 0)`. -/
theorem agd_linear_convergence {L μ c_r : ℝ} {f : E → ℝ} {g : E → E} {xStar : E}
    (hμ : 0 < μ) (hf : StrongConvexOn univ μ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hmin : IsMinOn f univ xStar) {x : ℕ → E} {L_seq : ℕ → ℝ}
    (hx : ∀ i : ℕ, x (i + 1) = gradDescentStep (1 / L_seq i) g (x i))
    (hL_pos : ∀ i : ℕ, 0 < L_seq i) (hL_upper : ∀ i : ℕ, L_seq i ≤ c_r * L)
    (hp : ∀ i : ℕ, cumPerturb (fun j ↦ (1 + μ / L_seq j)⁻¹)
      (fun j ↦ gdPerturbOne (L_seq j) f g (x j) (x (j + 1)) + gdPerturbTwo (L_seq j) g (x j)) i ≤ 0)
    (k : ℕ) :
    objGap f xStar (x k) ≤
        (∏ i ∈ Finset.range k, (1 + μ / L_seq i)⁻¹) * objGap f xStar (x 0) ∧
      (∏ i ∈ Finset.range k, (1 + μ / L_seq i)⁻¹) * objGap f xStar (x 0) ≤
        ((1 + μ / (c_r * L))⁻¹) ^ k * objGap f xStar (x 0) := by
  refine ⟨?_, ?_⟩
  · cases k with
    | zero => simp
    | succ k =>
      refine le_prod_mul_of_cumPerturb_nonpos
        (E_seq := fun i ↦ objGap f xStar (x i))
        (δ := fun i ↦ (1 + μ / L_seq i)⁻¹)
        (b := fun i ↦ gdPerturbOne (L_seq i) f g (x i) (x (i + 1)) +
          gdPerturbTwo (L_seq i) g (x i))
        (fun i _ ↦ by have := hL_pos i; positivity)
        (fun i _ ↦ ?_) (hp k)
      rw [hx i]
      exact objGap_gradDescentStep_le_inv_mul_add_perturb (hL_pos i) hμ.le hf
        hsmooth.hasFDerivAt hmin (x i)
  · have hprod : ∏ i ∈ Finset.range k, (1 + μ / L_seq i)⁻¹ ≤
        ∏ _i ∈ Finset.range k, (1 + μ / (c_r * L))⁻¹ := by
      refine Finset.prod_le_prod₀ (fun i _ ↦ by have := hL_pos i; positivity) fun i _ ↦ ?_
      have hLi := hL_pos i
      have hcrL : 0 < c_r * L := hLi.trans_le (hL_upper i)
      have hdiv := div_le_div_of_nonneg_left hμ.le hLi (hL_upper i)
      exact inv_anti₀ (by positivity) (by linarith)
    rw [Finset.prod_const, Finset.card_range] at hprod
    exact mul_le_mul_of_nonneg_right hprod (objGap_nonneg_of_isMin hmin (x 0))

/-- Global linear convergence of gradient descent when cumulative perturbations are controlled using
adaptive overestimates `μ_seq i ≥ μ`. -/
theorem agd_linear_convergence_adaptive_mu {L μ c_r : ℝ} {f : E → ℝ} {g : E → E} {xStar : E}
    (hμ : 0 < μ) (hf : StrongConvexOn univ μ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hmin : IsMinOn f univ xStar) {x : ℕ → E} {L_seq μ_seq : ℕ → ℝ}
    (hx : ∀ i : ℕ, x (i + 1) = gradDescentStep (1 / L_seq i) g (x i))
    (hL_pos : ∀ i : ℕ, 0 < L_seq i) (hL_upper : ∀ i : ℕ, L_seq i ≤ c_r * L)
    (hμ_le : ∀ i : ℕ, μ ≤ μ_seq i)
    (hp_adapt : ∀ i : ℕ, cumPerturb (fun j ↦ (1 + μ_seq j / L_seq j)⁻¹)
      (fun j ↦ gdPerturbOne (L_seq j) f g (x j) (x (j + 1)) + gdPerturbTwo (L_seq j) g (x j)) i ≤ 0)
    (k : ℕ) :
    objGap f xStar (x k) ≤
        (∏ i ∈ Finset.range k, (1 + μ / L_seq i)⁻¹) * objGap f xStar (x 0) ∧
      (∏ i ∈ Finset.range k, (1 + μ / L_seq i)⁻¹) * objGap f xStar (x 0) ≤
        ((1 + μ / (c_r * L))⁻¹) ^ k * objGap f xStar (x 0) := by
  refine agd_linear_convergence hμ hf hsmooth hmin hx hL_pos hL_upper (fun i ↦ ?_) k
  refine (cumPerturb_le_of_le_of_nonpos
    (δ := fun j ↦ (1 + μ / L_seq j)⁻¹) (δ' := fun j ↦ (1 + μ_seq j / L_seq j)⁻¹)
    (b := fun j ↦ gdPerturbOne (L_seq j) f g (x j) (x (j + 1)) + gdPerturbTwo (L_seq j) g (x j))
    (k := i) (fun j _ ↦ ?_) (fun j _ ↦ hp_adapt j)).trans (hp_adapt i)
  have hLj := hL_pos j; have hμj := hμ.trans_le (hμ_le j)
  have hdiv := div_le_div_of_nonneg_right (hμ_le j) hLj.le
  exact ⟨by positivity, inv_anti₀ (by positivity) (by linarith)⟩

/-- Iterate state of `Ad-GD`, storing the current point `x`, candidate smoothness parameter
`lipCand`, strong-convexity estimate `muEst`, and carried cumulative perturbation `cumPert`. -/
@[ext]
structure AdGdIterate (E : Type*) where
  /-- Current primal iterate. -/
  x : E
  /-- Candidate smoothness constant entering the iteration. -/
  lipCand : ℝ
  /-- Adaptive strong-convexity overestimate entering the iteration. -/
  muEst : ℝ
  /-- Carried cumulative perturbation from the preceding iteration (`0` initially). -/
  cumPert : ℝ

/-- Effective smoothness parameter `L_k` selected during one `Ad-GD` step: keeps `s.lipCand` when
the tentative cumulative perturbation is nonpositive, and invokes `adaptiveBacktrackL` otherwise. -/
noncomputable def adGdUsedL (r : ℝ) (f : E → ℝ) (g : E → E) (s : AdGdIterate E) : ℝ :=
  let xTent := gradDescentStep (1 / s.lipCand) g s.x
  let bTent := gdPerturbOne s.lipCand f g s.x xTent + gdPerturbTwo s.lipCand g s.x
  let pTent := (1 + s.muEst / s.lipCand)⁻¹ * (s.cumPert + bTent)
  if pTent ≤ 0 then s.lipCand else adaptiveBacktrackL r s.lipCand f g s.x

/-- Definitional unfolding of `adGdUsedL`. -/
theorem adGdUsedL_def (r : ℝ) (f : E → ℝ) (g : E → E) (s : AdGdIterate E) :
    adGdUsedL r f g s =
      let xTent := gradDescentStep (1 / s.lipCand) g s.x
      let bTent := gdPerturbOne s.lipCand f g s.x xTent + gdPerturbTwo s.lipCand g s.x
      let pTent := (1 + s.muEst / s.lipCand)⁻¹ * (s.cumPert + bTent)
      if pTent ≤ 0 then s.lipCand else adaptiveBacktrackL r s.lipCand f g s.x := by rfl

/-- One complete iteration of `Ad-GD`: updates `x` with `1 / adGdUsedL`, records the new cumulative
perturbation, and refreshes `(lipCand, muEst)` via `secantCurvature` whenever `xNext ≠ s.x`. -/
noncomputable def adGdStep (r : ℝ) (f : E → ℝ) (g : E → E) (s : AdGdIterate E) : AdGdIterate E :=
  let L_used := adGdUsedL r f g s
  let xNext := gradDescentStep (1 / L_used) g s.x
  let b_cur := gdPerturbOne L_used f g s.x xNext + gdPerturbTwo L_used g s.x
  let pNext := (1 + s.muEst / L_used)⁻¹ * (s.cumPert + b_cur)
  let L_sec := secantCurvature f g s.x xNext
  { x := xNext
    lipCand := by classical exact if xNext = s.x then L_used else L_sec
    muEst := by classical exact if xNext = s.x then s.muEst else min s.muEst L_sec
    cumPert := pNext }

/-- Trajectory of `Ad-GD` iterates starting from `(x₀, L₀, μ₀, 0)` with base ratio `r`. -/
noncomputable def adGdRun (r L₀ μ₀ : ℝ) (f : E → ℝ) (g : E → E) (x₀ : E) :
    ℕ → AdGdIterate E
  | 0 => ⟨x₀, L₀, μ₀, 0⟩
  | k + 1 => adGdStep r f g (adGdRun r L₀ μ₀ f g x₀ k)

@[simp, grind =]
theorem adGdRun_zero (r L₀ μ₀ : ℝ) (f : E → ℝ) (g : E → E) (x₀ : E) :
    adGdRun r L₀ μ₀ f g x₀ 0 = ⟨x₀, L₀, μ₀, 0⟩ := by rfl

@[simp, grind =]
theorem adGdRun_succ (r L₀ μ₀ : ℝ) (f : E → ℝ) (g : E → E) (x₀ : E) (k : ℕ) :
    adGdRun r L₀ μ₀ f g x₀ (k + 1) = adGdStep r f g (adGdRun r L₀ μ₀ f g x₀ k) := by rfl

@[simp, grind =]
theorem adGdStep_x (r : ℝ) (f : E → ℝ) (g : E → E) (s : AdGdIterate E) :
    (adGdStep r f g s).x = gradDescentStep (1 / adGdUsedL r f g s) g s.x := by rfl

/-- Evolution of the carried cumulative perturbation across one `adGdStep`. -/
theorem adGdStep_cumPert (r : ℝ) (f : E → ℝ) (g : E → E) (s : AdGdIterate E) :
    (adGdStep r f g s).cumPert =
      (1 + s.muEst / adGdUsedL r f g s)⁻¹ * (s.cumPert +
        (gdPerturbOne (adGdUsedL r f g s) f g s.x (adGdStep r f g s).x +
          gdPerturbTwo (adGdUsedL r f g s) g s.x)) := by rfl

private lemma adGdRun_invariants {L μ r L₀ μ₀ : ℝ} {f : E → ℝ} {g : E → E}
    (hL : 0 < L) (hμ : 0 < μ) (hr : 1 < r) (hL₀ : 0 < L₀) (hμ₀ : μ ≤ μ₀)
    (hf : StrongConvexOn univ μ f) (hsmooth : TauCeti.HasLipschitzGrad L f g) (x₀ : E) (k : ℕ) :
    let s := adGdRun r L₀ μ₀ f g x₀ k
    0 < s.lipCand ∧ s.lipCand ≤ max L₀ (r * L) ∧ μ ≤ s.muEst ∧ s.cumPert ≤ 0 ∧
      0 < adGdUsedL r f g s ∧ adGdUsedL r f g s ≤ max L₀ (r * L) := by
  have hconv : ConvexOn ℝ univ f := hf.convexOn fun _ ↦ by positivity
  have hused : ∀ s : AdGdIterate E, 0 < s.lipCand → s.lipCand ≤ max L₀ (r * L) →
      0 < adGdUsedL r f g s ∧ adGdUsedL r f g s ≤ max L₀ (r * L) := by
    intro s hpos hle
    rw [adGdUsedL_def]; dsimp only
    split_ifs with hp
    · exact ⟨hpos, hle⟩
    · exact ⟨adaptiveBacktrackL_pos hL hr hpos hconv hsmooth s.x,
        (adaptiveBacktrackL_le_max hL hr hpos hconv hsmooth s.x).trans
          (max_le hle (le_max_right _ _))⟩
  induction k with
  | zero =>
    obtain ⟨hu_pos, hu_le⟩ := hused ⟨x₀, L₀, μ₀, 0⟩ hL₀ (le_max_left _ _)
    exact ⟨hL₀, le_max_left _ _, hμ₀, le_rfl, hu_pos, hu_le⟩
  | succ k ih =>
    obtain ⟨hc_pos, hc_le, hmu, hp_le, hu_pos, hu_le⟩ := ih
    set s := adGdRun r L₀ μ₀ f g x₀ k
    have hp_next : (adGdStep r f g s).cumPert ≤ 0 := by
      rw [adGdStep_cumPert, adGdStep_x]
      have hmu_pos : 0 < s.muEst := hμ.trans_le hmu
      by_cases htent : (1 + s.muEst / s.lipCand)⁻¹ * (s.cumPert +
          (gdPerturbOne s.lipCand f g s.x (gradDescentStep (1 / s.lipCand) g s.x) +
            gdPerturbTwo s.lipCand g s.x)) ≤ 0
      · have heq : adGdUsedL r f g s = s.lipCand := by
          rw [adGdUsedL_def]; simp only [htent, ↓reduceIte]
        rwa [heq]
      · have heq : adGdUsedL r f g s = adaptiveBacktrackL r s.lipCand f g s.x := by
          rw [adGdUsedL_def]; simp only [htent, ↓reduceIte]
        rw [heq]
        have hb1 := gdPerturbOne_adaptiveBacktrackL_nonpos hL hr hc_pos hconv hsmooth s.x
        have hpos_bt := adaptiveBacktrackL_pos hL hr hc_pos hconv hsmooth s.x
        have hb2 := gdPerturbTwo_nonpos hpos_bt.le g s.x
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    have hstep_lip_mu :
        0 < (adGdStep r f g s).lipCand ∧ (adGdStep r f g s).lipCand ≤ max L₀ (r * L) ∧
          μ ≤ (adGdStep r f g s).muEst := by
      by_cases hx_eq : gradDescentStep (1 / adGdUsedL r f g s) g s.x = s.x
      · simp only [adGdStep, hx_eq, ↓reduceIte]
        exact ⟨hu_pos, hu_le, hmu⟩
      · simp only [adGdStep, hx_eq, ↓reduceIte]
        have hsec := secantCurvature_mem_Icc hL hμ hf hsmooth (Ne.symm hx_eq)
        have hrL : L ≤ r * L := le_mul_of_one_le_left hL.le hr.le
        exact ⟨hμ.trans_le hsec.1, hsec.2.trans (hrL.trans (le_max_right _ _)),
          le_min hmu hsec.1⟩
    obtain ⟨hn_pos, hn_le, hn_mu⟩ := hstep_lip_mu
    obtain ⟨hnu_pos, hnu_le⟩ := hused (adGdStep r f g s) hn_pos hn_le
    exact ⟨hn_pos, hn_le, hn_mu, hp_next, hnu_pos, hnu_le⟩

private lemma adGdRun_cumPert_eq_cumPerturb (r L₀ μ₀ : ℝ) (f : E → ℝ) (g : E → E) (x₀ : E)
    (k : ℕ) :
    (adGdRun r L₀ μ₀ f g x₀ (k + 1)).cumPert =
      cumPerturb
        (fun j ↦ (1 + (adGdRun r L₀ μ₀ f g x₀ j).muEst /
          adGdUsedL r f g (adGdRun r L₀ μ₀ f g x₀ j))⁻¹)
        (fun j ↦ gdPerturbOne (adGdUsedL r f g (adGdRun r L₀ μ₀ f g x₀ j)) f g
          (adGdRun r L₀ μ₀ f g x₀ j).x (adGdRun r L₀ μ₀ f g x₀ (j + 1)).x +
          gdPerturbTwo (adGdUsedL r f g (adGdRun r L₀ μ₀ f g x₀ j)) g
            (adGdRun r L₀ μ₀ f g x₀ j).x) k := by
  induction k with
  | zero => rw [adGdRun_succ, adGdStep_cumPert, cumPerturb_zero]; simp
  | succ k ih =>
    rw [adGdRun_succ _ _ _ _ _ _ (k + 1), adGdStep_cumPert, cumPerturb_succ, ← ih]; rfl

/-- End-to-end global linear convergence of `adGdRun`: for `0 < L`, `0 < μ`, `1 < r`, `0 < L₀`,
`μ ≤ μ₀`, a `μ`-strongly convex, `L`-smooth potential `f` with global minimizer `xStar`, and
`c_r = max (L₀ / L) r` (`1 < c_r`), `adGdRun` maintains `μ ≤ muEst`, `cumPert ≤ 0`, and global
linear convergence at every iteration `k`. -/
theorem adGdRun_linear_convergence {L μ r L₀ μ₀ : ℝ} {f : E → ℝ} {g : E → E} {xStar : E}
    (hL : 0 < L) (hμ : 0 < μ) (hr : 1 < r) (hL₀ : 0 < L₀) (hμ₀ : μ ≤ μ₀)
    (hf : StrongConvexOn univ μ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hmin : IsMinOn f univ xStar) (x₀ : E) (k : ℕ) :
    let s := adGdRun r L₀ μ₀ f g x₀
    let L_seq := fun i ↦ adGdUsedL r f g (s i)
    let c_r := max (L₀ / L) r
    μ ≤ (s k).muEst ∧ (s k).cumPert ≤ 0 ∧
      objGap f xStar (s k).x ≤
        (∏ i ∈ Finset.range k, (1 + μ / L_seq i)⁻¹) * objGap f xStar x₀ ∧
      (∏ i ∈ Finset.range k, (1 + μ / L_seq i)⁻¹) * objGap f xStar x₀ ≤
        ((1 + μ / (c_r * L))⁻¹) ^ k * objGap f xStar x₀ := by
  dsimp only
  have hinv_k := adGdRun_invariants hL hμ hr hL₀ hμ₀ hf hsmooth x₀ k
  have hcr_mul : max (L₀ / L) r * L = max L₀ (r * L) := by
    rw [max_mul_of_nonneg _ _ hL.le, div_mul_cancel₀ _ hL.ne']
  have hconv := agd_linear_convergence_adaptive_mu (c_r := max (L₀ / L) r) hμ hf hsmooth hmin
    (x := fun i ↦ (adGdRun r L₀ μ₀ f g x₀ i).x)
    (L_seq := fun i ↦ adGdUsedL r f g (adGdRun r L₀ μ₀ f g x₀ i))
    (μ_seq := fun i ↦ (adGdRun r L₀ μ₀ f g x₀ i).muEst)
    (fun i ↦ adGdStep_x r f g (adGdRun r L₀ μ₀ f g x₀ i))
    (fun i ↦ (adGdRun_invariants hL hμ hr hL₀ hμ₀ hf hsmooth x₀ i).2.2.2.2.1)
    (fun i ↦ by
      rw [hcr_mul]; exact (adGdRun_invariants hL hμ hr hL₀ hμ₀ hf hsmooth x₀ i).2.2.2.2.2)
    (fun i ↦ (adGdRun_invariants hL hμ hr hL₀ hμ₀ hf hsmooth x₀ i).2.2.1)
    (fun i ↦ by
      rw [← adGdRun_cumPert_eq_cumPerturb]
      exact (adGdRun_invariants hL hμ hr hL₀ hμ₀ hf hsmooth x₀ (i + 1)).2.2.2.1) k
  simpa only [adGdRun_zero] using ⟨hinv_k.2.2.1, hinv_k.2.2.2.1, hconv.1, hconv.2⟩

/-! ### Appendix A quadratic majorant and Nesterov stopping criterion equivalence -/

/-- Local quadratic model `m_{L_k}(y; x) = f x + ⟪g x, y - x⟫_ℝ + L_k / 2 * ‖y - x‖ ^ 2`. -/
noncomputable def nesterovMajorant (L_k : ℝ) (f : E → ℝ) (g : E → E) (x y : E) : ℝ :=
  f x + ⟪g x, y - x⟫_ℝ + L_k / 2 * ‖y - x‖ ^ 2

/-- Function-level unfolding of `nesterovMajorant`. -/
theorem nesterovMajorant_def (L_k : ℝ) (f : E → ℝ) (g : E → E) (x : E) :
    nesterovMajorant L_k f g x = fun y ↦ f x + ⟪g x, y - x⟫_ℝ + L_k / 2 * ‖y - x‖ ^ 2 := by rfl

@[simp, grind =]
theorem nesterovMajorant_apply (L_k : ℝ) (f : E → ℝ) (g : E → E) (x y : E) :
    nesterovMajorant L_k f g x y = f x + ⟪g x, y - x⟫_ℝ + L_k / 2 * ‖y - x‖ ^ 2 := by rfl

private lemma nesterovMajorant_gradDescentStep_eq {L_k : ℝ} (hLk : 0 < L_k) (f : E → ℝ)
    (g : E → E) (x : E) :
    nesterovMajorant L_k f g x (gradDescentStep (1 / L_k) g x) =
      f x - 1 / (2 * L_k) * ‖g x‖ ^ 2 := by
  have hdiff : gradDescentStep (1 / L_k) g x - x = -((1 / L_k) • g x) := by
    rw [gradDescentStep_apply]; abel
  rw [nesterovMajorant_apply, hdiff, inner_neg_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
  have := hLk.ne'; field_simp; ring

private lemma nesterovMajorant_complete_sq {L_k : ℝ} (hLk : 0 < L_k) (f : E → ℝ) (g : E → E)
    (x y : E) :
    nesterovMajorant L_k f g x y =
      nesterovMajorant L_k f g x (gradDescentStep (1 / L_k) g x) +
        L_k / 2 * ‖y - gradDescentStep (1 / L_k) g x‖ ^ 2 := by
  have hsplit : y - gradDescentStep (1 / L_k) g x = (y - x) + (1 / L_k) • g x := by
    rw [gradDescentStep_apply]; abel
  have hnorm : ‖y - gradDescentStep (1 / L_k) g x‖ ^ 2 =
      ‖y - x‖ ^ 2 + 2 * (1 / L_k) * ⟪g x, y - x⟫_ℝ + (1 / L_k) ^ 2 * ‖g x‖ ^ 2 := by
    rw [hsplit, norm_add_sq_real, real_inner_smul_right, real_inner_comm (y - x) (g x),
      norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]; ring
  rw [nesterovMajorant_gradDescentStep_eq hLk, nesterovMajorant_apply, hnorm]
  have := hLk.ne'; field_simp; ring

/-- For `0 < L_k`, `y` globally minimizes `nesterovMajorant L_k f g x` if and only if
`y = gradDescentStep (1 / L_k) g x`. -/
theorem isMinOn_nesterovMajorant_iff {L_k : ℝ} (hLk : 0 < L_k) (f : E → ℝ) (g : E → E)
    (x y : E) :
    IsMinOn (nesterovMajorant L_k f g x) univ y ↔ y = gradDescentStep (1 / L_k) g x := by
  constructor
  · intro hmin
    have hle : nesterovMajorant L_k f g x y ≤
        nesterovMajorant L_k f g x (gradDescentStep (1 / L_k) g x) := hmin (mem_univ _)
    rw [nesterovMajorant_complete_sq hLk f g x y] at hle
    have hsq0 : ‖y - gradDescentStep (1 / L_k) g x‖ ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right (by linarith) (by positivity : 0 < L_k / 2))
        (sq_nonneg _)
    exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hsq0))
  · rintro rfl z _
    change nesterovMajorant L_k f g x (gradDescentStep (1 / L_k) g x) ≤
      nesterovMajorant L_k f g x z
    rw [nesterovMajorant_complete_sq hLk f g x z]
    linarith [show 0 ≤ L_k / 2 * ‖z - gradDescentStep (1 / L_k) g x‖ ^ 2 by positivity]

/-- Nesterov-variant perturbation term
`1 / (2 * L_k) * ‖g xNext - g x‖ ^ 2 - bregmanDivergence f x xNext - 1 / (2 * L_k) * ‖g xNext‖ ^ 2`
associated with contraction factor `δ_k = 1 - μ / L_k` and `b_k^(2) = 0`. -/
noncomputable def gdNesterovPerturbOne (L_k : ℝ) (f : E → ℝ) (g : E → E) (x xNext : E) : ℝ :=
  1 / (2 * L_k) * ‖g xNext - g x‖ ^ 2 - bregmanDivergence f x xNext -
    1 / (2 * L_k) * ‖g xNext‖ ^ 2

/-- Function-level unfolding of `gdNesterovPerturbOne`. -/
theorem gdNesterovPerturbOne_def (L_k : ℝ) (f : E → ℝ) (g : E → E) (x : E) :
    gdNesterovPerturbOne L_k f g x =
      fun xNext ↦ 1 / (2 * L_k) * ‖g xNext - g x‖ ^ 2 - bregmanDivergence f x xNext -
        1 / (2 * L_k) * ‖g xNext‖ ^ 2 := by rfl

@[simp, grind =]
theorem gdNesterovPerturbOne_apply (L_k : ℝ) (f : E → ℝ) (g : E → E) (x xNext : E) :
    gdNesterovPerturbOne L_k f g x xNext =
      1 / (2 * L_k) * ‖g xNext - g x‖ ^ 2 - bregmanDivergence f x xNext -
        1 / (2 * L_k) * ‖g xNext‖ ^ 2 := by rfl

/-- Algebraic gradient-step descent identity: for `xNext = gradDescentStep α g x` and
`HasFDerivAt f (innerSL ℝ (g xNext)) xNext`,
`f x - f xNext - (α / 2) * ‖g x‖ ^ 2 = (α / 2) * ‖g xNext‖ ^ 2 -
(α / 2) * ‖g xNext - g x‖ ^ 2 + bregmanDivergence f x xNext`. -/
theorem sub_sub_half_norm_grad_sq_eq {α : ℝ} {f : E → ℝ} {g : E → E} {x : E}
    (hd : HasFDerivAt f (innerSL ℝ (g (gradDescentStep α g x))) (gradDescentStep α g x)) :
    f x - f (gradDescentStep α g x) - (α / 2) * ‖g x‖ ^ 2 =
      (α / 2) * ‖g (gradDescentStep α g x)‖ ^ 2 -
        (α / 2) * ‖g (gradDescentStep α g x) - g x‖ ^ 2 +
        bregmanDivergence f x (gradDescentStep α g x) := by
  have h := objGap_gradDescentStep_sub hd x
  simp only [objGap_apply, sub_self] at h
  linarith

/-- Exact identity relating `gdNesterovPerturbOne` and `f xNext - nesterovMajorant L_k f g x xNext`
for `0 < L_k` and `xNext = gradDescentStep (1 / L_k) g x`. -/
theorem gdNesterovPerturbOne_eq_sub_nesterovMajorant {L_k : ℝ} (hLk : 0 < L_k) {f : E → ℝ}
    {g : E → E} {x : E}
    (hd : HasFDerivAt f (innerSL ℝ (g (gradDescentStep (1 / L_k) g x)))
      (gradDescentStep (1 / L_k) g x)) :
    gdNesterovPerturbOne L_k f g x (gradDescentStep (1 / L_k) g x) =
      f (gradDescentStep (1 / L_k) g x) -
        nesterovMajorant L_k f g x (gradDescentStep (1 / L_k) g x) := by
  have hident := sub_sub_half_norm_grad_sq_eq hd
  rw [show (1 / L_k) / 2 = 1 / (2 * L_k) by ring] at hident
  rw [gdNesterovPerturbOne_apply, nesterovMajorant_gradDescentStep_eq hLk]
  linarith

/-- Equivalence of `gdNesterovPerturbOne ≤ 0` and Nesterov's quadratic majorant stopping criterion
`f xNext ≤ nesterovMajorant L_k f g x xNext` for `xNext = gradDescentStep (1 / L_k) g x`
(`0 < L_k`). -/
theorem gdNesterovPerturbOne_nonpos_iff {L_k : ℝ} (hLk : 0 < L_k) {f : E → ℝ} {g : E → E}
    {x xNext : E} (hx : xNext = gradDescentStep (1 / L_k) g x)
    (hd : HasFDerivAt f (innerSL ℝ (g xNext)) xNext) :
    gdNesterovPerturbOne L_k f g x xNext ≤ 0 ↔ f xNext ≤ nesterovMajorant L_k f g x xNext := by
  subst hx
  rw [gdNesterovPerturbOne_eq_sub_nesterovMajorant hLk hd, sub_nonpos]

end InnerProduct

/-! ### Non-degenerate anisotropic quadratic benchmark on `EuclideanSpace ℝ (Fin 2)` -/

section AnisotropicQuadratic

/-- Anisotropic two-dimensional quadratic objective `f(x) = 1 / 2 * (x 0) ^ 2 + 2 * (x 1) ^ 2`
with exact strong convexity modulus `μ = 1` and gradient Lipschitz constant `L = 4`. -/
noncomputable def anisoQuad (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 / 2 * (x 0) ^ 2 + 2 * (x 1) ^ 2

/-- Function-level unfolding of `anisoQuad`. -/
theorem anisoQuad_def :
    anisoQuad = fun x : EuclideanSpace ℝ (Fin 2) ↦ 1 / 2 * (x 0) ^ 2 + 2 * (x 1) ^ 2 := by rfl

@[simp, grind =]
theorem anisoQuad_apply (x : EuclideanSpace ℝ (Fin 2)) :
    anisoQuad x = 1 / 2 * (x 0) ^ 2 + 2 * (x 1) ^ 2 := by rfl

/-- Gradient map `g(x) = (x 0, 4 * x 1)` of `anisoQuad` on `EuclideanSpace ℝ (Fin 2)`. -/
def anisoQuadGrad (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 0, 4 * x 1]

/-- Function-level unfolding of `anisoQuadGrad`. -/
theorem anisoQuadGrad_def :
    anisoQuadGrad = fun x : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![x 0, 4 * x 1] := by rfl

@[simp, grind =]
theorem anisoQuadGrad_apply (x : EuclideanSpace ℝ (Fin 2)) :
    anisoQuadGrad x = WithLp.toLp 2 ![x 0, 4 * x 1] := by rfl

/-- Non-degenerate initial point `(2, 1)` on `EuclideanSpace ℝ (Fin 2)`. -/
def anisoQuadInit : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]

/-- Definitional unfolding of `anisoQuadInit`. -/
theorem anisoQuadInit_def : anisoQuadInit = WithLp.toLp 2 ![2, 1] := by rfl

private lemma plane_norm_sq (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private lemma strongConvexOn_anisoQuad : StrongConvexOn univ (1 : ℝ) anisoQuad := by
  rw [strongConvexOn_iff_convex]
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  dsimp only
  have hx : anisoQuad x - 1 / 2 * ‖x‖ ^ 2 = 3 / 2 * (x 1) ^ 2 := by
    rw [anisoQuad_apply, plane_norm_sq]; ring
  have hy : anisoQuad y - 1 / 2 * ‖y‖ ^ 2 = 3 / 2 * (y 1) ^ 2 := by
    rw [anisoQuad_apply, plane_norm_sq]; ring
  have hxy : anisoQuad (a • x + b • y) - 1 / 2 * ‖a • x + b • y‖ ^ 2 =
      3 / 2 * (a * x 1 + b * y 1) ^ 2 := by
    rw [anisoQuad_apply, plane_norm_sq]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [hx, hy, hxy, smul_eq_mul, smul_eq_mul]
  have hdiff : a * (3 / 2 * (x 1) ^ 2) + b * (3 / 2 * (y 1) ^ 2) -
      3 / 2 * (a * x 1 + b * y 1) ^ 2 =
      3 / 2 * a * b * (x 1 - y 1) ^ 2 +
        3 / 2 * (1 - (a + b)) * (a * (x 1) ^ 2 + b * (y 1) ^ 2) := by ring
  rw [hab, sub_self, mul_zero, zero_mul, add_zero] at hdiff
  have hnn : 0 ≤ 3 / 2 * a * b * (x 1 - y 1) ^ 2 := by positivity
  linarith

private lemma hasLipschitzGrad_anisoQuad :
    TauCeti.HasLipschitzGrad (4 : ℝ) anisoQuad anisoQuadGrad := by
  refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
  · let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
    have hq0 := hasFDerivAt_half_norm_sq x
    have hq1 := ((hasFDerivAt_half_norm_sq (p1 x)).comp x p1.hasFDerivAt).const_smul (3 : ℝ)
    have hsum := hq0.add hq1
    refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ ?_)).congr_fderiv ?_
    · dsimp only [Pi.add_apply, Pi.smul_apply, Function.comp_apply, p1, EuclideanSpace.proj]
      rw [PiLp.proj_apply, anisoQuad_apply, plane_norm_sq, smul_eq_mul, Real.norm_eq_abs, sq_abs]
      ring
    · ext v
      simp only [EuclideanSpace.proj, Fin.isValue, PiLp.proj_apply, add_apply, coe_innerSL_apply,
        PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, smul_apply,
        ContinuousLinearMap.comp_apply, smul_eq_mul, anisoQuadGrad_apply, Nat.succ_eq_add_one,
        Nat.reduceAdd, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, p1]
      ring
  · refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rw [plane_norm_sq, mul_pow, plane_norm_sq]
    simp only [anisoQuadGrad_apply, PiLp.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    nlinarith [sq_nonneg (x 0 - y 0)]

private lemma isMinOn_anisoQuad_zero : IsMinOn anisoQuad univ 0 := by
  intro x _
  change anisoQuad 0 ≤ anisoQuad x
  rw [anisoQuad_apply, anisoQuad_apply]; simp only [PiLp.zero_apply]
  have hnn : 0 ≤ 1 / 2 * (x 0) ^ 2 + 2 * (x 1) ^ 2 := by positivity
  linarith

/-- Concrete two-dimensional anisotropic benchmark (`μ = 1`, `L = 4`) verifying non-vacuity of
`secantCurvature` (`secantCurvature = 5 / 2 ∈ (1, 4)`) and global `(8 / 9)^k` linear convergence of
`adGdRun` starting from an underestimated `L₀ = 1` and overestimated `μ₀ = 5`. -/
theorem anisoQuad_adGdRun_witness :
    StrongConvexOn univ (1 : ℝ) anisoQuad ∧
      TauCeti.HasLipschitzGrad (4 : ℝ) anisoQuad anisoQuadGrad ∧
      IsMinOn anisoQuad univ 0 ∧
      objGap anisoQuad 0 anisoQuadInit = 4 ∧
      secantCurvature anisoQuad anisoQuadGrad anisoQuadInit 0 = 5 / 2 ∧
      ∀ k : ℕ,
        1 ≤ (adGdRun 2 1 5 anisoQuad anisoQuadGrad anisoQuadInit k).muEst ∧
          (adGdRun 2 1 5 anisoQuad anisoQuadGrad anisoQuadInit k).cumPert ≤ 0 ∧
          objGap anisoQuad 0 (adGdRun 2 1 5 anisoQuad anisoQuadGrad anisoQuadInit k).x ≤
            (8 / 9 : ℝ) ^ k * 4 := by
  have hgap : objGap anisoQuad 0 anisoQuadInit = 4 := by
    simp only [anisoQuadInit_def, Nat.succ_eq_add_one, Nat.reduceAdd, objGap_apply,
      anisoQuad_apply, Fin.isValue, one_div, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, one_pow, mul_one, PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, add_zero, sub_zero]
    norm_num
  have hsec : secantCurvature anisoQuad anisoQuadGrad anisoQuadInit 0 = 5 / 2 := by
    have hbreg : bregmanDivergence anisoQuad anisoQuadInit 0 = 4 := by
      rw [bregmanDivergence_eq_inner (hasLipschitzGrad_anisoQuad.hasFDerivAt 0) anisoQuadInit]
      have hg0 := hasLipschitzGrad_anisoQuad.grad_eq_zero_of_isMin isMinOn_anisoQuad_zero
      rw [hg0, inner_zero_left, sub_zero]
      simpa using hgap
    have hgnorm : ‖anisoQuadGrad anisoQuadInit - anisoQuadGrad 0‖ ^ 2 = 20 := by
      rw [plane_norm_sq]
      simp only [Fin.isValue, anisoQuadInit_def, Nat.succ_eq_add_one, Nat.reduceAdd,
        anisoQuadGrad_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        mul_one, PiLp.zero_apply, mul_zero, PiLp.sub_apply, sub_zero]
      norm_num
    rw [secantCurvature_apply, hbreg, hgnorm]; norm_num
  refine ⟨strongConvexOn_anisoQuad, hasLipschitzGrad_anisoQuad, isMinOn_anisoQuad_zero, hgap,
    hsec, fun k ↦ ?_⟩
  have hconv := adGdRun_linear_convergence (L := 4) (μ := 1) (r := 2) (L₀ := 1) (μ₀ := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    strongConvexOn_anisoQuad hasLipschitzGrad_anisoQuad isMinOn_anisoQuad_zero anisoQuadInit k
  dsimp only at hconv
  refine ⟨hconv.1, hconv.2.1, ?_⟩
  have hrate : ((1 + (1 : ℝ) / (max (1 / 4) 2 * 4))⁻¹) ^ k * objGap anisoQuad 0 anisoQuadInit =
      (8 / 9 : ℝ) ^ k * 4 := by
    rw [hgap, show max ((1 : ℝ) / 4) 2 = 2 by norm_num]; norm_num
  exact hconv.2.2.1.trans (hconv.2.2.2.trans_eq hrate)

end AnisotropicQuadratic

end Papers.arxiv_2601_19013
