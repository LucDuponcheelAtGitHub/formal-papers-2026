module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zeyi Xu and Long Chen, "Adaptive Accelerated Gradient Descent Methods for Convex Optimization",
arXiv:2601.19013v2 (2026-02-08), https://arxiv.org/abs/2601.19013. Original paper copyright (c) 2026
Zeyi Xu and Long Chen, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

import Papers.arxiv_2601_19013.PerturbedDescent
import Papers.arxiv_2601_19013.AcceleratedIdentity
public import Papers.arxiv_2601_19013.OuterSchedule

/-!
# Compiling Errata Counterexamples for Adaptive Accelerated Gradient Descent

Concrete counterexamples on `EuclideanSpace ℝ (Fin 1)` for four statement discrepancies in the
compiled source of Zeyi Xu and Long Chen, *Adaptive Accelerated Gradient Descent Methods for
Convex Optimization* (`arXiv:2601.19013v2`, 2026-02-08). Each witness constructs a smooth quadratic
potential, verifies every standing hypothesis of the source statement, and proves the strict
negation of the unpatched inequality using standard Lean axioms only.

## Main declarations

- `lem_single_inner_iter_mu0_gt_eps_counterexample`: one-step witness with `μ₀ > ε` and `p₀ ≤ 0`
  (for both `R₀² = (1 - ε / μ₀) * R²` and `R₀² = R²`) where `ℰ(z₁; ε)` strictly exceeds the
  unpatched RHS using `ℰ(z₀; ε)` in place of `ℰ(z₀; μ₀)`.
- `thm_conv_convex_s0_counterexample`: `s = 0` (`k₀ = 0`) witness with `(R^2 + 1) * ε₀ < 1`
  violating the unnormalized bound for every `C > 0`.
- `thm_conv_convex_small_E0_counterexample`: `s = 1` (`k₁ = 1`) witness with `ℰ₀ ≪ R^2` and
  `m₀ = 1` violating the unnormalized bound for every `C > 0` (at both `μ₀ = ε₀` and `ε₀ / 2`).
- `unclamped_effective_radius_counterexample`: `0 < μ_k < μ` stationary witness where unclamped
  `R_k^2 = (1 - μ / μ_k) * R^2 < 0` gives `b₁ + b₂ < 0 = (1 + α) * ℰ(z₁; μ_k) - ℰ(z₀; μ_k)`.

## Source correspondence

Anchored to `arXiv:2601.19013v2` (`arXiv:2601.19013v2`, 2026-02-08):

- `appendix_AGD_identity.tex` (Lemma 4.4, lines 108–122):
  `lem_single_inner_iter_mu0_gt_eps_counterexample`.
- `section_HNAG.tex` (Theorem 3.2, lines 288–296) and
  `appendix_AGD_identity.tex` (Theorem 4.7, part 1):
  `thm_conv_convex_s0_counterexample`, `thm_conv_convex_small_E0_counterexample`.
- `section_HNAG.tex` (lines 165–167) and `appendix_AGD_identity.tex` (lines 185–187):
  `unclamped_effective_radius_counterexample`.

## Formalization Notes

All four theorems in this file are compiling witnesses documenting the source discrepancies
cataloged in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2601_19013

open Set
open scoped InnerProductSpace

/-! ### Private quadratic helpers on real inner product spaces -/

section ScaledQuadraticHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma scaledQuad_hasFDerivAt (c : ℝ) (x : E) :
    HasFDerivAt (fun z : E ↦ (c / 2) * ‖z‖ ^ 2) (innerSL ℝ (c • x)) x := by
  have h1 := (hasFDerivAt_half_norm_sq x).const_mul c
  have hfun : (fun z : E ↦ c * ((1 / 2 : ℝ) * ‖z‖ ^ 2)) = fun z : E ↦ (c / 2) * ‖z‖ ^ 2 := by
    ext z; ring
  rw [hfun] at h1
  refine h1.congr_fderiv ?_
  ext v
  simp only [smul_apply, innerSL_apply_apply, inner_smul_left, RCLike.conj_to_real, smul_eq_mul]

private lemma scaledQuad_bregmanDivergence (c : ℝ) (x y : E) :
    bregmanDivergence (fun z : E ↦ (c / 2) * ‖z‖ ^ 2) x y = (c / 2) * ‖x - y‖ ^ 2 := by
  rw [bregmanDivergence_eq_inner (scaledQuad_hasFDerivAt c y) x, norm_sub_sq_real x y,
    inner_smul_left, RCLike.conj_to_real, inner_sub_right, real_inner_self_eq_norm_sq,
    real_inner_comm y x]
  ring

private lemma scaledQuad_strongConvexOn (c : ℝ) :
    StrongConvexOn univ c (fun z : E ↦ (c / 2) * ‖z‖ ^ 2) := by
  rw [strongConvexOn_iff_tangent_le_of_hasFDerivWithinAt convex_univ
    (fun x _ ↦ (scaledQuad_hasFDerivAt c x).hasFDerivWithinAt)]
  intro x _ y _
  have hbreg := scaledQuad_bregmanDivergence c x y
  rw [bregmanDivergence_eq_inner (scaledQuad_hasFDerivAt c y) x] at hbreg
  simp only [innerSL_apply_apply]; linarith

private lemma scaledQuad_convexOn {c : ℝ} (hc : 0 ≤ c) :
    ConvexOn ℝ univ (fun z : E ↦ (c / 2) * ‖z‖ ^ 2) :=
  (scaledQuad_strongConvexOn c).convexOn fun _ ↦ by positivity

private lemma scaledQuad_hasLipschitzGrad {c L : ℝ} (hc : 0 ≤ c) (hcL : c ≤ L) :
    TauCeti.HasLipschitzGrad L (fun z : E ↦ (c / 2) * ‖z‖ ^ 2) (fun z : E ↦ c • z) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨hc.trans hcL, scaledQuad_hasFDerivAt c, fun x y ↦ ?_⟩
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg hc]
  exact mul_le_mul_of_nonneg_right hcL (norm_nonneg _)

omit [InnerProductSpace ℝ E] in
private lemma scaledQuad_isMinOn {c : ℝ} (hc : 0 ≤ c) :
    IsMinOn (fun z : E ↦ (c / 2) * ‖z‖ ^ 2) univ (0 : E) :=
  isMinOn_univ_iff.mpr fun x ↦ by
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    positivity

private lemma unitQuad_hasLipschitzGrad {L : ℝ} (hL : 1 ≤ L) :
    TauCeti.HasLipschitzGrad L (fun z : E ↦ (1 / 2) * ‖z‖ ^ 2) (fun z : E ↦ z) := by
  simpa only [one_smul] using scaledQuad_hasLipschitzGrad (E := E) zero_le_one hL

private lemma norm_single_fin1 (t : ℝ) : ‖EuclideanSpace.single (0 : Fin 1) t‖ = |t| := by
  simp [Real.norm_eq_abs]

end ScaledQuadraticHelpers

/-! ### 1. Single inner-iteration bound when `μ₀ > ε` -/

/-- Counterexample on `EuclideanSpace ℝ (Fin 1)` to writing `hnagLyapunov f xStar ε x₀ y₀`
instead of `hnagLyapunov f xStar μ₀ x₀ y₀` on the right-hand side of the single inner-iteration
contraction estimate when `μ₀ > ε`. With `f x = (1 / 2) * ‖x‖ ^ 2`, `g x = x`, `xStar = 0`,
`L = L₀ = 100`, `r = 3`, `l = 50`, `ε = 1 / 10000`, `μ₀ = 1`, `α₀ = √(μ₀ / L₀) = 1 / 10`, `R = 1`,
`x₀ = 0`, and `y₀ = EuclideanSpace.single 0 10`, all standing hypotheses hold (including `p₀ ≤ 0`
for both `R₀² = (1 - ε / μ₀) * R²` and `R₀² = R²`), yet `ℰ(z₁; ε) = 101 / 242` strictly exceeds
`((1 + √(ε / (r * L)))⁻¹) ^ 1 * ℰ(z₀; ε) + (ε / 2) * R ^ 2 ≤ 101 / 20000`. -/
theorem lem_single_inner_iter_mu0_gt_eps_counterexample :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (1 / 2) * ‖x‖ ^ 2
    let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x ↦ x
    let xStar : EuclideanSpace ℝ (Fin 1) := 0
    let L : ℝ := 100
    let r : ℝ := 3
    let ε : ℝ := 1 / 10000
    let l : ℝ := 50
    let L₀ : ℝ := 100
    let μ₀ : ℝ := 1
    let α₀ : ℝ := Real.sqrt (μ₀ / L₀)
    let R : ℝ := 1
    let x₀ : EuclideanSpace ℝ (Fin 1) := 0
    let y₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 10
    let x₁ : EuclideanSpace ℝ (Fin 1) :=
      (1 / (α₀ + 1)) • x₀ + (α₀ / (α₀ + 1)) • y₀ - (1 / (L₀ * (α₀ + 1))) • g x₀
    let y₁ : EuclideanSpace ℝ (Fin 1) :=
      (α₀ / (α₀ + 1)) • x₁ + (1 / (α₀ + 1)) • y₀ - (α₀ / (μ₀ * (α₀ + 1))) • g x₁
    let b₁ : ℝ := gdPerturbOne L₀ f g x₀ x₁
    let b₂Eff : ℝ := -(1 / (2 * L₀)) * ‖g x₀‖ ^ 2 +
      (α₀ * μ₀ / 2) * ((1 - ε / μ₀) * R ^ 2 - (1 + α₀) * ‖x₁ - y₁‖ ^ 2)
    let b₂Full : ℝ := -(1 / (2 * L₀)) * ‖g x₀‖ ^ 2 +
      (α₀ * μ₀ / 2) * (R ^ 2 - (1 + α₀) * ‖x₁ - y₁‖ ^ 2)
    let p₀Eff : ℝ := cumPerturbFrom (fun _ ↦ (1 + α₀)⁻¹) (fun _ ↦ b₁ + b₂Eff) 0 1
    let p₀Full : ℝ := cumPerturbFrom (fun _ ↦ (1 + α₀)⁻¹) (fun _ ↦ b₁ + b₂Full) 0 1
    let E : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun μ x y ↦ f x - f xStar + (μ / 2) * ‖y - xStar‖ ^ 2
    ConvexOn ℝ univ f ∧ TauCeti.HasLipschitzGrad L f g ∧ IsMinOn f univ xStar ∧
      (0 < ε ∧ ε < l ∧ l < L ∧ l ≤ L₀ ∧ L₀ ≤ r * L ∧ ε < μ₀) ∧
      (‖x₀ - xStar‖ ≤ R ∧ ‖x₁ - xStar‖ ≤ R) ∧
      (b₁ ≤ 0 ∧ b₂Eff ≤ 0 ∧ b₂Full ≤ 0 ∧ p₀Eff ≤ 0 ∧ p₀Full ≤ 0) ∧
      ((1 + Real.sqrt (ε / (r * L)))⁻¹) ^ 1 * E ε x₀ y₀ + (ε / 2) * R ^ 2 < E ε x₁ y₁ := by
  intro f g xStar L r ε l L₀ μ₀ α₀ R x₀ y₀ x₁ y₁ b₁ b₂Eff b₂Full p₀Eff p₀Full E
  have hx₁_imex : x₁ = hnagStepX α₀ L₀ g x₀ y₀ := by rw [hnagStepX_apply]
  have hy₁_imex : y₁ = hnagStepY α₀ μ₀ g x₁ y₀ := by rw [hnagStepY_apply]
  have hE_eq : ∀ μ x y, E μ x y = hnagLyapunov f xStar μ x y := fun _ _ _ ↦ by
    rw [hnagLyapunov_apply]
  have hα₀ : α₀ = 1 / 10 := by
    dsimp only [α₀, μ₀, L₀]
    rw [show (1 : ℝ) / 100 = (1 / 10 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hy₀_norm : ‖y₀‖ = 10 := by dsimp only [y₀]; rw [norm_single_fin1]; norm_num
  have hx₁_eq : x₁ = (1 / 11 : ℝ) • y₀ := by
    rw [hx₁_imex]; dsimp only [g, x₀, L₀]
    rw [hnagStepX_apply, hα₀, smul_zero, zero_add, smul_zero, sub_zero]; congr 1; norm_num
  have hy₁_eq : y₁ = (10 / 11 : ℝ) • y₀ := by
    rw [hy₁_imex]; dsimp only [g, μ₀]
    rw [hnagStepY_apply, hα₀, show (1 / 10 : ℝ) / (1 / 10 + 1) = 1 / 11 by norm_num,
      show (1 : ℝ) / (1 / 10 + 1) = 10 / 11 by norm_num,
      show (1 / 10 : ℝ) / (1 * (1 / 10 + 1)) = 1 / 11 by norm_num]
    abel
  have hx₁_norm : ‖x₁‖ = 10 / 11 := by
    rw [hx₁_eq, norm_smul, hy₀_norm, Real.norm_of_nonneg (by norm_num)]; norm_num
  have hy₁_norm : ‖y₁‖ = 100 / 11 := by
    rw [hy₁_eq, norm_smul, hy₀_norm, Real.norm_of_nonneg (by norm_num)]; norm_num
  have hdiff_norm : ‖x₁ - y₁‖ = 90 / 11 := by
    rw [hx₁_eq, hy₁_eq, ← sub_smul, norm_smul, hy₀_norm, Real.norm_eq_abs]; norm_num
  have hb₁ : b₁ ≤ 0 := by
    dsimp only [b₁, f, g, L₀, x₀]
    rw [gdPerturbOne_apply, scaledQuad_bregmanDivergence, sub_zero, zero_sub, norm_neg, hx₁_norm]
    norm_num
  have hb₂Full : b₂Full ≤ 0 := by
    dsimp only [b₂Full, g, L₀, x₀, μ₀, R]; rw [hα₀, hdiff_norm, norm_zero]; norm_num
  have hb₂Eff : b₂Eff ≤ 0 := by
    dsimp only [b₂Eff, g, L₀, x₀, μ₀, ε, R]; rw [hα₀, hdiff_norm, norm_zero]; norm_num
  have hinv_nn : 0 ≤ (1 + α₀)⁻¹ := by rw [hα₀]; positivity
  have hp₀Eff : p₀Eff ≤ 0 := by
    dsimp only [p₀Eff]; rw [cumPerturbFrom_succ, cumPerturbFrom_zero, zero_add]
    exact mul_nonpos_of_nonneg_of_nonpos hinv_nn (by linarith)
  have hp₀Full : p₀Full ≤ 0 := by
    dsimp only [p₀Full]; rw [cumPerturbFrom_succ, cumPerturbFrom_zero, zero_add]
    exact mul_nonpos_of_nonneg_of_nonpos hinv_nn (by linarith)
  have hE₀ : E ε x₀ y₀ = 1 / 200 := by
    rw [hE_eq]; dsimp only [f, xStar, ε, x₀]
    rw [hnagLyapunov_apply, sub_zero, hy₀_norm, norm_zero]; norm_num
  have hE₁ : E ε x₁ y₁ = 101 / 242 := by
    rw [hE_eq]; dsimp only [f, xStar, ε]
    rw [hnagLyapunov_apply, sub_zero, hx₁_norm, hy₁_norm, norm_zero]; norm_num
  have hrate_le : ((1 + Real.sqrt (ε / (r * L)))⁻¹) ^ 1 ≤ 1 := by
    rw [pow_one]; exact inv_le_one_of_one_le₀ (by linarith [Real.sqrt_nonneg (ε / (r * L))])
  refine ⟨scaledQuad_convexOn zero_le_one, unitQuad_hasLipschitzGrad (by norm_num [L]),
    scaledQuad_isMinOn zero_le_one, by dsimp only [ε, l, L, L₀, r, μ₀]; norm_num,
    by dsimp only [x₀, xStar, R]; rw [sub_zero, norm_zero, sub_zero, hx₁_norm]; norm_num,
    ⟨hb₁, hb₂Eff, hb₂Full, hp₀Eff, hp₀Full⟩, ?_⟩
  rw [hE₀, hE₁]
  have hmul := mul_le_mul_of_nonneg_right hrate_le (by norm_num : (0 : ℝ) ≤ 1 / 200)
  dsimp only [ε, R] at hmul ⊢
  linarith

/-! ### 2. Unnormalized `s = 0` bound when `(R^2 + 1) * ε₀ < 1` -/

/-- Counterexample on `EuclideanSpace ℝ (Fin 1)` to the unnormalized `s = 0` (`k₀ = 0`) convex
convergence bound when `(R^2 + 1) * ε₀ < 1`. With `f x = (1 / 2) * ‖x‖ ^ 2`, `g x = x`,
`xStar = 0`, `R = 1`, `ε₀ = 1 / 4`, `μ₀ = ε₀`, and `x₀ = y₀ = EuclideanSpace.single 0 1`, all
standing hypotheses hold and `0 < ℰ(z₀; μ₀) = 5 / 8`, while
`(R ^ 2 + 1) / (C * 0 + (Real.sqrt ε₀)⁻¹) ^ 2 = 1 / 2 < 1 = ℰ(z₀; μ₀) / ℰ(z₀; μ₀)` for every
`C > 0`. -/
theorem thm_conv_convex_s0_counterexample :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (1 / 2) * ‖x‖ ^ 2
    let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x ↦ x
    let xStar : EuclideanSpace ℝ (Fin 1) := 0
    let R : ℝ := 1
    let ε₀ : ℝ := 1 / 4
    let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let y₀ : EuclideanSpace ℝ (Fin 1) := x₀
    let μ₀ : ℝ := ε₀
    let E : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun μ x y ↦ f x - f xStar + (μ / 2) * ‖y - xStar‖ ^ 2
    ConvexOn ℝ univ f ∧ TauCeti.HasLipschitzGrad 1 f g ∧ IsMinOn f univ xStar ∧
      0 < E μ₀ x₀ y₀ ∧ ‖x₀ - xStar‖ ≤ R ∧
      ∀ C : ℝ, 0 < C →
        (R ^ 2 + 1) / (C * (0 : ℝ) + (Real.sqrt ε₀)⁻¹) ^ 2 < E μ₀ x₀ y₀ / E μ₀ x₀ y₀ := by
  intro f g xStar R ε₀ x₀ y₀ μ₀ E
  have hE_eq : ∀ μ x y, E μ x y = hnagLyapunov f xStar μ x y := fun _ _ _ ↦ by
    rw [hnagLyapunov_apply]
  have hx₀_norm : ‖x₀‖ = 1 := by dsimp only [x₀]; rw [norm_single_fin1]; norm_num
  have hE₀ : E μ₀ x₀ y₀ = 5 / 8 := by
    rw [hE_eq]; dsimp only [f, xStar, μ₀, ε₀, y₀]
    rw [hnagLyapunov_apply, sub_zero, hx₀_norm, norm_zero]; norm_num
  have hsqrt : Real.sqrt ε₀ = 1 / 2 := by
    dsimp only [ε₀]
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨scaledQuad_convexOn zero_le_one, unitQuad_hasLipschitzGrad le_rfl,
    scaledQuad_isMinOn zero_le_one, by rw [hE₀]; norm_num,
    by dsimp only [xStar, R]; rw [sub_zero, hx₀_norm], fun C _ ↦ ?_⟩
  rw [hE₀, hsqrt]; dsimp only [R]; norm_num

/-! ### 3. Unnormalized `s = 1` bound when `ℰ₀ ≪ R^2` and `m₀ = 1` -/

/-- Concrete counterexample on `EuclideanSpace ℝ (Fin 1)` to the unnormalized `s = 1` (`k₁ = 1`)
convex convergence bound when `ℰ₀ ≪ R^2` and the initial stage budget `m₀ = 1` is not
lower-bounded. With `f x = (1 / 20000) * ‖x‖ ^ 2`, `g x = (1 / 10000) • x`, `xStar = 0`,
`L = R = ε₀ = L₀ = μ₀ = 1`, `α₀ = √(μ₀ / L₀) = 1`, `x₀ = EuclideanSpace.single 0 1`, and
`y₀ = 0`, all standing hypotheses hold (including `b₁ ≤ 0`, `b₂ ≤ 0` at
`R₀² = (1 - ε₀ / μ₀) * R² = 0`, and `p₀ ≤ 0`), yet for every `C > 0` both `ℰ(z₁; μ₀) / ℰ(z₀; μ₀)`
and `ℰ(z₁; ε₀ / 2) / ℰ(z₀; μ₀)` strictly exceed `(R ^ 2 + 1) / (C * 1 + (Real.sqrt ε₀)⁻¹) ^ 2`. -/
theorem thm_conv_convex_small_E0_counterexample :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (1 / 20000 : ℝ) * ‖x‖ ^ 2
    let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x ↦ (1 / 10000 : ℝ) • x
    let xStar : EuclideanSpace ℝ (Fin 1) := 0
    let L : ℝ := 1
    let R : ℝ := 1
    let ε₀ : ℝ := 1
    let L₀ : ℝ := 1
    let μ₀ : ℝ := 1
    let α₀ : ℝ := Real.sqrt (μ₀ / L₀)
    let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let y₀ : EuclideanSpace ℝ (Fin 1) := 0
    let x₁ : EuclideanSpace ℝ (Fin 1) :=
      (1 / (α₀ + 1)) • x₀ + (α₀ / (α₀ + 1)) • y₀ - (1 / (L₀ * (α₀ + 1))) • g x₀
    let y₁ : EuclideanSpace ℝ (Fin 1) :=
      (α₀ / (α₀ + 1)) • x₁ + (1 / (α₀ + 1)) • y₀ - (α₀ / (μ₀ * (α₀ + 1))) • g x₁
    let b₁ : ℝ := gdPerturbOne L₀ f g x₀ x₁
    let b₂ : ℝ := -(1 / (2 * L₀)) * ‖g x₀‖ ^ 2 +
      (α₀ * μ₀ / 2) * ((1 - ε₀ / μ₀) * R ^ 2 - (1 + α₀) * ‖x₁ - y₁‖ ^ 2)
    let p₀ : ℝ := cumPerturbFrom (fun _ ↦ (1 + α₀)⁻¹) (fun _ ↦ b₁ + b₂) 0 1
    let E : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun μ x y ↦ f x - f xStar + (μ / 2) * ‖y - xStar‖ ^ 2
    ConvexOn ℝ univ f ∧ TauCeti.HasLipschitzGrad L f g ∧ IsMinOn f univ xStar ∧
      (‖x₀ - xStar‖ ≤ R ∧ ‖x₁ - xStar‖ ≤ R) ∧
      (b₁ ≤ 0 ∧ b₂ ≤ 0 ∧ p₀ ≤ 0) ∧
      0 < E μ₀ x₀ y₀ ∧
      (∀ C : ℝ, 0 < C → (R ^ 2 + 1) / (C * (1 : ℝ) + (Real.sqrt ε₀)⁻¹) ^ 2 <
        E μ₀ x₁ y₁ / E μ₀ x₀ y₀) ∧
      (∀ C : ℝ, 0 < C → (R ^ 2 + 1) / (C * (1 : ℝ) + (Real.sqrt ε₀)⁻¹) ^ 2 <
        E (stageEps ε₀ 1) x₁ y₁ / E μ₀ x₀ y₀) := by
  intro f g xStar L R ε₀ L₀ μ₀ α₀ x₀ y₀ x₁ y₁ b₁ b₂ p₀ E
  have hx₁_imex : x₁ = hnagStepX α₀ L₀ g x₀ y₀ := by rw [hnagStepX_apply]
  have hy₁_imex : y₁ = hnagStepY α₀ μ₀ g x₁ y₀ := by rw [hnagStepY_apply]
  have hE_eq : ∀ μ x y, E μ x y = hnagLyapunov f xStar μ x y := fun _ _ _ ↦ by
    rw [hnagLyapunov_apply]
  have hf_eq : f = fun z : EuclideanSpace ℝ (Fin 1) ↦ ((1 / 10000 : ℝ) / 2) * ‖z‖ ^ 2 := by
    ext z; dsimp only [f]; norm_num
  have hconv : ConvexOn ℝ univ f := hf_eq ▸ scaledQuad_convexOn (by norm_num)
  have hsm : TauCeti.HasLipschitzGrad L f g :=
    hf_eq ▸ scaledQuad_hasLipschitzGrad (by norm_num) (by norm_num [L])
  have hα₀ : α₀ = 1 := by dsimp only [α₀, μ₀, L₀]; norm_num
  have hx₀_norm : ‖x₀‖ = 1 := by dsimp only [x₀]; rw [norm_single_fin1]; norm_num
  have hx₁_eq : x₁ = (9999 / 20000 : ℝ) • x₀ := by
    rw [hx₁_imex]; dsimp only [g, L₀, y₀]
    rw [hnagStepX_apply, hα₀, smul_zero, add_zero, smul_smul, ← sub_smul]; congr 1; norm_num
  have hy₁_eq : y₁ = ((9999 / 20000 : ℝ) ^ 2) • x₀ := by
    rw [hy₁_imex]; dsimp only [g, μ₀, y₀]
    rw [hnagStepY_apply, hα₀, smul_zero, add_zero, smul_smul, ← sub_smul, hx₁_eq, smul_smul]
    congr 1; norm_num
  have hx₁_norm : ‖x₁‖ = 9999 / 20000 := by
    rw [hx₁_eq, norm_smul, hx₀_norm, Real.norm_of_nonneg (by norm_num)]; norm_num
  have hy₁_norm : ‖y₁‖ = (9999 / 20000 : ℝ) ^ 2 := by
    rw [hy₁_eq, norm_smul, hx₀_norm, Real.norm_of_nonneg (by norm_num)]; norm_num
  have hb₁ : b₁ ≤ 0 := by
    have hcoco := div_two_mul_norm_grad_sub_sq_le_bregmanDivergence_of_le (L := L) (L_k := L₀)
      (by norm_num [L]) hconv hsm (by norm_num [L, L₀]) x₀ x₁
    dsimp only [b₁]; rw [gdPerturbOne_apply]; linarith
  have hb₂ : b₂ ≤ 0 := by
    dsimp only [b₂, L₀, μ₀, ε₀, R]; rw [hα₀]
    have h1 : 0 ≤ 1 / (2 * (1 : ℝ)) * ‖g x₀‖ ^ 2 := by positivity
    have h2 : 0 ≤ (1 * 1 / 2 : ℝ) * ((1 + 1) * ‖x₁ - y₁‖ ^ 2) := by positivity
    linarith
  have hp₀ : p₀ ≤ 0 := by
    dsimp only [p₀]; rw [cumPerturbFrom_succ, cumPerturbFrom_zero, zero_add]
    exact mul_nonpos_of_nonneg_of_nonpos (by rw [hα₀]; positivity) (by linarith)
  have hE₀ : E μ₀ x₀ y₀ = 1 / 20000 := by
    rw [hE_eq]; dsimp only [f, xStar, μ₀, y₀]
    rw [hnagLyapunov_apply, sub_zero, hx₀_norm, norm_zero]; norm_num
  have hE₁_ge : (1 / 50 : ℝ) ≤ E μ₀ x₁ y₁ := by
    rw [hE_eq]; dsimp only [f, xStar, μ₀]
    rw [hnagLyapunov_apply, sub_zero, hx₁_norm, hy₁_norm, norm_zero]; norm_num
  have hE₁_half_ge : (1 / 100 : ℝ) ≤ E (stageEps ε₀ 1) x₁ y₁ := by
    have heps1 : stageEps ε₀ 1 = 1 / 2 := by rw [stageEps_succ, stageEps_zero]
    rw [hE_eq, heps1]; dsimp only [f, xStar]
    rw [hnagLyapunov_apply, sub_zero, hx₁_norm, hy₁_norm, norm_zero]; norm_num
  have hrhs_lt_two : ∀ C : ℝ, 0 < C → (R ^ 2 + 1) / (C * (1 : ℝ) + (Real.sqrt ε₀)⁻¹) ^ 2 < 2 := by
    intro C hC; dsimp only [R, ε₀]
    rw [Real.sqrt_one, inv_one, mul_one, div_lt_iff₀ (by positivity)]
    nlinarith
  refine ⟨hconv, hsm, hf_eq ▸ scaledQuad_isMinOn (by norm_num),
    by dsimp only [xStar, R]; rw [sub_zero, hx₀_norm, sub_zero, hx₁_norm]; norm_num,
    ⟨hb₁, hb₂, hp₀⟩, by rw [hE₀]; norm_num, ?_, ?_⟩
  · intro C hC; have h1 := hrhs_lt_two C hC; rw [hE₀]; linarith
  · intro C hC; have h1 := hrhs_lt_two C hC; rw [hE₀]; linarith

/-! ### 4. Unclamped negative effective radius `R_k^2 = (1 - μ / μ_k) * R^2` when `0 < μ_k < μ` -/

/-- Counterexample on `EuclideanSpace ℝ (Fin 1)` to leaving the effective radius squared
`R_k^2 = (1 - μ / μ_k) * R^2` unclamped when `0 < μ_k < μ`. With `f x = (1 / 2) * ‖x‖ ^ 2`,
`g x = x`, `xStar = 0`, `μ = L = R = L_k = 1`, `μ_k = 1 / 2`, `α = √(μ_k / L_k)`, and
`x₀ = y₀ = 0`, `f` is `μ`-strongly convex, `L`-smooth, and minimized at `xStar`, the iterates
remain at `x₁ = y₁ = 0` with `‖x₁ - xStar‖ ≤ R`, and the Lyapunov step difference vanishes, yet
the unclamped perturbation sum `b₁ + b₂ = -α / 4 < 0` strictly violates `lhs ≤ b₁ + b₂`. -/
theorem unclamped_effective_radius_counterexample :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (1 / 2) * ‖x‖ ^ 2
    let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x ↦ x
    let xStar : EuclideanSpace ℝ (Fin 1) := 0
    let μ : ℝ := 1
    let L : ℝ := 1
    let R : ℝ := 1
    let μ_k : ℝ := 1 / 2
    let L_k : ℝ := 1
    let α : ℝ := Real.sqrt (μ_k / L_k)
    let x₀ : EuclideanSpace ℝ (Fin 1) := 0
    let y₀ : EuclideanSpace ℝ (Fin 1) := 0
    let x₁ : EuclideanSpace ℝ (Fin 1) :=
      (1 / (α + 1)) • x₀ + (α / (α + 1)) • y₀ - (1 / (L_k * (α + 1))) • g x₀
    let y₁ : EuclideanSpace ℝ (Fin 1) :=
      (α / (α + 1)) • x₁ + (1 / (α + 1)) • y₀ - (α / (μ_k * (α + 1))) • g x₁
    let R_k_sq : ℝ := (1 - μ / μ_k) * R ^ 2
    let b₁ : ℝ := gdPerturbOne L_k f g x₀ x₁
    let b₂ : ℝ := -(1 / (2 * L_k)) * ‖g x₀‖ ^ 2 +
      (α * μ_k / 2) * (R_k_sq - (1 + α) * ‖x₁ - y₁‖ ^ 2)
    let E : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun μ' x y ↦ f x - f xStar + (μ' / 2) * ‖y - xStar‖ ^ 2
    let lhs : ℝ := (1 + α) * E μ_k x₁ y₁ - E μ_k x₀ y₀
    StrongConvexOn univ μ f ∧ TauCeti.HasLipschitzGrad L f g ∧ IsMinOn f univ xStar ∧
      (0 < μ_k ∧ μ_k < μ) ∧ (‖x₀ - xStar‖ ≤ R ∧ ‖x₁ - xStar‖ ≤ R) ∧
      (x₁ = 0 ∧ y₁ = 0) ∧ (R_k_sq < 0 ∧ b₁ + b₂ < 0 ∧ lhs = 0 ∧ b₁ + b₂ < lhs) := by
  intro f g xStar μ L R μ_k L_k α x₀ y₀ x₁ y₁ R_k_sq b₁ b₂ E lhs
  have hx₁_imex : x₁ = hnagStepX α L_k g x₀ y₀ := by rw [hnagStepX_apply]
  have hy₁_imex : y₁ = hnagStepY α μ_k g x₁ y₀ := by rw [hnagStepY_apply]
  have hE_eq : ∀ μ' x y, E μ' x y = hnagLyapunov f xStar μ' x y := fun _ _ _ ↦ by
    rw [hnagLyapunov_apply]
  have hα_pos : 0 < α := by dsimp only [α, μ_k, L_k]; positivity
  have hx₁ : x₁ = 0 := by rw [hx₁_imex]; dsimp only [g, x₀, y₀]; rw [hnagStepX_apply]; simp
  have hy₁ : y₁ = 0 := by rw [hy₁_imex]; dsimp only [g, y₀]; rw [hnagStepY_apply, hx₁]; simp
  have hRk : R_k_sq = -1 := by dsimp only [R_k_sq, μ, μ_k, R]; norm_num
  have hb₁ : b₁ = 0 := by
    dsimp only [b₁, f, g, x₀]; rw [gdPerturbOne_apply, hx₁, scaledQuad_bregmanDivergence]; simp
  have hb₂ : b₂ = -(α / 4) := by
    dsimp only [b₂, g, L_k, x₀, μ_k]; rw [hRk, hx₁, hy₁]; simp; ring
  have hlhs : lhs = 0 := by
    dsimp only [lhs]; rw [hE_eq, hE_eq]; dsimp only [f, xStar, x₀, y₀]
    rw [hx₁, hy₁, hnagLyapunov_apply]; simp
  have hsum_neg : b₁ + b₂ < 0 := by rw [hb₁, hb₂]; linarith
  exact ⟨scaledQuad_strongConvexOn 1, unitQuad_hasLipschitzGrad le_rfl,
    scaledQuad_isMinOn zero_le_one, by dsimp only [μ_k, μ]; norm_num,
    by dsimp only [x₀, xStar, R]; rw [hx₁]; norm_num, ⟨hx₁, hy₁⟩,
    ⟨by linarith, hsum_neg, hlhs, by linarith⟩⟩

end Papers.arxiv_2601_19013
