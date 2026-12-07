module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Fasano, C. Piermarini, M. Roma,
   "Benchmarking Optimization Algorithms with Quality Profiles and Test Set Profiles",
   arXiv:2607.16798, https://arxiv.org/abs/2607.16798. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.QualityProfile
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Quality Profiles for Derivative-Free Optimization

Formalization of Section 3 of Fasano, Piermarini, and Roma (`arXiv:2607.16798`): simplex
geometry, simplex gradients, exact affine recovery, quadratic and linear error bounds under
Lipschitz gradients, the Armijo-type sufficient decrease condition, telescoping iteration bounds,
uniform per-iteration function-evaluation budget bounds, and monotonicity of budget-indexed
quality profiles.

## Main declarations

- Simplex geometry & simplex gradient: `Papers.arxiv_2607_16798.simplexEdgeMatrix`,
  `Papers.arxiv_2607_16798.simplexRadius`, `Papers.arxiv_2607_16798.simplexGradient`.
- Error bounds: `Papers.arxiv_2607_16798.simplexGradient_linear`,
  `Papers.arxiv_2607_16798.norm_gradient_sub_simplexGradient_le`,
  `Papers.arxiv_2607_16798.norm_gradient_sub_simplexGradient_le_linear`.
- Armijo-type decrease & telescoping: `Papers.arxiv_2607_16798.ArmijoSimplexDecrease`,
  `Papers.arxiv_2607_16798.ArmijoSimplexDecrease.obj_le`,
  `Papers.arxiv_2607_16798.ArmijoSimplexDecrease.obj_lt`,
  `Papers.arxiv_2607_16798.armijoSimplexDecrease_telescope`,
  `Papers.arxiv_2607_16798.armijoSimplexDecrease_min_sq_le`.
- Evaluation budget & monotone quality profiles:
  `Papers.arxiv_2607_16798.budgetIterations`,
  `Papers.arxiv_2607_16798.budgetIterations_mono`,
  `Papers.arxiv_2607_16798.budgetIterations_mul_le`,
  `Papers.arxiv_2607_16798.budgetQualityProfile_mono`,
  `Papers.arxiv_2607_16798.simplexGradient_fin2_witness`.

## Source correspondence

Formalizes Section 3, including the simplex
gradient definition, the Conn--Scheinberg--Vicente Lipschitz gradient approximation bound, the
Armijo-type sufficient decrease condition Eq. (3.2), the uniform per-iteration
evaluation bound Eq. (3.3), and the budget monotonicity discussed in Section 3.1.

## Formalization Notes

In Section 3 (around Eq. (3.3)), the source writes $f(x_0) < f(x_1) < \cdots$ for a minimization
method satisfying the Armijo sufficient decrease condition; for $\eta, \alpha_k > 0$ and
$\nabla_s f(x_k) \neq 0$, Eq. (3.2) yields strict descent $f(x_{k+1}) < f(x_k)$ (formalized in
`Papers.arxiv_2607_16798.ArmijoSimplexDecrease.obj_lt`).
-/

public section

namespace Papers.arxiv_2607_16798

open Optimization
open scoped Matrix

/-! ### Section 3.1: Simplex Geometry, Simplex Gradient & Error Bounds -/

section SimplexGradient

/-- The `n × n` matrix `[y_0 - y₀  ⋯  y_{n-1} - y₀]` whose columns are the simplex edge
vectors `y j - y₀` in `EuclideanSpace ℝ (Fin n)`. -/
def simplexEdgeMatrix {n : ℕ} (y₀ : EuclideanSpace ℝ (Fin n))
    (y : Fin n → EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ (y j - y₀).ofLp i

theorem simplexEdgeMatrix_def {n : ℕ} (y₀ : EuclideanSpace ℝ (Fin n))
    (y : Fin n → EuclideanSpace ℝ (Fin n)) :
    simplexEdgeMatrix y₀ y = Matrix.of fun i j ↦ (y j - y₀).ofLp i := by
  unfold simplexEdgeMatrix; rfl

@[simp] theorem simplexEdgeMatrix_apply {n : ℕ} (y₀ : EuclideanSpace ℝ (Fin n))
    (y : Fin n → EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    simplexEdgeMatrix y₀ y i j = (y j - y₀).ofLp i := by
  unfold simplexEdgeMatrix; rfl

/-- The simplex radius `Δ = max_{0 ≤ j < n} ‖y j - y₀‖₂` (defined as `0` when `n = 0`). -/
noncomputable def simplexRadius {n : ℕ} (y₀ : EuclideanSpace ℝ (Fin n))
    (y : Fin n → EuclideanSpace ℝ (Fin n)) : ℝ :=
  if h : 0 < n then
    Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun j ↦ ‖y j - y₀‖)
  else 0

theorem simplexRadius_def {n : ℕ} (y₀ : EuclideanSpace ℝ (Fin n))
    (y : Fin n → EuclideanSpace ℝ (Fin n)) :
    simplexRadius y₀ y =
      if h : 0 < n then
        Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun j ↦ ‖y j - y₀‖)
      else 0 := by
  unfold simplexRadius; rfl

@[simp] theorem simplexRadius_zero (y₀ : EuclideanSpace ℝ (Fin 0))
    (y : Fin 0 → EuclideanSpace ℝ (Fin 0)) :
    simplexRadius y₀ y = 0 := by
  rw [simplexRadius_def]
  simp

theorem simplexRadius_nonneg {n : ℕ} (y₀ : EuclideanSpace ℝ (Fin n))
    (y : Fin n → EuclideanSpace ℝ (Fin n)) :
    0 ≤ simplexRadius y₀ y := by
  rw [simplexRadius_def]
  split_ifs with h
  · exact le_trans (norm_nonneg _) (Finset.le_sup' (fun j ↦ ‖y j - y₀‖) (Finset.mem_univ ⟨0, h⟩))
  · exact le_rfl

theorem norm_sub_le_simplexRadius {n : ℕ} (y₀ : EuclideanSpace ℝ (Fin n))
    (y : Fin n → EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    ‖y j - y₀‖ ≤ simplexRadius y₀ y := by
  have hn : 0 < n := j.pos
  rw [simplexRadius_def, dite_eq_left hn]
  exact Finset.le_sup' (fun k ↦ ‖y k - y₀‖) (Finset.mem_univ j)

theorem exists_norm_sub_eq_simplexRadius {n : ℕ} (hn : 0 < n) (y₀ : EuclideanSpace ℝ (Fin n))
    (y : Fin n → EuclideanSpace ℝ (Fin n)) :
    ∃ j : Fin n, ‖y j - y₀‖ = simplexRadius y₀ y := by
  rw [simplexRadius_def, dite_eq_left hn]
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup'
    (⟨⟨0, hn⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin n)).Nonempty)
    (fun k ↦ ‖y k - y₀‖)
  exact ⟨j, hj.symm⟩

/-- The simplex gradient `∇_s f(y₀) = [y_0 - y₀  ⋯  y_{n-1} - y₀]⁻ᵀ [f(y_j) - f(y₀)]_{j=0}^{n-1}`
in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def simplexGradient {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (y₀ : EuclideanSpace ℝ (Fin n)) (y : Fin n → EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 ((simplexEdgeMatrix y₀ y)ᵀ⁻¹.mulVec (fun j ↦ f (y j) - f y₀))

theorem simplexGradient_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (y₀ : EuclideanSpace ℝ (Fin n)) (y : Fin n → EuclideanSpace ℝ (Fin n)) :
    simplexGradient f y₀ y =
      WithLp.toLp 2 ((simplexEdgeMatrix y₀ y)ᵀ⁻¹.mulVec (fun j ↦ f (y j) - f y₀)) := by
  unfold simplexGradient; rfl

@[simp] theorem simplexGradient_ofLp {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (y₀ : EuclideanSpace ℝ (Fin n)) (y : Fin n → EuclideanSpace ℝ (Fin n)) :
    (simplexGradient f y₀ y).ofLp =
      (simplexEdgeMatrix y₀ y)ᵀ⁻¹.mulVec (fun j ↦ f (y j) - f y₀) := by
  unfold simplexGradient; rfl

private lemma edgeMatrix_transpose_mulVec_ofLp {n : ℕ} (y₀ : EuclideanSpace ℝ (Fin n))
    (y : Fin n → EuclideanSpace ℝ (Fin n)) (g : EuclideanSpace ℝ (Fin n)) :
    (simplexEdgeMatrix y₀ y)ᵀ.mulVec g.ofLp = fun j ↦ inner ℝ g (y j - y₀) := by
  ext j
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, simplexEdgeMatrix_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial]

private lemma nonsing_inv_transpose_mulVec_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hdet : IsUnit A.det) (v : Fin n → ℝ) :
    Aᵀ⁻¹.mulVec (Aᵀ.mulVec v) = v := by
  have hdetT : IsUnit Aᵀ.det := by simpa using hdet
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetT, Matrix.one_mulVec]

/-- Exact affine recovery: on any affine function `x ↦ c + ⟪g, x⟫`, the simplex gradient
recovers `g` identically whenever the simplex edge matrix is nonsingular. -/
theorem simplexGradient_linear {n : ℕ} (c : ℝ) (g : EuclideanSpace ℝ (Fin n))
    (y₀ : EuclideanSpace ℝ (Fin n)) (y : Fin n → EuclideanSpace ℝ (Fin n))
    (hdet : IsUnit (simplexEdgeMatrix y₀ y).det) :
    simplexGradient (fun x ↦ c + inner ℝ g x) y₀ y = g := by
  ext i
  have hdiff : (fun j : Fin n ↦ (c + inner ℝ g (y j)) - (c + inner ℝ g y₀)) =
      fun j ↦ inner ℝ g (y j - y₀) := by
    ext j
    rw [inner_sub_right]
    ring
  simp only [simplexGradient_ofLp, hdiff, ← edgeMatrix_transpose_mulVec_ofLp y₀ y g,
    nonsing_inv_transpose_mulVec_transpose _ hdet]

private lemma norm_sub_sub_fderiv_le_half_mul_sq {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {y₀ x : EuclideanSpace ℝ (Fin n)} {Δ L : ℝ}
    (hx : x ∈ Metric.closedBall y₀ Δ)
    (hf : ∀ z ∈ Metric.closedBall y₀ Δ, DifferentiableAt ℝ f z)
    (hL : ∀ u ∈ Metric.closedBall y₀ Δ, ∀ v ∈ Metric.closedBall y₀ Δ,
      ‖fderiv ℝ f u - fderiv ℝ f v‖ ≤ L * ‖u - v‖) :
    ‖f x - f y₀ - fderiv ℝ f y₀ (x - y₀)‖ ≤ (L / 2) * ‖x - y₀‖ ^ 2 := by
  set v := x - y₀
  have hv_le : ‖v‖ ≤ Δ := by simpa [v, dist_eq_norm] using hx
  have hΔ0 : 0 ≤ Δ := le_trans (norm_nonneg _) hv_le
  have hy₀_mem : y₀ ∈ Metric.closedBall y₀ Δ := by simp [hΔ0]
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ y₀ + t • v
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Metric.closedBall y₀ Δ := by
    intro t ht
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsub : γ t - y₀ = t • v := add_sub_cancel_left y₀ (t • v)
    rw [hsub, norm_smul, Real.norm_of_nonneg ht.1]
    calc t * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
      _ = ‖v‖ := one_mul _
      _ ≤ Δ := hv_le
  let g : ℝ → ℝ := fun t ↦ f (γ t) - t • fderiv ℝ f y₀ v
  let g' : ℝ → ℝ := fun t ↦ fderiv ℝ f (γ t) v - fderiv ℝ f y₀ v
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt g (g' t) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hγt : HasDerivAt γ v t := by
      simpa [γ] using ((hasDerivAt_id t).smul_const v).const_add y₀
    have hft : HasDerivAt (fun s ↦ f (γ s)) (fderiv ℝ f (γ t) v) t := by
      convert ((hf (γ t) (hγ_mem t ht)).hasFDerivAt.comp t hγt.hasFDerivAt).hasDerivAt using 1
      · rfl
      · simp
    have hlin : HasDerivAt (fun s : ℝ ↦ s • fderiv ℝ f y₀ v) (fderiv ℝ f y₀ v) t := by
      simpa using (hasDerivAt_id t).smul_const (fderiv ℝ f y₀ v)
    exact hft.sub hlin
  have hcont_fderiv : ContinuousOn (fderiv ℝ f) (Metric.closedBall y₀ Δ) := by
    intro u hu
    refine Metric.continuousWithinAt_iff.2 fun ε hε ↦ ?_
    refine ⟨ε / (max L 1), div_pos hε (by positivity), fun w hw hdist ↦ ?_⟩
    rw [dist_eq_norm] at hdist ⊢
    calc ‖fderiv ℝ f w - fderiv ℝ f u‖
        ≤ L * ‖w - u‖ := hL w hw u hu
      _ ≤ max L 1 * ‖w - u‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      _ < max L 1 * (ε / max L 1) := mul_lt_mul_of_pos_left hdist (by positivity)
      _ = ε := mul_div_cancel₀ _ (by positivity)
  have hcont_g' : IntervalIntegrable g' MeasureTheory.volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le zero_le_one]
    have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
    have hcomp : ContinuousOn (fun t ↦ fderiv ℝ f (γ t)) (Set.Icc 0 1) :=
      hcont_fderiv.comp hγ_cont.continuousOn hγ_mem
    exact (hcomp.clm_apply continuousOn_const).sub continuousOn_const
  have hftc : ∫ t in (0 : ℝ)..1, g' t = g 1 - g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_g'
  have hg_sub : g 1 - g 0 = f x - f y₀ - fderiv ℝ f y₀ v := by
    simp only [g, γ, v, one_smul, zero_smul, add_sub_cancel, add_zero, sub_zero]
    ring
  have hbound : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ‖g' t‖ ≤ (L * ‖v‖ ^ 2) * t := by
    intro t ht
    have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    have hsub_op : g' t = (fderiv ℝ f (γ t) - fderiv ℝ f y₀) v := by simp [g']
    rw [hsub_op]
    have hγ_sub : γ t - y₀ = t • v := add_sub_cancel_left y₀ (t • v)
    calc ‖(fderiv ℝ f (γ t) - fderiv ℝ f y₀) v‖
        ≤ ‖fderiv ℝ f (γ t) - fderiv ℝ f y₀‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (L * ‖γ t - y₀‖) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (hL (γ t) (hγ_mem t ht_icc) y₀ hy₀_mem) (norm_nonneg _)
      _ = (L * (t * ‖v‖)) * ‖v‖ := by
          rw [hγ_sub, norm_smul, Real.norm_of_nonneg ht.1.le]
      _ = (L * ‖v‖ ^ 2) * t := by ring
  have hint_rhs : IntervalIntegrable (fun t : ℝ ↦ (L * ‖v‖ ^ 2) * t) MeasureTheory.volume 0 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 1
  have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Filter.Eventually.of_forall hbound) hint_rhs
  rw [hftc, hg_sub] at hnorm_le
  have hint_id_unit : ∫ t in (0 : ℝ)..1, t = (1 : ℝ) / 2 := by
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ s * s / 2) t t := by
      intro t _
      convert ((hasDerivAt_id t).mul (hasDerivAt_id t)).div_const 2 using 1
      · ext s; simp
      · simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (continuous_id.intervalIntegrable 0 1)]
    norm_num
  have heval_rhs : ∫ t in (0 : ℝ)..1, (L * ‖v‖ ^ 2) * t = (L / 2) * ‖v‖ ^ 2 := by
    rw [intervalIntegral.integral_const_mul, hint_id_unit]
    ring
  linarith

/-- Conn--Scheinberg--Vicente simplex gradient error bound under Lipschitz continuity of
`fderiv ℝ f` on `Metric.closedBall y₀ (simplexRadius y₀ y)`:
`‖∇ f(y₀) - ∇_s f(y₀)‖ ≤ (√n * L / 2) * ‖[y_0 - y₀ ⋯ y_{n-1} - y₀]⁻ᵀ‖ * Δ²`. -/
theorem norm_gradient_sub_simplexGradient_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {y₀ : EuclideanSpace ℝ (Fin n)} {y : Fin n → EuclideanSpace ℝ (Fin n)} {L : ℝ}
    (hdet : IsUnit (simplexEdgeMatrix y₀ y).det)
    (hf : ∀ x ∈ Metric.closedBall y₀ (simplexRadius y₀ y), DifferentiableAt ℝ f x)
    (hL : ∀ u ∈ Metric.closedBall y₀ (simplexRadius y₀ y),
      ∀ v ∈ Metric.closedBall y₀ (simplexRadius y₀ y),
      ‖fderiv ℝ f u - fderiv ℝ f v‖ ≤ L * ‖u - v‖) :
    ‖gradient f y₀ - simplexGradient f y₀ y‖ ≤
      (Real.sqrt n * L / 2) *
        ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) (simplexEdgeMatrix y₀ y)ᵀ⁻¹‖ *
          simplexRadius y₀ y ^ 2 := by
  by_cases hn : n = 0
  · subst hn
    have hzero : gradient f y₀ - simplexGradient f y₀ y = 0 := by ext i; exact i.elim0
    simp [hzero]
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  set Δ := simplexRadius y₀ y
  have hΔ_nonneg : 0 ≤ Δ := simplexRadius_nonneg y₀ y
  have hy₀_mem : y₀ ∈ Metric.closedBall y₀ Δ := by simp [hΔ_nonneg]
  have hL_nonneg : 0 ≤ L := by
    obtain ⟨j₀, hj₀⟩ := exists_norm_sub_eq_simplexRadius hn_pos y₀ y
    change ‖y j₀ - y₀‖ = Δ at hj₀
    have hyj₀_mem : y j₀ ∈ Metric.closedBall y₀ Δ := by
      rw [Metric.mem_closedBall, dist_eq_norm]; exact norm_sub_le_simplexRadius y₀ y j₀
    have hΔ_pos : 0 < Δ := by
      by_contra! hle
      have hΔ0 : Δ = 0 := le_antisymm hle hΔ_nonneg
      have hcol0 : ∀ i : Fin n, simplexEdgeMatrix y₀ y i j₀ = 0 := by
        intro i
        have hnorm0 : ‖y j₀ - y₀‖ = 0 := by rw [hj₀, hΔ0]
        have heq0 : y j₀ - y₀ = 0 := norm_eq_zero.1 hnorm0
        simp [simplexEdgeMatrix_apply, heq0]
      have hdet0 : (simplexEdgeMatrix y₀ y).det = 0 :=
        Matrix.det_eq_zero_of_column_eq_zero j₀ hcol0
      rw [hdet0] at hdet
      exact not_isUnit_zero hdet
    have h0le := hL (y j₀) hyj₀_mem y₀ hy₀_mem
    rw [hj₀] at h0le
    exact nonneg_of_mul_nonneg_left (le_trans (norm_nonneg _) h0le) hΔ_pos
  let r : Fin n → ℝ := fun j ↦ (f (y j) - f y₀) - fderiv ℝ f y₀ (y j - y₀)
  have hgrad_inner : ∀ j : Fin n,
      inner ℝ (gradient f y₀) (y j - y₀) = fderiv ℝ f y₀ (y j - y₀) := by
    intro j
    have hga : HasGradientAt f (gradient f y₀) y₀ := (hf y₀ hy₀_mem).hasFDerivAt.hasGradientAt
    rw [(hf y₀ hy₀_mem).hasFDerivAt.unique hga, InnerProductSpace.toDual_apply_apply]
  have hdiff_vec : simplexGradient f y₀ y - gradient f y₀ =
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ))
        (simplexEdgeMatrix y₀ y)ᵀ⁻¹ (WithLp.toLp 2 r) := by
    ext i
    have hr_eq : r = (fun j ↦ f (y j) - f y₀) -
        (simplexEdgeMatrix y₀ y)ᵀ.mulVec (gradient f y₀).ofLp := by
      ext j
      simp [r, edgeMatrix_transpose_mulVec_ofLp, hgrad_inner]
    rw [PiLp.sub_apply, simplexGradient_ofLp, Matrix.toEuclideanCLM_toLp,
      hr_eq, Matrix.mulVec_sub, nonsing_inv_transpose_mulVec_transpose _ hdet]
    rfl
  have hr_comp : ∀ j : Fin n, ‖r j‖ ≤ (L / 2) * Δ ^ 2 := by
    intro j
    have hyj_mem : y j ∈ Metric.closedBall y₀ Δ := by
      rw [Metric.mem_closedBall, dist_eq_norm]; exact norm_sub_le_simplexRadius y₀ y j
    have hrem := norm_sub_sub_fderiv_le_half_mul_sq hyj_mem hf hL
    have hsq : ‖y j - y₀‖ ^ 2 ≤ Δ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_simplexRadius y₀ y j) 2
    exact le_trans hrem (mul_le_mul_of_nonneg_left hsq (by positivity))
  have hr_norm : ‖WithLp.toLp 2 r‖ ≤ Real.sqrt n * ((L / 2) * Δ ^ 2) := by
    have hsq : ‖WithLp.toLp 2 r‖ ^ 2 ≤ (Real.sqrt n * ((L / 2) * Δ ^ 2)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      calc ∑ j : Fin n, ‖r j‖ ^ 2
          ≤ ∑ _j : Fin n, ((L / 2) * Δ ^ 2) ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hr_comp j) 2
        _ = (n : ℝ) * ((L / 2) * Δ ^ 2) ^ 2 := by simp
    nlinarith [norm_nonneg (WithLp.toLp 2 r),
      mul_nonneg (Real.sqrt_nonneg n) (mul_nonneg (by positivity : 0 ≤ L / 2) (sq_nonneg Δ))]
  rw [norm_sub_rev, hdiff_vec]
  calc ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ))
          (simplexEdgeMatrix y₀ y)ᵀ⁻¹ (WithLp.toLp 2 r)‖
      ≤ ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) (simplexEdgeMatrix y₀ y)ᵀ⁻¹‖ *
          ‖WithLp.toLp 2 r‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) (simplexEdgeMatrix y₀ y)ᵀ⁻¹‖ *
          (Real.sqrt n * ((L / 2) * Δ ^ 2)) :=
        mul_le_mul_of_nonneg_left hr_norm (norm_nonneg _)
    _ = (Real.sqrt n * L / 2) *
          ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) (simplexEdgeMatrix y₀ y)ᵀ⁻¹‖ * Δ ^ 2 := by
        ring

/-- Linear simplex gradient error bound `‖∇ f(y₀) - ∇_s f(y₀)‖ ≤ κ_g * Δ` whenever `Δ ≤ Δ_max`,
with `κ_g = (√n * L / 2) * ‖[y_0 - y₀ ⋯ y_{n-1} - y₀]⁻ᵀ‖ * Δ_max` (cited from Conn, Scheinberg,
and Vicente, 2009, Chapter 6). -/
theorem norm_gradient_sub_simplexGradient_le_linear {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {y₀ : EuclideanSpace ℝ (Fin n)} {y : Fin n → EuclideanSpace ℝ (Fin n)} {L Δ_max : ℝ}
    (hdet : IsUnit (simplexEdgeMatrix y₀ y).det)
    (hf : ∀ x ∈ Metric.closedBall y₀ (simplexRadius y₀ y), DifferentiableAt ℝ f x)
    (hL : ∀ u ∈ Metric.closedBall y₀ (simplexRadius y₀ y),
      ∀ v ∈ Metric.closedBall y₀ (simplexRadius y₀ y),
      ‖fderiv ℝ f u - fderiv ℝ f v‖ ≤ L * ‖u - v‖)
    (hΔ : simplexRadius y₀ y ≤ Δ_max) :
    ‖gradient f y₀ - simplexGradient f y₀ y‖ ≤
      ((Real.sqrt n * L / 2) *
        ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) (simplexEdgeMatrix y₀ y)ᵀ⁻¹‖ * Δ_max) *
        simplexRadius y₀ y := by
  by_cases hn : n = 0
  · subst hn
    have hzero : gradient f y₀ - simplexGradient f y₀ y = 0 := by ext i; exact i.elim0
    simp [hzero]
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  set Δ := simplexRadius y₀ y
  have hΔ_nonneg : 0 ≤ Δ := simplexRadius_nonneg y₀ y
  have hL_nonneg : 0 ≤ L := by
    obtain ⟨j₀, hj₀⟩ := exists_norm_sub_eq_simplexRadius hn_pos y₀ y
    change ‖y j₀ - y₀‖ = Δ at hj₀
    have hy₀_mem : y₀ ∈ Metric.closedBall y₀ Δ := by simp [hΔ_nonneg]
    have hyj₀_mem : y j₀ ∈ Metric.closedBall y₀ Δ := by
      rw [Metric.mem_closedBall, dist_eq_norm]; exact norm_sub_le_simplexRadius y₀ y j₀
    have hΔ_pos : 0 < Δ := by
      by_contra! hle
      have hΔ0 : Δ = 0 := le_antisymm hle hΔ_nonneg
      have hcol0 : ∀ i : Fin n, simplexEdgeMatrix y₀ y i j₀ = 0 := by
        intro i
        have heq0 : y j₀ - y₀ = 0 := norm_eq_zero.1 (by rw [hj₀, hΔ0])
        simp [simplexEdgeMatrix_apply, heq0]
      have hdet0 : (simplexEdgeMatrix y₀ y).det = 0 :=
        Matrix.det_eq_zero_of_column_eq_zero j₀ hcol0
      rw [hdet0] at hdet
      exact not_isUnit_zero hdet
    have h0le := hL (y j₀) hyj₀_mem y₀ hy₀_mem
    rw [hj₀] at h0le
    exact nonneg_of_mul_nonneg_left (le_trans (norm_nonneg _) h0le) hΔ_pos
  have hquad := norm_gradient_sub_simplexGradient_le hdet hf hL
  have hcoeff_nonneg :
      0 ≤ (Real.sqrt n * L / 2) *
        ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) (simplexEdgeMatrix y₀ y)ᵀ⁻¹‖ := by
    positivity
  calc ‖gradient f y₀ - simplexGradient f y₀ y‖
      ≤ (Real.sqrt n * L / 2) *
          ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) (simplexEdgeMatrix y₀ y)ᵀ⁻¹‖ *
          Δ ^ 2 := hquad
    _ = ((Real.sqrt n * L / 2) *
          ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) (simplexEdgeMatrix y₀ y)ᵀ⁻¹‖ *
          Δ) * Δ := by ring
    _ ≤ ((Real.sqrt n * L / 2) *
          ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) (simplexEdgeMatrix y₀ y)ᵀ⁻¹‖ *
          Δ_max) * Δ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hΔ hcoeff_nonneg) hΔ_nonneg

end SimplexGradient

/-! ### Section 3.2: Armijo-Type Sufficient Decrease & Telescoping Bounds -/

section ArmijoDecrease

/-- Armijo-type sufficient decrease condition Eq. (3.2) for a simplex-gradient step
`x_next = x_k - α • g_s` with parameter `η ∈ (0, 1)` and stepsize `α > 0`:
`f(x_next) ≤ f(x_k) - η * α * ‖g_s‖²`. -/
def ArmijoSimplexDecrease {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x_next x_k g_s : EuclideanSpace ℝ (Fin n)) (α η : ℝ) : Prop :=
  x_next = x_k - α • g_s ∧ 0 < η ∧ η < 1 ∧ 0 < α ∧ f x_next ≤ f x_k - η * α * ‖g_s‖ ^ 2

theorem armijoSimplexDecrease_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x_next x_k g_s : EuclideanSpace ℝ (Fin n)) (α η : ℝ) :
    ArmijoSimplexDecrease f x_next x_k g_s α η ↔
      x_next = x_k - α • g_s ∧ 0 < η ∧ η < 1 ∧ 0 < α ∧ f x_next ≤ f x_k - η * α * ‖g_s‖ ^ 2 := by
  unfold ArmijoSimplexDecrease; rfl

@[simp] theorem armijoSimplexDecrease_iff {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x_next x_k g_s : EuclideanSpace ℝ (Fin n)) (α η : ℝ) :
    ArmijoSimplexDecrease f x_next x_k g_s α η ↔
      x_next = x_k - α • g_s ∧ 0 < η ∧ η < 1 ∧ 0 < α ∧ f x_next ≤ f x_k - η * α * ‖g_s‖ ^ 2 :=
  armijoSimplexDecrease_def f x_next x_k g_s α η

/-- Monotone objective decrease `f(x_next) ≤ f(x_k)` under `ArmijoSimplexDecrease`. -/
theorem ArmijoSimplexDecrease.obj_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x_next x_k g_s : EuclideanSpace ℝ (Fin n)} {α η : ℝ}
    (h : ArmijoSimplexDecrease f x_next x_k g_s α η) :
    f x_next ≤ f x_k := by
  rcases h with ⟨_, hη0, _, hα0, hdec⟩
  have hnonneg : 0 ≤ η * α * ‖g_s‖ ^ 2 := by positivity
  linarith

/-- Strict objective decrease `f(x_next) < f(x_k)` whenever `g_s ≠ 0` under
`ArmijoSimplexDecrease`. -/
theorem ArmijoSimplexDecrease.obj_lt {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x_next x_k g_s : EuclideanSpace ℝ (Fin n)} {α η : ℝ}
    (h : ArmijoSimplexDecrease f x_next x_k g_s α η) (hg : g_s ≠ 0) :
    f x_next < f x_k := by
  rcases h with ⟨_, hη0, _, hα0, hdec⟩
  have hnorm_pos : 0 < ‖g_s‖ := norm_pos_iff.2 hg
  have hpos : 0 < η * α * ‖g_s‖ ^ 2 := by positivity
  linarith

/-- Telescoping sum over `K` Armijo-type simplex-gradient steps:
`∑ k ∈ Finset.range K, η * α k * ‖g k‖² ≤ f(x 0) - f(x K)`. -/
theorem armijoSimplexDecrease_telescope {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x g : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ} {η : ℝ} {K : ℕ}
    (hstep : ∀ k < K, ArmijoSimplexDecrease f (x (k + 1)) (x k) (g k) (α k) η) :
    ∑ k ∈ Finset.range K, η * α k * ‖g k‖ ^ 2 ≤ f (x 0) - f (x K) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ]
    have hprev := ih fun k hk ↦ hstep k (Nat.lt_succ_of_lt hk)
    obtain ⟨_, _, _, _, hlast⟩ := hstep K (Nat.lt_succ_self K)
    linarith

/-- Minimum squared simplex-gradient norm bound over `K > 0` steps when stepsizes satisfy
`α_min ≤ α k` (`α_min > 0`) and `f_low ≤ f(x K)`:
`∃ k < K, ‖g k‖² ≤ (f(x 0) - f_low) / (K * η * α_min)`. -/
theorem armijoSimplexDecrease_min_sq_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x g : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ} {η α_min f_low : ℝ} {K : ℕ}
    (hK : 0 < K) (hη : 0 < η) (hα_min : 0 < α_min) (hα : ∀ k < K, α_min ≤ α k)
    (hlow : f_low ≤ f (x K))
    (hstep : ∀ k < K, ArmijoSimplexDecrease f (x (k + 1)) (x k) (g k) (α k) η) :
    ∃ k < K, ‖g k‖ ^ 2 ≤ (f (x 0) - f_low) / (K * η * α_min) := by
  have htel := armijoSimplexDecrease_telescope hstep
  have hden_pos : 0 < (K : ℝ) * η * α_min := by positivity
  by_contra! hall
  have hsum_gt : (K : ℝ) * ((η * α_min) * ((f (x 0) - f_low) / (K * η * α_min))) <
      ∑ k ∈ Finset.range K, η * α k * ‖g k‖ ^ 2 := by
    have hne : (Finset.range K).Nonempty := Finset.nonempty_range_iff.2 hK.ne'
    have hterm_lt : ∀ k ∈ Finset.range K,
        (η * α_min) * ((f (x 0) - f_low) / (K * η * α_min)) < η * α k * ‖g k‖ ^ 2 := by
      intro k hk
      have hk_lt : k < K := Finset.mem_range.1 hk
      have h1 : (η * α_min) * ((f (x 0) - f_low) / (K * η * α_min)) <
          (η * α_min) * ‖g k‖ ^ 2 :=
        mul_lt_mul_of_pos_left (hall k hk_lt) (mul_pos hη hα_min)
      have h2 : (η * α_min) * ‖g k‖ ^ 2 ≤ (η * α k) * ‖g k‖ ^ 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hα k hk_lt) hη.le) (sq_nonneg _)
      linarith
    calc (K : ℝ) * ((η * α_min) * ((f (x 0) - f_low) / (K * η * α_min)))
        = ∑ _k ∈ Finset.range K, (η * α_min) * ((f (x 0) - f_low) / (K * η * α_min)) := by simp
      _ < ∑ k ∈ Finset.range K, η * α k * ‖g k‖ ^ 2 :=
          Finset.sum_lt_sum_of_nonempty hne hterm_lt
  have hcancel : (K : ℝ) * ((η * α_min) * ((f (x 0) - f_low) / (K * η * α_min))) =
      f (x 0) - f_low := by
    have hrew : (K : ℝ) * ((η * α_min) * ((f (x 0) - f_low) / (K * η * α_min))) =
        ((K : ℝ) * η * α_min) * ((f (x 0) - f_low) / ((K : ℝ) * η * α_min)) := by ring
    rw [hrew, mul_div_cancel₀ _ hden_pos.ne']
  linarith

end ArmijoDecrease

/-! ### Section 3.3: Function-Evaluation Budget Bound & Monotone Budget Quality Profiles -/

section EvaluationBudget

/-- Guaranteed iteration count `⌊nf / (N + F)⌋` within a maximum budget of `nf` function
evaluations when each iteration requires at most `N` simplex-improvement evaluations and `F`
linesearch evaluations (Eq. (3.3)). -/
def budgetIterations (N F nf : ℕ) : ℕ :=
  nf / (N + F)

theorem budgetIterations_def (N F nf : ℕ) :
    budgetIterations N F nf = nf / (N + F) := by
  unfold budgetIterations; rfl

@[simp] theorem budgetIterations_apply (N F nf : ℕ) :
    budgetIterations N F nf = nf / (N + F) := by
  unfold budgetIterations; rfl

/-- Monotonicity of guaranteed iterations with respect to the evaluation budget `nf`. -/
theorem budgetIterations_mono {N F nf₁ nf₂ : ℕ} (h : nf₁ ≤ nf₂) :
    budgetIterations N F nf₁ ≤ budgetIterations N F nf₂ :=
  Nat.div_le_div_right h

/-- Total function evaluations across `budgetIterations N F nf` iterations never exceed `nf`. -/
theorem budgetIterations_mul_le (N F nf : ℕ) :
    budgetIterations N F nf * (N + F) ≤ nf :=
  Nat.div_mul_le_self nf (N + F)

/-- Sharpness of `budgetIterations`: performing `budgetIterations N F nf + 1` iterations at
worst-case cost `N + F > 0` strictly exceeds the budget `nf`. -/
theorem budgetIterations_lt_succ_mul {N F : ℕ} (hNF : 0 < N + F) (nf : ℕ) :
    nf < (budgetIterations N F nf + 1) * (N + F) := by
  rw [budgetIterations_apply, Nat.add_mul, Nat.one_mul]
  exact Nat.lt_div_mul_add hNF

/-- Monotonicity of budget-indexed quality profiles: if solver `s` solves at least the same
problems and achieves nonincreasing objective values as the evaluation budget increases from
`nf₁` to `nf₂`, then `qualityProfile` is pointwise nondecreasing in the budget. -/
theorem budgetQualityProfile_mono {σ ι : Type*} (P : Finset ι)
    (solvesAt : ℕ → σ → ι → Prop) (fValAt : ℕ → σ → ι → ℝ)
    (fInit fRef : ι → ℝ) {nf₁ nf₂ : ℕ} (hnf : nf₁ ≤ nf₂) {s : σ}
    (hmono : ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ → ∀ p ∈ P,
      solvesAt m₁ s p → solvesAt m₂ s p ∧ fValAt m₂ s p ≤ fValAt m₁ s p)
    (τ : ℝ) :
    qualityProfile P (solvesAt nf₁) (fValAt nf₁) fInit fRef s τ ≤
      qualityProfile P (solvesAt nf₂) (fValAt nf₂) fInit fRef s τ := by
  classical
  rw [qualityProfile_def, qualityProfile_def]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card fun p hp ↦ by
    rcases Finset.mem_filter.1 hp with ⟨hpP, hsol₁, hgap₁⟩
    obtain ⟨hsol₂, hval₂⟩ := hmono hnf p hpP hsol₁
    refine Finset.mem_filter.2 ⟨hpP, hsol₂, ?_⟩
    linarith

end EvaluationBudget

/-! ### Section 3.4: Concrete 2D Simplex Gradient & Armijo Step Witness -/

section Witness

/-- Concrete 2D non-vacuity and exact evaluation witness on `EuclideanSpace ℝ (Fin 2)` for
`simplexEdgeMatrix`, `simplexRadius`, `simplexGradient`, `simplexGradient_linear`, and
`ArmijoSimplexDecrease` on the quadratic `f(x) = (1/2) ‖x‖²` at `y₀ = (2, 2)` with simplex
vertices `y₀ + e₁ = (3, 2)` and `y₀ + e₂ = (2, 3)`. -/
theorem simplexGradient_fin2_witness :
    let y₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 2]
    let y : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![3, 2], WithLp.toLp 2 ![2, 3]]
    let f : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun x ↦ (1 / 2 : ℝ) * ((x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2)
    let g_s := simplexGradient f y₀ y
    let x_next := y₀ - (1 / 2 : ℝ) • g_s
    simplexEdgeMatrix y₀ y = 1 ∧
    IsUnit (simplexEdgeMatrix y₀ y).det ∧
    simplexRadius y₀ y = 1 ∧
    g_s = WithLp.toLp 2 ![5 / 2, 5 / 2] ∧
    ArmijoSimplexDecrease f x_next y₀ g_s (1 / 2) (1 / 2) ∧
    f x_next = 9 / 16 ∧
    f y₀ = 4 := by
  intro y₀ y f g_s x_next
  have hmat : simplexEdgeMatrix y₀ y = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [simplexEdgeMatrix, y₀, y] <;> norm_num
  have hdet : IsUnit (simplexEdgeMatrix y₀ y).det := by
    rw [hmat, Matrix.det_one]
    exact isUnit_one
  have hnorm0 : ‖y 0 - y₀‖ = 1 := by
    have hsq : ‖y 0 - y₀‖ ^ 2 = 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [y, y₀, PiLp.sub_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      norm_num
    nlinarith [norm_nonneg (y 0 - y₀)]
  have hnorm1 : ‖y 1 - y₀‖ = 1 := by
    have hsq : ‖y 1 - y₀‖ ^ 2 = 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [y, y₀, PiLp.sub_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      norm_num
    nlinarith [norm_nonneg (y 1 - y₀)]
  have hrad : simplexRadius y₀ y = 1 := by
    have hn : 0 < 2 := by decide
    rw [simplexRadius_def, dite_eq_left hn]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun j _ ↦ ?_
      fin_cases j <;> simp [hnorm0, hnorm1]
    · rw [← hnorm0]
      exact Finset.le_sup' (fun j ↦ ‖y j - y₀‖) (Finset.mem_univ 0)
  have hgs : g_s = WithLp.toLp 2 ![5 / 2, 5 / 2] := by
    ext i
    have hinv : (simplexEdgeMatrix y₀ y)ᵀ⁻¹ = 1 := by
      rw [hmat, Matrix.transpose_one, Matrix.inv_eq_right_inv (Matrix.mul_one 1)]
    fin_cases i <;>
      simp only [g_s, simplexGradient_ofLp, hinv, Matrix.one_mulVec, f, y, y₀,
        Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      norm_num
  have hgs_sq : ‖g_s‖ ^ 2 = 25 / 2 := by
    rw [hgs, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    norm_num
  have hfxnext : f x_next = 9 / 16 := by
    simp only [x_next, hgs, f, y₀, PiLp.sub_apply, PiLp.smul_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    norm_num
  have hfy₀ : f y₀ = 4 := by
    simp only [f, y₀, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  refine ⟨hmat, hdet, hrad, hgs, ?_, hfxnext, hfy₀⟩
  rw [armijoSimplexDecrease_iff]
  refine ⟨rfl, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hfxnext, hfy₀, hgs_sq]
  norm_num

end Witness

end Papers.arxiv_2607_16798
