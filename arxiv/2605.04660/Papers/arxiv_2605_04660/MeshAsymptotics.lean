module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoteng Zhang, Xun Wang, Zhijun Shen, Chao
   Yang, "A third-order multi-moment cell-centered Lagrangian scheme for hydrodynamics with an
   accurate 2D nodal solver", arXiv:2605.04660, https://arxiv.org/abs/2605.04660. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Papers.arxiv_2605_04660.MeshGeometry

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Asymptotics.Lemmas

/-!
# Tangent-Average Asymptotics, Lemma 1, and Cusp Counterexample

Formalization of tangent-average factorization, Lemma 1 edge-length and
unit-normal asymptotic bounds on uniformly refined meshes, and the $C^\infty$ homeomorphism
counterexample `cuspHomeo` from Appendix A of Zhang, Wang, Shen, and Yang, *"A third-order
multi-moment cell-centered Lagrangian scheme for hydrodynamics with an accurate 2D nodal solver"*
(`main.tex`, lines 2431–2545).

## Main declarations

- **Tangent averages & Lemma 1**:
  `Papers.arxiv_2605_04660.LagrangianMCV.meshTangentAvgX`,
  `Papers.arxiv_2605_04660.LagrangianMCV.meshTangentAvgY`,
  `Papers.arxiv_2605_04660.LagrangianMCV.meshEdgeVecX_eq_smul_tangentAvgX`,
  `Papers.arxiv_2605_04660.LagrangianMCV.meshEdgeVecY_eq_smul_tangentAvgY`,
  `Papers.arxiv_2605_04660.LagrangianMCV.eventually_meshEdgeVecX_eq_smul_tangentAvgX`,
  `Papers.arxiv_2605_04660.LagrangianMCV.eventually_meshEdgeVecY_eq_smul_tangentAvgY`,
  `Papers.arxiv_2605_04660.LagrangianMCV.continuousAt_meshTangentAvgX_of_contDiffAt_one`,
  `Papers.arxiv_2605_04660.LagrangianMCV.continuousAt_meshTangentAvgY_of_contDiffAt_one`,
  `Papers.arxiv_2605_04660.LagrangianMCV.contDiffAt_meshTangentAvgX`,
  `Papers.arxiv_2605_04660.LagrangianMCV.contDiffAt_meshTangentAvgY`,
  `Papers.arxiv_2605_04660.LagrangianMCV.meshNode_isBigO_sub`,
  `Papers.arxiv_2605_04660.LagrangianMCV.mesh_edgeVecX_isBigO`,
  `Papers.arxiv_2605_04660.LagrangianMCV.mesh_edgeVecY_isBigO`,
  `Papers.arxiv_2605_04660.LagrangianMCV.mesh_edgeLenX_isBigO`,
  `Papers.arxiv_2605_04660.LagrangianMCV.mesh_edgeLenY_isBigO`,
  `Papers.arxiv_2605_04660.LagrangianMCV.mesh_edgeLenX_diff_isBigO`,
  `Papers.arxiv_2605_04660.LagrangianMCV.mesh_edgeLenY_diff_isBigO`,
  `Papers.arxiv_2605_04660.LagrangianMCV.mesh_edgeNormalX_diff_isBigO`,
  `Papers.arxiv_2605_04660.LagrangianMCV.mesh_edgeNormalY_diff_isBigO`.
- **Smooth-homeomorphism counterexample**:
  `Papers.arxiv_2605_04660.LagrangianMCV.cuspHomeo`,
  `Papers.arxiv_2605_04660.LagrangianMCV.contDiff_cuspHomeo`,
  `Papers.arxiv_2605_04660.LagrangianMCV.realCbrt`,
  `Papers.arxiv_2605_04660.LagrangianMCV.continuous_realCbrt`,
  `Papers.arxiv_2605_04660.LagrangianMCV.cuspHomeoEquiv`,
  `Papers.arxiv_2605_04660.LagrangianMCV.norm_sub_meshEdgeNormalX_cuspHomeo`,
  `Papers.arxiv_2605_04660.LagrangianMCV.not_isBigO_meshEdgeNormalX_diff_cuspHomeo`.

## Source correspondence

- `main.tex`: Appendix A (Lemma 1, lines 2431–2545).

## Formalization Notes

- `main.tex` lines 2443 and 2529 assume only that $\varphi : \mathbb{R}^2 \to \mathbb{R}^2$ is a
  smooth homeomorphism without invertible differential $D\varphi(p)$. `cuspHomeo`
  (`cuspHomeoEquiv`) is a $C^\infty$ homeomorphism $\mathbb{R}^2 \simeq_t \mathbb{R}^2$ with
  `D(cuspHomeo)(0)` singular whose opposite-edge unit normal difference has constant norm
  `√(2 - √2) > 0` for all `h > 0` (`not_isBigO_meshEdgeNormalX_diff_cuspHomeo`). Accordingly,
  `mesh_edgeNormalX_diff_isBigO` and `mesh_edgeNormalY_diff_isBigO` require `ContDiffAt ℝ 2 φ p`
  and nonzero Jacobian determinant at `p`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_04660

namespace LagrangianMCV

open Asymptotics Filter IsoparametricMCV Topology
open scoped ContDiff

private lemma norm_sq_e2 (u : EuclideanSpace ℝ (Fin 2)) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]; simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private lemma single_zero_norm : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by
  simp [EuclideanSpace.single]

private lemma single_one_norm : ‖EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ = 1 := by
  simp [EuclideanSpace.single]

/-! ### Section 2: Tangent Averages and Lemma 1 -/

section MeshAsymptotics

/-- Desingularized horizontal edge tangent average `∫₀¹ Dφ(p + ((k + t)h) e₀ + (lh) e₁) e₀ dt`,
whose product with `h` equals `meshEdgeVecX φ p k l h`. -/
def meshTangentAvgX (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) (k l : ℤ) (h : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  ∫ t in (0 : ℝ)..1, fderiv ℝ φ (p + (((k : ℝ) + t) * h) • EuclideanSpace.single 0 1 +
    ((l : ℝ) * h) • EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1)

/-- Desingularized vertical edge tangent average `∫₀¹ Dφ(p + (kh) e₀ + ((l + t)h) e₁) e₁ dt`,
whose product with `h` equals `meshEdgeVecY φ p k l h`. -/
def meshTangentAvgY (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) (k l : ℤ) (h : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  ∫ t in (0 : ℝ)..1, fderiv ℝ φ (p + ((k : ℝ) * h) • EuclideanSpace.single 0 1 +
    (((l : ℝ) + t) * h) • EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1)

theorem meshTangentAvgX_def (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) (k l : ℤ) (h : ℝ) :
    meshTangentAvgX φ p k l h = ∫ t in (0 : ℝ)..1, fderiv ℝ φ
      (p + (((k : ℝ) + t) * h) • EuclideanSpace.single 0 1 +
        ((l : ℝ) * h) • EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1) := by rfl

theorem meshTangentAvgY_def (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) (k l : ℤ) (h : ℝ) :
    meshTangentAvgY φ p k l h = ∫ t in (0 : ℝ)..1, fderiv ℝ φ
      (p + ((k : ℝ) * h) • EuclideanSpace.single 0 1 +
        (((l : ℝ) + t) * h) • EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1) := by rfl

@[simp, grind =] theorem meshTangentAvgX_zero
    (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) (k l : ℤ) :
    meshTangentAvgX φ p k l 0 = fderiv ℝ φ p (EuclideanSpace.single 0 1) := by
  simp [meshTangentAvgX_def]

@[simp, grind =] theorem meshTangentAvgY_zero
    (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) (k l : ℤ) :
    meshTangentAvgY φ p k l 0 = fderiv ℝ φ p (EuclideanSpace.single 1 1) := by
  simp [meshTangentAvgY_def]
private lemma segment_sub_eq_smul_integral
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {x₀ v : EuclideanSpace ℝ (Fin 2)} {h : ℝ}
    (hdiff : ∀ t ∈ Set.uIcc (0 : ℝ) 1, DifferentiableAt ℝ φ (x₀ + (t * h) • v))
    (hcont : ContinuousOn (fun t : ℝ ↦ fderiv ℝ φ (x₀ + (t * h) • v) v) (Set.uIcc 0 1)) :
    φ (x₀ + h • v) - φ x₀ = h • ∫ t in (0 : ℝ)..1, fderiv ℝ φ (x₀ + (t * h) • v) v := by
  have hγ : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ x₀ + (s * h) • v) (h • v) t := fun t ↦ by
    have hmul : HasDerivAt (fun s : ℝ ↦ s * h) (1 * h) t := (hasDerivAt_id t).mul_const h
    simpa [one_mul] using (hmul.smul_const v).const_add x₀
  have hcomp : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ φ (x₀ + (s * h) • v)) (h • fderiv ℝ φ (x₀ + (t * h) • v) v) t :=
    fun t ht ↦ by
      have hd := (hdiff t ht).hasFDerivAt.comp_hasDerivAt t (hγ t)
      rwa [map_smul] at hd
  have hint : IntervalIntegrable
      (fun t : ℝ ↦ h • fderiv ℝ φ (x₀ + (t * h) • v) v) MeasureTheory.volume 0 1 :=
    (hcont.const_smul h).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hcomp hint
  rw [intervalIntegral.integral_smul] at hftc
  simpa using hftc.symm

private lemma global_segment_eq_smul_integral
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hφ : ContDiff ℝ 1 φ)
    (p : EuclideanSpace ℝ (Fin 2)) (a b h : ℝ) (e₀ e₁ : EuclideanSpace ℝ (Fin 2)) :
    φ (p + ((a + 1) * h) • e₀ + (b * h) • e₁) -
        φ (p + (a * h) • e₀ + (b * h) • e₁) =
      h • ∫ t in (0 : ℝ)..1, fderiv ℝ φ (p + ((a + t) * h) • e₀ + (b * h) • e₁) e₀ := by
  let x₀ := p + (a * h) • e₀ + (b * h) • e₁
  have hseg : ∀ t : ℝ, x₀ + (t * h) • e₀ = p + ((a + t) * h) • e₀ + (b * h) • e₁ := fun t ↦ by
    dsimp [x₀]; rw [add_mul, add_smul]; abel
  have hcont_fd : Continuous (fun y ↦ fderiv ℝ φ y e₀) :=
    (hφ.fderiv_right (m := 0) (by norm_num)).continuous.clm_apply continuous_const
  have hmain := segment_sub_eq_smul_integral (φ := φ) (x₀ := x₀) (v := e₀) (h := h)
    (fun t _ ↦ (hφ.differentiable (by norm_num)).differentiableAt)
    (hcont_fd.comp (by fun_prop)).continuousOn
  have h1 : x₀ + h • e₀ = p + ((a + 1) * h) • e₀ + (b * h) • e₁ := by
    dsimp [x₀]; rw [add_mul, one_mul, add_smul]; abel
  rw [h1] at hmain
  simpa only [hseg] using hmain

/-- Global tangent-average factorization `meshEdgeVecX = h • meshTangentAvgX` for `C^1` maps. -/
theorem meshEdgeVecX_eq_smul_tangentAvgX
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hφ : ContDiff ℝ 1 φ)
    (p : EuclideanSpace ℝ (Fin 2)) (k l : ℤ) (h : ℝ) :
    meshEdgeVecX φ p k l h = h • meshTangentAvgX φ p k l h := by
  simpa only [meshEdgeVecX_def, meshNode_def, meshTangentAvgX_def, Int.cast_add, Int.cast_one]
    using global_segment_eq_smul_integral hφ p k l h
      (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)

/-- Global tangent-average factorization `meshEdgeVecY = h • meshTangentAvgY` for `C^1` maps. -/
theorem meshEdgeVecY_eq_smul_tangentAvgY
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hφ : ContDiff ℝ 1 φ)
    (p : EuclideanSpace ℝ (Fin 2)) (k l : ℤ) (h : ℝ) :
    meshEdgeVecY φ p k l h = h • meshTangentAvgY φ p k l h := by
  have hh := global_segment_eq_smul_integral hφ p l k h
    (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1)
  rw [meshEdgeVecY_def, meshNode_def, meshNode_def, meshTangentAvgY_def]
  have h0 : p + ((k : ℝ) * h) • EuclideanSpace.single 0 1 +
      (((l + 1 : ℤ) : ℝ) * h) • EuclideanSpace.single 1 1 =
      p + (((l : ℝ) + 1) * h) • EuclideanSpace.single 1 1 +
        ((k : ℝ) * h) • EuclideanSpace.single 0 1 := by push_cast; abel
  have h1 : p + ((k : ℝ) * h) • EuclideanSpace.single 0 1 +
      ((l : ℝ) * h) • EuclideanSpace.single 1 1 =
      p + ((l : ℝ) * h) • EuclideanSpace.single 1 1 +
        ((k : ℝ) * h) • EuclideanSpace.single 0 1 := by abel
  rw [h0, h1, hh]
  congr 1; apply intervalIntegral.integral_congr; intro t _; dsimp only
  rw [show p + ((k : ℝ) * h) • EuclideanSpace.single 0 1 +
      (((l : ℝ) + t) * h) • EuclideanSpace.single 1 1 =
      p + (((l : ℝ) + t) * h) • EuclideanSpace.single 1 1 +
        ((k : ℝ) * h) • EuclideanSpace.single 0 1 by abel]

private lemma eventually_segment_eq_smul_integral
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {p : EuclideanSpace ℝ (Fin 2)}
    (hφ : ContDiffAt ℝ 1 φ p) (a b : ℝ) (e₀ e₁ : EuclideanSpace ℝ (Fin 2))
    (he₀ : ‖e₀‖ = 1) (he₁ : ‖e₁‖ = 1) :
    ∀ᶠ h : ℝ in 𝓝 0, φ (p + ((a + 1) * h) • e₀ + (b * h) • e₁) -
        φ (p + (a * h) • e₀ + (b * h) • e₁) =
      h • ∫ t in (0 : ℝ)..1, fderiv ℝ φ (p + ((a + t) * h) • e₀ + (b * h) • e₁) e₀ := by
  obtain ⟨r, hr, hball⟩ := contDiffAt_nbhd_ball hφ
  let R : ℝ := (|a| + 1) + |b| + 1
  have hR : 0 < R := by positivity
  refine Filter.Eventually.mono (Metric.ball_mem_nhds (0 : ℝ) (div_pos hr hR)) fun h hh ↦ ?_
  rw [Real.dist_eq, sub_zero] at hh
  let x₀ := p + (a * h) • e₀ + (b * h) • e₁
  have hseg : ∀ t : ℝ, x₀ + (t * h) • e₀ = p + ((a + t) * h) • e₀ + (b * h) • e₁ := fun t ↦ by
    dsimp [x₀]; rw [add_mul, add_smul]; abel
  have hmem : ∀ t ∈ Set.uIcc (0 : ℝ) 1, x₀ + (t * h) • e₀ ∈ Metric.ball p r := fun t ht ↦ by
    rw [Set.uIcc_of_le zero_le_one] at ht
    rw [hseg, Metric.mem_ball, dist_eq_norm, add_assoc, add_sub_cancel_left]
    have ht1 : |a + t| ≤ |a| + 1 :=
      (abs_add_le _ _).trans (by rw [abs_of_nonneg ht.1]; gcongr; exact ht.2)
    calc ‖((a + t) * h) • e₀ + (b * h) • e₁‖
        ≤ ‖((a + t) * h) • e₀‖ + ‖(b * h) • e₁‖ := norm_add_le _ _
      _ = |a + t| * |h| * ‖e₀‖ + |b| * |h| * ‖e₁‖ := by simp [norm_smul, Real.norm_eq_abs]
      _ = (|a + t| + |b|) * |h| := by rw [he₀, he₁]; ring
      _ < R * (r / R) := by
          by_cases hh0 : h = 0
          · subst hh0; simp only [abs_zero, mul_zero]; exact mul_pos hR (div_pos hr hR)
          · have hlt1 : |a + t| + |b| < R := by dsimp [R]; linarith [ht1]
            exact (mul_lt_mul_of_pos_right hlt1 (abs_pos.mpr hh0)).trans
              (mul_lt_mul_of_pos_left hh hR)
      _ = r := mul_div_cancel₀ r hR.ne'
  have hdiff : ∀ t ∈ Set.uIcc (0 : ℝ) 1, DifferentiableAt ℝ φ (x₀ + (t * h) • e₀) :=
    fun t ht ↦ (hball.differentiableOn one_ne_zero _ (hmem t ht)).differentiableAt
      (Metric.isOpen_ball.mem_nhds (hmem t ht))
  have hcont : ContinuousOn (fun t : ℝ ↦ fderiv ℝ φ (x₀ + (t * h) • e₀) e₀) (Set.uIcc 0 1) :=
    ((hball.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl).clm_apply
      continuousOn_const).comp
      (by fun_prop : Continuous fun t : ℝ ↦ x₀ + (t * h) • e₀).continuousOn hmem
  have hmain := segment_sub_eq_smul_integral hdiff hcont
  rw [show x₀ + h • e₀ = p + ((a + 1) * h) • e₀ + (b * h) • e₁ by
    dsimp [x₀]; rw [add_mul, one_mul, add_smul]; abel] at hmain
  simpa only [hseg] using hmain

/-- Local tangent-average factorization `meshEdgeVecX = h • meshTangentAvgX` near `h = 0`. -/
theorem eventually_meshEdgeVecX_eq_smul_tangentAvgX
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {p : EuclideanSpace ℝ (Fin 2)}
    (hφ : ContDiffAt ℝ 1 φ p) (k l : ℤ) :
    ∀ᶠ h in 𝓝 (0 : ℝ), meshEdgeVecX φ p k l h = h • meshTangentAvgX φ p k l h := by
  have hev := eventually_segment_eq_smul_integral hφ k l
    (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) single_zero_norm single_one_norm
  refine hev.mono fun h hh ↦ ?_
  simpa only [meshEdgeVecX_def, meshNode_def, meshTangentAvgX_def, Int.cast_add, Int.cast_one]
    using hh

/-- Local tangent-average factorization `meshEdgeVecY = h • meshTangentAvgY` near `h = 0`. -/
theorem eventually_meshEdgeVecY_eq_smul_tangentAvgY
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {p : EuclideanSpace ℝ (Fin 2)}
    (hφ : ContDiffAt ℝ 1 φ p) (k l : ℤ) :
    ∀ᶠ h in 𝓝 (0 : ℝ), meshEdgeVecY φ p k l h = h • meshTangentAvgY φ p k l h := by
  have hev := eventually_segment_eq_smul_integral hφ l k
    (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1) single_one_norm single_zero_norm
  refine hev.mono fun h hh ↦ ?_
  rw [meshEdgeVecY_def, meshNode_def, meshNode_def, meshTangentAvgY_def]
  have h0 : p + ((k : ℝ) * h) • EuclideanSpace.single 0 1 +
      (((l + 1 : ℤ) : ℝ) * h) • EuclideanSpace.single 1 1 =
      p + (((l : ℝ) + 1) * h) • EuclideanSpace.single 1 1 +
        ((k : ℝ) * h) • EuclideanSpace.single 0 1 := by push_cast; abel
  have h1 : p + ((k : ℝ) * h) • EuclideanSpace.single 0 1 +
      ((l : ℝ) * h) • EuclideanSpace.single 1 1 =
      p + ((l : ℝ) * h) • EuclideanSpace.single 1 1 +
        ((k : ℝ) * h) • EuclideanSpace.single 0 1 := by abel
  rw [h0, h1, hh]
  congr 1; apply intervalIntegral.integral_congr; intro t _; dsimp only
  rw [show p + ((k : ℝ) * h) • EuclideanSpace.single 0 1 +
      (((l : ℝ) + t) * h) • EuclideanSpace.single 1 1 =
      p + (((l : ℝ) + t) * h) • EuclideanSpace.single 1 1 +
        ((k : ℝ) * h) • EuclideanSpace.single 0 1 by abel]

private lemma contDiffAt_meshTangentAvg_aux
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {p : EuclideanSpace ℝ (Fin 2)}
    {k : ℕ} (hφ : ContDiffAt ℝ (k + 1) φ p) (a b : ℝ)
    (e₀ e₁ v : EuclideanSpace ℝ (Fin 2)) (he₀ : ‖e₀‖ = 1) (he₁ : ‖e₁‖ = 1) :
    ContDiffAt ℝ k (fun h : ℝ ↦ ∫ t in (0 : ℝ)..1,
      fderiv ℝ φ (p + ((a + t) * h) • e₀ + (b * h) • e₁) v) 0 := by
  obtain ⟨r, hr, hball⟩ := contDiffAt_nbhd_ball hφ
  let R : ℝ := (|a| + 1) + |b| + 1
  have hR : 0 < R := by positivity
  let δ := r / R
  have hδ : 0 < δ := div_pos hr hR
  have hfd_on : ContDiffOn ℝ k (fun y ↦ fderiv ℝ φ y v) (Metric.ball p r) :=
    (hball.fderiv_of_isOpen Metric.isOpen_ball (by simp)).clm_apply contDiffOn_const
  let γ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun z ↦ p + ((a + z.2) * z.1) • e₀ + (b * z.1) • e₁
  have hγ_cd : ContDiff ℝ k γ := by dsimp [γ]; fun_prop
  have hmaps :
      Set.MapsTo γ (Metric.ball (0 : ℝ) δ ×ˢ Set.uIcc (0 : ℝ) 1) (Metric.ball p r) := by
    intro ⟨h, t⟩ ⟨hh, ht⟩
    rw [Set.uIcc_of_le zero_le_one] at ht; rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
    dsimp [γ]; rw [Metric.mem_ball, dist_eq_norm, add_assoc, add_sub_cancel_left]
    have ht1 : |a + t| ≤ |a| + 1 :=
      (abs_add_le _ _).trans (by rw [abs_of_nonneg ht.1]; gcongr; exact ht.2)
    calc ‖((a + t) * h) • e₀ + (b * h) • e₁‖
        ≤ ‖((a + t) * h) • e₀‖ + ‖(b * h) • e₁‖ := norm_add_le _ _
      _ = |a + t| * |h| * ‖e₀‖ + |b| * |h| * ‖e₁‖ := by simp [norm_smul, Real.norm_eq_abs]
      _ = (|a + t| + |b|) * |h| := by rw [he₀, he₁]; ring
      _ < R * δ := by
        by_cases hh0 : h = 0
        · subst hh0; simp only [abs_zero, mul_zero]; exact mul_pos hR hδ
        · have hh_pos : 0 < |h| := abs_pos.mpr hh0
          have hlt1 : |a + t| + |b| < R := by dsimp [R]; linarith
          exact (mul_lt_mul_of_pos_right hlt1 hh_pos).trans (mul_lt_mul_of_pos_left hh hR)
      _ = r := mul_div_cancel₀ r hR.ne'
  have hcomp : ContDiffOn ℝ k (fun z : ℝ × ℝ ↦ fderiv ℝ φ (γ z) v)
      (Metric.ball (0 : ℝ) δ ×ˢ Set.uIcc (0 : ℝ) 1) :=
    hfd_on.comp hγ_cd.contDiffOn hmaps
  have hint_on : ContDiffOn ℝ k (fun h : ℝ ↦ ∫ t in (0 : ℝ)..1,
      fderiv ℝ φ (p + ((a + t) * h) • e₀ + (b * h) • e₁) v) (Metric.ball 0 δ) :=
    hcomp.parametric_intervalIntegral Metric.isOpen_ball
  exact hint_on.contDiffAt (Metric.ball_mem_nhds 0 hδ)

/-- Continuity of `meshTangentAvgX φ p k l` at `h = 0` when `φ` is $C^1$ at `p`. -/
theorem continuousAt_meshTangentAvgX_of_contDiffAt_one
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {p : EuclideanSpace ℝ (Fin 2)}
    (hφ : ContDiffAt ℝ 1 φ p) (k l : ℤ) : ContinuousAt (meshTangentAvgX φ p k l) 0 :=
  ((contDiffAt_meshTangentAvg_aux (k := 0) hφ k l
    (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1)
    single_zero_norm single_one_norm).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).continuousAt

/-- Continuity of `meshTangentAvgY φ p k l` at `h = 0` when `φ` is $C^1$ at `p`. -/
theorem continuousAt_meshTangentAvgY_of_contDiffAt_one
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {p : EuclideanSpace ℝ (Fin 2)}
    (hφ : ContDiffAt ℝ 1 φ p) (k l : ℤ) : ContinuousAt (meshTangentAvgY φ p k l) 0 := by
  have hswap := contDiffAt_meshTangentAvg_aux (k := 0) hφ l k
    (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
    single_one_norm single_zero_norm
  refine (hswap.congr_of_eventuallyEq (Eventually.of_forall fun h ↦ ?_)).continuousAt
  rw [meshTangentAvgY_def]; congr 1 with t
  rw [add_assoc p (((k : ℝ) * h) • _), add_comm (((k : ℝ) * h) • _), ← add_assoc]

/-- $C^1$ regularity of `meshTangentAvgX φ p k l` at `h = 0` when `φ` is $C^2$ at `p`. -/
theorem contDiffAt_meshTangentAvgX
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {p : EuclideanSpace ℝ (Fin 2)}
    (hφ : ContDiffAt ℝ 2 φ p) (k l : ℤ) : ContDiffAt ℝ 1 (meshTangentAvgX φ p k l) 0 :=
  (contDiffAt_meshTangentAvg_aux (k := 1) hφ k l
    (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1)
    single_zero_norm single_one_norm).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)

/-- $C^1$ regularity of `meshTangentAvgY φ p k l` at `h = 0` when `φ` is $C^2$ at `p`. -/
theorem contDiffAt_meshTangentAvgY
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {p : EuclideanSpace ℝ (Fin 2)}
    (hφ : ContDiffAt ℝ 2 φ p) (k l : ℤ) : ContDiffAt ℝ 1 (meshTangentAvgY φ p k l) 0 := by
  have hswap := contDiffAt_meshTangentAvg_aux (k := 1) hφ l k
    (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
    single_one_norm single_zero_norm
  refine hswap.congr_of_eventuallyEq (Eventually.of_forall fun h ↦ ?_)
  rw [meshTangentAvgY_def]; congr 1 with t
  rw [add_assoc p (((k : ℝ) * h) • _), add_comm (((k : ℝ) * h) • _), ← add_assoc]

/-- Differentiability of `meshTangentAvgX φ p k l` at `h = 0` when `φ` is $C^2$ at `p`. -/
theorem differentiableAt_meshTangentAvgX
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {p : EuclideanSpace ℝ (Fin 2)}
    (hφ : ContDiffAt ℝ 2 φ p) (k l : ℤ) : DifferentiableAt ℝ (meshTangentAvgX φ p k l) 0 :=
  (contDiffAt_meshTangentAvgX hφ k l).differentiableAt one_ne_zero

/-- Differentiability of `meshTangentAvgY φ p k l` at `h = 0` when `φ` is $C^2$ at `p`. -/
theorem differentiableAt_meshTangentAvgY
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {p : EuclideanSpace ℝ (Fin 2)}
    (hφ : ContDiffAt ℝ 2 φ p) (k l : ℤ) : DifferentiableAt ℝ (meshTangentAvgY φ p k l) 0 :=
  (contDiffAt_meshTangentAvgY hφ k l).differentiableAt one_ne_zero

/-- Continuity of `meshTangentAvgX φ p k l` at `h = 0` when `φ` is $C^2$ at `p`. -/
theorem continuousAt_meshTangentAvgX
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {p : EuclideanSpace ℝ (Fin 2)}
    (hφ : ContDiffAt ℝ 2 φ p) (k l : ℤ) : ContinuousAt (meshTangentAvgX φ p k l) 0 :=
  (contDiffAt_meshTangentAvgX hφ k l).continuousAt

/-- Continuity of `meshTangentAvgY φ p k l` at `h = 0` when `φ` is $C^2$ at `p`. -/
theorem continuousAt_meshTangentAvgY
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {p : EuclideanSpace ℝ (Fin 2)}
    (hφ : ContDiffAt ℝ 2 φ p) (k l : ℤ) : ContinuousAt (meshTangentAvgY φ p k l) 0 :=
  (contDiffAt_meshTangentAvgY hφ k l).continuousAt

/-- Nonvanishing of basis directional derivatives from nonzero Jacobian determinant at `p`. -/
theorem fderiv_basis_ne_zero_of_det_ne_zero
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {p : EuclideanSpace ℝ (Fin 2)}
    (hdet : (fderiv ℝ φ p (EuclideanSpace.single 0 1)) 0 *
        (fderiv ℝ φ p (EuclideanSpace.single 1 1)) 1 -
      (fderiv ℝ φ p (EuclideanSpace.single 0 1)) 1 *
        (fderiv ℝ φ p (EuclideanSpace.single 1 1)) 0 ≠ 0) :
    fderiv ℝ φ p (EuclideanSpace.single 0 1) ≠ 0 ∧
      fderiv ℝ φ p (EuclideanSpace.single 1 1) ≠ 0 := by
  constructor <;> intro h0 <;> apply hdet <;> simp [h0]

/-- Nonvanishing of `meshTangentAvgX φ p k l 0` when the Jacobian determinant at `p` is nonzero.
-/
theorem meshTangentAvgX_zero_ne_zero
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {p : EuclideanSpace ℝ (Fin 2)}
    (hdet : (fderiv ℝ φ p (EuclideanSpace.single 0 1)) 0 *
        (fderiv ℝ φ p (EuclideanSpace.single 1 1)) 1 -
      (fderiv ℝ φ p (EuclideanSpace.single 0 1)) 1 *
        (fderiv ℝ φ p (EuclideanSpace.single 1 1)) 0 ≠ 0) (k l : ℤ) :
    meshTangentAvgX φ p k l 0 ≠ 0 := by
  rw [meshTangentAvgX_zero]; exact (fderiv_basis_ne_zero_of_det_ne_zero hdet).1

/-- Nonvanishing of `meshTangentAvgY φ p k l 0` when the Jacobian determinant at `p` is nonzero.
-/
theorem meshTangentAvgY_zero_ne_zero
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {p : EuclideanSpace ℝ (Fin 2)}
    (hdet : (fderiv ℝ φ p (EuclideanSpace.single 0 1)) 0 *
        (fderiv ℝ φ p (EuclideanSpace.single 1 1)) 1 -
      (fderiv ℝ φ p (EuclideanSpace.single 0 1)) 1 *
        (fderiv ℝ φ p (EuclideanSpace.single 1 1)) 0 ≠ 0) (k l : ℤ) :
    meshTangentAvgY φ p k l 0 ≠ 0 := by
  rw [meshTangentAvgY_zero]; exact (fderiv_basis_ne_zero_of_det_ne_zero hdet).2

/-- First-order displacement estimate `meshNode φ p k l h - φ p = O(h)` when `φ` is $C^1$ at `p`.
-/
theorem meshNode_isBigO_sub {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : EuclideanSpace ℝ (Fin 2)} (hφ : ContDiffAt ℝ 1 φ p) (k l : ℤ) :
    (fun h ↦ meshNode φ p k l h - φ p) =O[𝓝 (0 : ℝ)] id := by
  have hdiff : DifferentiableAt ℝ (fun h : ℝ ↦ meshNode φ p k l h) 0 := by
    have hφd : DifferentiableAt ℝ φ (p + ((k : ℝ) * 0) • EuclideanSpace.single 0 1 +
        ((l : ℝ) * 0) • EuclideanSpace.single 1 1) := by
      simpa using (hφ.differentiableAt one_ne_zero)
    exact hφd.comp 0 (by fun_prop)
  have hbo : (fun h : ℝ ↦ meshNode φ p k l h - meshNode φ p k l 0) =O[𝓝 (0 : ℝ)]
      fun h : ℝ ↦ h - 0 := hdiff.isBigO_sub
  exact hbo.congr' (Eventually.of_forall fun h ↦ by rw [meshNode_zero])
    (Eventually.of_forall fun h ↦ by simp)

/-- Directed horizontal edge vector satisfies `meshEdgeVecX φ p k l h = O(h)` as `h → 0`. -/
theorem mesh_edgeVecX_isBigO {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : EuclideanSpace ℝ (Fin 2)} (hφ : ContDiffAt ℝ 1 φ p) (k l : ℤ) :
    meshEdgeVecX φ p k l =O[𝓝 (0 : ℝ)] id := by
  have hsub : (fun h ↦ meshNode φ p (k + 1) l h - meshNode φ p k l h) =
      fun h ↦ (meshNode φ p (k + 1) l h - φ p) - (meshNode φ p k l h - φ p) := by
    ext h; abel_nf
  rw [show meshEdgeVecX φ p k l = fun h ↦ meshNode φ p (k + 1) l h - meshNode φ p k l h from rfl,
    hsub]
  exact (meshNode_isBigO_sub hφ (k + 1) l).sub (meshNode_isBigO_sub hφ k l)

/-- Directed vertical edge vector satisfies `meshEdgeVecY φ p k l h = O(h)` as `h → 0`. -/
theorem mesh_edgeVecY_isBigO {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : EuclideanSpace ℝ (Fin 2)} (hφ : ContDiffAt ℝ 1 φ p) (k l : ℤ) :
    meshEdgeVecY φ p k l =O[𝓝 (0 : ℝ)] id := by
  have hsub : (fun h ↦ meshNode φ p k (l + 1) h - meshNode φ p k l h) =
      fun h ↦ (meshNode φ p k (l + 1) h - φ p) - (meshNode φ p k l h - φ p) := by
    ext h; abel_nf
  rw [show meshEdgeVecY φ p k l = fun h ↦ meshNode φ p k (l + 1) h - meshNode φ p k l h from rfl,
    hsub]
  exact (meshNode_isBigO_sub hφ k (l + 1)).sub (meshNode_isBigO_sub hφ k l)

/-- Lemma 1, part 1: horizontal edge lengths satisfy
`L_{k+1/2, l} = O(h)` as `h → 0`. -/
theorem mesh_edgeLenX_isBigO {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : EuclideanSpace ℝ (Fin 2)} (hφ : ContDiffAt ℝ 1 φ p) (k l : ℤ) :
    meshEdgeLenX φ p k l =O[𝓝 (0 : ℝ)] id :=
  (mesh_edgeVecX_isBigO hφ k l).norm_left

/-- Lemma 1, part 1: vertical edge lengths satisfy
`L_{k, l+1/2} = O(h)` as `h → 0`. -/
theorem mesh_edgeLenY_isBigO {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : EuclideanSpace ℝ (Fin 2)} (hφ : ContDiffAt ℝ 1 φ p) (k l : ℤ) :
    meshEdgeLenY φ p k l =O[𝓝 (0 : ℝ)] id :=
  (mesh_edgeVecY_isBigO hφ k l).norm_left

private lemma diff_isBigO_of_differentiableAt_zero {T₀ T₁ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hT₀ : DifferentiableAt ℝ T₀ 0) (hT₁ : DifferentiableAt ℝ T₁ 0) (heq : T₁ 0 = T₀ 0) :
    (fun h ↦ T₁ h - T₀ h) =O[𝓝 (0 : ℝ)] id := by
  have h1 : (fun h ↦ T₁ h - T₀ 0) =O[𝓝 (0 : ℝ)] id :=
    hT₁.isBigO_sub.congr' (Eventually.of_forall fun h ↦ by rw [heq])
      (Eventually.of_forall fun h ↦ by simp)
  have h0 : (fun h ↦ T₀ h - T₀ 0) =O[𝓝 (0 : ℝ)] id :=
    hT₀.isBigO_sub.congr' EventuallyEq.rfl (Eventually.of_forall fun h ↦ by simp)
  refine (h1.sub h0).congr_left fun h ↦ by abel_nf

private lemma edgeLen_diff_isBigO_of_tangentAvg
    {V₀ V₁ T₀ T₁ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hV₀ : ∀ᶠ h in 𝓝 (0 : ℝ), V₀ h = h • T₀ h)
    (hV₁ : ∀ᶠ h in 𝓝 (0 : ℝ), V₁ h = h • T₁ h)
    (hT : (fun h ↦ T₁ h - T₀ h) =O[𝓝 (0 : ℝ)] id) :
    (fun h ↦ ‖V₁ h‖ - ‖V₀ h‖) =O[𝓝 (0 : ℝ)] (· ^ 2) := by
  have hmul : (fun h ↦ h • (T₁ h - T₀ h)) =O[𝓝 (0 : ℝ)] fun h : ℝ ↦ h ^ 2 :=
    ((isBigO_refl (id : ℝ → ℝ) (𝓝 (0 : ℝ))).smul hT).congr_right fun h ↦ by simp [sq]
  have hvec : (fun h ↦ V₁ h - V₀ h) =O[𝓝 (0 : ℝ)] (· ^ 2) := by
    refine hmul.congr' ?_ EventuallyEq.rfl
    filter_upwards [hV₁, hV₀] with h h1 h0; rw [h1, h0, smul_sub]
  exact (isBigO_of_le _ fun h ↦ by
    simpa [Real.norm_eq_abs] using abs_norm_sub_norm_le (V₁ h) (V₀ h)).trans hvec

/-- Lemma 1, part 2: opposite horizontal edge lengths satisfy
`L_{k+1/2, l+1} - L_{k+1/2, l} = O(h^2)` as `h → 0`. -/
theorem mesh_edgeLenX_diff_isBigO {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : EuclideanSpace ℝ (Fin 2)} (hφ : ContDiffAt ℝ 2 φ p) (k l : ℤ) :
    (fun h ↦ meshEdgeLenX φ p k (l + 1) h - meshEdgeLenX φ p k l h) =O[𝓝 (0 : ℝ)] (· ^ 2) :=
  edgeLen_diff_isBigO_of_tangentAvg
    (eventually_meshEdgeVecX_eq_smul_tangentAvgX (hφ.of_le (by norm_num)) k l)
    (eventually_meshEdgeVecX_eq_smul_tangentAvgX (hφ.of_le (by norm_num)) k (l + 1))
    (diff_isBigO_of_differentiableAt_zero (differentiableAt_meshTangentAvgX hφ k l)
      (differentiableAt_meshTangentAvgX hφ k (l + 1)) (by simp))

/-- Lemma 1, part 2: opposite vertical edge lengths satisfy
`L_{k+1, l+1/2} - L_{k, l+1/2} = O(h^2)` as `h → 0`. -/
theorem mesh_edgeLenY_diff_isBigO {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : EuclideanSpace ℝ (Fin 2)} (hφ : ContDiffAt ℝ 2 φ p) (k l : ℤ) :
    (fun h ↦ meshEdgeLenY φ p (k + 1) l h - meshEdgeLenY φ p k l h) =O[𝓝 (0 : ℝ)] (· ^ 2) :=
  edgeLen_diff_isBigO_of_tangentAvg
    (eventually_meshEdgeVecY_eq_smul_tangentAvgY (hφ.of_le (by norm_num)) k l)
    (eventually_meshEdgeVecY_eq_smul_tangentAvgY (hφ.of_le (by norm_num)) (k + 1) l)
    (diff_isBigO_of_differentiableAt_zero (differentiableAt_meshTangentAvgY hφ k l)
      (differentiableAt_meshTangentAvgY hφ (k + 1) l) (by simp))

private lemma unitVector_sub_le {u v : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0) (hv : v ≠ 0) :
    ‖‖u‖⁻¹ • u - ‖v‖⁻¹ • v‖ ≤ 2 * ‖u‖⁻¹ * ‖u - v‖ := by
  have hu0 : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  have hv0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hdecomp : ‖u‖⁻¹ • u - ‖v‖⁻¹ • v = ‖u‖⁻¹ • (u - v) + (‖u‖⁻¹ - ‖v‖⁻¹) • v := by
    rw [smul_sub, sub_smul]; abel
  have hdiff : |‖u‖⁻¹ - ‖v‖⁻¹| * ‖v‖ ≤ ‖u‖⁻¹ * ‖u - v‖ := by
    rw [inv_sub_inv hu0 hv0, abs_div, abs_mul, abs_of_pos (norm_pos_iff.mpr hu),
      abs_of_pos (norm_pos_iff.mpr hv)]
    have hcancel : |‖v‖ - ‖u‖| / (‖u‖ * ‖v‖) * ‖v‖ = ‖u‖⁻¹ * |‖u‖ - ‖v‖| := by
      rw [abs_sub_comm ‖v‖ ‖u‖]; field_simp [hu0, hv0]
    rw [hcancel]
    exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le u v) (inv_nonneg.mpr (norm_nonneg u))
  calc ‖‖u‖⁻¹ • u - ‖v‖⁻¹ • v‖
      = ‖‖u‖⁻¹ • (u - v) + (‖u‖⁻¹ - ‖v‖⁻¹) • v‖ := by rw [hdecomp]
    _ ≤ ‖‖u‖⁻¹ • (u - v)‖ + ‖(‖u‖⁻¹ - ‖v‖⁻¹) • v‖ := norm_add_le _ _
    _ = ‖u‖⁻¹ * ‖u - v‖ + |‖u‖⁻¹ - ‖v‖⁻¹| * ‖v‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg u))]
    _ ≤ ‖u‖⁻¹ * ‖u - v‖ + ‖u‖⁻¹ * ‖u - v‖ := add_le_add_right hdiff (‖u‖⁻¹ * ‖u - v‖)
    _ = 2 * ‖u‖⁻¹ * ‖u - v‖ := by ring

private lemma normalized_rotNeg90_smul {h : ℝ} (hh : h ≠ 0) (T : EuclideanSpace ℝ (Fin 2)) :
    ‖h • T‖⁻¹ • rotNeg90 (h • T) =
      (if 0 < h then (1 : ℝ) else -1) • (‖T‖⁻¹ • rotNeg90 T) := by
  rw [rotNeg90_smul, norm_smul, Real.norm_eq_abs, mul_inv, smul_smul, smul_smul]
  congr 1
  split_ifs with hpos
  · rw [abs_of_pos hpos]; field_simp [hh]
  · have hneg : h < 0 := lt_of_le_of_ne (not_lt.mp hpos) hh
    rw [abs_of_neg hneg]; field_simp [hh]

private lemma normal_diff_isBigO_of_tangentAvg {V₀ V₁ T₀ T₁ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hV₀ : ∀ᶠ h in 𝓝 (0 : ℝ), V₀ h = h • T₀ h) (hV₁ : ∀ᶠ h in 𝓝 (0 : ℝ), V₁ h = h • T₁ h)
    (hT₀_ne : T₀ 0 ≠ 0) (hT₁_ne : T₁ 0 ≠ 0) (hT₀_cont : ContinuousAt T₀ 0)
    (hT₁_cont : ContinuousAt T₁ 0) (hdiff : (fun h ↦ T₁ h - T₀ h) =O[𝓝 (0 : ℝ)] id) :
    (fun h ↦ ‖V₁ h‖⁻¹ • rotNeg90 (V₁ h) - ‖V₀ h‖⁻¹ • rotNeg90 (V₀ h)) =O[𝓝 (0 : ℝ)]
      id := by
  let c : ℝ := ‖T₀ 0‖ / 2
  have hc : 0 < c := half_pos (norm_pos_iff.mpr hT₀_ne)
  have hev_T₀ : ∀ᶠ h in 𝓝 (0 : ℝ), c < ‖T₀ h‖ :=
    hT₀_cont.norm.tendsto.eventually
      (lt_mem_nhds (by dsimp [c]; linarith [norm_pos_iff.mpr hT₀_ne]))
  have hev_T₁ : ∀ᶠ h in 𝓝 (0 : ℝ), T₁ h ≠ 0 := hT₁_cont.eventually_ne hT₁_ne
  obtain ⟨C, hC⟩ := hdiff.bound
  let C' : ℝ := max C 0
  refine isBigO_iff.2 ⟨2 * c⁻¹ * C', ?_⟩
  filter_upwards [hV₁, hV₀, hev_T₀, hev_T₁, hC] with h hv1 hv0 hc0 hne1 hC_h
  by_cases hh0 : h = 0
  · subst hh0; simp only [hv1, hv0, zero_smul, norm_zero, inv_zero, rotNeg90_zero, sub_self,
      id_eq]; positivity
  · have hT₀_nz : T₀ h ≠ 0 := norm_pos_iff.mp (lt_trans hc hc0)
    have hnorm1 : ‖V₁ h‖⁻¹ • rotNeg90 (V₁ h) =
        (if 0 < h then (1 : ℝ) else -1) • (‖T₁ h‖⁻¹ • rotNeg90 (T₁ h)) := by
      rw [hv1]; exact normalized_rotNeg90_smul hh0 (T₁ h)
    have hnorm0 : ‖V₀ h‖⁻¹ • rotNeg90 (V₀ h) =
        (if 0 < h then (1 : ℝ) else -1) • (‖T₀ h‖⁻¹ • rotNeg90 (T₀ h)) := by
      rw [hv0]; exact normalized_rotNeg90_smul hh0 (T₀ h)
    rw [hnorm1, hnorm0, ← smul_sub, norm_smul, Real.norm_eq_abs,
      show |(if 0 < h then (1 : ℝ) else -1)| = 1 by split_ifs <;> norm_num, one_mul]
    have hunit := unitVector_sub_le (u := rotNeg90 (T₀ h)) (v := rotNeg90 (T₁ h))
      (fun hq ↦ hT₀_nz (by simpa using congrArg rot90 hq))
      (fun hq ↦ hne1 (by simpa using congrArg rot90 hq))
    rw [norm_rotNeg90, norm_rotNeg90, ← rotNeg90_sub, norm_rotNeg90] at hunit
    rw [norm_sub_rev (‖T₁ h‖⁻¹ • rotNeg90 (T₁ h)) (‖T₀ h‖⁻¹ • rotNeg90 (T₀ h))]
    calc ‖‖T₀ h‖⁻¹ • rotNeg90 (T₀ h) - ‖T₁ h‖⁻¹ • rotNeg90 (T₁ h)‖
        ≤ 2 * ‖T₀ h‖⁻¹ * ‖T₀ h - T₁ h‖ := hunit
      _ = 2 * ‖T₀ h‖⁻¹ * ‖T₁ h - T₀ h‖ := by rw [norm_sub_rev]
      _ ≤ 2 * c⁻¹ * (C' * ‖h‖) := by
        have hinv : ‖T₀ h‖⁻¹ ≤ c⁻¹ := inv_anti₀ hc hc0.le
        have hC_h' : ‖T₁ h - T₀ h‖ ≤ C' * ‖h‖ :=
          hC_h.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _))
        have hC'_nn : 0 ≤ C' := le_max_right C 0
        gcongr
      _ = 2 * c⁻¹ * C' * ‖id h‖ := by simp only [id_eq]; ring

/-- Lemma 1, part 3: opposite horizontal edge normals satisfy
`n_{k+1/2, l+1} - n_{k+1/2, l} = O(h)` as `h → 0` when `φ` is $C^2$ at `p` with invertible
differential `Dφ(p)`. -/
theorem mesh_edgeNormalX_diff_isBigO
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {p : EuclideanSpace ℝ (Fin 2)}
    (hφ : ContDiffAt ℝ 2 φ p)
    (hdet : (fderiv ℝ φ p (EuclideanSpace.single 0 1)) 0 *
        (fderiv ℝ φ p (EuclideanSpace.single 1 1)) 1 -
      (fderiv ℝ φ p (EuclideanSpace.single 0 1)) 1 *
        (fderiv ℝ φ p (EuclideanSpace.single 1 1)) 0 ≠ 0) (k l : ℤ) :
    (fun h ↦ meshEdgeNormalX φ p k (l + 1) h - meshEdgeNormalX φ p k l h) =O[𝓝 (0 : ℝ)] id :=
  normal_diff_isBigO_of_tangentAvg
    (eventually_meshEdgeVecX_eq_smul_tangentAvgX (hφ.of_le (by norm_num)) k l)
    (eventually_meshEdgeVecX_eq_smul_tangentAvgX (hφ.of_le (by norm_num)) k (l + 1))
    (meshTangentAvgX_zero_ne_zero hdet k l) (meshTangentAvgX_zero_ne_zero hdet k (l + 1))
    (continuousAt_meshTangentAvgX hφ k l) (continuousAt_meshTangentAvgX hφ k (l + 1))
    (diff_isBigO_of_differentiableAt_zero (differentiableAt_meshTangentAvgX hφ k l)
      (differentiableAt_meshTangentAvgX hφ k (l + 1)) (by simp))

/-- Lemma 1, part 3: opposite vertical edge normals satisfy
`n_{k+1, l+1/2} - n_{k, l+1/2} = O(h)` as `h → 0` when `φ` is $C^2$ at `p` with invertible
differential `Dφ(p)`. -/
theorem mesh_edgeNormalY_diff_isBigO
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {p : EuclideanSpace ℝ (Fin 2)}
    (hφ : ContDiffAt ℝ 2 φ p)
    (hdet : (fderiv ℝ φ p (EuclideanSpace.single 0 1)) 0 *
        (fderiv ℝ φ p (EuclideanSpace.single 1 1)) 1 -
      (fderiv ℝ φ p (EuclideanSpace.single 0 1)) 1 *
        (fderiv ℝ φ p (EuclideanSpace.single 1 1)) 0 ≠ 0) (k l : ℤ) :
    (fun h ↦ meshEdgeNormalY φ p (k + 1) l h - meshEdgeNormalY φ p k l h) =O[𝓝 (0 : ℝ)] id :=
  normal_diff_isBigO_of_tangentAvg
    (eventually_meshEdgeVecY_eq_smul_tangentAvgY (hφ.of_le (by norm_num)) k l)
    (eventually_meshEdgeVecY_eq_smul_tangentAvgY (hφ.of_le (by norm_num)) (k + 1) l)
    (meshTangentAvgY_zero_ne_zero hdet k l) (meshTangentAvgY_zero_ne_zero hdet (k + 1) l)
    (continuousAt_meshTangentAvgY hφ k l) (continuousAt_meshTangentAvgY hφ (k + 1) l)
    (diff_isBigO_of_differentiableAt_zero (differentiableAt_meshTangentAvgY hφ k l)
      (differentiableAt_meshTangentAvgY hφ (k + 1) l) (by simp))

end MeshAsymptotics

/-! ### Section 3: Smooth-Homeomorphism Counterexample to Lemma 1(3) -/

section Counterexample

/-- A $C^\infty$ homeomorphism `(x, y) ↦ (x^3, y (1 + x^2))` of `ℝ^2` with degenerate
differential at `(0, 0)`, refuting the $O(h)$ normal-difference estimate when `Dφ` is singular. -/
def cuspHomeo (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 0 ^ 3, x 1 * (1 + x 0 ^ 2)]
theorem cuspHomeo_def (x : EuclideanSpace ℝ (Fin 2)) :
    cuspHomeo x = WithLp.toLp 2 ![x 0 ^ 3, x 1 * (1 + x 0 ^ 2)] := by rfl
@[simp, grind =] theorem cuspHomeo_zero (x : EuclideanSpace ℝ (Fin 2)) :
    cuspHomeo x 0 = x 0 ^ 3 := by rfl
@[simp, grind =] theorem cuspHomeo_one (x : EuclideanSpace ℝ (Fin 2)) :
    cuspHomeo x 1 = x 1 * (1 + x 0 ^ 2) := by rfl

/-- `cuspHomeo` is $C^\infty$ on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_cuspHomeo : ContDiff ℝ ∞ cuspHomeo :=
  contDiff_toLp2 ((contDiff_coord 0).pow 3)
    ((contDiff_coord 1).mul (contDiff_const.add ((contDiff_coord 0).pow 2)))

/-- Real cube root function `x ↦ sign(x) |x|^{1/3}` used for `cuspHomeoEquiv`. -/
def realCbrt (y : ℝ) : ℝ := if 0 ≤ y then y ^ (1 / 3 : ℝ) else -((-y) ^ (1 / 3 : ℝ))
theorem realCbrt_def (y : ℝ) :
    realCbrt y = if 0 ≤ y then y ^ (1 / 3 : ℝ) else -((-y) ^ (1 / 3 : ℝ)) := by rfl

@[simp, grind =] theorem realCbrt_pow_three (y : ℝ) : realCbrt y ^ 3 = y := by
  rw [realCbrt_def]
  split_ifs with hy
  · rw [← Real.rpow_natCast (y ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul hy]; norm_num
  · have hny : 0 ≤ -y := by linarith
    have hpow : ((-y) ^ (1 / 3 : ℝ)) ^ 3 = -y := by
      rw [← Real.rpow_natCast ((-y) ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul hny]; norm_num
    rw [show (-((-y) ^ (1 / 3 : ℝ))) ^ 3 = -(((-y) ^ (1 / 3 : ℝ)) ^ 3) by ring, hpow]; ring

@[simp, grind =] theorem realCbrt_cube (x : ℝ) : realCbrt (x ^ 3) = x := by
  rw [realCbrt_def]
  split_ifs with hx3
  · have hx : 0 ≤ x := by
      by_contra hlt; have : x ^ 3 < 0 := Odd.pow_neg (by decide) (lt_of_not_ge hlt); linarith
    rw [← Real.rpow_natCast x 3, ← Real.rpow_mul hx]; norm_num
  · have hx' : x < 0 := by by_contra hge; exact hx3 (pow_nonneg (le_of_not_gt hge) 3)
    have hnx : 0 ≤ -x := by linarith
    rw [show -(x ^ 3) = (-x) ^ 3 by ring, ← Real.rpow_natCast (-x) 3, ← Real.rpow_mul hnx]
    norm_num

theorem continuous_realCbrt : Continuous realCbrt := by
  have h1 : ContinuousOn (fun y : ℝ ↦ y ^ (1 / 3 : ℝ)) {y : ℝ | 0 ≤ y} :=
    (Real.continuous_rpow_const (by norm_num)).continuousOn
  have h2 : ContinuousOn (fun y : ℝ ↦ -((-y) ^ (1 / 3 : ℝ))) {y : ℝ | y ≤ 0} :=
    (((Real.continuous_rpow_const (by norm_num)).comp continuous_neg).neg).continuousOn
  change Continuous (fun y : ℝ ↦ if 0 ≤ y then y ^ (1 / 3 : ℝ) else -((-y) ^ (1 / 3 : ℝ)))
  exact continuous_if_le continuous_const continuous_id h1 h2 fun y hy ↦ by subst hy; simp

/-- Explicit homeomorphism witness `EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2)`
for `cuspHomeo`, whose continuous inverse uses `realCbrt`. -/
def cuspHomeoEquiv : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) where
  toFun := cuspHomeo
  invFun y := WithLp.toLp 2 ![realCbrt (y 0), y 1 / (1 + realCbrt (y 0) ^ 2)]
  left_inv x := by
    ext i; fin_cases i
    · simp
    · change (cuspHomeo x) 1 / (1 + realCbrt ((cuspHomeo x) 0) ^ 2) = x 1
      rw [cuspHomeo_one, cuspHomeo_zero, realCbrt_cube]
      have hpos : 1 + x 0 ^ 2 ≠ 0 := by positivity
      field_simp [hpos]
  right_inv y := by
    ext i; fin_cases i
    · simp
    · change (y 1 / (1 + realCbrt (y 0) ^ 2)) * (1 + realCbrt (y 0) ^ 2) = y 1
      have hpos : 1 + realCbrt (y 0) ^ 2 ≠ 0 := by positivity
      field_simp [hpos]
  continuous_toFun := contDiff_cuspHomeo.continuous
  continuous_invFun := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact continuous_realCbrt.comp (contDiff_coord 0).continuous
    · have hc0 : Continuous fun y : EuclideanSpace ℝ (Fin 2) ↦ realCbrt (y 0) :=
        continuous_realCbrt.comp (contDiff_coord 0).continuous
      exact (contDiff_coord 1).continuous.div (continuous_const.add (hc0.pow 2)) fun y ↦ by
        positivity

/-- Exact constant norm `√(2 - √2)` of the opposite-edge normal difference for `cuspHomeo` at
`(0, 0)` for every `h > 0`. -/
theorem norm_sub_meshEdgeNormalX_cuspHomeo {h : ℝ} (hh : 0 < h) :
    ‖meshEdgeNormalX cuspHomeo 0 0 1 h - meshEdgeNormalX cuspHomeo 0 0 0 h‖ =
      Real.sqrt (2 - Real.sqrt 2) := by
  have hv0 : meshEdgeVecX cuspHomeo 0 0 0 h = WithLp.toLp 2 ![h ^ 3, 0] := by
    ext i; fin_cases i <;>
      simp [meshEdgeVecX_def, meshNode_def, cuspHomeo_def, EuclideanSpace.single]
  have hv1 : meshEdgeVecX cuspHomeo 0 0 1 h = WithLp.toLp 2 ![h ^ 3, h ^ 3] := by
    ext i; fin_cases i
    · simp [meshEdgeVecX_def, meshNode_def, cuspHomeo_def, EuclideanSpace.single]
    · simp [meshEdgeVecX_def, meshNode_def, cuspHomeo_def, EuclideanSpace.single]; ring
  have hl0 : meshEdgeLenX cuspHomeo 0 0 0 h = h ^ 3 := by
    rw [meshEdgeLenX_def, hv0]
    have hsq : ‖WithLp.toLp 2 ![h ^ 3, (0 : ℝ)]‖ ^ 2 = (h ^ 3) ^ 2 := by simp [norm_sq_e2]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![h ^ 3, (0 : ℝ)]), pow_nonneg hh.le 3]
  have hl1 : meshEdgeLenX cuspHomeo 0 0 1 h = Real.sqrt 2 * h ^ 3 := by
    rw [meshEdgeLenX_def, hv1]
    have hsq : ‖WithLp.toLp 2 ![h ^ 3, h ^ 3]‖ ^ 2 = (Real.sqrt 2 * h ^ 3) ^ 2 := by
      simp only [norm_sq_e2, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
    nlinarith [norm_nonneg (WithLp.toLp 2 ![h ^ 3, h ^ 3]),
      mul_nonneg (Real.sqrt_nonneg 2) (pow_nonneg hh.le 3)]
  have hn0 : meshEdgeNormalX cuspHomeo 0 0 0 h = WithLp.toLp 2 ![0, -1] := by
    rw [meshEdgeNormalX_def, hl0, hv0, rotNeg90_def]
    ext i; fin_cases i <;> simp [hh.ne']
  have hn1 : meshEdgeNormalX cuspHomeo 0 0 1 h =
      WithLp.toLp 2 ![(Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹] := by
    rw [meshEdgeNormalX_def, hl1, hv1, rotNeg90_def]
    have hh3 : h ^ 3 ≠ 0 := pow_ne_zero 3 hh.ne'
    ext i; fin_cases i
    · change (Real.sqrt 2 * h ^ 3)⁻¹ * (h ^ 3) = (Real.sqrt 2)⁻¹; field_simp [hh3]
    · change (Real.sqrt 2 * h ^ 3)⁻¹ * (-(h ^ 3)) = -(Real.sqrt 2)⁻¹; field_simp [hh3]
  rw [hn1, hn0]
  have hsq : ‖WithLp.toLp 2 ![(Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹] -
      WithLp.toLp 2 ![(0 : ℝ), -1]‖ ^ 2 = 2 - Real.sqrt 2 := by
    simp only [norm_sq_e2, PiLp.sub_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hs2 : Real.sqrt 2 ≠ 0 := by positivity
    have hrt : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [hs2]; nlinarith [hrt]
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

/-- Counterexample showing Lemma 1(3) fails when `φ` is only assumed to be a smooth homeomorphism
without invertible differential at `p`. -/
theorem not_isBigO_meshEdgeNormalX_diff_cuspHomeo :
    ¬ (fun h ↦ meshEdgeNormalX cuspHomeo 0 0 1 h - meshEdgeNormalX cuspHomeo 0 0 0 h) =O[𝓝[>] 0]
        id := by
  intro hbo
  have hlim : Tendsto
      (fun h ↦ meshEdgeNormalX cuspHomeo 0 0 1 h - meshEdgeNormalX cuspHomeo 0 0 0 h)
      (𝓝[>] 0) (𝓝 0) :=
    hbo.trans_tendsto (continuous_id.tendsto' 0 0 rfl |>.mono_left nhdsWithin_le_nhds)
  have hnorm : Tendsto
      (fun h ↦ ‖meshEdgeNormalX cuspHomeo 0 0 1 h - meshEdgeNormalX cuspHomeo 0 0 0 h‖)
      (𝓝[>] 0) (𝓝 0) := by simpa using hlim.norm
  have hc : Tendsto (fun _ : ℝ ↦ Real.sqrt (2 - Real.sqrt 2)) (𝓝[>] 0) (𝓝 0) :=
    hnorm.congr'
      (eventually_nhdsWithin_of_forall fun _ hh ↦ norm_sub_meshEdgeNormalX_cuspHomeo hh)
  have hpos : 0 < 2 - Real.sqrt 2 := by
    have : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  exact (Real.sqrt_pos.mpr hpos).ne' (tendsto_const_nhds_iff.mp hc)

end Counterexample

end LagrangianMCV

end Papers.arxiv_2605_04660

end
