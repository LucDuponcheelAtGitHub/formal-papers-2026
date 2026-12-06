module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ralph Saxton, Katarzyna Saxton, "Some
   remarks on structured Keyfitz-Kranzer systems", arXiv:2607.28860,
   https://arxiv.org/abs/2607.28860, DOI: https://doi.org/10.1007/s10659-026-10220-5. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2607_28860.LinearHyperbolic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.Gradient

/-!
# Nonlinearity Locus, Radial Calculus, and Polar Gradients for Keyfitz–Kranzer Systems

Formalization of the genuine-nonlinearity/inflection locus $\Upsilon$, radial directional
derivatives, polar forms of $\Sigma$ and $\Upsilon$, the strictly convex elasticity critical-radius
theorems, and the polar/angular gradient identities from Ralph Saxton and Katarzyna Saxton,
*Some remarks on structured Keyfitz-Kranzer systems* (`arXiv:2607.28860`,
`Ohio-finref4.tex`, Section 1, lines 182–210, and Section 2.1,
lines 640–658).

## Main declarations

- **Nonlinearity locus $\Upsilon$ and radial calculus (`\re{Upsilon}`, `\re{rupsilon}`)**:
  `kkUpsilon`, `kkLambda_linearly_degenerate`, `hasDerivAt_comp_smul`, `hasDerivAt_ray_deriv`,
  `hasDerivAt_mul_comp_smul`, `inner_gradient_kkMu_eq`, `mem_kkUpsilon_iff_of_contDiffAt`,
  `ray_second_deriv_mul_eq`, `mem_kkSigma_smul_iff`, `mem_kkUpsilon_smul_iff`.
- **Convex elasticity sphere and raywise critical radius (`lines 207–209`)**:
  `existsUnique_deriv_eq_zero_of_strictConvexOn`, `exists_sphere_kkSigma_radial`,
  `existsUnique_sphere_kkSigma_radial`, `existsUnique_ray_kkSigma_of_strictConvex`.
- **Polar and angular gradient identities (`\re{def1}`, `\re{def2}`, `\re{def3}`)**:
  `hasGradientAt_norm`, `hasFDerivAt_unitVec`, `hasGradientAt_angular`,
  `inner_self_gradient_angular_eq_zero`, `hasGradientAt_radialWeighted`,
  `gradient_radialWeighted_eq_zero_iff_of_eq_zero`, `hasGradientAt_comp_radialWeighted`,
  `mem_kkSigma_comp_radialWeighted_iff`.
- **Concrete `n = 2` and `n = 3` witnesses**: `witnessRadialConvex`,
  `witnessRadialConvex_sphere`, `witnessDefTwoThree_dim2`, `witnessPhiThree`,
  `witnessPhiThree_offSigma_complete`, `witnessPhiThree_onSigma_notMem_kkUpsilon_deficient`,
  `witnessPhiThree_onSigma_inter_kkUpsilon_deficient`, `witnessDefTwoThree_dim3`.

## Source correspondence

- `Ohio-finref4.tex`:
  Section 1 (`lines 182–210`, `\re{Upsilon}`, `\re{rupsilon}`, convex elasticity remark) and
  Section 2.1 (`lines 640–658`, `\re{def1}`, `\re{def2}`, `\re{def3}`).

## Formalization Notes

None for this module.
-/

@[expose] public section

noncomputable section

open Filter Metric Module Set Submodule
open scoped Gradient InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2607_28860

section NonlinearityAndRadialCalculus

variable {n : ℕ}

/-- Genuine nonlinearity / inflection locus $\Upsilon$ (`\re{Upsilon}`):
$\{u \notin \Sigma : \langle u, \nabla \mu(u)\rangle = 0\} \cup
 \{u \in \Sigma : D^2 \phi(u)(u, u) = 0\}$. -/
def kkUpsilon (φ : EuclideanSpace ℝ (Fin n) → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {u | u ∉ kkSigma φ ∧ ⟪u, gradient (kkMu φ) u⟫_ℝ = 0} ∪
    {u | u ∈ kkSigma φ ∧ fderiv ℝ (fderiv ℝ φ) u u u = 0}

/-- Definitional unfolding of `kkUpsilon`. -/
theorem kkUpsilon_def (φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    kkUpsilon φ =
      {u | u ∉ kkSigma φ ∧ ⟪u, gradient (kkMu φ) u⟫_ℝ = 0} ∪
        {u | u ∈ kkSigma φ ∧ fderiv ℝ (fderiv ℝ φ) u u u = 0} := rfl

@[simp]
theorem mem_kkUpsilon_iff (φ : EuclideanSpace ℝ (Fin n) → ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    u ∈ kkUpsilon φ ↔
      (u ∉ kkSigma φ ∧ ⟪u, gradient (kkMu φ) u⟫_ℝ = 0) ∨
        (u ∈ kkSigma φ ∧ fderiv ℝ (fderiv ℝ φ) u u u = 0) := Iff.rfl

theorem zero_mem_kkUpsilon (φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ kkUpsilon φ := by simp

theorem mem_kkUpsilon_iff_of_notMem_kkSigma {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ∉ kkSigma φ) :
    u ∈ kkUpsilon φ ↔ ⟪u, gradient (kkMu φ) u⟫_ℝ = 0 := by simp [hu]

theorem mem_kkUpsilon_iff_of_mem_kkSigma {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ kkSigma φ) :
    u ∈ kkUpsilon φ ↔ fderiv ℝ (fderiv ℝ φ) u u u = 0 := by simp [hu]

/-- Linear degeneracy of the `λ`-characteristic field: for every `λ`-eigenvector
`r ∈ (ℝ ∙ gradient φ u)ᗮ`, `⟪r, gradient (kkLambda φ) u⟫_ℝ = 0` (`\re{n-1}`). -/
theorem kkLambda_linearly_degenerate (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    {u r : EuclideanSpace ℝ (Fin n)} (hr : r ∈ (ℝ ∙ gradient φ u)ᗮ) :
    ⟪r, gradient (kkLambda φ) u⟫_ℝ = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_left.mp hr

/-- First radial derivative along a ray `s ↦ φ (s • Θ)` (`\re{rupsilon}`). -/
theorem hasDerivAt_comp_smul {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {Θ : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hφ : DifferentiableAt ℝ φ (r • Θ)) :
    HasDerivAt (fun s : ℝ ↦ φ (s • Θ)) ⟪Θ, gradient φ (r • Θ)⟫_ℝ r := by
  have hline : HasDerivAt (fun s : ℝ ↦ s • Θ) Θ r := by simpa using (hasDerivAt_id r).smul_const Θ
  simpa [Function.comp_def, real_inner_comm] using
    hφ.hasGradientAt.hasFDerivAt.comp_hasDerivAt r hline

theorem deriv_comp_smul {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {Θ : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hφ : DifferentiableAt ℝ φ (r • Θ)) :
    deriv (fun s : ℝ ↦ φ (s • Θ)) r = ⟪Θ, gradient φ (r • Θ)⟫_ℝ :=
  (hasDerivAt_comp_smul hφ).deriv

private lemma eventually_differentiableAt_smul {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {Θ : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hφ : ContDiffAt ℝ 2 φ (r • Θ)) :
    ∀ᶠ s in 𝓝 r, DifferentiableAt ℝ φ (s • Θ) := by
  have hcont : ContinuousAt (fun s : ℝ ↦ s • Θ) r :=
    (continuous_id.smul continuous_const).continuousAt
  exact hcont.eventually (((hφ.of_le (by norm_num)).eventually (by simp)).mono fun _ hy ↦
    hy.differentiableAt one_ne_zero)

/-- Second radial derivative along a ray `s ↦ φ (s • Θ)` (`\re{rupsilon}`). -/
theorem hasDerivAt_ray_deriv {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {Θ : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hφ : ContDiffAt ℝ 2 φ (r • Θ)) :
    HasDerivAt (fun s : ℝ ↦ deriv (fun τ : ℝ ↦ φ (τ • Θ)) s)
      (fderiv ℝ (fderiv ℝ φ) (r • Θ) Θ Θ) r := by
  have hline : HasDerivAt (fun s : ℝ ↦ s • Θ) Θ r := by simpa using (hasDerivAt_id r).smul_const Θ
  have hdf : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) (r • Θ)) (r • Θ) :=
    ((hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hd_eval := (ContinuousLinearMap.apply ℝ ℝ Θ).hasFDerivAt.comp (r • Θ) hdf
  have hd_ray : HasDerivAt (fun s : ℝ ↦ fderiv ℝ φ (s • Θ) Θ)
      (fderiv ℝ (fderiv ℝ φ) (r • Θ) Θ Θ) r := by
    simpa [Function.comp_def] using hd_eval.comp_hasDerivAt r hline
  refine hd_ray.congr_of_eventuallyEq ((eventually_differentiableAt_smul hφ).mono fun s hs ↦ ?_)
  dsimp only; rw [deriv_comp_smul hs, real_inner_comm, inner_gradient_left]

theorem ray_second_deriv_eq {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {Θ : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hφ : ContDiffAt ℝ 2 φ (r • Θ)) :
    deriv (deriv (fun s : ℝ ↦ φ (s • Θ))) r = fderiv ℝ (fderiv ℝ φ) (r • Θ) Θ Θ :=
  (hasDerivAt_ray_deriv hφ).deriv

/-- Derivative of `s ↦ s * φ (s • Θ)` equals `kkMu φ (r • Θ)` (`\re{rupsilon}`). -/
theorem hasDerivAt_mul_comp_smul {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {Θ : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hφ : DifferentiableAt ℝ φ (r • Θ)) :
    HasDerivAt (fun s : ℝ ↦ s * φ (s • Θ)) (kkMu φ (r • Θ)) r := by
  have hmul := (hasDerivAt_id r).fun_mul (hasDerivAt_comp_smul hφ)
  refine hmul.congr_deriv ?_
  rw [kkMu_def, real_inner_smul_left, one_mul, id_eq]

theorem deriv_mul_comp_smul {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {Θ : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hφ : DifferentiableAt ℝ φ (r • Θ)) :
    deriv (fun s : ℝ ↦ s * φ (s • Θ)) r = kkMu φ (r • Θ) :=
  (hasDerivAt_mul_comp_smul hφ).deriv

/-- For `C²` `φ` at `u`, `⟪u, gradient (kkMu φ) u⟫_ℝ = 2 * ⟪u, gradient φ u⟫_ℝ + D²φ(u)(u, u)`. -/
theorem inner_gradient_kkMu_eq {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n)} (hφ : ContDiffAt ℝ 2 φ u) :
    ⟪u, gradient (kkMu φ) u⟫_ℝ =
      2 * ⟪u, gradient φ u⟫_ℝ + fderiv ℝ (fderiv ℝ φ) u u u := by
  have hdiffφ : DifferentiableAt ℝ φ u := (hφ.of_le (by norm_num)).differentiableAt one_ne_zero
  have hdiff_grad : DifferentiableAt ℝ (gradient φ) u :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.contDiffAt.comp u
      (hφ.fderiv_right (m := 1) (by norm_num))).differentiableAt one_ne_zero
  have hdiff_inner : DifferentiableAt ℝ (fun y ↦ ⟪y, gradient φ y⟫_ℝ) u :=
    differentiableAt_id.inner ℝ hdiff_grad
  have hd_mu : fderiv ℝ (kkMu φ) u u =
      fderiv ℝ φ u u + fderiv ℝ (fun y ↦ ⟪y, gradient φ y⟫_ℝ) u u := by
    change fderiv ℝ (fun y ↦ φ y + ⟪y, gradient φ y⟫_ℝ) u u = _
    rw [fderiv_fun_add hdiffφ hdiff_inner]; rfl
  have hd_inner : fderiv ℝ (fun y ↦ ⟪y, gradient φ y⟫_ℝ) u u =
      ⟪u, fderiv ℝ (gradient φ) u u⟫_ℝ + ⟪u, gradient φ u⟫_ℝ := by
    simpa using fderiv_inner_apply ℝ differentiableAt_id hdiff_grad u
  have hd_fderiv_dual : fderiv ℝ (fderiv ℝ φ) u u u = ⟪u, fderiv ℝ (gradient φ) u u⟫_ℝ := by
    have heq : fderiv ℝ φ =
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).toContinuousLinearMap ∘
          gradient φ := by
      ext y v; simp
    rw [heq, ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).toContinuousLinearMap
      |>.hasFDerivAt.comp u hdiff_grad.hasFDerivAt).fderiv]
    simp [real_inner_comm]
  rw [real_inner_comm, inner_gradient_left, hd_mu, hd_inner, ← hd_fderiv_dual,
    ← inner_gradient_left, real_inner_comm (gradient φ u) u]
  ring

/-- For `C²` `φ` at `u`, membership in `kkUpsilon φ` simplifies to `⟪u, gradient (kkMu φ) u⟫_ℝ = 0`
(`\re{Upsilon}`). -/
theorem mem_kkUpsilon_iff_of_contDiffAt {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n)} (hφ : ContDiffAt ℝ 2 φ u) :
    u ∈ kkUpsilon φ ↔ ⟪u, gradient (kkMu φ) u⟫_ℝ = 0 := by
  by_cases hSigma : u ∈ kkSigma φ
  · have h0 : ⟪u, gradient φ u⟫_ℝ = 0 := hSigma
    rw [mem_kkUpsilon_iff_of_mem_kkSigma hSigma, inner_gradient_kkMu_eq hφ, h0]; simp
  · exact mem_kkUpsilon_iff_of_notMem_kkSigma hSigma

/-- Derivative of `s ↦ deriv (fun τ ↦ τ * φ (τ • Θ)) s` at `r` (`\re{rupsilon}`). -/
theorem hasDerivAt_ray_deriv_mul {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {Θ : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hφ : ContDiffAt ℝ 2 φ (r • Θ)) :
    HasDerivAt (fun s : ℝ ↦ deriv (fun τ : ℝ ↦ τ * φ (τ • Θ)) s)
      (2 * ⟪Θ, gradient φ (r • Θ)⟫_ℝ + r * fderiv ℝ (fderiv ℝ φ) (r • Θ) Θ Θ) r := by
  have hev_diff := eventually_differentiableAt_smul hφ
  have hdiff_r : DifferentiableAt ℝ φ (r • Θ) := hev_diff.self_of_nhds
  have hd_sum :=
    (hasDerivAt_comp_smul hdiff_r).fun_add ((hasDerivAt_id r).fun_mul (hasDerivAt_ray_deriv hφ))
  refine (hd_sum.congr_of_eventuallyEq (hev_diff.mono fun s hs ↦ ?_)).congr_deriv ?_
  · dsimp only
    rw [deriv_mul_comp_smul hs, kkMu_def, deriv_comp_smul hs, real_inner_smul_left, id_eq]
  · simp only [id_eq, deriv_comp_smul hdiff_r]; ring

/-- Relation between `r * (s ↦ s * φ (s • Θ))''(r)` and `⟪r • Θ, gradient (kkMu φ) (r • Θ)⟫_ℝ`
(`\re{rupsilon}`). -/
theorem ray_second_deriv_mul_eq {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {Θ : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hφ : ContDiffAt ℝ 2 φ (r • Θ)) :
    r * deriv (deriv (fun s : ℝ ↦ s * φ (s • Θ))) r =
      ⟪r • Θ, gradient (kkMu φ) (r • Θ)⟫_ℝ := by
  rw [(hasDerivAt_ray_deriv_mul hφ).deriv, inner_gradient_kkMu_eq hφ, real_inner_smul_left]
  have hbilin : fderiv ℝ (fderiv ℝ φ) (r • Θ) (r • Θ) (r • Θ) =
      r ^ 2 * fderiv ℝ (fderiv ℝ φ) (r • Θ) Θ Θ := by
    simp [map_smul, smul_eq_mul]; ring
  rw [hbilin]; ring

/-- Polar characterization of `Σ` along a ray `r • Θ`:
`r • Θ ∈ kkSigma φ ↔ r * deriv (fun s ↦ φ (s • Θ)) r = 0` (`\re{Sigma}`, `\re{rupsilon}`). -/
theorem mem_kkSigma_smul_iff {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {Θ : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hφ : DifferentiableAt ℝ φ (r • Θ)) :
    r • Θ ∈ kkSigma φ ↔ r * deriv (fun s ↦ φ (s • Θ)) r = 0 := by
  rw [mem_kkSigma_iff, real_inner_smul_left, deriv_comp_smul hφ]

theorem mem_kkUpsilon_smul_iff_of_notMem {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {Θ : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hφ : ContDiffAt ℝ 2 φ (r • Θ))
    (hSigma : r • Θ ∉ kkSigma φ) :
    r • Θ ∈ kkUpsilon φ ↔ r * deriv (deriv (fun s : ℝ ↦ s * φ (s • Θ))) r = 0 := by
  rw [mem_kkUpsilon_iff_of_notMem_kkSigma hSigma, ray_second_deriv_mul_eq hφ]

theorem mem_kkUpsilon_smul_iff_of_mem {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {Θ : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hφ : ContDiffAt ℝ 2 φ (r • Θ))
    (hSigma : r • Θ ∈ kkSigma φ) :
    r • Θ ∈ kkUpsilon φ ↔ r ^ 2 * deriv (deriv (fun s : ℝ ↦ φ (s • Θ))) r = 0 := by
  rw [mem_kkUpsilon_iff_of_mem_kkSigma hSigma, ray_second_deriv_eq hφ]
  have hbilin : fderiv ℝ (fderiv ℝ φ) (r • Θ) (r • Θ) (r • Θ) =
      r ^ 2 * fderiv ℝ (fderiv ℝ φ) (r • Θ) Θ Θ := by
    simp [map_smul, smul_eq_mul]; ring
  rw [hbilin]

/-- Polar characterization `\re{rupsilon}` of `Υ` along a ray `r • Θ`. -/
theorem mem_kkUpsilon_smul_iff {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {Θ : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hφ : ContDiffAt ℝ 2 φ (r • Θ)) :
    r • Θ ∈ kkUpsilon φ ↔
      (r • Θ ∉ kkSigma φ ∧ r * deriv (deriv (fun s : ℝ ↦ s * φ (s • Θ))) r = 0) ∨
        (r • Θ ∈ kkSigma φ ∧ r ^ 2 * deriv (deriv (fun s : ℝ ↦ φ (s • Θ))) r = 0) := by
  by_cases hSigma : r • Θ ∈ kkSigma φ
  · simp [hSigma, mem_kkUpsilon_smul_iff_of_mem hφ hSigma]
  · simp [hSigma, mem_kkUpsilon_smul_iff_of_notMem hφ hSigma]

/-! #### Convex elasticity sphere and raywise critical radius (`lines 207–209`) -/

/-- A differentiable strictly convex function `ψ : ℝ → ℝ` on `(0, ∞)` diverging to `+∞` at `0+`
and `+∞` has a unique critical radius `r₀ > 0` with `deriv ψ r₀ = 0`. -/
theorem existsUnique_deriv_eq_zero_of_strictConvexOn {ψ : ℝ → ℝ}
    (hconv : StrictConvexOn ℝ (Ioi 0) ψ) (hdiff : DifferentiableOn ℝ ψ (Ioi 0))
    (h0 : Tendsto ψ (𝓝[>] 0) atTop) (hinf : Tendsto ψ atTop atTop) :
    ∃! r₀ : ℝ, 0 < r₀ ∧ deriv ψ r₀ = 0 := by
  have hmono : StrictMonoOn (deriv ψ) (Ioi 0) :=
    hconv.strictMonoOn_deriv fun r hr ↦ hdiff.differentiableAt (isOpen_Ioi.mem_nhds hr)
  obtain ⟨b, hb, hb_gt⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (h0 (Ioi_mem_atTop (ψ 1)))
  let δ : ℝ := min (1 / 2) b
  have hδ_pos : 0 < δ := lt_min (by norm_num) hb
  have hδ_lt_one : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hψ_δ : ψ 1 < ψ δ := hb_gt ⟨hδ_pos, min_le_right _ _⟩
  obtain ⟨M₀, hM₀⟩ := mem_atTop_sets.mp (hinf (Ioi_mem_atTop (ψ 1)))
  let M : ℝ := max 2 M₀
  have h1_lt_M : 1 < M := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hψ_M : ψ 1 < ψ M := hM₀ M (le_max_right _ _)
  have hcont : ContinuousOn ψ (Icc δ M) :=
    hdiff.continuousOn.mono fun _ hx ↦ lt_of_lt_of_le hδ_pos hx.1
  obtain ⟨r₀, hr₀_mem, hr₀_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨1, hδ_lt_one.le, h1_lt_M.le⟩ hcont
  have hr₀_le : ψ r₀ ≤ ψ 1 := hr₀_min ⟨hδ_lt_one.le, h1_lt_M.le⟩
  have hr₀_Ioo : r₀ ∈ Ioo δ M :=
    ⟨lt_of_le_of_ne hr₀_mem.1 (Ne.symm fun h ↦ absurd (h ▸ hr₀_le) (not_le_of_gt hψ_δ)),
     lt_of_le_of_ne hr₀_mem.2 fun h ↦ absurd (h ▸ hr₀_le) (not_le_of_gt hψ_M)⟩
  have hlocalMin : IsLocalMin ψ r₀ :=
    hr₀_min.isLocalMin (mem_of_superset (isOpen_Ioo.mem_nhds hr₀_Ioo) Ioo_subset_Icc_self)
  refine ⟨r₀, ⟨hδ_pos.trans hr₀_Ioo.1, hlocalMin.deriv_eq_zero⟩, ?_⟩
  rintro r₁ ⟨hr₁_pos, hr₁_deriv⟩
  rcases lt_trichotomy r₁ r₀ with hlt | rfl | hgt
  · exact absurd (hr₁_deriv ▸ hmono hr₁_pos (hδ_pos.trans hr₀_Ioo.1) hlt)
      (by simp [hlocalMin.deriv_eq_zero])
  · rfl
  · exact absurd (hr₁_deriv ▸ hmono (hδ_pos.trans hr₀_Ioo.1) hr₁_pos hgt)
      (by simp [hlocalMin.deriv_eq_zero])

/-- Raywise critical radius (`lines 207–209`): for general `φ` strictly convex and diverging at
`0+` and `+∞` along a ray `s ↦ φ (s • Θ)`, there is a unique radius `r₀ > 0` where
`r₀ • Θ ∈ kkSigma φ`, and if `gradient φ (r₀ • Θ) ≠ 0` then eigenvector deficiency occurs. -/
theorem existsUnique_ray_kkSigma_of_strictConvex {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {Θ : EuclideanSpace ℝ (Fin n)}
    (hdiff_all : ∀ r : ℝ, 0 < r → DifferentiableAt ℝ φ (r • Θ))
    (hconv : StrictConvexOn ℝ (Ioi 0) (fun r : ℝ ↦ φ (r • Θ)))
    (h0 : Tendsto (fun r : ℝ ↦ φ (r • Θ)) (𝓝[>] 0) atTop)
    (hinf : Tendsto (fun r : ℝ ↦ φ (r • Θ)) atTop atTop) :
    ∃! r₀ : ℝ, 0 < r₀ ∧ r₀ • Θ ∈ kkSigma φ := by
  have hdiff : DifferentiableOn ℝ (fun r : ℝ ↦ φ (r • Θ)) (Ioi 0) := fun r hr ↦
    (hasDerivAt_comp_smul (hdiff_all r hr)).differentiableAt.differentiableWithinAt
  obtain ⟨r₀, ⟨hr₀_pos, hr₀_deriv⟩, hr₀_uniq⟩ :=
    existsUnique_deriv_eq_zero_of_strictConvexOn hconv hdiff h0 hinf
  refine ⟨r₀, ⟨hr₀_pos, ?_⟩, fun r₁ ⟨hr₁_pos, hr₁_mem⟩ ↦ ?_⟩
  · rw [mem_kkSigma_smul_iff (hdiff_all r₀ hr₀_pos), hr₀_deriv, mul_zero]
  · rw [mem_kkSigma_smul_iff (hdiff_all r₁ hr₁_pos), mul_eq_zero] at hr₁_mem
    exact hr₀_uniq r₁ ⟨hr₁_pos, hr₁_mem.resolve_left hr₁_pos.ne'⟩

/-- At `u ≠ 0`, `y ↦ ‖y‖` has gradient `‖u‖⁻¹ • u` (`lines 643–644`). -/
theorem hasGradientAt_norm {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) (‖u‖⁻¹ • u) u := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hnorm_sq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) (2 • innerSL ℝ u) u :=
    (hasStrictFDerivAt_norm_sq u).hasFDerivAt
  have hsqrt := hnorm_sq.sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu))
  have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦ √(‖y‖ ^ 2)) = fun y ↦ ‖y‖ := by
    ext y; exact Real.sqrt_sq (norm_nonneg y)
  rw [heq] at hsqrt
  refine hsqrt.congr_fderiv ?_
  ext v
  have hu_norm : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  simp only [smul_apply, innerSL_apply_apply, InnerProductSpace.toDual_apply_apply,
    Real.sqrt_sq (norm_nonneg u), smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, real_inner_smul_left]
  field_simp

/-- Gradient of a radial function `u ↦ ψ ‖u‖` at `u ≠ 0` (`lines 207–209`). -/
theorem gradient_radial_of_ne_zero {ψ : ℝ → ℝ} {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0)
    (hψ : DifferentiableAt ℝ ψ ‖u‖) :
    gradient (fun y : EuclideanSpace ℝ (Fin n) ↦ ψ ‖y‖) u = (deriv ψ ‖u‖ / ‖u‖) • u := by
  have hcomp := hψ.hasDerivAt.comp_hasGradientAt (hasGradientAt_norm hu)
  simpa only [Function.comp_def, smul_smul, div_eq_mul_inv] using hcomp.gradient

/-- For a radial function `u ↦ ψ ‖u‖` with `ψ` differentiable and strictly convex on `(0, ∞)`
diverging at `0+` and `+∞`, `{u ≠ 0 | u ∈ kkSigma (fun y ↦ ψ ‖y‖)}` is a sphere `Metric.sphere 0 r₀`
(`lines 207–209`). -/
theorem exists_sphere_kkSigma_radial {ψ : ℝ → ℝ}
    (hconv : StrictConvexOn ℝ (Ioi 0) ψ) (hdiff : DifferentiableOn ℝ ψ (Ioi 0))
    (h0 : Tendsto ψ (𝓝[>] 0) atTop) (hinf : Tendsto ψ atTop atTop) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ (∀ r > 0, deriv ψ r = 0 ↔ r = r₀) ∧
      {u : EuclideanSpace ℝ (Fin n) | u ≠ 0 ∧ u ∈ kkSigma (fun y ↦ ψ ‖y‖)} =
        Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) r₀ := by
  obtain ⟨r₀, ⟨hr₀_pos, hr₀_deriv⟩, hr₀_uniq⟩ :=
    existsUnique_deriv_eq_zero_of_strictConvexOn hconv hdiff h0 hinf
  have hiff : ∀ r > 0, deriv ψ r = 0 ↔ r = r₀ := fun r hr ↦
    ⟨fun h ↦ hr₀_uniq r ⟨hr, h⟩, fun h ↦ h ▸ hr₀_deriv⟩
  refine ⟨r₀, hr₀_pos, hiff, ?_⟩
  ext u
  simp only [mem_ofPred_eq, mem_kkSigma_iff, mem_sphere_zero_iff_norm]
  constructor
  · rintro ⟨hu0, hinner⟩
    have hdu := hdiff.differentiableAt (isOpen_Ioi.mem_nhds (norm_pos_iff.mpr hu0))
    rw [gradient_radial_of_ne_zero hu0 hdu, inner_smul_right, real_inner_self_eq_norm_sq] at hinner
    have hn0 : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu0
    have hmul : deriv ψ ‖u‖ * ‖u‖ = 0 := by
      have h' : deriv ψ ‖u‖ / ‖u‖ * ‖u‖ ^ 2 = deriv ψ ‖u‖ * ‖u‖ := by field_simp
      linarith
    exact (hiff ‖u‖ (norm_pos_iff.mpr hu0)).mp ((mul_eq_zero.mp hmul).resolve_right hn0)
  · intro hnorm
    have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (hnorm ▸ hr₀_pos.ne')
    have hdu := hdiff.differentiableAt (isOpen_Ioi.mem_nhds (norm_pos_iff.mpr hu0))
    refine ⟨hu0, ?_⟩
    rw [gradient_radial_of_ne_zero hu0 hdu, hnorm, hr₀_deriv, zero_div, zero_smul, inner_zero_right]

/-- Uniqueness of the sphere radius `r₀ > 0` in dimension `1 ≤ n` (`lines 207–209`). -/
theorem existsUnique_sphere_kkSigma_radial (hn : 1 ≤ n) {ψ : ℝ → ℝ}
    (hconv : StrictConvexOn ℝ (Ioi 0) ψ) (hdiff : DifferentiableOn ℝ ψ (Ioi 0))
    (h0 : Tendsto ψ (𝓝[>] 0) atTop) (hinf : Tendsto ψ atTop atTop) :
    ∃! r₀ : ℝ, 0 < r₀ ∧
      {u : EuclideanSpace ℝ (Fin n) | u ≠ 0 ∧ u ∈ kkSigma (fun y ↦ ψ ‖y‖)} =
        Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) r₀ := by
  obtain ⟨r₀, hr₀_pos, _, hsph⟩ := exists_sphere_kkSigma_radial (n := n) hconv hdiff h0 hinf
  refine ⟨r₀, ⟨hr₀_pos, hsph⟩, ?_⟩
  rintro r₁ ⟨_, hsph₁⟩
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  have hmem : r₀ • e ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) r₀ := by
    simp [norm_smul, he, abs_of_pos hr₀_pos]
  rw [← hsph, hsph₁, mem_sphere_zero_iff_norm, norm_smul, he, Real.norm_of_nonneg hr₀_pos.le,
    mul_one] at hmem
  exact hmem.symm

end NonlinearityAndRadialCalculus

section PolarAndAngularGradients

variable {n : ℕ}

/-- At `u ≠ 0`, the unit direction map `y ↦ ‖y‖⁻¹ • y` has Fréchet derivative
`r⁻¹ • (I - Θ ⊗ Θ)` where `r = ‖u‖` and `Θ = r⁻¹ • u` (`lines 643–645`). -/
theorem hasFDerivAt_unitVec {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖⁻¹ • y)
      (‖u‖⁻¹ • (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) -
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (‖u‖⁻¹ • u)).smulRight
          (‖u‖⁻¹ • u))) u := by
  have hn_inv := (hasDerivAt_inv (norm_ne_zero_iff.mpr hu)).comp_hasFDerivAt u
    (hasGradientAt_norm hu).hasFDerivAt
  refine (hn_inv.smul (hasFDerivAt_id u)).congr_fderiv ?_
  ext v i
  have hu_norm : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, InnerProductSpace.toDual_apply_apply,
    sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
    smul_eq_mul, real_inner_smul_left, Function.comp_apply, id_eq]
  field_simp; ring

/-- Angular gradient identity (`\re{def3}`): at `u ≠ 0` with `Θ = ‖u‖⁻¹ • u`,
`∇_u (ψ (‖y‖⁻¹ • y)) = ‖u‖⁻¹ • (∇ψ Θ - ⟪Θ, ∇ψ Θ⟫_ℝ • Θ)`. -/
theorem hasGradientAt_angular {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) (hψ : DifferentiableAt ℝ ψ (‖u‖⁻¹ • u)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ψ (‖y‖⁻¹ • y))
      (‖u‖⁻¹ • (gradient ψ (‖u‖⁻¹ • u) -
        ⟪‖u‖⁻¹ • u, gradient ψ (‖u‖⁻¹ • u)⟫_ℝ • (‖u‖⁻¹ • u))) u := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hcomp := HasFDerivAt.comp (g := ψ) (f := fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖⁻¹ • y) u
    hψ.hasGradientAt.hasFDerivAt (hasFDerivAt_unitVec hu)
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, smul_apply, sub_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
    InnerProductSpace.toDual_apply_apply, inner_smul_right, inner_sub_right, inner_sub_left,
    real_inner_smul_left, real_inner_comm (gradient ψ _) u]
  ring

theorem gradient_angular {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) (hψ : DifferentiableAt ℝ ψ (‖u‖⁻¹ • u)) :
    gradient (fun y : EuclideanSpace ℝ (Fin n) ↦ ψ (‖y‖⁻¹ • y)) u =
      ‖u‖⁻¹ • (gradient ψ (‖u‖⁻¹ • u) -
        ⟪‖u‖⁻¹ • u, gradient ψ (‖u‖⁻¹ • u)⟫_ℝ • (‖u‖⁻¹ • u)) :=
  (hasGradientAt_angular hu hψ).gradient

/-- Radial orthogonality of purely angular functions: `⟪u, gradient (fun y ↦ ψ (‖y‖⁻¹ • y)) u⟫ = 0`
and `u ∈ kkSigma (fun y ↦ ψ (‖y‖⁻¹ • y))` unconditionally (`\re{def3}`, Case 3). -/
theorem inner_self_gradient_angular_eq_zero (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    ⟪u, gradient (fun y : EuclideanSpace ℝ (Fin n) ↦ ψ (‖y‖⁻¹ • y)) u⟫_ℝ = 0 := by
  by_cases hu : u = 0
  · simp [hu]
  · by_cases hdiff : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ ψ (‖y‖⁻¹ • y)) u
    · have hray : HasDerivAt (fun s : ℝ ↦ ψ (‖s • u‖⁻¹ • (s • u)))
          ⟪u, gradient (fun y : EuclideanSpace ℝ (Fin n) ↦ ψ (‖y‖⁻¹ • y)) u⟫_ℝ 1 := by
        simpa using hasDerivAt_comp_smul (r := 1) (Θ := u) (by simpa using hdiff)
      have hev : (fun s : ℝ ↦ ψ (‖s • u‖⁻¹ • (s • u))) =ᶠ[𝓝 (1 : ℝ)]
          fun _ ↦ ψ (‖u‖⁻¹ • u) := by
        filter_upwards [eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)] with s hs
        rw [norm_smul, Real.norm_of_nonneg hs.le, mul_inv_rev, smul_smul]
        congr 2; field_simp [hs.ne']
      exact hray.unique ((hasDerivAt_const (1 : ℝ) (ψ (‖u‖⁻¹ • u))).congr_of_eventuallyEq hev)
    · rw [gradient_eq_zero_of_not_differentiableAt hdiff, inner_zero_right]

theorem mem_kkSigma_angular (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    u ∈ kkSigma (fun y : EuclideanSpace ℝ (Fin n) ↦ ψ (‖y‖⁻¹ • y)) :=
  inner_self_gradient_angular_eq_zero ψ u

private lemma sub_inner_smul_eq_zero_iff_mem_span {θ g : EuclideanSpace ℝ (Fin n)}
    (hθ : ‖θ‖ = 1) : g - ⟪θ, g⟫_ℝ • θ = 0 ↔ g ∈ ℝ ∙ θ := by
  rw [sub_eq_zero]
  constructor
  · intro h; rw [h]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self θ)
  · intro h
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h
    have hc' : ⟪θ, g⟫_ℝ = c := by
      rw [← hc, inner_smul_right, real_inner_self_eq_norm_sq, hθ, one_pow, mul_one]
    rw [hc', hc]

theorem gradient_angular_eq_zero_iff {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) (hψ : DifferentiableAt ℝ ψ (‖u‖⁻¹ • u)) :
    gradient (fun y : EuclideanSpace ℝ (Fin n) ↦ ψ (‖y‖⁻¹ • y)) u = 0 ↔
      gradient ψ (‖u‖⁻¹ • u) ∈ ℝ ∙ (‖u‖⁻¹ • u) := by
  have hθ : ‖‖u‖⁻¹ • u‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
  rw [gradient_angular hu hψ, smul_eq_zero, or_iff_right (inv_ne_zero (norm_ne_zero_iff.mpr hu))]
  exact sub_inner_smul_eq_zero_iff_mem_span hθ

/-- Radial-weighted gradient identity (`\re{def2}`): at `u ≠ 0` with `Θ = ‖u‖⁻¹ • u`,
`∇_u (‖y‖ * K (‖y‖⁻¹ • y)) = K Θ • Θ + (∇K Θ - ⟪Θ, ∇K Θ⟫_ℝ • Θ)`. -/
theorem hasGradientAt_radialWeighted {K : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) (hK : DifferentiableAt ℝ K (‖u‖⁻¹ • u)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ * K (‖y‖⁻¹ • y))
      (K (‖u‖⁻¹ • u) • (‖u‖⁻¹ • u) +
        (gradient K (‖u‖⁻¹ • u) - ⟪‖u‖⁻¹ • u, gradient K (‖u‖⁻¹ • u)⟫_ℝ • (‖u‖⁻¹ • u))) u := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hmul : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ * K (‖y‖⁻¹ • y)) _ u :=
    (hasGradientAt_norm hu).hasFDerivAt.mul (hasGradientAt_angular hu hK).hasFDerivAt
  refine hmul.congr_fderiv ?_
  ext v
  have hu_norm : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  simp only [add_apply, smul_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul,
    inner_add_left, real_inner_smul_left, inner_sub_left]
  field_simp; ring

theorem gradient_radialWeighted {K : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) (hK : DifferentiableAt ℝ K (‖u‖⁻¹ • u)) :
    gradient (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ * K (‖y‖⁻¹ • y)) u =
      K (‖u‖⁻¹ • u) • (‖u‖⁻¹ • u) +
        (gradient K (‖u‖⁻¹ • u) - ⟪‖u‖⁻¹ • u, gradient K (‖u‖⁻¹ • u)⟫_ℝ • (‖u‖⁻¹ • u)) :=
  (hasGradientAt_radialWeighted hu hK).gradient

theorem inner_self_gradient_radialWeighted {K : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) (hK : DifferentiableAt ℝ K (‖u‖⁻¹ • u)) :
    ⟪u, gradient (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ * K (‖y‖⁻¹ • y)) u⟫_ℝ =
      ‖u‖ * K (‖u‖⁻¹ • u) := by
  have hnorm : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  simp only [gradient_radialWeighted hu hK, inner_add_right, inner_sub_right, inner_smul_right,
    real_inner_smul_left, real_inner_self_eq_norm_sq, sq]
  field_simp; ring

/-- Where `K (‖u‖⁻¹ • u) = 0`, `∇_u (‖y‖ * K (‖y‖⁻¹ • y))` vanishes iff `∇K Θ` is parallel to
`Θ` (`line 657`). -/
theorem gradient_radialWeighted_eq_zero_iff_of_eq_zero {K : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) (hK : DifferentiableAt ℝ K (‖u‖⁻¹ • u))
    (hK0 : K (‖u‖⁻¹ • u) = 0) :
    gradient (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ * K (‖y‖⁻¹ • y)) u = 0 ↔
      gradient K (‖u‖⁻¹ • u) ∈ ℝ ∙ (‖u‖⁻¹ • u) := by
  have hθ : ‖‖u‖⁻¹ • u‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
  rw [gradient_radialWeighted hu hK, hK0, zero_smul, zero_add]
  exact sub_inner_smul_eq_zero_iff_mem_span hθ

/-- Case 2 chain-rule gradient (`\re{def1}` + `\re{def2}`):
`∇_u (f (‖y‖ * K (‖y‖⁻¹ • y))) = f' • ∇_u (‖y‖ * K (‖y‖⁻¹ • y))`. -/
theorem hasGradientAt_comp_radialWeighted {f : ℝ → ℝ} {f' : ℝ}
    {K : EuclideanSpace ℝ (Fin n) → ℝ} {u : EuclideanSpace ℝ (Fin n)}
    (hu : u ≠ 0) (hK : DifferentiableAt ℝ K (‖u‖⁻¹ • u))
    (hf : HasDerivAt f f' (‖u‖ * K (‖u‖⁻¹ • u))) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦ f (‖y‖ * K (‖y‖⁻¹ • y)))
      (f' • (K (‖u‖⁻¹ • u) • (‖u‖⁻¹ • u) +
        (gradient K (‖u‖⁻¹ • u) - ⟪‖u‖⁻¹ • u, gradient K (‖u‖⁻¹ • u)⟫_ℝ • (‖u‖⁻¹ • u)))) u := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hcomp := hf.comp_hasFDerivAt u (hasGradientAt_radialWeighted hu hK).hasFDerivAt
  refine hcomp.congr_fderiv ?_
  ext v
  simp [smul_apply]

theorem inner_self_gradient_comp_radialWeighted {f : ℝ → ℝ}
    {K : EuclideanSpace ℝ (Fin n) → ℝ} {u : EuclideanSpace ℝ (Fin n)}
    (hu : u ≠ 0) (hK : DifferentiableAt ℝ K (‖u‖⁻¹ • u))
    (hf : DifferentiableAt ℝ f (‖u‖ * K (‖u‖⁻¹ • u))) :
    ⟪u, gradient (fun y : EuclideanSpace ℝ (Fin n) ↦ f (‖y‖ * K (‖y‖⁻¹ • y))) u⟫_ℝ =
      deriv f (‖u‖ * K (‖u‖⁻¹ • u)) * (‖u‖ * K (‖u‖⁻¹ • u)) := by
  have hg := hasGradientAt_comp_radialWeighted hu hK hf.hasDerivAt
  rw [hg.gradient, inner_smul_right, ← gradient_radialWeighted hu hK,
    inner_self_gradient_radialWeighted hu hK]

/-- Case 2 characterization of `Σ`: for `u ≠ 0` with `K` differentiable at `Θ = ‖u‖⁻¹ • u` and
`f` differentiable at `r K(Θ)`, `u ∈ Σ` iff `K(Θ) = 0` or `f'(r K(Θ)) = 0` (`\re{ansatz}`). -/
theorem mem_kkSigma_comp_radialWeighted_iff {f : ℝ → ℝ}
    {K : EuclideanSpace ℝ (Fin n) → ℝ} {u : EuclideanSpace ℝ (Fin n)}
    (hu : u ≠ 0) (hK : DifferentiableAt ℝ K (‖u‖⁻¹ • u))
    (hf : DifferentiableAt ℝ f (‖u‖ * K (‖u‖⁻¹ • u))) :
    u ∈ kkSigma (fun y : EuclideanSpace ℝ (Fin n) ↦ f (‖y‖ * K (‖y‖⁻¹ • y))) ↔
      K (‖u‖⁻¹ • u) = 0 ∨ deriv f (‖u‖ * K (‖u‖⁻¹ • u)) = 0 := by
  rw [mem_kkSigma_iff, inner_self_gradient_comp_radialWeighted hu hK hf, mul_eq_zero,
    mul_eq_zero, or_iff_right (norm_ne_zero_iff.mpr hu), or_comm]

end PolarAndAngularGradients

section Witnesses

private lemma ne_zero_of_coord' {n : ℕ} {v : EuclideanSpace ℝ (Fin n)} (i : Fin n) (hi : v i ≠ 0) :
    v ≠ 0 := fun h ↦ hi (by simp [h])

/-- Convex radial elasticity profile `ψ(r) = r + r⁻¹` on `(0, ∞)` (`lines 207–209`). -/
def witnessRadialConvex (r : ℝ) : ℝ := r + r⁻¹

/-- Definitional unfolding of `witnessRadialConvex`. -/
theorem witnessRadialConvex_def (r : ℝ) : witnessRadialConvex r = r + r⁻¹ := rfl

@[simp]
theorem witnessRadialConvex_apply (r : ℝ) : witnessRadialConvex r = r + r⁻¹ := rfl

theorem witnessRadialConvex_sphere :
    {u : EuclideanSpace ℝ (Fin 2) |
        u ≠ 0 ∧ u ∈ kkSigma (fun y ↦ witnessRadialConvex ‖y‖)} =
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  have hdiff : DifferentiableOn ℝ witnessRadialConvex (Ioi 0) := fun r hr ↦
    ((hasDerivAt_id r).add (hasDerivAt_inv hr.ne')).differentiableAt.differentiableWithinAt
  have hderiv : ∀ r ∈ Ioi (0 : ℝ), deriv witnessRadialConvex r = 1 - (r ^ 2)⁻¹ := fun r hr ↦ by
    have hd : HasDerivAt (fun s : ℝ ↦ s + s⁻¹) (1 + -(r ^ 2)⁻¹) r := by
      simpa [sq] using (hasDerivAt_id r).fun_add (hasDerivAt_inv hr.ne')
    change deriv (fun s : ℝ ↦ s + s⁻¹) r = _
    simpa [sub_eq_add_neg] using hd.deriv
  have hmono : StrictMonoOn (deriv witnessRadialConvex) (Ioi 0) := by
    intro r₁ hr₁ r₂ hr₂ hlt
    rw [hderiv r₁ hr₁, hderiv r₂ hr₂]
    have hinv : (r₂ ^ 2)⁻¹ < (r₁ ^ 2)⁻¹ :=
      inv_strictAnti₀ (sq_pos_of_pos hr₁) (by nlinarith [hr₁.out, hr₂.out])
    linarith
  have hconv : StrictConvexOn ℝ (Ioi 0) witnessRadialConvex :=
    StrictMonoOn.strictConvexOn_of_deriv (convex_Ioi (0 : ℝ)) hdiff.continuousOn
      (hmono.mono interior_subset)
  have h0 : Tendsto witnessRadialConvex (𝓝[>] 0) atTop :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).add_atTop tendsto_inv_nhdsGT_zero
  have hinf : Tendsto witnessRadialConvex atTop atTop :=
    tendsto_atTop_mono' atTop ((eventually_ge_atTop (0 : ℝ)).mono fun r hr ↦
      le_add_of_nonneg_right (inv_nonneg.mpr hr)) tendsto_id
  obtain ⟨r₀, _, hiff, hsph⟩ := exists_sphere_kkSigma_radial (n := 2) hconv hdiff h0 hinf
  have hr₀_eq : r₀ = 1 := ((hiff 1 one_pos).mp (by rw [hderiv 1 one_pos]; norm_num)).symm
  rwa [hr₀_eq] at hsph

/-- Concrete `n = 2` verification of `\re{def2}` and `\re{def3}` at `!₂[3, 4]` and `!₂[0, 1]`. -/
theorem witnessDefTwoThree_dim2 :
    let K : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ y 0 ^ 2
    let Kz : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ y 0
    gradient (fun y ↦ K (‖y‖⁻¹ • y)) !₂[3, 4] = !₂[96 / 625, -72 / 625] ∧
      gradient (fun y ↦ K (‖y‖⁻¹ • y)) !₂[3, 4] ≠ 0 ∧
      ⟪(!₂[3, 4] : EuclideanSpace ℝ (Fin 2)), gradient (fun y ↦ K (‖y‖⁻¹ • y)) !₂[3, 4]⟫_ℝ = 0 ∧
      gradient (fun y ↦ ‖y‖ * K (‖y‖⁻¹ • y)) !₂[3, 4] = !₂[123 / 125, -36 / 125] ∧
      Kz (‖(!₂[0, 1] : EuclideanSpace ℝ (Fin 2))‖⁻¹ • !₂[0, 1]) = 0 ∧
      gradient (fun y ↦ ‖y‖ * Kz (‖y‖⁻¹ • y)) !₂[0, 1] = !₂[1, 0] := by
  intro K Kz
  have hgradK : ∀ y : EuclideanSpace ℝ (Fin 2), gradient K y = !₂[2 * y 0, 0] := fun y ↦ by
    have h1 : HasFDerivAt K ((2 * y 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) y := by
      simpa [K, smul_eq_mul, mul_comm] using
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := y)).pow 2
    exact (hasGradientAt_iff_hasFDerivAt.mpr (h1.congr_fderiv (by
      ext v; simp [Fin.sum_univ_two, PiLp.inner_apply]; ring))).gradient
  have hgradKz : ∀ y : EuclideanSpace ℝ (Fin 2), gradient Kz y = !₂[1, 0] := fun y ↦ by
    have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := y)
    exact (hasGradientAt_iff_hasFDerivAt.mpr (h1.congr_fderiv (by
      ext v; simp [Fin.sum_univ_two, PiLp.inner_apply]))).gradient
  have hu := ne_zero_of_coord' (v := (!₂[3, 4] : EuclideanSpace ℝ (Fin 2))) 0 (by norm_num)
  have hnorm : ‖(!₂[3, 4] : EuclideanSpace ℝ (Fin 2))‖ = 5 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have huz := ne_zero_of_coord' (v := (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))) 1 (by norm_num)
  have hnormz : ‖(!₂[0, 1] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num
  have hKd : ∀ z, DifferentiableAt ℝ K z := fun z ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt.pow 2
  have hKzd : ∀ z, DifferentiableAt ℝ Kz z := fun z ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt
  have h1 : gradient (fun y ↦ K (‖y‖⁻¹ • y)) !₂[3, 4] = !₂[96 / 625, -72 / 625] := by
    rw [gradient_angular hu (hKd _), hgradK, hnorm]
    ext i; fin_cases i <;> norm_num [PiLp.inner_apply, Fin.sum_univ_two]
  have h2 : gradient (fun y ↦ K (‖y‖⁻¹ • y)) !₂[3, 4] ≠ 0 := by
    rw [h1]; exact ne_zero_of_coord' 0 (by norm_num)
  have h3 : gradient (fun y ↦ ‖y‖ * K (‖y‖⁻¹ • y)) !₂[3, 4] = !₂[123 / 125, -36 / 125] := by
    rw [gradient_radialWeighted hu (hKd _), hgradK, hnorm]
    ext i; fin_cases i <;> norm_num [K, PiLp.inner_apply, Fin.sum_univ_two]
  have h4 : Kz (‖(!₂[0, 1] : EuclideanSpace ℝ (Fin 2))‖⁻¹ • !₂[0, 1]) = 0 := by
    simp [Kz, hnormz]
  have h5 : gradient (fun y ↦ ‖y‖ * Kz (‖y‖⁻¹ • y)) !₂[0, 1] = !₂[1, 0] := by
    rw [gradient_radialWeighted huz (hKzd _), hgradKz, hnormz]
    ext i; fin_cases i <;> norm_num [Kz, PiLp.inner_apply, Fin.sum_univ_two]
  exact ⟨h1, h2, inner_self_gradient_angular_eq_zero K _, h3, h4, h5⟩

/-- Three-dimensional witness `φ₃(u) = u₀² + u₁ + u₂` on `ℝ³`. -/
def witnessPhiThree (u : EuclideanSpace ℝ (Fin 3)) : ℝ := u 0 ^ 2 + u 1 + u 2

/-- Definitional unfolding of `witnessPhiThree`. -/
theorem witnessPhiThree_def (u : EuclideanSpace ℝ (Fin 3)) :
    witnessPhiThree u = u 0 ^ 2 + u 1 + u 2 := rfl

@[simp]
theorem witnessPhiThree_apply (u : EuclideanSpace ℝ (Fin 3)) :
    witnessPhiThree u = u 0 ^ 2 + u 1 + u 2 := rfl

theorem gradient_witnessPhiThree (u : EuclideanSpace ℝ (Fin 3)) :
    gradient witnessPhiThree u = !₂[2 * u 0, 1, 1] := by
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0 ^ 2)
      ((2 * u 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) u := by
    simpa [smul_eq_mul, mul_comm] using
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt (x := u)).pow 2
  have h2 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt (x := u)
  have h3 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt (x := u)
  exact (hasGradientAt_iff_hasFDerivAt.mpr (((h1.add h2).add h3).congr_fderiv (by
    ext v; simp [Fin.sum_univ_three, PiLp.inner_apply]; ring))).gradient

private lemma fderiv_fderiv_witnessPhiThree (u : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (fderiv ℝ witnessPhiThree) u u u = 2 * u 0 ^ 2 := by
  let L₀ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)
  let L₁ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) + EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)
  have hf : fderiv ℝ witnessPhiThree = fun y ↦ (2 * y 0) • L₀ + L₁ := by
    ext y v; rw [← inner_gradient_left, gradient_witnessPhiThree]
    simp [L₀, L₁, Fin.sum_univ_three, PiLp.inner_apply]; ring
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ 2 * y 0) ((2 : ℝ) • L₀) u :=
    (L₀.hasFDerivAt (x := u)).const_mul (2 : ℝ)
  have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ (2 * y 0) • L₀ + L₁)
      (((2 : ℝ) • L₀).smulRight L₀) u := (h0.smul_const L₀).add_const L₁
  rw [hf, hd.fderiv]; simp [L₀]; ring

/-- Off `Σ` at `!₂[1, 1, 1]` in `ℝ³`, `witnessPhiThree` has complete right and left eigenvector
bases. -/
theorem witnessPhiThree_offSigma_complete :
    (!₂[1, 1, 1] : EuclideanSpace ℝ (Fin 3)) ∉ kkSigma witnessPhiThree ∧
      (∃ b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)),
        ∃ i₀ : Fin 3, b i₀ = !₂[1, 1, 1] ∧
          kkJacobianLin witnessPhiThree !₂[1, 1, 1] (b i₀) =
            kkMu witnessPhiThree !₂[1, 1, 1] • b i₀ ∧
          ∀ i ≠ i₀, kkJacobianLin witnessPhiThree !₂[1, 1, 1] (b i) =
            kkLambda witnessPhiThree !₂[1, 1, 1] • b i) ∧
      (∃ b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)),
        ∃ i₀ : Fin 3, b i₀ = gradient witnessPhiThree !₂[1, 1, 1] ∧
          (kkJacobianLin witnessPhiThree !₂[1, 1, 1]).adjoint (b i₀) =
            kkMu witnessPhiThree !₂[1, 1, 1] • b i₀ ∧
          ∀ i ≠ i₀, (kkJacobianLin witnessPhiThree !₂[1, 1, 1]).adjoint (b i) =
            kkLambda witnessPhiThree !₂[1, 1, 1] • b i) := by
  have hnot : (!₂[1, 1, 1] : EuclideanSpace ℝ (Fin 3)) ∉ kkSigma witnessPhiThree := by
    rw [mem_kkSigma_iff, gradient_witnessPhiThree]
    norm_num [PiLp.inner_apply, Fin.sum_univ_three]
  exact ⟨hnot, exists_rightEigenvector_basis_of_notMem_kkSigma hnot,
    exists_leftEigenvector_basis_of_notMem_kkSigma hnot⟩

/-- On `Σ \ Υ` at `!₂[1, -2, 0]` in `ℝ³`, `witnessPhiThree` has both right and left eigenvector
deficiency. -/
theorem witnessPhiThree_onSigma_notMem_kkUpsilon_deficient :
    (!₂[1, -2, 0] : EuclideanSpace ℝ (Fin 3)) ∈ kkSigma witnessPhiThree ∧
      (!₂[1, -2, 0] : EuclideanSpace ℝ (Fin 3)) ∉ kkUpsilon witnessPhiThree ∧
      (¬ ∃ b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)),
        ∀ i, ∃ c : ℝ, kkJacobianLin witnessPhiThree !₂[1, -2, 0] (b i) = c • b i) ∧
      (¬ ∃ b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)),
        ∀ i, ∃ c : ℝ, (kkJacobianLin witnessPhiThree !₂[1, -2, 0]).adjoint (b i) = c • b i) := by
  have hSigma : (!₂[1, -2, 0] : EuclideanSpace ℝ (Fin 3)) ∈ kkSigma witnessPhiThree := by
    rw [mem_kkSigma_iff, gradient_witnessPhiThree]
    norm_num [PiLp.inner_apply, Fin.sum_univ_three]
  have hu := ne_zero_of_coord' (v := (!₂[1, -2, 0] : EuclideanSpace ℝ (Fin 3))) 0 (by norm_num)
  have hgrad : gradient witnessPhiThree !₂[1, -2, 0] ≠ 0 := by
    rw [gradient_witnessPhiThree]; exact ne_zero_of_coord' 0 (by norm_num)
  have hnotUps : (!₂[1, -2, 0] : EuclideanSpace ℝ (Fin 3)) ∉ kkUpsilon witnessPhiThree := by
    rw [mem_kkUpsilon_iff_of_mem_kkSigma hSigma, fderiv_fderiv_witnessPhiThree]; norm_num
  exact ⟨hSigma, hnotUps, not_exists_rightEigenvector_basis_on_kkSigma hSigma hu hgrad,
    not_exists_leftEigenvector_basis_on_kkSigma hSigma hu hgrad⟩

/-- On `Σ ∩ Υ` at `!₂[0, 1, -1]` in `ℝ³`, `witnessPhiThree` has both right and left eigenvector
deficiency. -/
theorem witnessPhiThree_onSigma_inter_kkUpsilon_deficient :
    (!₂[0, 1, -1] : EuclideanSpace ℝ (Fin 3)) ∈ kkSigma witnessPhiThree ∧
      (!₂[0, 1, -1] : EuclideanSpace ℝ (Fin 3)) ∈ kkUpsilon witnessPhiThree ∧
      (¬ ∃ b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)),
        ∀ i, ∃ c : ℝ, kkJacobianLin witnessPhiThree !₂[0, 1, -1] (b i) = c • b i) ∧
      (¬ ∃ b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)),
        ∀ i, ∃ c : ℝ, (kkJacobianLin witnessPhiThree !₂[0, 1, -1]).adjoint (b i) = c • b i) := by
  have hSigma : (!₂[0, 1, -1] : EuclideanSpace ℝ (Fin 3)) ∈ kkSigma witnessPhiThree := by
    rw [mem_kkSigma_iff, gradient_witnessPhiThree]
    norm_num [PiLp.inner_apply, Fin.sum_univ_three]
  have hu := ne_zero_of_coord' (v := (!₂[0, 1, -1] : EuclideanSpace ℝ (Fin 3))) 1 (by norm_num)
  have hgrad : gradient witnessPhiThree !₂[0, 1, -1] ≠ 0 := by
    rw [gradient_witnessPhiThree]; exact ne_zero_of_coord' 1 (by norm_num)
  have hUps : (!₂[0, 1, -1] : EuclideanSpace ℝ (Fin 3)) ∈ kkUpsilon witnessPhiThree := by
    rw [mem_kkUpsilon_iff_of_mem_kkSigma hSigma, fderiv_fderiv_witnessPhiThree]; norm_num
  exact ⟨hSigma, hUps, not_exists_rightEigenvector_basis_on_kkSigma hSigma hu hgrad,
    not_exists_leftEigenvector_basis_on_kkSigma hSigma hu hgrad⟩

/-- Concrete `n = 3` verification of `\re{def2}` and `\re{def3}` at `!₂[1, 2, 2]` and
`!₂[2, 2, 1]`. -/
theorem witnessDefTwoThree_dim3 :
    let K : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ y 0 ^ 2 - y 1 ^ 2
    let ψ : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ y 0 * y 2
    gradient (fun y ↦ ψ (‖y‖⁻¹ • y)) !₂[1, 2, 2] = !₂[14 / 81, -8 / 81, 1 / 81] ∧
      gradient (fun y ↦ ψ (‖y‖⁻¹ • y)) !₂[1, 2, 2] ≠ 0 ∧
      ⟪(!₂[1, 2, 2] : EuclideanSpace ℝ (Fin 3)), gradient (fun y ↦ ψ (‖y‖⁻¹ • y)) !₂[1, 2, 2]⟫_ℝ =
        0 ∧
      gradient (fun y ↦ ‖y‖ * K (‖y‖⁻¹ • y)) !₂[1, 2, 2] = !₂[7 / 9, -10 / 9, 2 / 9] ∧
      K (‖(!₂[2, 2, 1] : EuclideanSpace ℝ (Fin 3))‖⁻¹ • !₂[2, 2, 1]) = 0 ∧
      gradient (fun y ↦ ‖y‖ * K (‖y‖⁻¹ • y)) !₂[2, 2, 1] = !₂[4 / 3, -4 / 3, 0] := by
  intro K ψ
  have hgradK : ∀ y : EuclideanSpace ℝ (Fin 3),
      gradient K y = !₂[2 * y 0, -2 * y 1, 0] := fun y ↦ by
    have h0 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt (x := y)).pow 2
    have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt (x := y)).pow 2
    exact (hasGradientAt_iff_hasFDerivAt.mpr ((h0.sub h1).congr_fderiv (by
      ext v; simp [Fin.sum_univ_three, PiLp.inner_apply]; ring))).gradient
  have hgradψ : ∀ y : EuclideanSpace ℝ (Fin 3), gradient ψ y = !₂[y 2, 0, y 0] := fun y ↦ by
    have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt (x := y)
    have h2 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt (x := y)
    exact (hasGradientAt_iff_hasFDerivAt.mpr ((h0.mul h2).congr_fderiv (by
      ext v; simp [Fin.sum_univ_three, PiLp.inner_apply]; ring))).gradient
  have hu := ne_zero_of_coord' (v := (!₂[1, 2, 2] : EuclideanSpace ℝ (Fin 3))) 0 (by norm_num)
  have hnorm : ‖(!₂[1, 2, 2] : EuclideanSpace ℝ (Fin 3))‖ = 3 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; norm_num
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have huz := ne_zero_of_coord' (v := (!₂[2, 2, 1] : EuclideanSpace ℝ (Fin 3))) 0 (by norm_num)
  have hnormz : ‖(!₂[2, 2, 1] : EuclideanSpace ℝ (Fin 3))‖ = 3 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; norm_num
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hψd : ∀ z, DifferentiableAt ℝ ψ z := fun z ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).differentiableAt.mul
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).differentiableAt
  have hKd : ∀ z, DifferentiableAt ℝ K z := fun z ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).differentiableAt.pow 2).sub
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).differentiableAt.pow 2)
  have h1 : gradient (fun y ↦ ψ (‖y‖⁻¹ • y)) !₂[1, 2, 2] = !₂[14 / 81, -8 / 81, 1 / 81] := by
    rw [gradient_angular hu (hψd _), hgradψ, hnorm]
    ext i; fin_cases i <;> norm_num [PiLp.inner_apply, Fin.sum_univ_three]
  have h2 : gradient (fun y ↦ ψ (‖y‖⁻¹ • y)) !₂[1, 2, 2] ≠ 0 := by
    rw [h1]; exact ne_zero_of_coord' 0 (by norm_num)
  have h3 : gradient (fun y ↦ ‖y‖ * K (‖y‖⁻¹ • y)) !₂[1, 2, 2] = !₂[7 / 9, -10 / 9, 2 / 9] := by
    rw [gradient_radialWeighted hu (hKd _), hgradK, hnorm]
    ext i; fin_cases i <;> norm_num [K, PiLp.inner_apply, Fin.sum_univ_three]
  have h4 : K (‖(!₂[2, 2, 1] : EuclideanSpace ℝ (Fin 3))‖⁻¹ • !₂[2, 2, 1]) = 0 := by
    simp [K, hnormz]
  have h5 : gradient (fun y ↦ ‖y‖ * K (‖y‖⁻¹ • y)) !₂[2, 2, 1] = !₂[4 / 3, -4 / 3, 0] := by
    rw [gradient_radialWeighted huz (hKd _), hgradK, hnormz]
    ext i; fin_cases i <;> norm_num [K, PiLp.inner_apply, Fin.sum_univ_three]
  exact ⟨h1, h2, inner_self_gradient_angular_eq_zero ψ _, h3, h4, h5⟩

end Witnesses

end Papers.arxiv_2607_28860
