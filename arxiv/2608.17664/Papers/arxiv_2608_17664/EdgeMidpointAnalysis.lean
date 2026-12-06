module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroaki Nishikawa, "On Robust Alpha-Damping
   Viscous Scheme", arXiv:2608.17664, https://arxiv.org/abs/2608.17664. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_17664.MixedElementMesh
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Edge-Midpoint vs. Face-Centroid Jump Analysis

This module formalizes Section 4 of `arXiv:2608.17664` (multivariable Taylor/Hessian analysis of
the linearly reconstructed solution jump `Δu = u_R - u_L` for the face-centroid and edge-midpoint
alpha-damping variants):

1. **Directional Hessian**: `directionalHessian u x v w := fderiv ℝ (fderiv ℝ u) x v w`,
   bilinearity, and `C^2` symmetry (`directionalHessian_comm`).
2. **Multivariable jump decomposition and upper bound**: exact 1D-path Taylor expansion of
   `linearReconstruction` (`linearReconstruction_taylor_error_bound`), Hessian/gradient-error jump
   decomposition (`solutionJumpAt_hessian_decomp_bound`), the Section 4 upper bound
   `abs_solutionJumpAt_le`, quadratic least-squares reduction
   (`abs_solutionJumpAt_quadraticLSQ_le`), and exact Hessian elimination at `edgeMidpoint`
   (`abs_edgeMidpointJump_le`).
3. **Quadratic-form cancellation, optimality, asymptotics, and non-monotonicity sharpness**:
   exact jump formula on symmetric bilinear quadratic forms (`solutionJumpAt_quadraticForm_eq`),
   vanishing at `edgeMidpoint` (`edgeMidpointJump_quadraticForm_eq_zero`), triangle-inequality
   optimality of `edgeMidpoint` (`edgeMidpoint_minimizes_dist_sum`), `O(h^2)` jump convergence for
   linear LSQ gradients (`solutionJumpAt_linearLSQ_isBigO_sq`), explicit leading `O(h^3)` expansion
   (`solutionJumpAt_taylor_isBigO` and `solutionJumpAt_quadraticLSQ_taylor_isBigO`), `O(h^3)`
   super-reduction for EM with quadratic LSQ gradients (`edgeMidpointJump_quadraticLSQ_isBigO`)
   versus `Θ(h^2)` retention at shifted face centroids, and a concrete `mixed2DMesh` witness where
   `|Δu_FC| = 0 < |Δu_EM|`.

## Main declarations

* `Papers.arxiv_2608_17664.directionalHessian`, `directionalHessian_comm`.
* `linearReconstruction_taylor_error_bound`, `solutionJumpAt_hessian_decomp_bound`,
  `abs_solutionJumpAt_le`, `abs_solutionJumpAt_quadraticLSQ_le`, `abs_edgeMidpointJump_le`.
* `solutionJumpAt_quadraticForm_eq`, `edgeMidpointJump_quadraticForm_eq_zero`,
  `edgeMidpoint_minimizes_dist_sum`.
* `solutionJumpAt_linearLSQ_isBigO_sq`, `solutionJumpAt_taylor_isBigO`,
  `solutionJumpAt_quadraticLSQ_taylor_isBigO`, `edgeMidpointJump_quadraticLSQ_isBigO`,
  `edgeMidpoint_quadraticLSQ_vs_faceCentroid_witness`, `mixed2DMesh_fc_smaller_than_em_witness`.

## Source correspondence

`main.tex` (`arXiv:2608.17664`, Section 4):
* Linear reconstruction jump and Taylor upper bound (Eqs. (4.1)--(4.9), `main.tex:534-614`):
  `directionalHessian`, `linearReconstruction_taylor_error_bound`,
  `solutionJumpAt_hessian_decomp_bound`, `abs_solutionJumpAt_le`, `abs_edgeMidpointJump_le`,
  `solutionJumpAt_linearLSQ_isBigO_sq`, `solutionJumpAt_taylor_isBigO`.
* Quadratic LSQ gradient error reduction: `abs_solutionJumpAt_quadraticLSQ_le`,
  `solutionJumpAt_quadraticLSQ_taylor_isBigO`, `edgeMidpointJump_quadraticLSQ_isBigO`,
  `edgeMidpoint_quadraticLSQ_vs_faceCentroid_witness`, `edgeMidpointJump_quadraticForm_eq_zero`.
* Geometric optimality and FC vs. EM non-monotonicity: `edgeMidpoint_minimizes_dist_sum`,
  `mixed2DMesh_fc_smaller_than_em_witness`.

## Formalization Notes

None.
-/

public section

open Filter Set InnerProductSpace
open scoped Asymptotics Topology RealInnerProductSpace

namespace Papers.arxiv_2608_17664

/-! ### 1. Directional Hessian and Bilinearity -/

/-- Second directional derivative `[(v · ∇)(w · ∇) u](x) := fderiv ℝ (fderiv ℝ u) x v w` on
`ℝ^d`. -/
@[nolint defsWithUnderscore]
noncomputable def directionalHessian {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x v w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  fderiv ℝ (fderiv ℝ u) x v w

theorem directionalHessian_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x v w : EuclideanSpace ℝ (Fin d)) :
    directionalHessian u x v w = fderiv ℝ (fderiv ℝ u) x v w := by rfl

@[simp, grind =]
theorem directionalHessian_apply {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x v w : EuclideanSpace ℝ (Fin d)) :
    directionalHessian u x v w = fderiv ℝ (fderiv ℝ u) x v w := by rfl

/-- Vanishing of `directionalHessian` when its first direction argument is zero. -/
theorem directionalHessian_zero_left {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x w : EuclideanSpace ℝ (Fin d)) : directionalHessian u x 0 w = 0 := by
  simp [directionalHessian]

/-- Vanishing of `directionalHessian` when its second direction argument is zero. -/
theorem directionalHessian_zero_right {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) : directionalHessian u x v 0 = 0 := by
  simp [directionalHessian]

/-- Additivity of `directionalHessian` in its first direction argument. -/
theorem directionalHessian_add_left {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x v₁ v₂ w : EuclideanSpace ℝ (Fin d)) :
    directionalHessian u x (v₁ + v₂) w =
      directionalHessian u x v₁ w + directionalHessian u x v₂ w := by
  rw [directionalHessian_def, ContinuousLinearMap.map_add, add_apply]; rfl

/-- Subtractivity of `directionalHessian` in its first direction argument. -/
theorem directionalHessian_sub_left {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x v₁ v₂ w : EuclideanSpace ℝ (Fin d)) :
    directionalHessian u x (v₁ - v₂) w =
      directionalHessian u x v₁ w - directionalHessian u x v₂ w := by
  rw [directionalHessian_def, ContinuousLinearMap.map_sub, sub_apply]; rfl

/-- Scalar homogeneity of `directionalHessian` in its first direction argument. -/
theorem directionalHessian_smul_left {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : ℝ) (x v w : EuclideanSpace ℝ (Fin d)) :
    directionalHessian u x (c • v) w = c * directionalHessian u x v w := by
  rw [directionalHessian_def, ContinuousLinearMap.map_smul, smul_apply, smul_eq_mul]; rfl

/-- Negation of `directionalHessian` in its first direction argument. -/
theorem directionalHessian_neg_left {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x v w : EuclideanSpace ℝ (Fin d)) :
    directionalHessian u x (-v) w = -directionalHessian u x v w := by
  rw [directionalHessian_def, ContinuousLinearMap.map_neg, neg_apply]; rfl

/-- Additivity of `directionalHessian` in its second direction argument. -/
theorem directionalHessian_add_right {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x v w₁ w₂ : EuclideanSpace ℝ (Fin d)) :
    directionalHessian u x v (w₁ + w₂) =
      directionalHessian u x v w₁ + directionalHessian u x v w₂ := by
  rw [directionalHessian_def, ContinuousLinearMap.map_add]; rfl

/-- Subtractivity of `directionalHessian` in its second direction argument. -/
theorem directionalHessian_sub_right {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x v w₁ w₂ : EuclideanSpace ℝ (Fin d)) :
    directionalHessian u x v (w₁ - w₂) =
      directionalHessian u x v w₁ - directionalHessian u x v w₂ := by
  rw [directionalHessian_def, ContinuousLinearMap.map_sub]; rfl

/-- Scalar homogeneity of `directionalHessian` in its second direction argument. -/
theorem directionalHessian_smul_right {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : ℝ) (x v w : EuclideanSpace ℝ (Fin d)) :
    directionalHessian u x v (c • w) = c * directionalHessian u x v w := by
  rw [directionalHessian_def, ContinuousLinearMap.map_smul, smul_eq_mul]; rfl

/-- Negation of `directionalHessian` in its second direction argument. -/
theorem directionalHessian_neg_right {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x v w : EuclideanSpace ℝ (Fin d)) :
    directionalHessian u x v (-w) = -directionalHessian u x v w := by
  rw [directionalHessian_def, ContinuousLinearMap.map_neg]; rfl

/-- Symmetry of `directionalHessian` at a `C^2` point: `(v · ∇)(w · ∇) u = (w · ∇)(v · ∇) u`. -/
theorem directionalHessian_comm {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hu : ContDiffAt ℝ 2 u x)
    (v w : EuclideanSpace ℝ (Fin d)) :
    directionalHessian u x v w = directionalHessian u x w v :=
  (hu.isSymmSndFDerivAt (by simp)).eq v w

/-- Polarization identity for symmetric bilinear forms applied to
`(1 / 2) * (B d_k d_k - B d_j d_j)` along `edgeMidpoint x_j x_k - x_a` and `x_k - x_j`. -/
private lemma directionalHessian_half_sub_eq {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x_a : EuclideanSpace ℝ (Fin d)} (hu : ContDiffAt ℝ 2 u x_a)
    (x_j x_k : EuclideanSpace ℝ (Fin d)) :
    -(1 / 2 : ℝ) * directionalHessian u x_a (x_k - x_a) (x_k - x_a) +
        (1 / 2 : ℝ) * directionalHessian u x_a (x_j - x_a) (x_j - x_a) =
      -directionalHessian u x_a (edgeMidpoint x_j x_k - x_a) (x_k - x_j) := by
  let d_j := x_j - x_a
  let d_k := x_k - x_a
  have hmid : edgeMidpoint x_j x_k - x_a = (1 / 2 : ℝ) • (d_j + d_k) := by
    rw [edgeMidpoint_def]; dsimp [d_j, d_k]; ext i; simp; ring
  have hsub : x_k - x_j = d_k - d_j := by dsimp [d_j, d_k]; abel
  change -(1 / 2 : ℝ) * directionalHessian u x_a d_k d_k +
      (1 / 2 : ℝ) * directionalHessian u x_a d_j d_j =
    -directionalHessian u x_a (edgeMidpoint x_j x_k - x_a) (x_k - x_j)
  conv_rhs =>
    rw [hmid, hsub, directionalHessian_smul_left, directionalHessian_add_left,
      directionalHessian_sub_right u x_a d_j d_k d_j,
      directionalHessian_sub_right u x_a d_k d_k d_j,
      directionalHessian_comm hu d_j d_k]
  ring

/-! ### 2. 1D-Path Taylor Remainder, Jump Decomposition, and Upper Bounds -/

private lemma path_hasDerivAt_chain {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x_a v : EuclideanSpace ℝ (Fin d)} {s : ℝ}
    (hs : ContDiffAt ℝ 3 u (x_a + s • v)) :
    HasDerivAt (fun t : ℝ ↦ u (x_a + t • v)) (fderiv ℝ u (x_a + s • v) v) s ∧
      HasDerivAt (fun t : ℝ ↦ fderiv ℝ u (x_a + t • v) v)
        (fderiv ℝ (fderiv ℝ u) (x_a + s • v) v v) s ∧
      HasDerivAt (fun t : ℝ ↦ fderiv ℝ (fderiv ℝ u) (x_a + t • v) v v)
        (fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (x_a + s • v) v v v) s := by
  have hg : ∀ t : ℝ, HasDerivAt (fun r : ℝ ↦ x_a + r • v) v t := fun t ↦ by
    have h := ((hasDerivAt_id' t).smul_const v).const_add x_a
    rwa [one_smul] at h
  have h0 : DifferentiableAt ℝ u (x_a + s • v) := hs.differentiableAt (by norm_num)
  have hs1 : ContDiffAt ℝ 2 (fderiv ℝ u) (x_a + s • v) :=
    hs.fderiv_right (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)
  have h1 : DifferentiableAt ℝ (fderiv ℝ u) (x_a + s • v) := hs1.differentiableAt (by norm_num)
  have hs2 : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ u)) (x_a + s • v) :=
    hs1.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have h2 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ u)) (x_a + s • v) :=
    hs2.differentiableAt (by norm_num)
  let ev1 : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ v
  let ev2 : (EuclideanSpace ℝ (Fin d) →L[ℝ] (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) →L[ℝ]
      (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
    ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) v
  have hd1 : HasDerivAt (fun t : ℝ ↦ fderiv ℝ u (x_a + t • v) v)
      (fderiv ℝ (fderiv ℝ u) (x_a + s • v) v v) s :=
    ev1.hasFDerivAt.comp_hasDerivAt s (h1.hasFDerivAt.comp_hasDerivAt s (hg s))
  have hd2 : HasDerivAt (fun t : ℝ ↦ fderiv ℝ (fderiv ℝ u) (x_a + t • v) v v)
      (fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (x_a + s • v) v v v) s :=
    (ev1.comp ev2).hasFDerivAt.comp_hasDerivAt s (h2.hasFDerivAt.comp_hasDerivAt s (hg s))
  exact ⟨h0.hasFDerivAt.comp_hasDerivAt s (hg s), hd1, hd2⟩

private lemma thirdFDeriv_norm_le {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {y v : EuclideanSpace ℝ (Fin d)} {M₃ : ℝ}
    (hM : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) y‖ ≤ M₃) :
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) y v v v‖ ≤ M₃ * ‖v‖ ^ 3 := by
  let A := fderiv ℝ (fderiv ℝ (fderiv ℝ u)) y
  have h1 : ‖A v v v‖ ≤ ‖A v v‖ * ‖v‖ := (A v v).le_opNorm v
  have h2 : ‖A v v‖ ≤ ‖A v‖ * ‖v‖ := (A v).le_opNorm v
  have h3 : ‖A v‖ ≤ ‖A‖ * ‖v‖ := A.le_opNorm v
  have hnn : 0 ≤ ‖v‖ := norm_nonneg v
  calc ‖A v v v‖ ≤ ‖A v v‖ * ‖v‖ := h1
    _ ≤ (‖A v‖ * ‖v‖) * ‖v‖ := mul_le_mul_of_nonneg_right h2 hnn
    _ ≤ ((‖A‖ * ‖v‖) * ‖v‖) * ‖v‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 hnn) hnn
    _ = ‖A‖ * ‖v‖ ^ 3 := by ring
    _ ≤ M₃ * ‖v‖ ^ 3 := mul_le_mul_of_nonneg_right hM (by positivity)

/-- Quantitative second-order Taylor remainder bound for `linearReconstruction` around `x_a`:
assuming `C^3` smoothness along `[x_a, x]` with third Fréchet derivative bounded by `M₃`,
`linearReconstruction x_a x (u x) (gradient u x)` equals
`u x_a - (1 / 2) * directionalHessian u x_a (x - x_a) (x - x_a)` up to error at most
`(3 / 2) * M₃ * ‖x - x_a‖ ^ 3`. -/
theorem linearReconstruction_taylor_error_bound {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {x_a x : EuclideanSpace ℝ (Fin d)} {M₃ : ℝ}
    (hx : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 3 u (x_a + t • (x - x_a)))
    (hM : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (x_a + t • (x - x_a))‖ ≤ M₃) :
    |linearReconstruction x_a x (u x) (gradient u x) -
        (u x_a - (1 / 2 : ℝ) * directionalHessian u x_a (x - x_a) (x - x_a))| ≤
      (3 / 2 : ℝ) * M₃ * ‖x - x_a‖ ^ 3 := by
  let v : EuclideanSpace ℝ (Fin d) := x - x_a
  let g : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ x_a + t • v
  let φ : ℝ → ℝ := fun t ↦ u (g t)
  let φ₁ : ℝ → ℝ := fun t ↦ fderiv ℝ u (g t) v
  let φ₂ : ℝ → ℝ := fun t ↦ fderiv ℝ (fderiv ℝ u) (g t) v v
  let φ₃ : ℝ → ℝ := fun t ↦ fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (g t) v v v
  have hg_smooth : ContDiff ℝ 3 g :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hφ_at : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 3 φ t := fun t ht ↦
    (hx t ht).comp t (hg_smooth.contDiffAt)
  have hφ₁_at : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 φ₁ t := fun t ht ↦ by
    let ev1 : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ v
    have hcomp : ContDiffAt ℝ 2 (fun s : ℝ ↦ fderiv ℝ u (g s)) t :=
      ((hx t ht).fderiv_right (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)).comp t
        (hg_smooth.of_le (by norm_num)).contDiffAt
    exact ev1.contDiff.contDiffAt.comp t hcomp
  have hφ_on : ContDiffOn ℝ ((2 + 1 : ℕ) : WithTop ℕ∞) φ (Icc 0 1) := fun t ht ↦
    (hφ_at t ht).contDiffWithinAt
  have hφ₁_on : ContDiffOn ℝ ((1 + 1 : ℕ) : WithTop ℕ∞) φ₁ (Icc 0 1) := fun t ht ↦
    (hφ₁_at t ht).contDiffWithinAt
  have hnhds : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ s in 𝓝 t, ContDiffAt ℝ 3 u (g s) := fun t ht ↦ by
    have hev : ∀ᶠ y in 𝓝 (g t), ContDiffAt ℝ 3 u y :=
      (hx t ht).eventually (by simp)
    exact hg_smooth.continuous.continuousAt.tendsto hev
  have hderiv_phi : ∀ t ∈ Icc (0 : ℝ) 1, deriv φ t = φ₁ t := fun t ht ↦
    (path_hasDerivAt_chain (hx t ht)).1.deriv
  have hderiv_phi_nhds : ∀ t ∈ Icc (0 : ℝ) 1, deriv φ =ᶠ[𝓝 t] φ₁ := fun t ht ↦ by
    filter_upwards [hnhds t ht] with s hs
    exact (path_hasDerivAt_chain hs).1.deriv
  have hderiv_phi1_nhds : ∀ t ∈ Icc (0 : ℝ) 1, deriv φ₁ =ᶠ[𝓝 t] φ₂ := fun t ht ↦ by
    filter_upwards [hnhds t ht] with s hs
    exact (path_hasDerivAt_chain hs).2.1.deriv
  have hid_φ2_nhds : ∀ t ∈ Icc (0 : ℝ) 1, iteratedDeriv 2 φ =ᶠ[𝓝 t] φ₂ := fun t ht ↦ by
    filter_upwards [hnhds t ht] with s hs
    have hds : deriv φ =ᶠ[𝓝 s] φ₁ := by
      filter_upwards [hg_smooth.continuous.continuousAt.tendsto (hs.eventually (by simp))] with
        r hr
      exact (path_hasDerivAt_chain hr).1.deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, Filter.EventuallyEq.deriv_eq hds]
    exact (path_hasDerivAt_chain hs).2.1.deriv
  have hid_φ2 : ∀ t ∈ Icc (0 : ℝ) 1, iteratedDeriv 2 φ t = φ₂ t := fun t ht ↦
    (hid_φ2_nhds t ht).self_of_nhds
  have hid_φ3 : ∀ t ∈ Icc (0 : ℝ) 1, iteratedDeriv 3 φ t = φ₃ t := fun t ht ↦ by
    rw [iteratedDeriv_succ, Filter.EventuallyEq.deriv_eq (hid_φ2_nhds t ht)]
    exact (path_hasDerivAt_chain (hx t ht)).2.2.deriv
  have hid_φ₁2 : ∀ t ∈ Icc (0 : ℝ) 1, iteratedDeriv 2 φ₁ t = φ₃ t := fun t ht ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      Filter.EventuallyEq.deriv_eq (hderiv_phi1_nhds t ht)]
    exact (path_hasDerivAt_chain (hx t ht)).2.2.deriv
  have hu0 : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hb_φ : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖iteratedDerivWithin 3 φ (Icc 0 1) t‖ ≤ M₃ * ‖v‖ ^ 3 := fun t ht ↦ by
    rw [iteratedDerivWithin_eq_iteratedDeriv hu0 (hφ_at t ht) ht, hid_φ3 t ht]
    exact thirdFDeriv_norm_le (hM t ht)
  have hb_φ₁ : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖iteratedDerivWithin 2 φ₁ (Icc 0 1) t‖ ≤ M₃ * ‖v‖ ^ 3 := fun t ht ↦ by
    rw [iteratedDerivWithin_eq_iteratedDeriv hu0 (hφ₁_at t ht) ht, hid_φ₁2 t ht]
    exact thirdFDeriv_norm_le (hM t ht)
  have hrem_φ := taylor_mean_remainder_bound (a := (0 : ℝ)) (b := 1) (x := 1) (n := 2)
    hφ_on (right_mem_Icc.mpr zero_le_one) hb_φ
  have hrem_φ₁ := taylor_mean_remainder_bound (a := (0 : ℝ)) (b := 1) (x := 1) (n := 1)
    hφ₁_on (right_mem_Icc.mpr zero_le_one) hb_φ₁
  have htay_φ : taylorWithinEval φ 2 (Icc (0 : ℝ) 1) 0 1 =
      φ 0 + φ₁ 0 + (1 / 2 : ℝ) * φ₂ 0 := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have h0m : iteratedDerivWithin 0 φ (Icc 0 1) 0 = φ 0 := by simp
    have h1m : iteratedDerivWithin 1 φ (Icc 0 1) 0 = φ₁ 0 := by
      rw [iteratedDerivWithin_eq_iteratedDeriv hu0
        ((hφ_at 0 (left_mem_Icc.mpr zero_le_one)).of_le (by norm_num))
        (left_mem_Icc.mpr zero_le_one), iteratedDeriv_one]
      exact hderiv_phi 0 (left_mem_Icc.mpr zero_le_one)
    have h2m : iteratedDerivWithin 2 φ (Icc 0 1) 0 = φ₂ 0 := by
      rw [iteratedDerivWithin_eq_iteratedDeriv hu0
        ((hφ_at 0 (left_mem_Icc.mpr zero_le_one)).of_le (by norm_num))
        (left_mem_Icc.mpr zero_le_one)]
      exact hid_φ2 0 (left_mem_Icc.mpr zero_le_one)
    rw [h0m, h1m, h2m]
    norm_num [Nat.factorial]
  have htay_φ₁ : taylorWithinEval φ₁ 1 (Icc (0 : ℝ) 1) 0 1 = φ₁ 0 + φ₂ 0 := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_one]
    have h0m : iteratedDerivWithin 0 φ₁ (Icc 0 1) 0 = φ₁ 0 := by simp
    have h1m : iteratedDerivWithin 1 φ₁ (Icc 0 1) 0 = φ₂ 0 := by
      rw [iteratedDerivWithin_eq_iteratedDeriv hu0
        ((hφ₁_at 0 (left_mem_Icc.mpr zero_le_one)).of_le (by norm_num))
        (left_mem_Icc.mpr zero_le_one), iteratedDeriv_one]
      exact (path_hasDerivAt_chain (hx 0 (left_mem_Icc.mpr zero_le_one))).2.1.deriv
    rw [h0m, h1m]
    norm_num [Nat.factorial]
  have hval_φ1 : φ 1 = u x := by simp [φ, g, v]
  have hval_φ0 : φ 0 = u x_a := by simp [φ, g]
  have hval_φ₁1 : φ₁ 1 = -⟪x_a - x, gradient u x⟫ := by
    dsimp only [φ₁, g, v]
    rw [one_smul, add_sub_cancel, ← inner_gradient_left,
      show x - x_a = -(x_a - x) by abel, inner_neg_right, real_inner_comm]
  have hval_φ₂0 : φ₂ 0 = directionalHessian u x_a (x - x_a) (x - x_a) := by
    simp [φ₂, g, v, directionalHessian_apply]
  rw [htay_φ] at hrem_φ
  rw [htay_φ₁] at hrem_φ₁
  norm_num [Real.norm_eq_abs, Nat.factorial] at hrem_φ hrem_φ₁
  rw [linearReconstruction_apply, ← hval_φ1, show ⟪x_a - x, gradient u x⟫ = -φ₁ 1 by linarith,
    ← hval_φ0, ← hval_φ₂0]
  have hdiff : φ 1 + -φ₁ 1 - (φ 0 - 1 / 2 * φ₂ 0) =
      (φ 1 - (φ 0 + φ₁ 0 + 1 / 2 * φ₂ 0)) - (φ₁ 1 - (φ₁ 0 + φ₂ 0)) := by ring
  rw [hdiff]
  calc |(φ 1 - (φ 0 + φ₁ 0 + 1 / 2 * φ₂ 0)) - (φ₁ 1 - (φ₁ 0 + φ₂ 0))|
      ≤ |φ 1 - (φ 0 + φ₁ 0 + 1 / 2 * φ₂ 0)| + |φ₁ 1 - (φ₁ 0 + φ₂ 0)| := abs_sub _ _
    _ ≤ M₃ * ‖v‖ ^ 3 / 2 + M₃ * ‖v‖ ^ 3 := add_le_add hrem_φ hrem_φ₁
    _ = (3 / 2 : ℝ) * M₃ * ‖x - x_a‖ ^ 3 := by dsimp [v]; ring

/-- Multivariable Hessian and gradient-error decomposition bound for `solutionJumpAt`:
letting `err_j = g_j - ∇u(x_j)` and `err_k = g_k - ∇u(x_k)`,
`solutionJumpAt x_a x_j x_k (u x_j) (u x_k) g_j g_k` approximates
`-directionalHessian u x_a (edgeMidpoint x_j x_k - x_a) (x_k - x_j) +`
`⟪x_a - x_k, err_k⟫ - ⟪x_a - x_j, err_j⟫`
within `(3 / 2) * M₃ * (‖x_j - x_a‖ ^ 3 + ‖x_k - x_a‖ ^ 3)`. -/
theorem solutionJumpAt_hessian_decomp_bound {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {x_a x_j x_k g_j g_k : EuclideanSpace ℝ (Fin d)}
    {M₃ : ℝ}
    (hj : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 3 u (x_a + t • (x_j - x_a)))
    (hk : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 3 u (x_a + t • (x_k - x_a)))
    (hMj : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (x_a + t • (x_j - x_a))‖ ≤ M₃)
    (hMk : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (x_a + t • (x_k - x_a))‖ ≤ M₃) :
    let err_j := g_j - gradient u x_j
    let err_k := g_k - gradient u x_k
    |solutionJumpAt x_a x_j x_k (u x_j) (u x_k) g_j g_k -
        (-directionalHessian u x_a (edgeMidpoint x_j x_k - x_a) (x_k - x_j) +
          ⟪x_a - x_k, err_k⟫ - ⟪x_a - x_j, err_j⟫)| ≤
      (3 / 2 : ℝ) * M₃ * (‖x_j - x_a‖ ^ 3 + ‖x_k - x_a‖ ^ 3) := by
  intro err_j err_k
  have hu_a : ContDiffAt ℝ 2 u x_a := by
    have h0 := hj 0 (left_mem_Icc.mpr zero_le_one)
    rw [zero_smul, add_zero] at h0
    exact h0.of_le (by norm_num)
  have hbd_j := linearReconstruction_taylor_error_bound hj hMj
  have hbd_k := linearReconstruction_taylor_error_bound hk hMk
  have hhess := directionalHessian_half_sub_eq hu_a x_j x_k
  have hdecomp :
      solutionJumpAt x_a x_j x_k (u x_j) (u x_k) g_j g_k -
          (-directionalHessian u x_a (edgeMidpoint x_j x_k - x_a) (x_k - x_j) +
            ⟪x_a - x_k, err_k⟫ - ⟪x_a - x_j, err_j⟫) =
        (linearReconstruction x_a x_k (u x_k) (gradient u x_k) -
          (u x_a - (1 / 2 : ℝ) * directionalHessian u x_a (x_k - x_a) (x_k - x_a))) -
        (linearReconstruction x_a x_j (u x_j) (gradient u x_j) -
          (u x_a - (1 / 2 : ℝ) * directionalHessian u x_a (x_j - x_a) (x_j - x_a))) := by
    rw [solutionJumpAt_apply, linearReconstruction_apply, linearReconstruction_apply, ← hhess]
    have hgk : g_k = gradient u x_k + err_k := by simp [err_k]
    have hgj : g_j = gradient u x_j + err_j := by simp [err_j]
    rw [hgk, hgj, inner_add_right, inner_add_right]
    ring
  rw [hdecomp]
  calc |(_ : ℝ) - (_ : ℝ)| ≤ |_| + |_| := abs_sub _ _
    _ ≤ (3 / 2 : ℝ) * M₃ * ‖x_k - x_a‖ ^ 3 + (3 / 2 : ℝ) * M₃ * ‖x_j - x_a‖ ^ 3 :=
      add_le_add hbd_k hbd_j
    _ = (3 / 2 : ℝ) * M₃ * (‖x_j - x_a‖ ^ 3 + ‖x_k - x_a‖ ^ 3) := by ring

/-- Upper bound for the linearly reconstructed solution jump with first-order gradient errors
`h • C_j + rem_j` and `h • C_k + rem_k`. -/
theorem abs_solutionJumpAt_le {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x_a x_j x_k C_j C_k rem_j rem_k : EuclideanSpace ℝ (Fin d)} {h M₃ : ℝ}
    (hj : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 3 u (x_a + t • (x_j - x_a)))
    (hk : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 3 u (x_a + t • (x_k - x_a)))
    (hMj : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (x_a + t • (x_j - x_a))‖ ≤ M₃)
    (hMk : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (x_a + t • (x_k - x_a))‖ ≤ M₃) :
    |solutionJumpAt x_a x_j x_k (u x_j) (u x_k)
        (gradient u x_j + h • C_j + rem_j) (gradient u x_k + h • C_k + rem_k)| ≤
      |directionalHessian u x_a (edgeMidpoint x_j x_k - x_a) (x_k - x_j)| +
        |⟪x_a - x_k, h • C_k⟫| + |⟪x_a - x_j, h • C_j⟫| +
        |⟪x_a - x_k, rem_k⟫| + |⟪x_a - x_j, rem_j⟫| +
        (3 / 2 : ℝ) * M₃ * (‖x_j - x_a‖ ^ 3 + ‖x_k - x_a‖ ^ 3) := by
  have hdec := solutionJumpAt_hessian_decomp_bound
    (g_j := gradient u x_j + h • C_j + rem_j) (g_k := gradient u x_k + h • C_k + rem_k)
    hj hk hMj hMk
  dsimp only at hdec
  have hej : (gradient u x_j + h • C_j + rem_j) - gradient u x_j = h • C_j + rem_j := by abel
  have hek : (gradient u x_k + h • C_k + rem_k) - gradient u x_k = h • C_k + rem_k := by abel
  rw [hej, hek, inner_add_right, inner_add_right] at hdec
  have htri : |solutionJumpAt x_a x_j x_k (u x_j) (u x_k)
        (gradient u x_j + h • C_j + rem_j) (gradient u x_k + h • C_k + rem_k)| ≤
      |-directionalHessian u x_a (edgeMidpoint x_j x_k - x_a) (x_k - x_j) +
          (⟪x_a - x_k, h • C_k⟫ + ⟪x_a - x_k, rem_k⟫) -
          (⟪x_a - x_j, h • C_j⟫ + ⟪x_a - x_j, rem_j⟫)| +
        (3 / 2 : ℝ) * M₃ * (‖x_j - x_a‖ ^ 3 + ‖x_k - x_a‖ ^ 3) := by
    have hs := abs_sub_abs_le_abs_sub
      (solutionJumpAt x_a x_j x_k (u x_j) (u x_k)
        (gradient u x_j + h • C_j + rem_j) (gradient u x_k + h • C_k + rem_k))
      (-directionalHessian u x_a (edgeMidpoint x_j x_k - x_a) (x_k - x_j) +
        (⟪x_a - x_k, h • C_k⟫ + ⟪x_a - x_k, rem_k⟫) -
        (⟪x_a - x_j, h • C_j⟫ + ⟪x_a - x_j, rem_j⟫))
    linarith
  have hmain :
      |-directionalHessian u x_a (edgeMidpoint x_j x_k - x_a) (x_k - x_j) +
          (⟪x_a - x_k, h • C_k⟫ + ⟪x_a - x_k, rem_k⟫) -
          (⟪x_a - x_j, h • C_j⟫ + ⟪x_a - x_j, rem_j⟫)| ≤
        |directionalHessian u x_a (edgeMidpoint x_j x_k - x_a) (x_k - x_j)| +
          |⟪x_a - x_k, h • C_k⟫| + |⟪x_a - x_j, h • C_j⟫| +
          |⟪x_a - x_k, rem_k⟫| + |⟪x_a - x_j, rem_j⟫| := by
    have h1 := abs_add_le
      (-directionalHessian u x_a (edgeMidpoint x_j x_k - x_a) (x_k - x_j) +
        ⟪x_a - x_k, h • C_k⟫ + ⟪x_a - x_k, rem_k⟫)
      (-(⟪x_a - x_j, h • C_j⟫ + ⟪x_a - x_j, rem_j⟫))
    have h2 := abs_add_le
      (-directionalHessian u x_a (edgeMidpoint x_j x_k - x_a) (x_k - x_j) +
        ⟪x_a - x_k, h • C_k⟫)
      ⟪x_a - x_k, rem_k⟫
    have h3 := abs_add_le (-directionalHessian u x_a (edgeMidpoint x_j x_k - x_a) (x_k - x_j))
      ⟪x_a - x_k, h • C_k⟫
    have h4 := abs_add_le ⟪x_a - x_j, h • C_j⟫ ⟪x_a - x_j, rem_j⟫
    rw [abs_neg] at h1 h3
    rw [show -directionalHessian u x_a (edgeMidpoint x_j x_k - x_a) (x_k - x_j) +
        (⟪x_a - x_k, h • C_k⟫ + ⟪x_a - x_k, rem_k⟫) -
        (⟪x_a - x_j, h • C_j⟫ + ⟪x_a - x_j, rem_j⟫) =
      (-directionalHessian u x_a (edgeMidpoint x_j x_k - x_a) (x_k - x_j) +
        ⟪x_a - x_k, h • C_k⟫ + ⟪x_a - x_k, rem_k⟫) +
        -(⟪x_a - x_j, h • C_j⟫ + ⟪x_a - x_j, rem_j⟫) by ring]
    linarith
  linarith

/-- Edge-midpoint Hessian elimination: choosing `x_a = edgeMidpoint x_j x_k` eliminates the leading
curvature/Hessian term completely, leaving only `(1/2)|⟪x_k - x_j, err_k⟫|`,
`(1/2)|⟪x_k - x_j, err_j⟫|`, and `(3 / 8) * M₃ * ‖x_k - x_j‖ ^ 3`. -/
theorem abs_edgeMidpointJump_le {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x_j x_k C_j C_k rem_j rem_k : EuclideanSpace ℝ (Fin d)} {h M₃ : ℝ}
    (hj : ∀ t ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ 3 u (edgeMidpoint x_j x_k + t • (x_j - edgeMidpoint x_j x_k)))
    (hk : ∀ t ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ 3 u (edgeMidpoint x_j x_k + t • (x_k - edgeMidpoint x_j x_k)))
    (hMj : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u))
        (edgeMidpoint x_j x_k + t • (x_j - edgeMidpoint x_j x_k))‖ ≤ M₃)
    (hMk : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u))
        (edgeMidpoint x_j x_k + t • (x_k - edgeMidpoint x_j x_k))‖ ≤ M₃) :
    |edgeMidpointJump x_j x_k (u x_j) (u x_k)
        (gradient u x_j + h • C_j + rem_j) (gradient u x_k + h • C_k + rem_k)| ≤
      (1 / 2 : ℝ) * (|⟪x_k - x_j, h • C_k⟫| + |⟪x_k - x_j, h • C_j⟫|) +
        (1 / 2 : ℝ) * (|⟪x_k - x_j, rem_k⟫| + |⟪x_k - x_j, rem_j⟫|) +
        (3 / 8 : ℝ) * M₃ * ‖x_k - x_j‖ ^ 3 := by
  have hle := abs_solutionJumpAt_le (C_j := C_j) (C_k := C_k)
    (rem_j := rem_j) (rem_k := rem_k) (h := h) hj hk hMj hMk
  rw [edgeMidpointJump_def]
  have hhess : directionalHessian u (edgeMidpoint x_j x_k)
      (edgeMidpoint x_j x_k - edgeMidpoint x_j x_k) (x_k - x_j) = 0 := by
    rw [sub_self, directionalHessian_zero_left]
  have hdk : edgeMidpoint x_j x_k - x_k = (-(1 / 2 : ℝ)) • (x_k - x_j) := by
    rw [edgeMidpoint_def]; ext i; simp; ring
  have hdj : edgeMidpoint x_j x_k - x_j = (1 / 2 : ℝ) • (x_k - x_j) := by
    rw [edgeMidpoint_def]; ext i; simp; ring
  have hnj : x_j - edgeMidpoint x_j x_k = (-(1 / 2 : ℝ)) • (x_k - x_j) := by
    rw [edgeMidpoint_def]; ext i; simp; ring
  have hnk : x_k - edgeMidpoint x_j x_k = (1 / 2 : ℝ) • (x_k - x_j) := by
    rw [edgeMidpoint_def]; ext i; simp; ring
  rw [hhess, abs_zero, zero_add] at hle
  rw [hdk, hdj, hnj, hnk] at hle
  simp only [real_inner_smul_left, abs_mul, abs_neg,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), norm_smul, Real.norm_eq_abs] at hle
  linarith

/-- Quadratic least-squares gradient reduction for `solutionJumpAt`: when first-order gradient
errors vanish (leaving remainder errors `rem_j`, `rem_k`), only the directional Hessian term,
remainder terms, and cubic Taylor terms remain in the jump upper bound. -/
theorem abs_solutionJumpAt_quadraticLSQ_le {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x_a x_j x_k rem_j rem_k : EuclideanSpace ℝ (Fin d)} {M₃ : ℝ}
    (hj : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 3 u (x_a + t • (x_j - x_a)))
    (hk : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 3 u (x_a + t • (x_k - x_a)))
    (hMj : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (x_a + t • (x_j - x_a))‖ ≤ M₃)
    (hMk : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (x_a + t • (x_k - x_a))‖ ≤ M₃) :
    |solutionJumpAt x_a x_j x_k (u x_j) (u x_k)
        (gradient u x_j + rem_j) (gradient u x_k + rem_k)| ≤
      |directionalHessian u x_a (edgeMidpoint x_j x_k - x_a) (x_k - x_j)| +
        |⟪x_a - x_k, rem_k⟫| + |⟪x_a - x_j, rem_j⟫| +
        (3 / 2 : ℝ) * M₃ * (‖x_j - x_a‖ ^ 3 + ‖x_k - x_a‖ ^ 3) := by
  have hle := abs_solutionJumpAt_le (C_j := 0) (C_k := 0)
    (rem_j := rem_j) (rem_k := rem_k) (h := 0) hj hk hMj hMk
  simpa only [zero_smul, add_zero, inner_zero_right, abs_zero] using hle

/-! ### 3. Quadratic-Form Cancellation, Optimality, Asymptotics, and Sharpness -/

/-- Exact jump formula for any continuous bilinear quadratic scalar field
`u x = u₀ + ⟪v, x⟫ + B x x` on `ℝ^d` with exact gradients:
`solutionJumpAt x_a x_j x_k (u x_j) (u x_k) (∇u x_j) (∇u x_k) = -2 B (x_EM - x_a) (x_k - x_j)`
when `B` is symmetric. -/
theorem solutionJumpAt_quadraticForm_eq {d : ℕ} (u₀ : ℝ) (v : EuclideanSpace ℝ (Fin d))
    (B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (hB : ∀ y z, B y z = B z y)
    (x_a x_j x_k : EuclideanSpace ℝ (Fin d)) :
    let u : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ u₀ + ⟪v, x⟫ + B x x
    solutionJumpAt x_a x_j x_k (u x_j) (u x_k) (gradient u x_j) (gradient u x_k) =
      -2 * B (edgeMidpoint x_j x_k - x_a) (x_k - x_j) := by
  intro u
  have hf_u : ∀ x : EuclideanSpace ℝ (Fin d),
      HasFDerivAt u (toDual ℝ (EuclideanSpace ℝ (Fin d)) v +
        (B x + B.flip x)) x := fun x ↦ by
    have hv : HasFDerivAt (fun y ↦ u₀ + ⟪v, y⟫)
        (toDual ℝ (EuclideanSpace ℝ (Fin d)) v) x := by
      have hlin : (fun y ↦ ⟪v, y⟫) = fun y ↦ toDual ℝ (EuclideanSpace ℝ (Fin d)) v y := by
        ext y; rw [toDual_apply_apply]
      have hdv : HasFDerivAt (fun y ↦ ⟪v, y⟫)
          (toDual ℝ (EuclideanSpace ℝ (Fin d)) v) x := by
        rw [hlin]; exact ContinuousLinearMap.hasFDerivAt _
      exact hdv.const_add u₀
    have hBq : HasFDerivAt (fun y ↦ B y y) (B x + B.flip x) x := by
      have h := B.hasFDerivAt_of_bilinear (hasFDerivAt_id x) (hasFDerivAt_id x)
      rw [show ((ContinuousLinearMap.precompR (EuclideanSpace ℝ (Fin d)) B) (id x))
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) +
          ((ContinuousLinearMap.precompL (EuclideanSpace ℝ (Fin d)) B)
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))) (id x) =
          B x + B.flip x by ext w; simp] at h
      exact h
    exact hv.add hBq
  have hinner_eval : ∀ x w : EuclideanSpace ℝ (Fin d),
      ⟪w, gradient u x⟫ = ⟪v, w⟫ + 2 * B x w := fun x w ↦ by
    rw [real_inner_comm, inner_gradient_left, (hf_u x).fderiv]
    simp only [add_apply, toDual_apply_apply, ContinuousLinearMap.flip_apply, hB w x]
    ring
  rw [solutionJumpAt_apply, hinner_eval x_k (x_a - x_k), hinner_eval x_j (x_a - x_j)]
  have huv : (u₀ + ⟪v, x_k⟫ + B x_k x_k + ⟪v, x_a - x_k⟫) -
      (u₀ + ⟪v, x_j⟫ + B x_j x_j + ⟪v, x_a - x_j⟫) = B x_k x_k - B x_j x_j := by
    rw [inner_sub_right, inner_sub_right]; ring
  let d_j := x_j - x_a
  let d_k := x_k - x_a
  have hxk : x_k = x_a + d_k := by dsimp [d_k]; abel
  have hxj : x_j = x_a + d_j := by dsimp [d_j]; abel
  have hak : x_a - x_k = -d_k := by dsimp [d_k]; abel
  have haj : x_a - x_j = -d_j := by dsimp [d_j]; abel
  have hmid : edgeMidpoint x_j x_k - x_a = (1 / 2 : ℝ) • (d_j + d_k) := by
    rw [edgeMidpoint_def]; dsimp [d_j, d_k]; ext i; simp; ring
  have hB_shift : ∀ a w : EuclideanSpace ℝ (Fin d),
      B (a + w) (a + w) + 2 * B (a + w) (-w) = B a a - B w w := fun a w ↦ by
    simp only [ContinuousLinearMap.map_add, ContinuousLinearMap.map_neg, add_apply, hB w a]
    ring
  have hB_bilin : ∀ a b : EuclideanSpace ℝ (Fin d),
      -2 * B ((1 / 2 : ℝ) • (a + b)) (b - a) = -(B b b) + B a a := fun a b ↦ by
    simp only [ContinuousLinearMap.map_smul, ContinuousLinearMap.map_add, smul_apply, add_apply,
      ContinuousLinearMap.map_sub, smul_eq_mul, hB a b]
    ring
  have h1 : B x_k x_k + 2 * B x_k (x_a - x_k) - (B x_j x_j + 2 * B x_j (x_a - x_j)) =
      -(B d_k d_k) + B d_j d_j := by
    rw [hak, haj, hxk, hxj, hB_shift x_a d_k, hB_shift x_a d_j]
    ring
  have h2 : -2 * B (edgeMidpoint x_j x_k - x_a) (x_k - x_j) =
      -(B d_k d_k) + B d_j d_j := by
    rw [hmid, show x_k - x_j = d_k - d_j by dsimp [d_j, d_k]; abel, hB_bilin d_j d_k]
  dsimp only [u]
  rw [inner_sub_right, inner_sub_right]
  linarith

/-- For every continuous symmetric bilinear quadratic scalar field `u(x) = u₀ + ⟪v, x⟫ + B x x`,
the edge-midpoint jump vanishes identically across all pairs of cell centers `x_j, x_k`. -/
theorem edgeMidpointJump_quadraticForm_eq_zero {d : ℕ} (u₀ : ℝ)
    (v : EuclideanSpace ℝ (Fin d))
    (B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (hB : ∀ y z, B y z = B z y) (x_j x_k : EuclideanSpace ℝ (Fin d)) :
    let u : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ u₀ + ⟪v, x⟫ + B x x
    edgeMidpointJump x_j x_k (u x_j) (u x_k) (gradient u x_j) (gradient u x_k) = 0 := by
  intro u
  rw [edgeMidpointJump_def, solutionJumpAt_quadraticForm_eq u₀ v B hB, sub_self,
    ContinuousLinearMap.map_zero, zero_apply, mul_zero]

/-- Geometric optimality of the edge midpoint for worst-case gradient-error bounds:
`edgeMidpoint x_j x_k` achieves the minimum `‖x_k - x_j‖` of `‖x_a - x_k‖ + ‖x_a - x_j‖`
over all `x_a`. -/
theorem edgeMidpoint_minimizes_dist_sum {d : ℕ}
    (x_a x_j x_k : EuclideanSpace ℝ (Fin d)) :
    ‖edgeMidpoint x_j x_k - x_k‖ + ‖edgeMidpoint x_j x_k - x_j‖ = ‖x_k - x_j‖ ∧
      ‖edgeMidpoint x_j x_k - x_k‖ + ‖edgeMidpoint x_j x_k - x_j‖ ≤
        ‖x_a - x_k‖ + ‖x_a - x_j‖ := by
  have hsum : ‖edgeMidpoint x_j x_k - x_k‖ + ‖edgeMidpoint x_j x_k - x_j‖ = ‖x_k - x_j‖ := by
    have hk : edgeMidpoint x_j x_k - x_k = (-(1 / 2 : ℝ)) • (x_k - x_j) := by
      rw [edgeMidpoint_def]; ext i; simp; ring
    have hj : edgeMidpoint x_j x_k - x_j = (1 / 2 : ℝ) • (x_k - x_j) := by
      rw [edgeMidpoint_def]; ext i; simp; ring
    rw [hk, hj, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    ring
  refine ⟨hsum, ?_⟩
  rw [hsum]
  calc ‖x_k - x_j‖ = ‖(x_k - x_a) + (x_a - x_j)‖ := by congr 1; abel
    _ ≤ ‖x_k - x_a‖ + ‖x_a - x_j‖ := norm_add_le _ _
    _ = ‖x_a - x_k‖ + ‖x_a - x_j‖ := by rw [norm_sub_rev]

private lemma local_contDiffAt3_thirdFDeriv_bound {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hu : ContDiffAt ℝ 3 u x₀) :
    ∃ r > 0, ∃ M₃ : ℝ,
      (∀ y ∈ Metric.ball x₀ r, ContDiffAt ℝ 3 u y) ∧
      (∀ y ∈ Metric.ball x₀ r, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) y‖ ≤ M₃) := by
  rcases hu.contDiffOn (m := 3) le_rfl (by simp) with ⟨U, hU, hU_on⟩
  rcases Metric.mem_nhds_iff.mp hU with ⟨r₁, hr₁, hball₁⟩
  have hs3 : ContDiffAt ℝ 0 (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) x₀ :=
    ((hu.fderiv_right (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)).fderiv_right
      (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).fderiv_right
      (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)
  have hcont : ContinuousAt (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) x₀ := hs3.continuousAt
  rcases Metric.continuousAt_iff.mp hcont 1 zero_lt_one with ⟨r₂, hr₂, hball₂⟩
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x₀‖ + 1,
    fun y hy ↦ (hU_on.mono hball₁).contDiffAt
      (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (min_le_left _ _) hy)),
    fun y hy ↦ ?_⟩
  have hdist : dist (fderiv ℝ (fderiv ℝ (fderiv ℝ u)) y)
      (fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x₀) < 1 :=
    hball₂ (Metric.ball_subset_ball (min_le_right _ _) hy)
  rw [dist_eq_norm] at hdist
  have hnorm : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) y‖ ≤
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) y - fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x₀‖ +
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x₀‖ := by
    simpa [sub_add_cancel] using norm_add_le
      (fderiv ℝ (fderiv ℝ (fderiv ℝ u)) y - fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x₀)
      (fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x₀)
  linarith

private lemma isBigO_of_abs_le_sum {f : ℝ → ℝ} {g p : ℝ → ℝ}
    (hf : ∀ᶠ h in 𝓝 (0 : ℝ), |f h| ≤ g h) (hg : g =O[𝓝 0] p) :
    f =O[𝓝 0] p := by
  rcases hg.bound with ⟨c, hc⟩
  refine Asymptotics.IsBigO.of_bound c ?_
  filter_upwards [hf, hc] with h hfh hgh
  have hgnn : 0 ≤ g h := (abs_nonneg (f h)).trans hfh
  rw [Real.norm_eq_abs] at hgh ⊢
  rw [abs_of_nonneg hgnn] at hgh
  exact hfh.trans hgh

private lemma isBigO_segment_contDiff {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {x_a x_p : ℝ → EuclideanSpace ℝ (Fin d)} {r M₃ : ℝ} (hr : 0 < r)
    (hu_ball : ∀ y ∈ Metric.ball x₀ r, ContDiffAt ℝ 3 u y)
    (hM_ball : ∀ y ∈ Metric.ball x₀ r, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) y‖ ≤ M₃)
    (ha_tend : Tendsto x_a (𝓝 0) (𝓝 x₀)) (hp_tend : Tendsto x_p (𝓝 0) (𝓝 x₀)) :
    ∀ᶠ h in 𝓝 (0 : ℝ),
      (∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 3 u (x_a h + t • (x_p h - x_a h))) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (x_a h + t • (x_p h - x_a h))‖ ≤ M₃) := by
  have ha_mem : ∀ᶠ h in 𝓝 (0 : ℝ), x_a h ∈ Metric.ball x₀ r :=
    ha_tend (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
  have hp_mem : ∀ᶠ h in 𝓝 (0 : ℝ), x_p h ∈ Metric.ball x₀ r :=
    hp_tend (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
  filter_upwards [ha_mem, hp_mem] with h hha hhp
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, x_a h + t • (x_p h - x_a h) ∈ Metric.ball x₀ r := fun t ht ↦ by
    have hpt : x_a h + t • (x_p h - x_a h) = (1 - t) • x_a h + t • x_p h := by
      ext i; simp; ring
    rw [hpt]
    exact (convex_ball x₀ r) hha hhp (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  exact ⟨fun t ht ↦ hu_ball _ (hseg t ht), fun t ht ↦ hM_ball _ (hseg t ht)⟩

private lemma inner_isBigO_mul {d : ℕ} {a b : ℝ → EuclideanSpace ℝ (Fin d)}
    {p q : ℝ → ℝ} (ha : a =O[𝓝 0] p) (hb : b =O[𝓝 0] q) :
    (fun h ↦ ⟪a h, b h⟫) =O[𝓝 0] (fun h ↦ p h * q h) := by
  have hnorm : (fun h ↦ ‖a h‖ * ‖b h‖) =O[𝓝 0] (fun h ↦ p h * q h) :=
    (ha.norm_left).mul (hb.norm_left)
  refine isBigO_of_abs_le_sum ?_ hnorm
  filter_upwards with h
  exact abs_real_inner_le_norm (a h) (b h)

private lemma norm_sub_isBigO_pow_three {d : ℕ} {v : ℝ → EuclideanSpace ℝ (Fin d)}
    (hv : v =O[𝓝 0] id) :
    (fun h ↦ ‖v h‖ ^ 3) =O[𝓝 0] (fun h : ℝ ↦ h ^ 3) := by
  have hpow : (fun h ↦ ‖v h‖ ^ 3) =O[𝓝 0] (fun h : ℝ ↦ |h| ^ 3) := by
    rcases hv.exists_pos with ⟨c, _, hc⟩
    refine Asymptotics.IsBigO.of_bound (c ^ 3) ?_
    filter_upwards [hc.bound] with h hh
    have hnn : 0 ≤ ‖v h‖ := norm_nonneg _
    simp only [Real.norm_eq_abs, abs_pow, abs_abs, id] at hh ⊢
    rw [abs_of_nonneg hnn]
    exact (pow_le_pow_left₀ hnn hh 3).trans_eq (mul_pow c |h| 3)
  refine hpow.trans ?_
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards with h
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow, abs_abs]

private lemma tendsto_sub_zero_of_isBigO_id {d : ℕ} {x_p : ℝ → EuclideanSpace ℝ (Fin d)}
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx : (fun h ↦ x_p h - x₀) =O[𝓝 0] id) :
    Tendsto x_p (𝓝 0) (𝓝 x₀) := by
  have hzero : Tendsto (fun h ↦ x_p h - x₀) (𝓝 0) (𝓝 0) := hx.trans_tendsto tendsto_id
  simpa using hzero.add (tendsto_const_nhds (x := x₀))

/-- For general `O(h)` unstructured cell families around a `C^3` point `x₀` with first-order
accurate gradients `g = ∇u + O(h)`, the linearly reconstructed solution jump `solutionJumpAt`
is `O(h^2)` as `h → 0`. -/
theorem solutionJumpAt_linearLSQ_isBigO_sq {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hu : ContDiffAt ℝ 3 u x₀)
    {x_a x_j x_k g_j g_k : ℝ → EuclideanSpace ℝ (Fin d)}
    (ha : (fun h ↦ x_a h - x₀) =O[𝓝 0] id)
    (hj_a : (fun h ↦ x_j h - x_a h) =O[𝓝 0] id)
    (hk_a : (fun h ↦ x_k h - x_a h) =O[𝓝 0] id)
    (hg_j : (fun h ↦ g_j h - gradient u (x_j h)) =O[𝓝 0] id)
    (hg_k : (fun h ↦ g_k h - gradient u (x_k h)) =O[𝓝 0] id) :
    (fun h ↦ solutionJumpAt (x_a h) (x_j h) (x_k h) (u (x_j h)) (u (x_k h))
      (g_j h) (g_k h)) =O[𝓝 0] (fun h : ℝ ↦ h ^ 2) := by
  rcases local_contDiffAt3_thirdFDeriv_bound hu with ⟨r, hr, M₃, hu_ball, hM_ball⟩
  have ha_tend : Tendsto x_a (𝓝 0) (𝓝 x₀) := tendsto_sub_zero_of_isBigO_id ha
  have hj0 : (fun h ↦ x_j h - x₀) =O[𝓝 0] id :=
    (hj_a.add ha).congr_left fun h ↦ by abel
  have hk0 : (fun h ↦ x_k h - x₀) =O[𝓝 0] id :=
    (hk_a.add ha).congr_left fun h ↦ by abel
  have hj_tend : Tendsto x_j (𝓝 0) (𝓝 x₀) := tendsto_sub_zero_of_isBigO_id hj0
  have hk_tend : Tendsto x_k (𝓝 0) (𝓝 x₀) := tendsto_sub_zero_of_isBigO_id hk0
  have hseg_j := isBigO_segment_contDiff hr hu_ball hM_ball ha_tend hj_tend
  have hseg_k := isBigO_segment_contDiff hr hu_ball hM_ball ha_tend hk_tend
  have hbound : ∀ᶠ h in 𝓝 (0 : ℝ),
      |solutionJumpAt (x_a h) (x_j h) (x_k h) (u (x_j h)) (u (x_k h)) (g_j h) (g_k h)| ≤
        |directionalHessian u (x_a h)
          (edgeMidpoint (x_j h) (x_k h) - x_a h) (x_k h - x_j h)| +
        |⟪x_a h - x_k h, g_k h - gradient u (x_k h)⟫| +
        |⟪x_a h - x_j h, g_j h - gradient u (x_j h)⟫| +
        (3 / 2 : ℝ) * M₃ * (‖x_j h - x_a h‖ ^ 3 + ‖x_k h - x_a h‖ ^ 3) := by
    filter_upwards [hseg_j, hseg_k] with h ⟨hjc, hjM⟩ ⟨hkc, hkM⟩
    have hdec := solutionJumpAt_hessian_decomp_bound
      (g_j := g_j h) (g_k := g_k h) hjc hkc hjM hkM
    dsimp only at hdec
    have htri := abs_sub_abs_le_abs_sub
      (solutionJumpAt (x_a h) (x_j h) (x_k h) (u (x_j h)) (u (x_k h)) (g_j h) (g_k h))
      (-directionalHessian u (x_a h) (edgeMidpoint (x_j h) (x_k h) - x_a h)
          (x_k h - x_j h) +
        ⟪x_a h - x_k h, g_k h - gradient u (x_k h)⟫ -
        ⟪x_a h - x_j h, g_j h - gradient u (x_j h)⟫)
    have hsum :
        |-directionalHessian u (x_a h) (edgeMidpoint (x_j h) (x_k h) - x_a h)
            (x_k h - x_j h) +
          ⟪x_a h - x_k h, g_k h - gradient u (x_k h)⟫ -
          ⟪x_a h - x_j h, g_j h - gradient u (x_j h)⟫| ≤
        |directionalHessian u (x_a h) (edgeMidpoint (x_j h) (x_k h) - x_a h) (x_k h - x_j h)| +
          |⟪x_a h - x_k h, g_k h - gradient u (x_k h)⟫| +
          |⟪x_a h - x_j h, g_j h - gradient u (x_j h)⟫| := by
      have h1 := abs_add_le
        (-directionalHessian u (x_a h) (edgeMidpoint (x_j h) (x_k h) - x_a h)
            (x_k h - x_j h) +
          ⟪x_a h - x_k h, g_k h - gradient u (x_k h)⟫)
        (-⟪x_a h - x_j h, g_j h - gradient u (x_j h)⟫)
      have h2 := abs_add_le
        (-directionalHessian u (x_a h) (edgeMidpoint (x_j h) (x_k h) - x_a h) (x_k h - x_j h))
        ⟪x_a h - x_k h, g_k h - gradient u (x_k h)⟫
      rw [abs_neg, ← sub_eq_add_neg] at h1
      rw [abs_neg] at h2
      linarith
    linarith
  have hs2 : ContDiffAt ℝ 0 (fderiv ℝ (fderiv ℝ u)) x₀ :=
    (hu.fderiv_right (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)).fderiv_right
      (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 2)
  rcases Metric.continuousAt_iff.mp hs2.continuousAt 1 zero_lt_one with ⟨rH, hrH, hballH⟩
  let MH : ℝ := ‖fderiv ℝ (fderiv ℝ u) x₀‖ + 1
  have hMH_nn : 0 ≤ MH := by positivity
  have hhess_ev : ∀ᶠ h in 𝓝 (0 : ℝ),
      |directionalHessian u (x_a h) (edgeMidpoint (x_j h) (x_k h) - x_a h) (x_k h - x_j h)| ≤
        MH * (‖edgeMidpoint (x_j h) (x_k h) - x_a h‖ * ‖x_k h - x_j h‖) := by
    filter_upwards [ha_tend (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrH))] with h hh
    have hdist : ‖fderiv ℝ (fderiv ℝ u) (x_a h) - fderiv ℝ (fderiv ℝ u) x₀‖ < 1 := by
      simpa [dist_eq_norm] using hballH hh
    have hnormA : ‖fderiv ℝ (fderiv ℝ u) (x_a h)‖ ≤ MH := by
      have hn : ‖fderiv ℝ (fderiv ℝ u) (x_a h)‖ ≤
          ‖fderiv ℝ (fderiv ℝ u) (x_a h) - fderiv ℝ (fderiv ℝ u) x₀‖ +
            ‖fderiv ℝ (fderiv ℝ u) x₀‖ := by
        simpa [sub_add_cancel] using norm_add_le
          (fderiv ℝ (fderiv ℝ u) (x_a h) - fderiv ℝ (fderiv ℝ u) x₀)
          (fderiv ℝ (fderiv ℝ u) x₀)
      linarith
    rw [directionalHessian_apply, ← Real.norm_eq_abs]
    have h1 := (fderiv ℝ (fderiv ℝ u) (x_a h)
      (edgeMidpoint (x_j h) (x_k h) - x_a h)).le_opNorm (x_k h - x_j h)
    have h2 := (fderiv ℝ (fderiv ℝ u) (x_a h)).le_opNorm
      (edgeMidpoint (x_j h) (x_k h) - x_a h)
    have h3 : ‖fderiv ℝ (fderiv ℝ u) (x_a h)‖ *
        ‖edgeMidpoint (x_j h) (x_k h) - x_a h‖ * ‖x_k h - x_j h‖ ≤
        MH * (‖edgeMidpoint (x_j h) (x_k h) - x_a h‖ * ‖x_k h - x_j h‖) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right hnormA (by positivity)
    linarith [mul_le_mul_of_nonneg_right h2 (norm_nonneg (x_k h - x_j h))]
  have hmid_a : (fun h ↦ edgeMidpoint (x_j h) (x_k h) - x_a h) =O[𝓝 0] id := by
    refine ((hj_a.add hk_a).const_smul_left (1 / 2 : ℝ)).congr_left fun h ↦ ?_
    rw [edgeMidpoint_def]; ext i; simp; ring
  have hkj : (fun h ↦ x_k h - x_j h) =O[𝓝 0] id :=
    (hk_a.sub hj_a).congr_left fun h ↦ by abel
  have hH_O : (fun h ↦
      directionalHessian u (x_a h) (edgeMidpoint (x_j h) (x_k h) - x_a h) (x_k h - x_j h)) =O[𝓝 0]
      (fun h : ℝ ↦ h ^ 2) := by
    have hmul : (fun h ↦ MH * (‖edgeMidpoint (x_j h) (x_k h) - x_a h‖ * ‖x_k h - x_j h‖)) =O[𝓝 0]
        (fun h : ℝ ↦ h ^ 2) :=
      (((hmid_a.norm_left.mul hkj.norm_left).const_mul_left MH).congr_right
        fun h ↦ by dsimp only [id]; ring)
    exact isBigO_of_abs_le_sum hhess_ev hmul
  have hik_O : (fun h ↦ ⟪x_a h - x_k h, g_k h - gradient u (x_k h)⟫) =O[𝓝 0]
      (fun h : ℝ ↦ h ^ 2) :=
    (inner_isBigO_mul hk_a.neg_left hg_k).congr (fun h ↦ by rw [neg_sub])
      (fun h ↦ by dsimp only [id]; ring)
  have hij_O : (fun h ↦ ⟪x_a h - x_j h, g_j h - gradient u (x_j h)⟫) =O[𝓝 0]
      (fun h : ℝ ↦ h ^ 2) :=
    (inner_isBigO_mul hj_a.neg_left hg_j).congr (fun h ↦ by rw [neg_sub])
      (fun h ↦ by dsimp only [id]; ring)
  have hrem_O : (fun h ↦ (3 / 2 : ℝ) * M₃ * (‖x_j h - x_a h‖ ^ 3 + ‖x_k h - x_a h‖ ^ 3)) =O[𝓝 0]
      (fun h : ℝ ↦ h ^ 2) := by
    have h3 : (fun h ↦ (3 / 2 : ℝ) * M₃ * (‖x_j h - x_a h‖ ^ 3 + ‖x_k h - x_a h‖ ^ 3)) =O[𝓝 0]
        (fun h : ℝ ↦ h ^ 3) :=
      ((norm_sub_isBigO_pow_three hj_a).add (norm_sub_isBigO_pow_three hk_a)).const_mul_left _
    have h3_2 : (fun h : ℝ ↦ h ^ 3) =O[𝓝 0] (fun h : ℝ ↦ h ^ 2) := by
      refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with h hh
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
      rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow,
        show |h| ^ 3 = |h| * |h| ^ 2 by ring]
      nlinarith [sq_nonneg |h|]
    exact h3.trans h3_2
  have htot_O : (fun h ↦
      |directionalHessian u (x_a h) (edgeMidpoint (x_j h) (x_k h) - x_a h) (x_k h - x_j h)| +
      |⟪x_a h - x_k h, g_k h - gradient u (x_k h)⟫| +
      |⟪x_a h - x_j h, g_j h - gradient u (x_j h)⟫| +
      (3 / 2 : ℝ) * M₃ * (‖x_j h - x_a h‖ ^ 3 + ‖x_k h - x_a h‖ ^ 3)) =O[𝓝 0]
      (fun h : ℝ ↦ h ^ 2) :=
    (((hH_O.abs_left.add hik_O.abs_left).add hij_O.abs_left).add hrem_O)
  exact isBigO_of_abs_le_sum hbound htot_O

/-- For general `O(h)` unstructured cell families around `x₀` with quadratic least-squares
(second-order accurate) gradients `g = ∇u + O(h^2)`, the edge-midpoint solution jump drops to
`O(h^3)`. -/
theorem edgeMidpointJump_quadraticLSQ_isBigO {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hu : ContDiffAt ℝ 3 u x₀)
    {x_j x_k g_j g_k : ℝ → EuclideanSpace ℝ (Fin d)}
    (hj : (fun h ↦ x_j h - x₀) =O[𝓝 0] id)
    (hk : (fun h ↦ x_k h - x₀) =O[𝓝 0] id)
    (hg_j : (fun h ↦ g_j h - gradient u (x_j h)) =O[𝓝 0] (fun h : ℝ ↦ h ^ 2))
    (hg_k : (fun h ↦ g_k h - gradient u (x_k h)) =O[𝓝 0] (fun h : ℝ ↦ h ^ 2)) :
    (fun h ↦ edgeMidpointJump (x_j h) (x_k h) (u (x_j h)) (u (x_k h)) (g_j h) (g_k h))
      =O[𝓝 0] (fun h : ℝ ↦ h ^ 3) := by
  rcases local_contDiffAt3_thirdFDeriv_bound hu with ⟨r, hr, M₃, hu_ball, hM_ball⟩
  let x_m : ℝ → EuclideanSpace ℝ (Fin d) := fun h ↦ edgeMidpoint (x_j h) (x_k h)
  have hj_tend : Tendsto x_j (𝓝 0) (𝓝 x₀) := tendsto_sub_zero_of_isBigO_id hj
  have hk_tend : Tendsto x_k (𝓝 0) (𝓝 x₀) := tendsto_sub_zero_of_isBigO_id hk
  have hm0 : (fun h ↦ x_m h - x₀) =O[𝓝 0] id := by
    refine ((hj.add hk).const_smul_left (1 / 2 : ℝ)).congr_left fun h ↦ ?_
    dsimp only [x_m]; rw [edgeMidpoint_def]; ext i; simp; ring
  have hm_tend : Tendsto x_m (𝓝 0) (𝓝 x₀) := tendsto_sub_zero_of_isBigO_id hm0
  have hseg_j := isBigO_segment_contDiff hr hu_ball hM_ball hm_tend hj_tend
  have hseg_k := isBigO_segment_contDiff hr hu_ball hM_ball hm_tend hk_tend
  have hbound : ∀ᶠ h in 𝓝 (0 : ℝ),
      |edgeMidpointJump (x_j h) (x_k h) (u (x_j h)) (u (x_k h)) (g_j h) (g_k h)| ≤
        (1 / 2 : ℝ) * |⟪x_k h - x_j h, g_k h - gradient u (x_k h)⟫| +
          (1 / 2 : ℝ) * |⟪x_k h - x_j h, g_j h - gradient u (x_j h)⟫| +
          (3 / 8 : ℝ) * M₃ * ‖x_k h - x_j h‖ ^ 3 := by
    filter_upwards [hseg_j, hseg_k] with h ⟨hjc, hjM⟩ ⟨hkc, hkM⟩
    have hdec := abs_edgeMidpointJump_le (C_j := 0) (C_k := 0)
      (rem_j := g_j h - gradient u (x_j h)) (rem_k := g_k h - gradient u (x_k h))
      (h := 0) hjc hkc hjM hkM
    have hid_j : gradient u (x_j h) + (0 : ℝ) • (0 : EuclideanSpace ℝ (Fin d)) +
        (g_j h - gradient u (x_j h)) = g_j h := by
      rw [zero_smul, add_zero, add_sub_cancel]
    have hid_k : gradient u (x_k h) + (0 : ℝ) • (0 : EuclideanSpace ℝ (Fin d)) +
        (g_k h - gradient u (x_k h)) = g_k h := by
      rw [zero_smul, add_zero, add_sub_cancel]
    rw [hid_j, hid_k] at hdec
    simp only [zero_smul, inner_zero_right, abs_zero, add_zero, mul_zero, zero_add] at hdec
    linarith
  have hkj : (fun h ↦ x_k h - x_j h) =O[𝓝 0] id :=
    (hk.sub hj).congr_left fun h ↦ by abel
  have hik_O : (fun h ↦ (1 / 2 : ℝ) * |⟪x_k h - x_j h, g_k h - gradient u (x_k h)⟫|) =O[𝓝 0]
      (fun h : ℝ ↦ h ^ 3) :=
    (((inner_isBigO_mul hkj hg_k).congr_right fun h ↦ by dsimp [id]; ring).abs_left.const_mul_left
      _)
  have hij_O : (fun h ↦ (1 / 2 : ℝ) * |⟪x_k h - x_j h, g_j h - gradient u (x_j h)⟫|) =O[𝓝 0]
      (fun h : ℝ ↦ h ^ 3) :=
    (((inner_isBigO_mul hkj hg_j).congr_right fun h ↦ by dsimp [id]; ring).abs_left.const_mul_left
      _)
  have hrem_O : (fun h ↦ (3 / 8 : ℝ) * M₃ * ‖x_k h - x_j h‖ ^ 3) =O[𝓝 0]
      (fun h : ℝ ↦ h ^ 3) :=
    (norm_sub_isBigO_pow_three hkj).const_mul_left _
  exact isBigO_of_abs_le_sum hbound ((hik_O.add hij_O).add hrem_O)

/-- Exact leading `h^2` Taylor expansion of `solutionJumpAt` on a self-similar grid family
`x_*(h) = x₀ + h • p_*` around a `C^3` point `x₀` with first-order gradient expansions
`g_j h = ∇u(x_j h) + h • C_j + O(h^2)`, `g_k h = ∇u(x_k h) + h • C_k + O(h^2)`: the error is
`O(h^3)`. -/
theorem solutionJumpAt_taylor_isBigO {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ p_a p_j p_k C_j C_k : EuclideanSpace ℝ (Fin d)}
    (hu : ContDiffAt ℝ 3 u x₀) {rem_j rem_k : ℝ → EuclideanSpace ℝ (Fin d)}
    (hrem_j : rem_j =O[𝓝 0] (fun h : ℝ ↦ h ^ 2))
    (hrem_k : rem_k =O[𝓝 0] (fun h : ℝ ↦ h ^ 2)) :
    (fun h : ℝ ↦
      solutionJumpAt (x₀ + h • p_a) (x₀ + h • p_j) (x₀ + h • p_k)
        (u (x₀ + h • p_j)) (u (x₀ + h • p_k))
        (gradient u (x₀ + h • p_j) + h • C_j + rem_j h)
        (gradient u (x₀ + h • p_k) + h • C_k + rem_k h) -
      (-directionalHessian u x₀ (edgeMidpoint p_j p_k - p_a) (p_k - p_j) +
        ⟪p_a - p_k, C_k⟫ - ⟪p_a - p_j, C_j⟫) * h ^ 2) =O[𝓝 0] (fun h : ℝ ↦ h ^ 3) := by
  rcases local_contDiffAt3_thirdFDeriv_bound hu with ⟨r, hr, M₃, hu_ball, hM_ball⟩
  let x_a : ℝ → EuclideanSpace ℝ (Fin d) := fun h ↦ x₀ + h • p_a
  let x_j : ℝ → EuclideanSpace ℝ (Fin d) := fun h ↦ x₀ + h • p_j
  let x_k : ℝ → EuclideanSpace ℝ (Fin d) := fun h ↦ x₀ + h • p_k
  have ha_tend : Tendsto x_a (𝓝 0) (𝓝 x₀) := by
    have ht : Continuous (fun h : ℝ ↦ x₀ + h • p_a) :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa [x_a] using (ht.continuousAt (x := 0)).tendsto
  have hj_tend : Tendsto x_j (𝓝 0) (𝓝 x₀) := by
    have ht : Continuous (fun h : ℝ ↦ x₀ + h • p_j) :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa [x_j] using (ht.continuousAt (x := 0)).tendsto
  have hk_tend : Tendsto x_k (𝓝 0) (𝓝 x₀) := by
    have ht : Continuous (fun h : ℝ ↦ x₀ + h • p_k) :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa [x_k] using (ht.continuousAt (x := 0)).tendsto
  have hseg_j := isBigO_segment_contDiff hr hu_ball hM_ball ha_tend hj_tend
  have hseg_k := isBigO_segment_contDiff hr hu_ball hM_ball ha_tend hk_tend
  have hdiff_H : (fun h : ℝ ↦
      fderiv ℝ (fderiv ℝ u) (x_a h) - fderiv ℝ (fderiv ℝ u) x₀) =O[𝓝 0] id := by
    have hdH : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ u)) x₀ :=
      ((hu.fderiv_right (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)).fderiv_right
        (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt (by norm_num)
    have hsub := hdH.isBigO_sub.comp_tendsto ha_tend
    have hid : (fun h : ℝ ↦ x_a h - x₀) =O[𝓝 0] id := by
      refine Asymptotics.IsBigO.of_bound ‖p_a‖ ?_
      filter_upwards with h
      dsimp [x_a]
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_comm]
    exact hsub.trans hid
  have hH_err : (fun h : ℝ ↦
      directionalHessian u (x_a h) (edgeMidpoint p_j p_k - p_a) (p_k - p_j) -
        directionalHessian u x₀ (edgeMidpoint p_j p_k - p_a) (p_k - p_j)) =O[𝓝 0] id := by
    let v : EuclideanSpace ℝ (Fin d) := edgeMidpoint p_j p_k - p_a
    let w : EuclideanSpace ℝ (Fin d) := p_k - p_j
    have hbd : ∀ h : ℝ,
        |directionalHessian u (x_a h) v w - directionalHessian u x₀ v w| ≤
          (‖v‖ * ‖w‖) * ‖fderiv ℝ (fderiv ℝ u) (x_a h) - fderiv ℝ (fderiv ℝ u) x₀‖ := fun h ↦ by
      have heq : directionalHessian u (x_a h) v w - directionalHessian u x₀ v w =
          ((fderiv ℝ (fderiv ℝ u) (x_a h) - fderiv ℝ (fderiv ℝ u) x₀) v) w := by
        simp [directionalHessian_apply]
      rw [heq, ← Real.norm_eq_abs]
      have h1 := ((fderiv ℝ (fderiv ℝ u) (x_a h) - fderiv ℝ (fderiv ℝ u) x₀) v).le_opNorm w
      have h2 := (fderiv ℝ (fderiv ℝ u) (x_a h) - fderiv ℝ (fderiv ℝ u) x₀).le_opNorm v
      nlinarith [norm_nonneg w]
    exact isBigO_of_abs_le_sum (Eventually.of_forall hbd) (hdiff_H.norm_left.const_mul_left _)
  have hbound : ∀ᶠ h in 𝓝 (0 : ℝ),
      |solutionJumpAt (x_a h) (x_j h) (x_k h) (u (x_j h)) (u (x_k h))
          (gradient u (x_j h) + h • C_j + rem_j h)
          (gradient u (x_k h) + h • C_k + rem_k h) -
        (-directionalHessian u x₀ (edgeMidpoint p_j p_k - p_a) (p_k - p_j) +
          ⟪p_a - p_k, C_k⟫ - ⟪p_a - p_j, C_j⟫) * h ^ 2| ≤
        h ^ 2 * |directionalHessian u (x_a h) (edgeMidpoint p_j p_k - p_a) (p_k - p_j) -
            directionalHessian u x₀ (edgeMidpoint p_j p_k - p_a) (p_k - p_j)| +
          |h| * (‖p_a - p_k‖ * ‖rem_k h‖) + |h| * (‖p_a - p_j‖ * ‖rem_j h‖) +
          (3 / 2 : ℝ) * M₃ * (‖p_j - p_a‖ ^ 3 + ‖p_k - p_a‖ ^ 3) * |h| ^ 3 := by
    filter_upwards [hseg_j, hseg_k] with h ⟨hjc, hjM⟩ ⟨hkc, hkM⟩
    have hdec := solutionJumpAt_hessian_decomp_bound
      (g_j := gradient u (x_j h) + h • C_j + rem_j h)
      (g_k := gradient u (x_k h) + h • C_k + rem_k h) hjc hkc hjM hkM
    dsimp only at hdec
    have hej : (gradient u (x_j h) + h • C_j + rem_j h) - gradient u (x_j h) =
        h • C_j + rem_j h := by abel
    have hek : (gradient u (x_k h) + h • C_k + rem_k h) - gradient u (x_k h) =
        h • C_k + rem_k h := by abel
    have hmid_h : edgeMidpoint (x_j h) (x_k h) - x_a h =
        h • (edgeMidpoint p_j p_k - p_a) := by
      dsimp only [x_a, x_j, x_k]; rw [edgeMidpoint_def, edgeMidpoint_def]; ext i; simp; ring
    have hkj_h : x_k h - x_j h = h • (p_k - p_j) := by
      dsimp only [x_j, x_k]; ext i; simp; ring
    have hak_h : x_a h - x_k h = h • (p_a - p_k) := by
      dsimp only [x_a, x_k]; ext i; simp; ring
    have haj_h : x_a h - x_j h = h • (p_a - p_j) := by
      dsimp only [x_a, x_j]; ext i; simp; ring
    have hja_n : ‖x_j h - x_a h‖ ^ 3 = ‖p_j - p_a‖ ^ 3 * |h| ^ 3 := by
      rw [show x_j h - x_a h = h • (p_j - p_a) by dsimp only [x_j, x_a]; ext i; simp; ring,
        norm_smul, Real.norm_eq_abs]; ring
    have hka_n : ‖x_k h - x_a h‖ ^ 3 = ‖p_k - p_a‖ ^ 3 * |h| ^ 3 := by
      rw [show x_k h - x_a h = h • (p_k - p_a) by dsimp only [x_k, x_a]; ext i; simp; ring,
        norm_smul, Real.norm_eq_abs]; ring
    rw [hej, hek, hmid_h, hkj_h, hak_h, haj_h, directionalHessian_smul_left,
      directionalHessian_smul_right, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
      hja_n, hka_n] at hdec
    have hid_lead :
        -directionalHessian u (x_a h) (edgeMidpoint p_j p_k - p_a) (p_k - p_j) * h ^ 2 +
          ⟪p_a - p_k, C_k⟫ * h ^ 2 - ⟪p_a - p_j, C_j⟫ * h ^ 2 -
        (-directionalHessian u x₀ (edgeMidpoint p_j p_k - p_a) (p_k - p_j) +
          ⟪p_a - p_k, C_k⟫ - ⟪p_a - p_j, C_j⟫) * h ^ 2 =
        -(h ^ 2 * (directionalHessian u (x_a h) (edgeMidpoint p_j p_k - p_a) (p_k - p_j) -
          directionalHessian u x₀ (edgeMidpoint p_j p_k - p_a) (p_k - p_j))) := by ring
    have hnorm_rk : |h * ⟪p_a - p_k, rem_k h⟫| ≤ |h| * (‖p_a - p_k‖ * ‖rem_k h‖) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg h)
    have hnorm_rj : |h * ⟪p_a - p_j, rem_j h⟫| ≤ |h| * (‖p_a - p_j‖ * ‖rem_j h‖) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg h)
    have hsplit :
        solutionJumpAt (x_a h) (x_j h) (x_k h) (u (x_j h)) (u (x_k h))
            (gradient u (x_j h) + h • C_j + rem_j h)
            (gradient u (x_k h) + h • C_k + rem_k h) -
          (-directionalHessian u x₀ (edgeMidpoint p_j p_k - p_a) (p_k - p_j) +
            ⟪p_a - p_k, C_k⟫ - ⟪p_a - p_j, C_j⟫) * h ^ 2 =
        (solutionJumpAt (x_a h) (x_j h) (x_k h) (u (x_j h)) (u (x_k h))
            (gradient u (x_j h) + h • C_j + rem_j h)
            (gradient u (x_k h) + h • C_k + rem_k h) -
          (-(h * (h * directionalHessian u (x_a h) (edgeMidpoint p_j p_k - p_a) (p_k - p_j))) +
            (h * (h * ⟪p_a - p_k, C_k⟫) + h * ⟪p_a - p_k, rem_k h⟫) -
            (h * (h * ⟪p_a - p_j, C_j⟫) + h * ⟪p_a - p_j, rem_j h⟫))) +
          (-(h ^ 2 * (directionalHessian u (x_a h) (edgeMidpoint p_j p_k - p_a) (p_k - p_j) -
              directionalHessian u x₀ (edgeMidpoint p_j p_k - p_a) (p_k - p_j))) +
            h * ⟪p_a - p_k, rem_k h⟫ - h * ⟪p_a - p_j, rem_j h⟫) := by
      ring
    rw [hsplit]
    have htri := abs_add_le
      (solutionJumpAt (x_a h) (x_j h) (x_k h) (u (x_j h)) (u (x_k h))
          (gradient u (x_j h) + h • C_j + rem_j h)
          (gradient u (x_k h) + h • C_k + rem_k h) -
        (-(h * (h * directionalHessian u (x_a h) (edgeMidpoint p_j p_k - p_a) (p_k - p_j))) +
          (h * (h * ⟪p_a - p_k, C_k⟫) + h * ⟪p_a - p_k, rem_k h⟫) -
          (h * (h * ⟪p_a - p_j, C_j⟫) + h * ⟪p_a - p_j, rem_j h⟫)))
      (-(h ^ 2 * (directionalHessian u (x_a h) (edgeMidpoint p_j p_k - p_a) (p_k - p_j) -
            directionalHessian u x₀ (edgeMidpoint p_j p_k - p_a) (p_k - p_j))) +
          h * ⟪p_a - p_k, rem_k h⟫ - h * ⟪p_a - p_j, rem_j h⟫)
    have htri2 := abs_add_le
      (-(h ^ 2 * (directionalHessian u (x_a h) (edgeMidpoint p_j p_k - p_a) (p_k - p_j) -
          directionalHessian u x₀ (edgeMidpoint p_j p_k - p_a) (p_k - p_j))) +
        h * ⟪p_a - p_k, rem_k h⟫)
      (-(h * ⟪p_a - p_j, rem_j h⟫))
    have htri3 := abs_add_le
      (-(h ^ 2 * (directionalHessian u (x_a h) (edgeMidpoint p_j p_k - p_a) (p_k - p_j) -
          directionalHessian u x₀ (edgeMidpoint p_j p_k - p_a) (p_k - p_j))))
      (h * ⟪p_a - p_k, rem_k h⟫)
    rw [abs_neg, ← sub_eq_add_neg] at htri2
    rw [abs_neg, abs_mul, abs_of_nonneg (sq_nonneg h)] at htri3
    linarith
  have h1_O : (fun h : ℝ ↦ h ^ 2 *
      |directionalHessian u (x_a h) (edgeMidpoint p_j p_k - p_a) (p_k - p_j) -
        directionalHessian u x₀ (edgeMidpoint p_j p_k - p_a) (p_k - p_j)|) =O[𝓝 0]
      (fun h : ℝ ↦ h ^ 3) :=
    (((Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ 2) (𝓝 0)).mul hH_err.abs_left).congr_right
      fun h ↦ by dsimp only [id]; ring)
  have h2_O : (fun h : ℝ ↦ |h| * (‖p_a - p_k‖ * ‖rem_k h‖)) =O[𝓝 0] (fun h : ℝ ↦ h ^ 3) :=
    (((Asymptotics.isBigO_refl id (𝓝 0)).abs_left.mul
      (hrem_k.norm_left.const_mul_left _)).congr_right fun h ↦ by dsimp only [id]; ring)
  have h3_O : (fun h : ℝ ↦ |h| * (‖p_a - p_j‖ * ‖rem_j h‖)) =O[𝓝 0] (fun h : ℝ ↦ h ^ 3) :=
    (((Asymptotics.isBigO_refl id (𝓝 0)).abs_left.mul
      (hrem_j.norm_left.const_mul_left _)).congr_right fun h ↦ by dsimp only [id]; ring)
  have h4_O : (fun h : ℝ ↦
      (3 / 2 : ℝ) * M₃ * (‖p_j - p_a‖ ^ 3 + ‖p_k - p_a‖ ^ 3) * |h| ^ 3) =O[𝓝 0]
      (fun h : ℝ ↦ h ^ 3) := by
    refine Asymptotics.IsBigO.of_bound
        |(3 / 2 : ℝ) * M₃ * (‖p_j - p_a‖ ^ 3 + ‖p_k - p_a‖ ^ 3)| ?_
    filter_upwards with h
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_pow, abs_abs, abs_pow]
  exact isBigO_of_abs_le_sum hbound (((h1_O.add h2_O).add h3_O).add h4_O)

/-- Exact leading `h^2` Taylor expansion of `solutionJumpAt` on a self-similar grid family
`x_*(h) = x₀ + h • p_*` with quadratic least-squares (second-order) gradient errors
`rem_j = O(h^2)` and `rem_k = O(h^2)`: the leading `h^2` coefficient reduces to
`-directionalHessian u x₀ (edgeMidpoint p_j p_k - p_a) (p_k - p_j)`. -/
theorem solutionJumpAt_quadraticLSQ_taylor_isBigO {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ p_a p_j p_k : EuclideanSpace ℝ (Fin d)}
    (hu : ContDiffAt ℝ 3 u x₀) {rem_j rem_k : ℝ → EuclideanSpace ℝ (Fin d)}
    (hrem_j : rem_j =O[𝓝 0] (fun h : ℝ ↦ h ^ 2))
    (hrem_k : rem_k =O[𝓝 0] (fun h : ℝ ↦ h ^ 2)) :
    (fun h : ℝ ↦
      solutionJumpAt (x₀ + h • p_a) (x₀ + h • p_j) (x₀ + h • p_k)
        (u (x₀ + h • p_j)) (u (x₀ + h • p_k))
        (gradient u (x₀ + h • p_j) + rem_j h)
        (gradient u (x₀ + h • p_k) + rem_k h) -
      (-directionalHessian u x₀ (edgeMidpoint p_j p_k - p_a) (p_k - p_j)) * h ^ 2) =O[𝓝 0]
      (fun h : ℝ ↦ h ^ 3) := by
  have hO := solutionJumpAt_taylor_isBigO (C_j := 0) (C_k := 0) (p_a := p_a)
    (p_j := p_j) (p_k := p_k) hu hrem_j hrem_k
  simpa only [smul_zero, add_zero, inner_zero_right, sub_zero] using hO

/-- On rescaled `mixed2DMesh` with quadratic field `u(x) = ‖x‖^2` and exact gradients `∇u(x) = 2x`,
`edgeMidpointJump` vanishes identically for every scale `h`, whereas `faceCentroidJump` equals
`-(13 / 4) * h^2` (`Θ(h^2)` nonvanishing). -/
theorem edgeMidpoint_quadraticLSQ_vs_faceCentroid_witness (h : ℝ) :
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2
    let x_j : EuclideanSpace ℝ (Fin 2) := h • mixed2DMesh.cellCenter 0
    let x_k : EuclideanSpace ℝ (Fin 2) := h • mixed2DMesh.cellCenter 1
    let x_f : EuclideanSpace ℝ (Fin 2) := h • mixed2DMesh.faceCentroid 0
    edgeMidpointJump x_j x_k (u x_j) (u x_k) ((2 : ℝ) • x_j) ((2 : ℝ) • x_k) = 0 ∧
      faceCentroidJump x_f x_j x_k (u x_j) (u x_k) ((2 : ℝ) • x_j) ((2 : ℝ) • x_k) =
        -(13 / 4 : ℝ) * h ^ 2 := by
  intro u x_j x_k x_f
  have hc0 : mixed2DMesh.cellCenter 0 = !₂[(-1 : ℝ), 1] := by rfl
  have hc1 : mixed2DMesh.cellCenter 1 = !₂[(3 / 2 : ℝ), 3] := by rfl
  have hfc : mixed2DMesh.faceCentroid 0 = !₂[(0 : ℝ), 3 / 2] := by
    rw [CellCenteredGrid.faceCentroid_def]
  refine ⟨by simpa [u, x_j, x_k] using edgeMidpointJump_quadratic_normSq_eq_zero 0 1 0 x_j x_k, ?_⟩
  have hn0 : ‖x_j‖ ^ 2 = 2 * h ^ 2 := by
    dsimp only [x_j]; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hsq : ‖mixed2DMesh.cellCenter 0‖ ^ 2 = 2 := by
      rw [hc0, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num
    rw [hsq]; ring
  have hn1 : ‖x_k‖ ^ 2 = (45 / 4 : ℝ) * h ^ 2 := by
    dsimp only [x_k]; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hsq : ‖mixed2DMesh.cellCenter 1‖ ^ 2 = 45 / 4 := by
      rw [hc1, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num
    rw [hsq]; ring
  rw [faceCentroidJump_def, solutionJumpAt_apply]
  dsimp only [u]
  rw [hn0, hn1]
  have h1 : ⟪x_f - x_k, (2 : ℝ) • x_k⟫ =
      (2 * h ^ 2) * ⟪mixed2DMesh.faceCentroid 0 - mixed2DMesh.cellCenter 1,
        mixed2DMesh.cellCenter 1⟫ := by
    dsimp only [x_f, x_k]
    rw [← smul_sub, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right]; ring
  have h2 : ⟪x_f - x_j, (2 : ℝ) • x_j⟫ =
      (2 * h ^ 2) * ⟪mixed2DMesh.faceCentroid 0 - mixed2DMesh.cellCenter 0,
        mixed2DMesh.cellCenter 0⟫ := by
    dsimp only [x_f, x_j]
    rw [← smul_sub, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right]; ring
  have hd1 : ⟪mixed2DMesh.faceCentroid 0 - mixed2DMesh.cellCenter 1,
      mixed2DMesh.cellCenter 1⟫ = -(27 / 4 : ℝ) := by
    rw [hfc, hc1, PiLp.inner_apply, Fin.sum_univ_two]; norm_num
  have hd2 : ⟪mixed2DMesh.faceCentroid 0 - mixed2DMesh.cellCenter 0,
      mixed2DMesh.cellCenter 0⟫ = -(1 / 2 : ℝ) := by
    rw [hfc, hc0, PiLp.inner_apply, Fin.sum_univ_two]; norm_num
  rw [h1, h2, hd1, hd2]
  ring

/-- Non-monotonicity sharpness witness on `mixed2DMesh`: even though the edge midpoint eliminates
the Hessian term, first-order LSQ gradient errors can cancel the Hessian term at the face
centroid, yielding `|Δu_FC| = 0 < |Δu_EM|` (`1 / 4`). -/
theorem mixed2DMesh_fc_smaller_than_em_witness :
    let u : mixed2DMesh.Cell → ℝ := fun j ↦ ‖mixed2DMesh.cellCenter j‖ ^ 2
    let gradExact : mixed2DMesh.Cell → EuclideanSpace ℝ (Fin 2) :=
      fun j ↦ (2 : ℝ) • mixed2DMesh.cellCenter j
    let err0 : EuclideanSpace ℝ (Fin 2) := !₂[(0 : ℝ), 1 / 2]
    let err1 : EuclideanSpace ℝ (Fin 2) := !₂[(19 / 3 : ℝ), -(26 / 3)]
    let g_fc_or_em : mixed2DMesh.Cell → EuclideanSpace ℝ (Fin 2) :=
      fun j ↦ if j = 0 then gradExact 0 + err0 else gradExact 1 + err1
    faceCentroidJump (mixed2DMesh.faceCentroid 0) (mixed2DMesh.cellCenter 0)
        (mixed2DMesh.cellCenter 1) (u 0) (u 1) (g_fc_or_em 0) (g_fc_or_em 1) = 0 ∧
      edgeMidpointJump (mixed2DMesh.cellCenter 0) (mixed2DMesh.cellCenter 1)
        (u 0) (u 1) (g_fc_or_em 0) (g_fc_or_em 1) = 1 / 4 ∧
      |faceCentroidJump (mixed2DMesh.faceCentroid 0) (mixed2DMesh.cellCenter 0)
        (mixed2DMesh.cellCenter 1) (u 0) (u 1) (g_fc_or_em 0) (g_fc_or_em 1)| <
      |edgeMidpointJump (mixed2DMesh.cellCenter 0) (mixed2DMesh.cellCenter 1)
        (u 0) (u 1) (g_fc_or_em 0) (g_fc_or_em 1)| := by
  intro u gradExact err0 err1 g_fc_or_em
  have hc0 : mixed2DMesh.cellCenter 0 = !₂[(-1 : ℝ), 1] := by rfl
  have hc1 : mixed2DMesh.cellCenter 1 = !₂[(3 / 2 : ℝ), 3] := by rfl
  have hfc : mixed2DMesh.faceCentroid 0 = !₂[(0 : ℝ), 3 / 2] := by
    rw [CellCenteredGrid.faceCentroid_def]
  have hquad := mixed2DMesh_quadratic_jump_comparison
  have hfc_exact : faceCentroidJump (mixed2DMesh.faceCentroid 0) (mixed2DMesh.cellCenter 0)
      (mixed2DMesh.cellCenter 1) (u 0) (u 1) (gradExact 0) (gradExact 1) = -(13 / 4 : ℝ) :=
    hquad.2.1
  have hem_exact : edgeMidpointJump (mixed2DMesh.cellCenter 0) (mixed2DMesh.cellCenter 1)
      (u 0) (u 1) (gradExact 0) (gradExact 1) = 0 := hquad.1
  have hg0 : g_fc_or_em 0 = gradExact 0 + err0 :=
    ite_eq_left_iff.mpr fun h ↦ (h rfl).elim
  have hg1 : g_fc_or_em 1 = gradExact 1 + err1 :=
    ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)
  have hfc_pert : faceCentroidJump (mixed2DMesh.faceCentroid 0) (mixed2DMesh.cellCenter 0)
      (mixed2DMesh.cellCenter 1) (u 0) (u 1) (g_fc_or_em 0) (g_fc_or_em 1) =
      faceCentroidJump (mixed2DMesh.faceCentroid 0) (mixed2DMesh.cellCenter 0)
        (mixed2DMesh.cellCenter 1) (u 0) (u 1) (gradExact 0) (gradExact 1) +
        ⟪mixed2DMesh.faceCentroid 0 - mixed2DMesh.cellCenter 1, err1⟫ -
        ⟪mixed2DMesh.faceCentroid 0 - mixed2DMesh.cellCenter 0, err0⟫ := by
    rw [hg0, hg1]
    simp only [faceCentroidJump_def, solutionJumpAt_apply, inner_add_right]
    ring
  have hem_pert : edgeMidpointJump (mixed2DMesh.cellCenter 0) (mixed2DMesh.cellCenter 1)
      (u 0) (u 1) (g_fc_or_em 0) (g_fc_or_em 1) =
      edgeMidpointJump (mixed2DMesh.cellCenter 0) (mixed2DMesh.cellCenter 1)
        (u 0) (u 1) (gradExact 0) (gradExact 1) +
        ⟪edgeMidpoint (mixed2DMesh.cellCenter 0) (mixed2DMesh.cellCenter 1) -
          mixed2DMesh.cellCenter 1, err1⟫ -
        ⟪edgeMidpoint (mixed2DMesh.cellCenter 0) (mixed2DMesh.cellCenter 1) -
          mixed2DMesh.cellCenter 0, err0⟫ := by
    rw [hg0, hg1]
    simp only [edgeMidpointJump_def, solutionJumpAt_apply, inner_add_right]
    ring
  have hdot1 : ⟪mixed2DMesh.faceCentroid 0 - mixed2DMesh.cellCenter 1, err1⟫ = 7 / 2 := by
    rw [hfc, hc1, PiLp.inner_apply, Fin.sum_univ_two]; norm_num [err1]
  have hdot0 : ⟪mixed2DMesh.faceCentroid 0 - mixed2DMesh.cellCenter 0, err0⟫ = 1 / 4 := by
    rw [hfc, hc0, PiLp.inner_apply, Fin.sum_univ_two]; norm_num [err0]
  have hed1 : ⟪edgeMidpoint (mixed2DMesh.cellCenter 0) (mixed2DMesh.cellCenter 1) -
      mixed2DMesh.cellCenter 1, err1⟫ = 3 / 4 := by
    rw [edgeMidpoint_def, hc0, hc1, PiLp.inner_apply, Fin.sum_univ_two]; norm_num [err1]
  have hed0 : ⟪edgeMidpoint (mixed2DMesh.cellCenter 0) (mixed2DMesh.cellCenter 1) -
      mixed2DMesh.cellCenter 0, err0⟫ = 1 / 2 := by
    rw [edgeMidpoint_def, hc0, hc1, PiLp.inner_apply, Fin.sum_univ_two]; norm_num [err0]
  have hfc_val : faceCentroidJump (mixed2DMesh.faceCentroid 0) (mixed2DMesh.cellCenter 0)
      (mixed2DMesh.cellCenter 1) (u 0) (u 1) (g_fc_or_em 0) (g_fc_or_em 1) = 0 := by
    rw [hfc_pert, hfc_exact, hdot1, hdot0]; norm_num
  have hem_val : edgeMidpointJump (mixed2DMesh.cellCenter 0) (mixed2DMesh.cellCenter 1)
      (u 0) (u 1) (g_fc_or_em 0) (g_fc_or_em 1) = 1 / 4 := by
    rw [hem_pert, hem_exact, hed1, hed0]; norm_num
  refine ⟨hfc_val, hem_val, ?_⟩
  rw [hfc_val, hem_val]
  norm_num

end Papers.arxiv_2608_17664
