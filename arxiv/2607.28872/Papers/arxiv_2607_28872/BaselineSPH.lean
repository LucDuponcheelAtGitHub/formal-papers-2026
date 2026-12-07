module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shujiro Fujioka, Kumpei Tsuji, Naoto
   Mitsume, Mitsuteru Asai, "A generalized vertical coordinate transformation based on SPH(2)
   for efficient free surface flow simulations", arXiv:2607.28872,
   https://arxiv.org/abs/2607.28872, DOI: https://doi.org/10.1016/j.jcp.2025.114407. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_28872.CubicSplineKernel
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.NormPow

/-!
# Target-Particle Kernel Gradients and Baseline 0th-Order SPH Operators

This module formalizes the exact target-particle Fréchet gradients of the two- and
three-dimensional cubic B-spline smoothing kernels, their antisymmetry, compact support, and
strict radial alignment, together with the baseline zeroth-order Smoothed Particle Hydrodynamics
(SPH) discrete interpolation, gradient, divergence, Morris-type Laplacian, and Español–Revenga
second-derivative operators, proved under standard Lean axioms.

## Main declarations

- **Target-particle kernel gradients**:
  - `Papers.arxiv_2607_28872.cubicSplineGrad2D`,
    `Papers.arxiv_2607_28872.cubicSplineGrad3D`,
    `Papers.arxiv_2607_28872.cubicSplineGrad2D_eq_of_ne`,
    `Papers.arxiv_2607_28872.cubicSplineGrad3D_eq_of_ne`,
    `Papers.arxiv_2607_28872.cubicSplineGrad2D_swap`,
    `Papers.arxiv_2607_28872.cubicSplineGrad3D_swap`,
    `Papers.arxiv_2607_28872.inner_cubicSplineGrad2D_pos`,
    `Papers.arxiv_2607_28872.inner_cubicSplineGrad3D_pos`: exact Fréchet gradients with respect
    to the target particle $\bm{r}_i$, antisymmetry, compact support, and strict radial alignment
    on $0 < \|\bm{r}_j - \bm{r}_i\| < 2 l$.
- **Baseline 0th-order SPH discrete operators**:
  - `Papers.arxiv_2607_28872.sphSupportSet`,
    `Papers.arxiv_2607_28872.sphNeighborSet`,
    `Papers.arxiv_2607_28872.sphInterp0`,
    `Papers.arxiv_2607_28872.sphGrad0`,
    `Papers.arxiv_2607_28872.sphDiv0`,
    `Papers.arxiv_2607_28872.sphLaplacian0`.
  - `Papers.arxiv_2607_28872.exists_stencil_sphGrad0_linear_ne`: explicit non-uniform particle
    stencil on which the uncorrected gradient `sphGrad0` fails to reproduce the exact gradient of
    a linear scalar field.
  - `Papers.arxiv_2607_28872.espanolRevengaHessian`,
    `Papers.arxiv_2607_28872.espanolRevengaHessian2D`,
    `Papers.arxiv_2607_28872.espanolRevengaHessian3D`,
    `Papers.arxiv_2607_28872.espanolRevengaHessian_symm`,
    `Papers.arxiv_2607_28872.trace_espanolRevengaHessian2D_eq_sphLaplacian0`,
    `Papers.arxiv_2607_28872.trace_espanolRevengaHessian3D_eq_sphLaplacian0`: Español–Revenga
    zeroth-order second-derivative operator, index symmetry, and exact trace recovery of
    `sphLaplacian0` in two and three dimensions.

## Source correspondence

- `main.tex`, Section 3.1.1 (lines 439–460):
  - Effective-radius particle neighbor set (Eq. (16), lines 439–443).
  - Baseline 0th-order SPH interpolation, gradient, divergence, and Laplacian approximations
    (lines 445–451).
  - Español–Revenga 0th-order second-derivative model in 2D and 3D (Eq. (21),
    lines 452–460).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_28872

open MeasureTheory Set
open scoped Real

/-! ### Exact target-particle kernel gradient in 2D and 3D -/

private lemma hasFDerivAt_norm_of_ne_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {z : E} (hz : z ≠ 0) :
    HasFDerivAt (fun y : E ↦ ‖y‖) (‖z‖⁻¹ • innerSL ℝ z) z := by
  have hsq : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  have h := (hasStrictFDerivAt_norm_sq z).hasFDerivAt.sqrt hsq
  have hfun : (fun y : E ↦ √(‖y‖ ^ 2)) = fun y : E ↦ ‖y‖ :=
    funext fun y ↦ Real.sqrt_sq (norm_nonneg y)
  rw [hfun, Real.sqrt_sq (norm_nonneg z)] at h
  refine h.congr_fderiv ?_
  ext v
  simp only [smul_apply, smul_eq_mul]
  have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  field_simp
  ring

private lemma hasGradientAt_radial_cubicSplineShape {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [DecidableEq E]
    {l : ℝ} (hl : 0 < l) (c : ℝ) (r_i r_j : E) :
    HasGradientAt (fun x : E ↦ c * cubicSplineShape (‖r_j - x‖ / l))
      (if r_i = r_j then 0
       else -(c * cubicSplineShapeDeriv (‖r_j - r_i‖ / l) / (l * ‖r_j - r_i‖)) • (r_j - r_i))
      r_i := by
  rw [hasGradientAt_iff_hasFDerivAt]
  by_cases hne : r_i = r_j
  · subst hne
    simp only [↓reduceIte, map_zero]
    have heq : (fun x : E ↦ c * cubicSplineShape (‖r_i - x‖ / l)) =ᶠ[nhds r_i]
        fun x : E ↦ c * (1 - (3 / (2 * l ^ 2)) * ‖r_i - x‖ ^ 2 +
          (3 / (4 * l ^ 3)) * ‖r_i - x‖ ^ (3 : ℝ)) := by
      have hmem : Metric.ball r_i l ∈ nhds r_i := Metric.ball_mem_nhds r_i hl
      filter_upwards [hmem] with x hx
      rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hx
      have hq : ‖r_i - x‖ / l ∈ Icc 0 1 :=
        ⟨div_nonneg (norm_nonneg _) hl.le, ((div_lt_one hl).mpr hx).le⟩
      rw [cubicSplineShape_of_mem_Icc_zero_one hq, Real.rpow_ofNat]
      ring
    refine HasFDerivAt.congr_of_eventuallyEq ?_ heq
    have hsub : HasFDerivAt (fun x : E ↦ r_i - x) (-ContinuousLinearMap.id ℝ E) r_i :=
      ((hasFDerivAt_const (𝕜 := ℝ) r_i r_i).sub (hasFDerivAt_id r_i)).congr_fderiv
        (zero_sub _)
    have hsq : HasFDerivAt (fun x : E ↦ ‖r_i - x‖ ^ 2) (0 : E →L[ℝ] ℝ) r_i := by
      simpa using hsub.norm_sq
    have hcube : HasFDerivAt (fun x : E ↦ ‖r_i - x‖ ^ (3 : ℝ)) (0 : E →L[ℝ] ℝ) r_i := by
      simpa [Function.comp_def] using
        (hasFDerivAt_norm_rpow (r_i - r_i) (by norm_num : (1 : ℝ) < 3)).comp r_i hsub
    have hcomb := ((hasFDerivAt_const (1 : ℝ) r_i).sub (hsq.const_mul (3 / (2 * l ^ 2)))).add
      (hcube.const_mul (3 / (4 * l ^ 3))) |>.const_mul c
    simpa using hcomb
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
    have hsub_ne : r_j - r_i ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    have hsub : HasFDerivAt (fun x : E ↦ r_j - x) (-ContinuousLinearMap.id ℝ E) r_i :=
      ((hasFDerivAt_const (𝕜 := ℝ) r_j r_i).sub (hasFDerivAt_id r_i)).congr_fderiv
        (zero_sub _)
    have hnorm : HasFDerivAt (fun x : E ↦ ‖r_j - x‖)
        (-(‖r_j - r_i‖⁻¹ • innerSL ℝ (r_j - r_i))) r_i := by
      refine ((hasFDerivAt_norm_of_ne_zero hsub_ne).comp r_i hsub).congr_fderiv ?_
      ext v
      simp
    have h1d_div : HasDerivAt (fun t : ℝ ↦ t / l) l⁻¹ ‖r_j - r_i‖ := by
      simpa using (hasDerivAt_id' ‖r_j - r_i‖).div_const l
    have hdiv : HasFDerivAt (fun x : E ↦ ‖r_j - x‖ / l)
        (-(l * ‖r_j - r_i‖)⁻¹ • innerSL ℝ (r_j - r_i)) r_i := by
      refine (h1d_div.comp_hasFDerivAt r_i hnorm).congr_fderiv ?_
      ext v
      simp only [smul_apply, neg_apply, smul_eq_mul]
      ring
    have heq : (fun x : E ↦ c * cubicSplineShape (‖r_j - x‖ / l)) =
        fun x : E ↦ c * cubicSplineShape |‖r_j - x‖ / l| := by
      ext x
      rw [abs_of_nonneg (div_nonneg (norm_nonneg _) hl.le)]
    rw [heq]
    have hq_pos : 0 < ‖r_j - r_i‖ / l := div_pos (norm_pos_iff.mpr hsub_ne) hl
    have h1d := (hasDerivAt_cubicSplineShape_abs (‖r_j - r_i‖ / l)).const_mul c
    rw [Real.sign_of_pos hq_pos, one_mul, abs_of_pos hq_pos] at h1d
    have hchain := h1d.comp_hasFDerivAt r_i hdiv
    refine hchain.congr_fderiv ?_
    ext v
    simp only [smul_apply, innerSL_apply_apply, InnerProductSpace.toDual_apply_apply,
      real_inner_smul_left, smul_eq_mul]
    ring

private lemma gradient_radial_self {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (l c : ℝ) (r_i : E) :
    gradient (fun x : E ↦ c * cubicSplineShape (‖r_i - x‖ / l)) r_i = 0 := by
  classical
  by_cases htriv : Subsingleton E
  · exact Subsingleton.elim _ _
  · have : Nontrivial E := not_subsingleton_iff_nontrivial.mp htriv
    rcases lt_trichotomy l 0 with hl | rfl | hl
    · by_cases hc : c = 0
      · simp [hc]
      · refine gradient_eq_zero_of_not_differentiableAt fun hdiff ↦ ?_
        have hcont := hdiff.continuousAt.tendsto
        simp only [sub_self, norm_zero, zero_div, cubicSplineShape_zero, mul_one] at hcont
        obtain ⟨v, hv⟩ := exists_ne (0 : E)
        have hinv : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp
            (Filter.tendsto_atTop_add_const_right Filter.atTop 1 tendsto_natCast_atTop_atTop)
        have hseq : Filter.Tendsto (fun n : ℕ ↦ r_i + ((n : ℝ) + 1)⁻¹ • v)
            Filter.atTop (nhds r_i) := by
          simpa using tendsto_const_nhds.add (hinv.smul_const v)
        have hval : Filter.Tendsto
            (fun n : ℕ ↦ c * cubicSplineShape (‖r_i - (r_i + ((n : ℝ) + 1)⁻¹ • v)‖ / l))
            Filter.atTop (nhds c) :=
          hcont.comp hseq
        have hzero_seq :
            (fun n : ℕ ↦ c * cubicSplineShape (‖r_i - (r_i + ((n : ℝ) + 1)⁻¹ • v)‖ / l)) =
              fun _ : ℕ ↦ (0 : ℝ) := by
          ext n
          have hpos_norm : 0 < ‖r_i - (r_i + ((n : ℝ) + 1)⁻¹ • v)‖ := by
            rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
              abs_of_pos (by positivity)]
            exact mul_pos (by positivity) (norm_pos_iff.mpr hv)
          rw [cubicSplineShape_of_neg (div_neg_of_pos_of_neg hpos_norm hl), mul_zero]
        rw [hzero_seq] at hval
        exact hc (tendsto_nhds_unique hval tendsto_const_nhds)
    · have hfun : (fun x : E ↦ c * cubicSplineShape (‖r_i - x‖ / 0)) = fun _ : E ↦ c := by
        ext x; simp
      rw [hfun, gradient_fun_const]
    · simpa using (hasGradientAt_radial_cubicSplineShape hl c r_i r_i).gradient

private lemma gradient_radial_swap {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (l c : ℝ) (r_i r_j : E) :
    gradient (fun x : E ↦ c * cubicSplineShape (‖r_i - x‖ / l)) r_j =
      -gradient (fun x : E ↦ c * cubicSplineShape (‖r_j - x‖ / l)) r_i := by
  classical
  by_cases heq : r_i = r_j
  · subst heq
    rw [gradient_radial_self, neg_zero]
  · rcases lt_trichotomy l 0 with hl | rfl | hl
    · have hzero : ∀ a b : E, a ≠ b →
          gradient (fun x : E ↦ c * cubicSplineShape (‖b - x‖ / l)) a = 0 := by
        intro a b hab
        have hev : (fun x : E ↦ c * cubicSplineShape (‖b - x‖ / l)) =ᶠ[nhds a] fun _ ↦ 0 := by
          filter_upwards [isOpen_ne.mem_nhds hab] with x hx
          have hpos : 0 < ‖b - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hx))
          rw [cubicSplineShape_of_neg (div_neg_of_pos_of_neg hpos hl), mul_zero]
        rw [hev.gradient_eq, gradient_fun_const]
      rw [hzero r_j r_i (Ne.symm heq), hzero r_i r_j heq, neg_zero]
    · simp only [div_zero, cubicSplineShape_zero, mul_one, gradient_fun_const, neg_zero]
    · rw [(hasGradientAt_radial_cubicSplineShape hl c r_j r_i).gradient,
        (hasGradientAt_radial_cubicSplineShape hl c r_i r_j).gradient,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (Ne.symm heq)),
        ite_eq_right_iff.mpr (fun h ↦ absurd h heq),
        norm_sub_rev r_i r_j, ← smul_neg, neg_sub]

/-- Target-particle gradient $\nabla_{\bm{r}_i} w(\|\bm{r}_j - \bm{r}_i\|, l)$ of the
two-dimensional cubic B-spline kernel on $\mathbb{R}^2$. -/
@[expose] def cubicSplineGrad2D (l : ℝ) (r_i r_j : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  gradient (fun x ↦ cubicSplineKernel2D l ‖r_j - x‖) r_i

theorem cubicSplineGrad2D_def (l : ℝ) (r_i r_j : EuclideanSpace ℝ (Fin 2)) :
    cubicSplineGrad2D l r_i r_j = gradient (fun x ↦ cubicSplineKernel2D l ‖r_j - x‖) r_i :=
  rfl

/-- Exact `HasGradientAt` witness for the two-dimensional cubic B-spline kernel at every target
position $\bm{r}_i \in \mathbb{R}^2$ (including $\bm{r}_i = \bm{r}_j$) when $l > 0$. -/
theorem hasGradientAt_cubicSplineKernel2D {l : ℝ} (hl : 0 < l)
    (r_i r_j : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun x ↦ cubicSplineKernel2D l ‖r_j - x‖)
      (if r_i = r_j then 0
       else -(cubicSplineNorm2D l * cubicSplineShapeDeriv (‖r_j - r_i‖ / l) /
         (l * ‖r_j - r_i‖)) • (r_j - r_i))
      r_i :=
  hasGradientAt_radial_cubicSplineShape hl (cubicSplineNorm2D l) r_i r_j

/-- Closed-form radial formula for `cubicSplineGrad2D` when $l > 0$ and $\bm{r}_i \ne \bm{r}_j$. -/
theorem cubicSplineGrad2D_eq_of_ne {l : ℝ} (hl : 0 < l)
    {r_i r_j : EuclideanSpace ℝ (Fin 2)} (hne : r_i ≠ r_j) :
    cubicSplineGrad2D l r_i r_j =
      -(cubicSplineNorm2D l * cubicSplineShapeDeriv (‖r_j - r_i‖ / l) /
        (l * ‖r_j - r_i‖)) • (r_j - r_i) := by
  rw [cubicSplineGrad2D_def, (hasGradientAt_cubicSplineKernel2D hl r_i r_j).gradient,
    ite_eq_right_iff.mpr fun h ↦ absurd h hne]

/-- At coinciding particle positions $\bm{r}_i = \bm{r}_j$, `cubicSplineGrad2D` vanishes. -/
@[simp]
theorem cubicSplineGrad2D_self (l : ℝ) (r_i : EuclideanSpace ℝ (Fin 2)) :
    cubicSplineGrad2D l r_i r_i = 0 :=
  gradient_radial_self l (cubicSplineNorm2D l) r_i

/-- Antisymmetry $\nabla_{\bm{r}_j} w_{ji} = -\nabla_{\bm{r}_i} w_{ij}$ of `cubicSplineGrad2D`. -/
theorem cubicSplineGrad2D_swap (l : ℝ) (r_i r_j : EuclideanSpace ℝ (Fin 2)) :
    cubicSplineGrad2D l r_j r_i = -cubicSplineGrad2D l r_i r_j :=
  gradient_radial_swap l (cubicSplineNorm2D l) r_i r_j

/-- Compact support of `cubicSplineGrad2D`: for $l > 0$ and $\|\bm{r}_j - \bm{r}_i\| \ge 2 l$,
the kernel gradient vanishes. -/
theorem cubicSplineGrad2D_eq_zero_of_two_mul_le {l : ℝ} (hl : 0 < l)
    {r_i r_j : EuclideanSpace ℝ (Fin 2)} (hr : 2 * l ≤ ‖r_j - r_i‖) :
    cubicSplineGrad2D l r_i r_j = 0 := by
  have hpos : 0 < ‖r_j - r_i‖ := lt_of_lt_of_le (by positivity) hr
  have hne : r_i ≠ r_j := fun h ↦ by simp [h] at hpos
  rw [cubicSplineGrad2D_eq_of_ne hl hne,
    cubicSplineShapeDeriv_eq_zero_of_two_le ((le_div_iff₀ hl).mpr hr)]
  simp

/-- Closed-form inner product $\langle \bm{r}_j - \bm{r}_i, \nabla w_{ij} \rangle$ in 2D for
$l > 0$. -/
theorem inner_cubicSplineGrad2D_eq {l : ℝ} (hl : 0 < l)
    (r_i r_j : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (r_j - r_i) (cubicSplineGrad2D l r_i r_j) =
      -(cubicSplineNorm2D l * cubicSplineShapeDeriv (‖r_j - r_i‖ / l) * ‖r_j - r_i‖ / l) := by
  by_cases hne : r_i = r_j
  · subst hne; simp
  · have hnz : ‖r_j - r_i‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
    have hlne : l ≠ 0 := hl.ne'
    rw [cubicSplineGrad2D_eq_of_ne hl hne, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp

/-- Strict radial alignment $\langle \bm{r}_j - \bm{r}_i, \nabla w_{ij} \rangle > 0$ in 2D on the
open kernel support $0 < \|\bm{r}_j - \bm{r}_i\| < 2 l$. -/
theorem inner_cubicSplineGrad2D_pos {l : ℝ} {r_i r_j : EuclideanSpace ℝ (Fin 2)}
    (hr0 : 0 < ‖r_j - r_i‖) (hr2 : ‖r_j - r_i‖ < 2 * l) :
    0 < inner ℝ (r_j - r_i) (cubicSplineGrad2D l r_i r_j) := by
  have hl : 0 < l := by linarith
  rw [inner_cubicSplineGrad2D_eq hl, neg_pos]
  have hq : ‖r_j - r_i‖ / l ∈ Ioo 0 2 := ⟨div_pos hr0 hl, (div_lt_iff₀ hl).mpr hr2⟩
  have hneg := cubicSplineShapeDeriv_neg_of_mem_Ioo hq
  have hn := cubicSplineNorm2D_pos hl
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hn hneg) hr0) hl

/-- Target-particle gradient $\nabla_{\bm{r}_i} w(\|\bm{r}_j - \bm{r}_i\|, l)$ of the
three-dimensional cubic B-spline kernel on $\mathbb{R}^3$. -/
@[expose] def cubicSplineGrad3D (l : ℝ) (r_i r_j : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  gradient (fun x ↦ cubicSplineKernel3D l ‖r_j - x‖) r_i

theorem cubicSplineGrad3D_def (l : ℝ) (r_i r_j : EuclideanSpace ℝ (Fin 3)) :
    cubicSplineGrad3D l r_i r_j = gradient (fun x ↦ cubicSplineKernel3D l ‖r_j - x‖) r_i :=
  rfl

/-- Exact `HasGradientAt` witness for the three-dimensional cubic B-spline kernel at every target
position $\bm{r}_i \in \mathbb{R}^3$ (including $\bm{r}_i = \bm{r}_j$) when $l > 0$. -/
theorem hasGradientAt_cubicSplineKernel3D {l : ℝ} (hl : 0 < l)
    (r_i r_j : EuclideanSpace ℝ (Fin 3)) :
    HasGradientAt (fun x ↦ cubicSplineKernel3D l ‖r_j - x‖)
      (if r_i = r_j then 0
       else -(cubicSplineNorm3D l * cubicSplineShapeDeriv (‖r_j - r_i‖ / l) /
         (l * ‖r_j - r_i‖)) • (r_j - r_i))
      r_i :=
  hasGradientAt_radial_cubicSplineShape hl (cubicSplineNorm3D l) r_i r_j

/-- Closed-form radial formula for `cubicSplineGrad3D` when $l > 0$ and $\bm{r}_i \ne \bm{r}_j$. -/
theorem cubicSplineGrad3D_eq_of_ne {l : ℝ} (hl : 0 < l)
    {r_i r_j : EuclideanSpace ℝ (Fin 3)} (hne : r_i ≠ r_j) :
    cubicSplineGrad3D l r_i r_j =
      -(cubicSplineNorm3D l * cubicSplineShapeDeriv (‖r_j - r_i‖ / l) /
        (l * ‖r_j - r_i‖)) • (r_j - r_i) := by
  rw [cubicSplineGrad3D_def, (hasGradientAt_cubicSplineKernel3D hl r_i r_j).gradient,
    ite_eq_right_iff.mpr fun h ↦ absurd h hne]

/-- At coinciding particle positions $\bm{r}_i = \bm{r}_j$, `cubicSplineGrad3D` vanishes. -/
@[simp]
theorem cubicSplineGrad3D_self (l : ℝ) (r_i : EuclideanSpace ℝ (Fin 3)) :
    cubicSplineGrad3D l r_i r_i = 0 :=
  gradient_radial_self l (cubicSplineNorm3D l) r_i

/-- Antisymmetry $\nabla_{\bm{r}_j} w_{ji} = -\nabla_{\bm{r}_i} w_{ij}$ of `cubicSplineGrad3D`. -/
theorem cubicSplineGrad3D_swap (l : ℝ) (r_i r_j : EuclideanSpace ℝ (Fin 3)) :
    cubicSplineGrad3D l r_j r_i = -cubicSplineGrad3D l r_i r_j :=
  gradient_radial_swap l (cubicSplineNorm3D l) r_i r_j

/-- Compact support of `cubicSplineGrad3D`: for $l > 0$ and $\|\bm{r}_j - \bm{r}_i\| \ge 2 l$,
the kernel gradient vanishes. -/
theorem cubicSplineGrad3D_eq_zero_of_two_mul_le {l : ℝ} (hl : 0 < l)
    {r_i r_j : EuclideanSpace ℝ (Fin 3)} (hr : 2 * l ≤ ‖r_j - r_i‖) :
    cubicSplineGrad3D l r_i r_j = 0 := by
  have hpos : 0 < ‖r_j - r_i‖ := lt_of_lt_of_le (by positivity) hr
  have hne : r_i ≠ r_j := fun h ↦ by simp [h] at hpos
  rw [cubicSplineGrad3D_eq_of_ne hl hne,
    cubicSplineShapeDeriv_eq_zero_of_two_le ((le_div_iff₀ hl).mpr hr)]
  simp

/-- Closed-form inner product $\langle \bm{r}_j - \bm{r}_i, \nabla w_{ij} \rangle$ in 3D for
$l > 0$. -/
theorem inner_cubicSplineGrad3D_eq {l : ℝ} (hl : 0 < l)
    (r_i r_j : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (r_j - r_i) (cubicSplineGrad3D l r_i r_j) =
      -(cubicSplineNorm3D l * cubicSplineShapeDeriv (‖r_j - r_i‖ / l) * ‖r_j - r_i‖ / l) := by
  by_cases hne : r_i = r_j
  · subst hne; simp
  · have hnz : ‖r_j - r_i‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
    have hlne : l ≠ 0 := hl.ne'
    rw [cubicSplineGrad3D_eq_of_ne hl hne, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp

/-- Strict radial alignment $\langle \bm{r}_j - \bm{r}_i, \nabla w_{ij} \rangle > 0$ in 3D on the
open kernel support $0 < \|\bm{r}_j - \bm{r}_i\| < 2 l$. -/
theorem inner_cubicSplineGrad3D_pos {l : ℝ} {r_i r_j : EuclideanSpace ℝ (Fin 3)}
    (hr0 : 0 < ‖r_j - r_i‖) (hr2 : ‖r_j - r_i‖ < 2 * l) :
    0 < inner ℝ (r_j - r_i) (cubicSplineGrad3D l r_i r_j) := by
  have hl : 0 < l := by linarith
  rw [inner_cubicSplineGrad3D_eq hl, neg_pos]
  have hq : ‖r_j - r_i‖ / l ∈ Ioo 0 2 := ⟨div_pos hr0 hl, (div_lt_iff₀ hl).mpr hr2⟩
  have hneg := cubicSplineShapeDeriv_neg_of_mem_Ioo hq
  have hn := cubicSplineNorm3D_pos hl
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hn hneg) hr0) hl

/-! ### Baseline 0th-order SPH discrete operators -/

/-- Support particle set $\{j \in S \mid \|\bm{r}_j - \bm{r}_i\| < r_e\}$ of particle $i$
(including $i$ itself when $i \in S$ and $r_e > 0$), used for zeroth-order SPH kernel
interpolation. -/
@[expose] def sphSupportSet {ι : Type*} {d : ℕ} (S : Finset ι)
    (pos : ι → EuclideanSpace ℝ (Fin d)) (r_e : ℝ) (i : ι) : Finset ι :=
  S.filter (fun j ↦ ‖pos j - pos i‖ < r_e)

theorem sphSupportSet_def {ι : Type*} {d : ℕ} (S : Finset ι)
    (pos : ι → EuclideanSpace ℝ (Fin d)) (r_e : ℝ) (i : ι) :
    sphSupportSet S pos r_e i = S.filter (fun j ↦ ‖pos j - pos i‖ < r_e) :=
  rfl

@[simp]
theorem mem_sphSupportSet {ι : Type*} {d : ℕ} {S : Finset ι}
    {pos : ι → EuclideanSpace ℝ (Fin d)} {r_e : ℝ} {i j : ι} :
    j ∈ sphSupportSet S pos r_e i ↔ j ∈ S ∧ ‖pos j - pos i‖ < r_e :=
  Finset.mem_filter

/-- When $i \in S$ and $r_e > 0$, the target particle $i$ belongs to `sphSupportSet S pos r_e i`. -/
theorem self_mem_sphSupportSet {ι : Type*} {d : ℕ} {S : Finset ι}
    {pos : ι → EuclideanSpace ℝ (Fin d)} {r_e : ℝ} {i : ι} (hi : i ∈ S) (hr : 0 < r_e) :
    i ∈ sphSupportSet S pos r_e i := by
  simp [hi, hr]

/-- Punctured neighbor particle set $\{j \in S \mid j \ne i \wedge \|\bm{r}_j - \bm{r}_i\| < r_e\}$
of target particle $i$, excluding self-interaction for difference-quotient SPH operators. -/
@[expose] def sphNeighborSet {ι : Type*} [DecidableEq ι] {d : ℕ} (S : Finset ι)
    (pos : ι → EuclideanSpace ℝ (Fin d)) (r_e : ℝ) (i : ι) : Finset ι :=
  S.filter (fun j ↦ j ≠ i ∧ ‖pos j - pos i‖ < r_e)

theorem sphNeighborSet_def {ι : Type*} [DecidableEq ι] {d : ℕ} (S : Finset ι)
    (pos : ι → EuclideanSpace ℝ (Fin d)) (r_e : ℝ) (i : ι) :
    sphNeighborSet S pos r_e i = S.filter (fun j ↦ j ≠ i ∧ ‖pos j - pos i‖ < r_e) :=
  rfl

@[simp]
theorem mem_sphNeighborSet {ι : Type*} [DecidableEq ι] {d : ℕ} {S : Finset ι}
    {pos : ι → EuclideanSpace ℝ (Fin d)} {r_e : ℝ} {i j : ι} :
    j ∈ sphNeighborSet S pos r_e i ↔ j ∈ S ∧ j ≠ i ∧ ‖pos j - pos i‖ < r_e := by
  rw [sphNeighborSet_def, Finset.mem_filter]

theorem self_notMem_sphNeighborSet {ι : Type*} [DecidableEq ι] {d : ℕ} (S : Finset ι)
    (pos : ι → EuclideanSpace ℝ (Fin d)) (r_e : ℝ) (i : ι) :
    i ∉ sphNeighborSet S pos r_e i := by
  simp

/-- `sphNeighborSet` is obtained from `sphSupportSet` by erasing the target particle $i$. -/
theorem sphNeighborSet_eq_erase_sphSupportSet {ι : Type*} [DecidableEq ι] {d : ℕ}
    (S : Finset ι) (pos : ι → EuclideanSpace ℝ (Fin d)) (r_e : ℝ) (i : ι) :
    sphNeighborSet S pos r_e i = (sphSupportSet S pos r_e i).erase i := by
  ext j
  simp [and_left_comm]

/-- When particle positions are injective, every neighbor $j \in \text{sphNeighborSet}$ has
position distinct from $\bm{r}_i$. -/
theorem pos_ne_of_mem_sphNeighborSet {ι : Type*} [DecidableEq ι] {d : ℕ} {S : Finset ι}
    {pos : ι → EuclideanSpace ℝ (Fin d)} (hpos : Function.Injective pos) {r_e : ℝ} {i j : ι}
    (hj : j ∈ sphNeighborSet S pos r_e i) : pos j ≠ pos i :=
  hpos.ne (mem_sphNeighborSet.mp hj).2.1

/-- Zeroth-order SPH scalar kernel interpolation
$\langle \varphi \rangle_i^{(0)} = \sum_{j \in S_i} V_j \varphi_j w_{ij}$. -/
@[expose] def sphInterp0 {ι : Type*} (S_i : Finset ι) (vol φ : ι → ℝ) (w : ι → ι → ℝ) (i : ι) :
    ℝ :=
  ∑ j ∈ S_i, vol j * φ j * w i j

theorem sphInterp0_def {ι : Type*} (S_i : Finset ι) (vol φ : ι → ℝ) (w : ι → ι → ℝ) (i : ι) :
    sphInterp0 S_i vol φ w i = ∑ j ∈ S_i, vol j * φ j * w i j :=
  rfl

@[simp]
theorem sphInterp0_zero {ι : Type*} (S_i : Finset ι) (vol : ι → ℝ) (w : ι → ι → ℝ) (i : ι) :
    sphInterp0 S_i vol (fun _ ↦ 0) w i = 0 := by
  simp [sphInterp0]

/-- Additivity of `sphInterp0` in the scalar field $\varphi$. -/
theorem sphInterp0_add {ι : Type*} (S_i : Finset ι) (vol φ ψ : ι → ℝ) (w : ι → ι → ℝ) (i : ι) :
    sphInterp0 S_i vol (fun j ↦ φ j + ψ j) w i =
      sphInterp0 S_i vol φ w i + sphInterp0 S_i vol ψ w i := by
  simp only [sphInterp0_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Scalar homogeneity of `sphInterp0` in the scalar field $\varphi$. -/
theorem sphInterp0_smul {ι : Type*} (S_i : Finset ι) (vol : ι → ℝ) (c : ℝ) (φ : ι → ℝ)
    (w : ι → ι → ℝ) (i : ι) :
    sphInterp0 S_i vol (fun j ↦ c * φ j) w i = c * sphInterp0 S_i vol φ w i := by
  simp only [sphInterp0_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Zeroth-order SPH discrete gradient operator
$\langle \nabla \varphi \rangle_i^{(0)} =
\sum_{j \in N_i} V_j (\varphi_j - \varphi_i) \nabla w_{ij}$. -/
@[expose] def sphGrad0 {ι : Type*} {d : ℕ} (N_i : Finset ι) (vol φ : ι → ℝ)
    (wGrad : ι → ι → EuclideanSpace ℝ (Fin d)) (i : ι) : EuclideanSpace ℝ (Fin d) :=
  ∑ j ∈ N_i, vol j • (φ j - φ i) • wGrad i j

theorem sphGrad0_def {ι : Type*} {d : ℕ} (N_i : Finset ι) (vol φ : ι → ℝ)
    (wGrad : ι → ι → EuclideanSpace ℝ (Fin d)) (i : ι) :
    sphGrad0 N_i vol φ wGrad i = ∑ j ∈ N_i, vol j • (φ j - φ i) • wGrad i j :=
  rfl

/-- Constant-field exactness: `sphGrad0` vanishes identically on any spatially constant scalar
field. -/
@[simp]
theorem sphGrad0_const_eq_zero {ι : Type*} {d : ℕ} (N_i : Finset ι) (vol : ι → ℝ) (c : ℝ)
    (wGrad : ι → ι → EuclideanSpace ℝ (Fin d)) (i : ι) :
    sphGrad0 N_i vol (fun _ ↦ c) wGrad i = 0 := by
  simp [sphGrad0]

/-- Additivity of `sphGrad0` in the scalar field $\varphi$. -/
theorem sphGrad0_add {ι : Type*} {d : ℕ} (N_i : Finset ι) (vol φ ψ : ι → ℝ)
    (wGrad : ι → ι → EuclideanSpace ℝ (Fin d)) (i : ι) :
    sphGrad0 N_i vol (fun j ↦ φ j + ψ j) wGrad i =
      sphGrad0 N_i vol φ wGrad i + sphGrad0 N_i vol ψ wGrad i := by
  simp only [sphGrad0_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [add_sub_add_comm, add_smul, smul_add]

/-- Scalar homogeneity of `sphGrad0` in the scalar field $\varphi$. -/
theorem sphGrad0_smul {ι : Type*} {d : ℕ} (N_i : Finset ι) (vol : ι → ℝ) (c : ℝ) (φ : ι → ℝ)
    (wGrad : ι → ι → EuclideanSpace ℝ (Fin d)) (i : ι) :
    sphGrad0 N_i vol (fun j ↦ c * φ j) wGrad i = c • sphGrad0 N_i vol φ wGrad i := by
  simp only [sphGrad0_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← mul_sub, smul_smul, smul_smul, smul_smul]
  congr 1
  ring

/-- Zeroth-order SPH discrete divergence operator
$\langle \nabla \cdot \bm{v} \rangle_i^{(0)} =
\sum_{j \in N_i} V_j \langle \bm{v}_j - \bm{v}_i, \nabla w_{ij} \rangle$. -/
@[expose] def sphDiv0 {ι : Type*} {d : ℕ} (N_i : Finset ι) (vol : ι → ℝ)
    (v : ι → EuclideanSpace ℝ (Fin d))
    (wGrad : ι → ι → EuclideanSpace ℝ (Fin d)) (i : ι) : ℝ :=
  ∑ j ∈ N_i, vol j * inner ℝ (v j - v i) (wGrad i j)

theorem sphDiv0_def {ι : Type*} {d : ℕ} (N_i : Finset ι) (vol : ι → ℝ)
    (v : ι → EuclideanSpace ℝ (Fin d))
    (wGrad : ι → ι → EuclideanSpace ℝ (Fin d)) (i : ι) :
    sphDiv0 N_i vol v wGrad i = ∑ j ∈ N_i, vol j * inner ℝ (v j - v i) (wGrad i j) :=
  rfl

/-- Constant-field exactness: `sphDiv0` vanishes identically on any spatially constant vector
field. -/
@[simp]
theorem sphDiv0_const_eq_zero {ι : Type*} {d : ℕ} (N_i : Finset ι) (vol : ι → ℝ)
    (c : EuclideanSpace ℝ (Fin d))
    (wGrad : ι → ι → EuclideanSpace ℝ (Fin d)) (i : ι) :
    sphDiv0 N_i vol (fun _ ↦ c) wGrad i = 0 := by
  simp [sphDiv0]

/-- Additivity of `sphDiv0` in the vector field $\bm{v}$. -/
theorem sphDiv0_add {ι : Type*} {d : ℕ} (N_i : Finset ι) (vol : ι → ℝ)
    (u v : ι → EuclideanSpace ℝ (Fin d))
    (wGrad : ι → ι → EuclideanSpace ℝ (Fin d)) (i : ι) :
    sphDiv0 N_i vol (fun j ↦ u j + v j) wGrad i =
      sphDiv0 N_i vol u wGrad i + sphDiv0 N_i vol v wGrad i := by
  simp only [sphDiv0_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [add_sub_add_comm, inner_add_left]
  ring

/-- Scalar homogeneity of `sphDiv0` in the vector field $\bm{v}$. -/
theorem sphDiv0_smul {ι : Type*} {d : ℕ} (N_i : Finset ι) (vol : ι → ℝ) (c : ℝ)
    (v : ι → EuclideanSpace ℝ (Fin d))
    (wGrad : ι → ι → EuclideanSpace ℝ (Fin d)) (i : ι) :
    sphDiv0 N_i vol (fun j ↦ c • v j) wGrad i = c * sphDiv0 N_i vol v wGrad i := by
  simp only [sphDiv0_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← smul_sub, real_inner_smul_left]
  ring

/-- Zeroth-order Morris-type SPH discrete Laplacian operator
$\langle \nabla^2 \varphi \rangle_i^{(0)} =
2 \sum_{j \in N_i} V_j \frac{\varphi_j - \varphi_i}{\|\bm{r}_{ij}\|^2}
\langle \bm{r}_{ij}, \nabla w_{ij} \rangle$. -/
@[expose] def sphLaplacian0 {ι : Type*} {d : ℕ} (N_i : Finset ι)
    (pos : ι → EuclideanSpace ℝ (Fin d)) (vol φ : ι → ℝ)
    (wGrad : ι → ι → EuclideanSpace ℝ (Fin d)) (i : ι) : ℝ :=
  2 * ∑ j ∈ N_i, vol j * ((φ j - φ i) / ‖pos j - pos i‖ ^ 2) *
    inner ℝ (pos j - pos i) (wGrad i j)

theorem sphLaplacian0_def {ι : Type*} {d : ℕ} (N_i : Finset ι)
    (pos : ι → EuclideanSpace ℝ (Fin d)) (vol φ : ι → ℝ)
    (wGrad : ι → ι → EuclideanSpace ℝ (Fin d)) (i : ι) :
    sphLaplacian0 N_i pos vol φ wGrad i =
      2 * ∑ j ∈ N_i, vol j * ((φ j - φ i) / ‖pos j - pos i‖ ^ 2) *
        inner ℝ (pos j - pos i) (wGrad i j) :=
  rfl

/-- Constant-field exactness: `sphLaplacian0` vanishes identically on any spatially constant
scalar field. -/
@[simp]
theorem sphLaplacian0_const_eq_zero {ι : Type*} {d : ℕ} (N_i : Finset ι)
    (pos : ι → EuclideanSpace ℝ (Fin d)) (vol : ι → ℝ) (c : ℝ)
    (wGrad : ι → ι → EuclideanSpace ℝ (Fin d)) (i : ι) :
    sphLaplacian0 N_i pos vol (fun _ ↦ c) wGrad i = 0 := by
  simp [sphLaplacian0]

/-- Additivity of `sphLaplacian0` in the scalar field $\varphi$. -/
theorem sphLaplacian0_add {ι : Type*} {d : ℕ} (N_i : Finset ι)
    (pos : ι → EuclideanSpace ℝ (Fin d)) (vol φ ψ : ι → ℝ)
    (wGrad : ι → ι → EuclideanSpace ℝ (Fin d)) (i : ι) :
    sphLaplacian0 N_i pos vol (fun j ↦ φ j + ψ j) wGrad i =
      sphLaplacian0 N_i pos vol φ wGrad i + sphLaplacian0 N_i pos vol ψ wGrad i := by
  simp only [sphLaplacian0_def, ← mul_add, ← Finset.sum_add_distrib]
  refine congrArg (2 * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [add_sub_add_comm, add_div]
  ring

/-- Scalar homogeneity of `sphLaplacian0` in the scalar field $\varphi$. -/
theorem sphLaplacian0_smul {ι : Type*} {d : ℕ} (N_i : Finset ι)
    (pos : ι → EuclideanSpace ℝ (Fin d)) (vol : ι → ℝ) (c : ℝ) (φ : ι → ℝ)
    (wGrad : ι → ι → EuclideanSpace ℝ (Fin d)) (i : ι) :
    sphLaplacian0 N_i pos vol (fun j ↦ c * φ j) wGrad i =
      c * sphLaplacian0 N_i pos vol φ wGrad i := by
  simp only [sphLaplacian0_def]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr (M := ℝ) rfl fun j _ ↦ ?_
  rw [← mul_sub, mul_div_assoc]
  ring

/-! ### Explicit non-uniform stencil witness for first-order inaccuracy of `sphGrad0` -/

/-- Concrete three-particle disturbed two-dimensional configuration (with injective particle
positions, strictly positive volumes, and two neighbors flanking the target particle at unequal
distances $1/2$ and $1$ within effective radius $r_e = 2$) on which the uncorrected gradient
`sphGrad0` with `cubicSplineGrad2D 1` fails to reproduce the exact gradient $(1, 0)$ of the linear
coordinate field $\varphi(x, y) = x$. -/
theorem exists_stencil_sphGrad0_linear_ne :
    ∃ (pos : Fin 3 → EuclideanSpace ℝ (Fin 2)) (vol : Fin 3 → ℝ),
      Function.Injective pos ∧
      (∀ j, 0 < vol j) ∧
      (sphNeighborSet Finset.univ pos 2 0).Nonempty ∧
      sphGrad0 (sphNeighborSet Finset.univ pos 2 0) vol (fun j ↦ pos j 0)
        (fun i j ↦ cubicSplineGrad2D 1 (pos i) (pos j)) 0 ≠ !₂[1, 0] := by
  let pos : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    ![!₂[(0 : ℝ), 0], !₂[(1 / 2 : ℝ), 0], !₂[(-1 : ℝ), 0]]
  let vol : Fin 3 → ℝ := fun _ ↦ 1
  have hnorm1 : ‖pos 1 - pos 0‖ = 1 / 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [pos]
  have hnorm2 : ‖pos 2 - pos 0‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [pos]
  have hS : sphNeighborSet Finset.univ pos 2 0 = {1, 2} := by
    ext j
    fin_cases j
    · simp
    · simp [hnorm1]; norm_num
    · simp [hnorm2]
  refine ⟨pos, vol, ?_, fun _ ↦ one_pos, ?_, ?_⟩
  · intro a b hab
    have h0 : pos a 0 = pos b 0 := congrArg (fun v ↦ v 0) hab
    fin_cases a <;> fin_cases b <;> simp [pos] at h0 ⊢ <;> norm_num at h0
  · rw [hS]
    exact ⟨1, by simp⟩
  · intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    rw [hS, sphGrad0_def, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)] at h0
    have hne1 : pos 0 ≠ pos 1 := by
      intro h; have := congrArg (fun v ↦ v 0) h; simp [pos] at this
    have hne2 : pos 0 ≠ pos 2 := by
      intro h; have := congrArg (fun v ↦ v 0) h; simp [pos] at this
    rw [cubicSplineGrad2D_eq_of_ne one_pos hne1,
      cubicSplineGrad2D_eq_of_ne one_pos hne2, hnorm1, hnorm2] at h0
    have hd1 : cubicSplineShapeDeriv ((1 / 2 : ℝ) / 1) = -15 / 16 := by
      rw [cubicSplineShapeDeriv_def]
      norm_num
    have hd2 : cubicSplineShapeDeriv ((1 : ℝ) / 1) = -3 / 4 := by
      rw [cubicSplineShapeDeriv_def]
      norm_num
    have hpos0 : pos 0 = !₂[(0 : ℝ), 0] := rfl
    have hpos1 : pos 1 = !₂[(1 / 2 : ℝ), 0] := rfl
    have hpos2 : pos 2 = !₂[(-1 : ℝ), 0] := rfl
    rw [hd1, hd2, cubicSplineNorm2D_def, hpos0, hpos1, hpos2] at h0
    simp only [vol, Matrix.cons_val_zero,
      PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at h0
    have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp at h0
    linarith

/-! ### Español–Revenga 0th-order second-derivative operator and trace identities -/

/-- Parameterized Español–Revenga zeroth-order SPH second-derivative operator
$\langle \partial^2 \varphi / \partial r^I \partial r^K \rangle_i^{(0)}$ with directional weight
$a$ and isotropic Kronecker-delta weight $b$. -/
@[expose] def espanolRevengaHessian {ι : Type*} {d : ℕ} (N_i : Finset ι)
    (pos : ι → EuclideanSpace ℝ (Fin d)) (vol φ : ι → ℝ)
    (wGrad : ι → ι → EuclideanSpace ℝ (Fin d)) (a b : ℝ) (i : ι) (I K : Fin d) : ℝ :=
  ∑ j ∈ N_i, vol j * ((φ j - φ i) / ‖pos j - pos i‖ ^ 2) *
    (a * ((pos j - pos i) I * (pos j - pos i) K / ‖pos j - pos i‖ ^ 2) -
      b * (if I = K then 1 else 0)) *
    inner ℝ (pos j - pos i) (wGrad i j)

theorem espanolRevengaHessian_def {ι : Type*} {d : ℕ} (N_i : Finset ι)
    (pos : ι → EuclideanSpace ℝ (Fin d)) (vol φ : ι → ℝ)
    (wGrad : ι → ι → EuclideanSpace ℝ (Fin d)) (a b : ℝ) (i : ι) (I K : Fin d) :
    espanolRevengaHessian N_i pos vol φ wGrad a b i I K =
      ∑ j ∈ N_i, vol j * ((φ j - φ i) / ‖pos j - pos i‖ ^ 2) *
        (a * ((pos j - pos i) I * (pos j - pos i) K / ‖pos j - pos i‖ ^ 2) -
          b * (if I = K then 1 else 0)) *
        inner ℝ (pos j - pos i) (wGrad i j) :=
  rfl

/-- Constant-field exactness of `espanolRevengaHessian`. -/
@[simp]
theorem espanolRevengaHessian_const_eq_zero {ι : Type*} {d : ℕ} (N_i : Finset ι)
    (pos : ι → EuclideanSpace ℝ (Fin d)) (vol : ι → ℝ) (c : ℝ)
    (wGrad : ι → ι → EuclideanSpace ℝ (Fin d)) (a b : ℝ) (i : ι) (I K : Fin d) :
    espanolRevengaHessian N_i pos vol (fun _ ↦ c) wGrad a b i I K = 0 := by
  simp [espanolRevengaHessian]

/-- Additivity of `espanolRevengaHessian` in the scalar field $\varphi$. -/
theorem espanolRevengaHessian_add {ι : Type*} {d : ℕ} (N_i : Finset ι)
    (pos : ι → EuclideanSpace ℝ (Fin d)) (vol φ ψ : ι → ℝ)
    (wGrad : ι → ι → EuclideanSpace ℝ (Fin d)) (a b : ℝ) (i : ι) (I K : Fin d) :
    espanolRevengaHessian N_i pos vol (fun j ↦ φ j + ψ j) wGrad a b i I K =
      espanolRevengaHessian N_i pos vol φ wGrad a b i I K +
        espanolRevengaHessian N_i pos vol ψ wGrad a b i I K := by
  simp only [espanolRevengaHessian_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [add_sub_add_comm, add_div]
  ring

/-- Scalar homogeneity of `espanolRevengaHessian` in the scalar field $\varphi$. -/
theorem espanolRevengaHessian_smul {ι : Type*} {d : ℕ} (N_i : Finset ι)
    (pos : ι → EuclideanSpace ℝ (Fin d)) (vol : ι → ℝ) (c : ℝ) (φ : ι → ℝ)
    (wGrad : ι → ι → EuclideanSpace ℝ (Fin d)) (a b : ℝ) (i : ι) (I K : Fin d) :
    espanolRevengaHessian N_i pos vol (fun j ↦ c * φ j) wGrad a b i I K =
      c * espanolRevengaHessian N_i pos vol φ wGrad a b i I K := by
  simp only [espanolRevengaHessian_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← mul_sub, mul_div_assoc]
  ring

/-- Exact Hessian index symmetry
$\langle \partial^2 \varphi / \partial r^I \partial r^K \rangle_i^{(0)} =
\langle \partial^2 \varphi / \partial r^K \partial r^I \rangle_i^{(0)}$ of
`espanolRevengaHessian`. -/
theorem espanolRevengaHessian_symm {ι : Type*} {d : ℕ} (N_i : Finset ι)
    (pos : ι → EuclideanSpace ℝ (Fin d)) (vol φ : ι → ℝ)
    (wGrad : ι → ι → EuclideanSpace ℝ (Fin d)) (a b : ℝ) (i : ι) (I K : Fin d) :
    espanolRevengaHessian N_i pos vol φ wGrad a b i I K =
      espanolRevengaHessian N_i pos vol φ wGrad a b i K I := by
  simp only [espanolRevengaHessian_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hkr : (if I = K then (1 : ℝ) else 0) = if K = I then 1 else 0 := by
    by_cases h : I = K
    · simp [h]
    · simp [h, Ne.symm h]
  rw [hkr, mul_comm ((pos j - pos i) I) ((pos j - pos i) K)]

/-- Two-dimensional Español–Revenga zeroth-order SPH second-derivative operator ($a = 4$,
$b = 1$). -/
@[expose] def espanolRevengaHessian2D {ι : Type*} (N_i : Finset ι)
    (pos : ι → EuclideanSpace ℝ (Fin 2)) (vol φ : ι → ℝ)
    (wGrad : ι → ι → EuclideanSpace ℝ (Fin 2)) (i : ι) (I K : Fin 2) : ℝ :=
  espanolRevengaHessian N_i pos vol φ wGrad 4 1 i I K

theorem espanolRevengaHessian2D_def {ι : Type*} (N_i : Finset ι)
    (pos : ι → EuclideanSpace ℝ (Fin 2)) (vol φ : ι → ℝ)
    (wGrad : ι → ι → EuclideanSpace ℝ (Fin 2)) (i : ι) (I K : Fin 2) :
    espanolRevengaHessian2D N_i pos vol φ wGrad i I K =
      espanolRevengaHessian N_i pos vol φ wGrad 4 1 i I K :=
  rfl

/-- Symmetry of `espanolRevengaHessian2D` in the coordinate indices $I, K$. -/
theorem espanolRevengaHessian2D_symm {ι : Type*} (N_i : Finset ι)
    (pos : ι → EuclideanSpace ℝ (Fin 2)) (vol φ : ι → ℝ)
    (wGrad : ι → ι → EuclideanSpace ℝ (Fin 2)) (i : ι) (I K : Fin 2) :
    espanolRevengaHessian2D N_i pos vol φ wGrad i I K =
      espanolRevengaHessian2D N_i pos vol φ wGrad i K I :=
  espanolRevengaHessian_symm N_i pos vol φ wGrad 4 1 i I K

/-- Three-dimensional Español–Revenga zeroth-order SPH second-derivative operator ($a = 5$,
$b = 1$). -/
@[expose] def espanolRevengaHessian3D {ι : Type*} (N_i : Finset ι)
    (pos : ι → EuclideanSpace ℝ (Fin 3)) (vol φ : ι → ℝ)
    (wGrad : ι → ι → EuclideanSpace ℝ (Fin 3)) (i : ι) (I K : Fin 3) : ℝ :=
  espanolRevengaHessian N_i pos vol φ wGrad 5 1 i I K

theorem espanolRevengaHessian3D_def {ι : Type*} (N_i : Finset ι)
    (pos : ι → EuclideanSpace ℝ (Fin 3)) (vol φ : ι → ℝ)
    (wGrad : ι → ι → EuclideanSpace ℝ (Fin 3)) (i : ι) (I K : Fin 3) :
    espanolRevengaHessian3D N_i pos vol φ wGrad i I K =
      espanolRevengaHessian N_i pos vol φ wGrad 5 1 i I K :=
  rfl

/-- Symmetry of `espanolRevengaHessian3D` in the coordinate indices $I, K$. -/
theorem espanolRevengaHessian3D_symm {ι : Type*} (N_i : Finset ι)
    (pos : ι → EuclideanSpace ℝ (Fin 3)) (vol φ : ι → ℝ)
    (wGrad : ι → ι → EuclideanSpace ℝ (Fin 3)) (i : ι) (I K : Fin 3) :
    espanolRevengaHessian3D N_i pos vol φ wGrad i I K =
      espanolRevengaHessian3D N_i pos vol φ wGrad i K I :=
  espanolRevengaHessian_symm N_i pos vol φ wGrad 5 1 i I K

private lemma trace_espanolRevengaHessian_eq {ι : Type*} {d : ℕ} (hd : 0 < d) (N_i : Finset ι)
    (pos : ι → EuclideanSpace ℝ (Fin d)) (vol φ : ι → ℝ)
    (wGrad : ι → ι → EuclideanSpace ℝ (Fin d)) (a b : ℝ) (i : ι)
    (hne : ∀ j ∈ N_i, pos j ≠ pos i) :
    (∑ I : Fin d, espanolRevengaHessian N_i pos vol φ wGrad a b i I I) =
      (a - b * d) * ∑ j ∈ N_i, vol j * ((φ j - φ i) / ‖pos j - pos i‖ ^ 2) *
        inner ℝ (pos j - pos i) (wGrad i j) := by
  let _ : NeZero d := ⟨hd.ne'⟩
  simp only [espanolRevengaHessian_def, ↓reduceIte, mul_one]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hsq_ne : ‖pos j - pos i‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hne j hj)))
  have hsum_coord : (∑ I : Fin d, (pos j - pos i) I * (pos j - pos i) I) =
      ‖pos j - pos i‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, sq]
  have hinner_sum :
      (∑ I : Fin d, vol j * ((φ j - φ i) / ‖pos j - pos i‖ ^ 2) *
          (a * ((pos j - pos i) I * (pos j - pos i) I / ‖pos j - pos i‖ ^ 2) - b) *
          inner ℝ (pos j - pos i) (wGrad i j)) =
        vol j * ((φ j - φ i) / ‖pos j - pos i‖ ^ 2) *
          (∑ I : Fin d, (a * ((pos j - pos i) I * (pos j - pos i) I / ‖pos j - pos i‖ ^ 2) - b)) *
          inner ℝ (pos j - pos i) (wGrad i j) := by
    rw [Finset.mul_sum, Finset.sum_mul]
  rw [hinner_sum]
  have hdiag : (∑ I : Fin d,
      (a * ((pos j - pos i) I * (pos j - pos i) I / ‖pos j - pos i‖ ^ 2) - b)) = a - b * d := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hpull : (∑ I : Fin d, a * ((pos j - pos i) I * (pos j - pos i) I / ‖pos j - pos i‖ ^ 2)) =
        a * (∑ I : Fin d, (pos j - pos i) I * (pos j - pos i) I) / ‖pos j - pos i‖ ^ 2 := by
      simp only [← mul_div_assoc, ← Finset.sum_div, ← Finset.mul_sum]
    rw [hpull, hsum_coord, mul_div_cancel_right₀ a hsq_ne]
    ring
  rw [hdiag]
  ring

/-- In two dimensions, the trace $\sum_{I=0}^1 \langle \partial^2 \varphi / (\partial r^I)^2
\rangle_i^{(0)}$ of `espanolRevengaHessian2D` recovers `sphLaplacian0` whenever every neighbor
$j \in N_i$ satisfies $\bm{r}_j \ne \bm{r}_i$. -/
theorem trace_espanolRevengaHessian2D_eq_sphLaplacian0 {ι : Type*} (N_i : Finset ι)
    (pos : ι → EuclideanSpace ℝ (Fin 2)) (vol φ : ι → ℝ)
    (wGrad : ι → ι → EuclideanSpace ℝ (Fin 2)) (i : ι)
    (hne : ∀ j ∈ N_i, pos j ≠ pos i) :
    (∑ I : Fin 2, espanolRevengaHessian2D N_i pos vol φ wGrad i I I) =
      sphLaplacian0 N_i pos vol φ wGrad i := by
  simp only [espanolRevengaHessian2D_def]
  rw [trace_espanolRevengaHessian_eq (by decide) N_i pos vol φ wGrad 4 1 i hne, sphLaplacian0_def]
  norm_num

/-- Specialization of `trace_espanolRevengaHessian2D_eq_sphLaplacian0` to `sphNeighborSet` for
injective particle positions. -/
theorem trace_espanolRevengaHessian2D_sphNeighborSet {ι : Type*} [DecidableEq ι]
    (S : Finset ι) {pos : ι → EuclideanSpace ℝ (Fin 2)} (hpos : Function.Injective pos)
    (vol φ : ι → ℝ) (wGrad : ι → ι → EuclideanSpace ℝ (Fin 2)) (r_e : ℝ) (i : ι) :
    (∑ I : Fin 2,
        espanolRevengaHessian2D (sphNeighborSet S pos r_e i) pos vol φ wGrad i I I) =
      sphLaplacian0 (sphNeighborSet S pos r_e i) pos vol φ wGrad i :=
  trace_espanolRevengaHessian2D_eq_sphLaplacian0 _ pos vol φ wGrad i
    fun _ hj ↦ pos_ne_of_mem_sphNeighborSet hpos hj

/-- In three dimensions, the trace $\sum_{I=0}^2 \langle \partial^2 \varphi / (\partial r^I)^2
\rangle_i^{(0)}$ of `espanolRevengaHessian3D` recovers `sphLaplacian0` whenever every neighbor
$j \in N_i$ satisfies $\bm{r}_j \ne \bm{r}_i$. -/
theorem trace_espanolRevengaHessian3D_eq_sphLaplacian0 {ι : Type*} (N_i : Finset ι)
    (pos : ι → EuclideanSpace ℝ (Fin 3)) (vol φ : ι → ℝ)
    (wGrad : ι → ι → EuclideanSpace ℝ (Fin 3)) (i : ι)
    (hne : ∀ j ∈ N_i, pos j ≠ pos i) :
    (∑ I : Fin 3, espanolRevengaHessian3D N_i pos vol φ wGrad i I I) =
      sphLaplacian0 N_i pos vol φ wGrad i := by
  simp only [espanolRevengaHessian3D_def]
  rw [trace_espanolRevengaHessian_eq (by decide) N_i pos vol φ wGrad 5 1 i hne, sphLaplacian0_def]
  norm_num

/-- Specialization of `trace_espanolRevengaHessian3D_eq_sphLaplacian0` to `sphNeighborSet` for
injective particle positions. -/
theorem trace_espanolRevengaHessian3D_sphNeighborSet {ι : Type*} [DecidableEq ι]
    (S : Finset ι) {pos : ι → EuclideanSpace ℝ (Fin 3)} (hpos : Function.Injective pos)
    (vol φ : ι → ℝ) (wGrad : ι → ι → EuclideanSpace ℝ (Fin 3)) (r_e : ℝ) (i : ι) :
    (∑ I : Fin 3,
        espanolRevengaHessian3D (sphNeighborSet S pos r_e i) pos vol φ wGrad i I I) =
      sphLaplacian0 (sphNeighborSet S pos r_e i) pos vol φ wGrad i :=
  trace_espanolRevengaHessian3D_eq_sphLaplacian0 _ pos vol φ wGrad i
    fun _ hj ↦ pos_ne_of_mem_sphNeighborSet hpos hj

end Papers.arxiv_2607_28872
end
