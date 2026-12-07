module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Athanasios Hadjidimoulas, Tirthak Patel,
   Anastasios Kyrillidis, "Identity-Paired Progressive Depth Training: When Trainability
   Persists Beyond Expressibility", arXiv:2607.16800 (v2), https://arxiv.org/abs/2607.16800.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Papers.arxiv_2607_16800.LocalContinuation
public import Papers.arxiv_2607_16800.SpectralGapFidelity

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.Strong

/-!
# Basin Preservation, Linear Gradient-Descent Convergence, and End-to-End Fidelity

Subset-localized $L$-smoothness and $\mu$-strong convexity, two-sided Hessian sandwich equivalence,
local strong convexity near nondegenerate minima, the sharp Polyak–Łojasiewicz (PL) inequality,
five-step basin preservation and linear gradient-descent convergence, quantum single-entangler (SE)
specialization, $T$-step ground-state fidelity convergence, and a two-qubit witness from Sections
4.3–4.4 and Appendices B.5–B.6 of Hadjidimoulas, Patel, and Kyrillidis (`arXiv:2607.16800v2`).

## Main declarations

* `HasGradOn`, `HasLipschitzGradOn`, `norm_le_of_isSymmetric_abs_inner_le`,
  `strongConvexOn_and_hasLipschitzGradOn_of_hessian_bounds`,
  `hessian_bounds_of_strongConvexOn_and_hasLipschitzGradOn`,
  `exists_closedBall_strongConvexOn_of_isNondegenerateLocalMin`,
  `polyak_lojasiewicz_of_strongConvexOn_on`.
* `hasLipschitzGradOn_of_perturbation`, `strongConvexOn_of_hessian_perturbation`,
  `existsUnique_perturbed_minimizer_interior`, `norm_gradStep_sub_le`,
  `gradTrajectory_mem_closedBall_and_convergence`, `abs_perturbed_min_energy_sub_le`,
  `basin_preservation_and_linear_convergence`.
* `seJitterSliceEnergy`, `se_basin_preservation`, `se_basin_fidelity_convergence`,
  `exists_se_basin_preservation_witness`.

## Source correspondence (`IP-PDT_new.tex`, `arXiv:2607.16800v2`)

* Sec. 4.3 & App. B.5: `HasGradOn`,
  `HasLipschitzGradOn`, `norm_le_of_isSymmetric_abs_inner_le`,
  `strongConvexOn_and_hasLipschitzGradOn_of_hessian_bounds`,
  `hessian_bounds_of_strongConvexOn_and_hasLipschitzGradOn`,
  `exists_closedBall_strongConvexOn_of_isNondegenerateLocalMin`,
  `strongConvexOn_quad_lower_bound`, `mul_norm_sq_le_inner_grad_sub_on`,
  `mul_norm_le_norm_grad_sub_on`, `two_mul_sub_le_norm_grad_sq_of_strongConvexOn`,
  `polyak_lojasiewicz_of_strongConvexOn_on`.
* Sec. 4.3 &
  App. B.6:
  `transferredSmoothness`, `transferredStrongConvexity`, `hasLipschitzGradOn_of_perturbation`,
  `strongConvexOn_of_hessian_perturbation`, `existsUnique_perturbed_minimizer_interior`,
  `gradStep`, `gradTrajectory`, `descent_lemma_step`, `descent_lemma_half_step`,
  `one_step_pl_energy_contraction`, `norm_gradStep_sub_le`,
  `gradTrajectory_mem_closedBall_and_convergence`, `abs_perturbed_min_energy_sub_le`,
  `basin_preservation_and_linear_convergence`, `seJitterSliceEnergy`, `se_basin_preservation`.
* Sec. 4.4:
  `se_basin_fidelity_convergence`, `wireOneYSlice`, `exists_se_basin_preservation_witness`.

## Formalization Notes

See `README.md#formalization-notes` regarding gauge-invariant nullspaces and linear parameter
slices via `seSliceEnergy`.
-/

@[expose] public section

open Filter Metric Set
open scoped BigOperators Gradient InnerProductSpace Matrix Matrix.Norms.L2Operator Real Topology

namespace Papers.arxiv_2607_16800

/-! ### 1. Local Regularity, Hessian Sandwich Equivalence, and Sharp Local PL Inequality -/

section LocalRegularity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Coordinate-free Riesz gradient representation on `s : Set E`. -/
def HasGradOn (s : Set E) (f : E → ℝ) (g : E → E) : Prop :=
  ∀ x ∈ s, HasFDerivAt f (innerSL ℝ (g x)) x

lemma hasGradOn_def (s : Set E) (f : E → ℝ) (g : E → E) :
    HasGradOn s f g = ∀ x ∈ s, HasFDerivAt f (innerSL ℝ (g x)) x := rfl

@[simp] lemma hasGradOn_iff {s : Set E} {f : E → ℝ} {g : E → E} :
    HasGradOn s f g ↔ ∀ x ∈ s, HasFDerivAt f (innerSL ℝ (g x)) x := Iff.rfl

theorem hasGradOn_univ_iff {f : E → ℝ} {g : E → E} :
    HasGradOn Set.univ f g ↔ ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x := by simp [HasGradOn]

/-- Differentiability on `s` yields `HasGradOn s f (gradient f)` on a complete space. -/
theorem hasGradOn_gradient_of_differentiableAt [CompleteSpace E] {s : Set E} {f : E → ℝ}
    (hf : ∀ x ∈ s, DifferentiableAt ℝ f x) : HasGradOn s f (gradient f) := fun x hx ↦
  (hasGradientAt_iff_hasFDerivAt.mp (hf x hx).hasGradientAt).congr_fderiv (by ext v; rfl)

/-- Coordinate-free `L`-smoothness on `s : Set E`. -/
def HasLipschitzGradOn (s : Set E) (L : ℝ) (f : E → ℝ) (g : E → E) : Prop :=
  0 ≤ L ∧ HasGradOn s f g ∧ ∀ x ∈ s, ∀ y ∈ s, ‖g x - g y‖ ≤ L * ‖x - y‖

lemma hasLipschitzGradOn_def (s : Set E) (L : ℝ) (f : E → ℝ) (g : E → E) :
    HasLipschitzGradOn s L f g =
      (0 ≤ L ∧ HasGradOn s f g ∧ ∀ x ∈ s, ∀ y ∈ s, ‖g x - g y‖ ≤ L * ‖x - y‖) := rfl

@[simp] lemma hasLipschitzGradOn_iff {s : Set E} {L : ℝ} {f : E → ℝ} {g : E → E} :
    HasLipschitzGradOn s L f g ↔
      0 ≤ L ∧ HasGradOn s f g ∧ ∀ x ∈ s, ∀ y ∈ s, ‖g x - g y‖ ≤ L * ‖x - y‖ := Iff.rfl

/-- Equivalence between `HasLipschitzGradOn Set.univ` and `TauCeti.HasLipschitzGrad`. -/
theorem hasLipschitzGradOn_univ_iff {L : ℝ} {f : E → ℝ} {g : E → E} :
    HasLipschitzGradOn Set.univ L f g ↔ TauCeti.HasLipschitzGrad L f g := by
  simp [hasLipschitzGradOn_iff, TauCeti.hasLipschitzGrad_iff]

/-- Descent lemma on a convex set `s`: `f y ≤ f x + ⟪g x, y - x⟫_ℝ + (L / 2) * ‖y - x‖ ^ 2`. -/
theorem HasLipschitzGradOn.apply_le_add_inner_add_div_norm_sq {s : Set E} {L : ℝ} {f : E → ℝ}
    {g : E → E} (hLip : HasLipschitzGradOn s L f g) (hs : Convex ℝ s) {x y : E} (hx : x ∈ s)
    (hy : y ∈ s) : f y ≤ f x + ⟪g x, y - x⟫_ℝ + (L / 2) * ‖y - x‖ ^ 2 := by
  set v := y - x
  let ψ : ℝ → ℝ := fun t ↦ f (x + t • v) - f x - t * ⟪g x, v⟫_ℝ - t ^ 2 * (L / 2) * ‖v‖ ^ 2
  have hψ_d : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt ψ (⟪g (x + t • v) - g x, v⟫_ℝ - t * L * ‖v‖ ^ 2) t := fun t ht ↦ by
    have hr : HasDerivAt (fun u : ℝ ↦ x + u • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add x
    have hf := (hLip.2.1 (x + t • v) (hs.add_smul_sub_mem hx hy ht)).comp_hasDerivAt t hr
    have hl : HasDerivAt (fun u : ℝ ↦ u * ⟪g x, v⟫_ℝ) ⟪g x, v⟫_ℝ t := by
      simpa using (hasDerivAt_id t).mul_const ⟪g x, v⟫_ℝ
    have hq := (((hasDerivAt_pow 2 t).mul_const (L / 2)).mul_const (‖v‖ ^ 2)).congr_deriv
      (show 2 * t ^ (2 - 1) * (L / 2) * ‖v‖ ^ 2 = t * L * ‖v‖ ^ 2 by ring)
    exact (((hf.sub_const (f x)).sub hl).sub hq).congr_deriv (by simp [inner_sub_left])
  have hanti : AntitoneOn ψ (Set.Icc 0 1) := antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    (fun t ht ↦ (hψ_d t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hψ_d t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    fun t ht ↦ by
      have htI := interior_subset ht; rw [(hψ_d t htI).deriv]
      have hlip := hLip.2.2 (x + t • v) (hs.add_smul_sub_mem hx hy htI) x hx
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg htI.1] at hlip
      have hcs : ⟪g (x + t • v) - g x, v⟫_ℝ ≤ t * L * ‖v‖ ^ 2 :=
        (real_inner_le_norm _ _).trans
          ((mul_le_mul_of_nonneg_right hlip (norm_nonneg v)).trans_eq (by ring))
      linarith
  have h10 := hanti (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    zero_le_one
  simp only [ψ, zero_smul, add_zero, sub_self, zero_mul, zero_pow two_ne_zero, one_smul, one_mul,
    one_pow, v, add_sub_cancel] at h10
  linarith

/-- Operator-norm bound for symmetric operators from quadratic forms:
`|⟪A w, w⟫_ℝ| ≤ C * ‖w‖ ^ 2` (`0 ≤ C`) implies `‖A‖ ≤ C`. -/
theorem norm_le_of_isSymmetric_abs_inner_le {A : E →L[ℝ] E}
    (hsym : ∀ u v : E, ⟪A u, v⟫_ℝ = ⟪u, A v⟫_ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hquad : ∀ w : E, |⟪A w, w⟫_ℝ| ≤ C * ‖w‖ ^ 2) : ‖A‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound A hC fun u ↦ ?_
  by_cases hAu : ‖A u‖ = 0
  · rw [hAu]; positivity
  · have hAu_p : 0 < ‖A u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hAu)
    have hu_p : 0 < ‖u‖ :=
      norm_pos_iff.mpr fun h0 ↦ by rw [h0, map_zero, norm_zero] at hAu; exact hAu rfl
    set x := ‖A u‖ • u; set y := ‖u‖ • A u
    have hpol : ⟪A (x + y), x + y⟫_ℝ - ⟪A (x - y), x - y⟫_ℝ = 4 * ⟪A x, y⟫_ℝ := by
      rw [map_add, map_sub, inner_add_left, inner_add_right, inner_add_right, inner_sub_left,
        inner_sub_right, inner_sub_right, hsym y x, real_inner_comm y (A x)]; ring
    have hxy : ⟪A x, y⟫_ℝ = ‖u‖ * ‖A u‖ ^ 3 := by
      simp only [x, y, map_smul, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq]; ring
    have hnx : ‖x‖ ^ 2 = ‖A u‖ ^ 2 * ‖u‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg hAu_p.le, mul_pow]
    have hny : ‖y‖ ^ 2 = ‖u‖ ^ 2 * ‖A u‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg hu_p.le, mul_pow]
    have hsum : ⟪A (x + y), x + y⟫_ℝ - ⟪A (x - y), x - y⟫_ℝ ≤ 4 * C * ‖u‖ ^ 2 * ‖A u‖ ^ 2 :=
      calc ⟪A (x + y), x + y⟫_ℝ - ⟪A (x - y), x - y⟫_ℝ
          ≤ C * ‖x + y‖ ^ 2 + C * ‖x - y‖ ^ 2 := add_le_add
            ((le_abs_self _).trans (hquad (x + y))) ((neg_le_abs _).trans (hquad (x - y)))
        _ = 2 * C * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
            rw [← mul_add, parallelogram_law_with_norm (𝕜 := ℝ) x y]; ring
        _ = 4 * C * ‖u‖ ^ 2 * ‖A u‖ ^ 2 := by rw [hnx, hny]; ring
    have hpos : 0 < 4 * ‖u‖ * ‖A u‖ ^ 2 := by positivity
    nlinarith

private lemma isSymmetric_fderiv_gradient [CompleteSpace E] {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (u v : E) :
    ⟪fderiv ℝ (gradient f) x u, v⟫_ℝ = ⟪u, fderiv ℝ (gradient f) x v⟫_ℝ := by
  rw [inner_fderiv_gradient_apply hf, real_inner_comm, inner_fderiv_gradient_apply hf]
  exact (hf.isSymmSndFDerivAt (by norm_num)).eq u v

private lemma quad_lower_of_hessian_lower [CompleteSpace E] {s : Set E} {f : E → ℝ} {μ : ℝ}
    (hs : Convex ℝ s) (hC2 : ∀ x ∈ s, ContDiffAt ℝ 2 f x)
    (hHess : ∀ x ∈ s, ∀ w : E, μ * ‖w‖ ^ 2 ≤ ⟪fderiv ℝ (gradient f) x w, w⟫_ℝ)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    f x + ⟪gradient f x, y - x⟫_ℝ + (μ / 2) * ‖y - x‖ ^ 2 ≤ f y := by
  set v := y - x
  have hf_d :=
    hasGradOn_gradient_of_differentiableAt fun z hz ↦ (hC2 z hz).differentiableAt (by norm_num)
  have hg_d : ∀ z ∈ s, DifferentiableAt ℝ (gradient f) z := fun z hz ↦
    ((hC2 z hz).gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
  let φ : ℝ → ℝ := fun t ↦ f (x + t • v) - f x - t * ⟪gradient f x, v⟫_ℝ - t ^ 2 * (μ / 2) * ‖v‖ ^ 2
  let φ' : ℝ → ℝ := fun t ↦ ⟪gradient f (x + t • v) - gradient f x, v⟫_ℝ - t * μ * ‖v‖ ^ 2
  have hφ_d : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t ht ↦ by
    have hr : HasDerivAt (fun u : ℝ ↦ x + u • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add x
    have h1 := (hf_d (x + t • v) (hs.add_smul_sub_mem hx hy ht)).comp_hasDerivAt t hr
    have h2 : HasDerivAt (fun u : ℝ ↦ u * ⟪gradient f x, v⟫_ℝ) ⟪gradient f x, v⟫_ℝ t := by
      simpa using (hasDerivAt_id t).mul_const _
    have h3 := (((hasDerivAt_pow 2 t).mul_const (μ / 2)).mul_const (‖v‖ ^ 2)).congr_deriv
      (show 2 * t ^ (2 - 1) * (μ / 2) * ‖v‖ ^ 2 = t * μ * ‖v‖ ^ 2 by ring)
    exact (((h1.sub_const (f x)).sub h2).sub h3).congr_deriv (by dsimp [φ']; simp [inner_sub_left])
  have hφ'_d : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt φ' (⟪fderiv ℝ (gradient f) (x + t • v) v, v⟫_ℝ - μ * ‖v‖ ^ 2) t := fun t ht ↦ by
    have hr : HasDerivAt (fun u : ℝ ↦ x + u • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add x
    have hg_t := (hg_d _ (hs.add_smul_sub_mem hx hy ht)).hasFDerivAt.comp_hasDerivAt t hr
    exact (((hg_t.sub_const (gradient f x)).inner ℝ (hasDerivAt_const t v)).sub
      (((hasDerivAt_id t).mul_const μ).mul_const (‖v‖ ^ 2))).congr_deriv (by simp [v])
  have hφ'_mono : MonotoneOn φ' (Set.Icc 0 1) := monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    (fun t ht ↦ (hφ'_d t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hφ'_d t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    fun t ht ↦ by
      rw [(hφ'_d t (interior_subset ht)).deriv]
      linarith [hHess (x + t • v) (hs.add_smul_sub_mem hx hy (interior_subset ht)) v]
  have hφ_mono : MonotoneOn φ (Set.Icc 0 1) := monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    (fun t ht ↦ (hφ_d t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hφ_d t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    fun t ht ↦ by
      rw [(hφ_d t (interior_subset ht)).deriv]
      simpa [φ'] using hφ'_mono (Set.left_mem_Icc.mpr zero_le_one)
        (interior_subset ht) (interior_subset ht).1
  have h01 := hφ_mono (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    zero_le_one
  simp only [φ, zero_smul, add_zero, sub_self, zero_mul, zero_pow two_ne_zero, one_smul, one_mul,
    one_pow, v, add_sub_cancel] at h01
  linarith

/-- Two-sided Hessian bounds `μ ‖w‖² ≤ ⟪∇² f(x) w, w⟫_ℝ ≤ L ‖w‖²` (`0 ≤ μ ≤ L`) on convex `s`
imply `StrongConvexOn s μ f` and `HasLipschitzGradOn s L f (gradient f)`. -/
theorem strongConvexOn_and_hasLipschitzGradOn_of_hessian_bounds [CompleteSpace E] {s : Set E}
    {f : E → ℝ} {μ L : ℝ} (hs : Convex ℝ s) (hC2 : ∀ x ∈ s, ContDiffAt ℝ 2 f x) (hμ : 0 ≤ μ)
    (hμL : μ ≤ L)
    (hHess : ∀ x ∈ s, ∀ w : E,
      μ * ‖w‖ ^ 2 ≤ ⟪fderiv ℝ (gradient f) x w, w⟫_ℝ ∧
        ⟪fderiv ℝ (gradient f) x w, w⟫_ℝ ≤ L * ‖w‖ ^ 2) :
    StrongConvexOn s μ f ∧ HasLipschitzGradOn s L f (gradient f) := by
  have hL : 0 ≤ L := hμ.trans hμL
  have hg_d : ∀ x ∈ s, DifferentiableAt ℝ (gradient f) x :=
    fun x hx ↦ ((hC2 x hx).gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
  refine ⟨⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩, hL,
    hasGradOn_gradient_of_differentiableAt fun x hx ↦ (hC2 x hx).differentiableAt (by norm_num),
    fun x hx y hy ↦ ?_⟩
  · set m := a • x + b • y; have hm : m ∈ s := hs hx hy ha hb hab
    have hxm : x - m = b • (x - y) := by
      dsimp [m]; rw [show a = 1 - b by linarith, sub_smul, one_smul, smul_sub]; abel
    have hym : y - m = -(a • (x - y)) := by
      dsimp [m]; rw [show b = 1 - a by linarith, sub_smul, one_smul, smul_sub]; abel
    have hlow : ∀ z ∈ s, f m + ⟪gradient f m, z - m⟫_ℝ + (μ / 2) * ‖z - m‖ ^ 2 ≤ f z :=
      fun z hz ↦ quad_lower_of_hessian_lower hs hC2 (fun p hp w ↦ (hHess p hp w).1) hm hz
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left (hlow x hx) ha)
      (mul_le_mul_of_nonneg_left (hlow y hy) hb)
    have hnxm : ‖x - m‖ ^ 2 = b ^ 2 * ‖x - y‖ ^ 2 := by
      rw [hxm, norm_smul, Real.norm_of_nonneg hb, mul_pow]
    have hnym : ‖y - m‖ ^ 2 = a ^ 2 * ‖x - y‖ ^ 2 := by
      rw [hym, norm_neg, norm_smul, Real.norm_of_nonneg ha, mul_pow]
    have hin : a * ⟪gradient f m, x - m⟫_ℝ + b * ⟪gradient f m, y - m⟫_ℝ = 0 := by
      rw [hxm, hym, inner_neg_right, real_inner_smul_right, real_inner_smul_right]; ring
    rw [hnxm, hnym] at hcomb
    have halg : a * (f m + ⟪gradient f m, x - m⟫_ℝ + μ / 2 * (b ^ 2 * ‖x - y‖ ^ 2)) +
        b * (f m + ⟪gradient f m, y - m⟫_ℝ + μ / 2 * (a ^ 2 * ‖x - y‖ ^ 2)) =
        (a + b) * f m + (a * ⟪gradient f m, x - m⟫_ℝ + b * ⟪gradient f m, y - m⟫_ℝ) +
          a * b * (a + b) * (μ / 2 * ‖x - y‖ ^ 2) := by ring
    rw [halg, hab, one_mul, mul_one, hin, add_zero] at hcomb; simp only [smul_eq_mul]; linarith
  · have hH_n : ∀ z ∈ s, ‖fderiv ℝ (gradient f) z‖ ≤ L := fun z hz ↦
      norm_le_of_isSymmetric_abs_inner_le (isSymmetric_fderiv_gradient (hC2 z hz)) hL fun w ↦
        abs_le.mpr ⟨by nlinarith [(hHess z hz w).1, sq_nonneg ‖w‖], (hHess z hz w).2⟩
    exact Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := gradient f) hg_d hH_n hs hy hx

/-- Tangent paraboloid lower bound `f x + ⟪g x, y - x⟫_ℝ + (μ / 2) * ‖y - x‖ ^ 2 ≤ f y` on `s`. -/
theorem strongConvexOn_quad_lower_bound {s : Set E} {μ : ℝ} {f : E → ℝ} {g : E → E}
    (hconv : StrongConvexOn s μ f) (hg : HasGradOn s f g) {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    f x + ⟪g x, y - x⟫_ℝ + (μ / 2) * ‖y - x‖ ^ 2 ≤ f y := by
  simpa using hconv.add_add_le_of_hasFDerivWithinAt hx hy (hg x hx).hasFDerivWithinAt

/-- Strong monotonicity `μ * ‖x - y‖ ^ 2 ≤ ⟪g x - g y, x - y⟫_ℝ` on `s`. -/
theorem mul_norm_sq_le_inner_grad_sub_on {s : Set E} {μ : ℝ} {f : E → ℝ} {g : E → E}
    (hconv : StrongConvexOn s μ f) (hg : HasGradOn s f g) {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    μ * ‖x - y‖ ^ 2 ≤ ⟪g x - g y, x - y⟫_ℝ := by
  have h1 := strongConvexOn_quad_lower_bound hconv hg hx hy
  have h2 := strongConvexOn_quad_lower_bound hconv hg hy hx; rw [norm_sub_rev y x] at h1
  have hin : ⟪g x, y - x⟫_ℝ + ⟪g y, x - y⟫_ℝ = -⟪g x - g y, x - y⟫_ℝ := by
    rw [show y - x = -(x - y) by abel, inner_neg_right, inner_sub_left]; ring
  linarith

/-- Strong gradient-difference lower bound `μ * ‖x - y‖ ≤ ‖g x - g y‖` on `s`. -/
theorem mul_norm_le_norm_grad_sub_on {s : Set E} {μ : ℝ} {f : E → ℝ} {g : E → E}
    (hconv : StrongConvexOn s μ f) (hg : HasGradOn s f g) {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    μ * ‖x - y‖ ≤ ‖g x - g y‖ := by
  by_cases hxy : x = y
  · simp [hxy]
  · have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have hm := mul_norm_sq_le_inner_grad_sub_on hconv hg hx hy
    nlinarith [real_inner_le_norm (g x - g y) (x - y)]

/-- Converse Hessian sandwich on open `U`: $C^2$, `μ`-strong convexity, and `L`-smoothness imply
`μ ‖w‖² ≤ ⟪∇² f(x) w, w⟫_ℝ ≤ L ‖w‖²` on `U`. -/
theorem hessian_bounds_of_strongConvexOn_and_hasLipschitzGradOn [CompleteSpace E] {U : Set E}
    {f : E → ℝ} {μ L : ℝ} (hU : IsOpen U) (hC2 : ∀ x ∈ U, ContDiffAt ℝ 2 f x)
    (hconv : StrongConvexOn U μ f) (hlip : HasLipschitzGradOn U L f (gradient f)) :
    ∀ x ∈ U, ∀ w : E,
      μ * ‖w‖ ^ 2 ≤ ⟪fderiv ℝ (gradient f) x w, w⟫_ℝ ∧
        ⟪fderiv ℝ (gradient f) x w, w⟫_ℝ ≤ L * ‖w‖ ^ 2 := by
  intro x hx w; let q : ℝ → ℝ := fun t ↦ ⟪gradient f (x + t • w), w⟫_ℝ
  have hr : HasDerivAt (fun t : ℝ ↦ x + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x
  have hg_d :=
    (((hC2 x hx).gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  have hq_d : HasDerivAt q ⟪fderiv ℝ (gradient f) x w, w⟫_ℝ 0 :=
    ((hg_d.comp_hasDerivAt_of_eq 0 hr (by simp)).inner ℝ
      (hasDerivAt_const 0 w)).congr_deriv (by simp)
  have htend := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hq_d.hasDerivWithinAt
  have hmem_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ x + t • w ∈ U := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))
      (hr.continuousAt.preimage_mem_nhds (by simpa using hU.mem_nhds hx))] with t ht hxt
    exact ⟨ht, hxt⟩
  refine ⟨ge_of_tendsto htend (hmem_ev.mono fun t ⟨ht, hxt⟩ ↦ ?_),
    le_of_tendsto htend (hmem_ev.mono fun t ⟨ht, hxt⟩ ↦ ?_)⟩
  · simp only [slope_def_field, q, sub_zero, zero_smul, add_zero, ← inner_sub_left]
    rw [le_div_iff₀ ht]
    have hm := mul_norm_sq_le_inner_grad_sub_on hconv hlip.2.1 hxt hx
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le, mul_pow,
      real_inner_smul_right] at hm
    exact le_of_mul_le_mul_left (by linarith : t * (μ * ‖w‖ ^ 2 * t) ≤ _) ht
  · simp only [slope_def_field, q, sub_zero, zero_smul, add_zero, ← inner_sub_left]
    rw [div_le_iff₀ ht]
    have hl := hlip.2.2 (x + t • w) hxt x hx
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le] at hl
    exact (real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_right hl (norm_nonneg w)).trans_eq (by ring))

/-- Near any `μ`-nondegenerate local minimizer `θ_star` of $C^2$ `f`, there exists a closed ball
on which `f` is `(μ / 2)`-strongly convex and `L`-smooth (`μ / 2 ≤ L`). -/
theorem exists_closedBall_strongConvexOn_of_isNondegenerateLocalMin [CompleteSpace E] {f : E → ℝ}
    {θ_star : E} {μ : ℝ} (hf : ContDiffAt ℝ 2 f θ_star)
    (hmin : IsNondegenerateLocalMin f (fderiv ℝ (gradient f) θ_star) θ_star μ) :
    ∃ (r L : ℝ), 0 < r ∧ μ / 2 ≤ L ∧ StrongConvexOn (Metric.closedBall θ_star r) (μ / 2) f ∧
      HasLipschitzGradOn (Metric.closedBall θ_star r) L f (gradient f) := by
  set H₀ := fderiv ℝ (gradient f) θ_star
  have hH_ev : ∀ᶠ x in 𝓝 θ_star, ‖fderiv ℝ (gradient f) x - H₀‖ ≤ μ / 2 :=
    ((hf.continuousAt_fderiv_gradient le_rfl).eventually (Metric.closedBall_mem_nhds H₀
      (half_pos hmin.mu_pos))).mono fun x hx ↦ by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hx
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp ((hf.eventually (by simp)).and hH_ev)
  let r := δ / 2; let L := ‖H₀‖ + μ / 2
  have hsub := Metric.closedBall_subset_ball (half_lt_self hδ) (x := θ_star)
  have hHL : μ / 2 ≤ L := by dsimp [L]; linarith [norm_nonneg H₀]
  have hboth := strongConvexOn_and_hasLipschitzGradOn_of_hessian_bounds
    (convex_closedBall θ_star r) (fun x hx ↦ (hball (hsub hx)).1) (half_pos hmin.mu_pos).le hHL
    fun x hx w ↦ by
      set Δ := fderiv ℝ (gradient f) x - H₀
      have hΔw : |⟪Δ w, w⟫_ℝ| ≤ (μ / 2) * ‖w‖ ^ 2 :=
        (abs_real_inner_le_norm _ _).trans <| (mul_le_mul_of_nonneg_right ((Δ.le_opNorm w).trans
          (mul_le_mul_of_nonneg_right (hball (hsub hx)).2 (norm_nonneg w)))
          (norm_nonneg w)).trans_eq (by ring)
      have hH₀w : ⟪H₀ w, w⟫_ℝ ≤ ‖H₀‖ * ‖w‖ ^ 2 := (real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_right (H₀.le_opNorm w) (norm_nonneg w)).trans_eq (by ring))
      rw [show fderiv ℝ (gradient f) x w = H₀ w + Δ w by simp [Δ], inner_add_left]
      exact ⟨by linarith [hmin.coercive w, abs_le.mp hΔw], by dsimp [L]; linarith [abs_le.mp hΔw]⟩
  exact ⟨r, L, half_pos hδ, hHL, hboth.1, hboth.2⟩

/-- Sharp subset-intrinsic PL inequality: for `StrongConvexOn s μ f` (`0 < μ`) and
`HasGradOn s f g`, `2 * μ * (f x - f y) ≤ ‖g x‖ ^ 2` for all `x, y ∈ s`. -/
theorem two_mul_sub_le_norm_grad_sq_of_strongConvexOn {s : Set E} {μ : ℝ} {f : E → ℝ} {g : E → E}
    (hμ : 0 < μ) (hconv : StrongConvexOn s μ f) (hg : HasGradOn s f g) {x y : E} (hx : x ∈ s)
    (hy : y ∈ s) : 2 * μ * (f x - f y) ≤ ‖g x‖ ^ 2 := by
  have hlow := strongConvexOn_quad_lower_bound hconv hg hx hy
  rw [show y - x = -(x - y) by abel, inner_neg_right, norm_neg] at hlow
  nlinarith [sq_nonneg (‖g x‖ - μ * ‖x - y‖),
    mul_le_mul_of_nonneg_left (real_inner_le_norm (g x) (x - y)) hμ.le]

/-- Sharp local Polyak–Łojasiewicz (PL) inequality on `s` around a minimizer `x_star ∈ s`. -/
theorem polyak_lojasiewicz_of_strongConvexOn_on {s : Set E} {μ : ℝ} {f : E → ℝ} {g : E → E}
    (hμ : 0 < μ) (hconv : StrongConvexOn s μ f) (hg : HasGradOn s f g) {x_star : E}
    (hx_star : x_star ∈ s) (hmin : IsMinOn f s x_star) {x : E} (hx : x ∈ s) :
    0 ≤ f x - f x_star ∧ 2 * μ * (f x - f x_star) ≤ ‖g x‖ ^ 2 :=
  ⟨sub_nonneg.mpr (hmin hx), two_mul_sub_le_norm_grad_sq_of_strongConvexOn hμ hconv hg hx hx_star⟩

end LocalRegularity

/-! ### 2. Perturbation Regularity Transfer and Unique Interior Minimizer -/

/-- Transferred smoothness constant `L_D + b`. -/
def transferredSmoothness (L_D b : ℝ) : ℝ := L_D + b
lemma transferredSmoothness_def (L_D b : ℝ) : transferredSmoothness L_D b = L_D + b := rfl

/-- Transferred strong-convexity modulus `μ_D - b`. -/
def transferredStrongConvexity (μ_D b : ℝ) : ℝ := μ_D - b
lemma transferredStrongConvexity_def (μ_D b : ℝ) :
    transferredStrongConvexity μ_D b = μ_D - b := rfl

section RegularityTransfer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Smoothness transfer: `HasLipschitzGradOn s L_D E_D g_D` and `b`-Lipschitz gradient deviation
imply `HasLipschitzGradOn s (L_D + b) E_tilde g_tilde`. -/
theorem hasLipschitzGradOn_of_perturbation {s : Set E} {L_D b : ℝ} {E_D E_tilde : E → ℝ}
    {g_D g_tilde : E → E} (hLip : HasLipschitzGradOn s L_D E_D g_D)
    (hg : HasGradOn s E_tilde g_tilde) (hb : 0 ≤ b)
    (hdiff : ∀ x ∈ s, ∀ y ∈ s, ‖(g_tilde x - g_D x) - (g_tilde y - g_D y)‖ ≤ b * ‖x - y‖) :
    HasLipschitzGradOn s (L_D + b) E_tilde g_tilde := by
  refine ⟨add_nonneg hLip.1 hb, hg, fun x hx y hy ↦ ?_⟩
  rw [show g_tilde x - g_tilde y =
    (g_D x - g_D y) + ((g_tilde x - g_D x) - (g_tilde y - g_D y)) by abel]
  exact (norm_add_le _ _).trans (by linarith [hLip.2.2 x hx y hy, hdiff x hx y hy])

/-- Weyl Hessian perturbation transfer on convex `s` under `0 ≤ b ≤ μ_D / 2`. -/
theorem strongConvexOn_of_hessian_perturbation [CompleteSpace E] {s : Set E}
    {E_D E_tilde : E → ℝ} {μ_D L_D b : ℝ} (hs : Convex ℝ s)
    (hC2 : ∀ x ∈ s, ContDiffAt ℝ 2 E_D x ∧ ContDiffAt ℝ 2 E_tilde x)
    (hμ : 0 < μ_D) (hμL : μ_D ≤ L_D)
    (hHess_D : ∀ x ∈ s, ∀ w : E,
      μ_D * ‖w‖ ^ 2 ≤ ⟪fderiv ℝ (gradient E_D) x w, w⟫_ℝ ∧
        ⟪fderiv ℝ (gradient E_D) x w, w⟫_ℝ ≤ L_D * ‖w‖ ^ 2)
    (hb_nonneg : 0 ≤ b) (hb_le : b ≤ μ_D / 2)
    (hHess_diff : ∀ x ∈ s, ‖fderiv ℝ (gradient E_tilde) x - fderiv ℝ (gradient E_D) x‖ ≤ b) :
    (μ_D / 2 ≤ μ_D - b ∧ 0 < μ_D - b) ∧
      (∀ x ∈ s, ∀ w : E,
        (μ_D - b) * ‖w‖ ^ 2 ≤ ⟪fderiv ℝ (gradient E_tilde) x w, w⟫_ℝ ∧
          ⟪fderiv ℝ (gradient E_tilde) x w, w⟫_ℝ ≤ (L_D + b) * ‖w‖ ^ 2) ∧
      StrongConvexOn s (μ_D - b) E_tilde ∧
      HasLipschitzGradOn s (L_D + b) E_tilde (gradient E_tilde) := by
  have hμ_pos : 0 < μ_D - b := by linarith
  have hHess_t : ∀ x ∈ s, ∀ w : E,
      (μ_D - b) * ‖w‖ ^ 2 ≤ ⟪fderiv ℝ (gradient E_tilde) x w, w⟫_ℝ ∧
        ⟪fderiv ℝ (gradient E_tilde) x w, w⟫_ℝ ≤ (L_D + b) * ‖w‖ ^ 2 := fun x hx w ↦ by
    set Δ := fderiv ℝ (gradient E_tilde) x - fderiv ℝ (gradient E_D) x
    have hΔw : |⟪Δ w, w⟫_ℝ| ≤ b * ‖w‖ ^ 2 := (abs_real_inner_le_norm _ _).trans <|
      (mul_le_mul_of_nonneg_right ((Δ.le_opNorm w).trans
        (mul_le_mul_of_nonneg_right (hHess_diff x hx) (norm_nonneg w)))
        (norm_nonneg w)).trans_eq (by ring)
    rw [show fderiv ℝ (gradient E_tilde) x w = fderiv ℝ (gradient E_D) x w + Δ w by simp [Δ],
      inner_add_left]
    exact ⟨by linarith [(hHess_D x hx w).1, abs_le.mp hΔw],
      by linarith [(hHess_D x hx w).2, abs_le.mp hΔw]⟩
  have hboth := strongConvexOn_and_hasLipschitzGradOn_of_hessian_bounds hs
    (fun x hx ↦ (hC2 x hx).2) hμ_pos.le (by linarith) hHess_t
  exact ⟨⟨by linarith, hμ_pos⟩, hHess_t, hboth.1, hboth.2⟩

/-- Existence, uniqueness, strict interiority, displacement bound `≤ a / μ_new`, and stationarity
`g_tilde θ_new = 0` of the perturbed minimizer on `N_D`. -/
theorem existsUnique_perturbed_minimizer_interior [FiniteDimensional ℝ E] {N_D : Set E}
    {E_tilde : E → ℝ} {g_tilde : E → E} {θ_star : E} {r_D μ_new a : ℝ}
    (hball : Metric.ball θ_star r_D ⊆ N_D) (hμ : 0 < μ_new)
    (hconv : StrongConvexOn N_D μ_new E_tilde) (hg : HasGradOn N_D E_tilde g_tilde)
    (ha : ‖g_tilde θ_star‖ ≤ a) (hlt : a / μ_new < r_D) :
    (∃! θ_new, θ_new ∈ N_D ∧ IsMinOn E_tilde N_D θ_new) ∧
      ∀ θ_new ∈ N_D, IsMinOn E_tilde N_D θ_new →
        θ_new ∈ Metric.ball θ_star r_D ∧ ‖θ_new - θ_star‖ ≤ a / μ_new ∧ g_tilde θ_new = 0 := by
  have ha₀ : 0 ≤ a := (norm_nonneg _).trans ha
  have hdiv₀ : 0 ≤ a / μ_new := div_nonneg ha₀ hμ.le
  set r' := (a / μ_new + r_D) / 2
  have hr'_gt : a / μ_new < r' := by dsimp [r']; linarith
  have hr'_lt : r' < r_D := by dsimp [r']; linarith
  let K : Set E := Metric.closedBall θ_star r'
  have hK_N : K ⊆ N_D := (Metric.closedBall_subset_ball hr'_lt).trans hball
  have hθ_star_K : θ_star ∈ K := Metric.mem_closedBall_self (by linarith [hdiv₀.trans_lt hr'_gt])
  obtain ⟨θ_new, hθ_new_K, hmin_K⟩ := (isCompact_closedBall θ_star r').exists_isMinOn
    ⟨θ_star, hθ_star_K⟩ (fun x hx ↦ (hg x (hK_N hx)).continuousAt.continuousWithinAt)
  have hθ_new_N : θ_new ∈ N_D := hK_N hθ_new_K
  have hdir : 0 ≤ ⟪g_tilde θ_new, θ_star - θ_new⟫_ℝ := by
    let φ : ℝ → ℝ := fun t ↦ E_tilde (θ_new + t • (θ_star - θ_new))
    have hr : HasDerivAt (fun t : ℝ ↦ θ_new + t • (θ_star - θ_new)) (θ_star - θ_new) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (θ_star - θ_new)).const_add θ_new
    refine ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
      ((hg θ_new hθ_new_N).comp_hasDerivAt_of_eq 0 hr (by simp) :
        HasDerivAt φ ⟪g_tilde θ_new, θ_star - θ_new⟫_ℝ 0).hasDerivWithinAt)
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ ?_)
    have hseg := (convex_closedBall θ_star r').add_smul_sub_mem hθ_new_K hθ_star_K
      (Ioo_subset_Icc_self ht)
    have hmin_t : E_tilde θ_new ≤ E_tilde (θ_new + t • (θ_star - θ_new)) := hmin_K hseg
    simp only [slope_def_field, sub_zero]
    exact div_nonneg (sub_nonneg.mpr (by simpa [φ] using hmin_t)) ht.1.le
  have hdisp : ‖θ_new - θ_star‖ ≤ a / μ_new := by
    have hm := mul_norm_sq_le_inner_grad_sub_on hconv hg (hK_N hθ_star_K) hθ_new_N
    rw [inner_sub_left, norm_sub_rev θ_star θ_new] at hm
    have hcs : ⟪g_tilde θ_star, θ_star - θ_new⟫_ℝ ≤ a * ‖θ_new - θ_star‖ := by
      rw [norm_sub_rev θ_new θ_star]
      exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
    by_cases h0 : ‖θ_new - θ_star‖ = 0
    · rw [h0]; exact hdiv₀
    · have hn_pos : 0 < ‖θ_new - θ_star‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      exact (le_div_iff₀' hμ).mpr (by nlinarith)
  have hθ_new_ball' : θ_new ∈ Metric.ball θ_star r' := by
    rw [Metric.mem_ball, dist_eq_norm]; exact hdisp.trans_lt hr'_gt
  have hcrit : g_tilde θ_new = 0 := isLocalMin_eq_zero_of_hasFDerivAt_innerSL
    (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hθ_new_ball') fun y hy ↦
      hmin_K (Metric.ball_subset_closedBall hy)) (hg θ_new hθ_new_N)
  have hquad : ∀ y ∈ N_D, E_tilde θ_new + (μ_new / 2) * ‖y - θ_new‖ ^ 2 ≤ E_tilde y := fun y hy ↦ by
    have h := strongConvexOn_quad_lower_bound hconv hg hθ_new_N hy
    rwa [hcrit, inner_zero_left, add_zero] at h
  have hmin_N : IsMinOn E_tilde N_D θ_new := fun y hy ↦ by
    have hpos : 0 ≤ (μ_new / 2) * ‖y - θ_new‖ ^ 2 := by positivity
    change E_tilde θ_new ≤ E_tilde y; linarith [hquad y hy]
  have huniq : ∀ y, y ∈ N_D ∧ IsMinOn E_tilde N_D y → y = θ_new := by
    rintro y ⟨hy_N, hy_min⟩; have h1 : E_tilde y ≤ E_tilde θ_new := hy_min hθ_new_N
    have h2 := hquad y hy_N; have hsq0 : ‖y - θ_new‖ ^ 2 ≤ 0 := by nlinarith [half_pos hμ]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))))
  refine ⟨⟨θ_new, ⟨hθ_new_N, hmin_N⟩, huniq⟩, fun y hy_N hy_min ↦ ?_⟩
  rcases huniq y ⟨hy_N, hy_min⟩ with rfl
  exact ⟨Metric.ball_subset_ball hr'_lt.le hθ_new_ball', hdisp, hcrit⟩

end RegularityTransfer

/-! ### 3. Gradient-Descent Trajectory, Non-Circular Contraction, and Abstract Basin Preservation -/

section GradientDescent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Single Euclidean gradient-descent update `θ - η • g θ`. -/
def gradStep (g : E → E) (η : ℝ) (θ : E) : E := θ - η • g θ
lemma gradStep_def (g : E → E) (η : ℝ) (θ : E) : gradStep g η θ = θ - η • g θ := rfl

/-- `k`-step gradient-descent trajectory `(gradStep g η)^[k] θ₀`. -/
def gradTrajectory (g : E → E) (η : ℝ) (θ₀ : E) (k : ℕ) : E := (gradStep g η)^[k] θ₀
lemma gradTrajectory_def (g : E → E) (η : ℝ) (θ₀ : E) (k : ℕ) :
    gradTrajectory g η θ₀ k = (gradStep g η)^[k] θ₀ := rfl
@[simp] lemma gradTrajectory_zero (g : E → E) (η : ℝ) (θ₀ : E) :
    gradTrajectory g η θ₀ 0 = θ₀ := rfl
@[simp] lemma gradTrajectory_succ (g : E → E) (η : ℝ) (θ₀ : E) (k : ℕ) :
    gradTrajectory g η θ₀ (k + 1) = gradStep g η (gradTrajectory g η θ₀ k) :=
  Function.iterate_succ_apply' (gradStep g η) k θ₀

/-- One-step descent inequality on convex `s`. -/
theorem descent_lemma_step {s : Set E} {L η : ℝ} {f : E → ℝ} {g : E → E}
    (hs : Convex ℝ s) (hLip : HasLipschitzGradOn s L f g) {θ : E} (hθ : θ ∈ s)
    (hstep : gradStep g η θ ∈ s) :
    f (gradStep g η θ) ≤ f θ - η * (1 - L * η / 2) * ‖g θ‖ ^ 2 := by
  have h := hLip.apply_le_add_inner_add_div_norm_sq hs hθ hstep
  rw [show gradStep g η θ - θ = -(η • g θ) by simp [gradStep], inner_neg_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq, norm_neg, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs] at h; linarith

/-- Half-step sufficient-decrease bound for `0 < L` and `η ∈ (0, 1 / L]`. -/
theorem descent_lemma_half_step {s : Set E} {L η : ℝ} {f : E → ℝ} {g : E → E}
    (hs : Convex ℝ s) (hLip : HasLipschitzGradOn s L f g) (hL : 0 < L)
    (hη : η ∈ Set.Ioc 0 (1 / L)) {θ : E} (hθ : θ ∈ s) (hstep : gradStep g η θ ∈ s) :
    f (gradStep g η θ) ≤ f θ - (η / 2) * ‖g θ‖ ^ 2 := by
  have h1 := descent_lemma_step hs hLip hθ hstep
  have hLη : L * η ≤ 1 := by have := (le_div_iff₀' hL).mp hη.2; linarith
  have hcoeff : η / 2 ≤ η * (1 - L * η / 2) := by nlinarith [hη.1]
  nlinarith [sq_nonneg ‖g θ‖]

/-- One-step PL geometric energy contraction with contraction factor `1 - η * μ ∈ [0, 1)`. -/
theorem one_step_pl_energy_contraction {s : Set E} {μ L η : ℝ} {f : E → ℝ} {g : E → E}
    (hconv : StrongConvexOn s μ f) (hLip : HasLipschitzGradOn s L f g) (hμ : 0 < μ)
    (hμL : μ ≤ L) (hη : η ∈ Set.Ioc 0 (1 / L)) {θ_star θ : E} (hθ_star : θ_star ∈ s)
    (hθ : θ ∈ s) (hstep : gradStep g η θ ∈ s) :
    (0 ≤ 1 - η * μ ∧ 1 - η * μ < 1) ∧
      f (gradStep g η θ) - f θ_star ≤ (1 - η * μ) * (f θ - f θ_star) := by
  have hL : 0 < L := hμ.trans_le hμL
  have hημ_le : η * μ ≤ 1 :=
    (mul_le_mul_of_nonneg_left hμL hη.1.le).trans ((le_div_iff₀ hL).mp hη.2)
  have hημ_pos : 0 < η * μ := mul_pos hη.1 hμ
  have hhalf := descent_lemma_half_step hconv.1 hLip hL hη hθ hstep
  have hpl := two_mul_sub_le_norm_grad_sq_of_strongConvexOn hμ hconv hLip.2.1 hθ hθ_star
  exact ⟨⟨by linarith, by linarith⟩, by nlinarith [hη.1]⟩

/-- Non-circular Euclidean iterate contraction on convex `N_D`:
`‖gradStep (gradient E_tilde) η θ - θ_new‖ ≤ (1 - η * μ_new) * ‖θ - θ_new‖`. -/
theorem norm_gradStep_sub_le [CompleteSpace E] {N_D : Set E} {E_tilde : E → ℝ} {θ_new : E}
    {μ_new L_new η : ℝ} (hN : Convex ℝ N_D) (hC2 : ∀ x ∈ N_D, ContDiffAt ℝ 2 E_tilde x)
    (hμ : 0 < μ_new) (hμL : μ_new ≤ L_new)
    (hHess : ∀ x ∈ N_D, ∀ w : E,
      μ_new * ‖w‖ ^ 2 ≤ ⟪fderiv ℝ (gradient E_tilde) x w, w⟫_ℝ ∧
        ⟪fderiv ℝ (gradient E_tilde) x w, w⟫_ℝ ≤ L_new * ‖w‖ ^ 2)
    (hθ_new : θ_new ∈ N_D) (hcrit : gradient E_tilde θ_new = 0)
    (hη : η ∈ Set.Ioc 0 (1 / L_new)) {θ : E} (hθ : θ ∈ N_D) :
    ‖gradStep (gradient E_tilde) η θ - θ_new‖ ≤ (1 - η * μ_new) * ‖θ - θ_new‖ := by
  let Φ : E → E := gradStep (gradient E_tilde) η
  have hL : 0 < L_new := hμ.trans_le hμL
  have hηL : η * L_new ≤ 1 := (le_div_iff₀ hL).mp hη.2
  have hc₀ : 0 ≤ 1 - η * μ_new := sub_nonneg.mpr ((mul_le_mul_of_nonneg_left hμL hη.1.le).trans hηL)
  have hΦ_d : ∀ x ∈ N_D,
      HasFDerivAt Φ (ContinuousLinearMap.id ℝ E - η • fderiv ℝ (gradient E_tilde) x) x :=
    fun x hx ↦ (hasFDerivAt_id x).sub ((((hC2 x hx).gradient_right (m := 1)
      le_rfl).differentiableAt one_ne_zero).hasFDerivAt.const_smul η)
  have hΦ_norm : ∀ x ∈ N_D, ‖fderiv ℝ Φ x‖ ≤ 1 - η * μ_new := fun x hx ↦ by
    rw [(hΦ_d x hx).fderiv]
    refine norm_le_of_isSymmetric_abs_inner_le (fun u v ↦ ?_) hc₀ fun w ↦ ?_
    · simp only [sub_apply, ContinuousLinearMap.id_apply, smul_apply, inner_sub_left,
        inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        isSymmetric_fderiv_gradient (hC2 x hx) u v]
    · simp only [sub_apply, ContinuousLinearMap.id_apply, smul_apply, inner_sub_left,
        real_inner_self_eq_norm_sq, real_inner_smul_left]
      obtain ⟨hlow, hupp⟩ := hHess x hx w
      have h0 : 0 ≤ (1 - η * L_new) * ‖w‖ ^ 2 := mul_nonneg (sub_nonneg.mpr hηL) (sq_nonneg _)
      exact abs_le.mpr ⟨by nlinarith [hη.1, sq_nonneg ‖w‖], by nlinarith [hη.1]⟩
  have hfix : Φ θ_new = θ_new := by simp [Φ, gradStep, hcrit]
  simpa [hfix] using Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := Φ)
    (fun x hx ↦ (hΦ_d x hx).differentiableAt) hΦ_norm hN hθ_new hθ

/-- `T`-step closed-ball invariance, Euclidean iterate contraction, and geometric energy
contraction on `N_D`. -/
theorem gradTrajectory_mem_closedBall_and_convergence [CompleteSpace E] {N_D : Set E}
    {E_tilde : E → ℝ} {θ_new θ₀ : E} {μ_new L_new η : ℝ} (hN : Convex ℝ N_D)
    (hC2 : ∀ x ∈ N_D, ContDiffAt ℝ 2 E_tilde x) (hμ : 0 < μ_new) (hμL : μ_new ≤ L_new)
    (hHess : ∀ x ∈ N_D, ∀ w : E,
      μ_new * ‖w‖ ^ 2 ≤ ⟪fderiv ℝ (gradient E_tilde) x w, w⟫_ℝ ∧
        ⟪fderiv ℝ (gradient E_tilde) x w, w⟫_ℝ ≤ L_new * ‖w‖ ^ 2)
    (hcrit : gradient E_tilde θ_new = 0) (hη : η ∈ Set.Ioc 0 (1 / L_new))
    (hball₀ : Metric.closedBall θ_new ‖θ₀ - θ_new‖ ⊆ N_D) (T : ℕ) :
    gradTrajectory (gradient E_tilde) η θ₀ T ∈ Metric.closedBall θ_new ‖θ₀ - θ_new‖ ∧
      gradTrajectory (gradient E_tilde) η θ₀ T ∈ N_D ∧
      ‖gradTrajectory (gradient E_tilde) η θ₀ T - θ_new‖ ≤
        (1 - η * μ_new) ^ T * ‖θ₀ - θ_new‖ ∧
      E_tilde (gradTrajectory (gradient E_tilde) η θ₀ T) - E_tilde θ_new ≤
        (1 - η * μ_new) ^ T * (E_tilde θ₀ - E_tilde θ_new) := by
  have hθ_new : θ_new ∈ N_D := hball₀ (Metric.mem_closedBall_self (norm_nonneg _))
  obtain ⟨hconv, hLip⟩ :=
    strongConvexOn_and_hasLipschitzGradOn_of_hessian_bounds hN hC2 hμ.le hμL hHess
  have hc₀ : 0 ≤ 1 - η * μ_new := sub_nonneg.mpr
    ((mul_le_mul_of_nonneg_left hμL hη.1.le).trans ((le_div_iff₀ (hμ.trans_le hμL)).mp hη.2))
  have hc₁ : 1 - η * μ_new ≤ 1 := by linarith [mul_pos hη.1 hμ]
  induction T with
  | zero =>
    have hm : θ₀ ∈ Metric.closedBall θ_new ‖θ₀ - θ_new‖ := by
      rw [Metric.mem_closedBall, dist_eq_norm]
    exact ⟨hm, hball₀ hm, by simp, by simp⟩
  | succ k ih =>
    rcases ih with ⟨_, hk_N, hk_norm, hk_E⟩; set θ_k := gradTrajectory (gradient E_tilde) η θ₀ k
    have hstep_norm : ‖gradStep (gradient E_tilde) η θ_k - θ_new‖ ≤
        (1 - η * μ_new) ^ (k + 1) * ‖θ₀ - θ_new‖ :=
      ((norm_gradStep_sub_le hN hC2 hμ hμL hHess hθ_new hcrit hη hk_N).trans
        (mul_le_mul_of_nonneg_left hk_norm hc₀)).trans_eq (by rw [pow_succ', mul_assoc])
    have hstep_ball : gradStep (gradient E_tilde) η θ_k ∈ Metric.closedBall θ_new ‖θ₀ - θ_new‖ := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact hstep_norm.trans (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hc₀ hc₁))
    have hstep_N : gradStep (gradient E_tilde) η θ_k ∈ N_D := hball₀ hstep_ball
    have hstep_E : E_tilde (gradStep (gradient E_tilde) η θ_k) - E_tilde θ_new ≤
        (1 - η * μ_new) ^ (k + 1) * (E_tilde θ₀ - E_tilde θ_new) :=
      ((one_step_pl_energy_contraction hconv hLip hμ hμL hη hθ_new hk_N hstep_N).2.trans
        (mul_le_mul_of_nonneg_left hk_E hc₀)).trans_eq (by rw [pow_succ', mul_assoc])
    rw [gradTrajectory_succ]; exact ⟨hstep_ball, hstep_N, hstep_norm, hstep_E⟩

/-- Minimizer energy proximity bound:
`|E_tilde θ_new - E_D θ_star| ≤ δ + (L_D / 2) * (a / μ_new) ^ 2`. -/
theorem abs_perturbed_min_energy_sub_le {N_D : Set E} {L_D δ a μ_new : ℝ}
    {E_D E_tilde : E → ℝ} {g_D : E → E} {θ_star θ_new : E} (hN : Convex ℝ N_D)
    (hprox : |E_tilde θ_new - E_D θ_new| ≤ δ) (hLip_D : HasLipschitzGradOn N_D L_D E_D g_D)
    (hmin_D : IsMinOn E_D N_D θ_star) (hg_star : g_D θ_star = 0)
    (hθ_star : θ_star ∈ N_D) (hθ_new : θ_new ∈ N_D) (hdisp : ‖θ_new - θ_star‖ ≤ a / μ_new) :
    |E_tilde θ_new - E_D θ_star| ≤ δ + (L_D / 2) * (a / μ_new) ^ 2 := by
  have hupp := hLip_D.apply_le_add_inner_add_div_norm_sq hN hθ_star hθ_new
  rw [hg_star, inner_zero_left, add_zero] at hupp
  have hsq : ‖θ_new - θ_star‖ ^ 2 ≤ (a / μ_new) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdisp 2
  have habs_ii : |E_D θ_new - E_D θ_star| ≤ (L_D / 2) * (a / μ_new) ^ 2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (hmin_D hθ_new))]
    have hL₀ : 0 ≤ L_D / 2 := div_nonneg hLip_D.1 zero_le_two; nlinarith
  rw [show E_tilde θ_new - E_D θ_star =
    (E_tilde θ_new - E_D θ_new) + (E_D θ_new - E_D θ_star) by ring]
  exact (abs_add_le _ _).trans (add_le_add hprox habs_ii)

/-- Five-step basin-preservation and linear gradient-descent convergence theorem. -/
theorem basin_preservation_and_linear_convergence [FiniteDimensional ℝ E] {N_D : Set E}
    {E_D E_tilde : E → ℝ} {θ_star : E} {r_D μ_D L_D δ a b : ℝ} (hN : Convex ℝ N_D)
    (hC2 : ∀ x ∈ N_D, ContDiffAt ℝ 2 E_D x ∧ ContDiffAt ℝ 2 E_tilde x)
    (hμ_D : 0 < μ_D) (hμL_D : μ_D ≤ L_D)
    (hHess_D : ∀ x ∈ N_D, ∀ w : E,
      μ_D * ‖w‖ ^ 2 ≤ ⟪fderiv ℝ (gradient E_D) x w, w⟫_ℝ ∧
        ⟪fderiv ℝ (gradient E_D) x w, w⟫_ℝ ≤ L_D * ‖w‖ ^ 2)
    (hmin_D : IsMinOn E_D N_D θ_star) (hr_D : 0 < r_D) (hball_D : Metric.ball θ_star r_D ⊆ N_D)
    (hE_diff : ∀ x ∈ N_D, |E_tilde x - E_D x| ≤ δ)
    (hgrad_diff : ∀ x ∈ N_D, ‖gradient E_tilde x - gradient E_D x‖ ≤ a)
    (hHess_diff : ∀ x ∈ N_D, ‖fderiv ℝ (gradient E_tilde) x - fderiv ℝ (gradient E_D) x‖ ≤ b)
    (hb_le : b ≤ μ_D / 2) (ha_lt : a / (μ_D - b) < r_D) :
    (μ_D / 2 ≤ μ_D - b ∧ 0 < μ_D - b ∧ StrongConvexOn N_D (μ_D - b) E_tilde ∧
      HasLipschitzGradOn N_D (L_D + b) E_tilde (gradient E_tilde)) ∧
    (∃! θ_new, θ_new ∈ N_D ∧ IsMinOn E_tilde N_D θ_new) ∧
    ∀ θ_new ∈ N_D, IsMinOn E_tilde N_D θ_new →
      θ_new ∈ Metric.ball θ_star r_D ∧ ‖θ_new - θ_star‖ ≤ a / (μ_D - b) ∧
      gradient E_tilde θ_new = 0 ∧
      |E_tilde θ_new - E_D θ_star| ≤ δ + (L_D / 2) * (a / (μ_D - b)) ^ 2 ∧
      ∀ θ₀ : E, Metric.closedBall θ_new ‖θ₀ - θ_new‖ ⊆ N_D →
        ∀ η ∈ Set.Ioc 0 (1 / (L_D + b)), ∀ T : ℕ,
          gradTrajectory (gradient E_tilde) η θ₀ T ∈ Metric.closedBall θ_new ‖θ₀ - θ_new‖ ∧
          gradTrajectory (gradient E_tilde) η θ₀ T ∈ N_D ∧
          ‖gradTrajectory (gradient E_tilde) η θ₀ T - θ_new‖ ≤
            (1 - η * (μ_D - b)) ^ T * ‖θ₀ - θ_new‖ ∧
          E_tilde (gradTrajectory (gradient E_tilde) η θ₀ T) - E_tilde θ_new ≤
            (1 - η * (μ_D - b)) ^ T * (E_tilde θ₀ - E_tilde θ_new) := by
  have hθ_star_N : θ_star ∈ N_D := hball_D (Metric.mem_ball_self hr_D)
  have hb₀ : 0 ≤ b := (norm_nonneg _).trans (hHess_diff θ_star hθ_star_N)
  obtain ⟨⟨hμ_half, hμ_pos⟩, hHess_t, hconv_t, hLip_t⟩ :=
    strongConvexOn_of_hessian_perturbation hN hC2 hμ_D hμL_D hHess_D hb₀ hb_le hHess_diff
  have hLip_D := (strongConvexOn_and_hasLipschitzGradOn_of_hessian_bounds hN
    (fun x hx ↦ (hC2 x hx).1) hμ_D.le hμL_D hHess_D).2
  have hgD_zero : gradient E_D θ_star = 0 := gradient_eq_zero_of_isLocalMin
    (Filter.eventually_of_mem (Metric.ball_mem_nhds θ_star hr_D) fun y hy ↦ hmin_D (hball_D hy))
  obtain ⟨hexu, hprops⟩ := existsUnique_perturbed_minimizer_interior hball_D hμ_pos hconv_t
    hLip_t.2.1 (by simpa [hgD_zero] using hgrad_diff θ_star hθ_star_N) ha_lt
  refine ⟨⟨hμ_half, hμ_pos, hconv_t, hLip_t⟩, hexu, fun θ_new hθ_new_N hθ_new_min ↦ ?_⟩
  obtain ⟨hball_new, hdisp_new, hcrit_new⟩ := hprops θ_new hθ_new_N hθ_new_min
  exact ⟨hball_new, hdisp_new, hcrit_new,
    abs_perturbed_min_energy_sub_le hN (hE_diff θ_new hθ_new_N) hLip_D hmin_D hgD_zero hθ_star_N
      hθ_new_N hdisp_new,
    fun θ₀ hball₀ η hη T ↦ gradTrajectory_mem_closedBall_and_convergence hN
      (fun x hx ↦ (hC2 x hx).2) hμ_pos (by linarith) hHess_t hcrit_new hη hball₀ T⟩

end GradientDescent

/-! ### 4. Direct Quantum SE Basin Preservation, End-to-End Fidelity, and Two-Qubit Witness -/

/-- Jitter-expanded depth-$(D + 2)$ SE circuit energy restricted along `ι`. -/
noncomputable def seJitterSliceEnergy {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (H U_ent : NQuBitMatrix n) (D : ℕ) (θ_ref : LayerParams n)
    (φ_star : TwoLayerFlatParams n) (ι : E →L[ℝ] FlatSEParams n D) (x : E) : ℝ :=
  seEnergy H U_ent (D + 2)
    (jitterExpand θ_ref (unflattenTwoLayer φ_star).1 (unflattenTwoLayer φ_star).2
      (unflattenSEParams (ι x)))
lemma seJitterSliceEnergy_def {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (H U_ent : NQuBitMatrix n) (D : ℕ) (θ_ref : LayerParams n) (φ_star : TwoLayerFlatParams n)
    (ι : E →L[ℝ] FlatSEParams n D) (x : E) :
    seJitterSliceEnergy H U_ent D θ_ref φ_star ι x = seEnergy H U_ent (D + 2)
      (jitterExpand θ_ref (unflattenTwoLayer φ_star).1 (unflattenTwoLayer φ_star).2
        (unflattenSEParams (ι x))) := rfl

/-- Uniform Heisenberg energy-deviation bound `2 * ‖H‖ * ‖twoLayerGenerator D θ_ref φ_star‖`. -/
noncomputable def seEnergyDeviation {n : ℕ} (H : NQuBitMatrix n) (D : ℕ) (θ_ref : LayerParams n)
    (φ_star : TwoLayerFlatParams n) : ℝ := 2 * ‖H‖ * ‖twoLayerGenerator D θ_ref φ_star‖
lemma seEnergyDeviation_def {n : ℕ} (H : NQuBitMatrix n) (D : ℕ) (θ_ref : LayerParams n)
    (φ_star : TwoLayerFlatParams n) :
    seEnergyDeviation H D θ_ref φ_star = 2 * ‖H‖ * ‖twoLayerGenerator D θ_ref φ_star‖ := rfl

/-- Uniform Euclidean gradient-deviation bound along slice `ι`. -/
noncomputable def seGradDeviation {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (H : NQuBitMatrix n) (D : ℕ) (θ_ref : LayerParams n)
    (φ_star : TwoLayerFlatParams n) (ι : E →L[ℝ] FlatSEParams n D) : ℝ :=
  2 * ‖ι‖ * Real.sqrt (3 * n * D : ℝ) * ‖twoLayerGenerator D θ_ref φ_star‖ * ‖H‖
lemma seGradDeviation_def {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (H : NQuBitMatrix n) (D : ℕ) (θ_ref : LayerParams n) (φ_star : TwoLayerFlatParams n)
    (ι : E →L[ℝ] FlatSEParams n D) : seGradDeviation H D θ_ref φ_star ι =
      2 * ‖ι‖ * Real.sqrt (3 * n * D : ℝ) * ‖twoLayerGenerator D θ_ref φ_star‖ * ‖H‖ := rfl

/-- Uniform spectral Hessian-deviation bound along slice `ι`. -/
noncomputable def seHessDeviation {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (H : NQuBitMatrix n) (D : ℕ) (θ_ref : LayerParams n)
    (φ_star : TwoLayerFlatParams n) (ι : E →L[ℝ] FlatSEParams n D) : ℝ :=
  2 * ‖ι‖ ^ 2 * (3 * n * D : ℝ) * ‖twoLayerGenerator D θ_ref φ_star‖ * ‖H‖
lemma seHessDeviation_def {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (H : NQuBitMatrix n) (D : ℕ) (θ_ref : LayerParams n) (φ_star : TwoLayerFlatParams n)
    (ι : E →L[ℝ] FlatSEParams n D) : seHessDeviation H D θ_ref φ_star ι =
      2 * ‖ι‖ ^ 2 * (3 * n * D : ℝ) * ‖twoLayerGenerator D θ_ref φ_star‖ * ‖H‖ := rfl

/-- Degenerate zero-jitter specialization (`φ_star = 0`, `1 ≤ D`): `seJitterSliceEnergy` equals
`seSliceEnergy` and all deviation bounds vanish. -/
theorem seJitterSliceEnergy_zero_and_deviations_zero {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (H U_ent : NQuBitMatrix n) {D : ℕ} (hD : 1 ≤ D)
    (θ_ref : LayerParams n) (ι : E →L[ℝ] FlatSEParams n D) :
    seJitterSliceEnergy H U_ent D θ_ref 0 ι = seSliceEnergy H U_ent D ι ∧
      seEnergyDeviation H D θ_ref 0 = 0 ∧ seGradDeviation H D θ_ref 0 ι = 0 ∧
      seHessDeviation H D θ_ref 0 ι = 0 := by
  refine ⟨funext fun x ↦ ?_, by simp [seEnergyDeviation], by simp [seGradDeviation],
    by simp [seHessDeviation]⟩
  rw [seJitterSliceEnergy_def, unflattenTwoLayer_zero, seEnergy_jitterExpand_zero H U_ent hD,
    seSliceEnergy_def, flatSEEnergy_def]

private lemma seJitterSliceEnergy_eq_conj {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (H U_ent : NQuBitMatrix n) {D : ℕ} (hD : 1 ≤ D)
    (θ_ref : LayerParams n) (φ_star : TwoLayerFlatParams n) (ι : E →L[ℝ] FlatSEParams n D) :
    seJitterSliceEnergy H U_ent D θ_ref φ_star ι = seSliceEnergy ((twoLayerUnitary D θ_ref
      φ_star).conjTranspose * H * twoLayerUnitary D θ_ref φ_star) U_ent D ι :=
  funext fun x ↦ (flatSEEnergy_conj_twoLayerUnitary H U_ent hD θ_ref φ_star (ι x)).symm

private lemma inner_fderiv_gradient_seSliceEnergy {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (H' U_ent : NQuBitMatrix n) (D : ℕ)
    (ι : E →L[ℝ] FlatSEParams n D) (x u v : E) :
    ⟪fderiv ℝ (gradient (seSliceEnergy H' U_ent D ι)) x u, v⟫_ℝ =
      ⟪flatSEHess H' U_ent D (ι x) (ι u), ι v⟫_ℝ := by
  let f := flatSEEnergy H' U_ent D
  let pull : (FlatSEParams n D →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ E (FlatSEParams n D) ℝ).flip ι
  have hf_C2 : ContDiff ℝ 2 f := contDiff_flatSEEnergy H' U_ent D 2
  have hfd1 : ∀ y : E, fderiv ℝ (seSliceEnergy H' U_ent D ι) y = pull (fderiv ℝ f (ι y)) :=
    fun y ↦ (((hf_C2.of_le one_le_two).differentiable one_ne_zero _).hasFDerivAt.comp y
      ι.hasFDerivAt).fderiv
  have hd_fderiv : DifferentiableAt ℝ (fderiv ℝ f) (ι x) :=
    (hf_C2.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable one_ne_zero _
  have hfd2 : fderiv ℝ (fderiv ℝ (seSliceEnergy H' U_ent D ι)) x =
      pull.comp ((fderiv ℝ (fderiv ℝ f) (ι x)).comp ι) := by
    rw [funext hfd1]
    exact (pull.hasFDerivAt.comp x (hd_fderiv.hasFDerivAt.comp x ι.hasFDerivAt)).fderiv
  rw [inner_fderiv_gradient_apply (contDiff_seSliceEnergy H' U_ent D ι 2).contDiffAt, hfd2]
  simp only [pull, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compL_apply]
  have heq : flatSEHess H' U_ent D (ι x) = fderiv ℝ (gradient f) (ι x) := rfl
  rw [heq, inner_fderiv_gradient_apply hf_C2.contDiffAt]

/-- Uniform energy perturbation bound for `seJitterSliceEnergy`. -/
theorem abs_seJitterSliceEnergy_sub_le {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (H : NQuBitMatrix n) {U_ent : NQuBitMatrix n}
    (hU : U_ent ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ) {D : ℕ} (hD : 1 ≤ D)
    (θ_ref : LayerParams n) {φ_star : TwoLayerFlatParams n}
    (hφ : ∀ q, qubitPerturbL1 φ_star q < Real.pi) (ι : E →L[ℝ] FlatSEParams n D) (x : E) :
    |seJitterSliceEnergy H U_ent D θ_ref φ_star ι x - seSliceEnergy H U_ent D ι x| ≤
      seEnergyDeviation H D θ_ref φ_star := by
  rw [seJitterSliceEnergy_def, seSliceEnergy_def, flatSEEnergy_def, seEnergyDeviation_def]
  exact abs_seEnergy_jitterExpand_sub_le H hU hD θ_ref hφ (unflattenSEParams (ι x))

/-- Uniform Euclidean gradient perturbation bound for `seJitterSliceEnergy`. -/
theorem norm_gradient_seJitterSliceEnergy_sub_le {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {H U_ent : NQuBitMatrix n}
    (hH : H.IsHermitian) (hU : U_ent ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ) {D : ℕ}
    (hD : 1 ≤ D) (θ_ref : LayerParams n) {φ_star : TwoLayerFlatParams n}
    (hφ : ∀ q, qubitPerturbL1 φ_star q < Real.pi) (ι : E →L[ℝ] FlatSEParams n D) (x : E) :
    ‖gradient (seJitterSliceEnergy H U_ent D θ_ref φ_star ι) x -
        gradient (seSliceEnergy H U_ent D ι) x‖ ≤
      seGradDeviation H D θ_ref φ_star ι := by
  let Ht := (twoLayerUnitary D θ_ref φ_star).conjTranspose * H * twoLayerUnitary D θ_ref φ_star
  rw [seJitterSliceEnergy_eq_conj H U_ent hD θ_ref φ_star ι,
    TauCeti.norm_gradient_sub_gradient_eq_norm_fderiv_sub]
  have hfd (H' : NQuBitMatrix n) : fderiv ℝ (seSliceEnergy H' U_ent D ι) x =
      (fderiv ℝ (flatSEEnergy H' U_ent D) (ι x)).comp ι :=
    (((contDiff_flatSEEnergy H' U_ent D 1).differentiable one_ne_zero _).hasFDerivAt.comp x
      ι.hasFDerivAt).fderiv
  rw [hfd Ht, hfd H, ← ContinuousLinearMap.sub_comp]
  have hfn : ‖fderiv ℝ (flatSEEnergy Ht U_ent D) (ι x) - fderiv ℝ (flatSEEnergy H U_ent D) (ι x)‖ =
      ‖flatSEGrad Ht U_ent D (ι x) - flatSEGrad H U_ent D (ι x)‖ :=
    (TauCeti.norm_gradient_sub_gradient_eq_norm_fderiv_sub
      (flatSEEnergy Ht U_ent D) (flatSEEnergy H U_ent D) (ι x)).symm
  calc ‖(fderiv ℝ (flatSEEnergy Ht U_ent D) (ι x) -
          fderiv ℝ (flatSEEnergy H U_ent D) (ι x)).comp ι‖
      ≤ ‖fderiv ℝ (flatSEEnergy Ht U_ent D) (ι x) -
          fderiv ℝ (flatSEEnergy H U_ent D) (ι x)‖ * ‖ι‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖flatSEGrad Ht U_ent D (ι x) - flatSEGrad H U_ent D (ι x)‖ * ‖ι‖ := by rw [hfn]
    _ ≤ (Real.sqrt (3 * n * D : ℝ) * (2 * ‖twoLayerGenerator D θ_ref φ_star‖ * ‖H‖)) * ‖ι‖ :=
        mul_le_mul_of_nonneg_right
          (norm_flatSEGrad_twoLayerUnitary_sub_le hH hU θ_ref hφ (ι x)) (norm_nonneg ι)
    _ = seGradDeviation H D θ_ref φ_star ι := by rw [seGradDeviation_def]; ring

/-- Uniform Hessian operator-norm perturbation bound for `seJitterSliceEnergy`. -/
theorem norm_hessian_seJitterSliceEnergy_sub_le {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {H U_ent : NQuBitMatrix n}
    (hH : H.IsHermitian) (hU : U_ent ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ) {D : ℕ}
    (hD : 1 ≤ D) (θ_ref : LayerParams n) {φ_star : TwoLayerFlatParams n}
    (hφ : ∀ q, qubitPerturbL1 φ_star q < Real.pi) (ι : E →L[ℝ] FlatSEParams n D) (x : E) :
    ‖fderiv ℝ (gradient (seJitterSliceEnergy H U_ent D θ_ref φ_star ι)) x -
        fderiv ℝ (gradient (seSliceEnergy H U_ent D ι)) x‖ ≤
      seHessDeviation H D θ_ref φ_star ι := by
  let Ht := (twoLayerUnitary D θ_ref φ_star).conjTranspose * H * twoLayerUnitary D θ_ref φ_star
  rw [seJitterSliceEnergy_eq_conj H U_ent hD θ_ref φ_star ι]
  set T := fderiv ℝ (gradient (seSliceEnergy Ht U_ent D ι)) x -
    fderiv ℝ (gradient (seSliceEnergy H U_ent D ι)) x
  set S := flatSEHess Ht U_ent D (ι x) - flatSEHess H U_ent D (ι x)
  have hHt : Ht.IsHermitian := by
    change Ht.conjTranspose = Ht; dsimp [Ht]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hH.eq, Matrix.mul_assoc]
  have hdH : ‖Ht - H‖ ≤ 2 * ‖twoLayerGenerator D θ_ref φ_star‖ * ‖H‖ := by
    have hc : (NormedSpace.exp (-Complex.I • twoLayerGenerator D θ_ref φ_star)).conjTranspose =
        NormedSpace.exp (Complex.I • twoLayerGenerator D θ_ref φ_star) := by
      simpa using conj_exp_neg_I (isHermitian_twoLayerGenerator D θ_ref φ_star) 1
    dsimp [Ht]; rw [← exp_neg_I_smul_twoLayerGenerator D θ_ref hφ, hc]
    exact norm_exp_conj_sub_le (isHermitian_twoLayerGenerator D θ_ref φ_star) H
  have hS : ‖S‖ ≤ (3 * n * D : ℝ) * (2 * ‖twoLayerGenerator D θ_ref φ_star‖ * ‖H‖) := by
    have hs0 := norm_flatSEHess_add_sub_le H (hHt.sub hH) hU (ι x)
    rw [show H + (Ht - H) = Ht by abel] at hs0
    exact hs0.trans (mul_le_mul_of_nonneg_left hdH (by positivity))
  have hb₀ : 0 ≤ seHessDeviation H D θ_ref φ_star ι := by rw [seHessDeviation_def]; positivity
  refine ContinuousLinearMap.opNorm_le_bound T hb₀ fun u ↦ ?_
  by_cases hTu : ‖T u‖ = 0
  · rw [hTu]; exact mul_nonneg hb₀ (norm_nonneg u)
  · have hTu_pos : 0 < ‖T u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hTu)
    have hsq : ‖T u‖ ^ 2 = ⟪S (ι u), ι (T u)⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [T, S, sub_apply, inner_sub_left, inner_fderiv_gradient_seSliceEnergy]
    have hcs : ⟪S (ι u), ι (T u)⟫_ℝ ≤ (‖ι‖ ^ 2 * ‖S‖ * ‖u‖) * ‖T u‖ :=
      (real_inner_le_norm _ _).trans ((mul_le_mul ((S.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (ι.le_opNorm u) (norm_nonneg S)))
        (ι.le_opNorm (T u)) (norm_nonneg _) (by positivity)).trans_eq (by ring))
    have hle1 : ‖T u‖ ≤ ‖ι‖ ^ 2 * ‖S‖ * ‖u‖ := by nlinarith
    have hle2 : ‖ι‖ ^ 2 * ‖S‖ ≤ seHessDeviation H D θ_ref φ_star ι := by
      rw [seHessDeviation_def]
      exact (mul_le_mul_of_nonneg_left hS (sq_nonneg ‖ι‖)).trans_eq (by ring)
    exact hle1.trans (mul_le_mul_of_nonneg_right hle2 (norm_nonneg u))

/-- Direct quantum single-entangler (SE) basin preservation along `ι : E →L[ℝ] FlatSEParams n D`,
with perturbation bounds `(δ, a, b)` derived from `twoLayerGenerator D θ_ref φ_star`. -/
theorem se_basin_preservation {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {H U_ent : NQuBitMatrix n} (hH : H.IsHermitian)
    (hU : U_ent ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ) {D : ℕ} (hD : 1 ≤ D)
    (θ_ref : LayerParams n) {φ_star : TwoLayerFlatParams n}
    (hφ : ∀ q, qubitPerturbL1 φ_star q < Real.pi) (ι : E →L[ℝ] FlatSEParams n D)
    {N_D : Set E} (hN : Convex ℝ N_D) {x_star : E} {r_D μ_D L_D : ℝ}
    (hμ_D : 0 < μ_D) (hμL_D : μ_D ≤ L_D)
    (hHess_D : ∀ x ∈ N_D, ∀ w : E,
      μ_D * ‖w‖ ^ 2 ≤ ⟪fderiv ℝ (gradient (seSliceEnergy H U_ent D ι)) x w, w⟫_ℝ ∧
        ⟪fderiv ℝ (gradient (seSliceEnergy H U_ent D ι)) x w, w⟫_ℝ ≤ L_D * ‖w‖ ^ 2)
    (hmin_D : IsMinOn (seSliceEnergy H U_ent D ι) N_D x_star)
    (hr_D : 0 < r_D) (hball_D : Metric.ball x_star r_D ⊆ N_D)
    (hb_le : seHessDeviation H D θ_ref φ_star ι ≤ μ_D / 2)
    (ha_lt : seGradDeviation H D θ_ref φ_star ι /
      (μ_D - seHessDeviation H D θ_ref φ_star ι) < r_D) :
    let E_D := seSliceEnergy H U_ent D ι
    let E_tilde := seJitterSliceEnergy H U_ent D θ_ref φ_star ι
    let δ := seEnergyDeviation H D θ_ref φ_star
    let a := seGradDeviation H D θ_ref φ_star ι
    let b := seHessDeviation H D θ_ref φ_star ι
    (μ_D / 2 ≤ μ_D - b ∧ 0 < μ_D - b ∧ StrongConvexOn N_D (μ_D - b) E_tilde ∧
      HasLipschitzGradOn N_D (L_D + b) E_tilde (gradient E_tilde)) ∧
    (∃! x_new, x_new ∈ N_D ∧ IsMinOn E_tilde N_D x_new) ∧
    ∀ x_new ∈ N_D, IsMinOn E_tilde N_D x_new →
      x_new ∈ Metric.ball x_star r_D ∧ ‖x_new - x_star‖ ≤ a / (μ_D - b) ∧
      gradient E_tilde x_new = 0 ∧
      |E_tilde x_new - E_D x_star| ≤ δ + (L_D / 2) * (a / (μ_D - b)) ^ 2 ∧
      ∀ x₀ : E, Metric.closedBall x_new ‖x₀ - x_new‖ ⊆ N_D →
        ∀ η ∈ Set.Ioc 0 (1 / (L_D + b)), ∀ T : ℕ,
          gradTrajectory (gradient E_tilde) η x₀ T ∈ Metric.closedBall x_new ‖x₀ - x_new‖ ∧
          gradTrajectory (gradient E_tilde) η x₀ T ∈ N_D ∧
          ‖gradTrajectory (gradient E_tilde) η x₀ T - x_new‖ ≤
            (1 - η * (μ_D - b)) ^ T * ‖x₀ - x_new‖ ∧
          E_tilde (gradTrajectory (gradient E_tilde) η x₀ T) - E_tilde x_new ≤
            (1 - η * (μ_D - b)) ^ T * (E_tilde x₀ - E_tilde x_new) := by
  let Ht := (twoLayerUnitary D θ_ref φ_star).conjTranspose * H * twoLayerUnitary D θ_ref φ_star
  have hC2_tilde : ContDiff ℝ 2 (seJitterSliceEnergy H U_ent D θ_ref φ_star ι) := by
    rw [seJitterSliceEnergy_eq_conj H U_ent hD θ_ref φ_star ι]
    exact contDiff_seSliceEnergy Ht U_ent D ι 2
  exact basin_preservation_and_linear_convergence hN
    (fun x _ ↦ ⟨(contDiff_seSliceEnergy H U_ent D ι 2).contDiffAt, hC2_tilde.contDiffAt⟩)
    hμ_D hμL_D hHess_D hmin_D hr_D hball_D
    (fun x _ ↦ abs_seJitterSliceEnergy_sub_le H hU hD θ_ref hφ ι x)
    (fun x _ ↦ norm_gradient_seJitterSliceEnergy_sub_le hH hU hD θ_ref hφ ι x)
    (fun x _ ↦ norm_hessian_seJitterSliceEnergy_sub_le hH hU hD θ_ref hφ ι x) hb_le ha_lt

/-- End-to-end $T$-step ground-state fidelity certificate for gradient descent on the
jitter-expanded depth-$(D + 2)$ SE circuit. -/
theorem se_basin_fidelity_convergence {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {H U_ent : NQuBitMatrix n}
    (hH : H.IsHermitian) (hU : U_ent ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ)
    (i₀ : Fin n → Fin 2) {Δ : ℝ} (hΔ : 0 < Δ)
    (h_gap : ∀ i ≠ i₀, Δ ≤ hH.eigenvalues i - hH.eigenvalues i₀)
    {D : ℕ} (hD : 1 ≤ D) (θ_ref : LayerParams n) {φ_star : TwoLayerFlatParams n}
    (hφ : ∀ q, qubitPerturbL1 φ_star q < Real.pi) (ι : E →L[ℝ] FlatSEParams n D)
    {N_D : Set E} (hN : Convex ℝ N_D) {x_star : E} {r_D μ_D L_D : ℝ}
    (hμ_D : 0 < μ_D) (hμL_D : μ_D ≤ L_D)
    (hHess_D : ∀ x ∈ N_D, ∀ w : E,
      μ_D * ‖w‖ ^ 2 ≤ ⟪fderiv ℝ (gradient (seSliceEnergy H U_ent D ι)) x w, w⟫_ℝ ∧
        ⟪fderiv ℝ (gradient (seSliceEnergy H U_ent D ι)) x w, w⟫_ℝ ≤ L_D * ‖w‖ ^ 2)
    (hmin_D : IsMinOn (seSliceEnergy H U_ent D ι) N_D x_star)
    (hr_D : 0 < r_D) (hball_D : Metric.ball x_star r_D ⊆ N_D)
    (hb_le : seHessDeviation H D θ_ref φ_star ι ≤ μ_D / 2)
    (ha_lt : seGradDeviation H D θ_ref φ_star ι /
      (μ_D - seHessDeviation H D θ_ref φ_star ι) < r_D) :
    let E_tilde := seJitterSliceEnergy H U_ent D θ_ref φ_star ι
    let b := seHessDeviation H D θ_ref φ_star ι
    (∃! x_new, x_new ∈ N_D ∧ IsMinOn E_tilde N_D x_new) ∧
      ∀ x_new ∈ N_D, IsMinOn E_tilde N_D x_new →
        ∀ x₀ : E, Metric.closedBall x_new ‖x₀ - x_new‖ ⊆ N_D →
          ∀ η ∈ Set.Ioc 0 (1 / (L_D + b)), ∀ T : ℕ,
            1 - (((1 - η * (μ_D - b)) ^ T * (E_tilde x₀ - E_tilde x_new) +
                  reachabilityResidual hH U_ent (D + 2) i₀
                    (jitterExpand θ_ref (unflattenTwoLayer φ_star).1 (unflattenTwoLayer φ_star).2
                      (unflattenSEParams (ι x_new)))) / Δ) ≤
              stateFidelity (hH.eigenvectorBasis i₀)
                (seState U_ent (D + 2)
                  (jitterExpand θ_ref (unflattenTwoLayer φ_star).1 (unflattenTwoLayer φ_star).2
                    (unflattenSEParams (ι (gradTrajectory (gradient E_tilde) η x₀ T))))) := by
  obtain ⟨_, hexu, hprops⟩ := se_basin_preservation hH hU hD θ_ref hφ ι hN hμ_D hμL_D hHess_D
    hmin_D hr_D hball_D hb_le ha_lt
  exact ⟨hexu, fun x_new hx_N hx_min x₀ hball₀ η hη T ↦ se_fidelity_convergence hH hU i₀ hΔ h_gap
    _ _ _ ((hprops x_new hx_N hx_min).2.2.2.2 x₀ hball₀ η hη T).2.2.2⟩

/-- One-dimensional slice on a two-qubit depth-$1$ SE circuit varying the wire-$1$ $Y$-angle. -/
noncomputable def wireOneYSlice : ℝ →L[ℝ] FlatSEParams 2 1 :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight
    (EuclideanSpace.single ((0 : Fin 1), (1 : Fin 2), (0 : Fin 3)) 1)

lemma wireOneYSlice_def : wireOneYSlice =
    (ContinuousLinearMap.id ℝ ℝ).smulRight
      (EuclideanSpace.single ((0 : Fin 1), (1 : Fin 2), (0 : Fin 3)) 1) := rfl

private lemma seSliceEnergy_wireOneYSlice (α : ℝ) :
    seSliceEnergy twoQubitPauliZSum (cnotRing 2) 1 wireOneYSlice α = 2 * Real.cos α := by
  let θ_α : Fin 1 → LayerParams 2 := unflattenSEParams (wireOneYSlice α)
  have hθ : θ_α = fun _ : Fin 1 ↦ ![0, ![α, 0, 0]] := by
    ext d q j; fin_cases d; fin_cases q <;> fin_cases j <;> simp [θ_α, wireOneYSlice_def]
  have hst : seState (cnotRing 2) 1 θ_α =
      applyMat (cnotGate (1 : Fin 2) 0 (by decide)) (applyMat (cnotGate (0 : Fin 2) 1 (by decide))
        (tensorProdState fun q ↦ Matrix.toEuclideanLin (rotFwd (![0, ![α, 0, 0]] q))
          (EuclideanSpace.single 0 1))) := by
    rw [seState_def, seCircuit_one, hθ, cnotRing_two, mul_assoc, applyMat_mul, applyMat_mul,
      ketZero_eq_tensorProdState, rotFwdLayer_def, applyMat_tensorProdMat_tensorProdState]
  have htp (y : Fin 2 → Fin 2) : (tensorProdState fun q ↦ Matrix.toEuclideanLin
      (rotFwd (![0, ![α, 0, 0]] q)) (EuclideanSpace.single 0 1)).ofLp y =
      (if y 0 = 0 then 1 else 0) *
        (if y 1 = 0 then (Real.cos (α / 2) : ℂ) else (Real.sin (α / 2) : ℂ)) := by
    rw [tensorProdState_apply, Fin.prod_univ_two]
    have h0 : Matrix.toEuclideanLin (rotFwd (![(0 : EulerAngles), ![α, 0, 0]] 0))
        (EuclideanSpace.single 0 1) = EuclideanSpace.single (0 : Fin 2) (1 : ℂ) := by simp
    have h1 : rotFwd (![(0 : EulerAngles), ![α, 0, 0]] 1) = rotY α := by simp [rotFwd_def]
    rw [h0, h1]; rcases Fin.exists_fin_two.mp ⟨y 0, rfl⟩ with h | h <;>
      rcases Fin.exists_fin_two.mp ⟨y 1, rfl⟩ with h' | h' <;> simp [h, h', Matrix.toLpLin_apply]
  have hcnot (x : Fin 2 → Fin 2) : (seState (cnotRing 2) 1 θ_α).ofLp x =
      (if cnotPerm 0 1 (by decide) (cnotPerm 1 0 (by decide) x) 0 = 0 then 1 else 0) *
        (if cnotPerm 0 1 (by decide) (cnotPerm 1 0 (by decide) x) 1 = 0 then
          (Real.cos (α / 2) : ℂ) else (Real.sin (α / 2) : ℂ)) := by
    rw [hst]; change (applyMat (permMatrix (cnotPerm 1 0 (by decide)))
      (applyMat (permMatrix (cnotPerm 0 1 (by decide))) _)).ofLp x = _
    rw [applyMat_permMatrix_apply, applyMat_permMatrix_apply, cnotPerm_inv, cnotPerm_inv, htp]
  have hbit {x y : Fin 2 → Fin 2} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y :=
    funext fun i ↦ by fin_cases i <;> assumption
  have hbits (x : Fin 2 → Fin 2) : x = ![0, 0] ∨ x = ![0, 1] ∨ x = ![1, 0] ∨ x = ![1, 1] := by
    have hb (b : Fin 2) : b = 0 ∨ b = 1 := by fin_cases b <;> simp
    rcases hb (x 0) with h0 | h0 <;> rcases hb (x 1) with h1 | h1
    exacts [Or.inl (hbit h0 h1), Or.inr (Or.inl (hbit h0 h1)),
      Or.inr (Or.inr (Or.inl (hbit h0 h1))), Or.inr (Or.inr (Or.inr (hbit h0 h1)))]
  have hc00 : (seState (cnotRing 2) 1 θ_α).ofLp ![0, 0] = Real.cos (α / 2) := by
    rw [hcnot, show cnotPerm 0 1 (by decide) (cnotPerm 1 0 (by decide) ![0, 0]) = ![0, 0] from
      hbit rfl rfl]; simp
  have hc11 : (seState (cnotRing 2) 1 θ_α).ofLp ![1, 1] = Real.sin (α / 2) := by
    rw [hcnot, show cnotPerm 0 1 (by decide) (cnotPerm 1 0 (by decide) ![1, 1]) = ![0, 1] from
      hbit rfl rfl]; simp
  have hc01 : (seState (cnotRing 2) 1 θ_α).ofLp ![0, 1] = 0 := by
    rw [hcnot, show cnotPerm 0 1 (by decide) (cnotPerm 1 0 (by decide) ![0, 1]) = ![1, 0] from
      hbit rfl rfl]; simp
  have hc10 : (seState (cnotRing 2) 1 θ_α).ofLp ![1, 0] = 0 := by
    rw [hcnot, show cnotPerm 0 1 (by decide) (cnotPerm 1 0 (by decide) ![1, 0]) = ![1, 1] from
      hbit rfl rfl]; simp
  have huniv : (Finset.univ : Finset (Fin 2 → Fin 2)) = {![0, 0], ![0, 1], ![1, 0], ![1, 1]} := by
    ext x; simp [hbits x]
  have hmv : ∀ (v : (Fin 2 → Fin 2) → ℂ) (x : Fin 2 → Fin 2),
      twoQubitPauliZSum.mulVec v x =
        (((if x 0 = 0 then (1 : ℝ) else -1) + (if x 1 = 0 then 1 else -1) : ℝ) : ℂ) * v x :=
    fun v x ↦ by
      have hent (u w : Fin 2 → Fin 2) : twoQubitPauliZSum u w = if u = w then
          (((if u 0 = 0 then (1 : ℝ) else -1) + (if u 1 = 0 then 1 else -1) : ℝ) : ℂ) else 0 := by
        rcases hbits u with rfl | rfl | rfl | rfl <;> rcases hbits w with rfl | rfl | rfl | rfl <;>
          simp [twoQubitPauliZSum_def, Fin.prod_univ_two]
      simp [Matrix.mulVec, dotProduct, hent]
  rw [seSliceEnergy_def, flatSEEnergy_def, seEnergy_def, vqeEnergy_def, ← seState_def,
    vqeStateEnergy_def, QuantumInformation.expectationValue_apply,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Matrix.toLpLin_apply, hmv, Pi.star_apply, huniv]
  rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_pair (fun h ↦ by simpa using congr_fun h 1), hc00, hc01, hc10, hc11]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, one_ne_zero, ↓reduceIte,
    mul_zero, star_zero, zero_add, Complex.star_def, Complex.conj_ofReal]
  have hre : (((((1 : ℝ) + 1 : ℝ) : ℂ) * Real.cos (α / 2) * Real.cos (α / 2) +
      (((-1 : ℝ) + -1 : ℝ) : ℂ) * Real.sin (α / 2) * Real.sin (α / 2))).re =
      2 * (Real.cos (α / 2) ^ 2 - Real.sin (α / 2) ^ 2) := by
    simp [Complex.add_re, Complex.mul_re, -Complex.ofReal_cos, -Complex.ofReal_sin]; ring
  rw [hre, show Real.cos (α / 2) ^ 2 - Real.sin (α / 2) ^ 2 = Real.cos α by
    simpa [show 2 * (α / 2) = α by ring] using (Real.cos_two_mul' (α / 2)).symm]

/-- Concrete two-qubit (`n = 2`), depth-$1$ (`D + 2 = 3`) non-vacuity witness for
`se_basin_preservation` and `se_basin_fidelity_convergence` with nonzero jitter `φ_star ≠ 0` and
warm start `x₀ = Real.pi`. -/
theorem exists_se_basin_preservation_witness :
    ∃ (φ_star : TwoLayerFlatParams 2) (i₀ : Fin 2 → Fin 2) (x_new : ℝ),
      let hH := twoQubitPauliZSum_isHermitian
      let N_D : Set ℝ := Metric.closedBall Real.pi (Real.pi / 3)
      let E_D := seSliceEnergy twoQubitPauliZSum (cnotRing 2) 1 wireOneYSlice
      let E_tilde := seJitterSliceEnergy twoQubitPauliZSum (cnotRing 2) 1 0 φ_star wireOneYSlice
      let δ := seEnergyDeviation twoQubitPauliZSum 1 0 φ_star
      let a := seGradDeviation twoQubitPauliZSum 1 0 φ_star wireOneYSlice
      let b := seHessDeviation twoQubitPauliZSum 1 0 φ_star wireOneYSlice
      φ_star ≠ 0 ∧ (∀ q, qubitPerturbL1 φ_star q < Real.pi) ∧
      b ≤ 1 / 2 ∧ a / (1 - b) < Real.pi / 3 ∧
      x_new ∈ Metric.ball Real.pi (Real.pi / 3) ∧ IsMinOn E_tilde N_D x_new ∧
      (∀ y ∈ N_D, IsMinOn E_tilde N_D y → y = x_new) ∧
      Metric.closedBall x_new ‖Real.pi - x_new‖ ⊆ N_D ∧
      |E_tilde x_new - E_D Real.pi| ≤ δ + (2 / 2) * (a / (1 - b)) ^ 2 ∧
      ∀ η ∈ Set.Ioc 0 (1 / (2 + b)), ∀ T : ℕ,
        gradTrajectory (gradient E_tilde) η Real.pi T ∈ N_D ∧
        E_tilde (gradTrajectory (gradient E_tilde) η Real.pi T) - E_tilde x_new ≤
          (1 - η * (1 - b)) ^ T * (E_tilde Real.pi - E_tilde x_new) ∧
        1 - (((1 - η * (1 - b)) ^ T * (E_tilde Real.pi - E_tilde x_new) +
              reachabilityResidual hH (cnotRing 2) 3 i₀
                (jitterExpand 0 (unflattenTwoLayer φ_star).1 (unflattenTwoLayer φ_star).2
                  (unflattenSEParams (wireOneYSlice x_new)))) / 2) ≤
          stateFidelity (hH.eigenvectorBasis i₀) (seState (cnotRing 2) 3
            (jitterExpand 0 (unflattenTwoLayer φ_star).1 (unflattenTwoLayer φ_star).2
              (unflattenSEParams (wireOneYSlice
                (gradTrajectory (gradient E_tilde) η Real.pi T))))) := by
  let hH := twoQubitPauliZSum_isHermitian
  obtain ⟨i₀, _, _, _, _, h_gap, _⟩ := exists_twoQubitPauliZSum_fidelity_convergence_witness
  let ε : ℝ := 1 / 1000
  let φ_star : TwoLayerFlatParams 2 :=
    ε • EuclideanSpace.single ((0 : Fin 2), (1 : Fin 2), (0 : Fin 3)) 1
  have hφ_ne : φ_star ≠ 0 := fun h0 ↦ by
    have h := congr_arg (fun v : TwoLayerFlatParams 2 ↦ v.ofLp (0, 1, 0)) h0
    simp [φ_star, ε] at h
  have hφ_norm : ‖φ_star‖ = ε := by
    rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_of_nonneg (by positivity)]
  have hφ_pi := qubitPerturbL1_lt_pi_of_norm_le_one (n := 2) (by rw [hφ_norm]; norm_num [ε])
  have hG_le : ‖twoLayerGenerator 1 (0 : LayerParams 2) φ_star‖ ≤ ε / 2 := by
    rw [twoLayerGenerator_def, Fin.sum_univ_two]
    have hq0 : twoLayerWire 1 ((0 : LayerParams 2) 0) ((unflattenTwoLayer φ_star).1 0)
        ((unflattenTwoLayer φ_star).2 0) = 1 := by
      rw [show (unflattenTwoLayer φ_star).1 (0 : Fin 2) = 0 by ext j; simp [φ_star],
        show (unflattenTwoLayer φ_star).2 (0 : Fin 2) = 0 by ext j; simp [φ_star],
        Pi.zero_apply, twoLayerWire_zero]
    have hq1 : twoLayerWire 1 ((0 : LayerParams 2) 1) ((unflattenTwoLayer φ_star).1 1)
        ((unflattenTwoLayer φ_star).2 1) = rotY (-ε) := by
      have h1 : (unflattenTwoLayer φ_star).1 (1 : Fin 2) = ![ε, 0, 0] := by
        ext j; fin_cases j <;> simp [φ_star]
      have h2 : (unflattenTwoLayer φ_star).2 (1 : Fin 2) = 0 := by ext j; simp [φ_star]
      rw [h1, h2, Pi.zero_apply, twoLayerWire_def]; simp [rotFwd_def, rotInv_def]
    rw [hq0, su2Generator_one, embedSingleQubit_zero, zero_add, norm_embedSingleQubit, hq1,
      su2Generator_def, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      norm_su2SkewPart (rotY_mem_specialUnitaryGroup (-ε)), su2LogScale_def]
    have hre : (rotY (-ε) 0 0).re = Real.cos (ε / 2) := by
      rw [rotY_apply_zero_zero, show -ε / 2 = -(ε / 2) by ring, Real.cos_neg, Complex.ofReal_re]
    split_ifs with hr
    · rw [hr, mul_zero]; positivity
    · have hp : 0 < √(1 - (rotY (-ε) 0 0).re ^ 2) :=
        lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr)
      rw [abs_of_nonneg (div_nonneg (Real.arccos_nonneg _) hp.le), div_mul_cancel₀ _ hr, hre,
        Real.arccos_cos (by positivity) (by linarith [Real.pi_gt_three])]
  have hH_le : ‖twoQubitPauliZSum‖ ≤ 2 := by
    have h0 : tensorProdMat ![pauliZ, (1 : Matrix (Fin 2) (Fin 2) ℂ)] =
        embedSingleQubit (0 : Fin 2) pauliZ := by
      rw [embedSingleQubit_def]; congr 1; funext i; fin_cases i <;> rfl
    have h1 : tensorProdMat ![(1 : Matrix (Fin 2) (Fin 2) ℂ), pauliZ] =
        embedSingleQubit (1 : Fin 2) pauliZ := by
      rw [embedSingleQubit_def]; congr 1; funext i; fin_cases i <;> rfl
    rw [twoQubitPauliZSum_def, h0, h1]
    exact (norm_add_le _ _).trans_eq
      (by rw [norm_embedSingleQubit, norm_embedSingleQubit]; norm_num)
  have hι_le : ‖wireOneYSlice‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun α ↦ by
    rw [wireOneYSlice_def, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
      norm_smul, PiLp.norm_single, norm_one, mul_one, one_mul]
  let N_D : Set ℝ := Metric.closedBall Real.pi (Real.pi / 3)
  let E_D := seSliceEnergy twoQubitPauliZSum (cnotRing 2) 1 wireOneYSlice
  have hED_eq : E_D = fun α : ℝ ↦ 2 * Real.cos α := funext seSliceEnergy_wireOneYSlice
  have hgrad_ED : gradient E_D = fun α : ℝ ↦ -2 * Real.sin α := by
    rw [hED_eq]; ext α
    have hd : HasDerivAt (fun t : ℝ ↦ 2 * Real.cos t) (-2 * Real.sin α) α := by
      simpa [neg_mul] using (Real.hasDerivAt_cos α).const_mul 2
    exact (hasGradientAt_iff_hasFDerivAt.mpr (hd.hasFDerivAt.congr_fderiv (by ext; simp))).gradient
  have hHess_ED : ∀ α ∈ N_D, ∀ w : ℝ,
      1 * ‖w‖ ^ 2 ≤ ⟪fderiv ℝ (gradient E_D) α w, w⟫_ℝ ∧
        ⟪fderiv ℝ (gradient E_D) α w, w⟫_ℝ ≤ 2 * ‖w‖ ^ 2 := fun α hα w ↦ by
    have hd : HasDerivAt (gradient E_D) (-2 * Real.cos α) α := by
      rw [hgrad_ED]; simpa [neg_mul] using (Real.hasDerivAt_sin α).const_mul (-2)
    rw [hd.hasFDerivAt.fderiv]
    simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, RCLike.inner_apply,
      conj_trivial, Real.norm_eq_abs, sq_abs]
    have hdist : |α - Real.pi| ≤ Real.pi / 3 := by
      simpa [N_D, Metric.mem_closedBall, Real.dist_eq] using hα
    have hcos_eq : -2 * Real.cos α = 2 * Real.cos |α - Real.pi| := by
      rw [show Real.cos α = -Real.cos (α - Real.pi) by simp, Real.cos_abs]; ring
    have hcos_ge : 1 / 2 ≤ Real.cos |α - Real.pi| := by
      rw [← Real.cos_pi_div_three]
      exact Real.antitoneOn_cos ⟨abs_nonneg _, hdist.trans (by linarith [Real.pi_pos])⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ hdist
    exact ⟨by nlinarith [sq_nonneg w], by nlinarith [sq_nonneg w, Real.cos_le_one |α - Real.pi|]⟩
  have hmin_ED : IsMinOn E_D N_D Real.pi := fun α _ ↦ by
    rw [hED_eq]; dsimp; rw [Real.cos_pi]; linarith [Real.neg_one_le_cos α]
  have hGH : ‖twoLayerGenerator 1 (0 : LayerParams 2) φ_star‖ * ‖twoQubitPauliZSum‖ ≤ 1 / 1000 :=
    (mul_le_mul hG_le hH_le (norm_nonneg _) (by positivity)).trans_eq (by norm_num [ε])
  set a := seGradDeviation twoQubitPauliZSum 1 0 φ_star wireOneYSlice
  set b := seHessDeviation twoQubitPauliZSum 1 0 φ_star wireOneYSlice
  have hb_bound : b ≤ 3 / 250 := by
    have h1 : 2 * ‖wireOneYSlice‖ ^ 2 * (3 * (2 : ℕ) * (1 : ℕ) : ℝ) ≤ 12 := by
      have : ‖wireOneYSlice‖ ^ 2 ≤ 1 := by nlinarith [hι_le, norm_nonneg wireOneYSlice]
      norm_num; linarith
    dsimp [b]; rw [seHessDeviation_def]
    exact ((mul_le_mul h1 hGH (by positivity) (by positivity)).trans_eq' (by ring)).trans
      (by norm_num)
  have ha_bound : a ≤ 3 / 500 := by
    have hs6 : Real.sqrt (3 * (2 : ℕ) * (1 : ℕ) : ℝ) ≤ 3 := by
      norm_num; rw [Real.sqrt_le_iff]; norm_num
    have h1 : 2 * ‖wireOneYSlice‖ * Real.sqrt (3 * (2 : ℕ) * (1 : ℕ) : ℝ) ≤ 6 := by
      nlinarith [hι_le, Real.sqrt_nonneg (3 * (2 : ℕ) * (1 : ℕ) : ℝ)]
    dsimp [a]; rw [seGradDeviation_def]
    exact ((mul_le_mul h1 hGH (by positivity) (by positivity)).trans_eq' (by ring)).trans
      (by norm_num)
  have hb_le : b ≤ 1 / 2 := by linarith
  have ha₀ : 0 ≤ a := by dsimp [a]; rw [seGradDeviation_def]; positivity
  have hq : a / (1 - b) ≤ (3 / 500) / (1 / 2) := by rw [div_le_iff₀ (by linarith)]; nlinarith
  have ha_lt : a / (1 - b) < Real.pi / 3 := by linarith [Real.pi_gt_three]
  have hr_D : 0 < Real.pi / 3 := by linarith [Real.pi_pos]
  obtain ⟨_, ⟨x_new, ⟨hx_N, hx_min⟩, hx_uniq⟩, hprops⟩ := se_basin_preservation hH
    (cnotRing_mem_unitaryGroup 2) (le_refl 1) 0 hφ_pi wireOneYSlice
    (convex_closedBall Real.pi (Real.pi / 3)) zero_lt_one (by norm_num) hHess_ED hmin_ED hr_D
    Metric.ball_subset_closedBall hb_le ha_lt
  obtain ⟨_, hfid⟩ := se_basin_fidelity_convergence hH (cnotRing_mem_unitaryGroup 2) i₀
    (by norm_num : (0 : ℝ) < 2) h_gap (le_refl 1) 0 hφ_pi wireOneYSlice
    (convex_closedBall Real.pi (Real.pi / 3)) zero_lt_one (by norm_num) hHess_ED hmin_ED hr_D
    Metric.ball_subset_closedBall hb_le ha_lt
  obtain ⟨hx_ball, hx_disp, _, hx_prox, hx_traj⟩ := hprops x_new hx_N hx_min
  have hball₀ : Metric.closedBall x_new ‖Real.pi - x_new‖ ⊆ N_D := fun y hy ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hy ⊢
    have htri := norm_sub_le_norm_sub_add_norm_sub y x_new Real.pi
    rw [norm_sub_rev Real.pi x_new] at hy; linarith [Real.pi_gt_three]
  refine ⟨φ_star, i₀, x_new, hφ_ne, hφ_pi, hb_le, ha_lt, hx_ball, hx_min,
    fun y hy hm ↦ hx_uniq y ⟨hy, hm⟩, hball₀, hx_prox, fun η hη T ↦ ?_⟩
  exact ⟨(hx_traj Real.pi hball₀ η hη T).2.1, (hx_traj Real.pi hball₀ η hη T).2.2.2,
    hfid x_new hx_N hx_min Real.pi hball₀ η hη T⟩

end Papers.arxiv_2607_16800
