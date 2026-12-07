module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markjoe O. Uba, "Perturbation-resilient
   inertial Krasnosel'skii-type hybrid retractions for generalized nonexpansive mappings",
   arXiv:2606.00528, https://arxiv.org/abs/2606.00528. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.NormedSpace.UniformSmoothness
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Papers.arxiv_2606_00528.Defs
public import TauCeti.Analysis.Convex.Subdifferential

import PaperLib.Analysis.Variational.DirectMethod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic

/-!
# Banach-Space Bregman Duality, Projections, and Cut Orientation

This module proves the Section 4 Banach-space Bregman geometry and Legendre duality results for
Markjoe O. Uba's *Perturbation-resilient inertial Krasnosel'skii-type hybrid retractions for
generalized nonexpansive mappings* (`arXiv:2606.00528v3`) under standard Lean axioms.

## Main declarations

- Basic regularity, subdifferential membership, strict convexity, and bijectivity of `fderiv ℝ f`
  for admissible Bregman generators (`differentiable_of_isAdmissible`,
  `continuous_of_isAdmissible`, `fderiv_mem_subdifferential_of_isAdmissible`,
  `strictConvexOn_univ_of_isAdmissible`, `fderiv_bijective_of_isAdmissible`, `bregmanDualGrad`).
- Section 4 (`\label{lem:bregman-facts}` (1)): boundedness, Lipschitz estimates, and uniform
  norm-to-norm continuity on bounded balls for `fderiv ℝ f`, `bregmanDualGrad f`, and
  `fderiv ℝ (fenchelConjReal f)` (`isBounded_fderiv_closedBall`,
  `lipschitzOnWith_of_isBounded_fderiv`, `uniformContinuousOn_fderiv_closedBall`,
  `isBounded_bregmanDualGrad_closedBall`, `uniformContinuousOn_bregmanDualGrad_closedBall`,
  `fenchelConjReal_eq_eval_sub`, `hasFDerivAt_fenchelConjReal`,
  `uniformContinuousOn_fderiv_fenchelConjReal_closedBall`).
- Section 4 (`\label{lem:bregman-facts}` (2)): existence and
  uniqueness of `bregmanProj` onto nonempty closed convex sets and the Bregman Pythagorean
  inequality (`existsUnique_isMinOn_bregmanDivergence`, `bregmanProj_mem`, `isMinOn_bregmanProj`,
  `eq_bregmanProj_of_isMinOn`, `bregmanDivergence_pythagorean`).
- Section 4 (`\label{lem:bregman-facts}` (3)):
  `tendsto_bregmanDivergence_zero_iff_norm_sub_tendsto_zero`.
- Section 4:
  `bregmanV_eq_bregmanDivergence`, `convexOn_bregmanV_right`,
  `bregmanDivergence_half_norm_sq_eq_half_phi`, `bregmanDivergence_sub_bregmanDivergence_right`,
  `not_convex_right_bregmanCut_euclidean_fin_two`, `isClosed_left_bregmanCut`,
  `convex_left_bregmanCut`.

## Source correspondence

- `Inertial_Bregman-Fejer__Arxiv_v2.tex` (`arXiv:2606.00528v3`),
  Section 4: `\label{lem:bregman-facts}` (parts (1)–(3)), `\label{rem:orientation}`.

## Formalization Notes

None.
-/

public section

open Filter Function Set
open scoped InnerProductSpace NNReal Topology

namespace Papers.arxiv_2606_00528

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}

/-! ### Admissible Generator Basic Properties and Inverse Gradient -/

/-- Every admissible Bregman generator is Fréchet differentiable everywhere. -/
theorem differentiable_of_isAdmissible (hf : IsAdmissibleBregmanGenerator f) :
    Differentiable ℝ f :=
  (isUniformlyFDerivOnBounded_iff.mp hf.uniformlyFDeriv).1

/-- Every admissible Bregman generator is continuous. -/
theorem continuous_of_isAdmissible (hf : IsAdmissibleBregmanGenerator f) : Continuous f :=
  (differentiable_of_isAdmissible hf).continuous

/-- At every point `x : E`, `fderiv ℝ f x` belongs to the subdifferential `∂f(x)`. -/
theorem fderiv_mem_subdifferential_of_isAdmissible (hf : IsAdmissibleBregmanGenerator f) (x : E) :
    fderiv ℝ f x ∈
      TauCeti.subdifferential TauCeti.strongDualPairing (fun z : E ↦ (f z : EReal)) x := by
  rw [TauCeti.mem_subdifferential_coe_iff]
  have htan := (convexOn_iff_tangent_le_of_hasFDerivWithinAt convex_univ
    (fun z _ ↦ (differentiable_of_isAdmissible hf z).hasFDerivAt.hasFDerivWithinAt)).mp
    hf.convexOn
  intro x'
  simpa only [TauCeti.strongDualPairing_apply] using htan x' (mem_univ x') x (mem_univ x)

/-- Every admissible Bregman generator is strictly convex on `Set.univ`. -/
theorem strictConvexOn_univ_of_isAdmissible (hf : IsAdmissibleBregmanGenerator f) :
    StrictConvexOn ℝ Set.univ f :=
  (isLegendreBanach_iff.mp hf.legendre).2.2.2 Set.univ convex_univ fun x _ ↦
    ⟨fderiv ℝ f x, fderiv_mem_subdifferential_of_isAdmissible hf x⟩

/-- The Bregman divergence of an admissible generator is everywhere nonnegative. -/
theorem bregmanDivergence_nonneg_of_isAdmissible (hf : IsAdmissibleBregmanGenerator f)
    (x y : E) : 0 ≤ bregmanDivergence f x y :=
  (convexOn_univ_iff_bregmanDivergence_nonneg (differentiable_of_isAdmissible hf)).mp
    hf.convexOn x y

/-- The Bregman divergence of an admissible generator is strictly positive off the diagonal. -/
theorem bregmanDivergence_pos_iff_of_isAdmissible (hf : IsAdmissibleBregmanGenerator f)
    {x y : E} : 0 < bregmanDivergence f x y ↔ x ≠ y :=
  ⟨fun h hxy ↦ by subst hxy; rw [bregmanDivergence_self] at h; exact lt_irrefl 0 h,
    (strictConvexOn_univ_iff_bregmanDivergence_pos (differentiable_of_isAdmissible hf)).mp
      (strictConvexOn_univ_of_isAdmissible hf) x y⟩

/-- The Bregman divergence of an admissible generator vanishes if and only if `x = y`. -/
theorem bregmanDivergence_eq_zero_iff_of_isAdmissible (hf : IsAdmissibleBregmanGenerator f)
    {x y : E} : bregmanDivergence f x y = 0 ↔ x = y :=
  ⟨fun h ↦ by by_contra hne; linarith [(bregmanDivergence_pos_iff_of_isAdmissible hf).mpr hne],
    fun h ↦ h ▸ bregmanDivergence_self f _⟩

/-- Injectivity of `fderiv ℝ f` for an admissible Bregman generator. -/
theorem fderiv_injective_of_isAdmissible (hf : IsAdmissibleBregmanGenerator f) :
    Function.Injective (fderiv ℝ f) := by
  have hmono := (strictConvexOn_iff_fderiv_strictMono_of_hasFDerivWithinAt convex_univ
    (fun z _ ↦ (differentiable_of_isAdmissible hf z).hasFDerivAt.hasFDerivWithinAt)).mp
    (strictConvexOn_univ_of_isAdmissible hf)
  intro x y hxy
  by_contra hne
  have hpos := hmono x (mem_univ x) y (mem_univ y) hne
  rw [hxy, sub_self, zero_apply] at hpos
  exact lt_irrefl (0 : ℝ) hpos

private lemma isNormCoerciveOn_sub_dual_add_const (hf : IsStronglyCoercive f)
    (xStar : StrongDual ℝ E) (c : ℝ) (D : Set E) :
    TauCeti.IsNormCoerciveOn (fun z : E ↦ ((f z - xStar z + c : ℝ) : EReal)) D := by
  rw [TauCeti.isNormCoerciveOn_iff]
  intro t
  obtain ⟨R₀, hR₀⟩ := (isStronglyCoercive_iff.mp hf) (‖xStar‖ + 1)
  rw [Metric.isBounded_iff_subset_closedBall (0 : E)]
  refine ⟨max R₀ (max (t - c) 0), fun z hz ↦ mem_closedBall_zero_iff.mpr ?_⟩
  by_contra! hgt
  have hf_ge := hR₀ z ((le_max_left _ _).trans hgt.le)
  have htc_lt : t - c < ‖z‖ := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hgt
  have hx_le : xStar z ≤ ‖xStar‖ * ‖z‖ := (le_abs_self _).trans (xStar.le_opNorm z)
  linarith [EReal.coe_le_coe_iff.mp hz.2]

/-- Surjectivity of `fderiv ℝ f` onto `StrongDual ℝ E` in a reflexive Banach space, proved by
minimizing `z ↦ f z - xStar z` via strong coercivity and Tonelli's direct method. -/
theorem fderiv_surjective_of_isAdmissible
    (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    (hf : IsAdmissibleBregmanGenerator f) : Function.Surjective (fderiv ℝ f) := by
  have : CompleteSpace E := TauCeti.completeSpace_of_surjective_inclusionInDoubleDual hRefl
  intro xStar
  let g : E → ℝ := fun z ↦ f z - xStar z
  have hg_conv : ConvexOn ℝ Set.univ g :=
    hf.convexOn.sub (xStar.toLinearMap.concaveOn convex_univ)
  have hg_epi : Convex ℝ {p : E × ℝ | ((g p.1 : ℝ) : EReal) ≤ p.2} := by
    simpa only [mem_univ, true_and, EReal.coe_le_coe_iff] using hg_conv.convex_epigraph
  have hg_lsc : LowerSemicontinuous (fun z ↦ (g z : EReal)) :=
    (continuous_coe_real_ereal.comp
      ((continuous_of_isAdmissible hf).sub xStar.continuous)).lowerSemicontinuous
  have hg_coerc : TauCeti.IsNormCoerciveOn (fun z : E ↦ (g z : EReal)) Set.univ := by
    simpa only [g, add_zero] using
      isNormCoerciveOn_sub_dual_add_const hf.stronglyCoercive xStar 0 univ
  obtain ⟨x₀, -, hmin_ereal, -⟩ := TauCeti.exists_isMinOn_of_convex_epigraph hRefl
    univ_nonempty isClosed_univ convex_univ hg_epi hg_lsc (Or.inr hg_coerc)
  have hmin : IsMinOn g Set.univ x₀ :=
    isMinOn_iff.mpr fun z hz ↦ EReal.coe_le_coe_iff.mp (isMinOn_iff.mp hmin_ereal z hz)
  have hfermat : fderiv ℝ g x₀ = 0 := (hmin.isLocalMin univ_mem).fderiv_eq_zero
  have hg_deriv : HasFDerivAt g (fderiv ℝ f x₀ - xStar) x₀ :=
    (differentiable_of_isAdmissible hf x₀).hasFDerivAt.sub xStar.hasFDerivAt
  rw [hg_deriv.fderiv, sub_eq_zero] at hfermat
  exact ⟨x₀, hfermat⟩

/-- For an admissible Bregman generator on a reflexive space, `fderiv ℝ f : E → StrongDual ℝ E` is
a bijection (`\label{lem:bregman-facts}`, part (1)). -/
theorem fderiv_bijective_of_isAdmissible
    (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    (hf : IsAdmissibleBregmanGenerator f) : Function.Bijective (fderiv ℝ f) :=
  ⟨fderiv_injective_of_isAdmissible hf, fderiv_surjective_of_isAdmissible hRefl hf⟩

/-- Inverse gradient map `(∇f)⁻¹ : StrongDual ℝ E → E`, defined via `Function.invFun`. -/
noncomputable def bregmanDualGrad (f : E → ℝ) (xStar : StrongDual ℝ E) : E :=
  Function.invFun (fderiv ℝ f) xStar

/-- Definitional unfolding of `bregmanDualGrad`. -/
theorem bregmanDualGrad_def (f : E → ℝ) (xStar : StrongDual ℝ E) :
    bregmanDualGrad f xStar = Function.invFun (fderiv ℝ f) xStar := by
  rfl

/-- Right inverse identity `fderiv ℝ f (bregmanDualGrad f xStar) = xStar`. -/
theorem fderiv_bregmanDualGrad
    (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    (hf : IsAdmissibleBregmanGenerator f) (xStar : StrongDual ℝ E) :
    fderiv ℝ f (bregmanDualGrad f xStar) = xStar :=
  Function.invFun_eq (fderiv_surjective_of_isAdmissible hRefl hf xStar)

/-- Left inverse identity `bregmanDualGrad f (fderiv ℝ f x) = x`. -/
theorem bregmanDualGrad_fderiv (hf : IsAdmissibleBregmanGenerator f) (x : E) :
    bregmanDualGrad f (fderiv ℝ f x) = x :=
  Function.leftInverse_invFun (fderiv_injective_of_isAdmissible hf) x

/-- On a reflexive space, `bregmanDualGrad f : StrongDual ℝ E → E` is a bijection. -/
theorem bregmanDualGrad_bijective
    (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    (hf : IsAdmissibleBregmanGenerator f) : Function.Bijective (bregmanDualGrad f) :=
  ⟨fun _ _ h ↦ by simpa only [fderiv_bregmanDualGrad hRefl hf] using congrArg (fderiv ℝ f) h,
    fun x ↦ ⟨fderiv ℝ f x, bregmanDualGrad_fderiv hf x⟩⟩

/-! ### `lem:bregman-facts` Part (1): Boundedness and Uniform Continuity of Gradients -/

/-- Boundedness of `fderiv ℝ f` on closed balls for an admissible Bregman generator
(`\label{lem:bregman-facts}` (1)). -/
theorem isBounded_fderiv_closedBall (hf : IsAdmissibleBregmanGenerator f) (R : ℝ) :
    Bornology.IsBounded (fderiv ℝ f '' Metric.closedBall (0 : E) R) := by
  set R₀ : ℝ := max R 0 + 1
  obtain ⟨M, hM⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp (hf.isBounded_image R₀)
  have hsub := fderiv_mem_subdifferential_of_isAdmissible hf
  rw [Metric.isBounded_iff_subset_closedBall (0 : StrongDual ℝ E)]
  refine ⟨4 * max M 0, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_closedBall_zero_iff] at hx ⊢
  have hx_norm : ‖x‖ ≤ max R 0 := hx.trans (le_max_left R 0)
  have hbound_ball : ∀ z ∈ Metric.closedBall (0 : E) R₀, |f z| ≤ max M 0 := fun z hz ↦
    (Real.norm_eq_abs _ ▸ mem_closedBall_zero_iff.mp (hM ⟨z, hz, rfl⟩)).trans (le_max_left M 0)
  have hfx := hbound_ball x (mem_closedBall_zero_iff.mpr (by linarith))
  have hstep : ∀ w : E, ‖w‖ ≤ 1 → fderiv ℝ f x w ≤ 2 * max M 0 := fun w hw ↦ by
    have hxw := hbound_ball (x + w)
      (mem_closedBall_zero_iff.mpr ((norm_add_le x w).trans (by linarith)))
    have hsub_x := (TauCeti.mem_subdifferential_coe_iff _ f).mp (hsub x) (x + w)
    simp only [add_sub_cancel_left, TauCeti.strongDualPairing_apply] at hsub_x
    linarith [(le_abs_self _).trans hxw, neg_le_of_abs_le hfx]
  refine ContinuousLinearMap.opNorm_le_of_shell zero_lt_one (by positivity)
    (by norm_num : (1 : ℝ) < ‖(2 : ℝ)‖) fun w hw_lo hw_hi ↦ ?_
  have hw_abs : |fderiv ℝ f x w| ≤ 2 * max M 0 :=
    abs_le.mpr ⟨by have := hstep (-w) (by simpa using hw_hi.le); rw [map_neg] at this; linarith,
      hstep w hw_hi.le⟩
  have h2 : (1 / 2 : ℝ) ≤ ‖w‖ := by simpa using hw_lo
  rw [Real.norm_eq_abs]
  nlinarith [le_max_right M 0]

/-- Mean Value Theorem Lipschitz bound on a convex set `s` from a uniform norm bound on the
Fréchet derivative within `s`. -/
theorem lipschitzOnWith_of_isBounded_fderiv {g : E → ℝ} {g' : E → E →L[ℝ] ℝ} {s : Set E}
    {C : ℝ≥0} (hs : Convex ℝ s) (hg : ∀ x ∈ s, HasFDerivWithinAt g (g' x) s x)
    (hbd : ∀ x ∈ s, ‖g' x‖ ≤ (C : ℝ)) : LipschitzOnWith C g s := by
  intro x hx y hy
  have hle := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hg hbd hs hy hx
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
  exact (ENNReal.ofReal_le_ofReal hle).trans_eq
    (by rw [ENNReal.ofReal_mul (NNReal.coe_nonneg C), ENNReal.ofReal_coe_nnreal])

/-- Every admissible Bregman generator is Lipschitz on every closed ball. -/
theorem exists_lipschitzOnWith_closedBall_of_isAdmissible (hf : IsAdmissibleBregmanGenerator f)
    (R : ℝ) : ∃ C : ℝ≥0, LipschitzOnWith C f (Metric.closedBall (0 : E) R) := by
  obtain ⟨M, hM⟩ := (Metric.isBounded_iff_subset_closedBall (0 : StrongDual ℝ E)).mp
    (isBounded_fderiv_closedBall hf R)
  refine ⟨⟨max M 0, le_max_right M 0⟩, lipschitzOnWith_of_isBounded_fderiv (convex_closedBall 0 R)
    (fun x _ ↦ (differentiable_of_isAdmissible hf x).hasFDerivAt.hasFDerivWithinAt) fun x hx ↦ ?_⟩
  exact (mem_closedBall_zero_iff.mp (hM ⟨x, hx, rfl⟩)).trans (le_max_left M 0)

/-- Uniform norm-to-norm continuity of `fderiv ℝ f` on bounded closed balls
(`\label{lem:bregman-facts}` (1)). -/
theorem uniformContinuousOn_fderiv_closedBall (hf : IsAdmissibleBregmanGenerator f) (R : ℝ) :
    UniformContinuousOn (fderiv ℝ f) (Metric.closedBall (0 : E) R) := by
  set R₀ : ℝ := max R 0 + 1
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_closedBall_of_isAdmissible hf R₀
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  obtain ⟨t₀, ht₀, ht₀_bd⟩ :=
    (isUniformlyFDerivOnBounded_iff.mp hf.uniformlyFDeriv).2 R₀ (by positivity) (ε / 6)
      (by positivity)
  set t : ℝ := min 1 t₀
  have ht_pos : 0 < t := lt_min one_pos ht₀
  set δ : ℝ := t * ε / (12 * ((L : ℝ) + 1))
  refine ⟨δ, by positivity, fun x hx y hy hxy ↦ ?_⟩
  rw [dist_eq_norm] at hxy ⊢
  rw [mem_closedBall_zero_iff] at hx hy
  have hxR : ‖x‖ ≤ max R 0 := hx.trans (le_max_left R 0)
  have hyR : ‖y‖ ≤ max R 0 := hy.trans (le_max_left R 0)
  have hx_mem : x ∈ Metric.closedBall (0 : E) R₀ := mem_closedBall_zero_iff.mpr (by linarith)
  have hy_mem : y ∈ Metric.closedBall (0 : E) R₀ := mem_closedBall_zero_iff.mpr (by linarith)
  have hnorm_le : ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ 4 * (L : ℝ) * ‖x - y‖ / t + ε / 3 := by
    refine ContinuousLinearMap.opNorm_le_of_shell ht_pos (by positivity)
      (by norm_num : (1 : ℝ) < ‖(2 : ℝ)‖) fun h hh_lo hh_hi ↦ ?_
    have hh_le1 : ‖h‖ ≤ 1 := hh_hi.le.trans (min_le_left 1 t₀)
    have hxh : x + h ∈ Metric.closedBall (0 : E) R₀ :=
      mem_closedBall_zero_iff.mpr ((norm_add_le x h).trans (by linarith))
    have hyh : y + h ∈ Metric.closedBall (0 : E) R₀ :=
      mem_closedBall_zero_iff.mpr ((norm_add_le y h).trans (by linarith))
    have hux := ht₀_bd x hx_mem h (hh_hi.le.trans (min_le_right 1 t₀))
    have huy := ht₀_bd y hy_mem h (hh_hi.le.trans (min_le_right 1 t₀))
    have hlip_h : |f (x + h) - f (y + h)| ≤ (L : ℝ) * ‖x - y‖ := by
      simpa only [Real.dist_eq, dist_eq_norm, Real.norm_eq_abs, add_sub_add_right_eq_sub] using
        hL.dist_le_mul (x + h) hxh (y + h) hyh
    have hlip_0 : |f x - f y| ≤ (L : ℝ) * ‖x - y‖ := by
      simpa only [Real.dist_eq, dist_eq_norm, Real.norm_eq_abs] using
        hL.dist_le_mul x hx_mem y hy_mem
    have h2 : t / 2 ≤ ‖h‖ := by simpa using hh_lo
    have h1 : 1 ≤ 2 / t * ‖h‖ := by rw [div_mul_eq_mul_div, one_le_div ht_pos]; linarith
    have h4 : 2 * (L : ℝ) * ‖x - y‖ ≤ (4 * (L : ℝ) * ‖x - y‖ / t) * ‖h‖ :=
      calc 2 * (L : ℝ) * ‖x - y‖ = (2 * (L : ℝ) * ‖x - y‖) * 1 := (mul_one _).symm
        _ ≤ (2 * (L : ℝ) * ‖x - y‖) * (2 / t * ‖h‖) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (4 * (L : ℝ) * ‖x - y‖ / t) * ‖h‖ := by ring
    rw [Real.norm_eq_abs, show (fderiv ℝ f x - fderiv ℝ f y) h =
      (f (x + h) - f (y + h)) - (f x - f y) - (f (x + h) - f x - fderiv ℝ f x h) +
        (f (y + h) - f y - fderiv ℝ f y h) by rw [sub_apply]; ring]
    linarith [abs_add_le ((f (x + h) - f (y + h)) - (f x - f y) -
      (f (x + h) - f x - fderiv ℝ f x h)) (f (y + h) - f y - fderiv ℝ f y h),
      abs_sub ((f (x + h) - f (y + h)) - (f x - f y)) (f (x + h) - f x - fderiv ℝ f x h),
      abs_sub (f (x + h) - f (y + h)) (f x - f y)]
  have hmul : 4 * (L : ℝ) * ‖x - y‖ < 4 * ((L : ℝ) + 1) * δ :=
    (mul_le_mul_of_nonneg_right (by gcongr; exact (lt_add_one _).le) (norm_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_left hxy (by positivity))
  have hfirst : 4 * (L : ℝ) * ‖x - y‖ / t < ε / 3 :=
    (div_lt_div_of_pos_right hmul ht_pos).trans_eq
      (by dsimp only [δ]; field_simp [ht_pos.ne', (show (L : ℝ) + 1 ≠ 0 by positivity)]; ring)
  linarith

/-- Boundedness of `bregmanDualGrad f` on closed balls in `StrongDual ℝ E`
(`\label{lem:bregman-facts}` (1)). -/
theorem isBounded_bregmanDualGrad_closedBall
    (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    (hf : IsAdmissibleBregmanGenerator f) (R : ℝ) :
    Bornology.IsBounded (bregmanDualGrad f '' Metric.closedBall (0 : StrongDual ℝ E) R) := by
  obtain ⟨R₀, hR₀⟩ := (isStronglyCoercive_iff.mp hf.stronglyCoercive) (max R 0 + 1)
  rw [Metric.isBounded_iff_subset_closedBall (0 : E)]
  refine ⟨max R₀ (|f 0| + 1), ?_⟩
  rintro _ ⟨xStar, hxStar, rfl⟩
  rw [mem_closedBall_zero_iff] at hxStar ⊢
  set y : E := bregmanDualGrad f xStar
  have hsub := (TauCeti.mem_subdifferential_coe_iff _ f).mp
    (fderiv_mem_subdifferential_of_isAdmissible hf y) 0
  rw [fderiv_bregmanDualGrad hRefl hf xStar, TauCeti.strongDualPairing_apply,
    zero_sub, map_neg] at hsub
  have hx_bound : xStar y ≤ max R 0 * ‖y‖ :=
    ((le_abs_self _).trans (xStar.le_opNorm y)).trans
      (mul_le_mul_of_nonneg_right (hxStar.trans (le_max_left R 0)) (norm_nonneg y))
  by_contra! hgt
  have hcoerc := hR₀ y ((le_max_left _ _).trans hgt.le)
  have hy_f0 : |f 0| + 1 < ‖y‖ := (le_max_right _ _).trans_lt hgt
  linarith [le_abs_self (f 0)]

private lemma two_mul_delta_le_bregmanDivergence_of_uniformlyConvex
    (hf : IsAdmissibleBregmanGenerator f) {R ε δ : ℝ}
    (huc : ∀ x ∈ Metric.closedBall (0 : E) R, ∀ y ∈ Metric.closedBall (0 : E) R, ε ≤ ‖x - y‖ →
      f ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) ≤ (1 / 2 : ℝ) * f x + (1 / 2 : ℝ) * f y - δ)
    {x y : E} (hx : x ∈ Metric.closedBall (0 : E) R) (hy : y ∈ Metric.closedBall (0 : E) R)
    (hxy : ε ≤ ‖x - y‖) : 2 * δ ≤ bregmanDivergence f x y := by
  have hmid := huc x hx y hy hxy
  have htan := (TauCeti.mem_subdifferential_coe_iff _ f).mp
    (fderiv_mem_subdifferential_of_isAdmissible hf y) ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y)
  have hmy : ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) - y = (1 / 2 : ℝ) • (x - y) := by module
  rw [TauCeti.strongDualPairing_apply, hmy, map_smul, smul_eq_mul] at htan
  rw [bregmanDivergence_def]; linarith

/-- Uniform norm-to-norm continuity of `bregmanDualGrad f` on bounded closed balls
(`\label{lem:bregman-facts}` (1)). -/
theorem uniformContinuousOn_bregmanDualGrad_closedBall
    (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    (hf : IsAdmissibleBregmanGenerator f) (R : ℝ) :
    UniformContinuousOn (bregmanDualGrad f) (Metric.closedBall (0 : StrongDual ℝ E) R) := by
  obtain ⟨R₀, hR₀⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp
    (isBounded_bregmanDualGrad_closedBall hRefl hf R)
  set R₁ : ℝ := max R₀ 1
  have hR₁_pos : 0 < R₁ := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hmem_R₁ : ∀ xStar ∈ Metric.closedBall (0 : StrongDual ℝ E) R,
      bregmanDualGrad f xStar ∈ Metric.closedBall (0 : E) R₁ := fun xStar hxStar ↦
    mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp (hR₀ ⟨xStar, hxStar, rfl⟩)).trans
      (le_max_left R₀ 1))
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, huc⟩ := (isUniformlyConvexOnBounded_iff.mp hf.uniformlyConvex) R₁ hR₁_pos ε hε
  refine ⟨δ / R₁, div_pos hδ hR₁_pos, fun xStar hxStar yStar hyStar hdist ↦ ?_⟩
  rw [dist_eq_norm] at hdist ⊢
  by_contra! hge
  set x : E := bregmanDualGrad f xStar
  set y : E := bregmanDualGrad f yStar
  have hx_mem := hmem_R₁ xStar hxStar
  have hy_mem := hmem_R₁ yStar hyStar
  have htwo_le := two_mul_delta_le_bregmanDivergence_of_uniformlyConvex hf huc hx_mem hy_mem hge
  have hdiv_nn := bregmanDivergence_nonneg_of_isAdmissible hf y x
  have hsymm := bregmanDivergence_add_symm f x y
  rw [fderiv_bregmanDualGrad hRefl hf xStar, fderiv_bregmanDualGrad hRefl hf yStar] at hsymm
  have hpair_le : (xStar - yStar) (x - y) ≤ ‖xStar - yStar‖ * ‖x - y‖ :=
    (le_abs_self _).trans ((xStar - yStar).le_opNorm (x - y))
  have hxy_le : ‖x - y‖ ≤ 2 * R₁ := (norm_sub_le x y).trans
    (by linarith [mem_closedBall_zero_iff.mp hx_mem, mem_closedBall_zero_iff.mp hy_mem])
  have hbound : 2 * δ ≤ ‖xStar - yStar‖ * (2 * R₁) := by
    linarith [mul_le_mul_of_nonneg_left hxy_le (norm_nonneg (xStar - yStar))]
  have hlt : ‖xStar - yStar‖ * (2 * R₁) < 2 * δ :=
    (mul_lt_mul_of_pos_right hdist (by positivity)).trans_eq (by field_simp [hR₁_pos.ne'])
  linarith

/-- Fenchel-Young equality at any gradient point `fderiv ℝ f x`. -/
theorem fenchelConjReal_fderiv_eq (hf : IsAdmissibleBregmanGenerator f) (x : E) :
    fenchelConjReal f (fderiv ℝ f x) = fderiv ℝ f x x - f x := by
  have hfy := TauCeti.toReal_add_toReal_fenchelConjugate_eq_of_mem_subdifferential
    TauCeti.strongDualPairing (fderiv_mem_subdifferential_of_isAdmissible hf x)
  rw [EReal.toReal_coe, TauCeti.strongDualPairing_apply, ← fenchelConjReal_def] at hfy
  linarith

/-- Fenchel-Young formula `f*(x*) = x*(∇f⁻¹ x*) - f(∇f⁻¹ x*)`. -/
theorem fenchelConjReal_eq_eval_sub
    (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    (hf : IsAdmissibleBregmanGenerator f) (xStar : StrongDual ℝ E) :
    fenchelConjReal f xStar = xStar (bregmanDualGrad f xStar) - f (bregmanDualGrad f xStar) := by
  simpa only [fderiv_bregmanDualGrad hRefl hf xStar] using
    fenchelConjReal_fderiv_eq hf (bregmanDualGrad f xStar)

/-- Fréchet differentiability of `fenchelConjReal f` with derivative
`inclusionInDoubleDual ℝ E (bregmanDualGrad f xStar)` (`∇f* = (∇f)⁻¹`,
`\label{lem:bregman-facts}` (1)). -/
theorem hasFDerivAt_fenchelConjReal
    (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    (hf : IsAdmissibleBregmanGenerator f) (xStar : StrongDual ℝ E) :
    HasFDerivAt (fenchelConjReal f)
      (NormedSpace.inclusionInDoubleDual ℝ E (bregmanDualGrad f xStar)) xStar := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ_pos, huc⟩ := Metric.uniformContinuousOn_iff.mp
    (uniformContinuousOn_bregmanDualGrad_closedBall hRefl hf (‖xStar‖ + 1)) c hc
  filter_upwards [Metric.ball_mem_nhds xStar (lt_min one_pos hδ_pos)] with yStar hyStar
  have hy_dist : dist yStar xStar < min 1 δ := Metric.mem_ball.mp hyStar
  have hyStar_ball : yStar ∈ Metric.closedBall (0 : StrongDual ℝ E) (‖xStar‖ + 1) := by
    rw [mem_closedBall_zero_iff]
    have h1 : ‖yStar - xStar‖ ≤ 1 := by
      simpa [dist_eq_norm] using hy_dist.le.trans (min_le_left 1 δ)
    exact (calc ‖yStar‖ = ‖xStar + (yStar - xStar)‖ := by abel_nf
      _ ≤ ‖xStar‖ + ‖yStar - xStar‖ := norm_add_le _ _).trans (by linarith)
  have hy_close : ‖bregmanDualGrad f yStar - bregmanDualGrad f xStar‖ < c := by
    simpa only [dist_eq_norm] using huc yStar hyStar_ball xStar
      (mem_closedBall_zero_iff.mpr (by linarith)) (hy_dist.trans_le (min_le_right 1 δ))
  set x : E := bregmanDualGrad f xStar
  set y : E := bregmanDualGrad f yStar
  have hinc : NormedSpace.inclusionInDoubleDual ℝ E x (yStar - xStar) = (yStar - xStar) x := rfl
  have hrem_eq : fenchelConjReal f yStar - fenchelConjReal f xStar -
      NormedSpace.inclusionInDoubleDual ℝ E x (yStar - xStar) = bregmanDivergence f x y := by
    rw [fenchelConjReal_eq_eval_sub hRefl hf yStar, fenchelConjReal_eq_eval_sub hRefl hf xStar,
      hinc, sub_apply, bregmanDivergence_def, fderiv_bregmanDualGrad hRefl hf yStar, map_sub]
    ring
  have hsymm := bregmanDivergence_add_symm f x y
  rw [fderiv_bregmanDualGrad hRefl hf xStar, fderiv_bregmanDualGrad hRefl hf yStar] at hsymm
  have hpair : (xStar - yStar) (x - y) ≤ ‖yStar - xStar‖ * ‖y - x‖ := by
    have hneg : (xStar - yStar) (x - y) = (yStar - xStar) (y - x) := by
      simp only [sub_apply, map_sub]; ring
    exact hneg ▸ (le_abs_self _).trans ((yStar - xStar).le_opNorm (y - x))
  rw [hrem_eq, Real.norm_eq_abs, abs_of_nonneg (bregmanDivergence_nonneg_of_isAdmissible hf x y)]
  linarith [bregmanDivergence_nonneg_of_isAdmissible hf y x,
    mul_le_mul_of_nonneg_right hy_close.le (norm_nonneg (yStar - xStar))]

/-- Exact formula for `fderiv ℝ (fenchelConjReal f) xStar`. -/
theorem fderiv_fenchelConjReal_eq
    (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    (hf : IsAdmissibleBregmanGenerator f) (xStar : StrongDual ℝ E) :
    fderiv ℝ (fenchelConjReal f) xStar =
      NormedSpace.inclusionInDoubleDual ℝ E (bregmanDualGrad f xStar) :=
  (hasFDerivAt_fenchelConjReal hRefl hf xStar).fderiv

/-- Boundedness of `fderiv ℝ (fenchelConjReal f)` on closed balls in `StrongDual ℝ E`
(`\label{lem:bregman-facts}` (1)). -/
theorem isBounded_fderiv_fenchelConjReal_closedBall
    (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    (hf : IsAdmissibleBregmanGenerator f) (R : ℝ) :
    Bornology.IsBounded
      (fderiv ℝ (fenchelConjReal f) '' Metric.closedBall (0 : StrongDual ℝ E) R) := by
  obtain ⟨M, hM⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp
    (isBounded_bregmanDualGrad_closedBall hRefl hf R)
  rw [Metric.isBounded_iff_subset_closedBall (0 : StrongDual ℝ (StrongDual ℝ E))]
  refine ⟨M, ?_⟩
  rintro _ ⟨xStar, hxStar, rfl⟩
  have hnorm : ‖NormedSpace.inclusionInDoubleDual ℝ E (bregmanDualGrad f xStar)‖ =
      ‖bregmanDualGrad f xStar‖ := (NormedSpace.inclusionInDoubleDualLi ℝ (E := E)).norm_map _
  rw [mem_closedBall_zero_iff, fderiv_fenchelConjReal_eq hRefl hf xStar, hnorm]
  exact mem_closedBall_zero_iff.mp (hM ⟨xStar, hxStar, rfl⟩)

/-- Uniform norm-to-norm continuity of `fderiv ℝ (fenchelConjReal f)` on bounded closed balls
(`\label{lem:bregman-facts}` (1)). -/
theorem uniformContinuousOn_fderiv_fenchelConjReal_closedBall
    (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    (hf : IsAdmissibleBregmanGenerator f) (R : ℝ) :
    UniformContinuousOn (fderiv ℝ (fenchelConjReal f))
      (Metric.closedBall (0 : StrongDual ℝ E) R) := by
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp
    (uniformContinuousOn_bregmanDualGrad_closedBall hRefl hf R) ε hε
  refine ⟨δ, hδ, fun xStar hxStar yStar hyStar hdist ↦ ?_⟩
  have hnorm : ‖NormedSpace.inclusionInDoubleDual ℝ E
      (bregmanDualGrad f xStar - bregmanDualGrad f yStar)‖ =
      ‖bregmanDualGrad f xStar - bregmanDualGrad f yStar‖ :=
    (NormedSpace.inclusionInDoubleDualLi ℝ (E := E)).norm_map _
  rw [dist_eq_norm, fderiv_fenchelConjReal_eq hRefl hf xStar,
    fderiv_fenchelConjReal_eq hRefl hf yStar, ← map_sub, hnorm]
  simpa only [dist_eq_norm] using huc xStar hxStar yStar hyStar hdist

/-! ### `lem:bregman-facts` Part (2): Bregman Projections and Pythagorean Inequality -/

/-- Existence and uniqueness of the Bregman projection `argmin_{z ∈ D} D_f(z, x)` for any
nonempty closed convex set `D : Set E` in a reflexive Banach space
(`\label{lem:bregman-facts}` (2)). -/
theorem existsUnique_isMinOn_bregmanDivergence
    (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    (hf : IsAdmissibleBregmanGenerator f) {D : Set E} (hD_ne : D.Nonempty)
    (hD_closed : IsClosed D) (hD_conv : Convex ℝ D) (x : E) :
    ∃! z : E, z ∈ D ∧ IsMinOn (fun w ↦ bregmanDivergence f w x) D z := by
  let g : E → ℝ := fun w ↦ bregmanDivergence f w x
  have hg_eq : g = fun w ↦ f w - (fderiv ℝ f x).toLinearMap w + (fderiv ℝ f x x - f x) := by
    ext w; simp only [g, bregmanDivergence_def, ContinuousLinearMap.coe_coe, map_sub]; ring
  have hg_strict : StrictConvexOn ℝ D g := by
    rw [hg_eq]
    exact (((strictConvexOn_univ_of_isAdmissible hf).subset (subset_univ D) hD_conv).sub_concaveOn
      ((fderiv ℝ f x).toLinearMap.concaveOn hD_conv)).add_const (fderiv ℝ f x x - f x)
  have hg_cont : Continuous g := ((continuous_of_isAdmissible hf).sub continuous_const).sub
    ((fderiv ℝ f x).continuous.comp (continuous_id.sub continuous_const))
  have hg_coerc : TauCeti.IsNormCoerciveOn (fun w : E ↦ (g w : EReal)) D := by
    rw [show (fun w : E ↦ (g w : EReal)) = fun w ↦
        ((f w - fderiv ℝ f x w + (fderiv ℝ f x x - f x) : ℝ) : EReal) from
      funext fun w ↦ by rw [hg_eq]; rfl]
    exact isNormCoerciveOn_sub_dual_add_const hf.stronglyCoercive
      (fderiv ℝ f x) (fderiv ℝ f x x - f x) D
  exact TauCeti.existsUnique_isMinOn_of_strictConvexOn hRefl hD_ne hD_closed hg_strict
    (hg_cont.lowerSemicontinuous.lowerSemicontinuousOn D) (Or.inr hg_coerc)

/-- The Bregman projection `bregmanProj f D x` lies in `D`. -/
theorem bregmanProj_mem
    (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    (hf : IsAdmissibleBregmanGenerator f) {D : Set E} (hD_ne : D.Nonempty)
    (hD_closed : IsClosed D) (hD_conv : Convex ℝ D) (x : E) :
    bregmanProj f D x ∈ D :=
  bregmanProj_mem_of_exists
    (existsUnique_isMinOn_bregmanDivergence hRefl hf hD_ne hD_closed hD_conv x).exists

/-- The Bregman projection `bregmanProj f D x` minimizes `w ↦ bregmanDivergence f w x` on `D`. -/
theorem isMinOn_bregmanProj
    (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    (hf : IsAdmissibleBregmanGenerator f) {D : Set E} (hD_ne : D.Nonempty)
    (hD_closed : IsClosed D) (hD_conv : Convex ℝ D) (x : E) :
    IsMinOn (fun w ↦ bregmanDivergence f w x) D (bregmanProj f D x) :=
  isMinOn_bregmanProj_of_exists
    (existsUnique_isMinOn_bregmanDivergence hRefl hf hD_ne hD_closed hD_conv x).exists

/-- Uniqueness characterization: any `z ∈ D` minimizing `w ↦ bregmanDivergence f w x` on `D`
equals `bregmanProj f D x`. -/
theorem eq_bregmanProj_of_isMinOn
    (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    (hf : IsAdmissibleBregmanGenerator f) {D : Set E} (hD_ne : D.Nonempty)
    (hD_closed : IsClosed D) (hD_conv : Convex ℝ D) {x z : E} (hz : z ∈ D)
    (hmin : IsMinOn (fun w ↦ bregmanDivergence f w x) D z) :
    z = bregmanProj f D x :=
  (existsUnique_isMinOn_bregmanDivergence hRefl hf hD_ne hD_closed hD_conv x).unique ⟨hz, hmin⟩
    ⟨bregmanProj_mem hRefl hf hD_ne hD_closed hD_conv x,
      isMinOn_bregmanProj hRefl hf hD_ne hD_closed hD_conv x⟩

/-- First-order variational inequality for any minimizer of `w ↦ bregmanDivergence f w x` on a
convex set `D`: `(∇f p - ∇f x) (z - p) ≥ 0` for all `z ∈ D`. -/
theorem bregmanDivergence_isMinOn_variational_ineq (hf : IsAdmissibleBregmanGenerator f)
    {D : Set E} (hD_conv : Convex ℝ D) {x p : E} (hp : p ∈ D)
    (hmin : IsMinOn (fun w ↦ bregmanDivergence f w x) D p) {z : E} (hz : z ∈ D) :
    0 ≤ (fderiv ℝ f p - fderiv ℝ f x) (z - p) := by
  let φ : ℝ → ℝ := fun t ↦ bregmanDivergence f (p + t • (z - p)) x
  have hline : HasDerivAt (fun t : ℝ ↦ p + t • (z - p)) (z - p) 0 := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id (0 : ℝ)).smul_const (z - p)).const_add p
  have hf_deriv := HasFDerivAt.comp_hasDerivAt_of_eq 0
    (differentiable_of_isAdmissible hf p).hasFDerivAt hline (by simp)
  have hlin_deriv : HasDerivAt
      (fun t : ℝ ↦ f x + fderiv ℝ f x (p - x) + t * fderiv ℝ f x (z - p))
      (fderiv ℝ f x (z - p)) 0 := by
    simpa only [one_mul, id_eq] using
      ((hasDerivAt_id (0 : ℝ)).mul_const (fderiv ℝ f x (z - p))).const_add
        (f x + fderiv ℝ f x (p - x))
  have hφ_eq : φ = fun t : ℝ ↦
      f (p + t • (z - p)) - (f x + fderiv ℝ f x (p - x) + t * fderiv ℝ f x (z - p)) := by
    ext t
    simp only [φ, bregmanDivergence_def, show p + t • (z - p) - x = (p - x) + t • (z - p) by abel,
      map_add, map_smul, smul_eq_mul]; ring
  have hφ_deriv : HasDerivAt φ ((fderiv ℝ f p - fderiv ℝ f x) (z - p)) 0 := by
    rw [hφ_eq, sub_apply]; exact hf_deriv.sub hlin_deriv
  refine ge_of_tendsto hφ_deriv.tendsto_slope_zero_right ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  have hle : φ 0 ≤ φ t := by
    simpa only [φ, zero_smul, add_zero] using isMinOn_iff.mp hmin (p + t • (z - p))
      (hD_conv.add_smul_sub_mem hp hz ⟨ht.1.le, ht.2.le⟩)
  rw [zero_add, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr ht.1.le) (sub_nonneg.mpr hle)

/-- **Bregman Pythagorean inequality** (`\label{eq:bregman-pythagorean}`,
`\label{lem:bregman-facts}` (2)):
`D_f(z, P_D^f x) + D_f(P_D^f x, x) ≤ D_f(z, x)` for all `z ∈ D`. -/
theorem bregmanDivergence_pythagorean
    (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    (hf : IsAdmissibleBregmanGenerator f) {D : Set E} (hD_ne : D.Nonempty)
    (hD_closed : IsClosed D) (hD_conv : Convex ℝ D) (x : E) {z : E} (hz : z ∈ D) :
    bregmanDivergence f z (bregmanProj f D x) + bregmanDivergence f (bregmanProj f D x) x ≤
      bregmanDivergence f z x := by
  linarith [bregmanDivergence_three_point f z (bregmanProj f D x) x,
    bregmanDivergence_isMinOn_variational_ineq hf hD_conv
      (bregmanProj_mem hRefl hf hD_ne hD_closed hD_conv x)
      (isMinOn_bregmanProj hRefl hf hD_ne hD_closed hD_conv x) hz]

/-! ### `lem:bregman-facts` Part (3): Bregman Convergence Consistency -/

/-- **Bregman convergence consistency** (`\label{eq:bregman-consistency}`,
`\label{lem:bregman-facts}` (3)): for bounded sequences `{x_n}` and `{y_n}`,
`D_f(x_n, y_n) → 0` if and only if `‖x_n - y_n‖ → 0`. -/
theorem tendsto_bregmanDivergence_zero_iff_norm_sub_tendsto_zero
    (hf : IsAdmissibleBregmanGenerator f) {x y : ℕ → E}
    (hx : Bornology.IsBounded (Set.range x)) (hy : Bornology.IsBounded (Set.range y)) :
    Tendsto (fun n ↦ bregmanDivergence f (x n) (y n)) atTop (𝓝 0) ↔
      Tendsto (fun n ↦ ‖x n - y n‖) atTop (𝓝 0) := by
  obtain ⟨R₁, hR₁⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp hx
  obtain ⟨R₂, hR₂⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp hy
  set R : ℝ := max (max R₁ R₂) 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
  have hx_mem : ∀ n, x n ∈ Metric.closedBall (0 : E) R := fun n ↦
    mem_closedBall_zero_iff.mpr <| (mem_closedBall_zero_iff.mp (hR₁ ⟨n, rfl⟩)).trans
      ((le_max_left R₁ R₂).trans (le_max_left _ 1))
  have hy_mem : ∀ n, y n ∈ Metric.closedBall (0 : E) R := fun n ↦
    mem_closedBall_zero_iff.mpr <| (mem_closedBall_zero_iff.mp (hR₂ ⟨n, rfl⟩)).trans
      ((le_max_right R₁ R₂).trans (le_max_left _ 1))
  constructor
  · intro hD
    rw [Metric.tendsto_atTop] at hD ⊢
    intro ε hε
    obtain ⟨δ, hδ, huc⟩ := (isUniformlyConvexOnBounded_iff.mp hf.uniformlyConvex) R hR_pos ε hε
    obtain ⟨N, hN⟩ := hD (2 * δ) (by positivity)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hDn := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (bregmanDivergence_nonneg_of_isAdmissible hf _ _)]
      at hDn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    by_contra! hge
    linarith [two_mul_delta_le_bregmanDivergence_of_uniformlyConvex hf huc
      (hx_mem n) (hy_mem n) hge]
  · intro hnorm
    obtain ⟨L, hL⟩ := exists_lipschitzOnWith_closedBall_of_isAdmissible hf R
    obtain ⟨M, hM⟩ := (Metric.isBounded_iff_subset_closedBall (0 : StrongDual ℝ E)).mp
      (isBounded_fderiv_closedBall hf R)
    have hbound : ∀ n, bregmanDivergence f (x n) (y n) ≤ ((L : ℝ) + max M 0) * ‖x n - y n‖ := by
      intro n
      have hlip : |f (x n) - f (y n)| ≤ (L : ℝ) * ‖x n - y n‖ := by
        simpa only [Real.dist_eq, dist_eq_norm, Real.norm_eq_abs] using
          hL.dist_le_mul (x n) (hx_mem n) (y n) (hy_mem n)
      have hgrad_le : ‖fderiv ℝ f (y n)‖ ≤ max M 0 :=
        (mem_closedBall_zero_iff.mp (hM ⟨y n, hy_mem n, rfl⟩)).trans (le_max_left M 0)
      have hpair : |fderiv ℝ f (y n) (x n - y n)| ≤ max M 0 * ‖x n - y n‖ :=
        (Real.norm_eq_abs _).symm.le.trans <| ((fderiv ℝ f (y n)).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right hgrad_le (norm_nonneg _))
      rw [bregmanDivergence_def]
      linarith [(le_abs_self _).trans hlip, (abs_le.mp hpair).1]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using (tendsto_const_nhds (x := (L : ℝ) + max M 0)).mul hnorm)
      (fun n ↦ bregmanDivergence_nonneg_of_isAdmissible hf (x n) (y n)) hbound

/-! ### Primal-Dual Identity (`eq:V-identity`) and Cut Orientation (`rem:orientation`) -/

/-- Primal-dual Bregman identity:
`bregmanV f x xStar = bregmanDivergence f x (bregmanDualGrad f xStar)`. -/
theorem bregmanV_eq_bregmanDivergence
    (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    (hf : IsAdmissibleBregmanGenerator f) (x : E) (xStar : StrongDual ℝ E) :
    bregmanV f x xStar = bregmanDivergence f x (bregmanDualGrad f xStar) := by
  rw [bregmanV_def, fenchelConjReal_eq_eval_sub hRefl hf xStar, bregmanDivergence_def,
    fderiv_bregmanDualGrad hRefl hf xStar, map_sub]; ring

/-- The Fenchel conjugate `fenchelConjReal f : StrongDual ℝ E → ℝ` is convex on `Set.univ`. -/
theorem convexOn_fenchelConjReal
    (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    (hf : IsAdmissibleBregmanGenerator f) : ConvexOn ℝ Set.univ (fenchelConjReal f) := by
  let F : StrongDual ℝ E → EReal :=
    TauCeti.fenchelConjugate TauCeti.strongDualPairing (fun x : E ↦ (f x : EReal))
  have htop : {xStar : StrongDual ℝ E | F xStar ≠ ⊤} = Set.univ := by
    ext xStar; simp only [mem_ofPred_eq, mem_univ, iff_true]
    have hmem := fderiv_mem_subdifferential_of_isAdmissible hf (bregmanDualGrad f xStar)
    rw [fderiv_bregmanDualGrad hRefl hf xStar] at hmem
    exact TauCeti.fenchelConjugate_ne_top_of_mem_subdifferential TauCeti.strongDualPairing hmem
  have hconv := TauCeti.convexOn_toReal
    (TauCeti.convex_epigraph_fenchelConjugate TauCeti.strongDualPairing
      (fun x : E ↦ (f x : EReal)))
    (TauCeti.fenchelConjugate_ne_bot TauCeti.strongDualPairing (EReal.coe_ne_top (f 0)))
  rw [htop] at hconv
  rwa [show fenchelConjReal f = fun xStar ↦ (F xStar).toReal from funext (fenchelConjReal_def f)]

/-- Convexity of `xStar ↦ bregmanV f x xStar` on `Set.univ`. -/
theorem convexOn_bregmanV_right
    (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    (hf : IsAdmissibleBregmanGenerator f) (x : E) :
    ConvexOn ℝ Set.univ (fun xStar : StrongDual ℝ E ↦ bregmanV f x xStar) := by
  have heq : (fun xStar : StrongDual ℝ E ↦ bregmanV f x xStar) = fun xStar ↦
      fenchelConjReal f xStar + (-NormedSpace.inclusionInDoubleDual ℝ E x xStar + f x) := by
    ext xStar; have hinc : NormedSpace.inclusionInDoubleDual ℝ E x xStar = xStar x := rfl
    rw [bregmanV_def, hinc]; ring
  rw [heq]
  exact (convexOn_fenchelConjReal hRefl hf).add
    (((-(NormedSpace.inclusionInDoubleDual ℝ E x).toLinearMap).convexOn convex_univ).add_const
      (f x))

private lemma half_norm_sq_unit_bound {y h : E} (hy0 : y ≠ 0) (hh0 : h ≠ 0) {c : ℝ} (hc : 0 < c)
    (hsmooth : NormedSpace.modulusOfSmoothness E (‖h‖ / ‖y‖) ≤ (c / (6 * ‖y‖)) * (‖h‖ / ‖y‖))
    (htau_le_1 : ‖h‖ / ‖y‖ ≤ 1) (htau_le_c : ‖h‖ / ‖y‖ ≤ c / (2 * ‖y‖)) :
    (1 / 2 : ℝ) * (‖y + h‖ ^ 2 + ‖y - h‖ ^ 2) - ‖y‖ ^ 2 ≤ c * ‖h‖ := by
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh0
  set τ : ℝ := ‖h‖ / ‖y‖
  have hτ_nn : 0 ≤ τ := (div_pos hh_pos hy_pos).le
  set u : E := ‖y‖⁻¹ • y
  set v : E := ‖h‖⁻¹ • h
  have hu_norm : ‖u‖ = 1 := by simp [u, norm_smul, hy0]
  have hv_norm : ‖v‖ = 1 := by simp [v, norm_smul, hh0]
  have hys : ‖y‖ • u = y := by simp [u, smul_smul, hy_pos.ne']
  have hhs : (‖y‖ * τ) • v = h := by
    rw [mul_div_cancel₀ ‖h‖ hy_pos.ne']; simp [v, smul_smul, hh_pos.ne']
  set a : ℝ := ‖u + τ • v‖
  set b : ℝ := ‖u - τ • v‖
  have hab_mod := NormedSpace.le_modulusOfSmoothness E (τ := τ) hu_norm.le hv_norm.le
  have hab_ge : 1 ≤ (a + b) / 2 := by
    have h2 : (2 : ℝ) ≤ a + b := (by simp [norm_smul, hu_norm] : (2 : ℝ) = ‖(2 : ℝ) • u‖).trans_le
      ((congrArg norm (by rw [two_smul]; abel : (2 : ℝ) • u = (u + τ • v) + (u - τ • v))).trans_le
        (norm_add_le _ _))
    linarith
  have ha_le : a ≤ 1 + τ :=
    (norm_add_le u (τ • v)).trans_eq (by simp [hu_norm, hv_norm, norm_smul, hτ_nn])
  have hb_le : b ≤ 1 + τ :=
    (norm_sub_le u (τ • v)).trans_eq (by simp [hu_norm, hv_norm, norm_smul, hτ_nn])
  have hab_diff : |a - b| ≤ 2 * τ := by
    have hn : ‖(2 * τ) • v‖ = 2 * τ := by simp [norm_smul, hv_norm, hτ_nn]
    have h1 := (norm_sub_norm_le (u + τ • v) (u - τ • v)).trans_eq (by
      rw [show (u + τ • v) - (u - τ • v) = (2 * τ) • v by rw [mul_smul, two_smul]; abel, hn])
    have h2 := (norm_sub_norm_le (u - τ • v) (u + τ • v)).trans_eq (by
      rw [show (u - τ • v) - (u + τ • v) = -((2 * τ) • v) by rw [mul_smul, two_smul]; abel,
        norm_neg, hn])
    exact abs_le.mpr ⟨by linarith, h1⟩
  have hab_sq_diff : ((a - b) / 2) ^ 2 ≤ τ ^ 2 := by
    simpa only [div_pow, sq_abs] using
      pow_le_pow_left₀ (div_nonneg (abs_nonneg _) zero_le_two) (by linarith : |a - b| / 2 ≤ τ) 2
  have hunit_bound : (a ^ 2 + b ^ 2) / 2 - 1 ≤ (c / ‖y‖) * τ := by
    have hid : (a ^ 2 + b ^ 2) / 2 - 1 =
        ((a + b) / 2 - 1) * ((a + b) / 2 + 1) + ((a - b) / 2) ^ 2 := by ring
    have hprod1 : ((a + b) / 2 - 1) * ((a + b) / 2 + 1) ≤ ((c / (6 * ‖y‖)) * τ) * 3 :=
      mul_le_mul (hab_mod.trans hsmooth) (by linarith) (by linarith) (by positivity)
    have htau_sq : τ ^ 2 ≤ (c / (2 * ‖y‖)) * τ :=
      (sq τ).symm ▸ mul_le_mul_of_nonneg_right htau_le_c hτ_nn
    have halg : ((c / (6 * ‖y‖)) * τ) * 3 + (c / (2 * ‖y‖)) * τ = (c / ‖y‖) * τ := by
      field_simp [hy_pos.ne']; ring
    linarith
  have hsym_eq : (1 / 2 : ℝ) * (‖y + h‖ ^ 2 + ‖y - h‖ ^ 2) - ‖y‖ ^ 2 =
      ‖y‖ ^ 2 * ((a ^ 2 + b ^ 2) / 2 - 1) := by
    rw [show y + h = ‖y‖ • (u + τ • v) by rw [smul_add, hys, smul_smul, hhs],
      show y - h = ‖y‖ • (u - τ • v) by rw [smul_sub, hys, smul_smul, hhs],
      norm_smul, norm_smul, Real.norm_of_nonneg hy_pos.le]
    dsimp only [a, b]; ring
  have hmul := mul_le_mul_of_nonneg_left hunit_bound (sq_nonneg ‖y‖)
  rw [show ‖y‖ ^ 2 * ((c / ‖y‖) * τ) = c * ‖h‖ by dsimp only [τ]; field_simp [hy_pos.ne']] at hmul
  linarith

/-- In any uniformly smooth real normed space `E`, `z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2` is everywhere
Fréchet differentiable with derivative `NormedSpace.dualityMap ℝ y` at `y`. -/
theorem hasFDerivAt_half_norm_sq_of_isUniformlySmooth [NormedSpace.IsUniformlySmooth E] (y : E) :
    HasFDerivAt (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) (NormedSpace.dualityMap ℝ y) y := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  rcases eq_or_ne y 0 with rfl | hy0
  · filter_upwards [Metric.ball_mem_nhds (0 : E) (by positivity : 0 < 2 * c)] with h hh
    have hh_lt : ‖h‖ < 2 * c := mem_ball_zero_iff.mp hh
    simp only [zero_add, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, sub_zero, NormedSpace.dualityMap_zero, zero_apply, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) * ‖h‖ ^ 2)]
    nlinarith [norm_nonneg h]
  · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    obtain ⟨τ₀, hτ₀_pos, hsmooth⟩ := (NormedSpace.isUniformlySmooth_iff E).mp inferInstance
      (c / (6 * ‖y‖)) (by positivity)
    set r : ℝ := ‖y‖ * min 1 (min (τ₀ / 2) (c / (2 * ‖y‖)))
    filter_upwards [Metric.closedBall_mem_nhds (0 : E) (by positivity : 0 < r)] with h hh
    have hh_le : ‖h‖ ≤ r := mem_closedBall_zero_iff.mp hh
    set g : E → ℝ := fun w ↦
      (1 / 2 : ℝ) * ‖y + w‖ ^ 2 - (1 / 2 : ℝ) * ‖y‖ ^ 2 - NormedSpace.dualityMap ℝ y w
    have hg_nonneg : ∀ w : E, 0 ≤ g w := fun w ↦ by
      have hpair : ‖y‖ ^ 2 + NormedSpace.dualityMap ℝ y w ≤ ‖y‖ * ‖y + w‖ :=
        calc ‖y‖ ^ 2 + NormedSpace.dualityMap ℝ y w
            = NormedSpace.dualityMap ℝ y (y + w) := by
              rw [map_add, NormedSpace.dualityMap_apply_self, RCLike.ofReal_real_eq_id, id_eq]
          _ ≤ ‖NormedSpace.dualityMap ℝ y (y + w)‖ := le_abs_self _
          _ ≤ ‖NormedSpace.dualityMap ℝ y‖ * ‖y + w‖ := (NormedSpace.dualityMap ℝ y).le_opNorm _
          _ = ‖y‖ * ‖y + w‖ := by rw [NormedSpace.norm_dualityMap]
      have hsq : ‖y‖ * ‖y + w‖ ≤ (1 / 2 : ℝ) * ‖y‖ ^ 2 + (1 / 2 : ℝ) * ‖y + w‖ ^ 2 := by
        nlinarith [sq_nonneg (‖y‖ - ‖y + w‖)]
      dsimp only [g]; linarith
    rcases eq_or_ne h 0 with rfl | hh0
    · simp only [add_zero, sub_self, map_zero, norm_zero, mul_zero, le_refl]
    · have hτ_le_min : ‖h‖ / ‖y‖ ≤ min 1 (min (τ₀ / 2) (c / (2 * ‖y‖))) := by
        simpa only [r, mul_div_cancel_left₀ _ hy_pos.ne'] using
          div_le_div_of_nonneg_right hh_le hy_pos.le
      have hsym_le := half_norm_sq_unit_bound hy0 hh0 hc
        (hsmooth (‖h‖ / ‖y‖) (div_pos (norm_pos_iff.mpr hh0) hy_pos)
          ((hτ_le_min.trans ((min_le_right _ _).trans (min_le_left _ _))).trans_lt
            (half_lt_self hτ₀_pos)))
        (hτ_le_min.trans (min_le_left _ _))
        (hτ_le_min.trans ((min_le_right _ _).trans (min_le_right _ _)))
      have hg_neg := hg_nonneg (-h)
      dsimp only [g] at hg_neg
      rw [← sub_eq_add_neg, map_neg] at hg_neg
      change ‖g h‖ ≤ c * ‖h‖
      rw [Real.norm_eq_abs, abs_of_nonneg (hg_nonneg h)]
      dsimp only [g]; linarith

/-- On a uniformly smooth real Banach space, the Bregman divergence of `(1 / 2) * ‖z‖ ^ 2` equals
`(1 / 2) * phi x y`. -/
theorem bregmanDivergence_half_norm_sq_eq_half_phi [NormedSpace.IsUniformlySmooth E] (x y : E) :
    bregmanDivergence (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x y = (1 / 2 : ℝ) * phi x y := by
  rw [(hasFDerivAt_half_norm_sq_of_isUniformlySmooth y).bregmanDivergence_eq, phi_def, map_sub,
    NormedSpace.dualityMap_apply_self, RCLike.ofReal_real_eq_id, id_eq]
  ring

/-- Difference of right-oriented Bregman divergences:
`D_f(a, v) - D_f(b, v) = f a - f b + ∇f(v)(b - a)`. -/
theorem bregmanDivergence_sub_bregmanDivergence_right (f : E → ℝ) (a b v : E) :
    bregmanDivergence f a v - bregmanDivergence f b v = f a - f b + fderiv ℝ f v (b - a) := by
  rw [bregmanDivergence_def, bregmanDivergence_def, map_sub, map_sub, map_sub]; ring

/-- Non-convexity witness for right-argument Bregman cuts: on
`EuclideanSpace ℝ (Fin 2)` with `f x = ‖x‖ ^ 4 / 4`, `a = (1, 0)`, `b = (0, 0)`, `δ = -10`, the
right-argument cut `{v | D_f(a, v) ≤ D_f(b, v) + δ}` is not convex. -/
theorem not_convex_right_bregmanCut_euclidean_fin_two :
    ¬ Convex ℝ
      {v : EuclideanSpace ℝ (Fin 2) |
        bregmanDivergence (fun x ↦ ‖x‖ ^ 4 / 4) (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) v ≤
          bregmanDivergence (fun x ↦ ‖x‖ ^ 4 / 4) 0 v + (-10 : ℝ)} := by
  intro hconv
  let f₄ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 4 / 4
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  have horth : ⟪e₀, e₁⟫_ℝ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_left]
  have hderiv : ∀ v : EuclideanSpace ℝ (Fin 2),
      HasFDerivAt f₄ (‖v‖ ^ 2 • innerSL ℝ v) v := fun v ↦ by
    have hr := (hasFDerivAt_norm_rpow v (by norm_num : (1 : ℝ) < 4)).const_smul (1 / 4 : ℝ)
    have hfun : ((1 / 4 : ℝ) • fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ (4 : ℝ)) = f₄ := by
      ext x; simp only [Pi.smul_apply, smul_eq_mul, f₄]; norm_cast; ring
    have hclm : (1 / 4 : ℝ) • ((4 * ‖v‖ ^ ((4 : ℝ) - 2)) • innerSL ℝ v) =
        ‖v‖ ^ 2 • innerSL ℝ v := by
      rw [show (4 : ℝ) - 2 = 2 by norm_num, Real.rpow_two, smul_smul]; congr 1; ring
    rwa [hfun, hclm] at hr
  have hdiff : ∀ c d : ℝ, bregmanDivergence f₄ e₀ (c • e₀ + d • e₁) -
      bregmanDivergence f₄ 0 (c • e₀ + d • e₁) = 1 / 4 - (c ^ 2 + d ^ 2) * c := fun c d ↦ by
    have hnorm_c : ‖c • e₀ + d • e₁‖ ^ 2 = c ^ 2 + d ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, he₀, he₁,
        mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right, horth]
      ring
    have hinner_c : ⟪c • e₀ + d • e₁, e₀⟫_ℝ = c := by
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        he₀, real_inner_comm, horth]; ring
    rw [bregmanDivergence_sub_bregmanDivergence_right, (hderiv _).fderiv]
    simp only [f₄, he₀, norm_zero, zero_pow (by norm_num : 4 ≠ 0), zero_div, sub_zero, zero_sub,
      smul_apply, innerSL_apply_apply, smul_eq_mul, inner_neg_right, hnorm_c, hinner_c]; ring
  set v₁ : EuclideanSpace ℝ (Fin 2) := (1 : ℝ) • e₀ + (4 : ℝ) • e₁
  set v₂ : EuclideanSpace ℝ (Fin 2) := (1 : ℝ) • e₀ + (-4 : ℝ) • e₁
  have hv₁ : v₁ ∈ {v | bregmanDivergence f₄ e₀ v ≤ bregmanDivergence f₄ 0 v + (-10 : ℝ)} := by
    rw [mem_ofPred_eq, ← sub_le_iff_le_add', hdiff 1 4]; norm_num
  have hv₂ : v₂ ∈ {v | bregmanDivergence f₄ e₀ v ≤ bregmanDivergence f₄ 0 v + (-10 : ℝ)} := by
    rw [mem_ofPred_eq, ← sub_le_iff_le_add', hdiff 1 (-4)]; norm_num
  have hmid := hconv hv₁ hv₂ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  rw [show (1 / 2 : ℝ) • v₁ + (1 / 2 : ℝ) • v₂ = (1 : ℝ) • e₀ + (0 : ℝ) • e₁ by
    dsimp only [v₁, v₂]; module, mem_ofPred_eq, ← sub_le_iff_le_add', hdiff 1 0] at hmid
  norm_num at hmid

/-- Exact halfspace equivalence for left-oriented Bregman cuts. -/
theorem left_bregmanCut_eq (f : E → ℝ) (C : Set E) (y w : E) (δ : ℝ) :
    {v ∈ C | bregmanDivergence f v y ≤ bregmanDivergence f v w + δ} =
      {v ∈ C | (fderiv ℝ f w - fderiv ℝ f y) v ≤
        δ + f y - f w + fderiv ℝ f w w - fderiv ℝ f y y} := by
  ext v
  simp only [mem_ofPred_eq, bregmanDivergence_def, sub_apply, map_sub]
  constructor <;> intro ⟨hvC, h⟩ <;> exact ⟨hvC, by linarith⟩

/-- A left-oriented Bregman cut over a closed set `C` is closed. -/
theorem isClosed_left_bregmanCut (f : E → ℝ) {C : Set E} (hC : IsClosed C) (y w : E) (δ : ℝ) :
    IsClosed {v ∈ C | bregmanDivergence f v y ≤ bregmanDivergence f v w + δ} := by
  rw [left_bregmanCut_eq]
  exact hC.inter ((isClosed_Iic).preimage (fderiv ℝ f w - fderiv ℝ f y).continuous)

/-- A left-oriented Bregman cut over a convex set `C` is convex. -/
theorem convex_left_bregmanCut (f : E → ℝ) {C : Set E} (hC : Convex ℝ C) (y w : E) (δ : ℝ) :
    Convex ℝ {v ∈ C | bregmanDivergence f v y ≤ bregmanDivergence f v w + δ} := by
  rw [left_bregmanCut_eq]
  exact hC.inter ((convex_Iic _).linear_preimage (fderiv ℝ f w - fderiv ℝ f y).toLinearMap)

end Papers.arxiv_2606_00528
