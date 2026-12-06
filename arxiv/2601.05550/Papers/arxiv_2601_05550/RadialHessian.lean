/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feida Jiang, Neil S. Trudinger, Qiao-Qiao
   Xu, "On a class of Cauchy problems with applications in nonlinear partial differential
   equations", arXiv:2601.05550, https://arxiv.org/abs/2601.05550, DOI:
   https://doi.org/10.1016/j.jde.2026.114525. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_05550.SpectralMonotonicity

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Radial $p$-Hessian Calculus and Spectral Identities

Formalizes radial differential calculus for $w(x) = v(|x|)$ (equations (4.4)–(4.6), (4.14)–(4.15),
(5.4)–(5.5), and (5.12) of `arXiv:2601.05550`), $C^1$/$C^2$ radial regularity, radial
$p$-Hessian eigenvalues, $S_k$/$\Pi_k$ radial formulas, admissibility, and radial scaling.
-/

public section

noncomputable section

open Filter Finset Matrix MeasureTheory Polynomial Set Topology
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2601_05550

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### 1. Radial Gradient, Regularity, and $p$-Hessian Spectrum -/

private lemma hasFDerivAt_norm_euclid {n : ℕ} {x : Euc n} (hx : x ≠ 0) :
    HasFDerivAt (fun y : Euc n ↦ ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hsq : HasFDerivAt (fun y : Euc n ↦ ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
    convert (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x) using 1
    · funext y; exact (real_inner_self_eq_norm_sq y).symm
    · ext z; simp [two_smul, real_inner_comm]
  have hsqrt := (Real.hasDerivAt_sqrt (sq_pos_of_pos hnx).ne').comp_hasFDerivAt x hsq
  convert hsqrt using 1
  · funext y; exact (Real.sqrt_sq (norm_nonneg y)).symm
  · ext z
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, Real.sqrt_sq hnx.le]
    field_simp [hnx.ne']

private lemma rpow_sub_two_mul {a p : ℝ} (ha : 0 < a) : a ^ (p - 2) * a = a ^ (p - 1) := by
  calc a ^ (p - 2) * a = a ^ (p - 2) * a ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = a ^ (p - 1) := by rw [← Real.rpow_add ha]; congr 1; ring

/-- For `x ≠ 0`, if `v` has derivative `dv` at `‖x‖`, then
`gradient (fun y ↦ v ‖y‖) x = (dv / ‖x‖) • x`. -/
theorem gradient_radial_of_ne_zero {n : ℕ} {v : ℝ → ℝ} {dv : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) (hv : HasDerivAt v dv ‖x‖) :
    gradient (fun y ↦ v ‖y‖) x = (dv / ‖x‖) • x := by
  have hcomp := hv.comp_hasFDerivAt x (hasFDerivAt_norm_euclid hx)
  have heq : (InnerProductSpace.toDual ℝ (Euc n)) ((dv / ‖x‖) • x) =
      dv • (‖x‖⁻¹ • innerSL ℝ x) := by
    ext z
    simp only [InnerProductSpace.toDual_apply_apply, smul_apply, innerSL_apply_apply,
      inner_smul_left, RCLike.conj_to_real, smul_eq_mul, div_eq_mul_inv]
    ring
  exact (hasGradientAt_iff_hasFDerivAt.mpr (heq.symm ▸ hcomp)).gradient

/-- For `x ≠ 0` with `deriv v ‖x‖ > 0`,
`pGrad p (fun y ↦ v ‖y‖) x = ((v'(‖x‖))^{p-1} / ‖x‖) • x`. -/
theorem pGrad_radial_of_pos {n : ℕ} {p : ℝ} {v : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0)
    (hdiff : DifferentiableAt ℝ v ‖x‖) (hpos : 0 < deriv v ‖x‖) :
    pGrad p (fun y ↦ v ‖y‖) x = ((deriv v ‖x‖) ^ (p - 1) / ‖x‖) • x := by
  have hgx := gradient_radial_of_ne_zero hx hdiff.hasDerivAt
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hngx : ‖gradient (fun y ↦ v ‖y‖) x‖ = deriv v ‖x‖ := by
    rw [hgx, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hpos hnx), div_mul_cancel₀ _ hnx.ne']
  have hgx_ne : gradient (fun y ↦ v ‖y‖) x ≠ 0 := by
    rw [← norm_ne_zero_iff, hngx]; exact hpos.ne'
  rw [pGrad_def]; simp only [hgx_ne, ↓reduceIte]
  rw [hngx, hgx, smul_smul, mul_div_assoc', rpow_sub_two_mul hpos]

/-- Extract `HasDerivWithinAt v 0 s 0` from `ContDiffOn` and `derivWithin v s 0 = 0`. -/
theorem hasDerivWithinAt_zero_of_contDiffOn {v : ℝ → ℝ} {s : Set ℝ} {k : WithTop ℕ∞}
    (hk : k ≠ 0) (hv : ContDiffOn ℝ k v s) (hs : (0 : ℝ) ∈ s) (hv0 : derivWithin v s 0 = 0) :
    HasDerivWithinAt v 0 s 0 := by
  have h := (hv.differentiableOn hk 0 hs).hasDerivWithinAt; rwa [hv0] at h

private lemma hasFDerivAt_radial_zero {n : ℕ} {R : ℝ} (hR : 0 < R) {v : ℝ → ℝ}
    (hv0 : HasDerivWithinAt v 0 (Ico 0 R) 0) :
    HasFDerivAt (fun y : Euc n ↦ v ‖y‖) (0 : Euc n →L[ℝ] ℝ) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  simp only [zero_add, norm_zero, zero_apply, sub_zero]
  rw [Asymptotics.isLittleO_iff]; intro c hc
  have h1 := Asymptotics.isLittleO_iff.mp (hasDerivWithinAt_iff_isLittleO.mp hv0) hc
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h1
  obtain ⟨δ, hδ, h1p⟩ := h1
  rw [Metric.eventually_nhds_iff]
  refine ⟨min δ R, lt_min hδ hR, fun y hy ↦ ?_⟩
  rw [dist_zero_right] at hy
  have hdist : dist ‖y‖ 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg y)]
    exact lt_of_lt_of_le hy (min_le_left _ _)
  simpa [sub_zero] using h1p hdist ⟨norm_nonneg y, lt_of_lt_of_le hy (min_le_right _ _)⟩

/-- The gradient of `y ↦ v ‖y‖` vanishes at `0` when `v` has right derivative `0` at `0`. -/
theorem gradient_radial_zero {n : ℕ} {R : ℝ} (hR : 0 < R) {v : ℝ → ℝ}
    (hv0 : HasDerivWithinAt v 0 (Ico 0 R) 0) :
    gradient (fun y : EuclideanSpace ℝ (Fin n) ↦ v ‖y‖) 0 = 0 := by
  change (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ _ 0) = 0
  rw [(hasFDerivAt_radial_zero (n := n) hR hv0).fderiv, map_zero]

private lemma contDiffAt_deriv_one {v : ℝ → ℝ} {r : ℝ} (hv : ContDiffAt ℝ 2 v r) :
    ContDiffAt ℝ 1 (deriv v) r := by
  have heq : deriv v = fun t ↦ (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) (fderiv ℝ v t) :=
    funext fun _ ↦ rfl
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp r
    (hv.fderiv_right (by norm_num))

/-- Fréchet derivative of a radial vector field `y ↦ (ψ ‖y‖ / ‖y‖) • y` away from the origin. -/
theorem hasFDerivAt_radial_vec_of_ne_zero {n : ℕ} {ψ : ℝ → ℝ} {dψ : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) (hψ : HasDerivAt ψ dψ ‖x‖) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (ψ ‖y‖ / ‖y‖) • y)
      ((ψ ‖x‖ / ‖x‖) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) +
        (((dψ - ψ ‖x‖ / ‖x‖) / ‖x‖ ^ 2) • innerSL ℝ x).smulRight x) x := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hq : HasDerivAt (fun r : ℝ ↦ ψ r / r) ((dψ - ψ ‖x‖ / ‖x‖) / ‖x‖) ‖x‖ := by
    have hdiv : HasDerivAt (fun r : ℝ ↦ ψ r / r) ((dψ * ‖x‖ - ψ ‖x‖ * 1) / ‖x‖ ^ 2) ‖x‖ :=
      hψ.div (hasDerivAt_id ‖x‖) hnx.ne'
    convert hdiv using 1; field_simp [hnx.ne']
  have hprod := (hq.comp_hasFDerivAt x (hasFDerivAt_norm_euclid hx)).smul (hasFDerivAt_id x)
  have hfn : (fun y : Euc n ↦ (ψ ‖y‖ / ‖y‖) • y) =
      ((fun r : ℝ ↦ ψ r / r) ∘ (norm : Euc n → ℝ)) • id := by
    ext y i; simp
  have hderiv :
      (ψ ‖x‖ / ‖x‖) • ContinuousLinearMap.id ℝ (Euc n) +
        (((dψ - ψ ‖x‖ / ‖x‖) / ‖x‖ ^ 2) • innerSL ℝ x).smulRight x =
      ((fun r : ℝ ↦ ψ r / r) ∘ (norm : Euc n → ℝ)) x • ContinuousLinearMap.id ℝ (Euc n) +
        (((dψ - ψ ‖x‖ / ‖x‖) / ‖x‖) • ‖x‖⁻¹ • innerSL ℝ x).smulRight (id x) := by
    ext z i
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, Function.comp_apply, id_eq,
      smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
    field_simp [hnx.ne']
  exact hfn ▸ hderiv ▸ hprod

/-- Operator-norm bound for the deviation of a radial vector-field derivative from `L • id`. -/
theorem norm_radial_vec_fderiv_sub_smul_id {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (hx : x ≠ 0)
    (a b L : ℝ) :
    ‖(b • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) +
      (((a - b) / ‖x‖ ^ 2) • innerSL ℝ x).smulRight x) -
      L • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))‖ ≤ |b - L| + |a - b| := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul]
  have hrew : b • z + ((a - b) / ‖x‖ ^ 2 * inner ℝ x z) • x - L • z =
      (b - L) • z + ((a - b) / ‖x‖ ^ 2 * inner ℝ x z) • x := by module
  rw [hrew]
  calc ‖(b - L) • z + ((a - b) / ‖x‖ ^ 2 * inner ℝ x z) • x‖
      ≤ ‖(b - L) • z‖ + ‖((a - b) / ‖x‖ ^ 2 * inner ℝ x z) • x‖ := norm_add_le _ _
    _ = |b - L| * ‖z‖ + |a - b| / ‖x‖ ^ 2 * |inner ℝ x z| * ‖x‖ := by
        simp only [norm_smul, Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_of_pos hnx]
    _ ≤ |b - L| * ‖z‖ + |a - b| / ‖x‖ ^ 2 * (‖x‖ * ‖z‖) * ‖x‖ := by
        have := abs_real_inner_le_norm x z; gcongr
    _ = (|b - L| + |a - b|) * ‖z‖ := by field_simp [hnx.ne']

private lemma contDiffOn_one_of_zero_and_compl {n : ℕ} {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {R : ℝ} (hR : 0 < R) {F : Euc n → G} {D0 : Euc n →L[ℝ] G}
    (hF_ne : ∀ x ∈ Metric.ball (0 : Euc n) R, x ≠ 0 → ContDiffAt ℝ 1 F x)
    (hF0 : HasFDerivAt F D0 0) (hcont0 : ContinuousAt (fderiv ℝ F) 0) :
    ContDiffOn ℝ 1 F (Metric.ball 0 R) := fun x hx ↦ ContDiffAt.contDiffWithinAt <| by
  by_cases hne : x = 0
  · subst hne
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by norm_num, contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨fderiv ℝ F, ⟨Metric.ball 0 R, Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR),
      fun y hy ↦ by
        by_cases hy0 : y = 0
        · subst hy0; exact hF0.fderiv ▸ hF0
        · exact ((hF_ne y hy hy0).differentiableAt (by norm_num)).hasFDerivAt⟩,
      contDiffAt_zero.mpr ⟨Metric.ball 0 R, Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR),
        fun y hy ↦ by
          by_cases hy0 : y = 0
          · subst hy0; exact hcont0.continuousWithinAt
          · exact ((hF_ne y hy hy0).fderiv_right (m := 0)
              (by norm_num)).continuousAt.continuousWithinAt⟩⟩
  · exact hF_ne x hx hne

/-- `C^1` regularity on `B_R(0)` of a radial vector field `F x = (ψ ‖x‖ / ‖x‖) • x` whose
radial profile satisfies `ψ(r) / r → L` and `ψ'(r) → L` as `r → 0⁺`. -/
theorem contDiffOn_one_radial_vec {n : ℕ} {R L : ℝ} (hR : 0 < R)
    {ψ : ℝ → ℝ} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hψ : ContDiffOn ℝ 1 ψ (Ioo 0 R)) (hF0 : F 0 = 0)
    (hF : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, x ≠ 0 → F x = (ψ ‖x‖ / ‖x‖) • x)
    (hlim1 : Tendsto (fun r ↦ ψ r / r) (𝓝[>] 0) (𝓝 L))
    (hlim2 : Tendsto (deriv ψ) (𝓝[>] 0) (𝓝 L)) :
    ContDiffOn ℝ 1 F (Metric.ball 0 R) := by
  have hF_c1_ne : ∀ x ∈ Metric.ball (0 : Euc n) R, x ≠ 0 → ContDiffAt ℝ 1 F x := fun x hx hne ↦ by
    have hev : F =ᶠ[𝓝 x] fun y ↦ (ψ ‖y‖ / ‖y‖) • y :=
      Filter.Eventually.mono ((Metric.isOpen_ball.sdiff isClosed_singleton).mem_nhds ⟨hx, hne⟩)
        fun y hy ↦ hF y hy.1 hy.2
    have hr : ‖x‖ ∈ Ioo 0 R := ⟨norm_pos_iff.mpr hne, by simpa [Metric.mem_ball] using hx⟩
    have hnorm_at : ContDiffAt ℝ 1 (fun y : Euc n ↦ ‖y‖) x := (contDiffAt_norm ℝ hne).of_le le_top
    exact ((((hψ.contDiffAt (isOpen_Ioo.mem_nhds hr)).comp x hnorm_at).div hnorm_at
      (norm_ne_zero_iff.mpr hne)).smul contDiffAt_id).congr_of_eventuallyEq hev
  have hF_fd0 : HasFDerivAt F (L • ContinuousLinearMap.id ℝ (Euc n)) 0 := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, hF0, sub_zero, smul_apply, ContinuousLinearMap.id_apply]
    rw [Asymptotics.isLittleO_iff]; intro c hc
    have h1 := Metric.tendsto_nhds.mp hlim1 c hc
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h1
    obtain ⟨δ, hδ, hδp⟩ := h1
    rw [Metric.eventually_nhds_iff]
    refine ⟨min δ R, lt_min hδ hR, fun y hy ↦ ?_⟩
    rw [dist_zero_right] at hy
    by_cases hy0 : y = 0
    · simp [hy0, hF0]
    · have hyB : y ∈ Metric.ball (0 : Euc n) R := by
        rw [Metric.mem_ball, dist_zero_right]; exact lt_of_lt_of_le hy (min_le_right _ _)
      rw [hF y hyB hy0, ← sub_smul, norm_smul, Real.norm_eq_abs]
      have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      have hlt : |ψ ‖y‖ / ‖y‖ - L| < c := by
        simpa [Real.dist_eq] using hδp (show dist ‖y‖ 0 < δ by
          rw [Real.dist_eq, sub_zero, abs_of_pos hny]; exact lt_of_lt_of_le hy (min_le_left _ _))
          hny
      exact mul_le_mul_of_nonneg_right hlt.le hny.le
  refine contDiffOn_one_of_zero_and_compl hR hF_c1_ne hF_fd0
    (Metric.continuousAt_iff.mpr fun ε hε ↦ ?_)
  have h1 := Metric.tendsto_nhds.mp hlim1 (ε / 3) (by linarith)
  have h2 := Metric.tendsto_nhds.mp hlim2 (ε / 3) (by linarith)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h1 h2
  obtain ⟨δ₁, hδ₁, h1p⟩ := h1; obtain ⟨δ₂, hδ₂, h2p⟩ := h2
  refine ⟨min (min δ₁ δ₂) R, lt_min (lt_min hδ₁ hδ₂) hR, fun z hz ↦ ?_⟩
  rw [dist_zero_right] at hz
  by_cases hz0 : z = 0
  · simp [hz0, hε]
  · have hzB : z ∈ Metric.ball (0 : Euc n) R := by
      rw [Metric.mem_ball, dist_zero_right]; exact lt_of_lt_of_le hz (min_le_right _ _)
    have hev : F =ᶠ[𝓝 z] fun u ↦ (ψ ‖u‖ / ‖u‖) • u :=
      Filter.Eventually.mono ((Metric.isOpen_ball.sdiff isClosed_singleton).mem_nhds
        ⟨hzB, hz0⟩) fun u hu ↦ hF u hu.1 hu.2
    have hr : ‖z‖ ∈ Ioo 0 R := ⟨norm_pos_iff.mpr hz0, by simpa [Metric.mem_ball] using hzB⟩
    have hψd := (hψ.contDiffAt (isOpen_Ioo.mem_nhds hr)).differentiableAt (by norm_num)
    rw [dist_eq_norm, hF_fd0.fderiv, hev.fderiv_eq,
      (hasFDerivAt_radial_vec_of_ne_zero hz0 hψd.hasDerivAt).fderiv]
    have hbd := norm_radial_vec_fderiv_sub_smul_id z hz0 (deriv ψ ‖z‖) (ψ ‖z‖ / ‖z‖) L
    have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hlt1 : |ψ ‖z‖ / ‖z‖ - L| < ε / 3 := by
      simpa [Real.dist_eq] using h1p (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hnz]
        exact lt_of_lt_of_le hz ((min_le_left _ _).trans (min_le_left _ _))) hnz
    have hlt2 : |deriv ψ ‖z‖ - L| < ε / 3 := by
      simpa [Real.dist_eq] using h2p (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hnz]
        exact lt_of_lt_of_le hz ((min_le_left _ _).trans (min_le_right _ _))) hnz
    have htri : |deriv ψ ‖z‖ - ψ ‖z‖ / ‖z‖| ≤ |deriv ψ ‖z‖ - L| + |ψ ‖z‖ / ‖z‖ - L| := by
      have := abs_sub_le (deriv ψ ‖z‖) L (ψ ‖z‖ / ‖z‖); rwa [abs_sub_comm L (ψ ‖z‖ / ‖z‖)] at this
    linarith

/-- If `v ∈ C^1[0, R)` with `v'(0) = 0`, then `x ↦ v ‖x‖` is `C^1` on `B_R(0)`. -/
theorem contDiffOn_radial_one {n : ℕ} {R : ℝ} (hR : 0 < R) {v : ℝ → ℝ}
    (hv : ContDiffOn ℝ 1 v (Ico 0 R)) (hv0 : derivWithin v (Ico 0 R) 0 = 0) :
    ContDiffOn ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ v ‖x‖) (Metric.ball 0 R) := by
  let w : Euc n → ℝ := fun x ↦ v ‖x‖
  have hfd0 : HasFDerivAt w 0 0 := hasFDerivAt_radial_zero hR
    (hasDerivWithinAt_zero_of_contDiffOn (by norm_num) hv ⟨le_rfl, hR⟩ hv0)
  have hw_c1_ne : ∀ x ∈ Metric.ball (0 : Euc n) R, x ≠ 0 → ContDiffAt ℝ 1 w x := fun x hx hne ↦ by
    have hr : ‖x‖ ∈ Ioo 0 R := ⟨norm_pos_iff.mpr hne, by simpa [Metric.mem_ball] using hx⟩
    exact ((hv.mono Ioo_subset_Ico_self).contDiffAt (isOpen_Ioo.mem_nhds hr)).comp x
      ((contDiffAt_norm ℝ hne).of_le le_top)
  have hcont_dw : ContinuousWithinAt (derivWithin v (Ico 0 R)) (Ico 0 R) 0 :=
    ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.continuousAt).comp_continuousWithinAt
      ((hv.fderivWithin (uniqueDiffOn_Ico (0 : ℝ) R) (m := 0) (by norm_num)).continuousOn
        0 ⟨le_rfl, hR⟩)
  refine contDiffOn_one_of_zero_and_compl hR hw_c1_ne hfd0
    (Metric.continuousAt_iff.mpr fun ε hε ↦ ?_)
  have h1 := Metric.tendsto_nhds.mp hcont_dw.tendsto ε hε
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h1
  obtain ⟨δ, hδ, h1p⟩ := h1
  refine ⟨min δ R, lt_min hδ hR, fun z hz ↦ ?_⟩
  rw [dist_zero_right] at hz
  by_cases hz0 : z = 0
  · simp [hz0, hε]
  · have hzB : z ∈ Metric.ball (0 : Euc n) R := by
      rw [Metric.mem_ball, dist_zero_right]; exact lt_of_lt_of_le hz (min_le_right _ _)
    have hr : ‖z‖ ∈ Ioo 0 R := ⟨norm_pos_iff.mpr hz0, by simpa [Metric.mem_ball] using hzB⟩
    have hvd := ((hv.mono Ioo_subset_Ico_self).contDiffAt
      (isOpen_Ioo.mem_nhds hr)).differentiableAt (by norm_num)
    have hcomp : HasFDerivAt w (deriv v ‖z‖ • (‖z‖⁻¹ • innerSL ℝ z)) z :=
      hvd.hasDerivAt.comp_hasFDerivAt z (hasFDerivAt_norm_euclid hz0)
    rw [dist_eq_norm, hfd0.fderiv, sub_zero, hcomp.fderiv]
    have hnorm_le : ‖deriv v ‖z‖ • (‖z‖⁻¹ • innerSL ℝ z)‖ ≤ |deriv v ‖z‖| := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_inv, abs_of_pos (norm_pos_iff.mpr hz0)]
      have hinner_norm : ‖innerSL ℝ z‖ ≤ ‖z‖ :=
        ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg z) fun u ↦ by
          simpa [Real.norm_eq_abs] using abs_real_inner_le_norm z u
      calc |deriv v ‖z‖| * (‖z‖⁻¹ * ‖innerSL ℝ z‖)
          ≤ |deriv v ‖z‖| * (‖z‖⁻¹ * ‖z‖) := by gcongr
        _ = |deriv v ‖z‖| := by rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz0), mul_one]
    have hdw_eq : deriv v ‖z‖ = derivWithin v (Ico 0 R) ‖z‖ :=
      (hvd.hasDerivAt.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Ico (0 : ℝ) R ‖z‖ (Ioo_subset_Ico_self hr))).symm
    have hlt := h1p (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg z)]
      exact lt_of_lt_of_le hz (min_le_left _ _)) (Ioo_subset_Ico_self hr)
    rw [hv0, Real.dist_eq, sub_zero, ← hdw_eq] at hlt
    exact lt_of_le_of_lt hnorm_le hlt

/-- If `v ∈ C^1[0, ∞)` with `v'(0) = 0`, then `x ↦ v ‖x‖` is globally `C^1` on `ℝⁿ`. -/
theorem contDiff_radial_one {n : ℕ} {v : ℝ → ℝ}
    (hv : ContDiffOn ℝ 1 v (Ici 0)) (hv0 : derivWithin v (Ici 0) 0 = 0) :
    ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ v ‖x‖) := by
  rw [contDiff_iff_contDiffAt]; intro x
  let R := ‖x‖ + 1; have hR : 0 < R := by positivity
  have hd0 := hasDerivWithinAt_zero_of_contDiffOn (by norm_num) hv le_rfl hv0
  have hv0' : derivWithin v (Ico 0 R) 0 = 0 :=
    (hd0.mono Ico_subset_Ici_self).derivWithin (uniqueDiffOn_Ico (0 : ℝ) R 0 ⟨le_rfl, hR⟩)
  exact (contDiffOn_radial_one hR (hv.mono Ico_subset_Ici_self) hv0').contDiffAt
    (Metric.isOpen_ball.mem_nhds (by rw [Metric.mem_ball, dist_zero_right]; linarith))

/-- If `v ∈ C^2(0, R)`, then `x ↦ v ‖x‖` is `C^2` on `B_R(0) \ {0}`. -/
theorem contDiffOn_radial_two_punctured {n : ℕ} {R : ℝ} {v : ℝ → ℝ}
    (hv : ContDiffOn ℝ 2 v (Ioo 0 R)) :
    ContDiffOn ℝ 2 (fun x : EuclideanSpace ℝ (Fin n) ↦ v ‖x‖) (Metric.ball 0 R \ {0}) := fun x hx ↦
  ((hv.contDiffAt (isOpen_Ioo.mem_nhds
    ⟨norm_pos_iff.mpr hx.2, by simpa [Metric.mem_ball] using hx.1⟩)).comp x
      ((contDiffAt_norm ℝ hx.2).of_le le_top)).contDiffWithinAt

/-- If `v ∈ C^2(0, ∞)`, then `x ↦ v ‖x‖` is `C^2` on `ℝⁿ \ {0}`. -/
theorem contDiffOn_radial_two_compl_zero {n : ℕ} {v : ℝ → ℝ}
    (hv : ContDiffOn ℝ 2 v (Ioi 0)) :
    ContDiffOn ℝ 2 (fun x : EuclideanSpace ℝ (Fin n) ↦ v ‖x‖) ({0}ᶜ) := fun x hx ↦
  ((hv.contDiffAt (isOpen_Ioi.mem_nhds (norm_pos_iff.mpr hx))).comp x
    ((contDiffAt_norm ℝ hx).of_le le_top)).contDiffWithinAt

/-- If `v ∈ C^2[0, R)` with `v'(0) = 0`, then `x ↦ v ‖x‖` is `C^2` on `B_R(0)`. -/
theorem contDiffOn_radial_two {n : ℕ} {R : ℝ} (hR : 0 < R) {v : ℝ → ℝ}
    (hv : ContDiffOn ℝ 2 v (Ico 0 R)) (hv0 : derivWithin v (Ico 0 R) 0 = 0) :
    ContDiffOn ℝ 2 (fun x : EuclideanSpace ℝ (Fin n) ↦ v ‖x‖) (Metric.ball 0 R) := by
  let w : Euc n → ℝ := fun x ↦ v ‖x‖
  have hw1 : ContDiffOn ℝ 1 w (Metric.ball 0 R) :=
    contDiffOn_radial_one hR (hv.of_le (by norm_num)) hv0
  have hdv_c1 : ContDiffOn ℝ 1 (derivWithin v (Ico 0 R)) (Ico 0 R) :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp_contDiffOn
      (hv.fderivWithin (uniqueDiffOn_Ico (0 : ℝ) R) (by norm_num))
  have hdv_eq : ∀ r ∈ Ioo 0 R, deriv v r = derivWithin v (Ico 0 R) r := fun r hr ↦ by
    have hvd := ((hv.mono Ioo_subset_Ico_self).contDiffAt (isOpen_Ioo.mem_nhds hr)).differentiableAt
      (by norm_num)
    exact (hvd.hasDerivAt.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Ico (0 : ℝ) R r (Ioo_subset_Ico_self hr))).symm
  let L : ℝ := derivWithin (derivWithin v (Ico 0 R)) (Ico 0 R) 0
  have hioo : 𝓝[>] (0 : ℝ) = 𝓝[Ioo 0 R] 0 := (nhdsWithin_Ioo_eq_nhdsGT hR).symm
  have hlim1 : Tendsto (fun r ↦ deriv v r / r) (𝓝[>] 0) (𝓝 L) := by
    have hsl := hasDerivWithinAt_iff_tendsto_slope.mp
      (hdv_c1.differentiableOn (by norm_num) 0 ⟨le_rfl, hR⟩).hasDerivWithinAt
    have hev : (fun r ↦ deriv v r / r) =ᶠ[𝓝[>] 0] slope (derivWithin v (Ico 0 R)) 0 := by
      filter_upwards [Ioo_mem_nhdsGT hR] with r hr
      rw [slope_def_field, hdv_eq r hr, hv0, sub_zero, sub_zero]
    have hsub : 𝓝[Ioo 0 R] (0 : ℝ) ≤ 𝓝[Ico 0 R \ {0}] 0 :=
      nhdsWithin_mono 0 fun r hr ↦ ⟨Ioo_subset_Ico_self hr, ne_of_gt hr.1⟩
    exact (hsl.mono_left (hioo ▸ hsub)).congr' hev.symm
  have hlim2 : Tendsto (deriv (deriv v)) (𝓝[>] 0) (𝓝 L) := by
    have hdd_cont : ContinuousWithinAt (derivWithin (derivWithin v (Ico 0 R)) (Ico 0 R))
        (Ico 0 R) 0 :=
      ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.continuousAt).comp_continuousWithinAt
        ((hdv_c1.fderivWithin (uniqueDiffOn_Ico (0 : ℝ) R) (m := 0) (by norm_num)).continuousOn
          0 ⟨le_rfl, hR⟩)
    have hdd_eq : deriv (deriv v) =ᶠ[𝓝[>] 0] derivWithin (derivWithin v (Ico 0 R)) (Ico 0 R) := by
      filter_upwards [Ioo_mem_nhdsGT hR] with r hr
      have hev : deriv v =ᶠ[𝓝 r] derivWithin v (Ico 0 R) :=
        Filter.Eventually.mono (isOpen_Ioo.mem_nhds hr) fun s hs ↦ hdv_eq s hs
      rw [hev.deriv_eq]
      have hd_at := ((hdv_c1.mono Ioo_subset_Ico_self).contDiffAt
        (isOpen_Ioo.mem_nhds hr)).differentiableAt (by norm_num)
      exact (hd_at.hasDerivAt.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Ico (0 : ℝ) R r (Ioo_subset_Ico_self hr))).symm
    exact (hdd_cont.tendsto.mono_left
      (hioo ▸ nhdsWithin_mono 0 Ioo_subset_Ico_self)).congr' hdd_eq.symm
  have hgrad0 : gradient w 0 = 0 :=
    gradient_radial_zero hR
      (hasDerivWithinAt_zero_of_contDiffOn (by norm_num) hv ⟨le_rfl, hR⟩ hv0)
  have hgrad_ne : ∀ x ∈ Metric.ball (0 : Euc n) R, x ≠ 0 →
      gradient w x = (deriv v ‖x‖ / ‖x‖) • x := fun x hx hne ↦ by
    have hr : ‖x‖ ∈ Ioo 0 R := ⟨norm_pos_iff.mpr hne, by simpa [Metric.mem_ball] using hx⟩
    exact gradient_radial_of_ne_zero hne
      (((hv.mono Ioo_subset_Ico_self).contDiffAt (isOpen_Ioo.mem_nhds hr)).differentiableAt
        (by norm_num)).hasDerivAt
  have hgrad_c1 := contDiffOn_one_radial_vec hR ((hdv_c1.mono Ioo_subset_Ico_self).congr hdv_eq)
    hgrad0 hgrad_ne hlim1 hlim2
  have hfderiv_c1 : ContDiffOn ℝ 1 (fderiv ℝ w) (Metric.ball 0 R) := by
    have heq : fderiv ℝ w = fun x ↦ innerSL ℝ (gradient w x) := by
      funext x; ext y
      change fderiv ℝ w x y = inner ℝ ((InnerProductSpace.toDual ℝ _).symm (fderiv ℝ w x)) y
      exact InnerProductSpace.toDual_symm_apply.symm
    rw [heq]; exact (innerSL ℝ (E := Euc n)).contDiff.comp_contDiffOn hgrad_c1
  intro x hx
  refine ContDiffAt.contDiffWithinAt ?_
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num, contDiffAt_succ_iff_hasFDerivAt]
  refine ⟨fderiv ℝ w, ⟨Metric.ball 0 R, Metric.isOpen_ball.mem_nhds hx, fun y hy ↦
    ((hw1.contDiffAt (Metric.isOpen_ball.mem_nhds hy)).differentiableAt (by norm_num)).hasFDerivAt⟩,
    hfderiv_c1.contDiffAt (Metric.isOpen_ball.mem_nhds hx)⟩

/-- If `v ∈ C^2[0, ∞)` with `v'(0) = 0`, then `x ↦ v ‖x‖` is globally `C^2` on `ℝⁿ`. -/
theorem contDiff_radial_two {n : ℕ} {v : ℝ → ℝ}
    (hv : ContDiffOn ℝ 2 v (Ici 0)) (hv0 : derivWithin v (Ici 0) 0 = 0) :
    ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin n) ↦ v ‖x‖) := by
  rw [contDiff_iff_contDiffAt]; intro x
  let R := ‖x‖ + 1; have hR : 0 < R := by positivity
  have hd0 := hasDerivWithinAt_zero_of_contDiffOn (by norm_num) hv le_rfl hv0
  have hv0' : derivWithin v (Ico 0 R) 0 = 0 :=
    (hd0.mono Ico_subset_Ici_self).derivWithin (uniqueDiffOn_Ico (0 : ℝ) R 0 ⟨le_rfl, hR⟩)
  exact (contDiffOn_radial_two hR (hv.mono Ico_subset_Ici_self) hv0').contDiffAt
    (Metric.isOpen_ball.mem_nhds (by rw [Metric.mem_ball, dist_zero_right]; linarith))

private lemma rankOne_mat_hasRealEigenvalues {n : ℕ} (hn : 1 ≤ n)
    {e : Fin n → ℝ} (he : e ⬝ᵥ e = 1) (a b : ℝ) :
    HasRealEigenvalues (b • (1 : Matrix (Fin n) (Fin n) ℝ) + (a - b) • Matrix.vecMulVec e e)
      (fun i : Fin n ↦ if i.1 = 0 then a else b) := by
  let i0 : Fin n := ⟨0, hn⟩
  let e0 : Fin n → ℝ := Pi.single i0 1
  let lam : Fin n → ℝ := fun i ↦ if i.1 = 0 then a else b
  have hdiag : b • (1 : Matrix (Fin n) (Fin n) ℝ) + (a - b) • Matrix.vecMulVec e0 e0 =
      Matrix.diagonal lam := by
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases hi0 : i = i0
      · subst hi0; simp [e0, lam, i0, Matrix.vecMulVec_apply]
      · have hi0' : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h)
        simp [e0, lam, hi0, hi0', Matrix.vecMulVec_apply]
    · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
        Matrix.diagonal_apply, hij, ↓reduceIte, smul_eq_mul, mul_zero, zero_add, e0,
        Pi.single_apply]
      by_cases hi : i = i0
      · subst hi; simp [Ne.symm hij]
      · simp [hi]
  have hdiag_eig : HasRealEigenvalues (Matrix.diagonal lam) lam := by
    rw [hasRealEigenvalues_def, Matrix.charpoly_diagonal]
  by_cases he0 : e = e0
  · rw [he0, hdiag]; exact hdiag_eig
  · let d : Fin n → ℝ := e - e0
    have hd_pos : 0 < d ⬝ᵥ d := by
      obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
        by_contra hall; push Not at hall; exact sub_ne_zero.mpr he0 (funext hall)
      exact lt_of_lt_of_le (mul_self_pos.mpr hi)
        (Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (d j)) (Finset.mem_univ i))
    let c : ℝ := 2 / (d ⬝ᵥ d)
    let Q : Matrix (Fin n) (Fin n) ℝ := 1 - c • Matrix.vecMulVec d d
    have hQ_sq : Q * Q = 1 := by
      have hdd : Matrix.vecMulVec d d * Matrix.vecMulVec d d =
          (d ⬝ᵥ d) • Matrix.vecMulVec d d := by
        ext i j
        simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
          dotProduct, Finset.sum_mul]
        exact Finset.sum_congr rfl fun m _ ↦ by ring
      simp only [Q, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, hdd]
      have hc : c * (c * (d ⬝ᵥ d)) = 2 * c := by simp only [c]; field_simp [hd_pos.ne']
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      linear_combination Matrix.vecMulVec d d i j * hc
    have hQ_unit : IsUnit Q.det :=
      isUnit_iff_exists_inv.mpr ⟨Q.det, by rw [← Matrix.det_mul, hQ_sq, Matrix.det_one]⟩
    have hQ_inv : Q⁻¹ = Q := by
      rw [← Matrix.mul_one Q⁻¹, ← hQ_sq, ← Matrix.mul_assoc,
        Matrix.nonsing_inv_mul Q hQ_unit, Matrix.one_mul]
    have hQ_symm : Qᵀ = Q := by
      simp only [Q, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul]
      congr 2; ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
    have he0_dot : e0 ⬝ᵥ e0 = 1 := by simp [dotProduct, e0, Pi.single_apply]
    have hdd_eq : d ⬝ᵥ d = 2 * (1 - e ⬝ᵥ e0) := by
      have : d ⬝ᵥ d = e ⬝ᵥ e - 2 * (e ⬝ᵥ e0) + e0 ⬝ᵥ e0 := by
        simp only [d, dotProduct, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      linarith
    have hd_dot_e0 : d ⬝ᵥ e0 = -(1 - e ⬝ᵥ e0) := by
      have : d ⬝ᵥ e0 = e ⬝ᵥ e0 - e0 ⬝ᵥ e0 := by
        simp only [d, dotProduct, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
      linarith
    have hQe0 : Q *ᵥ e0 = e := by
      ext i
      simp only [Q, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul]
      have hmv : (Matrix.vecMulVec d d *ᵥ e0) i = d i * (d ⬝ᵥ e0) := by
        simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hmv, hd_dot_e0]
      have hcd : c * -(1 - e ⬝ᵥ e0) = -1 := by
        have hne1 : 1 - e ⬝ᵥ e0 ≠ 0 := by linarith
        simp only [c, hdd_eq]; field_simp [hne1]
      change e0 i - c * ((e i - e0 i) * -(1 - e ⬝ᵥ e0)) = e i
      linear_combination -(e i - e0 i) * hcd
    have hconj :
        b • (1 : Matrix (Fin n) (Fin n) ℝ) + (a - b) • Matrix.vecMulVec e e =
          Q * Matrix.diagonal lam * Q⁻¹ := by
      rw [hQ_inv, ← hdiag, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQ_sq]
      congr 2; ext i j
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, ← hQe0, Matrix.mulVec, dotProduct]
      have h1 : ∀ k, (∑ m, Q i m * (e0 m * e0 k)) = (∑ m, Q i m * e0 m) * e0 k := fun k ↦ by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun m _ ↦ by ring
      simp only [h1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hsym : Q k j = Q j k := by
        simpa [Matrix.transpose_apply] using congrFun (congrFun hQ_symm j) k
      rw [hsym]; ring
    exact hasRealEigenvalues_similar hdiag_eig hconj hQ_unit

/-- Eigenvalue formula (4.14) for the radial $p$-Hessian matrix: at `x ≠ 0` with `v` `C^2` near
`‖x‖`, `deriv v ‖x‖ > 0`, `p > 1`, `n ≥ 1`, `pHessianMatrix p (fun y ↦ v ‖y‖) x` is symmetric and
has real eigenvalues `λ₀ = ((v')^{p-1})'(‖x‖)` (multiplicity 1) and `λᵢ = (v'(‖x‖))^{p-1} / ‖x‖`
(multiplicity `n - 1`). -/
theorem pHessianMatrix_radial_eigenvalues {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (_hp : 1 < p)
    {v : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0)
    (hv : ContDiffAt ℝ 2 v ‖x‖) (hv' : 0 < deriv v ‖x‖) :
    (pHessianMatrix p (fun y ↦ v ‖y‖) x).IsHermitian ∧
      HasRealEigenvalues (pHessianMatrix p (fun y ↦ v ‖y‖) x)
        (fun i : Fin n ↦
          if i.1 = 0 then deriv (fun t ↦ (deriv v t) ^ (p - 1)) ‖x‖
          else (deriv v ‖x‖) ^ (p - 1) / ‖x‖) := by
  let ψ : ℝ → ℝ := fun t ↦ (deriv v t) ^ (p - 1)
  have hdv_c1 : ContDiffAt ℝ 1 (deriv v) ‖x‖ := contDiffAt_deriv_one hv
  have hpGrad_ev : pGrad p (fun y ↦ v ‖y‖) =ᶠ[𝓝 x] fun y ↦ (ψ ‖y‖ / ‖y‖) • y := by
    filter_upwards [continuousAt_id.eventually_ne hx,
      continuous_norm.continuousAt.eventually (hdv_c1.continuousAt.eventually (lt_mem_nhds hv')),
      continuous_norm.continuousAt.eventually
        ((hv.eventually (by norm_num)).mono fun t ht ↦ ht.differentiableAt (by norm_num))]
      with y hy hpos hdiff
    exact pGrad_radial_of_pos hy hdiff hpos
  have hψ_diff : DifferentiableAt ℝ ψ ‖x‖ :=
    ((Real.hasDerivAt_rpow_const (Or.inl hv'.ne')).comp ‖x‖
      (hdv_c1.differentiableAt (by norm_num)).hasDerivAt).differentiableAt
  have hfd := hpGrad_ev.fderiv_eq.trans
    (hasFDerivAt_radial_vec_of_ne_zero hx hψ_diff.hasDerivAt).fderiv
  let e : Fin n → ℝ := fun i ↦ x i / ‖x‖
  have he_dot : e ⬝ᵥ e = 1 := by
    have hsq : ∑ i : Fin n, (x i) ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    calc e ⬝ᵥ e = (∑ i : Fin n, (x i) ^ 2) / ‖x‖ ^ 2 := by
            simp only [e, dotProduct, Finset.sum_div]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = 1 := by rw [hsq, div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))]
  have hmat : pHessianMatrix p (fun y ↦ v ‖y‖) x =
      (ψ ‖x‖ / ‖x‖) • (1 : Matrix (Fin n) (Fin n) ℝ) +
        (deriv ψ ‖x‖ - ψ ‖x‖ / ‖x‖) • Matrix.vecMulVec e e := by
    ext i j
    rw [pHessianMatrix_apply, hfd]
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
      EuclideanSpace.inner_single_right, RCLike.conj_to_real, e]
    have hsing : (EuclideanSpace.single j (1 : ℝ)).ofLp i = if i = j then 1 else 0 := by
      change Pi.single (M := fun _ : Fin n ↦ ℝ) j (1 : ℝ) i = _; simp [Pi.single_apply]
    rw [hsing]; split_ifs <;> ring
  have hherm : (pHessianMatrix p (fun y ↦ v ‖y‖) x).IsHermitian := by
    rw [hmat, Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_one]
    congr 2; ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
  exact ⟨hherm, hmat ▸ rankOne_mat_hasRealEigenvalues hn he_dot (deriv ψ ‖x‖) (ψ ‖x‖ / ‖x‖)⟩

private lemma card_powersetCard_filter_mem {n k : ℕ} (hk1 : 1 ≤ k) (i0 : Fin n) :
    (((Finset.univ : Finset (Fin n)).powersetCard k).filter (i0 ∈ ·)).card =
      Nat.choose (n - 1) (k - 1) := by
  have hbij : (((Finset.univ : Finset (Fin n)).powersetCard k).filter (i0 ∈ ·)).card =
      ((Finset.univ.erase i0).powersetCard (k - 1)).card := by
    refine Finset.card_bij (fun s _ ↦ s.erase i0) (fun s hs ↦ ?_) (fun s₁ hs₁ s₂ hs₂ heq ↦ ?_)
      (fun t ht ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hs
      simp only [Finset.mem_powersetCard, Finset.card_erase_of_mem hs.2, hs.1, and_true]
      exact fun x hx ↦ Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩
    · rw [← Finset.insert_erase (Finset.mem_filter.mp hs₁).2,
        ← Finset.insert_erase (Finset.mem_filter.mp hs₂).2, heq]
    · simp only [Finset.mem_powersetCard] at ht
      have hi : i0 ∉ t := fun hm ↦ (Finset.mem_erase.mp (ht.1 hm)).1 rfl
      refine ⟨insert i0 t, ?_, Finset.erase_insert hi⟩
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.mem_insert_self, and_true, Finset.card_insert_of_notMem hi, ht.2]; omega
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i0),
    Finset.card_univ, Fintype.card_fin]

private lemma card_powersetCard_filter_notMem {n k : ℕ} (i0 : Fin n) :
    (((Finset.univ : Finset (Fin n)).powersetCard k).filter (i0 ∉ ·)).card =
      Nat.choose (n - 1) k := by
  have hfilt : ((Finset.univ : Finset (Fin n)).powersetCard k).filter (i0 ∉ ·) =
      (Finset.univ.erase i0).powersetCard k := by
    ext s; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    exact ⟨fun ⟨hc, hni⟩ ↦ ⟨fun x hx ↦ Finset.mem_erase.mpr
        ⟨fun h ↦ hni (h ▸ hx), Finset.mem_univ x⟩, hc⟩,
      fun ⟨hsub, hc⟩ ↦ ⟨hc, fun hm ↦ (Finset.mem_erase.mp (hsub hm)).1 rfl⟩⟩
  rw [hfilt, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i0),
    Finset.card_univ, Fintype.card_fin]

/-- Elementary symmetric polynomial formula (4.15) on a radial eigenvalue tuple `(λ₁, μ, …, μ)`:
`S_j(λ₁, μ, …, μ) = C(n-1, j-1) λ₁ μ^{j-1} + C(n-1, j) μ^j` for `1 ≤ j`. -/
theorem radial_elemSymm_formula {n j : ℕ} (hn : 1 ≤ n) (hj1 : 1 ≤ j) (lam₁ μ : ℝ) :
    elemSymmVec j (fun i : Fin n ↦ if i.1 = 0 then lam₁ else μ) =
      (Nat.choose (n - 1) (j - 1) : ℝ) * lam₁ * μ ^ (j - 1) +
        (Nat.choose (n - 1) j : ℝ) * μ ^ j := by
  let i0 : Fin n := ⟨0, hn⟩; let lam : Fin n → ℝ := fun i ↦ if i.1 = 0 then lam₁ else μ
  rw [elemSymmVec_def, ← Finset.sum_filter_add_sum_filter_not
    ((Finset.univ : Finset (Fin n)).powersetCard j) (i0 ∈ ·)]
  congr 1
  · have hterm : ∀ s ∈ ((Finset.univ : Finset (Fin n)).powersetCard j).filter (i0 ∈ ·),
        ∏ i ∈ s, lam i = lam₁ * μ ^ (j - 1) := fun s hs ↦ by
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hs
      rw [← Finset.mul_prod_erase s lam hs.2,
        Finset.prod_congr (g := fun _ ↦ μ) rfl fun i hi ↦ by
          have hne : i.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h); simp [lam, hne],
        Finset.prod_const, Finset.card_erase_of_mem hs.2, hs.1]; simp [lam, i0]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
      card_powersetCard_filter_mem hj1 i0]; ring
  · have hterm : ∀ s ∈ ((Finset.univ : Finset (Fin n)).powersetCard j).filter (i0 ∉ ·),
        ∏ i ∈ s, lam i = μ ^ j := fun s hs ↦ by
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hs
      rw [Finset.prod_congr (g := fun _ ↦ μ) rfl fun i hi ↦ by
          have hne : i.1 ≠ 0 := fun h ↦ hs.2 ((Fin.ext h : i = i0) ▸ hi); simp [lam, hne],
        Finset.prod_const, hs.1]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
      card_powersetCard_filter_notMem i0]

/-- $\Pi_k$ formula (5.5)/(5.12) on a radial eigenvalue tuple `(λ₁, μ, …, μ)`:
`Π_k(λ₁, μ, …, μ) = (λ₁ + (k - 1) μ)^{C(n-1, k-1)} (k μ)^{C(n-1, k)}` for `1 ≤ k`. -/
theorem radial_piK_formula {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (lam₁ μ : ℝ) :
    piKVec k (fun i : Fin n ↦ if i.1 = 0 then lam₁ else μ) =
      (lam₁ + ((k - 1 : ℕ) : ℝ) * μ) ^ (Nat.choose (n - 1) (k - 1)) *
        ((k : ℝ) * μ) ^ (Nat.choose (n - 1) k) := by
  let i0 : Fin n := ⟨0, hn⟩; let lam : Fin n → ℝ := fun i ↦ if i.1 = 0 then lam₁ else μ
  rw [piKVec_def, ← Finset.prod_filter_mul_prod_filter_not
    ((Finset.univ : Finset (Fin n)).powersetCard k) (i0 ∈ ·)]
  congr 1
  · have hterm : ∀ s ∈ ((Finset.univ : Finset (Fin n)).powersetCard k).filter (i0 ∈ ·),
        ∑ i ∈ s, lam i = lam₁ + ((k - 1 : ℕ) : ℝ) * μ := fun s hs ↦ by
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hs
      rw [← Finset.add_sum_erase s lam hs.2,
        Finset.sum_congr (g := fun _ ↦ μ) rfl fun i hi ↦ by
          have hne : i.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h); simp [lam, hne],
        Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hs.2, hs.1]; simp [lam, i0]
    rw [Finset.prod_congr rfl hterm, Finset.prod_const, card_powersetCard_filter_mem hk1 i0]
  · have hterm : ∀ s ∈ ((Finset.univ : Finset (Fin n)).powersetCard k).filter (i0 ∉ ·),
        ∑ i ∈ s, lam i = (k : ℝ) * μ := fun s hs ↦ by
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hs
      rw [Finset.sum_congr (g := fun _ ↦ μ) rfl fun i hi ↦ by
          have hne : i.1 ≠ 0 := fun h ↦ hs.2 ((Fin.ext h : i = i0) ▸ hi); simp [lam, hne],
        Finset.sum_const, nsmul_eq_mul, hs.1]
    rw [Finset.prod_congr rfl hterm, Finset.prod_const, card_powersetCard_filter_notMem i0]

/-- A radial eigenvalue tuple `(λ₁, μ, …, μ)` with `λ₁ > 0` and `μ > 0` belongs to both
`GardingVecCone n k` and `PiKVecCone n k` for `1 ≤ k ≤ n`. -/
theorem radial_admissible_of_pos {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {lam₁ μ : ℝ} (h1 : 0 < lam₁) (hμ : 0 < μ) :
    (fun i : Fin n ↦ if i.1 = 0 then lam₁ else μ) ∈ GardingVecCone n k ∧
      (fun i : Fin n ↦ if i.1 = 0 then lam₁ else μ) ∈ PiKVecCone n k := by
  let lam : Fin n → ℝ := fun i ↦ if i.1 = 0 then lam₁ else μ
  have hpos : ∀ i : Fin n, 0 < lam i := fun i ↦ by dsimp [lam]; split_ifs <;> assumption
  refine ⟨mem_gardingVecCone_iff.mpr fun j hj ↦ ?_, mem_piKVecCone_iff.mpr fun s hs ↦ ?_⟩
  · rw [Finset.mem_Icc] at hj; rw [elemSymmVec_def]
    refine Finset.sum_pos (fun s _ ↦ Finset.prod_pos fun i _ ↦ hpos i) ?_
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    have hcard := congrArg Finset.card hemp
    simp only [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      Finset.card_empty] at hcard
    exact (Nat.choose_pos (hj.2.trans hkn)).ne' hcard
  · exact Finset.sum_pos (fun i _ ↦ hpos i)
      (Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hs).2]; omega))

private lemma mul_rpow_pos_left {c : ℝ} (hc : 0 < c) (x r : ℝ) :
    (c * x) ^ r = c ^ r * x ^ r := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.rpow_def_of_neg (mul_neg_of_pos_of_neg hc hx), Real.rpow_def_of_pos hc,
      Real.rpow_def_of_neg hx, Real.log_mul hc.ne' hx.ne, add_mul, Real.exp_add]; ring
  · by_cases hr : r = 0 <;> simp [hr]
  · exact Real.mul_rpow hc.le hx.le

private lemma hasRealEigenvalues_smul {n : ℕ} (c : ℝ) {M : Matrix (Fin n) (Fin n) ℝ}
    {lam : Fin n → ℝ} (h : HasRealEigenvalues M lam) :
    HasRealEigenvalues (c • M) (fun i ↦ c * lam i) := by
  rw [hasRealEigenvalues_def] at h ⊢
  refine Polynomial.funext fun r ↦ ?_
  by_cases hc : c = 0
  · subst hc; simp [Matrix.charpoly_zero]
  · have hdet : (c • M).charpoly.eval r = c ^ n * M.charpoly.eval (r / c) := by
      rw [Matrix.eval_charpoly, Matrix.eval_charpoly]
      have heq : Matrix.scalar (Fin n) r - c • M = c • (Matrix.scalar (Fin n) (r / c) - M) := by
        ext i j
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.scalar_apply,
          Matrix.diagonal_apply, smul_eq_mul]
        by_cases hij : i = j <;> simp [hij, mul_sub, mul_div_cancel₀ _ hc]
      rw [heq, Matrix.det_smul, Fintype.card_fin]
    have hcn : c ^ n = ∏ _ : Fin n, c := by simp
    rw [hdet, h, Polynomial.eval_prod, Polynomial.eval_prod, hcn, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]; field_simp [hc]

/-- Scaling identity for radial functions `w_μ(x) = v(μ ‖x‖)` (`μ > 0`): at `x ≠ 0` with
`v` `C^2` near `μ ‖x‖` and `deriv v (μ ‖x‖) > 0`, `‖Dw_μ(x)‖ = μ ‖Dw(μ x)‖`,
`pHessianMatrix p w_μ x = μ^p • pHessianMatrix p w (μ x)`, and both normalized Hessian operators
scale by `μ^p`. -/
theorem pHessian_radial_scale {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) {p μ : ℝ}
    (hp : 1 < p) (hμ : 0 < μ) {v : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0)
    (hv : ContDiffAt ℝ 2 v (μ * ‖x‖)) (hv' : 0 < deriv v (μ * ‖x‖)) :
    let w : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ v ‖y‖
    let wμ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ v (μ * ‖y‖)
    ‖gradient wμ x‖ = μ * ‖gradient w (μ • x)‖ ∧
      pHessianMatrix p wμ x = μ ^ p • pHessianMatrix p w (μ • x) ∧
      normalizedSK k (pHessianMatrix p wμ x) =
        μ ^ p * normalizedSK k (pHessianMatrix p w (μ • x)) ∧
      ∀ {lam lamμ : Fin n → ℝ},
        HasRealEigenvalues (pHessianMatrix p w (μ • x)) lam →
        HasRealEigenvalues (pHessianMatrix p wμ x) lamμ →
        normalizedPiKVec k lamμ = μ ^ p * normalizedPiKVec k lam := by
  intro w wμ
  have hμx_ne : μ • x ≠ 0 := smul_ne_zero hμ.ne' hx
  have hnorm_μx : ‖μ • x‖ = μ * ‖x‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hμ]
  have hv_diff : DifferentiableAt ℝ v (μ * ‖x‖) := hv.differentiableAt (by norm_num)
  have hgw : gradient w (μ • x) = (deriv v (μ * ‖x‖) / ‖x‖) • x := by
    have h1 := gradient_radial_of_ne_zero hμx_ne (hnorm_μx.symm ▸ hv_diff.hasDerivAt)
    rw [hnorm_μx, smul_smul] at h1; rw [h1]; congr 1; field_simp [hμ.ne']
  have hgwμ : gradient wμ x = (μ * deriv v (μ * ‖x‖) / ‖x‖) • x := by
    have hd : HasDerivAt (fun r ↦ v (μ * r)) (deriv v (μ * ‖x‖) * μ) ‖x‖ :=
      hv_diff.hasDerivAt.comp ‖x‖ (by simpa using (hasDerivAt_id ‖x‖).const_mul μ)
    rw [gradient_radial_of_ne_zero hx hd]; congr 1; ring
  have hgrad_norm : ‖gradient wμ x‖ = μ * ‖gradient w (μ • x)‖ := by
    rw [hgwμ, hgw, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_div_assoc, abs_mul, abs_of_pos hμ]; ring
  have hpGrad_eq : ∀ y : Euc n, pGrad p wμ y = μ ^ (p - 1) • pGrad p w (μ • y) := fun y ↦ by
    have hwy : gradient wμ y = μ • gradient w (μ • y) := by
      have hwμ_eq : wμ = fun z ↦ w (μ • z) :=
        funext fun z ↦ by simp only [w, wμ, norm_smul, Real.norm_eq_abs, abs_of_pos hμ]
      have hfd : fderiv ℝ wμ y = μ • fderiv ℝ w (μ • y) := by
        rw [hwμ_eq]
        by_cases hdy : DifferentiableAt ℝ w (μ • y)
        · have hc : HasFDerivAt (fun z ↦ w (μ • z))
              ((fderiv ℝ w (μ • y)).comp (μ • ContinuousLinearMap.id ℝ (Euc n))) y :=
            hdy.hasFDerivAt.comp y (μ • ContinuousLinearMap.id ℝ (Euc n)).hasFDerivAt
          rw [hc.fderiv]; ext z; simp
        · have hnd : ¬ DifferentiableAt ℝ (fun z ↦ w (μ • z)) y := fun hd ↦ by
            have hinv_eq : (μ⁻¹ • ContinuousLinearMap.id ℝ (Euc n)) (μ • y) = y := by
              simp [smul_smul, mul_inv_cancel₀ hμ.ne']
            have hinv := (hinv_eq ▸ hd).comp (μ • y)
              (μ⁻¹ • ContinuousLinearMap.id ℝ (Euc n)).differentiableAt
            have heq : ((fun z : Euc n ↦ w (μ • z)) ∘ (μ⁻¹ • id)) = w :=
              funext fun z ↦ by simp [smul_smul, mul_inv_cancel₀ hμ.ne']
            exact hdy (heq ▸ hinv)
          rw [fderiv_zero_of_not_differentiableAt hnd,
            fderiv_zero_of_not_differentiableAt hdy, smul_zero]
      change (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ wμ y) =
        μ • (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ w (μ • y))
      rw [hfd, map_smul]
    by_cases hg0 : gradient w (μ • y) = 0
    · have hgμ0 : gradient wμ y = 0 := by rw [hwy, hg0, smul_zero]
      simp [pGrad_def, hg0, hgμ0]
    · have hgμ_ne : gradient wμ y ≠ 0 := by rw [hwy]; exact smul_ne_zero hμ.ne' hg0
      rw [pGrad_def, pGrad_def]; simp only [hgμ_ne, hg0, ↓reduceIte]
      rw [hwy, norm_smul, Real.norm_eq_abs, abs_of_pos hμ,
        Real.mul_rpow hμ.le (norm_nonneg _), smul_smul, smul_smul]
      congr 1
      calc μ ^ (p - 2) * ‖gradient w (μ • y)‖ ^ (p - 2) * μ
          = (μ ^ (p - 2) * μ) * ‖gradient w (μ • y)‖ ^ (p - 2) := by ring
        _ = μ ^ (p - 1) * ‖gradient w (μ • y)‖ ^ (p - 2) := by rw [rpow_sub_two_mul hμ]
  have hpGrad_diff : DifferentiableAt ℝ (pGrad p w) (μ • x) := by
    have hdv_c1 : ContDiffAt ℝ 1 (deriv v) ‖μ • x‖ := contDiffAt_deriv_one (hnorm_μx.symm ▸ hv)
    have hψ_diff : DifferentiableAt ℝ (fun t ↦ (deriv v t) ^ (p - 1)) ‖μ • x‖ :=
      ((Real.hasDerivAt_rpow_const (Or.inl (hnorm_μx.symm ▸ hv').ne')).comp ‖μ • x‖
        (hdv_c1.differentiableAt (by norm_num)).hasDerivAt).differentiableAt
    have hev : pGrad p w =ᶠ[𝓝 (μ • x)] fun y ↦ ((deriv v ‖y‖) ^ (p - 1) / ‖y‖) • y := by
      filter_upwards [continuousAt_id.eventually_ne hμx_ne,
        continuous_norm.continuousAt.eventually
          (hdv_c1.continuousAt.eventually (lt_mem_nhds (hnorm_μx.symm ▸ hv'))),
        continuous_norm.continuousAt.eventually
          (((hnorm_μx.symm ▸ hv).eventually (by norm_num)).mono
            fun t ht ↦ ht.differentiableAt (by norm_num))] with y hy hpos hdiff
      exact pGrad_radial_of_pos hy hdiff hpos
    exact (hasFDerivAt_radial_vec_of_ne_zero hμx_ne
      hψ_diff.hasDerivAt).differentiableAt.congr_of_eventuallyEq hev
  have hmat : pHessianMatrix p wμ x = μ ^ p • pHessianMatrix p w (μ • x) := by
    have hfd_wμ : fderiv ℝ (pGrad p wμ) x = μ ^ p • fderiv ℝ (pGrad p w) (μ • x) := by
      rw [show pGrad p wμ = fun y ↦ μ ^ (p - 1) • pGrad p w (μ • y) from funext hpGrad_eq]
      have h2 : HasFDerivAt (fun y ↦ μ ^ (p - 1) • pGrad p w (μ • y))
          (μ ^ (p - 1) • ((fderiv ℝ (pGrad p w) (μ • x)).comp
            (μ • ContinuousLinearMap.id ℝ (Euc n)))) x :=
        (hpGrad_diff.hasFDerivAt.comp x
          (μ • ContinuousLinearMap.id ℝ (Euc n)).hasFDerivAt).const_smul (μ ^ (p - 1))
      rw [h2.fderiv]; ext z i
      simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        map_smul, smul_smul, PiLp.smul_apply, smul_eq_mul]
      have hμp : μ ^ (p - 1) * μ = μ ^ p := by
        calc μ ^ (p - 1) * μ = μ ^ (p - 1) * μ ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = μ ^ p := by rw [← Real.rpow_add hμ]; congr 1; ring
      rw [hμp]
    ext i j
    simp only [pHessianMatrix_apply, hfd_wμ, smul_apply, PiLp.smul_apply, Matrix.smul_apply]
  have hsk : normalizedSK k (pHessianMatrix p wμ x) =
      μ ^ p * normalizedSK k (pHessianMatrix p w (μ • x)) := by
    have h1 := pHessianMatrix_radial_eigenvalues (hk1.trans hkn) hp hμx_ne
      (hnorm_μx.symm ▸ hv) (hnorm_μx.symm ▸ hv')
    set lam0 := fun i : Fin n ↦
      if i.1 = 0 then deriv (fun t ↦ (deriv v t) ^ (p - 1)) ‖μ • x‖
      else (deriv v ‖μ • x‖) ^ (p - 1) / ‖μ • x‖
    have hlam_scale := hmat.symm ▸ hasRealEigenvalues_smul (μ ^ p) h1.2
    rw [normalizedSK_def, normalizedSK_def, elemSymmMatrix_eq_elemSymmVec hlam_scale hkn,
      elemSymmMatrix_eq_elemSymmVec h1.2 hkn]
    have hes : elemSymmVec k (fun i ↦ μ ^ p * lam0 i) = (μ ^ p) ^ k * elemSymmVec k lam0 := by
      simp only [elemSymmVec_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s hs ↦ by
        rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.mp hs).2]
    rw [hes, mul_rpow_pos_left (pow_pos (Real.rpow_pos_of_pos hμ p) k),
      ← Real.rpow_natCast (μ ^ p) k, ← Real.rpow_mul (Real.rpow_pos_of_pos hμ p).le,
      mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
  refine ⟨hgrad_norm, hmat, hsk, fun {lam lamμ} hlam hlamμ ↦ ?_⟩
  rw [normalizedPiKVec_eq_of_hasRealEigenvalues k hlamμ
      (hmat.symm ▸ hasRealEigenvalues_smul (μ ^ p) hlam),
    normalizedPiKVec_def, normalizedPiKVec_def]
  have hpi : piKVec k (fun i ↦ μ ^ p * lam i) = (μ ^ p) ^ (Nat.choose n k) * piKVec k lam := by
    simp only [piKVec_def]
    have hprod : ∏ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∑ i ∈ s, μ ^ p * lam i =
        ∏ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k, (μ ^ p * ∑ i ∈ s, lam i) :=
      Finset.prod_congr rfl fun s _ ↦ (Finset.mul_sum s lam (μ ^ p)).symm
    rw [hprod, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]
  rw [hpi, mul_rpow_pos_left (pow_pos (Real.rpow_pos_of_pos hμ p) _),
    ← Real.rpow_natCast (μ ^ p) (Nat.choose n k),
    ← Real.rpow_mul (Real.rpow_pos_of_pos hμ p).le,
    mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'), Real.rpow_one]


end Papers.arxiv_2601_05550
