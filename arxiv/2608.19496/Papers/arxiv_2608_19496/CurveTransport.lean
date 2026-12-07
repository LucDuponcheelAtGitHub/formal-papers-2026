module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel Grinfeld, "A Method for Preserving
   Geometric Meaning in the Calculus of Variations", arXiv:2608.19496v2,
   https://arxiv.org/abs/2608.19496. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19496.MovingCurves

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Surface Integral and 2D Area Evolution Laws for Moving Curves

Formalizes the integral transport laws from Section 4 of Pavel Grinfeld, *A Method for Preserving
Geometric Meaning in the Calculus of Variations* (`arXiv:2608.19496v2`), for moving planar curves:

- The general surface integral evolution law with tangential boundary flux
  (`hasDerivAt_curveIntegral_general`, eq. (18)), and its fixed-endpoint
  (`hasDerivAt_curveIntegral_fixedEndpoints`), periodic closed-curve
  (`hasDerivAt_curveIntegral_periodic`), and $C^2$ normal-variation
  (`hasDerivAt_curveIntegral_normalVariation`) forms.
- The 2D enclosed signed area evolution law $\frac{d}{dt} A(t) = \int_S C_{\mathrm{out}} \, dS$
  for both general periodic $C^2$ moving curves (`hasDerivAt_enclosedSignedArea_periodic`) and
  $C^2$ normal variations (`hasDerivAt_enclosedSignedArea_normalVariation`) (Section 4, eq. (15)).

## Main declarations

* `Papers.arxiv_2608_19496.hasDerivAt_curveIntegral_general`
* `Papers.arxiv_2608_19496.hasDerivAt_curveIntegral_fixedEndpoints`
* `Papers.arxiv_2608_19496.hasDerivAt_curveIntegral_periodic`
* `Papers.arxiv_2608_19496.hasDerivAt_curveIntegral_normalVariation`
* `Papers.arxiv_2608_19496.hasDerivAt_enclosedSignedArea_periodic`
* `Papers.arxiv_2608_19496.hasDerivAt_enclosedSignedArea_normalVariation`
-/

public section

open Filter MeasureTheory Set Topology
open scoped Real InnerProductSpace ContDiff

namespace Papers.arxiv_2608_19496

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### Section 1: Mixed-Partial and `planarCross` Helpers for `C^2` Moving Families -/

private lemma hasDerivAt_pair_left (t s : ℝ) : HasDerivAt (fun u : ℝ ↦ (u, s)) (1, 0) t :=
  (hasDerivAt_id t).prodMk (hasDerivAt_const t s)

private lemma hasDerivAt_pair_right (t s : ℝ) : HasDerivAt (fun u : ℝ ↦ (t, u)) (0, 1) s :=
  (hasDerivAt_const s t).prodMk (hasDerivAt_id s)

private lemma hasDerivAt_uncurry_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → ℝ → E} {t s : ℝ} (hf : DifferentiableAt ℝ (Function.uncurry f) (t, s)) :
    HasDerivAt (fun u ↦ f u s) (fderiv ℝ (Function.uncurry f) (t, s) (1, 0)) t := by
  exact hf.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pair_left t s)

private lemma hasDerivAt_uncurry_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → ℝ → E} {t s : ℝ} (hf : DifferentiableAt ℝ (Function.uncurry f) (t, s)) :
    HasDerivAt (f t) (fderiv ℝ (Function.uncurry f) (t, s) (0, 1)) s := by
  exact hf.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_pair_right t s)

private lemma planarCross_swap (u v : ℝ²) :
    EuclideanGeometry.planarCross u v = -EuclideanGeometry.planarCross v u := by
  simp only [EuclideanGeometry.planarCross_def]; ring

private lemma hasDerivAt_planarCross {g h : ℝ → ℝ²} {g' h' : ℝ²} {t : ℝ}
    (hg : HasDerivAt g g' t) (hh : HasDerivAt h h' t) :
    HasDerivAt (fun u ↦ EuclideanGeometry.planarCross (g u) (h u))
      (EuclideanGeometry.planarCross g' (h t) + EuclideanGeometry.planarCross (g t) h') t := by
  have hrot : HasDerivAt (fun u ↦ EuclideanGeometry.rot90CLM (g u))
      (EuclideanGeometry.rot90CLM g') t :=
    EuclideanGeometry.rot90CLM.hasFDerivAt.comp_hasDerivAt t hg
  have hinner := hrot.inner ℝ hh
  have heq : (fun u ↦ ⟪EuclideanGeometry.rot90CLM (g u), h u⟫_ℝ) =
      fun u ↦ EuclideanGeometry.planarCross (g u) (h u) :=
    funext fun u ↦ by simp [EuclideanGeometry.planarCross_eq_inner_rot90]
  rw [heq] at hinner
  convert hinner using 1
  simp only [EuclideanGeometry.planarCross_eq_inner_rot90, EuclideanGeometry.rot90CLM_apply]
  ring

/-- For `ContDiff ℝ 2 (Function.uncurry Γ)`, mixed partial derivatives in `τ` and `s` commute. -/
private lemma hasDerivAt_deriv_space_of_contDiff {Γ : ℝ → ℝ → ℝ²}
    (hΓ : ContDiff ℝ 2 (Function.uncurry Γ)) (τ₀ s : ℝ) :
    HasDerivAt (fun τ ↦ deriv (Γ τ) s) (deriv (fun r ↦ deriv (fun t ↦ Γ t r) τ₀) s) τ₀ := by
  set F := Function.uncurry Γ
  have hF_d1 : ∀ t r, deriv (Γ t) r = fderiv ℝ F (t, r) (0, 1) := fun t r ↦
    (hasDerivAt_uncurry_right (hΓ.differentiable (by norm_num) (t, r))).deriv
  have hF_dt : ∀ t r, deriv (fun u ↦ Γ u r) t = fderiv ℝ F (t, r) (1, 0) := fun t r ↦
    (hasDerivAt_uncurry_left (hΓ.differentiable (by norm_num) (t, r))).deriv
  have hG_diff : Differentiable ℝ (fderiv ℝ F) :=
    (hΓ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have h_lhs : HasDerivAt (fun τ ↦ fderiv ℝ F (τ, s) (0, 1))
      (fderiv ℝ (fderiv ℝ F) (τ₀, s) (1, 0) (0, 1)) τ₀ := by
    have h1 := (hG_diff (τ₀, s)).hasFDerivAt.comp_hasDerivAt τ₀ (hasDerivAt_pair_left τ₀ s)
    simpa using h1.clm_apply (hasDerivAt_const τ₀ ((0 : ℝ), (1 : ℝ)))
  have h_rhs : HasDerivAt (fun r ↦ fderiv ℝ F (τ₀, r) (1, 0))
      (fderiv ℝ (fderiv ℝ F) (τ₀, s) (0, 1) (1, 0)) s := by
    have h1 := (hG_diff (τ₀, s)).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_pair_right τ₀ s)
    simpa using h1.clm_apply (hasDerivAt_const s ((1 : ℝ), (0 : ℝ)))
  have hsymm : fderiv ℝ (fderiv ℝ F) (τ₀, s) (1, 0) (0, 1) =
      fderiv ℝ (fderiv ℝ F) (τ₀, s) (0, 1) (1, 0) :=
    (hΓ.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq (1, 0) (0, 1)
  have h_lhs' : (fun τ ↦ deriv (Γ τ) s) = fun τ ↦ fderiv ℝ F (τ, s) (0, 1) :=
    funext fun τ ↦ hF_d1 τ s
  have h_rhs' : (fun r ↦ deriv (fun t ↦ Γ t r) τ₀) = fun r ↦ fderiv ℝ F (τ₀, r) (1, 0) :=
    funext fun r ↦ hF_dt τ₀ r
  rw [h_lhs', h_rhs', h_rhs.deriv, ← hsymm]
  exact h_lhs

private lemma continuous_deriv_space_of_contDiff {Γ : ℝ → ℝ → ℝ²}
    (hΓ : ContDiff ℝ 2 (Function.uncurry Γ)) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (Γ p.1) p.2) := by
  set F := Function.uncurry Γ
  have heq : (fun p : ℝ × ℝ ↦ deriv (Γ p.1) p.2) = fun p ↦ fderiv ℝ F p (0, 1) :=
    funext fun ⟨t, r⟩ ↦ (hasDerivAt_uncurry_right (hΓ.differentiable (by norm_num) (t, r))).deriv
  rw [heq]
  exact (hΓ.continuous_fderiv (by norm_num)).clm_apply continuous_const

private lemma continuous_deriv_time_of_contDiff {Γ : ℝ → ℝ → ℝ²}
    (hΓ : ContDiff ℝ 2 (Function.uncurry Γ)) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (fun t ↦ Γ t p.2) p.1) := by
  set F := Function.uncurry Γ
  have heq : (fun p : ℝ × ℝ ↦ deriv (fun t ↦ Γ t p.2) p.1) = fun p ↦ fderiv ℝ F p (1, 0) :=
    funext fun ⟨t, r⟩ ↦ (hasDerivAt_uncurry_left (hΓ.differentiable (by norm_num) (t, r))).deriv
  rw [heq]
  exact (hΓ.continuous_fderiv (by norm_num)).clm_apply continuous_const

private lemma continuous_deriv_mixed_of_contDiff {Γ : ℝ → ℝ → ℝ²}
    (hΓ : ContDiff ℝ 2 (Function.uncurry Γ)) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (fun r ↦ deriv (fun t ↦ Γ t r) p.1) p.2) := by
  set F := Function.uncurry Γ
  have hG_diff : Differentiable ℝ (fderiv ℝ F) :=
    (hΓ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have heq : (fun p : ℝ × ℝ ↦ deriv (fun r ↦ deriv (fun t ↦ Γ t r) p.1) p.2) =
      fun p ↦ fderiv ℝ (fderiv ℝ F) p (0, 1) (1, 0) := by
    funext ⟨t, r⟩
    have hdt : (fun u ↦ deriv (fun v ↦ Γ v u) t) = fun u ↦ fderiv ℝ F (t, u) (1, 0) :=
      funext fun u ↦ (hasDerivAt_uncurry_left (hΓ.differentiable (by norm_num) (t, u))).deriv
    rw [hdt]
    have h1 := (hG_diff (t, r)).hasFDerivAt.comp_hasDerivAt r (hasDerivAt_pair_right t r)
    have h2 : HasDerivAt (fun u ↦ fderiv ℝ F (t, u) (1, 0))
        (fderiv ℝ (fderiv ℝ F) (t, r) (0, 1) (1, 0)) r := by
      simpa using h1.clm_apply (hasDerivAt_const r ((1 : ℝ), (0 : ℝ)))
    exact h2.deriv
  rw [heq]
  have h2 : Continuous (fderiv ℝ (fderiv ℝ F)) :=
    (hΓ.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  exact (h2.clm_apply continuous_const).clm_apply continuous_const

private lemma continuous_planarCross {α : Type*} [TopologicalSpace α] {g h : α → ℝ²}
    (hg : Continuous g) (hh : Continuous h) :
    Continuous (fun x ↦ EuclideanGeometry.planarCross (g x) (h x)) := by
  have heq : (fun x ↦ EuclideanGeometry.planarCross (g x) (h x)) =
      fun x ↦ ⟪EuclideanGeometry.rot90CLM (g x), h x⟫_ℝ :=
    funext fun x ↦ by simp [EuclideanGeometry.planarCross_eq_inner_rot90]
  rw [heq]
  exact (EuclideanGeometry.rot90CLM.continuous.comp hg).inner hh

private lemma continuousOn_planarCross {α : Type*} [TopologicalSpace α] {s : Set α}
    {g h : α → ℝ²} (hg : ContinuousOn g s) (hh : ContinuousOn h s) :
    ContinuousOn (fun x ↦ EuclideanGeometry.planarCross (g x) (h x)) s := by
  have heq : (fun x ↦ EuclideanGeometry.planarCross (g x) (h x)) =
      fun x ↦ ⟪EuclideanGeometry.rot90CLM (g x), h x⟫_ℝ :=
    funext fun x ↦ by simp [EuclideanGeometry.planarCross_eq_inner_rot90]
  rw [heq]
  exact (EuclideanGeometry.rot90CLM.continuous.comp_continuousOn hg).inner hh

/-! ### Section 2: General Surface Integral Transport Law (Section 4, eq. (18)) -/

/-- Pointwise time-derivative identity for `φ(τ, s) * ‖∂_s Γ(τ, s)‖` splitting into the CMS
integrand `(∇̇ φ - C φ B_α^α) ‖∂_s Γ‖` and the tangential flux derivative `∂_s (φ v_s)`. -/
private lemma pointwise_curveIntegral_deriv {σ : ℝ} (hσ : σ ^ 2 = 1)
    {Γ : ℝ → ℝ → ℝ²} {φ : ℝ → ℝ → ℝ} {τ₀ s : ℝ}
    (hΓs2_diff : DifferentiableAt ℝ (deriv (Γ τ₀)) s)
    (hΓt_s_diff : DifferentiableAt ℝ (fun r ↦ deriv (fun t ↦ Γ t r) τ₀) s)
    (hΓ_mix : HasDerivAt (fun τ ↦ deriv (Γ τ) s)
      (deriv (fun r ↦ deriv (fun t ↦ Γ t r) τ₀) s) τ₀)
    (hφt : DifferentiableAt ℝ (fun t ↦ φ t s) τ₀)
    (hφs : DifferentiableAt ℝ (φ τ₀) s)
    (hreg : deriv (Γ τ₀) s ≠ 0) :
    HasDerivAt (fun τ ↦ φ τ s * ‖deriv (Γ τ) s‖)
      ((invariantTimeDeriv Γ φ τ₀ s -
        curveNormalVelocity σ Γ τ₀ s * φ τ₀ s * curveMeanCurvature σ (Γ τ₀) s) *
        ‖deriv (Γ τ₀) s‖ +
        deriv (fun r ↦ φ τ₀ r * curveTangentialVelocity Γ τ₀ r) s) τ₀ := by
  have hnorm_ne : ‖deriv (Γ τ₀) s‖ ≠ 0 := norm_ne_zero_iff.mpr hreg
  have h_norm_sq : HasDerivAt (fun τ ↦ ‖deriv (Γ τ) s‖ ^ 2)
      (2 * ⟪deriv (Γ τ₀) s, deriv (fun r ↦ deriv (fun t ↦ Γ t r) τ₀) s⟫_ℝ) τ₀ := by
    have h1 := hΓ_mix.inner ℝ hΓ_mix
    simp only [real_inner_self_eq_norm_sq] at h1
    convert h1 using 1; rw [real_inner_comm]; ring
  have h_norm : HasDerivAt (fun τ ↦ ‖deriv (Γ τ) s‖)
      ⟪EuclideanGeometry.planarUnitTangent (Γ τ₀) s,
        deriv (fun r ↦ deriv (fun t ↦ Γ t r) τ₀) s⟫_ℝ τ₀ := by
    have hsqrt := h_norm_sq.sqrt (pow_ne_zero 2 hnorm_ne)
    have heq : (fun τ ↦ √(‖deriv (Γ τ) s‖ ^ 2)) = fun τ ↦ ‖deriv (Γ τ) s‖ :=
      funext fun τ ↦ Real.sqrt_sq (norm_nonneg _)
    rw [heq, Real.sqrt_sq (norm_nonneg _)] at hsqrt
    convert hsqrt using 1
    rw [EuclideanGeometry.planarUnitTangent_def, inner_smul_left, RCLike.conj_to_real]
    field_simp [hnorm_ne]
  have h_prod := hφt.hasDerivAt.fun_mul h_norm
  have hT_deriv := hasDerivAt_planarUnitTangent_of_diff hΓs2_diff hreg
  have hvs_deriv : HasDerivAt (fun r ↦ curveTangentialVelocity Γ τ₀ r)
      (⟪deriv (fun t ↦ Γ t s) τ₀,
          (EuclideanGeometry.planarSignedCurvature (Γ τ₀) s * ‖deriv (Γ τ₀) s‖) •
            EuclideanGeometry.planarUnitNormal (Γ τ₀) s⟫_ℝ +
        ⟪deriv (fun r ↦ deriv (fun t ↦ Γ t r) τ₀) s,
          EuclideanGeometry.planarUnitTangent (Γ τ₀) s⟫_ℝ) s := by
    have h1 := hΓt_s_diff.hasDerivAt.inner ℝ hT_deriv
    have heq : (fun r ↦
        ⟪deriv (fun t ↦ Γ t r) τ₀, EuclideanGeometry.planarUnitTangent (Γ τ₀) r⟫_ℝ) =
        fun r ↦ curveTangentialVelocity Γ τ₀ r :=
      funext fun r ↦ (curveTangentialVelocity_def Γ τ₀ r).symm
    rwa [heq] at h1
  have hflux_deriv := hφs.hasDerivAt.fun_mul hvs_deriv
  convert h_prod using 1
  rw [hflux_deriv.deriv, invariantTimeDeriv_def, curveMeanCurvature_def, curveNormalVelocity_def,
    curveUnitNormal_def, inner_smul_right, inner_smul_right,
    real_inner_comm (deriv (fun r ↦ deriv (fun t ↦ Γ t r) τ₀) s)]
  have hσ_mul : σ * ⟪deriv (fun t ↦ Γ t s) τ₀, EuclideanGeometry.planarUnitNormal (Γ τ₀) s⟫_ℝ *
      φ τ₀ s * (σ * EuclideanGeometry.planarSignedCurvature (Γ τ₀) s) =
      ⟪deriv (fun t ↦ Γ t s) τ₀, EuclideanGeometry.planarUnitNormal (Γ τ₀) s⟫_ℝ *
        φ τ₀ s * EuclideanGeometry.planarSignedCurvature (Γ τ₀) s := by
    calc σ * ⟪deriv (fun t ↦ Γ t s) τ₀, EuclideanGeometry.planarUnitNormal (Γ τ₀) s⟫_ℝ *
          φ τ₀ s * (σ * EuclideanGeometry.planarSignedCurvature (Γ τ₀) s)
        = σ ^ 2 * (⟪deriv (fun t ↦ Γ t s) τ₀, EuclideanGeometry.planarUnitNormal (Γ τ₀) s⟫_ℝ *
            φ τ₀ s * EuclideanGeometry.planarSignedCurvature (Γ τ₀) s) := by ring
      _ = 1 * _ := by rw [hσ]
      _ = _ := one_mul _
  rw [hσ_mul]
  field_simp [hnorm_ne]
  ring

/-- **General surface integral transport law with boundary flux (Section 4, eq. (18)).**
For any $C^2$ regular moving planar curve family `Γ(τ, s)` on `[a, b]` and $C^1$ scalar field
`φ(τ, s)`, the time derivative of `∫_a^b φ(τ, s) ‖∂_s Γ(τ, s)‖ ds` at `τ₀` equals
`∫_a^b (∇̇ φ - C φ B_α^α) ‖∂_s Γ‖ ds + [φ v_s]_a^b`. -/
theorem hasDerivAt_curveIntegral_general {σ : ℝ} (hσ : σ ^ 2 = 1)
    {Γ : ℝ → ℝ → ℝ²} {φ : ℝ → ℝ → ℝ} {a b τ₀ : ℝ}
    (hΓ : ContDiff ℝ 2 (Function.uncurry Γ))
    (hφ : ContDiff ℝ 1 (Function.uncurry φ))
    (hreg : ∀ s ∈ uIcc a b, deriv (Γ τ₀) s ≠ 0) :
    HasDerivAt (fun τ ↦ curveIntegral (Γ τ) (φ τ) a b)
      ((∫ s in a..b, (invariantTimeDeriv Γ φ τ₀ s -
        curveNormalVelocity σ Γ τ₀ s * φ τ₀ s * curveMeanCurvature σ (Γ τ₀) s) *
        ‖deriv (Γ τ₀) s‖) +
        (φ τ₀ b * curveTangentialVelocity Γ τ₀ b -
         φ τ₀ a * curveTangentialVelocity Γ τ₀ a)) τ₀ := by
  set F := Function.uncurry Γ
  set G := Function.uncurry φ
  have hΓs_cont := continuous_deriv_space_of_contDiff hΓ
  have hΓt_cont := continuous_deriv_time_of_contDiff hΓ
  have hΓts_cont := continuous_deriv_mixed_of_contDiff hΓ
  have hφt_cont : Continuous (fun p : ℝ × ℝ ↦ deriv (fun t ↦ φ t p.2) p.1) := by
    have heq : (fun p : ℝ × ℝ ↦ deriv (fun t ↦ φ t p.2) p.1) = fun p ↦ fderiv ℝ G p (1, 0) :=
      funext fun ⟨t, r⟩ ↦ (hasDerivAt_uncurry_left (hφ.differentiable one_ne_zero (t, r))).deriv
    rw [heq]
    exact (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h_open : IsOpen {p : ℝ × ℝ | deriv (Γ p.1) p.2 ≠ 0} := isOpen_ne.preimage hΓs_cont
  have h_sub : {τ₀} ×ˢ uIcc a b ⊆ {p : ℝ × ℝ | deriv (Γ p.1) p.2 ≠ 0} := by
    rintro ⟨t, s⟩ ⟨ht, hs⟩
    have hteq : t = τ₀ := mem_singleton_iff.mp ht
    subst hteq
    exact hreg s hs
  obtain ⟨U, V, hU, _, hτ₀U, habV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_uIcc h_open h_sub
  obtain ⟨ε, hε_pos, hεU⟩ := Metric.isOpen_iff.mp hU τ₀ (hτ₀U rfl)
  let I' : ℝ → ℝ → ℝ := fun τ s ↦
    deriv (fun t ↦ φ t s) τ * ‖deriv (Γ τ) s‖ +
      φ τ s * ⟪EuclideanGeometry.planarUnitTangent (Γ τ) s,
        deriv (fun r ↦ deriv (fun t ↦ Γ t r) τ) s⟫_ℝ
  have h_nz : ∀ p ∈ Metric.closedBall τ₀ (ε / 2) ×ˢ uIcc a b, deriv (Γ p.1) p.2 ≠ 0 := by
    intro p hp
    exact hUV ⟨hεU (lt_of_le_of_lt hp.1 (half_lt_self hε_pos)), habV hp.2⟩
  have hI'_contOn : ContinuousOn (Function.uncurry I')
      (Metric.closedBall τ₀ (ε / 2) ×ˢ uIcc a b) := by
    have hT_contOn : ContinuousOn (fun p : ℝ × ℝ ↦ EuclideanGeometry.planarUnitTangent (Γ p.1) p.2)
        (Metric.closedBall τ₀ (ε / 2) ×ˢ uIcc a b) := by
      have heq : (fun p : ℝ × ℝ ↦ EuclideanGeometry.planarUnitTangent (Γ p.1) p.2) =
          fun p ↦ ‖deriv (Γ p.1) p.2‖⁻¹ • deriv (Γ p.1) p.2 :=
        funext fun p ↦ EuclideanGeometry.planarUnitTangent_def (Γ p.1) p.2
      rw [heq]
      exact (hΓs_cont.continuousOn.norm.inv₀ fun p hp ↦ norm_ne_zero_iff.mpr (h_nz p hp)).smul
        hΓs_cont.continuousOn
    exact ((hφt_cont.continuousOn.mul hΓs_cont.continuousOn.norm).add
      (hφ.continuous.continuousOn.mul (hT_contOn.inner hΓts_cont.continuousOn)))
  obtain ⟨M, hM⟩ :=
    ((isCompact_closedBall τ₀ (ε / 2)).prod isCompact_uIcc).exists_bound_of_continuousOn hI'_contOn
  have h_pt : ∀ s ∈ uIcc a b, ∀ τ ∈ Metric.ball τ₀ (ε / 2),
      HasDerivAt (fun t ↦ φ t s * ‖deriv (Γ t) s‖) (I' τ s) τ := by
    intro s hs τ hτ
    have hτ_reg : deriv (Γ τ) s ≠ 0 := h_nz (τ, s) ⟨Metric.ball_subset_closedBall hτ, hs⟩
    have hnorm_ne : ‖deriv (Γ τ) s‖ ≠ 0 := norm_ne_zero_iff.mpr hτ_reg
    have hmix := hasDerivAt_deriv_space_of_contDiff hΓ τ s
    have h_nsq : HasDerivAt (fun t ↦ ‖deriv (Γ t) s‖ ^ 2)
        (2 * ⟪deriv (Γ τ) s, deriv (fun r ↦ deriv (fun t ↦ Γ t r) τ) s⟫_ℝ) τ := by
      have h1 := hmix.inner ℝ hmix
      simp only [real_inner_self_eq_norm_sq] at h1
      convert h1 using 1; rw [real_inner_comm]; ring
    have h_n : HasDerivAt (fun t ↦ ‖deriv (Γ t) s‖)
        ⟪EuclideanGeometry.planarUnitTangent (Γ τ) s,
          deriv (fun r ↦ deriv (fun t ↦ Γ t r) τ) s⟫_ℝ τ := by
      have hsqrt := h_nsq.sqrt (pow_ne_zero 2 hnorm_ne)
      have heq : (fun t ↦ √(‖deriv (Γ t) s‖ ^ 2)) = fun t ↦ ‖deriv (Γ t) s‖ :=
        funext fun t ↦ Real.sqrt_sq (norm_nonneg _)
      rw [heq, Real.sqrt_sq (norm_nonneg _)] at hsqrt
      convert hsqrt using 1
      rw [EuclideanGeometry.planarUnitTangent_def, inner_smul_left, RCLike.conj_to_real]
      field_simp [hnorm_ne]
    have hφ_diff : DifferentiableAt ℝ (fun t ↦ φ t s) τ :=
      (hasDerivAt_uncurry_left (hφ.differentiable one_ne_zero (τ, s))).differentiableAt
    exact hφ_diff.hasDerivAt.fun_mul h_n
  have hI'_c : ContinuousOn (I' τ₀) (uIcc a b) :=
    hI'_contOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun s hs ↦ ⟨Metric.mem_closedBall_self (half_pos hε_pos).le, hs⟩)
  have h_diff_int := hasDerivAt_intervalIntegral_of_dominated
    (F := fun τ s ↦ φ τ s * ‖deriv (Γ τ) s‖) (F' := I') (ε := ε / 2) (M := M) (half_pos hε_pos)
    (fun τ _ ↦ ((hφ.continuous.comp (continuous_const.prodMk continuous_id)).mul
      (hΓs_cont.comp (continuous_const.prodMk continuous_id)).norm).continuousOn)
    hI'_c
    (fun s hs τ hτ ↦ hM (τ, s) ⟨Metric.ball_subset_closedBall hτ, hs⟩)
    h_pt
  have hG_diff : Differentiable ℝ (fderiv ℝ F) :=
    (hΓ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hΓs2_d : ∀ s, DifferentiableAt ℝ (deriv (Γ τ₀)) s := fun s ↦ by
    have heq : deriv (Γ τ₀) = fun r ↦ fderiv ℝ F (τ₀, r) (0, 1) :=
      funext fun r ↦ (hasDerivAt_uncurry_right (hΓ.differentiable (by norm_num) (τ₀, r))).deriv
    rw [heq]
    exact (((hG_diff (τ₀, s)).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_pair_right τ₀ s)).clm_apply
      (hasDerivAt_const s ((0 : ℝ), (1 : ℝ)))).differentiableAt
  have hΓts_d : ∀ s, DifferentiableAt ℝ (fun r ↦ deriv (fun t ↦ Γ t r) τ₀) s := fun s ↦ by
    have heq : (fun r ↦ deriv (fun t ↦ Γ t r) τ₀) = fun r ↦ fderiv ℝ F (τ₀, r) (1, 0) :=
      funext fun r ↦ (hasDerivAt_uncurry_left (hΓ.differentiable (by norm_num) (τ₀, r))).deriv
    rw [heq]
    exact (((hG_diff (τ₀, s)).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_pair_right τ₀ s)).clm_apply
      (hasDerivAt_const s ((1 : ℝ), (0 : ℝ)))).differentiableAt
  have hφt_d : ∀ s, DifferentiableAt ℝ (fun t ↦ φ t s) τ₀ := fun s ↦
    (hasDerivAt_uncurry_left (hφ.differentiable one_ne_zero (τ₀, s))).differentiableAt
  have hφs_d : ∀ s, DifferentiableAt ℝ (φ τ₀) s := fun s ↦
    (hasDerivAt_uncurry_right (hφ.differentiable one_ne_zero (τ₀, s))).differentiableAt
  have h_eq_pt : EqOn (I' τ₀) (fun s ↦
      (invariantTimeDeriv Γ φ τ₀ s -
        curveNormalVelocity σ Γ τ₀ s * φ τ₀ s * curveMeanCurvature σ (Γ τ₀) s) *
        ‖deriv (Γ τ₀) s‖ +
        deriv (fun r ↦ φ τ₀ r * curveTangentialVelocity Γ τ₀ r) s) (uIcc a b) := by
    intro s hs
    exact (h_pt s hs τ₀ (Metric.mem_ball_self (half_pos hε_pos))).unique
      (pointwise_curveIntegral_deriv hσ (hΓs2_d s) (hΓts_d s)
        (hasDerivAt_deriv_space_of_contDiff hΓ τ₀ s) (hφt_d s) (hφs_d s) (hreg s hs))
  have hflux_hasDeriv : ∀ s ∈ uIcc a b,
      HasDerivAt (fun r ↦ φ τ₀ r * curveTangentialVelocity Γ τ₀ r)
        (deriv (fun r ↦ φ τ₀ r * curveTangentialVelocity Γ τ₀ r) s) s := by
    intro s hs
    have hT_d : DifferentiableAt ℝ (EuclideanGeometry.planarUnitTangent (Γ τ₀)) s :=
      (hasDerivAt_planarUnitTangent_of_diff (hΓs2_d s) (hreg s hs)).differentiableAt
    have hvs_d : DifferentiableAt ℝ (fun r ↦ curveTangentialVelocity Γ τ₀ r) s := by
      have heq : (fun r ↦ curveTangentialVelocity Γ τ₀ r) =
          fun r ↦ ⟪deriv (fun t ↦ Γ t r) τ₀, EuclideanGeometry.planarUnitTangent (Γ τ₀) r⟫_ℝ :=
        funext fun r ↦ curveTangentialVelocity_def Γ τ₀ r
      rw [heq]
      exact (hΓts_d s).inner ℝ hT_d
    exact ((hφs_d s).mul hvs_d).hasDerivAt
  have hcms_cont : ContinuousOn (fun s ↦
      (invariantTimeDeriv Γ φ τ₀ s -
        curveNormalVelocity σ Γ τ₀ s * φ τ₀ s * curveMeanCurvature σ (Γ τ₀) s) *
        ‖deriv (Γ τ₀) s‖) (uIcc a b) := by
    have hΓs_c : Continuous (deriv (Γ τ₀)) := hΓs_cont.comp (continuous_const.prodMk continuous_id)
    have hΓs2_c : Continuous (deriv (deriv (Γ τ₀))) := by
      have heq : deriv (deriv (Γ τ₀)) = fun r ↦ fderiv ℝ (fderiv ℝ F) (τ₀, r) (0, 1) (0, 1) := by
        funext r
        have h1 : deriv (Γ τ₀) = fun u ↦ fderiv ℝ F (τ₀, u) (0, 1) :=
          funext fun u ↦ (hasDerivAt_uncurry_right (hΓ.differentiable (by norm_num) (τ₀, u))).deriv
        rw [h1]
        have h2 : HasDerivAt (fun u ↦ fderiv ℝ F (τ₀, u) (0, 1))
            (fderiv ℝ (fderiv ℝ F) (τ₀, r) (0, 1) (0, 1)) r := by
          simpa using ((hG_diff (τ₀, r)).hasFDerivAt.comp_hasDerivAt r
            (hasDerivAt_pair_right τ₀ r)).clm_apply (hasDerivAt_const r ((0 : ℝ), (1 : ℝ)))
        exact h2.deriv
      rw [heq]
      have h2 : Continuous (fderiv ℝ (fderiv ℝ F)) :=
        (hΓ.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
      exact ((h2.comp (continuous_const.prodMk continuous_id)).clm_apply continuous_const).clm_apply
        continuous_const
    have hΓt_c : Continuous (fun s ↦ deriv (fun t ↦ Γ t s) τ₀) :=
      hΓt_cont.comp (continuous_const.prodMk continuous_id)
    have hφ_c : Continuous (φ τ₀) := hφ.continuous.comp (continuous_const.prodMk continuous_id)
    have hφt_c : Continuous (fun s ↦ deriv (fun t ↦ φ t s) τ₀) :=
      hφt_cont.comp (continuous_const.prodMk continuous_id)
    have hφs_c : Continuous (deriv (φ τ₀)) := by
      have heq : deriv (φ τ₀) = fun r ↦ fderiv ℝ G (τ₀, r) (0, 1) :=
        funext fun r ↦ (hasDerivAt_uncurry_right (hφ.differentiable one_ne_zero (τ₀, r))).deriv
      rw [heq]
      exact ((hφ.continuous_fderiv one_ne_zero).comp
        (continuous_const.prodMk continuous_id)).clm_apply continuous_const
    have hT_c : ContinuousOn (EuclideanGeometry.planarUnitTangent (Γ τ₀)) (uIcc a b) := by
      have heq : EuclideanGeometry.planarUnitTangent (Γ τ₀) =
          fun s ↦ ‖deriv (Γ τ₀) s‖⁻¹ • deriv (Γ τ₀) s :=
        funext fun s ↦ EuclideanGeometry.planarUnitTangent_def (Γ τ₀) s
      rw [heq]
      exact (hΓs_c.continuousOn.norm.inv₀ fun s hs ↦ norm_ne_zero_iff.mpr (hreg s hs)).smul
        hΓs_c.continuousOn
    have hN_c : ContinuousOn (curveUnitNormal σ (Γ τ₀)) (uIcc a b) := by
      have heq : curveUnitNormal σ (Γ τ₀) = fun s ↦
          σ • EuclideanGeometry.rot90CLM (EuclideanGeometry.planarUnitTangent (Γ τ₀) s) := by
        ext s i; simp [curveUnitNormal_def, EuclideanGeometry.planarUnitNormal_def]
      rw [heq]
      exact (EuclideanGeometry.rot90CLM.continuous.comp_continuousOn hT_c).const_smul σ
    have hC_c : ContinuousOn (curveNormalVelocity σ Γ τ₀) (uIcc a b) := by
      have heq : curveNormalVelocity σ Γ τ₀ =
          fun s ↦ ⟪deriv (fun t ↦ Γ t s) τ₀, curveUnitNormal σ (Γ τ₀) s⟫_ℝ :=
        funext fun s ↦ curveNormalVelocity_def σ Γ τ₀ s
      rw [heq]
      exact hΓt_c.continuousOn.inner hN_c
    have hv_c : ContinuousOn (curveTangentialVelocity Γ τ₀) (uIcc a b) := by
      have heq : curveTangentialVelocity Γ τ₀ =
          fun s ↦ ⟪deriv (fun t ↦ Γ t s) τ₀, EuclideanGeometry.planarUnitTangent (Γ τ₀) s⟫_ℝ :=
        funext fun s ↦ curveTangentialVelocity_def Γ τ₀ s
      rw [heq]
      exact hΓt_c.continuousOn.inner hT_c
    have hκ_c : ContinuousOn (curveMeanCurvature σ (Γ τ₀)) (uIcc a b) := by
      have heq : curveMeanCurvature σ (Γ τ₀) = fun s ↦
          σ * (EuclideanGeometry.planarCross (deriv (Γ τ₀) s) (deriv (deriv (Γ τ₀)) s) /
            ‖deriv (Γ τ₀) s‖ ^ 3) :=
        funext fun s ↦ by simp [curveMeanCurvature_def, EuclideanGeometry.planarSignedCurvature_def]
      rw [heq]
      exact continuousOn_const.mul
        ((continuous_planarCross hΓs_c hΓs2_c).continuousOn.div
          (hΓs_c.continuousOn.norm.pow 3)
          fun s hs ↦ pow_ne_zero 3 (norm_ne_zero_iff.mpr (hreg s hs)))
    have hinv_c : ContinuousOn (invariantTimeDeriv Γ φ τ₀) (uIcc a b) := by
      have heq : invariantTimeDeriv Γ φ τ₀ = fun s ↦
          deriv (fun t ↦ φ t s) τ₀ -
            (curveTangentialVelocity Γ τ₀ s / ‖deriv (Γ τ₀) s‖) * deriv (φ τ₀) s :=
        funext fun s ↦ invariantTimeDeriv_def Γ φ τ₀ s
      rw [heq]
      exact hφt_c.continuousOn.sub
        ((hv_c.div hΓs_c.continuousOn.norm fun s hs ↦ norm_ne_zero_iff.mpr (hreg s hs)).mul
          hφs_c.continuousOn)
    exact (hinv_c.sub ((hC_c.mul hφ_c.continuousOn).mul hκ_c)).mul hΓs_c.continuousOn.norm
  have hflux'_c : ContinuousOn (deriv (fun r ↦ φ τ₀ r * curveTangentialVelocity Γ τ₀ r))
      (uIcc a b) :=
    (hI'_c.sub hcms_cont).congr fun s hs ↦ eq_sub_of_add_eq' (h_eq_pt hs).symm
  have h_int_eq : (∫ s in a..b, I' τ₀ s) =
      (∫ s in a..b, (invariantTimeDeriv Γ φ τ₀ s -
        curveNormalVelocity σ Γ τ₀ s * φ τ₀ s * curveMeanCurvature σ (Γ τ₀) s) *
        ‖deriv (Γ τ₀) s‖) +
      (φ τ₀ b * curveTangentialVelocity Γ τ₀ b - φ τ₀ a * curveTangentialVelocity Γ τ₀ a) := by
    rw [intervalIntegral.integral_congr h_eq_pt,
      intervalIntegral.integral_add hcms_cont.intervalIntegrable hflux'_c.intervalIntegrable,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hflux_hasDeriv hflux'_c.intervalIntegrable]
  rw [h_int_eq] at h_diff_int
  have heq_ci : (fun τ ↦ curveIntegral (Γ τ) (φ τ) a b) =
      fun τ ↦ ∫ s in a..b, φ τ s * ‖deriv (Γ τ) s‖ :=
    funext fun τ ↦ curveIntegral_def (Γ τ) (φ τ) a b
  rw [heq_ci]
  exact h_diff_int

/-- **Surface integral transport law for fixed-endpoint moving curves (Section 4, eq. (18)).** -/
theorem hasDerivAt_curveIntegral_fixedEndpoints {σ : ℝ} (hσ : σ ^ 2 = 1)
    {Γ : ℝ → ℝ → ℝ²} {φ : ℝ → ℝ → ℝ} {a b τ₀ : ℝ}
    (hΓ : ContDiff ℝ 2 (Function.uncurry Γ))
    (hφ : ContDiff ℝ 1 (Function.uncurry φ))
    (hreg : ∀ s ∈ uIcc a b, deriv (Γ τ₀) s ≠ 0)
    (ha : deriv (fun t ↦ Γ t a) τ₀ = 0)
    (hb : deriv (fun t ↦ Γ t b) τ₀ = 0) :
    HasDerivAt (fun τ ↦ curveIntegral (Γ τ) (φ τ) a b)
      (∫ s in a..b, (invariantTimeDeriv Γ φ τ₀ s -
        curveNormalVelocity σ Γ τ₀ s * φ τ₀ s * curveMeanCurvature σ (Γ τ₀) s) *
        ‖deriv (Γ τ₀) s‖) τ₀ := by
  have h := hasDerivAt_curveIntegral_general hσ hΓ hφ hreg
  have hva : curveTangentialVelocity Γ τ₀ a = 0 := by simp [curveTangentialVelocity_def, ha]
  have hvb : curveTangentialVelocity Γ τ₀ b = 0 := by simp [curveTangentialVelocity_def, hb]
  rw [hva, hvb, mul_zero, mul_zero, sub_self, add_zero] at h
  exact h

/-- **Surface integral transport law for closed periodic moving curves (Section 4, eq. (18)).** -/
theorem hasDerivAt_curveIntegral_periodic {σ : ℝ} (hσ : σ ^ 2 = 1)
    {Γ : ℝ → ℝ → ℝ²} {φ : ℝ → ℝ → ℝ} {a b τ₀ : ℝ}
    (hΓ : ContDiff ℝ 2 (Function.uncurry Γ))
    (hφ : ContDiff ℝ 1 (Function.uncurry φ))
    (hreg : ∀ s ∈ uIcc a b, deriv (Γ τ₀) s ≠ 0)
    (hφ_per : φ τ₀ b = φ τ₀ a)
    (hΓs_per : deriv (Γ τ₀) b = deriv (Γ τ₀) a)
    (hΓt_per : deriv (fun t ↦ Γ t b) τ₀ = deriv (fun t ↦ Γ t a) τ₀) :
    HasDerivAt (fun τ ↦ curveIntegral (Γ τ) (φ τ) a b)
      (∫ s in a..b, (invariantTimeDeriv Γ φ τ₀ s -
        curveNormalVelocity σ Γ τ₀ s * φ τ₀ s * curveMeanCurvature σ (Γ τ₀) s) *
        ‖deriv (Γ τ₀) s‖) τ₀ := by
  have h := hasDerivAt_curveIntegral_general hσ hΓ hφ hreg
  have hv : curveTangentialVelocity Γ τ₀ b = curveTangentialVelocity Γ τ₀ a := by
    simp [curveTangentialVelocity_def, EuclideanGeometry.planarUnitTangent_def, hΓs_per, hΓt_per]
  rw [hφ_per, hv, sub_self, add_zero] at h
  exact h

/-! ### Section 3: Surface Integral Transport for $C^2$ Normal Variations (Section 4, eq. (18)) -/

/-- **Surface integral transport law for a normal variation of a $C^2$ curve
(Section 4, eq. (18)).**
Requires only `ContDiff ℝ 2 γ`, `ContDiff ℝ 1 C`, and `ContDiffOn ℝ 1 F U` on an open neighborhood
`U` of `γ '' uIcc a b`. -/
theorem hasDerivAt_curveIntegral_normalVariation {σ : ℝ}
    {γ : ℝ → ℝ²} {C : ℝ → ℝ} {F : ℝ² → ℝ} {U : Set ℝ²} {a b : ℝ}
    (hγ : ContDiff ℝ 2 γ) (hC : ContDiff ℝ 1 C)
    (hU : IsOpen U) (hγU : ∀ s ∈ uIcc a b, γ s ∈ U) (hF : ContDiffOn ℝ 1 F U)
    (hreg : ∀ s ∈ uIcc a b, deriv γ s ≠ 0) :
    HasDerivAt
      (fun τ ↦ curveIntegral (normalVariation σ γ C τ)
        (fun s ↦ F (normalVariation σ γ C τ s)) a b)
      (∫ s in a..b, C s * (normalDeriv F (curveUnitNormal σ γ s) (γ s) -
        F (γ s) * curveMeanCurvature σ γ s) * ‖deriv γ s‖) 0 := by
  set N : ℝ → ℝ² := curveUnitNormal σ γ
  set W : ℝ → ℝ² := fun s ↦ C s • N s
  have hγ'_cd : ContDiff ℝ 1 (deriv γ) := hγ.deriv'
  have hγ'_cont : Continuous (deriv γ) := hγ'_cd.continuous
  have hγ''_cont : Continuous (deriv (deriv γ)) := hγ'_cd.continuous_deriv le_rfl
  let W' : ℝ → ℝ² := fun s ↦
    C s • ((-(curveMeanCurvature σ γ s * ‖deriv γ s‖)) •
      EuclideanGeometry.planarUnitTangent γ s) + deriv C s • N s
  have hW_hasDeriv : ∀ s ∈ uIcc a b, HasDerivAt W (W' s) s := fun s hs ↦
    (hC.differentiable one_ne_zero s).hasDerivAt.fun_smul
      (hasDerivAt_curveUnitNormal_of_diff (hγ'_cd.differentiable one_ne_zero s) (hreg s hs))
  have hT_contOn : ContinuousOn (EuclideanGeometry.planarUnitTangent γ) (uIcc a b) := by
    have heq : EuclideanGeometry.planarUnitTangent γ = fun s ↦ ‖deriv γ s‖⁻¹ • deriv γ s :=
      funext fun s ↦ EuclideanGeometry.planarUnitTangent_def γ s
    rw [heq]
    exact (hγ'_cont.continuousOn.norm.inv₀ fun s hs ↦ norm_ne_zero_iff.mpr (hreg s hs)).smul
      hγ'_cont.continuousOn
  have hN_contOn : ContinuousOn N (uIcc a b) := by
    have heq : N = fun s ↦
        σ • EuclideanGeometry.rot90CLM (EuclideanGeometry.planarUnitTangent γ s) := by
      ext s i; simp [N, curveUnitNormal_def, EuclideanGeometry.planarUnitNormal_def]
    rw [heq]
    exact (EuclideanGeometry.rot90CLM.continuous.comp_continuousOn hT_contOn).const_smul σ
  have hκ_contOn : ContinuousOn (curveMeanCurvature σ γ) (uIcc a b) := by
    have heq : curveMeanCurvature σ γ = fun s ↦
        σ * (EuclideanGeometry.planarCross (deriv γ s) (deriv (deriv γ) s) / ‖deriv γ s‖ ^ 3) :=
      funext fun s ↦ by simp [curveMeanCurvature_def, EuclideanGeometry.planarSignedCurvature_def]
    rw [heq]
    exact continuousOn_const.mul
      ((continuous_planarCross hγ'_cont hγ''_cont).continuousOn.div
        (hγ'_cont.continuousOn.norm.pow 3)
        fun s hs ↦ pow_ne_zero 3 (norm_ne_zero_iff.mpr (hreg s hs)))
  have hW_contOn : ContinuousOn W (uIcc a b) := hC.continuous.continuousOn.smul hN_contOn
  have hW'_contOn : ContinuousOn W' (uIcc a b) :=
    (hC.continuous.continuousOn.smul
      (((hκ_contOn.mul hγ'_cont.continuousOn.norm).neg).smul hT_contOn)).add
      ((hC.continuous_deriv le_rfl).continuousOn.smul hN_contOn)
  have hderiv_nv : ∀ τ, ∀ s ∈ uIcc a b,
      deriv (normalVariation σ γ C τ) s = deriv γ s + τ • W' s := by
    intro τ s hs
    have h1 : HasDerivAt (fun r ↦ γ r + τ • W r) (deriv γ s + τ • W' s) s :=
      ((hγ.differentiable (by norm_num) s).hasDerivAt).fun_add ((hW_hasDeriv s hs).const_smul τ)
    have heq : normalVariation σ γ C τ = fun r ↦ γ r + τ • W r :=
      funext fun r ↦ normalVariation_def σ γ C τ r
    rw [heq]; exact h1.deriv
  have hK_uIcc : IsCompact (uIcc a b) := isCompact_uIcc
  obtain ⟨m, hm_pos, hm⟩ : ∃ m > 0, ∀ s ∈ uIcc a b, m ≤ ‖deriv γ s‖ := by
    by_cases hne : (uIcc a b).Nonempty
    · obtain ⟨s₀, hs₀, hmin⟩ := hK_uIcc.exists_isMinOn hne hγ'_cont.continuousOn.norm
      exact ⟨‖deriv γ s₀‖, norm_pos_iff.mpr (hreg s₀ hs₀), hmin⟩
    · exact ⟨1, zero_lt_one, fun s hs ↦ (hne ⟨s, hs⟩).elim⟩
  obtain ⟨B, hB⟩ := hK_uIcc.exists_bound_of_continuousOn hW'_contOn
  have hB_pos : 0 < max B 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let ε₁ : ℝ := m / (2 * max B 1)
  have hε₁_pos : 0 < ε₁ := div_pos hm_pos (mul_pos two_pos hB_pos)
  obtain ⟨ε₂, hε₂_pos, hε₂U⟩ : ∃ ε₂ > 0,
      ∀ τ ∈ Metric.closedBall (0 : ℝ) ε₂, ∀ s ∈ uIcc a b, γ s + τ • W s ∈ U := by
    obtain ⟨BW, hBW⟩ := hK_uIcc.exists_bound_of_continuousOn hW_contOn
    have hBW_pos : 0 < max BW 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    by_cases hne : (uIcc a b).Nonempty
    · have hK_img : IsCompact (γ '' uIcc a b) := hK_uIcc.image hγ.continuous
      have hsub : γ '' uIcc a b ⊆ U := by rintro _ ⟨s, hs, rfl⟩; exact hγU s hs
      obtain ⟨r, hr_pos, hrU⟩ := hK_img.exists_thickening_subset_open hU hsub
      refine ⟨r / (2 * max BW 1), div_pos hr_pos (mul_pos two_pos hBW_pos), fun τ hτ s hs ↦ ?_⟩
      apply hrU
      rw [Metric.mem_thickening_iff]
      refine ⟨γ s, mem_image_of_mem γ hs, ?_⟩
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul]
      have hτ_le : ‖τ‖ ≤ r / (2 * max BW 1) := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hτ
      have hW_le : ‖W s‖ ≤ max BW 1 := (hBW s hs).trans (le_max_left _ _)
      calc ‖τ‖ * ‖W s‖
          ≤ (r / (2 * max BW 1)) * max BW 1 :=
            mul_le_mul hτ_le hW_le (norm_nonneg _) (div_pos hr_pos (mul_pos two_pos hBW_pos)).le
        _ = r / 2 := by field_simp [hBW_pos.ne']
        _ < r := half_lt_self hr_pos
    · exact ⟨1, zero_lt_one, fun _ _ s hs ↦ (hne ⟨s, hs⟩).elim⟩
  let ε : ℝ := min ε₁ ε₂
  have hε_pos : 0 < ε := lt_min hε₁_pos hε₂_pos
  have h_nz_nv : ∀ τ ∈ Metric.closedBall (0 : ℝ) ε, ∀ s ∈ uIcc a b,
      deriv γ s + τ • W' s ≠ 0 := by
    intro τ hτ s hs h0
    have h1 : ‖deriv γ s‖ = ‖τ • W' s‖ := by
      have : deriv γ s = -(τ • W' s) := eq_neg_of_add_eq_zero_left h0
      rw [this, norm_neg]
    have hτ_le : ‖τ‖ ≤ ε₁ :=
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hτ : ‖τ‖ ≤ ε).trans (min_le_left _ _)
    have hW'_le : ‖W' s‖ ≤ max B 1 := (hB s hs).trans (le_max_left _ _)
    have h2 : ‖τ • W' s‖ ≤ m / 2 := by
      rw [norm_smul]
      calc ‖τ‖ * ‖W' s‖ ≤ ε₁ * max B 1 := mul_le_mul hτ_le hW'_le (norm_nonneg _) hε₁_pos.le
        _ = m / 2 := by dsimp [ε₁]; field_simp [hB_pos.ne']
    linarith [hm s hs]
  have h_in_U : ∀ τ ∈ Metric.closedBall (0 : ℝ) ε, ∀ s ∈ uIcc a b, γ s + τ • W s ∈ U :=
    fun τ hτ s hs ↦ hε₂U τ (Metric.closedBall_subset_closedBall (min_le_right _ _) hτ) s hs
  let J' : ℝ → ℝ → ℝ := fun τ s ↦
    fderiv ℝ F (γ s + τ • W s) (W s) * ‖deriv γ s + τ • W' s‖ +
      F (γ s + τ • W s) * (⟪deriv γ s + τ • W' s, W' s⟫_ℝ / ‖deriv γ s + τ • W' s‖)
  have h_map_cont : ContinuousOn (fun p : ℝ × ℝ ↦ γ p.2 + p.1 • W p.2)
      (Metric.closedBall (0 : ℝ) ε ×ˢ uIcc a b) :=
    (hγ.continuous.comp continuous_snd).continuousOn.add
      (continuous_fst.continuousOn.smul
        (hW_contOn.comp continuous_snd.continuousOn (fun _ hp ↦ hp.2)))
  have h_vel_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv γ p.2 + p.1 • W' p.2)
      (Metric.closedBall (0 : ℝ) ε ×ˢ uIcc a b) :=
    (hγ'_cont.comp continuous_snd).continuousOn.add
      (continuous_fst.continuousOn.smul
        (hW'_contOn.comp continuous_snd.continuousOn (fun _ hp ↦ hp.2)))
  have hDF_contOn : ContinuousOn (fderiv ℝ F) U := hF.continuousOn_fderiv_of_isOpen hU le_rfl
  have hJ'_contOn : ContinuousOn (Function.uncurry J')
      (Metric.closedBall (0 : ℝ) ε ×ˢ uIcc a b) := by
    have hDF_comp : ContinuousOn (fun p : ℝ × ℝ ↦ fderiv ℝ F (γ p.2 + p.1 • W p.2))
        (Metric.closedBall (0 : ℝ) ε ×ˢ uIcc a b) :=
      hDF_contOn.comp h_map_cont (fun p hp ↦ h_in_U p.1 hp.1 p.2 hp.2)
    have hF_comp : ContinuousOn (fun p : ℝ × ℝ ↦ F (γ p.2 + p.1 • W p.2))
        (Metric.closedBall (0 : ℝ) ε ×ˢ uIcc a b) :=
      hF.continuousOn.comp h_map_cont (fun p hp ↦ h_in_U p.1 hp.1 p.2 hp.2)
    exact ((hDF_comp.clm_apply
        (hW_contOn.comp continuous_snd.continuousOn (fun _ hp ↦ hp.2))).mul
      h_vel_cont.norm).add
      (hF_comp.mul ((h_vel_cont.inner
        (hW'_contOn.comp continuous_snd.continuousOn (fun _ hp ↦ hp.2))).div
        h_vel_cont.norm fun p hp ↦ norm_ne_zero_iff.mpr (h_nz_nv p.1 hp.1 p.2 hp.2)))
  obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : ℝ) ε).prod hK_uIcc).exists_bound_of_continuousOn
    hJ'_contOn
  have h_pt : ∀ s ∈ uIcc a b, ∀ τ ∈ Metric.ball (0 : ℝ) ε,
      HasDerivAt (fun t ↦ F (normalVariation σ γ C t s) * ‖deriv (normalVariation σ γ C t) s‖)
        (J' τ s) τ := by
    intro s hs τ hτ
    have heq : (fun t ↦ F (normalVariation σ γ C t s) * ‖deriv (normalVariation σ γ C t) s‖) =
        fun t ↦ F (γ s + t • W s) * ‖deriv γ s + t • W' s‖ :=
      funext fun t ↦ by rw [normalVariation_def, hderiv_nv t s hs]
    rw [heq]
    have hτc : τ ∈ Metric.closedBall (0 : ℝ) ε := Metric.ball_subset_closedBall hτ
    have hv_ne : deriv γ s + τ • W' s ≠ 0 := h_nz_nv τ hτc s hs
    have hnorm_ne : ‖deriv γ s + τ • W' s‖ ≠ 0 := norm_ne_zero_iff.mpr hv_ne
    have h1 : HasDerivAt (fun t : ℝ ↦ γ s + t • W s) (W s) τ := by
      simpa using ((hasDerivAt_id τ).smul_const (W s)).const_add (γ s)
    have hF_at : DifferentiableAt ℝ F (γ s + τ • W s) :=
      (hF.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (h_in_U τ hτc s hs))
    have hF_d : HasDerivAt (fun t ↦ F (γ s + t • W s)) (fderiv ℝ F (γ s + τ • W s) (W s)) τ :=
      hF_at.hasFDerivAt.comp_hasDerivAt τ h1
    have h2 : HasDerivAt (fun t ↦ deriv γ s + t • W' s) (W' s) τ := by
      simpa using ((hasDerivAt_id τ).smul_const (W' s)).const_add (deriv γ s)
    have hnsq : HasDerivAt (fun t ↦ ‖deriv γ s + t • W' s‖ ^ 2)
        (2 * ⟪deriv γ s + τ • W' s, W' s⟫_ℝ) τ := by
      have hi := h2.inner ℝ h2
      simp only [real_inner_self_eq_norm_sq] at hi
      convert hi using 1; rw [real_inner_comm]; ring
    have hn : HasDerivAt (fun t ↦ ‖deriv γ s + t • W' s‖)
        (⟪deriv γ s + τ • W' s, W' s⟫_ℝ / ‖deriv γ s + τ • W' s‖) τ := by
      have hs' := hnsq.sqrt (pow_ne_zero 2 hnorm_ne)
      have heq' : (fun t : ℝ ↦ √(‖deriv γ s + t • W' s‖ ^ 2)) =
          fun t : ℝ ↦ ‖deriv γ s + t • W' s‖ :=
        funext fun t ↦ Real.sqrt_sq (norm_nonneg _)
      rw [heq', Real.sqrt_sq (norm_nonneg _)] at hs'
      convert hs' using 1; field_simp [hnorm_ne]
    exact hF_d.fun_mul hn
  have h_F_int : ∀ τ ∈ Metric.ball (0 : ℝ) ε,
      ContinuousOn (fun s ↦ F (normalVariation σ γ C τ s) * ‖deriv (normalVariation σ γ C τ) s‖)
        (uIcc a b) := by
    intro τ hτ
    have hτc : τ ∈ Metric.closedBall (0 : ℝ) ε := Metric.ball_subset_closedBall hτ
    have h1 : ContinuousOn (fun s ↦ F (γ s + τ • W s) * ‖deriv γ s + τ • W' s‖) (uIcc a b) := by
      have hm1 : ContinuousOn (fun s ↦ γ s + τ • W s) (uIcc a b) :=
        hγ.continuous.continuousOn.add (hW_contOn.const_smul τ)
      have hm2 : ContinuousOn (fun s ↦ deriv γ s + τ • W' s) (uIcc a b) :=
        hγ'_cont.continuousOn.add (ContinuousOn.const_smul hW'_contOn τ)
      exact (hF.continuousOn.comp hm1 (fun s hs ↦ h_in_U τ hτc s hs)).mul hm2.norm
    exact h1.congr fun s hs ↦ by rw [normalVariation_def, hderiv_nv τ s hs]
  have h_diff_int := hasDerivAt_intervalIntegral_of_dominated
    (F := fun τ s ↦ F (normalVariation σ γ C τ s) * ‖deriv (normalVariation σ γ C τ) s‖)
    (F' := J') (a := a) (b := b) (t₀ := 0) (ε := ε) (M := M) hε_pos
    h_F_int
    (hJ'_contOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun s hs ↦ ⟨Metric.mem_closedBall_self hε_pos.le, hs⟩))
    (fun s hs τ hτ ↦ hM (τ, s) ⟨Metric.ball_subset_closedBall hτ, hs⟩)
    h_pt
  have hJ0 : EqOn (J' 0)
      (fun s ↦ C s * (normalDeriv F (curveUnitNormal σ γ s) (γ s) -
        F (γ s) * curveMeanCurvature σ γ s) * ‖deriv γ s‖) (uIcc a b) := by
    intro s hs
    have hreg_s := hreg s hs
    have hnorm_ne : ‖deriv γ s‖ ≠ 0 := norm_ne_zero_iff.mpr hreg_s
    have hT_norm : ‖EuclideanGeometry.planarUnitTangent γ s‖ = 1 :=
      EuclideanGeometry.norm_planarUnitTangent hreg_s
    have hinner_W' : ⟪deriv γ s, W' s⟫_ℝ =
        -(C s * curveMeanCurvature σ γ s * ‖deriv γ s‖ ^ 2) := by
      dsimp only [W', N]
      rw [inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right]
      have h_inner_T : ⟪deriv γ s, EuclideanGeometry.planarUnitTangent γ s⟫_ℝ = ‖deriv γ s‖ := by
        conv_lhs => rw [EuclideanGeometry.deriv_eq_norm_smul_planarUnitTangent hreg_s]
        rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hT_norm]; ring
      have h_inner_N : ⟪deriv γ s, curveUnitNormal σ γ s⟫_ℝ = 0 := by
        conv_lhs => rw [EuclideanGeometry.deriv_eq_norm_smul_planarUnitTangent hreg_s]
        rw [inner_smul_left, RCLike.conj_to_real, inner_planarUnitTangent_curveUnitNormal, mul_zero]
      rw [h_inner_T, h_inner_N]; ring
    simp only [J', zero_smul, add_zero, W, N, map_smul, smul_eq_mul, normalDeriv_def, hinner_W']
    field_simp [hnorm_ne]
    ring
  rw [intervalIntegral.integral_congr hJ0] at h_diff_int
  have heq_ci : (fun τ ↦ curveIntegral (normalVariation σ γ C τ)
      (fun s ↦ F (normalVariation σ γ C τ s)) a b) =
      fun τ ↦ ∫ s in a..b, F (normalVariation σ γ C τ s) * ‖deriv (normalVariation σ γ C τ) s‖ :=
    funext fun τ ↦ curveIntegral_def _ _ a b
  rw [heq_ci]
  exact h_diff_int

/-! ### Section 4: 2D Enclosed Area Evolution Laws (Section 4, eq. (15)) -/

/-- **2D enclosed signed area evolution for a periodic closed moving curve (Section 4, eq. (15)).**
`(d/dt) A(t) = ∫_a^b C_out(t, s) ‖∂_s Γ(t, s)‖ ds`, where `C_out = curveNormalVelocity (-1) Γ`
is the normal velocity with respect to the exterior (clockwise) normal `(y', -x') / ‖γ'‖`. -/
theorem hasDerivAt_enclosedSignedArea_periodic {Γ : ℝ → ℝ → ℝ²} {a b t₀ : ℝ}
    (hΓ : ContDiff ℝ 2 (Function.uncurry Γ))
    (hreg : ∀ s ∈ uIcc a b, deriv (Γ t₀) s ≠ 0)
    (hΓ_per : Γ t₀ b = Γ t₀ a)
    (hΓt_per : deriv (fun t ↦ Γ t b) t₀ = deriv (fun t ↦ Γ t a) t₀) :
    HasDerivAt (fun t ↦ enclosedSignedArea (Γ t) a b)
      (∫ s in a..b, curveNormalVelocity (-1) Γ t₀ s * ‖deriv (Γ t₀) s‖) t₀ := by
  set F := Function.uncurry Γ
  have hΓs_cont := continuous_deriv_space_of_contDiff hΓ
  have hΓt_cont := continuous_deriv_time_of_contDiff hΓ
  have hΓts_cont := continuous_deriv_mixed_of_contDiff hΓ
  let I' : ℝ → ℝ → ℝ := fun t s ↦
    EuclideanGeometry.planarCross (deriv (fun u ↦ Γ u s) t) (deriv (Γ t) s) +
      EuclideanGeometry.planarCross (Γ t s) (deriv (fun r ↦ deriv (fun u ↦ Γ u r) t) s)
  have hI'_cont : Continuous (Function.uncurry I') :=
    (continuous_planarCross hΓt_cont hΓs_cont).add (continuous_planarCross hΓ.continuous hΓts_cont)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_uIcc).exists_bound_of_continuousOn
    (s := Icc (t₀ - 1) (t₀ + 1) ×ˢ uIcc a b) hI'_cont.continuousOn
  have h_pt : ∀ s ∈ uIcc a b, ∀ t ∈ Metric.ball t₀ 1,
      HasDerivAt (fun u ↦ EuclideanGeometry.planarCross (Γ u s) (deriv (Γ u) s)) (I' t s) t := by
    intro s _ t _
    have h1 : HasDerivAt (fun u ↦ Γ u s) (deriv (fun u ↦ Γ u s) t) t :=
      (hasDerivAt_uncurry_left (hΓ.differentiable (by norm_num) (t, s))).differentiableAt.hasDerivAt
    have h2 := hasDerivAt_deriv_space_of_contDiff hΓ t s
    exact hasDerivAt_planarCross h1 h2
  have h_diff_int := hasDerivAt_intervalIntegral_of_dominated
    (F := fun t s ↦ EuclideanGeometry.planarCross (Γ t s) (deriv (Γ t) s))
    (F' := I') (a := a) (b := b) (t₀ := t₀) (ε := 1) (M := M) zero_lt_one
    (fun t _ ↦ (continuous_planarCross
      (hΓ.continuous.comp (continuous_const.prodMk continuous_id))
      (hΓs_cont.comp (continuous_const.prodMk continuous_id))).continuousOn)
    (hI'_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
    (fun s hs t ht ↦ hM (t, s) ⟨by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
      exact ⟨by linarith, by linarith⟩, hs⟩)
    h_pt
  have hG_diff : Differentiable ℝ (fderiv ℝ F) :=
    (hΓ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have h_ibp : ∀ s ∈ uIcc a b,
      HasDerivAt (fun r ↦ EuclideanGeometry.planarCross (Γ t₀ r) (deriv (fun u ↦ Γ u r) t₀))
        (EuclideanGeometry.planarCross (deriv (Γ t₀) s) (deriv (fun u ↦ Γ u s) t₀) +
          EuclideanGeometry.planarCross (Γ t₀ s)
            (deriv (fun r ↦ deriv (fun u ↦ Γ u r) t₀) s)) s := by
    intro s _
    have h1 : HasDerivAt (Γ t₀) (deriv (Γ t₀) s) s :=
      (hasDerivAt_uncurry_right
        (hΓ.differentiable (by norm_num) (t₀, s))).differentiableAt.hasDerivAt
    have h2 : HasDerivAt (fun r ↦ deriv (fun u ↦ Γ u r) t₀)
        (deriv (fun r ↦ deriv (fun u ↦ Γ u r) t₀) s) s := by
      have heq : (fun r ↦ deriv (fun u ↦ Γ u r) t₀) = fun r ↦ fderiv ℝ F (t₀, r) (1, 0) :=
        funext fun r ↦ (hasDerivAt_uncurry_left (hΓ.differentiable (by norm_num) (t₀, r))).deriv
      rw [heq]
      exact (((hG_diff (t₀, s)).hasFDerivAt.comp_hasDerivAt s
        (hasDerivAt_pair_right t₀ s)).clm_apply
        (hasDerivAt_const s ((1 : ℝ), (0 : ℝ)))).differentiableAt.hasDerivAt
    exact hasDerivAt_planarCross h1 h2
  have h_ibp_int : IntervalIntegrable (fun s ↦
      EuclideanGeometry.planarCross (deriv (Γ t₀) s) (deriv (fun u ↦ Γ u s) t₀) +
        EuclideanGeometry.planarCross (Γ t₀ s)
          (deriv (fun r ↦ deriv (fun u ↦ Γ u r) t₀) s)) volume a b :=
    ((continuous_planarCross (hΓs_cont.comp (continuous_const.prodMk continuous_id))
      (hΓt_cont.comp (continuous_const.prodMk continuous_id))).add
      (continuous_planarCross (hΓ.continuous.comp (continuous_const.prodMk continuous_id))
      (hΓts_cont.comp (continuous_const.prodMk continuous_id)))).intervalIntegrable a b
  have h_ibp_zero : ∫ s in a..b,
      (EuclideanGeometry.planarCross (deriv (Γ t₀) s) (deriv (fun u ↦ Γ u s) t₀) +
        EuclideanGeometry.planarCross (Γ t₀ s)
          (deriv (fun r ↦ deriv (fun u ↦ Γ u r) t₀) s)) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h_ibp h_ibp_int]
    simp [hΓ_per, hΓt_per]
  have hpc_vel : ∀ s ∈ uIcc a b,
      EuclideanGeometry.planarCross (deriv (fun u ↦ Γ u s) t₀) (deriv (Γ t₀) s) =
        curveNormalVelocity (-1) Γ t₀ s * ‖deriv (Γ t₀) s‖ := by
    intro s hs
    rw [curveNormalVelocity_def, curveUnitNormal_def, EuclideanGeometry.planarUnitNormal_def,
      EuclideanGeometry.planarUnitTangent_def, EuclideanGeometry.rot90_smul, smul_smul,
      inner_smul_right, real_inner_comm, ← EuclideanGeometry.planarCross_eq_inner_rot90,
      planarCross_swap (deriv (Γ t₀) s)]
    have hnorm_ne : ‖deriv (Γ t₀) s‖ ≠ 0 := norm_ne_zero_iff.mpr (hreg s hs)
    field_simp [hnorm_ne]
  have h_pt_eq : EqOn (I' t₀) (fun s ↦
      2 * (curveNormalVelocity (-1) Γ t₀ s * ‖deriv (Γ t₀) s‖) +
        (EuclideanGeometry.planarCross (deriv (Γ t₀) s) (deriv (fun u ↦ Γ u s) t₀) +
          EuclideanGeometry.planarCross (Γ t₀ s)
            (deriv (fun r ↦ deriv (fun u ↦ Γ u r) t₀) s))) (uIcc a b) := by
    intro s hs
    simp only [I']
    rw [planarCross_swap (deriv (Γ t₀) s) (deriv (fun u ↦ Γ u s) t₀), hpc_vel s hs]
    ring
  have h1_int : IntervalIntegrable (fun s ↦
      2 * (curveNormalVelocity (-1) Γ t₀ s * ‖deriv (Γ t₀) s‖)) volume a b := by
    have hcont : ContinuousOn (fun s ↦
        2 * EuclideanGeometry.planarCross (deriv (fun u ↦ Γ u s) t₀) (deriv (Γ t₀) s))
        (uIcc a b) :=
      continuousOn_const.mul (continuous_planarCross
        (hΓt_cont.comp (continuous_const.prodMk continuous_id))
        (hΓs_cont.comp (continuous_const.prodMk continuous_id))).continuousOn
    exact (hcont.congr fun s hs ↦ congrArg (2 * ·) (hpc_vel s hs).symm).intervalIntegrable
  have h_int_eq : (1 / 2 : ℝ) * (∫ s in a..b, I' t₀ s) =
      ∫ s in a..b, curveNormalVelocity (-1) Γ t₀ s * ‖deriv (Γ t₀) s‖ := by
    rw [intervalIntegral.integral_congr h_pt_eq,
      intervalIntegral.integral_add h1_int h_ibp_int, h_ibp_zero, add_zero,
      intervalIntegral.integral_const_mul]
    ring
  have hscaled : HasDerivAt (fun t ↦ enclosedSignedArea (Γ t) a b)
      ((1 / 2 : ℝ) * ∫ s in a..b, I' t₀ s) t₀ := by
    have h1 := h_diff_int.const_mul (1 / 2 : ℝ)
    have heq : (fun t ↦ (1 / 2 : ℝ) * ∫ s in a..b, EuclideanGeometry.planarCross (Γ t s)
        (deriv (Γ t) s)) = fun t ↦ enclosedSignedArea (Γ t) a b :=
      funext fun t ↦ (enclosedSignedArea_def (Γ t) a b).symm
    rwa [heq] at h1
  rwa [h_int_eq] at hscaled

/-- **2D enclosed signed area evolution for a normal variation of a periodic $C^2$ curve
(Section 4, eq. (15)).** Requires only `ContDiff ℝ 2 γ` and `ContDiff ℝ 1 C`. -/
theorem hasDerivAt_enclosedSignedArea_normalVariation
    {γ : ℝ → ℝ²} {C : ℝ → ℝ} {a b : ℝ}
    (hγ : ContDiff ℝ 2 γ) (hC : ContDiff ℝ 1 C)
    (hreg : ∀ s ∈ uIcc a b, deriv γ s ≠ 0)
    (hγ_per : γ b = γ a) (hγ'_per : deriv γ b = deriv γ a) (hC_per : C b = C a) :
    HasDerivAt (fun t ↦ enclosedSignedArea (normalVariation (-1) γ C t) a b)
      (∫ s in a..b, C s * ‖deriv γ s‖) 0 := by
  set N : ℝ → ℝ² := curveUnitNormal (-1) γ
  set W : ℝ → ℝ² := fun s ↦ C s • N s
  have hγ'_cd : ContDiff ℝ 1 (deriv γ) := hγ.deriv'
  have hγ'_cont : Continuous (deriv γ) := hγ'_cd.continuous
  have hγ''_cont : Continuous (deriv (deriv γ)) := hγ'_cd.continuous_deriv le_rfl
  let W' : ℝ → ℝ² := fun s ↦
    C s • ((-(curveMeanCurvature (-1) γ s * ‖deriv γ s‖)) •
      EuclideanGeometry.planarUnitTangent γ s) + deriv C s • N s
  have hW_hasDeriv : ∀ s ∈ uIcc a b, HasDerivAt W (W' s) s := fun s hs ↦
    (hC.differentiable one_ne_zero s).hasDerivAt.fun_smul
      (hasDerivAt_curveUnitNormal_of_diff (hγ'_cd.differentiable one_ne_zero s) (hreg s hs))
  have hT_contOn : ContinuousOn (EuclideanGeometry.planarUnitTangent γ) (uIcc a b) := by
    have heq : EuclideanGeometry.planarUnitTangent γ = fun s ↦ ‖deriv γ s‖⁻¹ • deriv γ s :=
      funext fun s ↦ EuclideanGeometry.planarUnitTangent_def γ s
    rw [heq]
    exact (hγ'_cont.continuousOn.norm.inv₀ fun s hs ↦ norm_ne_zero_iff.mpr (hreg s hs)).smul
      hγ'_cont.continuousOn
  have hN_contOn : ContinuousOn N (uIcc a b) := by
    have heq : N = fun s ↦ (-1 : ℝ) •
        EuclideanGeometry.rot90CLM (EuclideanGeometry.planarUnitTangent γ s) := by
      ext s i; simp [N, curveUnitNormal_def, EuclideanGeometry.planarUnitNormal_def]
    rw [heq]
    exact (EuclideanGeometry.rot90CLM.continuous.comp_continuousOn hT_contOn).const_smul (-1 : ℝ)
  have hκ_contOn : ContinuousOn (curveMeanCurvature (-1) γ) (uIcc a b) := by
    have heq : curveMeanCurvature (-1) γ = fun s ↦
        (-1 : ℝ) * (EuclideanGeometry.planarCross (deriv γ s) (deriv (deriv γ) s) /
          ‖deriv γ s‖ ^ 3) :=
      funext fun s ↦ by simp [curveMeanCurvature_def, EuclideanGeometry.planarSignedCurvature_def]
    rw [heq]
    exact continuousOn_const.mul
      ((continuous_planarCross hγ'_cont hγ''_cont).continuousOn.div
        (hγ'_cont.continuousOn.norm.pow 3)
        fun s hs ↦ pow_ne_zero 3 (norm_ne_zero_iff.mpr (hreg s hs)))
  have hW_contOn : ContinuousOn W (uIcc a b) := hC.continuous.continuousOn.smul hN_contOn
  have hW'_contOn : ContinuousOn W' (uIcc a b) :=
    (hC.continuous.continuousOn.smul
      (((hκ_contOn.mul hγ'_cont.continuousOn.norm).neg).smul hT_contOn)).add
      ((hC.continuous_deriv le_rfl).continuousOn.smul hN_contOn)
  have hderiv_nv : ∀ t, ∀ s ∈ uIcc a b,
      deriv (normalVariation (-1) γ C t) s = deriv γ s + t • W' s := by
    intro t s hs
    have h1 : HasDerivAt (fun r ↦ γ r + t • W r) (deriv γ s + t • W' s) s :=
      ((hγ.differentiable (by norm_num) s).hasDerivAt).fun_add ((hW_hasDeriv s hs).const_smul t)
    have heq : normalVariation (-1) γ C t = fun r ↦ γ r + t • W r :=
      funext fun r ↦ normalVariation_def (-1) γ C t r
    rw [heq]; exact h1.deriv
  let c0 : ℝ → ℝ := fun s ↦ EuclideanGeometry.planarCross (γ s) (deriv γ s)
  let c1 : ℝ → ℝ := fun s ↦
    EuclideanGeometry.planarCross (W s) (deriv γ s) + EuclideanGeometry.planarCross (γ s) (W' s)
  let c2 : ℝ → ℝ := fun s ↦ EuclideanGeometry.planarCross (W s) (W' s)
  have hc0_int : IntervalIntegrable c0 volume a b :=
    (continuousOn_planarCross hγ.continuous.continuousOn hγ'_cont.continuousOn).intervalIntegrable
  have hc1_int : IntervalIntegrable c1 volume a b :=
    ((continuousOn_planarCross hW_contOn hγ'_cont.continuousOn).add
      (continuousOn_planarCross hγ.continuous.continuousOn hW'_contOn)).intervalIntegrable
  have hc2_int : IntervalIntegrable c2 volume a b :=
    (continuousOn_planarCross hW_contOn hW'_contOn).intervalIntegrable
  have hpoly : ∀ t, enclosedSignedArea (normalVariation (-1) γ C t) a b =
      (1 / 2 : ℝ) * ((∫ s in a..b, c0 s) + t * (∫ s in a..b, c1 s) +
        t ^ 2 * (∫ s in a..b, c2 s)) := by
    intro t
    rw [enclosedSignedArea_def]
    congr 1
    have heq : EqOn (fun s ↦ EuclideanGeometry.planarCross (normalVariation (-1) γ C t s)
        (deriv (normalVariation (-1) γ C t) s))
        (fun s ↦ c0 s + t * c1 s + t ^ 2 * c2 s) (uIcc a b) := by
      intro s hs
      dsimp only
      rw [normalVariation_def, hderiv_nv t s hs]
      simp only [c0, c1, c2, W, N, EuclideanGeometry.planarCross_eq_inner_rot90,
        EuclideanGeometry.rot90_add, EuclideanGeometry.rot90_smul,
        inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      ring
    rw [intervalIntegral.integral_congr heq,
      intervalIntegral.integral_add (hc0_int.add (hc1_int.const_mul t)) (hc2_int.const_mul (t ^ 2)),
      intervalIntegral.integral_add hc0_int (hc1_int.const_mul t),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hderiv0 : HasDerivAt (fun t ↦ enclosedSignedArea (normalVariation (-1) γ C t) a b)
      ((1 / 2 : ℝ) * ∫ s in a..b, c1 s) 0 := by
    rw [show (fun t ↦ enclosedSignedArea (normalVariation (-1) γ C t) a b) =
        fun t ↦ (1 / 2 : ℝ) * ((∫ s in a..b, c0 s) + t * (∫ s in a..b, c1 s) +
          t ^ 2 * (∫ s in a..b, c2 s)) from funext hpoly]
    have ha' := ((hasDerivAt_id (0 : ℝ)).mul_const (∫ s in a..b, c1 s)).const_add
      (∫ s in a..b, c0 s)
    have hb' := (hasDerivAt_pow 2 (0 : ℝ)).mul_const (∫ s in a..b, c2 s)
    exact (by simpa using ha'.fun_add hb' :
      HasDerivAt (fun t : ℝ ↦ (∫ s in a..b, c0 s) + t * (∫ s in a..b, c1 s) +
        t ^ 2 * (∫ s in a..b, c2 s)) (∫ s in a..b, c1 s) 0).const_mul (1 / 2 : ℝ)
  have h_ibp : ∀ s ∈ uIcc a b,
      HasDerivAt (fun r ↦ EuclideanGeometry.planarCross (γ r) (W r))
        (EuclideanGeometry.planarCross (deriv γ s) (W s) +
          EuclideanGeometry.planarCross (γ s) (W' s)) s := fun s hs ↦
    hasDerivAt_planarCross (hγ.differentiable (by norm_num) s).hasDerivAt (hW_hasDeriv s hs)
  have h_ibp_int : IntervalIntegrable (fun s ↦
      EuclideanGeometry.planarCross (deriv γ s) (W s) +
        EuclideanGeometry.planarCross (γ s) (W' s)) volume a b :=
    ((continuousOn_planarCross hγ'_cont.continuousOn hW_contOn).add
      (continuousOn_planarCross hγ.continuous.continuousOn hW'_contOn)).intervalIntegrable
  have h_ibp_zero : ∫ s in a..b,
      (EuclideanGeometry.planarCross (deriv γ s) (W s) +
        EuclideanGeometry.planarCross (γ s) (W' s)) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h_ibp h_ibp_int]
    have hW_per : W b = W a := by
      simp [W, N, curveUnitNormal_def, EuclideanGeometry.planarUnitNormal_def,
        EuclideanGeometry.planarUnitTangent_def, hγ'_per, hC_per]
    simp [hγ_per, hW_per]
  have hc1_eq : EqOn c1 (fun s ↦ 2 * (C s * ‖deriv γ s‖) +
      (EuclideanGeometry.planarCross (deriv γ s) (W s) +
        EuclideanGeometry.planarCross (γ s) (W' s))) (uIcc a b) := by
    intro s hs
    have hpc_W : EuclideanGeometry.planarCross (W s) (deriv γ s) = C s * ‖deriv γ s‖ := by
      simp only [W, N, curveUnitNormal_def, EuclideanGeometry.planarUnitNormal_def,
        EuclideanGeometry.planarUnitTangent_def, EuclideanGeometry.planarCross_eq_inner_rot90,
        EuclideanGeometry.rot90_smul, EuclideanGeometry.rot90_rot90, inner_smul_left,
        inner_neg_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
      have hnorm_ne : ‖deriv γ s‖ ≠ 0 := norm_ne_zero_iff.mpr (hreg s hs)
      field_simp [hnorm_ne]
    simp only [c1]
    rw [planarCross_swap (deriv γ s) (W s), hpc_W]
    ring
  have h1_int : IntervalIntegrable (fun s ↦ 2 * (C s * ‖deriv γ s‖)) volume a b :=
    (continuousOn_const.mul
      (hC.continuous.continuousOn.mul hγ'_cont.continuousOn.norm)).intervalIntegrable
  have h_int_eq : (1 / 2 : ℝ) * (∫ s in a..b, c1 s) = ∫ s in a..b, C s * ‖deriv γ s‖ := by
    rw [intervalIntegral.integral_congr hc1_eq,
      intervalIntegral.integral_add h1_int h_ibp_int,
      h_ibp_zero, add_zero, intervalIntegral.integral_const_mul]
    ring
  rwa [h_int_eq] at hderiv0

end Papers.arxiv_2608_19496
