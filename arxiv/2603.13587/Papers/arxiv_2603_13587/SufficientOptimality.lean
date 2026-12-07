module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ye Feng, Jianfeng Lu, "State-space models
   through the lens of ensemble control", arXiv:2603.13587v1, https://arxiv.org/abs/2603.13587.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_13587.Defs
public import Papers.arxiv_2603_13587.APriori
public import PaperLib.Optimization.VariationalAnalysis.ClarkeCalculus
public import PaperLib.Optimization.VariationalAnalysis.ConvexBodyClarke
public import PaperLib.Analysis.Matrix.RayleighBound
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import PaperLib.Analysis.Convex.HessianTaylor
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2603_13587.UniformOmegaBounds
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Sufficient Conditions for Optimality in $(\mathbf{P})$ and $(\mathbf{PS})$

Formalization of Section 5 of `arXiv:2603.13587v1` under standard Lean axioms:
Lemma 5.1, Theorem 5.1, and
Corollary 5.1 (`main.tex:957-1132`) in `main.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_13587

open Filter Function MeasureTheory Set
open scoped Topology NNReal ENNReal Interval InnerProductSpace Matrix Matrix.Norms.L2Operator

/-! ### 1. Product Clarke Generalized Gradient Inclusion (Lemma 5.1) -/

section ProductClarke

/-- **Lemma 5.1 (convex case).** Pairing `φ_x (x*, u*)` with `r ∈ ∂_U(φ(x*, ·))(u*)` yields
an element of `∂_{X × U} φ(x*, u*)` when `φ` is convex on `univ ×ˢ U` with continuous `φ_x`. -/
theorem clarke_product_subdiff_convex {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))} (hU_conv : Convex ℝ U)
    (hU_int : (interior U).Nonempty) {φ : X × EuclideanSpace ℝ (Fin m) → ℝ}
    {φ_x : X × EuclideanSpace ℝ (Fin m) → X →L[ℝ] ℝ} (hφ_conv : ConvexOn ℝ (Set.univ ×ˢ U) φ)
    (hφ_deriv : ∀ x : X, ∀ u ∈ U, HasFDerivAt (fun y ↦ φ (y, u)) (φ_x (x, u)) x)
    (hφ_cont : ContinuousOn φ_x (Set.univ ×ˢ U)) {x_star : X} {u_star : EuclideanSpace ℝ (Fin m)}
    (hu_star : u_star ∈ U) {r : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ}
    (hr : r ∈ VariationalAnalysis.clarkeSubdiffOn U (fun u ↦ φ (x_star, u)) u_star) :
    (φ_x (x_star, u_star)).coprod r ∈
      VariationalAnalysis.clarkeSubdiffOn (Set.univ ×ˢ U) φ (x_star, u_star) :=
  VariationalAnalysis.coprod_mem_clarkeSubdiffOn_of_convexOn
    hU_conv hU_int hφ_conv hφ_deriv hφ_cont hu_star hr

/-- **Lemma 5.1 (concave case).** Concave counterpart of `clarke_product_subdiff_convex`. -/
theorem clarke_product_subdiff_concave {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))} (hU_conv : Convex ℝ U)
    (hU_int : (interior U).Nonempty) {φ : X × EuclideanSpace ℝ (Fin m) → ℝ}
    {φ_x : X × EuclideanSpace ℝ (Fin m) → X →L[ℝ] ℝ} (hφ_conc : ConcaveOn ℝ (Set.univ ×ˢ U) φ)
    (hφ_deriv : ∀ x : X, ∀ u ∈ U, HasFDerivAt (fun y ↦ φ (y, u)) (φ_x (x, u)) x)
    (hφ_cont : ContinuousOn φ_x (Set.univ ×ˢ U)) {x_star : X} {u_star : EuclideanSpace ℝ (Fin m)}
    (hu_star : u_star ∈ U) {r : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ}
    (hr : r ∈ VariationalAnalysis.clarkeSubdiffOn U (fun u ↦ φ (x_star, u)) u_star) :
    (φ_x (x_star, u_star)).coprod r ∈
      VariationalAnalysis.clarkeSubdiffOn (Set.univ ×ˢ U) φ (x_star, u_star) :=
  VariationalAnalysis.coprod_mem_clarkeSubdiffOn_of_concaveOn
    hU_conv hU_int hφ_conc hφ_deriv hφ_cont hu_star hr

/-- When `u_star ∈ interior U` maximizes `u ↦ φ (x_star, u)` over a convex body `U`,
`(φ_x (x_star, u_star), 0) ∈ ∂_{X × U} φ(x_star, u_star)`. -/
theorem clarke_max_cond_mem_product_subdiff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))} (hU_conv : Convex ℝ U)
    (hU_int : (interior U).Nonempty) {φ : X × EuclideanSpace ℝ (Fin m) → ℝ}
    {φ_x : X × EuclideanSpace ℝ (Fin m) → X →L[ℝ] ℝ} (hφ_conc : ConcaveOn ℝ (Set.univ ×ˢ U) φ)
    (hφ_deriv : ∀ x : X, ∀ u ∈ U, HasFDerivAt (fun y ↦ φ (y, u)) (φ_x (x, u)) x)
    (hφ_cont : ContinuousOn φ_x (Set.univ ×ˢ U)) {x_star : X} {u_star : EuclideanSpace ℝ (Fin m)}
    (hu_int : u_star ∈ interior U) (hmax : IsMaxOn (fun u ↦ φ (x_star, u)) U u_star) :
    (φ_x (x_star, u_star)).coprod (0 : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) ∈
      VariationalAnalysis.clarkeSubdiffOn (Set.univ ×ˢ U) φ (x_star, u_star) := by
  have hnhds : U ∈ 𝓝 u_star := mem_interior_iff_mem_nhds.mp hu_int
  have h0 : (0 : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) ∈
      VariationalAnalysis.clarkeSubdiffOn U (fun u ↦ φ (x_star, u)) u_star := by
    rw [VariationalAnalysis.clarkeSubdiffOn_of_mem_nhds hnhds]
    exact VariationalAnalysis.zero_mem_clarkeSubdiff_of_isLocalMax
      (Filter.mem_of_superset hnhds hmax)
  exact clarke_product_subdiff_concave hU_conv hU_int hφ_conc hφ_deriv hφ_cont
    (interior_subset hu_int) h0

end ProductClarke

/-! ### 2. General Sufficient Optimality Condition for $(\mathbf{P})$ (Theorem 5.1) -/

section GeneralSufficient

/-- Hamiltonian $\mathcal{H}_t(x, u) := H(x(\cdot), p^*(t, \cdot), u, t)$ on `L²(Ω; ℝⁿ) × ℝᵐ`. -/
noncomputable def lpHamiltonian {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : EnsembleProblem n m Ω) (p_t : Ω → EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (q : Lp (EuclideanSpace ℝ (Fin n)) 2 P.μ × EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∫ ω, (⟪p_t ω, P.b t (q.1 ω) q.2 ω⟫_ℝ - P.L t (q.1 ω) q.2 ω) ∂P.μ

/-- Definitional formula for `lpHamiltonian`. -/
theorem lpHamiltonian_def {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : EnsembleProblem n m Ω)
    (p_t : Ω → EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (q : Lp (EuclideanSpace ℝ (Fin n)) 2 P.μ × EuclideanSpace ℝ (Fin m)) :
    lpHamiltonian P p_t t q = ∫ ω, (⟪p_t ω, P.b t (q.1 ω) q.2 ω⟫_ℝ - P.L t (q.1 ω) q.2 ω) ∂P.μ :=
  by rfl

@[simp]
theorem lpHamiltonian_apply {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : EnsembleProblem n m Ω)
    (p_t : Ω → EuclideanSpace ℝ (Fin n)) (t : ℝ) (x : Lp (EuclideanSpace ℝ (Fin n)) 2 P.μ)
    (u : EuclideanSpace ℝ (Fin m)) :
    lpHamiltonian P p_t t (x, u) = ∫ ω, (⟪p_t ω, P.b t (x ω) u ω⟫_ℝ - P.L t (x ω) u ω) ∂P.μ :=
  by rfl

/-- Compatibility of `lpHamiltonian` with `ensembleHamiltonian` along `MemLp.toLp`. -/
theorem lpHamiltonian_toLp_eq {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : EnsembleProblem n m Ω)
    (p_t x_t : Ω → EuclideanSpace ℝ (Fin n)) (t : ℝ) (hx : MemLp x_t 2 P.μ)
    (u : EuclideanSpace ℝ (Fin m)) :
    lpHamiltonian P p_t t (hx.toLp x_t, u) = ensembleHamiltonian P x_t p_t u t := by
  rw [lpHamiltonian_apply, ensembleHamiltonian_apply]
  refine integral_congr_ae ?_; filter_upwards [hx.coeFn_toLp] with ω hω; rw [hω]

/-- Variational inequality for a concave functional `φ` on `X × U` maximized in `u` at `u₀ ∈ U`,
holding even when `X` has empty interior. -/
theorem concave_variational_ineq {X_sp U_sp : Type*} [NormedAddCommGroup X_sp] [NormedSpace ℝ X_sp]
    [NormedAddCommGroup U_sp] [NormedSpace ℝ U_sp] {X : Set X_sp} {U : Set U_sp}
    {φ : X_sp × U_sp → ℝ} {φ_x : X_sp × U_sp → X_sp →L[ℝ] ℝ} (hφ_conc : ConcaveOn ℝ (X ×ˢ U) φ)
    (hφ_deriv : ∀ x ∈ X, ∀ u ∈ U, HasFDerivAt (fun y ↦ φ (y, u)) (φ_x (x, u)) x)
    (hφ_cont : ContinuousOn φ_x (X ×ˢ U)) {x₀ : X_sp} (hx₀ : x₀ ∈ X) {u₀ : U_sp} (hu₀ : u₀ ∈ U)
    (hmax : IsMaxOn (fun u ↦ φ (x₀, u)) U u₀) :
    ∀ x ∈ X, ∀ u ∈ U, φ (x, u) - φ (x₀, u₀) ≤ φ_x (x₀, u₀) (x - x₀) := by
  intro x hx u hu
  have hX_conv : Convex ℝ X := fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦
    (hφ_conc.1 (mk_mem_prod hy₁ hu₀) (mk_mem_prod hy₂ hu₀) ha hb hab).1
  have hU_conv : Convex ℝ U := fun v₁ hv₁ v₂ hv₂ a b ha hb hab ↦
    (hφ_conc.1 (mk_mem_prod hx₀ hv₁) (mk_mem_prod hx₀ hv₂) ha hb hab).2
  let vx : X_sp := x - x₀; let u_of : ℝ → U_sp := fun h ↦ (1 - h) • u₀ + h • u
  have hu_of : ∀ h ∈ Icc (0 : ℝ) 1, u_of h ∈ U := fun h hh ↦
    hU_conv hu₀ hu (sub_nonneg.mpr hh.2) hh.1 (sub_add_cancel 1 h)
  have hx_s : ∀ s ∈ Icc (0 : ℝ) 1, x₀ + s • vx ∈ X := fun s hs ↦ by
    rw [show x₀ + s • vx = (1 - s) • x₀ + s • x by simp only [vx]; module]
    exact hX_conv hx₀ hx (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
  have hpt_le : ∀ h ∈ Ioo (0 : ℝ) 1, φ (x, u) - φ (x₀, u₀) ≤ φ_x (x₀, u_of h) vx := fun h hh ↦ by
    have h01 : h ∈ Icc (0 : ℝ) 1 := ⟨hh.1.le, hh.2.le⟩
    have hx_h : (1 - h) • x₀ + h • x = x₀ + h • vx := by simp only [vx]; module
    have hconc : (1 - h) * φ (x₀, u₀) + h * φ (x, u) ≤ φ (x₀ + h • vx, u_of h) := by
      simpa only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, hx_h] using hφ_conc.2
        (mk_mem_prod hx₀ hu₀) (mk_mem_prod hx hu) (sub_nonneg.mpr hh.2.le) hh.1.le
        (sub_add_cancel 1 h)
    have hγ : ∀ {s₁ s₂ a b : ℝ}, a + b = 1 → (x₀ + (a * s₁ + b * s₂) • vx, u_of h) =
        a • (x₀ + s₁ • vx, u_of h) + b • (x₀ + s₂ • vx, u_of h) := fun {s₁ s₂ a b} hab ↦
      Prod.ext (by simp only [Prod.fst_add, Prod.smul_fst]; rw [show a = 1 - b by linarith]; module)
        (by simp only [Prod.snd_add, Prod.smul_snd]; rw [← add_smul, hab, one_smul])
    have hg_conv : ConvexOn ℝ (Icc (0 : ℝ) 1) (fun s ↦ -φ (x₀ + s • vx, u_of h)) :=
      ⟨convex_Icc 0 1, fun s₁ hs₁ s₂ hs₂ a b ha hb hab ↦ by
        have hc := hφ_conc.2 (mk_mem_prod (hx_s s₁ hs₁) (hu_of h h01))
          (mk_mem_prod (hx_s s₂ hs₂) (hu_of h h01)) ha hb hab
        rw [← hγ hab] at hc; change -φ (x₀ + (a • s₁ + b • s₂) • vx, u_of h) ≤ _
        simp only [smul_eq_mul] at hc ⊢; linarith⟩
    have hline : HasDerivAt (fun s : ℝ ↦ x₀ + s • vx) vx (0 : ℝ) := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const vx).const_add x₀
    have hfd : HasFDerivAt (fun y ↦ φ (y, u_of h)) (φ_x (x₀, u_of h)) (x₀ + (0 : ℝ) • vx) := by
      simpa only [zero_smul, add_zero] using hφ_deriv x₀ hx₀ (u_of h) (hu_of h h01)
    have hg_deriv : HasDerivAt (fun s : ℝ ↦ -φ (x₀ + s • vx, u_of h))
        (-(φ_x (x₀, u_of h) vx)) (0 : ℝ) := (hfd.comp_hasDerivAt (0 : ℝ) hline).neg
    have hslope := hg_conv.deriv_le_slope (left_mem_Icc.mpr zero_le_one) h01 hh.1
      hg_deriv.differentiableAt
    rw [hg_deriv.deriv, slope_def_field, sub_zero] at hslope
    simp only [zero_smul, add_zero] at hslope
    have h1 := (le_div_iff₀ hh.1).mp hslope
    have h2 : φ (x₀, u_of h) ≤ φ (x₀, u₀) := hmax (hu_of h h01)
    rw [sub_mul, one_mul] at hconc
    exact le_of_mul_le_mul_left (by linarith
      [show -(φ_x (x₀, u_of h) vx) * h = -(h * φ_x (x₀, u_of h) vx) by ring,
       show h * (φ (x, u) - φ (x₀, u₀)) = h * φ (x, u) - h * φ (x₀, u₀) by ring]) hh.1
  have hu_tend : Tendsto (fun h : ℝ ↦ (x₀, u_of h)) (𝓝[>] (0 : ℝ)) (𝓝[X ×ˢ U] (x₀, u₀)) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      have hcont : Continuous fun h : ℝ ↦ (x₀, u_of h) := continuous_const.prodMk
        (((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const))
      simpa only [u_of, sub_zero, one_smul, zero_smul, add_zero] using
        (hcont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds,
      Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one)
        fun h hh ↦ mk_mem_prod hx₀ (hu_of h ⟨hh.1.le, hh.2.le⟩)⟩
  exact ge_of_tendsto (((ContinuousLinearMap.apply ℝ ℝ vx).continuous.tendsto _).comp
    ((hφ_cont (x₀, u₀) (mk_mem_prod hx₀ hu₀)).tendsto.comp hu_tend))
    (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) hpt_le)

private lemma convex_gradient_inner_le_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {g : E → ℝ} (hg : ConvexOn ℝ Set.univ g)
    {x₀ : E} (hdiff : DifferentiableAt ℝ g x₀) (x : E) :
    ⟪gradient g x₀, x - x₀⟫_ℝ ≤ g x - g x₀ := by
  let v := x - x₀
  have hφ_conv : ConvexOn ℝ Set.univ (fun t : ℝ ↦ g (x₀ + t • v)) :=
    ⟨convex_univ, fun s _ t _ a b ha hb hab ↦ by
      change g (x₀ + (a • s + b • t) • v) ≤ a * g (x₀ + s • v) + b * g (x₀ + t • v)
      rw [smul_eq_mul, smul_eq_mul, show x₀ + (a * s + b * t) • v = a • (x₀ + s • v) +
        b • (x₀ + t • v) by rw [show a = 1 - b by linarith]; module]
      exact hg.2 trivial trivial ha hb hab⟩
  have hφ_deriv : HasDerivAt (fun t : ℝ ↦ g (x₀ + t • v)) (fderiv ℝ g x₀ v) 0 :=
    (by simpa using hdiff.hasFDerivAt :
      HasFDerivAt g (fderiv ℝ g x₀) (x₀ + (0 : ℝ) • v)).comp_hasDerivAt
      (0 : ℝ) (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x₀)
  have hle := hφ_conv.deriv_le_slope trivial trivial zero_lt_one hφ_deriv.differentiableAt
  rw [hφ_deriv.deriv, slope_def_field, sub_zero, div_one, ← inner_gradient_left] at hle
  simpa only [zero_smul, one_smul, add_zero, v, add_sub_cancel] using hle

private lemma ac_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f g : ℝ → E} {a b : ℝ} (hf : AbsolutelyContinuousOnInterval f a b)
    (hg : AbsolutelyContinuousOnInterval g a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ ⟪f t, g t⟫_ℝ) a b := by
  obtain ⟨C, hC⟩ := hf.exists_bound; obtain ⟨D, hD⟩ := hg.exists_bound
  have hf' := hf; have hg' := hg; unfold AbsolutelyContinuousOnInterval at hf' hg' ⊢
  refine squeeze_zero' (.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ dist_nonneg) ?_
    (by simpa using (hg'.const_mul C).add (hf'.const_mul D))
  rw [Filter.eventually_inf_principal]; filter_upwards with ⟨n, I⟩ hnI
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  rw [Real.dist_eq, show ⟪f (I i).1, g (I i).1⟫_ℝ - ⟪f (I i).2, g (I i).2⟫_ℝ =
    ⟪f (I i).1, g (I i).1 - g (I i).2⟫_ℝ + ⟪f (I i).1 - f (I i).2, g (I i).2⟫_ℝ by
      rw [inner_sub_right, inner_sub_left]; ring, dist_eq_norm, dist_eq_norm]
  exact ((abs_add_le _ _).trans (add_le_add (abs_real_inner_le_norm _ _)
    (abs_real_inner_le_norm _ _))).trans (add_le_add
    (mul_le_mul_of_nonneg_right (hC _ (hnI.1 i hi).1) (norm_nonneg _))
    ((mul_le_mul_of_nonneg_left (hD _ (hnI.1 i hi).2) (norm_nonneg _)).trans_eq (mul_comm _ _)))

private lemma ibp_adjoint_diff {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : EnsembleProblem n m Ω) {u_star u : ℝ → EuclideanSpace ℝ (Fin m)}
    {x_star x p_star : ℝ → Ω → EuclideanSpace ℝ (Fin n)}
    (hx_adm : IsAdmissiblePair P u_star x_star) (hx : IsAdmissiblePair P u x)
    (hp_adj : IsEnsembleAdjoint P u_star x_star p_star) {ω : Ω}
    (hDxh_int : IntervalIntegrable (fun t ↦
      ⟪p_star t ω, fderiv ℝ (fun y ↦ P.b t y (u_star t) ω) (x_star t ω) (x t ω - x_star t ω)⟫_ℝ -
      fderiv ℝ (fun y ↦ P.L t y (u_star t) ω) (x_star t ω) (x t ω - x_star t ω)) volume 0 P.T)
    (hpb_int : IntervalIntegrable (fun t ↦
      ⟪p_star t ω, P.b t (x t ω) (u t) ω - P.b t (x_star t ω) (u_star t) ω⟫_ℝ) volume 0 P.T) :
    ⟪gradient (fun y ↦ P.g y ω) (x_star P.T ω), x P.T ω - x_star P.T ω⟫_ℝ =
      (∫ t in (0 : ℝ)..P.T, (⟪p_star t ω, fderiv ℝ (fun y ↦ P.b t y (u_star t) ω)
          (x_star t ω) (x t ω - x_star t ω)⟫_ℝ -
        fderiv ℝ (fun y ↦ P.L t y (u_star t) ω) (x_star t ω) (x t ω - x_star t ω))) -
      ∫ t in (0 : ℝ)..P.T,
        ⟪p_star t ω, P.b t (x t ω) (u t) ω - P.b t (x_star t ω) (u_star t) ω⟫_ℝ := by
  obtain ⟨hxs_ac, hxs0, hxs_d⟩ := isEnsembleSolution_iff.mp (isAdmissiblePair_iff.mp hx_adm).2.2.1
  obtain ⟨hx_ac, hx0, hx_d⟩ := isEnsembleSolution_iff.mp (isAdmissiblePair_iff.mp hx).2.2.1
  obtain ⟨hp_ac, hpT, hp_d⟩ := isEnsembleAdjoint_iff.mp hp_adj
  let ξ := fun t ↦ x t ω - x_star t ω; let φ := fun t ↦ ⟪p_star t ω, ξ t⟫_ℝ
  let Dxh := fun t ↦ ⟪p_star t ω, fderiv ℝ (fun y ↦ P.b t y (u_star t) ω) (x_star t ω) (ξ t)⟫_ℝ -
    fderiv ℝ (fun y ↦ P.L t y (u_star t) ω) (x_star t ω) (ξ t)
  let pbD := fun t ↦ ⟪p_star t ω, P.b t (x t ω) (u t) ω - P.b t (x_star t ω) (u_star t) ω⟫_ℝ
  have hftc : ∫ t in (0 : ℝ)..P.T, deriv φ t = φ P.T - φ 0 :=
    (ac_inner (hp_ac ω) ((hx_ac ω).sub (hxs_ac ω))).integral_deriv_eq_sub
  have toIoc : ∀ {p : ℝ → Prop}, (∀ᵐ t ∂volume.restrict (Icc 0 P.T), p t) →
      ∀ᵐ t ∂volume, t ∈ Ioc 0 P.T → p t := fun hp ↦ (ae_restrict_iff' measurableSet_Ioc).mp
    (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hp)
  have hae : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) P.T → deriv φ t = -Dxh t + pbD t := by
    filter_upwards [toIoc (hp_d ω), toIoc (hx_d ω), toIoc (hxs_d ω)] with t h1 h2 h3 hm
    rw [uIoc_of_le P.hT.le] at hm
    have hφd : HasDerivAt φ _ t := (h1 hm).inner ℝ ((h2 hm).sub (h3 hm))
    rw [hφd.deriv, inner_add_left, inner_neg_left, ContinuousLinearMap.adjoint_inner_left,
      inner_gradient_left]; dsimp only [Dxh, pbD]; ring
  rw [intervalIntegral.integral_congr_ae hae, show ∫ t in (0 : ℝ)..P.T, (-Dxh t + pbD t) =
      -(∫ t in (0 : ℝ)..P.T, Dxh t) + ∫ t in (0 : ℝ)..P.T, pbD t by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_add hDxh_int.neg hpb_int,
    show φ P.T = -⟪gradient (fun y ↦ P.g y ω) (x_star P.T ω), ξ P.T⟫_ℝ by
      simp [φ, hpT ω, inner_neg_left],
    show φ 0 = 0 by simp [φ, ξ, hx0 ω, hxs0 ω], sub_zero] at hftc
  change _ = (∫ t in (0 : ℝ)..P.T, Dxh t) - ∫ t in (0 : ℝ)..P.T, pbD t; linarith

/-- **Theorem 5.1 (sufficient conditions for optimality in $(\mathbf{P})$).** -/
theorem suf_opt_cond {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : EnsembleProblem n m Ω)
    {u_star : ℝ → EuclideanSpace ℝ (Fin m)} {x_star p_star : ℝ → Ω → EuclideanSpace ℝ (Fin n)}
    (hx_adm : IsAdmissiblePair P u_star x_star) (hp_adj : IsEnsembleAdjoint P u_star x_star p_star)
    {X : Set (Lp (EuclideanSpace ℝ (Fin n)) 2 P.μ)}
    (hX_adm : ∀ u x, IsAdmissiblePair P u x →
      ∀ t ∈ Icc 0 P.T, ∃ hx : MemLp (x t) 2 P.μ, hx.toLp (x t) ∈ X)
    (hg_conv : ∀ ω, ConvexOn ℝ Set.univ (fun y ↦ P.g y ω))
    (hg_diff : ∀ ω, DifferentiableAt ℝ (fun y ↦ P.g y ω) (x_star P.T ω))
    (hH_conc : ∀ t ∈ Icc 0 P.T, ConcaveOn ℝ (X ×ˢ P.U) (lpHamiltonian P (p_star t) t))
    (Hx : ℝ → Lp (EuclideanSpace ℝ (Fin n)) 2 P.μ × EuclideanSpace ℝ (Fin m) →
      (Lp (EuclideanSpace ℝ (Fin n)) 2 P.μ →L[ℝ] ℝ))
    (hH_fderiv : ∀ t ∈ Icc 0 P.T, ∀ x ∈ X, ∀ u ∈ P.U,
      HasFDerivAt (fun y ↦ lpHamiltonian P (p_star t) t (y, u)) (Hx t (x, u)) x)
    (hH_cont : ∀ t ∈ Icc 0 P.T, ContinuousOn (Hx t) (X ×ˢ P.U))
    (hHx_eq : ∀ t ∈ Icc 0 P.T, ∀ (x_t : Ω → EuclideanSpace ℝ (Fin n)) (hx : MemLp x_t 2 P.μ),
      hx.toLp x_t ∈ X → ∀ u ∈ P.U, ∀ (ξ_t : Ω → EuclideanSpace ℝ (Fin n)) (hξ : MemLp ξ_t 2 P.μ),
      Hx t (hx.toLp x_t, u) (hξ.toLp ξ_t) =
        ∫ ω, (⟪p_star t ω, fderiv ℝ (fun y ↦ P.b t y u ω) (x_t ω) (ξ_t ω)⟫_ℝ -
          fderiv ℝ (fun y ↦ P.L t y u ω) (x_t ω) (ξ_t ω)) ∂P.μ)
    (hmax : ∀ᵐ t ∂volume.restrict (Icc 0 P.T),
      IsMaxOn (fun u ↦ ensembleHamiltonian P (x_star t) (p_star t) u t) P.U (u_star t))
    (hL_int : ∀ u x, IsAdmissiblePair P u x → Integrable
      (Function.uncurry fun t ω ↦ P.L t (x t ω) (u t) ω) ((volume.restrict (Ioc 0 P.T)).prod P.μ))
    (hpb_int : ∀ u x, IsAdmissiblePair P u x → Integrable
      (Function.uncurry fun t ω ↦ ⟪p_star t ω, P.b t (x t ω) (u t) ω⟫_ℝ)
      ((volume.restrict (Ioc 0 P.T)).prod P.μ))
    (hDxh_int : ∀ u x, IsAdmissiblePair P u x → Integrable (Function.uncurry fun t ω ↦
      ⟪p_star t ω, fderiv ℝ (fun y ↦ P.b t y (u_star t) ω) (x_star t ω) (x t ω - x_star t ω)⟫_ℝ -
      fderiv ℝ (fun y ↦ P.L t y (u_star t) ω) (x_star t ω) (x t ω - x_star t ω))
      ((volume.restrict (Ioc 0 P.T)).prod P.μ))
    (hg_int : ∀ u x, IsAdmissiblePair P u x → Integrable (fun ω ↦ P.g (x P.T ω) ω) P.μ)
    (hgradg_int : ∀ u x, IsAdmissiblePair P u x → Integrable (fun ω ↦
      ⟪gradient (fun y ↦ P.g y ω) (x_star P.T ω), x P.T ω - x_star P.T ω⟫_ℝ) P.μ) :
    IsOptimalPair P u_star x_star := by
  have : IsProbabilityMeasure P.μ := P.isProb
  rw [isOptimalPair_iff]; refine ⟨hx_adm, fun u x hx ↦ ?_⟩
  have hu_s := isAdmissibleControl_iff.mp (isAdmissiblePair_iff.mp hx_adm).1
  have hu := isAdmissibleControl_iff.mp (isAdmissiblePair_iff.mp hx).1
  have hLs := hL_int u_star x_star hx_adm; have hL := hL_int u x hx
  have hpbs := hpb_int u_star x_star hx_adm; have hpb := hpb_int u x hx
  let Dxh : ℝ → Ω → ℝ := fun t ω ↦
    ⟪p_star t ω, fderiv ℝ (fun y ↦ P.b t y (u_star t) ω) (x_star t ω) (x t ω - x_star t ω)⟫_ℝ -
      fderiv ℝ (fun y ↦ P.L t y (u_star t) ω) (x_star t ω) (x t ω - x_star t ω)
  let pbD : ℝ → Ω → ℝ := fun t ω ↦
    ⟪p_star t ω, P.b t (x t ω) (u t) ω - P.b t (x_star t ω) (u_star t) ω⟫_ℝ
  let h_pt : (ℝ → Ω → EuclideanSpace ℝ (Fin n)) → (ℝ → EuclideanSpace ℝ (Fin m)) →
      ℝ → Ω → ℝ := fun z v t ω ↦ ⟪p_star t ω, P.b t (z t ω) (v t) ω⟫_ℝ - P.L t (z t ω) (v t) ω
  have hpbD : Integrable (Function.uncurry pbD) ((volume.restrict (Ioc 0 P.T)).prod P.μ) :=
    (hpb.sub hpbs).congr (Eventually.of_forall fun p ↦ by
      simp only [Function.uncurry_def, Pi.sub_apply, pbD, inner_sub_right])
  have hDxh : Integrable (Function.uncurry Dxh) ((volume.restrict (Ioc 0 P.T)).prod P.μ) :=
    hDxh_int u x hx
  have hHxu : Integrable (Function.uncurry (h_pt x u)) ((volume.restrict (Ioc 0 P.T)).prod P.μ) :=
    (hpb.sub hL).congr (Eventually.of_forall fun _ ↦ rfl)
  have hHxs : Integrable (Function.uncurry (h_pt x_star u_star))
      ((volume.restrict (Ioc 0 P.T)).prod P.μ) :=
    (hpbs.sub hLs).congr (Eventually.of_forall fun _ ↦ rfl)
  have toII : ∀ {f : ℝ → Ω → ℝ}, Integrable (Function.uncurry f)
      ((volume.restrict (Ioc 0 P.T)).prod P.μ) → IntervalIntegrable (fun t ↦ ∫ ω, f t ω ∂P.μ)
      volume 0 P.T := fun hi ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le P.hT.le).mpr
    hi.integral_prod_left
  have hg_diff_le : ∫ ω, ⟪gradient (fun y ↦ P.g y ω) (x_star P.T ω),
      x P.T ω - x_star P.T ω⟫_ℝ ∂P.μ ≤
      (∫ ω, P.g (x P.T ω) ω ∂P.μ) - ∫ ω, P.g (x_star P.T ω) ω ∂P.μ := by
    rw [← integral_sub (hg_int u x hx) (hg_int u_star x_star hx_adm)]
    exact integral_mono_ae (hgradg_int u x hx) ((hg_int u x hx).sub (hg_int u_star x_star hx_adm))
      (Eventually.of_forall fun ω ↦ convex_gradient_inner_le_sub (hg_conv ω) (hg_diff ω) _)
  have hibp_ae : ∀ᵐ ω ∂P.μ, ⟪gradient (fun y ↦ P.g y ω) (x_star P.T ω),
      x P.T ω - x_star P.T ω⟫_ℝ =
      (∫ t in (0 : ℝ)..P.T, Dxh t ω) - ∫ t in (0 : ℝ)..P.T, pbD t ω := by
    filter_upwards [hDxh.prod_left_ae, hpbD.prod_left_ae] with ω h1 h2
    exact ibp_adjoint_diff P hx_adm hx hp_adj
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le P.hT.le).mpr h1)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le P.hT.le).mpr h2)
  have h_ibp_int : ∫ ω, ⟪gradient (fun y ↦ P.g y ω) (x_star P.T ω),
      x P.T ω - x_star P.T ω⟫_ℝ ∂P.μ =
      (∫ t in (0 : ℝ)..P.T, ∫ ω, Dxh t ω ∂P.μ) - ∫ t in (0 : ℝ)..P.T, ∫ ω, pbD t ω ∂P.μ := by
    rw [integral_congr_ae hibp_ae, integral_sub
        (by simpa [intervalIntegral.integral_of_le P.hT.le] using hDxh.integral_prod_right)
        (by simpa [intervalIntegral.integral_of_le P.hT.le] using hpbD.integral_prod_right),
      intervalIntegral_integral_swap (a := 0) (b := P.T) (by rwa [uIoc_of_le P.hT.le]),
      intervalIntegral_integral_swap (a := 0) (b := P.T) (by rwa [uIoc_of_le P.hT.le])]
  have hH_ae_le : ∀ᵐ t ∂volume.restrict (Icc 0 P.T),
      (∫ ω, h_pt x u t ω ∂P.μ) - (∫ ω, h_pt x_star u_star t ω ∂P.μ) ≤ ∫ ω, Dxh t ω ∂P.μ := by
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp
      (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hmax)] with t htmax htIoc
    have htIcc := Ioc_subset_Icc_self htIoc
    obtain ⟨hxs_mem, hxs_X⟩ := hX_adm u_star x_star hx_adm t htIcc
    obtain ⟨hx_mem, hx_X⟩ := hX_adm u x hx t htIcc
    have hvi := concave_variational_ineq (hH_conc t htIcc) (hH_fderiv t htIcc) (hH_cont t htIcc)
      hxs_X (hu_s.2 t htIcc) (fun v hv ↦ by simpa only [lpHamiltonian_toLp_eq] using htmax htIoc hv)
      (hx_mem.toLp (x t)) hx_X (u t) (hu.2 t htIcc)
    have hξ_mem : MemLp (fun ω ↦ x t ω - x_star t ω) 2 P.μ := hx_mem.sub hxs_mem
    have hξ_toLp : hx_mem.toLp (x t) - hxs_mem.toLp (x_star t) =
        hξ_mem.toLp (fun ω ↦ x t ω - x_star t ω) := Lp.ext <| by
      filter_upwards [Lp.coeFn_sub (hx_mem.toLp (x t)) (hxs_mem.toLp (x_star t)),
        hx_mem.coeFn_toLp, hxs_mem.coeFn_toLp, hξ_mem.coeFn_toLp] with ω h1 h2 h3 h4
      rw [h1, Pi.sub_apply, h2, h3, h4]
    simpa only [lpHamiltonian_toLp_eq, ensembleHamiltonian_apply, hξ_toLp,
      hHx_eq t htIcc (x_star t) hxs_mem hxs_X (u_star t) (hu_s.2 t htIcc) _ hξ_mem] using hvi
  have hH_int : IntervalIntegrable
      (fun t ↦ (∫ ω, h_pt x u t ω ∂P.μ) - (∫ ω, h_pt x_star u_star t ω ∂P.μ)) volume 0 P.T :=
    (toII hHxu).sub (toII hHxs)
  have hH_time_le := intervalIntegral.integral_mono_ae_restrict P.hT.le hH_int (toII hDxh) hH_ae_le
  have hsub_int : ∫ t in (0 : ℝ)..P.T, ((∫ ω, h_pt x u t ω ∂P.μ) -
      (∫ ω, h_pt x_star u_star t ω ∂P.μ) - ∫ ω, pbD t ω ∂P.μ) = ∫ t in (0 : ℝ)..P.T,
      ((∫ ω, P.L t (x_star t ω) (u_star t) ω ∂P.μ) - ∫ ω, P.L t (x t ω) (u t) ω ∂P.μ) := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le P.hT.le]
    filter_upwards [hL.prod_right_ae, hLs.prod_right_ae, hpb.prod_right_ae,
      hpbs.prod_right_ae] with t htL htLs htpb htpbs
    simp only [Function.uncurry_def] at htL htLs htpb htpbs
    have hpbD_eq : ∫ ω, pbD t ω ∂P.μ = (∫ ω, ⟪p_star t ω, P.b t (x t ω) (u t) ω⟫_ℝ ∂P.μ) -
        ∫ ω, ⟪p_star t ω, P.b t (x_star t ω) (u_star t) ω⟫_ℝ ∂P.μ := by
      simpa only [pbD, inner_sub_right] using integral_sub htpb htpbs
    change (∫ ω, ⟪p_star t ω, P.b t (x t ω) (u t) ω⟫_ℝ - P.L t (x t ω) (u t) ω ∂P.μ) -
      (∫ ω, ⟪p_star t ω, P.b t (x_star t ω) (u_star t) ω⟫_ℝ -
        P.L t (x_star t ω) (u_star t) ω ∂P.μ) - ∫ ω, pbD t ω ∂P.μ = _
    rw [integral_sub htpb htL, integral_sub htpbs htLs, hpbD_eq]; ring
  have h_congr_H : (∫ t in (0 : ℝ)..P.T, ((∫ ω, h_pt x u t ω ∂P.μ) -
        (∫ ω, h_pt x_star u_star t ω ∂P.μ))) - (∫ t in (0 : ℝ)..P.T, ∫ ω, pbD t ω ∂P.μ) =
      (∫ t in (0 : ℝ)..P.T, ∫ ω, P.L t (x_star t ω) (u_star t) ω ∂P.μ) -
        ∫ t in (0 : ℝ)..P.T, ∫ ω, P.L t (x t ω) (u t) ω ∂P.μ := by
    rw [← intervalIntegral.integral_sub hH_int (toII hpbD), hsub_int,
      intervalIntegral.integral_sub (toII hLs) (toII hL)]
  rw [ensembleCost_def, ensembleCost_def]; linarith

/-- Specialization of `suf_opt_cond` on `X = Set.univ` with `u_star t ∈ interior P.U` a.e.,
witnessing `(Hx t (x_star, u_star), 0) ∈ ∂_{L² × U} ℋ_t` and global optimality `IsOptimalPair`. -/
theorem clarke_suf_opt_cond_via_subdiff {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : EnsembleProblem n m Ω) {u_star : ℝ → EuclideanSpace ℝ (Fin m)}
    {x_star p_star : ℝ → Ω → EuclideanSpace ℝ (Fin n)}
    (hx_adm : IsAdmissiblePair P u_star x_star) (hp_adj : IsEnsembleAdjoint P u_star x_star p_star)
    (hU_conv : Convex ℝ P.U) (hU_int : (interior P.U).Nonempty)
    (hu_int : ∀ᵐ t ∂volume.restrict (Icc 0 P.T), u_star t ∈ interior P.U)
    (hX_mem : ∀ u x, IsAdmissiblePair P u x → ∀ t ∈ Icc 0 P.T, MemLp (x t) 2 P.μ)
    (hg_conv : ∀ ω, ConvexOn ℝ Set.univ (fun y ↦ P.g y ω))
    (hg_diff : ∀ ω, DifferentiableAt ℝ (fun y ↦ P.g y ω) (x_star P.T ω))
    (hH_conc : ∀ t ∈ Icc 0 P.T, ConcaveOn ℝ (Set.univ ×ˢ P.U) (lpHamiltonian P (p_star t) t))
    (Hx : ℝ → Lp (EuclideanSpace ℝ (Fin n)) 2 P.μ × EuclideanSpace ℝ (Fin m) →
      (Lp (EuclideanSpace ℝ (Fin n)) 2 P.μ →L[ℝ] ℝ))
    (hH_fderiv : ∀ t ∈ Icc 0 P.T, ∀ x : Lp (EuclideanSpace ℝ (Fin n)) 2 P.μ, ∀ u ∈ P.U,
      HasFDerivAt (fun y ↦ lpHamiltonian P (p_star t) t (y, u)) (Hx t (x, u)) x)
    (hH_cont : ∀ t ∈ Icc 0 P.T, ContinuousOn (Hx t) (Set.univ ×ˢ P.U))
    (hHx_eq : ∀ t ∈ Icc 0 P.T, ∀ (x_t : Ω → EuclideanSpace ℝ (Fin n)) (hx : MemLp x_t 2 P.μ),
      ∀ u ∈ P.U, ∀ (ξ_t : Ω → EuclideanSpace ℝ (Fin n)) (hξ : MemLp ξ_t 2 P.μ),
      Hx t (hx.toLp x_t, u) (hξ.toLp ξ_t) =
        ∫ ω, (⟪p_star t ω, fderiv ℝ (fun y ↦ P.b t y u ω) (x_t ω) (ξ_t ω)⟫_ℝ -
          fderiv ℝ (fun y ↦ P.L t y u ω) (x_t ω) (ξ_t ω)) ∂P.μ)
    (hmax : ∀ᵐ t ∂volume.restrict (Icc 0 P.T),
      IsMaxOn (fun u ↦ ensembleHamiltonian P (x_star t) (p_star t) u t) P.U (u_star t))
    (hL_int : ∀ u x, IsAdmissiblePair P u x → Integrable
      (Function.uncurry fun t ω ↦ P.L t (x t ω) (u t) ω) ((volume.restrict (Ioc 0 P.T)).prod P.μ))
    (hpb_int : ∀ u x, IsAdmissiblePair P u x → Integrable
      (Function.uncurry fun t ω ↦ ⟪p_star t ω, P.b t (x t ω) (u t) ω⟫_ℝ)
      ((volume.restrict (Ioc 0 P.T)).prod P.μ))
    (hDxh_int : ∀ u x, IsAdmissiblePair P u x → Integrable (Function.uncurry fun t ω ↦
      ⟪p_star t ω, fderiv ℝ (fun y ↦ P.b t y (u_star t) ω) (x_star t ω) (x t ω - x_star t ω)⟫_ℝ -
      fderiv ℝ (fun y ↦ P.L t y (u_star t) ω) (x_star t ω) (x t ω - x_star t ω))
      ((volume.restrict (Ioc 0 P.T)).prod P.μ))
    (hg_int : ∀ u x, IsAdmissiblePair P u x → Integrable (fun ω ↦ P.g (x P.T ω) ω) P.μ)
    (hgradg_int : ∀ u x, IsAdmissiblePair P u x → Integrable (fun ω ↦
      ⟪gradient (fun y ↦ P.g y ω) (x_star P.T ω), x P.T ω - x_star P.T ω⟫_ℝ) P.μ) :
    (∀ᵐ t ∂volume.restrict (Icc 0 P.T), ∃ ht : t ∈ Icc 0 P.T,
      (Hx t ((hX_mem u_star x_star hx_adm t ht).toLp (x_star t), u_star t)).coprod
        (0 : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) ∈
      VariationalAnalysis.clarkeSubdiffOn (Set.univ ×ˢ P.U) (lpHamiltonian P (p_star t) t)
        ((hX_mem u_star x_star hx_adm t ht).toLp (x_star t), u_star t)) ∧
    IsOptimalPair P u_star x_star := by
  refine ⟨?_, suf_opt_cond P hx_adm hp_adj (X := Set.univ)
    (fun u x hadm t ht ↦ ⟨hX_mem u x hadm t ht, trivial⟩) hg_conv hg_diff hH_conc Hx
    (fun t ht x _ u hu ↦ hH_fderiv t ht x u hu) hH_cont
    (fun t ht x_t hx _ u hu ξ_t hξ ↦ hHx_eq t ht x_t hx u hu ξ_t hξ)
    hmax hL_int hpb_int hDxh_int hg_int hgradg_int⟩
  rw [ae_restrict_iff' measurableSet_Icc] at hu_int hmax ⊢
  filter_upwards [hu_int, hmax] with t htu htmax htIcc
  refine ⟨htIcc, clarke_max_cond_mem_product_subdiff hU_conv hU_int (hH_conc t htIcc)
    (fun x u hu ↦ hH_fderiv t htIcc x u hu) (hH_cont t htIcc) (htu htIcc) fun v hv ↦ ?_⟩
  simpa only [lpHamiltonian_toLp_eq] using htmax htIcc hv

end GeneralSufficient

/-! ### 3. Concavity and Sufficiency Engine for $(\mathbf{PS})$ (Corollary 5.1) -/

section SSMSufficient

/-- Smallest eigenvalue `λ_min(Cᵀ C)` of the Gram matrix `Cᵀ C` (or `0` when `n = 0`). -/
noncomputable def minEigCtC {d' n : ℕ} (C : Matrix (Fin d') (Fin n) ℝ) : ℝ :=
  if hn : 0 < n then
    (Matrix.posSemidef_transpose_mul_self C).isHermitian.eigenvalues₀
      ⟨Fintype.card (Fin n) - 1, by rw [Fintype.card_fin]; exact Nat.sub_lt hn Nat.one_pos⟩
  else 0

/-- Definitional formula for `minEigCtC`. -/
theorem minEigCtC_def {d' n : ℕ} (C : Matrix (Fin d') (Fin n) ℝ) :
    minEigCtC C = if hn : 0 < n then
      (Matrix.posSemidef_transpose_mul_self C).isHermitian.eigenvalues₀
        ⟨Fintype.card (Fin n) - 1, by rw [Fintype.card_fin]; exact Nat.sub_lt hn Nat.one_pos⟩
    else 0 := by rfl

/-- When `0 < n`, `minEigCtC C` equals the last `eigenvalues₀` entry of `Cᵀ * C`. -/
theorem minEigCtC_eq_eigenvalues₀ {d' n : ℕ} (C : Matrix (Fin d') (Fin n) ℝ) (hn : 0 < n) :
    minEigCtC C = (Matrix.posSemidef_transpose_mul_self C).isHermitian.eigenvalues₀
      ⟨Fintype.card (Fin n) - 1, by rw [Fintype.card_fin]; exact Nat.sub_lt hn Nat.one_pos⟩ := by
  rw [minEigCtC_def]; simp only [hn, ↓reduceDIte]

/-- Nonnegativity of `minEigCtC C`. -/
theorem minEigCtC_nonneg {d' n : ℕ} (C : Matrix (Fin d') (Fin n) ℝ) : 0 ≤ minEigCtC C := by
  by_cases hn : 0 < n
  · rw [minEigCtC_eq_eigenvalues₀ C hn]
    exact (Matrix.posSemidef_transpose_mul_self C).eigenvalues₀_nonneg _
  · rw [minEigCtC_def]; simp only [hn, ↓reduceDIte, le_rfl]

/-- Rayleigh lower bound `minEigCtC C * ‖x‖ ^ 2 ≤ ‖matVec C x‖ ^ 2`. -/
theorem minEigCtC_mul_norm_sq_le {d' n : ℕ} (C : Matrix (Fin d') (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : minEigCtC C * ‖x‖ ^ 2 ≤ ‖matVec C x‖ ^ 2 := by
  by_cases hn : 0 < n
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hbd := Matrix.sqrt_eigenvalues₀_last_mul_norm_le_norm_toEuclideanLin
      (Matrix.posSemidef_transpose_mul_self C) x
    rw [← minEigCtC_eq_eigenvalues₀ C hn] at hbd
    have hsq := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hbd 2
    rwa [mul_pow, Real.sq_sqrt (minEigCtC_nonneg C), ← matVec_eq_toEuclideanLin] at hsq
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst hn0; have hx0 : x = 0 := Subsingleton.elim _ _; subst hx0; simp

/-- When `0 < n` and `C` has full column rank (`Injective C.toEuclideanLin`), `0 < minEigCtC C`. -/
theorem minEigCtC_pos_of_injective {d' n : ℕ} {C : Matrix (Fin d') (Fin n) ℝ} (hn : 0 < n)
    (hC : Function.Injective (Matrix.toEuclideanLin C)) : 0 < minEigCtC C := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hpd : (Cᵀ * C).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨(Matrix.posSemidef_transpose_mul_self C).isHermitian, fun x hx ↦ ?_⟩
    have hCx : C *ᵥ x ≠ 0 := fun h0 ↦ hx <| by
      have hinj := hC (show Matrix.toEuclideanLin C (WithLp.toLp 2 x) =
          Matrix.toEuclideanLin C 0 by ext i; simp [h0])
      ext i; exact congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp i) hinj
    rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hCx
    exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg _) ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
  have heq := (Matrix.posSemidef_transpose_mul_self C).isHermitian.eigenvalues_apply_equivOfCardEq
    ⟨Fintype.card (Fin n) - 1, by rw [Fintype.card_fin]; exact Nat.sub_lt hn Nat.one_pos⟩
  rw [minEigCtC_eq_eigenvalues₀ C hn, ← heq]; exact hpd.eigenvalues_pos _

/-- Uniformly `L^∞`-bounded subset `X_{M_X}` of `L²(Ω; ℝⁿ)`. -/
def ssmStateBoundSet {n m d d' : ℕ} (S : SSMProblem n m d d') (M_A M_B : ℝ) :
    Set (Lp (EuclideanSpace ℝ (Fin n)) 2 S.toEnsembleProblem.μ) :=
  {x | ∀ᵐ ω ∂S.toEnsembleProblem.μ, ‖x ω‖ ≤ constMX S M_A M_B}

/-- Definitional formula for `ssmStateBoundSet`. -/
theorem ssmStateBoundSet_def {n m d d' : ℕ} (S : SSMProblem n m d d') (M_A M_B : ℝ) :
    ssmStateBoundSet S M_A M_B = {x | ∀ᵐ ω ∂S.toEnsembleProblem.μ, ‖x ω‖ ≤ constMX S M_A M_B} :=
  by rfl

@[grind =]
theorem mem_ssmStateBoundSet_iff {n m d d' : ℕ} {S : SSMProblem n m d d'} {M_A M_B : ℝ}
    {x : Lp (EuclideanSpace ℝ (Fin n)) 2 S.toEnsembleProblem.μ} :
    x ∈ ssmStateBoundSet S M_A M_B ↔ ∀ᵐ ω ∂S.μ, ‖x ω‖ ≤ constMX S M_A M_B := by
  simp only [ssmStateBoundSet, mem_ofPred_eq, SSMProblem.toEnsembleProblem_μ]

/-- Convexity of `ssmStateBoundSet S M_A M_B` in `L²(Ω; ℝⁿ)`. -/
theorem convex_ssmStateBoundSet {n m d d' : ℕ} (S : SSMProblem n m d d') (M_A M_B : ℝ) :
    Convex ℝ (ssmStateBoundSet S M_A M_B) := by
  intro x hx y hy a b ha hb hab; simp only [ssmStateBoundSet, mem_ofPred_eq] at hx hy ⊢
  filter_upwards [hx, hy, Lp.coeFn_add (a • x) (b • y), Lp.coeFn_smul a x, Lp.coeFn_smul b y]
    with ω h1 h2 hadd hsm1 hsm2
  rw [hadd, Pi.add_apply, hsm1, hsm2, Pi.smul_apply, Pi.smul_apply]
  calc ‖a • x ω + b • y ω‖ ≤ ‖a • x ω‖ + ‖b • y ω‖ := norm_add_le _ _
    _ = a * ‖x ω‖ + b * ‖y ω‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * constMX S M_A M_B + b * constMX S M_A M_B :=
        add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
    _ = constMX S M_A M_B := by rw [← add_mul, hab, one_mul]

private lemma eqOn_ssmForwardSol_of_isAdmissiblePair {n m d d' : ℕ} {S : SSMProblem n m d d'}
    {M_out M_A M_B : ℝ} (h : SSMRepairedAssumption S M_out M_A M_B)
    {u : ℝ → EuclideanSpace ℝ (Fin m)} {x : ℝ → ↥S.ΩSet → EuclideanSpace ℝ (Fin n)}
    (hx_adm : IsAdmissiblePair S.toEnsembleProblem u x) : ∀ ω : ↥S.ΩSet, ∀ t ∈ Icc 0 S.T,
      x t ω = ssmForwardSol S h u (isAdmissiblePair_iff.mp hx_adm).1 ω.val t := by
  obtain ⟨hu, _, hx_sol, _⟩ := isAdmissiblePair_iff.mp hx_adm
  obtain ⟨hx_ac, hx_0, hx_d⟩ := isEnsembleSolution_iff.mp hx_sol
  rw [SSMProblem.toEnsembleProblem_T] at hx_ac hx_d
  exact fun ω t ht ↦ eqOn_ssmForwardSol_of_isSSMStateTrajectory S h hu (S.hΩ_sub ω.prop)
    (isSSMStateTrajectory_iff.mpr ⟨hx_ac ω, by simpa using hx_0 ω, by simpa using hx_d ω⟩) ht

/-- Every admissible pair `(u, x)` for `S.toEnsembleProblem` satisfies `x t ∈ ssmStateBoundSet`
for all `t ∈ [0, S.T]`. -/
theorem mem_ssmStateBoundSet_of_admissible {n m d d' : ℕ} {S : SSMProblem n m d d'}
    {M_out M_A M_B : ℝ} (h : SSMRepairedAssumption S M_out M_A M_B)
    {u : ℝ → EuclideanSpace ℝ (Fin m)} {x : ℝ → ↥S.ΩSet → EuclideanSpace ℝ (Fin n)}
    (hx_adm : IsAdmissiblePair S.toEnsembleProblem u x) :
    ∀ t ∈ Icc 0 S.T, ∃ hx : MemLp (x t) 2 S.toEnsembleProblem.μ,
      hx.toLp (x t) ∈ ssmStateBoundSet S M_A M_B := by
  have : IsProbabilityMeasure S.toEnsembleProblem.μ := S.toEnsembleProblem.isProb
  obtain ⟨hu, hx_meas, _, _⟩ := isAdmissiblePair_iff.mp hx_adm
  rw [SSMProblem.toEnsembleProblem_T] at hx_meas; intro t ht
  have hbd : ∀ ω : ↥S.ΩSet, ‖x t ω‖ ≤ constMX S M_A M_B := fun ω ↦ by
    rw [eqOn_ssmForwardSol_of_isAdmissiblePair h hx_adm ω t ht]
    exact norm_ssmForwardSol_le_constMX S h hu ω.prop t ht
  have hx : MemLp (x t) 2 S.toEnsembleProblem.μ :=
    MemLp.of_bound (hx_meas t ht).aestronglyMeasurable (constMX S M_A M_B) (.of_forall hbd)
  refine ⟨hx, mem_ssmStateBoundSet_iff.mpr ?_⟩; rw [← SSMProblem.toEnsembleProblem_μ]
  filter_upwards [hx.coeFn_toLp] with ω hω; rw [hω]; exact hbd ω

private lemma ssm_A_lip {n m d d' : ℕ} (S : SSMProblem n m d d')
    {M_out M_A M_B : ℝ} (h : SSMRepairedAssumption S M_out M_A M_B)
    {t : ℝ} (ht : t ∈ Icc 0 S.T) (ω : ↥S.ΩSet) {u₁ u₂ : EuclideanSpace ℝ (Fin m)}
    (hu₁ : u₁ ∈ S.U) (hu₂ : u₂ ∈ S.U) :
    ‖S.A t ω.val u₁ - S.A t ω.val u₂‖ ≤ constGA S * ‖u₁ - u₂‖ := by
  obtain ⟨V_U, hV_open, hUV, hV_cd⟩ := h.exists_open_contDiff_u
  exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f' := fderiv ℝ (fun v ↦ S.A t ω.val v))
    (fun v hv ↦ (((hV_cd t ht ω.val (S.hΩ_sub ω.prop)).1.differentiableOn (by decide) v
      (hUV hv)).differentiableAt (hV_open.mem_nhds (hUV hv))).hasFDerivAt.hasFDerivWithinAt)
    (fun v hv ↦ h.norm_fderiv_A_le ht (S.hΩ_sub ω.prop) hv) h.convex_U hu₂ hu₁

private lemma convex_comb_norm_sq_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a b : ℝ} (hab : a + b = 1) (v₁ v₂ : E) :
    a * ‖v₁‖ ^ 2 + b * ‖v₂‖ ^ 2 - ‖a • v₁ + b • v₂‖ ^ 2 = (a * b) * ‖v₁ - v₂‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm v₂ v₁]
  rw [show a = 1 - b by linarith]; ring

private lemma taylor_convex_comb_bound {m : ℕ} {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [CompleteSpace G] {F : EuclideanSpace ℝ (Fin m) → G}
    {V_U U : Set (EuclideanSpace ℝ (Fin m))} (hV : IsOpen V_U) (hUV : U ⊆ V_U)
    (hU : Convex ℝ U) (hF : ContDiffOn ℝ 2 F V_U) {M : ℝ}
    (hM : ∀ z ∈ U, ‖iteratedFDeriv ℝ 2 F z‖ ≤ M) {u₁ u₂ : EuclideanSpace ℝ (Fin m)}
    (hu₁ : u₁ ∈ U) (hu₂ : u₂ ∈ U) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ‖a • F u₁ + b • F u₂ - F (a • u₁ + b • u₂)‖ ≤ ((1 / 2) * M) * (a * b) * ‖u₁ - u₂‖ ^ 2 := by
  let u_b := a • u₁ + b • u₂; have hu_b : u_b ∈ U := hU hu₁ hu₂ ha hb hab
  have h2le : ∀ z, ‖fderiv ℝ (fderiv ℝ F) z‖ ≤ ‖iteratedFDeriv ℝ 2 F z‖ := fun z ↦
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦
      ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun w ↦ by
        rw [show ((fderiv ℝ (fderiv ℝ F) z) v) w = iteratedFDeriv ℝ 2 F z ![v, w] from
          (iteratedFDeriv_two_apply F z ![v, w]).symm]
        exact (ContinuousMultilinearMap.le_opNorm _ _).trans_eq
          (by simp [Fin.prod_univ_two, mul_assoc])
  have hfd : a • fderiv ℝ F u_b (u₁ - u_b) + b • fderiv ℝ F u_b (u₂ - u_b) = 0 := by
    rw [← map_smul, ← map_smul, ← map_add, show a • (u₁ - u_b) + b • (u₂ - u_b) = 0 by
      dsimp only [u_b]; rw [show a = 1 - b by linarith]; module, map_zero]
  have hid : a • F u₁ + b • F u₂ - F u_b =
      a • Convex.taylorRemainder F u₁ u_b + b • Convex.taylorRemainder F u₂ u_b := by
    simp only [Convex.taylorRemainder_def, smul_sub]
    have h1 : a • F u_b + b • F u_b = F u_b := by rw [← add_smul, hab, one_smul]
    calc a • F u₁ + b • F u₂ - F u_b
        = (a • F u₁ + b • F u₂) - (a • F u_b + b • F u_b) -
            (a • fderiv ℝ F u_b (u₁ - u_b) + b • fderiv ℝ F u_b (u₂ - u_b)) := by
          rw [h1, hfd, sub_zero]
      _ = _ := by abel
  have ht1 := Convex.norm_taylorRemainder_le_of_convex hV hF hU hUV
    (fun z hz ↦ (h2le z).trans (hM z hz)) hu₁ hu_b
  have ht2 := Convex.norm_taylorRemainder_le_of_convex hV hF hU hUV
    (fun z hz ↦ (h2le z).trans (hM z hz)) hu₂ hu_b
  rw [show u₁ - u_b = b • (u₁ - u₂) by dsimp [u_b]; rw [show a = 1 - b by linarith]; module,
    norm_smul, Real.norm_of_nonneg hb, mul_pow] at ht1
  rw [show u₂ - u_b = (-a) • (u₁ - u₂) by dsimp [u_b]; rw [show b = 1 - a by linarith]; module,
    norm_smul, norm_neg, Real.norm_of_nonneg ha, mul_pow] at ht2
  calc ‖a • F u₁ + b • F u₂ - F u_b‖
      ≤ a * ‖Convex.taylorRemainder F u₁ u_b‖ + b * ‖Convex.taylorRemainder F u₂ u_b‖ := by
        rw [hid]; exact (norm_add_le _ _).trans (by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
    _ ≤ a * ((M / 2) * (b ^ 2 * ‖u₁ - u₂‖ ^ 2)) + b * ((M / 2) * (a ^ 2 * ‖u₁ - u₂‖ ^ 2)) :=
        add_le_add (mul_le_mul_of_nonneg_left ht1 ha) (mul_le_mul_of_nonneg_left ht2 hb)
    _ = ((1 / 2) * M) * (a * b) * ‖u₁ - u₂‖ ^ 2 := by
        calc a * ((M / 2) * (b ^ 2 * ‖u₁ - u₂‖ ^ 2)) + b * ((M / 2) * (a ^ 2 * ‖u₁ - u₂‖ ^ 2))
            = ((1 / 2) * M) * (a * b) * (a + b) * ‖u₁ - u₂‖ ^ 2 := by ring
          _ = _ := by rw [hab, mul_one]

private lemma ssmTargetAt_continuous {n m d d' : ℕ} (S : SSMProblem n m d d')
    {M_out M_A M_B : ℝ} (h : SSMRepairedAssumption S M_out M_A M_B) :
    Continuous (fun q : ℝ × ↥S.ΩSet ↦ ssmTargetAt S q.2.val q.1) := by
  have hF : Continuous (fun ω : ↥S.ΩSet ↦ S.FTarget ω.val) :=
    (h.contDiff_F.continuousOn.mono S.hΩ_sub).domRestrict
  simp_rw [ssmTargetAt_def]
  exact continuous_eval.comp
    ((hF.comp continuous_snd).prodMk ((continuous_projIcc (h := S.hT.le)).comp continuous_fst))

private lemma norm_ssmTargetAt_le {n m d d' : ℕ} (S : SSMProblem n m d d')
    {M_out M_A M_B : ℝ} (h : SSMRepairedAssumption S M_out M_A M_B)
    {t : ℝ} (ht : t ∈ Icc 0 S.T) (ω : ↥S.ΩSet) : ‖ssmTargetAt S ω.val t‖ ≤ M_out := by
  rw [ssmTargetAt_of_mem S ω.val ht]
  exact (ContinuousMap.norm_coe_le_norm (S.FTarget ω.val) ⟨t, ht⟩).trans
    (h.bound_out (S.FTarget ω.val) (S.hF_maps (S.hΩ_sub ω.prop)))

private lemma ssm_slice_cont {n m d d' : ℕ} {G : Type*} [TopologicalSpace G]
    (S : SSMProblem n m d d')
    {F : ℝ × C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin m) → G}
    (hF : ContinuousOn F (Icc 0 S.T ×ˢ S.ΩTilde ×ˢ S.U))
    {t : ℝ} (ht : t ∈ Icc 0 S.T) {u : EuclideanSpace ℝ (Fin m)} (hu : u ∈ S.U) :
    Continuous (fun ω : ↥S.ΩSet ↦ F (t, ω.val, u)) :=
  continuousOn_univ.mp (hF.comp (continuousOn_const.prodMk
    (continuous_subtype_val.continuousOn.prodMk continuousOn_const))
    fun ω _ ↦ ⟨ht, S.hΩ_sub ω.prop, hu⟩)

private lemma lpHamiltonian_ssm_integrable {n m d d' : ℕ} (S : SSMProblem n m d d')
    {M_out M_A M_B : ℝ} (h : SSMRepairedAssumption S M_out M_A M_B)
    {p_t : ↥S.ΩSet → EuclideanSpace ℝ (Fin n)}
    (hp_meas : AEStronglyMeasurable p_t S.toEnsembleProblem.μ)
    (hp_bd : ∀ᵐ ω ∂S.toEnsembleProblem.μ, ‖p_t ω‖ ≤ constMP S M_out M_A M_B)
    {t : ℝ} (ht : t ∈ Icc 0 S.T) (x : Lp (EuclideanSpace ℝ (Fin n)) 2 S.toEnsembleProblem.μ)
    {u : EuclideanSpace ℝ (Fin m)} (hu : u ∈ S.U) :
    Integrable (fun ω : ↥S.ΩSet ↦
      ⟪p_t ω, S.toEnsembleProblem.b t (x ω) u ω⟫_ℝ - S.toEnsembleProblem.L t (x ω) u ω)
      S.toEnsembleProblem.μ := by
  have : IsProbabilityMeasure S.toEnsembleProblem.μ := S.toEnsembleProblem.isProb
  have hT_cont : Continuous (fun ω : ↥S.ΩSet ↦ ssmTargetAt S ω.val t) :=
    (ssmTargetAt_continuous S h).comp (continuous_const.prodMk continuous_id)
  have haesm : AEStronglyMeasurable (fun ω : ↥S.ΩSet ↦
      ⟪p_t ω, S.toEnsembleProblem.b t (x ω) u ω⟫_ℝ - S.toEnsembleProblem.L t (x ω) u ω)
      S.toEnsembleProblem.μ := by
    simp_rw [SSMProblem.toEnsembleProblem_b, SSMProblem.toEnsembleProblem_L, ssmDrift_apply,
      ssmRunningCost_apply]
    have hdrift := (continuous_matVec.comp_aestronglyMeasurable
      ((ssm_slice_cont S h.continuous_A ht hu).aestronglyMeasurable.prodMk
        (Lp.aestronglyMeasurable x))).add
      (ssm_slice_cont S h.continuous_B ht hu).aestronglyMeasurable
    have hsub : AEStronglyMeasurable (fun ω : ↥S.ΩSet ↦
        matVec S.C (x ω) - ssmTargetAt S ω.val t) S.toEnsembleProblem.μ :=
      (((matVecLI S.C).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable x)).congr
        (Eventually.of_forall fun ω ↦ by simp)).sub hT_cont.aestronglyMeasurable
    have hL : AEStronglyMeasurable (fun ω : ↥S.ΩSet ↦
        S.α * ‖matVec S.C (x ω) - ssmTargetAt S ω.val t‖ ^ 2 + S.β * ‖u‖ ^ 2)
        S.toEnsembleProblem.μ :=
      (((continuous_const (y := S.α)).mul
        ((continuous_norm (E := EuclideanSpace ℝ (Fin d'))).pow 2)).comp_aestronglyMeasurable
          hsub).add (aestronglyMeasurable_const (b := S.β * ‖u‖ ^ 2))
    exact (continuous_inner.comp_aestronglyMeasurable (hp_meas.prodMk hdrift)).sub hL
  refine Integrable.mono' (g := fun ω : ↥S.ΩSet ↦ constMP S M_out M_A M_B * (M_A * ‖x ω‖ + M_B) +
      (S.α * (2 * ‖S.C‖ ^ 2 * ‖x ω‖ ^ 2 + 2 * M_out ^ 2) + S.β * ‖u‖ ^ 2))
    ((((((Lp.memLp x).norm.integrable one_le_two).const_mul M_A).add
      (integrable_const M_B)).const_mul _).add
      (((((Lp.memLp x).norm.integrable_sq.const_mul (2 * ‖S.C‖ ^ 2)).add
        (integrable_const (2 * M_out ^ 2))).const_mul S.α).add (integrable_const _))) haesm ?_
  filter_upwards [hp_bd] with ω hωp
  have h1 : |⟪p_t ω, matVec (S.A t ω.val u) (x ω) + S.B t ω.val u⟫_ℝ| ≤
      constMP S M_out M_A M_B * (M_A * ‖x ω‖ + M_B) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hωp ((norm_add_le _ _).trans (add_le_add
      ((norm_matVec_le _ _).trans (mul_le_mul_of_nonneg_right
        (h.bound_A t ht ω.val (S.hΩ_sub ω.prop) u hu) (norm_nonneg _)))
      (h.bound_B t ht ω.val (S.hΩ_sub ω.prop) u hu))) (norm_nonneg _) h.constMP_nonneg)
  have h2 : S.α * ‖matVec S.C (x ω) - ssmTargetAt S ω.val t‖ ^ 2 + S.β * ‖u‖ ^ 2 ≤
      S.α * (2 * ‖S.C‖ ^ 2 * ‖x ω‖ ^ 2 + 2 * M_out ^ 2) + S.β * ‖u‖ ^ 2 := by
    have hsub := (norm_sub_le _ _).trans
      (add_le_add (norm_matVec_le S.C (x ω)) (norm_ssmTargetAt_le S h ht ω))
    have hsq : ‖matVec S.C (x ω) - ssmTargetAt S ω.val t‖ ^ 2 ≤
        2 * ‖S.C‖ ^ 2 * ‖x ω‖ ^ 2 + 2 * M_out ^ 2 := by
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) hsub 2, sq_nonneg (‖S.C‖ * ‖x ω‖ - M_out)]
    gcongr; exact S.hα.le
  have hnn : 0 ≤ S.α * ‖matVec S.C (x ω) - ssmTargetAt S ω.val t‖ ^ 2 + S.β * ‖u‖ ^ 2 := by
    have := S.hα.le; have := S.hβ.le; positivity
  simpa only [Real.norm_eq_abs, SSMProblem.toEnsembleProblem_b, SSMProblem.toEnsembleProblem_L,
    ssmDrift_apply, ssmRunningCost_apply] using
    (abs_sub _ _).trans (add_le_add h1 (by rwa [abs_of_nonneg hnn]))

/-- **Concavity of the `(PS)` Hamiltonian** on `ssmStateBoundSet S M_A M_B ×ˢ S.U`. -/
theorem ssmHamiltonian_concaveOn_repaired {n m d d' : ℕ} (S : SSMProblem n m d d')
    {M_out M_A M_B : ℝ} (h : SSMRepairedAssumption S M_out M_A M_B) (hn : 0 < n)
    (hα : 1 / (2 * minEigCtC S.C) < S.α)
    (hβ : (1 / 2) * constMP S M_out M_A M_B * (constHA S * constMX S M_A M_B + constHB S) +
      (1 / 2) * (constMP S M_out M_A M_B * constGA S) ^ 2 < S.β)
    {t : ℝ} (ht : t ∈ Icc 0 S.T) {p_t : ↥S.ΩSet → EuclideanSpace ℝ (Fin n)}
    (hp_meas : AEStronglyMeasurable p_t S.μ)
    (hp_bd : ∀ᵐ ω ∂S.μ, ‖p_t ω‖ ≤ constMP S M_out M_A M_B) :
    ConcaveOn ℝ (ssmStateBoundSet S M_A M_B ×ˢ S.U) (lpHamiltonian S.toEnsembleProblem p_t t) := by
  rw [← SSMProblem.toEnsembleProblem_μ] at hp_meas hp_bd
  have : IsProbabilityMeasure S.toEnsembleProblem.μ := S.toEnsembleProblem.isProb
  refine ⟨(convex_ssmStateBoundSet S M_A M_B).prod h.convex_U, ?_⟩
  rintro ⟨x₁, u₁⟩ ⟨hx₁, hu₁⟩ ⟨x₂, u₂⟩ ⟨hx₂, hu₂⟩ a b ha hb hab
  let x_b := a • x₁ + b • x₂; let u_b := a • u₁ + b • u₂
  have hx_b : x_b ∈ ssmStateBoundSet S M_A M_B :=
    convex_ssmStateBoundSet S M_A M_B hx₁ hx₂ ha hb hab
  have hu_b : u_b ∈ S.U := h.convex_U hu₁ hu₂ ha hb hab
  have h_int₁ := lpHamiltonian_ssm_integrable S h hp_meas hp_bd ht x₁ hu₁
  have h_int₂ := lpHamiltonian_ssm_integrable S h hp_meas hp_bd ht x₂ hu₂
  have h_intb := lpHamiltonian_ssm_integrable S h hp_meas hp_bd ht x_b hu_b
  have hsum : Integrable (fun ω ↦
      a * (⟪p_t ω, S.toEnsembleProblem.b t (x₁ ω) u₁ ω⟫_ℝ - S.toEnsembleProblem.L t (x₁ ω) u₁ ω) +
      b * (⟪p_t ω, S.toEnsembleProblem.b t (x₂ ω) u₂ ω⟫_ℝ - S.toEnsembleProblem.L t (x₂ ω) u₂ ω))
      S.toEnsembleProblem.μ := (h_int₁.const_mul a).add (h_int₂.const_mul b)
  simp only [smul_eq_mul, Prod.smul_mk, Prod.mk_add_mk]
  rw [← sub_nonpos, lpHamiltonian_apply, lpHamiltonian_apply, lpHamiltonian_apply,
    ← integral_const_mul, ← integral_const_mul,
    ← integral_add (h_int₁.const_mul a) (h_int₂.const_mul b), ← integral_sub hsum h_intb]
  have hlam_pos : 0 < minEigCtC S.C := minEigCtC_pos_of_injective hn h.injective_C
  have hα_le : (1 / 2 : ℝ) ≤ S.α * minEigCtC S.C := by
    have := (div_lt_iff₀ (mul_pos two_pos hlam_pos)).mp hα; linarith
  obtain ⟨V_U, hV_open, hUV, hV_cd⟩ := h.exists_open_contDiff_u
  have hx_b_bd : ∀ᵐ ω ∂S.toEnsembleProblem.μ, ‖x_b ω‖ ≤ constMX S M_A M_B := by
    simpa only [← SSMProblem.toEnsembleProblem_μ] using mem_ssmStateBoundSet_iff.mp hx_b
  have hdiff_le : ∀ᵐ ω ∂S.toEnsembleProblem.μ,
      a * (⟪p_t ω, S.toEnsembleProblem.b t (x₁ ω) u₁ ω⟫_ℝ - S.toEnsembleProblem.L t (x₁ ω) u₁ ω) +
        b * (⟪p_t ω, S.toEnsembleProblem.b t (x₂ ω) u₂ ω⟫_ℝ - S.toEnsembleProblem.L t (x₂ ω) u₂ ω) -
        (⟪p_t ω, S.toEnsembleProblem.b t (x_b ω) u_b ω⟫_ℝ - S.toEnsembleProblem.L t (x_b ω) u_b ω) ≤
      0 := by
    filter_upwards [hp_bd, hx_b_bd, Lp.coeFn_add (a • x₁) (b • x₂), Lp.coeFn_smul a x₁,
      Lp.coeFn_smul b x₂] with ω hωp hωxb hadd hsm1 hsm2
    have hxb_ω : x_b ω = a • x₁ ω + b • x₂ ω := by
      rw [show x_b = a • x₁ + b • x₂ from rfl, hadd, Pi.add_apply, hsm1, hsm2, Pi.smul_apply,
        Pi.smul_apply]
    let A₁ := S.A t ω.val u₁; let A₂ := S.A t ω.val u₂; let A_b := S.A t ω.val u_b
    let B₁ := S.B t ω.val u₁; let B₂ := S.B t ω.val u₂; let B_b := S.B t ω.val u_b
    let T_ω := ssmTargetAt S ω.val t
    have hA_split : a • matVec A₁ (x₁ ω) + b • matVec A₂ (x₂ ω) - matVec A_b (x_b ω) =
        matVec (a • A₁ + b • A₂ - A_b) (x_b ω) + (a * b) • matVec (A₁ - A₂) (x₁ ω - x₂ ω) := by
      simp only [hxb_ω, matVec_sub_left, matVec_add_left, matVec_smul_left, matVec_add_right,
        matVec_smul_right, matVec_sub_right, show a = 1 - b by linarith]; module
    have hA2_bd := taylor_convex_comb_bound hV_open hUV h.convex_U
      (hV_cd t ht ω.val (S.hΩ_sub ω.prop)).1
      (fun z hz ↦ h.norm_iteratedFDeriv_two_A_le ht (S.hΩ_sub ω.prop) hz) hu₁ hu₂ ha hb hab
    have hB2_bd := taylor_convex_comb_bound hV_open hUV h.convex_U
      (hV_cd t ht ω.val (S.hΩ_sub ω.prop)).2
      (fun z hz ↦ h.norm_iteratedFDeriv_two_B_le ht (S.hΩ_sub ω.prop) hz) hu₁ hu₂ ha hb hab
    have hpA2 : ⟪p_t ω, matVec (a • A₁ + b • A₂ - A_b) (x_b ω)⟫_ℝ ≤
        ((1 / 2) * constMP S M_out M_A M_B * (constHA S * constMX S M_A M_B)) *
          (a * b) * ‖u₁ - u₂‖ ^ 2 :=
      (abs_le.mp (abs_real_inner_le_norm _ _)).2.trans ((mul_le_mul hωp
        ((norm_matVec_le _ _).trans (mul_le_mul hA2_bd hωxb (norm_nonneg _)
          (by have := h.constHA_nonneg; positivity))) (norm_nonneg _) h.constMP_nonneg).trans_eq
        (by ring))
    have hpB2 : ⟪p_t ω, a • B₁ + b • B₂ - B_b⟫_ℝ ≤
        ((1 / 2) * constMP S M_out M_A M_B * constHB S) * (a * b) * ‖u₁ - u₂‖ ^ 2 :=
      (abs_le.mp (abs_real_inner_le_norm _ _)).2.trans
        ((mul_le_mul hωp hB2_bd (norm_nonneg _) h.constMP_nonneg).trans_eq (by ring))
    have hpA1 : (a * b) * ⟪p_t ω, matVec (A₁ - A₂) (x₁ ω - x₂ ω)⟫_ℝ ≤
        (a * b) * ((1 / 2) * (constMP S M_out M_A M_B * constGA S) ^ 2 * ‖u₁ - u₂‖ ^ 2 +
          (1 / 2) * ‖x₁ ω - x₂ ω‖ ^ 2) := by
      refine mul_le_mul_of_nonneg_left ((abs_le.mp (abs_real_inner_le_norm _ _)).2.trans ?_)
        (mul_nonneg ha hb)
      have hprod : ‖p_t ω‖ * ‖matVec (A₁ - A₂) (x₁ ω - x₂ ω)‖ ≤
          (constMP S M_out M_A M_B * constGA S * ‖u₁ - u₂‖) * ‖x₁ ω - x₂ ω‖ :=
        (mul_le_mul hωp ((norm_matVec_le _ _).trans
          (mul_le_mul_of_nonneg_right (ssm_A_lip S h ht ω hu₁ hu₂) (norm_nonneg _)))
          (norm_nonneg _) h.constMP_nonneg).trans_eq (by ring)
      linarith [two_mul_le_add_sq (constMP S M_out M_A M_B * constGA S * ‖u₁ - u₂‖) ‖x₁ ω - x₂ ω‖]
    have hC_sq : a * ‖matVec S.C (x₁ ω) - T_ω‖ ^ 2 + b * ‖matVec S.C (x₂ ω) - T_ω‖ ^ 2 -
        ‖matVec S.C (x_b ω) - T_ω‖ ^ 2 = (a * b) * ‖matVec S.C (x₁ ω - x₂ ω)‖ ^ 2 := by
      have hcomb : a • (matVec S.C (x₁ ω) - T_ω) + b • (matVec S.C (x₂ ω) - T_ω) =
          matVec S.C (x_b ω) - T_ω := by
        rw [hxb_ω, matVec_add_right, matVec_smul_right, matVec_smul_right, smul_sub, smul_sub]
        calc a • matVec S.C (x₁ ω) - a • T_ω + (b • matVec S.C (x₂ ω) - b • T_ω)
            = a • matVec S.C (x₁ ω) + b • matVec S.C (x₂ ω) - (a + b) • T_ω := by
              rw [add_smul]; abel
          _ = a • matVec S.C (x₁ ω) + b • matVec S.C (x₂ ω) - T_ω := by rw [hab, one_smul]
      have hdiff : (matVec S.C (x₁ ω) - T_ω) - (matVec S.C (x₂ ω) - T_ω) =
          matVec S.C (x₁ ω - x₂ ω) := by rw [matVec_sub_right]; abel
      simpa only [hcomb, hdiff] using convex_comb_norm_sq_sub hab
        (matVec S.C (x₁ ω) - T_ω) (matVec S.C (x₂ ω) - T_ω)
    have hdrift_id : a * ⟪p_t ω, matVec A₁ (x₁ ω) + B₁⟫_ℝ + b * ⟪p_t ω, matVec A₂ (x₂ ω) + B₂⟫_ℝ -
        ⟪p_t ω, matVec A_b (x_b ω) + B_b⟫_ℝ = ⟪p_t ω, matVec (a • A₁ + b • A₂ - A_b) (x_b ω)⟫_ℝ +
        (a * b) * ⟪p_t ω, matVec (A₁ - A₂) (x₁ ω - x₂ ω)⟫_ℝ + ⟪p_t ω, a • B₁ + b • B₂ - B_b⟫_ℝ := by
      simp only [← real_inner_smul_right, ← inner_add_right, ← inner_sub_right]
      rw [show a • (matVec A₁ (x₁ ω) + B₁) + b • (matVec A₂ (x₂ ω) + B₂) -
          (matVec A_b (x_b ω) + B_b) = (a • matVec A₁ (x₁ ω) + b • matVec A₂ (x₂ ω) -
          matVec A_b (x_b ω)) + (a • B₁ + b • B₂ - B_b) by simp only [smul_add]; abel, hA_split]
    have hL_id : a * (S.α * ‖matVec S.C (x₁ ω) - T_ω‖ ^ 2 + S.β * ‖u₁‖ ^ 2) +
        b * (S.α * ‖matVec S.C (x₂ ω) - T_ω‖ ^ 2 + S.β * ‖u₂‖ ^ 2) -
        (S.α * ‖matVec S.C (x_b ω) - T_ω‖ ^ 2 + S.β * ‖u_b‖ ^ 2) =
        S.α * ((a * b) * ‖matVec S.C (x₁ ω - x₂ ω)‖ ^ 2) + S.β * ((a * b) * ‖u₁ - u₂‖ ^ 2) := by
      rw [← hC_sq, ← convex_comb_norm_sq_sub hab u₁ u₂]; ring
    have hC_lo : (a * b) * ((1 / 2 : ℝ) * ‖x₁ ω - x₂ ω‖ ^ 2) ≤
        S.α * ((a * b) * ‖matVec S.C (x₁ ω - x₂ ω)‖ ^ 2) := by
      have habn : 0 ≤ (a * b) * ‖x₁ ω - x₂ ω‖ ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
      calc (a * b) * ((1 / 2 : ℝ) * ‖x₁ ω - x₂ ω‖ ^ 2)
          = (1 / 2 : ℝ) * ((a * b) * ‖x₁ ω - x₂ ω‖ ^ 2) := by ring
        _ ≤ (S.α * minEigCtC S.C) * ((a * b) * ‖x₁ ω - x₂ ω‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hα_le habn
        _ = (S.α * (a * b)) * (minEigCtC S.C * ‖x₁ ω - x₂ ω‖ ^ 2) := by ring
        _ ≤ (S.α * (a * b)) * ‖matVec S.C (x₁ ω - x₂ ω)‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (minEigCtC_mul_norm_sq_le S.C (x₁ ω - x₂ ω))
              (mul_nonneg S.hα.le (mul_nonneg ha hb))
        _ = S.α * ((a * b) * ‖matVec S.C (x₁ ω - x₂ ω)‖ ^ 2) := by ring
    have hu_le : ((1 / 2) * constMP S M_out M_A M_B * (constHA S * constMX S M_A M_B + constHB S) +
        (1 / 2) * (constMP S M_out M_A M_B * constGA S) ^ 2) * ((a * b) * ‖u₁ - u₂‖ ^ 2) ≤
        S.β * ((a * b) * ‖u₁ - u₂‖ ^ 2) :=
      mul_le_mul_of_nonneg_right hβ.le (mul_nonneg (mul_nonneg ha hb) (sq_nonneg _))
    simp only [SSMProblem.toEnsembleProblem_b, SSMProblem.toEnsembleProblem_L, ssmDrift_apply,
      ssmRunningCost_apply]
    linarith
  simpa using integral_mono_ae (hsum.sub h_intb) (integrable_zero _ _ _) hdiff_le

/-- **Concavity of the `(PS)` Hamiltonian** on `ssmStateBoundSet S M_A M_B ×ˢ S.U` under
`SSMMainAssumption`. -/
theorem ssmHamiltonian_concaveOn {n m d d' : ℕ} (S : SSMProblem n m d d')
    {M_out M_A M_B : ℝ} (h : SSMMainAssumption S M_out M_A M_B) (hn : 0 < n)
    (hα : 1 / (2 * minEigCtC S.C) < S.α)
    (hβ : (1 / 2) * constMP S M_out M_A M_B * (constHA S * constMX S M_A M_B + constHB S) +
      (1 / 2) * (constMP S M_out M_A M_B * constGA S) ^ 2 < S.β)
    {t : ℝ} (ht : t ∈ Icc 0 S.T) {p_t : ↥S.ΩSet → EuclideanSpace ℝ (Fin n)}
    (hp_meas : AEStronglyMeasurable p_t S.μ)
    (hp_bd : ∀ᵐ ω ∂S.μ, ‖p_t ω‖ ≤ constMP S M_out M_A M_B) :
    ConcaveOn ℝ (ssmStateBoundSet S M_A M_B ×ˢ S.U) (lpHamiltonian S.toEnsembleProblem p_t t) :=
  ssmHamiltonian_concaveOn_repaired S h.toRepaired hn hα hβ ht hp_meas hp_bd

private lemma hasFDerivAt_ssm_b {n m d d' : ℕ} (S : SSMProblem n m d d') (t : ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (ω : ↥S.ΩSet) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y ↦ S.toEnsembleProblem.b t y u ω) (matVecLI (S.A t ω.val u)) x := by
  simpa only [SSMProblem.toEnsembleProblem_b, ssmDrift_apply, ← matVecLI_apply] using
    (matVecLI (S.A t ω.val u)).hasFDerivAt.add_const (S.B t ω.val u)

private lemma hasFDerivAt_ssm_L {n m d d' : ℕ} (S : SSMProblem n m d d') (t : ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (ω : ↥S.ΩSet) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y ↦ S.toEnsembleProblem.L t y u ω)
      (S.α • (2 • (innerSL ℝ (matVec S.C x - ssmTargetAt S ω.val t)).comp (matVecLI S.C))) x := by
  simpa only [SSMProblem.toEnsembleProblem_L, ssmRunningCost_apply, ← matVecLI_apply] using
    ((((matVecLI S.C).hasFDerivAt.sub_const _).norm_sq).const_mul S.α).add_const _

private lemma gradient_ssm_L {n m d d' : ℕ} (S : SSMProblem n m d d') (t : ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (ω : ↥S.ΩSet) (x : EuclideanSpace ℝ (Fin n)) :
    gradient (fun y ↦ S.toEnsembleProblem.L t y u ω) x =
      (2 * S.α) • matVec S.Cᵀ (matVec S.C x - ssmTargetAt S ω.val t) := by
  have heq : S.α • (2 • (innerSL ℝ (matVec S.C x - ssmTargetAt S ω.val t)).comp (matVecLI S.C)) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        ((2 * S.α) • matVec S.Cᵀ (matVec S.C x - ssmTargetAt S ω.val t)) := by
    ext v; simp only [smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, innerSL_apply_apply,
      InnerProductSpace.toDual_apply_apply, matVecLI_apply, inner_matVec_right,
      real_inner_smul_left]; ring
  rw [(hasFDerivAt_ssm_L S t u ω x).hasGradientAt.gradient, heq,
    LinearIsometryEquiv.symm_apply_apply]

private noncomputable def ssmHxGrad {n m d d' : ℕ} (S : SSMProblem n m d d')
    (p_t : ↥S.ΩSet → EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (x : Lp (EuclideanSpace ℝ (Fin n)) 2 S.toEnsembleProblem.μ)
    (u : EuclideanSpace ℝ (Fin m)) : ↥S.ΩSet → EuclideanSpace ℝ (Fin n) := fun ω ↦
  matVec (S.A t ω.val u)ᵀ (p_t ω) -
    (2 * S.α) • matVec S.Cᵀ (matVec S.C (x ω) - ssmTargetAt S ω.val t)

private lemma ssmHxGrad_memLp {n m d d' : ℕ} (S : SSMProblem n m d d')
    {M_out M_A M_B : ℝ} (h : SSMRepairedAssumption S M_out M_A M_B)
    {p_t : ↥S.ΩSet → EuclideanSpace ℝ (Fin n)}
    (hp_meas : AEStronglyMeasurable p_t S.toEnsembleProblem.μ)
    (hp_bd : ∀ᵐ ω ∂S.toEnsembleProblem.μ, ‖p_t ω‖ ≤ constMP S M_out M_A M_B)
    {t : ℝ} (ht : t ∈ Icc 0 S.T) (x : Lp (EuclideanSpace ℝ (Fin n)) 2 S.toEnsembleProblem.μ)
    {u : EuclideanSpace ℝ (Fin m)} (hu : u ∈ S.U) :
    MemLp (ssmHxGrad S p_t t x u) 2 S.toEnsembleProblem.μ := by
  have : IsProbabilityMeasure S.toEnsembleProblem.μ := S.toEnsembleProblem.isProb
  have hT_cont : Continuous (fun ω : ↥S.ΩSet ↦ ssmTargetAt S ω.val t) :=
    (ssmTargetAt_continuous S h).comp (continuous_const.prodMk continuous_id)
  have h1 : MemLp (fun ω : ↥S.ΩSet ↦ matVec (S.A t ω.val u)ᵀ (p_t ω)) 2
      S.toEnsembleProblem.μ :=
    MemLp.of_bound ((continuous_matVec.comp_aestronglyMeasurable
        ((transposeCLM.continuous.comp
          (ssm_slice_cont S h.continuous_A ht hu)).aestronglyMeasurable.prodMk hp_meas)).congr
        (Eventually.of_forall fun ω ↦ by simp))
      (M_A * constMP S M_out M_A M_B) (by
        filter_upwards [hp_bd] with ω hωp; refine (norm_matVec_le _ _).trans ?_
        rw [norm_transpose_eq]
        exact mul_le_mul (h.bound_A t ht ω.val (S.hΩ_sub ω.prop) u hu) hωp (norm_nonneg _)
          h.hM_A_pos.le)
  have hCx : MemLp (fun ω : ↥S.ΩSet ↦ (2 * S.α) • matVec S.Cᵀ (matVec S.C (x ω))) 2
      S.toEnsembleProblem.μ :=
    (((2 * S.α) • (matVecLI S.Cᵀ).comp (matVecLI S.C)).comp_memLp x).ae_eq
      (Eventually.of_forall fun ω ↦ by simp [matVecLI_apply])
  have := S.hα
  have hT : MemLp (fun ω : ↥S.ΩSet ↦ (2 * S.α) • matVec S.Cᵀ (ssmTargetAt S ω.val t)) 2
      S.toEnsembleProblem.μ :=
    MemLp.of_bound
      ((((matVecLI S.Cᵀ).continuous.comp hT_cont).const_smul (2 * S.α)).aestronglyMeasurable.congr
        (Eventually.of_forall fun ω ↦ by simp))
      (2 * S.α * ‖S.C‖ * M_out) (Eventually.of_forall fun ω ↦ by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        have h1' : ‖matVec S.Cᵀ (ssmTargetAt S ω.val t)‖ ≤ ‖S.C‖ * M_out :=
          (norm_matVec_le _ _).trans (by
            rw [norm_transpose_eq]
            exact mul_le_mul_of_nonneg_left (norm_ssmTargetAt_le S h ht ω) (norm_nonneg _))
        exact (mul_le_mul_of_nonneg_left h1' (by positivity)).trans_eq (by ring))
  exact h1.sub ((hCx.sub hT).ae_eq (Eventually.of_forall fun ω ↦ by
    simp [matVec_sub_right, smul_sub]))

private noncomputable def ssmHx {n m d d' : ℕ} (S : SSMProblem n m d d')
    {M_out M_A M_B : ℝ} (h : SSMRepairedAssumption S M_out M_A M_B)
    (p : ℝ → ↥S.ΩSet → EuclideanSpace ℝ (Fin n))
    (hp_meas : ∀ t ∈ Icc 0 S.T, AEStronglyMeasurable (p t) S.toEnsembleProblem.μ)
    (hp_bd : ∀ t ∈ Icc 0 S.T, ∀ᵐ ω ∂S.toEnsembleProblem.μ, ‖p t ω‖ ≤ constMP S M_out M_A M_B)
    (t : ℝ) (q : Lp (EuclideanSpace ℝ (Fin n)) 2 S.toEnsembleProblem.μ × EuclideanSpace ℝ (Fin m)) :
    Lp (EuclideanSpace ℝ (Fin n)) 2 S.toEnsembleProblem.μ →L[ℝ] ℝ :=
  let _ := Classical.propDecidable
  if ht : t ∈ Icc 0 S.T then if hu : q.2 ∈ S.U then
    innerSL ℝ ((ssmHxGrad_memLp S h (hp_meas t ht) (hp_bd t ht) ht q.1 hu).toLp _) else 0 else 0

private lemma ssmHx_hasFDerivAt {n m d d' : ℕ} (S : SSMProblem n m d d')
    {M_out M_A M_B : ℝ} (h : SSMRepairedAssumption S M_out M_A M_B)
    (p : ℝ → ↥S.ΩSet → EuclideanSpace ℝ (Fin n))
    (hp_meas : ∀ t ∈ Icc 0 S.T, AEStronglyMeasurable (p t) S.toEnsembleProblem.μ)
    (hp_bd : ∀ t ∈ Icc 0 S.T, ∀ᵐ ω ∂S.toEnsembleProblem.μ, ‖p t ω‖ ≤ constMP S M_out M_A M_B)
    {t : ℝ} (ht : t ∈ Icc 0 S.T) (x : Lp (EuclideanSpace ℝ (Fin n)) 2 S.toEnsembleProblem.μ)
    {u : EuclideanSpace ℝ (Fin m)} (hu : u ∈ S.U) :
    HasFDerivAt (fun y ↦ lpHamiltonian S.toEnsembleProblem (p t) t (y, u))
      (ssmHx S h p hp_meas hp_bd t (x, u)) x := by
  classical
  have hg_mem := ssmHxGrad_memLp S h (hp_meas t ht) (hp_bd t ht) ht x hu
  let g := hg_mem.toLp (ssmHxGrad S (p t) t x u)
  rw [ssmHx]; simp only [ht, hu, ↓reduceDIte, hasFDerivAt_iff_isLittleO_nhds_zero]
  have hrem : ∀ ξ : Lp (EuclideanSpace ℝ (Fin n)) 2 S.toEnsembleProblem.μ,
      lpHamiltonian S.toEnsembleProblem (p t) t (x + ξ, u) -
        lpHamiltonian S.toEnsembleProblem (p t) t (x, u) - innerSL ℝ g ξ =
      -S.α * ∫ ω, ‖matVec S.C (ξ ω)‖ ^ 2 ∂S.toEnsembleProblem.μ := fun ξ ↦ by
    have h1 := lpHamiltonian_ssm_integrable S h (hp_meas t ht) (hp_bd t ht) ht (x + ξ) hu
    have h2 := lpHamiltonian_ssm_integrable S h (hp_meas t ht) (hp_bd t ht) ht x hu
    have h12 : Integrable (fun ω ↦ (⟪p t ω, S.toEnsembleProblem.b t ((x + ξ) ω) u ω⟫_ℝ -
        S.toEnsembleProblem.L t ((x + ξ) ω) u ω) -
        (⟪p t ω, S.toEnsembleProblem.b t (x ω) u ω⟫_ℝ -
        S.toEnsembleProblem.L t (x ω) u ω)) S.toEnsembleProblem.μ := h1.sub h2
    rw [lpHamiltonian_apply, lpHamiltonian_apply, innerSL_apply_apply, L2.inner_def,
      ← integral_sub h1 h2, ← integral_sub h12 (L2.integrable_inner g ξ),
      ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add x ξ, hg_mem.coeFn_toLp] with ω hadd hgω
    have hgω' : g ω = ssmHxGrad S (p t) t x u ω := hgω
    simp only [SSMProblem.toEnsembleProblem_b, SSMProblem.toEnsembleProblem_L, ssmDrift_apply,
      ssmRunningCost_apply, hadd, Pi.add_apply, hgω', ssmHxGrad, matVec_add_right, inner_add_right,
      inner_sub_left, inner_matVec_left, real_inner_smul_left, Matrix.transpose_transpose]
    rw [show matVec S.C (x ω) + matVec S.C (ξ ω) - ssmTargetAt S ω.val t =
      (matVec S.C (x ω) - ssmTargetAt S ω.val t) + matVec S.C (ξ ω) by abel,
      norm_add_sq_real, inner_sub_left, inner_matVec_left]
    ring
  have hbigO : (fun ξ : Lp (EuclideanSpace ℝ (Fin n)) 2 S.toEnsembleProblem.μ ↦
      lpHamiltonian S.toEnsembleProblem (p t) t (x + ξ, u) -
        lpHamiltonian S.toEnsembleProblem (p t) t (x, u) - innerSL ℝ g ξ) =O[𝓝 0]
      (fun ξ ↦ ‖ξ‖ ^ 2) := by
    refine Asymptotics.isBigO_iff.mpr ⟨S.α * ‖S.C‖ ^ 2, Eventually.of_forall fun ξ ↦ ?_⟩
    rw [hrem ξ, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos S.hα,
      Real.norm_of_nonneg (sq_nonneg _), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ S.hα.le
    have hCξ_int : Integrable (fun ω : ↥S.ΩSet ↦ ‖‖matVec S.C (ξ ω)‖ ^ 2‖)
        S.toEnsembleProblem.μ :=
      ((matVecLI S.C).comp_memLp ξ).norm.integrable_sq.congr
        (Eventually.of_forall fun ω ↦ by simp [Real.norm_of_nonneg (sq_nonneg _)])
    rw [← Real.norm_eq_abs]
    calc ‖∫ ω, ‖matVec S.C (ξ ω)‖ ^ 2 ∂S.toEnsembleProblem.μ‖
        ≤ ∫ ω, ‖‖matVec S.C (ξ ω)‖ ^ 2‖ ∂S.toEnsembleProblem.μ := norm_integral_le_integral_norm _
      _ ≤ ∫ ω, ‖S.C‖ ^ 2 * ‖ξ ω‖ ^ 2 ∂S.toEnsembleProblem.μ := integral_mono hCξ_int
          ((Lp.memLp ξ).norm.integrable_sq.const_mul _) fun ω ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow]
            exact pow_le_pow_left₀ (norm_nonneg _) (norm_matVec_le S.C (ξ ω)) 2
      _ = ‖S.C‖ ^ 2 * ‖ξ‖ ^ 2 := by
          rw [integral_const_mul, ← real_inner_self_eq_norm_sq ξ, L2.inner_def]
          simp_rw [real_inner_self_eq_norm_sq]
  exact hbigO.trans_isLittleO
    (Asymptotics.isLittleO_norm_right.mp
      ((Asymptotics.isLittleO_pow_id one_lt_two).comp_tendsto tendsto_norm_zero))

private lemma ssmHx_continuousOn {n m d d' : ℕ} (S : SSMProblem n m d d')
    {M_out M_A M_B : ℝ} (h : SSMRepairedAssumption S M_out M_A M_B)
    (p : ℝ → ↥S.ΩSet → EuclideanSpace ℝ (Fin n))
    (hp_meas : ∀ t ∈ Icc 0 S.T, AEStronglyMeasurable (p t) S.toEnsembleProblem.μ)
    (hp_bd : ∀ t ∈ Icc 0 S.T, ∀ᵐ ω ∂S.toEnsembleProblem.μ, ‖p t ω‖ ≤ constMP S M_out M_A M_B)
    {t : ℝ} (ht : t ∈ Icc 0 S.T) :
    ContinuousOn (ssmHx S h p hp_meas hp_bd t) (ssmStateBoundSet S M_A M_B ×ˢ S.U) := by
  classical
  have : IsProbabilityMeasure S.toEnsembleProblem.μ := S.toEnsembleProblem.isProb
  let C₁ := constGA S * constMP S M_out M_A M_B; let C₂ := 2 * S.α * ‖S.C‖ ^ 2
  let K := Real.sqrt (2 * C₁ ^ 2 + 2 * C₂ ^ 2)
  rw [Metric.continuousOn_iff]; rintro ⟨x₀, u₀⟩ ⟨_, hu₀⟩ ε hε
  refine ⟨ε / (K + 1), div_pos hε (by positivity), fun ⟨x, u⟩ ⟨_, hu⟩ hdist ↦ ?_⟩
  simp only [ssmHx, ht, hu, hu₀, ↓reduceDIte]
  let g := (ssmHxGrad_memLp S h (hp_meas t ht) (hp_bd t ht) ht x hu).toLp (ssmHxGrad S (p t) t x u)
  let g₀ :=
    (ssmHxGrad_memLp S h (hp_meas t ht) (hp_bd t ht) ht x₀ hu₀).toLp (ssmHxGrad S (p t) t x₀ u₀)
  have hinner_le : dist (innerSL ℝ g) (innerSL ℝ g₀) ≤ ‖g - g₀‖ := by
    rw [dist_eq_norm, ← map_sub]
    exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun ξ ↦ by
      rw [innerSL_apply_apply]; exact abs_real_inner_le_norm _ _
  have hpt : ∀ᵐ ω ∂S.toEnsembleProblem.μ, ‖(g - g₀) ω‖ ^ 2 ≤
      2 * C₁ ^ 2 * ‖u - u₀‖ ^ 2 + 2 * C₂ ^ 2 * ‖(x - x₀) ω‖ ^ 2 := by
    filter_upwards [hp_bd t ht, Lp.coeFn_sub g g₀, Lp.coeFn_sub x x₀,
      (ssmHxGrad_memLp S h (hp_meas t ht) (hp_bd t ht) ht x hu).coeFn_toLp,
      (ssmHxGrad_memLp S h (hp_meas t ht) (hp_bd t ht) ht x₀ hu₀).coeFn_toLp]
      with ω hωp hgg hxx hgω hg0ω
    have hgω' : g ω = ssmHxGrad S (p t) t x u ω := hgω
    have hg0ω' : g₀ ω = ssmHxGrad S (p t) t x₀ u₀ ω := hg0ω
    have hdiff : (g - g₀) ω = matVec (S.A t ω.val u - S.A t ω.val u₀)ᵀ (p t ω) -
        (2 * S.α) • matVec S.Cᵀ (matVec S.C ((x - x₀) ω)) := by
      rw [hgg, Pi.sub_apply, hgω', hg0ω', hxx, Pi.sub_apply, ssmHxGrad, ssmHxGrad]
      simp only [matVec_sub_left, Matrix.transpose_sub, matVec_sub_right, smul_sub]; module
    have h1 : ‖matVec (S.A t ω.val u - S.A t ω.val u₀)ᵀ (p t ω)‖ ≤ C₁ * ‖u - u₀‖ := by
      refine (norm_matVec_le _ _).trans ?_; rw [norm_transpose_eq]
      exact (mul_le_mul (ssm_A_lip S h ht ω hu hu₀) hωp (norm_nonneg _)
        (mul_nonneg h.constGA_nonneg (norm_nonneg _))).trans_eq (by ring)
    have h2 : ‖(2 * S.α) • matVec S.Cᵀ (matVec S.C ((x - x₀) ω))‖ ≤ C₂ * ‖(x - x₀) ω‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith [S.hα])]
      calc (2 * S.α) * ‖matVec S.Cᵀ (matVec S.C ((x - x₀) ω))‖
          ≤ (2 * S.α) * (‖S.C‖ * (‖S.C‖ * ‖(x - x₀) ω‖)) := by
            gcongr; · linarith [S.hα]
            · exact (norm_matVec_le _ _).trans (by
                rw [norm_transpose_eq]
                exact mul_le_mul_of_nonneg_left (norm_matVec_le _ _) (norm_nonneg _))
        _ = C₂ * ‖(x - x₀) ω‖ := by dsimp only [C₂]; ring
    have hnorm_le : ‖(g - g₀) ω‖ ≤ C₁ * ‖u - u₀‖ + C₂ * ‖(x - x₀) ω‖ :=
      hdiff ▸ (norm_sub_le _ _).trans (add_le_add h1 h2)
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2,
      sq_nonneg (C₁ * ‖u - u₀‖ - C₂ * ‖(x - x₀) ω‖)]
  have hsq_le : ‖g - g₀‖ ^ 2 ≤ (2 * C₁ ^ 2 + 2 * C₂ ^ 2) * dist (x, u) (x₀, u₀) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq (g - g₀), L2.inner_def]; simp_rw [real_inner_self_eq_norm_sq]
    calc ∫ ω, ‖(g - g₀) ω‖ ^ 2 ∂S.toEnsembleProblem.μ
        ≤ ∫ ω, (2 * C₁ ^ 2 * ‖u - u₀‖ ^ 2 + 2 * C₂ ^ 2 * ‖(x - x₀) ω‖ ^ 2)
            ∂S.toEnsembleProblem.μ :=
          integral_mono_ae (Lp.memLp (g - g₀)).norm.integrable_sq
            ((integrable_const _).add ((Lp.memLp (x - x₀)).norm.integrable_sq.const_mul _)) hpt
      _ = 2 * C₁ ^ 2 * ‖u - u₀‖ ^ 2 + 2 * C₂ ^ 2 * ‖x - x₀‖ ^ 2 := by
          rw [integral_add (integrable_const _)
              ((Lp.memLp (x - x₀)).norm.integrable_sq.const_mul _),
            integral_const, probReal_univ, one_smul, integral_const_mul,
            ← real_inner_self_eq_norm_sq (x - x₀), L2.inner_def]
          simp_rw [real_inner_self_eq_norm_sq]
      _ ≤ (2 * C₁ ^ 2 + 2 * C₂ ^ 2) * dist (x, u) (x₀, u₀) ^ 2 := by
          have hx_le : ‖x - x₀‖ ≤ dist (x, u) (x₀, u₀) := by
            rw [Prod.dist_eq, dist_eq_norm]; exact le_max_left _ _
          have hu_le : ‖u - u₀‖ ≤ dist (x, u) (x₀, u₀) := by
            rw [Prod.dist_eq, dist_eq_norm]; exact le_max_right _ _
          nlinarith [pow_le_pow_left₀ (norm_nonneg _) hx_le 2,
            pow_le_pow_left₀ (norm_nonneg _) hu_le 2]
  have hle_K : ‖g - g₀‖ ≤ K * dist (x, u) (x₀, u₀) :=
    (Real.le_sqrt_of_sq_le hsq_le).trans_eq
      (by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq dist_nonneg])
  exact (hinner_le.trans hle_K).trans_lt <|
    (mul_le_mul_of_nonneg_left hdist.le (Real.sqrt_nonneg _)).trans_lt <|
      (mul_div_assoc' _ _ _).trans_lt <| (div_lt_iff₀ (by positivity)).mpr <|
        (mul_lt_mul_of_pos_right (lt_add_one K) hε).trans_eq (mul_comm _ _)

private lemma ssmHx_eq {n m d d' : ℕ} (S : SSMProblem n m d d')
    {M_out M_A M_B : ℝ} (h : SSMRepairedAssumption S M_out M_A M_B)
    (p : ℝ → ↥S.ΩSet → EuclideanSpace ℝ (Fin n))
    (hp_meas : ∀ t ∈ Icc 0 S.T, AEStronglyMeasurable (p t) S.toEnsembleProblem.μ)
    (hp_bd : ∀ t ∈ Icc 0 S.T, ∀ᵐ ω ∂S.toEnsembleProblem.μ, ‖p t ω‖ ≤ constMP S M_out M_A M_B)
    {t : ℝ} (ht : t ∈ Icc 0 S.T) (x_t : ↥S.ΩSet → EuclideanSpace ℝ (Fin n))
    (hx : MemLp x_t 2 S.toEnsembleProblem.μ) {u : EuclideanSpace ℝ (Fin m)} (hu : u ∈ S.U)
    (ξ_t : ↥S.ΩSet → EuclideanSpace ℝ (Fin n)) (hξ : MemLp ξ_t 2 S.toEnsembleProblem.μ) :
    ssmHx S h p hp_meas hp_bd t (hx.toLp x_t, u) (hξ.toLp ξ_t) =
      ∫ ω, (⟪p t ω, fderiv ℝ (fun y ↦ S.toEnsembleProblem.b t y u ω) (x_t ω) (ξ_t ω)⟫_ℝ -
        fderiv ℝ (fun y ↦ S.toEnsembleProblem.L t y u ω) (x_t ω) (ξ_t ω))
        ∂S.toEnsembleProblem.μ := by
  classical
  have hg_mem := ssmHxGrad_memLp S h (hp_meas t ht) (hp_bd t ht) ht (hx.toLp x_t) hu
  simp only [ssmHx, ht, hu, ↓reduceDIte, innerSL_apply_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hg_mem.coeFn_toLp, hx.coeFn_toLp, hξ.coeFn_toLp] with ω hgω hxω hξω
  rw [hgω, hξω, ssmHxGrad, hxω, (hasFDerivAt_ssm_b S t u ω (x_t ω)).fderiv,
    (hasFDerivAt_ssm_L S t u ω (x_t ω)).fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, innerSL_apply_apply,
    matVecLI_apply, inner_sub_left, real_inner_smul_left, inner_matVec_left,
    Matrix.transpose_transpose]
  ring

private lemma eqOn_ssmAdjointSol_of_isEnsembleAdjoint {n m d d' : ℕ} {S : SSMProblem n m d d'}
    {M_out M_A M_B : ℝ} (h : SSMRepairedAssumption S M_out M_A M_B)
    {u_star : ℝ → EuclideanSpace ℝ (Fin m)}
    {x_star p_star : ℝ → ↥S.ΩSet → EuclideanSpace ℝ (Fin n)}
    (hx_adm : IsAdmissiblePair S.toEnsembleProblem u_star x_star)
    (hp_adj : IsEnsembleAdjoint S.toEnsembleProblem u_star x_star p_star) :
    ∀ ω : ↥S.ΩSet, ∀ t ∈ Icc 0 S.T,
      p_star t ω = ssmAdjointSol S h u_star (isAdmissiblePair_iff.mp hx_adm).1 ω.val t := by
  have hu := (isAdmissiblePair_iff.mp hx_adm).1
  obtain ⟨hp_ac, hp_T, hp_d⟩ := isEnsembleAdjoint_iff.mp hp_adj
  rw [SSMProblem.toEnsembleProblem_T] at hp_ac hp_T hp_d; intro ω
  refine eqOn_ssmAdjointSol_of_isSSMAdjointTrajectory S h hu (S.hΩ_sub ω.prop)
    (isSSMAdjointTrajectory_iff.mpr ⟨hp_ac ω, ?_, ?_⟩)
  · have hg : HasGradientAt (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ)) 0 (x_star S.T ω) := by
      simpa only [hasGradientAt_iff_hasFDerivAt, map_zero] using
        hasFDerivAt_const (0 : ℝ) (x_star S.T ω)
    simpa only [SSMProblem.toEnsembleProblem_g, hg.gradient, neg_zero] using hp_T ω
  · filter_upwards [hp_d ω, ae_restrict_mem measurableSet_Icc] with t hdt ht
    rw [(hasFDerivAt_ssm_b S t (u_star t) ω (x_star t ω)).fderiv, adjoint_matVecLI, matVecLI_apply,
      gradient_ssm_L, eqOn_ssmForwardSol_of_isAdmissiblePair h hx_adm ω t ht] at hdt
    exact hdt

private lemma continuousOn_prod_of_lip {n : ℕ} {Ω : Type*} [PseudoMetricSpace Ω]
    {ΩSet : Set Ω} {T L : ℝ} (hL : 0 ≤ L) (f : Ω → ℝ → EuclideanSpace ℝ (Fin n))
    (hlip : ∀ (t : ℝ) (ω : Ω) (_ : t ∈ Icc 0 T ∧ ω ∈ ΩSet)
      (t₀ : ℝ) (ω₀ : Ω) (_ : t₀ ∈ Icc 0 T ∧ ω₀ ∈ ΩSet),
      dist (f ω t) (f ω₀ t₀) ≤ L * dist (t, ω) (t₀, ω₀)) :
    ContinuousOn (fun q : ℝ × ↥ΩSet ↦ f q.2.val q.1) (Icc 0 T ×ˢ univ) := by
  rw [Metric.continuousOn_iff]; rintro ⟨t₀, ω₀⟩ h0 ε hε
  refine ⟨ε / (L + 1), div_pos hε (by linarith), fun ⟨t, ω⟩ hq hdist ↦ ?_⟩
  exact (hlip t ω.val ⟨hq.1, ω.prop⟩ t₀ ω₀.val ⟨h0.1, ω₀.prop⟩).trans_lt
    ((mul_le_mul_of_nonneg_left hdist.le hL).trans_lt ((mul_div_assoc' _ _ _).trans_lt
      ((div_lt_iff₀ (by linarith)).mpr ((mul_lt_mul_of_pos_right (lt_add_one L) hε).trans_eq
        (mul_comm _ _)))))

private lemma integrable_prod_ssm {n m d d' : ℕ} (S : SSMProblem n m d d')
    {M_out M_A M_B : ℝ} (h : SSMRepairedAssumption S M_out M_A M_B)
    {v : ℝ → EuclideanSpace ℝ (Fin m)} (hv : IsAdmissibleControl S.toEnsembleProblem v)
    {Ψ : ℝ × ↥S.ΩSet × EuclideanSpace ℝ (Fin m) → ℝ}
    (hΨ : ContinuousOn Ψ (Icc 0 S.T ×ˢ (univ : Set ↥S.ΩSet) ×ˢ S.U))
    {f : ℝ → ↥S.ΩSet → ℝ} (hf : ∀ t ∈ Icc 0 S.T, ∀ ω : ↥S.ΩSet, f t ω = Ψ (t, ω, v t)) :
    Integrable (Function.uncurry f) ((volume.restrict (Ioc 0 S.T)).prod S.toEnsembleProblem.μ) := by
  rw [SSMProblem.toEnsembleProblem_μ]; have : IsProbabilityMeasure S.μ := S.isProb
  have : CompactSpace ↥S.ΩSet := isCompact_iff_compactSpace.mp h.isCompact_omega
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc.prod (isCompact_univ.prod h.isCompact_U)).exists_bound_of_continuousOn hΨ
  rw [isAdmissibleControl_iff, SSMProblem.toEnsembleProblem_T, SSMProblem.toEnsembleProblem_U] at hv
  have hg : Measurable fun q : ↥(Ioc 0 S.T ×ˢ (univ : Set ↥S.ΩSet)) ↦
      (⟨(q.1.1, q.1.2, v q.1.1),
        ⟨Ioc_subset_Icc_self q.2.1, trivial, hv.2 _ (Ioc_subset_Icc_self q.2.1)⟩⟩ :
        ↥(Icc 0 S.T ×ˢ (univ : Set ↥S.ΩSet) ×ˢ S.U)) :=
    ((continuous_fst.comp continuous_subtype_val).measurable.prodMk
      ((continuous_snd.comp continuous_subtype_val).measurable.prodMk
        (hv.1.comp ((continuous_fst.comp continuous_subtype_val).subtype_mk
          (fun q ↦ Ioc_subset_Icc_self q.2.1)).measurable))).subtype_mk
  have haesm_Ψ : AEStronglyMeasurable (fun q : ℝ × ↥S.ΩSet ↦ Ψ (q.1, q.2, v q.1))
      ((volume.restrict (Ioc 0 S.T)).prod S.μ) := by
    rw [← Measure.restrict_univ (μ := S.μ), Measure.prod_restrict]
    exact (aemeasurable_restrict_of_measurable_subtype (measurableSet_Ioc.prod MeasurableSet.univ)
      (hΨ.domRestrict.measurable.comp hg)).aestronglyMeasurable
  have heq_ae : ∀ᵐ q ∂(volume.restrict (Ioc 0 S.T)).prod S.μ,
      Ψ (q.1, q.2, v q.1) = Function.uncurry f q := by
    rw [← Measure.restrict_univ (μ := S.μ), Measure.prod_restrict,
      ae_restrict_iff' (measurableSet_Ioc.prod MeasurableSet.univ)]
    exact Eventually.of_forall fun ⟨t, ω⟩ ⟨ht, _⟩ ↦ (hf t (Ioc_subset_Icc_self ht) ω).symm
  refine Integrable.of_bound (haesm_Ψ.congr heq_ae) C ?_
  rw [← Measure.restrict_univ (μ := S.μ), Measure.prod_restrict,
    ae_restrict_iff' (measurableSet_Ioc.prod MeasurableSet.univ)]
  exact Eventually.of_forall fun ⟨t, ω⟩ ⟨ht, _⟩ ↦ by
    have htI := Ioc_subset_Icc_self ht
    rw [Function.uncurry_apply_pair, hf t htI ω]; exact hC _ ⟨htI, trivial, hv.2 t htI⟩

/-- **Corollary 5.1 (sufficient optimality engine for $(\mathbf{PS})$ under repaired
assumptions).** -/
theorem ssm_sufficient_optimality_repaired {n m d d' : ℕ} (S : SSMProblem n m d d')
    {M_out M_A M_B : ℝ} (h : SSMRepairedAssumption S M_out M_A M_B) (hn : 0 < n)
    (hα : 1 / (2 * minEigCtC S.C) < S.α)
    (hβ : (1 / 2) * constMP S M_out M_A M_B * (constHA S * constMX S M_A M_B + constHB S) +
      (1 / 2) * (constMP S M_out M_A M_B * constGA S) ^ 2 < S.β)
    {u_star : ℝ → EuclideanSpace ℝ (Fin m)}
    {x_star p_star : ℝ → ↥S.ΩSet → EuclideanSpace ℝ (Fin n)}
    (hx_adm : IsAdmissiblePair S.toEnsembleProblem u_star x_star)
    (hp_adj : IsEnsembleAdjoint S.toEnsembleProblem u_star x_star p_star)
    (hmax : ∀ᵐ t ∂volume.restrict (Icc 0 S.T),
      IsMaxOn (fun u ↦ ssmHamiltonian S (x_star t) (p_star t) u t) S.U (u_star t)) :
    IsOptimalPair S.toEnsembleProblem u_star x_star := by
  have hus := (isAdmissiblePair_iff.mp hx_adm).1
  have hp_eq := eqOn_ssmAdjointSol_of_isEnsembleAdjoint h hx_adm hp_adj
  obtain ⟨Lf, hLf, hf_lip⟩ := norm_ssmForwardSol_sub_prod_le S h
  obtain ⟨Lp, hLp, hp_lip⟩ := norm_ssmAdjointSol_sub_prod_le S h
  let Q := ℝ × ↥S.ΩSet × EuclideanSpace ℝ (Fin m)
  let D := Icc 0 S.T ×ˢ (univ : Set ↥S.ΩSet) ×ˢ S.U
  have hp12 : ContinuousOn (fun q : Q ↦ (q.1, q.2.1)) D :=
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
  have hp12_map : MapsTo (fun q : Q ↦ (q.1, q.2.1)) D (Icc 0 S.T ×ˢ univ) :=
    fun _ hq ↦ ⟨hq.1, trivial⟩
  have hp_cont := continuousOn_prod_of_lip hLp (ssmAdjointSol S h u_star hus)
    fun t ω h1 t₀ ω₀ h0 ↦ hp_lip u_star hus (t, ω) h1 (t₀, ω₀) h0
  have hx_c : ∀ {u}, (hu : IsAdmissibleControl S.toEnsembleProblem u) →
      ContinuousOn (fun q : Q ↦ ssmForwardSol S h u hu q.2.1.val q.1) D := fun {u} hu ↦
    (continuousOn_prod_of_lip hLf (ssmForwardSol S h u hu)
      fun t ω h1 t₀ ω₀ h0 ↦ hf_lip u hu (t, ω) h1 (t₀, ω₀) h0).comp hp12 hp12_map
  have hp_meas : ∀ t ∈ Icc 0 S.T, AEStronglyMeasurable (p_star t) S.toEnsembleProblem.μ :=
    fun t ht ↦ by
      rw [SSMProblem.toEnsembleProblem_μ]
      exact (Continuous.congr (continuousOn_univ.mp (hp_cont.comp
        (continuousOn_const.prodMk continuousOn_id) fun ω _ ↦ ⟨ht, trivial⟩))
        fun ω ↦ (hp_eq ω t ht).symm).aestronglyMeasurable
  have hp_bd : ∀ t ∈ Icc 0 S.T,
      ∀ᵐ ω ∂S.toEnsembleProblem.μ, ‖p_star t ω‖ ≤ constMP S M_out M_A M_B := fun t ht ↦
    Eventually.of_forall fun ω ↦ by
      rw [hp_eq ω t ht]; exact norm_ssmAdjointSol_le_constMP S h hus ω.prop t ht
  have hT_c : ContinuousOn (fun q : Q ↦ ssmTargetAt S q.2.1.val q.1) D :=
    (ssmTargetAt_continuous S h).continuousOn.comp hp12 hp12_map
  have hp_c : ContinuousOn (fun q : Q ↦ ssmAdjointSol S h u_star hus q.2.1.val q.1) D :=
    hp_cont.comp hp12 hp12_map
  have h_in : MapsTo (fun q : Q ↦ (q.1, q.2.1.val, q.2.2)) D (Icc 0 S.T ×ˢ S.ΩTilde ×ˢ S.U) :=
    fun q hq ↦ ⟨hq.1, S.hΩ_sub q.2.1.prop, hq.2.2⟩
  have hcoord : Continuous (fun q : Q ↦ (q.1, q.2.1.val, q.2.2)) :=
    continuous_fst.prodMk
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).prodMk
        (continuous_snd.comp continuous_snd))
  have hA_c : ContinuousOn (fun q : Q ↦ S.A q.1 q.2.1.val q.2.2) D :=
    h.continuous_A.comp hcoord.continuousOn h_in
  have hB_c : ContinuousOn (fun q : Q ↦ S.B q.1 q.2.1.val q.2.2) D :=
    h.continuous_B.comp hcoord.continuousOn h_in
  refine suf_opt_cond S.toEnsembleProblem hx_adm hp_adj (X := ssmStateBoundSet S M_A M_B)
    ?_ ?_ ?_ ?_ (ssmHx S h p_star hp_meas hp_bd) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp only [SSMProblem.toEnsembleProblem_T, SSMProblem.toEnsembleProblem_U,
    SSMProblem.toEnsembleProblem_g]
  · exact fun u x hadm ↦ mem_ssmStateBoundSet_of_admissible h hadm
  · exact fun _ ↦ convexOn_const 0 convex_univ
  · exact fun _ ↦ differentiableAt_const (0 : ℝ)
  · exact fun t ht ↦ ssmHamiltonian_concaveOn_repaired S h hn hα hβ ht
      (by rw [← SSMProblem.toEnsembleProblem_μ]; exact hp_meas t ht)
      (by simpa only [← SSMProblem.toEnsembleProblem_μ] using hp_bd t ht)
  · exact fun t ht x _ u hu ↦ ssmHx_hasFDerivAt S h p_star hp_meas hp_bd ht x hu
  · exact fun t ht ↦ ssmHx_continuousOn S h p_star hp_meas hp_bd ht
  · exact fun t ht x_t hx _ u hu ξ_t hξ ↦ ssmHx_eq S h p_star hp_meas hp_bd ht x_t hx hu ξ_t hξ
  · filter_upwards [hmax] with t ht; simpa only [← ssmHamiltonian_eq_ensembleHamiltonian]
  · intro u x hadm; have hu := (isAdmissiblePair_iff.mp hadm).1
    refine integrable_prod_ssm S h hu (((continuousOn_const (c := S.α)).mul
        (((continuous_matVec.comp_continuousOn ((continuousOn_const (c := S.C)).prodMk (hx_c hu)))
          |>.sub hT_c).norm.pow 2)).add
        ((continuousOn_const (c := S.β)).mul
          ((continuous_snd.comp continuous_snd).continuousOn.norm.pow 2)))
      fun t ht ω ↦ by
        simp only [SSMProblem.toEnsembleProblem_L, ssmRunningCost_apply,
          eqOn_ssmForwardSol_of_isAdmissiblePair h hadm ω t ht]
        rfl
  · intro u x hadm; have hu := (isAdmissiblePair_iff.mp hadm).1
    refine integrable_prod_ssm S h hu
      (continuous_inner.comp_continuousOn (hp_c.prodMk
        ((continuous_matVec.comp_continuousOn (hA_c.prodMk (hx_c hu))).add hB_c)))
      fun t ht ω ↦ by
        simp only [SSMProblem.toEnsembleProblem_b, ssmDrift_apply,
          eqOn_ssmForwardSol_of_isAdmissiblePair h hadm ω t ht, hp_eq ω t ht]
        rfl
  · intro u x hadm; have hu := (isAdmissiblePair_iff.mp hadm).1
    refine integrable_prod_ssm S h hus
      ((continuous_inner.comp_continuousOn (hp_c.prodMk
          (continuous_matVec.comp_continuousOn (hA_c.prodMk ((hx_c hu).sub (hx_c hus)))))).sub
        ((continuousOn_const (c := 2 * S.α)).mul (continuous_inner.comp_continuousOn
          (((continuous_matVec.comp_continuousOn
              ((continuousOn_const (c := S.C)).prodMk (hx_c hus))).sub hT_c).prodMk
            (continuous_matVec.comp_continuousOn
              ((continuousOn_const (c := S.C)).prodMk ((hx_c hu).sub (hx_c hus))))))))
      fun t ht ω ↦ by
        rw [(hasFDerivAt_ssm_b S t (u_star t) ω (x_star t ω)).fderiv,
          (hasFDerivAt_ssm_L S t (u_star t) ω (x_star t ω)).fderiv]
        simp only [smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, innerSL_apply_apply,
          matVecLI_apply, eqOn_ssmForwardSol_of_isAdmissiblePair h hadm ω t ht,
          eqOn_ssmForwardSol_of_isAdmissiblePair h hx_adm ω t ht, hp_eq ω t ht,
          Function.comp_apply, Pi.sub_apply, Pi.mul_apply]
        ring
  · exact fun _ _ _ ↦ integrable_zero _ _ _
  · exact fun _ _ _ ↦ by
      have hg0 : gradient (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ)) = 0 := by ext y; simp
      simp [hg0]

/-- **Corollary 5.1 (sufficient optimality engine for $(\mathbf{PS})$ under
`SSMMainAssumption`).** -/
theorem ssm_sufficient_optimality {n m d d' : ℕ} (S : SSMProblem n m d d')
    {M_out M_A M_B : ℝ} (h : SSMMainAssumption S M_out M_A M_B) (hn : 0 < n)
    (hα : 1 / (2 * minEigCtC S.C) < S.α)
    (hβ : (1 / 2) * constMP S M_out M_A M_B * (constHA S * constMX S M_A M_B + constHB S) +
      (1 / 2) * (constMP S M_out M_A M_B * constGA S) ^ 2 < S.β)
    {u_star : ℝ → EuclideanSpace ℝ (Fin m)}
    {x_star p_star : ℝ → ↥S.ΩSet → EuclideanSpace ℝ (Fin n)}
    (hx_adm : IsAdmissiblePair S.toEnsembleProblem u_star x_star)
    (hp_adj : IsEnsembleAdjoint S.toEnsembleProblem u_star x_star p_star)
    (hmax : ∀ᵐ t ∂volume.restrict (Icc 0 S.T),
      IsMaxOn (fun u ↦ ssmHamiltonian S (x_star t) (p_star t) u t) S.U (u_star t)) :
    IsOptimalPair S.toEnsembleProblem u_star x_star :=
  ssm_sufficient_optimality_repaired S h.toRepaired hn hα hβ hx_adm hp_adj hmax

end SSMSufficient

end Papers.arxiv_2603_13587
