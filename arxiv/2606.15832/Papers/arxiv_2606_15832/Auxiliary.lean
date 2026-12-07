module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Sokolov, Laurent Condat, Peter
   Richtárik, "SILAGE: Memory-Efficient, Full-Gradient-Free Nonconvex Optimization for Nested
   Finite Sums", arXiv:2606.15832 (v2), https://arxiv.org/abs/2606.15832v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticApproximation.VarianceReduction
public import Mathlib.Probability.Independence.Conditional
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Kernel.Condexp
public import Papers.arxiv_2606_15832.TrajectoryLaw

import Mathlib.MeasureTheory.Function.Holder

/-!
# Auxiliary Results and Polyak–Łojasiewicz Recursion

Formalizes Appendix B Lemmas 1–6 (`lem:inexact_descent`, `lem:conditional_second_moment`,
`lem:prop1`, `lem:anchored_subset_uniform`, `lem:young_bounds`, `lem:quadratic_step_bound`),
Appendix C Lemma 7 (`lemma:good_recursion_pl`), and finite-product independent sample-draw
marginal and variance helpers for `arXiv:2606.15832v2` under standard Lean axioms.

## Main declarations

* Inexact-gradient descent: `inexact_descent`.
* Conditional second-moment identities:
  `condExp_norm_sq_eq_add_variance`, `condExp_norm_add_sum_smul_sq`.
* Finite-product sample-draw helpers: `avg_fun_fin_coord`, `avg_fun_fin_centered_sum_norm_sq`.
* Finite-population variance: `uniformPowersetCardPMF`,
  `finite_population_variance_finset`, `finite_population_variance_finset_one`,
  `finite_population_variance`, `finite_population_variance_one`.
* Uniformity of anchored subset sampling:
  `anchoredSubsetPMF`, `anchored_subset_uniform`, `sum_anchoredSubset_activeGroups`,
  `anchored_subset_prob_notMem`, `anchored_subset_cond_uniform`,
  `sum_anchoredSubset_notMem_activeGroups`.
* Young-type bounds: `young_cross_term`, `young_two_vector`,
  `norm_add_sq_le_two`.
* Quadratic stepsize bound: `quadratic_step_bound`,
  `quadratic_step_tight`.
* Polyak–Łojasiewicz contraction recursion:
  `good_recursion_pl_general`, `good_recursion_pl`.

## Source correspondence

From `arXiv_SILAGE.tex` (`arXiv:2606.15832v2`):
* `\label{lem:inexact_descent}`: `inexact_descent`.
* `\label{lem:conditional_second_moment}`,
  `\label{eq:conditional_zero_mean_sum}`: `condExp_norm_sq_eq_add_variance`,
  `condExp_norm_add_sum_smul_sq`.
* `\label{lem:prop1}`: `uniformPowersetCardPMF`, `finite_population_variance_finset`,
  `finite_population_variance_finset_one`, `finite_population_variance`,
  `finite_population_variance_one`.
* `\label{lem:anchored_subset_uniform}`: `anchoredSubsetPMF`, `anchored_subset_uniform`,
  `sum_anchoredSubset_activeGroups`, `anchored_subset_prob_notMem`,
  `anchored_subset_cond_uniform`, `sum_anchoredSubset_notMem_activeGroups`.
* `\label{lem:young_bounds}`, `\label{eq:young_two_vector}`:
  `young_cross_term`, `young_two_vector`, `norm_add_sq_le_two`.
* `\label{lem:quadratic_step_bound}`: `quadratic_step_bound`, `quadratic_step_tight`.
* `\label{lemma:good_recursion_pl}`, `\label{eq:good_recursion_pl}`:
  `good_recursion_pl_general`, `good_recursion_pl`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_15832

open Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

/-! ### Lemma 1: Inexact-gradient descent -/

/-- Inexact-gradient descent inequality: for any `L`-smooth function `f` on `ℝ^d`, `γ > 0`, and
`x⁺ = x - γ • g`,
`f x⁺ ≤ f x + (γ / 2) * ‖g - gradient f x‖ ^ 2 - (γ / 2) * ‖gradient f x‖ ^ 2 +
  (L / 2 - 1 / (2 * γ)) * ‖x⁺ - x‖ ^ 2`. -/
theorem inexact_descent {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f)) {γ : ℝ} (hγ : 0 < γ)
    (x g : EuclideanSpace ℝ (Fin d)) :
    f (x - γ • g) ≤
      f x + (γ / 2) * ‖g - gradient f x‖ ^ 2 - (γ / 2) * ‖gradient f x‖ ^ 2 +
        (L / 2 - 1 / (2 * γ)) * ‖(x - γ • g) - x‖ ^ 2 := by
  have h1 :=
    PaperLib.Optimization.HasLipschitzGrad.apply_sub_smul_le_inexact hf x g γ
  have hstep : ‖(x - γ • g) - x‖ ^ 2 = γ ^ 2 * ‖g‖ ^ 2 := by
    rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hγ.le, mul_pow]
  have halg : (L / 2 - 1 / (2 * γ)) * (γ ^ 2 * ‖g‖ ^ 2) = -(γ / 2 * (1 - L * γ) * ‖g‖ ^ 2) := by
    field_simp [hγ.ne']; ring
  rw [hstep, halg]; linarith

/-! ### Lemma 2: Conditional second-moment identities -/

/-- Conditional variance decomposition: for any square-integrable random vector `Z` and
sub-σ-algebra `ℱ t` on a finite measure space,
`μ[‖Z‖ ^ 2 | ℱ t] =ᵐ[μ] ‖μ[Z | ℱ t]‖ ^ 2 + μ[‖Z - μ[Z | ℱ t]‖ ^ 2 | ℱ t]`. -/
theorem condExp_norm_sq_eq_add_variance {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] (ℱ : Filtration ℕ mΩ) (t : ℕ)
    {Z : Ω → EuclideanSpace ℝ (Fin d)} (hZ : MemLp Z 2 μ) :
    μ[fun ω ↦ ‖Z ω‖ ^ 2 | ℱ t] =ᵐ[μ]
      (fun ω ↦ ‖μ[Z | ℱ t] ω‖ ^ 2) + μ[fun ω ↦ ‖Z ω - μ[Z | ℱ t] ω‖ ^ 2 | ℱ t] := by
  set X : Ω → EuclideanSpace ℝ (Fin d) := μ[Z | ℱ t]
  set Y : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ Z ω - X ω
  have hX_meas : StronglyMeasurable[ℱ t] X := stronglyMeasurable_condExp
  have hX_L2 : MemLp X 2 μ := hZ.condExp one_le_two
  have hY_L2 : MemLp Y 2 μ := hZ.sub hX_L2
  have hZ_int : Integrable Z μ := hZ.integrable one_le_two
  have hX_int : Integrable X μ := hX_L2.integrable one_le_two
  have hY_zero : μ[Y | ℱ t] =ᵐ[μ] 0 := by
    have hsub : μ[Y | ℱ t] =ᵐ[μ] μ[Z | ℱ t] - μ[X | ℱ t] := condExp_sub hZ_int hX_int (ℱ t)
    have hcondX : μ[X | ℱ t] = X := condExp_of_stronglyMeasurable (ℱ.le t) hX_meas hX_int
    filter_upwards [hsub] with ω hω
    simp [X, hω, hcondX]
  have hZ_eq : Z =ᵐ[μ] X + Y := Filter.Eventually.of_forall fun ω ↦ by simp [Y]
  exact ProbabilityTheory.condExp_norm_add_sq_ae_eq_of_condExp_zero
    hX_meas hX_L2 hY_L2 hY_zero hZ_eq

private lemma memLp_finsetSum_two {d : ℕ} {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → EuclideanSpace ℝ (Fin d)}
    (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun ω ↦ ∑ i ∈ insert a s, f i ω) =
        (fun ω ↦ f a ω + ∑ i ∈ s, f i ω) :=
      funext fun ω ↦ Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma condExp_inner_eq_zero_of_condIndepFun {d : ℕ} {Ω : Type*}
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (ℱ : Filtration ℕ mΩ) (t : ℕ)
    {U V : Ω → EuclideanSpace ℝ (Fin d)}
    (hU_meas : Measurable U) (hV_meas : Measurable V)
    (hU_L2 : MemLp U 2 μ) (hV_L2 : MemLp V 2 μ)
    (hU_zero : μ[U | ℱ t] =ᵐ[μ] 0)
    (hindep : CondIndepFun (ℱ t) (ℱ.le t) U V μ) :
    μ[fun ω ↦ ⟪U ω, V ω⟫_ℝ | ℱ t] =ᵐ[μ] 0 := by
  have hU_int : Integrable U μ := hU_L2.integrable one_le_two
  have hV_int : Integrable V μ := hV_L2.integrable one_le_two
  have hUV_int : Integrable (fun ω ↦ ⟪U ω, V ω⟫_ℝ) μ :=
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hU_L2 hV_L2)
  have hmap_trim := (condIndepFun_iff_map_prod_eq_prod_map_map hU_meas hV_meas).mp hindep
  have hmap : ∀ᵐ ω ∂μ,
      (condExpKernel μ (ℱ t) ω).map (fun y ↦ (U y, V y)) =
        ((condExpKernel μ (ℱ t) ω).map U).prod ((condExpKernel μ (ℱ t) ω).map V) := by
    filter_upwards [ae_of_ae_trim (ℱ.le t) hmap_trim] with ω hω
    rw [Kernel.prod_apply] at hω
    rwa [Kernel.map_apply _ (hU_meas.prodMk hV_meas), Kernel.map_apply _ hU_meas,
      Kernel.map_apply _ hV_meas] at hω
  have hU_ker_int := hU_int.condExpKernel_ae (m := ℱ t)
  have hV_ker_int := hV_int.condExpKernel_ae (m := ℱ t)
  have hU_ker_eq := condExp_ae_eq_integral_condExpKernel (ℱ.le t) hU_int
  have hUV_ker_eq := condExp_ae_eq_integral_condExpKernel (ℱ.le t) hUV_int
  filter_upwards [hmap, hU_ker_int, hV_ker_int, hU_ker_eq, hU_zero, hUV_ker_eq] with
    ω hω_map hω_Uint hω_Vint hω_Ueq hω_U0 hω_UVeq
  have hind_ω : U ⟂ᵢ[condExpKernel μ (ℱ t) ω] V :=
    (indepFun_iff_map_prod_eq_prod_map_map hU_meas.aemeasurable hV_meas.aemeasurable).mpr hω_map
  have hbilin : ∫ y, ⟪U y, V y⟫_ℝ ∂(condExpKernel μ (ℱ t) ω) =
      ⟪∫ y, U y ∂(condExpKernel μ (ℱ t) ω), ∫ y, V y ∂(condExpKernel μ (ℱ t) ω)⟫_ℝ :=
    hind_ω.integral_bilin hω_Uint hω_Vint (innerSL ℝ)
  rw [Pi.zero_apply] at hω_U0 ⊢
  rw [hω_UVeq, hbilin, ← hω_Ueq, hω_U0, inner_zero_left]

/-- Conditional second moment of an `ℱ t`-measurable vector plus a weighted sum of conditionally
independent zero-conditional-mean vectors:
`μ[‖X + ∑ k, a_k • Y_k‖ ^ 2 | ℱ t] =ᵐ[μ] ‖X‖ ^ 2 + ∑ k, a_k ^ 2 * μ[‖Y_k‖ ^ 2 | ℱ t]`. -/
theorem condExp_norm_add_sum_smul_sq {d K : ℕ} {Ω : Type*}
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (ℱ : Filtration ℕ mΩ) (t : ℕ)
    {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Fin K → Ω → EuclideanSpace ℝ (Fin d)}
    (hX_meas : StronglyMeasurable[ℱ t] X) (hX_L2 : MemLp X 2 μ)
    (hY_meas : ∀ k, Measurable (Y k)) (hY_L2 : ∀ k, MemLp (Y k) 2 μ)
    (hY_zero : ∀ k, μ[Y k | ℱ t] =ᵐ[μ] 0)
    (hY_indep : iCondIndepFun (ℱ t) (ℱ.le t) Y μ)
    (a : Fin K → ℝ) :
    μ[fun ω ↦ ‖X ω + ∑ k : Fin K, a k • Y k ω‖ ^ 2 | ℱ t] =ᵐ[μ]
      fun ω ↦ ‖X ω‖ ^ 2 + ∑ k : Fin K, (a k) ^ 2 * μ[fun ω' ↦ ‖Y k ω'‖ ^ 2 | ℱ t] ω := by
  let S : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ ∑ k : Fin K, a k • Y k ω
  have hS_L2 : MemLp S 2 μ :=
    memLp_finsetSum_two Finset.univ fun k _ ↦ (hY_L2 k).const_smul (a k)
  have hS_zero : μ[S | ℱ t] =ᵐ[μ] 0 := by
    have hS_pi : S = ∑ k : Fin K, a k • Y k := by ext ω; simp [S]
    have hint : ∀ k ∈ (Finset.univ : Finset (Fin K)), Integrable (a k • Y k) μ :=
      fun k _ ↦ ((hY_L2 k).integrable one_le_two).smul (a k)
    have hsum := condExp_finsetSum hint (ℱ t)
    have hterm : ∀ k : Fin K, μ[a k • Y k | ℱ t] =ᵐ[μ] 0 := fun k ↦ by
      filter_upwards [condExp_smul (a k) (Y k) (ℱ t), hY_zero k] with ω h1 h2
      simp only [Pi.smul_apply, Pi.zero_apply] at h1 h2 ⊢
      rw [h1, h2, smul_zero]
    have hall : ∀ᵐ ω ∂μ, ∀ k ∈ (Finset.univ : Finset (Fin K)),
        μ[a k • Y k | ℱ t] ω = 0 :=
      (ae_ball_iff Finset.univ.countable_toSet).mpr fun k _ ↦ hterm k
    rw [hS_pi]
    filter_upwards [hsum, hall] with ω hs ha_zero
    rw [Pi.zero_apply, hs, Finset.sum_apply, Finset.sum_eq_zero ha_zero]
  have hstep1 : μ[fun ω ↦ ‖X ω + S ω‖ ^ 2 | ℱ t] =ᵐ[μ]
      (fun ω ↦ ‖X ω‖ ^ 2) + μ[fun ω ↦ ‖S ω‖ ^ 2 | ℱ t] :=
    ProbabilityTheory.condExp_norm_add_sq_ae_eq_of_condExp_zero
      hX_meas hX_L2 hS_L2 hS_zero Filter.EventuallyEq.rfl
  have hexpand : ∀ ω : Ω,
      ‖S ω‖ ^ 2 = ∑ k : Fin K, ∑ l : Fin K, a k * a l * ⟪Y k ω, Y l ω⟫_ℝ := by
    intro ω
    rw [← real_inner_self_eq_norm_sq]
    simp only [S, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [real_inner_comm (Y l ω) (Y k ω)]
    ring
  have hpair_int : ∀ k l : Fin K, Integrable (fun ω ↦ a k * a l * ⟪Y k ω, Y l ω⟫_ℝ) μ :=
    fun k l ↦ (memLp_one_iff_integrable.mp
      ((innerSL ℝ).memLp_of_bilin 1 (hY_L2 k) (hY_L2 l))).const_mul (a k * a l)
  have hsum_outer : μ[fun ω ↦ ‖S ω‖ ^ 2 | ℱ t] =ᵐ[μ]
      ∑ k : Fin K, μ[fun ω ↦ ∑ l : Fin K, a k * a l * ⟪Y k ω, Y l ω⟫_ℝ | ℱ t] := by
    have hcongr : (fun ω ↦ ‖S ω‖ ^ 2) =
        ∑ k : Fin K, fun ω ↦ ∑ l : Fin K, a k * a l * ⟪Y k ω, Y l ω⟫_ℝ := by
      ext ω; rw [Finset.sum_apply]; exact hexpand ω
    rw [hcongr]
    exact condExp_finsetSum
      (fun k _ ↦ integrable_finsetSum Finset.univ fun l _ ↦ hpair_int k l) (ℱ t)
  have hpair_cond : ∀ k l : Fin K,
      μ[fun ω ↦ a k * a l * ⟪Y k ω, Y l ω⟫_ℝ | ℱ t] =ᵐ[μ]
        if k = l then fun ω ↦ (a k) ^ 2 * μ[fun ω' ↦ ‖Y k ω'‖ ^ 2 | ℱ t] ω else 0 := by
    intro k l
    by_cases hkl : k = l
    · subst hkl
      have heq_sq : (fun ω ↦ a k * a k * ⟪Y k ω, Y k ω⟫_ℝ) =
          (a k ^ 2 : ℝ) • fun ω ↦ ‖Y k ω‖ ^ 2 := by
        ext ω; rw [real_inner_self_eq_norm_sq]; simp [smul_eq_mul, sq]
      rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, heq_sq]
      exact condExp_smul (a k ^ 2) (fun ω ↦ ‖Y k ω‖ ^ 2) (ℱ t)
    · rw [ite_eq_right_iff.mpr fun h ↦ (hkl h).elim]
      have hzero_inner := condExp_inner_eq_zero_of_condIndepFun ℱ t
        (hY_meas k) (hY_meas l) (hY_L2 k) (hY_L2 l) (hY_zero k) (hY_indep.condIndepFun hkl)
      have hsmul : (fun ω ↦ a k * a l * ⟪Y k ω, Y l ω⟫_ℝ) =
          (a k * a l : ℝ) • fun ω ↦ ⟪Y k ω, Y l ω⟫_ℝ := by
        ext ω; simp [smul_eq_mul]
      rw [hsmul]
      filter_upwards [condExp_smul (a k * a l) (fun ω ↦ ⟪Y k ω, Y l ω⟫_ℝ) (ℱ t),
        hzero_inner] with ω h1 h2
      simp only [Pi.smul_apply, Pi.zero_apply] at h1 h2 ⊢
      rw [h1, h2, smul_zero]
  have hrow_cond : ∀ k : Fin K,
      μ[fun ω ↦ ∑ l : Fin K, a k * a l * ⟪Y k ω, Y l ω⟫_ℝ | ℱ t] =ᵐ[μ]
        fun ω ↦ (a k) ^ 2 * μ[fun ω' ↦ ‖Y k ω'‖ ^ 2 | ℱ t] ω := by
    intro k
    have hpi : (fun ω ↦ ∑ l : Fin K, a k * a l * ⟪Y k ω, Y l ω⟫_ℝ) =
        ∑ l : Fin K, fun ω ↦ a k * a l * ⟪Y k ω, Y l ω⟫_ℝ := by ext ω; simp
    have hinner_sum := condExp_finsetSum (s := (Finset.univ : Finset (Fin K)))
      (fun l _ ↦ hpair_int k l) (ℱ t)
    rw [hpi]
    have hall_l : ∀ᵐ ω ∂μ, ∀ l ∈ (Finset.univ : Finset (Fin K)),
        μ[fun ω' ↦ a k * a l * ⟪Y k ω', Y l ω'⟫_ℝ | ℱ t] ω =
          (if k = l then fun ω' ↦ (a k) ^ 2 * μ[fun z ↦ ‖Y k z‖ ^ 2 | ℱ t] ω' else 0) ω :=
      (ae_ball_iff Finset.univ.countable_toSet).mpr fun l _ ↦ hpair_cond k l
    filter_upwards [hinner_sum, hall_l] with ω hs hl
    rw [hs, Finset.sum_apply, Finset.sum_congr rfl hl, Finset.sum_eq_single k]
    · simp
    · intro l _ hlk
      have hne : k ≠ l := hlk.symm
      simp [hne]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  have hall_k : ∀ᵐ ω ∂μ, ∀ k ∈ (Finset.univ : Finset (Fin K)),
      μ[fun ω' ↦ ∑ l : Fin K, a k * a l * ⟪Y k ω', Y l ω'⟫_ℝ | ℱ t] ω =
        (a k) ^ 2 * μ[fun ω' ↦ ‖Y k ω'‖ ^ 2 | ℱ t] ω :=
    (ae_ball_iff Finset.univ.countable_toSet).mpr fun k _ ↦ hrow_cond k
  filter_upwards [hstep1, hsum_outer, hall_k] with ω h1 h2 hk
  simp only [Pi.add_apply, Finset.sum_apply] at h1 h2 ⊢
  rw [h1, h2, Finset.sum_congr rfl hk]

/-! ### Finite-product independent sample-draw marginal and variance helpers -/

/-- Marginal expectation of a single coordinate functional `φ (j i₀)` under the uniform product
average over `j : Fin n → Fin m`. -/
theorem avg_fun_fin_coord {n m : ℕ} (hm : 0 < m) {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (i₀ : Fin n) (φ : Fin m → E) :
    ((m : ℝ) ^ n)⁻¹ • ∑ j : Fin n → Fin m, φ (j i₀) = (m : ℝ)⁻¹ • ∑ u : Fin m, φ u := by
  let e := Equiv.piSplitAt i₀ (fun _ : Fin n ↦ Fin m)
  have hsum : ∑ j : Fin n → Fin m, φ (j i₀) =
      ∑ p : Fin m × ({ i : Fin n // i ≠ i₀ } → Fin m), φ p.1 :=
    Fintype.sum_equiv e (fun j ↦ φ (j i₀)) (fun p ↦ φ p.1) (fun _ ↦ rfl)
  have hcard : Fintype.card ({ i : Fin n // i ≠ i₀ } → Fin m) = m ^ (n - 1) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin,
      Fintype.card_unique]
  have hn_pos : 1 ≤ n := Fin.pos i₀
  have hpow : (m : ℝ) ^ n = (m : ℝ) * (m : ℝ) ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn_pos]
    rw [pow_succ, mul_comm]
  have hm_ne : (m : ℝ) ^ (n - 1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hm.ne')
  rw [hsum, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, hcard, ← Nat.cast_smul_eq_nsmul ℝ,
    ← smul_sum, smul_smul, Nat.cast_pow, hpow, mul_inv_rev]
  congr 1
  field_simp [hm_ne]

/-- Exact variance decomposition over the uniform product draw `j : Fin n → Fin m` for a vector `X`
plus a sum of coordinate-wise centered terms `ψ i (j i)`:
`((m : ℝ) ^ n)⁻¹ * ∑ j, ‖X + ∑ i, ψ i (j i)‖ ^ 2 = ‖X‖ ^ 2 + ∑ i, (m : ℝ)⁻¹ * ∑ u, ‖ψ i u‖ ^ 2`. -/
theorem avg_fun_fin_centered_sum_norm_sq {d n m : ℕ} (hm : 0 < m)
    (X : EuclideanSpace ℝ (Fin d))
    (ψ : Fin n → Fin m → EuclideanSpace ℝ (Fin d))
    (hzero : ∀ i : Fin n, ∑ u : Fin m, ψ i u = 0) :
    ((m : ℝ) ^ n)⁻¹ * ∑ j : Fin n → Fin m, ‖X + ∑ i : Fin n, ψ i (j i)‖ ^ 2 =
      ‖X‖ ^ 2 + ∑ i : Fin n, (m : ℝ)⁻¹ * ∑ u : Fin m, ‖ψ i u‖ ^ 2 := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  induction n generalizing X with
  | zero =>
    simp [Finset.univ_unique]
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n + 1) ↦ Fin m)
    have hbij : ∑ j : Fin (n + 1) → Fin m, ‖X + ∑ i : Fin (n + 1), ψ i (j i)‖ ^ 2 =
        ∑ p : Fin m × (Fin n → Fin m),
          ‖(X + ψ 0 p.1) + ∑ i : Fin n, ψ i.succ (p.2 i)‖ ^ 2 := by
      refine Fintype.sum_equiv e.symm _ _ fun j ↦ ?_
      have hj : Fin.cons (e.symm j).1 (e.symm j).2 = j := e.apply_symm_apply j
      conv_lhs => rw [← hj]
      rw [Fin.sum_univ_succ, add_assoc]
      simp
    have hinner : ∀ u : Fin m,
        ((m : ℝ) ^ n)⁻¹ * ∑ j' : Fin n → Fin m,
          ‖(X + ψ 0 u) + ∑ i : Fin n, ψ i.succ (j' i)‖ ^ 2 =
        ‖X + ψ 0 u‖ ^ 2 + ∑ i : Fin n, (m : ℝ)⁻¹ * ∑ v : Fin m, ‖ψ i.succ v‖ ^ 2 :=
      fun u ↦ ih (X + ψ 0 u) (fun i ↦ ψ i.succ) (fun i ↦ hzero i.succ)
    have hpull : ((m : ℝ) ^ n)⁻¹ *
        ∑ u : Fin m, ∑ j' : Fin n → Fin m,
          ‖(X + ψ 0 u) + ∑ i : Fin n, ψ i.succ (j' i)‖ ^ 2 =
        ∑ u : Fin m, (‖X + ψ 0 u‖ ^ 2 +
          ∑ i : Fin n, (m : ℝ)⁻¹ * ∑ v : Fin m, ‖ψ i.succ v‖ ^ 2) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ ↦ hinner u
    have hone : (m : ℝ)⁻¹ * ∑ u : Fin m, ‖X + ψ 0 u‖ ^ 2 =
        ‖X‖ ^ 2 + (m : ℝ)⁻¹ * ∑ u : Fin m, ‖ψ 0 u‖ ^ 2 := by
      have hexp : ∑ u : Fin m, ‖X + ψ 0 u‖ ^ 2 =
          (m : ℝ) * ‖X‖ ^ 2 + 2 * ⟪X, ∑ u : Fin m, ψ 0 u⟫_ℝ + ∑ u : Fin m, ‖ψ 0 u‖ ^ 2 := by
        calc ∑ u : Fin m, ‖X + ψ 0 u‖ ^ 2
            = ∑ u : Fin m, (‖X‖ ^ 2 + 2 * ⟪X, ψ 0 u⟫_ℝ + ‖ψ 0 u‖ ^ 2) :=
              Finset.sum_congr rfl fun u _ ↦ norm_add_sq_real X (ψ 0 u)
          _ = (m : ℝ) * ‖X‖ ^ 2 + 2 * ⟪X, ∑ u : Fin m, ψ 0 u⟫_ℝ + ∑ u : Fin m, ‖ψ 0 u‖ ^ 2 := by
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← inner_sum]
      rw [hexp, hzero 0, inner_zero_right, mul_zero, add_zero, mul_add,
        inv_mul_cancel_left₀ hm_ne]
    have hcoeff : ((m : ℝ) ^ (n + 1))⁻¹ *
        ∑ u : Fin m, ∑ j' : Fin n → Fin m,
          ‖(X + ψ 0 u) + ∑ i : Fin n, ψ i.succ (j' i)‖ ^ 2 =
        (m : ℝ)⁻¹ * (((m : ℝ) ^ n)⁻¹ *
          ∑ u : Fin m, ∑ j' : Fin n → Fin m,
            ‖(X + ψ 0 u) + ∑ i : Fin n, ψ i.succ (j' i)‖ ^ 2) := by
      rw [pow_succ, mul_inv]
      ring
    rw [hbij, Fintype.sum_prod_type]
    dsimp only
    rw [hcoeff, hpull, Finset.sum_add_distrib, mul_add, hone,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      inv_mul_cancel_left₀ hm_ne, Fin.sum_univ_succ]
    ring

/-! ### Lemma 3: Finite-population variance without replacement -/

/-- Uniform probability mass function on `B`-element subsets `S.powersetCard B` for `B ≤ #S`. -/
def uniformPowersetCardPMF {α : Type*} (S : Finset α) (B : ℕ) (hBS : B ≤ #S) :
    PMF { Ω : Finset α // Ω ∈ S.powersetCard B } :=
  PMF.ofFintype (fun _ ↦ (Nat.choose #S B : ℝ≥0∞)⁻¹) <| by
    have h0 : (Nat.choose #S B : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hBS).ne'
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, Finset.card_powersetCard,
      nsmul_eq_mul, ENNReal.mul_inv_cancel h0 (ENNReal.natCast_ne_top _)]

@[simp]
theorem uniformPowersetCardPMF_apply {α : Type*} (S : Finset α) (B : ℕ)
    (hBS : B ≤ #S) (Ω : { Ω : Finset α // Ω ∈ S.powersetCard B }) :
    uniformPowersetCardPMF S B hBS Ω = (Nat.choose #S B : ℝ≥0∞)⁻¹ := by rfl

/-- Finite-population variance on an arbitrary finite set `S` with `2 ≤ #S` and `1 ≤ B ≤ #S`. -/
theorem finite_population_variance_finset {d : ℕ} {α : Type*} [Countable α]
    {S : Finset α} {B : ℕ} (hB1 : 1 ≤ B) (hBS : B ≤ #S) (hS2 : 2 ≤ #S)
    (v : α → EuclideanSpace ℝ (Fin d)) :
    ∫ Ω, ‖(B : ℝ)⁻¹ • (∑ i ∈ Ω.1, v i) - (#S : ℝ)⁻¹ • ∑ i ∈ S, v i‖ ^ 2
        ∂(uniformPowersetCardPMF S B hBS).toMeasure =
      (((#S : ℝ) - (B : ℝ)) / ((B : ℝ) * (#S : ℝ) * ((#S : ℝ) - 1))) *
        ∑ i ∈ S, ‖v i - (#S : ℝ)⁻¹ • ∑ j ∈ S, v j‖ ^ 2 := by
  classical
  rw [PMF.integral_eq_sum]
  simp only [uniformPowersetCardPMF_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    smul_eq_mul, ← Finset.mul_sum]
  have hcoe : (∑ Ω : { Ω : Finset α // Ω ∈ S.powersetCard B },
        ‖(B : ℝ)⁻¹ • (∑ i ∈ Ω.1, v i) - (#S : ℝ)⁻¹ • ∑ i ∈ S, v i‖ ^ 2) =
      ∑ Ω ∈ S.powersetCard B, ‖miniBatchAvg v Ω - miniBatchAvg v S‖ ^ 2 := by
    rw [Finset.sum_coe_sort (S.powersetCard B)
      (fun Ω ↦ ‖(B : ℝ)⁻¹ • (∑ i ∈ Ω, v i) - (#S : ℝ)⁻¹ • ∑ i ∈ S, v i‖ ^ 2)]
    exact Finset.sum_congr rfl fun Ω hΩ ↦ by
      rw [miniBatchAvg_def, miniBatchAvg_def, (Finset.mem_powersetCard.mp hΩ).2]
  rw [hcoe, inv_choose_mul_sum_powersetCard_norm_miniBatchAvg_sub_sq_eq hB1 hBS hS2 v]
  simp only [miniBatchAvg_def]
  have hB_ne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hS_ne : (#S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hS1_ne : (#S : ℝ) - 1 ≠ 0 := by linarith [show (2 : ℝ) ≤ (#S : ℝ) by exact_mod_cast hS2]
  field_simp [hB_ne, hS_ne, hS1_ne]

/-- Degenerate singleton case `#S = 1`, `B = 1` of finite-population variance. -/
theorem finite_population_variance_finset_one {d : ℕ} {α : Type*} [Countable α]
    {S : Finset α} (hS1 : #S = 1) (v : α → EuclideanSpace ℝ (Fin d)) :
    ∫ Ω, ‖(1 : ℝ)⁻¹ • (∑ i ∈ Ω.1, v i) - (#S : ℝ)⁻¹ • ∑ i ∈ S, v i‖ ^ 2
        ∂(uniformPowersetCardPMF S 1 (by omega)).toMeasure = 0 := by
  classical
  rw [PMF.integral_eq_sum]
  refine Finset.sum_eq_zero fun Ω _ ↦ ?_
  have hΩS : Ω.1 = S := Finset.eq_of_subset_of_card_le (Finset.mem_powersetCard.mp Ω.2).1
    (by rw [hS1, (Finset.mem_powersetCard.mp Ω.2).2])
  simp [hΩS, hS1]

/-- Finite-population variance over `Fin N` (`N ≥ 2`, `1 ≤ B ≤ N`). -/
theorem finite_population_variance {d N B : ℕ} (hB1 : 1 ≤ B) (hBN : B ≤ N) (hN2 : 2 ≤ N)
    (v : Fin N → EuclideanSpace ℝ (Fin d)) :
    ∫ Ω, ‖(B : ℝ)⁻¹ • (∑ i ∈ Ω.1, v i) - (N : ℝ)⁻¹ • ∑ i : Fin N, v i‖ ^ 2
        ∂(uniformPowersetCardPMF (Finset.univ : Finset (Fin N)) B
          (by simpa [Fintype.card_fin] using hBN)).toMeasure =
      (((N : ℝ) - (B : ℝ)) / ((B : ℝ) * (N : ℝ) * ((N : ℝ) - 1))) *
        ∑ i : Fin N, ‖v i - (N : ℝ)⁻¹ • ∑ j : Fin N, v j‖ ^ 2 := by
  simpa [Finset.card_univ, Fintype.card_fin] using
    finite_population_variance_finset (S := (Finset.univ : Finset (Fin N)))
      hB1 (by simpa [Fintype.card_fin] using hBN) (by simpa [Fintype.card_fin] using hN2) v

/-- Degenerate `N = B = 1` case of finite-population variance over `Fin 1`. -/
theorem finite_population_variance_one {d : ℕ} (v : Fin 1 → EuclideanSpace ℝ (Fin d)) :
    ∫ Ω, ‖(1 : ℝ)⁻¹ • (∑ i ∈ Ω.1, v i) - (1 : ℝ)⁻¹ • ∑ i : Fin 1, v i‖ ^ 2
        ∂(uniformPowersetCardPMF (Finset.univ : Finset (Fin 1)) 1 (by simp)).toMeasure = 0 := by
  simpa using finite_population_variance_finset_one (S := (Finset.univ : Finset (Fin 1)))
    (by simp) v

/-! ### Lemma 4: Uniformity of anchored subset sampling -/

/-- Uniform probability mass function on `AnchoredSubset N B` (`i ~ U([N])` and
`Ω ~ U(powersetCard (B - 1) ([N] \ {i}))`). -/
def anchoredSubsetPMF {N B : ℕ} (hN : 0 < N) (hB1 : 1 ≤ B) (hBN : B ≤ N) :
    PMF (AnchoredSubset N B) :=
  PMF.ofFintype (fun _ ↦ ((N * Nat.choose (N - 1) (B - 1) : ℕ) : ℝ≥0∞)⁻¹) <| by
    have h0 : ((N * Nat.choose (N - 1) (B - 1) : ℕ) : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.mpr (mul_pos hN (Nat.choose_pos (by omega))).ne'
    rw [Finset.sum_const, Finset.card_univ, card_anchoredSubset, nsmul_eq_mul,
      ENNReal.mul_inv_cancel h0 (ENNReal.natCast_ne_top _)]

@[simp]
theorem anchoredSubsetPMF_apply {N B : ℕ} (hN : 0 < N) (hB1 : 1 ≤ B) (hBN : B ≤ N)
    (u : AnchoredSubset N B) :
    anchoredSubsetPMF hN hB1 hBN u = ((N * Nat.choose (N - 1) (B - 1) : ℕ) : ℝ≥0∞)⁻¹ := by rfl

private lemma choose_anchor_identity {N B : ℕ} (hB1 : 1 ≤ B) (hBN : B ≤ N) :
    N * Nat.choose (N - 1) (B - 1) = B * Nat.choose N B := by
  have h := Nat.add_one_mul_choose_eq (N - 1) (B - 1)
  rw [Nat.sub_add_cancel (hB1.trans hBN), Nat.sub_add_cancel hB1] at h
  linarith

private lemma card_filter_activeGroups_eq {N B : ℕ}
    {S : Finset (Fin N)} (hS : #S = B) :
    #(Finset.univ.filter (fun u : AnchoredSubset N B ↦ activeGroups u = S)) = B := by
  have hmem_erase : ∀ s ∈ S,
      S.erase s ∈ (Finset.univ.erase s).powersetCard (B - 1) := by
    intro s hs
    rw [Finset.mem_powersetCard]
    refine ⟨?_, by rw [Finset.card_erase_of_mem hs, hS]⟩
    intro x hx
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩
  let φ : { s : Fin N // s ∈ S } →
      { u : AnchoredSubset N B // u ∈ Finset.univ.filter (fun u ↦ activeGroups u = S) } :=
    fun s ↦ ⟨⟨(s.1, S.erase s.1), hmem_erase s.1 s.2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simp [activeGroups_apply, Finset.insert_erase s.2]⟩⟩
  have hbij : Function.Bijective φ := by
    refine ⟨fun a b hab ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
    · exact Subtype.ext (congrArg (fun v ↦ v.1.1.1) hab)
    · have huS : insert u.1.1 u.1.2 = S := by
        simpa [activeGroups_apply] using (Finset.mem_filter.mp hu).2
      have hmem : u.1.1 ∈ S := huS ▸ Finset.mem_insert_self _ _
      have hnot : u.1.1 ∉ u.1.2 := anchor_notMem_recSubset u
      have herase : S.erase u.1.1 = u.1.2 := by
        rw [← huS, Finset.erase_insert hnot]
      refine ⟨⟨u.1.1, hmem⟩, Subtype.ext (Subtype.ext (Prod.ext rfl herase))⟩
  have hcard := Fintype.card_of_bijective hbij
  rw [Fintype.card_coe, Fintype.card_coe, hS] at hcard
  exact hcard.symm

private lemma choose_compl_identity {N B : ℕ} (hN : 0 < N) (hBN : B < N) :
    (N : ℝ) * (Nat.choose (N - 1) B : ℝ) =
      ((N : ℝ) - (B : ℝ)) * (Nat.choose N B : ℝ) := by
  have hid : N * Nat.choose (N - 1) B = (N - B) * Nat.choose N B := by
    have hsym1 : Nat.choose (N - 1) B = Nat.choose (N - 1) (N - B - 1) := by
      rw [← Nat.choose_symm (by omega)]
      congr 1; omega
    have hsym2 : Nat.choose N B = Nat.choose N (N - B) := (Nat.choose_symm hBN.le).symm
    rw [hsym1, hsym2]
    have h := Nat.add_one_mul_choose_eq (N - 1) (N - B - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ N), Nat.sub_add_cancel (by omega : 1 ≤ N - B)] at h
    linarith
  have hcast : ((N * Nat.choose (N - 1) B : ℕ) : ℝ) =
      (((N - B) * Nat.choose N B : ℕ) : ℝ) := by exact_mod_cast hid
  push_cast [Nat.cast_sub hBN.le] at hcast
  exact hcast

/-- For any `B`-element subset `S ⊆ [N]`, the probability that `activeGroups u = S` under
`anchoredSubsetPMF` equals `(Nat.choose N B)⁻¹`. -/
theorem anchored_subset_uniform {N B : ℕ} (hN : 0 < N) (hB1 : 1 ≤ B) (hBN : B ≤ N)
    {S : Finset (Fin N)} (hS : #S = B) :
    (anchoredSubsetPMF hN hB1 hBN).toMeasure.real {u | activeGroups u = S} =
      (Nat.choose N B : ℝ)⁻¹ := by
  rw [Measure.real, PMF.toMeasure_apply_fintype]
  have hfilt : (∑ x : AnchoredSubset N B,
        ({u : AnchoredSubset N B | activeGroups u = S}).indicator
          (anchoredSubsetPMF hN hB1 hBN) x) =
      ∑ x ∈ Finset.univ.filter (fun u : AnchoredSubset N B ↦ activeGroups u = S),
        ((N * Nat.choose (N - 1) (B - 1) : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases hu : activeGroups u = S
    · rw [Set.indicator_of_mem hu, anchoredSubsetPMF_apply,
        ite_eq_left_iff.mpr fun h ↦ (h hu).elim]
    · rw [Set.indicator_of_notMem hu, ite_eq_right_iff.mpr fun h ↦ (hu h).elim]
  rw [hfilt, Finset.sum_const, card_filter_activeGroups_eq hS, nsmul_eq_mul,
    choose_anchor_identity hB1 hBN, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_mul, mul_inv,
    mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (by omega))]

/-- Sum of any set-indexed vector functional `φ (activeGroups u)` over `AnchoredSubset N B`
equals `B` times the sum over `(Finset.univ : Finset (Fin N)).powersetCard B`. -/
theorem sum_anchoredSubset_activeGroups {N B : ℕ} (hB1 : 1 ≤ B) {E : Type*} [AddCommMonoid E]
    (φ : Finset (Fin N) → E) :
    ∑ u : AnchoredSubset N B, φ (activeGroups u) =
      ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard B, B • φ S := by
  have hmaps : ∀ u ∈ (Finset.univ : Finset (AnchoredSubset N B)),
      activeGroups u ∈ (Finset.univ : Finset (Fin N)).powersetCard B :=
    fun u _ ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, card_activeGroups hB1 u⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hcongr : (∑ u ∈ Finset.univ.filter (fun u : AnchoredSubset N B ↦ activeGroups u = S),
        φ (activeGroups u)) =
      ∑ _u ∈ Finset.univ.filter (fun u : AnchoredSubset N B ↦ activeGroups u = S), φ S :=
    Finset.sum_congr rfl fun u hu ↦ by rw [(Finset.mem_filter.mp hu).2]
  rw [hcongr, Finset.sum_const, card_filter_activeGroups_eq (Finset.mem_powersetCard.mp hS).2]

/-- Exclusion probability `P(k ∉ activeGroups u) = (N - B) / N` for any `k ∈ [N]` when `B < N`. -/
theorem anchored_subset_prob_notMem {N B : ℕ} (hN : 0 < N) (hB1 : 1 ≤ B) (hBN : B < N)
    (k : Fin N) :
    (anchoredSubsetPMF hN hB1 hBN.le).toMeasure.real {u | k ∉ activeGroups u} =
      ((N : ℝ) - (B : ℝ)) / (N : ℝ) := by
  have hdecomp : {u : AnchoredSubset N B | k ∉ activeGroups u} =
      ⋃ S ∈ (Finset.univ.erase k).powersetCard B, {u | activeGroups u = S} := by
    ext u
    simp only [Set.mem_ofPred, Set.mem_iUnion, Finset.mem_powersetCard]
    refine ⟨fun hk ↦ ⟨activeGroups u, ⟨?_, card_activeGroups hB1 u⟩, rfl⟩, ?_⟩
    · intro x hx
      exact Finset.mem_erase.mpr ⟨fun hxk ↦ hk (hxk ▸ hx), Finset.mem_univ x⟩
    · rintro ⟨S, ⟨hSub, _⟩, rfl⟩ hk
      exact (Finset.mem_erase.mp (hSub hk)).1 rfl
  have hdisj : Set.PairwiseDisjoint
      ↑((Finset.univ.erase k).powersetCard B)
      (fun S : Finset (Fin N) ↦ {u : AnchoredSubset N B | activeGroups u = S}) := by
    intro S₁ _ S₂ _ hne
    exact Set.disjoint_left.mpr fun u hu1 hu2 ↦ hne (hu1.symm.trans hu2)
  rw [hdecomp, measureReal_biUnion_finset hdisj (fun _ _ ↦ MeasurableSet.of_discrete)]
  have hterm : ∀ S ∈ (Finset.univ.erase k).powersetCard B,
      (anchoredSubsetPMF hN hB1 hBN.le).toMeasure.real {u | activeGroups u = S} =
        (Nat.choose N B : ℝ)⁻¹ :=
    fun S hS ↦ anchored_subset_uniform hN hB1 hBN.le (Finset.mem_powersetCard.mp hS).2
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hidR := choose_compl_identity hN hBN
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hch_ne : (Nat.choose N B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hBN.le).ne'
  field_simp [hN_ne, hch_ne]; linarith

/-- Conditional uniformity of `activeGroups u` over `(Finset.univ.erase k).powersetCard B`
given `{u | k ∉ activeGroups u}` when `B < N`. -/
theorem anchored_subset_cond_uniform {N B : ℕ} (hN : 0 < N) (hB1 : 1 ≤ B) (hBN : B < N)
    (k : Fin N) {S : Finset (Fin N)} (hS : S ∈ (Finset.univ.erase k).powersetCard B) :
    (anchoredSubsetPMF hN hB1 hBN.le).toMeasure.real
        ({u | activeGroups u = S} ∩ {u | k ∉ activeGroups u}) /
      (anchoredSubsetPMF hN hB1 hBN.le).toMeasure.real {u | k ∉ activeGroups u} =
      (Nat.choose (N - 1) B : ℝ)⁻¹ := by
  have hkS : k ∉ S := fun hk ↦ (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hS).1 hk)).1 rfl
  have hinter : {u : AnchoredSubset N B | activeGroups u = S} ∩ {u | k ∉ activeGroups u} =
      {u | activeGroups u = S} :=
    Set.inter_eq_left.mpr fun u (hu : activeGroups u = S) ↦ by rw [Set.mem_ofPred_eq, hu]; exact hkS
  rw [hinter, anchored_subset_uniform hN hB1 hBN.le (Finset.mem_powersetCard.mp hS).2,
    anchored_subset_prob_notMem hN hB1 hBN k]
  have hidR := choose_compl_identity hN hBN
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hNB_ne : (N : ℝ) - (B : ℝ) ≠ 0 := by
    linarith [show (B : ℝ) < (N : ℝ) by exact_mod_cast hBN]
  have hch_ne : (Nat.choose N B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hBN.le).ne'
  have hch1_ne : (Nat.choose (N - 1) B : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  field_simp [hN_ne, hNB_ne, hch_ne, hch1_ne]; linarith

/-- Sum of `if k ∉ activeGroups u then φ (activeGroups u) else 0` over `AnchoredSubset N B`
reduces to `B` times the sum over `(Finset.univ.erase k).powersetCard B`. -/
theorem sum_anchoredSubset_notMem_activeGroups {N B : ℕ} (hB1 : 1 ≤ B) (k : Fin N)
    {E : Type*} [AddCommMonoid E] (φ : Finset (Fin N) → E) :
    ∑ u : AnchoredSubset N B, (if k ∉ activeGroups u then φ (activeGroups u) else 0) =
      ∑ S ∈ (Finset.univ.erase k).powersetCard B, B • φ S := by
  rw [sum_anchoredSubset_activeGroups hB1 (fun S ↦ if k ∉ S then φ S else 0)]
  have hfilt : ((Finset.univ : Finset (Fin N)).powersetCard B).filter (fun S ↦ k ∉ S) =
      (Finset.univ.erase k).powersetCard B := by
    ext S; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    exact ⟨fun ⟨hcard, hk⟩ ↦ ⟨fun x hx ↦ Finset.mem_erase.mpr
      ⟨fun hxk ↦ hk (hxk ▸ hx), Finset.mem_univ x⟩, hcard⟩,
      fun ⟨hsub, hcard⟩ ↦ ⟨hcard, fun hk ↦ (Finset.mem_erase.mp (hsub hk)).1 rfl⟩⟩
  rw [← hfilt, Finset.sum_filter]
  exact Finset.sum_congr rfl fun S _ ↦ by by_cases hk : k ∉ S <;> simp [hk]

/-! ### Lemma 5: Young-type bounds -/

/-- Polarized Young cross-term bound: for any `u, v ∈ ℝ^d` and `α > 0`,
`-(2 * ⟪u, v⟫_ℝ) ≤ (1 / α) * ‖u‖ ^ 2 + α * ‖v‖ ^ 2`. -/
theorem young_cross_term {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) {α : ℝ} (hα : 0 < α) :
    -(2 * ⟪u, v⟫_ℝ) ≤ (1 / α) * ‖u‖ ^ 2 + α * ‖v‖ ^ 2 := by
  have hsq : 0 ≤ ‖(Real.sqrt α)⁻¹ • u + Real.sqrt α • v‖ ^ 2 := sq_nonneg _
  have hspos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hspos.le),
    Real.norm_of_nonneg hspos.le, real_inner_smul_left, real_inner_smul_right,
    mul_pow, mul_pow, inv_pow, Real.sq_sqrt hα.le] at hsq
  have hcancel : 2 * ((Real.sqrt α)⁻¹ * (Real.sqrt α * ⟪u, v⟫_ℝ)) = 2 * ⟪u, v⟫_ℝ := by
    rw [← mul_assoc (Real.sqrt α)⁻¹, inv_mul_cancel₀ hspos.ne', one_mul]
  rw [hcancel, ← one_div] at hsq; linarith

/-- Two-vector Young squared-norm bound: for any `u, v ∈ ℝ^d` and `α > 0`,
`‖u + v‖ ^ 2 ≤ (1 + α) * ‖u‖ ^ 2 + (1 + 1 / α) * ‖v‖ ^ 2`. -/
theorem young_two_vector {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) {α : ℝ} (hα : 0 < α) :
    ‖u + v‖ ^ 2 ≤ (1 + α) * ‖u‖ ^ 2 + (1 + 1 / α) * ‖v‖ ^ 2 := by
  have hcross := young_cross_term (-u) v (inv_pos.mpr hα)
  rw [inner_neg_left, norm_neg, one_div, inv_inv, ← one_div] at hcross
  rw [norm_add_sq_real]; linarith

/-- Symmetric two-vector squared-norm bound `‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2`. -/
theorem norm_add_sq_le_two {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  linarith [young_two_vector u v zero_lt_one]

/-! ### Lemma 6: Quadratic stepsize bound -/

/-- Quadratic stepsize inequality: if `0 ≤ a`, `0 < b`, and `0 ≤ γ ≤ 1 / (√a + b)`, then
`a * γ ^ 2 + b * γ ≤ 1`. -/
theorem quadratic_step_bound {a b γ : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hγ0 : 0 ≤ γ)
    (hγ : γ ≤ 1 / (Real.sqrt a + b)) :
    a * γ ^ 2 + b * γ ≤ 1 := by
  have hmul : γ * (Real.sqrt a + b) ≤ 1 :=
    (le_div_iff₀ (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg a) hb)).mp hγ
  have h1 : γ * Real.sqrt a ≤ 1 := by
    linarith [mul_nonneg hγ0 hb.le, show γ * Real.sqrt a + γ * b = γ * (Real.sqrt a + b) by ring]
  calc a * γ ^ 2 + b * γ
      = (γ * Real.sqrt a) * (γ * Real.sqrt a) + b * γ := by
        conv_lhs => rw [← Real.sq_sqrt ha]
        ring
    _ ≤ 1 * (γ * Real.sqrt a) + b * γ := by nlinarith [mul_nonneg hγ0 (Real.sqrt_nonneg a), h1]
    _ = γ * (Real.sqrt a + b) := by ring
    _ ≤ 1 := hmul

/-- Factor-of-2 tightness sandwich for `1 / (√a + b)` when `0 < a` and `0 < b`. -/
theorem quadratic_step_tight {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    1 / (Real.sqrt a + b) ≤ min (1 / Real.sqrt a) (1 / b) ∧
      min (1 / Real.sqrt a) (1 / b) ≤ 2 / (Real.sqrt a + b) := by
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hsum : 0 < Real.sqrt a + b := add_pos hsa hb
  refine ⟨le_min (one_div_le_one_div_of_le hsa (by linarith))
    (one_div_le_one_div_of_le hb (by linarith)), ?_⟩
  rcases le_total (Real.sqrt a) b with hab | hba
  · exact (min_le_right _ _).trans <| by
      rw [show (1 : ℝ) / b = 2 / (2 * b) by field_simp [hb.ne']]
      exact div_le_div_of_nonneg_left (by norm_num) hsum (by linarith)
  · exact (min_le_left _ _).trans <| by
      rw [show (1 : ℝ) / Real.sqrt a = 2 / (2 * Real.sqrt a) by field_simp [hsa.ne']]
      exact div_le_div_of_nonneg_left (by norm_num) hsum (by linarith)

/-! ### Lemma 7: Generic Polyak–Łojasiewicz linear-convergence recursion -/

/-- General Polyak–Łojasiewicz contraction recursion on an arbitrary probability space `(Ω, P)`:
if `IsAvgPL fij μ`, `0 ≤ Ψ t`, `0 ≤ C`, `0 < γ < 1 / μ`, and
`E[f(x^{t+1})] + γ Ψ^{t+1} ≤ E[f(x^t)] - (γ / 2) E[‖∇f(x^t)‖ ^ 2] + (1 - γ μ) γ Ψ^t + γ C`
for all `t`, then
`E[f(x^T) - f*] ≤ (1 - γ μ) ^ T * (E[f(x^0) - f*] + γ Ψ^0) + C / μ`. -/
theorem good_recursion_pl_general {d n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {μ C γ : ℝ} (hPL : IsAvgPL fij μ) {Ψ : ℕ → ℝ} (hΨ : ∀ t, 0 ≤ Ψ t) (hC : 0 ≤ C)
    (hγ0 : 0 < γ) (hγμ : γ < 1 / μ) {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hf_int : ∀ t, Integrable (fun ω ↦ avgObj fij (x t ω)) P)
    (hg_int : ∀ t, Integrable (fun ω ↦ ‖gradient (avgObj fij) (x t ω)‖ ^ 2) P)
    (hrec : ∀ t, (∫ ω, avgObj fij (x (t + 1) ω) ∂P) + γ * Ψ (t + 1) ≤
      (∫ ω, avgObj fij (x t ω) ∂P) - (γ / 2) * (∫ ω, ‖gradient (avgObj fij) (x t ω)‖ ^ 2 ∂P) +
        (1 - γ * μ) * γ * Ψ t + γ * C)
    (T : ℕ) :
    ∫ ω, (avgObj fij (x T ω) - ⨅ y, avgObj fij y) ∂P ≤
      (1 - γ * μ) ^ T *
        ((∫ ω, (avgObj fij (x 0 ω) - ⨅ y, avgObj fij y) ∂P) + γ * Ψ 0) + C / μ := by
  obtain ⟨_, hμ, hPL_ineq⟩ := isAvgPL_iff.mp hPL
  set fstar : ℝ := ⨅ y, avgObj fij y
  set G : ℕ → ℝ := fun t ↦ ∫ ω, (avgObj fij (x t ω) - fstar) ∂P
  have h1γμ : 0 < 1 - γ * μ := by linarith [(lt_div_iff₀ hμ).mp hγμ]
  have hgap_eq : ∀ t, G t = (∫ ω, avgObj fij (x t ω) ∂P) - fstar := fun t ↦ by
    dsimp only [G]; rw [integral_sub (hf_int t) (integrable_const fstar), integral_const]; simp
  have hstep : ∀ t, G (t + 1) + γ * Ψ (t + 1) ≤ (1 - γ * μ) * (G t + γ * Ψ t) + γ * C := by
    intro t
    have hpl_int : 2 * μ * G t ≤ ∫ ω, ‖gradient (avgObj fij) (x t ω)‖ ^ 2 ∂P := by
      dsimp only [G]; rw [← integral_const_mul]
      exact integral_mono ((hf_int t).sub (integrable_const fstar) |>.const_mul (2 * μ))
        (hg_int t) (fun ω ↦ hPL_ineq (x t ω))
    have hr := hrec t
    rw [hgap_eq t] at hpl_int; rw [hgap_eq (t + 1), hgap_eq t]; nlinarith [hγ0]
  have hunroll : ∀ K : ℕ, G K + γ * Ψ K ≤
      (1 - γ * μ) ^ K * (G 0 + γ * Ψ 0) + γ * C * ∑ k ∈ Finset.range K, (1 - γ * μ) ^ k := by
    intro K; induction K with
    | zero => simp
    | succ K ih =>
      have hgeom_step : (1 - γ * μ) * ∑ k ∈ Finset.range K, (1 - γ * μ) ^ k + 1 =
          ∑ k ∈ Finset.range (K + 1), (1 - γ * μ) ^ k := by
        rw [Finset.sum_range_succ', Finset.mul_sum, pow_zero]; congr 1
        exact Finset.sum_congr rfl fun k _ ↦ (pow_succ' (1 - γ * μ) k).symm
      calc G (K + 1) + γ * Ψ (K + 1)
          ≤ (1 - γ * μ) * (G K + γ * Ψ K) + γ * C := hstep K
        _ ≤ (1 - γ * μ) * ((1 - γ * μ) ^ K * (G 0 + γ * Ψ 0) +
              γ * C * ∑ k ∈ Finset.range K, (1 - γ * μ) ^ k) + γ * C :=
            add_le_add_left (mul_le_mul_of_nonneg_left ih h1γμ.le) (γ * C)
        _ = (1 - γ * μ) ^ (K + 1) * (G 0 + γ * Ψ 0) +
              γ * C * ((1 - γ * μ) * ∑ k ∈ Finset.range K, (1 - γ * μ) ^ k + 1) := by ring
        _ = (1 - γ * μ) ^ (K + 1) * (G 0 + γ * Ψ 0) +
              γ * C * ∑ k ∈ Finset.range (K + 1), (1 - γ * μ) ^ k := by rw [hgeom_step]
  have hgeom : γ * C * ∑ k ∈ Finset.range T, (1 - γ * μ) ^ k ≤ C / μ := by
    rw [geom_sum_eq (by nlinarith [hγ0, hμ])]
    have hpow_pos : 0 ≤ (1 - γ * μ) ^ T := pow_nonneg h1γμ.le T
    have hfrac : ((1 - γ * μ) ^ T - 1) / ((1 - γ * μ) - 1) =
        (1 - (1 - γ * μ) ^ T) / (γ * μ) := by
      have hden_ne : γ * μ ≠ 0 := mul_ne_zero hγ0.ne' hμ.ne'
      have hden2_ne : (1 - γ * μ) - 1 ≠ 0 := by nlinarith [hγ0, hμ]
      field_simp [hden_ne, hden2_ne]; ring
    rw [hfrac]
    calc γ * C * ((1 - (1 - γ * μ) ^ T) / (γ * μ))
        ≤ γ * C * (1 / (γ * μ)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) (mul_pos hγ0 hμ).le)
            (mul_nonneg hγ0.le hC)
      _ = C / μ := by field_simp [hγ0.ne', hμ.ne']
  linarith [hunroll T, mul_nonneg hγ0.le (hΨ T)]

/-- Deterministic-start specialization of Lemma 7 (`x 0 ω = x₀` for all `ω`). -/
theorem good_recursion_pl {d n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {μ C γ : ℝ} (hPL : IsAvgPL fij μ) {Ψ : ℕ → ℝ} (hΨ : ∀ t, 0 ≤ Ψ t) (hC : 0 ≤ C)
    (hγ0 : 0 < γ) (hγμ : γ < 1 / μ) {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx0 : ∀ ω, x 0 ω = x₀)
    (hf_int : ∀ t, Integrable (fun ω ↦ avgObj fij (x t ω)) P)
    (hg_int : ∀ t, Integrable (fun ω ↦ ‖gradient (avgObj fij) (x t ω)‖ ^ 2) P)
    (hrec : ∀ t, (∫ ω, avgObj fij (x (t + 1) ω) ∂P) + γ * Ψ (t + 1) ≤
      (∫ ω, avgObj fij (x t ω) ∂P) - (γ / 2) * (∫ ω, ‖gradient (avgObj fij) (x t ω)‖ ^ 2 ∂P) +
        (1 - γ * μ) * γ * Ψ t + γ * C)
    (T : ℕ) :
    ∫ ω, (avgObj fij (x T ω) - ⨅ y, avgObj fij y) ∂P ≤
      (1 - γ * μ) ^ T * ((avgObj fij x₀ - ⨅ y, avgObj fij y) + γ * Ψ 0) + C / μ := by
  have h := good_recursion_pl_general hPL hΨ hC hγ0 hγμ hf_int hg_int hrec T
  have h0 : ∫ ω, (avgObj fij (x 0 ω) - ⨅ y, avgObj fij y) ∂P =
      avgObj fij x₀ - ⨅ y, avgObj fij y := by simp_rw [hx0, integral_const]; simp
  rwa [h0] at h

end Papers.arxiv_2606_15832
