module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuyuan Wang, Donglin Han, "A Replica
   Exchange Markov Chain Monte Carlo Method for Disconnected Implicit Manifolds via Tubular
   Relaxation", arXiv:2604.22055 (v1), https://arxiv.org/abs/2604.22055. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Papers.arxiv_2604_22055.LaplaceAsymptotics

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Tubular Convergence and Gram Approximation Error (`arXiv:2604.22055v1`)

Formalizes the small-temperature (`ε → 0⁺`) convergence and Gram approximation error estimates
in Section 4.2 and Section 4.3 of `arXiv:2604.22055v1`, building on `LaplaceAsymptotics`:

- `Papers.arxiv_2604_22055.tubular_convergence_second_moment`,
  `Papers.arxiv_2604_22055.tubular_convergence_exterior_tail`: repaired Theorem 4.2(i)
  (`𝔼_{π_ε}[‖v_x‖²] ≤ C ε` inside any reach-bounded tube and exponential exterior tail decay),
  without requiring compactness of `M` (`_of_isCompact` wrappers provided).
- `Papers.arxiv_2604_22055.tubular_convergence_weak`,
  `Papers.arxiv_2604_22055.tubular_convergence_weak_probMeasure`,
  `Papers.arxiv_2604_22055.tubular_convergence_weak_targetMeasure_of_det_const`: repaired
  Theorem 4.2(ii) (`π_ε ⇒ μ̃`, and `π_ε ⇒ μ` when `det G` is constant on `M`), valid for
  non-compact manifolds under `AmbientHessianAssumptions` and `TubularSurfaceAssumptions`.
- `Papers.arxiv_2604_22055.gram_approximation_expected_error`: repaired Theorem 4.3(ii) (`O(√ε)`
  expected Jacobian approximation error under `Π`), valid for non-compact manifolds under
  `AmbientHessianAssumptions` and `TubularSurfaceAssumptions`.
- `Papers.arxiv_2604_22055.unnormProdDensity`,
  `Papers.arxiv_2604_22055.gram_approximation_weighted_error`,
  `Papers.arxiv_2604_22055.exists_uniform_sqrt_tube_mass_lower_bound`: weighted acceptance error
  bound and uniform `√ε`-tube mass and acceptance lower bounds used in replica-exchange analysis.

## Source correspondence

- `Journal_of_Computational_and_Graphical_Statistics_template.tex`
  (`arXiv:2604.22055v1`), and Section 4.3–4.4 estimates.

## Formalization Notes

See `README.md#formalization-notes` for non-compact surface integrability, exterior coercivity,
`(det G)⁻¹/²` weak limit correction, and admissible-radius admissibility conditions in Theorems 4.2
and 4.3(ii).
-/

public section

namespace Papers.arxiv_2604_22055

open Filter Function MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction ContDiff ENNReal InnerProductSpace Pointwise

section TubularConvergenceMain

variable {n m : ℕ}

/-- Exponential tail decay of `relaxedMeasure V ξ ε` outside any tubular neighborhood
`tubularDomain (implicitManifold ξ) r` (`r > 0`) under exterior coercivity (valid for
non-compact manifolds under `AmbientHessianAssumptions ξ` and `TubularSurfaceAssumptions V ξ`). -/
theorem tubular_convergence_exterior_tail
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hamb : AmbientHessianAssumptions ξ)
    (hM : (implicitManifold ξ).Nonempty) (hV : PotentialAssumptions V)
    (hsurf : TubularSurfaceAssumptions V ξ) (hcoer : ExteriorCoercive ξ)
    {r : ℝ} (hr : 0 < r) :
    ∃ ε₀ α C : ℝ, 0 < ε₀ ∧ 0 < α ∧ 0 < C ∧
      ∀ ε ∈ Ioc 0 ε₀,
        (relaxedMeasure V ξ ε).real (tubularDomain (implicitManifold ξ) r)ᶜ ≤
          C * Real.exp (-α / ε) := by
  obtain ⟨α₀, hα₀, hα₀_bd⟩ := (exteriorCoercive_def ξ).mp hcoer r hr
  obtain ⟨ε₀, c₁, _, hε₀, hc₁, _, hZ_bd⟩ :=
    relaxedNormalizer_bounds hξ hamb hM hV hsurf hcoer
  let T_r := tubularDomain (implicitManifold ξ) r
  have hT_meas : MeasurableSet T_r := measurableSet_tubularDomain _ _
  let K_V : ℝ := ∫ x, Real.exp (-V x) ∂volume
  have hK_V : 0 < K_V := by
    rw [integral_pos_iff_support_of_nonneg (fun _ ↦ (Real.exp_pos _).le) hV.integrable_exp]
    have hsupp : Function.support (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-V x)) = univ := by
      ext x; simp [(Real.exp_pos _).ne']
    rw [hsupp]
    exact lt_of_lt_of_le (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin n)) one_pos)
      (measure_mono (subset_univ _))
  obtain ⟨δ, hδ, hδ_bd⟩ := (nhdsGT_basis (0 : ℝ)).mem_iff.mp
    ((tendsto_exp_neg_div_rpow_nhdsGT_zero (half_pos hα₀) ((m : ℝ) / 2)).eventually
      (gt_mem_nhds zero_lt_one))
  refine ⟨min ε₀ (δ / 2), α₀ / 2, K_V / c₁, lt_min hε₀ (half_pos hδ), half_pos hα₀,
    div_pos hK_V hc₁, fun ε hε ↦ ?_⟩
  have hpow : 0 < ε ^ ((m : ℝ) / 2) := Real.rpow_pos_of_pos hε.1 _
  have hZ_lo : c₁ * ε ^ ((m : ℝ) / 2) ≤ relaxedNormalizer V ξ ε :=
    (hZ_bd ε ⟨hε.1, hε.2.trans (min_le_left _ _)⟩).1
  obtain ⟨hnorm_eq, _⟩ := relaxedNormalizer_lintegral_eq hV hξ.smooth.continuous hε.1
  have hcompl_eq : (∫⁻ x in T_rᶜ, relaxedWeight V ξ ε x ∂volume).toReal =
      ∫ x in T_rᶜ, Real.exp (-V x - ‖ξ x‖ ^ 2 / ε) ∂volume := by
    simp_rw [relaxedWeight_def]
    have hm : AEStronglyMeasurable (fun x ↦ Real.exp (-V x - ‖ξ x‖ ^ 2 / ε))
        (volume.restrict T_rᶜ) :=
      (integrableOn_exp_neg_div_of_potential hV hξ.smooth.continuous
        hε.1).integrableOn.aestronglyMeasurable
    exact (integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) hm).symm
  rw [relaxedMeasure_def, normalizedDensityMeasure_real_apply _ _ hT_meas.compl, hnorm_eq,
    hcompl_eq]
  have hnum_le := setIntegral_compl_exp_neg_div_le hV hξ.smooth.continuous hα₀_bd hε.1
  have hexp_split :
      Real.exp (-α₀ / ε) = Real.exp (-(α₀ / 2) / ε) * Real.exp (-(α₀ / 2) / ε) := by
    rw [← Real.exp_add]; congr 1; ring
  have hsmall := hδ_bd ⟨hε.1, (hε.2.trans (min_le_right _ _)).trans_lt (half_lt_self hδ)⟩
  calc (∫ x in T_rᶜ, Real.exp (-V x - ‖ξ x‖ ^ 2 / ε) ∂volume) / relaxedNormalizer V ξ ε
    _ ≤ (Real.exp (-α₀ / ε) * K_V) / (c₁ * ε ^ ((m : ℝ) / 2)) :=
        div_le_div₀ (by positivity) hnum_le (mul_pos hc₁ hpow) hZ_lo
    _ = (K_V / c₁) * (Real.exp (-(α₀ / 2) / ε) / ε ^ ((m : ℝ) / 2)) *
          Real.exp (-(α₀ / 2) / ε) := by rw [hexp_split]; ring
    _ ≤ (K_V / c₁) * 1 * Real.exp (-(α₀ / 2) / ε) := by gcongr; exact hsmall.le
    _ = (K_V / c₁) * Real.exp (-(α₀ / 2) / ε) := by ring

/-- **Repaired Theorem 4.2(i)**: under
`ConstraintAssumptions ξ`, `AmbientHessianAssumptions ξ`, nonempty `M = implicitManifold ξ`,
`PotentialAssumptions V`, `TubularSurfaceAssumptions V ξ`, and `ExteriorCoercive ξ`, for every
reach-bounded radius `τ > 0` (`ENNReal.ofReal τ ≤ federerReachEdist M`), both the in-tube squared
normal displacement expectation and the exterior tail probability are `O(ε)` as `ε → 0⁺`. -/
theorem tubular_convergence_second_moment
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hamb : AmbientHessianAssumptions ξ)
    (hM : (implicitManifold ξ).Nonempty) (hV : PotentialAssumptions V)
    (hsurf : TubularSurfaceAssumptions V ξ) (hcoer : ExteriorCoercive ξ)
    {τ : ℝ} (hτ : 0 < τ)
    (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ)) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧
      ∀ ε ∈ Ioc 0 ε₀,
        (∫ x in tubularDomain (implicitManifold ξ) τ,
          ‖tubularNormalCoord ξ x‖ ^ 2 ∂(relaxedMeasure V ξ ε)) ≤ C * ε ∧
        (relaxedMeasure V ξ ε).real (tubularDomain (implicitManifold ξ) τ)ᶜ ≤ C * ε := by
  obtain ⟨τ_dom, hτ_dom, g_dom, hg_int, hg_bd⟩ := hsurf.normal_exp_dominated
  obtain ⟨τ₀, c_g, hτ₀, hτ₀_dom, hreach₀, hc_g, hτ₀_prop⟩ :=
    exists_laplace_tube_radius hξ hamb hM (lt_min hτ hτ_dom)
  have hτ₀_le : τ₀ ≤ τ := hτ₀_dom.trans (min_le_left _ _)
  have hτ₀_dom_le : τ₀ ≤ τ_dom := hτ₀_dom.trans (min_le_right _ _)
  obtain ⟨ε_Z, c₁, _, hε_Z, hc₁, _, hZ_bd⟩ :=
    relaxedNormalizer_bounds hξ hamb hM hV hsurf hcoer
  obtain ⟨ε_t0, α₀, C_t0, hε_t0, hα₀, hC_t0, htail_0⟩ :=
    tubular_convergence_exterior_tail hξ hamb hM hV hsurf hcoer hτ₀
  obtain ⟨ε_t, α_t, C_t, hε_t, hα_t, hC_t, htail_τ⟩ :=
    tubular_convergence_exterior_tail hξ hamb hM hV hsurf hcoer hτ
  obtain ⟨c, hc, hlb⟩ := hξ.exists_gram_lower_bound
  let μ_S := surfaceMeasure n m (implicitManifold ξ)
  have hM_meas := (isClosed_implicitManifold hξ.smooth.continuous).measurableSet
  have hT_meas : MeasurableSet (tubularDomain (implicitManifold ξ) τ) :=
    measurableSet_tubularDomain _ _
  have hT₀_meas : MeasurableSet (tubularDomain (implicitManifold ξ) τ₀) :=
    measurableSet_tubularDomain _ _
  have hT₀_sub : tubularDomain (implicitManifold ξ) τ₀ ⊆ tubularDomain (implicitManifold ξ) τ :=
    fun x hx ↦ mem_tubularDomain_iff.mpr (lt_of_lt_of_le (mem_tubularDomain_iff.mp hx) hτ₀_le)
  have hlim2 := tendsto_norm_rescaled_fibers hξ hamb hV hsurf.gradient_bound hτ₀ hc_g
    (fun q hq v hv ↦ ⟨(hτ₀_prop q hq v hv).2.1, (hτ₀_prop q hq v hv).2.2.1,
      (hτ₀_prop q hq v hv).2.2.2.2⟩) hg_int
    (fun q hq v hv ↦ hg_bd q hq v (hv.trans_le hτ₀_dom_le))
    (φ := fun _ ↦ (1 : ℝ)) continuous_const (M_φ := 1)
    (fun _ ↦ by norm_num) 2 (Or.inr rfl)
  set L₂ : ℝ := ∫ q, (∫ w : EuclideanSpace ℝ (Fin m),
    ‖w‖ ^ 2 * ((Real.sqrt (gramMatrix ξ q).det * 1 * Real.exp (-V q)) *
      Real.exp (-‖gramOp ξ q w‖ ^ 2)) ∂volume) ∂μ_S
  obtain ⟨δ₂, hδ₂, hIoc₂⟩ := (nhdsGT_basis (0 : ℝ)).mem_iff.mp
    (hlim2.eventually (gt_mem_nhds (by linarith : L₂ < L₂ + 1)))
  have hexp_inv : ∀ {a x : ℝ}, 0 < a → 0 < x → Real.exp (-a / x) ≤ x / a := fun {a x} ha hx ↦ by
    have h2 : a / x ≤ Real.exp (a / x) := by linarith [Real.add_one_le_exp (a / x)]
    calc Real.exp (-a / x) = (Real.exp (a / x))⁻¹ := by rw [neg_div, Real.exp_neg]
      _ ≤ (a / x)⁻¹ := inv_anti₀ (div_pos ha hx) h2
      _ = x / a := inv_div _ _
  let B_ann : ℝ := (τ / Real.sqrt c) ^ 2
  let C_in : ℝ := (L₂ + 1) / c₁ + B_ann * C_t0 / α₀
  let C_out : ℝ := C_t / α_t
  let C : ℝ := max (C_in + 1) (C_out + 1)
  have hL₂_nn : 0 ≤ L₂ := integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ by positivity
  have hC_pos : 0 < C := by positivity
  refine ⟨min (min ε_Z ε_t0) (min ε_t (δ₂ / 2)), C,
    lt_min (lt_min hε_Z hε_t0) (lt_min hε_t (half_pos hδ₂)), hC_pos, fun ε hε ↦ ?_⟩
  have hpow_m : 0 < ε ^ ((m : ℝ) / 2) := Real.rpow_pos_of_pos hε.1 _
  have hZ_lo : c₁ * ε ^ ((m : ℝ) / 2) ≤ relaxedNormalizer V ξ ε :=
    (hZ_bd ε ⟨hε.1, hε.2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩).1
  have hZ_pos : 0 < relaxedNormalizer V ξ ε := relaxedNormalizer_pos hV hξ.smooth.continuous hε.1
  have hpow2 : ε ^ (((2 : ℕ) : ℝ) / 2) = ε := by
    rw [show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
  obtain ⟨_, _, hv_cont, _, _, hright⟩ :=
    tubular_bijection_of_le_federerReachEdist hξ hM hτ hreach
  have hw_meas := measurable_relaxedWeight ε hV.smooth.continuous hξ.smooth.continuous
  obtain ⟨hnorm_eq, hw_eq⟩ := relaxedNormalizer_lintegral_eq hV hξ.smooth.continuous hε.1
  have hw_top : (∫⁻ x, relaxedWeight V ξ ε x ∂volume) ≠ ⊤ := by
    rw [hw_eq]; exact ENNReal.ofReal_ne_top
  let g_v : EuclideanSpace ℝ (Fin n) → ℝ :=
    (tubularDomain (implicitManifold ξ) τ).indicator fun x ↦ ‖tubularNormalCoord ξ x‖ ^ 2
  have hg_v_meas : Measurable g_v :=
    measurable_indicator_of_continuousOn hT_meas
      ((continuous_norm.comp_continuousOn hv_cont).pow 2)
  have hg_v_bd : ∀ x, |g_v x| ≤ B_ann := fun x ↦ by
    by_cases hx : x ∈ tubularDomain (implicitManifold ξ) τ
    · simp only [g_v, indicator_of_mem hx, abs_of_nonneg (sq_nonneg ‖tubularNormalCoord ξ x‖)]
      obtain ⟨hqx, hng_lt, _⟩ := hright x hx
      exact pow_le_pow_left₀ (norm_nonneg _)
        (norm_lt_div_sqrt_of_norm_normalGrad_lt hc hτ (hlb _ hqx _) hng_lt).le 2
    · dsimp only [g_v]
      rw [indicator_of_notMem hx, abs_zero]
      exact sq_nonneg (τ / Real.sqrt c)
  have hint_gv : Integrable (fun x ↦ Real.exp (-V x - ‖ξ x‖ ^ 2 / ε) * g_v x) volume := by
    simpa only [mul_comm (g_v _)] using
      integrable_mul_exp_neg_div_of_bdd hV hξ.smooth.continuous hε.1 hg_v_meas hg_v_bd
  have hpi_int_eq : ∫ x in tubularDomain (implicitManifold ξ) τ,
      ‖tubularNormalCoord ξ x‖ ^ 2 ∂(relaxedMeasure V ξ ε) =
      (∫ x, Real.exp (-V x - ‖ξ x‖ ^ 2 / ε) * g_v x ∂volume) / relaxedNormalizer V ξ ε := by
    rw [← integral_indicator hT_meas, relaxedMeasure_def,
      integral_normalizedDensityMeasure volume hw_meas hw_top g_v, hnorm_eq]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [relaxedWeight_def, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have hsplit_gv : ∫ x, Real.exp (-V x - ‖ξ x‖ ^ 2 / ε) * g_v x ∂volume =
      (∫ x in tubularDomain (implicitManifold ξ) τ₀,
        Real.exp (-V x - ‖ξ x‖ ^ 2 / ε) * ‖tubularNormalCoord ξ x‖ ^ 2 ∂volume) +
      (∫ x in (tubularDomain (implicitManifold ξ) τ) \ (tubularDomain (implicitManifold ξ) τ₀),
        Real.exp (-V x - ‖ξ x‖ ^ 2 / ε) * ‖tubularNormalCoord ξ x‖ ^ 2 ∂volume) := by
    have hsplit1 := (setIntegral_compl hT₀_meas hint_gv).symm
    have heq_in : ∫ x in tubularDomain (implicitManifold ξ) τ₀,
        Real.exp (-V x - ‖ξ x‖ ^ 2 / ε) * g_v x ∂volume =
        ∫ x in tubularDomain (implicitManifold ξ) τ₀,
          Real.exp (-V x - ‖ξ x‖ ^ 2 / ε) * ‖tubularNormalCoord ξ x‖ ^ 2 ∂volume :=
      setIntegral_congr_fun hT₀_meas fun x hx ↦ by simp [g_v, hT₀_sub hx]
    have heq_out : ∫ x in (tubularDomain (implicitManifold ξ) τ₀)ᶜ,
        Real.exp (-V x - ‖ξ x‖ ^ 2 / ε) * g_v x ∂volume =
        ∫ x in (tubularDomain (implicitManifold ξ) τ) \ (tubularDomain (implicitManifold ξ) τ₀),
          Real.exp (-V x - ‖ξ x‖ ^ 2 / ε) * ‖tubularNormalCoord ξ x‖ ^ 2 ∂volume := by
      rw [← integral_indicator hT₀_meas.compl, ← integral_indicator (hT_meas.diff hT₀_meas)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      by_cases hx0 : x ∈ tubularDomain (implicitManifold ξ) τ₀
      · simp [hx0]
      · by_cases hx : x ∈ tubularDomain (implicitManifold ξ) τ
        · simp [g_v, hx0, hx]
        · simp [g_v, hx0, hx]
    linarith
  have hinner_bd : (∫ x in tubularDomain (implicitManifold ξ) τ₀,
        Real.exp (-V x - ‖ξ x‖ ^ 2 / ε) * ‖tubularNormalCoord ξ x‖ ^ 2 ∂volume) /
        relaxedNormalizer V ξ ε ≤ ((L₂ + 1) / c₁) * ε := by
    let g0 : EuclideanSpace ℝ (Fin n) → ℝ :=
      (tubularDomain (implicitManifold ξ) τ₀).indicator fun x ↦
        Real.exp (-V x - ‖ξ x‖ ^ 2 / ε) * ‖tubularNormalCoord ξ x‖ ^ 2
    have hg0_meas : Measurable g0 := by
      have hv0 := (tubular_bijection_of_le_federerReachEdist hξ hM hτ₀ hreach₀).2.2.1
      exact measurable_indicator_of_continuousOn hT₀_meas
        ((Real.continuous_exp.comp (hV.smooth.continuous.neg.sub
          ((hξ.smooth.continuous.norm.pow 2).div_const ε))).continuousOn.mul
          ((continuous_norm.comp_continuousOn hv0).pow 2))
    have hg0_int : IntegrableOn g0 (tubularDomain (implicitManifold ξ) τ₀) volume := by
      have hint_b : Integrable (fun x ↦ B_ann * Real.exp (-V x - ‖ξ x‖ ^ 2 / ε)) volume :=
        (integrableOn_exp_neg_div_of_potential hV hξ.smooth.continuous hε.1).const_mul B_ann
      refine hint_b.integrableOn.mono' hg0_meas.aestronglyMeasurable
        ((ae_restrict_iff' hT₀_meas).mpr (Filter.Eventually.of_forall fun x hx ↦ ?_))
      have hgv_hx : |g_v x| ≤ B_ann := hg_v_bd x
      rw [show g_v x = ‖tubularNormalCoord ξ x‖ ^ 2 from indicator_of_mem (hT₀_sub hx) _,
        abs_of_nonneg (sq_nonneg _)] at hgv_hx
      rw [show g0 x = _ from indicator_of_mem hx _, Real.norm_eq_abs, abs_mul,
        abs_of_pos (Real.exp_pos _), abs_of_nonneg (sq_nonneg _), mul_comm B_ann]
      exact mul_le_mul_of_nonneg_left hgv_hx (Real.exp_pos _).le
    have hdis := setIntegral_tubularDomain_eq hξ hM hτ₀ hreach₀
      (fun q hq v hv ↦ (hτ₀_prop q hq v hv).2.1) hg0_meas hg0_int
    have hcongr_q : ∫ q, (∫ v in {v | ‖normalGrad ξ q v‖ < τ₀},
          tubularJac ξ q v * g0 (normalBundleInv ξ (q, v)) ∂volume) ∂μ_S =
        ∫ q, (∫ v in {v | ‖normalGrad ξ q v‖ < τ₀},
          ‖v‖ ^ 2 * (tubularJac ξ q v * (1 * Real.exp (-V (normalBundleInv ξ (q, v)) -
            ‖ξ (normalBundleInv ξ (q, v))‖ ^ 2 / ε))) ∂volume) ∂μ_S := by
      refine integral_congr_ae ?_
      rw [show μ_S = (μHE[n - m]).restrict (implicitManifold ξ) from surfaceMeasure_def _ _ _]
      refine (ae_restrict_iff' hM_meas).mpr (Filter.Eventually.of_forall fun q hq ↦ ?_)
      have hV_meas :
          MeasurableSet {v : EuclideanSpace ℝ (Fin m) | ‖normalGrad ξ q v‖ < τ₀} :=
        (isOpen_lt (continuous_norm.comp (normalGrad ξ q).continuous)
          continuous_const).measurableSet
      refine setIntegral_congr_fun hV_meas fun v hv ↦ ?_
      obtain ⟨_, _, _, _, hleft_0, _⟩ := tubular_bijection_of_le_federerReachEdist hξ hM hτ₀ hreach₀
      obtain ⟨hnb₀, _, hv₀⟩ := hleft_0 (q, v) hq hv
      rw [show g0 (normalBundleInv ξ (q, v)) = _ from indicator_of_mem hnb₀ _, hv₀]
      ring
    have hres_q : (∫ q, (∫ v in {v | ‖normalGrad ξ q v‖ < τ₀},
          ‖v‖ ^ 2 * (tubularJac ξ q v * (1 * Real.exp (-V (normalBundleInv ξ (q, v)) -
            ‖ξ (normalBundleInv ξ (q, v))‖ ^ 2 / ε))) ∂volume) / ε ^ ((m : ℝ) / 2) ∂μ_S) =
        ∫ q, ∫ w in {w : EuclideanSpace ℝ (Fin m) | ‖normalGrad ξ q (Real.sqrt ε • w)‖ < τ₀},
          ‖Real.sqrt ε • w‖ ^ 2 * (tubularJac ξ q (Real.sqrt ε • w) *
            (1 * Real.exp (-V (normalBundleInv ξ (q, Real.sqrt ε • w)) -
              ‖ξ (normalBundleInv ξ (q, Real.sqrt ε • w))‖ ^ 2 / ε))) ∂volume ∂μ_S :=
      integral_congr_ae (Filter.Eventually.of_forall fun q ↦ setIntegral_rescaled_normal hε.1)
    have hbd2 : (∫ q,
          ∫ w in {w : EuclideanSpace ℝ (Fin m) | ‖normalGrad ξ q (Real.sqrt ε • w)‖ < τ₀},
          ‖Real.sqrt ε • w‖ ^ 2 * (tubularJac ξ q (Real.sqrt ε • w) *
            (1 * Real.exp (-V (normalBundleInv ξ (q, Real.sqrt ε • w)) -
              ‖ξ (normalBundleInv ξ (q, Real.sqrt ε • w))‖ ^ 2 / ε))) ∂volume ∂μ_S) / ε ≤
        L₂ + 1 := by
      have hε_δ₂ : ε ∈ Ioo 0 δ₂ := ⟨hε.1, (hε.2.trans ((min_le_right _ _).trans
        (min_le_right _ _))).trans_lt (half_lt_self hδ₂)⟩
      simpa [hpow2] using (hIoc₂ hε_δ₂).le
    have hinner_eq_g0 : ∫ x in tubularDomain (implicitManifold ξ) τ₀,
        Real.exp (-V x - ‖ξ x‖ ^ 2 / ε) * ‖tubularNormalCoord ξ x‖ ^ 2 ∂volume =
        ∫ x in tubularDomain (implicitManifold ξ) τ₀, g0 x ∂volume :=
      setIntegral_congr_fun hT₀_meas fun x hx ↦
        (indicator_of_mem hx fun y ↦
          Real.exp (-V y - ‖ξ y‖ ^ 2 / ε) * ‖tubularNormalCoord ξ y‖ ^ 2).symm
    set J_res : ℝ := ∫ q,
      ∫ w in {w : EuclideanSpace ℝ (Fin m) | ‖normalGrad ξ q (Real.sqrt ε • w)‖ < τ₀},
      ‖Real.sqrt ε • w‖ ^ 2 * (tubularJac ξ q (Real.sqrt ε • w) *
        (1 * Real.exp (-V (normalBundleInv ξ (q, Real.sqrt ε • w)) -
          ‖ξ (normalBundleInv ξ (q, Real.sqrt ε • w))‖ ^ 2 / ε))) ∂volume ∂μ_S
    have hnum_eq : ∫ x in tubularDomain (implicitManifold ξ) τ₀,
        Real.exp (-V x - ‖ξ x‖ ^ 2 / ε) * ‖tubularNormalCoord ξ x‖ ^ 2 ∂volume =
        (J_res / ε) * (ε * ε ^ ((m : ℝ) / 2)) := by
      let I_raw : ℝ := ∫ q, (∫ v in {v | ‖normalGrad ξ q v‖ < τ₀},
        ‖v‖ ^ 2 * (tubularJac ξ q v * (1 * Real.exp (-V (normalBundleInv ξ (q, v)) -
          ‖ξ (normalBundleInv ξ (q, v))‖ ^ 2 / ε))) ∂volume) ∂μ_S
      have hI_raw : I_raw = J_res * ε ^ ((m : ℝ) / 2) := by
        have hdiv_eq : I_raw / ε ^ ((m : ℝ) / 2) = J_res := by
          have hpull : I_raw / ε ^ ((m : ℝ) / 2) =
              ∫ q, (∫ v in {v | ‖normalGrad ξ q v‖ < τ₀},
                ‖v‖ ^ 2 * (tubularJac ξ q v * (1 * Real.exp (-V (normalBundleInv ξ (q, v)) -
                  ‖ξ (normalBundleInv ξ (q, v))‖ ^ 2 / ε))) ∂volume) / ε ^ ((m : ℝ) / 2) ∂μ_S := by
            dsimp only [I_raw]
            exact (integral_div (ε ^ ((m : ℝ) / 2)) _).symm
          exact hpull.trans hres_q
        calc I_raw = (I_raw / ε ^ ((m : ℝ) / 2)) * ε ^ ((m : ℝ) / 2) :=
              (div_mul_cancel₀ I_raw hpow_m.ne').symm
          _ = J_res * ε ^ ((m : ℝ) / 2) := by rw [hdiv_eq]
      calc ∫ x in tubularDomain (implicitManifold ξ) τ₀,
            Real.exp (-V x - ‖ξ x‖ ^ 2 / ε) * ‖tubularNormalCoord ξ x‖ ^ 2 ∂volume
        _ = ∫ x in tubularDomain (implicitManifold ξ) τ₀, g0 x ∂volume := hinner_eq_g0
        _ = I_raw := by rw [hdis, hcongr_q]
        _ = J_res * ε ^ ((m : ℝ) / 2) := hI_raw
        _ = (J_res / ε) * (ε * ε ^ ((m : ℝ) / 2)) := by
            rw [← mul_assoc, div_mul_cancel₀ J_res hε.1.ne']
    rw [hnum_eq]
    have hnum_nn : 0 ≤ (L₂ + 1) * (ε * ε ^ ((m : ℝ) / 2)) :=
      mul_nonneg (by linarith) (mul_pos hε.1 hpow_m).le
    calc ((J_res / ε) * (ε * ε ^ ((m : ℝ) / 2))) / relaxedNormalizer V ξ ε
      _ ≤ ((L₂ + 1) * (ε * ε ^ ((m : ℝ) / 2))) / (c₁ * ε ^ ((m : ℝ) / 2)) :=
          div_le_div₀ hnum_nn (mul_le_mul_of_nonneg_right hbd2 (mul_pos hε.1 hpow_m).le)
            (mul_pos hc₁ hpow_m) hZ_lo
      _ = ((L₂ + 1) / c₁) * ε := by field_simp [hpow_m.ne', hc₁.ne']
  have hann_bd :
      (∫ x in (tubularDomain (implicitManifold ξ) τ) \ (tubularDomain (implicitManifold ξ) τ₀),
        Real.exp (-V x - ‖ξ x‖ ^ 2 / ε) * ‖tubularNormalCoord ξ x‖ ^ 2 ∂volume) /
        relaxedNormalizer V ξ ε ≤ (B_ann * C_t0 / α₀) * ε := by
    let D_ann := (tubularDomain (implicitManifold ξ) τ) \ (tubularDomain (implicitManifold ξ) τ₀)
    have hmono1 : ∫ x in D_ann, Real.exp (-V x - ‖ξ x‖ ^ 2 / ε) *
          ‖tubularNormalCoord ξ x‖ ^ 2 ∂volume ≤
        ∫ x in D_ann, B_ann * Real.exp (-V x - ‖ξ x‖ ^ 2 / ε) ∂volume := by
      have hint_gv_ann : IntegrableOn (fun x ↦ Real.exp (-V x - ‖ξ x‖ ^ 2 / ε) *
          ‖tubularNormalCoord ξ x‖ ^ 2) D_ann volume := by
        refine (hint_gv.integrableOn (s := D_ann)).congr_fun (fun x hx ↦ ?_)
          (hT_meas.diff hT₀_meas)
        dsimp only
        rw [show g_v x = ‖tubularNormalCoord ξ x‖ ^ 2 from indicator_of_mem hx.1 _]
      have hdom_ann : IntegrableOn
          (fun x ↦ B_ann * Real.exp (-V x - ‖ξ x‖ ^ 2 / ε)) D_ann volume :=
        ((integrableOn_exp_neg_div_of_potential hV hξ.smooth.continuous hε.1).const_mul
          B_ann).integrableOn
      refine setIntegral_mono_on hint_gv_ann hdom_ann (hT_meas.diff hT₀_meas) fun x hx ↦ ?_
      have hgv_hx : |g_v x| ≤ B_ann := hg_v_bd x
      rw [show g_v x = ‖tubularNormalCoord ξ x‖ ^ 2 from indicator_of_mem hx.1 _,
        abs_of_nonneg (sq_nonneg _)] at hgv_hx
      rw [mul_comm B_ann]
      exact mul_le_mul_of_nonneg_left hgv_hx (Real.exp_pos _).le
    have hmono2 : ∫ x in D_ann, B_ann * Real.exp (-V x - ‖ξ x‖ ^ 2 / ε) ∂volume ≤
        B_ann * ∫ x in (tubularDomain (implicitManifold ξ) τ₀)ᶜ,
          Real.exp (-V x - ‖ξ x‖ ^ 2 / ε) ∂volume := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (setIntegral_mono_set
        (integrableOn_exp_neg_div_of_potential hV hξ.smooth.continuous hε.1).integrableOn
        (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
        (Filter.Eventually.of_forall fun _ hx ↦ sdiff_subset_compl _ _ hx)) (by positivity)
    have htail_val : (∫ x in (tubularDomain (implicitManifold ξ) τ₀)ᶜ,
          Real.exp (-V x - ‖ξ x‖ ^ 2 / ε) ∂volume) / relaxedNormalizer V ξ ε =
        (relaxedMeasure V ξ ε).real (tubularDomain (implicitManifold ξ) τ₀)ᶜ := by
      have hc_eq : (∫⁻ x in (tubularDomain (implicitManifold ξ) τ₀)ᶜ,
            relaxedWeight V ξ ε x ∂volume).toReal =
          ∫ x in (tubularDomain (implicitManifold ξ) τ₀)ᶜ,
            Real.exp (-V x - ‖ξ x‖ ^ 2 / ε) ∂volume := by
        simp_rw [relaxedWeight_def]
        have hm : AEStronglyMeasurable (fun x ↦ Real.exp (-V x - ‖ξ x‖ ^ 2 / ε))
            (volume.restrict (tubularDomain (implicitManifold ξ) τ₀)ᶜ) :=
          (integrableOn_exp_neg_div_of_potential hV hξ.smooth.continuous
            hε.1).integrableOn.aestronglyMeasurable
        exact (integral_eq_lintegral_of_nonneg_ae
          (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) hm).symm
      rw [relaxedMeasure_def, normalizedDensityMeasure_real_apply _ _ hT₀_meas.compl, hnorm_eq,
        hc_eq]
    have hε_t0 : ε ∈ Ioc 0 ε_t0 := ⟨hε.1, hε.2.trans ((min_le_left _ _).trans (min_le_right _ _))⟩
    calc (∫ x in D_ann, Real.exp (-V x - ‖ξ x‖ ^ 2 / ε) * ‖tubularNormalCoord ξ x‖ ^ 2 ∂volume) /
          relaxedNormalizer V ξ ε
      _ ≤ (B_ann * ∫ x in (tubularDomain (implicitManifold ξ) τ₀)ᶜ,
            Real.exp (-V x - ‖ξ x‖ ^ 2 / ε) ∂volume) / relaxedNormalizer V ξ ε :=
          div_le_div_of_nonneg_right (hmono1.trans hmono2) hZ_pos.le
      _ = B_ann * (relaxedMeasure V ξ ε).real (tubularDomain (implicitManifold ξ) τ₀)ᶜ := by
          rw [mul_div_assoc, htail_val]
      _ ≤ B_ann * (C_t0 * Real.exp (-α₀ / ε)) :=
          mul_le_mul_of_nonneg_left (htail_0 ε hε_t0) (by positivity)
      _ ≤ B_ann * (C_t0 * (ε / α₀)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hexp_inv hα₀ hε.1) hC_t0.le) (by positivity)
      _ = (B_ann * C_t0 / α₀) * ε := by ring
  have hε_t : ε ∈ Ioc 0 ε_t := ⟨hε.1, hε.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  refine ⟨?_, ?_⟩
  · rw [hpi_int_eq, hsplit_gv, add_div]
    calc _ ≤ ((L₂ + 1) / c₁) * ε + (B_ann * C_t0 / α₀) * ε := add_le_add hinner_bd hann_bd
      _ = C_in * ε := by simp [C_in]; ring
      _ ≤ C * ε := mul_le_mul_of_nonneg_right (le_trans (by linarith) (le_max_left _ _)) hε.1.le
  · calc (relaxedMeasure V ξ ε).real (tubularDomain (implicitManifold ξ) τ)ᶜ
      _ ≤ C_t * Real.exp (-α_t / ε) := htail_τ ε hε_t
      _ ≤ C_t * (ε / α_t) := mul_le_mul_of_nonneg_left (hexp_inv hα_t hε.1) hC_t.le
      _ = C_out * ε := by simp [C_out]; ring
      _ ≤ C * ε := mul_le_mul_of_nonneg_right (le_trans (by linarith) (le_max_right _ _)) hε.1.le

theorem tubular_convergence_second_moment_of_isCompact
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hM_comp : IsCompact (implicitManifold ξ)) (hV : PotentialAssumptions V)
    (hcoer : ExteriorCoercive ξ) {τ : ℝ} (hτ : 0 < τ)
    (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ)) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧
      ∀ ε ∈ Ioc 0 ε₀,
        (∫ x in tubularDomain (implicitManifold ξ) τ,
          ‖tubularNormalCoord ξ x‖ ^ 2 ∂(relaxedMeasure V ξ ε)) ≤ C * ε ∧
        (relaxedMeasure V ξ ε).real (tubularDomain (implicitManifold ξ) τ)ᶜ ≤ C * ε :=
  tubular_convergence_second_moment hξ (ambientHessianAssumptions_of_isCompact hξ hM hM_comp)
    hM hV (tubularSurfaceAssumptions_of_isCompact hξ hM hM_comp hV.smooth.continuous)
    hcoer hτ hreach

private lemma integral_relaxedLimitMeasure_eq
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hsurf : TubularSurfaceAssumptions V ξ) (hV : Continuous V)
    (φ : EuclideanSpace ℝ (Fin n) →ᵇ ℝ) :
    ∫ q, φ q ∂(relaxedLimitMeasure V ξ) =
      (∫ q, φ q * (Real.exp (-V q) / Real.sqrt (gramMatrix ξ q).det)
        ∂(surfaceMeasure n m (implicitManifold ξ))) /
      ∫ q, Real.exp (-V q) / Real.sqrt (gramMatrix ξ q).det
        ∂(surfaceMeasure n m (implicitManifold ξ)) := by
  let μ_S := surfaceMeasure n m (implicitManifold ξ)
  obtain ⟨_, htop⟩ := relaxedLimitWeight_lintegral_bounds hξ hM hsurf hV
  have hw_meas := measurable_relaxedLimitWeight hV hξ.smooth
  have hint_w : Integrable (fun q ↦ Real.exp (-V q) / Real.sqrt (gramMatrix ξ q).det) μ_S :=
    integrable_relaxedLimitWeight_real hξ hsurf hV
  have hZ_eq : (∫⁻ q, relaxedLimitWeight V ξ q ∂μ_S).toReal =
      ∫ q, Real.exp (-V q) / Real.sqrt (gramMatrix ξ q).det ∂μ_S := by
    have hae : (fun q ↦ relaxedLimitWeight V ξ q) =ᵐ[μ_S] fun q ↦
        ENNReal.ofReal (Real.exp (-V q) / Real.sqrt (gramMatrix ξ q).det) :=
      Filter.Eventually.of_forall fun q ↦ relaxedLimitWeight_def V ξ q
    have hnn : 0 ≤ᵐ[μ_S] fun q ↦ Real.exp (-V q) / Real.sqrt (gramMatrix ξ q).det :=
      Filter.Eventually.of_forall fun _ ↦ div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
    rw [lintegral_congr_ae hae, ← ofReal_integral_eq_lintegral_ofReal hint_w hnn,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ div_nonneg (Real.exp_pos _).le
        (Real.sqrt_nonneg _))]
  rw [relaxedLimitMeasure_def, integral_normalizedDensityMeasure μ_S hw_meas htop (fun q ↦ φ q),
    hZ_eq]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
  dsimp only
  rw [relaxedLimitWeight_def, ENNReal.toReal_ofReal
    (div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)), mul_comm]

/-- **Repaired Theorem 4.2(ii)** (Section 4.1, integral form): for every
bounded continuous function `φ`, `∫ φ dπ_ε → ∫ φ dμ̃` as `ε → 0⁺`, where
`μ̃ = relaxedLimitMeasure V ξ` (valid on non-compact manifolds under `AmbientHessianAssumptions ξ`
and `TubularSurfaceAssumptions V ξ`). -/
theorem tubular_convergence_weak
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hamb : AmbientHessianAssumptions ξ)
    (hM : (implicitManifold ξ).Nonempty) (hV : PotentialAssumptions V)
    (hsurf : TubularSurfaceAssumptions V ξ) (hcoer : ExteriorCoercive ξ)
    (φ : EuclideanSpace ℝ (Fin n) →ᵇ ℝ) :
    Tendsto (fun ε : ℝ ↦ ∫ x, φ x ∂(relaxedMeasure V ξ ε))
      (𝓝[>] 0) (𝓝 (∫ q, φ q ∂(relaxedLimitMeasure V ξ))) := by
  have hnum := tendsto_integral_exp_neg_div_rpow hξ hamb hM hV hsurf hcoer
    φ.continuous (M_φ := ‖φ‖) (fun x ↦ by simpa [Real.norm_eq_abs] using φ.norm_coe_le_norm x)
  obtain ⟨hden, hden_pos⟩ := tendsto_relaxedNormalizer_div_rpow hξ hamb hM hV hsurf hcoer
  have hdiv := hnum.div hden hden_pos.ne'
  have hpi_pos : (Real.pi ^ ((m : ℝ) / 2)) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have hlim_eq : (Real.pi ^ ((m : ℝ) / 2) *
      ∫ q, φ q * (Real.exp (-V q) / Real.sqrt (gramMatrix ξ q).det)
        ∂(surfaceMeasure n m (implicitManifold ξ))) /
      (Real.pi ^ ((m : ℝ) / 2) *
        ∫ q, Real.exp (-V q) / Real.sqrt (gramMatrix ξ q).det
          ∂(surfaceMeasure n m (implicitManifold ξ))) =
      ∫ q, φ q ∂(relaxedLimitMeasure V ξ) := by
    rw [mul_div_mul_left _ _ hpi_pos,
      integral_relaxedLimitMeasure_eq hξ hM hsurf hV.smooth.continuous φ]
  rw [hlim_eq] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hw_meas := measurable_relaxedWeight ε hV.smooth.continuous hξ.smooth.continuous
  obtain ⟨hnorm_eq, hw_eq⟩ := relaxedNormalizer_lintegral_eq hV hξ.smooth.continuous hε
  have hw_top : (∫⁻ x, relaxedWeight V ξ ε x ∂volume) ≠ ⊤ := by
    rw [hw_eq]; exact ENNReal.ofReal_ne_top
  rw [relaxedMeasure_def, integral_normalizedDensityMeasure volume hw_meas hw_top (fun x ↦ φ x),
    hnorm_eq]
  have heq_num : ∫ x, (relaxedWeight V ξ ε x).toReal * φ x ∂volume =
      ∫ x, φ x * Real.exp (-V x - ‖ξ x‖ ^ 2 / ε) ∂volume := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [relaxedWeight_def, ENNReal.toReal_ofReal (Real.exp_pos _).le, mul_comm]
  dsimp only [Pi.div_apply]
  rw [heq_num, div_div_div_cancel_right₀ (Real.rpow_pos_of_pos hε _).ne']

theorem tubular_convergence_weak_of_isCompact
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hM_comp : IsCompact (implicitManifold ξ)) (hV : PotentialAssumptions V)
    (hcoer : ExteriorCoercive ξ) (φ : EuclideanSpace ℝ (Fin n) →ᵇ ℝ) :
    Tendsto (fun ε : ℝ ↦ ∫ x, φ x ∂(relaxedMeasure V ξ ε))
      (𝓝[>] 0) (𝓝 (∫ q, φ q ∂(relaxedLimitMeasure V ξ))) :=
  tubular_convergence_weak hξ (ambientHessianAssumptions_of_isCompact hξ hM hM_comp)
    hM hV (tubularSurfaceAssumptions_of_isCompact hξ hM hM_comp hV.smooth.continuous) hcoer φ

/-- **Repaired Theorem 4.2(ii)** (`ProbabilityMeasure` topology): `π_ε → μ̃` weakly as `ε → 0⁺`. -/
theorem tubular_convergence_weak_probMeasure
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hamb : AmbientHessianAssumptions ξ)
    (hM : (implicitManifold ξ).Nonempty) (hV : PotentialAssumptions V)
    (hsurf : TubularSurfaceAssumptions V ξ) (hcoer : ExteriorCoercive ξ) :
    Tendsto
      (fun ε : Ioi (0 : ℝ) ↦
        let _ : IsProbabilityMeasure (relaxedMeasure V ξ ε.1) :=
          isProbabilityMeasure_relaxedMeasure hV hξ.smooth.continuous (mem_Ioi.mp ε.2)
        (relaxedMeasure V ξ ε.1).toProbabilityMeasure)
      (Filter.comap Subtype.val (𝓝[>] 0))
      (𝓝 (let _ : IsProbabilityMeasure (relaxedLimitMeasure V ξ) :=
          isProbabilityMeasure_relaxedLimitMeasure hξ hM hsurf hV.smooth.continuous
        (relaxedLimitMeasure V ξ).toProbabilityMeasure)) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro φ
  have ht : Tendsto (fun ε : Ioi (0 : ℝ) ↦ ∫ x, φ x ∂(relaxedMeasure V ξ ε.1))
      (Filter.comap Subtype.val (𝓝[>] 0))
      (𝓝 (∫ q, φ q ∂(relaxedLimitMeasure V ξ))) :=
    (tubular_convergence_weak hξ hamb hM hV hsurf hcoer φ).comp
      (tendsto_comap (f := (Subtype.val : Ioi (0 : ℝ) → ℝ)))
  have : IsProbabilityMeasure (relaxedLimitMeasure V ξ) :=
    isProbabilityMeasure_relaxedLimitMeasure hξ hM hsurf hV.smooth.continuous
  rw [Measure.coe_toProbabilityMeasure]
  refine ht.congr' (Filter.Eventually.of_forall fun ε ↦ ?_)
  dsimp only
  have : IsProbabilityMeasure (relaxedMeasure V ξ ε.1) :=
    isProbabilityMeasure_relaxedMeasure hV hξ.smooth.continuous (mem_Ioi.mp ε.2)
  rw [Measure.coe_toProbabilityMeasure]

/-- **Repaired Theorem 4.2(ii)** (constant Gram determinant case): when `det G(q)` is constant on
`M`, `relaxedMeasure V ξ ε` converges weakly to `targetMeasure V ξ` as `ε → 0⁺`. -/
theorem tubular_convergence_weak_targetMeasure_of_det_const
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hamb : AmbientHessianAssumptions ξ)
    (hM : (implicitManifold ξ).Nonempty) (hV : PotentialAssumptions V)
    (hsurf : TubularSurfaceAssumptions V ξ) (hcoer : ExteriorCoercive ξ) {c_det : ℝ}
    (hconst : ∀ q ∈ implicitManifold ξ, (gramMatrix ξ q).det = c_det)
    (φ : EuclideanSpace ℝ (Fin n) →ᵇ ℝ) :
    Tendsto (fun ε : ℝ ↦ ∫ x, φ x ∂(relaxedMeasure V ξ ε))
      (𝓝[>] 0) (𝓝 (∫ q, φ q ∂(targetMeasure V ξ))) := by
  rw [← relaxedLimitMeasure_eq_targetMeasure_of_det_const hξ hM hV.smooth.continuous hconst]
  exact tubular_convergence_weak hξ hamb hM hV hsurf hcoer φ

end TubularConvergenceMain

section GramApproximationAndTubeMass

variable {n m : ℕ}

/-- Unnormalized product target density
`π̃_ε(q, x) = exp(-V(q)) * exp(-V(x) - ‖ξ(x)‖² / ε)` of `Π = μ × π_ε`. -/
noncomputable def unnormProdDensity (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (ε : ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.exp (-V z.1) * Real.exp (-V z.2 - ‖ξ z.2‖ ^ 2 / ε)

lemma unnormProdDensity_def (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (ε : ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    unnormProdDensity V ξ ε z = Real.exp (-V z.1) * Real.exp (-V z.2 - ‖ξ z.2‖ ^ 2 / ε) := by
  rfl

lemma unnormProdDensity_pos (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (ε : ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    0 < unnormProdDensity V ξ ε z :=
  mul_pos (Real.exp_pos _) (Real.exp_pos _)

theorem continuous_unnormProdDensity {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (ε : ℝ)
    (hV : Continuous V) (hξ : Continuous ξ) :
    Continuous (unnormProdDensity V ξ ε) := by
  rw [show unnormProdDensity V ξ ε = fun z ↦
      Real.exp (-V z.1) * Real.exp (-V z.2 - ‖ξ z.2‖ ^ 2 / ε) from
    funext (unnormProdDensity_def V ξ ε)]
  exact (Real.continuous_exp.comp (hV.comp continuous_fst).neg).mul
    (Real.continuous_exp.comp ((hV.comp continuous_snd).neg.sub
      (((hξ.comp continuous_snd).norm.pow 2).div_const ε)))

theorem measurable_unnormProdDensity {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (ε : ℝ)
    (hV : Continuous V) (hξ : Continuous ξ) :
    Measurable (unnormProdDensity V ξ ε) :=
  (continuous_unnormProdDensity ε hV hξ).measurable

private lemma jacobian_bounds_on_involutiveTube
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hgrad : ∃ B_grad > 0, ∀ q ∈ implicitManifold ξ, ‖fderiv ℝ ξ q‖ ≤ B_grad)
    {τ : ℝ} (hτ : 0 < τ)
    (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ))
    (hE_bd : ∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
      ‖normalGrad ξ q v‖ < τ → ‖tangentHessianOp ξ q v‖ ≤ 1 / 2) :
    ∃ C_lip c_J M_J : ℝ, 0 < C_lip ∧ 0 < c_J ∧ 0 < M_J ∧
      (∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
        ‖normalGrad ξ q v‖ < τ → 0 < tubularJac ξ q v) ∧
      ∀ z ∈ involutiveTube ξ τ,
        |exactExchangeJac ξ z - gramExchangeJac ξ z| ≤ C_lip * ‖tubularNormalCoord ξ z.2‖ ∧
        c_J ≤ exactExchangeJac ξ z ∧ exactExchangeJac ξ z ≤ M_J ∧
        c_J ≤ gramExchangeJac ξ z ∧ gramExchangeJac ξ z ≤ M_J := by
  obtain ⟨C, hC, hH⟩ := hξ.exists_hessian_bound
  obtain ⟨c_min, c_max, hc_min, hc_minmax, hG⟩ := gram_det_bounds_of_fderiv_bound hξ hgrad
  have hc_max : 0 < c_max := hc_min.trans_le hc_minmax
  obtain ⟨_, _, _, _, _, hright⟩ := tubular_bijection_of_le_federerReachEdist hξ hM hτ hreach
  have hjac_pos : ∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
      ‖normalGrad ξ q v‖ < τ → 0 < tubularJac ξ q v := fun q hq v hv ↦ by
    have hdet := det_tangentJacobianOp_bounds hξ hq (hE_bd q hq v hv)
    rw [tubularJac_def]
    exact mul_pos (abs_pos.mpr (lt_of_lt_of_le (by positivity) hdet.1).ne')
      (Real.sqrt_pos.mpr (det_gramMatrix_pos_of_mem hξ hq))
  let C_lip : ℝ :=
    Real.sqrt (c_max / c_min) * (2 * (4 : ℝ) ^ (n - m) * (C * (Real.sqrt m + 1)))
  let c_J : ℝ := Real.sqrt (c_min / c_max) * (1 / 3 : ℝ) ^ (n - m)
  let M_J : ℝ := max (Real.sqrt (c_max / c_min) * (3 : ℝ) ^ (n - m)) (Real.sqrt (c_max / c_min))
  have hc_J : 0 < c_J := by positivity
  have hC_lip : 0 < C_lip := by positivity
  have hM_J : 0 < M_J := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨C_lip, c_J, M_J, hC_lip, hc_J, hM_J, hjac_pos, fun z hz ↦ ?_⟩
  rcases (mem_involutiveTube_iff_norm_normalGrad_lt hξ hM hτ hreach).mp hz with
    ⟨hz1, hz2, hng1⟩
  obtain ⟨hqx, hng2, _⟩ := hright z.2 hz2
  obtain ⟨hdiff, hJ_lo, hJ_hi, hg_lo, hg_hi⟩ := exactExchangeJac_sub_gramExchangeJac_le hξ
    hC.le hc_min hH hG hz1 hqx (hE_bd z.1 hz1 _ hng1) (hE_bd _ hqx _ hng2)
  have hc_le : c_J ≤ Real.sqrt (c_min / c_max) := by
    have hpow1 : (1 / 3 : ℝ) ^ (n - m) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    simpa [c_J] using mul_le_mul_of_nonneg_left hpow1 (Real.sqrt_nonneg _)
  exact ⟨hdiff, hJ_lo, hJ_hi.trans (le_max_left _ _), hc_le.trans hg_lo,
    hg_hi.trans (le_max_right _ _)⟩

/-- **Repaired Theorem 4.3(ii)**: for any
admissible tube radius `τ > 0` (`ENNReal.ofReal τ ≤ federerReachEdist M` and `‖E(q, v)‖ ≤ 1 / 2`
for `‖∇ξ(q) v‖ < τ`), the expected Gram Jacobian approximation error over `involutiveTube ξ τ`
under `Π = μ × π_ε` is `O(√ε)` as `ε → 0⁺` (valid on non-compact manifolds under
`AmbientHessianAssumptions ξ` and `TubularSurfaceAssumptions V ξ`). -/
theorem gram_approximation_expected_error
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hamb : AmbientHessianAssumptions ξ)
    (hM : (implicitManifold ξ).Nonempty) (hV : PotentialAssumptions V)
    (hsurf : TubularSurfaceAssumptions V ξ) (hcoer : ExteriorCoercive ξ)
    {τ : ℝ} (hτ : 0 < τ)
    (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ))
    (hE_bd : ∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
      ‖normalGrad ξ q v‖ < τ → ‖tangentHessianOp ξ q v‖ ≤ 1 / 2) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧
      ∀ ε ∈ Ioc 0 ε₀,
        ∫ z in involutiveTube ξ τ,
          |gramExchangeJac ξ z - exactExchangeJac ξ z|
          ∂((targetMeasure V ξ).prod (relaxedMeasure V ξ ε)) ≤ C * Real.sqrt ε := by
  obtain ⟨ε₂, C₂, hε₂, hC₂, hmom2⟩ :=
    tubular_convergence_second_moment hξ hamb hM hV hsurf hcoer hτ hreach
  obtain ⟨C_lip, _, M_J, hC_lip, _, hM_J, hjac_pos, hbd⟩ :=
    jacobian_bounds_on_involutiveTube hξ hM hsurf.gradient_bound hτ hreach hE_bd
  obtain ⟨c, hc, hlb⟩ := hξ.exists_gram_lower_bound
  obtain ⟨_, _, hv_cont, _, _, hright⟩ :=
    tubular_bijection_of_le_federerReachEdist hξ hM hτ hreach
  have : IsProbabilityMeasure (targetMeasure V ξ) :=
    isProbabilityMeasure_targetMeasure_of_integrable hξ hM hV.smooth.continuous
      (hsurf.integrable_exp hξ hV.smooth.continuous)
  let D := involutiveTube ξ τ
  have hD_meas : MeasurableSet D := measurableSet_involutiveTube hξ hM hτ hreach
  have hT_meas : MeasurableSet (tubularDomain (implicitManifold ξ) τ) :=
    measurableSet_tubularDomain _ _
  let h_norm : EuclideanSpace ℝ (Fin n) → ℝ :=
    (tubularDomain (implicitManifold ξ) τ).indicator fun x ↦ ‖tubularNormalCoord ξ x‖
  have hh_meas : Measurable h_norm :=
    measurable_indicator_of_continuousOn hT_meas (continuous_norm.comp_continuousOn hv_cont)
  have hh_bd : ∀ x, |h_norm x| ≤ τ / Real.sqrt c := fun x ↦ by
    by_cases hx : x ∈ tubularDomain (implicitManifold ξ) τ
    · simp only [h_norm, indicator_of_mem hx, abs_of_nonneg (norm_nonneg _)]
      exact (norm_lt_div_sqrt_of_norm_normalGrad_lt hc hτ
        (hlb _ (hright x hx).1 _) (hright x hx).2.1).le
    · dsimp only [h_norm]
      rw [indicator_of_notMem hx, abs_zero]
      exact div_nonneg hτ.le (Real.sqrt_nonneg c)
  refine ⟨ε₂, C_lip * Real.sqrt C₂, hε₂, mul_pos hC_lip (Real.sqrt_pos.mpr hC₂), fun ε hε ↦ ?_⟩
  have : IsProbabilityMeasure (relaxedMeasure V ξ ε) :=
    isProbabilityMeasure_relaxedMeasure hV hξ.smooth.continuous hε.1
  let muProd := (targetMeasure V ξ).prod (relaxedMeasure V ξ ε)
  have herr_meas : Measurable (D.indicator fun z ↦
      |gramExchangeJac ξ z - exactExchangeJac ξ z|) := by
    have hcont : ContinuousOn (fun z ↦ |gramExchangeJac ξ z - exactExchangeJac ξ z|) D :=
      ((continuousOn_gramExchangeJac hξ hM hτ hreach).sub
        (continuousOn_exactExchangeJac hξ hM hτ hreach hjac_pos)).abs
    exact measurable_indicator_of_continuousOn hD_meas hcont
  have herr_int : IntegrableOn (fun z ↦ |gramExchangeJac ξ z - exactExchangeJac ξ z|) D muProd := by
    refine (integrable_const (2 * M_J)).integrableOn.mono'
      (herr_meas.aestronglyMeasurable.congr ((ae_restrict_iff' hD_meas).mpr
        (Filter.Eventually.of_forall fun z hz ↦ indicator_of_mem hz _)))
      ((ae_restrict_iff' hD_meas).mpr (Filter.Eventually.of_forall fun z hz ↦ ?_))
    obtain ⟨_, _, hJ_hi, _, hg_hi⟩ := hbd z hz
    rw [Real.norm_eq_abs, abs_abs]
    calc |gramExchangeJac ξ z - exactExchangeJac ξ z|
      _ ≤ |gramExchangeJac ξ z| + |exactExchangeJac ξ z| := abs_sub _ _
      _ ≤ M_J + M_J := add_le_add
          (by rw [abs_of_nonneg (gramExchangeJac_nonneg _ _)]; exact hg_hi)
          (by rw [abs_of_nonneg (exactExchangeJac_nonneg _ _)]; exact hJ_hi)
      _ = 2 * M_J := by ring
  have hh_int : Integrable h_norm (relaxedMeasure V ξ ε) :=
    (integrable_const (τ / Real.sqrt c)).mono' hh_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hh_bd x)
  have hh2_int : Integrable (fun x ↦ h_norm x ^ 2) (relaxedMeasure V ξ ε) :=
    (integrable_const ((τ / Real.sqrt c) ^ 2)).mono' (hh_meas.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (h_norm x)), ← sq_abs (h_norm x)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hh_bd x) 2)
  have hcs : (∫ x, h_norm x ∂(relaxedMeasure V ξ ε)) ^ 2 ≤
      ∫ x, h_norm x ^ 2 ∂(relaxedMeasure V ξ ε) := by
    set μ_r := relaxedMeasure V ξ ε
    set m₁ := ∫ x, h_norm x ∂μ_r
    have hquad : 0 ≤ ∫ x, (h_norm x - m₁) ^ 2 ∂μ_r := integral_nonneg fun _ ↦ sq_nonneg _
    have h12 : Integrable (fun x ↦ 2 * m₁ * h_norm x) μ_r := hh_int.const_mul (2 * m₁)
    have hexp : ∫ x, (h_norm x - m₁) ^ 2 ∂μ_r = (∫ x, h_norm x ^ 2 ∂μ_r) - m₁ ^ 2 := by
      have heq : (fun x ↦ (h_norm x - m₁) ^ 2) =
          fun x ↦ (h_norm x ^ 2 - 2 * m₁ * h_norm x) + m₁ ^ 2 := funext fun x ↦ by ring
      rw [heq, integral_add (f := fun x ↦ h_norm x ^ 2 - 2 * m₁ * h_norm x)
          (g := fun _ ↦ m₁ ^ 2) (hh2_int.sub h12) (integrable_const _),
        integral_sub (f := fun x ↦ h_norm x ^ 2) (g := fun x ↦ 2 * m₁ * h_norm x) hh2_int h12,
        integral_const_mul, integral_const, smul_eq_mul, probReal_univ, one_mul]
      change (∫ x, h_norm x ^ 2 ∂μ_r) - 2 * m₁ * m₁ + m₁ ^ 2 = _
      ring
    linarith
  have hh_sq_eq : ∫ x, h_norm x ^ 2 ∂(relaxedMeasure V ξ ε) =
      ∫ x in tubularDomain (implicitManifold ξ) τ,
        ‖tubularNormalCoord ξ x‖ ^ 2 ∂(relaxedMeasure V ξ ε) := by
    rw [← integral_indicator hT_meas]
    congr 1; ext x
    by_cases hx : x ∈ tubularDomain (implicitManifold ξ) τ <;> simp [h_norm, hx]
  have h1st : ∫ x, h_norm x ∂(relaxedMeasure V ξ ε) ≤ Real.sqrt C₂ * Real.sqrt ε := by
    have hsq_le : (∫ x, h_norm x ∂(relaxedMeasure V ξ ε)) ^ 2 ≤ C₂ * ε :=
      hcs.trans (hh_sq_eq ▸ (hmom2 ε hε).1)
    exact (Real.le_sqrt_of_sq_le hsq_le).trans_eq (Real.sqrt_mul hC₂.le ε)
  have hprod_bound : ∫ z in D, |gramExchangeJac ξ z - exactExchangeJac ξ z| ∂muProd ≤
      ∫ z in D, C_lip * h_norm z.2 ∂muProd := by
    have hint_rhs : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        C_lip * h_norm z.2) muProd := by
      simpa only [one_mul] using (integrable_const (1 : ℝ)).mul_prod (hh_int.const_mul C_lip)
    refine setIntegral_mono_on herr_int hint_rhs.integrableOn hD_meas fun z hz ↦ ?_
    rw [abs_sub_comm, show h_norm z.2 = ‖tubularNormalCoord ξ z.2‖ from
      indicator_of_mem (mem_involutiveTube_iff.mp hz).2.1 _]
    exact (hbd z hz).1
  have hset_le : ∫ z in D, C_lip * h_norm z.2 ∂muProd ≤ ∫ z, C_lip * h_norm z.2 ∂muProd := by
    have hint_rhs : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        C_lip * h_norm z.2) muProd := by
      simpa only [one_mul] using (integrable_const (1 : ℝ)).mul_prod (hh_int.const_mul C_lip)
    refine setIntegral_le_integral hint_rhs (Filter.Eventually.of_forall fun z ↦
      mul_nonneg hC_lip.le ?_)
    by_cases hx : z.2 ∈ tubularDomain (implicitManifold ξ) τ <;> simp [h_norm, hx]
  have hprod_eval : ∫ z, C_lip * h_norm z.2 ∂muProd =
      C_lip * ∫ x, h_norm x ∂(relaxedMeasure V ξ ε) := by
    have heq : (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ C_lip * h_norm z.2) =
        fun z ↦ (1 : ℝ) * (C_lip * h_norm z.2) := funext fun _ ↦ (one_mul _).symm
    rw [heq, integral_prod_mul (μ := targetMeasure V ξ) (ν := relaxedMeasure V ξ ε)
      (fun _ ↦ (1 : ℝ)) (fun x ↦ C_lip * h_norm x), integral_const, smul_eq_mul,
      probReal_univ, mul_one, one_mul, integral_const_mul]
  calc ∫ z in D, |gramExchangeJac ξ z - exactExchangeJac ξ z| ∂muProd
    _ ≤ ∫ z in D, C_lip * h_norm z.2 ∂muProd := hprod_bound
    _ ≤ ∫ z, C_lip * h_norm z.2 ∂muProd := hset_le
    _ = C_lip * ∫ x, h_norm x ∂(relaxedMeasure V ξ ε) := hprod_eval
    _ ≤ C_lip * (Real.sqrt C₂ * Real.sqrt ε) := mul_le_mul_of_nonneg_left h1st hC_lip.le
    _ = (C_lip * Real.sqrt C₂) * Real.sqrt ε := by ring

private lemma abs_min_one_mul_sub_min_one_mul_le {r g e c_J : ℝ}
    (hr : 0 ≤ r) (hg : 0 ≤ g) (hc : 0 < c_J) (he : c_J ≤ e) :
    |min 1 (r * g) - min 1 (r * e)| ≤ (2 / c_J) * |g - e| := by
  by_cases hre : r * e ≤ 2
  · have hr_bd : r ≤ 2 / c_J :=
      calc r = (r * e) / e := by field_simp [(hc.trans_le he).ne']
        _ ≤ 2 / e := div_le_div_of_nonneg_right hre (hc.trans_le he).le
        _ ≤ 2 / c_J := div_le_div_of_nonneg_left (by norm_num) hc he
    have hlip : |min 1 (r * g) - min 1 (r * e)| ≤ |r * g - r * e| := by
      rcases le_total 1 (r * g) with h1 | h1 <;> rcases le_total 1 (r * e) with h2 | h2
      · rw [min_eq_left h1, min_eq_left h2, sub_self, abs_zero]; exact abs_nonneg _
      · rw [min_eq_left h1, min_eq_right h2, abs_of_nonneg (by linarith),
          abs_of_nonneg (by linarith)]; linarith
      · rw [min_eq_right h1, min_eq_left h2, abs_of_nonpos (by linarith),
          abs_of_nonpos (by linarith)]; linarith
      · rw [min_eq_right h1, min_eq_right h2]
    calc |min 1 (r * g) - min 1 (r * e)|
      _ ≤ |r * g - r * e| := hlip
      _ = r * |g - e| := by rw [← mul_sub, abs_mul, abs_of_nonneg hr]
      _ ≤ (2 / c_J) * |g - e| := mul_le_mul_of_nonneg_right hr_bd (abs_nonneg _)
  · push Not at hre
    have he1 : 1 ≤ r * e := by linarith
    by_cases hrg : 1 ≤ r * g
    · rw [min_eq_left hrg, min_eq_left he1, sub_self, abs_zero]
      exact mul_nonneg (by positivity) (abs_nonneg _)
    · push Not at hrg
      have hr_pos : 0 < r := lt_of_le_of_ne hr fun h0 ↦ by simp [← h0] at hre; linarith
      have hge : 2 * g < e := by
        have h1 : r * (2 * g) < r * e := by linarith
        exact lt_of_mul_lt_mul_left h1 hr
      have hdiff : c_J / 2 ≤ |g - e| := by
        rw [abs_sub_comm, abs_of_pos (by linarith)]
        linarith
      have h1_le : 1 ≤ (2 / c_J) * |g - e| :=
        calc (1 : ℝ) = (2 / c_J) * (c_J / 2) := by field_simp [hc.ne']
          _ ≤ (2 / c_J) * |g - e| := mul_le_mul_of_nonneg_left hdiff (by positivity)
      rw [min_eq_right hrg.le, min_eq_left he1, abs_of_nonpos (by linarith), neg_sub]
      have hrg_nn : 0 ≤ r * g := mul_nonneg hr hg
      linarith

theorem gram_approximation_expected_error_of_isCompact
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hM_comp : IsCompact (implicitManifold ξ)) (hV : PotentialAssumptions V)
    (hcoer : ExteriorCoercive ξ) {τ : ℝ} (hτ : 0 < τ)
    (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ))
    (hE_bd : ∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
      ‖normalGrad ξ q v‖ < τ → ‖tangentHessianOp ξ q v‖ ≤ 1 / 2) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧
      ∀ ε ∈ Ioc 0 ε₀,
        ∫ z in involutiveTube ξ τ,
          |gramExchangeJac ξ z - exactExchangeJac ξ z|
          ∂((targetMeasure V ξ).prod (relaxedMeasure V ξ ε)) ≤ C * Real.sqrt ε :=
  gram_approximation_expected_error hξ (ambientHessianAssumptions_of_isCompact hξ hM hM_comp)
    hM hV (tubularSurfaceAssumptions_of_isCompact hξ hM hM_comp hV.smooth.continuous)
    hcoer hτ hreach hE_bd

/-- Weighted acceptance-probability `L¹` error bound for Theorem 4.5:
replacing `exactExchangeJac` by `gramExchangeJac` inside the Metropolis–Hastings acceptance
ratio incurs `O(√ε)` expected error under `Π = μ × π_ε` on `involutiveTube ξ τ`
(valid on non-compact manifolds under `AmbientHessianAssumptions ξ` and
`TubularSurfaceAssumptions V ξ`). -/
theorem gram_approximation_weighted_error
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hamb : AmbientHessianAssumptions ξ)
    (hM : (implicitManifold ξ).Nonempty) (hV : PotentialAssumptions V)
    (hsurf : TubularSurfaceAssumptions V ξ) (hcoer : ExteriorCoercive ξ)
    {τ : ℝ} (hτ : 0 < τ)
    (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ))
    (hE_bd : ∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
      ‖normalGrad ξ q v‖ < τ → ‖tangentHessianOp ξ q v‖ ≤ 1 / 2) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧
      ∀ ε ∈ Ioc 0 ε₀,
        ∫ z in involutiveTube ξ τ,
          |min 1 ((unnormProdDensity V ξ ε (exchangeMap ξ τ z) /
              unnormProdDensity V ξ ε z) * gramExchangeJac ξ z) -
            min 1 ((unnormProdDensity V ξ ε (exchangeMap ξ τ z) /
              unnormProdDensity V ξ ε z) * exactExchangeJac ξ z)|
          ∂((targetMeasure V ξ).prod (relaxedMeasure V ξ ε)) ≤ C * Real.sqrt ε := by
  obtain ⟨ε₀, C_err, hε₀, hC_err, herr⟩ :=
    gram_approximation_expected_error hξ hamb hM hV hsurf hcoer hτ hreach hE_bd
  obtain ⟨_, c_J, M_J, _, hc_J, _, hjac_pos, hbd⟩ :=
    jacobian_bounds_on_involutiveTube hξ hM hsurf.gradient_bound hτ hreach hE_bd
  have : IsProbabilityMeasure (targetMeasure V ξ) :=
    isProbabilityMeasure_targetMeasure_of_integrable hξ hM hV.smooth.continuous
      (hsurf.integrable_exp hξ hV.smooth.continuous)
  let D := involutiveTube ξ τ
  have hD_meas : MeasurableSet D := measurableSet_involutiveTube hξ hM hτ hreach
  refine ⟨ε₀, (2 / c_J) * C_err, hε₀, mul_pos (by positivity) hC_err, fun ε hε ↦ ?_⟩
  have : IsProbabilityMeasure (relaxedMeasure V ξ ε) :=
    isProbabilityMeasure_relaxedMeasure hV hξ.smooth.continuous hε.1
  let muProd := (targetMeasure V ξ).prod (relaxedMeasure V ξ ε)
  let r_fn : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦
    unnormProdDensity V ξ ε (exchangeMap ξ τ z) / unnormProdDensity V ξ ε z
  let F_acc : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦
    |min 1 (r_fn z * gramExchangeJac ξ z) - min 1 (r_fn z * exactExchangeJac ξ z)|
  have hr_meas : Measurable r_fn :=
    ((measurable_unnormProdDensity ε hV.smooth.continuous hξ.smooth.continuous).comp
      (measurable_exchangeMap hξ hM hτ hreach)).div
      (measurable_unnormProdDensity ε hV.smooth.continuous hξ.smooth.continuous)
  have hg_meas : Measurable (D.indicator (gramExchangeJac ξ)) :=
    measurable_indicator_of_continuousOn hD_meas (continuousOn_gramExchangeJac hξ hM hτ hreach)
  have he_meas : Measurable (D.indicator (exactExchangeJac ξ)) :=
    measurable_indicator_of_continuousOn hD_meas
      (continuousOn_exactExchangeJac hξ hM hτ hreach hjac_pos)
  have hF_meas : Measurable (D.indicator F_acc) := by
    have hm1 : Measurable fun z ↦
        |min (1 : ℝ) (r_fn z * D.indicator (gramExchangeJac ξ) z) -
          min (1 : ℝ) (r_fn z * D.indicator (exactExchangeJac ξ) z)| :=
      continuous_abs.measurable.comp
        ((measurable_const.min (hr_meas.mul hg_meas)).sub
          (measurable_const.min (hr_meas.mul he_meas)))
    have heq : D.indicator F_acc = D.indicator fun z ↦
        |min (1 : ℝ) (r_fn z * D.indicator (gramExchangeJac ξ) z) -
          min (1 : ℝ) (r_fn z * D.indicator (exactExchangeJac ξ) z)| := by
      ext z; by_cases hz : z ∈ D <;> simp [F_acc, hz]
    rw [heq]; exact hm1.indicator hD_meas
  have hF_int : IntegrableOn F_acc D muProd := by
    refine (integrable_const (1 : ℝ)).integrableOn.mono'
      (hF_meas.aestronglyMeasurable.congr ((ae_restrict_iff' hD_meas).mpr
        (Filter.Eventually.of_forall fun z hz ↦ indicator_of_mem hz _)))
      ((ae_restrict_iff' hD_meas).mpr (Filter.Eventually.of_forall fun z _ ↦ ?_))
    have hr_nn : 0 ≤ r_fn z := div_nonneg (unnormProdDensity_pos _ _ _ _).le
      (unnormProdDensity_pos _ _ _ _).le
    have h1 : min 1 (r_fn z * gramExchangeJac ξ z) ∈ Icc (0 : ℝ) 1 :=
      ⟨le_min zero_le_one (mul_nonneg hr_nn (gramExchangeJac_nonneg _ _)), min_le_left _ _⟩
    have h2 : min 1 (r_fn z * exactExchangeJac ξ z) ∈ Icc (0 : ℝ) 1 :=
      ⟨le_min zero_le_one (mul_nonneg hr_nn (exactExchangeJac_nonneg _ _)), min_le_left _ _⟩
    rw [Real.norm_eq_abs, abs_abs, abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have herr_int : IntegrableOn (fun z ↦ (2 / c_J) * |gramExchangeJac ξ z - exactExchangeJac ξ z|)
      D muProd := by
    have herr_meas :
        Measurable (D.indicator fun z ↦ |gramExchangeJac ξ z - exactExchangeJac ξ z|) :=
      measurable_indicator_of_continuousOn hD_meas
        ((continuousOn_gramExchangeJac hξ hM hτ hreach).sub
          (continuousOn_exactExchangeJac hξ hM hτ hreach hjac_pos)).abs
    refine ((integrable_const (2 * M_J)).integrableOn.mono'
      (herr_meas.aestronglyMeasurable.congr ((ae_restrict_iff' hD_meas).mpr
        (Filter.Eventually.of_forall fun z hz ↦ indicator_of_mem hz _)))
      ((ae_restrict_iff' hD_meas).mpr (Filter.Eventually.of_forall fun z hz ↦ ?_))).const_mul
      (2 / c_J)
    obtain ⟨_, _, hJ_hi, _, hg_hi⟩ := hbd z hz
    rw [Real.norm_eq_abs, abs_abs]
    calc |gramExchangeJac ξ z - exactExchangeJac ξ z|
      _ ≤ |gramExchangeJac ξ z| + |exactExchangeJac ξ z| := abs_sub _ _
      _ ≤ M_J + M_J := add_le_add
          (by rw [abs_of_nonneg (gramExchangeJac_nonneg _ _)]; exact hg_hi)
          (by rw [abs_of_nonneg (exactExchangeJac_nonneg _ _)]; exact hJ_hi)
      _ = 2 * M_J := by ring
  have hmono : ∫ z in D, F_acc z ∂muProd ≤
      ∫ z in D, (2 / c_J) * |gramExchangeJac ξ z - exactExchangeJac ξ z| ∂muProd := by
    refine setIntegral_mono_on hF_int herr_int hD_meas fun z hz ↦ ?_
    have hr_nn : 0 ≤ r_fn z := div_nonneg (unnormProdDensity_pos _ _ _ _).le
      (unnormProdDensity_pos _ _ _ _).le
    exact abs_min_one_mul_sub_min_one_mul_le hr_nn (gramExchangeJac_nonneg _ _) hc_J (hbd z hz).2.1
  calc ∫ z in D, F_acc z ∂muProd
    _ ≤ ∫ z in D, (2 / c_J) * |gramExchangeJac ξ z - exactExchangeJac ξ z| ∂muProd := hmono
    _ = (2 / c_J) * ∫ z in D, |gramExchangeJac ξ z - exactExchangeJac ξ z| ∂muProd :=
        integral_const_mul _ _
    _ ≤ (2 / c_J) * (C_err * Real.sqrt ε) := mul_le_mul_of_nonneg_left (herr ε hε) (by positivity)
    _ = ((2 / c_J) * C_err) * Real.sqrt ε := by ring

theorem gram_approximation_weighted_error_of_isCompact
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hM_comp : IsCompact (implicitManifold ξ)) (hV : PotentialAssumptions V)
    (hcoer : ExteriorCoercive ξ) {τ : ℝ} (hτ : 0 < τ)
    (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ))
    (hE_bd : ∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
      ‖normalGrad ξ q v‖ < τ → ‖tangentHessianOp ξ q v‖ ≤ 1 / 2) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧
      ∀ ε ∈ Ioc 0 ε₀,
        ∫ z in involutiveTube ξ τ,
          |min 1 ((unnormProdDensity V ξ ε (exchangeMap ξ τ z) /
              unnormProdDensity V ξ ε z) * gramExchangeJac ξ z) -
            min 1 ((unnormProdDensity V ξ ε (exchangeMap ξ τ z) /
              unnormProdDensity V ξ ε z) * exactExchangeJac ξ z)|
          ∂((targetMeasure V ξ).prod (relaxedMeasure V ξ ε)) ≤ C * Real.sqrt ε :=
  gram_approximation_weighted_error hξ (ambientHessianAssumptions_of_isCompact hξ hM hM_comp)
    hM hV (tubularSurfaceAssumptions_of_isCompact hξ hM hM_comp hV.smooth.continuous)
    hcoer hτ hreach hE_bd

/-- **Uniform `√ε`-tube mass and acceptance lower bound** (used in Theorem 4.4 & 4.5): for any
admissible tube radius `τ > 0` and any measurable subset `A ⊆ M` with positive surface measure,
the `√ε`-tube `T_A` over `A` has `relaxedMeasure V ξ ε T_A ≥ c_mass > 0` uniformly for
`ε ∈ Ioc 0 ε₀`, embeds cleanly into `involutiveTube ξ τ`, and enjoys uniform positive lower
bounds on `exactExchangeJac`, `gramExchangeJac`, and the target density ratio. -/
theorem exists_uniform_sqrt_tube_mass_lower_bound
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hM_comp : IsCompact (implicitManifold ξ)) (hV : PotentialAssumptions V)
    (hcoer : ExteriorCoercive ξ) {τ : ℝ} (hτ : 0 < τ)
    (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ))
    (hE_bd : ∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
      ‖normalGrad ξ q v‖ < τ → ‖tangentHessianOp ξ q v‖ ≤ 1 / 2)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA_sub : A ⊆ implicitManifold ξ)
    (hA_meas : MeasurableSet A)
    (hA_pos : 0 < surfaceMeasure n m (implicitManifold ξ) A) :
    ∃ ε₀ r_w c_mass c_acc : ℝ, 0 < ε₀ ∧ 0 < r_w ∧ 0 < c_mass ∧ 0 < c_acc ∧
      ∀ ε ∈ Ioc 0 ε₀,
        let T_A := normalBundleInv ξ ''
          {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) |
            p.1 ∈ A ∧ ‖p.2‖ ≤ r_w * Real.sqrt ε}
        MeasurableSet T_A ∧
        T_A ⊆ tubularDomain (implicitManifold ξ) τ ∧
        (implicitManifold ξ ×ˢ T_A) ⊆ involutiveTube ξ τ ∧
        (∀ x ∈ T_A, tubularProj ξ x ∈ A ∧
          ‖tubularNormalCoord ξ x‖ ≤ r_w * Real.sqrt ε) ∧
        ENNReal.ofReal c_mass ≤ relaxedMeasure V ξ ε T_A ∧
        ∀ z ∈ implicitManifold ξ ×ˢ T_A,
          c_acc ≤ exactExchangeJac ξ z ∧
          c_acc ≤ gramExchangeJac ξ z ∧
          c_acc ≤ unnormProdDensity V ξ ε (exchangeMap ξ τ z) /
            unnormProdDensity V ξ ε z := by
  obtain ⟨q_max, _, hq_max_norm⟩ := hM_comp.exists_isMaxOn hM continuous_norm.continuousOn
  obtain ⟨q_ng, _, hq_ng⟩ := hM_comp.exists_isMaxOn hM
    (continuous_normalGrad hξ.smooth).norm.continuousOn
  let R_M : ℝ := max ‖q_max‖ 1
  let B_grad : ℝ := max ‖normalGrad ξ q_ng‖ 1
  have hR_M : 0 < R_M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hB_grad : 0 < B_grad := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let K_ball : Set (EuclideanSpace ℝ (Fin n)) := closedBall (0 : EuclideanSpace ℝ (Fin n)) (R_M + τ)
  have hK_ne : K_ball.Nonempty := ⟨0, by simp only [K_ball, mem_closedBall, dist_self]; linarith⟩
  have hK_comp : IsCompact K_ball := isCompact_closedBall 0 (R_M + τ)
  obtain ⟨x_Vmax, _, hx_Vmax⟩ := hK_comp.exists_isMaxOn hK_ne hV.smooth.continuous.continuousOn
  obtain ⟨x_Vmin, _, hx_Vmin⟩ := hK_comp.exists_isMinOn hK_ne hV.smooth.continuous.continuousOn
  obtain ⟨x_Lξ, _, hx_Lξ⟩ := hK_comp.exists_isMaxOn hK_ne
    (hξ.smooth.continuous_fderiv (by simp)).norm.continuousOn
  let V_max : ℝ := V x_Vmax
  let V_min : ℝ := V x_Vmin
  let L_ξ : ℝ := ‖fderiv ℝ ξ x_Lξ‖
  have hL_ξ_nn : 0 ≤ L_ξ := norm_nonneg _
  obtain ⟨c_min, _, hc_min, _, hG⟩ := gram_det_bounds_of_isCompact hξ hM hM_comp
  obtain ⟨_, c_J, _, _, hc_J, _, hjac_pos, hbd⟩ :=
    jacobian_bounds_on_involutiveTube hξ hM
      (tubularSurfaceAssumptions_of_isCompact hξ hM hM_comp hV.smooth.continuous).gradient_bound
      hτ hreach hE_bd
  obtain ⟨ε_Z, c₁, c₂, hε_Z, hc₁, hc₂_ge, hZ_bd⟩ :=
    relaxedNormalizer_bounds_of_isCompact hξ hM hM_comp hV hcoer
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc₂_ge
  let μ_S := surfaceMeasure n m (implicitManifold ξ)
  have hA_lt_top : μ_S A < ⊤ := (measure_mono (subset_univ A)).trans_lt
    (surfaceMeasure_univ_lt_top hξ hM_comp)
  let c_A : ℝ := μ_S.real A
  have hc_A : 0 < c_A := ENNReal.toReal_pos hA_pos.ne' hA_lt_top.ne
  let c_ball : ℝ := (volume : Measure (EuclideanSpace ℝ (Fin m))).real (ball 0 1)
  have hc_ball_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin m))).real (ball 0 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin m)) one_pos).ne'
      (measure_ball_lt_top (μ := volume) (x := (0 : EuclideanSpace ℝ (Fin m))) (r := 1)).ne
  let c_J_tub : ℝ := (1 / 2 : ℝ) ^ (n - m) * Real.sqrt c_min
  let c_dens : ℝ := Real.exp (-V_max - (L_ξ * B_grad * 1) ^ 2)
  let c_mass : ℝ := (c_J_tub * c_dens * c_A * (1 : ℝ) ^ m * c_ball) / c₂
  let c_rat : ℝ := Real.exp (-2 * V_max + 2 * V_min - (L_ξ * B_grad * 1) ^ 2)
  let c_acc : ℝ := min c_J c_rat
  have hc_J_tub : 0 < c_J_tub := by positivity
  have hc_dens : 0 < c_dens := Real.exp_pos _
  have hc_mass : 0 < c_mass := by positivity
  have hc_rat : 0 < c_rat := Real.exp_pos _
  have hc_acc : 0 < c_acc := lt_min hc_J hc_rat
  let ε₀ : ℝ := min ε_Z ((τ / (2 * B_grad)) ^ 2)
  have hε₀ : 0 < ε₀ := lt_min hε_Z (sq_pos_of_pos (div_pos hτ (by positivity)))
  obtain ⟨_, hP_cont, hv_cont, _, hleft, hright⟩ :=
    tubular_bijection_of_le_federerReachEdist hξ hM hτ hreach
  have hT_meas : MeasurableSet (tubularDomain (implicitManifold ξ) τ) :=
    measurableSet_tubularDomain _ _
  have hM_mem_K : ∀ q ∈ implicitManifold ξ, q ∈ K_ball := fun q hq ↦ by
    simp only [K_ball, mem_closedBall, dist_zero_right]
    exact (hq_max_norm hq).trans (le_trans (le_max_left _ _) (by linarith))
  have hnb_mem_K : ∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
      ‖normalGrad ξ q v‖ < τ → normalBundleInv ξ (q, v) ∈ K_ball := fun q hq v hv ↦ by
    simp only [K_ball, mem_closedBall, dist_zero_right, normalBundleInv_def]
    calc ‖q + normalGrad ξ q v‖ ≤ ‖q‖ + ‖normalGrad ξ q v‖ := norm_add_le _ _
      _ ≤ R_M + τ := add_le_add ((hq_max_norm hq).trans (le_max_left _ _)) hv.le
  refine ⟨ε₀, 1, c_mass, c_acc, hε₀, one_pos, hc_mass, hc_acc, fun ε hε ↦ ?_⟩
  have hε_Z : ε ∈ Ioc 0 ε_Z := ⟨hε.1, hε.2.trans (min_le_left _ _)⟩
  have hsq_le : Real.sqrt ε ≤ τ / (2 * B_grad) := by
    have h1 : ε ≤ (τ / (2 * B_grad)) ^ 2 := hε.2.trans (min_le_right _ _)
    exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (div_pos hτ (by positivity)).le)
  have hng_small : ∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
      ‖v‖ ≤ 1 * Real.sqrt ε → ‖normalGrad ξ q v‖ < τ := fun q hq v hv ↦ by
    calc ‖normalGrad ξ q v‖ ≤ ‖normalGrad ξ q‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ B_grad * (1 * Real.sqrt ε) := mul_le_mul ((hq_ng hq).trans (le_max_left _ _))
          hv (norm_nonneg _) hB_grad.le
      _ ≤ B_grad * (τ / (2 * B_grad)) :=
          mul_le_mul_of_nonneg_left (by simpa using hsq_le) hB_grad.le
      _ = τ / 2 := by field_simp [hB_grad.ne']
      _ < τ := half_lt_self hτ
  let T_A : Set (EuclideanSpace ℝ (Fin n)) := normalBundleInv ξ ''
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) |
      p.1 ∈ A ∧ ‖p.2‖ ≤ 1 * Real.sqrt ε}
  let S_A : Set (EuclideanSpace ℝ (Fin n)) :=
    {x ∈ tubularDomain (implicitManifold ξ) τ |
      tubularProj ξ x ∈ A ∧ ‖tubularNormalCoord ξ x‖ ≤ 1 * Real.sqrt ε}
  have hTA_eq : T_A = S_A := by
    ext x; constructor
    · rintro ⟨⟨q, v⟩, ⟨hqA, hv⟩, rfl⟩
      obtain ⟨hnb, hP, hv_eq⟩ := hleft (q, v) (hA_sub hqA) (hng_small q (hA_sub hqA) v hv)
      exact ⟨hnb, by simpa [hP] using hqA, by simpa [hv_eq] using hv⟩
    · rintro ⟨hxT, hxA, hxv⟩
      exact ⟨(tubularProj ξ x, tubularNormalCoord ξ x), ⟨hxA, hxv⟩, (hright x hxT).2.2⟩
  have hTA_meas : MeasurableSet T_A := by
    let T_τ := tubularDomain (implicitManifold ξ) τ
    let f : T_τ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) :=
      T_τ.domRestrict fun x ↦ (tubularProj ξ x, tubularNormalCoord ξ x)
    have hf_meas : Measurable f := (hP_cont.prodMk hv_cont).domRestrict.measurable
    have himg : T_A = (Subtype.val : T_τ → EuclideanSpace ℝ (Fin n)) ''
        (f ⁻¹' (A ×ˢ closedBall 0 (1 * Real.sqrt ε))) := by
      rw [hTA_eq]
      ext x
      constructor
      · intro hx
        refine ⟨⟨x, hx.1⟩, ⟨hx.2.1, ?_⟩, rfl⟩
        dsimp only [f, domRestrict_apply]
        rw [mem_closedBall, dist_zero_right]
        exact hx.2.2
      · rintro ⟨⟨y, hyT⟩, ⟨hyA, hyBall⟩, rfl⟩
        dsimp only [f, domRestrict_apply] at hyA hyBall
        rw [mem_closedBall, dist_zero_right] at hyBall
        exact ⟨hyT, hyA, hyBall⟩
    rw [himg]
    exact (MeasurableEmbedding.subtype_coe hT_meas).measurableSet_image.mpr
      (hf_meas (hA_meas.prod measurableSet_closedBall))
  have hTA_sub : T_A ⊆ tubularDomain (implicitManifold ξ) τ := by rw [hTA_eq]; exact fun _ hx ↦ hx.1
  have hTA_props : ∀ x ∈ T_A, tubularProj ξ x ∈ A ∧ ‖tubularNormalCoord ξ x‖ ≤ 1 * Real.sqrt ε := by
    rw [hTA_eq]; exact fun _ hx ↦ hx.2
  have hprod_sub : implicitManifold ξ ×ˢ T_A ⊆ involutiveTube ξ τ := by
    rintro ⟨q, x⟩ ⟨hq, hx⟩
    rw [mem_involutiveTube_iff_norm_normalGrad_lt hξ hM hτ hreach]
    exact ⟨hq, hTA_sub hx, hng_small q hq _ (hTA_props x hx).2⟩
  have hξ_nb_le : ∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
      ‖v‖ ≤ 1 * Real.sqrt ε →
      ‖ξ (normalBundleInv ξ (q, v))‖ ≤ L_ξ * B_grad * 1 * ‖v‖ := fun q hq v hv ↦ by
    have hdiff : ∀ z ∈ K_ball, DifferentiableAt ℝ ξ z := fun z _ ↦
      (hξ.smooth.contDiffAt (x := z)).differentiableAt (by simp)
    have hnb_K := hnb_mem_K q hq v (hng_small q hq v hv)
    have hmv := (convex_closedBall (0 : EuclideanSpace ℝ (Fin n))
      (R_M + τ)).norm_image_sub_le_of_norm_fderiv_le hdiff (fun z hz ↦ hx_Lξ hz)
      (hM_mem_K q hq) hnb_K
    have hnb_sub : normalBundleInv ξ (q, v) - q = normalGrad ξ q v := by
      rw [normalBundleInv_def, add_sub_cancel_left]
    rw [hnb_sub, (mem_implicitManifold_iff).mp hq, sub_zero] at hmv
    calc ‖ξ (normalBundleInv ξ (q, v))‖ ≤ L_ξ * ‖normalGrad ξ q v‖ := hmv
      _ ≤ L_ξ * (B_grad * ‖v‖) := mul_le_mul_of_nonneg_left
          ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right ((hq_ng hq).trans (le_max_left _ _)) (norm_nonneg _)))
          hL_ξ_nn
      _ = L_ξ * B_grad * 1 * ‖v‖ := by ring
  have hmass : ENNReal.ofReal c_mass ≤ relaxedMeasure V ξ ε T_A := by
    have hw_meas := measurable_relaxedWeight ε hV.smooth.continuous hξ.smooth.continuous
    obtain ⟨_, hw_eq⟩ := relaxedNormalizer_lintegral_eq hV hξ.smooth.continuous hε.1
    rw [relaxedMeasure_def, normalizedDensityMeasure_apply _ _ hTA_meas, hw_eq]
    have hnum_eq : ∫⁻ x in T_A, relaxedWeight V ξ ε x ∂volume =
        ∫⁻ x in tubularDomain (implicitManifold ξ) τ,
          T_A.indicator (relaxedWeight V ξ ε) x ∂volume := by
      have h1 : ∫⁻ x in tubularDomain (implicitManifold ξ) τ,
            T_A.indicator (relaxedWeight V ξ ε) x ∂volume =
          ∫⁻ x in T_A ∩ tubularDomain (implicitManifold ξ) τ,
            relaxedWeight V ξ ε x ∂volume :=
        setLIntegral_indicator hTA_meas (relaxedWeight V ξ ε)
      rw [inter_eq_left.mpr hTA_sub] at h1
      exact h1.symm
    have hdis := lintegral_tubularDomain_eq hξ hM hτ hreach hjac_pos
      (hw_meas.indicator hTA_meas)
    rw [hnum_eq, hdis]
    have hinner_mono : ∀ q ∈ A,
        ENNReal.ofReal (c_J_tub * c_dens) *
          (volume : Measure (EuclideanSpace ℝ (Fin m))) (closedBall 0 (1 * Real.sqrt ε)) ≤
        ∫⁻ v in {v : EuclideanSpace ℝ (Fin m) | ‖normalGrad ξ q v‖ < τ},
          ENNReal.ofReal (tubularJac ξ q v) *
            T_A.indicator (relaxedWeight V ξ ε) (normalBundleInv ξ (q, v)) ∂volume := by
      intro q hqA
      have hsub_V : closedBall (0 : EuclideanSpace ℝ (Fin m)) (1 * Real.sqrt ε) ⊆
          {v | ‖normalGrad ξ q v‖ < τ} := fun v hv ↦
        hng_small q (hA_sub hqA) v (by simpa [mem_closedBall, dist_zero_right] using hv)
      calc ENNReal.ofReal (c_J_tub * c_dens) *
            (volume : Measure (EuclideanSpace ℝ (Fin m))) (closedBall 0 (1 * Real.sqrt ε))
        _ = ∫⁻ _v in closedBall (0 : EuclideanSpace ℝ (Fin m)) (1 * Real.sqrt ε),
              ENNReal.ofReal (c_J_tub * c_dens) ∂volume := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ v in closedBall (0 : EuclideanSpace ℝ (Fin m)) (1 * Real.sqrt ε),
              ENNReal.ofReal (tubularJac ξ q v) *
                T_A.indicator (relaxedWeight V ξ ε) (normalBundleInv ξ (q, v)) ∂volume := by
            refine setLIntegral_mono' measurableSet_closedBall fun v hv ↦ ?_
            have hv_le : ‖v‖ ≤ 1 * Real.sqrt ε := by
              simpa [mem_closedBall, dist_zero_right] using hv
            have hnb_mem : normalBundleInv ξ (q, v) ∈ T_A := ⟨(q, v), ⟨hqA, hv_le⟩, rfl⟩
            have hjac_lo : c_J_tub ≤ tubularJac ξ q v := by
              have hdet := det_tangentJacobianOp_bounds hξ (hA_sub hqA)
                (hE_bd q (hA_sub hqA) v (hsub_V hv))
              rw [tubularJac_def, abs_of_pos (lt_of_lt_of_le (by positivity) hdet.1)]
              exact mul_le_mul hdet.1 (Real.sqrt_le_sqrt (hG q (hA_sub hqA)).1)
                (Real.sqrt_nonneg _) (lt_of_lt_of_le (by positivity) hdet.1).le
            have hdens_lo : c_dens ≤
                Real.exp (-V (normalBundleInv ξ (q, v)) -
                  ‖ξ (normalBundleInv ξ (q, v))‖ ^ 2 / ε) := by
              refine Real.exp_le_exp.mpr ?_
              have hV_le : V (normalBundleInv ξ (q, v)) ≤ V_max :=
                hx_Vmax (hnb_mem_K q (hA_sub hqA) v (hsub_V hv))
              have hξ_sq : ‖ξ (normalBundleInv ξ (q, v))‖ ^ 2 / ε ≤ (L_ξ * B_grad * 1) ^ 2 := by
                have h1 := hξ_nb_le q (hA_sub hqA) v hv_le
                have h2 : ‖ξ (normalBundleInv ξ (q, v))‖ ^ 2 ≤
                    (L_ξ * B_grad * 1) ^ 2 * (1 * Real.sqrt ε) ^ 2 := by
                  calc ‖ξ (normalBundleInv ξ (q, v))‖ ^ 2 ≤ (L_ξ * B_grad * 1 * ‖v‖) ^ 2 :=
                        pow_le_pow_left₀ (norm_nonneg _) h1 2
                    _ ≤ (L_ξ * B_grad * 1 * (1 * Real.sqrt ε)) ^ 2 := by gcongr
                    _ = (L_ξ * B_grad * 1) ^ 2 * (1 * Real.sqrt ε) ^ 2 := by ring
                rw [one_mul, Real.sq_sqrt hε.1.le] at h2
                exact (div_le_iff₀ hε.1).mpr (by linarith)
              linarith
            rw [indicator_of_mem hnb_mem, relaxedWeight_def,
              ← ENNReal.ofReal_mul (tubularJac_nonneg _ _ _)]
            exact ENNReal.ofReal_le_ofReal (mul_le_mul hjac_lo hdens_lo hc_dens.le
              (tubularJac_nonneg _ _ _))
        _ ≤ ∫⁻ v in {v : EuclideanSpace ℝ (Fin m) | ‖normalGrad ξ q v‖ < τ},
              ENNReal.ofReal (tubularJac ξ q v) *
                T_A.indicator (relaxedWeight V ξ ε) (normalBundleInv ξ (q, v)) ∂volume :=
            lintegral_mono_set hsub_V
    have houter : ENNReal.ofReal (c_J_tub * c_dens) *
          (volume : Measure (EuclideanSpace ℝ (Fin m))) (closedBall 0 (1 * Real.sqrt ε)) *
          μ_S A ≤
        ∫⁻ q in implicitManifold ξ, ∫⁻ v in {v | ‖normalGrad ξ q v‖ < τ},
          ENNReal.ofReal (tubularJac ξ q v) *
            T_A.indicator (relaxedWeight V ξ ε) (normalBundleInv ξ (q, v)) ∂volume ∂μHE[n - m] := by
      calc ENNReal.ofReal (c_J_tub * c_dens) *
            (volume : Measure (EuclideanSpace ℝ (Fin m))) (closedBall 0 (1 * Real.sqrt ε)) * μ_S A
        _ = (ENNReal.ofReal (c_J_tub * c_dens) *
              (volume : Measure (EuclideanSpace ℝ (Fin m))) (closedBall 0 (1 * Real.sqrt ε))) *
              μHE[n - m] A := by
            rw [show μ_S A = μHE[n - m] A by
              dsimp only [μ_S]
              rw [surfaceMeasure_def, Measure.restrict_apply hA_meas, inter_eq_left.mpr hA_sub]]
        _ = ∫⁻ _q in A, ENNReal.ofReal (c_J_tub * c_dens) *
              (volume : Measure (EuclideanSpace ℝ (Fin m))) (closedBall 0 (1 * Real.sqrt ε))
              ∂μHE[n - m] := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ q in A, ∫⁻ v in {v | ‖normalGrad ξ q v‖ < τ},
              ENNReal.ofReal (tubularJac ξ q v) *
                T_A.indicator (relaxedWeight V ξ ε) (normalBundleInv ξ (q, v)) ∂volume
              ∂μHE[n - m] := setLIntegral_mono' hA_meas hinner_mono
        _ ≤ ∫⁻ q in implicitManifold ξ, ∫⁻ v in {v | ‖normalGrad ξ q v‖ < τ},
              ENNReal.ofReal (tubularJac ξ q v) *
                T_A.indicator (relaxedWeight V ξ ε) (normalBundleInv ξ (q, v)) ∂volume
              ∂μHE[n - m] := lintegral_mono_set hA_sub
    have hball_eq : (volume : Measure (EuclideanSpace ℝ (Fin m))) (closedBall 0 (1 * Real.sqrt ε)) =
        ENNReal.ofReal ((1 : ℝ) ^ m * ε ^ ((m : ℝ) / 2)) *
          (volume : Measure (EuclideanSpace ℝ (Fin m))) (ball 0 1) := by
      rw [Measure.addHaar_closedBall volume (0 : EuclideanSpace ℝ (Fin m))
          (mul_nonneg zero_le_one (Real.sqrt_nonneg ε)),
        finrank_euclideanSpace_fin, mul_pow, one_pow, one_mul, one_mul,
        show (Real.sqrt ε) ^ m = ε ^ ((m : ℝ) / 2) by
          rw [← Real.rpow_natCast, Real.sqrt_eq_rpow, ← Real.rpow_mul hε.1.le]; congr 1; ring]
    have hinv_le : (ENNReal.ofReal (c₂ * ε ^ ((m : ℝ) / 2)))⁻¹ ≤
        (ENNReal.ofReal (relaxedNormalizer V ξ ε))⁻¹ :=
      ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal (hZ_bd ε hε_Z).2)
    have hpow_m : 0 < ε ^ ((m : ℝ) / 2) := Real.rpow_pos_of_pos hε.1 _
    have hprod_eq : (ENNReal.ofReal (c₂ * ε ^ ((m : ℝ) / 2)))⁻¹ *
          (ENNReal.ofReal (c_J_tub * c_dens) *
            (ENNReal.ofReal ((1 : ℝ) ^ m * ε ^ ((m : ℝ) / 2)) *
              (volume : Measure (EuclideanSpace ℝ (Fin m))) (ball 0 1)) * μ_S A) =
        ENNReal.ofReal c_mass := by
      have hμA_eq : μ_S A = ENNReal.ofReal c_A := (ENNReal.ofReal_toReal hA_lt_top.ne).symm
      have hball_fin : (volume : Measure (EuclideanSpace ℝ (Fin m))) (ball 0 1) =
          ENNReal.ofReal c_ball := (ENNReal.ofReal_toReal
        (measure_ball_lt_top (μ := volume) (x := (0 : EuclideanSpace ℝ (Fin m))) (r := 1)).ne).symm
      rw [hμA_eq, hball_fin, ← ENNReal.ofReal_inv_of_pos (mul_pos hc₂ hpow_m),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hc2ne : c₂ ≠ 0 := hc₂.ne'
      have hpowne : ε ^ ((m : ℝ) / 2) ≠ 0 := hpow_m.ne'
      simp only [c_mass]
      field_simp [hc2ne, hpowne]
    calc ENNReal.ofReal c_mass
      _ = (ENNReal.ofReal (c₂ * ε ^ ((m : ℝ) / 2)))⁻¹ *
            (ENNReal.ofReal (c_J_tub * c_dens) *
              ((volume : Measure (EuclideanSpace ℝ (Fin m))) (closedBall 0 (1 * Real.sqrt ε))) *
              μ_S A) := by rw [hball_eq]; exact hprod_eq.symm
      _ ≤ (ENNReal.ofReal (relaxedNormalizer V ξ ε))⁻¹ *
            ∫⁻ q in implicitManifold ξ, ∫⁻ v in {v | ‖normalGrad ξ q v‖ < τ},
              ENNReal.ofReal (tubularJac ξ q v) *
                T_A.indicator (relaxedWeight V ξ ε) (normalBundleInv ξ (q, v)) ∂volume
              ∂μHE[n - m] := mul_le_mul' hinv_le houter
  refine ⟨hTA_meas, hTA_sub, hprod_sub, hTA_props, hmass, fun z hz ↦ ?_⟩
  have hzD : z ∈ involutiveTube ξ τ := hprod_sub hz
  refine ⟨le_trans (min_le_left _ _) (hbd z hzD).2.1,
    le_trans (min_le_left _ _) (hbd z hzD).2.2.2.1, ?_⟩
  refine le_trans (min_le_right _ _) ?_
  rcases hz with ⟨hq, hx⟩
  have hxT := hTA_sub hx
  obtain ⟨hqx, _, hx_eq⟩ := hright z.2 hxT
  set v := tubularNormalCoord ξ z.2
  have hv_le : ‖v‖ ≤ 1 * Real.sqrt ε := (hTA_props z.2 hx).2
  set x' := normalBundleInv ξ (z.1, v)
  have hS : exchangeMap ξ τ z = (tubularProj ξ z.2, x') := exchangeMap_of_mem hzD
  have hx_K : z.2 ∈ K_ball := by
    rw [← hx_eq]; exact hnb_mem_K (tubularProj ξ z.2) hqx v (hng_small _ hqx v hv_le)
  have hx'_K : x' ∈ K_ball := hnb_mem_K z.1 hq v (hng_small z.1 hq v hv_le)
  have hξ_x' : ‖ξ x'‖ ^ 2 / ε ≤ (L_ξ * B_grad * 1) ^ 2 := by
    have h1 := hξ_nb_le z.1 hq v hv_le
    have h2 : ‖ξ x'‖ ^ 2 ≤ (L_ξ * B_grad * 1) ^ 2 * (1 * Real.sqrt ε) ^ 2 := by
      calc ‖ξ x'‖ ^ 2 ≤ (L_ξ * B_grad * 1 * ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ ≤ (L_ξ * B_grad * 1 * (1 * Real.sqrt ε)) ^ 2 := by gcongr
        _ = (L_ξ * B_grad * 1) ^ 2 * (1 * Real.sqrt ε) ^ 2 := by ring
    rw [one_mul, Real.sq_sqrt hε.1.le] at h2
    exact (div_le_iff₀ hε.1).mpr (by linarith)
  rw [hS, unnormProdDensity_def, unnormProdDensity_def, ← Real.exp_add, ← Real.exp_add,
    ← Real.exp_sub]
  refine Real.exp_le_exp.mpr ?_
  have hV1 : V_min ≤ V z.1 := hx_Vmin (hM_mem_K z.1 hq)
  have hV2 : V_min ≤ V z.2 := hx_Vmin hx_K
  have hV3 : V (tubularProj ξ z.2) ≤ V_max := hx_Vmax (hM_mem_K _ hqx)
  have hV4 : V x' ≤ V_max := hx_Vmax hx'_K
  have hξ2 : 0 ≤ ‖ξ z.2‖ ^ 2 / ε := div_nonneg (sq_nonneg _) hε.1.le
  dsimp only
  linarith

end GramApproximationAndTubeMass

end Papers.arxiv_2604_22055
