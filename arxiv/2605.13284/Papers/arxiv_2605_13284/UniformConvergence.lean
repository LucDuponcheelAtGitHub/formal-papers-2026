module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zetai Cen, Chenfei Gu, Jin Zhu, Ting Li,
   Yunxiao Chen, Chengchun Shi, "Learning Perturbations to Extrapolate Your LLM",
   arXiv:2605.13284 (v1), https://arxiv.org/abs/2605.13284. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Instances.Matrix

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.StrongLaw

/-!
# Integral Taylor Expansion and Newey–McFadden Uniform Law of Large Numbers

This module formalizes the integral Taylor expansion and uniform law of large numbers (ULLN) tools
used in the consistency and asymptotic normality proofs of Cen et al. (`arXiv:2605.13284v1`):

1. **Integral Mean-Value / Taylor Expansion** (`sub_eq_integral_fderiv_smul`, Equations (14) &
   (16), lines 1565 & 1655): for a continuously Fréchet-differentiable map `f : E → F` on an open
   convex set `U`, `f x - f y = (∫ t in (0 : ℝ)..1, f' (y + t • (x - y))) (x - y)`.
2. **Newey–McFadden Uniform Law of Large Numbers** (`continuousOn_expect_of_dominated`,
   `ulln_tendstoInMeasure_banach`, `ulln_tendstoInMeasure_euclidean`,
   `ulln_tendstoInMeasure_euclidean_fin`, `ulln_tendstoInMeasure_clm`,
   `ulln_tendstoInMeasure_clm_fin`, Equations (11), (15), (16a), lines 1508, 1577, 1621, 1664):
   continuity of dominated expectations and uniform convergence in probability over compact
   parameter sets for Banach-, Euclidean-, and operator-valued families.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2605_13284

/-! ### 1. Integral Mean-Value / Taylor Expansion -/

section IntegralTaylor

/-- **Integral mean-value / Taylor identity** (Equations (14) & (16), lines 1565 & 1655):
if `f : E → F` has continuous Fréchet derivative `f'` on a convex set `U`, then for all
`x, y ∈ U`, `f x - f y = (∫ t in (0 : ℝ)..1, f' (y + t • (x - y))) (x - y)`. -/
theorem sub_eq_integral_fderiv_smul
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {U : Set E} (hU_conv : Convex ℝ U)
    {f : E → F} {f' : E → E →L[ℝ] F}
    (hf : ∀ x ∈ U, HasFDerivAt f (f' x) x)
    (hf' : ContinuousOn f' U)
    {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    f x - f y = (∫ t in (0 : ℝ)..1, f' (y + t • (x - y))) (x - y) := by
  let γ : ℝ → E := fun t ↦ y + t • (x - y)
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hγ_mem : ∀ t ∈ Set.uIcc (0 : ℝ) 1, γ t ∈ U := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hlin : γ t = (1 - t) • y + t • x := by dsimp only [γ]; module
    rw [hlin]
    exact hU_conv hy hx (by linarith [ht.1, ht.2]) ht.1 (by ring)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (x - y) t := fun t ↦ by
    simpa [γ] using ((hasDerivAt_id t).smul_const (x - y)).const_add y
  have hcomp_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (f ∘ γ) ((f' (γ t)) (x - y)) t :=
    fun t ht ↦ (hf (γ t) (hγ_mem t ht)).comp_hasDerivAt t (hγ_deriv t)
  have hf'_cont : ContinuousOn (fun t ↦ f' (γ t)) (Set.uIcc (0 : ℝ) 1) :=
    hf'.comp hγ_cont.continuousOn hγ_mem
  have hf'_int : IntervalIntegrable (fun t ↦ f' (γ t)) volume 0 1 := hf'_cont.intervalIntegrable
  have hf'_apply_int : IntervalIntegrable (fun t ↦ (f' (γ t)) (x - y)) volume 0 1 :=
    (hf'_cont.clm_apply continuousOn_const).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hcomp_deriv hf'_apply_int
  have h1 : (f ∘ γ) 1 = f x := by
    change f (y + (1 : ℝ) • (x - y)) = f x
    congr 1; module
  have h0 : (f ∘ γ) 0 = f y := by simp [γ]
  rw [h1, h0] at hftc
  have hcomm := (ContinuousLinearMap.apply ℝ F (x - y)).intervalIntegral_comp_comm hf'_int
  exact hftc.symm.trans hcomm

end IntegralTaylor

/-! ### 2. Newey–McFadden Uniform Law of Large Numbers -/

section NeweyMcFaddenULLN

/-- Continuity of dominated expectations `γ ↦ ∫ ω, g γ (Z 0 ω) ∂P` on `K` (Newey & McFadden 1994,
Lemma 2.4(a), lines 1508 & 1621). -/
theorem continuousOn_expect_of_dominated
    {Ω 𝓏 Θ F : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓏]
    [TopologicalSpace Θ] [FirstCountableTopology Θ]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F]
    {P : Measure Ω} {K : Set Θ} {Z : ℕ → Ω → 𝓏} {g : Θ → 𝓏 → F} {D : 𝓏 → ℝ}
    (hZ0 : AEMeasurable (Z 0) P)
    (hg_cont : ∀ z, ContinuousOn (fun γ ↦ g γ z) K)
    (hg_meas : ∀ γ ∈ K, Measurable (fun z ↦ g γ z))
    (hD_int : Integrable D (P.map (Z 0)))
    (hg_bound : ∀ γ ∈ K, ∀ z, ‖g γ z‖ ≤ D z) :
    ContinuousOn (fun γ ↦ ∫ ω, g γ (Z 0 ω) ∂P) K := by
  have hD_ω : Integrable (fun ω ↦ D (Z 0 ω)) P :=
    (integrable_map_measure hD_int.aestronglyMeasurable hZ0).mp hD_int
  exact MeasureTheory.continuousOn_of_dominated
    (fun γ hγ ↦ ((hg_meas γ hγ).comp_aemeasurable hZ0).aestronglyMeasurable)
    (fun γ hγ ↦ ae_of_all P fun ω ↦ hg_bound γ hγ (Z 0 ω))
    hD_ω
    (ae_of_all P fun ω ↦ hg_cont (Z 0 ω))

private lemma exists_countable_dense_subset_of_isCompact
    {Θ : Type*} [PseudoMetricSpace Θ] {K : Set Θ} (hK : IsCompact K) :
    ∃ D₀ : Set Θ, D₀.Countable ∧ D₀ ⊆ K ∧ K ⊆ closure D₀ := by
  have hnet : ∀ k : ℕ, ∃ F : Set Θ, F.Finite ∧ F ⊆ K ∧
      K ⊆ ⋃ c ∈ F, Metric.ball c ((k : ℝ) + 1)⁻¹ := fun k ↦ by
    obtain ⟨F, hFsub, hFfin, hFcov⟩ :=
      Metric.finite_approx_of_totallyBounded hK.totallyBounded ((k : ℝ) + 1)⁻¹ (by positivity)
    exact ⟨F, hFfin, hFsub, hFcov⟩
  choose F hF_fin hF_sub hF_cov using hnet
  refine ⟨⋃ k : ℕ, F k, Set.countable_iUnion fun k ↦ (hF_fin k).countable,
    Set.iUnion_subset hF_sub, fun p hp ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨c, hcF, hpc⟩ := Set.mem_iUnion₂.mp (hF_cov k hp)
  refine ⟨c, Set.mem_iUnion.mpr ⟨k, hcF⟩, ?_⟩
  have hlt : dist p c < ((k : ℝ) + 1)⁻¹ := Metric.mem_ball.mp hpc
  rw [one_div] at hk
  exact hlt.trans hk

private lemma measureReal_biUnion_finset_le
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) (E : ι → Set Ω) :
    P.real (⋃ i ∈ s, E i) ≤ ∑ i ∈ s, P.real (E i) := by
  classical
  exact Finset.induction_on s (by simp) fun a s has ih ↦ by
    rw [Finset.set_biUnion_insert, Finset.sum_insert has]
    exact (measureReal_union_le _ _).trans (add_le_add le_rfl ih)

private lemma tendsto_probReal_norm_sub_ge_zero
    {Ω F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → F} {μ : F}
    (hmeas : ∀ n, AEStronglyMeasurable (X n) P)
    (hae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop (𝓝 μ))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ P.real {ω | δ ≤ ‖X n ω - μ‖}) atTop (𝓝 0) := by
  have htim := MeasureTheory.tendstoInMeasure_of_tendsto_ae hmeas hae
  have hnorm := (MeasureTheory.tendstoInMeasure_iff_norm.mp htim) δ hδ
  have hreal := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hnorm
  simpa only [Measure.real, ENNReal.toReal_zero, Function.comp_def] using hreal

private def localModulus
    {𝓏 Θ F : Type*} [PseudoMetricSpace Θ] [NormedAddCommGroup F]
    (g : Θ → 𝓏 → F) (D₀ : Set Θ) (k : ℕ) (γ₀ : Θ) (z : 𝓏) : ℝ :=
  sSup ((fun γ ↦ ‖g γ z - g γ₀ z‖) '' (D₀ ∩ Metric.ball γ₀ (((k : ℝ) + 1)⁻¹)))

private lemma localModulus_nonneg_and_le
    {𝓏 Θ F : Type*} [PseudoMetricSpace Θ] [NormedAddCommGroup F]
    {K D₀ : Set Θ} (hD0_sub : D₀ ⊆ K) (hD0_dense : K ⊆ closure D₀)
    {g : Θ → 𝓏 → F} {D : 𝓏 → ℝ}
    (hg_bound : ∀ γ ∈ K, ∀ z, ‖g γ z‖ ≤ D z)
    (k : ℕ) {γ₀ : Θ} (hγ₀ : γ₀ ∈ K) (z : 𝓏) :
    0 ≤ localModulus g D₀ k γ₀ z ∧ localModulus g D₀ k γ₀ z ≤ 2 * D z := by
  let S := D₀ ∩ Metric.ball γ₀ (((k : ℝ) + 1)⁻¹)
  obtain ⟨c₀, hcD, hcd⟩ :=
    Metric.mem_closure_iff.mp (hD0_dense hγ₀) (((k : ℝ) + 1)⁻¹) (by positivity)
  have hc₀ : c₀ ∈ S := ⟨hcD, by simpa only [Metric.mem_ball, dist_comm] using hcd⟩
  have hle_2D : ∀ y ∈ (fun γ ↦ ‖g γ z - g γ₀ z‖) '' S, y ≤ 2 * D z := by
    rintro _ ⟨γ, hγS, rfl⟩
    calc ‖g γ z - g γ₀ z‖ ≤ ‖g γ z‖ + ‖g γ₀ z‖ := norm_sub_le _ _
      _ ≤ D z + D z := add_le_add (hg_bound γ (hD0_sub hγS.1) z) (hg_bound γ₀ hγ₀ z)
      _ = 2 * D z := by ring
  exact ⟨(norm_nonneg _).trans (le_csSup ⟨2 * D z, hle_2D⟩ ⟨c₀, hc₀, rfl⟩),
    csSup_le ⟨_, c₀, hc₀, rfl⟩ hle_2D⟩

private lemma measurable_localModulus
    {𝓏 Θ F : Type*} [MeasurableSpace 𝓏] [PseudoMetricSpace Θ]
    [NormedAddCommGroup F] [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F]
    {K D₀ : Set Θ} (hD0_count : D₀.Countable) (hD0_sub : D₀ ⊆ K)
    {g : Θ → 𝓏 → F} (hg_meas : ∀ γ ∈ K, Measurable (fun z ↦ g γ z))
    (k : ℕ) {γ₀ : Θ} (hγ₀ : γ₀ ∈ K) :
    Measurable (localModulus g D₀ k γ₀) := by
  let S := D₀ ∩ Metric.ball γ₀ (((k : ℝ) + 1)⁻¹)
  have : Countable S := (hD0_count.mono Set.inter_subset_left).to_subtype
  have h_eq : localModulus g D₀ k γ₀ = fun z ↦ ⨆ γ : S, ‖g γ.1 z - g γ₀ z‖ := by
    ext z; dsimp only [localModulus]; rw [sSup_image']
  rw [h_eq]
  exact Measurable.iSup fun γ : S ↦
    ((hg_meas γ.1 (hD0_sub γ.2.1)).sub (hg_meas γ₀ hγ₀)).norm

private lemma le_localModulus_of_mem_ball
    {𝓏 Θ F : Type*} [PseudoMetricSpace Θ] [NormedAddCommGroup F]
    {K D₀ : Set Θ} (hD0_sub : D₀ ⊆ K) (hD0_dense : K ⊆ closure D₀)
    {g : Θ → 𝓏 → F} {D : 𝓏 → ℝ}
    (hg_cont : ∀ z, ContinuousOn (fun γ ↦ g γ z) K)
    (hg_bound : ∀ γ ∈ K, ∀ z, ‖g γ z‖ ≤ D z)
    (k : ℕ) {γ₀ : Θ} (hγ₀ : γ₀ ∈ K) {γ : Θ}
    (hγ : γ ∈ K ∩ Metric.ball γ₀ (((k : ℝ) + 1)⁻¹)) (z : 𝓏) :
    ‖g γ z - g γ₀ z‖ ≤ localModulus g D₀ k γ₀ z := by
  by_contra! hlt
  have hcont_diff : ContinuousOn (fun t ↦ ‖g t z - g γ₀ z‖) K :=
    ((hg_cont z).sub continuousOn_const).norm
  have hopen_rel : IsOpen {t : ↥K | localModulus g D₀ k γ₀ z < ‖g t.1 z - g γ₀ z‖} :=
    isOpen_lt continuous_const hcont_diff.domRestrict
  rw [isOpen_induced_iff] at hopen_rel
  obtain ⟨U, hU_open, hU_eq⟩ := hopen_rel
  let V : Set Θ := U ∩ Metric.ball γ₀ (((k : ℝ) + 1)⁻¹)
  have hV_open : IsOpen V := hU_open.inter Metric.isOpen_ball
  have hγ_U : γ ∈ U := by
    have : (⟨γ, hγ.1⟩ : ↥K) ∈ {t : ↥K | localModulus g D₀ k γ₀ z < ‖g t.1 z - g γ₀ z‖} := hlt
    rw [← hU_eq] at this; exact this
  obtain ⟨δ, hδ_pos, hball_sub⟩ := Metric.isOpen_iff.mp hV_open γ ⟨hγ_U, hγ.2⟩
  obtain ⟨c, hcD, hc_dist⟩ := Metric.mem_closure_iff.mp (hD0_dense hγ.1) δ hδ_pos
  have hc_in_V : c ∈ V := hball_sub (by simpa only [Metric.mem_ball, dist_comm] using hc_dist)
  have hcS : c ∈ D₀ ∩ Metric.ball γ₀ (((k : ℝ) + 1)⁻¹) := ⟨hcD, hc_in_V.2⟩
  have hc_gt : localModulus g D₀ k γ₀ z < ‖g c z - g γ₀ z‖ := by
    have hc_mem : (⟨c, hD0_sub hcD⟩ : ↥K) ∈ (Subtype.val ⁻¹' U : Set ↥K) := hc_in_V.1
    rw [hU_eq] at hc_mem; exact hc_mem
  have hbdd :
      BddAbove ((fun t ↦ ‖g t z - g γ₀ z‖) '' (D₀ ∩ Metric.ball γ₀ (((k : ℝ) + 1)⁻¹))) :=
    ⟨2 * D z, by
      rintro _ ⟨s, hsS, rfl⟩
      calc ‖g s z - g γ₀ z‖ ≤ ‖g s z‖ + ‖g γ₀ z‖ := norm_sub_le _ _
        _ ≤ D z + D z := add_le_add (hg_bound s (hD0_sub hsS.1) z) (hg_bound γ₀ hγ₀ z)
        _ = 2 * D z := by ring⟩
  dsimp only [localModulus] at hc_gt
  linarith [le_csSup hbdd ⟨c, hcS, rfl⟩]

private lemma tendsto_integral_localModulus_zero
    {Ω 𝓏 Θ F : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓏] [PseudoMetricSpace Θ]
    [NormedAddCommGroup F] [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F]
    {P : Measure Ω} {K D₀ : Set Θ} (hD0_count : D₀.Countable) (hD0_sub : D₀ ⊆ K)
    (hD0_dense : K ⊆ closure D₀) {Z : ℕ → Ω → 𝓏} (hZ0 : AEMeasurable (Z 0) P)
    {g : Θ → 𝓏 → F} (hg_cont : ∀ z, ContinuousOn (fun γ ↦ g γ z) K)
    (hg_meas : ∀ γ ∈ K, Measurable (fun z ↦ g γ z))
    {D : 𝓏 → ℝ} (hD_ω : Integrable (fun ω ↦ D (Z 0 ω)) P)
    (hg_bound : ∀ γ ∈ K, ∀ z, ‖g γ z‖ ≤ D z)
    {γ₀ : Θ} (hγ₀ : γ₀ ∈ K) :
    Tendsto (fun k ↦ ∫ ω, localModulus g D₀ k γ₀ (Z 0 ω) ∂P) atTop (𝓝 0) := by
  have hpt : ∀ z, Tendsto (fun k ↦ localModulus g D₀ k γ₀ z) atTop (𝓝 0) := fun z ↦ by
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.continuousOn_iff.mp (hg_cont z) γ₀ hγ₀ (η / 2) (by positivity)
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ_pos
    rw [one_div] at hN
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (localModulus_nonneg_and_le hD0_sub hD0_dense hg_bound k hγ₀ z).1]
    obtain ⟨c, hcD, hcd⟩ :=
      Metric.mem_closure_iff.mp (hD0_dense hγ₀) (((k : ℝ) + 1)⁻¹) (by positivity)
    have hSne : (D₀ ∩ Metric.ball γ₀ (((k : ℝ) + 1)⁻¹)).Nonempty :=
      ⟨c, hcD, by simpa only [Metric.mem_ball, dist_comm] using hcd⟩
    have hle : localModulus g D₀ k γ₀ z ≤ η / 2 := by
      refine csSup_le (hSne.image (fun γ ↦ ‖g γ z - g γ₀ z‖)) ?_
      rintro _ ⟨γ, hγS, rfl⟩
      have h1 : dist γ γ₀ < ((k : ℝ) + 1)⁻¹ := Metric.mem_ball.mp hγS.2
      have h2 : ((k : ℝ) + 1)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ := by gcongr
      have hd : dist (g γ z) (g γ₀ z) < η / 2 :=
        hδ γ (hD0_sub hγS.1) (h1.trans (h2.trans_lt hN))
      rw [dist_eq_norm] at hd
      exact hd.le
    linarith
  rw [← (integral_zero Ω ℝ (μ := P))]
  refine tendsto_integral_of_dominated_convergence (fun ω ↦ 2 * D (Z 0 ω))
    (fun k ↦ ((measurable_localModulus hD0_count hD0_sub hg_meas k hγ₀).comp_aemeasurable
      hZ0).aestronglyMeasurable)
    (hD_ω.const_mul 2)
    (fun k ↦ ae_of_all P fun ω ↦ by
      have hb := localModulus_nonneg_and_le hD0_sub hD0_dense hg_bound k hγ₀ (Z 0 ω)
      rw [Real.norm_of_nonneg hb.1]; exact hb.2)
    (ae_of_all P fun ω ↦ hpt (Z 0 ω))

private lemma tendsto_probReal_sampleAvg_sub_ge_zero
    {Ω 𝓏 F : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓏]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → 𝓏} (hindep : Pairwise fun i j ↦ Z i ⟂ᵢ[P] Z j)
    (hident : ∀ i, IdentDistrib (Z i) (Z 0) P P)
    {h : 𝓏 → F} (hm : Measurable h) (hint : Integrable (fun ω ↦ h (Z 0 ω)) P)
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ P.real {ω | δ ≤
      ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, h (Z i ω) - ∫ ω', h (Z 0 ω') ∂P‖}) atTop (𝓝 0) :=
  tendsto_probReal_norm_sub_ge_zero
    (fun n ↦ (((Finset.range n).aemeasurable_fun_sum fun i _ ↦
      hm.comp_aemeasurable (hident i).aemeasurable_fst).const_smul (n : ℝ)⁻¹).aestronglyMeasurable)
    (ProbabilityTheory.strong_law_ae (fun i ω ↦ h (Z i ω)) hint
      (fun _ _ hij ↦ (hindep hij).comp hm hm) (fun i ↦ (hident i).comp hm)) hδ

private lemma ulln_finite_cover_step
    {Ω 𝓏 Θ F : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓏]
    [PseudoMetricSpace Θ]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {K D₀ : Set Θ} (hKne : K.Nonempty) (hD0_count : D₀.Countable)
    (hD0_sub : D₀ ⊆ K) (hD0_dense : K ⊆ closure D₀)
    {Z : ℕ → Ω → 𝓏}
    (hindep : Pairwise fun i j ↦ Z i ⟂ᵢ[P] Z j)
    (hident : ∀ i, IdentDistrib (Z i) (Z 0) P P)
    {g : Θ → 𝓏 → F}
    (hg_cont : ∀ z, ContinuousOn (fun γ ↦ g γ z) K)
    (hg_meas : ∀ γ ∈ K, Measurable (fun z ↦ g γ z))
    {D : 𝓏 → ℝ} (hD_ω : Integrable (fun ω ↦ D (Z 0 ω)) P)
    (hg_bound : ∀ γ ∈ K, ∀ z, ‖g γ z‖ ≤ D z)
    (hg_int : ∀ γ ∈ K, Integrable (fun ω ↦ g γ (Z 0 ω)) P)
    {ε : ℝ} (hε : 0 < ε)
    (C : Finset Θ) (hCK : (C : Set Θ) ⊆ K)
    (kC : Θ → ℕ) (ρC : Θ → ℝ)
    (hC_cov : K ⊆ ⋃ γ₀ ∈ C, Metric.ball γ₀ (ρC γ₀))
    (hk_mean : ∀ γ₀ ∈ C, (∫ ω, localModulus g D₀ (kC γ₀) γ₀ (Z 0 ω) ∂P) < ε / 8)
    (hρ_prop : ∀ γ₀ ∈ C, ∀ γ ∈ K ∩ Metric.ball γ₀ (ρC γ₀),
      γ ∈ K ∩ Metric.ball γ₀ (((kC γ₀ : ℝ) + 1)⁻¹) ∧
        ‖(∫ ω, g γ (Z 0 ω) ∂P) - ∫ ω, g γ₀ (Z 0 ω) ∂P‖ < ε / 4) :
    Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ sSup ((fun γ ↦
      ‖(n : ℝ)⁻¹ • (∑ i ∈ Finset.range n, g γ (Z i ω)) -
        ∫ ω', g γ (Z 0 ω') ∂P‖) '' K)}) atTop (𝓝 0) := by
  have hZ0 : AEMeasurable (Z 0) P := (hident 0).aemeasurable_fst
  let avgG : ℕ → Θ → Ω → F := fun n γ ω ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, g γ (Z i ω)
  let μG : Θ → F := fun γ ↦ ∫ ω', g γ (Z 0 ω') ∂P
  let W : Θ → 𝓏 → ℝ := fun γ₀ z ↦ localModulus g D₀ (kC γ₀) γ₀ z
  let avgW : ℕ → Θ → Ω → ℝ := fun n γ₀ ω ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, W γ₀ (Z i ω)
  let μW : Θ → ℝ := fun γ₀ ↦ ∫ ω', W γ₀ (Z 0 ω') ∂P
  have hsub_union : ∀ n : ℕ,
      {ω | ε ≤ sSup ((fun γ ↦ ‖avgG n γ ω - μG γ‖) '' K)} ⊆
        (⋃ γ₀ ∈ C, {ω | ε / 4 ≤ ‖avgW n γ₀ ω - μW γ₀‖}) ∪
        (⋃ γ₀ ∈ C, {ω | ε / 4 ≤ ‖avgG n γ₀ ω - μG γ₀‖}) := by
    intro n ω hω; by_contra hnot
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists, not_le] at hnot
    have hsup_lt : sSup ((fun γ ↦ ‖avgG n γ ω - μG γ‖) '' K) ≤ (7 / 8) * ε := by
      refine csSup_le (hKne.image _) ?_
      rintro _ ⟨γ, hγK, rfl⟩
      obtain ⟨γ₀, hγ₀C, hγ_ball⟩ := Set.mem_iUnion₂.mp (hC_cov hγK)
      have hγ₀K : γ₀ ∈ K := hCK hγ₀C
      have hp := hρ_prop γ₀ hγ₀C γ ⟨hγK, hγ_ball⟩
      have hW_step : ‖avgG n γ ω - avgG n γ₀ ω‖ ≤ avgW n γ₀ ω := by
        dsimp only [avgG, avgW, W]
        rw [← smul_sub, ← Finset.sum_sub_distrib, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)), smul_eq_mul]
        exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
          le_localModulus_of_mem_ball hD0_sub hD0_dense hg_cont hg_bound (kC γ₀) hγ₀K hp.1
            (Z i ω)))
          (inv_nonneg.mpr (Nat.cast_nonneg n))
      have hW_tri : avgW n γ₀ ω ≤ ‖avgW n γ₀ ω - μW γ₀‖ + μW γ₀ := by
        rw [Real.norm_eq_abs]; linarith [le_abs_self (avgW n γ₀ ω - μW γ₀)]
      have htri : ‖avgG n γ ω - μG γ‖ ≤
          ‖avgG n γ ω - avgG n γ₀ ω‖ + ‖avgG n γ₀ ω - μG γ₀‖ + ‖μG γ₀ - μG γ‖ := by
        rw [show avgG n γ ω - μG γ =
            (avgG n γ ω - avgG n γ₀ ω) + (avgG n γ₀ ω - μG γ₀) + (μG γ₀ - μG γ) by abel]
        exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      rw [norm_sub_rev (μG γ₀) (μG γ)] at htri
      linarith [hnot.1 γ₀ hγ₀C, hnot.2 γ₀ hγ₀C, hk_mean γ₀ hγ₀C, hp.2]
    linarith [show ε ≤ sSup ((fun γ ↦ ‖avgG n γ ω - μG γ‖) '' K) from hω]
  have htermW_tendsto : ∀ γ₀ ∈ C,
      Tendsto (fun n : ℕ ↦ P.real {ω | ε / 4 ≤ ‖avgW n γ₀ ω - μW γ₀‖}) atTop (𝓝 0) :=
    fun γ₀ hγ₀C ↦ tendsto_probReal_sampleAvg_sub_ge_zero hindep hident
      (measurable_localModulus hD0_count hD0_sub hg_meas (kC γ₀) (hCK hγ₀C))
      ((hD_ω.const_mul 2).mono' ((measurable_localModulus hD0_count hD0_sub hg_meas (kC γ₀)
        (hCK hγ₀C)).comp_aemeasurable hZ0).aestronglyMeasurable (ae_of_all P fun ω ↦ by
        have hb := localModulus_nonneg_and_le hD0_sub hD0_dense hg_bound (kC γ₀) (hCK hγ₀C) (Z 0 ω)
        rw [Real.norm_of_nonneg hb.1]; exact hb.2)) (by positivity)
  have htermG_tendsto : ∀ γ₀ ∈ C,
      Tendsto (fun n : ℕ ↦ P.real {ω | ε / 4 ≤ ‖avgG n γ₀ ω - μG γ₀‖}) atTop (𝓝 0) :=
    fun γ₀ hγ₀C ↦ tendsto_probReal_sampleAvg_sub_ge_zero hindep hident
      (hg_meas γ₀ (hCK hγ₀C)) (hg_int γ₀ (hCK hγ₀C)) (by positivity)
  have hub_tendsto : Tendsto (fun n : ℕ ↦
      (∑ γ₀ ∈ C, P.real {ω | ε / 4 ≤ ‖avgW n γ₀ ω - μW γ₀‖}) +
      (∑ γ₀ ∈ C, P.real {ω | ε / 4 ≤ ‖avgG n γ₀ ω - μG γ₀‖})) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero, add_zero] using
      (tendsto_finsetSum C htermW_tendsto).add (tendsto_finsetSum C htermG_tendsto)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hub_tendsto
    (fun _ ↦ measureReal_nonneg) fun n ↦
    (measureReal_mono (hsub_union n) (measure_ne_top P _)).trans
      ((measureReal_union_le _ _).trans
        (add_le_add (measureReal_biUnion_finset_le C _) (measureReal_biUnion_finset_le C _)))

/-- General Banach-space Newey–McFadden Uniform Law of Large Numbers on compact metric sets. -/
theorem ulln_tendstoInMeasure_banach
    {Ω 𝓏 Θ F : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓏]
    [PseudoMetricSpace Θ]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {K : Set Θ} (hK : IsCompact K)
    {Z : ℕ → Ω → 𝓏}
    (hindep : Pairwise fun i j ↦ Z i ⟂ᵢ[P] Z j)
    (hident : ∀ i, IdentDistrib (Z i) (Z 0) P P)
    {g : Θ → 𝓏 → F}
    (hg_cont : ∀ z, ContinuousOn (fun γ ↦ g γ z) K)
    (hg_meas : ∀ γ ∈ K, Measurable (fun z ↦ g γ z))
    {D : 𝓏 → ℝ} (hD_int : Integrable D (P.map (Z 0)))
    (hg_bound : ∀ γ ∈ K, ∀ z, ‖g γ z‖ ≤ D z) :
    ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ sSup ((fun γ ↦
      ‖(n : ℝ)⁻¹ • (∑ i ∈ Finset.range n, g γ (Z i ω)) -
        ∫ ω', g γ (Z 0 ω') ∂P‖) '' K)}) atTop (𝓝 0) := by
  classical
  intro ε hε
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp [hε.not_ge]
  have hZ0 : AEMeasurable (Z 0) P := (hident 0).aemeasurable_fst
  have hD_ω : Integrable (fun ω ↦ D (Z 0 ω)) P :=
    (integrable_map_measure hD_int.aestronglyMeasurable hZ0).mp hD_int
  have hg_int : ∀ γ ∈ K, Integrable (fun ω ↦ g γ (Z 0 ω)) P := fun γ hγ ↦
    hD_ω.mono' ((hg_meas γ hγ).comp_aemeasurable hZ0).aestronglyMeasurable
      (ae_of_all P fun ω ↦ hg_bound γ hγ (Z 0 ω))
  have hμg_cont : ContinuousOn (fun γ ↦ ∫ ω, g γ (Z 0 ω) ∂P) K :=
    continuousOn_expect_of_dominated hZ0 hg_cont hg_meas hD_int hg_bound
  obtain ⟨D₀, hD0_count, hD0_sub, hD0_dense⟩ := exists_countable_dense_subset_of_isCompact hK
  have hlocal : ∀ γ₀ ∈ K, ∃ k₀ : ℕ, ∃ ρ₀ > 0,
      (∫ ω, localModulus g D₀ k₀ γ₀ (Z 0 ω) ∂P) < ε / 8 ∧
      ∀ γ ∈ K ∩ Metric.ball γ₀ ρ₀,
        γ ∈ K ∩ Metric.ball γ₀ (((k₀ : ℝ) + 1)⁻¹) ∧
          ‖(∫ ω, g γ (Z 0 ω) ∂P) - ∫ ω, g γ₀ (Z 0 ω) ∂P‖ < ε / 4 := by
    intro γ₀ hγ₀
    have hint_lim := tendsto_integral_localModulus_zero hD0_count hD0_sub hD0_dense
      hZ0 hg_cont hg_meas hD_ω hg_bound hγ₀
    obtain ⟨k₀, hk₀⟩ := ((tendsto_order.1 hint_lim).2 (ε / 8) (by positivity)).exists
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousOn_iff.mp hμg_cont γ₀ hγ₀ (ε / 4) (by positivity)
    refine ⟨k₀, min (((k₀ : ℝ) + 1)⁻¹) δ₀, lt_min (by positivity) hδ₀_pos, hk₀, fun γ hγ ↦ ?_⟩
    have hball_lt : dist γ γ₀ < min (((k₀ : ℝ) + 1)⁻¹) δ₀ := Metric.mem_ball.mp hγ.2
    refine ⟨⟨hγ.1, Metric.mem_ball.mpr (hball_lt.trans_le (min_le_left _ _))⟩, ?_⟩
    have hd := hδ₀ γ hγ.1 (hball_lt.trans_le (min_le_right _ _))
    rwa [dist_eq_norm] at hd
  choose k_of ρ_of hρ_pos hk_int hρ_prop using fun γ₀ : ↥K ↦ hlocal γ₀.1 γ₀.2
  let kC : Θ → ℕ := fun γ₀ ↦ if h : γ₀ ∈ K then k_of ⟨γ₀, h⟩ else 0
  let ρC : Θ → ℝ := fun γ₀ ↦ if h : γ₀ ∈ K then ρ_of ⟨γ₀, h⟩ else 1
  have hcov : K ⊆ ⋃ γ₀ ∈ K, Metric.ball γ₀ (ρC γ₀) := fun γ hγ ↦
    Set.mem_biUnion hγ (by
      dsimp only [ρC]; rw [dite_eq_left hγ]; exact Metric.mem_ball_self (hρ_pos ⟨γ, hγ⟩))
  obtain ⟨C, hCK, hC_fin, hC_cov⟩ :=
    hK.elim_finite_subcover_image (fun _ _ ↦ Metric.isOpen_ball) hcov
  refine ulln_finite_cover_step hKne hD0_count hD0_sub hD0_dense hindep hident hg_cont hg_meas
    hD_ω hg_bound hg_int hε hC_fin.toFinset (by simpa [hC_fin.coe_toFinset] using hCK)
    kC ρC (by simpa only [hC_fin.mem_toFinset] using hC_cov)
    (fun γ₀ hγ₀C ↦ by
      have hγ₀K : γ₀ ∈ K := hCK (hC_fin.mem_toFinset.mp hγ₀C)
      dsimp only [kC]; rw [dite_eq_left hγ₀K]; exact hk_int ⟨γ₀, hγ₀K⟩)
    (fun γ₀ hγ₀C γ hγ ↦ by
      have hγ₀K : γ₀ ∈ K := hCK (hC_fin.mem_toFinset.mp hγ₀C)
      have hρ_eq : ρC γ₀ = ρ_of ⟨γ₀, hγ₀K⟩ := dite_eq_left hγ₀K
      rw [show kC γ₀ = k_of ⟨γ₀, hγ₀K⟩ from dite_eq_left hγ₀K]
      exact hρ_prop ⟨γ₀, hγ₀K⟩ γ ⟨hγ.1, hρ_eq ▸ hγ.2⟩)

private lemma ulln_tendstoInMeasure_banach_fin
    {Ω 𝓏 Θ F : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓏]
    [PseudoMetricSpace Θ]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {K : Set Θ} (hK : IsCompact K)
    {Z : ℕ → Ω → 𝓏}
    (hindep : Pairwise fun i j ↦ Z i ⟂ᵢ[P] Z j)
    (hident : ∀ i, IdentDistrib (Z i) (Z 0) P P)
    {g : Θ → 𝓏 → F}
    (hg_cont : ∀ z, ContinuousOn (fun γ ↦ g γ z) K)
    (hg_meas : ∀ γ ∈ K, Measurable (fun z ↦ g γ z))
    {D : 𝓏 → ℝ} (hD_int : Integrable D (P.map (Z 0)))
    (hg_bound : ∀ γ ∈ K, ∀ z, ‖g γ z‖ ≤ D z) :
    ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ sSup ((fun γ ↦
      ‖(n : ℝ)⁻¹ • (∑ i : Fin n, g γ (Z i.1 ω)) -
        ∫ ω', g γ (Z 0 ω') ∂P‖) '' K)}) atTop (𝓝 0) := by
  simp_rw [fun (n : ℕ) (γ : Θ) (ω : Ω) ↦ Fin.sum_univ_eq_sum_range (fun i ↦ g γ (Z i ω)) n]
  exact ulln_tendstoInMeasure_banach hK hindep hident hg_cont hg_meas hD_int hg_bound

/-- **Newey–McFadden Uniform Law of Large Numbers on compact Euclidean sets**
(Lemma 2.4 in Newey & McFadden 1994; Equations (11) & (16a), lines 1508 & 1621). -/
theorem ulln_tendstoInMeasure_euclidean
    {Ω 𝓏 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓏]
    {p q : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin q))] [BorelSpace (EuclideanSpace ℝ (Fin q))]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {K : Set (EuclideanSpace ℝ (Fin p))} (hK : IsCompact K)
    {Z : ℕ → Ω → 𝓏}
    (hindep : Pairwise fun i j ↦ Z i ⟂ᵢ[P] Z j)
    (hident : ∀ i, IdentDistrib (Z i) (Z 0) P P)
    {g : EuclideanSpace ℝ (Fin p) → 𝓏 → EuclideanSpace ℝ (Fin q)}
    (hg_cont : ∀ z, ContinuousOn (fun γ ↦ g γ z) K)
    (hg_meas : ∀ γ ∈ K, Measurable (fun z ↦ g γ z))
    {D : 𝓏 → ℝ} (hD_int : Integrable D (P.map (Z 0)))
    (hg_bound : ∀ γ ∈ K, ∀ z, ‖g γ z‖ ≤ D z) :
    ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ sSup ((fun γ ↦
      ‖(n : ℝ)⁻¹ • (∑ i ∈ Finset.range n, g γ (Z i ω)) -
        ∫ ω', g γ (Z 0 ω') ∂P‖) '' K)}) atTop (𝓝 0) :=
  ulln_tendstoInMeasure_banach hK hindep hident hg_cont hg_meas hD_int hg_bound

/-- `Fin n`-indexed form of `ulln_tendstoInMeasure_euclidean`. -/
theorem ulln_tendstoInMeasure_euclidean_fin
    {Ω 𝓏 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓏]
    {p q : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin q))] [BorelSpace (EuclideanSpace ℝ (Fin q))]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {K : Set (EuclideanSpace ℝ (Fin p))} (hK : IsCompact K)
    {Z : ℕ → Ω → 𝓏}
    (hindep : Pairwise fun i j ↦ Z i ⟂ᵢ[P] Z j)
    (hident : ∀ i, IdentDistrib (Z i) (Z 0) P P)
    {g : EuclideanSpace ℝ (Fin p) → 𝓏 → EuclideanSpace ℝ (Fin q)}
    (hg_cont : ∀ z, ContinuousOn (fun γ ↦ g γ z) K)
    (hg_meas : ∀ γ ∈ K, Measurable (fun z ↦ g γ z))
    {D : 𝓏 → ℝ} (hD_int : Integrable D (P.map (Z 0)))
    (hg_bound : ∀ γ ∈ K, ∀ z, ‖g γ z‖ ≤ D z) :
    ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ sSup ((fun γ ↦
      ‖(n : ℝ)⁻¹ • (∑ i : Fin n, g γ (Z i.1 ω)) -
        ∫ ω', g γ (Z 0 ω') ∂P‖) '' K)}) atTop (𝓝 0) :=
  ulln_tendstoInMeasure_banach_fin hK hindep hident hg_cont hg_meas hD_int hg_bound

/-- **Operator-norm Newey–McFadden Uniform Law of Large Numbers on compact Euclidean sets**
(Equations (15) & (16b), lines 1577 & 1664, for uniform convergence of empirical Hessians
`∇_γ Ψ_n(γ) → H(γ)`). -/
theorem ulln_tendstoInMeasure_clm
    {Ω 𝓏 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓏]
    {p : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p))]
    [BorelSpace (EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p))]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {K : Set (EuclideanSpace ℝ (Fin p))} (hK : IsCompact K)
    {Z : ℕ → Ω → 𝓏}
    (hindep : Pairwise fun i j ↦ Z i ⟂ᵢ[P] Z j)
    (hident : ∀ i, IdentDistrib (Z i) (Z 0) P P)
    {G : EuclideanSpace ℝ (Fin p) → 𝓏 →
      (EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p))}
    (hG_cont : ∀ z, ContinuousOn (fun γ ↦ G γ z) K)
    (hG_meas : ∀ γ ∈ K, Measurable (fun z ↦ G γ z))
    {D : 𝓏 → ℝ} (hD_int : Integrable D (P.map (Z 0)))
    (hG_bound : ∀ γ ∈ K, ∀ z, ‖G γ z‖ ≤ D z) :
    ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ sSup ((fun γ ↦
      ‖(n : ℝ)⁻¹ • (∑ i ∈ Finset.range n, G γ (Z i ω)) -
        ∫ ω', G γ (Z 0 ω') ∂P‖) '' K)}) atTop (𝓝 0) :=
  ulln_tendstoInMeasure_banach hK hindep hident hG_cont hG_meas hD_int hG_bound

/-- `Fin n`-indexed form of `ulln_tendstoInMeasure_clm`. -/
theorem ulln_tendstoInMeasure_clm_fin
    {Ω 𝓏 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓏]
    {p : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p))]
    [BorelSpace (EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p))]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {K : Set (EuclideanSpace ℝ (Fin p))} (hK : IsCompact K)
    {Z : ℕ → Ω → 𝓏}
    (hindep : Pairwise fun i j ↦ Z i ⟂ᵢ[P] Z j)
    (hident : ∀ i, IdentDistrib (Z i) (Z 0) P P)
    {G : EuclideanSpace ℝ (Fin p) → 𝓏 →
      (EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p))}
    (hG_cont : ∀ z, ContinuousOn (fun γ ↦ G γ z) K)
    (hG_meas : ∀ γ ∈ K, Measurable (fun z ↦ G γ z))
    {D : 𝓏 → ℝ} (hD_int : Integrable D (P.map (Z 0)))
    (hG_bound : ∀ γ ∈ K, ∀ z, ‖G γ z‖ ≤ D z) :
    ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ sSup ((fun γ ↦
      ‖(n : ℝ)⁻¹ • (∑ i : Fin n, G γ (Z i.1 ω)) -
        ∫ ω', G γ (Z 0 ω') ∂P‖) '' K)}) atTop (𝓝 0) :=
  ulln_tendstoInMeasure_banach_fin hK hindep hident hG_cont hG_meas hD_int hG_bound

end NeweyMcFaddenULLN

/-- Continuity of matrix inversion at any nonsingular matrix `V₀`. -/
theorem inv_det_continuousAt {p : ℕ} {V₀ : Matrix (Fin p) (Fin p) ℝ} (hdet : V₀.det ≠ 0) :
    ContinuousAt (Inv.inv : Matrix (Fin p) (Fin p) ℝ → Matrix (Fin p) (Fin p) ℝ) V₀ := by
  rw [show (Inv.inv : Matrix (Fin p) (Fin p) ℝ → Matrix (Fin p) (Fin p) ℝ) =
      fun A ↦ A.det⁻¹ • A.adjugate from by ext A i j; simp [Matrix.inv_def, Ring.inverse_eq_inv]]
  exact ((Continuous.matrix_det continuous_id).continuousAt.inv₀ hdet).smul
    (Continuous.matrix_adjugate continuous_id).continuousAt

end Papers.arxiv_2605_13284
