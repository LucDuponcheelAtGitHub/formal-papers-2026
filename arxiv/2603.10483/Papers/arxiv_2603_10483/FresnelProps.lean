module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feida Jiang and Haokun Sui,
   "Near Field Refraction Problem With Loss of Energy in Negative Refractive Index Material",
   arXiv:2603.10483 (v1), https://arxiv.org/abs/2603.10483 (2026). Original paper copyright (c)
   2026 Feida Jiang and Haokun Sui, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Papers.arxiv_2603_10483.FresnelDerivation
public import Papers.arxiv_2603_10483.TraceProps

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Refractor-Level Fresnel Bounds, Regular-Point Continuity, and Pointwise Convergence

This module formalizes the pointwise and regular-set theorems of Section 4.2 (*Properties of the
Fresnel coefficients*: `Proposition 4.1`, `Proposition 4.2`, `Remark 4.3`, `Lemma 4.1`,
and `Theorem 4.1` parts (a)–(c)) of Feida Jiang and Haokun Sui, *Near Field Refraction Problem
With Loss of Energy in Negative Refractive Index Material*, `arXiv:2603.10483v1`, across both
regimes $\kappa < -1$ and $-1 < \kappa < 0$, under standard Lean axioms. Integral semicontinuity
(`(4.15)`) and the Section 5 Borel refractor measure theory are proved in
`Papers.arxiv_2603_10483.RefractorMeasure`.

## Main declarations

* `Papers.arxiv_2603_10483.refractor_fresnel_bounds_lt_neg_one`,
  `Papers.arxiv_2603_10483.exists_refractor_fresnel_bounds_lt_neg_one`,
  `Papers.arxiv_2603_10483.refractor_fresnel_bounds_gt_neg_one`,
  `Papers.arxiv_2603_10483.exists_refractor_fresnel_bounds_gt_neg_one`,
  `Papers.arxiv_2603_10483.counterexample_prop4_1_refractor_lower`,
  `Papers.arxiv_2603_10483.counterexample_prop4_1_refractor_upper`: uniform reflection and
  transmission bounds $0 \le r_{\mathcal{R}}(x) \le C_\varepsilon < 1$ and
  $1 - C_\varepsilon \le t_{\mathcal{R}}(x) \le 1$ on $\overline{\Omega} \setminus E$, together
  with refractor-level counterexamples to the unamended bounds $C_\varepsilon < t_{\mathcal{R}}(x)
  < 1$ (`Proposition 4.1`).
* `Papers.arxiv_2603_10483.continuousOn_refractorUnitNormal_of_lt_neg_one`,
  `Papers.arxiv_2603_10483.continuousOn_refractorReflection_of_lt_neg_one`,
  `Papers.arxiv_2603_10483.continuousOn_refractorTransmission_of_lt_neg_one`,
  `Papers.arxiv_2603_10483.continuousOn_refractorUnitNormal_of_gt_neg_one`,
  `Papers.arxiv_2603_10483.continuousOn_refractorReflection_of_gt_neg_one`,
  `Papers.arxiv_2603_10483.continuousOn_refractorTransmission_of_gt_neg_one`,
  `Papers.arxiv_2603_10483.aestronglyMeasurable_refractorReflection_of_lt_neg_one`,
  `Papers.arxiv_2603_10483.aestronglyMeasurable_refractorTransmission_of_lt_neg_one`,
  `Papers.arxiv_2603_10483.aestronglyMeasurable_refractorReflection_of_gt_neg_one`,
  `Papers.arxiv_2603_10483.aestronglyMeasurable_refractorTransmission_of_gt_neg_one`: continuity
  outside `refractorSingularSet` (`Proposition 4.2`) and spherical measurability (`Remark 4.3`).
* `Papers.arxiv_2603_10483.tendsto_refractorTransmission_of_lt_neg_one`,
  `Papers.arxiv_2603_10483.exists_subseq_tendsto_refractorTransmission_of_lt_neg_one`,
  `Papers.arxiv_2603_10483.tendsto_refractorTransmission_of_gt_neg_one`,
  `Papers.arxiv_2603_10483.exists_subseq_tendsto_refractorTransmission_of_gt_neg_one`,
  `Papers.arxiv_2603_10483.indicator_refractorTransmission_limits_lt_neg_one`,
  `Papers.arxiv_2603_10483.indicator_refractorTransmission_limits_gt_neg_one`: pointwise
  transmission convergence (`Lemma 4.1`) and indicator `limsup` / `liminf` identities
  `(4.12)`–`(4.14)`.

## Source correspondence

* `Proposition 4.1`: `refractor_fresnel_bounds_lt_neg_one`,
  `exists_refractor_fresnel_bounds_lt_neg_one`, `refractor_fresnel_bounds_gt_neg_one`,
  `exists_refractor_fresnel_bounds_gt_neg_one`, `counterexample_prop4_1_refractor_lower`,
  `counterexample_prop4_1_refractor_upper` (showing $1 - C_\varepsilon \le t_{\mathcal{R}}(x)
  \le 1$ rather than $C_\varepsilon < t_{\mathcal{R}}(x) < 1$).
* `Proposition 4.2`, `Remark 4.3`: `continuousOn_refractorUnitNormal_of_lt_neg_one`,
  `continuousOn_refractorReflection_of_lt_neg_one`,
  `continuousOn_refractorTransmission_of_lt_neg_one`,
  `aestronglyMeasurable_refractorReflection_of_lt_neg_one`,
  `aestronglyMeasurable_refractorTransmission_of_lt_neg_one`,
  `continuousOn_refractorUnitNormal_of_gt_neg_one`,
  `continuousOn_refractorReflection_of_gt_neg_one`,
  `continuousOn_refractorTransmission_of_gt_neg_one`,
  `aestronglyMeasurable_refractorReflection_of_gt_neg_one`,
  `aestronglyMeasurable_refractorTransmission_of_gt_neg_one`.
* `Lemma 4.1`, `(4.12)`, `(4.13)`, `(4.14)`:
  `tendsto_refractorTransmission_of_lt_neg_one`,
  `exists_subseq_tendsto_refractorTransmission_of_lt_neg_one`,
  `tendsto_refractorTransmission_of_gt_neg_one`,
  `exists_subseq_tendsto_refractorTransmission_of_gt_neg_one`,
  `indicator_refractorTransmission_limits_lt_neg_one`,
  `indicator_refractorTransmission_limits_gt_neg_one`.
-/

public section

namespace Papers.arxiv_2603_10483

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace Topology

/-! ### Section 1: Sequential convergence, measurability, and indicator `limsup`/`liminf` helpers -/

private lemma tendsto_of_subseq_subseq {Y : Type*} [TopologicalSpace Y]
    {u : ℕ → Y} {y₀ : Y}
    (h : ∀ ψ : ℕ → ℕ, StrictMono ψ →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun j ↦ u (ψ (φ j))) atTop (𝓝 y₀)) :
    Tendsto u atTop (𝓝 y₀) := by
  by_contra hnot
  rw [Filter.tendsto_def] at hnot
  push Not at hnot
  obtain ⟨s, hs_nhds, hnot_ev⟩ := hnot
  have hfreq : ∃ᶠ k in atTop, u k ∉ s := Filter.not_eventually.mp hnot_ev
  obtain ⟨ψ, hψ_mono, hψ_not⟩ := Filter.extraction_of_frequently_atTop hfreq
  obtain ⟨φ, hφ_mono, hlim⟩ := h ψ hψ_mono
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim hs_nhds)
  exact hψ_not (φ N) (hN N le_rfl)

private lemma continuousOn_of_seq_tendsto {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {S : Set X} {g : X → Y}
    (hseq : ∀ (x : ℕ → X) (x₀ : X), (∀ k, x k ∈ S) → x₀ ∈ S →
      Tendsto x atTop (𝓝 x₀) → Tendsto (fun k ↦ g (x k)) atTop (𝓝 (g x₀))) :
    ContinuousOn g S := by
  intro x₀ hx₀
  by_contra hnot
  rw [Metric.continuousWithinAt_iff] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hex⟩ := hnot
  choose x hx_mem hdist hge using fun k : ℕ ↦ hex (1 / ((k : ℝ) + 1)) (by positivity)
  have hx_lim : Tendsto x atTop (𝓝 x₀) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ (hdist k).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hg_lim := tendsto_iff_dist_tendsto_zero.mp (hseq x x₀ hx_mem hx₀ hx_lim)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hg_lim (gt_mem_nhds hε))
  exact not_lt_of_ge (hge N) (hN N le_rfl)

private lemma aestronglyMeasurable_of_continuousOn_diff_null {n : ℕ}
    {Ω E : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {g : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hE : (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere E = 0)
    (hcont : ContinuousOn g (closure Ω \ E)) :
    AEStronglyMeasurable g
      ((MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.restrict (closure Ω)) ∧
      AEStronglyMeasurable g
        ((MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.restrict Ω) := by
  set μ := (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  set E' := toMeasurable μ E
  set B := closure Ω \ E'
  have hB_meas : MeasurableSet B :=
    isClosed_closure.measurableSet.diff (measurableSet_toMeasurable μ E)
  have hB_sub : B ⊆ closure Ω \ E :=
    fun _ hx ↦ ⟨hx.1, fun h ↦ hx.2 (subset_toMeasurable μ E h)⟩
  have hB_asm : AEStronglyMeasurable g (μ.restrict B) :=
    (hcont.mono hB_sub).aestronglyMeasurable hB_meas
  have hE'_null : μ E' = 0 := by rw [measure_toMeasurable, hE]
  have hB_ae : B =ᵐ[μ] closure Ω := by
    rw [Filter.eventuallyEqSet_iff]
    filter_upwards [compl_mem_ae_iff.mpr hE'_null] with x hxE
    simp only [B, Set.mem_sdiff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hxE⟩⟩
  have hcl_asm : AEStronglyMeasurable g (μ.restrict (closure Ω)) := by
    rwa [← Measure.restrict_congr_set hB_ae]
  exact ⟨hcl_asm, hcl_asm.mono_set subset_closure⟩

private lemma indicator_one_mul_limsup_liminf {α : Type*} (F : ℕ → Set α) (G : Set α)
    {a : ℕ → ℝ} {a₀ : ℝ} (ha_nn : ∀ k, 0 ≤ a k) (ha_ub : ∀ k, a k ≤ 1)
    (hlim : Tendsto a atTop (𝓝 a₀)) (y : α)
    (hls_sub : y ∈ limsup F atTop → y ∈ G) :
    let χ := fun k ↦ (F k).indicator (fun _ ↦ (1 : ℝ)) y
    limsup (fun k ↦ χ k * a k) atTop = a₀ * limsup χ atTop ∧
      liminf (fun k ↦ χ k * a k) atTop = a₀ * liminf χ atTop ∧
      limsup (fun k ↦ χ k * a k) atTop ≤ G.indicator (fun _ ↦ (1 : ℝ)) y * a₀ := by
  intro χ
  have ha₀_nn : 0 ≤ a₀ := ge_of_tendsto hlim (Eventually.of_forall ha_nn)
  have hχ_nn : ∀ k, 0 ≤ χ k := fun k ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y
  have hχ_ub : ∀ k, χ k ≤ 1 := fun k ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le_one) y
  have hprod_nn : ∀ k, 0 ≤ χ k * a k := fun k ↦ mul_nonneg (hχ_nn k) (ha_nn k)
  have hprod_ub : ∀ k, χ k * a k ≤ 1 := fun k ↦
    (mul_le_of_le_one_left (ha_nn k) (hχ_ub k)).trans (ha_ub k)
  have hbdd_χ_le : IsBoundedUnder (· ≤ ·) atTop χ := isBoundedUnder_of ⟨1, hχ_ub⟩
  have hcob_χ_le : IsCoboundedUnder (· ≤ ·) atTop χ :=
    (isBoundedUnder_of (r := (· ≥ ·)) ⟨0, hχ_nn⟩).isCoboundedUnder_le
  have hbdd_χ_ge : IsBoundedUnder (· ≥ ·) atTop χ := isBoundedUnder_of ⟨0, hχ_nn⟩
  have hcob_χ_ge : IsCoboundedUnder (· ≥ ·) atTop χ :=
    (isBoundedUnder_of (r := (· ≤ ·)) ⟨1, hχ_ub⟩).isCoboundedUnder_ge
  have hbdd_p_le : IsBoundedUnder (· ≤ ·) atTop (fun k ↦ χ k * a k) :=
    isBoundedUnder_of ⟨1, hprod_ub⟩
  have hcob_p_le : IsCoboundedUnder (· ≤ ·) atTop (fun k ↦ χ k * a k) :=
    (isBoundedUnder_of (r := (· ≥ ·)) ⟨0, hprod_nn⟩).isCoboundedUnder_le
  have hbdd_p_ge : IsBoundedUnder (· ≥ ·) atTop (fun k ↦ χ k * a k) :=
    isBoundedUnder_of ⟨0, hprod_nn⟩
  have hcob_p_ge : IsCoboundedUnder (· ≥ ·) atTop (fun k ↦ χ k * a k) :=
    (isBoundedUnder_of (r := (· ≤ ·)) ⟨1, hprod_ub⟩).isCoboundedUnder_ge
  have hls_eq : limsup (fun k ↦ χ k * a k) atTop = a₀ * limsup χ atTop := by
    by_cases hfreq : ∃ᶠ k in atTop, y ∈ F k
    · have hχ_ls : limsup χ atTop = 1 :=
        le_antisymm (limsup_le_of_le hcob_χ_le (Eventually.of_forall hχ_ub))
          (le_limsup_of_frequently_le (hfreq.mono fun k hk ↦ by simp [χ, hk]) hbdd_χ_le)
      have hp_le : limsup (fun k ↦ χ k * a k) atTop ≤ a₀ := by
        rw [← hlim.limsup_eq]
        exact limsup_le_limsup (Eventually.of_forall fun k ↦
          mul_le_of_le_one_left (ha_nn k) (hχ_ub k)) hcob_p_le hlim.isBoundedUnder_le
      obtain ⟨ψ, hψ_mono, hψ_mem⟩ := Filter.extraction_of_frequently_atTop hfreq
      have hsub_lim : Tendsto (fun j ↦ χ (ψ j) * a (ψ j)) atTop (𝓝 a₀) :=
        (hlim.comp hψ_mono.tendsto_atTop).congr fun j ↦ by simp [χ, hψ_mem j]
      have hp_ge : a₀ ≤ limsup (fun k ↦ χ k * a k) atTop := by
        refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
        have hev := hsub_lim.eventually (lt_mem_nhds (by linarith : a₀ - ε / 2 < a₀))
        obtain ⟨N, hN⟩ := eventually_atTop.mp hev
        have hfr : ∃ᶠ k in atTop, a₀ - ε / 2 ≤ χ k * a k := by
          rw [frequently_atTop]
          intro M
          exact ⟨ψ (max M N), (hψ_mono.id_le _).trans' (le_max_left M N),
            (hN (max M N) (le_max_right M N)).le⟩
        have hle := le_limsup_of_frequently_le hfr hbdd_p_le
        linarith
      rw [hχ_ls, mul_one]
      exact le_antisymm hp_le hp_ge
    · have hev : ∀ᶠ k in atTop, y ∉ F k := Filter.not_frequently.mp hfreq
      have hχ0 : χ =ᶠ[atTop] fun _ ↦ (0 : ℝ) := hev.mono fun k hk ↦ by simp [χ, hk]
      have hp0 : (fun k ↦ χ k * a k) =ᶠ[atTop] fun _ ↦ (0 : ℝ) :=
        hev.mono fun k hk ↦ by simp [χ, hk]
      rw [limsup_congr hχ0, limsup_congr hp0, limsup_const, mul_zero]
  have hli_eq : liminf (fun k ↦ χ k * a k) atTop = a₀ * liminf χ atTop := by
    by_cases hev : ∀ᶠ k in atTop, y ∈ F k
    · have hχ1 : χ =ᶠ[atTop] fun _ ↦ (1 : ℝ) := hev.mono fun k hk ↦ by simp [χ, hk]
      have hp_a : (fun k ↦ χ k * a k) =ᶠ[atTop] a := hev.mono fun k hk ↦ by simp [χ, hk]
      rw [liminf_congr hχ1, liminf_congr hp_a, liminf_const, hlim.liminf_eq, mul_one]
    · have hfreq : ∃ᶠ k in atTop, y ∉ F k := Filter.not_eventually.mp hev
      have hχ_li : liminf χ atTop = 0 :=
        le_antisymm (liminf_le_of_frequently_le
            (hfreq.mono fun k hk ↦ by simp [χ, hk]) hbdd_χ_ge)
          (le_liminf_of_le hcob_χ_ge (Eventually.of_forall hχ_nn))
      have hp_li : liminf (fun k ↦ χ k * a k) atTop = 0 :=
        le_antisymm (liminf_le_of_frequently_le
            (hfreq.mono fun k hk ↦ by simp [χ, hk]) hbdd_p_ge)
          (le_liminf_of_le hcob_p_ge (Eventually.of_forall hprod_nn))
      rw [hχ_li, hp_li, mul_zero]
  refine ⟨hls_eq, hli_eq, ?_⟩
  by_cases hyG : y ∈ G
  · rw [hls_eq, Set.indicator_of_mem hyG, one_mul]
    exact mul_le_of_le_one_right ha₀_nn
      (limsup_le_of_le hcob_χ_le (Eventually.of_forall hχ_ub))
  · have hnot_ls : y ∉ limsup F atTop := fun hls ↦ hyG (hls_sub hls)
    rw [Filter.mem_limsup_iff_frequently_mem] at hnot_ls
    have hev : ∀ᶠ k in atTop, y ∉ F k := Filter.not_frequently.mp hnot_ls
    have hp0 : (fun k ↦ χ k * a k) =ᶠ[atTop] fun _ ↦ (0 : ℝ) :=
      hev.mono fun k hk ↦ by simp [χ, hk]
    rw [limsup_congr hp0, limsup_const, Set.indicator_of_notMem hyG, zero_mul]

/-! ### Section 2: Uniform Fresnel bounds on near-field refractors (`Proposition 4.1`) -/

private lemma ray_inner_le_one {n : ℕ} (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (u : EuclideanSpace ℝ (Fin n)) :
    ⟪(x : EuclideanSpace ℝ (Fin n)), ‖u‖⁻¹ • u⟫_ℝ ≤ 1 := by
  refine (real_inner_le_norm x.1 (‖u‖⁻¹ • u)).trans ?_
  rw [norm_eq_of_mem_sphere x, one_mul, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg u))]
  by_cases hu : ‖u‖ = 0
  · simp [hu]
  · rw [inv_mul_cancel₀ hu]

private lemma refracted_inner_mem_Icc_of_lt_neg_one {n : ℕ} {κ τ r₀ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hadm : AdmissibleDomainsLtNegOne κ τ r₀ Ω D)
    (hρ : IsNearFieldRefractorLtNegOne κ r₀ Ω D ρ)
    (hx : x ∈ closure Ω \ refractorSingularSet Ω ρ) :
    ⟪(x : EuclideanSpace ℝ (Fin n)), refractedRayDir κ ρ x⟫_ℝ ∈ Set.Icc κ⁻¹ 1 := by
  obtain ⟨P, hPD, b, hsupp⟩ := (isNearFieldRefractorLtNegOne_iff.mp hρ).2 x hx.1
  have hm_eq := refractedRayDir_eq_of_isSupportingOvalLtNegOne hadm hρ hx hPD hsupp
  have hSnell := isSnellRefraction_of_isSupportingOvalLtNegOne hadm hρ hx.1 hPD hsupp
  have hκ : κ < -1 := ((admissibleDomainsLtNegOne_def κ τ r₀ Ω D).mp hadm).2.1
  rw [hm_eq]
  exact ⟨(exists_isSnellRefraction_iff_inner_ge_inv_kappa hκ x.2
      hSnell.refracted_mem_sphere).mp ⟨_, hSnell⟩,
    (real_inner_le_norm x.1 _).trans_eq (by
      rw [norm_eq_of_mem_sphere x, mem_sphere_zero_iff_norm.mp hSnell.refracted_mem_sphere,
        mul_one])⟩

private lemma refracted_inner_mem_Icc_of_gt_neg_one {n : ℕ} {κ τ r₀ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hadm : AdmissibleDomainsGtNegOne κ τ r₀ Ω D)
    (hρ : IsNearFieldRefractorGtNegOne κ r₀ Ω D ρ)
    (hx : x ∈ closure Ω \ refractorSingularSet Ω ρ) :
    ⟪(x : EuclideanSpace ℝ (Fin n)), refractedRayDir κ ρ x⟫_ℝ ∈ Set.Icc κ 1 := by
  obtain ⟨P, hPD, b, hsupp⟩ := (isNearFieldRefractorGtNegOne_iff.mp hρ).2 x hx.1
  obtain ⟨-, hSnell, -, -, -, hm_eq⟩ :=
    regularPoint_snell_and_normal_of_gt_neg_one hadm hρ hx hPD hsupp
  rcases (admissibleDomainsGtNegOne_def κ τ r₀ Ω D).mp hadm with ⟨-, hκ₁, hκ₀, -⟩
  rw [hm_eq]
  exact ⟨(exists_isSnellRefraction_iff_inner_ge_kappa hκ₁ hκ₀ x.2
      hSnell.refracted_mem_sphere).mp ⟨_, hSnell⟩,
    (real_inner_le_norm x.1 _).trans_eq (by
      rw [norm_eq_of_mem_sphere x, mem_sphere_zero_iff_norm.mp hSnell.refracted_mem_sphere,
        mul_one])⟩

private lemma refractor_fresnel_pointwise_of_scalar {n : ℕ} {κ z₁ z₂ A_par A_perp t₀ C_ε : ℝ}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (ht_mem : ⟪(x : EuclideanSpace ℝ (Fin n)), refractedRayDir κ ρ x⟫_ℝ ∈ Set.Icc t₀ 1)
    (hscalar : ∀ t ∈ Set.Icc t₀ 1,
      0 ≤ fresnelReflectionCoeff κ z₁ z₂ A_par A_perp t ∧
        fresnelReflectionCoeff κ z₁ z₂ A_par A_perp t ≤ C_ε ∧
        1 - C_ε ≤ fresnelTransmissionCoeff κ z₁ z₂ A_par A_perp t ∧
        fresnelTransmissionCoeff κ z₁ z₂ A_par A_perp t ≤ 1) :
    0 ≤ refractorReflection κ z₁ z₂ A_par A_perp ρ x ∧
      refractorReflection κ z₁ z₂ A_par A_perp ρ x ≤ C_ε ∧
      1 - C_ε ≤ refractorTransmission κ z₁ z₂ A_par A_perp ρ x ∧
      refractorTransmission κ z₁ z₂ A_par A_perp ρ x ≤ 1 := by
  have hsc := hscalar _ ht_mem
  rw [refractorTransmission_def, refractorReflection_def]
  rw [fresnelTransmissionCoeff_def] at hsc
  exact hsc

/-- Proposition 4.1 for $\kappa < -1$: for any $\varepsilon > 0$ satisfying the
Remark 2.1 cone-ray margin `(2.6)`, $C_\varepsilon = \mathrm{fresnelUpperBound}\;\kappa\;z_1\;
z_2\;A_\parallel\;A_\perp\;(\kappa^{-1} + \varepsilon)$ satisfies $0 \le C_\varepsilon < 1$, and at
every regular point $x \in \overline{\Omega} \setminus E$,
$0 \le r_{\mathcal{R}}(x) \le C_\varepsilon$ and $1 - C_\varepsilon \le t_{\mathcal{R}}(x) \le 1$.
-/
theorem refractor_fresnel_bounds_lt_neg_one {n : ℕ} {κ τ r₀ z₁ z₂ A_par A_perp ε : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hadm : AdmissibleDomainsLtNegOne κ τ r₀ Ω D)
    (hρ : IsNearFieldRefractorLtNegOne κ r₀ Ω D ρ)
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (hA : 0 < A_par ^ 2 + A_perp ^ 2) (hε : 0 < ε)
    (hmargin : ∀ x ∈ closure Ω, ∀ P ∈ closure D, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      κ⁻¹ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)),
        ‖P - r • (x : EuclideanSpace ℝ (Fin n))‖⁻¹ •
          (P - r • (x : EuclideanSpace ℝ (Fin n)))⟫_ℝ) :
    let C_ε := fresnelUpperBound κ z₁ z₂ A_par A_perp (κ⁻¹ + ε)
    0 ≤ C_ε ∧ C_ε < 1 ∧
      ∀ x ∈ closure Ω \ refractorSingularSet Ω ρ,
        0 ≤ refractorReflection κ z₁ z₂ A_par A_perp ρ x ∧
          refractorReflection κ z₁ z₂ A_par A_perp ρ x ≤ C_ε ∧
          1 - C_ε ≤ refractorTransmission κ z₁ z₂ A_par A_perp ρ x ∧
          refractorTransmission κ z₁ z₂ A_par A_perp ρ x ≤ 1 := by
  rcases (admissibleDomainsLtNegOne_def κ τ r₀ Ω D).mp hadm with
    ⟨-, hκ, -, ⟨x₀, hx₀⟩, -, -, ⟨P₀, hP₀⟩, -, -, -, -, hr₀_pos, -⟩
  have hε₁ : κ⁻¹ + ε ≤ 1 :=
    (hmargin x₀ (subset_closure hx₀) P₀ hP₀ r₀ hr₀_pos le_rfl).trans (ray_inner_le_one x₀ _)
  obtain ⟨hC_nn, hC_lt, hscalar⟩ :=
    fresnelUpperBound_lt_one_of_lt_neg_one hκ hz₁ hz₂ hA hε hε₁
  refine ⟨hC_nn, hC_lt, fun x hx ↦ ?_⟩
  obtain ⟨P, hPD, b, hsupp⟩ := (isNearFieldRefractorLtNegOne_iff.mp hρ).2 x hx.1
  obtain ⟨hρ_pos, hρ_le⟩ := (isNearFieldRefractorLtNegOne_iff.mp hρ).1 x hx.1
  have hm_eq := refractedRayDir_eq_of_isSupportingOvalLtNegOne hadm hρ hx hPD hsupp
  refine refractor_fresnel_pointwise_of_scalar
    ⟨?_, (refracted_inner_mem_Icc_of_lt_neg_one hadm hρ hx).2⟩ hscalar
  rw [hm_eq]; exact hmargin x hx.1 P hPD (ρ x) hρ_pos hρ_le

/-- Unconditional refractor transmission bounds under `AdmissibleDomainsLtNegOne` via the
canonical cone-ray margin $\varepsilon = \tau / 2$. -/
theorem exists_refractor_fresnel_bounds_lt_neg_one {n : ℕ} {κ τ r₀ z₁ z₂ A_par A_perp : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hadm : AdmissibleDomainsLtNegOne κ τ r₀ Ω D)
    (hρ : IsNearFieldRefractorLtNegOne κ r₀ Ω D ρ)
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (hA : 0 < A_par ^ 2 + A_perp ^ 2) :
    ∃ ε > 0, κ⁻¹ + ε ≤ 1 ∧
      let C_ε := fresnelUpperBound κ z₁ z₂ A_par A_perp (κ⁻¹ + ε)
      0 ≤ C_ε ∧ C_ε < 1 ∧
        ∀ x ∈ closure Ω \ refractorSingularSet Ω ρ,
          1 - C_ε ≤ refractorTransmission κ z₁ z₂ A_par A_perp ρ x ∧
            refractorTransmission κ z₁ z₂ A_par A_perp ρ x ≤ 1 := by
  obtain ⟨ε, hε_pos, hε_le, hmargin⟩ := exists_ray_inner_margin_of_admissibleLtNegOne hadm
  obtain ⟨hC_nn, hC_lt, hb⟩ := refractor_fresnel_bounds_lt_neg_one hadm hρ hz₁ hz₂ hA hε_pos
    fun x hx P hP r hr₁ hr₂ ↦ (hmargin x hx P hP r hr₁ hr₂).2
  exact ⟨ε, hε_pos, hε_le, hC_nn, hC_lt, fun x hx ↦ ⟨(hb x hx).2.2.1, (hb x hx).2.2.2⟩⟩

/-- Proposition 4.1 for $-1 < \kappa < 0$: for any $\varepsilon > 0$ satisfying
the Remark 2.1 cone-ray margin `(2.7)`, $C_\varepsilon = \mathrm{fresnelUpperBound}\;\kappa\;
z_1\;z_2\;A_\parallel\;A_\perp\;(\kappa + \varepsilon)$ satisfies $0 \le C_\varepsilon < 1$, and at
every regular point $x \in \overline{\Omega} \setminus E$,
$0 \le r_{\mathcal{R}}(x) \le C_\varepsilon$ and $1 - C_\varepsilon \le t_{\mathcal{R}}(x) \le 1$.
-/
theorem refractor_fresnel_bounds_gt_neg_one {n : ℕ} {κ τ r₀ z₁ z₂ A_par A_perp ε : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hadm : AdmissibleDomainsGtNegOne κ τ r₀ Ω D)
    (hρ : IsNearFieldRefractorGtNegOne κ r₀ Ω D ρ)
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (hA : 0 < A_par ^ 2 + A_perp ^ 2) (hε : 0 < ε)
    (hmargin : ∀ x ∈ closure Ω, ∀ P ∈ closure D, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)),
        ‖P - r • (x : EuclideanSpace ℝ (Fin n))‖⁻¹ •
          (P - r • (x : EuclideanSpace ℝ (Fin n)))⟫_ℝ) :
    let C_ε := fresnelUpperBound κ z₁ z₂ A_par A_perp (κ + ε)
    0 ≤ C_ε ∧ C_ε < 1 ∧
      ∀ x ∈ closure Ω \ refractorSingularSet Ω ρ,
        0 ≤ refractorReflection κ z₁ z₂ A_par A_perp ρ x ∧
          refractorReflection κ z₁ z₂ A_par A_perp ρ x ≤ C_ε ∧
          1 - C_ε ≤ refractorTransmission κ z₁ z₂ A_par A_perp ρ x ∧
          refractorTransmission κ z₁ z₂ A_par A_perp ρ x ≤ 1 := by
  rcases (admissibleDomainsGtNegOne_def κ τ r₀ Ω D).mp hadm with
    ⟨-, hκ₁, hκ₀, -, ⟨x₀, hx₀⟩, -, -, ⟨P₀, hP₀⟩, -, -, -, -, hr₀_pos, -⟩
  have hε₁ : κ + ε ≤ 1 :=
    (hmargin x₀ (subset_closure hx₀) P₀ hP₀ r₀ hr₀_pos le_rfl).trans (ray_inner_le_one x₀ _)
  obtain ⟨hC_nn, hC_lt, hscalar⟩ :=
    fresnelUpperBound_lt_one_of_gt_neg_one hκ₁ hκ₀ hz₁ hz₂ hA hε hε₁
  refine ⟨hC_nn, hC_lt, fun x hx ↦ ?_⟩
  obtain ⟨P, hPD, b, hsupp⟩ := (isNearFieldRefractorGtNegOne_iff.mp hρ).2 x hx.1
  obtain ⟨hρ_pos, hρ_le⟩ := (isNearFieldRefractorGtNegOne_iff.mp hρ).1 x hx.1
  obtain ⟨-, -, -, -, -, hm_eq⟩ := regularPoint_snell_and_normal_of_gt_neg_one hadm hρ hx hPD hsupp
  refine refractor_fresnel_pointwise_of_scalar
    ⟨?_, (refracted_inner_mem_Icc_of_gt_neg_one hadm hρ hx).2⟩ hscalar
  rw [hm_eq]; exact hmargin x hx.1 P hPD (ρ x) hρ_pos hρ_le

/-- Unconditional refractor transmission bounds under `AdmissibleDomainsGtNegOne`. -/
theorem exists_refractor_fresnel_bounds_gt_neg_one {n : ℕ} {κ τ r₀ z₁ z₂ A_par A_perp : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hadm : AdmissibleDomainsGtNegOne κ τ r₀ Ω D)
    (hρ : IsNearFieldRefractorGtNegOne κ r₀ Ω D ρ)
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (hA : 0 < A_par ^ 2 + A_perp ^ 2) :
    ∃ ε > 0, κ + ε ≤ 1 ∧
      let C_ε := fresnelUpperBound κ z₁ z₂ A_par A_perp (κ + ε)
      0 ≤ C_ε ∧ C_ε < 1 ∧
        ∀ x ∈ closure Ω \ refractorSingularSet Ω ρ,
          1 - C_ε ≤ refractorTransmission κ z₁ z₂ A_par A_perp ρ x ∧
            refractorTransmission κ z₁ z₂ A_par A_perp ρ x ≤ 1 := by
  obtain ⟨ε, hε_pos, hε_le, hmargin⟩ := exists_ray_inner_margin_of_admissibleGtNegOne hadm
  obtain ⟨hC_nn, hC_lt, hb⟩ := refractor_fresnel_bounds_gt_neg_one hadm hρ hz₁ hz₂ hA hε_pos
    fun x hx P hP r hr₁ hr₂ ↦ (hmargin x hx P hP r hr₁ hr₂).2
  exact ⟨ε, hε_pos, hε_le, hC_nn, hC_lt, fun x hx ↦ ⟨(hb x hx).2.2.1, (hb x hx).2.2.2⟩⟩

/-! ### Section 3: Continuity outside the singular set (`Proposition 4.2`) and measurability
(`Remark 4.3`) -/

private lemma ovalUnitNormal_eq_of_pos {n : ℕ} {κ : ℝ}
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    {P : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r) :
    let z := r • (x : EuclideanSpace ℝ (Fin n))
    let ν := ‖z‖⁻¹ • z - κ • (‖P - z‖⁻¹ • (P - z))
    ‖ν‖⁻¹ • ν =
      ‖(x : EuclideanSpace ℝ (Fin n)) - κ • (‖P - z‖⁻¹ • (P - z))‖⁻¹ •
        ((x : EuclideanSpace ℝ (Fin n)) - κ • (‖P - z‖⁻¹ • (P - z))) := by
  dsimp only
  have hnorm : ‖r • (x : EuclideanSpace ℝ (Fin n))‖ = r := by
    rw [norm_smul, norm_eq_of_mem_sphere x, mul_one, Real.norm_of_nonneg hr.le]
  have hz_unit : ‖r • (x : EuclideanSpace ℝ (Fin n))‖⁻¹ •
      (r • (x : EuclideanSpace ℝ (Fin n))) = (x : EuclideanSpace ℝ (Fin n)) := by
    rw [hnorm, inv_smul_smul₀ hr.ne']
  rw [hz_unit]

private lemma fresnel_denoms_ne_zero_of_lt_neg_one {κ z₁ z₂ t : ℝ}
    (hκ : κ < -1) (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (ht : t ∈ Set.Icc κ⁻¹ 1) :
    z₂ - κ * z₁ + (z₁ - κ * z₂) * t ≠ 0 ∧ z₁ - κ * z₂ + (z₂ - κ * z₁) * t ≠ 0 := by
  have hσ : 0 < z₂ / z₁ := div_pos hz₂ hz₁
  have hp := fresnelP_denom_pos_of_lt_neg_one hσ hκ ht
  have hq := fresnelQ_denom_pos_of_lt_neg_one hσ hκ ht
  have hp' : 0 < z₁ * (z₂ / z₁ - κ + (1 - κ * (z₂ / z₁)) * t) := mul_pos hz₁ hp
  have hq' : 0 < z₁ * (1 - κ * (z₂ / z₁) + (z₂ / z₁ - κ) * t) := mul_pos hz₁ hq
  have hz : z₁ * (z₂ / z₁) = z₂ := mul_div_cancel₀ z₂ hz₁.ne'
  have heq₁ : z₂ - κ * z₁ + (z₁ - κ * z₂) * t =
      z₁ * (z₂ / z₁ - κ + (1 - κ * (z₂ / z₁)) * t) := by linear_combination (1 - κ * t) * hz.symm
  have heq₂ : z₁ - κ * z₂ + (z₂ - κ * z₁) * t =
      z₁ * (1 - κ * (z₂ / z₁) + (z₂ / z₁ - κ) * t) := by linear_combination (-κ + t) * hz.symm
  exact ⟨by linarith, by linarith⟩

private lemma fresnel_denoms_ne_zero_of_gt_neg_one {κ z₁ z₂ t : ℝ}
    (hκ₁ : -1 < κ) (hκ₀ : κ < 0) (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (ht : t ∈ Set.Icc κ 1) :
    z₂ - κ * z₁ + (z₁ - κ * z₂) * t ≠ 0 ∧ z₁ - κ * z₂ + (z₂ - κ * z₁) * t ≠ 0 := by
  have hσ : 0 < z₂ / z₁ := div_pos hz₂ hz₁
  have hp := fresnelP_denom_pos_of_gt_neg_one hσ hκ₁ hκ₀ ht
  have hq := fresnelQ_denom_pos_of_gt_neg_one hσ hκ₁ hκ₀ ht
  have hp' : 0 < z₁ * (z₂ / z₁ - κ + (1 - κ * (z₂ / z₁)) * t) := mul_pos hz₁ hp
  have hq' : 0 < z₁ * (1 - κ * (z₂ / z₁) + (z₂ / z₁ - κ) * t) := mul_pos hz₁ hq
  have hz : z₁ * (z₂ / z₁) = z₂ := mul_div_cancel₀ z₂ hz₁.ne'
  have heq₁ : z₂ - κ * z₁ + (z₁ - κ * z₂) * t =
      z₁ * (z₂ / z₁ - κ + (1 - κ * (z₂ / z₁)) * t) := by linear_combination (1 - κ * t) * hz.symm
  have heq₂ : z₁ - κ * z₂ + (z₂ - κ * z₁) * t =
      z₁ * (1 - κ * (z₂ / z₁) + (z₂ / z₁ - κ) * t) := by linear_combination (-κ + t) * hz.symm
  exact ⟨by linarith, by linarith⟩

/-- Continuity of `refractorUnitNormal ρ` on $\overline{\Omega} \setminus E$ in the regime
$\kappa < -1$. -/
theorem continuousOn_refractorUnitNormal_of_lt_neg_one {n : ℕ} {κ τ r₀ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hadm : AdmissibleDomainsLtNegOne κ τ r₀ Ω D)
    (hρ : IsNearFieldRefractorLtNegOne κ r₀ Ω D ρ) :
    ContinuousOn (refractorUnitNormal ρ) (closure Ω \ refractorSingularSet Ω ρ) := by
  obtain ⟨L, hlip_all⟩ := exists_lipschitzOnWith_of_admissibleLtNegOne hadm
  have hlip := hlip_all ρ hρ
  obtain ⟨C₁, hC₁_pos, hC₁_le⟩ := exists_pos_lower_bound_of_isNearFieldRefractorLtNegOne hadm hρ
  rcases (admissibleDomainsLtNegOne_def κ τ r₀ Ω D).mp hadm with
    ⟨-, hκ, -, -, -, hD_comp, -⟩
  refine continuousOn_of_seq_tendsto fun x x₀ hx_reg hx₀_reg hx_lim ↦ ?_
  have hx_cl : ∀ k, x k ∈ closure Ω := fun k ↦ (hx_reg k).1
  have hρ_lim : Tendsto (fun k ↦ ρ (x k)) atTop (𝓝 (ρ x₀)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hd : Tendsto (fun k ↦ (L : ℝ) * dist (x k) x₀) atTop (𝓝 0) := by
      simpa [mul_zero] using (tendsto_iff_dist_tendsto_zero.mp hx_lim).const_mul (L : ℝ)
    exact (hd.eventually (gt_mem_nhds hε)).mono fun k hk ↦
      (hlip.dist_le_mul (x k) (hx_cl k) x₀ hx₀_reg.1).trans_lt hk
  refine tendsto_of_subseq_subseq fun ψ hψ_mono ↦ ?_
  choose P hPD b hsupp using fun j ↦ (isNearFieldRefractorLtNegOne_iff.mp hρ).2 (x (ψ j))
    (hx_cl (ψ j))
  obtain ⟨-, P₀, hP₀_D, b₀, φ, hφ_mono, hP_lim, hb_lim, hb₁, hb₂⟩ :=
    exists_subseq_supporting_oval_lt_neg_one (ρ := fun _ ↦ ρ) (x := fun j ↦ x (ψ j))
      hadm hD_comp Subset.rfl hC₁_pos (fun j ↦ hx_cl (ψ j)) hPD
      (fun j ↦ hC₁_le (x (ψ j)) (hx_cl (ψ j)))
      (fun j ↦ ((isNearFieldRefractorLtNegOne_iff.mp hρ).1 (x (ψ j)) (hx_cl (ψ j))).2) hsupp
  have hcomp_mono : StrictMono (ψ ∘ φ) := hψ_mono.comp hφ_mono
  have hx_sub : Tendsto (fun j ↦ x (ψ (φ j))) atTop (𝓝 x₀) :=
    hx_lim.comp hcomp_mono.tendsto_atTop
  have hρ_sub : Tendsto (fun j ↦ ρ (x (ψ (φ j)))) atTop (𝓝 (ρ x₀)) :=
    hρ_lim.comp hcomp_mono.tendsto_atTop
  have hsupp₀ : IsSupportingOvalLtNegOne κ Ω ρ x₀ P₀ b₀ :=
    isSupportingOvalLtNegOne_of_tendsto (ρ := fun _ ↦ ρ) hκ hb₁ hb₂ hx_sub hP_lim hb_lim
      (fun _ _ ↦ tendsto_const_nhds) hρ_sub (fun j ↦ hsupp (φ j))
  let z : ℕ → EuclideanSpace ℝ (Fin n) :=
    fun j ↦ ρ (x (ψ (φ j))) • (x (ψ (φ j)) : EuclideanSpace ℝ (Fin n))
  let z₀ : EuclideanSpace ℝ (Fin n) := ρ x₀ • (x₀ : EuclideanSpace ℝ (Fin n))
  have hz_mem : ∀ j, z j ∈ refractingOvalLtNegOne κ (P (φ j)) (b (φ j)) := fun j ↦ by
    rcases isSupportingOvalLtNegOne_iff.mp (hsupp (φ j)) with ⟨hb₁j, hb₂j, hcapj, -, heqj⟩
    have hPj_ne := ((sInf_norm_closure_pos_of_admissibleLtNegOne hadm).2.2 (P (φ j))
      (hPD (φ j))).2.2.1
    have hcap_mul : ovalCapThreshold κ (P (φ j)) (b (φ j)) * ‖P (φ j)‖ ≤
        ⟪(x (ψ (φ j)) : EuclideanSpace ℝ (Fin n)), P (φ j)⟫_ℝ := by
      have hm := mul_le_mul_of_nonneg_right (hcapj _ (hx_cl (ψ (φ j)))) (norm_nonneg (P (φ j)))
      rwa [real_inner_smul_right, inv_mul_eq_div,
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hPj_ne)] at hm
    exact mem_refractingOvalLtNegOne_iff.mpr ⟨x (ψ (φ j)), hcap_mul, by dsimp [z]; rw [heqj]⟩
  have hz_lim : Tendsto z atTop (𝓝 z₀) :=
    hρ_sub.smul (continuous_subtype_val.tendsto x₀ |>.comp hx_sub)
  obtain ⟨-, -, -, -, -, hunit_lim⟩ :=
    tendsto_refractingOvalLtNegOne_and_normal hκ hb₁ hb₂ hP_lim hb_lim hz_mem hz_lim
  refine ⟨φ, hφ_mono, ?_⟩
  have h_eq_j : ∀ j, refractorUnitNormal ρ (x (ψ (φ j))) =
      let ν := ‖z j‖⁻¹ • z j - κ • (‖P (φ j) - z j‖⁻¹ • (P (φ j) - z j))
      ‖ν‖⁻¹ • ν := fun j ↦ by
    have hpos := ((isNearFieldRefractorLtNegOne_iff.mp hρ).1 _ (hx_cl (ψ (φ j)))).1
    rw [refractorUnitNormal_eq_of_isSupportingOvalLtNegOne hadm hρ (hx_reg (ψ (φ j)))
      (hPD (φ j)) (hsupp (φ j)), ← ovalUnitNormal_eq_of_pos hpos]
  have h_eq_0 : refractorUnitNormal ρ x₀ =
      let ν₀ := ‖z₀‖⁻¹ • z₀ - κ • (‖P₀ - z₀‖⁻¹ • (P₀ - z₀))
      ‖ν₀‖⁻¹ • ν₀ := by
    have hpos := ((isNearFieldRefractorLtNegOne_iff.mp hρ).1 x₀ hx₀_reg.1).1
    rw [refractorUnitNormal_eq_of_isSupportingOvalLtNegOne hadm hρ hx₀_reg hP₀_D hsupp₀,
      ← ovalUnitNormal_eq_of_pos hpos]
  rw [h_eq_0]
  exact hunit_lim.congr fun j ↦ (h_eq_j j).symm

/-- Proposition 4.2 for $\kappa < -1$: $r_{\mathcal{R}}$ is continuous on
$\overline{\Omega} \setminus E$. -/
theorem continuousOn_refractorReflection_of_lt_neg_one {n : ℕ} {κ τ r₀ z₁ z₂ A_par A_perp : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hadm : AdmissibleDomainsLtNegOne κ τ r₀ Ω D)
    (hρ : IsNearFieldRefractorLtNegOne κ r₀ Ω D ρ)
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) :
    ContinuousOn (refractorReflection κ z₁ z₂ A_par A_perp ρ)
      (closure Ω \ refractorSingularSet Ω ρ) := by
  have hκ : κ < -1 := ((admissibleDomainsLtNegOne_def κ τ r₀ Ω D).mp hadm).2.1
  have hν_cont := continuousOn_refractorUnitNormal_of_lt_neg_one hadm hρ
  intro x hx
  have ht_mem := refracted_inner_mem_Icc_of_lt_neg_one hadm hρ hx
  rw [refractedRayDir_def] at ht_mem
  obtain ⟨hd₁, hd₂⟩ := fresnel_denoms_ne_zero_of_lt_neg_one hκ hz₁ hz₂ ht_mem
  have hF := (continuousAt_fresnelReflectionCoeff_snellRefractedVector
    (A_par := A_par) (A_perp := A_perp) hd₁ hd₂).1
  have hpair : ContinuousWithinAt
      (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        ((y : EuclideanSpace ℝ (Fin n)), refractorUnitNormal ρ y))
      (closure Ω \ refractorSingularSet Ω ρ) x :=
    continuous_subtype_val.continuousWithinAt.prodMk (hν_cont x hx)
  have hcomp : ContinuousWithinAt
      (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        fresnelReflectionCoeff κ z₁ z₂ A_par A_perp
          ⟪(y : EuclideanSpace ℝ (Fin n)),
            snellRefractedVector κ (y : EuclideanSpace ℝ (Fin n)) (refractorUnitNormal ρ y)⟫_ℝ)
      (closure Ω \ refractorSingularSet Ω ρ) x :=
    ContinuousAt.comp_continuousWithinAt
      (f := fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        ((y : EuclideanSpace ℝ (Fin n)), refractorUnitNormal ρ y)) hF hpair
  exact hcomp.congr
    (fun y _ ↦ by rw [refractorReflection_def, refractedRayDir_def])
    (by rw [refractorReflection_def, refractedRayDir_def])

/-- Proposition 4.2 for $\kappa < -1$: $t_{\mathcal{R}}$ is continuous on
$\overline{\Omega} \setminus E$. -/
theorem continuousOn_refractorTransmission_of_lt_neg_one {n : ℕ} {κ τ r₀ z₁ z₂ A_par A_perp : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hadm : AdmissibleDomainsLtNegOne κ τ r₀ Ω D)
    (hρ : IsNearFieldRefractorLtNegOne κ r₀ Ω D ρ)
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) :
    ContinuousOn (refractorTransmission κ z₁ z₂ A_par A_perp ρ)
      (closure Ω \ refractorSingularSet Ω ρ) := by
  have heq : refractorTransmission κ z₁ z₂ A_par A_perp ρ =
      fun x ↦ 1 - refractorReflection κ z₁ z₂ A_par A_perp ρ x :=
    funext fun x ↦ refractorTransmission_def κ z₁ z₂ A_par A_perp ρ x
  rw [heq]
  exact continuousOn_const.sub (continuousOn_refractorReflection_of_lt_neg_one hadm hρ hz₁ hz₂)

/-- Remark 4.3 for $\kappa < -1$: spherical `AEStronglyMeasurable` regularity of
$r_{\mathcal{R}}$ on $\overline{\Omega}$ and $\Omega$. -/
theorem aestronglyMeasurable_refractorReflection_of_lt_neg_one {n : ℕ}
    {κ τ r₀ z₁ z₂ A_par A_perp : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hadm : AdmissibleDomainsLtNegOne κ τ r₀ Ω D)
    (hρ : IsNearFieldRefractorLtNegOne κ r₀ Ω D ρ)
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) :
    AEStronglyMeasurable (refractorReflection κ z₁ z₂ A_par A_perp ρ)
      ((MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.restrict (closure Ω)) ∧
      AEStronglyMeasurable (refractorReflection κ z₁ z₂ A_par A_perp ρ)
        ((MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.restrict Ω) :=
  aestronglyMeasurable_of_continuousOn_diff_null
    (measure_refractorSingularSet_eq_zero_of_lt_neg_one hadm hρ)
    (continuousOn_refractorReflection_of_lt_neg_one hadm hρ hz₁ hz₂)

/-- Remark 4.3 for $\kappa < -1$: spherical `AEStronglyMeasurable` regularity of
$t_{\mathcal{R}}$ on $\overline{\Omega}$ and $\Omega$. -/
theorem aestronglyMeasurable_refractorTransmission_of_lt_neg_one {n : ℕ}
    {κ τ r₀ z₁ z₂ A_par A_perp : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hadm : AdmissibleDomainsLtNegOne κ τ r₀ Ω D)
    (hρ : IsNearFieldRefractorLtNegOne κ r₀ Ω D ρ)
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) :
    AEStronglyMeasurable (refractorTransmission κ z₁ z₂ A_par A_perp ρ)
      ((MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.restrict (closure Ω)) ∧
      AEStronglyMeasurable (refractorTransmission κ z₁ z₂ A_par A_perp ρ)
        ((MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.restrict Ω) :=
  aestronglyMeasurable_of_continuousOn_diff_null
    (measure_refractorSingularSet_eq_zero_of_lt_neg_one hadm hρ)
    (continuousOn_refractorTransmission_of_lt_neg_one hadm hρ hz₁ hz₂)

/-- Continuity of `refractorUnitNormal ρ` on $\overline{\Omega} \setminus E$ in the regime
$-1 < \kappa < 0$. -/
theorem continuousOn_refractorUnitNormal_of_gt_neg_one {n : ℕ} {κ τ r₀ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hadm : AdmissibleDomainsGtNegOne κ τ r₀ Ω D)
    (hρ : IsNearFieldRefractorGtNegOne κ r₀ Ω D ρ) :
    ContinuousOn (refractorUnitNormal ρ) (closure Ω \ refractorSingularSet Ω ρ) := by
  obtain ⟨L, hlip_all⟩ := exists_lipschitzOnWith_of_admissibleGtNegOne hadm
  have hlip := hlip_all ρ hρ
  obtain ⟨C₂, hC₂_pos, hC₂_le⟩ := exists_pos_lower_bound_of_isNearFieldRefractorGtNegOne hadm hρ
  rcases (admissibleDomainsGtNegOne_def κ τ r₀ Ω D).mp hadm with
    ⟨-, hκ₁, hκ₀, -, -, -, hD_comp, -⟩
  refine continuousOn_of_seq_tendsto fun x x₀ hx_reg hx₀_reg hx_lim ↦ ?_
  have hx_cl : ∀ k, x k ∈ closure Ω := fun k ↦ (hx_reg k).1
  have hρ_lim : Tendsto (fun k ↦ ρ (x k)) atTop (𝓝 (ρ x₀)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hd : Tendsto (fun k ↦ (L : ℝ) * dist (x k) x₀) atTop (𝓝 0) := by
      simpa [mul_zero] using (tendsto_iff_dist_tendsto_zero.mp hx_lim).const_mul (L : ℝ)
    exact (hd.eventually (gt_mem_nhds hε)).mono fun k hk ↦
      (hlip.dist_le_mul (x k) (hx_cl k) x₀ hx₀_reg.1).trans_lt hk
  refine tendsto_of_subseq_subseq fun ψ hψ_mono ↦ ?_
  choose P hPD b hsupp using fun j ↦ (isNearFieldRefractorGtNegOne_iff.mp hρ).2 (x (ψ j))
    (hx_cl (ψ j))
  obtain ⟨-, P₀, hP₀_D, b₀, φ, hφ_mono, hP_lim, hb_lim, hb₁, hb₂⟩ :=
    exists_subseq_supporting_oval_gt_neg_one (ρ := fun _ ↦ ρ) (x := fun j ↦ x (ψ j))
      hadm hD_comp Subset.rfl hC₂_pos hPD
      (fun j ↦ hC₂_le (x (ψ j)) (hx_cl (ψ j)))
      (fun j ↦ ((isNearFieldRefractorGtNegOne_iff.mp hρ).1 (x (ψ j)) (hx_cl (ψ j))).2) hsupp
  have hcomp_mono : StrictMono (ψ ∘ φ) := hψ_mono.comp hφ_mono
  have hx_sub : Tendsto (fun j ↦ x (ψ (φ j))) atTop (𝓝 x₀) :=
    hx_lim.comp hcomp_mono.tendsto_atTop
  have hρ_sub : Tendsto (fun j ↦ ρ (x (ψ (φ j)))) atTop (𝓝 (ρ x₀)) :=
    hρ_lim.comp hcomp_mono.tendsto_atTop
  have hsupp₀ : IsSupportingOvalGtNegOne κ Ω ρ x₀ P₀ b₀ :=
    isSupportingOvalGtNegOne_of_tendsto (ρ := fun _ ↦ ρ) κ hb₁ hb₂ hx_sub hP_lim hb_lim
      (fun _ _ ↦ tendsto_const_nhds) hρ_sub (fun j ↦ hsupp (φ j))
  let z : ℕ → EuclideanSpace ℝ (Fin n) :=
    fun j ↦ ρ (x (ψ (φ j))) • (x (ψ (φ j)) : EuclideanSpace ℝ (Fin n))
  let z₀ : EuclideanSpace ℝ (Fin n) := ρ x₀ • (x₀ : EuclideanSpace ℝ (Fin n))
  have hz_mem : ∀ j, z j ∈ refractingOvalGtNegOne κ (P (φ j)) (b (φ j)) := fun j ↦ by
    have hρ_ub := ((isNearFieldRefractorGtNegOne_iff.mp hρ).1 _ (hx_cl (ψ (φ j)))).2
    have hcapj := (lt_inner_of_isSupportingOvalGtNegOne hadm (hPD (φ j)) hρ_ub
      (hsupp (φ j))).2 _ (hx_cl (ψ (φ j)))
    have heqj := (isSupportingOvalGtNegOne_iff.mp (hsupp (φ j))).2.2.2
    exact mem_refractingOvalGtNegOne_iff.mpr ⟨x (ψ (φ j)), hcapj.le, by dsimp [z]; rw [heqj]⟩
  have hz_lim : Tendsto z atTop (𝓝 z₀) :=
    hρ_sub.smul (continuous_subtype_val.tendsto x₀ |>.comp hx_sub)
  obtain ⟨-, -, -, -, -, hunit_lim⟩ :=
    tendsto_refractingOvalGtNegOne_and_normal hκ₁ hκ₀ hb₁ hb₂ hP_lim hb_lim hz_mem hz_lim
  refine ⟨φ, hφ_mono, ?_⟩
  have h_eq_j : ∀ j, refractorUnitNormal ρ (x (ψ (φ j))) =
      let ν := ‖z j‖⁻¹ • z j - κ • (‖P (φ j) - z j‖⁻¹ • (P (φ j) - z j))
      ‖ν‖⁻¹ • ν := fun j ↦ by
    have hpos := ((isNearFieldRefractorGtNegOne_iff.mp hρ).1 _ (hx_cl (ψ (φ j)))).1
    have hnorm := (regularPoint_snell_and_normal_of_gt_neg_one hadm hρ (hx_reg (ψ (φ j)))
      (hPD (φ j)) (hsupp (φ j))).2.2.2.2.1
    rw [hnorm, ← ovalUnitNormal_eq_of_pos hpos]
  have h_eq_0 : refractorUnitNormal ρ x₀ =
      let ν₀ := ‖z₀‖⁻¹ • z₀ - κ • (‖P₀ - z₀‖⁻¹ • (P₀ - z₀))
      ‖ν₀‖⁻¹ • ν₀ := by
    have hpos := ((isNearFieldRefractorGtNegOne_iff.mp hρ).1 x₀ hx₀_reg.1).1
    have hnorm := (regularPoint_snell_and_normal_of_gt_neg_one hadm hρ hx₀_reg hP₀_D
      hsupp₀).2.2.2.2.1
    rw [hnorm, ← ovalUnitNormal_eq_of_pos hpos]
  rw [h_eq_0]
  exact hunit_lim.congr fun j ↦ (h_eq_j j).symm

/-- Proposition 4.2 for $-1 < \kappa < 0$: $r_{\mathcal{R}}$ is continuous on
$\overline{\Omega} \setminus E$. -/
theorem continuousOn_refractorReflection_of_gt_neg_one {n : ℕ} {κ τ r₀ z₁ z₂ A_par A_perp : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hadm : AdmissibleDomainsGtNegOne κ τ r₀ Ω D)
    (hρ : IsNearFieldRefractorGtNegOne κ r₀ Ω D ρ)
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) :
    ContinuousOn (refractorReflection κ z₁ z₂ A_par A_perp ρ)
      (closure Ω \ refractorSingularSet Ω ρ) := by
  rcases (admissibleDomainsGtNegOne_def κ τ r₀ Ω D).mp hadm with ⟨-, hκ₁, hκ₀, -⟩
  have hν_cont := continuousOn_refractorUnitNormal_of_gt_neg_one hadm hρ
  intro x hx
  have ht_mem := refracted_inner_mem_Icc_of_gt_neg_one hadm hρ hx
  rw [refractedRayDir_def] at ht_mem
  obtain ⟨hd₁, hd₂⟩ := fresnel_denoms_ne_zero_of_gt_neg_one hκ₁ hκ₀ hz₁ hz₂ ht_mem
  have hF := (continuousAt_fresnelReflectionCoeff_snellRefractedVector
    (A_par := A_par) (A_perp := A_perp) hd₁ hd₂).1
  have hpair : ContinuousWithinAt
      (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        ((y : EuclideanSpace ℝ (Fin n)), refractorUnitNormal ρ y))
      (closure Ω \ refractorSingularSet Ω ρ) x :=
    continuous_subtype_val.continuousWithinAt.prodMk (hν_cont x hx)
  have hcomp : ContinuousWithinAt
      (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        fresnelReflectionCoeff κ z₁ z₂ A_par A_perp
          ⟪(y : EuclideanSpace ℝ (Fin n)),
            snellRefractedVector κ (y : EuclideanSpace ℝ (Fin n)) (refractorUnitNormal ρ y)⟫_ℝ)
      (closure Ω \ refractorSingularSet Ω ρ) x :=
    ContinuousAt.comp_continuousWithinAt
      (f := fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        ((y : EuclideanSpace ℝ (Fin n)), refractorUnitNormal ρ y)) hF hpair
  exact hcomp.congr
    (fun y _ ↦ by rw [refractorReflection_def, refractedRayDir_def])
    (by rw [refractorReflection_def, refractedRayDir_def])

/-- Proposition 4.2 for $-1 < \kappa < 0$: $t_{\mathcal{R}}$ is continuous on
$\overline{\Omega} \setminus E$. -/
theorem continuousOn_refractorTransmission_of_gt_neg_one {n : ℕ} {κ τ r₀ z₁ z₂ A_par A_perp : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hadm : AdmissibleDomainsGtNegOne κ τ r₀ Ω D)
    (hρ : IsNearFieldRefractorGtNegOne κ r₀ Ω D ρ)
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) :
    ContinuousOn (refractorTransmission κ z₁ z₂ A_par A_perp ρ)
      (closure Ω \ refractorSingularSet Ω ρ) := by
  have heq : refractorTransmission κ z₁ z₂ A_par A_perp ρ =
      fun x ↦ 1 - refractorReflection κ z₁ z₂ A_par A_perp ρ x :=
    funext fun x ↦ refractorTransmission_def κ z₁ z₂ A_par A_perp ρ x
  rw [heq]
  exact continuousOn_const.sub (continuousOn_refractorReflection_of_gt_neg_one hadm hρ hz₁ hz₂)

/-- Remark 4.3 for $-1 < \kappa < 0$: spherical `AEStronglyMeasurable` regularity
of $r_{\mathcal{R}}$ on $\overline{\Omega}$ and $\Omega$. -/
theorem aestronglyMeasurable_refractorReflection_of_gt_neg_one {n : ℕ}
    {κ τ r₀ z₁ z₂ A_par A_perp : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hadm : AdmissibleDomainsGtNegOne κ τ r₀ Ω D)
    (hρ : IsNearFieldRefractorGtNegOne κ r₀ Ω D ρ)
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) :
    AEStronglyMeasurable (refractorReflection κ z₁ z₂ A_par A_perp ρ)
      ((MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.restrict (closure Ω)) ∧
      AEStronglyMeasurable (refractorReflection κ z₁ z₂ A_par A_perp ρ)
        ((MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.restrict Ω) :=
  aestronglyMeasurable_of_continuousOn_diff_null
    (measure_refractorSingularSet_eq_zero_of_gt_neg_one hadm hρ)
    (continuousOn_refractorReflection_of_gt_neg_one hadm hρ hz₁ hz₂)

/-- Remark 4.3 for $-1 < \kappa < 0$: spherical `AEStronglyMeasurable` regularity
of $t_{\mathcal{R}}$ on $\overline{\Omega}$ and $\Omega$. -/
theorem aestronglyMeasurable_refractorTransmission_of_gt_neg_one {n : ℕ}
    {κ τ r₀ z₁ z₂ A_par A_perp : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hadm : AdmissibleDomainsGtNegOne κ τ r₀ Ω D)
    (hρ : IsNearFieldRefractorGtNegOne κ r₀ Ω D ρ)
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) :
    AEStronglyMeasurable (refractorTransmission κ z₁ z₂ A_par A_perp ρ)
      ((MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.restrict (closure Ω)) ∧
      AEStronglyMeasurable (refractorTransmission κ z₁ z₂ A_par A_perp ρ)
        ((MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.restrict Ω) :=
  aestronglyMeasurable_of_continuousOn_diff_null
    (measure_refractorSingularSet_eq_zero_of_gt_neg_one hadm hρ)
    (continuousOn_refractorTransmission_of_gt_neg_one hadm hρ hz₁ hz₂)

/-! ### Section 4: Pointwise convergence (`Lemma 4.1`) and indicator limits
`(4.12)`–`(4.14)` -/

/-- Strengthened Lemma 4.1 for $\kappa < -1$: if $\rho_k \to \rho_0$ pointwise on
$\overline{\Omega}$ with $0 < C_1 \le \rho_k(x) \le r_0$, then at every $y \in \overline{\Omega}$
outside the combined singular set $E = E(\rho_0) \cup \bigcup_k E(\rho_k)$, the full sequences of
unit normals, reflection coefficients, and transmission coefficients converge to those of $\rho_0$.
-/
theorem tendsto_refractorTransmission_of_lt_neg_one {n : ℕ}
    {κ τ r₀ C₁ z₁ z₂ A_par A_perp : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {ρ₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {y : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hadm : AdmissibleDomainsLtNegOne κ τ r₀ Ω D)
    (hρ : ∀ k, IsNearFieldRefractorLtNegOne κ r₀ Ω D (ρ k))
    (hC₁_pos : 0 < C₁) (hρ_lb : ∀ k, ∀ x ∈ closure Ω, C₁ ≤ ρ k x)
    (hlim : ∀ x ∈ closure Ω, Tendsto (fun k ↦ ρ k x) atTop (𝓝 (ρ₀ x)))
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂)
    (hy : y ∈ closure Ω \
      (refractorSingularSet Ω ρ₀ ∪ ⋃ k, refractorSingularSet Ω (ρ k))) :
    Tendsto (fun k ↦ refractorUnitNormal (ρ k) y) atTop (𝓝 (refractorUnitNormal ρ₀ y)) ∧
      Tendsto (fun k ↦ refractorReflection κ z₁ z₂ A_par A_perp (ρ k) y) atTop
        (𝓝 (refractorReflection κ z₁ z₂ A_par A_perp ρ₀ y)) ∧
      Tendsto (fun k ↦ refractorTransmission κ z₁ z₂ A_par A_perp (ρ k) y) atTop
        (𝓝 (refractorTransmission κ z₁ z₂ A_par A_perp ρ₀ y)) := by
  have hρ₀ := (isNearFieldRefractorLtNegOne_of_tendsto hadm hρ hC₁_pos hρ_lb hlim).1
  rcases (admissibleDomainsLtNegOne_def κ τ r₀ Ω D).mp hadm with ⟨-, hκ, -, -, -, hD_comp, -⟩
  rcases hy with ⟨hy_cl, hy_nsing⟩
  have hy_reg₀ : y ∈ closure Ω \ refractorSingularSet Ω ρ₀ :=
    ⟨hy_cl, fun h ↦ hy_nsing (Or.inl h)⟩
  have hy_reg : ∀ k, y ∈ closure Ω \ refractorSingularSet Ω (ρ k) :=
    fun k ↦ ⟨hy_cl, fun h ↦ hy_nsing (Or.inr (mem_iUnion.mpr ⟨k, h⟩))⟩
  have hν_lim : Tendsto (fun k ↦ refractorUnitNormal (ρ k) y) atTop
      (𝓝 (refractorUnitNormal ρ₀ y)) := by
    refine tendsto_of_subseq_subseq fun ψ hψ_mono ↦ ?_
    choose P hPD b hsupp using fun j ↦ (isNearFieldRefractorLtNegOne_iff.mp (hρ (ψ j))).2 y hy_cl
    obtain ⟨-, P₀, hP₀_D, b₀, φ, hφ_mono, hP_lim, hb_lim, hb₁, hb₂⟩ :=
      exists_subseq_supporting_oval_lt_neg_one (ρ := fun j ↦ ρ (ψ j)) (x := fun _ ↦ y)
        hadm hD_comp Subset.rfl hC₁_pos (fun _ ↦ hy_cl) hPD
        (fun j ↦ hρ_lb (ψ j) y hy_cl)
        (fun j ↦ ((isNearFieldRefractorLtNegOne_iff.mp (hρ (ψ j))).1 y hy_cl).2) hsupp
    have hcomp_mono : StrictMono (ψ ∘ φ) := hψ_mono.comp hφ_mono
    have hsupp₀ : IsSupportingOvalLtNegOne κ Ω ρ₀ y P₀ b₀ :=
      isSupportingOvalLtNegOne_of_tendsto (ρ := fun j ↦ ρ (ψ (φ j))) (x := fun _ ↦ y)
        hκ hb₁ hb₂ tendsto_const_nhds hP_lim hb_lim
        (fun x hx ↦ (hlim x hx).comp hcomp_mono.tendsto_atTop)
        ((hlim y hy_cl).comp hcomp_mono.tendsto_atTop) (fun j ↦ hsupp (φ j))
    let z : ℕ → EuclideanSpace ℝ (Fin n) := fun j ↦ ρ (ψ (φ j)) y • (y : EuclideanSpace ℝ (Fin n))
    let z₀ : EuclideanSpace ℝ (Fin n) := ρ₀ y • (y : EuclideanSpace ℝ (Fin n))
    have hz_mem : ∀ j, z j ∈ refractingOvalLtNegOne κ (P (φ j)) (b (φ j)) := fun j ↦ by
      rcases isSupportingOvalLtNegOne_iff.mp (hsupp (φ j)) with ⟨-, -, hcapj, -, heqj⟩
      have hPj_ne := ((sInf_norm_closure_pos_of_admissibleLtNegOne hadm).2.2 (P (φ j))
        (hPD (φ j))).2.2.1
      have hcap_mul : ovalCapThreshold κ (P (φ j)) (b (φ j)) * ‖P (φ j)‖ ≤
          ⟪(y : EuclideanSpace ℝ (Fin n)), P (φ j)⟫_ℝ := by
        have hm := mul_le_mul_of_nonneg_right (hcapj y hy_cl) (norm_nonneg (P (φ j)))
        rwa [real_inner_smul_right, inv_mul_eq_div,
          div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hPj_ne)] at hm
      exact mem_refractingOvalLtNegOne_iff.mpr ⟨y, hcap_mul, by dsimp [z]; rw [heqj]⟩
    have hz_lim : Tendsto z atTop (𝓝 z₀) :=
      ((hlim y hy_cl).comp hcomp_mono.tendsto_atTop).smul tendsto_const_nhds
    obtain ⟨-, -, -, -, -, hunit_lim⟩ :=
      tendsto_refractingOvalLtNegOne_and_normal hκ hb₁ hb₂ hP_lim hb_lim hz_mem hz_lim
    refine ⟨φ, hφ_mono, ?_⟩
    have h_eq_j : ∀ j, refractorUnitNormal (ρ (ψ (φ j))) y =
        let ν := ‖z j‖⁻¹ • z j - κ • (‖P (φ j) - z j‖⁻¹ • (P (φ j) - z j))
        ‖ν‖⁻¹ • ν := fun j ↦ by
      have hpos := ((isNearFieldRefractorLtNegOne_iff.mp (hρ (ψ (φ j)))).1 y hy_cl).1
      rw [refractorUnitNormal_eq_of_isSupportingOvalLtNegOne hadm (hρ (ψ (φ j)))
        (hy_reg (ψ (φ j))) (hPD (φ j)) (hsupp (φ j)), ← ovalUnitNormal_eq_of_pos hpos]
    have h_eq_0 : refractorUnitNormal ρ₀ y =
        let ν₀ := ‖z₀‖⁻¹ • z₀ - κ • (‖P₀ - z₀‖⁻¹ • (P₀ - z₀))
        ‖ν₀‖⁻¹ • ν₀ := by
      have hpos := ((isNearFieldRefractorLtNegOne_iff.mp hρ₀).1 y hy_cl).1
      rw [refractorUnitNormal_eq_of_isSupportingOvalLtNegOne hadm hρ₀ hy_reg₀ hP₀_D hsupp₀,
        ← ovalUnitNormal_eq_of_pos hpos]
    rw [h_eq_0]
    exact hunit_lim.congr fun j ↦ (h_eq_j j).symm
  have ht_mem := refracted_inner_mem_Icc_of_lt_neg_one hadm hρ₀ hy_reg₀
  rw [refractedRayDir_def] at ht_mem
  obtain ⟨hd₁, hd₂⟩ := fresnel_denoms_ne_zero_of_lt_neg_one hκ hz₁ hz₂ ht_mem
  obtain ⟨hFr, hFt⟩ := continuousAt_fresnelReflectionCoeff_snellRefractedVector
    (A_par := A_par) (A_perp := A_perp) hd₁ hd₂
  have hpair : Tendsto (fun k ↦ ((y : EuclideanSpace ℝ (Fin n)), refractorUnitNormal (ρ k) y))
      atTop (𝓝 ((y : EuclideanSpace ℝ (Fin n)), refractorUnitNormal ρ₀ y)) :=
    tendsto_const_nhds.prodMk_nhds hν_lim
  have hr_lim_t : fresnelReflectionCoeff κ z₁ z₂ A_par A_perp
      ⟪(y : EuclideanSpace ℝ (Fin n)),
        snellRefractedVector κ (y : EuclideanSpace ℝ (Fin n)) (refractorUnitNormal ρ₀ y)⟫_ℝ =
      refractorReflection κ z₁ z₂ A_par A_perp ρ₀ y := by
    rw [← refractedRayDir_def, ← refractorReflection_def]
  have ht_lim_t : fresnelTransmissionCoeff κ z₁ z₂ A_par A_perp
      ⟪(y : EuclideanSpace ℝ (Fin n)),
        snellRefractedVector κ (y : EuclideanSpace ℝ (Fin n)) (refractorUnitNormal ρ₀ y)⟫_ℝ =
      refractorTransmission κ z₁ z₂ A_par A_perp ρ₀ y := by
    rw [fresnelTransmissionCoeff_def, ← refractedRayDir_def, ← refractorReflection_def,
      ← refractorTransmission_def]
  refine ⟨hν_lim, ?_, ?_⟩
  · have h := (hFr.tendsto.comp hpair).congr fun k ↦ by
      change fresnelReflectionCoeff κ z₁ z₂ A_par A_perp
        ⟪(y : EuclideanSpace ℝ (Fin n)),
          snellRefractedVector κ (y : EuclideanSpace ℝ (Fin n)) (refractorUnitNormal (ρ k) y)⟫_ℝ =
        refractorReflection κ z₁ z₂ A_par A_perp (ρ k) y
      rw [← refractedRayDir_def, ← refractorReflection_def]
    simpa only [hr_lim_t] using h
  · have h := (hFt.tendsto.comp hpair).congr fun k ↦ by
      change fresnelTransmissionCoeff κ z₁ z₂ A_par A_perp
        ⟪(y : EuclideanSpace ℝ (Fin n)),
          snellRefractedVector κ (y : EuclideanSpace ℝ (Fin n)) (refractorUnitNormal (ρ k) y)⟫_ℝ =
        refractorTransmission κ z₁ z₂ A_par A_perp (ρ k) y
      rw [fresnelTransmissionCoeff_def, ← refractedRayDir_def, ← refractorReflection_def,
        ← refractorTransmission_def]
    simpa only [ht_lim_t] using h

/-- Subsequence formulation of Lemma 4.1 for $\kappa < -1$. -/
theorem exists_subseq_tendsto_refractorTransmission_of_lt_neg_one {n : ℕ}
    {κ τ r₀ C₁ z₁ z₂ A_par A_perp : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {ρ₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {y : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hadm : AdmissibleDomainsLtNegOne κ τ r₀ Ω D)
    (hρ : ∀ k, IsNearFieldRefractorLtNegOne κ r₀ Ω D (ρ k))
    (hC₁_pos : 0 < C₁) (hρ_lb : ∀ k, ∀ x ∈ closure Ω, C₁ ≤ ρ k x)
    (hlim : ∀ x ∈ closure Ω, Tendsto (fun k ↦ ρ k x) atTop (𝓝 (ρ₀ x)))
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂)
    (hy : y ∈ closure Ω \
      (refractorSingularSet Ω ρ₀ ∪ ⋃ k, refractorSingularSet Ω (ρ k))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun j ↦ refractorTransmission κ z₁ z₂ A_par A_perp (ρ (φ j)) y) atTop
        (𝓝 (refractorTransmission κ z₁ z₂ A_par A_perp ρ₀ y)) :=
  ⟨id, strictMono_id,
    (tendsto_refractorTransmission_of_lt_neg_one hadm hρ hC₁_pos hρ_lb hlim hz₁ hz₂ hy).2.2⟩

/-- Strengthened Lemma 4.1 for $-1 < \kappa < 0$: full-sequence convergence of
unit normals, reflection coefficients, and transmission coefficients outside the combined singular
set. -/
theorem tendsto_refractorTransmission_of_gt_neg_one {n : ℕ}
    {κ τ r₀ C₂ z₁ z₂ A_par A_perp : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {ρ₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {y : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hadm : AdmissibleDomainsGtNegOne κ τ r₀ Ω D)
    (hρ : ∀ k, IsNearFieldRefractorGtNegOne κ r₀ Ω D (ρ k))
    (hC₂_pos : 0 < C₂) (hρ_lb : ∀ k, ∀ x ∈ closure Ω, C₂ ≤ ρ k x)
    (hlim : ∀ x ∈ closure Ω, Tendsto (fun k ↦ ρ k x) atTop (𝓝 (ρ₀ x)))
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂)
    (hy : y ∈ closure Ω \
      (refractorSingularSet Ω ρ₀ ∪ ⋃ k, refractorSingularSet Ω (ρ k))) :
    Tendsto (fun k ↦ refractorUnitNormal (ρ k) y) atTop (𝓝 (refractorUnitNormal ρ₀ y)) ∧
      Tendsto (fun k ↦ refractorReflection κ z₁ z₂ A_par A_perp (ρ k) y) atTop
        (𝓝 (refractorReflection κ z₁ z₂ A_par A_perp ρ₀ y)) ∧
      Tendsto (fun k ↦ refractorTransmission κ z₁ z₂ A_par A_perp (ρ k) y) atTop
        (𝓝 (refractorTransmission κ z₁ z₂ A_par A_perp ρ₀ y)) := by
  have hρ₀ := (isNearFieldRefractorGtNegOne_of_tendsto hadm hρ hC₂_pos hρ_lb hlim).1
  rcases (admissibleDomainsGtNegOne_def κ τ r₀ Ω D).mp hadm with
    ⟨-, hκ₁, hκ₀, -, -, -, hD_comp, -⟩
  rcases hy with ⟨hy_cl, hy_nsing⟩
  have hy_reg₀ : y ∈ closure Ω \ refractorSingularSet Ω ρ₀ :=
    ⟨hy_cl, fun h ↦ hy_nsing (Or.inl h)⟩
  have hy_reg : ∀ k, y ∈ closure Ω \ refractorSingularSet Ω (ρ k) :=
    fun k ↦ ⟨hy_cl, fun h ↦ hy_nsing (Or.inr (mem_iUnion.mpr ⟨k, h⟩))⟩
  have hν_lim : Tendsto (fun k ↦ refractorUnitNormal (ρ k) y) atTop
      (𝓝 (refractorUnitNormal ρ₀ y)) := by
    refine tendsto_of_subseq_subseq fun ψ hψ_mono ↦ ?_
    choose P hPD b hsupp using fun j ↦ (isNearFieldRefractorGtNegOne_iff.mp (hρ (ψ j))).2 y hy_cl
    obtain ⟨-, P₀, hP₀_D, b₀, φ, hφ_mono, hP_lim, hb_lim, hb₁, hb₂⟩ :=
      exists_subseq_supporting_oval_gt_neg_one (ρ := fun j ↦ ρ (ψ j)) (x := fun _ ↦ y)
        hadm hD_comp Subset.rfl hC₂_pos hPD
        (fun j ↦ hρ_lb (ψ j) y hy_cl)
        (fun j ↦ ((isNearFieldRefractorGtNegOne_iff.mp (hρ (ψ j))).1 y hy_cl).2) hsupp
    have hcomp_mono : StrictMono (ψ ∘ φ) := hψ_mono.comp hφ_mono
    have hsupp₀ : IsSupportingOvalGtNegOne κ Ω ρ₀ y P₀ b₀ :=
      isSupportingOvalGtNegOne_of_tendsto (ρ := fun j ↦ ρ (ψ (φ j))) (x := fun _ ↦ y)
        κ hb₁ hb₂ tendsto_const_nhds hP_lim hb_lim
        (fun x hx ↦ (hlim x hx).comp hcomp_mono.tendsto_atTop)
        ((hlim y hy_cl).comp hcomp_mono.tendsto_atTop) (fun j ↦ hsupp (φ j))
    let z : ℕ → EuclideanSpace ℝ (Fin n) := fun j ↦ ρ (ψ (φ j)) y • (y : EuclideanSpace ℝ (Fin n))
    let z₀ : EuclideanSpace ℝ (Fin n) := ρ₀ y • (y : EuclideanSpace ℝ (Fin n))
    have hz_mem : ∀ j, z j ∈ refractingOvalGtNegOne κ (P (φ j)) (b (φ j)) := fun j ↦ by
      have hρ_ub := ((isNearFieldRefractorGtNegOne_iff.mp (hρ (ψ (φ j)))).1 y hy_cl).2
      have hcapj := (lt_inner_of_isSupportingOvalGtNegOne hadm (hPD (φ j)) hρ_ub
        (hsupp (φ j))).2 y hy_cl
      have heqj := (isSupportingOvalGtNegOne_iff.mp (hsupp (φ j))).2.2.2
      exact mem_refractingOvalGtNegOne_iff.mpr ⟨y, hcapj.le, by dsimp [z]; rw [heqj]⟩
    have hz_lim : Tendsto z atTop (𝓝 z₀) :=
      ((hlim y hy_cl).comp hcomp_mono.tendsto_atTop).smul tendsto_const_nhds
    obtain ⟨-, -, -, -, -, hunit_lim⟩ :=
      tendsto_refractingOvalGtNegOne_and_normal hκ₁ hκ₀ hb₁ hb₂ hP_lim hb_lim hz_mem hz_lim
    refine ⟨φ, hφ_mono, ?_⟩
    have h_eq_j : ∀ j, refractorUnitNormal (ρ (ψ (φ j))) y =
        let ν := ‖z j‖⁻¹ • z j - κ • (‖P (φ j) - z j‖⁻¹ • (P (φ j) - z j))
        ‖ν‖⁻¹ • ν := fun j ↦ by
      have hpos := ((isNearFieldRefractorGtNegOne_iff.mp (hρ (ψ (φ j)))).1 y hy_cl).1
      have hnorm := (regularPoint_snell_and_normal_of_gt_neg_one hadm (hρ (ψ (φ j)))
        (hy_reg (ψ (φ j))) (hPD (φ j)) (hsupp (φ j))).2.2.2.2.1
      rw [hnorm, ← ovalUnitNormal_eq_of_pos hpos]
    have h_eq_0 : refractorUnitNormal ρ₀ y =
        let ν₀ := ‖z₀‖⁻¹ • z₀ - κ • (‖P₀ - z₀‖⁻¹ • (P₀ - z₀))
        ‖ν₀‖⁻¹ • ν₀ := by
      have hpos := ((isNearFieldRefractorGtNegOne_iff.mp hρ₀).1 y hy_cl).1
      have hnorm := (regularPoint_snell_and_normal_of_gt_neg_one hadm hρ₀ hy_reg₀ hP₀_D
        hsupp₀).2.2.2.2.1
      rw [hnorm, ← ovalUnitNormal_eq_of_pos hpos]
    rw [h_eq_0]
    exact hunit_lim.congr fun j ↦ (h_eq_j j).symm
  have ht_mem := refracted_inner_mem_Icc_of_gt_neg_one hadm hρ₀ hy_reg₀
  rw [refractedRayDir_def] at ht_mem
  obtain ⟨hd₁, hd₂⟩ := fresnel_denoms_ne_zero_of_gt_neg_one hκ₁ hκ₀ hz₁ hz₂ ht_mem
  obtain ⟨hFr, hFt⟩ := continuousAt_fresnelReflectionCoeff_snellRefractedVector
    (A_par := A_par) (A_perp := A_perp) hd₁ hd₂
  have hpair : Tendsto (fun k ↦ ((y : EuclideanSpace ℝ (Fin n)), refractorUnitNormal (ρ k) y))
      atTop (𝓝 ((y : EuclideanSpace ℝ (Fin n)), refractorUnitNormal ρ₀ y)) :=
    tendsto_const_nhds.prodMk_nhds hν_lim
  have hr_lim_t : fresnelReflectionCoeff κ z₁ z₂ A_par A_perp
      ⟪(y : EuclideanSpace ℝ (Fin n)),
        snellRefractedVector κ (y : EuclideanSpace ℝ (Fin n)) (refractorUnitNormal ρ₀ y)⟫_ℝ =
      refractorReflection κ z₁ z₂ A_par A_perp ρ₀ y := by
    rw [← refractedRayDir_def, ← refractorReflection_def]
  have ht_lim_t : fresnelTransmissionCoeff κ z₁ z₂ A_par A_perp
      ⟪(y : EuclideanSpace ℝ (Fin n)),
        snellRefractedVector κ (y : EuclideanSpace ℝ (Fin n)) (refractorUnitNormal ρ₀ y)⟫_ℝ =
      refractorTransmission κ z₁ z₂ A_par A_perp ρ₀ y := by
    rw [fresnelTransmissionCoeff_def, ← refractedRayDir_def, ← refractorReflection_def,
      ← refractorTransmission_def]
  refine ⟨hν_lim, ?_, ?_⟩
  · have h := (hFr.tendsto.comp hpair).congr fun k ↦ by
      change fresnelReflectionCoeff κ z₁ z₂ A_par A_perp
        ⟪(y : EuclideanSpace ℝ (Fin n)),
          snellRefractedVector κ (y : EuclideanSpace ℝ (Fin n)) (refractorUnitNormal (ρ k) y)⟫_ℝ =
        refractorReflection κ z₁ z₂ A_par A_perp (ρ k) y
      rw [← refractedRayDir_def, ← refractorReflection_def]
    simpa only [hr_lim_t] using h
  · have h := (hFt.tendsto.comp hpair).congr fun k ↦ by
      change fresnelTransmissionCoeff κ z₁ z₂ A_par A_perp
        ⟪(y : EuclideanSpace ℝ (Fin n)),
          snellRefractedVector κ (y : EuclideanSpace ℝ (Fin n)) (refractorUnitNormal (ρ k) y)⟫_ℝ =
        refractorTransmission κ z₁ z₂ A_par A_perp (ρ k) y
      rw [fresnelTransmissionCoeff_def, ← refractedRayDir_def, ← refractorReflection_def,
        ← refractorTransmission_def]
    simpa only [ht_lim_t] using h

/-- Subsequence formulation of Lemma 4.1 for $-1 < \kappa < 0$. -/
theorem exists_subseq_tendsto_refractorTransmission_of_gt_neg_one {n : ℕ}
    {κ τ r₀ C₂ z₁ z₂ A_par A_perp : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {ρ₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {y : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hadm : AdmissibleDomainsGtNegOne κ τ r₀ Ω D)
    (hρ : ∀ k, IsNearFieldRefractorGtNegOne κ r₀ Ω D (ρ k))
    (hC₂_pos : 0 < C₂) (hρ_lb : ∀ k, ∀ x ∈ closure Ω, C₂ ≤ ρ k x)
    (hlim : ∀ x ∈ closure Ω, Tendsto (fun k ↦ ρ k x) atTop (𝓝 (ρ₀ x)))
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂)
    (hy : y ∈ closure Ω \
      (refractorSingularSet Ω ρ₀ ∪ ⋃ k, refractorSingularSet Ω (ρ k))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun j ↦ refractorTransmission κ z₁ z₂ A_par A_perp (ρ (φ j)) y) atTop
        (𝓝 (refractorTransmission κ z₁ z₂ A_par A_perp ρ₀ y)) :=
  ⟨id, strictMono_id,
    (tendsto_refractorTransmission_of_gt_neg_one hadm hρ hC₂_pos hρ_lb hlim hz₁ hz₂ hy).2.2⟩

/-- Theorem 4.1(a)–(c) (`(4.12)`–`(4.14)`, `Theorem 4.1`) for
$\kappa < -1$: pointwise `limsup` and `liminf` identities and upper bound for
$\chi_{\mathcal{T}_{\mathcal{R}_k}(K)}(y) t_k(y)$ when $K \subseteq \overline{D}$ is compact. -/
theorem indicator_refractorTransmission_limits_lt_neg_one {n : ℕ}
    {κ τ r₀ C₁ z₁ z₂ A_par A_perp : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D K : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {ρ₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {y : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hadm : AdmissibleDomainsLtNegOne κ τ r₀ Ω D)
    (hρ : ∀ k, IsNearFieldRefractorLtNegOne κ r₀ Ω D (ρ k))
    (hC₁_pos : 0 < C₁) (hρ_lb : ∀ k, ∀ x ∈ closure Ω, C₁ ≤ ρ k x)
    (hlim : ∀ x ∈ closure Ω, Tendsto (fun k ↦ ρ k x) atTop (𝓝 (ρ₀ x)))
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (hA : 0 < A_par ^ 2 + A_perp ^ 2)
    (hK : IsCompact K) (hK_sub : K ⊆ closure D)
    (hy : y ∈ closure Ω \
      (refractorSingularSet Ω ρ₀ ∪ ⋃ k, refractorSingularSet Ω (ρ k))) :
    let F := fun k ↦ traceMapLtNegOne κ Ω D (ρ k) K
    let χ := fun k ↦ (F k).indicator (fun _ ↦ (1 : ℝ)) y
    let t := fun k ↦ refractorTransmission κ z₁ z₂ A_par A_perp (ρ k) y
    let t₀ := refractorTransmission κ z₁ z₂ A_par A_perp ρ₀ y
    limsup (fun k ↦ χ k * t k) atTop = t₀ * limsup χ atTop ∧
      liminf (fun k ↦ χ k * t k) atTop = t₀ * liminf χ atTop ∧
      limsup (fun k ↦ χ k * t k) atTop ≤
        (traceMapLtNegOne κ Ω D ρ₀ K).indicator (fun _ ↦ (1 : ℝ)) y * t₀ := by
  have ht_lim :=
    (tendsto_refractorTransmission_of_lt_neg_one (A_par := A_par) (A_perp := A_perp)
      hadm hρ hC₁_pos hρ_lb hlim hz₁ hz₂ hy).2.2
  have ht_bounds : ∀ k, 0 ≤ refractorTransmission κ z₁ z₂ A_par A_perp (ρ k) y ∧
      refractorTransmission κ z₁ z₂ A_par A_perp (ρ k) y ≤ 1 := fun k ↦ by
    obtain ⟨ε, -, -, -, hC_lt, hb⟩ :=
      exists_refractor_fresnel_bounds_lt_neg_one hadm (hρ k) hz₁ hz₂ hA
    have hy_reg : y ∈ closure Ω \ refractorSingularSet Ω (ρ k) :=
      ⟨hy.1, fun h ↦ hy.2 (Or.inr (mem_iUnion.mpr ⟨k, h⟩))⟩
    obtain ⟨hlb, hub⟩ := hb y hy_reg
    exact ⟨by linarith, hub⟩
  have hls_sub := limsup_traceMapLtNegOne_subset hadm hρ hC₁_pos hρ_lb hlim hK hK_sub
  exact indicator_one_mul_limsup_liminf (fun k ↦ traceMapLtNegOne κ Ω D (ρ k) K)
    (traceMapLtNegOne κ Ω D ρ₀ K) (fun k ↦ (ht_bounds k).1) (fun k ↦ (ht_bounds k).2)
    ht_lim y (@hls_sub y)

/-- Theorem 4.1(a)–(c) (`(4.12)`–`(4.14)`, `Theorem 4.1`) for
$-1 < \kappa < 0$. -/
theorem indicator_refractorTransmission_limits_gt_neg_one {n : ℕ}
    {κ τ r₀ C₂ z₁ z₂ A_par A_perp : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D K : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {ρ₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {y : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hadm : AdmissibleDomainsGtNegOne κ τ r₀ Ω D)
    (hρ : ∀ k, IsNearFieldRefractorGtNegOne κ r₀ Ω D (ρ k))
    (hC₂_pos : 0 < C₂) (hρ_lb : ∀ k, ∀ x ∈ closure Ω, C₂ ≤ ρ k x)
    (hlim : ∀ x ∈ closure Ω, Tendsto (fun k ↦ ρ k x) atTop (𝓝 (ρ₀ x)))
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (hA : 0 < A_par ^ 2 + A_perp ^ 2)
    (hK : IsCompact K) (hK_sub : K ⊆ closure D)
    (hy : y ∈ closure Ω \
      (refractorSingularSet Ω ρ₀ ∪ ⋃ k, refractorSingularSet Ω (ρ k))) :
    let F := fun k ↦ traceMapGtNegOne κ Ω D (ρ k) K
    let χ := fun k ↦ (F k).indicator (fun _ ↦ (1 : ℝ)) y
    let t := fun k ↦ refractorTransmission κ z₁ z₂ A_par A_perp (ρ k) y
    let t₀ := refractorTransmission κ z₁ z₂ A_par A_perp ρ₀ y
    limsup (fun k ↦ χ k * t k) atTop = t₀ * limsup χ atTop ∧
      liminf (fun k ↦ χ k * t k) atTop = t₀ * liminf χ atTop ∧
      limsup (fun k ↦ χ k * t k) atTop ≤
        (traceMapGtNegOne κ Ω D ρ₀ K).indicator (fun _ ↦ (1 : ℝ)) y * t₀ := by
  have ht_lim :=
    (tendsto_refractorTransmission_of_gt_neg_one (A_par := A_par) (A_perp := A_perp)
      hadm hρ hC₂_pos hρ_lb hlim hz₁ hz₂ hy).2.2
  have ht_bounds : ∀ k, 0 ≤ refractorTransmission κ z₁ z₂ A_par A_perp (ρ k) y ∧
      refractorTransmission κ z₁ z₂ A_par A_perp (ρ k) y ≤ 1 := fun k ↦ by
    obtain ⟨ε, -, -, -, hC_lt, hb⟩ :=
      exists_refractor_fresnel_bounds_gt_neg_one hadm (hρ k) hz₁ hz₂ hA
    have hy_reg : y ∈ closure Ω \ refractorSingularSet Ω (ρ k) :=
      ⟨hy.1, fun h ↦ hy.2 (Or.inr (mem_iUnion.mpr ⟨k, h⟩))⟩
    obtain ⟨hlb, hub⟩ := hb y hy_reg
    exact ⟨by linarith, hub⟩
  have hls_sub := limsup_traceMapGtNegOne_subset hadm hρ hC₂_pos hρ_lb hlim hK hK_sub
  exact indicator_one_mul_limsup_liminf (fun k ↦ traceMapGtNegOne κ Ω D (ρ k) K)
    (traceMapGtNegOne κ Ω D ρ₀ K) (fun k ↦ (ht_bounds k).1) (fun k ↦ (ht_bounds k).2)
    ht_lim y (@hls_sub y)

/-! ### Section 5: Refractor-level counterexamples to Proposition 4.1 -/

private lemma single_oval_refractor_witness_lt_neg_one :
    ∃ (Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
      (D : Set (EuclideanSpace ℝ (Fin 2)))
      (ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ)
      (x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1),
      AdmissibleDomainsLtNegOne (-2) 1 (1 / 30) Ω D ∧
      (∀ x ∈ closure Ω, ∀ Q ∈ closure D, ∀ r ∈ Set.Icc (0 : ℝ) (1 / 30),
        (1 : ℝ) + (-2 : ℝ)⁻¹ ≤
          ⟪x.1, ‖Q - r • x.1‖⁻¹ • (Q - r • x.1)⟫_ℝ) ∧
      IsNearFieldRefractorLtNegOne (-2) (1 / 30) Ω D ρ ∧
      x₀ ∈ Ω ∧
      x₀ ∉ refractorSingularSet Ω ρ ∧
      ⟪x₀.1, refractedRayDir (-2) ρ x₀⟫_ℝ = 1 := by
  let κ : ℝ := -2
  let τ : ℝ := 1
  let r₀ : ℝ := 1 / 30
  let P : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hP_norm : ‖P‖ = 1 := by simp [P]
  have hP_ne : P ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hP_norm; norm_num at hP_norm
  let Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    {x | (99 / 100 : ℝ) < ⟪x.1, P⟫_ℝ}
  let x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    ⟨P, by rw [mem_sphere_zero_iff_norm, hP_norm]⟩
  have hx₀_inner : ⟪x₀.1, P⟫_ℝ = 1 := by
    change ⟪P, P⟫_ℝ = 1
    rw [real_inner_self_eq_norm_sq, hP_norm, one_pow]
  have hx₀_mem : x₀ ∈ Ω := by
    simp only [Ω, mem_ofPred_eq, hx₀_inner]
    norm_num
  have hΩ_open : IsOpen Ω :=
    isOpen_lt continuous_const (continuous_subtype_val.inner continuous_const)
  have hcl_sub : closure Ω ⊆ {x | (99 / 100 : ℝ) ≤ ⟪x.1, P⟫_ℝ} :=
    closure_minimal (fun _ (hx : (99 / 100 : ℝ) < _) ↦ hx.le)
      (isClosed_le continuous_const (continuous_subtype_val.inner continuous_const))
  have hfront_zero :
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere (frontier Ω) = 0 := by
    refine measure_mono_null (fun x ⟨hx_cl, hx_nint⟩ ↦ ?_)
      (toSphere_hyperplane_eq_zero (by decide) hP_ne (99 / 100))
    rw [hΩ_open.interior_eq] at hx_nint
    exact le_antisymm (not_lt.mp hx_nint) (hcl_sub hx_cl)
  let D : Set (EuclideanSpace ℝ (Fin 2)) := {P}
  have hcl_D : closure D = {P} := isClosed_singleton.closure_eq
  have hsep : ∀ x ∈ closure Ω, ∀ Q ∈ closure D, τ + κ⁻¹ ≤ ⟪x.1, ‖Q‖⁻¹ • Q⟫_ℝ := by
    intro x hx Q hQ
    rw [hcl_D, mem_singleton_iff] at hQ
    subst hQ
    have hge : (99 / 100 : ℝ) ≤ ⟪x.1, P⟫_ℝ := hcl_sub hx
    rw [hP_norm, inv_one, one_smul]
    dsimp [τ, κ]
    linarith
  have hsInf_eq : sInf (norm '' closure D) = 1 := by
    rw [hcl_D, Set.image_singleton, csInf_singleton, hP_norm]
  have huniq : IsRayTargetUnique Ω D r₀ := by
    rw [isRayTargetUnique_def, hcl_D]
    intro _ _ _ _ _ h₁ _ h₂
    exact (mem_singleton_iff.mp h₁.1).trans (mem_singleton_iff.mp h₂.1).symm
  have hadm : AdmissibleDomainsLtNegOne κ τ r₀ Ω D := by
    rw [admissibleDomainsLtNegOne_def]
    refine ⟨by decide, by dsimp [κ]; norm_num, hΩ_open, ⟨x₀, hx₀_mem⟩, hfront_zero,
      ?_, ?_, ?_, by dsimp [τ]; norm_num, by dsimp [τ, κ]; norm_num, hsep,
      by dsimp [r₀]; norm_num, ?_, huniq⟩
    · rw [hcl_D]; exact isCompact_singleton
    · rw [hcl_D]; exact singleton_nonempty P
    · rw [hcl_D]; simp [hP_ne.symm]
    · rw [hsInf_eq, mul_one]
      have hsqrt2_lt : Real.sqrt 2 < 3 / 2 := by
        rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 3 / 2 by norm_num)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have hden_pos : 0 < (1 + Real.sqrt 2) ^ 2 * (1 - κ) ^ 2 := by positivity
      rw [lt_div_iff₀ hden_pos]
      dsimp [τ, κ, r₀]
      nlinarith [Real.sqrt_nonneg 2]
  have hray_margin : ∀ x ∈ closure Ω, ∀ Q ∈ closure D, ∀ r ∈ Set.Icc (0 : ℝ) r₀,
      τ + κ⁻¹ ≤ ⟪x.1, ‖Q - r • x.1‖⁻¹ • (Q - r • x.1)⟫_ℝ := by
    intro x hx Q hQ r hr
    rw [hcl_D, mem_singleton_iff] at hQ
    subst hQ
    have hge : (99 / 100 : ℝ) ≤ ⟪x.1, P⟫_ℝ := hcl_sub hx
    have hx_norm : ‖x.1‖ = 1 := norm_eq_of_mem_sphere x
    have hr_nn : 0 ≤ r := hr.1
    have hr_le : r ≤ 1 / 30 := hr.2
    have hnorm_ge : 29 / 30 ≤ ‖P - r • x.1‖ := by
      have htri : ‖P‖ - ‖r • x.1‖ ≤ ‖P - r • x.1‖ := norm_sub_norm_le P (r • x.1)
      rw [hP_norm, norm_smul, hx_norm, mul_one, Real.norm_of_nonneg hr_nn] at htri
      linarith
    have hnorm_pos : 0 < ‖P - r • x.1‖ := by linarith
    have hnum_ge : 19 / 20 ≤ ⟪x.1, P - r • x.1⟫_ℝ := by
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hx_norm, one_pow,
        mul_one]
      linarith
    have hnorm_le : ‖P - r • x.1‖ ≤ 31 / 30 := by
      have htri : ‖P - r • x.1‖ ≤ ‖P‖ + ‖r • x.1‖ := norm_sub_le P (r • x.1)
      rw [hP_norm, norm_smul, hx_norm, mul_one, Real.norm_of_nonneg hr_nn] at htri
      linarith
    rw [real_inner_smul_right, inv_mul_eq_div, le_div_iff₀ hnorm_pos]
    dsimp [τ, κ]
    nlinarith
  let b : ℝ := -2 + 1 / 10000
  have hb₁ : κ * ‖P‖ < b := by rw [hP_norm]; dsimp [κ, b]; norm_num
  have hb₂ : b < ‖P‖ := by rw [hP_norm]; dsimp [b]; norm_num
  have hcap_cl : ∀ x ∈ closure Ω, ovalCapThreshold κ P b ≤ ⟪x.1, ‖P‖⁻¹ • P⟫_ℝ := by
    intro x hx
    have hge : (99 / 100 : ℝ) ≤ ⟪x.1, P⟫_ℝ := hcl_sub hx
    rw [hP_norm, inv_one, one_smul, ovalCapThreshold_def, hP_norm]
    have hsqrt_le :
        Real.sqrt ((κ ^ 2 - 1) * (κ ^ 2 * 1 ^ 2 - b ^ 2)) ≤ 1 / 2 := by
      rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 1 / 2 by norm_num)]
      exact Real.sqrt_le_sqrt (by dsimp [κ, b]; norm_num)
    have hk2_pos : 0 < κ ^ 2 * 1 := by dsimp [κ]; norm_num
    rw [div_le_iff₀ hk2_pos]
    dsimp [κ, b] at hsqrt_le ⊢
    linarith
  let ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ :=
    fun x ↦ ovalProfileLtNegOne κ x.1 P b
  have hρ_bounds : ∀ x ∈ closure Ω, 0 < ρ x ∧ ρ x ≤ r₀ := by
    intro x hx
    have hcap_x : ovalCapThreshold κ P b * ‖P‖ ≤ ⟪x.1, P⟫_ℝ := by
      have hmul := mul_le_mul_of_nonneg_right (hcap_cl x hx) (norm_nonneg P)
      rwa [real_inner_smul_right, inv_mul_eq_div, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hP_ne)]
        at hmul
    refine ⟨ovalProfileLtNegOne_pos (by dsimp [κ]; norm_num) hP_ne hb₁ hb₂ hcap_x, ?_⟩
    have hle := (ovalProfileLtNegOne_le_max (by dsimp [κ]; norm_num) x.1 hP_ne hb₁ hb₂).1
    have hnum_le : Real.sqrt (κ ^ 2 * ‖P‖ ^ 2 - b ^ 2) ≤ 1 / 20 := by
      rw [hP_norm, ← Real.sqrt_sq (show (0 : ℝ) ≤ 1 / 20 by norm_num)]
      exact Real.sqrt_le_sqrt (by dsimp [κ, b]; norm_num)
    have hden_ge : 3 / 2 ≤ Real.sqrt (κ ^ 2 - 1) := by
      rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 3 / 2 by norm_num)]
      exact Real.sqrt_le_sqrt (by dsimp [κ]; norm_num)
    have hdiv_le :
        Real.sqrt (κ ^ 2 * ‖P‖ ^ 2 - b ^ 2) / Real.sqrt (κ ^ 2 - 1) ≤ (1 / 20 : ℝ) / (3 / 2) :=
      div_le_div₀ (by norm_num) hnum_le (by norm_num) hden_ge
    have hr₀_eq : (1 / 20 : ℝ) / (3 / 2) = r₀ := by dsimp [r₀]; norm_num
    exact hle.trans (hdiv_le.trans_eq hr₀_eq)
  have hsupp_all : ∀ y ∈ closure Ω, IsSupportingOvalLtNegOne κ Ω ρ y P b := fun _ _ ↦
    isSupportingOvalLtNegOne_iff.mpr ⟨hb₁, hb₂, hcap_cl, fun _ _ ↦ le_rfl, rfl⟩
  have hρ : IsNearFieldRefractorLtNegOne κ r₀ Ω D ρ :=
    isNearFieldRefractorLtNegOne_iff.mpr
      ⟨hρ_bounds, fun y hy ↦ ⟨P, hcl_D ▸ mem_singleton P, b, hsupp_all y hy⟩⟩
  have hx₀_diff : DifferentiableAt ℝ (sphereRadialExt ρ) x₀.1 := by
    have hx₀_ne : x₀.1 ≠ 0 := ne_zero_of_mem_sphere one_ne_zero x₀
    let g : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun z ↦ ovalProfileLtNegOne κ (‖z‖⁻¹ • z) P b
    have hg_diff : DifferentiableAt ℝ g x₀.1 := by
      have hnorm_diff : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖) x₀.1 :=
        DifferentiableAt.norm (𝕜 := ℝ) (f := fun z : EuclideanSpace ℝ (Fin 2) ↦ z)
          differentiableAt_id hx₀_ne
      have hinv_diff : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖⁻¹) x₀.1 :=
        hnorm_diff.inv (norm_ne_zero_iff.mpr hx₀_ne)
      have hunit_diff :
          DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖⁻¹ • z) x₀.1 :=
        hinv_diff.smul differentiableAt_id
      have hcap_strict : ovalCapThreshold κ P b * ‖P‖ < ⟪‖x₀.1‖⁻¹ • x₀.1, P⟫_ℝ := by
        rw [norm_eq_of_mem_sphere x₀, inv_one, one_smul, hx₀_inner,
          ovalCapThreshold_def, hP_norm]
        have hsqrt_le :
            Real.sqrt ((κ ^ 2 - 1) * (κ ^ 2 * 1 ^ 2 - b ^ 2)) ≤ 1 / 2 := by
          rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 1 / 2 by norm_num)]
          exact Real.sqrt_le_sqrt (by dsimp [κ, b]; norm_num)
        have hk2_pos : 0 < κ ^ 2 * 1 := by dsimp [κ]; norm_num
        rw [mul_one, div_lt_iff₀ hk2_pos]
        dsimp [κ, b] at hsqrt_le ⊢
        linarith
      have hoval_diff : DifferentiableAt ℝ (fun w ↦ ovalProfileLtNegOne κ w P b)
          (‖x₀.1‖⁻¹ • x₀.1) :=
        differentiableAt_ovalProfileLtNegOne (by dsimp [κ]; norm_num) hP_ne hb₁ hb₂ hcap_strict
      exact DifferentiableAt.comp (x := x₀.1)
        (g := fun w ↦ ovalProfileLtNegOne κ w P b)
        (f := fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖⁻¹ • z)
        hoval_diff hunit_diff
    have heq : sphereRadialExt ρ =ᶠ[𝓝 x₀.1] g := by
      filter_upwards [isOpen_ne.mem_nhds hx₀_ne] with z hz
      exact sphereRadialExt_of_ne_zero hz
    exact hg_diff.congr_of_eventuallyEq heq
  have hx₀_reg : x₀ ∈ closure Ω \ refractorSingularSet Ω ρ := by
    refine ⟨subset_closure hx₀_mem, fun hsing ↦ ?_⟩
    rcases (mem_refractorSingularSet_iff.mp hsing).2 with hnint | hndiff
    · exact hnint (hΩ_open.interior_eq.symm ▸ hx₀_mem)
    · exact hndiff hx₀_diff
  have hm_eq : refractedRayDir κ ρ x₀ = P := by
    rw [refractedRayDir_eq_of_isSupportingOvalLtNegOne hadm hρ hx₀_reg
      (hcl_D ▸ mem_singleton P) (hsupp_all x₀ (subset_closure hx₀_mem))]
    have hρ_x₀ : ρ x₀ = (κ * ‖P‖ - b) / (κ - 1) := by
      have haxis := ovalProfileLtNegOne_axis (by dsimp [κ]; norm_num) hP_ne hb₁ hb₂
      have hunit_P : ‖P‖⁻¹ • P = P := by rw [hP_norm, inv_one, one_smul]
      rw [hunit_P] at haxis
      exact haxis.2.2
    have h1mρ : 0 < 1 - ρ x₀ := by
      rw [hρ_x₀, hP_norm]
      dsimp [κ, b]
      norm_num
    have hsub : P - ρ x₀ • x₀.1 = (1 - ρ x₀) • P := by
      change P - ρ x₀ • P = (1 - ρ x₀) • P
      rw [sub_smul, one_smul]
    rw [hsub, norm_smul, hP_norm, mul_one, Real.norm_of_nonneg h1mρ.le, smul_smul,
      inv_mul_cancel₀ h1mρ.ne', one_smul]
  refine ⟨Ω, D, ρ, x₀, hadm, hray_margin, hρ, hx₀_mem, hx₀_reg.2, ?_⟩
  rw [hm_eq, hx₀_inner]

/-- Refractor-level counterexample in $\mathbb{R}^2$ refuting the lower inequality
$C_\varepsilon < t_{\mathcal{R}}(x)$ in Proposition 4.1 (`manuscript.tex:705-708`): under the
full standing admissibility conditions (`AdmissibleDomainsLtNegOne`), the Remark 2.1 ray-margin
condition (`(2.6)`), and `IsNearFieldRefractorLtNegOne`, at a regular interior point
$x \in \Omega \setminus E$ with $\kappa = -2$, $z_1 = 1$, $z_2 = 10$, and
$A_\parallel = A_\perp = 1$, we have $t_{\mathcal{R}}(x) = 40 / 121 < 1 / 2$ and
$r_{\mathcal{R}}(x) = 81 / 121 > 1 / 2$ (so no constant $C$ can satisfy
$r_{\mathcal{R}}(x) \le C < t_{\mathcal{R}}(x)$). -/
theorem counterexample_prop4_1_refractor_lower :
    ∃ (κ τ r₀ z₁ z₂ A_par A_perp : ℝ)
      (Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
      (D : Set (EuclideanSpace ℝ (Fin 2)))
      (ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ)
      (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1),
      AdmissibleDomainsLtNegOne κ τ r₀ Ω D ∧
      (∀ y ∈ closure Ω, ∀ Q ∈ closure D, ∀ r ∈ Set.Icc 0 r₀,
        τ + κ⁻¹ ≤ ⟪y.1, ‖Q - r • y.1‖⁻¹ • (Q - r • y.1)⟫_ℝ) ∧
      IsNearFieldRefractorLtNegOne κ r₀ Ω D ρ ∧
      x ∈ Ω ∧
      x ∉ refractorSingularSet Ω ρ ∧
      0 < z₁ ∧
      0 < z₂ ∧
      0 < A_par ^ 2 + A_perp ^ 2 ∧
      refractorTransmission κ z₁ z₂ A_par A_perp ρ x < 1 / 2 ∧
      1 / 2 < refractorReflection κ z₁ z₂ A_par A_perp ρ x := by
  obtain ⟨Ω, D, ρ, x₀, hadm, hmargin, hρ, hx₀_mem, hx₀_nsing, hinner⟩ :=
    single_oval_refractor_witness_lt_neg_one
  refine ⟨-2, 1, 1 / 30, 1, 10, 1, 1, Ω, D, ρ, x₀, hadm, hmargin, hρ, hx₀_mem, hx₀_nsing,
    by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · rw [refractorTransmission_def, refractorReflection_def, hinner, fresnelReflectionCoeff_def]
    norm_num
  · rw [refractorReflection_def, hinner, fresnelReflectionCoeff_def]
    norm_num

/-- Refractor-level counterexample in $\mathbb{R}^2$ refuting the strict upper inequality
$t_{\mathcal{R}}(x) < 1$ in Proposition 4.1 (`manuscript.tex:705-708`): under
the full standing admissibility conditions (`AdmissibleDomainsLtNegOne`), the Remark 2.1
ray-margin condition (`(2.6)`), and `IsNearFieldRefractorLtNegOne`, at a regular interior
point $x \in \Omega \setminus E$ with $\kappa = -2$ and matched impedances
$z_1 = z_2 = 1$, $A_\parallel = A_\perp = 1$, we have $t_{\mathcal{R}}(x) = 1$ and
$r_{\mathcal{R}}(x) = 0$. -/
theorem counterexample_prop4_1_refractor_upper :
    ∃ (κ τ r₀ z₁ z₂ A_par A_perp : ℝ)
      (Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
      (D : Set (EuclideanSpace ℝ (Fin 2)))
      (ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ)
      (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1),
      AdmissibleDomainsLtNegOne κ τ r₀ Ω D ∧
      (∀ y ∈ closure Ω, ∀ Q ∈ closure D, ∀ r ∈ Set.Icc 0 r₀,
        τ + κ⁻¹ ≤ ⟪y.1, ‖Q - r • y.1‖⁻¹ • (Q - r • y.1)⟫_ℝ) ∧
      IsNearFieldRefractorLtNegOne κ r₀ Ω D ρ ∧
      x ∈ Ω ∧
      x ∉ refractorSingularSet Ω ρ ∧
      0 < z₁ ∧
      0 < z₂ ∧
      0 < A_par ^ 2 + A_perp ^ 2 ∧
      refractorTransmission κ z₁ z₂ A_par A_perp ρ x = 1 ∧
      refractorReflection κ z₁ z₂ A_par A_perp ρ x = 0 := by
  obtain ⟨Ω, D, ρ, x₀, hadm, hmargin, hρ, hx₀_mem, hx₀_nsing, hinner⟩ :=
    single_oval_refractor_witness_lt_neg_one
  refine ⟨-2, 1, 1 / 30, 1, 1, 1, 1, Ω, D, ρ, x₀, hadm, hmargin, hρ, hx₀_mem, hx₀_nsing,
    by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · rw [refractorTransmission_def, refractorReflection_def, hinner, fresnelReflectionCoeff_def]
    norm_num
  · rw [refractorReflection_def, hinner, fresnelReflectionCoeff_def]
    norm_num

end

end Papers.arxiv_2603_10483
