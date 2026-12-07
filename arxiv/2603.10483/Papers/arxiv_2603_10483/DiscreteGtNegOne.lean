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

public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2603_10483.RefractorMeasure

import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Discrete Refractors, Uniform Convergence, and Measure Continuity for $-1 < \kappa < 0$

This module formalizes Section 6.2 (`Remark 6.2`, `Lemma 6.4`, `Lemma 6.5`,
`Lemma 6.6`) of Feida Jiang and Haokun Sui, *Near Field Refraction Problem With Loss of Energy
in Negative Refractive Index Material*, `arXiv:2603.10483v1`, together with an erratum and
two-dimensional counterexample for the omitted $\kappa$ factor in `Lemma 6.6`, under standard
Lean axioms.

## Source correspondence

* `(6.9)`, `Remark 6.2`: `discreteRefractorProfileGtNegOne_isNearFieldRefractor`,
  `discreteRefractorGtNegOne_trace_single_point`.
* `Lemma 6.4`: `ovalMinThresholdGtNegOne`, `ovalGtNegOne_threshold_bounds`,
  `lem6_4_gt_neg_one`.
* `Lemma 6.5`: `lem6_5_uniform_convergence_gt_neg_one`.
* `Lemma 6.6`: `lem6_6_continuousOn_refractorMeasureVal_singleton_gt_neg_one`,
  `erratum_lem6_6_missing_kappa`, `counterexample_lem6_6` (restoring the omitted $\kappa < 0$
  factor before $\|P_j\|$ in the threshold $\delta$).
-/

public section

namespace Papers.arxiv_2603_10483

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace Topology

/-! ### Section 1: Threshold definitions and parameter interval bounds -/

/-- Lower threshold $\delta_j = \kappa \|P\| + \frac{1 + \kappa}{1 - \kappa}(b_1 - \kappa
\|P_1\|)$ from `Lemma 6.4(b)` for $-1 < \kappa < 0$. -/
def ovalMinThresholdGtNegOne (κ : ℝ) {n : ℕ}
    (P₁ P : EuclideanSpace ℝ (Fin n)) (b₁ : ℝ) : ℝ :=
  κ * ‖P‖ + (1 + κ) / (1 - κ) * (b₁ - κ * ‖P₁‖)

theorem ovalMinThresholdGtNegOne_def (κ : ℝ) {n : ℕ}
    (P₁ P : EuclideanSpace ℝ (Fin n)) (b₁ : ℝ) :
    ovalMinThresholdGtNegOne κ P₁ P b₁ =
      κ * ‖P‖ + (1 + κ) / (1 - κ) * (b₁ - κ * ‖P₁‖) := by
  rw [ovalMinThresholdGtNegOne]

/-- Midpoint box lower bound $(\kappa \|P\| + \delta_j) / 2$ strictly between $\kappa \|P\|$ and
$\delta_j$. -/
def ovalLowerBoxBoundGtNegOne (κ : ℝ) {n : ℕ}
    (P₁ P : EuclideanSpace ℝ (Fin n)) (b₁ : ℝ) : ℝ :=
  (κ * ‖P‖ + ovalMinThresholdGtNegOne κ P₁ P b₁) / 2

theorem ovalLowerBoxBoundGtNegOne_def (κ : ℝ) {n : ℕ}
    (P₁ P : EuclideanSpace ℝ (Fin n)) (b₁ : ℝ) :
    ovalLowerBoxBoundGtNegOne κ P₁ P b₁ =
      (κ * ‖P‖ + ovalMinThresholdGtNegOne κ P₁ P b₁) / 2 := by
  rw [ovalLowerBoxBoundGtNegOne]

/-- Parameter interval ordering under `AdmissibleDomainsGtNegOne κ τ r₀ Ω D` for
$P_1, P \in \overline{D}$ and $\kappa \|P_1\| < b_1 \le \kappa \|P_1\| + r_0 (1 + \kappa)$. -/
theorem ovalGtNegOne_threshold_bounds {n : ℕ} {κ τ r₀ b₁ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {P₁ P : EuclideanSpace ℝ (Fin n)}
    (hadm : AdmissibleDomainsGtNegOne κ τ r₀ Ω D)
    (hP₁ : P₁ ∈ closure D) (hP : P ∈ closure D)
    (hb₁_lb : κ * ‖P₁‖ < b₁) (hb₁_ub : b₁ ≤ κ * ‖P₁‖ + r₀ * (1 + κ)) :
    b₁ < ‖P₁‖ ∧
      κ * ‖P‖ < ovalLowerBoxBoundGtNegOne κ P₁ P b₁ ∧
      ovalLowerBoxBoundGtNegOne κ P₁ P b₁ < ovalMinThresholdGtNegOne κ P₁ P b₁ ∧
      ovalMinThresholdGtNegOne κ P₁ P b₁ < (τ - κ) * ‖P‖ ∧
      (τ - κ) * ‖P‖ < ‖P‖ := by
  obtain ⟨hdist_pos, -, hP_bounds⟩ := infDist_zero_closure_pos_of_admissibleGtNegOne hadm
  obtain ⟨hd_P₁, -, -, hr₀_lt_P₁⟩ := hP_bounds P₁ hP₁
  obtain ⟨hd_P, -, -, _⟩ := hP_bounds P hP
  rcases (admissibleDomainsGtNegOne_def κ τ r₀ Ω D).mp hadm with
    ⟨_, hκ₁, hκ₀, _, _, _, _, _, _, hτ₀, hτ₁, _, hr₀_pos, hr₀_lt, _⟩
  have hP₁_pos : 0 < ‖P₁‖ := lt_of_lt_of_le hdist_pos hd_P₁
  have hP_pos : 0 < ‖P‖ := lt_of_lt_of_le hdist_pos hd_P
  have h1pk : 0 < 1 + κ := by linarith
  have h1mk : 0 < 1 - κ := by linarith
  have hr₀_tau : (1 - κ) * r₀ < τ * ‖P‖ := by
    have h2 := mul_lt_mul_of_pos_left (hr₀_lt.trans_le
      (mul_le_mul_of_nonneg_left hd_P (div_nonneg hτ₀.le h1mk.le))) h1mk
    rwa [← mul_assoc, mul_div_cancel₀ _ h1mk.ne'] at h2
  have hfac_lt : (1 + κ) / (1 - κ) * (b₁ - κ * ‖P₁‖) < τ * ‖P‖ := by
    have h1 : (1 + κ) / (1 - κ) * (b₁ - κ * ‖P₁‖) ≤ (1 + κ) ^ 2 / (1 - κ) * r₀ := by
      calc (1 + κ) / (1 - κ) * (b₁ - κ * ‖P₁‖)
          ≤ (1 + κ) / (1 - κ) * (r₀ * (1 + κ)) :=
            mul_le_mul_of_nonneg_left (by linarith) (div_nonneg h1pk.le h1mk.le)
        _ = (1 + κ) ^ 2 / (1 - κ) * r₀ := by ring
    have h2 : (1 + κ) ^ 2 / (1 - κ) * r₀ < (1 - κ) * r₀ := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ h1mk]
      have hkr : 0 < (-κ) * r₀ := mul_pos (by linarith) hr₀_pos
      linarith [show (1 - κ) * r₀ * (1 - κ) - (1 + κ) ^ 2 * r₀ = 4 * ((-κ) * r₀) by ring]
    exact (h1.trans_lt h2).trans hr₀_tau
  rw [ovalLowerBoxBoundGtNegOne_def, ovalMinThresholdGtNegOne_def]
  have hthresh_gt : κ * ‖P‖ < κ * ‖P‖ + (1 + κ) / (1 - κ) * (b₁ - κ * ‖P₁‖) := by
    linarith [mul_pos (div_pos h1pk h1mk) (sub_pos.mpr hb₁_lb)]
  exact ⟨by nlinarith, by linarith, by linarith, by nlinarith, by nlinarith⟩

/-! ### Section 2: Discrete refractors and monotonicity in `b` -/

private lemma exists_supporting_index_discreteGtNegOne {n m : ℕ} [NeZero m] (κ : ℝ)
    (Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {P : Fin m → EuclideanSpace ℝ (Fin n)} {b : Fin m → ℝ}
    (hP_mem : ∀ j, P j ∈ closure D) (hb₁ : ∀ j, κ * ‖P j‖ < b j) (hb₂ : ∀ j, b j < ‖P j‖)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ∃ j : Fin m,
      P j ∈ refractorMapGtNegOne κ Ω D (discreteRefractorProfileGtNegOne κ P b) x := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun i ↦ ovalProfileGtNegOne κ (x : EuclideanSpace ℝ (Fin n)) (P i) (b i))
  refine ⟨j, mem_refractorMapGtNegOne_iff.mpr ⟨hP_mem j, b j, ?_⟩⟩
  rw [isSupportingOvalGtNegOne_iff]
  exact ⟨hb₁ j, hb₂ j, fun y _ ↦ by
    rw [discreteRefractorProfileGtNegOne_def]; exact Finset.inf'_le _ (Finset.mem_univ j),
    by rw [discreteRefractorProfileGtNegOne_def, hj]⟩

/-- Near-field refractor realization (`(6.9)`) for discrete profiles
$\rho_{\mathbf{b}} = \min_j h_\kappa(\cdot, P_j, b_j)$ with uniform positive lower bound $C_2$. -/
theorem discreteRefractorProfileGtNegOne_isNearFieldRefractor {n m : ℕ} [NeZero m]
    {κ τ r₀ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {P : Fin m → EuclideanSpace ℝ (Fin n)} {b : Fin m → ℝ}
    (hadm : AdmissibleDomainsGtNegOne κ τ r₀ Ω D)
    (hP : ∀ j, P j ∈ closure D) (hb₁ : ∀ j, κ * ‖P j‖ < b j) (hb₂ : ∀ j, b j < ‖P j‖)
    (hb0 : b 0 ≤ κ * ‖P 0‖ + r₀ * (1 + κ)) :
    let C₂ := Finset.univ.inf' Finset.univ_nonempty fun j ↦ (b j - κ * ‖P j‖) / (1 - κ)
    0 < C₂ ∧
      (∀ x ∈ closure Ω,
        C₂ ≤ discreteRefractorProfileGtNegOne κ P b x ∧
          discreteRefractorProfileGtNegOne κ P b x ≤ r₀) ∧
      IsNearFieldRefractorGtNegOne κ r₀ Ω D (discreteRefractorProfileGtNegOne κ P b) := by
  intro C₂
  rcases (admissibleDomainsGtNegOne_def κ τ r₀ Ω D).mp hadm with ⟨_, hκ₁, hκ₀, -⟩
  have h1mk : 0 < 1 - κ := by linarith
  have h1pk : 0 < 1 + κ := by linarith
  have hC₂_pos : 0 < C₂ := by
    dsimp [C₂]; rw [Finset.lt_inf'_iff]; intro j _; exact div_pos (by linarith [hb₁ j]) h1mk
  have hbounds : ∀ x ∈ closure Ω,
      C₂ ≤ discreteRefractorProfileGtNegOne κ P b x ∧
        discreteRefractorProfileGtNegOne κ P b x ≤ r₀ := fun x _ ↦ by
    rw [discreteRefractorProfileGtNegOne_def]
    refine ⟨Finset.le_inf' _ _ fun j _ ↦ ?_, (Finset.inf'_le _ (Finset.mem_univ 0)).trans ?_⟩
    · exact (Finset.inf'_le (fun i ↦ (b i - κ * ‖P i‖) / (1 - κ)) (Finset.mem_univ j)).trans
        (ovalProfileGtNegOne_ge_min hκ₁ hκ₀ (hb₁ j) (hb₂ j) x.2)
    · refine (ovalProfileGtNegOne_le_max hκ₁ hκ₀ (hb₁ 0) (hb₂ 0) x.2).trans ?_
      rw [div_le_iff₀ h1pk]; linarith
  refine ⟨hC₂_pos, hbounds, isNearFieldRefractorGtNegOne_iff.mpr ⟨fun x hx ↦ ?_, fun x₀ _ ↦ ?_⟩⟩
  · exact ⟨hC₂_pos.trans_le (hbounds x hx).1, (hbounds x hx).2⟩
  · obtain ⟨j₀, hj₀⟩ := exists_supporting_index_discreteGtNegOne κ Ω hP hb₁ hb₂ x₀
    exact ⟨P j₀, mem_refractorMapGtNegOne_iff.mp hj₀⟩

/-- Strict monotonicity of $b \mapsto h_\kappa(x, P, b)$ on $(\kappa \|P\|, \|P\|)$ for
$-1 < \kappa < 0$ and $x \in S^{n-1}$. -/
theorem strictMono_ovalProfileGtNegOne_b {n : ℕ} {κ : ℝ}
    (hκ₁ : -1 < κ) (hκ₀ : κ < 0)
    {x P : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    {b₁ b₂ : ℝ} (hb₁ : κ * ‖P‖ < b₁) (hb₁₂ : b₁ < b₂) (hb₂ : b₂ < ‖P‖) :
    ovalProfileGtNegOne κ x P b₁ < ovalProfileGtNegOne κ x P b₂ :=
  (strictMono_add_kappa_mul_norm_sub hκ₁ hκ₀ hx P).lt_iff_lt.mp <| by
    rw [ovalProfileGtNegOne_cartesian hκ₁ hκ₀ hb₁ (hb₁₂.trans hb₂) hx,
      ovalProfileGtNegOne_cartesian hκ₁ hκ₀ (hb₁.trans hb₁₂) hb₂ hx]
    exact hb₁₂

/-! ### Section 3: Trace and measure identities (`Remark 6.2`) -/

/-- Trace and measure identities (`Remark 6.2`) for discrete refractors with injective target
points $P_0, \ldots, P_{m-1} \in \overline{D}$: open-complement trace agreement modulo $E$,
singleton additivity, and vanishing off $\{P_0, \ldots, P_{m-1}\}$. -/
theorem discreteRefractorGtNegOne_trace_single_point {n m : ℕ} [NeZero m]
    {κ τ r₀ z₁ z₂ A_par A_perp : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {P : Fin m → EuclideanSpace ℝ (Fin n)} {b : Fin m → ℝ}
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hadm : AdmissibleDomainsGtNegOne κ τ r₀ Ω D)
    (hP_mem : ∀ j, P j ∈ closure D) (hP_inj : Function.Injective P)
    (hb₁ : ∀ j, κ * ‖P j‖ < b j) (hb₂ : ∀ j, b j < ‖P j‖)
    (hb0 : b 0 ≤ κ * ‖P 0‖ + r₀ * (1 + κ))
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (hA : 0 < A_par ^ 2 + A_perp ^ 2)
    (hf_int : IntegrableOn f (closure Ω)
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (hf_nn : ∀ x ∈ closure Ω, 0 ≤ f x) :
    let μ_sph := (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
    let ρ := discreteRefractorProfileGtNegOne κ P b
    let E := refractorSingularSet Ω ρ
    (∀ j : Fin m,
      let G := (P '' {k | k ≠ j})ᶜ
      IsOpen G ∧
        traceMapGtNegOne κ Ω D ρ {P j} \ E = traceMapGtNegOne κ Ω D ρ G \ E ∧
        refractorMeasureValGtNegOne κ z₁ z₂ A_par A_perp Ω D f ρ G =
          refractorMeasureValGtNegOne κ z₁ z₂ A_par A_perp Ω D f ρ {P j}) ∧
      ∑ j : Fin m, refractorMeasureValGtNegOne κ z₁ z₂ A_par A_perp Ω D f ρ {P j} =
        ∫ x in closure Ω, f x * refractorTransmission κ z₁ z₂ A_par A_perp ρ x ∂μ_sph ∧
      ∀ ω : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet ω → (∀ j, P j ∉ ω) →
        refractorMeasureValGtNegOne κ z₁ z₂ A_par A_perp Ω D f ρ ω = 0 := by
  intro μ_sph ρ E
  have hρ := (discreteRefractorProfileGtNegOne_isNearFieldRefractor hadm hP_mem hb₁ hb₂ hb0).2.2
  have hE_null : μ_sph E = 0 := measure_refractorSingularSet_eq_zero_of_gt_neg_one hadm hρ
  refine ⟨fun j ↦ ?_, ?_, ?_⟩
  · intro G
    have htrace_eq : traceMapGtNegOne κ Ω D ρ {P j} \ E = traceMapGtNegOne κ Ω D ρ G \ E := by
      ext x
      simp only [Set.mem_sdiff, mem_traceMapGtNegOne_iff, Set.mem_singleton_iff, exists_eq_left]
      refine ⟨fun ⟨⟨hx_cl, hPj⟩, hx_ns⟩ ↦ ⟨⟨hx_cl, P j, ?_, hPj⟩, hx_ns⟩, ?_⟩
      · rintro ⟨k, hkj, hk_eq⟩; exact hkj (hP_inj hk_eq)
      · rintro ⟨⟨hx_cl, Q, hQG, hQ⟩, hx_ns⟩
        obtain ⟨k, hk⟩ := exists_supporting_index_discreteGtNegOne κ Ω hP_mem hb₁ hb₂ x
        have hQ_eq := subsingleton_refractorMapGtNegOne_of_notMem_singularSet
          hadm hρ ⟨hx_cl, hx_ns⟩ hQ hk
        have hkj : k = j := by by_contra hne; exact hQG ⟨k, hne, hQ_eq.symm⟩
        exact ⟨⟨hx_cl, hkj ▸ hk⟩, hx_ns⟩
    have hae : traceMapGtNegOne κ Ω D ρ G =ᵐ[μ_sph] traceMapGtNegOne κ Ω D ρ {P j} := by
      rw [Filter.eventuallyEqSet_iff]
      filter_upwards [compl_mem_ae_iff.mpr hE_null] with x hxE
      have hiff := Set.ext_iff.mp htrace_eq x
      simp only [Set.mem_sdiff] at hiff
      exact ⟨fun hx ↦ (hiff.mpr ⟨hx, hxE⟩).1, fun hx ↦ (hiff.mp ⟨hx, hxE⟩).1⟩
    exact ⟨(Set.toFinite _).isClosed.isOpen_compl, htrace_eq,
      refractorMeasureValGtNegOne_congr_ae κ z₁ z₂ A_par A_perp Ω D f ρ hae⟩
  · have hsum := refractorMeasureValGtNegOne_biUnion_finset hadm hρ hz₁ hz₂ hA hf_int hf_nn
      Finset.univ (fun j ↦ ({P j} : Set (EuclideanSpace ℝ (Fin n))))
      (fun _ _ ↦ measurableSet_singleton _)
      (fun _ _ _ _ hij ↦ disjoint_singleton.mpr (hP_inj.ne hij))
    have htrace_range :
        traceMapGtNegOne κ Ω D ρ (⋃ j ∈ (Finset.univ : Finset (Fin m)), {P j}) = closure Ω := by
      ext x
      simp only [mem_traceMapGtNegOne_iff, Set.mem_iUnion, Finset.mem_univ,
        Set.mem_singleton_iff, exists_prop, true_and]
      refine ⟨And.left, fun hx ↦ ?_⟩
      obtain ⟨j, hj⟩ := exists_supporting_index_discreteGtNegOne κ Ω hP_mem hb₁ hb₂ x
      exact ⟨hx, P j, ⟨j, rfl⟩, hj⟩
    rw [← hsum, refractorMeasureValGtNegOne_def, htrace_range]
  · intro ω _ hω_disj
    have hsub : traceMapGtNegOne κ Ω D ρ ω ⊆ E := fun x hx ↦ by
      by_contra hxE
      rcases mem_traceMapGtNegOne_iff.mp hx with ⟨hx_cl, Q, hQω, hQ⟩
      obtain ⟨j, hj⟩ := exists_supporting_index_discreteGtNegOne κ Ω hP_mem hb₁ hb₂ x
      exact hω_disj j (subsingleton_refractorMapGtNegOne_of_notMem_singularSet
        hadm hρ ⟨hx_cl, hxE⟩ hQ hj ▸ hQω)
    rw [refractorMeasureValGtNegOne_def]
    exact setIntegral_measure_zero _ (measure_mono_null hsub hE_null)

/-! ### Section 4: Lemma 6.4 — Nonemptiness and lower bounds on $W$ -/

private lemma integrableOn_mul_refractorTransmission_gt_neg_one {n : ℕ}
    {κ τ r₀ z₁ z₂ A_par A_perp : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {f ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hadm : AdmissibleDomainsGtNegOne κ τ r₀ Ω D)
    (hρ : IsNearFieldRefractorGtNegOne κ r₀ Ω D ρ)
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (hA : 0 < A_par ^ 2 + A_perp ^ 2)
    (hf_int : IntegrableOn f (closure Ω)
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (hf_nn : ∀ x ∈ closure Ω, 0 ≤ f x) :
    let μ_sph := (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
    IntegrableOn (fun x ↦ f x * refractorTransmission κ z₁ z₂ A_par A_perp ρ x)
      (closure Ω) μ_sph ∧
      ∫ x in closure Ω, f x * refractorTransmission κ z₁ z₂ A_par A_perp ρ x ∂μ_sph ≤
        ∫ x in closure Ω, f x ∂μ_sph := by
  set μ_sph := (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  obtain ⟨_, _, _, _, _, htrans⟩ := exists_refractor_fresnel_bounds_gt_neg_one hadm hρ hz₁ hz₂ hA
  have hae : ∀ᵐ x ∂(μ_sph.restrict (closure Ω)),
      0 ≤ refractorTransmission κ z₁ z₂ A_par A_perp ρ x ∧
        refractorTransmission κ z₁ z₂ A_par A_perp ρ x ≤ 1 := by
    filter_upwards [ae_restrict_mem isClosed_closure.measurableSet,
      ae_mono Measure.restrict_le_self (compl_mem_ae_iff.mpr
        (measure_refractorSingularSet_eq_zero_of_gt_neg_one hadm hρ))] with x hx₁ hx₂
    obtain ⟨hlb, hub⟩ := htrans x ⟨hx₁, hx₂⟩
    exact ⟨by linarith, hub⟩
  have hft_int : IntegrableOn
      (fun x ↦ f x * refractorTransmission κ z₁ z₂ A_par A_perp ρ x) (closure Ω) μ_sph := by
    refine hf_int.mono' (hf_int.aestronglyMeasurable.mul
      (aestronglyMeasurable_refractorTransmission_of_gt_neg_one hadm hρ hz₁ hz₂).1) ?_
    filter_upwards [ae_restrict_mem isClosed_closure.measurableSet, hae] with x hx₁ ⟨h0, h1⟩
    simp_rw [Real.norm_eq_abs]
    rw [abs_mul, abs_of_nonneg (hf_nn x hx₁), abs_of_nonneg h0]
    exact mul_le_of_le_one_right (hf_nn x hx₁) h1
  refine ⟨hft_int, integral_mono_ae hft_int hf_int ?_⟩
  filter_upwards [ae_restrict_mem isClosed_closure.measurableSet, hae] with x hx₁ ⟨_, h1⟩
  exact mul_le_of_le_one_right (hf_nn x hx₁) h1

/-- Core `Lemma 6.4` assuming an integral transmission lower bound on
discrete near-field refractors directly. -/
theorem lem6_4_gt_neg_one_of_integral_ge {n m : ℕ} [NeZero m]
    {κ τ r₀ c₀ z₁ z₂ A_par A_perp b₁ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {P : Fin m → EuclideanSpace ℝ (Fin n)}
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} {g : Fin m → ℝ}
    (hadm : AdmissibleDomainsGtNegOne κ τ r₀ Ω D)
    (hc₀ : 0 < c₀) (hf_lb : ∀ x ∈ closure Ω, c₀ ≤ f x)
    (hf_int : IntegrableOn f (closure Ω)
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (hA : 0 < A_par ^ 2 + A_perp ^ 2)
    (_hm : 2 ≤ m) (hP_mem : ∀ j, P j ∈ closure D) (hP_inj : Function.Injective P)
    (hg_pos : ∀ j, 0 < g j)
    (h_int_ge : ∀ ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ,
      IsNearFieldRefractorGtNegOne κ r₀ Ω D ρ →
      ∑ j : Fin m, g j ≤
        ∫ x in closure Ω, f x * refractorTransmission κ z₁ z₂ A_par A_perp ρ x
          ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (hb₁_lb : κ * ‖P 0‖ < b₁) (hb₁_ub : b₁ ≤ κ * ‖P 0‖ + r₀ * (1 + κ)) :
    (let b₀ : Fin m → ℝ := fun j ↦ if j = 0 then b₁ else (τ - κ) * ‖P j‖;
      (∀ j, κ * ‖P j‖ < b₀ j ∧ b₀ j ≤ (τ - κ) * ‖P j‖) ∧
        ∀ j ≠ 0,
          refractorMeasureValGtNegOne κ z₁ z₂ A_par A_perp Ω D f
            (discreteRefractorProfileGtNegOne κ P b₀) {P j} = 0 ∧ 0 ≤ g j) ∧
      ∀ b : Fin m → ℝ, b 0 = b₁ → (∀ j, κ * ‖P j‖ < b j) → (∀ j, b j < ‖P j‖) →
        (∀ j ≠ 0,
          refractorMeasureValGtNegOne κ z₁ z₂ A_par A_perp Ω D f
            (discreteRefractorProfileGtNegOne κ P b) {P j} ≤ g j) →
        g 0 ≤ refractorMeasureValGtNegOne κ z₁ z₂ A_par A_perp Ω D f
          (discreteRefractorProfileGtNegOne κ P b) {P 0} ∧
          ∀ j, ovalMinThresholdGtNegOne κ (P 0) (P j) b₁ ≤ b j := by
  set μ_sph := (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  rcases (admissibleDomainsGtNegOne_def κ τ r₀ Ω D).mp hadm with
    ⟨_, hκ₁, hκ₀, _, _, _, _, _, _, hτ₀, _, _, _, hr₀_lt, _⟩
  obtain ⟨hdist_pos, _, hP_bounds⟩ := infDist_zero_closure_pos_of_admissibleGtNegOne hadm
  have h1pk : 0 < 1 + κ := by linarith
  have h1mk : 0 < 1 - κ := by linarith
  have hf_nn : ∀ x ∈ closure Ω, 0 ≤ f x := fun x hx ↦ hc₀.le.trans (hf_lb x hx)
  have hr₀_mul : ∀ j, (1 - κ) * r₀ < τ * ‖P j‖ := fun j ↦ by
    have h1 := mul_lt_mul_of_pos_left (hr₀_lt.trans_le
      (mul_le_mul_of_nonneg_left (hP_bounds (P j) (hP_mem j)).1
        (div_nonneg hτ₀.le h1mk.le))) h1mk
    rwa [← mul_assoc, mul_div_cancel₀ _ h1mk.ne'] at h1
  constructor
  · intro b₀
    have hb₀_0 : b₀ 0 = b₁ := by simp [b₀]
    have hb₀_prop :
        ∀ j, κ * ‖P j‖ < b₀ j ∧ b₀ j ≤ (τ - κ) * ‖P j‖ ∧ b₀ j < ‖P j‖ := fun j ↦ by
      obtain ⟨hb₁_lt_P₀, _, _, _, hτ_lt_Pj⟩ :=
        ovalGtNegOne_threshold_bounds hadm (hP_mem 0) (hP_mem j) hb₁_lb hb₁_ub
      have hPj_pos : 0 < ‖P j‖ := lt_of_lt_of_le hdist_pos (hP_bounds (P j) (hP_mem j)).1
      by_cases hj : j = 0
      · subst hj; rw [hb₀_0]; exact ⟨hb₁_lb, by nlinarith [hr₀_mul 0], hb₁_lt_P₀⟩
      · simp only [b₀, hj, ↓reduceIte]
        exact ⟨mul_lt_mul_of_pos_right (by linarith) hPj_pos, le_rfl, hτ_lt_Pj⟩
    refine ⟨fun j ↦ ⟨(hb₀_prop j).1, (hb₀_prop j).2.1⟩, fun j hj ↦ ?_⟩
    set ρ₀ := discreteRefractorProfileGtNegOne κ P b₀
    have hρ₀ := (discreteRefractorProfileGtNegOne_isNearFieldRefractor hadm hP_mem
      (fun i ↦ (hb₀_prop i).1) (fun i ↦ (hb₀_prop i).2.2) (hb₀_0 ▸ hb₁_ub)).2.2
    have hρ₀_eq : ∀ x, ρ₀ x = ovalProfileGtNegOne κ x.1 (P 0) (b₀ 0) := fun x ↦ by
      rw [show ρ₀ x = discreteRefractorProfileGtNegOne κ P b₀ x from rfl,
        discreteRefractorProfileGtNegOne_def]
      refine le_antisymm (Finset.inf'_le _ (Finset.mem_univ 0)) (Finset.le_inf' _ _ fun i _ ↦ ?_)
      by_cases hi : i = 0
      · subst hi; exact le_rfl
      · have h1 : ovalProfileGtNegOne κ x.1 (P 0) (b₀ 0) ≤ r₀ :=
          (ovalProfileGtNegOne_le_max hκ₁ hκ₀ (hb₀_prop 0).1 (hb₀_prop 0).2.2 x.2).trans
            ((div_le_iff₀ h1pk).mpr (by rw [hb₀_0]; linarith))
        have h2 : r₀ < (b₀ i - κ * ‖P i‖) / (1 - κ) := by
          rw [show b₀ i = (τ - κ) * ‖P i‖ by simp [b₀, hi], lt_div_iff₀ h1mk]
          have hnn : 0 ≤ (-κ) * ‖P i‖ := mul_nonneg (by linarith) (norm_nonneg _)
          linarith [hr₀_mul i]
        exact h1.trans (h2.le.trans
          (ovalProfileGtNegOne_ge_min hκ₁ hκ₀ (hb₀_prop i).1 (hb₀_prop i).2.2 x.2))
    have hP0_map : ∀ x, P 0 ∈ refractorMapGtNegOne κ Ω D ρ₀ x := fun x ↦
      mem_refractorMapGtNegOne_iff.mpr ⟨hP_mem 0, b₀ 0, isSupportingOvalGtNegOne_iff.mpr
        ⟨(hb₀_prop 0).1, (hb₀_prop 0).2.2, fun y _ ↦ (hρ₀_eq y).le, hρ₀_eq x⟩⟩
    have hsub : traceMapGtNegOne κ Ω D ρ₀ {P j} ⊆ refractorSingularSet Ω ρ₀ := fun x hx ↦ by
      by_contra hxE
      rcases mem_traceMapGtNegOne_iff.mp hx with ⟨hx_cl, Q, hQ, hQ_map⟩
      rw [Set.mem_singleton_iff] at hQ; subst hQ
      exact hj (hP_inj (subsingleton_refractorMapGtNegOne_of_notMem_singularSet
        hadm hρ₀ ⟨hx_cl, hxE⟩ hQ_map (hP0_map x)))
    rw [refractorMeasureValGtNegOne_def]
    exact ⟨setIntegral_measure_zero _
      (measure_mono_null hsub (measure_refractorSingularSet_eq_zero_of_gt_neg_one hadm hρ₀)),
      (hg_pos j).le⟩
  · intro b hb0 hb_lb hb_ub hble
    set ρ := discreteRefractorProfileGtNegOne κ P b
    have hρ := (discreteRefractorProfileGtNegOne_isNearFieldRefractor hadm hP_mem hb_lb hb_ub
      (hb0 ▸ hb₁_ub)).2.2
    obtain ⟨_, hsum_eq, _⟩ := discreteRefractorGtNegOne_trace_single_point hadm hP_mem hP_inj
      hb_lb hb_ub (hb0 ▸ hb₁_ub) hz₁ hz₂ hA hf_int hf_nn
    have hnull := measure_refractorSingularSet_eq_zero_of_gt_neg_one hadm hρ
    have hsum_le : ∑ j : Fin m, g j ≤
        ∑ j : Fin m, refractorMeasureValGtNegOne κ z₁ z₂ A_par A_perp Ω D f ρ {P j} :=
      (h_int_ge ρ hρ).trans hsum_eq.symm.le
    have hsplit_g := (Finset.add_sum_erase Finset.univ g (Finset.mem_univ 0)).symm
    have hsplit_G := (Finset.add_sum_erase Finset.univ
      (fun j ↦ refractorMeasureValGtNegOne κ z₁ z₂ A_par A_perp Ω D f ρ {P j})
      (Finset.mem_univ 0)).symm
    have herase_le := Finset.sum_le_sum fun j (hj : j ∈ Finset.univ.erase 0) ↦
      hble j (Finset.ne_of_mem_erase hj)
    have hg₀_le : g 0 ≤ refractorMeasureValGtNegOne κ z₁ z₂ A_par A_perp Ω D f ρ {P 0} := by
      linarith
    have hx₀_ex : ∃ x₀ ∈ traceMapGtNegOne κ Ω D ρ {P 0}, x₀ ∉ refractorSingularSet Ω ρ := by
      by_contra hnot; push Not at hnot
      have h0 : refractorMeasureValGtNegOne κ z₁ z₂ A_par A_perp Ω D f ρ {P 0} = 0 := by
        rw [refractorMeasureValGtNegOne_def]
        exact setIntegral_measure_zero _ (measure_mono_null hnot hnull)
      linarith [hg_pos 0]
    obtain ⟨x₀, hx₀_trace, hx₀_nsing⟩ := hx₀_ex
    rcases mem_traceMapGtNegOne_iff.mp hx₀_trace with ⟨hx₀_cl, Q, hQ, hQ_map⟩
    rw [Set.mem_singleton_iff] at hQ; subst hQ
    obtain ⟨k, -, hk_eq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun i ↦ ovalProfileGtNegOne κ x₀.1 (P i) (b i))
    have hρ_le : ∀ i y, ρ y ≤ ovalProfileGtNegOne κ y.1 (P i) (b i) := fun i y ↦ by
      rw [show ρ y = discreteRefractorProfileGtNegOne κ P b y from rfl,
        discreteRefractorProfileGtNegOne_def]
      exact Finset.inf'_le _ (Finset.mem_univ i)
    have hk_map : P k ∈ refractorMapGtNegOne κ Ω D ρ x₀ :=
      mem_refractorMapGtNegOne_iff.mpr ⟨hP_mem k, b k, isSupportingOvalGtNegOne_iff.mpr
        ⟨hb_lb k, hb_ub k, fun y _ ↦ hρ_le k y,
          by rw [show ρ x₀ = discreteRefractorProfileGtNegOne κ P b x₀ from rfl,
            discreteRefractorProfileGtNegOne_def, hk_eq]⟩⟩
    have hk0 : k = 0 := hP_inj <|
      subsingleton_refractorMapGtNegOne_of_notMem_singularSet hadm hρ ⟨hx₀_cl, hx₀_nsing⟩
        hk_map hQ_map
    have hρx₀_eq : ρ x₀ = ovalProfileGtNegOne κ x₀.1 (P 0) b₁ := by
      rw [show ρ x₀ = discreteRefractorProfileGtNegOne κ P b x₀ from rfl,
        discreteRefractorProfileGtNegOne_def, hk_eq, hk0, hb0]
    refine ⟨hg₀_le, fun j ↦ ?_⟩
    rw [ovalMinThresholdGtNegOne_def]
    have h1 : (b₁ - κ * ‖P 0‖) / (1 - κ) ≤ ρ x₀ :=
      hρx₀_eq ▸ ovalProfileGtNegOne_ge_min hκ₁ hκ₀ hb₁_lb (hb0 ▸ hb_ub 0) x₀.2
    have h3 : ovalProfileGtNegOne κ x₀.1 (P j) (b j) ≤ (b j - κ * ‖P j‖) / (1 + κ) :=
      ovalProfileGtNegOne_le_max hκ₁ hκ₀ (hb_lb j) (hb_ub j) x₀.2
    have h4 := (div_le_div_iff₀ h1mk h1pk).mp (h1.trans ((hρ_le j x₀).trans h3))
    have h5 : (1 + κ) / (1 - κ) * (b₁ - κ * ‖P 0‖) ≤ b j - κ * ‖P j‖ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ h1mk]; linarith
    linarith

/-- Lemma 6.4: nonemptiness of the admissible parameter set $W$ and uniform
lower bounds $\delta_j \le b_j$ for every $\mathbf{b} \in W$. -/
theorem lem6_4_gt_neg_one {n m : ℕ} [NeZero m]
    {κ τ r₀ c₀ z₁ z₂ A_par A_perp ε b₁ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {P : Fin m → EuclideanSpace ℝ (Fin n)}
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} {g : Fin m → ℝ}
    (hadm : AdmissibleDomainsGtNegOne κ τ r₀ Ω D)
    (hc₀ : 0 < c₀) (hf_lb : ∀ x ∈ closure Ω, c₀ ≤ f x)
    (hf_int : IntegrableOn f (closure Ω)
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (hA : 0 < A_par ^ 2 + A_perp ^ 2) (hε : 0 < ε)
    (hmargin : ∀ x ∈ closure Ω, ∀ Q ∈ closure D, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)),
        ‖Q - r • (x : EuclideanSpace ℝ (Fin n))‖⁻¹ •
          (Q - r • (x : EuclideanSpace ℝ (Fin n)))⟫_ℝ)
    (hm : 2 ≤ m) (hP_mem : ∀ j, P j ∈ closure D) (hP_inj : Function.Injective P)
    (hg_pos : ∀ j, 0 < g j)
    (hB5 : ∑ j : Fin m, g j ≤
      (1 - fresnelUpperBound κ z₁ z₂ A_par A_perp (κ + ε)) *
        ∫ x in closure Ω, f x
          ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (hb₁_lb : κ * ‖P 0‖ < b₁) (hb₁_ub : b₁ ≤ κ * ‖P 0‖ + r₀ * (1 + κ)) :
    (let b₀ : Fin m → ℝ := fun j ↦ if j = 0 then b₁ else (τ - κ) * ‖P j‖;
      (∀ j, κ * ‖P j‖ < b₀ j ∧ b₀ j ≤ (τ - κ) * ‖P j‖) ∧
        ∀ j ≠ 0,
          refractorMeasureValGtNegOne κ z₁ z₂ A_par A_perp Ω D f
            (discreteRefractorProfileGtNegOne κ P b₀) {P j} = 0 ∧ 0 ≤ g j) ∧
      ∀ b : Fin m → ℝ, b 0 = b₁ → (∀ j, κ * ‖P j‖ < b j) → (∀ j, b j < ‖P j‖) →
        (∀ j ≠ 0,
          refractorMeasureValGtNegOne κ z₁ z₂ A_par A_perp Ω D f
            (discreteRefractorProfileGtNegOne κ P b) {P j} ≤ g j) →
        g 0 ≤ refractorMeasureValGtNegOne κ z₁ z₂ A_par A_perp Ω D f
          (discreteRefractorProfileGtNegOne κ P b) {P 0} ∧
          ∀ j, ovalMinThresholdGtNegOne κ (P 0) (P j) b₁ ≤ b j := by
  refine lem6_4_gt_neg_one_of_integral_ge hadm hc₀ hf_lb hf_int hz₁ hz₂ hA hm hP_mem hP_inj
    hg_pos (fun ρ hρ ↦ ?_) hb₁_lb hb₁_ub
  set μ_sph := (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  have hf_nn : ∀ x ∈ closure Ω, 0 ≤ f x := fun x hx ↦ hc₀.le.trans (hf_lb x hx)
  obtain ⟨_, _, htrans⟩ := refractor_fresnel_bounds_gt_neg_one hadm hρ hz₁ hz₂ hA hε hmargin
  have hnull := measure_refractorSingularSet_eq_zero_of_gt_neg_one hadm hρ
  have hft_int := (integrableOn_mul_refractorTransmission_gt_neg_one hadm hρ hz₁ hz₂ hA
    hf_int hf_nn).1
  refine hB5.trans ?_
  rw [← integral_const_mul]
  refine integral_mono_ae (hf_int.const_mul _) hft_int ?_
  filter_upwards [ae_restrict_mem isClosed_closure.measurableSet,
    ae_mono Measure.restrict_le_self (compl_mem_ae_iff.mpr hnull)] with x hx₁ hx₂
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (htrans x ⟨hx₁, hx₂⟩).2.2.1 (hf_nn x hx₁)

/-! ### Section 5: Uniform convergence (`Lemma 6.5`) and continuity (`Lemma 6.6`) -/

private lemma inf'_abs_sub_lt {m : ℕ} [NeZero m] {u v : Fin m → ℝ} {ε : ℝ}
    (huv : ∀ j : Fin m, |u j - v j| < ε) :
    |Finset.univ.inf' Finset.univ_nonempty u - Finset.univ.inf' Finset.univ_nonempty v| < ε := by
  obtain ⟨j₁, -, hj₁⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty u
  obtain ⟨j₂, -, hj₂⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty v
  have h1 : Finset.univ.inf' Finset.univ_nonempty u - Finset.univ.inf' Finset.univ_nonempty v < ε :=
    by linarith [Finset.inf'_le u (Finset.mem_univ j₂), (abs_lt.mp (huv j₂)).2, hj₂]
  have h2 : Finset.univ.inf' Finset.univ_nonempty v - Finset.univ.inf' Finset.univ_nonempty u < ε :=
    by linarith [Finset.inf'_le v (Finset.mem_univ j₁), (abs_lt.mp (huv j₁)).1, hj₁]
  exact abs_lt.mpr ⟨by linarith, h1⟩

/-- Lemma 6.5: if $\mathbf{b}_k \to \mathbf{b}_0$ in a compact box inside
$\prod_j (\kappa \|P_j\|, \|P_j\|)$, then $\rho_{\mathbf{b}_k} \to \rho_{\mathbf{b}_0}$
uniformly on $\overline{\Omega}$. -/
theorem lem6_5_uniform_convergence_gt_neg_one {n m : ℕ} [NeZero m]
    {κ τ r₀ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {P : Fin m → EuclideanSpace ℝ (Fin n)}
    {δ_lo δ_hi : Fin m → ℝ} {b_seq : ℕ → Fin m → ℝ} {b_lim : Fin m → ℝ}
    (_hadm : AdmissibleDomainsGtNegOne κ τ r₀ Ω D)
    (_hP_mem : ∀ j, P j ∈ closure D)
    (_hlo : ∀ j, κ * ‖P j‖ < δ_lo j) (_hhi : ∀ j, δ_hi j < ‖P j‖)
    (hb_mem : ∀ k j, δ_lo j ≤ b_seq k j ∧ b_seq k j ≤ δ_hi j)
    (hb_lim : Tendsto b_seq atTop (𝓝 b_lim)) :
    TendstoUniformlyOn (fun k ↦ discreteRefractorProfileGtNegOne κ P (b_seq k))
      (discreteRefractorProfileGtNegOne κ P b_lim) atTop (closure Ω) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hcoord : ∀ j : Fin m, Tendsto (fun k ↦ b_seq k j) atTop (𝓝 (b_lim j)) :=
    tendsto_pi_nhds.mp hb_lim
  have hlim_mem : ∀ j : Fin m, b_lim j ∈ Icc (δ_lo j) (δ_hi j) := fun j ↦
    isClosed_Icc.mem_of_tendsto (hcoord j) (Eventually.of_forall fun k ↦ hb_mem k j)
  have hev_j : ∀ j : Fin m, ∀ᶠ k in atTop, ∀ x ∈ closure Ω,
      |ovalProfileGtNegOne κ (x : EuclideanSpace ℝ (Fin n)) (P j) (b_lim j) -
        ovalProfileGtNegOne κ (x : EuclideanSpace ℝ (Fin n)) (P j) (b_seq k j)| < ε := by
    intro j
    let A : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ → ℝ :=
      fun p ↦ p.2 - κ ^ 2 * ⟪(p.1 : EuclideanSpace ℝ (Fin n)), P j⟫_ℝ
    let C : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ → ℝ :=
      fun p ↦ (1 - κ ^ 2) * (p.2 ^ 2 - κ ^ 2 * ‖P j‖ ^ 2)
    let Φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ → ℝ :=
      fun p ↦ ovalProfileGtNegOne κ (p.1 : EuclideanSpace ℝ (Fin n)) (P j) p.2
    have hA : Continuous A := continuous_snd.sub
      (continuous_const.mul ((continuous_subtype_val.comp continuous_fst).inner continuous_const))
    have hC : Continuous C := continuous_const.mul ((continuous_snd.pow 2).sub continuous_const)
    have hΦ_cont : Continuous Φ := by
      have hfun : Φ = fun p ↦ (A p + Real.sqrt (A p ^ 2 - C p)) / (1 - κ ^ 2) := by
        ext p; simp only [Φ, A, C]; rw [ovalProfileGtNegOne_def]
      rw [hfun]
      exact (hA.add ((hA.pow 2).sub hC).sqrt).div_const (1 - κ ^ 2)
    obtain ⟨δ, hδ_pos, hδ⟩ := (Metric.uniformContinuousOn_iff.mp
      ((isClosed_closure.isCompact.prod isCompact_Icc).uniformContinuousOn_of_continuous
        hΦ_cont.continuousOn)) ε hε
    have hev_dist : ∀ᶠ k in atTop, dist (b_seq k j) (b_lim j) < δ :=
      (tendsto_iff_dist_tendsto_zero.mp (hcoord j)).eventually (gt_mem_nhds hδ_pos)
    refine hev_dist.mono fun k hk x hx ↦ ?_
    have hp_dist : dist (x, b_seq k j) (x, b_lim j) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]; exact hk
    rw [dist_comm] at hp_dist
    simpa only [Real.dist_eq, Φ] using
      hδ (x, b_lim j) ⟨hx, hlim_mem j⟩ (x, b_seq k j) ⟨hx, hb_mem k j⟩ hp_dist
  refine (Filter.eventually_all.mpr hev_j).mono fun k hk x hx ↦ ?_
  rw [Real.dist_eq, discreteRefractorProfileGtNegOne_def, discreteRefractorProfileGtNegOne_def]
  exact inf'_abs_sub_lt fun j ↦ hk j x hx

/-- Lemma 6.6 (repaired domain): continuity of
$\mathbf{b} \mapsto G_{\mathcal{R}(\mathbf{b})}(\{P_j\})$ on the compact box
$\{\mathbf{b} : b_0 = b_1 \wedge \forall i,\, \delta_{\mathrm{lo}, i} \le b_i \le
(\tau - \kappa)\|P_i\|\}$. -/
theorem lem6_6_continuousOn_refractorMeasureVal_singleton_gt_neg_one {n m : ℕ} [NeZero m]
    {κ τ r₀ z₁ z₂ A_par A_perp b₁ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {P : Fin m → EuclideanSpace ℝ (Fin n)} {δ_lo : Fin m → ℝ}
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hadm : AdmissibleDomainsGtNegOne κ τ r₀ Ω D)
    (hP_mem : ∀ i, P i ∈ closure D) (hP_inj : Function.Injective P)
    (hlo : ∀ i, κ * ‖P i‖ < δ_lo i)
    (hb₁_lb : κ * ‖P 0‖ < b₁) (hb₁_ub : b₁ ≤ κ * ‖P 0‖ + r₀ * (1 + κ))
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (hA : 0 < A_par ^ 2 + A_perp ^ 2)
    (hf_int : IntegrableOn f (closure Ω)
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (hf_nn : ∀ x ∈ closure Ω, 0 ≤ f x) (j : Fin m) :
    ContinuousOn
      (fun b : Fin m → ℝ ↦
        refractorMeasureValGtNegOne κ z₁ z₂ A_par A_perp Ω D f
          (discreteRefractorProfileGtNegOne κ P b) {P j})
      {b : Fin m → ℝ | b 0 = b₁ ∧ ∀ i, δ_lo i ≤ b i ∧ b i ≤ (τ - κ) * ‖P i‖} := by
  rcases (admissibleDomainsGtNegOne_def κ τ r₀ Ω D).mp hadm with ⟨_, hκ₁, hκ₀, -⟩
  have h1mk : 0 < 1 - κ := by linarith
  let δ_hi : Fin m → ℝ := fun i ↦ (τ - κ) * ‖P i‖
  have hhi : ∀ i, δ_hi i < ‖P i‖ := fun i ↦
    (ovalGtNegOne_threshold_bounds hadm (hP_mem 0) (hP_mem i) hb₁_lb hb₁_ub).2.2.2.2
  refine continuousOn_iff_continuous_domRestrict.mpr <| continuous_iff_seqContinuous.mpr ?_
  intro b_s b_l hlim_sub
  set b_seq : ℕ → Fin m → ℝ := fun k ↦ (b_s k).1
  set b_lim : Fin m → ℝ := b_l.1
  have hb_seq : ∀ k, b_seq k 0 = b₁ ∧ ∀ i, δ_lo i ≤ b_seq k i ∧ b_seq k i ≤ δ_hi i :=
    fun k ↦ (b_s k).2
  have hb_lim : b_lim 0 = b₁ ∧ ∀ i, δ_lo i ≤ b_lim i ∧ b_lim i ≤ δ_hi i := b_l.2
  have hlim : Tendsto b_seq atTop (𝓝 b_lim) := (continuous_subtype_val.tendsto b_l).comp hlim_sub
  set ρ := fun k ↦ discreteRefractorProfileGtNegOne κ P (b_seq k)
  set ρ₀ := discreteRefractorProfileGtNegOne κ P b_lim
  set C₂ := Finset.univ.inf' Finset.univ_nonempty fun i ↦ (δ_lo i - κ * ‖P i‖) / (1 - κ)
  have hC₂_pos : 0 < C₂ := by
    dsimp [C₂]; rw [Finset.lt_inf'_iff]; intro i _; exact div_pos (by linarith [hlo i]) h1mk
  have hb_bounds_k : ∀ k i, κ * ‖P i‖ < b_seq k i ∧ b_seq k i < ‖P i‖ := fun k i ↦
    ⟨(hlo i).trans_le ((hb_seq k).2 i).1, ((hb_seq k).2 i).2.trans_lt (hhi i)⟩
  have hb_bounds_0 : ∀ i, κ * ‖P i‖ < b_lim i ∧ b_lim i < ‖P i‖ := fun i ↦
    ⟨(hlo i).trans_le (hb_lim.2 i).1, (hb_lim.2 i).2.trans_lt (hhi i)⟩
  have hρ_k : ∀ k, IsNearFieldRefractorGtNegOne κ r₀ Ω D (ρ k) := fun k ↦
    (discreteRefractorProfileGtNegOne_isNearFieldRefractor hadm hP_mem
      (fun i ↦ (hb_bounds_k k i).1) (fun i ↦ (hb_bounds_k k i).2) ((hb_seq k).1 ▸ hb₁_ub)).2.2
  have hρ_lb : ∀ k, ∀ x ∈ closure Ω, C₂ ≤ ρ k x := fun k x hx ↦
    (Finset.le_inf' _ _ fun i _ ↦ (Finset.inf'_le (fun l ↦ (δ_lo l - κ * ‖P l‖) / (1 - κ))
      (Finset.mem_univ i)).trans (div_le_div_of_nonneg_right (by linarith [((hb_seq k).2 i).1])
        h1mk.le)).trans ((discreteRefractorProfileGtNegOne_isNearFieldRefractor hadm hP_mem
      (fun i ↦ (hb_bounds_k k i).1) (fun i ↦ (hb_bounds_k k i).2)
      ((hb_seq k).1 ▸ hb₁_ub)).2.1 x hx).1
  have hpt : ∀ x ∈ closure Ω, Tendsto (fun k ↦ ρ k x) atTop (𝓝 (ρ₀ x)) := fun _ hx ↦
    (lem6_5_uniform_convergence_gt_neg_one hadm hP_mem hlo hhi
      (fun k i ↦ (hb_seq k).2 i) hlim).tendsto_at hx
  have hls := limsup_refractorMeasureValGtNegOne_le hadm hρ_k hC₂_pos hρ_lb hpt hz₁ hz₂ hA
    hf_int hf_nn isCompact_singleton (singleton_subset_iff.mpr (hP_mem j))
  obtain ⟨hG_open, -, hG_eq_0⟩ := (discreteRefractorGtNegOne_trace_single_point hadm hP_mem hP_inj
    (fun i ↦ (hb_bounds_0 i).1) (fun i ↦ (hb_bounds_0 i).2) (hb_lim.1 ▸ hb₁_ub)
    hz₁ hz₂ hA hf_int hf_nn).1 j
  have hG_eq_k : ∀ k,
      refractorMeasureValGtNegOne κ z₁ z₂ A_par A_perp Ω D f (ρ k) (P '' {i | i ≠ j})ᶜ =
        refractorMeasureValGtNegOne κ z₁ z₂ A_par A_perp Ω D f (ρ k) {P j} := fun k ↦
    ((discreteRefractorGtNegOne_trace_single_point hadm hP_mem hP_inj
      (fun i ↦ (hb_bounds_k k i).1) (fun i ↦ (hb_bounds_k k i).2) ((hb_seq k).1 ▸ hb₁_ub)
      hz₁ hz₂ hA hf_int hf_nn).1 j).2.2
  have hli := refractorMeasureValGtNegOne_le_liminf hadm hρ_k hC₂_pos hρ_lb hpt hz₁ hz₂ hA
    hf_int hf_nn (isClosed_closure.sdiff hG_open)
  rw [hG_eq_0] at hli
  have hli' : refractorMeasureValGtNegOne κ z₁ z₂ A_par A_perp Ω D f ρ₀ {P j} ≤
      liminf (fun k ↦ refractorMeasureValGtNegOne κ z₁ z₂ A_par A_perp Ω D f (ρ k) {P j}) atTop :=
    by simpa only [hG_eq_k] using hli
  let μ_sph := (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  have hu_nn : ∀ k, 0 ≤ refractorMeasureValGtNegOne κ z₁ z₂ A_par A_perp Ω D f (ρ k) {P j} :=
    fun k ↦ refractorMeasureValGtNegOne_nonneg hadm (hρ_k k) hz₁ hz₂ hA hf_nn {P j}
  have hu_ub : ∀ k,
      refractorMeasureValGtNegOne κ z₁ z₂ A_par A_perp Ω D f (ρ k) {P j} ≤
        ∫ x in closure Ω, f x ∂μ_sph := fun k ↦ by
    refine (refractorMeasureValGtNegOne_mono hadm (hρ_k k) hz₁ hz₂ hA hf_int hf_nn
      (measurableSet_singleton _) isClosed_closure.measurableSet
      (singleton_subset_iff.mpr (hP_mem j))).trans ?_
    rw [refractorMeasureValGtNegOne_def, traceMapGtNegOne_closure_eq (hρ_k k)]
    exact (integrableOn_mul_refractorTransmission_gt_neg_one hadm (hρ_k k) hz₁ hz₂ hA
      hf_int hf_nn).2
  exact tendsto_of_le_liminf_of_limsup_le hli' hls
    (isBoundedUnder_of ⟨∫ x in closure Ω, f x ∂μ_sph, hu_ub⟩) (isBoundedUnder_of ⟨0, hu_nn⟩)

/-! ### Section 6: Erratum and concrete $\mathbb{R}^2$ counterexample (`Lemma 6.6`) -/

/-- Erratum to `Lemma 6.6`: omitting $\kappa < 0$ before $\|P_j\|$ yields $\delta > \|P_j\|$,
so no $b \ge \delta$ satisfies the refracting oval parameter bound $b < \|P_j\|$. -/
theorem erratum_lem6_6_missing_kappa {n : ℕ} {κ b₁ : ℝ}
    (hκ₁ : -1 < κ) (hκ₀ : κ < 0) (P₁ P_j : EuclideanSpace ℝ (Fin n)) (hb₁ : κ * ‖P₁‖ < b₁) :
    ‖P_j‖ < ‖P_j‖ + (1 + κ) / (1 - κ) * (b₁ - κ * ‖P₁‖) ∧
      ∀ δ : ℝ, ‖P_j‖ + (1 + κ) / (1 - κ) * (b₁ - κ * ‖P₁‖) ≤ δ →
        ¬ ∃ b : ℝ, δ ≤ b ∧ b < ‖P_j‖ := by
  have hpos : 0 < (1 + κ) / (1 - κ) * (b₁ - κ * ‖P₁‖) :=
    mul_pos (div_pos (by linarith) (by linarith)) (by linarith)
  exact ⟨by linarith, fun δ hδ ⟨b, hdb, hbP⟩ ↦ by linarith⟩

/-- Concrete two-point $\mathbb{R}^2$ counterexample instantiating `AdmissibleDomainsGtNegOne` and
`(B1)`–`(B5)` where $W$ is nonempty yet every $\mathbf{b} \in W$ satisfies
$b_1 < \|P_1\| + \frac{1 + \kappa}{1 - \kappa}(b_0 - \kappa \|P_0\|)$. -/
theorem counterexample_lem6_6 :
    ∃ (κ τ r₀ b₁ c₀ z₁ z₂ A_par A_perp ε : ℝ)
      (Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
      (D : Set (EuclideanSpace ℝ (Fin 2))) (P : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ) (g : Fin 2 → ℝ),
      AdmissibleDomainsGtNegOne κ τ r₀ Ω D ∧ Function.Injective P ∧ (∀ j, P j ∈ closure D) ∧
      0 < c₀ ∧ (∀ x ∈ closure Ω, c₀ ≤ f x) ∧
      IntegrableOn f (closure Ω)
        (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere ∧
      0 < z₁ ∧ 0 < z₂ ∧ 0 < A_par ^ 2 + A_perp ^ 2 ∧ 0 < ε ∧
      (∀ x ∈ closure Ω, ∀ Q ∈ closure D, ∀ r : ℝ, 0 < r → r ≤ r₀ →
        κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin 2)),
          ‖Q - r • (x : EuclideanSpace ℝ (Fin 2))‖⁻¹ •
            (Q - r • (x : EuclideanSpace ℝ (Fin 2)))⟫_ℝ) ∧
      (∀ j, 0 < g j) ∧
      ∑ j : Fin 2, g j ≤
        (1 - fresnelUpperBound κ z₁ z₂ A_par A_perp (κ + ε)) *
          ∫ x in closure Ω, f x
            ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere ∧
      κ * ‖P 0‖ < b₁ ∧ b₁ ≤ κ * ‖P 0‖ + r₀ * (1 + κ) ∧
      let W := {b : Fin 2 → ℝ |
        b 0 = b₁ ∧ (∀ j, κ * ‖P j‖ < b j ∧ b j ≤ (τ - κ) * ‖P j‖) ∧
        ∀ j ≠ 0, refractorMeasureValGtNegOne κ z₁ z₂ A_par A_perp Ω D f
          (discreteRefractorProfileGtNegOne κ P b) {P j} ≤ g j}
      W.Nonempty ∧ ∀ b ∈ W, b 1 < ‖P 1‖ + (1 + κ) / (1 - κ) * (b₁ - κ * ‖P 0‖) := by
  let κ : ℝ := -1 / 2; let τ : ℝ := 1 / 10; let r₀ : ℝ := 1 / 30; let b₁ : ℝ := -29 / 60
  let P₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let P₁ : EuclideanSpace ℝ (Fin 2) :=
    (4 / 5 : ℝ) • EuclideanSpace.single 0 1 + (3 / 5 : ℝ) • EuclideanSpace.single 1 1
  let P : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![P₀, P₁]
  have hP₀_norm : ‖P₀‖ = 1 := by simp [P₀]
  have hP₁_norm : ‖P₁‖ = 1 := by
    have hsq : ‖P₁‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, P₁]; norm_num
    nlinarith [norm_nonneg P₁]
  have hP₀_ne : P₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hP₀_norm; norm_num at hP₀_norm
  have hP_inj : Function.Injective P := by
    rintro ⟨_ | _ | i, hi⟩ ⟨_ | _ | j, hj⟩ hij
    · rfl
    · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
      change P₀ 0 = P₁ 0 at h0
      simp [P₀, P₁] at h0
      norm_num at h0
    · omega
    · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
      change P₁ 0 = P₀ 0 at h0
      simp [P₀, P₁] at h0
      norm_num at h0
    · rfl
    · omega
    · omega
    · omega
    · omega
  let Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := {x | (99 / 100 : ℝ) < ⟪x.1, P₀⟫_ℝ}
  let x_ref : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    ⟨P₀, by rw [mem_sphere_zero_iff_norm, hP₀_norm]⟩
  have hx_ref_mem : x_ref ∈ Ω := by
    simp only [Ω, mem_ofPred_eq, x_ref]
    rw [real_inner_self_eq_norm_sq, hP₀_norm, one_pow]; norm_num
  have hΩ_open : IsOpen Ω :=
    isOpen_lt continuous_const (continuous_subtype_val.inner continuous_const)
  have hcl_sub : closure Ω ⊆ {x | (99 / 100 : ℝ) ≤ ⟪x.1, P₀⟫_ℝ} := closure_minimal
    (fun _ (hx : (99 / 100 : ℝ) < _) ↦ hx.le)
    (isClosed_le continuous_const (continuous_subtype_val.inner continuous_const))
  have hfront_zero :
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere (frontier Ω) = 0 := by
    refine measure_mono_null (fun x ⟨hx_cl, hx_nint⟩ ↦ ?_)
      (toSphere_hyperplane_eq_zero (by decide) hP₀_ne (99 / 100))
    rw [hΩ_open.interior_eq] at hx_nint
    exact le_antisymm (not_lt.mp hx_nint) (hcl_sub hx_cl)
  let D : Set (EuclideanSpace ℝ (Fin 2)) := {P₀, P₁}
  have hD_fin : D.Finite := by simp [D]
  have hD_closed : IsClosed D := hD_fin.isClosed
  have hP_mem : ∀ j, P j ∈ closure D := fun j ↦ by
    rw [hD_closed.closure_eq]; fin_cases j <;> simp [D, P]
  have hang : ∀ x ∈ closure Ω, ∀ Q ∈ closure D, (τ - κ) * ‖Q‖ ≤ ⟪x.1, Q⟫_ℝ := fun x hx Q hQ ↦ by
    have hx₀_ge : (99 / 100 : ℝ) ≤ x.1 0 := by simpa [PiLp.inner_apply, P₀] using hcl_sub hx
    have hnorm_sq : x.1 0 ^ 2 + x.1 1 ^ 2 = 1 := by
      have hsq : ‖x.1‖ ^ 2 = 1 := by rw [norm_eq_of_mem_sphere x, one_pow]
      rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
        Real.norm_eq_abs, sq_abs] at hsq
    have hx₁_ge : -(3 / 20 : ℝ) ≤ x.1 1 :=
      (abs_le_of_sq_le_sq' (by nlinarith) (by norm_num)).1
    rw [hD_closed.closure_eq] at hQ; rcases hQ with rfl | rfl
    · rw [hP₀_norm, show ⟪x.1, P₀⟫_ℝ = x.1 0 by simp [PiLp.inner_apply, P₀]]
      dsimp [τ, κ]; linarith
    · rw [hP₁_norm, show ⟪x.1, P₁⟫_ℝ = 4 / 5 * x.1 0 + 3 / 5 * x.1 1 by
        simp [PiLp.inner_apply, P₁]]
      dsimp [τ, κ]; linarith
  have hinfDist : Metric.infDist 0 (closure D) = 1 := by
    rw [hD_closed.closure_eq]
    refine le_antisymm ?_ ((Metric.le_infDist ⟨P₀, Set.mem_insert P₀ {P₁}⟩).mpr fun w hw ↦ ?_)
    · simpa only [dist_zero_left, hP₀_norm] using
        Metric.infDist_le_dist_of_mem (x := (0 : EuclideanSpace ℝ (Fin 2)))
          (Set.mem_insert P₀ {P₁})
    · rcases hw with rfl | rfl <;> rw [dist_zero_left] <;> [rw [hP₀_norm]; rw [hP₁_norm]]
  have huniq : IsRayTargetUnique Ω D r₀ := by
    rw [isRayTargetUnique_def, hD_closed.closure_eq]
    intro z hz m _ w₁ hw₁ w₂ hw₂
    rcases mem_truncatedCone_iff.mp hz with ⟨x, _, t, ht_pos, ht_le, rfl⟩
    rcases hw₁ with ⟨hw₁D, t₁, -, rfl⟩; rcases hw₂ with ⟨hw₂D, t₂, -, rfl⟩
    let v : EuclideanSpace ℝ (Fin 2) :=
      (3 : ℝ) • EuclideanSpace.single 0 1 + (1 : ℝ) • EuclideanSpace.single 1 1
    have hvP₀ : ⟪v, P₀⟫_ℝ = 3 := by simp [PiLp.inner_apply, v, P₀]
    have hvP₁ : ⟪v, P₁⟫_ℝ = 3 := by simp [PiLp.inner_apply, v, P₁, Fin.sum_univ_two]; norm_num
    have hvw₁ : ⟪v, t • x.1 + t₁ • m⟫_ℝ = 3 := by
      rcases hw₁D with h | h <;> rw [h] <;> [exact hvP₀; exact hvP₁]
    have hvw₂ : ⟪v, t • x.1 + t₂ • m⟫_ℝ = 3 := by
      rcases hw₂D with h | h <;> rw [h] <;> [exact hvP₀; exact hvP₁]
    by_cases ht12 : t₁ = t₂
    · rw [ht12]
    · have hsub : (t₁ - t₂) * ⟪v, m⟫_ℝ = 0 := by
        have h1 : ⟪v, t • x.1 + t₁ • m⟫_ℝ - ⟪v, t • x.1 + t₂ • m⟫_ℝ = 0 := by linarith
        simp only [inner_add_right, real_inner_smul_right] at h1; linarith
      have hvm := (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr ht12)
      simp only [inner_add_right, real_inner_smul_right, hvm, mul_zero, add_zero] at hvw₁
      have hv_norm : ‖v‖ ^ 2 = 10 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, v]; norm_num
      have hcs : |⟪v, x.1⟫_ℝ| ≤ ‖v‖ := by
        simpa [norm_eq_of_mem_sphere x] using abs_real_inner_le_norm v x.1
      have h1 : |t * ⟪v, x.1⟫_ℝ| ≤ r₀ * ‖v‖ := by
        rw [abs_mul, abs_of_pos ht_pos]
        exact mul_le_mul ht_le hcs (abs_nonneg _) (by dsimp [r₀]; norm_num)
      have hsq_bad : (t * ⟪v, x.1⟫_ℝ) ^ 2 ≤ (r₀ * ‖v‖) ^ 2 :=
        sq_le_sq' (by linarith [abs_le.mp h1]) (by linarith [abs_le.mp h1])
      have hnum : (3 : ℝ) ^ 2 ≤ r₀ ^ 2 * 10 := by nlinarith [hvw₁, hv_norm, hsq_bad]
      dsimp [r₀] at hnum; norm_num at hnum
  have hadm : AdmissibleDomainsGtNegOne κ τ r₀ Ω D := by
    rw [admissibleDomainsGtNegOne_def]
    refine ⟨by decide, by dsimp [κ]; norm_num, by dsimp [κ]; norm_num, hΩ_open,
      ⟨x_ref, hx_ref_mem⟩, hfront_zero, ?_, ?_, ?_, by dsimp [τ]; norm_num,
      by dsimp [τ, κ]; norm_num, hang, by dsimp [r₀]; norm_num,
      by rw [hinfDist]; dsimp [τ, κ, r₀]; norm_num, huniq⟩
    · rw [hD_closed.closure_eq]; exact hD_fin.isCompact
    · rw [hD_closed.closure_eq]; exact ⟨P₀, by simp [D]⟩
    · rw [hD_closed.closure_eq]; rintro (h0 | h0)
      · exact hP₀_ne h0.symm
      · have h1 := congrArg norm h0; rw [norm_zero, hP₁_norm] at h1; norm_num at h1
  let μ_sph := (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere
  let f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ := fun _ ↦ 1
  have hf_int : IntegrableOn f (closure Ω) μ_sph := by
    change Integrable (fun _ ↦ (1 : ℝ)) (μ_sph.restrict (closure Ω)); exact integrable_const 1
  have hμ_pos : 0 < μ_sph.real (closure Ω) := ENNReal.toReal_pos
    ((toSphere_pos_of_isOpen_nonempty (by decide) hΩ_open ⟨x_ref, hx_ref_mem⟩).trans_le
      (measure_mono subset_closure)).ne' (measure_ne_top μ_sph (closure Ω))
  let g : Fin 2 → ℝ := fun _ ↦ (1 / 4 : ℝ) * μ_sph.real (closure Ω)
  have hB5 : ∑ j : Fin 2, g j ≤
      (1 - fresnelUpperBound κ 1 1 1 0 (κ + (1 / 2 : ℝ))) * ∫ x in closure Ω, f x ∂μ_sph := by
    have hf_val : ∫ x in closure Ω, f x ∂μ_sph = μ_sph.real (closure Ω) := by
      simp [f, smul_eq_mul]
    have hC : fresnelUpperBound κ 1 1 1 0 (κ + (1 / 2 : ℝ)) = 1 / 9 := by
      simp only [fresnelUpperBound_def, fresnelP_def, fresnelQ_def]; dsimp [κ]; norm_num
    rw [hC, hf_val, Fin.sum_univ_two]; dsimp [g]; linarith
  have hmargin : ∀ x ∈ closure Ω, ∀ Q ∈ closure D, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      κ + (1 / 2 : ℝ) ≤ ⟪x.1, ‖Q - r • x.1‖⁻¹ • (Q - r • x.1)⟫_ℝ := fun x hx Q hQ r _ hr ↦ by
    have hQ_norm : ‖Q‖ = 1 := by
      rw [hD_closed.closure_eq] at hQ; rcases hQ with rfl | rfl <;> assumption
    have hinner_nn : 0 ≤ ⟪x.1, Q - r • x.1⟫_ℝ := by
      rw [inner_sub_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x, one_pow, mul_one]
      have h1 := hang x hx Q hQ; rw [hQ_norm, mul_one] at h1; dsimp [τ, κ, r₀] at h1 hr ⊢; linarith
    rw [show κ + (1 / 2 : ℝ) = 0 by dsimp [κ]; norm_num, real_inner_smul_right]
    exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) hinner_nn
  refine ⟨κ, τ, r₀, b₁, 1, 1, 1, 1, 0, 1 / 2, Ω, D, P, f, g, hadm, hP_inj, hP_mem,
    by norm_num, fun _ _ ↦ le_rfl, hf_int, by norm_num, by norm_num, by norm_num, by norm_num,
    hmargin, fun _ ↦ mul_pos (by norm_num) hμ_pos, hB5,
    by simp [P, P₀, κ]; norm_num, by simp [P, P₀, κ, r₀]; norm_num, ?_⟩
  intro W
  obtain ⟨⟨hb₀_range, hb₀_zero⟩, _⟩ := lem6_4_gt_neg_one (b₁ := b₁) hadm
    (by norm_num : (0 : ℝ) < 1) (fun _ _ ↦ le_rfl) hf_int (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hmargin (by decide) hP_mem hP_inj
    (fun _ ↦ mul_pos (by norm_num) hμ_pos) hB5
    (by simp [P, P₀, κ]; norm_num) (by simp [P, P₀, κ, r₀]; norm_num)
  let b₀ : Fin 2 → ℝ := fun j ↦ if j = 0 then b₁ else (τ - κ) * ‖P j‖
  refine ⟨⟨b₀, by simp [b₀], hb₀_range, fun j hj ↦ (hb₀_zero j hj).1.trans_le (hb₀_zero j hj).2⟩,
    fun b hb ↦ ?_⟩
  have h1 : b 1 ≤ (τ - κ) * ‖P 1‖ := (hb.2.1 1).2
  simp [P, hP₀_norm, hP₁_norm] at h1 ⊢
  dsimp [τ, κ, b₁] at h1 ⊢; linarith

end

end Papers.arxiv_2603_10483
