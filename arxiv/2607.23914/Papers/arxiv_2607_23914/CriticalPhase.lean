module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Apratim Dey, "The Phase Transition in
   Online PCA Depends on $n/d\log(d)$, not $n/d$", arXiv:2607.23914 (v2),
   https://arxiv.org/abs/2607.23914. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_23914.Defs
public import Papers.arxiv_2607_23914.FiltrationAndProb
public import Papers.arxiv_2607_23914.ParametersAndODE
public import Papers.arxiv_2607_23914.ComponentIndependence
public import Papers.arxiv_2607_23914.SphereInitLimit
public import Papers.arxiv_2607_23914.MainRecursion
public import Papers.arxiv_2607_23914.SphericalRecursion
public import Papers.arxiv_2607_23914.MomentBounds
public import Papers.arxiv_2607_23914.SubcriticalAndMartingale
public import Papers.arxiv_2607_23914.GaussianLeadingSum
public import Papers.arxiv_2607_23914.ODETracking
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Exact Subcritical Boundary Fluctuations, Critical Phase, and QQ-Plot Transformation

Asymptotic Gaussian fluctuations at the subcritical boundary
(`lemma:exact_behavior_rho_subcritical`), the non-degenerate limiting overlap distribution at
criticality (`thm:critical`), and the Section 4 normalizing transformation $T(\hat\rho, \rho_*)$
(`sections/empirics.tex`, `sections/BAGJ.tex`) for both ordinary and spherical Oja's algorithm in
Apratim Dey, *The Phase Transition in Online PCA Depends on $n/d\log(d)$, not $n/d$*
(`arXiv:2607.23914v2`).

## Main declarations

* `tendstoInDistribution_of_tendstoInProb_sub`, `tendstoInDistribution_continuousOn_open_comp`,
  `tendstoInProb_of_tendstoInDistribution_const`: Slutsky perturbation, open-domain continuous
  mapping theorem, and distributional-to-probability convergence to constants across varying
  probability spaces.
* `lemma_exact_behavior_rho_subcritical`, `spherical_exact_behavior_rho_subcritical`:
  $e^{\alpha t_d} \rho_{n_-} \stackrel{d}{\to} \mathcal{N}(0, 1 + \gamma_* \delta^2(\theta^2 + 1))$.
* `criticalIndex`, `criticalIndex_def`, `tendsto_criticalIndex_abs_sub_le`: critical-window index
  $n = \lfloor \gamma_* d \log d + \eta d \rfloor$.
* `thm_critical_signed`, `thm_critical`, `thm_critical_gammaStar`, `spherical_critical_signed`,
  `spherical_critical`, `spherical_critical_gammaStar`: signed and unsigned critical-window overlap
  convergence for ordinary and spherical Oja's algorithm.
* `tendstoInDistribution_criticalTransform`, `tendstoInDistribution_abs_criticalTransform`,
  `spherical_tendstoInDistribution_criticalTransform`,
  `spherical_tendstoInDistribution_abs_criticalTransform`: Gaussian limit $T(\rho_{n_*}, \rho_*)
  \stackrel{d}{\to} G$ and $|T(\rho_{n_*}, \rho_*)| \stackrel{d}{\to} |G|$ at $\eta = 0$.

## Source correspondence

* `sections/main_results.tex` (`thm:critical`), `sections/empirics.tex` (transformation $T$),
  `sections/BAGJ.tex` (critical part of `thm:BAGJ`, spherical QQ-plot transformation),
  `sections/proofs.tex` (`lemma:exact_behavior_rho_subcritical`, proof of `thm:critical`).

## Formalization Notes

None in the results of this module.
-/

public section

open Filter MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped RealInnerProductSpace Topology NNReal ENNReal

namespace Papers.arxiv_2607_23914

universe u

/-! ### 1. Weak Convergence and Open-Domain Continuous Mapping Helpers -/

/-- Slutsky perturbation across varying probability spaces: if `X i → Z` in distribution and
`Y i - X i → 0` in probability (`TendstoInProb`), then `Y i → Z` in distribution. -/
theorem tendstoInDistribution_of_tendstoInProb_sub {ι Ω' : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {l : Filter ι}
    [l.IsCountablyGenerated] {X Y : ∀ i, Ω i → ℝ} {Z : Ω' → ℝ}
    (hXZ : TendstoInDistribution X l Z P P') (hY : ∀ i, AEMeasurable (Y i) (P i))
    (hdiff : TendstoInProb P (fun i ω ↦ Y i ω - X i ω) l 0) :
    TendstoInDistribution Y l Z P P' :=
  tendstoInDistribution_of_tendsto_measure_dist_ge hXZ hY fun ε hε ↦
    ((tendstoInProb_iff_le P (fun i ω ↦ Y i ω - X i ω) l 0).mp hdiff ε hε).congr fun i ↦ by
      congr 1; ext ω; simp only [Set.mem_ofPred_eq, sub_zero, Real.dist_eq]

/-- **Open-domain continuous mapping theorem**: if `X i → Z` in distribution along a countably
generated filter `l`, `U ⊆ ℝ` is open with `Z ∈ U` almost surely, and `g : ℝ → ℝ` is Borel
measurable and continuous on `U`, then `g ∘ X i → g ∘ Z` in distribution. -/
theorem tendstoInDistribution_continuousOn_open_comp {ι Ω' : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {l : Filter ι}
    [l.IsCountablyGenerated] {X : ∀ i, Ω i → ℝ} {Z : Ω' → ℝ} {U : Set ℝ} (hU : IsOpen U)
    {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_cont : ContinuousOn g U)
    (hZ_mem : ∀ᵐ ω' ∂P', Z ω' ∈ U) (hXZ : TendstoInDistribution X l Z P P') :
    TendstoInDistribution (fun i ω ↦ g (X i ω)) l (fun ω' ↦ g (Z ω')) P P' := by
  have hYX_aem : ∀ i, AEMeasurable (fun ω ↦ g (X i ω)) (P i) :=
    fun i ↦ hg_meas.comp_aemeasurable (hXZ.forall_aemeasurable i)
  have hYZ_aem : AEMeasurable (fun ω' ↦ g (Z ω')) P' :=
    hg_meas.comp_aemeasurable hXZ.aemeasurable_limit
  refine ⟨hYX_aem, hYZ_aem, tendsto_of_forall_isOpen_le_liminf' fun V hV ↦ ?_⟩
  let G : Set ℝ := U ∩ g ⁻¹' V
  have hG : IsOpen G := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨hxU, hxV⟩
    have h1 : g ⁻¹' V ∈ 𝓝[U] x := hg_cont.continuousWithinAt hxU (hV.mem_nhds hxV)
    rw [nhdsWithin_eq_nhds.mpr (hU.mem_nhds hxU)] at h1
    exact Filter.inter_mem (hU.mem_nhds hxU) h1
  have hport := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hXZ.tendsto hG
  have hnull : P' {ω' | Z ω' ∉ U} = 0 := ae_iff.mp hZ_mem
  have hLHS : ((⟨P'.map (fun ω' ↦ g (Z ω')), inferInstance⟩ : ProbabilityMeasure ℝ) :
      Measure ℝ) V ≤ ((⟨P'.map Z, inferInstance⟩ : ProbabilityMeasure ℝ) : Measure ℝ) G := by
    dsimp only [ProbabilityMeasure.coe_mk]
    rw [Measure.map_apply_of_aemeasurable hYZ_aem hV.measurableSet,
      Measure.map_apply_of_aemeasurable hXZ.aemeasurable_limit hG.measurableSet]
    calc P' ((fun ω' ↦ g (Z ω')) ⁻¹' V)
        ≤ P' (Z ⁻¹' G ∪ {ω' | Z ω' ∉ U}) := measure_mono fun ω' hω' ↦ by
          by_cases hmem : Z ω' ∈ U
          · exact Or.inl ⟨hmem, hω'⟩
          · exact Or.inr hmem
      _ ≤ P' (Z ⁻¹' G) + P' {ω' | Z ω' ∉ U} := measure_union_le _ _
      _ = P' (Z ⁻¹' G) := by rw [hnull, add_zero]
  have hRHS : l.liminf (fun i ↦
        ((⟨(P i).map (X i), inferInstance⟩ : ProbabilityMeasure ℝ) : Measure ℝ) G) ≤
      l.liminf (fun i ↦
        ((⟨(P i).map (fun ω ↦ g (X i ω)), inferInstance⟩ : ProbabilityMeasure ℝ) : Measure ℝ) V) :=
    Filter.liminf_le_liminf <| Eventually.of_forall fun i ↦ by
      dsimp only [ProbabilityMeasure.coe_mk]
      rw [Measure.map_apply_of_aemeasurable (hXZ.forall_aemeasurable i) hG.measurableSet,
        Measure.map_apply_of_aemeasurable (hYX_aem i) hV.measurableSet]
      exact measure_mono fun ω hω ↦ hω.2
  exact hLHS.trans (hport.trans hRHS)

/-- Distributional convergence to a deterministic constant implies convergence in probability to
that constant. -/
theorem tendstoInProb_of_tendstoInDistribution_const {ι Ω' : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {l : Filter ι}
    {X : ∀ i, Ω i → ℝ} {c : ℝ}
    (h : TendstoInDistribution X l (fun _ : Ω' ↦ c) P P') :
    TendstoInProb P X l c := by
  rw [tendstoInProb_iff_ennreal_le]
  intro ε hε
  let F : Set ℝ := {x : ℝ | ε ≤ |x - c|}
  have hF : IsClosed F := isClosed_le continuous_const (continuous_id.sub continuous_const).abs
  have hport := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h.tendsto hF
  have hRHS : (P'.map (fun _ : Ω' ↦ c)) F = 0 := by
    rw [Measure.map_apply measurable_const hF.measurableSet]
    have hempty : (fun _ : Ω' ↦ c) ⁻¹' F = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ hmem ↦ by
        simp only [Set.mem_preimage, F, Set.mem_ofPred_eq, sub_self, abs_zero] at hmem
        exact not_le_of_gt hε hmem
    rw [hempty, measure_empty]
  have hlim : l.limsup (fun i ↦ (P i) {ω | ε ≤ |X i ω - c|}) ≤ 0 := by
    refine (Filter.limsup_le_limsup <| Eventually.of_forall fun i ↦ ?_).trans
      (hport.trans_eq hRHS)
    dsimp only [ProbabilityMeasure.coe_mk]
    rw [Measure.map_apply_of_aemeasurable (h.forall_aemeasurable i) hF.measurableSet]
    rfl
  exact tendsto_of_le_liminf_of_limsup_le zero_le hlim

/-! ### 2. Exact Subcritical Boundary Fluctuations (`lemma:exact_behavior_rho_subcritical`) -/

private lemma measurable_variant_overlap (sph : Bool) {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (δ : ℝ) (v₀ : EuclideanSpace ℝ (Fin d))
    {vHat₀ : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hv : Measurable vHat₀) (hX : ∀ j, Measurable (X j))
    (k : ℕ) :
    Measurable (fun ω ↦ if sph then sphericalOjaOverlap δ v₀ (vHat₀ ω) (fun j ↦ X j ω) k
      else ojaOverlap δ v₀ (vHat₀ ω) (fun j ↦ X j ω) k) := by
  cases sph
  · rw [show (fun ω ↦ if false then sphericalOjaOverlap δ v₀ (vHat₀ ω) (fun j ↦ X j ω) k
        else ojaOverlap δ v₀ (vHat₀ ω) (fun j ↦ X j ω) k) =
      fun ω ↦ ⟪(ojaIterate δ (vHat₀ ω) (fun j ↦ X j ω) k : EuclideanSpace ℝ (Fin d)), v₀⟫ from
      funext fun ω ↦ by simp only [Bool.false_eq_true, ↓reduceIte, ojaOverlap_def]]
    exact continuous_inner.measurable.comp ((continuous_subtype_val.measurable.comp
      ((measurable_ojaIterate_streamingFiltration δ vHat₀ X hv hX k).mono
        ((streamingFiltration vHat₀ X hv hX).le k) le_rfl)).prodMk measurable_const)
  · rw [show (fun ω ↦ if true then sphericalOjaOverlap δ v₀ (vHat₀ ω) (fun j ↦ X j ω) k
        else ojaOverlap δ v₀ (vHat₀ ω) (fun j ↦ X j ω) k) =
      fun ω ↦ ⟪(sphericalOjaIterate δ (vHat₀ ω) (fun j ↦ X j ω) k :
        EuclideanSpace ℝ (Fin d)), v₀⟫ from
      funext fun ω ↦ by simp only [↓reduceIte, sphericalOjaOverlap_def]]
    exact continuous_inner.measurable.comp ((continuous_subtype_val.measurable.comp
      ((measurable_sphericalOjaIterate_streamingFiltration δ vHat₀ X hv hX k).mono
        ((streamingFiltration vHat₀ X hv hX).le k) le_rfl)).prodMk measurable_const)

private lemma variant_exact_behavior_rho_subcritical (sph : Bool) {θ δ : ℝ}
    (hθ : 0 < θ) (hδ : 0 < δ) (hδ2 : δ < 2 * θ ^ 2)
    {t : ℕ → ℝ} (ht_top : Tendsto t atTop atTop)
    (ht_log : Tendsto (fun d : ℕ ↦ t d / Real.log (d : ℝ)) atTop (𝓝 0))
    {Ω : {d : ℕ // 2 ≤ d} → Type u} [∀ d, MeasurableSpace (Ω d)]
    {P : ∀ d, Measure (Ω d)} [∀ d, IsProbabilityMeasure (P d)]
    {v₀ : ∀ d : {d : ℕ // 2 ≤ d}, EuclideanSpace ℝ (Fin d)} (hv₀ : ∀ d, ‖v₀ d‖ = 1)
    {vHat₀ : ∀ d : {d : ℕ // 2 ≤ d}, Ω d → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hvHat₀_meas : ∀ d, Measurable (vHat₀ d))
    (hvHat₀_law : ∀ d, HasLaw (vHat₀ d) (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) (P d))
    {X : ∀ d : {d : ℕ // 2 ≤ d}, ℕ → Ω d → EuclideanSpace ℝ (Fin d)}
    (hX_meas : ∀ d j, Measurable (X d j))
    (hX_indep : ∀ d, iIndepFun (X d) (P d))
    (hv₀_indep : ∀ d, IndepFun (vHat₀ d) (fun ω j ↦ X d j ω) (P d))
    (hX_law : ∀ d j, HasLaw (X d j) (multivariateGaussian 0 (spikedCov θ (v₀ d))) (P d))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ}
    (hZ : HasLaw Z
      (gaussianReal 0 ⟨1 + gammaStar θ δ * δ ^ 2 * (θ ^ 2 + 1),
        add_nonneg zero_le_one
          (mul_nonneg (mul_nonneg (gammaStar_pos hδ hδ2).le (sq_nonneg δ)) (by positivity))⟩) P') :
    TendstoInDistribution
      (fun (d : {d : ℕ // 2 ≤ d}) ω ↦ Real.exp (alpha θ δ * t d) *
        if sph then sphericalOjaOverlap δ (v₀ d) (vHat₀ d ω) (fun j ↦ X d j ω)
            (subcriticalIndex θ δ t d)
        else ojaOverlap δ (v₀ d) (vHat₀ d ω) (fun j ↦ X d j ω) (subcriticalIndex θ δ t d))
      atTop Z P P' := by
  let u : ∀ d : {d : ℕ // 2 ≤ d}, ℕ → Ω d → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    fun d k ω ↦ if sph then sphericalOjaIterate δ (vHat₀ d ω) (fun j ↦ X d j ω) k
      else ojaIterate δ (vHat₀ d ω) (fun j ↦ X d j ω) k
  have hu : ∀ d k,
      Measurable[streamingFiltration (vHat₀ d) (X d) (hvHat₀_meas d) (hX_meas d) k] (u d k) := by
    intro d k; cases sph
    · simpa only [u, Bool.false_eq_true, ↓reduceIte] using
        measurable_ojaIterate_streamingFiltration δ (vHat₀ d) (X d) (hvHat₀_meas d) (hX_meas d) k
    · simpa only [u, ↓reduceIte] using
        measurable_sphericalOjaIterate_streamingFiltration δ (vHat₀ d) (X d)
          (hvHat₀_meas d) (hX_meas d) k
  have hlead := tendstoInDistribution_init_plus_simplifiedMartingale hδ hδ2 ht_top ht_log
    hv₀ hvHat₀_law hvHat₀_meas hX_meas hX_indep hv₀_indep hX_law hu hZ
  have hn_sub := tendsto_subcriticalIndex_abs_sub_le hδ hδ2 ht_log
  refine tendstoInDistribution_of_tendstoInProb_sub hlead
    (fun d ↦ ((measurable_variant_overlap sph δ (v₀ d) (hvHat₀_meas d) (hX_meas d)
      (subcriticalIndex θ δ t d)).const_mul _).aemeasurable) ?_
  cases sph
  · have herr := oja_scaled_error_terms_tendstoInProb hθ hδ hδ2 hv₀ hvHat₀_meas hvHat₀_law
      hX_meas hX_indep hv₀_indep hX_law ht_top hn_sub
    rw [tendstoInProb_iff] at herr ⊢
    intro ε hε
    refine (herr ε hε).congr fun d ↦ ?_
    congr 1; ext ω
    simp only [Set.mem_ofPred_eq, Bool.false_eq_true, ↓reduceIte, u,
      simpleMartTerm_def, ojaSimpleMartingaleDiff_def]
    rw [ojaOverlap_def δ (v₀ d) (vHat₀ d ω) (fun j ↦ X d j ω) 0, ojaIterate_zero]
    ring_nf
  · have herr := spherical_scaled_error_terms_tendstoInProb hθ hδ hδ2 hv₀ hvHat₀_meas hvHat₀_law
      hX_meas hX_indep hv₀_indep hX_law ht_top hn_sub
    rw [tendstoInProb_iff] at herr ⊢
    intro ε hε
    refine (herr ε hε).congr fun d ↦ ?_
    congr 1; ext ω
    simp only [Set.mem_ofPred_eq, ↓reduceIte, u,
      simpleMartTerm_def, sphericalOjaSimpleMartingaleDiff_def]
    rw [sphericalOjaOverlap_def δ (v₀ d) (vHat₀ d ω) (fun j ↦ X d j ω) 0, sphericalOjaIterate_zero]
    ring_nf

/-- Formalization of `lemma:exact_behavior_rho_subcritical` (`sections/proofs.tex:245-250`):
for $n_- = \lfloor \gamma_* d \log d - t_d d \rfloor$ with $t_d \to \infty$ and
$t_d / \log d \to 0$, $\exp(\alpha t_d) \rho_{n_-} \stackrel{d}{\to}
\mathcal{N}(0, 1 + \gamma_* \delta^2 (\theta^2 + 1))$. -/
theorem lemma_exact_behavior_rho_subcritical {θ δ : ℝ}
    (hθ : 0 < θ) (hδ : 0 < δ) (hδ2 : δ < 2 * θ ^ 2)
    {t : ℕ → ℝ} (ht_top : Tendsto t atTop atTop)
    (ht_log : Tendsto (fun d : ℕ ↦ t d / Real.log (d : ℝ)) atTop (𝓝 0))
    {Ω : {d : ℕ // 2 ≤ d} → Type u} [∀ d, MeasurableSpace (Ω d)]
    {P : ∀ d, Measure (Ω d)} [∀ d, IsProbabilityMeasure (P d)]
    {v₀ : ∀ d : {d : ℕ // 2 ≤ d}, EuclideanSpace ℝ (Fin d)} (hv₀ : ∀ d, ‖v₀ d‖ = 1)
    {vHat₀ : ∀ d : {d : ℕ // 2 ≤ d}, Ω d → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hvHat₀_meas : ∀ d, Measurable (vHat₀ d))
    (hvHat₀_law : ∀ d, HasLaw (vHat₀ d) (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) (P d))
    {X : ∀ d : {d : ℕ // 2 ≤ d}, ℕ → Ω d → EuclideanSpace ℝ (Fin d)}
    (hX_meas : ∀ d j, Measurable (X d j))
    (hX_indep : ∀ d, iIndepFun (X d) (P d))
    (hv₀_indep : ∀ d, IndepFun (vHat₀ d) (fun ω j ↦ X d j ω) (P d))
    (hX_law : ∀ d j, HasLaw (X d j) (multivariateGaussian 0 (spikedCov θ (v₀ d))) (P d))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ}
    (hZ : HasLaw Z
      (gaussianReal 0 ⟨1 + gammaStar θ δ * δ ^ 2 * (θ ^ 2 + 1),
        add_nonneg zero_le_one
          (mul_nonneg (mul_nonneg (gammaStar_pos hδ hδ2).le (sq_nonneg δ)) (by positivity))⟩) P') :
    TendstoInDistribution
      (fun (d : {d : ℕ // 2 ≤ d}) ω ↦ Real.exp (alpha θ δ * t d) *
        ojaOverlap δ (v₀ d) (vHat₀ d ω) (fun j ↦ X d j ω) (subcriticalIndex θ δ t d))
      atTop Z P P' := by
  simpa only [Bool.false_eq_true, ↓reduceIte] using
    variant_exact_behavior_rho_subcritical false hθ hδ hδ2 ht_top ht_log hv₀ hvHat₀_meas
      hvHat₀_law hX_meas hX_indep hv₀_indep hX_law hZ

/-- Spherical Oja counterpart of `lemma:exact_behavior_rho_subcritical`:
$\exp(\alpha t_d) \rho_{n_-}^{\mathrm{sph}} \stackrel{d}{\to}
\mathcal{N}(0, 1 + \gamma_* \delta^2 (\theta^2 + 1))$. -/
theorem spherical_exact_behavior_rho_subcritical {θ δ : ℝ}
    (hθ : 0 < θ) (hδ : 0 < δ) (hδ2 : δ < 2 * θ ^ 2)
    {t : ℕ → ℝ} (ht_top : Tendsto t atTop atTop)
    (ht_log : Tendsto (fun d : ℕ ↦ t d / Real.log (d : ℝ)) atTop (𝓝 0))
    {Ω : {d : ℕ // 2 ≤ d} → Type u} [∀ d, MeasurableSpace (Ω d)]
    {P : ∀ d, Measure (Ω d)} [∀ d, IsProbabilityMeasure (P d)]
    {v₀ : ∀ d : {d : ℕ // 2 ≤ d}, EuclideanSpace ℝ (Fin d)} (hv₀ : ∀ d, ‖v₀ d‖ = 1)
    {vHat₀ : ∀ d : {d : ℕ // 2 ≤ d}, Ω d → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hvHat₀_meas : ∀ d, Measurable (vHat₀ d))
    (hvHat₀_law : ∀ d, HasLaw (vHat₀ d) (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) (P d))
    {X : ∀ d : {d : ℕ // 2 ≤ d}, ℕ → Ω d → EuclideanSpace ℝ (Fin d)}
    (hX_meas : ∀ d j, Measurable (X d j))
    (hX_indep : ∀ d, iIndepFun (X d) (P d))
    (hv₀_indep : ∀ d, IndepFun (vHat₀ d) (fun ω j ↦ X d j ω) (P d))
    (hX_law : ∀ d j, HasLaw (X d j) (multivariateGaussian 0 (spikedCov θ (v₀ d))) (P d))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ}
    (hZ : HasLaw Z
      (gaussianReal 0 ⟨1 + gammaStar θ δ * δ ^ 2 * (θ ^ 2 + 1),
        add_nonneg zero_le_one
          (mul_nonneg (mul_nonneg (gammaStar_pos hδ hδ2).le (sq_nonneg δ)) (by positivity))⟩) P') :
    TendstoInDistribution
      (fun (d : {d : ℕ // 2 ≤ d}) ω ↦ Real.exp (alpha θ δ * t d) *
        sphericalOjaOverlap δ (v₀ d) (vHat₀ d ω) (fun j ↦ X d j ω) (subcriticalIndex θ δ t d))
      atTop Z P P' := by
  simpa only [↓reduceIte] using
    variant_exact_behavior_rho_subcritical true hθ hδ hδ2 ht_top ht_log hv₀ hvHat₀_meas
      hvHat₀_law hX_meas hX_indep hv₀_indep hX_law hZ

/-! ### 3. Critical Window (`thm:critical`) and Section 4 Transformation -/

/-- The critical-window iteration index
$n = \lfloor \gamma_* d \log d + \eta d \rfloor$ (`thm:critical`). -/
noncomputable def criticalIndex (θ δ η : ℝ) (d : ℕ) : ℕ :=
  Nat.floor (gammaStar θ δ * (d : ℝ) * Real.log (d : ℝ) + η * (d : ℝ))

theorem criticalIndex_def (θ δ η : ℝ) (d : ℕ) :
    criticalIndex θ δ η d =
      Nat.floor (gammaStar θ δ * (d : ℝ) * Real.log (d : ℝ) + η * (d : ℝ)) := by rfl

/-- Eventual unit-distance approximation $|n_d - (\gamma_* d \log d + \eta d)| \le 1$ for
`criticalIndex θ δ η d`. -/
theorem tendsto_criticalIndex_abs_sub_le {θ δ : ℝ} (hδ : 0 < δ) (hδ2 : δ < 2 * θ ^ 2) (η : ℝ) :
    ∀ᶠ d : ℕ in atTop,
      |(criticalIndex θ δ η d : ℝ) -
        (gammaStar θ δ * (d : ℝ) * Real.log (d : ℝ) + η * (d : ℝ))| ≤ 1 := by
  have hγ : 0 < gammaStar θ δ := gammaStar_pos hδ hδ2
  have hlog_big : ∀ᶠ d : ℕ in atTop, -η / gammaStar θ δ ≤ Real.log (d : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [hlog_big] with d hlog
  change -η / gammaStar θ δ ≤ Real.log (d : ℝ) at hlog
  have hlin : 0 ≤ gammaStar θ δ * Real.log (d : ℝ) + η := by
    have := (div_le_iff₀ hγ).mp hlog; linarith
  have hnn : 0 ≤ gammaStar θ δ * (d : ℝ) * Real.log (d : ℝ) + η * (d : ℝ) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  rw [criticalIndex_def]
  set x : ℝ := gammaStar θ δ * (d : ℝ) * Real.log (d : ℝ) + η * (d : ℝ)
  exact abs_le.mpr ⟨by linarith [Nat.lt_floor_add_one x], by linarith [Nat.floor_le hnn]⟩

/-- Scaling a standard normal variable $G \sim \mathcal{N}(0, 1)$ by $1 / \rho_*$ produces exact
law $\mathcal{N}(0, 1 + \gamma_* \delta^2 (\theta^2 + 1))$ via `variance_mul_rhoStar_sq`. -/
theorem hasLaw_div_rhoStar_of_stdNormal {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ)
    (hδ2 : δ < 2 * θ ^ 2) {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {G : Ω' → ℝ} (hG : HasLaw G (gaussianReal 0 1) P') :
    HasLaw (fun ω' ↦ G ω' / rhoStar θ δ)
      (gaussianReal 0 ⟨1 + gammaStar θ δ * δ ^ 2 * (θ ^ 2 + 1),
        add_nonneg zero_le_one (mul_nonneg
          (mul_nonneg (gammaStar_pos hδ hδ2).le (sq_nonneg δ)) (by positivity))⟩) P' := by
  have hρ_pos : 0 < rhoStar θ δ := rhoStar_pos hθ hδ hδ2
  have hvar_id := variance_mul_rhoStar_sq hθ hδ hδ2
  have hdiv := gaussianReal_div_const hG (rhoStar θ δ)
  refine ⟨hdiv.aemeasurable, hdiv.map_eq.trans ?_⟩
  congr 1
  · exact zero_div _
  · refine NNReal.eq ?_
    rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_mk]
    change 1 / rhoStar θ δ ^ 2 = 1 + gammaStar θ δ * δ ^ 2 * (θ ^ 2 + 1)
    rw [div_eq_iff (pow_ne_zero 2 hρ_pos.ne')]
    exact hvar_id.symm

private lemma alpha_le_beta {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ) :
    alpha θ δ ≤ beta θ δ := by
  rw [alpha_def, beta_def]
  have h1 : 0 ≤ δ ^ 2 * θ ^ 2 := by positivity
  nlinarith [sq_nonneg δ]

private lemma tendsto_log_log_top :
    Tendsto (fun d : ℕ ↦ Real.log (Real.log (d : ℝ))) atTop atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

private lemma tendsto_log_log_div_log :
    Tendsto (fun d : ℕ ↦ Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ)) atTop (𝓝 0) := by
  have hbase : Tendsto (fun y : ℝ ↦ Real.log y / y) atTop (𝓝 0) :=
    ((isLittleO_log_rpow_atTop one_pos).tendsto_div_nhds_zero).congr fun y ↦ by
      rw [Real.rpow_one]
  exact (hbase.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).congr fun _ ↦ rfl

private lemma variant_critical_signed (sph : Bool) {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ)
    (hδ2 : δ < 2 * θ ^ 2) (η : ℝ)
    {Ω : {d : ℕ // 2 ≤ d} → Type u} [∀ d, MeasurableSpace (Ω d)]
    {P : ∀ d, Measure (Ω d)} [∀ d, IsProbabilityMeasure (P d)]
    {v₀ : ∀ d : {d : ℕ // 2 ≤ d}, EuclideanSpace ℝ (Fin d)} (hv₀ : ∀ d, ‖v₀ d‖ = 1)
    {vHat₀ : ∀ d : {d : ℕ // 2 ≤ d}, Ω d → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hvHat₀_meas : ∀ d, Measurable (vHat₀ d))
    (hvHat₀_law : ∀ d, HasLaw (vHat₀ d) (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) (P d))
    {X : ∀ d : {d : ℕ // 2 ≤ d}, ℕ → Ω d → EuclideanSpace ℝ (Fin d)}
    (hX_meas : ∀ d j, Measurable (X d j))
    (hX_indep : ∀ d, iIndepFun (X d) (P d))
    (hv₀_indep : ∀ d, IndepFun (vHat₀ d) (fun ω j ↦ X d j ω) (P d))
    (hX_law : ∀ d j, HasLaw (X d j) (multivariateGaussian 0 (spikedCov θ (v₀ d))) (P d))
    {n : ℕ → ℕ} (hn : ∀ᶠ d : ℕ in atTop,
      |(n d : ℝ) - (gammaStar θ δ * (d : ℝ) * Real.log (d : ℝ) + η * (d : ℝ))| ≤ 1)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {G : Ω' → ℝ} (hG : HasLaw G (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun (d : {d : ℕ // 2 ≤ d}) ω ↦
        if sph then sphericalOjaOverlap δ (v₀ d) (vHat₀ d ω) (fun j ↦ X d j ω) (n d)
        else ojaOverlap δ (v₀ d) (vHat₀ d ω) (fun j ↦ X d j ω) (n d))
      atTop (fun ω' ↦ criticalLimit θ δ η (G ω')) P P' := by
  have hα : 0 < alpha θ δ := alpha_pos hδ hδ2
  have hβ : 0 < beta θ δ := beta_pos hθ hδ
  have hαβ : alpha θ δ ≤ beta θ δ := alpha_le_beta hθ hδ
  have h2αγ : 2 * alpha θ δ * gammaStar θ δ = 1 := two_mul_alpha_mul_gammaStar hα.ne'
  let t : ℕ → ℝ := fun d ↦ Real.log (Real.log (d : ℝ))
  let n₀ : ℕ → ℕ := subcriticalIndex θ δ t
  let ρ : ∀ d : {d : ℕ // 2 ≤ d}, ℕ → Ω d → ℝ := fun d k ω ↦
    if sph then sphericalOjaOverlap δ (v₀ d) (vHat₀ d ω) (fun j ↦ X d j ω) k
    else ojaOverlap δ (v₀ d) (vHat₀ d ω) (fun j ↦ X d j ω) k
  let W : ∀ d : {d : ℕ // 2 ≤ d}, Ω d → ℝ := fun d ω ↦
    Real.exp (alpha θ δ * t d) * ρ d (n₀ d) ω
  let ψ : ℝ → ℝ := fun w ↦
    Real.sqrt (alpha θ δ) * w * Real.exp (alpha θ δ * η) /
      Real.sqrt (alpha θ δ + beta θ δ * w ^ 2 * Real.exp (2 * alpha θ δ * η))
  have hψ_cont : Continuous ψ := by
    refine Continuous.div (by fun_prop) (Continuous.sqrt (by fun_prop)) fun w ↦ ?_
    refine (Real.sqrt_pos.mpr ?_).ne'
    linarith [show 0 ≤ beta θ δ * w ^ 2 * Real.exp (2 * alpha θ δ * η) by positivity]
  have hψ_le_one : ∀ w : ℝ, |ψ w| ≤ 1 := fun w ↦ by
    have hden_pos : 0 < alpha θ δ + beta θ δ * w ^ 2 * Real.exp (2 * alpha θ δ * η) := by
      linarith [show 0 ≤ beta θ δ * w ^ 2 * Real.exp (2 * alpha θ δ * η) by positivity]
    dsimp only [ψ]
    rw [abs_div, abs_mul, abs_mul, abs_of_pos (Real.sqrt_pos.mpr hα),
      abs_of_pos (Real.exp_pos _), abs_of_pos (Real.sqrt_pos.mpr hden_pos),
      div_le_one (Real.sqrt_pos.mpr hden_pos)]
    have hsq : (Real.sqrt (alpha θ δ) * |w| * Real.exp (alpha θ δ * η)) ^ 2 ≤
        alpha θ δ + beta θ δ * w ^ 2 * Real.exp (2 * alpha θ δ * η) := by
      have hexp2 : Real.exp (alpha θ δ * η) ^ 2 = Real.exp (2 * alpha θ δ * η) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have h1 : (Real.sqrt (alpha θ δ) * |w| * Real.exp (alpha θ δ * η)) ^ 2 =
          alpha θ δ * w ^ 2 * Real.exp (2 * alpha θ δ * η) := by
        calc (Real.sqrt (alpha θ δ) * |w| * Real.exp (alpha θ δ * η)) ^ 2
            = Real.sqrt (alpha θ δ) ^ 2 * |w| ^ 2 * Real.exp (alpha θ δ * η) ^ 2 := by ring
          _ = alpha θ δ * w ^ 2 * Real.exp (2 * alpha θ δ * η) := by
              rw [Real.sq_sqrt hα.le, sq_abs, hexp2]
      rw [h1]
      have hwexp : 0 ≤ w ^ 2 * Real.exp (2 * alpha θ δ * η) := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hαβ hwexp]
    exact (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hsq)
  have hW_dist : TendstoInDistribution W atTop (fun ω' ↦ G ω' / rhoStar θ δ) P P' :=
    variant_exact_behavior_rho_subcritical sph hθ hδ hδ2 tendsto_log_log_top
      tendsto_log_log_div_log hv₀ hvHat₀_meas hvHat₀_law hX_meas hX_indep hv₀_indep hX_law
      (hasLaw_div_rhoStar_of_stdNormal hθ hδ hδ2 hG)
  have hψW_dist : TendstoInDistribution (fun d ω ↦ ψ (W d ω)) atTop
      (fun ω' ↦ criticalLimit θ δ η (G ω')) P P' :=
    (hW_dist.continuous_comp hψ_cont).congr (fun _ ↦ EventuallyEq.rfl) <|
      Eventually.of_forall fun ω' ↦ criticalApprox_eq_criticalLimit hθ hδ hδ2 η (G ω')
  refine tendstoInDistribution_of_tendstoInProb_sub hψW_dist
    (fun d ↦ (measurable_variant_overlap sph δ (v₀ d) (hvHat₀_meas d) (hX_meas d)
      (n d)).aemeasurable) ?_
  have hode_ex : ∃ Code > 0, ∀ d : {d : ℕ // 2 ≤ d}, ∀ m k : ℕ, ∀ {td : ℝ}, 0 ≤ td →
      (k : ℝ) ≤ 2 * td * (d : ℝ) →
      ∫ ω, |ρ d (m + k) ω -
        logisticOdeSol (alpha θ δ) (beta θ δ) (ρ d m ω) ((k : ℝ) / (d : ℝ))| ∂P d ≤
      Code * (Real.sqrt (td / (d : ℝ)) + td / (d : ℝ)) * Real.exp (Code * td) := by
    cases sph
    · obtain ⟨Code, hCode_pos, hCode⟩ := lemma_ode_tracking.{u} hθ hδ hδ2
      exact ⟨Code, hCode_pos, fun d m k {td} htd hk ↦ by
        simpa only [ρ, Bool.false_eq_true, ↓reduceIte] using
          hCode d.2 (hv₀ d) (hvHat₀_meas d) (hX_meas d) (hX_indep d) (hv₀_indep d) (hX_law d)
            m k htd hk⟩
    · obtain ⟨Code, hCode_pos, hCode⟩ := spherical_ode_tracking.{u} hθ hδ hδ2
      exact ⟨Code, hCode_pos, fun d m k {td} htd hk ↦ by
        simpa only [ρ, ↓reduceIte] using
          hCode d.2 (hv₀ d) (hvHat₀_meas d) (hX_meas d) (hX_indep d) (hv₀_indep d) (hX_law d)
            m k htd hk⟩
  obtain ⟨Code, _, hCode⟩ := hode_ex
  have hsq_ex : ∃ C₂ > 0, ∀ d : {d : ℕ // 2 ≤ d}, ∀ k : ℕ,
      ∫ ω, ρ d k ω ^ 2 ∂P d ≤
        C₂ * Real.exp (2 * alpha θ δ * (k : ℝ) / (d : ℝ)) / (d : ℝ) := by
    cases sph
    · obtain ⟨C₂, hC₂_pos, hC₂⟩ := ojaOverlap_sq_moment_bound_pos_alpha.{u} hθ hδ hδ2
      exact ⟨C₂, hC₂_pos, fun d k ↦ by
        simpa only [ρ, Bool.false_eq_true, ↓reduceIte] using
          hC₂ d.2 (hv₀ d) (hvHat₀_meas d) (hvHat₀_law d) (hX_meas d) (hX_indep d)
            (hv₀_indep d) (hX_law d) k⟩
    · obtain ⟨C₂, hC₂_pos, hC₂⟩ := sphericalOjaOverlap_sq_moment_bound_pos_alpha.{u} hθ hδ hδ2
      exact ⟨C₂, hC₂_pos, fun d k ↦ by
        simpa only [ρ, ↓reduceIte] using
          hC₂ d.2 (hv₀ d) (hvHat₀_meas d) (hvHat₀_law d) (hX_meas d) (hX_indep d)
            (hv₀_indep d) (hX_law d) k⟩
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := hsq_ex
  have hdiff_int : ∀ d : {d : ℕ // 2 ≤ d},
      Integrable (fun ω ↦ |ρ d (n d) ω - ψ (W d ω)|) (P d) := fun d ↦ by
    have hm1 := measurable_variant_overlap sph δ (v₀ d) (hvHat₀_meas d) (hX_meas d) (n d)
    have hm0 := measurable_variant_overlap sph δ (v₀ d) (hvHat₀_meas d) (hX_meas d) (n₀ d)
    have hm_sub : Measurable (fun ω ↦ ρ d (n d) ω - ψ (W d ω)) :=
      hm1.sub (hψ_cont.measurable.comp (hm0.const_mul (Real.exp (alpha θ δ * t d))))
    have hm_diff : Measurable (fun ω ↦ |ρ d (n d) ω - ψ (W d ω)|) :=
      continuous_abs.measurable.comp hm_sub
    refine Integrable.of_bound hm_diff.aestronglyMeasurable 2 (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    have hρ1 : |ρ d (n d) ω| ≤ 1 := by
      cases sph
      · simpa only [ρ, Bool.false_eq_true, ↓reduceIte] using
          abs_ojaOverlap_le_one δ (hv₀ d) _ _ (n d)
      · simpa only [ρ, ↓reduceIte] using
          abs_sphericalOjaOverlap_le_one δ (hv₀ d) _ _ (n d)
    linarith [abs_sub (ρ d (n d) ω) (ψ (W d ω)), hψ_le_one (W d ω)]
  let dom : {d : ℕ // 2 ≤ d} → ℝ := fun d ↦
    Code * (Real.sqrt (t d / (d : ℝ)) + t d / (d : ℝ)) * Real.exp (Code * t d) +
      (alpha θ δ + beta θ δ) * (2 / (d : ℝ)) +
      (Real.sqrt (beta θ δ / alpha θ δ) / 2) * (C₂ * Real.exp (-(2 * alpha θ δ * t d)))
  have hdom_zero : Tendsto dom atTop (𝓝 0) := by
    have h1 : Tendsto (fun d : {d : ℕ // 2 ≤ d} ↦
        Code * (Real.sqrt (t d / (d : ℝ)) + t d / (d : ℝ)) * Real.exp (Code * t d))
        atTop (𝓝 0) :=
      ((tendsto_log_log_ode_error Code).comp tendsto_coe_dim_atTop).congr fun _ ↦ rfl
    have h2 : Tendsto (fun d : {d : ℕ // 2 ≤ d} ↦
        (alpha θ δ + beta θ δ) * (2 / (d : ℝ))) atTop (𝓝 0) := by
      have hb : Tendsto (fun d : {d : ℕ // 2 ≤ d} ↦ 2 / (d : ℝ)) atTop (𝓝 0) :=
        (((tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_natCast_atTop_atTop).comp
          tendsto_coe_dim_atTop).congr fun _ ↦ rfl
      simpa only [mul_zero] using hb.const_mul (alpha θ δ + beta θ δ)
    have h3 : Tendsto (fun d : {d : ℕ // 2 ≤ d} ↦
        (Real.sqrt (beta θ δ / alpha θ δ) / 2) * (C₂ * Real.exp (-(2 * alpha θ δ * t d))))
        atTop (𝓝 0) := by
      have ht_dim : Tendsto (fun d : {d : ℕ // 2 ≤ d} ↦ t d) atTop atTop :=
        tendsto_log_log_top.comp tendsto_coe_dim_atTop
      have hb : Tendsto (fun d : {d : ℕ // 2 ≤ d} ↦ Real.exp (-(2 * alpha θ δ * t d)))
          atTop (𝓝 0) :=
        (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
          (ht_dim.const_mul_atTop (mul_pos two_pos hα)))).congr fun _ ↦ rfl
      simpa only [mul_zero] using
        (hb.const_mul C₂).const_mul (Real.sqrt (beta θ δ / alpha θ δ) / 2)
    simpa only [add_zero] using (h1.add h2).add h3
  refine tendstoInProb_of_tendsto_integral_abs
    (Eventually.of_forall fun d ↦ by simpa only [sub_zero] using hdiff_int d)
    (squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
      ?_ hdom_zero)
  have ht_big : ∀ᶠ d : ℕ in atTop, |η| + 2 < t d :=
    tendsto_log_log_top.eventually_gt_atTop (|η| + 2)
  have ht_lt_γ : ∀ᶠ d : ℕ in atTop, t d / Real.log (d : ℝ) < gammaStar θ δ :=
    (tendsto_order.mp tendsto_log_log_div_log).2 (gammaStar θ δ) (gammaStar_pos hδ hδ2)
  have hn0_sub := tendsto_subcriticalIndex_abs_sub_le hδ hδ2 tendsto_log_log_div_log
  filter_upwards [tendsto_coe_dim_atTop.eventually hn,
    tendsto_coe_dim_atTop.eventually hn0_sub,
    tendsto_coe_dim_atTop.eventually ht_big,
    tendsto_coe_dim_atTop.eventually ht_lt_γ] with d hnd hn0d htd htγ
  change |(n d : ℝ) - (gammaStar θ δ * (d : ℝ) * Real.log (d : ℝ) + η * (d : ℝ))| ≤ 1 at hnd
  change |(n₀ d : ℝ) - (gammaStar θ δ * (d : ℝ) * Real.log (d : ℝ) - t d * (d : ℝ))| ≤ 1 at hn0d
  change |η| + 2 < t d at htd
  change t d / Real.log (d : ℝ) < gammaStar θ δ at htγ
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast d.2
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (d : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < (d : ℕ)))
  have htd_pos : 0 < t d := by linarith [abs_nonneg η]
  have hsum_pos : 0 ≤ t d + η := by linarith [neg_abs_le η]
  have hdiff_ge : 0 < (n d : ℝ) - (n₀ d : ℝ) := by
    have h1 : (t d + η) * (d : ℝ) - 2 ≤ (n d : ℝ) - (n₀ d : ℝ) := by
      linarith [(abs_le.mp hnd).1, (abs_le.mp hn0d).2]
    have h2 : 2 < t d + η := by linarith [neg_abs_le η]
    nlinarith
  have hn0_le_n : n₀ d ≤ n d := (Nat.cast_lt (α := ℝ).mp (by linarith : (n₀ d : ℝ) < (n d : ℝ))).le
  set k : ℕ := n d - n₀ d
  have hnk : n₀ d + k = n d := Nat.add_sub_of_le hn0_le_n
  have hk_real : (k : ℝ) = (n d : ℝ) - (n₀ d : ℝ) := Nat.cast_sub hn0_le_n
  have hk_abs : |(k : ℝ) - (t d + η) * (d : ℝ)| ≤ 2 := by
    rw [hk_real]
    exact abs_le.mpr ⟨by linarith [(abs_le.mp hnd).1, (abs_le.mp hn0d).2],
      by linarith [(abs_le.mp hnd).2, (abs_le.mp hn0d).1]⟩
  have hk_div : |(k : ℝ) / (d : ℝ) - (t d + η)| ≤ 2 / (d : ℝ) := by
    have heq : (k : ℝ) / (d : ℝ) - (t d + η) = ((k : ℝ) - (t d + η) * (d : ℝ)) / (d : ℝ) := by
      field_simp [hd_pos.ne']
    rw [heq, abs_div, abs_of_pos hd_pos]
    exact div_le_div_of_nonneg_right hk_abs hd_pos.le
  have hk_le_two : (k : ℝ) ≤ 2 * t d * (d : ℝ) := by
    have hη_le : η ≤ t d - 2 := by linarith [le_abs_self η]
    nlinarith [(abs_le.mp hk_abs).2]
  have hn0_upper : (n₀ d : ℝ) ≤
      gammaStar θ δ * (d : ℝ) * Real.log (d : ℝ) - t d * (d : ℝ) := by
    have htd_lt : t d < gammaStar θ δ * Real.log (d : ℝ) := (div_lt_iff₀ hlog_pos).mp htγ
    have hnn : 0 ≤ gammaStar θ δ * (d : ℝ) * Real.log (d : ℝ) - t d * (d : ℝ) := by
      nlinarith
    dsimp only [n₀]
    rw [subcriticalIndex_def]
    exact Nat.floor_le hnn
  have hρ_le1 : ∀ m ω, |ρ d m ω| ≤ 1 := fun m ω ↦ by
    cases sph
    · simpa only [ρ, Bool.false_eq_true, ↓reduceIte] using
        abs_ojaOverlap_le_one δ (hv₀ d) _ _ m
    · simpa only [ρ, ↓reduceIte] using
        abs_sphericalOjaOverlap_le_one δ (hv₀ d) _ _ m
  let odeStep : Ω d → ℝ := fun ω ↦
    |ρ d (n₀ d + k) ω -
      logisticOdeSol (alpha θ δ) (beta θ δ) (ρ d (n₀ d) ω) ((k : ℝ) / (d : ℝ))|
  have hkd_nn : 0 ≤ (k : ℝ) / (d : ℝ) := div_nonneg (Nat.cast_nonneg k) hd_pos.le
  have hode_int : Integrable odeStep (P d) := by
    have hm1 := measurable_variant_overlap sph δ (v₀ d) (hvHat₀_meas d) (hX_meas d) (n₀ d + k)
    have hm0 := measurable_variant_overlap sph δ (v₀ d) (hvHat₀_meas d) (hX_meas d) (n₀ d)
    have hsol_cont : Continuous (fun r : ℝ ↦
        logisticOdeSol (alpha θ δ) (beta θ δ) r ((k : ℝ) / (d : ℝ))) := by
      simp_rw [logisticOdeSol_def]
      refine Continuous.div (by fun_prop) (Continuous.sqrt (by fun_prop)) fun r ↦ ?_
      exact (Real.sqrt_pos.mpr (logisticOdeSol_denom_pos hα hβ hkd_nn)).ne'
    have hm_sub : Measurable (fun ω ↦ ρ d (n₀ d + k) ω -
        logisticOdeSol (alpha θ δ) (beta θ δ) (ρ d (n₀ d) ω) ((k : ℝ) / (d : ℝ))) :=
      hm1.sub (hsol_cont.measurable.comp hm0)
    have hm : Measurable odeStep := continuous_abs.measurable.comp hm_sub
    refine Integrable.of_bound hm.aestronglyMeasurable 2 (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    have hsol_le := abs_logisticOdeSol_le_one hα hαβ (hρ_le1 (n₀ d) ω) hkd_nn
    linarith [abs_sub (ρ d (n₀ d + k) ω)
      (logisticOdeSol (alpha θ δ) (beta θ δ) (ρ d (n₀ d) ω) ((k : ℝ) / (d : ℝ))),
      hρ_le1 (n₀ d + k) ω]
  have hρ0_sq_int : Integrable (fun ω ↦ ρ d (n₀ d) ω ^ 2) (P d) :=
    integrable_pow_of_abs_le_one
      (measurable_variant_overlap sph δ (v₀ d) (hvHat₀_meas d) (hX_meas d) (n₀ d))
      (hρ_le1 (n₀ d)) 2
  have h12_int : Integrable (fun ω ↦ odeStep ω + (alpha θ δ + beta θ δ) * (2 / (d : ℝ))) (P d) :=
    hode_int.add (integrable_const _)
  have h3_int : Integrable (fun ω ↦ (Real.sqrt (beta θ δ / alpha θ δ) / 2) * ρ d (n₀ d) ω ^ 2)
      (P d) := hρ0_sq_int.const_mul _
  let rhsFun : Ω d → ℝ := fun ω ↦
    odeStep ω + (alpha θ δ + beta θ δ) * (2 / (d : ℝ)) +
      (Real.sqrt (beta θ δ / alpha θ δ) / 2) * ρ d (n₀ d) ω ^ 2
  have hrhs_int : Integrable rhsFun (P d) := h12_int.add h3_int
  have hpt : ∀ ω, |ρ d (n d) ω - ψ (W d ω)| ≤ rhsFun ω := fun ω ↦ by
    rw [← hnk]
    set s₁ := logisticOdeSol (alpha θ δ) (beta θ δ) (ρ d (n₀ d) ω) ((k : ℝ) / (d : ℝ))
    set s₂ := logisticOdeSol (alpha θ δ) (beta θ δ) (ρ d (n₀ d) ω) (t d + η)
    have htri1 := abs_sub_le (ρ d (n₀ d + k) ω) s₁ (ψ (W d ω))
    have htri2 := abs_sub_le s₁ s₂ (ψ (W d ω))
    have hlip : |s₁ - s₂| ≤ (alpha θ δ + beta θ δ) * (2 / (d : ℝ)) :=
      (abs_logisticOdeSol_sub_le hα hαβ (hρ_le1 (n₀ d) ω) hkd_nn hsum_pos).trans
        (mul_le_mul_of_nonneg_left hk_div (by positivity))
    have happr : |s₂ - ψ (W d ω)| ≤
        (Real.sqrt (beta θ δ / alpha θ δ) / 2) * ρ d (n₀ d) ω ^ 2 :=
      abs_logisticOdeSol_sub_criticalApprox_le hα hβ hsum_pos
    dsimp only [rhsFun, odeStep]
    linarith
  have hsq_bd : ∫ ω, ρ d (n₀ d) ω ^ 2 ∂P d ≤ C₂ * Real.exp (-(2 * alpha θ δ * t d)) := by
    have hexp_le : Real.exp (2 * alpha θ δ * (n₀ d : ℝ) / (d : ℝ)) / (d : ℝ) ≤
        Real.exp (-(2 * alpha θ δ * t d)) := by
      have harg : 2 * alpha θ δ * (n₀ d : ℝ) / (d : ℝ) ≤
          Real.log (d : ℝ) - 2 * alpha θ δ * t d := by
        refine (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hn0_upper (by positivity : 0 ≤ 2 * alpha θ δ))
          hd_pos.le).trans_eq ?_
        calc 2 * alpha θ δ *
              (gammaStar θ δ * (d : ℝ) * Real.log (d : ℝ) - t d * (d : ℝ)) / (d : ℝ)
            = (2 * alpha θ δ * gammaStar θ δ) * Real.log (d : ℝ) - 2 * alpha θ δ * t d := by
                field_simp [hd_pos.ne']
          _ = Real.log (d : ℝ) - 2 * alpha θ δ * t d := by rw [h2αγ, one_mul]
      calc Real.exp (2 * alpha θ δ * (n₀ d : ℝ) / (d : ℝ)) / (d : ℝ)
          ≤ Real.exp (Real.log (d : ℝ) - 2 * alpha θ δ * t d) / (d : ℝ) := by gcongr
        _ = ((d : ℝ) * Real.exp (-(2 * alpha θ δ * t d))) / (d : ℝ) := by
              rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hd_pos]
        _ = Real.exp (-(2 * alpha θ δ * t d)) := by field_simp [hd_pos.ne']
    calc ∫ ω, ρ d (n₀ d) ω ^ 2 ∂P d
        ≤ C₂ * Real.exp (2 * alpha θ δ * (n₀ d : ℝ) / (d : ℝ)) / (d : ℝ) := hC₂ d (n₀ d)
      _ = C₂ * (Real.exp (2 * alpha θ δ * (n₀ d : ℝ) / (d : ℝ)) / (d : ℝ)) := by ring
      _ ≤ C₂ * Real.exp (-(2 * alpha θ δ * t d)) :=
            mul_le_mul_of_nonneg_left hexp_le hC₂_pos.le
  simp only [sub_zero]
  calc ∫ ω, |ρ d (n d) ω - ψ (W d ω)| ∂P d
      ≤ ∫ ω, rhsFun ω ∂P d := integral_mono (hdiff_int d) hrhs_int hpt
    _ = (∫ ω, odeStep ω ∂P d) + (alpha θ δ + beta θ δ) * (2 / (d : ℝ)) +
          (Real.sqrt (beta θ δ / alpha θ δ) / 2) * ∫ ω, ρ d (n₀ d) ω ^ 2 ∂P d := by
        dsimp only [rhsFun]
        rw [integral_add h12_int h3_int, integral_add hode_int (integrable_const _),
          integral_const, probReal_univ, one_smul, integral_const_mul]
    _ ≤ dom d := by
        dsimp only [dom]
        have hode_le := hCode d (n₀ d) k htd_pos.le hk_le_two
        have h3_le := mul_le_mul_of_nonneg_left hsq_bd
          (show 0 ≤ Real.sqrt (beta θ δ / alpha θ δ) / 2 by positivity)
        linarith

/-- Signed critical-phase convergence (`sections/proofs.tex:439-461`) for general critical-window
schedules $|n_d - (\gamma_* d \log d + \eta d)| \le 1$:
$\rho_{n_d} \stackrel{d}{\to} \rho_* \exp(\alpha\eta) G / \sqrt{\rho_*^4 + \exp(2\alpha\eta) G^2}$
where $G \sim \mathcal{N}(0, 1)$. -/
theorem thm_critical_signed_of_abs_sub_le {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ)
    (hδ2 : δ < 2 * θ ^ 2) (η : ℝ)
    {Ω : {d : ℕ // 2 ≤ d} → Type u} [∀ d, MeasurableSpace (Ω d)]
    {P : ∀ d, Measure (Ω d)} [∀ d, IsProbabilityMeasure (P d)]
    {v₀ : ∀ d : {d : ℕ // 2 ≤ d}, EuclideanSpace ℝ (Fin d)} (hv₀ : ∀ d, ‖v₀ d‖ = 1)
    {vHat₀ : ∀ d : {d : ℕ // 2 ≤ d}, Ω d → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hvHat₀_meas : ∀ d, Measurable (vHat₀ d))
    (hvHat₀_law : ∀ d, HasLaw (vHat₀ d) (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) (P d))
    {X : ∀ d : {d : ℕ // 2 ≤ d}, ℕ → Ω d → EuclideanSpace ℝ (Fin d)}
    (hX_meas : ∀ d j, Measurable (X d j))
    (hX_indep : ∀ d, iIndepFun (X d) (P d))
    (hv₀_indep : ∀ d, IndepFun (vHat₀ d) (fun ω j ↦ X d j ω) (P d))
    (hX_law : ∀ d j, HasLaw (X d j) (multivariateGaussian 0 (spikedCov θ (v₀ d))) (P d))
    {n : ℕ → ℕ} (hn : ∀ᶠ d : ℕ in atTop,
      |(n d : ℝ) - (gammaStar θ δ * (d : ℝ) * Real.log (d : ℝ) + η * (d : ℝ))| ≤ 1)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {G : Ω' → ℝ} (hG : HasLaw G (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun (d : {d : ℕ // 2 ≤ d}) ω ↦
        ojaOverlap δ (v₀ d) (vHat₀ d ω) (fun j ↦ X d j ω) (n d))
      atTop (fun ω' ↦ criticalLimit θ δ η (G ω')) P P' := by
  simpa only [Bool.false_eq_true, ↓reduceIte] using
    variant_critical_signed false hθ hδ hδ2 η hv₀ hvHat₀_meas hvHat₀_law hX_meas hX_indep
      hv₀_indep hX_law hn hG

/-- Signed critical-phase convergence at $n = \lfloor \gamma_* d \log d + \eta d \rfloor$
(`sections/proofs.tex:439-461`): $\rho_n \stackrel{d}{\to} \mathrm{criticalLimit}(\theta, \delta,
\eta, G)$. -/
theorem thm_critical_signed {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ) (hδ2 : δ < 2 * θ ^ 2) (η : ℝ)
    {Ω : {d : ℕ // 2 ≤ d} → Type u} [∀ d, MeasurableSpace (Ω d)]
    {P : ∀ d, Measure (Ω d)} [∀ d, IsProbabilityMeasure (P d)]
    {v₀ : ∀ d : {d : ℕ // 2 ≤ d}, EuclideanSpace ℝ (Fin d)} (hv₀ : ∀ d, ‖v₀ d‖ = 1)
    {vHat₀ : ∀ d : {d : ℕ // 2 ≤ d}, Ω d → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hvHat₀_meas : ∀ d, Measurable (vHat₀ d))
    (hvHat₀_law : ∀ d, HasLaw (vHat₀ d) (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) (P d))
    {X : ∀ d : {d : ℕ // 2 ≤ d}, ℕ → Ω d → EuclideanSpace ℝ (Fin d)}
    (hX_meas : ∀ d j, Measurable (X d j))
    (hX_indep : ∀ d, iIndepFun (X d) (P d))
    (hv₀_indep : ∀ d, IndepFun (vHat₀ d) (fun ω j ↦ X d j ω) (P d))
    (hX_law : ∀ d j, HasLaw (X d j) (multivariateGaussian 0 (spikedCov θ (v₀ d))) (P d))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {G : Ω' → ℝ} (hG : HasLaw G (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun (d : {d : ℕ // 2 ≤ d}) ω ↦
        ojaOverlap δ (v₀ d) (vHat₀ d ω) (fun j ↦ X d j ω) (criticalIndex θ δ η d))
      atTop (fun ω' ↦ criticalLimit θ δ η (G ω')) P P' :=
  thm_critical_signed_of_abs_sub_le hθ hδ hδ2 η hv₀ hvHat₀_meas hvHat₀_law hX_meas hX_indep
    hv₀_indep hX_law (tendsto_criticalIndex_abs_sub_le hδ hδ2 η) hG

/-- Formalization of `thm:critical` (`sections/main_results.tex:115-120`): at
$n = \lfloor \gamma_* d \log d + \eta d \rfloor$ ($\eta \in \mathbb{R}$),
$|\rho_n| \stackrel{d}{\to} \rho_* \exp(\alpha\eta) |G| /
\sqrt{\rho_*^4 + \exp(2\alpha\eta) G^2}$ where $G \sim \mathcal{N}(0, 1)$. -/
theorem thm_critical {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ) (hδ2 : δ < 2 * θ ^ 2) (η : ℝ)
    {Ω : {d : ℕ // 2 ≤ d} → Type u} [∀ d, MeasurableSpace (Ω d)]
    {P : ∀ d, Measure (Ω d)} [∀ d, IsProbabilityMeasure (P d)]
    {v₀ : ∀ d : {d : ℕ // 2 ≤ d}, EuclideanSpace ℝ (Fin d)} (hv₀ : ∀ d, ‖v₀ d‖ = 1)
    {vHat₀ : ∀ d : {d : ℕ // 2 ≤ d}, Ω d → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hvHat₀_meas : ∀ d, Measurable (vHat₀ d))
    (hvHat₀_law : ∀ d, HasLaw (vHat₀ d) (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) (P d))
    {X : ∀ d : {d : ℕ // 2 ≤ d}, ℕ → Ω d → EuclideanSpace ℝ (Fin d)}
    (hX_meas : ∀ d j, Measurable (X d j))
    (hX_indep : ∀ d, iIndepFun (X d) (P d))
    (hv₀_indep : ∀ d, IndepFun (vHat₀ d) (fun ω j ↦ X d j ω) (P d))
    (hX_law : ∀ d j, HasLaw (X d j) (multivariateGaussian 0 (spikedCov θ (v₀ d))) (P d))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {G : Ω' → ℝ} (hG : HasLaw G (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun (d : {d : ℕ // 2 ≤ d}) ω ↦
        |ojaOverlap δ (v₀ d) (vHat₀ d ω) (fun j ↦ X d j ω) (criticalIndex θ δ η d)|)
      atTop
      (fun ω' ↦ rhoStar θ δ * Real.exp (alpha θ δ * η) * |G ω'| /
        Real.sqrt (rhoStar θ δ ^ 4 + Real.exp (2 * alpha θ δ * η) * G ω' ^ 2))
      P P' := by
  have hsigned := thm_critical_signed hθ hδ hδ2 η hv₀ hvHat₀_meas hvHat₀_law hX_meas hX_indep
    hv₀_indep hX_law hG
  refine (hsigned.continuous_comp continuous_abs).congr (fun _ ↦ EventuallyEq.rfl)
    (Eventually.of_forall fun ω' ↦ ?_)
  dsimp only [Function.comp_def]
  rw [criticalLimit_def, abs_div, abs_mul, abs_mul, abs_of_pos (rhoStar_pos hθ hδ hδ2),
    abs_of_pos (Real.exp_pos _), abs_of_nonneg (Real.sqrt_nonneg _)]

/-- Equivalent $\gamma_*$-parameterized critical-phase limit (`sections/intro.tex`,
`sections/empirics.tex:15`): $|\rho_n| \stackrel{d}{\to}
\rho_* |G| \exp(\eta / (2\gamma_*)) / \sqrt{\rho_*^4 + G^2 \exp(\eta / \gamma_*)}$. -/
theorem thm_critical_gammaStar {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ) (hδ2 : δ < 2 * θ ^ 2) (η : ℝ)
    {Ω : {d : ℕ // 2 ≤ d} → Type u} [∀ d, MeasurableSpace (Ω d)]
    {P : ∀ d, Measure (Ω d)} [∀ d, IsProbabilityMeasure (P d)]
    {v₀ : ∀ d : {d : ℕ // 2 ≤ d}, EuclideanSpace ℝ (Fin d)} (hv₀ : ∀ d, ‖v₀ d‖ = 1)
    {vHat₀ : ∀ d : {d : ℕ // 2 ≤ d}, Ω d → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hvHat₀_meas : ∀ d, Measurable (vHat₀ d))
    (hvHat₀_law : ∀ d, HasLaw (vHat₀ d) (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) (P d))
    {X : ∀ d : {d : ℕ // 2 ≤ d}, ℕ → Ω d → EuclideanSpace ℝ (Fin d)}
    (hX_meas : ∀ d j, Measurable (X d j))
    (hX_indep : ∀ d, iIndepFun (X d) (P d))
    (hv₀_indep : ∀ d, IndepFun (vHat₀ d) (fun ω j ↦ X d j ω) (P d))
    (hX_law : ∀ d j, HasLaw (X d j) (multivariateGaussian 0 (spikedCov θ (v₀ d))) (P d))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {G : Ω' → ℝ} (hG : HasLaw G (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun (d : {d : ℕ // 2 ≤ d}) ω ↦
        |ojaOverlap δ (v₀ d) (vHat₀ d ω) (fun j ↦ X d j ω) (criticalIndex θ δ η d)|)
      atTop
      (fun ω' ↦ rhoStar θ δ * |G ω'| * Real.exp (η / (2 * gammaStar θ δ)) /
        Real.sqrt (rhoStar θ δ ^ 4 + G ω' ^ 2 * Real.exp (η / gammaStar θ δ)))
      P P' := by
  have hsigned := thm_critical_signed hθ hδ hδ2 η hv₀ hvHat₀_meas hvHat₀_law hX_meas hX_indep
    hv₀_indep hX_law hG
  exact (hsigned.continuous_comp continuous_abs).congr (fun _ ↦ EventuallyEq.rfl)
    (Eventually.of_forall fun ω' ↦ abs_criticalLimit_eq_gammaStar hθ hδ hδ2 η (G ω'))

/-- Signed critical-phase convergence for spherical Oja's algorithm under general schedules
$|n_d - (\gamma_* d \log d + \eta d)| \le 1$. -/
theorem spherical_critical_signed_of_abs_sub_le {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ)
    (hδ2 : δ < 2 * θ ^ 2) (η : ℝ)
    {Ω : {d : ℕ // 2 ≤ d} → Type u} [∀ d, MeasurableSpace (Ω d)]
    {P : ∀ d, Measure (Ω d)} [∀ d, IsProbabilityMeasure (P d)]
    {v₀ : ∀ d : {d : ℕ // 2 ≤ d}, EuclideanSpace ℝ (Fin d)} (hv₀ : ∀ d, ‖v₀ d‖ = 1)
    {vHat₀ : ∀ d : {d : ℕ // 2 ≤ d}, Ω d → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hvHat₀_meas : ∀ d, Measurable (vHat₀ d))
    (hvHat₀_law : ∀ d, HasLaw (vHat₀ d) (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) (P d))
    {X : ∀ d : {d : ℕ // 2 ≤ d}, ℕ → Ω d → EuclideanSpace ℝ (Fin d)}
    (hX_meas : ∀ d j, Measurable (X d j))
    (hX_indep : ∀ d, iIndepFun (X d) (P d))
    (hv₀_indep : ∀ d, IndepFun (vHat₀ d) (fun ω j ↦ X d j ω) (P d))
    (hX_law : ∀ d j, HasLaw (X d j) (multivariateGaussian 0 (spikedCov θ (v₀ d))) (P d))
    {n : ℕ → ℕ} (hn : ∀ᶠ d : ℕ in atTop,
      |(n d : ℝ) - (gammaStar θ δ * (d : ℝ) * Real.log (d : ℝ) + η * (d : ℝ))| ≤ 1)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {G : Ω' → ℝ} (hG : HasLaw G (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun (d : {d : ℕ // 2 ≤ d}) ω ↦
        sphericalOjaOverlap δ (v₀ d) (vHat₀ d ω) (fun j ↦ X d j ω) (n d))
      atTop (fun ω' ↦ criticalLimit θ δ η (G ω')) P P' := by
  simpa only [↓reduceIte] using
    variant_critical_signed true hθ hδ hδ2 η hv₀ hvHat₀_meas hvHat₀_law hX_meas hX_indep
      hv₀_indep hX_law hn hG

/-- Signed critical-phase convergence for spherical Oja's algorithm at
$n = \lfloor \gamma_* d \log d + \eta d \rfloor$. -/
theorem spherical_critical_signed {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ) (hδ2 : δ < 2 * θ ^ 2)
    (η : ℝ) {Ω : {d : ℕ // 2 ≤ d} → Type u} [∀ d, MeasurableSpace (Ω d)]
    {P : ∀ d, Measure (Ω d)} [∀ d, IsProbabilityMeasure (P d)]
    {v₀ : ∀ d : {d : ℕ // 2 ≤ d}, EuclideanSpace ℝ (Fin d)} (hv₀ : ∀ d, ‖v₀ d‖ = 1)
    {vHat₀ : ∀ d : {d : ℕ // 2 ≤ d}, Ω d → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hvHat₀_meas : ∀ d, Measurable (vHat₀ d))
    (hvHat₀_law : ∀ d, HasLaw (vHat₀ d) (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) (P d))
    {X : ∀ d : {d : ℕ // 2 ≤ d}, ℕ → Ω d → EuclideanSpace ℝ (Fin d)}
    (hX_meas : ∀ d j, Measurable (X d j))
    (hX_indep : ∀ d, iIndepFun (X d) (P d))
    (hv₀_indep : ∀ d, IndepFun (vHat₀ d) (fun ω j ↦ X d j ω) (P d))
    (hX_law : ∀ d j, HasLaw (X d j) (multivariateGaussian 0 (spikedCov θ (v₀ d))) (P d))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {G : Ω' → ℝ} (hG : HasLaw G (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun (d : {d : ℕ // 2 ≤ d}) ω ↦
        sphericalOjaOverlap δ (v₀ d) (vHat₀ d ω) (fun j ↦ X d j ω) (criticalIndex θ δ η d))
      atTop (fun ω' ↦ criticalLimit θ δ η (G ω')) P P' :=
  spherical_critical_signed_of_abs_sub_le hθ hδ hδ2 η hv₀ hvHat₀_meas hvHat₀_law hX_meas hX_indep
    hv₀_indep hX_law (tendsto_criticalIndex_abs_sub_le hδ hδ2 η) hG

/-- Critical-phase absolute overlap convergence for spherical Oja's algorithm ($\alpha$-form):
$|\rho_n^{\mathrm{sph}}| \stackrel{d}{\to} \rho_* \exp(\alpha\eta) |G| /
\sqrt{\rho_*^4 + \exp(2\alpha\eta) G^2}$. -/
theorem spherical_critical {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ) (hδ2 : δ < 2 * θ ^ 2) (η : ℝ)
    {Ω : {d : ℕ // 2 ≤ d} → Type u} [∀ d, MeasurableSpace (Ω d)]
    {P : ∀ d, Measure (Ω d)} [∀ d, IsProbabilityMeasure (P d)]
    {v₀ : ∀ d : {d : ℕ // 2 ≤ d}, EuclideanSpace ℝ (Fin d)} (hv₀ : ∀ d, ‖v₀ d‖ = 1)
    {vHat₀ : ∀ d : {d : ℕ // 2 ≤ d}, Ω d → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hvHat₀_meas : ∀ d, Measurable (vHat₀ d))
    (hvHat₀_law : ∀ d, HasLaw (vHat₀ d) (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) (P d))
    {X : ∀ d : {d : ℕ // 2 ≤ d}, ℕ → Ω d → EuclideanSpace ℝ (Fin d)}
    (hX_meas : ∀ d j, Measurable (X d j))
    (hX_indep : ∀ d, iIndepFun (X d) (P d))
    (hv₀_indep : ∀ d, IndepFun (vHat₀ d) (fun ω j ↦ X d j ω) (P d))
    (hX_law : ∀ d j, HasLaw (X d j) (multivariateGaussian 0 (spikedCov θ (v₀ d))) (P d))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {G : Ω' → ℝ} (hG : HasLaw G (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun (d : {d : ℕ // 2 ≤ d}) ω ↦
        |sphericalOjaOverlap δ (v₀ d) (vHat₀ d ω) (fun j ↦ X d j ω) (criticalIndex θ δ η d)|)
      atTop
      (fun ω' ↦ rhoStar θ δ * Real.exp (alpha θ δ * η) * |G ω'| /
        Real.sqrt (rhoStar θ δ ^ 4 + Real.exp (2 * alpha θ δ * η) * G ω' ^ 2))
      P P' := by
  have hsigned := spherical_critical_signed hθ hδ hδ2 η hv₀ hvHat₀_meas hvHat₀_law hX_meas
    hX_indep hv₀_indep hX_law hG
  refine (hsigned.continuous_comp continuous_abs).congr (fun _ ↦ EventuallyEq.rfl)
    (Eventually.of_forall fun ω' ↦ ?_)
  dsimp only [Function.comp_def]
  rw [criticalLimit_def, abs_div, abs_mul, abs_mul, abs_of_pos (rhoStar_pos hθ hδ hδ2),
    abs_of_pos (Real.exp_pos _), abs_of_nonneg (Real.sqrt_nonneg _)]

/-- Critical-phase clause of `thm:BAGJ` (`sections/BAGJ.tex:46-48`): at
$n = \lfloor \gamma_* d \log d + \eta d \rfloor$,
$|\langle \hat v_n^{\mathrm{sph}}, v_0 \rangle| \stackrel{d}{\to}
\rho_* |G| \exp(\eta / (2\gamma_*)) / \sqrt{\rho_*^4 + G^2 \exp(\eta / \gamma_*)}$. -/
theorem spherical_critical_gammaStar {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ) (hδ2 : δ < 2 * θ ^ 2)
    (η : ℝ) {Ω : {d : ℕ // 2 ≤ d} → Type u} [∀ d, MeasurableSpace (Ω d)]
    {P : ∀ d, Measure (Ω d)} [∀ d, IsProbabilityMeasure (P d)]
    {v₀ : ∀ d : {d : ℕ // 2 ≤ d}, EuclideanSpace ℝ (Fin d)} (hv₀ : ∀ d, ‖v₀ d‖ = 1)
    {vHat₀ : ∀ d : {d : ℕ // 2 ≤ d}, Ω d → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hvHat₀_meas : ∀ d, Measurable (vHat₀ d))
    (hvHat₀_law : ∀ d, HasLaw (vHat₀ d) (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) (P d))
    {X : ∀ d : {d : ℕ // 2 ≤ d}, ℕ → Ω d → EuclideanSpace ℝ (Fin d)}
    (hX_meas : ∀ d j, Measurable (X d j))
    (hX_indep : ∀ d, iIndepFun (X d) (P d))
    (hv₀_indep : ∀ d, IndepFun (vHat₀ d) (fun ω j ↦ X d j ω) (P d))
    (hX_law : ∀ d j, HasLaw (X d j) (multivariateGaussian 0 (spikedCov θ (v₀ d))) (P d))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {G : Ω' → ℝ} (hG : HasLaw G (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun (d : {d : ℕ // 2 ≤ d}) ω ↦
        |sphericalOjaOverlap δ (v₀ d) (vHat₀ d ω) (fun j ↦ X d j ω) (criticalIndex θ δ η d)|)
      atTop
      (fun ω' ↦ rhoStar θ δ * |G ω'| * Real.exp (η / (2 * gammaStar θ δ)) /
        Real.sqrt (rhoStar θ δ ^ 4 + G ω' ^ 2 * Real.exp (η / gammaStar θ δ)))
      P P' := by
  have hsigned := spherical_critical_signed hθ hδ hδ2 η hv₀ hvHat₀_meas hvHat₀_law hX_meas
    hX_indep hv₀_indep hX_law hG
  exact (hsigned.continuous_comp continuous_abs).congr (fun _ ↦ EventuallyEq.rfl)
    (Eventually.of_forall fun ω' ↦ abs_criticalLimit_eq_gammaStar hθ hδ hδ2 η (G ω'))

/-! ### 4. Section 4 QQ-Plot Normalizing Transformation (`sections/empirics.tex:23-28`) -/

private lemma continuousOn_criticalTransform {r : ℝ} :
    ContinuousOn (fun x : ℝ ↦ criticalTransform x r) (Set.Ioo (-r) r) := by
  simp_rw [criticalTransform_def]
  refine ContinuousOn.div (by fun_prop) (ContinuousOn.sqrt (by fun_prop)) fun x hx ↦ ?_
  have hx1 : -r < x := hx.1
  have hx2 : x < r := hx.2
  exact (Real.sqrt_pos.mpr (by nlinarith)).ne'

private lemma measurable_criticalTransform (r : ℝ) :
    Measurable fun x : ℝ ↦ criticalTransform x r := by
  simp_rw [criticalTransform_def]
  fun_prop

/-- Formalization of the signed Section 4 transformation limit (`sections/empirics.tex:23-28`):
at $n_* = \lfloor \gamma_* d \log d \rfloor$, $T(\rho_{n_*}, \rho_*) \stackrel{d}{\to} G$
for $G \sim \mathcal{N}(0, 1)$. -/
theorem tendstoInDistribution_criticalTransform {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ)
    (hδ2 : δ < 2 * θ ^ 2) {Ω : {d : ℕ // 2 ≤ d} → Type u} [∀ d, MeasurableSpace (Ω d)]
    {P : ∀ d, Measure (Ω d)} [∀ d, IsProbabilityMeasure (P d)]
    {v₀ : ∀ d : {d : ℕ // 2 ≤ d}, EuclideanSpace ℝ (Fin d)} (hv₀ : ∀ d, ‖v₀ d‖ = 1)
    {vHat₀ : ∀ d : {d : ℕ // 2 ≤ d}, Ω d → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hvHat₀_meas : ∀ d, Measurable (vHat₀ d))
    (hvHat₀_law : ∀ d, HasLaw (vHat₀ d) (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) (P d))
    {X : ∀ d : {d : ℕ // 2 ≤ d}, ℕ → Ω d → EuclideanSpace ℝ (Fin d)}
    (hX_meas : ∀ d j, Measurable (X d j))
    (hX_indep : ∀ d, iIndepFun (X d) (P d))
    (hv₀_indep : ∀ d, IndepFun (vHat₀ d) (fun ω j ↦ X d j ω) (P d))
    (hX_law : ∀ d j, HasLaw (X d j) (multivariateGaussian 0 (spikedCov θ (v₀ d))) (P d))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {G : Ω' → ℝ} (hG : HasLaw G (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun (d : {d : ℕ // 2 ≤ d}) ω ↦
        criticalTransform
          (ojaOverlap δ (v₀ d) (vHat₀ d ω) (fun j ↦ X d j ω) (criticalIndex θ δ 0 d))
          (rhoStar θ δ))
      atTop G P P' := by
  have hsigned := thm_critical_signed hθ hδ hδ2 0 hv₀ hvHat₀_meas hvHat₀_law hX_meas hX_indep
    hv₀_indep hX_law hG
  have hcomp := tendstoInDistribution_continuousOn_open_comp isOpen_Ioo
    (measurable_criticalTransform (rhoStar θ δ)) continuousOn_criticalTransform
    (Eventually.of_forall fun ω' ↦ abs_lt.mp (abs_criticalLimit_zero_lt_rhoStar hθ hδ hδ2 (G ω')))
    hsigned
  exact hcomp.congr (fun _ ↦ EventuallyEq.rfl)
    (Eventually.of_forall fun ω' ↦ criticalTransform_criticalLimit_zero hθ hδ hδ2 (G ω'))

/-- Formalization of the unsigned Section 4 transformation limit (`sections/empirics.tex:27`):
at $n_* = \lfloor \gamma_* d \log d \rfloor$, $|T(\rho_{n_*}, \rho_*)| \stackrel{d}{\to} |G|$
for $G \sim \mathcal{N}(0, 1)$. -/
theorem tendstoInDistribution_abs_criticalTransform {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ)
    (hδ2 : δ < 2 * θ ^ 2) {Ω : {d : ℕ // 2 ≤ d} → Type u} [∀ d, MeasurableSpace (Ω d)]
    {P : ∀ d, Measure (Ω d)} [∀ d, IsProbabilityMeasure (P d)]
    {v₀ : ∀ d : {d : ℕ // 2 ≤ d}, EuclideanSpace ℝ (Fin d)} (hv₀ : ∀ d, ‖v₀ d‖ = 1)
    {vHat₀ : ∀ d : {d : ℕ // 2 ≤ d}, Ω d → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hvHat₀_meas : ∀ d, Measurable (vHat₀ d))
    (hvHat₀_law : ∀ d, HasLaw (vHat₀ d) (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) (P d))
    {X : ∀ d : {d : ℕ // 2 ≤ d}, ℕ → Ω d → EuclideanSpace ℝ (Fin d)}
    (hX_meas : ∀ d j, Measurable (X d j))
    (hX_indep : ∀ d, iIndepFun (X d) (P d))
    (hv₀_indep : ∀ d, IndepFun (vHat₀ d) (fun ω j ↦ X d j ω) (P d))
    (hX_law : ∀ d j, HasLaw (X d j) (multivariateGaussian 0 (spikedCov θ (v₀ d))) (P d))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {G : Ω' → ℝ} (hG : HasLaw G (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun (d : {d : ℕ // 2 ≤ d}) ω ↦
        |criticalTransform
          (ojaOverlap δ (v₀ d) (vHat₀ d ω) (fun j ↦ X d j ω) (criticalIndex θ δ 0 d))
          (rhoStar θ δ)|)
      atTop (fun ω' ↦ |G ω'|) P P' :=
  (tendstoInDistribution_criticalTransform hθ hδ hδ2 hv₀ hvHat₀_meas hvHat₀_law hX_meas hX_indep
    hv₀_indep hX_law hG).continuous_comp continuous_abs

/-- Spherical Oja counterpart of the Section 4 signed QQ-plot transformation limit
(`sections/BAGJ.tex:55`): $T(\rho_{n_*}^{\mathrm{sph}}, \rho_*) \stackrel{d}{\to} G$. -/
theorem spherical_tendstoInDistribution_criticalTransform {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ)
    (hδ2 : δ < 2 * θ ^ 2) {Ω : {d : ℕ // 2 ≤ d} → Type u} [∀ d, MeasurableSpace (Ω d)]
    {P : ∀ d, Measure (Ω d)} [∀ d, IsProbabilityMeasure (P d)]
    {v₀ : ∀ d : {d : ℕ // 2 ≤ d}, EuclideanSpace ℝ (Fin d)} (hv₀ : ∀ d, ‖v₀ d‖ = 1)
    {vHat₀ : ∀ d : {d : ℕ // 2 ≤ d}, Ω d → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hvHat₀_meas : ∀ d, Measurable (vHat₀ d))
    (hvHat₀_law : ∀ d, HasLaw (vHat₀ d) (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) (P d))
    {X : ∀ d : {d : ℕ // 2 ≤ d}, ℕ → Ω d → EuclideanSpace ℝ (Fin d)}
    (hX_meas : ∀ d j, Measurable (X d j))
    (hX_indep : ∀ d, iIndepFun (X d) (P d))
    (hv₀_indep : ∀ d, IndepFun (vHat₀ d) (fun ω j ↦ X d j ω) (P d))
    (hX_law : ∀ d j, HasLaw (X d j) (multivariateGaussian 0 (spikedCov θ (v₀ d))) (P d))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {G : Ω' → ℝ} (hG : HasLaw G (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun (d : {d : ℕ // 2 ≤ d}) ω ↦
        criticalTransform
          (sphericalOjaOverlap δ (v₀ d) (vHat₀ d ω) (fun j ↦ X d j ω) (criticalIndex θ δ 0 d))
          (rhoStar θ δ))
      atTop G P P' := by
  have hsigned := spherical_critical_signed hθ hδ hδ2 0 hv₀ hvHat₀_meas hvHat₀_law hX_meas
    hX_indep hv₀_indep hX_law hG
  have hcomp := tendstoInDistribution_continuousOn_open_comp isOpen_Ioo
    (measurable_criticalTransform (rhoStar θ δ)) continuousOn_criticalTransform
    (Eventually.of_forall fun ω' ↦ abs_lt.mp (abs_criticalLimit_zero_lt_rhoStar hθ hδ hδ2 (G ω')))
    hsigned
  exact hcomp.congr (fun _ ↦ EventuallyEq.rfl)
    (Eventually.of_forall fun ω' ↦ criticalTransform_criticalLimit_zero hθ hδ hδ2 (G ω'))

/-- Spherical Oja counterpart of the unsigned Section 4 transformation limit
(`sections/BAGJ.tex:55`): $|T(\rho_{n_*}^{\mathrm{sph}}, \rho_*)| \stackrel{d}{\to} |G|$. -/
theorem spherical_tendstoInDistribution_abs_criticalTransform {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ)
    (hδ2 : δ < 2 * θ ^ 2) {Ω : {d : ℕ // 2 ≤ d} → Type u} [∀ d, MeasurableSpace (Ω d)]
    {P : ∀ d, Measure (Ω d)} [∀ d, IsProbabilityMeasure (P d)]
    {v₀ : ∀ d : {d : ℕ // 2 ≤ d}, EuclideanSpace ℝ (Fin d)} (hv₀ : ∀ d, ‖v₀ d‖ = 1)
    {vHat₀ : ∀ d : {d : ℕ // 2 ≤ d}, Ω d → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hvHat₀_meas : ∀ d, Measurable (vHat₀ d))
    (hvHat₀_law : ∀ d, HasLaw (vHat₀ d) (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) (P d))
    {X : ∀ d : {d : ℕ // 2 ≤ d}, ℕ → Ω d → EuclideanSpace ℝ (Fin d)}
    (hX_meas : ∀ d j, Measurable (X d j))
    (hX_indep : ∀ d, iIndepFun (X d) (P d))
    (hv₀_indep : ∀ d, IndepFun (vHat₀ d) (fun ω j ↦ X d j ω) (P d))
    (hX_law : ∀ d j, HasLaw (X d j) (multivariateGaussian 0 (spikedCov θ (v₀ d))) (P d))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {G : Ω' → ℝ} (hG : HasLaw G (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun (d : {d : ℕ // 2 ≤ d}) ω ↦
        |criticalTransform
          (sphericalOjaOverlap δ (v₀ d) (vHat₀ d ω) (fun j ↦ X d j ω) (criticalIndex θ δ 0 d))
          (rhoStar θ δ)|)
      atTop (fun ω' ↦ |G ω'|) P P' :=
  (spherical_tendstoInDistribution_criticalTransform hθ hδ hδ2 hv₀ hvHat₀_meas hvHat₀_law hX_meas
    hX_indep hv₀_indep hX_law hG).continuous_comp continuous_abs

end Papers.arxiv_2607_23914
