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

public import Papers.arxiv_2604_22055.ReplicaExchangeMinorization

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Kernel.Composition.Power

/-!
# Cold-Invariance Two-Step Minorization for Replica-Exchange (`arXiv:2604.22055v1`)

Proves fixed-`ε` and `ε`-uniform full-manifold tube pushforward lower bounds for `tubularProj`
against `manifoldTargetMeasure V ξ`, and derives the core two-step local and global minorization
factorizations `Q ∘ R ∘ Q` assuming only `[IsMarkovKernel P_cold]` and
`P_cold.Invariant (manifoldTargetMeasure V ξ)`—removing any component-wise Doeblin minorization
hypothesis (`ColdSamplerAssumptions`) from Theorems 4.4 and 4.5.

## Main declarations

- `Papers.arxiv_2604_22055.total_tube_proj_pushforward_of_fixed`: fixed-`ε` full-manifold tube
  pushforward lower bound and exact exchange acceptance bound.
- `Papers.arxiv_2604_22055.total_tube_proj_pushforward_of_uniform`: `ε`-uniform `√ε`-scaled
  full-manifold tube pushforward lower bound and Gram/exact exchange bounds.
- `Papers.arxiv_2604_22055.two_step_indep_minorized_of_invariant_on`,
  `Papers.arxiv_2604_22055.two_step_indep_minorized_of_invariant`,
  `Papers.arxiv_2604_22055.two_step_replicaExchange_local_minorized_of_invariant`: two-step global
  and local small-set minorizations assuming only `P_cold.Invariant (manifoldTargetMeasure V ξ)`.

## Source correspondence

- `Journal_of_Computational_and_Graphical_Statistics_template.tex`
  (`arXiv:2604.22055v1`), Assumption 4.1 and Theorems 4.4–4.5.
-/

public section

namespace Papers.arxiv_2604_22055

open Filter Function MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace

section InvariantTwoStepMinorization

variable {n m : ℕ}

private lemma measurable_ind1_inv {α : Type*} [MeasurableSpace α] {S : Set α}
    (hS : MeasurableSet S) : Measurable (fun x : α ↦ S.indicator (1 : α → ℝ≥0∞) x) :=
  measurable_one.indicator hS

private lemma measurable_extend_subtype_zero {α : Type*} [MeasurableSpace α] {S : Set α}
    (hS : MeasurableSet S) {g : ↥S → ℝ≥0∞} (hg : Measurable g) :
    Measurable (Function.extend (Subtype.val : ↥S → α) g 0) := by
  classical
  intro s hs
  let f : α → ℝ≥0∞ := Function.extend (Subtype.val : ↥S → α) g 0
  have hf_mem : ∀ {q : α} (hq : q ∈ S), f q = g ⟨q, hq⟩ := fun {_} hq ↦
    Subtype.val_injective.extend_apply g 0 ⟨_, hq⟩
  have hf_not : ∀ {q : α}, q ∉ S → f q = 0 := fun {q} hq ↦
    Function.extend_apply' g (0 : α → ℝ≥0∞) q (fun ⟨⟨y, hy⟩, hyq⟩ ↦ hq (hyq ▸ hy))
  have himg : MeasurableSet (Subtype.val '' (g ⁻¹' s)) :=
    (MeasurableEmbedding.subtype_coe hS).measurableSet_image.mpr (hg hs)
  by_cases h0 : (0 : ℝ≥0∞) ∈ s
  · have hpre : f ⁻¹' s = (Subtype.val '' (g ⁻¹' s)) ∪ Sᶜ := by
      ext q; constructor
      · intro hq; by_cases hqS : q ∈ S
        · exact Or.inl ⟨⟨q, hqS⟩, by simpa [hf_mem hqS] using hq, rfl⟩
        · exact Or.inr hqS
      · rintro (⟨⟨q, hqS⟩, hqs, rfl⟩ | hqS)
        · simpa [hf_mem hqS] using hqs
        · simpa [hf_not hqS] using h0
    rw [hpre]; exact himg.union hS.compl
  · have hpre : f ⁻¹' s = Subtype.val '' (g ⁻¹' s) := by
      ext q; constructor
      · intro hq; by_cases hqS : q ∈ S
        · exact ⟨⟨q, hqS⟩, by simpa [hf_mem hqS] using hq, rfl⟩
        · exfalso; apply h0; simpa [hf_not hqS] using hq
      · rintro ⟨⟨q, hqS⟩, hqs, rfl⟩; simpa [hf_mem hqS] using hqs
    rw [hpre]; exact himg

private lemma prob_measures_of_compact
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hM_comp : IsCompact (implicitManifold ξ)) (hV : PotentialAssumptions V)
    {ε : ℝ} (hε : 0 < ε) :
    IsProbabilityMeasure (manifoldTargetMeasure V ξ) ∧
      IsProbabilityMeasure (relaxedMeasure V ξ ε) ∧
      IsProbabilityMeasure (jointTargetMeasure V ξ ε) :=
  ⟨isProbabilityMeasure_manifoldTargetMeasure_of_isCompact hξ hM hM_comp hV.smooth.continuous,
    isProbabilityMeasure_relaxedMeasure hV hξ.smooth.continuous hε,
    isProbabilityMeasure_jointTargetMeasure_of_isCompact hξ hM hM_comp hV hε⟩

private lemma compact_tube_ambient_bounds
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hM_comp : IsCompact (implicitManifold ξ)) (hV : PotentialAssumptions V)
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ R_M B_grad V_max V_min Ξ_max L_ξ : ℝ,
      1 ≤ R_M ∧ 0 < B_grad ∧ 0 ≤ L_ξ ∧
      (∀ q ∈ implicitManifold ξ, ‖q‖ ≤ R_M ∧ ‖normalGrad ξ q‖ ≤ B_grad) ∧
      (∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
        ‖normalGrad ξ q v‖ < τ → normalBundleInv ξ (q, v) ∈ closedBall 0 (R_M + τ)) ∧
      (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (R_M + τ),
        V x ≤ V_max ∧ V_min ≤ V x ∧ ‖ξ x‖ ^ 2 ≤ Ξ_max ∧ ‖fderiv ℝ ξ x‖ ≤ L_ξ) := by
  obtain ⟨q_max, _, hq_max_norm⟩ := hM_comp.exists_isMaxOn hM continuous_norm.continuousOn
  obtain ⟨q_ng, _, hq_ng⟩ := hM_comp.exists_isMaxOn hM
    (continuous_normalGrad hξ.smooth).norm.continuousOn
  let R_M := max ‖q_max‖ 1
  let B_grad := max ‖normalGrad ξ q_ng‖ 1
  have hR_M : 1 ≤ R_M := le_max_right _ _
  have hB_grad : 0 < B_grad := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let K_ball : Set (EuclideanSpace ℝ (Fin n)) := closedBall 0 (R_M + τ)
  have hK_ne : K_ball.Nonempty := ⟨0, by simp only [K_ball, mem_closedBall, dist_self]; linarith⟩
  have hK_comp : IsCompact K_ball := isCompact_closedBall 0 (R_M + τ)
  obtain ⟨x_Vmax, _, hx_Vmax⟩ := hK_comp.exists_isMaxOn hK_ne hV.smooth.continuous.continuousOn
  obtain ⟨x_Vmin, _, hx_Vmin⟩ := hK_comp.exists_isMinOn hK_ne hV.smooth.continuous.continuousOn
  obtain ⟨x_ξmax, _, hx_ξmax⟩ := hK_comp.exists_isMaxOn hK_ne
    (hξ.smooth.continuous.norm.pow 2).continuousOn
  obtain ⟨x_Lξ, _, hx_Lξ⟩ := hK_comp.exists_isMaxOn hK_ne
    (hξ.smooth.continuous_fderiv (by simp)).norm.continuousOn
  refine ⟨R_M, B_grad, V x_Vmax, V x_Vmin, ‖ξ x_ξmax‖ ^ 2, ‖fderiv ℝ ξ x_Lξ‖,
    hR_M, hB_grad, norm_nonneg _,
    fun q hq ↦ ⟨(hq_max_norm hq).trans (le_max_left _ _), (hq_ng hq).trans (le_max_left _ _)⟩,
    fun q hq v hv ↦ ?_, fun x hx ↦ ⟨hx_Vmax hx, hx_Vmin hx, hx_ξmax hx, hx_Lξ hx⟩⟩
  simp only [mem_closedBall, dist_zero_right, normalBundleInv_def]
  calc ‖q + normalGrad ξ q v‖ ≤ ‖q‖ + ‖normalGrad ξ q v‖ := norm_add_le _ _
    _ ≤ R_M + τ := add_le_add ((hq_max_norm hq).trans (le_max_left _ _)) hv.le

private lemma tube_proj_pushforward_of_bounds
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hM_comp : IsCompact (implicitManifold ξ)) (hV : PotentialAssumptions V)
    {ε : ℝ} (hε : 0 < ε) {τ : ℝ} (hτ : 0 < τ)
    (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ))
    (hjac : ∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
      ‖normalGrad ξ q v‖ < τ → 0 < tubularJac ξ q v)
    {r : ℝ} (hr : 0 < r)
    (hng : ∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
      ‖v‖ ≤ r → ‖normalGrad ξ q v‖ < τ)
    {c_Jd c_Z V_min : ℝ} (hc_Jd : 0 < c_Jd) (hc_Z : 0 < c_Z)
    (hZ_le : relaxedNormalizer V ξ ε ≤ c_Z)
    (hV_min : ∀ q ∈ implicitManifold ξ, V_min ≤ V q)
    (h_pt : ∀ q ∈ implicitManifold ξ, ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin m)) r,
      c_Jd ≤ tubularJac ξ q v *
        Real.exp (-V (normalBundleInv ξ (q, v)) - ‖ξ (normalBundleInv ξ (q, v))‖ ^ 2 / ε)) :
    let T_M := normalBundleInv ξ ''
      {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) |
        p.1 ∈ implicitManifold ξ ∧ ‖p.2‖ ≤ r}
    let Z_T := (∫⁻ q, targetWeight V q ∂surfaceMeasure n m (implicitManifold ξ)).toReal
    let c_ball := (volume : Measure (EuclideanSpace ℝ (Fin m))).real (closedBall 0 r)
    let c_q := (c_Jd * c_ball * Real.exp V_min * Z_T) / c_Z
    0 < c_q ∧ MeasurableSet T_M ∧
      T_M ⊆ tubularDomain (implicitManifold ξ) τ ∧
      (∀ x ∈ T_M, tubularProj ξ x ∈ implicitManifold ξ ∧ ‖tubularNormalCoord ξ x‖ ≤ r) ∧
      ∀ (f : ↥(implicitManifold ξ) → ℝ≥0∞), Measurable f →
        ENNReal.ofReal c_q * ∫⁻ q, f q ∂(manifoldTargetMeasure V ξ) ≤
          ∫⁻ x in T_M, Function.extend Subtype.val f 0 (tubularProj ξ x)
            ∂(relaxedMeasure V ξ ε) := by
  intro T_M Z_T c_ball c_q
  have hM_meas := (isClosed_implicitManifold hξ.smooth.continuous).measurableSet
  let μ_S := surfaceMeasure n m (implicitManifold ξ)
  have : IsProbabilityMeasure (targetMeasure V ξ) :=
    isProbabilityMeasure_targetMeasure hξ hM hM_comp hV.smooth.continuous
  have htw_eq : targetWeight V = fun q ↦ ENNReal.ofReal (Real.exp (-V q)) :=
    funext (targetWeight_def V)
  have htw_meas : Measurable (targetWeight V) := by
    rw [htw_eq]
    exact ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp hV.smooth.continuous.neg.measurable)
  have hZT_pos_e : 0 < ∫⁻ q, targetWeight V q ∂μ_S := by
    rw [lintegral_pos_iff_support htw_meas]
    have hsupp : Function.support (targetWeight V) = univ := by
      ext q; simp [(targetWeight_pos V q).ne']
    rw [hsupp]; exact surfaceMeasure_univ_pos hξ hM
  have hZT_lt_top : ∫⁻ q, targetWeight V q ∂μ_S < ⊤ := by
    have : IsFiniteMeasure μ_S := isFiniteMeasure_surfaceMeasure_of_isCompact hξ hM_comp
    have hle : ∀ q ∈ implicitManifold ξ, targetWeight V q ≤ ENNReal.ofReal (Real.exp (-V_min)) :=
      fun q hq ↦ by
        rw [targetWeight_def]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg (hV_min q hq)))
    calc ∫⁻ q, targetWeight V q ∂μ_S
      _ = ∫⁻ q in implicitManifold ξ, targetWeight V q ∂μHE[n - m] := by
          dsimp only [μ_S]; rw [surfaceMeasure_def]
      _ ≤ ∫⁻ _ in implicitManifold ξ, ENNReal.ofReal (Real.exp (-V_min)) ∂μHE[n - m] :=
          setLIntegral_mono' hM_meas hle
      _ = ENNReal.ofReal (Real.exp (-V_min)) * μ_S univ := by
          rw [setLIntegral_const]
          dsimp only [μ_S]
          rw [surfaceMeasure_def, Measure.restrict_apply MeasurableSet.univ, univ_inter]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (surfaceMeasure_univ_lt_top hξ hM_comp)
  have hZT_pos : 0 < Z_T := ENNReal.toReal_pos hZT_pos_e.ne' hZT_lt_top.ne
  have hc_ball : 0 < c_ball := ENNReal.toReal_pos
    (Metric.measure_closedBall_pos volume (0 : EuclideanSpace ℝ (Fin m)) hr).ne'
    (measure_closedBall_lt_top (μ := volume) (x := (0 : EuclideanSpace ℝ (Fin m))) (r := r)).ne
  obtain ⟨_, hP_cont, hv_cont, _, hleft, hright⟩ :=
    tubular_bijection_of_le_federerReachEdist hξ hM hτ hreach
  have hT_meas : MeasurableSet (tubularDomain (implicitManifold ξ) τ) :=
    measurableSet_tubularDomain _ _
  have hTM_eq : T_M = {x ∈ tubularDomain (implicitManifold ξ) τ |
      tubularProj ξ x ∈ implicitManifold ξ ∧ ‖tubularNormalCoord ξ x‖ ≤ r} := by
    ext x; constructor
    · rintro ⟨⟨q, v⟩, ⟨hq, hv⟩, rfl⟩
      obtain ⟨hnb, hP, hv_eq⟩ := hleft (q, v) hq (hng q hq v hv)
      exact ⟨hnb, by simpa [hP] using hq, by simpa [hv_eq] using hv⟩
    · rintro ⟨hxT, hxM, hxv⟩
      exact ⟨(tubularProj ξ x, tubularNormalCoord ξ x), ⟨hxM, hxv⟩, (hright x hxT).2.2⟩
  have hTM_sub : T_M ⊆ tubularDomain (implicitManifold ξ) τ := by
    rw [hTM_eq]; exact fun _ hx ↦ hx.1
  have hTM_props : ∀ x ∈ T_M, tubularProj ξ x ∈ implicitManifold ξ ∧
      ‖tubularNormalCoord ξ x‖ ≤ r := by
    rw [hTM_eq]; exact fun _ hx ↦ hx.2
  have hTM_meas : MeasurableSet T_M := by
    let T_τ := tubularDomain (implicitManifold ξ) τ
    let g_dom : T_τ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) :=
      T_τ.domRestrict fun x ↦ (tubularProj ξ x, tubularNormalCoord ξ x)
    have himg : T_M = (Subtype.val : T_τ → EuclideanSpace ℝ (Fin n)) ''
        (g_dom ⁻¹' (implicitManifold ξ ×ˢ closedBall 0 r)) := by
      rw [hTM_eq]; ext x; constructor
      · intro hx; refine ⟨⟨x, hx.1⟩, ⟨hx.2.1, ?_⟩, rfl⟩
        simpa [g_dom, mem_closedBall, dist_zero_right] using hx.2.2
      · rintro ⟨⟨y, hyT⟩, ⟨hyM, hyB⟩, rfl⟩
        exact ⟨hyT, hyM, by simpa [g_dom, mem_closedBall, dist_zero_right] using hyB⟩
    rw [himg]
    exact (MeasurableEmbedding.subtype_coe hT_meas).measurableSet_image.mpr
      ((hP_cont.prodMk hv_cont).domRestrict.measurable (hM_meas.prod measurableSet_closedBall))
  refine ⟨by positivity, hTM_meas, hTM_sub, hTM_props, fun f hf ↦ ?_⟩
  let F : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := Function.extend Subtype.val f 0
  have hF_meas : Measurable F := measurable_extend_subtype_zero hM_meas hf
  have hg_proj_meas : Measurable ((tubularDomain (implicitManifold ξ) τ).indicator
      (tubularProj ξ)) := measurable_indicator_of_continuousOn hT_meas hP_cont
  have hFg_meas : Measurable (fun x ↦ F ((tubularDomain (implicitManifold ξ) τ).indicator
      (tubularProj ξ) x)) := hF_meas.comp hg_proj_meas
  have hw_meas := measurable_relaxedWeight ε hV.smooth.continuous hξ.smooth.continuous
  obtain ⟨_, hw_eq⟩ := relaxedNormalizer_lintegral_eq hV hξ.smooth.continuous hε
  have hdis := lintegral_tubularDomain_eq hξ hM hτ hreach hjac
    ((hw_meas.mul hFg_meas).indicator hTM_meas)
  have hRHS_eq : ∫⁻ x in T_M, F (tubularProj ξ x) ∂(relaxedMeasure V ξ ε) =
      (ENNReal.ofReal (relaxedNormalizer V ξ ε))⁻¹ *
        ∫⁻ x in tubularDomain (implicitManifold ξ) τ,
          T_M.indicator (relaxedWeight V ξ ε * fun x ↦
            F ((tubularDomain (implicitManifold ξ) τ).indicator (tubularProj ξ) x)) x
          ∂volume := by
    let g_fn := relaxedWeight V ξ ε * fun x ↦
      F ((tubularDomain (implicitManifold ξ) τ).indicator (tubularProj ξ) x)
    have hcongr : ∫⁻ x in T_M, F (tubularProj ξ x) ∂(relaxedMeasure V ξ ε) =
        ∫⁻ x in T_M, F ((tubularDomain (implicitManifold ξ) τ).indicator
          (tubularProj ξ) x) ∂(relaxedMeasure V ξ ε) :=
      setLIntegral_congr_fun hTM_meas fun x hx ↦ by rw [indicator_of_mem (hTM_sub hx)]
    rw [hcongr, relaxedMeasure_def, normalizedDensityMeasure_def, Measure.restrict_smul,
      lintegral_smul_measure, hw_eq, smul_eq_mul, ← lintegral_indicator hTM_meas,
      lintegral_withDensity_eq_lintegral_mul _ hw_meas (hFg_meas.indicator hTM_meas)]
    congr 1
    calc ∫⁻ x, relaxedWeight V ξ ε x *
          T_M.indicator (fun x ↦
            F ((tubularDomain (implicitManifold ξ) τ).indicator (tubularProj ξ) x)) x ∂volume
      _ = ∫⁻ x, (tubularDomain (implicitManifold ξ) τ).indicator (T_M.indicator g_fn) x
            ∂volume := by
          congr 1; ext x
          by_cases hx : x ∈ T_M
          · simp only [g_fn, Pi.mul_apply, indicator_of_mem hx, indicator_of_mem (hTM_sub hx)]
          · rw [indicator_of_notMem hx, mul_zero]
            by_cases hxT : x ∈ tubularDomain (implicitManifold ξ) τ
            · rw [indicator_of_mem hxT, indicator_of_notMem hx]
            · rw [indicator_of_notMem hxT]
      _ = ∫⁻ x in tubularDomain (implicitManifold ξ) τ, T_M.indicator g_fn x ∂volume :=
          lintegral_indicator hT_meas _
  have hinner_mono : ∀ q ∈ implicitManifold ξ,
      ENNReal.ofReal c_Jd * (volume : Measure (EuclideanSpace ℝ (Fin m))) (closedBall 0 r) * F q ≤
        ∫⁻ v in {v : EuclideanSpace ℝ (Fin m) | ‖normalGrad ξ q v‖ < τ},
          ENNReal.ofReal (tubularJac ξ q v) *
            T_M.indicator (relaxedWeight V ξ ε * fun x ↦
              F ((tubularDomain (implicitManifold ξ) τ).indicator (tubularProj ξ) x))
              (normalBundleInv ξ (q, v)) ∂volume := by
    intro q hq
    have hsub_V : closedBall (0 : EuclideanSpace ℝ (Fin m)) r ⊆ {v | ‖normalGrad ξ q v‖ < τ} :=
      fun v hv ↦ hng q hq v (by simpa [mem_closedBall, dist_zero_right] using hv)
    calc ENNReal.ofReal c_Jd *
          (volume : Measure (EuclideanSpace ℝ (Fin m))) (closedBall 0 r) * F q
      _ = ∫⁻ _ in closedBall (0 : EuclideanSpace ℝ (Fin m)) r,
            ENNReal.ofReal c_Jd * F q ∂volume := by
          rw [setLIntegral_const]; ring
      _ ≤ ∫⁻ v in closedBall (0 : EuclideanSpace ℝ (Fin m)) r,
            ENNReal.ofReal (tubularJac ξ q v) *
              T_M.indicator (relaxedWeight V ξ ε * fun x ↦
                F ((tubularDomain (implicitManifold ξ) τ).indicator (tubularProj ξ) x))
                (normalBundleInv ξ (q, v)) ∂volume := by
          refine setLIntegral_mono' measurableSet_closedBall fun v hv ↦ ?_
          have hv_le : ‖v‖ ≤ r := by simpa [mem_closedBall, dist_zero_right] using hv
          have hnb_mem : normalBundleInv ξ (q, v) ∈ T_M := ⟨(q, v), ⟨hq, hv_le⟩, rfl⟩
          obtain ⟨hnb_T, hP_eq, _⟩ := hleft (q, v) hq (hng q hq v hv_le)
          rw [indicator_of_mem hnb_mem, Pi.mul_apply, indicator_of_mem hnb_T, hP_eq,
            relaxedWeight_def, ← mul_assoc, ← ENNReal.ofReal_mul (tubularJac_nonneg _ _ _)]
          exact mul_le_mul' (ENNReal.ofReal_le_ofReal (h_pt q hq v hv)) le_rfl
      _ ≤ _ := lintegral_mono_set hsub_V
  have houter_lb : ENNReal.ofReal c_Jd *
        (volume : Measure (EuclideanSpace ℝ (Fin m))) (closedBall 0 r) *
        ∫⁻ q in implicitManifold ξ, F q ∂μHE[n - m] ≤
      ∫⁻ x in tubularDomain (implicitManifold ξ) τ,
        T_M.indicator (relaxedWeight V ξ ε * fun x ↦
          F ((tubularDomain (implicitManifold ξ) τ).indicator (tubularProj ξ) x)) x ∂volume := by
    rw [hdis, ← lintegral_const_mul _ hF_meas]
    exact setLIntegral_mono' hM_meas hinner_mono
  have hLHS_ub : ∫⁻ q, f q ∂(manifoldTargetMeasure V ξ) ≤
      (ENNReal.ofReal Z_T)⁻¹ * ENNReal.ofReal (Real.exp (-V_min)) *
        ∫⁻ q in implicitManifold ξ, F q ∂μHE[n - m] := by
    have htf := lintegral_manifoldTargetMeasure (V := V) hξ.smooth.continuous hF_meas
    have hf_eq : ∫⁻ q : ↥(implicitManifold ξ), f q ∂(manifoldTargetMeasure V ξ) =
        ∫⁻ q : ↥(implicitManifold ξ), F q.1 ∂(manifoldTargetMeasure V ξ) := by
      congr 1; ext q; exact (Subtype.val_injective.extend_apply f 0 q).symm
    rw [hf_eq, htf, targetMeasure_def, normalizedDensityMeasure_def, lintegral_smul_measure,
      smul_eq_mul, lintegral_withDensity_eq_lintegral_mul _ htw_meas hF_meas,
      (ENNReal.ofReal_toReal hZT_lt_top.ne).symm, mul_assoc]
    refine mul_le_mul' le_rfl ?_
    rw [surfaceMeasure_def, ← lintegral_const_mul _ hF_meas]
    refine setLIntegral_mono' hM_meas fun q hq ↦ ?_
    rw [Pi.mul_apply, targetWeight_def]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg (hV_min q hq))))
      le_rfl
  have hinv_le : (ENNReal.ofReal c_Z)⁻¹ ≤ (ENNReal.ofReal (relaxedNormalizer V ξ ε))⁻¹ :=
    ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hZ_le)
  have hball_eq : (volume : Measure (EuclideanSpace ℝ (Fin m))) (closedBall 0 r) =
      ENNReal.ofReal c_ball :=
    (ENNReal.ofReal_toReal (measure_closedBall_lt_top (μ := volume)
      (x := (0 : EuclideanSpace ℝ (Fin m))) (r := r)).ne).symm
  have hc_q_eq :
      ENNReal.ofReal c_q * ((ENNReal.ofReal Z_T)⁻¹ * ENNReal.ofReal (Real.exp (-V_min))) =
      (ENNReal.ofReal c_Z)⁻¹ * (ENNReal.ofReal c_Jd *
        (volume : Measure (EuclideanSpace ℝ (Fin m))) (closedBall 0 r)) := by
    rw [hball_eq, ← ENNReal.ofReal_inv_of_pos hZT_pos, ← ENNReal.ofReal_inv_of_pos hc_Z,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; rw [Real.exp_neg]; simp only [c_q]
    have h1 : Real.exp V_min ≠ 0 := (Real.exp_pos _).ne'
    have h2 : Z_T ≠ 0 := hZT_pos.ne'
    have h3 : c_Z ≠ 0 := hc_Z.ne'
    field_simp [h1, h2, h3]
  calc ENNReal.ofReal c_q * ∫⁻ q, f q ∂(manifoldTargetMeasure V ξ)
    _ ≤ ENNReal.ofReal c_q * ((ENNReal.ofReal Z_T)⁻¹ * ENNReal.ofReal (Real.exp (-V_min)) *
          ∫⁻ q in implicitManifold ξ, F q ∂μHE[n - m]) := mul_le_mul' le_rfl hLHS_ub
    _ = (ENNReal.ofReal c_Z)⁻¹ * (ENNReal.ofReal c_Jd *
          (volume : Measure (EuclideanSpace ℝ (Fin m))) (closedBall 0 r) *
          ∫⁻ q in implicitManifold ξ, F q ∂μHE[n - m]) := by
        rw [← mul_assoc, hc_q_eq, mul_assoc]
    _ ≤ (ENNReal.ofReal (relaxedNormalizer V ξ ε))⁻¹ *
          ∫⁻ x in tubularDomain (implicitManifold ξ) τ,
            T_M.indicator (relaxedWeight V ξ ε * fun x ↦
              F ((tubularDomain (implicitManifold ξ) τ).indicator (tubularProj ξ) x)) x
            ∂volume := mul_le_mul' hinv_le houter_lb
    _ = ∫⁻ x in T_M, F (tubularProj ξ x) ∂(relaxedMeasure V ξ ε) := hRHS_eq.symm

/-- Fixed-`ε` full-manifold tube `T_M` with positive relaxed mass, uniform acceptance lower bound,
and `tubularProj` pushforward lower bound against `manifoldTargetMeasure V ξ`. -/
theorem total_tube_proj_pushforward_of_fixed
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hM_comp : IsCompact (implicitManifold ξ)) (hV : PotentialAssumptions V)
    {ε : ℝ} (hε : 0 < ε) {τ : ℝ} (hτ : 0 < τ)
    (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ))
    (hjac : ∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
      ‖normalGrad ξ q v‖ < τ → 0 < tubularJac ξ q v) :
    ∃ (c_q c_α : ℝ) (T_M : Set (EuclideanSpace ℝ (Fin n))),
      0 < c_q ∧ 0 < c_α ∧ c_α ≤ 1 ∧ MeasurableSet T_M ∧
      T_M ⊆ tubularDomain (implicitManifold ξ) τ ∧
      (implicitManifold ξ ×ˢ T_M) ⊆ involutiveTube ξ τ ∧
      0 < relaxedMeasure V ξ ε T_M ∧
      (∀ z : StateSpace ξ, z.2 ∈ T_M → ENNReal.ofReal c_α ≤ exactExchangeAcceptProb V ξ τ ε z) ∧
      (∀ f : ↥(implicitManifold ξ) → ℝ≥0∞, Measurable f →
        ENNReal.ofReal c_q * ∫⁻ q, f q ∂(manifoldTargetMeasure V ξ) ≤
          ∫⁻ x in T_M, Function.extend Subtype.val f 0 (tubularProj ξ x)
            ∂(relaxedMeasure V ξ ε)) := by
  obtain ⟨R_M, B_grad, V_max, V_min, Ξ_max, _, hR_M, hB_grad, _, hq_bd, hnb_mem_K, hball_bd⟩ :=
    compact_tube_ambient_bounds hξ hM hM_comp hV hτ
  let r_fix := τ / (2 * B_grad)
  have hr_fix : 0 < r_fix := div_pos hτ (by positivity)
  have hng_small : ∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
      ‖v‖ ≤ r_fix → ‖normalGrad ξ q v‖ < τ := fun q hq v hv ↦ by
    calc ‖normalGrad ξ q v‖ ≤ ‖normalGrad ξ q‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ B_grad * (τ / (2 * B_grad)) := mul_le_mul (hq_bd q hq).2 hv (norm_nonneg _) hB_grad.le
      _ = τ / 2 := by field_simp [hB_grad.ne']
      _ < τ := half_lt_self hτ
  have ⟨q₀, hq₀⟩ := hM
  let P_ball : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
    implicitManifold ξ ×ˢ closedBall 0 r_fix
  have hP_comp : IsCompact P_ball := hM_comp.prod (isCompact_closedBall 0 r_fix)
  have hP_ne : P_ball.Nonempty := ⟨(q₀, 0), hq₀, mem_closedBall_self hr_fix.le⟩
  have hjac_cont_P : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      tubularJac ξ p.1 p.2) P_ball :=
    (continuousOn_tubularJac hξ).mono (fun _ hp ↦ ⟨hp.1, mem_univ _⟩)
  obtain ⟨p_min, hp_min_mem, hp_min⟩ := hP_comp.exists_isMinOn hP_ne hjac_cont_P
  let c_J_tub := tubularJac ξ p_min.1 p_min.2
  have hc_J_tub : 0 < c_J_tub := hjac p_min.1 hp_min_mem.1 p_min.2
    (hng_small p_min.1 hp_min_mem.1 p_min.2
      (by simpa [mem_closedBall, dist_zero_right] using hp_min_mem.2))
  let T_M := normalBundleInv ξ ''
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) |
      p.1 ∈ implicitManifold ξ ∧ ‖p.2‖ ≤ r_fix}
  have hnb_cont : Continuous (normalBundleInv ξ) := by
    have hev : Continuous fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        normalGrad ξ p.1 p.2 :=
      ((continuous_normalGrad hξ.smooth).comp continuous_fst).clm_apply continuous_snd
    exact (continuous_fst.add hev).congr fun p ↦ (normalBundleInv_def ξ p).symm
  have hTM_eq_im : T_M = normalBundleInv ξ '' P_ball := by
    ext x; simp [T_M, P_ball, mem_closedBall, dist_zero_right]
  have hTM_comp : IsCompact T_M := by rw [hTM_eq_im]; exact hP_comp.image hnb_cont
  have hTM_ne : T_M.Nonempty := by rw [hTM_eq_im]; exact hP_ne.image _
  obtain ⟨_, _, _, _, hleft, hright⟩ :=
    tubular_bijection_of_le_federerReachEdist hξ hM hτ hreach
  have hTM_prod : implicitManifold ξ ×ˢ T_M ⊆ involutiveTube ξ τ := by
    rintro ⟨q, _⟩ ⟨hq, ⟨⟨q', v⟩, ⟨hq', hv⟩, rfl⟩⟩
    obtain ⟨hnb, _, hv_eq⟩ := hleft (q', v) hq' (hng_small q' hq' v hv)
    rw [mem_involutiveTube_iff_norm_normalGrad_lt hξ hM hτ hreach]
    exact ⟨hq, hnb, by simpa [hv_eq] using hng_small q hq v hv⟩
  obtain ⟨z_min, hz_min_mem, hz_min⟩ := (hM_comp.prod hTM_comp).exists_isMinOn
    (hM.prod hTM_ne) ((continuousOn_exactExchangeJac hξ hM hτ hreach hjac).mono hTM_prod)
  let c_J_ex := exactExchangeJac ξ z_min
  have hc_J_ex : 0 < c_J_ex := by
    rcases (mem_involutiveTube_iff_norm_normalGrad_lt hξ hM hτ hreach).mp
      (hTM_prod hz_min_mem) with ⟨hz1, hz2, hng1⟩
    obtain ⟨hqx, hng2, _⟩ := hright z_min.2 hz2
    rw [show c_J_ex = exactExchangeJac ξ z_min from rfl, exactExchangeJac_def]
    exact div_pos (hjac _ hz1 _ hng1) (hjac _ hqx _ hng2)
  let Z_ε := relaxedNormalizer V ξ ε
  have hZ_pos : 0 < Z_ε := relaxedNormalizer_pos hV hξ.smooth.continuous hε
  let c_dens := Real.exp (-V_max - Ξ_max / ε)
  have hc_dens : 0 < c_dens := Real.exp_pos _
  have h_pt : ∀ q ∈ implicitManifold ξ, ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin m)) r_fix,
      c_J_tub * c_dens ≤ tubularJac ξ q v *
        Real.exp (-V (normalBundleInv ξ (q, v)) - ‖ξ (normalBundleInv ξ (q, v))‖ ^ 2 / ε) := by
    intro q hq v hv
    have hv_le : ‖v‖ ≤ r_fix := by simpa [mem_closedBall, dist_zero_right] using hv
    have hnb_K := hnb_mem_K q hq v (hng_small q hq v hv_le)
    have hjac_min : c_J_tub ≤ tubularJac ξ q v := by
      have hmem : (q, v) ∈ P_ball := ⟨hq, hv⟩
      exact hp_min hmem
    have hexp_le : c_dens ≤
        Real.exp (-V (normalBundleInv ξ (q, v)) - ‖ξ (normalBundleInv ξ (q, v))‖ ^ 2 / ε) := by
      refine Real.exp_le_exp.mpr ?_
      have h1 := (hball_bd _ hnb_K).1
      have h2 : ‖ξ (normalBundleInv ξ (q, v))‖ ^ 2 / ε ≤ Ξ_max / ε :=
        div_le_div_of_nonneg_right (hball_bd _ hnb_K).2.2.1 hε.le
      linarith
    exact mul_le_mul hjac_min hexp_le hc_dens.le (tubularJac_nonneg _ _ _)
  have hV_min : ∀ q ∈ implicitManifold ξ, V_min ≤ V q := fun q hq ↦
    (hball_bd q (by simpa [mem_closedBall, dist_zero_right] using
      (hq_bd q hq).1.trans (by linarith))).2.1
  let c_q := (c_J_tub * c_dens *
    (volume : Measure (EuclideanSpace ℝ (Fin m))).real (closedBall 0 r_fix) *
    Real.exp V_min * (∫⁻ q, targetWeight V q ∂surfaceMeasure n m (implicitManifold ξ)).toReal) / Z_ε
  obtain ⟨hc_q, hTM_meas, hTM_sub, hTM_props, hpush⟩ :=
    tube_proj_pushforward_of_bounds hξ hM hM_comp hV hε hτ hreach hjac hr_fix hng_small
      (mul_pos hc_J_tub hc_dens) hZ_pos le_rfl hV_min h_pt
  have : IsProbabilityMeasure (manifoldTargetMeasure V ξ) :=
    isProbabilityMeasure_manifoldTargetMeasure_of_isCompact hξ hM hM_comp hV.smooth.continuous
  have hTM_pos : 0 < relaxedMeasure V ξ ε T_M := by
    have h1 := hpush (fun _ ↦ 1) measurable_const
    simp only [lintegral_one, measure_univ, mul_one] at h1
    have h2 : ∫⁻ x in T_M, Function.extend
          (Subtype.val : ↥(implicitManifold ξ) → EuclideanSpace ℝ (Fin n))
          (fun _ ↦ (1 : ℝ≥0∞)) (0 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
          (tubularProj ξ x) ∂(relaxedMeasure V ξ ε) =
        relaxedMeasure V ξ ε T_M := by
      rw [← setLIntegral_one]
      exact setLIntegral_congr_fun hTM_meas fun x hx ↦
        (Subtype.val_injective :
            Function.Injective (Subtype.val : ↥(implicitManifold ξ) → _)).extend_apply
          (fun _ : ↥(implicitManifold ξ) ↦ (1 : ℝ≥0∞))
          (0 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) ⟨tubularProj ξ x, (hTM_props x hx).1⟩
    exact (ENNReal.ofReal_pos.mpr hc_q).trans_le (h1.trans_eq h2)
  let K_ball : Set (EuclideanSpace ℝ (Fin n)) := closedBall 0 (R_M + τ)
  have hM_mem_K : ∀ q ∈ implicitManifold ξ, q ∈ K_ball := fun q hq ↦ by
    simp only [K_ball, mem_closedBall, dist_zero_right]; exact (hq_bd q hq).1.trans (by linarith)
  let c_rat := Real.exp (-2 * V_max + 2 * V_min - Ξ_max / ε)
  let c_acc' := min c_J_ex c_rat
  let c_α := min 1 (c_acc' * c_acc')
  have hc_acc' : 0 < c_acc' := lt_min hc_J_ex (Real.exp_pos _)
  have hc_α : 0 < c_α := lt_min zero_lt_one (mul_pos hc_acc' hc_acc')
  refine ⟨c_q, c_α, T_M, hc_q, hc_α, min_le_left _ _, hTM_meas, hTM_sub, hTM_prod, hTM_pos,
    fun z hz ↦ ?_, hpush⟩
  have hz_amb : (z.1.1, z.2) ∈ implicitManifold ξ ×ˢ T_M := ⟨z.1.2, hz⟩
  have hzD : z ∈ manifoldInvolutiveTube ξ τ :=
    (mem_manifoldInvolutiveTube_iff).mpr (hTM_prod hz_amb)
  rw [exactExchangeAcceptProb_of_mem hzD]
  have hxT := hTM_sub hz
  obtain ⟨hqx, _, hx_eq⟩ := hright z.2 hxT
  have hxv_le : ‖tubularNormalCoord ξ z.2‖ ≤ r_fix := (hTM_props z.2 hz).2
  let v' := tubularNormalCoord ξ z.2
  let x' := normalBundleInv ξ (z.1.1, v')
  have hS : exchangeMap ξ τ (z.1.1, z.2) = (tubularProj ξ z.2, x') :=
    exchangeMap_of_mem (hTM_prod hz_amb)
  have hx_K : z.2 ∈ K_ball := by
    rw [← hx_eq]; exact hnb_mem_K (tubularProj ξ z.2) hqx v' (hng_small _ hqx v' hxv_le)
  have hx'_K : x' ∈ K_ball := hnb_mem_K z.1.1 z.1.2 v' (hng_small z.1.1 z.1.2 v' hxv_le)
  have hrat : c_rat ≤ unnormProdDensity V ξ ε (exchangeMap ξ τ (z.1.1, z.2)) /
      unnormProdDensity V ξ ε (z.1.1, z.2) := by
    rw [hS, unnormProdDensity_def, unnormProdDensity_def, ← Real.exp_add, ← Real.exp_add,
      ← Real.exp_sub]
    refine Real.exp_le_exp.mpr ?_
    have hV1 := (hball_bd z.1.1 (hM_mem_K z.1.1 z.1.2)).2.1
    have hV2 := (hball_bd z.2 hx_K).2.1
    have hV3 := (hball_bd (tubularProj ξ z.2) (hM_mem_K _ hqx)).1
    have hV4 := (hball_bd x' hx'_K).1
    have hξ2 : 0 ≤ ‖ξ z.2‖ ^ 2 / ε := div_nonneg (sq_nonneg _) hε.le
    have hξ_x' : ‖ξ x'‖ ^ 2 / ε ≤ Ξ_max / ε :=
      div_le_div_of_nonneg_right (hball_bd x' hx'_K).2.2.1 hε.le
    dsimp only; linarith
  have h1 : c_acc' ≤ exactExchangeJac ξ (z.1.1, z.2) := (min_le_left _ _).trans (hz_min hz_amb)
  have h2 : c_acc' ≤ unnormProdDensity V ξ ε (exchangeMap ξ τ (z.1.1, z.2)) /
      unnormProdDensity V ξ ε (z.1.1, z.2) := (min_le_right _ _).trans hrat
  exact ENNReal.ofReal_le_ofReal (min_le_min le_rfl (mul_le_mul h2 h1 hc_acc'.le
    (div_nonneg (unnormProdDensity_pos _ _ _ _).le (unnormProdDensity_pos _ _ _ _).le)))

/-- Small-`ε` uniform `√ε`-scaled full-manifold tube `T_all`, giving `ε`-independent positive lower
bounds on relaxed mass, Gram/exact exchange acceptance, and `tubularProj` pushforward against
`manifoldTargetMeasure V ξ` for `ε ∈ Ioc 0 ε₀`. -/
theorem total_tube_proj_pushforward_of_uniform
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hM_comp : IsCompact (implicitManifold ξ)) (hV : PotentialAssumptions V)
    (hcoer : ExteriorCoercive ξ) {τ : ℝ} (hτ : 0 < τ)
    (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ))
    (hE_bd : ∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
      ‖normalGrad ξ q v‖ < τ → ‖tangentHessianOp ξ q v‖ ≤ 1 / 2) :
    ∃ ε₀ c_q c_α c_mass_all c_acc_all : ℝ,
      0 < ε₀ ∧ 0 < c_q ∧ 0 < c_α ∧ c_α ≤ 1 ∧ 0 < c_mass_all ∧ 0 < c_acc_all ∧
      ∀ ε ∈ Ioc 0 ε₀,
        ∃ T_all : Set (EuclideanSpace ℝ (Fin n)),
          MeasurableSet T_all ∧
          T_all ⊆ tubularDomain (implicitManifold ξ) τ ∧
          (implicitManifold ξ ×ˢ T_all) ⊆ involutiveTube ξ τ ∧
          ENNReal.ofReal c_mass_all ≤ relaxedMeasure V ξ ε T_all ∧
          (∀ z : StateSpace ξ, z.2 ∈ T_all →
            ENNReal.ofReal c_α ≤ gramExchangeAcceptProb V ξ τ ε z ∧
            (manifoldExchangeMap ξ τ z).2 ∈ T_all ∧
            c_acc_all ≤ exactExchangeJac ξ (z.1.1, z.2) ∧
            c_acc_all ≤ gramExchangeJac ξ (z.1.1, z.2) ∧
            c_acc_all ≤ unnormProdDensity V ξ ε (exchangeMap ξ τ (z.1.1, z.2)) /
              unnormProdDensity V ξ ε (z.1.1, z.2)) ∧
          (∀ f : ↥(implicitManifold ξ) → ℝ≥0∞, Measurable f →
            ENNReal.ofReal c_q * ∫⁻ q, f q ∂(manifoldTargetMeasure V ξ) ≤
              ∫⁻ x in T_all, Function.extend Subtype.val f 0 (tubularProj ξ x)
                ∂(relaxedMeasure V ξ ε)) := by
  have hM_meas := (isClosed_implicitManifold hξ.smooth.continuous).measurableSet
  have hsurf_pos : 0 < surfaceMeasure n m (implicitManifold ξ) (implicitManifold ξ) := by
    simpa only [surfaceMeasure_def, Measure.restrict_apply hM_meas, inter_self,
      Measure.restrict_apply MeasurableSet.univ, univ_inter] using surfaceMeasure_univ_pos hξ hM
  obtain ⟨ε_u, r_w, c_mass_all, c_acc_all, hε_u, hr_w, hcm_all, hca_all, hprop_all⟩ :=
    exists_uniform_sqrt_tube_mass_lower_bound hξ hM hM_comp hV hcoer hτ hreach hE_bd
      Subset.rfl hM_meas hsurf_pos
  obtain ⟨R_M, B_grad, V_max, V_min, _, L_ξ, _, hB_grad, hL_ξ_nn, hq_bd, hnb_mem_K, hball_bd⟩ :=
    compact_tube_ambient_bounds hξ hM hM_comp hV hτ
  obtain ⟨c_min, _, hc_min, _, hG⟩ := gram_det_bounds_of_isCompact hξ hM hM_comp
  obtain ⟨ε_Z, c₁, c₂, hε_Z, hc₁, hc₂_ge, hZ_bd⟩ :=
    relaxedNormalizer_bounds_of_isCompact hξ hM hM_comp hV hcoer
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc₂_ge
  let c_J_tub : ℝ := (1 / 2 : ℝ) ^ (n - m) * Real.sqrt c_min
  let c_dens : ℝ := Real.exp (-V_max - (L_ξ * B_grad * r_w) ^ 2)
  have hc_J_tub : 0 < c_J_tub := by positivity
  have hc_dens : 0 < c_dens := Real.exp_pos _
  let Z_T := (∫⁻ q, targetWeight V q ∂surfaceMeasure n m (implicitManifold ξ)).toReal
  have : IsProbabilityMeasure (targetMeasure V ξ) :=
    isProbabilityMeasure_targetMeasure hξ hM hM_comp hV.smooth.continuous
  have htw_eq : targetWeight V = fun q ↦ ENNReal.ofReal (Real.exp (-V q)) :=
    funext (targetWeight_def V)
  have htw_meas : Measurable (targetWeight V) := by
    rw [htw_eq]
    exact ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp hV.smooth.continuous.neg.measurable)
  have hZT_pos_e : 0 < ∫⁻ q, targetWeight V q ∂surfaceMeasure n m (implicitManifold ξ) := by
    rw [lintegral_pos_iff_support htw_meas]
    have hsupp : Function.support (targetWeight V) = univ := by
      ext q; simp [(targetWeight_pos V q).ne']
    rw [hsupp]; exact surfaceMeasure_univ_pos hξ hM
  have hZT_lt_top : ∫⁻ q, targetWeight V q ∂surfaceMeasure n m (implicitManifold ξ) < ⊤ := by
    have : IsFiniteMeasure (surfaceMeasure n m (implicitManifold ξ)) :=
      isFiniteMeasure_surfaceMeasure_of_isCompact hξ hM_comp
    have hle : ∀ q ∈ implicitManifold ξ, targetWeight V q ≤ ENNReal.ofReal (Real.exp (-V_min)) :=
      fun q hq ↦ by
        rw [targetWeight_def]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg
          (hball_bd q (by simpa [mem_closedBall, dist_zero_right] using
            (hq_bd q hq).1.trans (by linarith))).2.1))
    calc ∫⁻ q, targetWeight V q ∂surfaceMeasure n m (implicitManifold ξ)
      _ = ∫⁻ q in implicitManifold ξ, targetWeight V q ∂μHE[n - m] := by rw [surfaceMeasure_def]
      _ ≤ ∫⁻ _ in implicitManifold ξ, ENNReal.ofReal (Real.exp (-V_min)) ∂μHE[n - m] :=
          setLIntegral_mono' hM_meas hle
      _ = ENNReal.ofReal (Real.exp (-V_min)) * surfaceMeasure n m (implicitManifold ξ) univ := by
          rw [setLIntegral_const, surfaceMeasure_def, Measure.restrict_apply MeasurableSet.univ,
            univ_inter]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (surfaceMeasure_univ_lt_top hξ hM_comp)
  have hZT_pos : 0 < Z_T := ENNReal.toReal_pos hZT_pos_e.ne' hZT_lt_top.ne
  let c_ball_1 := (volume : Measure (EuclideanSpace ℝ (Fin m))).real (ball 0 1)
  have hc_ball_1 : 0 < c_ball_1 := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin m)) one_pos).ne'
    (measure_ball_lt_top (μ := volume) (x := (0 : EuclideanSpace ℝ (Fin m))) (r := 1)).ne
  let c_q : ℝ := (c_J_tub * c_dens * (r_w ^ m * c_ball_1) * Real.exp V_min * Z_T) / c₂
  let c_α : ℝ := min 1 (c_acc_all * c_acc_all)
  have hc_q : 0 < c_q := by positivity
  have hc_α : 0 < c_α := lt_min zero_lt_one (mul_pos hca_all hca_all)
  let ε₀ : ℝ := min (min ε_u ε_Z) ((τ / (2 * B_grad * r_w)) ^ 2)
  have hε₀ : 0 < ε₀ := lt_min (lt_min hε_u hε_Z) (sq_pos_of_pos (div_pos hτ (by positivity)))
  have hjac : ∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
      ‖normalGrad ξ q v‖ < τ → 0 < tubularJac ξ q v := fun q hq v hv ↦ by
    have hdet := det_tangentJacobianOp_bounds hξ hq (hE_bd q hq v hv)
    rw [tubularJac_def, abs_of_pos (lt_of_lt_of_le (by positivity) hdet.1)]
    exact mul_pos (lt_of_lt_of_le (by positivity) hdet.1) (Real.sqrt_pos.mpr (lt_of_lt_of_le
      hc_min (hG q hq).1))
  obtain ⟨_, _, _, _, _, hright⟩ := tubular_bijection_of_le_federerReachEdist hξ hM hτ hreach
  refine ⟨ε₀, c_q, c_α, c_mass_all, c_acc_all, hε₀, hc_q, hc_α, min_le_left _ _, hcm_all,
    hca_all, fun ε hε ↦ ?_⟩
  have hε_u_in : ε ∈ Ioc 0 ε_u := ⟨hε.1, hε.2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hε_Z_in : ε ∈ Ioc 0 ε_Z := ⟨hε.1, hε.2.trans ((min_le_left _ _).trans (min_le_right _ _))⟩
  obtain ⟨hTa_m, hTa_s, hTa_t, hTa_p, hTa_mass, hTa_a⟩ := hprop_all ε hε_u_in
  let r := r_w * Real.sqrt ε
  have hr : 0 < r := mul_pos hr_w (Real.sqrt_pos.mpr hε.1)
  let T_all := normalBundleInv ξ ''
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) |
      p.1 ∈ implicitManifold ξ ∧ ‖p.2‖ ≤ r}
  have hsq_le : Real.sqrt ε ≤ τ / (2 * B_grad * r_w) := by
    have h1 : ε ≤ (τ / (2 * B_grad * r_w)) ^ 2 := hε.2.trans (min_le_right _ _)
    exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (div_pos hτ (by positivity)).le)
  have hng_small : ∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
      ‖v‖ ≤ r → ‖normalGrad ξ q v‖ < τ := fun q hq v hv ↦ by
    calc ‖normalGrad ξ q v‖ ≤ ‖normalGrad ξ q‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ B_grad * (r_w * Real.sqrt ε) := mul_le_mul (hq_bd q hq).2 hv (norm_nonneg _) hB_grad.le
      _ ≤ B_grad * (r_w * (τ / (2 * B_grad * r_w))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq_le hr_w.le) hB_grad.le
      _ = τ / 2 := by field_simp [hB_grad.ne', hr_w.ne']
      _ < τ := half_lt_self hτ
  let K_ball : Set (EuclideanSpace ℝ (Fin n)) := closedBall 0 (R_M + τ)
  have hM_mem_K : ∀ q ∈ implicitManifold ξ, q ∈ K_ball := fun q hq ↦ by
    simp only [K_ball, mem_closedBall, dist_zero_right]; exact (hq_bd q hq).1.trans (by linarith)
  have h_pt : ∀ q ∈ implicitManifold ξ, ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin m)) r,
      c_J_tub * c_dens ≤ tubularJac ξ q v *
        Real.exp (-V (normalBundleInv ξ (q, v)) - ‖ξ (normalBundleInv ξ (q, v))‖ ^ 2 / ε) := by
    intro q hq v hv
    have hv_le : ‖v‖ ≤ r := by simpa [mem_closedBall, dist_zero_right] using hv
    have hng_v := hng_small q hq v hv_le
    have hdet := det_tangentJacobianOp_bounds hξ hq (hE_bd q hq v hng_v)
    have hjac_lo : c_J_tub ≤ tubularJac ξ q v := by
      rw [tubularJac_def, abs_of_pos (lt_of_lt_of_le (by positivity) hdet.1)]
      exact mul_le_mul hdet.1 (Real.sqrt_le_sqrt (hG q hq).1) (Real.sqrt_nonneg _)
        (lt_of_lt_of_le (by positivity) hdet.1).le
    have hnb_K := hnb_mem_K q hq v hng_v
    have hdiff : ∀ z ∈ K_ball, DifferentiableAt ℝ ξ z := fun z _ ↦
      (hξ.smooth.contDiffAt (x := z)).differentiableAt (by simp)
    have hmv := (convex_closedBall (0 : EuclideanSpace ℝ (Fin n))
      (R_M + τ)).norm_image_sub_le_of_norm_fderiv_le hdiff
      (fun z hz ↦ (hball_bd z hz).2.2.2) (hM_mem_K q hq) hnb_K
    have hnb_sub : normalBundleInv ξ (q, v) - q = normalGrad ξ q v := by
      rw [normalBundleInv_def, add_sub_cancel_left]
    rw [hnb_sub, (mem_implicitManifold_iff).mp hq, sub_zero] at hmv
    have hξ_le : ‖ξ (normalBundleInv ξ (q, v))‖ ≤ L_ξ * B_grad * r_w * Real.sqrt ε :=
      hmv.trans ((mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul (hq_bd q hq).2 hv_le (norm_nonneg _) hB_grad.le)) hL_ξ_nn).trans_eq
        (by simp only [r]; ring))
    have hξ_sq : ‖ξ (normalBundleInv ξ (q, v))‖ ^ 2 / ε ≤ (L_ξ * B_grad * r_w) ^ 2 := by
      have h2 : ‖ξ (normalBundleInv ξ (q, v))‖ ^ 2 ≤
          (L_ξ * B_grad * r_w) ^ 2 * (Real.sqrt ε) ^ 2 := by
        calc ‖ξ (normalBundleInv ξ (q, v))‖ ^ 2
          _ ≤ (L_ξ * B_grad * r_w * Real.sqrt ε) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hξ_le 2
          _ = (L_ξ * B_grad * r_w) ^ 2 * (Real.sqrt ε) ^ 2 := by ring
      rw [Real.sq_sqrt hε.1.le] at h2
      exact (div_le_iff₀ hε.1).mpr (by linarith)
    refine mul_le_mul hjac_lo (Real.exp_le_exp.mpr ?_) hc_dens.le (tubularJac_nonneg _ _ _)
    have hV_le := (hball_bd _ hnb_K).1
    linarith
  have hV_min : ∀ q ∈ implicitManifold ξ, V_min ≤ V q := fun q hq ↦
    (hball_bd q (hM_mem_K q hq)).2.1
  let c_Z := c₂ * ε ^ ((m : ℝ) / 2)
  have hc_Z : 0 < c_Z := mul_pos hc₂ (Real.rpow_pos_of_pos hε.1 _)
  let c_q_eps := (c_J_tub * c_dens *
    (volume : Measure (EuclideanSpace ℝ (Fin m))).real (closedBall 0 r) *
    Real.exp V_min * Z_T) / c_Z
  obtain ⟨_, _, _, _, hpush_eps⟩ :=
    tube_proj_pushforward_of_bounds hξ hM hM_comp hV hε.1 hτ hreach hjac hr hng_small
      (mul_pos hc_J_tub hc_dens) hc_Z (hZ_bd ε hε_Z_in).2 hV_min h_pt
  have hc_ball_r : (volume : Measure (EuclideanSpace ℝ (Fin m))).real (closedBall 0 r) =
      r_w ^ m * ε ^ ((m : ℝ) / 2) * c_ball_1 := by
    have hvol : (volume : Measure (EuclideanSpace ℝ (Fin m))) (closedBall 0 r) =
        ENNReal.ofReal (r_w ^ m * ε ^ ((m : ℝ) / 2)) *
          (volume : Measure (EuclideanSpace ℝ (Fin m))) (ball 0 1) := by
      rw [Measure.addHaar_closedBall volume (0 : EuclideanSpace ℝ (Fin m)) hr.le,
        finrank_euclideanSpace_fin, show r ^ m = r_w ^ m * ε ^ ((m : ℝ) / 2) by
          simp only [r, mul_pow, ← Real.rpow_natCast, Real.sqrt_eq_rpow,
            ← Real.rpow_mul hε.1.le]; ring_nf]
    rw [measureReal_def, hvol, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hr_w.le _) (Real.rpow_nonneg hε.1.le _))]
    rfl
  have hc_q_eq : c_q_eps = c_q := by
    dsimp only [c_q_eps, c_q]
    rw [hc_ball_r]
    have hpow : ε ^ ((m : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hε.1 _).ne'
    have hc2ne : c₂ ≠ 0 := hc₂.ne'
    dsimp only [c_Z]
    field_simp [hpow, hc2ne]
  refine ⟨T_all, hTa_m, hTa_s, hTa_t, hTa_mass, fun z hz ↦ ?_, ?_⟩
  · have hz_amb : (z.1.1, z.2) ∈ implicitManifold ξ ×ˢ T_all := ⟨z.1.2, hz⟩
    have hzD_amb : (z.1.1, z.2) ∈ involutiveTube ξ τ := hTa_t hz_amb
    have hzD : z ∈ manifoldInvolutiveTube ξ τ := (mem_manifoldInvolutiveTube_iff).mpr hzD_amb
    have ha := hTa_a (z.1.1, z.2) hz_amb
    have hcoe := coe_manifoldExchangeMap hξ hM hτ hreach z
    have hS2 : (manifoldExchangeMap ξ τ z).2 =
        normalBundleInv ξ (z.1.1, tubularNormalCoord ξ z.2) := by
      have hS2_coe : (manifoldExchangeMap ξ τ z).2 = (exchangeMap ξ τ (z.1.1, z.2)).2 :=
        congrArg Prod.snd hcoe
      rw [hS2_coe, exchangeMap_of_mem hzD_amb]
    have hmem_T_all : (manifoldExchangeMap ξ τ z).2 ∈ T_all := by
      rw [hS2]; exact ⟨(z.1.1, tubularNormalCoord ξ z.2), ⟨z.1.2, (hTa_p z.2 hz).2⟩, rfl⟩
    have hgram_α : ENNReal.ofReal c_α ≤ gramExchangeAcceptProb V ξ τ ε z := by
      rw [gramExchangeAcceptProb_of_mem hzD]
      exact ENNReal.ofReal_le_ofReal (min_le_min le_rfl (mul_le_mul ha.2.2 ha.2.1 hca_all.le
        (div_nonneg (unnormProdDensity_pos _ _ _ _).le (unnormProdDensity_pos _ _ _ _).le)))
    exact ⟨hgram_α, hmem_T_all, ha.1, ha.2.1, ha.2.2⟩
  · simpa only [← hc_q_eq] using hpush_eps

/-- **Core 2-step minorization factorization from `P_cold.Invariant` alone** (no component-wise
Doeblin minorization `ColdSamplerAssumptions` required): holds on any measurable set `S_hot ⊆ ℝ^n`
containing `T_M` and closed under `manifoldExchangeMap` from `T_M`. -/
theorem two_step_indep_minorized_of_invariant_on
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hM_comp : IsCompact (implicitManifold ξ)) (hV : PotentialAssumptions V)
    {ε : ℝ} (hε : 0 < ε) {τ : ℝ} (hτ : 0 < τ)
    (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ))
    {P_cold : Kernel (↥(implicitManifold ξ)) (↥(implicitManifold ξ))}
    {P_hot : Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))} {K : ℕ}
    [IsMarkovKernel P_cold] [IsMarkovKernel P_hot]
    (hcold_inv : P_cold.Invariant (manifoldTargetMeasure V ξ))
    {S_hot : Set (EuclideanSpace ℝ (Fin n))}
    {δ_hot : ℝ} (hδ_hot : 0 < δ_hot)
    (hhot_on : ∀ x ∈ S_hot, ∀ ⦃B : Set (EuclideanSpace ℝ (Fin n))⦄, MeasurableSet B →
      ENNReal.ofReal δ_hot * (relaxedMeasure V ξ ε).restrict S_hot B ≤ (P_hot ^ K) x B)
    {R_ex : Kernel (StateSpace ξ) (StateSpace ξ)}
    {α : StateSpace ξ → ℝ≥0∞} {c_q c_α : ℝ} (hc_α : 0 < c_α)
    {T_M : Set (EuclideanSpace ℝ (Fin n))} (hT_meas : MeasurableSet T_M)
    (hT_sub : T_M ⊆ S_hot) (hT_tube : (implicitManifold ξ ×ˢ T_M) ⊆ involutiveTube ξ τ)
    (hS_closed : ∀ z : StateSpace ξ, z.2 ∈ T_M → (manifoldExchangeMap ξ τ z).2 ∈ S_hot)
    (hR_lb : ∀ z : StateSpace ξ, ∀ {B : Set (StateSpace ξ)}, MeasurableSet B →
      α z * B.indicator 1 (manifoldExchangeMap ξ τ z) ≤ R_ex z B)
    (hT_α : ∀ z : StateSpace ξ, z.2 ∈ T_M → ENNReal.ofReal c_α ≤ α z)
    (hT_push : ∀ f : ↥(implicitManifold ξ) → ℝ≥0∞, Measurable f →
      ENNReal.ofReal c_q * ∫⁻ q, f q ∂(manifoldTargetMeasure V ξ) ≤
        ∫⁻ x in T_M, Function.extend Subtype.val f 0 (tubularProj ξ x)
          ∂(relaxedMeasure V ξ ε)) :
    let U_S : Set (StateSpace ξ) := (univ : Set (↥(implicitManifold ξ))) ×ˢ S_hot
    ∀ z₀ ∈ U_S, ∀ ⦃B : Set (StateSpace ξ)⦄, MeasurableSet B →
      ENNReal.ofReal (δ_hot * (c_α * δ_hot * c_q)) *
          (jointTargetMeasure V ξ ε).restrict U_S B ≤
        (indepEvolutionKernel P_cold P_hot K ∘ₖ
          (R_ex ∘ₖ indepEvolutionKernel P_cold P_hot K)) z₀ B := by
  intro U_S z₀ hz₀ B hB
  obtain ⟨_, _, _⟩ := prob_measures_of_compact hξ hM hM_comp hV hε
  let Q := indepEvolutionKernel P_cold P_hot K
  have : IsMarkovKernel Q := isMarkovKernel_indepEvolutionKernel P_cold P_hot K
  rw [Kernel.comp_apply' _ _ _ hB]
  let g : ↥(implicitManifold ξ) → ℝ≥0∞ := fun q₂ ↦
    ∫⁻ x₂, B.indicator 1 (q₂, x₂) ∂((relaxedMeasure V ξ ε).restrict S_hot)
  have hg_meas : Measurable g := (measurable_ind1_inv hB).lintegral_prod_right'
  let G : ↥(implicitManifold ξ) → ℝ≥0∞ := fun q' ↦ ∫⁻ q₂, g q₂ ∂((P_cold ^ K) q')
  have hG_meas : Measurable G := hg_meas.lintegral_kernel
  have hQ_lb : ∀ z₁' : StateSpace ξ, z₁'.2 ∈ S_hot → ENNReal.ofReal δ_hot * G z₁'.1 ≤ Q z₁' B := by
    intro z₁' hz₁'
    rw [indepEvolutionKernel_apply, ← lintegral_indicator_one hB,
      MeasureTheory.lintegral_prod _ (measurable_ind1_inv hB).aemeasurable]
    have hsm : ENNReal.ofReal δ_hot • (relaxedMeasure V ξ ε).restrict S_hot ≤ (P_hot ^ K) z₁'.2 :=
      Measure.le_iff.mpr fun S hS ↦ by
        simpa only [_root_.smul_apply, smul_eq_mul] using hhot_on z₁'.2 hz₁' hS
    have hle_pt : ∀ q₂, ENNReal.ofReal δ_hot * g q₂ ≤
        ∫⁻ x₂, B.indicator 1 (q₂, x₂) ∂((P_hot ^ K) z₁'.2) := fun q₂ ↦ by
      calc ENNReal.ofReal δ_hot * g q₂
        _ = ∫⁻ x₂, B.indicator 1 (q₂, x₂)
              ∂(ENNReal.ofReal δ_hot • (relaxedMeasure V ξ ε).restrict S_hot) := by
            rw [lintegral_smul_measure, smul_eq_mul]
        _ ≤ _ := lintegral_mono' hsm le_rfl
    simpa only [G, ← lintegral_const_mul _ hg_meas] using lintegral_mono (μ := (P_cold ^ K) z₁'.1)
      hle_pt
  let F : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := Function.extend Subtype.val G 0
  have hR_lb_pt : ∀ z₁ : StateSpace ξ, z₁.2 ∈ T_M →
      ENNReal.ofReal (c_α * δ_hot) * F (tubularProj ξ z₁.2) ≤ ∫⁻ z₁', Q z₁' B ∂(R_ex z₁) := by
    intro z₁ hz₁
    have hzD : (z₁.1.1, z₁.2) ∈ involutiveTube ξ τ := hT_tube ⟨z₁.1.2, hz₁⟩
    have hcoe := coe_manifoldExchangeMap hξ hM hτ hreach z₁
    have hS_fst : (manifoldExchangeMap ξ τ z₁).1.1 = tubularProj ξ z₁.2 := by
      have hS1_coe : (manifoldExchangeMap ξ τ z₁).1.1 = (exchangeMap ξ τ (z₁.1.1, z₁.2)).1 :=
        congrArg Prod.fst hcoe
      rw [hS1_coe, exchangeMap_of_mem hzD]
    have hF_eq : F (tubularProj ξ z₁.2) = G (manifoldExchangeMap ξ τ z₁).1 := by
      rw [← hS_fst]; exact Subtype.val_injective.extend_apply G 0 (manifoldExchangeMap ξ τ z₁).1
    have hQ_S : ENNReal.ofReal δ_hot * G (manifoldExchangeMap ξ τ z₁).1 ≤
        Q (manifoldExchangeMap ξ τ z₁) B := hQ_lb _ (hS_closed z₁ hz₁)
    have h_le_dirac : α z₁ • Measure.dirac (manifoldExchangeMap ξ τ z₁) ≤ R_ex z₁ :=
      Measure.le_iff.mpr fun S hS ↦ by
        simpa only [_root_.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hS] using hR_lb z₁ hS
    calc ENNReal.ofReal (c_α * δ_hot) * F (tubularProj ξ z₁.2)
      _ = ENNReal.ofReal c_α * (ENNReal.ofReal δ_hot * G (manifoldExchangeMap ξ τ z₁).1) := by
          rw [hF_eq, ENNReal.ofReal_mul hc_α.le, mul_assoc]
      _ ≤ α z₁ * Q (manifoldExchangeMap ξ τ z₁) B := mul_le_mul' (hT_α z₁ hz₁) hQ_S
      _ = ∫⁻ z₁', Q z₁' B ∂(α z₁ • Measure.dirac (manifoldExchangeMap ξ τ z₁)) := by
          rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
      _ ≤ ∫⁻ z₁', Q z₁' B ∂(R_ex z₁) := lintegral_mono' h_le_dirac le_rfl
  have hQ_meas : Measurable fun z₁' : StateSpace ξ ↦ Q z₁' B := Q.measurable_coe hB
  have hRQ_meas : Measurable fun z₁ : StateSpace ξ ↦ ∫⁻ z₁', Q z₁' B ∂(R_ex z₁) :=
    hQ_meas.lintegral_kernel
  have h_inner_x : ∀ q₁ : ↥(implicitManifold ξ),
      ENNReal.ofReal (δ_hot * (c_α * δ_hot * c_q)) * ∫⁻ q, G q ∂(manifoldTargetMeasure V ξ) ≤
        ∫⁻ x₁, (∫⁻ z₁', Q z₁' B ∂(R_ex (q₁, x₁))) ∂((P_hot ^ K) z₀.2) := by
    intro q₁
    have hsm : ENNReal.ofReal δ_hot • (relaxedMeasure V ξ ε).restrict S_hot ≤ (P_hot ^ K) z₀.2 :=
      Measure.le_iff.mpr fun S hS ↦ by
        simpa only [_root_.smul_apply, smul_eq_mul] using hhot_on z₀.2 hz₀.2 hS
    have hmul : ENNReal.ofReal (δ_hot * (c_α * δ_hot * c_q)) =
        ENNReal.ofReal δ_hot * (ENNReal.ofReal (c_α * δ_hot) * ENNReal.ofReal c_q) := by
      rw [← ENNReal.ofReal_mul (mul_pos hc_α hδ_hot).le, ← ENNReal.ofReal_mul hδ_hot.le]
    calc ENNReal.ofReal (δ_hot * (c_α * δ_hot * c_q)) *
          ∫⁻ q, G q ∂(manifoldTargetMeasure V ξ)
      _ = ENNReal.ofReal δ_hot * (ENNReal.ofReal (c_α * δ_hot) *
            (ENNReal.ofReal c_q * ∫⁻ q, G q ∂(manifoldTargetMeasure V ξ))) := by
          rw [hmul, mul_assoc, mul_assoc]
      _ ≤ ENNReal.ofReal δ_hot * (ENNReal.ofReal (c_α * δ_hot) *
            ∫⁻ x₁ in T_M, F (tubularProj ξ x₁) ∂(relaxedMeasure V ξ ε)) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl (hT_push G hG_meas))
      _ = ENNReal.ofReal δ_hot * ∫⁻ x₁ in T_M, ENNReal.ofReal (c_α * δ_hot) *
            F (tubularProj ξ x₁) ∂(relaxedMeasure V ξ ε) := by
          rw [lintegral_const_mul' (ENNReal.ofReal (c_α * δ_hot)) _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal δ_hot * ∫⁻ x₁ in T_M, (∫⁻ z₁', Q z₁' B ∂(R_ex (q₁, x₁)))
            ∂(relaxedMeasure V ξ ε) :=
          mul_le_mul' le_rfl (setLIntegral_mono' hT_meas fun x₁ hx₁ ↦ hR_lb_pt (q₁, x₁) hx₁)
      _ ≤ ENNReal.ofReal δ_hot * ∫⁻ x₁ in S_hot, (∫⁻ z₁', Q z₁' B ∂(R_ex (q₁, x₁)))
            ∂(relaxedMeasure V ξ ε) := mul_le_mul' le_rfl (lintegral_mono_set hT_sub)
      _ = ∫⁻ x₁, (∫⁻ z₁', Q z₁' B ∂(R_ex (q₁, x₁)))
            ∂(ENNReal.ofReal δ_hot • (relaxedMeasure V ξ ε).restrict S_hot) := by
          rw [lintegral_smul_measure, smul_eq_mul]
      _ ≤ ∫⁻ x₁, (∫⁻ z₁', Q z₁' B ∂(R_ex (q₁, x₁))) ∂((P_hot ^ K) z₀.2) :=
          lintegral_mono' hsm le_rfl
  have hinv_cold : ∫⁻ q', G q' ∂(manifoldTargetMeasure V ξ) =
      (jointTargetMeasure V ξ ε).restrict U_S B := by
    have hpow_inv : (P_cold ^ K : Kernel _ _) ∘ₘ manifoldTargetMeasure V ξ =
        manifoldTargetMeasure V ξ := (hcold_inv.pow K).def
    have hres_prod : (jointTargetMeasure V ξ ε).restrict U_S =
        (manifoldTargetMeasure V ξ).prod ((relaxedMeasure V ξ ε).restrict S_hot) := by
      rw [jointTargetMeasure_def, ← Measure.restrict_univ (μ := manifoldTargetMeasure V ξ),
        Measure.prod_restrict, Measure.restrict_univ]
    calc ∫⁻ q', G q' ∂(manifoldTargetMeasure V ξ)
      _ = ∫⁻ q₂, g q₂ ∂((P_cold ^ K : Kernel _ _) ∘ₘ manifoldTargetMeasure V ξ) :=
          (Measure.lintegral_bind (Kernel.aemeasurable _) hg_meas.aemeasurable).symm
      _ = ∫⁻ q₂, g q₂ ∂(manifoldTargetMeasure V ξ) := by rw [hpow_inv]
      _ = (jointTargetMeasure V ξ ε).restrict U_S B := by
          rw [hres_prod, ← lintegral_indicator_one hB,
            MeasureTheory.lintegral_prod _ (measurable_ind1_inv hB).aemeasurable]
  rw [Kernel.lintegral_comp _ _ _ hQ_meas, indepEvolutionKernel_apply,
    MeasureTheory.lintegral_prod _ hRQ_meas.aemeasurable, ← hinv_cold]
  calc ENNReal.ofReal (δ_hot * (c_α * δ_hot * c_q)) * ∫⁻ q', G q' ∂(manifoldTargetMeasure V ξ)
    _ = ∫⁻ _q₁, ENNReal.ofReal (δ_hot * (c_α * δ_hot * c_q)) *
          ∫⁻ q', G q' ∂(manifoldTargetMeasure V ξ) ∂((P_cold ^ K) z₀.1) := by
        rw [lintegral_const, measure_univ, mul_one]
    _ ≤ ∫⁻ q₁, ∫⁻ x₁, (∫⁻ z₁', Q z₁' B ∂(R_ex (q₁, x₁))) ∂((P_hot ^ K) z₀.2)
          ∂((P_cold ^ K) z₀.1) := lintegral_mono h_inner_x

/-- Global 2-step minorization of `Q ∘ R ∘ Q` assuming only `P_cold.Invariant` and
`HotSamplerAssumptions`. -/
theorem two_step_indep_minorized_of_invariant
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hM_comp : IsCompact (implicitManifold ξ)) (hV : PotentialAssumptions V)
    {ε : ℝ} (hε : 0 < ε) {τ : ℝ} (hτ : 0 < τ)
    (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ))
    {P_cold : Kernel (↥(implicitManifold ξ)) (↥(implicitManifold ξ))}
    {P_hot : Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))} {K : ℕ} {δ_h : ℝ}
    [IsMarkovKernel P_cold]
    (hcold_inv : P_cold.Invariant (manifoldTargetMeasure V ξ))
    (hhot : HotSamplerAssumptions V ξ ε P_hot K δ_h)
    {R_ex : Kernel (StateSpace ξ) (StateSpace ξ)}
    {α : StateSpace ξ → ℝ≥0∞} {c_q c_α : ℝ} (hc_α : 0 < c_α)
    {T_M : Set (EuclideanSpace ℝ (Fin n))} (hT_meas : MeasurableSet T_M)
    (hT_tube : (implicitManifold ξ ×ˢ T_M) ⊆ involutiveTube ξ τ)
    (hR_lb : ∀ z : StateSpace ξ, ∀ {B : Set (StateSpace ξ)}, MeasurableSet B →
      α z * B.indicator 1 (manifoldExchangeMap ξ τ z) ≤ R_ex z B)
    (hT_α : ∀ z : StateSpace ξ, z.2 ∈ T_M → ENNReal.ofReal c_α ≤ α z)
    (hT_push : ∀ f : ↥(implicitManifold ξ) → ℝ≥0∞, Measurable f →
      ENNReal.ofReal c_q * ∫⁻ q, f q ∂(manifoldTargetMeasure V ξ) ≤
        ∫⁻ x in T_M, Function.extend Subtype.val f 0 (tubularProj ξ x)
          ∂(relaxedMeasure V ξ ε)) :
    ∀ (z₀ : StateSpace ξ) ⦃B : Set (StateSpace ξ)⦄, MeasurableSet B →
      ENNReal.ofReal (δ_h * (c_α * δ_h * c_q)) * jointTargetMeasure V ξ ε B ≤
        (indepEvolutionKernel P_cold P_hot K ∘ₖ
          (R_ex ∘ₖ indepEvolutionKernel P_cold P_hot K)) z₀ B := by
  have := hhot.hot_isMarkov
  intro z₀ B hB
  have h := two_step_indep_minorized_of_invariant_on hξ hM hM_comp hV hε hτ hreach hcold_inv
    hhot.delta_hot_pos (fun x _ B' hB' ↦ by simpa using hhot.hot_minorized.le_apply x hB')
    hc_α hT_meas (subset_univ _) hT_tube (fun _ _ ↦ mem_univ _) hR_lb hT_α hT_push
    z₀ (by simp) hB
  simpa only [univ_prod_univ, Measure.restrict_univ] using h

/-- **Local 2-step small-set minorization** of `(replicaExchangeKernel V ξ τ ε P_cold P_hot K) ^ 2`
on `U_R = univ ×ˢ closedBall 0 R` (`R ≥ 0`, `R_M + τ ≤ R`) assuming only
`P_cold.Invariant (manifoldTargetMeasure V ξ)` and `HotLocalSamplerAssumptions`. -/
theorem two_step_replicaExchange_local_minorized_of_invariant
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hM_comp : IsCompact (implicitManifold ξ)) (hV : PotentialAssumptions V)
    {ε : ℝ} (hε : 0 < ε) {τ : ℝ} (hτ : 0 < τ)
    (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ))
    (hjac : ∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
      ‖normalGrad ξ q v‖ < τ → 0 < tubularJac ξ q v)
    {P_cold : Kernel (↥(implicitManifold ξ)) (↥(implicitManifold ξ))}
    {P_hot : Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))} {K : ℕ}
    [IsMarkovKernel P_cold]
    (hcold_inv : P_cold.Invariant (manifoldTargetMeasure V ξ))
    (hhot : HotLocalSamplerAssumptions V ξ ε P_hot K)
    {R_M R : ℝ} (hM_bdd : ∀ q ∈ implicitManifold ξ, ‖q‖ ≤ R_M)
    (hR0 : 0 ≤ R) (hR : R_M + τ ≤ R) :
    let U_R : Set (StateSpace ξ) :=
      (univ : Set (↥(implicitManifold ξ))) ×ˢ closedBall 0 R
    ∃ δ_loc : ℝ, 0 < δ_loc ∧ δ_loc ≤ 1 ∧
      0 < jointTargetMeasure V ξ ε U_R ∧
      ∀ z₀ ∈ U_R, ∀ ⦃B : Set (StateSpace ξ)⦄, MeasurableSet B →
        ENNReal.ofReal δ_loc * (jointTargetMeasure V ξ ε).restrict U_R B ≤
          ((replicaExchangeKernel V ξ τ ε P_cold P_hot K ^ 2 :
            Kernel (StateSpace ξ) (StateSpace ξ)) z₀) B := by
  intro U_R
  have := hhot.hot_isMarkov
  obtain ⟨_, _, _⟩ := prob_measures_of_compact hξ hM hM_comp hV hε
  obtain ⟨c_q, c_α, T_M, hc_q, hc_α, _, hTM_meas, hTM_sub, hTM_prod, hTM_pos, hTM_α, hTM_push⟩ :=
    total_tube_proj_pushforward_of_fixed hξ hM hM_comp hV hε hτ hreach hjac
  obtain ⟨δ_R, hδ_R, hhot_loc⟩ := hhot.hot_local_minorized R hR0
  let R_ex := exactExchangeKernel V ξ τ ε
  let Q := indepEvolutionKernel P_cold P_hot K
  have : IsMarkovKernel R_ex :=
    isMarkovKernel_exactExchangeKernel hξ hM hV.smooth.continuous ε hτ hreach hjac
  have : IsMarkovKernel Q := isMarkovKernel_indepEvolutionKernel P_cold P_hot K
  have hR_lb : ∀ z : StateSpace ξ, ∀ {B : Set (StateSpace ξ)}, MeasurableSet B →
      exactExchangeAcceptProb V ξ τ ε z * B.indicator 1 (manifoldExchangeMap ξ τ z) ≤ R_ex z B :=
    fun z B hB ↦ by
      rw [exactExchangeKernel_apply hξ hM hV.smooth.continuous ε hτ hreach hjac]
      simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hB]
      exact le_self_add
  have hTM_ball : T_M ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) R := fun x hx ↦ by
    have hxb := tubularDomain_subset_closedBall hM hM_bdd (hTM_sub hx)
    rw [Metric.mem_closedBall, dist_zero_right] at hxb ⊢; exact hxb.trans hR
  have htwo := two_step_indep_minorized_of_invariant_on hξ hM hM_comp hV hε hτ hreach hcold_inv
    hδ_R hhot_loc hc_α hTM_meas hTM_ball hTM_prod
    (fun z hz ↦ manifoldExchangeMap_mem_closedBall_of_mem hξ hM hτ hreach hM_bdd hR
      (hTM_ball hz))
    hR_lb hTM_α hTM_push
  let δ_raw : ℝ := δ_R * (c_α * δ_R * c_q)
  have hδ_raw : 0 < δ_raw := mul_pos hδ_R (mul_pos (mul_pos hc_α hδ_R) hc_q)
  let δ_loc : ℝ := min δ_raw 1
  have hU_pos : 0 < jointTargetMeasure V ξ ε U_R := by
    rw [jointTargetMeasure_def, Measure.prod_prod, measure_univ, one_mul]
    exact hTM_pos.trans_le (measure_mono hTM_ball)
  refine ⟨δ_loc, lt_min hδ_raw zero_lt_one, min_le_right _ _, hU_pos, fun z₀ hz₀ B hB ↦ ?_⟩
  have hsq_eq : (replicaExchangeKernel V ξ τ ε P_cold P_hot K ^ 2 :
      Kernel (StateSpace ξ) (StateSpace ξ)) = R_ex ∘ₖ (Q ∘ₖ (R_ex ∘ₖ Q)) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, Kernel.pow_add, pow_one, replicaExchangeKernel_def,
      Kernel.comp_assoc]
  have hR_inv_res : R_ex ∘ₘ (jointTargetMeasure V ξ ε).restrict U_R =
      (jointTargetMeasure V ξ ε).restrict U_R :=
    exactExchangeKernel_comp_restrict_univ_prod_closedBall
      hξ hM hM_comp hV hε hτ hreach hjac hM_bdd hR
  have hsm_qrq : ENNReal.ofReal δ_loc • (jointTargetMeasure V ξ ε).restrict U_R ≤
      (Q ∘ₖ (R_ex ∘ₖ Q)) z₀ := Measure.le_iff.mpr fun S hS ↦ by
    calc (ENNReal.ofReal δ_loc • (jointTargetMeasure V ξ ε).restrict U_R) S
      _ = ENNReal.ofReal δ_loc * (jointTargetMeasure V ξ ε).restrict U_R S := by
          simp [smul_eq_mul]
      _ ≤ ENNReal.ofReal δ_raw * (jointTargetMeasure V ξ ε).restrict U_R S :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal (min_le_left _ _)) le_rfl
      _ ≤ (Q ∘ₖ (R_ex ∘ₖ Q)) z₀ S := htwo z₀ hz₀ hS
  rw [hsq_eq, Kernel.comp_apply' _ _ _ hB]
  calc ENNReal.ofReal δ_loc * (jointTargetMeasure V ξ ε).restrict U_R B
    _ = ENNReal.ofReal δ_loc * (R_ex ∘ₘ (jointTargetMeasure V ξ ε).restrict U_R) B := by
        rw [hR_inv_res]
    _ = ENNReal.ofReal δ_loc *
          ∫⁻ z₁, R_ex z₁ B ∂((jointTargetMeasure V ξ ε).restrict U_R) := by
        rw [Measure.bind_apply hB R_ex.aemeasurable]
    _ = ∫⁻ z₁, R_ex z₁ B
          ∂(ENNReal.ofReal δ_loc • (jointTargetMeasure V ξ ε).restrict U_R) := by
        rw [lintegral_smul_measure, smul_eq_mul]
    _ ≤ ∫⁻ z₁, R_ex z₁ B ∂((Q ∘ₖ (R_ex ∘ₖ Q)) z₀) := lintegral_mono' hsm_qrq le_rfl

end InvariantTwoStepMinorization

end Papers.arxiv_2604_22055
