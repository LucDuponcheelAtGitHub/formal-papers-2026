module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gautam Neelakantan Memana, "A
   Counterexample to Fourier Alignment in Single-Neuron Modular Addition", arXiv:2608.04451v2,
   https://arxiv.org/abs/2608.04451v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_04451.FourierBasis
public import Papers.arxiv_2608_04451.ClarkeCalculus
public import Papers.arxiv_2608_04451.Semiconvexity
public import PaperLib.Analysis.ODE.CaratheodoryMarchaud

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall

/-!
# Dead-Face No-Continuation, Positive-Kink Uniqueness, and Smooth ODE Tools (`arXiv:2608.04451`)

This module proves that trajectories reaching the dead face `(0, 0)` with negative off-central
gates and positive kink slope remain trapped forever (`lem_app_no_continuation`), establishes
local and global uniqueness across positive-kink zero crossings
(`eqOn_of_kinkPos_isClarkeTrajectory`), and supplies reusable existence, uniqueness, and Grönwall
continuous-dependence lemmas for locally Lipschitz linear-growth ODEs.

## Main declarations

* `centralSmoothField`, `reluZeroGrad_eq_zero_of_nonpos`, `reluZeroGrad_mem_clarkeGradSubdiff`:
  properties of the deterministic $\mathrm{ReLU}'(0) = 0$ vector field and single-gate field.
* `preactCLM`, `lem_app_no_continuation`, `isClarkeTrajectory_stop_at`,
  `eqOn_of_kinkPos_isClarkeTrajectory`: preactivation CLM, dead-face trapping, stopping, and
  positive-kink uniqueness.
* `lipschitzWith_radialRetract`, `lipschitzOnWith_closedBall_of_contDiff`, `exists_odeSol_Icc`,
  `dist_le_of_ode_closedBall`, `eqOn_of_ode_closedBall`, `existsUnique_global_odeSol`:
  smooth/locally Lipschitz ODE tools.

## Source correspondence

* `appendix.tex` (`\label{lem:app-no-continuation}`, `\label{thm:app-dead}`,
  `\label{prop:app-uniqueness}`)
-/

namespace Papers.arxiv_2608_04451

open Filter Function intervalIntegral MeasureTheory Metric ODE Set
open VariationalAnalysis
open scoped InnerProductSpace NNReal ProbabilityTheory Topology

public section

section ReluZeroGradAndCentralField

/-- Smooth vector field induced solely by the central gate `(0, 0)` without ReLU truncation. -/
noncomputable def centralSmoothField (p : ℕ) [NeZero p] (θ : ParamSpace p) : ParamSpace p :=
  -gateGrad p 0 0 (preact p θ 0 0) (wPart p θ)

variable {p : ℕ} [NeZero p]

/-- Definitional formula for `centralSmoothField`. -/
theorem centralSmoothField_def (θ : ParamSpace p) :
    centralSmoothField p θ = -gateGrad p 0 0 (preact p θ 0 0) (wPart p θ) := by rfl

/-- If all preactivations are nonpositive, then `reluZeroGrad p θ = 0`. -/
theorem reluZeroGrad_eq_zero_of_nonpos {θ : ParamSpace p}
    (h : ∀ a b : ZMod p, preact p θ a b ≤ 0) : reluZeroGrad p θ = 0 := by
  rw [reluZeroGrad_def]
  exact Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ite_eq_right (not_lt.mpr (h a b))

/-- When `(0, 0)` is the sole positive gate, `reluZeroGrad p θ = -centralSmoothField p θ`. -/
theorem reluZeroGrad_eq_centralSmoothField {θ : ParamSpace p}
    (h0 : 0 < preact p θ 0 0)
    (hoff : ∀ a b : ZMod p, (a, b) ≠ (0, 0) → preact p θ a b < 0) :
    reluZeroGrad p θ = -centralSmoothField p θ := by
  rw [reluZeroGrad_def, centralSmoothField_def, neg_neg]
  rw [Finset.sum_eq_single (0 : ZMod p)]
  · rw [Finset.sum_eq_single (0 : ZMod p)]
    · exact ite_eq_left h0
    · intro b _ hb0
      exact ite_eq_right (not_lt.mpr (hoff 0 b (fun h ↦ hb0 (congrArg Prod.snd h))).le)
    · intro hmem; exact absurd (Finset.mem_univ 0) hmem
  · intro a _ ha0
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    exact ite_eq_right (not_lt.mpr (hoff a b (fun h ↦ ha0 (congrArg Prod.fst h))).le)
  · intro hmem; exact absurd (Finset.mem_univ 0) hmem

/-- When `(0, 0)` is the sole positive gate and all others are strictly negative,
`clarkeGradSubdiff (lossFun p) θ = {-centralSmoothField p θ}`. -/
theorem clarkeGradSubdiff_eq_singleton_centralSmoothField {θ : ParamSpace p}
    (h0 : 0 < preact p θ 0 0)
    (hoff : ∀ a b : ZMod p, (a, b) ≠ (0, 0) → preact p θ a b < 0) :
    clarkeGradSubdiff (lossFun p) θ = {-centralSmoothField p θ} := by
  have hne : ∀ a b : ZMod p, preact p θ a b ≠ 0 := fun a b ↦ by
    by_cases hab : (a, b) = (0, 0)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hab; exact h0.ne'
    · exact (hoff a b hab).ne
  rw [clarkeGradSubdiff_lossFun_eq_singleton_reluZeroGrad hne,
    reluZeroGrad_eq_centralSmoothField h0 hoff]

/-- Continuity of `gateGrad p a b` as a function of `(h, w)`. -/
@[fun_prop]
theorem continuous_gateGrad (a b : ZMod p) :
    Continuous (fun q : ℝ × VecSpace p ↦ gateGrad p a b q.1 q.2) := by
  simp_rw [gateGrad_def]
  have hexp : ∀ c : ZMod p, Continuous fun q : ℝ × VecSpace p ↦ Real.exp (q.1 * q.2 c) := fun c ↦
    Real.continuous_exp.comp
      (continuous_fst.mul ((EuclideanSpace.proj c).continuous.comp continuous_snd))
  have hZ : Continuous fun q : ℝ × VecSpace p ↦ ∑ d : ZMod p, Real.exp (q.1 * q.2 d) := by
    fun_prop
  have hsoft : ∀ c : ZMod p, Continuous fun q : ℝ × VecSpace p ↦ softmaxProb p q.1 q.2 c :=
    fun c ↦ by
      simp_rw [softmaxProb_def]
      exact (hexp c).div hZ fun q ↦ (sum_exp_pos q.1 q.2).ne'
  have hslope : Continuous fun q : ℝ × VecSpace p ↦ lossSlope p (a + b) q.1 q.2 := by
    simp_rw [lossSlope_def]
    fun_prop
  have hw : Continuous fun q : ℝ × VecSpace p ↦ WithLp.toLp 2 fun c : ZMod p ↦
      q.1 * (softmaxProb p q.1 q.2 c - if c = a + b then 1 else 0) :=
    (PiLp.continuous_toLp 2 fun _ : ZMod p ↦ ℝ).comp (continuous_pi fun c ↦
      continuous_fst.mul ((hsoft c).sub continuous_const))
  exact (continuous_const (y := ((p : ℝ) ^ 2)⁻¹)).smul (continuous_mkParam.comp
    ((hslope.smul (continuous_const (y := eVec p a))).prodMk
      ((hslope.smul (continuous_const (y := eVec p b))).prodMk hw)))

private lemma tendsto_finset_sum' {ι β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    [ContinuousAdd β] (s : Finset ι) {f : ι → ℕ → β} {g : ι → β}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- At every `θ : ParamSpace p`, the deterministic vector `reluZeroGrad p θ` lies in
`clarkeGradSubdiff (lossFun p) θ`. -/
theorem reluZeroGrad_mem_clarkeGradSubdiff (θ : ParamSpace p) :
    reluZeroGrad p θ ∈ clarkeGradSubdiff (lossFun p) θ := by
  let θk : ℕ → ParamSpace p := fun k ↦ θ - mkParam p (((k : ℝ) + 1)⁻¹ • onesVec p) 0 0
  have hinv_tend : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hθ_tend : Tendsto θk atTop (𝓝 θ) := by
    have hsub : Tendsto (fun k : ℕ ↦ mkParam p (((k : ℝ) + 1)⁻¹ • onesVec p) 0 0)
        atTop (𝓝 0) := by
      have h0 : mkParam p ((0 : ℝ) • onesVec p) (0 : VecSpace p) (0 : VecSpace p) = 0 := by simp
      rw [← h0]
      exact (continuous_mkParam.tendsto ((0 : ℝ) • onesVec p, 0, 0)).comp
        ((hinv_tend.smul (tendsto_const_nhds (x := onesVec p))).prodMk_nhds
          ((tendsto_const_nhds (x := (0 : VecSpace p))).prodMk_nhds
            (tendsto_const_nhds (x := (0 : VecSpace p)))))
    simpa only [θk, sub_zero] using tendsto_const_nhds.sub hsub
  have hpre_k (k : ℕ) (a b : ZMod p) :
      preact p (θk k) a b = preact p θ a b - ((k : ℝ) + 1)⁻¹ := by
    simp [θk, preact_def, onesVec_apply]; ring
  have hne : ∀ᶠ k in atTop, ∀ a b : ZMod p, preact p (θk k) a b ≠ 0 := by
    rw [eventually_all]; intro a; rw [eventually_all]; intro b
    simp_rw [hpre_k]
    by_cases hpos : 0 < preact p θ a b
    · filter_upwards [hinv_tend.eventually (Iio_mem_nhds hpos)] with k hk
      exact sub_ne_zero.mpr (ne_of_gt hk)
    · refine Eventually.of_forall fun k ↦ ?_
      have hk0 : 0 < ((k : ℝ) + 1)⁻¹ := by positivity
      exact ne_of_lt (by linarith [not_lt.mp hpos])
  have hmem : ∀ᶠ k in atTop, reluZeroGrad p (θk k) ∈ clarkeGradSubdiff (lossFun p) (θk k) := by
    filter_upwards [hne] with k hk
    rw [clarkeGradSubdiff_lossFun_eq_singleton_reluZeroGrad hk]
    exact mem_singleton _
  have hgrad_tend : Tendsto (fun k ↦ reluZeroGrad p (θk k)) atTop (𝓝 (reluZeroGrad p θ)) := by
    simp_rw [reluZeroGrad_def]
    refine tendsto_finset_sum' Finset.univ fun a _ ↦ tendsto_finset_sum' Finset.univ fun b _ ↦ ?_
    by_cases hpos : 0 < preact p θ a b
    · have hev : ∀ᶠ k in atTop, 0 < preact p (θk k) a b := by
        filter_upwards [hinv_tend.eventually (Iio_mem_nhds hpos)] with k hk
        rw [hpre_k]; linarith
      have ht_pair : Tendsto (fun k ↦ (preact p (θk k) a b, wPart p (θk k)))
          atTop (𝓝 (preact p θ a b, wPart p θ)) :=
        ((continuous_preact a b).continuousAt.tendsto.comp hθ_tend).prodMk_nhds
          ((wPart p).continuous.continuousAt.tendsto.comp hθ_tend)
      have ht_gate : Tendsto (fun k ↦ gateGrad p a b (preact p (θk k) a b) (wPart p (θk k)))
          atTop (𝓝 (gateGrad p a b (preact p θ a b) (wPart p θ))) :=
        ((continuous_gateGrad a b).tendsto (preact p θ a b, wPart p θ)).comp ht_pair
      refine Tendsto.congr' ?_ (by simpa only [ite_eq_left hpos] using ht_gate)
      filter_upwards [hev] with k hk; exact (ite_eq_left hk).symm
    · have hconst : ∀ k, (if 0 < preact p (θk k) a b then
          gateGrad p a b (preact p (θk k) a b) (wPart p (θk k)) else 0) = 0 := fun k ↦ by
        have hk0 : 0 < ((k : ℝ) + 1)⁻¹ := by positivity
        exact ite_eq_right (not_lt.mpr (by rw [hpre_k]; linarith [not_lt.mp hpos]))
      simpa only [ite_eq_right hpos] using (tendsto_const_nhds (x := (0 : ParamSpace p))).congr
        fun k ↦ (hconst k).symm
  exact mem_clarkeGradSubdiff_of_tendsto (isLocallyLipschitzAt_lossFun θ)
    hθ_tend hgrad_tend hmem

end ReluZeroGradAndCentralField

section NoContinuationAndUniqueness

/-- Continuous linear projection computing preactivation `preact p θ a b`. -/
noncomputable def preactCLM (p : ℕ) [NeZero p] (a b : ZMod p) : ParamSpace p →L[ℝ] ℝ :=
  (EuclideanSpace.proj a).comp (uPart p) + (EuclideanSpace.proj b).comp (vPart p)

variable {p : ℕ} [NeZero p]

/-- Evaluation formula for `preactCLM`. -/
@[simp]
theorem preactCLM_apply (a b : ZMod p) (θ : ParamSpace p) :
    preactCLM p a b θ = preact p θ a b := by
  simp [preactCLM, preact_def]

/-- Stopping a finite-horizon Clarke differential inclusion solution at a completely dead point
yields a global `IsClarkeTrajectory`. -/
theorem isClarkeTrajectory_stop_at {T : ℝ} (hT : 0 ≤ T) {θ : ℝ → ParamSpace p}
    (hsol : IsDiffInclusionSolOn (clarkeGradSubdiff (lossFun p)) T θ)
    (hdead : ∀ a b : ZMod p, preact p (θ T) a b ≤ 0) :
    IsClarkeTrajectory p (fun t ↦ if t ≤ T then θ t else θ T) := by
  let θs : ℝ → ParamSpace p := fun t ↦ if t ≤ T then θ t else θ T
  rw [isClarkeTrajectory_iff, isDiffInclusionSol_iff]
  obtain ⟨v, hv_int, hrep, hae⟩ := hsol
  have hθ_cont : ContinuousOn θ (Icc 0 T) :=
    IsAbsolutelyContinuousOn.continuousOn hT ⟨v, hv_int, hrep⟩
  have hcont : ContinuousOn θs (Ici 0) := by
    have hU : Ici (0 : ℝ) = Icc 0 T ∪ Ici T := by
      ext t; simp only [mem_Ici, mem_union, mem_Icc]; constructor
      · intro ht
        by_cases h : t ≤ T
        · exact Or.inl ⟨ht, h⟩
        · exact Or.inr (le_of_not_ge h)
      · rintro (⟨ht, _⟩ | ht)
        · exact ht
        · exact hT.trans ht
    rw [hU]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Ici
    · exact hθ_cont.congr fun t ht ↦ ite_eq_left ht.2
    · exact continuousOn_const.congr fun t ht ↦ by
        by_cases h : t ≤ T
        · have hEq : t = T := le_antisymm h ht
          change (if t ≤ T then θ t else θ T) = θ T
          rw [ite_eq_left h, hEq]
        · exact ite_eq_right h
  refine ⟨hcont, fun M hM ↦ ?_⟩
  by_cases hMT : M ≤ T
  · refine ⟨v, hv_int.mono_set (uIcc_of_le hM.le ▸ uIcc_of_le hT ▸ Icc_subset_Icc_right hMT),
      fun t ht ↦ ?_, ?_⟩
    · have htT : t ≤ T := ht.2.trans hMT
      change (if t ≤ T then θ t else θ T) =
        (if (0 : ℝ) ≤ T then θ 0 else θ T) + ∫ s in (0 : ℝ)..t, v s
      rw [ite_eq_left htT, ite_eq_left hT]
      exact hrep t ⟨ht.1, htT⟩
    · have hsub : Icc 0 M ⊆ Icc 0 T := Icc_subset_Icc_right hMT
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hae,
        ae_restrict_mem measurableSet_Icc] with t ht htmem
      change -v t ∈ clarkeGradSubdiff (lossFun p) (if t ≤ T then θ t else θ T)
      rwa [ite_eq_left (htmem.2.trans hMT)]
  · have hTM : T < M := lt_of_not_ge hMT
    let vs : ℝ → ParamSpace p := fun s ↦ if s ≤ T then v s else 0
    have hvs_int1 : IntervalIntegrable vs volume 0 T :=
      (hv_int.mono_set (uIcc_of_le hT ▸ subset_rfl)).congr fun s hs ↦
        (ite_eq_left (uIoc_of_le hT ▸ hs).2).symm
    have hvs_int2 : IntervalIntegrable vs volume T M :=
      intervalIntegrable_const.congr fun s hs ↦
        (ite_eq_right (not_le_of_gt (uIoc_of_le hTM.le ▸ hs).1)).symm
    have hvs_int : IntervalIntegrable vs volume 0 M := hvs_int1.trans hvs_int2
    have hvs_rep : ∀ t ∈ Icc 0 M, θs t = θs 0 + ∫ s in (0 : ℝ)..t, vs s := fun t ht ↦ by
      rw [show θs 0 = θ 0 from ite_eq_left hT]
      by_cases htT : t ≤ T
      · have heq : ∫ s in (0 : ℝ)..t, vs s = ∫ s in (0 : ℝ)..t, v s :=
          intervalIntegral.integral_congr fun s hs ↦
            ite_eq_left ((uIcc_of_le ht.1 ▸ hs).2.trans htT)
        rw [show θs t = θ t from ite_eq_left htT, heq]
        exact hrep t ⟨ht.1, htT⟩
      · have hTt : T < t := lt_of_not_ge htT
        have hsub2 : uIcc T t ⊆ uIcc T M :=
          uIcc_of_le hTt.le ▸ uIcc_of_le hTM.le ▸ Icc_subset_Icc_right ht.2
        have hsplit := intervalIntegral.integral_add_adjacent_intervals
          hvs_int1 (hvs_int2.mono_set hsub2)
        have hi1 : ∫ s in (0 : ℝ)..T, vs s = ∫ s in (0 : ℝ)..T, v s :=
          intervalIntegral.integral_congr fun s hs ↦ ite_eq_left (uIcc_of_le hT ▸ hs).2
        have hi2 : ∫ s in T..t, vs s = 0 := by
          rw [← intervalIntegral.integral_zero (a := T) (b := t)]
          exact intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs ↦
            ite_eq_right (not_le_of_gt (uIoc_of_le hTt.le ▸ hs).1))
        rw [show θs t = θ T from ite_eq_right htT, ← hsplit, hi1, hi2, add_zero]
        exact hrep T ⟨hT, le_rfl⟩
    refine ⟨vs, hvs_int, hvs_rep, ?_⟩
    have h0mem : (0 : ParamSpace p) ∈ clarkeGradSubdiff (lossFun p) (θ T) := by
      rw [← reluZeroGrad_eq_zero_of_nonpos hdead]
      exact reluZeroGrad_mem_clarkeGradSubdiff (θ T)
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hae] with t ht htmem
    by_cases htT : t ≤ T
    · simp only [vs, ite_eq_left htT]
      exact ht ⟨htmem.1, htT⟩
    · simp only [vs, ite_eq_right htT, neg_zero]
      exact h0mem

private lemma no_continuation_local {θ : ℝ → ParamSpace p} (hθ : IsClarkeTrajectory p θ)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (hz : preact p (θ t₀) 0 0 = 0)
    (hoff : ∀ a b : ZMod p, (a, b) ≠ (0, 0) → preact p (θ t₀) a b < 0)
    (hkink : 0 < kinkSlope p 0 (wPart p (θ t₀))) :
    ∃ τ > 0, ∀ t ∈ Icc t₀ (t₀ + τ), θ t = θ t₀ := by
  have hcont_Ici : ContinuousOn θ (Ici 0) := (isClarkeTrajectory_iff.mp hθ).1
  have hθ_at : ContinuousWithinAt θ (Ici t₀) t₀ :=
    (hcont_Ici t₀ ht₀).mono (Ici_subset_Ici.mpr ht₀)
  have hkink_cont : Continuous (fun η : ParamSpace p ↦ kinkSlope p 0 (wPart p η)) := by
    have : (fun η : ParamSpace p ↦ kinkSlope p 0 (wPart p η)) =
        fun η ↦ meanWeight p (wPart p η) - wPart p η 0 := by
      ext η; simp [kinkSlope_def]
    rw [this]
    exact (continuous_meanWeight.comp (wPart p).continuous).sub
      ((EuclideanSpace.proj 0).continuous.comp (wPart p).continuous)
  have hkink_ev : ∀ᶠ t in 𝓝[Ici t₀] t₀, 0 < kinkSlope p 0 (wPart p (θ t)) :=
    (hkink_cont.continuousAt.tendsto.comp hθ_at).eventually (Ioi_mem_nhds hkink)
  have hoff_ev : ∀ᶠ t in 𝓝[Ici t₀] t₀,
      ∀ a b : ZMod p, (a, b) ≠ (0, 0) → preact p (θ t) a b < 0 := by
    rw [eventually_all]; intro a; rw [eventually_all]; intro b
    by_cases hab : (a, b) = (0, 0)
    · exact Eventually.of_forall fun _ h ↦ absurd hab h
    · exact ((continuous_preact a b).continuousAt.tendsto.comp hθ_at).eventually
        (Iio_mem_nhds (hoff a b hab)) |>.mono fun _ h _ ↦ h
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp (hoff_ev.and hkink_ev)
  let τ : ℝ := δ / 2
  have hτ : 0 < τ := half_pos hδ
  refine ⟨τ, hτ, ?_⟩
  have hloc : ∀ t ∈ Icc t₀ (t₀ + τ),
      (∀ a b : ZMod p, (a, b) ≠ (0, 0) → preact p (θ t) a b < 0) ∧
      0 < kinkSlope p 0 (wPart p (θ t)) := fun t ht ↦ hball ⟨by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    have hle : t - t₀ ≤ δ / 2 := by dsimp only [τ] at ht; linarith [ht.2]
    linarith, ht.1⟩
  have hTpos : 0 < t₀ + τ := by linarith
  obtain ⟨v, hv_int, hrep, hae⟩ := (isClarkeTrajectory_iff.mp hθ).2 (t₀ + τ) hTpos
  have hv_diff : ∀ {t₁ t₂ : ℝ}, t₁ ∈ Icc t₀ (t₀ + τ) → t₂ ∈ Icc t₀ (t₀ + τ) → t₁ ≤ t₂ →
      θ t₂ - θ t₁ = ∫ r in t₁..t₂, v r := fun {t₁ t₂} ht₁ ht₂ h12 ↦ by
    have ht1_0 : 0 ≤ t₁ := ht₀.trans ht₁.1
    have ht2_0 : 0 ≤ t₂ := ht₀.trans ht₂.1
    have hsub1 : uIcc 0 t₁ ⊆ uIcc 0 (t₀ + τ) :=
      uIcc_of_le ht1_0 ▸ uIcc_of_le hTpos.le ▸ Icc_subset_Icc_right ht₁.2
    have hsub2 : uIcc t₁ t₂ ⊆ uIcc 0 (t₀ + τ) :=
      uIcc_of_le h12 ▸ uIcc_of_le hTpos.le ▸ Icc_subset_Icc ht1_0 ht₂.2
    rw [hrep t₂ ⟨ht2_0, ht₂.2⟩, hrep t₁ ⟨ht1_0, ht₁.2⟩, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hv_int.mono_set hsub1) (hv_int.mono_set hsub2), add_sub_cancel_left]
  let s : ℝ → ℝ := fun t ↦ preact p (θ t) 0 0
  have hs_cont : ContinuousOn s (Icc t₀ (t₀ + τ)) :=
    (continuous_preact 0 0).comp_continuousOn
      (hcont_Ici.mono fun _ (ht : _ ∈ Icc t₀ (t₀ + τ)) ↦ ht₀.trans ht.1)
  have hs_diff : ∀ {t₁ t₂ : ℝ}, t₁ ∈ Icc t₀ (t₀ + τ) → t₂ ∈ Icc t₀ (t₀ + τ) → t₁ ≤ t₂ →
      s t₂ - s t₁ = ∫ r in t₁..t₂, preact p (v r) 0 0 := fun {t₁ t₂} ht₁ ht₂ h12 ↦ by
    have hsub : uIcc t₁ t₂ ⊆ uIcc 0 (t₀ + τ) :=
      uIcc_of_le h12 ▸ uIcc_of_le hTpos.le ▸ Icc_subset_Icc (ht₀.trans ht₁.1) ht₂.2
    calc s t₂ - s t₁
        = preactCLM p 0 0 (θ t₂ - θ t₁) := by simp [s, preactCLM_apply, map_sub]
      _ = preactCLM p 0 0 (∫ r in t₁..t₂, v r) := by rw [hv_diff ht₁ ht₂ h12]
      _ = ∫ r in t₁..t₂, preactCLM p 0 0 (v r) :=
          ((preactCLM p 0 0).intervalIntegral_comp_comm (hv_int.mono_set hsub)).symm
      _ = ∫ r in t₁..t₂, preact p (v r) 0 0 := by simp_rw [preactCLM_apply]
  have hsub_tot : Icc t₀ (t₀ + τ) ⊆ Icc 0 (t₀ + τ) := Icc_subset_Icc_left ht₀
  have hgate_ae : ∀ᵐ r ∂(volume.restrict (Icc t₀ (t₀ + τ))),
      -v r ∈ clarkeGradSubdiff (lossFun p) (θ r) :=
    ae_restrict_of_ae_restrict_of_subset hsub_tot hae
  have hpointwise : ∀ r ∈ Icc t₀ (t₀ + τ), -v r ∈ clarkeGradSubdiff (lossFun p) (θ r) →
      (0 < s r → preact p (v r) 0 0 < 0) ∧
      (s r = 0 → preact p (v r) 0 0 ≤ 0 ∧
        (preact p (v r) 0 0 = 0 → v r = 0)) ∧
      (s r < 0 → v r = 0 ∧ preact p (v r) 0 0 = 0) := fun r hr hmem ↦ by
    obtain ⟨α, hα, hveq⟩ := clarkeGradSubdiff_lossFun_subset hmem
    have hred : -v r = gateSubgrad p (θ r) α 0 0 := by
      rw [hveq, Finset.sum_eq_single (0 : ZMod p)]
      · rw [Finset.sum_eq_single (0 : ZMod p)]
        · intro b _ hb0
          have hn := (hloc r hr).1 0 b (fun h ↦ hb0 (congrArg Prod.snd h))
          rw [gateSubgrad_def, ite_eq_right hn.not_gt, ite_eq_right hn.ne]
        · intro h; exact absurd (Finset.mem_univ 0) h
      · intro a _ ha0
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        have hn := (hloc r hr).1 a b (fun h ↦ ha0 (congrArg Prod.fst h))
        rw [gateSubgrad_def, ite_eq_right hn.not_gt, ite_eq_right hn.ne]
      · intro h; exact absurd (Finset.mem_univ 0) h
    have hv_eq : v r = -gateSubgrad p (θ r) α 0 0 := neg_eq_iff_eq_neg.mp hred
    have hp_pos : (0 : ℝ) < (p : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr (NeZero.pos p)) 2
    refine ⟨fun hspos ↦ ?_, fun hsz ↦ ?_, fun hsneg ↦ ?_⟩
    · have hgs : gateSubgrad p (θ r) α 0 0 = gateGrad p 0 0 (s r) (wPart p (θ r)) := by
        rw [gateSubgrad_def]; exact ite_eq_left hspos
      have hpre_v : preact p (v r) 0 0 =
          -(2 * ((p : ℝ) ^ 2)⁻¹ * lossSlope p 0 (s r) (wPart p (θ r))) := by
        rw [hv_eq, hgs, gateGrad_def, preact_def]
        simp only [map_neg, map_smul, uPart_mkParam, vPart_mkParam, PiLp.neg_apply,
          PiLp.smul_apply, smul_eq_mul, eVec_apply, ite_true, mul_one, add_zero]
        ring
      have hslope_pos : 0 < lossSlope p 0 (s r) (wPart p (θ r)) :=
        lt_of_lt_of_le (hloc r hr).2 (kinkSlope_le_lossSlope_of_nonneg 0 hspos.le (wPart p (θ r)))
      rw [hpre_v]
      exact neg_lt_zero.mpr (mul_pos (mul_pos two_pos (inv_pos.mpr hp_pos)) hslope_pos)
    · have hpre_z : preact p (θ r) 0 0 = 0 := hsz
      have hgs : gateSubgrad p (θ r) α 0 0 =
          ((p : ℝ) ^ 2)⁻¹ • mkParam p
            ((α 0 0 * kinkSlope p 0 (wPart p (θ r))) • eVec p 0)
            ((α 0 0 * kinkSlope p 0 (wPart p (θ r))) • eVec p 0) 0 := by
        rw [gateSubgrad_def, ite_eq_right (not_lt_of_ge hpre_z.le), ite_eq_left hpre_z, add_zero]
      have hscal : v r =
          (-(((p : ℝ) ^ 2)⁻¹ * α 0 0 * kinkSlope p 0 (wPart p (θ r)))) •
            mkParam p (eVec p 0) (eVec p 0) 0 := by
        rw [hv_eq, hgs]
        apply eq_of_parts_eq <;> simp [neg_smul, smul_smul, mul_assoc]
      have hpre_v : preact p (v r) 0 0 =
          2 * (-(((p : ℝ) ^ 2)⁻¹ * α 0 0 * kinkSlope p 0 (wPart p (θ r)))) := by
        rw [hscal, preact_def]
        simp only [map_smul, uPart_mkParam, vPart_mkParam, PiLp.smul_apply, smul_eq_mul,
          eVec_apply, ite_true, mul_one]
        ring
      refine ⟨?_, fun h0 ↦ ?_⟩
      · rw [hpre_v]
        have ha0 := (hα 0 0).1; have hk0 := (hloc r hr).2.le
        nlinarith [inv_nonneg.mpr hp_pos.le, mul_nonneg ha0 hk0]
      · have hc0 : -(((p : ℝ) ^ 2)⁻¹ * α 0 0 * kinkSlope p 0 (wPart p (θ r))) = 0 := by linarith
        rw [hscal, hc0, zero_smul]
    · have h1 : v r = 0 := by
        rw [hv_eq, gateSubgrad_def, ite_eq_right hsneg.not_gt, ite_eq_right hsneg.ne, neg_zero]
      exact ⟨h1, by simp [h1, preact_def]⟩
  have hs_le : ∀ t ∈ Icc t₀ (t₀ + τ), s t ≤ 0 := fun t₂ ht₂ ↦ by
    by_contra! hs2
    let S_le : Set ℝ := {t ∈ Icc t₀ t₂ | s t ≤ 0}
    have hS_ne : S_le.Nonempty := ⟨t₀, ⟨le_rfl, ht₂.1⟩, hz.le⟩
    have hS_closed : IsClosed S_le :=
      (hs_cont.mono (Icc_subset_Icc_right ht₂.2)).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Iic
    let t₁ : ℝ := sSup S_le
    have ht1_mem : t₁ ∈ S_le := hS_closed.csSup_mem hS_ne (bddAbove_Icc.mono (sep_subset _ _))
    have h12 : t₁ < t₂ := lt_of_le_of_ne ht1_mem.1.2 fun h ↦ by linarith [h ▸ ht1_mem.2]
    have hs_pos_ioc : ∀ r ∈ Ioc t₁ t₂, 0 < s r := fun r hr ↦ by
      by_contra! hrle
      have hrS : r ∈ S_le := ⟨⟨ht1_mem.1.1.trans hr.1.le, hr.2⟩, hrle⟩
      exact absurd (le_csSup (bddAbove_Icc.mono (sep_subset _ _)) hrS) (not_le_of_gt hr.1)
    have hsub_ioc : Ioc t₁ t₂ ⊆ Icc t₀ (t₀ + τ) :=
      Ioc_subset_Icc_self.trans (Icc_subset_Icc ht1_mem.1.1 ht₂.2)
    have hae_neg : ∀ᵐ r ∂(volume.restrict (Ioc t₁ t₂)), preact p (v r) 0 0 ≤ 0 := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hgate_ae] with r hrmem hrioc
      exact ((hpointwise r (hsub_ioc hrioc) (hrmem (hsub_ioc hrioc))).1 (hs_pos_ioc r hrioc)).le
    have hint_le : ∫ r in t₁..t₂, preact p (v r) 0 0 ≤ 0 := by
      rw [intervalIntegral.integral_of_le h12.le,
        ← MeasureTheory.integral_zero (μ := volume.restrict (Ioc t₁ t₂)) (G := ℝ)]
      have hi_int : Integrable (fun r ↦ preact p (v r) 0 0) (volume.restrict (Ioc t₁ t₂)) := by
        have hsub_u : uIcc t₁ t₂ ⊆ uIcc 0 (t₀ + τ) :=
          uIcc_of_le h12.le ▸ uIcc_of_le hTpos.le ▸ Icc_subset_Icc
            (ht₀.trans ht1_mem.1.1) ht₂.2
        have h1 := (preactCLM p 0 0).integrable_comp
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le h12.le).mp (hv_int.mono_set hsub_u))
        simpa only [Function.comp_def, preactCLM_apply] using h1
      exact integral_mono_ae hi_int (integrable_zero _ _ _) hae_neg
    have hdiff_pos : 0 < s t₂ - s t₁ := by linarith [ht1_mem.2]
    rw [hs_diff ⟨ht1_mem.1.1, ht1_mem.1.2.trans ht₂.2⟩ ht₂ h12.le] at hdiff_pos
    linarith
  have hs_ge : ∀ t ∈ Icc t₀ (t₀ + τ), 0 ≤ s t := fun t₂ ht₂ ↦ by
    by_contra! hs2
    let S_ge : Set ℝ := {t ∈ Icc t₀ t₂ | 0 ≤ s t}
    have hS_ne : S_ge.Nonempty := ⟨t₀, ⟨le_rfl, ht₂.1⟩, hz.symm.le⟩
    have hS_closed : IsClosed S_ge :=
      (hs_cont.mono (Icc_subset_Icc_right ht₂.2)).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Ici
    let t₁ : ℝ := sSup S_ge
    have ht1_mem : t₁ ∈ S_ge := hS_closed.csSup_mem hS_ne (bddAbove_Icc.mono (sep_subset _ _))
    have h12 : t₁ < t₂ := lt_of_le_of_ne ht1_mem.1.2 fun h ↦ by linarith [h ▸ ht1_mem.2]
    have hs_neg_ioc : ∀ r ∈ Ioc t₁ t₂, s r < 0 := fun r hr ↦ by
      by_contra! hrge
      have hrS : r ∈ S_ge := ⟨⟨ht1_mem.1.1.trans hr.1.le, hr.2⟩, hrge⟩
      exact absurd (le_csSup (bddAbove_Icc.mono (sep_subset _ _)) hrS) (not_le_of_gt hr.1)
    have hsub_ioc : Ioc t₁ t₂ ⊆ Icc t₀ (t₀ + τ) :=
      Ioc_subset_Icc_self.trans (Icc_subset_Icc ht1_mem.1.1 ht₂.2)
    have hae_z : ∀ᵐ r ∂(volume.restrict (Ioc t₁ t₂)), preact p (v r) 0 0 = 0 := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hgate_ae] with r hrmem hrioc
      exact ((hpointwise r (hsub_ioc hrioc) (hrmem (hsub_ioc hrioc))).2.2
        (hs_neg_ioc r hrioc)).2
    have hint_z : ∫ r in t₁..t₂, preact p (v r) 0 0 = 0 := by
      rw [intervalIntegral.integral_of_le h12.le, integral_congr_ae hae_z]; simp
    rw [← hs_diff ⟨ht1_mem.1.1, ht1_mem.1.2.trans ht₂.2⟩ ht₂ h12.le] at hint_z
    linarith [ht1_mem.2]
  have hs_z : ∀ t ∈ Icc t₀ (t₀ + τ), s t = 0 := fun t ht ↦ le_antisymm (hs_le t ht) (hs_ge t ht)
  intro t ht
  have hsub_ioc : Ioc t₀ t ⊆ Icc t₀ (t₀ + τ) :=
    Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
  have hae_nonneg : ∀ᵐ r ∂(volume.restrict (Ioc t₀ t)), 0 ≤ -preact p (v r) 0 0 := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hgate_ae] with r hrmem hrioc
    have hpre_le := ((hpointwise r (hsub_ioc hrioc) (hrmem (hsub_ioc hrioc))).2.1
      (hs_z r (hsub_ioc hrioc))).1
    linarith
  have hi_int : Integrable (fun r ↦ -preact p (v r) 0 0) (volume.restrict (Ioc t₀ t)) := by
    have hsub_u : uIcc t₀ t ⊆ uIcc 0 (t₀ + τ) :=
      uIcc_of_le ht.1 ▸ uIcc_of_le hTpos.le ▸ Icc_subset_Icc ht₀ ht.2
    have h1 : Integrable (fun r ↦ preact p (v r) 0 0) (volume.restrict (Ioc t₀ t)) := by
      simpa only [Function.comp_def, preactCLM_apply] using
        (preactCLM p 0 0).integrable_comp
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp (hv_int.mono_set hsub_u))
    exact h1.neg
  have hint_z : ∫ r in Ioc t₀ t, -preact p (v r) 0 0 = 0 := by
    rw [← intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_neg,
      ← hs_diff ⟨le_rfl, by linarith⟩ ht ht.1, hs_z t ht, hs_z t₀ ⟨le_rfl, by linarith⟩]
    ring
  have hae_p0 : ∀ᵐ r ∂(volume.restrict (Ioc t₀ t)), preact p (v r) 0 0 = 0 := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hae_nonneg hi_int).mp hint_z] with r hr
    dsimp only [Pi.zero_apply] at hr; linarith
  have hae_v0 : ∀ᵐ r ∂(volume.restrict (Ioc t₀ t)), v r = 0 := by
    rw [ae_restrict_iff' measurableSet_Ioc] at hae_p0 ⊢
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hgate_ae, hae_p0] with r hrmem hp0 hrioc
    exact ((hpointwise r (hsub_ioc hrioc) (hrmem (hsub_ioc hrioc))).2.1
      (hs_z r (hsub_ioc hrioc))).2 (hp0 hrioc)
  have hdiff0 : θ t - θ t₀ = 0 := by
    rw [hv_diff ⟨le_rfl, by linarith⟩ ht ht.1, intervalIntegral.integral_of_le ht.1,
      integral_congr_ae hae_v0]; simp
  exact sub_eq_zero.mp hdiff0

/-- **No-Continuation Lemma (`lem:app-no-continuation`)**: any Clarke trajectory hitting the
central kink `(0, 0)` with all off-central gates strictly negative and positive kink slope `γ₀ > 0`
remains frozen forever for `t ≥ T`. -/
theorem lem_app_no_continuation {θ : ℝ → ParamSpace p} (hθ : IsClarkeTrajectory p θ)
    {T : ℝ} (hT : 0 ≤ T) (hz : preact p (θ T) 0 0 = 0)
    (hoff : ∀ a b : ZMod p, (a, b) ≠ (0, 0) → preact p (θ T) a b < 0)
    (hkink : 0 < kinkSlope p 0 (wPart p (θ T))) :
    ∀ t ≥ T, θ t = θ T := by
  by_contra! hne
  let D : Set ℝ := {t : ℝ | T ≤ t ∧ θ t ≠ θ T}
  have hD_ne : D.Nonempty := by obtain ⟨t, ht1, ht2⟩ := hne; exact ⟨t, ht1, ht2⟩
  have hD_bdd : BddBelow D := ⟨T, fun _ h ↦ h.1⟩
  let t₀ : ℝ := sInf D
  have hTt₀ : T ≤ t₀ := le_csInf hD_ne fun _ h ↦ h.1
  have hcont : ContinuousOn θ (Ici T) :=
    (isClarkeTrajectory_iff.mp hθ).1.mono (Ici_subset_Ici.mpr hT)
  have hθt₀ : θ t₀ = θ T := by
    rcases eq_or_lt_of_le hTt₀ with h_eq | h_lt
    · rw [← h_eq]
    · have hev : θ =ᶠ[𝓝[<] t₀] fun _ ↦ θ T :=
        Filter.Eventually.mono (Ico_mem_nhdsLT h_lt) fun t ht ↦ by
          by_contra! hneq
          exact absurd (csInf_le hD_bdd ⟨ht.1, hneq⟩) (not_le_of_gt ht.2)
      have htend : Tendsto θ (𝓝[<] t₀) (𝓝 (θ t₀)) :=
        (hcont.continuousAt (Ici_mem_nhds h_lt)).tendsto.mono_left nhdsWithin_le_nhds
      exact tendsto_nhds_unique (htend.congr' hev) tendsto_const_nhds
  obtain ⟨τ, hτ, hconst⟩ := no_continuation_local hθ (hT.trans hTt₀)
    (hθt₀ ▸ hz) (hθt₀ ▸ hoff) (hθt₀ ▸ hkink)
  have hlb : t₀ + τ ∈ lowerBounds D := fun t ht ↦ by
    by_contra! hlt
    exact absurd (hconst t ⟨csInf_le hD_bdd ht, hlt.le⟩) (by rw [hθt₀]; exact ht.2)
  linarith [le_csInf hD_ne hlb]

/-- Along `[0, T]`, if every zero-preactivation gate of a Clarke trajectory `θ₁` has positive kink
slope, then any other Clarke trajectory `θ₂` starting at `θ₁ 0` agrees with `θ₁` on `[0, T]`. -/
theorem eqOn_of_kinkPos_isClarkeTrajectory {T : ℝ} (_hT : 0 ≤ T)
    {θ₁ θ₂ : ℝ → ParamSpace p} (h₁ : IsClarkeTrajectory p θ₁) (h₂ : IsClarkeTrajectory p θ₂)
    (h0 : θ₁ 0 = θ₂ 0)
    (hkink : ∀ t ∈ Icc 0 T, ∀ a b : ZMod p,
      preact p (θ₁ t) a b = 0 → 0 < kinkSlope p (a + b) (wPart p (θ₁ t))) :
    ∀ t ∈ Icc 0 T, θ₁ t = θ₂ t := by
  by_contra! hne
  let S : Set ℝ := {t ∈ Icc 0 T | θ₁ t ≠ θ₂ t}
  have hS_ne : S.Nonempty := by obtain ⟨t, ht1, ht2⟩ := hne; exact ⟨t, ht1, ht2⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ h ↦ h.1.1⟩
  let t₀ : ℝ := sInf S
  have ht₀_ge : 0 ≤ t₀ := le_csInf hS_ne fun _ h ↦ h.1.1
  have ht₀_le : t₀ ≤ T := csInf_le hS_bdd hS_ne.some_mem |>.trans hS_ne.some_mem.1.2
  have hc₁ : ContinuousOn θ₁ (Ici 0) := (isClarkeTrajectory_iff.mp h₁).1
  have hc₂ : ContinuousOn θ₂ (Ici 0) := (isClarkeTrajectory_iff.mp h₂).1
  have hθt₀ : θ₁ t₀ = θ₂ t₀ := by
    rcases eq_or_lt_of_le ht₀_ge with h0eq | h_lt
    · rw [← h0eq]; exact h0
    · have hev : θ₁ =ᶠ[𝓝[<] t₀] θ₂ :=
        Filter.Eventually.mono (Ico_mem_nhdsLT h_lt) fun t ht ↦ by
          by_contra! hneq
          exact absurd (csInf_le hS_bdd ⟨⟨ht.1, ht.2.le.trans ht₀_le⟩, hneq⟩) (not_le_of_gt ht.2)
      have ht1 : Tendsto θ₁ (𝓝[<] t₀) (𝓝 (θ₁ t₀)) :=
        (hc₁.continuousAt (Ici_mem_nhds h_lt)).tendsto.mono_left nhdsWithin_le_nhds
      have ht2 : Tendsto θ₂ (𝓝[<] t₀) (𝓝 (θ₂ t₀)) :=
        (hc₂.continuousAt (Ici_mem_nhds h_lt)).tendsto.mono_left nhdsWithin_le_nhds
      exact tendsto_nhds_unique ht1 (ht2.congr' hev.symm)
  rcases eq_or_lt_of_le ht₀_le with hTeq | ht₀_lt
  · obtain ⟨⟨_, ht2⟩, hneq⟩ := hS_ne.some_mem
    have hge : t₀ ≤ hS_ne.some := csInf_le hS_bdd hS_ne.some_mem
    exact absurd hθt₀ (by rw [show t₀ = hS_ne.some by linarith]; exact hneq)
  obtain ⟨r, hr, C, _, hsem⟩ := isSemiconvexOn_nhds_lossFun (hkink t₀ ⟨ht₀_ge, ht₀_le⟩)
  have hev₁ : ∀ᶠ t in 𝓝[Ici t₀] t₀, θ₁ t ∈ ball (θ₁ t₀) r :=
    ((hc₁ t₀ ht₀_ge).mono (Ici_subset_Ici.mpr ht₀_ge)).eventually (ball_mem_nhds _ hr)
  have hev₂ : ∀ᶠ t in 𝓝[Ici t₀] t₀, θ₂ t ∈ ball (θ₁ t₀) r := by
    rw [hθt₀]
    exact ((hc₂ t₀ ht₀_ge).mono (Ici_subset_Ici.mpr ht₀_ge)).eventually (ball_mem_nhds _ hr)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp (hev₁.and hev₂)
  let τ : ℝ := min (δ / 2) (T - t₀)
  have hτ : 0 < τ := lt_min (half_pos hδ) (sub_pos.mpr ht₀_lt)
  have hshift : ∀ {θ : ℝ → ParamSpace p}, IsClarkeTrajectory p θ →
      IsDiffInclusionSolOn (clarkeGradSubdiff (lossFun p)) τ (fun s ↦ θ (t₀ + s)) := by
    intro θ hθ
    have htτ_pos : 0 < t₀ + τ := add_pos_of_nonneg_of_pos ht₀_ge hτ
    have htτ : 0 ≤ t₀ + τ := htτ_pos.le
    obtain ⟨v, hv_int, hrep, hae⟩ := (isClarkeTrajectory_iff.mp hθ).2 (t₀ + τ) htτ_pos
    refine ⟨fun s ↦ v (t₀ + s), ?_, fun s hs ↦ ?_, ?_⟩
    · have hsub : uIcc t₀ (t₀ + τ) ⊆ uIcc 0 (t₀ + τ) := by
        rw [uIcc_of_le (le_add_of_nonneg_right hτ.le), uIcc_of_le htτ]
        exact Icc_subset_Icc_left ht₀_ge
      have hi := (hv_int.mono_set hsub).comp_add_left t₀
      simpa only [sub_self, add_sub_cancel_left] using hi
    · have ht0_le : t₀ ≤ t₀ + τ := le_add_of_nonneg_right hτ.le
      have hs_le : t₀ ≤ t₀ + s := le_add_of_nonneg_right hs.1
      have hts_le : t₀ + s ≤ t₀ + τ := add_le_add_right hs.2 t₀
      have hsub1 : uIcc 0 t₀ ⊆ uIcc 0 (t₀ + τ) := by
        rw [uIcc_of_le ht₀_ge, uIcc_of_le htτ]
        exact Icc_subset_Icc_right ht0_le
      have hsub2 : uIcc t₀ (t₀ + s) ⊆ uIcc 0 (t₀ + τ) := by
        rw [uIcc_of_le hs_le, uIcc_of_le htτ]
        exact Icc_subset_Icc ht₀_ge hts_le
      dsimp only
      rw [add_zero, hrep (t₀ + s) ⟨ht₀_ge.trans hs_le, hts_le⟩, hrep t₀ ⟨ht₀_ge, ht0_le⟩]
      have hcomp := intervalIntegral.integral_comp_add_left v t₀ (a := 0) (b := s)
      rw [add_zero] at hcomp
      rw [hcomp, add_assoc, intervalIntegral.integral_add_adjacent_intervals
        (hv_int.mono_set hsub1) (hv_int.mono_set hsub2)]
    · have hmp : MeasurePreserving (fun s : ℝ ↦ t₀ + s)
          (volume.restrict (Icc 0 τ)) (volume.restrict (Icc t₀ (t₀ + τ))) := by
        have hpre : (fun s : ℝ ↦ t₀ + s) ⁻¹' Icc t₀ (t₀ + τ) = Icc 0 τ := by
          ext s; simp [mem_Icc]
        simpa only [hpre] using
          (measurePreserving_add_left (volume : Measure ℝ) t₀).restrict_preimage
            (s := Icc t₀ (t₀ + τ)) measurableSet_Icc
      have hsub_icc : Icc t₀ (t₀ + τ) ⊆ Icc 0 (t₀ + τ) := Icc_subset_Icc_left ht₀_ge
      exact hmp.quasiMeasurePreserving.ae (ae_restrict_of_ae_restrict_of_subset hsub_icc hae)
  have hmem₁ : ∀ s ∈ Icc 0 τ, θ₁ (t₀ + s) ∈ ball (θ₁ t₀) r := fun s hs ↦ by
    have hdist : t₀ + s ∈ ball t₀ δ := by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_nonneg hs.1]
      exact hs.2.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ))
    exact (hball ⟨hdist, mem_Ici.mpr (le_add_of_nonneg_right hs.1)⟩).1
  have hmem₂ : ∀ s ∈ Icc 0 τ, θ₂ (t₀ + s) ∈ ball (θ₁ t₀) r := fun s hs ↦ by
    have hdist : t₀ + s ∈ ball t₀ δ := by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_nonneg hs.1]
      exact hs.2.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ))
    exact (hball ⟨hdist, mem_Ici.mpr (le_add_of_nonneg_right hs.1)⟩).2
  have heq := eqOn_of_isSemiconvexOn_diffInclusionSolOn isOpen_ball hsem
    (fun θ _ ↦ isLocallyLipschitzAt_lossFun θ) hτ.le (hshift h₁) (hshift h₂)
    hmem₁ hmem₂ (by simp only [add_zero]; exact hθt₀)
  have hlb : t₀ + τ ∈ lowerBounds S := fun t ht ↦ by
    by_contra! hlt
    have hs_mem : t - t₀ ∈ Icc 0 τ := ⟨sub_nonneg.mpr (csInf_le hS_bdd ht), by linarith⟩
    have h1 := heq (t - t₀) hs_mem
    simp only [add_sub_cancel] at h1
    exact absurd h1 ht.2
  linarith [le_csInf hS_ne hlb]

end NoContinuationAndUniqueness

section SmoothODETools

/-- `ODE.radialRetract R` is globally `2`-Lipschitz on any normed space whenever `0 ≤ R`. -/
theorem lipschitzWith_radialRetract {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 ≤ R) : LipschitzWith 2 (radialRetract (H := E) R) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_ofNat, dist_eq_norm, dist_eq_norm]
  have hhalf : ∀ a b : E, ‖a‖ ≤ R → R < ‖b‖ →
      ‖radialRetract R a - radialRetract R b‖ ≤ 2 * ‖a - b‖ := fun a b ha hb ↦ by
    have hb_pos : 0 < ‖b‖ := lt_of_le_of_lt hR hb
    rw [radialRetract_eq_self_of_le ha, radialRetract_def, ite_eq_right (not_le_of_gt hb)]
    have hdiff : a - (R / ‖b‖) • b = (a - b) + (1 - R / ‖b‖) • b := by
      rw [sub_smul, one_smul]; abel
    have h1 : 0 ≤ 1 - R / ‖b‖ := sub_nonneg.mpr ((div_le_one hb_pos).mpr hb.le)
    have hsmul : ‖(1 - R / ‖b‖) • b‖ = ‖b‖ - R := by
      rw [norm_smul, Real.norm_of_nonneg h1, sub_mul, one_mul, div_mul_cancel₀ _ hb_pos.ne']
    have hnb : ‖b‖ - R ≤ ‖a - b‖ := by
      have := norm_sub_norm_le b a
      rw [norm_sub_rev b a] at this; linarith
    rw [hdiff]; exact (norm_add_le _ _).trans (by rw [hsmul]; linarith)
  by_cases hx : ‖x‖ ≤ R <;> by_cases hy : ‖y‖ ≤ R
  · rw [radialRetract_eq_self_of_le hx, radialRetract_eq_self_of_le hy]
    linarith [norm_nonneg (x - y)]
  · exact hhalf x y hx (lt_of_not_ge hy)
  · rw [norm_sub_rev, norm_sub_rev x y]; exact hhalf y x hy (lt_of_not_ge hx)
  · have hx_lt : R < ‖x‖ := lt_of_not_ge hx
    have hy_lt : R < ‖y‖ := lt_of_not_ge hy
    have hx_pos : 0 < ‖x‖ := lt_of_le_of_lt hR hx_lt
    have hy_pos : 0 < ‖y‖ := lt_of_le_of_lt hR hy_lt
    rw [radialRetract_def, ite_eq_right hx, radialRetract_def, ite_eq_right hy]
    have hsplit : (R / ‖x‖) • x - (R / ‖y‖) • y =
        (R / ‖x‖) • (x - y) + (R / ‖x‖ - R / ‖y‖) • y := by
      rw [smul_sub, sub_smul]; abel
    have h1 : ‖(R / ‖x‖) • (x - y)‖ ≤ ‖x - y‖ := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR hx_pos.le)]
      exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hx_pos).mpr hx_lt.le)
    have h2 : ‖(R / ‖x‖ - R / ‖y‖) • y‖ ≤ ‖x - y‖ := by
      rw [norm_smul, Real.norm_eq_abs,
        show R / ‖x‖ - R / ‖y‖ = R * (‖y‖ - ‖x‖) / (‖x‖ * ‖y‖) by field_simp,
        abs_div, abs_mul, abs_mul, abs_of_nonneg hR, abs_of_pos hx_pos, abs_of_pos hy_pos,
        show R * |‖y‖ - ‖x‖| / (‖x‖ * ‖y‖) * ‖y‖ = (R / ‖x‖) * |‖y‖ - ‖x‖| by
          field_simp [hx_pos.ne', hy_pos.ne']]
      refine (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one hx_pos).mpr hx_lt.le)).trans ?_
      rw [abs_sub_comm]; exact abs_norm_sub_norm_le x y
    rw [hsplit]; exact (norm_add_le _ _).trans (by linarith)

/-- Any `C¹` map on a finite-dimensional normed space is Lipschitz on every closed ball
`closedBall 0 R`. -/
theorem lipschitzOnWith_closedBall_of_contDiff {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : E → F} (hG : ContDiff ℝ 1 G) (R : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K G (closedBall 0 R) := by
  by_cases hR : R < 0
  · refine ⟨0, ?_⟩
    intro x hx; rw [mem_closedBall_zero_iff] at hx
    exact absurd (hx.trans_lt hR) (not_lt_of_ge (norm_nonneg x))
  · have hR0 : 0 ≤ R := not_lt.mp hR
    have hne : (closedBall (0 : E) R).Nonempty := ⟨0, mem_closedBall_self hR0⟩
    have hcont : Continuous fun x : E ↦ ‖fderiv ℝ G x‖₊ :=
      (hG.continuous_fderiv one_ne_zero).nnNorm
    obtain ⟨x₀, _, hx₀⟩ := (isCompact_closedBall (0 : E) R).exists_isMaxOn hne hcont.continuousOn
    exact ⟨‖fderiv ℝ G x₀‖₊, (convex_closedBall (0 : E) R).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun x _ ↦ hG.differentiable one_ne_zero x) (fun x hx ↦ hx₀ hx)⟩

/-- Finite-horizon ODE existence on `[0, T]` (`0 ≤ T`) for locally Lipschitz linear-growth vector
fields on any Banach space. -/
theorem exists_odeSol_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {G : E → E} (hLip : ∀ R ≥ 0, ∃ K : ℝ≥0, LipschitzOnWith K G (closedBall 0 R))
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hGrow : ∀ x : E, ‖G x‖ ≤ C * ‖x‖ + D)
    {T : ℝ} (hT : 0 ≤ T) (x₀ : E) :
    ∃ γ : ℝ → E, γ 0 = x₀ ∧ Continuous γ ∧ ∀ t ∈ Icc 0 T, HasDerivAt γ (G (γ t)) t := by
  let T₁ : ℝ := T + 1
  have hT₁ : 0 < T₁ := by positivity
  let R : ℝ := (‖x₀‖ + D * T₁ + 1) * Real.exp (C * T₁)
  have hR0 : 0 ≤ R := by positivity
  obtain ⟨K, hK⟩ := hLip R hR0
  let G_R : E → E := fun x ↦ G (radialRetract R x)
  have hGR_lip : LipschitzWith (K * 2) G_R := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    have hx : radialRetract R x ∈ closedBall 0 R :=
      mem_closedBall_zero_iff.mpr (norm_radialRetract_le hR0 x)
    have hy : radialRetract R y ∈ closedBall 0 R :=
      mem_closedBall_zero_iff.mpr (norm_radialRetract_le hR0 y)
    have h1 := hK.dist_le_mul (radialRetract R x) hx (radialRetract R y) hy
    have h2 := (lipschitzWith_radialRetract hR0).dist_le_mul x y
    calc dist (G_R x) (G_R y)
        ≤ (K : ℝ) * dist (radialRetract R x) (radialRetract R y) := h1
      _ ≤ (K : ℝ) * ((2 : ℝ≥0) * dist x y) := mul_le_mul_of_nonneg_left h2 K.coe_nonneg
      _ = ((K * 2 : ℝ≥0) : ℝ) * dist x y := by push_cast; ring
  have hGR_cont : Continuous G_R := hGR_lip.continuous
  have hCara : ∀ {a b : ℝ} (hab : a ≤ b) {F : E → E}, LipschitzWith (K * 2) F →
      IsCaratheodoryLipschitzOn (fun _ x ↦ F x) a b (fun _ ↦ ((K * 2 : ℝ≥0) : ℝ)) := by
    intro a b hab F hF
    rw [isCaratheodoryLipschitzOn_iff]
    refine ⟨hab, integrableOn_const (hs := measure_Icc_lt_top.ne),
      Eventually.of_forall fun _ ↦ (K * 2).coe_nonneg,
      fun _ ↦ aestronglyMeasurable_const, integrableOn_const (hs := measure_Icc_lt_top.ne),
      Eventually.of_forall fun _ x y ↦ by simpa only [dist_eq_norm] using hF.dist_le_mul x y⟩
  let hf_pos := hCara hT₁.le hGR_lip
  let hf_neg := hCara zero_le_one (F := fun x ↦ -G_R x) hGR_lip.neg
  let γ_pos := hf_pos.forwardSol x₀
  let ψ := hf_neg.forwardSol x₀
  let γ : ℝ → E := fun t ↦
    if t ≤ 0 then ψ (-max (min t 0) (-1)) else γ_pos (max 0 (min t T₁))
  have hγ0 : γ 0 = x₀ := by
    dsimp only [γ]; norm_num; exact hf_neg.forwardSol_initial x₀
  have hγ_pos_eq : ∀ t ∈ Icc 0 T₁, γ t = γ_pos t := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with h0 | hpos
    · rw [← h0, hγ0]; exact (hf_pos.forwardSol_initial x₀).symm
    · rw [show γ t = γ_pos (max 0 (min t T₁)) from ite_eq_right (not_le_of_gt hpos),
        min_eq_left ht.2, max_eq_right ht.1]
  have hγ_neg_eq : ∀ t ∈ Icc (-1 : ℝ) 0, γ t = ψ (-t) := fun t ht ↦ by
    rw [show γ t = ψ (-max (min t 0) (-1)) from ite_eq_left ht.2,
      min_eq_left ht.2, max_eq_left ht.1]
  have hγ_cont : Continuous γ := by
    have hU : (univ : Set ℝ) = Iic 0 ∪ Ici 0 := by
      ext t; exact ⟨fun _ ↦ le_total t 0, fun _ ↦ trivial⟩
    rw [← continuousOn_univ, hU]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Iic isClosed_Ici
    · have hc1 : Continuous fun t : ℝ ↦ ψ (-max (min t 0) (-1)) :=
        (hf_neg.continuousOn_forwardSol x₀).comp_continuous
          ((continuous_id.min continuous_const).max continuous_const).neg
          fun t ↦ ⟨by linarith [max_le (min_le_right t 0) (by norm_num : (-1 : ℝ) ≤ 0)],
            by linarith [le_max_right (min t 0) (-1)]⟩
      exact hc1.continuousOn.congr fun t ht ↦ ite_eq_left ht
    · have hc2 : Continuous fun t : ℝ ↦ γ_pos (max 0 (min t T₁)) :=
        (hf_pos.continuousOn_forwardSol x₀).comp_continuous
          (continuous_const.max (continuous_id.min continuous_const))
          fun t ↦ ⟨le_max_left 0 _, max_le hT₁.le (min_le_right t T₁)⟩
      exact hc2.continuousOn.congr fun t ht ↦ by
        rcases eq_or_lt_of_le ht with h0 | hpos
        · rw [← h0, hγ0]; norm_num [max_eq_right hT₁.le]
          exact (hf_pos.forwardSol_initial x₀).symm
        · exact ite_eq_right (not_le_of_gt hpos)
  have hγ_int : ∀ t ∈ Icc (-1 : ℝ) T₁, γ t = x₀ + ∫ s in (0 : ℝ)..t, G_R (γ s) := fun t ht ↦ by
    by_cases ht0 : t ≤ 0
    · have hψ_eq : ψ (-t) = x₀ + ∫ r in (0 : ℝ)..(-t), -G_R (ψ r) :=
        hf_neg.forwardSol_eq_add_intervalIntegral x₀ (-t) ⟨by linarith [ht0], by linarith [ht.1]⟩
      have hint_eq : ∫ r in (0 : ℝ)..(-t), -G_R (ψ r) = ∫ s in (0 : ℝ)..t, G_R (γ s) := by
        rw [intervalIntegral.integral_neg]
        have hcomp := intervalIntegral.integral_comp_neg (fun r ↦ G_R (ψ r)) (a := t) (b := 0)
        rw [neg_zero] at hcomp
        rw [← hcomp, intervalIntegral.integral_symm, neg_neg]
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        have hs' : s ∈ Icc t 0 := by rwa [uIcc_comm, uIcc_of_le ht0] at hs
        rw [hγ_neg_eq s ⟨ht.1.trans hs'.1, hs'.2⟩]
      rw [hγ_neg_eq t ⟨ht.1, ht0⟩, hψ_eq, hint_eq]
    · have h0t : 0 ≤ t := (not_le.mp ht0).le
      have hpos_eq : γ_pos t = x₀ + ∫ s in (0 : ℝ)..t, G_R (γ_pos s) :=
        hf_pos.forwardSol_eq_add_intervalIntegral x₀ t ⟨h0t, ht.2⟩
      have hint_eq : ∫ s in (0 : ℝ)..t, G_R (γ_pos s) = ∫ s in (0 : ℝ)..t, G_R (γ s) :=
        intervalIntegral.integral_congr fun s hs ↦ by
          have hs' : s ∈ Icc 0 T₁ :=
            ⟨(uIcc_of_le h0t ▸ hs).1, (uIcc_of_le h0t ▸ hs).2.trans ht.2⟩
          rw [hγ_pos_eq s hs']
      rw [hγ_pos_eq t ⟨h0t, ht.2⟩, hpos_eq, hint_eq]
  have hnorm_lt : ∀ t ∈ Icc 0 T₁, ‖γ t‖ < R := by
    have hcont : ContinuousOn (fun s ↦ ‖γ s‖) (Icc 0 T₁) := hγ_cont.continuousOn.norm
    have hk_int : IntegrableOn (fun _ : ℝ ↦ C) (Icc 0 T₁) :=
      integrableOn_const (hs := measure_Icc_lt_top.ne)
    have hle : ∀ t ∈ Icc 0 T₁, ‖γ t‖ ≤ (‖x₀‖ + D * T₁) + ∫ s in (0 : ℝ)..t, C * ‖γ s‖ :=
      fun t ht ↦ by
        have hg_cont : Continuous (fun s ↦ G_R (γ s)) := hGR_cont.comp hγ_cont
        have hg_int : IntervalIntegrable (fun s ↦ G_R (γ s)) volume 0 t :=
          hg_cont.continuousOn.intervalIntegrable
        have hgr_norm : ∀ s ∈ Icc 0 t, ‖G_R (γ s)‖ ≤ C * ‖γ s‖ + D := fun s _ ↦ by
          have hret : ‖radialRetract R (γ s)‖ ≤ ‖γ s‖ := by
            by_cases hx : ‖γ s‖ ≤ R
            · rw [radialRetract_eq_self_of_le hx]
            · exact (norm_radialRetract_le hR0 _).trans (le_of_not_ge hx)
          exact (hGrow (radialRetract R (γ s))).trans (by gcongr)
        have h1 : ‖γ t‖ ≤ ‖x₀‖ + ∫ s in (0 : ℝ)..t, ‖G_R (γ s)‖ := by
          rw [hγ_int t ⟨by linarith [ht.1], ht.2⟩]
          exact (norm_add_le _ _).trans
            (add_le_add le_rfl (intervalIntegral.norm_integral_le_integral_norm ht.1))
        have hc_int : IntervalIntegrable (fun s ↦ C * ‖γ s‖) volume 0 t :=
          (continuous_const.mul hγ_cont.norm).continuousOn.intervalIntegrable
        have hd_int : IntervalIntegrable (fun _ : ℝ ↦ D) volume 0 t := intervalIntegrable_const
        have h2 : ∫ s in (0 : ℝ)..t, ‖G_R (γ s)‖ ≤ ∫ s in (0 : ℝ)..t, (C * ‖γ s‖ + D) :=
          intervalIntegral.integral_mono_on ht.1 hg_int.norm (hc_int.add hd_int) hgr_norm
        have h3 : ∫ s in (0 : ℝ)..t, (C * ‖γ s‖ + D) =
            (∫ s in (0 : ℝ)..t, C * ‖γ s‖) + D * t := by
          rw [intervalIntegral.integral_add hc_int hd_int, intervalIntegral.integral_const,
            sub_zero, smul_eq_mul, mul_comm t D]
        have hDt : D * t ≤ D * T₁ := mul_le_mul_of_nonneg_left ht.2 hD
        linarith
    intro t ht
    have hgr := le_mul_exp_integral_of_le_add_integral_mul_l1 hcont hk_int
      (Eventually.of_forall fun _ ↦ hC) hle t ht
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm t C] at hgr
    have hexp_le : Real.exp (C * t) ≤ Real.exp (C * T₁) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hC)
    have hle_R : (‖x₀‖ + D * T₁) * Real.exp (C * T₁) < R :=
      mul_lt_mul_of_pos_right (by linarith) (Real.exp_pos _)
    exact hgr.trans_lt ((mul_le_mul_of_nonneg_left hexp_le (by positivity)).trans_lt hle_R)
  refine ⟨γ, hγ0, hγ_cont, fun t ht ↦ ?_⟩
  have hg_cont : Continuous (fun s ↦ G_R (γ s)) := hGR_cont.comp hγ_cont
  have hd_int : HasDerivAt (fun u ↦ x₀ + ∫ s in (0 : ℝ)..u, G_R (γ s)) (G_R (γ t)) t := by
    simpa only [zero_add] using (intervalIntegral.integral_hasDerivAt_right
      hg_cont.continuousOn.intervalIntegrable
      (hg_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hg_cont.continuousAt).const_add x₀
  have hev : ∀ᶠ u in 𝓝 t, γ u = x₀ + ∫ s in (0 : ℝ)..u, G_R (γ s) := by
    filter_upwards [(isOpen_Ioo.mem_nhds ⟨by linarith [ht.1], by linarith [ht.2]⟩ :
      Ioo (-1 : ℝ) T₁ ∈ 𝓝 t)] with u hu
    exact hγ_int u ⟨hu.1.le, hu.2.le⟩
  have hd := hd_int.congr_of_eventuallyEq hev
  have hret : radialRetract R (γ t) = γ t :=
    radialRetract_eq_self_of_le (hnorm_lt t ⟨ht.1, by linarith [ht.2]⟩).le
  simpa only [G_R, hret] using hd

/-- Exponential Grönwall bound between two ODE solutions of the same locally Lipschitz field
staying inside `closedBall 0 R` on `[a, b]`. -/
theorem dist_le_of_ode_closedBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → E} {K : ℝ≥0} {R a b : ℝ} (hK : LipschitzOnWith K G (closedBall 0 R))
    {γ₁ γ₂ : ℝ → E} (hγ₁ : ∀ t ∈ Icc a b, HasDerivAt γ₁ (G (γ₁ t)) t)
    (hR₁ : ∀ t ∈ Icc a b, ‖γ₁ t‖ ≤ R)
    (hγ₂ : ∀ t ∈ Icc a b, HasDerivAt γ₂ (G (γ₂ t)) t)
    (hR₂ : ∀ t ∈ Icc a b, ‖γ₂ t‖ ≤ R) :
    ∀ t ∈ Icc a b, dist (γ₁ t) (γ₂ t) ≤ dist (γ₁ a) (γ₂ a) * Real.exp ((K : ℝ) * (t - a)) :=
  dist_le_of_trajectories_ODE_of_mem (fun _ _ ↦ hK)
    (fun t ht ↦ (hγ₁ t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hγ₁ t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)
    (fun t ht ↦ mem_closedBall_zero_iff.mpr (hR₁ t ⟨ht.1, ht.2.le⟩))
    (fun t ht ↦ (hγ₂ t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hγ₂ t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)
    (fun t ht ↦ mem_closedBall_zero_iff.mpr (hR₂ t ⟨ht.1, ht.2.le⟩))
    le_rfl

/-- Uniqueness of two solutions of the same locally Lipschitz ODE on `[0, T]` with the same
initial condition. -/
theorem eqOn_of_ode_closedBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → E} (hLip : ∀ R ≥ 0, ∃ K : ℝ≥0, LipschitzOnWith K G (closedBall 0 R))
    {T : ℝ} (_hT : 0 ≤ T) {γ₁ γ₂ : ℝ → E}
    (hγ₁ : ∀ t ∈ Icc 0 T, HasDerivAt γ₁ (G (γ₁ t)) t)
    (hγ₂ : ∀ t ∈ Icc 0 T, HasDerivAt γ₂ (G (γ₂ t)) t) (h0 : γ₁ 0 = γ₂ 0) :
    ∀ t ∈ Icc 0 T, γ₁ t = γ₂ t := by
  have hc₁ : ContinuousOn γ₁ (Icc 0 T) := fun t ht ↦ (hγ₁ t ht).continuousAt.continuousWithinAt
  have hc₂ : ContinuousOn γ₂ (Icc 0 T) := fun t ht ↦ (hγ₂ t ht).continuousAt.continuousWithinAt
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hc₁
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hc₂
  let R : ℝ := max (max M₁ M₂) 0
  obtain ⟨K, hK⟩ := hLip R (le_max_right _ _)
  intro t ht
  have hd := dist_le_of_ode_closedBall hK hγ₁ (fun s hs ↦ (hM₁ s hs).trans
    ((le_max_left _ _).trans (le_max_left _ _))) hγ₂ (fun s hs ↦ (hM₂ s hs).trans
    ((le_max_right _ _).trans (le_max_left _ _))) t ht
  rw [h0, dist_self, zero_mul] at hd
  exact dist_le_zero.mp hd

/-- Global forward existence and uniqueness on `[0, ∞)` for locally Lipschitz linear-growth ODEs.
-/
theorem existsUnique_global_odeSol {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {G : E → E}
    (hLip : ∀ R ≥ 0, ∃ K : ℝ≥0, LipschitzOnWith K G (closedBall 0 R))
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hGrow : ∀ x : E, ‖G x‖ ≤ C * ‖x‖ + D) (x₀ : E) :
    ∃ γ : ℝ → E, γ 0 = x₀ ∧ Continuous γ ∧ (∀ t ≥ 0, HasDerivAt γ (G (γ t)) t) ∧
      (∀ η : ℝ → E, η 0 = x₀ → (∀ t ≥ 0, HasDerivAt η (G (η t)) t) → ∀ t ≥ 0, η t = γ t) := by
  have hex : ∀ n : ℕ, ∃ γn : ℝ → E,
      γn 0 = x₀ ∧ Continuous γn ∧ ∀ t ∈ Icc 0 ((n : ℝ) + 1), HasDerivAt γn (G (γn t)) t :=
    fun n ↦ exists_odeSol_Icc hLip hC hD hGrow (by positivity) x₀
  choose γn hγn0 hγnc hγnd using hex
  have hagree : ∀ (m n : ℕ) {t : ℝ}, 0 ≤ t → t ≤ (min m n : ℝ) + 1 → γn m t = γn n t := by
    intro m n t ht0 htmn
    refine eqOn_of_ode_closedBall hLip (by positivity : 0 ≤ (min m n : ℝ) + 1)
      (fun s hs ↦ hγnd m s ⟨hs.1, hs.2.trans (by linarith [min_le_left (m : ℝ) n])⟩)
      (fun s hs ↦ hγnd n s ⟨hs.1, hs.2.trans (by linarith [min_le_right (m : ℝ) n])⟩)
      ((hγn0 m).trans (hγn0 n).symm) t ⟨ht0, htmn⟩
  let γ : ℝ → E := fun t ↦ γn ⌊max 0 t⌋₊ t
  have hloc_eq : ∀ (k : ℕ) {s : ℝ}, s < (k : ℝ) + 1 → (k = 0 ∨ 0 < s) → γ s = γn k s := by
    intro k s hs hk
    rcases hk with rfl | hs0
    · have hfl : ⌊max 0 s⌋₊ = 0 := by
        rw [Nat.floor_eq_zero]; exact max_lt zero_lt_one (by simpa using hs)
      simp only [γ, hfl]
    · have hfl_le : ⌊max 0 s⌋₊ ≤ k := by
        rw [max_eq_right hs0.le]
        exact Nat.lt_succ_iff.mp ((Nat.floor_lt hs0.le).mpr (by exact_mod_cast hs))
      refine hagree _ k hs0.le ?_
      have hmin : (min ⌊max 0 s⌋₊ k : ℝ) = ⌊max 0 s⌋₊ := by
        exact_mod_cast Nat.min_eq_left hfl_le
      rw [hmin, max_eq_right hs0.le]
      exact (Nat.lt_floor_add_one s).le
  have hγ0 : γ 0 = x₀ := by
    rw [hloc_eq 0 (by norm_num : (0 : ℝ) < (0 : ℕ) + 1) (Or.inl rfl), hγn0 0]
  have hcont_at : ∀ t : ℝ, ContinuousAt γ t ∧ (0 ≤ t → HasDerivAt γ (G (γ t)) t) := fun t ↦ by
    rcases lt_or_ge t 1 with ht1 | ht1
    · have hev : γ =ᶠ[𝓝 t] γn 0 := by
        filter_upwards [isOpen_Iio.mem_nhds ht1] with s hs
        exact hloc_eq 0 (by simpa using hs) (Or.inl rfl)
      have hgt : γ t = γn 0 t := hev.eq_of_nhds
      refine ⟨(hγnc 0).continuousAt.congr hev.symm, fun ht0 ↦ ?_⟩
      rw [hgt]
      exact (hγnd 0 t ⟨ht0, by simpa using ht1.le⟩).congr_of_eventuallyEq hev
    · let k : ℕ := ⌊t⌋₊ + 1
      have hk1 : t < (k : ℝ) + 1 := by
        dsimp only [k]; push_cast; linarith [Nat.lt_floor_add_one t]
      have hev : γ =ᶠ[𝓝 t] γn k := by
        filter_upwards [(isOpen_Ioo.mem_nhds ⟨by linarith, hk1⟩ : Ioo (0 : ℝ) ((k : ℝ) + 1) ∈ 𝓝 t)]
          with s hs
        exact hloc_eq k hs.2 (Or.inr hs.1)
      have hgt : γ t = γn k t := hev.eq_of_nhds
      refine ⟨(hγnc k).continuousAt.congr hev.symm, fun ht0 ↦ ?_⟩
      rw [hgt]
      exact (hγnd k t ⟨ht0, hk1.le⟩).congr_of_eventuallyEq hev
  refine ⟨γ, hγ0, continuous_iff_continuousAt.mpr fun t ↦ (hcont_at t).1,
    fun t ht ↦ (hcont_at t).2 ht, fun η hη0 hηd t ht ↦ ?_⟩
  exact eqOn_of_ode_closedBall hLip ht (fun s hs ↦ hηd s hs.1)
    (fun s hs ↦ (hcont_at s).2 hs.1) (hη0.trans hγ0.symm) t ⟨ht, le_rfl⟩

end SmoothODETools

end

end Papers.arxiv_2608_04451
