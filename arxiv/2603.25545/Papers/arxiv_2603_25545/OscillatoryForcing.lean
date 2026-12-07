module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John A. D. Appleby, Subham Pal,
   "Characterisation of Convergence, Boundedness and Unboundedness in Solutions of Second Order
   Linear Differential Equations", arXiv:2603.25545v1, https://arxiv.org/abs/2603.25545v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_25545.Defs
public import Papers.arxiv_2603_25545.FirstOrderEquiv
public import Papers.arxiv_2603_25545.SecondOrderReps

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.LiminfLimsup
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Oscillatory Unbounded Forcing and Explicit Examples (`arXiv:2603.25545`)

This module formalizes Section 6 and the Section 1 example of Appleby and Pal
(`arXiv:2603.25545`) under standard Lean axioms:
* **Definition (`example:oscf`)**: `oscillatoryForcing A t = A t * Real.sin (∫ s in 0..t, A s)`.
* **Lemma 14 (`lemma.osc`)**: for strictly positive, strictly increasing $A \in C^1([0, \infty))$
  with $A(t) \to \infty$, `f = oscillatoryForcing A` obeys $\limsup_{t\to\infty} |f(t)| = \infty$,
  $y_1$ is bounded on $[0, \infty)$ without converging to $0$, and $\lim_{t\to\infty} y_2(t) = 0$.
* **Proposition 15**: for $a > 0, b > 0$ and `f = oscillatoryForcing A`, every solution $x$ obeys
  $x''(t) - f(t) = O(1)$, $\limsup_{t\to\infty} |x''(t)| = \infty$,
  $\limsup_{t\to\infty} |x'(t)| \in (0, \infty)$, and $\lim_{t\to\infty} x(t) = 0$.
* **Section 1 Explicit Example & Non-Vacuity Witness**: explicit verification for
  $x(t) = e^{-t}\sin(e^{2t} - 1)$ solving $x'' + 5x' + 6x = f(t)$ and a non-degenerate witness
  with $a = 5, b = 6, A(t) = 2e^{2t}$.
-/

public section

open Filter MeasureTheory NormedSpace Set Topology
open scoped ENNReal ContDiff

namespace Papers.arxiv_2603_25545

/-! ### 1. Oscillatory Forcing Definition (`example:oscf`) and Analytic Helpers -/

/-- Oscillatory forcing `f(t) = A(t) sin(∫₀ᵗ A(s) ds)` (`example:oscf`). -/
@[expose] noncomputable def oscillatoryForcing (A : ℝ → ℝ) (t : ℝ) : ℝ :=
  A t * Real.sin (∫ s in (0 : ℝ)..t, A s)

/-- Definitional unfolding of `oscillatoryForcing`. -/
theorem oscillatoryForcing_def (A : ℝ → ℝ) (t : ℝ) :
    oscillatoryForcing A t = A t * Real.sin (∫ s in (0 : ℝ)..t, A s) := rfl

@[simp] theorem oscillatoryForcing_zero (A : ℝ → ℝ) :
    oscillatoryForcing A 0 = 0 := by simp [oscillatoryForcing_def]

private noncomputable def oscPhase (A : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, A s
private lemma oscPhase_zero (A : ℝ → ℝ) : oscPhase A 0 = 0 := intervalIntegral.integral_same
private lemma hasDerivAt_exp_neg_sub (t s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ Real.exp (-(t - r))) (Real.exp (-(t - s))) s := by
  have hd : HasDerivAt (fun r : ℝ ↦ -(t - r)) 1 s :=
    (((hasDerivAt_id s).const_sub t).neg).congr_deriv (by ring)
  simpa only [Function.comp_def, mul_one] using (Real.hasDerivAt_exp (-(t - s))).comp s hd
private lemma integrableOn_exp_neg_Ioi :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-u)) (Set.Ioi 0) volume :=
  (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 0 zero_lt_one).congr_fun
    (fun _ _ ↦ by simp) measurableSet_Ioi
private lemma integrableOn_mul_exp_neg_Ioi :
    IntegrableOn (fun u : ℝ ↦ u * Real.exp (-u)) (Set.Ioi 0) volume :=
  (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 1 zero_lt_one).congr_fun
    (fun _ _ ↦ by simp) measurableSet_Ioi
private lemma bdd_of_continuousOn_Ici_of_tendsto_zero {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Ici 0)) (hg_lim : Tendsto g atTop (𝓝 0)) :
    ∃ B, ∀ t ≥ 0, |g t| ≤ B := by
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hg_lim 1 zero_lt_one
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg_cont.mono fun _ h ↦ h.1)
  refine ⟨max 1 (C + 1), fun t ht ↦ ?_⟩
  rcases le_total t (max T 0) with hle | hge
  · have := hC t ⟨ht, hle⟩; rw [Real.norm_eq_abs] at this
    exact this.trans ((le_add_of_nonneg_right zero_le_one).trans (le_max_right 1 (C + 1)))
  · have := hT t ((le_max_left T 0).trans hge); rw [Real.dist_eq, sub_zero] at this
    exact this.le.trans (le_max_left 1 (C + 1))
private lemma limsupAbs_eq_top_of_frequently {g : ℝ → ℝ}
    (h : ∀ M : ℝ, 0 < M → ∀ N : ℝ, ∃ t ≥ N, M < |g t|) :
    limsupAbs g = ⊤ := by
  rw [limsupAbs_def, eq_top_iff, Filter.le_limsup_iff]
  intro u hu
  obtain ⟨M, _, huM, _⟩ := ENNReal.lt_iff_exists_real_btwn.mp hu
  rw [Filter.frequently_atTop]; intro N
  obtain ⟨t, htN, hgt⟩ := h (max M 1) (by positivity) N
  exact ⟨t, htN, huM.trans ((ENNReal.ofReal_lt_ofReal_iff (lt_of_lt_of_le (by positivity)
    hgt.le)).mpr (lt_of_le_of_lt (le_max_left M 1) hgt))⟩
private lemma limsupAbs_eq_top_of_seq {g : ℝ → ℝ} (u : ℕ → ℝ)
    (hu_lim : Tendsto u atTop atTop)
    (hg_lim : Tendsto (fun k : ℕ ↦ |g (u k)|) atTop atTop) :
    limsupAbs g = ⊤ := by
  refine limsupAbs_eq_top_of_frequently fun M _ N ↦ ?_
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.mp (hu_lim.eventually (eventually_ge_atTop N))
  obtain ⟨k₂, hk₂⟩ := eventually_atTop.mp (hg_lim.eventually (eventually_gt_atTop M))
  exact ⟨u (max k₁ k₂), hk₁ _ (le_max_left k₁ k₂), hk₂ _ (le_max_right k₁ k₂)⟩
private noncomputable def extZeroLeft (g : ℝ → ℝ) (s : ℝ) : ℝ := if 0 ≤ s then g s else g 0
private lemma continuous_extZeroLeft {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Ici 0)) :
    Continuous (extZeroLeft g) :=
  continuous_if_le continuous_const continuous_id hg continuousOn_const fun _ h ↦ by simp [← h]
private lemma integral_extZeroLeft_eq {g : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, extZeroLeft g s) = ∫ s in (0 : ℝ)..t, g s :=
  intervalIntegral.integral_congr fun s hs ↦ by
    rw [Set.uIcc_of_le ht] at hs; exact ite_eq_left_iff.mpr fun h ↦ (h hs.1).elim
private lemma continuousOn_primitive_Ici_of_continuousOn {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Ici 0)) :
    ContinuousOn (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, g s) (Set.Ici 0) :=
  (intervalIntegral.continuous_primitive
    (fun a b ↦ (continuous_extZeroLeft hg).intervalIntegrable (μ := volume) a b)
    0).continuousOn.congr fun _ ht ↦ (integral_extZeroLeft_eq ht).symm
private lemma hasDerivAt_primitive_Ici_of_continuousOn {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Ici 0)) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun r : ℝ ↦ ∫ s in (0 : ℝ)..r, g s) (g t) t := by
  have hgExt := continuous_extZeroLeft hg
  have hda := intervalIntegral.integral_hasDerivAt_right (hgExt.intervalIntegrable 0 t)
    (hgExt.stronglyMeasurableAtFilter volume (𝓝 t)) hgExt.continuousAt
  dsimp only [extZeroLeft] at hda
  rw [ite_eq_left_iff.mpr fun h ↦ (h ht.le).elim] at hda
  exact hda.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht) fun _ hr ↦
    (integral_extZeroLeft_eq hr.le).symm)
private lemma continuousOn_oscPhase {A : ℝ → ℝ} (hA_cont : ContinuousOn A (Set.Ici 0)) :
    ContinuousOn (oscPhase A) (Set.Ici 0) :=
  continuousOn_primitive_Ici_of_continuousOn hA_cont
private lemma hasDerivAt_oscPhase {A : ℝ → ℝ} (hA_cont : ContinuousOn A (Set.Ici 0))
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (oscPhase A) (A t) t :=
  hasDerivAt_primitive_Ici_of_continuousOn hA_cont ht
private lemma continuousOn_cos_oscPhase {A : ℝ → ℝ} (hA_cont : ContinuousOn A (Set.Ici 0)) :
    ContinuousOn (fun s ↦ Real.cos (oscPhase A s)) (Set.Ici 0) :=
  Real.continuous_cos.comp_continuousOn (continuousOn_oscPhase hA_cont)
private lemma continuousOn_oscillatoryForcing {A : ℝ → ℝ} (hA_cont : ContinuousOn A (Set.Ici 0)) :
    ContinuousOn (oscillatoryForcing A) (Set.Ici 0) :=
  hA_cont.mul (Real.continuous_sin.comp_continuousOn (continuousOn_oscPhase hA_cont))
private lemma hasDerivAt_cos_oscPhase {A : ℝ → ℝ} (hA_cont : ContinuousOn A (Set.Ici 0))
    {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun r : ℝ ↦ Real.cos (oscPhase A r)) (-oscillatoryForcing A s) s :=
  ((Real.hasDerivAt_cos (oscPhase A s)).comp s (hasDerivAt_oscPhase hA_cont hs)).congr_deriv
    (by rw [oscillatoryForcing_def]; dsimp only [oscPhase]; ring)
private lemma tendsto_oscPhase_atTop {A : ℝ → ℝ} (hA_cont : ContinuousOn A (Set.Ici 0))
    (hA_pos : ∀ t ≥ (0 : ℝ), 0 < A t) (hA_mono : StrictMonoOn A (Set.Ici 0)) :
    Tendsto (oscPhase A) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (tendsto_id.const_mul_atTop (hA_pos 0 le_rfl))
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
  simpa [oscPhase, mul_comm] using intervalIntegral.integral_mono_on ht intervalIntegrable_const
    ((hA_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc (μ := volume) ht)
    fun s hs ↦ hA_mono.monotoneOn le_rfl hs.1 hs.1
private lemma exists_ge_oscPhase_eq_pi_mul {A : ℝ → ℝ}
    (hA_cont : ContinuousOn A (Set.Ici 0)) (hA_pos : ∀ t ≥ (0 : ℝ), 0 < A t)
    (hA_mono : StrictMonoOn A (Set.Ici 0)) (c N : ℝ) :
    ∃ t ≥ N, c + (⌈max (oscPhase A (max N 0) - c) 0 / (2 * Real.pi) + 1⌉₊ : ℝ) * (2 * Real.pi) =
      oscPhase A t := by
  set T₁ : ℝ := max N 0
  set k : ℕ := ⌈max (oscPhase A T₁ - c) 0 / (2 * Real.pi) + 1⌉₊
  set y : ℝ := c + (k : ℝ) * (2 * Real.pi)
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hk_gt : (oscPhase A T₁ - c) / (2 * Real.pi) < (k : ℝ) := by
    have h1 := div_le_div_of_nonneg_right (le_max_left (oscPhase A T₁ - c) 0) h2pi.le
    have h2 : max (oscPhase A T₁ - c) 0 / (2 * Real.pi) + 1 ≤ (k : ℝ) := Nat.le_ceil _
    linarith
  have hBT₁_lt : oscPhase A T₁ < y := by
    have hmul := (div_lt_iff₀ h2pi).mp hk_gt; dsimp only [y]; linarith
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp
    ((tendsto_oscPhase_atTop hA_cont hA_pos hA_mono).eventually (eventually_gt_atTop y))
  obtain ⟨t, ht_mem, hBt⟩ := intermediate_value_Icc (le_max_left T₁ T₂)
    ((continuousOn_oscPhase hA_cont).mono fun _ h ↦ (le_max_right N 0).trans h.1)
    ⟨hBT₁_lt.le, (hT₂ (max T₁ T₂) (le_max_right T₁ T₂)).le⟩
  exact ⟨t, (le_max_left N 0).trans ht_mem.1, hBt.symm⟩
private lemma deriv_nonneg_of_monotoneOn_Ici {A : ℝ → ℝ}
    (hA_cd : ContDiffOn ℝ 1 A (Set.Ici 0)) (hA_mono : MonotoneOn A (Set.Ici 0))
    {s : ℝ} (hs : 0 < s) :
    0 ≤ deriv A s := by
  have hda : HasDerivAt A (derivWithin A (Set.Ici 0) s) s :=
    ((hA_cd.differentiableOn one_ne_zero s hs.le).hasDerivWithinAt).hasDerivAt (Ici_mem_nhds hs)
  rw [hda.deriv]
  refine ge_of_tendsto hda.tendsto_slope_zero_right ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr ht.le)
    (sub_nonneg.mpr (hA_mono hs.le (by linarith : (0 : ℝ) ≤ s + t) (by linarith : s ≤ s + t)))
private lemma ibp_Ici {u v u' v' : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hu : ContinuousOn u (Set.Icc 0 t)) (hv : ContinuousOn v (Set.Icc 0 t))
    (hdu : ∀ s ∈ Set.Ioo 0 t, HasDerivAt u (u' s) s)
    (hdv : ∀ s ∈ Set.Ioo 0 t, HasDerivAt v (v' s) s)
    (hu'v : IntervalIntegrable (fun s ↦ u' s * v s) volume 0 t)
    (huv' : IntervalIntegrable (fun s ↦ u s * v' s) volume 0 t) :
    (∫ s in (0 : ℝ)..t, u s * v' s) = u t * v t - u 0 * v 0 - ∫ s in (0 : ℝ)..t, u' s * v s := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht (hu.mul hv)
    (fun s hs ↦ (hdu s hs).mul (hdv s hs)) (hu'v.add huv')
  rw [intervalIntegral.integral_add hu'v huv'] at hftc; simp only [Pi.mul_apply] at hftc; linarith

/-! ### 2. Primitive of `cos(B(s))` and Cauchy Convergence -/

private noncomputable def cosOscPrim (A : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, Real.cos (oscPhase A s)
private lemma cosOscPrim_zero (A : ℝ → ℝ) : cosOscPrim A 0 = 0 := intervalIntegral.integral_same
private lemma continuousOn_cosOscPrim {A : ℝ → ℝ} (hA_cont : ContinuousOn A (Set.Ici 0)) :
    ContinuousOn (cosOscPrim A) (Set.Ici 0) :=
  continuousOn_primitive_Ici_of_continuousOn (continuousOn_cos_oscPhase hA_cont)
private lemma hasDerivAt_cosOscPrim {A : ℝ → ℝ} (hA_cont : ContinuousOn A (Set.Ici 0))
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (cosOscPrim A) (Real.cos (oscPhase A t)) t :=
  hasDerivAt_primitive_Ici_of_continuousOn (continuousOn_cos_oscPhase hA_cont) ht
private lemma abs_cosOscPrim_sub_le {A : ℝ → ℝ}
    (hA_cd : ContDiffOn ℝ 1 A (Set.Ici 0)) (hA_pos : ∀ t ≥ (0 : ℝ), 0 < A t)
    (hA_mono : StrictMonoOn A (Set.Ici 0)) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₁₂ : t₁ ≤ t₂) :
    |cosOscPrim A t₂ - cosOscPrim A t₁| ≤ 3 / A t₁ := by
  have hA_cont : ContinuousOn A (Set.Ici 0) := hA_cd.continuousOn
  have hB_cont : ContinuousOn (oscPhase A) (Set.Ici 0) := continuousOn_oscPhase hA_cont
  have hcos_cont := continuousOn_cos_oscPhase hA_cont
  have hdiff : cosOscPrim A t₂ - cosOscPrim A t₁ = ∫ s in t₁..t₂, Real.cos (oscPhase A s) := by
    dsimp only [cosOscPrim]
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      ((hcos_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc (μ := volume) ht₁.le)
      ((hcos_cont.mono (Icc_subset_Ici_self.trans
        (Ici_subset_Ici.mpr ht₁.le))).intervalIntegrable_of_Icc (μ := volume) ht₁₂)
    linarith
  let A' : ℝ → ℝ := derivWithin A (Set.Ici 0)
  have hA'_cont : ContinuousOn A' (Set.Ici 0) :=
    hA_cd.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl
  have hA_deriv_eq : ∀ s > (0 : ℝ), HasDerivAt A (A' s) s := fun s hs ↦
    ((hA_cd.differentiableOn one_ne_zero s hs.le).hasDerivWithinAt).hasDerivAt (Ici_mem_nhds hs)
  have hA'_nonneg : ∀ s > (0 : ℝ), 0 ≤ A' s := fun s hs ↦ by
    rw [← (hA_deriv_eq s hs).deriv]
    exact deriv_nonneg_of_monotoneOn_Ici hA_cd hA_mono.monotoneOn hs
  have hsub_Ici : Set.Icc t₁ t₂ ⊆ Set.Ici 0 := fun _ h ↦ ht₁.le.trans h.1
  have hA_ne : ∀ s ∈ Set.Icc t₁ t₂, A s ≠ 0 := fun s hs ↦ (hA_pos s (hsub_Ici hs)).ne'
  have hg1_cont : ContinuousOn (fun s ↦ (-A' s / (A s) ^ 2) * Real.sin (oscPhase A s))
      (Set.Icc t₁ t₂) :=
    (((hA'_cont.mono hsub_Ici).neg.div ((hA_cont.mono hsub_Ici).pow 2)
      (fun s hs ↦ pow_ne_zero 2 (hA_ne s hs))).mul
      (Real.continuous_sin.comp_continuousOn (hB_cont.mono hsub_Ici)))
  have hg2_cont : ContinuousOn (fun s ↦ Real.cos (oscPhase A s)) (Set.Icc t₁ t₂) :=
    hcos_cont.mono hsub_Ici
  have hderiv1 : ∀ s ∈ Set.Ioo t₁ t₂,
      HasDerivAt (fun r ↦ (A r)⁻¹ * Real.sin (oscPhase A r))
        ((-A' s / (A s) ^ 2) * Real.sin (oscPhase A s) + Real.cos (oscPhase A s)) s := by
    intro s hs
    have hs_pos : 0 < s := ht₁.trans hs.1
    have hAs_ne : A s ≠ 0 := (hA_pos s hs_pos.le).ne'
    have hinv0 : HasDerivAt (fun r ↦ (A r)⁻¹) (-A' s * (A s ^ 2)⁻¹) s :=
      (hA_deriv_eq s hs_pos).inv hAs_ne
    have hd_inv : HasDerivAt (fun r ↦ (A r)⁻¹) (-A' s / (A s) ^ 2) s := by
      simpa only [div_eq_mul_inv] using hinv0
    refine (hd_inv.mul ((Real.hasDerivAt_sin (oscPhase A s)).comp s
      (hasDerivAt_oscPhase hA_cont hs_pos))).congr_deriv ?_
    dsimp only [Function.comp_def]; field_simp [hAs_ne]
  have hftc1 : (∫ x in t₁..t₂, (-A' x / (A x) ^ 2) * Real.sin (oscPhase A x)) +
      (∫ x in t₁..t₂, Real.cos (oscPhase A x)) =
      (A t₂)⁻¹ * Real.sin (oscPhase A t₂) - (A t₁)⁻¹ * Real.sin (oscPhase A t₁) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht₁₂
      (((hA_cont.mono hsub_Ici).inv₀ hA_ne).mul
        (Real.continuous_sin.comp_continuousOn (hB_cont.mono hsub_Ici)))
      hderiv1 ((hg1_cont.add hg2_cont).intervalIntegrable_of_Icc (μ := volume) ht₁₂)
    rwa [intervalIntegral.integral_add (hg1_cont.intervalIntegrable_of_Icc (μ := volume) ht₁₂)
      (hg2_cont.intervalIntegrable_of_Icc (μ := volume) ht₁₂)] at h
  have hg3_cont : ContinuousOn (fun s ↦ A' s / (A s) ^ 2) (Set.Icc t₁ t₂) :=
    (hA'_cont.mono hsub_Ici).div ((hA_cont.mono hsub_Ici).pow 2)
      (fun s hs ↦ pow_ne_zero 2 (hA_ne s hs))
  have hftc2 : (∫ y in t₁..t₂, A' y / (A y) ^ 2) = -(A t₂)⁻¹ - -(A t₁)⁻¹ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht₁₂
      ((hA_cont.mono hsub_Ici).inv₀ hA_ne).neg
      (fun s hs ↦ (((hA_deriv_eq s (ht₁.trans hs.1)).inv
        (hA_pos s (ht₁.trans hs.1).le).ne').neg).congr_deriv (by ring))
      (hg3_cont.intervalIntegrable_of_Icc (μ := volume) ht₁₂)
  have hbound_int : |∫ s in t₁..t₂, (-A' s / (A s) ^ 2) * Real.sin (oscPhase A s)| ≤
      (A t₁)⁻¹ - (A t₂)⁻¹ := by
    rw [← Real.norm_eq_abs, ← show -(A t₂)⁻¹ - -(A t₁)⁻¹ = (A t₁)⁻¹ - (A t₂)⁻¹ by ring, ← hftc2]
    refine intervalIntegral.norm_integral_le_of_norm_le ht₁₂
      (Filter.Eventually.of_forall fun s hs ↦ ?_)
      (hg3_cont.intervalIntegrable_of_Icc (μ := volume) ht₁₂)
    have hs_pos : 0 < s := ht₁.trans hs.1
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_neg, abs_of_nonneg (hA'_nonneg s hs_pos),
      abs_of_nonneg (sq_nonneg (A s))]
    exact mul_le_of_le_one_right (div_nonneg (hA'_nonneg s hs_pos) (sq_nonneg (A s)))
      (Real.abs_sin_le_one _)
  have hAt₁_pos : 0 < A t₁ := hA_pos t₁ ht₁.le
  have hAt₂_pos : 0 < A t₂ := hA_pos t₂ (ht₁.le.trans ht₁₂)
  have hinv_le : (A t₂)⁻¹ ≤ (A t₁)⁻¹ :=
    inv_anti₀ hAt₁_pos (hA_mono.monotoneOn ht₁.le (ht₁.le.trans ht₁₂) ht₁₂)
  have hb2 : |(A t₂)⁻¹ * Real.sin (oscPhase A t₂)| ≤ (A t₁)⁻¹ := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hAt₂_pos)]
    exact (mul_le_of_le_one_right (inv_nonneg.mpr hAt₂_pos.le)
      (Real.abs_sin_le_one _)).trans hinv_le
  have hb1 : |(A t₁)⁻¹ * Real.sin (oscPhase A t₁)| ≤ (A t₁)⁻¹ := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hAt₁_pos)]
    exact mul_le_of_le_one_right (inv_nonneg.mpr hAt₁_pos.le) (Real.abs_sin_le_one _)
  rw [hdiff, show ∫ s in t₁..t₂, Real.cos (oscPhase A s) =
      (A t₂)⁻¹ * Real.sin (oscPhase A t₂) - (A t₁)⁻¹ * Real.sin (oscPhase A t₁) -
        ∫ s in t₁..t₂, (-A' s / (A s) ^ 2) * Real.sin (oscPhase A s) by linarith]
  have htri1 := abs_sub ((A t₂)⁻¹ * Real.sin (oscPhase A t₂) -
    (A t₁)⁻¹ * Real.sin (oscPhase A t₁))
    (∫ s in t₁..t₂, (-A' s / (A s) ^ 2) * Real.sin (oscPhase A s))
  have htri2 := abs_sub ((A t₂)⁻¹ * Real.sin (oscPhase A t₂)) ((A t₁)⁻¹ * Real.sin (oscPhase A t₁))
  have hinv_nn : 0 ≤ (A t₂)⁻¹ := inv_nonneg.mpr hAt₂_pos.le
  rw [div_eq_mul_inv]; linarith

private lemma exists_tendsto_cosOscPrim {A : ℝ → ℝ}
    (hA_cd : ContDiffOn ℝ 1 A (Set.Ici 0)) (hA_pos : ∀ t ≥ (0 : ℝ), 0 < A t)
    (hA_mono : StrictMonoOn A (Set.Ici 0)) (hA_lim : Tendsto A atTop atTop) :
    ∃ L : ℝ, Tendsto (cosOscPrim A) atTop (𝓝 L) := by
  refine CompleteSpace.complete (Metric.cauchy_iff.mpr ⟨Filter.map_neBot, fun ε hε ↦ ?_⟩)
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp
    (tendsto_const_nhds.div_atTop hA_lim : Tendsto (fun t : ℝ ↦ (3 : ℝ) / A t) atTop (𝓝 0))
    (ε / 4) (by positivity)
  set T : ℝ := max T₀ 1
  have hT_nn : 0 ≤ T := (le_max_right T₀ 1).trans' zero_le_one
  refine ⟨cosOscPrim A '' Set.Ici T, Filter.mem_map.mpr ?_, fun x hx y hy ↦ ?_⟩
  · filter_upwards [Filter.eventually_ge_atTop T] with t ht; exact ⟨t, ht, rfl⟩
  · obtain ⟨t₁, ht₁, rfl⟩ := hx; obtain ⟨t₂, ht₂, rfl⟩ := hy
    set m : ℝ := min t₁ t₂
    have hm_ge_T : T ≤ m := le_min ht₁ ht₂
    have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one ((le_max_right T₀ 1).trans hm_ge_T)
    have h3T : (3 : ℝ) / A T < ε / 4 := by
      have := hT₀ T (le_max_left T₀ 1)
      rwa [Real.dist_eq, sub_zero, abs_of_pos (div_pos (by norm_num) (hA_pos T hT_nn))] at this
    have h3m : 3 / A m < ε / 4 :=
      (div_le_div_of_nonneg_left (by norm_num) (hA_pos T hT_nn)
        (hA_mono.monotoneOn hT_nn hm_pos.le hm_ge_T)).trans_lt h3T
    have hd1 := abs_cosOscPrim_sub_le hA_cd hA_pos hA_mono hm_pos (min_le_left t₁ t₂)
    have hd2 := abs_cosOscPrim_sub_le hA_cd hA_pos hA_mono hm_pos (min_le_right t₁ t₂)
    have htri : |cosOscPrim A t₁ - cosOscPrim A t₂| ≤
        |cosOscPrim A t₁ - cosOscPrim A m| + |cosOscPrim A t₂ - cosOscPrim A m| := by
      simpa only [sub_sub_sub_cancel_right] using
        abs_sub (cosOscPrim A t₁ - cosOscPrim A m) (cosOscPrim A t₂ - cosOscPrim A m)
    rw [Real.dist_eq]; linarith

/-! ### 3. Integration-by-Parts Identities for `y₁` and `y₂` and Lemma 14 (`lemma.osc`) -/

private lemma hasDerivAt_sub_mul_exp_neg (t s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ (t - r) * Real.exp (-(t - r)))
      (-Real.exp (-(t - s)) + (t - s) * Real.exp (-(t - s))) s :=
  (((hasDerivAt_id s).const_sub t).mul (hasDerivAt_exp_neg_sub t s)).congr_deriv
    (by dsimp only [id_eq]; ring)
private lemma ii_cont_mul {w g : ℝ → ℝ} (hw : Continuous w)
    (hg : ContinuousOn g (Set.Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun s ↦ w s * g s) volume 0 t :=
  (hw.continuousOn.mul (hg.mono Icc_subset_Ici_self)).intervalIntegrable_of_Icc (μ := volume) ht
private lemma ii_exp_neg_mul {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun s ↦ Real.exp (-(t - s)) * g s) volume 0 t :=
  ii_cont_mul (by fun_prop) hg ht
private lemma ii_sub_exp_neg_mul {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun s ↦ (t - s) * Real.exp (-(t - s)) * g s) volume 0 t :=
  ii_cont_mul (by fun_prop) hg ht
private lemma y1_oscillatoryForcing_eq {A : ℝ → ℝ}
    (hA_cont : ContinuousOn A (Set.Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    y1 (oscillatoryForcing A) t =
      -Real.cos (oscPhase A t) + Real.exp (-t) +
        ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * Real.cos (oscPhase A s) := by
  have hibp := ibp_Ici ht
    (by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-(t - s))).continuousOn
    ((continuousOn_cos_oscPhase hA_cont).mono Icc_subset_Ici_self)
    (fun s _ ↦ hasDerivAt_exp_neg_sub t s) (fun s hs ↦ hasDerivAt_cos_oscPhase hA_cont hs.1)
    (ii_exp_neg_mul (continuousOn_cos_oscPhase hA_cont) ht)
    (ii_exp_neg_mul (continuousOn_oscillatoryForcing hA_cont).neg ht)
  rw [show (∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * -oscillatoryForcing A s) =
      -(∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * oscillatoryForcing A s) by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun s _ ↦ by ring] at hibp
  simp only [sub_self, neg_zero, Real.exp_zero, one_mul, sub_zero, mul_one, oscPhase_zero,
    Real.cos_zero] at hibp
  rw [y1_def]; linarith
private lemma ii_dsub_exp_neg_mul {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable
      (fun s ↦ (-Real.exp (-(t - s)) + (t - s) * Real.exp (-(t - s))) * g s) volume 0 t :=
  ii_cont_mul (by fun_prop) hg ht
private lemma integral_dsub_exp_neg_mul {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, (-Real.exp (-(t - s)) + (t - s) * Real.exp (-(t - s))) * g s) =
      -(∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * g s) +
        ∫ s in (0 : ℝ)..t, (t - s) * Real.exp (-(t - s)) * g s := by
  have h1 : (∫ s in (0 : ℝ)..t, -(Real.exp (-(t - s)) * g s)) =
      -(∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * g s) := intervalIntegral.integral_neg
  have h2 := intervalIntegral.integral_add (ii_exp_neg_mul hg ht).neg (ii_sub_exp_neg_mul hg ht)
  simp only [Pi.neg_apply] at h2; rw [← h1, ← h2]
  exact intervalIntegral.integral_congr fun s _ ↦ by ring
private lemma y2_oscillatoryForcing_eq {A : ℝ → ℝ}
    (hA_cont : ContinuousOn A (Set.Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    y2 (oscillatoryForcing A) t =
      t * Real.exp (-t) +
        (∫ s in (0 : ℝ)..t, (t - s) * Real.exp (-(t - s)) * Real.cos (oscPhase A s)) -
        ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * Real.cos (oscPhase A s) := by
  have hibp := ibp_Ici ht
    (by fun_prop : Continuous fun s : ℝ ↦ (t - s) * Real.exp (-(t - s))).continuousOn
    ((continuousOn_cos_oscPhase hA_cont).mono Icc_subset_Ici_self)
    (fun s _ ↦ hasDerivAt_sub_mul_exp_neg t s) (fun s hs ↦ hasDerivAt_cos_oscPhase hA_cont hs.1)
    (ii_dsub_exp_neg_mul (continuousOn_cos_oscPhase hA_cont) ht)
    (ii_sub_exp_neg_mul (continuousOn_oscillatoryForcing hA_cont).neg ht)
  have hneg : (∫ s in (0 : ℝ)..t, (t - s) * Real.exp (-(t - s)) * -oscillatoryForcing A s) =
      -(∫ s in (0 : ℝ)..t, (t - s) * Real.exp (-(t - s)) * oscillatoryForcing A s) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun s _ ↦ by ring
  rw [integral_dsub_exp_neg_mul (continuousOn_cos_oscPhase hA_cont) ht, hneg] at hibp
  simp only [sub_self, zero_mul, sub_zero, mul_one, oscPhase_zero, Real.cos_zero] at hibp
  rw [y2_def]; linarith
private lemma conv_cosOsc_eq_cosOscPrim_sub {A : ℝ → ℝ}
    (hA_cont : ContinuousOn A (Set.Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * Real.cos (oscPhase A s)) =
      cosOscPrim A t - ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * cosOscPrim A s := by
  have hibp := ibp_Ici ht
    (by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-(t - s))).continuousOn
    ((continuousOn_cosOscPrim hA_cont).mono Icc_subset_Ici_self)
    (fun s _ ↦ hasDerivAt_exp_neg_sub t s) (fun s hs ↦ hasDerivAt_cosOscPrim hA_cont hs.1)
    (ii_exp_neg_mul (continuousOn_cosOscPrim hA_cont) ht)
    (ii_exp_neg_mul (continuousOn_cos_oscPhase hA_cont) ht)
  simp only [sub_self, neg_zero, Real.exp_zero, one_mul, cosOscPrim_zero, mul_zero,
    sub_zero] at hibp
  linarith
private lemma conv_t_cosOsc_eq {A : ℝ → ℝ}
    (hA_cont : ContinuousOn A (Set.Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, (t - s) * Real.exp (-(t - s)) * Real.cos (oscPhase A s)) =
      (∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * cosOscPrim A s) -
        ∫ s in (0 : ℝ)..t, (t - s) * Real.exp (-(t - s)) * cosOscPrim A s := by
  have hibp := ibp_Ici ht
    (by fun_prop : Continuous fun s : ℝ ↦ (t - s) * Real.exp (-(t - s))).continuousOn
    ((continuousOn_cosOscPrim hA_cont).mono Icc_subset_Ici_self)
    (fun s _ ↦ hasDerivAt_sub_mul_exp_neg t s) (fun s hs ↦ hasDerivAt_cosOscPrim hA_cont hs.1)
    (ii_dsub_exp_neg_mul (continuousOn_cosOscPrim hA_cont) ht)
    (ii_sub_exp_neg_mul (continuousOn_cos_oscPhase hA_cont) ht)
  rw [integral_dsub_exp_neg_mul (continuousOn_cosOscPrim hA_cont) ht] at hibp
  simp only [sub_self, zero_mul, sub_zero, cosOscPrim_zero, mul_zero] at hibp
  linarith
private lemma tendsto_conv_kernel_of_tendsto {K g : ℝ → ℝ}
    (hK_int : IntegrableOn K (Set.Ioi 0) volume)
    (hK_ii : ∀ {h : ℝ → ℝ} {t : ℝ}, ContinuousOn h (Set.Ici 0) → 0 ≤ t →
      IntervalIntegrable (fun s ↦ K (t - s) * h s) volume 0 t)
    (hg_cont : ContinuousOn g (Set.Ici 0)) {L : ℝ} (hg_lim : Tendsto g atTop (𝓝 L))
    (hconst_lim : Tendsto (fun t ↦ ∫ s in (0 : ℝ)..t, K (t - s) * L) atTop (𝓝 L)) :
    Tendsto (fun t ↦ ∫ s in (0 : ℝ)..t, K (t - s) * g s) atTop (𝓝 L) := by
  let g₀ : ℝ → ℝ := fun s ↦ g s - L
  have hg₀_cont : ContinuousOn g₀ (Set.Ici 0) := hg_cont.sub continuousOn_const
  have hg₀_lim : Tendsto g₀ atTop (𝓝 0) := by
    simpa [g₀] using hg_lim.sub (tendsto_const_nhds (x := L))
  have hconv0 := tendsto_halfLineConv_zero_of_bdd hK_int
    (hg₀_cont.locallyIntegrableOn measurableSet_Ici)
    (bdd_of_continuousOn_Ici_of_tendsto_zero hg₀_cont hg₀_lim) hg₀_lim
  refine (by simpa using hconv0.add hconst_lim :
    Tendsto (fun t ↦ (∫ s in (0 : ℝ)..t, K (t - s) * g₀ s) +
      ∫ s in (0 : ℝ)..t, K (t - s) * L) atTop (𝓝 L)).congr'
    ((Filter.eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
  rw [← intervalIntegral.integral_add (hK_ii hg₀_cont ht) (hK_ii continuousOn_const ht)]
  exact intervalIntegral.integral_congr fun s _ ↦ by dsimp only [g₀]; ring
private lemma tendsto_conv_exp_neg_of_tendsto {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Ici 0)) {L : ℝ} (hg_lim : Tendsto g atTop (𝓝 L)) :
    Tendsto (fun t ↦ ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * g s) atTop (𝓝 L) := by
  refine tendsto_conv_kernel_of_tendsto integrableOn_exp_neg_Ioi
    (fun hh ht ↦ ii_exp_neg_mul hh ht) hg_cont hg_lim
    ((by simpa using (tendsto_const_nhds (x := L)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)) :
      Tendsto (fun t : ℝ ↦ L * (1 - Real.exp (-t))) atTop (𝓝 L)).congr'
      ((Filter.eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ ?_))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-(t - s)) * L).continuousOn)
    (fun s _ ↦ (hasDerivAt_exp_neg_sub t s).mul_const L) (ii_exp_neg_mul continuousOn_const ht)
  simp only [sub_self, neg_zero, Real.exp_zero, one_mul, sub_zero] at hftc; linarith
private lemma tendsto_conv_t_exp_neg_of_tendsto {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Ici 0)) {L : ℝ} (hg_lim : Tendsto g atTop (𝓝 L)) :
    Tendsto (fun t ↦ ∫ s in (0 : ℝ)..t, (t - s) * Real.exp (-(t - s)) * g s) atTop (𝓝 L) := by
  have hlim0 : Tendsto (fun t : ℝ ↦ L * (1 - (t + 1) * Real.exp (-t))) atTop (𝓝 L) := by
    have h1 : Tendsto (fun t : ℝ ↦ t * Real.exp (-t)) atTop (𝓝 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).congr (fun t ↦ by simp)
    have h2 : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    simpa [add_mul] using (tendsto_const_nhds (x := L)).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (h1.add h2))
  refine tendsto_conv_kernel_of_tendsto integrableOn_mul_exp_neg_Ioi
    (fun hh ht ↦ ii_sub_exp_neg_mul hh ht) hg_cont hg_lim
    (hlim0.congr' ((Filter.eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ ?_))
  have hd : ∀ s ∈ Set.Ioo 0 t,
      HasDerivAt (fun r : ℝ ↦ ((t - r) + 1) * Real.exp (-(t - r)) * L)
        ((t - s) * Real.exp (-(t - s)) * L) s := fun s _ ↦
    (((((hasDerivAt_id s).const_sub t).add_const (1 : ℝ)).mul
      (hasDerivAt_exp_neg_sub t s)).mul_const L).congr_deriv (by dsimp only [id_eq]; ring)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    ((by fun_prop : Continuous fun s : ℝ ↦ ((t - s) + 1) * Real.exp (-(t - s)) * L).continuousOn)
    hd (ii_sub_exp_neg_mul continuousOn_const ht)
  simp only [sub_self, zero_add, neg_zero, Real.exp_zero, one_mul, sub_zero] at hftc; linarith

/-- **Lemma 14 (`lemma.osc`)**: for strictly positive, strictly increasing
`A ∈ C¹([0, ∞))` with `A(t) → ∞`, the oscillatory forcing `f = oscillatoryForcing A` obeys:
- `limsupAbs f = ⊤`;
- (i) `y1 f` is bounded on `[0, ∞)` and does not tend to `0` as `t → ∞`;
- (ii) `y2 f t → 0` as `t → ∞`. -/
theorem lemma_oscillatoryForcing {A : ℝ → ℝ}
    (hA_cd : ContDiffOn ℝ 1 A (Set.Ici 0)) (hA_pos : ∀ t ≥ (0 : ℝ), 0 < A t)
    (hA_mono : StrictMonoOn A (Set.Ici 0)) (hA_lim : Tendsto A atTop atTop) :
    let f := oscillatoryForcing A
    limsupAbs f = ⊤ ∧
      (∃ B > 0, ∀ t ≥ 0, |y1 f t| ≤ B) ∧
      ¬ Tendsto (y1 f) atTop (𝓝 0) ∧
      Tendsto (y2 f) atTop (𝓝 0) := by
  intro f
  have hA_cont : ContinuousOn A (Set.Ici 0) := hA_cd.continuousOn
  have hlimsup_f : limsupAbs f = ⊤ := by
    refine limsupAbs_eq_top_of_frequently fun M _ N ↦ ?_
    obtain ⟨T, hT⟩ := eventually_atTop.mp (hA_lim.eventually (eventually_gt_atTop M))
    obtain ⟨t, ht_ge, hBt⟩ :=
      exists_ge_oscPhase_eq_pi_mul hA_cont hA_pos hA_mono (Real.pi / 2) (max N (max T 0))
    have hft : |f t| = A t := by
      change |A t * Real.sin (oscPhase A t)| = A t
      rw [← hBt, Real.sin_periodic.nat_mul, Real.sin_pi_div_two, mul_one,
        abs_of_pos (hA_pos t (((le_max_right T 0).trans (le_max_right N _)).trans ht_ge))]
    exact ⟨t, (le_max_left N _).trans ht_ge,
      hft ▸ hT t (((le_max_left T 0).trans (le_max_right N _)).trans ht_ge)⟩
  obtain ⟨L, hC_lim⟩ := exists_tendsto_cosOscPrim hA_cd hA_pos hA_mono hA_lim
  have hC_cont := continuousOn_cosOscPrim hA_cont
  have hconv1_lim := tendsto_conv_exp_neg_of_tendsto hC_cont hC_lim
  have hconv2_lim := tendsto_conv_t_exp_neg_of_tendsto hC_cont hC_lim
  have hJ_lim : Tendsto (fun t ↦ ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * Real.cos (oscPhase A s))
      atTop (𝓝 0) :=
    (by simpa using hC_lim.sub hconv1_lim :
      Tendsto (fun t ↦ cosOscPrim A t - ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * cosOscPrim A s)
        atTop (𝓝 0)).congr'
      ((Filter.eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦
        (conv_cosOsc_eq_cosOscPrim_sub hA_cont ht).symm)
  have hK_lim : Tendsto
      (fun t ↦ ∫ s in (0 : ℝ)..t, (t - s) * Real.exp (-(t - s)) * Real.cos (oscPhase A s))
      atTop (𝓝 0) :=
    (by simpa using hconv1_lim.sub hconv2_lim :
      Tendsto (fun t ↦ (∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * cosOscPrim A s) -
        ∫ s in (0 : ℝ)..t, (t - s) * Real.exp (-(t - s)) * cosOscPrim A s) atTop (𝓝 0)).congr'
      ((Filter.eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦ (conv_t_cosOsc_eq hA_cont ht).symm)
  obtain ⟨MJ, hMJ⟩ := bdd_halfLineConv_of_bdd integrableOn_exp_neg_Ioi
    ((continuousOn_cos_oscPhase hA_cont).locallyIntegrableOn measurableSet_Ici)
    ⟨1, fun _ _ ↦ Real.abs_cos_le_one _⟩
  have hy1_bdd : ∃ B > 0, ∀ t ≥ 0, |y1 f t| ≤ B := by
    refine ⟨max MJ 0 + 3, by positivity, fun t ht ↦ ?_⟩
    rw [y1_oscillatoryForcing_eq hA_cont ht]
    have h1 : |-Real.cos (oscPhase A t)| ≤ 1 := by rw [abs_neg]; exact Real.abs_cos_le_one _
    have h2 : |Real.exp (-t)| ≤ 1 := by
      rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.mpr (by linarith)
    have h3 := (hMJ t ht).trans (le_max_left MJ 0)
    have htri := abs_add_le (-Real.cos (oscPhase A t) + Real.exp (-t))
      (∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * Real.cos (oscPhase A s))
    have htri' := abs_add_le (-Real.cos (oscPhase A t)) (Real.exp (-t)); linarith
  have hy1_not_lim : ¬ Tendsto (y1 f) atTop (𝓝 0) := by
    intro hlim
    have hcos_lim : Tendsto (fun t ↦ Real.cos (oscPhase A t)) atTop (𝓝 0) :=
      (by simpa using ((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).add hJ_lim).sub hlim :
        Tendsto (fun t ↦ Real.exp (-t) +
          (∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * Real.cos (oscPhase A s)) - y1 f t)
          atTop (𝓝 0)).congr'
        ((Filter.eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by
          rw [y1_oscillatoryForcing_eq hA_cont ht]; ring)
    obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hcos_lim (1 / 2) (by norm_num)
    obtain ⟨t, ht_ge, hBt⟩ := exists_ge_oscPhase_eq_pi_mul hA_cont hA_pos hA_mono 0 (max T 0)
    have hlt := hT t ((le_max_left T 0).trans ht_ge)
    rw [← hBt, Real.cos_periodic.nat_mul, Real.cos_zero, Real.dist_eq, sub_zero, abs_one] at hlt
    linarith
  have hy2_lim : Tendsto (y2 f) atTop (𝓝 0) :=
    (by simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1 |>.congr fun t ↦ by simp).add
        hK_lim).sub hJ_lim :
      Tendsto (fun t ↦ t * Real.exp (-t) +
        (∫ s in (0 : ℝ)..t, (t - s) * Real.exp (-(t - s)) * Real.cos (oscPhase A s)) -
        ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * Real.cos (oscPhase A s))
        atTop (𝓝 0)).congr'
      ((Filter.eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦
        (y2_oscillatoryForcing_eq hA_cont ht).symm)
  exact ⟨hlimsup_f, hy1_bdd, hy1_not_lim, hy2_lim⟩

/-! ### 4. Proposition 15 — Solution Asymptotics under Oscillatory Forcing -/

/-- **Proposition 15 (canonical solution form)**: for `0 < a`, `0 < b`, and
`f = oscillatoryForcing A` with `A` as in Lemma 14, `x = canonicalSol a b f ξ₀ ξ₁` satisfies
`x''(t) = f(t) + O(1)`, `limsupAbs x'' = ⊤`, `0 < limsupAbs x' < ⊤`, and `x(t) → 0`. -/
theorem oscillatory_forcing_canonicalSol_asymptotics {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {A : ℝ → ℝ} (hA_cd : ContDiffOn ℝ 1 A (Set.Ici 0)) (hA_pos : ∀ t ≥ (0 : ℝ), 0 < A t)
    (hA_mono : StrictMonoOn A (Set.Ici 0)) (hA_lim : Tendsto A atTop atTop) (ξ₀ ξ₁ : ℝ) :
    let f := oscillatoryForcing A
    let x := canonicalSol a b f ξ₀ ξ₁
    (∃ M > 0, ∀ t > 0, |deriv (deriv x) t - f t| ≤ M) ∧
      limsupAbs (deriv (deriv x)) = ⊤ ∧
      (0 < limsupAbs (deriv x) ∧ limsupAbs (deriv x) < ⊤) ∧
      Tendsto x atTop (𝓝 0) := by
  intro f x
  obtain ⟨hlim_f, hy1_bdd, hy1_not_lim, hy2_lim⟩ :=
    lemma_oscillatoryForcing hA_cd hA_pos hA_mono hA_lim
  have hf_cont := continuousOn_oscillatoryForcing hA_cd.continuousOn
  have hf_loc : LocallyIntegrableOn f (Set.Ici 0) volume :=
    hf_cont.locallyIntegrableOn measurableSet_Ici
  have hy2_cont : ContinuousOn (y2 f) (Set.Ici 0) := (y2_isSecondOrderCaratheodorySol hf_loc).2.1
  have hconv_y2_lim := tendsto_halfLineConv_zero_of_bdd
    (((integrableOn_second_deriv_kernelK ha hb).add
      ((integrableOn_deriv_kernelK ha hb).const_mul 2)).add (integrableOn_kernelK ha hb))
    (hy2_cont.locallyIntegrableOn measurableSet_Ici)
    (bdd_of_continuousOn_Ici_of_tendsto_zero hy2_cont hy2_lim) hy2_lim
  have hx0_lim : Tendsto (zeroInitSol a b f) atTop (𝓝 0) :=
    (by simpa using hy2_lim.add hconv_y2_lim :
      Tendsto (fun t ↦ y2 f t + ∫ s in (0 : ℝ)..t,
        (deriv (deriv (kernelK a b)) (t - s) + 2 * deriv (kernelK a b) (t - s) +
          kernelK a b (t - s)) * y2 f s) atTop (𝓝 0)).congr'
      ((Filter.eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦
        (zeroInitSol_eq_y2_add_conv a b hf_loc ht).symm)
  have hx_lim : Tendsto x atTop (𝓝 0) :=
    (by simpa using (tendsto_homSol_zero ha hb ξ₀ ξ₁).add hx0_lim :
      Tendsto (fun t ↦ homSol a b ξ₀ ξ₁ t + zeroInitSol a b f t) atTop (𝓝 0)).congr
      fun t ↦ (canonicalSol_def a b f ξ₀ ξ₁ t).symm
  have hb_all := tfae_bdd_canonicalSol_deriv_y1_movingAvg ha hb hf_loc
  have h21 : (∃ B > 0, ∀ t ≥ 0, |y1 (oscillatoryForcing A) t| ≤ B) ↔
      ∀ ξ₀ ξ₁ : ℝ, ∃ B > 0, ∀ t ≥ 0,
        |canonicalSol a b (oscillatoryForcing A) ξ₀ ξ₁ t| ≤ B ∧
        |deriv (canonicalSol a b (oscillatoryForcing A) ξ₀ ξ₁) t| ≤ B := hb_all.out 2 1
  obtain ⟨B, hB_pos, hB⟩ := h21.mp hy1_bdd ξ₀ ξ₁
  have hdiff_bdd : ∃ M > 0, ∀ t > 0, |deriv (deriv x) t - f t| ≤ M := by
    refine ⟨(|a| + |b|) * B + 1, by positivity, fun t ht ↦ ?_⟩
    rw [show deriv (deriv x) t - f t = -a * deriv x t - b * x t by
      rw [second_deriv_canonicalSol_eq_of_continuousOn a b hf_cont ξ₀ ξ₁ ht]; ring]
    have htri := abs_sub (-a * deriv x t) (b * x t)
    rw [abs_mul, abs_neg, abs_mul] at htri
    obtain ⟨hx_le, hdx_le⟩ := hB t ht.le; nlinarith [abs_nonneg a, abs_nonneg b]
  obtain ⟨M, hM_pos, hM⟩ := hdiff_bdd
  have hlimsup_x2 : limsupAbs (deriv (deriv x)) = ⊤ := by
    refine limsupAbs_eq_top_of_frequently fun R hR N ↦ ?_
    have hfreq_f : ∃ᶠ t in atTop, ENNReal.ofReal (R + M + 1) < ENNReal.ofReal |f t| := by
      by_contra hnot; rw [Filter.not_frequently] at hnot
      have hle : limsupAbs f ≤ ENNReal.ofReal (R + M + 1) := by
        rw [limsupAbs_def]
        exact Filter.limsup_le_of_le (by isBoundedDefault) (hnot.mono fun _ h ↦ not_lt.mp h)
      rw [hlim_f] at hle; exact not_lt_of_ge hle ENNReal.ofReal_lt_top
    obtain ⟨t, ht_ge, hft_gt⟩ := Filter.frequently_atTop.mp hfreq_f (max N 1)
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ((le_max_right N 1).trans ht_ge)
    have hft_real : R + M + 1 < |f t| :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mp hft_gt
    have h1 : |f t| - |deriv (deriv x) t| ≤ |deriv (deriv x) t - f t| := by
      rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
    exact ⟨t, (le_max_left N 1).trans ht_ge, by linarith [hM t ht_pos]⟩
  have hlimsup_x1_lt : limsupAbs (deriv x) < ⊤ := by
    rw [limsupAbs_def]
    exact lt_of_le_of_lt (Filter.limsup_le_of_le (by isBoundedDefault)
      ((Filter.eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ ENNReal.ofReal_le_ofReal (hB t ht).2))
      (ENNReal.ofReal_lt_top (r := B))
  have hlimsup_x1_pos : 0 < limsupAbs (deriv x) := by
    rw [pos_iff_ne_zero]; intro hzero
    have hdx_lim : Tendsto (deriv x) atTop (𝓝 0) := limsupAbs_eq_zero_iff.mp hzero
    obtain ⟨_, hx_cont, v, hv0, hv, hX⟩ :=
      canonicalSol_isSecondOrderCaratheodorySol a b hf_loc ξ₀ ξ₁
    have hv_cont : ContinuousOn v (Set.Ici 0) :=
      ((PiLp.continuous_apply 2 (fun _ : Unit ⊕ Unit ↦ ℝ) (Sum.inr ())).comp_continuousOn
        hX.continuousOn).congr fun _ _ ↦ rfl
    have hv_lim : Tendsto v atTop (𝓝 0) := hdx_lim.congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦
        ((hv t ht.le).hasDerivAt (Ici_mem_nhds ht)).deriv)
    have hv_bdd : ∃ Bv, ∀ t ≥ 0, |v t| ≤ Bv := by
      refine ⟨max B |ξ₁|, fun t ht ↦ ?_⟩
      rcases ht.eq_or_lt with rfl | hpos
      · rw [hv0]; exact le_max_right B |ξ₁|
      · rw [((hv t ht).hasDerivAt (Ici_mem_nhds hpos)).deriv.symm]
        exact (hB t ht).2.trans (le_max_left B |ξ₁|)
    have hconv_v := tendsto_halfLineConv_zero_of_bdd integrableOn_exp_neg_Ioi
      (hv_cont.locallyIntegrableOn measurableSet_Ici) hv_bdd hv_lim
    have hconv_x := tendsto_halfLineConv_zero_of_bdd integrableOn_exp_neg_Ioi
      (hx_cont.locallyIntegrableOn measurableSet_Ici) ⟨B, fun t ht ↦ (hB t ht).1⟩ hx_lim
    have htot := ((hv_lim.sub (by simpa using
        (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).mul_const ξ₁ :
        Tendsto (fun t : ℝ ↦ Real.exp (-t) * ξ₁) atTop (𝓝 0))).add
      (hconv_v.const_mul (a - 1))).add (hconv_x.const_mul b)
    simp only [sub_zero, mul_zero, add_zero] at htot
    exact hy1_not_lim (htot.congr' ((Filter.eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦
      (y1_eq_of_isSecondOrderCaratheodorySol hf_loc hv0 hX ht).symm))
  exact ⟨⟨M, hM_pos, hM⟩, hlimsup_x2, ⟨hlimsup_x1_pos, hlimsup_x1_lt⟩, hx_lim⟩

/-- **Proposition 15 (general Carathéodory solution form)**: for `0 < a`, `0 < b`, and
`f = oscillatoryForcing A` with `A` as in Lemma 14, every second-order Carathéodory solution `x`
with initial state `(ξ₀, ξ₁)` satisfies `x''(t) = f(t) + O(1)`, `limsupAbs x'' = ⊤`,
`0 < limsupAbs x' < ⊤`, and `x(t) → 0` as `t → ∞`. -/
theorem oscillatory_forcing_sol_asymptotics {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {A : ℝ → ℝ} (hA_cd : ContDiffOn ℝ 1 A (Set.Ici 0)) (hA_pos : ∀ t ≥ (0 : ℝ), 0 < A t)
    (hA_mono : StrictMonoOn A (Set.Ici 0)) (hA_lim : Tendsto A atTop atTop)
    {ξ₀ ξ₁ : ℝ} {x : ℝ → ℝ}
    (hx : IsSecondOrderCaratheodorySol a b (oscillatoryForcing A) ξ₀ ξ₁ x) :
    let f := oscillatoryForcing A
    (∃ M > 0, ∀ t > 0, |deriv (deriv x) t - f t| ≤ M) ∧
      limsupAbs (deriv (deriv x)) = ⊤ ∧
      (0 < limsupAbs (deriv x) ∧ limsupAbs (deriv x) < ⊤) ∧
      Tendsto x atTop (𝓝 0) := by
  intro f
  obtain ⟨⟨M, hM_pos, hM⟩, hlim2, hlim1, hlim0⟩ :=
    oscillatory_forcing_canonicalSol_asymptotics ha hb hA_cd hA_pos hA_mono hA_lim ξ₀ ξ₁
  have heq_on := eqOn_canonicalSol_of_isSecondOrderCaratheodorySol hx
  have hev1_nhds : ∀ {t : ℝ}, 0 < t → deriv x =ᶠ[𝓝 t] deriv (canonicalSol a b f ξ₀ ξ₁) :=
    fun {t} ht ↦ Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht) fun s hs ↦
      (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hs) fun r hr ↦ heq_on hr.le).deriv_eq
  have hc1 : limsupAbs (deriv x) = limsupAbs (deriv (canonicalSol a b f ξ₀ ξ₁)) := by
    simp only [limsupAbs_def]
    exact Filter.limsup_congr ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ by
      rw [(hev1_nhds ht).eq_of_nhds])
  have hc2 :
      limsupAbs (deriv (deriv x)) = limsupAbs (deriv (deriv (canonicalSol a b f ξ₀ ξ₁))) := by
    simp only [limsupAbs_def]
    exact Filter.limsup_congr ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ by
      rw [(hev1_nhds ht).deriv_eq])
  refine ⟨⟨M, hM_pos, fun t ht ↦ ?_⟩, hc2.trans hlim2,
    ⟨hc1 ▸ hlim1.1, hc1 ▸ hlim1.2⟩, hlim0.congr' ?_⟩
  · rw [(hev1_nhds ht).deriv_eq]; exact hM t ht
  · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht; exact (heq_on ht).symm

/-! ### 5. Section 1 Explicit Example and Intended-Domain Non-Vacuity Witness -/

/-- Explicit forcing `f(t) = -4e^{3t}sin(e^{2t}-1) + 10e^t cos(e^{2t}-1) + 2e^{-t}sin(e^{2t}-1)`
from Section 1 of Appleby and Pal (`arXiv:2603.25545`). -/
@[expose] noncomputable def section1ExampleForcing (t : ℝ) : ℝ :=
  -4 * Real.exp (3 * t) * Real.sin (Real.exp (2 * t) - 1) +
    10 * Real.exp t * Real.cos (Real.exp (2 * t) - 1) +
    2 * Real.exp (-t) * Real.sin (Real.exp (2 * t) - 1)

/-- Explicit solution `x(t) = e^{-t} sin(e^{2t} - 1)` of `x'' + 5x' + 6x = f(t)` with
`x(0) = 0, x'(0) = 2` from Section 1 of Appleby and Pal (`arXiv:2603.25545`). -/
@[expose] noncomputable def section1ExampleSol (t : ℝ) : ℝ :=
  Real.exp (-t) * Real.sin (Real.exp (2 * t) - 1)

private noncomputable def section1ExampleVel (t : ℝ) : ℝ :=
  -Real.exp (-t) * Real.sin (Real.exp (2 * t) - 1) +
    2 * Real.exp t * Real.cos (Real.exp (2 * t) - 1)

private noncomputable def section1ExampleAcc (t : ℝ) : ℝ :=
  Real.exp (-t) * Real.sin (Real.exp (2 * t) - 1) -
    4 * Real.exp (3 * t) * Real.sin (Real.exp (2 * t) - 1)
private lemma hasDerivAt_exp_two_mul (t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ Real.exp (2 * r)) (2 * Real.exp (2 * t)) t := by
  have h1 : HasDerivAt (fun r : ℝ ↦ 2 * r) 2 t := by simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
  simpa only [Function.comp_def, mul_comm] using (Real.hasDerivAt_exp (2 * t)).comp t h1
private lemma hasDerivAt_exp_neg (t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ Real.exp (-r)) (-Real.exp (-t)) t := by
  simpa only [Function.comp_def, mul_neg_one] using
    (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
private lemma hasDerivAt_section1ExampleSol (t : ℝ) :
    HasDerivAt section1ExampleSol (section1ExampleVel t) t := by
  refine ((hasDerivAt_exp_neg t).mul ((Real.hasDerivAt_sin (Real.exp (2 * t) - 1)).comp t
    ((hasDerivAt_exp_two_mul t).sub_const 1))).congr_deriv ?_
  unfold section1ExampleVel; dsimp only [Function.comp_def]
  have hexp : Real.exp (-t) * Real.exp (2 * t) = Real.exp t := by rw [← Real.exp_add]; congr 1; ring
  linear_combination 2 * Real.cos (Real.exp (2 * t) - 1) * hexp
private lemma hasDerivAt_section1ExampleVel (t : ℝ) :
    HasDerivAt section1ExampleVel (section1ExampleAcc t) t := by
  have hd1 : HasDerivAt (fun r : ℝ ↦ -Real.exp (-r)) (Real.exp (-t)) t := by
    have h2 : HasDerivAt (fun r : ℝ ↦ (0 : ℝ) - Real.exp (-r)) (Real.exp (-t)) t :=
      ((hasDerivAt_const t (0 : ℝ)).sub (hasDerivAt_exp_neg t)).congr_deriv (by ring)
    simpa only [zero_sub] using h2
  refine ((hd1.mul ((Real.hasDerivAt_sin (Real.exp (2 * t) - 1)).comp t
      ((hasDerivAt_exp_two_mul t).sub_const 1))).add
    (((Real.hasDerivAt_exp t).const_mul 2).mul ((Real.hasDerivAt_cos (Real.exp (2 * t) - 1)).comp t
      ((hasDerivAt_exp_two_mul t).sub_const 1)))).congr_deriv ?_
  unfold section1ExampleAcc; dsimp only [Function.comp_def]
  have hexp1 : Real.exp (-t) * Real.exp (2 * t) = Real.exp t := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp2 : Real.exp t * Real.exp (2 * t) = Real.exp (3 * t) := by
    rw [← Real.exp_add]; congr 1; ring
  linear_combination -2 * Real.cos (Real.exp (2 * t) - 1) * hexp1 -
    4 * Real.sin (Real.exp (2 * t) - 1) * hexp2

private lemma tendsto_half_log_add_nat_mul_two_pi {c : ℝ} (hc : 0 < c) :
    Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) * Real.log (c + (k : ℝ) * (2 * Real.pi))) atTop atTop ∧
      ∀ k : ℕ, Real.exp (2 * ((1 / 2 : ℝ) * Real.log (c + (k : ℝ) * (2 * Real.pi)))) =
        c + (k : ℝ) * (2 * Real.pi) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  refine ⟨(Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left atTop c
      (tendsto_natCast_atTop_atTop.atTop_mul_const h2pi))).const_mul_atTop (by norm_num),
    fun k ↦ ?_⟩
  rw [show 2 * ((1 / 2 : ℝ) * Real.log (c + (k : ℝ) * (2 * Real.pi))) =
    Real.log (c + (k : ℝ) * (2 * Real.pi)) by ring, Real.exp_log (by positivity)]

/-- **Section 1 Explicit Example**: `x(t) = e^{-t} sin(e^{2t} - 1)` is the Carathéodory
solution of `x'' + 5x' + 6x = section1ExampleForcing` with `x(0) = 0, x'(0) = 2`, satisfies
`x(t) → 0` as `t → ∞`, and has `limsupAbs x' = ⊤` and `limsupAbs x'' = ⊤`. -/
theorem section1_explicit_oscillatory_example :
    IsSecondOrderCaratheodorySol 5 6 section1ExampleForcing 0 2 section1ExampleSol ∧
      Tendsto section1ExampleSol atTop (𝓝 0) ∧
      limsupAbs (deriv section1ExampleSol) = ⊤ ∧
      limsupAbs (deriv (deriv section1ExampleSol)) = ⊤ := by
  have hx_cont : Continuous section1ExampleSol := by unfold section1ExampleSol; fun_prop
  have hv_cont : Continuous section1ExampleVel := by unfold section1ExampleVel; fun_prop
  have hsol_ode : ODE.IsLinearCaratheodorySolFrom (companionCLM 5 6)
      (forcingVec section1ExampleForcing) 0 (stateVec section1ExampleSol section1ExampleVel) := by
    have heq : stateVec section1ExampleSol section1ExampleVel = fun r ↦
        section1ExampleSol r • EuclideanSpace.single (Sum.inl ()) (1 : ℝ) +
          section1ExampleVel r • EuclideanSpace.single (Sum.inr ()) (1 : ℝ) :=
      funext fun r ↦ by ext i; cases i <;> simp [stateVec_def, EuclideanSpace.single]
    have hZ_cont : Continuous (stateVec section1ExampleSol section1ExampleVel) := by
      rw [heq]; exact (hx_cont.smul continuous_const).add (hv_cont.smul continuous_const)
    have hf_cont : Continuous (forcingVec section1ExampleForcing) := by
      have h1 : Continuous section1ExampleForcing := by unfold section1ExampleForcing; fun_prop
      rw [show forcingVec section1ExampleForcing = fun r ↦
          section1ExampleForcing r • EuclideanSpace.single (Sum.inr ()) (1 : ℝ) from
        funext fun r ↦ by ext i; cases i <;> simp [forcingVec_def, EuclideanSpace.single]]
      exact h1.smul continuous_const
    rw [ODE.isLinearCaratheodorySolFrom_iff]
    refine ⟨hZ_cont.continuousOn, fun T _ ↦ ⟨hf_cont.intervalIntegrable 0 T, fun t ht ↦ ?_⟩⟩
    have hZ_deriv : ∀ r ∈ Set.Ioo 0 t,
        HasDerivAt (stateVec section1ExampleSol section1ExampleVel)
          (companionCLM 5 6 (stateVec section1ExampleSol section1ExampleVel r) +
            forcingVec section1ExampleForcing r) r := by
      intro r _; rw [heq]
      refine (((hasDerivAt_section1ExampleSol r).smul_const
          (EuclideanSpace.single (Sum.inl ()) (1 : ℝ))).add
        ((hasDerivAt_section1ExampleVel r).smul_const
          (EuclideanSpace.single (Sum.inr ()) (1 : ℝ)))).congr_deriv ?_
      ext i; cases i with
      | inl u => cases u; simp [companionCLM_apply_inl, forcingVec_apply_inl, EuclideanSpace.single]
      | inr u =>
        cases u
        simp only [PiLp.add_apply, PiLp.smul_apply, ne_eq, reduceCtorEq, not_false_eq_true,
          PiLp.single_eq_of_ne, smul_eq_mul, mul_zero, PiLp.single_eq_same, mul_one, zero_add,
          map_add, map_smul, companionCLM_apply_inr, sub_zero, mul_neg, zero_sub,
          forcingVec_apply_inr]
        unfold section1ExampleAcc section1ExampleSol section1ExampleVel section1ExampleForcing; ring
    exact eq_add_of_sub_eq' (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      hZ_cont.continuousOn hZ_deriv
      ((((companionCLM 5 6).continuous.comp hZ_cont).add hf_cont).intervalIntegrable 0 t)).symm
  have hsol : IsSecondOrderCaratheodorySol 5 6 section1ExampleForcing 0 2 section1ExampleSol :=
    ⟨by simp [section1ExampleSol], hx_cont.continuousOn, section1ExampleVel,
      by simp [section1ExampleVel],
      fun r _ ↦ (hasDerivAt_section1ExampleSol r).hasDerivWithinAt, hsol_ode⟩
  have hlim0 : Tendsto section1ExampleSol atTop (𝓝 0) :=
    squeeze_zero_norm' ((Filter.eventually_ge_atTop (0 : ℝ)).mono fun t _ ↦ by
      rw [Real.norm_eq_abs]; unfold section1ExampleSol; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.exp_nonneg _) (Real.abs_sin_le_one _))
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
  have hderiv1 : deriv section1ExampleSol = section1ExampleVel :=
    funext fun t ↦ (hasDerivAt_section1ExampleSol t).deriv
  have hlim1 : limsupAbs (deriv section1ExampleSol) = ⊤ := by
    rw [hderiv1]
    obtain ⟨hu_lim, hu_exp⟩ := tendsto_half_log_add_nat_mul_two_pi zero_lt_one
    set u : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) * Real.log (1 + (k : ℝ) * (2 * Real.pi))
    refine limsupAbs_eq_top_of_seq u hu_lim ?_
    rw [show (fun k : ℕ ↦ |section1ExampleVel (u k)|) = fun k : ℕ ↦ 2 * Real.exp (u k) from
      funext fun k ↦ by
        unfold section1ExampleVel
        rw [show Real.exp (2 * u k) - 1 = 0 + (k : ℝ) * (2 * Real.pi) by linarith [hu_exp k],
          Real.sin_periodic.nat_mul, Real.cos_periodic.nat_mul, Real.sin_zero, Real.cos_zero]
        simp [abs_of_pos (Real.exp_pos (u k))]]
    exact (Real.tendsto_exp_atTop.comp hu_lim).const_mul_atTop two_pos
  have hlim2 : limsupAbs (deriv (deriv section1ExampleSol)) = ⊤ := by
    rw [hderiv1, show deriv section1ExampleVel = section1ExampleAcc from
      funext fun t ↦ (hasDerivAt_section1ExampleVel t).deriv]
    obtain ⟨hu_lim, hu_exp⟩ :=
      tendsto_half_log_add_nat_mul_two_pi (by positivity : 0 < 1 + Real.pi / 2)
    set u : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) * Real.log (1 + Real.pi / 2 + (k : ℝ) * (2 * Real.pi))
    have hlb : Tendsto (fun k : ℕ ↦ 4 * Real.exp (3 * u k) - 1) atTop atTop :=
      ((Real.tendsto_exp_atTop.comp (hu_lim.const_mul_atTop (by norm_num))).const_mul_atTop
        (by norm_num)).atTop_add tendsto_const_nhds
    refine limsupAbs_eq_top_of_seq u hu_lim
      (tendsto_atTop_mono' atTop ((hu_lim.eventually (eventually_ge_atTop (0 : ℝ))).mono
        fun k hk ↦ ?_) hlb)
    have hacc_eq : section1ExampleAcc (u k) = Real.exp (-u k) - 4 * Real.exp (3 * u k) := by
      unfold section1ExampleAcc
      rw [show Real.exp (2 * u k) - 1 = Real.pi / 2 + (k : ℝ) * (2 * Real.pi) by
        linarith [hu_exp k], Real.sin_periodic.nat_mul, Real.sin_pi_div_two]; ring
    have h1 : Real.exp (-u k) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h2 : 1 ≤ Real.exp (3 * u k) := Real.one_le_exp (by linarith)
    dsimp only; rw [hacc_eq, abs_of_neg (by linarith)]; linarith
  exact ⟨hsol, hlim0, hlim1, hlim2⟩

/-- **Intended-Domain Non-Vacuity Witness**: the concrete parameters `a = 5 > 0`, `b = 6 > 0`, and
amplitude `A(t) = 2 e^{2t}` jointly satisfy every hypothesis of Lemma 14, Proposition 15, and
Theorem 1, producing `oscillatoryForcing A t = 2 e^{2t} sin(e^{2t} - 1)`. -/
theorem intended_domain_nonvacuity_witness :
    let a : ℝ := 5
    let b : ℝ := 6
    let A : ℝ → ℝ := fun t ↦ 2 * Real.exp (2 * t)
    0 < a ∧ 0 < b ∧
      ContDiffOn ℝ 1 A (Set.Ici 0) ∧
      (∀ t ≥ (0 : ℝ), 0 < A t) ∧
      StrictMonoOn A (Set.Ici 0) ∧
      Tendsto A atTop atTop ∧
      LocallyIntegrableOn (oscillatoryForcing A) (Set.Ici 0) volume ∧
      ∀ t : ℝ, oscillatoryForcing A t = 2 * Real.exp (2 * t) * Real.sin (Real.exp (2 * t) - 1) := by
  intro a b A
  have hA_cd : ContDiff ℝ 1 A := by dsimp only [A]; fun_prop
  have hosc_eq : ∀ t : ℝ,
      oscillatoryForcing A t = 2 * Real.exp (2 * t) * Real.sin (Real.exp (2 * t) - 1) := fun t ↦ by
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hasDerivAt_exp_two_mul s) (hA_cd.continuous.intervalIntegrable 0 t)
    simp only [mul_zero, Real.exp_zero] at h1; rw [oscillatoryForcing_def, h1]
  have hosc_cont : Continuous (oscillatoryForcing A) := by
    rw [show oscillatoryForcing A = fun t ↦
        2 * Real.exp (2 * t) * Real.sin (Real.exp (2 * t) - 1) from funext hosc_eq]; fun_prop
  exact ⟨by norm_num, by norm_num, hA_cd.contDiffOn, fun t _ ↦ by dsimp only [A]; positivity,
    fun x _ y _ hxy ↦ by dsimp only [A]; gcongr,
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop two_pos)).const_mul_atTop two_pos,
    hosc_cont.continuousOn.locallyIntegrableOn measurableSet_Ici, hosc_eq⟩

end Papers.arxiv_2603_25545

end
