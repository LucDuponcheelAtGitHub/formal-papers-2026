module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Del Vecchio Del Vecchio, "On the
   relaxation problem in statistical mechanics", arXiv:2608.30871 (v2),
   https://arxiv.org/abs/2608.30871. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_30871.RingOccupation
public import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Unknown Initial Conditions, Microcanonical Equivalence, and Information Gain on the Ring

Formalizes the unknown-initial-condition analysis of the single-particle ring model from *On the
relaxation problem in statistical mechanics* (`arXiv:2608.30871v2`, End Matter §2 and
Supplementary Material §2, Eqs. (21)–(29)): arc-covering duality between forward and backward
swept arcs, erasure of finite-horizon transients upon averaging over a uniform initial angle
$\theta_0$, exact identification of the unknown-initial-condition mixture $\mu_T^{\mathrm{unk}}$
with the microcanonical law $\mu_{\mathrm{mc}}$ at every finite horizon $T > 0$, expectation
indistinguishability of $\mu_{\mathrm{st}}$ and $\mu_{\mathrm{mc}}$ on even-velocity observables
$g(\theta, |\omega|)$, the exact Kullback–Leibler information gain
$D_{\mathrm{KL}}(\mu_{\mathrm{st}} \,\|\, \mu_{\mathrm{mc}}) = \log 2$, and the symmetrized
unknown-sign angular density $\rho_T^{\mathrm{sign}}(\theta)$.

## Main declarations
- `Papers.arxiv_2608_30871.mem_ringForwardArc_iff_mem_ringBackwardArc`,
  `Papers.arxiv_2608_30871.haarAddCircle_ringForwardArc`,
  `Papers.arxiv_2608_30871.haarAddCircle_ringBackwardArc`,
  `Papers.arxiv_2608_30871.inter_ringForwardArc_ringBackwardArc_subset`: arc-covering duality,
  Haar measures of swept arcs, and half-period disjointness away from $\theta_0$.
- `Papers.arxiv_2608_30871.haarAddCircle_bind_ringAngularMeasure`: transient erasure when
  averaging the finite-horizon angular law $(\rho_T(\theta \mid \theta_0)\,d\theta)$ over
  $\theta_0 \sim \mathrm{Haar}(\mathbb{T}_{2\pi})$ at every finite $T > 0$ (SM Eq. (26)).
- `Papers.arxiv_2608_30871.ringStationaryMeasure`,
  `Papers.arxiv_2608_30871.ringMicrocanonicalMeasure`,
  `Papers.arxiv_2608_30871.ringUnknownICMeasure`,
  `Papers.arxiv_2608_30871.ringUnknownICMeasure_eq_microcanonical`: stationary law
  $\mu_{\mathrm{st}}$, microcanonical law $\mu_{\mathrm{mc}}$, and exact identity
  $\mu_T^{\mathrm{unk}} = \mu_{\mathrm{mc}}$ for all $T > 0$ (EM §2, SM Eqs. (25)–(28)).
- `Papers.arxiv_2608_30871.integral_ringStationary_eq_microcanonical_of_abs`: expectation
  indistinguishability on observables $g(\theta, |\omega|)$ (End Matter §2).
- `Papers.arxiv_2608_30871.klDiv_ringStationary_ringMicrocanonical`: exact KL information gain
  $D_{\mathrm{KL}}(\mu_{\mathrm{st}} \,\|\, \mu_{\mathrm{mc}}) = \log 2$ for $\omega_0 \neq 0$
  (End Matter §2, SM §2).
- `Papers.arxiv_2608_30871.ringUnknownSignAngularDensity`,
  `Papers.arxiv_2608_30871.integral_ringUnknownSignAngularDensity_eq_one`,
  `Papers.arxiv_2608_30871.tendsto_ringUnknownSignAngularDensity_uniform`: known-$\theta_0$,
  unknown-sign angular density $\rho_T^{\mathrm{sign}}(\theta)$ and its relaxation to
  $(2\pi)^{-1}$ (SM Eq. (29)).

## Source correspondence
- End Matter §2: `ringStationaryMeasure`, `ringMicrocanonicalMeasure`,
  `integral_ringStationary_eq_microcanonical_of_timeRev_invariant`,
  `integral_ringStationary_eq_microcanonical_of_abs`,
  `klDiv_ringStationary_ringMicrocanonical`.
- SM §2 Eqs. (25)–(28) (`eq:rhoT_unk`–`eq:rho_micro_sm`):
  `mem_ringForwardArc_iff_mem_ringBackwardArc`, `haarAddCircle_ringBackwardArc`,
  `haarAddCircle_bind_ringAngularMeasure`, `ringUnknownICMeasure`,
  `ringUnknownICMeasure_eq_microcanonical`.
- SM §2 Eq. (29) (`eq:rho_unksign`): `inter_ringForwardArc_ringBackwardArc_subset`,
  `ringUnknownSignAngularDensity`, `ringUnknownSignAngularDensity_reflect`,
  `integral_ringUnknownSignAngularDensity_eq_one`,
  `tendsto_ringUnknownSignAngularDensity_uniform`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2608_30871

open MeasureTheory Set Filter
open scoped ENNReal Topology Pointwise

local instance instFactTwoPiPos' : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

section ArcCoveringAndTransientErasure

/-- Arc-covering duality: for $r \le 1$, a target angle $\theta$ belongs to the forward swept arc
$I_r^+(\theta_0)$ if and only if the initial angle $\theta_0$ belongs to the backward swept arc
$I_r^-(\theta)$ (SM §2, Eq. (26)). -/
theorem mem_ringForwardArc_iff_mem_ringBackwardArc (θ₀ θ : RingAngle) {r : ℝ} (hr1 : r ≤ 1) :
    θ ∈ ringForwardArc θ₀ r ↔ θ₀ ∈ ringBackwardArc θ r := by
  rw [← ringBackwardArc_eq_preimage_reflect θ r, mem_preimage,
    ringForwardArc_eq_preimage hr1 θ₀, ringForwardArc_eq_preimage hr1 θ,
    mem_preimage, mem_preimage]
  have hdiff : ((2 : ℕ) • θ - θ₀) - θ = θ - θ₀ := by abel
  rw [hdiff]

/-- For $r \le 1$, the backward swept arc $I_r^-(\theta_0)$ is Borel measurable. -/
theorem measurableSet_ringBackwardArc {r : ℝ} (hr1 : r ≤ 1) (θ₀ : RingAngle) :
    MeasurableSet (ringBackwardArc θ₀ r) := by
  rw [← ringBackwardArc_eq_preimage_reflect θ₀ r]
  exact (measurable_const.sub measurable_id) (measurableSet_ringForwardArc hr1 θ₀)

/-- For $r \le 1$, the Lebesgue volume of the backward swept arc $I_r^-(\theta_0)$ is $2\pi r$. -/
theorem volume_ringBackwardArc {r : ℝ} (hr1 : r ≤ 1) (θ₀ : RingAngle) :
    volume (ringBackwardArc θ₀ r) = ENNReal.ofReal (2 * Real.pi * r) := by
  let refl : RingAngle ≃ᵐ RingAngle :=
    (MeasurableEquiv.neg RingAngle).trans (MeasurableEquiv.addLeft ((2 : ℕ) • θ₀))
  have hrefl_apply : ∀ θ : RingAngle, refl θ = (2 : ℕ) • θ₀ - θ := fun _ ↦
    (sub_eq_add_neg _ _).symm
  have hrefl_mp : MeasurePreserving refl volume volume :=
    (measurePreserving_add_left volume ((2 : ℕ) • θ₀)).comp volume.measurePreserving_neg
  have hpre : refl ⁻¹' ringForwardArc θ₀ r = ringBackwardArc θ₀ r := by
    ext θ; simp only [mem_preimage, hrefl_apply]
    rw [← ringBackwardArc_eq_preimage_reflect θ₀ r, mem_preimage]
  rw [← hpre, hrefl_mp.measure_preimage (measurableSet_ringForwardArc hr1 θ₀).nullMeasurableSet,
    volume_ringForwardArc hr1 θ₀]

/-- Under the normalized Haar probability measure on $\mathbb{T}_{2\pi}$, the forward swept arc
$I_r^+(\theta_0)$ has measure $r$ for $r \le 1$. -/
theorem haarAddCircle_ringForwardArc {r : ℝ} (hr1 : r ≤ 1) (θ₀ : RingAngle) :
    AddCircle.haarAddCircle (ringForwardArc θ₀ r) = ENNReal.ofReal r := by
  have hvol := volume_ringForwardArc hr1 θ₀
  rw [AddCircle.volume_eq_smul_haarAddCircle, smul_apply, smul_eq_mul,
    ENNReal.ofReal_mul Real.two_pi_pos.le] at hvol
  exact (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'
    ENNReal.ofReal_ne_top).mp hvol

/-- Under the normalized Haar probability measure on $\mathbb{T}_{2\pi}$, the backward swept arc
$I_r^-(\theta_0)$ has measure $r$ for $r \le 1$ (SM Eq. (26)). -/
theorem haarAddCircle_ringBackwardArc {r : ℝ} (hr1 : r ≤ 1) (θ₀ : RingAngle) :
    AddCircle.haarAddCircle (ringBackwardArc θ₀ r) = ENNReal.ofReal r := by
  have hvol := volume_ringBackwardArc hr1 θ₀
  rw [AddCircle.volume_eq_smul_haarAddCircle, smul_apply, smul_eq_mul,
    ENNReal.ofReal_mul Real.two_pi_pos.le] at hvol
  exact (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'
    ENNReal.ofReal_ne_top).mp hvol

/-- When $r \le 1/2$, the forward swept arc $I_r^+(\theta_0)$ and backward swept arc
$I_r^-(\theta_0)$ intersect only at the initial angle $\theta_0$ (SM §2, Eq. (29)). -/
theorem inter_ringForwardArc_ringBackwardArc_subset {r : ℝ} (hr : r ≤ 1 / 2) (θ₀ : RingAngle) :
    ringForwardArc θ₀ r ∩ ringBackwardArc θ₀ r ⊆ {θ₀} := by
  intro θ ⟨hfwd, hbwd⟩
  have hr1 : r ≤ 1 := by linarith
  rw [ringForwardArc_eq_preimage hr1 θ₀, mem_preimage, mem_Ico] at hfwd
  rw [← ringBackwardArc_eq_preimage_reflect θ₀ r, mem_preimage,
    ringForwardArc_eq_preimage hr1 θ₀, mem_preimage, mem_Ico] at hbwd
  set x : ℝ := (AddCircle.equivIco (2 * Real.pi) 0 (θ - θ₀) : ℝ)
  set y : ℝ := (AddCircle.equivIco (2 * Real.pi) 0 (((2 : ℕ) • θ₀ - θ) - θ₀) : ℝ)
  have hx_coe : (x : RingAngle) = θ - θ₀ := AddCircle.coe_equivIco
  have hy_coe : (y : RingAngle) = θ₀ - θ := by
    have hsub : ((2 : ℕ) • θ₀ - θ) - θ₀ = θ₀ - θ := by abel
    simpa only [y, hsub] using (AddCircle.coe_equivIco :
      (((AddCircle.equivIco (2 * Real.pi) 0 (θ₀ - θ) : ℝ) : RingAngle)) = θ₀ - θ)
  have hsum_coe : ((x + y : ℝ) : RingAngle) = 0 := by
    rw [QuotientAddGroup.mk_add, hx_coe, hy_coe, sub_add_sub_cancel, sub_self]
  rw [AddCircle.coe_eq_zero_iff] at hsum_coe
  obtain ⟨k, hk⟩ := hsum_coe
  have hk_eq : (k : ℝ) * (2 * Real.pi) = x + y := by simpa only [zsmul_eq_mul] using hk
  have hxy_lt : x + y < 2 * Real.pi := by nlinarith [hfwd.2, hbwd.2, Real.two_pi_pos]
  have hk0 : k = 0 := by
    have h0 : 0 ≤ k := by exact_mod_cast (by nlinarith [hfwd.1, hbwd.1, Real.two_pi_pos] :
      (0 : ℝ) ≤ (k : ℝ))
    have h1 : k < 1 := by exact_mod_cast (by nlinarith [Real.two_pi_pos] : (k : ℝ) < 1)
    omega
  have hx0 : x = 0 := by rw [hk0, Int.cast_zero, zero_mul] at hk_eq; linarith [hfwd.1, hbwd.1]
  rw [hx0, QuotientAddGroup.mk_zero] at hx_coe
  exact mem_singleton_iff.mpr (sub_eq_zero.mp hx_coe.symm)

private lemma measurable_forwardOccupationMeasure_ringFlow (ω : ℝ) {T : ℝ} (hT : 0 < T) :
    Measurable fun θ₀ : RingAngle ↦ forwardOccupationMeasure ringFlow (θ₀, ω) T := by
  have : IsProbabilityMeasure (uniformWindowMeasure T) :=
    isProbabilityMeasure_uniformWindowMeasure hT
  refine Measure.measurable_of_measurable_coe _ fun S hS ↦ ?_
  have hjoint : Measurable fun p : RingAngle × ℝ ↦ ringFlow p.2 (p.1, ω) :=
    (measurable_fst.add
      (AddCircle.measurable_mk'.comp (measurable_const.mul measurable_snd))).prodMk
      measurable_const
  have heq : (fun θ₀ : RingAngle ↦ forwardOccupationMeasure ringFlow (θ₀, ω) T S) =
      fun θ₀ : RingAngle ↦
        ∫⁻ t : ℝ, ({p : RingAngle × ℝ | ringFlow p.2 (p.1, ω) ∈ S}).indicator 1 (θ₀, t)
          ∂uniformWindowMeasure T := by
    ext θ₀
    rw [forwardOccupationMeasure_def, Measure.map_apply (measurable_ringFlow (θ₀, ω)) hS,
      ← lintegral_indicator_one ((measurable_ringFlow (θ₀, ω)) hS)]
    congr 1 with t
  rw [heq]; exact (measurable_const.indicator (hjoint hS)).lintegral_prod_right'

/-- Averaging the finite-horizon ring occupation measure $\mu_{T, (\theta_0, \omega)}$ over a
uniform initial angle $\theta_0 \sim \mathrm{Haar}(\mathbb{T}_{2\pi})$ yields the stationary
product law $\mathrm{Haar}(\mathbb{T}_{2\pi}) \otimes \delta_\omega$ at every finite horizon
$T > 0$ and every angular velocity $\omega \in \mathbb{R}$. -/
theorem haarAddCircle_bind_forwardOccupationMeasure_ringFlow (ω : ℝ) {T : ℝ} (hT : 0 < T) :
    AddCircle.haarAddCircle.bind
        (fun θ₀ : RingAngle ↦ forwardOccupationMeasure ringFlow (θ₀, ω) T) =
      AddCircle.haarAddCircle.prod (Measure.dirac ω) := by
  have hmeas := measurable_forwardOccupationMeasure_ringFlow ω hT
  have : IsProbabilityMeasure (uniformWindowMeasure T) :=
    isProbabilityMeasure_uniformWindowMeasure hT
  have hprob_bind : IsProbabilityMeasure
      (AddCircle.haarAddCircle.bind
        fun θ₀ : RingAngle ↦ forwardOccupationMeasure ringFlow (θ₀, ω) T) := by
    refine ⟨?_⟩
    rw [Measure.bind_apply MeasurableSet.univ hmeas.aemeasurable]
    have huniv : ∀ θ₀ : RingAngle, forwardOccupationMeasure ringFlow (θ₀, ω) T univ = 1 := fun θ₀ ↦
      (isProbabilityMeasure_forwardOccupationMeasure hT (measurable_ringFlow (θ₀, ω))).measure_univ
    simp_rw [huniv]; rw [lintegral_const, measure_univ, mul_one]
  symm
  refine Measure.prod_eq (μ := (AddCircle.haarAddCircle : Measure RingAngle))
    (ν := Measure.dirac ω) fun s t hs ht ↦ ?_
  rw [Measure.bind_apply (hs.prod ht) hmeas.aemeasurable]
  by_cases hωt : ω ∈ t
  · have hjoint_fst : Measurable fun p : RingAngle × ℝ ↦ p.1 + ((ω * p.2 : ℝ) : RingAngle) :=
      measurable_fst.comp
        ((measurable_fst.add
          (AddCircle.measurable_mk'.comp (measurable_const.mul measurable_snd))).prodMk
          (measurable_const : Measurable fun _ : RingAngle × ℝ ↦ ω))
    have hmeas_ind : Measurable fun p : RingAngle × ℝ ↦
        ({q : RingAngle × ℝ | q.1 + ((ω * q.2 : ℝ) : RingAngle) ∈ s}).indicator
          (1 : RingAngle × ℝ → ℝ≥0∞) p := measurable_const.indicator (hjoint_fst hs)
    have hterm : ∀ θ₀ : RingAngle,
        forwardOccupationMeasure ringFlow (θ₀, ω) T (s ×ˢ t) =
          ∫⁻ u : ℝ,
            ({q : RingAngle × ℝ | q.1 + ((ω * q.2 : ℝ) : RingAngle) ∈ s}).indicator 1 (θ₀, u)
              ∂uniformWindowMeasure T := by
      intro θ₀
      rw [forwardOccupationMeasure_def,
        Measure.map_apply (measurable_ringFlow (θ₀, ω)) (hs.prod ht)]
      have hpre : (fun u : ℝ ↦ ringFlow u (θ₀, ω)) ⁻¹' (s ×ˢ t) =
          {u : ℝ | θ₀ + ((ω * u : ℝ) : RingAngle) ∈ s} := by ext u; simp [ringFlow_apply, hωt]
      rw [hpre, ← lintegral_indicator_one (((measurable_ringFlow (θ₀, ω)) (hs.prod ht)).congr hpre)]
      congr 1 with u
    simp_rw [hterm]; rw [lintegral_lintegral_swap hmeas_ind.aemeasurable]
    have hinner : ∀ u : ℝ,
        ∫⁻ θ₀ : RingAngle,
          ({q : RingAngle × ℝ | q.1 + ((ω * q.2 : ℝ) : RingAngle) ∈ s}).indicator 1 (θ₀, u)
            ∂AddCircle.haarAddCircle = AddCircle.haarAddCircle s := by
      intro u
      set c : RingAngle := ((ω * u : ℝ) : RingAngle)
      have hm_shift : Measurable fun θ₀ : RingAngle ↦ θ₀ + c := measurable_id.add measurable_const
      have hshift : ∫⁻ θ₀ : RingAngle,
          ({q : RingAngle × ℝ | q.1 + ((ω * q.2 : ℝ) : RingAngle) ∈ s}).indicator 1 (θ₀, u)
            ∂AddCircle.haarAddCircle =
          AddCircle.haarAddCircle ((fun θ₀ : RingAngle ↦ θ₀ + c) ⁻¹' s) := by
        rw [← lintegral_indicator_one (hm_shift hs)]; congr 1 with θ₀
      rw [hshift,
        (measurePreserving_add_right AddCircle.haarAddCircle c).measure_preimage
          hs.nullMeasurableSet]
    simp_rw [hinner]
    rw [lintegral_const, measure_univ, mul_one, Measure.dirac_apply' _ ht]; simp [hωt]
  · have hterm : ∀ θ₀ : RingAngle, forwardOccupationMeasure ringFlow (θ₀, ω) T (s ×ˢ t) = 0 := by
      intro θ₀
      rw [forwardOccupationMeasure_def,
        Measure.map_apply (measurable_ringFlow (θ₀, ω)) (hs.prod ht)]
      have hpre : (fun u : ℝ ↦ ringFlow u (θ₀, ω)) ⁻¹' (s ×ˢ t) = ∅ := by
        ext u; simp [ringFlow_apply, hωt]
      rw [hpre, measure_empty]
    simp_rw [hterm]
    rw [lintegral_zero, Measure.dirac_apply' _ ht, indicator_of_notMem hωt, mul_zero]

/-- Averaging the finite-horizon angular occupation law $(\rho_T(\theta \mid \theta_0)\,d\theta)$
over a uniform initial angle $\theta_0 \sim \mathrm{Haar}(\mathbb{T}_{2\pi})$ erases all transient
angular structure and produces $\mathrm{Haar}(\mathbb{T}_{2\pi})$ at every finite horizon $T > 0$
(SM Eq. (26)). -/
theorem haarAddCircle_bind_ringAngularMeasure {ω₀ T : ℝ} (hω : 0 < ω₀) (hT : 0 < T) :
    AddCircle.haarAddCircle.bind
        (fun θ₀ : RingAngle ↦
          volume.withDensity fun θ ↦ ENNReal.ofReal (ringAngularDensity θ₀ ω₀ T θ)) =
      AddCircle.haarAddCircle := by
  have heq : (fun θ₀ : RingAngle ↦
        volume.withDensity fun θ ↦ ENNReal.ofReal (ringAngularDensity θ₀ ω₀ T θ)) =
      fun θ₀ : RingAngle ↦ (forwardOccupationMeasure ringFlow (θ₀, ω₀) T).fst :=
    funext fun θ₀ ↦ (forwardOccupationMeasure_ringFlow_fst θ₀ hω hT).symm
  rw [heq]
  change AddCircle.haarAddCircle.bind
      (fun θ₀ : RingAngle ↦ (forwardOccupationMeasure ringFlow (θ₀, ω₀) T).map Prod.fst) = _
  rw [← Measure.map_bind (measurable_forwardOccupationMeasure_ringFlow ω₀ hT).aemeasurable
      measurable_fst.aemeasurable,
    haarAddCircle_bind_forwardOccupationMeasure_ringFlow ω₀ hT]
  exact Measure.fst_prod

end ArcCoveringAndTransientErasure

section StationaryAndMicrocanonicalMeasures

/-- Stationary phase-space law $\mu_{\mathrm{st}} = (2\pi)^{-1}\,d\theta \otimes
\delta_{\omega_0}$ for known angular velocity $\omega_0$ (End Matter §2 and SM Eq. (21)). -/
@[expose] noncomputable def ringStationaryMeasure (ω₀ : ℝ) : Measure RingState :=
  AddCircle.haarAddCircle.prod (Measure.dirac ω₀)

/-- Definitional unfolding of `ringStationaryMeasure`. -/
lemma ringStationaryMeasure_def (ω₀ : ℝ) :
    ringStationaryMeasure ω₀ = AddCircle.haarAddCircle.prod (Measure.dirac ω₀) := rfl

/-- For every $\omega_0 \in \mathbb{R}$, `ringStationaryMeasure ω₀` is a probability measure. -/
theorem isProbabilityMeasure_ringStationaryMeasure (ω₀ : ℝ) :
    IsProbabilityMeasure (ringStationaryMeasure ω₀) := by
  rw [ringStationaryMeasure_def]; infer_instance

/-- Microcanonical phase-space law $\mu_{\mathrm{mc}} = (2\pi)^{-1}\,d\theta \otimes
\frac{1}{2}(\delta_{\omega_0} + \delta_{-\omega_0})$ on the constant-energy shell
$|\omega| = |\omega_0|$ (End Matter §2 and SM Eq. (28)). -/
@[expose] noncomputable def ringMicrocanonicalMeasure (ω₀ : ℝ) : Measure RingState :=
  AddCircle.haarAddCircle.prod
    ((2⁻¹ : ℝ≥0∞) • Measure.dirac ω₀ + (2⁻¹ : ℝ≥0∞) • Measure.dirac (-ω₀))

/-- Definitional unfolding of `ringMicrocanonicalMeasure`. -/
lemma ringMicrocanonicalMeasure_def (ω₀ : ℝ) :
    ringMicrocanonicalMeasure ω₀ =
      AddCircle.haarAddCircle.prod
        ((2⁻¹ : ℝ≥0∞) • Measure.dirac ω₀ + (2⁻¹ : ℝ≥0∞) • Measure.dirac (-ω₀)) := rfl

/-- For every $\omega_0 \in \mathbb{R}$, `ringMicrocanonicalMeasure ω₀` is a probability measure. -/
theorem isProbabilityMeasure_ringMicrocanonicalMeasure (ω₀ : ℝ) :
    IsProbabilityMeasure (ringMicrocanonicalMeasure ω₀) where
  measure_univ := by
    rw [ringMicrocanonicalMeasure_def, ← Set.univ_prod_univ, Measure.prod_prod, add_apply,
      smul_apply, smul_apply]
    simp [ENNReal.inv_two_add_inv_two]

/-- Decomposition $\mu_{\mathrm{mc}} = \frac{1}{2}\mu_{\mathrm{st}}(\omega_0) +
\frac{1}{2}\mu_{\mathrm{st}}(-\omega_0)$ over the two invariant velocity circles
(End Matter Eq. (12) and SM §2). -/
theorem ringMicrocanonicalMeasure_eq_half_add (ω₀ : ℝ) :
    ringMicrocanonicalMeasure ω₀ =
      (2⁻¹ : ℝ≥0∞) • ringStationaryMeasure ω₀ + (2⁻¹ : ℝ≥0∞) • ringStationaryMeasure (-ω₀) := by
  ext S hS
  rw [ringMicrocanonicalMeasure_def, Measure.prod_apply hS, add_apply, smul_apply, smul_apply,
    ringStationaryMeasure_def, ringStationaryMeasure_def, Measure.prod_apply hS,
    Measure.prod_apply hS]
  have hdirac : ∀ ω : ℝ, (fun θ : RingAngle ↦ (Measure.dirac ω) (Prod.mk θ ⁻¹' S)) =
      fun θ : RingAngle ↦ S.indicator (1 : RingState → ℝ≥0∞) (θ, ω) := by
    intro ω; ext θ; rw [Measure.dirac_apply' _ (measurable_prodMk_left hS)]
    by_cases hθ : (θ, ω) ∈ S <;> simp [hθ]
  have hm : ∀ ω : ℝ, Measurable fun θ : RingAngle ↦ (Measure.dirac ω) (Prod.mk θ ⁻¹' S) := by
    intro ω; rw [hdirac ω]
    exact (measurable_const.indicator hS).comp (measurable_id.prodMk measurable_const)
  simp_rw [add_apply, smul_apply, smul_eq_mul]
  rw [lintegral_add_left ((hm ω₀).const_mul _), lintegral_const_mul _ (hm ω₀),
    lintegral_const_mul _ (hm (-ω₀))]

/-- Unknown-initial-condition finite-horizon occupation measure $\mu_T^{\mathrm{unk}}$
obtained by averaging the finite-horizon occupation measure $\mu_{T, (\theta_0, \pm\omega_0)}$
over uniform initial angle $\theta_0 \sim \mathrm{Haar}(\mathbb{T}_{2\pi})$ and equiprobable
rotation senses $\sigma \in \{\pm 1\}$ (SM Eq. (25)). -/
noncomputable def ringUnknownICMeasure (ω₀ T : ℝ) : Measure RingState :=
  (2⁻¹ : ℝ≥0∞) • AddCircle.haarAddCircle.bind
      (fun θ₀ : RingAngle ↦ forwardOccupationMeasure ringFlow (θ₀, ω₀) T) +
    (2⁻¹ : ℝ≥0∞) • AddCircle.haarAddCircle.bind
      (fun θ₀ : RingAngle ↦ forwardOccupationMeasure ringFlow (θ₀, -ω₀) T)

/-- Exact stationarity under unknown initial conditions (SM Eq. (28)): for every $\omega_0 \in
\mathbb{R}$ and every finite horizon $T > 0$, averaging $\mu_{T, (\theta_0, \pm\omega_0)}$ over
uniform $\theta_0$ and both rotation signs yields the microcanonical law $\mu_{\mathrm{mc}}$
immediately, without transient relaxation. -/
theorem ringUnknownICMeasure_eq_microcanonical (ω₀ : ℝ) {T : ℝ} (hT : 0 < T) :
    ringUnknownICMeasure ω₀ T = ringMicrocanonicalMeasure ω₀ := by
  rw [ringUnknownICMeasure, haarAddCircle_bind_forwardOccupationMeasure_ringFlow ω₀ hT,
    haarAddCircle_bind_forwardOccupationMeasure_ringFlow (-ω₀) hT,
    ← ringStationaryMeasure_def ω₀, ← ringStationaryMeasure_def (-ω₀),
    ← ringMicrocanonicalMeasure_eq_half_add ω₀]

end StationaryAndMicrocanonicalMeasures

section ObservableIndistinguishabilityAndInformationGain

private lemma integral_ringStationary_eq (ω₀ : ℝ) {f : RingState → ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∃ C : ℝ, ∀ z : RingState, |f z| ≤ C) :
    ∫ z : RingState, f z ∂ringStationaryMeasure ω₀ =
      ∫ θ : RingAngle, f (θ, ω₀) ∂AddCircle.haarAddCircle := by
  obtain ⟨C, hC⟩ := hf_bdd
  have : IsProbabilityMeasure (ringStationaryMeasure ω₀) :=
    isProbabilityMeasure_ringStationaryMeasure ω₀
  have hf_int : Integrable f (ringStationaryMeasure ω₀) :=
    Integrable.of_bound hf_meas.aestronglyMeasurable C
      (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact hC z)
  rw [ringStationaryMeasure_def, integral_prod f hf_int]; simp_rw [integral_dirac]

/-- Expectation indistinguishability for time-reversal-invariant observables: for any bounded
measurable observable $f : \mathbb{T}_{2\pi} \times \mathbb{R} \to \mathbb{R}$ satisfying
$f(\theta, -\omega) = f(\theta, \omega)$, $\mu_{\mathrm{st}}$ and $\mu_{\mathrm{mc}}$ yield
identical expectation values (End Matter §2). -/
theorem integral_ringStationary_eq_microcanonical_of_timeRev_invariant (ω₀ : ℝ)
    {f : RingState → ℝ} (hf_meas : Measurable f)
    (hf_bdd : ∃ C : ℝ, ∀ z : RingState, |f z| ≤ C)
    (hf_symm : ∀ z : RingState, f (ringTimeRev z) = f z) :
    ∫ z : RingState, f z ∂ringStationaryMeasure ω₀ =
      ∫ z : RingState, f z ∂ringMicrocanonicalMeasure ω₀ := by
  obtain ⟨C, hC⟩ := hf_bdd
  have hprob₁ : IsProbabilityMeasure (ringStationaryMeasure ω₀) :=
    isProbabilityMeasure_ringStationaryMeasure ω₀
  have hprob₂ : IsProbabilityMeasure (ringStationaryMeasure (-ω₀)) :=
    isProbabilityMeasure_ringStationaryMeasure (-ω₀)
  have hfin₁ : IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • ringStationaryMeasure ω₀) :=
    ⟨by rw [smul_apply, hprob₁.measure_univ, smul_eq_mul, mul_one]; norm_num⟩
  have hfin₂ : IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • ringStationaryMeasure (-ω₀)) :=
    ⟨by rw [smul_apply, hprob₂.measure_univ, smul_eq_mul, mul_one]; norm_num⟩
  have hf_int₁ : Integrable f ((2⁻¹ : ℝ≥0∞) • ringStationaryMeasure ω₀) :=
    Integrable.of_bound hf_meas.aestronglyMeasurable C
      (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact hC z)
  have hf_int₂ : Integrable f ((2⁻¹ : ℝ≥0∞) • ringStationaryMeasure (-ω₀)) :=
    Integrable.of_bound hf_meas.aestronglyMeasurable C
      (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact hC z)
  have hneg_eq : ∫ z : RingState, f z ∂ringStationaryMeasure (-ω₀) =
      ∫ z : RingState, f z ∂ringStationaryMeasure ω₀ := by
    rw [integral_ringStationary_eq (-ω₀) hf_meas ⟨C, hC⟩,
      integral_ringStationary_eq ω₀ hf_meas ⟨C, hC⟩]
    congr 1 with θ; simpa only [ringTimeRev_apply] using hf_symm (θ, ω₀)
  rw [ringMicrocanonicalMeasure_eq_half_add ω₀, integral_add_measure hf_int₁ hf_int₂,
    integral_smul_measure, integral_smul_measure, hneg_eq, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat]
  ring

/-- Expectation indistinguishability on even-velocity observables $g(\theta, |\omega|)$
(End Matter §2): for every bounded measurable $g : \mathbb{T}_{2\pi} \to \mathbb{R} \to
\mathbb{R}$, $\int g(\theta, |\omega|)\,d\mu_{\mathrm{st}} =
\int g(\theta, |\omega|)\,d\mu_{\mathrm{mc}}$. -/
theorem integral_ringStationary_eq_microcanonical_of_abs (ω₀ : ℝ)
    {g : RingAngle → ℝ → ℝ} (hg_meas : Measurable (Function.uncurry g))
    (hg_bdd : ∃ C : ℝ, ∀ (θ : RingAngle) (u : ℝ), |g θ u| ≤ C) :
    ∫ z : RingState, g z.1 |z.2| ∂ringStationaryMeasure ω₀ =
      ∫ z : RingState, g z.1 |z.2| ∂ringMicrocanonicalMeasure ω₀ := by
  obtain ⟨C, hC⟩ := hg_bdd
  refine integral_ringStationary_eq_microcanonical_of_timeRev_invariant ω₀
    (hg_meas.comp (measurable_fst.prodMk measurable_snd.norm))
    ⟨C, fun z ↦ hC z.1 |z.2|⟩ fun z ↦ ?_
  rw [ringTimeRev_apply, abs_neg]

/-- Information gain of knowing the rotation sign (End Matter §2 and SM §2): for every
$\omega_0 \neq 0$, the Kullback–Leibler divergence between the stationary law
$\mu_{\mathrm{st}}$ and the microcanonical law $\mu_{\mathrm{mc}}$ is
$D_{\mathrm{KL}}(\mu_{\mathrm{st}} \,\|\, \mu_{\mathrm{mc}}) = \log 2$ ($1$ bit). -/
theorem klDiv_ringStationary_ringMicrocanonical {ω₀ : ℝ} (hω : ω₀ ≠ 0) :
    InformationTheory.klDiv (ringStationaryMeasure ω₀) (ringMicrocanonicalMeasure ω₀) =
      ENNReal.ofReal (Real.log 2) := by
  set μ := ringStationaryMeasure ω₀
  set μ' := ringStationaryMeasure (-ω₀)
  set ν := ringMicrocanonicalMeasure ω₀
  have : IsProbabilityMeasure μ := isProbabilityMeasure_ringStationaryMeasure ω₀
  have : IsProbabilityMeasure μ' := isProbabilityMeasure_ringStationaryMeasure (-ω₀)
  have : IsProbabilityMeasure ν := isProbabilityMeasure_ringMicrocanonicalMeasure ω₀
  set E : Set RingState := {z : RingState | z.2 = ω₀}
  set f : RingState → ℝ≥0∞ := E.indicator fun _ ↦ (2 : ℝ≥0∞)
  have hf_meas : Measurable f :=
    measurable_const.indicator (measurable_snd (measurableSet_singleton ω₀))
  have hf_ae_μ : f =ᵐ[μ] fun _ ↦ (2 : ℝ≥0∞) := by
    rw [Filter.EventuallyEq, ae_iff]
    have hsub : {z : RingState | f z ≠ 2} ⊆ Eᶜ := fun z hz hmem ↦ hz (by simp [f, hmem])
    refine measure_mono_null hsub ?_
    have hcompl : Eᶜ = univ ×ˢ ({ω₀} : Set ℝ)ᶜ := by ext z; simp [E]
    dsimp only [μ]; rw [hcompl, ringStationaryMeasure_def, Measure.prod_prod,
      Measure.dirac_apply' _ (measurableSet_singleton ω₀).compl, indicator_of_notMem (by simp),
      mul_zero]
  have hf_ae_μ' : f =ᵐ[μ'] 0 := by
    rw [Filter.EventuallyEq, ae_iff]
    have hsub : {z : RingState | f z ≠ 0} ⊆ E := fun z hz ↦ by
      by_contra hmem; exact hz (by simp [f, hmem])
    refine measure_mono_null hsub ?_
    have hprod : E = univ ×ˢ ({ω₀} : Set ℝ) := by ext z; simp [E]
    have hne : -ω₀ ≠ ω₀ := fun h ↦ hω (by linarith)
    dsimp only [μ']; rw [hprod, ringStationaryMeasure_def, Measure.prod_prod,
      Measure.dirac_apply' _ (measurableSet_singleton ω₀), indicator_of_notMem hne, mul_zero]
  have hwith : ν.withDensity f = μ := by
    rw [show ν = (2⁻¹ : ℝ≥0∞) • μ + (2⁻¹ : ℝ≥0∞) • μ' from ringMicrocanonicalMeasure_eq_half_add ω₀,
      withDensity_add_measure, withDensity_smul_measure, withDensity_smul_measure,
      withDensity_congr_ae hf_ae_μ, withDensity_congr_ae hf_ae_μ',
      withDensity_const, withDensity_zero, smul_zero, add_zero, smul_smul,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_smul]
  have hμν : μ ≪ ν := hwith ▸ withDensity_absolutelyContinuous ν f
  have hrn : μ.rnDeriv ν =ᵐ[μ] fun _ ↦ (2 : ℝ≥0∞) :=
    (hμν.ae_eq (hwith ▸ Measure.rnDeriv_withDensity ν hf_meas)).trans hf_ae_μ
  have hllr : llr μ ν =ᵐ[μ] fun _ ↦ Real.log 2 := by
    filter_upwards [hrn] with z hz; dsimp only [llr]; rw [hz]; norm_num
  have hint : Integrable (llr μ ν) μ := (integrable_const (Real.log 2)).congr hllr.symm
  rw [InformationTheory.klDiv_of_ac_of_integrable hμν hint, integral_congr_ae hllr, integral_const]
  simp [probReal_univ]

/-- At the degenerate zero-velocity point $\omega_0 = 0$, $\mu_{\mathrm{st}} =
\mu_{\mathrm{mc}}$ and $D_{\mathrm{KL}}(\mu_{\mathrm{st}} \,\|\, \mu_{\mathrm{mc}}) = 0$. -/
theorem klDiv_ringStationary_ringMicrocanonical_zero :
    InformationTheory.klDiv (ringStationaryMeasure 0) (ringMicrocanonicalMeasure 0) = 0 := by
  have : IsProbabilityMeasure (ringStationaryMeasure 0) :=
    isProbabilityMeasure_ringStationaryMeasure 0
  have heq : ringMicrocanonicalMeasure 0 = ringStationaryMeasure 0 := by
    rw [ringMicrocanonicalMeasure_eq_half_add, neg_zero, ← add_smul,
      ENNReal.inv_two_add_inv_two, one_smul]
  rw [heq, InformationTheory.klDiv_self]

end ObservableIndistinguishabilityAndInformationGain

section UnknownSignAngularDensity

/-- Finite-horizon angular occupation density $\rho_T^{\mathrm{sign}}(\theta) =
\frac{1}{2}(\rho_T(\theta) + \rho_{-T}(\theta))$ when the initial angle $\theta_0$ is known
but the rotation sign $\mathrm{sgn}(\omega_0) \in \{\pm 1\}$ is unknown (SM Eq. (29)). -/
noncomputable def ringUnknownSignAngularDensity
    (θ₀ : RingAngle) (ω₀ T : ℝ) (θ : RingAngle) : ℝ :=
  (1 / 2) * (ringAngularDensity θ₀ ω₀ T θ + ringBackwardAngularDensity θ₀ ω₀ T θ)

private lemma ringBackwardAngularDensity_eq_reflect (θ₀ : RingAngle) (ω₀ T : ℝ) (θ : RingAngle) :
    ringBackwardAngularDensity θ₀ ω₀ T θ =
      ringAngularDensity θ₀ ω₀ T ((2 : ℕ) • θ₀ - θ) := by
  have hinv : (2 : ℕ) • θ₀ - ((2 : ℕ) • θ₀ - θ) = θ := by abel
  nth_rw 1 [← hinv]; exact ringBackwardAngularDensity_reflect θ₀ ω₀ T ((2 : ℕ) • θ₀ - θ)

/-- `ringUnknownSignAngularDensity` is everywhere non-negative. -/
theorem ringUnknownSignAngularDensity_nonneg (θ₀ : RingAngle) (ω₀ T : ℝ) (θ : RingAngle) :
    0 ≤ ringUnknownSignAngularDensity θ₀ ω₀ T θ := by
  dsimp [ringUnknownSignAngularDensity]; rw [ringBackwardAngularDensity_eq_reflect]
  linarith [ringAngularDensity_nonneg θ₀ ω₀ T θ,
    ringAngularDensity_nonneg θ₀ ω₀ T ((2 : ℕ) • θ₀ - θ)]

/-- `ringUnknownSignAngularDensity θ₀ ω₀ T` is Borel measurable. -/
theorem measurable_ringUnknownSignAngularDensity (θ₀ : RingAngle) (ω₀ T : ℝ) :
    Measurable (ringUnknownSignAngularDensity θ₀ ω₀ T) := by
  have hbwd : Measurable (ringBackwardAngularDensity θ₀ ω₀ T) := by
    rw [show ringBackwardAngularDensity θ₀ ω₀ T =
        fun θ : RingAngle ↦ ringAngularDensity θ₀ ω₀ T ((2 : ℕ) • θ₀ - θ) from
      funext (ringBackwardAngularDensity_eq_reflect θ₀ ω₀ T)]
    exact (measurable_ringAngularDensity θ₀ ω₀ T).comp
      (measurable_const.sub (measurable_id : Measurable (id : RingAngle → RingAngle)))
  exact measurable_const.mul ((measurable_ringAngularDensity θ₀ ω₀ T).add hbwd)

/-- Reflection symmetry $\rho_T^{\mathrm{sign}}(2\theta_0 - \theta) =
\rho_T^{\mathrm{sign}}(\theta)$ of the unknown-sign angular density (SM §2). -/
theorem ringUnknownSignAngularDensity_reflect (θ₀ : RingAngle) (ω₀ T : ℝ) (θ : RingAngle) :
    ringUnknownSignAngularDensity θ₀ ω₀ T ((2 : ℕ) • θ₀ - θ) =
      ringUnknownSignAngularDensity θ₀ ω₀ T θ := by
  dsimp [ringUnknownSignAngularDensity]
  rw [ringBackwardAngularDensity_reflect, ringBackwardAngularDensity_eq_reflect, add_comm]

/-- Normalization $\int_{\mathbb{T}_{2\pi}} \rho_T^{\mathrm{sign}}(\theta)\,d\theta = 1$ for
$\omega_0 > 0$ and $T > 0$ (SM Eq. (29)). -/
theorem integral_ringUnknownSignAngularDensity_eq_one (θ₀ : RingAngle) {ω₀ T : ℝ}
    (hω : 0 < ω₀) (hT : 0 < T) :
    ∫ θ : RingAngle, ringUnknownSignAngularDensity θ₀ ω₀ T θ = 1 := by
  let refl : RingAngle ≃ᵐ RingAngle :=
    (MeasurableEquiv.neg RingAngle).trans (MeasurableEquiv.addLeft ((2 : ℕ) • θ₀))
  have hrefl_apply : ∀ θ : RingAngle, refl θ = (2 : ℕ) • θ₀ - θ := fun _ ↦
    (sub_eq_add_neg _ _).symm
  have hrefl_mp : MeasurePreserving refl volume volume :=
    (measurePreserving_add_left volume ((2 : ℕ) • θ₀)).comp volume.measurePreserving_neg
  have hbwd_eq : ringBackwardAngularDensity θ₀ ω₀ T =
      fun θ : RingAngle ↦ ringAngularDensity θ₀ ω₀ T (refl θ) :=
    funext fun θ ↦ by rw [ringBackwardAngularDensity_eq_reflect, hrefl_apply]
  have hf_int : Integrable (ringAngularDensity θ₀ ω₀ T) volume := by
    refine Integrable.of_bound (measurable_ringAngularDensity θ₀ ω₀ T).aestronglyMeasurable
      ((2 * Real.pi)⁻¹ + (2 * Real.pi * ((ringLaps ω₀ T : ℝ) + ringFract ω₀ T))⁻¹)
      (ae_of_all _ fun θ ↦ ?_)
    rw [Real.norm_eq_abs]
    have h1 := abs_ringAngularDensity_sub_inv_two_pi_le θ₀ hω hT θ
    have h2 : |ringAngularDensity θ₀ ω₀ T θ| - |(2 * Real.pi)⁻¹| ≤
        |ringAngularDensity θ₀ ω₀ T θ - (2 * Real.pi)⁻¹| := abs_sub_abs_le_abs_sub _ _
    rw [abs_of_pos (inv_pos.mpr Real.two_pi_pos)] at h2; linarith
  have hb_int : Integrable (ringBackwardAngularDensity θ₀ ω₀ T) volume := by
    rw [hbwd_eq]; exact (hrefl_mp.integrable_comp_emb refl.measurableEmbedding).mpr hf_int
  dsimp [ringUnknownSignAngularDensity]
  rw [integral_const_mul, integral_add hf_int hb_int, hbwd_eq,
    hrefl_mp.integral_comp' (ringAngularDensity θ₀ ω₀ T),
    integral_ringAngularDensity_eq_one θ₀ hω hT]
  norm_num

/-- Uniform pointwise deviation bound $|\rho_T^{\mathrm{sign}}(\theta) - (2\pi)^{-1}| \le
(2\pi(n + r))^{-1}$ for $\omega_0 > 0$ and $T > 0$ (SM §2). -/
theorem abs_ringUnknownSignAngularDensity_sub_inv_two_pi_le (θ₀ : RingAngle) {ω₀ T : ℝ}
    (hω : 0 < ω₀) (hT : 0 < T) (θ : RingAngle) :
    |ringUnknownSignAngularDensity θ₀ ω₀ T θ - (2 * Real.pi)⁻¹| ≤
      (2 * Real.pi * ((ringLaps ω₀ T : ℝ) + ringFract ω₀ T))⁻¹ := by
  dsimp [ringUnknownSignAngularDensity]; rw [ringBackwardAngularDensity_eq_reflect]
  have h1 := abs_ringAngularDensity_sub_inv_two_pi_le θ₀ hω hT θ
  have h2 := abs_ringAngularDensity_sub_inv_two_pi_le θ₀ hω hT ((2 : ℕ) • θ₀ - θ)
  have hsplit : (1 / 2 : ℝ) * (ringAngularDensity θ₀ ω₀ T θ +
      ringAngularDensity θ₀ ω₀ T ((2 : ℕ) • θ₀ - θ)) - (2 * Real.pi)⁻¹ =
      (1 / 2 : ℝ) * ((ringAngularDensity θ₀ ω₀ T θ - (2 * Real.pi)⁻¹) +
        (ringAngularDensity θ₀ ω₀ T ((2 : ℕ) • θ₀ - θ) - (2 * Real.pi)⁻¹)) := by ring
  rw [hsplit, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  calc (1 / 2 : ℝ) * |(ringAngularDensity θ₀ ω₀ T θ - (2 * Real.pi)⁻¹) +
        (ringAngularDensity θ₀ ω₀ T ((2 : ℕ) • θ₀ - θ) - (2 * Real.pi)⁻¹)|
      ≤ (1 / 2 : ℝ) * (|ringAngularDensity θ₀ ω₀ T θ - (2 * Real.pi)⁻¹| +
          |ringAngularDensity θ₀ ω₀ T ((2 : ℕ) • θ₀ - θ) - (2 * Real.pi)⁻¹|) := by
        gcongr; exact abs_add_le _ _
    _ ≤ (2 * Real.pi * ((ringLaps ω₀ T : ℝ) + ringFract ω₀ T))⁻¹ := by linarith

/-- Uniform convergence $\sup_{\theta \in \mathbb{T}_{2\pi}} |\rho_T^{\mathrm{sign}}(\theta) -
(2\pi)^{-1}| \to 0$ as $T \to \infty$ for fixed $\omega_0 > 0$ (SM §2). -/
theorem tendsto_ringUnknownSignAngularDensity_uniform (θ₀ : RingAngle) {ω₀ : ℝ} (hω : 0 < ω₀) :
    Tendsto (fun T : ℝ ↦ ⨆ θ : RingAngle,
        |ringUnknownSignAngularDensity θ₀ ω₀ T θ - (2 * Real.pi)⁻¹|)
      atTop (𝓝 0) := by
  set c : ℝ := 2 * Real.pi / ringPeriod ω₀
  have hc : 0 < c := div_pos Real.two_pi_pos (ringPeriod_pos hω)
  have hlim : Tendsto (fun T : ℝ ↦ (c * T)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_id.const_mul_atTop hc)
  have hcT : ∀ T : ℝ, 0 ≤ T →
      2 * Real.pi * ((ringLaps ω₀ T : ℝ) + ringFract ω₀ T) = c * T := fun T hT ↦ by
    have h := ringHorizon_eq_laps_add_fract hω hT
    have hτ : ringPeriod ω₀ ≠ 0 := (ringPeriod_pos hω).ne'
    dsimp [c]
    calc 2 * Real.pi * ((ringLaps ω₀ T : ℝ) + ringFract ω₀ T)
        = (2 * Real.pi / ringPeriod ω₀) *
            (((ringLaps ω₀ T : ℝ) + ringFract ω₀ T) * ringPeriod ω₀) := by field_simp [hτ]
      _ = (2 * Real.pi / ringPeriod ω₀) * T := by rw [← h]
  have hbound : ∀ T : ℝ, 0 < T → ∀ θ : RingAngle,
      |ringUnknownSignAngularDensity θ₀ ω₀ T θ - (2 * Real.pi)⁻¹| ≤ (c * T)⁻¹ := fun T hT θ ↦ by
    have hb := abs_ringUnknownSignAngularDensity_sub_inv_two_pi_le θ₀ hω hT θ
    rwa [hcT T hT.le] at hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (eventually_of_mem (Ioi_mem_atTop 0) fun T hT ↦
      le_ciSup_of_le ⟨(c * T)⁻¹, forall_mem_range.mpr (hbound T hT)⟩
        (0 : RingAngle) (abs_nonneg _))
    (eventually_of_mem (Ioi_mem_atTop 0) fun T hT ↦ ciSup_le (hbound T hT))

/-- Pointwise double-step formula for the known-$\theta_0$, unknown-sign angular density when
$r = \{T / \tau\} < 1/2$ and $\theta \neq \theta_0$ (SM Eq. (29)):
$2\pi\rho_T^{\mathrm{sign}}(\theta) = \frac{2n+1}{2(n+r)}$ on
$I_r^+(\theta_0) \cup I_r^-(\theta_0)$ and $\frac{n}{n+r}$ outside. -/
theorem ringUnknownSignAngularDensity_eq_of_fract_lt_half (θ₀ : RingAngle) {ω₀ T : ℝ}
    (hr : ringFract ω₀ T < 1 / 2) {θ : RingAngle} (hθ : θ ≠ θ₀) :
    2 * Real.pi * ringUnknownSignAngularDensity θ₀ ω₀ T θ =
      by classical exact
        if θ ∈ ringForwardArc θ₀ (ringFract ω₀ T) ∪ ringBackwardArc θ₀ (ringFract ω₀ T) then
          (2 * (ringLaps ω₀ T : ℝ) + 1) / (2 * ((ringLaps ω₀ T : ℝ) + ringFract ω₀ T))
        else (ringLaps ω₀ T : ℝ) / ((ringLaps ω₀ T : ℝ) + ringFract ω₀ T) := by
  classical
  set n := ringLaps ω₀ T; set r := ringFract ω₀ T
  have hnot_both : ¬ (θ ∈ ringForwardArc θ₀ r ∧ θ ∈ ringBackwardArc θ₀ r) := by
    intro hboth
    exact hθ (mem_singleton_iff.mp (inter_ringForwardArc_ringBackwardArc_subset hr.le θ₀ hboth))
  dsimp [ringUnknownSignAngularDensity]
  by_cases hfwd : θ ∈ ringForwardArc θ₀ r
  · have hbwd : θ ∉ ringBackwardArc θ₀ r := fun hb ↦ hnot_both ⟨hfwd, hb⟩
    have hunion : θ ∈ ringForwardArc θ₀ r ∪ ringBackwardArc θ₀ r := Or.inl hfwd
    rw [ringAngularDensity_of_mem hfwd, ringBackwardAngularDensity_of_not_mem hbwd,
      ite_eq_left_iff.mpr (fun h ↦ absurd hunion h)]
    field_simp [Real.two_pi_pos.ne']; ring
  · by_cases hbwd : θ ∈ ringBackwardArc θ₀ r
    · have hunion : θ ∈ ringForwardArc θ₀ r ∪ ringBackwardArc θ₀ r := Or.inr hbwd
      rw [ringAngularDensity_of_not_mem hfwd, ringBackwardAngularDensity_of_mem hbwd,
        ite_eq_left_iff.mpr (fun h ↦ absurd hunion h)]
      field_simp [Real.two_pi_pos.ne']; ring
    · have hunion : θ ∉ ringForwardArc θ₀ r ∪ ringBackwardArc θ₀ r := by
        rintro (h | h) <;> [exact hfwd h; exact hbwd h]
      rw [ringAngularDensity_of_not_mem hfwd, ringBackwardAngularDensity_of_not_mem hbwd,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hunion)]
      field_simp [Real.two_pi_pos.ne']; ring

end UnknownSignAngularDensity

end Papers.arxiv_2608_30871
