module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clinton Enwerem, John S. Baras, Calin
   Belta, "FIRMGrasp: A Friction-Informed Risk Margin for Robust Grasp Synthesis",
   arXiv:2607.25049 (v2), https://arxiv.org/abs/2607.25049. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_25049.RiskAdjustedGWS
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Convex.Function

/-!
# Risk-Sensitive Grasp Quality, Theoretical Properties, Synthesis, and Friction Priors

This module formalizes Sections 5, 6, 7.4, 7.6, and 8.3 (including the repaired envelope
differentiability theorem and repaired piecewise-linear quality curve remark) of
Enwerem–Baras–Belta (`arXiv:2607.25049v2`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `HandKinematics.feasibleSet`, `IsRiskSensitiveOptimal`,
  `prob_isForceClosed_ge_of_isRiskSensitiveOptimal`: risk-sensitive robust grasp synthesis
  problem formulation and probabilistic closure implication.
* `riskAdjustedMargin`, `riskAdjustedMargin_eq_inscribedRadiusAt`,
  `riskAdjustedMargin_ae_const_eq`, `qBeta_ae_const_eq`, `riskAdjustedMargin_dirac_eq`,
  `tendsto_riskAdjustedMargin_nhdsGT_zero`, `tendsto_riskAdjustedMargin_nhdsLT_one_of_ae_ge`:
  risk-adjusted Ferrari–Canny margin, Dirac recovery, and endpoint limits (`0⁺` and `1⁻`).
* `antitoneOn_qBeta`, `antitoneOn_riskAdjustedMargin`, `qBeta_le_of_le`,
  `isProbabilisticallyClosed_of_le`, `sSup_qBeta_le_of_le`, `riskAdjustedMargin_le_of_le`,
  `sSup_riskAdjustedMargin_le_of_le`: monotonicity in the confidence level `β` and
  conservatism corollaries.
* `hasFDerivAt_qBeta`: repaired envelope differentiability of `qBeta` via
  `ProbabilityTheory.hasFDerivAt_rvLowerCVaR` and conditional tail expectation equality.
* `qBeta_le_inscribedRadiusAt_riskAdjustedSupportBody`,
  `riskAdjustedMargin_le_inscribedRadiusAt_riskAdjustedSupportBody`,
  `prob_isForceClosed_ge_of_pos_riskAdjustedMargin`: ordering among risk-sensitive margins and
  the closure certificate for `riskAdjustedMargin`.
* `innerSupportFun_gwsBody_eq_sup'`, `convexOn_innerSupportFun_gwsBody`, `criticalFriction`,
  `criticalFriction_nonneg`, `isForceClosed_of_gt_criticalFriction`,
  `not_isForceClosed_of_le_criticalFriction`, `pos_riskAdjustedMargin_iff_criticalFriction_lt`,
  `ferrariCannyMargin_eq_inf_affine_of_fixed_polyhedron`: directional convexity, critical
  friction threshold, and repaired polyhedral piecewise-linearity.
* `riskAdjustedMinWeight`, `synthCertifyPool`, `synthSelectBest`, `nominalFrictionPrior`,
  `adverseFrictionPrior`, `riskAdjustedFriction_adverseFrictionPrior_nine_tenths`:
  risk-adjusted min-weight surrogate, sample-certify-score synthesis procedure, and the
  nominal Gaussian and adverse bimodal uniform-mixture friction priors.

## Source correspondence

Corresponds to `preprint.tex` (`arXiv:2607.25049v2`):

* `\label{prob:rsrgs}` and `\label{eq:rsrgs}` (`preprint.tex:460-467`):
  `HandKinematics.feasibleSet`, `IsRiskSensitiveOptimal`,
  `prob_isForceClosed_ge_of_isRiskSensitiveOptimal`.
* `\label{def:rsepsmet}`, and `\label{eq:Qbeta}` (`preprint.tex:481-544`):
  `riskAdjustedMargin`, `riskAdjustedMargin_eq_inscribedRadiusAt`,
  `riskAdjustedMargin_ae_const_eq`, `qBeta_ae_const_eq`, `riskAdjustedMargin_dirac_eq`,
  `tendsto_riskAdjustedMargin_nhdsGT_zero`, `tendsto_riskAdjustedMargin_nhdsLT_one_of_ae_ge`.
* `\label{thm:monotone}` and unlabeled corollary (`preprint.tex:563-584`):
  `antitoneOn_qBeta`, `antitoneOn_riskAdjustedMargin`, `qBeta_le_of_le`,
  `isProbabilisticallyClosed_of_le`, `sSup_qBeta_le_of_le`, `riskAdjustedMargin_le_of_le`,
  `sSup_riskAdjustedMargin_le_of_le`.
* `\label{thm:diff}` and `\label{eq:cvargrad}` (`preprint.tex:586-607`):
  `hasFDerivAt_qBeta`.
* `\label{prop:ordering}`, and `\label{cor:epsb_certificate}`
  (`preprint.tex:615-642`): `qBeta_le_inscribedRadiusAt_riskAdjustedSupportBody`,
  `riskAdjustedMargin_le_inscribedRadiusAt_riskAdjustedSupportBody`,
  `prob_isForceClosed_ge_of_pos_riskAdjustedMargin`.
* `\label{rem:epsmu_curve}` (`preprint.tex:1074-1076`):
  `innerSupportFun_gwsBody_eq_sup'`, `convexOn_innerSupportFun_gwsBody`, `criticalFriction`,
  `criticalFriction_nonneg`, `isForceClosed_of_gt_criticalFriction`,
  `not_isForceClosed_of_le_criticalFriction`, `pos_riskAdjustedMargin_iff_criticalFriction_lt`,
  `ferrariCannyMargin_eq_inf_affine_of_fixed_polyhedron`.
* `\label{alg:synth}` (`preprint.tex:652-676`), `\label{ssec:synth_objective}`
  (`preprint.tex:951-982`), and `\label{ssec:friction}` (`preprint.tex:748-756`,
  `preprint.tex:1233`): `riskAdjustedMinWeight`, `synthCertifyPool`, `synthSelectBest`,
  `nominalFrictionPrior`, `adverseFrictionPrior`,
  `riskAdjustedFriction_adverseFrictionPrior_nine_tenths`.

## Formalization Notes

* `\label{thm:diff}` (`preprint.tex:586-607`): Eq. `eq:cvargrad` requires local integrable
  Lipschitz continuity in parameters and absence of a probability atom at $\mathrm{VaR}_\beta$
  (`hatom : P {ω | Z θ₀ ω = rvLowerVaR P β (Z θ₀)} = 0`); `hasFDerivAt_qBeta` formalizes the
  repaired statement under these sharp hypotheses.
* `\label{rem:epsmu_curve}` (`preprint.tex:1074-1076`): $\mu \mapsto \varepsilon(g, \mu)$ need
  not be piecewise linear globally when polyhedral facet normals rotate with $\mu$; this module
  proves convexity and piecewise affinity of the directional support function in every fixed
  direction, critical friction monotonicity, and piecewise-linear concavity whenever facet
  normals remain fixed across a regime (`ferrariCannyMargin_eq_inf_affine_of_fixed_polyhedron`).
-/

public section

namespace Papers.arxiv_2607_25049

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Pointwise RealInnerProductSpace

/-! ### Private convex, quantile, and measure helpers -/

private lemma map_isProb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : AEMeasurable Z P) :
    IsProbabilityMeasure (P.map Z) :=
  (Measure.isProbabilityMeasure_map_iff hZ).mpr ‹_›

private lemma map_integrable_id {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} (hZ : Integrable Z P) : Integrable id (P.map Z) :=
  (integrable_map_measure aestronglyMeasurable_id hZ.aemeasurable).mpr hZ

private lemma inscribedRadiusAt_le_innerSupportFun {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (C : ConvexBody E) (d : Metric.sphere (0 : E) 1) :
    C.inscribedRadiusAt 0 ≤ C.innerSupportFun d := by
  obtain ⟨u₀, hu₀⟩ := C.nonempty
  have hbdd : BddBelow ((fun v : Metric.sphere (0 : E) 1 ↦
      C.innerSupportFun v - inner ℝ (v : E) 0) '' Set.univ) := by
    refine ⟨-‖u₀‖, ?_⟩
    rintro _ ⟨v, -, rfl⟩
    simp only [inner_zero_right, sub_zero]
    have hcs := abs_real_inner_le_norm u₀ (v : E)
    rw [mem_sphere_zero_iff_norm.mp v.2, mul_one, abs_le] at hcs
    linarith [C.inner_le_innerSupportFun v hu₀]
  have hle : C.inscribedRadiusAt 0 ≤ C.innerSupportFun d - inner ℝ (d : E) 0 := by
    rw [ConvexBody.inscribedRadiusAt_def]
    exact csInf_le hbdd ⟨d, Set.mem_univ _, rfl⟩
  simpa only [inner_zero_right, sub_zero] using hle

private lemma finset_sup'_apply {ι α β : Type*} [SemilatticeSup β] {s : Finset ι}
    (hs : s.Nonempty) (f : ι → α → β) (x : α) :
    s.sup' hs f x = s.sup' hs fun i ↦ f i x := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simp
  | cons i t _ ht ih =>
    rw [Finset.sup'_cons ht, Finset.sup'_cons ht]
    dsimp only [Pi.sup_apply]
    rw [ih]

private lemma finset_inf'_apply {ι α β : Type*} [SemilatticeInf β] {s : Finset ι}
    (hs : s.Nonempty) (f : ι → α → β) (x : α) :
    s.inf' hs f x = s.inf' hs fun i ↦ f i x := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simp
  | cons i t _ ht ih =>
    rw [Finset.inf'_cons ht, Finset.inf'_cons ht]
    dsimp only [Pi.inf_apply]
    rw [ih]

private lemma convexOn_finset_sup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {D : Set ℝ} {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, ConvexOn ℝ D (f i)) :
    ConvexOn ℝ D (s.sup' hs f) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa using hf i (Finset.mem_singleton_self i)
  | cons i t _ ht ih =>
    rw [Finset.sup'_cons ht]
    exact (hf i (Finset.mem_cons_self i t)).sup (ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj))

private lemma concaveOn_finset_inf' {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {D : Set ℝ} {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, ConcaveOn ℝ D (f i)) :
    ConcaveOn ℝ D (s.inf' hs f) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa using hf i (Finset.mem_singleton_self i)
  | cons i t _ ht ih =>
    rw [Finset.inf'_cons ht]
    exact (hf i (Finset.mem_cons_self i t)).inf (ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj))

private lemma convexOn_affine (a b : ℝ) : ConvexOn ℝ Set.univ (fun μ : ℝ ↦ a + μ * b) := by
  refine ⟨convex_univ, fun x _ y _ s t _ _ hst ↦ ?_⟩
  simp only [smul_eq_mul]
  have hid : s * (a + x * b) + t * (a + y * b) - (a + (s * x + t * y) * b) = (s + t - 1) * a := by
    ring
  rw [hst, sub_self, zero_mul, sub_eq_zero] at hid
  exact hid.ge

private lemma concaveOn_affine (D : Set ℝ) (hD : Convex ℝ D) (a b : ℝ) :
    ConcaveOn ℝ D (fun μ : ℝ ↦ a + μ * b) := by
  refine ⟨hD, fun x _ y _ s t _ _ hst ↦ ?_⟩
  simp only [smul_eq_mul]
  have hid : s * (a + x * b) + t * (a + y * b) - (a + (s * x + t * y) * b) = (s + t - 1) * a := by
    ring
  rw [hst, sub_self, zero_mul, sub_eq_zero] at hid
  exact hid.le

/-! ### Risk-sensitive robust grasp synthesis problem formulation -/

section ProblemFormulation

/-- Feasible grasp set determined by a hand kinematics model `kin` together with additional
joint-limit and collision-avoidance predicates `extraFeas`. -/
def HandKinematics.feasibleSet {nh nMax : ℕ} (kin : HandKinematics nh nMax)
    (extraFeas : HardFingerGrasp nh → Prop) : Set (HardFingerGrasp nh) :=
  {g | kin.Realizes g ∧ extraFeas g}

/-- Definitional unfolding of `HandKinematics.feasibleSet`. -/
theorem HandKinematics.feasibleSet_def {nh nMax : ℕ} (kin : HandKinematics nh nMax)
    (extraFeas : HardFingerGrasp nh → Prop) :
    kin.feasibleSet extraFeas = {g | kin.Realizes g ∧ extraFeas g} := by rfl

/-- Membership characterization for `HandKinematics.feasibleSet`. -/
@[grind =]
theorem HandKinematics.mem_feasibleSet {nh nMax : ℕ} {kin : HandKinematics nh nMax}
    {extraFeas : HardFingerGrasp nh → Prop} {g : HardFingerGrasp nh} :
    g ∈ kin.feasibleSet extraFeas ↔ kin.Realizes g ∧ extraFeas g := Iff.rfl

/-- Optimality predicate for risk-sensitive robust grasp synthesis over a feasible set `Gfeas`
under friction law `P` and confidence level `β`: `gStar ∈ Gfeas` maximizes `qBeta P β μ`. -/
def IsRiskSensitiveOptimal {Ω : Type*} [MeasurableSpace Ω] {nh : ℕ}
    (P : Measure Ω) (β : ℝ) (μ : Ω → ℝ) (Gfeas : Set (HardFingerGrasp nh))
    (gStar : HardFingerGrasp nh) : Prop :=
  gStar ∈ Gfeas ∧ ∀ g ∈ Gfeas, qBeta P β μ g ≤ qBeta P β μ gStar

/-- Definitional unfolding of `IsRiskSensitiveOptimal`. -/
theorem isRiskSensitiveOptimal_def {Ω : Type*} [MeasurableSpace Ω] {nh : ℕ}
    (P : Measure Ω) (β : ℝ) (μ : Ω → ℝ)
    (Gfeas : Set (HardFingerGrasp nh)) (gStar : HardFingerGrasp nh) :
    IsRiskSensitiveOptimal P β μ Gfeas gStar =
      (gStar ∈ Gfeas ∧ ∀ g ∈ Gfeas, qBeta P β μ g ≤ qBeta P β μ gStar) := by rfl

/-- Characterization of `IsRiskSensitiveOptimal`. -/
@[simp, grind =]
theorem isRiskSensitiveOptimal_iff {Ω : Type*} [MeasurableSpace Ω] {nh : ℕ}
    {P : Measure Ω} {β : ℝ} {μ : Ω → ℝ}
    {Gfeas : Set (HardFingerGrasp nh)} {gStar : HardFingerGrasp nh} :
    IsRiskSensitiveOptimal P β μ Gfeas gStar ↔
      gStar ∈ Gfeas ∧ ∀ g ∈ Gfeas, qBeta P β μ g ≤ qBeta P β μ gStar := Iff.rfl

/-- Any risk-sensitive optimal grasp `gStar` attaining positive `qBeta` is feasible,
probabilistically closed at level `β`, and secures force closure with probability at least `β`. -/
theorem prob_isForceClosed_ge_of_isRiskSensitiveOptimal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) {μ : Ω → ℝ}
    (hμ : Integrable μ P) {nh : ℕ}
    {Gfeas : Set (HardFingerGrasp nh)} {gStar : HardFingerGrasp nh}
    (hopt : IsRiskSensitiveOptimal P β μ Gfeas gStar) (hpos : 0 < qBeta P β μ gStar) :
    gStar ∈ Gfeas ∧ IsProbabilisticallyClosed P β μ gStar ∧
      β ≤ P.real {ω | IsForceClosed gStar (μ ω)} := by
  have hclosed : IsProbabilisticallyClosed P β μ gStar :=
    (isProbabilisticallyClosed_iff _ _ _ _).mpr hpos
  exact ⟨hopt.1, hclosed, prob_isForceClosed_ge_of_isProbabilisticallyClosed hβ hμ hclosed⟩

/-- If at least one feasible grasp `g₀ ∈ Gfeas` attains positive `qBeta`, then any risk-sensitive
optimal grasp `gStar` is probabilistically closed and attains force closure with probability at
least `β`. -/
theorem prob_isForceClosed_ge_of_isRiskSensitiveOptimal_of_feasible {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {β : ℝ}
    (hβ : β ∈ Set.Ioo 0 1) {μ : Ω → ℝ} (hμ : Integrable μ P) {nh : ℕ}
    {Gfeas : Set (HardFingerGrasp nh)} {gStar g₀ : HardFingerGrasp nh}
    (hopt : IsRiskSensitiveOptimal P β μ Gfeas gStar) (hg₀ : g₀ ∈ Gfeas)
    (hpos₀ : 0 < qBeta P β μ g₀) :
    IsProbabilisticallyClosed P β μ gStar ∧ β ≤ P.real {ω | IsForceClosed gStar (μ ω)} := by
  have hpos : 0 < qBeta P β μ gStar := hpos₀.trans_le (hopt.2 g₀ hg₀)
  have hclosed : IsProbabilisticallyClosed P β μ gStar :=
    (isProbabilisticallyClosed_iff _ _ _ _).mpr hpos
  exact ⟨hclosed, prob_isForceClosed_ge_of_isProbabilisticallyClosed hβ hμ hclosed⟩

end ProblemFormulation

/-! ### Risk-adjusted margin, Dirac recovery, and endpoint limits -/

section RiskAdjustedMargin

variable {nh : ℕ}

/-- Risk-adjusted Ferrari–Canny grasp margin $\varepsilon^{(\beta)}(g) := \varepsilon(g, v_\beta)$
evaluated at the risk-adjusted friction coefficient $v_\beta$. -/
noncomputable def riskAdjustedMargin {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (β : ℝ)
    (μ : Ω → ℝ) (g : HardFingerGrasp nh) : ℝ :=
  ferrariCannyMargin g (riskAdjustedFriction P β μ)

/-- Definitional unfolding of `riskAdjustedMargin`. -/
theorem riskAdjustedMargin_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (β : ℝ)
    (μ : Ω → ℝ) :
    riskAdjustedMargin (nh := nh) P β μ =
      fun g ↦ ferrariCannyMargin g (riskAdjustedFriction P β μ) := by rfl

/-- Pointwise evaluation of `riskAdjustedMargin`. -/
@[grind =]
theorem riskAdjustedMargin_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (β : ℝ)
    (μ : Ω → ℝ) (g : HardFingerGrasp nh) :
    riskAdjustedMargin P β μ g = ferrariCannyMargin g (riskAdjustedFriction P β μ) := by rfl

/-- Inscribed-radius representation of `riskAdjustedMargin` on `riskAdjustedGwsBody`. -/
theorem riskAdjustedMargin_eq_inscribedRadiusAt {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (β : ℝ) (μ : Ω → ℝ) (g : HardFingerGrasp nh) :
    riskAdjustedMargin P β μ g = (riskAdjustedGwsBody P β μ g).inscribedRadiusAt 0 := by
  rw [riskAdjustedMargin_apply, ferrariCannyMargin_def, riskAdjustedGwsBody_apply]

/-- Minimum directional support representation of `riskAdjustedMargin` over the unit sphere in
6D wrench space. -/
theorem riskAdjustedMargin_eq_sInf_innerSupportFun {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (β : ℝ) (μ : Ω → ℝ) (g : HardFingerGrasp nh) :
    riskAdjustedMargin P β μ g =
      sInf ((fun d : Metric.sphere (0 : EuclideanSpace ℝ (Fin 6)) 1 ↦
        (riskAdjustedGwsBody P β μ g).innerSupportFun d) '' Set.univ) := by
  rw [riskAdjustedMargin_eq_inscribedRadiusAt, ConvexBody.inscribedRadiusAt_def]
  simp only [inner_zero_right, sub_zero]

/-- Point-mass prior recovery for `riskAdjustedMargin`: when friction is `P`-a.e. equal to `μ₀`
and `β ∈ Set.Ioo 0 1`, `riskAdjustedMargin` recovers `ferrariCannyMargin g μ₀`. -/
theorem riskAdjustedMargin_ae_const_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) {μ : Ω → ℝ} {μ₀ : ℝ}
    (hμ : μ =ᵐ[P] fun _ ↦ μ₀) (g : HardFingerGrasp nh) :
    riskAdjustedMargin P β μ g = ferrariCannyMargin g μ₀ := by
  rw [riskAdjustedMargin_apply, riskAdjustedFriction_apply, rvLowerCVaR_congr_ae hμ,
    rvLowerCVaR_const P hβ μ₀]

/-- Point-mass prior recovery for `qBeta`: when friction is `P`-a.e. equal to `μ₀` and
`β ∈ Set.Ioo 0 1`, `qBeta` recovers `ferrariCannyMargin g μ₀`. -/
theorem qBeta_ae_const_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) {μ : Ω → ℝ} {μ₀ : ℝ}
    (hμ : μ =ᵐ[P] fun _ ↦ μ₀) (g : HardFingerGrasp nh) :
    qBeta P β μ g = ferrariCannyMargin g μ₀ := by
  have hZ : (fun ω ↦ ferrariCannyMargin g (μ ω)) =ᵐ[P] fun _ ↦ ferrariCannyMargin g μ₀ :=
    hμ.mono fun _ hω ↦ by dsimp only; rw [hω]
  rw [qBeta_apply, rvLowerCVaR_congr_ae hZ, rvLowerCVaR_const P hβ (ferrariCannyMargin g μ₀)]

/-- Exact recovery of the deterministic Ferrari–Canny margin under a Dirac friction prior
`Measure.dirac μ₀`. -/
theorem riskAdjustedMargin_dirac_eq (μ₀ : ℝ) {β : ℝ} (hβ : β ∈ Set.Ioo 0 1)
    (g : HardFingerGrasp nh) :
    riskAdjustedMargin (Measure.dirac μ₀) β id g = ferrariCannyMargin g μ₀ ∧
      qBeta (Measure.dirac μ₀) β id g = ferrariCannyMargin g μ₀ := by
  refine ⟨?_, ?_⟩
  · rw [riskAdjustedMargin_apply, riskAdjustedFriction_apply, rvLowerCVaR_apply,
      Measure.map_id, lowerCVaR_dirac μ₀ hβ]
  · rw [qBeta_apply, rvLowerCVaR_apply,
      show (fun ω ↦ ferrariCannyMargin g (id ω)) = ferrariCannyMargin g from rfl,
      Measure.map_dirac μ₀, lowerCVaR_dirac (ferrariCannyMargin g μ₀) hβ]

/-- Right endpoint limit at `0⁺`: `riskAdjustedMargin P β μ g` converges to the mean-friction
margin `ferrariCannyMargin g (∫ ω, μ ω ∂P)` as `β → 0⁺`. -/
theorem tendsto_riskAdjustedMargin_nhdsGT_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Ω → ℝ} (hμ : Integrable μ P) (g : HardFingerGrasp nh) :
    Tendsto (fun β ↦ riskAdjustedMargin P β μ g) (𝓝[>] 0)
      (𝓝 (ferrariCannyMargin g (∫ ω, μ ω ∂P))) := by
  have _ := map_isProb hμ.aemeasurable
  have hint : ∫ x, x ∂(P.map μ) = ∫ ω, μ ω ∂P :=
    integral_map hμ.aemeasurable aestronglyMeasurable_id
  have hfric : Tendsto (fun β ↦ riskAdjustedFriction P β μ) (𝓝[>] 0) (𝓝 (∫ ω, μ ω ∂P)) := by
    simpa only [riskAdjustedFriction_apply, rvLowerCVaR_apply, hint] using
      tendsto_lowerCVaR_nhdsGT_zero (P.map μ) (map_integrable_id hμ)
  exact (continuous_ferrariCannyMargin g).continuousAt.tendsto.comp hfric

/-- Left endpoint limit at `1⁻`: when `c` is the essential infimum of `μ` (`c ≤ μ` `P`-a.e. and
`0 < cdf (P.map μ) x` for all `x > c`), `riskAdjustedMargin P β μ g` converges to the worst-case
margin `ferrariCannyMargin g c` as `β → 1⁻`. -/
theorem tendsto_riskAdjustedMargin_nhdsLT_one_of_ae_ge {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Ω → ℝ} (hμ : AEMeasurable μ P) {c : ℝ}
    (hbound : ∀ᵐ ω ∂P, c ≤ μ ω) (hpos : ∀ x, c < x → 0 < cdf (P.map μ) x)
    (g : HardFingerGrasp nh) :
    Tendsto (fun β ↦ riskAdjustedMargin P β μ g) (𝓝[<] 1) (𝓝 (ferrariCannyMargin g c)) := by
  have _ := map_isProb hμ
  have hbound_map : ∀ᵐ x ∂(P.map μ), c ≤ x :=
    (ae_map_iff hμ measurableSet_Ici).mpr hbound
  have hfric : Tendsto (fun β ↦ riskAdjustedFriction P β μ) (𝓝[<] 1) (𝓝 c) := by
    simpa only [riskAdjustedFriction_apply, rvLowerCVaR_apply] using
      tendsto_lowerCVaR_nhdsLT_one_of_ae_ge (P.map μ) hbound_map hpos
  exact (continuous_ferrariCannyMargin g).continuousAt.tendsto.comp hfric

end RiskAdjustedMargin

/-! ### Monotonicity in confidence level and conservatism corollaries -/

section Monotonicity

variable {nh : ℕ}

/-- `β ↦ qBeta P β μ g` is antitone (nonincreasing) on `Set.Ico 0 1`. -/
theorem antitoneOn_qBeta {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Ω → ℝ} (hμ : Integrable μ P) (g : HardFingerGrasp nh) :
    AntitoneOn (fun β ↦ qBeta P β μ g) (Set.Ico 0 1) := by
  have hZ := integrable_ferrariCannyMargin hμ g
  have _ := map_isProb hZ.aemeasurable
  simpa only [qBeta_apply, rvLowerCVaR_apply] using
    antitoneOn_lowerCVaR (map_integrable_id hZ)

/-- `β ↦ riskAdjustedMargin P β μ g` is antitone (nonincreasing) on `Set.Ico 0 1` under
`0 ≤ᵐ[P] μ`. -/
theorem antitoneOn_riskAdjustedMargin {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Ω → ℝ} (hμ : Integrable μ P) (hμ_nn : 0 ≤ᵐ[P] μ)
    (g : HardFingerGrasp nh) :
    AntitoneOn (fun β ↦ riskAdjustedMargin P β μ g) (Set.Ico 0 1) := by
  intro β₁ hβ₁ β₂ hβ₂ hle
  dsimp only
  rw [riskAdjustedMargin_eq_inscribedRadiusAt, riskAdjustedMargin_eq_inscribedRadiusAt]
  exact ConvexBody.inscribedRadiusAt_mono
    (riskAdjustedGwsBody_antitone hμ hμ_nn g hβ₁.1 hle hβ₂.2)

/-- Higher confidence `β₂ ≥ β₁` yields a lower `qBeta` objective value (`0 ≤ β₁ ≤ β₂ < 1`). -/
theorem qBeta_le_of_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Ω → ℝ} (hμ : Integrable μ P) (g : HardFingerGrasp nh) {β₁ β₂ : ℝ}
    (hβ₁ : 0 ≤ β₁) (hβ : β₁ ≤ β₂) (hβ₂ : β₂ < 1) :
    qBeta P β₂ μ g ≤ qBeta P β₁ μ g :=
  antitoneOn_qBeta hμ g ⟨hβ₁, hβ.trans_lt hβ₂⟩ ⟨hβ₁.trans hβ, hβ₂⟩ hβ

/-- Probabilistic force closure at higher confidence `β₂` implies closure at lower confidence
`β₁` (`0 ≤ β₁ ≤ β₂ < 1`). -/
theorem isProbabilisticallyClosed_of_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Ω → ℝ} (hμ : Integrable μ P) (g : HardFingerGrasp nh)
    {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ : β₁ ≤ β₂) (hβ₂ : β₂ < 1)
    (hclosed : IsProbabilisticallyClosed P β₂ μ g) :
    IsProbabilisticallyClosed P β₁ μ g := by
  rw [isProbabilisticallyClosed_iff] at hclosed ⊢
  exact hclosed.trans_le (qBeta_le_of_le hμ g hβ₁ hβ hβ₂)

/-- Supremum of `qBeta` over any nonempty feasible grasp set `Gfeas` is nonincreasing in `β`. -/
theorem sSup_qBeta_le_of_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Ω → ℝ} (hμ : Integrable μ P)
    {Gfeas : Set (HardFingerGrasp nh)} (hG : Gfeas.Nonempty) {β₁ β₂ : ℝ}
    (hβ₁ : 0 ≤ β₁) (hβ : β₁ ≤ β₂) (hβ₂ : β₂ < 1)
    (hbdd : BddAbove ((fun g ↦ qBeta P β₁ μ g) '' Gfeas)) :
    sSup ((fun g ↦ qBeta P β₂ μ g) '' Gfeas) ≤ sSup ((fun g ↦ qBeta P β₁ μ g) '' Gfeas) := by
  refine csSup_le (hG.image _) ?_
  rintro _ ⟨g, hg, rfl⟩
  exact (qBeta_le_of_le hμ g hβ₁ hβ hβ₂).trans (le_csSup hbdd ⟨g, hg, rfl⟩)

/-- Higher confidence `β₂ ≥ β₁` yields a lower `riskAdjustedMargin` value (`0 ≤ β₁ ≤ β₂ < 1`). -/
theorem riskAdjustedMargin_le_of_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Ω → ℝ} (hμ : Integrable μ P) (hμ_nn : 0 ≤ᵐ[P] μ)
    (g : HardFingerGrasp nh) {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ : β₁ ≤ β₂) (hβ₂ : β₂ < 1) :
    riskAdjustedMargin P β₂ μ g ≤ riskAdjustedMargin P β₁ μ g :=
  antitoneOn_riskAdjustedMargin hμ hμ_nn g ⟨hβ₁, hβ.trans_lt hβ₂⟩ ⟨hβ₁.trans hβ, hβ₂⟩ hβ

/-- Supremum of `riskAdjustedMargin` over any nonempty feasible grasp set `Gfeas` is nonincreasing
in `β` under `0 ≤ᵐ[P] μ`. -/
theorem sSup_riskAdjustedMargin_le_of_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Ω → ℝ} (hμ : Integrable μ P) (hμ_nn : 0 ≤ᵐ[P] μ)
    {Gfeas : Set (HardFingerGrasp nh)} (hG : Gfeas.Nonempty) {β₁ β₂ : ℝ}
    (hβ₁ : 0 ≤ β₁) (hβ : β₁ ≤ β₂) (hβ₂ : β₂ < 1)
    (hbdd : BddAbove ((fun g ↦ riskAdjustedMargin P β₁ μ g) '' Gfeas)) :
    sSup ((fun g ↦ riskAdjustedMargin P β₂ μ g) '' Gfeas) ≤
      sSup ((fun g ↦ riskAdjustedMargin P β₁ μ g) '' Gfeas) := by
  refine csSup_le (hG.image _) ?_
  rintro _ ⟨g, hg, rfl⟩
  exact (riskAdjustedMargin_le_of_le hμ hμ_nn g hβ₁ hβ hβ₂).trans (le_csSup hbdd ⟨g, hg, rfl⟩)

end Monotonicity

/-! ### Envelope differentiability of `qBeta` -/

section Differentiability

/-- Repaired envelope differentiability theorem for `qBeta`: under local integrable Lipschitz
regularity of `θ ↦ ferrariCannyMargin (g θ) (μ ω)`, `P`-a.e. Fréchet differentiability with
integrable derivative `D`, and absence of a probability atom at `rvLowerVaR`, the map
`θ ↦ qBeta P β μ (g θ)` is Fréchet differentiable at `θ₀` with derivative equal both to
`(1 - β)⁻¹ • ∫ ω in S₀, D ω ∂P` and to the conditional tail expectation
`(P.real S₀)⁻¹ • ∫ ω in S₀, D ω ∂P`. -/
theorem hasFDerivAt_qBeta {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P : Measure Ω} [IsProbabilityMeasure P] {β : ℝ} (hβ : β ∈ Set.Ioo 0 1)
    {μ : Ω → ℝ} {nh : ℕ} (g : E → HardFingerGrasp nh)
    {θ₀ : E} {r : ℝ} (hr : 0 < r) {L : Ω → ℝ} (hL : Integrable L P)
    (hZ0 : Integrable (fun ω ↦ ferrariCannyMargin (g θ₀) (μ ω)) P)
    (hZ_meas : ∀ θ ∈ Metric.ball θ₀ r,
      AEMeasurable (fun ω ↦ ferrariCannyMargin (g θ) (μ ω)) P)
    (hZ_lip : ∀ θ ∈ Metric.ball θ₀ r, ∀ᵐ ω ∂P,
      |ferrariCannyMargin (g θ) (μ ω) - ferrariCannyMargin (g θ₀) (μ ω)| ≤ L ω * ‖θ - θ₀‖)
    {D : Ω → E →L[ℝ] ℝ} (hD : Integrable D P)
    (hZ_diff : ∀ᵐ ω ∂P,
      HasFDerivAt (fun θ ↦ ferrariCannyMargin (g θ) (μ ω)) (D ω) θ₀)
    (hatom : P {ω | ferrariCannyMargin (g θ₀) (μ ω) =
      ProbabilityTheory.rvLowerVaR P β (fun ω ↦ ferrariCannyMargin (g θ₀) (μ ω))} = 0) :
    let S₀ : Set Ω := {ω | ferrariCannyMargin (g θ₀) (μ ω) ≤
      ProbabilityTheory.rvLowerVaR P β (fun ω ↦ ferrariCannyMargin (g θ₀) (μ ω))}
    HasFDerivAt (fun θ ↦ qBeta P β μ (g θ)) ((1 - β)⁻¹ • ∫ ω in S₀, D ω ∂P) θ₀ ∧
      ((1 - β)⁻¹ • ∫ ω in S₀, D ω ∂P) = (P.real S₀)⁻¹ • ∫ ω in S₀, D ω ∂P := by
  intro S₀
  have hfun : (fun θ ↦ qBeta P β μ (g θ)) =
      fun θ ↦ ProbabilityTheory.rvLowerCVaR P β (fun ω ↦ ferrariCannyMargin (g θ) (μ ω)) := by
    ext θ; rw [qBeta_apply]
  have hfderiv : HasFDerivAt (fun θ ↦ qBeta P β μ (g θ))
      ((1 - β)⁻¹ • ∫ ω in S₀, D ω ∂P) θ₀ := by
    rw [hfun]
    exact ProbabilityTheory.hasFDerivAt_rvLowerCVaR hβ hr hL hZ0 hZ_meas hZ_lip hD hZ_diff hatom
  have hprob : P.real S₀ = 1 - β :=
    ProbabilityTheory.measureReal_le_rvLowerVaR_eq_of_null_atom hβ hZ0.aemeasurable hatom
  exact ⟨hfderiv, by rw [hprob]⟩

end Differentiability

/-! ### Margin ordering and closure certificate for `riskAdjustedMargin` -/

section MarginOrderingAndCertificate

variable {nh : ℕ}

/-- Directional ordering bound: `qBeta P β μ g ≤ riskDirectionalSupport P β μ g d` for every
unit wrench direction `d ∈ Metric.sphere 0 1`. -/
theorem qBeta_le_riskDirectionalSupport {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) {μ : Ω → ℝ} (hμ : Integrable μ P)
    (g : HardFingerGrasp nh) {d : EuclideanSpace ℝ (Fin 6)}
    (hd : d ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 6)) 1) :
    qBeta P β μ g ≤ riskDirectionalSupport P β μ g d := by
  rw [qBeta_apply, riskDirectionalSupport_apply]
  refine rvLowerCVaR_mono_ae hβ (integrable_ferrariCannyMargin hμ g)
    (integrable_innerSupportFun_gwsBody hμ g d) (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  rw [ferrariCannyMargin_def]
  exact inscribedRadiusAt_le_innerSupportFun (gwsBody g (μ ω)) ⟨d, hd⟩

/-- Ordering between `qBeta` and the inscribed radius of the supporting-halfspace body
`riskAdjustedSupportBody`. -/
theorem qBeta_le_inscribedRadiusAt_riskAdjustedSupportBody {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) {μ : Ω → ℝ}
    (hμ : Integrable μ P) (g : HardFingerGrasp nh) :
    qBeta P β μ g ≤ (riskAdjustedSupportBody P hβ hμ g).inscribedRadiusAt 0 := by
  obtain ⟨d₀, hd₀⟩ := (NormedSpace.sphere_nonempty (x := (0 : EuclideanSpace ℝ (Fin 6)))
    (r := 1)).mpr zero_le_one
  rw [ConvexBody.inscribedRadiusAt_def]
  refine le_csInf ⟨_, ⟨⟨d₀, hd₀⟩, Set.mem_univ _, rfl⟩⟩ ?_
  rintro _ ⟨d, -, rfl⟩
  simp only [inner_zero_right, sub_zero, innerSupportFun_riskAdjustedSupportBody]
  exact qBeta_le_riskDirectionalSupport hβ hμ g d.2

/-- Ordering between `riskAdjustedMargin` and the inscribed radius of `riskAdjustedSupportBody`
under `0 ≤ᵐ[P] μ`. -/
theorem riskAdjustedMargin_le_inscribedRadiusAt_riskAdjustedSupportBody {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {β : ℝ} (hβ : β ∈ Set.Ioo 0 1)
    {μ : Ω → ℝ} (hμ : Integrable μ P) (hμ_nn : 0 ≤ᵐ[P] μ) (g : HardFingerGrasp nh) :
    riskAdjustedMargin P β μ g ≤ (riskAdjustedSupportBody P hβ hμ g).inscribedRadiusAt 0 := by
  rw [riskAdjustedMargin_eq_inscribedRadiusAt]
  exact ConvexBody.inscribedRadiusAt_mono
    (riskAdjustedGwsBody_le_riskAdjustedSupportBody hβ hμ hμ_nn g)

/-- Directional ordering bound for `riskAdjustedMargin` under `0 ≤ᵐ[P] μ`. -/
theorem riskAdjustedMargin_le_riskDirectionalSupport {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) {μ : Ω → ℝ}
    (hμ : Integrable μ P) (hμ_nn : 0 ≤ᵐ[P] μ) (g : HardFingerGrasp nh)
    {d : EuclideanSpace ℝ (Fin 6)} (hd : d ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 6)) 1) :
    riskAdjustedMargin P β μ g ≤ riskDirectionalSupport P β μ g d := by
  refine (riskAdjustedMargin_le_inscribedRadiusAt_riskAdjustedSupportBody hβ hμ hμ_nn g).trans ?_
  simpa only [innerSupportFun_riskAdjustedSupportBody] using
    inscribedRadiusAt_le_innerSupportFun (riskAdjustedSupportBody P hβ hμ g) ⟨d, hd⟩

/-- Probabilistic force-closure certificate for `riskAdjustedMargin`: under `0 ≤ᵐ[P] μ` and
`Integrable μ P`, `0 < riskAdjustedMargin P β μ g` guarantees force closure with probability at
least `β`. -/
theorem prob_isForceClosed_ge_of_pos_riskAdjustedMargin {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) {μ : Ω → ℝ}
    (hμ : Integrable μ P) (hμ_nn : 0 ≤ᵐ[P] μ) {g : HardFingerGrasp nh}
    (hpos : 0 < riskAdjustedMargin P β μ g) :
    β ≤ P.real {ω | IsForceClosed g (μ ω)} := by
  set vβ := riskAdjustedFriction P β μ
  have hvβ_nn : 0 ≤ vβ := riskAdjustedFriction_nonneg_of_ae ⟨hβ.1.le, hβ.2⟩ hμ hμ_nn
  have hvβ_le : vβ ≤ rvLowerVaR P β μ := by
    dsimp only [vβ]
    rw [riskAdjustedFriction_apply]
    exact rvLowerCVaR_le_rvLowerVaR hβ hμ
  have hsub : {ω | rvLowerVaR P β μ ≤ μ ω} ⊆ {ω | IsForceClosed g (μ ω)} := by
    intro ω hω
    rw [Set.mem_ofPred_eq, ← ferrariCannyMargin_pos_iff_isForceClosed]
    rw [riskAdjustedMargin_apply] at hpos
    exact hpos.trans_le (ferrariCannyMargin_mono_of_le g hvβ_nn (hvβ_le.trans hω))
  exact (prob_le_of_rvLowerVaR hβ hμ.aemeasurable).trans (measureReal_mono hsub)

end MarginOrderingAndCertificate

/-! ### Support convexity, critical friction, and fixed-polyhedron piecewise affinity -/

section CriticalFrictionAndCurve

variable {nh : ℕ}

/-- Exact finite-supremum affine formula for the GWS directional support function:
`(gwsBody g μ).innerSupportFun d =
sup'_p (⟪normalWrench g p, d⟫ + μ * ⟪tangentialWrench g p, d⟫)`. -/
theorem innerSupportFun_gwsBody_eq_sup' (g : HardFingerGrasp nh) (μ : ℝ)
    (d : EuclideanSpace ℝ (Fin 6)) :
    (gwsBody g μ).innerSupportFun d =
      Finset.univ.sup' Finset.univ_nonempty
        (fun p : Fin g.nc × Fin g.ns ↦
          inner ℝ (normalWrench g p) d + μ * inner ℝ (tangentialWrench g p) d) := by
  rw [gwsBody_def, ConvexBody.innerSupportFun_finRangeHullBody]
  refine congrArg (Finset.univ.sup' Finset.univ_nonempty) ?_
  ext p
  rw [primitiveWrench_eq_add_smul, inner_add_left, real_inner_smul_left]

/-- For every fixed wrench direction `d`, the map `μ ↦ (gwsBody g μ).innerSupportFun d` is convex
on `ℝ` as a finite maximum of affine functions. -/
theorem convexOn_innerSupportFun_gwsBody (g : HardFingerGrasp nh)
    (d : EuclideanSpace ℝ (Fin 6)) :
    ConvexOn ℝ Set.univ (fun μ : ℝ ↦ (gwsBody g μ).innerSupportFun d) := by
  have heq : (fun μ : ℝ ↦ (gwsBody g μ).innerSupportFun d) =
      Finset.univ.sup' Finset.univ_nonempty (fun (p : Fin g.nc × Fin g.ns) (μ : ℝ) ↦
        inner ℝ (normalWrench g p) d + μ * inner ℝ (tangentialWrench g p) d) := by
    ext μ
    rw [innerSupportFun_gwsBody_eq_sup', finset_sup'_apply]
  rw [heq]
  exact convexOn_finset_sup' Finset.univ_nonempty fun p _ ↦ convexOn_affine _ _

/-- Critical friction coefficient $\mu^* := \inf\{\mu \ge 0 \mid \mathrm{IsForceClosed}(g, \mu)\}$
below which a friction-dependent grasp loses force closure (defaulting to `0` if infeasible). -/
noncomputable def criticalFriction (g : HardFingerGrasp nh) : ℝ :=
  sInf {μ : ℝ | 0 ≤ μ ∧ IsForceClosed g μ}

/-- Definitional unfolding of `criticalFriction`. -/
theorem criticalFriction_def (g : HardFingerGrasp nh) :
    criticalFriction g = sInf {μ : ℝ | 0 ≤ μ ∧ IsForceClosed g μ} := by rfl

/-- `criticalFriction g` is always nonnegative. -/
theorem criticalFriction_nonneg (g : HardFingerGrasp nh) : 0 ≤ criticalFriction g := by
  rw [criticalFriction_def]
  exact Real.sInf_nonneg fun _ h ↦ h.1

/-- Whenever a grasp is force-closed for some nonnegative friction `μ₀`, every `μ` strictly
exceeding `criticalFriction g` yields force closure. -/
theorem isForceClosed_of_gt_criticalFriction (g : HardFingerGrasp nh)
    (hex : ∃ μ₀, 0 ≤ μ₀ ∧ IsForceClosed g μ₀) {μ : ℝ} (hμ : criticalFriction g < μ) :
    IsForceClosed g μ := by
  obtain ⟨μ₀, hμ₀⟩ := hex
  have hex' : {μ : ℝ | 0 ≤ μ ∧ IsForceClosed g μ}.Nonempty := ⟨μ₀, hμ₀⟩
  obtain ⟨μ₁, hμ₁, hlt⟩ := exists_lt_of_csInf_lt hex' hμ
  have hfc₁ : 0 < ferrariCannyMargin g μ₁ :=
    (ferrariCannyMargin_pos_iff_isForceClosed g μ₁).mpr hμ₁.2
  rw [← ferrariCannyMargin_pos_iff_isForceClosed]
  exact hfc₁.trans_le (ferrariCannyMargin_mono_of_le g hμ₁.1 hlt.le)

/-- For any nonnegative friction strictly below `criticalFriction g`, force closure fails. -/
theorem not_isForceClosed_of_lt_criticalFriction (g : HardFingerGrasp nh) {μ : ℝ}
    (hμ_nn : 0 ≤ μ) (hμ : μ < criticalFriction g) : ¬ IsForceClosed g μ := by
  intro hfc
  have hle : criticalFriction g ≤ μ :=
    csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hμ_nn, hfc⟩
  exact hμ.not_ge hle

/-- Whenever force closure fails at zero friction (`¬ IsForceClosed g 0`), force closure fails at
every nonnegative friction `μ ≤ criticalFriction g`. -/
theorem not_isForceClosed_of_le_criticalFriction (g : HardFingerGrasp nh)
    (h0 : ¬ IsForceClosed g 0) {μ : ℝ} (hμ_nn : 0 ≤ μ) (hμ : μ ≤ criticalFriction g) :
    ¬ IsForceClosed g μ := by
  rcases hμ.eq_or_lt with rfl | hlt
  · rcases (criticalFriction_nonneg g).eq_or_lt with hcrit0 | hcrit_pos
    · rwa [← hcrit0]
    · intro hfc
      rw [← ferrariCannyMargin_pos_iff_isForceClosed] at hfc
      have hopen : IsOpen {y : ℝ | 0 < ferrariCannyMargin g y} :=
        isOpen_Ioi.preimage (continuous_ferrariCannyMargin g)
      obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen (criticalFriction g) hfc
      let y : ℝ := max 0 (criticalFriction g - δ / 2)
      have hy_nn : 0 ≤ y := le_max_left _ _
      have hy_lt : y < criticalFriction g := max_lt hcrit_pos (by linarith)
      have hy_ball : y ∈ Metric.ball (criticalFriction g) δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have hsub : criticalFriction g - δ / 2 ≤ y := le_max_right _ _
        exact ⟨by linarith, by linarith⟩
      have hy_fc : IsForceClosed g y :=
        (ferrariCannyMargin_pos_iff_isForceClosed g y).mp (hball hy_ball)
      exact not_isForceClosed_of_lt_criticalFriction g hy_nn hy_lt hy_fc
  · exact not_isForceClosed_of_lt_criticalFriction g hμ_nn hlt

/-- For any friction-dependent grasp (`¬ IsForceClosed g 0` and `∃ μ₀ ≥ 0, IsForceClosed g μ₀`)
and nonnegative `P`-a.e. friction `μ`, strict positivity of `riskAdjustedMargin P β μ g` is
equivalent to `criticalFriction g < riskAdjustedFriction P β μ`. -/
theorem pos_riskAdjustedMargin_iff_criticalFriction_lt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {β : ℝ} (hβ : β ∈ Set.Ico 0 1) {μ : Ω → ℝ}
    (hμ : Integrable μ P) (hμ_nn : 0 ≤ᵐ[P] μ) {g : HardFingerGrasp nh}
    (h0 : ¬ IsForceClosed g 0) (hex : ∃ μ₀, 0 ≤ μ₀ ∧ IsForceClosed g μ₀) :
    0 < riskAdjustedMargin P β μ g ↔ criticalFriction g < riskAdjustedFriction P β μ := by
  have hv_nn : 0 ≤ riskAdjustedFriction P β μ :=
    riskAdjustedFriction_nonneg_of_ae hβ hμ hμ_nn
  rw [riskAdjustedMargin_apply, ferrariCannyMargin_pos_iff_isForceClosed]
  refine ⟨fun hfc ↦ ?_, fun hgt ↦ isForceClosed_of_gt_criticalFriction g hex hgt⟩
  by_contra hle
  push Not at hle
  exact not_isForceClosed_of_le_criticalFriction g h0 hv_nn hle hfc

/-- Repaired piecewise-linear quality curve: on any friction regime `I` where `gwsBody g μ`
retains a fixed finite family of unit facet normals `a i` with affine offsets `c₀ i + μ * c₁ i`
and `0 ∈ gwsBody g μ`, `ferrariCannyMargin g μ` equals the finite pointwise minimum
`Finset.univ.inf' Finset.univ_nonempty (fun i ↦ c₀ i + μ * c₁ i)`. -/
theorem ferrariCannyMargin_eq_inf_affine_of_fixed_polyhedron {ι : Type*} [Fintype ι] [Nonempty ι]
    (g : HardFingerGrasp nh) (I : Set ℝ) (a : ι → EuclideanSpace ℝ (Fin 6))
    (c₀ c₁ : ι → ℝ) (ha : ∀ i, ‖a i‖ = 1)
    (hC : ∀ μ ∈ I,
      (gwsBody g μ : Set (EuclideanSpace ℝ (Fin 6))) =
        {u | ∀ i, inner ℝ (a i) u ≤ c₀ i + μ * c₁ i})
    (h0 : ∀ μ ∈ I, (0 : EuclideanSpace ℝ (Fin 6)) ∈ gwsBody g μ) {μ : ℝ} (hμ : μ ∈ I) :
    ferrariCannyMargin g μ =
      Finset.univ.inf' Finset.univ_nonempty (fun i ↦ c₀ i + μ * c₁ i) := by
  rw [ferrariCannyMargin_def,
    ConvexBody.inscribedRadiusAt_eq_inf'_of_polyhedron (hC μ hμ) ha (h0 μ hμ)]
  simp only [inner_zero_right, sub_zero]

/-- On any convex friction regime `I` with a fixed-normal affine polyhedral representation of
`gwsBody g μ` containing `0`, `ferrariCannyMargin g` is concave on `I`. -/
theorem concaveOn_ferrariCannyMargin_of_fixed_polyhedron {ι : Type*} [Finite ι] [Nonempty ι]
    (g : HardFingerGrasp nh) {I : Set ℝ} (hI : Convex ℝ I)
    (a : ι → EuclideanSpace ℝ (Fin 6)) (c₀ c₁ : ι → ℝ) (ha : ∀ i, ‖a i‖ = 1)
    (hC : ∀ μ ∈ I,
      (gwsBody g μ : Set (EuclideanSpace ℝ (Fin 6))) =
        {u | ∀ i, inner ℝ (a i) u ≤ c₀ i + μ * c₁ i})
    (h0 : ∀ μ ∈ I, (0 : EuclideanSpace ℝ (Fin 6)) ∈ gwsBody g μ) :
    ConcaveOn ℝ I (ferrariCannyMargin g) := by
  let _ := Fintype.ofFinite ι
  have hconc : ConcaveOn ℝ I
      (Finset.univ.inf' Finset.univ_nonempty fun (i : ι) (μ : ℝ) ↦ c₀ i + μ * c₁ i) :=
    concaveOn_finset_inf' Finset.univ_nonempty fun i _ ↦ concaveOn_affine I hI (c₀ i) (c₁ i)
  refine hconc.congr fun μ hμ ↦ ?_
  rw [finset_inf'_apply,
    ferrariCannyMargin_eq_inf_affine_of_fixed_polyhedron g I a c₀ c₁ ha hC h0 hμ]

end CriticalFrictionAndCurve

/-! ### Synthesis algorithm, risk-adjusted min-weight, and friction priors -/

section SynthesisAndPriors

/-- Risk-adjusted FRoGGeR min-weight margin $\ell^{*(\beta)}(g) := \ell^*(g, v_\beta)$ evaluated
at the risk-adjusted friction coefficient $v_\beta$. -/
noncomputable def riskAdjustedMinWeight {Ω : Type*} [MeasurableSpace Ω] {nh : ℕ}
    (P : Measure Ω) (β : ℝ) (μ : Ω → ℝ) (g : HardFingerGrasp nh) : ℝ :=
  minWeightMargin g (riskAdjustedFriction P β μ)

/-- Definitional unfolding of `riskAdjustedMinWeight`. -/
theorem riskAdjustedMinWeight_def {Ω : Type*} [MeasurableSpace Ω] {nh : ℕ}
    (P : Measure Ω) (β : ℝ) (μ : Ω → ℝ) :
    riskAdjustedMinWeight (nh := nh) P β μ =
      fun g ↦ minWeightMargin g (riskAdjustedFriction P β μ) := by rfl

/-- Pointwise evaluation of `riskAdjustedMinWeight`. -/
@[grind =]
theorem riskAdjustedMinWeight_apply {Ω : Type*} [MeasurableSpace Ω] {nh : ℕ}
    (P : Measure Ω) (β : ℝ) (μ : Ω → ℝ) (g : HardFingerGrasp nh) :
    riskAdjustedMinWeight P β μ g = minWeightMargin g (riskAdjustedFriction P β μ) := by rfl

/-- Upper bound `riskAdjustedMinWeight P β μ g ≤ (g.nc * g.ns : ℝ)⁻¹`. -/
theorem riskAdjustedMinWeight_le_inv_card {Ω : Type*} [MeasurableSpace Ω] {nh : ℕ}
    (P : Measure Ω) (β : ℝ) (μ : Ω → ℝ) (g : HardFingerGrasp nh) :
    riskAdjustedMinWeight P β μ g ≤ ((g.nc * g.ns : ℕ) : ℝ)⁻¹ := by
  rw [riskAdjustedMinWeight_apply]
  exact minWeightMargin_le_inv_card g (riskAdjustedFriction P β μ)

/-- Under full-dimensional wrench span at `riskAdjustedFriction P β μ`, force closure at `v_β`
holds if and only if `0 < riskAdjustedMinWeight P β μ g`. -/
theorem isForceClosed_riskAdjusted_iff_pos_riskAdjustedMinWeight {Ω : Type*} [MeasurableSpace Ω]
    {nh : ℕ} (P : Measure Ω) (β : ℝ) (μ : Ω → ℝ) (g : HardFingerGrasp nh)
    (hspan : affineSpan ℝ (Set.range (primitiveWrench g (riskAdjustedFriction P β μ))) = ⊤) :
    IsForceClosed g (riskAdjustedFriction P β μ) ↔ 0 < riskAdjustedMinWeight P β μ g := by
  rw [riskAdjustedMinWeight_apply]
  exact isForceClosed_iff_pos_minWeightMargin g (riskAdjustedFriction P β μ) hspan

/-- Strictly positive `riskAdjustedMinWeight` under full-dimensional risk-adjusted wrench span
implies positive `riskAdjustedMargin` and force closure with probability at least `β`. -/
theorem prob_isForceClosed_ge_of_pos_riskAdjustedMinWeight {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) {μ : Ω → ℝ}
    (hμ : Integrable μ P) (hμ_nn : 0 ≤ᵐ[P] μ) {nh : ℕ} {g : HardFingerGrasp nh}
    (hspan : affineSpan ℝ (Set.range (primitiveWrench g (riskAdjustedFriction P β μ))) = ⊤)
    (hpos : 0 < riskAdjustedMinWeight P β μ g) :
    0 < riskAdjustedMargin P β μ g ∧ β ≤ P.real {ω | IsForceClosed g (μ ω)} := by
  have hfc : IsForceClosed g (riskAdjustedFriction P β μ) :=
    (isForceClosed_riskAdjusted_iff_pos_riskAdjustedMinWeight P β μ g hspan).mpr hpos
  have hmargin : 0 < riskAdjustedMargin P β μ g := by
    rw [riskAdjustedMargin_apply, ferrariCannyMargin_pos_iff_isForceClosed]
    exact hfc
  exact ⟨hmargin, prob_isForceClosed_ge_of_pos_riskAdjustedMargin hβ hμ hμ_nn hmargin⟩

/-- First stage of the sample-certify-score grasp synthesis procedure: refine each seed in `seeds`
and retain those grasps certified by strictly positive nominal min-weight margin
`0 < minWeightMargin _ μNom`. -/
noncomputable def synthCertifyPool {Seed : Type*} {S nh : ℕ}
    (seeds : Fin S → Seed) (refine : Seed → HardFingerGrasp nh) (μNom : ℝ) :
    Finset (HardFingerGrasp nh) := by
  classical
  exact (Finset.univ.filter fun s ↦ 0 < minWeightMargin (refine (seeds s)) μNom).image
    (fun s ↦ refine (seeds s))

/-- Membership characterization for `synthCertifyPool`. -/
@[simp, grind =]
theorem mem_synthCertifyPool {Seed : Type*} {S nh : ℕ}
    {seeds : Fin S → Seed} {refine : Seed → HardFingerGrasp nh} {μNom : ℝ}
    {g : HardFingerGrasp nh} :
    g ∈ synthCertifyPool seeds refine μNom ↔
      (∃ s : Fin S, refine (seeds s) = g) ∧ 0 < minWeightMargin g μNom := by
  classical
  simp only [synthCertifyPool, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨⟨s, rfl⟩, hs⟩
  · rintro ⟨⟨s, rfl⟩, hs⟩
    exact ⟨s, hs, rfl⟩

/-- Scoring and selection stages of the sample-certify-score synthesis procedure: score
`synthCertifyPool` by `riskAdjustedMargin P β μ` and return an argmax grasp when the pool is
nonempty (`none` otherwise). -/
noncomputable def synthSelectBest {Ω Seed : Type*} [MeasurableSpace Ω] {S nh : ℕ}
    (P : Measure Ω) (β : ℝ) (μ : Ω → ℝ) (seeds : Fin S → Seed)
    (refine : Seed → HardFingerGrasp nh) (μNom : ℝ) :
    Option (HardFingerGrasp nh) := by
  classical
  let pool := synthCertifyPool seeds refine μNom
  exact if h : pool.Nonempty then
    some (Classical.choose (pool.exists_max_image (fun g ↦ riskAdjustedMargin P β μ g) h))
  else none

/-- `synthSelectBest` returns `none` if and only if `synthCertifyPool` is empty. -/
theorem synthSelectBest_eq_none_iff {Ω Seed : Type*} [MeasurableSpace Ω] {S nh : ℕ}
    (P : Measure Ω) (β : ℝ) (μ : Ω → ℝ) (seeds : Fin S → Seed)
    (refine : Seed → HardFingerGrasp nh) (μNom : ℝ) :
    synthSelectBest P β μ seeds refine μNom = none ↔ synthCertifyPool seeds refine μNom = ∅ := by
  classical
  dsimp only [synthSelectBest]
  split_ifs with h
  · simp [Finset.nonempty_iff_ne_empty.mp h]
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

/-- Whenever `synthCertifyPool` is nonempty, `synthSelectBest` returns `some gStar` where `gStar`
lies in the certified pool (so `0 < minWeightMargin gStar μNom`) and maximizes
`riskAdjustedMargin P β μ` across the entire certified pool. -/
theorem synthSelectBest_spec_of_nonempty {Ω Seed : Type*} [MeasurableSpace Ω] {S nh : ℕ}
    (P : Measure Ω) (β : ℝ) (μ : Ω → ℝ) (seeds : Fin S → Seed)
    (refine : Seed → HardFingerGrasp nh) (μNom : ℝ)
    (hpool : (synthCertifyPool seeds refine μNom).Nonempty) :
    ∃ gStar : HardFingerGrasp nh,
      synthSelectBest P β μ seeds refine μNom = some gStar ∧
      gStar ∈ synthCertifyPool seeds refine μNom ∧
      0 < minWeightMargin gStar μNom ∧
      ∀ g ∈ synthCertifyPool seeds refine μNom,
        riskAdjustedMargin P β μ g ≤ riskAdjustedMargin P β μ gStar := by
  classical
  let pool := synthCertifyPool seeds refine μNom
  have hspec := Classical.choose_spec
    (pool.exists_max_image (fun g ↦ riskAdjustedMargin P β μ g) hpool)
  refine ⟨_, ?_, hspec.1, ?_, hspec.2⟩
  · dsimp only [synthSelectBest]
    split_ifs
    rfl
  · obtain ⟨_, hmin⟩ := mem_synthCertifyPool.mp hspec.1
    exact hmin

/-- Any selected grasp `gStar` returned by `synthSelectBest` inherits feasibility in `Gfeas`
when `refine` targets `Gfeas`, attains nominal force closure under full wrench span, and
guarantees probabilistic force closure with probability at least `β` whenever any grasp `g₀` in
the certified pool has positive `riskAdjustedMargin`. -/
theorem synthSelectBest_feasible_and_prob_isForceClosed {Ω Seed : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) {μ : Ω → ℝ}
    (hμ : Integrable μ P) (hμ_nn : 0 ≤ᵐ[P] μ) {S nh : ℕ}
    {seeds : Fin S → Seed} {refine : Seed → HardFingerGrasp nh} {μNom : ℝ}
    {Gfeas : Set (HardFingerGrasp nh)} (href : ∀ s, refine (seeds s) ∈ Gfeas)
    {gStar g₀ : HardFingerGrasp nh}
    (hbest : synthSelectBest P β μ seeds refine μNom = some gStar)
    (hg₀ : g₀ ∈ synthCertifyPool seeds refine μNom) (hpos₀ : 0 < riskAdjustedMargin P β μ g₀) :
    gStar ∈ Gfeas ∧ 0 < minWeightMargin gStar μNom ∧
      β ≤ P.real {ω | IsForceClosed gStar (μ ω)} := by
  classical
  have hpool : (synthCertifyPool seeds refine μNom).Nonempty := ⟨g₀, hg₀⟩
  obtain ⟨g', hbest', hg'_mem, hg'_min, hg'_max⟩ :=
    synthSelectBest_spec_of_nonempty P β μ seeds refine μNom hpool
  rw [hbest] at hbest'
  injection hbest' with heq
  subst heq
  obtain ⟨⟨s, rfl⟩, _⟩ := mem_synthCertifyPool.mp hg'_mem
  have hpos_star : 0 < riskAdjustedMargin P β μ (refine (seeds s)) :=
    hpos₀.trans_le (hg'_max g₀ hg₀)
  exact ⟨href s, hg'_min, prob_isForceClosed_ge_of_pos_riskAdjustedMargin hβ hμ hμ_nn hpos_star⟩

/-- Nominal Gaussian friction prior $\mathcal{N}(0.7, 0.1^2)$. -/
noncomputable def nominalFrictionPrior : Measure ℝ :=
  ProbabilityTheory.gaussianReal (7 / 10) ⟨(1 / 10) ^ 2, sq_nonneg _⟩

/-- Definitional unfolding of `nominalFrictionPrior`. -/
theorem nominalFrictionPrior_def :
    nominalFrictionPrior =
      ProbabilityTheory.gaussianReal (7 / 10) ⟨(1 / 10) ^ 2, sq_nonneg _⟩ := by rfl

/-- `nominalFrictionPrior` is a probability measure. -/
instance isProbabilityMeasure_nominalFrictionPrior :
    IsProbabilityMeasure nominalFrictionPrior := by
  change IsProbabilityMeasure (ProbabilityTheory.gaussianReal (7 / 10) (.mk _ (sq_nonneg _)))
  infer_instance

/-- The identity friction map is integrable under `nominalFrictionPrior`. -/
theorem integrable_id_nominalFrictionPrior : Integrable id nominalFrictionPrior := by
  change Integrable id (ProbabilityTheory.gaussianReal (7 / 10) (.mk _ (sq_nonneg _)))
  exact (ProbabilityTheory.memLp_id_gaussianReal 1).integrable le_rfl

/-- The mean of `nominalFrictionPrior` is `7 / 10`. -/
theorem integral_id_nominalFrictionPrior : ∫ x, x ∂nominalFrictionPrior = 7 / 10 := by
  change ∫ x, x ∂ProbabilityTheory.gaussianReal (7 / 10) (.mk _ (sq_nonneg _)) = 7 / 10
  exact ProbabilityTheory.integral_id_gaussianReal

/-- Adverse bimodal uniform-mixture friction prior
$0.5\,\mathcal{U}(0.7, 1.0) + 0.5\,\mathcal{U}(0.1, 0.3)$. -/
noncomputable def adverseFrictionPrior : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • TauCeti.Probability.uniformMeasure (7 / 10) 1 +
    (1 / 2 : ℝ≥0∞) • TauCeti.Probability.uniformMeasure (1 / 10) (3 / 10)

/-- Definitional unfolding of `adverseFrictionPrior`. -/
theorem adverseFrictionPrior_def :
    adverseFrictionPrior =
      (1 / 2 : ℝ≥0∞) • TauCeti.Probability.uniformMeasure (7 / 10) 1 +
        (1 / 2 : ℝ≥0∞) • TauCeti.Probability.uniformMeasure (1 / 10) (3 / 10) := by rfl

/-- `adverseFrictionPrior` is a probability measure. -/
instance isProbabilityMeasure_adverseFrictionPrior :
    IsProbabilityMeasure adverseFrictionPrior := by
  refine ⟨?_⟩
  have _ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num : (7 / 10 : ℝ) < 1)
  have _ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num : (1 / 10 : ℝ) < 3 / 10)
  simp only [adverseFrictionPrior_def, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  exact ENNReal.add_halves 1

/-- Friction is almost everywhere nonnegative under `adverseFrictionPrior`. -/
theorem adverseFrictionPrior_ae_nonneg : 0 ≤ᵐ[adverseFrictionPrior] id := by
  have h1 : ∀ᵐ x ∂TauCeti.Probability.uniformMeasure (7 / 10) 1, 0 ≤ x :=
    TauCeti.Probability.ae_mem_Ioc_uniformMeasure.mono fun x hx ↦
      le_trans (by norm_num) hx.1.le
  have h2 : ∀ᵐ x ∂TauCeti.Probability.uniformMeasure (1 / 10) (3 / 10), 0 ≤ x :=
    TauCeti.Probability.ae_mem_Ioc_uniformMeasure.mono fun x hx ↦
      le_trans (by norm_num) hx.1.le
  rw [Filter.EventuallyLE, ae_iff]
  change adverseFrictionPrior {x | ¬ (0 : ℝ) ≤ x} = 0
  rw [adverseFrictionPrior_def, add_apply, smul_apply, smul_apply, ae_iff.mp h1, ae_iff.mp h2]
  simp

/-- The identity friction map is integrable under `adverseFrictionPrior`. -/
theorem integrable_id_adverseFrictionPrior : Integrable id adverseFrictionPrior := by
  have h1 : Integrable id (TauCeti.Probability.uniformMeasure (7 / 10) 1) :=
    TauCeti.Probability.integrable_uniformMeasure
      (continuousOn_id.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
  have h2 : Integrable id (TauCeti.Probability.uniformMeasure (1 / 10) (3 / 10)) :=
    TauCeti.Probability.integrable_uniformMeasure
      (continuousOn_id.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
  rw [adverseFrictionPrior_def]
  exact (h1.smul_measure (by simp)).add_measure (h2.smul_measure (by simp))

private lemma cdf_adverseFrictionPrior (x : ℝ) :
    cdf adverseFrictionPrior x =
      (1 / 2 : ℝ) * cdf (TauCeti.Probability.uniformMeasure (7 / 10) 1) x +
        (1 / 2 : ℝ) * cdf (TauCeti.Probability.uniformMeasure (1 / 10) (3 / 10)) x := by
  have _ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num : (7 / 10 : ℝ) < 1)
  have _ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num : (1 / 10 : ℝ) < 3 / 10)
  rw [cdf_eq_real, cdf_eq_real, cdf_eq_real, Measure.real, Measure.real, Measure.real,
    adverseFrictionPrior_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _))
      (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul]
  simp only [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat]

private lemma cdf_adverseFrictionPrior_lt_seven_tenths {x : ℝ} (hx : x ≤ 7 / 10) :
    cdf adverseFrictionPrior x =
      if x ≤ 1 / 10 then 0 else if 3 / 10 ≤ x then 1 / 2 else (5 / 2) * (x - 1 / 10) := by
  rw [cdf_adverseFrictionPrior,
    TauCeti.Probability.cdf_uniformMeasure (by norm_num : (7 / 10 : ℝ) < 1) x,
    ite_eq_left_iff.mpr fun h ↦ absurd hx h, mul_zero, zero_add,
    TauCeti.Probability.cdf_uniformMeasure (by norm_num : (1 / 10 : ℝ) < 3 / 10) x]
  split_ifs with h1 h2
  · simp
  · norm_num
  · ring

private lemma quantile_adverseFrictionPrior_of_mem {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) (1 / 10)) :
    adverseFrictionPrior.quantile u = 1 / 10 + (2 / 5) * u := by
  set q : ℝ := 1 / 10 + (2 / 5) * u
  have hu1 : u < 1 := hu.2.trans (by norm_num)
  have hq_gt : 1 / 10 < q := by dsimp [q]; linarith [hu.1]
  have hq_lt : q < 3 / 10 := by dsimp [q]; linarith [hu.2]
  have hq_le : q ≤ 7 / 10 := hq_lt.le.trans (by norm_num)
  have hcdf_q : cdf adverseFrictionPrior q = u := by
    rw [cdf_adverseFrictionPrior_lt_seven_tenths hq_le,
      ite_eq_right_iff.mpr fun h ↦ absurd h hq_gt.not_ge,
      ite_eq_right_iff.mpr fun h ↦ absurd h hq_lt.not_ge]
    dsimp [q]; ring
  refine le_antisymm ((Measure.quantile_le_iff _ hu.1 hu1).mpr hcdf_q.symm.le) ?_
  by_contra hlt
  push Not at hlt
  set r := adverseFrictionPrior.quantile u
  have hle_cdf : u ≤ cdf adverseFrictionPrior r :=
    Measure.le_cdf_quantile adverseFrictionPrior hu1
  have hr_le : r ≤ 7 / 10 := (hlt.trans hq_lt).le.trans (by norm_num)
  rw [cdf_adverseFrictionPrior_lt_seven_tenths hr_le] at hle_cdf
  by_cases hr1 : r ≤ 1 / 10
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hr1 h] at hle_cdf
    exact hu.1.not_ge hle_cdf
  · have hr3 : ¬ (3 / 10 : ℝ) ≤ r := (hlt.trans hq_lt).not_ge
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr1,
      ite_eq_right_iff.mpr fun h ↦ absurd h hr3] at hle_cdf
    dsimp [q] at hlt
    linarith

/-- Exact risk-adjusted friction under `adverseFrictionPrior` at confidence level `β = 9 / 10`:
$v_{0.9} = 0.12 = 3 / 25$. -/
theorem riskAdjustedFriction_adverseFrictionPrior_nine_tenths :
    riskAdjustedFriction adverseFrictionPrior (9 / 10) id = 3 / 25 := by
  rw [riskAdjustedFriction_apply, rvLowerCVaR_apply, Measure.map_id, lowerCVaR_apply]
  have h1β : (1 : ℝ) - 9 / 10 = 1 / 10 := by norm_num
  rw [h1β]
  have hcongr : ∫ u in Set.Ioo (0 : ℝ) (1 / 10), adverseFrictionPrior.quantile u =
      ∫ u in Set.Ioo (0 : ℝ) (1 / 10), (1 / 10 + (2 / 5) * u) :=
    setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ quantile_adverseFrictionPrior_of_mem hu
  rw [hcongr, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 10),
    intervalIntegral.integral_add (f := fun _ ↦ (1 / 10 : ℝ)) (g := fun u ↦ (2 / 5 : ℝ) * u)
      intervalIntegrable_const ((continuous_const.mul continuous_id).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
  simp only [smul_eq_mul]
  norm_num

end SynthesisAndPriors

end Papers.arxiv_2607_25049

end
