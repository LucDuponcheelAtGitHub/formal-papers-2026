module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debashis Guha, "Consolidation-Expansion
   Operator Mechanics:A Unified Framework for Adaptive Learning", arXiv:2605.09968 (v2),
   https://arxiv.org/abs/2605.09968v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Process.Filtration
public import Papers.arxiv_2605_09968.DomainActorCriticSensitivity
public import Papers.arxiv_2605_09968.DomainBanditsSensitivity
public import Papers.arxiv_2605_09968.DomainRLMControl
public import Papers.arxiv_2605_09968.StateDependentStopping

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Process.Adapted
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Consolidation-Expansion Operator Mechanics: Noiseless Reduction, SGD Limit,
# and Non-Vacuity Witnesses

This module formalizes the noiseless effective-equilibrium reduction, the pure-SGD (`Q = id`) limit,
and joint intended-domain non-vacuity witnesses for `arXiv:2605.09968v2` (Debashis Guha,
*"Consolidation-Expansion Operator Mechanics: A Unified Framework for Adaptive Learning"*) inside
`namespace Papers.arxiv_2605_09968`.

## Main declarations

1. **Noiseless specialization of effective-equilibrium stopping**:
   - `stopping_at_effective_equilibrium_noiseless`: reduces `stopping_at_effective_equilibrium` to
     the noiseless high-probability stopping bound around a common fixed point `θStar`.
2. **Pure stochastic gradient descent limit**:
   - `sgd_orderGap_eq_zero`, `sgd_commutatorJacobian_eq_zero`, and
     `sgd_expectedCommutatorJacobian_eq_zero`: exact vanishing of the order-gap and pointwise /
     expected commutator Jacobians when consolidation is trivial (`Q = id`).
3. **Joint intended-domain non-vacuity witnesses**:
   - `isProbabilityMeasure_bool_dirac`, `integral_bool_dirac`, `boolUniformMeasure`,
     `isProbabilityMeasure_boolUniformMeasure`, `boolCoordFiltration`, `boolCoordFiltration_spec`,
     `stronglyAdapted_bool_opMechTrajectory`, and `stronglyMeasurable_bool_orderGap`: concrete
     `Bool` probability measures, shifted coordinate filtration, and measurability helpers.
   - `opmech_section4_joint_witness`: concrete 2D non-commuting contractive (`γ = 15 / 16 < 1`)
     noiseless OpMech system on the concrete infinite-product space satisfying global sensitivity
     (`μ_sens = 1 / 16 > 0`), `stopping_det_suboptimality`, and full high-probability
     `stopping_hp` (with `1 - δ ≤ μ.real G`).
   - `opmech_section4_noisy_joint_witness`: concrete 2D non-commuting contractive
     (`γ = 15 / 16 < 1`) genuinely noisy (`M_inf = σ_inf = 1 / 800 > 0`,
     `M_Q_inf = 1 / 400`, `θStarInf = (3 / 1000) • b 0 ≠ 0`) OpMech system on the concrete
     infinite-product space satisfying global order-gap sensitivity `μ_inf = 1 / 32 > 0` around
     `θStarInf` and discharging `stopping_at_effective_equilibrium` with `1 - δ ≤ μ.real G`.

## Source correspondence

- `opmech_foundations.tex` (`arXiv:2605.09968v2`):
  - Section 4.7 (`sec:theory_stopping`), Corollary `cor:stop_eff_eq` (noiseless reduction):
    `stopping_at_effective_equilibrium_noiseless`.
  - Section 5.3 (`sec:sgd`, lines 2220--2243): `sgd_orderGap_eq_zero`,
    `sgd_commutatorJacobian_eq_zero`, `sgd_expectedCommutatorJacobian_eq_zero`.
  - Sections 4.1--4.8: `opmech_section4_joint_witness` and `opmech_section4_noisy_joint_witness`.

## Formalization Notes

None (see `Papers/arxiv_2605_09968/ErrataCounterexamples.lean` for verified counterexamples).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2605_09968

/-! ### 1. Noiseless Specialization of Effective-Equilibrium Stopping -/

section NoiselessEffectiveEquilibrium

/-- Noiseless specialization of `stopping_at_effective_equilibrium`: when `θStar` is fixed by `Q`
and every `P e'`, setting `θStarInf = θStar` and `M_inf = σ_inf = M_Q_inf = 0` yields
`1 - δ ≤ μ.real (hpGoodEvent ...)` and the noiseless high-probability stopping bound around
`θStar`. -/
theorem stopping_at_effective_equilibrium_noiseless {X E Ω : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E]
    {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (μE : Measure E) [IsProbabilityMeasure μE] (Q : X → X) (P : E → X → X) (θStar : X)
    (hQ_fix : Q θStar = θStar) (hP_fix : ∀ e', P e' θStar = θStar)
    {ρ L r μ_sens ε δ : ℝ}
    (hρ0 : 0 ≤ ρ) (hL0 : 0 ≤ L) (hγ_pos : 0 < ρ * L) (hγ1 : ρ * L < 1)
    (hQ : ∀ θ₁ θ₂, ‖Q θ₁ - Q θ₂‖ ≤ ρ * ‖θ₁ - θ₂‖)
    (hP : ∀ e' θ₁ θ₂, ‖P e' θ₁ - P e' θ₂‖ ≤ L * ‖θ₁ - θ₂‖)
    (hμ : 0 < μ_sens)
    (hnondeg : ∀ x ∈ Metric.closedBall θStar r,
      μ_sens * ‖x - θStar‖ ≤ ∫ e', orderGap Q P x e' ∂μE)
    (hε0 : 0 < ε) (hcompat : ε / 4 ≤ r) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (θ : ℕ → Ω → X) (e : ℕ → Ω → E) (θ₀ : X)
    (hstep : ∀ t ω, θ (t + 1) ω = Q (P (e t ω) (θ t ω)))
    (hθ0 : ∀ ω, θ 0 ω = θ₀)
    (hθ_adapt : StronglyAdapted ℱ θ) (he_adapt : ∀ t, Measurable[ℱ (t + 1)] (e t))
    (he_indep : ∀ t, Indep (ℱ t) (MeasurableSpace.comap (e t) inferInstance) μ)
    (he_law : ∀ t, Measure.map (e t) μ = μE)
    (hogap_meas : StronglyMeasurable (fun p : X × E ↦ orderGap Q P p.1 p.2))
    {w : ℕ} (hw : 0 < w)
    (hw_cond : 8 * (hpEnvelope ‖θ₀ - θStar‖ ρ L 0) ^ 2 / ε ^ 2 *
      Real.log (2 * ((w + hpStopSteps ‖θ₀ - θStar‖ ε ρ L 0 : ℕ) : ℝ) / δ) ≤ w) :
    let K := hpEnvelope ‖θ₀ - θStar‖ ρ L 0
    let T₀ := w + hpStopSteps ‖θ₀ - θStar‖ ε ρ L 0
    let η := hpConcentrationRadius K w T₀ δ
    let g := fun s ω ↦ ∫ e', orderGap Q P (θ s ω) e' ∂μE
    let t₀ := w + containmentTime ‖θ₀ - θStar‖ r ρ 0 (ρ * L)
    1 - δ ≤ μ.real (hpGoodEvent Q P θ e g w T₀ η) ∧
    (∀ᵐ ω ∂μ, ω ∈ hpGoodEvent Q P θ e g w T₀ η →
      let hatTau := stoppingTimeFrom t₀ (fun t ↦ empiricalOrderGapWindow Q P θ e t w ω) ε
      t₀ ≤ hatTau ∧ hatTau ≤ T₀ ∧ empiricalOrderGapWindow Q P θ e hatTau w ω ≤ ε ∧
      (1 / (w : ℝ)) * ∑ s ∈ Finset.Ico (hatTau - w) hatTau, ‖θ s ω - θStar‖ ≤
        (ε + η) / μ_sens ∧
      ‖θ hatTau ω - θStar‖ ≤ (ε + η) / μ_sens) := by
  have hT_fix : ∫ e', Q (P e' θStar) ∂μE = θStar := by
    simp_rw [hP_fix, hQ_fix]
    rw [integral_const, probReal_univ, one_smul]
  have hQP_int : Integrable (fun e' ↦ Q (P e' θStar)) μE := by
    simp_rw [hP_fix, hQ_fix]; exact integrable_const θStar
  have hW_int : Integrable (fun e' ↦ ‖P e' θStar - θStar‖) μE := by
    simp_rw [hP_fix, sub_self, norm_zero]; exact integrable_const (0 : ℝ)
  have hW_exp : ∫ e', ‖P e' θStar - θStar‖ ∂μE ≤ 0 := by
    simp_rw [hP_fix, sub_self, norm_zero, integral_zero]; exact le_rfl
  have hW_bound : ∀ᵐ e' ∂μE, ‖P e' θStar - θStar‖ ≤ 0 :=
    Eventually.of_forall fun e' ↦ by simp [hP_fix e']
  have hQ_inf : ∀ e', ‖Q (P e' θStar) - θStar‖ ≤ ρ * 0 := fun e' ↦ by
    simp [hP_fix e', hQ_fix]
  have hfloor0 : boundedNoiseFloor ρ L 0 = 0 := by
    rw [boundedNoiseFloor_def]; ring
  have hε' : boundedNoiseFloor ρ L 0 < ε := by rwa [hfloor0]
  have hcompat' : ρ * 0 / (1 - ρ * L) + (ε - boundedNoiseFloor ρ L 0) / 4 ≤ r := by
    rw [hfloor0]; simpa using hcompat
  have hw_cond' : 8 * (hpEnvelope ‖θ₀ - θStar‖ ρ L 0) ^ 2 /
      (ε - boundedNoiseFloor ρ L 0) ^ 2 *
      Real.log (2 * ((w + hpStopSteps ‖θ₀ - θStar‖ ε ρ L 0 : ℕ) : ℝ) / δ) ≤ w := by
    simpa [hfloor0] using hw_cond
  obtain ⟨hprob, hmain⟩ := stopping_at_effective_equilibrium μ ℱ μE Q P θStar hT_fix
    hρ0 hL0 hγ_pos hγ1 hQ hP hQP_int hW_int hW_exp hW_bound hQ_inf
    (by norm_num : (0 : ℝ) + 0 ≤ 0) hμ hnondeg hε' hcompat' hδ0 hδ1 θ e θ₀ hstep hθ0
    hθ_adapt he_adapt he_indep he_law hogap_meas hw hw_cond'
  refine ⟨hprob, ?_⟩
  dsimp only at hmain ⊢
  filter_upwards [hmain] with ω hω hgood
  obtain ⟨h0, h1, hwin, h2, h3⟩ := hω hgood
  have hzero : ρ * 0 / (1 - ρ * L) = 0 := by ring
  rw [hzero, add_zero] at h3
  exact ⟨h0, h1, hwin, h2, h3⟩

end NoiselessEffectiveEquilibrium

/-! ### 2. Pure Stochastic Gradient Descent Limit (`Q = id`) -/

section SGDLimit

/-- **Pure SGD / Robbins--Monro limit**: when consolidation is trivial (`Q = id`), `Q` and `P_e`
commute identically, so the order-gap vanishes everywhere. -/
theorem sgd_orderGap_eq_zero {X E : Type*} [PseudoMetricSpace X] (P : E → X → X) (θ : X) (e : E) :
    orderGap id P θ e = 0 := by
  rw [orderGap_def, id_eq, id_eq, dist_self]

/-- **Pure SGD commutator vanishing**: when `Q = id`, the pointwise commutator Jacobian vanishes
identically for every update operator `P_e` and state `θ₀`. -/
theorem sgd_commutatorJacobian_eq_zero {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (P : E → X → X) (θ₀ : X) (e : E) :
    commutatorJacobian (fderiv ℝ (id : X → X) θ₀) (fderiv ℝ (P e) θ₀) = 0 := by
  ext x
  rw [commutatorJacobian_apply, fderiv_id, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.id_apply, sub_self, zero_apply]

/-- **Pure SGD expected commutator vanishing**: when `Q = id`, the expected commutator Jacobian
`barΣ` vanishes identically, showing that standard SGD without nontrivial consolidation has zero
first-order commutator observability. -/
theorem sgd_expectedCommutatorJacobian_eq_zero {X E : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace E]
    (P : E → X → X) (θ₀ : X) (μE : Measure E)
    (h_int : ∀ x, Integrable
      (fun e ↦ commutatorJacobian (fderiv ℝ (id : X → X) θ₀) (fderiv ℝ (P e) θ₀) x) μE)
    (h_bound : ∃ C : ℝ, ∀ x,
      ‖∫ e, commutatorJacobian (fderiv ℝ (id : X → X) θ₀) (fderiv ℝ (P e) θ₀) x ∂μE‖ ≤ C * ‖x‖) :
    expectedCommutatorJacobian id P θ₀ μE h_int h_bound = 0 := by
  ext x
  rw [expectedCommutatorJacobian_apply]
  have hpt : ∀ e, commutatorJacobian (fderiv ℝ (id : X → X) θ₀) (fderiv ℝ (P e) θ₀) x = 0 :=
    fun e ↦ by rw [sgd_commutatorJacobian_eq_zero, zero_apply]
  simp_rw [hpt]
  rw [integral_zero, zero_apply]

end SGDLimit

/-! ### 3. Joint Intended-Domain Non-Vacuity Witnesses -/

section JointWitness

/-- Any two-point Dirac mixture `p • δ_true + q • δ_false` on `Bool` with `p + q = 1` is a
probability measure. -/
lemma isProbabilityMeasure_bool_dirac (p q : ℝ≥0∞) (hpq : p + q = 1) :
    IsProbabilityMeasure (p • Measure.dirac true + q • Measure.dirac false) := by
  refine ⟨?_⟩
  simp [add_apply, smul_apply, hpq]

/-- Bochner integral formula against a finite two-point Dirac mixture on `Bool`. -/
lemma integral_bool_dirac (p q : ℝ≥0∞) (hp : p ≠ ∞) (hq : q ≠ ∞) (f : Bool → ℝ) :
    ∫ c, f c ∂(p • Measure.dirac true + q • Measure.dirac false) =
      p.toReal * f true + q.toReal * f false := by
  have : IsFiniteMeasure (p • Measure.dirac true) := by
    refine ⟨?_⟩
    simp [smul_apply, lt_top_iff_ne_top, hp]
  have : IsFiniteMeasure (q • Measure.dirac false) := by
    refine ⟨?_⟩
    simp [smul_apply, lt_top_iff_ne_top, hq]
  rw [integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    smul_eq_mul, smul_eq_mul]

/-- Uniform probability measure `(1 / 2) δ_true + (1 / 2) δ_false` on `Bool`. -/
noncomputable def boolUniformMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

/-- Definitional unfolding of `boolUniformMeasure`. -/
theorem boolUniformMeasure_def :
    boolUniformMeasure =
      (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false := by
  rw [boolUniformMeasure]

/-- `boolUniformMeasure` is a probability measure. -/
theorem isProbabilityMeasure_boolUniformMeasure :
    IsProbabilityMeasure boolUniformMeasure := by
  refine isProbabilityMeasure_bool_dirac _ _ ?_
  rw [ENNReal.div_add_div_same, show (1 : ℝ≥0∞) + 1 = 2 by norm_num]
  exact ENNReal.div_self (by norm_num) (by simp)

/-- Shifted coordinate filtration `ℱ t = ⨆ s < t, comap (ω ↦ ω s)` on `ℕ → Bool`. -/
def boolCoordFiltration : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)) where
  seq t := ⨆ s ∈ {k : ℕ | k < t},
    MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω s) inferInstance
  mono' _ _ hij := iSup₂_le fun s hs ↦
    le_iSup_of_le s (le_iSup_of_le (lt_of_lt_of_le hs hij) le_rfl)
  le' _ := iSup₂_le fun s _ ↦ (measurable_pi_apply s).comap_le

/-- Coordinate stream specification for `Measure.infinitePi (fun _ ↦ boolUniformMeasure)`:
establishes probability measure, `ℱ (t + 1)`-adaptedness, independence of `e t` from `ℱ t`, and
marginal law `boolUniformMeasure`. -/
lemma boolCoordFiltration_spec :
    let μ : Measure (ℕ → Bool) := Measure.infinitePi (fun _ ↦ boolUniformMeasure)
    let e : ℕ → (ℕ → Bool) → Bool := fun t ω ↦ ω t
    IsProbabilityMeasure μ ∧
    (∀ t, Measurable[boolCoordFiltration (t + 1)] (e t)) ∧
    (∀ t, Indep (boolCoordFiltration t) (MeasurableSpace.comap (e t) inferInstance) μ) ∧
    (∀ t, Measure.map (e t) μ = boolUniformMeasure) := by
  have := isProbabilityMeasure_boolUniformMeasure
  let μ : Measure (ℕ → Bool) := Measure.infinitePi (fun _ ↦ boolUniformMeasure)
  let e : ℕ → (ℕ → Bool) → Bool := fun t ω ↦ ω t
  have hi : iIndepFun e μ := iIndepFun_infinitePi (fun _ ↦ measurable_id)
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · intro t
    change Measurable[boolCoordFiltration (t + 1)] (e t)
    exact measurable_iff_comap_le.mpr
      (le_iSup_of_le t (le_iSup_of_le (Nat.lt_succ_self t) le_rfl))
  · intro t
    have hdisj : Disjoint {k : ℕ | k < t} {t} := by simp [Set.disjoint_singleton_right]
    have hind := indep_iSup_of_disjoint (fun s ↦ (measurable_pi_apply s).comap_le) hi.iIndep hdisj
    simpa [boolCoordFiltration, e, iSup_singleton] using hind
  · intro t
    exact Measure.infinitePi_map_eval _ t

/-- Strong adaptedness of `opMechTrajectory Q P` with respect to `boolCoordFiltration` when `Q` and
`P c` are continuous on a second-countable Borel normed space. -/
lemma stronglyAdapted_bool_opMechTrajectory {X : Type*}
    [NormedAddCommGroup X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    (Q : X → X) (P : Bool → X → X) (hQ_cont : Continuous Q) (hP_cont : ∀ c, Continuous (P c))
    (e : ℕ → (ℕ → Bool) → Bool)
    (he_adapt : ∀ t, Measurable[boolCoordFiltration (t + 1)] (e t)) (θ₀ : X) :
    StronglyAdapted boolCoordFiltration
      (fun t ω ↦ opMechTrajectory Q P (fun k ↦ e k ω) θ₀ t) := by
  intro t
  induction t with
  | zero =>
    change StronglyMeasurable[boolCoordFiltration 0] (fun _ ↦ θ₀)
    exact stronglyMeasurable_const
  | succ t ih =>
    have he_t : Measurable[boolCoordFiltration (t + 1)] (e t) := he_adapt t
    have hθ_t : Measurable[boolCoordFiltration (t + 1)]
        (fun ω ↦ opMechTrajectory Q P (fun k ↦ e k ω) θ₀ t) :=
      ih.measurable.mono (boolCoordFiltration.mono (Nat.le_succ t)) le_rfl
    have hcomp : ∀ c : Bool, StronglyMeasurable (fun x : X ↦ Q (P c x)) :=
      fun c ↦ (hQ_cont.comp (hP_cont c)).stronglyMeasurable
    have hstep : (fun ω ↦ opMechTrajectory Q P (fun k ↦ e k ω) θ₀ (t + 1)) =
        fun ω ↦ if e t ω = true then Q (P true (opMechTrajectory Q P (fun k ↦ e k ω) θ₀ t))
          else Q (P false (opMechTrajectory Q P (fun k ↦ e k ω) θ₀ t)) := by
      ext ω
      rw [opMechTrajectory_succ]
      cases h : e t ω <;> simp
    change StronglyMeasurable[boolCoordFiltration (t + 1)]
      (fun ω ↦ opMechTrajectory Q P (fun k ↦ e k ω) θ₀ (t + 1))
    rw [hstep]
    refine StronglyMeasurable.ite (he_t (measurableSet_singleton true)) ?_ ?_
    · exact (hcomp true).comp_measurable hθ_t
    · exact (hcomp false).comp_measurable hθ_t

/-- Joint strong measurability of `(x, c) ↦ orderGap Q P x c` on `X × Bool` when `Q` and `P c` are
continuous on a Borel normed space. -/
lemma stronglyMeasurable_bool_orderGap {X : Type*}
    [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X]
    (Q : X → X) (P : Bool → X → X) (hQ_cont : Continuous Q) (hP_cont : ∀ c, Continuous (P c)) :
    StronglyMeasurable (fun p : X × Bool ↦ orderGap Q P p.1 p.2) := by
  let f : Bool → X → ℝ := fun c y ↦ orderGap Q P y c
  have hf_cont : ∀ c : Bool, Continuous (f c) := fun c ↦ by
    dsimp only [f]; simp_rw [orderGap_eq_norm]
    exact ((hQ_cont.comp (hP_cont c)).sub ((hP_cont c).comp hQ_cont)).norm
  have hcont : Continuous (fun p : X × Bool ↦ orderGap Q P p.1 p.2) := by
    have hp : Continuous (fun p : Bool × X ↦ f p.1 p.2) :=
      continuous_prod_of_discrete_left.mpr hf_cont
    exact hp.comp continuous_swap
  exact hcont.stronglyMeasurable

/-- **Joint intended-domain non-vacuity witness (noiseless regime)**: on the concrete infinite-
product probability space `μ = infinitePi (fun _ ↦ boolUniformMeasure)` over `Ω = ℕ → Bool`,
constructs a non-commuting 2D consolidation-expansion system on `EuclideanSpace ℝ (Fin 2)` that
simultaneously satisfies `Q`-contraction (`ρ = 3 / 4`), `P`-Lipschitz (`L = 5 / 4`,
`γ = 15 / 16 < 1`), global linear order-gap sensitivity (`μ_sens = 1 / 16 > 0`),
`stopping_det_suboptimality`, and the full high-probability stopping theorem `stopping_hp`
including `1 - δ ≤ μ.real (hpGoodEvent ...)`. -/
theorem opmech_section4_joint_witness :
    let Ω := ℕ → Bool
    let μ : Measure Ω := Measure.infinitePi (fun _ ↦ boolUniformMeasure)
    let e : ℕ → Ω → Bool := fun t ω ↦ ω t
    ∃ (Q : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (P : Bool → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (θStar : EuclideanSpace ℝ (Fin 2)) (ρ L r μ_sens ε δ : ℝ) (w : ℕ),
      IsProbabilityMeasure μ ∧
      0 ≤ ρ ∧ 0 ≤ L ∧ 0 < ρ * L ∧ ρ * L < 1 ∧ 0 < r ∧ 0 < μ_sens ∧ 0 < ε ∧ 0 < δ ∧ 0 < w ∧
      Q θStar = θStar ∧ (∀ c, P c θStar = θStar) ∧
      (∀ θ₁ θ₂, ‖Q θ₁ - Q θ₂‖ ≤ ρ * ‖θ₁ - θ₂‖) ∧
      (∀ c θ₁ θ₂, ‖P c θ₁ - P c θ₂‖ ≤ L * ‖θ₁ - θ₂‖) ∧
      (∀ x ∈ Metric.closedBall θStar r,
        μ_sens * ‖x - θStar‖ ≤ ∫ c, orderGap Q P x c ∂boolUniformMeasure) ∧
      (∀ θ₀ : EuclideanSpace ℝ (Fin 2), ‖θ₀ - θStar‖ ≤ 1 →
        let θ : ℕ → Ω → EuclideanSpace ℝ (Fin 2) :=
          fun t ω ↦ opMechTrajectory Q P (fun k ↦ e k ω) θ₀ t
        let K := hpEnvelope ‖θ₀ - θStar‖ ρ L 0
        let T₀ := w + hpStopSteps ‖θ₀ - θStar‖ ε ρ L 0
        let η := hpConcentrationRadius K w T₀ δ
        let g := fun s ω ↦ ∫ c, orderGap Q P (θ s ω) c ∂boolUniformMeasure
        let t₀ := w + containmentTime ‖θ₀ - θStar‖ r ρ 0 (ρ * L)
        1 - δ ≤ μ.real (hpGoodEvent Q P θ e g w T₀ η) ∧
        (∀ᵐ ω ∂μ, ‖θ (stoppingTimeFrom t₀
            (fun t ↦ expectedOrderGapWindow Q P boolUniformMeasure θ t w ω) ε) ω - θStar‖ ≤
            ε / μ_sens) ∧
        (∀ᵐ ω ∂μ, ω ∈ hpGoodEvent Q P θ e g w T₀ η →
          let hatTau := stoppingTimeFrom t₀ (fun t ↦ empiricalOrderGapWindow Q P θ e t w ω) ε
          t₀ ≤ hatTau ∧ hatTau ≤ T₀ ∧ empiricalOrderGapWindow Q P θ e hatTau w ω ≤ ε ∧
          (1 / (w : ℝ)) * ∑ s ∈ Finset.Ico (hatTau - w) hatTau, ‖θ s ω - θStar‖ ≤
            (ε + η) / μ_sens ∧
          ‖θ hatTau ω - θStar‖ ≤ (ε + η) / μ_sens)) := by
  intro Ω μ e
  have := isProbabilityMeasure_boolUniformMeasure
  obtain ⟨hμ_prob, he_adapt, he_indep, he_law⟩ := boolCoordFiltration_spec
  have he_meas : ∀ t, AEMeasurable (e t) μ :=
    fun t ↦ ((he_adapt t).mono (boolCoordFiltration.le (t + 1)) le_rfl).aemeasurable
  let X₂ := EuclideanSpace ℝ (Fin 2)
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let M : Submodule ℝ X₂ := Submodule.span ℝ {b 0}
  let Q_op : X₂ →L[ℝ] X₂ := (3 / 4 : ℝ) • M.starProjection + (1 / 2 : ℝ) • Mᗮ.starProjection
  let R_skew : X₂ →L[ℝ] X₂ :=
    (1 / 4 : ℝ) • ((innerSL ℝ (b 0)).smulRight (b 1) - (innerSL ℝ (b 1)).smulRight (b 0))
  let e_add : Bool → X₂ →L[ℝ] X₂ := fun c ↦ if c = true then R_skew else -R_skew
  let P : Bool → X₂ → X₂ := fun c ↦ rlmLinearExpansion 0 (e_add c)
  have hb0_orth : ⟪b 0, b 1⟫ = 0 := b.orthonormal.inner_eq_zero (by decide)
  have hQ_lip : ∀ S₁ S₂ : X₂, ‖Q_op S₁ - Q_op S₂‖ ≤ (3 / 4 : ℝ) * ‖S₁ - S₂‖ := fun S₁ S₂ ↦ by
    rw [← map_sub]
    set x := S₁ - S₂
    have horth : ⟪(3 / 4 : ℝ) • M.starProjection x, (1 / 2 : ℝ) • Mᗮ.starProjection x⟫ = 0 := by
      rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        M.inner_right_of_mem_orthogonal (M.starProjection_apply_mem x)
          (Mᗮ.starProjection_apply_mem x), mul_zero, mul_zero]
    have hsq : ‖Q_op x‖ ^ 2 ≤ ((3 / 4 : ℝ) * ‖x‖) ^ 2 := by
      change ‖(3 / 4 : ℝ) • M.starProjection x + (1 / 2 : ℝ) • Mᗮ.starProjection x‖ ^ 2 ≤ _
      rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth, ← sq, ← sq,
        norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num), Real.norm_of_nonneg (by norm_num)]
      have h1 : ((3 / 4 : ℝ) * ‖M.starProjection x‖) ^ 2 =
          (9 / 16 : ℝ) * ‖M.starProjection x‖ ^ 2 := by ring
      have h2 : ((1 / 2 : ℝ) * ‖Mᗮ.starProjection x‖) ^ 2 ≤
          (9 / 16 : ℝ) * ‖Mᗮ.starProjection x‖ ^ 2 := by nlinarith [sq_nonneg ‖Mᗮ.starProjection x‖]
      have h3 : ((3 / 4 : ℝ) * ‖x‖) ^ 2 = (9 / 16 : ℝ) * ‖x‖ ^ 2 := by ring
      rw [h1, h3, M.norm_sq_eq_add_norm_sq_starProjection x]; linarith
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hR_coord : ∀ x : X₂,
      R_skew x 0 = -(1 / 4 : ℝ) * x 1 ∧ R_skew x 1 = (1 / 4 : ℝ) * x 0 := fun x ↦ by
    have h01 : (b 0 : X₂) 0 = 1 ∧ (b 0 : X₂) 1 = 0 := by simp [b, EuclideanSpace.basisFun_apply]
    have h10 : (b 1 : X₂) 0 = 0 ∧ (b 1 : X₂) 1 = 1 := by simp [b, EuclideanSpace.basisFun_apply]
    have hi0 : ⟪b 0, x⟫ = x 0 := EuclideanSpace.basisFun_inner (Fin 2) ℝ x 0
    have hi1 : ⟪b 1, x⟫ = x 1 := EuclideanSpace.basisFun_inner (Fin 2) ℝ x 1
    refine ⟨?_, ?_⟩
    · have h0 : R_skew x 0 = (1 / 4 : ℝ) * (x 0 * (b 1 : X₂) 0 - x 1 * (b 0 : X₂) 0) := by
        simp only [R_skew, hi0, hi1, smul_apply, sub_apply, ContinuousLinearMap.smulRight_apply,
          innerSL_apply_apply]
        rfl
      rw [h0, h01.1, h10.1]; ring
    · have h1 : R_skew x 1 = (1 / 4 : ℝ) * (x 0 * (b 1 : X₂) 1 - x 1 * (b 0 : X₂) 1) := by
        simp only [R_skew, hi0, hi1, smul_apply, sub_apply, ContinuousLinearMap.smulRight_apply,
          innerSL_apply_apply]
        rfl
      rw [h1, h01.2, h10.2]; ring
  have hR_norm : ∀ x : X₂, ‖R_skew x‖ = (1 / 4 : ℝ) * ‖x‖ := fun x ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two, (hR_coord x).1, (hR_coord x).2]
    simp only [Real.norm_eq_abs, sq_abs]; ring
  have hP_lip : ∀ c S₁ S₂, ‖P c S₁ - P c S₂‖ ≤ (5 / 4 : ℝ) * ‖S₁ - S₂‖ := fun c S₁ S₂ ↦ by
    have hec : ‖e_add c‖ ≤ 1 / 4 := by
      have hR : ‖R_skew‖ ≤ 1 / 4 :=
        ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ (hR_norm x).le
      dsimp only [e_add]; split_ifs <;> [exact hR; simpa using hR]
    exact (norm_rlmLinearExpansion_sub_le 0 (e_add c) S₁ S₂).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have hP_cont : ∀ c, Continuous (P c) := fun c ↦ by
    let K : ℝ≥0 := ⟨5 / 4, by norm_num⟩
    refine LipschitzWith.continuous (K := K) fun x y ↦ ?_
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ENNReal.coe_nnreal_eq,
      show (K : ℝ) = 5 / 4 from rfl, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 5 / 4)]
    exact ENNReal.ofReal_le_ofReal (hP_lip c x y)
  have hogap_pt : ∀ x : X₂, ∀ c : Bool, orderGap (⇑Q_op) P x c = (1 / 16 : ℝ) * ‖x‖ := by
    intro x c
    rw [orderGap_eq_norm]
    have hlin : Q_op (P c x) - P c (Q_op x) = commutatorJacobian Q_op (e_add c) x := by
      simp only [P, rlmLinearExpansion_def, sub_zero, zero_add, map_add,
        ContinuousLinearMap.id_apply, commutatorJacobian_apply, add_apply]
      abel
    have hQ_eq : Q_op =
        (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ X₂ + (1 / 4 : ℝ) • M.starProjection :=
      ContinuousLinearMap.ext fun y ↦ by
        have hid := M.starProjection_add_starProjection_orthogonal y
        simp only [Q_op, add_apply, smul_apply, ContinuousLinearMap.id_apply]
        have hsmul : (1 / 2 : ℝ) • y =
            (1 / 2 : ℝ) • (M.starProjection y + Mᗮ.starProjection y) := by rw [hid]
        rw [hsmul, smul_add]; module
    have hcomm_eq : commutatorJacobian Q_op R_skew x =
        (1 / 4 : ℝ) • commutatorJacobian M.starProjection R_skew x := by
      rw [hQ_eq]
      simp only [commutatorJacobian_apply, add_apply, smul_apply, ContinuousLinearMap.id_apply,
        map_add, map_smul, smul_sub]
      module
    have hP_b0 : M.starProjection (b 0) = b 0 :=
      M.starProjection_eq_self_iff.mpr (Submodule.subset_span (Set.mem_singleton _))
    have hP_b1 : M.starProjection (b 1) = 0 := by
      rw [M.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal]
      intro u hu; rw [Submodule.mem_span_singleton] at hu; obtain ⟨c', rfl⟩ := hu
      rw [inner_smul_left, RCLike.conj_to_real, hb0_orth, mul_zero]
    have hrepr : ∀ y : X₂, y = ⟪b 0, y⟫ • b 0 + ⟪b 1, y⟫ • b 1 := fun y ↦ by
      have hr := b.sum_repr' y; rw [Fin.sum_univ_two] at hr; exact hr.symm
    have hPx : M.starProjection x = x 0 • b 0 := by
      conv_lhs => rw [hrepr x, map_add, map_smul, map_smul, hP_b0, hP_b1, smul_zero, add_zero]
      rw [EuclideanSpace.basisFun_inner (Fin 2) ℝ x 0]
    have hPRx : M.starProjection (R_skew x) = (-(1 / 4 : ℝ) * x 1) • b 0 := by
      conv_lhs => rw [hrepr (R_skew x), map_add, map_smul, map_smul, hP_b0, hP_b1, smul_zero,
        add_zero]
      rw [EuclideanSpace.basisFun_inner (Fin 2) ℝ (R_skew x) 0, (hR_coord x).1]
    have hRb0 : R_skew (b 0) = (1 / 4 : ℝ) • b 1 := by simp [R_skew, b.norm_eq_one 0]
    have hRPx : R_skew (M.starProjection x) = ((1 / 4 : ℝ) * x 0) • b 1 := by
      rw [hPx, map_smul, hRb0, smul_smul]; ring_nf
    have hinner_sq : ‖commutatorJacobian M.starProjection R_skew x‖ ^ 2 =
        ((1 / 4 : ℝ) * ‖x‖) ^ 2 := by
      rw [commutatorJacobian_apply, hPRx, hRPx, mul_pow, EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      have h01 : (b 0 : X₂) 0 = 1 ∧ (b 0 : X₂) 1 = 0 := by
        simp [b, EuclideanSpace.basisFun_apply]
      have h10 : (b 1 : X₂) 0 = 0 ∧ (b 1 : X₂) 1 = 1 := by
        simp [b, EuclideanSpace.basisFun_apply]
      have hc0 : ((-(1 / 4 : ℝ) * x 1) • b 0 - ((1 / 4 : ℝ) * x 0) • b 1) 0 =
          (-(1 / 4 : ℝ) * x 1) * (b 0 : X₂) 0 - ((1 / 4 : ℝ) * x 0) * (b 1 : X₂) 0 := rfl
      have hc1 : ((-(1 / 4 : ℝ) * x 1) • b 0 - ((1 / 4 : ℝ) * x 0) • b 1) 1 =
          (-(1 / 4 : ℝ) * x 1) * (b 0 : X₂) 1 - ((1 / 4 : ℝ) * x 0) * (b 1 : X₂) 1 := rfl
      simp only [Real.norm_eq_abs, sq_abs, hc0, hc1, h01.1, h01.2, h10.1, h10.2]
      ring
    have hR_comm : ‖commutatorJacobian Q_op R_skew x‖ = (1 / 16 : ℝ) * ‖x‖ := by
      rw [hcomm_eq, norm_smul, Real.norm_of_nonneg (by norm_num),
        (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hinner_sq]
      ring
    rw [hlin]; dsimp only [e_add]; split_ifs
    · exact hR_comm
    · have hneg : commutatorJacobian Q_op (-R_skew) x = -commutatorJacobian Q_op R_skew x := by
        simp [commutatorJacobian_apply]; abel
      rw [hneg, norm_neg]; exact hR_comm
  have hsens : ∀ x : X₂,
      (1 / 16 : ℝ) * ‖x - 0‖ ≤ ∫ c, orderGap (⇑Q_op) P x c ∂boolUniformMeasure := by
    intro x
    simp_rw [hogap_pt, sub_zero]
    rw [integral_const, probReal_univ, one_smul]
  refine ⟨⇑Q_op, P, 0, 3 / 4, 5 / 4, 1, 1 / 16, 1 / 10, 1 / 4, 1000000,
    hμ_prob, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by omega, by simp, fun c ↦ by simp [P],
    hQ_lip, hP_lip, fun x _ ↦ hsens x, ?_⟩
  intro θ₀ hR0 θ K T₀ η g t₀
  have hfloor0 : boundedNoiseFloor (3 / 4 : ℝ) (5 / 4 : ℝ) 0 = 0 := by
    rw [boundedNoiseFloor_def]; ring
  have hK_le : K ≤ 15 / 8 := by
    dsimp only [K]; rw [hpEnvelope_def]; nlinarith [norm_nonneg (θ₀ - 0)]
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hT₀_le : hpStopSteps ‖θ₀ - 0‖ (1 / 10 : ℝ) (3 / 4 : ℝ) (5 / 4 : ℝ) 0 ≤ 120 := by
    rw [sub_zero] at hR0 ⊢
    rw [hpStopSteps_def, hfloor0, sub_zero]
    split_ifs with h1 h2
    · omega
    · norm_num at h2
    · refine Nat.ceil_le.mpr ?_
      have hpos : 0 < 4 * ‖θ₀‖ / (1 / 10 : ℝ) := div_pos (by linarith) (by norm_num)
      have hnum_le : Real.log (4 * ‖θ₀‖ / (1 / 10 : ℝ)) ≤ Real.log 40 :=
        Real.log_le_log hpos (by linarith)
      have hden_ge : (1 / 20 : ℝ) ≤ Real.log (1 / ((3 / 4 : ℝ) * (5 / 4 : ℝ))) := by
        have h16 : (1 : ℝ) / ((3 / 4 : ℝ) * (5 / 4 : ℝ)) = 16 / 15 := by norm_num
        rw [h16]
        linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 16 / 15)]
      have h40_le : Real.log 40 ≤ 6 := by
        have h40_lt : (40 : ℝ) ≤ Real.exp 1 ^ 6 := by
          calc (40 : ℝ) ≤ (2 : ℝ) ^ 6 := by norm_num
            _ ≤ Real.exp 1 ^ 6 := pow_le_pow_left₀ (by norm_num) he2 6
        have hl := Real.log_le_log (by norm_num) h40_lt
        rw [Real.log_pow, Real.log_exp] at hl
        norm_num at hl
        exact hl
      calc Real.log (4 * ‖θ₀‖ / (1 / 10 : ℝ)) / Real.log (1 / ((3 / 4 : ℝ) * (5 / 4 : ℝ)))
          ≤ 6 / (1 / 20 : ℝ) :=
            div_le_div₀ (by norm_num) (hnum_le.trans h40_le) (by norm_num) hden_ge
        _ = 120 := by norm_num
  have hw_cond : 8 * K ^ 2 / (1 / 10 - boundedNoiseFloor (3 / 4 : ℝ) (5 / 4 : ℝ) 0) ^ 2 *
      Real.log (2 * ((T₀ : ℕ) : ℝ) / (1 / 4 : ℝ)) ≤ (1000000 : ℕ) := by
    set N := hpStopSteps ‖θ₀ - 0‖ (1 / 10 : ℝ) (3 / 4 : ℝ) (5 / 4 : ℝ) 0
    rw [hfloor0, sub_zero]
    have hK0 : 0 ≤ K := by
      dsimp only [K]; rw [hpEnvelope_def]; positivity
    have hsq : K ^ 2 ≤ (15 / 8 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hK0 hK_le 2
    have harg_le : 2 * ((1000000 + N : ℕ) : ℝ) / (1 / 4 : ℝ) ≤ 9000000 := by
      have hcast : ((1000000 + N : ℕ) : ℝ) ≤ 1000120 := by
        exact_mod_cast Nat.add_le_add_left hT₀_le 1000000
      linarith
    have hlog_le : Real.log (2 * ((1000000 + N : ℕ) : ℝ) / (1 / 4 : ℝ)) ≤ 24 := by
      have h9_lt : (9000000 : ℝ) ≤ Real.exp 1 ^ 24 := by
        calc (9000000 : ℝ) ≤ (2 : ℝ) ^ 24 := by norm_num
          _ ≤ Real.exp 1 ^ 24 := pow_le_pow_left₀ (by norm_num) he2 24
      have hl := Real.log_le_log (by positivity) (harg_le.trans h9_lt)
      rw [Real.log_pow, Real.log_exp, mul_one, Nat.cast_ofNat] at hl
      exact hl
    have hpref : 8 * K ^ 2 / (1 / 10 : ℝ) ^ 2 ≤ 3000 := by
      calc 8 * K ^ 2 / (1 / 10 : ℝ) ^ 2
          ≤ 8 * (15 / 8 : ℝ) ^ 2 / (1 / 10 : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num)) (by norm_num)
        _ ≤ 3000 := by norm_num
    have hlog_nn : 0 ≤ Real.log (2 * ((1000000 + N : ℕ) : ℝ) / (1 / 4 : ℝ)) := by
      refine Real.log_nonneg ?_
      have : (1 : ℝ) ≤ ((1000000 + N : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 1000000 + N)
      linarith
    calc 8 * K ^ 2 / (1 / 10 : ℝ) ^ 2 * Real.log (2 * ((1000000 + N : ℕ) : ℝ) / (1 / 4 : ℝ))
        ≤ 3000 * 24 := mul_le_mul hpref hlog_le hlog_nn (by norm_num)
      _ ≤ (1000000 : ℕ) := by norm_num
  have hW_int : Integrable (fun c ↦ ‖P c (0 : X₂) - 0‖) boolUniformMeasure := by
    have h0 : (fun c ↦ ‖P c (0 : X₂) - 0‖) = fun _ ↦ (0 : ℝ) := by ext c; simp [P]
    rw [h0]; exact integrable_const 0
  have hW_exp : ∫ c, ‖P c (0 : X₂) - 0‖ ∂boolUniformMeasure ≤ 0 := by
    have h0 : (fun c ↦ ‖P c (0 : X₂) - 0‖) = fun _ ↦ (0 : ℝ) := by ext c; simp [P]
    rw [h0, integral_const]; simp
  have hW_bound : ∀ᵐ c ∂boolUniformMeasure, ‖P c (0 : X₂) - 0‖ ≤ (0 : ℝ) :=
    Eventually.of_forall fun c ↦ by simp [P]
  have hθ_adapt : StronglyAdapted boolCoordFiltration θ :=
    stronglyAdapted_bool_opMechTrajectory (⇑Q_op) P Q_op.continuous hP_cont e he_adapt θ₀
  have hogap_meas : StronglyMeasurable (fun p : X₂ × Bool ↦ orderGap (⇑Q_op) P p.1 p.2) :=
    stronglyMeasurable_bool_orderGap (⇑Q_op) P Q_op.continuous hP_cont
  have hdet := stopping_det_suboptimality μ boolUniformMeasure (⇑Q_op) P (θStar := 0) (by simp)
    (ρ := 3 / 4) (L := 5 / 4) (r := 1) (μ_sens := 1 / 16) (ε := 1 / 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hQ_lip hP_lip (fun x _ ↦ hsens x)
    θ e θ₀ (fun _ _ ↦ rfl) (fun _ ↦ rfl) he_meas he_law hW_int hW_exp (by omega : 0 < 1000000)
  obtain ⟨hprob, hmain⟩ := stopping_hp μ boolCoordFiltration boolUniformMeasure (⇑Q_op) P
    (θStar := 0) (by simp)
    (ρ := 3 / 4) (L := 5 / 4) (M := 0) (r := 1) (μ_sens := 1 / 16) (ε := 1 / 10) (δ := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [hfloor0]; norm_num) (by rw [hfloor0]; norm_num) (by norm_num) (by norm_num)
    hQ_lip hP_lip (fun x _ ↦ hsens x)
    θ e θ₀ (fun _ _ ↦ rfl) (fun _ ↦ rfl) hθ_adapt he_adapt he_indep he_law hogap_meas hW_bound
    (by omega : 0 < 1000000) hw_cond
  dsimp only at hdet hprob hmain ⊢
  refine ⟨hprob, hdet, ?_⟩
  filter_upwards [hmain] with ω hω hgood
  obtain ⟨h0, h1, hwin, h2, h3⟩ := hω hgood
  have hzero : (3 / 4 : ℝ) * 0 / (1 - (3 / 4 : ℝ) * (5 / 4 : ℝ)) = 0 := by ring
  rw [hzero, add_zero] at h3
  exact ⟨h0, h1, hwin, h2, h3⟩

/-- **Joint intended-domain non-vacuity witness (genuinely noisy `M > 0`, `θStarInf ≠ θStar`)**:
on the concrete infinite-product probability space `μ = infinitePi (fun _ ↦ boolUniformMeasure)`
over `Ω = ℕ → Bool`, constructs a non-commuting 2D contractive system
(`ρ = 3 / 4`, `L = 5 / 4`, `γ = 15 / 16 < 1`, `P c x = x ± R_skew x + (1 / 1000) • b 0`)
whose consolidation fixed point is `0` while its effective equilibrium is
`θStarInf = (3 / 1000) • b 0 ≠ 0`, with strictly positive residual
`M_inf = σ_inf = 1 / 800 > 0`, post-consolidation envelope `M_Q_inf = M_inf + σ_inf = 1 / 400`,
global order-gap sensitivity `μ_inf = 1 / 32 > 0` around `θStarInf`, and full high-probability
stopping guarantee `stopping_at_effective_equilibrium` including `1 - δ ≤ μ.real (hpGoodEvent ...)`.
-/
theorem opmech_section4_noisy_joint_witness :
    let Ω := ℕ → Bool
    let μ : Measure Ω := Measure.infinitePi (fun _ ↦ boolUniformMeasure)
    let e : ℕ → Ω → Bool := fun t ω ↦ ω t
    ∃ (Q : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (P : Bool → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (θStar θStarInf : EuclideanSpace ℝ (Fin 2))
      (ρ L M_inf σ_inf M_Q_inf r_inf μ_inf ε δ : ℝ) (w : ℕ),
      IsProbabilityMeasure μ ∧
      θStarInf ≠ θStar ∧
      0 ≤ ρ ∧ 0 ≤ L ∧ 0 < ρ * L ∧ ρ * L < 1 ∧ 0 < M_inf ∧ 0 < σ_inf ∧
      M_inf + σ_inf ≤ M_Q_inf ∧ 0 < r_inf ∧ 0 < μ_inf ∧
      boundedNoiseFloor ρ L M_Q_inf < ε ∧ 0 < δ ∧ δ ≤ 1 ∧ 0 < w ∧
      Q θStar = θStar ∧ (∫ c, Q (P c θStarInf) ∂boolUniformMeasure = θStarInf) ∧
      (∀ θ₁ θ₂, ‖Q θ₁ - Q θ₂‖ ≤ ρ * ‖θ₁ - θ₂‖) ∧
      (∀ c θ₁ θ₂, ‖P c θ₁ - P c θ₂‖ ≤ L * ‖θ₁ - θ₂‖) ∧
      (∀ c, ‖P c θStarInf - θStarInf‖ ≤ M_inf) ∧
      (∫ c, ‖P c θStarInf - θStarInf‖ ∂boolUniformMeasure ≤ σ_inf) ∧
      (∀ c, ‖Q (P c θStarInf) - θStarInf‖ ≤ ρ * M_Q_inf) ∧
      (∀ x ∈ Metric.closedBall θStarInf r_inf,
        μ_inf * ‖x - θStarInf‖ ≤ ∫ c, orderGap Q P x c ∂boolUniformMeasure) ∧
      (∀ θ₀ : EuclideanSpace ℝ (Fin 2), ‖θ₀ - θStarInf‖ ≤ 1 →
        let θ : ℕ → Ω → EuclideanSpace ℝ (Fin 2) :=
          fun t ω ↦ opMechTrajectory Q P (fun k ↦ e k ω) θ₀ t
        let K_inf := hpEnvelope ‖θ₀ - θStarInf‖ ρ L M_Q_inf
        let T₀_inf := w + hpStopSteps ‖θ₀ - θStarInf‖ ε ρ L M_Q_inf
        let η_inf := hpConcentrationRadius K_inf w T₀_inf δ
        let g := fun s ω ↦ ∫ c, orderGap Q P (θ s ω) c ∂boolUniformMeasure
        let t₀_inf := w + containmentTime ‖θ₀ - θStarInf‖ r_inf ρ M_Q_inf (ρ * L)
        1 - δ ≤ μ.real (hpGoodEvent Q P θ e g w T₀_inf η_inf) ∧
        (∀ᵐ ω ∂μ, ω ∈ hpGoodEvent Q P θ e g w T₀_inf η_inf →
          let hatTau := stoppingTimeFrom t₀_inf
            (fun t ↦ empiricalOrderGapWindow Q P θ e t w ω) ε
          t₀_inf ≤ hatTau ∧ hatTau ≤ T₀_inf ∧
          empiricalOrderGapWindow Q P θ e hatTau w ω ≤ ε ∧
          (1 / (w : ℝ)) * ∑ s ∈ Finset.Ico (hatTau - w) hatTau, ‖θ s ω - θStarInf‖ ≤
            (ε + η_inf) / μ_inf ∧
          ‖θ hatTau ω - θStarInf‖ ≤
            (ε + η_inf) / μ_inf + ρ * M_Q_inf / (1 - ρ * L))) := by
  intro Ω μ e
  have := isProbabilityMeasure_boolUniformMeasure
  obtain ⟨hμ_prob, he_adapt, he_indep, he_law⟩ := boolCoordFiltration_spec
  let X₂ := EuclideanSpace ℝ (Fin 2)
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let M : Submodule ℝ X₂ := Submodule.span ℝ {b 0}
  let Q_op : X₂ →L[ℝ] X₂ := (3 / 4 : ℝ) • M.starProjection + (1 / 2 : ℝ) • Mᗮ.starProjection
  let R_skew : X₂ →L[ℝ] X₂ :=
    (1 / 4 : ℝ) • ((innerSL ℝ (b 0)).smulRight (b 1) - (innerSL ℝ (b 1)).smulRight (b 0))
  let v_bias : X₂ := (1 / 1000 : ℝ) • b 0
  let θStarInf : X₂ := (3 / 1000 : ℝ) • b 0
  let e_add : Bool → X₂ →L[ℝ] X₂ := fun c ↦ if c = true then R_skew else -R_skew
  let P : Bool → X₂ → X₂ := fun c x ↦ x + e_add c x + v_bias
  have hb0_orth : ⟪b 0, b 1⟫ = 0 := b.orthonormal.inner_eq_zero (by decide)
  have h01 : (b 0 : X₂) 0 = 1 ∧ (b 0 : X₂) 1 = 0 := by simp [b, EuclideanSpace.basisFun_apply]
  have h10 : (b 1 : X₂) 0 = 0 ∧ (b 1 : X₂) 1 = 1 := by simp [b, EuclideanSpace.basisFun_apply]
  have hrepr : ∀ y : X₂, y = ⟪b 0, y⟫ • b 0 + ⟪b 1, y⟫ • b 1 := fun y ↦ by
    have hr := b.sum_repr' y; rw [Fin.sum_univ_two] at hr; exact hr.symm
  have hP_b0 : M.starProjection (b 0) = b 0 :=
    M.starProjection_eq_self_iff.mpr (Submodule.subset_span (Set.mem_singleton _))
  have hP_b1 : M.starProjection (b 1) = 0 := by
    rw [M.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal]
    intro u hu; rw [Submodule.mem_span_singleton] at hu; obtain ⟨c', rfl⟩ := hu
    rw [inner_smul_left, RCLike.conj_to_real, hb0_orth, mul_zero]
  have hQ_b0 : Q_op (b 0) = (3 / 4 : ℝ) • b 0 := by
    have hMorth_b0 : Mᗮ.starProjection (b 0) = 0 := by
      have hsum := M.starProjection_add_starProjection_orthogonal (b 0)
      rw [hP_b0] at hsum; exact add_left_cancel (by rw [hsum, add_zero])
    simp only [Q_op, add_apply, smul_apply, hP_b0, hMorth_b0, smul_zero, add_zero]
  have hQ_b1 : Q_op (b 1) = (1 / 2 : ℝ) • b 1 := by
    have hMorth_b1 : Mᗮ.starProjection (b 1) = b 1 := by
      have hsum := M.starProjection_add_starProjection_orthogonal (b 1)
      rw [hP_b1, zero_add] at hsum; exact hsum
    simp only [Q_op, add_apply, smul_apply, hP_b1, hMorth_b1, smul_zero, zero_add]
  have hQ_lip : ∀ S₁ S₂ : X₂, ‖Q_op S₁ - Q_op S₂‖ ≤ (3 / 4 : ℝ) * ‖S₁ - S₂‖ := fun S₁ S₂ ↦ by
    rw [← map_sub]
    set x := S₁ - S₂
    have horth : ⟪(3 / 4 : ℝ) • M.starProjection x, (1 / 2 : ℝ) • Mᗮ.starProjection x⟫ = 0 := by
      rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        M.inner_right_of_mem_orthogonal (M.starProjection_apply_mem x)
          (Mᗮ.starProjection_apply_mem x), mul_zero, mul_zero]
    have hsq : ‖Q_op x‖ ^ 2 ≤ ((3 / 4 : ℝ) * ‖x‖) ^ 2 := by
      change ‖(3 / 4 : ℝ) • M.starProjection x + (1 / 2 : ℝ) • Mᗮ.starProjection x‖ ^ 2 ≤ _
      rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth, ← sq, ← sq,
        norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num), Real.norm_of_nonneg (by norm_num)]
      have h1 : ((3 / 4 : ℝ) * ‖M.starProjection x‖) ^ 2 =
          (9 / 16 : ℝ) * ‖M.starProjection x‖ ^ 2 := by ring
      have h2 : ((1 / 2 : ℝ) * ‖Mᗮ.starProjection x‖) ^ 2 ≤
          (9 / 16 : ℝ) * ‖Mᗮ.starProjection x‖ ^ 2 := by nlinarith [sq_nonneg ‖Mᗮ.starProjection x‖]
      have h3 : ((3 / 4 : ℝ) * ‖x‖) ^ 2 = (9 / 16 : ℝ) * ‖x‖ ^ 2 := by ring
      rw [h1, h3, M.norm_sq_eq_add_norm_sq_starProjection x]; linarith
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hR_coord : ∀ x : X₂,
      R_skew x 0 = -(1 / 4 : ℝ) * x 1 ∧ R_skew x 1 = (1 / 4 : ℝ) * x 0 := fun x ↦ by
    have hi0 : ⟪b 0, x⟫ = x 0 := EuclideanSpace.basisFun_inner (Fin 2) ℝ x 0
    have hi1 : ⟪b 1, x⟫ = x 1 := EuclideanSpace.basisFun_inner (Fin 2) ℝ x 1
    refine ⟨?_, ?_⟩
    · have h0 : R_skew x 0 = (1 / 4 : ℝ) * (x 0 * (b 1 : X₂) 0 - x 1 * (b 0 : X₂) 0) := by
        simp only [R_skew, hi0, hi1, smul_apply, sub_apply, ContinuousLinearMap.smulRight_apply,
          innerSL_apply_apply]
        rfl
      rw [h0, h01.1, h10.1]; ring
    · have h1 : R_skew x 1 = (1 / 4 : ℝ) * (x 0 * (b 1 : X₂) 1 - x 1 * (b 0 : X₂) 1) := by
        simp only [R_skew, hi0, hi1, smul_apply, sub_apply, ContinuousLinearMap.smulRight_apply,
          innerSL_apply_apply]
        rfl
      rw [h1, h01.2, h10.2]; ring
  have hR_norm : ∀ x : X₂, ‖R_skew x‖ = (1 / 4 : ℝ) * ‖x‖ := fun x ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two, (hR_coord x).1, (hR_coord x).2]
    simp only [Real.norm_eq_abs, sq_abs]; ring
  have hP_lip : ∀ c S₁ S₂, ‖P c S₁ - P c S₂‖ ≤ (5 / 4 : ℝ) * ‖S₁ - S₂‖ := fun c S₁ S₂ ↦ by
    have hec : ‖e_add c‖ ≤ 1 / 4 := by
      have hR : ‖R_skew‖ ≤ 1 / 4 :=
        ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ (hR_norm x).le
      dsimp only [e_add]; split_ifs <;> [exact hR; simpa using hR]
    have hsub : P c S₁ - P c S₂ = (S₁ - S₂) + e_add c (S₁ - S₂) := by
      simp only [P, map_sub]; abel
    rw [hsub]
    calc ‖(S₁ - S₂) + e_add c (S₁ - S₂)‖
        ≤ ‖S₁ - S₂‖ + ‖e_add c (S₁ - S₂)‖ := norm_add_le _ _
      _ ≤ ‖S₁ - S₂‖ + ‖e_add c‖ * ‖S₁ - S₂‖ := add_le_add le_rfl (ContinuousLinearMap.le_opNorm _ _)
      _ ≤ ‖S₁ - S₂‖ + (1 / 4 : ℝ) * ‖S₁ - S₂‖ := by gcongr
      _ = (5 / 4 : ℝ) * ‖S₁ - S₂‖ := by ring
  have hP_cont : ∀ c, Continuous (P c) := fun c ↦ by
    let K : ℝ≥0 := ⟨5 / 4, by norm_num⟩
    refine LipschitzWith.continuous (K := K) fun x y ↦ ?_
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ENNReal.coe_nnreal_eq,
      show (K : ℝ) = 5 / 4 from rfl, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 5 / 4)]
    exact ENNReal.ofReal_le_ofReal (hP_lip c x y)
  have hRb0 : R_skew (b 0) = (1 / 4 : ℝ) • b 1 := by simp [R_skew, b.norm_eq_one 0]
  have hR_inf : R_skew θStarInf = (3 / 4000 : ℝ) • b 1 := by
    dsimp only [θStarInf]; rw [map_smul, hRb0, smul_smul]; norm_num
  have hP_inf_sub : ∀ c : Bool, P c θStarInf - θStarInf =
      (if c = true then (3 / 4000 : ℝ) else -(3 / 4000 : ℝ)) • b 1 + v_bias := by
    intro c
    have hec : e_add c θStarInf = (if c = true then (3 / 4000 : ℝ) else -(3 / 4000 : ℝ)) • b 1 := by
      dsimp only [e_add]; split_ifs <;> simp [hR_inf, neg_smul]
    calc P c θStarInf - θStarInf = e_add c θStarInf + v_bias := by simp only [P]; abel
      _ = _ := by rw [hec]
  have hP_inf_norm : ∀ c : Bool, ‖P c θStarInf - θStarInf‖ = 1 / 800 := by
    intro c; rw [hP_inf_sub c]
    refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    have horth : ⟪(if c = true then (3 / 4000 : ℝ) else -(3 / 4000 : ℝ)) • b 1, v_bias⟫ = 0 := by
      dsimp only [v_bias]
      rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, b.orthonormal.inner_eq_zero
        (by decide), mul_zero, mul_zero]
    rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth,
      norm_smul, norm_smul, b.norm_eq_one 1, b.norm_eq_one 0, mul_one, mul_one]
    split_ifs <;> norm_num
  have hQP_inf_eq : ∀ c : Bool, Q_op (P c θStarInf) - θStarInf =
      (if c = true then (3 / 8000 : ℝ) else -(3 / 8000 : ℝ)) • b 1 := by
    intro c
    have hP_eq : P c θStarInf = (4 / 1000 : ℝ) • b 0 +
        (if c = true then (3 / 4000 : ℝ) else -(3 / 4000 : ℝ)) • b 1 := by
      calc P c θStarInf = θStarInf + (P c θStarInf - θStarInf) := (add_sub_cancel _ _).symm
        _ = (3 / 1000 : ℝ) • b 0 +
            ((if c = true then (3 / 4000 : ℝ) else -(3 / 4000 : ℝ)) • b 1 +
              (1 / 1000 : ℝ) • b 0) := by rw [hP_inf_sub c]
        _ = (4 / 1000 : ℝ) • b 0 +
            (if c = true then (3 / 4000 : ℝ) else -(3 / 4000 : ℝ)) • b 1 := by module
    rw [hP_eq, map_add, map_smul, map_smul, hQ_b0, hQ_b1]
    dsimp only [θStarInf]
    split_ifs <;> module
  have hQP_inf_norm : ∀ c : Bool, ‖Q_op (P c θStarInf) - θStarInf‖ ≤ (3 / 4 : ℝ) * (1 / 400) := by
    intro c
    rw [hQP_inf_eq c, norm_smul, b.norm_eq_one 1, mul_one]
    split_ifs <;> norm_num
  have hT_fix : ∫ c, Q_op (P c θStarInf) ∂boolUniformMeasure = θStarInf := by
    let μt : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac true
    let μf : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac false
    let f : Bool → X₂ := fun c ↦ Q_op (P c θStarInf) - θStarInf
    have hf1 : IsFiniteMeasure μt := ⟨by simp [μt, smul_apply]⟩
    have hf2 : IsFiniteMeasure μf := ⟨by simp [μf, smul_apply]⟩
    have hdiff : ∫ c, f c ∂boolUniformMeasure = 0 := by
      have hadd := integral_add_measure (μ := μt) (ν := μf) (f := f)
        Integrable.of_finite Integrable.of_finite
      have hsmul1 := integral_smul_measure (μ := Measure.dirac true) (c := (1 / 2 : ℝ≥0∞)) f
      have hsmul2 := integral_smul_measure (μ := Measure.dirac false) (c := (1 / 2 : ℝ≥0∞)) f
      change ∫ c, f c ∂(μt + μf) = 0
      rw [hadd, hsmul1, hsmul2, integral_dirac, integral_dirac]
      dsimp only [f]
      rw [hQP_inf_eq true, hQP_inf_eq false]
      simp
    have hsub := integral_sub
      (μ := boolUniformMeasure)
      (f := fun c ↦ Q_op (P c θStarInf)) (g := fun _ ↦ θStarInf)
      Integrable.of_finite (integrable_const θStarInf)
    rw [integral_const, probReal_univ, one_smul] at hsub
    exact sub_eq_zero.mp (hsub.symm.trans hdiff)
  have hW_exp : ∫ c, ‖P c θStarInf - θStarInf‖ ∂boolUniformMeasure ≤ 1 / 800 := by
    simp_rw [hP_inf_norm]
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hcomm_norm : ∀ x : X₂, ‖commutatorJacobian Q_op R_skew x‖ = (1 / 16 : ℝ) * ‖x‖ := by
    intro x
    have hQ_eq : Q_op =
        (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ X₂ + (1 / 4 : ℝ) • M.starProjection :=
      ContinuousLinearMap.ext fun y ↦ by
        have hid := M.starProjection_add_starProjection_orthogonal y
        simp only [Q_op, add_apply, smul_apply, ContinuousLinearMap.id_apply]
        have hsmul : (1 / 2 : ℝ) • y =
            (1 / 2 : ℝ) • (M.starProjection y + Mᗮ.starProjection y) := by rw [hid]
        rw [hsmul, smul_add]; module
    have hcomm_eq : commutatorJacobian Q_op R_skew x =
        (1 / 4 : ℝ) • commutatorJacobian M.starProjection R_skew x := by
      rw [hQ_eq]
      simp only [commutatorJacobian_apply, add_apply, smul_apply, ContinuousLinearMap.id_apply,
        map_add, map_smul, smul_sub]
      module
    have hPx : M.starProjection x = x 0 • b 0 := by
      conv_lhs => rw [hrepr x, map_add, map_smul, map_smul, hP_b0, hP_b1, smul_zero, add_zero]
      rw [EuclideanSpace.basisFun_inner (Fin 2) ℝ x 0]
    have hPRx : M.starProjection (R_skew x) = (-(1 / 4 : ℝ) * x 1) • b 0 := by
      conv_lhs => rw [hrepr (R_skew x), map_add, map_smul, map_smul, hP_b0, hP_b1, smul_zero,
        add_zero]
      rw [EuclideanSpace.basisFun_inner (Fin 2) ℝ (R_skew x) 0, (hR_coord x).1]
    have hRPx : R_skew (M.starProjection x) = ((1 / 4 : ℝ) * x 0) • b 1 := by
      rw [hPx, map_smul, hRb0, smul_smul]; ring_nf
    have hinner_sq : ‖commutatorJacobian M.starProjection R_skew x‖ ^ 2 =
        ((1 / 4 : ℝ) * ‖x‖) ^ 2 := by
      rw [commutatorJacobian_apply, hPRx, hRPx, mul_pow, EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      have hc0 : ((-(1 / 4 : ℝ) * x 1) • b 0 - ((1 / 4 : ℝ) * x 0) • b 1) 0 =
          (-(1 / 4 : ℝ) * x 1) * (b 0 : X₂) 0 - ((1 / 4 : ℝ) * x 0) * (b 1 : X₂) 0 := rfl
      have hc1 : ((-(1 / 4 : ℝ) * x 1) • b 0 - ((1 / 4 : ℝ) * x 0) • b 1) 1 =
          (-(1 / 4 : ℝ) * x 1) * (b 0 : X₂) 1 - ((1 / 4 : ℝ) * x 0) * (b 1 : X₂) 1 := rfl
      simp only [Real.norm_eq_abs, sq_abs, hc0, hc1, h01.1, h01.2, h10.1, h10.2]
      ring
    rw [hcomm_eq, norm_smul, Real.norm_of_nonneg (by norm_num),
      (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hinner_sq]
    ring
  have hQv_eq : Q_op v_bias - v_bias = -(1 / 4000 : ℝ) • b 0 := by
    dsimp only [v_bias]; rw [map_smul, hQ_b0]
    module
  have hQv_norm : ‖Q_op v_bias - v_bias‖ = 1 / 4000 := by
    rw [hQv_eq, norm_smul, b.norm_eq_one 0, mul_one]; norm_num
  have hsens : ∀ x : X₂,
      (1 / 32 : ℝ) * ‖x - θStarInf‖ ≤ ∫ c, orderGap (⇑Q_op) P x c ∂boolUniformMeasure := by
    intro x
    let u : X₂ := commutatorJacobian Q_op R_skew x
    let wv : X₂ := Q_op v_bias - v_bias
    have hgap_true : orderGap (⇑Q_op) P x true = ‖u + wv‖ := by
      rw [orderGap_eq_norm]
      congr 1
      have htrue : e_add true = R_skew := by simp [e_add]
      simp only [P, htrue, map_add, commutatorJacobian_apply, u, wv]
      abel
    have hgap_false : orderGap (⇑Q_op) P x false = ‖-u + wv‖ := by
      rw [orderGap_eq_norm]
      congr 1
      have hfalse : e_add false = -R_skew := by simp [e_add]
      simp only [P, hfalse, neg_apply, map_neg, map_add, commutatorJacobian_apply, u, wv]
      abel
    have hp12 : (1 / 2 : ℝ≥0∞) ≠ ∞ := ENNReal.div_ne_top (by simp) (by norm_num)
    have hint_eq : ∫ c, orderGap (⇑Q_op) P x c ∂boolUniformMeasure =
        (1 / 2 : ℝ) * ‖u + wv‖ + (1 / 2 : ℝ) * ‖-u + wv‖ := by
      dsimp only [boolUniformMeasure]
      rw [integral_bool_dirac _ _ hp12 hp12, hgap_true, hgap_false]
      simp
    have htri_u : 2 * ‖u‖ ≤ ‖u + wv‖ + ‖-u + wv‖ := by
      calc 2 * ‖u‖ = ‖(u + wv) - (-u + wv)‖ := by
            rw [show (u + wv) - (-u + wv) = (2 : ℝ) • u by module, norm_smul,
              Real.norm_of_nonneg (by norm_num)]
        _ ≤ ‖u + wv‖ + ‖-u + wv‖ := norm_sub_le _ _
    have htri_w : 2 * ‖wv‖ ≤ ‖u + wv‖ + ‖-u + wv‖ := by
      calc 2 * ‖wv‖ = ‖(u + wv) + (-u + wv)‖ := by
            rw [show (u + wv) + (-u + wv) = (2 : ℝ) • wv by module, norm_smul,
              Real.norm_of_nonneg (by norm_num)]
        _ ≤ ‖u + wv‖ + ‖-u + wv‖ := norm_add_le _ _
    have hu_norm : ‖u‖ = (1 / 16 : ℝ) * ‖x‖ := hcomm_norm x
    have hθ_norm : ‖θStarInf‖ = 3 / 1000 := by
      dsimp only [θStarInf]; rw [norm_smul, b.norm_eq_one 0, mul_one]; norm_num
    have htri_x : ‖x - θStarInf‖ ≤ ‖x‖ + ‖θStarInf‖ := norm_sub_le x θStarInf
    have hwv_ge : (1 / 16 : ℝ) * ‖θStarInf‖ ≤ ‖wv‖ := by
      rw [hQv_norm, hθ_norm]; norm_num
    rw [hint_eq]
    linarith [htri_u, htri_w, hu_norm, hwv_ge, htri_x]
  have hθ_ne : θStarInf ≠ 0 := by
    intro h0
    have hn : ‖θStarInf‖ = 0 := by rw [h0, norm_zero]
    have hn' : ‖θStarInf‖ = 3 / 1000 := by
      dsimp only [θStarInf]; rw [norm_smul, b.norm_eq_one 0, mul_one]; norm_num
    linarith
  have hfloor : boundedNoiseFloor (3 / 4 : ℝ) (5 / 4 : ℝ) (1 / 400) = 97 / 1600 := by
    rw [boundedNoiseFloor_def]; norm_num
  refine ⟨⇑Q_op, P, 0, θStarInf, 3 / 4, 5 / 4, 1 / 800, 1 / 800, 1 / 400, 1, 1 / 32, 1 / 8,
    1 / 4, 1000000, hμ_prob, hθ_ne, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [hfloor]; norm_num,
    by norm_num, by norm_num, by omega, by simp, hT_fix, hQ_lip, hP_lip,
    fun c ↦ (hP_inf_norm c).le, hW_exp, hQP_inf_norm, fun x _ ↦ hsens x, ?_⟩
  intro θ₀ hR0 θ K_inf T₀_inf η_inf g t₀_inf
  have hK_le : K_inf ≤ 2 := by
    dsimp only [K_inf]; rw [hpEnvelope_def]; nlinarith [norm_nonneg (θ₀ - θStarInf)]
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hT₀_le : hpStopSteps ‖θ₀ - θStarInf‖ (1 / 8 : ℝ) (3 / 4 : ℝ) (5 / 4 : ℝ) (1 / 400) ≤
      120 := by
    rw [hpStopSteps_def, hfloor]
    split_ifs with h1 h2
    · omega
    · norm_num at h2
    · refine Nat.ceil_le.mpr ?_
      have hpos : 0 < 4 * ‖θ₀ - θStarInf‖ / (1 / 8 - 97 / 1600 : ℝ) :=
        div_pos (by linarith) (by norm_num)
      have hnum_le : Real.log (4 * ‖θ₀ - θStarInf‖ / (1 / 8 - 97 / 1600 : ℝ)) ≤ Real.log 64 :=
        Real.log_le_log hpos (by
          calc 4 * ‖θ₀ - θStarInf‖ / (1 / 8 - 97 / 1600 : ℝ)
              ≤ 4 * 1 / (1 / 8 - 97 / 1600 : ℝ) :=
                div_le_div_of_nonneg_right (by linarith) (by norm_num)
            _ ≤ 64 := by norm_num)
      have hden_ge : (1 / 20 : ℝ) ≤ Real.log (1 / ((3 / 4 : ℝ) * (5 / 4 : ℝ))) := by
        have h16 : (1 : ℝ) / ((3 / 4 : ℝ) * (5 / 4 : ℝ)) = 16 / 15 := by norm_num
        rw [h16]
        linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 16 / 15)]
      have h64_le : Real.log 64 ≤ 6 := by
        have h64_lt : (64 : ℝ) ≤ Real.exp 1 ^ 6 := by
          calc (64 : ℝ) ≤ (2 : ℝ) ^ 6 := by norm_num
            _ ≤ Real.exp 1 ^ 6 := pow_le_pow_left₀ (by norm_num) he2 6
        have hl := Real.log_le_log (by norm_num) h64_lt
        rw [Real.log_pow, Real.log_exp] at hl
        norm_num at hl
        exact hl
      calc Real.log (4 * ‖θ₀ - θStarInf‖ / (1 / 8 - 97 / 1600 : ℝ)) /
              Real.log (1 / ((3 / 4 : ℝ) * (5 / 4 : ℝ)))
          ≤ 6 / (1 / 20 : ℝ) :=
            div_le_div₀ (by norm_num) (hnum_le.trans h64_le) (by norm_num) hden_ge
        _ = 120 := by norm_num
  have hw_cond : 8 * K_inf ^ 2 /
      (1 / 8 - boundedNoiseFloor (3 / 4 : ℝ) (5 / 4 : ℝ) (1 / 400)) ^ 2 *
      Real.log (2 * ((T₀_inf : ℕ) : ℝ) / (1 / 4 : ℝ)) ≤ (1000000 : ℕ) := by
    set N := hpStopSteps ‖θ₀ - θStarInf‖ (1 / 8 : ℝ) (3 / 4 : ℝ) (5 / 4 : ℝ) (1 / 400)
    rw [hfloor]
    have hK0 : 0 ≤ K_inf := by
      dsimp only [K_inf]; rw [hpEnvelope_def]; positivity
    have hsq : K_inf ^ 2 ≤ (2 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hK0 hK_le 2
    have harg_le : 2 * ((1000000 + N : ℕ) : ℝ) / (1 / 4 : ℝ) ≤ 9000000 := by
      have hcast : ((1000000 + N : ℕ) : ℝ) ≤ 1000120 := by
        exact_mod_cast Nat.add_le_add_left hT₀_le 1000000
      linarith
    have hlog_le : Real.log (2 * ((1000000 + N : ℕ) : ℝ) / (1 / 4 : ℝ)) ≤ 24 := by
      have h9_lt : (9000000 : ℝ) ≤ Real.exp 1 ^ 24 := by
        calc (9000000 : ℝ) ≤ (2 : ℝ) ^ 24 := by norm_num
          _ ≤ Real.exp 1 ^ 24 := pow_le_pow_left₀ (by norm_num) he2 24
      have hl := Real.log_le_log (by positivity) (harg_le.trans h9_lt)
      rw [Real.log_pow, Real.log_exp, mul_one, Nat.cast_ofNat] at hl
      exact hl
    have hpref : 8 * K_inf ^ 2 / (1 / 8 - 97 / 1600 : ℝ) ^ 2 ≤ 8192 := by
      calc 8 * K_inf ^ 2 / (1 / 8 - 97 / 1600 : ℝ) ^ 2
          ≤ 8 * (2 : ℝ) ^ 2 / (1 / 16 : ℝ) ^ 2 :=
            div_le_div₀ (by norm_num) (mul_le_mul_of_nonneg_left hsq (by norm_num))
              (by norm_num) (by norm_num)
        _ = 8192 := by norm_num
    have hlog_nn : 0 ≤ Real.log (2 * ((1000000 + N : ℕ) : ℝ) / (1 / 4 : ℝ)) := by
      refine Real.log_nonneg ?_
      have : (1 : ℝ) ≤ ((1000000 + N : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 1000000 + N)
      linarith
    calc 8 * K_inf ^ 2 / (1 / 8 - 97 / 1600 : ℝ) ^ 2 *
          Real.log (2 * ((1000000 + N : ℕ) : ℝ) / (1 / 4 : ℝ))
        ≤ 8192 * 24 := mul_le_mul hpref hlog_le hlog_nn (by norm_num)
      _ ≤ (1000000 : ℕ) := by norm_num
  have hθ_adapt : StronglyAdapted boolCoordFiltration θ :=
    stronglyAdapted_bool_opMechTrajectory (⇑Q_op) P Q_op.continuous hP_cont e he_adapt θ₀
  have hogap_meas : StronglyMeasurable (fun p : X₂ × Bool ↦ orderGap (⇑Q_op) P p.1 p.2) :=
    stronglyMeasurable_bool_orderGap (⇑Q_op) P Q_op.continuous hP_cont
  have hW_bound : ∀ᵐ c ∂boolUniformMeasure, ‖P c θStarInf - θStarInf‖ ≤ 1 / 800 :=
    Eventually.of_forall fun c ↦ (hP_inf_norm c).le
  have hmain := stopping_at_effective_equilibrium μ boolCoordFiltration boolUniformMeasure
    (⇑Q_op) P θStarInf hT_fix
    (ρ := 3 / 4) (L := 5 / 4) (M_inf := 1 / 800) (σ_inf := 1 / 800) (M_Q_inf := 1 / 400)
    (r_inf := 1) (μ_inf := 1 / 32) (ε := 1 / 8) (δ := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hQ_lip hP_lip Integrable.of_finite Integrable.of_finite hW_exp hW_bound
    hQP_inf_norm (by norm_num) (by norm_num) (fun x _ ↦ hsens x)
    (by rw [hfloor]; norm_num) (by rw [hfloor]; norm_num) (by norm_num) (by norm_num)
    θ e θ₀ (fun _ _ ↦ rfl) (fun _ ↦ rfl) hθ_adapt he_adapt he_indep he_law hogap_meas
    (by omega : 0 < 1000000) hw_cond
  simpa only using hmain

end JointWitness


end Papers.arxiv_2605_09968
