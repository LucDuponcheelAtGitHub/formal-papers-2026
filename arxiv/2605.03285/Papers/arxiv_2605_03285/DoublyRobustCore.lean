module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tsubasa Ito, Shonosuke Sugasawa, "Causal
   Small Area Estimation with Survey-only Covariates", arXiv:2605.03285,
   https://arxiv.org/abs/2605.03285. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_03285.Identification
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.Probability.Independence.Conditional

/-!
# Doubly Robust $L^2$ Regularity, Second-Moment Bridges, and Conditional-Expectation Helpers

Develops $L^2$ regularity helpers for `sampledMeasure P S` and outcome regressions,
potential-outcome second-moment derivations from finite second moments of the observed outcome
`(SA1)` via `(A1)`–`(A3)`, integrability of `drScore`, and the conditional-expectation pullout
identities used in Section 2.4 and Section 3.4 of *Causal Small Area Estimation with Survey-only
Covariates* (`arXiv:2605.03285`).

## Main declarations

- `Papers.arxiv_2605_03285.memLp_two_sampledMeasure_of_memLp`,
  `Papers.arxiv_2605_03285.memLp_two_outcomeReg_of_sampled`,
  `Papers.arxiv_2605_03285.memLp_two_outcomeReg_of_memLp`: $L^2$ survey-conditioning lemmas.
- `Papers.arxiv_2605_03285.memLp_two_potential_sampled_of_realized`,
  `Papers.arxiv_2605_03285.memLp_two_potential_of_sampled_of_samplingIgnorable`,
  `Papers.arxiv_2605_03285.memLp_two_potential_of_realized`: potential-outcome $L^2$ regularity
  derived from `MemLp (realizedOutcome T Y) 2 P` under `(A1)`–`(A3)`.
- `Papers.arxiv_2605_03285.integrable_drScore`,
  `Papers.arxiv_2605_03285.integrable_drScore_of_memLp`: integrability of `drScore`.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology InnerProductSpace

namespace Papers.arxiv_2605_03285

public section

section DoublyRobustCoreHelpers

variable {Ω 𝒳 𝒵 𝒜 : Type*}

/-- Uniform upper bound on `‖(πS (X ω) j * areaProb P A j)⁻¹‖` under overlap `ε ≤ πS x j`. -/
theorem norm_inv_piS_mul_areaProb_le [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → 𝒳} {A : Ω → 𝒜} {πS : 𝒳 → 𝒜 → ℝ}
    {ε : ℝ} (hε : 0 < ε) (j : 𝒜) (hε_πS : ∀ x, ε ≤ πS x j) (hp_pos : 0 < areaProb P A j)
    (ω : Ω) :
    ‖(πS (X ω) j * areaProb P A j)⁻¹‖ ≤ (ε * areaProb P A j)⁻¹ := by
  have hpos : 0 < πS (X ω) j * areaProb P A j := mul_pos (hε.trans_le (hε_πS (X ω))) hp_pos
  have hden_ge : ε * areaProb P A j ≤ |πS (X ω) j * areaProb P A j| := by
    rw [abs_of_pos hpos]
    exact mul_le_mul_of_nonneg_right (hε_πS (X ω)) hp_pos.le
  rw [norm_inv, Real.norm_eq_abs]
  exact inv_anti₀ (mul_pos hε hp_pos) hden_ge

/-- Norm bound `‖1 - boolInd b‖ ≤ 1`. -/
lemma norm_one_sub_boolInd_le_one (b : Bool) : ‖1 - boolInd b‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [boolInd_nonneg b, boolInd_le_one b]

/-- Norm bound `‖e₀ x z‖ ≤ 1` under area causal overlap. -/
lemma norm_e₀_le_one {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ}
    (hov : HasAreaCausalOverlap πS πA₀ e₀) (x : 𝒳) (z : 𝒵) : ‖e₀ x z‖ ≤ 1 := by
  obtain ⟨_, _, _, _, hε_e₀⟩ := hasAreaCausalOverlap_iff.mp hov
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [(hε_e₀ x z).1], by linarith [(hε_e₀ x z).2]⟩

/-- Norm bound `‖1 - e₀ x z‖ ≤ 1` under area causal overlap. -/
lemma norm_one_sub_e₀_le_one {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ}
    (hov : HasAreaCausalOverlap πS πA₀ e₀) (x : 𝒳) (z : 𝒵) : ‖1 - e₀ x z‖ ≤ 1 := by
  obtain ⟨_, _, _, _, hε_e₀⟩ := hasAreaCausalOverlap_iff.mp hov
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [(hε_e₀ x z).2], by linarith [(hε_e₀ x z).1]⟩

/-- Norm bound `‖πA₀ j x z‖ ≤ 1` under area causal overlap. -/
lemma norm_piA₀_le_one {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ}
    (hov : HasAreaCausalOverlap πS πA₀ e₀) (j : 𝒜) (x : 𝒳) (z : 𝒵) :
    ‖πA₀ j x z‖ ≤ 1 := by
  obtain ⟨_, _, _, hε_πA₀, _⟩ := hasAreaCausalOverlap_iff.mp hov
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [(hε_πA₀ j x z).1], by linarith [(hε_πA₀ j x z).2]⟩

section CoreWithMeas

variable [mΩ : MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] [MeasurableSpace 𝒜]

/-- Product of two $L^2(\mu)$ functions is Bochner integrable. -/
theorem integrable_mul_of_memLp_two {μ : Measure Ω} {f g : Ω → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) : Integrable (fun ω ↦ f ω * g ω) μ := by
  have hint := L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)
  refine hint.congr ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with ω hfω hgω
  simp [hfω, hgω, mul_comm]

/-- If `f` is in $L^2(P)$ and $P(S = 1) \neq 0$, then `f` is in $L^2(P[\cdot \mid S = 1])$. -/
theorem memLp_two_sampledMeasure_of_memLp {P : Measure Ω}
    {S : Ω → Bool} (hS0 : P {ω | S ω = true} ≠ 0) {f : Ω → ℝ} (hf : MemLp f 2 P) :
    MemLp f 2 (sampledMeasure P S) := by
  rw [sampledMeasure_def, ProbabilityTheory.cond]
  exact (hf.restrict _).smul_measure (ENNReal.inv_ne_top.mpr hS0)

/-- Under `(A2)`, `(A3)` overlap, and $L^2(P_{S=1})$ integrability of the counterfactual outcomes,
the true outcome regressions $m_t(X, Z)$ belong to $L^2(P[\cdot \mid S = 1])$. -/
theorem memLp_two_outcomeReg_of_sampled
    [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ} {m₀ : Bool → 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
    (hY₀_2Q : MemLp (Y false) 2 (sampledMeasure P S))
    (hY₁_2Q : MemLp (Y true) 2 (sampledMeasure P S))
    (hπS : IsSamplingProb P X A S πS) (he₀ : IsSamplePropensity P X Z T S e₀)
    (hm₀ : IsOutcomeRegression P X Z T S (realizedOutcome T Y) m₀)
    (hA2 : IsSampleUnconfounded P X Z T S Y hX hZ) (hov : HasAreaCausalOverlap πS πA₀ e₀)
    (t : Bool) : MemLp (fun ω ↦ m₀ t (X ω) (Z ω)) 2 (sampledMeasure P S) := by
  let Q := sampledMeasure P S
  have hS0 : P {ω | S ω = true} ≠ 0 := sampling_measure_ne_zero_of_overlap hX hA hS hπS hov
  have : IsProbabilityMeasure Q := isProbabilityMeasure_sampledMeasure hS0
  obtain ⟨ε, hε, _, _, hε_e₀⟩ := hasAreaCausalOverlap_iff.mp hov
  have hmS : MeasurableSet {ω | S ω = true} := hS (measurableSet_singleton true)
  have hmT : MeasurableSet {ω | T ω = t} := hT (measurableSet_singleton t)
  have hST_ne0 : P {ω | S ω = true ∧ T ω = t} ≠ 0 :=
    inter_sampling_trt_ne_zero_of_overlap hX hZ hA hT hS hπS he₀ hov t
  have hQUt_ne0 : Q {ω | T ω = t} ≠ 0 := by
    intro h0
    have hinter : {ω | S ω = true} ∩ {ω | T ω = t} = {ω | S ω = true ∧ T ω = t} := by
      ext ω; simp
    have hmul := cond_mul_eq_inter hmS {ω | T ω = t} P
    rw [← sampledMeasure_def] at hmul
    change Q {ω | T ω = t} * P {ω | S ω = true} = P ({ω | S ω = true} ∩ {ω | T ω = t}) at hmul
    rw [h0, zero_mul, hinter] at hmul
    exact hST_ne0 hmul.symm
  have hcond_eq : Q[|{ω | T ω = t}] = P[|{ω | S ω = true ∧ T ω = t}] := by
    dsimp only [Q]; rw [sampledMeasure_def, cond_cond_eq_cond_inter hmS hmT P]; rfl
  have hm_ce : (Q[|{ω | T ω = t}])[realizedOutcome T Y | sigmaXZ X Z] =ᵐ[Q[|{ω | T ω = t}]]
      fun ω ↦ m₀ t (X ω) (Z ω) := by
    rw [hcond_eq]; exact (isOutcomeRegression_iff.mp hm₀).2 t
  have hm_int_Ut : Integrable (fun ω ↦ m₀ t (X ω) (Z ω)) (Q[|{ω | T ω = t}]) :=
    integrable_condExp.congr hm_ce
  have hg_meas : Measurable[sigmaXZ X Z] (fun ω ↦ m₀ t (X ω) (Z ω)) :=
    measurable_sigmaXZ_comp ((isOutcomeRegression_iff.mp hm₀).1 t)
  have hg_aesm : AEStronglyMeasurable (fun ω ↦ m₀ t (X ω) (Z ω)) Q :=
    (hg_meas.mono (sigmaXZ_le hX hZ) le_rfl).aestronglyMeasurable
  let ind_t : Ω → ℝ := {ω' | T ω' = t}.indicator (fun _ ↦ (1 : ℝ))
  let e_t : Ω → ℝ := fun ω ↦ if t then e₀ (X ω) (Z ω) else 1 - e₀ (X ω) (Z ω)
  have he_t_ce : Q[ind_t | sigmaXZ X Z] =ᵐ[Q] e_t := by
    cases t
    · have hind_rew : ind_t = fun ω ↦ 1 - boolInd (T ω) := by
        ext ω; exact (one_sub_boolInd_eq_indicator T ω).symm
      rw [hind_rew]
      filter_upwards [condExp_boolInd_eq_one_sub hT (sigmaXZ_le hX hZ),
        (isSamplePropensity_iff.mp he₀).2] with ω hsub heω
      have heω' : Q[fun ω' ↦ boolInd (T ω') | sigmaXZ X Z] ω = e₀ (X ω) (Z ω) := heω
      have hsub' : Q[fun ω' ↦ 1 - boolInd (T ω') | sigmaXZ X Z] ω =
          1 - Q[fun ω' ↦ boolInd (T ω') | sigmaXZ X Z] ω := hsub
      simpa [e_t, heω'] using hsub'
    · have hind_rew : ind_t = fun ω ↦ boolInd (T ω) := by
        ext ω; exact (boolInd_eq_indicator T ω).symm
      rw [hind_rew]; simpa [e_t] using (isSamplePropensity_iff.mp he₀).2
  have he_t_lb : ∀ ω, ε ≤ e_t ω := fun ω ↦ by
    cases t
    · simp only [e_t, Bool.false_eq_true, ↓reduceIte]; linarith [(hε_e₀ (X ω) (Z ω)).2]
    · simp only [e_t, ↓reduceIte]; exact (hε_e₀ (X ω) (Z ω)).1.le
  let f_n : ℕ → Ω → ℝ := fun n ω ↦ min ‖m₀ t (X ω) (Z ω)‖ (n : ℝ)
  have hf_n_int : ∀ n, Integrable (f_n n) Q := fun n ↦
    Integrable.of_bound
      ((hg_aesm.norm.aemeasurable.min aemeasurable_const).aestronglyMeasurable) (n : ℝ)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (le_min (norm_nonneg _) (Nat.cast_nonneg n))]
        exact min_le_right _ _)
  have hf_n_sm : ∀ n, StronglyMeasurable[sigmaXZ X Z] (f_n n) := fun n ↦
    ((continuous_norm.measurable.comp hg_meas).min measurable_const).stronglyMeasurable
  have hind_int : Integrable ind_t Q := (integrable_const 1).indicator hmT
  have hf_n_bound : ∀ n, ∫ ω, f_n n ω ∂Q ≤
      ε⁻¹ * (Q.real {ω | T ω = t} * ∫ ω, ‖m₀ t (X ω) (Z ω)‖ ∂(Q[|{ω | T ω = t}])) := fun n ↦ by
    have hprod_int : Integrable (fun ω ↦ ind_t ω * f_n n ω) Q :=
      (hf_n_int n).bdd_mul hind_int.aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
        simpa only [norm_one] using norm_indicator_le_norm_self (fun _ ↦ (1 : ℝ)) ω)
    have hce_mul : Q[fun ω ↦ ind_t ω * f_n n ω | sigmaXZ X Z] =ᵐ[Q]
        fun ω ↦ e_t ω * f_n n ω := by
      filter_upwards [condExp_mul_of_stronglyMeasurable_right (hf_n_sm n) hprod_int hind_int,
        he_t_ce] with ω hpull hce
      change Q[fun ω ↦ ind_t ω * f_n n ω | sigmaXZ X Z] ω = Q[ind_t | sigmaXZ X Z] ω * f_n n ω
        at hpull
      rw [hpull, hce]
    have hε_le : ε * ∫ ω, f_n n ω ∂Q ≤ ∫ ω, e_t ω * f_n n ω ∂Q := by
      rw [← integral_const_mul]
      refine integral_mono ((hf_n_int n).const_mul ε) (integrable_condExp.congr hce_mul) fun ω ↦ ?_
      exact mul_le_mul_of_nonneg_right (he_t_lb ω) (le_min (norm_nonneg _) (Nat.cast_nonneg n))
    have hce_eq : ∫ ω, e_t ω * f_n n ω ∂Q = ∫ ω, ind_t ω * f_n n ω ∂Q := by
      rw [integral_congr_ae hce_mul.symm,
        integral_condExp (sigmaXZ_le hX hZ) (f := fun ω ↦ ind_t ω * f_n n ω)]
    have hind_le : ∫ ω, ind_t ω * f_n n ω ∂Q ≤
        Q.real {ω | T ω = t} * ∫ ω, ‖m₀ t (X ω) (Z ω)‖ ∂(Q[|{ω | T ω = t}]) := by
      rw [measureReal_mul_integral_cond hmT hQUt_ne0 (fun ω ↦ ‖m₀ t (X ω) (Z ω)‖)]
      have hm_norm_int : Integrable ({ω' | T ω' = t}.indicator (fun ω ↦ ‖m₀ t (X ω) (Z ω)‖)) Q :=
        integrable_indicator_of_integrable_cond hmT hQUt_ne0 hm_int_Ut.norm
      refine integral_mono hprod_int hm_norm_int fun ω ↦ ?_
      dsimp only [ind_t, f_n]
      by_cases hω : T ω = t <;> simp [hω]
    have hmul_le := hε_le.trans (hce_eq ▸ hind_le)
    rwa [le_inv_mul_iff₀ hε]
  have hg_int_Q : Integrable (fun ω ↦ m₀ t (X ω) (Z ω)) Q := by
    refine ⟨hg_aesm, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    let C : ℝ := ε⁻¹ * (Q.real {ω | T ω = t} * ∫ ω, ‖m₀ t (X ω) (Z ω)‖ ∂(Q[|{ω | T ω = t}]))
    have hsup_eq : (fun ω ↦ ‖m₀ t (X ω) (Z ω)‖ₑ) =
        fun ω ↦ ⨆ n : ℕ, ENNReal.ofReal (f_n n ω) := by
      ext ω; rw [← ofReal_norm]
      apply le_antisymm
      · obtain ⟨N, hN⟩ := exists_nat_ge ‖m₀ t (X ω) (Z ω)‖
        exact le_iSup_of_le N (ENNReal.ofReal_le_ofReal (le_min le_rfl hN))
      · exact iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _)
    have hfn_meas : ∀ n : ℕ, Measurable (fun ω ↦ ENNReal.ofReal (f_n n ω)) := fun n ↦
      ((hg_meas.mono (sigmaXZ_le hX hZ) le_rfl).norm.min measurable_const).ennreal_ofReal
    have hfn_mono : Monotone (fun n ω ↦ ENNReal.ofReal (f_n n ω)) := fun i j hij ω ↦
      ENNReal.ofReal_le_ofReal (min_le_min le_rfl (Nat.cast_le.mpr hij))
    rw [hsup_eq, lintegral_iSup hfn_meas hfn_mono]
    refine lt_of_le_of_lt (iSup_le fun n ↦ ?_) (ENNReal.ofReal_lt_top (r := C))
    rw [← ofReal_integral_eq_lintegral_ofReal (hf_n_int n)
      (Eventually.of_forall fun ω ↦ le_min (norm_nonneg _) (Nat.cast_nonneg n))]
    exact ENNReal.ofReal_le_ofReal (hf_n_bound n)
  have hY₀_int_Q : Integrable (Y false) Q := hY₀_2Q.integrable one_le_two
  have hY₁_int_Q : Integrable (Y true) Q := hY₁_2Q.integrable one_le_two
  have hYobs_int_Q : Integrable (realizedOutcome T Y) Q := hY₀_int_Q.realizedOutcome hT hY₁_int_Q
  have hYt_2Q : MemLp (Y t) 2 Q := by cases t <;> assumption
  have hfact_ae : Q[fun ω ↦ ind_t ω * realizedOutcome T Y ω | sigmaXZ X Z] =ᵐ[Q]
      fun ω ↦ e_t ω * Q[Y t | sigmaXZ X Z] ω := by
    cases t
    · have h1 := condExp_indicator_false_mul_realizedOutcome_ae_eq
        (sigmaXZ_le hX hZ) hT hY₀_meas hY₁_meas hY₀_int_Q (isSampleUnconfounded_iff.mp hA2)
      filter_upwards [h1, propensityScore_ae_eq_samplePropensity he₀] with ω hω heω
      have hω' : Q[fun ω' ↦ ind_t ω' * realizedOutcome T Y ω' | sigmaXZ X Z] ω =
          (1 - propensityScore T (sigmaXZ X Z) Q ω) * Q[Y false | sigmaXZ X Z] ω := hω
      rw [hω', heω]; rfl
    · have h1 := condExp_indicator_true_mul_realizedOutcome_ae_eq
        (sigmaXZ_le hX hZ) hT hY₀_meas hY₁_meas hY₁_int_Q (isSampleUnconfounded_iff.mp hA2)
      filter_upwards [h1, propensityScore_ae_eq_samplePropensity he₀] with ω hω heω
      have hω' : Q[fun ω' ↦ ind_t ω' * realizedOutcome T Y ω' | sigmaXZ X Z] ω =
          propensityScore T (sigmaXZ X Z) Q ω * Q[Y true | sigmaXZ X Z] ω := hω
      rw [hω', heω]; rfl
  have he_t_meas : Measurable[sigmaXZ X Z] e_t := by
    cases t
    · exact measurable_const.sub (measurable_sigmaXZ_comp (isSamplePropensity_iff.mp he₀).1)
    · exact measurable_sigmaXZ_comp (isSamplePropensity_iff.mp he₀).1
  have he_t_bd : ∀ ω, |e_t ω| ≤ 1 := fun ω ↦ by
    have h := hε_e₀ (X ω) (Z ω)
    cases t <;> dsimp only [e_t] <;> simp only [Bool.false_eq_true, ↓reduceIte, abs_le] <;>
      constructor <;> linarith [h.1, h.2, hε]
  have hLHS_int : Integrable (fun ω ↦ e_t ω * Q[Y t | sigmaXZ X Z] ω) Q :=
    integrable_condExp.bdd_mul ((he_t_meas.mono (sigmaXZ_le hX hZ) le_rfl).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using he_t_bd ω)
  have hRHS_int : Integrable (fun ω ↦ e_t ω * m₀ t (X ω) (Z ω)) Q :=
    hg_int_Q.bdd_mul ((he_t_meas.mono (sigmaXZ_le hX hZ) le_rfl).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using he_t_bd ω)
  have hset_eq : ∀ s : Set Ω, MeasurableSet[sigmaXZ X Z] s → Q s < ⊤ →
      ∫ ω in s, e_t ω * m₀ t (X ω) (Z ω) ∂Q = ∫ ω in s, e_t ω * Q[Y t | sigmaXZ X Z] ω ∂Q := by
    intro s hs _
    have hsΩ : MeasurableSet s := sigmaXZ_le hX hZ s hs
    have h1 : ∫ ω in s, e_t ω * Q[Y t | sigmaXZ X Z] ω ∂Q =
        ∫ ω in s, ind_t ω * realizedOutcome T Y ω ∂Q := by
      have hind_Yobs_int : Integrable (fun ω ↦ ind_t ω * realizedOutcome T Y ω) Q :=
        hYobs_int_Q.bdd_mul ((measurable_const.indicator hmT).aestronglyMeasurable)
          (Eventually.of_forall fun ω ↦ by
            simpa only [norm_one] using norm_indicator_le_norm_self (fun _ ↦ (1 : ℝ)) ω)
      rw [← setIntegral_condExp (sigmaXZ_le hX hZ) hind_Yobs_int hs]
      exact setIntegral_congr_ae hsΩ (hfact_ae.symm.mono fun _ h _ ↦ h)
    have h2 : ∫ ω in s, ind_t ω * realizedOutcome T Y ω ∂Q =
        Q.real {ω | T ω = t} * ∫ ω in s, realizedOutcome T Y ω ∂(Q[|{ω | T ω = t}]) := by
      have hind_s : (fun ω ↦ s.indicator (fun ω' ↦ ind_t ω' * realizedOutcome T Y ω') ω) =
          {ω' | T ω' = t}.indicator (fun ω ↦ s.indicator (realizedOutcome T Y) ω) := by
        ext ω; by_cases hωs : ω ∈ s <;> by_cases hωT : T ω = t <;> simp [ind_t, hωs, hωT]
      rw [← integral_indicator hsΩ, hind_s, ← measureReal_mul_integral_cond hmT hQUt_ne0,
        integral_indicator hsΩ]
    have h3 : ∫ ω in s, realizedOutcome T Y ω ∂(Q[|{ω | T ω = t}]) =
        ∫ ω in s, m₀ t (X ω) (Z ω) ∂(Q[|{ω | T ω = t}]) := by
      have hYobs_Ut : Integrable (realizedOutcome T Y) (Q[|{ω | T ω = t}]) :=
        integrable_cond_of_integrable hYobs_int_Q
      rw [← setIntegral_condExp (sigmaXZ_le hX hZ) hYobs_Ut hs]
      exact setIntegral_congr_ae hsΩ (hm_ce.mono fun _ h _ ↦ h)
    have h4 : Q.real {ω | T ω = t} * ∫ ω in s, m₀ t (X ω) (Z ω) ∂(Q[|{ω | T ω = t}]) =
        ∫ ω in s, ind_t ω * m₀ t (X ω) (Z ω) ∂Q := by
      have hind_s : {ω' | T ω' = t}.indicator
          (fun ω ↦ s.indicator (fun ω' ↦ m₀ t (X ω') (Z ω')) ω) =
          fun ω ↦ s.indicator (fun ω' ↦ ind_t ω' * m₀ t (X ω') (Z ω')) ω := by
        ext ω; by_cases hωs : ω ∈ s <;> by_cases hωT : T ω = t <;> simp [ind_t, hωs, hωT]
      rw [← integral_indicator hsΩ, measureReal_mul_integral_cond hmT hQUt_ne0, hind_s,
        integral_indicator hsΩ]
    have h5 : ∫ ω in s, ind_t ω * m₀ t (X ω) (Z ω) ∂Q =
        ∫ ω in s, e_t ω * m₀ t (X ω) (Z ω) ∂Q := by
      have hind_m_int : Integrable (fun ω ↦ ind_t ω * m₀ t (X ω) (Z ω)) Q :=
        hg_int_Q.bdd_mul ((measurable_const.indicator hmT).aestronglyMeasurable)
          (Eventually.of_forall fun ω ↦ by
            simpa only [norm_one] using norm_indicator_le_norm_self (fun _ ↦ (1 : ℝ)) ω)
      have hmul_ce : Q[fun ω ↦ ind_t ω * m₀ t (X ω) (Z ω) | sigmaXZ X Z] =ᵐ[Q]
          fun ω ↦ e_t ω * m₀ t (X ω) (Z ω) := by
        filter_upwards [condExp_mul_of_stronglyMeasurable_right hg_meas.stronglyMeasurable
          hind_m_int hind_int, he_t_ce] with ω hpull hce
        change Q[fun ω ↦ ind_t ω * m₀ t (X ω) (Z ω) | sigmaXZ X Z] ω =
          Q[ind_t | sigmaXZ X Z] ω * m₀ t (X ω) (Z ω) at hpull
        rw [hpull, hce]
      rw [← setIntegral_condExp (sigmaXZ_le hX hZ) hind_m_int hs]
      exact setIntegral_congr_ae hsΩ (hmul_ce.mono fun _ h _ ↦ h)
    rw [h1, h2, h3, h4, h5]
  have hae_mul : (fun ω ↦ e_t ω * m₀ t (X ω) (Z ω)) =ᵐ[Q]
      fun ω ↦ e_t ω * Q[Y t | sigmaXZ X Z] ω := by
    have hsm_L : StronglyMeasurable[sigmaXZ X Z] (fun ω ↦ e_t ω * Q[Y t | sigmaXZ X Z] ω) :=
      he_t_meas.stronglyMeasurable.mul (stronglyMeasurable_condExp (m := sigmaXZ X Z))
    have hsm_R : StronglyMeasurable[sigmaXZ X Z] (fun ω ↦ e_t ω * m₀ t (X ω) (Z ω)) :=
      he_t_meas.stronglyMeasurable.mul hg_meas.stronglyMeasurable
    have hce_1 := ae_eq_condExp_of_forall_setIntegral_eq (sigmaXZ_le hX hZ) hLHS_int
      (fun _ _ _ ↦ hRHS_int.integrableOn) hset_eq hsm_R.aestronglyMeasurable
    have hce_2 : Q[fun ω ↦ e_t ω * Q[Y t | sigmaXZ X Z] ω | sigmaXZ X Z] =ᵐ[Q]
        fun ω ↦ e_t ω * Q[Y t | sigmaXZ X Z] ω :=
      EventuallyEq.of_eq (condExp_of_stronglyMeasurable (sigmaXZ_le hX hZ) hsm_L hLHS_int)
    exact hce_1.trans hce_2
  have hcond : Q[Y t | sigmaXZ X Z] =ᵐ[Q] fun ω ↦ m₀ t (X ω) (Z ω) := by
    filter_upwards [hae_mul] with ω hω
    have het_ne : e_t ω ≠ 0 := (hε.trans_le (he_t_lb ω)).ne'
    exact (mul_left_cancel₀ het_ne hω).symm
  exact (hYt_2Q.condExp (m := sigmaXZ X Z) one_le_two).ae_eq hcond

/-- Under `(A2)` and `(A3)`, finite second moment of the observed outcome `realizedOutcome T Y`
under `P` implies `MemLp (Y t) 2 (sampledMeasure P S)` for every treatment arm `t`. -/
theorem memLp_two_potential_sampled_of_realized
    [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
    (hY_real : MemLp (realizedOutcome T Y) 2 P)
    (hπS : IsSamplingProb P X A S πS) (he₀ : IsSamplePropensity P X Z T S e₀)
    (hA2 : IsSampleUnconfounded P X Z T S Y hX hZ) (hov : HasAreaCausalOverlap πS πA₀ e₀)
    (t : Bool) : MemLp (Y t) 2 (sampledMeasure P S) := by
  let Q := sampledMeasure P S
  have hS0 : P {ω | S ω = true} ≠ 0 := sampling_measure_ne_zero_of_overlap hX hA hS hπS hov
  have : IsProbabilityMeasure Q := isProbabilityMeasure_sampledMeasure hS0
  have hY_real_2Q : MemLp (realizedOutcome T Y) 2 Q := memLp_two_sampledMeasure_of_memLp hS0 hY_real
  have hY_real_sq_int : Integrable (fun ω ↦ realizedOutcome T Y ω ^ 2) Q := hY_real_2Q.integrable_sq
  obtain ⟨ε, hε, _, _, hε_e₀⟩ := hasAreaCausalOverlap_iff.mp hov
  let ind_t : Ω → ℝ := {ω' | T ω' = t}.indicator (fun _ ↦ (1 : ℝ))
  let e_t : Ω → ℝ := fun ω ↦ if t then e₀ (X ω) (Z ω) else 1 - e₀ (X ω) (Z ω)
  have he_t_ce : Q[ind_t | sigmaXZ X Z] =ᵐ[Q] e_t := by
    cases t
    · have hind_rew : ind_t = fun ω ↦ 1 - boolInd (T ω) := by
        ext ω; exact (one_sub_boolInd_eq_indicator T ω).symm
      rw [hind_rew]
      filter_upwards [condExp_boolInd_eq_one_sub hT (sigmaXZ_le hX hZ),
        (isSamplePropensity_iff.mp he₀).2] with ω hsub heω
      have heω' : Q[fun ω' ↦ boolInd (T ω') | sigmaXZ X Z] ω = e₀ (X ω) (Z ω) := heω
      have hsub' : Q[fun ω' ↦ 1 - boolInd (T ω') | sigmaXZ X Z] ω =
          1 - Q[fun ω' ↦ boolInd (T ω') | sigmaXZ X Z] ω := hsub
      simpa [e_t, heω'] using hsub'
    · have hind_rew : ind_t = fun ω ↦ boolInd (T ω) := by
        ext ω; exact (boolInd_eq_indicator T ω).symm
      rw [hind_rew]; simpa [e_t] using (isSamplePropensity_iff.mp he₀).2
  have he_t_lb : ∀ ω, ε ≤ e_t ω := fun ω ↦ by
    cases t
    · simp only [e_t, Bool.false_eq_true, ↓reduceIte]; linarith [(hε_e₀ (X ω) (Z ω)).2]
    · simp only [e_t, ↓reduceIte]; exact (hε_e₀ (X ω) (Z ω)).1.le
  have hYt_meas : Measurable (Y t) := by cases t <;> assumption
  let f_n : ℕ → Ω → ℝ := fun n ω ↦ min (Y t ω ^ 2) (n : ℝ)
  have hmH : MeasurableSpace.comap (fun ω ↦ (Y false ω, Y true ω)) inferInstance ≤ mΩ :=
    (hY₀_meas.prodMk hY₁_meas).comap_le
  have hmF : MeasurableSpace.comap T inferInstance ≤ mΩ := hT.comap_le
  have hmG : sigmaXZ X Z ≤ mΩ := sigmaXZ_le hX hZ
  have hYt_mH : Measurable[MeasurableSpace.comap (fun ω ↦ (Y false ω, Y true ω)) inferInstance]
      (Y t) := by
    cases t
    · exact measurable_fst.comp (comap_measurable _)
    · exact measurable_snd.comp (comap_measurable _)
  have hf_n_mH : ∀ n, Measurable[MeasurableSpace.comap
      (fun ω ↦ (Y false ω, Y true ω)) inferInstance] (f_n n) := fun n ↦
    (hYt_mH.pow_const 2).min measurable_const
  have hf_n_int : ∀ n, Integrable (f_n n) Q := fun n ↦
    Integrable.of_bound ((hYt_meas.pow_const 2).min measurable_const).aestronglyMeasurable
      (n : ℝ) (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (le_min (sq_nonneg _) (Nat.cast_nonneg n))]
        exact min_le_right _ _)
  have hCI : CondIndep (sigmaXZ X Z) (MeasurableSpace.comap T inferInstance)
      (MeasurableSpace.comap (fun ω ↦ (Y false ω, Y true ω)) inferInstance) hmG Q :=
    (isSampleUnconfounded_iff (mΩ := mΩ)).mp hA2
  have hB : MeasurableSet[MeasurableSpace.comap T inferInstance] {ω | T ω = t} :=
    ⟨{t}, measurableSet_singleton t, rfl⟩
  have hf_n_bound : ∀ n : ℕ, ∫ ω, f_n n ω ∂Q ≤ ε⁻¹ * ∫ ω, realizedOutcome T Y ω ^ 2 ∂Q :=
    fun n ↦ by
      have hsplit := integral_indicator_mul_eq_of_condIndep (mΩ := mΩ) hmF hmG hmH hCI hB
        ((hf_n_mH n).mono le_sup_left le_rfl) (hf_n_int n)
      change ∫ ω, ind_t ω * f_n n ω ∂Q = ∫ ω, Q[ind_t | sigmaXZ X Z] ω * f_n n ω ∂Q at hsplit
      have he_eq : ∫ ω, Q[ind_t | sigmaXZ X Z] ω * f_n n ω ∂Q = ∫ ω, e_t ω * f_n n ω ∂Q := by
        refine integral_congr_ae ?_
        filter_upwards [he_t_ce] with ω hce
        rw [hce]
      have hind_int : Integrable ind_t Q :=
        (integrable_const 1).indicator (hT (measurableSet_singleton t))
      have hprod_int : Integrable (fun ω ↦ ind_t ω * f_n n ω) Q :=
        (hf_n_int n).bdd_mul hind_int.aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
          simpa only [norm_one] using norm_indicator_le_norm_self (fun _ ↦ (1 : ℝ)) ω)
      have het_int : Integrable (fun ω ↦ e_t ω * f_n n ω) Q := by
        refine (hf_n_int n).bdd_mul (c := 1) ?_ (Eventually.of_forall fun ω ↦ ?_)
        · cases t
          · exact (measurable_const.sub
              ((isSamplePropensity_iff.mp he₀).1.comp (hX.prodMk hZ))).aestronglyMeasurable
          · exact ((isSamplePropensity_iff.mp he₀).1.comp (hX.prodMk hZ)).aestronglyMeasurable
        · have h := hε_e₀ (X ω) (Z ω)
          rw [Real.norm_eq_abs, abs_le]
          cases t <;> dsimp only [e_t] <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
            constructor <;> linarith [h.1, h.2, hε]
      have hε_le : ε * ∫ ω, f_n n ω ∂Q ≤ ∫ ω, e_t ω * f_n n ω ∂Q := by
        rw [← integral_const_mul]
        refine integral_mono ((hf_n_int n).const_mul ε) het_int fun ω ↦ ?_
        exact mul_le_mul_of_nonneg_right (he_t_lb ω) (le_min (sq_nonneg _) (Nat.cast_nonneg n))
      have hind_le : ∫ ω, ind_t ω * f_n n ω ∂Q ≤ ∫ ω, realizedOutcome T Y ω ^ 2 ∂Q := by
        refine integral_mono hprod_int hY_real_sq_int fun ω ↦ ?_
        dsimp only [ind_t, f_n]
        by_cases hω : T ω = t
        · simp [hω, realizedOutcome_apply]
        · simp [hω, sq_nonneg]
      rw [← he_eq, ← hsplit] at hε_le
      have hmul := hε_le.trans hind_le
      rwa [le_inv_mul_iff₀ hε]
  refine (memLp_two_iff_integrable_sq hYt_meas.aestronglyMeasurable).mpr ?_
  refine ⟨(hYt_meas.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hsup_eq : (fun ω ↦ ‖Y t ω ^ 2‖ₑ) = fun ω ↦ ⨆ n : ℕ, ENNReal.ofReal (f_n n ω) := by
    ext ω; rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)]
    apply le_antisymm
    · obtain ⟨N, hN⟩ := exists_nat_ge (Y t ω ^ 2)
      exact le_iSup_of_le N (ENNReal.ofReal_le_ofReal (le_min le_rfl hN))
    · exact iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _)
  have hfn_meas : ∀ n : ℕ, Measurable (fun ω ↦ ENNReal.ofReal (f_n n ω)) := fun n ↦
    ((hYt_meas.pow_const 2).min measurable_const).ennreal_ofReal
  have hfn_mono : Monotone (fun n ω ↦ ENNReal.ofReal (f_n n ω)) := fun i j hij ω ↦
    ENNReal.ofReal_le_ofReal (min_le_min le_rfl (Nat.cast_le.mpr hij))
  rw [hsup_eq, lintegral_iSup hfn_meas hfn_mono]
  refine lt_of_le_of_lt (iSup_le fun n ↦ ?_)
    (ENNReal.ofReal_lt_top (r := ε⁻¹ * ∫ ω, realizedOutcome T Y ω ^ 2 ∂Q))
  rw [← ofReal_integral_eq_lintegral_ofReal (hf_n_int n)
    (Eventually.of_forall fun ω ↦ le_min (sq_nonneg _) (Nat.cast_nonneg n))]
  exact ENNReal.ofReal_le_ofReal (hf_n_bound n)

/-- Under `(A1)` and `(A3)`, `MemLp (Y t) 2 (sampledMeasure P S)` implies `MemLp (Y t) 2 P`. -/
theorem memLp_two_potential_of_sampled_of_samplingIgnorable
    [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
    (hπS : IsSamplingProb P X A S πS)
    (hA1 : IsSamplingIgnorable P X Z A T S Y hX hA)
    (hov : HasAreaCausalOverlap πS πA₀ e₀) (t : Bool)
    (hYt_Q : MemLp (Y t) 2 (sampledMeasure P S)) :
    MemLp (Y t) 2 P := by
  let Q := sampledMeasure P S
  have hS0 : P {ω | S ω = true} ≠ 0 := sampling_measure_ne_zero_of_overlap hX hA hS hπS hov
  have hYt_sq_Q : Integrable (fun ω ↦ Y t ω ^ 2) Q := hYt_Q.integrable_sq
  obtain ⟨ε, hε, hε_πS, _, _⟩ := hasAreaCausalOverlap_iff.mp hov
  have hYt_meas : Measurable (Y t) := by cases t <;> assumption
  let f_n : ℕ → Ω → ℝ := fun n ω ↦ min (Y t ω ^ 2) (n : ℝ)
  have hmH : MeasurableSpace.comap (fun ω ↦ (Y false ω, Y true ω, T ω, Z ω)) inferInstance ≤ mΩ :=
    (hY₀_meas.prodMk (hY₁_meas.prodMk (hT.prodMk hZ))).comap_le
  have hmF : MeasurableSpace.comap S inferInstance ≤ mΩ := hS.comap_le
  have hmG : sigmaXA X A ≤ mΩ := sigmaXA_le hX hA
  have hCI : CondIndep (sigmaXA X A) (MeasurableSpace.comap S inferInstance)
      (MeasurableSpace.comap (fun ω ↦ (Y false ω, Y true ω, T ω, Z ω)) inferInstance) hmG P :=
    ((isSamplingIgnorable_iff (mΩ := mΩ)).mp hA1).symm
  have hYt_mH : Measurable[MeasurableSpace.comap
      (fun ω ↦ (Y false ω, Y true ω, T ω, Z ω)) inferInstance] (Y t) := by
    cases t
    · exact measurable_fst.comp (comap_measurable _)
    · exact (measurable_fst.comp measurable_snd).comp (comap_measurable _)
  have hf_n_mH : ∀ n, Measurable[MeasurableSpace.comap
      (fun ω ↦ (Y false ω, Y true ω, T ω, Z ω)) inferInstance] (f_n n) := fun n ↦
    (hYt_mH.pow_const 2).min measurable_const
  have hf_n_int : ∀ n, Integrable (f_n n) P := fun n ↦
    Integrable.of_bound ((hYt_meas.pow_const 2).min measurable_const).aestronglyMeasurable
      (n : ℝ) (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (le_min (sq_nonneg _) (Nat.cast_nonneg n))]
        exact min_le_right _ _)
  have hB : MeasurableSet[MeasurableSpace.comap S inferInstance] {ω | S ω = true} :=
    ⟨{true}, measurableSet_singleton true, rfl⟩
  have hf_n_bound : ∀ n : ℕ,
      ∫ ω, f_n n ω ∂P ≤ ε⁻¹ * (P.real {ω | S ω = true} * ∫ ω, Y t ω ^ 2 ∂Q) := fun n ↦ by
    have hsplit := integral_indicator_mul_eq_of_condIndep (mΩ := mΩ) hmF hmG hmH hCI hB
      ((hf_n_mH n).mono le_sup_left le_rfl) (hf_n_int n)
    have hB_ind : {ω | S ω = true}.indicator (fun _ ↦ (1 : ℝ)) = fun ω ↦ boolInd (S ω) := by
      ext ω; exact (boolInd_eq_indicator S ω).symm
    rw [hB_ind] at hsplit
    have hRHS_ce : ∫ ω, P[fun ω' ↦ boolInd (S ω') | sigmaXA X A] ω * f_n n ω ∂P =
        ∫ ω, πS (X ω) (A ω) * f_n n ω ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [(isSamplingProb_iff.mp hπS).2] with ω hω
      have hω' : P[fun ω' ↦ boolInd (S ω') | sigmaXA X A] ω = πS (X ω) (A ω) := hω
      rw [hω']
    have hπ_int : Integrable (fun ω ↦ πS (X ω) (A ω) * f_n n ω) P :=
      (hf_n_int n).bdd_mul (c := 1)
        ((isSamplingProb_iff.mp hπS).1.comp (hX.prodMk hA)).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by
          have h := hε_πS (A ω) (X ω)
          rw [Real.norm_eq_abs, abs_le]
          exact ⟨by linarith [h.1, hε], by linarith [h.2]⟩)
    have hε_le : ε * ∫ ω, f_n n ω ∂P ≤ ∫ ω, πS (X ω) (A ω) * f_n n ω ∂P := by
      rw [← integral_const_mul]
      refine integral_mono ((hf_n_int n).const_mul ε) hπ_int fun ω ↦ ?_
      exact mul_le_mul_of_nonneg_right (hε_πS (A ω) (X ω)).1.le
        (le_min (sq_nonneg _) (Nat.cast_nonneg n))
    have hLHS_eq : ∫ ω, boolInd (S ω) * f_n n ω ∂P = P.real {ω | S ω = true} * ∫ ω, f_n n ω ∂Q :=
      integral_boolInd_mul_eq hS hS0 (f_n n)
    have hQ_le : ∫ ω, f_n n ω ∂Q ≤ ∫ ω, Y t ω ^ 2 ∂Q := by
      have hf_n_Q : Integrable (f_n n) Q := by
        dsimp only [Q]; rw [sampledMeasure_def]; exact integrable_cond_of_integrable (hf_n_int n)
      exact integral_mono hf_n_Q hYt_sq_Q fun ω ↦ min_le_left _ _
    rw [← hRHS_ce, ← hsplit, hLHS_eq] at hε_le
    have hmul := hε_le.trans (mul_le_mul_of_nonneg_left hQ_le measureReal_nonneg)
    rwa [le_inv_mul_iff₀ hε]
  refine (memLp_two_iff_integrable_sq hYt_meas.aestronglyMeasurable).mpr ?_
  refine ⟨(hYt_meas.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hsup_eq : (fun ω ↦ ‖Y t ω ^ 2‖ₑ) = fun ω ↦ ⨆ n : ℕ, ENNReal.ofReal (f_n n ω) := by
    ext ω; rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)]
    apply le_antisymm
    · obtain ⟨N, hN⟩ := exists_nat_ge (Y t ω ^ 2)
      exact le_iSup_of_le N (ENNReal.ofReal_le_ofReal (le_min le_rfl hN))
    · exact iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _)
  have hfn_meas : ∀ n : ℕ, Measurable (fun ω ↦ ENNReal.ofReal (f_n n ω)) := fun n ↦
    ((hYt_meas.pow_const 2).min measurable_const).ennreal_ofReal
  have hfn_mono : Monotone (fun n ω ↦ ENNReal.ofReal (f_n n ω)) := fun i j hij ω ↦
    ENNReal.ofReal_le_ofReal (min_le_min le_rfl (Nat.cast_le.mpr hij))
  rw [hsup_eq, lintegral_iSup hfn_meas hfn_mono]
  refine lt_of_le_of_lt (iSup_le fun n ↦ ?_)
    (ENNReal.ofReal_lt_top (r := ε⁻¹ * (P.real {ω | S ω = true} * ∫ ω, Y t ω ^ 2 ∂Q)))
  rw [← ofReal_integral_eq_lintegral_ofReal (hf_n_int n)
    (Eventually.of_forall fun ω ↦ le_min (sq_nonneg _) (Nat.cast_nonneg n))]
  exact ENNReal.ofReal_le_ofReal (hf_n_bound n)

/-- Under `(A1)`–`(A3)`, finite second moment of the observed outcome `realizedOutcome T Y`
implies `MemLp (Y t) 2 P` for both potential outcomes `t ∈ {false, true}`. -/
theorem memLp_two_potential_of_realized
    [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
    (hY_real : MemLp (realizedOutcome T Y) 2 P)
    (hπS : IsSamplingProb P X A S πS) (he₀ : IsSamplePropensity P X Z T S e₀)
    (hA1 : IsSamplingIgnorable P X Z A T S Y hX hA)
    (hA2 : IsSampleUnconfounded P X Z T S Y hX hZ) (hov : HasAreaCausalOverlap πS πA₀ e₀)
    (t : Bool) : MemLp (Y t) 2 P :=
  memLp_two_potential_of_sampled_of_samplingIgnorable hX hZ hA hT hS hY₀_meas hY₁_meas hπS hA1 hov t
    (memLp_two_potential_sampled_of_realized hX hZ hA hT hS hY₀_meas hY₁_meas hY_real hπS he₀ hA2
      hov t)

/-- Under overlap `(A3)` and $L^2(P)$ potential outcomes, the true outcome regressions
$m_t(X, Z)$ belong to $L^2(P[\cdot \mid S = 1])$. -/
theorem memLp_two_outcomeReg_of_memLp
    [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ} {m₀ : Bool → 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
    (hY₀_2 : MemLp (Y false) 2 P) (hY₁_2 : MemLp (Y true) 2 P)
    (hπS : IsSamplingProb P X A S πS) (he₀ : IsSamplePropensity P X Z T S e₀)
    (hm₀ : IsOutcomeRegression P X Z T S (realizedOutcome T Y) m₀)
    (hA2 : IsSampleUnconfounded P X Z T S Y hX hZ) (hov : HasAreaCausalOverlap πS πA₀ e₀)
    (t : Bool) : MemLp (fun ω ↦ m₀ t (X ω) (Z ω)) 2 (sampledMeasure P S) := by
  have hS0 : P {ω | S ω = true} ≠ 0 := sampling_measure_ne_zero_of_overlap hX hA hS hπS hov
  exact memLp_two_outcomeReg_of_sampled hX hZ hA hT hS hY₀_meas hY₁_meas
    (memLp_two_sampledMeasure_of_memLp hS0 hY₀_2) (memLp_two_sampledMeasure_of_memLp hS0 hY₁_2)
    hπS he₀ hm₀ hA2 hov t

/-- Integrability of `drScore` from product integrability hypotheses on `sampledMeasure P S`. -/
theorem integrable_drScore_of_prod
    [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ}
    {m : Bool → 𝒳 → 𝒵 → ℝ} {e : 𝒳 → 𝒵 → ℝ} {πA : 𝒜 → 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S)
    (hπS : IsSamplingProb P X A S πS) (hπA₀ : IsSampleAreaProb P X Z A S πA₀)
    (hov : HasAreaCausalOverlap πS πA₀ e₀) (j : 𝒜)
    (he_meas : Measurable (Function.uncurry e))
    {δ : ℝ} (hδ : 0 < δ)
    (he_ov : ∀ᵐ ω ∂(sampledMeasure P S), δ ≤ e (X ω) (Z ω) ∧ e (X ω) (Z ω) ≤ 1 - δ)
    (hm_int : ∀ t, Integrable (fun ω ↦ m t (X ω) (Z ω)) (sampledMeasure P S))
    (hπAm_int : ∀ t, Integrable (fun ω ↦ πA j (X ω) (Z ω) * m t (X ω) (Z ω))
      (sampledMeasure P S))
    (hπAY_int : ∀ t, Integrable (fun ω ↦ πA j (X ω) (Z ω) * Y t ω) (sampledMeasure P S)) :
    Integrable (fun ω ↦ drScore πS (areaProb P A) m e πA j
      (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (A ω) (S ω)) P := by
  let Q := sampledMeasure P S
  have hS0 : P {ω | S ω = true} ≠ 0 := sampling_measure_ne_zero_of_overlap hX hA hS hπS hov
  have hp_pos : 0 < areaProb P A j := areaProb_pos_of_overlap hX hZ hA hS hπS hπA₀ hov j
  obtain ⟨ε, hε, hε_πS, _, _⟩ := hasAreaCausalOverlap_iff.mp hov
  let wS : Ω → ℝ := fun ω ↦ (πS (X ω) j * areaProb P A j)⁻¹
  have hwS_meas : Measurable wS := by
    have hπ_j : Measurable (fun x : 𝒳 ↦ πS x j) :=
      (isSamplingProb_iff.mp hπS).1.comp (measurable_id.prodMk measurable_const)
    exact ((hπ_j.comp hX).mul measurable_const).inv
  have hwS_bd : ∀ ω, ‖wS ω‖ ≤ (ε * areaProb P A j)⁻¹ := fun ω ↦
    norm_inv_piS_mul_areaProb_le hε j (fun x ↦ (hε_πS j x).1.le) hp_pos ω
  have hm_sub_int : ∀ t, Integrable (fun ω ↦ πA j (X ω) (Z ω) *
      (Y t ω - m t (X ω) (Z ω))) Q := fun t ↦ by
    have heq : (fun ω ↦ πA j (X ω) (Z ω) * (Y t ω - m t (X ω) (Z ω))) =
        fun ω ↦ πA j (X ω) (Z ω) * Y t ω - πA j (X ω) (Z ω) * m t (X ω) (Z ω) := by
      ext ω; ring
    rw [heq]; exact (hπAY_int t).sub (hπAm_int t)
  have he_m : Measurable (fun ω ↦ e (X ω) (Z ω)) := he_meas.comp (hX.prodMk hZ)
  have ht1_int : Integrable (fun ω ↦ πA j (X ω) (Z ω) *
      (boolInd (T ω) * (realizedOutcome T Y ω - m true (X ω) (Z ω)) / e (X ω) (Z ω))) Q := by
    have hrew : (fun ω ↦ πA j (X ω) (Z ω) *
        (boolInd (T ω) * (realizedOutcome T Y ω - m true (X ω) (Z ω)) / e (X ω) (Z ω))) =
        fun ω ↦ (boolInd (T ω) * (e (X ω) (Z ω))⁻¹) *
          (πA j (X ω) (Z ω) * (Y true ω - m true (X ω) (Z ω))) := by
      ext ω; cases hTω : T ω <;> simp [realizedOutcome_apply, hTω, div_eq_mul_inv]; ring
    rw [hrew]
    refine (hm_sub_int true).bdd_mul (c := δ⁻¹)
      ((measurable_boolInd_comp hT).mul he_m.inv).aestronglyMeasurable ?_
    filter_upwards [he_ov] with ω hω
    have hpos : 0 < e (X ω) (Z ω) := hδ.trans_le hω.1
    rw [norm_mul, Real.norm_eq_abs (e (X ω) (Z ω))⁻¹, abs_inv, abs_of_pos hpos]
    calc ‖boolInd (T ω)‖ * (e (X ω) (Z ω))⁻¹
        ≤ 1 * (e (X ω) (Z ω))⁻¹ :=
          mul_le_mul_of_nonneg_right (norm_boolInd_le_one (T ω)) (inv_nonneg.mpr hpos.le)
      _ = (e (X ω) (Z ω))⁻¹ := one_mul _
      _ ≤ δ⁻¹ := inv_anti₀ hδ hω.1
  have ht0_int : Integrable (fun ω ↦ πA j (X ω) (Z ω) *
      ((1 - boolInd (T ω)) * (realizedOutcome T Y ω - m false (X ω) (Z ω)) /
        (1 - e (X ω) (Z ω)))) Q := by
    have hrew : (fun ω ↦ πA j (X ω) (Z ω) *
        ((1 - boolInd (T ω)) * (realizedOutcome T Y ω - m false (X ω) (Z ω)) /
          (1 - e (X ω) (Z ω)))) =
        fun ω ↦ ((1 - boolInd (T ω)) * (1 - e (X ω) (Z ω))⁻¹) *
          (πA j (X ω) (Z ω) * (Y false ω - m false (X ω) (Z ω))) := by
      ext ω; cases hTω : T ω <;> simp [realizedOutcome_apply, hTω, div_eq_mul_inv]; ring
    rw [hrew]
    refine (hm_sub_int false).bdd_mul (c := δ⁻¹)
      ((measurable_const.sub (measurable_boolInd_comp hT)).mul
        (measurable_const.sub he_m).inv).aestronglyMeasurable ?_
    filter_upwards [he_ov] with ω hω
    have hpos : 0 < 1 - e (X ω) (Z ω) := by linarith [hω.2]
    have hge : δ ≤ 1 - e (X ω) (Z ω) := by linarith [hω.2]
    rw [norm_mul, Real.norm_eq_abs (1 - e (X ω) (Z ω))⁻¹, abs_inv, abs_of_pos hpos]
    calc ‖1 - boolInd (T ω)‖ * (1 - e (X ω) (Z ω))⁻¹
        ≤ 1 * (1 - e (X ω) (Z ω))⁻¹ :=
          mul_le_mul_of_nonneg_right (norm_one_sub_boolInd_le_one (T ω)) (inv_nonneg.mpr hpos.le)
      _ = (1 - e (X ω) (Z ω))⁻¹ := one_mul _
      _ ≤ δ⁻¹ := inv_anti₀ hδ hge
  have htermA_int : Integrable (fun ω ↦ areaInd j (A ω) *
      (m true (X ω) (Z ω) - m false (X ω) (Z ω))) Q :=
    ((hm_int true).sub (hm_int false)).bdd_mul
      (measurable_areaInd_comp hA j).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ norm_areaInd_le_one j (A ω))
  have hinner_int : Integrable (fun ω ↦ wS ω *
      (πA j (X ω) (Z ω) * (boolInd (T ω) * (realizedOutcome T Y ω - m true (X ω) (Z ω)) /
        e (X ω) (Z ω) - (1 - boolInd (T ω)) * (realizedOutcome T Y ω - m false (X ω) (Z ω)) /
        (1 - e (X ω) (Z ω))) +
        areaInd j (A ω) * (m true (X ω) (Z ω) - m false (X ω) (Z ω)))) Q := by
    have hpart1 : (fun ω ↦ πA j (X ω) (Z ω) *
        (boolInd (T ω) * (realizedOutcome T Y ω - m true (X ω) (Z ω)) / e (X ω) (Z ω) -
          (1 - boolInd (T ω)) * (realizedOutcome T Y ω - m false (X ω) (Z ω)) /
          (1 - e (X ω) (Z ω)))) =
        fun ω ↦ πA j (X ω) (Z ω) * (boolInd (T ω) *
          (realizedOutcome T Y ω - m true (X ω) (Z ω)) / e (X ω) (Z ω)) -
          πA j (X ω) (Z ω) * ((1 - boolInd (T ω)) *
          (realizedOutcome T Y ω - m false (X ω) (Z ω)) / (1 - e (X ω) (Z ω))) := by
      ext ω; ring
    have hsum := ((ht1_int.sub ht0_int).congr
      (Eventually.of_forall fun ω ↦ congrFun hpart1.symm ω)).add htermA_int
    exact hsum.bdd_mul hwS_meas.aestronglyMeasurable (Eventually.of_forall hwS_bd)
  have hind_P := integrable_indicator_of_integrable_cond (hS (measurableSet_singleton true)) hS0
    (by dsimp only [Q] at hinner_int; rwa [sampledMeasure_def] at hinner_int)
  refine hind_P.congr (Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [drScore_eq_simplified]
  by_cases hSω : S ω = true
  · rw [Set.indicator_of_mem (show ω ∈ S ⁻¹' {true} from hSω), hSω, boolInd_true]
    dsimp [wS]; ring
  · simp [hSω]

/-- Integrability of `drScore` under `(A3)` overlap, working propensity overlap
`e ∈ [δ, 1 - δ]` a.e. under `sampledMeasure P S`, a.e. bounded `πA`, and `sampledMeasure P S`-
integrable outcome regressions `m`. -/
theorem integrable_drScore
    [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ}
    {m : Bool → 𝒳 → 𝒵 → ℝ} {e : 𝒳 → 𝒵 → ℝ} {πA : 𝒜 → 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀_int : Integrable (Y false) P) (hY₁_int : Integrable (Y true) P)
    (hπS : IsSamplingProb P X A S πS) (hπA₀ : IsSampleAreaProb P X Z A S πA₀)
    (hov : HasAreaCausalOverlap πS πA₀ e₀) (j : 𝒜)
    (he_meas : Measurable (Function.uncurry e))
    (hπA_meas : Measurable (Function.uncurry (πA j)))
    {δ C : ℝ} (hδ : 0 < δ)
    (he_ov : ∀ᵐ ω ∂(sampledMeasure P S), δ ≤ e (X ω) (Z ω) ∧ e (X ω) (Z ω) ≤ 1 - δ)
    (hπA_bd : ∀ᵐ ω ∂(sampledMeasure P S), |πA j (X ω) (Z ω)| ≤ C)
    (hm_int : ∀ t, Integrable (fun ω ↦ m t (X ω) (Z ω)) (sampledMeasure P S)) :
    Integrable (fun ω ↦ drScore πS (areaProb P A) m e πA j
      (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (A ω) (S ω)) P := by
  let Q := sampledMeasure P S
  have hπA_aesm : AEStronglyMeasurable (fun ω ↦ πA j (X ω) (Z ω)) Q :=
    (hπA_meas.comp (hX.prodMk hZ)).aestronglyMeasurable
  have hπA_bd' : ∀ᵐ ω ∂Q, ‖πA j (X ω) (Z ω)‖ ≤ C := by
    filter_upwards [hπA_bd] with ω hω; simpa [Real.norm_eq_abs] using hω
  have hπAm_int : ∀ t, Integrable (fun ω ↦ πA j (X ω) (Z ω) * m t (X ω) (Z ω)) Q := fun t ↦
    (hm_int t).bdd_mul (c := C) hπA_aesm hπA_bd'
  have hπAY_int : ∀ t, Integrable (fun ω ↦ πA j (X ω) (Z ω) * Y t ω) Q := fun t ↦ by
    have hYt_Q : Integrable (Y t) Q := by
      dsimp only [Q]; rw [sampledMeasure_def]
      cases t
      · exact integrable_cond_of_integrable hY₀_int
      · exact integrable_cond_of_integrable hY₁_int
    exact hYt_Q.bdd_mul (c := C) hπA_aesm hπA_bd'
  exact integrable_drScore_of_prod hX hZ hA hT hS hπS hπA₀ hov j
    he_meas hδ he_ov hm_int hπAm_int hπAY_int

/-- Integrability of `drScore` under $L^2$ working nuisance functions `m`, `πA` and $L^2$
outcomes `Y(0), Y(1)`. -/
theorem integrable_drScore_of_memLp
    [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ}
    {m : Bool → 𝒳 → 𝒵 → ℝ} {e : 𝒳 → 𝒵 → ℝ} {πA : 𝒜 → 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀_2 : MemLp (Y false) 2 P) (hY₁_2 : MemLp (Y true) 2 P)
    (hπS : IsSamplingProb P X A S πS) (hπA₀ : IsSampleAreaProb P X Z A S πA₀)
    (hov : HasAreaCausalOverlap πS πA₀ e₀) (j : 𝒜)
    (he_meas : Measurable (Function.uncurry e))
    {δ : ℝ} (hδ : 0 < δ)
    (he_ov : ∀ᵐ ω ∂(sampledMeasure P S), δ ≤ e (X ω) (Z ω) ∧ e (X ω) (Z ω) ≤ 1 - δ)
    (hm_2 : ∀ t, MemLp (fun ω ↦ m t (X ω) (Z ω)) 2 (sampledMeasure P S))
    (hπA_2 : MemLp (fun ω ↦ πA j (X ω) (Z ω)) 2 (sampledMeasure P S)) :
    Integrable (fun ω ↦ drScore πS (areaProb P A) m e πA j
      (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (A ω) (S ω)) P := by
  have hS0 : P {ω | S ω = true} ≠ 0 := sampling_measure_ne_zero_of_overlap hX hA hS hπS hov
  have hπAm_int : ∀ t, Integrable (fun ω ↦ πA j (X ω) (Z ω) * m t (X ω) (Z ω))
      (sampledMeasure P S) := fun t ↦ integrable_mul_of_memLp_two hπA_2 (hm_2 t)
  have hπAY_int : ∀ t, Integrable (fun ω ↦ πA j (X ω) (Z ω) * Y t ω) (sampledMeasure P S) :=
    fun t ↦ by
      cases t
      · exact integrable_mul_of_memLp_two hπA_2 (memLp_two_sampledMeasure_of_memLp hS0 hY₀_2)
      · exact integrable_mul_of_memLp_two hπA_2 (memLp_two_sampledMeasure_of_memLp hS0 hY₁_2)
  exact integrable_drScore_of_prod hX hZ hA hT hS hπS hπA₀ hov j he_meas hδ he_ov
    (fun t ↦ (hm_2 t).integrable one_le_two) hπAm_int hπAY_int

omit [MeasurableSpace 𝒜] in
/-- Conditional-expectation pullout identity on the treated arm of `drScore`. -/
theorem dr_condExp_treated_eq
    [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ} {m₀ : Bool → 𝒳 → 𝒵 → ℝ}
    {m : Bool → 𝒳 → 𝒵 → ℝ} {u₁ : Ω → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hT : Measurable T)
    (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
    (hY₁_Q : Integrable (Y true) (sampledMeasure P S))
    (hS0 : P {ω | S ω = true} ≠ 0) (he₀ : IsSamplePropensity P X Z T S e₀)
    (hm₀_ce : (sampledMeasure P S)[Y true | sigmaXZ X Z] =ᵐ[sampledMeasure P S]
      fun ω ↦ m₀ true (X ω) (Z ω))
    (hA2 : IsSampleUnconfounded P X Z T S Y hX hZ)
    (hov : HasAreaCausalOverlap πS πA₀ e₀)
    (hm_meas : Measurable (Function.uncurry (m true)))
    (hu₁_sm : StronglyMeasurable[sigmaXZ X Z] u₁)
    (hu₁Y_int : Integrable (fun ω ↦ u₁ ω * Y true ω) (sampledMeasure P S))
    (hu₁m_int : Integrable (fun ω ↦ u₁ ω * m true (X ω) (Z ω)) (sampledMeasure P S))
    (hu₁m₀_int : Integrable (fun ω ↦ u₁ ω * m₀ true (X ω) (Z ω)) (sampledMeasure P S)) :
    ∫ ω, u₁ ω * (boolInd (T ω) * (realizedOutcome T Y ω - m true (X ω) (Z ω)))
        ∂(sampledMeasure P S) =
      ∫ ω, u₁ ω * e₀ (X ω) (Z ω) * (m₀ true (X ω) (Z ω) - m true (X ω) (Z ω))
        ∂(sampledMeasure P S) := by
  let Q := sampledMeasure P S
  have : IsProbabilityMeasure Q := isProbabilityMeasure_sampledMeasure hS0
  have hT_bd : ∀ ω, ‖boolInd (T ω)‖ ≤ 1 := fun ω ↦ norm_boolInd_le_one (T ω)
  have hsplit : (fun ω ↦ u₁ ω * (boolInd (T ω) * (realizedOutcome T Y ω - m true (X ω) (Z ω)))) =
      fun ω ↦ u₁ ω * (boolInd (T ω) * realizedOutcome T Y ω) -
        boolInd (T ω) * (u₁ ω * m true (X ω) (Z ω)) := by
    ext ω; ring
  have ha_int : Integrable (fun ω ↦ u₁ ω * (boolInd (T ω) * realizedOutcome T Y ω)) Q := by
    have heq : (fun ω ↦ u₁ ω * (boolInd (T ω) * realizedOutcome T Y ω)) =
        fun ω ↦ boolInd (T ω) * (u₁ ω * Y true ω) := by
      ext ω; cases hTω : T ω <;> simp [realizedOutcome_apply, hTω]
    rw [heq]; exact hu₁Y_int.bdd_mul (measurable_boolInd_comp hT).aestronglyMeasurable
      (Eventually.of_forall hT_bd)
  have hb_int : Integrable (fun ω ↦ boolInd (T ω) * (u₁ ω * m true (X ω) (Z ω))) Q :=
    hu₁m_int.bdd_mul (measurable_boolInd_comp hT).aestronglyMeasurable
      (Eventually.of_forall hT_bd)
  have hTY_int : Integrable (fun ω ↦ boolInd (T ω) * realizedOutcome T Y ω) Q := by
    have heq : (fun ω ↦ boolInd (T ω) * realizedOutcome T Y ω) =
        fun ω ↦ boolInd (T ω) * Y true ω := by
      ext ω; cases hTω : T ω <;> simp [realizedOutcome_apply, hTω]
    rw [heq]; exact hY₁_Q.bdd_mul (measurable_boolInd_comp hT).aestronglyMeasurable
      (Eventually.of_forall hT_bd)
  have hT_int : Integrable (fun ω ↦ boolInd (T ω)) Q := integrable_boolInd_comp (mΩ := mΩ) hT
  have hTY_ce : Q[fun ω ↦ boolInd (T ω) * realizedOutcome T Y ω | sigmaXZ X Z] =ᵐ[Q]
      fun ω ↦ e₀ (X ω) (Z ω) * m₀ true (X ω) (Z ω) := by
    have h1 := condExp_indicator_true_mul_realizedOutcome_ae_eq (sigmaXZ_le hX hZ) hT
      hY₀_meas hY₁_meas hY₁_Q (isSampleUnconfounded_iff.mp hA2)
    have hrew : {ω' : Ω | T ω' = true}.indicator (fun _ ↦ (1 : ℝ)) = fun ω ↦ boolInd (T ω) := by
      ext ω; exact (boolInd_eq_indicator T ω).symm
    rw [hrew] at h1
    filter_upwards [h1, propensityScore_ae_eq_samplePropensity he₀, hm₀_ce] with ω hω heω hmω
    have hω' : Q[fun ω' ↦ boolInd (T ω') * realizedOutcome T Y ω' | sigmaXZ X Z] ω =
        propensityScore T (sigmaXZ X Z) Q ω * Q[Y true | sigmaXZ X Z] ω := hω
    rw [hω', heω, hmω]
  have hpull_a := condExp_mul_of_stronglyMeasurable_left hu₁_sm ha_int hTY_int
  have hpull_b := condExp_mul_of_stronglyMeasurable_right
    (hu₁_sm.mul (stronglyMeasurable_sigmaXZ_comp hm_meas)) hb_int hT_int
  have ha_eq : ∫ ω, u₁ ω * (boolInd (T ω) * realizedOutcome T Y ω) ∂Q =
      ∫ ω, u₁ ω * (e₀ (X ω) (Z ω) * m₀ true (X ω) (Z ω)) ∂Q := by
    rw [← integral_condExp (sigmaXZ_le hX hZ)]
    refine integral_congr_ae ?_
    filter_upwards [hpull_a, hTY_ce] with ω hp hce
    change Q[fun ω' ↦ u₁ ω' * (boolInd (T ω') * realizedOutcome T Y ω') | sigmaXZ X Z] ω =
      u₁ ω * Q[fun ω' ↦ boolInd (T ω') * realizedOutcome T Y ω' | sigmaXZ X Z] ω at hp
    rw [hp, hce]
  have hb_eq : ∫ ω, boolInd (T ω) * (u₁ ω * m true (X ω) (Z ω)) ∂Q =
      ∫ ω, e₀ (X ω) (Z ω) * (u₁ ω * m true (X ω) (Z ω)) ∂Q := by
    rw [← integral_condExp (sigmaXZ_le hX hZ)]
    refine integral_congr_ae ?_
    filter_upwards [hpull_b, (isSamplePropensity_iff.mp he₀).2] with ω hp hce
    change Q[fun ω' ↦ boolInd (T ω') * (u₁ ω' * m true (X ω') (Z ω')) | sigmaXZ X Z] ω =
      Q[fun ω' ↦ boolInd (T ω') | sigmaXZ X Z] ω * (u₁ ω * m true (X ω) (Z ω)) at hp
    rw [hp, hce]
  have he0_m : Measurable (fun ω ↦ e₀ (X ω) (Z ω)) :=
    (isSamplePropensity_iff.mp he₀).1.comp (hX.prodMk hZ)
  have hta_int : Integrable (fun ω ↦ u₁ ω * (e₀ (X ω) (Z ω) * m₀ true (X ω) (Z ω))) Q := by
    have heq : (fun ω ↦ u₁ ω * (e₀ (X ω) (Z ω) * m₀ true (X ω) (Z ω))) =
        fun ω ↦ e₀ (X ω) (Z ω) * (u₁ ω * m₀ true (X ω) (Z ω)) := by ext ω; ring
    rw [heq]; exact hu₁m₀_int.bdd_mul he0_m.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ norm_e₀_le_one hov (X ω) (Z ω))
  have htb_int : Integrable (fun ω ↦ e₀ (X ω) (Z ω) * (u₁ ω * m true (X ω) (Z ω))) Q :=
    hu₁m_int.bdd_mul he0_m.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ norm_e₀_le_one hov (X ω) (Z ω))
  rw [hsplit, integral_sub ha_int hb_int, ha_eq, hb_eq, ← integral_sub hta_int htb_int]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ by ring)

omit [MeasurableSpace 𝒜] in
/-- Conditional-expectation pullout identity on the control arm of `drScore`. -/
theorem dr_condExp_control_eq
    [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ} {m₀ : Bool → 𝒳 → 𝒵 → ℝ}
    {m : Bool → 𝒳 → 𝒵 → ℝ} {u₀ : Ω → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hT : Measurable T)
    (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
    (hY₀_Q : Integrable (Y false) (sampledMeasure P S))
    (hS0 : P {ω | S ω = true} ≠ 0) (he₀ : IsSamplePropensity P X Z T S e₀)
    (hm₀_ce : (sampledMeasure P S)[Y false | sigmaXZ X Z] =ᵐ[sampledMeasure P S]
      fun ω ↦ m₀ false (X ω) (Z ω))
    (hA2 : IsSampleUnconfounded P X Z T S Y hX hZ)
    (hov : HasAreaCausalOverlap πS πA₀ e₀)
    (hm_meas : Measurable (Function.uncurry (m false)))
    (hu₀_sm : StronglyMeasurable[sigmaXZ X Z] u₀)
    (hu₀Y_int : Integrable (fun ω ↦ u₀ ω * Y false ω) (sampledMeasure P S))
    (hu₀m_int : Integrable (fun ω ↦ u₀ ω * m false (X ω) (Z ω)) (sampledMeasure P S))
    (hu₀m₀_int : Integrable (fun ω ↦ u₀ ω * m₀ false (X ω) (Z ω)) (sampledMeasure P S)) :
    ∫ ω, u₀ ω * ((1 - boolInd (T ω)) * (realizedOutcome T Y ω - m false (X ω) (Z ω)))
        ∂(sampledMeasure P S) =
      ∫ ω, u₀ ω * (1 - e₀ (X ω) (Z ω)) * (m₀ false (X ω) (Z ω) - m false (X ω) (Z ω))
        ∂(sampledMeasure P S) := by
  let Q := sampledMeasure P S
  have : IsProbabilityMeasure Q := isProbabilityMeasure_sampledMeasure hS0
  have h1T_bd : ∀ ω, ‖1 - boolInd (T ω)‖ ≤ 1 := fun ω ↦ norm_one_sub_boolInd_le_one (T ω)
  have hsplit : (fun ω ↦ u₀ ω *
      ((1 - boolInd (T ω)) * (realizedOutcome T Y ω - m false (X ω) (Z ω)))) =
      fun ω ↦ u₀ ω * ((1 - boolInd (T ω)) * realizedOutcome T Y ω) -
        (1 - boolInd (T ω)) * (u₀ ω * m false (X ω) (Z ω)) := by
    ext ω; ring
  have ha_int : Integrable (fun ω ↦ u₀ ω * ((1 - boolInd (T ω)) * realizedOutcome T Y ω)) Q := by
    have heq : (fun ω ↦ u₀ ω * ((1 - boolInd (T ω)) * realizedOutcome T Y ω)) =
        fun ω ↦ (1 - boolInd (T ω)) * (u₀ ω * Y false ω) := by
      ext ω; cases hTω : T ω <;> simp [realizedOutcome_apply, hTω]
    rw [heq]; exact hu₀Y_int.bdd_mul
      (measurable_const.sub (measurable_boolInd_comp hT)).aestronglyMeasurable
      (Eventually.of_forall h1T_bd)
  have hb_int : Integrable (fun ω ↦ (1 - boolInd (T ω)) * (u₀ ω * m false (X ω) (Z ω))) Q :=
    hu₀m_int.bdd_mul (measurable_const.sub (measurable_boolInd_comp hT)).aestronglyMeasurable
      (Eventually.of_forall h1T_bd)
  have hTY_int : Integrable (fun ω ↦ (1 - boolInd (T ω)) * realizedOutcome T Y ω) Q := by
    have heq : (fun ω ↦ (1 - boolInd (T ω)) * realizedOutcome T Y ω) =
        fun ω ↦ (1 - boolInd (T ω)) * Y false ω := by
      ext ω; cases hTω : T ω <;> simp [realizedOutcome_apply, hTω]
    rw [heq]; exact hY₀_Q.bdd_mul
      (measurable_const.sub (measurable_boolInd_comp hT)).aestronglyMeasurable
      (Eventually.of_forall h1T_bd)
  have hT_int : Integrable (fun ω ↦ 1 - boolInd (T ω)) Q :=
    (integrable_const 1).sub (integrable_boolInd_comp (mΩ := mΩ) hT)
  have hTY_ce : Q[fun ω ↦ (1 - boolInd (T ω)) * realizedOutcome T Y ω | sigmaXZ X Z] =ᵐ[Q]
      fun ω ↦ (1 - e₀ (X ω) (Z ω)) * m₀ false (X ω) (Z ω) := by
    have h1 := condExp_indicator_false_mul_realizedOutcome_ae_eq (sigmaXZ_le hX hZ) hT
      hY₀_meas hY₁_meas hY₀_Q (isSampleUnconfounded_iff.mp hA2)
    have hrew : {ω' : Ω | T ω' = false}.indicator (fun _ ↦ (1 : ℝ)) =
        fun ω ↦ 1 - boolInd (T ω) := by
      ext ω; exact (one_sub_boolInd_eq_indicator T ω).symm
    rw [hrew] at h1
    filter_upwards [h1, propensityScore_ae_eq_samplePropensity he₀, hm₀_ce] with ω hω heω hmω
    have hω' : Q[fun ω' ↦ (1 - boolInd (T ω')) * realizedOutcome T Y ω' | sigmaXZ X Z] ω =
        (1 - propensityScore T (sigmaXZ X Z) Q ω) * Q[Y false | sigmaXZ X Z] ω := hω
    rw [hω', heω, hmω]
  have h1T_ce : Q[fun ω ↦ 1 - boolInd (T ω) | sigmaXZ X Z] =ᵐ[Q]
      fun ω ↦ 1 - e₀ (X ω) (Z ω) := by
    filter_upwards [condExp_boolInd_eq_one_sub hT (sigmaXZ_le hX hZ),
      (isSamplePropensity_iff.mp he₀).2] with ω hsub heω
    have hsub' : Q[fun ω' ↦ 1 - boolInd (T ω') | sigmaXZ X Z] ω =
        1 - Q[fun ω' ↦ boolInd (T ω') | sigmaXZ X Z] ω := hsub
    have heω' : Q[fun ω' ↦ boolInd (T ω') | sigmaXZ X Z] ω = e₀ (X ω) (Z ω) := heω
    rw [hsub', heω']
  have hpull_a := condExp_mul_of_stronglyMeasurable_left hu₀_sm ha_int hTY_int
  have hpull_b := condExp_mul_of_stronglyMeasurable_right
    (hu₀_sm.mul (stronglyMeasurable_sigmaXZ_comp hm_meas)) hb_int hT_int
  have ha_eq : ∫ ω, u₀ ω * ((1 - boolInd (T ω)) * realizedOutcome T Y ω) ∂Q =
      ∫ ω, u₀ ω * ((1 - e₀ (X ω) (Z ω)) * m₀ false (X ω) (Z ω)) ∂Q := by
    rw [← integral_condExp (sigmaXZ_le hX hZ)]
    refine integral_congr_ae ?_
    filter_upwards [hpull_a, hTY_ce] with ω hp hce
    change Q[fun ω' ↦ u₀ ω' * ((1 - boolInd (T ω')) * realizedOutcome T Y ω') | sigmaXZ X Z] ω =
      u₀ ω * Q[fun ω' ↦ (1 - boolInd (T ω')) * realizedOutcome T Y ω' | sigmaXZ X Z] ω at hp
    rw [hp, hce]
  have hb_eq : ∫ ω, (1 - boolInd (T ω)) * (u₀ ω * m false (X ω) (Z ω)) ∂Q =
      ∫ ω, (1 - e₀ (X ω) (Z ω)) * (u₀ ω * m false (X ω) (Z ω)) ∂Q := by
    rw [← integral_condExp (sigmaXZ_le hX hZ)]
    refine integral_congr_ae ?_
    filter_upwards [hpull_b, h1T_ce] with ω hp hce
    change Q[fun ω' ↦ (1 - boolInd (T ω')) * (u₀ ω' * m false (X ω') (Z ω')) | sigmaXZ X Z] ω =
      Q[fun ω' ↦ 1 - boolInd (T ω') | sigmaXZ X Z] ω * (u₀ ω * m false (X ω) (Z ω)) at hp
    rw [hp, hce]
  have he0_m : Measurable (fun ω ↦ 1 - e₀ (X ω) (Z ω)) :=
    measurable_const.sub ((isSamplePropensity_iff.mp he₀).1.comp (hX.prodMk hZ))
  have hta_int : Integrable (fun ω ↦ u₀ ω * ((1 - e₀ (X ω) (Z ω)) * m₀ false (X ω) (Z ω))) Q := by
    have heq : (fun ω ↦ u₀ ω * ((1 - e₀ (X ω) (Z ω)) * m₀ false (X ω) (Z ω))) =
        fun ω ↦ (1 - e₀ (X ω) (Z ω)) * (u₀ ω * m₀ false (X ω) (Z ω)) := by ext ω; ring
    rw [heq]; exact hu₀m₀_int.bdd_mul he0_m.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ norm_one_sub_e₀_le_one hov (X ω) (Z ω))
  have htb_int : Integrable (fun ω ↦ (1 - e₀ (X ω) (Z ω)) * (u₀ ω * m false (X ω) (Z ω))) Q :=
    hu₀m_int.bdd_mul he0_m.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ norm_one_sub_e₀_le_one hov (X ω) (Z ω))
  rw [hsplit, integral_sub ha_int hb_int, ha_eq, hb_eq, ← integral_sub hta_int htb_int]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ by ring)

/-- Conditional-expectation pullout identity on the area indicator term of `drScore`. -/
theorem dr_condExp_area_diff_eq
    [MeasurableSingletonClass 𝒜] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {S : Ω → Bool} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A)
    (hS0 : P {ω | S ω = true} ≠ 0) (hπA₀ : IsSampleAreaProb P X Z A S πA₀) (j : 𝒜)
    {g : Ω → ℝ} (hg_sm : StronglyMeasurable[sigmaXZ X Z] g)
    (hgA_int : Integrable (fun ω ↦ g ω * areaInd j (A ω)) (sampledMeasure P S)) :
    ∫ ω, g ω * areaInd j (A ω) ∂(sampledMeasure P S) =
      ∫ ω, g ω * πA₀ j (X ω) (Z ω) ∂(sampledMeasure P S) := by
  let Q := sampledMeasure P S
  have : IsProbabilityMeasure Q := isProbabilityMeasure_sampledMeasure hS0
  have hA_int : Integrable (fun ω ↦ areaInd j (A ω)) Q :=
    integrable_areaInd_comp (mΩ := mΩ) (P := Q) hA j
  have hpull := condExp_mul_of_stronglyMeasurable_left hg_sm hgA_int hA_int
  rw [← integral_condExp (sigmaXZ_le hX hZ)]
  refine integral_congr_ae ?_
  filter_upwards [hpull, (isSampleAreaProb_iff.mp hπA₀).2 j] with ω hp hce
  have hce' : Q[fun ω' ↦ areaInd j (A ω') | sigmaXZ X Z] ω = πA₀ j (X ω) (Z ω) := hce
  change Q[fun ω' ↦ g ω' * areaInd j (A ω') | sigmaXZ X Z] ω =
    g ω * Q[fun ω' ↦ areaInd j (A ω') | sigmaXZ X Z] ω at hp
  rw [hp, hce']

omit [MeasurableSpace 𝒜] in
/-- Conditional-expectation pullout identity replacing `Y(1) - Y(0)` by `m₀(1) - m₀(0)` inside
`sampledMeasure P S`. -/
theorem dr_condExp_outcome_diff_eq
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ} {m₀ : Bool → 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hS0 : P {ω | S ω = true} ≠ 0)
    (hY₀_Q : Integrable (Y false) (sampledMeasure P S))
    (hY₁_Q : Integrable (Y true) (sampledMeasure P S))
    (hπA₀ : IsSampleAreaProb P X Z A S πA₀) (hov : HasAreaCausalOverlap πS πA₀ e₀)
    (hm₀_ce : ∀ t, (sampledMeasure P S)[Y t | sigmaXZ X Z] =ᵐ[sampledMeasure P S]
      fun ω ↦ m₀ t (X ω) (Z ω))
    (j : 𝒜) {C_w : ℝ} {wS : Ω → ℝ} (hwS_sm : StronglyMeasurable[sigmaXZ X Z] wS)
    (hwS_bd : ∀ ω, ‖wS ω‖ ≤ C_w) :
    ∫ ω, (wS ω * πA₀ j (X ω) (Z ω)) * (Y true ω - Y false ω) ∂(sampledMeasure P S) =
      ∫ ω, (wS ω * πA₀ j (X ω) (Z ω)) * (m₀ true (X ω) (Z ω) - m₀ false (X ω) (Z ω))
        ∂(sampledMeasure P S) := by
  let Q := sampledMeasure P S
  have : IsProbabilityMeasure Q := isProbabilityMeasure_sampledMeasure hS0
  let gY : Ω → ℝ := fun ω ↦ wS ω * πA₀ j (X ω) (Z ω)
  have hgY_sm : StronglyMeasurable[sigmaXZ X Z] gY :=
    hwS_sm.mul (stronglyMeasurable_sigmaXZ_comp ((isSampleAreaProb_iff.mp hπA₀).1 j))
  have hgY_int : Integrable (fun ω ↦ gY ω * (Y true ω - Y false ω)) Q := by
    refine (hY₁_Q.sub hY₀_Q).bdd_mul (c := C_w * 1)
      (hgY_sm.mono (sigmaXZ_le hX hZ)).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    dsimp [gY]
    rw [abs_mul]
    have h1 : |wS ω| ≤ C_w := by simpa only [Real.norm_eq_abs] using hwS_bd ω
    have h2 : |πA₀ j (X ω) (Z ω)| ≤ 1 := by
      simpa only [Real.norm_eq_abs] using norm_piA₀_le_one hov j (X ω) (Z ω)
    exact mul_le_mul h1 h2 (abs_nonneg _) (by linarith [abs_nonneg (wS ω), h1])
  have hdiff_ce : Q[fun ω ↦ Y true ω - Y false ω | sigmaXZ X Z] =ᵐ[Q]
      fun ω ↦ m₀ true (X ω) (Z ω) - m₀ false (X ω) (Z ω) := by
    filter_upwards [condExp_sub hY₁_Q hY₀_Q (sigmaXZ X Z), hm₀_ce true, hm₀_ce false]
      with ω hsub h1 h0
    dsimp only [Pi.sub_apply] at hsub
    change Q[fun ω' ↦ Y true ω' - Y false ω' | sigmaXZ X Z] ω =
      Q[Y true | sigmaXZ X Z] ω - Q[Y false | sigmaXZ X Z] ω at hsub
    rw [hsub, h1, h0]
  have hpull := condExp_mul_of_stronglyMeasurable_left hgY_sm hgY_int (hY₁_Q.sub hY₀_Q)
  rw [← integral_condExp (sigmaXZ_le hX hZ)]
  refine integral_congr_ae ?_
  filter_upwards [hpull, hdiff_ce] with ω hp hce
  change Q[fun ω' ↦ gY ω' * (Y true ω' - Y false ω') | sigmaXZ X Z] ω =
    gY ω * Q[fun ω' ↦ Y true ω' - Y false ω' | sigmaXZ X Z] ω at hp
  rw [hp, hce]

end CoreWithMeas

end DoublyRobustCoreHelpers

end

end Papers.arxiv_2605_03285
