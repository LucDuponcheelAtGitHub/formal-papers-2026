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

public import Papers.arxiv_2605_03285.Defs

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.Probability.Independence.Conditional

/-!
# Identification of Area-Specific Average Treatment Effects

Formalizes the inverse probability weighting identification theory of *Causal Small Area
Estimation with Survey-only Covariates* (`arXiv:2605.03285`): conditional-expectation and
area-ignorability bridges, direct within-area IPW identification (`eqn:de`), cross-area IPW
identification (Proposition 1, `prp:id`), and within-area and pooled decomposition (Corollary 1,
`cor:aif`).

## Main declarations

- `Papers.arxiv_2605_03285.integral_boolInd_areaInd_div_piS_eq`,
  `Papers.arxiv_2605_03285.integral_sampled_areaInd_mul_eq`,
  `Papers.arxiv_2605_03285.areaATE_eq_sampled_piA_mul_diff`,
  `Papers.arxiv_2605_03285.integrable_and_condExp_outcome_reg_ae_eq`,
  `Papers.arxiv_2605_03285.areaSamplePropensity_ae_eq_of_areaIgnorable`,
  `Papers.arxiv_2605_03285.areaUnconfounded_of_sampleUnconfounded_of_areaIgnorable`: `(A1)`–`(A4)`
  conditional-expectation bridges.
- `Papers.arxiv_2605_03285.directIPWScore_expectation_eq_of_areaUnconfounded`,
  `Papers.arxiv_2605_03285.directIPWScore_expectation_eq`: direct within-area IPW
  identification.
- `Papers.arxiv_2605_03285.crossAreaIPWScore_expectation_eq`: Proposition 1 (`prp:id`).
- `Papers.arxiv_2605_03285.crossAreaIPWScore_direct_add_pooled_expectation_eq`: Corollary 1
  (`cor:aif`).

## Source correspondence

Source: `main.tex` (`arXiv:2605.03285`).

- Section 2.3 (`sec:iden`), Equation (2): `directIPWScore_expectation_eq_of_areaUnconfounded`,
  `directIPWScore_expectation_eq`.
- Section 2.3, Proposition 1: `crossAreaIPWScore_expectation_eq`.
- Section 2.3, Corollary 1:
  `crossAreaIPWScore_direct_add_pooled_expectation_eq`.

## Formalization Notes

In `main.tex` (`arXiv:2605.03285`, Section 2.3), direct within-area IPW
identification is stated under `(A1)`–`(A3)` without assuming `(A4)` or within-area
unconfoundedness; `directIPWScore_expectation_eq_of_areaUnconfounded` supplies explicit within-area
unconfoundedness and `directIPWScore_expectation_eq` assumes `(A1)`–`(A4)`. See
`README.md#formalization-notes`.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace Papers.arxiv_2605_03285

public section

/-! ### Conditional-independence bridge lemmas under (A1), (A2), (A3), and (A4) -/

section IdentificationBridges

variable {Ω 𝒳 𝒵 𝒜 : Type*} [mΩ : MeasurableSpace Ω]
  [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] [MeasurableSpace 𝒜]

/-- Integrability of `fun ω ↦ boolInd (f ω)` under any finite measure. -/
theorem integrable_boolInd_comp {P : Measure Ω} [IsFiniteMeasure P] {f : Ω → Bool}
    (hf : Measurable f) : Integrable (fun ω ↦ boolInd (f ω)) P :=
  (integrable_const 1).mono' (measurable_boolInd_comp hf).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ norm_boolInd_le_one (f ω))

/-- Integrability of `fun ω ↦ areaInd j (A ω)` under any finite measure. -/
theorem integrable_areaInd_comp [MeasurableSingletonClass 𝒜] {P : Measure Ω}
    [IsFiniteMeasure P] {A : Ω → 𝒜} (hA : Measurable A) (j : 𝒜) :
    Integrable (fun ω ↦ areaInd j (A ω)) P :=
  (integrable_const 1).mono' (measurable_areaInd_comp hA j).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ norm_areaInd_le_one j (A ω))

/-- Conditional expectation of the complement indicator `1 - boolInd (T ω)`. -/
theorem condExp_boolInd_eq_one_sub {P : Measure Ω} [IsFiniteMeasure P]
    {T : Ω → Bool} (hT : Measurable T) {m : MeasurableSpace Ω} (hm : m ≤ mΩ) :
    P[fun ω ↦ 1 - boolInd (T ω) | m] =ᵐ[P] fun ω ↦ 1 - P[fun ω' ↦ boolInd (T ω') | m] ω := by
  have h1 : Integrable (fun _ : Ω ↦ (1 : ℝ)) P := integrable_const 1
  have hT_int : Integrable (fun ω ↦ boolInd (T ω)) P :=
    integrable_boolInd_comp (mΩ := mΩ) hT
  have hsub := condExp_sub h1 hT_int m
  have hconst : P[fun _ : Ω ↦ (1 : ℝ) | m] =ᵐ[P] fun _ ↦ (1 : ℝ) :=
    EventuallyEq.of_eq (condExp_const hm (1 : ℝ))
  filter_upwards [hsub, hconst] with ω hs hc
  have hs' : P[fun x ↦ 1 - boolInd (T x) | m] ω =
      P[fun _ : Ω ↦ (1 : ℝ) | m] ω - P[fun ω' ↦ boolInd (T ω') | m] ω := hs
  rw [hs', hc]

/-- Identification of Mathlib `propensityScore` under `sampledMeasure P S` with
`IsSamplePropensity`. -/
theorem propensityScore_ae_eq_samplePropensity {P : Measure Ω}
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {T S : Ω → Bool} {e : 𝒳 → 𝒵 → ℝ}
    (he : IsSamplePropensity P X Z T S e) :
    propensityScore T (sigmaXZ X Z) (sampledMeasure P S) =ᵐ[sampledMeasure P S]
      fun ω ↦ e (X ω) (Z ω) := by
  have hrew : {ω' : Ω | T ω' = true}.indicator (fun _ ↦ (1 : ℝ)) = fun ω ↦ boolInd (T ω) := by
    ext ω; exact (boolInd_eq_indicator T ω).symm
  have hp : propensityScore T (sigmaXZ X Z) (sampledMeasure P S) =
      (sampledMeasure P S)[fun ω ↦ boolInd (T ω) | sigmaXZ X Z] := by
    rw [propensityScore_def, hrew]
  rw [hp]
  exact (isSamplePropensity_iff.mp he).2

/-- Under sampling ignorability `(A1)`, an integral of
`boolInd (S ω) * areaInd j (A ω) / (πS (X ω) j * c) * f ω` equals the population integral
`∫ ω, areaInd j (A ω) / c * f ω ∂P` for any `(comap (Y₀, Y₁, T, Z) ⊔ sigmaXA X A)`-measurable
integrable `f`. -/
theorem integral_boolInd_areaInd_div_piS_eq
    [StandardBorelSpace Ω] [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πS : 𝒳 → 𝒜 → ℝ} {ε : ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀ : Measurable (Y false)) (hY₁ : Measurable (Y true))
    (hπS : IsSamplingProb P X A S πS) (hε : 0 < ε) (hπS_lb : ∀ j x, ε ≤ πS x j)
    (hA1 : IsSamplingIgnorable P X Z A T S Y hX hA) (j : 𝒜) (c : ℝ)
    {f : Ω → ℝ}
    (hf_meas : Measurable[MeasurableSpace.comap
      (fun ω ↦ (Y false ω, Y true ω, T ω, Z ω)) inferInstance ⊔ sigmaXA X A] f)
    (hf_int : Integrable f P) :
    ∫ ω, (boolInd (S ω) * areaInd j (A ω)) / (πS (X ω) j * c) * f ω ∂P =
      ∫ ω, areaInd j (A ω) / c * f ω ∂P := by
  by_cases hc : c = 0
  · simp [hc]
  let B : Set Ω := {ω | S ω = true}
  have hmH : MeasurableSpace.comap (fun ω ↦ (Y false ω, Y true ω, T ω, Z ω)) inferInstance ≤ mΩ :=
    (hY₀.prodMk (hY₁.prodMk (hT.prodMk hZ))).comap_le
  have hmF : MeasurableSpace.comap S inferInstance ≤ mΩ := hS.comap_le
  have hmG : sigmaXA X A ≤ mΩ := sigmaXA_le hX hA
  have hCI : CondIndep (sigmaXA X A) (MeasurableSpace.comap S inferInstance)
      (MeasurableSpace.comap (fun ω ↦ (Y false ω, Y true ω, T ω, Z ω)) inferInstance) hmG P :=
    ((isSamplingIgnorable_iff (mΩ := mΩ)).mp hA1).symm
  have hB : MeasurableSet[MeasurableSpace.comap S inferInstance] B :=
    ⟨{true}, measurableSet_singleton true, rfl⟩
  let w : Ω → ℝ := fun ω ↦ areaInd j (A ω) / (πS (X ω) (A ω) * c)
  have hw_mG : Measurable[sigmaXA X A] w := by
    have h1 : Measurable[sigmaXA X A] (fun ω ↦ areaInd j (A ω)) := by
      have hm : Measurable (Function.uncurry (fun (_ : 𝒳) (a : 𝒜) ↦ areaInd j a)) :=
        (measurable_areaInd_comp measurable_id j).comp measurable_snd
      exact measurable_sigmaXA_comp hm
    have h2 : Measurable[sigmaXA X A] (fun ω ↦ πS (X ω) (A ω) * c) :=
      (measurable_sigmaXA_comp (isSamplingProb_iff.mp hπS).1).mul measurable_const
    exact h1.div h2
  have hf'_meas : Measurable[MeasurableSpace.comap
      (fun ω ↦ (Y false ω, Y true ω, T ω, Z ω)) inferInstance ⊔ sigmaXA X A]
      (fun ω ↦ w ω * f ω) :=
    (hw_mG.mono le_sup_right le_rfl).mul hf_meas
  have hw_bd : ∀ ω : Ω, ‖w ω‖ ≤ (ε * |c|)⁻¹ := by
    intro ω
    have hπ_pos : 0 < πS (X ω) (A ω) := hε.trans_le (hπS_lb (A ω) (X ω))
    have hc_pos : 0 < |c| := abs_pos.mpr hc
    have hden_ge : ε * |c| ≤ |πS (X ω) (A ω) * c| := by
      rw [abs_mul, abs_of_pos hπ_pos]
      exact mul_le_mul_of_nonneg_right (hπS_lb (A ω) (X ω)) hc_pos.le
    rw [Real.norm_eq_abs, abs_div]
    calc |areaInd j (A ω)| / |πS (X ω) (A ω) * c|
        ≤ 1 / |πS (X ω) (A ω) * c| :=
          div_le_div_of_nonneg_right
            (by simpa [Real.norm_eq_abs] using norm_areaInd_le_one j (A ω))
            (abs_nonneg _)
      _ = |πS (X ω) (A ω) * c|⁻¹ := one_div _
      _ ≤ (ε * |c|)⁻¹ := inv_anti₀ (mul_pos hε hc_pos) hden_ge
  have hf'_int : Integrable (fun ω ↦ w ω * f ω) P :=
    hf_int.bdd_mul ((hw_mG.mono hmG le_rfl).aestronglyMeasurable) (Eventually.of_forall hw_bd)
  have hsplit := integral_indicator_mul_eq_of_condIndep (mΩ := mΩ)
    hmF hmG hmH hCI hB hf'_meas hf'_int
  have hB_ind : B.indicator (fun _ ↦ (1 : ℝ)) = fun ω ↦ boolInd (S ω) := by
    ext ω; exact (boolInd_eq_indicator S ω).symm
  rw [hB_ind] at hsplit
  have hLHS : (fun ω ↦ (boolInd (S ω) * areaInd j (A ω)) / (πS (X ω) j * c) * f ω) =
      fun ω ↦ boolInd (S ω) * (w ω * f ω) := by
    ext ω
    dsimp [w]
    by_cases hAω : A ω = j
    · rw [hAω, areaInd_self]; ring
    · rw [areaInd_of_ne hAω]; ring
  have hRHS_ce : ∫ ω, P[fun ω' ↦ boolInd (S ω') | sigmaXA X A] ω * (w ω * f ω) ∂P =
      ∫ ω, πS (X ω) (A ω) * (w ω * f ω) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [(isSamplingProb_iff.mp hπS).2] with ω hω
    have hω' : P[fun ω' ↦ boolInd (S ω') | sigmaXA X A] ω = πS (X ω) (A ω) := hω
    rw [hω']
  have hRHS : (fun ω ↦ πS (X ω) (A ω) * (w ω * f ω)) = fun ω ↦ areaInd j (A ω) / c * f ω := by
    ext ω
    dsimp [w]
    have hπ_ne : πS (X ω) (A ω) ≠ 0 := (hε.trans_le (hπS_lb (A ω) (X ω))).ne'
    field_simp [hπ_ne, hc]
  rw [hLHS, hsplit, hRHS_ce, hRHS]

/-- Under area ignorability `(A4)`, inside `sampledMeasure P S`, an integral of
`areaInd j (A ω) * g ω` equals `∫ ω, πA j (X ω) (Z ω) * g ω ∂(sampledMeasure P S)` for any
`(comap (Y₀, Y₁, T) ⊔ sigmaXZ X Z)`-measurable `sampledMeasure P S`-integrable `g`. -/
theorem integral_sampled_areaInd_mul_eq
    [StandardBorelSpace Ω] [MeasurableSingletonClass 𝒜]
    {P : Measure Ω}
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πA : 𝒜 → 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hY₀ : Measurable (Y false)) (hY₁ : Measurable (Y true))
    (hπA : IsSampleAreaProb P X Z A S πA)
    (hA4 : IsAreaIgnorable P X Z A T S Y hX hZ) (j : 𝒜)
    {g : Ω → ℝ}
    (hg_meas : Measurable[MeasurableSpace.comap
      (fun ω ↦ (Y false ω, Y true ω, T ω)) inferInstance ⊔ sigmaXZ X Z] g)
    (hg_int : Integrable g (sampledMeasure P S)) :
    ∫ ω, areaInd j (A ω) * g ω ∂(sampledMeasure P S) =
      ∫ ω, πA j (X ω) (Z ω) * g ω ∂(sampledMeasure P S) := by
  have hmH : MeasurableSpace.comap (fun ω ↦ (Y false ω, Y true ω, T ω)) inferInstance ≤ mΩ :=
    (hY₀.prodMk (hY₁.prodMk hT)).comap_le
  have hmF : MeasurableSpace.comap A inferInstance ≤ mΩ := hA.comap_le
  have hmG : sigmaXZ X Z ≤ mΩ := sigmaXZ_le hX hZ
  have hCI : CondIndep (sigmaXZ X Z) (MeasurableSpace.comap A inferInstance)
      (MeasurableSpace.comap (fun ω ↦ (Y false ω, Y true ω, T ω)) inferInstance) hmG
      (sampledMeasure P S) :=
    ((isAreaIgnorable_iff (mΩ := mΩ)).mp hA4).symm
  let B : Set Ω := {ω | A ω = j}
  have hB : MeasurableSet[MeasurableSpace.comap A inferInstance] B :=
    ⟨{j}, measurableSet_singleton j, rfl⟩
  have hsplit := integral_indicator_mul_eq_of_condIndep (mΩ := mΩ)
    hmF hmG hmH hCI hB hg_meas hg_int
  have hB_ind : B.indicator (fun _ ↦ (1 : ℝ)) = fun ω ↦ areaInd j (A ω) := by
    ext ω; exact (areaInd_eq_indicator j A ω).symm
  rw [hB_ind] at hsplit
  rw [hsplit]
  refine integral_congr_ae ?_
  filter_upwards [(isSampleAreaProb_iff.mp hπA).2 j] with ω hω
  have hω' : (sampledMeasure P S)[fun ω' ↦ areaInd j (A ω') | sigmaXZ X Z] ω =
      πA j (X ω) (Z ω) := hω
  rw [hω']

/-- Under `(A1)`, `(A3)` overlap on `πS`, and `(A4)`, `areaATE P A Y j` equals the survey-law
expectation `P.real {S = true} * ∫ πA(j | X, Z) / (πS(X, j) * p(j)) * (Y(1) - Y(0)) dP_{S=1}`.
-/
theorem areaATE_eq_sampled_piA_mul_diff
    [StandardBorelSpace Ω] [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πS : 𝒳 → 𝒜 → ℝ} {πA : 𝒜 → 𝒳 → 𝒵 → ℝ} {e : 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
    (hY₀_int : Integrable (Y false) P) (hY₁_int : Integrable (Y true) P)
    (hπS : IsSamplingProb P X A S πS) (hπA : IsSampleAreaProb P X Z A S πA)
    (hA1 : IsSamplingIgnorable P X Z A T S Y hX hA)
    (hov : HasAreaCausalOverlap πS πA e)
    (hA4 : IsAreaIgnorable P X Z A T S Y hX hZ) (j : 𝒜) :
    areaATE P A Y j =
      P.real {ω | S ω = true} *
        ∫ ω, πA j (X ω) (Z ω) / (πS (X ω) j * areaProb P A j) *
          (Y true ω - Y false ω) ∂(sampledMeasure P S) := by
  obtain ⟨ε, hε, hε_πS, _, _⟩ := hasAreaCausalOverlap_iff.mp hov
  have hS0 : P {ω | S ω = true} ≠ 0 := sampling_measure_ne_zero_of_overlap hX hA hS hπS hov
  have hp_pos : 0 < areaProb P A j := areaProb_pos_of_overlap hX hZ hA hS hπS hπA hov j
  have hdiff_meas : Measurable[MeasurableSpace.comap
      (fun ω ↦ (Y false ω, Y true ω, T ω, Z ω)) inferInstance ⊔ sigmaXA X A]
      (fun ω ↦ Y true ω - Y false ω) := by
    refine Measurable.mono ?_ le_sup_left le_rfl
    have hm := comap_measurable (m := (inferInstance : MeasurableSpace (ℝ × ℝ × Bool × 𝒵)))
      (fun ω ↦ (Y false ω, Y true ω, T ω, Z ω))
    exact (measurable_fst.comp measurable_snd).comp hm |>.sub (measurable_fst.comp hm)
  have hdiff_int : Integrable (fun ω ↦ Y true ω - Y false ω) P := hY₁_int.sub hY₀_int
  have hstep1 := integral_boolInd_areaInd_div_piS_eq hX hZ hA hT hS hY₀_meas hY₁_meas
    hπS hε (fun j' x ↦ (hε_πS j' x).1.le) hA1 j (areaProb P A j) hdiff_meas hdiff_int
  rw [areaATE_eq_integral_div hA Y j, ← hstep1]
  have hrew1 : (fun ω ↦ (boolInd (S ω) * areaInd j (A ω)) / (πS (X ω) j * areaProb P A j) *
      (Y true ω - Y false ω)) =
      fun ω ↦ boolInd (S ω) * (areaInd j (A ω) *
        ((πS (X ω) j * areaProb P A j)⁻¹ * (Y true ω - Y false ω))) := by
    ext ω; ring
  rw [hrew1, integral_boolInd_mul_eq hS hS0]
  congr 1
  let g : Ω → ℝ := fun ω ↦ (πS (X ω) j * areaProb P A j)⁻¹ * (Y true ω - Y false ω)
  have hg_meas : Measurable[MeasurableSpace.comap
      (fun ω ↦ (Y false ω, Y true ω, T ω)) inferInstance ⊔ sigmaXZ X Z] g := by
    have hinv : Measurable[sigmaXZ X Z] (fun ω ↦ (πS (X ω) j * areaProb P A j)⁻¹) := by
      have hπ_j : Measurable (fun x : 𝒳 ↦ πS x j) :=
        (isSamplingProb_iff.mp hπS).1.comp (measurable_id.prodMk measurable_const)
      exact (measurable_sigmaXZ_comp_X X Z (hπ_j.mul measurable_const)).inv
    have hdiff_m : Measurable[MeasurableSpace.comap
        (fun ω ↦ (Y false ω, Y true ω, T ω)) inferInstance] (fun ω ↦ Y true ω - Y false ω) := by
      have hm := comap_measurable (m := (inferInstance : MeasurableSpace (ℝ × ℝ × Bool)))
        (fun ω ↦ (Y false ω, Y true ω, T ω))
      exact (measurable_fst.comp measurable_snd).comp hm |>.sub (measurable_fst.comp hm)
    exact (hinv.mono le_sup_right le_rfl).mul (hdiff_m.mono le_sup_left le_rfl)
  have hg_int : Integrable g (sampledMeasure P S) := by
    have hπ_j : Measurable (fun x : 𝒳 ↦ πS x j) :=
      (isSamplingProb_iff.mp hπS).1.comp (measurable_id.prodMk measurable_const)
    have hm_inv : Measurable (fun ω ↦ (πS (X ω) j * areaProb P A j)⁻¹) :=
      ((hπ_j.comp hX).mul measurable_const).inv
    rw [sampledMeasure_def]
    refine (integrable_cond_of_integrable (s := {ω | S ω = true}) hdiff_int).bdd_mul
      (c := (ε * areaProb P A j)⁻¹) hm_inv.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    have hden_ge : ε * areaProb P A j ≤ |πS (X ω) j * areaProb P A j| := by
      have hpos : 0 < πS (X ω) j * areaProb P A j :=
        mul_pos (hε.trans_le (hε_πS j (X ω)).1.le) hp_pos
      rw [abs_of_pos hpos]
      exact mul_le_mul_of_nonneg_right (hε_πS j (X ω)).1.le hp_pos.le
    rw [norm_inv, Real.norm_eq_abs]
    exact inv_anti₀ (mul_pos hε hp_pos) hden_ge
  have hstep2 := integral_sampled_areaInd_mul_eq
    hX hZ hA hT hY₀_meas hY₁_meas hπA hA4 j hg_meas hg_int
  rw [hstep2]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  dsimp [g]; ring

/-- Under `(A2)`, `(A3)`, and `IsSamplePropensity` / `IsOutcomeRegression`, the parametric
regression `m t (X ω) (Z ω)` is integrable under `sampledMeasure P S` and coincides a.e. with
`(sampledMeasure P S)[Y t | sigmaXZ X Z]`. -/
theorem integrable_and_condExp_outcome_reg_ae_eq
    [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πS : 𝒳 → 𝒜 → ℝ} {πA : 𝒜 → 𝒳 → 𝒵 → ℝ} {e : 𝒳 → 𝒵 → ℝ} {m : Bool → 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
    (hY₀_int : Integrable (Y false) P) (hY₁_int : Integrable (Y true) P)
    (hπS : IsSamplingProb P X A S πS) (he : IsSamplePropensity P X Z T S e)
    (hm : IsOutcomeRegression P X Z T S (realizedOutcome T Y) m)
    (hA2 : IsSampleUnconfounded P X Z T S Y hX hZ)
    (hov : HasAreaCausalOverlap πS πA e) (t : Bool) :
    Integrable (fun ω ↦ m t (X ω) (Z ω)) (sampledMeasure P S) ∧
      (sampledMeasure P S)[Y t | sigmaXZ X Z] =ᵐ[sampledMeasure P S]
        fun ω ↦ m t (X ω) (Z ω) := by
  let Q := sampledMeasure P S
  have hS0 : P {ω | S ω = true} ≠ 0 := sampling_measure_ne_zero_of_overlap hX hA hS hπS hov
  have : IsProbabilityMeasure Q := isProbabilityMeasure_sampledMeasure hS0
  obtain ⟨ε, hε, _, _, hε_e⟩ := hasAreaCausalOverlap_iff.mp hov
  have hmS : MeasurableSet {ω | S ω = true} := hS (measurableSet_singleton true)
  have hmT : MeasurableSet {ω | T ω = t} := hT (measurableSet_singleton t)
  have hST_ne0 : P {ω | S ω = true ∧ T ω = t} ≠ 0 :=
    inter_sampling_trt_ne_zero_of_overlap hX hZ hA hT hS hπS he hov t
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
    dsimp only [Q]
    rw [sampledMeasure_def, cond_cond_eq_cond_inter hmS hmT P]
    rfl
  have hm_ce : (Q[|{ω | T ω = t}])[realizedOutcome T Y | sigmaXZ X Z] =ᵐ[Q[|{ω | T ω = t}]]
      fun ω ↦ m t (X ω) (Z ω) := by
    rw [hcond_eq]; exact (isOutcomeRegression_iff.mp hm).2 t
  have hm_int_Ut : Integrable (fun ω ↦ m t (X ω) (Z ω)) (Q[|{ω | T ω = t}]) :=
    integrable_condExp.congr hm_ce
  have hg_meas : Measurable[sigmaXZ X Z] (fun ω ↦ m t (X ω) (Z ω)) :=
    measurable_sigmaXZ_comp ((isOutcomeRegression_iff.mp hm).1 t)
  have hg_aesm : AEStronglyMeasurable (fun ω ↦ m t (X ω) (Z ω)) Q :=
    (hg_meas.mono (sigmaXZ_le hX hZ) le_rfl).aestronglyMeasurable
  let ind_t : Ω → ℝ := {ω' | T ω' = t}.indicator (fun _ ↦ (1 : ℝ))
  let e_t : Ω → ℝ := fun ω ↦ if t then e (X ω) (Z ω) else 1 - e (X ω) (Z ω)
  have he_t_ce : Q[ind_t | sigmaXZ X Z] =ᵐ[Q] e_t := by
    cases t
    · have hind_rew : ind_t = fun ω ↦ 1 - boolInd (T ω) := by
        ext ω; exact (one_sub_boolInd_eq_indicator T ω).symm
      rw [hind_rew]
      filter_upwards [condExp_boolInd_eq_one_sub hT (sigmaXZ_le hX hZ),
        (isSamplePropensity_iff.mp he).2] with ω hsub heω
      have heω' : Q[fun ω' ↦ boolInd (T ω') | sigmaXZ X Z] ω = e (X ω) (Z ω) := heω
      have hsub' : Q[fun ω' ↦ 1 - boolInd (T ω') | sigmaXZ X Z] ω =
          1 - Q[fun ω' ↦ boolInd (T ω') | sigmaXZ X Z] ω := hsub
      simpa [e_t, heω'] using hsub'
    · have hind_rew : ind_t = fun ω ↦ boolInd (T ω) := by
        ext ω; exact (boolInd_eq_indicator T ω).symm
      rw [hind_rew]
      simpa [e_t] using (isSamplePropensity_iff.mp he).2
  have he_t_lb : ∀ ω, ε ≤ e_t ω := fun ω ↦ by
    cases t
    · simp only [e_t, Bool.false_eq_true, ↓reduceIte]; linarith [(hε_e (X ω) (Z ω)).2]
    · simp only [e_t, ↓reduceIte]; exact (hε_e (X ω) (Z ω)).1.le
  let f_n : ℕ → Ω → ℝ := fun n ω ↦ min ‖m t (X ω) (Z ω)‖ (n : ℝ)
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
      ε⁻¹ * (Q.real {ω | T ω = t} * ∫ ω, ‖m t (X ω) (Z ω)‖ ∂(Q[|{ω | T ω = t}])) := by
    intro n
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
      have het_int : Integrable (fun ω ↦ e_t ω * f_n n ω) Q := integrable_condExp.congr hce_mul
      refine integral_mono ((hf_n_int n).const_mul ε) het_int fun ω ↦ ?_
      exact mul_le_mul_of_nonneg_right (he_t_lb ω) (le_min (norm_nonneg _) (Nat.cast_nonneg n))
    have hce_eq : ∫ ω, e_t ω * f_n n ω ∂Q = ∫ ω, ind_t ω * f_n n ω ∂Q := by
      rw [integral_congr_ae hce_mul.symm,
        integral_condExp (sigmaXZ_le hX hZ) (f := fun ω ↦ ind_t ω * f_n n ω)]
    have hind_le : ∫ ω, ind_t ω * f_n n ω ∂Q ≤
        Q.real {ω | T ω = t} * ∫ ω, ‖m t (X ω) (Z ω)‖ ∂(Q[|{ω | T ω = t}]) := by
      rw [measureReal_mul_integral_cond hmT hQUt_ne0 (fun ω ↦ ‖m t (X ω) (Z ω)‖)]
      have hm_norm_int : Integrable ({ω' | T ω' = t}.indicator (fun ω ↦ ‖m t (X ω) (Z ω)‖)) Q :=
        integrable_indicator_of_integrable_cond hmT hQUt_ne0 hm_int_Ut.norm
      refine integral_mono hprod_int hm_norm_int fun ω ↦ ?_
      dsimp only [ind_t, f_n]
      by_cases hω : T ω = t
      · simp [hω]
      · simp [hω]
    have hmul_le : ε * ∫ ω, f_n n ω ∂Q ≤
        Q.real {ω | T ω = t} * ∫ ω, ‖m t (X ω) (Z ω)‖ ∂(Q[|{ω | T ω = t}]) :=
      hε_le.trans (hce_eq ▸ hind_le)
    rw [le_inv_mul_iff₀ hε]
    exact hmul_le
  have hg_int_Q : Integrable (fun ω ↦ m t (X ω) (Z ω)) Q := by
    refine ⟨hg_aesm, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    let C : ℝ := ε⁻¹ * (Q.real {ω | T ω = t} * ∫ ω, ‖m t (X ω) (Z ω)‖ ∂(Q[|{ω | T ω = t}]))
    have hsup_eq : (fun ω ↦ ‖m t (X ω) (Z ω)‖ₑ) =
        fun ω ↦ ⨆ n : ℕ, ENNReal.ofReal (f_n n ω) := by
      ext ω
      rw [← ofReal_norm]
      apply le_antisymm
      · obtain ⟨N, hN⟩ := exists_nat_ge ‖m t (X ω) (Z ω)‖
        refine le_iSup_of_le N ?_
        exact ENNReal.ofReal_le_ofReal (le_min le_rfl hN)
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
  refine ⟨hg_int_Q, ?_⟩
  have hY₀_int_Q : Integrable (Y false) Q := by
    dsimp only [Q]; rw [sampledMeasure_def]; exact integrable_cond_of_integrable hY₀_int
  have hY₁_int_Q : Integrable (Y true) Q := by
    dsimp only [Q]; rw [sampledMeasure_def]; exact integrable_cond_of_integrable hY₁_int
  have hYobs_int_Q : Integrable (realizedOutcome T Y) Q := hY₀_int_Q.realizedOutcome hT hY₁_int_Q
  have hfact_ae : Q[fun ω ↦ ind_t ω * realizedOutcome T Y ω | sigmaXZ X Z] =ᵐ[Q]
      fun ω ↦ e_t ω * Q[Y t | sigmaXZ X Z] ω := by
    cases t
    · have h1 := condExp_indicator_false_mul_realizedOutcome_ae_eq
        (sigmaXZ_le hX hZ) hT hY₀_meas hY₁_meas hY₀_int_Q (isSampleUnconfounded_iff.mp hA2)
      filter_upwards [h1, propensityScore_ae_eq_samplePropensity he] with ω hω heω
      have hω' : Q[fun ω' ↦ ind_t ω' * realizedOutcome T Y ω' | sigmaXZ X Z] ω =
          (1 - propensityScore T (sigmaXZ X Z) Q ω) * Q[Y false | sigmaXZ X Z] ω := hω
      rw [hω', heω]
      rfl
    · have h1 := condExp_indicator_true_mul_realizedOutcome_ae_eq
        (sigmaXZ_le hX hZ) hT hY₀_meas hY₁_meas hY₁_int_Q (isSampleUnconfounded_iff.mp hA2)
      filter_upwards [h1, propensityScore_ae_eq_samplePropensity he] with ω hω heω
      have hω' : Q[fun ω' ↦ ind_t ω' * realizedOutcome T Y ω' | sigmaXZ X Z] ω =
          propensityScore T (sigmaXZ X Z) Q ω * Q[Y true | sigmaXZ X Z] ω := hω
      rw [hω', heω]
      rfl
  have he_t_meas : Measurable[sigmaXZ X Z] e_t := by
    cases t
    · exact measurable_const.sub (measurable_sigmaXZ_comp (isSamplePropensity_iff.mp he).1)
    · exact measurable_sigmaXZ_comp (isSamplePropensity_iff.mp he).1
  have he_t_bd : ∀ ω, |e_t ω| ≤ 1 := fun ω ↦ by
    have h := hε_e (X ω) (Z ω)
    cases t <;> dsimp only [e_t] <;> simp only [Bool.false_eq_true, ↓reduceIte, abs_le] <;>
      constructor <;> linarith [h.1, h.2, hε]
  have hLHS_int : Integrable (fun ω ↦ e_t ω * Q[Y t | sigmaXZ X Z] ω) Q :=
    integrable_condExp.bdd_mul ((he_t_meas.mono (sigmaXZ_le hX hZ) le_rfl).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using he_t_bd ω)
  have hRHS_int : Integrable (fun ω ↦ e_t ω * m t (X ω) (Z ω)) Q :=
    hg_int_Q.bdd_mul ((he_t_meas.mono (sigmaXZ_le hX hZ) le_rfl).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using he_t_bd ω)
  have hset_eq : ∀ s : Set Ω, MeasurableSet[sigmaXZ X Z] s → Q s < ⊤ →
      ∫ ω in s, e_t ω * m t (X ω) (Z ω) ∂Q = ∫ ω in s, e_t ω * Q[Y t | sigmaXZ X Z] ω ∂Q := by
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
        ∫ ω in s, m t (X ω) (Z ω) ∂(Q[|{ω | T ω = t}]) := by
      have hYobs_Ut : Integrable (realizedOutcome T Y) (Q[|{ω | T ω = t}]) :=
        integrable_cond_of_integrable hYobs_int_Q
      rw [← setIntegral_condExp (sigmaXZ_le hX hZ) hYobs_Ut hs]
      exact setIntegral_congr_ae hsΩ (hm_ce.mono fun _ h _ ↦ h)
    have h4 : Q.real {ω | T ω = t} * ∫ ω in s, m t (X ω) (Z ω) ∂(Q[|{ω | T ω = t}]) =
        ∫ ω in s, ind_t ω * m t (X ω) (Z ω) ∂Q := by
      have hind_s : {ω' | T ω' = t}.indicator (fun ω ↦ s.indicator (fun ω' ↦ m t (X ω') (Z ω')) ω) =
          fun ω ↦ s.indicator (fun ω' ↦ ind_t ω' * m t (X ω') (Z ω')) ω := by
        ext ω; by_cases hωs : ω ∈ s <;> by_cases hωT : T ω = t <;> simp [ind_t, hωs, hωT]
      rw [← integral_indicator hsΩ, measureReal_mul_integral_cond hmT hQUt_ne0, hind_s,
        integral_indicator hsΩ]
    have h5 : ∫ ω in s, ind_t ω * m t (X ω) (Z ω) ∂Q =
        ∫ ω in s, e_t ω * m t (X ω) (Z ω) ∂Q := by
      have hind_m_int : Integrable (fun ω ↦ ind_t ω * m t (X ω) (Z ω)) Q :=
        hg_int_Q.bdd_mul ((measurable_const.indicator hmT).aestronglyMeasurable)
          (Eventually.of_forall fun ω ↦ by
            simpa only [norm_one] using norm_indicator_le_norm_self (fun _ ↦ (1 : ℝ)) ω)
      have hmul_ce : Q[fun ω ↦ ind_t ω * m t (X ω) (Z ω) | sigmaXZ X Z] =ᵐ[Q]
          fun ω ↦ e_t ω * m t (X ω) (Z ω) := by
        filter_upwards [condExp_mul_of_stronglyMeasurable_right hg_meas.stronglyMeasurable
          hind_m_int hind_int, he_t_ce] with ω hpull hce
        change Q[fun ω ↦ ind_t ω * m t (X ω) (Z ω) | sigmaXZ X Z] ω =
          Q[ind_t | sigmaXZ X Z] ω * m t (X ω) (Z ω) at hpull
        rw [hpull, hce]
      rw [← setIntegral_condExp (sigmaXZ_le hX hZ) hind_m_int hs]
      exact setIntegral_congr_ae hsΩ (hmul_ce.mono fun _ h _ ↦ h)
    rw [h1, h2, h3, h4, h5]
  have hae_mul : (fun ω ↦ e_t ω * m t (X ω) (Z ω)) =ᵐ[Q]
      fun ω ↦ e_t ω * Q[Y t | sigmaXZ X Z] ω := by
    have hsm_L : StronglyMeasurable[sigmaXZ X Z] (fun ω ↦ e_t ω * Q[Y t | sigmaXZ X Z] ω) :=
      he_t_meas.stronglyMeasurable.mul (stronglyMeasurable_condExp (m := sigmaXZ X Z))
    have hsm_R : StronglyMeasurable[sigmaXZ X Z] (fun ω ↦ e_t ω * m t (X ω) (Z ω)) :=
      he_t_meas.stronglyMeasurable.mul hg_meas.stronglyMeasurable
    have hce_1 := ae_eq_condExp_of_forall_setIntegral_eq (sigmaXZ_le hX hZ) hLHS_int
      (fun _ _ _ ↦ hRHS_int.integrableOn) hset_eq hsm_R.aestronglyMeasurable
    have hce_2 : Q[fun ω ↦ e_t ω * Q[Y t | sigmaXZ X Z] ω | sigmaXZ X Z] =ᵐ[Q]
        fun ω ↦ e_t ω * Q[Y t | sigmaXZ X Z] ω :=
      EventuallyEq.of_eq (condExp_of_stronglyMeasurable (sigmaXZ_le hX hZ) hsm_L hLHS_int)
    exact hce_1.trans hce_2
  filter_upwards [hae_mul] with ω hω
  have het_ne : e_t ω ≠ 0 := (hε.trans_le (he_t_lb ω)).ne'
  exact (mul_left_cancel₀ het_ne hω).symm

/-- Under `(A4)`, area-specific sample propensity $e_j(X, Z)$ equals overall sample propensity
$e(X, Z)$ a.e. under `P[|{S = true ∧ A = j}]`. -/
theorem areaSamplePropensity_ae_eq_of_areaIgnorable
    [StandardBorelSpace Ω] [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πS : 𝒳 → 𝒜 → ℝ} {πA : 𝒜 → 𝒳 → 𝒵 → ℝ} {e : 𝒳 → 𝒵 → ℝ} {ej : 𝒜 → 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
    (hπS : IsSamplingProb P X A S πS) (hπA : IsSampleAreaProb P X Z A S πA)
    (he : IsSamplePropensity P X Z T S e) (hej : IsAreaSamplePropensity P X Z A T S ej)
    (hov : HasAreaCausalOverlap πS πA e) (hA4 : IsAreaIgnorable P X Z A T S Y hX hZ) (j : 𝒜) :
    (fun ω ↦ ej j (X ω) (Z ω)) =ᵐ[P[|{ω | S ω = true ∧ A ω = j}]] fun ω ↦ e (X ω) (Z ω) := by
  let Q := sampledMeasure P S
  have hS0 : P {ω | S ω = true} ≠ 0 := sampling_measure_ne_zero_of_overlap hX hA hS hπS hov
  have : IsProbabilityMeasure Q := isProbabilityMeasure_sampledMeasure hS0
  have hmS : MeasurableSet {ω | S ω = true} := hS (measurableSet_singleton true)
  have hmA : MeasurableSet {ω | A ω = j} := hA (measurableSet_singleton j)
  have hSA_ne0 : P {ω | S ω = true ∧ A ω = j} ≠ 0 :=
    inter_sampling_area_ne_zero_of_overlap hX hZ hA hS hπS hπA hov j
  have hQUj_ne0 : Q {ω | A ω = j} ≠ 0 := by
    intro h0
    have hinter : {ω | S ω = true} ∩ {ω | A ω = j} = {ω | S ω = true ∧ A ω = j} := by
      ext ω; simp
    have hmul := cond_mul_eq_inter hmS {ω | A ω = j} P
    rw [← sampledMeasure_def] at hmul
    change Q {ω | A ω = j} * P {ω | S ω = true} = P ({ω | S ω = true} ∩ {ω | A ω = j}) at hmul
    rw [h0, zero_mul, hinter] at hmul
    exact hSA_ne0 hmul.symm
  have hcond_eq : Q[|{ω | A ω = j}] = P[|{ω | S ω = true ∧ A ω = j}] := by
    dsimp only [Q]
    rw [sampledMeasure_def, cond_cond_eq_cond_inter hmS hmA P]
    rfl
  rw [← hcond_eq]
  have hej_ce : (Q[|{ω | A ω = j}])[fun ω ↦ boolInd (T ω) | sigmaXZ X Z] =ᵐ[Q[|{ω | A ω = j}]]
      fun ω ↦ ej j (X ω) (Z ω) := by
    rw [hcond_eq]; exact (isAreaSamplePropensity_iff.mp hej).2 j
  obtain ⟨ε, hε, _, hε_πA, hε_e⟩ := hasAreaCausalOverlap_iff.mp hov
  have he_int : Integrable (fun ω ↦ e (X ω) (Z ω)) (Q[|{ω | A ω = j}]) :=
    Integrable.of_bound
      ((measurable_sigmaXZ_comp (isSamplePropensity_iff.mp he).1).mono
        (sigmaXZ_le hX hZ) le_rfl).aestronglyMeasurable
      1 (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [(hε_e (X ω) (Z ω)).1, (hε_e (X ω) (Z ω)).2])
  have hej_int : Integrable (fun ω ↦ ej j (X ω) (Z ω)) (Q[|{ω | A ω = j}]) :=
    integrable_condExp.congr hej_ce
  have hset_eq : ∀ s : Set Ω, MeasurableSet[sigmaXZ X Z] s → (Q[|{ω | A ω = j}]) s < ⊤ →
      ∫ ω in s, ej j (X ω) (Z ω) ∂(Q[|{ω | A ω = j}]) =
        ∫ ω in s, e (X ω) (Z ω) ∂(Q[|{ω | A ω = j}]) := by
    intro s hs _
    have hsΩ : MeasurableSet s := sigmaXZ_le hX hZ s hs
    have hT_int_Uj : Integrable (fun ω ↦ boolInd (T ω)) (Q[|{ω | A ω = j}]) :=
      integrable_boolInd_comp hT
    have hlhs : ∫ ω in s, ej j (X ω) (Z ω) ∂(Q[|{ω | A ω = j}]) =
        ∫ ω in s, boolInd (T ω) ∂(Q[|{ω | A ω = j}]) := by
      rw [← setIntegral_condExp (sigmaXZ_le hX hZ) hT_int_Uj hs]
      exact setIntegral_congr_ae hsΩ (hej_ce.symm.mono fun _ h _ ↦ h)
    rw [hlhs]
    apply mul_left_cancel₀ ((measureReal_ne_zero_iff).mpr hQUj_ne0)
    have hscale (f : Ω → ℝ) :
        Q.real {ω | A ω = j} * ∫ ω in s, f ω ∂(Q[|{ω | A ω = j}]) =
          ∫ ω, areaInd j (A ω) * (s.indicator f ω) ∂Q := by
      rw [← integral_indicator hsΩ, measureReal_mul_integral_cond hmA hQUj_ne0]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      rw [← areaInd_mul_eq_indicator j A]
    rw [hscale (fun ω ↦ boolInd (T ω)), hscale (fun ω ↦ e (X ω) (Z ω))]
    have hs_sup : MeasurableSet[MeasurableSpace.comap
        (fun ω ↦ (Y false ω, Y true ω, T ω)) inferInstance ⊔ sigmaXZ X Z] s :=
      (le_sup_right : sigmaXZ X Z ≤ _) s hs
    have hsT_meas : Measurable[MeasurableSpace.comap
        (fun ω ↦ (Y false ω, Y true ω, T ω)) inferInstance ⊔ sigmaXZ X Z]
        (fun ω ↦ s.indicator (fun ω' ↦ boolInd (T ω')) ω) := by
      have hT_m : Measurable[MeasurableSpace.comap
          (fun ω ↦ (Y false ω, Y true ω, T ω)) inferInstance] (fun ω ↦ boolInd (T ω)) :=
        (Measurable.of_discrete (f := boolInd)).comp
          ((measurable_snd.comp measurable_snd).comp
            (comap_measurable (m := (inferInstance : MeasurableSpace (ℝ × ℝ × Bool)))
              (fun ω ↦ (Y false ω, Y true ω, T ω))))
      exact (hT_m.mono le_sup_left le_rfl).indicator hs_sup
    have hse_meas : Measurable[MeasurableSpace.comap
        (fun ω ↦ (Y false ω, Y true ω, T ω)) inferInstance ⊔ sigmaXZ X Z]
        (fun ω ↦ s.indicator (fun ω' ↦ e (X ω') (Z ω')) ω) :=
      ((measurable_sigmaXZ_comp (isSamplePropensity_iff.mp he).1).indicator hs).mono
        le_sup_right le_rfl
    have hsT_int : Integrable (fun ω ↦ s.indicator (fun ω' ↦ boolInd (T ω')) ω) Q :=
      (integrable_boolInd_comp hT).indicator hsΩ
    have hse_int : Integrable (fun ω ↦ s.indicator (fun ω' ↦ e (X ω') (Z ω')) ω) Q := by
      have he_Q : Integrable (fun ω ↦ e (X ω) (Z ω)) Q :=
        integrable_condExp.congr (isSamplePropensity_iff.mp he).2
      exact he_Q.indicator hsΩ
    rw [integral_sampled_areaInd_mul_eq hX hZ hA hT hY₀_meas hY₁_meas hπA hA4 j hsT_meas hsT_int,
      integral_sampled_areaInd_mul_eq hX hZ hA hT hY₀_meas hY₁_meas hπA hA4 j hse_meas hse_int]
    have hπA_sm : StronglyMeasurable[sigmaXZ X Z] (fun ω ↦ πA j (X ω) (Z ω)) :=
      stronglyMeasurable_sigmaXZ_comp ((isSampleAreaProb_iff.mp hπA).1 j)
    have hπA_bd : ∀ ω, ‖πA j (X ω) (Z ω)‖ ≤ 1 := fun ω ↦ by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [(hε_πA j (X ω) (Z ω)).1, (hε_πA j (X ω) (Z ω)).2]
    have hlhs_int :
        Integrable (fun ω ↦ πA j (X ω) (Z ω) * s.indicator (fun ω' ↦ boolInd (T ω')) ω) Q :=
      hsT_int.bdd_mul ((hπA_sm.mono (sigmaXZ_le hX hZ)).aestronglyMeasurable)
        (Eventually.of_forall hπA_bd)
    have hce_sT : Q[fun ω ↦ s.indicator (fun ω' ↦ boolInd (T ω')) ω | sigmaXZ X Z] =ᵐ[Q]
        fun ω ↦ s.indicator (fun ω' ↦ e (X ω') (Z ω')) ω := by
      have hind_pull := condExp_indicator (μ := Q) (m := sigmaXZ X Z)
        (integrable_boolInd_comp (P := Q) hT) hs
      filter_upwards [hind_pull, (isSamplePropensity_iff.mp he).2] with ω hp hω
      have hω' : Q[fun ω' ↦ boolInd (T ω') | sigmaXZ X Z] ω = e (X ω) (Z ω) := hω
      rw [hp]
      by_cases hωs : ω ∈ s <;> simp [hωs, hω']
    rw [← integral_condExp (sigmaXZ_le hX hZ)
      (f := fun ω ↦ πA j (X ω) (Z ω) * s.indicator (fun ω' ↦ boolInd (T ω')) ω)]
    have hpull := condExp_mul_of_stronglyMeasurable_left hπA_sm hlhs_int hsT_int
    refine integral_congr_ae ?_
    filter_upwards [hpull, hce_sT] with ω hp hc
    have hp' : Q[fun ω' ↦ πA j (X ω') (Z ω') *
        s.indicator (fun ω'' ↦ boolInd (T ω'')) ω' | sigmaXZ X Z] ω =
        πA j (X ω) (Z ω) *
          Q[fun ω' ↦ s.indicator (fun ω'' ↦ boolInd (T ω'')) ω' | sigmaXZ X Z] ω := hp
    rw [hp', hc]
  have hae := ae_eq_condExp_of_forall_setIntegral_eq (sigmaXZ_le hX hZ) he_int
    (fun _ _ _ ↦ hej_int.integrableOn) hset_eq
    (measurable_sigmaXZ_comp ((isAreaSamplePropensity_iff.mp hej).1 j)).aestronglyMeasurable
  have hcond_e : (Q[|{ω | A ω = j}])[fun ω ↦ e (X ω) (Z ω) | sigmaXZ X Z] =ᵐ[Q[|{ω | A ω = j}]]
      fun ω ↦ e (X ω) (Z ω) :=
    EventuallyEq.of_eq (condExp_of_stronglyMeasurable (sigmaXZ_le hX hZ)
      (stronglyMeasurable_sigmaXZ_comp (isSamplePropensity_iff.mp he).1) he_int)
  exact hae.trans hcond_e

private theorem condExp_indicator_cond_of_condIndep
    [StandardBorelSpace Ω] [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀ : Measurable (Y false)) (hY₁ : Measurable (Y true))
    (hA4 : IsAreaIgnorable P X Z A T S Y hX hZ) (j : 𝒜)
    (hSA_ne0 : P {ω | S ω = true ∧ A ω = j} ≠ 0)
    {B : Set Ω} (hB : MeasurableSet[MeasurableSpace.comap
      (fun ω ↦ (Y false ω, Y true ω, T ω)) inferInstance] B) :
    (P[|{ω | S ω = true ∧ A ω = j}])[B.indicator (fun _ ↦ (1 : ℝ)) | sigmaXZ X Z]
      =ᵐ[P[|{ω | S ω = true ∧ A ω = j}]]
      (sampledMeasure P S)[B.indicator (fun _ ↦ (1 : ℝ)) | sigmaXZ X Z] := by
  let Q := sampledMeasure P S
  have hS0 : P {ω | S ω = true} ≠ 0 :=
    fun h0 ↦ hSA_ne0 (measure_mono_null (fun _ h ↦ h.1) h0)
  have : IsProbabilityMeasure Q := isProbabilityMeasure_sampledMeasure hS0
  have hmS : MeasurableSet {ω | S ω = true} := hS (measurableSet_singleton true)
  have hmA : MeasurableSet {ω | A ω = j} := hA (measurableSet_singleton j)
  have hQUj_ne0 : Q {ω | A ω = j} ≠ 0 := by
    intro h0
    have hinter : {ω | S ω = true} ∩ {ω | A ω = j} = {ω | S ω = true ∧ A ω = j} := by
      ext ω; simp
    have hmul := cond_mul_eq_inter hmS {ω | A ω = j} P
    rw [← sampledMeasure_def] at hmul
    change Q {ω | A ω = j} * P {ω | S ω = true} = P ({ω | S ω = true} ∩ {ω | A ω = j}) at hmul
    rw [h0, zero_mul, hinter] at hmul
    exact hSA_ne0 hmul.symm
  have hcond_eq : Q[|{ω | A ω = j}] = P[|{ω | S ω = true ∧ A ω = j}] := by
    dsimp only [Q]
    rw [sampledMeasure_def, cond_cond_eq_cond_inter hmS hmA P]
    rfl
  rw [← hcond_eq]
  let f : Ω → ℝ := B.indicator (fun _ ↦ (1 : ℝ))
  let gQ : Ω → ℝ := Q[f | sigmaXZ X Z]
  have hmH : MeasurableSpace.comap (fun ω ↦ (Y false ω, Y true ω, T ω)) inferInstance ≤ mΩ :=
    (hY₀.prodMk (hY₁.prodMk hT)).comap_le
  have hmF : MeasurableSpace.comap A inferInstance ≤ mΩ := hA.comap_le
  have hmG : sigmaXZ X Z ≤ mΩ := sigmaXZ_le hX hZ
  have hf_int_Q : Integrable f Q := (integrable_const 1).indicator (hmH B hB)
  have hf_int_Uj : Integrable f (Q[|{ω | A ω = j}]) :=
    (integrable_const 1).indicator (hmH B hB)
  have hgQ_int_Uj : Integrable gQ (Q[|{ω | A ω = j}]) :=
    integrable_cond_of_integrable integrable_condExp
  have hCI : CondIndep (sigmaXZ X Z) (MeasurableSpace.comap A inferInstance)
      (MeasurableSpace.comap (fun ω ↦ (Y false ω, Y true ω, T ω)) inferInstance) hmG Q :=
    ((isAreaIgnorable_iff (mΩ := mΩ)).mp hA4).symm
  have hAj : MeasurableSet[MeasurableSpace.comap A inferInstance] {ω | A ω = j} :=
    ⟨{j}, measurableSet_singleton j, rfl⟩
  have hset_eq : ∀ s : Set Ω, MeasurableSet[sigmaXZ X Z] s → (Q[|{ω | A ω = j}]) s < ⊤ →
      ∫ ω in s, gQ ω ∂(Q[|{ω | A ω = j}]) = ∫ ω in s, f ω ∂(Q[|{ω | A ω = j}]) := by
    intro s hs _
    have hsΩ : MeasurableSet s := hmG s hs
    apply mul_left_cancel₀ ((measureReal_ne_zero_iff).mpr hQUj_ne0)
    have hscale (φ : Ω → ℝ) :
        Q.real {ω | A ω = j} * ∫ ω in s, φ ω ∂(Q[|{ω | A ω = j}]) =
          ∫ ω, {ω' | A ω' = j}.indicator (fun _ ↦ (1 : ℝ)) ω * s.indicator φ ω ∂Q := by
      rw [← integral_indicator hsΩ, measureReal_mul_integral_cond hmA hQUj_ne0]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      by_cases hAω : A ω = j <;> simp [hAω]
    rw [hscale gQ, hscale f]
    have hsgQ_meas : Measurable[MeasurableSpace.comap
        (fun ω ↦ (Y false ω, Y true ω, T ω)) inferInstance ⊔ sigmaXZ X Z] (s.indicator gQ) :=
      ((stronglyMeasurable_condExp (m := sigmaXZ X Z) (f := f)).measurable.indicator hs).mono
        le_sup_right le_rfl
    have hsf_meas : Measurable[MeasurableSpace.comap
        (fun ω ↦ (Y false ω, Y true ω, T ω)) inferInstance ⊔ sigmaXZ X Z] (s.indicator f) :=
      (((measurable_const.indicator hB).mono le_sup_left le_rfl).indicator
        ((le_sup_right : sigmaXZ X Z ≤ _) s hs))
    have hsgQ_int : Integrable (s.indicator gQ) Q := integrable_condExp.indicator hsΩ
    have hsf_int : Integrable (s.indicator f) Q := hf_int_Q.indicator hsΩ
    rw [integral_indicator_mul_eq_of_condIndep (mΩ := mΩ) hmF hmG hmH hCI hAj hsgQ_meas hsgQ_int,
      integral_indicator_mul_eq_of_condIndep (mΩ := mΩ) hmF hmG hmH hCI hAj hsf_meas hsf_int]
    let w : Ω → ℝ := s.indicator (Q[{ω' | A ω' = j}.indicator (fun _ ↦ (1 : ℝ)) | sigmaXZ X Z])
    have hw_sm : StronglyMeasurable[sigmaXZ X Z] w :=
      (stronglyMeasurable_condExp (m := sigmaXZ X Z)).indicator hs
    have hw_bd : ∀ᵐ ω ∂Q, ‖w ω‖ ≤ 1 := by
      have hind_bd : ∀ᵐ ω ∂Q, ‖{ω' | A ω' = j}.indicator (fun _ ↦ (1 : ℝ)) ω‖ ≤ 1 :=
        Eventually.of_forall fun ω ↦ by
          simpa only [norm_one] using norm_indicator_le_norm_self (fun _ ↦ (1 : ℝ)) ω
      filter_upwards [ae_bdd_norm_condExp_of_ae_bdd_norm (m := sigmaXZ X Z) hind_bd] with ω hω
      exact (norm_indicator_le_norm_self _ ω).trans hω
    have hwf_eq : (fun ω ↦ Q[{ω' | A ω' = j}.indicator (fun _ ↦ (1 : ℝ)) | sigmaXZ X Z] ω *
        s.indicator f ω) = fun ω ↦ w ω * f ω := by
      ext ω; by_cases hωs : ω ∈ s <;> simp [w, hωs]
    have hwgQ_eq : (fun ω ↦ Q[{ω' | A ω' = j}.indicator (fun _ ↦ (1 : ℝ)) | sigmaXZ X Z] ω *
        s.indicator gQ ω) = fun ω ↦ w ω * gQ ω := by
      ext ω; by_cases hωs : ω ∈ s <;> simp [w, hωs]
    rw [hwf_eq, hwgQ_eq]
    have hwf_int : Integrable (fun ω ↦ w ω * f ω) Q :=
      hf_int_Q.bdd_mul ((hw_sm.mono hmG).aestronglyMeasurable) hw_bd
    have hpull := condExp_mul_of_stronglyMeasurable_left hw_sm hwf_int hf_int_Q
    rw [← integral_condExp hmG (f := fun ω ↦ w ω * f ω)]
    exact integral_congr_ae hpull.symm
  have hae := ae_eq_condExp_of_forall_setIntegral_eq hmG hf_int_Uj
    (fun _ _ _ ↦ hgQ_int_Uj.integrableOn) hset_eq
    (stronglyMeasurable_condExp (m := sigmaXZ X Z) (f := f)).aestronglyMeasurable
  exact hae.symm

/-- Under sample unconfoundedness `(A2)` and area ignorability `(A4)`, treatment and potential
outcomes remain conditionally independent given `(X, Z)` within area `{S = 1 ∧ A = j}`. -/
theorem areaUnconfounded_of_sampleUnconfounded_of_areaIgnorable
    [StandardBorelSpace Ω] [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀ : Measurable (Y false)) (hY₁ : Measurable (Y true))
    (hA2 : IsSampleUnconfounded P X Z T S Y hX hZ)
    (hA4 : IsAreaIgnorable P X Z A T S Y hX hZ) (j : 𝒜)
    (hSA_ne0 : P {ω | S ω = true ∧ A ω = j} ≠ 0) :
    ProbabilityTheory.IsUnconfounded T (Y false) (Y true) (sigmaXZ X Z)
      (sigmaXZ_le hX hZ) (P[|{ω | S ω = true ∧ A ω = j}]) := by
  let Q := sampledMeasure P S
  let Uj : Set Ω := {ω | S ω = true ∧ A ω = j}
  have hS0 : P {ω | S ω = true} ≠ 0 :=
    fun h0 ↦ hSA_ne0 (measure_mono_null (fun _ h ↦ h.1) h0)
  have : IsProbabilityMeasure Q := isProbabilityMeasure_sampledMeasure hS0
  have hmS : MeasurableSet {ω | S ω = true} := hS (measurableSet_singleton true)
  have hmA : MeasurableSet {ω | A ω = j} := hA (measurableSet_singleton j)
  have hcond_eq : Q[|{ω | A ω = j}] = P[|Uj] := by
    dsimp only [Q, Uj]
    rw [sampledMeasure_def, cond_cond_eq_cond_inter hmS hmA P]
    rfl
  have : IsProbabilityMeasure (P[|Uj]) := cond_isProbabilityMeasure hSA_ne0
  have hmG : sigmaXZ X Z ≤ mΩ := sigmaXZ_le hX hZ
  have hmT : MeasurableSpace.comap T inferInstance ≤ mΩ := hT.comap_le
  have hmY : MeasurableSpace.comap (fun ω ↦ (Y false ω, Y true ω)) inferInstance ≤ mΩ :=
    (hY₀.prodMk hY₁).comap_le
  have hmYT : MeasurableSpace.comap (fun ω ↦ (Y false ω, Y true ω, T ω)) inferInstance ≤ mΩ :=
    (hY₀.prodMk (hY₁.prodMk hT)).comap_le
  have hmT_le_YT : MeasurableSpace.comap T inferInstance ≤
      MeasurableSpace.comap (fun ω ↦ (Y false ω, Y true ω, T ω)) inferInstance := by
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨(fun p : ℝ × ℝ × Bool ↦ p.2.2) ⁻¹' s,
      (measurable_snd.comp measurable_snd) hs, rfl⟩
  have hmY_le_YT : MeasurableSpace.comap (fun ω ↦ (Y false ω, Y true ω)) inferInstance ≤
      MeasurableSpace.comap (fun ω ↦ (Y false ω, Y true ω, T ω)) inferInstance := by
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨(fun p : ℝ × ℝ × Bool ↦ (p.1, p.2.1)) ⁻¹' s,
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd)) hs, rfl⟩
  rw [isUnconfounded_iff]
  refine (condIndep_iff (sigmaXZ X Z) (MeasurableSpace.comap T inferInstance)
    (MeasurableSpace.comap (fun ω ↦ (Y false ω, Y true ω)) inferInstance)
    hmG hmT hmY (P[|Uj])).2 ?_
  intro tT tY htT htY
  have htT_YT : MeasurableSet[MeasurableSpace.comap
      (fun ω ↦ (Y false ω, Y true ω, T ω)) inferInstance] tT := hmT_le_YT tT htT
  have htY_YT : MeasurableSet[MeasurableSpace.comap
      (fun ω ↦ (Y false ω, Y true ω, T ω)) inferInstance] tY := hmY_le_YT tY htY
  have htTY_YT : MeasurableSet[MeasurableSpace.comap
      (fun ω ↦ (Y false ω, Y true ω, T ω)) inferInstance] (tT ∩ tY) := htT_YT.inter htY_YT
  have h1 := condExp_indicator_cond_of_condIndep hX hZ hA hT hS hY₀ hY₁ hA4 j hSA_ne0 htTY_YT
  have h2 := condExp_indicator_cond_of_condIndep hX hZ hA hT hS hY₀ hY₁ hA4 j hSA_ne0 htT_YT
  have h3 := condExp_indicator_cond_of_condIndep hX hZ hA hT hS hY₀ hY₁ hA4 j hSA_ne0 htY_YT
  have hQ_prod := (condIndep_iff (sigmaXZ X Z) (MeasurableSpace.comap T inferInstance)
    (MeasurableSpace.comap (fun ω ↦ (Y false ω, Y true ω)) inferInstance)
    hmG hmT hmY Q).mp ((isSampleUnconfounded_iff.mp hA2)) tT tY htT htY
  have hlift : Q[(tT ∩ tY).indicator (fun _ ↦ (1 : ℝ)) | sigmaXZ X Z] =ᵐ[P[|Uj]]
      Q[tT.indicator (fun _ ↦ (1 : ℝ)) | sigmaXZ X Z] *
        Q[tY.indicator (fun _ ↦ (1 : ℝ)) | sigmaXZ X Z] := by
    rw [← hcond_eq]
    exact hQ_prod.filter_mono (Measure.ae_le_iff_absolutelyContinuous.mpr cond_absolutelyContinuous)
  filter_upwards [h1, h2, h3, hlift] with ω h1ω h2ω h3ω hqω
  have hqω' : Q[(tT ∩ tY).indicator (fun _ ↦ (1 : ℝ)) | sigmaXZ X Z] ω =
      Q[tT.indicator (fun _ ↦ (1 : ℝ)) | sigmaXZ X Z] ω *
        Q[tY.indicator (fun _ ↦ (1 : ℝ)) | sigmaXZ X Z] ω := hqω
  rw [h1ω, hqω', ← h2ω, ← h3ω]
  rfl

end IdentificationBridges

/-! ### Direct IPW, Proposition 1, and Corollary 1 -/

section IPWIdentification

variable {Ω 𝒳 𝒵 𝒜 : Type*} [mΩ : MeasurableSpace Ω]
  [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] [MeasurableSpace 𝒜]

/-- Direct within-area IPW identification (`eqn:de`) assuming `(A1)`, area-level unconfoundedness
given `(X, Z, S = 1, A = j)`, and area-level propensity overlap holding a.e. on `{S = 1, A = j}`.
-/
theorem directIPWScore_expectation_eq_of_areaUnconfounded_ae
    [StandardBorelSpace Ω] [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πS : 𝒳 → 𝒜 → ℝ} {ej : 𝒜 → 𝒳 → 𝒵 → ℝ} {ε : ℝ} (j : 𝒜)
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
    (hY₀_int : Integrable (Y false) P) (hY₁_int : Integrable (Y true) P)
    (hπS : IsSamplingProb P X A S πS) (hej : IsAreaSamplePropensity P X Z A T S ej)
    (hA1 : IsSamplingIgnorable P X Z A T S Y hX hA)
    (hε : 0 < ε) (hπS_lb : ∀ j' x, πS x j' ∈ Set.Ioo ε (1 - ε))
    (hej_lb : ∀ᵐ ω ∂(P[|{ω | S ω = true ∧ A ω = j}]), ej j (X ω) (Z ω) ∈ Set.Ioo ε (1 - ε))
    (hp_pos : 0 < areaProb P A j)
    (hUnc_j : ProbabilityTheory.IsUnconfounded T (Y false) (Y true) (sigmaXZ X Z)
      (sigmaXZ_le hX hZ) (P[|{ω | S ω = true ∧ A ω = j}])) :
    areaATE P A Y j =
      ∫ ω, directIPWScore πS (areaProb P A) ej j
        (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (A ω) (S ω) ∂P := by
  let Uj : Set Ω := {ω | S ω = true ∧ A ω = j}
  have hmUj : MeasurableSet Uj :=
    (hS (measurableSet_singleton true)).inter (hA (measurableSet_singleton j))
  have hdiff_meas : Measurable[MeasurableSpace.comap
      (fun ω ↦ (Y false ω, Y true ω, T ω, Z ω)) inferInstance ⊔ sigmaXA X A]
      (fun ω ↦ Y true ω - Y false ω) := by
    refine Measurable.mono ?_ le_sup_left le_rfl
    have hm := comap_measurable (m := (inferInstance : MeasurableSpace (ℝ × ℝ × Bool × 𝒵)))
      (fun ω ↦ (Y false ω, Y true ω, T ω, Z ω))
    exact (measurable_fst.comp measurable_snd).comp hm |>.sub (measurable_fst.comp hm)
  have hdiff_int : Integrable (fun ω ↦ Y true ω - Y false ω) P := hY₁_int.sub hY₀_int
  have hstep1 := integral_boolInd_areaInd_div_piS_eq hX hZ hA hT hS hY₀_meas hY₁_meas
    hπS hε (fun j' x ↦ (hπS_lb j' x).1.le) hA1 j (areaProb P A j) hdiff_meas hdiff_int
  rw [areaATE_eq_integral_div hA Y j, ← hstep1]
  by_cases hUj0 : P Uj = 0
  · have hAE_zero : ∀ᵐ ω ∂P, boolInd (S ω) * areaInd j (A ω) = 0 := by
      have hnull : ∀ᵐ ω ∂P, ω ∉ Uj := ae_iff.mpr (by simpa [Uj] using hUj0)
      filter_upwards [hnull] with ω hω
      by_cases hSω : S ω = true <;> by_cases hAω : A ω = j
      · exact absurd ⟨hSω, hAω⟩ hω
      · simp [hSω, hAω]
      · simp [hSω]
      · simp [hSω]
    have hzero : ∫ _ : Ω, (0 : ℝ) ∂P = 0 := by simp
    have hL : ∫ ω, (boolInd (S ω) * areaInd j (A ω)) / (πS (X ω) j * areaProb P A j) *
        (Y true ω - Y false ω) ∂P = 0 := by
      rw [← hzero]
      refine integral_congr_ae ?_
      filter_upwards [hAE_zero] with ω hω
      simp [hω]
    have hR : ∫ ω, directIPWScore πS (areaProb P A) ej j (realizedOutcome T Y ω)
        (X ω) (Z ω) (T ω) (A ω) (S ω) ∂P = 0 := by
      rw [← hzero]
      refine integral_congr_ae ?_
      filter_upwards [hAE_zero] with ω hω
      simp [directIPWScore_def, hω]
    rw [hL, hR]
  · have : IsProbabilityMeasure (P[|Uj]) := cond_isProbabilityMeasure hUj0
    have hrew_diff : (fun ω ↦ (boolInd (S ω) * areaInd j (A ω)) /
          (πS (X ω) j * areaProb P A j) * (Y true ω - Y false ω)) =
        fun ω ↦ Uj.indicator (fun ω' ↦
          (πS (X ω') j * areaProb P A j)⁻¹ * (Y true ω' - Y false ω')) ω := by
      ext ω
      by_cases hSω : S ω = true <;> by_cases hAω : A ω = j <;>
        simp [Uj, hSω, hAω, div_eq_inv_mul, mul_assoc]
    have hrew_dir : (fun ω ↦ directIPWScore πS (areaProb P A) ej j
        (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (A ω) (S ω)) =
        fun ω ↦ Uj.indicator (fun ω' ↦ (πS (X ω') j * areaProb P A j)⁻¹ *
          horvitzThompsonContrast T (realizedOutcome T Y)
            (fun ω'' ↦ ej j (X ω'') (Z ω'')) ω') ω := by
      ext ω
      simp only [directIPWScore_def, horvitzThompsonContrast_apply,
        ← boolInd_eq_indicator, ← one_sub_boolInd_eq_indicator]
      by_cases hSω : S ω = true <;> by_cases hAω : A ω = j
      · have hωU : ω ∈ Uj := ⟨hSω, hAω⟩
        simp only [Uj, Set.indicator_of_mem hωU, hSω, boolInd_true, hAω, areaInd_self, mul_one]
        ring
      · have hωU : ω ∉ Uj := fun h ↦ hAω h.2
        simp [Set.indicator_of_notMem hωU, hSω, hAω]
      · have hωU : ω ∉ Uj := fun h ↦ hSω h.1
        simp [Set.indicator_of_notMem hωU, hSω]
      · have hωU : ω ∉ Uj := fun h ↦ hSω h.1
        simp [Set.indicator_of_notMem hωU, hSω]
    rw [hrew_diff, hrew_dir, ← measureReal_mul_integral_cond hmUj hUj0,
      ← measureReal_mul_integral_cond hmUj hUj0]
    congr 1
    have hprop_rew : propensityScore T (sigmaXZ X Z) (P[|Uj]) =ᵐ[P[|Uj]]
        fun ω ↦ ej j (X ω) (Z ω) := by
      have hr : {ω' : Ω | T ω' = true}.indicator (fun _ ↦ (1 : ℝ)) =
          fun ω ↦ boolInd (T ω) := by
        ext ω; exact (boolInd_eq_indicator T ω).symm
      rw [propensityScore_def, hr]
      exact (isAreaSamplePropensity_iff.mp hej).2 j
    have hov_Uj : ∀ᵐ ω ∂(P[|Uj]), ε ≤ propensityScore T (sigmaXZ X Z) (P[|Uj]) ω ∧
        propensityScore T (sigmaXZ X Z) (P[|Uj]) ω ≤ 1 - ε := by
      filter_upwards [hprop_rew, hej_lb] with ω hω hbd
      rw [hω]; exact ⟨hbd.1.le, hbd.2.le⟩
    have hY₀_Uj : Integrable (Y false) (P[|Uj]) := integrable_cond_of_integrable hY₀_int
    have hY₁_Uj : Integrable (Y true) (P[|Uj]) := integrable_cond_of_integrable hY₁_int
    have hht_prop_int : Integrable (horvitzThompsonContrast T (realizedOutcome T Y)
        (propensityScore T (sigmaXZ X Z) (P[|Uj]))) (P[|Uj]) :=
      integrable_horvitzThompsonContrast (sigmaXZ_le hX hZ) hT hY₀_Uj hY₁_Uj hε hov_Uj
    let w : Ω → ℝ := fun ω ↦ (πS (X ω) j * areaProb P A j)⁻¹
    have hw_sm : StronglyMeasurable[sigmaXZ X Z] w := by
      have hπ_j : Measurable (fun x : 𝒳 ↦ πS x j) :=
        (isSamplingProb_iff.mp hπS).1.comp (measurable_id.prodMk measurable_const)
      exact stronglyMeasurable_sigmaXZ_comp_X X Z (hπ_j.mul measurable_const).inv
    have hw_bd : ∀ ω, ‖w ω‖ ≤ (ε * areaProb P A j)⁻¹ := fun ω ↦ by
      have hpos : 0 < πS (X ω) j * areaProb P A j :=
        mul_pos (hε.trans_le (hπS_lb j (X ω)).1.le) hp_pos
      have hden_ge : ε * areaProb P A j ≤ |πS (X ω) j * areaProb P A j| := by
        rw [abs_of_pos hpos]
        exact mul_le_mul_of_nonneg_right (hπS_lb j (X ω)).1.le hp_pos.le
      rw [norm_inv, Real.norm_eq_abs]
      exact inv_anti₀ (mul_pos hε hp_pos) hden_ge
    have hw_aesm : AEStronglyMeasurable w (P[|Uj]) :=
      (hw_sm.mono (sigmaXZ_le hX hZ)).aestronglyMeasurable
    have hdiff_Uj : Integrable (fun ω ↦ Y true ω - Y false ω) (P[|Uj]) := hY₁_Uj.sub hY₀_Uj
    have hw_diff_int : Integrable (fun ω ↦ w ω * (Y true ω - Y false ω)) (P[|Uj]) :=
      hdiff_Uj.bdd_mul hw_aesm (Eventually.of_forall hw_bd)
    have hw_ht_int : Integrable (fun ω ↦ w ω * horvitzThompsonContrast T
        (realizedOutcome T Y) (propensityScore T (sigmaXZ X Z) (P[|Uj])) ω) (P[|Uj]) :=
      hht_prop_int.bdd_mul hw_aesm (Eventually.of_forall hw_bd)
    have hht_ce := condExp_horvitzThompsonContrast_ae_eq (sigmaXZ_le hX hZ) hT
      hY₀_meas hY₁_meas hY₀_Uj hY₁_Uj hUnc_j hε hov_Uj
    have hL_pull := condExp_mul_of_stronglyMeasurable_left hw_sm hw_diff_int hdiff_Uj
    have hR_pull := condExp_mul_of_stronglyMeasurable_left hw_sm hw_ht_int hht_prop_int
    have hcong_ej : ∫ ω, w ω * horvitzThompsonContrast T (realizedOutcome T Y)
        (fun ω'' ↦ ej j (X ω'') (Z ω'')) ω ∂(P[|Uj]) =
        ∫ ω, w ω * horvitzThompsonContrast T (realizedOutcome T Y)
          (propensityScore T (sigmaXZ X Z) (P[|Uj])) ω ∂(P[|Uj]) := by
      refine integral_congr_ae ?_
      filter_upwards [hprop_rew] with ω hω
      simp [horvitzThompsonContrast_apply, hω]
    rw [hcong_ej, ← integral_condExp (sigmaXZ_le hX hZ) (f := fun ω ↦ w ω * (Y true ω - Y false ω)),
      ← integral_condExp (sigmaXZ_le hX hZ) (f := fun ω ↦ w ω * horvitzThompsonContrast T
        (realizedOutcome T Y) (propensityScore T (sigmaXZ X Z) (P[|Uj])) ω)]
    refine integral_congr_ae ?_
    filter_upwards [hL_pull, hR_pull, hht_ce] with ω hLω hRω hceω
    rw [condAvgTreatmentEffect_def] at hceω
    have hLω' : P[|Uj][fun ω' ↦ w ω' * (Y true ω' - Y false ω') | sigmaXZ X Z] ω =
        w ω * P[|Uj][fun ω' ↦ Y true ω' - Y false ω' | sigmaXZ X Z] ω := hLω
    have hRω' : P[|Uj][fun ω' ↦ w ω' * horvitzThompsonContrast T (realizedOutcome T Y)
        (propensityScore T (sigmaXZ X Z) (P[|Uj])) ω' | sigmaXZ X Z] ω =
        w ω * P[|Uj][horvitzThompsonContrast T (realizedOutcome T Y)
          (propensityScore T (sigmaXZ X Z) (P[|Uj])) | sigmaXZ X Z] ω := hRω
    rw [hLω', hRω', hceω]

/-- Direct within-area IPW identification (`eqn:de`) assuming `(A1)`, area-level unconfoundedness
given `(X, Z, S = 1, A = j)`, and pointwise area-level propensity overlap. -/
theorem directIPWScore_expectation_eq_of_areaUnconfounded
    [StandardBorelSpace Ω] [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πS : 𝒳 → 𝒜 → ℝ} {ej : 𝒜 → 𝒳 → 𝒵 → ℝ} {ε : ℝ} (j : 𝒜)
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
    (hY₀_int : Integrable (Y false) P) (hY₁_int : Integrable (Y true) P)
    (hπS : IsSamplingProb P X A S πS) (hej : IsAreaSamplePropensity P X Z A T S ej)
    (hA1 : IsSamplingIgnorable P X Z A T S Y hX hA)
    (hε : 0 < ε) (hπS_lb : ∀ j' x, πS x j' ∈ Set.Ioo ε (1 - ε))
    (hej_lb : ∀ x z, ej j x z ∈ Set.Ioo ε (1 - ε))
    (hp_pos : 0 < areaProb P A j)
    (hUnc_j : ProbabilityTheory.IsUnconfounded T (Y false) (Y true) (sigmaXZ X Z)
      (sigmaXZ_le hX hZ) (P[|{ω | S ω = true ∧ A ω = j}])) :
    areaATE P A Y j =
      ∫ ω, directIPWScore πS (areaProb P A) ej j
        (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (A ω) (S ω) ∂P :=
  directIPWScore_expectation_eq_of_areaUnconfounded_ae j hX hZ hA hT hS hY₀_meas hY₁_meas
    hY₀_int hY₁_int hπS hej hA1 hε hπS_lb (Eventually.of_forall fun ω ↦ hej_lb (X ω) (Z ω))
    hp_pos hUnc_j

/-- Direct within-area IPW identification (`eqn:de`) under `(A1)`–`(A4)`: area ignorability `(A4)`
together with `(A2)`–`(A3)` implies within-area unconfoundedness, `e_j = e` a.e., and overlap. -/
theorem directIPWScore_expectation_eq
    [StandardBorelSpace Ω] [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πS : 𝒳 → 𝒜 → ℝ} {πA : 𝒜 → 𝒳 → 𝒵 → ℝ}
    {e : 𝒳 → 𝒵 → ℝ} {ej : 𝒜 → 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
    (hY₀_int : Integrable (Y false) P) (hY₁_int : Integrable (Y true) P)
    (hπS : IsSamplingProb P X A S πS) (hπA : IsSampleAreaProb P X Z A S πA)
    (he : IsSamplePropensity P X Z T S e) (hej : IsAreaSamplePropensity P X Z A T S ej)
    (hA1 : IsSamplingIgnorable P X Z A T S Y hX hA)
    (hA2 : IsSampleUnconfounded P X Z T S Y hX hZ)
    (hov : HasAreaCausalOverlap πS πA e)
    (hA4 : IsAreaIgnorable P X Z A T S Y hX hZ) (j : 𝒜) :
    areaATE P A Y j =
      ∫ ω, directIPWScore πS (areaProb P A) ej j
        (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (A ω) (S ω) ∂P := by
  obtain ⟨ε, hε, hε_πS, _, hε_e⟩ := hasAreaCausalOverlap_iff.mp hov
  have hp_pos : 0 < areaProb P A j := areaProb_pos_of_overlap hX hZ hA hS hπS hπA hov j
  have hSA_ne0 : P {ω | S ω = true ∧ A ω = j} ≠ 0 :=
    inter_sampling_area_ne_zero_of_overlap hX hZ hA hS hπS hπA hov j
  have hUnc_j := areaUnconfounded_of_sampleUnconfounded_of_areaIgnorable hX hZ hA hT hS
    hY₀_meas hY₁_meas hA2 hA4 j hSA_ne0
  have hej_eq := areaSamplePropensity_ae_eq_of_areaIgnorable hX hZ hA hT hS
    hY₀_meas hY₁_meas hπS hπA he hej hov hA4 j
  have hej_lb : ∀ᵐ ω ∂(P[|{ω | S ω = true ∧ A ω = j}]),
      ej j (X ω) (Z ω) ∈ Set.Ioo ε (1 - ε) := by
    filter_upwards [hej_eq] with ω hω
    rw [hω]; exact hε_e (X ω) (Z ω)
  exact directIPWScore_expectation_eq_of_areaUnconfounded_ae j hX hZ hA hT hS
    hY₀_meas hY₁_meas hY₀_int hY₁_int hπS hej hA1 hε hε_πS hej_lb hp_pos hUnc_j

/-- Integrability of the cross-area IPW estimating score under `(A2)`–`(A3)`. -/
theorem integrable_crossAreaIPWScore
    [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πS : 𝒳 → 𝒜 → ℝ} {πA : 𝒜 → 𝒳 → 𝒵 → ℝ} {e : 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀_int : Integrable (Y false) P) (hY₁_int : Integrable (Y true) P)
    (hπS : IsSamplingProb P X A S πS) (hπA : IsSampleAreaProb P X Z A S πA)
    (he : IsSamplePropensity P X Z T S e) (hov : HasAreaCausalOverlap πS πA e) (j : 𝒜) :
    Integrable (fun ω ↦ crossAreaIPWScore πS (areaProb P A) πA e j
      (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (S ω)) P := by
  let Q := sampledMeasure P S
  have hS0 : P {ω | S ω = true} ≠ 0 := sampling_measure_ne_zero_of_overlap hX hA hS hπS hov
  have : IsProbabilityMeasure Q := isProbabilityMeasure_sampledMeasure hS0
  obtain ⟨ε, hε, hε_πS, hε_πA, hε_e⟩ := hasAreaCausalOverlap_iff.mp hov
  have hp_pos : 0 < areaProb P A j := areaProb_pos_of_overlap hX hZ hA hS hπS hπA hov j
  have hprop_rew : propensityScore T (sigmaXZ X Z) Q =ᵐ[Q] fun ω ↦ e (X ω) (Z ω) :=
    propensityScore_ae_eq_samplePropensity he
  have hov_Q : ∀ᵐ ω ∂Q, ε ≤ propensityScore T (sigmaXZ X Z) Q ω ∧
      propensityScore T (sigmaXZ X Z) Q ω ≤ 1 - ε := by
    filter_upwards [hprop_rew] with ω hω
    rw [hω]; exact ⟨(hε_e (X ω) (Z ω)).1.le, (hε_e (X ω) (Z ω)).2.le⟩
  have hY₀_Q : Integrable (Y false) Q := by
    dsimp only [Q]; rw [sampledMeasure_def]; exact integrable_cond_of_integrable hY₀_int
  have hY₁_Q : Integrable (Y true) Q := by
    dsimp only [Q]; rw [sampledMeasure_def]; exact integrable_cond_of_integrable hY₁_int
  have hht_prop_int : Integrable (horvitzThompsonContrast T (realizedOutcome T Y)
      (propensityScore T (sigmaXZ X Z) Q)) Q :=
    integrable_horvitzThompsonContrast (sigmaXZ_le hX hZ) hT hY₀_Q hY₁_Q hε hov_Q
  have hht_e_int : Integrable (horvitzThompsonContrast T (realizedOutcome T Y)
      (fun ω ↦ e (X ω) (Z ω))) Q := by
    refine hht_prop_int.congr ?_
    filter_upwards [hprop_rew] with ω hω
    simp [horvitzThompsonContrast_apply, hω]
  let w : Ω → ℝ := fun ω ↦ πA j (X ω) (Z ω) / (πS (X ω) j * areaProb P A j)
  have hw_meas : Measurable[sigmaXZ X Z] w := by
    have hπS_j : Measurable (fun x : 𝒳 ↦ πS x j) :=
      (isSamplingProb_iff.mp hπS).1.comp (measurable_id.prodMk measurable_const)
    exact (measurable_sigmaXZ_comp ((isSampleAreaProb_iff.mp hπA).1 j)).div
      ((measurable_sigmaXZ_comp_X X Z hπS_j).mul measurable_const)
  have hw_bd : ∀ ω, ‖w ω‖ ≤ (ε * areaProb P A j)⁻¹ := fun ω ↦ by
    have hπA_nonneg : 0 ≤ πA j (X ω) (Z ω) := by linarith [(hε_πA j (X ω) (Z ω)).1]
    have hπA_le1 : πA j (X ω) (Z ω) ≤ 1 := by linarith [(hε_πA j (X ω) (Z ω)).2]
    have hden_pos : 0 < πS (X ω) j * areaProb P A j :=
      mul_pos (hε.trans_le (hε_πS j (X ω)).1.le) hp_pos
    have hden_ge : ε * areaProb P A j ≤ πS (X ω) j * areaProb P A j :=
      mul_le_mul_of_nonneg_right (hε_πS j (X ω)).1.le hp_pos.le
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg hπA_nonneg, abs_of_pos hden_pos]
    calc πA j (X ω) (Z ω) / (πS (X ω) j * areaProb P A j)
        ≤ 1 / (πS (X ω) j * areaProb P A j) := div_le_div_of_nonneg_right hπA_le1 hden_pos.le
      _ = (πS (X ω) j * areaProb P A j)⁻¹ := one_div _
      _ ≤ (ε * areaProb P A j)⁻¹ := inv_anti₀ (mul_pos hε hp_pos) hden_ge
  have hprod_Q : Integrable (fun ω ↦ w ω * horvitzThompsonContrast T
      (realizedOutcome T Y) (fun ω' ↦ e (X ω') (Z ω')) ω) Q :=
    hht_e_int.bdd_mul ((hw_meas.mono (sigmaXZ_le hX hZ) le_rfl).aestronglyMeasurable)
      (Eventually.of_forall hw_bd)
  dsimp only [Q] at hprod_Q
  rw [sampledMeasure_def] at hprod_Q
  have hind_P : Integrable ({ω | S ω = true}.indicator (fun ω ↦ w ω * horvitzThompsonContrast T
      (realizedOutcome T Y) (fun ω' ↦ e (X ω') (Z ω')) ω)) P :=
    integrable_indicator_of_integrable_cond (hS (measurableSet_singleton true)) hS0 hprod_Q
  refine hind_P.congr (Eventually.of_forall fun ω ↦ ?_)
  simp only [crossAreaIPWScore_def, w, horvitzThompsonContrast_apply, ← boolInd_eq_indicator,
    ← one_sub_boolInd_eq_indicator]
  by_cases hSω : S ω = true
  · rw [Set.indicator_of_mem (show ω ∈ {ω' | S ω' = true} from hSω), hSω, boolInd_true]; ring
  · simp [hSω]

/-- Cross-area IPW identification (Proposition 1, `prp:id`): under `(A1)`–`(A4)`, `areaATE P A Y j`
equals `∫ ω, crossAreaIPWScore ... ∂P`. -/
theorem crossAreaIPWScore_expectation_eq
    [StandardBorelSpace Ω] [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πS : 𝒳 → 𝒜 → ℝ} {πA : 𝒜 → 𝒳 → 𝒵 → ℝ} {e : 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
    (hY₀_int : Integrable (Y false) P) (hY₁_int : Integrable (Y true) P)
    (hπS : IsSamplingProb P X A S πS) (hπA : IsSampleAreaProb P X Z A S πA)
    (he : IsSamplePropensity P X Z T S e)
    (hA1 : IsSamplingIgnorable P X Z A T S Y hX hA)
    (hA2 : IsSampleUnconfounded P X Z T S Y hX hZ)
    (hov : HasAreaCausalOverlap πS πA e)
    (hA4 : IsAreaIgnorable P X Z A T S Y hX hZ) (j : 𝒜) :
    areaATE P A Y j =
      ∫ ω, crossAreaIPWScore πS (areaProb P A) πA e j
        (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (S ω) ∂P := by
  let Q := sampledMeasure P S
  have hS0 : P {ω | S ω = true} ≠ 0 := sampling_measure_ne_zero_of_overlap hX hA hS hπS hov
  have : IsProbabilityMeasure Q := isProbabilityMeasure_sampledMeasure hS0
  obtain ⟨ε, hε, hε_πS, hε_πA, hε_e⟩ := hasAreaCausalOverlap_iff.mp hov
  have hp_pos : 0 < areaProb P A j := areaProb_pos_of_overlap hX hZ hA hS hπS hπA hov j
  rw [areaATE_eq_sampled_piA_mul_diff hX hZ hA hT hS hY₀_meas hY₁_meas
    hY₀_int hY₁_int hπS hπA hA1 hov hA4 j]
  let w : Ω → ℝ := fun ω ↦ πA j (X ω) (Z ω) / (πS (X ω) j * areaProb P A j)
  have hrew_score : (fun ω ↦ crossAreaIPWScore πS (areaProb P A) πA e j
      (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (S ω)) =
      fun ω ↦ boolInd (S ω) * (w ω * horvitzThompsonContrast T (realizedOutcome T Y)
        (fun ω' ↦ e (X ω') (Z ω')) ω) := by
    ext ω
    simp only [crossAreaIPWScore_def, w, horvitzThompsonContrast_apply,
      ← boolInd_eq_indicator, ← one_sub_boolInd_eq_indicator]
    ring
  rw [hrew_score, integral_boolInd_mul_eq hS hS0]
  congr 1
  have hprop_rew : propensityScore T (sigmaXZ X Z) Q =ᵐ[Q] fun ω ↦ e (X ω) (Z ω) :=
    propensityScore_ae_eq_samplePropensity he
  have hov_Q : ∀ᵐ ω ∂Q, ε ≤ propensityScore T (sigmaXZ X Z) Q ω ∧
      propensityScore T (sigmaXZ X Z) Q ω ≤ 1 - ε := by
    filter_upwards [hprop_rew] with ω hω
    rw [hω]; exact ⟨(hε_e (X ω) (Z ω)).1.le, (hε_e (X ω) (Z ω)).2.le⟩
  have hY₀_Q : Integrable (Y false) Q := by
    dsimp only [Q]; rw [sampledMeasure_def]; exact integrable_cond_of_integrable hY₀_int
  have hY₁_Q : Integrable (Y true) Q := by
    dsimp only [Q]; rw [sampledMeasure_def]; exact integrable_cond_of_integrable hY₁_int
  have hht_prop_int : Integrable (horvitzThompsonContrast T (realizedOutcome T Y)
      (propensityScore T (sigmaXZ X Z) Q)) Q :=
    integrable_horvitzThompsonContrast (sigmaXZ_le hX hZ) hT hY₀_Q hY₁_Q hε hov_Q
  have hw_sm : StronglyMeasurable[sigmaXZ X Z] w := by
    have hπS_j : Measurable (fun x : 𝒳 ↦ πS x j) :=
      (isSamplingProb_iff.mp hπS).1.comp (measurable_id.prodMk measurable_const)
    exact ((stronglyMeasurable_sigmaXZ_comp ((isSampleAreaProb_iff.mp hπA).1 j)).div
      ((stronglyMeasurable_sigmaXZ_comp_X X Z hπS_j).mul stronglyMeasurable_const))
  have hw_bd : ∀ ω, ‖w ω‖ ≤ (ε * areaProb P A j)⁻¹ := fun ω ↦ by
    have hπA_nonneg : 0 ≤ πA j (X ω) (Z ω) := by linarith [(hε_πA j (X ω) (Z ω)).1]
    have hπA_le1 : πA j (X ω) (Z ω) ≤ 1 := by linarith [(hε_πA j (X ω) (Z ω)).2]
    have hden_pos : 0 < πS (X ω) j * areaProb P A j :=
      mul_pos (hε.trans_le (hε_πS j (X ω)).1.le) hp_pos
    have hden_ge : ε * areaProb P A j ≤ πS (X ω) j * areaProb P A j :=
      mul_le_mul_of_nonneg_right (hε_πS j (X ω)).1.le hp_pos.le
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg hπA_nonneg, abs_of_pos hden_pos]
    calc πA j (X ω) (Z ω) / (πS (X ω) j * areaProb P A j)
        ≤ 1 / (πS (X ω) j * areaProb P A j) := div_le_div_of_nonneg_right hπA_le1 hden_pos.le
      _ = (πS (X ω) j * areaProb P A j)⁻¹ := one_div _
      _ ≤ (ε * areaProb P A j)⁻¹ := inv_anti₀ (mul_pos hε hp_pos) hden_ge
  have hw_aesm : AEStronglyMeasurable w Q := (hw_sm.mono (sigmaXZ_le hX hZ)).aestronglyMeasurable
  have hdiff_Q : Integrable (fun ω ↦ Y true ω - Y false ω) Q := hY₁_Q.sub hY₀_Q
  have hw_diff_int : Integrable (fun ω ↦ w ω * (Y true ω - Y false ω)) Q :=
    hdiff_Q.bdd_mul hw_aesm (Eventually.of_forall hw_bd)
  have hw_ht_int : Integrable (fun ω ↦ w ω * horvitzThompsonContrast T
      (realizedOutcome T Y) (propensityScore T (sigmaXZ X Z) Q) ω) Q :=
    hht_prop_int.bdd_mul hw_aesm (Eventually.of_forall hw_bd)
  have hht_ce := condExp_horvitzThompsonContrast_ae_eq (sigmaXZ_le hX hZ) hT
    hY₀_meas hY₁_meas hY₀_Q hY₁_Q (isSampleUnconfounded_iff.mp hA2) hε hov_Q
  have hL_pull := condExp_mul_of_stronglyMeasurable_left hw_sm hw_diff_int hdiff_Q
  have hR_pull := condExp_mul_of_stronglyMeasurable_left hw_sm hw_ht_int hht_prop_int
  have hcong_e : ∫ ω, w ω * horvitzThompsonContrast T (realizedOutcome T Y)
      (fun ω' ↦ e (X ω') (Z ω')) ω ∂Q =
      ∫ ω, w ω * horvitzThompsonContrast T (realizedOutcome T Y)
        (propensityScore T (sigmaXZ X Z) Q) ω ∂Q := by
    refine integral_congr_ae ?_
    filter_upwards [hprop_rew] with ω hω
    simp [horvitzThompsonContrast_apply, hω]
  rw [hcong_e, ← integral_condExp (sigmaXZ_le hX hZ) (f := fun ω ↦ w ω * (Y true ω - Y false ω)),
    ← integral_condExp (sigmaXZ_le hX hZ) (f := fun ω ↦ w ω * horvitzThompsonContrast T
      (realizedOutcome T Y) (propensityScore T (sigmaXZ X Z) Q) ω)]
  refine integral_congr_ae ?_
  filter_upwards [hL_pull, hR_pull, hht_ce] with ω hLω hRω hceω
  rw [condAvgTreatmentEffect_def] at hceω
  have hLω' : Q[fun ω' ↦ w ω' * (Y true ω' - Y false ω') | sigmaXZ X Z] ω =
      w ω * Q[fun ω' ↦ Y true ω' - Y false ω' | sigmaXZ X Z] ω := hLω
  have hRω' : Q[fun ω' ↦ w ω' * horvitzThompsonContrast T (realizedOutcome T Y)
      (propensityScore T (sigmaXZ X Z) Q) ω' | sigmaXZ X Z] ω =
      w ω * Q[horvitzThompsonContrast T (realizedOutcome T Y)
        (propensityScore T (sigmaXZ X Z) Q) | sigmaXZ X Z] ω := hRω
  rw [hLω', hRω', hceω]

/-- Integrability of the direct within-area component of Corollary 1 (`cor:aif`). -/
theorem integrable_crossAreaIPWDirectPart
    [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πS : 𝒳 → 𝒜 → ℝ} {πA : 𝒜 → 𝒳 → 𝒵 → ℝ} {e : 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀_int : Integrable (Y false) P) (hY₁_int : Integrable (Y true) P)
    (hπS : IsSamplingProb P X A S πS) (hπA : IsSampleAreaProb P X Z A S πA)
    (he : IsSamplePropensity P X Z T S e) (hov : HasAreaCausalOverlap πS πA e) (j : 𝒜) :
    Integrable (fun ω ↦ crossAreaIPWDirectPart πS (areaProb P A) πA e j
      (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (A ω) (S ω)) P := by
  have hbase := integrable_crossAreaIPWScore hX hZ hA hT hS hY₀_int hY₁_int hπS hπA he hov j
  have hmul : (fun ω ↦ crossAreaIPWDirectPart πS (areaProb P A) πA e j
      (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (A ω) (S ω)) =
      fun ω ↦ areaInd j (A ω) * crossAreaIPWScore πS (areaProb P A) πA e j
        (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (S ω) := by
    ext ω; simp only [crossAreaIPWDirectPart_def, crossAreaIPWScore_def]; ring
  rw [hmul]
  exact hbase.bdd_mul (measurable_areaInd_comp hA j).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ norm_areaInd_le_one j (A ω))

/-- Integrability of the pooled cross-area component of Corollary 1 (`cor:aif`). -/
theorem integrable_crossAreaIPWPooledPart
    [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πS : 𝒳 → 𝒜 → ℝ} {πA : 𝒜 → 𝒳 → 𝒵 → ℝ} {e : 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀_int : Integrable (Y false) P) (hY₁_int : Integrable (Y true) P)
    (hπS : IsSamplingProb P X A S πS) (hπA : IsSampleAreaProb P X Z A S πA)
    (he : IsSamplePropensity P X Z T S e) (hov : HasAreaCausalOverlap πS πA e) (j : 𝒜) :
    Integrable (fun ω ↦ crossAreaIPWPooledPart πS (areaProb P A) πA e j
      (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (A ω) (S ω)) P := by
  have hbase := integrable_crossAreaIPWScore hX hZ hA hT hS hY₀_int hY₁_int hπS hπA he hov j
  have hmul : (fun ω ↦ crossAreaIPWPooledPart πS (areaProb P A) πA e j
      (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (A ω) (S ω)) =
      fun ω ↦ (1 - areaInd j (A ω)) * crossAreaIPWScore πS (areaProb P A) πA e j
        (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (S ω) := by
    ext ω; simp only [crossAreaIPWPooledPart_def, crossAreaIPWScore_def]; ring
  rw [hmul]
  refine hbase.bdd_mul (c := (1 : ℝ))
    (measurable_const.sub (measurable_areaInd_comp hA j)).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [areaInd_nonneg j (A ω), areaInd_le_one j (A ω)]

/-- Within-area and pooled decomposition of `areaATE P A Y j` (Corollary 1, `cor:aif`). -/
theorem crossAreaIPWScore_direct_add_pooled_expectation_eq
    [StandardBorelSpace Ω] [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πS : 𝒳 → 𝒜 → ℝ} {πA : 𝒜 → 𝒳 → 𝒵 → ℝ} {e : 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
    (hY₀_int : Integrable (Y false) P) (hY₁_int : Integrable (Y true) P)
    (hπS : IsSamplingProb P X A S πS) (hπA : IsSampleAreaProb P X Z A S πA)
    (he : IsSamplePropensity P X Z T S e)
    (hA1 : IsSamplingIgnorable P X Z A T S Y hX hA)
    (hA2 : IsSampleUnconfounded P X Z T S Y hX hZ)
    (hov : HasAreaCausalOverlap πS πA e)
    (hA4 : IsAreaIgnorable P X Z A T S Y hX hZ) (j : 𝒜) :
    areaATE P A Y j =
      (∫ ω, crossAreaIPWDirectPart πS (areaProb P A) πA e j
          (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (A ω) (S ω) ∂P) +
        (∫ ω, crossAreaIPWPooledPart πS (areaProb P A) πA e j
          (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (A ω) (S ω) ∂P) := by
  have h1 := integrable_crossAreaIPWDirectPart hX hZ hA hT hS hY₀_int hY₁_int hπS hπA he hov j
  have h2 := integrable_crossAreaIPWPooledPart hX hZ hA hT hS hY₀_int hY₁_int hπS hπA he hov j
  rw [← integral_add h1 h2, crossAreaIPWScore_expectation_eq hX hZ hA hT hS hY₀_meas hY₁_meas
    hY₀_int hY₁_int hπS hπA he hA1 hA2 hov hA4 j]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  exact crossAreaIPWScore_eq_direct_add_pooled πS (areaProb P A) πA e j
    (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (A ω) (S ω)

end IPWIdentification

end

end Papers.arxiv_2605_03285
