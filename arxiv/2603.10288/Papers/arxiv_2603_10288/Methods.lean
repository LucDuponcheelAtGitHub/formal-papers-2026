module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Oliveira Cavalcante, Alexandre
   Galvão Patriota, "Version-Robust Methods for Identifying Minimal Sufficient Statistics",
   arXiv:2603.10288, https://arxiv.org/abs/2603.10288. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_10288.Preliminaries

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Version-Robust Criteria for Identifying Minimal Sufficient Statistics

This module formalizes Lemma 4.1 (`lemma_4_1`), Corollary 4.2 (`cor_4_2`), Method 3.1
(`meth_3_1`), Lemma 4.2 (`lemma_4_2`), Sato's Method 3.2 (`meth_3_2`), and the Exponential-Family
Method 3.3 (`meth_3_3`) of *Version-Robust Methods for Identifying Minimal Sufficient Statistics*
(`arXiv:2603.10288`).

## Main declarations

- **Lemma 4.1 (`lemma_4_1`) & Corollary 4.2 (`cor_4_2`)**: Sufficiency of a measurable statistic
  `T : X → Y` into a separable measurable space when `T x = T y` implies `y ∈ propLocus f x Θ₀`
  for a nonempty countable `initTop P`-dense (or `tvTopology P`-dense) subset `Θ₀ ⊆ Θ`.
- **Method 3.1 (`meth_3_1`)**: Version-robust minimal sufficiency criterion: a sufficient statistic
  `T` is minimal sufficient whenever `y ∈ propLocus f x Θ₀ → T x = T y` for some nonempty countable
  subset `Θ₀ ⊆ Θ`.
- **Lemma 4.2 (`lemma_4_2`) & Sato's Method 3.2 (`meth_3_2`)**: Total-variation density from
  `μ`-a.e. density limits (Scheffé's lemma) and minimal sufficiency via full-parameter
  proportionality `T x = T y ↔ y ∈ propLocusUniv f x` under canonical limit versions.
- **Method 3.3 (`meth_3_3`)**: Minimal sufficiency of the canonical statistic `T : X → Fin k → ℝ`
  in an exponential family when `1, η₁, …, ηₖ` are affinely independent on `Θ`.

## Source correspondence

Source file: `Cavalcante-Patriota.tex` (`arXiv:2603.10288v2`).

- Method 3.1 (`\label{meth:3.1}`): `meth_3_1`.
- Method 3.2 (`\label{meth:3.2}`): `meth_3_2`.
- Method 3.3 (`\label{meth:3.3}`): `meth_3_3`.
- Lemma 4.1 (`\label{lemma:4.1}`): `lemma_4_1`.
- Corollary 4.2 (`\label{cor:4.2}`): `cor_4_2`.
- Lemma 4.2 (`\label{lemma:4.2}`): `lemma_4_2`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal BigOperators

namespace Papers.arxiv_2603_10288

section CountableMixtureDensity

private noncomputable def dyadicWeight (n : ℕ) : ℝ :=
  (2⁻¹ : ℝ) ^ (n + 1)

private lemma dyadicWeight_pos (n : ℕ) : 0 < dyadicWeight n := by
  dsimp [dyadicWeight]
  positivity

private lemma hasSum_dyadicWeight : HasSum dyadicWeight 1 := by
  have hgeom : HasSum (fun n : ℕ ↦ ((1 / 2 : ℝ) ^ n)) 2 := hasSum_geometric_two
  have hmul : HasSum (fun n : ℕ ↦ (2⁻¹ : ℝ) * ((1 / 2 : ℝ) ^ n)) 1 := by
    simpa using hgeom.mul_left (2⁻¹ : ℝ)
  refine hmul.congr fun s ↦ ?_
  congr 1; ext b
  dsimp only [dyadicWeight]
  rw [pow_succ', one_div]

private lemma comap_pi_eq_iSup {X : Type*} (g : ℕ → X → ℝ) :
    (inferInstance : MeasurableSpace (ℕ → ℝ)).comap (fun x n ↦ g n x) =
      ⨆ n : ℕ, (inferInstance : MeasurableSpace ℝ).comap (g n) := by
  rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
  congr 1; ext n
  rw [MeasurableSpace.comap_comp]

/-- Construct explicit `Pmix`-densities for each `P (θs n)` from `μ`-densities `f (θs n)` with
arbitrary nonnegative measurable fallback values `d n` on `{F = 0 ∨ F = ∞}`. -/
private lemma isDensity_weightedMixture_of_isDensity {X Θ : Type*} {m₀ : MeasurableSpace X}
    (P : Θ → Measure[m₀] X) [∀ θ, IsProbabilityMeasure (P θ)]
    (μ : Measure[m₀] X) {f : Θ → X → ℝ} (hf : ∀ θ : Θ, IsDensity (P θ) μ (f θ))
    (θs : ℕ → Θ) {d : ℕ → X → ℝ} (hd_meas : ∀ n, Measurable[m₀] (d n))
    (hd_nn : ∀ n x, 0 ≤ d n x) :
    let Pmix : Measure[m₀] X := weightedMixture P dyadicWeight θs
    let F : X → ℝ≥0∞ := fun x ↦ ∑' n : ℕ, ENNReal.ofReal (dyadicWeight n * f (θs n) x)
    ∀ n : ℕ,
      IsDensity (P (θs n)) Pmix
        (fun x ↦ if F x = 0 ∨ F x = ∞ then d n x else f (θs n) x / (F x).toReal) := by
  intro Pmix F
  let _ : MeasurableSpace X := m₀
  have _ : IsProbabilityMeasure Pmix :=
    isProbabilityMeasure_weightedMixture P dyadicWeight_pos hasSum_dyadicWeight θs
  have hF_meas : Measurable[m₀] F :=
    Measurable.tsum fun n ↦ (measurable_const.mul (hf (θs n)).measurable).ennreal_ofReal
  have hPmix_wd : Pmix = μ.withDensity F := by
    ext E hE
    rw [weightedMixture_apply, withDensity_apply _ hE]
    have h_l : ∫⁻ x in E, F x ∂μ =
        ∑' n : ℕ, ∫⁻ x in E, ENNReal.ofReal (dyadicWeight n * f (θs n) x) ∂μ :=
      lintegral_tsum fun n ↦
        (measurable_const.mul (hf (θs n)).measurable).ennreal_ofReal.aemeasurable.restrict
    rw [h_l]
    congr 1; ext n
    have h_pt : ∀ x, ENNReal.ofReal (dyadicWeight n * f (θs n) x) =
        ENNReal.ofReal (dyadicWeight n) * ENNReal.ofReal (f (θs n) x) := fun x ↦
      ENNReal.ofReal_mul (dyadicWeight_pos n).le
    simp_rw [h_pt]
    rw [lintegral_const_mul _ (hf (θs n)).measurable.ennreal_ofReal,
      ← withDensity_apply _ hE, ← (hf (θs n)).withDensity_eq]
  have hF_zero_null : Pmix {x : X | F x = 0} = 0 := by
    have hm0 : MeasurableSet[m₀] {x : X | F x = 0} := hF_meas (measurableSet_singleton 0)
    rw [hPmix_wd, withDensity_apply _ hm0, lintegral_eq_zero_iff hF_meas]
    rw [EventuallyEq, ae_restrict_iff' hm0]
    exact Eventually.of_forall fun x hx ↦ Set.mem_ofPred_eq.mp hx
  have hμ_F_top : μ {x : X | F x = ∞} = 0 := by
    have hm0 : MeasurableSet[m₀] {x : X | F x = ∞} := hF_meas (measurableSet_singleton ∞)
    have hfin : ∫⁻ x in {x : X | F x = ∞}, F x ∂μ ≠ ∞ := by
      rw [← withDensity_apply _ hm0, ← hPmix_wd]
      exact measure_ne_top Pmix _
    have h_sub : ∫⁻ x in {x : X | F x = ∞}, F x ∂μ = ∞ * μ {x : X | F x = ∞} := by
      have h_ind : ∀ x ∈ {x : X | F x = ∞}, F x = ∞ := fun _ hx ↦ Set.mem_ofPred_eq.mp hx
      rw [setLIntegral_congr_fun hm0 h_ind, lintegral_const, Measure.restrict_apply_univ]
    rw [h_sub] at hfin
    by_contra hne
    exact hfin (ENNReal.top_mul hne)
  have hF_top_null : Pmix {x : X | F x = ∞} = 0 := by
    have hm0 : MeasurableSet[m₀] {x : X | F x = ∞} := hF_meas (measurableSet_singleton ∞)
    rw [hPmix_wd, withDensity_apply _ hm0, setLIntegral_measure_zero _ _ hμ_F_top]
  have hae_F_ne_top : ∀ᵐ x ∂μ, F x ≠ ∞ := by
    rw [ae_iff]
    simpa using hμ_F_top
  have hbad_meas : MeasurableSet[m₀] {x : X | F x = 0 ∨ F x = ∞} :=
    (hF_meas (measurableSet_singleton 0)).union (hF_meas (measurableSet_singleton ∞))
  have hPmix_bad : Pmix {x : X | F x = 0 ∨ F x = ∞} = 0 :=
    measure_union_null hF_zero_null hF_top_null
  intro n
  let g : X → ℝ := fun x ↦ if F x = 0 ∨ F x = ∞ then d n x else f (θs n) x / (F x).toReal
  have hg_meas : Measurable[m₀] g :=
    Measurable.piecewise hbad_meas (hd_meas n)
      ((hf (θs n)).measurable.div hF_meas.ennreal_toReal)
  have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ by
    dsimp only [g]
    split_ifs
    · exact hd_nn n x
    · exact div_nonneg ((hf (θs n)).nonneg x) ENNReal.toReal_nonneg
  refine ⟨hg_meas, hg_nn, ?_⟩
  have hPn_bad : P (θs n) {x : X | F x = 0 ∨ F x = ∞} = 0 := by
    have hle : ENNReal.ofReal (dyadicWeight n) * P (θs n) {x : X | F x = 0 ∨ F x = ∞} ≤
        Pmix {x : X | F x = 0 ∨ F x = ∞} := by
      rw [weightedMixture_apply]
      exact le_tsum
        (fun k ↦ ENNReal.ofReal (dyadicWeight k) * P (θs k) {x : X | F x = 0 ∨ F x = ∞}) n
    rw [hPmix_bad, nonpos_iff_eq_zero, mul_eq_zero] at hle
    exact hle.resolve_left (ENNReal.ofReal_pos.mpr (dyadicWeight_pos n)).ne'
  rw [(hf (θs n)).withDensity_eq, withDensity_apply _ hbad_meas,
    lintegral_eq_zero_iff (hf (θs n)).measurable.ennreal_ofReal] at hPn_bad
  have h_ae_bad : ∀ᵐ x ∂μ, F x = 0 ∨ F x = ∞ → ENNReal.ofReal (f (θs n) x) = 0 := by
    have h1 : ∀ᵐ x ∂μ.restrict {x : X | F x = 0 ∨ F x = ∞},
        ENNReal.ofReal (f (θs n) x) = 0 := hPn_bad
    rwa [ae_restrict_iff' hbad_meas] at h1
  ext E hE
  rw [(hf (θs n)).withDensity_eq, withDensity_apply _ hE, withDensity_apply _ hE, hPmix_wd,
    setLIntegral_withDensity_eq_setLIntegral_mul μ hF_meas hg_meas.ennreal_ofReal hE]
  refine setLIntegral_congr_fun_ae hE ?_
  filter_upwards [h_ae_bad, hae_F_ne_top] with x hx hFtop' _
  dsimp only [Pi.mul_apply, g]
  split_ifs with hbad
  · have hF0 : F x = 0 := hbad.resolve_right hFtop'
    rw [hx hbad, hF0, zero_mul]
  · push Not at hbad
    obtain ⟨hF0, hFtop⟩ := hbad
    rw [ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos hF0 hFtop), ENNReal.ofReal_toReal hFtop,
      ENNReal.mul_div_cancel hF0 hFtop]

end CountableMixtureDensity

/-! ### Lemma 4.1, Corollary 4.2, and Method 3.1 -/

section Lemma41AndMethod31

/-- **Lemma 4.1 (`lemma:4.1`)**: Let `P : Θ → Measure[m₀] X` be a statistical model dominated by a
`σ`-finite measure `μ` with densities `f θ`, where `X` is an analytic Borel space and `Y` is a
separable measurable space. If `Θ₀ ⊆ Θ` is nonempty, countable, and dense in `(Θ, initTop P)`,
and `T : X → Y` is measurable with `T x = T y → y ∈ propLocus f x Θ₀`, then `T` is sufficient
for `P`. -/
theorem lemma_4_1 {X Y Θ : Type*} {m₀ : MeasurableSpace X} (P : Θ → Measure[m₀] X)
    [∀ θ, IsProbabilityMeasure (P θ)] (μ : Measure[m₀] X) [SigmaFinite μ]
    [AnalyticBorelSpace X] [mY : MeasurableSpace Y] [SeparableMeasurableSpace Y]
    {T : X → Y} (hT : Measurable T) {f : Θ → X → ℝ} (hf : ∀ θ : Θ, IsDensity (P θ) μ (f θ))
    {Θ₀ : Set Θ} (hΘ₀_ne : Θ₀.Nonempty) (hΘ₀_cnt : Θ₀.Countable)
    (hΘ₀_dense : @Dense Θ (initTop P) Θ₀)
    (hprop : ∀ x y : X, T x = T y → y ∈ propLocus f x Θ₀) :
    IsSufficientStat P T := by
  let _ : MeasurableSpace X := m₀
  have hΘ : Nonempty Θ := ⟨hΘ₀_ne.some⟩
  have hdom : ∀ θ : Θ, P θ ≪ μ := fun θ ↦ (hf θ).absolutelyContinuous
  obtain ⟨θs, hθs_range⟩ := hΘ₀_cnt.exists_eq_range hΘ₀_ne
  have hdense_range : @Dense Θ (initTop P) (Set.range θs) := by
    rwa [← hθs_range]
  let Pmix : Measure[m₀] X := weightedMixture P dyadicWeight θs
  let F : X → ℝ≥0∞ := fun x ↦ ∑' n : ℕ, ENNReal.ofReal (dyadicWeight n * f (θs n) x)
  let g : ℕ → X → ℝ := fun n x ↦
    if F x = 0 ∨ F x = ∞ then 0 else f (θs n) x / (F x).toReal
  have hg_dens : ∀ n : ℕ, IsDensity (P (θs n)) Pmix (g n) :=
    isDensity_weightedMixture_of_isDensity P μ hf θs
      (fun _ ↦ measurable_const) (fun _ _ ↦ le_rfl)
  let S : X → (ℕ → ℝ) := fun x n ↦ g n x
  have hS_meas : Measurable S := measurable_pi_iff.mpr fun n ↦ (hg_dens n).measurable
  have hmA_min : IsMinimalSufficientSigma P
      ((inferInstance : MeasurableSpace (ℕ → ℝ)).comap S) := by
    rw [comap_pi_eq_iSup]
    exact (prop_4_7_ii P hdense_range dyadicWeight_pos hasSum_dyadicWeight hg_dens).2
  have hfib : ∀ x y : X, T x = T y → S x = S y := by
    intro x y hTxy
    obtain ⟨hxy, hhxy_pos, heq₀⟩ := hprop x y hTxy
    have heq_n : ∀ n : ℕ, f (θs n) y = f (θs n) x * hxy := fun n ↦
      heq₀ (θs n) (hθs_range ▸ Set.mem_range_self n)
    have hFy : F y = F x * ENNReal.ofReal hxy := by
      dsimp only [F]
      rw [← ENNReal.tsum_mul_right]
      congr 1; ext n
      rw [heq_n n, ← mul_assoc,
        ENNReal.ofReal_mul (mul_nonneg (dyadicWeight_pos n).le ((hf (θs n)).nonneg x))]
    have hbad_iff : (F y = 0 ∨ F y = ∞) ↔ (F x = 0 ∨ F x = ∞) := by
      rw [hFy, mul_eq_zero, ENNReal.mul_eq_top]
      have h1 : ENNReal.ofReal hxy ≠ 0 := (ENNReal.ofReal_pos.mpr hhxy_pos).ne'
      have h2 : ENNReal.ofReal hxy ≠ ∞ := ENNReal.ofReal_ne_top
      tauto
    ext n
    dsimp only [S, g]
    by_cases hbad : F x = 0 ∨ F x = ∞
    · have hbad' : F y = 0 ∨ F y = ∞ := hbad_iff.mpr hbad
      simp only [hbad, hbad', ↓reduceIte]
    · have hbad' : ¬(F y = 0 ∨ F y = ∞) := fun h ↦ hbad (hbad_iff.mp h)
      simp only [hbad, hbad', ↓reduceIte]
      rw [hFy, ENNReal.toReal_mul, ENNReal.toReal_ofReal hhxy_pos.le, heq_n n,
        mul_div_mul_right _ _ hhxy_pos.ne']
  have hcomap_le : (inferInstance : MeasurableSpace (ℕ → ℝ)).comap S ≤ mY.comap T :=
    prop_4_8 hT hS_meas hfib
  have hT_sigma : IsSufficientSigma P (mY.comap T) :=
    isSufficientSigma_mono_of_dominated _ _ P μ hΘ hdom hmA_min.1 hcomap_le hT.comap_le
  exact (isSufficientStat_iff_isSufficientSigma_comap P T).mpr ⟨hT, hT_sigma⟩

/-- **Corollary 4.2 (`cor:4.2`)**: The conclusion of Lemma 4.1 holds when `Θ₀` is nonempty,
countable, and dense with respect to the total-variation topology `tvTopology P`. -/
theorem cor_4_2 {X Y Θ : Type*} {m₀ : MeasurableSpace X} (P : Θ → Measure[m₀] X)
    [∀ θ, IsProbabilityMeasure (P θ)] (μ : Measure[m₀] X) [SigmaFinite μ]
    [AnalyticBorelSpace X] [mY : MeasurableSpace Y] [SeparableMeasurableSpace Y]
    {T : X → Y} (hT : Measurable T) {f : Θ → X → ℝ} (hf : ∀ θ : Θ, IsDensity (P θ) μ (f θ))
    {Θ₀ : Set Θ} (hΘ₀_ne : Θ₀.Nonempty) (hΘ₀_cnt : Θ₀.Countable)
    (hΘ₀_dense : @Dense Θ (tvTopology P) Θ₀)
    (hprop : ∀ x y : X, T x = T y → y ∈ propLocus f x Θ₀) :
    IsSufficientStat P T :=
  lemma_4_1 P μ hT hf hΘ₀_ne hΘ₀_cnt (cor_4_1 P hΘ₀_dense) hprop

/-- **Method 3.1 (`meth:3.1`)**: Let `P : Θ → Measure[m₀] X` be a dominated statistical model on
an analytic Borel space `X` with `μ`-densities `f θ`, and let `T : X → Y` be a sufficient
statistic into a separable measurable space `Y`. If there exists a nonempty countable subset
`Θ₀ ⊆ Θ` such that `y ∈ propLocus f x Θ₀ → T x = T y` for all `x, y : X`, then `T` is minimal
sufficient for `P`. -/
theorem meth_3_1 {X Y Θ : Type*} {m₀ : MeasurableSpace X} (P : Θ → Measure[m₀] X)
    [∀ θ, IsProbabilityMeasure (P θ)] (μ : Measure[m₀] X) [SigmaFinite μ]
    [AnalyticBorelSpace X] [mY : MeasurableSpace Y] [SeparableMeasurableSpace Y]
    {T : X → Y} (hT : IsSufficientStat P T) {f : Θ → X → ℝ} (hf : ∀ θ : Θ, IsDensity (P θ) μ (f θ))
    {Θ₀ : Set Θ} (hΘ₀_ne : Θ₀.Nonempty) (hΘ₀_cnt : Θ₀.Countable)
    (hprop : ∀ x y : X, y ∈ propLocus f x Θ₀ → T x = T y) :
    IsMinimalSufficientStat P T := by
  let _ : MeasurableSpace X := m₀
  have hΘ : Nonempty Θ := ⟨hΘ₀_ne.some⟩
  have hdom : ∀ θ : Θ, P θ ≪ μ := fun θ ↦ (hf θ).absolutelyContinuous
  obtain ⟨Θ₁, _, hΘ₁_cnt, heq₁⟩ := exists_nonempty_countable_subset_familyEquiv P μ hΘ hdom
  let Θ₂ : Set Θ := Θ₀ ∪ Θ₁
  have hΘ₂_ne : Θ₂.Nonempty := hΘ₀_ne.mono Set.subset_union_left
  have hΘ₂_cnt : Θ₂.Countable := hΘ₀_cnt.union hΘ₁_cnt
  let Θ₂_bar : Set Θ := @closure Θ (tvTopology P) Θ₂
  let Q : Θ₂_bar → Measure[m₀] X := fun θ ↦ P θ.1
  have heq_bar : FamilyEquiv P Q := by
    constructor
    · intro E hE hQ
      refine heq₁.1 E hE fun θ₁ ↦ ?_
      have hmem : θ₁.1 ∈ Θ₂_bar :=
        @subset_closure Θ (tvTopology P) Θ₂ _ (Or.inr θ₁.2)
      exact hQ ⟨θ₁.1, hmem⟩
    · intro E hE hP θ
      exact hP θ.1
  let Θ₂_sub : Set Θ₂_bar := {θ : Θ₂_bar | θ.1 ∈ Θ₂}
  have hΘ₂_sub_dense_tv : @Dense Θ₂_bar (tvTopology Q) Θ₂_sub := by
    rw [@dense_iff_inter_open Θ₂_bar (tvTopology Q)]
    rintro U hU ⟨θ₀, hθ₀U⟩
    rw [isOpen_tvTopology_iff Q] at hU
    obtain ⟨ε, hε, hball⟩ := hU θ₀ hθ₀U
    have hθ₀_cl : θ₀.1 ∈ @closure Θ (tvTopology P) Θ₂ := θ₀.2
    rw [@mem_closure_iff Θ (tvTopology P)] at hθ₀_cl
    have hopen_P : @IsOpen Θ (tvTopology P) {ϑ : Θ | tvDistModel P θ₀.1 ϑ < ε} := by
      rw [isOpen_tvTopology_iff P]
      intro ϑ hϑ
      rw [Set.mem_ofPred_eq] at hϑ
      have hrem : 0 < ε - tvDistModel P θ₀.1 ϑ := sub_pos.mpr hϑ
      refine ⟨ε - tvDistModel P θ₀.1 ϑ, hrem, fun ϑ' hlt ↦ ?_⟩
      rw [Set.mem_ofPred_eq]
      have htri := tvDistModel_triangle P θ₀.1 ϑ ϑ'
      linarith
    obtain ⟨ϑ, hϑ_ball, hϑ_mem⟩ :=
      hθ₀_cl {ϑ : Θ | tvDistModel P θ₀.1 ϑ < ε} hopen_P (by simp [hε])
    have hϑ_bar : ϑ ∈ Θ₂_bar := @subset_closure Θ (tvTopology P) Θ₂ _ hϑ_mem
    refine ⟨⟨ϑ, hϑ_bar⟩, ⟨hball ⟨ϑ, hϑ_bar⟩ hϑ_ball, Set.mem_ofPred_eq.mpr hϑ_mem⟩⟩
  have hΘ₂_sub_dense : @Dense Θ₂_bar (initTop Q) Θ₂_sub := cor_4_1 Q hΘ₂_sub_dense_tv
  have hΘ₂_sub_ne : Θ₂_sub.Nonempty := by
    obtain ⟨ϑ, hϑ⟩ := hΘ₂_ne
    exact ⟨⟨ϑ, @subset_closure Θ (tvTopology P) Θ₂ _ hϑ⟩, Set.mem_ofPred_eq.mpr hϑ⟩
  have hΘ₂_sub_cnt : Θ₂_sub.Countable := hΘ₂_cnt.preimage Subtype.val_injective
  obtain ⟨θs_sub, hθs_sub_range⟩ := hΘ₂_sub_cnt.exists_eq_range hΘ₂_sub_ne
  have hdense_sub_range : @Dense Θ₂_bar (initTop Q) (Set.range θs_sub) := by
    rwa [← hθs_sub_range]
  let θs : ℕ → Θ := fun n ↦ (θs_sub n).1
  have hΘ₀_sub_range : Θ₀ ⊆ Set.range θs := by
    intro ϑ hϑ
    have hϑ₂ : ϑ ∈ Θ₂ := Or.inl hϑ
    have hmem : (⟨ϑ, @subset_closure Θ (tvTopology P) Θ₂ _ hϑ₂⟩ : Θ₂_bar) ∈ Θ₂_sub :=
      Set.mem_ofPred_eq.mpr hϑ₂
    rw [hθs_sub_range] at hmem
    obtain ⟨n, hn⟩ := hmem
    exact ⟨n, congrArg Subtype.val hn⟩
  let Pmix : Measure[m₀] X := weightedMixture Q dyadicWeight θs_sub
  have _ : IsProbabilityMeasure Pmix :=
    isProbabilityMeasure_weightedMixture Q dyadicWeight_pos hasSum_dyadicWeight θs_sub
  let F : X → ℝ≥0∞ := fun x ↦ ∑' n : ℕ, ENNReal.ofReal (dyadicWeight n * f (θs n) x)
  let g : ℕ → X → ℝ := fun n x ↦
    if F x = 0 ∨ F x = ∞ then f (θs n) x else f (θs n) x / (F x).toReal
  have hg_dens : ∀ n : ℕ, IsDensity (Q (θs_sub n)) Pmix (g n) :=
    isDensity_weightedMixture_of_isDensity Q μ (fun θ ↦ hf θ.1) θs_sub
      (fun n ↦ (hf (θs n)).measurable) (fun n ↦ (hf (θs n)).nonneg)
  let S : X → (ℕ → ℝ) := fun x n ↦ g n x
  have hS_meas : Measurable S := measurable_pi_iff.mpr fun n ↦ (hg_dens n).measurable
  have hmA_min : IsMinimalSufficientSigma Q
      ((inferInstance : MeasurableSpace (ℕ → ℝ)).comap S) := by
    rw [comap_pi_eq_iSup]
    exact (prop_4_7_ii Q hdense_sub_range dyadicWeight_pos hasSum_dyadicWeight hg_dens).2
  have hS_min : IsMinimalSufficientStat Q S := prop_4_5 Q hS_meas hmA_min
  have hnot_bad_of_eq : ∀ {a b : X}, S a = S b → (F a = 0 ∨ F a = ∞) → (F b = 0 ∨ F b = ∞) := by
    intro a b hSab hbada
    by_contra hbadb
    push Not at hbadb
    obtain ⟨hFb0, hFbtop⟩ := hbadb
    have hFa_eq : F a = 1 := by
      have hterm : ∀ n : ℕ,
          ENNReal.ofReal (dyadicWeight n * f (θs n) a) =
            ENNReal.ofReal (dyadicWeight n * f (θs n) b) * (F b)⁻¹ := fun n ↦ by
        have hgn : g n a = g n b := congr_fun hSab n
        dsimp only [g] at hgn
        simp only [hbada, hFb0, hFbtop, or_self, ↓reduceIte] at hgn
        rw [hgn, ← mul_div_assoc, ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos hFb0 hFbtop),
          ENNReal.ofReal_toReal hFbtop, div_eq_mul_inv]
      dsimp only [F]
      simp_rw [hterm]
      rw [ENNReal.tsum_mul_right]
      exact ENNReal.mul_inv_cancel hFb0 hFbtop
    rcases hbada with h0 | htop
    · rw [hFa_eq] at h0
      exact one_ne_zero h0
    · rw [hFa_eq] at htop
      exact ENNReal.one_ne_top htop
  have hfib_ST : ∀ x y : X, S x = S y → T x = T y := by
    intro x y hSxy
    by_cases hbadx : F x = 0 ∨ F x = ∞
    · have hbady : F y = 0 ∨ F y = ∞ := hnot_bad_of_eq hSxy hbadx
      refine hprop x y ⟨1, one_pos, fun θ hθ ↦ ?_⟩
      obtain ⟨n, rfl⟩ := hΘ₀_sub_range hθ
      have hgn : g n x = g n y := congr_fun hSxy n
      dsimp only [g] at hgn
      simp only [hbadx, hbady, ↓reduceIte] at hgn
      rw [hgn, mul_one]
    · have hbady : ¬(F y = 0 ∨ F y = ∞) := fun h ↦ hbadx (hnot_bad_of_eq hSxy.symm h)
      push Not at hbadx hbady
      let hxy : ℝ := (F y).toReal / (F x).toReal
      have hhxy_pos : 0 < hxy :=
        div_pos (ENNReal.toReal_pos hbady.1 hbady.2) (ENNReal.toReal_pos hbadx.1 hbadx.2)
      refine hprop x y ⟨hxy, hhxy_pos, fun θ hθ ↦ ?_⟩
      obtain ⟨n, rfl⟩ := hΘ₀_sub_range hθ
      have hgn : g n x = g n y := congr_fun hSxy n
      dsimp only [g] at hgn
      simp only [hbadx.1, hbadx.2, hbady.1, hbady.2, or_self, ↓reduceIte] at hgn
      have hFx_ne : (F x).toReal ≠ 0 := (ENNReal.toReal_pos hbadx.1 hbadx.2).ne'
      have hFy_ne : (F y).toReal ≠ 0 := (ENNReal.toReal_pos hbady.1 hbady.2).ne'
      dsimp only [hxy]
      field_simp at hgn ⊢
      linarith
  obtain ⟨φ, hφ_meas, hφ_ae_mix⟩ := cor_doob Pmix hS_meas hT.1 hfib_ST
  have hmeq_Q : ModelEquivMeasure Q Pmix :=
    (prop_4_7_i Q hdense_sub_range dyadicWeight_pos hasSum_dyadicWeight).2.1
  have hφ_ae_Q : ∀ θ : Θ₂_bar, T =ᵐ[Q θ] (φ ∘ S) := by
    intro θ
    have hmeas_ne : MeasurableSet[m₀] {x : X | T x ≠ φ (S x)} :=
      ((hT.1.prodMk (hφ_meas.comp hS_meas)) measurableSet_diagonal).compl
    rw [EventuallyEq, ae_iff]
    refine hmeq_Q.1 _ hmeas_ne ?_ θ
    simpa [EventuallyEq, ae_iff] using hφ_ae_mix
  have hT_suff_Q : IsSufficientStat Q T := hT.comp_param Subtype.val
  have hT_min_Q : IsMinimalSufficientStat Q T :=
    hS_min.of_ae_eq_comp hT_suff_Q hφ_meas hφ_ae_Q
  exact isMinimalSufficientStat_of_familyEquiv hT heq_bar hT_min_Q (fun θ ↦ ⟨θ.1, rfl⟩)

end Lemma41AndMethod31

/-! ### Lemma 4.2, Sato's Method 3.2, and Exponential-Family Method 3.3 -/

section Lemma42AndMethods32To33

/-- **Lemma 4.2 (`lemma:4.2`)**: Let `P : Θ → Measure[m₀] X` be a family of probability measures
with `μ`-densities `f θ`. If every `f θ` is the `μ`-a.e. pointwise limit of a sequence
`f (θs n)` with `θs n ∈ Θ₀`, then `Θ₀` is dense in `(Θ, tvTopology P)`. -/
theorem lemma_4_2 {X Θ : Type*} {m₀ : MeasurableSpace X} (P : Θ → Measure[m₀] X)
    [∀ θ, IsProbabilityMeasure (P θ)] (μ : Measure[m₀] X)
    {f : Θ → X → ℝ} (hf : ∀ θ : Θ, IsDensity (P θ) μ (f θ))
    {Θ₀ : Set Θ}
    (happrox : ∀ θ : Θ, ∃ θs : ℕ → Θ, (∀ n, θs n ∈ Θ₀) ∧
      ∀ᵐ x ∂μ, Tendsto (fun n ↦ f (θs n) x) atTop (nhds (f θ x))) :
    @Dense Θ (tvTopology P) Θ₀ := by
  let _ : MeasurableSpace X := m₀
  rw [@dense_iff_inter_open Θ (tvTopology P)]
  rintro U hU ⟨θ, hθU⟩
  rw [isOpen_tvTopology_iff P] at hU
  obtain ⟨ε, hε, hball⟩ := hU θ hθU
  obtain ⟨θs, hθs_mem, hθs_lim⟩ := happrox θ
  let g : ℕ → X → ℝ := fun n x ↦ min (f (θs n) x) (f θ x)
  have hg_meas : ∀ n, AEStronglyMeasurable (g n) μ := fun n ↦
    ((hf (θs n)).measurable.min (hf θ).measurable).aestronglyMeasurable
  have hg_bound : ∀ n, ∀ᵐ x ∂μ, ‖g n x‖ ≤ f θ x := fun n ↦
    Eventually.of_forall fun x ↦ by
      have hnn : 0 ≤ g n x := le_min ((hf (θs n)).nonneg x) ((hf θ).nonneg x)
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      exact min_le_right _ _
  have hg_lim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ g n x) atTop (nhds (f θ x)) := by
    filter_upwards [hθs_lim] with x hx
    have hmin : Tendsto (fun n ↦ min (f (θs n) x) (f θ x)) atTop (nhds (min (f θ x) (f θ x))) :=
      hx.min tendsto_const_nhds
    simpa [g] using hmin
  have h_min_tendsto : Tendsto (fun n ↦ ∫ x, g n x ∂μ) atTop (nhds (∫ x, f θ x ∂μ)) :=
    MeasureTheory.tendsto_integral_of_dominated_convergence
      (f θ) hg_meas (hf θ).integrable hg_bound hg_lim
  have h_id : ∀ n : ℕ, ∫ x, |f (θs n) x - f θ x| ∂μ = 2 - 2 * ∫ x, g n x ∂μ := by
    intro n
    have hg_int : Integrable (g n) μ :=
      (hf θ).integrable.mono' (hg_meas n) (hg_bound n)
    have hpt : ∀ x, |f (θs n) x - f θ x| = f (θs n) x + f θ x - 2 * g n x := by
      intro x
      dsimp only [g]
      rcases le_total (f (θs n) x) (f θ x) with hle | hle
      · rw [abs_of_nonpos (sub_nonpos.mpr hle), min_eq_left hle]
        ring
      · rw [abs_of_nonneg (sub_nonneg.mpr hle), min_eq_right hle]
        ring
    simp_rw [hpt]
    have hsum_int : Integrable (fun x ↦ f (θs n) x + f θ x) μ :=
      (hf (θs n)).integrable.add (hf θ).integrable
    have h2g_int : Integrable (fun x ↦ 2 * g n x) μ := hg_int.const_mul 2
    rw [integral_sub hsum_int h2g_int,
      integral_add (hf (θs n)).integrable (hf θ).integrable, integral_const_mul,
      (hf (θs n)).integral_eq_one, (hf θ).integral_eq_one]
    ring
  have h_abs_tendsto : Tendsto (fun n ↦ ∫ x, |f (θs n) x - f θ x| ∂μ) atTop (nhds 0) := by
    simp_rw [h_id]
    have h1 : Tendsto (fun n ↦ 2 - 2 * ∫ x, g n x ∂μ) atTop (nhds (2 - 2 * ∫ x, f θ x ∂μ)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul h_min_tendsto)
    rw [(hf θ).integral_eq_one] at h1
    norm_num at h1
    exact h1
  have h_tv_tendsto : Tendsto (fun n ↦ tvDistModel P θ (θs n)) atTop (nhds 0) := by
    have h1 : Tendsto (fun n ↦ (1 / 2 : ℝ) * ∫ x, |f (θs n) x - f θ x| ∂μ) atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul h_abs_tendsto
    refine h1.congr fun n ↦ ?_
    rw [tvDistModel_comm, prop_4_3 P μ (hf (θs n)) (hf θ)]
  obtain ⟨N, hN⟩ := (Metric.tendsto_nhds.mp h_tv_tendsto ε hε).exists
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tvDistModel_nonneg P θ (θs N))] at hN
  exact ⟨θs N, ⟨hball (θs N) hN, hθs_mem N⟩⟩

/-- **Sato's Method 3.2 (`meth:3.2`)**: Suppose `P : Θ → Measure[m₀] X` is a dominated statistical
model on an analytic Borel space `X` with `μ`-densities `f θ` that are canonical `μ`-a.e. limits
along a nonempty countable subset `Θ₀ ⊆ Θ`. If a measurable statistic `T : X → Y` into a separable
measurable space `Y` satisfies `T x = T y ↔ y ∈ propLocusUniv f x` for all `x, y : X`, then `T` is
minimal sufficient for `P`. -/
theorem meth_3_2 {X Y Θ : Type*} {m₀ : MeasurableSpace X} (P : Θ → Measure[m₀] X)
    [∀ θ, IsProbabilityMeasure (P θ)] (μ : Measure[m₀] X) [SigmaFinite μ]
    [AnalyticBorelSpace X] [mY : MeasurableSpace Y] [SeparableMeasurableSpace Y]
    {T : X → Y} (hT : Measurable T) {f : Θ → X → ℝ} (hf : ∀ θ : Θ, IsDensity (P θ) μ (f θ))
    {Θ₀ : Set Θ} (hΘ₀_ne : Θ₀.Nonempty) (hΘ₀_cnt : Θ₀.Countable)
    (hlim_ae : ∀ θ : Θ, ∃ θs : ℕ → Θ, (∀ n, θs n ∈ Θ₀) ∧
      (∀ᵐ x ∂μ, ∃ l : ℝ, Tendsto (fun n ↦ f (θs n) x) atTop (nhds l)) ∧
      ∀ x : X, f θ x =
        @dite ℝ (∃ l : ℝ, Tendsto (fun n ↦ f (θs n) x) atTop (nhds l))
          (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0))
    (hprop : ∀ x y : X, T x = T y ↔ y ∈ propLocusUniv f x) :
    IsMinimalSufficientStat P T := by
  classical
  let _ : MeasurableSpace X := m₀
  have hprop₀ : ∀ x y : X, T x = T y ↔ y ∈ propLocus f x Θ₀ := by
    intro x y
    constructor
    · intro hTxy
      exact propLocus_anti f x (Set.subset_univ Θ₀) ((hprop x y).mp hTxy)
    · rintro ⟨hxy, hhxy_pos, heq₀⟩
      refine (hprop x y).mpr ⟨hxy, hhxy_pos, fun θ _ ↦ ?_⟩
      obtain ⟨θs, hθs_mem, _, hdef⟩ := hlim_ae θ
      have heq_n : ∀ n : ℕ, f (θs n) y = f (θs n) x * hxy := fun n ↦ heq₀ (θs n) (hθs_mem n)
      by_cases hx_lim : ∃ l : ℝ, Tendsto (fun n ↦ f (θs n) x) atTop (nhds l)
      · have hfx : f θ x = Classical.choose hx_lim := by
          rw [hdef x, dite_eq_left hx_lim]
        have hx_t : Tendsto (fun n ↦ f (θs n) x) atTop (nhds (f θ x)) :=
          hfx ▸ Classical.choose_spec hx_lim
        have hy_t : Tendsto (fun n ↦ f (θs n) y) atTop (nhds (f θ x * hxy)) := by
          simp_rw [heq_n]
          exact hx_t.mul tendsto_const_nhds
        have hy_lim : ∃ l : ℝ, Tendsto (fun n ↦ f (θs n) y) atTop (nhds l) := ⟨_, hy_t⟩
        have hfy : f θ y = Classical.choose hy_lim := by
          rw [hdef y, dite_eq_left hy_lim]
        rw [hfy]
        exact tendsto_nhds_unique (Classical.choose_spec hy_lim) hy_t
      · have hy_not_lim : ¬∃ l : ℝ, Tendsto (fun n ↦ f (θs n) y) atTop (nhds l) := by
          rintro ⟨l, hl⟩
          refine hx_lim ⟨l * hxy⁻¹, ?_⟩
          have h1 : Tendsto (fun n ↦ f (θs n) y * hxy⁻¹) atTop (nhds (l * hxy⁻¹)) :=
            hl.mul tendsto_const_nhds
          refine h1.congr fun n ↦ ?_
          rw [heq_n n, mul_inv_cancel_right₀ hhxy_pos.ne']
        rw [hdef x, dite_eq_right hx_lim, hdef y, dite_eq_right hy_not_lim, zero_mul]
  have happrox : ∀ θ : Θ, ∃ θs : ℕ → Θ, (∀ n, θs n ∈ Θ₀) ∧
      ∀ᵐ x ∂μ, Tendsto (fun n ↦ f (θs n) x) atTop (nhds (f θ x)) := by
    intro θ
    obtain ⟨θs, hθs_mem, hae_ex, hdef⟩ := hlim_ae θ
    refine ⟨θs, hθs_mem, ?_⟩
    filter_upwards [hae_ex] with x hx
    rw [hdef x, dite_eq_left hx]
    exact Classical.choose_spec hx
  have hdense : @Dense Θ (tvTopology P) Θ₀ := lemma_4_2 P μ hf happrox
  have hT_suff : IsSufficientStat P T :=
    cor_4_2 P μ hT hf hΘ₀_ne hΘ₀_cnt hdense (fun x y hxy ↦ (hprop₀ x y).mp hxy)
  exact meth_3_1 P μ hT_suff hf hΘ₀_ne hΘ₀_cnt (fun x y hy ↦ (hprop₀ x y).mpr hy)

/-- **Exponential-Family Method 3.3 (`meth:3.3`)**: Let `P : Θ → Measure[m₀] X` be a dominated
statistical model on an analytic Borel space `X` whose `μ`-densities admit the exponential-family
factorization `f θ =ᵐ[μ] fun x ↦ exp ((∑ i : Fin k, η θ i * T x i) - B θ) * h x` with measurable
`T : X → Fin k → ℝ` and nonnegative measurable `h : X → ℝ`. If `1, η₁, …, ηₖ` are affinely
independent on `Θ`, then `T` is minimal sufficient for `P`. -/
theorem meth_3_3 {X Θ : Type*} {m₀ : MeasurableSpace X} (P : Θ → Measure[m₀] X)
    (μ : Measure[m₀] X) [SigmaFinite μ] (hΘ : Nonempty Θ) [∀ θ, IsProbabilityMeasure (P θ)]
    [AnalyticBorelSpace X] {f : Θ → X → ℝ} (hf : ∀ θ : Θ, IsDensity (P θ) μ (f θ))
    (k : ℕ) (η : Θ → Fin k → ℝ) (B : Θ → ℝ) (T : X → Fin k → ℝ) (hT : Measurable T)
    (h : X → ℝ) (hh_meas : Measurable[m₀] h) (hh_nn : ∀ x : X, 0 ≤ h x)
    (hfac : ∀ θ : Θ, f θ =ᵐ[μ] fun x ↦ Real.exp ((∑ i : Fin k, η θ i * T x i) - B θ) * h x)
    (hindep : ∀ (a₀ : ℝ) (a : Fin k → ℝ),
      (∀ θ : Θ, ∑ i : Fin k, a i * η θ i = a₀) → a₀ = 0 ∧ ∀ i : Fin k, a i = 0) :
    IsMinimalSufficientStat P T := by
  let _ : MeasurableSpace X := m₀
  let g_fac : Θ → (Fin k → ℝ) → ℝ := fun θ t ↦
    Real.exp ((∑ i : Fin k, η θ i * t i) - B θ)
  have hg_fac_meas : ∀ θ, Measurable (g_fac θ) := fun θ ↦
    Real.measurable_exp.comp
      ((Finset.measurable_sum Finset.univ fun i _ ↦
        measurable_const.mul (measurable_pi_apply i)).sub measurable_const)
  have hg_fac_nn : ∀ θ t, 0 ≤ g_fac θ t := fun _ _ ↦ (Real.exp_pos _).le
  have hT_suff : IsSufficientStat P T :=
    isSufficientStat_of_factorization_ae P μ hΘ hT hf hg_fac_meas hg_fac_nn hh_meas hh_nn hfac
  let ν : Measure[m₀] X := μ.withDensity (fun x ↦ ENNReal.ofReal (h x))
  let f_exp : Θ → X → ℝ := fun θ x ↦ Real.exp ((∑ i : Fin k, η θ i * T x i) - B θ)
  have hf_exp : ∀ θ : Θ, IsDensity (P θ) ν (f_exp θ) := by
    intro θ
    have hf_exp_meas : Measurable[m₀] (f_exp θ) :=
      Real.measurable_exp.comp
        ((Finset.measurable_sum Finset.univ fun i _ ↦
          measurable_const.mul ((measurable_pi_apply i).comp hT)).sub measurable_const)
    refine ⟨hf_exp_meas, fun _ ↦ (Real.exp_pos _).le, ?_⟩
    ext E hE
    rw [(hf θ).withDensity_eq, withDensity_apply _ hE, withDensity_apply _ hE,
      setLIntegral_withDensity_eq_setLIntegral_mul μ hh_meas.ennreal_ofReal
        hf_exp_meas.ennreal_ofReal hE]
    refine setLIntegral_congr_fun_ae hE ?_
    filter_upwards [hfac θ] with x hx _
    rw [hx, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
    rfl
  obtain ⟨D₀, hD₀_cnt, hD₀_dense⟩ := TopologicalSpace.exists_countable_dense (Set.range η)
  have hran_ne : (Set.range η).Nonempty := ⟨η hΘ.some, Set.mem_range_self _⟩
  have hD₀_ne : D₀.Nonempty := hD₀_dense.nonempty
  let pick : Set.range η → Θ := fun u ↦ u.2.choose
  have hpick_spec : ∀ u : Set.range η, η (pick u) = u.1 := fun u ↦ u.2.choose_spec
  let Θ₀ : Set Θ := pick '' D₀
  have hΘ₀_ne : Θ₀.Nonempty := hD₀_ne.image pick
  have hΘ₀_cnt : Θ₀.Countable := hD₀_cnt.image pick
  have hprop : ∀ x y : X, y ∈ propLocus f_exp x Θ₀ → T x = T y := by
    rintro x y ⟨hxy, hhxy_pos, heq₀⟩
    let c : ℝ := Real.log hxy
    have hD₀_eq : ∀ u ∈ D₀, ∑ i : Fin k, (T y i - T x i) * u.1 i = c := by
      intro u hu
      have heq_u : f_exp (pick u) y = f_exp (pick u) x * hxy := heq₀ (pick u) ⟨u, hu, rfl⟩
      have hlog := congrArg Real.log heq_u
      dsimp only [f_exp] at hlog
      rw [Real.log_exp, Real.log_mul (Real.exp_pos _).ne' hhxy_pos.ne', Real.log_exp,
        hpick_spec u] at hlog
      have hsum : (∑ i : Fin k, u.1 i * T y i) - (∑ i : Fin k, u.1 i * T x i) = c := by
        dsimp only [c]
        linarith
      rw [← Finset.sum_sub_distrib] at hsum
      convert hsum using 2 with i _
      ring
    let φ : Set.range η → ℝ := fun u ↦ ∑ i : Fin k, (T y i - T x i) * u.1 i
    have hφ_cont : Continuous φ := by
      dsimp only [φ]
      refine Finset.induction_on (Finset.univ : Finset (Fin k)) continuous_const ?_
      intro i s hi ih
      simp_rw [Finset.sum_insert hi]
      exact (continuous_const.mul ((continuous_apply i).comp continuous_subtype_val)).add ih
    have hφ_all : ∀ u : Set.range η, φ u = c := by
      have hsub : D₀ ⊆ {u : Set.range η | φ u = c} := fun u hu ↦ hD₀_eq u hu
      have hclosed : IsClosed {u : Set.range η | φ u = c} :=
        (isClosed_singleton (x := c)).preimage hφ_cont
      have huniv : {u : Set.range η | φ u = c} = Set.univ := by
        rw [← Set.univ_subset_iff, ← hD₀_dense.closure_eq]
        exact closure_minimal hsub hclosed
      intro u
      have hmem : u ∈ ({u : Set.range η | φ u = c} : Set _) := huniv ▸ Set.mem_univ u
      exact Set.mem_ofPred_eq.mp hmem
    have h_all_θ : ∀ θ : Θ, ∑ i : Fin k, (T y i - T x i) * η θ i = c := fun θ ↦
      hφ_all ⟨η θ, Set.mem_range_self θ⟩
    have hzero := (hindep c (fun i ↦ T y i - T x i) h_all_θ).2
    ext i
    exact (sub_eq_zero.mp (hzero i)).symm
  exact meth_3_1 P ν hT_suff hf_exp hΘ₀_ne hΘ₀_cnt hprop

end Lemma42AndMethods32To33

end Papers.arxiv_2603_10288
