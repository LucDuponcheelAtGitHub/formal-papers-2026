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

public import Papers.arxiv_2603_10288.Defs

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.WithDensityFinite

/-!
# Halmos–Savage Theory, Neyman–Fisher Factorization, and Order Statistics

This module develops the dominated-model, density-sufficiency, factorization, and order-statistic
infrastructure building on `Papers.arxiv_2603_10288.Defs`.

## Main declarations

- **Halmos–Savage countable reductions**: `exists_countable_equiv_probabilityMeasure`,
  `countableMixture`, `isProbabilityMeasure_countableMixture`, `modelEquivMeasure_countableMixture`,
  `weightedMixture`, `isProbabilityMeasure_weightedMixture`, `modelEquivMeasure_weightedMixture`,
  `exists_nonempty_countable_subset_familyEquiv`.
- **Density sufficiency, Heyer monotonicity, and Neyman–Fisher factorization**:
  `isSufficientSigma_of_exists_isDensity`, `isSufficientSigma_iff_exists_isDensity`,
  `isSufficientSigma_iff_exists_isDensity_countableMixture`,
  `isSufficientSigma_mono_of_dominated`, `isSufficientStat_of_factorization_ae`,
  `isSufficientStat_of_factorization`, `IsSufficientStat.comp_param`,
  `IsSufficientStat.of_ae_eq_comp`, `IsSufficientStat.congr_ae`,
  `IsMinimalSufficientStat.of_ae_eq_comp`, `IsMinimalSufficientStat.of_ae_eq`.
- **Order-statistic tuples on `Fin n → ℝ`**: `orderStats`, `minOrderStat`, `maxOrderStat`,
  continuity, measurability, extrema characterizations, permutation invariance, and multiset
  equivalence.

## Source correspondence

Source file: `Cavalcante-Patriota.tex` (`arXiv:2603.10288v2`).

- Proposition (`\label{prop:4.2}`): `exists_countable_equiv_probabilityMeasure`,
  `exists_nonempty_countable_subset_familyEquiv`.
- Section 3/4 sufficiency tools: `countableMixture`, `weightedMixture`,
  `isSufficientSigma_iff_exists_isDensity`, `isSufficientSigma_mono_of_dominated`,
  `isSufficientStat_of_factorization_ae`, `isSufficientStat_of_factorization`,
  `IsSufficientStat.congr_ae`, `IsMinimalSufficientStat.of_ae_eq`,
  `orderStats`, `minOrderStat`, `maxOrderStat`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal symmDiff

namespace Papers.arxiv_2603_10288

universe u₁ u₂ u₃

/-! ### Halmos–Savage Theorem, Dominated Sufficiency, Heyer's Lemma, and Factorization -/

section HalmosSavageAndSufficiency

private lemma exists_countable_union_supremum_support {X Θ : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsFiniteMeasure ν] {S : Θ → Set X}
    (hS : ∀ θ, MeasurableSet (S θ)) (hΘ : Nonempty Θ) :
    ∃ θs : ℕ → Θ, ∀ θ : Θ, ν (S θ \ ⋃ n, S (θs n)) = 0 := by
  classical
  let C : Set (Set X) := {U : Set X | ∃ ϑ : ℕ → Θ, U = ⋃ k, S (ϑ k)}
  have hC_ne : C.Nonempty := ⟨⋃ k, S hΘ.some, fun _ ↦ hΘ.some, rfl⟩
  have hC_meas : ∀ U ∈ C, MeasurableSet U := by
    rintro U ⟨ϑ, rfl⟩
    exact MeasurableSet.iUnion fun k ↦ hS (ϑ k)
  let M : Set ℝ := (fun U ↦ ν.real U) '' C
  have hM_ne : M.Nonempty := ⟨ν.real hC_ne.some, hC_ne.some, hC_ne.some_mem, rfl⟩
  have hM_bdd : BddAbove M := by
    refine ⟨ν.real Set.univ, ?_⟩
    rintro r ⟨U, _, rfl⟩
    exact measureReal_mono (subset_univ U)
  let α : ℝ := sSup M
  have hseq : ∀ n : ℕ, ∃ U ∈ C, α - (1 / ((n : ℝ) + 1)) < ν.real U := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨r, ⟨U, hUC, rfl⟩, hr⟩ := exists_lt_of_lt_csSup hM_ne (sub_lt_self α hpos)
    exact ⟨U, hUC, hr⟩
  choose U hUC hU using hseq
  choose ϑ hϑ using hUC
  let Ustar : Set X := ⋃ n, U n
  have hUstar_C : Ustar ∈ C := by
    let e : ℕ ≃ ℕ × ℕ := Nat.pairEquiv.symm
    refine ⟨fun k ↦ ϑ (e k).1 (e k).2, ?_⟩
    ext x
    simp only [Ustar, Set.mem_iUnion, hϑ]
    constructor
    · rintro ⟨n, k, hk⟩
      refine ⟨e.symm (n, k), ?_⟩
      simpa using hk
    · rintro ⟨k, hk⟩
      exact ⟨(e k).1, (e k).2, hk⟩
  have hUstar_meas : MeasurableSet Ustar := hC_meas Ustar hUstar_C
  have hUstar_real : ν.real Ustar = α := by
    refine le_antisymm (le_csSup hM_bdd ⟨Ustar, hUstar_C, rfl⟩) ?_
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    have hle : ν.real (U n) ≤ ν.real Ustar := measureReal_mono (subset_iUnion U n)
    linarith [hU n]
  obtain ⟨θs, hθs⟩ := hUstar_C
  refine ⟨θs, fun θ ↦ ?_⟩
  rw [← hθs]
  have hunion_C : (Ustar ∪ S θ) ∈ C := by
    refine ⟨fun k ↦ match k with | 0 => θ | n + 1 => θs n, ?_⟩
    ext x
    simp only [Set.mem_union, hθs, Set.mem_iUnion]
    constructor
    · rintro (⟨n, hn⟩ | hθx)
      · exact ⟨n + 1, hn⟩
      · exact ⟨0, hθx⟩
    · rintro ⟨_ | n, hn⟩
      · exact Or.inr hn
      · exact Or.inl ⟨n, hn⟩
  have hle_α : ν.real (Ustar ∪ S θ) ≤ α := le_csSup hM_bdd ⟨_, hunion_C, rfl⟩
  have hsplit : ν.real (Ustar ∪ S θ) = ν.real Ustar + ν.real (S θ \ Ustar) := by
    have hdisj : Disjoint Ustar (S θ \ Ustar) := disjoint_sdiff_self_right
    rw [← Set.union_sdiff_self (s := Ustar) (t := S θ),
      measureReal_union hdisj ((hS θ).diff hUstar_meas)]
  have hdiff_zero : ν.real (S θ \ Ustar) = 0 := by
    have hnonneg : 0 ≤ ν.real (S θ \ Ustar) := measureReal_nonneg
    linarith [hUstar_real, hle_α, hsplit]
  rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hdiff_zero
  exact hdiff_zero.resolve_right (measure_ne_top ν _)

/-- **Halmos–Savage Lemma**: If `P : Θ → Measure X` is a nonempty-indexed family of probability
measures dominated by a `σ`-finite measure `μ`, then there exists a countable subcollection
`P ∘ θs` with the same null sets (`FamilyEquiv P (P ∘ θs)`). -/
theorem exists_countable_equiv_probabilityMeasure {X Θ : Type*} [MeasurableSpace X]
    (P : Θ → Measure X) (μ : Measure X) [SigmaFinite μ]
    (hΘ : Nonempty Θ) [∀ θ, IsProbabilityMeasure (P θ)] (hdom : ∀ θ : Θ, P θ ≪ μ) :
    ∃ θs : ℕ → Θ, FamilyEquiv P (fun n ↦ P (θs n)) := by
  let ν : Measure X := μ.toFinite
  have _ : IsFiniteMeasure ν := inferInstance
  have hμν : μ ≪ ν := absolutelyContinuous_toFinite μ
  have hPν : ∀ θ : Θ, P θ ≪ ν := fun θ ↦ (hdom θ).trans hμν
  let f : Θ → X → ℝ≥0∞ := fun θ ↦ (P θ).rnDeriv ν
  let S : Θ → Set X := fun θ ↦ {x : X | 0 < f θ x}
  have hS_meas : ∀ θ, MeasurableSet (S θ) := fun θ ↦
    measurableSet_lt measurable_const (Measure.measurable_rnDeriv (P θ) ν)
  obtain ⟨θs, hθs⟩ := exists_countable_union_supremum_support ν hS_meas hΘ
  refine ⟨θs, ?_, fun E hE hP n ↦ hP (θs n)⟩
  intro E hE hnull θ
  have hE_split : P θ E = P θ (E ∩ ⋃ n, S (θs n)) + P θ (E \ ⋃ n, S (θs n)) := by
    have hU := Set.inter_union_sdiff E (⋃ n, S (θs n))
    conv_lhs => rw [← hU]
    refine measure_union (Disjoint.mono_left Set.inter_subset_right disjoint_sdiff_self_right) ?_
    exact hE.diff (MeasurableSet.iUnion fun n ↦ hS_meas (θs n))
  have h1 : P θ (E ∩ ⋃ n, S (θs n)) = 0 := by
    have hν_null : ν (E ∩ ⋃ n, S (θs n)) = 0 := by
      rw [Set.inter_iUnion, measure_iUnion_null_iff]
      intro n
      have h_Pθn : P (θs n) (E ∩ S (θs n)) = 0 :=
        measure_mono_null inter_subset_left (hnull n)
      rw [← Measure.withDensity_rnDeriv_eq (P (θs n)) ν (hPν (θs n)),
        withDensity_apply _ (hE.inter (hS_meas (θs n))),
        lintegral_eq_zero_iff (Measure.measurable_rnDeriv (P (θs n)) ν)] at h_Pθn
      have h_ae_zero : ∀ᵐ x ∂ν.restrict (E ∩ S (θs n)), f (θs n) x = 0 := h_Pθn
      rw [ae_restrict_iff' (hE.inter (hS_meas (θs n)))] at h_ae_zero
      have h_eq_null : ν {x : X | ¬(x ∈ E ∩ S (θs n) → f (θs n) x = 0)} = 0 := by
        simpa [ae_iff] using h_ae_zero
      have h_sub : E ∩ S (θs n) ⊆ {x : X | ¬(x ∈ E ∩ S (θs n) → f (θs n) x = 0)} := by
        rintro x ⟨hxE, hxS⟩ h
        exact hxS.ne' (h ⟨hxE, hxS⟩)
      exact measure_mono_null h_sub h_eq_null
    exact hPν θ hν_null
  have h2 : P θ (E \ ⋃ n, S (θs n)) = 0 := by
    rw [← Measure.withDensity_rnDeriv_eq (P θ) ν (hPν θ),
      withDensity_apply _ (hE.diff (MeasurableSet.iUnion fun n ↦ hS_meas (θs n))),
      lintegral_eq_zero_iff (Measure.measurable_rnDeriv (P θ) ν)]
    change ∀ᵐ x ∂ν.restrict (E \ ⋃ n, S (θs n)), f θ x = 0
    rw [ae_restrict_iff' (hE.diff (MeasurableSet.iUnion fun n ↦ hS_meas (θs n)))]
    have h_ae_diff : ∀ᵐ x ∂ν, x ∉ S θ \ ⋃ n, S (θs n) := by
      rw [ae_iff]
      have h_eq : {x : X | ¬(x ∉ S θ \ ⋃ n, S (θs n))} = S θ \ ⋃ n, S (θs n) := by
        ext x
        simp
      rw [h_eq]
      exact hθs θ
    filter_upwards [h_ae_diff] with x hx hmem
    by_contra hne
    have hpos : (0 : ℝ≥0∞) < f θ x := zero_lt_iff.mpr hne
    exact hx ⟨hpos, hmem.2⟩
  rw [hE_split, h1, h2, add_zero]

/-- Countable dyadic mixture `∑' n, (2 : ℝ≥0∞)⁻¹ ^ (n + 1) • P (θs n)` of a sequence of measures.
-/
noncomputable def countableMixture {X Θ : Type*} [MeasurableSpace X]
    (P : Θ → Measure X) (θs : ℕ → Θ) : Measure X :=
  Measure.sum fun n : ℕ ↦ ((2 : ℝ≥0∞)⁻¹ ^ (n + 1)) • P (θs n)

/-- Definitional unfolding of `countableMixture`. -/
theorem countableMixture_def {X Θ : Type*} [MeasurableSpace X]
    (P : Θ → Measure X) (θs : ℕ → Θ) :
    countableMixture P θs = Measure.sum fun n : ℕ ↦ ((2 : ℝ≥0∞)⁻¹ ^ (n + 1)) • P (θs n) :=
  rfl

/-- Measure of a set under `countableMixture P θs`. -/
@[simp, grind =]
theorem countableMixture_apply {X Θ : Type*} [MeasurableSpace X]
    (P : Θ → Measure X) (θs : ℕ → Θ) (s : Set X) :
    countableMixture P θs s = ∑' n : ℕ, ((2 : ℝ≥0∞)⁻¹ ^ (n + 1)) * P (θs n) s := by
  rw [countableMixture_def, Measure.sum_apply_of_countable]
  simp [smul_eq_mul]

/-- The countable dyadic mixture of probability measures is a probability measure. -/
theorem isProbabilityMeasure_countableMixture {X Θ : Type*} [MeasurableSpace X]
    (P : Θ → Measure X) [∀ θ, IsProbabilityMeasure (P θ)] (θs : ℕ → Θ) :
    IsProbabilityMeasure (countableMixture P θs) := by
  refine ⟨?_⟩
  rw [countableMixture_apply]
  simp only [measure_univ, mul_one, ENNReal.tsum_geometric_add_one]
  rw [ENNReal.one_sub_inv_two, inv_inv]
  exact ENNReal.inv_mul_cancel (by simp) (by simp)

/-- When `FamilyEquiv P (P ∘ θs)`, the countable dyadic mixture `countableMixture P θs` is
equivalent to `P`. -/
theorem modelEquivMeasure_countableMixture {X Θ : Type*} [MeasurableSpace X]
    {P : Θ → Measure X} {θs : ℕ → Θ} (heq : FamilyEquiv P (fun n ↦ P (θs n))) :
    ModelEquivMeasure P (countableMixture P θs) := by
  constructor
  · intro E hE hmix
    rw [countableMixture_apply, tsum_eq_zero_iff] at hmix
    refine heq.1 E hE (fun n ↦ ?_)
    have hn := hmix n
    rw [mul_eq_zero] at hn
    refine hn.resolve_left ?_
    exact pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (by simp))
  · intro E hE hP
    rw [countableMixture_apply]
    simp [hP]

/-- **Halmos–Savage countable-submodel corollary**: Any dominated statistical model admits a
nonempty countable subset `Θ₀ ⊆ Set.univ` with `FamilyEquiv` between `P` and `P|_{Θ₀}`. -/
theorem exists_nonempty_countable_subset_familyEquiv {X Θ : Type*} [MeasurableSpace X]
    (P : Θ → Measure X) (μ : Measure X) [SigmaFinite μ]
    (hΘ : Nonempty Θ) [∀ θ, IsProbabilityMeasure (P θ)] (hdom : ∀ θ : Θ, P θ ≪ μ) :
    ∃ Θ₀ : Set Θ, Θ₀.Nonempty ∧ Θ₀.Countable ∧
      FamilyEquiv P (fun θ : Θ₀ ↦ P θ.1) := by
  obtain ⟨θs, heq⟩ := exists_countable_equiv_probabilityMeasure P μ hΘ hdom
  refine ⟨Set.range θs, ⟨θs 0, Set.mem_range_self 0⟩, Set.countable_range θs, ?_⟩
  constructor
  · intro E hE hsub
    exact heq.1 E hE (fun n ↦ hsub ⟨θs n, Set.mem_range_self n⟩)
  · rintro E hE hP ⟨θ, n, rfl⟩
    exact hP (θs n)

/-- Weighted countable mixture `∑' n, ENNReal.ofReal (c n) • P (θs n)` of a sequence of measures
with positive real weights `c : ℕ → ℝ`. -/
noncomputable def weightedMixture {X Θ : Type*} [MeasurableSpace X]
    (P : Θ → Measure X) (c : ℕ → ℝ) (θs : ℕ → Θ) : Measure X :=
  Measure.sum fun n : ℕ ↦ ENNReal.ofReal (c n) • P (θs n)

/-- Definitional unfolding of `weightedMixture`. -/
theorem weightedMixture_def {X Θ : Type*} [MeasurableSpace X]
    (P : Θ → Measure X) (c : ℕ → ℝ) (θs : ℕ → Θ) :
    weightedMixture P c θs = Measure.sum fun n : ℕ ↦ ENNReal.ofReal (c n) • P (θs n) :=
  rfl

/-- Measure of a set under `weightedMixture P c θs`. -/
@[simp, grind =]
theorem weightedMixture_apply {X Θ : Type*} [MeasurableSpace X]
    (P : Θ → Measure X) (c : ℕ → ℝ) (θs : ℕ → Θ) (s : Set X) :
    weightedMixture P c θs s = ∑' n : ℕ, ENNReal.ofReal (c n) * P (θs n) s := by
  rw [weightedMixture_def, Measure.sum_apply_of_countable]
  simp [smul_eq_mul]

/-- If `c n > 0` for all `n` and `HasSum c 1`, then `weightedMixture P c θs` is a probability
measure. -/
theorem isProbabilityMeasure_weightedMixture {X Θ : Type*} [MeasurableSpace X]
    (P : Θ → Measure X) [∀ θ, IsProbabilityMeasure (P θ)] {c : ℕ → ℝ}
    (hc_pos : ∀ n, 0 < c n) (hc_sum : HasSum c 1) (θs : ℕ → Θ) :
    IsProbabilityMeasure (weightedMixture P c θs) := by
  refine ⟨?_⟩
  rw [weightedMixture_apply]
  simp only [measure_univ, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ (hc_pos n).le) hc_sum.summable, hc_sum.tsum_eq,
    ENNReal.ofReal_one]

/-- When `c n > 0` for all `n` and `FamilyEquiv P (P ∘ θs)`, the weighted countable mixture
`weightedMixture P c θs` is equivalent to `P`. -/
theorem modelEquivMeasure_weightedMixture {X Θ : Type*} [MeasurableSpace X]
    {P : Θ → Measure X} {c : ℕ → ℝ} (hc_pos : ∀ n, 0 < c n) {θs : ℕ → Θ}
    (heq : FamilyEquiv P (fun n ↦ P (θs n))) :
    ModelEquivMeasure P (weightedMixture P c θs) := by
  constructor
  · intro E hE hmix
    rw [weightedMixture_apply, tsum_eq_zero_iff] at hmix
    refine heq.1 E hE (fun n ↦ ?_)
    have hn := hmix n
    rw [mul_eq_zero] at hn
    exact hn.resolve_left (ENNReal.ofReal_pos.mpr (hc_pos n)).ne'
  · intro E hE hP
    rw [weightedMixture_apply]
    simp [hP]

/-- `countableMixture P θs` agrees with `weightedMixture P (fun n ↦ (2⁻¹ : ℝ) ^ (n + 1)) θs`. -/
theorem countableMixture_eq_weightedMixture {X Θ : Type*} [MeasurableSpace X]
    (P : Θ → Measure X) (θs : ℕ → Θ) :
    countableMixture P θs = weightedMixture P (fun n ↦ (2⁻¹ : ℝ) ^ (n + 1)) θs := by
  ext s _
  rw [countableMixture_apply, weightedMixture_apply]
  congr 1; ext n
  congr 1
  rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos zero_lt_two,
    ENNReal.ofReal_ofNat]

private lemma condExp_indicator_mul_density_ae_eq {X : Type*} (m : MeasurableSpace X)
    {m₀ : MeasurableSpace X} (hm : m ≤ m₀) {ν mu0 : Measure[m₀] X} [IsFiniteMeasure ν]
    [IsFiniteMeasure mu0] {g : X → ℝ} (hg : IsDensity ν mu0 g) (hg_m : Measurable[m] g)
    {E : Set X} (hE : MeasurableSet[m₀] E) :
    ν[E.indicator (fun _ ↦ (1 : ℝ)) | m] =ᵐ[ν] mu0[E.indicator (fun _ ↦ (1 : ℝ)) | m] := by
  let h : X → ℝ := E.indicator (fun _ ↦ (1 : ℝ))
  have hh_meas : Measurable[m₀] h := measurable_const.indicator hE
  have hh_int_ν : Integrable h ν := (integrable_const (1 : ℝ)).indicator hE
  have hh_int_mu0 : Integrable h mu0 := (integrable_const (1 : ℝ)).indicator hE
  let κ : X → ℝ := mu0[h | m]
  have hκ_meas : Measurable[m] κ := stronglyMeasurable_condExp.measurable
  have hκ_nonneg : 0 ≤ᵐ[mu0] κ :=
    condExp_nonneg (Eventually.of_forall fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
  have hκ_le_one : κ ≤ᵐ[mu0] (fun _ ↦ (1 : ℝ)) := by
    have hle : h ≤ᵐ[mu0] (fun _ ↦ (1 : ℝ)) :=
      Eventually.of_forall fun x ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le_one) x
    have hc1 : mu0[(fun _ : X ↦ (1 : ℝ)) | m] = fun _ ↦ (1 : ℝ) := condExp_const hm (1 : ℝ)
    have hmono := condExp_mono (m := m) hh_int_mu0 (integrable_const (1 : ℝ)) hle
    filter_upwards [hmono] with x hx
    exact hx.trans_eq (congr_fun hc1 x)
  let κ' : X → ℝ := fun x ↦ max 0 (min 1 (κ x))
  have hκ'_meas : Measurable[m] κ' := measurable_const.max (measurable_const.min hκ_meas)
  have hκ'_ae_mu0 : κ' =ᵐ[mu0] κ := by
    filter_upwards [hκ_nonneg, hκ_le_one] with x hx0 hx1
    have hx0' : 0 ≤ κ x := hx0
    have hx1' : κ x ≤ 1 := hx1
    simp [κ', min_eq_right hx1', max_eq_right hx0']
  have hκ'_ae_ν : κ' =ᵐ[ν] κ := hg.absolutelyContinuous.ae_le hκ'_ae_mu0
  have hκ'_bdd : ∀ x, ‖κ' x‖ ≤ 1 := fun x ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left 0 _)]
    exact max_le zero_le_one (min_le_left 1 _)
  have hκ'_int_ν : Integrable κ' ν :=
    Integrable.of_bound (hκ'_meas.mono hm le_rfl).aestronglyMeasurable 1
      (Eventually.of_forall hκ'_bdd)
  suffices h_eq : κ' =ᵐ[ν] ν[h | m] from h_eq.symm.trans hκ'_ae_ν
  refine ae_eq_condExp_of_forall_setIntegral_eq hm hh_int_ν
    (fun s _ _ ↦ hκ'_int_ν.integrableOn) (fun s hs _ ↦ ?_)
    hκ'_meas.stronglyMeasurable.aestronglyMeasurable
  have hs₀ : MeasurableSet[m₀] s := hm s hs
  have hg_int : Integrable g mu0 := hg.integrable
  have h_lhs : ∫ x in s, κ' x ∂ν = ∫ x in s, g x * κ x ∂mu0 := by
    rw [hg.withDensity_eq,
      setIntegral_withDensity_eq_setIntegral_toReal_smul hg.measurable.ennreal_ofReal
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) κ' hs₀]
    refine setIntegral_congr_ae hs₀ ?_
    filter_upwards [hκ'_ae_mu0] with x hx _
    simp [ENNReal.toReal_ofReal (hg.nonneg x), smul_eq_mul, hx]
  have h_rhs : ∫ x in s, h x ∂ν = ∫ x in s, g x * h x ∂mu0 := by
    rw [hg.withDensity_eq,
      setIntegral_withDensity_eq_setIntegral_toReal_smul hg.measurable.ennreal_ofReal
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) h hs₀]
    refine setIntegral_congr_ae hs₀ ?_
    filter_upwards with x _
    simp [ENNReal.toReal_ofReal (hg.nonneg x), smul_eq_mul]
  rw [h_lhs, h_rhs]
  have hgh_int : Integrable (g * h) mu0 := by
    rw [mul_comm]
    refine hg_int.bdd_mul hh_meas.aestronglyMeasurable (c := 1) ?_
    refine Eventually.of_forall fun x ↦ ?_
    dsimp [h]
    by_cases hx : x ∈ E
    · simp [hx]
    · simp [hx]
  have h_pull : mu0[g * h | m] =ᵐ[mu0] g * κ :=
    condExp_mul_of_stronglyMeasurable_left hg_m.stronglyMeasurable hgh_int hh_int_mu0
  calc
    ∫ x in s, g x * κ x ∂mu0
      = ∫ x in s, (mu0[g * h | m]) x ∂mu0 := by
          refine setIntegral_congr_ae hs₀ ?_
          filter_upwards [h_pull] with x hx _
          exact hx.symm
    _ = ∫ x in s, (g * h) x ∂mu0 := setIntegral_condExp hm hgh_int hs

/-- Any family of `m`-measurable densities with respect to a finite measure `mu0` implies that `m`
is sufficient for `P`. -/
theorem isSufficientSigma_of_exists_isDensity {X Θ : Type*} (m : MeasurableSpace X)
    {m₀ : MeasurableSpace X} (P : Θ → Measure[m₀] X) [∀ θ, IsFiniteMeasure (P θ)]
    {mu0 : Measure[m₀] X} [IsFiniteMeasure mu0] (hm : m ≤ m₀)
    (hdens : ∀ θ : Θ, ∃ g : X → ℝ, Measurable[m] g ∧ IsDensity (P θ) mu0 g) :
    IsSufficientSigma P m := by
  refine ⟨hm, fun E hE ↦ ?_⟩
  refine ⟨mu0[E.indicator (fun _ ↦ (1 : ℝ)) | m], stronglyMeasurable_condExp.measurable,
    fun θ ↦ ?_⟩
  obtain ⟨g, hg_meas, hg⟩ := hdens θ
  exact condExp_indicator_mul_density_ae_eq m hm hg hg_meas hE

/-- **Halmos–Savage sufficiency characterization** (Strasser Lemma 20.6): For a statistical model
`P` and any equivalent countable convex mixture `mu0 = weightedMixture P c θs` (`c n > 0`,
`HasSum c 1`), a sub-$\sigma$-algebra `m ≤ m₀` is sufficient for `P` if and only if every `P θ`
admits an `m`-measurable density `g` with respect to `mu0`. -/
theorem isSufficientSigma_iff_exists_isDensity {X Θ : Type*} (m : MeasurableSpace X)
    {m₀ : MeasurableSpace X} (P : Θ → Measure[m₀] X) [∀ θ, IsProbabilityMeasure (P θ)]
    {c : ℕ → ℝ} (hc_pos : ∀ n, 0 < c n) (hc_sum : HasSum c 1) {θs : ℕ → Θ}
    (heq : FamilyEquiv P (fun n ↦ P (θs n))) (hm : m ≤ m₀) :
    IsSufficientSigma P m ↔
      ∀ θ : Θ, ∃ g : X → ℝ, Measurable[m] g ∧ IsDensity (P θ) (weightedMixture P c θs) g := by
  let mu0 : Measure[m₀] X := weightedMixture P c θs
  have _ : IsProbabilityMeasure mu0 := isProbabilityMeasure_weightedMixture P hc_pos hc_sum θs
  have hmeq : ModelEquivMeasure P mu0 := modelEquivMeasure_weightedMixture hc_pos heq
  refine ⟨fun hsuff θ ↦ ?_, isSufficientSigma_of_exists_isDensity m P hm⟩
  have hPmu0 : P θ ≪ mu0 := fun E hmu0E ↦ by
    obtain ⟨N, hN_sub, hN_meas, hmu0N⟩ := exists_measurable_superset_of_null hmu0E
    exact measure_mono_null hN_sub (hmeq.1 N hN_meas hmu0N θ)
  obtain ⟨f₀, hf₀⟩ := exists_isDensity_of_absolutelyContinuous hPmu0
  let g₀ : X → ℝ := mu0[f₀ | m]
  have hg₀_meas : Measurable[m] g₀ := stronglyMeasurable_condExp.measurable
  have hg₀_nn_ae : 0 ≤ᵐ[mu0] g₀ := condExp_nonneg (Eventually.of_forall hf₀.nonneg)
  let g : X → ℝ := fun x ↦ max 0 (g₀ x)
  have hg_meas : Measurable[m] g := measurable_const.max hg₀_meas
  have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ le_max_left 0 _
  have hg_ae : g =ᵐ[mu0] g₀ := by
    filter_upwards [hg₀_nn_ae] with x hx
    exact max_eq_right hx
  have hg_int : Integrable g mu0 := integrable_condExp.congr hg_ae.symm
  refine ⟨g, hg_meas, (isDensity_iff_setIntegral (hg_meas.mono hm le_rfl) hg_nn).mpr ⟨hg_int, ?_⟩⟩
  intro E hE
  obtain ⟨κ, hκ_meas, hκ_ae⟩ := hsuff.2 E hE
  let hE1 : X → ℝ := E.indicator (fun _ ↦ (1 : ℝ))
  have hhE1_meas : Measurable[m₀] hE1 := measurable_const.indicator hE
  have hhE1_int_mu0 : Integrable hE1 mu0 := (integrable_const (1 : ℝ)).indicator hE
  have hκ_mu0 : mu0[hE1 | m] =ᵐ[mu0] κ := by
    have hκ_nn_P : ∀ θ', 0 ≤ᵐ[P θ'] κ := fun θ' ↦ by
      have h0 : (0 : X → ℝ) ≤ᵐ[P θ'] (P θ')[hE1 | m] :=
        condExp_nonneg (Eventually.of_forall fun x ↦
          Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
      filter_upwards [h0, hκ_ae θ'] with x hx0 hkx
      simpa [← hkx] using hx0
    have hκ_le1_P : ∀ θ', κ ≤ᵐ[P θ'] (fun _ ↦ (1 : ℝ)) := fun θ' ↦ by
      have hle : hE1 ≤ᵐ[P θ'] (fun _ ↦ (1 : ℝ)) :=
        Eventually.of_forall fun x ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le_one) x
      have hc : (P θ')[(fun _ : X ↦ (1 : ℝ)) | m] = fun _ ↦ (1 : ℝ) := condExp_const hm (1 : ℝ)
      have hmono := condExp_mono (m := m) ((integrable_const (1 : ℝ)).indicator hE)
        (integrable_const (1 : ℝ)) hle
      filter_upwards [hmono, hκ_ae θ'] with x hmx hkx
      rw [← hkx]
      exact hmx.trans_eq (congr_fun hc x)
    have hκ_nn_mu0 : 0 ≤ᵐ[mu0] κ := by
      rw [EventuallyLE, ae_iff]
      have hm_set : MeasurableSet[m₀] {x : X | ¬0 ≤ κ x} := by
        simpa only [not_le] using hm _ (measurableSet_lt hκ_meas measurable_const)
      exact hmeq.2 _ hm_set fun θ' ↦ by simpa [EventuallyLE, ae_iff] using hκ_nn_P θ'
    have hκ_le1_mu0 : κ ≤ᵐ[mu0] (fun _ ↦ (1 : ℝ)) := by
      rw [EventuallyLE, ae_iff]
      have hm_set : MeasurableSet[m₀] {x : X | ¬κ x ≤ 1} := by
        simpa only [not_le] using hm _ (measurableSet_lt measurable_const hκ_meas)
      exact hmeq.2 _ hm_set fun θ' ↦ by simpa [EventuallyLE, ae_iff] using hκ_le1_P θ'
    let κb : X → ℝ := fun x ↦ max 0 (min 1 (κ x))
    have hκb_meas : Measurable[m] κb := measurable_const.max (measurable_const.min hκ_meas)
    have hκb_ae_mu0 : κb =ᵐ[mu0] κ := by
      filter_upwards [hκ_nn_mu0, hκ_le1_mu0] with x hx0 hx1
      have hx0' : 0 ≤ κ x := hx0
      have hx1' : κ x ≤ 1 := hx1
      simp [κb, min_eq_right hx1', max_eq_right hx0']
    have hκb_bdd : ∀ x, ‖κb x‖ ≤ 1 := fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left 0 _)]
      exact max_le zero_le_one (min_le_left 1 _)
    have hκb_int_mu0 : Integrable κb mu0 :=
      Integrable.of_bound (hκb_meas.mono hm le_rfl).aestronglyMeasurable 1
        (Eventually.of_forall hκb_bdd)
    suffices h_eq : κb =ᵐ[mu0] mu0[hE1 | m] from h_eq.symm.trans hκb_ae_mu0
    refine ae_eq_condExp_of_forall_setIntegral_eq hm hhE1_int_mu0
      (fun s _ _ ↦ hκb_int_mu0.integrableOn) (fun s hs _ ↦ ?_)
      hκb_meas.stronglyMeasurable.aestronglyMeasurable
    have hs₀ : MeasurableSet[m₀] s := hm s hs
    have h_sum_lhs : ∫ x in s, κb x ∂mu0 =
        ∑' n : ℕ, (ENNReal.ofReal (c n)).toReal * ∫ x in s, κb x ∂(P (θs n)) := by
      have h_eq_m : mu0.restrict s =
          Measure.sum (fun n : ℕ ↦ (ENNReal.ofReal (c n) • P (θs n)).restrict s) := by
        simp [mu0, weightedMixture_def]
      change ∫ x, κb x ∂mu0.restrict s = _
      have hint_sum : Integrable κb
          (Measure.sum (fun n : ℕ ↦ (ENNReal.ofReal (c n) • P (θs n)).restrict s)) :=
        h_eq_m ▸ hκb_int_mu0.integrableOn
      rw [h_eq_m, integral_sum_measure hint_sum]
      congr 1; ext n
      rw [Measure.restrict_smul, integral_smul_measure, smul_eq_mul]
    have h_sum_rhs : ∫ x in s, hE1 x ∂mu0 =
        ∑' n : ℕ, (ENNReal.ofReal (c n)).toReal * ∫ x in s, hE1 x ∂(P (θs n)) := by
      have h_eq_m : mu0.restrict s =
          Measure.sum (fun n : ℕ ↦ (ENNReal.ofReal (c n) • P (θs n)).restrict s) := by
        simp [mu0, weightedMixture_def]
      change ∫ x, hE1 x ∂mu0.restrict s = _
      have hint_sum : Integrable hE1
          (Measure.sum (fun n : ℕ ↦ (ENNReal.ofReal (c n) • P (θs n)).restrict s)) :=
        h_eq_m ▸ hhE1_int_mu0.integrableOn
      rw [h_eq_m, integral_sum_measure hint_sum]
      congr 1; ext n
      rw [Measure.restrict_smul, integral_smul_measure, smul_eq_mul]
    rw [h_sum_lhs, h_sum_rhs]
    congr 1; ext n
    congr 1
    have hκb_ae_Pn : κb =ᵐ[P (θs n)] (P (θs n))[hE1 | m] := by
      filter_upwards [hκ_ae (θs n), hκ_nn_P (θs n), hκ_le1_P (θs n)] with x hx hx0 hx1
      have hx0' : 0 ≤ κ x := hx0
      have hx1' : κ x ≤ 1 := hx1
      have hkx : (P (θs n))[hE1 | m] x = κ x := hx
      rw [hkx]
      simp [κb, min_eq_right hx1', max_eq_right hx0']
    calc
      ∫ x in s, κb x ∂(P (θs n))
        = ∫ x in s, ((P (θs n))[hE1 | m]) x ∂(P (θs n)) := by
            refine setIntegral_congr_ae hs₀ ?_
            filter_upwards [hκb_ae_Pn] with x hx _
            exact hx
      _ = ∫ x in s, hE1 x ∂(P (θs n)) :=
            setIntegral_condExp hm ((integrable_const (1 : ℝ)).indicator hE) hs
  have h_PθE : (P θ).real E = ∫ x, f₀ x * (mu0[hE1 | m]) x ∂mu0 := by
    have h1 : (P θ).real E = ∫ x, hE1 x ∂(P θ) := by
      dsimp [hE1]
      rw [integral_indicator hE, setIntegral_const, smul_eq_mul, mul_one]
    have h2 : ∫ x, hE1 x ∂(P θ) = ∫ x, κ x ∂(P θ) := by
      rw [← integral_condExp hm (μ := P θ) (f := hE1)]
      exact integral_congr_ae (hκ_ae θ)
    have h3 : ∫ x, κ x ∂(P θ) = ∫ x, f₀ x * (mu0[hE1 | m]) x ∂mu0 := by
      rw [hf₀.withDensity_eq,
        integral_withDensity_eq_integral_toReal_smul hf₀.measurable.ennreal_ofReal
          (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) κ]
      refine integral_congr_ae ?_
      filter_upwards [hκ_mu0] with x hx
      simp [ENNReal.toReal_ofReal (hf₀.nonneg x), smul_eq_mul, hx]
    exact h1.trans (h2.trans h3)
  have h_rhs_g : ∫ x in E, g x ∂mu0 = ∫ x, g₀ x * hE1 x ∂mu0 := by
    rw [← integral_indicator hE]
    refine integral_congr_ae ?_
    filter_upwards [hg_ae] with x hx
    by_cases hxE : x ∈ E <;> simp [hE1, hxE, hx]
  rw [h_PθE, h_rhs_g]
  have hce_h_bdd : ∀ᵐ x ∂mu0, ‖(mu0[hE1 | m]) x‖ ≤ 1 := by
    have h0 : 0 ≤ᵐ[mu0] mu0[hE1 | m] :=
      condExp_nonneg (Eventually.of_forall fun x ↦
        Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
    have hc1 : mu0[(fun _ : X ↦ (1 : ℝ)) | m] = fun _ ↦ (1 : ℝ) := condExp_const hm (1 : ℝ)
    have h1 : mu0[hE1 | m] ≤ᵐ[mu0] (fun _ ↦ (1 : ℝ)) := by
      have hmono := condExp_mono (m := m) hhE1_int_mu0 (integrable_const (1 : ℝ))
        (Eventually.of_forall fun x ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le_one) x)
      filter_upwards [hmono] with x hx
      exact hx.trans_eq (congr_fun hc1 x)
    filter_upwards [h0, h1] with x hx0 hx1
    rwa [Real.norm_eq_abs, abs_of_nonneg hx0]
  have hf₀_ce_int : Integrable (f₀ * mu0[hE1 | m]) mu0 := by
    rw [mul_comm]
    exact hf₀.integrable.bdd_mul (stronglyMeasurable_condExp.mono hm).aestronglyMeasurable hce_h_bdd
  have hg₀_h_int : Integrable (g₀ * hE1) mu0 := by
    rw [mul_comm]
    refine integrable_condExp.bdd_mul hhE1_meas.aestronglyMeasurable (c := 1) ?_
    refine Eventually.of_forall fun x ↦ ?_
    dsimp [hE1]
    by_cases hx : x ∈ E
    · simp [hx]
    · simp [hx]
  have hp1 : mu0[f₀ * mu0[hE1 | m] | m] =ᵐ[mu0] g₀ * mu0[hE1 | m] :=
    condExp_mul_of_stronglyMeasurable_right stronglyMeasurable_condExp hf₀_ce_int hf₀.integrable
  have hp2 : mu0[g₀ * hE1 | m] =ᵐ[mu0] g₀ * mu0[hE1 | m] :=
    condExp_mul_of_stronglyMeasurable_left stronglyMeasurable_condExp hg₀_h_int hhE1_int_mu0
  calc
    ∫ x, f₀ x * (mu0[hE1 | m]) x ∂mu0
      = ∫ x, (mu0[f₀ * mu0[hE1 | m] | m]) x ∂mu0 := (integral_condExp hm).symm
    _ = ∫ x, g₀ x * (mu0[hE1 | m]) x ∂mu0 := integral_congr_ae hp1
    _ = ∫ x, (mu0[g₀ * hE1 | m]) x ∂mu0 := (integral_congr_ae hp2).symm
    _ = ∫ x, g₀ x * hE1 x ∂mu0 := integral_condExp hm

/-- Dyadic-mixture specialization of `isSufficientSigma_iff_exists_isDensity`. -/
theorem isSufficientSigma_iff_exists_isDensity_countableMixture {X Θ : Type*}
    (m : MeasurableSpace X) {m₀ : MeasurableSpace X} (P : Θ → Measure[m₀] X)
    [∀ θ, IsProbabilityMeasure (P θ)] {θs : ℕ → Θ} (heq : FamilyEquiv P (fun n ↦ P (θs n)))
    (hm : m ≤ m₀) :
    IsSufficientSigma P m ↔
      ∀ θ : Θ, ∃ g : X → ℝ, Measurable[m] g ∧ IsDensity (P θ) (countableMixture P θs) g := by
  have hc_pos : ∀ n : ℕ, 0 < (2⁻¹ : ℝ) ^ (n + 1) := fun n ↦ by positivity
  have hc_sum : HasSum (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ (n + 1)) 1 := by
    have hgeom : HasSum (fun n : ℕ ↦ ((1 / 2 : ℝ) ^ n)) 2 := hasSum_geometric_two
    have hmul := hgeom.mul_left (2⁻¹ : ℝ)
    simpa [pow_succ', one_div] using hmul
  rw [countableMixture_eq_weightedMixture]
  exact isSufficientSigma_iff_exists_isDensity m P hc_pos hc_sum heq hm

/-- **Heyer Corollary 8.5**: In a dominated statistical model `P`, if `m₁ ≤ m₂ ≤ m₀` and `m₁` is
sufficient for `P`, then `m₂` is also sufficient for `P`. -/
theorem isSufficientSigma_mono_of_dominated {X Θ : Type*} (m₁ m₂ : MeasurableSpace X)
    {m₀ : MeasurableSpace X} (P : Θ → Measure[m₀] X) (μ : Measure[m₀] X) [SigmaFinite μ]
    (hΘ : Nonempty Θ) [∀ θ, IsProbabilityMeasure (P θ)] (hdom : ∀ θ : Θ, P θ ≪ μ)
    (hm₁ : IsSufficientSigma P m₁) (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ m₀) :
    IsSufficientSigma P m₂ := by
  obtain ⟨θs, heq⟩ := exists_countable_equiv_probabilityMeasure P μ hΘ hdom
  rw [isSufficientSigma_iff_exists_isDensity_countableMixture m₂ P heq hm₂]
  have hd₁ := (isSufficientSigma_iff_exists_isDensity_countableMixture m₁ P heq hm₁.1).mp hm₁
  intro θ
  obtain ⟨g, hg_m₁, hg⟩ := hd₁ θ
  exact ⟨g, hg_m₁.mono hm₁₂ le_rfl, hg⟩

/-- **Neyman–Fisher Factorization Theorem (sufficiency direction)**: If a dominated statistical
model `P` (`P θ` having density `f θ` w.r.t. a `σ`-finite measure `μ`) satisfies
`f θ =ᵐ[μ] fun x ↦ g θ (T x) * h x` for measurable nonnegative `g θ : Y → ℝ` and `h : X → ℝ` and a
measurable statistic `T : X → Y`, then `T` is sufficient for `P`. -/
theorem isSufficientStat_of_factorization_ae {X Y Θ : Type*}
    {m₀ : MeasurableSpace X} [mY : MeasurableSpace Y]
    (P : Θ → Measure[m₀] X) (μ : Measure[m₀] X) [SigmaFinite μ]
    (hΘ : Nonempty Θ) [∀ θ, IsProbabilityMeasure (P θ)]
    {T : X → Y} (hT : Measurable T)
    {f : Θ → X → ℝ} (hf : ∀ θ, IsDensity (P θ) μ (f θ))
    {g : Θ → Y → ℝ} (hg_meas : ∀ θ, Measurable (g θ)) (hg_nn : ∀ θ y, 0 ≤ g θ y)
    {h : X → ℝ} (hh_meas : Measurable[m₀] h) (hh_nn : ∀ x, 0 ≤ h x)
    (hfac : ∀ θ, f θ =ᵐ[μ] fun x ↦ g θ (T x) * h x) :
    IsSufficientStat P T := by
  rw [isSufficientStat_iff_isSufficientSigma_comap]
  refine ⟨hT, ?_⟩
  have hdom : ∀ θ : Θ, P θ ≪ μ := fun θ ↦ (hf θ).absolutelyContinuous
  obtain ⟨θs, heq⟩ := exists_countable_equiv_probabilityMeasure P μ hΘ hdom
  rw [isSufficientSigma_iff_exists_isDensity_countableMixture (mY.comap T) P heq hT.comap_le]
  let mu0 : Measure[m₀] X := countableMixture P θs
  have _ : IsProbabilityMeasure mu0 := isProbabilityMeasure_countableMixture P θs
  let w : ℕ → ℝ≥0∞ := fun n ↦ (2 : ℝ≥0∞)⁻¹ ^ (n + 1)
  let G : Θ → X → ℝ≥0∞ := fun θ x ↦ ENNReal.ofReal (g θ (T x))
  let H : X → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (h x)
  have hG_m : ∀ θ, Measurable[mY.comap T] (G θ) := fun θ ↦
    ((hg_meas θ).ennreal_ofReal).comp (comap_measurable T)
  have hG_m0 : ∀ θ, Measurable[m₀] (G θ) := fun θ ↦ (hG_m θ).mono hT.comap_le le_rfl
  have hH_m0 : Measurable[m₀] H := hh_meas.ennreal_ofReal
  have hP_wd : ∀ θ, P θ = μ.withDensity (fun x ↦ G θ x * H x) := fun θ ↦ by
    refine (hf θ).withDensity_eq.trans (withDensity_congr_ae ?_)
    filter_upwards [hfac θ] with x hx
    rw [hx, ENNReal.ofReal_mul' (hh_nn x)]
  let S : X → ℝ≥0∞ := fun x ↦ ∑' n : ℕ, w n * G (θs n) x
  have hS_m : Measurable[mY.comap T] S := by
    let _ : MeasurableSpace X := mY.comap T
    exact Measurable.tsum fun n ↦ measurable_const.mul (hG_m (θs n))
  have hS_m0 : Measurable[m₀] S := hS_m.mono hT.comap_le le_rfl
  have hmu0_wd : mu0 = μ.withDensity (fun x ↦ S x * H x) := by
    ext E hE
    rw [countableMixture_apply, withDensity_apply _ hE]
    have h_pt : ∀ x, S x * H x = ∑' n : ℕ, w n * (G (θs n) x * H x) := fun x ↦ by
      rw [← ENNReal.tsum_mul_right]
      congr 1; ext n
      exact mul_assoc _ _ _
    simp_rw [h_pt]
    rw [lintegral_tsum (f := fun n x ↦ w n * (G (θs n) x * H x))
      (fun n ↦ ((measurable_const.mul ((hG_m0 (θs n)).mul hH_m0)).aemeasurable).restrict)]
    congr 1; ext n
    rw [lintegral_const_mul (w n) (f := fun a ↦ G (θs n) a * H a) ((hG_m0 (θs n)).mul hH_m0),
      hP_wd (θs n), withDensity_apply _ hE]
  have hS_zero_null : mu0 {x : X | S x = 0} = 0 := by
    have hm0_zero : MeasurableSet[m₀] {x : X | S x = 0} := hS_m0 (measurableSet_singleton 0)
    rw [hmu0_wd, withDensity_apply _ hm0_zero,
      lintegral_eq_zero_iff (f := fun x ↦ S x * H x) (hS_m0.mul hH_m0)]
    rw [EventuallyEq, ae_restrict_iff' hm0_zero]
    exact Eventually.of_forall fun x hx ↦ by
      have hx' : S x = 0 := Set.mem_ofPred_eq.mp hx
      simp [hx']
  have hS_top_null : mu0 {x : X | S x = ∞} = 0 := by
    have hm0_top : MeasurableSet[m₀] {x : X | S x = ∞} := hS_m0 (measurableSet_singleton ∞)
    have hfin : ∫⁻ x in {x : X | S x = ∞}, S x * H x ∂μ ≠ ∞ := by
      rw [← withDensity_apply _ hm0_top, ← hmu0_wd]
      exact measure_ne_top mu0 _
    have h_eq_zero : ∫⁻ x in {x : X | S x = ∞}, S x * H x ∂μ = 0 := by
      by_contra hne
      have hpos : 0 < ∫⁻ x in {x : X | S x = ∞}, S x * H x ∂μ := pos_iff_ne_zero.mpr hne
      have h_sub : ∫⁻ x in {x : X | S x = ∞}, S x * H x ∂μ =
          ∞ * μ ({x : X | S x = ∞} ∩ {x : X | H x ≠ 0}) := by
        have h_ind : ∀ x ∈ {x : X | S x = ∞},
            S x * H x = ({x : X | H x ≠ 0} : Set X).indicator (fun _ ↦ (∞ : ℝ≥0∞)) x := by
          intro x hx
          by_cases hHx : H x = 0
          · simp [hHx]
          · simp [hHx, Set.mem_ofPred_eq.mp hx, ENNReal.top_mul hHx]
        have h_H_ne : MeasurableSet[m₀] {x : X | H x ≠ 0} :=
          (hH_m0 (measurableSet_singleton 0)).compl
        rw [setLIntegral_congr_fun hm0_top h_ind, lintegral_indicator h_H_ne, lintegral_const,
          Measure.restrict_restrict h_H_ne, Measure.restrict_apply_univ, Set.inter_comm]
      rw [h_sub] at hfin hpos
      rcases eq_or_ne (μ ({x : X | S x = ∞} ∩ {x : X | H x ≠ 0})) 0 with hμ0 | hμ0
      · simp [hμ0] at hpos
      · exact hfin (ENNReal.top_mul hμ0)
    rw [hmu0_wd, withDensity_apply _ hm0_top, h_eq_zero]
  intro θ
  let q : X → ℝ := fun x ↦
    if S x = 0 ∨ S x = ∞ then 0 else g θ (T x) / (S x).toReal
  have hq_m : Measurable[mY.comap T] q := by
    have hset : MeasurableSet[mY.comap T] {x : X | S x = 0 ∨ S x = ∞} :=
      (hS_m (measurableSet_singleton 0)).union (hS_m (measurableSet_singleton ∞))
    refine Measurable.piecewise (m := mY.comap T) hset measurable_const ?_
    exact ((hg_meas θ).comp (comap_measurable T)).div hS_m.ennreal_toReal
  have hq_nn : ∀ x, 0 ≤ q x := fun x ↦ by
    dsimp only [q]
    split_ifs
    · exact le_rfl
    · exact div_nonneg (hg_nn θ (T x)) ENNReal.toReal_nonneg
  refine ⟨q, hq_m, hq_m.mono hT.comap_le le_rfl, hq_nn, ?_⟩
  ext E hE
  change P θ E = (mu0.withDensity (fun x ↦ ENNReal.ofReal (q x))) E
  rw [hP_wd θ, withDensity_apply _ hE, withDensity_apply _ hE, hmu0_wd,
    setLIntegral_withDensity_eq_setLIntegral_mul μ (f := fun x ↦ S x * H x)
      (g := fun x ↦ ENNReal.ofReal (q x)) (hS_m0.mul hH_m0)
      ((hq_m.mono hT.comap_le le_rfl).ennreal_ofReal) hE]
  have hbad_meas : MeasurableSet[m₀] {x : X | S x = 0 ∨ S x = ∞} :=
    (hS_m0 (measurableSet_singleton 0)).union (hS_m0 (measurableSet_singleton ∞))
  have hmu0_bad : mu0 {x : X | S x = 0 ∨ S x = ∞} = 0 :=
    measure_union_null hS_zero_null hS_top_null
  have hP_bad : P θ {x : X | S x = 0 ∨ S x = ∞} = 0 :=
    (modelEquivMeasure_countableMixture heq).1 _ hbad_meas hmu0_bad θ
  rw [hP_wd θ, withDensity_apply _ hbad_meas,
    lintegral_eq_zero_iff (f := fun x ↦ G θ x * H x) ((hG_m0 θ).mul hH_m0)] at hP_bad
  have h_ae_good : ∀ᵐ x ∂μ, S x = 0 ∨ S x = ∞ → G θ x * H x = 0 := by
    have h1 : ∀ᵐ x ∂μ.restrict {x : X | S x = 0 ∨ S x = ∞}, G θ x * H x = 0 := hP_bad
    rwa [ae_restrict_iff' hbad_meas] at h1
  refine setLIntegral_congr_fun_ae hE ?_
  filter_upwards [h_ae_good] with x hx _
  change G θ x * H x = (S x * H x) * ENNReal.ofReal (q x)
  dsimp only [q]
  split_ifs with hbad
  · rw [hx hbad, ENNReal.ofReal_zero, mul_zero]
  · push Not at hbad
    obtain ⟨hS0, hStop⟩ := hbad
    rw [ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos hS0 hStop),
      ENNReal.ofReal_toReal hStop]
    change G θ x * H x = S x * H x * (G θ x / S x)
    rw [mul_comm (S x) (H x), mul_assoc, ENNReal.mul_div_cancel hS0 hStop, mul_comm]

/-- Pointwise Neyman–Fisher Factorization Theorem (sufficiency direction). -/
theorem isSufficientStat_of_factorization {X Y Θ : Type*}
    {m₀ : MeasurableSpace X} [MeasurableSpace Y]
    (P : Θ → Measure[m₀] X) (μ : Measure[m₀] X) [SigmaFinite μ]
    (hΘ : Nonempty Θ) [∀ θ, IsProbabilityMeasure (P θ)]
    {T : X → Y} (hT : Measurable T)
    {f : Θ → X → ℝ} (hf : ∀ θ, IsDensity (P θ) μ (f θ))
    {g : Θ → Y → ℝ} (hg_meas : ∀ θ, Measurable (g θ)) (hg_nn : ∀ θ y, 0 ≤ g θ y)
    {h : X → ℝ} (hh_meas : Measurable[m₀] h) (hh_nn : ∀ x, 0 ≤ h x)
    (hfac : ∀ θ x, f θ x = g θ (T x) * h x) :
    IsSufficientStat P T :=
  isSufficientStat_of_factorization_ae P μ hΘ hT hf hg_meas hg_nn hh_meas hh_nn
    (fun θ ↦ Eventually.of_forall (hfac θ))

/-- Reparametrizing a statistical model preserves sufficiency of a statistic. -/
theorem IsSufficientStat.comp_param {X Y Θ₁ Θ₂ : Type*} {m₀ : MeasurableSpace X}
    [MeasurableSpace Y] {P : Θ₂ → Measure[m₀] X} {T : X → Y}
    (hT : IsSufficientStat P T) (φ : Θ₁ → Θ₂) :
    IsSufficientStat (P ∘ φ) T := by
  refine ⟨hT.1, fun E hE ↦ ?_⟩
  obtain ⟨κ, hκ, hcond⟩ := hT.2 E hE
  exact ⟨κ, hκ, fun θ₁ ↦ hcond (φ θ₁)⟩

/-- **A.e. invariance of sufficiency** (under a dominated model): if `T` is sufficient for `P`,
`T'` is measurable, and `T =ᵐ[P θ] h ∘ T'` for some measurable `h` and all `θ`, then `T'` is
sufficient for `P`. -/
theorem IsSufficientStat.of_ae_eq_comp {X Y Y' Θ : Type*}
    {m₀ : MeasurableSpace X} [mY : MeasurableSpace Y] [mY' : MeasurableSpace Y']
    {P : Θ → Measure[m₀] X} (μ : Measure[m₀] X) [SigmaFinite μ]
    (hΘ : Nonempty Θ) [∀ θ, IsProbabilityMeasure (P θ)] (hdom : ∀ θ : Θ, P θ ≪ μ)
    {T : X → Y} {T' : X → Y'} (hT : IsSufficientStat P T) (hT' : Measurable T')
    {h : Y' → Y} (hh : Measurable h) (hae : ∀ θ : Θ, T =ᵐ[P θ] (h ∘ T')) :
    IsSufficientStat P T' := by
  rw [isSufficientStat_iff_isSufficientSigma_comap] at hT ⊢
  refine ⟨hT', ?_⟩
  obtain ⟨θs, heq⟩ := exists_countable_equiv_probabilityMeasure P μ hΘ hdom
  rw [isSufficientSigma_iff_exists_isDensity_countableMixture (mY'.comap T') P heq hT'.comap_le]
  have hdT :=
    (isSufficientSigma_iff_exists_isDensity_countableMixture (mY.comap T) P heq
      hT.1.comap_le).mp hT.2
  let mu0 : Measure[m₀] X := countableMixture P θs
  have hmeq : ModelEquivMeasure P mu0 := modelEquivMeasure_countableMixture heq
  intro θ
  obtain ⟨g, hg_m, hg⟩ := hdT θ
  obtain ⟨φ, hφ, rfl⟩ := MeasurableSpace.comap_le_comap_iff_exists_measurable_comp.mp
    (measurable_iff_comap_le.mp hg_m)
  let g' : X → ℝ := fun x ↦ max 0 (φ (h (T' x)))
  have hg'_m : Measurable[mY'.comap T'] g' :=
    measurable_const.max ((hφ.comp hh).comp (comap_measurable T'))
  have hg'_nn : ∀ x, 0 ≤ g' x := fun x ↦ le_max_left 0 _
  have hae_mu0 : (φ ∘ T) =ᵐ[mu0] g' := by
    have h_pt : ∀ θ', (φ ∘ T) =ᵐ[P θ'] g' := fun θ' ↦ by
      filter_upwards [hae θ'] with x hx
      have hnn := hg.nonneg x
      have hx' : T x = h (T' x) := hx
      dsimp only [Function.comp_apply, g'] at hnn ⊢
      rw [← hx', max_eq_right hnn]
    have hm_ne : MeasurableSet[m₀] {x : X | (φ ∘ T) x ≠ g' x} :=
      (((hφ.comp hT.1).prodMk (hg'_m.mono hT'.comap_le le_rfl)) measurableSet_diagonal).compl
    rw [EventuallyEq, ae_iff]
    exact hmeq.2 _ hm_ne fun θ' ↦ by simpa [EventuallyEq, ae_iff] using h_pt θ'
  exact ⟨g', hg'_m, hg.congr_ae (hg'_m.mono hT'.comap_le le_rfl) hg'_nn hae_mu0⟩

/-- If `T` is sufficient for a dominated statistical model `P`, `T'` is measurable, and
`T =ᵐ[P θ] T'` for all `θ`, then `T'` is also sufficient for `P`. -/
theorem IsSufficientStat.congr_ae {X Y Θ : Type*}
    {m₀ : MeasurableSpace X} [MeasurableSpace Y]
    {P : Θ → Measure[m₀] X} (μ : Measure[m₀] X) [SigmaFinite μ]
    (hΘ : Nonempty Θ) [∀ θ, IsProbabilityMeasure (P θ)] (hdom : ∀ θ : Θ, P θ ≪ μ)
    {T T' : X → Y} (hT : IsSufficientStat P T) (hT' : Measurable T')
    (hae : ∀ θ : Θ, T =ᵐ[P θ] T') :
    IsSufficientStat P T' :=
  hT.of_ae_eq_comp μ hΘ hdom hT' measurable_id hae

/-- If `T` is minimal sufficient for `P`, `T'` is sufficient for `P`, and `T' =ᵐ[P θ] h ∘ T` for
some measurable `h` and all `θ`, then `T'` is minimal sufficient for `P`. -/
theorem IsMinimalSufficientStat.of_ae_eq_comp {X Y Y' Θ : Type*}
    {m₀ : MeasurableSpace X} [MeasurableSpace Y] [MeasurableSpace Y']
    {P : Θ → Measure[m₀] X} {T : X → Y} {T' : X → Y'}
    (hT : IsMinimalSufficientStat P T) (hT'_suff : IsSufficientStat P T')
    {h : Y → Y'} (hh : Measurable h) (hae : ∀ θ : Θ, T' =ᵐ[P θ] (h ∘ T)) :
    IsMinimalSufficientStat P T' := by
  refine ⟨hT'_suff, fun {S} _ U hU ↦ ?_⟩
  obtain ⟨f, hf, hf_ae⟩ := hT.2 U hU
  refine ⟨h ∘ f, hh.comp hf, fun θ ↦ ?_⟩
  filter_upwards [hae θ, hf_ae θ] with x hx1 hx2
  simp [hx1, hx2]

/-- If `T` is minimal sufficient for a dominated statistical model `P`, `T'` is measurable, and
`T =ᵐ[P θ] T'` for all `θ`, then `T'` is minimal sufficient for `P`. -/
theorem IsMinimalSufficientStat.of_ae_eq {X : Type u₁} {Y : Type u₂} {Θ : Type u₃}
    {m₀ : MeasurableSpace X} [MeasurableSpace Y]
    {P : Θ → Measure[m₀] X} (μ : Measure[m₀] X) [SigmaFinite μ]
    (hΘ : Nonempty Θ) [∀ θ, IsProbabilityMeasure (P θ)] (hdom : ∀ θ : Θ, P θ ≪ μ)
    {T T' : X → Y} (hT : IsMinimalSufficientStat P T) (hT' : Measurable T')
    (hae : ∀ θ : Θ, T =ᵐ[P θ] T') :
    IsMinimalSufficientStat P T' :=
  hT.of_ae_eq_comp (hT.1.congr_ae μ hΘ hdom hT' hae) measurable_id (fun θ ↦ (hae θ).symm)

end HalmosSavageAndSufficiency

/-! ### Order-Statistic Tuples on `Fin n → ℝ` -/

section OrderStatistics

/-- The vector of order statistics `(x_{(1)}, …, x_{(n)})` on `Fin n → ℝ`, defined via
`x ∘ Tuple.sort x`. -/
noncomputable def orderStats (n : ℕ) (x : Fin n → ℝ) : Fin n → ℝ :=
  x ∘ Tuple.sort x

/-- Definitional unfolding of `orderStats`. -/
theorem orderStats_def (n : ℕ) (x : Fin n → ℝ) :
    orderStats n x = x ∘ Tuple.sort x :=
  rfl

/-- Coordinate application of `orderStats`. -/
@[simp, grind =]
theorem orderStats_apply (n : ℕ) (x : Fin n → ℝ) (i : Fin n) :
    orderStats n x i = x (Tuple.sort x i) :=
  rfl

/-- `orderStats n x` is monotone in the index `i : Fin n`. -/
theorem monotone_orderStats (n : ℕ) (x : Fin n → ℝ) :
    Monotone (orderStats n x) :=
  Tuple.monotone_sort x

/-- `orderStats n` is invariant under coordinate permutations `σ : Equiv.Perm (Fin n)`. -/
theorem orderStats_comp_perm {n : ℕ} (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    orderStats n (x ∘ σ) = orderStats n x :=
  Tuple.comp_perm_comp_sort_eq_comp_sort

/-- Two vectors in `Fin n → ℝ` have equal `orderStats` if and only if one is a coordinate
permutation of the other (`∃ σ : Equiv.Perm (Fin n), y = x ∘ σ`). -/
theorem orderStats_eq_iff_exists_perm {n : ℕ} {x y : Fin n → ℝ} :
    orderStats n x = orderStats n y ↔ ∃ σ : Equiv.Perm (Fin n), y = x ∘ σ := by
  constructor
  · intro h
    refine ⟨Tuple.sort x * (Tuple.sort y)⁻¹, ?_⟩
    ext i
    have hi := congr_fun h ((Tuple.sort y)⁻¹ i)
    simpa [orderStats_apply, Equiv.Perm.mul_apply] using hi.symm
  · rintro ⟨σ, rfl⟩
    exact (orderStats_comp_perm x σ).symm

/-- Multiset characterization of `orderStats`: `orderStats n x = orderStats n y` iff
`(List.ofFn x : Multiset ℝ) = (List.ofFn y : Multiset ℝ)`. -/
theorem orderStats_eq_iff_multiset_eq {n : ℕ} {x y : Fin n → ℝ} :
    orderStats n x = orderStats n y ↔
      (List.ofFn x : Multiset ℝ) = (List.ofFn y : Multiset ℝ) := by
  constructor
  · intro h
    obtain ⟨σ, rfl⟩ := orderStats_eq_iff_exists_perm.mp h
    exact (Multiset.coe_eq_coe.mpr (σ.ofFn_comp_perm x)).symm
  · intro h
    have hperm : List.Perm (List.ofFn (x ∘ Tuple.sort x)) (List.ofFn (y ∘ Tuple.sort y)) :=
      ((Tuple.sort x).ofFn_comp_perm x).trans
        ((Multiset.coe_eq_coe.mp h).trans ((Tuple.sort y).ofFn_comp_perm y).symm)
    exact List.ofFn_injective <| hperm.eq_of_pairwise'
      (Tuple.monotone_sort x).sortedLE_ofFn.pairwise
      (Tuple.monotone_sort y).sortedLE_ofFn.pairwise

/-- Explicit minimax formula for the `k`-th order statistic: `orderStats n x k` is the minimum
over `(k.1 + 1)`-element subsets `s : Finset (Fin n)` of the maximum of `x` on `s`. -/
private lemma orderStats_eq_inf_sup {n : ℕ} (_ : Fin n → ℝ) (k : Fin n) :
    ∃ (S : Finset {s : Finset (Fin n) // s.Nonempty}) (hS : S.Nonempty),
      ∀ y : Fin n → ℝ,
        orderStats n y k = S.inf' hS (fun s ↦ s.1.sup' s.2 y) := by
  classical
  let A : Finset (Finset (Fin n)) :=
    Finset.univ.filter (fun s : Finset (Fin n) ↦ s.card = k.1 + 1)
  let toNonempty : {s : Finset (Fin n) // s ∈ A} → {s : Finset (Fin n) // s.Nonempty} :=
    fun s ↦ ⟨s.1, Finset.card_pos.mp (by rw [(Finset.mem_filter.mp s.2).2]; omega)⟩
  let S : Finset {s : Finset (Fin n) // s.Nonempty} := A.attach.image toNonempty
  let s₀ : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ i ≤ k)
  have hs₀_card : s₀.card = k.1 + 1 := by
    have heq : s₀ = Finset.Iic k := by ext i; simp [s₀]
    rw [heq, Fin.card_Iic]
  have hs₀_A : s₀ ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs₀_card⟩
  have hS_ne : S.Nonempty :=
    ⟨toNonempty ⟨s₀, hs₀_A⟩, Finset.mem_image.mpr ⟨⟨s₀, hs₀_A⟩, Finset.mem_attach _ _, rfl⟩⟩
  refine ⟨S, hS_ne, fun y ↦ ?_⟩
  let σ := Tuple.sort y
  have hmono : Monotone (y ∘ σ) := Tuple.monotone_sort y
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' (α := ℝ) hS_ne _ ?_
    rintro ⟨s, hs_ne⟩ hsS
    obtain ⟨⟨s', hs'_A⟩, _, h_eq⟩ := Finset.mem_image.mp hsS
    have hs_card : s.card = k.1 + 1 := by
      have : s = s' := congrArg Subtype.val h_eq.symm
      rw [this]
      exact (Finset.mem_filter.mp hs'_A).2
    let B : Finset (Fin n) := (Finset.Iio k).map σ.toEmbedding
    have hB_card : B.card = k.1 := by simp [B]
    have h_not_sub : ¬ s ⊆ B := by
      intro hsub
      have hle := Finset.card_le_card hsub
      omega
    obtain ⟨j, hjs, hjB⟩ := Finset.not_subset.mp h_not_sub
    have hk_le : k ≤ σ.symm j := by
      by_contra hlt
      push Not at hlt
      apply hjB
      simp only [B, Finset.mem_map, Finset.mem_Iio, Equiv.toEmbedding_apply]
      exact ⟨σ.symm j, hlt, σ.apply_symm_apply j⟩
    have hy_le : y (σ k) ≤ y j := by
      simpa using hmono hk_le
    exact hy_le.trans (Finset.le_sup' (α := ℝ) y hjs)
  · let sw : Finset (Fin n) := (Finset.Iic k).map σ.toEmbedding
    have hsw_card : sw.card = k.1 + 1 := by simp [sw, Fin.card_Iic]
    have hsw_ne : sw.Nonempty := Finset.card_pos.mp (by omega)
    have hsw_A : sw ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsw_card⟩
    have hsw_S : toNonempty ⟨sw, hsw_A⟩ ∈ S :=
      Finset.mem_image.mpr ⟨⟨sw, hsw_A⟩, Finset.mem_attach _ _, rfl⟩
    refine (Finset.inf'_le _ hsw_S).trans ?_
    refine Finset.sup'_le hsw_ne _ ?_
    intro j hj
    simp only [sw, Finset.mem_map, Finset.mem_Iic, Equiv.toEmbedding_apply] at hj
    obtain ⟨i, hik, rfl⟩ := hj
    exact hmono hik

/-- The order-statistic map `orderStats n : (Fin n → ℝ) → (Fin n → ℝ)` is continuous. -/
theorem continuous_orderStats (n : ℕ) :
    Continuous (orderStats n) := by
  refine continuous_pi fun k ↦ ?_
  obtain ⟨S, hS, hformula⟩ := orderStats_eq_inf_sup (fun _ : Fin n ↦ (0 : ℝ)) k
  have hfun : (fun y : Fin n → ℝ ↦ orderStats n y k) =
      fun y ↦ S.inf' hS (fun s ↦ s.1.sup' s.2 y) :=
    funext hformula
  rw [hfun]
  refine Continuous.finset_inf'_apply hS fun s _ ↦ ?_
  exact Continuous.finset_sup'_apply s.2 fun i _ ↦ continuous_apply i

/-- The order-statistic map `orderStats n : (Fin n → ℝ) → (Fin n → ℝ)` is measurable. -/
theorem measurable_orderStats (n : ℕ) :
    Measurable (orderStats n) :=
  (continuous_orderStats n).measurable

/-- The sample minimum `x_{(1)} = orderStats (n + 1) x 0` on `Fin (n + 1) → ℝ`. -/
noncomputable def minOrderStat (n : ℕ) (x : Fin (n + 1) → ℝ) : ℝ :=
  orderStats (n + 1) x 0

/-- Definitional unfolding of `minOrderStat`. -/
theorem minOrderStat_def (n : ℕ) (x : Fin (n + 1) → ℝ) :
    minOrderStat n x = orderStats (n + 1) x 0 :=
  rfl

/-- Application lemma for `minOrderStat`. -/
@[simp, grind =]
theorem minOrderStat_apply (n : ℕ) (x : Fin (n + 1) → ℝ) :
    minOrderStat n x = x (Tuple.sort x 0) :=
  rfl

/-- The sample maximum `x_{(n+1)} = orderStats (n + 1) x (Fin.last n)` on `Fin (n + 1) → ℝ`. -/
noncomputable def maxOrderStat (n : ℕ) (x : Fin (n + 1) → ℝ) : ℝ :=
  orderStats (n + 1) x (Fin.last n)

/-- Definitional unfolding of `maxOrderStat`. -/
theorem maxOrderStat_def (n : ℕ) (x : Fin (n + 1) → ℝ) :
    maxOrderStat n x = orderStats (n + 1) x (Fin.last n) :=
  rfl

/-- Application lemma for `maxOrderStat`. -/
@[simp, grind =]
theorem maxOrderStat_apply (n : ℕ) (x : Fin (n + 1) → ℝ) :
    maxOrderStat n x = x (Tuple.sort x (Fin.last n)) :=
  rfl

/-- `minOrderStat n` is measurable. -/
theorem measurable_minOrderStat (n : ℕ) : Measurable (minOrderStat n) :=
  (continuous_apply 0).measurable.comp (measurable_orderStats (n + 1))

/-- `maxOrderStat n` is measurable. -/
theorem measurable_maxOrderStat (n : ℕ) : Measurable (maxOrderStat n) :=
  (continuous_apply (Fin.last n)).measurable.comp (measurable_orderStats (n + 1))

/-- `minOrderStat n x` is less than or equal to every coordinate `x i`. -/
theorem minOrderStat_le (n : ℕ) (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    minOrderStat n x ≤ x i := by
  have h := Tuple.monotone_sort x (Fin.zero_le ((Tuple.sort x).symm i))
  simpa [minOrderStat_apply] using h

/-- `c ≤ minOrderStat n x` if and only if `c ≤ x i` for all `i`. -/
theorem le_minOrderStat_iff {n : ℕ} {x : Fin (n + 1) → ℝ} {c : ℝ} :
    c ≤ minOrderStat n x ↔ ∀ i : Fin (n + 1), c ≤ x i :=
  ⟨fun hc i ↦ hc.trans (minOrderStat_le n x i), fun h ↦ h (Tuple.sort x 0)⟩

/-- Every coordinate `x i` is less than or equal to `maxOrderStat n x`. -/
theorem le_maxOrderStat (n : ℕ) (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    x i ≤ maxOrderStat n x := by
  have h := Tuple.monotone_sort x (Fin.le_last ((Tuple.sort x).symm i))
  simpa [maxOrderStat_apply] using h

/-- `maxOrderStat n x ≤ c` if and only if `x i ≤ c` for all `i`. -/
theorem maxOrderStat_le_iff {n : ℕ} {x : Fin (n + 1) → ℝ} {c : ℝ} :
    maxOrderStat n x ≤ c ↔ ∀ i : Fin (n + 1), x i ≤ c :=
  ⟨fun hc i ↦ (le_maxOrderStat n x i).trans hc, fun h ↦ h (Tuple.sort x (Fin.last n))⟩

/-- `minOrderStat n x ≤ maxOrderStat n x` for every sample `x : Fin (n + 1) → ℝ`. -/
theorem minOrderStat_le_maxOrderStat (n : ℕ) (x : Fin (n + 1) → ℝ) :
    minOrderStat n x ≤ maxOrderStat n x :=
  minOrderStat_le n x (Tuple.sort x (Fin.last n))

end OrderStatistics

end Papers.arxiv_2603_10288
