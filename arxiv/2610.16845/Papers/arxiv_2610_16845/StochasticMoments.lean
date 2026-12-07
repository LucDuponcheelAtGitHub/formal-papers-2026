module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Larsson, "Feature Normalization under
   Finite Training Budgets", arXiv:2610.16845 (v1), https://arxiv.org/abs/2610.16845. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_16845.StochasticVariance
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.ConditionalExpectation
import TauCeti.Probability.Independence.InfinitePi

/-!
# Stochastic Moments, Realization, and Oracle Distribution Invariance

Probabilistic realization and exact deterministic moment equivalences for `arXiv:2610.16845v1`
under standard Lean axioms (re-exporting `StochasticDecomposition` and `StochasticVariance`):

1. Concrete realization (`exists_isFreshBinarySGD`) of `IsFreshBinarySGD` on an infinite product
   probability space via `Measure.infinitePi`, plus pathwise global rescaling invariance and
   `rareStepIterate` / `sgdIterate` parameterizations.
2. Exact diagonal moment recurrence `coord_second_moments_eq_momentPair`, deterministic risk
   equivalences, sign and distribution invariance, Cauchy-Schwarz cross-moment bound, and
   nonnegativity, monotonicity, homogeneity, and row-sum contractions.

## Source correspondence

* `sec:conference-setting` (`main.tex` lines 240–360), `eq:conference-decomposition` (line 310),
  `eq:predictive-moments` (`main.tex` lines 828–864), and `sec:variance-decomposition`
  (`main.tex` lines 1811–1828) of `arXiv:2610.16845v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_16845

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal Matrix

/-! ### 1. Concrete Probability Space Realization & Rate Parameterizations -/

section RealizationAndRates

private lemma integral_id_bernoulli (x y : ℝ) (p : unitInterval) :
    ∫ z, z ∂(bernoulliMeasure x y p) = (p : ℝ) * x + (1 - (p : ℝ)) * y := by
  simpa [smul_eq_mul] using integral_bernoulliMeasure x y p (id : ℝ → ℝ)

private lemma integral_sq_bernoulli (x y : ℝ) (p : unitInterval) :
    ∫ z, z ^ 2 ∂(bernoulliMeasure x y p) = (p : ℝ) * x ^ 2 + (1 - (p : ℝ)) * y ^ 2 := by
  simpa [smul_eq_mul] using integral_bernoulliMeasure x y p (fun z : ℝ ↦ z ^ 2)

/-- Explicit construction of a probability space and independent fresh-observation stream
satisfying `IsFreshBinarySGD` for every `0 < q < 1 / 2` and `0 ≤ σSq`. -/
theorem exists_isFreshBinarySGD {q σSq : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) (hσ : 0 ≤ σSq) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (I J ε : ℕ → Ω → ℝ) (ITest JTest : Ω → ℝ),
      IsFreshBinarySGD P I J ε ITest JTest q σSq := by
  let pHalf : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let pRare : unitInterval := ⟨q, hq0.le, by linarith⟩
  let μI := bernoulliMeasure (1 : ℝ) 0 pHalf
  let μJ := bernoulliMeasure (1 : ℝ) 0 pRare
  let με := bernoulliMeasure (Real.sqrt σSq) (-Real.sqrt σSq) pHalf
  let μStep := (μI.prod μJ).prod με
  let Ω := Option ℕ → (ℝ × ℝ) × ℝ
  let P : Measure Ω := Measure.infinitePi (fun _ : Option ℕ ↦ μStep)
  let I : ℕ → Ω → ℝ := fun k ω ↦ (ω (some k)).1.1
  let J : ℕ → Ω → ℝ := fun k ω ↦ (ω (some k)).1.2
  let ε : ℕ → Ω → ℝ := fun k ω ↦ (ω (some k)).2
  let ITest : Ω → ℝ := fun ω ↦ (ω none).1.1
  let JTest : Ω → ℝ := fun ω ↦ (ω none).1.2
  have hEval : ∀ idx : Option ℕ, HasLaw (fun ω : Ω ↦ ω idx) μStep P := fun idx ↦
    ⟨(measurable_pi_apply idx).aemeasurable, Measure.infinitePi_map_eval _ idx⟩
  have hPair : ∀ idx : Option ℕ, HasLaw (fun ω : Ω ↦ (ω idx).1) (μI.prod μJ) P :=
    fun idx ↦ measurePreserving_fst.comp_hasLaw (hEval idx)
  have hFst : ∀ idx : Option ℕ, HasLaw (fun ω : Ω ↦ (ω idx).1.1) μI P := fun idx ↦
    measurePreserving_fst.comp_hasLaw (hPair idx)
  have hSnd : ∀ idx : Option ℕ, HasLaw (fun ω : Ω ↦ (ω idx).1.2) μJ P := fun idx ↦
    measurePreserving_snd.comp_hasLaw (hPair idx)
  have hEps : ∀ k : ℕ, HasLaw (ε k) με P := fun k ↦
    measurePreserving_snd.comp_hasLaw (hEval (some k))
  have hIJ : ∀ idx : Option ℕ,
      IndepFun (fun ω : Ω ↦ (ω idx).1.1) (fun ω : Ω ↦ (ω idx).1.2) P := fun idx ↦
    (indepFun_iff_hasLaw_prodMk_prod (hFst idx) (hSnd idx)).mpr (hPair idx)
  have hmI : ∀ k, Measurable (I k) := fun k ↦
    measurable_fst.comp (measurable_fst.comp (measurable_pi_apply (some k)))
  have hmJ : ∀ k, Measurable (J k) := fun k ↦
    measurable_snd.comp (measurable_fst.comp (measurable_pi_apply (some k)))
  have hmε : ∀ k, Measurable (ε k) := fun k ↦ measurable_snd.comp (measurable_pi_apply (some k))
  have hMeasFeat := measurable_centeredFeature hmI hmJ q
  have hIndepFN : ∀ k : ℕ, IndepFun (centeredFeature q I J k) (ε k) P := fun k ↦ by
    have h1 : IndepFun (fun ω : Ω ↦ (I k ω, J k ω)) (ε k) P :=
      (indepFun_iff_hasLaw_prodMk_prod (hPair (some k)) (hEps k)).mpr (hEval (some k))
    have hφ : Measurable (fun p : ℝ × ℝ ↦ (![p.1 - 1 / 2, p.2 - q] : Fin 2 → ℝ)) := by
      rw [measurable_pi_iff]; intro i; fin_cases i <;> dsimp <;> fun_prop
    have hcomp : ((fun p : ℝ × ℝ ↦ (![p.1 - 1 / 2, p.2 - q] : Fin 2 → ℝ)) ∘
        fun ω ↦ (I k ω, J k ω)) = centeredFeature q I J k := by
      ext ω i; fin_cases i <;> simp [centeredFeature_zero, centeredFeature_one]
    rw [← hcomp]; exact h1.comp hφ measurable_id
  refine ⟨Ω, inferInstance, P, inferInstance, I, J, ε, ITest, JTest, ?_⟩
  refine
    { hq_pos := hq0, hq_lt := hq1, hσSq_nonneg := hσ
      measurable_I := hmI, measurable_J := hmJ, measurable_ε := hmε
      measurable_ITest := measurable_fst.comp (measurable_fst.comp (measurable_pi_apply none))
      measurable_JTest := measurable_snd.comp (measurable_fst.comp (measurable_pi_apply none))
      hasLaw_I := fun k ↦ hFst (some k), hasLaw_J := fun k ↦ hSnd (some k)
      indep_IJ := fun k ↦ hIJ (some k)
      memLp_ε := fun k ↦ by
        rw [memLp_two_iff_integrable_sq (hmε k).aestronglyMeasurable]
        exact (hEps k).integrable_comp (integrable_bernoulliMeasure _ _ _ fun x : ℝ ↦ x ^ 2)
      condExp_ε := fun k ↦ by
        have hce := MeasureTheory.condExp_indep_eq (hmε k).comap_le (hMeasFeat k).comap_le
          (Measurable.of_comap_le le_rfl).stronglyMeasurable (hIndepFN k).symm
        have hint : ∫ ω, ε k ω ∂P = 0 := by
          rw [(hEps k).integral_eq, integral_id_bernoulli]
          change (1 / 2 : ℝ) * Real.sqrt σSq + (1 - 1 / 2) * (-Real.sqrt σSq) = 0; ring
        filter_upwards [hce] with ω hω; rw [hω, hint]; rfl
      condExp_ε_sq := fun k ↦ by
        have hce := MeasureTheory.condExp_indep_eq ((hmε k).pow_const 2).comap_le
          (hMeasFeat k).comap_le (Measurable.of_comap_le le_rfl).stronglyMeasurable
          ((hIndepFN k).comp measurable_id (by fun_prop : Measurable fun x : ℝ ↦ x ^ 2)).symm
        have hint : ∫ ω, ε k ω ^ 2 ∂P = σSq := by
          have hcomp := (hEps k).integral_comp (f := fun x : ℝ ↦ x ^ 2)
            (by fun_prop : Continuous fun x : ℝ ↦ x ^ 2).aestronglyMeasurable
          dsimp [Function.comp_def] at hcomp; rw [hcomp, integral_sq_bernoulli]
          change (1 / 2 : ℝ) * (Real.sqrt σSq) ^ 2 + (1 - 1 / 2) * (-Real.sqrt σSq) ^ 2 = σSq
          rw [neg_sq, Real.sq_sqrt hσ]; ring
        filter_upwards [hce] with ω hω; rw [hω, hint]
      indep_obs := ((TauCeti.Probability.iIndepFun_eval_infinitePi
        (fun _ : Option ℕ ↦ μStep)).precomp (Option.some_injective (α := ℕ))).comp
        (fun _ z ↦ (z.1.1, z.1.2, z.2)) (fun _ ↦ by fun_prop)
      hasLaw_ITest := hFst none, hasLaw_JTest := hSnd none, indep_test := hIJ none
      indep_test_train := by
        let S : Set (Option ℕ) := {none}
        let T : Set (Option ℕ) := Set.range Option.some
        have hST : Disjoint S T := by
          rw [Set.disjoint_singleton_left]; rintro ⟨k, hk⟩; cases hk
        have hφ : Measurable (fun z : (i : S) → (ℝ × ℝ) × ℝ ↦
            ((z ⟨none, rfl⟩).1.1, (z ⟨none, rfl⟩).1.2)) := by
          have hev : Measurable (fun z : (i : S) → (ℝ × ℝ) × ℝ ↦ z ⟨none, rfl⟩) :=
            measurable_pi_apply _
          fun_prop
        have hψ : Measurable (fun z : (i : T) → (ℝ × ℝ) × ℝ ↦ fun k : ℕ ↦
            ((z ⟨some k, k, rfl⟩).1.1, (z ⟨some k, k, rfl⟩).1.2,
              (z ⟨some k, k, rfl⟩).2)) := by
          rw [measurable_pi_iff]; intro k
          have hev : Measurable (fun z : (i : T) → (ℝ × ℝ) × ℝ ↦ z ⟨some k, k, rfl⟩) :=
            measurable_pi_apply _
          fun_prop
        exact (TauCeti.Probability.indepFun_domRestrict_infinitePi
          (fun _ : Option ℕ ↦ μStep) hST).comp hφ hψ }

/-- `sgdIterate` coincides pathwise with `diagStepIterate` for `d_j = η s_j⁻²`. -/
theorem sgdIterate_eq_diagStepIterate {Ω : Type*} (sScale : Fin 2 → ℝ) (η q : ℝ)
    (I J ε : ℕ → Ω → ℝ) (βStar : Fin 2 → ℝ) (k : ℕ) (ω : Ω) (j : Fin 2) :
    sgdIterate sScale η q I J ε βStar k ω j =
      diagStepIterate (fun i ↦ η * ((sScale i)⁻¹ ^ 2)) q I J ε βStar k ω j := by
  induction k generalizing j with
  | zero => simp
  | succ k ih => rw [sgdIterate_succ, diagStepIterate_succ, ih 0, ih 1, ih j]

/-- Replacing `S` by `g S` (`g ≠ 0`) and `η` by `g² η` leaves every `sgdIterate` unchanged. -/
theorem sgdIterate_global_rescale {Ω : Type*} (sScale : Fin 2 → ℝ) (η q g : ℝ) (hg : g ≠ 0)
    (I J ε : ℕ → Ω → ℝ) (βStar : Fin 2 → ℝ) (k : ℕ) (ω : Ω) (j : Fin 2) :
    sgdIterate (fun i ↦ g * sScale i) (g ^ 2 * η) q I J ε βStar k ω j =
      sgdIterate sScale η q I J ε βStar k ω j := by
  rw [sgdIterate_eq_diagStepIterate, sgdIterate_eq_diagStepIterate]
  have hd : (fun i : Fin 2 ↦ g ^ 2 * η * ((g * sScale i)⁻¹ ^ 2)) =
      (fun i : Fin 2 ↦ η * ((sScale i)⁻¹ ^ 2)) := by
    ext i; rw [mul_inv, mul_pow]
    calc g ^ 2 * η * (g⁻¹ ^ 2 * (sScale i)⁻¹ ^ 2)
        = (g * g⁻¹) ^ 2 * (η * (sScale i)⁻¹ ^ 2) := by ring
      _ = η * (sScale i)⁻¹ ^ 2 := by rw [mul_inv_cancel₀ hg]; ring
  rw [hd]

/-- Unscaled rare-step parameterization `rareStepIterate .unscaled` equals `sgdIterate` with
unit feature scales `![1, 1]` and learning rate `η = α`. -/
theorem rareStepIterate_unscaled_eq_sgdIterate {Ω : Type*} (α q : ℝ)
    (I J ε : ℕ → Ω → ℝ) (βStar : Fin 2 → ℝ) (k : ℕ) (ω : Ω) (j : Fin 2) :
    rareStepIterate .unscaled α q I J ε βStar k ω j =
      sgdIterate ![1, 1] α q I J ε βStar k ω j := by
  rw [rareStepIterate_def, sgdIterate_eq_diagStepIterate]
  have hd : rareStepDiag q α .unscaled = fun i : Fin 2 ↦ α * ((![(1 : ℝ), 1] i)⁻¹ ^ 2) := by
    ext i; fin_cases i <;> simp
  rw [hd]

/-- Standard-deviation rare-step parameterization `rareStepIterate .standardized` equals
`sgdIterate` with standard-deviation scales `![1 / 2, √(rareVar q)]` and `η = rareVar q * α`. -/
theorem rareStepIterate_standardized_eq_sgdIterate {Ω : Type*} (α : ℝ) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (I J ε : ℕ → Ω → ℝ) (βStar : Fin 2 → ℝ)
    (k : ℕ) (ω : Ω) (j : Fin 2) :
    rareStepIterate .standardized α q I J ε βStar k ω j =
      sgdIterate ![1 / 2, Real.sqrt (rareVar q)] (rareVar q * α) q I J ε βStar k ω j := by
  rw [rareStepIterate_def, sgdIterate_eq_diagStepIterate]
  have hb : 0 < rareVar q := rareVar_pos hq0 hq1
  have hd : rareStepDiag q α .standardized = fun i : Fin 2 ↦
      rareVar q * α * ((![(1 / 2 : ℝ), Real.sqrt (rareVar q)] i)⁻¹ ^ 2) := by
    ext i; fin_cases i
    · simp; ring
    · simp only [Fin.mk_one, rareStepDiag_standardized_one, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, inv_pow, Real.sq_sqrt hb.le]
      field_simp [hb.ne']
  rw [hd]

/-- At zero diagonal step, `diagStepIterate` stays at initialization `0`. -/
@[simp]
theorem diagStepIterate_zero_step {Ω : Type*} (q : ℝ)
    (I J ε : ℕ → Ω → ℝ) (βStar : Fin 2 → ℝ) (k : ℕ) (ω : Ω) (j : Fin 2) :
    diagStepIterate 0 q I J ε βStar k ω j = 0 := by
  induction k generalizing j with
  | zero => simp
  | succ k ih => simp [diagStepIterate_succ, ih j]

/-- At zero rare-coordinate rate `α = 0`, `rareStepIterate` stays at initialization `0`. -/
@[simp]
theorem rareStepIterate_rate_zero {Ω : Type*} (A : FeatureScaling) (q : ℝ)
    (I J ε : ℕ → Ω → ℝ) (βStar : Fin 2 → ℝ) (k : ℕ) (ω : Ω) (j : Fin 2) :
    rareStepIterate A 0 q I J ε βStar k ω j = 0 := by
  rw [rareStepIterate_def]
  have hd : rareStepDiag q 0 A = 0 := by ext i; cases A <;> fin_cases i <;> simp
  rw [hd, diagStepIterate_zero_step]

end RealizationAndRates

/-! ### 2. Deterministic Moment Properties & Exact Stochastic Equivalences -/

section ExactMomentsAndProperties

lemma momentPair_nonneg (A : FeatureScaling) {q σSq s r : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hσ : 0 ≤ σSq) (hs : 0 ≤ s) (hr : 0 ≤ r) (α : ℝ) (k : ℕ) :
    0 ≤ (momentPair A q σSq s r α k).1 ∧ 0 ≤ (momentPair A q σSq s r α k).2 := by
  have hb0 : 0 ≤ rareVar q := by rw [rareVar_def]; exact mul_nonneg hq0 (sub_nonneg.mpr hq1)
  have hD : 0 ≤ rareDiagMultiplier (rareVar q) α :=
    rareDiagMultiplier_nonneg hb0 (rareVar_le_quarter q) α
  induction k with
  | zero => simp [momentPair_zero, hs, hr]
  | succ k ih =>
      rw [momentPair_succ]
      rcases ih with ⟨ih0, ih1⟩
      constructor <;> dsimp <;> positivity

lemma deterministicOracleRisk_le (A : FeatureScaling) {q σSq s r : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hσ : 0 ≤ σSq) (hs : 0 ≤ s) (hr : 0 ≤ r)
    {M k : ℕ} {α : ℝ} (hα : 0 ≤ α) (hk : k ≤ M) :
    deterministicOracleRisk A q σSq s r M ≤ deterministicRareRisk A q σSq s r α k := by
  rw [deterministicOracleRisk_def]
  refine csInf_le ⟨0, ?_⟩ ⟨α, hα, k, hk, rfl⟩
  rintro _ ⟨α', -, k', -, rfl⟩
  rw [deterministicRareRisk_eq_momentPair]
  have hm := momentPair_nonneg A hq0 hq1 hσ hs hr α' k'
  have hw := rareWeight_nonneg q
  linarith [hm.1, mul_nonneg hw hm.2]

lemma le_deterministicOracleRisk (A : FeatureScaling) (q σSq s r : ℝ) (M : ℕ) {c : ℝ}
    (hc : ∀ α ≥ 0, ∀ k ≤ M, c ≤ deterministicRareRisk A q σSq s r α k) :
    c ≤ deterministicOracleRisk A q σSq s r M := by
  rw [deterministicOracleRisk_def]
  exact le_csInf ⟨_, 0, le_rfl, 0, Nat.zero_le M, rfl⟩
    (by rintro _ ⟨α, hα, k, hk, rfl⟩; exact hc α hα k hk)

lemma deterministicStableOracleRisk_le (A : FeatureScaling) {q σSq s r : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hσ : 0 ≤ σSq) (hs : 0 ≤ s) (hr : 0 ≤ r)
    {M k : ℕ} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) (commonBlockStabRate 1 A q)) (hk : k ≤ M) :
    deterministicStableOracleRisk A q σSq s r M ≤ deterministicRareRisk A q σSq s r α k := by
  rw [deterministicStableOracleRisk_def]
  refine csInf_le ⟨0, ?_⟩ ⟨α, hα, k, hk, rfl⟩
  rintro _ ⟨α', -, k', -, rfl⟩
  rw [deterministicRareRisk_eq_momentPair]
  have hm := momentPair_nonneg A hq0 hq1 hσ hs hr α' k'
  have hw := rareWeight_nonneg q
  linarith [hm.1, mul_nonneg hw hm.2]

lemma le_deterministicStableOracleRisk (A : FeatureScaling) (q σSq s r : ℝ) (M : ℕ) {c : ℝ}
    (hc : ∀ α ∈ Set.Ico (0 : ℝ) (commonBlockStabRate 1 A q), ∀ k ≤ M,
      c ≤ deterministicRareRisk A q σSq s r α k) :
    c ≤ deterministicStableOracleRisk A q σSq s r M := by
  rw [deterministicStableOracleRisk_def]
  exact le_csInf ⟨_, 0, ⟨le_rfl, commonBlockStabRate_pos_uncond 1 A q⟩, 0, Nat.zero_le M, rfl⟩
    (by rintro _ ⟨α, hα, k, hk, rfl⟩; exact hc α hα k hk)

lemma momentPair_mono (A : FeatureScaling) {q σSq s₁ s₂ r₁ r₂ : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hs : s₁ ≤ s₂) (hr : r₁ ≤ r₂) (α : ℝ) (k : ℕ) :
    (momentPair A q σSq s₁ r₁ α k).1 ≤ (momentPair A q σSq s₂ r₂ α k).1 ∧
      (momentPair A q σSq s₁ r₁ α k).2 ≤ (momentPair A q σSq s₂ r₂ α k).2 := by
  have hb0 : 0 ≤ rareVar q := by rw [rareVar_def]; exact mul_nonneg hq0 (sub_nonneg.mpr hq1)
  have hD : 0 ≤ rareDiagMultiplier (rareVar q) α :=
    rareDiagMultiplier_nonneg hb0 (rareVar_le_quarter q) α
  induction k with
  | zero => simp [momentPair_zero, hs, hr]
  | succ k ih =>
      rw [momentPair_succ, momentPair_succ]; constructor <;> dsimp
      · exact add_le_add
          (add_le_add (mul_le_mul_of_nonneg_left ih.1 (sq_nonneg _))
            (mul_le_mul_of_nonneg_left ih.2 (by positivity))) le_rfl
      · exact add_le_add
          (add_le_add (mul_le_mul_of_nonneg_left ih.1 (by positivity))
            (mul_le_mul_of_nonneg_left ih.2 hD)) le_rfl

lemma deterministicRareRisk_mono (A : FeatureScaling) {q σSq s₁ s₂ r₁ r₂ : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hs : s₁ ≤ s₂) (hr : r₁ ≤ r₂) (α : ℝ) (k : ℕ) :
    deterministicRareRisk A q σSq s₁ r₁ α k ≤ deterministicRareRisk A q σSq s₂ r₂ α k := by
  simp only [deterministicRareRisk_eq_momentPair]
  have hm := momentPair_mono A (σSq := σSq) hq0 hq1 hs hr α k
  have hw := rareWeight_nonneg q
  linarith [hm.1, mul_le_mul_of_nonneg_left hm.2 hw]

lemma deterministicOracleRisk_mono (A : FeatureScaling) {q σSq s₁ s₂ r₁ r₂ : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hσ : 0 ≤ σSq) (hs1 : 0 ≤ s₁) (hr1 : 0 ≤ r₁)
    (hs : s₁ ≤ s₂) (hr : r₁ ≤ r₂) (M : ℕ) :
    deterministicOracleRisk A q σSq s₁ r₁ M ≤ deterministicOracleRisk A q σSq s₂ r₂ M :=
  le_deterministicOracleRisk A q σSq s₂ r₂ M fun α hα k hk ↦
    (deterministicOracleRisk_le A hq0 hq1 hσ hs1 hr1 hα hk).trans
      (deterministicRareRisk_mono A hq0 hq1 hs hr α k)

lemma deterministicStableOracleRisk_mono (A : FeatureScaling) {q σSq s₁ s₂ r₁ r₂ : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hσ : 0 ≤ σSq) (hs1 : 0 ≤ s₁) (hr1 : 0 ≤ r₁)
    (hs : s₁ ≤ s₂) (hr : r₁ ≤ r₂) (M : ℕ) :
    deterministicStableOracleRisk A q σSq s₁ r₁ M ≤
      deterministicStableOracleRisk A q σSq s₂ r₂ M :=
  le_deterministicStableOracleRisk A q σSq s₂ r₂ M fun α hα k hk ↦
    (deterministicStableOracleRisk_le A hq0 hq1 hσ hs1 hr1 hα hk).trans
      (deterministicRareRisk_mono A hq0 hq1 hs hr α k)

lemma momentPair_smul (A : FeatureScaling) (q σSq s r α c : ℝ) (k : ℕ) :
    momentPair A q (c * σSq) (c * s) (c * r) α k =
      (c * (momentPair A q σSq s r α k).1, c * (momentPair A q σSq s r α k).2) := by
  induction k with
  | zero => simp [momentPair_zero]
  | succ k ih => rw [momentPair_succ, momentPair_succ, ih]; ext <;> dsimp <;> ring

private lemma deterministicRareRisk_mul_eq (A : FeatureScaling) (q σSq s r α c : ℝ) (k : ℕ) :
    deterministicRareRisk A q (c * σSq) (c * s) (c * r) α k =
      c * deterministicRareRisk A q σSq s r α k := by
  simp only [deterministicRareRisk_eq_momentPair, momentPair_smul]; ring

private lemma sInf_deterministicRareRisk_mul_eq (A : FeatureScaling) {q σSq s r c : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hσ : 0 ≤ σSq) (hs : 0 ≤ s) (hr : 0 ≤ r) (hc : 0 ≤ c)
    (M : ℕ) (S : Set ℝ) (h0 : (0 : ℝ) ∈ S) :
    sInf {x : ℝ | ∃ α ∈ S, ∃ k ≤ M,
        x = deterministicRareRisk A q (c * σSq) (c * s) (c * r) α k} =
      c * sInf {x : ℝ | ∃ α ∈ S, ∃ k ≤ M, x = deterministicRareRisk A q σSq s r α k} := by
  have hne : ∀ σ' s' r',
      {x : ℝ | ∃ α ∈ S, ∃ k ≤ M, x = deterministicRareRisk A q σ' s' r' α k}.Nonempty :=
    fun σ' s' r' ↦ ⟨_, 0, h0, 0, Nat.zero_le M, rfl⟩
  have hbdd : ∀ {σ' s' r'}, 0 ≤ σ' → 0 ≤ s' → 0 ≤ r' →
      BddBelow {x : ℝ | ∃ α ∈ S, ∃ k ≤ M, x = deterministicRareRisk A q σ' s' r' α k} :=
    fun hσ' hs' hr' ↦ ⟨0, by
      rintro _ ⟨α, -, k, -, rfl⟩
      rw [deterministicRareRisk_eq_momentPair]
      have hm := momentPair_nonneg A hq0 hq1 hσ' hs' hr' α k
      linarith [hm.1, mul_nonneg (rareWeight_nonneg q) hm.2]⟩
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp only [zero_mul]
    refine le_antisymm
      ((csInf_le (hbdd le_rfl le_rfl le_rfl) ⟨0, h0, 0, Nat.zero_le M, rfl⟩).trans
        (by simp [deterministicRareRisk_eq_momentPair, momentPair_zero]))
      (le_csInf (hne 0 0 0) ?_)
    rintro _ ⟨α, -, k, -, rfl⟩
    rw [deterministicRareRisk_eq_momentPair]
    have hm := momentPair_nonneg A hq0 hq1 le_rfl le_rfl le_rfl α k
    linarith [hm.1, mul_nonneg (rareWeight_nonneg q) hm.2]
  · refine le_antisymm ?_ ?_
    · rw [← div_le_iff₀' hc_pos]
      refine le_csInf (hne σSq s r) ?_
      rintro _ ⟨α, hα, k, hk, rfl⟩
      rw [div_le_iff₀' hc_pos, ← deterministicRareRisk_mul_eq]
      exact csInf_le (hbdd (mul_nonneg hc hσ) (mul_nonneg hc hs) (mul_nonneg hc hr))
        ⟨α, hα, k, hk, rfl⟩
    · refine le_csInf (hne (c * σSq) (c * s) (c * r)) ?_
      rintro _ ⟨α, hα, k, hk, rfl⟩
      rw [deterministicRareRisk_mul_eq]
      exact mul_le_mul_of_nonneg_left (csInf_le (hbdd hσ hs hr) ⟨α, hα, k, hk, rfl⟩) hc

lemma momentPair_row0_sum_eq (A : FeatureScaling) (q α : ℝ) :
    (1 - commonStep q α A) ^ 2 + 4 * (commonStep q α A) ^ 2 * rareVar q =
      1 - commonStep q α A * (2 - commonStep q α A * (1 + 4 * rareVar q)) := by ring

lemma momentPair_row1_sum_eq (q α : ℝ) :
    rareVar q * α ^ 2 / 4 + rareDiagMultiplier (rareVar q) α =
      1 - rareVar q * α * (2 - 5 * α / 4 + 3 * rareVar q * α) := by
  rw [rareDiagMultiplier_def]; ring

lemma momentPair_row0_sum_lt_one (A : FeatureScaling) {q α : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1 / 2) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (1 - commonStep q α A) ^ 2 + 4 * (commonStep q α A) ^ 2 * rareVar q < 1 := by
  rw [momentPair_row0_sum_eq]
  have hb0 : 0 < rareVar q := rareVar_pos hq0 (by linarith)
  have hb4 : rareVar q < 1 / 4 := rareVar_lt_quarter hq1
  have hu0 : 0 < commonStep q α A := by
    cases A with
    | unscaled => simp only [commonStep_unscaled]; linarith
    | standardized => simp only [commonStep_standardized]; exact mul_pos hb0 hα0
  have hu1 : commonStep q α A ≤ 1 / 4 := by
    cases A with
    | unscaled => simp only [commonStep_unscaled]; linarith
    | standardized => simp only [commonStep_standardized]; nlinarith
  have hfac : 0 < 2 - commonStep q α A * (1 + 4 * rareVar q) := by nlinarith
  linarith [mul_pos hu0 hfac]

lemma momentPair_row1_sum_lt_one {q α : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1 / 2) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    rareVar q * α ^ 2 / 4 + rareDiagMultiplier (rareVar q) α < 1 := by
  rw [momentPair_row1_sum_eq]
  have hb0 : 0 < rareVar q := rareVar_pos hq0 (by linarith)
  have hfac : 0 < 2 - 5 * α / 4 + 3 * rareVar q * α := by nlinarith [mul_pos hb0 hα0]
  linarith [mul_pos (mul_pos hb0 hα0) hfac]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {I J ε : ℕ → Ω → ℝ} {ITest JTest : Ω → ℝ} {q σSq : ℝ}

/-- Exact diagonal error second-moment recurrence (`eq:predictive-moments`). -/
theorem coord_second_moments_eq_momentPair
    (h : IsFreshBinarySGD P I J ε ITest JTest q σSq)
    (A : FeatureScaling) (α : ℝ) (βStar : Fin 2 → ℝ) (k : ℕ) :
    (∫ ω, (rareStepIterate A α q I J ε βStar k ω 0 - βStar 0) ^ 2 ∂P,
      ∫ ω, (rareStepIterate A α q I J ε βStar k ω 1 - βStar 1) ^ 2 ∂P) =
      momentPair A q σSq ((βStar 0) ^ 2) ((βStar 1) ^ 2) α k := by
  induction k with
  | zero => simp [momentPair_zero, rareStepIterate_zero]
  | succ k ih =>
      have h0 : rareStepDiag q α A 0 = 4 * commonStep q α A := by
        cases A <;> simp <;> ring
      have h1 : rareStepDiag q α A 1 = α := by cases A <;> simp
      let V := errorSecondMomentMatrix P (rareStepDiag q α A) q I J ε βStar k
      have hstep := errorSecondMomentMatrix_succ h (rareStepDiag q α A) βStar k
      have hs0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hstep
      have hs1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) hstep
      have h00 : errorSecondMomentMatrix P (rareStepDiag q α A) q I J ε βStar (k + 1) 0 0 =
          ∫ ω, (rareStepIterate A α q I J ε βStar (k + 1) ω 0 - βStar 0) ^ 2 ∂P := by
        simp only [errorSecondMomentMatrix_def, Matrix.of_apply, rareStepIterate_def, sq]
      have h11 : errorSecondMomentMatrix P (rareStepDiag q α A) q I J ε βStar (k + 1) 1 1 =
          ∫ ω, (rareStepIterate A α q I J ε βStar (k + 1) ω 1 - βStar 1) ^ 2 ∂P := by
        simp only [errorSecondMomentMatrix_def, Matrix.of_apply, rareStepIterate_def, sq]
      have hV0 : V 0 0 = (momentPair A q σSq (βStar 0 ^ 2) (βStar 1 ^ 2) α k).1 := by
        simpa [V, errorSecondMomentMatrix_def, rareStepIterate_def, sq] using
          congrArg Prod.fst ih
      have hV1 : V 1 1 = (momentPair A q σSq (βStar 0 ^ 2) (βStar 1 ^ 2) α k).2 := by
        simpa [V, errorSecondMomentMatrix_def, rareStepIterate_def, sq] using
          congrArg Prod.snd ih
      have hv0 : (varianceStepOp (rareStepDiag q α A) q V +
          σSq • (Matrix.diagonal (rareStepDiag q α A) * featureCovMatrix q *
            Matrix.diagonal (rareStepDiag q α A))) 0 0 =
          (1 - commonStep q α A) ^ 2 * V 0 0 +
            4 * (commonStep q α A) ^ 2 * rareVar q * V 1 1 +
            4 * (commonStep q α A) ^ 2 * σSq := by
        simp [varianceStepOp_def, featureCovMatrix_def, h0]; ring
      have hv1 : (varianceStepOp (rareStepDiag q α A) q V +
          σSq • (Matrix.diagonal (rareStepDiag q α A) * featureCovMatrix q *
            Matrix.diagonal (rareStepDiag q α A))) 1 1 =
          (rareVar q * α ^ 2 / 4) * V 0 0 + rareDiagMultiplier (rareVar q) α * V 1 1 +
            rareVar q * α ^ 2 * σSq := by
        simp [varianceStepOp_def, featureCovMatrix_def, h1]; ring
      rw [momentPair_succ]; ext <;> dsimp
      · rw [← h00, hs0]
        change (varianceStepOp (rareStepDiag q α A) q V +
          σSq • (Matrix.diagonal (rareStepDiag q α A) * featureCovMatrix q *
            Matrix.diagonal (rareStepDiag q α A))) 0 0 = _
        rw [hv0, hV0, hV1]
      · rw [← h11, hs1]
        change (varianceStepOp (rareStepDiag q α A) q V +
          σSq • (Matrix.diagonal (rareStepDiag q α A) * featureCovMatrix q *
            Matrix.diagonal (rareStepDiag q α A))) 1 1 = _
        rw [hv1, hV0, hV1]

/-- Cauchy-Schwarz cross-moment bound `|E[(β_{k,0} - β*_0)(β_{k,1} - β*_1)]| ≤ √(C_k H_k)`
(`main.tex:861`). -/
theorem abs_cross_moment_le_sqrt
    (h : IsFreshBinarySGD P I J ε ITest JTest q σSq)
    (A : FeatureScaling) (α : ℝ) (βStar : Fin 2 → ℝ) (k : ℕ) :
    |∫ ω, (rareStepIterate A α q I J ε βStar k ω 0 - βStar 0) *
        (rareStepIterate A α q I J ε βStar k ω 1 - βStar 1) ∂P| ≤
      Real.sqrt ((momentPair A q σSq ((βStar 0) ^ 2) ((βStar 1) ^ 2) α k).1 *
        (momentPair A q σSq ((βStar 0) ^ 2) ((βStar 1) ^ 2) α k).2) := by
  let δ0 : Ω → ℝ := fun ω ↦ rareStepIterate A α q I J ε βStar k ω 0 - βStar 0
  let δ1 : Ω → ℝ := fun ω ↦ rareStepIterate A α q I J ε βStar k ω 1 - βStar 1
  have hL0 : MemLp δ0 2 P := memLp_rareStepIterate_sub h A α βStar k 0
  have hL1 : MemLp δ1 2 P := memLp_rareStepIterate_sub h A α βStar k 1
  have habs : |∫ ω, δ0 ω * δ1 ω ∂P| ≤ ∫ ω, |δ0 ω| * |δ1 ω| ∂P := by
    calc |∫ ω, δ0 ω * δ1 ω ∂P| ≤ ∫ ω, |δ0 ω * δ1 ω| ∂P := abs_integral_le_integral_abs
      _ = ∫ ω, |δ0 ω| * |δ1 ω| ∂P := by simp [abs_mul]
  have hL0a : MemLp (fun ω ↦ |δ0 ω|) (ENNReal.ofReal 2) P := by
    have h2 : (ENNReal.ofReal 2 : ℝ≥0∞) = 2 := by norm_num
    rw [h2]; exact hL0.abs
  have hL1a : MemLp (fun ω ↦ |δ1 ω|) (ENNReal.ofReal 2) P := by
    have h2 : (ENNReal.ofReal 2 : ℝ≥0∞) = 2 := by norm_num
    rw [h2]; exact hL1.abs
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
    (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩)
    (Filter.Eventually.of_forall fun ω ↦ abs_nonneg (δ0 ω))
    (Filter.Eventually.of_forall fun ω ↦ abs_nonneg (δ1 ω)) hL0a hL1a
  have hm := coord_second_moments_eq_momentPair h A α βStar k
  have hm0 : ∫ ω, δ0 ω ^ 2 ∂P = (momentPair A q σSq ((βStar 0) ^ 2) ((βStar 1) ^ 2) α k).1 :=
    congrArg Prod.fst hm
  have hm1 : ∫ ω, δ1 ω ^ 2 ∂P = (momentPair A q σSq ((βStar 0) ^ 2) ((βStar 1) ^ 2) α k).2 :=
    congrArg Prod.snd hm
  have hC : ∫ ω, |δ0 ω| ^ (2 : ℝ) ∂P =
      (momentPair A q σSq ((βStar 0) ^ 2) ((βStar 1) ^ 2) α k).1 := by
    simpa [Real.rpow_two, sq_abs] using hm0
  have hH : ∫ ω, |δ1 ω| ^ (2 : ℝ) ∂P =
      (momentPair A q σSq ((βStar 0) ^ 2) ((βStar 1) ^ 2) α k).2 := by
    simpa [Real.rpow_two, sq_abs] using hm1
  rw [hC, hH] at hholder
  refine habs.trans (hholder.trans_eq ?_)
  have hc0 : 0 ≤ (momentPair A q σSq ((βStar 0) ^ 2) ((βStar 1) ^ 2) α k).1 := by
    rw [← hm0]; exact integral_nonneg fun _ ↦ sq_nonneg _
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul hc0]

/-- Exact deterministic equivalence for `rareSubgroupRisk`. -/
theorem rareSubgroupRisk_eq_deterministicRareRisk
    (h : IsFreshBinarySGD P I J ε ITest JTest q σSq)
    (A : FeatureScaling) (α : ℝ) (βStar : Fin 2 → ℝ) (k : ℕ) :
    rareSubgroupRisk P A α q I J ε ITest JTest βStar k =
      deterministicRareRisk A q σSq ((βStar 0) ^ 2) ((βStar 1) ^ 2) α k := by
  rw [rareSubgroupRisk_eq_coord_moments h, deterministicRareRisk_eq_momentPair]
  have hm := coord_second_moments_eq_momentPair h A α βStar k
  have hm0 := congrArg Prod.fst hm
  have hm1 := congrArg Prod.snd hm
  dsimp at hm0 hm1
  rw [hm0, hm1]

/-- Exact deterministic equivalence for unrestricted `oracleRareRisk`. -/
theorem oracleRareRisk_eq_deterministicOracleRisk
    (h : IsFreshBinarySGD P I J ε ITest JTest q σSq)
    (A : FeatureScaling) (βStar : Fin 2 → ℝ) (M : ℕ) :
    oracleRareRisk P A q I J ε ITest JTest βStar M =
      deterministicOracleRisk A q σSq ((βStar 0) ^ 2) ((βStar 1) ^ 2) M := by
  rw [oracleRareRisk_def, deterministicOracleRisk_def]
  simp only [rareSubgroupRisk_eq_deterministicRareRisk h]

/-- Exact deterministic equivalence for mean-square-stable `stableOracleRareRisk`. -/
theorem stableOracleRareRisk_eq_deterministicStableOracleRisk
    (h : IsFreshBinarySGD P I J ε ITest JTest q σSq)
    (A : FeatureScaling) (βStar : Fin 2 → ℝ) (M : ℕ) :
    stableOracleRareRisk P A q I J ε ITest JTest βStar M =
      deterministicStableOracleRisk A q σSq ((βStar 0) ^ 2) ((βStar 1) ^ 2) M := by
  rw [stableOracleRareRisk_def, deterministicStableOracleRisk_def]
  simp only [rareSubgroupRisk_eq_deterministicRareRisk h]

/-- Sign invariance of `rareSubgroupRisk`: risk depends on `βStar` only through `(βStar j)²`. -/
theorem rareSubgroupRisk_sign_invariant
    (h : IsFreshBinarySGD P I J ε ITest JTest q σSq) (A : FeatureScaling) (α : ℝ)
    {β₁ β₂ : Fin 2 → ℝ} (h0 : (β₁ 0) ^ 2 = (β₂ 0) ^ 2) (h1 : (β₁ 1) ^ 2 = (β₂ 1) ^ 2) (k : ℕ) :
    rareSubgroupRisk P A α q I J ε ITest JTest β₁ k =
      rareSubgroupRisk P A α q I J ε ITest JTest β₂ k := by
  simp only [rareSubgroupRisk_eq_deterministicRareRisk h, h0, h1]

/-- Sign invariance of `oracleRareRisk`. -/
theorem oracleRareRisk_sign_invariant
    (h : IsFreshBinarySGD P I J ε ITest JTest q σSq) (A : FeatureScaling)
    {β₁ β₂ : Fin 2 → ℝ} (h0 : (β₁ 0) ^ 2 = (β₂ 0) ^ 2) (h1 : (β₁ 1) ^ 2 = (β₂ 1) ^ 2) (M : ℕ) :
    oracleRareRisk P A q I J ε ITest JTest β₁ M =
      oracleRareRisk P A q I J ε ITest JTest β₂ M := by
  simp only [oracleRareRisk_eq_deterministicOracleRisk h, h0, h1]

/-- Sign invariance of `stableOracleRareRisk`. -/
theorem stableOracleRareRisk_sign_invariant
    (h : IsFreshBinarySGD P I J ε ITest JTest q σSq) (A : FeatureScaling)
    {β₁ β₂ : Fin 2 → ℝ} (h0 : (β₁ 0) ^ 2 = (β₂ 0) ^ 2) (h1 : (β₁ 1) ^ 2 = (β₂ 1) ^ 2) (M : ℕ) :
    stableOracleRareRisk P A q I J ε ITest JTest β₁ M =
      stableOracleRareRisk P A q I J ε ITest JTest β₂ M := by
  simp only [stableOracleRareRisk_eq_deterministicStableOracleRisk h, h0, h1]

/-- Distribution invariance of `rareSubgroupRisk` across any two `IsFreshBinarySGD` realizations.
-/
theorem rareSubgroupRisk_eq_of_isFreshBinarySGD
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {I₁ J₁ ε₁ : ℕ → Ω₁ → ℝ} {ITest₁ JTest₁ : Ω₁ → ℝ}
    {I₂ J₂ ε₂ : ℕ → Ω₂ → ℝ} {ITest₂ JTest₂ : Ω₂ → ℝ}
    (h₁ : IsFreshBinarySGD P₁ I₁ J₁ ε₁ ITest₁ JTest₁ q σSq)
    (h₂ : IsFreshBinarySGD P₂ I₂ J₂ ε₂ ITest₂ JTest₂ q σSq)
    (A : FeatureScaling) (α : ℝ) (βStar : Fin 2 → ℝ) (k : ℕ) :
    rareSubgroupRisk P₁ A α q I₁ J₁ ε₁ ITest₁ JTest₁ βStar k =
      rareSubgroupRisk P₂ A α q I₂ J₂ ε₂ ITest₂ JTest₂ βStar k := by
  rw [rareSubgroupRisk_eq_deterministicRareRisk h₁, rareSubgroupRisk_eq_deterministicRareRisk h₂]

/-- Distribution invariance of `oracleRareRisk` across any two `IsFreshBinarySGD` realizations. -/
theorem oracleRareRisk_eq_of_isFreshBinarySGD
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {I₁ J₁ ε₁ : ℕ → Ω₁ → ℝ} {ITest₁ JTest₁ : Ω₁ → ℝ}
    {I₂ J₂ ε₂ : ℕ → Ω₂ → ℝ} {ITest₂ JTest₂ : Ω₂ → ℝ}
    (h₁ : IsFreshBinarySGD P₁ I₁ J₁ ε₁ ITest₁ JTest₁ q σSq)
    (h₂ : IsFreshBinarySGD P₂ I₂ J₂ ε₂ ITest₂ JTest₂ q σSq)
    (A : FeatureScaling) (βStar : Fin 2 → ℝ) (M : ℕ) :
    oracleRareRisk P₁ A q I₁ J₁ ε₁ ITest₁ JTest₁ βStar M =
      oracleRareRisk P₂ A q I₂ J₂ ε₂ ITest₂ JTest₂ βStar M := by
  rw [oracleRareRisk_eq_deterministicOracleRisk h₁, oracleRareRisk_eq_deterministicOracleRisk h₂]

/-- Distribution invariance of `stableOracleRareRisk`. -/
theorem stableOracleRareRisk_eq_of_isFreshBinarySGD
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {I₁ J₁ ε₁ : ℕ → Ω₁ → ℝ} {ITest₁ JTest₁ : Ω₁ → ℝ}
    {I₂ J₂ ε₂ : ℕ → Ω₂ → ℝ} {ITest₂ JTest₂ : Ω₂ → ℝ}
    (h₁ : IsFreshBinarySGD P₁ I₁ J₁ ε₁ ITest₁ JTest₁ q σSq)
    (h₂ : IsFreshBinarySGD P₂ I₂ J₂ ε₂ ITest₂ JTest₂ q σSq)
    (A : FeatureScaling) (βStar : Fin 2 → ℝ) (M : ℕ) :
    stableOracleRareRisk P₁ A q I₁ J₁ ε₁ ITest₁ JTest₁ βStar M =
      stableOracleRareRisk P₂ A q I₂ J₂ ε₂ ITest₂ JTest₂ βStar M := by
  rw [stableOracleRareRisk_eq_deterministicStableOracleRisk h₁,
    stableOracleRareRisk_eq_deterministicStableOracleRisk h₂]

/-- Homogeneity reduction of `oracleRareRisk` to unit noise variance `σSq = 1`
(`main.tex:830`). -/
theorem oracleRareRisk_eq_σSq_mul
    (h : IsFreshBinarySGD P I J ε ITest JTest q σSq) (hσ : 0 < σSq)
    (A : FeatureScaling) (βStar : Fin 2 → ℝ) (M : ℕ) :
    oracleRareRisk P A q I J ε ITest JTest βStar M =
      σSq * deterministicOracleRisk A q 1 ((βStar 0) ^ 2 / σSq) ((βStar 1) ^ 2 / σSq) M := by
  rw [oracleRareRisk_eq_deterministicOracleRisk h, deterministicOracleRisk_def,
    deterministicOracleRisk_def]
  have heq := sInf_deterministicRareRisk_mul_eq (s := (βStar 0) ^ 2 / σSq)
    (r := (βStar 1) ^ 2 / σSq) A h.hq_pos.le (by linarith [h.hq_lt]) zero_le_one
    (div_nonneg (sq_nonneg _) hσ.le) (div_nonneg (sq_nonneg _) hσ.le) hσ.le M (Set.Ici 0) le_rfl
  simpa [Set.mem_Ici, mul_one, mul_div_cancel₀ _ hσ.ne'] using heq

/-- Homogeneity reduction of `stableOracleRareRisk` to unit noise variance `σSq = 1`. -/
theorem stableOracleRareRisk_eq_σSq_mul
    (h : IsFreshBinarySGD P I J ε ITest JTest q σSq) (hσ : 0 < σSq)
    (A : FeatureScaling) (βStar : Fin 2 → ℝ) (M : ℕ) :
    stableOracleRareRisk P A q I J ε ITest JTest βStar M =
      σSq * deterministicStableOracleRisk A q 1
        ((βStar 0) ^ 2 / σSq) ((βStar 1) ^ 2 / σSq) M := by
  rw [stableOracleRareRisk_eq_deterministicStableOracleRisk h, deterministicStableOracleRisk_def,
    deterministicStableOracleRisk_def]
  have heq := sInf_deterministicRareRisk_mul_eq (s := (βStar 0) ^ 2 / σSq)
    (r := (βStar 1) ^ 2 / σSq) A h.hq_pos.le (by linarith [h.hq_lt]) zero_le_one
    (div_nonneg (sq_nonneg _) hσ.le) (div_nonneg (sq_nonneg _) hσ.le) hσ.le M
    (Set.Ico 0 (commonBlockStabRate 1 A q)) ⟨le_rfl, commonBlockStabRate_pos_uncond 1 A q⟩
  simpa [mul_one, mul_div_cancel₀ _ hσ.ne'] using heq

end ExactMomentsAndProperties

end Papers.arxiv_2610_16845
