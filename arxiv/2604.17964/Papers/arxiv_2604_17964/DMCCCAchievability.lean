module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesc Molina, Albert Guillen i Fabregas,
   "Mismatch Capacity under Stochastic Decoding", arXiv:2604.17964 (v1),
   https://arxiv.org/abs/2604.17964. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_17964.DMCProductCodes
public import PaperLib.Probability.LargeDeviations.Sanov

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Constant-Composition Product-Space Achievability for DMCs

Formalizes the constant-composition (`LM`) product-space achievability proof for discrete
memoryless channels and product decoding metrics in Section 4.C of Molina and Guillén i Fàbregas,
*Mismatch Capacity under Stochastic Decoding* (`arXiv:2604.17964v1`), using Csiszár's method of
types (`PaperLib.Probability.LargeDeviations.Sanov`) and Hoeffding's concentration inequality
for independent non-identically distributed variables conditioned on each codeword in a type
class (`PaperLib.Probability.Concentration.Hoeffding`).

## Main declarations

- `Papers.arxiv_2604_17964.pmfOfProbMeasure`,
  `Papers.arxiv_2604_17964.pmfOfProbMeasure_def`,
  `Papers.arxiv_2604_17964.pmfOfProbMeasure_apply`,
  `Papers.arxiv_2604_17964.pmfOfProbMeasure_toReal`,
  `Papers.arxiv_2604_17964.uniformOnFinset`,
  `Papers.arxiv_2604_17964.uniformOnFinset_def`,
  `Papers.arxiv_2604_17964.uniformOnFinset_apply`,
  `Papers.arxiv_2604_17964.tiltedMismatchInfoDensity_typeClass_ge`,
  `Papers.arxiv_2604_17964.probLe_typeClass_hoeffding_le`,
  `Papers.arxiv_2604_17964.reindexBlockPMF`,
  `Papers.arxiv_2604_17964.reindexBlockPMF_def`,
  `Papers.arxiv_2604_17964.probLe_reindexBlockPMF`.
- `Papers.arxiv_2604_17964.lmRate_le_mismatchCapacity`,
  `Papers.arxiv_2604_17964.lmCapacity_le_mismatchCapacity`.

## Source correspondence

In `TIT_vsub.tex`:
- Theorem 4 (constant-composition achievability, line 668):
  `lmRate_le_mismatchCapacity`, `lmCapacity_le_mismatchCapacity`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_17964

open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Set TauCeti.Probability

/-! ### Empirical types, uniform type-class PMFs, and Sanov/a_k bounds -/

section TypeClassHelpers

variable {α β X Y : Type*}

/-- Convert a `ProbabilityMeasure α` on a finite discrete measurable space into a `PMF α`. -/
@[nolint defsWithUnderscore]
def pmfOfProbMeasure [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (ν : ProbabilityMeasure α) : PMF α :=
  ⟨fun a ↦ (ν : Measure α) {a},
    (by
      have h : (∑ a : α, (ν : Measure α) {a}) = (ν : Measure α) (Finset.univ : Finset α) :=
        sum_measure_singleton
      simp [h] : (∑ a : α, (ν : Measure α) {a}) = 1) ▸
      hasSum_fintype fun a : α ↦ (ν : Measure α) {a}⟩

/-- Definitional unfolding of `pmfOfProbMeasure`. -/
theorem pmfOfProbMeasure_def [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (ν : ProbabilityMeasure α) :
    ⇑(pmfOfProbMeasure ν) = fun a ↦ (ν : Measure α) {a} := by rfl

/-- Pointwise evaluation of `pmfOfProbMeasure`. -/
@[simp] theorem pmfOfProbMeasure_apply [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (ν : ProbabilityMeasure α) (a : α) :
    pmfOfProbMeasure ν a = (ν : Measure α) {a} := by
  rw [pmfOfProbMeasure_def]

/-- Real-valued pointwise evaluation of `pmfOfProbMeasure`. -/
theorem pmfOfProbMeasure_toReal [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (ν : ProbabilityMeasure α) (a : α) :
    (pmfOfProbMeasure ν a).toReal = (ν : Measure α).real {a} := by
  rw [pmfOfProbMeasure_apply, Measure.real]

private lemma pmfOfProbMeasure_toMeasure [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (ν : ProbabilityMeasure α) :
    (pmfOfProbMeasure ν).toMeasure = (ν : Measure α) :=
  Measure.ext_of_singleton fun a ↦ by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a), pmfOfProbMeasure_apply]

private lemma empiricalMeasureOfFintype_singleton' [MeasurableSpace α]
    [MeasurableSingletonClass α] [DecidableEq α] {m' : ℕ} (x : Fin (m' + 1) → α) (a : α) :
    (empiricalMeasureOfFintype x : Measure α) {a} =
      ((m' + 1 : ℕ) : ℝ≥0∞)⁻¹ *
        ((Finset.univ.filter fun i : Fin (m' + 1) ↦ x i = a).card : ℝ≥0∞) := by
  rw [empiricalMeasureOfFintype_apply (measurableSet_singleton a), Fintype.card_fin]
  congr 1
  rw [Finset.card_filter]; push_cast
  exact Finset.sum_congr rfl fun i _ ↦ by by_cases h : x i = a <;> simp [h]

private lemma typeClass_filter_card_eq [MeasurableSpace α] [MeasurableSingletonClass α]
    [DecidableEq α] {m' : ℕ} {ν : ProbabilityMeasure α} {x₀ x : Fin (m' + 1) → α}
    (hx₀ : x₀ ∈ typeClass m' ν) (hx : x ∈ typeClass m' ν) (a : α) :
    (Finset.univ.filter fun i : Fin (m' + 1) ↦ x i = a).card =
      (Finset.univ.filter fun i : Fin (m' + 1) ↦ x₀ i = a).card := by
  have h1 : (empiricalMeasureOfFintype x : Measure α) {a} =
      (empiricalMeasureOfFintype x₀ : Measure α) {a} := by
    rw [mem_typeClass_iff.mp hx, mem_typeClass_iff.mp hx₀]
  rw [empiricalMeasureOfFintype_singleton', empiricalMeasureOfFintype_singleton'] at h1
  have hc0 : ((m' + 1 : ℕ) : ℝ≥0∞)⁻¹ ≠ 0 :=
    ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  have hctop : ((m' + 1 : ℕ) : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m'))
  exact_mod_cast (ENNReal.mul_right_inj hc0 hctop).mp h1

private lemma typeClass_eval_ne_zero [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {m' : ℕ} {ν : ProbabilityMeasure α} {x : Fin (m' + 1) → α} (hx : x ∈ typeClass m' ν)
    (i : Fin (m' + 1)) : pmfOfProbMeasure ν (x i) ≠ 0 := by
  classical
  rw [pmfOfProbMeasure_apply, ← mem_typeClass_iff.mp hx, empiricalMeasureOfFintype_singleton']
  refine mul_ne_zero (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)) ?_
  have hpos : 0 < (Finset.univ.filter fun j : Fin (m' + 1) ↦ x j = x i).card :=
    Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
  exact Nat.cast_ne_zero.mpr hpos.ne'

private lemma typeClass_sum_const [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {m' : ℕ} {ν : ProbabilityMeasure α} {x : Fin (m' + 1) → α} (hx : x ∈ typeClass m' ν)
    (f : α → ℝ) :
    (∑ i : Fin (m' + 1), f (x i)) =
      (m' + 1 : ℝ) * ∑ a : α, (pmfOfProbMeasure ν a).toReal * f a := by
  classical
  have hfib : (∑ i : Fin (m' + 1), f (x i)) =
      ∑ a : α, ((Finset.univ.filter fun i : Fin (m' + 1) ↦ x i = a).card : ℝ) * f a := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := x) (t := (Finset.univ : Finset α))
      (f := fun i ↦ f (x i)) fun _ _ ↦ Finset.mem_univ _]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_congr rfl fun i hi ↦ congrArg f (Finset.mem_filter.mp hi).2,
      Finset.sum_const, nsmul_eq_mul]
  rw [hfib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have ha : (pmfOfProbMeasure ν a).toReal =
      (m' + 1 : ℝ)⁻¹ * ((Finset.univ.filter fun i : Fin (m' + 1) ↦ x i = a).card : ℝ) := by
    rw [pmfOfProbMeasure_apply, ← mem_typeClass_iff.mp hx, empiricalMeasureOfFintype_singleton',
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
    push_cast; rfl
  have hm_ne : (m' + 1 : ℝ) ≠ 0 := by positivity
  rw [ha]; field_simp [hm_ne]

private lemma pmf_pi_const_on_typeClass [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {m' : ℕ} {ν : ProbabilityMeasure α} {x₀ x : Fin (m' + 1) → α}
    (hx₀ : x₀ ∈ typeClass m' ν) (hx : x ∈ typeClass m' ν) :
    PMF.pi (fun _ : Fin (m' + 1) ↦ pmfOfProbMeasure ν) x =
      PMF.pi (fun _ : Fin (m' + 1) ↦ pmfOfProbMeasure ν) x₀ := by
  classical
  have hprod : ∀ z : Fin (m' + 1) → α,
      PMF.pi (fun _ : Fin (m' + 1) ↦ pmfOfProbMeasure ν) z =
        ∏ a : α, pmfOfProbMeasure ν a ^
          (Finset.univ.filter fun i : Fin (m' + 1) ↦ z i = a).card := fun z ↦ by
    rw [PMF.pi_apply, ← Finset.prod_fiberwise_of_maps_to (g := z)
      (t := (Finset.univ : Finset α)) (f := fun i ↦ pmfOfProbMeasure ν (z i))
      fun _ _ ↦ Finset.mem_univ _]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    rw [Finset.prod_congr rfl fun i hi ↦ congrArg (pmfOfProbMeasure ν)
      (Finset.mem_filter.mp hi).2, Finset.prod_const]
  rw [hprod x, hprod x₀]
  exact Finset.prod_congr rfl fun a _ ↦ by rw [typeClass_filter_card_eq hx₀ hx a]

/-- Uniform probability mass function on a nonempty `Finset`. -/
@[nolint defsWithUnderscore]
def uniformOnFinset {γ : Type*} (T : Finset γ) (hT : T.Nonempty) : PMF γ :=
  let _ : Nonempty T := hT.coe_sort
  (PMF.uniformFintype T).map Subtype.val

/-- Definitional unfolding of `uniformOnFinset`. -/
theorem uniformOnFinset_def {γ : Type*} (T : Finset γ) (hT : T.Nonempty) :
    uniformOnFinset T hT =
      let _ : Nonempty T := hT.coe_sort
      (PMF.uniformFintype T).map Subtype.val := by rfl

/-- Pointwise evaluation of `uniformOnFinset`. -/
@[simp] theorem uniformOnFinset_apply {γ : Type*} [DecidableEq γ] (T : Finset γ)
    (hT : T.Nonempty) (x : γ) :
    uniformOnFinset T hT x = if x ∈ T then (T.card : ℝ≥0∞)⁻¹ else 0 := by
  let _ : Nonempty T := hT.coe_sort
  rw [uniformOnFinset, PMF.map_apply]
  by_cases hx : x ∈ T
  · rw [tsum_eq_single ⟨x, hx⟩]
    · simp [PMF.uniformFintype_apply, hx]
    · intro y hy
      simp only [ite_eq_right_iff]
      intro heq
      exact False.elim (hy (Subtype.ext heq.symm))
  · simp [hx, show ∀ y : T, x ≠ y.1 from fun y h ↦ hx (h ▸ y.2)]

private lemma uniformOnFinset_typeClass_le_pi [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {m' : ℕ} {ν : ProbabilityMeasure α}
    (hν : ν ∈ empiricalTypes α m') (T : Finset (Fin (m' + 1) → α))
    (hT_eq : (T : Set (Fin (m' + 1) → α)) = typeClass m' ν) (hT : T.Nonempty)
    (x : Fin (m' + 1) → α) :
    uniformOnFinset T hT x ≤
      ((m' + 2 : ℝ≥0∞) ^ Fintype.card α) *
        PMF.pi (fun _ : Fin (m' + 1) ↦ pmfOfProbMeasure ν) x := by
  classical
  by_cases hx : x ∈ T
  · have hx_tc : x ∈ typeClass m' ν := hT_eq ▸ hx
    have hsanov := inv_pow_mul_exp_neg_mul_sanovRate_le_pi_typeClass ν hν
    rw [sanovRate_self, EReal.coe_ennreal_zero, mul_zero, EReal.exp_zero, mul_one] at hsanov
    have hmeas_eq : Measure.pi (fun _ : Fin (m' + 1) ↦ (ν : Measure α)) (typeClass m' ν) =
        (T.card : ℝ≥0∞) * PMF.pi (fun _ : Fin (m' + 1) ↦ pmfOfProbMeasure ν) x := by
      have hpi : Measure.pi (fun _ : Fin (m' + 1) ↦ (ν : Measure α)) =
          (PMF.pi (fun _ : Fin (m' + 1) ↦ pmfOfProbMeasure ν)).toMeasure := by
        rw [toMeasure_pmfPi]
        exact congrArg Measure.pi (funext fun _ ↦ (pmfOfProbMeasure_toMeasure ν).symm)
      have hfil : Finset.univ.filter (fun x' : Fin (m' + 1) → α ↦
          x' ∈ (T : Set (Fin (m' + 1) → α))) = T := by ext; simp
      rw [hpi, ← hT_eq, PMF.toMeasure_apply _ .of_discrete, tsum_fintype,
        Finset.sum_indicator_eq_sum_filter, hfil]
      rw [Finset.sum_congr rfl fun x' hx' ↦
        pmf_pi_const_on_typeClass hx_tc (hT_eq ▸ hx'), Finset.sum_const, nsmul_eq_mul]
    rw [hmeas_eq] at hsanov
    have hm2_ne0 : ((m' + 2 : ℝ≥0∞) ^ Fintype.card α) ≠ 0 :=
      pow_ne_zero _ (by simp)
    have hm2_netop : ((m' + 2 : ℝ≥0∞) ^ Fintype.card α) ≠ ⊤ :=
      ENNReal.pow_ne_top (by simp)
    have hT_ne0 : (T.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hT.card_pos.ne'
    have hT_netop : (T.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hmul1 : (1 : ℝ≥0∞) ≤ ((m' + 2 : ℝ≥0∞) ^ Fintype.card α) *
        ((T.card : ℝ≥0∞) * PMF.pi (fun _ : Fin (m' + 1) ↦ pmfOfProbMeasure ν) x) := by
      calc (1 : ℝ≥0∞)
          = ((m' + 2 : ℝ≥0∞) ^ Fintype.card α) *
              (((m' + 2 : ℝ≥0∞) ^ Fintype.card α)⁻¹) :=
            (ENNReal.mul_inv_cancel hm2_ne0 hm2_netop).symm
        _ ≤ ((m' + 2 : ℝ≥0∞) ^ Fintype.card α) *
              ((T.card : ℝ≥0∞) * PMF.pi (fun _ : Fin (m' + 1) ↦ pmfOfProbMeasure ν) x) :=
            mul_le_mul_of_nonneg_left hsanov zero_le
    simp only [uniformOnFinset_apply, hx, ↓reduceIte]
    calc (T.card : ℝ≥0∞)⁻¹
        = (T.card : ℝ≥0∞)⁻¹ * 1 := (mul_one _).symm
      _ ≤ (T.card : ℝ≥0∞)⁻¹ * (((m' + 2 : ℝ≥0∞) ^ Fintype.card α) *
            ((T.card : ℝ≥0∞) * PMF.pi (fun _ : Fin (m' + 1) ↦ pmfOfProbMeasure ν) x)) :=
          mul_le_mul_of_nonneg_left hmul1 zero_le
      _ = ((T.card : ℝ≥0∞)⁻¹ * (T.card : ℝ≥0∞)) * (((m' + 2 : ℝ≥0∞) ^ Fintype.card α) *
            PMF.pi (fun _ : Fin (m' + 1) ↦ pmfOfProbMeasure ν) x) := by ring
      _ = ((m' + 2 : ℝ≥0∞) ^ Fintype.card α) *
            PMF.pi (fun _ : Fin (m' + 1) ↦ pmfOfProbMeasure ν) x := by
          rw [ENNReal.inv_mul_cancel hT_ne0 hT_netop, one_mul]
  · simp [uniformOnFinset_apply, hx]

private lemma prodMetric_pos_of_dmcExtend_ne_zero'' (W : DiscreteChannel X Y)
    (q : StochasticMetric X Y) (hq_pos : ∀ x y, W x y ≠ 0 → 0 < q x y)
    {m : ℕ} {x : Fin m → X} {y : Fin m → Y} (hw : dmcExtend m W x y ≠ 0) :
    0 < prodMetric m q x y := by
  rw [dmcExtend_apply, PMF.pi_apply, Finset.prod_ne_zero_iff] at hw
  rw [prodMetric_apply]
  exact Finset.prod_pos fun i hi ↦ hq_pos (x i) (y i) (hw i hi)

/-- Lower bound on the tilted mismatched information density of the uniform distribution on a type
class `T` in terms of the single-block LM integrand and polynomial type-class overhead. -/
theorem tiltedMismatchInfoDensity_typeClass_ge [Fintype X] [Nonempty X]
    {m' k : ℕ} [MeasurableSpace (Fin k → X)] [MeasurableSingletonClass (Fin k → X)]
    (W : DiscreteChannel X Y) (q : StochasticMetric X Y)
    (hq_pos : ∀ x y, W x y ≠ 0 → 0 < q x y)
    {ν : ProbabilityMeasure (Fin k → X)} (hν : ν ∈ empiricalTypes (Fin k → X) m')
    (T : Finset (Fin (m' + 1) → (Fin k → X)))
    (hT_eq : (T : Set (Fin (m' + 1) → (Fin k → X))) = typeClass m' ν) (hT : T.Nonempty)
    {s : ℝ} (hs : 0 < s) (a_k : (Fin k → X) → ℝ)
    {x : Fin (m' + 1) → (Fin k → X)} {y : Fin (m' + 1) → (Fin k → Y)}
    (hx : x ∈ typeClass m' ν)
    (hw : dmcExtend (m' + 1) (dmcExtend k W) x y ≠ 0) :
    ((∑ i : Fin (m' + 1), lmIntegrand (pmfOfProbMeasure ν) (dmcExtend k W)
          (prodMetric k q) s a_k (x i) (y i) -
        (Fintype.card (Fin k → X) : ℝ) * Real.log (m' + 2 : ℝ) : ℝ) : EReal) ≤
      tiltedMismatchInfoDensity (uniformOnFinset T hT)
        (prodMetric (m' + 1) (prodMetric k q)) s x y := by
  classical
  let A := Fin k → X
  let B := Fin k → Y
  let ν_pmf : PMF A := pmfOfProbMeasure ν
  let μ_T : PMF (Fin (m' + 1) → A) := uniformOnFinset T hT
  have hw0 : ∀ i : Fin (m' + 1), dmcExtend k W (x i) (y i) ≠ 0 := by
    rw [dmcExtend_apply, PMF.pi_apply, Finset.prod_ne_zero_iff] at hw
    exact fun i ↦ hw i (Finset.mem_univ i)
  have hx0 : ∀ i : Fin (m' + 1), ν_pmf (x i) ≠ 0 :=
    fun i ↦ typeClass_eval_ne_zero hx i
  let w : A → B → ℝ := fun a b ↦ (prodMetric k q a b : ℝ) ^ s * Real.exp (a_k a)
  have hw_nn : ∀ a b, 0 ≤ w a b := fun a b ↦
    mul_nonneg (Real.rpow_nonneg (NNReal.coe_nonneg _) s) (Real.exp_pos (a_k a)).le
  have hw_pos : ∀ i : Fin (m' + 1), 0 < w (x i) (y i) := fun i ↦
    mul_pos (Real.rpow_pos_of_pos (NNReal.coe_pos.mpr
      (prodMetric_pos_of_dmcExtend_ne_zero'' W q hq_pos (hw0 i))) s) (Real.exp_pos (a_k (x i)))
  let C_a : ℝ := (m' + 1 : ℝ) * ∑ a : A, (ν_pmf a).toReal * a_k a
  have hsum_ak : ∀ x' ∈ typeClass m' ν, (∑ i : Fin (m' + 1), a_k (x' i)) = C_a :=
    fun x' hx' ↦ typeClass_sum_const hx' a_k
  let E_c : ℝ≥0∞ := ENNReal.ofReal (Real.exp C_a)
  have hEc0 : E_c ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos C_a)
  have hEctop : E_c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hprod_w : ∀ x' ∈ typeClass m' ν,
      ((prodMetric (m' + 1) (prodMetric k q) x' y : ℝ≥0∞) ^ s) * E_c =
        ∏ i : Fin (m' + 1), ENNReal.ofReal (w (x' i) (y i)) := fun x' hx' ↦ by
    have hC_eq : E_c = ∏ i : Fin (m' + 1), ENNReal.ofReal (Real.exp (a_k (x' i))) := by
      dsimp only [E_c]
      rw [← hsum_ak x' hx', Real.exp_sum,
        ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le]
    have hq_eq : (prodMetric (m' + 1) (prodMetric k q) x' y : ℝ≥0∞) ^ s =
        ∏ i : Fin (m' + 1), ENNReal.ofReal ((prodMetric k q (x' i) (y i) : ℝ) ^ s) := by
      rw [prodMetric_apply, ENNReal.ofNNReal_finsetProd]
      have hpow : (∏ i : Fin (m' + 1), (prodMetric k q (x' i) (y i) : ℝ≥0∞)) ^ s =
          ∏ i : Fin (m' + 1), (prodMetric k q (x' i) (y i) : ℝ≥0∞) ^ s := by
        induction (Finset.univ : Finset (Fin (m' + 1))) using Finset.induction_on with
        | empty => simp
        | insert i t hi ih =>
          rw [Finset.prod_insert hi, Finset.prod_insert hi,
            ENNReal.mul_rpow_of_ne_top ENNReal.coe_ne_top
              (ENNReal.prod_ne_top fun _ _ ↦ ENNReal.coe_ne_top), ih]
      rw [hpow]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg _) hs.le]
    rw [hq_eq, hC_eq, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (NNReal.coe_nonneg _) s)]
  have hden_le : tiltedMismatchDenom μ_T (prodMetric (m' + 1) (prodMetric k q)) s y * E_c ≤
      ((m' + 2 : ℝ≥0∞) ^ Fintype.card A) *
        ∏ i : Fin (m' + 1), ∑ a : A, ν_pmf a * ENNReal.ofReal (w a (y i)) := by
    rw [tiltedMismatchDenom_def, tsum_fintype, Finset.sum_mul]
    calc ∑ x' : Fin (m' + 1) → A,
          μ_T x' * (prodMetric (m' + 1) (prodMetric k q) x' y : ℝ≥0∞) ^ s * E_c
        = ∑ x' ∈ T, μ_T x' * ∏ i : Fin (m' + 1), ENNReal.ofReal (w (x' i) (y i)) := by
          rw [← Finset.sum_subset (Finset.subset_univ T)]
          · refine Finset.sum_congr rfl fun x' hx' ↦ ?_
            rw [mul_assoc, hprod_w x' (hT_eq ▸ hx')]
          · intro x' _ hx'
            have h0 : μ_T x' = 0 := by simp [μ_T, uniformOnFinset_apply, hx']
            simp [h0]
      _ ≤ ∑ x' ∈ T, (((m' + 2 : ℝ≥0∞) ^ Fintype.card A) *
              PMF.pi (fun _ : Fin (m' + 1) ↦ ν_pmf) x') *
            ∏ i : Fin (m' + 1), ENNReal.ofReal (w (x' i) (y i)) :=
          Finset.sum_le_sum fun x' _ ↦ mul_le_mul_of_nonneg_right
            (uniformOnFinset_typeClass_le_pi hν T hT_eq hT x') zero_le
      _ ≤ ∑ x' : Fin (m' + 1) → A, (((m' + 2 : ℝ≥0∞) ^ Fintype.card A) *
              PMF.pi (fun _ : Fin (m' + 1) ↦ ν_pmf) x') *
            ∏ i : Fin (m' + 1), ENNReal.ofReal (w (x' i) (y i)) :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ T)
      _ = ((m' + 2 : ℝ≥0∞) ^ Fintype.card A) * ∑ x' : Fin (m' + 1) → A,
            ∏ i : Fin (m' + 1), (ν_pmf (x' i) * ENNReal.ofReal (w (x' i) (y i))) := by
          simp_rw [mul_assoc, ← Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun x' _ ↦ ?_
          rw [PMF.pi_apply, Finset.prod_mul_distrib]
      _ = ((m' + 2 : ℝ≥0∞) ^ Fintype.card A) *
            ∏ i : Fin (m' + 1), ∑ a : A, ν_pmf a * ENNReal.ofReal (w a (y i)) := by
          rw [Fintype.prod_sum fun (i : Fin (m' + 1)) (a : A) ↦
            ν_pmf a * ENNReal.ofReal (w a (y i))]
  have hden_i_pos : ∀ i : Fin (m' + 1),
      0 < ∑ a : A, (ν_pmf a).toReal * w a (y i) := fun i ↦
    lt_of_lt_of_le (mul_pos (ENNReal.toReal_pos (hx0 i) (ν_pmf.apply_ne_top (x i))) (hw_pos i))
      (Finset.single_le_sum (f := fun a ↦ (ν_pmf a).toReal * w a (y i))
        (fun a _ ↦ mul_nonneg ENNReal.toReal_nonneg (hw_nn a (y i))) (Finset.mem_univ (x i)))
  have hden_i_eq : ∀ i : Fin (m' + 1),
      (∑ a : A, ν_pmf a * ENNReal.ofReal (w a (y i))) =
        ENNReal.ofReal (∑ a : A, (ν_pmf a).toReal * w a (y i)) := fun i ↦ by
    rw [ENNReal.ofReal_sum_of_nonneg fun a _ ↦ mul_nonneg ENNReal.toReal_nonneg (hw_nn a (y i))]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (ν_pmf.apply_ne_top a)]
  let D_prod : ℝ≥0∞ := ∏ i : Fin (m' + 1), ∑ a : A, ν_pmf a * ENNReal.ofReal (w a (y i))
  have hD_prod_pos : D_prod ≠ 0 := by
    dsimp only [D_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ by
      rw [hden_i_eq i]; exact ENNReal.ofReal_ne_zero_iff.mpr (hden_i_pos i)
  have hD_prod_netop : D_prod ≠ ⊤ := by
    dsimp only [D_prod]
    exact ENNReal.prod_ne_top fun i _ ↦ by rw [hden_i_eq i]; exact ENNReal.ofReal_ne_top
  have hm2_pow_ne0 : ((m' + 2 : ℝ≥0∞) ^ Fintype.card A) ≠ 0 := pow_ne_zero _ (by simp)
  have hm2_pow_netop : ((m' + 2 : ℝ≥0∞) ^ Fintype.card A) ≠ ⊤ := ENNReal.pow_ne_top (by simp)
  have hratio_le : (((m' + 2 : ℝ≥0∞) ^ Fintype.card A)⁻¹) *
        ∏ i : Fin (m' + 1), ENNReal.ofReal (w (x i) (y i) / ∑ a : A, (ν_pmf a).toReal * w a (y i)) ≤
      (prodMetric (m' + 1) (prodMetric k q) x y : ℝ≥0∞) ^ s /
        tiltedMismatchDenom μ_T (prodMetric (m' + 1) (prodMetric k q)) s y := by
    have hprod_div : (∏ i : Fin (m' + 1),
          ENNReal.ofReal (w (x i) (y i) / ∑ a : A, (ν_pmf a).toReal * w a (y i))) =
        (∏ i : Fin (m' + 1), ENNReal.ofReal (w (x i) (y i))) / D_prod := by
      have hterm : ∀ i : Fin (m' + 1),
          ENNReal.ofReal (w (x i) (y i) / ∑ a : A, (ν_pmf a).toReal * w a (y i)) =
            ENNReal.ofReal (w (x i) (y i)) / ∑ a : A, ν_pmf a * ENNReal.ofReal (w a (y i)) :=
        fun i ↦ by rw [hden_i_eq i, ENNReal.ofReal_div_of_pos (hden_i_pos i)]
      simp_rw [hterm]
      dsimp only [D_prod]
      clear hden_le
      induction (Finset.univ : Finset (Fin (m' + 1))) using Finset.induction_on with
      | empty => simp
      | insert i t hi ih =>
        rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.prod_insert hi]
        have hbi0 : (∑ a : A, ν_pmf a * ENNReal.ofReal (w a (y i))) ≠ 0 := by
          rw [hden_i_eq i]; exact ENNReal.ofReal_ne_zero_iff.mpr (hden_i_pos i)
        have hbitop : (∑ a : A, ν_pmf a * ENNReal.ofReal (w a (y i))) ≠ ⊤ := by
          rw [hden_i_eq i]; exact ENNReal.ofReal_ne_top
        rw [ih, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
          ENNReal.mul_inv (Or.inl hbi0) (Or.inl hbitop)]
        ring
    have hinv_eq : (((m' + 2 : ℝ≥0∞) ^ Fintype.card A)⁻¹) *
          ((∏ i : Fin (m' + 1), ENNReal.ofReal (w (x i) (y i))) / D_prod) =
        (∏ i : Fin (m' + 1), ENNReal.ofReal (w (x i) (y i))) /
          (((m' + 2 : ℝ≥0∞) ^ Fintype.card A) * D_prod) := by
      rw [div_eq_mul_inv, div_eq_mul_inv,
        ENNReal.mul_inv (Or.inl hm2_pow_ne0) (Or.inl hm2_pow_netop)]
      ring
    rw [hprod_div, hinv_eq]
    conv_rhs => rw [← ENNReal.mul_div_mul_right _ _ hEc0 hEctop, hprod_w x hx]
    exact ENNReal.div_le_div_left hden_le _
  have hlog_mono := ENNReal.log_monotone hratio_le
  rw [← tiltedMismatchInfoDensity_def] at hlog_mono
  have hlhs_log : ENNReal.log ((((m' + 2 : ℝ≥0∞) ^ Fintype.card A)⁻¹) *
        ∏ i : Fin (m' + 1),
          ENNReal.ofReal (w (x i) (y i) / ∑ a : A, (ν_pmf a).toReal * w a (y i))) =
      ((∑ i : Fin (m' + 1), lmIntegrand ν_pmf (dmcExtend k W) (prodMetric k q) s a_k (x i) (y i) -
        (Fintype.card A : ℝ) * Real.log (m' + 2 : ℝ) : ℝ) : EReal) := by
    have hm2_coe : ((m' + 2 : ℝ≥0∞)) = ENNReal.ofReal (m' + 2 : ℝ) := by
      simp [ENNReal.ofReal_add]
    have hinv_coe : (((m' + 2 : ℝ≥0∞) ^ Fintype.card A)⁻¹) =
        ENNReal.ofReal (((m' + 2 : ℝ) ^ Fintype.card A)⁻¹) := by
      rw [hm2_coe, ← ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_inv_of_pos (pow_pos (by positivity) _)]
    have hprod_coe : (∏ i : Fin (m' + 1),
          ENNReal.ofReal (w (x i) (y i) / ∑ a : A, (ν_pmf a).toReal * w a (y i))) =
        ENNReal.ofReal (∏ i : Fin (m' + 1),
          w (x i) (y i) / ∑ a : A, (ν_pmf a).toReal * w a (y i)) :=
      (ENNReal.ofReal_prod_of_nonneg fun i _ ↦ div_nonneg (hw_nn (x i) (y i))
        (hden_i_pos i).le).symm
    have hpos_i : ∀ i : Fin (m' + 1),
        0 < w (x i) (y i) / ∑ a : A, (ν_pmf a).toReal * w a (y i) :=
      fun i ↦ div_pos (hw_pos i) (hden_i_pos i)
    have htot_pos : 0 < ((m' + 2 : ℝ) ^ Fintype.card A)⁻¹ *
        ∏ i : Fin (m' + 1), w (x i) (y i) / ∑ a : A, (ν_pmf a).toReal * w a (y i) :=
      mul_pos (inv_pos.mpr (pow_pos (by positivity) _)) (Finset.prod_pos fun i _ ↦ hpos_i i)
    rw [hinv_coe, hprod_coe, ← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg (by positivity) _)),
      ENNReal.log_ofReal_of_pos htot_pos,
      Real.log_mul (inv_pos.mpr (pow_pos (by positivity) _)).ne'
        (Finset.prod_pos fun i _ ↦ hpos_i i).ne',
      Real.log_inv, Real.log_pow, Real.log_prod fun i _ ↦ (hpos_i i).ne']
    congr 1
    have hsum_lm : (∑ i : Fin (m' + 1), Real.log
          (w (x i) (y i) / ∑ a : A, (ν_pmf a).toReal * w a (y i))) =
        ∑ i : Fin (m' + 1),
          lmIntegrand ν_pmf (dmcExtend k W) (prodMetric k q) s a_k (x i) (y i) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [lmIntegrand_def, ite_eq_right_iff.mpr fun h ↦ absurd h (mul_ne_zero (hx0 i) (hw0 i))]
    rw [hsum_lm]; ring
  exact hlhs_log ▸ hlog_mono

private lemma probLe_channelJointPMF_eq_sum [Fintype α] [Finite β] (P : PMF α)
    (W : DiscreteChannel α β) (f : α × β → EReal) (r : ℝ) :
    probLe (channelJointPMF P W) f r =
      ∑ x : α, (P x).toReal * ((W x).toOuterMeasure {y | f (x, y) ≤ (r : EReal)}).toReal := by
  classical
  let _ : Fintype β := Fintype.ofFinite β
  rw [probLe_def, PMF.toOuterMeasure_apply, tsum_fintype, Fintype.sum_prod_type,
    ENNReal.toReal_sum fun x _ ↦ ENNReal.sum_ne_top.mpr fun y _ ↦
      ne_top_of_le_ne_top ((channelJointPMF P W).apply_ne_top (x, y))
        (Set.indicator_le_self _ _ _)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hinner : ∑ y : β, {z : α × β | f z ≤ (r : EReal)}.indicator (⇑(channelJointPMF P W)) (x, y) =
      P x * (W x).toOuterMeasure {y | f (x, y) ≤ (r : EReal)} := by
    rw [PMF.toOuterMeasure_apply, tsum_fintype, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : f (x, y) ≤ (r : EReal)
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, channelJointPMF_apply]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, mul_zero]
  rw [hinner, ENNReal.toReal_mul]

/-- Hoeffding tail bound for the normalized tilted mismatched information density of the uniform
distribution on a type class `T` of length-`(m' + 1)` blocks of `k`-tuples. -/
theorem probLe_typeClass_hoeffding_le [Fintype X] [Fintype Y]
    {m' k n : ℕ} [MeasurableSpace (Fin k → X)] [MeasurableSingletonClass (Fin k → X)]
    (W : DiscreteChannel X Y) (q : StochasticMetric X Y)
    {ν : ProbabilityMeasure (Fin k → X)} (_hν : ν ∈ empiricalTypes (Fin k → X) m')
    (T : Finset (Fin (m' + 1) → (Fin k → X)))
    (hT_eq : (T : Set (Fin (m' + 1) → (Fin k → X))) = typeClass m' ν) (hT : T.Nonempty)
    (s : ℝ) (a_k : (Fin k → X) → ℝ) {r ε_H B : ℝ} (hε_H : 0 < ε_H) (_hB0 : 0 ≤ B)
    (hB : ∀ (a : Fin k → X) (b : Fin k → Y), pmfOfProbMeasure ν a * dmcExtend k W a b ≠ 0 →
      |(k : ℝ)⁻¹ * lmIntegrand (pmfOfProbMeasure ν) (dmcExtend k W)
        (prodMetric k q) s a_k a b| ≤ B)
    (hsub : ∀ x ∈ typeClass m' ν, ∀ y : Fin (m' + 1) → (Fin k → Y),
      dmcExtend (m' + 1) (dmcExtend k W) x y ≠ 0 →
      ((n : ℝ)⁻¹ : EReal) * tiltedMismatchInfoDensity (uniformOnFinset T hT)
        (prodMetric (m' + 1) (prodMetric k q)) s x y ≤ (r : EReal) →
      ((m' + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (m' + 1),
        (k : ℝ)⁻¹ * lmIntegrand (pmfOfProbMeasure ν) (dmcExtend k W)
          (prodMetric k q) s a_k (x i) (y i) ≤
        lmRate W q k (pmfOfProbMeasure ν) s a_k - ε_H) :
    probLe (channelJointPMF (uniformOnFinset T hT) (dmcExtend (m' + 1) (dmcExtend k W)))
        (fun z ↦ ((n : ℝ)⁻¹ : EReal) *
          tiltedMismatchInfoDensity (uniformOnFinset T hT)
            (prodMetric (m' + 1) (prodMetric k q)) s z.1 z.2) r ≤
      Real.exp (-2 * ((m' + 1 : ℕ) : ℝ) * ε_H ^ 2 / (2 * (B + 1)) ^ 2) := by
  classical
  let A := Fin k → X
  let B' := Fin k → Y
  let _ : MeasurableSpace B' := ⊤
  have _ : MeasurableSingletonClass B' := ⟨fun _ ↦ trivial⟩
  let ν_pmf : PMF A := pmfOfProbMeasure ν
  let μ_T : PMF (Fin (m' + 1) → A) := uniformOnFinset T hT
  let M_exp : ℝ := Real.exp (-2 * ((m' + 1 : ℕ) : ℝ) * ε_H ^ 2 / (2 * (B + 1)) ^ 2)
  rw [probLe_channelJointPMF_eq_sum]
  have hrow : ∀ x : Fin (m' + 1) → A,
      (μ_T x).toReal * ((dmcExtend (m' + 1) (dmcExtend k W) x).toOuterMeasure
        {y | ((n : ℝ)⁻¹ : EReal) * tiltedMismatchInfoDensity μ_T
          (prodMetric (m' + 1) (prodMetric k q)) s x y ≤ (r : EReal)}).toReal ≤
      (μ_T x).toReal * M_exp := fun x ↦ by
    by_cases hx : x ∈ T
    · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      have hx_tc : x ∈ typeClass m' ν := hT_eq ▸ hx
      let Wx : PMF (Fin (m' + 1) → B') := PMF.pi (fun i : Fin (m' + 1) ↦ dmcExtend k W (x i))
      let P_x : Measure (Fin (m' + 1) → B') := Measure.pi (fun i ↦ (dmcExtend k W (x i)).toMeasure)
      have hWx_eq : dmcExtend (m' + 1) (dmcExtend k W) x = Wx := by
        ext y; rw [dmcExtend_apply]
      let Z : Fin (m' + 1) → (Fin (m' + 1) → B') → ℝ := fun i y ↦
        (k : ℝ)⁻¹ * lmIntegrand ν_pmf (dmcExtend k W) (prodMetric k q) s a_k (x i) (y i)
      have h_indep : iIndepFun Z P_x :=
        iIndepFun_pi (X := fun i b ↦ (k : ℝ)⁻¹ *
          lmIntegrand ν_pmf (dmcExtend k W) (prodMetric k q) s a_k (x i) b)
          fun i ↦ (Measurable.of_discrete).aemeasurable
      have h_meas : ∀ i : Fin (m' + 1), AEMeasurable (Z i) P_x := fun i ↦
        ((Measurable.of_discrete : Measurable fun b : B' ↦ (k : ℝ)⁻¹ *
          lmIntegrand ν_pmf (dmcExtend k W) (prodMetric k q) s a_k (x i) b).comp
          (measurable_pi_apply i)).aemeasurable
      have h_ae : ∀ i : Fin (m' + 1), ∀ᵐ y ∂P_x, Z i y ∈ Set.Icc (-(B + 1)) (B + 1) := fun i ↦ by
        have hnull : P_x {y | dmcExtend k W (x i) (y i) = 0} = 0 := by
          dsimp only [P_x]
          rw [← toMeasure_pmfPi (fun j ↦ dmcExtend k W (x j)),
            PMF.toMeasure_apply _ .of_discrete, tsum_fintype]
          refine Finset.sum_eq_zero fun y _ ↦ ?_
          by_cases h0 : dmcExtend k W (x i) (y i) = 0
          · rw [Set.indicator_of_mem h0, PMF.pi_apply]
            exact Finset.prod_eq_zero (Finset.mem_univ i) h0
          · rw [Set.indicator_of_notMem h0]
        refine ae_iff.mpr (measure_mono_null (fun y hy ↦ ?_) hnull)
        change ¬ Z i y ∈ Set.Icc (-(B + 1)) (B + 1) at hy
        simp only [Z, Set.mem_Icc, not_and_or, not_le] at hy
        change dmcExtend k W (x i) (y i) = 0
        by_contra hne
        have hbd := abs_le.mp (hB (x i) (y i) (mul_ne_zero (typeClass_eval_ne_zero hx_tc i) hne))
        rcases hy with hlt | hgt <;> linarith
      have h_int : ∀ i : Fin (m' + 1), ∫ y, Z i y ∂P_x =
          ∑ b : B', (dmcExtend k W (x i) b).toReal *
            ((k : ℝ)⁻¹ * lmIntegrand ν_pmf (dmcExtend k W) (prodMetric k q) s a_k (x i) b) :=
        fun i ↦ by
          have hmp := MeasureTheory.measurePreserving_eval
            (fun j ↦ (dmcExtend k W (x j)).toMeasure) i
          let f_eval : B' → ℝ := fun b ↦ (k : ℝ)⁻¹ *
            lmIntegrand ν_pmf (dmcExtend k W) (prodMetric k q) s a_k (x i) b
          dsimp only [P_x]
          change ∫ y, f_eval (Function.eval i y) ∂(Measure.pi fun j ↦
            (dmcExtend k W (x j)).toMeasure) = _
          rw [← integral_map hmp.measurable.aemeasurable
            (Measurable.of_discrete : Measurable f_eval).aestronglyMeasurable, hmp.map_eq,
            integral_fintype Integrable.of_finite]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b),
            smul_eq_mul]
      let g_row : A → ℝ := fun a ↦ ∑ b : B', (dmcExtend k W a b).toReal *
        ((k : ℝ)⁻¹ * lmIntegrand ν_pmf (dmcExtend k W) (prodMetric k q) s a_k a b)
      have hmean_sum : ((m' + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (m' + 1), ∫ y, Z i y ∂P_x =
          lmRate W q k ν_pmf s a_k := by
        have hrow_sum : (∑ i : Fin (m' + 1), ∫ y, Z i y ∂P_x) = ∑ i : Fin (m' + 1), g_row (x i) :=
          Finset.sum_congr rfl fun i _ ↦ h_int i
        rw [hrow_sum, typeClass_sum_const hx_tc g_row]
        push_cast
        rw [inv_mul_cancel_left₀ (by positivity), lmRate_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        dsimp only [g_row]
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ ↦ by ring
      have hhoeff := hoeffding_empiricalMean_le_neg_le h_indep h_meas h_ae
        (by linarith : -(B + 1) ≤ B + 1) hε_H.le
      have heq_diff : (B + 1) - (-(B + 1)) = 2 * (B + 1) := by ring
      rw [heq_diff] at hhoeff
      let S₁ : Set (Fin (m' + 1) → B') := {y | ((n : ℝ)⁻¹ : EReal) *
        tiltedMismatchInfoDensity μ_T (prodMetric (m' + 1) (prodMetric k q)) s x y ≤ (r : EReal)}
      let S₂ : Set (Fin (m' + 1) → B') := {y | ((m' + 1 : ℕ) : ℝ)⁻¹ *
        ∑ i : Fin (m' + 1), (Z i y - ∫ y', Z i y' ∂P_x) ≤ -ε_H}
      have hmono : (Wx.toOuterMeasure S₁).toReal ≤ (Wx.toOuterMeasure S₂).toReal := by
        rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
        refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top
          ((tsum_le_tsum fun y ↦ Set.indicator_le_self _ _ y).trans_eq Wx.tsum_coe))
          (tsum_le_tsum fun y ↦ ?_)
        by_cases hy0 : Wx y = 0
        · exact le_trans (Set.indicator_le_self _ _ y) (le_trans (le_of_eq hy0) zero_le)
        · by_cases hy1 : y ∈ S₁
          · have hsub_y := hsub x hx_tc y (hWx_eq ▸ hy0) hy1
            have hy2 : y ∈ S₂ := by
              change ((m' + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (m' + 1), (Z i y - ∫ y', Z i y' ∂P_x) ≤
                -ε_H
              rw [Finset.sum_sub_distrib, mul_sub, hmean_sum]
              dsimp only [Z] at hsub_y ⊢
              linarith
            rw [Set.indicator_of_mem hy1, Set.indicator_of_mem hy2]
          · rw [Set.indicator_of_notMem hy1]; exact zero_le
      have hPx_eq : (Wx.toOuterMeasure S₂).toReal = P_x.real S₂ := by
        dsimp only [P_x, Wx]
        rw [Measure.real, ← toMeasure_pmfPi, PMF.toMeasure_apply _ .of_discrete,
          PMF.toOuterMeasure_apply]
      rw [hWx_eq]
      exact hmono.trans (hPx_eq ▸ hhoeff)
    · have h0 : μ_T x = 0 := by simp [μ_T, uniformOnFinset_apply, hx]
      simp [h0]
  calc ∑ x : Fin (m' + 1) → A,
        (μ_T x).toReal * ((dmcExtend (m' + 1) (dmcExtend k W) x).toOuterMeasure
        {y | ((n : ℝ)⁻¹ : EReal) * tiltedMismatchInfoDensity μ_T
          (prodMetric (m' + 1) (prodMetric k q)) s x y ≤ (r : EReal)}).toReal
      ≤ ∑ x : Fin (m' + 1) → A, (μ_T x).toReal * M_exp :=
        Finset.sum_le_sum fun x _ ↦ hrow x
    _ = M_exp := by rw [← Finset.sum_mul, μ_T.sum_toReal_eq_one, one_mul]

/-- Transport a block input `PMF (Fin m₁ → A)` along an index equality `m₁ = m₂`. -/
@[nolint defsWithUnderscore]
def reindexBlockPMF {m₁ m₂ : ℕ} (h : m₁ = m₂) {A : Type*} (P : PMF (Fin m₁ → A)) :
    PMF (Fin m₂ → A) :=
  h ▸ P

/-- Definitional unfolding of `reindexBlockPMF`. -/
theorem reindexBlockPMF_def {m₁ m₂ : ℕ} (h : m₁ = m₂) {A : Type*} (P : PMF (Fin m₁ → A)) :
    reindexBlockPMF h P = h ▸ P := by rfl

/-- `probLe` of normalized `tiltedMismatchInfoDensity` is invariant under `reindexBlockPMF`. -/
theorem probLe_reindexBlockPMF {k m₁ m₂ n : ℕ} (hm : m₁ = m₂) (P : PMF (Fin m₁ → (Fin k → X)))
    (W : DiscreteChannel X Y) (q : StochasticMetric X Y) (s r : ℝ) :
    probLe (channelJointPMF (reindexBlockPMF hm P) (dmcExtend m₂ (dmcExtend k W)))
        (fun z ↦ ((n : ℝ)⁻¹ : EReal) *
          tiltedMismatchInfoDensity (reindexBlockPMF hm P)
            (prodMetric m₂ (prodMetric k q)) s z.1 z.2) r =
      probLe (channelJointPMF P (dmcExtend m₁ (dmcExtend k W)))
        (fun z ↦ ((n : ℝ)⁻¹ : EReal) *
          tiltedMismatchInfoDensity P (prodMetric m₁ (prodMetric k q)) s z.1 z.2) r := by
  subst hm; rfl

end TypeClassHelpers

/-! ### Fixed-`k` LM achievability -/

section FixedKLMAchievability

variable {X Y : Type*}

private lemma tendsto_lmRate_of_quantization [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {k : ℕ} [MeasurableSpace (Fin k → X)] [MeasurableSingletonClass (Fin k → X)]
    (W : DiscreteChannel X Y) (q : StochasticMetric X Y)
    (hq_pos : ∀ x y, W x y ≠ 0 → 0 < q x y) (hk : 1 ≤ k)
    (P_k : PMF (Fin k → X)) (s : ℝ) (a_k : (Fin k → X) → ℝ) :
    ∃ (ν_seq : ℕ → ProbabilityMeasure (Fin k → X)),
      (∀ m' : ℕ, ν_seq m' ∈ empiricalTypes (Fin k → X) m') ∧
      (∀ m' : ℕ, ∀ a, pmfOfProbMeasure (ν_seq m') a ≠ 0 → P_k a ≠ 0) ∧
      Tendsto (fun m' : ℕ ↦ lmRate W q k (pmfOfProbMeasure (ν_seq m')) s a_k)
        atTop (𝓝 (lmRate W q k P_k s a_k)) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ m' : ℕ in atTop,
        ∀ (a : Fin k → X) (b : Fin k → Y),
          pmfOfProbMeasure (ν_seq m') a * dmcExtend k W a b ≠ 0 →
            |(k : ℝ)⁻¹ * lmIntegrand (pmfOfProbMeasure (ν_seq m')) (dmcExtend k W)
              (prodMetric k q) s a_k a b| ≤ B := by
  classical
  let A := Fin k → X
  let B' := Fin k → Y
  let P_prob : ProbabilityMeasure A := P_k.toMeasure.toProbabilityMeasure
  choose ν_seq hmem hac hl1 using
    fun m' : ℕ ↦ exists_empiricalTypes_absolutelyContinuous_l1_le P_prob m'
  have hsupp : ∀ m' a, pmfOfProbMeasure (ν_seq m') a ≠ 0 → P_k a ≠ 0 := fun m' a hne hp0 ↦ by
    apply hne
    rw [pmfOfProbMeasure_apply]
    exact hac m' (by
      change P_k.toMeasure {a} = 0
      rw [PMF.toMeasure_apply_singleton P_k a (measurableSet_singleton a), hp0])
  have hlim_atom : ∀ a : A,
      Tendsto (fun m' : ℕ ↦ (pmfOfProbMeasure (ν_seq m') a).toReal)
        atTop (𝓝 (P_k a).toReal) := fun a ↦ by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun m' : ℕ ↦ (Fintype.card A : ℝ) * (1 / ((m' : ℝ) + 1)))
      (fun _ ↦ norm_nonneg _) (fun m' ↦ ?_) ?_
    · rw [Real.norm_eq_abs, pmfOfProbMeasure_toReal,
        show (P_k a).toReal = (P_prob : Measure A).real {a} by
          change (P_k a).toReal = P_k.toMeasure.real {a}
          rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a)],
        show (Fintype.card A : ℝ) * (1 / ((m' : ℝ) + 1)) =
          (Fintype.card A : ℝ) / ((m' : ℝ) + 1) by ring]
      exact (Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ a)).trans (hl1 m')
    · rw [← mul_zero (Fintype.card A : ℝ)]
      exact tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat
  have hev_half : ∀ᶠ m' : ℕ in atTop,
      ∀ a : A, P_k a ≠ 0 → (P_k a).toReal / 2 ≤ (pmfOfProbMeasure (ν_seq m') a).toReal := by
    have h_each : ∀ a : A, ∀ᶠ m' : ℕ in atTop,
        P_k a ≠ 0 → (P_k a).toReal / 2 ≤ (pmfOfProbMeasure (ν_seq m') a).toReal := fun a ↦ by
      by_cases ha : P_k a = 0
      · exact Eventually.of_forall fun _ h ↦ absurd ha h
      · have hpos := ENNReal.toReal_pos ha (P_k.apply_ne_top a)
        exact ((tendsto_order.1 (hlim_atom a)).1 ((P_k a).toReal / 2) (half_lt_self hpos)).mono
          fun _ hm _ ↦ hm.le
    exact Filter.eventually_all.mpr h_each
  let w : A → B' → ℝ := fun a b ↦ (prodMetric k q a b : ℝ) ^ s * Real.exp (a_k a)
  have hw_nn : ∀ a b, 0 ≤ w a b := fun a b ↦
    mul_nonneg (Real.rpow_nonneg (NNReal.coe_nonneg _) s) (Real.exp_pos (a_k a)).le
  have hlim_rate : Tendsto (fun m' : ℕ ↦ lmRate W q k (pmfOfProbMeasure (ν_seq m')) s a_k)
      atTop (𝓝 (lmRate W q k P_k s a_k)) := by
    simp only [lmRate_def]
    refine tendsto_const_nhds.mul (tendsto_finsetSum _ fun a _ ↦
      tendsto_finsetSum _ fun b _ ↦ ?_)
    by_cases hjoint : P_k a * dmcExtend k W a b = 0
    · have hzero : ∀ m', (pmfOfProbMeasure (ν_seq m') a).toReal *
          (dmcExtend k W a b).toReal *
          lmIntegrand (pmfOfProbMeasure (ν_seq m')) (dmcExtend k W) (prodMetric k q) s a_k a b =
          0 := fun m' ↦ by
        rcases mul_eq_zero.mp hjoint with hp0 | hw0
        · have hν0 : pmfOfProbMeasure (ν_seq m') a = 0 :=
            by_contra fun hne ↦ (hsupp m' a hne) hp0
          simp only [hν0, ENNReal.toReal_zero, zero_mul]
        · simp only [hw0, ENNReal.toReal_zero, mul_zero, zero_mul]
      have hlim0 : (P_k a).toReal * (dmcExtend k W a b).toReal *
          lmIntegrand P_k (dmcExtend k W) (prodMetric k q) s a_k a b = 0 := by
        rcases mul_eq_zero.mp hjoint with hp0 | hw0
        · simp only [hp0, ENNReal.toReal_zero, zero_mul]
        · simp only [hw0, ENNReal.toReal_zero, mul_zero, zero_mul]
      simp_rw [hzero, hlim0]
      exact tendsto_const_nhds
    · have hpa := left_ne_zero_of_mul hjoint
      have hwb := right_ne_zero_of_mul hjoint
      have hpa_pos := ENNReal.toReal_pos hpa (P_k.apply_ne_top a)
      have hw_pos : 0 < w a b := mul_pos (Real.rpow_pos_of_pos
        (NNReal.coe_pos.mpr (prodMetric_pos_of_dmcExtend_ne_zero'' W q hq_pos hwb)) s)
        (Real.exp_pos (a_k a))
      have hD_lim_pos : 0 < ∑ x' : A, (P_k x').toReal * w x' b :=
        lt_of_lt_of_le (mul_pos hpa_pos hw_pos)
          (Finset.single_le_sum (f := fun x' ↦ (P_k x').toReal * w x' b)
            (fun x' _ ↦ mul_nonneg ENNReal.toReal_nonneg (hw_nn x' b)) (Finset.mem_univ a))
      have hD_tend : Tendsto (fun m' ↦ ∑ x' : A, (pmfOfProbMeasure (ν_seq m') x').toReal * w x' b)
          atTop (𝓝 (∑ x' : A, (P_k x').toReal * w x' b)) :=
        tendsto_finsetSum _ fun x' _ ↦ (hlim_atom x').mul_const (w x' b)
      have hlog_tend : Tendsto (fun m' ↦ Real.log (w a b /
            ∑ x' : A, (pmfOfProbMeasure (ν_seq m') x').toReal * w x' b))
          atTop (𝓝 (Real.log (w a b / ∑ x' : A, (P_k x').toReal * w x' b))) :=
        (Real.continuousAt_log (div_pos hw_pos hD_lim_pos).ne').tendsto.comp
          (tendsto_const_nhds.div hD_tend hD_lim_pos.ne')
      have hev_eq : ∀ᶠ m' : ℕ in atTop,
          (pmfOfProbMeasure (ν_seq m') a).toReal * (dmcExtend k W a b).toReal *
            lmIntegrand (pmfOfProbMeasure (ν_seq m')) (dmcExtend k W) (prodMetric k q) s a_k a b =
          (pmfOfProbMeasure (ν_seq m') a).toReal * (dmcExtend k W a b).toReal *
            Real.log (w a b / ∑ x' : A, (pmfOfProbMeasure (ν_seq m') x').toReal * w x' b) :=
        hev_half.mono fun m' hm' ↦ by
          have hpos : 0 < (pmfOfProbMeasure (ν_seq m') a).toReal :=
            lt_of_lt_of_le (half_pos hpa_pos) (hm' a hpa)
          have hne0 : pmfOfProbMeasure (ν_seq m') a ≠ 0 := fun h0 ↦ by simp [h0] at hpos
          rw [lmIntegrand_def, ite_eq_right_iff.mpr fun h ↦ absurd h (mul_ne_zero hne0 hwb)]
      have hlim_eq : (P_k a).toReal * (dmcExtend k W a b).toReal *
          lmIntegrand P_k (dmcExtend k W) (prodMetric k q) s a_k a b =
          (P_k a).toReal * (dmcExtend k W a b).toReal *
            Real.log (w a b / ∑ x' : A, (P_k x').toReal * w x' b) := by
        rw [lmIntegrand_def, ite_eq_right_iff.mpr fun h ↦ absurd h hjoint]
      rw [hlim_eq]
      exact (((hlim_atom a).mul_const _).mul hlog_tend).congr' (hev_eq.mono fun _ h ↦ h.symm)
  let f_ub : A → B' → ℝ := fun a b ↦
    if P_k a * dmcExtend k W a b = 0 then 0
    else (k : ℝ)⁻¹ * max (|Real.log (w a b / ((P_k a).toReal / 2 * w a b))|)
      (|Real.log (w a b / ∑ x' : A, w x' b)|)
  let B_val : ℝ := Finset.univ.sup' Finset.univ_nonempty fun p : A × B' ↦ f_ub p.1 p.2
  have hB0 : 0 ≤ B_val := le_trans (by
    dsimp only [f_ub]
    split_ifs <;>
      [exact le_rfl; exact mul_nonneg (by positivity) (le_max_of_le_left (abs_nonneg _))])
    (Finset.le_sup' (fun p : A × B' ↦ f_ub p.1 p.2) (Finset.mem_univ (Classical.arbitrary _)))
  have hev_bd : ∀ᶠ m' : ℕ in atTop, ∀ (a : A) (b : B'),
      pmfOfProbMeasure (ν_seq m') a * dmcExtend k W a b ≠ 0 →
        |(k : ℝ)⁻¹ * lmIntegrand (pmfOfProbMeasure (ν_seq m')) (dmcExtend k W)
          (prodMetric k q) s a_k a b| ≤ B_val := hev_half.mono fun m' hm' a b hjoint ↦ by
    have hνa := left_ne_zero_of_mul hjoint
    have hpa := hsupp m' a hνa
    have hwb := right_ne_zero_of_mul hjoint
    have hjoint_P : P_k a * dmcExtend k W a b ≠ 0 := mul_ne_zero hpa hwb
    have hpa_pos := ENNReal.toReal_pos hpa (P_k.apply_ne_top a)
    have hwa_pos : 0 < w a b := mul_pos (Real.rpow_pos_of_pos
      (NNReal.coe_pos.mpr (prodMetric_pos_of_dmcExtend_ne_zero'' W q hq_pos hwb)) s)
      (Real.exp_pos (a_k a))
    have hD_lo : (P_k a).toReal / 2 * w a b ≤
        ∑ x' : A, (pmfOfProbMeasure (ν_seq m') x').toReal * w x' b :=
      (mul_le_mul_of_nonneg_right (hm' a hpa) (hw_nn a b)).trans
        (Finset.single_le_sum (f := fun x' ↦ (pmfOfProbMeasure (ν_seq m') x').toReal * w x' b)
          (fun x' _ ↦ mul_nonneg ENNReal.toReal_nonneg (hw_nn x' b)) (Finset.mem_univ a))
    have hD_hi : ∑ x' : A, (pmfOfProbMeasure (ν_seq m') x').toReal * w x' b ≤ ∑ x' : A, w x' b :=
      Finset.sum_le_sum fun x' _ ↦ mul_le_of_le_one_left (hw_nn x' b)
        (ENNReal.toReal_le_of_le_ofReal zero_le_one
          (by simpa using (pmfOfProbMeasure (ν_seq m')).coe_le_one x'))
    have hD_lo_pos : 0 < (P_k a).toReal / 2 * w a b := mul_pos (half_pos hpa_pos) hwa_pos
    have hD_pos : 0 < ∑ x' : A, (pmfOfProbMeasure (ν_seq m') x').toReal * w x' b :=
      lt_of_lt_of_le hD_lo_pos hD_lo
    have hD_hi_pos : 0 < ∑ x' : A, w x' b := lt_of_lt_of_le hD_pos hD_hi
    have hr_lo : w a b / ∑ x' : A, w x' b ≤
        w a b / ∑ x' : A, (pmfOfProbMeasure (ν_seq m') x').toReal * w x' b :=
      div_le_div_of_nonneg_left hwa_pos.le hD_pos hD_hi
    have hr_hi : w a b / ∑ x' : A, (pmfOfProbMeasure (ν_seq m') x').toReal * w x' b ≤
        w a b / ((P_k a).toReal / 2 * w a b) :=
      div_le_div_of_nonneg_left hwa_pos.le hD_lo_pos hD_lo
    have hlog_lo := Real.log_le_log (div_pos hwa_pos hD_hi_pos) hr_lo
    have hlog_hi := Real.log_le_log (div_pos hwa_pos hD_pos) hr_hi
    have habs_log :
        |Real.log (w a b / ∑ x' : A, (pmfOfProbMeasure (ν_seq m') x').toReal * w x' b)| ≤
        max (|Real.log (w a b / ((P_k a).toReal / 2 * w a b))|)
          (|Real.log (w a b / ∑ x' : A, w x' b)|) := by
      rw [abs_le]
      exact ⟨le_trans (neg_le_neg (le_max_right _ _)) (le_trans (neg_abs_le _) hlog_lo),
        hlog_hi.trans (le_trans (le_abs_self _) (le_max_left _ _))⟩
    rw [lmIntegrand_def, ite_eq_right_iff.mpr fun h ↦ absurd h hjoint,
      abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg k))]
    have hstep : (k : ℝ)⁻¹ * |Real.log (w a b /
        ∑ x' : A, (pmfOfProbMeasure (ν_seq m') x').toReal * w x' b)| ≤ f_ub a b := by
      rw [show f_ub a b = (k : ℝ)⁻¹ * max (|Real.log (w a b / ((P_k a).toReal / 2 * w a b))|)
          (|Real.log (w a b / ∑ x' : A, w x' b)|) from
        ite_eq_right_iff.mpr fun h ↦ absurd h hjoint_P]
      exact mul_le_mul_of_nonneg_left habs_log (inv_nonneg.mpr (Nat.cast_nonneg k))
    exact hstep.trans (Finset.le_sup' (fun p : A × B' ↦ f_ub p.1 p.2) (Finset.mem_univ (a, b)))
  exact ⟨ν_seq, hmem, hsupp, hlim_rate, B_val, hB0, hev_bd⟩

private lemma ereal_coe_le_of_forall_sub_pos_le' {α : ℝ} {x : EReal}
    (h : ∀ ε > 0, ((α - ε : ℝ) : EReal) ≤ x) : (α : EReal) ≤ x := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨y, hyx, hyα⟩ := EReal.exists_between_coe_real hlt
  have hlt' : ((α - (α - y) / 2 : ℝ) : EReal) ≤ (y : EReal) :=
    le_trans (h ((α - y) / 2) (by linarith [EReal.coe_lt_coe_iff.mp hyα])) hyx.le
  rw [EReal.coe_le_coe_iff] at hlt'
  linarith [EReal.coe_lt_coe_iff.mp hyα]

private lemma ereal_coe_mul_le_coe_iff' (n : ℕ) (x α : ℝ) :
    ((n : ℝ)⁻¹ : EReal) * (x : EReal) ≤ (α : EReal) ↔ (n : ℝ)⁻¹ * x ≤ α := by
  rw [← EReal.coe_inv (n : ℝ), ← EReal.coe_mul, EReal.coe_le_coe_iff]

private lemma div_mul_le_self' (k n : ℕ) : n / k * k ≤ n := by
  nth_rw 2 [← show n / k * k + n % k = n by rw [mul_comm]; exact Nat.div_add_mod n k]
  exact Nat.le_add_right _ _

private lemma tendsto_div_mul_div' (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ ↦ ((n / k * k : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
  have h1 : ∀ᶠ n : ℕ in atTop, 1 - (k : ℝ) / (n : ℝ) ≤ ((n / k * k : ℕ) : ℝ) / (n : ℝ) ∧
      ((n / k * k : ℕ) : ℝ) / (n : ℝ) ≤ 1 :=
    (eventually_ge_atTop 1).mono fun n hn ↦ by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hle1 : ((n / k * k : ℕ) : ℝ) ≤ n := by exact_mod_cast div_mul_le_self' k n
      have hge1 : (n : ℝ) - k ≤ ((n / k * k : ℕ) : ℝ) := by
        have hnat : n ≤ n / k * k + k := by
          have := Nat.div_add_mod n k
          have := Nat.mod_lt n hk
          nlinarith
        have hcast : (n : ℝ) ≤ ((n / k * k : ℕ) : ℝ) + k := by exact_mod_cast hnat
        linarith
      refine ⟨(le_div_iff₀ hn_pos).mpr ?_, (div_le_one hn_pos).mpr hle1⟩
      calc (1 - (k : ℝ) / (n : ℝ)) * (n : ℝ) = (n : ℝ) - k := by field_simp [hn_pos.ne']
        _ ≤ ((n / k * k : ℕ) : ℝ) := hge1
  have hlim : Tendsto (fun n : ℕ ↦ 1 - (k : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds
    (h1.mono fun _ h ↦ h.1) (h1.mono fun _ h ↦ h.2)

/-- Fixed-`k` constant-composition achievability: for `1 ≤ k`, `s ∈ (0, 1]`,
`P_k : PMF (Fin k → X)`, and `a_k : (Fin k → X) → ℝ`,
`((lmRate W q k P_k s a_k : ℝ) : EReal) ≤
  mismatchCapacity (fun n ↦ dmcExtend n W) (fun n ↦ prodMetric n q)`. -/
theorem lmRate_le_mismatchCapacity [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (W : DiscreteChannel X Y) (q : StochasticMetric X Y)
    (hq_pos : ∀ x y, W x y ≠ 0 → 0 < q x y) {k : ℕ} (hk : 1 ≤ k)
    (P_k : PMF (Fin k → X)) {s : ℝ} (hs : s ∈ Set.Ioc (0 : ℝ) 1)
    (a_k : (Fin k → X) → ℝ) :
    ((lmRate W q k P_k s a_k : ℝ) : EReal) ≤
      mismatchCapacity (fun n ↦ dmcExtend n W) (fun n ↦ prodMetric n q) := by
  classical
  let A := Fin k → X
  let _ : MeasurableSpace A := ⊤
  have _ : MeasurableSingletonClass A := ⟨fun _ ↦ trivial⟩
  obtain ⟨ν_seq, hmem, _, hlim_rate, B, hB0, hev_bd⟩ :=
    tendsto_lmRate_of_quantization W q hq_pos hk P_k s a_k
  let x₀ : X := Classical.arbitrary X
  let Wseq : ChannelSeq X Y := fun n ↦ dmcExtend n W
  let qseq : MetricSeq X Y := fun n ↦ prodMetric n q
  let T_of : ∀ m' : ℕ, Finset (Fin (m' + 1) → A) :=
    fun m' ↦ (Set.toFinite (typeClass m' (ν_seq m'))).toFinset
  have hT_eq : ∀ m' : ℕ, (T_of m' : Set (Fin (m' + 1) → A)) = typeClass m' (ν_seq m') :=
    fun m' ↦ Set.Finite.coe_toFinset _
  have hT_ne : ∀ m' : ℕ, (T_of m').Nonempty := fun m' ↦
    (Set.Finite.toFinset_nonempty _).mpr (typeClass_nonempty_iff.mpr (hmem m'))
  let μ_of : ∀ m' : ℕ, PMF (Fin (m' + 1) → A) :=
    fun m' ↦ uniformOnFinset (T_of m') (hT_ne m')
  let P_seq : InputDistSeq X := fun n ↦
    if hm : 1 ≤ n / k then
      padBlockPMF k n x₀ (reindexBlockPMF (Nat.sub_add_cancel hm) (μ_of (n / k - 1)))
    else PMF.pure (fun _ ↦ x₀)
  refine le_trans ?_ (tiltedSpectralInf_le_mismatchCapacity Wseq qseq P_seq hs)
  refine ereal_coe_le_of_forall_sub_pos_le' fun ε hε ↦ coe_le_pliminf_of_tendsto _ _ ?_
  set r : ℝ := lmRate W q k P_k s a_k
  set ε' : ℝ := ε / 4
  have hε' : 0 < ε' := by positivity
  have hm_tendsto : Tendsto (fun n : ℕ ↦ n / k) atTop atTop :=
    tendsto_atTop_atTop.mpr fun K ↦ ⟨K * k, fun n hn ↦ (Nat.le_div_iff_mul_le hk).mpr hn⟩
  have hm'_tendsto : Tendsto (fun n : ℕ ↦ n / k - 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun K ↦
      ⟨(K + 1) * k, fun n hn ↦ Nat.le_sub_of_add_le ((Nat.le_div_iff_mul_le hk).mpr hn)⟩
  have hev_bd_n : ∀ᶠ n : ℕ in atTop, ∀ (a : A) (b : Fin k → Y),
      pmfOfProbMeasure (ν_seq (n / k - 1)) a * dmcExtend k W a b ≠ 0 →
        |(k : ℝ)⁻¹ * lmIntegrand (pmfOfProbMeasure (ν_seq (n / k - 1))) (dmcExtend k W)
          (prodMetric k q) s a_k a b| ≤ B :=
    hm'_tendsto.eventually hev_bd
  have hev_rate_close : ∀ᶠ n : ℕ in atTop,
      r - ε' ≤ lmRate W q k (pmfOfProbMeasure (ν_seq (n / k - 1))) s a_k :=
    ((tendsto_order.1 (hlim_rate.comp hm'_tendsto)).1 (r - ε') (sub_lt_self _ hε')).mono
      fun _ h ↦ h.le
  have ht_over : Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ * ((Fintype.card A : ℝ) * Real.log ((n / k - 1 : ℕ) + 2 : ℝ))) atTop (𝓝 0) := by
    have hlog_le : ∀ᶠ n : ℕ in atTop,
        0 ≤ (n : ℝ)⁻¹ * ((Fintype.card A : ℝ) * Real.log ((n / k - 1 : ℕ) + 2 : ℝ)) ∧
        (n : ℝ)⁻¹ * ((Fintype.card A : ℝ) * Real.log ((n / k - 1 : ℕ) + 2 : ℝ)) ≤
          (Fintype.card A : ℝ) * (Real.log ((n : ℝ) + 2) / (n : ℝ)) :=
      (eventually_ge_atTop 1).mono fun n hn ↦ by
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        have hle_n : ((n / k - 1 : ℕ) : ℝ) + 2 ≤ (n : ℝ) + 2 := by
          have : n / k - 1 ≤ n := (Nat.sub_le _ _).trans (Nat.div_le_self n k)
          have hcast : ((n / k - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast this
          linarith
        have hl_pos : 0 < Real.log ((n / k - 1 : ℕ) + 2 : ℝ) :=
          Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) (n / k - 1)])
        have hl_le : Real.log ((n / k - 1 : ℕ) + 2 : ℝ) ≤ Real.log ((n : ℝ) + 2) :=
          Real.log_le_log (by positivity) hle_n
        refine ⟨by positivity, ?_⟩
        rw [div_eq_mul_inv, mul_comm (Real.log ((n : ℝ) + 2)), ← mul_assoc, mul_comm (n : ℝ)⁻¹,
          mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl_le (by positivity))
          (by positivity)
    have ht_log_div : Tendsto (fun n : ℕ ↦ (Fintype.card A : ℝ) *
        (Real.log ((n : ℝ) + 2) / (n : ℝ))) atTop (𝓝 0) := by
      have h2 : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 2) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
          ((tendsto_natCast_atTop_atTop : Tendsto Nat.cast atTop (atTop : Filter ℝ)).atTop_add
            tendsto_const_nhds)
      have hrat : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2) / (n : ℝ)) atTop (𝓝 1) := by
        have heq : (fun n : ℕ ↦ ((n : ℝ) + 2) / (n : ℝ)) =ᶠ[atTop]
            fun n : ℕ ↦ 1 + 2 / (n : ℝ) :=
          (eventually_ge_atTop 1).mono fun n hn ↦ by
            have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
            field_simp [hn0]
        refine Tendsto.congr' heq.symm ?_
        simpa using tendsto_const_nhds.add
          (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
      have hprod : Tendsto (fun n : ℕ ↦ (Fintype.card A : ℝ) *
          ((Real.log ((n : ℝ) + 2) / ((n : ℝ) + 2)) * (((n : ℝ) + 2) / (n : ℝ))))
          atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul (h2.mul hrat)
      refine hprod.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
      have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
      field_simp [hn2]
    exact squeeze_zero' (hlog_le.mono fun _ h ↦ h.1) (hlog_le.mono fun _ h ↦ h.2) ht_log_div
  have hev_over : ∀ᶠ n : ℕ in atTop,
      (n : ℝ)⁻¹ * ((Fintype.card A : ℝ) * Real.log ((n / k - 1 : ℕ) + 2 : ℝ)) ≤ ε' :=
    ht_over.eventually (Iic_mem_nhds hε')
  have ht_ratio := tendsto_div_mul_div' k hk
  have hev_ratio : ∀ᶠ n : ℕ in atTop,
      ((n / k * k : ℕ) : ℝ) / (n : ℝ) ∈ Set.Icc (1 / 2 : ℝ) 1 ∧
        |(((n / k * k : ℕ) : ℝ) / (n : ℝ) - 1) * (r - 2 * ε')| ≤ ε' := by
    have h1 : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) < ((n / k * k : ℕ) : ℝ) / (n : ℝ) :=
      ht_ratio.eventually (Ioi_mem_nhds (by norm_num))
    have h2 : ∀ᶠ n : ℕ in atTop, ((n / k * k : ℕ) : ℝ) / (n : ℝ) ≤ 1 :=
      (eventually_ge_atTop 1).mono fun n hn ↦ (div_le_one (Nat.cast_pos.mpr hn)).mpr
        (by exact_mod_cast div_mul_le_self' k n)
    have h3 : ∀ᶠ n : ℕ in atTop,
        |(((n / k * k : ℕ) : ℝ) / (n : ℝ) - 1) * (r - 2 * ε')| ≤ ε' := by
      have hzero : |((1 : ℝ) - 1) * (r - 2 * ε')| = 0 := by simp
      have ht0 : Tendsto (fun n : ℕ ↦
          |(((n / k * k : ℕ) : ℝ) / (n : ℝ) - 1) * (r - 2 * ε')|) atTop (𝓝 0) :=
        hzero ▸ ((ht_ratio.sub (tendsto_const_nhds (x := (1 : ℝ)))).mul_const (r - 2 * ε')).abs
      exact ht0.eventually (Iic_mem_nhds hε')
    exact (h1.and h2).and h3 |>.mono fun n ⟨⟨ha, hb⟩, hc⟩ ↦ ⟨⟨ha.le, hb⟩, hc⟩
  have hbound : ∀ᶠ n : ℕ in atTop,
      probLe (channelJointPMF (P_seq n) (Wseq n))
          (normTiltedMismatchDensity qseq P_seq s n) (r - ε) ≤
        Real.exp (-2 * (((n / k - 1) + 1 : ℕ) : ℝ) * ε' ^ 2 / (2 * (B + 1)) ^ 2) := by
    refine ((eventually_ge_atTop k).and (hev_bd_n.and (hev_rate_close.and
      (hev_over.and hev_ratio)))).mono fun n ⟨hnk, hbn, hrl, hov, ⟨hrat, hclose⟩⟩ ↦ ?_
    have hn : 1 ≤ n := hk.trans hnk
    have hm : 1 ≤ n / k := Nat.div_pos hnk hk
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hm_pos : (0 : ℝ) < (n / k : ℕ) := Nat.cast_pos.mpr hm
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    let m' := n / k - 1
    have hm_eq : m' + 1 = n / k := Nat.sub_add_cancel hm
    have hP_eq : P_seq n = padBlockPMF k n x₀ (reindexBlockPMF hm_eq (μ_of m')) := by
      simp [P_seq, hm, m']
    have hrhs : probLe (channelJointPMF (P_seq n) (Wseq n))
          (normTiltedMismatchDensity qseq P_seq s n) (r - ε) =
        probLe (channelJointPMF (padBlockPMF k n x₀ (reindexBlockPMF hm_eq (μ_of m')))
            (dmcExtend n W))
          (fun z ↦ ((n : ℝ)⁻¹ : EReal) *
            tiltedMismatchInfoDensity (padBlockPMF k n x₀ (reindexBlockPMF hm_eq (μ_of m')))
              (prodMetric n q) s z.1 z.2) (r - ε) := by
      rw [show Wseq n = dmcExtend n W from rfl, hP_eq]
      congr 1; funext z
      rw [normTiltedMismatchDensity_def]; simp [qseq, hP_eq]
    rw [hrhs, probLe_padBlockPMF k n x₀ (reindexBlockPMF hm_eq (μ_of m')) W q hq_pos s (r - ε),
      probLe_reindexBlockPMF hm_eq (μ_of m') W q s (r - ε)]
    refine probLe_typeClass_hoeffding_le W q (hmem m') (T_of m') (hT_eq m') (hT_ne m') s a_k
      hε' hB0 hbn fun x hx y hw hle ↦ ?_
    have hdens := tiltedMismatchInfoDensity_typeClass_ge W q hq_pos (hmem m') (T_of m')
      (hT_eq m') (hT_ne m') hs.1 a_k hx hw
    have hmul := (mul_le_mul_of_nonneg_left hdens
      (EReal.coe_nonneg.mpr (inv_nonneg.mpr hn_pos.le))).trans hle
    rw [← EReal.coe_mul, EReal.coe_le_coe_iff] at hmul
    have hinv_le : (n : ℝ)⁻¹ * ∑ i : Fin (m' + 1),
          lmIntegrand (pmfOfProbMeasure (ν_seq m')) (dmcExtend k W) (prodMetric k q) s a_k
            (x i) (y i) ≤ r - 3 * ε' := by
      rw [mul_sub] at hmul
      dsimp only [ε'] at hov ⊢
      linarith
    have hscale : (n : ℝ)⁻¹ * ∑ i : Fin (m' + 1),
          lmIntegrand (pmfOfProbMeasure (ν_seq m')) (dmcExtend k W) (prodMetric k q) s a_k
            (x i) (y i) =
        (((n / k * k : ℕ) : ℝ) / (n : ℝ)) *
          (((m' + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (m' + 1), (k : ℝ)⁻¹ *
            lmIntegrand (pmfOfProbMeasure (ν_seq m')) (dmcExtend k W) (prodMetric k q) s a_k
              (x i) (y i)) := by
      simp_rw [← Finset.mul_sum]
      have hm'_eq : ((m' + 1 : ℕ) : ℝ) = ((n / k : ℕ) : ℝ) := by exact_mod_cast hm_eq
      rw [hm'_eq]
      push_cast
      field_simp [hn_pos.ne', hm_pos.ne', hk_pos.ne']
    rw [hscale] at hinv_le
    set ρ := ((n / k * k : ℕ) : ℝ) / (n : ℝ)
    set L_emp := ((m' + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (m' + 1), (k : ℝ)⁻¹ *
      lmIntegrand (pmfOfProbMeasure (ν_seq m')) (dmcExtend k W) (prodMetric k q) s a_k (x i) (y i)
    have h12 : (1 / 2 : ℝ) ≤ ρ := hrat.1
    have hle1 : -ε' ≤ (ρ - 1) * (r - 2 * ε') := (abs_le.mp hclose).1
    have hprod_le : ρ * (L_emp - (r - 2 * ε')) ≤ 0 := by
      calc ρ * (L_emp - (r - 2 * ε')) = ρ * L_emp - (r - 2 * ε') - (ρ - 1) * (r - 2 * ε') := by
            ring
        _ ≤ (r - 3 * ε') - (r - 2 * ε') - (-ε') := by linarith
        _ = 0 := by ring
    have hL_le : L_emp ≤ r - 2 * ε' :=
      le_of_sub_nonpos (nonpos_of_mul_nonpos_right hprod_le (by linarith))
    linarith
  have ht_exp : Tendsto (fun n : ℕ ↦
      Real.exp (-2 * (((n / k - 1) + 1 : ℕ) : ℝ) * ε' ^ 2 / (2 * (B + 1)) ^ 2)) atTop (𝓝 0) := by
    have hm1_div : Tendsto (fun n : ℕ ↦ (((n / k - 1) + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp
        (tendsto_atTop_atTop.mpr fun K ↦ ⟨K * k, fun n hn ↦ by
          have := (Nat.le_div_iff_mul_le hk).mpr hn; omega⟩)
    have harg : Tendsto (fun n : ℕ ↦
        -2 * (((n / k - 1) + 1 : ℕ) : ℝ) * ε' ^ 2 / (2 * (B + 1)) ^ 2) atTop atBot := by
      have heq : (fun n : ℕ ↦ -2 * (((n / k - 1) + 1 : ℕ) : ℝ) * ε' ^ 2 / (2 * (B + 1)) ^ 2) =
          fun n ↦ (((n / k - 1) + 1 : ℕ) : ℝ) * (-2 * ε' ^ 2 / (2 * (B + 1)) ^ 2) := by
        funext n; ring
      rw [heq]
      refine Filter.Tendsto.atTop_mul_const_of_neg ?_ hm1_div
      have hnum : 0 < 2 * ε' ^ 2 := by positivity
      have hden : 0 < (2 * (B + 1)) ^ 2 := by positivity
      have hneg_eq : -2 * ε' ^ 2 / (2 * (B + 1)) ^ 2 = -(2 * ε' ^ 2 / (2 * (B + 1)) ^ 2) := by
        ring
      linarith [div_pos hnum hden]
    exact Real.tendsto_exp_atBot.comp harg
  exact squeeze_zero' (Eventually.of_forall fun n ↦ probLe_nonneg _ _ _) hbound ht_exp

/-- Fixed-`k` constant-composition capacity achievability: for `1 ≤ k`,
`((lmCapacity W q k : ℝ) : EReal) ≤
  mismatchCapacity (fun n ↦ dmcExtend n W) (fun n ↦ prodMetric n q)`. -/
theorem lmCapacity_le_mismatchCapacity [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (W : DiscreteChannel X Y) (q : StochasticMetric X Y)
    (hq_pos : ∀ x y, W x y ≠ 0 → 0 < q x y) {k : ℕ} (hk : 1 ≤ k) :
    ((lmCapacity W q k : ℝ) : EReal) ≤
      mismatchCapacity (fun n ↦ dmcExtend n W) (fun n ↦ prodMetric n q) := by
  refine ereal_coe_le_of_forall_sub_pos_le' fun ε hε ↦ ?_
  have hlt : lmCapacity W q k - ε < lmCapacity W q k := sub_lt_self _ hε
  rw [lmCapacity_def] at hlt ⊢
  obtain ⟨P_k, hP⟩ := exists_lt_of_lt_ciSup hlt
  rw [lmRateSup_def] at hP
  obtain ⟨⟨s, hs⟩, hs_lt⟩ := exists_lt_of_lt_ciSup hP
  obtain ⟨a_k, ha_lt⟩ := exists_lt_of_lt_ciSup hs_lt
  exact (EReal.coe_le_coe_iff.mpr ha_lt.le).trans
    (lmRate_le_mismatchCapacity W q hq_pos hk P_k hs a_k)

end FixedKLMAchievability

end Papers.arxiv_2604_17964
