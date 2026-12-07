module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiaosheng Zhang, Lin Zhou, Xuelong Li,
   "Exact Second-Order Asymptotics for Covert Communication over DMCs with Variational Distance
   Constraints", arXiv:2609.24675 (v2), https://arxiv.org/abs/2609.24675v2. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2609_24675.ChannelModel
public import Papers.arxiv_2609_24675.SecondOrderConverse

import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Rate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Main-Channel PPM Law, Berry–Esseen Reliability, and Second-Moment Bounds

This module formalizes the main-channel pulse-position modulation (PPM) output distribution,
information density, Berry–Esseen reliability lower-tail bound, and block-factored second-moment
upper bound (`arXiv:2609.24675v2`, Section IV.A and Appendix F, proving Lemmas 5 and 6 of
Tahmasbi & Bloch 2019 directly under standard Lean axioms).

## Main declarations

* `ppmMainDist`, `ppmMainDist_def`, `ppmInputPMF_bind_mainChannel`, `mainInfoDensity`,
  `mainInfoDensity_def`, `hammingWeight_ppmCodeword`, `ppmCodeword_infoDensity_berryEsseen`: PPM
  main-channel output law, information density, Hamming weight identity, and Berry–Esseen
  lower-tail bound for every PPM codeword.
* `sum_channelProdPMF_mul_ppmMainDist_div`, `sum_ppmMainDist_sq_div_constProdPMF`,
  `ppmMainDist_secondMoment_le`: exact block-factored second moment of `ppmMainDist` against
  `P₀^{⊗ n}` and its exponential upper bound `≤ exp(l * χ₂(P₁ ‖ P₀) / m)`.

## Source correspondence

* Section IV.A and Appendix F of
  `latex_0920.tex` (`arXiv:2609.24675v2`), including self-contained
  proofs of the cited reliability and second-moment bounds.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Real

namespace Papers.arxiv_2609_24675

/-! ### 1. PPM main-channel output distribution and Berry–Esseen bound -/

section MainChannelPPM

/-- Full-length PPM legitimate-receiver output distribution `P_{Y,PPM}^{n, l}` induced by passing
`ppmInputPMF` through the main channel `C.mainChannel`. -/
noncomputable def ppmMainDist {Y Z : Type*} [Fintype Y] [Fintype Z]
    (C : BinaryCovertDMC Y Z) (n m l : ℕ) (hm : 0 < m) (hml : m * l ≤ n) :
    PMF (Fin n → Y) :=
  (tensorPMF (ppmBlockProdPMF C.P₀ C.P₁ m l hm) (constProdPMF C.P₀ (n - m * l))).map
    (ppmCanonicalEquiv n m l hml Y)

/-- Definitional unfolding of `ppmMainDist`. -/
theorem ppmMainDist_def {Y Z : Type*} [Fintype Y] [Fintype Z]
    (C : BinaryCovertDMC Y Z) (n m l : ℕ) (hm : 0 < m) (hml : m * l ≤ n) :
    ppmMainDist C n m l hm hml =
      (tensorPMF (ppmBlockProdPMF C.P₀ C.P₁ m l hm) (constProdPMF C.P₀ (n - m * l))).map
        (ppmCanonicalEquiv n m l hml Y) := rfl

private lemma channelProdPMF_main_ppmCodeword {Y Z : Type*} [Fintype Y] [Fintype Z]
    (C : BinaryCovertDMC Y Z) (n m l : ℕ) (hml : m * l ≤ n) (pos : Fin l → Fin m)
    (y : Fin n → Y) :
    channelProdPMF C.mainChannel (ppmCodeword n m l hml pos) y =
      (∏ i : Fin l, ∏ j : Fin m,
        (if j = pos i then C.P₁ else C.P₀)
          (((ppmCanonicalEquiv n m l hml Y).symm y).1 i j)) *
      constProdPMF C.P₀ (n - m * l) ((ppmCanonicalEquiv n m l hml Y).symm y).2 := by
  rw [channelProdPMF_apply, ← (ppmIndexEquiv n m l hml).prod_comp, Fintype.prod_sum_type,
    Fintype.prod_prod_type, constProdPMF_apply]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
    rw [ppmCodeword_inl, ppmCanonicalEquiv_symm_inl]
    split_ifs with hij
    · simp [hij, BinaryCovertDMC.P₁_def]
    · simp [hij, BinaryCovertDMC.P₀_def]
  · refine Finset.prod_congr rfl fun s _ ↦ ?_
    rw [ppmCodeword_inr, ppmCanonicalEquiv_symm_inr, BinaryCovertDMC.P₀_def]

private lemma ppmMainDist_apply_eq {Y Z : Type*} [Fintype Y] [Fintype Z]
    (C : BinaryCovertDMC Y Z) (n m l : ℕ) (hm : 0 < m) (hml : m * l ≤ n) (y : Fin n → Y) :
    ppmMainDist C n m l hm hml y =
      ppmBlockProdPMF C.P₀ C.P₁ m l hm ((ppmCanonicalEquiv n m l hml Y).symm y).1 *
      constProdPMF C.P₀ (n - m * l) ((ppmCanonicalEquiv n m l hml Y).symm y).2 := by
  classical
  rw [ppmMainDist_def, PMF.map_apply, tsum_eq_single ((ppmCanonicalEquiv n m l hml Y).symm y)]
  · simp
  · intro p hp
    have hne : y ≠ ppmCanonicalEquiv n m l hml Y p :=
      fun h ↦ hp ((ppmCanonicalEquiv n m l hml Y).eq_symm_apply.mpr h.symm)
    simp [hne]

/-- Passing `ppmInputPMF` through the main channel `channelProdPMF C.mainChannel` yields
`ppmMainDist C n m l hm hml`. -/
theorem ppmInputPMF_bind_mainChannel {Y Z : Type*} [Fintype Y] [Fintype Z]
    (C : BinaryCovertDMC Y Z) (n m l : ℕ) (hm : 0 < m) (hl : 0 < l) (hml : m * l ≤ n) :
    (ppmInputPMF n m l hm hl hml).bind (channelProdPMF C.mainChannel) =
      ppmMainDist C n m l hm hml := by
  classical
  ext y
  rw [ppmInputPMF_def, PMF.bind_map, PMF.bind_apply, tsum_fintype, ppmMainDist_apply_eq]
  dsimp only [Function.comp_apply]
  simp_rw [channelProdPMF_main_ppmCodeword, constProdPMF_apply, ← mul_assoc, ← Finset.sum_mul]
  congr 1
  have hprod : ∑ pos : Fin l → Fin m,
      (∏ i : Fin l, uniformFinPMF m hm (pos i)) *
        (∏ i : Fin l, ∏ j : Fin m,
          (if j = pos i then C.P₁ else C.P₀)
            (((ppmCanonicalEquiv n m l hml Y).symm y).1 i j)) =
      ∑ pos : Fin l → Fin m,
        ∏ i : Fin l, uniformFinPMF m hm (pos i) *
          ∏ j : Fin m, (if j = pos i then C.P₁ else C.P₀)
            (((ppmCanonicalEquiv n m l hml Y).symm y).1 i j) :=
    Finset.sum_congr rfl fun pos _ ↦ Finset.prod_mul_distrib.symm
  rw [hprod, ← Fintype.prod_sum (fun i k ↦ uniformFinPMF m hm k *
    ∏ j : Fin m, (if j = k then C.P₁ else C.P₀)
      (((ppmCanonicalEquiv n m l hml Y).symm y).1 i j)), ppmBlockProdPMF_apply]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [ppmBlockPMF_def, PMF.bind_apply, tsum_fintype]
  simp_rw [prodPMF_apply]

/-- Absolute continuity of `ppmBlockPMF C.P₀ C.P₁ m hm` with respect to `constProdPMF C.P₀ m`. -/
theorem ppmBlockPMF_main_ac {Y Z : Type*} [Fintype Y] [Fintype Z]
    (C : BinaryCovertDMC Y Z) (m : ℕ) (hm : 0 < m) (z : Fin m → Y)
    (hz : constProdPMF C.P₀ m z = 0) :
    ppmBlockPMF C.P₀ C.P₁ m hm z = 0 := by
  rw [constProdPMF_apply, Finset.prod_eq_zero_iff] at hz
  obtain ⟨k, _, hk⟩ := hz
  rw [ppmBlockPMF_apply, mul_eq_zero]
  right
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hjk : j = k
  · rw [hjk, show C.P₁ (z k) = 0 from C.main_ac (z k) hk, zero_mul]
  · rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hjk, Finset.mem_univ k⟩) hk, mul_zero]

/-- Absolute continuity of `ppmMainDist C n m l hm hml` with respect to `constProdPMF C.P₀ n`. -/
theorem ppmMainDist_ac {Y Z : Type*} [Fintype Y] [Fintype Z]
    (C : BinaryCovertDMC Y Z) (n m l : ℕ) (hm : 0 < m) (hml : m * l ≤ n) (y : Fin n → Y)
    (hy : constProdPMF C.P₀ n y = 0) :
    ppmMainDist C n m l hm hml y = 0 := by
  rw [constProdPMF_apply, ← (ppmIndexEquiv n m l hml).prod_comp, Fintype.prod_sum_type,
    Fintype.prod_prod_type, mul_eq_zero] at hy
  rw [ppmMainDist_apply_eq]
  rcases hy with hblocks | htail
  · rw [Finset.prod_eq_zero_iff] at hblocks
    obtain ⟨i, _, hi⟩ := hblocks
    have hi0 : constProdPMF C.P₀ m (((ppmCanonicalEquiv n m l hml Y).symm y).1 i) = 0 := by
      rw [constProdPMF_apply]
      simpa only [ppmCanonicalEquiv_symm_inl] using hi
    rw [ppmBlockProdPMF_apply, Finset.prod_eq_zero (Finset.mem_univ i)
      (ppmBlockPMF_main_ac C m hm _ hi0), zero_mul]
  · have htail0 : constProdPMF C.P₀ (n - m * l) ((ppmCanonicalEquiv n m l hml Y).symm y).2 = 0 := by
      rw [constProdPMF_apply]
      simpa only [ppmCanonicalEquiv_symm_inr] using htail
    rw [htail0, mul_zero]

/-- Main-channel information density `∑ j, if x j = true then log (P₁(y j) / P₀(y j)) else 0`. -/
noncomputable def mainInfoDensity {Y Z : Type*} [Fintype Y] [Fintype Z]
    (C : BinaryCovertDMC Y Z) {n : ℕ} (x : Fin n → Bool) (y : Fin n → Y) : ℝ :=
  ∑ j : Fin n, if x j = true then Real.log ((C.P₁ (y j)).toReal / (C.P₀ (y j)).toReal) else 0

/-- Definitional unfolding of `mainInfoDensity`. -/
theorem mainInfoDensity_def {Y Z : Type*} [Fintype Y] [Fintype Z]
    (C : BinaryCovertDMC Y Z) {n : ℕ} (x : Fin n → Bool) (y : Fin n → Y) :
    mainInfoDensity C x y =
      ∑ j : Fin n,
        if x j = true then Real.log ((C.P₁ (y j)).toReal / (C.P₀ (y j)).toReal) else 0 := rfl

/-- Exponential of `mainInfoDensity C x y` times `P₀^{⊗ n}(y)` equals `W_{Y|X}^{⊗ n}(y | x)`
whenever `W_{Y|X}^{⊗ n}(y | x) ≠ 0`. -/
theorem exp_mainInfoDensity_mul_constProdPMF {Y Z : Type*} [Fintype Y] [Fintype Z]
    (C : BinaryCovertDMC Y Z) {n : ℕ} (x : Fin n → Bool) (y : Fin n → Y)
    (hpos : 0 < (channelProdPMF C.mainChannel x y).toReal) :
    0 < (constProdPMF C.P₀ n y).toReal ∧
      Real.exp (mainInfoDensity C x y) * (constProdPMF C.P₀ n y).toReal =
        (channelProdPMF C.mainChannel x y).toReal := by
  rw [toReal_channelProdPMF_apply] at hpos
  have hi_pos : ∀ i : Fin n, 0 < (C.mainChannel (x i) (y i)).toReal := by
    by_contra hno
    push Not at hno
    obtain ⟨i₀, hi₀⟩ := hno
    have hi₀_eq : (C.mainChannel (x i₀) (y i₀)).toReal = 0 :=
      le_antisymm hi₀ ENNReal.toReal_nonneg
    have hprod0 : (∏ i : Fin n, (C.mainChannel (x i) (y i)).toReal) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) hi₀_eq
    linarith
  have hP₀_pos : ∀ i : Fin n, 0 < (C.P₀ (y i)).toReal := fun i ↦ by
    have hi := hi_pos i
    cases hx : x i
    · simpa [hx, BinaryCovertDMC.P₀_def] using hi
    · rw [hx] at hi
      change 0 < (C.P₁ (y i)).toReal at hi
      have hP₁_ne : C.P₁ (y i) ≠ 0 := fun h0 ↦ by rw [h0, ENNReal.toReal_zero] at hi; linarith
      exact ENNReal.toReal_pos (fun h0 ↦ hP₁_ne (C.main_ac (y i) h0)) (C.P₀.apply_ne_top _)
  refine ⟨?_, ?_⟩
  · rw [constProdPMF_def, toReal_prodPMF_apply]
    exact Finset.prod_pos fun i _ ↦ hP₀_pos i
  · rw [mainInfoDensity_def, Real.exp_sum, constProdPMF_def, toReal_prodPMF_apply,
      toReal_channelProdPMF_apply, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    cases hx : x i
    · simp [BinaryCovertDMC.P₀_def]
    · simp only [↓reduceIte]
      have hP₁_pos : 0 < (C.P₁ (y i)).toReal := by
        simpa [hx, BinaryCovertDMC.P₁_def] using hi_pos i
      have hP₀i_pos := hP₀_pos i
      rw [Real.exp_log (div_pos hP₁_pos hP₀i_pos), div_mul_cancel₀ _ hP₀i_pos.ne']
      rfl

/-- Every PPM codeword `ppmCodeword n m l hml pos` has Hamming weight `l`. -/
theorem hammingWeight_ppmCodeword (n m l : ℕ) (hml : m * l ≤ n) (pos : Fin l → Fin m) :
    hammingWeight (ppmCodeword n m l hml pos) = l := by
  classical
  rw [hammingWeight_def]
  let e : Fin l → Fin n := fun i ↦ ppmIndexEquiv n m l hml (Sum.inl (i, pos i))
  have he_inj : Function.Injective e := fun i₁ i₂ h ↦ by
    have h1 := (ppmIndexEquiv n m l hml).injective h
    exact congrArg Prod.fst (Sum.inl.inj h1)
  have hset : (Finset.univ.filter fun k : Fin n ↦ ppmCodeword n m l hml pos k = true) =
      Finset.univ.image e := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hk
      obtain ⟨u, rfl⟩ := (ppmIndexEquiv n m l hml).surjective k
      rcases u with ⟨i, j⟩ | s
      · rw [ppmCodeword_inl, decide_eq_true_eq] at hk
        exact ⟨i, by simp [e, hk]⟩
      · rw [ppmCodeword_inr] at hk
        cases hk
    · rintro ⟨i, rfl⟩
      dsimp only [e]
      rw [ppmCodeword_inl, decide_eq_true_eq]
  rw [hset, Finset.card_image_of_injective _ he_inj, Finset.card_fin]

private lemma integral_pmf_eq_sum_loc {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (P : PMF α) (f : α → ℝ) :
    ∫ a, f a ∂P.toMeasure = ∑ a : α, (P a).toReal * f a := by
  rw [integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [smul_eq_mul, Measure.real, PMF.toMeasure_apply_singleton P a (measurableSet_singleton a)]

private lemma measurable_of_finite_singleton_loc {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (f : α → ℝ) : Measurable f :=
  fun _ _ ↦ (Set.toFinite _).measurableSet

private lemma prodPMF_eval_integral_loc {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {n : ℕ} (p : Fin n → PMF α) (i : Fin n) (h : α → ℝ) :
    ∫ z, h (z i) ∂(prodPMF p).toMeasure = ∑ a : α, (p i a).toReal * h a := by
  rw [prodPMF_toMeasure]
  have hm : AEMeasurable (fun z : Fin n → α ↦ z i) (Measure.pi fun j ↦ (p j).toMeasure) :=
    (measurable_pi_apply i).aemeasurable
  have hmp : Measure.map (fun z : Fin n → α ↦ z i) (Measure.pi fun j ↦ (p j).toMeasure) =
      (p i).toMeasure :=
    (measurePreserving_eval (fun j ↦ (p j).toMeasure) i).map_eq
  have ha : AEStronglyMeasurable h
      (Measure.map (fun z : Fin n → α ↦ z i) (Measure.pi fun j ↦ (p j).toMeasure)) :=
    hmp ▸ (measurable_of_finite_singleton_loc h).aestronglyMeasurable
  rw [← integral_map hm ha, hmp, integral_pmf_eq_sum_loc]

private lemma prodPMF_sum_berryEsseen_loc {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {n : ℕ} (p : Fin n → PMF α) (g : Fin n → α → ℝ)
    (hB : 0 < ∑ i : Fin n, ∑ a : α,
      (p i a).toReal * (g i a - ∑ b : α, (p i b).toReal * g i b) ^ 2)
    (x : ℝ) :
    |(prodPMF p).toMeasure.real
        {z : Fin n → α |
          (√(∑ i : Fin n, ∑ a : α,
            (p i a).toReal * (g i a - ∑ b : α, (p i b).toReal * g i b) ^ 2))⁻¹ *
            (∑ i : Fin n, g i (z i) - ∑ i : Fin n, ∑ a : α, (p i a).toReal * g i a) ≤ x} -
          cdf (gaussianReal 0 1) x| ≤
      27 * (∑ i : Fin n, ∑ a : α,
          (p i a).toReal * |g i a - ∑ b : α, (p i b).toReal * g i b| ^ 3) /
        (√(∑ i : Fin n, ∑ a : α,
          (p i a).toReal * (g i a - ∑ b : α, (p i b).toReal * g i b) ^ 2)) ^ 3 := by
  let μ : Fin n → ℝ := fun i ↦ ∑ b : α, (p i b).toReal * g i b
  let ξ : Fin n → α → ℝ := fun i a ↦ g i a - μ i
  let X : ℕ → (Fin n → α) → ℝ := fun j z ↦ if h : j < n then ξ ⟨j, h⟩ (z ⟨j, h⟩) else 0
  have hX_meas : ∀ j < n, Measurable (X j) := fun j hj ↦ by
    have hEq : X j = fun z ↦ ξ ⟨j, hj⟩ (z ⟨j, hj⟩) := by ext z; dsimp [X]; rw [dite_eq_left hj]
    rw [hEq]
    exact (measurable_of_finite_singleton_loc (ξ ⟨j, hj⟩)).comp
      (measurable_pi_apply (⟨j, hj⟩ : Fin n))
  have hind : iIndepFun ((Finset.range n).restrict X) (prodPMF p).toMeasure := by
    rw [prodPMF_toMeasure]
    have hind_pi : iIndepFun (fun (i : Fin n) (z : Fin n → α) ↦ ξ i (z i))
        (Measure.pi fun i ↦ (p i).toMeasure) :=
      iIndepFun_pi fun i ↦ (measurable_of_finite_singleton_loc (ξ i)).aemeasurable
    let e : Finset.range n → Fin n := fun j ↦ ⟨j.1, Finset.mem_range.mp j.2⟩
    have he_inj : Function.Injective e := fun j₁ j₂ h ↦ Subtype.ext (congrArg Fin.val h)
    refine (hind_pi.precomp he_inj).congr fun j ↦ ae_of_all _ fun z ↦ ?_
    change ξ ⟨j.1, Finset.mem_range.mp j.2⟩ (z ⟨j.1, Finset.mem_range.mp j.2⟩) = X j.1 z
    dsimp only [X]; rw [dite_eq_left (Finset.mem_range.mp j.2)]
  have hcoord_int : ∀ (j : ℕ) (hj : j < n) (φ : ℝ → ℝ),
      ∫ z, φ (X j z) ∂(prodPMF p).toMeasure =
        ∑ a : α, (p ⟨j, hj⟩ a).toReal * φ (ξ ⟨j, hj⟩ a) := fun j hj φ ↦ by
    have hEq : (fun z ↦ φ (X j z)) = fun z ↦ φ (ξ ⟨j, hj⟩ (z ⟨j, hj⟩)) := by
      ext z; dsimp [X]; rw [dite_eq_left hj]
    rw [hEq]; exact prodPMF_eval_integral_loc p ⟨j, hj⟩ (fun a ↦ φ (ξ ⟨j, hj⟩ a))
  have hmean : ∀ j < n, ∫ z, X j z ∂(prodPMF p).toMeasure = 0 := fun j hj ↦ by
    have h1 := hcoord_int j hj id
    simp only [id_def] at h1
    rw [h1]
    simp_rw [ξ, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, PMF.sum_toReal_eq_one,
      one_mul]
    exact sub_self _
  have hvar_eq : ∑ j ∈ Finset.range n, ∫ z, X j z ^ 2 ∂(prodPMF p).toMeasure =
      ∑ i : Fin n, ∑ a : α, (p i a).toReal * ξ i a ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ ∫ z, X j z ^ 2 ∂(prodPMF p).toMeasure)]
    exact Finset.sum_congr rfl fun i _ ↦ hcoord_int i.1 i.2 (fun t ↦ t ^ 2)
  have hcube_eq : ∑ j ∈ Finset.range n, ∫ z, |X j z| ^ 3 ∂(prodPMF p).toMeasure =
      ∑ i : Fin n, ∑ a : α, (p i a).toReal * |ξ i a| ^ 3 := by
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ ∫ z, |X j z| ^ 3 ∂(prodPMF p).toMeasure)]
    exact Finset.sum_congr rfl fun i _ ↦ hcoord_int i.1 i.2 (fun t ↦ |t| ^ 3)
  have hsum_eq : ∀ z : Fin n → α,
      ∑ j ∈ Finset.range n, X j z = ∑ i : Fin n, g i (z i) - ∑ i : Fin n, μ i := fun z ↦ by
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ X j z)]
    have hterm : ∀ i : Fin n, X i.1 z = g i (z i) - μ i := fun i ↦ by
      dsimp only [X, ξ]; rw [dite_eq_left i.2]
    simp_rw [hterm, Finset.sum_sub_distrib]
  have hB' : 0 < ∑ j ∈ Finset.range n, ∫ z, X j z ^ 2 ∂(prodPMF p).toMeasure := by rwa [hvar_eq]
  have hsSup := sSup_abs_measureReal_sum_le_sub_cdf_gaussianReal_le_div
    (fun j hj ↦ (hX_meas j hj).aemeasurable) hind (fun _ _ ↦ Integrable.of_finite) hmean hB'
  have hbdd : BddAbove (Set.range fun y : ℝ ↦
      |(prodPMF p).toMeasure.real
          {z | (√(∑ j ∈ Finset.range n, ∫ z', X j z' ^ 2 ∂(prodPMF p).toMeasure))⁻¹ *
            ∑ j ∈ Finset.range n, X j z ≤ y} - cdf (gaussianReal 0 1) y|) := by
    refine ⟨1, ?_⟩; rintro _ ⟨y, rfl⟩
    have hm0 : 0 ≤ (prodPMF p).toMeasure.real
        {z | (√(∑ j ∈ Finset.range n, ∫ z', X j z' ^ 2 ∂(prodPMF p).toMeasure))⁻¹ *
          ∑ j ∈ Finset.range n, X j z ≤ y} := measureReal_nonneg
    have hm1 : (prodPMF p).toMeasure.real
        {z | (√(∑ j ∈ Finset.range n, ∫ z', X j z' ^ 2 ∂(prodPMF p).toMeasure))⁻¹ *
          ∑ j ∈ Finset.range n, X j z ≤ y} ≤ 1 := measureReal_le_one
    exact abs_le.mpr
      ⟨by linarith [cdf_le_one (gaussianReal 0 1) y],
       by linarith [cdf_nonneg (gaussianReal 0 1) y]⟩
  have hpt := (le_csSup hbdd ⟨x, rfl⟩).trans hsSup
  rw [hvar_eq, hcube_eq] at hpt
  simpa only [hsum_eq, μ, ξ] using hpt

private lemma sum_ite_true_const_loc {n : ℕ} (x : Fin n → Bool) (c : ℝ) :
    (∑ i : Fin n, if x i = true then c else 0) = (hammingWeight x : ℝ) * c := by
  classical
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
    mul_zero, add_zero, ← hammingWeight_def]

/-- Berry–Esseen lower-tail bound for the main-channel information density of any PPM
codeword (`0 < l`). -/
theorem ppmCodeword_infoDensity_berryEsseen {Y Z : Type*} [Fintype Y] [Fintype Z]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (C : BinaryCovertDMC Y Z) :
    ∃ c_BE : ℝ, 0 < c_BE ∧ ∀ {n m l : ℕ} (_hl : 0 < l) (hml : m * l ≤ n)
      (pos : Fin l → Fin m) (τ : ℝ),
      (channelProdPMF C.mainChannel (ppmCodeword n m l hml pos)).toMeasure.real
        {y | mainInfoDensity C (ppmCodeword n m l hml pos) y ≤ τ} ≤
        gaussianQ (((l : ℝ) * C.D_P - τ) / √((l : ℝ) * C.V_P)) + c_BE / √(l : ℝ) := by
  let score : Y → ℝ := fun y₀ ↦ Real.log ((C.P₁ y₀).toReal / (C.P₀ y₀).toReal)
  let ρ_P : ℝ := ∑ y₀ : Y, (C.P₁ y₀).toReal * |score y₀ - C.D_P| ^ 3
  have hρ_P_nn : 0 ≤ ρ_P :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (pow_nonneg (abs_nonneg _) 3)
  let c_BE : ℝ := 27 * ρ_P / (√C.V_P) ^ 3 + 1
  have hc_BE_pos : 0 < c_BE := by positivity
  refine ⟨c_BE, hc_BE_pos, fun {n m l} hl hml pos τ ↦ ?_⟩
  let x : Fin n → Bool := ppmCodeword n m l hml pos
  have hw : hammingWeight x = l := hammingWeight_ppmCodeword n m l hml pos
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl
  have hV_pos : 0 < C.V_P := C.V_P_pos
  have hsqV_pos : 0 < √C.V_P := Real.sqrt_pos.mpr hV_pos
  have hsqLV_pos : 0 < √((l : ℝ) * C.V_P) := Real.sqrt_pos.mpr (mul_pos hl_pos hV_pos)
  let px : Fin n → PMF Y := fun i ↦ C.mainChannel (x i)
  let gx : Fin n → Y → ℝ := fun i y₀ ↦ if x i = true then score y₀ else 0
  have hmean_i : ∀ i : Fin n, ∑ y₀ : Y, (px i y₀).toReal * gx i y₀ =
      if x i = true then C.D_P else 0 := fun i ↦ by
    cases hx : x i
    · simp [gx, hx]
    · simp only [px, gx, hx, ↓reduceIte, BinaryCovertDMC.D_P_def, klPMF_def, score]; rfl
  have hmean_sum : ∑ i : Fin n, ∑ y₀ : Y, (px i y₀).toReal * gx i y₀ = (l : ℝ) * C.D_P := by
    simp_rw [hmean_i, sum_ite_true_const_loc, hw]
  have hvar_i : ∀ i : Fin n, ∑ y₀ : Y, (px i y₀).toReal *
      (gx i y₀ - ∑ b : Y, (px i b).toReal * gx i b) ^ 2 =
      if x i = true then C.V_P else 0 := fun i ↦ by
    rw [hmean_i i]
    cases hx : x i
    · simp [gx, hx]
    · simp only [px, gx, hx, ↓reduceIte, BinaryCovertDMC.V_P_def, score]; rfl
  have hvar_sum : ∑ i : Fin n, ∑ y₀ : Y, (px i y₀).toReal *
      (gx i y₀ - ∑ b : Y, (px i b).toReal * gx i b) ^ 2 = (l : ℝ) * C.V_P := by
    simp_rw [hvar_i, sum_ite_true_const_loc, hw]
  have hcube_i : ∀ i : Fin n, ∑ y₀ : Y, (px i y₀).toReal *
      |gx i y₀ - ∑ b : Y, (px i b).toReal * gx i b| ^ 3 =
      if x i = true then ρ_P else 0 := fun i ↦ by
    rw [hmean_i i]
    cases hx : x i
    · simp [gx, hx]
    · simp only [px, gx, hx, ↓reduceIte, ρ_P]; rfl
  have hcube_sum : ∑ i : Fin n, ∑ y₀ : Y, (px i y₀).toReal *
      |gx i y₀ - ∑ b : Y, (px i b).toReal * gx i b| ^ 3 = (l : ℝ) * ρ_P := by
    simp_rw [hcube_i, sum_ite_true_const_loc, hw]
  let u : ℝ := ((l : ℝ) * C.D_P - τ) / √((l : ℝ) * C.V_P)
  have hbe := prodPMF_sum_berryEsseen_loc px gx (hvar_sum.symm ▸ mul_pos hl_pos hV_pos) (-u)
  rw [hvar_sum, hmean_sum, hcube_sum, ← channelProdPMF_def] at hbe
  have hset_eq : {y : Fin n → Y |
      (√((l : ℝ) * C.V_P))⁻¹ * (∑ i : Fin n, gx i (y i) - (l : ℝ) * C.D_P) ≤ -u} =
      {y : Fin n → Y | mainInfoDensity C x y ≤ τ} := by
    ext y
    simp only [Set.mem_ofPred_eq, u]
    have hD : ∑ i : Fin n, gx i (y i) = mainInfoDensity C x y := rfl
    rw [hD, inv_mul_le_iff₀ hsqLV_pos]
    have hmul : √((l : ℝ) * C.V_P) * (-(((l : ℝ) * C.D_P - τ) / √((l : ℝ) * C.V_P))) =
        τ - (l : ℝ) * C.D_P := by
      field_simp [hsqLV_pos.ne']
      ring
    rw [hmul]
    constructor <;> intro h <;> linarith
  rw [hset_eq, ← gaussianQ_eq_cdf_neg] at hbe
  have hcoeff : 27 * ((l : ℝ) * ρ_P) / (√((l : ℝ) * C.V_P)) ^ 3 =
      (27 * ρ_P / (√C.V_P) ^ 3) / √(l : ℝ) := by
    have hsql_pos : 0 < √(l : ℝ) := Real.sqrt_pos.mpr hl_pos
    rw [Real.sqrt_mul hl_pos.le, mul_pow,
      show (√(l : ℝ)) ^ 3 = (l : ℝ) * √(l : ℝ) by
        calc (√(l : ℝ)) ^ 3 = (√(l : ℝ)) ^ 2 * √(l : ℝ) := by ring
          _ = (l : ℝ) * √(l : ℝ) := by rw [Real.sq_sqrt hl_pos.le]]
    field_simp [hl_pos.ne', hsql_pos.ne', hsqV_pos.ne']
  rw [hcoeff] at hbe
  have hle_cBE : (27 * ρ_P / (√C.V_P) ^ 3) / √(l : ℝ) ≤ c_BE / √(l : ℝ) :=
    div_le_div_of_nonneg_right (by dsimp [c_BE]; linarith) (Real.sqrt_nonneg _)
  linarith [(abs_le.mp hbe).2]

end MainChannelPPM

/-! ### 2. Exact second-moment identity and exponential bound for PPM output -/

section SecondMoment

private lemma sum_prodChannel_mul_div_constProd_main {Y Z : Type*} [Fintype Y] [Fintype Z]
    (C : BinaryCovertDMC Y Z) (m : ℕ) (j₁ j₂ : Fin m) :
    ∑ z : Fin m → Y,
      (prodPMF (fun k ↦ if k = j₁ then C.P₁ else C.P₀) z).toReal *
        (prodPMF (fun k ↦ if k = j₂ then C.P₁ else C.P₀) z).toReal /
        (constProdPMF C.P₀ m z).toReal =
      if j₁ = j₂ then 1 + chiSqPMF C.P₁ C.P₀ else 1 := by
  have hterm : ∀ z : Fin m → Y,
      (prodPMF (fun k ↦ if k = j₁ then C.P₁ else C.P₀) z).toReal *
        (prodPMF (fun k ↦ if k = j₂ then C.P₁ else C.P₀) z).toReal /
        (constProdPMF C.P₀ m z).toReal =
      ∏ k : Fin m,
        ((if k = j₁ then C.P₁ else C.P₀) (z k)).toReal *
          ((if k = j₂ then C.P₁ else C.P₀) (z k)).toReal / (C.P₀ (z k)).toReal := fun z ↦ by
    rw [toReal_prodPMF_apply, toReal_prodPMF_apply, constProdPMF_def, toReal_prodPMF_apply]
    by_cases h0 : ∃ k : Fin m, (C.P₀ (z k)).toReal = 0
    · obtain ⟨k₀, hk₀⟩ := h0
      have hP0_k : C.P₀ (z k₀) = 0 := by
        rwa [ENNReal.toReal_eq_zero_iff, or_iff_left (C.P₀.apply_ne_top _)] at hk₀
      have hP1_k : C.P₁ (z k₀) = 0 := C.main_ac (z k₀) hP0_k
      have hj1_k : ((if k₀ = j₁ then C.P₁ else C.P₀) (z k₀)).toReal = 0 := by
        split_ifs <;> simp [hP0_k, hP1_k]
      rw [Finset.prod_eq_zero (Finset.mem_univ k₀) hj1_k, zero_mul, zero_div]
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp [hj1_k, hk₀])
    · push Not at h0
      rw [← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
  simp_rw [hterm]
  have hprod := (Fintype.prod_sum (fun k y₀ ↦
    ((if k = j₁ then C.P₁ else C.P₀) y₀).toReal *
      ((if k = j₂ then C.P₁ else C.P₀) y₀).toReal / (C.P₀ y₀).toReal)).symm
  rw [hprod]
  have hcoord : ∀ k : Fin m,
      (∑ y₀ : Y, ((if k = j₁ then C.P₁ else C.P₀) y₀).toReal *
        ((if k = j₂ then C.P₁ else C.P₀) y₀).toReal / (C.P₀ y₀).toReal) =
      if k = j₁ ∧ k = j₂ then 1 + chiSqPMF C.P₁ C.P₀ else 1 := fun k ↦ by
    by_cases hk1 : k = j₁ <;> by_cases hk2 : k = j₂
    · rw [ite_eq_left hk1, ite_eq_left hk2, ite_eq_left ⟨hk1, hk2⟩]
      have hsq : ∑ y₀ : Y, (C.P₁ y₀).toReal * (C.P₁ y₀).toReal / (C.P₀ y₀).toReal =
          ∑ y₀ : Y, (C.P₁ y₀).toReal ^ 2 / (C.P₀ y₀).toReal := by
        refine Finset.sum_congr rfl fun y₀ _ ↦ by ring
      rw [hsq, chiSqPMF_eq_sum_sq_div_sub_one C.P₁ C.P₀ C.main_ac]
      ring
    · rw [ite_eq_left hk1, ite_eq_right hk2, ite_eq_right (fun h ↦ hk2 h.2)]
      calc ∑ y₀ : Y, (C.P₁ y₀).toReal * (C.P₀ y₀).toReal / (C.P₀ y₀).toReal
          = ∑ y₀ : Y, (C.P₁ y₀).toReal := by
              refine Finset.sum_congr rfl fun y₀ _ ↦ ?_
              by_cases h0 : C.P₀ y₀ = 0
              · have h1 : C.P₁ y₀ = 0 := C.main_ac y₀ h0
                simp [h0, h1]
              · have hpos : (C.P₀ y₀).toReal ≠ 0 :=
                  (ENNReal.toReal_pos h0 (C.P₀.apply_ne_top y₀)).ne'
                field_simp [hpos]
        _ = 1 := C.P₁.sum_toReal_eq_one
    · rw [ite_eq_right hk1, ite_eq_left hk2, ite_eq_right (fun h ↦ hk1 h.1)]
      calc ∑ y₀ : Y, (C.P₀ y₀).toReal * (C.P₁ y₀).toReal / (C.P₀ y₀).toReal
          = ∑ y₀ : Y, (C.P₁ y₀).toReal := by
              refine Finset.sum_congr rfl fun y₀ _ ↦ ?_
              by_cases h0 : C.P₀ y₀ = 0
              · have h1 : C.P₁ y₀ = 0 := C.main_ac y₀ h0
                simp [h0, h1]
              · have hpos : (C.P₀ y₀).toReal ≠ 0 :=
                  (ENNReal.toReal_pos h0 (C.P₀.apply_ne_top y₀)).ne'
                field_simp [hpos]
        _ = 1 := C.P₁.sum_toReal_eq_one
    · rw [ite_eq_right hk1, ite_eq_right hk2, ite_eq_right (fun h ↦ hk1 h.1)]
      calc ∑ y₀ : Y, (C.P₀ y₀).toReal * (C.P₀ y₀).toReal / (C.P₀ y₀).toReal
          = ∑ y₀ : Y, (C.P₀ y₀).toReal := by
              refine Finset.sum_congr rfl fun y₀ _ ↦ ?_
              by_cases h0 : C.P₀ y₀ = 0
              · simp [h0]
              · have hpos : (C.P₀ y₀).toReal ≠ 0 :=
                  (ENNReal.toReal_pos h0 (C.P₀.apply_ne_top y₀)).ne'
                field_simp [hpos]
        _ = 1 := C.P₀.sum_toReal_eq_one
  simp_rw [hcoord]
  by_cases hj : j₁ = j₂
  · subst hj
    simp only [and_self, ↓reduceIte, Finset.prod_ite_eq', Finset.mem_univ]
  · simp only [hj, ↓reduceIte]
    refine Finset.prod_eq_one fun k _ ↦ ?_
    rw [ite_eq_right]
    rintro ⟨rfl, rfl⟩
    exact hj rfl

private lemma sum_blockChannel_mul_ppmBlock_div {Y Z : Type*} [Fintype Y] [Fintype Z]
    (C : BinaryCovertDMC Y Z) {m : ℕ} (hm : 0 < m) (j₁ : Fin m) :
    ∑ z : Fin m → Y,
      (prodPMF (fun k ↦ if k = j₁ then C.P₁ else C.P₀) z).toReal *
        ((ppmBlockPMF C.P₀ C.P₁ m hm z).toReal / (constProdPMF C.P₀ m z).toReal) =
      1 + chiSqPMF C.P₁ C.P₀ / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hppm_eq : ∀ z : Fin m → Y,
      (ppmBlockPMF C.P₀ C.P₁ m hm z).toReal =
        (1 / (m : ℝ)) * ∑ j₂ : Fin m,
          (prodPMF (fun k ↦ if k = j₂ then C.P₁ else C.P₀) z).toReal := fun z ↦ by
    rw [toReal_ppmBlockPMF_apply]
    congr 1
    refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
    rw [toReal_prodPMF_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₂),
      ite_eq_left rfl]
    congr 1
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    rw [ite_eq_right (Finset.ne_of_mem_erase hk)]
  have hrew : ∀ z : Fin m → Y,
      (prodPMF (fun k ↦ if k = j₁ then C.P₁ else C.P₀) z).toReal *
        ((ppmBlockPMF C.P₀ C.P₁ m hm z).toReal / (constProdPMF C.P₀ m z).toReal) =
      ∑ j₂ : Fin m, (prodPMF (fun k ↦ if k = j₁ then C.P₁ else C.P₀) z).toReal *
        ((1 / (m : ℝ)) * (prodPMF (fun k ↦ if k = j₂ then C.P₁ else C.P₀) z).toReal /
          (constProdPMF C.P₀ m z).toReal) := fun z ↦ by
    rw [hppm_eq, Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
  simp_rw [hrew]
  rw [Finset.sum_comm]
  have hterm : ∀ j₂ : Fin m, ∑ z : Fin m → Y,
      (prodPMF (fun k ↦ if k = j₁ then C.P₁ else C.P₀) z).toReal *
        ((1 / (m : ℝ)) * (prodPMF (fun k ↦ if k = j₂ then C.P₁ else C.P₀) z).toReal /
          (constProdPMF C.P₀ m z).toReal) =
      (1 / (m : ℝ)) * (if j₁ = j₂ then 1 + chiSqPMF C.P₁ C.P₀ else 1) := fun j₂ ↦ by
    have hpull : ∀ z : Fin m → Y,
        (prodPMF (fun k ↦ if k = j₁ then C.P₁ else C.P₀) z).toReal *
          ((1 / (m : ℝ)) * (prodPMF (fun k ↦ if k = j₂ then C.P₁ else C.P₀) z).toReal /
            (constProdPMF C.P₀ m z).toReal) =
        (1 / (m : ℝ)) *
          ((prodPMF (fun k ↦ if k = j₁ then C.P₁ else C.P₀) z).toReal *
            (prodPMF (fun k ↦ if k = j₂ then C.P₁ else C.P₀) z).toReal /
            (constProdPMF C.P₀ m z).toReal) := fun z ↦ by ring
    simp_rw [hpull, ← Finset.mul_sum, sum_prodChannel_mul_div_constProd_main]
  simp_rw [hterm, ← Finset.mul_sum]
  have hm_card : (∑ j₂ : Fin m, if j₁ = j₂ then (1 + chiSqPMF C.P₁ C.P₀) else 1) =
      (m : ℝ) + chiSqPMF C.P₁ C.P₀ := by
    have hsplit : (∑ j₂ : Fin m, if j₁ = j₂ then (1 + chiSqPMF C.P₁ C.P₀) else 1) =
        ∑ j₂ : Fin m, ((1 : ℝ) + if j₁ = j₂ then chiSqPMF C.P₁ C.P₀ else 0) :=
      Finset.sum_congr rfl fun j₂ _ ↦ by split_ifs <;> ring
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
      Finset.sum_ite_eq Finset.univ j₁ (fun _ ↦ chiSqPMF C.P₁ C.P₀),
      ite_eq_left (Finset.mem_univ j₁)]
  calc (1 / (m : ℝ)) * ∑ j₂ : Fin m, (if j₁ = j₂ then 1 + chiSqPMF C.P₁ C.P₀ else 1)
      = (1 / (m : ℝ)) * ((m : ℝ) + chiSqPMF C.P₁ C.P₀) := by rw [hm_card]
    _ = 1 + chiSqPMF C.P₁ C.P₀ / (m : ℝ) := by field_simp [hm_pos.ne']

/-- Exact second-moment identity for any single PPM codeword `pos : Fin l → Fin m`:
`E_{W(· | x)}[P_{Y,PPM} / P₀^{⊗ n}] = (1 + χ₂(P₁ ‖ P₀) / m) ^ l`. -/
theorem sum_channelProdPMF_mul_ppmMainDist_div {Y Z : Type*} [Fintype Y] [Fintype Z]
    (C : BinaryCovertDMC Y Z) (n m l : ℕ) (hm : 0 < m) (hml : m * l ≤ n)
    (pos : Fin l → Fin m) :
    ∑ y : Fin n → Y,
      (channelProdPMF C.mainChannel (ppmCodeword n m l hml pos) y).toReal *
        ((ppmMainDist C n m l hm hml y).toReal / (constProdPMF C.P₀ n y).toReal) =
      (1 + chiSqPMF C.P₁ C.P₀ / (m : ℝ)) ^ l := by
  let e := ppmCanonicalEquiv n m l hml Y
  have hconst_split : ∀ y : Fin n → Y,
      (constProdPMF C.P₀ n y).toReal =
        (∏ i : Fin l, (constProdPMF C.P₀ m ((e.symm y).1 i)).toReal) *
          (constProdPMF C.P₀ (n - m * l) (e.symm y).2).toReal := fun y ↦ by
    rw [constProdPMF_apply, ENNReal.toReal_prod, ← (ppmIndexEquiv n m l hml).prod_comp,
      Fintype.prod_sum_type, Fintype.prod_prod_type]
    simp only [constProdPMF_def, toReal_prodPMF_apply]
    rfl
  have hchan_split : ∀ y : Fin n → Y,
      (channelProdPMF C.mainChannel (ppmCodeword n m l hml pos) y).toReal =
        (∏ i : Fin l,
          (prodPMF (fun k ↦ if k = pos i then C.P₁ else C.P₀) ((e.symm y).1 i)).toReal) *
          (constProdPMF C.P₀ (n - m * l) (e.symm y).2).toReal := fun y ↦ by
    rw [channelProdPMF_main_ppmCodeword, ENNReal.toReal_mul, ENNReal.toReal_prod]
    congr 1
  have hmain_split : ∀ y : Fin n → Y,
      (ppmMainDist C n m l hm hml y).toReal =
        (∏ i : Fin l, (ppmBlockPMF C.P₀ C.P₁ m hm ((e.symm y).1 i)).toReal) *
          (constProdPMF C.P₀ (n - m * l) (e.symm y).2).toReal := fun y ↦ by
    rw [ppmMainDist_apply_eq, ENNReal.toReal_mul, ppmBlockProdPMF_def, constProdPMF_def,
      toReal_prodPMF_apply]
  have hpt : ∀ p : (Fin l → Fin m → Y) × (Fin (n - m * l) → Y),
      (channelProdPMF C.mainChannel (ppmCodeword n m l hml pos) (e p)).toReal *
        ((ppmMainDist C n m l hm hml (e p)).toReal / (constProdPMF C.P₀ n (e p)).toReal) =
      (∏ i : Fin l,
        (prodPMF (fun k ↦ if k = pos i then C.P₁ else C.P₀) (p.1 i)).toReal *
          ((ppmBlockPMF C.P₀ C.P₁ m hm (p.1 i)).toReal /
            (constProdPMF C.P₀ m (p.1 i)).toReal)) *
        (constProdPMF C.P₀ (n - m * l) p.2).toReal := fun p ↦ by
    rw [hchan_split (e p), hmain_split (e p), hconst_split (e p)]
    have hesymm : e.symm (e p) = p := e.symm_apply_apply p
    rw [hesymm]
    by_cases htail : (constProdPMF C.P₀ (n - m * l) p.2).toReal = 0
    · rw [htail, mul_zero, zero_mul, mul_zero]
    · by_cases hblk : ∃ i : Fin l, (constProdPMF C.P₀ m (p.1 i)).toReal = 0
      · obtain ⟨i₀, hi₀⟩ := hblk
        have hP0_i : constProdPMF C.P₀ m (p.1 i₀) = 0 := by
          rwa [ENNReal.toReal_eq_zero_iff,
            or_iff_left ((constProdPMF C.P₀ m).apply_ne_top _)] at hi₀
        have hW0_i : prodPMF (fun k ↦ if k = pos i₀ then C.P₁ else C.P₀) (p.1 i₀) = 0 := by
          rw [constProdPMF_apply, Finset.prod_eq_zero_iff] at hP0_i
          obtain ⟨k₀, _, hk₀⟩ := hP0_i
          rw [prodPMF_apply]
          refine Finset.prod_eq_zero (Finset.mem_univ k₀) ?_
          split_ifs
          · exact C.main_ac _ hk₀
          · exact hk₀
        rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hW0_i]), zero_mul, zero_mul]
        symm
        rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hW0_i]), zero_mul]
      · push Not at hblk
        have hprod_ne : ∏ i : Fin l, (constProdPMF C.P₀ m (p.1 i)).toReal ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun i _ ↦ hblk i
        rw [Finset.prod_mul_distrib, Finset.prod_div_distrib]
        field_simp [htail, hprod_ne]
  have hsum_eq : ∑ p : (Fin l → Fin m → Y) × (Fin (n - m * l) → Y),
      (channelProdPMF C.mainChannel (ppmCodeword n m l hml pos) (e p)).toReal *
        ((ppmMainDist C n m l hm hml (e p)).toReal / (constProdPMF C.P₀ n (e p)).toReal) =
      ∑ p : (Fin l → Fin m → Y) × (Fin (n - m * l) → Y),
        (∏ i : Fin l,
          (prodPMF (fun k ↦ if k = pos i then C.P₁ else C.P₀) (p.1 i)).toReal *
            ((ppmBlockPMF C.P₀ C.P₁ m hm (p.1 i)).toReal /
              (constProdPMF C.P₀ m (p.1 i)).toReal)) *
          (constProdPMF C.P₀ (n - m * l) p.2).toReal :=
    Finset.sum_congr rfl fun p _ ↦ hpt p
  have hLHS : ∑ y : Fin n → Y,
      (channelProdPMF C.mainChannel (ppmCodeword n m l hml pos) y).toReal *
        ((ppmMainDist C n m l hm hml y).toReal / (constProdPMF C.P₀ n y).toReal) =
      ∑ p : (Fin l → Fin m → Y) × (Fin (n - m * l) → Y),
        (channelProdPMF C.mainChannel (ppmCodeword n m l hml pos) (e p)).toReal *
          ((ppmMainDist C n m l hm hml (e p)).toReal / (constProdPMF C.P₀ n (e p)).toReal) :=
    (e.sum_comp _).symm
  rw [hLHS, hsum_eq, Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, (constProdPMF C.P₀ (n - m * l)).sum_toReal_eq_one, mul_one]
  rw [← Fintype.prod_sum (fun (i : Fin l) (z : Fin m → Y) ↦
    (prodPMF (fun k ↦ if k = pos i then C.P₁ else C.P₀) z).toReal *
      ((ppmBlockPMF C.P₀ C.P₁ m hm z).toReal / (constProdPMF C.P₀ m z).toReal))]
  simp_rw [sum_blockChannel_mul_ppmBlock_div C hm, Finset.prod_const, Finset.card_fin]

/-- Exact second-moment identity for `ppmMainDist C n m l hm hml`:
`E_{P_{Y,PPM}}[P_{Y,PPM}(Y) / P₀^{⊗ n}(Y)] = (1 + χ₂(P₁ ‖ P₀) / m) ^ l`. -/
theorem sum_ppmMainDist_sq_div_constProdPMF {Y Z : Type*} [Fintype Y] [Fintype Z]
    (C : BinaryCovertDMC Y Z) (n m l : ℕ) (hm : 0 < m) (hl : 0 < l) (hml : m * l ≤ n) :
    ∑ y : Fin n → Y,
      (ppmMainDist C n m l hm hml y).toReal ^ 2 / (constProdPMF C.P₀ n y).toReal =
      (1 + chiSqPMF C.P₁ C.P₀ / (m : ℝ)) ^ l := by
  have havg : ∀ y : Fin n → Y,
      (ppmMainDist C n m l hm hml y).toReal =
        ∑ pos : Fin l → Fin m,
          (constProdPMF (uniformFinPMF m hm) l pos).toReal *
            (channelProdPMF C.mainChannel (ppmCodeword n m l hml pos) y).toReal := fun y ↦ by
    rw [← ppmInputPMF_bind_mainChannel C n m l hm hl hml, ppmInputPMF_def, PMF.bind_map,
      PMF.bind_apply, tsum_fintype]
    dsimp only [Function.comp_apply]
    rw [ENNReal.toReal_sum fun pos _ ↦ ENNReal.mul_ne_top
      ((constProdPMF (uniformFinPMF m hm) l).apply_ne_top pos)
      ((channelProdPMF C.mainChannel (ppmCodeword n m l hml pos)).apply_ne_top y)]
    refine Finset.sum_congr rfl fun pos _ ↦ ?_
    rw [ENNReal.toReal_mul]
  calc ∑ y : Fin n → Y,
        (ppmMainDist C n m l hm hml y).toReal ^ 2 / (constProdPMF C.P₀ n y).toReal
      = ∑ y : Fin n → Y, (ppmMainDist C n m l hm hml y).toReal *
          ((ppmMainDist C n m l hm hml y).toReal / (constProdPMF C.P₀ n y).toReal) :=
          Finset.sum_congr rfl fun y _ ↦ by ring
    _ = ∑ y : Fin n → Y, ∑ pos : Fin l → Fin m,
          (constProdPMF (uniformFinPMF m hm) l pos).toReal *
            ((channelProdPMF C.mainChannel (ppmCodeword n m l hml pos) y).toReal *
              ((ppmMainDist C n m l hm hml y).toReal / (constProdPMF C.P₀ n y).toReal)) := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [havg y, Finset.sum_mul]
          refine Finset.sum_congr rfl fun pos _ ↦ by ring
    _ = ∑ pos : Fin l → Fin m, (constProdPMF (uniformFinPMF m hm) l pos).toReal *
          ∑ y : Fin n → Y,
            (channelProdPMF C.mainChannel (ppmCodeword n m l hml pos) y).toReal *
              ((ppmMainDist C n m l hm hml y).toReal / (constProdPMF C.P₀ n y).toReal) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun pos _ ↦ by rw [Finset.mul_sum]
    _ = ∑ pos : Fin l → Fin m, (constProdPMF (uniformFinPMF m hm) l pos).toReal *
          (1 + chiSqPMF C.P₁ C.P₀ / (m : ℝ)) ^ l := by
          refine Finset.sum_congr rfl fun pos _ ↦ ?_
          rw [sum_channelProdPMF_mul_ppmMainDist_div]
    _ = (1 + chiSqPMF C.P₁ C.P₀ / (m : ℝ)) ^ l := by
          rw [← Finset.sum_mul, (constProdPMF (uniformFinPMF m hm) l).sum_toReal_eq_one, one_mul]

/-- Exponential upper bound on the second moment of `ppmMainDist` against `P₀^{⊗ n}`:
`E_{P_{Y,PPM}}[P_{Y,PPM}(Y) / P₀^{⊗ n}(Y)] ≤ exp (l * χ₂(P₁ ‖ P₀) / m)`. -/
theorem ppmMainDist_secondMoment_le {Y Z : Type*} [Fintype Y] [Fintype Z]
    (C : BinaryCovertDMC Y Z) (n m l : ℕ) (hm : 0 < m) (hl : 0 < l) (hml : m * l ≤ n) :
    ∑ y : Fin n → Y,
      (ppmMainDist C n m l hm hml y).toReal ^ 2 / (constProdPMF C.P₀ n y).toReal ≤
      Real.exp ((l : ℝ) * chiSqPMF C.P₁ C.P₀ / (m : ℝ)) := by
  rw [sum_ppmMainDist_sq_div_constProdPMF C n m l hm hl hml]
  have hχ_nn : 0 ≤ chiSqPMF C.P₁ C.P₀ / (m : ℝ) :=
    div_nonneg (chiSqPMF_nonneg C.P₁ C.P₀) (Nat.cast_nonneg m)
  have hexp : 1 + chiSqPMF C.P₁ C.P₀ / (m : ℝ) ≤ Real.exp (chiSqPMF C.P₁ C.P₀ / (m : ℝ)) := by
    linarith [Real.add_one_le_exp (chiSqPMF C.P₁ C.P₀ / (m : ℝ))]
  calc (1 + chiSqPMF C.P₁ C.P₀ / (m : ℝ)) ^ l
      ≤ (Real.exp (chiSqPMF C.P₁ C.P₀ / (m : ℝ))) ^ l :=
        pow_le_pow_left₀ (by linarith) hexp l
    _ = Real.exp ((l : ℝ) * chiSqPMF C.P₁ C.P₀ / (m : ℝ)) := by
        rw [← Real.exp_nat_mul]; ring_nf

end SecondMoment

end Papers.arxiv_2609_24675

end
