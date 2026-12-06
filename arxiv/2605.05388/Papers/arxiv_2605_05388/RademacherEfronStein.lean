module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jnaneshwar Baslingker, Bálint Virág, "The
   Efron-Stein inequality for identically distributed pairs", arXiv:2605.05388,
   https://arxiv.org/abs/2605.05388. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BooleanFunction.SpectralCalculus
public import TauCeti.Probability.Distributions.Rademacher.Basic

/-! Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jnaneshwar Baslingker, Bálint Virág, "The
   Efron-Stein inequality for identically distributed pairs", arXiv:2605.05388,
   https://arxiv.org/abs/2605.05388. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Rademacher Walsh--Fourier Efron--Stein Inequality

Formalizes the Walsh--Fourier proof of the antipodal Rademacher case of the Efron--Stein
inequality (`Efron-Stein.tex`, lines 57--78), along with the
product Rademacher measure bridge to `Measure.pi (fun _ : ι ↦ rademacherMeasure)`.

## Main declarations

* `Papers.arxiv_2605_05388.cubeExpect_sub_not_sq_le_sum_flipCoord`:
  $\mathbb{E}_x[(g(x) - g(\neg x))^2] \le \sum_{i = 1}^n \mathbb{E}_x[(g(x) - g(x^{\oplus i}))^2]$
  on the Boolean hypercube `Fin n → Bool`.
* `Papers.arxiv_2605_05388.lintegral_rademacher_pi`,
  `Papers.arxiv_2605_05388.integrable_rademacher_pi`,
  `Papers.arxiv_2605_05388.integral_rademacher_pi_eq_cubeExpect`:
  product Rademacher measure bridge via `CommunicationComplexity.boolSign`.
* `Papers.arxiv_2605_05388.integral_rademacher_pi_sub_neg_sq_le`,
  `Papers.arxiv_2605_05388.lintegral_rademacher_pi_sub_neg_sq_le`:
  Rademacher sign-flip Efron--Stein inequality on `Fin n → ℝ` in Bochner and `ℝ≥0∞` forms.

## Source correspondence

* `Efron-Stein.tex` (lines 57--78):
  - Boolean Walsh--Fourier step: `Papers.arxiv_2605_05388.cubeExpect_sub_not_sq_le_sum_flipCoord`.
  - Product Rademacher forms: `Papers.arxiv_2605_05388.integral_rademacher_pi_sub_neg_sq_le`,
    `Papers.arxiv_2605_05388.lintegral_rademacher_pi_sub_neg_sq_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_05388

open MeasureTheory
open scoped BigOperators ENNReal

section RademacherWalshFourier

private def notCubeEquiv (n : ℕ) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun x i := !(x i)
  invFun x i := !(x i)
  left_inv x := funext fun i ↦ Bool.not_not (x i)
  right_inv x := funext fun i ↦ Bool.not_not (x i)

private lemma walshChar_not {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) :
    BooleanFunction.walshChar S (fun i ↦ !(x i)) =
      (-1 : ℝ) ^ S.card * BooleanFunction.walshChar S x := by
  rw [BooleanFunction.walshChar_def, BooleanFunction.walshChar_def]
  have hprod : (∏ i ∈ S, CommunicationComplexity.boolSign (!(x i))) =
      ∏ i ∈ S, (-1 : ℝ) * CommunicationComplexity.boolSign (x i) :=
    Finset.prod_congr rfl fun i _ ↦ by
      rw [CommunicationComplexity.boolSign_not, neg_one_mul]
  rw [hprod, Finset.prod_mul_distrib, Finset.prod_const]

private lemma fourierCoeff_comp_not {n : ℕ} (g : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) :
    BooleanFunction.fourierCoeff (fun x ↦ g (fun i ↦ !(x i))) S =
      (-1 : ℝ) ^ S.card * BooleanFunction.fourierCoeff g S := by
  rw [BooleanFunction.fourierCoeff_def, BooleanFunction.cubeInner_def,
    BooleanFunction.fourierCoeff_def, BooleanFunction.cubeInner_def,
    ← BooleanFunction.cubeExpect_comp_equiv (notCubeEquiv n),
    ← BooleanFunction.cubeExpect_smul]
  refine congrArg BooleanFunction.cubeExpect (funext fun x ↦ ?_)
  dsimp [notCubeEquiv]
  simp only [Bool.not_not]
  rw [walshChar_not]
  ring

/-- **Rademacher Walsh--Fourier inequality on the Boolean hypercube**: for every
$g : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathbb{R}$,
$\mathbb{E}_x[(g(x) - g(\neg x))^2] \le \sum_{i} \mathbb{E}_x[(g(x) - g(x^{\oplus i}))^2]$. -/
theorem cubeExpect_sub_not_sq_le_sum_flipCoord {n : ℕ} (g : (Fin n → Bool) → ℝ) :
    BooleanFunction.cubeExpect (fun x ↦ (g x - g (fun i ↦ !(x i))) ^ 2) ≤
      ∑ i : Fin n,
        BooleanFunction.cubeExpect (fun x ↦ (g x - g (BooleanFunction.flipCoord i x)) ^ 2) := by
  have hdiff : ∀ S : Finset (Fin n),
      BooleanFunction.fourierCoeff (fun x ↦ g x - g (fun i ↦ !(x i))) S ^ 2 ≤
        4 * (S.card : ℝ) * BooleanFunction.fourierCoeff g S ^ 2 := by
    intro S
    rw [BooleanFunction.fourierCoeff_sub, fourierCoeff_comp_not,
      show BooleanFunction.fourierCoeff g S -
          (-1 : ℝ) ^ S.card * BooleanFunction.fourierCoeff g S =
        (1 - (-1 : ℝ) ^ S.card) * BooleanFunction.fourierCoeff g S by ring, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rcases Nat.even_or_odd S.card with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hev : Even S.card := ⟨k, hk⟩
      rw [hev.neg_one_pow]
      norm_num
    · have hod : Odd S.card := ⟨k, hk⟩
      rw [hod.neg_one_pow]
      have hcard : (1 : ℝ) ≤ (S.card : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ S.card)
      linarith
  have hparseval :
      BooleanFunction.cubeExpect (fun x ↦ (g x - g (fun i ↦ !(x i))) ^ 2) ≤
        4 * BooleanFunction.totalInf g := by
    calc BooleanFunction.cubeExpect (fun x ↦ (g x - g (fun i ↦ !(x i))) ^ 2)
        = ∑ S : Finset (Fin n),
            BooleanFunction.fourierCoeff (fun x ↦ g x - g (fun i ↦ !(x i))) S ^ 2 :=
          BooleanFunction.parseval _
      _ ≤ ∑ S : Finset (Fin n), 4 * (S.card : ℝ) * BooleanFunction.fourierCoeff g S ^ 2 :=
          Finset.sum_le_sum fun S _ ↦ hdiff S
      _ = 4 * ∑ S : Finset (Fin n), (S.card : ℝ) * BooleanFunction.fourierCoeff g S ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun S _ ↦ by ring
      _ = 4 * BooleanFunction.totalInf g := by
          rw [BooleanFunction.totalInf_eq_sum_card_mul_fourierCoeff_sq]
  refine hparseval.trans_eq ?_
  rw [BooleanFunction.totalInf_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [BooleanFunction.coordInf_eq_quarter_cubeExpect_sub_flipCoord_sq]
  ring

private noncomputable def boolUniformMeasure : Measure Bool :=
  (1 / 2 : NNReal) • Measure.dirac false + (1 / 2 : NNReal) • Measure.dirac true

private instance : IsProbabilityMeasure boolUniformMeasure := by
  refine ⟨?_⟩
  rw [boolUniformMeasure, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Measure.dirac_apply' _ MeasurableSet.univ]
  simp [ENNReal.inv_two_add_inv_two]

private lemma boolUniformMeasure_singleton (b : Bool) :
    boolUniformMeasure {b} = (2⁻¹ : ℝ≥0∞) := by
  rw [boolUniformMeasure, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ (measurableSet_singleton b),
    Measure.dirac_apply' _ (measurableSet_singleton b)]
  cases b <;> simp

private lemma boolUniformMeasure_map_boolSign :
    boolUniformMeasure.map CommunicationComplexity.boolSign =
      TauCeti.Probability.rademacherMeasure := by
  have hm : Measurable CommunicationComplexity.boolSign := measurable_from_top
  rw [boolUniformMeasure, Measure.map_add _ _ hm,
    Measure.map_smul _ hm.aemeasurable, Measure.map_smul _ hm.aemeasurable,
    Measure.map_dirac' hm false, Measure.map_dirac' hm true,
    CommunicationComplexity.boolSign_false, CommunicationComplexity.boolSign_true,
    TauCeti.Probability.rademacherMeasure_eq, add_comm]

private lemma pi_boolUniformMeasure_eq_sum_dirac (ι : Type*) [Fintype ι] :
    Measure.pi (fun _ : ι ↦ boolUniformMeasure) =
      Measure.sum (fun x : ι → Bool ↦ (2⁻¹ : ℝ≥0∞) ^ Fintype.card ι • Measure.dirac x) := by
  classical
  have hpi := Measure.sum_smul_dirac (Measure.pi fun _ : ι ↦ boolUniformMeasure)
  rw [← hpi]
  congr 1
  funext x
  have hset : ({x} : Set (ι → Bool)) = Set.univ.pi (fun i ↦ {x i}) := by
    ext y
    simp [funext_iff]
  rw [hset, Measure.pi_pi]
  simp [boolUniformMeasure_singleton]

private lemma rademacherPi_eq_sum_dirac (ι : Type*) [Fintype ι] :
    (Measure.pi fun _ : ι ↦ TauCeti.Probability.rademacherMeasure) =
      Measure.sum (fun x : ι → Bool ↦
        (2⁻¹ : ℝ≥0∞) ^ Fintype.card ι •
          Measure.dirac (fun i ↦ CommunicationComplexity.boolSign (x i))) := by
  have hsign : Measurable CommunicationComplexity.boolSign := measurable_from_top
  have hm : Measurable (fun (x : ι → Bool) (i : ι) ↦ CommunicationComplexity.boolSign (x i)) :=
    measurable_pi_iff.mpr fun i ↦ hsign.comp (measurable_pi_apply i)
  have hmp : MeasurePreserving (fun (x : ι → Bool) (i : ι) ↦ CommunicationComplexity.boolSign (x i))
      (Measure.pi fun _ : ι ↦ boolUniformMeasure)
      (Measure.pi fun _ : ι ↦ TauCeti.Probability.rademacherMeasure) :=
    measurePreserving_pi (fun _ : ι ↦ boolUniformMeasure)
      (fun _ : ι ↦ TauCeti.Probability.rademacherMeasure)
      fun _ ↦ ⟨hsign, boolUniformMeasure_map_boolSign⟩
  rw [← hmp.map_eq, pi_boolUniformMeasure_eq_sum_dirac ι, Measure.map_sum hm.aemeasurable]
  congr 1
  funext x
  rw [Measure.map_smul _ hm.aemeasurable, Measure.map_dirac' hm x]

/-- Lower integral of any nonnegative `ℝ≥0∞`-valued function over the product Rademacher measure
`Measure.pi (fun _ : ι ↦ rademacherMeasure)` expressed as a uniform sum over `ι → Bool`. -/
theorem lintegral_rademacher_pi {ι : Type*} [Fintype ι] [DecidableEq ι] (F : (ι → ℝ) → ℝ≥0∞) :
    ∫⁻ ε, F ε ∂(Measure.pi fun _ : ι ↦ TauCeti.Probability.rademacherMeasure) =
      (2⁻¹ : ℝ≥0∞) ^ Fintype.card ι *
        ∑ x : ι → Bool, F (fun i ↦ CommunicationComplexity.boolSign (x i)) := by
  rw [rademacherPi_eq_sum_dirac ι, lintegral_sum_measure, tsum_fintype]
  simp_rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  rw [Finset.mul_sum]

/-- Every real-valued function on `ι → ℝ` is integrable with respect to the finitely supported
product Rademacher measure `Measure.pi (fun _ : ι ↦ rademacherMeasure)`. -/
theorem integrable_rademacher_pi {ι : Type*} [Fintype ι] (h : (ι → ℝ) → ℝ) :
    Integrable h (Measure.pi fun _ : ι ↦ TauCeti.Probability.rademacherMeasure) := by
  classical
  rw [rademacherPi_eq_sum_dirac ι]
  refine integrable_sum_dirac (fun _ ↦ by simp) ?_
  exact (hasSum_fintype _).summable

private lemma integral_rademacher_pi_eq_sum_div {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : (ι → ℝ) → ℝ) :
    ∫ ε, h ε ∂(Measure.pi fun _ : ι ↦ TauCeti.Probability.rademacherMeasure) =
      (∑ x : ι → Bool, h (fun i ↦ CommunicationComplexity.boolSign (x i))) /
        (2 : ℝ) ^ Fintype.card ι := by
  rw [rademacherPi_eq_sum_dirac ι, integral_sum_dirac (fun _ ↦ by simp), tsum_fintype]
  simp only [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul, inv_pow]
  rw [← Finset.mul_sum, inv_mul_eq_div]

/-- Bochner expectation of any real-valued function under the product Rademacher measure
`Measure.pi (fun _ : ι ↦ rademacherMeasure)` equals the hypercube expectation `cubeExpect`
along `CommunicationComplexity.boolSign`. -/
theorem integral_rademacher_pi_eq_cubeExpect {ι : Type*} [Fintype ι] (h : (ι → ℝ) → ℝ) :
    ∫ ε, h ε ∂(Measure.pi fun _ : ι ↦ TauCeti.Probability.rademacherMeasure) =
      BooleanFunction.cubeExpect (fun x ↦ h (fun i ↦ CommunicationComplexity.boolSign (x i))) := by
  classical
  rw [integral_rademacher_pi_eq_sum_div, BooleanFunction.cubeExpect_def]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext x
  simp [@Finset.mem_univ _ BooleanFunction.instFintypeBoolCube]

private lemma boolSign_flipCoord {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    (fun j ↦ CommunicationComplexity.boolSign (BooleanFunction.flipCoord i x j)) =
      Function.update (fun j ↦ CommunicationComplexity.boolSign (x j)) i
        (-(CommunicationComplexity.boolSign (x i))) := by
  ext j
  by_cases hj : j = i
  · subst hj
    simp [BooleanFunction.flipCoord_same, CommunicationComplexity.boolSign_not]
  · simp [BooleanFunction.flipCoord_of_ne _ hj, Function.update_of_ne hj]

private lemma boolSign_not_vec {n : ℕ} (x : Fin n → Bool) :
    (fun j ↦ CommunicationComplexity.boolSign (!(x j))) =
      -(fun j ↦ CommunicationComplexity.boolSign (x j)) := by
  ext j
  simp [CommunicationComplexity.boolSign_not]

/-- **Rademacher Efron--Stein inequality on `Fin n → ℝ` (Bochner integral form)**:
under the product Rademacher measure,
$\mathbb{E}[(h(\varepsilon) - h(-\varepsilon))^2] \le
\sum_{i} \mathbb{E}[(h(\varepsilon) - h(\varepsilon^{(i)}))^2]$
where $\varepsilon^{(i)}$ negates coordinate $i$. -/
theorem integral_rademacher_pi_sub_neg_sq_le {n : ℕ} (h : (Fin n → ℝ) → ℝ) :
    ∫ ε, (h ε - h (-ε)) ^ 2
        ∂(Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) ≤
      ∑ i : Fin n, ∫ ε, (h ε - h (Function.update ε i (-ε i))) ^ 2
        ∂(Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) := by
  rw [integral_rademacher_pi_eq_cubeExpect]
  simp_rw [integral_rademacher_pi_eq_cubeExpect, ← boolSign_not_vec, ← boolSign_flipCoord]
  exact cubeExpect_sub_not_sq_le_sum_flipCoord
    (fun x ↦ h (fun j ↦ CommunicationComplexity.boolSign (x j)))

/-- **Rademacher Efron--Stein inequality on `Fin n → ℝ` (`ℝ≥0∞` `lintegral` form)**:
under the product Rademacher measure,
$\int^- (h(\varepsilon) - h(-\varepsilon))^2 \le
\sum_i \int^- (h(\varepsilon) - h(\varepsilon^{(i)}))^2$. -/
theorem lintegral_rademacher_pi_sub_neg_sq_le {n : ℕ} (h : (Fin n → ℝ) → ℝ) :
    ∫⁻ ε, ENNReal.ofReal ((h ε - h (-ε)) ^ 2)
        ∂(Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) ≤
      ∑ i : Fin n, ∫⁻ ε, ENNReal.ofReal ((h ε - h (Function.update ε i (-ε i))) ^ 2)
        ∂(Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) := by
  have hlhs :
      ∫⁻ ε, ENNReal.ofReal ((h ε - h (-ε)) ^ 2)
          ∂(Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) =
        ENNReal.ofReal (∫ ε, (h ε - h (-ε)) ^ 2
          ∂(Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_rademacher_pi _)
      (ae_of_all _ fun _ ↦ sq_nonneg _)]
  have hrhs : ∀ i : Fin n,
      ∫⁻ ε, ENNReal.ofReal ((h ε - h (Function.update ε i (-ε i))) ^ 2)
          ∂(Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) =
        ENNReal.ofReal (∫ ε, (h ε - h (Function.update ε i (-ε i))) ^ 2
          ∂(Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure)) := by
    intro i
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_rademacher_pi _)
      (ae_of_all _ fun _ ↦ sq_nonneg _)]
  rw [hlhs]
  simp_rw [hrhs]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ integral_nonneg fun _ ↦ sq_nonneg _]
  exact ENNReal.ofReal_le_ofReal (integral_rademacher_pi_sub_neg_sq_le h)

end RademacherWalshFourier

end Papers.arxiv_2605_05388
