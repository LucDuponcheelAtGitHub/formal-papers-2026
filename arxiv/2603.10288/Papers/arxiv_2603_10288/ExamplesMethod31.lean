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

public import Papers.arxiv_2603_10288.Methods
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Examples via Method 3.1 (`ex:4.1`–`ex:4.4` and 2D Null-Locus Modification)

This module formalizes Examples 4.1–4.4 and the unnumbered two-dimensional null-locus modification
example from Section 3 of *Version-Robust Methods for Identifying Minimal Sufficient Statistics*
(`arXiv:2603.10288`), illustrating Method 3.1 (`meth_3_1`).

## Main declarations

- **Example 4.1 (`ex:4.1`)**: `SymmetricDensity`, `symmetricSampleModel`,
  `symmetricProdDensity`, `absOrderStats`, `cauchyZeroDensity`,
  `isProbabilityMeasure_symmetricSampleModel`, `isDensity_symmetricProdDensity`,
  `isSufficientStat_absOrderStats`, `isMinimalSufficientStat_absOrderStats`.
- **Example 4.2 (`ex:4.2`)**: `truncConst`, `truncDensity`, `truncProdDensity`,
  `truncSampleModel`, `isMinimalSufficientStat_minOrderStat_trunc`.
- **Example 4.3 (`ex:4.3`)**: `halfNormalDensity`, `halfNormalProdDensity`,
  `halfNormalSampleModel`, `halfNormalStat`, `isMinimalSufficientStat_halfNormalStat`.
- **Example 4.4 (`ex:4.4`)**: `PosQuadrant`, `posQuadrantMeasure`, `simplexPairDensity`,
  `simplexProdDensity`, `simplexSampleModel`, `simplexMaxSumStat`,
  `isMinimalSufficientStat_simplexMaxSumStat`.
- **Unnumbered 2D null-locus example**: `radialZeroLocusDensity`, `radialZeroLocusModel`,
  `radialSumSq`, `radialSumSqMod`, `radialSumSq_fails_meth_3_1_hypothesis`,
  `isMinimalSufficientStat_radialSumSqMod`, `isMinimalSufficientStat_radialSumSq`.

## Source correspondence

Source file: `Cavalcante-Patriota.tex` (`arXiv:2603.10288v2`).

- Example 4.1 (`\label{ex:4.1}`): `SymmetricDensity`, `symmetricSampleModel`, `absOrderStats`,
  `isSufficientStat_absOrderStats`, `isMinimalSufficientStat_absOrderStats`.
- Example 4.2 (`\label{ex:4.2}`): `truncConst`, `truncDensity`, `truncSampleModel`,
  `isMinimalSufficientStat_minOrderStat_trunc`.
- Example 4.3 (`\label{ex:4.3}`): `halfNormalDensity`, `halfNormalSampleModel`,
  `halfNormalStat`, `isMinimalSufficientStat_halfNormalStat`.
- Example 4.4 (`\label{ex:4.4}`): `PosQuadrant`, `posQuadrantMeasure`, `simplexPairDensity`,
  `simplexSampleModel`, `simplexMaxSumStat`, `isMinimalSufficientStat_simplexMaxSumStat`.
- Unnumbered example (lines 199–215): `radialZeroLocusDensity`, `radialZeroLocusModel`,
  `radialSumSq`, `radialSumSqMod`, `radialSumSq_fails_meth_3_1_hypothesis`,
  `isMinimalSufficientStat_radialSumSqMod`, `isMinimalSufficientStat_radialSumSq`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal BigOperators

namespace Papers.arxiv_2603_10288

private lemma isDensity_pi_of_isDensity {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [SigmaFinite μ] (k : ℕ) {f : α → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x) :
    IsDensity (Measure.pi fun _ : Fin k ↦ μ.withDensity (fun x ↦ ENNReal.ofReal (f x)))
      (Measure.pi fun _ : Fin k ↦ μ) (fun x : Fin k → α ↦ ∏ i : Fin k, f (x i)) := by
  refine ⟨Finset.measurable_prod Finset.univ fun i _ ↦ hf_meas.comp (measurable_pi_apply i),
    fun x ↦ Finset.prod_nonneg fun i _ ↦ hf_nn (x i), ?_⟩
  rw [TauCeti.pi_withDensity (fun _ : Fin k ↦ μ) (fun _ ↦ hf_meas.ennreal_ofReal)]
  exact withDensity_congr_ae (Eventually.of_forall fun x ↦
    (ENNReal.ofReal_prod_of_nonneg fun i _ ↦ hf_nn (x i)).symm)

/-! ### Example 4.1: Symmetric Densities and Absolute Order Statistics -/

section Example41

/-- Parameter space of symmetric probability densities on `ℝ` with respect to Lebesgue measure. -/
@[expose] def SymmetricDensity : Type :=
  {f : ℝ → ℝ //
    IsDensity (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) volume f ∧
      IsProbabilityMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) ∧
      ∀ x : ℝ, f x = f (-x)}

/-- The i.i.d. `n`-sample statistical model indexed by `SymmetricDensity`. -/
@[expose] noncomputable def symmetricSampleModel (n : ℕ) :
    SymmetricDensity → Measure (Fin n → ℝ) :=
  iidSampleLaw n (fun f ↦ volume.withDensity (fun x ↦ ENNReal.ofReal (f.1 x)))

/-- Definitional unfolding of `symmetricSampleModel`. -/
theorem symmetricSampleModel_def (n : ℕ) :
    symmetricSampleModel n =
      iidSampleLaw n (fun f ↦ volume.withDensity (fun x ↦ ENNReal.ofReal (f.1 x))) :=
  rfl

/-- Evaluation of `symmetricSampleModel`. -/
@[simp, grind =]
theorem symmetricSampleModel_apply (n : ℕ) (f : SymmetricDensity) :
    symmetricSampleModel n f =
      Measure.pi (fun _ : Fin n ↦ volume.withDensity (fun x ↦ ENNReal.ofReal (f.1 x))) :=
  rfl

/-- Each `symmetricSampleModel n f` is a probability measure. -/
theorem isProbabilityMeasure_symmetricSampleModel (n : ℕ) (f : SymmetricDensity) :
    IsProbabilityMeasure (symmetricSampleModel n f) := by
  have _ : ∀ g : SymmetricDensity,
      IsProbabilityMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (g.1 x))) :=
    fun g ↦ g.2.2.1
  exact isProbabilityMeasure_iidSampleLaw n _ f

/-- Joint Lebesgue density `x ↦ ∏ i, f.1 (x i)` of `symmetricSampleModel n f`. -/
@[expose] noncomputable def symmetricProdDensity (n : ℕ) (f : SymmetricDensity)
    (x : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, f.1 (x i)

/-- Definitional unfolding of `symmetricProdDensity`. -/
theorem symmetricProdDensity_def (n : ℕ) (f : SymmetricDensity) :
    symmetricProdDensity n f = fun x : Fin n → ℝ ↦ ∏ i : Fin n, f.1 (x i) :=
  rfl

/-- Evaluation of `symmetricProdDensity`. -/
@[simp, grind =]
theorem symmetricProdDensity_apply (n : ℕ) (f : SymmetricDensity) (x : Fin n → ℝ) :
    symmetricProdDensity n f x = ∏ i : Fin n, f.1 (x i) :=
  rfl

/-- `symmetricProdDensity n f` is a valid Lebesgue density of `symmetricSampleModel n f`. -/
theorem isDensity_symmetricProdDensity (n : ℕ) (f : SymmetricDensity) :
    IsDensity (symmetricSampleModel n f) (volume : Measure (Fin n → ℝ))
      (symmetricProdDensity n f) := by
  have _ := f.2.2.1
  rw [symmetricSampleModel_apply, symmetricProdDensity_def]
  exact isDensity_pi_of_isDensity volume n f.2.1.measurable f.2.1.nonneg

/-- The absolute order statistic `(|x|_{(1)}, …, |x|_{(n)})`. -/
@[expose] noncomputable def absOrderStats (n : ℕ) (x : Fin n → ℝ) : Fin n → ℝ :=
  orderStats n (fun i ↦ |x i|)

/-- Definitional unfolding of `absOrderStats`. -/
theorem absOrderStats_def (n : ℕ) :
    absOrderStats n = fun x : Fin n → ℝ ↦ orderStats n (fun i ↦ |x i|) :=
  rfl

/-- Evaluation of `absOrderStats`. -/
@[simp, grind =]
theorem absOrderStats_apply (n : ℕ) (x : Fin n → ℝ) :
    absOrderStats n x = orderStats n (fun i ↦ |x i|) :=
  rfl

private lemma measurable_absOrderStats (n : ℕ) : Measurable (absOrderStats n) :=
  (measurable_orderStats n).comp
    (measurable_pi_iff.mpr fun i ↦ continuous_abs.measurable.comp (measurable_pi_apply i))

/-- The symmetric $\mathrm{Cauchy}(0, \alpha)$ density `x ↦ 1 / (π * α * (1 + (x / α)^2))`
packaged as an element of `SymmetricDensity`. -/
@[expose] noncomputable def cauchyZeroDensity (α : ℝ) (hα : 0 < α) : SymmetricDensity :=
  ⟨fun x ↦ 1 / (Real.pi * α * (1 + (x / α) ^ 2)),
    by
      let f : ℝ → ℝ := fun x ↦ 1 / (Real.pi * α * (1 + (x / α) ^ 2))
      have hf_meas : Measurable f := by fun_prop
      have hf_nn : ∀ x : ℝ, 0 ≤ f x := fun x ↦ by
        have hpi : 0 < Real.pi := Real.pi_pos
        dsimp only [f]
        positivity
      exact ⟨hf_meas, hf_nn, rfl⟩,
    by
      let f : ℝ → ℝ := fun x ↦ 1 / (Real.pi * α * (1 + (x / α) ^ 2))
      have hf_nn : ∀ x : ℝ, 0 ≤ f x := fun x ↦ by
        have hpi : 0 < Real.pi := Real.pi_pos
        dsimp only [f]
        positivity
      have hf_rew : f = fun x : ℝ ↦ (Real.pi * α)⁻¹ * (1 + (x * α⁻¹) ^ 2)⁻¹ := by
        ext x; dsimp only [f]; rw [one_div, mul_inv, div_eq_mul_inv]
      have hf_int : Integrable f volume := by
        rw [hf_rew]
        exact (integrable_inv_one_add_sq.comp_mul_right' (inv_ne_zero hα.ne')).const_mul _
      have hf_int_one : ∫ x : ℝ, f x = 1 := by
        rw [hf_rew, integral_const_mul,
          Measure.integral_comp_mul_right (fun y : ℝ ↦ (1 + y ^ 2)⁻¹) α⁻¹,
          inv_inv, abs_of_pos hα, smul_eq_mul, integral_univ_inv_one_add_sq]
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        have hα_ne : α ≠ 0 := hα.ne'
        field_simp
      rw [isProbabilityMeasure_iff, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
        ← ofReal_integral_eq_lintegral_ofReal hf_int (Eventually.of_forall hf_nn),
        hf_int_one, ENNReal.ofReal_one],
    fun x ↦ by dsimp only; rw [neg_div, neg_sq]⟩

/-- Evaluation of `cauchyZeroDensity`. -/
@[simp, grind =]
theorem cauchyZeroDensity_apply (α : ℝ) (hα : 0 < α) (x : ℝ) :
    (cauchyZeroDensity α hα).1 x = 1 / (Real.pi * α * (1 + (x / α) ^ 2)) :=
  rfl

/-- **Sufficiency of `absOrderStats` (`ex:4.1`)**: `( |X|_{(1)}, …, |X|_{(n)} )` is sufficient
for `symmetricSampleModel n`. -/
theorem isSufficientStat_absOrderStats (n : ℕ) :
    IsSufficientStat (symmetricSampleModel n) (absOrderStats n) := by
  have _ : ∀ f : SymmetricDensity, IsProbabilityMeasure (symmetricSampleModel n f) :=
    isProbabilityMeasure_symmetricSampleModel n
  let g : SymmetricDensity → (Fin n → ℝ) → ℝ := fun f t ↦ ∏ i : Fin n, f.1 (t i)
  have hg_meas : ∀ f : SymmetricDensity, Measurable (g f) := fun f ↦
    Finset.measurable_prod Finset.univ fun i _ ↦ f.2.1.measurable.comp (measurable_pi_apply i)
  have hg_nn : ∀ (f : SymmetricDensity) (t : Fin n → ℝ), 0 ≤ g f t := fun f t ↦
    Finset.prod_nonneg fun i _ ↦ f.2.1.nonneg (t i)
  refine isSufficientStat_of_factorization (symmetricSampleModel n)
    (volume : Measure (Fin n → ℝ)) ⟨cauchyZeroDensity 1 zero_lt_one⟩ (measurable_absOrderStats n)
    (isDensity_symmetricProdDensity n) hg_meas hg_nn measurable_const (fun _ ↦ zero_le_one) ?_
  intro f x
  rw [symmetricProdDensity_apply, mul_one]
  dsimp only [g]
  rw [absOrderStats_apply, orderStats_def]
  have hsymm : ∀ y : ℝ, f.1 |y| = f.1 y := fun y ↦ by
    rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hy]
    · rw [abs_of_nonpos hy, ← f.2.2.2 y]
  have hperm : ∏ i : Fin n, f.1 (|x (Tuple.sort (fun j ↦ |x j|) i)|) =
      ∏ i : Fin n, f.1 |x i| := by
    let σ := Tuple.sort (fun j ↦ |x j|)
    simpa [σ, Function.comp_apply] using Equiv.prod_comp σ (fun j ↦ f.1 |x j|)
  calc
    ∏ i : Fin n, f.1 (x i) = ∏ i : Fin n, f.1 |x i| :=
      Finset.prod_congr rfl fun i _ ↦ (hsymm (x i)).symm
    _ = ∏ i : Fin n, f.1 ((fun j ↦ |x j|) (Tuple.sort (fun j ↦ |x j|) i)) := hperm.symm

private noncomputable def cauchyZeroPoly {n : ℕ} (x : Fin n → ℝ) : Polynomial ℝ :=
  ∏ i : Fin n, (Polynomial.X ^ 2 + Polynomial.C (x i ^ 2))

private lemma monic_cauchyZeroPoly {n : ℕ} (x : Fin n → ℝ) : (cauchyZeroPoly x).Monic :=
  Polynomial.monic_prod_of_monic Finset.univ _ fun i _ ↦
    Polynomial.monic_X_pow_add_C (x i ^ 2) (by decide)

private lemma eval_cauchyZeroPoly {n : ℕ} (x : Fin n → ℝ) (α : ℝ) :
    (cauchyZeroPoly x).eval α = ∏ i : Fin n, (α ^ 2 + x i ^ 2) := by
  rw [cauchyZeroPoly, Polynomial.eval_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by simp

private lemma complex_sq_add_sq_factor (a : ℝ) :
    Polynomial.X ^ 2 + Polynomial.C ((a ^ 2 : ℝ) : ℂ) =
      (Polynomial.X - Polynomial.C (Complex.I * a)) *
        (Polynomial.X - Polynomial.C (-Complex.I * a)) := by
  have hc : ((a ^ 2 : ℝ) : ℂ) = -(Complex.I * a) ^ 2 := by
    push_cast; rw [mul_pow, Complex.I_sq]; ring
  rw [hc, Polynomial.C_neg]
  have hdiff : Polynomial.X - Polynomial.C (-Complex.I * a) =
      Polynomial.X + Polynomial.C (Complex.I * a) := by
    rw [neg_mul, map_neg, sub_neg_eq_add]
  rw [hdiff, mul_comm (Polynomial.X - Polynomial.C (Complex.I * a)), ← sq_sub_sq,
    sub_eq_add_neg, Polynomial.C_pow]

private lemma cauchyZeroPoly_map_roots_im_abs {n : ℕ} (x : Fin n → ℝ) :
    (((cauchyZeroPoly x).map (algebraMap ℝ ℂ)).roots.map (fun z : ℂ ↦ |z.im|)) =
      2 • ((Finset.univ : Finset (Fin n)).val.map fun i ↦ |x i|) := by
  let pC : Polynomial ℂ :=
    ∏ i : Fin n,
      ((Polynomial.X - Polynomial.C (Complex.I * x i)) *
        (Polynomial.X - Polynomial.C (-Complex.I * x i)))
  have hmap : (cauchyZeroPoly x).map (algebraMap ℝ ℂ) = pC := by
    rw [cauchyZeroPoly, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    exact complex_sq_add_sq_factor (x i)
  have hne : pC ≠ 0 := by
    rw [← hmap]; exact ((monic_cauchyZeroPoly x).map (algebraMap ℝ ℂ)).ne_zero
  rw [hmap, Polynomial.roots_prod _ _ hne, Multiset.map_bind]
  have hterm : ∀ i : Fin n,
      (((Polynomial.X - Polynomial.C (Complex.I * x i)) *
          (Polynomial.X - Polynomial.C (-Complex.I * x i))).roots.map
        (fun z : ℂ ↦ |z.im|)) = {|x i|, |x i|} := fun i ↦ by
    have hm1 : (Polynomial.X - Polynomial.C (Complex.I * x i)).Monic :=
      Polynomial.monic_X_sub_C _
    have hm2 : (Polynomial.X - Polynomial.C (-Complex.I * x i)).Monic :=
      Polynomial.monic_X_sub_C _
    rw [Polynomial.roots_mul (hm1.mul hm2).ne_zero, Polynomial.roots_X_sub_C,
      Polynomial.roots_X_sub_C, Multiset.map_add, Multiset.map_singleton, Multiset.map_singleton]
    simp [Complex.mul_im, abs_neg]
  rw [Multiset.bind_congr fun i _ ↦ hterm i]
  change ((Finset.univ : Finset (Fin n)).val.bind fun i ↦ |x i| ::ₘ {|x i|}) = _
  have hsplit : ∀ m : Multiset (Fin n),
      (m.bind fun i : Fin n ↦ (|x i| ::ₘ {|x i|} : Multiset ℝ)) = 2 • (m.map fun i ↦ |x i|) := by
    intro m
    induction m using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.cons_bind, Multiset.map_cons, two_smul, ih, Multiset.cons_add]
      congr 1
      rw [← Multiset.singleton_add, add_left_comm]
  exact hsplit _

/-- **Example 4.1 (`ex:4.1`)**: For an i.i.d. sample $X_1, \dots, X_n$ from the nonparametric
family of all symmetric probability densities on $\mathbb{R}$, the vector of absolute order
statistics $(|X|_{(1)}, \dots, |X|_{(n)})$ is minimal sufficient. -/
theorem isMinimalSufficientStat_absOrderStats (n : ℕ) :
    IsMinimalSufficientStat (symmetricSampleModel n) (absOrderStats n) := by
  have _ : ∀ f : SymmetricDensity, IsProbabilityMeasure (symmetricSampleModel n f) :=
    isProbabilityMeasure_symmetricSampleModel n
  let Θ₀ : Set SymmetricDensity :=
    Set.range (fun q : {q : ℚ // 0 < q} ↦ cauchyZeroDensity q.1 (Rat.cast_pos.mpr q.2))
  have hΘ₀_ne : Θ₀.Nonempty := ⟨cauchyZeroDensity (1 : ℚ) (by norm_num), ⟨⟨1, by norm_num⟩, rfl⟩⟩
  have hΘ₀_cnt : Θ₀.Countable := Set.countable_range _
  refine meth_3_1 (symmetricSampleModel n) (volume : Measure (Fin n → ℝ))
    (isSufficientStat_absOrderStats n) (isDensity_symmetricProdDensity n) hΘ₀_ne hΘ₀_cnt ?_
  rintro x y ⟨h, hh_pos, heq⟩
  have hpoly_rat : ∀ q : {q : ℚ // 0 < q},
      (cauchyZeroPoly x).eval (q.1 : ℝ) = (Polynomial.C h * cauchyZeroPoly y).eval (q.1 : ℝ) := by
    intro q
    let qR : ℝ := (q.1 : ℝ)
    have hq_pos : 0 < qR := Rat.cast_pos.mpr q.2
    have hdens := heq (cauchyZeroDensity q.1 hq_pos) ⟨q, rfl⟩
    simp only [symmetricProdDensity_apply, cauchyZeroDensity_apply] at hdens
    let Px : ℝ := ∏ i : Fin n, (qR ^ 2 + x i ^ 2)
    let Py : ℝ := ∏ i : Fin n, (qR ^ 2 + y i ^ 2)
    have hterm_eq (z : ℝ) :
        1 / (Real.pi * qR * (1 + (z / qR) ^ 2)) = (qR / Real.pi) * ((qR ^ 2 + z ^ 2)⁻¹) := by
      have := hq_pos.ne'; have := Real.pi_ne_zero; field_simp
    have hdens' : ∏ i : Fin n, (qR / Real.pi) * ((qR ^ 2 + y i ^ 2)⁻¹) =
        (∏ i : Fin n, (qR / Real.pi) * ((qR ^ 2 + x i ^ 2)⁻¹)) * h := by
      simpa only [hterm_eq, qR] using hdens
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Finset.prod_inv_distrib, Finset.prod_inv_distrib] at hdens'
    have hpref_ne : (qR / Real.pi) ^ n ≠ 0 := pow_ne_zero _ (div_pos hq_pos Real.pi_pos).ne'
    have hinv : Py⁻¹ = Px⁻¹ * h :=
      mul_left_cancel₀ hpref_ne (hdens'.trans (mul_assoc _ _ _))
    have hx_ne : Px ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ by positivity
    have hy_ne : Py ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ by positivity
    have hprod_eq : Px = h * Py := by
      have hmul := congrArg (fun r ↦ Px * (r * Py)) hinv
      rw [inv_mul_cancel₀ hy_ne, mul_one, mul_assoc, mul_comm h, ← mul_assoc,
        mul_inv_cancel₀ hx_ne, one_mul, mul_comm] at hmul
      exact hmul
    rw [Polynomial.eval_mul, Polynomial.eval_C, eval_cauchyZeroPoly, eval_cauchyZeroPoly]
    exact hprod_eq
  have hinf : Set.Infinite {α : ℝ |
      (cauchyZeroPoly x).eval α = (Polynomial.C h * cauchyZeroPoly y).eval α} := by
    have hinj : Function.Injective (fun q : {q : ℚ // 0 < q} ↦ (q.1 : ℝ)) :=
      fun a b hab ↦ Subtype.ext (Rat.cast_injective hab)
    have _ : Infinite {q : ℚ // 0 < q} :=
      Infinite.of_injective (fun k : ℕ ↦ ⟨(k : ℚ) + 1, by positivity⟩)
        (fun a b hab ↦ by
          have := congrArg (fun x : {q : ℚ // 0 < q} ↦ (x.1 : ℚ)) hab
          dsimp only at this
          exact_mod_cast add_right_cancel this)
    exact (Set.infinite_range_of_injective hinj).mono (by rintro _ ⟨q, rfl⟩; exact hpoly_rat q)
  have hpoly_real : cauchyZeroPoly x = Polynomial.C h * cauchyZeroPoly y :=
    Polynomial.eq_of_infinite_eval_eq _ _ hinf
  have hh_eq_one : h = 1 := by
    have hlc := congrArg Polynomial.leadingCoeff hpoly_real
    rw [(monic_cauchyZeroPoly x).leadingCoeff, Polynomial.leadingCoeff_mul,
      Polynomial.leadingCoeff_C, (monic_cauchyZeroPoly y).leadingCoeff, mul_one] at hlc
    exact hlc.symm
  rw [hh_eq_one, map_one, one_mul] at hpoly_real
  have hpoly_complex :
      (cauchyZeroPoly x).map (algebraMap ℝ ℂ) = (cauchyZeroPoly y).map (algebraMap ℝ ℂ) :=
    congrArg (Polynomial.map (algebraMap ℝ ℂ)) hpoly_real
  have hroots_2 :
      2 • ((Finset.univ : Finset (Fin n)).val.map fun i ↦ |x i|) =
        2 • ((Finset.univ : Finset (Fin n)).val.map fun i ↦ |y i|) := by
    rw [← cauchyZeroPoly_map_roots_im_abs x, ← cauchyZeroPoly_map_roots_im_abs y, hpoly_complex]
  have hroots :
      ((Finset.univ : Finset (Fin n)).val.map fun i ↦ |x i|) =
        ((Finset.univ : Finset (Fin n)).val.map fun i ↦ |y i|) :=
    nsmul_right_injective two_ne_zero hroots_2
  have hmset :
      (List.ofFn (fun i ↦ |x i|) : Multiset ℝ) = (List.ofFn (fun i ↦ |y i|) : Multiset ℝ) := by
    simpa [List.ofFn_eq_map] using hroots
  rw [absOrderStats_apply, absOrderStats_apply]
  exact orderStats_eq_iff_multiset_eq.mpr hmset

end Example41

/-! ### Example 4.2: Truncation Models with Unknown Support Threshold -/

section Example42

/-- Normalizing constant `c(θ) = (∫ x in Ioi θ, f x)⁻¹` for the lower-truncated density on
`(θ, ∞)`. -/
@[expose] noncomputable def truncConst (f : ℝ → ℝ) (θ : ℝ) : ℝ :=
  (∫ x in Set.Ioi θ, f x)⁻¹

/-- Definitional unfolding of `truncConst`. -/
theorem truncConst_def (f : ℝ → ℝ) (θ : ℝ) :
    truncConst f θ = (∫ x in Set.Ioi θ, f x)⁻¹ :=
  rfl

/-- Lower-truncated density `p_θ(x) = c(θ) f(x) 1_{(θ, ∞)}(x)`. -/
@[expose] noncomputable def truncDensity (f : ℝ → ℝ) (θ x : ℝ) : ℝ :=
  if θ < x then truncConst f θ * f x else 0

/-- Definitional unfolding of `truncDensity`. -/
theorem truncDensity_def (f : ℝ → ℝ) (θ : ℝ) :
    truncDensity f θ = fun x : ℝ ↦ if θ < x then truncConst f θ * f x else 0 :=
  rfl

/-- Evaluation of `truncDensity`. -/
@[simp, grind =]
theorem truncDensity_apply (f : ℝ → ℝ) (θ x : ℝ) :
    truncDensity f θ x = if θ < x then truncConst f θ * f x else 0 :=
  rfl

private lemma trunc_tail_pos {f : ℝ → ℝ} (_hf_meas : Measurable f) (hf_pos : ∀ x, 0 < f x)
    (hf_int : Integrable f volume) (θ : ℝ) : 0 < ∫ x in Set.Ioi θ, f x := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun x ↦ (hf_pos x).le)
    hf_int.integrableOn, Function.support_eq_univ (fun x ↦ (hf_pos x).ne'),
    Set.univ_inter, Real.volume_Ioi]
  exact ENNReal.zero_lt_top

private lemma truncConst_pos {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_pos : ∀ x, 0 < f x)
    (hf_int : Integrable f volume) (θ : ℝ) : 0 < truncConst f θ :=
  inv_pos.mpr (trunc_tail_pos hf_meas hf_pos hf_int θ)

private lemma truncDensity_nonneg {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_pos : ∀ x, 0 < f x)
    (hf_int : Integrable f volume) (θ x : ℝ) : 0 ≤ truncDensity f θ x := by
  rw [truncDensity_apply]; split_ifs
  · exact mul_nonneg (truncConst_pos hf_meas hf_pos hf_int θ).le (hf_pos x).le
  · exact le_rfl

private lemma measurable_truncDensity {f : ℝ → ℝ} (hf_meas : Measurable f) (θ : ℝ) :
    Measurable (truncDensity f θ) := by
  rw [truncDensity_def]
  exact Measurable.ite measurableSet_Ioi (measurable_const.mul hf_meas) measurable_const

private lemma isProbabilityMeasure_trunc1D {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_pos : ∀ x, 0 < f x) (hf_int : Integrable f volume) (θ : ℝ) :
    IsProbabilityMeasure
      (volume.withDensity (fun x ↦ ENNReal.ofReal (truncDensity f θ x))) := by
  have h_eq : truncDensity f θ = (Set.Ioi θ).indicator (fun x ↦ truncConst f θ * f x) := by
    ext x; simp [truncDensity_apply, Set.indicator_apply]
  have hint : Integrable (truncDensity f θ) volume := by
    rw [h_eq, integrable_indicator_iff measurableSet_Ioi]
    exact (hf_int.const_mul (truncConst f θ)).integrableOn
  have hint_one : ∫ x : ℝ, truncDensity f θ x = 1 := by
    rw [h_eq, integral_indicator measurableSet_Ioi, integral_const_mul, truncConst_def,
      inv_mul_cancel₀ (trunc_tail_pos hf_meas hf_pos hf_int θ).ne']
  rw [isProbabilityMeasure_iff, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall (truncDensity_nonneg hf_meas hf_pos hf_int θ)),
    hint_one, ENNReal.ofReal_one]

/-- The `(n + 1)`-fold i.i.d. lower-truncation statistical model on `Fin (n + 1) → ℝ`. -/
@[expose] noncomputable def truncSampleModel (f : ℝ → ℝ) (n : ℕ) :
    ℝ → Measure (Fin (n + 1) → ℝ) :=
  iidSampleLaw (n + 1) (fun θ ↦ volume.withDensity (fun x ↦ ENNReal.ofReal (truncDensity f θ x)))

/-- Definitional unfolding of `truncSampleModel`. -/
theorem truncSampleModel_def (f : ℝ → ℝ) (n : ℕ) :
    truncSampleModel f n =
      iidSampleLaw (n + 1)
        (fun θ ↦ volume.withDensity (fun x ↦ ENNReal.ofReal (truncDensity f θ x))) :=
  rfl

/-- Evaluation of `truncSampleModel`. -/
@[simp, grind =]
theorem truncSampleModel_apply (f : ℝ → ℝ) (n : ℕ) (θ : ℝ) :
    truncSampleModel f n θ =
      Measure.pi
        (fun _ : Fin (n + 1) ↦
          volume.withDensity (fun x ↦ ENNReal.ofReal (truncDensity f θ x))) :=
  rfl

/-- Joint Lebesgue density of `truncSampleModel f n θ`:
`x ↦ (truncConst f θ) ^ (n + 1) * (∏ i, f (x i)) * (if θ < minOrderStat n x then 1 else 0)`. -/
@[expose] noncomputable def truncProdDensity (f : ℝ → ℝ) (n : ℕ) (θ : ℝ)
    (x : Fin (n + 1) → ℝ) : ℝ :=
  (truncConst f θ) ^ (n + 1) * (∏ i : Fin (n + 1), f (x i)) *
    (if θ < minOrderStat n x then 1 else 0)

/-- Definitional unfolding of `truncProdDensity`. -/
theorem truncProdDensity_def (f : ℝ → ℝ) (n : ℕ) (θ : ℝ) :
    truncProdDensity f n θ = fun x : Fin (n + 1) → ℝ ↦
      (truncConst f θ) ^ (n + 1) * (∏ i : Fin (n + 1), f (x i)) *
        (if θ < minOrderStat n x then 1 else 0) :=
  rfl

/-- Evaluation of `truncProdDensity`. -/
@[simp, grind =]
theorem truncProdDensity_apply (f : ℝ → ℝ) (n : ℕ) (θ : ℝ) (x : Fin (n + 1) → ℝ) :
    truncProdDensity f n θ x =
      (truncConst f θ) ^ (n + 1) * (∏ i : Fin (n + 1), f (x i)) *
        (if θ < minOrderStat n x then 1 else 0) :=
  rfl

private lemma truncProdDensity_eq_prod (f : ℝ → ℝ) (n : ℕ) (θ : ℝ) (x : Fin (n + 1) → ℝ) :
    truncProdDensity f n θ x = ∏ i : Fin (n + 1), truncDensity f θ (x i) := by
  rw [truncProdDensity_apply]
  have hlt_iff : θ < minOrderStat n x ↔ ∀ i : Fin (n + 1), θ < x i :=
    ⟨fun h i ↦ h.trans_le (minOrderStat_le n x i), fun h ↦ h (Tuple.sort x 0)⟩
  by_cases hmin : θ < minOrderStat n x
  · have hfac : ∀ i : Fin (n + 1), truncDensity f θ (x i) = truncConst f θ * f (x i) :=
      fun i ↦ by simp [truncDensity_apply, hlt_iff.mp hmin i]
    simp_rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmin h), mul_one, hfac, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmin), mul_zero]
    rw [hlt_iff] at hmin; push Not at hmin
    obtain ⟨i₀, hi₀⟩ := hmin
    exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [truncDensity_apply, hi₀])).symm

private lemma isDensity_truncProdDensity {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_pos : ∀ x, 0 < f x) (hf_int : Integrable f volume) (n : ℕ) (θ : ℝ) :
    IsDensity (truncSampleModel f n θ) (volume : Measure (Fin (n + 1) → ℝ))
      (truncProdDensity f n θ) := by
  have _ := isProbabilityMeasure_trunc1D hf_meas hf_pos hf_int θ
  rw [truncSampleModel_apply,
    show truncProdDensity f n θ = fun x ↦ ∏ i : Fin (n + 1), truncDensity f θ (x i) from
      funext (truncProdDensity_eq_prod f n θ)]
  exact isDensity_pi_of_isDensity volume (n + 1) (measurable_truncDensity hf_meas θ)
    (truncDensity_nonneg hf_meas hf_pos hf_int θ)

/-- **Example 4.2 (`ex:4.2`)**: For an i.i.d. sample $X_1, \dots, X_{n+1}$ from the
lower-truncated density $p_\theta(x) = c(\theta) f(x) \mathbf{1}_{(\theta, \infty)}(x)$ with
$f > 0$ integrable, the sample minimum $X_{(1)} = \min_{1 \le i \le n+1} X_i$ is minimal
sufficient. -/
theorem isMinimalSufficientStat_minOrderStat_trunc {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_pos : ∀ x, 0 < f x) (hf_int : Integrable f volume) (n : ℕ) :
    IsMinimalSufficientStat (truncSampleModel f n) (minOrderStat n) := by
  have _ : ∀ θ : ℝ, IsProbabilityMeasure (truncSampleModel f n θ) := fun θ ↦ by
    have _ : ∀ ϑ : ℝ, IsProbabilityMeasure
        (volume.withDensity (fun x ↦ ENNReal.ofReal (truncDensity f ϑ x))) :=
      isProbabilityMeasure_trunc1D hf_meas hf_pos hf_int
    exact isProbabilityMeasure_iidSampleLaw (n + 1) _ θ
  let g : ℝ → ℝ → ℝ := fun θ t ↦ (truncConst f θ) ^ (n + 1) * (if θ < t then 1 else 0)
  have hg_meas : ∀ θ : ℝ, Measurable (g θ) := fun θ ↦
    measurable_const.mul (Measurable.ite measurableSet_Ioi measurable_const measurable_const)
  have hg_nn : ∀ θ t : ℝ, 0 ≤ g θ t := fun θ t ↦ by
    dsimp only [g]
    refine mul_nonneg (pow_nonneg (truncConst_pos hf_meas hf_pos hf_int θ).le _) ?_
    split_ifs <;> norm_num
  let h : (Fin (n + 1) → ℝ) → ℝ := fun x ↦ ∏ i : Fin (n + 1), f (x i)
  have hh_meas : Measurable h :=
    Finset.measurable_prod Finset.univ fun i _ ↦ hf_meas.comp (measurable_pi_apply i)
  have hh_nn : ∀ x : Fin (n + 1) → ℝ, 0 ≤ h x := fun x ↦
    Finset.prod_nonneg fun i _ ↦ (hf_pos (x i)).le
  have hT_suff : IsSufficientStat (truncSampleModel f n) (minOrderStat n) := by
    refine isSufficientStat_of_factorization (truncSampleModel f n)
      (volume : Measure (Fin (n + 1) → ℝ)) ⟨0⟩ (measurable_minOrderStat n)
      (isDensity_truncProdDensity hf_meas hf_pos hf_int n) hg_meas hg_nn hh_meas hh_nn ?_
    intro θ x; rw [truncProdDensity_apply]; dsimp only [g, h]; ring
  let Θ₀ : Set ℝ := Set.range ((↑) : ℚ → ℝ)
  have hΘ₀_ne : Θ₀.Nonempty := ⟨(0 : ℚ), Set.mem_range_self 0⟩
  have hΘ₀_cnt : Θ₀.Countable := Set.countable_range _
  refine meth_3_1 (truncSampleModel f n) (volume : Measure (Fin (n + 1) → ℝ))
    hT_suff (isDensity_truncProdDensity hf_meas hf_pos hf_int n) hΘ₀_ne hΘ₀_cnt ?_
  rintro x y ⟨hxy, hhxy_pos, heq⟩
  by_contra hne
  have h_imp : ∀ a b : Fin (n + 1) → ℝ, ∀ c : ℝ, 0 < c →
      (∀ θ ∈ Θ₀, truncProdDensity f n θ b = truncProdDensity f n θ a * c) →
      minOrderStat n a < minOrderStat n b → False := by
    intro a b c _ hc_eq hlt
    obtain ⟨q, hqa, hqb⟩ := exists_rat_btwn hlt
    have hq := hc_eq (q : ℝ) (Set.mem_range_self q)
    rw [truncProdDensity_apply, truncProdDensity_apply] at hq
    have ha_ge : ¬ ((q : ℝ) < minOrderStat n a) := not_lt.mpr hqa.le
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ha_ge), mul_zero, zero_mul,
      ite_eq_left_iff.mpr (fun h ↦ absurd hqb h), mul_one] at hq
    have hpos : 0 < truncConst f (q : ℝ) ^ (n + 1) * ∏ i : Fin (n + 1), f (b i) :=
      mul_pos (pow_pos (truncConst_pos hf_meas hf_pos hf_int (q : ℝ)) _)
        (Finset.prod_pos fun i _ ↦ hf_pos (b i))
    linarith
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact h_imp x y hxy hhxy_pos heq hlt
  · exact h_imp y x hxy⁻¹ (inv_pos.mpr hhxy_pos)
      (fun θ hθ ↦ by rw [heq θ hθ, mul_inv_cancel_right₀ hhxy_pos.ne']) hgt

end Example42

/-! ### Example 4.3: Shifted Half-Normal Location Model -/

section Example43

/-- Shifted half-normal density
`p_θ(x) = √(2 / π) exp(-(x - θ)^2 / 2) 1_{[θ, ∞)}(x)`. -/
@[expose] noncomputable def halfNormalDensity (θ x : ℝ) : ℝ :=
  if θ ≤ x then Real.sqrt (2 / Real.pi) * Real.exp (-((x - θ) ^ 2 / 2)) else 0

/-- Definitional unfolding of `halfNormalDensity`. -/
theorem halfNormalDensity_def (θ : ℝ) :
    halfNormalDensity θ =
      fun x : ℝ ↦ if θ ≤ x then Real.sqrt (2 / Real.pi) * Real.exp (-((x - θ) ^ 2 / 2)) else 0 :=
  rfl

/-- Evaluation of `halfNormalDensity`. -/
@[simp, grind =]
theorem halfNormalDensity_apply (θ x : ℝ) :
    halfNormalDensity θ x =
      if θ ≤ x then Real.sqrt (2 / Real.pi) * Real.exp (-((x - θ) ^ 2 / 2)) else 0 :=
  rfl

private lemma halfNormalDensity_nonneg (θ x : ℝ) : 0 ≤ halfNormalDensity θ x := by
  rw [halfNormalDensity_apply]; split_ifs
  · exact mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le
  · exact le_rfl

private lemma measurable_halfNormalDensity (θ : ℝ) : Measurable (halfNormalDensity θ) := by
  rw [halfNormalDensity_def]
  exact Measurable.ite measurableSet_Ici (by fun_prop) measurable_const

private lemma isProbabilityMeasure_halfNormal1D (θ : ℝ) :
    IsProbabilityMeasure
      (volume.withDensity (fun x ↦ ENNReal.ofReal (halfNormalDensity θ x))) := by
  let g : ℝ → ℝ := fun t ↦ Real.sqrt (2 / Real.pi) * Real.exp (-(1 / 2 : ℝ) * t ^ 2)
  have hg_int : Integrable g volume :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
  have h_eq : halfNormalDensity θ = (Set.Ici θ).indicator (fun x ↦ g (x - θ)) := by
    ext x; rw [halfNormalDensity_apply, Set.indicator_apply]
    by_cases hx : θ ≤ x
    · have hx' : x ∈ Set.Ici θ := hx
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx h), ite_eq_left_iff.mpr (fun h ↦ absurd hx' h)]
      dsimp only [g]; congr 2; ring
    · have hx' : x ∉ Set.Ici θ := hx
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx), ite_eq_right_iff.mpr (fun h ↦ absurd h hx')]
  have hint : Integrable (halfNormalDensity θ) volume := by
    rw [h_eq, integrable_indicator_iff measurableSet_Ici]
    exact (hg_int.comp_sub_right θ).integrableOn
  have hint_one : ∫ x : ℝ, halfNormalDensity θ x = 1 := by
    have h_ind : (fun x : ℝ ↦ (Set.Ici θ).indicator (fun y ↦ g (y - θ)) x) =
        fun x ↦ (Set.Ici (0 : ℝ)).indicator g (x - θ) := by
      ext x; simp only [Set.indicator_apply, Set.mem_Ici, sub_nonneg]
    rw [h_eq, h_ind, integral_sub_right_eq_self (fun t ↦ (Set.Ici (0 : ℝ)).indicator g t) θ,
      integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
    dsimp only [g]
    rw [integral_const_mul, integral_gaussian_Ioi (1 / 2 : ℝ),
      show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring]
    have hpi : 0 < Real.pi := Real.pi_pos
    have hsq : Real.sqrt (2 / Real.pi) * Real.sqrt (2 * Real.pi) = 2 := by
      rw [← Real.sqrt_mul (by positivity), show (2 / Real.pi) * (2 * Real.pi) = 2 ^ 2 by field_simp,
        Real.sqrt_sq (by norm_num)]
    linarith
  rw [isProbabilityMeasure_iff, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall (halfNormalDensity_nonneg θ)),
    hint_one, ENNReal.ofReal_one]

/-- The `(n + 1)`-fold i.i.d. shifted half-normal statistical model on `Fin (n + 1) → ℝ`. -/
@[expose] noncomputable def halfNormalSampleModel (n : ℕ) : ℝ → Measure (Fin (n + 1) → ℝ) :=
  iidSampleLaw (n + 1)
    (fun θ ↦ volume.withDensity (fun x ↦ ENNReal.ofReal (halfNormalDensity θ x)))

/-- Definitional unfolding of `halfNormalSampleModel`. -/
theorem halfNormalSampleModel_def (n : ℕ) :
    halfNormalSampleModel n =
      iidSampleLaw (n + 1)
        (fun θ ↦ volume.withDensity (fun x ↦ ENNReal.ofReal (halfNormalDensity θ x))) :=
  rfl

/-- Evaluation of `halfNormalSampleModel`. -/
@[simp, grind =]
theorem halfNormalSampleModel_apply (n : ℕ) (θ : ℝ) :
    halfNormalSampleModel n θ =
      Measure.pi
        (fun _ : Fin (n + 1) ↦
          volume.withDensity (fun x ↦ ENNReal.ofReal (halfNormalDensity θ x))) :=
  rfl

/-- Joint Lebesgue density of `halfNormalSampleModel n θ`:
`(2 / π) ^ ((n + 1 : ℝ) / 2) * exp ((n + 1) * θ * x̄ - (n + 1) * θ^2 / 2) *
exp (- (∑ i, x i ^ 2) / 2) * 1_{[θ, ∞)}(x_{(1)})`. -/
@[expose] noncomputable def halfNormalProdDensity (n : ℕ) (θ : ℝ) (x : Fin (n + 1) → ℝ) : ℝ :=
  (2 / Real.pi) ^ (((n + 1 : ℕ) : ℝ) / 2) *
    Real.exp (((n + 1 : ℕ) : ℝ) * θ * ((∑ i, x i) / ((n + 1 : ℕ) : ℝ)) -
      ((n + 1 : ℕ) : ℝ) * θ ^ 2 / 2) *
    Real.exp (-(∑ i : Fin (n + 1), x i ^ 2) / 2) *
    (if θ ≤ minOrderStat n x then 1 else 0)

/-- Definitional unfolding of `halfNormalProdDensity`. -/
theorem halfNormalProdDensity_def (n : ℕ) (θ : ℝ) :
    halfNormalProdDensity n θ = fun x : Fin (n + 1) → ℝ ↦
      (2 / Real.pi) ^ (((n + 1 : ℕ) : ℝ) / 2) *
        Real.exp (((n + 1 : ℕ) : ℝ) * θ * ((∑ i, x i) / ((n + 1 : ℕ) : ℝ)) -
          ((n + 1 : ℕ) : ℝ) * θ ^ 2 / 2) *
        Real.exp (-(∑ i : Fin (n + 1), x i ^ 2) / 2) *
        (if θ ≤ minOrderStat n x then 1 else 0) :=
  rfl

/-- Evaluation of `halfNormalProdDensity`. -/
@[simp, grind =]
theorem halfNormalProdDensity_apply (n : ℕ) (θ : ℝ) (x : Fin (n + 1) → ℝ) :
    halfNormalProdDensity n θ x =
      (2 / Real.pi) ^ (((n + 1 : ℕ) : ℝ) / 2) *
        Real.exp (((n + 1 : ℕ) : ℝ) * θ * ((∑ i, x i) / ((n + 1 : ℕ) : ℝ)) -
          ((n + 1 : ℕ) : ℝ) * θ ^ 2 / 2) *
        Real.exp (-(∑ i : Fin (n + 1), x i ^ 2) / 2) *
        (if θ ≤ minOrderStat n x then 1 else 0) :=
  rfl

private lemma halfNormalProdDensity_eq_prod (n : ℕ) (θ : ℝ) (x : Fin (n + 1) → ℝ) :
    halfNormalProdDensity n θ x = ∏ i : Fin (n + 1), halfNormalDensity θ (x i) := by
  rw [halfNormalProdDensity_apply]
  have hle_iff : θ ≤ minOrderStat n x ↔ ∀ i : Fin (n + 1), θ ≤ x i := le_minOrderStat_iff
  by_cases hmin : θ ≤ minOrderStat n x
  · have hfac : ∀ i : Fin (n + 1),
        halfNormalDensity θ (x i) = Real.sqrt (2 / Real.pi) * Real.exp (-((x i - θ) ^ 2 / 2)) :=
      fun i ↦ by simp [halfNormalDensity_apply, hle_iff.mp hmin i]
    have hprod : ∏ i : Fin (n + 1), halfNormalDensity θ (x i) =
        (Real.sqrt (2 / Real.pi)) ^ (n + 1) *
          Real.exp (∑ i : Fin (n + 1), -((x i - θ) ^ 2 / 2)) := by
      simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, Real.exp_sum]
    have hrpow : (Real.sqrt (2 / Real.pi)) ^ (n + 1) = (2 / Real.pi) ^ (((n + 1 : ℕ) : ℝ) / 2) := by
      have hpi : 0 < Real.pi := Real.pi_pos
      rw [show ((n + 1 : ℕ) : ℝ) / 2 = (1 / 2 : ℝ) * ((n + 1 : ℕ) : ℝ) by ring,
        Real.rpow_mul (by positivity), ← Real.sqrt_eq_rpow, Real.rpow_natCast]
    have hsum : (∑ i : Fin (n + 1), -((x i - θ) ^ 2 / 2)) =
        (((n + 1 : ℕ) : ℝ) * θ * ((∑ i, x i) / ((n + 1 : ℕ) : ℝ)) -
          ((n + 1 : ℕ) : ℝ) * θ ^ 2 / 2) + (-(∑ i : Fin (n + 1), x i ^ 2) / 2) := by
      have hterm : ∀ i : Fin (n + 1),
          -((x i - θ) ^ 2 / 2) = -(x i ^ 2 / 2) + (θ * x i - θ ^ 2 / 2) := fun i ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
        ← Finset.sum_div, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      rw [show ((n + 1 : ℕ) : ℝ) * θ * ((∑ i, x i) / ((n + 1 : ℕ) : ℝ)) = θ * ∑ i, x i by
        field_simp]
      ring
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmin h), mul_one, hprod, hrpow, hsum, Real.exp_add]
    ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmin), mul_zero]
    rw [hle_iff] at hmin; push Not at hmin
    obtain ⟨i₀, hi₀⟩ := hmin
    exact (Finset.prod_eq_zero (Finset.mem_univ i₀)
      (by simp [halfNormalDensity_apply, not_le.mpr hi₀])).symm

private lemma isDensity_halfNormalProdDensity (n : ℕ) (θ : ℝ) :
    IsDensity (halfNormalSampleModel n θ) (volume : Measure (Fin (n + 1) → ℝ))
      (halfNormalProdDensity n θ) := by
  have _ := isProbabilityMeasure_halfNormal1D θ
  rw [halfNormalSampleModel_apply,
    show halfNormalProdDensity n θ = fun x ↦ ∏ i : Fin (n + 1), halfNormalDensity θ (x i) from
      funext (halfNormalProdDensity_eq_prod n θ)]
  exact isDensity_pi_of_isDensity volume (n + 1) (measurable_halfNormalDensity θ)
    (halfNormalDensity_nonneg θ)

/-- The statistic `(X̄, X_{(1)})` on `Fin (n + 1) → ℝ`. -/
@[expose] noncomputable def halfNormalStat (n : ℕ) (x : Fin (n + 1) → ℝ) : ℝ × ℝ :=
  ((∑ i, x i) / ((n + 1 : ℕ) : ℝ), minOrderStat n x)

/-- Definitional unfolding of `halfNormalStat`. -/
theorem halfNormalStat_def (n : ℕ) :
    halfNormalStat n = fun x : Fin (n + 1) → ℝ ↦
      ((∑ i, x i) / ((n + 1 : ℕ) : ℝ), minOrderStat n x) :=
  rfl

/-- Evaluation of `halfNormalStat`. -/
@[simp, grind =]
theorem halfNormalStat_apply (n : ℕ) (x : Fin (n + 1) → ℝ) :
    halfNormalStat n x = ((∑ i, x i) / ((n + 1 : ℕ) : ℝ), minOrderStat n x) :=
  rfl

private lemma measurable_halfNormalStat (n : ℕ) : Measurable (halfNormalStat n) :=
  ((Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i).div_const _).prodMk
    (measurable_minOrderStat n)

/-- **Example 4.3 (`ex:4.3`)**: For an i.i.d. sample $X_1, \dots, X_{n+1}$ from the shifted
half-normal density
$p_\theta(x) = \sqrt{2/\pi} \exp(-(x-\theta)^2/2) \mathbf{1}_{[\theta,\infty)}(x)$,
the statistic $(\overline{X}, X_{(1)})$ is minimal sufficient. -/
theorem isMinimalSufficientStat_halfNormalStat (n : ℕ) :
    IsMinimalSufficientStat (halfNormalSampleModel n) (halfNormalStat n) := by
  have _ : ∀ θ : ℝ, IsProbabilityMeasure (halfNormalSampleModel n θ) := fun θ ↦ by
    have _ : ∀ ϑ : ℝ, IsProbabilityMeasure
        (volume.withDensity (fun x ↦ ENNReal.ofReal (halfNormalDensity ϑ x))) :=
      isProbabilityMeasure_halfNormal1D
    exact isProbabilityMeasure_iidSampleLaw (n + 1) _ θ
  let N : ℝ := ((n + 1 : ℕ) : ℝ)
  let g : ℝ → ℝ × ℝ → ℝ := fun θ t ↦
    (2 / Real.pi) ^ (N / 2) * Real.exp (N * θ * t.1 - N * θ ^ 2 / 2) *
      (if θ ≤ t.2 then 1 else 0)
  have hg_meas : ∀ θ : ℝ, Measurable (g θ) := fun θ ↦
    (measurable_const.mul ((measurable_const.mul measurable_fst).sub measurable_const).exp).mul
      (Measurable.ite ((measurableSet_Ici : MeasurableSet (Set.Ici θ)).preimage measurable_snd)
        measurable_const measurable_const)
  have hg_nn : ∀ (θ : ℝ) (t : ℝ × ℝ), 0 ≤ g θ t := fun θ t ↦ by
    dsimp only [g]; have hpi : 0 < Real.pi := Real.pi_pos
    refine mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le) ?_
    split_ifs <;> norm_num
  let h : (Fin (n + 1) → ℝ) → ℝ := fun x ↦ Real.exp (-(∑ i : Fin (n + 1), x i ^ 2) / 2)
  have hh_meas : Measurable h :=
    (((Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_pi_apply i).pow_const 2).neg).div_const 2).exp
  have hh_nn : ∀ x : Fin (n + 1) → ℝ, 0 ≤ h x := fun _ ↦ (Real.exp_pos _).le
  have hT_suff : IsSufficientStat (halfNormalSampleModel n) (halfNormalStat n) := by
    refine isSufficientStat_of_factorization (halfNormalSampleModel n)
      (volume : Measure (Fin (n + 1) → ℝ)) ⟨0⟩ (measurable_halfNormalStat n)
      (isDensity_halfNormalProdDensity n) hg_meas hg_nn hh_meas hh_nn ?_
    intro θ x
    rw [halfNormalProdDensity_apply]; dsimp only [g, h, N]; rw [halfNormalStat_apply]; ring
  let Θ₀ : Set ℝ := Set.range ((↑) : ℚ → ℝ)
  have hΘ₀_ne : Θ₀.Nonempty := ⟨(0 : ℚ), Set.mem_range_self 0⟩
  have hΘ₀_cnt : Θ₀.Countable := Set.countable_range _
  refine meth_3_1 (halfNormalSampleModel n) (volume : Measure (Fin (n + 1) → ℝ))
    hT_suff (isDensity_halfNormalProdDensity n) hΘ₀_ne hΘ₀_cnt ?_
  rintro x y ⟨hxy, hhxy_pos, heq⟩
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpref_pos : 0 < (2 / Real.pi) ^ (N / 2) := by positivity
  have hmin_eq : minOrderStat n x = minOrderStat n y := by
    by_contra hne
    have h_imp : ∀ a b : Fin (n + 1) → ℝ, ∀ c : ℝ, 0 < c →
        (∀ θ ∈ Θ₀, halfNormalProdDensity n θ b = halfNormalProdDensity n θ a * c) →
        minOrderStat n a < minOrderStat n b → False := by
      intro a b c _ hc_eq hlt
      obtain ⟨q, hqa, hqb⟩ := exists_rat_btwn hlt
      have hq := hc_eq (q : ℝ) (Set.mem_range_self q)
      rw [halfNormalProdDensity_apply, halfNormalProdDensity_apply] at hq
      have ha_ge : ¬ ((q : ℝ) ≤ minOrderStat n a) := not_le.mpr hqa
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ha_ge), mul_zero, zero_mul,
        ite_eq_left_iff.mpr (fun h ↦ absurd hqb.le h), mul_one] at hq
      have hpos : 0 < (2 / Real.pi) ^ (N / 2) *
          Real.exp (N * (q : ℝ) * ((∑ i, b i) / N) - N * (q : ℝ) ^ 2 / 2) *
          Real.exp (-(∑ i : Fin (n + 1), b i ^ 2) / 2) :=
        mul_pos (mul_pos hpref_pos (Real.exp_pos _)) (Real.exp_pos _)
      linarith
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h_imp x y hxy hhxy_pos heq hlt
    · exact h_imp y x hxy⁻¹ (inv_pos.mpr hhxy_pos)
        (fun θ hθ ↦ by rw [heq θ hθ, mul_inv_cancel_right₀ hhxy_pos.ne']) hgt
  let Sx : ℝ := (∑ i, x i) / N
  let Sy : ℝ := (∑ i, y i) / N
  have hexp_eq : ∀ q : ℚ, (q : ℝ) ≤ minOrderStat n x →
      Real.exp (N * (q : ℝ) * (Sy - Sx)) =
        Real.exp (-(∑ i : Fin (n + 1), x i ^ 2) / 2) * hxy *
          Real.exp ((∑ i : Fin (n + 1), y i ^ 2) / 2) := by
    intro q hq
    have hq_dens := heq (q : ℝ) (Set.mem_range_self q)
    rw [halfNormalProdDensity_apply, halfNormalProdDensity_apply, ← hmin_eq,
      ite_eq_left_iff.mpr (fun h ↦ absurd hq h), mul_one, mul_one] at hq_dens
    change (2 / Real.pi) ^ (N / 2) *
        Real.exp (N * (q : ℝ) * Sy - N * (q : ℝ) ^ 2 / 2) *
        Real.exp (-(∑ i : Fin (n + 1), y i ^ 2) / 2) =
      (2 / Real.pi) ^ (N / 2) *
        Real.exp (N * (q : ℝ) * Sx - N * (q : ℝ) ^ 2 / 2) *
        Real.exp (-(∑ i : Fin (n + 1), x i ^ 2) / 2) * hxy at hq_dens
    have hq2 : Real.exp (N * (q : ℝ) * Sy - N * (q : ℝ) ^ 2 / 2) *
        Real.exp (-(∑ i : Fin (n + 1), y i ^ 2) / 2) =
      Real.exp (N * (q : ℝ) * Sx - N * (q : ℝ) ^ 2 / 2) *
        Real.exp (-(∑ i : Fin (n + 1), x i ^ 2) / 2) * hxy := by
      apply mul_left_cancel₀ hpref_pos.ne'; linarith
    have hcy : Real.exp (N * (q : ℝ) * Sy - N * (q : ℝ) ^ 2 / 2) =
        Real.exp (N * (q : ℝ) * Sy) * Real.exp (-(N * (q : ℝ) ^ 2 / 2)) := by
      rw [← Real.exp_add, sub_eq_add_neg]
    have hcx : Real.exp (N * (q : ℝ) * Sx - N * (q : ℝ) ^ 2 / 2) =
        Real.exp (N * (q : ℝ) * Sx) * Real.exp (-(N * (q : ℝ) ^ 2 / 2)) := by
      rw [← Real.exp_add, sub_eq_add_neg]
    rw [hcy, hcx] at hq2
    have hq3 : Real.exp (N * (q : ℝ) * Sy) * Real.exp (-(∑ i : Fin (n + 1), y i ^ 2) / 2) =
        Real.exp (N * (q : ℝ) * Sx) * Real.exp (-(∑ i : Fin (n + 1), x i ^ 2) / 2) * hxy := by
      apply mul_right_cancel₀ (Real.exp_pos (-(N * (q : ℝ) ^ 2 / 2))).ne'
      linear_combination hq2
    have hexp_lhs : Real.exp (N * (q : ℝ) * (Sy - Sx)) =
        Real.exp (N * (q : ℝ) * Sy) * (Real.exp (N * (q : ℝ) * Sx))⁻¹ := by
      rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
    have hexp_y2 : (Real.exp (-(∑ i : Fin (n + 1), y i ^ 2) / 2))⁻¹ =
        Real.exp ((∑ i : Fin (n + 1), y i ^ 2) / 2) := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [hexp_lhs, ← hexp_y2]
    have hy2_ne : Real.exp (-(∑ i : Fin (n + 1), y i ^ 2) / 2) ≠ 0 := (Real.exp_pos _).ne'
    have hx_ne : Real.exp (N * (q : ℝ) * Sx) ≠ 0 := (Real.exp_pos _).ne'
    have hmul := congrArg (fun r ↦ (Real.exp (N * (q : ℝ) * Sx))⁻¹ * r *
        (Real.exp (-(∑ i : Fin (n + 1), y i ^ 2) / 2))⁻¹) hq3
    calc
      Real.exp (N * (q : ℝ) * Sy) * (Real.exp (N * (q : ℝ) * Sx))⁻¹
        = (Real.exp (N * (q : ℝ) * Sx))⁻¹ *
            (Real.exp (N * (q : ℝ) * Sy) * Real.exp (-(∑ i : Fin (n + 1), y i ^ 2) / 2)) *
            (Real.exp (-(∑ i : Fin (n + 1), y i ^ 2) / 2))⁻¹ := by
          rw [mul_assoc _ _ (Real.exp _)⁻¹, mul_assoc (Real.exp (N * (q : ℝ) * Sy)),
            mul_inv_cancel₀ hy2_ne, mul_one, mul_comm]
      _ = _ := hmul.trans (by
          rw [mul_assoc (Real.exp (N * (q : ℝ) * Sx)) _ hxy,
            ← mul_assoc _ (Real.exp (N * (q : ℝ) * Sx)), inv_mul_cancel₀ hx_ne, one_mul, mul_assoc])
  obtain ⟨q₁, hq₁⟩ := exists_rat_lt (minOrderStat n x)
  have hq₂ : ((q₁ - 1 : ℚ) : ℝ) ≤ minOrderStat n x := by push_cast; linarith
  have hlin := Real.exp_injective ((hexp_eq q₁ hq₁.le).trans (hexp_eq (q₁ - 1) hq₂).symm)
  push_cast at hlin
  have hn_ne : N ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hmul : N * (Sy - Sx) = 0 := by linarith
  have hdiff : Sy = Sx := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hn_ne)
  rw [halfNormalStat_apply, halfNormalStat_apply]
  exact Prod.ext hdiff.symm hmin_eq

end Example43

/-! ### Example 4.4: Triangular Simplex on the Positive Quadrant -/

section Example44

/-- The positive quadrant `(0, ∞)^2 ⊆ ℝ × ℝ`. -/
abbrev PosQuadrant : Type :=
  {p : ℝ × ℝ // 0 < p.1 ∧ 0 < p.2}

/-- Restricted 2D Lebesgue measure on `PosQuadrant` obtained by pulling back `volume` along
`Subtype.val`. -/
@[expose] noncomputable def posQuadrantMeasure : Measure PosQuadrant :=
  (volume : Measure (ℝ × ℝ)).comap Subtype.val

private lemma isOpen_posQuadrant : IsOpen {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} :=
  (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const continuous_snd)

private lemma measurableSet_posQuadrant : MeasurableSet {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} :=
  isOpen_posQuadrant.measurableSet

private lemma sigmaFinite_posQuadrantMeasure : SigmaFinite posQuadrantMeasure := by
  let S : ℕ → Set PosQuadrant := fun n ↦
    (Subtype.val : PosQuadrant → ℝ × ℝ) ⁻¹' (Set.Ioc (0 : ℝ) n ×ˢ Set.Ioc (0 : ℝ) n)
  have hcov : ⋃ n : ℕ, S n = Set.univ := by
    ext ⟨⟨x, y⟩, hx, hy⟩
    simp only [S, Set.mem_iUnion, Set.mem_preimage, Set.mem_prod, Set.mem_Ioc, Set.mem_univ,
      iff_true]
    obtain ⟨nx, hnx⟩ := exists_nat_gt x
    obtain ⟨ny, hny⟩ := exists_nat_gt y
    exact ⟨max nx ny, ⟨hx, hnx.le.trans (Nat.cast_le.mpr (le_max_left _ _))⟩,
      ⟨hy, hny.le.trans (Nat.cast_le.mpr (le_max_right _ _))⟩⟩
  refine Measure.sigmaFinite_of_countable (S := Set.range S) (Set.countable_range _) ?_ ?_
  · rintro s ⟨n, rfl⟩
    have hcomap : posQuadrantMeasure (S n) =
        (volume : Measure (ℝ × ℝ)) ((Subtype.val : PosQuadrant → ℝ × ℝ) '' (S n)) :=
      comap_subtype_coe_apply measurableSet_posQuadrant (volume : Measure (ℝ × ℝ)) _
    rw [hcomap]
    refine lt_of_le_of_lt (measure_mono (Set.image_preimage_subset _ _)) ?_
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, sub_zero]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  · rw [Set.sUnion_range, hcov]

private lemma standardBorelSpace_posQuadrant : StandardBorelSpace PosQuadrant :=
  measurableSet_posQuadrant.standardBorel

/-- Uniform density on the open triangle `{(x, y) ∈ (0, ∞)^2 | x + y < θ}` for `θ > 0`. -/
@[expose] noncomputable def simplexPairDensity (θ : Set.Ioi (0 : ℝ)) (p : PosQuadrant) : ℝ :=
  if p.1.1 + p.1.2 < θ.1 then 2 / (θ.1 ^ 2) else 0

/-- Definitional unfolding of `simplexPairDensity`. -/
theorem simplexPairDensity_def (θ : Set.Ioi (0 : ℝ)) :
    simplexPairDensity θ =
      fun p : PosQuadrant ↦ if p.1.1 + p.1.2 < θ.1 then 2 / (θ.1 ^ 2) else 0 :=
  rfl

/-- Evaluation of `simplexPairDensity`. -/
@[simp, grind =]
theorem simplexPairDensity_apply (θ : Set.Ioi (0 : ℝ)) (p : PosQuadrant) :
    simplexPairDensity θ p = if p.1.1 + p.1.2 < θ.1 then 2 / (θ.1 ^ 2) else 0 :=
  rfl

private lemma simplexPairDensity_nonneg (θ : Set.Ioi (0 : ℝ)) (p : PosQuadrant) :
    0 ≤ simplexPairDensity θ p := by
  rw [simplexPairDensity_apply]; split_ifs
  · exact div_nonneg zero_le_two (sq_nonneg θ.1)
  · exact le_rfl

private lemma measurable_simplexPairDensity (θ : Set.Ioi (0 : ℝ)) :
    Measurable (simplexPairDensity θ) := by
  rw [simplexPairDensity_def]
  have hmeas : Measurable (fun p : PosQuadrant ↦ p.1.1 + p.1.2) :=
    (measurable_fst.comp measurable_subtype_coe).add (measurable_snd.comp measurable_subtype_coe)
  exact Measurable.ite (measurableSet_lt hmeas measurable_const) measurable_const measurable_const

private lemma isProbabilityMeasure_simplex1D (θ : Set.Ioi (0 : ℝ)) :
    IsProbabilityMeasure
      (posQuadrantMeasure.withDensity (fun p ↦ ENNReal.ofReal (simplexPairDensity θ p))) := by
  let T : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 < q.1 ∧ q.1 < θ.1 ∧ 0 < q.2 ∧ q.2 < θ.1 - q.1}
  have hT_meas : MeasurableSet T :=
    (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_fst measurable_const).inter
        ((measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_lt measurable_snd (measurable_const.sub measurable_fst))))
  have hT_sub : T ⊆ {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} := fun q hq ↦ ⟨hq.1, hq.2.2.1⟩
  have hT_eq : T = regionBetween (fun _ : ℝ ↦ (0 : ℝ)) (fun x : ℝ ↦ θ.1 - x) (Set.Ioo 0 θ.1) := by
    ext ⟨x, y⟩; simp only [T, regionBetween, Set.mem_ofPred_eq, Set.mem_Ioo]; tauto
  have hvol_T : (volume : Measure (ℝ × ℝ)) T = ENNReal.ofReal (θ.1 ^ 2 / 2) := by
    have h1_int : IntegrableOn (fun x : ℝ ↦ θ.1 - x) (Set.Ioo 0 θ.1) volume :=
      (continuous_const.sub continuous_id).continuousOn.integrableOn_Icc.mono_set
        Set.Ioo_subset_Icc_self
    rw [hT_eq, Measure.volume_eq_prod, volume_regionBetween_eq_integral integrableOn_zero h1_int
      measurableSet_Ioo (fun x hx ↦ by linarith [hx.2])]
    congr 1; simp only [Pi.sub_apply, sub_zero]
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le θ.2.le,
      intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, integral_id]
    ring
  have hpre : {p : PosQuadrant | p.1.1 + p.1.2 < θ.1} = Subtype.val ⁻¹' T := by
    ext ⟨⟨x, y⟩, hx, hy⟩
    change x + y < θ.1 ↔ 0 < x ∧ x < θ.1 ∧ 0 < y ∧ y < θ.1 - x
    exact ⟨fun hsum ↦ ⟨hx, by linarith, hy, by linarith⟩, fun hq ↦ by linarith [hq.2.2.2]⟩
  have hdens_ind : (fun p : PosQuadrant ↦ ENNReal.ofReal (simplexPairDensity θ p)) =
      {p : PosQuadrant | p.1.1 + p.1.2 < θ.1}.indicator (fun _ ↦ ENNReal.ofReal (2 / θ.1 ^ 2)) := by
    ext p; rw [simplexPairDensity_apply, Set.indicator_apply]
    by_cases hsum : p.1.1 + p.1.2 < θ.1
    · have hmem : p ∈ {p : PosQuadrant | p.1.1 + p.1.2 < θ.1} := hsum
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hsum h), ite_eq_left_iff.mpr (fun h ↦ absurd hmem h)]
    · have hmem : p ∉ {p : PosQuadrant | p.1.1 + p.1.2 < θ.1} := hsum
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hsum),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hmem), ENNReal.ofReal_zero]
  have hmeas_S : MeasurableSet {p : PosQuadrant | p.1.1 + p.1.2 < θ.1} := by
    rw [hpre]; exact measurable_subtype_coe hT_meas
  have hmeas_val : posQuadrantMeasure {p : PosQuadrant | p.1.1 + p.1.2 < θ.1} =
      ENNReal.ofReal (θ.1 ^ 2 / 2) := by
    rw [hpre]
    have hcomap : posQuadrantMeasure (Subtype.val ⁻¹' T) =
        (volume : Measure (ℝ × ℝ)) ((Subtype.val : PosQuadrant → ℝ × ℝ) '' (Subtype.val ⁻¹' T)) :=
      comap_subtype_coe_apply measurableSet_posQuadrant (volume : Measure (ℝ × ℝ)) _
    rw [hcomap, Set.image_preimage_eq_iff.mpr (by simpa [Subtype.range_coe] using hT_sub), hvol_T]
  rw [isProbabilityMeasure_iff, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    hdens_ind, lintegral_indicator_const hmeas_S, hmeas_val, ← ENNReal.ofReal_mul (by positivity)]
  have hθ_ne : θ.1 ≠ 0 := θ.2.ne'
  rw [show (2 / θ.1 ^ 2) * (θ.1 ^ 2 / 2) = 1 by field_simp, ENNReal.ofReal_one]

/-- The `(n + 1)`-fold i.i.d. simplex statistical model on `Fin (n + 1) → PosQuadrant`. -/
@[expose] noncomputable def simplexSampleModel (n : ℕ) :
    Set.Ioi (0 : ℝ) → Measure (Fin (n + 1) → PosQuadrant) :=
  iidSampleLaw (n + 1)
    (fun θ ↦ posQuadrantMeasure.withDensity (fun p ↦ ENNReal.ofReal (simplexPairDensity θ p)))

/-- Definitional unfolding of `simplexSampleModel`. -/
theorem simplexSampleModel_def (n : ℕ) :
    simplexSampleModel n =
      iidSampleLaw (n + 1)
        (fun θ ↦ posQuadrantMeasure.withDensity
          (fun p ↦ ENNReal.ofReal (simplexPairDensity θ p))) :=
  rfl

/-- Evaluation of `simplexSampleModel`. -/
@[simp, grind =]
theorem simplexSampleModel_apply (n : ℕ) (θ : Set.Ioi (0 : ℝ)) :
    simplexSampleModel n θ =
      Measure.pi
        (fun _ : Fin (n + 1) ↦
          posQuadrantMeasure.withDensity (fun p ↦ ENNReal.ofReal (simplexPairDensity θ p))) :=
  rfl

/-- Joint density of `simplexSampleModel n θ` with respect to
`Measure.pi (fun _ ↦ posQuadrantMeasure)`:
`a ↦ 2^(n + 1) * θ^(-(2*(n + 1))) * 1_{(-∞, θ)}((x + y)_{(n+1)})`. -/
@[expose] noncomputable def simplexProdDensity (n : ℕ) (θ : Set.Ioi (0 : ℝ))
    (a : Fin (n + 1) → PosQuadrant) : ℝ :=
  (2 / θ.1 ^ 2) ^ (n + 1) *
    (if maxOrderStat n (fun i ↦ (a i).1.1 + (a i).1.2) < θ.1 then 1 else 0)

/-- Definitional unfolding of `simplexProdDensity`. -/
theorem simplexProdDensity_def (n : ℕ) (θ : Set.Ioi (0 : ℝ)) :
    simplexProdDensity n θ = fun a : Fin (n + 1) → PosQuadrant ↦
      (2 / θ.1 ^ 2) ^ (n + 1) *
        (if maxOrderStat n (fun i ↦ (a i).1.1 + (a i).1.2) < θ.1 then 1 else 0) :=
  rfl

/-- Evaluation of `simplexProdDensity`. -/
@[simp, grind =]
theorem simplexProdDensity_apply (n : ℕ) (θ : Set.Ioi (0 : ℝ))
    (a : Fin (n + 1) → PosQuadrant) :
    simplexProdDensity n θ a =
      (2 / θ.1 ^ 2) ^ (n + 1) *
        (if maxOrderStat n (fun i ↦ (a i).1.1 + (a i).1.2) < θ.1 then 1 else 0) :=
  rfl

private lemma simplexProdDensity_eq_prod (n : ℕ) (θ : Set.Ioi (0 : ℝ))
    (a : Fin (n + 1) → PosQuadrant) :
    simplexProdDensity n θ a = ∏ i : Fin (n + 1), simplexPairDensity θ (a i) := by
  rw [simplexProdDensity_apply]
  have hlt_iff :
      maxOrderStat n (fun i ↦ (a i).1.1 + (a i).1.2) < θ.1 ↔
        ∀ i : Fin (n + 1), (a i).1.1 + (a i).1.2 < θ.1 :=
    ⟨fun h i ↦ (le_maxOrderStat n (fun j ↦ (a j).1.1 + (a j).1.2) i).trans_lt h,
      fun h ↦ h (Tuple.sort (fun j ↦ (a j).1.1 + (a j).1.2) (Fin.last n))⟩
  by_cases hmax : maxOrderStat n (fun i ↦ (a i).1.1 + (a i).1.2) < θ.1
  · have hfac : ∀ i : Fin (n + 1), simplexPairDensity θ (a i) = 2 / θ.1 ^ 2 :=
      fun i ↦ by simp [simplexPairDensity_apply, hlt_iff.mp hmax i]
    simp_rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmax h), mul_one, hfac, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmax), mul_zero]
    rw [hlt_iff] at hmax; push Not at hmax
    obtain ⟨i₀, hi₀⟩ := hmax
    exact (Finset.prod_eq_zero (Finset.mem_univ i₀)
      (by simp [simplexPairDensity_apply, not_lt.mpr hi₀])).symm

private lemma isDensity_simplexProdDensity (n : ℕ) (θ : Set.Ioi (0 : ℝ)) :
    IsDensity (simplexSampleModel n θ)
      (Measure.pi fun _ : Fin (n + 1) ↦ posQuadrantMeasure)
      (simplexProdDensity n θ) := by
  have _ := sigmaFinite_posQuadrantMeasure
  have _ := isProbabilityMeasure_simplex1D θ
  rw [simplexSampleModel_apply,
    show simplexProdDensity n θ = fun a ↦ ∏ i : Fin (n + 1), simplexPairDensity θ (a i) from
      funext (simplexProdDensity_eq_prod n θ)]
  exact isDensity_pi_of_isDensity posQuadrantMeasure (n + 1) (measurable_simplexPairDensity θ)
    (simplexPairDensity_nonneg θ)

/-- The sample maximum of coordinate sums `(X + Y)_{(n+1)} = max_{1 ≤ i ≤ n+1} (X_i + Y_i)`. -/
@[expose] noncomputable def simplexMaxSumStat (n : ℕ) (a : Fin (n + 1) → PosQuadrant) : ℝ :=
  maxOrderStat n (fun i ↦ (a i).1.1 + (a i).1.2)

/-- Definitional unfolding of `simplexMaxSumStat`. -/
theorem simplexMaxSumStat_def (n : ℕ) :
    simplexMaxSumStat n =
      fun a : Fin (n + 1) → PosQuadrant ↦ maxOrderStat n (fun i ↦ (a i).1.1 + (a i).1.2) :=
  rfl

/-- Evaluation of `simplexMaxSumStat`. -/
@[simp, grind =]
theorem simplexMaxSumStat_apply (n : ℕ) (a : Fin (n + 1) → PosQuadrant) :
    simplexMaxSumStat n a = maxOrderStat n (fun i ↦ (a i).1.1 + (a i).1.2) :=
  rfl

private lemma measurable_simplexMaxSumStat (n : ℕ) : Measurable (simplexMaxSumStat n) :=
  (measurable_maxOrderStat n).comp <| measurable_pi_iff.mpr fun i ↦
    (measurable_fst.comp (measurable_subtype_coe.comp (measurable_pi_apply i))).add
      (measurable_snd.comp (measurable_subtype_coe.comp (measurable_pi_apply i)))

/-- **Example 4.4 (`ex:4.4`)**: For an i.i.d. sample $((X_1, Y_1), \dots, (X_{n+1}, Y_{n+1}))$
from the triangular uniform distribution on $\{(x, y) \in (0, \infty)^2 : x + y < \theta\}$, the
maximum sum $(X + Y)_{(n+1)}$ is minimal sufficient. -/
theorem isMinimalSufficientStat_simplexMaxSumStat (n : ℕ) :
    IsMinimalSufficientStat (simplexSampleModel n) (simplexMaxSumStat n) := by
  have _ : StandardBorelSpace PosQuadrant := standardBorelSpace_posQuadrant
  have _ : StandardBorelSpace (Fin (n + 1) → PosQuadrant) := inferInstance
  have _ : SigmaFinite posQuadrantMeasure := sigmaFinite_posQuadrantMeasure
  have _ : SigmaFinite (Measure.pi fun _ : Fin (n + 1) ↦ posQuadrantMeasure) := inferInstance
  have _ : ∀ θ : Set.Ioi (0 : ℝ), IsProbabilityMeasure (simplexSampleModel n θ) := fun θ ↦ by
    have _ : ∀ ϑ : Set.Ioi (0 : ℝ), IsProbabilityMeasure
        (posQuadrantMeasure.withDensity (fun p ↦ ENNReal.ofReal (simplexPairDensity ϑ p))) :=
      isProbabilityMeasure_simplex1D
    exact isProbabilityMeasure_iidSampleLaw (n + 1) _ θ
  let g : Set.Ioi (0 : ℝ) → ℝ → ℝ := fun θ t ↦ (2 / θ.1 ^ 2) ^ (n + 1) * (if t < θ.1 then 1 else 0)
  have hg_meas : ∀ θ : Set.Ioi (0 : ℝ), Measurable (g θ) := fun θ ↦
    measurable_const.mul (Measurable.ite measurableSet_Iio measurable_const measurable_const)
  have hg_nn : ∀ (θ : Set.Ioi (0 : ℝ)) (t : ℝ), 0 ≤ g θ t := fun θ t ↦ by
    dsimp only [g]
    refine mul_nonneg (pow_nonneg (div_nonneg zero_le_two (sq_nonneg θ.1)) _) ?_
    split_ifs <;> norm_num
  have hT_suff : IsSufficientStat (simplexSampleModel n) (simplexMaxSumStat n) := by
    refine isSufficientStat_of_factorization (simplexSampleModel n)
      (Measure.pi fun _ : Fin (n + 1) ↦ posQuadrantMeasure) ⟨⟨1, zero_lt_one⟩⟩
      (measurable_simplexMaxSumStat n) (isDensity_simplexProdDensity n)
      hg_meas hg_nn measurable_const (fun _ ↦ zero_le_one) ?_
    intro θ a; rw [simplexProdDensity_apply, simplexMaxSumStat_apply, mul_one]
  let Θ₀ : Set (Set.Ioi (0 : ℝ)) :=
    Set.range (fun q : {q : ℚ // 0 < q} ↦ (⟨(q.1 : ℝ), Rat.cast_pos.mpr q.2⟩ : Set.Ioi (0 : ℝ)))
  have hΘ₀_ne : Θ₀.Nonempty := ⟨⟨(1 : ℚ), by norm_num⟩, ⟨⟨1, by norm_num⟩, rfl⟩⟩
  have hΘ₀_cnt : Θ₀.Countable := Set.countable_range _
  refine meth_3_1 (simplexSampleModel n) (Measure.pi fun _ : Fin (n + 1) ↦ posQuadrantMeasure)
    hT_suff (isDensity_simplexProdDensity n) hΘ₀_ne hΘ₀_cnt ?_
  rintro a b ⟨hab, hhab_pos, heq⟩
  by_contra hne
  have h_imp : ∀ u v : Fin (n + 1) → PosQuadrant, ∀ c : ℝ, 0 < c →
      (∀ θ ∈ Θ₀, simplexProdDensity n θ v = simplexProdDensity n θ u * c) →
      simplexMaxSumStat n u < simplexMaxSumStat n v → False := by
    intro u v c hc_pos hc_eq hlt
    have hu_pos : 0 < simplexMaxSumStat n u := by
      have h0 : 0 < (u (Tuple.sort (fun i ↦ (u i).1.1 + (u i).1.2) (Fin.last n))).1.1 +
          (u (Tuple.sort (fun i ↦ (u i).1.1 + (u i).1.2) (Fin.last n))).1.2 :=
        add_pos (u _).2.1 (u _).2.2
      simpa [simplexMaxSumStat_apply, maxOrderStat_apply] using h0
    obtain ⟨q, hqu, hqv⟩ := exists_rat_btwn hlt
    have hq_pos : 0 < q := by exact_mod_cast (hu_pos.trans hqu)
    let θq : Set.Ioi (0 : ℝ) := ⟨(q : ℝ), Rat.cast_pos.mpr hq_pos⟩
    have hq := hc_eq θq ⟨⟨q, hq_pos⟩, rfl⟩
    rw [simplexProdDensity_apply, simplexProdDensity_apply] at hq
    change (2 / θq.1 ^ 2) ^ (n + 1) * (if simplexMaxSumStat n v < θq.1 then 1 else 0) =
      (2 / θq.1 ^ 2) ^ (n + 1) * (if simplexMaxSumStat n u < θq.1 then 1 else 0) * c at hq
    have hv_ge : ¬ (simplexMaxSumStat n v < θq.1) := not_lt.mpr hqv.le
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hv_ge), mul_zero,
      ite_eq_left_iff.mpr (fun h ↦ absurd hqu h), mul_one] at hq
    have hpos : 0 < (2 / θq.1 ^ 2) ^ (n + 1) * c :=
      mul_pos (pow_pos (div_pos zero_lt_two (sq_pos_of_pos θq.2)) _) hc_pos
    linarith
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact h_imp a b hab hhab_pos heq hlt
  · exact h_imp b a hab⁻¹ (inv_pos.mpr hhab_pos)
      (fun θ hθ ↦ by rw [heq θ hθ, mul_inv_cancel_right₀ hhab_pos.ne']) hgt

end Example44

/-! ### Unnumbered Example: Null-Locus Modification for Method 3.1 -/

section UnnumberedNullLocus

/-- The 2D density `f_θ(x₁, x₂) = (4 / π) θ^3 x₁^2 x₂^2 exp(-θ(x₁^2 + x₂^2))` for `θ > 0`. -/
@[expose] noncomputable def radialZeroLocusDensity (θ : Set.Ioi (0 : ℝ)) (p : ℝ × ℝ) : ℝ :=
  (4 / Real.pi) * (θ.1 ^ 3) * (p.1 ^ 2) * (p.2 ^ 2) * Real.exp (-θ.1 * (p.1 ^ 2 + p.2 ^ 2))

/-- Definitional unfolding of `radialZeroLocusDensity`. -/
theorem radialZeroLocusDensity_def (θ : Set.Ioi (0 : ℝ)) :
    radialZeroLocusDensity θ = fun p : ℝ × ℝ ↦
      (4 / Real.pi) * (θ.1 ^ 3) * (p.1 ^ 2) * (p.2 ^ 2) *
        Real.exp (-θ.1 * (p.1 ^ 2 + p.2 ^ 2)) :=
  rfl

/-- Evaluation of `radialZeroLocusDensity`. -/
@[simp, grind =]
theorem radialZeroLocusDensity_apply (θ : Set.Ioi (0 : ℝ)) (p : ℝ × ℝ) :
    radialZeroLocusDensity θ p =
      (4 / Real.pi) * (θ.1 ^ 3) * (p.1 ^ 2) * (p.2 ^ 2) *
        Real.exp (-θ.1 * (p.1 ^ 2 + p.2 ^ 2)) :=
  rfl

private lemma radialZeroLocusDensity_nonneg (θ : Set.Ioi (0 : ℝ)) (p : ℝ × ℝ) :
    0 ≤ radialZeroLocusDensity θ p := by
  rw [radialZeroLocusDensity_apply]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hθ : 0 < θ.1 := θ.2
  have hexp : 0 < Real.exp (-θ.1 * (p.1 ^ 2 + p.2 ^ 2)) := Real.exp_pos _
  positivity

private lemma measurable_radialZeroLocusDensity (θ : Set.Ioi (0 : ℝ)) :
    Measurable (radialZeroLocusDensity θ) := by
  rw [radialZeroLocusDensity_def]; fun_prop

private lemma integrable_sq_mul_exp_neg (a : ℝ) (ha : 0 < a) :
    Integrable (fun x : ℝ ↦ x ^ 2 * Real.exp (-a * x ^ 2)) volume :=
  (integrable_rpow_mul_exp_neg_mul_sq ha (by norm_num : (-1 : ℝ) < 2)).congr
    (Eventually.of_forall fun x ↦ by simp)

private lemma integral_sq_mul_exp_neg (a : ℝ) (ha : 0 < a) :
    ∫ x : ℝ, x ^ 2 * Real.exp (-a * x ^ 2) = Real.sqrt Real.pi / (2 * a * Real.sqrt a) := by
  let u : ℝ → ℝ := fun x ↦ x
  let u' : ℝ → ℝ := fun _ ↦ 1
  let v : ℝ → ℝ := fun x ↦ -(2 * a)⁻¹ * Real.exp (-a * x ^ 2)
  let v' : ℝ → ℝ := fun x ↦ x * Real.exp (-a * x ^ 2)
  have hv : ∀ x ∈ tsupport u, HasDerivAt v (v' x) x := fun x _ ↦ by
    dsimp only [v, v']
    convert ((hasDerivAt_pow 2 x).const_mul (-a)).exp.const_mul (-(2 * a)⁻¹) using 1
    have ha_ne : a ≠ 0 := ha.ne'; field_simp; ring
  have huv' : Integrable (u * v') := by
    rw [show (u * v') = fun x : ℝ ↦ x ^ 2 * Real.exp (-a * x ^ 2) from
      funext fun x ↦ by dsimp only [Pi.mul_apply, u, v']; ring]
    exact integrable_sq_mul_exp_neg a ha
  have hu'v : Integrable (u' * v) := by
    rw [show (u' * v) = fun x : ℝ ↦ -(2 * a)⁻¹ * Real.exp (-a * x ^ 2) from
      funext fun x ↦ by dsimp only [Pi.mul_apply, u', v]; ring]
    exact (integrable_exp_neg_mul_sq ha).const_mul _
  have huv : Integrable (u * v) := by
    rw [show (u * v) = fun x : ℝ ↦ -(2 * a)⁻¹ * (x * Real.exp (-a * x ^ 2)) from
      funext fun x ↦ by dsimp only [Pi.mul_apply, u, v]; ring]
    exact (integrable_mul_exp_neg_mul_sq ha).const_mul _
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ ↦ hasDerivAt_id x) hv huv' hu'v huv
  have hlhs : ∫ x : ℝ, (u * v') x = ∫ x : ℝ, x ^ 2 * Real.exp (-a * x ^ 2) :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only [Pi.mul_apply, u, v']; ring)
  have hrhs : ∫ x : ℝ, (u' * v) x = -(2 * a)⁻¹ * Real.sqrt (Real.pi / a) := by
    rw [show (u' * v) = fun x : ℝ ↦ -(2 * a)⁻¹ * Real.exp (-a * x ^ 2) from
      funext fun x ↦ by dsimp only [Pi.mul_apply, u', v]; ring,
      integral_const_mul, integral_gaussian a]
  change (∫ x : ℝ, (u * v') x) = -∫ x : ℝ, (u' * v) x at hibp
  rw [hlhs, hrhs] at hibp
  rw [hibp, Real.sqrt_div Real.pi_pos.le]
  have ha_ne : a ≠ 0 := ha.ne'; field_simp

private lemma radialZeroLocusDensity_factor (θ : Set.Ioi (0 : ℝ)) (p : ℝ × ℝ) :
    radialZeroLocusDensity θ p =
      (2 * θ.1 ^ (3 / 2 : ℝ) / Real.sqrt Real.pi * p.1 ^ 2 * Real.exp (-θ.1 * p.1 ^ 2)) *
        (2 * θ.1 ^ (3 / 2 : ℝ) / Real.sqrt Real.pi * p.2 ^ 2 * Real.exp (-θ.1 * p.2 ^ 2)) := by
  have hθ : 0 < θ.1 := θ.2
  have hexp : Real.exp (-θ.1 * (p.1 ^ 2 + p.2 ^ 2)) =
      Real.exp (-θ.1 * p.1 ^ 2) * Real.exp (-θ.1 * p.2 ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hrpow : θ.1 ^ (3 / 2 : ℝ) * θ.1 ^ (3 / 2 : ℝ) = θ.1 ^ 3 := by
    rw [← Real.rpow_add hθ]; norm_num
  have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
  rw [radialZeroLocusDensity_apply, hexp,
    show 4 / Real.pi * θ.1 ^ 3 = (2 * θ.1 ^ (3 / 2 : ℝ) / Real.sqrt Real.pi) *
      (2 * θ.1 ^ (3 / 2 : ℝ) / Real.sqrt Real.pi) by
      rw [div_mul_div_comm, mul_mul_mul_comm, hrpow, hsq]; ring]
  ring

/-- The 2D statistical model on `ℝ × ℝ` with density `radialZeroLocusDensity θ`. -/
@[expose] noncomputable def radialZeroLocusModel (θ : Set.Ioi (0 : ℝ)) : Measure (ℝ × ℝ) :=
  volume.withDensity (fun p ↦ ENNReal.ofReal (radialZeroLocusDensity θ p))

/-- Definitional unfolding of `radialZeroLocusModel`. -/
theorem radialZeroLocusModel_def (θ : Set.Ioi (0 : ℝ)) :
    radialZeroLocusModel θ =
      volume.withDensity (fun p ↦ ENNReal.ofReal (radialZeroLocusDensity θ p)) :=
  rfl

/-- Each `radialZeroLocusModel θ` is a probability measure. -/
theorem isProbabilityMeasure_radialZeroLocusModel (θ : Set.Ioi (0 : ℝ)) :
    IsProbabilityMeasure (radialZeroLocusModel θ) := by
  let c : ℝ := 2 * θ.1 ^ (3 / 2 : ℝ) / Real.sqrt Real.pi
  let g : ℝ → ℝ := fun x ↦ c * (x ^ 2 * Real.exp (-θ.1 * x ^ 2))
  have hg_int : Integrable g volume := (integrable_sq_mul_exp_neg θ.1 θ.2).const_mul c
  have hg_one : ∫ x : ℝ, g x = 1 := by
    rw [integral_const_mul, integral_sq_mul_exp_neg θ.1 θ.2]
    have hθ : 0 < θ.1 := θ.2
    have h_pow : θ.1 ^ (3 / 2 : ℝ) = θ.1 * Real.sqrt θ.1 := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hθ, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    dsimp only [c]; rw [h_pow]
    have hsq_θ : Real.sqrt θ.1 ≠ 0 := (Real.sqrt_pos.mpr hθ).ne'
    have hsq_pi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hθ_ne : θ.1 ≠ 0 := hθ.ne'
    field_simp
  have hfac : radialZeroLocusDensity θ = fun p : ℝ × ℝ ↦ g p.1 * g p.2 :=
    funext fun p ↦ by rw [radialZeroLocusDensity_factor]; dsimp only [g, c]; ring
  have hint_2d : Integrable (radialZeroLocusDensity θ) (volume : Measure (ℝ × ℝ)) := by
    rw [hfac, Measure.volume_eq_prod]; exact hg_int.mul_prod hg_int
  have hint_one_2d : ∫ p : ℝ × ℝ, radialZeroLocusDensity θ p = 1 := by
    rw [hfac, Measure.volume_eq_prod, integral_prod_mul, hg_one, mul_one]
  rw [isProbabilityMeasure_iff, radialZeroLocusModel_def, withDensity_apply _ MeasurableSet.univ,
    setLIntegral_univ, ← ofReal_integral_eq_lintegral_ofReal hint_2d
      (Eventually.of_forall (radialZeroLocusDensity_nonneg θ)),
    hint_one_2d, ENNReal.ofReal_one]

/-- `radialZeroLocusDensity θ` is a valid Lebesgue density of `radialZeroLocusModel θ`. -/
theorem isDensity_radialZeroLocusDensity (θ : Set.Ioi (0 : ℝ)) :
    IsDensity (radialZeroLocusModel θ) (volume : Measure (ℝ × ℝ)) (radialZeroLocusDensity θ) :=
  ⟨measurable_radialZeroLocusDensity θ, radialZeroLocusDensity_nonneg θ, rfl⟩

/-- The unmodified radial statistic `T(x₁, x₂) = x₁^2 + x₂^2`. -/
@[expose] def radialSumSq (p : ℝ × ℝ) : ℝ :=
  p.1 ^ 2 + p.2 ^ 2

/-- Definitional unfolding of `radialSumSq`. -/
theorem radialSumSq_def : radialSumSq = fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2 :=
  rfl

/-- Evaluation of `radialSumSq`. -/
@[simp, grind =]
theorem radialSumSq_apply (p : ℝ × ℝ) : radialSumSq p = p.1 ^ 2 + p.2 ^ 2 :=
  rfl

/-- The null-locus modified statistic `T̃(x₁, x₂) = x₁^2 + x₂^2` for `x₁ x₂ ≠ 0`, and `1`
for `x₁ x₂ = 0`. -/
@[expose] noncomputable def radialSumSqMod (p : ℝ × ℝ) : ℝ :=
  if p.1 * p.2 ≠ 0 then p.1 ^ 2 + p.2 ^ 2 else 1

/-- Definitional unfolding of `radialSumSqMod`. -/
theorem radialSumSqMod_def :
    radialSumSqMod = fun p : ℝ × ℝ ↦ if p.1 * p.2 ≠ 0 then p.1 ^ 2 + p.2 ^ 2 else 1 :=
  rfl

/-- Evaluation of `radialSumSqMod`. -/
@[simp, grind =]
theorem radialSumSqMod_apply (p : ℝ × ℝ) :
    radialSumSqMod p = if p.1 * p.2 ≠ 0 then p.1 ^ 2 + p.2 ^ 2 else 1 :=
  rfl

private lemma measurable_radialSumSq : Measurable radialSumSq := by
  rw [radialSumSq_def]; fun_prop

private lemma measurable_radialSumSqMod : Measurable radialSumSqMod := by
  rw [radialSumSqMod_def]
  exact Measurable.ite ((measurable_fst.mul measurable_snd) (measurableSet_singleton 0)).compl
    (by fun_prop) measurable_const

private lemma radialSumSqMod_ae_eq_radialSumSq (θ : Set.Ioi (0 : ℝ)) :
    radialSumSqMod =ᵐ[radialZeroLocusModel θ] radialSumSq := by
  have hnull_axes : (volume : Measure (ℝ × ℝ)) {p : ℝ × ℝ | p.1 = 0 ∨ p.2 = 0} = 0 := by
    have h1 : (volume : Measure (ℝ × ℝ)) {p : ℝ × ℝ | p.1 = 0} = 0 := by
      rw [show {p : ℝ × ℝ | p.1 = 0} = ({0} : Set ℝ) ×ˢ Set.univ by ext p; simp,
        Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
    have h2 : (volume : Measure (ℝ × ℝ)) {p : ℝ × ℝ | p.2 = 0} = 0 := by
      rw [show {p : ℝ × ℝ | p.2 = 0} = Set.univ ×ˢ ({0} : Set ℝ) by ext p; simp,
        Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
    exact measure_union_null h1 h2
  have h_ae_vol : radialSumSqMod =ᵐ[(volume : Measure (ℝ × ℝ))] radialSumSq := by
    rw [EventuallyEq, ae_iff]
    refine measure_mono_null (fun p hp ↦ mul_eq_zero.mp ?_) hnull_axes
    by_contra hne; exact hp (by simp [radialSumSqMod_apply, radialSumSq_apply, hne])
  exact (isDensity_radialZeroLocusDensity θ).absolutelyContinuous.ae_le h_ae_vol

/-- **Failure of Method 3.1's pointwise hypothesis on `radialSumSq`**: for every countable
(indeed every) subset `Θ₀ ⊆ (0, ∞)`, `(0, 1) ∈ propLocus radialZeroLocusDensity (0, 2) Θ₀`,
yet `radialSumSq (0, 2) = 4 ≠ 1 = radialSumSq (0, 1)`. -/
theorem radialSumSq_fails_meth_3_1_hypothesis (Θ₀ : Set (Set.Ioi (0 : ℝ))) :
    ((0, 1) : ℝ × ℝ) ∈ propLocus radialZeroLocusDensity ((0, 2) : ℝ × ℝ) Θ₀ ∧
      radialSumSq ((0, 2) : ℝ × ℝ) ≠ radialSumSq ((0, 1) : ℝ × ℝ) := by
  refine ⟨⟨1, one_pos, fun θ _ ↦ ?_⟩, ?_⟩
  · simp [radialZeroLocusDensity_apply]
  · simp [radialSumSq_apply]; norm_num

private lemma radialZeroLocusDensity_eq_zero_iff (θ : Set.Ioi (0 : ℝ)) (p : ℝ × ℝ) :
    radialZeroLocusDensity θ p = 0 ↔ p.1 * p.2 = 0 := by
  rw [radialZeroLocusDensity_apply]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpos : 0 < (4 / Real.pi) * θ.1 ^ 3 * Real.exp (-θ.1 * (p.1 ^ 2 + p.2 ^ 2)) :=
    mul_pos (mul_pos (div_pos (by norm_num) hpi) (pow_pos θ.2 3)) (Real.exp_pos _)
  have hrew : (4 / Real.pi) * θ.1 ^ 3 * p.1 ^ 2 * p.2 ^ 2 *
      Real.exp (-θ.1 * (p.1 ^ 2 + p.2 ^ 2)) =
      (4 / Real.pi) * θ.1 ^ 3 * Real.exp (-θ.1 * (p.1 ^ 2 + p.2 ^ 2)) * (p.1 * p.2) ^ 2 := by
    ring
  rw [hrew, mul_eq_zero, or_iff_right hpos.ne', sq_eq_zero_iff]

/-- **Unnumbered 2D null-locus example (modified statistic `T̃`)**: `radialSumSqMod` is minimal
sufficient for `radialZeroLocusModel`, proved via Method 3.1 (`meth_3_1`). -/
theorem isMinimalSufficientStat_radialSumSqMod :
    IsMinimalSufficientStat radialZeroLocusModel radialSumSqMod := by
  have _ : ∀ θ : Set.Ioi (0 : ℝ), IsProbabilityMeasure (radialZeroLocusModel θ) :=
    isProbabilityMeasure_radialZeroLocusModel
  let g : Set.Ioi (0 : ℝ) → ℝ → ℝ := fun θ t ↦ (4 / Real.pi) * θ.1 ^ 3 * Real.exp (-θ.1 * t)
  have hg_meas : ∀ θ : Set.Ioi (0 : ℝ), Measurable (g θ) := fun θ ↦ by dsimp only [g]; fun_prop
  have hg_nn : ∀ (θ : Set.Ioi (0 : ℝ)) (t : ℝ), 0 ≤ g θ t := fun θ t ↦ by
    dsimp only [g]
    have hpi : 0 < Real.pi := Real.pi_pos; have hθ : 0 < θ.1 := θ.2
    have hexp : 0 < Real.exp (-θ.1 * t) := Real.exp_pos _; positivity
  let h : (ℝ × ℝ) → ℝ := fun p ↦ p.1 ^ 2 * p.2 ^ 2
  have hh_meas : Measurable h := by dsimp only [h]; fun_prop
  have hh_nn : ∀ p : ℝ × ℝ, 0 ≤ h p := fun p ↦ by dsimp only [h]; positivity
  have hT_suff : IsSufficientStat radialZeroLocusModel radialSumSq := by
    refine isSufficientStat_of_factorization radialZeroLocusModel (volume : Measure (ℝ × ℝ))
      ⟨⟨1, zero_lt_one⟩⟩ measurable_radialSumSq isDensity_radialZeroLocusDensity
      hg_meas hg_nn hh_meas hh_nn ?_
    intro θ p; rw [radialZeroLocusDensity_apply, radialSumSq_apply]; dsimp only [g, h]; ring
  have hTmod_suff : IsSufficientStat radialZeroLocusModel radialSumSqMod :=
    hT_suff.congr_ae (volume : Measure (ℝ × ℝ)) ⟨⟨1, zero_lt_one⟩⟩
      (fun θ ↦ (isDensity_radialZeroLocusDensity θ).absolutelyContinuous)
      measurable_radialSumSqMod (fun θ ↦ (radialSumSqMod_ae_eq_radialSumSq θ).symm)
  let Θ₀ : Set (Set.Ioi (0 : ℝ)) :=
    Set.range (fun q : {q : ℚ // 0 < q} ↦ (⟨(q.1 : ℝ), Rat.cast_pos.mpr q.2⟩ : Set.Ioi (0 : ℝ)))
  have hΘ₀_ne : Θ₀.Nonempty := ⟨⟨(1 : ℚ), by norm_num⟩, ⟨⟨1, by norm_num⟩, rfl⟩⟩
  have hΘ₀_cnt : Θ₀.Countable := Set.countable_range _
  refine meth_3_1 radialZeroLocusModel (volume : Measure (ℝ × ℝ))
    hTmod_suff isDensity_radialZeroLocusDensity hΘ₀_ne hΘ₀_cnt ?_
  rintro x y ⟨hxy, hhxy_pos, heq⟩
  let θ₁ : Set.Ioi (0 : ℝ) := ⟨(1 : ℚ), by norm_num⟩
  have h1 := heq θ₁ ⟨⟨1, by norm_num⟩, rfl⟩
  have hzero_iff : x.1 * x.2 = 0 ↔ y.1 * y.2 = 0 := by
    rw [← radialZeroLocusDensity_eq_zero_iff θ₁ x, ← radialZeroLocusDensity_eq_zero_iff θ₁ y,
      h1, mul_eq_zero, or_iff_left hhxy_pos.ne']
  by_cases hx0 : x.1 * x.2 = 0
  · simp [radialSumSqMod_apply, hx0, hzero_iff.mp hx0]
  · have hy0 : y.1 * y.2 ≠ 0 := mt hzero_iff.mpr hx0
    let rx : ℝ := x.1 ^ 2 + x.2 ^ 2; let ry : ℝ := y.1 ^ 2 + y.2 ^ 2
    have hq_exp : ∀ (q : ℚ), 0 < q →
        Real.exp (-(q : ℝ) * (radialSumSqMod y - radialSumSqMod x)) =
          hxy * (x.1 ^ 2 * x.2 ^ 2) / (y.1 ^ 2 * y.2 ^ 2) := by
      intro q hq
      let θq : Set.Ioi (0 : ℝ) := ⟨(q : ℝ), Rat.cast_pos.mpr hq⟩
      have hq_eq := heq θq ⟨⟨q, hq⟩, rfl⟩
      rw [radialZeroLocusDensity_apply, radialZeroLocusDensity_apply] at hq_eq
      have hpref_ne : (4 / Real.pi) * θq.1 ^ 3 ≠ 0 :=
        (mul_pos (div_pos (by norm_num) Real.pi_pos) (pow_pos θq.2 3)).ne'
      have h1' : y.1 ^ 2 * y.2 ^ 2 * Real.exp (-θq.1 * ry) =
          x.1 ^ 2 * x.2 ^ 2 * Real.exp (-θq.1 * rx) * hxy := by
        apply mul_left_cancel₀ hpref_ne; dsimp only [rx, ry]
        calc
          (4 / Real.pi) * θq.1 ^ 3 * (y.1 ^ 2 * y.2 ^ 2 * Real.exp (-θq.1 * (y.1 ^ 2 + y.2 ^ 2)))
            = (4 / Real.pi) * θq.1 ^ 3 * y.1 ^ 2 * y.2 ^ 2 *
                Real.exp (-θq.1 * (y.1 ^ 2 + y.2 ^ 2)) := by ring
          _ = (4 / Real.pi) * θq.1 ^ 3 * x.1 ^ 2 * x.2 ^ 2 *
                Real.exp (-θq.1 * (x.1 ^ 2 + x.2 ^ 2)) * hxy := hq_eq
          _ = (4 / Real.pi) * θq.1 ^ 3 *
                (x.1 ^ 2 * x.2 ^ 2 * Real.exp (-θq.1 * (x.1 ^ 2 + x.2 ^ 2)) * hxy) := by ring
      rw [show radialSumSqMod x = rx from by
          rw [radialSumSqMod_apply]; exact ite_eq_left_iff.mpr fun h ↦ absurd hx0 h,
        show radialSumSqMod y = ry from by
          rw [radialSumSqMod_apply]; exact ite_eq_left_iff.mpr fun h ↦ absurd hy0 h]
      have hexp_sub : Real.exp (-(q : ℝ) * (ry - rx)) =
          Real.exp (-θq.1 * ry) / Real.exp (-θq.1 * rx) := by
        rw [← Real.exp_sub]; congr 1; dsimp only [θq]; ring
      have hy_sq_ne : y.1 ^ 2 * y.2 ^ 2 ≠ 0 := by
        have h_ne2 : (y.1 * y.2) ^ 2 ≠ 0 := pow_ne_zero 2 hy0
        intro h0; apply h_ne2; linarith [show (y.1 * y.2) ^ 2 = y.1 ^ 2 * y.2 ^ 2 by ring]
      rw [hexp_sub, div_eq_div_iff (Real.exp_pos _).ne' hy_sq_ne]
      calc
        Real.exp (-θq.1 * ry) * (y.1 ^ 2 * y.2 ^ 2) =
            y.1 ^ 2 * y.2 ^ 2 * Real.exp (-θq.1 * ry) := by ring
        _ = x.1 ^ 2 * x.2 ^ 2 * Real.exp (-θq.1 * rx) * hxy := h1'
        _ = hxy * (x.1 ^ 2 * x.2 ^ 2) * Real.exp (-θq.1 * rx) := by ring
    have h_same : Real.exp (-(1 : ℚ) * (radialSumSqMod y - radialSumSqMod x)) =
        Real.exp (-(2 : ℚ) * (radialSumSqMod y - radialSumSqMod x)) := by
      simpa using (hq_exp 1 (by norm_num)).trans (hq_exp 2 (by norm_num)).symm
    have h_lin := Real.exp_injective h_same
    push_cast at h_lin; linarith

/-- **Unnumbered 2D null-locus example (original statistic `T`)**: Since `radialSumSqMod` is
minimal sufficient and `radialSumSq = radialSumSqMod` `P_θ`-a.e. for all `θ > 0`, `radialSumSq`
is also minimal sufficient for `radialZeroLocusModel`. -/
theorem isMinimalSufficientStat_radialSumSq :
    IsMinimalSufficientStat radialZeroLocusModel radialSumSq := by
  have _ : ∀ θ : Set.Ioi (0 : ℝ), IsProbabilityMeasure (radialZeroLocusModel θ) :=
    isProbabilityMeasure_radialZeroLocusModel
  exact isMinimalSufficientStat_radialSumSqMod.of_ae_eq (volume : Measure (ℝ × ℝ))
    ⟨⟨1, zero_lt_one⟩⟩ (fun θ ↦ (isDensity_radialZeroLocusDensity θ).absolutelyContinuous)
    measurable_radialSumSq radialSumSqMod_ae_eq_radialSumSq

end UnnumberedNullLocus

end Papers.arxiv_2603_10288
