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
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Examples via Sato's Method and the Exponential-Family Criterion

This module formalizes Examples 4.5 and 4.6 from Section 3 of
*Version-Robust Methods for Identifying Minimal Sufficient Statistics* (`arXiv:2603.10288`),
illustrating Sato's Method 3.2 (`meth_3_2`) and the Exponential-Family Method 3.3 (`meth_3_3`).

## Main declarations

- **Example 4.5 (`ex:4.5`)**: `cauchyLocationDensity1D`, `cauchyLocationProdDensity`,
  `cauchyLocationModel`, `isProbabilityMeasure_cauchyLocationModel`,
  `isDensity_cauchyLocationProdDensity`, `orderStats_eq_iff_mem_propLocusUniv_cauchyLocation`,
  `isMinimalSufficientStat_orderStats_cauchyLocation`.
- **Example 4.6 (`ex:4.6`)**: `curvedNormalModel`, `curvedNormalProdDensity`, `curvedNormalStat`,
  `isProbabilityMeasure_curvedNormalModel`, `isDensity_curvedNormalProdDensity`,
  `isMinimalSufficientStat_curvedNormalStat`.

## Source correspondence

Source file: `Cavalcante-Patriota.tex` (`arXiv:2603.10288v2`).

- Example 4.5 (`\label{ex:4.5}`): `cauchyLocationDensity1D`, `cauchyLocationProdDensity`,
  `cauchyLocationModel`, `orderStats_eq_iff_mem_propLocusUniv_cauchyLocation`,
  `isMinimalSufficientStat_orderStats_cauchyLocation`.
- Example 4.6 (`\label{ex:4.6}`): `curvedNormalModel`, `curvedNormalProdDensity`,
  `curvedNormalStat`, `isDensity_curvedNormalProdDensity`,
  `isMinimalSufficientStat_curvedNormalStat`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal BigOperators

namespace Papers.arxiv_2603_10288

/-! ### Example 4.5: Cauchy Location Order Statistics via Sato's Method 3.2 -/

section Example45

/-- One-dimensional $\mathrm{Cauchy}(\theta, 1)$ Lebesgue density
`t ↦ (π * (1 + (t - θ)^2))⁻¹`. -/
@[expose] noncomputable def cauchyLocationDensity1D (θ t : ℝ) : ℝ :=
  1 / (Real.pi * (1 + (t - θ) ^ 2))

/-- Definitional unfolding of `cauchyLocationDensity1D`. -/
theorem cauchyLocationDensity1D_def (θ : ℝ) :
    cauchyLocationDensity1D θ = fun t : ℝ ↦ 1 / (Real.pi * (1 + (t - θ) ^ 2)) :=
  rfl

/-- Evaluation of `cauchyLocationDensity1D`. -/
@[simp, grind =]
theorem cauchyLocationDensity1D_apply (θ t : ℝ) :
    cauchyLocationDensity1D θ t = 1 / (Real.pi * (1 + (t - θ) ^ 2)) :=
  rfl

private lemma cauchyLocationDensity1D_pos (θ t : ℝ) : 0 < cauchyLocationDensity1D θ t := by
  rw [cauchyLocationDensity1D_apply]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hden : 0 < 1 + (t - θ) ^ 2 := by positivity
  positivity

private lemma continuous_cauchyLocationDensity1D (θ : ℝ) :
    Continuous (cauchyLocationDensity1D θ) := by
  rw [cauchyLocationDensity1D_def]
  refine continuous_const.div (continuous_const.mul ?_) fun t ↦ ?_
  · exact continuous_const.add ((continuous_id.sub continuous_const).pow 2)
  · have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; have hden : 0 < 1 + (t - θ) ^ 2 := by positivity
    positivity

private lemma integrable_cauchyLocationDensity1D (θ : ℝ) :
    Integrable (cauchyLocationDensity1D θ) volume := by
  have h1 : Integrable (fun t : ℝ ↦ (1 + (t - θ) ^ 2)⁻¹) volume :=
    integrable_inv_one_add_sq.comp_sub_right θ
  have h2 : (fun t : ℝ ↦ Real.pi⁻¹ * (1 + (t - θ) ^ 2)⁻¹) = cauchyLocationDensity1D θ := by
    ext t; rw [cauchyLocationDensity1D_apply]; field_simp
  rw [← h2]; exact h1.const_mul Real.pi⁻¹

private lemma integral_cauchyLocationDensity1D (θ : ℝ) :
    ∫ t : ℝ, cauchyLocationDensity1D θ t = 1 := by
  have hrew : (fun t : ℝ ↦ cauchyLocationDensity1D θ t) =
      fun t : ℝ ↦ Real.pi⁻¹ * (1 + (t - θ) ^ 2)⁻¹ := by
    ext t; rw [cauchyLocationDensity1D_apply]; field_simp
  rw [hrew, integral_const_mul, integral_sub_right_eq_self (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) θ,
    integral_univ_inv_one_add_sq, inv_mul_cancel₀ Real.pi_ne_zero]

private lemma isProbabilityMeasure_cauchyLocation1D (θ : ℝ) :
    IsProbabilityMeasure
      (volume.withDensity (fun t ↦ ENNReal.ofReal (cauchyLocationDensity1D θ t))) := by
  rw [isProbabilityMeasure_iff, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_cauchyLocationDensity1D θ)
      (Eventually.of_forall fun t ↦ (cauchyLocationDensity1D_pos θ t).le),
    integral_cauchyLocationDensity1D θ, ENNReal.ofReal_one]

/-- The $n$-fold $\mathrm{Cauchy}(\theta, 1)$ joint Lebesgue density on `Fin n → ℝ`. -/
@[expose] noncomputable def cauchyLocationProdDensity (n : ℕ) (θ : ℝ) (x : Fin n → ℝ) : ℝ :=
  (Real.pi ^ (-(n : ℤ))) * ∏ i : Fin n, (1 / (1 + (x i - θ) ^ 2))

/-- Definitional unfolding of `cauchyLocationProdDensity`. -/
theorem cauchyLocationProdDensity_def (n : ℕ) (θ : ℝ) :
    cauchyLocationProdDensity n θ =
      fun x : Fin n → ℝ ↦ (Real.pi ^ (-(n : ℤ))) * ∏ i : Fin n, (1 / (1 + (x i - θ) ^ 2)) := rfl

/-- Evaluation of `cauchyLocationProdDensity`. -/
@[simp, grind =]
theorem cauchyLocationProdDensity_apply (n : ℕ) (θ : ℝ) (x : Fin n → ℝ) :
    cauchyLocationProdDensity n θ x =
      (Real.pi ^ (-(n : ℤ))) * ∏ i : Fin n, (1 / (1 + (x i - θ) ^ 2)) := rfl

private lemma cauchyLocationProdDensity_eq_prod (n : ℕ) (θ : ℝ) (x : Fin n → ℝ) :
    cauchyLocationProdDensity n θ x = ∏ i : Fin n, cauchyLocationDensity1D θ (x i) := by
  rw [cauchyLocationProdDensity_apply]
  have hfac : ∀ i : Fin n,
      cauchyLocationDensity1D θ (x i) = Real.pi⁻¹ * (1 / (1 + (x i - θ) ^ 2)) := fun i ↦ by
    rw [cauchyLocationDensity1D_apply]; field_simp
  simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    zpow_neg, zpow_natCast, inv_pow]

private lemma cauchyLocationProdDensity_pos (n : ℕ) (θ : ℝ) (x : Fin n → ℝ) :
    0 < cauchyLocationProdDensity n θ x := by
  rw [cauchyLocationProdDensity_eq_prod]
  exact Finset.prod_pos fun i _ ↦ cauchyLocationDensity1D_pos θ (x i)

private lemma measurable_cauchyLocationProdDensity (n : ℕ) (θ : ℝ) :
    Measurable (cauchyLocationProdDensity n θ) := by
  have hfun : cauchyLocationProdDensity n θ =
      fun x : Fin n → ℝ ↦ ∏ i : Fin n, cauchyLocationDensity1D θ (x i) :=
    funext (cauchyLocationProdDensity_eq_prod n θ)
  rw [hfun]
  exact Finset.measurable_prod Finset.univ fun i _ ↦
    (continuous_cauchyLocationDensity1D θ).measurable.comp (measurable_pi_apply i)

private lemma continuous_cauchyLocationProdDensity_param (n : ℕ) (x : Fin n → ℝ) :
    Continuous (fun θ : ℝ ↦ cauchyLocationProdDensity n θ x) := by
  have hfun : (fun θ : ℝ ↦ cauchyLocationProdDensity n θ x) =
      fun θ : ℝ ↦ ∏ i : Fin n, cauchyLocationDensity1D θ (x i) :=
    funext fun θ ↦ cauchyLocationProdDensity_eq_prod n θ x
  rw [hfun]
  refine Finset.induction_on (Finset.univ : Finset (Fin n)) continuous_const ?_
  intro i s hi ih; simp_rw [Finset.prod_insert hi]; refine Continuous.mul ?_ ih
  simp_rw [cauchyLocationDensity1D_apply]
  refine continuous_const.div (continuous_const.mul ?_) fun θ ↦ ?_
  · exact continuous_const.add ((continuous_const.sub continuous_id).pow 2)
  · have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; have hden : 0 < 1 + (x i - θ) ^ 2 := by positivity
    positivity

/-- The $n$-fold i.i.d. $\mathrm{Cauchy}(\theta, 1)$ statistical model on `Fin n → ℝ`. -/
@[expose] noncomputable def cauchyLocationModel (n : ℕ) : ℝ → Measure (Fin n → ℝ) :=
  iidSampleLaw n (fun θ ↦ volume.withDensity (fun t ↦ ENNReal.ofReal (cauchyLocationDensity1D θ t)))

/-- Definitional unfolding of `cauchyLocationModel`. -/
theorem cauchyLocationModel_def (n : ℕ) :
    cauchyLocationModel n =
      iidSampleLaw n
        (fun θ ↦ volume.withDensity (fun t ↦ ENNReal.ofReal (cauchyLocationDensity1D θ t))) := rfl

/-- Evaluation of `cauchyLocationModel`. -/
@[simp, grind =]
theorem cauchyLocationModel_apply (n : ℕ) (θ : ℝ) :
    cauchyLocationModel n θ = Measure.pi (fun _ : Fin n ↦
      volume.withDensity (fun t ↦ ENNReal.ofReal (cauchyLocationDensity1D θ t))) := rfl

/-- Each measure `cauchyLocationModel n θ` is a probability measure. -/
theorem isProbabilityMeasure_cauchyLocationModel (n : ℕ) (θ : ℝ) :
    IsProbabilityMeasure (cauchyLocationModel n θ) := by
  have _ : ∀ ϑ : ℝ, IsProbabilityMeasure
      (volume.withDensity (fun t ↦ ENNReal.ofReal (cauchyLocationDensity1D ϑ t))) :=
    isProbabilityMeasure_cauchyLocation1D
  exact isProbabilityMeasure_iidSampleLaw n _ θ

/-- `cauchyLocationProdDensity n θ` is a valid Lebesgue density of `cauchyLocationModel n θ`. -/
theorem isDensity_cauchyLocationProdDensity (n : ℕ) (θ : ℝ) :
    IsDensity (cauchyLocationModel n θ) (volume : Measure (Fin n → ℝ))
      (cauchyLocationProdDensity n θ) := by
  refine ⟨measurable_cauchyLocationProdDensity n θ,
    fun x ↦ (cauchyLocationProdDensity_pos n θ x).le, ?_⟩
  have _ : IsProbabilityMeasure
      (volume.withDensity (fun t ↦ ENNReal.ofReal (cauchyLocationDensity1D θ t))) :=
    isProbabilityMeasure_cauchyLocation1D θ
  rw [cauchyLocationModel_apply,
    TauCeti.pi_withDensity (fun _ : Fin n ↦ (volume : Measure ℝ))
      (fun _ ↦ (continuous_cauchyLocationDensity1D θ).measurable.ennreal_ofReal), ← volume_pi]
  refine withDensity_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [cauchyLocationProdDensity_eq_prod,
    ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ (cauchyLocationDensity1D_pos θ (x i)).le)]

private noncomputable def cauchyRealPoly {n : ℕ} (x : Fin n → ℝ) : Polynomial ℝ :=
  ∏ i : Fin n, ((Polynomial.X - Polynomial.C (x i)) ^ 2 + 1)

private lemma monic_cauchyRealPoly {n : ℕ} (x : Fin n → ℝ) : (cauchyRealPoly x).Monic := by
  refine Polynomial.monic_prod_of_monic Finset.univ _ fun i _ ↦ ?_
  have hm1 : (Polynomial.X - Polynomial.C (x i)).Monic := Polynomial.monic_X_sub_C (x i)
  have hm : ((Polynomial.X - Polynomial.C (x i)) ^ 2).Monic := hm1.pow 2
  have hdeg : (1 : Polynomial ℝ).degree < ((Polynomial.X - Polynomial.C (x i)) ^ 2).degree := by
    refine Polynomial.degree_lt_degree ?_
    rw [hm1.natDegree_pow 2, Polynomial.natDegree_X_sub_C, Polynomial.natDegree_one]; decide
  exact hm.add_of_left hdeg

private lemma eval_cauchyRealPoly {n : ℕ} (x : Fin n → ℝ) (θ : ℝ) :
    (cauchyRealPoly x).eval θ = ∏ i : Fin n, (1 + (x i - θ) ^ 2) := by
  rw [cauchyRealPoly, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one]; ring

private noncomputable def cauchyComplexPoly {n : ℕ} (x : Fin n → ℝ) : Polynomial ℂ :=
  ∏ i : Fin n, ((Polynomial.X - Polynomial.C (x i : ℂ)) ^ 2 + 1)

private lemma map_cauchyRealPoly_eq {n : ℕ} (x : Fin n → ℝ) :
    (cauchyRealPoly x).map Complex.ofRealHom = cauchyComplexPoly x := by
  rw [cauchyRealPoly, cauchyComplexPoly, Polynomial.map_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by simp [Complex.ofRealHom_eq_coe]

private lemma complex_quad_factor (a : ℝ) :
    (Polynomial.X - Polynomial.C (a : ℂ)) ^ 2 + 1 =
      (Polynomial.X - Polynomial.C ((a : ℂ) + Complex.I)) *
        (Polynomial.X - Polynomial.C ((a : ℂ) - Complex.I)) := by
  simp only [map_add, map_sub]
  have h1 : Polynomial.X - (Polynomial.C (a : ℂ) + Polynomial.C Complex.I) =
      (Polynomial.X - Polynomial.C (a : ℂ)) - Polynomial.C Complex.I := by ring
  have h2 : Polynomial.X - (Polynomial.C (a : ℂ) - Polynomial.C Complex.I) =
      (Polynomial.X - Polynomial.C (a : ℂ)) + Polynomial.C Complex.I := by ring
  rw [h1, h2, mul_comm, ← sq_sub_sq, ← map_pow, Complex.I_sq, map_neg, map_one, sub_neg_eq_add]

private lemma cauchyComplexPoly_eq_linear_prod {n : ℕ} (x : Fin n → ℝ) :
    cauchyComplexPoly x = ∏ i : Fin n,
      ((Polynomial.X - Polynomial.C ((x i : ℂ) + Complex.I)) *
        (Polynomial.X - Polynomial.C ((x i : ℂ) - Complex.I))) :=
  Finset.prod_congr rfl fun i _ ↦ complex_quad_factor (x i)

private lemma cauchyComplexPoly_ne_zero {n : ℕ} (x : Fin n → ℝ) : cauchyComplexPoly x ≠ 0 := by
  rw [← map_cauchyRealPoly_eq]; exact ((monic_cauchyRealPoly x).map Complex.ofRealHom).ne_zero

private lemma multiset_bind_singleton {α β : Type*} (m : Multiset α) (f : α → β) :
    m.bind (fun i ↦ ({f i} : Multiset β)) = m.map f := by
  induction m using Multiset.induction_on with | empty => simp | cons a s _ => simp

private lemma cauchyComplexPoly_upper_roots_re {n : ℕ} (x : Fin n → ℝ) :
    (((cauchyComplexPoly x).roots.filter (fun w : ℂ ↦ 0 < w.im)).map Complex.re) =
      (List.ofFn x : Multiset ℝ) := by
  rw [cauchyComplexPoly_eq_linear_prod]
  have hne : (∏ i : Fin n, ((Polynomial.X - Polynomial.C ((x i : ℂ) + Complex.I)) *
      (Polynomial.X - Polynomial.C ((x i : ℂ) - Complex.I)))) ≠ 0 := by
    rw [← cauchyComplexPoly_eq_linear_prod]; exact cauchyComplexPoly_ne_zero x
  rw [Polynomial.roots_prod _ _ hne, Multiset.filter_bind, Multiset.map_bind]
  have hterm : ∀ i : Fin n, ((((Polynomial.X - Polynomial.C ((x i : ℂ) + Complex.I)) *
      (Polynomial.X - Polynomial.C ((x i : ℂ) - Complex.I))).roots.filter
        (fun w : ℂ ↦ 0 < w.im)).map Complex.re) = {x i} := by
    intro i
    have hm1 := Polynomial.monic_X_sub_C ((x i : ℂ) + Complex.I)
    have hm2 := Polynomial.monic_X_sub_C ((x i : ℂ) - Complex.I)
    rw [Polynomial.roots_mul (hm1.mul hm2).ne_zero, Polynomial.roots_X_sub_C,
      Polynomial.roots_X_sub_C, Multiset.filter_add, Multiset.map_add]
    have hp : ({(x i : ℂ) + Complex.I} : Multiset ℂ).filter (fun w : ℂ ↦ 0 < w.im) =
        {(x i : ℂ) + Complex.I} := by rw [Multiset.filter_singleton]; simp
    have hm : ({(x i : ℂ) - Complex.I} : Multiset ℂ).filter (fun w : ℂ ↦ 0 < w.im) = 0 := by
      rw [Multiset.filter_singleton]; simp
    rw [hp, hm, Multiset.map_singleton, Multiset.map_zero, add_zero]; simp
  have hbind_eq : ((Finset.univ : Finset (Fin n)).val.bind fun i : Fin n ↦
        ((((Polynomial.X - Polynomial.C ((x i : ℂ) + Complex.I)) *
            (Polynomial.X - Polynomial.C ((x i : ℂ) - Complex.I))).roots.filter
          (fun w : ℂ ↦ 0 < w.im)).map Complex.re)) =
        (Finset.univ : Finset (Fin n)).val.bind fun i : Fin n ↦ ({x i} : Multiset ℝ) :=
    Multiset.bind_congr fun i _ ↦ hterm i
  rw [hbind_eq, multiset_bind_singleton]; simp [List.ofFn_eq_map]

/-- **Example 4.5 proportionality characterization (`ex:4.5`)**: two sample tuples in
`Fin n → ℝ` have equal order statistics if and only if they belong to the same full-parameter
proportionality locus of `cauchyLocationProdDensity n`. -/
theorem orderStats_eq_iff_mem_propLocusUniv_cauchyLocation (n : ℕ) (x y : Fin n → ℝ) :
    orderStats n x = orderStats n y ↔ y ∈ propLocusUniv (cauchyLocationProdDensity n) x := by
  constructor
  · intro hord
    obtain ⟨σ, rfl⟩ := orderStats_eq_iff_exists_perm.mp hord
    refine ⟨1, one_pos, fun θ _ ↦ ?_⟩
    rw [mul_one, cauchyLocationProdDensity_apply, cauchyLocationProdDensity_apply]
    congr 1; exact Equiv.prod_comp σ fun i ↦ 1 / (1 + (x i - θ) ^ 2)
  · rintro ⟨h, _, heq⟩
    have hpoly_eval : ∀ θ : ℝ,
        (cauchyRealPoly x).eval θ = (Polynomial.C h * cauchyRealPoly y).eval θ := by
      intro θ; have hdens := heq θ (Set.mem_univ θ)
      rw [cauchyLocationProdDensity_apply, cauchyLocationProdDensity_apply] at hdens
      have hpi_ne : Real.pi ^ (-(n : ℤ)) ≠ 0 := zpow_ne_zero _ Real.pi_ne_zero
      have hprod_inv : ∏ i : Fin n, (1 / (1 + (y i - θ) ^ 2)) =
          (∏ i : Fin n, (1 / (1 + (x i - θ) ^ 2))) * h := by
        apply mul_left_cancel₀ hpi_ne
        calc Real.pi ^ (-(n : ℤ)) * ∏ i : Fin n, (1 / (1 + (y i - θ) ^ 2))
            = (Real.pi ^ (-(n : ℤ)) * ∏ i : Fin n, (1 / (1 + (x i - θ) ^ 2))) * h := hdens
          _ = Real.pi ^ (-(n : ℤ)) * ((∏ i : Fin n, (1 / (1 + (x i - θ) ^ 2))) * h) := by ring
      have hx_ne : ∏ i : Fin n, (1 + (x i - θ) ^ 2) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ ↦ by positivity
      have hy_ne : ∏ i : Fin n, (1 + (y i - θ) ^ 2) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ ↦ by positivity
      simp only [one_div, Finset.prod_inv_distrib] at hprod_inv
      have hprod_eq : ∏ i : Fin n, (1 + (x i - θ) ^ 2) = h * ∏ i : Fin n, (1 + (y i - θ) ^ 2) := by
        have hmul := congrArg (fun r ↦
          (∏ i : Fin n, (1 + (x i - θ) ^ 2)) * (r * ∏ i : Fin n, (1 + (y i - θ) ^ 2))) hprod_inv
        rw [inv_mul_cancel₀ hy_ne, mul_one, mul_assoc, mul_comm h, ← mul_assoc,
          mul_inv_cancel₀ hx_ne, one_mul, mul_comm] at hmul; exact hmul
      rw [Polynomial.eval_mul, Polynomial.eval_C, eval_cauchyRealPoly, eval_cauchyRealPoly,
        hprod_eq]
    have hpoly_real : cauchyRealPoly x = Polynomial.C h * cauchyRealPoly y :=
      Polynomial.funext hpoly_eval
    have hh_eq_one : h = 1 := by
      have hlc := congrArg Polynomial.leadingCoeff hpoly_real
      rw [(monic_cauchyRealPoly x).leadingCoeff, Polynomial.leadingCoeff_mul,
        Polynomial.leadingCoeff_C, (monic_cauchyRealPoly y).leadingCoeff, mul_one] at hlc
      exact hlc.symm
    rw [hh_eq_one, map_one, one_mul] at hpoly_real
    have hpoly_complex : cauchyComplexPoly x = cauchyComplexPoly y := by
      rw [← map_cauchyRealPoly_eq, ← map_cauchyRealPoly_eq, hpoly_real]
    have hmset : (List.ofFn x : Multiset ℝ) = (List.ofFn y : Multiset ℝ) := by
      rw [← cauchyComplexPoly_upper_roots_re x, ← cauchyComplexPoly_upper_roots_re y, hpoly_complex]
    exact orderStats_eq_iff_multiset_eq.mpr hmset

/-- **Example 4.5 (`ex:4.5`)**: for an i.i.d. sample
$X_1, \dots, X_n \sim \mathrm{Cauchy}(\theta, 1)$ with $\theta \in \mathbb{R}$, the vector of order
statistics $(X_{(1)}, \dots, X_{(n)})$ is a minimal sufficient statistic. -/
theorem isMinimalSufficientStat_orderStats_cauchyLocation (n : ℕ) :
    IsMinimalSufficientStat (cauchyLocationModel n) (orderStats n) := by
  classical
  have _ : ∀ θ : ℝ, IsProbabilityMeasure (cauchyLocationModel n θ) :=
    isProbabilityMeasure_cauchyLocationModel n
  let Θ₀ : Set ℝ := Set.range ((↑) : ℚ → ℝ)
  have hΘ₀_ne : Θ₀.Nonempty := ⟨(0 : ℚ), Set.mem_range_self 0⟩
  have hΘ₀_cnt : Θ₀.Countable := Set.countable_range _
  have hlim_ae : ∀ θ : ℝ, ∃ θs : ℕ → ℝ, (∀ k, θs k ∈ Θ₀) ∧
      (∀ᵐ x ∂(volume : Measure (Fin n → ℝ)),
        ∃ l : ℝ, Tendsto (fun k ↦ cauchyLocationProdDensity n (θs k) x) atTop (nhds l)) ∧
      ∀ x : Fin n → ℝ, cauchyLocationProdDensity n θ x =
        @dite ℝ (∃ l : ℝ, Tendsto (fun k ↦ cauchyLocationProdDensity n (θs k) x) atTop (nhds l))
          (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0) := by
    intro θ
    have hex_ball : ∀ m : ℕ, ∃ q : ℚ, dist θ (q : ℝ) < 1 / ((m : ℝ) + 1) := fun m ↦ by
      have hmem : θ ∈ closure Θ₀ :=
        ((Rat.denseRange_cast (𝕜 := ℝ)).closure_eq : closure Θ₀ = Set.univ) ▸ Set.mem_univ θ
      obtain ⟨y, ⟨q, rfl⟩, hdist⟩ :=
        Metric.mem_closure_iff.mp hmem (1 / ((m : ℝ) + 1)) (by positivity)
      exact ⟨q, hdist⟩
    choose qs hqs_dist using hex_ball
    let θs : ℕ → ℝ := fun m ↦ (qs m : ℝ)
    have hqs : Tendsto θs atTop (nhds θ) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ ↦ dist_nonneg)
        (fun m ↦ by rw [dist_comm]; exact (hqs_dist m).le) tendsto_one_div_add_atTop_nhds_zero_nat
    have hpt : ∀ x : Fin n → ℝ, Tendsto (fun m ↦ cauchyLocationProdDensity n (θs m) x) atTop
        (nhds (cauchyLocationProdDensity n θ x)) := fun x ↦
      ((continuous_cauchyLocationProdDensity_param n x).tendsto θ).comp hqs
    refine ⟨θs, fun m ↦ Set.mem_range_self (qs m),
      Eventually.of_forall fun x ↦ ⟨_, hpt x⟩, fun x ↦ ?_⟩
    have hex : ∃ l : ℝ, Tendsto (fun m ↦ cauchyLocationProdDensity n (θs m) x) atTop (nhds l) :=
      ⟨_, hpt x⟩
    rw [dite_eq_left hex]; exact tendsto_nhds_unique (hpt x) (Classical.choose_spec hex)
  exact meth_3_2 (cauchyLocationModel n) volume (measurable_orderStats n)
    (isDensity_cauchyLocationProdDensity n) hΘ₀_ne hΘ₀_cnt hlim_ae
    (orderStats_eq_iff_mem_propLocusUniv_cauchyLocation n)

end Example45

/-! ### Example 4.6: Curved Normal Model via Exponential-Family Method 3.3 -/

section Example46

private noncomputable def curvedNormalVar (k : ℝ) (hk : 0 < k) (θ : Set.Ioi (0 : ℝ)) : NNReal :=
  ⟨k * θ.1 ^ 2, mul_nonneg hk.le (sq_nonneg θ.1)⟩

private lemma curvedNormalVar_ne_zero (k : ℝ) (hk : 0 < k) (θ : Set.Ioi (0 : ℝ)) :
    curvedNormalVar k hk θ ≠ 0 := fun h0 ↦
  (mul_pos hk (sq_pos_of_pos θ.2)).ne' (congrArg NNReal.toReal h0)

/-- The $n$-fold i.i.d. curved normal statistical model $N(\theta, k\theta^2)^{\otimes n}$ for
known variance-to-mean-squared ratio `k > 0` and parameter `θ ∈ Set.Ioi (0 : ℝ)`. -/
@[expose] noncomputable def curvedNormalModel (k : ℝ) (hk : 0 < k) (n : ℕ) :
    Set.Ioi (0 : ℝ) → Measure (Fin n → ℝ) :=
  iidSampleLaw n (fun θ ↦ gaussianReal θ.1 ⟨k * θ.1 ^ 2, mul_nonneg hk.le (sq_nonneg θ.1)⟩)

/-- Definitional unfolding of `curvedNormalModel`. -/
theorem curvedNormalModel_def (k : ℝ) (hk : 0 < k) (n : ℕ) :
    curvedNormalModel k hk n = iidSampleLaw n
      (fun θ ↦ gaussianReal θ.1 ⟨k * θ.1 ^ 2, mul_nonneg hk.le (sq_nonneg θ.1)⟩) := rfl

/-- Evaluation of `curvedNormalModel`. -/
@[simp, grind =]
theorem curvedNormalModel_apply (k : ℝ) (hk : 0 < k) (n : ℕ) (θ : Set.Ioi (0 : ℝ)) :
    curvedNormalModel k hk n θ = Measure.pi
      (fun _ : Fin n ↦ gaussianReal θ.1 ⟨k * θ.1 ^ 2, mul_nonneg hk.le (sq_nonneg θ.1)⟩) := rfl

/-- Each measure `curvedNormalModel k hk n θ` is a probability measure. -/
theorem isProbabilityMeasure_curvedNormalModel (k : ℝ) (hk : 0 < k) (n : ℕ)
    (θ : Set.Ioi (0 : ℝ)) : IsProbabilityMeasure (curvedNormalModel k hk n θ) := by
  rw [curvedNormalModel_apply]
  have _ : ∀ i : Fin n, IsProbabilityMeasure
      (gaussianReal θ.1 (⟨k * θ.1 ^ 2, mul_nonneg hk.le (sq_nonneg θ.1)⟩ : NNReal)) :=
    fun _ ↦ ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _
  infer_instance

/-- The exponential-family joint Lebesgue density of $N(\theta, k\theta^2)^{\otimes n}$ on
`Fin n → ℝ`. -/
@[expose] noncomputable def curvedNormalProdDensity (k : ℝ) (n : ℕ) (θ : Set.Ioi (0 : ℝ))
    (x : Fin n → ℝ) : ℝ :=
  (Real.exp (-(n : ℝ) / (2 * k)) / (2 * Real.pi * k) ^ ((n : ℝ) / 2)) *
    Real.exp ((1 / (k * θ.1)) * (∑ i, x i) -
      (1 / (2 * k * θ.1 ^ 2)) * (∑ i, (x i) ^ 2) - (n : ℝ) * Real.log θ.1)

/-- Definitional unfolding of `curvedNormalProdDensity`. -/
theorem curvedNormalProdDensity_def (k : ℝ) (n : ℕ) (θ : Set.Ioi (0 : ℝ)) :
    curvedNormalProdDensity k n θ = fun x : Fin n → ℝ ↦
      (Real.exp (-(n : ℝ) / (2 * k)) / (2 * Real.pi * k) ^ ((n : ℝ) / 2)) *
        Real.exp ((1 / (k * θ.1)) * (∑ i, x i) -
          (1 / (2 * k * θ.1 ^ 2)) * (∑ i, (x i) ^ 2) - (n : ℝ) * Real.log θ.1) := rfl

/-- Evaluation of `curvedNormalProdDensity`. -/
@[simp, grind =]
theorem curvedNormalProdDensity_apply (k : ℝ) (n : ℕ) (θ : Set.Ioi (0 : ℝ)) (x : Fin n → ℝ) :
    curvedNormalProdDensity k n θ x =
      (Real.exp (-(n : ℝ) / (2 * k)) / (2 * Real.pi * k) ^ ((n : ℝ) / 2)) *
        Real.exp ((1 / (k * θ.1)) * (∑ i, x i) -
          (1 / (2 * k * θ.1 ^ 2)) * (∑ i, (x i) ^ 2) - (n : ℝ) * Real.log θ.1) := rfl

private lemma curvedNormalProdDensity_eq_prod_gaussianPDFReal (k : ℝ) (hk : 0 < k) (n : ℕ)
    (θ : Set.Ioi (0 : ℝ)) (x : Fin n → ℝ) :
    curvedNormalProdDensity k n θ x =
      ∏ i : Fin n, gaussianPDFReal θ.1 (curvedNormalVar k hk θ) (x i) := by
  have hθ : 0 < θ.1 := θ.2; have hpi : 0 < Real.pi := Real.pi_pos
  have hprod_pdf : (∏ i : Fin n, gaussianPDFReal θ.1 (curvedNormalVar k hk θ) (x i)) =
      ((Real.sqrt (2 * Real.pi * (k * θ.1 ^ 2)))⁻¹) ^ n *
        Real.exp (∑ i : Fin n, -(x i - θ.1) ^ 2 / (2 * (k * θ.1 ^ 2))) := by
    simp_rw [gaussianPDFReal_def]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Real.exp_sum]; rfl
  have hsqrt : Real.sqrt (2 * Real.pi * (k * θ.1 ^ 2)) = Real.sqrt (2 * Real.pi * k) * θ.1 := by
    have hmul : 2 * Real.pi * (k * θ.1 ^ 2) = (2 * Real.pi * k) * θ.1 ^ 2 := by ring
    rw [hmul, Real.sqrt_mul (by positivity), Real.sqrt_sq hθ.le]
  have hrpow_sqrt :
      ((Real.sqrt (2 * Real.pi * k))⁻¹) ^ n = ((2 * Real.pi * k) ^ ((n : ℝ) / 2))⁻¹ := by
    have hbase : (2 * Real.pi * k) ^ ((n : ℝ) / 2) = (Real.sqrt (2 * Real.pi * k)) ^ n := by
      have hdiv : (n : ℝ) / 2 = (1 / 2 : ℝ) * (n : ℝ) := by ring
      rw [hdiv, Real.rpow_mul (by positivity), ← Real.sqrt_eq_rpow, Real.rpow_natCast]
    rw [hbase, inv_pow]
  have hrpow_θ : (θ.1⁻¹) ^ n = Real.exp (-(n : ℝ) * Real.log θ.1) := by
    have h1 : Real.exp (-(n : ℝ) * Real.log θ.1) = θ.1 ^ (-(n : ℝ)) := by
      rw [Real.rpow_def_of_pos hθ, mul_comm]
    rw [h1, Real.rpow_neg hθ.le, Real.rpow_natCast, inv_pow]
  have hsum_exp : (∑ i : Fin n, -(x i - θ.1) ^ 2 / (2 * (k * θ.1 ^ 2))) = (-(n : ℝ) / (2 * k)) +
      ((1 / (k * θ.1)) * (∑ i, x i) - (1 / (2 * k * θ.1 ^ 2)) * (∑ i, (x i) ^ 2)) := by
    have hterm : ∀ i : Fin n, -(x i - θ.1) ^ 2 / (2 * (k * θ.1 ^ 2)) = (-(1 / (2 * k))) +
        ((1 / (k * θ.1)) * x i - (1 / (2 * k * θ.1 ^ 2)) * (x i) ^ 2) := by
      intro i; have hk_ne : k ≠ 0 := hk.ne'; have hθ_ne : θ.1 ≠ 0 := hθ.ne'; field_simp; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]; ring
  rw [hprod_pdf, hsqrt, mul_inv, mul_pow, hrpow_sqrt, hrpow_θ, hsum_exp, Real.exp_add,
    curvedNormalProdDensity_apply]
  have hexp_sub : Real.exp ((1 / (k * θ.1)) * (∑ i, x i) -
          (1 / (2 * k * θ.1 ^ 2)) * (∑ i, (x i) ^ 2) - (n : ℝ) * Real.log θ.1) =
        Real.exp ((1 / (k * θ.1)) * (∑ i, x i) -
            (1 / (2 * k * θ.1 ^ 2)) * (∑ i, (x i) ^ 2)) *
          Real.exp (-(n : ℝ) * Real.log θ.1) := by rw [← Real.exp_add]; congr 1; ring
  rw [hexp_sub, div_eq_mul_inv]; ring

private lemma curvedNormalProdDensity_pos (k : ℝ) (hk : 0 < k) (n : ℕ)
    (θ : Set.Ioi (0 : ℝ)) (x : Fin n → ℝ) : 0 < curvedNormalProdDensity k n θ x := by
  rw [curvedNormalProdDensity_eq_prod_gaussianPDFReal k hk n θ x]
  exact Finset.prod_pos fun i _ ↦
    gaussianPDFReal_pos θ.1 (curvedNormalVar k hk θ) (x i) (curvedNormalVar_ne_zero k hk θ)

private lemma measurable_curvedNormalProdDensity (k : ℝ) (hk : 0 < k) (n : ℕ)
    (θ : Set.Ioi (0 : ℝ)) : Measurable (curvedNormalProdDensity k n θ) := by
  have hfun : curvedNormalProdDensity k n θ = fun x : Fin n → ℝ ↦
      ∏ i : Fin n, gaussianPDFReal θ.1 (curvedNormalVar k hk θ) (x i) :=
    funext (curvedNormalProdDensity_eq_prod_gaussianPDFReal k hk n θ)
  rw [hfun]; exact Finset.measurable_prod Finset.univ fun i _ ↦
    (measurable_gaussianPDFReal θ.1 (curvedNormalVar k hk θ)).comp (measurable_pi_apply i)

/-- `curvedNormalProdDensity k n θ` is a valid Lebesgue density of `curvedNormalModel k hk n θ`. -/
theorem isDensity_curvedNormalProdDensity (k : ℝ) (hk : 0 < k) (n : ℕ) (θ : Set.Ioi (0 : ℝ)) :
    IsDensity (curvedNormalModel k hk n θ) (volume : Measure (Fin n → ℝ))
      (curvedNormalProdDensity k n θ) := by
  refine ⟨measurable_curvedNormalProdDensity k hk n θ,
    fun x ↦ (curvedNormalProdDensity_pos k hk n θ x).le, ?_⟩
  have hv_ne := curvedNormalVar_ne_zero k hk θ
  have hfac : (fun _ : Fin n ↦ gaussianReal θ.1 (curvedNormalVar k hk θ)) =
      fun _ : Fin n ↦ volume.withDensity (gaussianPDF θ.1 (curvedNormalVar k hk θ)) := by
    ext1 i; exact gaussianReal_of_var_ne_zero θ.1 hv_ne
  have _ : IsProbabilityMeasure
      (volume.withDensity (gaussianPDF θ.1 (curvedNormalVar k hk θ))) := by
    rw [← gaussianReal_of_var_ne_zero θ.1 hv_ne]; infer_instance
  rw [curvedNormalModel_apply]
  change Measure.pi (fun _ : Fin n ↦ gaussianReal θ.1 (curvedNormalVar k hk θ)) = _
  rw [hfac, TauCeti.pi_withDensity (fun _ : Fin n ↦ (volume : Measure ℝ))
      (fun _ ↦ measurable_gaussianPDF θ.1 (curvedNormalVar k hk θ)), ← volume_pi]
  refine withDensity_congr_ae (Eventually.of_forall fun x ↦ ?_); dsimp only
  rw [curvedNormalProdDensity_eq_prod_gaussianPDFReal k hk n θ x]; dsimp [gaussianPDF]
  rw [ENNReal.ofReal_prod_of_nonneg
    (fun i _ ↦ gaussianPDFReal_nonneg θ.1 (curvedNormalVar k hk θ) (x i))]

/-- The two-dimensional sufficient statistic $(\sum_{i=1}^n X_i, \sum_{i=1}^n X_i^2)$ on
`Fin n → ℝ`. -/
@[expose] def curvedNormalStat (n : ℕ) (x : Fin n → ℝ) : Fin 2 → ℝ := ![∑ i, x i, ∑ i, (x i) ^ 2]

/-- Definitional unfolding of `curvedNormalStat`. -/
theorem curvedNormalStat_def (n : ℕ) :
    curvedNormalStat n = fun x : Fin n → ℝ ↦ ![∑ i, x i, ∑ i, (x i) ^ 2] := rfl

/-- Evaluation of `curvedNormalStat`. -/
@[simp, grind =]
theorem curvedNormalStat_apply (n : ℕ) (x : Fin n → ℝ) :
    curvedNormalStat n x = ![∑ i, x i, ∑ i, (x i) ^ 2] := rfl

private lemma measurable_curvedNormalStat (n : ℕ) : Measurable (curvedNormalStat n) := by
  refine measurable_pi_iff.mpr fun j ↦ ?_; fin_cases j
  · exact Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i
  · exact Finset.measurable_sum Finset.univ fun i _ ↦ (measurable_pi_apply i).pow_const 2

private lemma curvedNormal_affine_indep {k : ℝ} (hk : 0 < k) (a₀ : ℝ) (a : Fin 2 → ℝ)
    (h : ∀ θ : Set.Ioi (0 : ℝ),
      ∑ i : Fin 2, a i * (![1 / (k * θ.1), -1 / (2 * k * θ.1 ^ 2)] : Fin 2 → ℝ) i = a₀) :
    a₀ = 0 ∧ ∀ i : Fin 2, a i = 0 := by
  let q : Polynomial ℝ := Polynomial.C (2 * k * a₀) * Polynomial.X ^ 2 +
    Polynomial.C (-2 * a 0) * Polynomial.X + Polynomial.C (a 1)
  have hq_eval : ∀ t ∈ Set.Ioi (0 : ℝ), q.eval t = 0 := by
    intro t ht; have hθ := h ⟨t, ht⟩
    rw [Fin.sum_univ_two] at hθ; simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hθ
    have hk_ne : k ≠ 0 := hk.ne'; have ht_ne : t ≠ 0 := ht.ne'
    have hmul := congrArg (fun r ↦ r * (2 * k * t ^ 2)) hθ
    have hsimp : (a 0 * (1 / (k * t)) + a 1 * (-1 / (2 * k * t ^ 2))) * (2 * k * t ^ 2) =
        2 * a 0 * t - a 1 := by field_simp; ring
    rw [hsimp] at hmul; simp only [q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]; linarith
  have hq_zero : q = 0 := by
    by_contra hne; have hfin : (q.roots.toFinset : Set ℝ).Finite := Finset.finite_toSet _
    have hsub : Set.Ioi (0 : ℝ) ⊆ (q.roots.toFinset : Set ℝ) := fun t ht ↦ by
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot]
      exact hq_eval t ht
    exact (Set.Ioi_infinite (0 : ℝ)) (hfin.subset hsub)
  have hc2 : q.coeff 2 = 0 := by rw [hq_zero, Polynomial.coeff_zero]
  have hc1 : q.coeff 1 = 0 := by rw [hq_zero, Polynomial.coeff_zero]
  have hc0 : q.coeff 0 = 0 := by rw [hq_zero, Polynomial.coeff_zero]
  simp only [q, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C] at hc2 hc1 hc0
  norm_num at hc2 hc1 hc0
  refine ⟨hc2.resolve_left hk.ne', fun i ↦ ?_⟩
  fin_cases i
  · exact hc1
  · exact hc0

/-- **Example 4.6 (`ex:4.6`)**: for an i.i.d. curved normal sample
$X_1, \dots, X_n \sim N(\theta, k\theta^2)$ with $\theta > 0$ and known $k > 0$, the statistic
$(\sum_{i=1}^n X_i, \sum_{i=1}^n X_i^2)$ is minimal sufficient. -/
theorem isMinimalSufficientStat_curvedNormalStat (k : ℝ) (hk : 0 < k) (n : ℕ) :
    IsMinimalSufficientStat (curvedNormalModel k hk n) (curvedNormalStat n) := by
  have hΘ : Nonempty (Set.Ioi (0 : ℝ)) := ⟨⟨1, zero_lt_one⟩⟩
  have _ : ∀ θ : Set.Ioi (0 : ℝ), IsProbabilityMeasure (curvedNormalModel k hk n θ) :=
    isProbabilityMeasure_curvedNormalModel k hk n
  let η : Set.Ioi (0 : ℝ) → Fin 2 → ℝ := fun θ ↦ ![1 / (k * θ.1), -1 / (2 * k * θ.1 ^ 2)]
  let B : Set.Ioi (0 : ℝ) → ℝ := fun θ ↦ (n : ℝ) * Real.log θ.1
  let h : (Fin n → ℝ) → ℝ :=
    fun _ ↦ Real.exp (-(n : ℝ) / (2 * k)) / (2 * Real.pi * k) ^ ((n : ℝ) / 2)
  have hh_meas : Measurable h := measurable_const
  have hh_nn : ∀ x : Fin n → ℝ, 0 ≤ h x := fun _ ↦ by
    dsimp only [h]; have hpi : 0 < Real.pi := Real.pi_pos; positivity
  have hfac : ∀ θ : Set.Ioi (0 : ℝ),
      curvedNormalProdDensity k n θ =ᵐ[volume]
        fun x ↦ Real.exp ((∑ i : Fin 2, η θ i * curvedNormalStat n x i) - B θ) * h x := by
    intro θ; refine Eventually.of_forall fun x ↦ ?_
    rw [curvedNormalProdDensity_apply]; dsimp only [η, B, h]
    rw [Fin.sum_univ_two, curvedNormalStat_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; rw [mul_comm]; congr 2; ring
  exact meth_3_3 (curvedNormalModel k hk n) volume hΘ
    (isDensity_curvedNormalProdDensity k hk n) 2 η B (curvedNormalStat n)
    (measurable_curvedNormalStat n) h hh_meas hh_nn hfac (curvedNormal_affine_indep hk)

end Example46

end Papers.arxiv_2603_10288
