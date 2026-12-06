module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Barquero-Sanchez, Jack Heimrath,
   Bernd Sing, Nicolás Sirolli, Caylee Spivey, Michael Wijaya, "The distribution of $k$-free
   ideals in ray class groups", arXiv:2608.13509, https://arxiv.org/abs/2608.13509. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.UniqueFactorizationDomain.Moebius
public import PaperLib.NumberTheory.NumberField.LandauIdealCount
public import Papers.arxiv_2608_13509.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.AbelSummation
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convolution.Analytic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Estimates
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Restrict
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Moebius

/-!
# Partial Summation Estimates, Möbius Dirichlet Series, and Uniform Product Bounds

This module formalizes the analytic partial-summation bounds on bounded-norm ideals prime to a
modulus $\mathfrak{m}$, the truncated Möbius Dirichlet series approximation to
$\zeta_K(s; \mathfrak{m})^{-1}$, the uniform $r$-fold product asymptotic for ray-class ideal
counting functions, and the Landau--Narkiewicz ideal-counting asymptotic for `arXiv:2608.13509`.

All partial-summation estimates, Möbius series evaluations, tail bounds, general uniform product
estimates, and `deltaModulus_eq_landauRayExponent` are proved under standard Lean axioms. The
improved ordinary and narrow ideal-class bound `thm_landau_asymptotic_formula` and the unified
ray-class bounds `isBigO_idealCountRayClass_sub_deltaModulus` and
`exists_uniform_bound_prod_idealCountRayClass_deltaModulus` invoke the Landau--Narkiewicz
theorem `PaperLib.NumberField.landau_narkiewicz_rayClassIdealCountingFunction_sub` (proved under
standard Lean axioms).

## Main declarations

* `sum_rpow_neg_eq_add_integral`, `exists_bound_sum_rpow_neg_lt_one`,
  `exists_bound_sum_rpow_neg_eq_one`, `exists_bound_sum_rpow_neg_gt_one`,
  `lem_sum_rpow_neg_lt_one`, `lem_sum_rpow_neg_eq_one`, `lem_sum_rpow_neg_gt_one`: Abel partial
  summation identity and three-regime bounds ($0 \le s < 1$, $s = 1$, $s > 1$) for
  $\sum_{\mathfrak{a} \in \mathcal{I}_K^{\mathfrak{m}}(T)} \mathrm{N}(\mathfrak{a})^{-s}$.
* `summable_moebius_div_rpow`, `tsum_moebius_div_rpow`, `exists_bound_sum_moebius_sub`,
  `lem_sum_moebius_to_dedekindZeta`: absolute convergence, Dirichlet convolution identity with
  $\zeta_K(s)^{-1} \prod_{\mathfrak{p} \mid \mathfrak{m}_0}
  (1 - \mathrm{N}(\mathfrak{p})^{-s})^{-1}$, and $O(T^{1 - s})$ tail estimate when $s > 1$.
* `exists_uniform_bound_idealCountRayClass_sub`, `exists_uniform_bound_prod_idealCountRayClass`:
  uniform upgrade over all ray classes and $r$-fold product asymptotic for any $0 < \delta \le 1$.
* `deltaModulus_eq_landauRayExponent`, `thm_landau_asymptotic_formula`,
  `isBigO_idealCountRayClass_sub_deltaModulus`,
  `exists_uniform_bound_prod_idealCountRayClass_deltaModulus`: bridge to
  `PaperLib.NumberField.landauRayExponent`, Landau--Narkiewicz asymptotic formula, and unified
  bounds.

## Source correspondence

* `ideals-in-ray-classes.tex` (`arXiv:2608.13509`):
  * Section 2.3, Theorem 2.5(ii) (`\label{thm:ideal-counting-admissible-exponents}`,
    `\label{eqn:ideal-counting-asymptotic-for-ray-classes-improved}`):
    `thm_landau_asymptotic_formula`.
  * Section 3, Lemma 3.5 (`\label{lem:several-cases-estimation}`, `\label{eqn:H-linear-bound}`,
    `\label{eqn:partial-summation-ideal-sum}`): `sum_rpow_neg_eq_add_integral`,
    `exists_bound_sum_rpow_neg_lt_one`, `exists_bound_sum_rpow_neg_eq_one`,
    `exists_bound_sum_rpow_neg_gt_one`, `lem_sum_rpow_neg_lt_one`, `lem_sum_rpow_neg_eq_one`,
    `lem_sum_rpow_neg_gt_one`.
  * Section 3, Lemma 3.6 (`\label{lem:finite-sum-with-moebius-to-dedekind-zeta}`):
    `summable_moebius_div_rpow`, `tsum_moebius_div_rpow`, `exists_bound_sum_moebius_sub`,
    `lem_sum_moebius_to_dedekindZeta`.
  * Section 3, Equations (3.7) and (3.9) (`\label{eqn:unified-ideal-counting}`,
    `\label{eqn:product-H-asymptotic-unified}`): `deltaModulus_eq_landauRayExponent`,
    `isBigO_idealCountRayClass_sub_deltaModulus`, `exists_uniform_bound_idealCountRayClass_sub`,
    `exists_uniform_bound_prod_idealCountRayClass`,
    `exists_uniform_bound_prod_idealCountRayClass_deltaModulus`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2608_13509

open Asymptotics Filter IsDedekindDomain MeasureTheory NumberField
open TauCeti TauCeti.GlobalNumberFields TauCeti.LFunctions
open scoped nonZeroDivisors NumberField Topology

/-! ### 1. Linear Ideal-Count Bounds and Partial Summation for Norm Powers -/

private noncomputable def toNonZeroIdeal {K : Type*} [Field K] [NumberField K] {𝔪 : Modulus K}
    (𝔞 : integralIdealsPrimeTo 𝔪) : (Ideal (𝓞 K))⁰ :=
  ⟨𝔞.1, mem_nonZeroDivisors_of_ne_zero
    (NumberFieldArithmetic.mem_integralIdealsAway_iff.mp 𝔞.2).1⟩

private theorem toNonZeroIdeal_injective {K : Type*} [Field K] [NumberField K] {𝔪 : Modulus K} :
    Function.Injective (toNonZeroIdeal (𝔪 := 𝔪)) :=
  fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : (Ideal (𝓞 K))⁰ → Ideal (𝓞 K)) h)

private theorem one_le_absNorm_primeTo {K : Type*} [Field K] [NumberField K] {𝔪 : Modulus K}
    (𝔞 : integralIdealsPrimeTo 𝔪) : (1 : ℝ) ≤ (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ) :=
  one_le_absNorm_real_of_nonZeroDivisors (toNonZeroIdeal 𝔞)

private theorem absNorm_primeTo_pos {K : Type*} [Field K] [NumberField K] {𝔪 : Modulus K}
    (𝔞 : integralIdealsPrimeTo 𝔪) : (0 : ℝ) < (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ) :=
  zero_lt_one.trans_le (one_le_absNorm_primeTo 𝔞)

private theorem normLE_primeTo_eq {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K) (T : ℝ) :
    normLE (fun 𝔞 : integralIdealsPrimeTo 𝔪 ↦ Ideal.absNorm (𝔞 : Ideal (𝓞 K))) T =
      idealsPrimeToBounded 𝔪 T := by
  ext 𝔞; rw [mem_normLE, mem_idealsPrimeToBounded_iff]

private theorem summatory_one_primeTo_eq {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K)
    (T : ℝ) :
    summatory (fun 𝔞 : integralIdealsPrimeTo 𝔪 ↦ Ideal.absNorm (𝔞 : Ideal (𝓞 K)))
        (fun _ ↦ (1 : ℝ)) T = (idealCountPrimeTo 𝔪 T : ℝ) := by
  rw [summatory_apply, normLE_primeTo_eq, Finset.sum_const, nsmul_eq_mul, mul_one,
    idealCountPrimeTo_def]

private theorem summatory_rpow_neg_primeTo_eq {K : Type*} [Field K] [NumberField K]
    (𝔪 : Modulus K) (s T : ℝ) :
    summatory (fun 𝔞 : integralIdealsPrimeTo 𝔪 ↦ Ideal.absNorm (𝔞 : Ideal (𝓞 K)))
        (fun 𝔞 ↦ (1 : ℝ) * (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ) ^ (-s)) T =
      ∑ 𝔞 ∈ idealsPrimeToBounded 𝔪 T, ((Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ) ^ s)⁻¹ := by
  rw [summatory_apply, normLE_primeTo_eq]
  exact Finset.sum_congr rfl fun 𝔞 _ ↦ by rw [one_mul, Real.rpow_neg (Nat.cast_nonneg _)]

private theorem exists_linear_bound_idealCountPrimeTo {K : Type*} [Field K] [NumberField K]
    (𝔪 : Modulus K) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T → (idealCountPrimeTo 𝔪 T : ℝ) ≤ C * T := by
  obtain ⟨B⟩ := idealCount_linearBounds K
  refine ⟨B.upper, B.upper_pos, fun T hT ↦ ?_⟩
  have hle : idealCountPrimeTo 𝔪 T ≤ idealCount K T := by
    rw [idealCountPrimeTo_def, idealCount_def]
    refine Finset.card_le_card_of_injOn toNonZeroIdeal (fun 𝔞 h𝔞 ↦ Finset.mem_coe.mpr
      (mem_idealsBounded_iff.mpr (mem_idealsPrimeToBounded_iff.mp (Finset.mem_coe.mp h𝔞))))
      fun _ _ _ _ h ↦ toNonZeroIdeal_injective h
  exact (Nat.cast_le.mpr hle).trans (idealCount_eq_natCard K T ▸ B.card_le T hT)

private theorem deriv_rpow_neg_on_Icc (s : ℝ) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (fun t : ℝ ↦ -s * t ^ (-s - 1)) (Set.Icc a b) ∧
      (∀ t ∈ Set.Icc a b, DifferentiableAt ℝ (fun u : ℝ ↦ u ^ (-s)) t) ∧
      IntegrableOn (deriv fun u : ℝ ↦ u ^ (-s)) (Set.Icc a b) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ -s * t ^ (-s - 1)) (Set.Icc a b) := fun t ht ↦
    ((Real.continuousAt_rpow_const _ _ (Or.inl (by linarith [ht.1]))).const_mul
      _).continuousWithinAt
  refine ⟨hcont, fun t ht ↦
    (Real.hasDerivAt_rpow_const (Or.inl (by linarith [ht.1]))).differentiableAt, ?_⟩
  rw [Real.deriv_rpow_const']; exact hcont.integrableOn_Icc

/-- Partial summation identity expressing $\sum_{\mathfrak{a} \in \mathcal{I}_K^{\mathfrak{m}}(T)}
\mathrm{N}(\mathfrak{a})^{-s}$ via $\mathcal{H}_K^{\mathfrak{m}}(T) / T^s$ and the integral of
$\mathcal{H}_K^{\mathfrak{m}}(t) / t^{s + 1}$ over $(1, T]$. -/
theorem sum_rpow_neg_eq_add_integral {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K)
    (s : ℝ) {T : ℝ} (hT : 1 ≤ T) :
    (∑ 𝔞 ∈ idealsPrimeToBounded 𝔪 T, ((Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ) ^ s)⁻¹) =
      (idealCountPrimeTo 𝔪 T : ℝ) / T ^ s +
        s * ∫ t in Set.Ioc 1 T, (idealCountPrimeTo 𝔪 t : ℝ) / t ^ (s + 1) := by
  let N𝔪 : integralIdealsPrimeTo 𝔪 → ℕ := fun 𝔞 ↦ Ideal.absNorm (𝔞 : Ideal (𝓞 K))
  obtain ⟨_, hdiff, hint⟩ := deriv_rpow_neg_on_Icc s (b := T) zero_lt_one
  have hab := summatory_mul_eq_sub_integral_mul_of_le N𝔪 one_le_absNorm_primeTo
    (fun _ ↦ (1 : ℝ)) T hdiff hint
  rw [summatory_rpow_neg_primeTo_eq, summatory_one_primeTo_eq, Real.deriv_rpow_const'] at hab
  have hbdry : T ^ (-s) * (idealCountPrimeTo 𝔪 T : ℝ) = (idealCountPrimeTo 𝔪 T : ℝ) / T ^ s := by
    rw [Real.rpow_neg (zero_le_one.trans hT), inv_mul_eq_div]
  have hcongr : ∫ t in Set.Ioc 1 T, -s * t ^ (-s - 1) * summatory N𝔪 (fun _ ↦ (1 : ℝ)) t =
      ∫ t in Set.Ioc 1 T, (-s) * ((idealCountPrimeTo 𝔪 t : ℝ) / t ^ (s + 1)) :=
    setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
      rw [summatory_one_primeTo_eq, show -s - 1 = -(s + 1) by ring,
        Real.rpow_neg (zero_le_one.trans ht.1.le)]; ring
  rw [hab, hbdry, hcongr, integral_const_mul, neg_mul, sub_neg_eq_add]

/-- Explicit upper bound for $\sum_{\mathfrak{a} \in \mathcal{I}_K^{\mathfrak{m}}(T)}
\mathrm{N}(\mathfrak{a})^{-s}$ on $T \ge 1$ when $0 \le s < 1$. -/
theorem exists_bound_sum_rpow_neg_lt_one {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 1 ≤ T →
      (∑ 𝔞 ∈ idealsPrimeToBounded 𝔪 T, ((Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ) ^ s)⁻¹) ≤
        C * T ^ (1 - s) := by
  obtain ⟨C, hC0, hC⟩ := exists_linear_bound_idealCountPrimeTo 𝔪
  have h1s : 0 < 1 - s := sub_pos.mpr hs1
  refine ⟨C / (1 - s), div_nonneg hC0.le h1s.le, fun T hT ↦ ?_⟩
  have hle := summatory_mul_rpow_neg_le
    (fun 𝔞 : integralIdealsPrimeTo 𝔪 ↦ Ideal.absNorm (𝔞 : Ideal (𝓞 K)))
    one_le_absNorm_primeTo (fun _ ↦ (1 : ℝ)) hs0 hs1.ne' hT
    fun t ht ↦ by rw [summatory_one_primeTo_eq, Real.rpow_one]; exact hC t ht.1
  rw [summatory_rpow_neg_primeTo_eq] at hle
  have hnonneg : 0 ≤ s * C / (1 - s) := div_nonneg (mul_nonneg hs0 hC0.le) h1s.le
  have hident : C * T ^ (1 - s) + s * C * ((T ^ (1 - s) - 1) / (1 - s)) =
      C / (1 - s) * T ^ (1 - s) - s * C / (1 - s) := by field_simp [h1s.ne']; ring
  linarith

/-- Explicit upper bound for $\sum_{\mathfrak{a} \in \mathcal{I}_K^{\mathfrak{m}}(T)}
\mathrm{N}(\mathfrak{a})^{-1}$ on $T \ge 2$ at the harmonic exponent $s = 1$. -/
theorem exists_bound_sum_rpow_neg_eq_one {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 2 ≤ T →
      (∑ 𝔞 ∈ idealsPrimeToBounded 𝔪 T, (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ)⁻¹) ≤
        C * Real.log T := by
  obtain ⟨C, hC0, hC⟩ := exists_linear_bound_idealCountPrimeTo 𝔪
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨C * ((Real.log 2)⁻¹ + 1), by positivity, fun T hT ↦ ?_⟩
  have hT1 : 1 ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  have hsum : (∑ 𝔞 ∈ idealsPrimeToBounded 𝔪 T, (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ)⁻¹) =
      (idealCountPrimeTo 𝔪 T : ℝ) / T +
        ∫ t in Set.Ioc 1 T, (idealCountPrimeTo 𝔪 t : ℝ) / t ^ (2 : ℝ) := by
    have h := sum_rpow_neg_eq_add_integral 𝔪 1 hT1
    norm_num [Real.rpow_one] at h; simpa [Real.rpow_one] using h
  have hbdry : (idealCountPrimeTo 𝔪 T : ℝ) / T ≤ C := (div_le_iff₀ hT0).mpr (hC T hT1)
  have hint_lhs : IntegrableOn (fun t : ℝ ↦ (idealCountPrimeTo 𝔪 t : ℝ) / t ^ (2 : ℝ))
      (Set.Ioc 1 T) := by
    let N𝔪 : integralIdealsPrimeTo 𝔪 → ℕ := fun 𝔞 ↦ Ideal.absNorm (𝔞 : Ideal (𝓞 K))
    have hcont : ContinuousOn (fun t : ℝ ↦ (t ^ (2 : ℝ))⁻¹) (Set.Icc 1 T) := fun t ht ↦
      ((Real.continuousAt_rpow_const _ _ (Or.inl (by linarith [ht.1]))).inv₀
        (ne_of_gt (Real.rpow_pos_of_pos (by linarith [ht.1]) _))).continuousWithinAt
    refine ((integrableOn_mul_summatory N𝔪 (fun _ ↦ (1 : ℝ)) hcont.integrableOn_Icc).mono_set
      Set.Ioc_subset_Icc_self).congr_fun (fun t _ ↦ ?_) measurableSet_Ioc
    dsimp only; rw [summatory_one_primeTo_eq, inv_mul_eq_div]
  have hint_rhs : IntegrableOn (fun t : ℝ ↦ C * t⁻¹) (Set.Ioc 1 T) :=
    (ContinuousOn.integrableOn_Icc fun t ht ↦
      ((continuousAt_inv₀ (by linarith [ht.1])).const_mul C).continuousWithinAt).mono_set
      Set.Ioc_subset_Icc_self
  have hmono : ∫ t in Set.Ioc 1 T, (idealCountPrimeTo 𝔪 t : ℝ) / t ^ (2 : ℝ) ≤
      ∫ t in Set.Ioc 1 T, C * t⁻¹ := by
    refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioc fun t ht ↦ ?_
    have ht0 : 0 < t := zero_lt_one.trans ht.1
    rw [Real.rpow_two, sq, div_le_iff₀ (mul_pos ht0 ht0)]
    exact (hC t ht.1.le).trans_eq (by field_simp [ht0.ne'])
  have hlog_int : ∫ t in Set.Ioc 1 T, C * t⁻¹ = C * Real.log T := by
    rw [← intervalIntegral.integral_of_le hT1, intervalIntegral.integral_const_mul,
      integral_inv_of_pos zero_lt_one hT0, div_one]
  have h1_le : 1 ≤ (Real.log 2)⁻¹ * Real.log T :=
    (le_inv_mul_iff₀ hlog2).mpr (by linarith [Real.log_le_log zero_lt_two hT])
  nlinarith [hsum, hbdry, hmono, hlog_int]

/-- Explicit uniform upper bound for $\sum_{\mathfrak{a} \in \mathcal{I}_K^{\mathfrak{m}}(T)}
\mathrm{N}(\mathfrak{a})^{-s}$ on $T \ge 1$ when $s > 1$. -/
theorem exists_bound_sum_rpow_neg_gt_one {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K)
    {s : ℝ} (hs : 1 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 1 ≤ T →
      (∑ 𝔞 ∈ idealsPrimeToBounded 𝔪 T, ((Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ) ^ s)⁻¹) ≤ C := by
  obtain ⟨C, hC0, hC⟩ := exists_linear_bound_idealCountPrimeTo 𝔪
  have hs0 : 0 ≤ s := by linarith
  have hs1 : 0 < s - 1 := sub_pos.mpr hs
  refine ⟨s * C / (s - 1), div_nonneg (mul_nonneg hs0 hC0.le) hs1.le, fun T hT ↦ ?_⟩
  have hle := summatory_mul_rpow_neg_le
    (fun 𝔞 : integralIdealsPrimeTo 𝔪 ↦ Ideal.absNorm (𝔞 : Ideal (𝓞 K)))
    one_le_absNorm_primeTo (fun _ ↦ (1 : ℝ)) hs0 hs.ne hT
    fun t ht ↦ by rw [summatory_one_primeTo_eq, Real.rpow_one]; exact hC t ht.1
  rw [summatory_rpow_neg_primeTo_eq] at hle
  have hnonneg : 0 ≤ C * T ^ (1 - s) / (s - 1) :=
    div_nonneg (mul_nonneg hC0.le (Real.rpow_nonneg (zero_le_one.trans hT) _)) hs1.le
  have h1s : 1 - s ≠ 0 := by linarith
  have hident : C * T ^ (1 - s) + s * C * ((T ^ (1 - s) - 1) / (1 - s)) =
      s * C / (s - 1) - C * T ^ (1 - s) / (s - 1) := by field_simp [hs1.ne', h1s]; ring
  linarith

/-- For $0 \le s < 1$, $\sum_{\mathfrak{a} \in \mathcal{I}_K^{\mathfrak{m}}(T)}
\mathrm{N}(\mathfrak{a})^{-s} = O(T^{1 - s})$ as $T \to \infty$. -/
theorem lem_sum_rpow_neg_lt_one {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    (fun T : ℝ ↦ ∑ 𝔞 ∈ idealsPrimeToBounded 𝔪 T,
      ((Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ) ^ s)⁻¹) =O[atTop] fun T : ℝ ↦ T ^ (1 - s) := by
  obtain ⟨C, _, hC⟩ := exists_bound_sum_rpow_neg_lt_one 𝔪 hs0 hs1
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦
      inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _)),
    Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hT) _)]
  exact hC T hT

/-- At $s = 1$, $\sum_{\mathfrak{a} \in \mathcal{I}_K^{\mathfrak{m}}(T)}
\mathrm{N}(\mathfrak{a})^{-1} = O(\log T)$ as $T \to \infty$. -/
theorem lem_sum_rpow_neg_eq_one {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K) :
    (fun T : ℝ ↦ ∑ 𝔞 ∈ idealsPrimeToBounded 𝔪 T,
      (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ)⁻¹) =O[atTop] Real.log := by
  obtain ⟨C, _, hC⟩ := exists_bound_sum_rpow_neg_eq_one 𝔪
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with T hT
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)),
    Real.norm_of_nonneg (Real.log_nonneg (by linarith))]
  exact hC T hT

/-- For $s > 1$, $\sum_{\mathfrak{a} \in \mathcal{I}_K^{\mathfrak{m}}(T)}
\mathrm{N}(\mathfrak{a})^{-s} = O(1)$ as $T \to \infty$. -/
theorem lem_sum_rpow_neg_gt_one {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K)
    {s : ℝ} (hs : 1 < s) :
    (fun T : ℝ ↦ ∑ 𝔞 ∈ idealsPrimeToBounded 𝔪 T,
      ((Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ) ^ s)⁻¹) =O[atTop] fun _ : ℝ ↦ (1 : ℝ) := by
  obtain ⟨C, _, hC⟩ := exists_bound_sum_rpow_neg_gt_one 𝔪 hs
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦
      inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _)), norm_one, mul_one]
  exact hC T hT

/-! ### 2. Truncated Möbius Dirichlet Series and Tail Estimate -/

private theorem norm_idealMoebius_le_one {K : Type*} [Field K] [NumberField K]
    (A : (Ideal (𝓞 K))⁰) :
    ‖(IdealArithmeticFunction.moebius : IdealArithmeticFunction K) A‖ ≤ 1 := by
  by_cases hA : Squarefree (A : Ideal (𝓞 K))
  · rw [IdealArithmeticFunction.moebius_apply_of_squarefree hA]; simp
  · rw [IdealArithmeticFunction.moebius_of_not_squarefree hA, norm_zero]; exact zero_le_one

private theorem abs_moebius_primeTo_le_one {K : Type*} [Field K] [NumberField K] {𝔪 : Modulus K}
    (𝔞 : integralIdealsPrimeTo 𝔪) :
    |(UniqueFactorizationMonoid.moebius (𝔞 : Ideal (𝓞 K)) : ℝ)| ≤ 1 := by
  have h := norm_idealMoebius_le_one (toNonZeroIdeal 𝔞)
  rw [IdealArithmeticFunction.moebius_apply] at h
  change ‖(((UniqueFactorizationMonoid.moebius (𝔞 : Ideal (𝓞 K)) : ℤ) : ℝ) : ℂ)‖ ≤ 1 at h
  rwa [Complex.norm_real, Real.norm_eq_abs] at h

private theorem summable_inv_rpow_primeTo {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K)
    {s : ℝ} (hs : 1 < s) :
    Summable fun 𝔞 : integralIdealsPrimeTo 𝔪 ↦
      ((Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ) ^ s)⁻¹ := by
  have hs' : 1 < (s : ℂ).re := by simpa using hs
  refine ((((summable_idealTerm_one_iff (K := K)).mpr hs').norm).comp_injective
    (toNonZeroIdeal_injective (𝔪 := 𝔪))).congr fun 𝔞 ↦ ?_
  dsimp only [Function.comp_apply]; rw [norm_idealTerm, Complex.ofReal_re]
  change ‖(1 : ℂ)‖ / (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ) ^ s = _; rw [norm_one, one_div]

/-- For $s > 1$, the Möbius Dirichlet series over integral ideals prime to $\mathfrak{m}$ is
summable (hence absolutely convergent in $\mathbb{R}$). -/
theorem summable_moebius_div_rpow {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K)
    {s : ℝ} (hs : 1 < s) :
    Summable (fun 𝔞 : integralIdealsPrimeTo 𝔪 ↦
      (UniqueFactorizationMonoid.moebius (𝔞 : Ideal (𝓞 K)) : ℝ) /
        (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ) ^ s) := by
  refine (summable_inv_rpow_primeTo 𝔪 hs).of_norm_bounded fun 𝔞 ↦ ?_
  rw [Real.norm_eq_abs, abs_div,
    abs_of_pos (Real.rpow_pos_of_pos (absNorm_primeTo_pos 𝔞) s), div_eq_mul_inv]
  exact mul_le_of_le_one_left
    (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (abs_moebius_primeTo_le_one 𝔞)

/-- For $s > 1$, the Möbius Dirichlet series over integral ideals prime to $\mathfrak{m}$ sums to
$\zeta_K(s)^{-1} \prod_{\mathfrak{p} \mid \mathfrak{m}_0}
(1 - \mathrm{N}(\mathfrak{p})^{-s})^{-1}$. -/
theorem tsum_moebius_div_rpow {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K)
    {s : ℝ} (hs : 1 < s) :
    ∑' 𝔞 : integralIdealsPrimeTo 𝔪,
      (UniqueFactorizationMonoid.moebius (𝔞 : Ideal (𝓞 K)) : ℝ) /
        (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ) ^ s =
      (dedekindZetaReal K s)⁻¹ * eulerFactorModulus 𝔪 s := by
  classical
  set χ := MultiplicativeIdealWeight.ofBadPrimes (𝔪.support : Set (HeightOneSpectrum (𝓞 K)))
    𝔪.support.finite_toSet
  let g : IdealArithmeticFunction K := fun I ↦
    χ.toIdealArithmeticFunction I *
      (IdealArithmeticFunction.moebius : IdealArithmeticFunction K) I
  have hχ_le : ∀ I : (Ideal (𝓞 K))⁰, ‖χ.toIdealArithmeticFunction I‖ ≤ 1 := fun I ↦ by
    rw [MultiplicativeIdealWeight.toIdealArithmeticFunction_apply,
      MultiplicativeIdealWeight.ofBadPrimes_apply]; split_ifs <;> simp
  have hg_le : ∀ I : (Ideal (𝓞 K))⁰, ‖g I‖ ≤ 1 := fun I ↦ by
    dsimp only [g]; rw [norm_mul]
    exact (mul_le_mul (hχ_le I) (norm_idealMoebius_le_one I) (norm_nonneg _) zero_le_one).trans_eq
      (mul_one 1)
  have hconv : g.convolution χ.toIdealArithmeticFunction = IdealArithmeticFunction.delta := by
    funext A; rw [IdealArithmeticFunction.convolution_apply]
    have hfactor : (∑ p ∈ Ideal.divisorsAntidiagonal A, g p.1 * χ.toIdealArithmeticFunction p.2) =
        χ.toIdealArithmeticFunction A *
          IdealArithmeticFunction.convolution
            (IdealArithmeticFunction.moebius : IdealArithmeticFunction K) 1 A := by
      rw [IdealArithmeticFunction.convolution_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hmul : (p.1 : Ideal (𝓞 K)) * (p.2 : Ideal (𝓞 K)) = (A : Ideal (𝓞 K)) :=
        congrArg Subtype.val (Ideal.mem_divisorsAntidiagonal.mp hp)
      dsimp only [g]
      rw [MultiplicativeIdealWeight.toIdealArithmeticFunction_apply,
        MultiplicativeIdealWeight.toIdealArithmeticFunction_apply,
        MultiplicativeIdealWeight.toIdealArithmeticFunction_apply]
      have hχmul : χ (p.1 : Ideal (𝓞 K)) * χ (p.2 : Ideal (𝓞 K)) = χ (A : Ideal (𝓞 K)) := by
        rw [← map_mul, hmul]
      change (χ (p.1 : Ideal (𝓞 K)) * _) * χ (p.2 : Ideal (𝓞 K)) =
        χ (A : Ideal (𝓞 K)) * (_ * (1 : ℂ))
      linear_combination (IdealArithmeticFunction.moebius : IdealArithmeticFunction K) p.1 * hχmul
    rw [hfactor, IdealArithmeticFunction.convolution_moebius_one]
    by_cases hA : A = 1
    · subst hA; rw [IdealArithmeticFunction.delta_one,
        MultiplicativeIdealWeight.toIdealArithmeticFunction_apply]
      change χ (1 : Ideal (𝓞 K)) * 1 = 1; rw [map_one, mul_one]
    · rw [IdealArithmeticFunction.delta_of_ne_one hA, mul_zero]
  have hs' : 1 < (s : ℂ).re := by simpa using hs
  have hsum_g := summable_idealTerm_of_bounded_of_one_lt_re hg_le hs'
  have hsum_χ := summable_idealTerm_of_bounded_of_one_lt_re hχ_le hs'
  have hprod := hconv ▸ tsum_idealTerm_convolution hsum_g hsum_χ
  have hdelta : ∑' I : (Ideal (𝓞 K))⁰,
      idealTerm K (IdealArithmeticFunction.delta : IdealArithmeticFunction K) (s : ℂ) I = 1 := by
    rw [tsum_eq_single (1 : (Ideal (𝓞 K))⁰)]
    · rw [idealTerm_def, IdealArithmeticFunction.delta_one]
      change (1 : ℂ) / ((Ideal.absNorm (1 : Ideal (𝓞 K)) : ℕ) : ℂ) ^ (s : ℂ) = 1; simp
    · intro I hI; rw [idealTerm_def, IdealArithmeticFunction.delta_of_ne_one hI, zero_div]
  have htsum_g : ∑' I : (Ideal (𝓞 K))⁰, idealTerm K g (s : ℂ) I =
      ((∑' 𝔞 : integralIdealsPrimeTo 𝔪,
        (UniqueFactorizationMonoid.moebius (𝔞 : Ideal (𝓞 K)) : ℝ) /
          (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ) ^ s : ℝ) : ℂ) := by
    let P : (Ideal (𝓞 K))⁰ → Prop := fun J ↦ (J : Ideal (𝓞 K)).IsPrimeTo 𝔪.support
    have hvanish : ∀ J : (Ideal (𝓞 K))⁰, ¬ P J → idealTerm K g (s : ℂ) J = 0 := fun J hJ ↦ by
      have hχ0 : χ.toIdealArithmeticFunction J = 0 := by
        rw [MultiplicativeIdealWeight.toIdealArithmeticFunction_apply,
          MultiplicativeIdealWeight.ofBadPrimes_apply]
        exact ite_eq_right_iff.mpr fun h ↦ False.elim (hJ h)
      rw [idealTerm_def]; dsimp only [g]; rw [hχ0, zero_mul, zero_div]
    rw [← tsum_subtype_eq_of_support_subset (s := {J | P J}) fun J hJ ↦
      by_contra fun hn ↦ hJ (hvanish J hn)]
    let e : integralIdealsPrimeTo 𝔪 ≃ ↑{J : (Ideal (𝓞 K))⁰ | P J} :=
      { toFun := fun I ↦ ⟨toNonZeroIdeal I,
            NumberFieldArithmetic.mem_integralIdealsAway_iff_isPrimeTo.mp I.2⟩
        invFun := fun J ↦ ⟨J.1,
            NumberFieldArithmetic.mem_integralIdealsAway_iff_isPrimeTo.mpr J.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [← e.tsum_eq, Complex.ofReal_tsum]
    refine tsum_congr fun 𝔞 ↦ ?_
    have hχ1 : χ.toIdealArithmeticFunction (e 𝔞).1 = 1 := by
      rw [MultiplicativeIdealWeight.toIdealArithmeticFunction_apply,
        MultiplicativeIdealWeight.ofBadPrimes_apply]
      exact ite_eq_left_iff.mpr fun h ↦ False.elim (h (e 𝔞).2)
    rw [idealTerm_def]; dsimp only [g]
    rw [hχ1, one_mul, IdealArithmeticFunction.moebius_apply, Complex.ofReal_div,
      Complex.ofReal_intCast, Complex.ofReal_cpow (Nat.cast_nonneg _),
      Complex.ofReal_natCast]; rfl
  have htsum_χ : ∑' I : (Ideal (𝓞 K))⁰, idealTerm K χ.toIdealArithmeticFunction (s : ℂ) I =
      ((dedekindZetaReal K s * (eulerFactorModulus 𝔪 s)⁻¹ : ℝ) : ℂ) := by
    rw [← LSeries_normCoeff K hsum_χ, ← globalModulusZeta_eq_LSeries 𝔪 hs',
      globalModulusZeta_eq_dedekindZeta_mul 𝔪 hs', Complex.ofReal_mul,
      ofReal_dedekindZetaReal K hs, Complex.ofReal_inv, ofReal_eulerFactorModulus, inv_inv,
      finiteEulerCorrection_def]
    congr 1; exact Finset.prod_congr rfl fun 𝔭 _ ↦ by rw [Complex.cpow_neg]
  rw [hdelta, htsum_g, htsum_χ, ← Complex.ofReal_mul] at hprod
  have hreal : (∑' 𝔞 : integralIdealsPrimeTo 𝔪,
      (UniqueFactorizationMonoid.moebius (𝔞 : Ideal (𝓞 K)) : ℝ) /
        (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ) ^ s) *
      (dedekindZetaReal K s * (eulerFactorModulus 𝔪 s)⁻¹) = 1 :=
    Complex.ofReal_injective (by simpa using hprod.symm)
  have hζ : dedekindZetaReal K s ≠ 0 := dedekindZetaReal_ne_zero K hs
  have heul : eulerFactorModulus 𝔪 s ≠ 0 := (eulerFactorModulus_pos 𝔪 (zero_lt_one.trans hs)).ne'
  exact mul_right_cancel₀ (mul_ne_zero hζ (inv_ne_zero heul))
    (hreal.trans (by field_simp [hζ, heul]))

private theorem exists_bound_tail_inv_rpow {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K)
    {s : ℝ} (hs : 1 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 1 ≤ T →
      (∑' 𝔞 : integralIdealsPrimeTo 𝔪,
        if T < (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ) then
          ((Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ) ^ s)⁻¹
        else 0) ≤ C * T ^ (1 - s) := by
  obtain ⟨C, hC0, hC⟩ := exists_linear_bound_idealCountPrimeTo 𝔪
  have hs0 : 0 ≤ s := by linarith
  have hs1 : 0 < s - 1 := sub_pos.mpr hs
  refine ⟨C + s * C / (s - 1), by positivity, fun T hT ↦ ?_⟩
  let N𝔪 : integralIdealsPrimeTo 𝔪 → ℕ := fun 𝔞 ↦ Ideal.absNorm (𝔞 : Ideal (𝓞 K))
  let wTail : integralIdealsPrimeTo 𝔪 → ℝ := fun 𝔞 ↦
    if T < (N𝔪 𝔞 : ℝ) then ((N𝔪 𝔞 : ℝ) ^ s)⁻¹ else 0
  have hw_sum : Summable wTail := (summable_inv_rpow_primeTo 𝔪 hs).of_norm_bounded fun 𝔞 ↦ by
    dsimp only [wTail]; split_ifs
    · rw [Real.norm_of_nonneg (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _))]
    · rw [norm_zero]; exact inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  refine le_of_tendsto (hw_sum.hasSum.comp (tendsto_normLE_atTop N𝔪)) ?_
  filter_upwards [eventually_ge_atTop T] with Y hTY
  dsimp only [Function.comp_apply]
  have hY1 : 1 ≤ Y := hT.trans hTY
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  have hY0 : 0 < Y := zero_lt_one.trans_le hY1
  have hsum_diff : ∑ 𝔞 ∈ normLE N𝔪 Y, wTail 𝔞 =
      summatory N𝔪 (fun 𝔞 ↦ (1 : ℝ) * (N𝔪 𝔞 : ℝ) ^ (-s)) Y -
        summatory N𝔪 (fun 𝔞 ↦ (1 : ℝ) * (N𝔪 𝔞 : ℝ) ^ (-s)) T := by
    rw [summatory_sub_summatory_eq_sum_filter N𝔪 _ hTY, ← Finset.sum_filter]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [one_mul, Real.rpow_neg (Nat.cast_nonneg _)]
  obtain ⟨hcont, hdiff, hint⟩ := deriv_rpow_neg_on_Icc s (b := Y) hT0
  have hab := summatory_mul_eq_sub_sub_integral_mul N𝔪 (fun _ ↦ (1 : ℝ)) hTY hdiff hint
  rw [Real.deriv_rpow_const'] at hab
  have hYT : Y ^ (1 - s) ≤ T ^ (1 - s) := by
    rw [show (1 : ℝ) - s = -(s - 1) by ring, Real.rpow_neg hY0.le, Real.rpow_neg hT0.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hT0 _) (Real.rpow_le_rpow hT0.le hTY hs1.le)
  have hbdryY : Y ^ (-s) * summatory N𝔪 (fun _ ↦ (1 : ℝ)) Y ≤ C * T ^ (1 - s) := by
    calc
      Y ^ (-s) * summatory N𝔪 (fun _ ↦ (1 : ℝ)) Y
        ≤ Y ^ (-s) * (C * Y) := mul_le_mul_of_nonneg_left
          (by dsimp only [N𝔪]; rw [summatory_one_primeTo_eq]; exact hC Y hY1)
          (Real.rpow_nonneg hY0.le _)
      _ = C * Y ^ (1 - s) := by
          rw [show (1 : ℝ) - s = -s + 1 by ring, Real.rpow_add hY0, Real.rpow_one]; ring
      _ ≤ C * T ^ (1 - s) := mul_le_mul_of_nonneg_left hYT hC0.le
  have hbdryT : 0 ≤ T ^ (-s) * summatory N𝔪 (fun _ ↦ (1 : ℝ)) T :=
    mul_nonneg (Real.rpow_nonneg hT0.le _) (summatory_nonneg N𝔪 (fun _ ↦ zero_le_one) T)
  have hS_int : IntegrableOn (fun t ↦ -s * t ^ (-s - 1) * summatory N𝔪 (fun _ ↦ (1 : ℝ)) t)
      (Set.Ioc T Y) :=
    (integrableOn_mul_summatory N𝔪 (fun _ ↦ (1 : ℝ)) hcont.integrableOn_Icc).mono_set
      Set.Ioc_subset_Icc_self
  have hpow_int : IntegrableOn (fun t : ℝ ↦ -s * C * t ^ (-s)) (Set.Ioc T Y) :=
    (ContinuousOn.integrableOn_Icc fun t ht ↦
      ((Real.continuousAt_rpow_const _ _ (Or.inl (by linarith [ht.1]))).const_mul
        _).continuousWithinAt).mono_set Set.Ioc_subset_Icc_self
  have hmono : ∫ t in Set.Ioc T Y, -s * C * t ^ (-s) ≤
      ∫ t in Set.Ioc T Y, -s * t ^ (-s - 1) * summatory N𝔪 (fun _ ↦ (1 : ℝ)) t := by
    refine setIntegral_mono_on hpow_int hS_int measurableSet_Ioc fun t ht ↦ ?_
    have ht0 : 0 < t := hT0.trans ht.1
    have hCnt : summatory N𝔪 (fun _ ↦ (1 : ℝ)) t ≤ C * t := by
      dsimp only [N𝔪]; rw [summatory_one_primeTo_eq]; exact hC t (hT.trans ht.1.le)
    have hpow : t ^ (-s) = t ^ (-s - 1) * t := by
      conv_lhs => rw [show (-s : ℝ) = (-s - 1) + 1 by ring, Real.rpow_add ht0, Real.rpow_one]
    calc
      -s * C * t ^ (-s) = -s * t ^ (-s - 1) * (C * t) := by rw [hpow]; ring
      _ ≤ -s * t ^ (-s - 1) * summatory N𝔪 (fun _ ↦ (1 : ℝ)) t :=
        mul_le_mul_of_nonpos_left hCnt
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs0) (Real.rpow_nonneg ht0.le (-s - 1)))
  have hval : ∫ t in Set.Ioc T Y, -s * C * t ^ (-s) =
      -(s * C * ((T ^ (1 - s) - Y ^ (1 - s)) / (s - 1))) := by
    have hr : -s ≠ -1 := by linarith
    have h1s : 1 - s ≠ 0 := by linarith
    have h0not : (0 : ℝ) ∉ Set.uIcc T Y := by
      rw [Set.uIcc_of_le hTY]; exact fun h ↦ by linarith [h.1]
    rw [← intervalIntegral.integral_of_le hTY, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inr ⟨hr, h0not⟩), show -s + 1 = 1 - s by ring]
    field_simp [hs1.ne', h1s]; ring
  have hY_nn : 0 ≤ s * C * Y ^ (1 - s) / (s - 1) :=
    div_nonneg (mul_nonneg (mul_nonneg hs0 hC0.le) (Real.rpow_nonneg hY0.le _)) hs1.le
  have hident : s * C * ((T ^ (1 - s) - Y ^ (1 - s)) / (s - 1)) =
      s * C / (s - 1) * T ^ (1 - s) - s * C * Y ^ (1 - s) / (s - 1) := by field_simp [hs1.ne']
  have hdistrib : (C + s * C / (s - 1)) * T ^ (1 - s) =
      C * T ^ (1 - s) + s * C / (s - 1) * T ^ (1 - s) := add_mul _ _ _
  linarith [hsum_diff, hab, hbdryY, hbdryT, hmono, hval, hY_nn, hident, hdistrib]

/-- Explicit upper bound on $T \ge 1$ for the error between the truncated Möbius sum over
$\mathcal{I}_K^{\mathfrak{m}}(T)$ and $\zeta_K(s)^{-1} \prod_{\mathfrak{p} \mid \mathfrak{m}_0}
(1 - \mathrm{N}(\mathfrak{p})^{-s})^{-1}$ when $s > 1$. -/
theorem exists_bound_sum_moebius_sub {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K)
    {s : ℝ} (hs : 1 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 1 ≤ T →
      |(∑ 𝔞 ∈ idealsPrimeToBounded 𝔪 T,
          (UniqueFactorizationMonoid.moebius (𝔞 : Ideal (𝓞 K)) : ℝ) /
            (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ) ^ s) -
        (dedekindZetaReal K s)⁻¹ * eulerFactorModulus 𝔪 s| ≤ C * T ^ (1 - s) := by
  classical
  obtain ⟨C, hC0, hC⟩ := exists_bound_tail_inv_rpow 𝔪 hs
  refine ⟨C, hC0, fun T hT ↦ ?_⟩
  let f : integralIdealsPrimeTo 𝔪 → ℝ := fun 𝔞 ↦
    (UniqueFactorizationMonoid.moebius (𝔞 : Ideal (𝓞 K)) : ℝ) /
      (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ) ^ s
  let S : Finset (integralIdealsPrimeTo 𝔪) := idealsPrimeToBounded 𝔪 T
  let f₁ : integralIdealsPrimeTo 𝔪 → ℝ := fun 𝔞 ↦ if 𝔞 ∈ S then f 𝔞 else 0
  let f₂ : integralIdealsPrimeTo 𝔪 → ℝ := fun 𝔞 ↦ if 𝔞 ∉ S then f 𝔞 else 0
  have hf : Summable f := summable_moebius_div_rpow 𝔪 hs
  have hf₁_has : HasSum f₁ (∑ 𝔞 ∈ S, f₁ 𝔞) :=
    hasSum_sum_of_ne_finset_zero fun 𝔞 h𝔞 ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (h𝔞 h)
  have hsum_f₁ : ∑ 𝔞 ∈ S, f₁ 𝔞 = ∑ 𝔞 ∈ S, f 𝔞 :=
    Finset.sum_congr rfl fun 𝔞 h𝔞 ↦ ite_eq_left_iff.mpr fun h ↦ False.elim (h h𝔞)
  have hf₁ : Summable f₁ := hf₁_has.summable
  have hpt : ∀ 𝔞, f 𝔞 = f₁ 𝔞 + f₂ 𝔞 := fun 𝔞 ↦ by
    dsimp only [f₁, f₂]; by_cases h : 𝔞 ∈ S <;> simp [h]
  have hf₂_eq : f₂ = f - f₁ := funext fun 𝔞 ↦ by
    have h := hpt 𝔞; dsimp only [Pi.sub_apply]; linarith
  have hf₂ : Summable f₂ := hf₂_eq ▸ hf.sub hf₁
  have htsum_split : ∑' 𝔞, f 𝔞 = (∑ 𝔞 ∈ S, f 𝔞) + ∑' 𝔞, f₂ 𝔞 := by
    rw [tsum_congr hpt, hf₁.tsum_add hf₂, hf₁_has.tsum_eq, hsum_f₁]
  rw [← tsum_moebius_div_rpow 𝔪 hs]
  change |(∑ 𝔞 ∈ S, f 𝔞) - ∑' 𝔞, f 𝔞| ≤ C * T ^ (1 - s)
  have hsub : (∑ 𝔞 ∈ S, f 𝔞) - ∑' 𝔞, f 𝔞 = -(∑' 𝔞, f₂ 𝔞) := by linarith
  rw [hsub, abs_neg, ← Real.norm_eq_abs]
  have htail_sum : Summable fun 𝔞 : integralIdealsPrimeTo 𝔪 ↦
      if T < (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ) then
        ((Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ) ^ s)⁻¹
      else 0 := (summable_inv_rpow_primeTo 𝔪 hs).of_norm_bounded fun 𝔞 ↦ by
    split_ifs
    · rw [Real.norm_of_nonneg (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _))]
    · rw [norm_zero]; exact inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  refine (norm_tsum_le_tsum_norm hf₂.norm).trans ((hf₂.norm.tsum_le_tsum (fun 𝔞 ↦ ?_)
    htail_sum).trans (hC T hT))
  by_cases hS : 𝔞 ∈ S
  · rw [show f₂ 𝔞 = 0 from ite_eq_right_iff.mpr fun h ↦ False.elim (h hS), norm_zero]
    split_ifs
    · exact inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    · exact le_rfl
  · have hTlt : T < (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ) :=
      lt_of_not_ge (mt mem_idealsPrimeToBounded_iff.mpr hS)
    rw [show f₂ 𝔞 = f 𝔞 from ite_eq_left_iff.mpr fun h ↦ False.elim (h hS),
      ite_eq_left_iff.mpr fun h ↦ False.elim (h hTlt)]
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_div,
      abs_of_pos (Real.rpow_pos_of_pos (absNorm_primeTo_pos 𝔞) s), div_eq_mul_inv]
    exact mul_le_of_le_one_left
      (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (abs_moebius_primeTo_le_one 𝔞)

/-- For $s > 1$, the truncated Möbius sum over $\mathcal{I}_K^{\mathfrak{m}}(T)$ approximates
$\zeta_K(s)^{-1} \prod_{\mathfrak{p} \mid \mathfrak{m}_0}
(1 - \mathrm{N}(\mathfrak{p})^{-s})^{-1}$ with error $O(T^{1 - s})$ as $T \to \infty$. -/
theorem lem_sum_moebius_to_dedekindZeta {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K)
    {s : ℝ} (hs : 1 < s) :
    (fun T : ℝ ↦
      (∑ 𝔞 ∈ idealsPrimeToBounded 𝔪 T,
        (UniqueFactorizationMonoid.moebius (𝔞 : Ideal (𝓞 K)) : ℝ) /
          (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ) ^ s) -
        (dedekindZetaReal K s)⁻¹ * eulerFactorModulus 𝔪 s) =O[atTop] fun T : ℝ ↦ T ^ (1 - s) := by
  obtain ⟨C, _, hC⟩ := exists_bound_sum_moebius_sub 𝔪 hs
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hT) _)]
  exact hC T hT

/-! ### 3. Uniform Ray-Class Error Upgrade and $r$-Fold Product Estimate -/

/-- Upgrading an asymptotic bound $\mathcal{H}_K^{\mathfrak{m}}(Y; \mathfrak{A}) -
\rho_K^{\mathfrak{m}} Y = O(Y^{1 - \delta})$ (with $\delta \le 1$) to a global bound on $Y \ge 1$
with implied constant uniform across all $\mathfrak{A} \in \mathrm{Cl}_K^{\mathfrak{m}}$. -/
theorem exists_uniform_bound_idealCountRayClass_sub {K : Type*} [Field K] [NumberField K]
    (𝔪 : Modulus K) {δ : ℝ} (hδ1 : δ ≤ 1)
    (hO : ∀ 𝔄 : RayClassGroup 𝔪,
      (fun Y : ℝ ↦ (idealCountRayClass 𝔪 Y 𝔄 : ℝ) - rayResidue 𝔪 * Y) =O[atTop]
        fun Y : ℝ ↦ Y ^ (1 - δ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (𝔄 : RayClassGroup 𝔪) {Y : ℝ}, 1 ≤ Y →
      |(idealCountRayClass 𝔪 Y 𝔄 : ℝ) - rayResidue 𝔪 * Y| ≤ C * Y ^ (1 - δ) := by
  classical
  let _ : Fintype (RayClassGroup 𝔪) := Fintype.ofFinite _
  have hex : ∀ 𝔄 : RayClassGroup 𝔪, ∃ p : ℝ × ℝ, 0 ≤ p.1 ∧ 1 ≤ p.2 ∧
      ∀ Y : ℝ, p.2 ≤ Y →
        |(idealCountRayClass 𝔪 Y 𝔄 : ℝ) - rayResidue 𝔪 * Y| ≤ p.1 * Y ^ (1 - δ) := fun 𝔄 ↦ by
    obtain ⟨c, hc0, hc⟩ := (hO 𝔄).exists_nonneg
    obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp hc.bound
    refine ⟨(c, max 1 Y₀), hc0, le_max_left _ _, fun Y hY ↦ ?_⟩
    have hb := hY₀ Y ((le_max_right 1 Y₀).trans hY)
    rwa [Real.norm_eq_abs,
      Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans ((le_max_left 1 Y₀).trans hY)) _)]
      at hb
  choose p hp0 _ hp using hex
  let cMax : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun 𝔄 ↦ (p 𝔄).1)
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun 𝔄 ↦ (p 𝔄).2)
  have hcMax0 : 0 ≤ cMax := (hp0 1).trans (Finset.le_sup' (fun 𝔄 ↦ (p 𝔄).1) (Finset.mem_univ 1))
  let C₀ : ℝ := (idealCountPrimeTo 𝔪 M : ℝ) + rayResidue 𝔪 * M
  refine ⟨max cMax C₀, hcMax0.trans (le_max_left _ _), fun 𝔄 {Y} hY ↦ ?_⟩
  rcases le_total (p 𝔄).2 Y with hlarge | hsmall
  · exact (hp 𝔄 Y hlarge).trans (mul_le_mul_of_nonneg_right
      ((Finset.le_sup' (fun 𝔅 ↦ (p 𝔅).1) (Finset.mem_univ 𝔄)).trans (le_max_left _ _))
      (Real.rpow_nonneg (zero_le_one.trans hY) _))
  · have hYM : Y ≤ M := hsmall.trans (Finset.le_sup' (fun 𝔅 ↦ (p 𝔅).2) (Finset.mem_univ 𝔄))
    have hH_le : (idealCountRayClass 𝔪 Y 𝔄 : ℝ) ≤ (idealCountPrimeTo 𝔪 M : ℝ) := by
      refine Nat.cast_le.mpr ?_
      rw [idealCountRayClass_def, idealCountPrimeTo_def]
      exact Finset.card_le_card fun I hI ↦
        mem_idealsPrimeToBounded_iff.mpr ((mem_idealsInRayClassBounded_iff.mp hI).1.trans hYM)
    have hH_nn : 0 ≤ (idealCountRayClass 𝔪 Y 𝔄 : ℝ) := Nat.cast_nonneg _
    have hρ_nn : 0 ≤ rayResidue 𝔪 * Y :=
      mul_nonneg (rayResidue_pos 𝔪).le (zero_le_one.trans hY)
    have hρ_le : rayResidue 𝔪 * Y ≤ rayResidue 𝔪 * M :=
      mul_le_mul_of_nonneg_left hYM (rayResidue_pos 𝔪).le
    have habs : |(idealCountRayClass 𝔪 Y 𝔄 : ℝ) - rayResidue 𝔪 * Y| ≤ C₀ :=
      abs_le.mpr ⟨by dsimp only [C₀]; linarith, by dsimp only [C₀]; linarith⟩
    exact (habs.trans_eq (mul_one C₀).symm).trans
      (mul_le_mul (le_max_right _ _) (Real.one_le_rpow hY (sub_nonneg.mpr hδ1))
        zero_le_one (hcMax0.trans (le_max_left _ _)))

/-- Uniform $r$-fold product asymptotic for ray-class ideal counting functions: given an exponent
saving $0 < \delta \le 1$ with $\mathcal{H}_K^{\mathfrak{m}}(Y; \mathfrak{A}) -
\rho_K^{\mathfrak{m}} Y = O(Y^{1 - \delta})$ for every ray class $\mathfrak{A}$, there exists an
implied constant $C \ge 0$ valid uniformly over all $r$-tuples $\boldsymbol{\mathfrak{C}} \in
(\mathrm{Cl}_K^{\mathfrak{m}})^r$ and all $Y \ge 1$ such that
$|\prod_{i=1}^r \mathcal{H}_K^{\mathfrak{m}}(Y; \mathfrak{C}_i) -
(\rho_K^{\mathfrak{m}})^r Y^r| \le C Y^{r - \delta}$. -/
theorem exists_uniform_bound_prod_idealCountRayClass {K : Type*} [Field K] [NumberField K]
    (𝔪 : Modulus K) (r : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hO : ∀ 𝔄 : RayClassGroup 𝔪,
      (fun Y : ℝ ↦ (idealCountRayClass 𝔪 Y 𝔄 : ℝ) - rayResidue 𝔪 * Y) =O[atTop]
        fun Y : ℝ ↦ Y ^ (1 - δ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ℭ : Fin r → RayClassGroup 𝔪) {Y : ℝ}, 1 ≤ Y →
      |(∏ i : Fin r, (idealCountRayClass 𝔪 Y (ℭ i) : ℝ)) - rayResidue 𝔪 ^ r * Y ^ r| ≤
        C * Y ^ ((r : ℝ) - δ) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_uniform_bound_idealCountRayClass_sub 𝔪 hδ1 hO
  have hρ0 : 0 ≤ rayResidue 𝔪 := (rayResidue_pos 𝔪).le
  induction r with
  | zero => exact ⟨0, le_rfl, fun _ {_} _ ↦ by simp⟩
  | succ r ih =>
      obtain ⟨Cᵣ, hCᵣ0, hCᵣ⟩ := ih
      refine ⟨Cᵣ * (rayResidue 𝔪 + C₁) + rayResidue 𝔪 ^ r * C₁, by positivity,
        fun ℭ {Y} hY ↦ ?_⟩
      have hY0 : 0 < Y := zero_lt_one.trans_le hY
      rw [Fin.prod_univ_castSucc]
      set Pᵣ : ℝ := ∏ i : Fin r, (idealCountRayClass 𝔪 Y (ℭ (Fin.castSucc i)) : ℝ)
      set Hₗ : ℝ := (idealCountRayClass 𝔪 Y (ℭ (Fin.last r)) : ℝ)
      set ρ : ℝ := rayResidue 𝔪
      have hH_nn : 0 ≤ Hₗ := Nat.cast_nonneg _
      have hH_err : |Hₗ - ρ * Y| ≤ C₁ * Y ^ (1 - δ) := hC₁ (ℭ (Fin.last r)) hY
      have hY_pow : Y ^ (1 - δ) ≤ Y :=
        (Real.rpow_le_rpow_of_exponent_le hY (by linarith)).trans_eq (Real.rpow_one Y)
      have hH_upper : Hₗ ≤ (ρ + C₁) * Y := by
        linarith [(le_abs_self (Hₗ - ρ * Y)).trans hH_err,
          mul_le_mul_of_nonneg_left hY_pow hC₁0]
      have hterm1 : |(Pᵣ - ρ ^ r * Y ^ r) * Hₗ| ≤
          Cᵣ * (ρ + C₁) * Y ^ (((r + 1 : ℕ) : ℝ) - δ) := by
        rw [abs_mul, abs_of_nonneg hH_nn]
        refine (mul_le_mul (hCᵣ (fun i ↦ ℭ (Fin.castSucc i)) hY) hH_upper hH_nn
          (mul_nonneg hCᵣ0 (Real.rpow_nonneg hY0.le _))).trans_eq ?_
        rw [show ((r + 1 : ℕ) : ℝ) - δ = ((r : ℝ) - δ) + 1 by push_cast; ring,
          Real.rpow_add hY0, Real.rpow_one]; ring
      have hterm2 : |ρ ^ r * Y ^ r * (Hₗ - ρ * Y)| ≤
          ρ ^ r * C₁ * Y ^ (((r + 1 : ℕ) : ℝ) - δ) := by
        have hρY_nn : 0 ≤ ρ ^ r * Y ^ r := mul_nonneg (pow_nonneg hρ0 r) (pow_nonneg hY0.le r)
        rw [abs_mul, abs_of_nonneg hρY_nn]
        refine (mul_le_mul_of_nonneg_left hH_err hρY_nn).trans_eq ?_
        rw [show ((r + 1 : ℕ) : ℝ) - δ = (r : ℝ) + (1 - δ) by push_cast; ring,
          Real.rpow_add hY0, Real.rpow_natCast]; ring
      rw [show Pᵣ * Hₗ - ρ ^ (r + 1) * Y ^ (r + 1) =
        (Pᵣ - ρ ^ r * Y ^ r) * Hₗ + ρ ^ r * Y ^ r * (Hₗ - ρ * Y) by ring]
      exact (abs_add_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq (by ring))

/-! ### 4. Landau--Narkiewicz Ideal-Counting Asymptotic and Unified Ray-Class Bounds -/

/-- `deltaModulus` agrees with `PaperLib.NumberField.landauRayExponent` on every modulus
$\mathfrak{m}$. -/
theorem deltaModulus_eq_landauRayExponent {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K) :
    deltaModulus 𝔪 = PaperLib.NumberField.landauRayExponent 𝔪 := by
  classical
  rw [deltaModulus_def, PaperLib.NumberField.landauRayExponent_def]

/-- Improved ideal-counting asymptotic formula for ordinary ideal classes ($\mathfrak{m} = (1)$)
and narrow ideal classes ($\mathfrak{m} = \mathfrak{m}_\infty^{\mathrm{full}}$):
$\mathcal{H}_K^{\mathfrak{m}}(X; \mathfrak{A}) = \rho_K^{\mathfrak{m}} X +
O(X^{1 - 2 / (d + 1)})$ as $X \to \infty$, where $d = [K : \mathbb{Q}]$. -/
theorem thm_landau_asymptotic_formula {K : Type*} [Field K] [NumberField K] {𝔪 : Modulus K}
    (h𝔪 : 𝔪 = Modulus.one K ∨ 𝔪 = narrowModulus K) (𝔄 : RayClassGroup 𝔪) :
    (fun X : ℝ ↦ (idealCountRayClass 𝔪 X 𝔄 : ℝ) - rayResidue 𝔪 * X) =O[atTop]
      fun X : ℝ ↦ X ^ (1 - 2 / ((Module.finrank ℚ K : ℝ) + 1)) := by
  simp_rw [idealCountRayClass_eq_rayClassIdealCountingFunction, rayResidue_def]
  exact PaperLib.NumberField.landau_narkiewicz_rayClassIdealCountingFunction_sub h𝔪 𝔄

/-- Unified ray-class ideal-counting asymptotic across all moduli $\mathfrak{m}$ of $K$:
$\mathcal{H}_K^{\mathfrak{m}}(X; \mathfrak{A}) = \rho_K^{\mathfrak{m}} X +
O(X^{1 - \delta_d(\mathfrak{m})})$ as $X \to \infty$. -/
theorem isBigO_idealCountRayClass_sub_deltaModulus {K : Type*} [Field K] [NumberField K]
    (𝔪 : Modulus K) (𝔄 : RayClassGroup 𝔪) :
    (fun X : ℝ ↦ (idealCountRayClass 𝔪 X 𝔄 : ℝ) - rayResidue 𝔪 * X) =O[atTop]
      fun X : ℝ ↦ X ^ (1 - deltaModulus 𝔪) := by
  simp_rw [idealCountRayClass_eq_rayClassIdealCountingFunction, rayResidue_def,
    deltaModulus_eq_landauRayExponent]
  exact PaperLib.NumberField.isBigO_rayClassIdealCountingFunction_sub_landauRayExponent 𝔪 𝔄

/-- Uniform $r$-fold product bound on $Y \ge 1$ specialized to $\delta_d(\mathfrak{m})$. -/
theorem exists_uniform_bound_prod_idealCountRayClass_deltaModulus
    {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K) (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ℭ : Fin r → RayClassGroup 𝔪) {Y : ℝ}, 1 ≤ Y →
      |(∏ i : Fin r, (idealCountRayClass 𝔪 Y (ℭ i) : ℝ)) - rayResidue 𝔪 ^ r * Y ^ r| ≤
        C * Y ^ ((r : ℝ) - deltaModulus 𝔪) :=
  exists_uniform_bound_prod_idealCountRayClass 𝔪 r (deltaModulus_pos 𝔪) (deltaModulus_le_one 𝔪)
    (isBigO_idealCountRayClass_sub_deltaModulus 𝔪)

end Papers.arxiv_2608_13509

end
