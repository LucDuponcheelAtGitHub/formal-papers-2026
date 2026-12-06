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

public import Papers.arxiv_2608_13509.Defs

import PaperLib.NumberTheory.NumberField.LandauIdealCount
import Papers.arxiv_2608_13509.MoebiusSieve
import Papers.arxiv_2608_13509.PartialSummation

/-!
# Asymptotic Distribution and Equidistribution of Relatively $k$-Free Tuples in Ray Classes

This module establishes the main asymptotic formula for the counting function
$Q_K^{k,r}(X; \boldsymbol{\mathfrak{A}})$ of relatively $k$-free $r$-tuples of integral ideals
lying in prescribed ray classes modulo $\mathfrak{m}$ in a number field $K$, together with its
three error-term regimes, the simplification of the error term for $r \ge 2$ when
$[K : \mathbb{Q}] \ge 2$, equidistribution among ray class tuples and individual ray/ideal
classes, and Sittinger's asymptotic density formula (`arXiv:2608.13509`).

To separate unconditional elementary-analytic inputs from deep analytic ideal-counting bounds, we
first prove a general $\delta$-parameterized asymptotic engine
(`isBigO_relKFreeRayClassTupleCount_of_delta`) assuming an arbitrary ray-class counting saving
$O(Y^{1 - \delta})$ ($0 < \delta \le 1$). Instantiating $\delta = [K : \mathbb{Q}]^{-1}$ via
Lang's geometry-of-numbers bound yields `isBigO_relKFreeRayClassTupleCount_inv_finrank`, from
which the normalized limit `tendsto_relKFreeRayClassTupleCount_div_pow`, ray-class and class-group
equidistribution (`rem_equidistribution_tuples`, `rem_equidistribution_rayClass`,
`rem_equidistribution_classGroup`), and Sittinger's limit (`rem_sittinger_limit`) all follow under
standard Lean axioms. Instantiating $\delta = \delta_d(\mathfrak{m})$ via
`isBigO_idealCountRayClass_sub_deltaModulus` yields `thm_main_theorem`, its three explicit regime
corollaries, `thm_main_theorem_tuples`, and `rem_error_r_at_least_two`, invoking the
Landau--Narkiewicz theorem
`PaperLib.NumberField.landau_narkiewicz_rayClassIdealCountingFunction_sub` under standard Lean
axioms.

## Main declarations

* `tupleErrorRateOfDelta`, `tupleErrorRateOfDelta_def`,
  `tupleErrorRate_eq_tupleErrorRateOfDelta`, `tupleErrorRateOfDelta_of_lt_one`,
  `tupleErrorRateOfDelta_of_eq_one`, `tupleErrorRateOfDelta_of_gt_one`: the $\delta$-parameterized
  three-regime error-rate function and its specialization to `tupleErrorRate`.
* `isBigO_relKFreeRayClassTupleCount_of_delta`,
  `isBigO_relKFreeRayClassTupleCount_inv_finrank`: the general $\delta$-parameterized asymptotic
  formula for $Q_K^{k,r}(X; \boldsymbol{\mathfrak{A}})$ and its specialization to
  $\delta = [K : \mathbb{Q}]^{-1}$, proved under standard Lean axioms.
* `thm_main_theorem`, `thm_main_theorem_lt_one`, `thm_main_theorem_eq_one`,
  `thm_main_theorem_gt_one`, `thm_main_theorem_tuples`: the unified main asymptotic formula for
  relatively $k$-free $r$-tuples in ray classes across all three regimes of
  $k(r - \delta_d(\mathfrak{m}))$.
* `one_lt_mul_sub_deltaModulus_of_two_le`, `rem_error_r_at_least_two`: non-occurrence of the
  exceptional error regimes when $[K : \mathbb{Q}] \ge 2$ and $r \ge 2$.
* `tendsto_relKFreeRayClassTupleCount_div_pow`, `rem_equidistribution_tuples`,
  `rem_equidistribution_rayClass`, `rem_equidistribution_classGroup`, `rem_sittinger_limit`:
  equidistribution of relatively $k$-free tuples and $k$-free ideals among ray classes and
  ordinary ideal classes, and Sittinger's asymptotic ratio $\zeta_K(rk)^{-1}$.

## Source correspondence

* `ideals-in-ray-classes.tex` (`arXiv:2608.13509`):
  * Section 1.2, Theorem 1.1 (`\label{thm:main-theorem}`, `\label{eqn:main-asymptotic-formula}`,
    `\label{eqn:main-error-term}`) & Section 3.1 (Proof of the main theorem, lines 2028--2228):
    `isBigO_relKFreeRayClassTupleCount_of_delta`,
    `isBigO_relKFreeRayClassTupleCount_inv_finrank`, `thm_main_theorem`,
    `thm_main_theorem_lt_one`, `thm_main_theorem_eq_one`, `thm_main_theorem_gt_one`,
    `thm_main_theorem_tuples`.
  * Section 1.2, Remark 1.2 (lines 465--479): `tendsto_relKFreeRayClassTupleCount_div_pow`,
    `rem_equidistribution_tuples`, `rem_equidistribution_rayClass`,
    `rem_equidistribution_classGroup`.
  * Section 1.2, Remark 1.3 (lines 482--484) & Section 2.3, Remark 2.8
    (`\label{rem:sittinger-comparison}`, lines 1505--1590): `rem_sittinger_limit`.
  * Section 3.1, Remark 3.7 (`\label{rem:error-r-at-least-two}`, lines 2232--2247):
    `one_lt_mul_sub_deltaModulus_of_two_le`, `rem_error_r_at_least_two`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2608_13509

open Asymptotics Filter IsDedekindDomain NumberField
open TauCeti TauCeti.GlobalNumberFields
open scoped nonZeroDivisors NumberField Topology

/-! ### 1. General $\delta$-Parameterized Error Rate and Asymptotic Engine -/

/-- The three-regime asymptotic error-rate function associated to a ray-class ideal-counting
exponent saving $\delta \in \mathbb{R}$: equal to $X^{1/k}$ when $k(r - \delta) < 1$,
$X^{r - \delta} \log X$ when $k(r - \delta) = 1$, and $X^{r - \delta}$ when
$k(r - \delta) > 1$. -/
noncomputable def tupleErrorRateOfDelta (δ : ℝ) (k r : ℕ) (X : ℝ) : ℝ :=
  if (k : ℝ) * ((r : ℝ) - δ) < 1 then X ^ ((k : ℝ)⁻¹)
  else if (k : ℝ) * ((r : ℝ) - δ) = 1 then X ^ ((r : ℝ) - δ) * Real.log X
  else X ^ ((r : ℝ) - δ)

/-- Defining equation for `tupleErrorRateOfDelta`. -/
theorem tupleErrorRateOfDelta_def (δ : ℝ) (k r : ℕ) (X : ℝ) :
    tupleErrorRateOfDelta δ k r X =
      if (k : ℝ) * ((r : ℝ) - δ) < 1 then X ^ ((k : ℝ)⁻¹)
      else if (k : ℝ) * ((r : ℝ) - δ) = 1 then X ^ ((r : ℝ) - δ) * Real.log X
      else X ^ ((r : ℝ) - δ) := by
  rw [tupleErrorRateOfDelta]

/-- `tupleErrorRate 𝔪 k r X` coincides with `tupleErrorRateOfDelta (deltaModulus 𝔪) k r X`. -/
@[simp]
theorem tupleErrorRate_eq_tupleErrorRateOfDelta {K : Type*} [Field K] [NumberField K]
    (𝔪 : Modulus K) (k r : ℕ) (X : ℝ) :
    tupleErrorRate 𝔪 k r X = tupleErrorRateOfDelta (deltaModulus 𝔪) k r X := by
  rw [tupleErrorRate_def, tupleErrorRateOfDelta_def]

/-- Evaluation of `tupleErrorRateOfDelta` in the subcritical regime $k(r - \delta) < 1$. -/
theorem tupleErrorRateOfDelta_of_lt_one {δ : ℝ} {k r : ℕ}
    (h : (k : ℝ) * ((r : ℝ) - δ) < 1) (X : ℝ) :
    tupleErrorRateOfDelta δ k r X = X ^ ((k : ℝ)⁻¹) := by
  rw [tupleErrorRateOfDelta_def, ite_eq_left_iff.mpr fun hn ↦ False.elim (hn h)]

/-- Evaluation of `tupleErrorRateOfDelta` in the critical regime $k(r - \delta) = 1$. -/
theorem tupleErrorRateOfDelta_of_eq_one {δ : ℝ} {k r : ℕ}
    (h : (k : ℝ) * ((r : ℝ) - δ) = 1) (X : ℝ) :
    tupleErrorRateOfDelta δ k r X = X ^ ((r : ℝ) - δ) * Real.log X := by
  rw [tupleErrorRateOfDelta_def, ite_eq_right_iff.mpr fun hlt ↦ False.elim (hlt.ne h),
    ite_eq_left_iff.mpr fun hne ↦ False.elim (hne h)]

/-- Evaluation of `tupleErrorRateOfDelta` in the supercritical regime $1 < k(r - \delta)$. -/
theorem tupleErrorRateOfDelta_of_gt_one {δ : ℝ} {k r : ℕ}
    (h : 1 < (k : ℝ) * ((r : ℝ) - δ)) (X : ℝ) :
    tupleErrorRateOfDelta δ k r X = X ^ ((r : ℝ) - δ) := by
  rw [tupleErrorRateOfDelta_def, ite_eq_right_iff.mpr fun hlt ↦ False.elim (not_lt_of_gt h hlt),
    ite_eq_right_iff.mpr fun heq ↦ False.elim (h.ne' heq)]

private theorem one_le_absNorm_primeTo_real {K : Type*} [Field K] [NumberField K] {𝔪 : Modulus K}
    (𝔞 : integralIdealsPrimeTo 𝔪) : (1 : ℝ) ≤ (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ) :=
  Nat.one_le_cast.mpr <| Ideal.absNorm_pos_of_nonZeroDivisors
    ⟨(𝔞 : Ideal (𝓞 K)), NumberFieldArithmetic.integralIdealsAway_le_nonZeroDivisors 𝔪.support 𝔞.2⟩

private theorem abs_moebius_ideal_le_one {K : Type*} [Field K] [NumberField K]
    {𝔪 : Modulus K} (𝔞 : integralIdealsPrimeTo 𝔪) :
    |(UniqueFactorizationMonoid.moebius (𝔞 : Ideal (𝓞 K)) : ℝ)| ≤ 1 := by
  let A : (Ideal (𝓞 K))⁰ :=
    ⟨(𝔞 : Ideal (𝓞 K)), NumberFieldArithmetic.integralIdealsAway_le_nonZeroDivisors 𝔪.support 𝔞.2⟩
  have hcoe : (((UniqueFactorizationMonoid.moebius (𝔞 : Ideal (𝓞 K)) : ℤ) : ℝ) : ℂ) =
      (TauCeti.IdealArithmeticFunction.moebius : IdealArithmeticFunction K) A := by
    rw [← coe_idealMoebius_eq_idealArithmeticFunction_moebius A, idealMoebius_def]
    dsimp only [A]; norm_cast
  have hnorm : ‖(TauCeti.IdealArithmeticFunction.moebius : IdealArithmeticFunction K) A‖ ≤ 1 := by
    by_cases hA : Squarefree (A : Ideal (𝓞 K))
    · rw [TauCeti.IdealArithmeticFunction.moebius_apply_of_squarefree hA]; simp
    · rw [TauCeti.IdealArithmeticFunction.moebius_of_not_squarefree hA, norm_zero]
      exact zero_le_one
  rwa [← hcoe, Complex.norm_real, Real.norm_eq_abs] at hnorm

private theorem isBigO_main_moebius_sum_sub {K : Type*} [Field K] [NumberField K]
    (𝔪 : Modulus K) {k r : ℕ} (hk : 1 ≤ k) (hkr : 1 < k * r) :
    (fun X : ℝ ↦ rayResidue 𝔪 ^ r * X ^ r *
      (∑ 𝔞 ∈ idealsPrimeToBounded 𝔪 (X ^ ((k : ℝ)⁻¹)),
        (UniqueFactorizationMonoid.moebius (𝔞 : Ideal (𝓞 K)) : ℝ) /
          (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ) ^ ((r : ℝ) * (k : ℝ))) -
      tupleMainTermCoeff 𝔪 k r * X ^ r) =O[atTop] fun X : ℝ ↦ X ^ ((k : ℝ)⁻¹) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  have hrk : (1 : ℝ) < (r : ℝ) * (k : ℝ) := by rw [mul_comm]; exact_mod_cast hkr
  have htail := (lem_sum_moebius_to_dedekindZeta 𝔪 hrk).comp_tendsto
    (tendsto_rpow_atTop (inv_pos.mpr hk_pos))
  have hmul := ((isBigO_refl (fun X : ℝ ↦ X ^ r) atTop).const_mul_left
    (rayResidue 𝔪 ^ r)).mul htail
  refine hmul.congr' (Filter.Eventually.of_forall fun X ↦ ?_) ?_
  · dsimp only [Function.comp_apply]; rw [tupleMainTermCoeff_def, div_eq_mul_inv]; ring
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
    have hX0 : 0 < X := zero_lt_one.trans_le hX
    dsimp only [Function.comp_apply]
    rw [← Real.rpow_natCast X r, ← Real.rpow_mul hX0.le, ← Real.rpow_add hX0]
    congr 1; field_simp [hk_ne]; ring

private theorem isBigO_secondary_sum_of_delta {K : Type*} [Field K] [NumberField K]
    (𝔪 : Modulus K) {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) {δ : ℝ} (hδ1 : δ ≤ 1) :
    (fun X : ℝ ↦ X ^ ((r : ℝ) - δ) *
      ∑ 𝔞 ∈ idealsPrimeToBounded 𝔪 (X ^ ((k : ℝ)⁻¹)),
        ((Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ) ^ ((k : ℝ) * ((r : ℝ) - δ)))⁻¹) =O[atTop]
      tupleErrorRateOfDelta δ k r := by
  set s : ℝ := (k : ℝ) * ((r : ℝ) - δ)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  have hs0 : 0 ≤ s := mul_nonneg hk_pos.le (sub_nonneg.mpr (hδ1.trans (Nat.one_le_cast.mpr hr)))
  have htend : Tendsto (fun X : ℝ ↦ X ^ ((k : ℝ)⁻¹)) atTop atTop :=
    tendsto_rpow_atTop (inv_pos.mpr hk_pos)
  rcases lt_trichotomy s 1 with hslt | hseq | hsgt
  · have hmul := (isBigO_refl (fun X : ℝ ↦ X ^ ((r : ℝ) - δ)) atTop).mul
      ((lem_sum_rpow_neg_lt_one 𝔪 hs0 hslt).comp_tendsto htend)
    refine hmul.congr' (Filter.Eventually.of_forall fun _ ↦ rfl) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
    have hX0 : 0 < X := zero_lt_one.trans_le hX
    dsimp only [Function.comp_apply]
    rw [tupleErrorRateOfDelta_of_lt_one hslt, ← Real.rpow_mul hX0.le, ← Real.rpow_add hX0]
    congr 1; dsimp only [s]; field_simp [hk_ne]; ring
  · have hsum_one : (fun X : ℝ ↦ ∑ 𝔞 ∈ idealsPrimeToBounded 𝔪 (X ^ ((k : ℝ)⁻¹)),
        ((Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ) ^ s)⁻¹) =O[atTop]
        fun X : ℝ ↦ Real.log (X ^ ((k : ℝ)⁻¹)) :=
      ((lem_sum_rpow_neg_eq_one 𝔪).comp_tendsto htend).congr'
        (Filter.Eventually.of_forall fun _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
          rw [hseq, Real.rpow_one])
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hlog : (fun X : ℝ ↦ Real.log (X ^ ((k : ℝ)⁻¹))) =O[atTop] Real.log := by
      refine IsBigO.of_bound (k : ℝ)⁻¹ ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
      rw [Real.log_rpow (zero_lt_one.trans_le hX), norm_mul,
        Real.norm_of_nonneg (inv_nonneg.mpr hk_pos.le)]
    exact ((isBigO_refl (fun X : ℝ ↦ X ^ ((r : ℝ) - δ)) atTop).mul (hsum_one.trans hlog)).congr'
      (Filter.Eventually.of_forall fun _ ↦ rfl)
      (Filter.Eventually.of_forall fun X ↦ (tupleErrorRateOfDelta_of_eq_one hseq X).symm)
  · have hmul := (isBigO_refl (fun X : ℝ ↦ X ^ ((r : ℝ) - δ)) atTop).mul
      ((lem_sum_rpow_neg_gt_one 𝔪 hsgt).comp_tendsto htend)
    refine hmul.congr' (Filter.Eventually.of_forall fun _ ↦ rfl)
      (Filter.Eventually.of_forall fun X ↦ ?_)
    dsimp only [Function.comp_apply]; rw [mul_one, tupleErrorRateOfDelta_of_gt_one hsgt]

private theorem isBigO_rpow_inv_tupleErrorRateOfDelta {k r : ℕ} (hk : 1 ≤ k) (δ : ℝ) :
    (fun X : ℝ ↦ X ^ ((k : ℝ)⁻¹)) =O[atTop] tupleErrorRateOfDelta δ k r := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  rcases lt_trichotomy ((k : ℝ) * ((r : ℝ) - δ)) 1 with hslt | hseq | hsgt
  · exact (isBigO_refl (fun X : ℝ ↦ X ^ ((k : ℝ)⁻¹)) atTop).congr'
      (Filter.Eventually.of_forall fun _ ↦ rfl)
      (Filter.Eventually.of_forall fun X ↦ (tupleErrorRateOfDelta_of_lt_one hslt X).symm)
  · have hrd : (r : ℝ) - δ = (k : ℝ)⁻¹ := by field_simp [hk_ne] at hseq ⊢; linarith
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop (Real.exp 1)] with X hX
    have hX0 : 0 ≤ X := (Real.exp_pos 1).le.trans hX
    have hlog1 : 1 ≤ Real.log X := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hX
    rw [tupleErrorRateOfDelta_of_eq_one hseq, hrd, one_mul,
      Real.norm_of_nonneg (Real.rpow_nonneg hX0 _),
      Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hX0 _) (zero_le_one.trans hlog1))]
    exact le_mul_of_one_le_right (Real.rpow_nonneg hX0 _) hlog1
  · have hlt : (k : ℝ)⁻¹ < (r : ℝ) - δ := by rw [inv_eq_one_div, div_lt_iff₀ hk_pos]; linarith
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
    have hX0 : 0 ≤ X := zero_le_one.trans hX
    rw [tupleErrorRateOfDelta_of_gt_one hsgt, one_mul,
      Real.norm_of_nonneg (Real.rpow_nonneg hX0 _), Real.norm_of_nonneg (Real.rpow_nonneg hX0 _)]
    exact Real.rpow_le_rpow_of_exponent_le hX hlt.le

/-- General $\delta$-parameterized asymptotic formula for the counting function
$Q_K^{k,r}(X; \boldsymbol{\mathfrak{A}})$ of relatively $k$-free $r$-tuples of ideals in
prescribed ray classes modulo $\mathfrak{m}$: assuming $1 \le k$, $1 \le r$, $1 < kr$, and a
ray-class ideal-counting error $O(Y^{1 - \delta})$ with $0 < \delta \le 1$, the counting function
satisfies $Q_K^{k,r}(X; \boldsymbol{\mathfrak{A}}) - C_{K,\mathfrak{m},k,r} X^r =
O(E_{\delta,k,r}(X))$ as $X \to \infty$. -/
theorem isBigO_relKFreeRayClassTupleCount_of_delta {K : Type*} [Field K] [NumberField K]
    (𝔪 : Modulus K) {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) (hkr : 1 < k * r)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hO : ∀ 𝔄 : RayClassGroup 𝔪,
      (fun Y : ℝ ↦ (idealCountRayClass 𝔪 Y 𝔄 : ℝ) - rayResidue 𝔪 * Y) =O[atTop]
        fun Y : ℝ ↦ Y ^ (1 - δ))
    (𝔄 : Fin r → RayClassGroup 𝔪) :
    (fun X : ℝ ↦
      (relKFreeRayClassTupleCount 𝔪 k r X 𝔄 : ℝ) - tupleMainTermCoeff 𝔪 k r * X ^ r)
      =O[atTop] tupleErrorRateOfDelta δ k r := by
  obtain ⟨C, _, hC⟩ := exists_uniform_bound_prod_idealCountRayClass 𝔪 r hδ0 hδ1 hO
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  let S : ℝ → ℝ := fun X ↦ rayResidue 𝔪 ^ r * X ^ r *
    ∑ 𝔞 ∈ idealsPrimeToBounded 𝔪 (X ^ ((k : ℝ)⁻¹)),
      (UniqueFactorizationMonoid.moebius (𝔞 : Ideal (𝓞 K)) : ℝ) /
        (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ) ^ ((r : ℝ) * (k : ℝ))
  have hR₁_sec : (fun X : ℝ ↦ (relKFreeRayClassTupleCount 𝔪 k r X 𝔄 : ℝ) - S X) =O[atTop]
      fun X : ℝ ↦ X ^ ((r : ℝ) - δ) *
        ∑ 𝔞 ∈ idealsPrimeToBounded 𝔪 (X ^ ((k : ℝ)⁻¹)),
          ((Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ) ^ ((k : ℝ) * ((r : ℝ) - δ)))⁻¹ := by
    refine IsBigO.of_bound C ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
    have hX0 : 0 < X := zero_lt_one.trans_le hX
    rw [relKFreeRayClassTupleCount_eq_sum_moebius_real 𝔪 hk hr hX0 𝔄]
    have hS_eq : S X = ∑ 𝔞 ∈ idealsPrimeToBounded 𝔪 (X ^ ((k : ℝ)⁻¹)),
        (UniqueFactorizationMonoid.moebius (𝔞 : Ideal (𝓞 K)) : ℝ) *
          (rayResidue 𝔪 ^ r * (X / (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ) ^ k) ^ r) := by
      dsimp only [S]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun 𝔞 _ ↦ ?_
      have hrk_eq : (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ) ^ ((r : ℝ) * (k : ℝ)) =
          ((Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ) ^ k) ^ r := by
        rw [show (r : ℝ) * (k : ℝ) = ((k * r : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast, pow_mul]
      rw [hrk_eq, div_pow, div_eq_mul_inv, div_eq_mul_inv]; ring
    rw [hS_eq, ← Finset.sum_sub_distrib, Real.norm_eq_abs,
      Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hX0.le _)
        (Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _))),
      ← mul_assoc, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun 𝔞 h𝔞 ↦ ?_)
    have hN_le : (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ) ≤ X ^ ((k : ℝ)⁻¹) :=
      mem_idealsPrimeToBounded_iff.mp h𝔞
    have hN0 : (0 : ℝ) < (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ) :=
      zero_lt_one.trans_le (one_le_absNorm_primeTo_real 𝔞)
    have hNk_le : (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ) ^ k ≤ X := by
      calc (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ) ^ k
          = (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ) ^ (k : ℝ) := (Real.rpow_natCast _ k).symm
        _ ≤ (X ^ ((k : ℝ)⁻¹)) ^ (k : ℝ) := Real.rpow_le_rpow hN0.le hN_le hk_pos.le
        _ = X := by rw [← Real.rpow_mul hX0.le, inv_mul_cancel₀ hk_ne, Real.rpow_one]
    have hY1 : 1 ≤ X / (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ) ^ k :=
      (one_le_div (pow_pos hN0 k)).mpr hNk_le
    rw [idealMoebius_def, ← mul_sub, abs_mul]
    have hprod_le := hC (fun i ↦ 𝔄 i * (idealClass 𝔪 𝔞)⁻¹ ^ k) hY1
    refine ((mul_le_mul (abs_moebius_ideal_le_one 𝔞) hprod_le (abs_nonneg _)
      zero_le_one).trans_eq (one_mul _)).trans_eq ?_
    rw [Real.div_rpow hX0.le (pow_nonneg hN0.le k), ← Real.rpow_natCast _ k,
      ← Real.rpow_mul hN0.le, div_eq_mul_inv, mul_assoc]
  have hR₁ := hR₁_sec.trans (isBigO_secondary_sum_of_delta 𝔪 hk hr hδ1)
  have hR₂ : (fun X : ℝ ↦ S X - tupleMainTermCoeff 𝔪 k r * X ^ r) =O[atTop]
      tupleErrorRateOfDelta δ k r :=
    (isBigO_main_moebius_sum_sub 𝔪 hk hkr).trans (isBigO_rpow_inv_tupleErrorRateOfDelta hk δ)
  exact (hR₁.add hR₂).congr' (Filter.Eventually.of_forall fun X ↦ by ring)
    (Filter.Eventually.of_forall fun _ ↦ rfl)

/-! ### 2. Specialization to Lang's Exponent $\delta = [K : \mathbb{Q}]^{-1}$ -/

/-- Asymptotic formula for $Q_K^{k,r}(X; \boldsymbol{\mathfrak{A}})$ with Lang's ray-class
exponent $\delta = [K : \mathbb{Q}]^{-1}$, proved unconditionally under standard Lean axioms. -/
theorem isBigO_relKFreeRayClassTupleCount_inv_finrank {K : Type*} [Field K] [NumberField K]
    (𝔪 : Modulus K) {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) (hkr : 1 < k * r)
    (𝔄 : Fin r → RayClassGroup 𝔪) :
    (fun X : ℝ ↦
      (relKFreeRayClassTupleCount 𝔪 k r X 𝔄 : ℝ) - tupleMainTermCoeff 𝔪 k r * X ^ r)
      =O[atTop] tupleErrorRateOfDelta ((Module.finrank ℚ K : ℝ)⁻¹) k r :=
  isBigO_relKFreeRayClassTupleCount_of_delta 𝔪 hk hr hkr
    (inv_pos.mpr (Nat.cast_pos.mpr Module.finrank_pos))
    (inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr Module.finrank_pos))
    (thm_lang_asymptotic_formula 𝔪) 𝔄

/-! ### 3. Unified Main Asymptotic Formula and Error-Term Regimes -/

/-- Main asymptotic formula for relatively $k$-free $r$-tuples of integral ideals in prescribed
ray classes modulo $\mathfrak{m}$: for $1 \le k$, $1 \le r$, and $1 < kr$,
$Q_K^{k,r}(X; \boldsymbol{\mathfrak{A}}) = C_{K,\mathfrak{m},k,r} X^r +
O(E_{K,\mathfrak{m},k,r}(X))$ as $X \to \infty$. -/
theorem thm_main_theorem {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K)
    {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) (hkr : 1 < k * r)
    (𝔄 : Fin r → RayClassGroup 𝔪) :
    (fun X : ℝ ↦
      (relKFreeRayClassTupleCount 𝔪 k r X 𝔄 : ℝ) - tupleMainTermCoeff 𝔪 k r * X ^ r)
      =O[atTop] tupleErrorRate 𝔪 k r :=
  (isBigO_relKFreeRayClassTupleCount_of_delta 𝔪 hk hr hkr
    (deltaModulus_pos 𝔪) (deltaModulus_le_one 𝔪) (isBigO_idealCountRayClass_sub_deltaModulus 𝔪)
    𝔄).congr' (Filter.Eventually.of_forall fun _ ↦ rfl)
    (Filter.Eventually.of_forall fun X ↦ (tupleErrorRate_eq_tupleErrorRateOfDelta 𝔪 k r X).symm)

/-- Subcritical error-term regime of the main asymptotic formula: when
$k(r - \delta_d(\mathfrak{m})) < 1$, the remainder is $O(X^{1/k})$. -/
theorem thm_main_theorem_lt_one {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K)
    {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) (hkr : 1 < k * r)
    (hreg : (k : ℝ) * ((r : ℝ) - deltaModulus 𝔪) < 1)
    (𝔄 : Fin r → RayClassGroup 𝔪) :
    (fun X : ℝ ↦
      (relKFreeRayClassTupleCount 𝔪 k r X 𝔄 : ℝ) - tupleMainTermCoeff 𝔪 k r * X ^ r)
      =O[atTop] fun X : ℝ ↦ X ^ ((k : ℝ)⁻¹) :=
  (thm_main_theorem 𝔪 hk hr hkr 𝔄).congr' (Filter.Eventually.of_forall fun _ ↦ rfl)
    (Filter.Eventually.of_forall fun X ↦ by
      rw [tupleErrorRate_eq_tupleErrorRateOfDelta, tupleErrorRateOfDelta_of_lt_one hreg])

/-- Critical error-term regime of the main asymptotic formula: when
$k(r - \delta_d(\mathfrak{m})) = 1$, the remainder is
$O(X^{r - \delta_d(\mathfrak{m})} \log X)$. -/
theorem thm_main_theorem_eq_one {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K)
    {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) (hkr : 1 < k * r)
    (hreg : (k : ℝ) * ((r : ℝ) - deltaModulus 𝔪) = 1)
    (𝔄 : Fin r → RayClassGroup 𝔪) :
    (fun X : ℝ ↦
      (relKFreeRayClassTupleCount 𝔪 k r X 𝔄 : ℝ) - tupleMainTermCoeff 𝔪 k r * X ^ r)
      =O[atTop] fun X : ℝ ↦ X ^ ((r : ℝ) - deltaModulus 𝔪) * Real.log X :=
  (thm_main_theorem 𝔪 hk hr hkr 𝔄).congr' (Filter.Eventually.of_forall fun _ ↦ rfl)
    (Filter.Eventually.of_forall fun X ↦ by
      rw [tupleErrorRate_eq_tupleErrorRateOfDelta, tupleErrorRateOfDelta_of_eq_one hreg])

/-- Supercritical error-term regime of the main asymptotic formula: when
$1 < k(r - \delta_d(\mathfrak{m}))$, the remainder is $O(X^{r - \delta_d(\mathfrak{m})})$. -/
theorem thm_main_theorem_gt_one {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K)
    {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) (hkr : 1 < k * r)
    (hreg : 1 < (k : ℝ) * ((r : ℝ) - deltaModulus 𝔪))
    (𝔄 : Fin r → RayClassGroup 𝔪) :
    (fun X : ℝ ↦
      (relKFreeRayClassTupleCount 𝔪 k r X 𝔄 : ℝ) - tupleMainTermCoeff 𝔪 k r * X ^ r)
      =O[atTop] fun X : ℝ ↦ X ^ ((r : ℝ) - deltaModulus 𝔪) :=
  (thm_main_theorem 𝔪 hk hr hkr 𝔄).congr' (Filter.Eventually.of_forall fun _ ↦ rfl)
    (Filter.Eventually.of_forall fun X ↦ by
      rw [tupleErrorRate_eq_tupleErrorRateOfDelta, tupleErrorRateOfDelta_of_gt_one hreg])

/-- Tuple formulation of the main asymptotic formula under the hypothesis $1 \le k$, $1 \le r$,
and $(k, r) \ne (1, 1)$. -/
theorem thm_main_theorem_tuples {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K)
    {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) (hne : (k, r) ≠ (1, 1))
    (𝔄 : Fin r → RayClassGroup 𝔪) :
    (fun X : ℝ ↦
      (relKFreeRayClassTupleCount 𝔪 k r X 𝔄 : ℝ) - tupleMainTermCoeff 𝔪 k r * X ^ r)
      =O[atTop] tupleErrorRate 𝔪 k r := by
  have hkr : 1 < k * r := by
    rcases eq_or_lt_of_le hk with rfl | hk2
    · rcases eq_or_lt_of_le hr with rfl | hr2
      · exact False.elim (hne rfl)
      · simpa using hr2
    · nlinarith
  exact thm_main_theorem 𝔪 hk hr hkr 𝔄

/-! ### 4. Simplification of the Error Term for $d \ge 2$ and $r \ge 2$ -/

/-- When $[K : \mathbb{Q}] \ge 2$, $1 \le k$, and $2 \le r$, the exponent saving satisfies
$\delta_d(\mathfrak{m}) < 1$ and $1 < k(r - \delta_d(\mathfrak{m}))$. -/
theorem one_lt_mul_sub_deltaModulus_of_two_le {K : Type*} [Field K] [NumberField K]
    (𝔪 : Modulus K) {k r : ℕ} (hd : 2 ≤ Module.finrank ℚ K) (hk : 1 ≤ k) (hr : 2 ≤ r) :
    deltaModulus 𝔪 < 1 ∧ 1 < (k : ℝ) * ((r : ℝ) - deltaModulus 𝔪) := by
  have hδ : deltaModulus 𝔪 < 1 := by
    rw [deltaModulus_eq_landauRayExponent]
    exact PaperLib.NumberField.landauRayExponent_lt_one_of_two_le_finrank 𝔪 hd
  have hk' : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hr' : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  exact ⟨hδ, by nlinarith⟩

/-- For any number field $K$ of degree $[K : \mathbb{Q}] \ge 2$, any $1 \le k$, and any $2 \le r$,
all exceptional error regimes vanish and the error term is $O(X^{r - \delta_d(\mathfrak{m})})$. -/
theorem rem_error_r_at_least_two {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K)
    {k r : ℕ} (hd : 2 ≤ Module.finrank ℚ K) (hk : 1 ≤ k) (hr : 2 ≤ r)
    (𝔄 : Fin r → RayClassGroup 𝔪) :
    (fun X : ℝ ↦
      (relKFreeRayClassTupleCount 𝔪 k r X 𝔄 : ℝ) - tupleMainTermCoeff 𝔪 k r * X ^ r)
      =O[atTop] fun X : ℝ ↦ X ^ ((r : ℝ) - deltaModulus 𝔪) :=
  thm_main_theorem_gt_one 𝔪 hk (by omega) (by nlinarith)
    (one_lt_mul_sub_deltaModulus_of_two_le 𝔪 hd hk hr).2 𝔄

/-! ### 5. Ray-Class Equidistribution and Sittinger's Formula -/

private theorem isLittleO_rpow_of_lt {a b : ℝ} (hab : a < b) :
    (fun X : ℝ ↦ X ^ a) =o[atTop] fun X : ℝ ↦ X ^ b := by
  rw [isLittleO_iff_tendsto']
  · have hinv : Tendsto (fun X : ℝ ↦ (X ^ (b - a))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop (sub_pos.mpr hab))
    refine hinv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
    have hXa : X ^ a ≠ 0 := (Real.rpow_pos_of_pos hX a).ne'
    have hXb : X ^ b = X ^ a * X ^ (b - a) := by rw [← Real.rpow_add hX, add_sub_cancel]
    rw [hXb, div_mul_eq_div_div, div_self hXa, one_div]
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX h0
    exact False.elim ((Real.rpow_pos_of_pos hX b).ne' h0)

private theorem tendsto_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {c : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (c i))) :
    Tendsto (fun X : ℝ ↦ ∑ i ∈ s, f i X) atTop (𝓝 (∑ i ∈ s, c i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem tupleErrorRateOfDelta_isLittleO_pow {δ : ℝ} (hδ0 : 0 < δ)
    {k r : ℕ} (hk : 1 ≤ k) (hkr : 1 < k * r) :
    tupleErrorRateOfDelta δ k r =o[atTop] fun X : ℝ ↦ X ^ r := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hkr' : (1 : ℝ) < (k : ℝ) * (r : ℝ) := by exact_mod_cast hkr
  have hkinv_lt : (k : ℝ)⁻¹ < (r : ℝ) := by rw [inv_eq_one_div, div_lt_iff₀ hk_pos]; linarith
  rcases lt_trichotomy ((k : ℝ) * ((r : ℝ) - δ)) 1 with hslt | hseq | hsgt
  · exact (isLittleO_rpow_of_lt hkinv_lt).congr'
      (Filter.Eventually.of_forall fun X ↦ (tupleErrorRateOfDelta_of_lt_one hslt X).symm)
      (Filter.Eventually.of_forall fun X ↦ Real.rpow_natCast X r)
  · refine ((isBigO_refl (fun X : ℝ ↦ X ^ ((r : ℝ) - δ)) atTop).mul_isLittleO
      (isLittleO_log_rpow_atTop hδ0)).congr'
      (Filter.Eventually.of_forall fun X ↦ (tupleErrorRateOfDelta_of_eq_one hseq X).symm) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
    rw [← Real.rpow_add hX, sub_add_cancel, Real.rpow_natCast]
  · exact (isLittleO_rpow_of_lt (by linarith : (r : ℝ) - δ < (r : ℝ))).congr'
      (Filter.Eventually.of_forall fun X ↦ (tupleErrorRateOfDelta_of_gt_one hsgt X).symm)
      (Filter.Eventually.of_forall fun X ↦ Real.rpow_natCast X r)

private theorem tendsto_div_of_sub_isLittleO {f g : ℝ → ℝ} {c : ℝ}
    (h : (fun X : ℝ ↦ f X - c * g X) =o[atTop] g) (hg : ∀ᶠ X in atTop, g X ≠ 0) :
    Tendsto (fun X : ℝ ↦ f X / g X) atTop (𝓝 c) := by
  have hc := h.tendsto_div_nhds_zero.add_const c
  rw [zero_add] at hc
  refine hc.congr' ?_
  filter_upwards [hg] with X hX
  rw [sub_div, mul_div_cancel_right₀ c hX, sub_add_cancel]

/-- Normalized asymptotic density limit for relatively $k$-free $r$-tuples in prescribed ray
classes modulo $\mathfrak{m}$: $\lim_{X \to \infty} Q_K^{k,r}(X; \boldsymbol{\mathfrak{A}}) / X^r
= C_{K,\mathfrak{m},k,r}$, proved under standard Lean axioms. -/
theorem tendsto_relKFreeRayClassTupleCount_div_pow {K : Type*} [Field K] [NumberField K]
    (𝔪 : Modulus K) {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) (hkr : 1 < k * r)
    (𝔄 : Fin r → RayClassGroup 𝔪) :
    Tendsto (fun X : ℝ ↦ (relKFreeRayClassTupleCount 𝔪 k r X 𝔄 : ℝ) / X ^ r)
      atTop (𝓝 (tupleMainTermCoeff 𝔪 k r)) := by
  have ho := (isBigO_relKFreeRayClassTupleCount_inv_finrank 𝔪 hk hr hkr 𝔄).trans_isLittleO
    (tupleErrorRateOfDelta_isLittleO_pow (inv_pos.mpr (Nat.cast_pos.mpr Module.finrank_pos))
      hk hkr)
  refine tendsto_div_of_sub_isLittleO ho ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
  exact (pow_pos (zero_lt_one.trans_le hX) r).ne'

/-- Equidistribution of relatively $k$-free $r$-tuples of integral ideals prime to $\mathfrak{m}$
among all $(h_K^{\mathfrak{m}})^r$ tuples of ray classes modulo $\mathfrak{m}$. -/
theorem rem_equidistribution_tuples {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K)
    [Fintype (RayClassGroup 𝔪)] {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) (hkr : 1 < k * r)
    (𝔄 : Fin r → RayClassGroup 𝔪) :
    Tendsto
      (fun X : ℝ ↦ (relKFreeRayClassTupleCount 𝔪 k r X 𝔄 : ℝ) /
        ∑ 𝔅 : Fin r → RayClassGroup 𝔪, (relKFreeRayClassTupleCount 𝔪 k r X 𝔅 : ℝ))
      atTop (𝓝 (((rayClassNumber 𝔪 : ℝ) ^ r)⁻¹)) := by
  have hnum := tendsto_relKFreeRayClassTupleCount_div_pow 𝔪 hk hr hkr 𝔄
  have hden_sum := tendsto_finset_sum_real Finset.univ fun 𝔅 : Fin r → RayClassGroup 𝔪 ↦ fun _ ↦
    tendsto_relKFreeRayClassTupleCount_div_pow 𝔪 hk hr hkr 𝔅
  have hcard : (∑ _ : Fin r → RayClassGroup 𝔪, tupleMainTermCoeff 𝔪 k r) =
      (rayClassNumber 𝔪 : ℝ) ^ r * tupleMainTermCoeff 𝔪 k r := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      ← Nat.card_eq_fintype_card, ← rayClassNumber_def, nsmul_eq_mul, Nat.cast_pow]
  rw [hcard] at hden_sum
  have hc_pos : 0 < tupleMainTermCoeff 𝔪 k r := tupleMainTermCoeff_pos 𝔪 (mul_comm k r ▸ hkr)
  have hh_pos : (0 : ℝ) < (rayClassNumber 𝔪 : ℝ) ^ r :=
    pow_pos (Nat.cast_pos.mpr (rayClassNumber_pos 𝔪)) r
  have hquot := hnum.div hden_sum (mul_pos hh_pos hc_pos).ne'
  rw [show tupleMainTermCoeff 𝔪 k r / ((rayClassNumber 𝔪 : ℝ) ^ r * tupleMainTermCoeff 𝔪 k r) =
    ((rayClassNumber 𝔪 : ℝ) ^ r)⁻¹ by field_simp [hc_pos.ne', hh_pos.ne']] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
  dsimp only [Pi.div_apply]
  rw [← Finset.sum_div, div_div_div_cancel_right₀ (pow_pos (zero_lt_one.trans_le hX) r).ne']

/-- Equidistribution of $k$-free integral ideals prime to $\mathfrak{m}$ ($k \ge 2$) among the
$h_K^{\mathfrak{m}}$ ray classes modulo $\mathfrak{m}$. -/
theorem rem_equidistribution_rayClass {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K)
    [Fintype (RayClassGroup 𝔪)] {k : ℕ} (hk : 2 ≤ k) (𝔄 : RayClassGroup 𝔪) :
    Tendsto
      (fun X : ℝ ↦ (kFreeRayClassCount 𝔪 k X 𝔄 : ℝ) /
        ∑ 𝔅 : RayClassGroup 𝔪, (kFreeRayClassCount 𝔪 k X 𝔅 : ℝ))
      atTop (𝓝 ((rayClassNumber 𝔪 : ℝ)⁻¹)) := by
  have h := rem_equidistribution_tuples 𝔪 (by omega) le_rfl (by omega : 1 < k * 1)
    (fun _ : Fin 1 ↦ 𝔄)
  rw [pow_one] at h
  refine h.congr fun X ↦ ?_
  rw [relKFreeRayClassTupleCount_one]
  congr 1
  let e : (Fin 1 → RayClassGroup 𝔪) ≃ RayClassGroup 𝔪 := Equiv.funUnique (Fin 1) (RayClassGroup 𝔪)
  rw [← e.sum_comp (fun ℭ ↦ (kFreeRayClassCount 𝔪 k X ℭ : ℝ))]
  refine Finset.sum_congr rfl fun 𝔅 _ ↦ ?_
  have h𝔅 : 𝔅 = fun _ : Fin 1 ↦ e 𝔅 := funext fun i ↦ by rw [Fin.eq_zero i]; rfl
  conv_lhs => rw [h𝔅]
  rw [relKFreeRayClassTupleCount_one]

/-- Equidistribution of $k$-free integral ideals of $\mathcal{O}_K$ ($k \ge 2$) among the $h_K$
ordinary ideal classes in $\mathrm{Cl}_K$. -/
theorem rem_equidistribution_classGroup (K : Type*) [Field K] [NumberField K]
    {k : ℕ} (hk : 2 ≤ k) (ℭ : ClassGroup (𝓞 K)) :
    Tendsto
      (fun X : ℝ ↦ (kFreeClassCount K k X ℭ : ℝ) / (kFreeIdealCount K k X : ℝ))
      atTop (𝓝 ((NumberField.classNumber K : ℝ)⁻¹)) := by
  let _ : Fintype (RayClassGroup (Modulus.one K)) := Fintype.ofFinite _
  have h := rem_equidistribution_rayClass (Modulus.one K) hk (oneEquivClassGroup.symm ℭ)
  rw [rayClassNumber_one] at h
  refine h.congr fun X ↦ ?_
  rw [← kFreeClassCount_eq_kFreeRayClassCount_one K k X ℭ, ← sum_kFreeClassCount K k X,
    Nat.cast_sum]
  congr 1
  rw [← oneEquivClassGroup.symm.toEquiv.sum_comp
    (fun 𝔅 ↦ (kFreeRayClassCount (Modulus.one K) k X 𝔅 : ℝ))]
  exact Finset.sum_congr rfl fun 𝔇 _ ↦
    congrArg Nat.cast (kFreeClassCount_eq_kFreeRayClassCount_one K k X 𝔇).symm

/-- Sittinger's asymptotic density formula for relatively $k$-free $r$-tuples of integral ideals
of $\mathcal{O}_K$: for $1 \le k$, $1 \le r$, and $1 < kr$,
$\lim_{X \to \infty} Q_K^{k,r}(X) / \mathcal{H}_K(X)^r = \zeta_K(rk)^{-1}$, proved under standard
Lean axioms. -/
theorem rem_sittinger_limit (K : Type*) [Field K] [NumberField K]
    {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) (hkr : 1 < k * r) :
    Tendsto
      (fun X : ℝ ↦ (relKFreeTupleCount K k r X : ℝ) / ((idealCount K X : ℝ) ^ r))
      atTop (𝓝 ((dedekindZetaReal K (r * k : ℝ))⁻¹)) := by
  let _ : Fintype (RayClassGroup (Modulus.one K)) := Fintype.ofFinite _
  have hh_pos : (0 : ℝ) < NumberField.classNumber K :=
    Nat.cast_pos.mpr (rayClassNumber_one K ▸ rayClassNumber_pos (Modulus.one K))
  have hρ_pos : 0 < NumberField.dedekindZeta_residue K := by
    have h1 := rayResidue_pos (Modulus.one K)
    rw [rayResidue_one] at h1
    exact (div_pos_iff_of_pos_right hh_pos).mp h1
  have hnum_sum := tendsto_finset_sum_real Finset.univ
    fun 𝔄 : Fin r → RayClassGroup (Modulus.one K) ↦ fun _ ↦
      tendsto_relKFreeRayClassTupleCount_div_pow (Modulus.one K) hk hr hkr 𝔄
  have hnum_lim : (∑ _ : Fin r → RayClassGroup (Modulus.one K),
      tupleMainTermCoeff (Modulus.one K) k r) =
      NumberField.dedekindZeta_residue K ^ r / dedekindZetaReal K (r * k : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      ← Nat.card_eq_fintype_card, ← rayClassNumber_def, rayClassNumber_one, nsmul_eq_mul,
      Nat.cast_pow, tupleMainTermCoeff_def, eulerFactorModulus_one, mul_one, rayResidue_one,
      div_pow]
    field_simp [hh_pos.ne']
  rw [hnum_lim] at hnum_sum
  have hnum : Tendsto (fun X : ℝ ↦ (relKFreeTupleCount K k r X : ℝ) / X ^ r)
      atTop (𝓝 (NumberField.dedekindZeta_residue K ^ r / dedekindZetaReal K (r * k : ℝ))) :=
    hnum_sum.congr fun X ↦ by
      rw [← Finset.sum_div, ← Nat.cast_sum, ← relKFreeTupleCount_eq_sum_rayClass_one K k r X]
  have hexp_lt : 1 - (Module.finrank ℚ K : ℝ)⁻¹ < 1 :=
    sub_lt_self 1 (inv_pos.mpr (Nat.cast_pos.mpr Module.finrank_pos))
  have hH_o := (thm_dedekind_weber_ideal_count K).trans_isLittleO
    ((isLittleO_rpow_of_lt hexp_lt).congr' (Filter.Eventually.of_forall fun _ ↦ rfl)
      (Filter.Eventually.of_forall fun X ↦ Real.rpow_one X))
  have hH : Tendsto (fun X : ℝ ↦ (idealCount K X : ℝ) / X)
      atTop (𝓝 (NumberField.dedekindZeta_residue K)) := by
    refine tendsto_div_of_sub_isLittleO hH_o ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
    exact (zero_lt_one.trans_le hX).ne'
  have hden := (hH.pow r).congr fun X ↦ div_pow _ _ r
  have hρr_ne : NumberField.dedekindZeta_residue K ^ r ≠ 0 := (pow_pos hρ_pos r).ne'
  have hquot := hnum.div hden hρr_ne
  rw [show (NumberField.dedekindZeta_residue K ^ r / dedekindZetaReal K (r * k : ℝ)) /
      NumberField.dedekindZeta_residue K ^ r = (dedekindZetaReal K (r * k : ℝ))⁻¹ by
    field_simp [hρr_ne]] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
  dsimp only [Pi.div_apply]
  rw [div_div_div_cancel_right₀ (pow_pos (zero_lt_one.trans_le hX) r).ne']

end Papers.arxiv_2608_13509

end
