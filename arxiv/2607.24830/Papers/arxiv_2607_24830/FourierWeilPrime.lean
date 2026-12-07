module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taebong Kim, Youngsik Hong, Minsik Kim,
   Sunyoung Choi, Jaewon Jang, Minseo Kim, "A Numerical Realization of Suzuki's
   Weil-Quadratic-Form Operator: The Archimedean Spectral Law, its Universality, and an Operator
   Form of Weil's Positivity Criterion", arXiv:2607.24830 (v3),
   https://arxiv.org/abs/2607.24830. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_24830.PrimeSymbolShift
public import Papers.arxiv_2607_24830.WeilForm

import PaperLib.Analysis.Fourier.PaleyWienerEntire
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Fourier–Weil Representation of the Prime Quadratic Form

Formalizes the Plancherel / Fourier-space representation of the prime-channel Weil quadratic form,
the shifted PNT-mean plus oscillatory-lift decomposition, and an explicit strict-positivity
witness on `H₀¹(-1/2, 1/2)` from Kim, Hong, Kim, Choi, Jang, and Kim (`arXiv:2607.24830v3`,
Sections 3.5–3.6, Results R4–R5).

## Main declarations

* `weilQuadraticForm_primeScrewKernel_eq_fourier`: exact Fourier-space representation
  `weilQuadraticForm primeScrewKernel a v =
    -(1 / π) * ∫ ξ, truncPrimeSymbol (exp(2a)) ξ * ‖intervalFourier a v ξ‖² dξ`.
* `weilQuadraticForm_primeScrewKernel_eq_mean_add_lift`: decomposition into the shifted PNT
  mean `-2 * D_{exp(2a)}(0) * ‖v‖²_{L²}` plus the nonnegative-integrand oscillatory lift.
* `exists_weilQuadraticForm_primeScrewKernel_pos`: concrete witness in `H₀¹(-1/2, 1/2)` with
  strictly positive prime Weil quadratic form.

## Source correspondence (`arXiv:2607.24830v3`)

* Sections 3.5–3.6 (Results R4–R5): `weilQuadraticForm_primeScrewKernel_eq_fourier`,
  `weilQuadraticForm_primeScrewKernel_eq_mean_add_lift`, and
  `exists_weilQuadraticForm_primeScrewKernel_pos`.
-/

public section

namespace Papers.arxiv_2607_24830

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped BigOperators Interval Topology

/-! ### Fourier–Weil representation and positivity lift (Results R4–R5) -/

section FourierWeilPrime

private lemma integrable_of_continuous_support_Icc {a : ℝ} {f : ℝ → ℂ}
    (hf : Continuous f) (hsupp : ∀ x ∉ Set.Icc (-a) a, f x = 0) : Integrable f volume := by
  have hind : f = (Set.Icc (-a) a).indicator f := by
    ext x; by_cases hx : x ∈ Set.Icc (-a) a
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, hsupp x hx]
  rw [hind]
  exact (hf.continuousOn.integrableOn_compact isCompact_Icc).integrable_indicator
    measurableSet_Icc

private lemma intervalIntegrable_mul_star_continuous {a b : ℝ} (hab : a ≤ b)
    {u v : ℝ → ℂ} (hu : Continuous u) (hv : TauCeti.IsInH1Interval a b v) :
    IntervalIntegrable (fun y : ℝ ↦ u y * star (deriv v y)) volume a b :=
  TauCeti.intervalIntegrable_mul_star_of_isInL2Interval hab
    (TauCeti.isInL2Interval_of_continuousOn hu.continuousOn)
    (TauCeti.isInL2Interval_iff.mpr hv.memLp_deriv)

private lemma intervalIntegral_finset_sum_aux {ι : Type*} {a b : ℝ} (s : Finset ι)
    (f : ι → ℝ → ℂ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hs_int : ∀ j ∈ s, IntervalIntegrable (f j) volume a b :=
      fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hsum : IntervalIntegrable (fun x : ℝ ↦ ∑ j ∈ s, f j x) volume a b := by
      clear ih hi hf
      induction s using Finset.induction_on with
      | empty => simp
      | insert j t hj iht =>
        simp only [Finset.sum_insert hj]
        exact (hs_int j (Finset.mem_insert_self j t)).add
          (iht fun k hk ↦ hs_int k (Finset.mem_insert_of_mem hk))
    simp only [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s)) hsum, ih hs_int]

private lemma bochner_integral_finset_sum_aux {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℂ) (hf : ∀ i ∈ s, Integrable (f i) volume) :
    (∫ x : ℝ, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x : ℝ, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hs_int : ∀ j ∈ s, Integrable (f j) volume :=
      fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hsum : Integrable (fun x : ℝ ↦ ∑ j ∈ s, f j x) volume := by
      clear ih hi hf
      induction s using Finset.induction_on with
      | empty => simp
      | insert j t hj iht =>
        simp only [Finset.sum_insert hj]
        exact (hs_int j (Finset.mem_insert_self j t)).add
          (iht fun k hk ↦ hs_int k (Finset.mem_insert_of_mem hk))
    simp only [Finset.sum_insert hi]
    rw [MeasureTheory.integral_add (hf i (Finset.mem_insert_self i s)) hsum, ih hs_int]

private lemma integrable_real_of_continuous_support_Icc {a : ℝ} {f : ℝ → ℝ}
    (hf : Continuous f) (hsupp : ∀ x ∉ Set.Icc (-a) a, f x = 0) : Integrable f volume := by
  have hind : f = (Set.Icc (-a) a).indicator f := by
    ext x; by_cases hx : x ∈ Set.Icc (-a) a
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, hsupp x hx]
  rw [hind]
  exact (hf.continuousOn.integrableOn_compact isCompact_Icc).integrable_indicator
    measurableSet_Icc

private lemma integrable_zeroExtend {a : ℝ} (ha : 0 < a) {v : ℝ → ℂ}
    (hv : TauCeti.IsInH1ZeroInterval (-a) a v) : Integrable (zeroExtend a v) volume :=
  integrable_of_continuous_support_Icc (continuous_zeroExtend ha hv)
    fun x hx ↦ by rw [zeroExtend_apply, Set.indicator_of_notMem hx]

private lemma memLp_two_zeroExtend {a : ℝ} (ha : 0 < a) {v : ℝ → ℂ}
    (hv : TauCeti.IsInH1ZeroInterval (-a) a v) : MemLp (zeroExtend a v) 2 volume :=
  (memLp_two_iff_integrable_sq_norm (continuous_zeroExtend ha hv).aestronglyMeasurable).mpr
    (@integrable_real_of_continuous_support_Icc a _ ((continuous_zeroExtend ha hv).norm.pow 2)
      fun x hx ↦ by
        rw [zeroExtend_apply, Set.indicator_of_notMem hx, norm_zero, zero_pow two_ne_zero])

private lemma bochnerFourier_zeroExtend_eq {a : ℝ} (ha : 0 < a) {v : ℝ → ℂ} (ξ : ℝ) :
    MeasureTheory.bochnerFourier (zeroExtend a v) ξ =
      ((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) * intervalFourier a v ξ := by
  rw [MeasureTheory.bochnerFourier_def]
  have hfin : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
  rw [hfin, Nat.cast_one, Complex.real_smul]
  congr 1
  have heq : (fun x : ℝ ↦ Complex.exp (-((@inner ℝ ℝ _ x ξ : ℝ) : ℂ) * Complex.I) •
        zeroExtend a v x) =
      (Set.Icc (-a) a).indicator
        (fun x : ℝ ↦ v x * Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ))) := by
    ext x; by_cases hx : x ∈ Set.Icc (-a) a
    · simp only [zeroExtend_apply, Set.indicator_of_mem hx, RCLike.inner_apply, conj_trivial,
        smul_eq_mul, Complex.ofReal_mul]
      rw [mul_comm (Complex.exp _) (v x)]; congr 2; ring
    · simp [hx]
  rw [heq, MeasureTheory.integral_indicator measurableSet_Icc,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -a ≤ a), intervalFourier_apply]

private lemma bochnerFourier_zeroExtend_shift_eq (a L : ℝ)
    {v : ℝ → ℂ} (ξ : ℝ) :
    MeasureTheory.bochnerFourier (fun x : ℝ ↦ zeroExtend a v (x + L)) ξ =
      Complex.exp (Complex.I * (ξ : ℂ) * (L : ℂ)) *
        MeasureTheory.bochnerFourier (zeroExtend a v) ξ := by
  rw [MeasureTheory.bochnerFourier_def, MeasureTheory.bochnerFourier_def]
  have hfin : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
  rw [hfin, Nat.cast_one, Complex.real_smul, Complex.real_smul]
  have hint_eq : (∫ x : ℝ, Complex.exp (-((@inner ℝ ℝ _ x ξ : ℝ) : ℂ) * Complex.I) •
        zeroExtend a v (x + L)) =
      Complex.exp (Complex.I * (ξ : ℂ) * (L : ℂ)) *
        ∫ y : ℝ, Complex.exp (-((@inner ℝ ℝ _ y ξ : ℝ) : ℂ) * Complex.I) •
          zeroExtend a v y := by
    rw [← MeasureTheory.integral_const_mul]
    have hshift := MeasureTheory.integral_add_right_eq_self (μ := volume)
      (fun x : ℝ ↦ Complex.exp (-((@inner ℝ ℝ _ (x - L) ξ : ℝ) : ℂ) * Complex.I) •
        zeroExtend a v x) L
    simp only [add_sub_cancel_right] at hshift
    rw [hshift]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul, Complex.ofReal_sub,
      Complex.ofReal_mul]
    rw [← mul_assoc, ← Complex.exp_add]; congr 2; ring
  rw [hint_eq]; ring

private lemma integrable_norm_sq_intervalFourier {a : ℝ} (ha : 0 < a)
    {v : ℝ → ℂ} (hv : TauCeti.IsInH1ZeroInterval (-a) a v) :
    Integrable (fun ξ : ℝ ↦ ‖intervalFourier a v ξ‖ ^ 2) volume := by
  have hbf_sq : Integrable (fun ξ : ℝ ↦ ‖MeasureTheory.bochnerFourier (zeroExtend a v) ξ‖ ^ 2)
      volume :=
    ((integrable_zeroExtend ha hv).memLp_bochnerFourier_two
      (memLp_two_zeroExtend ha hv)).integrable_norm_pow two_ne_zero
  have heq : (fun ξ : ℝ ↦ ‖intervalFourier a v ξ‖ ^ 2) =
      fun ξ : ℝ ↦ (2 * Real.pi) * ‖MeasureTheory.bochnerFourier (zeroExtend a v) ξ‖ ^ 2 := by
    ext ξ
    rw [bochnerFourier_zeroExtend_eq ha ξ, norm_mul, Complex.norm_of_nonneg (by positivity)]
    have hsq : ((2 * Real.pi) ^ (-(1 : ℝ) / 2)) ^ 2 = (2 * Real.pi)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show (-(1 : ℝ) / 2) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
    rw [mul_pow, hsq]
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    field_simp [hpi]
  rw [heq]
  exact hbf_sq.const_mul (2 * Real.pi)

private lemma aestronglyMeasurable_intervalFourier {a : ℝ} (ha : 0 < a)
    {v : ℝ → ℂ} (hv : TauCeti.IsInH1ZeroInterval (-a) a v) :
    AEStronglyMeasurable (intervalFourier a v) volume := by
  have hbf : MemLp (MeasureTheory.bochnerFourier (zeroExtend a v)) 2 volume :=
    (integrable_zeroExtend ha hv).memLp_bochnerFourier_two (memLp_two_zeroExtend ha hv)
  have heq : intervalFourier a v =
      fun ξ : ℝ ↦ ((2 * Real.pi) ^ ((1 : ℝ) / 2) : ℝ) *
        MeasureTheory.bochnerFourier (zeroExtend a v) ξ := by
    ext ξ
    rw [bochnerFourier_zeroExtend_eq ha ξ, ← mul_assoc, ← Complex.ofReal_mul,
      ← Real.rpow_add (by positivity)]
    norm_num
  rw [heq]
  exact hbf.aestronglyMeasurable.const_mul _

private lemma integral_zeroExtend_shift_pairing {a : ℝ} (ha : 0 < a) (L : ℝ)
    {v : ℝ → ℂ} (hv : TauCeti.IsInH1ZeroInterval (-a) a v) :
    (∫ x : ℝ, zeroExtend a v (x + L) * star (zeroExtend a v x) +
        star (zeroExtend a v (x + L)) * zeroExtend a v x) =
      ((1 / Real.pi : ℝ) : ℂ) *
        ∫ ξ : ℝ, ((Real.cos (ξ * L) * ‖intervalFourier a v ξ‖ ^ 2 : ℝ) : ℂ) := by
  set V : ℝ → ℂ := zeroExtend a v
  let V_L : ℝ → ℂ := fun x ↦ V (x + L)
  have hV_cont := continuous_zeroExtend ha hv
  have hVL_cont : Continuous V_L := hV_cont.comp (continuous_id.add continuous_const)
  have hVL_supp : ∀ x ∉ Set.Icc (-(a + |L|)) (a + |L|), V_L x = 0 := by
    intro x hx
    simp only [Set.mem_Icc, not_and, not_le] at hx
    have hnot : x + L ∉ Set.Icc (-a) a := by
      simp only [Set.mem_Icc, not_and, not_le]
      rcases lt_or_ge x (-(a + |L|)) with hlt | hge
      · exact fun _ ↦ False.elim (by linarith [le_abs_self L])
      · exact fun _ ↦ by linarith [hx hge, neg_abs_le L]
    simp [V_L, V, hnot]
  have hV_int := integrable_zeroExtend ha hv
  have hV_2 := memLp_two_zeroExtend ha hv
  have hVL_int : Integrable V_L volume := integrable_of_continuous_support_Icc hVL_cont hVL_supp
  have hVL_2 : MemLp V_L 2 volume :=
    (memLp_two_iff_integrable_sq_norm hVL_cont.aestronglyMeasurable).mpr
      (@integrable_real_of_continuous_support_Icc (a + |L|) _ (hVL_cont.norm.pow 2)
        fun x hx ↦ by rw [hVL_supp x hx, norm_zero, zero_pow two_ne_zero])
  have hp1 := hVL_int.integral_inner_bochnerFourier_eq hVL_2 hV_int hV_2
  have hp2 := hV_int.integral_inner_bochnerFourier_eq hV_2 hVL_int hVL_2
  have hsum_eq : (∫ x : ℝ, V (x + L) * star (V x) + star (V (x + L)) * V x) =
      ∫ ξ : ℝ, (@inner ℂ ℂ _ (MeasureTheory.bochnerFourier V ξ)
          (MeasureTheory.bochnerFourier V_L ξ) +
        @inner ℂ ℂ _ (MeasureTheory.bochnerFourier V_L ξ)
          (MeasureTheory.bochnerFourier V ξ)) := by
    have hi_v1 : Integrable (fun x : ℝ ↦ @inner ℂ ℂ _ (V x) (V_L x)) volume :=
      (hVL_2.integrable_mul hV_2.star).congr
        (.of_forall fun x ↦ (RCLike.inner_apply (V x) (V_L x)).symm)
    have hi_v2 : Integrable (fun x : ℝ ↦ @inner ℂ ℂ _ (V_L x) (V x)) volume :=
      (hV_2.integrable_mul hVL_2.star).congr
        (.of_forall fun x ↦ (RCLike.inner_apply (V_L x) (V x)).symm)
    have hi_f1 : Integrable (fun ξ : ℝ ↦ @inner ℂ ℂ _ (MeasureTheory.bochnerFourier V ξ)
        (MeasureTheory.bochnerFourier V_L ξ)) volume :=
      ((hVL_int.memLp_bochnerFourier_two hVL_2).integrable_mul
        (hV_int.memLp_bochnerFourier_two hV_2).star).congr
        (.of_forall fun ξ ↦
          (RCLike.inner_apply (MeasureTheory.bochnerFourier V ξ)
            (MeasureTheory.bochnerFourier V_L ξ)).symm)
    have hi_f2 : Integrable (fun ξ : ℝ ↦ @inner ℂ ℂ _ (MeasureTheory.bochnerFourier V_L ξ)
        (MeasureTheory.bochnerFourier V ξ)) volume :=
      ((hV_int.memLp_bochnerFourier_two hV_2).integrable_mul
        (hVL_int.memLp_bochnerFourier_two hVL_2).star).congr
        (.of_forall fun ξ ↦
          (RCLike.inner_apply (MeasureTheory.bochnerFourier V_L ξ)
            (MeasureTheory.bochnerFourier V ξ)).symm)
    have hlhs_add : (∫ x : ℝ, V (x + L) * star (V x) + star (V (x + L)) * V x) =
        (∫ x : ℝ, @inner ℂ ℂ _ (V x) (V_L x)) + ∫ x : ℝ, @inner ℂ ℂ _ (V_L x) (V x) := by
      rw [← MeasureTheory.integral_add hi_v1 hi_v2]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simp only [RCLike.inner_apply, V_L]
      change V (x + L) * star (V x) + star (V (x + L)) * V x =
        V (x + L) * star (V x) + V x * star (V (x + L))
      rw [mul_comm (star (V (x + L))) (V x)]
    rw [hlhs_add, ← hp2, ← hp1, ← MeasureTheory.integral_add hi_f1 hi_f2]
  rw [hsum_eq, ← MeasureTheory.integral_const_mul]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only [V_L, V]
  rw [bochnerFourier_zeroExtend_shift_eq a L ξ, bochnerFourier_zeroExtend_eq ha ξ]
  have hpi_sq : (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
      (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add (by positivity),
      show -(1 : ℝ) / 2 + -(1 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]
  have hstar_if : intervalFourier a v ξ * star (intervalFourier a v ξ) =
      ((‖intervalFourier a v ξ‖ ^ 2 : ℝ) : ℂ) := by
    change intervalFourier a v ξ * (starRingEnd ℂ) (intervalFourier a v ξ) = _
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hcos_eq : Complex.exp (Complex.I * (ξ : ℂ) * (L : ℂ)) +
      Complex.exp (-Complex.I * (ξ : ℂ) * (L : ℂ)) = ((2 * Real.cos (ξ * L) : ℝ) : ℂ) := by
    rw [show Complex.I * (ξ : ℂ) * (L : ℂ) = ((ξ * L : ℝ) : ℂ) * Complex.I by push_cast; ring,
      show -Complex.I * (ξ : ℂ) * (L : ℂ) = (-((ξ * L : ℝ)) : ℂ) * Complex.I by push_cast; ring,
      ← Complex.two_cos]
    push_cast; rfl
  have hexp_conj : (starRingEnd ℂ) (Complex.exp (Complex.I * (ξ : ℂ) * (L : ℂ))) =
      Complex.exp (-Complex.I * (ξ : ℂ) * (L : ℂ)) := by
    rw [← Complex.exp_conj]; simp [mul_comm]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal, hexp_conj]
  set w : ℂ := (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ)
  set F : ℂ := intervalFourier a v ξ
  change Complex.exp (Complex.I * (ξ : ℂ) * (L : ℂ)) * (w * F) * (w * star F) +
      (w * F) * (Complex.exp (-Complex.I * (ξ : ℂ) * (L : ℂ)) * (w * star F)) =
    ((1 / Real.pi : ℝ) : ℂ) * ((Real.cos (ξ * L) * ‖F‖ ^ 2 : ℝ) : ℂ)
  have hring : Complex.exp (Complex.I * (ξ : ℂ) * (L : ℂ)) * (w * F) * (w * star F) +
      (w * F) * (Complex.exp (-Complex.I * (ξ : ℂ) * (L : ℂ)) * (w * star F)) =
      (Complex.exp (Complex.I * (ξ : ℂ) * (L : ℂ)) +
        Complex.exp (-Complex.I * (ξ : ℂ) * (L : ℂ))) * (w * w) * (F * star F) := by ring
  rw [hring, hcos_eq, hpi_sq, hstar_if]; push_cast; ring

/-- Fourier–Weil prime quadratic form representation:
for `0 < a` and `v ∈ H₀¹(-a, a; ℂ)`,
`weilQuadraticForm primeScrewKernel a v =
  -(1 / π) * ∫ ξ, truncPrimeSymbol (exp(2a)) ξ * ‖intervalFourier a v ξ‖² dξ`. -/
theorem weilQuadraticForm_primeScrewKernel_eq_fourier {a : ℝ} (ha : 0 < a)
    {v : ℝ → ℂ} (hv : TauCeti.IsInH1ZeroInterval (-a) a v) :
    weilQuadraticForm primeScrewKernel a v =
      -(1 / Real.pi) * ∫ ξ : ℝ,
        truncPrimeSymbol (Real.exp (2 * a)) ξ * ‖intervalFourier a v ξ‖ ^ 2 := by
  have haa : -a ≤ a := by linarith
  set N : ℕ := ⌊Real.exp (2 * a)⌋₊
  have hint_if2 := integrable_norm_sq_intervalFourier ha hv
  have hif_meas := aestronglyMeasurable_intervalFourier ha hv
  have hinner_swap : ∀ x ∈ Set.uIcc (-a) a,
      (∫ y in (-a)..a, (primeScrewKernel (x - y) : ℂ) * deriv v x * star (deriv v y)) =
      ∑ n ∈ Finset.Icc 2 N,
        ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ) *
          ∫ y in (-a)..a, ((max 0 (|x - y| - Real.log n) : ℝ) : ℂ) *
            deriv v x * star (deriv v y) := by
    intro x hx
    rw [Set.uIcc_of_le haa] at hx
    have hcongr : (∫ y in (-a)..a, (primeScrewKernel (x - y) : ℂ) * deriv v x * star (deriv v y)) =
        ∫ y in (-a)..a, ∑ n ∈ Finset.Icc 2 N,
          ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ) *
            (((max 0 (|x - y| - Real.log n) : ℝ) : ℂ) * deriv v x * star (deriv v y)) := by
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [Set.uIcc_of_le haa] at hy
      have hfl : ⌊Real.exp |x - y|⌋₊ ≤ N := Nat.floor_mono
        (Real.exp_le_exp.mpr
          (abs_sub_le_iff.mpr ⟨by linarith [hx.2, hy.1], by linarith [hx.1, hy.2]⟩))
      have hker : primeScrewKernel (x - y) = ∑ n ∈ Finset.Icc 2 N,
          (ArithmeticFunction.vonMangoldt n / Real.sqrt n) * max 0 (|x - y| - Real.log n) := by
        rw [primeScrewKernel_eq_sum]
        refine Finset.sum_subset (Finset.Icc_subset_Icc_right hfl) fun n hn hn_not ↦ ?_
        simp only [Finset.mem_Icc, not_and, not_le] at hn hn_not
        have hlog : |x - y| < Real.log n := by
          rw [← Real.log_exp |x - y|]
          exact Real.log_lt_log (Real.exp_pos _) (Nat.lt_of_floor_lt (hn_not hn.1))
        rw [max_eq_left (sub_nonpos.mpr hlog.le), mul_zero]
      rw [hker]; push_cast; rw [Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun n _ ↦ by ring
    rw [hcongr, intervalIntegral_finset_sum_aux]
    · exact Finset.sum_congr rfl fun n _ ↦ by simp_rw [← intervalIntegral.integral_const_mul]
    · intro n _
      have hi_n := intervalIntegrable_mul_star_continuous haa
        (by fun_prop : Continuous fun y : ℝ ↦
          ((max 0 (|x - y| - Real.log n) : ℝ) : ℂ) * deriv v x)
        hv.isInH1Interval
      exact (hi_n.const_mul
        ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ)).congr
        fun y _ ↦ by ring
  have houter_int : ∀ n ∈ Finset.Icc 2 N, IntervalIntegrable
      (fun x : ℝ ↦ ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ) *
        ∫ y in (-a)..a, ((max 0 (|x - y| - Real.log n) : ℝ) : ℂ) *
          deriv v x * star (deriv v y)) volume (-a) a :=
    fun n _ ↦ (intervalIntegrable_weil_outer_of_continuous ha
      (by fun_prop : Continuous fun t : ℝ ↦ max 0 (|t| - Real.log n)) hv).const_mul _
  have hbilin : weilBilinearForm primeScrewKernel a v v =
      -((1 / Real.pi : ℝ) : ℂ) * ∫ ξ : ℝ,
        ((truncPrimeSymbol (Real.exp (2 * a)) ξ * ‖intervalFourier a v ξ‖ ^ 2 : ℝ) : ℂ) := by
    rw [weilBilinearForm_apply, intervalIntegral.integral_congr hinner_swap,
      intervalIntegral_finset_sum_aux (Finset.Icc 2 N) _ houter_int]
    have hsum_terms : (∑ n ∈ Finset.Icc 2 N, ∫ x in (-a)..a,
          ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ) *
            ∫ y in (-a)..a, ((max 0 (|x - y| - Real.log n) : ℝ) : ℂ) *
              deriv v x * star (deriv v y)) =
        -((1 / Real.pi : ℝ) : ℂ) * ∑ n ∈ Finset.Icc 2 N, ∫ ξ : ℝ,
          (((ArithmeticFunction.vonMangoldt n / Real.sqrt n) * Real.cos (ξ * Real.log n) *
            ‖intervalFourier a v ξ‖ ^ 2 : ℝ) : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
      have hL : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      rw [intervalIntegral.integral_const_mul, integral_max_zero_sub_abs_deriv_eq ha hL hv,
        integral_zeroExtend_shift_pairing ha (Real.log n) hv, mul_neg, ← neg_mul,
        ← mul_assoc, ← MeasureTheory.integral_const_mul]
      symm
      rw [← MeasureTheory.integral_const_mul]
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      push_cast; ring
    rw [hsum_terms]
    congr 1
    rw [← bochner_integral_finset_sum_aux]
    · refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      dsimp only
      rw [truncPrimeSymbol_apply]
      have hsub12 : (∑ n ∈ Finset.Icc 1 N,
            (ArithmeticFunction.vonMangoldt n / Real.sqrt n) * Real.cos (ξ * Real.log n)) =
          ∑ n ∈ Finset.Icc 2 N,
            (ArithmeticFunction.vonMangoldt n / Real.sqrt n) * Real.cos (ξ * Real.log n) := by
        symm
        refine Finset.sum_subset (Finset.Icc_subset_Icc_left (by norm_num)) fun k hk hk2 ↦ ?_
        simp only [Finset.mem_Icc, not_and, not_le] at hk hk2
        obtain rfl : k = 1 := by omega
        simp
      rw [hsub12]; push_cast; rw [Finset.sum_mul]
    · intro n _
      set c_n : ℝ := ArithmeticFunction.vonMangoldt n / Real.sqrt n
      have hc_n : 0 ≤ c_n := div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)
      have hmeas : AEStronglyMeasurable (fun ξ : ℝ ↦
          ((c_n * Real.cos (ξ * Real.log n) * ‖intervalFourier a v ξ‖ ^ 2 : ℝ) : ℂ)) volume :=
        Complex.continuous_ofReal.comp_aestronglyMeasurable
          (((continuous_const.mul (Real.continuous_cos.comp
            (continuous_id.mul continuous_const))).aestronglyMeasurable).mul
            (hif_meas.norm.pow 2))
      refine (hint_if2.const_mul c_n).mono' hmeas (.of_forall fun ξ ↦ ?_)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hc_n,
        abs_of_nonneg (sq_nonneg ‖intervalFourier a v ξ‖)]
      calc c_n * |Real.cos (ξ * Real.log n)| * ‖intervalFourier a v ξ‖ ^ 2
          ≤ c_n * 1 * ‖intervalFourier a v ξ‖ ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) hc_n) (sq_nonneg _)
        _ = c_n * ‖intervalFourier a v ξ‖ ^ 2 := by ring
  have hint_real : (∫ ξ : ℝ, ((truncPrimeSymbol (Real.exp (2 * a)) ξ *
        ‖intervalFourier a v ξ‖ ^ 2 : ℝ) : ℂ)) =
      ((∫ ξ : ℝ, truncPrimeSymbol (Real.exp (2 * a)) ξ * ‖intervalFourier a v ξ‖ ^ 2 : ℝ) : ℂ) :=
    integral_ofReal
  rw [weilQuadraticForm_apply, hbilin, hint_real, ← Complex.ofReal_neg,
    ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Shifted PNT-mean and oscillatory-lift decomposition of `weilQuadraticForm primeScrewKernel a v`:
`weilQuadraticForm primeScrewKernel a v =
  -2 * truncPrimeSymbol (exp(2a)) 0 * ∫_{-a}^a ‖v x‖² dx +
  (1 / π) * ∫ ξ, (truncPrimeSymbol (exp(2a)) 0 - truncPrimeSymbol (exp(2a)) ξ) *
    ‖intervalFourier a v ξ‖² dξ`. -/
theorem weilQuadraticForm_primeScrewKernel_eq_mean_add_lift {a : ℝ} (ha : 0 < a)
    {v : ℝ → ℂ} (hv : TauCeti.IsInH1ZeroInterval (-a) a v) :
    weilQuadraticForm primeScrewKernel a v =
      -2 * truncPrimeSymbol (Real.exp (2 * a)) 0 * (∫ x in (-a)..a, ‖v x‖ ^ 2) +
        (1 / Real.pi) * ∫ ξ : ℝ,
          (truncPrimeSymbol (Real.exp (2 * a)) 0 - truncPrimeSymbol (Real.exp (2 * a)) ξ) *
            ‖intervalFourier a v ξ‖ ^ 2 := by
  have haa : -a ≤ a := by linarith
  have hpl := (integrable_zeroExtend ha hv).integral_norm_sq_bochnerFourier_eq
    (memLp_two_zeroExtend ha hv)
  have hpl_l : (∫ ξ : ℝ, ‖MeasureTheory.bochnerFourier (zeroExtend a v) ξ‖ ^ 2) =
      (2 * Real.pi)⁻¹ * ∫ ξ : ℝ, ‖intervalFourier a v ξ‖ ^ 2 := by
    rw [← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [bochnerFourier_zeroExtend_eq ha ξ, norm_mul, Complex.norm_of_nonneg (by positivity)]
    have hsq : ((2 * Real.pi) ^ (-(1 : ℝ) / 2)) ^ 2 = (2 * Real.pi)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show (-(1 : ℝ) / 2) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
    rw [mul_pow, hsq]
  have hpl_r : (∫ x : ℝ, ‖zeroExtend a v x‖ ^ 2) = ∫ x in (-a)..a, ‖v x‖ ^ 2 := by
    have heq : (fun x : ℝ ↦ ‖zeroExtend a v x‖ ^ 2) =
        (Set.Icc (-a) a).indicator (fun x : ℝ ↦ ‖v x‖ ^ 2) := by
      ext x; by_cases hx : x ∈ Set.Icc (-a) a <;> simp [hx]
    rw [heq, MeasureTheory.integral_indicator measurableSet_Icc,
      MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le haa]
  have hif_norm : (∫ ξ : ℝ, ‖intervalFourier a v ξ‖ ^ 2) =
      2 * Real.pi * ∫ x in (-a)..a, ‖v x‖ ^ 2 := by
    rw [hpl_l, hpl_r] at hpl
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    calc (∫ ξ : ℝ, ‖intervalFourier a v ξ‖ ^ 2)
        = (2 * Real.pi) * ((2 * Real.pi)⁻¹ * ∫ ξ : ℝ, ‖intervalFourier a v ξ‖ ^ 2) := by
          field_simp [hpi]
      _ = 2 * Real.pi * ∫ x in (-a)..a, ‖v x‖ ^ 2 := by rw [hpl]
  have hint_if2 := integrable_norm_sq_intervalFourier ha hv
  have hif_meas := aestronglyMeasurable_intervalFourier ha hv
  have hint_sym : Integrable (fun ξ : ℝ ↦
      truncPrimeSymbol (Real.exp (2 * a)) ξ * ‖intervalFourier a v ξ‖ ^ 2) volume := by
    have hmeas : AEStronglyMeasurable (fun ξ : ℝ ↦
        truncPrimeSymbol (Real.exp (2 * a)) ξ * ‖intervalFourier a v ξ‖ ^ 2) volume :=
      (continuous_truncPrimeSymbol (Real.exp (2 * a))).aestronglyMeasurable.mul
        (hif_meas.norm.pow 2)
    refine (hint_if2.const_mul (truncPrimeSymbol (Real.exp (2 * a)) 0)).mono' hmeas
      (.of_forall fun ξ ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖intervalFourier a v ξ‖)]
    have habs_le : |truncPrimeSymbol (Real.exp (2 * a)) ξ| ≤
        truncPrimeSymbol (Real.exp (2 * a)) 0 := by
      rw [truncPrimeSymbol_apply, truncPrimeSymbol_apply]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
      simp only [zero_mul, Real.cos_zero, mul_one, abs_mul,
        abs_of_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _))]
      exact mul_le_of_le_one_right
        (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _))
        (Real.abs_cos_le_one _)
    exact mul_le_mul_of_nonneg_right habs_le (sq_nonneg _)
  have hsplit : (∫ ξ : ℝ, (truncPrimeSymbol (Real.exp (2 * a)) 0 -
        truncPrimeSymbol (Real.exp (2 * a)) ξ) * ‖intervalFourier a v ξ‖ ^ 2) =
      truncPrimeSymbol (Real.exp (2 * a)) 0 * (∫ ξ : ℝ, ‖intervalFourier a v ξ‖ ^ 2) -
        ∫ ξ : ℝ, truncPrimeSymbol (Real.exp (2 * a)) ξ * ‖intervalFourier a v ξ‖ ^ 2 := by
    have heq : (fun ξ : ℝ ↦ (truncPrimeSymbol (Real.exp (2 * a)) 0 -
          truncPrimeSymbol (Real.exp (2 * a)) ξ) * ‖intervalFourier a v ξ‖ ^ 2) =
        fun ξ : ℝ ↦ truncPrimeSymbol (Real.exp (2 * a)) 0 * ‖intervalFourier a v ξ‖ ^ 2 -
          truncPrimeSymbol (Real.exp (2 * a)) ξ * ‖intervalFourier a v ξ‖ ^ 2 := by
      ext ξ; ring
    rw [heq, MeasureTheory.integral_sub (hint_if2.const_mul _) hint_sym,
      MeasureTheory.integral_const_mul]
  rw [weilQuadraticForm_primeScrewKernel_eq_fourier ha hv, hsplit, hif_norm]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]; ring

/-- Concrete witness demonstrating that `weilQuadraticForm primeScrewKernel a v` can be strictly
positive (illustrating the prime-channel positivity lift on `[-1/2, 1/2]`). -/
theorem exists_weilQuadraticForm_primeScrewKernel_pos :
    ∃ (a : ℝ) (v : ℝ → ℂ), 0 < a ∧ TauCeti.IsInH1ZeroInterval (-a) a v ∧
      0 < weilQuadraticForm primeScrewKernel a v := by
  let a : ℝ := 1 / 2
  let v : ℝ → ℂ := fun x ↦ Complex.ofRealCLM (x * (1 / 4 - x ^ 2))
  have ha : 0 < a := by norm_num
  have haa : -a ≤ a := by norm_num [a]
  have hv : TauCeti.IsInH1ZeroInterval (-a) a v :=
    TauCeti.isInH1ZeroInterval_iff.mpr
      ⟨TauCeti.isInH1Interval_of_contDiff
        (Complex.ofRealCLM.contDiff.comp
          (contDiff_id.mul (contDiff_const.sub (contDiff_id.pow 2)))),
        ⟨by simp [a, v]; norm_num, by simp [a, v]; norm_num⟩⟩
  refine ⟨a, v, ha, hv, ?_⟩
  have hexp_fl : ⌊Real.exp (2 * a)⌋₊ = 2 := by
    rw [show 2 * a = 1 by norm_num [a], Nat.floor_eq_iff (Real.exp_pos 1).le]
    exact ⟨by norm_num; linarith [Real.exp_one_gt_d9], by norm_num; linarith [Real.exp_one_lt_d9]⟩
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < 2 * a := by
    have h2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    norm_num [a]; linarith
  have hbilin : weilBilinearForm primeScrewKernel a v v =
      -((Real.log 2 / Real.sqrt 2 : ℝ) : ℂ) *
        ∫ x : ℝ, (zeroExtend a v (x + Real.log 2) * star (zeroExtend a v x) +
          star (zeroExtend a v (x + Real.log 2)) * zeroExtend a v x) := by
    rw [weilBilinearForm_apply]
    have hcongr : (∫ x in (-a)..a, ∫ y in (-a)..a,
          (primeScrewKernel (x - y) : ℂ) * deriv v x * star (deriv v y)) =
        ((Real.log 2 / Real.sqrt 2 : ℝ) : ℂ) *
          ∫ x in (-a)..a, ∫ y in (-a)..a,
            ((max 0 (|x - y| - Real.log 2) : ℝ) : ℂ) * deriv v x * star (deriv v y) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [Set.uIcc_of_le haa] at hx hy
      have hfl : ⌊Real.exp |x - y|⌋₊ ≤ 2 := by
        rw [← hexp_fl]
        exact Nat.floor_mono
          (Real.exp_le_exp.mpr
            (abs_sub_le_iff.mpr ⟨by linarith [hx.2, hy.1], by linarith [hx.1, hy.2]⟩))
      have hker : primeScrewKernel (x - y) =
          (Real.log 2 / Real.sqrt 2) * max 0 (|x - y| - Real.log 2) := by
        rw [primeScrewKernel_eq_sum]
        have hsub : (∑ n ∈ Finset.Icc 2 ⌊Real.exp |x - y|⌋₊,
              (ArithmeticFunction.vonMangoldt n / Real.sqrt n) * max 0 (|x - y| - Real.log n)) =
            ∑ n ∈ Finset.Icc 2 2,
              (ArithmeticFunction.vonMangoldt n / Real.sqrt n) * max 0 (|x - y| - Real.log n) := by
          refine Finset.sum_subset (Finset.Icc_subset_Icc_right hfl) fun n hn hn_not ↦ ?_
          simp only [Finset.mem_Icc, not_and, not_le] at hn hn_not
          have hlog : |x - y| < Real.log n := by
            rw [← Real.log_exp |x - y|]
            exact Real.log_lt_log (Real.exp_pos _) (Nat.lt_of_floor_lt (hn_not hn.1))
          rw [max_eq_left (sub_nonpos.mpr hlog.le), mul_zero]
        rw [hsub, Finset.Icc_self, Finset.sum_singleton,
          ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two, Nat.cast_ofNat]
      rw [hker]; push_cast; ring
    rw [hcongr, integral_max_zero_sub_abs_deriv_eq ha hlog2_pos hv]; ring
  let g : ℝ → ℝ := fun x ↦
    -((x + Real.log 2) * (1 / 4 - (x + Real.log 2) ^ 2) * (x * (1 / 4 - x ^ 2)))
  have hshift_eq : (∫ x : ℝ, (zeroExtend a v (x + Real.log 2) * star (zeroExtend a v x) +
        star (zeroExtend a v (x + Real.log 2)) * zeroExtend a v x)) =
      ((-2 * ∫ x in (-a)..(a - Real.log 2), g x : ℝ) : ℂ) := by
    have heq_real : (∫ x : ℝ, (zeroExtend a v (x + Real.log 2) * star (zeroExtend a v x) +
          star (zeroExtend a v (x + Real.log 2)) * zeroExtend a v x)) =
        2 * ∫ x : ℝ, zeroExtend a v (x + Real.log 2) * star (zeroExtend a v x) := by
      have hreal_v : ∀ y : ℝ, star (zeroExtend a v y) = zeroExtend a v y := fun y ↦ by
        by_cases hy : y ∈ Set.Icc (-a) a <;> simp [hy, v]
      have hinteg_eq : (fun x : ℝ ↦ zeroExtend a v (x + Real.log 2) * star (zeroExtend a v x) +
            star (zeroExtend a v (x + Real.log 2)) * zeroExtend a v x) =
          fun x : ℝ ↦ 2 * (zeroExtend a v (x + Real.log 2) * star (zeroExtend a v x)) :=
        funext fun x ↦ by rw [hreal_v (x + Real.log 2), hreal_v x]; ring
      rw [hinteg_eq, MeasureTheory.integral_const_mul]
    rw [heq_real, integral_zeroExtend_shift_eq hv]
    have hshift_branch : (if _ : Real.log 2 < 2 * a then
          ∫ x in (-a)..(a - Real.log 2), zeroExtend a v (x + Real.log 2) * star (zeroExtend a v x)
        else 0) =
        ∫ x in (-a)..(a - Real.log 2),
          zeroExtend a v (x + Real.log 2) * star (zeroExtend a v x) := by
      split_ifs; rfl
    rw [hshift_branch]
    have hcongr_g : (∫ x in (-a)..(a - Real.log 2),
          zeroExtend a v (x + Real.log 2) * star (zeroExtend a v x)) =
        ∫ x in (-a)..(a - Real.log 2), ((-g x : ℝ) : ℂ) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le (by linarith)] at hx
      have hx1 : x ∈ Set.Icc (-a) a := ⟨hx.1, by linarith [hx.2]⟩
      have hx2 : x + Real.log 2 ∈ Set.Icc (-a) a := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      simp only [zeroExtend_apply, Set.indicator_of_mem hx1, Set.indicator_of_mem hx2, v, g,
        Complex.ofRealCLM_apply]
      change (((x + Real.log 2) * (1 / 4 - (x + Real.log 2) ^ 2) : ℝ) : ℂ) *
          (starRingEnd ℂ) (((x * (1 / 4 - x ^ 2) : ℝ) : ℂ)) = _
      rw [Complex.conj_ofReal, ← Complex.ofReal_mul]
      congr 1; ring
    rw [hcongr_g, intervalIntegral.integral_ofReal, intervalIntegral.integral_neg]
    push_cast; ring
  have hg_pos : 0 < ∫ x in (-a)..(a - Real.log 2), g x := by
    refine intervalIntegral.integral_pos (by linarith) (by fun_prop : Continuous g).continuousOn
      (fun x hx ↦ ?_)
      ⟨-1 / 3, ⟨by norm_num [a], by have h := Real.log_two_lt_d9; dsimp only [a]; linarith⟩, ?_⟩
    · have hx1 : -1 / 2 < x := by have h := hx.1; dsimp only [a] at h; linarith
      have hx2 : x ≤ 1 / 2 - Real.log 2 := by have h := hx.2; dsimp only [a] at h; linarith
      have hlog_gt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
      have hx_neg : x < 0 := by linarith
      have hx_sq : x ^ 2 < 1 / 4 := by nlinarith
      have hy_pos : 0 < x + Real.log 2 := by linarith
      have hy_hi : x + Real.log 2 ≤ 1 / 2 := by linarith
      have hy_sq : (x + Real.log 2) ^ 2 ≤ 1 / 4 := by nlinarith
      have hp1 : 0 ≤ (x + Real.log 2) * (1 / 4 - (x + Real.log 2) ^ 2) :=
        mul_nonneg hy_pos.le (sub_nonneg.mpr hy_sq)
      have hp2 : x * (1 / 4 - x ^ 2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hx_neg.le (sub_nonneg.mpr hx_sq.le)
      dsimp only [g]; linarith [mul_nonpos_of_nonneg_of_nonpos hp1 hp2]
    · have h1 : (-1 / 3 : ℝ) * (1 / 4 - (-1 / 3 : ℝ) ^ 2) < 0 := by norm_num
      have h2 : 0 < (-1 / 3 + Real.log 2) * (1 / 4 - (-1 / 3 + Real.log 2) ^ 2) := by
        have hlo : (0.35 : ℝ) < -1 / 3 + Real.log 2 := by linarith [Real.log_two_gt_d9]
        have hhi : -1 / 3 + Real.log 2 < (0.37 : ℝ) := by linarith [Real.log_two_lt_d9]
        nlinarith
      dsimp only [g]; linarith [mul_neg_of_pos_of_neg h2 h1]
  rw [weilQuadraticForm_apply, hbilin, hshift_eq]
  have hre_val : (-((Real.log 2 / Real.sqrt 2 : ℝ) : ℂ) *
      ((-2 * ∫ x in (-a)..(a - Real.log 2), g x : ℝ) : ℂ)).re =
      2 * (Real.log 2 / Real.sqrt 2) * ∫ x in (-a)..(a - Real.log 2), g x := by
    rw [show (-((Real.log 2 / Real.sqrt 2 : ℝ) : ℂ) *
        ((-2 * ∫ x in (-a)..(a - Real.log 2), g x : ℝ) : ℂ)) =
        ((2 * (Real.log 2 / Real.sqrt 2) * ∫ x in (-a)..(a - Real.log 2), g x : ℝ) : ℂ)
      by push_cast; ring, Complex.ofReal_re]
  rw [hre_val]; positivity

end FourierWeilPrime

end Papers.arxiv_2607_24830
