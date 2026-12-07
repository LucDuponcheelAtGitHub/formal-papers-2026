module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kelvin Kan, Xingjian Li, Benjamin J. Zhang,
   Tuhin Sahai, Stanley Osher, Markos A. Katsoulakis, "Vocabulary-size-independent Convergence
   of Discrete Diffusion Models: adjoint equations induce the right space", arXiv:2605.17232
   (v5), https://arxiv.org/abs/2605.17232v5. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_17232.Adjoint
public import Papers.arxiv_2605_17232.TrainingLosses

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# General-Rate Forward Evolution, Loss Bounds, and Cubic Remainder Formulations

General-rate CTMC forward marginals, automatic a.e. score-marginal cancellation, general-rate
adjoint duality, general/masked/uniform `L_3` formulations, general-rate WRSM-by-SE+`L_3` bounds,
and SE/WSM adjoint error bounds for `arXiv:2605.17232v5` under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2605_17232.forwardMarginalGeneral`

## Main results

* `ae_score_marginal_cancel_general`, `expectation_sub_approxReverseMarginalGeneralIcc_eq`,
  `forwardMarginalGeneral_scaledProdGen_eq`, `cubicRemainderLossGeneralIcc_eq_exit`,
  `cubicRemainderLossGeneralIcc_masked_eq`, `cubicRemainderLossGeneralIcc_uniform_eq`,
  `wrsmLossIcc_le_two_seLossIcc_add_cubic_general`, `abs_integral_error_le_se_general_Icc`,
  `abs_integral_error_le_exitRate_se_Icc`, `abs_integral_error_le_wsm_general_Icc`,
  `abs_integral_error_le_entranceRate_wsm_Icc`.

## References

* `main.tex` (`arXiv:2605.17232v5`): `Lemma E.6` (`main.tex:1324-1330`),
  `Lemma E.13` (`main.tex:1539-1557`).
-/

public section

namespace Papers.arxiv_2605_17232

open scoped BigOperators Matrix
open MeasureTheory Set

/-! ### 1. General-rate forward process, automatic cancellation, and adjoint duality -/

section GeneralForwardAndDuality

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- Forward CTMC marginal `p_t` on `Ω` induced by `regularizeGenerator Q T`. -/
noncomputable def forwardMarginalGeneral (Q : ℝ → Matrix Ω Ω ℝ) (T : ℝ) (p₀ : Ω → ℝ)
    (t : ℝ) : Ω → ℝ :=
  fun x ↦ Matrix.markovFlow (regularizeGenerator Q T) (WithLp.toLp 2 p₀) t x

theorem forwardMarginalGeneral_def (Q : ℝ → Matrix Ω Ω ℝ) (T : ℝ) (p₀ : Ω → ℝ) (t : ℝ) :
    forwardMarginalGeneral Q T p₀ t =
      fun x ↦ Matrix.markovFlow (regularizeGenerator Q T) (WithLp.toLp 2 p₀) t x := by rfl

theorem forwardMarginalGeneral_apply (Q : ℝ → Matrix Ω Ω ℝ) (T : ℝ) (p₀ : Ω → ℝ) (t : ℝ) (x : Ω) :
    forwardMarginalGeneral Q T p₀ t x =
      Matrix.markovFlow (regularizeGenerator Q T) (WithLp.toLp 2 p₀) t x := by rfl

@[simp, grind =]
theorem forwardMarginalGeneral_zero (Q : ℝ → Matrix Ω Ω ℝ) (T : ℝ) (p₀ : Ω → ℝ) :
    forwardMarginalGeneral Q T p₀ 0 = p₀ := by
  ext x; rw [forwardMarginalGeneral_apply, Matrix.markovFlow_zero, PiLp.toLp_apply]

private lemma isLocIntGen_reg {Q : ℝ → Matrix Ω Ω ℝ} {T : ℝ}
    (hQ_int : IsIntegrableRateMatrix Q T) :
    Matrix.IsLocallyIntegrableGenerator (regularizeGenerator Q T) := by
  rw [regularizeGenerator_def]
  exact isLocallyIntegrableGenerator_regularizeGeneratorIcc fun x y _ ↦
    (isIntegrableRateMatrix_iff Q T).mp hQ_int x y

/-- `forwardMarginalGeneral` preserves probability distributions for all `t ≥ 0`. -/
theorem isProbDist_forwardMarginalGeneral {Q : ℝ → Matrix Ω Ω ℝ} {T : ℝ}
    (hQ_int : IsIntegrableRateMatrix Q T) {p₀ : Ω → ℝ} (hp₀ : ProbabilityTheory.IsProbDist p₀)
    {t : ℝ} (ht : 0 ≤ t) : ProbabilityTheory.IsProbDist (forwardMarginalGeneral Q T p₀ t) := by
  rw [ProbabilityTheory.isProbDist_iff, forwardMarginalGeneral_def]
  exact Matrix.markovFlow_mem_simplex (isLocIntGen_reg hQ_int)
    ⟨fun x ↦ hp₀.nonneg x, by simpa using hp₀.sum_eq_one⟩ ht

/-- Coordinatewise absolute continuity of `t ↦ forwardMarginalGeneral Q T p₀ t x` on `[0, T]`. -/
theorem absolutelyContinuousOnInterval_forwardMarginalGeneral {Q : ℝ → Matrix Ω Ω ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hQ_int : IsIntegrableRateMatrix Q T) (p₀ : Ω → ℝ) (x : Ω) :
    AbsolutelyContinuousOnInterval (fun t ↦ forwardMarginalGeneral Q T p₀ t x) 0 T :=
  (LipschitzWith.of_dist_le_mul (K := 1) (f := fun v : EuclideanSpace ℝ Ω ↦ v x) fun u v ↦ by
    simpa [Real.dist_eq, dist_eq_norm] using PiLp.norm_apply_le (u - v) x
  ).comp_absolutelyContinuousOnInterval
    (Matrix.absolutelyContinuousOnInterval_markovFlow (isLocIntGen_reg hQ_int)
      (WithLp.toLp 2 p₀) hT)

/-- Coordinatewise continuity of `t ↦ forwardMarginalGeneral Q T p₀ t x` on `[0, T]`. -/
theorem continuousOn_forwardMarginalGeneral {Q : ℝ → Matrix Ω Ω ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hQ_int : IsIntegrableRateMatrix Q T) (p₀ : Ω → ℝ) (x : Ω) :
    ContinuousOn (fun t ↦ forwardMarginalGeneral Q T p₀ t x) (Icc 0 T) := by
  simpa only [uIcc_of_le hT] using
    (absolutelyContinuousOnInterval_forwardMarginalGeneral hT hQ_int p₀ x).continuousOn

/-- Almost-everywhere forward Kolmogorov ODE on `[0, T]`. -/
theorem ae_hasDerivAt_forwardMarginalGeneral {Q : ℝ → Matrix Ω Ω ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hQ_gen : ∀ t ∈ Icc 0 T, (Q t).IsMarkovGenerator) (hQ_int : IsIntegrableRateMatrix Q T)
    (p₀ : Ω → ℝ) (x : Ω) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt (fun r ↦ forwardMarginalGeneral Q T p₀ r x)
      (∑ y : Ω, forwardMarginalGeneral Q T p₀ t y * Q t y x) t := by
  filter_upwards [Matrix.ae_hasDerivAt_markovFlow (isLocIntGen_reg hQ_int) (WithLp.toLp 2 p₀) hT,
    ae_restrict_mem measurableSet_Icc, regularizeGeneratorIcc_ae_eq hQ_gen fun u v _ ↦
      (isIntegrableRateMatrix_iff Q T).mp hQ_int u v] with t hdt ht hQt
  have hcomp : HasDerivAt (fun r ↦ forwardMarginalGeneral Q T p₀ r x)
      ((∑ j ∈ Finset.univ.erase x,
          forwardMarginalGeneral Q T p₀ t j * regularizeGenerator Q T t j x) -
        forwardMarginalGeneral Q T p₀ t x *
          ∑ j ∈ Finset.univ.erase x, regularizeGenerator Q T t x j) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) x).hasFDerivAt.comp_hasDerivAt t hdt
  have hdiag : ∑ y ∈ Finset.univ.erase x, Q t x y = -Q t x x :=
    (hQ_gen t ht).departureRate_eq_neg_diag x
  refine hcomp.congr_deriv ?_
  rw [regularizeGenerator_def, hQt, hdiag, mul_neg, sub_neg_eq_add,
    Finset.sum_erase_add Finset.univ _ (Finset.mem_univ x)]

/-- Automatic support propagation: for a.e. `t ∈ [0, T]`, `p_t(x) = 0` and `Q_t(y, x) > 0`
(`x ≠ y`) imply `p_t(y) = 0`. -/
theorem ae_support_forwardMarginalGeneral {Q : ℝ → Matrix Ω Ω ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hQ_gen : ∀ t ∈ Icc 0 T, (Q t).IsMarkovGenerator) (hQ_int : IsIntegrableRateMatrix Q T)
    {p₀ : Ω → ℝ} (hp₀ : ProbabilityTheory.IsProbDist p₀) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ x y : Ω, x ≠ y →
      forwardMarginalGeneral Q T p₀ t x = 0 → 0 < Q t y x →
      forwardMarginalGeneral Q T p₀ t y = 0 := by
  have hae_Ioo : ∀ᵐ t ∂volume.restrict (Icc 0 T), t ∈ Ioo 0 T := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [ae_iff.mpr (show volume {t : ℝ | ¬t ≠ 0} = 0 by simp),
      ae_iff.mpr (show volume {t : ℝ | ¬t ≠ T} = 0 by simp)] with t h0 hT' ht
    exact ⟨lt_of_le_of_ne ht.1 h0.symm, lt_of_le_of_ne ht.2 hT'⟩
  filter_upwards [hae_Ioo, ae_all_iff.mpr fun x ↦
    ae_hasDerivAt_forwardMarginalGeneral hT hQ_gen hQ_int p₀ x] with t ht hdt x y hxy hpx hQpos
  have hmin : IsLocalMin (fun r ↦ forwardMarginalGeneral Q T p₀ r x) t :=
    Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) fun r hr ↦ by
      change forwardMarginalGeneral Q T p₀ t x ≤ forwardMarginalGeneral Q T p₀ r x
      rw [hpx]; exact (isProbDist_forwardMarginalGeneral hQ_int hp₀ hr.1.le).nonneg x
  have hsum0 : ∑ z : Ω, forwardMarginalGeneral Q T p₀ t z * Q t z x = 0 :=
    hmin.hasDerivAt_eq_zero (hdt x)
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x), hpx, zero_mul, add_zero] at hsum0
  have hpt := isProbDist_forwardMarginalGeneral hQ_int hp₀ ht.1.le
  have hy0 := (Finset.sum_eq_zero_iff_of_nonneg fun z hz ↦ mul_nonneg (hpt.nonneg z)
    ((hQ_gen t (Ioo_subset_Icc_self ht)).offDiag (Finset.ne_of_mem_erase hz))).mp hsum0 y
    (Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩)
  exact (mul_eq_zero.mp hy0).resolve_right hQpos.ne'

/-- Automatic a.e. score-marginal cancellation on `[0, T]` for any integrable Markov generator `Q`:
`p_t(x) * s_t(x)_y * Q_t(y, x) = p_t(y) * Q_t(y, x)` for all `x ≠ y`. -/
theorem ae_score_marginal_cancel_general {Q : ℝ → Matrix Ω Ω ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hQ_gen : ∀ t ∈ Icc 0 T, (Q t).IsMarkovGenerator) (hQ_int : IsIntegrableRateMatrix Q T)
    {p₀ : Ω → ℝ} (hp₀ : ProbabilityTheory.IsProbDist p₀) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ x y : Ω, x ≠ y →
      forwardMarginalGeneral Q T p₀ t x *
          discreteScore (forwardMarginalGeneral Q T p₀ t) x y * Q t y x =
        forwardMarginalGeneral Q T p₀ t y * Q t y x := by
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_support_forwardMarginalGeneral hT hQ_gen hQ_int hp₀] with t ht hsupp x y hxy
  by_cases hpx : forwardMarginalGeneral Q T p₀ t x = 0
  · rcases eq_or_lt_of_le ((hQ_gen t ht).offDiag hxy.symm) with hQ0 | hQpos
    · rw [← hQ0, mul_zero, mul_zero]
    · rw [hpx, hsupp x y hxy hpx hQpos, zero_mul, zero_mul]
  · rw [discreteScore_apply, mul_div_cancel₀ _ hpx]

private lemma ac_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, AbsolutelyContinuousOnInterval (f i) a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ ∑ i ∈ s, f i t) a b := by
  classical
  induction s using Finset.cons_induction with
  | empty =>
      simpa using (LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
  | cons i s' hi ih =>
      exact ((hf i (Finset.mem_cons_self i s')).add
        (ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj))).congr fun t _ ↦ by
          change f i t + ∑ j ∈ s', f j t = _; rw [Finset.sum_cons hi]

private lemma sum_error_adjoint_deriv_general (Q : Matrix Ω Ω ℝ) (p lam phi : Ω → ℝ)
    (s sTil : Ω → Ω → ℝ) :
    (∑ x : Ω, (((∑ y : Ω, p y * (-revRateMatrix Q s y x + revRateMatrix Q sTil y x)) -
        ∑ y : Ω, lam y * revRateMatrix Q sTil y x) * phi x +
      lam x * ∑ y : Ω, revRateMatrix Q sTil x y * phi y)) =
      -∑ x : Ω, ∑ y ∈ Finset.univ.erase x, p x * (phi y - phi x) * Q y x * (s x y - sTil x y) := by
  have hcl : (∑ x : Ω, (∑ y : Ω, lam y * revRateMatrix Q sTil y x) * phi x) =
      ∑ x : Ω, lam x * ∑ y : Ω, revRateMatrix Q sTil x y * phi y := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hlhs : (∑ x : Ω, (((∑ y : Ω, p y * (-revRateMatrix Q s y x + revRateMatrix Q sTil y x)) -
        ∑ y : Ω, lam y * revRateMatrix Q sTil y x) * phi x +
      lam x * ∑ y : Ω, revRateMatrix Q sTil x y * phi y)) =
      -∑ x : Ω, p x * ∑ y : Ω, (revRateMatrix Q s x y - revRateMatrix Q sTil x y) * phi y := by
    simp_rw [sub_mul]; rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hcl, sub_add_cancel]
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hlhs]; refine congrArg Neg.neg (Finset.sum_congr rfl fun x _ ↦ ?_)
  have hzero : ∑ y : Ω, (revRateMatrix Q s x y - revRateMatrix Q sTil x y) * phi x = 0 := by
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, sum_revRateMatrix_row, sum_revRateMatrix_row,
      sub_self, zero_mul]
  have hshift : ∑ y : Ω, (revRateMatrix Q s x y - revRateMatrix Q sTil x y) * phi y =
      ∑ y : Ω, (phi y - phi x) * (revRateMatrix Q s x y - revRateMatrix Q sTil x y) := by
    rw [← sub_zero (∑ y : Ω, _), ← hzero, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hshift, ← Finset.sum_erase_add _ _ (Finset.mem_univ x), sub_self, zero_mul, add_zero,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun y hy ↦ by
    rw [revRateMatrix_of_ne Q s (Finset.ne_of_mem_erase hy).symm,
      revRateMatrix_of_ne Q sTil (Finset.ne_of_mem_erase hy).symm]; ring

private lemma ae_hasDerivAt_sub_marginalGeneral {Q : ℝ → Matrix Ω Ω ℝ} {t₀ T : ℝ}
    (ht₀ : 0 ≤ t₀) (ht₀T : t₀ ≤ T) (hQ_gen : ∀ t ∈ Icc 0 T, (Q t).IsMarkovGenerator)
    (hQ_int : IsIntegrableRateMatrix Q T) {p₀ : Ω → ℝ} (hp₀ : ProbabilityTheory.IsProbDist p₀)
    (pBase : Ω → ℝ) (sTil : ℝ → Ω → Ω → ℝ)
    (hsTil_nn : ∀ t ∈ Icc t₀ T, ∀ x y, x ≠ y → 0 ≤ sTil t x y)
    (hint_rev : ∀ x y, x ≠ y → IntegrableOn (fun t ↦ approxRevGen Q sTil t x y) (Icc t₀ T))
    (x : Ω) :
    ∀ᵐ t ∂volume.restrict (Icc t₀ T), HasDerivAt
      (fun r ↦ forwardMarginalGeneral Q T p₀ r x -
        approxReverseMarginalIcc Q sTil t₀ T pBase r x)
      ((∑ y : Ω, forwardMarginalGeneral Q T p₀ t y *
          (-revRateMatrix (Q t) (discreteScore (forwardMarginalGeneral Q T p₀ t)) y x +
            revRateMatrix (Q t) (sTil t) y x)) -
        ∑ y : Ω, (forwardMarginalGeneral Q T p₀ t y -
          approxReverseMarginalIcc Q sTil t₀ T pBase t y) *
            revRateMatrix (Q t) (sTil t) y x) t := by
  have hT := ht₀.trans ht₀T
  have hQ_nn : ∀ t ∈ Icc t₀ T, ∀ u v : Ω, u ≠ v → 0 ≤ Q t v u := fun t ht _ _ huv ↦
    (hQ_gen t ⟨ht₀.trans ht.1, ht.2⟩).offDiag huv.symm
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left ht₀)
      (ae_hasDerivAt_forwardMarginalGeneral hT hQ_gen hQ_int p₀ x),
    ae_hasDerivAt_approxReverseMarginalIcc ht₀T hQ_nn hsTil_nn hint_rev pBase x,
    ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left ht₀)
      (ae_score_marginal_cancel_general hT hQ_gen hQ_int hp₀)] with t hdf hdapprox ht hct
  have hdf' : HasDerivAt (fun r ↦ forwardMarginalGeneral Q T p₀ r x)
      (-∑ y : Ω, forwardMarginalGeneral Q T p₀ t y *
        revRateMatrix (Q t) (discreteScore (forwardMarginalGeneral Q T p₀ t)) y x) t :=
    hdf.congr_deriv (by
      rw [sum_mul_revRateMatrix_eq_neg_sum (hQ_gen t ⟨ht₀.trans ht.1, ht.2⟩) hct x, neg_neg])
  refine (hdf'.fun_sub hdapprox).congr_deriv ?_
  rw [approxRevGen_def, sub_neg_eq_add, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- General-rate adjoint duality identity on `[t₀, T]`. -/
theorem expectation_sub_approxReverseMarginalGeneralIcc_eq {Q : ℝ → Matrix Ω Ω ℝ} {t₀ T : ℝ}
    (ht₀ : 0 ≤ t₀) (ht₀T : t₀ ≤ T) (hQ_gen : ∀ t ∈ Icc 0 T, (Q t).IsMarkovGenerator)
    (hQ_int : IsIntegrableRateMatrix Q T) {p₀ : Ω → ℝ} (hp₀ : ProbabilityTheory.IsProbDist p₀)
    (pBase ψ : Ω → ℝ) (sTil : ℝ → Ω → Ω → ℝ)
    (hsTil_nn : ∀ t ∈ Icc t₀ T, ∀ x y, x ≠ y → 0 ≤ sTil t x y)
    (hint_rev_Icc : ∀ x y, x ≠ y → IntegrableOn (fun t ↦ approxRevGen Q sTil t x y) (Icc t₀ T)) :
    (∑ x : Ω, forwardMarginalGeneral Q T p₀ t₀ x * ψ x) -
        ∑ x : Ω, approxReverseMarginalIcc Q sTil t₀ T pBase t₀ x * ψ x =
      (∑ x : Ω, (forwardMarginalGeneral Q T p₀ T x - pBase x) *
          adjointBackwardSolIcc Q sTil t₀ T ψ T x) +
        ∫ t in t₀..T, ∑ x : Ω, ∑ y ∈ Finset.univ.erase x,
          forwardMarginalGeneral Q T p₀ t x * (adjointBackwardSolIcc Q sTil t₀ T ψ t y -
            adjointBackwardSolIcc Q sTil t₀ T ψ t x) * Q t y x *
            (discreteScore (forwardMarginalGeneral Q T p₀ t) x y - sTil t x y) := by
  let p := forwardMarginalGeneral Q T p₀; let pTil := approxReverseMarginalIcc Q sTil t₀ T pBase
  let lam : ℝ → Ω → ℝ := fun t x ↦ p t x - pTil t x
  let phi := adjointBackwardSolIcc Q sTil t₀ T ψ
  let F : ℝ → ℝ := fun t ↦ ∑ x : Ω, lam t x * phi t x
  let g : ℝ → ℝ := fun t ↦ ∑ x : Ω, ∑ y ∈ Finset.univ.erase x,
    p t x * (phi t y - phi t x) * Q t y x * (discreteScore (p t) x y - sTil t x y)
  have hT := ht₀.trans ht₀T
  have hQ_nn : ∀ t ∈ Icc t₀ T, ∀ u v : Ω, u ≠ v → 0 ≤ Q t v u := fun t ht _ _ huv ↦
    (hQ_gen t ⟨ht₀.trans ht.1, ht.2⟩).offDiag huv.symm
  have hF_ac : AbsolutelyContinuousOnInterval F t₀ T :=
    ac_finset_sum Finset.univ (f := fun x t ↦ lam t x * phi t x) fun x _ ↦
      (((absolutelyContinuousOnInterval_forwardMarginalGeneral hT hQ_int p₀ x).mono
        (by rw [uIcc_of_le ht₀T, uIcc_of_le hT]; exact Icc_subset_Icc_left ht₀)).sub
        (absolutelyContinuousOnInterval_approxReverseMarginalIcc ht₀T hint_rev_Icc pBase x)).mul
        (absolutelyContinuousOnInterval_adjointBackwardSolIcc ht₀T hint_rev_Icc ψ x)
  have hlam_d := ae_all_iff.mpr fun x ↦
    ae_hasDerivAt_sub_marginalGeneral ht₀ ht₀T hQ_gen hQ_int hp₀ pBase sTil hsTil_nn hint_rev_Icc x
  have hphi_d := ae_all_iff.mpr fun x ↦
    ae_hasDerivAt_adjointBackwardSolIcc ht₀T hQ_nn hsTil_nn hint_rev_Icc ψ x
  have hF_d : ∀ᵐ t, t ∈ uIoc t₀ T → HasDerivAt F (-g t) t := by
    rw [ae_restrict_iff' measurableSet_Icc] at hlam_d hphi_d
    filter_upwards [hlam_d, hphi_d] with t hdlam hdphi ht
    have ht_Icc : t ∈ Icc t₀ T := Ioc_subset_Icc_self (uIoc_of_le ht₀T ▸ ht)
    have hphi_x (x : Ω) : HasDerivAt (fun r ↦ phi r x)
        (∑ y : Ω, revRateMatrix (Q t) (sTil t) x y * phi t y) t :=
      (hdphi ht_Icc x).congr_deriv (by rw [approxRevGen_def, Matrix.mulVec, dotProduct])
    exact (HasDerivAt.fun_sum fun x _ ↦ (hdlam ht_Icc x).mul (hphi_x x)).congr_deriv
      (sum_error_adjoint_deriv_general (Q t) (p t) (lam t) (phi t) (discreteScore (p t)) (sTil t))
  have hftc : ∫ t in t₀..T, (-g t) = F T - F t₀ := hF_ac.integral_eq_sub_of_ae_hasDerivAt hF_d
  rw [intervalIntegral.integral_neg] at hftc
  have hFt₀ : F t₀ = (∑ x : Ω, p t₀ x * ψ x) - ∑ x : Ω, pTil t₀ x * ψ x := by
    simp only [F, lam, phi, adjointBackwardSolIcc_initial, sub_mul, Finset.sum_sub_distrib]
  have hFT : F T = ∑ x : Ω, (p T x - pBase x) * phi T x := by
    simp only [F, lam, pTil, approxReverseMarginalIcc_terminal]
  linarith

/-- General-rate adjoint duality identity on `[0, T]`. -/
theorem expectation_sub_approxReverseMarginalGeneral_eq {Q : ℝ → Matrix Ω Ω ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hQ_gen : ∀ t ∈ Icc 0 T, (Q t).IsMarkovGenerator) (hQ_int : IsIntegrableRateMatrix Q T)
    {p₀ : Ω → ℝ} (hp₀ : ProbabilityTheory.IsProbDist p₀) (pBase ψ : Ω → ℝ)
    (sTil : ℝ → Ω → Ω → ℝ) (hsTil_nn : ∀ t ∈ Icc 0 T, ∀ x y, x ≠ y → 0 ≤ sTil t x y)
    (hint_rev : ∀ x y, x ≠ y → IntegrableOn (fun t ↦ approxRevGen Q sTil t x y) (Icc 0 T)) :
    (∑ x : Ω, p₀ x * ψ x) - ∑ x : Ω, approxReverseMarginal Q sTil T pBase 0 x * ψ x =
      (∑ x : Ω, (forwardMarginalGeneral Q T p₀ T x - pBase x) *
          adjointBackwardSol Q sTil T ψ T x) +
        ∫ t in (0 : ℝ)..T, ∑ x : Ω, ∑ y ∈ Finset.univ.erase x,
          forwardMarginalGeneral Q T p₀ t x * (adjointBackwardSol Q sTil T ψ t y -
            adjointBackwardSol Q sTil T ψ t x) * Q t y x *
            (discreteScore (forwardMarginalGeneral Q T p₀ t) x y - sTil t x y) := by
  simpa only [forwardMarginalGeneral_zero, approxReverseMarginal_def, adjointBackwardSol_def] using
    expectation_sub_approxReverseMarginalGeneralIcc_eq le_rfl hT hQ_gen hQ_int hp₀ pBase ψ sTil
      hsTil_nn hint_rev

/-- Agreement of `forwardMarginalGeneral (scaledProdGen Q₀ d β)` with `forwardMarginal`. -/
theorem forwardMarginalGeneral_scaledProdGen_eq {S : Type*} [Fintype S] [DecidableEq S]
    {Q₀ : Matrix S S ℝ} (hQ₀ : Q₀.IsMarkovGenerator) (d : ℕ) {β : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hnn : ∀ t ∈ Icc 0 T, 0 ≤ β t) (hint : IntervalIntegrable β volume 0 T)
    (p₀ : (Fin d → S) → ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    forwardMarginalGeneral (scaledProdGen Q₀ d β) T p₀ t = forwardMarginal Q₀ d β T p₀ t := by
  have hQ_gen : ∀ u ∈ Icc 0 T, (scaledProdGen Q₀ d β u).IsMarkovGenerator := fun u hu ↦ by
    rw [scaledProdGen_def]; exact (isMarkovGenerator_productTokGenerator hQ₀ d).smul (hnn u hu)
  have hQ_int : IsIntegrableRateMatrix (scaledProdGen Q₀ d β) T := by
    rw [isIntegrableRateMatrix_iff]; intro x y; simp_rw [scaledProdGen_apply]
    exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp hint).mul_const _
  have hfp := isLocallyIntegrableGenerator_forwardProdGen hQ₀ d hT hint
  have hη_d : ∀ᵐ u ∂volume.restrict (Icc 0 T),
      HasDerivAt (Matrix.markovFlow (forwardProdGen Q₀ d β T) (WithLp.toLp 2 p₀))
        (WithLp.toLp 2 (fun i ↦ ∑ j, Matrix.markovFlow (forwardProdGen Q₀ d β T)
          (WithLp.toLp 2 p₀) u j * regularizeGenerator (scaledProdGen Q₀ d β) T u j i)) u := by
    filter_upwards [Matrix.ae_hasDerivAt_markovFlow hfp (WithLp.toLp 2 p₀) hT,
      ae_restrict_mem measurableSet_Icc, regularizeSchedule_ae_eq hT hnn hint,
      regularizeGeneratorIcc_ae_eq hQ_gen fun u v _ ↦
        (isIntegrableRateMatrix_iff _ _).mp hQ_int u v] with u hdu hu hβu hQu
    refine hdu.congr_deriv ?_; ext i; simp only [regularizeGenerator_def, hQu]
    have hfeq : forwardProdGen Q₀ d β T u = scaledProdGen Q₀ d β u := by
      ext a b; rw [forwardProdGen_apply, scaledProdGen_apply, hβu]
    have hdiag : ∑ j ∈ Finset.univ.erase i, scaledProdGen Q₀ d β u i j =
        -scaledProdGen Q₀ d β u i i := (hQ_gen u hu).departureRate_eq_neg_diag i
    change (∑ j ∈ Finset.univ.erase i,
        Matrix.markovFlow (forwardProdGen Q₀ d β T) (WithLp.toLp 2 p₀) u j *
          forwardProdGen Q₀ d β T u j i) -
      Matrix.markovFlow (forwardProdGen Q₀ d β T) (WithLp.toLp 2 p₀) u i *
        ∑ j ∈ Finset.univ.erase i, forwardProdGen Q₀ d β T u i j =
      ∑ j, Matrix.markovFlow (forwardProdGen Q₀ d β T) (WithLp.toLp 2 p₀) u j *
        scaledProdGen Q₀ d β u j i
    rw [hfeq, hdiag, mul_neg, sub_neg_eq_add,
      Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i)]
  have heq := Matrix.eqOn_markovFlow_of_ac (isLocIntGen_reg hQ_int) hT
    (Matrix.absolutelyContinuousOnInterval_markovFlow hfp (WithLp.toLp 2 p₀) hT)
    (Matrix.markovFlow_zero _ _) hη_d ht
  ext x; rw [forwardMarginalGeneral_apply, forwardMarginal_apply, ← heq]

end GeneralForwardAndDuality

/-! ### 2. Equivalence of the three formulations of `L_3` (`Lemma E.13`) -/

section CubicRemainderFormulations

private lemma sum_offDiag_eq {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (f : Ω → Ω → ℝ) :
    ∑ p ∈ (Finset.univ : Finset Ω).offDiag, f p.1 p.2 =
      ∑ x : Ω, ∑ y ∈ Finset.univ.erase x, f x y := by
  have hD : (Finset.univ : Finset Ω).offDiag =
      (Finset.univ ×ˢ Finset.univ).filter fun p : Ω × Ω ↦ p.1 ≠ p.2 := by
    ext ⟨x, y⟩; simp
  rw [hD, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Finset.sum_erase_add Finset.univ (fun y ↦ if x ≠ y then f x y else 0) (Finset.mem_univ x)]
  simp only [ne_eq, not_true_eq_false, ↓reduceIte, add_zero]
  exact Finset.sum_congr rfl fun y hy ↦
    ite_eq_left_iff.mpr fun h ↦ (h (Finset.ne_of_mem_erase hy).symm).elim

private lemma sum_offDiag_swap {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (f : Ω → Ω → ℝ) :
    ∑ x : Ω, ∑ y ∈ Finset.univ.erase x, f x y = ∑ y : Ω, ∑ x ∈ Finset.univ.erase y, f x y := by
  have hl (z : Ω) (g : Ω → ℝ) : ∑ w ∈ Finset.univ.erase z, g w =
      ∑ w : Ω, if w = z then 0 else g w := by
    rw [← Finset.sum_erase_add Finset.univ (fun w ↦ if w = z then 0 else g w) (Finset.mem_univ z)]
    simp only [↓reduceIte, add_zero]
    exact Finset.sum_congr rfl fun w hw ↦
      (ite_eq_right_iff.mpr fun h ↦ ((Finset.ne_of_mem_erase hw) h).elim).symm
  simp_rw [hl]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp [eq_comm]

/-- Equivalence of the general-rate and exit-rate cubic remainder formulations on `[t₀, T]`. -/
theorem cubicRemainderLossGeneralIcc_eq_exit {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (Q : ℝ → Matrix Ω Ω ℝ) (p : ℝ → Ω → ℝ) (sTil : ℝ → Ω → Ω → ℝ) (t₀ T : ℝ) :
    cubicRemainderLossGeneralIcc Q p (fun t ↦ discreteScore (p t)) sTil t₀ T =
      cubicRemainderLossExitIcc Q p (fun t ↦ discreteScore (p t)) sTil t₀ T := by
  rw [cubicRemainderLossGeneralIcc_def, cubicRemainderLossExitIcc_def]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp_rw [Finset.mul_sum, discreteScore_apply]; rw [sum_offDiag_swap]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hpx : p t x = 0
  · simp only [hpx, div_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
  · by_cases hpy : p t y = 0
    · simp only [hpy, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        div_zero, mul_zero]
    · generalize Q t y x = q
      generalize |p t y / p t x - sTil t x y| ^ 3 = c
      field_simp

/-- Equivalence of the general-rate and exit-rate cubic remainder formulations on `[0, T]`. -/
theorem cubicRemainderLossGeneral_eq_exit {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (Q : ℝ → Matrix Ω Ω ℝ) (p : ℝ → Ω → ℝ) (sTil : ℝ → Ω → Ω → ℝ) (T : ℝ) :
    cubicRemainderLossGeneral Q p (fun t ↦ discreteScore (p t)) sTil T =
      cubicRemainderLossExitIcc Q p (fun t ↦ discreteScore (p t)) sTil 0 T := by
  rw [cubicRemainderLossGeneral_def]
  exact cubicRemainderLossGeneralIcc_eq_exit Q p sTil 0 T

/-- Equivalence of the general-rate and masked cubic remainder formulations on `[t₀, T]`. -/
theorem cubicRemainderLossGeneralIcc_masked_eq {S : Type*} [Fintype S] [DecidableEq S]
    (m : S) (d : ℕ) (β : ℝ → ℝ) {p : ℝ → (Fin d → S) → ℝ}
    (sTil : ℝ → (Fin d → S) → (Fin d → S) → ℝ) {t₀ T : ℝ} (ht₀T : t₀ ≤ T)
    (hp : ∀ t ∈ Icc t₀ T, ProbabilityTheory.IsProbDist (p t)) :
    cubicRemainderLossGeneralIcc (maskedRateMatrix m d β) p (fun t ↦ discreteScore (p t))
        sTil t₀ T =
      cubicRemainderLossIcc m d β p (fun t ↦ discreteScore (p t)) sTil t₀ T := by
  rw [cubicRemainderLossGeneralIcc_eq_exit, cubicRemainderLossExitIcc_def,
    cubicRemainderLossIcc_def]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  have hrew : (∑ y : Fin d → S, p t y * ∑ x ∈ Finset.univ.erase y, maskedRateMatrix m d β t y x *
      (|discreteScore (p t) x y - sTil t x y| ^ 3 / (discreteScore (p t) x y) ^ 3)) =
      ∑ y : Fin d → S, ∑ x ∈ Finset.univ.erase y, maskedRateMatrix m d β t y x *
        (p t y * (|discreteScore (p t) x y - sTil t x y| ^ 3 / (discreteScore (p t) x y) ^ 3)) :=
    Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hrew, sum_maskedRateMatrix_eq_sum_successorFinset, mul_assoc,
    ← sum_nonMask_successor_eq_condExpect m d (hp t (uIcc_of_le ht₀T ▸ ht)), Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum]

/-- Equivalence of the general-rate and masked cubic remainder formulations on `[0, T]`. -/
theorem cubicRemainderLossGeneral_masked_eq {S : Type*} [Fintype S] [DecidableEq S]
    (m : S) (d : ℕ) (β : ℝ → ℝ) {p : ℝ → (Fin d → S) → ℝ}
    (sTil : ℝ → (Fin d → S) → (Fin d → S) → ℝ) {T : ℝ} (hT : 0 ≤ T)
    (hp : ∀ t ∈ Icc 0 T, ProbabilityTheory.IsProbDist (p t)) :
    cubicRemainderLossGeneral (maskedRateMatrix m d β) p (fun t ↦ discreteScore (p t)) sTil T =
      cubicRemainderLoss m d β p (fun t ↦ discreteScore (p t)) sTil T := by
  rw [cubicRemainderLossGeneral_def, ← cubicRemainderLossIcc_zero]
  exact cubicRemainderLossGeneralIcc_masked_eq m d β sTil hT hp

/-- Equivalence of the general-rate and uniform cubic remainder formulations on `[t₀, T]`. -/
theorem cubicRemainderLossGeneralIcc_uniform_eq {S : Type*} [Fintype S] [DecidableEq S]
    (d : ℕ) (β : ℝ → ℝ) (p : ℝ → (Fin d → S) → ℝ)
    (sTil : ℝ → (Fin d → S) → (Fin d → S) → ℝ) (t₀ T : ℝ) :
    cubicRemainderLossGeneralIcc (uniformRateMatrix S d β) p (fun t ↦ discreteScore (p t))
        sTil t₀ T =
      cubicRemainderLossUniformIcc S d β p (fun t ↦ discreteScore (p t)) sTil t₀ T := by
  rw [cubicRemainderLossGeneralIcc_def, cubicRemainderLossUniformIcc_def]
  refine intervalIntegral.integral_congr fun t _ ↦ Finset.sum_congr rfl fun x _ ↦ congrArg _ ?_
  have hcongr : ∑ y ∈ Finset.univ.erase x, uniformRateMatrix S d β t y x *
      (|discreteScore (p t) x y - sTil t x y| ^ 3 / (discreteScore (p t) x y) ^ 2) =
      ∑ y ∈ Finset.univ.erase x, if hammingDist y x = 1 then (β t / (Fintype.card S : ℝ)) *
        (|discreteScore (p t) x y - sTil t x y| ^ 3 / (discreteScore (p t) x y) ^ 2) else 0 := by
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    by_cases hd : hammingDist y x = 1
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hd).elim, uniformRateMatrix_apply]
      obtain ⟨_, ⟨hyxi, _, hgen⟩, _⟩ :=
        productTokGenerator_eq_of_hammingDist_eq_one (uniformTokGenerator S) d hd
      rw [hgen, uniformTokGenerator_apply, ite_eq_right_iff.mpr fun h ↦ (hyxi h).elim]
      ring
    · rw [ite_eq_right_iff.mpr fun h ↦ (hd h).elim, uniformRateMatrix_apply,
        productTokGenerator_eq_zero_of_hammingDist_ne_one _ d (Finset.ne_of_mem_erase hy) hd,
        mul_zero, zero_mul]
  rw [hcongr, ← Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext y; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun hyx ↦ by simp [hyx] at h, h⟩⟩

/-- Equivalence of the general-rate and uniform cubic remainder formulations on `[0, T]`. -/
theorem cubicRemainderLossGeneral_uniform_eq {S : Type*} [Fintype S] [DecidableEq S]
    (d : ℕ) (β : ℝ → ℝ) (p : ℝ → (Fin d → S) → ℝ)
    (sTil : ℝ → (Fin d → S) → (Fin d → S) → ℝ) (T : ℝ) :
    cubicRemainderLossGeneral (uniformRateMatrix S d β) p (fun t ↦ discreteScore (p t)) sTil T =
      cubicRemainderLossUniform S d β p (fun t ↦ discreteScore (p t)) sTil T := by
  rw [cubicRemainderLossGeneral_def, cubicRemainderLossUniform_def]
  exact cubicRemainderLossGeneralIcc_uniform_eq d β p sTil 0 T

end CubicRemainderFormulations

/-! ### 3. General-rate WRSM-by-SE+`L_3` bound and loss integrability -/

section GeneralWRSMLossBounds

private lemma general_loss_scalar_bounds {px py q r : ℝ} (hpx : 0 ≤ px) (hpy : 0 ≤ py)
    (hpy1 : py ≤ 1) (hq : 0 ≤ q)
    (hr : 0 < px * q → r ∈ Icc ((py / px) / 2) (3 * (py / px) / 2)) :
    0 ≤ px * (q * bregmanDiv (py / px) r) ∧ px * (q * bregmanDiv (py / px) r) ≤ (3 / 2 : ℝ) * q ∧
      px * (q * (py / px) * (1 - r / (py / px)) ^ 2) ≤ q ∧
      px * (q * (|py / px - r| ^ 3 / (py / px) ^ 2)) ≤ q ∧
      px * (q * (py / px) * (1 - r / (py / px)) ^ 2) ≤ 2 * (px * (q * bregmanDiv (py / px) r)) +
        (4 / 3 : ℝ) * (px * (q * (|py / px - r| ^ 3 / (py / px) ^ 2))) := by
  rcases eq_or_lt_of_le (mul_nonneg hpx hq) with hw0 | hw_pos
  · have h1 : px * (q * bregmanDiv (py / px) r) = 0 := by rw [← mul_assoc, ← hw0, zero_mul]
    have h2 : px * (q * (py / px) * (1 - r / (py / px)) ^ 2) = 0 := by
      rw [show px * (q * (py / px) * (1 - r / (py / px)) ^ 2) =
        (px * q) * ((py / px) * (1 - r / (py / px)) ^ 2) by ring, ← hw0, zero_mul]
    have h3 : px * (q * (|py / px - r| ^ 3 / (py / px) ^ 2)) = 0 := by
      rw [← mul_assoc, ← hw0, zero_mul]
    rw [h1, h2, h3]; exact ⟨le_rfl, by linarith, hq, hq, by linarith⟩
  · have hmem := hr hw_pos; have hs_nn : 0 ≤ py / px := div_nonneg hpy hpx
    rcases eq_or_lt_of_le hs_nn with hs0 | hs_pos
    · rw [← hs0, show r = 0 by linarith [hmem.1, hmem.2, hs0], bregmanDiv_self]
      simp only [mul_zero, div_zero, sub_zero, zero_pow (by norm_num : 2 ≠ 0),
        zero_pow (by norm_num : 3 ≠ 0), abs_zero, one_pow, mul_one, add_zero]
      exact ⟨le_rfl, by linarith, hq, hq, le_rfl⟩
    · have hr_pos : 0 < r := by linarith [hmem.1]
      have hps : px * (py / px) = py := mul_div_cancel₀ py (pos_of_mul_pos_left hw_pos hq).ne'
      have hqpy : q * py ≤ q := (mul_le_mul_of_nonneg_left hpy1 hq).trans_eq (mul_one q)
      have hb_le : bregmanDiv (py / px) r ≤ (3 / 2 : ℝ) * (py / px) := by
        have hratio : (py / px) / r ≤ 2 := (div_le_iff₀ hr_pos).mpr (by linarith [hmem.1])
        have hlog : Real.log ((py / px) / r) ≤ 1 :=
          (Real.log_le_sub_one_of_pos (div_pos hs_pos hr_pos)).trans (by linarith)
        rw [bregmanDiv_def]; linarith [mul_le_mul_of_nonneg_left hlog hs_pos.le, hmem.2]
      have hsq : (1 - r / (py / px)) ^ 2 ≤ 1 := by
        have hlo : 1 / 2 ≤ r / (py / px) := (le_div_iff₀ hs_pos).mpr (by linarith [hmem.1])
        have hhi : r / (py / px) ≤ 3 / 2 := (div_le_iff₀ hs_pos).mpr (by linarith [hmem.2])
        rw [sq_le_one_iff_abs_le_one, abs_le]; exact ⟨by linarith, by linarith⟩
      have hcub_le : |py / px - r| ^ 3 / (py / px) ^ 2 ≤ py / px := by
        rw [div_le_iff₀ (pow_pos hs_pos 2)]
        calc |py / px - r| ^ 3 ≤ ((py / px) / 2) ^ 3 := pow_le_pow_left₀ (abs_nonneg _)
              (abs_le.mpr ⟨by linarith [hmem.2], by linarith [hmem.1]⟩) 3
          _ ≤ (py / px) * (py / px) ^ 2 := by nlinarith [pow_pos hs_pos 3]
      have hmain := mul_le_mul_of_nonneg_left
        (half_rel_sq_le_bregmanDiv_add_cubic hs_pos hmem) (mul_nonneg zero_le_two hw_pos.le)
      refine ⟨mul_nonneg hpx (mul_nonneg hq (bregmanDiv_nonneg hs_nn hr_pos)), ?_, ?_, ?_, ?_⟩
      · have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb_le hq) hpx
        rw [show px * (q * ((3 / 2 : ℝ) * (py / px))) =
          (3 / 2 : ℝ) * (q * (px * (py / px))) by ring, hps] at h1; linarith
      · rw [show px * (q * (py / px) * (1 - r / (py / px)) ^ 2) =
          (q * (px * (py / px))) * (1 - r / (py / px)) ^ 2 by ring, hps]
        exact (mul_le_mul hqpy hsq (sq_nonneg _) hq).trans_eq (mul_one q)
      · have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcub_le hq) hpx
        rw [show px * (q * (py / px)) = q * (px * (py / px)) by ring, hps] at h1
        exact h1.trans hqpy
      · linarith [show 2 * (px * q) * (py / px / 2 * (1 - r / (py / px)) ^ 2) =
            px * (q * (py / px) * (1 - r / (py / px)) ^ 2) by ring,
          show 2 * (px * q) * (bregmanDiv (py / px) r + 2 * |py / px - r| ^ 3 /
            (3 * (py / px) ^ 2)) = 2 * (px * (q * bregmanDiv (py / px) r)) +
              (4 / 3 : ℝ) * (px * (q * (|py / px - r| ^ 3 / (py / px) ^ 2))) by ring]

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- Nonnegativity of `wsmLossIcc` on `[t₀, T]`. -/
theorem wsmLossIcc_nonneg {Q : ℝ → Matrix Ω Ω ℝ} {p : ℝ → Ω → ℝ} (s sTil : ℝ → Ω → Ω → ℝ)
    {t₀ T : ℝ} (ht₀T : t₀ ≤ T) (hp : ∀ t ∈ Icc t₀ T, ∀ x, 0 ≤ p t x)
    (hQ : ∀ t ∈ Icc t₀ T, ∀ x y, x ≠ y → 0 ≤ Q t y x) : 0 ≤ wsmLossIcc Q p s sTil t₀ T := by
  rw [wsmLossIcc_def]
  exact intervalIntegral.integral_nonneg ht₀T fun t ht ↦ mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun x _ ↦ mul_nonneg (hp t ht x) (Finset.sum_nonneg fun y hy ↦
      mul_nonneg (hQ t ht x y (Finset.ne_of_mem_erase hy).symm) (sq_nonneg _)))

/-- Nonnegativity of `wrsmLossIcc` on `[t₀, T]` for `s t = discreteScore (p t)`. -/
theorem wrsmLossIcc_nonneg {Q : ℝ → Matrix Ω Ω ℝ} {p : ℝ → Ω → ℝ} (sTil : ℝ → Ω → Ω → ℝ)
    {t₀ T : ℝ} (ht₀T : t₀ ≤ T) (hp : ∀ t ∈ Icc t₀ T, ∀ x, 0 ≤ p t x)
    (hQ : ∀ t ∈ Icc t₀ T, ∀ x y, x ≠ y → 0 ≤ Q t y x) :
    0 ≤ wrsmLossIcc Q p (fun t ↦ discreteScore (p t)) sTil t₀ T := by
  rw [wrsmLossIcc_def]; simp_rw [discreteScore_apply]
  exact intervalIntegral.integral_nonneg ht₀T fun t ht ↦ Finset.sum_nonneg fun x _ ↦
    mul_nonneg (hp t ht x) (Finset.sum_nonneg fun y hy ↦
      mul_nonneg (mul_nonneg (hQ t ht x y (Finset.ne_of_mem_erase hy).symm)
        (div_nonneg (hp t ht y) (hp t ht x))) (sq_nonneg _))

/-- Nonnegativity of `cubicRemainderLossGeneralIcc` on `[t₀, T]`. -/
theorem cubicRemainderLossGeneralIcc_nonneg {Q : ℝ → Matrix Ω Ω ℝ} {p : ℝ → Ω → ℝ}
    (s sTil : ℝ → Ω → Ω → ℝ) {t₀ T : ℝ} (ht₀T : t₀ ≤ T) (hp : ∀ t ∈ Icc t₀ T, ∀ x, 0 ≤ p t x)
    (hQ : ∀ t ∈ Icc t₀ T, ∀ x y, x ≠ y → 0 ≤ Q t y x) :
    0 ≤ cubicRemainderLossGeneralIcc Q p s sTil t₀ T := by
  rw [cubicRemainderLossGeneralIcc_def]
  exact intervalIntegral.integral_nonneg ht₀T fun t ht ↦ Finset.sum_nonneg fun x _ ↦
    mul_nonneg (hp t ht x) (Finset.sum_nonneg fun y hy ↦
      mul_nonneg (hQ t ht x y (Finset.ne_of_mem_erase hy).symm)
        (div_nonneg (pow_nonneg (abs_nonneg _) 3) (sq_nonneg _)))

/-- Nonnegativity of `seLossIcc` on `[t₀, T]` under the score-ratio condition. -/
theorem seLossIcc_nonneg {Q : ℝ → Matrix Ω Ω ℝ} {p : ℝ → Ω → ℝ} {sTil : ℝ → Ω → Ω → ℝ}
    {t₀ T : ℝ} (ht₀T : t₀ ≤ T) (hp : ∀ t ∈ Icc t₀ T, ProbabilityTheory.IsProbDist (p t))
    (hQ : ∀ t ∈ Icc t₀ T, ∀ x y, x ≠ y → 0 ≤ Q t y x)
    (hsTil_bdd : ∀ t ∈ Icc t₀ T, ∀ x y : Ω, x ≠ y → 0 < p t x * Q t y x →
      sTil t x y ∈ Icc (discreteScore (p t) x y / 2) (3 * discreteScore (p t) x y / 2)) :
    0 ≤ seLossIcc Q p (fun t ↦ discreteScore (p t)) sTil t₀ T := by
  rw [seLossIcc_def]; simp_rw [discreteScore_apply, Finset.mul_sum]
  exact intervalIntegral.integral_nonneg ht₀T fun t ht ↦ Finset.sum_nonneg fun x _ ↦
    Finset.sum_nonneg fun y hy ↦ (general_loss_scalar_bounds ((hp t ht).nonneg x)
      ((hp t ht).nonneg y) ((hp t ht).le_one y) (hQ t ht x y (Finset.ne_of_mem_erase hy).symm)
      (fun hw ↦ by
        simpa only [discreteScore_apply] using
          hsTil_bdd t ht x y (Finset.ne_of_mem_erase hy).symm hw)).1

private lemma intervalIntegrable_general_sum {Q : ℝ → Matrix Ω Ω ℝ} {t₀ T C : ℝ}
    (ht₀ : 0 ≤ t₀) (ht₀T : t₀ ≤ T) (hQ_int : IsIntegrableRateMatrix Q T) {f : ℝ → Ω → Ω → ℝ}
    (hmeas : ∀ x y, x ≠ y → AEStronglyMeasurable (fun t ↦ f t x y) (volume.restrict (Icc t₀ T)))
    (hbdd : ∀ t ∈ Icc t₀ T, ∀ x y, x ≠ y → 0 ≤ f t x y ∧ f t x y ≤ C * Q t y x) :
    IntervalIntegrable (fun t ↦ ∑ x : Ω, ∑ y ∈ Finset.univ.erase x, f t x y) volume t₀ T := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht₀T]
  refine integrable_finsetSum _ fun x _ ↦ integrable_finsetSum _ fun y hy ↦ ?_
  have hxy : x ≠ y := (Finset.ne_of_mem_erase hy).symm
  refine ((((isIntegrableRateMatrix_iff Q T).mp hQ_int y x).mono_set
    (Icc_subset_Icc_left ht₀)).const_mul C).mono' (hmeas x y hxy) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Real.norm_of_nonneg (hbdd t ht x y hxy).1]; exact (hbdd t ht x y hxy).2

/-- Interval integrability of the general-rate WRSM integrand on `[t₀, T]`. -/
theorem intervalIntegrable_wrsmIcc_general {Q : ℝ → Matrix Ω Ω ℝ} {t₀ T : ℝ} (ht₀ : 0 ≤ t₀)
    (ht₀T : t₀ ≤ T) (hQ_gen : ∀ t ∈ Icc 0 T, (Q t).IsMarkovGenerator)
    (hQ_int : IsIntegrableRateMatrix Q T) {p : ℝ → Ω → ℝ}
    (hp : ∀ t ∈ Icc t₀ T, ProbabilityTheory.IsProbDist (p t))
    (hp_meas : ∀ x, AEStronglyMeasurable (fun t ↦ p t x) (volume.restrict (Icc t₀ T)))
    {sTil : ℝ → Ω → Ω → ℝ}
    (hsTil_meas : ∀ x y, AEStronglyMeasurable (fun t ↦ sTil t x y) (volume.restrict (Icc t₀ T)))
    (hsTil_bdd : ∀ t ∈ Icc t₀ T, ∀ x y : Ω, x ≠ y → 0 < p t x * Q t y x →
      sTil t x y ∈ Icc (discreteScore (p t) x y / 2) (3 * discreteScore (p t) x y / 2)) :
    IntervalIntegrable (fun t ↦ ∑ x : Ω, p t x * ∑ y ∈ Finset.univ.erase x,
      Q t y x * discreteScore (p t) x y * (1 - sTil t x y / discreteScore (p t) x y) ^ 2)
      volume t₀ T := by
  simp_rw [discreteScore_apply, Finset.mul_sum]
  refine intervalIntegrable_general_sum (C := 1) ht₀ ht₀T hQ_int (fun x y _ ↦
    (hp_meas x).mul (((((isIntegrableRateMatrix_iff Q T).mp hQ_int y x).mono_set
      (Icc_subset_Icc_left ht₀)).aestronglyMeasurable.mul ((hp_meas y).div₀ (hp_meas x))).mul
      (((aestronglyMeasurable_const (b := (1 : ℝ))).sub
        ((hsTil_meas x y).div₀ ((hp_meas y).div₀ (hp_meas x)))).pow 2))) fun t ht x y hxy ↦ ?_
  have hQnn := (hQ_gen t ⟨ht₀.trans ht.1, ht.2⟩).offDiag hxy.symm
  exact ⟨mul_nonneg ((hp t ht).nonneg x) (mul_nonneg (mul_nonneg hQnn
    (div_nonneg ((hp t ht).nonneg y) ((hp t ht).nonneg x))) (sq_nonneg _)),
    (general_loss_scalar_bounds ((hp t ht).nonneg x) ((hp t ht).nonneg y) ((hp t ht).le_one y)
      hQnn (fun hw ↦ by
        simpa only [discreteScore_apply] using hsTil_bdd t ht x y hxy hw)).2.2.1.trans_eq
      (one_mul _).symm⟩

/-- Interval integrability of the general-rate score-entropy integrand on `[t₀, T]`. -/
theorem intervalIntegrable_seIcc_general {Q : ℝ → Matrix Ω Ω ℝ} {t₀ T : ℝ} (ht₀ : 0 ≤ t₀)
    (ht₀T : t₀ ≤ T) (hQ_gen : ∀ t ∈ Icc 0 T, (Q t).IsMarkovGenerator)
    (hQ_int : IsIntegrableRateMatrix Q T) {p : ℝ → Ω → ℝ}
    (hp : ∀ t ∈ Icc t₀ T, ProbabilityTheory.IsProbDist (p t))
    (hp_meas : ∀ x, AEStronglyMeasurable (fun t ↦ p t x) (volume.restrict (Icc t₀ T)))
    {sTil : ℝ → Ω → Ω → ℝ}
    (hsTil_meas : ∀ x y, AEStronglyMeasurable (fun t ↦ sTil t x y) (volume.restrict (Icc t₀ T)))
    (hsTil_bdd : ∀ t ∈ Icc t₀ T, ∀ x y : Ω, x ≠ y → 0 < p t x * Q t y x →
      sTil t x y ∈ Icc (discreteScore (p t) x y / 2) (3 * discreteScore (p t) x y / 2)) :
    IntervalIntegrable (fun t ↦ ∑ x : Ω, p t x * ∑ y ∈ Finset.univ.erase x,
      Q t y x * bregmanDiv (discreteScore (p t) x y) (sTil t x y)) volume t₀ T := by
  simp_rw [discreteScore_apply, Finset.mul_sum]
  refine intervalIntegrable_general_sum (C := 3 / 2) ht₀ ht₀T hQ_int (fun x y _ ↦ ?_)
    fun t ht x y hxy ↦ ?_
  · have hs := (hp_meas y).div₀ (hp_meas x)
    simp_rw [bregmanDiv_def]
    exact (hp_meas x).mul ((((isIntegrableRateMatrix_iff Q T).mp hQ_int y x).mono_set
      (Icc_subset_Icc_left ht₀)).aestronglyMeasurable.mul
      (((hs.mul (Real.measurable_log.comp_aemeasurable
        (hs.div₀ (hsTil_meas x y)).aemeasurable).aestronglyMeasurable).add
          (hsTil_meas x y)).sub hs))
  · have hb := general_loss_scalar_bounds ((hp t ht).nonneg x) ((hp t ht).nonneg y)
      ((hp t ht).le_one y) ((hQ_gen t ⟨ht₀.trans ht.1, ht.2⟩).offDiag hxy.symm) (fun hw ↦ by
        simpa only [discreteScore_apply] using hsTil_bdd t ht x y hxy hw)
    exact ⟨hb.1, hb.2.1⟩

/-- Interval integrability of the general-rate cubic remainder integrand on `[t₀, T]`. -/
theorem intervalIntegrable_cubicRemainderGeneralIcc_general {Q : ℝ → Matrix Ω Ω ℝ} {t₀ T : ℝ}
    (ht₀ : 0 ≤ t₀) (ht₀T : t₀ ≤ T) (hQ_gen : ∀ t ∈ Icc 0 T, (Q t).IsMarkovGenerator)
    (hQ_int : IsIntegrableRateMatrix Q T) {p : ℝ → Ω → ℝ}
    (hp : ∀ t ∈ Icc t₀ T, ProbabilityTheory.IsProbDist (p t))
    (hp_meas : ∀ x, AEStronglyMeasurable (fun t ↦ p t x) (volume.restrict (Icc t₀ T)))
    {sTil : ℝ → Ω → Ω → ℝ}
    (hsTil_meas : ∀ x y, AEStronglyMeasurable (fun t ↦ sTil t x y) (volume.restrict (Icc t₀ T)))
    (hsTil_bdd : ∀ t ∈ Icc t₀ T, ∀ x y : Ω, x ≠ y → 0 < p t x * Q t y x →
      sTil t x y ∈ Icc (discreteScore (p t) x y / 2) (3 * discreteScore (p t) x y / 2)) :
    IntervalIntegrable (fun t ↦ ∑ x : Ω, p t x * ∑ y ∈ Finset.univ.erase x,
      Q t y x * (|discreteScore (p t) x y - sTil t x y| ^ 3 / (discreteScore (p t) x y) ^ 2))
      volume t₀ T := by
  simp_rw [discreteScore_apply, Finset.mul_sum]
  refine intervalIntegrable_general_sum (C := 1) ht₀ ht₀T hQ_int (fun x y _ ↦
    (hp_meas x).mul ((((isIntegrableRateMatrix_iff Q T).mp hQ_int y x).mono_set
      (Icc_subset_Icc_left ht₀)).aestronglyMeasurable.mul
      (((((hp_meas y).div₀ (hp_meas x)).sub (hsTil_meas x y)).norm.pow 3).div₀
        (((hp_meas y).div₀ (hp_meas x)).pow 2)))) fun t ht x y hxy ↦ ?_
  have hQnn := (hQ_gen t ⟨ht₀.trans ht.1, ht.2⟩).offDiag hxy.symm
  exact ⟨mul_nonneg ((hp t ht).nonneg x) (mul_nonneg hQnn
    (div_nonneg (pow_nonneg (abs_nonneg _) 3) (sq_nonneg _))),
    (general_loss_scalar_bounds ((hp t ht).nonneg x) ((hp t ht).nonneg y) ((hp t ht).le_one y)
      hQnn (fun hw ↦ by
        simpa only [discreteScore_apply] using hsTil_bdd t ht x y hxy hw)).2.2.2.1.trans_eq
      (one_mul _).symm⟩

/-- General-rate WRSM-by-SE+`L_3` bound on `[t₀, T]`. -/
theorem wrsmLossIcc_le_two_seLossIcc_add_cubic_general {Q : ℝ → Matrix Ω Ω ℝ} {t₀ T : ℝ}
    (ht₀ : 0 ≤ t₀) (ht₀T : t₀ ≤ T) (hQ_gen : ∀ t ∈ Icc 0 T, (Q t).IsMarkovGenerator)
    (hQ_int : IsIntegrableRateMatrix Q T) {p : ℝ → Ω → ℝ}
    (hp : ∀ t ∈ Icc t₀ T, ProbabilityTheory.IsProbDist (p t))
    (hp_meas : ∀ x, AEStronglyMeasurable (fun t ↦ p t x) (volume.restrict (Icc t₀ T)))
    {sTil : ℝ → Ω → Ω → ℝ}
    (hsTil_meas : ∀ x y, AEStronglyMeasurable (fun t ↦ sTil t x y) (volume.restrict (Icc t₀ T)))
    (hsTil_bdd : ∀ t ∈ Icc t₀ T, ∀ x y : Ω, x ≠ y → 0 < p t x * Q t y x →
      sTil t x y ∈ Icc (discreteScore (p t) x y / 2) (3 * discreteScore (p t) x y / 2)) :
    wrsmLossIcc Q p (fun t ↦ discreteScore (p t)) sTil t₀ T ≤
      2 * seLossIcc Q p (fun t ↦ discreteScore (p t)) sTil t₀ T +
        (4 / 3 : ℝ) * cubicRemainderLossGeneralIcc Q p (fun t ↦ discreteScore (p t)) sTil t₀ T := by
  have h1 := intervalIntegrable_wrsmIcc_general ht₀ ht₀T hQ_gen hQ_int hp hp_meas hsTil_meas
    hsTil_bdd
  have h2 := intervalIntegrable_seIcc_general ht₀ ht₀T hQ_gen hQ_int hp hp_meas hsTil_meas
    hsTil_bdd
  have h3 := intervalIntegrable_cubicRemainderGeneralIcc_general ht₀ ht₀T hQ_gen hQ_int hp hp_meas
    hsTil_meas hsTil_bdd
  rw [wrsmLossIcc_def, seLossIcc_def, cubicRemainderLossGeneralIcc_def,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (h2.const_mul 2) (h3.const_mul (4 / 3 : ℝ))]
  refine intervalIntegral.integral_mono_on ht₀T h1 ((h2.const_mul 2).add (h3.const_mul _))
    fun t ht ↦ ?_
  simp_rw [discreteScore_apply, Finset.mul_sum]; rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ ↦ ?_; rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y hy ↦ (general_loss_scalar_bounds ((hp t ht).nonneg x)
    ((hp t ht).nonneg y) ((hp t ht).le_one y)
    ((hQ_gen t ⟨ht₀.trans ht.1, ht.2⟩).offDiag (Finset.ne_of_mem_erase hy)) fun hw ↦ by
      simpa only [discreteScore_apply] using
        hsTil_bdd t ht x y (Finset.ne_of_mem_erase hy).symm hw).2.2.2.2

/-- General-rate WRSM-by-SE+`L_3` bound on `[0, T]`. -/
theorem wrsmLoss_le_two_seLoss_add_cubic_general {Q : ℝ → Matrix Ω Ω ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hQ_gen : ∀ t ∈ Icc 0 T, (Q t).IsMarkovGenerator) (hQ_int : IsIntegrableRateMatrix Q T)
    {p : ℝ → Ω → ℝ} (hp : ∀ t ∈ Icc 0 T, ProbabilityTheory.IsProbDist (p t))
    (hp_meas : ∀ x, AEStronglyMeasurable (fun t ↦ p t x) (volume.restrict (Icc 0 T)))
    {sTil : ℝ → Ω → Ω → ℝ}
    (hsTil_meas : ∀ x y, AEStronglyMeasurable (fun t ↦ sTil t x y) (volume.restrict (Icc 0 T)))
    (hsTil_bdd : ∀ t ∈ Icc 0 T, ∀ x y : Ω, x ≠ y → 0 < p t x * Q t y x →
      sTil t x y ∈ Icc (discreteScore (p t) x y / 2) (3 * discreteScore (p t) x y / 2)) :
    wrsmLoss Q p (fun t ↦ discreteScore (p t)) sTil T ≤
      2 * seLoss Q p (fun t ↦ discreteScore (p t)) sTil T +
        (4 / 3 : ℝ) * cubicRemainderLossGeneral Q p (fun t ↦ discreteScore (p t)) sTil T := by
  simpa only [wrsmLossIcc_zero, seLossIcc_zero, cubicRemainderLossGeneral_def] using
    wrsmLossIcc_le_two_seLossIcc_add_cubic_general le_rfl hT hQ_gen hQ_int hp hp_meas
      hsTil_meas hsTil_bdd

end GeneralWRSMLossBounds

/-! ### 4. General-rate SE and WSM error bounds (`Lemmas E.6, E.9`, `Corollaries E.7, E.10`) -/

section GeneralErrorBounds

private lemma abs_integral_sum_mul_le_sqrt {ι : Type*} (s : Finset ι) {t₀ T : ℝ} (ht₀T : t₀ ≤ T)
    {a b : ℝ → ι → ℝ} (ha : IntervalIntegrable (fun t ↦ ∑ i ∈ s, a t i ^ 2) volume t₀ T)
    (hb : IntervalIntegrable (fun t ↦ ∑ i ∈ s, b t i ^ 2) volume t₀ T)
    (hab : IntervalIntegrable (fun t ↦ ∑ i ∈ s, a t i * b t i) volume t₀ T) :
    |∫ t in t₀..T, ∑ i ∈ s, a t i * b t i| ≤
      Real.sqrt (∫ t in t₀..T, ∑ i ∈ s, a t i ^ 2) *
        Real.sqrt (∫ t in t₀..T, ∑ i ∈ s, b t i ^ 2) := by
  let I := ∫ t in t₀..T, ∑ i ∈ s, a t i * b t i
  let A := ∫ t in t₀..T, ∑ i ∈ s, a t i ^ 2; let B := ∫ t in t₀..T, ∑ i ∈ s, b t i ^ 2
  have hA : 0 ≤ A :=
    intervalIntegral.integral_nonneg ht₀T fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hq (c : ℝ) : 0 ≤ c ^ 2 * A + 2 * c * I + B := by
    have h0 : 0 ≤ ∫ t in t₀..T, ∑ i ∈ s, (c * a t i + b t i) ^ 2 :=
      intervalIntegral.integral_nonneg ht₀T fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have heq : (fun t ↦ ∑ i ∈ s, (c * a t i + b t i) ^ 2) = fun t ↦
        (c ^ 2 * ∑ i ∈ s, a t i ^ 2 + (2 * c) * ∑ i ∈ s, a t i * b t i) + ∑ i ∈ s, b t i ^ 2 := by
      ext t; simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [heq, intervalIntegral.integral_add ((ha.const_mul _).add (hab.const_mul _)) hb,
      intervalIntegral.integral_add (ha.const_mul _) (hab.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h0; linarith
  have hsq : I ^ 2 ≤ A * B := by
    rcases eq_or_lt_of_le hA with hA0 | hApos
    · by_contra hlt; have hI : I ≠ 0 := by intro h; simp [h, ← hA0] at hlt
      have h1 := hq (-(B + 1) / (2 * I)); rw [← hA0, mul_zero, zero_add] at h1
      linarith [show 2 * (-(B + 1) / (2 * I)) * I = -(B + 1) by field_simp [hI]]
    · have h1 := hq (-I / A)
      rw [show (-I / A) ^ 2 * A + 2 * (-I / A) * I + B = (A * B - I ^ 2) / A by
        field_simp [hApos.ne']; ring, div_nonneg_iff] at h1
      rcases h1 with ⟨h, _⟩ | ⟨_, h⟩ <;> linarith
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul hA]; exact Real.sqrt_le_sqrt hsq

private lemma sq_sub_adjointBackwardSolIcc_le {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {Q : ℝ → Matrix Ω Ω ℝ} {sTil : ℝ → Ω → Ω → ℝ} {t₀ T : ℝ}
    (hint : ∀ x y, x ≠ y → IntegrableOn (fun u ↦ approxRevGen Q sTil u x y) (Icc t₀ T))
    (ψ : Ω → ℝ) {t : ℝ} (ht : t ∈ Icc t₀ T) (x y : Ω) :
    (adjointBackwardSolIcc Q sTil t₀ T ψ t y - adjointBackwardSolIcc Q sTil t₀ T ψ t x) ^ 2 ≤
      4 * ‖ψ‖ ^ 2 := by
  have hy := (norm_le_pi_norm _ y).trans (norm_adjointBackwardSolIcc_le hint ψ ht)
  have hx := (norm_le_pi_norm _ x).trans (norm_adjointBackwardSolIcc_le hint ψ ht)
  rw [Real.norm_eq_abs] at hy hx
  have hsub : |adjointBackwardSolIcc Q sTil t₀ T ψ t y -
      adjointBackwardSolIcc Q sTil t₀ T ψ t x| ≤ 2 * ‖ψ‖ := (abs_sub _ _).trans (by linarith)
  exact (sq_abs _).symm.trans_le ((pow_le_pow_left₀ (abs_nonneg _) hsub 2).trans_eq (by ring))

private lemma abs_integral_weighted_offDiag_le {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {t₀ T : ℝ}
    (ht₀T : t₀ ≤ T) {w₁ w₂ u v : ℝ → Ω → Ω → ℝ}
    (hw₁ : ∀ t ∈ Icc t₀ T, ∀ x y, x ≠ y → 0 ≤ w₁ t x y)
    (hw₂ : ∀ t ∈ Icc t₀ T, ∀ x y, x ≠ y → 0 ≤ w₂ t x y)
    (ha : IntervalIntegrable (fun t ↦ ∑ x, ∑ y ∈ Finset.univ.erase x, w₁ t x y * u t x y ^ 2)
      volume t₀ T)
    (hb : IntervalIntegrable (fun t ↦ ∑ x, ∑ y ∈ Finset.univ.erase x, w₂ t x y * v t x y ^ 2)
      volume t₀ T)
    (hm_w₁ : ∀ x y, x ≠ y → AEStronglyMeasurable (fun t ↦ w₁ t x y) (volume.restrict (Icc t₀ T)))
    (hm_w₂ : ∀ x y, x ≠ y → AEStronglyMeasurable (fun t ↦ w₂ t x y) (volume.restrict (Icc t₀ T)))
    (hm_u : ∀ x y, x ≠ y → AEStronglyMeasurable (fun t ↦ u t x y) (volume.restrict (Icc t₀ T)))
    (hm_v : ∀ x y, x ≠ y → AEStronglyMeasurable (fun t ↦ v t x y) (volume.restrict (Icc t₀ T))) :
    |∫ t in t₀..T, ∑ x, ∑ y ∈ Finset.univ.erase x,
        (Real.sqrt (w₁ t x y) * u t x y) * (Real.sqrt (w₂ t x y) * v t x y)| ≤
      Real.sqrt (∫ t in t₀..T, ∑ x, ∑ y ∈ Finset.univ.erase x, w₁ t x y * u t x y ^ 2) *
        Real.sqrt (∫ t in t₀..T, ∑ x, ∑ y ∈ Finset.univ.erase x, w₂ t x y * v t x y ^ 2) := by
  let D : Finset (Ω × Ω) := (Finset.univ : Finset Ω).offDiag
  let a : ℝ → Ω × Ω → ℝ := fun t p ↦ Real.sqrt (w₁ t p.1 p.2) * u t p.1 p.2
  let b : ℝ → Ω × Ω → ℝ := fun t p ↦ Real.sqrt (w₂ t p.1 p.2) * v t p.1 p.2
  have hsq {w z : ℝ → Ω → Ω → ℝ} (hw : ∀ t ∈ Icc t₀ T, ∀ x y, x ≠ y → 0 ≤ w t x y) {t : ℝ}
      (ht : t ∈ Icc t₀ T) : (∑ p ∈ D, (Real.sqrt (w t p.1 p.2) * z t p.1 p.2) ^ 2) =
      ∑ x, ∑ y ∈ Finset.univ.erase x, w t x y * z t x y ^ 2 := by
    rw [← sum_offDiag_eq]; exact Finset.sum_congr rfl fun p hp ↦ by
      rw [mul_pow, Real.sq_sqrt (hw t ht p.1 p.2 (Finset.mem_offDiag.mp hp).2.2)]
  have ha' : IntervalIntegrable (fun t ↦ ∑ p ∈ D, a t p ^ 2) volume t₀ T :=
    ha.congr fun t ht ↦ (hsq hw₁ (Ioc_subset_Icc_self (uIoc_of_le ht₀T ▸ ht))).symm
  have hb' : IntervalIntegrable (fun t ↦ ∑ p ∈ D, b t p ^ 2) volume t₀ T :=
    hb.congr fun t ht ↦ (hsq hw₂ (Ioc_subset_Icc_self (uIoc_of_le ht₀T ▸ ht))).symm
  have hab' : IntervalIntegrable (fun t ↦ ∑ p ∈ D, a t p * b t p) volume t₀ T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht₀T]
    refine ((intervalIntegrable_iff_integrableOn_Icc_of_le ht₀T).mp (ha'.add hb')).mono'
      (Finset.aestronglyMeasurable_fun_sum D fun p hp ↦ by
        have hxy := (Finset.mem_offDiag.mp hp).2.2
        exact ((Real.continuous_sqrt.comp_aestronglyMeasurable (hm_w₁ p.1 p.2 hxy)).mul
          (hm_u p.1 p.2 hxy)).mul ((Real.continuous_sqrt.comp_aestronglyMeasurable
            (hm_w₂ p.1 p.2 hxy)).mul (hm_v p.1 p.2 hxy))) (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs]; refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun p _ ↦ ?_).trans_eq Finset.sum_add_distrib)
    nlinarith [sq_nonneg (|a t p| - |b t p|), abs_mul (a t p) (b t p), sq_abs (a t p),
      sq_abs (b t p)]
  have h1 : (∫ t in t₀..T, ∑ p ∈ D, a t p * b t p) = ∫ t in t₀..T, ∑ x, ∑ y ∈ Finset.univ.erase x,
      (Real.sqrt (w₁ t x y) * u t x y) * (Real.sqrt (w₂ t x y) * v t x y) :=
    intervalIntegral.integral_congr fun t _ ↦ sum_offDiag_eq fun x y ↦ a t (x, y) * b t (x, y)
  have h2 : (∫ t in t₀..T, ∑ p ∈ D, a t p ^ 2) =
      ∫ t in t₀..T, ∑ x, ∑ y ∈ Finset.univ.erase x, w₁ t x y * u t x y ^ 2 :=
    intervalIntegral.integral_congr fun t ht ↦ hsq hw₁ (uIcc_of_le ht₀T ▸ ht)
  have h3 : (∫ t in t₀..T, ∑ p ∈ D, b t p ^ 2) =
      ∫ t in t₀..T, ∑ x, ∑ y ∈ Finset.univ.erase x, w₂ t x y * v t x y ^ 2 :=
    intervalIntegral.integral_congr fun t ht ↦ hsq hw₂ (uIcc_of_le ht₀T ▸ ht)
  rw [← h1, ← h2, ← h3]; exact abs_integral_sum_mul_le_sqrt D ht₀T ha' hb' hab'

private lemma abs_integral_adjoint_weighted_le {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {Q : ℝ → Matrix Ω Ω ℝ} {sTil w₁ w₂ v : ℝ → Ω → Ω → ℝ} {t₀ T : ℝ} (ht₀ : 0 ≤ t₀)
    (ht₀T : t₀ ≤ T) (hQ_int : IsIntegrableRateMatrix Q T)
    (hint_rev : ∀ x y, x ≠ y → IntegrableOn (fun u ↦ approxRevGen Q sTil u x y) (Icc t₀ T))
    (hw₁_m : ∀ x y, x ≠ y → AEStronglyMeasurable (fun t ↦ w₁ t x y) (volume.restrict (Icc t₀ T)))
    (hw₁_bd : ∀ t ∈ Icc t₀ T, ∀ x y, x ≠ y → 0 ≤ w₁ t x y ∧ w₁ t x y ≤ Q t y x)
    (hw₂_nn : ∀ t ∈ Icc t₀ T, ∀ x y, x ≠ y → 0 ≤ w₂ t x y)
    (hw₂_m : ∀ x y, x ≠ y → AEStronglyMeasurable (fun t ↦ w₂ t x y) (volume.restrict (Icc t₀ T)))
    (hv_m : ∀ x y, x ≠ y → AEStronglyMeasurable (fun t ↦ v t x y) (volume.restrict (Icc t₀ T)))
    (hb : IntervalIntegrable (fun t ↦ ∑ x, ∑ y ∈ Finset.univ.erase x, w₂ t x y * v t x y ^ 2)
      volume t₀ T) (ψ : Ω → ℝ) :
    |∫ t in t₀..T, ∑ x, ∑ y ∈ Finset.univ.erase x,
        (Real.sqrt (w₁ t x y) * (adjointBackwardSolIcc Q sTil t₀ T ψ t y -
            adjointBackwardSolIcc Q sTil t₀ T ψ t x)) * (Real.sqrt (w₂ t x y) * v t x y)| ≤
      2 * ‖ψ‖ * Real.sqrt (∫ t in t₀..T, ∑ x, ∑ y ∈ Finset.univ.erase x, w₁ t x y) *
        Real.sqrt (∫ t in t₀..T, ∑ x, ∑ y ∈ Finset.univ.erase x, w₂ t x y * v t x y ^ 2) := by
  let φ := adjointBackwardSolIcc Q sTil t₀ T ψ
  have hφ_m (z : Ω) : AEStronglyMeasurable (fun t ↦ φ t z) (volume.restrict (Icc t₀ T)) :=
    (by simpa only [uIcc_of_le ht₀T] using
      (absolutelyContinuousOnInterval_adjointBackwardSolIcc ht₀T hint_rev ψ z).continuousOn :
      ContinuousOn (fun t ↦ φ t z) (Icc t₀ T)).aestronglyMeasurable measurableSet_Icc
  have hflux : IntervalIntegrable (fun t ↦ ∑ x, ∑ y ∈ Finset.univ.erase x, w₁ t x y) volume t₀ T :=
    intervalIntegrable_general_sum (C := 1) ht₀ ht₀T hQ_int hw₁_m fun t ht x y hxy ↦
      ⟨(hw₁_bd t ht x y hxy).1, (hw₁_bd t ht x y hxy).2.trans_eq (one_mul _).symm⟩
  have ha : IntervalIntegrable (fun t ↦ ∑ x, ∑ y ∈ Finset.univ.erase x,
      w₁ t x y * (φ t y - φ t x) ^ 2) volume t₀ T :=
    intervalIntegrable_general_sum (C := 4 * ‖ψ‖ ^ 2) ht₀ ht₀T hQ_int
      (fun x y hxy ↦ (hw₁_m x y hxy).mul (((hφ_m y).sub (hφ_m x)).pow 2)) fun t ht x y hxy ↦
        ⟨mul_nonneg (hw₁_bd t ht x y hxy).1 (sq_nonneg _),
          (mul_le_mul (hw₁_bd t ht x y hxy).2 (sq_sub_adjointBackwardSolIcc_le hint_rev ψ ht x y)
            (sq_nonneg _) ((hw₁_bd t ht x y hxy).1.trans (hw₁_bd t ht x y hxy).2)).trans_eq
            (mul_comm _ _)⟩
  have hcs := abs_integral_weighted_offDiag_le ht₀T
    (fun t ht x y hxy ↦ (hw₁_bd t ht x y hxy).1) hw₂_nn ha hb hw₁_m hw₂_m
    (fun x y _ ↦ (hφ_m y).sub (hφ_m x)) hv_m
  have ha_le : (∫ t in t₀..T, ∑ x, ∑ y ∈ Finset.univ.erase x, w₁ t x y * (φ t y - φ t x) ^ 2) ≤
      (4 * ‖ψ‖ ^ 2) * ∫ t in t₀..T, ∑ x, ∑ y ∈ Finset.univ.erase x, w₁ t x y := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on ht₀T ha (hflux.const_mul _) fun t ht ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun x _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun y hy ↦ by
      rw [mul_comm (4 * ‖ψ‖ ^ 2)]
      exact mul_le_mul_of_nonneg_left (sq_sub_adjointBackwardSolIcc_le hint_rev ψ ht x y)
        (hw₁_bd t ht x y (Finset.ne_of_mem_erase hy).symm).1
  exact hcs.trans (mul_le_mul_of_nonneg_right ((Real.sqrt_le_sqrt ha_le).trans_eq (by
    rw [Real.sqrt_mul (by positivity), show (4 : ℝ) * ‖ψ‖ ^ 2 = (2 * ‖ψ‖) ^ 2 by ring,
      Real.sqrt_sq (by positivity)])) (Real.sqrt_nonneg _))

private lemma se_term_pointwise_eq {px py q r dphi : ℝ} (hpx : 0 ≤ px) (hpy : 0 ≤ py) (hq : 0 ≤ q)
    (hcancel : px * (py / px) * q = py * q)
    (hr : 0 < px * q → r ∈ Icc ((py / px) / 2) (3 * (py / px) / 2)) :
    px * dphi * q * (py / px - r) =
      (Real.sqrt (py * q) * dphi) * (Real.sqrt (px * q * (py / px)) * (1 - r / (py / px))) := by
  have hprod : px * q * (py / px) = py * q := by linarith
  have hcore : (px * q) * (py / px - r) = (py * q) * (1 - r / (py / px)) := by
    rcases eq_or_lt_of_le (mul_nonneg hpx hq) with hw0 | hw_pos
    · rw [show py * q = 0 by rw [← hprod, ← hw0, zero_mul], ← hw0, zero_mul, zero_mul]
    · have hmem := hr hw_pos; rcases eq_or_lt_of_le (div_nonneg hpy hpx) with hs0 | hs_pos
      · rw [show py * q = 0 by rw [← hprod, ← hs0, mul_zero], ← hs0,
          show r = 0 by linarith [hmem.1, hmem.2, hs0], sub_zero, mul_zero, zero_mul]
      · rw [← show (py / px) * (1 - r / (py / px)) = py / px - r by
          rw [mul_sub, mul_one, mul_div_cancel₀ _ hs_pos.ne'], ← mul_assoc, hprod]
  calc px * dphi * q * (py / px - r) = dphi * ((px * q) * (py / px - r)) := by ring
    _ = dphi * ((Real.sqrt (py * q) * Real.sqrt (px * q * (py / px))) * (1 - r / (py / px))) := by
        rw [hcore, hprod, Real.mul_self_sqrt (mul_nonneg hpy hq)]
    _ = _ := by ring

private lemma integral_Icc_le_zero_T {f : ℝ → ℝ} {t₀ T : ℝ} (ht₀ : 0 ≤ t₀) (ht₀T : t₀ ≤ T)
    (hint : IntervalIntegrable f volume 0 T) (hnn : ∀ t ∈ Icc 0 t₀, 0 ≤ f t) :
    ∫ t in t₀..T, f t ≤ ∫ t in (0 : ℝ)..T, f t := by
  have hT := ht₀.trans ht₀T
  have hpre : IntervalIntegrable f volume 0 t₀ :=
    hint.mono_set (by rw [uIcc_of_le ht₀, uIcc_of_le hT]; exact Icc_subset_Icc_right ht₀T)
  have hsub : IntervalIntegrable f volume t₀ T :=
    hint.mono_set (by rw [uIcc_of_le ht₀T, uIcc_of_le hT]; exact Icc_subset_Icc_left ht₀)
  rw [← intervalIntegral.integral_add_adjacent_intervals hpre hsub]
  have h0 : 0 ≤ ∫ x in (0 : ℝ)..t₀, f x := intervalIntegral.integral_nonneg ht₀ hnn
  linarith

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

private lemma fwdGen_meas_setup {Q : ℝ → Matrix Ω Ω ℝ} {t₀ T : ℝ} (ht₀ : 0 ≤ t₀) (ht₀T : t₀ ≤ T)
    (hQ_int : IsIntegrableRateMatrix Q T) {p₀ : Ω → ℝ} (hp₀ : ProbabilityTheory.IsProbDist p₀) :
    (∀ t ∈ Icc t₀ T, ProbabilityTheory.IsProbDist (forwardMarginalGeneral Q T p₀ t)) ∧
      (∀ z, AEStronglyMeasurable (fun t ↦ forwardMarginalGeneral Q T p₀ t z)
        (volume.restrict (Icc t₀ T))) ∧
      (∀ x y, AEStronglyMeasurable (fun t ↦ Q t y x) (volume.restrict (Icc t₀ T))) ∧
      (∀ x y, AEStronglyMeasurable
        (fun t ↦ discreteScore (forwardMarginalGeneral Q T p₀ t) x y)
        (volume.restrict (Icc t₀ T))) := by
  have hp_m (z : Ω) : AEStronglyMeasurable (fun t ↦ forwardMarginalGeneral Q T p₀ t z)
      (volume.restrict (Icc t₀ T)) :=
    ((continuousOn_forwardMarginalGeneral (ht₀.trans ht₀T) hQ_int p₀ z).mono
      (Icc_subset_Icc_left ht₀)).aestronglyMeasurable measurableSet_Icc
  exact ⟨fun t ht ↦ isProbDist_forwardMarginalGeneral hQ_int hp₀ (ht₀.trans ht.1), hp_m,
    fun x y ↦ (((isIntegrableRateMatrix_iff Q T).mp hQ_int y x).mono_set
      (Icc_subset_Icc_left ht₀)).aestronglyMeasurable,
    fun x y ↦ by simp_rw [discreteScore_apply]; exact (hp_m y).div₀ (hp_m x)⟩

/-- General-rate score-entropy error bound on `[t₀, T]`. -/
theorem abs_integral_error_le_se_general_Icc {Q : ℝ → Matrix Ω Ω ℝ} {t₀ T : ℝ} (ht₀ : 0 ≤ t₀)
    (ht₀T : t₀ ≤ T) (hQ_gen : ∀ t ∈ Icc 0 T, (Q t).IsMarkovGenerator)
    (hQ_int : IsIntegrableRateMatrix Q T) {p₀ : Ω → ℝ} (hp₀ : ProbabilityTheory.IsProbDist p₀)
    {sTil : ℝ → Ω → Ω → ℝ}
    (hsTil_meas : ∀ x y, AEStronglyMeasurable (fun t ↦ sTil t x y) (volume.restrict (Icc t₀ T)))
    (hint_rev : ∀ x y, x ≠ y → IntegrableOn (fun t ↦ approxRevGen Q sTil t x y) (Icc t₀ T))
    (hsTil_bdd : ∀ t ∈ Icc t₀ T, ∀ x y : Ω, x ≠ y →
      0 < forwardMarginalGeneral Q T p₀ t x * Q t y x →
      sTil t x y ∈ Icc (discreteScore (forwardMarginalGeneral Q T p₀ t) x y / 2)
        (3 * discreteScore (forwardMarginalGeneral Q T p₀ t) x y / 2)) (ψ : Ω → ℝ) :
    |∫ t in t₀..T, ∑ x : Ω, ∑ y ∈ Finset.univ.erase x, forwardMarginalGeneral Q T p₀ t x *
        (adjointBackwardSolIcc Q sTil t₀ T ψ t y - adjointBackwardSolIcc Q sTil t₀ T ψ t x) *
        Q t y x * (discreteScore (forwardMarginalGeneral Q T p₀ t) x y - sTil t x y)| ≤
      2 * ‖ψ‖ * Real.sqrt (∫ t in t₀..T, ∑ y : Ω, ∑ x ∈ Finset.univ.erase y,
          Q t y x * forwardMarginalGeneral Q T p₀ t y) *
        Real.sqrt (2 * seLossIcc Q (forwardMarginalGeneral Q T p₀)
            (fun t ↦ discreteScore (forwardMarginalGeneral Q T p₀ t)) sTil t₀ T +
          (4 / 3 : ℝ) * cubicRemainderLossGeneralIcc Q (forwardMarginalGeneral Q T p₀)
            (fun t ↦ discreteScore (forwardMarginalGeneral Q T p₀ t)) sTil t₀ T) := by
  let p := forwardMarginalGeneral Q T p₀; let s := fun t ↦ discreteScore (p t)
  let φ := adjointBackwardSolIcc Q sTil t₀ T ψ
  obtain ⟨hp_prob, hp_m, hQ_m, hs_m⟩ := fwdGen_meas_setup ht₀ ht₀T hQ_int hp₀
  have hterm_eq : (∫ t in t₀..T, ∑ x : Ω, ∑ y ∈ Finset.univ.erase x,
      p t x * (φ t y - φ t x) * Q t y x * (s t x y - sTil t x y)) =
      ∫ t in t₀..T, ∑ x : Ω, ∑ y ∈ Finset.univ.erase x,
        (Real.sqrt (p t y * Q t y x) * (φ t y - φ t x)) *
          (Real.sqrt (p t x * Q t y x * s t x y) * (1 - sTil t x y / s t x y)) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp
      (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left ht₀)
        (ae_score_marginal_cancel_general (ht₀.trans ht₀T) hQ_gen hQ_int hp₀))] with t hct ht
    have ht_Icc : t ∈ Icc t₀ T := Ioc_subset_Icc_self (uIoc_of_le ht₀T ▸ ht)
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y hy ↦ ?_
    have hxy := (Finset.ne_of_mem_erase hy).symm; simp only [s, discreteScore_apply]
    exact se_term_pointwise_eq ((hp_prob t ht_Icc).nonneg x) ((hp_prob t ht_Icc).nonneg y)
      ((hQ_gen t ⟨ht₀.trans ht_Icc.1, ht_Icc.2⟩).offDiag hxy.symm)
      (by simpa only [discreteScore_apply] using hct ht_Icc x y hxy)
      (fun hw ↦ by simpa only [discreteScore_apply] using hsTil_bdd t ht_Icc x y hxy hw)
  have hcs := abs_integral_adjoint_weighted_le ht₀ ht₀T hQ_int hint_rev
    (w₁ := fun t x y ↦ p t y * Q t y x) (w₂ := fun t x y ↦ p t x * Q t y x * s t x y)
    (v := fun t x y ↦ 1 - sTil t x y / s t x y) (fun x y _ ↦ (hp_m y).mul (hQ_m x y))
    (fun t ht x y hxy ↦
      ⟨mul_nonneg ((hp_prob t ht).nonneg y) ((hQ_gen t ⟨ht₀.trans ht.1, ht.2⟩).offDiag hxy.symm),
        (mul_le_mul_of_nonneg_right ((hp_prob t ht).le_one y)
          ((hQ_gen t ⟨ht₀.trans ht.1, ht.2⟩).offDiag hxy.symm)).trans_eq (one_mul _)⟩)
    (fun t ht x y hxy ↦ by
      dsimp only [s]; rw [discreteScore_apply]
      exact mul_nonneg (mul_nonneg ((hp_prob t ht).nonneg x)
        ((hQ_gen t ⟨ht₀.trans ht.1, ht.2⟩).offDiag hxy.symm))
        (div_nonneg ((hp_prob t ht).nonneg y) ((hp_prob t ht).nonneg x)))
    (fun x y _ ↦ ((hp_m x).mul (hQ_m x y)).mul (hs_m x y))
    (fun x y _ ↦ (aestronglyMeasurable_const (b := (1 : ℝ))).sub ((hsTil_meas x y).div₀ (hs_m x y)))
    ((intervalIntegrable_wrsmIcc_general ht₀ ht₀T hQ_gen hQ_int hp_prob hp_m hsTil_meas
      hsTil_bdd).congr fun t _ ↦ Finset.sum_congr rfl fun x _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring) ψ
  have hsw : (∫ t in t₀..T, ∑ x : Ω, ∑ y ∈ Finset.univ.erase x, p t y * Q t y x) =
      ∫ t in t₀..T, ∑ y : Ω, ∑ x ∈ Finset.univ.erase y, Q t y x * p t y :=
    intervalIntegral.integral_congr fun _ _ ↦ by
      rw [sum_offDiag_swap]; exact Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hb_eq : (∫ t in t₀..T, ∑ x : Ω, ∑ y ∈ Finset.univ.erase x,
      (p t x * Q t y x * s t x y) * (1 - sTil t x y / s t x y) ^ 2) =
      wrsmLossIcc Q p s sTil t₀ T := by
    rw [wrsmLossIcc_def]; exact intervalIntegral.integral_congr fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsw, hb_eq] at hcs
  exact (hterm_eq ▸ hcs).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (wrsmLossIcc_le_two_seLossIcc_add_cubic_general ht₀ ht₀T hQ_gen hQ_int hp_prob hp_m
      hsTil_meas hsTil_bdd)) (by positivity))

/-- General-rate score-entropy error bound on `[0, T]`. -/
theorem abs_integral_error_le_se_general {Q : ℝ → Matrix Ω Ω ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hQ_gen : ∀ t ∈ Icc 0 T, (Q t).IsMarkovGenerator) (hQ_int : IsIntegrableRateMatrix Q T)
    {p₀ : Ω → ℝ} (hp₀ : ProbabilityTheory.IsProbDist p₀) {sTil : ℝ → Ω → Ω → ℝ}
    (hsTil_meas : ∀ x y, AEStronglyMeasurable (fun t ↦ sTil t x y) (volume.restrict (Icc 0 T)))
    (hint_rev : ∀ x y, x ≠ y → IntegrableOn (fun t ↦ approxRevGen Q sTil t x y) (Icc 0 T))
    (hsTil_bdd : ∀ t ∈ Icc 0 T, ∀ x y : Ω, x ≠ y →
      0 < forwardMarginalGeneral Q T p₀ t x * Q t y x →
      sTil t x y ∈ Icc (discreteScore (forwardMarginalGeneral Q T p₀ t) x y / 2)
        (3 * discreteScore (forwardMarginalGeneral Q T p₀ t) x y / 2)) (ψ : Ω → ℝ) :
    |∫ t in (0 : ℝ)..T, ∑ x : Ω, ∑ y ∈ Finset.univ.erase x, forwardMarginalGeneral Q T p₀ t x *
        (adjointBackwardSol Q sTil T ψ t y - adjointBackwardSol Q sTil T ψ t x) * Q t y x *
        (discreteScore (forwardMarginalGeneral Q T p₀ t) x y - sTil t x y)| ≤
      2 * ‖ψ‖ * Real.sqrt (∫ t in (0 : ℝ)..T, ∑ y : Ω, ∑ x ∈ Finset.univ.erase y,
          Q t y x * forwardMarginalGeneral Q T p₀ t y) *
        Real.sqrt (2 * seLoss Q (forwardMarginalGeneral Q T p₀)
            (fun t ↦ discreteScore (forwardMarginalGeneral Q T p₀ t)) sTil T +
          (4 / 3 : ℝ) * cubicRemainderLossGeneral Q (forwardMarginalGeneral Q T p₀)
            (fun t ↦ discreteScore (forwardMarginalGeneral Q T p₀ t)) sTil T) := by
  simpa only [adjointBackwardSol_def, seLossIcc_zero, cubicRemainderLossGeneral_def] using
    abs_integral_error_le_se_general_Icc le_rfl hT hQ_gen hQ_int hp₀ hsTil_meas hint_rev
      hsTil_bdd ψ

/-- Exit-rate score-entropy error bound on `[t₀, T]`. -/
theorem abs_integral_error_le_exitRate_se_Icc {Q : ℝ → Matrix Ω Ω ℝ} {t₀ T : ℝ} (ht₀ : 0 ≤ t₀)
    (ht₀T : t₀ ≤ T) (hQ_gen : ∀ t ∈ Icc 0 T, (Q t).IsMarkovGenerator)
    (hQ_int : IsIntegrableRateMatrix Q T) {p₀ : Ω → ℝ} (hp₀ : ProbabilityTheory.IsProbDist p₀)
    {sTil : ℝ → Ω → Ω → ℝ}
    (hsTil_meas : ∀ x y, AEStronglyMeasurable (fun t ↦ sTil t x y) (volume.restrict (Icc t₀ T)))
    (hint_rev : ∀ x y, x ≠ y → IntegrableOn (fun t ↦ approxRevGen Q sTil t x y) (Icc t₀ T))
    (hsTil_bdd : ∀ t ∈ Icc t₀ T, ∀ x y : Ω, x ≠ y →
      0 < forwardMarginalGeneral Q T p₀ t x * Q t y x →
      sTil t x y ∈ Icc (discreteScore (forwardMarginalGeneral Q T p₀ t) x y / 2)
        (3 * discreteScore (forwardMarginalGeneral Q T p₀ t) x y / 2)) (ψ : Ω → ℝ) :
    |∫ t in t₀..T, ∑ x : Ω, ∑ y ∈ Finset.univ.erase x, forwardMarginalGeneral Q T p₀ t x *
        (adjointBackwardSolIcc Q sTil t₀ T ψ t y - adjointBackwardSolIcc Q sTil t₀ T ψ t x) *
        Q t y x * (discreteScore (forwardMarginalGeneral Q T p₀ t) x y - sTil t x y)| ≤
      2 * ‖ψ‖ * Real.sqrt (∫ t in t₀..T, ∑ x : Ω,
          forwardMarginalGeneral Q T p₀ t x * exitRate (Q t) x) *
        Real.sqrt (2 * seLossIcc Q (forwardMarginalGeneral Q T p₀)
            (fun t ↦ discreteScore (forwardMarginalGeneral Q T p₀ t)) sTil t₀ T +
          (4 / 3 : ℝ) * cubicRemainderLossGeneralIcc Q (forwardMarginalGeneral Q T p₀)
            (fun t ↦ discreteScore (forwardMarginalGeneral Q T p₀ t)) sTil t₀ T) := by
  rw [← intervalIntegral.integral_congr fun t _ ↦ Finset.sum_congr rfl fun y _ ↦
    (by rw [exitRate_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _ :
      ∑ x ∈ Finset.univ.erase y, Q t y x * forwardMarginalGeneral Q T p₀ t y =
        forwardMarginalGeneral Q T p₀ t y * exitRate (Q t) y)]
  exact abs_integral_error_le_se_general_Icc ht₀ ht₀T hQ_gen hQ_int hp₀ hsTil_meas hint_rev
    hsTil_bdd ψ

/-- Exit-rate score-entropy error bound on `[0, T]`. -/
theorem abs_integral_error_le_exitRate_se {Q : ℝ → Matrix Ω Ω ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hQ_gen : ∀ t ∈ Icc 0 T, (Q t).IsMarkovGenerator) (hQ_int : IsIntegrableRateMatrix Q T)
    {p₀ : Ω → ℝ} (hp₀ : ProbabilityTheory.IsProbDist p₀) {sTil : ℝ → Ω → Ω → ℝ}
    (hsTil_meas : ∀ x y, AEStronglyMeasurable (fun t ↦ sTil t x y) (volume.restrict (Icc 0 T)))
    (hint_rev : ∀ x y, x ≠ y → IntegrableOn (fun t ↦ approxRevGen Q sTil t x y) (Icc 0 T))
    (hsTil_bdd : ∀ t ∈ Icc 0 T, ∀ x y : Ω, x ≠ y →
      0 < forwardMarginalGeneral Q T p₀ t x * Q t y x →
      sTil t x y ∈ Icc (discreteScore (forwardMarginalGeneral Q T p₀ t) x y / 2)
        (3 * discreteScore (forwardMarginalGeneral Q T p₀ t) x y / 2)) (ψ : Ω → ℝ) :
    |∫ t in (0 : ℝ)..T, ∑ x : Ω, ∑ y ∈ Finset.univ.erase x, forwardMarginalGeneral Q T p₀ t x *
        (adjointBackwardSol Q sTil T ψ t y - adjointBackwardSol Q sTil T ψ t x) * Q t y x *
        (discreteScore (forwardMarginalGeneral Q T p₀ t) x y - sTil t x y)| ≤
      2 * ‖ψ‖ * Real.sqrt (∫ t in (0 : ℝ)..T, ∑ x : Ω,
          forwardMarginalGeneral Q T p₀ t x * exitRate (Q t) x) *
        Real.sqrt (2 * seLoss Q (forwardMarginalGeneral Q T p₀)
            (fun t ↦ discreteScore (forwardMarginalGeneral Q T p₀ t)) sTil T +
          (4 / 3 : ℝ) * cubicRemainderLossGeneral Q (forwardMarginalGeneral Q T p₀)
            (fun t ↦ discreteScore (forwardMarginalGeneral Q T p₀ t)) sTil T) := by
  simpa only [adjointBackwardSol_def, seLossIcc_zero, cubicRemainderLossGeneral_def] using
    abs_integral_error_le_exitRate_se_Icc le_rfl hT hQ_gen hQ_int hp₀ hsTil_meas hint_rev
      hsTil_bdd ψ

/-- Subinterval monotonicity of the integrated expected exit rate on `[t₀, T] ⊆ [0, T]`. -/
theorem integral_exitRate_Icc_le {Q : ℝ → Matrix Ω Ω ℝ} {t₀ T : ℝ} (ht₀ : 0 ≤ t₀) (ht₀T : t₀ ≤ T)
    (hQ_gen : ∀ t ∈ Icc 0 T, (Q t).IsMarkovGenerator) (hQ_int : IsIntegrableRateMatrix Q T)
    {p : ℝ → Ω → ℝ} (hp : ∀ t ∈ Icc 0 T, ProbabilityTheory.IsProbDist (p t))
    (hp_meas : ∀ x, AEStronglyMeasurable (fun t ↦ p t x) (volume.restrict (Icc 0 T))) :
    ∫ t in t₀..T, ∑ x : Ω, p t x * exitRate (Q t) x ≤
      ∫ t in (0 : ℝ)..T, ∑ x : Ω, p t x * exitRate (Q t) x := by
  refine integral_Icc_le_zero_T ht₀ ht₀T ?_ fun t ht ↦ Finset.sum_nonneg fun x _ ↦
    mul_nonneg ((hp t ⟨ht.1, ht.2.trans ht₀T⟩).nonneg x) (by
      rw [exitRate_def]
      exact Finset.sum_nonneg fun y hy ↦
        (hQ_gen t ⟨ht.1, ht.2.trans ht₀T⟩).offDiag (Finset.ne_of_mem_erase hy).symm)
  rw [show (fun t ↦ ∑ x : Ω, p t x * exitRate (Q t) x) =
      fun t ↦ ∑ x : Ω, ∑ y ∈ Finset.univ.erase x, p t y * Q t y x from funext fun t ↦ by
    rw [sum_offDiag_swap]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [exitRate_def,
      Finset.mul_sum]]
  exact intervalIntegrable_general_sum (C := 1) le_rfl (ht₀.trans ht₀T) hQ_int
    (fun x y _ ↦ (hp_meas y).mul
      (((isIntegrableRateMatrix_iff Q T).mp hQ_int y x).aestronglyMeasurable))
    fun t ht x y hxy ↦ ⟨mul_nonneg ((hp t ht).nonneg y) ((hQ_gen t ht).offDiag hxy.symm),
      mul_le_mul_of_nonneg_right ((hp t ht).le_one y) ((hQ_gen t ht).offDiag hxy.symm)⟩

/-- General-rate WSM error bound on `[t₀, T]`. -/
theorem abs_integral_error_le_wsm_general_Icc {Q : ℝ → Matrix Ω Ω ℝ} {t₀ T : ℝ} (ht₀ : 0 ≤ t₀)
    (ht₀T : t₀ ≤ T) (hQ_gen : ∀ t ∈ Icc 0 T, (Q t).IsMarkovGenerator)
    (hQ_int : IsIntegrableRateMatrix Q T) {p₀ : Ω → ℝ} (hp₀ : ProbabilityTheory.IsProbDist p₀)
    {sTil : ℝ → Ω → Ω → ℝ}
    (hsTil_meas : ∀ x y, AEStronglyMeasurable (fun t ↦ sTil t x y) (volume.restrict (Icc t₀ T)))
    (hint_rev : ∀ x y, x ≠ y → IntegrableOn (fun t ↦ approxRevGen Q sTil t x y) (Icc t₀ T))
    (hwsm_int : IntervalIntegrable (fun t ↦ (1 / 2 : ℝ) * ∑ x : Ω,
      forwardMarginalGeneral Q T p₀ t x * ∑ y ∈ Finset.univ.erase x,
        Q t y x * (discreteScore (forwardMarginalGeneral Q T p₀ t) x y - sTil t x y) ^ 2)
      volume t₀ T) (ψ : Ω → ℝ) :
    |∫ t in t₀..T, ∑ x : Ω, ∑ y ∈ Finset.univ.erase x, forwardMarginalGeneral Q T p₀ t x *
        (adjointBackwardSolIcc Q sTil t₀ T ψ t y - adjointBackwardSolIcc Q sTil t₀ T ψ t x) *
        Q t y x * (discreteScore (forwardMarginalGeneral Q T p₀ t) x y - sTil t x y)| ≤
      2 * ‖ψ‖ * Real.sqrt (∫ t in t₀..T, ∑ x : Ω, ∑ y ∈ Finset.univ.erase x,
          forwardMarginalGeneral Q T p₀ t x * Q t y x) * Real.sqrt 2 *
        Real.sqrt (wsmLossIcc Q (forwardMarginalGeneral Q T p₀)
          (fun t ↦ discreteScore (forwardMarginalGeneral Q T p₀ t)) sTil t₀ T) := by
  let p := forwardMarginalGeneral Q T p₀; let s := fun t ↦ discreteScore (p t)
  let φ := adjointBackwardSolIcc Q sTil t₀ T ψ
  obtain ⟨hp_prob, hp_m, hQ_m, hs_m⟩ := fwdGen_meas_setup ht₀ ht₀T hQ_int hp₀
  have hnw (t : ℝ) (ht : t ∈ Icc t₀ T) (x y : Ω) (hxy : x ≠ y) : 0 ≤ p t x * Q t y x :=
    mul_nonneg ((hp_prob t ht).nonneg x) ((hQ_gen t ⟨ht₀.trans ht.1, ht.2⟩).offDiag hxy.symm)
  have hsum_eq (t : ℝ) : (∑ x : Ω, ∑ y ∈ Finset.univ.erase x,
      (p t x * Q t y x) * (s t x y - sTil t x y) ^ 2) =
      2 * ((1 / 2 : ℝ) * ∑ x : Ω, p t x * ∑ y ∈ Finset.univ.erase x,
        Q t y x * (s t x y - sTil t x y) ^ 2) := by
    rw [show (∑ x : Ω, ∑ y ∈ Finset.univ.erase x, (p t x * Q t y x) * (s t x y - sTil t x y) ^ 2) =
      ∑ x : Ω, p t x * ∑ y ∈ Finset.univ.erase x, Q t y x * (s t x y - sTil t x y) ^ 2 from
      Finset.sum_congr rfl fun _ _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]; ring
  have hterm_eq : (∫ t in t₀..T, ∑ x : Ω, ∑ y ∈ Finset.univ.erase x,
      p t x * (φ t y - φ t x) * Q t y x * (s t x y - sTil t x y)) =
      ∫ t in t₀..T, ∑ x : Ω, ∑ y ∈ Finset.univ.erase x,
        (Real.sqrt (p t x * Q t y x) * (φ t y - φ t x)) *
          (Real.sqrt (p t x * Q t y x) * (s t x y - sTil t x y)) :=
    intervalIntegral.integral_congr fun t ht ↦ Finset.sum_congr rfl fun x _ ↦
      Finset.sum_congr rfl fun y hy ↦ by
        have hm := Real.mul_self_sqrt (hnw t (uIcc_of_le ht₀T ▸ ht) x y
          (Finset.ne_of_mem_erase hy).symm)
        calc p t x * (φ t y - φ t x) * Q t y x * (s t x y - sTil t x y)
            = (Real.sqrt (p t x * Q t y x) * Real.sqrt (p t x * Q t y x)) * (φ t y - φ t x) *
                (s t x y - sTil t x y) := by rw [hm]; ring
          _ = _ := by ring
  have hcs := abs_integral_adjoint_weighted_le ht₀ ht₀T hQ_int hint_rev
    (w₁ := fun t x y ↦ p t x * Q t y x) (w₂ := fun t x y ↦ p t x * Q t y x)
    (v := fun t x y ↦ s t x y - sTil t x y) (fun x y _ ↦ (hp_m x).mul (hQ_m x y))
    (fun t ht x y hxy ↦ ⟨hnw t ht x y hxy,
      (mul_le_mul_of_nonneg_right ((hp_prob t ht).le_one x)
        ((hQ_gen t ⟨ht₀.trans ht.1, ht.2⟩).offDiag hxy.symm)).trans_eq (one_mul _)⟩)
    hnw (fun x y _ ↦ (hp_m x).mul (hQ_m x y)) (fun x y _ ↦ (hs_m x y).sub (hsTil_meas x y))
    ((hwsm_int.const_mul 2).congr fun t _ ↦ (hsum_eq t).symm) ψ
  have hb_eq : (∫ t in t₀..T, ∑ x : Ω, ∑ y ∈ Finset.univ.erase x,
      (p t x * Q t y x) * (s t x y - sTil t x y) ^ 2) = 2 * wsmLossIcc Q p s sTil t₀ T := by
    rw [wsmLossIcc_def, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ ↦ hsum_eq t
  rw [hb_eq, Real.sqrt_mul zero_le_two] at hcs
  exact (hterm_eq ▸ hcs).trans_eq (by ring)

/-- General-rate WSM error bound on `[0, T]`. -/
theorem abs_integral_error_le_wsm_general {Q : ℝ → Matrix Ω Ω ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hQ_gen : ∀ t ∈ Icc 0 T, (Q t).IsMarkovGenerator) (hQ_int : IsIntegrableRateMatrix Q T)
    {p₀ : Ω → ℝ} (hp₀ : ProbabilityTheory.IsProbDist p₀) {sTil : ℝ → Ω → Ω → ℝ}
    (hsTil_meas : ∀ x y, AEStronglyMeasurable (fun t ↦ sTil t x y) (volume.restrict (Icc 0 T)))
    (hint_rev : ∀ x y, x ≠ y → IntegrableOn (fun t ↦ approxRevGen Q sTil t x y) (Icc 0 T))
    (hwsm_int : IntervalIntegrable (fun t ↦ (1 / 2 : ℝ) * ∑ x : Ω,
      forwardMarginalGeneral Q T p₀ t x * ∑ y ∈ Finset.univ.erase x,
        Q t y x * (discreteScore (forwardMarginalGeneral Q T p₀ t) x y - sTil t x y) ^ 2)
      volume 0 T) (ψ : Ω → ℝ) :
    |∫ t in (0 : ℝ)..T, ∑ x : Ω, ∑ y ∈ Finset.univ.erase x, forwardMarginalGeneral Q T p₀ t x *
        (adjointBackwardSol Q sTil T ψ t y - adjointBackwardSol Q sTil T ψ t x) * Q t y x *
        (discreteScore (forwardMarginalGeneral Q T p₀ t) x y - sTil t x y)| ≤
      2 * ‖ψ‖ * Real.sqrt (∫ t in (0 : ℝ)..T, ∑ x : Ω, ∑ y ∈ Finset.univ.erase x,
          forwardMarginalGeneral Q T p₀ t x * Q t y x) * Real.sqrt 2 *
        Real.sqrt (wsmLoss Q (forwardMarginalGeneral Q T p₀)
          (fun t ↦ discreteScore (forwardMarginalGeneral Q T p₀ t)) sTil T) := by
  simpa only [adjointBackwardSol_def, wsmLossIcc_zero] using
    abs_integral_error_le_wsm_general_Icc le_rfl hT hQ_gen hQ_int hp₀ hsTil_meas hint_rev
      hwsm_int ψ

/-- Entrance-rate WSM error bound on `[t₀, T]`. -/
theorem abs_integral_error_le_entranceRate_wsm_Icc {Q : ℝ → Matrix Ω Ω ℝ} {t₀ T : ℝ}
    (ht₀ : 0 ≤ t₀) (ht₀T : t₀ ≤ T) (hQ_gen : ∀ t ∈ Icc 0 T, (Q t).IsMarkovGenerator)
    (hQ_int : IsIntegrableRateMatrix Q T) {p₀ : Ω → ℝ} (hp₀ : ProbabilityTheory.IsProbDist p₀)
    {sTil : ℝ → Ω → Ω → ℝ}
    (hsTil_meas : ∀ x y, AEStronglyMeasurable (fun t ↦ sTil t x y) (volume.restrict (Icc t₀ T)))
    (hint_rev : ∀ x y, x ≠ y → IntegrableOn (fun t ↦ approxRevGen Q sTil t x y) (Icc t₀ T))
    (hwsm_int : IntervalIntegrable (fun t ↦ (1 / 2 : ℝ) * ∑ x : Ω,
      forwardMarginalGeneral Q T p₀ t x * ∑ y ∈ Finset.univ.erase x,
        Q t y x * (discreteScore (forwardMarginalGeneral Q T p₀ t) x y - sTil t x y) ^ 2)
      volume t₀ T) (ψ : Ω → ℝ) :
    |∫ t in t₀..T, ∑ x : Ω, ∑ y ∈ Finset.univ.erase x, forwardMarginalGeneral Q T p₀ t x *
        (adjointBackwardSolIcc Q sTil t₀ T ψ t y - adjointBackwardSolIcc Q sTil t₀ T ψ t x) *
        Q t y x * (discreteScore (forwardMarginalGeneral Q T p₀ t) x y - sTil t x y)| ≤
      2 * ‖ψ‖ * Real.sqrt (∫ t in t₀..T, ∑ x : Ω,
          forwardMarginalGeneral Q T p₀ t x * entranceRate (Q t) x) * Real.sqrt 2 *
        Real.sqrt (wsmLossIcc Q (forwardMarginalGeneral Q T p₀)
          (fun t ↦ discreteScore (forwardMarginalGeneral Q T p₀ t)) sTil t₀ T) := by
  rw [← intervalIntegral.integral_congr fun t _ ↦ Finset.sum_congr rfl fun x _ ↦
    (by rw [entranceRate_def, Finset.mul_sum] :
      ∑ y ∈ Finset.univ.erase x, forwardMarginalGeneral Q T p₀ t x * Q t y x =
        forwardMarginalGeneral Q T p₀ t x * entranceRate (Q t) x)]
  exact abs_integral_error_le_wsm_general_Icc ht₀ ht₀T hQ_gen hQ_int hp₀ hsTil_meas hint_rev
    hwsm_int ψ

/-- Entrance-rate WSM error bound on `[0, T]`. -/
theorem abs_integral_error_le_entranceRate_wsm {Q : ℝ → Matrix Ω Ω ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hQ_gen : ∀ t ∈ Icc 0 T, (Q t).IsMarkovGenerator) (hQ_int : IsIntegrableRateMatrix Q T)
    {p₀ : Ω → ℝ} (hp₀ : ProbabilityTheory.IsProbDist p₀) {sTil : ℝ → Ω → Ω → ℝ}
    (hsTil_meas : ∀ x y, AEStronglyMeasurable (fun t ↦ sTil t x y) (volume.restrict (Icc 0 T)))
    (hint_rev : ∀ x y, x ≠ y → IntegrableOn (fun t ↦ approxRevGen Q sTil t x y) (Icc 0 T))
    (hwsm_int : IntervalIntegrable (fun t ↦ (1 / 2 : ℝ) * ∑ x : Ω,
      forwardMarginalGeneral Q T p₀ t x * ∑ y ∈ Finset.univ.erase x,
        Q t y x * (discreteScore (forwardMarginalGeneral Q T p₀ t) x y - sTil t x y) ^ 2)
      volume 0 T) (ψ : Ω → ℝ) :
    |∫ t in (0 : ℝ)..T, ∑ x : Ω, ∑ y ∈ Finset.univ.erase x, forwardMarginalGeneral Q T p₀ t x *
        (adjointBackwardSol Q sTil T ψ t y - adjointBackwardSol Q sTil T ψ t x) * Q t y x *
        (discreteScore (forwardMarginalGeneral Q T p₀ t) x y - sTil t x y)| ≤
      2 * ‖ψ‖ * Real.sqrt (∫ t in (0 : ℝ)..T, ∑ x : Ω,
          forwardMarginalGeneral Q T p₀ t x * entranceRate (Q t) x) * Real.sqrt 2 *
        Real.sqrt (wsmLoss Q (forwardMarginalGeneral Q T p₀)
          (fun t ↦ discreteScore (forwardMarginalGeneral Q T p₀ t)) sTil T) := by
  simpa only [adjointBackwardSol_def, wsmLossIcc_zero] using
    abs_integral_error_le_entranceRate_wsm_Icc le_rfl hT hQ_gen hQ_int hp₀ hsTil_meas hint_rev
      hwsm_int ψ

/-- Subinterval monotonicity of the integrated expected entrance rate on `[t₀, T] ⊆ [0, T]`. -/
theorem integral_entranceRate_Icc_le {Q : ℝ → Matrix Ω Ω ℝ} {t₀ T : ℝ} (ht₀ : 0 ≤ t₀)
    (ht₀T : t₀ ≤ T) (hQ_gen : ∀ t ∈ Icc 0 T, (Q t).IsMarkovGenerator)
    (hQ_int : IsIntegrableRateMatrix Q T) {p : ℝ → Ω → ℝ}
    (hp : ∀ t ∈ Icc 0 T, ProbabilityTheory.IsProbDist (p t))
    (hp_meas : ∀ x, AEStronglyMeasurable (fun t ↦ p t x) (volume.restrict (Icc 0 T))) :
    ∫ t in t₀..T, ∑ x : Ω, p t x * entranceRate (Q t) x ≤
      ∫ t in (0 : ℝ)..T, ∑ x : Ω, p t x * entranceRate (Q t) x := by
  refine integral_Icc_le_zero_T ht₀ ht₀T ?_ fun t ht ↦ Finset.sum_nonneg fun x _ ↦
    mul_nonneg ((hp t ⟨ht.1, ht.2.trans ht₀T⟩).nonneg x) (by
      rw [entranceRate_def]
      exact Finset.sum_nonneg fun y hy ↦
        (hQ_gen t ⟨ht.1, ht.2.trans ht₀T⟩).offDiag (Finset.ne_of_mem_erase hy))
  rw [show (fun t ↦ ∑ x : Ω, p t x * entranceRate (Q t) x) =
      fun t ↦ ∑ x : Ω, ∑ y ∈ Finset.univ.erase x, p t x * Q t y x from funext fun _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by rw [entranceRate_def, Finset.mul_sum]]
  exact intervalIntegrable_general_sum (C := 1) le_rfl (ht₀.trans ht₀T) hQ_int
    (fun x y _ ↦ (hp_meas x).mul
      (((isIntegrableRateMatrix_iff Q T).mp hQ_int y x).aestronglyMeasurable))
    fun t ht x y hxy ↦ ⟨mul_nonneg ((hp t ht).nonneg x) ((hQ_gen t ht).offDiag hxy.symm),
      mul_le_mul_of_nonneg_right ((hp t ht).le_one x) ((hQ_gen t ht).offDiag hxy.symm)⟩

end GeneralErrorBounds

end Papers.arxiv_2605_17232
