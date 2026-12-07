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

public import PaperLib.Probability.MarkovChain.FiniteMixing
public import Papers.arxiv_2605_17232.ForwardProcess

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Reparam
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Reverse-Time Kolmogorov Dynamics, Adjoint KBE Contraction, and Duality Identity

Exact and approximate reverse-time continuous-time Markov chain (CTMC) marginals, the marginal
error ODE, the Kolmogorov backward equation (KBE) adjoint propagator, sup-norm and oscillation
contractions, and the adjoint duality decomposition for `arXiv:2605.17232v5` under standard Lean
axioms.

## Main definitions

* `Papers.arxiv_2605_17232.approxRevGen`, `Papers.arxiv_2605_17232.approxReverseMarginalIcc`,
  `Papers.arxiv_2605_17232.approxReverseMarginal`, `Papers.arxiv_2605_17232.errorMarginal`,
  `Papers.arxiv_2605_17232.adjointBackwardSolIcc`,
  `Papers.arxiv_2605_17232.adjointBackwardSol`.

## Main results

* `Papers.arxiv_2605_17232.sum_mul_revRateMatrix_eq_neg_sum`,
  `Papers.arxiv_2605_17232.ae_hasDerivAt_reverse_forwardMarginal_masked`,
  `Papers.arxiv_2605_17232.ae_hasDerivAt_reverse_forwardMarginal_uniform`.
* `Papers.arxiv_2605_17232.eqOn_adjointBackwardSol_of_ac`,
  `Papers.arxiv_2605_17232.norm_adjointBackwardSol_le`,
  `Papers.arxiv_2605_17232.adjointBackwardSolIcc_mem_Icc`.
* `Papers.arxiv_2605_17232.expectation_sub_approxReverseMarginalIcc_eq`,
  `Papers.arxiv_2605_17232.expectation_sub_approxReverseMarginal_masked`,
  `Papers.arxiv_2605_17232.expectation_sub_approxReverseMarginal_uniform`,
  `Papers.arxiv_2605_17232.abs_termI_le_two_mul_norm_mul_tvDistVec`.

## References

* `main.tex` (`arXiv:2605.17232v5`): `Eq. (4)` (`main.tex:196`), `Eq. (43)` (`main.tex:905`).
-/

public section

namespace Papers.arxiv_2605_17232

open scoped BigOperators Matrix
open MeasureTheory Set

/-! ### 1. Exact reverse-time Kolmogorov equation -/

section ExactReverse

/-- Algebraic transpose cancellation for a Markov generator `Q`: under score-marginal cancellation
`p x * s(x)_y * Q y x = p y * Q y x` for `x ≠ y`, `(Q^←)ᵀ p = -Qᵀ p`. -/
theorem sum_mul_revRateMatrix_eq_neg_sum {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {Q : Matrix Ω Ω ℝ} (hQ : Q.IsMarkovGenerator) {p : Ω → ℝ}
    (hcancel : ∀ x y : Ω, x ≠ y → p x * discreteScore p x y * Q y x = p y * Q y x) (x : Ω) :
    ∑ y : Ω, p y * revRateMatrix Q (discreteScore p) y x = -∑ y : Ω, p y * Q y x := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x),
    ← Finset.sum_erase_add Finset.univ (fun y ↦ p y * Q y x) (Finset.mem_univ x)]
  have hqx : ∑ y ∈ Finset.univ.erase x, Q x y = -Q x x := by
    linarith [Finset.sum_erase_add Finset.univ (fun y ↦ Q x y) (Finset.mem_univ x), hQ.row_sum x]
  have hoff : ∑ y ∈ Finset.univ.erase x, p y * revRateMatrix Q (discreteScore p) y x =
      -p x * Q x x := by
    have hcongr : ∑ y ∈ Finset.univ.erase x, p y * revRateMatrix Q (discreteScore p) y x =
        ∑ y ∈ Finset.univ.erase x, p x * Q x y := Finset.sum_congr rfl fun y hy ↦ by
      have hyx := Finset.ne_of_mem_erase hy
      rw [revRateMatrix_of_ne Q (discreteScore p) hyx, ← mul_assoc, hcancel y x hyx]
    rw [hcongr, ← Finset.mul_sum, hqx, mul_neg, neg_mul]
  have hdiag : p x * revRateMatrix Q (discreteScore p) x x =
      -∑ y ∈ Finset.univ.erase x, p y * Q y x := by
    rw [revRateMatrix_diag, mul_neg, Finset.mul_sum]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun y hy ↦ by
      rw [← mul_assoc, hcancel x y (Finset.ne_of_mem_erase hy).symm])
  rw [hoff, hdiag]; ring

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Almost-everywhere reverse-time Kolmogorov equation on `[0, T]` under score cancellation. -/
theorem ae_hasDerivAt_reverse_forwardMarginal {Q₀ : Matrix S S ℝ} (hQ₀ : Q₀.IsMarkovGenerator)
    (d : ℕ) {β : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (hnn : ∀ t ∈ Icc 0 T, 0 ≤ β t)
    (hint : IntervalIntegrable β volume 0 T) (p₀ : (Fin d → S) → ℝ)
    (hcancel : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ x y : Fin d → S, x ≠ y →
      forwardMarginal Q₀ d β T p₀ t x * discreteScore (forwardMarginal Q₀ d β T p₀ t) x y *
        scaledProdGen Q₀ d β t y x = forwardMarginal Q₀ d β T p₀ t y * scaledProdGen Q₀ d β t y x)
    (x : Fin d → S) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt (fun r ↦ forwardMarginal Q₀ d β T p₀ r x)
      (-∑ y : Fin d → S, forwardMarginal Q₀ d β T p₀ t y *
        revRateMatrix (scaledProdGen Q₀ d β t)
          (discreteScore (forwardMarginal Q₀ d β T p₀ t)) y x) t := by
  have hprod := isMarkovGenerator_productTokGenerator hQ₀ d
  filter_upwards [ae_hasDerivAt_forwardMarginal hQ₀ d hT hnn hint p₀ x,
    ae_restrict_mem measurableSet_Icc, hcancel] with t hdt ht hct
  have hgen : (scaledProdGen Q₀ d β t).IsMarkovGenerator := by
    rw [scaledProdGen_def]; exact hprod.smul (hnn t ht)
  refine hdt.congr_deriv ?_
  rw [sum_mul_revRateMatrix_eq_neg_sum hgen hct x, neg_neg]; simp only [scaledProdGen_apply]

/-- Exact reverse-time Kolmogorov equation on `[0, T]` for masked diffusion. -/
theorem ae_hasDerivAt_reverse_forwardMarginal_masked (m : S) (d : ℕ) {β : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hnn : ∀ t ∈ Icc 0 T, 0 ≤ β t) (hint : IntervalIntegrable β volume 0 T)
    {p₀ : (Fin d → S) → ℝ} (hp₀ : ProbabilityTheory.IsProbDist p₀) (x : Fin d → S) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt (fun r ↦ forwardMarginal (maskedTokGenerator S m) d β T p₀ r x)
        (-∑ y : Fin d → S, forwardMarginal (maskedTokGenerator S m) d β T p₀ t y *
          revRateMatrix (maskedRateMatrix m d β t)
            (discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t)) y x) t := by
  rw [maskedRateMatrix_def]
  refine ae_hasDerivAt_reverse_forwardMarginal (isMarkovGenerator_maskedTokGenerator m) d
    hT hnn hint p₀ ?_ x
  rw [← maskedRateMatrix_def]; exact ae_score_marginal_cancel_masked m d hT hnn hint hp₀

/-- Exact reverse-time Kolmogorov equation on `[0, T]` for uniform diffusion. -/
theorem ae_hasDerivAt_reverse_forwardMarginal_uniform [Nonempty S] (d : ℕ) {β : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hnn : ∀ t ∈ Icc 0 T, 0 ≤ β t) (hint : IntervalIntegrable β volume 0 T)
    {p₀ : (Fin d → S) → ℝ} (hp₀ : ProbabilityTheory.IsProbDist p₀) (x : Fin d → S) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt (fun r ↦ forwardMarginal (uniformTokGenerator S) d β T p₀ r x)
        (-∑ y : Fin d → S, forwardMarginal (uniformTokGenerator S) d β T p₀ t y *
          revRateMatrix (uniformRateMatrix S d β t)
            (discreteScore (forwardMarginal (uniformTokGenerator S) d β T p₀ t)) y x) t := by
  rw [uniformRateMatrix_def]
  refine ae_hasDerivAt_reverse_forwardMarginal isMarkovGenerator_uniformTokGenerator d
    hT hnn hint p₀ ?_ x
  rw [← uniformRateMatrix_def]; exact ae_score_marginal_cancel_uniform d hT hnn hint hp₀

end ExactReverse

/-! ### 2. Approximate reverse process on `[t₀, T]` and `[0, T]` -/

section ApproxReverse

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- Approximate reverse CTMC rate matrix `\tilde{Q}_t^←`. -/
def approxRevGen (Q : ℝ → Matrix Ω Ω ℝ) (sTil : ℝ → Ω → Ω → ℝ) (t : ℝ) : Matrix Ω Ω ℝ :=
  revRateMatrix (Q t) (sTil t)
theorem approxRevGen_def (Q : ℝ → Matrix Ω Ω ℝ) (sTil : ℝ → Ω → Ω → ℝ) :
    approxRevGen Q sTil = fun t ↦ revRateMatrix (Q t) (sTil t) := by rfl
@[simp, grind =]
theorem approxRevGen_of_ne (Q : ℝ → Matrix Ω Ω ℝ) (sTil : ℝ → Ω → Ω → ℝ) (t : ℝ) {x y : Ω}
    (hxy : x ≠ y) : approxRevGen Q sTil t x y = sTil t x y * Q t y x := by
  exact revRateMatrix_of_ne (Q t) (sTil t) hxy
@[simp, grind =]
theorem approxRevGen_diag (Q : ℝ → Matrix Ω Ω ℝ) (sTil : ℝ → Ω → Ω → ℝ) (t : ℝ) (x : Ω) :
    approxRevGen Q sTil t x x = -∑ y ∈ Finset.univ.erase x, sTil t x y * Q t y x := by
  exact revRateMatrix_diag (Q t) (sTil t) x
/-- Every row of `approxRevGen Q sTil t` sums to `0`. -/
theorem sum_approxRevGen_row (Q : ℝ → Matrix Ω Ω ℝ) (sTil : ℝ → Ω → Ω → ℝ) (t : ℝ) (x : Ω) :
    ∑ y : Ω, approxRevGen Q sTil t x y = 0 := by exact sum_revRateMatrix_row (Q t) (sTil t) x
/-- `approxRevGen Q sTil t` is a Markov generator when off-diagonal `Q t`, `sTil t` are `≥ 0`. -/
theorem isMarkovGenerator_approxRevGen {Q : ℝ → Matrix Ω Ω ℝ} {sTil : ℝ → Ω → Ω → ℝ} {t : ℝ}
    (hQ : ∀ x y, x ≠ y → 0 ≤ Q t y x) (hsTil : ∀ x y, x ≠ y → 0 ≤ sTil t x y) :
    (approxRevGen Q sTil t).IsMarkovGenerator := by exact isMarkovGenerator_revRateMatrix hQ hsTil

/-- Approximate reverse marginal `\tilde{p}_t` on `[t₀, T]`. -/
noncomputable def approxReverseMarginalIcc (Q : ℝ → Matrix Ω Ω ℝ) (sTil : ℝ → Ω → Ω → ℝ)
    (t₀ T : ℝ) (pBase : Ω → ℝ) (t : ℝ) (x : Ω) : ℝ :=
  Matrix.markovFlow (fun r ↦ regularizeGeneratorIcc (approxRevGen Q sTil) t₀ T (T - r))
    (WithLp.toLp 2 pBase) (T - t) x
theorem approxReverseMarginalIcc_def (Q : ℝ → Matrix Ω Ω ℝ) (sTil : ℝ → Ω → Ω → ℝ)
    (t₀ T : ℝ) (pBase : Ω → ℝ) (t : ℝ) :
    approxReverseMarginalIcc Q sTil t₀ T pBase t = fun x ↦
      Matrix.markovFlow (fun r ↦ regularizeGeneratorIcc (approxRevGen Q sTil) t₀ T (T - r))
        (WithLp.toLp 2 pBase) (T - t) x := by rfl
theorem approxReverseMarginalIcc_apply (Q : ℝ → Matrix Ω Ω ℝ) (sTil : ℝ → Ω → Ω → ℝ)
    (t₀ T : ℝ) (pBase : Ω → ℝ) (t : ℝ) (x : Ω) :
    approxReverseMarginalIcc Q sTil t₀ T pBase t x =
      Matrix.markovFlow (fun r ↦ regularizeGeneratorIcc (approxRevGen Q sTil) t₀ T (T - r))
        (WithLp.toLp 2 pBase) (T - t) x := by rfl
@[simp, grind =]
theorem approxReverseMarginalIcc_terminal (Q : ℝ → Matrix Ω Ω ℝ) (sTil : ℝ → Ω → Ω → ℝ)
    (t₀ T : ℝ) (pBase : Ω → ℝ) : approxReverseMarginalIcc Q sTil t₀ T pBase T = pBase := by
  ext x; rw [approxReverseMarginalIcc_apply, sub_self, Matrix.markovFlow_zero, PiLp.toLp_apply]

/-- Approximate reverse marginal `\tilde{p}_t` on `[0, T]`. -/
noncomputable def approxReverseMarginal (Q : ℝ → Matrix Ω Ω ℝ) (sTil : ℝ → Ω → Ω → ℝ) (T : ℝ)
    (pBase : Ω → ℝ) (t : ℝ) (x : Ω) : ℝ := approxReverseMarginalIcc Q sTil 0 T pBase t x
theorem approxReverseMarginal_def (Q : ℝ → Matrix Ω Ω ℝ) (sTil : ℝ → Ω → Ω → ℝ) (T : ℝ)
    (pBase : Ω → ℝ) :
    approxReverseMarginal Q sTil T pBase = approxReverseMarginalIcc Q sTil 0 T pBase := by rfl
theorem approxReverseMarginal_apply (Q : ℝ → Matrix Ω Ω ℝ) (sTil : ℝ → Ω → Ω → ℝ) (T : ℝ)
    (pBase : Ω → ℝ) (t : ℝ) (x : Ω) :
    approxReverseMarginal Q sTil T pBase t x =
      approxReverseMarginalIcc Q sTil 0 T pBase t x := by rfl
@[simp, grind =]
theorem approxReverseMarginal_terminal (Q : ℝ → Matrix Ω Ω ℝ) (sTil : ℝ → Ω → Ω → ℝ) (T : ℝ)
    (pBase : Ω → ℝ) : approxReverseMarginal Q sTil T pBase T = pBase := by
  exact approxReverseMarginalIcc_terminal Q sTil 0 T pBase

private lemma ae_sub_left_Icc {t₀ T : ℝ} {P : ℝ → Prop}
    (h : ∀ᵐ r ∂volume.restrict (Icc 0 (T - t₀)), P r) :
    ∀ᵐ t ∂volume.restrict (Icc t₀ T), P (T - t) := by
  have hmp := Measure.measurePreserving_sub_left volume T
  have hpull : ∀ᵐ t ∂volume, T - t ∈ Icc 0 (T - t₀) → P (T - t) :=
    hmp.quasiMeasurePreserving.tendsto_ae ((ae_restrict_iff' measurableSet_Icc).mp h)
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hpull] with t ht hm
  exact ht ⟨sub_nonneg.mpr hm.2, sub_le_sub_left hm.1 T⟩

private lemma mapsTo_neg_add_Icc {t₀ T : ℝ} (ht₀T : t₀ ≤ T) :
    MapsTo (fun t : ℝ ↦ (-1 : ℝ) * t + T) (uIcc t₀ T) (uIcc 0 (T - t₀)) := by
  rw [uIcc_of_le ht₀T, uIcc_of_le (sub_nonneg.mpr ht₀T)]
  exact fun _ ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- `approxReverseMarginalIcc` preserves probability distributions for all `t ≤ T`. -/
theorem isProbDist_approxReverseMarginalIcc {Q : ℝ → Matrix Ω Ω ℝ} {sTil : ℝ → Ω → Ω → ℝ}
    {t₀ T : ℝ} {pBase : Ω → ℝ} (hpBase : ProbabilityTheory.IsProbDist pBase)
    (hint : ∀ x y, x ≠ y → IntegrableOn (fun u ↦ approxRevGen Q sTil u x y) (Icc t₀ T))
    {t : ℝ} (ht : t ≤ T) :
    ProbabilityTheory.IsProbDist (approxReverseMarginalIcc Q sTil t₀ T pBase t) := by
  rw [ProbabilityTheory.isProbDist_iff, approxReverseMarginalIcc_def]
  exact Matrix.markovFlow_mem_simplex (isLocallyIntegrableGenerator_rev_regularizeGeneratorIcc
    hint) ⟨fun x ↦ hpBase.nonneg x, by simpa using hpBase.sum_eq_one⟩ (sub_nonneg.mpr ht)

/-- `approxReverseMarginal` preserves probability distributions for all `t ≤ T`. -/
theorem isProbDist_approxReverseMarginal {Q : ℝ → Matrix Ω Ω ℝ} {sTil : ℝ → Ω → Ω → ℝ}
    {T : ℝ} {pBase : Ω → ℝ} (hpBase : ProbabilityTheory.IsProbDist pBase)
    (hint : ∀ x y, x ≠ y → IntegrableOn (fun u ↦ approxRevGen Q sTil u x y) (Icc 0 T))
    {t : ℝ} (ht : t ≤ T) :
    ProbabilityTheory.IsProbDist (approxReverseMarginal Q sTil T pBase t) := by
  exact isProbDist_approxReverseMarginalIcc hpBase hint ht

/-- Coordinatewise absolute continuity of `approxReverseMarginalIcc` on `[t₀, T]`. -/
theorem absolutelyContinuousOnInterval_approxReverseMarginalIcc {Q : ℝ → Matrix Ω Ω ℝ}
    {sTil : ℝ → Ω → Ω → ℝ} {t₀ T : ℝ} (ht₀T : t₀ ≤ T)
    (hint : ∀ x y, x ≠ y → IntegrableOn (fun u ↦ approxRevGen Q sTil u x y) (Icc t₀ T))
    (pBase : Ω → ℝ) (x : Ω) :
    AbsolutelyContinuousOnInterval
      (fun t ↦ approxReverseMarginalIcc Q sTil t₀ T pBase t x) t₀ T := by
  have hac := Matrix.absolutelyContinuousOnInterval_markovFlow
    (isLocallyIntegrableGenerator_rev_regularizeGeneratorIcc hint)
    (WithLp.toLp 2 pBase) (sub_nonneg.mpr ht₀T)
  have hlip : LipschitzWith 1 (fun v : EuclideanSpace ℝ Ω ↦ v x) :=
    LipschitzWith.of_dist_le_mul fun u v ↦ by
      simpa [Real.dist_eq, dist_eq_norm] using PiLp.norm_apply_le (u - v) x
  refine ((hlip.comp_absolutelyContinuousOnInterval hac).comp_affine (-1) T
    (mapsTo_neg_add_Icc ht₀T)).congr fun t _ ↦ ?_
  simp only [Function.comp_apply, approxReverseMarginalIcc_apply]; ring_nf

/-- Coordinatewise absolute continuity of `approxReverseMarginal` on `[0, T]`. -/
theorem absolutelyContinuousOnInterval_approxReverseMarginal {Q : ℝ → Matrix Ω Ω ℝ}
    {sTil : ℝ → Ω → Ω → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hint : ∀ x y, x ≠ y → IntegrableOn (fun u ↦ approxRevGen Q sTil u x y) (Icc 0 T))
    (pBase : Ω → ℝ) (x : Ω) :
    AbsolutelyContinuousOnInterval (fun t ↦ approxReverseMarginal Q sTil T pBase t x) 0 T := by
  exact absolutelyContinuousOnInterval_approxReverseMarginalIcc hT hint pBase x

/-- Almost-everywhere approximate reverse Kolmogorov equation on `[t₀, T]`. -/
theorem ae_hasDerivAt_approxReverseMarginalIcc {Q : ℝ → Matrix Ω Ω ℝ} {sTil : ℝ → Ω → Ω → ℝ}
    {t₀ T : ℝ} (ht₀T : t₀ ≤ T) (hQ : ∀ t ∈ Icc t₀ T, ∀ x y, x ≠ y → 0 ≤ Q t y x)
    (hsTil : ∀ t ∈ Icc t₀ T, ∀ x y, x ≠ y → 0 ≤ sTil t x y)
    (hint : ∀ x y, x ≠ y → IntegrableOn (fun u ↦ approxRevGen Q sTil u x y) (Icc t₀ T))
    (pBase : Ω → ℝ) (x : Ω) :
    ∀ᵐ t ∂volume.restrict (Icc t₀ T),
      HasDerivAt (fun r ↦ approxReverseMarginalIcc Q sTil t₀ T pBase r x)
        (-∑ y : Ω, approxReverseMarginalIcc Q sTil t₀ T pBase t y *
          approxRevGen Q sTil t y x) t := by
  have hgen := isLocallyIntegrableGenerator_rev_regularizeGeneratorIcc hint
  have hreg_ae := regularizeGeneratorIcc_ae_eq
    (fun t ht ↦ isMarkovGenerator_approxRevGen (hQ t ht) (hsTil t ht)) hint
  filter_upwards [ae_sub_left_Icc
      (Matrix.ae_hasDerivAt_markovFlow hgen (WithLp.toLp 2 pBase) (sub_nonneg.mpr ht₀T)),
    ae_restrict_mem measurableSet_Icc, hreg_ae] with t hdt ht hreg
  have hproj : HasDerivAt
      (fun u ↦ Matrix.markovFlow
        (fun r ↦ regularizeGeneratorIcc (approxRevGen Q sTil) t₀ T (T - r))
        (WithLp.toLp 2 pBase) u x)
      ((∑ j ∈ Finset.univ.erase x, approxReverseMarginalIcc Q sTil t₀ T pBase t j *
          regularizeGeneratorIcc (approxRevGen Q sTil) t₀ T (T - (T - t)) j x) -
        approxReverseMarginalIcc Q sTil t₀ T pBase t x * ∑ j ∈ Finset.univ.erase x,
          regularizeGeneratorIcc (approxRevGen Q sTil) t₀ T (T - (T - t)) x j) (T - t) :=
    (EuclideanSpace.proj (𝕜 := ℝ) x).hasFDerivAt.comp_hasDerivAt (T - t) hdt
  have hsub : HasDerivAt (fun r : ℝ ↦ T - r) (-1) t :=
    ((hasDerivAt_const t T).sub (hasDerivAt_id t)).congr_deriv (by ring)
  have hqx : ∑ j ∈ Finset.univ.erase x, approxRevGen Q sTil t x j =
      -approxRevGen Q sTil t x x := by
    linarith [Finset.sum_erase_add Finset.univ (fun j ↦ approxRevGen Q sTil t x j)
      (Finset.mem_univ x), sum_approxRevGen_row Q sTil t x]
  refine (hproj.scomp t hsub).congr_deriv ?_
  rw [sub_sub_cancel, hreg, smul_eq_mul, neg_one_mul, hqx, mul_neg, sub_neg_eq_add,
    Finset.sum_erase_add Finset.univ _ (Finset.mem_univ x)]

/-- Almost-everywhere approximate reverse Kolmogorov equation on `[0, T]`. -/
theorem ae_hasDerivAt_approxReverseMarginal {Q : ℝ → Matrix Ω Ω ℝ} {sTil : ℝ → Ω → Ω → ℝ}
    {T : ℝ} (hT : 0 ≤ T) (hQ : ∀ t ∈ Icc 0 T, ∀ x y, x ≠ y → 0 ≤ Q t y x)
    (hsTil : ∀ t ∈ Icc 0 T, ∀ x y, x ≠ y → 0 ≤ sTil t x y)
    (hint : ∀ x y, x ≠ y → IntegrableOn (fun u ↦ approxRevGen Q sTil u x y) (Icc 0 T))
    (pBase : Ω → ℝ) (x : Ω) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt (fun r ↦ approxReverseMarginal Q sTil T pBase r x)
      (-∑ y : Ω, approxReverseMarginal Q sTil T pBase t y * approxRevGen Q sTil t y x) t := by
  exact ae_hasDerivAt_approxReverseMarginalIcc hT hQ hsTil hint pBase x

end ApproxReverse

/-! ### 3. Error equation and adjoint Kolmogorov backward equation -/

section ErrorAndAdjointKBE

open scoped Matrix.Norms.Operator

/-- Marginal error `\lambda_t(x) = p_t(x) - \tilde{p}_t(x)`. -/
def errorMarginal {Ω : Type*} (p pTil : ℝ → Ω → ℝ) (t : ℝ) (x : Ω) : ℝ := p t x - pTil t x
theorem errorMarginal_def {Ω : Type*} (p pTil : ℝ → Ω → ℝ) :
    errorMarginal p pTil = fun t x ↦ p t x - pTil t x := by rfl
@[simp, grind =]
theorem errorMarginal_apply {Ω : Type*} (p pTil : ℝ → Ω → ℝ) (t : ℝ) (x : Ω) :
    errorMarginal p pTil t x = p t x - pTil t x := by rfl

private lemma ae_hasDerivAt_errorMarginal_of_cancel {S : Type*} [Fintype S] [DecidableEq S]
    {Q₀ : Matrix S S ℝ} (hQ₀ : Q₀.IsMarkovGenerator) (d : ℕ) {β : ℝ → ℝ} {t₀ T : ℝ}
    (ht₀ : 0 ≤ t₀) (ht₀T : t₀ ≤ T) (hnn : ∀ t ∈ Icc 0 T, 0 ≤ β t)
    (hint_β : IntervalIntegrable β volume 0 T) (p₀ pBase : (Fin d → S) → ℝ)
    {sTil : ℝ → (Fin d → S) → (Fin d → S) → ℝ}
    (hsTil : ∀ t ∈ Icc t₀ T, ∀ x y, x ≠ y → 0 ≤ sTil t x y)
    (hint_rev : ∀ x y, x ≠ y →
      IntegrableOn (fun t ↦ approxRevGen (scaledProdGen Q₀ d β) sTil t x y) (Icc t₀ T))
    (hcancel : ∀ᵐ t ∂volume.restrict (Icc t₀ T), ∀ x y : Fin d → S, x ≠ y →
      forwardMarginal Q₀ d β T p₀ t x * discreteScore (forwardMarginal Q₀ d β T p₀ t) x y *
        scaledProdGen Q₀ d β t y x = forwardMarginal Q₀ d β T p₀ t y * scaledProdGen Q₀ d β t y x)
    (x : Fin d → S) :
    ∀ᵐ t ∂volume.restrict (Icc t₀ T), HasDerivAt
      (fun r ↦ errorMarginal (forwardMarginal Q₀ d β T p₀)
        (approxReverseMarginalIcc (scaledProdGen Q₀ d β) sTil t₀ T pBase) r x)
      ((∑ y : Fin d → S, forwardMarginal Q₀ d β T p₀ t y *
          (-revRateMatrix (scaledProdGen Q₀ d β t)
              (discreteScore (forwardMarginal Q₀ d β T p₀ t)) y x +
            approxRevGen (scaledProdGen Q₀ d β) sTil t y x)) -
        ∑ y : Fin d → S, errorMarginal (forwardMarginal Q₀ d β T p₀)
          (approxReverseMarginalIcc (scaledProdGen Q₀ d β) sTil t₀ T pBase) t y *
          approxRevGen (scaledProdGen Q₀ d β) sTil t y x) t := by
  have hT : 0 ≤ T := ht₀.trans ht₀T
  have hprod := isMarkovGenerator_productTokGenerator hQ₀ d
  have hQ_nn : ∀ t ∈ Icc t₀ T, ∀ u v : Fin d → S, u ≠ v → 0 ≤ scaledProdGen Q₀ d β t v u :=
    fun t ht _ _ huv ↦ by
      rw [scaledProdGen_apply]; exact mul_nonneg (hnn t ⟨ht₀.trans ht.1, ht.2⟩)
        (hprod.offDiag huv.symm)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left ht₀)
      (ae_hasDerivAt_forwardMarginal hQ₀ d hT hnn hint_β p₀ x),
    ae_hasDerivAt_approxReverseMarginalIcc ht₀T hQ_nn hsTil hint_rev pBase x,
    ae_restrict_mem measurableSet_Icc, hcancel] with t hdf hdapprox ht hct
  have hgen : (scaledProdGen Q₀ d β t).IsMarkovGenerator := by
    rw [scaledProdGen_def]; exact hprod.smul (hnn t ⟨ht₀.trans ht.1, ht.2⟩)
  have hdf' : HasDerivAt (fun r ↦ forwardMarginal Q₀ d β T p₀ r x)
      (-∑ y : Fin d → S, forwardMarginal Q₀ d β T p₀ t y *
        revRateMatrix (scaledProdGen Q₀ d β t)
          (discreteScore (forwardMarginal Q₀ d β T p₀ t)) y x) t := by
    refine hdf.congr_deriv ?_
    rw [sum_mul_revRateMatrix_eq_neg_sum hgen hct x, neg_neg]; simp only [scaledProdGen_apply]
  refine (hdf'.sub hdapprox).congr_deriv ?_
  rw [sub_neg_eq_add, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun y _ ↦ by rw [errorMarginal_apply]; ring

/-- Marginal error ODE a.e. on `[0, T]` under masked diffusion. -/
theorem ae_hasDerivAt_errorMarginal_masked {S : Type*} [Fintype S] [DecidableEq S]
    (m : S) (d : ℕ) {β : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (hnn : ∀ t ∈ Icc 0 T, 0 ≤ β t)
    (hint_β : IntervalIntegrable β volume 0 T) {p₀ : (Fin d → S) → ℝ}
    (hp₀ : ProbabilityTheory.IsProbDist p₀) (pBase : (Fin d → S) → ℝ)
    {sTil : ℝ → (Fin d → S) → (Fin d → S) → ℝ}
    (hsTil : ∀ t ∈ Icc 0 T, ∀ x y, x ≠ y → 0 ≤ sTil t x y)
    (hint_rev : ∀ x y, x ≠ y →
      IntegrableOn (fun t ↦ approxRevGen (maskedRateMatrix m d β) sTil t x y) (Icc 0 T))
    (x : Fin d → S) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt
      (fun r ↦ errorMarginal (forwardMarginal (maskedTokGenerator S m) d β T p₀)
        (approxReverseMarginal (maskedRateMatrix m d β) sTil T pBase) r x)
      ((∑ y : Fin d → S, forwardMarginal (maskedTokGenerator S m) d β T p₀ t y *
          (-revRateMatrix (maskedRateMatrix m d β t)
              (discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t)) y x +
            approxRevGen (maskedRateMatrix m d β) sTil t y x)) -
        ∑ y : Fin d → S, errorMarginal (forwardMarginal (maskedTokGenerator S m) d β T p₀)
          (approxReverseMarginal (maskedRateMatrix m d β) sTil T pBase) t y *
          approxRevGen (maskedRateMatrix m d β) sTil t y x) t := by
  rw [approxReverseMarginal_def, maskedRateMatrix_def]
  refine ae_hasDerivAt_errorMarginal_of_cancel (isMarkovGenerator_maskedTokGenerator m) d
    le_rfl hT hnn hint_β p₀ pBase hsTil (by rwa [← maskedRateMatrix_def]) ?_ x
  rw [← maskedRateMatrix_def]; exact ae_score_marginal_cancel_masked m d hT hnn hint_β hp₀

/-- Marginal error ODE a.e. on `[0, T]` under uniform diffusion. -/
theorem ae_hasDerivAt_errorMarginal_uniform {S : Type*} [Fintype S] [DecidableEq S]
    [Nonempty S] (d : ℕ) {β : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (hnn : ∀ t ∈ Icc 0 T, 0 ≤ β t)
    (hint_β : IntervalIntegrable β volume 0 T) {p₀ : (Fin d → S) → ℝ}
    (hp₀ : ProbabilityTheory.IsProbDist p₀) (pBase : (Fin d → S) → ℝ)
    {sTil : ℝ → (Fin d → S) → (Fin d → S) → ℝ}
    (hsTil : ∀ t ∈ Icc 0 T, ∀ x y, x ≠ y → 0 ≤ sTil t x y)
    (hint_rev : ∀ x y, x ≠ y →
      IntegrableOn (fun t ↦ approxRevGen (uniformRateMatrix S d β) sTil t x y) (Icc 0 T))
    (x : Fin d → S) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt
      (fun r ↦ errorMarginal (forwardMarginal (uniformTokGenerator S) d β T p₀)
        (approxReverseMarginal (uniformRateMatrix S d β) sTil T pBase) r x)
      ((∑ y : Fin d → S, forwardMarginal (uniformTokGenerator S) d β T p₀ t y *
          (-revRateMatrix (uniformRateMatrix S d β t)
              (discreteScore (forwardMarginal (uniformTokGenerator S) d β T p₀ t)) y x +
            approxRevGen (uniformRateMatrix S d β) sTil t y x)) -
        ∑ y : Fin d → S, errorMarginal (forwardMarginal (uniformTokGenerator S) d β T p₀)
          (approxReverseMarginal (uniformRateMatrix S d β) sTil T pBase) t y *
          approxRevGen (uniformRateMatrix S d β) sTil t y x) t := by
  rw [approxReverseMarginal_def, uniformRateMatrix_def]
  refine ae_hasDerivAt_errorMarginal_of_cancel isMarkovGenerator_uniformTokGenerator d
    le_rfl hT hnn hint_β p₀ pBase hsTil (by rwa [← uniformRateMatrix_def]) ?_ x
  rw [← uniformRateMatrix_def]; exact ae_score_marginal_cancel_uniform d hT hnn hint_β hp₀

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- Adjoint evolution `\phi_t` on `[t₀, T]` solving `Eq. (13)` (`main.tex:256`) from
`\phi_{t₀} = \psi`. -/
noncomputable def adjointBackwardSolIcc (Q : ℝ → Matrix Ω Ω ℝ) (sTil : ℝ → Ω → Ω → ℝ)
    (t₀ T : ℝ) (ψ : Ω → ℝ) (t : ℝ) : Ω → ℝ :=
  Matrix.markovEvolution (fun r ↦ regularizeGeneratorIcc (approxRevGen Q sTil) t₀ T (T - r))
    (T - t) (T - t₀) *ᵥ ψ
theorem adjointBackwardSolIcc_def (Q : ℝ → Matrix Ω Ω ℝ) (sTil : ℝ → Ω → Ω → ℝ)
    (t₀ T : ℝ) (ψ : Ω → ℝ) (t : ℝ) :
    adjointBackwardSolIcc Q sTil t₀ T ψ t =
      Matrix.markovEvolution (fun r ↦ regularizeGeneratorIcc (approxRevGen Q sTil) t₀ T (T - r))
        (T - t) (T - t₀) *ᵥ ψ := by rfl
theorem adjointBackwardSolIcc_apply (Q : ℝ → Matrix Ω Ω ℝ) (sTil : ℝ → Ω → Ω → ℝ)
    (t₀ T : ℝ) (ψ : Ω → ℝ) (t : ℝ) (x : Ω) :
    adjointBackwardSolIcc Q sTil t₀ T ψ t x =
      (Matrix.markovEvolution (fun r ↦ regularizeGeneratorIcc (approxRevGen Q sTil) t₀ T (T - r))
        (T - t) (T - t₀) *ᵥ ψ) x := by rfl
@[simp, grind =]
theorem adjointBackwardSolIcc_initial (Q : ℝ → Matrix Ω Ω ℝ) (sTil : ℝ → Ω → Ω → ℝ)
    (t₀ T : ℝ) (ψ : Ω → ℝ) : adjointBackwardSolIcc Q sTil t₀ T ψ t₀ = ψ := by
  rw [adjointBackwardSolIcc_def, Matrix.markovEvolution_self, Matrix.one_mulVec]

/-- Adjoint evolution `\phi_t` on `[0, T]` solving `Eq. (13)` (`main.tex:256`) with
`\phi_0 = \psi`. -/
noncomputable def adjointBackwardSol (Q : ℝ → Matrix Ω Ω ℝ) (sTil : ℝ → Ω → Ω → ℝ) (T : ℝ)
    (ψ : Ω → ℝ) (t : ℝ) : Ω → ℝ := adjointBackwardSolIcc Q sTil 0 T ψ t
theorem adjointBackwardSol_def (Q : ℝ → Matrix Ω Ω ℝ) (sTil : ℝ → Ω → Ω → ℝ) (T : ℝ)
    (ψ : Ω → ℝ) : adjointBackwardSol Q sTil T ψ = adjointBackwardSolIcc Q sTil 0 T ψ := by rfl
theorem adjointBackwardSol_apply (Q : ℝ → Matrix Ω Ω ℝ) (sTil : ℝ → Ω → Ω → ℝ) (T : ℝ)
    (ψ : Ω → ℝ) (t : ℝ) (x : Ω) :
    adjointBackwardSol Q sTil T ψ t x = adjointBackwardSolIcc Q sTil 0 T ψ t x := by rfl
@[simp, grind =]
theorem adjointBackwardSol_zero (Q : ℝ → Matrix Ω Ω ℝ) (sTil : ℝ → Ω → Ω → ℝ) (T : ℝ)
    (ψ : Ω → ℝ) : adjointBackwardSol Q sTil T ψ 0 = ψ := by
  exact adjointBackwardSolIcc_initial Q sTil 0 T ψ

private lemma absolutelyContinuousOnInterval_of_dist_le {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {f : ℝ → X} {g : ℝ → Y} {a b : ℝ}
    (hg : AbsolutelyContinuousOnInterval g a b)
    (hle : ∀ x ∈ uIcc a b, ∀ y ∈ uIcc a b, dist (f x) (f y) ≤ dist (g x) (g y)) :
    AbsolutelyContinuousOnInterval f a b := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  filter_upwards [Metric.tendsto_nhds.mp hg ε hε,
    Filter.mem_inf_of_right (Filter.mem_principal_self _)] with E hg_lt hdisj
  have hsum_le := Finset.sum_le_sum fun i hi ↦ hle _ (hdisj.1 i hi).1 _ (hdisj.1 i hi).2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ dist_nonneg)] at hg_lt ⊢
  exact hsum_le.trans_lt hg_lt

private lemma absolutelyContinuousOnInterval_finset_sum {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} {a b : ℝ} (hf : ∀ i ∈ s, AbsolutelyContinuousOnInterval (f i) a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ ∑ i ∈ s, f i t) a b := by
  classical
  induction s using Finset.cons_induction with
  | empty =>
      simpa using (LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
  | cons i s' hi ih =>
      exact ((hf i (Finset.mem_cons_self i s')).add
        (ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj))).congr fun t _ ↦ by
          change f i t + ∑ j ∈ s', f j t = _; rw [Finset.sum_cons hi]

omit [DecidableEq Ω] in
private lemma stochastic_entry_le_one {P : Matrix Ω Ω ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (u v : Ω) : P u v ≤ 1 :=
  (Finset.single_le_sum (fun z _ ↦ hP.1 u z) (Finset.mem_univ v)).trans_eq (hP.2 u)

private lemma absolutelyContinuousOnInterval_markovEvolution_left_entry {a : ℝ → Matrix Ω Ω ℝ}
    (ha : Matrix.IsLocallyIntegrableGenerator a) {S : ℝ} (hS : 0 ≤ S) (i j : Ω) :
    AbsolutelyContinuousOnInterval (fun r ↦ Matrix.markovEvolution a r S i j) 0 S := by
  let H : ℝ → ℝ := fun r ↦ ((Fintype.card Ω : ℝ) ^ 2) * ∫ u in (0 : ℝ)..r, (a u).totalOffDiagRate
  have hrate_int : IntervalIntegrable (fun u ↦ (a u).totalOffDiagRate) volume 0 S :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hS).mpr (ha.integrableOn_totalOffDiagRate hS)
  have hH_ac : AbsolutelyContinuousOnInterval H 0 S :=
    (hrate_int.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc).comp_of_contDiffAt
      (φ := fun z : ℝ ↦ (Fintype.card Ω : ℝ) ^ 2 * z)
      fun _ _ ↦ (contDiff_const.mul contDiff_id).contDiffAt
  have hstep {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Icc 0 S) (hr₂ : r₂ ∈ Icc 0 S) (hle : r₁ ≤ r₂) :
      dist (Matrix.markovEvolution a r₁ S i j) (Matrix.markovEvolution a r₂ S i j) ≤
        dist (H r₁) (H r₂) := by
    have hdiff : Matrix.markovEvolution a r₁ S i j - Matrix.markovEvolution a r₂ S i j =
        ∑ k : Ω, (Matrix.markovEvolution a r₁ r₂ i k - (1 : Matrix Ω Ω ℝ) i k) *
          Matrix.markovEvolution a r₂ S k j := by
      rw [← Matrix.markovEvolution_comp ha hr₁.1 hle hr₂.2, Matrix.mul_apply]
      conv_lhs => rhs; rw [← Matrix.one_mul (Matrix.markovEvolution a r₂ S), Matrix.mul_apply]
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ (sub_mul _ _ _).symm
    have hst₂ := Matrix.isStochasticMatrix_markovEvolution ha hr₂.1 hr₂.2
    have hrate_sub := hrate_int.mono_set
      (by rw [uIcc_of_le hle, uIcc_of_le hS]; exact Icc_subset_Icc hr₁.1 hr₂.2)
    have hentry (k : Ω) : |Matrix.markovEvolution a r₁ r₂ i k - (1 : Matrix Ω Ω ℝ) i k| ≤
        (Fintype.card Ω : ℝ) * ∫ u in r₁..r₂, (a u).totalOffDiagRate := by
      rw [Matrix.markovEvolution_apply_eq_one_add_integral ha hr₁.1 hle i k, add_sub_cancel_left,
        ← Real.norm_eq_abs]
      have hbound : ∀ u ∈ Ioc r₁ r₂, ‖(Matrix.markovEvolution a r₁ u * a u) i k‖ ≤
          (Fintype.card Ω : ℝ) * (a u).totalOffDiagRate := fun u hu ↦ by
        rw [Matrix.mul_apply, Real.norm_eq_abs]
        have hst_u := Matrix.isStochasticMatrix_markovEvolution ha hr₁.1 hu.1.le
        have hgen_u := ha.isMarkovGenerator (hr₁.1.trans hu.1.le)
        have hle_m (m : Ω) : |Matrix.markovEvolution a r₁ u i m * a u m k| ≤
            (a u).totalOffDiagRate := by
          rw [abs_mul, abs_of_nonneg (hst_u.1 i m)]
          exact (mul_le_mul (stochastic_entry_le_one hst_u i m)
            (Matrix.abs_apply_le_totalOffDiagRate hgen_u m k) (abs_nonneg _) zero_le_one).trans
            (one_mul _).le
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum fun m _ ↦ hle_m m).trans_eq
            (by simp [Finset.sum_const, nsmul_eq_mul]))
      exact (intervalIntegral.norm_integral_le_of_norm_le hle (Filter.Eventually.of_forall hbound)
        (hrate_sub.const_mul _)).trans_eq (intervalIntegral.integral_const_mul _ _)
    have hint_nn : 0 ≤ ∫ u in r₁..r₂, (a u).totalOffDiagRate :=
      intervalIntegral.integral_nonneg hle fun u hu ↦
        Matrix.totalOffDiagRate_nonneg (ha.isMarkovGenerator (hr₁.1.trans hu.1)).isMetzler
    have hsub1 : uIcc 0 r₁ ⊆ uIcc 0 S := by
      rw [uIcc_of_le hr₁.1, uIcc_of_le hS]; exact Icc_subset_Icc_right (hle.trans hr₂.2)
    have hH_sub : H r₂ - H r₁ = ((Fintype.card Ω : ℝ) ^ 2) *
        ∫ u in r₁..r₂, (a u).totalOffDiagRate := by
      dsimp only [H]; rw [← mul_sub]; congr 1
      linarith [intervalIntegral.integral_add_adjacent_intervals (hrate_int.mono_set hsub1)
        hrate_sub]
    rw [Real.dist_eq, hdiff, dist_comm (H r₁), Real.dist_eq, hH_sub,
      abs_of_nonneg (mul_nonneg (sq_nonneg _) hint_nn)]
    have hle_k (k : Ω) : |(Matrix.markovEvolution a r₁ r₂ i k - (1 : Matrix Ω Ω ℝ) i k) *
        Matrix.markovEvolution a r₂ S k j| ≤
        (Fintype.card Ω : ℝ) * ∫ u in r₁..r₂, (a u).totalOffDiagRate := by
      rw [abs_mul, abs_of_nonneg (hst₂.1 k j)]
      exact (mul_le_mul (hentry k) (stochastic_entry_le_one hst₂ k j) (hst₂.1 k j)
        (mul_nonneg (Nat.cast_nonneg _) hint_nn)).trans (mul_one _).le
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ ↦ hle_k k).trans_eq
      (by simp [sq, Finset.sum_const, nsmul_eq_mul, mul_assoc]))
  refine absolutelyContinuousOnInterval_of_dist_le hH_ac fun x hx y hy ↦ ?_
  rw [uIcc_of_le hS] at hx hy
  rcases le_total x y with hxy | hyx
  · exact hstep hx hy hxy
  · rw [dist_comm (Matrix.markovEvolution a x S i j), dist_comm (H x)]; exact hstep hy hx hyx

/-- Coordinatewise absolute continuity of `adjointBackwardSolIcc` on `[t₀, T]`. -/
theorem absolutelyContinuousOnInterval_adjointBackwardSolIcc {Q : ℝ → Matrix Ω Ω ℝ}
    {sTil : ℝ → Ω → Ω → ℝ} {t₀ T : ℝ} (ht₀T : t₀ ≤ T)
    (hint : ∀ x y, x ≠ y → IntegrableOn (fun u ↦ approxRevGen Q sTil u x y) (Icc t₀ T))
    (ψ : Ω → ℝ) (x : Ω) :
    AbsolutelyContinuousOnInterval (fun t ↦ adjointBackwardSolIcc Q sTil t₀ T ψ t x) t₀ T := by
  have hgen := isLocallyIntegrableGenerator_rev_regularizeGeneratorIcc hint
  refine (absolutelyContinuousOnInterval_finset_sum Finset.univ
    (f := fun y t ↦ Matrix.markovEvolution
      (fun r ↦ regularizeGeneratorIcc (approxRevGen Q sTil) t₀ T (T - r))
      (T - t) (T - t₀) x y * ψ y) fun y _ ↦ ?_).congr fun _ _ ↦ rfl
  have hentry : AbsolutelyContinuousOnInterval
      (fun t ↦ Matrix.markovEvolution
        (fun r ↦ regularizeGeneratorIcc (approxRevGen Q sTil) t₀ T (T - r))
        (T - t) (T - t₀) x y) t₀ T :=
    ((absolutelyContinuousOnInterval_markovEvolution_left_entry hgen
      (sub_nonneg.mpr ht₀T) x y).comp_affine (-1) T (mapsTo_neg_add_Icc ht₀T)).congr fun t _ ↦ by
        have heq : (-1 : ℝ) * t + T = T - t := by ring
        change Matrix.markovEvolution _ ((-1 : ℝ) * t + T) (T - t₀) x y = _; rw [heq]
  exact hentry.mul (LipschitzWith.const (ψ y)).lipschitzOnWith.absolutelyContinuousOnInterval

/-- Coordinatewise absolute continuity of `adjointBackwardSol` on `[0, T]`. -/
theorem absolutelyContinuousOnInterval_adjointBackwardSol {Q : ℝ → Matrix Ω Ω ℝ}
    {sTil : ℝ → Ω → Ω → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hint : ∀ x y, x ≠ y → IntegrableOn (fun u ↦ approxRevGen Q sTil u x y) (Icc 0 T))
    (ψ : Ω → ℝ) (x : Ω) :
    AbsolutelyContinuousOnInterval (fun t ↦ adjointBackwardSol Q sTil T ψ t x) 0 T := by
  exact absolutelyContinuousOnInterval_adjointBackwardSolIcc hT hint ψ x

/-- Almost-everywhere Kolmogorov backward equation for `adjointBackwardSolIcc` on `[t₀, T]`. -/
theorem ae_hasDerivAt_adjointBackwardSolIcc {Q : ℝ → Matrix Ω Ω ℝ} {sTil : ℝ → Ω → Ω → ℝ}
    {t₀ T : ℝ} (ht₀T : t₀ ≤ T) (hQ : ∀ t ∈ Icc t₀ T, ∀ x y, x ≠ y → 0 ≤ Q t y x)
    (hsTil : ∀ t ∈ Icc t₀ T, ∀ x y, x ≠ y → 0 ≤ sTil t x y)
    (hint : ∀ x y, x ≠ y → IntegrableOn (fun u ↦ approxRevGen Q sTil u x y) (Icc t₀ T))
    (ψ : Ω → ℝ) (x : Ω) :
    ∀ᵐ t ∂volume.restrict (Icc t₀ T), HasDerivAt (fun r ↦ adjointBackwardSolIcc Q sTil t₀ T ψ r x)
      ((approxRevGen Q sTil t *ᵥ adjointBackwardSolIcc Q sTil t₀ T ψ t) x) t := by
  have hgen := isLocallyIntegrableGenerator_rev_regularizeGeneratorIcc hint
  have hreg_ae := regularizeGeneratorIcc_ae_eq
    (fun t ht ↦ isMarkovGenerator_approxRevGen (hQ t ht) (hsTil t ht)) hint
  let evalEntry (y : Ω) : Matrix Ω Ω ℝ →L[ℝ] ℝ :=
    { toFun := fun M ↦ M x y, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      cont := continuous_apply_apply x y }
  filter_upwards [ae_sub_left_Icc
      (Matrix.ae_hasDerivAt_markovEvolution_left hgen (sub_nonneg.mpr ht₀T)),
    hreg_ae] with t hdt hreg
  have hsub : HasDerivAt (fun r : ℝ ↦ T - r) (-1) t :=
    ((hasDerivAt_const t T).sub (hasDerivAt_id t)).congr_deriv (by ring)
  have hmat := hdt.scomp t hsub
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun y _ ↦
    ((evalEntry y).hasFDerivAt.comp_hasDerivAt t hmat).mul_const (ψ y)
  refine hsum.congr_deriv ?_
  change ∑ y : Ω, ((-1 : ℝ) * -(regularizeGeneratorIcc (approxRevGen Q sTil) t₀ T (T - (T - t)) *
      Matrix.markovEvolution (fun r ↦ regularizeGeneratorIcc (approxRevGen Q sTil) t₀ T (T - r))
        (T - t) (T - t₀)) x y) * ψ y = _
  simp only [neg_one_mul, neg_neg, sub_sub_cancel, hreg]
  change ((approxRevGen Q sTil t *
      Matrix.markovEvolution (fun r ↦ regularizeGeneratorIcc (approxRevGen Q sTil) t₀ T (T - r))
        (T - t) (T - t₀)) *ᵥ ψ) x = _
  rw [adjointBackwardSolIcc_def, Matrix.mulVec_mulVec]

/-- Almost-everywhere Kolmogorov backward equation for `adjointBackwardSol` on `[0, T]`. -/
theorem ae_hasDerivAt_adjointBackwardSol {Q : ℝ → Matrix Ω Ω ℝ} {sTil : ℝ → Ω → Ω → ℝ}
    {T : ℝ} (hT : 0 ≤ T) (hQ : ∀ t ∈ Icc 0 T, ∀ x y, x ≠ y → 0 ≤ Q t y x)
    (hsTil : ∀ t ∈ Icc 0 T, ∀ x y, x ≠ y → 0 ≤ sTil t x y)
    (hint : ∀ x y, x ≠ y → IntegrableOn (fun u ↦ approxRevGen Q sTil u x y) (Icc 0 T))
    (ψ : Ω → ℝ) (x : Ω) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt (fun r ↦ adjointBackwardSol Q sTil T ψ r x)
      ((approxRevGen Q sTil t *ᵥ adjointBackwardSol Q sTil T ψ t) x) t := by
  exact ae_hasDerivAt_adjointBackwardSolIcc hT hQ hsTil hint ψ x

/-- Uniqueness of coordinatewise AC solutions to `Eq. (13)` (`main.tex:256`) on `[0, T]`. -/
theorem eqOn_adjointBackwardSol_of_ac {Q : ℝ → Matrix Ω Ω ℝ} {sTil : ℝ → Ω → Ω → ℝ}
    {T : ℝ} (hT : 0 ≤ T) (hQ : ∀ t ∈ Icc 0 T, ∀ x y, x ≠ y → 0 ≤ Q t y x)
    (hsTil : ∀ t ∈ Icc 0 T, ∀ x y, x ≠ y → 0 ≤ sTil t x y)
    (hint : ∀ x y, x ≠ y → IntegrableOn (fun u ↦ approxRevGen Q sTil u x y) (Icc 0 T))
    {ψ : Ω → ℝ} {φ : ℝ → Ω → ℝ}
    (hφ_ac : ∀ x, AbsolutelyContinuousOnInterval (fun t ↦ φ t x) 0 T) (hφ0 : φ 0 = ψ)
    (hφ_deriv : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ x,
      HasDerivAt (fun r ↦ φ r x) ((approxRevGen Q sTil t *ᵥ φ t) x) t) :
    EqOn φ (adjointBackwardSol Q sTil T ψ) (Icc 0 T) := by
  let δ : ℝ → Ω → ℝ := fun t ↦ φ t - adjointBackwardSol Q sTil T ψ t
  let k : ℝ → ℝ := fun t ↦ ∑ w : Ω, ∑ z : Ω, |approxRevGen Q sTil t w z|
  have hint_all (w z : Ω) : IntegrableOn (fun t ↦ approxRevGen Q sTil t w z) (Icc 0 T) := by
    by_cases hwz : w = z
    · subst hwz; simp_rw [approxRevGen_diag]
      exact (integrable_finsetSum _ fun y hy ↦ by
        simpa [approxRevGen_of_ne _ _ _ (Finset.ne_of_mem_erase hy).symm] using
          (hint w y (Finset.ne_of_mem_erase hy).symm).integrable).neg
    · exact hint w z hwz
  have hk_int : IntegrableOn k (Icc 0 T) :=
    integrable_finsetSum _ fun w _ ↦ integrable_finsetSum _ fun z _ ↦ (hint_all w z).abs
  have hk_nn : ∀ t, 0 ≤ k t := fun _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hδ_ac (x : Ω) : AbsolutelyContinuousOnInterval (fun t ↦ δ t x) 0 T :=
    (hφ_ac x).sub (absolutelyContinuousOnInterval_adjointBackwardSolIcc hT hint ψ x)
  have hδ_cont : ContinuousOn δ (Icc 0 T) :=
    continuousOn_pi.mpr fun x ↦ by simpa only [uIcc_of_le hT] using (hδ_ac x).continuousOn
  have hδ_deriv : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ x,
      HasDerivAt (fun r ↦ δ r x) ((approxRevGen Q sTil t *ᵥ δ t) x) t := by
    filter_upwards [hφ_deriv,
      ae_all_iff.mpr fun x ↦ ae_hasDerivAt_adjointBackwardSol hT hQ hsTil hint ψ x] with t h1 h2 x
    exact ((h1 x).sub (h2 x)).congr_deriv (by simp [δ, Matrix.mulVec_sub])
  have hku_int : IntegrableOn (fun s ↦ k s * ‖δ s‖) (Icc 0 T) := by
    obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hδ_cont.norm
    refine (hk_int.mul_const (max C 0)).mono'
      (hk_int.aestronglyMeasurable.mul (hδ_cont.norm.aestronglyMeasurable measurableSet_Icc)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [Real.norm_of_nonneg (mul_nonneg (hk_nn s) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_left ((hC (mem_image_of_mem _ hs)).trans (le_max_left _ _))
      (hk_nn s)
  have hle : ∀ t ∈ Icc 0 T, ‖δ t‖ ≤ 0 + ∫ s in (0 : ℝ)..t, k s * ‖δ s‖ := by
    intro t ht; rw [zero_add]
    have hku_iv := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hku_int.mono_set (Icc_subset_Icc_right ht.2))
    refine (pi_norm_le_iff_of_nonneg (intervalIntegral.integral_nonneg ht.1
      fun s _ ↦ mul_nonneg (hk_nn s) (norm_nonneg _))).mpr fun x ↦ ?_
    have hδ_ac_t := (hδ_ac x).mono
      (by rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2)
    have hderiv_t : ∀ᵐ s, s ∈ uIoc 0 t →
        HasDerivAt (fun r ↦ δ r x) ((approxRevGen Q sTil s *ᵥ δ s) x) s := by
      have hsub := ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2) hδ_deriv
      rw [ae_restrict_iff' measurableSet_Icc] at hsub
      filter_upwards [hsub] with s hds hs
      exact hds (Ioc_subset_Icc_self (uIoc_of_le ht.1 ▸ hs)) x
    have hftc := hδ_ac_t.integral_eq_sub_of_ae_hasDerivAt hderiv_t
    have hδ0 : δ 0 x = 0 := by simp [δ, hφ0]
    rw [hδ0, sub_zero] at hftc; rw [← hftc]
    refine intervalIntegral.norm_integral_le_of_norm_le ht.1 (Filter.Eventually.of_forall
      fun s _ ↦ ?_) hku_iv
    rw [Matrix.mulVec, dotProduct, Real.norm_eq_abs]
    have hle_z (z : Ω) : |approxRevGen Q sTil s x z * δ s z| ≤
        |approxRevGen Q sTil s x z| * ‖δ s‖ := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (Real.norm_eq_abs _ ▸ norm_le_pi_norm (δ s) z) (abs_nonneg _)
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (((Finset.sum_le_sum fun z _ ↦ hle_z z).trans_eq (Finset.sum_mul _ _ _).symm).trans
        (mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (f := fun w ↦ ∑ z : Ω, |approxRevGen Q sTil s w z|)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ x))
          (norm_nonneg _)))
  intro t ht
  have hgr := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hδ_cont.norm hk_int
    (Filter.Eventually.of_forall hk_nn) hle t ht
  rw [zero_mul, norm_le_zero_iff] at hgr; exact sub_eq_zero.mp hgr

end ErrorAndAdjointKBE

/-! ### 4. Sup-norm and oscillation contraction for the adjoint equation -/

section AdjointContraction

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- Sup-norm contraction for `adjointBackwardSolIcc` on `[t₀, T]`. -/
theorem norm_adjointBackwardSolIcc_le {Q : ℝ → Matrix Ω Ω ℝ} {sTil : ℝ → Ω → Ω → ℝ} {t₀ T : ℝ}
    (hint : ∀ x y, x ≠ y → IntegrableOn (fun u ↦ approxRevGen Q sTil u x y) (Icc t₀ T))
    (ψ : Ω → ℝ) {t : ℝ} (ht : t ∈ Icc t₀ T) :
    ‖adjointBackwardSolIcc Q sTil t₀ T ψ t‖ ≤ ‖ψ‖ := by
  exact Matrix.norm_mulVec_le_of_isStochasticMatrix
    (Matrix.isStochasticMatrix_markovEvolution
      (isLocallyIntegrableGenerator_rev_regularizeGeneratorIcc hint)
      (sub_nonneg.mpr ht.2) (sub_le_sub_left ht.1 T)) ψ

/-- Sup-norm contraction for `adjointBackwardSol` on `[0, T]`. -/
theorem norm_adjointBackwardSol_le {Q : ℝ → Matrix Ω Ω ℝ} {sTil : ℝ → Ω → Ω → ℝ} {T : ℝ}
    (hint : ∀ x y, x ≠ y → IntegrableOn (fun u ↦ approxRevGen Q sTil u x y) (Icc 0 T))
    (ψ : Ω → ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) : ‖adjointBackwardSol Q sTil T ψ t‖ ≤ ‖ψ‖ := by
  exact norm_adjointBackwardSolIcc_le hint ψ ht

/-- Pointwise absolute-value bound for `adjointBackwardSolIcc` on `[t₀, T]`. -/
theorem abs_adjointBackwardSolIcc_apply_le {Q : ℝ → Matrix Ω Ω ℝ} {sTil : ℝ → Ω → Ω → ℝ}
    {t₀ T M : ℝ}
    (hint : ∀ x y, x ≠ y → IntegrableOn (fun u ↦ approxRevGen Q sTil u x y) (Icc t₀ T))
    {ψ : Ω → ℝ} (hψ : ∀ y, |ψ y| ≤ M) {t : ℝ} (ht : t ∈ Icc t₀ T) (x : Ω) :
    |adjointBackwardSolIcc Q sTil t₀ T ψ t x| ≤ M := by
  exact (norm_le_pi_norm (adjointBackwardSolIcc Q sTil t₀ T ψ t) x).trans
    ((norm_adjointBackwardSolIcc_le hint ψ ht).trans
      ((pi_norm_le_iff_of_nonneg ((abs_nonneg (ψ x)).trans (hψ x))).mpr hψ))

/-- Pointwise absolute-value bound for `adjointBackwardSol` on `[0, T]`. -/
theorem abs_adjointBackwardSol_apply_le {Q : ℝ → Matrix Ω Ω ℝ} {sTil : ℝ → Ω → Ω → ℝ} {T M : ℝ}
    (hint : ∀ x y, x ≠ y → IntegrableOn (fun u ↦ approxRevGen Q sTil u x y) (Icc 0 T))
    {ψ : Ω → ℝ} (hψ : ∀ y, |ψ y| ≤ M) {t : ℝ} (ht : t ∈ Icc 0 T) (x : Ω) :
    |adjointBackwardSol Q sTil T ψ t x| ≤ M := by
  exact abs_adjointBackwardSolIcc_apply_le hint hψ ht x

/-- Order-interval preservation `m ≤ \phi_t(x) ≤ M` for `adjointBackwardSolIcc` on `[t₀, T]`. -/
theorem adjointBackwardSolIcc_mem_Icc {Q : ℝ → Matrix Ω Ω ℝ} {sTil : ℝ → Ω → Ω → ℝ}
    {t₀ T m M : ℝ}
    (hint : ∀ x y, x ≠ y → IntegrableOn (fun u ↦ approxRevGen Q sTil u x y) (Icc t₀ T))
    {ψ : Ω → ℝ} (hψ : ∀ y, m ≤ ψ y ∧ ψ y ≤ M) {t : ℝ} (ht : t ∈ Icc t₀ T) (x : Ω) :
    m ≤ adjointBackwardSolIcc Q sTil t₀ T ψ t x ∧ adjointBackwardSolIcc Q sTil t₀ T ψ t x ≤ M := by
  let P := Matrix.markovEvolution
    (fun r ↦ regularizeGeneratorIcc (approxRevGen Q sTil) t₀ T (T - r)) (T - t) (T - t₀)
  have hst : ProbabilityTheory.IsStochasticMatrix P :=
    Matrix.isStochasticMatrix_markovEvolution
      (isLocallyIntegrableGenerator_rev_regularizeGeneratorIcc hint)
      (sub_nonneg.mpr ht.2) (sub_le_sub_left ht.1 T)
  change m ≤ ∑ y : Ω, P x y * ψ y ∧ ∑ y : Ω, P x y * ψ y ≤ M
  refine ⟨?_, ?_⟩
  · calc m = (∑ y : Ω, P x y) * m := by rw [hst.row_sum x, one_mul]
      _ = ∑ y : Ω, P x y * m := Finset.sum_mul _ _ _
      _ ≤ ∑ y : Ω, P x y * ψ y :=
        Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hψ y).1 (hst.1 x y)
  · calc ∑ y : Ω, P x y * ψ y ≤ ∑ y : Ω, P x y * M :=
          Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hψ y).2 (hst.1 x y)
      _ = (∑ y : Ω, P x y) * M := (Finset.sum_mul _ _ _).symm
      _ = M := by rw [hst.row_sum x, one_mul]

/-- Oscillation contraction `|\phi_t(y) - \phi_t(x)| ≤ M - m` on `[t₀, T]`. -/
theorem abs_sub_adjointBackwardSolIcc_le {Q : ℝ → Matrix Ω Ω ℝ} {sTil : ℝ → Ω → Ω → ℝ}
    {t₀ T m M : ℝ}
    (hint : ∀ x y, x ≠ y → IntegrableOn (fun u ↦ approxRevGen Q sTil u x y) (Icc t₀ T))
    {ψ : Ω → ℝ} (hψ : ∀ z, m ≤ ψ z ∧ ψ z ≤ M) {t : ℝ} (ht : t ∈ Icc t₀ T) (x y : Ω) :
    |adjointBackwardSolIcc Q sTil t₀ T ψ t y - adjointBackwardSolIcc Q sTil t₀ T ψ t x| ≤
      M - m := by
  have hx := adjointBackwardSolIcc_mem_Icc hint hψ ht x
  have hy := adjointBackwardSolIcc_mem_Icc hint hψ ht y
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Oscillation contraction `|\phi_t(y) - \phi_t(x)| ≤ M - m` on `[0, T]`. -/
theorem abs_sub_adjointBackwardSol_le {Q : ℝ → Matrix Ω Ω ℝ} {sTil : ℝ → Ω → Ω → ℝ} {T m M : ℝ}
    (hint : ∀ x y, x ≠ y → IntegrableOn (fun u ↦ approxRevGen Q sTil u x y) (Icc 0 T))
    {ψ : Ω → ℝ} (hψ : ∀ z, m ≤ ψ z ∧ ψ z ≤ M) {t : ℝ} (ht : t ∈ Icc 0 T) (x y : Ω) :
    |adjointBackwardSol Q sTil T ψ t y - adjointBackwardSol Q sTil T ψ t x| ≤ M - m := by
  exact abs_sub_adjointBackwardSolIcc_le hint hψ ht x y

end AdjointContraction

/-! ### 5. Adjoint duality identity and prior-mismatch bound -/

section AdjointDuality

private lemma sum_error_adjoint_deriv_eq {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (Q : Matrix Ω Ω ℝ) (p lam phi : Ω → ℝ) (s sTil : Ω → Ω → ℝ) :
    (∑ x : Ω, (((∑ y : Ω, p y * (-revRateMatrix Q s y x + revRateMatrix Q sTil y x)) -
        ∑ y : Ω, lam y * revRateMatrix Q sTil y x) * phi x +
      lam x * ∑ y : Ω, revRateMatrix Q sTil x y * phi y)) =
      -∑ x : Ω, ∑ y ∈ Finset.univ.erase x,
        p x * (phi y - phi x) * Q y x * (s x y - sTil x y) := by
  have hcancel_lam : (∑ x : Ω, (∑ y : Ω, lam y * revRateMatrix Q sTil y x) * phi x) =
      ∑ x : Ω, lam x * ∑ y : Ω, revRateMatrix Q sTil x y * phi y := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hlhs : (∑ x : Ω, (((∑ y : Ω, p y * (-revRateMatrix Q s y x + revRateMatrix Q sTil y x)) -
        ∑ y : Ω, lam y * revRateMatrix Q sTil y x) * phi x +
      lam x * ∑ y : Ω, revRateMatrix Q sTil x y * phi y)) =
      ∑ x : Ω, (∑ y : Ω, p y * (-revRateMatrix Q s y x + revRateMatrix Q sTil y x)) * phi x := by
    simp_rw [sub_mul]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hcancel_lam, sub_add_cancel]
  have hswap : (∑ x : Ω, (∑ y : Ω, p y * (-revRateMatrix Q s y x + revRateMatrix Q sTil y x)) *
      phi x) = -∑ x : Ω, p x * ∑ y : Ω, (revRateMatrix Q s x y - revRateMatrix Q sTil x y) *
        phi y := by
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hlhs, hswap]; refine congrArg Neg.neg (Finset.sum_congr rfl fun x _ ↦ ?_)
  have hzero : ∑ y : Ω, (revRateMatrix Q s x y - revRateMatrix Q sTil x y) * phi x = 0 := by
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, sum_revRateMatrix_row, sum_revRateMatrix_row,
      sub_self, zero_mul]
  have hshift : ∑ y : Ω, (revRateMatrix Q s x y - revRateMatrix Q sTil x y) * phi y =
      ∑ y : Ω, (phi y - phi x) * (revRateMatrix Q s x y - revRateMatrix Q sTil x y) := by
    calc ∑ y : Ω, (revRateMatrix Q s x y - revRateMatrix Q sTil x y) * phi y
        = (∑ y : Ω, (revRateMatrix Q s x y - revRateMatrix Q sTil x y) * phi y) -
            ∑ y : Ω, (revRateMatrix Q s x y - revRateMatrix Q sTil x y) * phi x := by
              rw [hzero, sub_zero]
      _ = ∑ y : Ω, (phi y - phi x) * (revRateMatrix Q s x y - revRateMatrix Q sTil x y) := by
            rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hshift, ← Finset.sum_erase_add _ _ (Finset.mem_univ x), sub_self, zero_mul, add_zero,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  have hxy : x ≠ y := (Finset.ne_of_mem_erase hy).symm
  rw [revRateMatrix_of_ne Q s hxy, revRateMatrix_of_ne Q sTil hxy]; ring

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Adjoint duality identity on `[t₀, T]`. -/
theorem expectation_sub_approxReverseMarginalIcc_eq {Q₀ : Matrix S S ℝ}
    (hQ₀ : Q₀.IsMarkovGenerator) (d : ℕ) {β : ℝ → ℝ} {t₀ T : ℝ} (ht₀ : 0 ≤ t₀) (ht₀T : t₀ ≤ T)
    (hnn : ∀ t ∈ Icc 0 T, 0 ≤ β t) (hint_β : IntervalIntegrable β volume 0 T)
    (p₀ pBase ψ : (Fin d → S) → ℝ) (sTil : ℝ → (Fin d → S) → (Fin d → S) → ℝ)
    (hsTil : ∀ t ∈ Icc t₀ T, ∀ x y, x ≠ y → 0 ≤ sTil t x y)
    (hint_rev : ∀ x y, x ≠ y →
      IntegrableOn (fun t ↦ approxRevGen (scaledProdGen Q₀ d β) sTil t x y) (Icc t₀ T))
    (hcancel : ∀ᵐ t ∂volume.restrict (Icc t₀ T), ∀ x y : Fin d → S, x ≠ y →
      forwardMarginal Q₀ d β T p₀ t x * discreteScore (forwardMarginal Q₀ d β T p₀ t) x y *
        scaledProdGen Q₀ d β t y x =
      forwardMarginal Q₀ d β T p₀ t y * scaledProdGen Q₀ d β t y x) :
    (∑ x : Fin d → S, forwardMarginal Q₀ d β T p₀ t₀ x * ψ x) -
        ∑ x : Fin d → S,
          approxReverseMarginalIcc (scaledProdGen Q₀ d β) sTil t₀ T pBase t₀ x * ψ x =
      (∑ x : Fin d → S, (forwardMarginal Q₀ d β T p₀ T x - pBase x) *
          adjointBackwardSolIcc (scaledProdGen Q₀ d β) sTil t₀ T ψ T x) +
        ∫ t in t₀..T, ∑ x : Fin d → S, ∑ y ∈ Finset.univ.erase x,
          forwardMarginal Q₀ d β T p₀ t x *
            (adjointBackwardSolIcc (scaledProdGen Q₀ d β) sTil t₀ T ψ t y -
              adjointBackwardSolIcc (scaledProdGen Q₀ d β) sTil t₀ T ψ t x) *
            scaledProdGen Q₀ d β t y x *
            (discreteScore (forwardMarginal Q₀ d β T p₀ t) x y - sTil t x y) := by
  let Q := scaledProdGen Q₀ d β
  let p := forwardMarginal Q₀ d β T p₀
  let pTil := approxReverseMarginalIcc Q sTil t₀ T pBase
  let lam := errorMarginal p pTil
  let phi := adjointBackwardSolIcc Q sTil t₀ T ψ
  let F : ℝ → ℝ := fun t ↦ ∑ x : Fin d → S, lam t x * phi t x
  let g : ℝ → ℝ := fun t ↦ ∑ x : Fin d → S, ∑ y ∈ Finset.univ.erase x,
    p t x * (phi t y - phi t x) * Q t y x * (discreteScore (p t) x y - sTil t x y)
  have hT : 0 ≤ T := ht₀.trans ht₀T
  have hprod := isMarkovGenerator_productTokGenerator hQ₀ d
  have hQ_nn : ∀ t ∈ Icc t₀ T, ∀ u v : Fin d → S, u ≠ v → 0 ≤ Q t v u := fun t ht _ _ huv ↦ by
    dsimp only [Q]; rw [scaledProdGen_apply]
    exact mul_nonneg (hnn t ⟨ht₀.trans ht.1, ht.2⟩) (hprod.offDiag huv.symm)
  have hF_ac : AbsolutelyContinuousOnInterval F t₀ T :=
    absolutelyContinuousOnInterval_finset_sum Finset.univ
      (f := fun x t ↦ lam t x * phi t x) fun x _ ↦
        (((absolutelyContinuousOnInterval_forwardMarginal hQ₀ d hT hint_β p₀ x).mono
          (by rw [uIcc_of_le ht₀T, uIcc_of_le hT]; exact Icc_subset_Icc_left ht₀)).sub
          (absolutelyContinuousOnInterval_approxReverseMarginalIcc ht₀T hint_rev pBase x)).mul
          (absolutelyContinuousOnInterval_adjointBackwardSolIcc ht₀T hint_rev ψ x)
  have hlam_deriv := ae_all_iff.mpr fun x ↦
    ae_hasDerivAt_errorMarginal_of_cancel hQ₀ d ht₀ ht₀T hnn hint_β p₀ pBase hsTil hint_rev
      hcancel x
  have hphi_deriv := ae_all_iff.mpr fun x ↦
    ae_hasDerivAt_adjointBackwardSolIcc ht₀T hQ_nn hsTil hint_rev ψ x
  have hF_deriv : ∀ᵐ t, t ∈ uIoc t₀ T → HasDerivAt F (-g t) t := by
    rw [ae_restrict_iff' measurableSet_Icc] at hlam_deriv hphi_deriv
    filter_upwards [hlam_deriv, hphi_deriv] with t hdlam hdphi ht
    have ht_Icc : t ∈ Icc t₀ T := Ioc_subset_Icc_self (uIoc_of_le ht₀T ▸ ht)
    exact (HasDerivAt.fun_sum fun x _ ↦
      (hdlam ht_Icc x).mul (hdphi ht_Icc x)).congr_deriv
      (sum_error_adjoint_deriv_eq (Q t) (p t) (lam t) (phi t) (discreteScore (p t)) (sTil t))
  have hftc : ∫ t in t₀..T, (-g t) = F T - F t₀ :=
    hF_ac.integral_eq_sub_of_ae_hasDerivAt hF_deriv
  rw [intervalIntegral.integral_neg] at hftc
  have hFt₀ : F t₀ = (∑ x : Fin d → S, p t₀ x * ψ x) - ∑ x : Fin d → S, pTil t₀ x * ψ x := by
    simp only [F, lam, phi, errorMarginal_apply, adjointBackwardSolIcc_initial, sub_mul,
      Finset.sum_sub_distrib]
  have hFT : F T = ∑ x : Fin d → S, (p T x - pBase x) * phi T x := by
    simp only [F, lam, pTil, errorMarginal_apply, approxReverseMarginalIcc_terminal]
  linarith

/-- Adjoint duality identity on `[0, T]` for masked diffusion. -/
theorem expectation_sub_approxReverseMarginal_masked (m : S) (d : ℕ) {β : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hnn : ∀ t ∈ Icc 0 T, 0 ≤ β t) (hint_β : IntervalIntegrable β volume 0 T)
    {p₀ : (Fin d → S) → ℝ} (hp₀ : ProbabilityTheory.IsProbDist p₀) (pBase ψ : (Fin d → S) → ℝ)
    (sTil : ℝ → (Fin d → S) → (Fin d → S) → ℝ)
    (hsTil : ∀ t ∈ Icc 0 T, ∀ x y, x ≠ y → 0 ≤ sTil t x y)
    (hint_rev : ∀ x y, x ≠ y →
      IntegrableOn (fun t ↦ approxRevGen (maskedRateMatrix m d β) sTil t x y) (Icc 0 T)) :
    (∑ x : Fin d → S, p₀ x * ψ x) -
        ∑ x : Fin d → S, approxReverseMarginal (maskedRateMatrix m d β) sTil T pBase 0 x * ψ x =
      (∑ x : Fin d → S, (forwardMarginal (maskedTokGenerator S m) d β T p₀ T x - pBase x) *
          adjointBackwardSol (maskedRateMatrix m d β) sTil T ψ T x) +
        ∫ t in (0 : ℝ)..T, ∑ x : Fin d → S, ∑ y ∈ Finset.univ.erase x,
          forwardMarginal (maskedTokGenerator S m) d β T p₀ t x *
            (adjointBackwardSol (maskedRateMatrix m d β) sTil T ψ t y -
              adjointBackwardSol (maskedRateMatrix m d β) sTil T ψ t x) *
            maskedRateMatrix m d β t y x *
            (discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t) x y -
              sTil t x y) := by
  have h := expectation_sub_approxReverseMarginalIcc_eq
    (isMarkovGenerator_maskedTokGenerator m) d le_rfl hT hnn hint_β p₀ pBase ψ sTil hsTil
    (by rwa [← maskedRateMatrix_def])
    (by rw [← maskedRateMatrix_def]; exact ae_score_marginal_cancel_masked m d hT hnn hint_β hp₀)
  simpa only [forwardMarginal_zero, approxReverseMarginal_def, adjointBackwardSol_def,
    maskedRateMatrix_def] using h

/-- Adjoint duality identity on `[0, T]` for uniform diffusion. -/
theorem expectation_sub_approxReverseMarginal_uniform [Nonempty S] (d : ℕ) {β : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hnn : ∀ t ∈ Icc 0 T, 0 ≤ β t) (hint_β : IntervalIntegrable β volume 0 T)
    {p₀ : (Fin d → S) → ℝ} (hp₀ : ProbabilityTheory.IsProbDist p₀) (pBase ψ : (Fin d → S) → ℝ)
    (sTil : ℝ → (Fin d → S) → (Fin d → S) → ℝ)
    (hsTil : ∀ t ∈ Icc 0 T, ∀ x y, x ≠ y → 0 ≤ sTil t x y)
    (hint_rev : ∀ x y, x ≠ y →
      IntegrableOn (fun t ↦ approxRevGen (uniformRateMatrix S d β) sTil t x y) (Icc 0 T)) :
    (∑ x : Fin d → S, p₀ x * ψ x) -
        ∑ x : Fin d → S, approxReverseMarginal (uniformRateMatrix S d β) sTil T pBase 0 x * ψ x =
      (∑ x : Fin d → S, (forwardMarginal (uniformTokGenerator S) d β T p₀ T x - pBase x) *
          adjointBackwardSol (uniformRateMatrix S d β) sTil T ψ T x) +
        ∫ t in (0 : ℝ)..T, ∑ x : Fin d → S, ∑ y ∈ Finset.univ.erase x,
          forwardMarginal (uniformTokGenerator S) d β T p₀ t x *
            (adjointBackwardSol (uniformRateMatrix S d β) sTil T ψ t y -
              adjointBackwardSol (uniformRateMatrix S d β) sTil T ψ t x) *
            uniformRateMatrix S d β t y x *
            (discreteScore (forwardMarginal (uniformTokGenerator S) d β T p₀ t) x y -
              sTil t x y) := by
  have h := expectation_sub_approxReverseMarginalIcc_eq
    isMarkovGenerator_uniformTokGenerator d le_rfl hT hnn hint_β p₀ pBase ψ sTil hsTil
    (by rwa [← uniformRateMatrix_def])
    (by rw [← uniformRateMatrix_def]; exact ae_score_marginal_cancel_uniform d hT hnn hint_β hp₀)
  simpa only [forwardMarginal_zero, approxReverseMarginal_def, adjointBackwardSol_def,
    uniformRateMatrix_def] using h

/-- Terminal prior-mismatch bound:
`|\sum_x (p_T(x) - pBase(x)) \phi_T(x)| ≤ 2 * ‖\psi‖ * TV(p_T, pBase)`. -/
theorem abs_termI_le_two_mul_norm_mul_tvDistVec {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {Q : ℝ → Matrix Ω Ω ℝ} {sTil : ℝ → Ω → Ω → ℝ} {t₀ T : ℝ} (ht₀T : t₀ ≤ T)
    (hint : ∀ x y, x ≠ y → IntegrableOn (fun u ↦ approxRevGen Q sTil u x y) (Icc t₀ T))
    (pT pBase ψ : Ω → ℝ) :
    |∑ x : Ω, (pT x - pBase x) * adjointBackwardSolIcc Q sTil t₀ T ψ T x| ≤
      2 * ‖ψ‖ * ProbabilityTheory.tvDistVec pT pBase := by
  have hphi := norm_adjointBackwardSolIcc_le hint ψ ⟨ht₀T, le_rfl⟩
  rw [ProbabilityTheory.tvDistVec_apply]
  calc |∑ x : Ω, (pT x - pBase x) * adjointBackwardSolIcc Q sTil t₀ T ψ T x|
      ≤ ∑ x : Ω, |(pT x - pBase x) * adjointBackwardSolIcc Q sTil t₀ T ψ T x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x : Ω, |pT x - pBase x| * |adjointBackwardSolIcc Q sTil t₀ T ψ T x| :=
        Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
    _ ≤ ∑ x : Ω, |pT x - pBase x| * ‖ψ‖ :=
        Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left
          ((norm_le_pi_norm (adjointBackwardSolIcc Q sTil t₀ T ψ T) x).trans hphi) (abs_nonneg _)
    _ = 2 * ‖ψ‖ * ((1 / 2 : ℝ) * ∑ x : Ω, |pT x - pBase x|) := by
        rw [← Finset.sum_mul]; ring

/-- Terminal prior-mismatch bound on `[0, T]` for `adjointBackwardSol`. -/
theorem abs_termI_adjointBackwardSol_le_two_mul_norm_mul_tvDistVec
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {Q : ℝ → Matrix Ω Ω ℝ} {sTil : ℝ → Ω → Ω → ℝ}
    {T : ℝ} (hT : 0 ≤ T)
    (hint : ∀ x y, x ≠ y → IntegrableOn (fun u ↦ approxRevGen Q sTil u x y) (Icc 0 T))
    (pT pBase ψ : Ω → ℝ) :
    |∑ x : Ω, (pT x - pBase x) * adjointBackwardSol Q sTil T ψ T x| ≤
      2 * ‖ψ‖ * ProbabilityTheory.tvDistVec pT pBase := by
  exact abs_termI_le_two_mul_norm_mul_tvDistVec hT hint pT pBase ψ

end AdjointDuality

end Papers.arxiv_2605_17232
