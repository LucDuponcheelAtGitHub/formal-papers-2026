module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp J. di Dio, "Linear Operators on
   Polynomials and $K$-Positivity Preserver -- A journey from analysis to algebra and back",
   arXiv:2602.10926 (v1), https://arxiv.org/abs/2602.10926. Original paper copyright (c) 2026
   Philipp J. di Dio, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.LevyProcess.LevyKhintchineDecomp
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2602_10926.ConstCoeffGroup

import PaperLib.Probability.LevyProcess.LevyKhintchine
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Moments.IntegrableExpMul
import TauCeti.MeasureTheory.Group.Convolution.Power
import TauCeti.MeasureTheory.Measure.LevyConvergence
import TauCeti.Probability.Distributions.CompoundPoisson.Basic
import TauCeti.Probability.Moments.Basic
import TauCeti.Probability.Moments.ConvolutionPower

/-!
# Moment Transfer and All-Orders Integrability for Constant-Coefficient Lévy Generators

Auxiliary analytical lemmas supporting Section 8.3b (Theorem 115) of
Philipp J. di Dio, *Linear Operators on Polynomials and $K$-Positivity Preserver -- A journey from
analysis to algebra and back* (`arXiv:2602.10926v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2602.10926».memLp_map_toLp_of_integrable_monomials`: polynomial moment
  integrability on $\mathbb{R}^n$ implies finite $L^k$ norm moments on `EuclideanSpace ℝ (Fin n)`.
* `Papers.«arxiv-2602.10926».integrable_norm_pow_of_ge_two_integrable_abs_monomials`:
  order $\ge 2$ monomial integrability under $\nu$ implies $\|x\|_2^m \in L^1(\nu)$ for $m \ge 2$.
* `Papers.«arxiv-2602.10926».integrable_abs_monomials_of_levyKhintchineSemigroup_memLp`:
  finite $L^k$ norm moments of $P_1^\tau$ transfer to all order $\ge 2$ monomial moments of $\nu$.
* `Papers.«arxiv-2602.10926».isLevyMeasure_map_toLp_of_integrable_abs_monomials`,
  `Papers.«arxiv-2602.10926».integrable_monomials_fromLp_levyKhintchineSemigroup`:
  order $\ge 2$ monomial moments of $\nu$ imply $\nu$ is a Lévy measure and $P_1^\tau$ has finite
  moments of all orders (via big-jump compound Poisson bounds and uniform exponential moments for
  the small-jump Lévy approximations).

## Source correspondence

Supports Chapter 8, Section 8.3 (Theorem 115,
lines 4406–4472) of `arXiv:2602.10926v1`.

## Formalization notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2602_10926

open Filter MeasureTheory MvPolynomial ProbabilityTheory Set Topology
open scoped ENNReal MeasureTheory MvPowerSeries.WithPiTopology NNReal ProbabilityTheory
  RealInnerProductSpace

/-! ### 1. Euclidean Norm Moments and Multinomial Expansion -/

section EuclideanMomentsAndMultinomial
variable {n : ℕ}

private abbrev eucEquivM (n : ℕ) : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) :=
  EuclideanSpace.equiv (Fin n) ℝ

private lemma norm_toLp_sq_eq (x : Fin n → ℝ) :
    ‖WithLp.toLp 2 x‖ ^ 2 = ∑ i : Fin n, x i ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]

/-- Every monomial $|x^\alpha|$ is bounded by $\|x\|_2^{|\alpha|}$. -/
theorem abs_monomial_le_norm_pow (x : Fin n → ℝ) (α : Fin n →₀ ℕ) :
    |∏ i : Fin n, x i ^ α i| ≤ ‖WithLp.toLp 2 x‖ ^ multiDeg α := by
  rw [Finset.abs_prod, multiDeg_eq_sum, ← Finset.prod_pow_eq_pow_sum]
  gcongr with i
  rw [abs_pow]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ _
  have hsq : |x i| ^ 2 ≤ ‖WithLp.toLp 2 x‖ ^ 2 := by
    rw [sq_abs, norm_toLp_sq_eq]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)
  nlinarith [abs_nonneg (x i), norm_nonneg (WithLp.toLp 2 x)]

private lemma memLp_id_of_integrable_norm_pow {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (k : ℕ) (hint : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ k) μ) :
    MemLp (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) k μ := by
  rcases k with _ | k
  · rw [Nat.cast_zero]
    exact memLp_zero_iff_aestronglyMeasurable.mpr
      (continuous_id : Continuous fun z : EuclideanSpace ℝ (Fin n) ↦ z).aestronglyMeasurable
  · have hne0 : ((k + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by simp
    have hnet : ((k + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hne0 hnet
      continuous_id.aestronglyMeasurable]
    have hr : ∫⁻ a : EuclideanSpace ℝ (Fin n), ‖id a‖ₑ ^ ((k + 1 : ℕ) : ℝ≥0∞).toReal ∂μ =
        ∫⁻ a : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (‖a‖ ^ (k + 1)) ∂μ := by
      refine lintegral_congr fun a ↦ ?_
      rw [id_eq, ENNReal.toReal_natCast, ← ofReal_norm, ENNReal.rpow_natCast,
        ← ENNReal.ofReal_pow (norm_nonneg a)]
    rw [hr]
    exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun a ↦ pow_nonneg (norm_nonneg a) _)).mp
      hint.2

private lemma sum_sq_pow_le_card_pow_sum {n : ℕ} (d : ℕ) (hd : 1 ≤ d) (x : Fin n → ℝ) :
    (∑ i : Fin n, x i ^ 2) ^ d ≤ (n : ℝ) ^ d * ∑ i : Fin n, x i ^ (2 * d) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Nat.ne_of_gt hd]
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : Fin n ↦ x i ^ 2)
    have hle : ∀ i : Fin n, x i ^ 2 ≤ x j₀ ^ 2 := fun i ↦
      (Finset.le_sup' (fun i : Fin n ↦ x i ^ 2) (Finset.mem_univ i)).trans_eq hj₀
    have hsum : ∑ i : Fin n, x i ^ 2 ≤ (n : ℝ) * x j₀ ^ 2 := by
      calc ∑ i : Fin n, x i ^ 2
          ≤ ∑ _i : Fin n, x j₀ ^ 2 := Finset.sum_le_sum fun i _ ↦ hle i
        _ = (n : ℝ) * x j₀ ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc (∑ i : Fin n, x i ^ 2) ^ d
        ≤ ((n : ℝ) * x j₀ ^ 2) ^ d :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun i _ ↦ sq_nonneg _) hsum d
      _ = (n : ℝ) ^ d * (x j₀ ^ 2) ^ d := mul_pow _ _ _
      _ = (n : ℝ) ^ d * x j₀ ^ (2 * d) := by rw [← pow_mul, mul_comm 2 d]
      _ ≤ (n : ℝ) ^ d * ∑ i : Fin n, x i ^ (2 * d) := by
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (Nat.cast_nonneg n) d)
          exact Finset.single_le_sum (f := fun i : Fin n ↦ x i ^ (2 * d))
            (fun i _ ↦ by rw [mul_comm 2 d, pow_mul]; exact sq_nonneg (x i ^ d))
            (Finset.mem_univ j₀)

private lemma norm_pow_le_one_add_norm_pow_two_mul (z : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ‖z‖ ^ k ≤ 1 + ‖z‖ ^ (2 * k) := by
  by_cases hz : ‖z‖ ≤ 1
  · exact (pow_le_one₀ (norm_nonneg z) hz).trans
      (le_add_of_nonneg_right (pow_nonneg (norm_nonneg z) _))
  · have h1 : 1 ≤ ‖z‖ := (not_le.mp hz).le
    have hpow : ‖z‖ ^ k ≤ ‖z‖ ^ (2 * k) := pow_le_pow_right₀ h1 (by omega)
    exact hpow.trans (le_add_of_nonneg_left zero_le_one)

/-- If a probability measure $\mu$ on `Fin n → ℝ` admits finite polynomial moments of all orders,
then its pushforward to `EuclideanSpace ℝ (Fin n)` lies in $L^k$ for every $k \in \mathbb{N}$. -/
theorem memLp_map_toLp_of_integrable_monomials {μ : Measure (Fin n → ℝ)}
    [IsProbabilityMeasure μ]
    (hmon : ∀ α : Fin n →₀ ℕ, Integrable (fun x : Fin n → ℝ ↦ ∏ i : Fin n, x i ^ α i) μ)
    (k : ℕ) :
    MemLp (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) k
      (μ.map (WithLp.toLp 2)) := by
  have hmeas : Measurable (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) :=
    (eucEquivM n).symm.continuous.measurable
  have hint_even : ∀ d : ℕ, 1 ≤ d →
      Integrable (fun x : Fin n → ℝ ↦ ‖WithLp.toLp 2 x‖ ^ (2 * d)) μ := by
    intro d hd
    have hpow_int : Integrable (fun x : Fin n → ℝ ↦
        (n : ℝ) ^ d * ∑ i : Fin n, x i ^ (2 * d)) μ := by
      refine (integrable_finsetSum Finset.univ fun i _ ↦ ?_).const_mul _
      have hα := hmon (Finsupp.single i (2 * d))
      refine hα.congr (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [Finset.prod_eq_single i]
      · simp
      · intro j _ hj; simp [Finsupp.single_eq_of_ne hj]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    refine hpow_int.mono'
      ((continuous_norm.comp (eucEquivM n).symm.continuous).pow _).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _), pow_mul, norm_toLp_sq_eq]
    exact sum_sq_pow_le_card_pow_sum d hd x
  have hint_x : Integrable (fun x : Fin n → ℝ ↦ ‖WithLp.toLp 2 x‖ ^ k) μ := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · refine ((integrable_const (1 : ℝ)).add (hint_even k hk)).mono'
        ((continuous_norm.comp (eucEquivM n).symm.continuous).pow _).aestronglyMeasurable
        (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
      exact norm_pow_le_one_add_norm_pow_two_mul _ k
  have hint_map : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ k)
      (μ.map (WithLp.toLp 2)) :=
    (integrable_map_measure (continuous_norm.pow _).aestronglyMeasurable hmeas.aemeasurable).mpr
      hint_x
  exact memLp_id_of_integrable_norm_pow k hint_map

/-- If all monomials of order $\ge 2$ are $\nu$-integrable in absolute value, then every power
$\|x\|_2^m$ ($m \ge 2$) is $\nu$-integrable. -/
theorem integrable_norm_pow_of_ge_two_integrable_abs_monomials {ν : Measure (Fin n → ℝ)}
    (hν : ∀ α : Fin n →₀ ℕ, 2 ≤ multiDeg α →
      Integrable (fun x : Fin n → ℝ ↦ |∏ i : Fin n, x i ^ α i|) ν)
    {m : ℕ} (hm : 2 ≤ m) :
    Integrable (fun x : Fin n → ℝ ↦ ‖WithLp.toLp 2 x‖ ^ m) ν := by
  have hint_even : ∀ d : ℕ, 1 ≤ d →
      Integrable (fun x : Fin n → ℝ ↦ ‖WithLp.toLp 2 x‖ ^ (2 * d)) ν := by
    intro d hd
    have hpow_int : Integrable (fun x : Fin n → ℝ ↦
        (n : ℝ) ^ d * ∑ i : Fin n, x i ^ (2 * d)) ν := by
      refine (integrable_finsetSum Finset.univ fun i _ ↦ ?_).const_mul _
      have hα := hν (Finsupp.single i (2 * d)) (by rw [multiDeg_single]; omega)
      refine hα.congr (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [Finset.prod_eq_single i]
      · simp only [Finsupp.single_eq_same]
        rw [abs_of_nonneg (by rw [mul_comm 2 d, pow_mul]; exact sq_nonneg (x i ^ d))]
      · intro j _ hj; simp [Finsupp.single_eq_of_ne hj]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    refine hpow_int.mono'
      ((continuous_norm.comp (eucEquivM n).symm.continuous).pow _).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _), pow_mul, norm_toLp_sq_eq]
    exact sum_sq_pow_le_card_pow_sum d hd x
  refine ((hint_even 1 le_rfl).add (hint_even m (by omega))).mono'
    ((continuous_norm.comp (eucEquivM n).symm.continuous).pow _).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _), mul_one]
  by_cases hx : ‖WithLp.toLp 2 x‖ ≤ 1
  · exact (pow_le_pow_of_le_one (norm_nonneg _) hx hm).trans
      (le_add_of_nonneg_right (pow_nonneg (norm_nonneg _) _))
  · exact (pow_le_pow_right₀ (not_le.mp hx).le (by omega)).trans
      (le_add_of_nonneg_left (pow_nonneg (norm_nonneg _) _))

/-- If $\nu(\{0\}) = 0$ and all order $\ge 2$ monomials are $\nu$-integrable in absolute value,
then $\nu$ satisfies the Lévy integrability condition
$\int \min(1, \|x\|_2^2)\,\mathrm{d}\nu < \infty$ and every coordinate is integrable on
$\{1 \le \|x\|_2\}$. -/
theorem isLevyMeasure_map_toLp_of_integrable_abs_monomials {ν : Measure (Fin n → ℝ)}
    (hν0 : ν {0} = 0)
    (hν : ∀ α : Fin n →₀ ℕ, 2 ≤ multiDeg α →
      Integrable (fun x : Fin n → ℝ ↦ |∏ i : Fin n, x i ^ α i|) ν) :
    ProbabilityTheory.IsLevyMeasure (ν.map (WithLp.toLp 2)) ∧
      Integrable (fun x : Fin n → ℝ ↦ min (1 : ℝ) (‖WithLp.toLp 2 x‖ ^ 2)) ν ∧
      (∀ i : Fin n, IntegrableOn (fun x : Fin n → ℝ ↦ x i)
        {x : Fin n → ℝ | 1 ≤ ‖WithLp.toLp 2 x‖} ν) := by
  have hsq : Integrable (fun x : Fin n → ℝ ↦ ‖WithLp.toLp 2 x‖ ^ 2) ν :=
    integrable_norm_pow_of_ge_two_integrable_abs_monomials hν le_rfl
  have hmin : Integrable (fun x : Fin n → ℝ ↦ min (1 : ℝ) (‖WithLp.toLp 2 x‖ ^ 2)) ν := by
    refine hsq.mono' (continuous_const.min
      ((continuous_norm.comp (eucEquivM n).symm.continuous).pow 2)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (sq_nonneg _))]
    exact min_le_right _ _
  have hmeas : Measurable (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) :=
    (eucEquivM n).symm.continuous.measurable
  have hlevy : ProbabilityTheory.IsLevyMeasure (ν.map (WithLp.toLp 2)) := by
    rw [ProbabilityTheory.isLevyMeasure_iff]
    refine ⟨?_, ?_⟩
    · rw [Measure.map_apply hmeas (MeasurableSet.singleton _)]
      convert hν0 using 2
      ext x
      simp [WithLp.toLp_eq_zero]
    · have hlint : (∫⁻ z : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (min (‖z‖ ^ 2) 1)
          ∂(ν.map (WithLp.toLp 2))) =
          ∫⁻ x : Fin n → ℝ, ENNReal.ofReal (min (1 : ℝ) (‖WithLp.toLp 2 x‖ ^ 2)) ∂ν := by
        rw [lintegral_map (by fun_prop) hmeas]
        exact lintegral_congr fun x ↦ by congr 1; exact min_comm _ _
      rw [hlint]
      exact (hasFiniteIntegral_iff_ofReal
        (ae_of_all _ fun _ ↦ le_min zero_le_one (sq_nonneg _))).mp hmin.2
  refine ⟨hlevy, hmin, fun i ↦ ?_⟩
  have hs : MeasurableSet {x : Fin n → ℝ | 1 ≤ ‖WithLp.toLp 2 x‖} :=
    (isClosed_le continuous_const
      (continuous_norm.comp (eucEquivM n).symm.continuous)).measurableSet
  refine hsq.integrableOn.mono' (continuous_apply i).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hs] with x hx
  have hxi : |x i| ≤ ‖WithLp.toLp 2 x‖ := by
    have h1 : |x i| ^ 2 ≤ ‖WithLp.toLp 2 x‖ ^ 2 := by
      rw [sq_abs, norm_toLp_sq_eq]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)
    nlinarith [abs_nonneg (x i), norm_nonneg (WithLp.toLp 2 x)]
  rw [Real.norm_eq_abs]
  have hge : 1 ≤ ‖WithLp.toLp 2 x‖ := hx
  nlinarith [norm_nonneg (WithLp.toLp 2 x)]

/-- Multi-indices in $\mathbb{N}_0^n$ of exact total degree $k$. -/
@[nolint defsWithUnderscore]
def multiIndexEq (n k : ℕ) : Finset (Fin n →₀ ℕ) :=
  (multiIndexLe n k).filter fun α ↦ multiDeg α = k

/-- Membership characterization for `multiIndexEq`. -/
theorem mem_multiIndexEq {n k : ℕ} {α : Fin n →₀ ℕ} :
    α ∈ multiIndexEq n k ↔ multiDeg α = k := by
  simp [multiIndexEq, mem_multiIndexLe, and_iff_right_of_imp le_of_eq]

/-- Multinomial expansion of $(u \cdot x)^k$ indexed by `multiIndexEq n k`. -/
theorem dotProduct_pow_eq_sum_multiIndexEq (u x : Fin n → ℝ) (k : ℕ) :
    (u ⬝ᵥ x) ^ k = ∑ α ∈ multiIndexEq n k,
      ((k.factorial : ℝ) / (multiFactorial α : ℝ)) *
        (∏ i : Fin n, x i ^ α i) * (∏ i : Fin n, u i ^ α i) := by
  rw [dotProduct, Finset.sum_pow_eq_sum_piAntidiag]
  refine Finset.sum_bij (fun p _ ↦ Finsupp.equivFunOnFinite.symm p) ?_ ?_ ?_ ?_
  · intro p hp
    rw [mem_multiIndexEq, multiDeg_eq_sum]
    simpa using (Finset.mem_piAntidiag.mp hp).1
  · intro p₁ _ p₂ _ h
    exact Finsupp.equivFunOnFinite.symm.injective h
  · intro α hα
    refine ⟨⇑α, Finset.mem_piAntidiag.mpr ⟨?_, fun i _ ↦ Finset.mem_univ i⟩, ?_⟩
    · rw [← multiDeg_eq_sum]; exact mem_multiIndexEq.mp hα
    · exact Finsupp.equivFunOnFinite.symm_apply_apply α
  · intro p hp
    let α : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm p
    have hdeg : (∑ i : Fin n, p i) = k := (Finset.mem_piAntidiag.mp hp).1
    have hspec_nat := Nat.multinomial_spec Finset.univ p
    rw [hdeg] at hspec_nat
    have hfac_prod : (∏ i : Fin n, (p i).factorial) = multiFactorial α := by
      rw [multiFactorial_def]
      exact Finset.prod_congr rfl fun i _ ↦ by simp [α]
    rw [hfac_prod] at hspec_nat
    have hspec : (multiFactorial α : ℝ) * (Nat.multinomial Finset.univ p : ℝ) =
        (k.factorial : ℝ) := by exact_mod_cast hspec_nat
    have hfac_ne : (multiFactorial α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (multiFactorial_ne_zero α)
    have hmult : (Nat.multinomial Finset.univ p : ℝ) = (k.factorial : ℝ) / (multiFactorial α : ℝ) :=
      eq_div_of_mul_eq hfac_ne ((mul_comm (Nat.multinomial Finset.univ p : ℝ)
        (multiFactorial α : ℝ)).trans hspec)
    have hprod : (∏ i : Fin n, (u i * x i) ^ p i) =
        (∏ i : Fin n, x i ^ α i) * (∏ i : Fin n, u i ^ α i) := by
      simp_rw [mul_pow, Finset.prod_mul_distrib]
      exact mul_comm (∏ i : Fin n, u i ^ α i) (∏ i : Fin n, x i ^ α i)
    rw [hmult, hprod, mul_assoc]

end EuclideanMomentsAndMultinomial

/-! ### 2. Big-Jump / Small-Jump Factorization and All-Orders Moment Existence -/

section BigJumpSmallJumpMoments
variable {n : ℕ}

private lemma lintegral_one_add_norm_sq_pow_conv_le
    {μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] (d : ℕ)
    (hfin : ∫⁻ z, ENNReal.ofReal ((1 + ‖z‖ ^ 2) ^ d) ∂(μ₁ ∗ μ₂) < ⊤) :
    ∫⁻ x, ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ d) ∂μ₁ < ⊤ := by
  obtain ⟨R, hR⟩ : ∃ R : ℕ, 0 < μ₂ (Metric.closedBall 0 (R : ℝ)) := by
    by_contra! hall
    have huniv : (⋃ R : ℕ, Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (R : ℝ)) = univ :=
      eq_univ_of_forall fun y ↦
        mem_iUnion.mpr ⟨Nat.ceil ‖y‖, mem_closedBall_zero_iff.mpr (Nat.le_ceil _)⟩
    exact zero_ne_one ((huniv ▸ measure_iUnion_null fun R ↦
      le_antisymm (hall R) zero_le).symm.trans measure_univ)
  let C : ℝ := 2 + 2 * (R : ℝ) ^ 2
  have hC_pos : 0 < C := by positivity
  have hdom : ∀ x y : EuclideanSpace ℝ (Fin n),
      y ∈ Metric.closedBall 0 (R : ℝ) →
      1 + ‖x‖ ^ 2 ≤ C * (1 + ‖x + y‖ ^ 2) := fun x y hy ↦ by
    have hyR : ‖y‖ ≤ R := mem_closedBall_zero_iff.mp hy
    have htri : ‖x‖ ≤ ‖x + y‖ + ‖y‖ := by
      simpa using norm_sub_le (x + y) y
    have hsq : ‖x‖ ^ 2 ≤ 2 * ‖x + y‖ ^ 2 + 2 * (R : ℝ) ^ 2 := by
      have h1 : ‖x‖ ^ 2 ≤ (‖x + y‖ + R) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg x) (htri.trans (add_le_add_right hyR _)) 2
      nlinarith [sq_nonneg (‖x + y‖ - R)]
    dsimp only [C]
    nlinarith [sq_nonneg ‖x + y‖, sq_nonneg (R : ℝ)]
  have hg_meas : Measurable (fun z : EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal ((1 + ‖z‖ ^ 2) ^ d)) :=
    ((continuous_const.add (continuous_norm.pow 2)).pow d).measurable.ennreal_ofReal
  have hconv_eq := Measure.lintegral_conv (μ := μ₁) (ν := μ₂) hg_meas
  let K : ℝ≥0∞ := ENNReal.ofReal (C⁻¹ ^ d) * ∫⁻ x, ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ d) ∂μ₁
  have hprod_le : K * μ₂ (Metric.closedBall 0 (R : ℝ)) ≤
      ∫⁻ z, ENNReal.ofReal ((1 + ‖z‖ ^ 2) ^ d) ∂(μ₁ ∗ μ₂) := by
    rw [hconv_eq, lintegral_lintegral_swap]
    · rw [← setLIntegral_const (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) K]
      refine (setLIntegral_mono' Metric.isClosed_closedBall.measurableSet fun y hy ↦ ?_).trans
        (setLIntegral_le_lintegral _ _)
      dsimp only [K]
      rw [← lintegral_const_mul _ hg_meas]
      refine lintegral_mono fun x ↦ ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hpow_d := pow_le_pow_left₀ (by positivity) (hdom x y hy) d
      rw [mul_pow] at hpow_d
      exact (mul_le_mul_of_nonneg_left hpow_d (by positivity)).trans_eq
        (by rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hC_pos.ne', one_pow, one_mul])
    · exact (hg_meas.comp continuous_add.measurable).aemeasurable
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  have hK_top : K = ⊤ := by
    dsimp only [K]
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']
  rw [hK_top, ENNReal.top_mul hR.ne'] at hprod_le
  exact not_top_lt (lt_of_le_of_lt hprod_le hfin)

/-- **Forward moment transfer `(i) → (ii)`**: if `levyKhintchineSemigroup τ 1` has finite $L^k$
moments for every $k \in \mathbb{N}$, then every monomial of total degree $\ge 2$ is integrable in
absolute value under the Lévy measure `τ.levyMeasure.map WithLp.ofLp`. -/
theorem integrable_abs_monomials_of_levyKhintchineSemigroup_memLp (τ : LevyTriplet n)
    (hmem : ∀ k : ℕ, MemLp (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) k
      (levyKhintchineSemigroup τ 1))
    {α : Fin n →₀ ℕ} (hα : 2 ≤ multiDeg α) :
    Integrable (fun x : Fin n → ℝ ↦ |∏ i : Fin n, x i ^ α i|)
      (τ.levyMeasure.map WithLp.ofLp) := by
  let ν₁ := bigJumpMeasure τ.levyMeasure 1
  have : IsFiniteMeasure ν₁ := isFiniteMeasure_bigJumpMeasure τ.isLevyMeasure one_pos
  let μ₁ := compoundPoissonSemigroup ν₁ 1
  let μ₂ := levyKhintchineSemigroup (τ.smallJump 1) 1
  have hsplit : levyKhintchineSemigroup τ 1 = μ₁ ∗ μ₂ :=
    levyKhintchineSemigroup_eq_conv_bigJump τ one_pos 1
  have hfin_poly : ∀ d : ℕ,
      ∫⁻ z, ENNReal.ofReal ((1 + ‖z‖ ^ 2) ^ d) ∂(μ₁ ∗ μ₂) < ⊤ := fun d ↦ by
    have hmem_2d : MemLp (fun z : EuclideanSpace ℝ (Fin n) ↦ z) ((2 * d : ℕ) : ℝ≥0∞) (μ₁ ∗ μ₂) :=
      hsplit ▸ hmem (2 * d)
    have hint_2d : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ (2 * d)) (μ₁ ∗ μ₂) :=
      hmem_2d.integrable_norm_pow'
    have hint_poly : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖z‖ ^ 2) ^ d)
        (μ₁ ∗ μ₂) := by
      refine ((integrable_const ((2 : ℝ) ^ d)).add (hint_2d.const_mul (2 ^ d))).mono'
        ((continuous_const.add (continuous_norm.pow 2)).pow d).aestronglyMeasurable
        (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc (1 + ‖z‖ ^ 2) ^ d
          ≤ (2 * max 1 (‖z‖ ^ 2)) ^ d :=
            pow_le_pow_left₀ (by positivity)
              (by linarith [le_max_left 1 (‖z‖ ^ 2), le_max_right 1 (‖z‖ ^ 2)]) d
        _ = 2 ^ d * (max 1 (‖z‖ ^ 2)) ^ d := mul_pow _ _ _
        _ ≤ 2 ^ d * (1 + (‖z‖ ^ 2) ^ d) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rcases le_total 1 (‖z‖ ^ 2) with h | h
            · rw [max_eq_right h]; exact le_add_of_nonneg_left zero_le_one
            · rw [max_eq_left h, one_pow]; exact le_add_of_nonneg_right (pow_nonneg (sq_nonneg _) _)
        _ = (2 : ℝ) ^ d + 2 ^ d * ‖z‖ ^ (2 * d) := by rw [← pow_mul]; ring
    exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ by positivity)).mp hint_poly.2
  have hμ₁_poly : ∀ d : ℕ,
      ∫⁻ z, ENNReal.ofReal ((1 + ‖z‖ ^ 2) ^ d) ∂μ₁ < ⊤ := fun d ↦
    lintegral_one_add_norm_sq_pow_conv_le d (hfin_poly d)
  have hν₁_le : ENNReal.ofReal (Real.exp (-ν₁.real Set.univ)) • ν₁ ≤ μ₁ := by
    have hcp : μ₁ = Measure.sum fun k : ℕ ↦
        ENNReal.ofReal (Real.exp (-(ν₁.real Set.univ * (1 : ℝ))) *
          (ν₁.real Set.univ * (1 : ℝ)) ^ k / (k.factorial : ℝ)) •
          (ProbabilityTheory.cond ν₁ Set.univ).convolutionPower k :=
      compoundPoissonSemigroup_eq_sum ν₁ 1
    have h1 := hcp ▸ Measure.le_sum (fun k : ℕ ↦
      ENNReal.ofReal (Real.exp (-(ν₁.real Set.univ * (1 : ℝ))) *
        (ν₁.real Set.univ * (1 : ℝ)) ^ k / (k.factorial : ℝ)) •
        (ProbabilityTheory.cond ν₁ Set.univ).convolutionPower k) 1
    by_cases h0 : ν₁ Set.univ = 0
    · have hν0 : ν₁ = 0 := Measure.measure_univ_eq_zero.mp h0
      rw [hν0, smul_zero]
      exact Measure.zero_le _
    · have hne_top : ν₁ Set.univ ≠ ⊤ := measure_ne_top ν₁ Set.univ
      have hr : ENNReal.ofReal (ν₁.real Set.univ) = ν₁ Set.univ := by
        rw [measureReal_def, ENNReal.ofReal_toReal hne_top]
      have hcond : ProbabilityTheory.cond ν₁ Set.univ = (ν₁ Set.univ)⁻¹ • ν₁ := by
        ext s hs
        rw [_root_.smul_apply, smul_eq_mul,
          ProbabilityTheory.cond_apply MeasurableSet.univ ν₁ s, Set.univ_inter]
      have hsmul : ENNReal.ofReal (Real.exp (-(ν₁.real Set.univ * (1 : ℝ))) *
            (ν₁.real Set.univ * (1 : ℝ)) ^ 1 / ((1 : ℕ).factorial : ℝ)) •
            (ProbabilityTheory.cond ν₁ Set.univ).convolutionPower 1 =
          ENNReal.ofReal (Real.exp (-ν₁.real Set.univ)) • ν₁ := by
        rw [Measure.convolutionPower_one, hcond, smul_smul]
        congr 1
        simp only [mul_one, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
        rw [ENNReal.ofReal_mul (Real.exp_pos _).le, hr, mul_assoc,
          ENNReal.mul_inv_cancel h0 hne_top, mul_one]
      rwa [← hsmul]
  let m : ℕ := multiDeg α
  have hm : 2 ≤ m := hα
  have hν₁_m : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ m) ν₁ := by
    have hμ₁_int : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖z‖ ^ 2) ^ m) μ₁ :=
      ⟨((continuous_const.add (continuous_norm.pow 2)).pow m).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ by positivity)).mpr (hμ₁_poly m)⟩
    have hc_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (Real.exp (-ν₁.real Set.univ)) :=
      ENNReal.ofReal_pos.mpr (Real.exp_pos _)
    have hc_top : ENNReal.ofReal (Real.exp (-ν₁.real Set.univ)) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hsmul_int : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖z‖ ^ 2) ^ m)
        (ENNReal.ofReal (Real.exp (-ν₁.real Set.univ)) • ν₁) := hμ₁_int.mono_measure hν₁_le
    have hν₁_poly : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖z‖ ^ 2) ^ m) ν₁ :=
      (integrable_smul_measure hc_pos.ne' hc_top).mp hsmul_int
    refine (hν₁_poly.const_mul 2).mono' (continuous_norm.pow m).aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg z) m)]
    have h1 : 1 ≤ (1 + ‖z‖ ^ 2) ^ m := one_le_pow₀ (by linarith [sq_nonneg ‖z‖])
    have h2 : ‖z‖ ^ (2 * m) ≤ (1 + ‖z‖ ^ 2) ^ m := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (sq_nonneg _) (by linarith) m
    exact (norm_pow_le_one_add_norm_pow_two_mul z m).trans (by linarith [h1, h2])
  let ν₂ := smallJumpMeasure τ.levyMeasure 1
  have hν₂_le : ν₂ ≤ τ.levyMeasure.restrict {z : EuclideanSpace ℝ (Fin n) | ‖z‖ < 1} := by
    dsimp only [ν₂]
    rw [smallJumpMeasure_def]
    split_ifs
    · exact Measure.zero_le _
    · exact le_rfl
  have hν₂_m : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ m) ν₂ := by
    have hres : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ min (1 : ℝ) (‖z‖ ^ 2))
        (τ.levyMeasure.restrict {z : EuclideanSpace ℝ (Fin n) | ‖z‖ < 1}) :=
      τ.isLevyMeasure.integrable_min_one_norm_sq.restrict
    have hs : MeasurableSet {z : EuclideanSpace ℝ (Fin n) | ‖z‖ < 1} :=
      (isOpen_lt continuous_norm continuous_const).measurableSet
    have hres_m : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ m)
        (τ.levyMeasure.restrict {z : EuclideanSpace ℝ (Fin n) | ‖z‖ < 1}) := by
      refine hres.mono' (continuous_norm.pow m).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem hs] with z hz
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg z) m)]
      have hsq : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z, (hz : ‖z‖ < 1)]
      rw [min_eq_right hsq]
      exact pow_le_pow_of_le_one (norm_nonneg z) (hz : ‖z‖ < 1).le hm
    exact hres_m.mono_measure hν₂_le
  have hτ_m : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ m) τ.levyMeasure := by
    rw [← bigJumpMeasure_add_smallJumpMeasure τ.levyMeasure 1]
    exact hν₁_m.add_measure hν₂_m
  have hmeas_of : Measurable (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → (Fin n → ℝ)) :=
    (eucEquivM n).continuous.measurable
  refine (integrable_map_measure ?_ hmeas_of.aemeasurable).mpr ?_
  · exact (continuous_finsetProd _ fun i _ ↦
      (continuous_apply i).pow (α i)).abs.aestronglyMeasurable
  · refine hτ_m.mono' (((continuous_finsetProd _ fun i _ ↦
        (continuous_apply i).pow (α i)).abs).comp (eucEquivM n).continuous).aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    dsimp only [Function.comp_def]
    rw [Real.norm_eq_abs, abs_abs]
    simpa using abs_monomial_le_norm_pow z.ofLp α

private lemma integrable_norm_pow_compoundPoissonSemigroup
    (ν₁ : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure ν₁]
    (hν₁ : ∀ k : ℕ, Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ k) ν₁)
    (k : ℕ) :
    Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ k) (compoundPoissonSemigroup ν₁ 1) := by
  by_cases hν0 : ν₁ Set.univ = 0
  · have hz : ν₁ = 0 := Measure.measure_univ_eq_zero.mp hν0
    rw [hz, compoundPoissonSemigroup_zero_measure]
    exact integrable_dirac (by simp)
  · let ω := ProbabilityTheory.cond ν₁ Set.univ
    have hprob_ω : IsProbabilityMeasure ω := ProbabilityTheory.cond_isProbabilityMeasure hν0
    have hω_eq : ω = (ν₁ Set.univ)⁻¹ • ν₁ := by
      ext s _
      rw [_root_.smul_apply, smul_eq_mul,
        ProbabilityTheory.cond_apply MeasurableSet.univ ν₁ s, Set.univ_inter]
    have hω_int : ∀ m : ℕ, Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ m) ω := fun m ↦
      hω_eq ▸ (hν₁ m).smul_measure (ENNReal.inv_ne_top.mpr hν0)
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact integrable_const (1 : ℝ)
    · have hω_mem : MemLp (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) k ω :=
        memLp_id_of_integrable_norm_pow k (hω_int k)
      let Ck : ℝ := ∫ z : EuclideanSpace ℝ (Fin n), ‖z‖ ^ k ∂ω
      have hCk_nn : 0 ≤ Ck := integral_nonneg fun z ↦ pow_nonneg (norm_nonneg z) k
      let r : ℝ := ν₁.real Set.univ
      have hr_nn : 0 ≤ r := measureReal_nonneg
      have hmeas_p : Measurable (fun z : EuclideanSpace ℝ (Fin n) ↦
          ENNReal.ofReal (‖z‖ ^ k)) :=
        (continuous_norm.pow k).measurable.ennreal_ofReal
      have hcp := compoundPoissonSemigroup_eq_sum ν₁ 1
      have hlint : ∫⁻ z : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (‖z‖ ^ k)
          ∂(compoundPoissonSemigroup ν₁ 1) < ⊤ := by
        rw [hcp, lintegral_sum_measure]
        have hterm : ∀ m : ℕ,
            ∫⁻ z : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (‖z‖ ^ k)
              ∂(ENNReal.ofReal (Real.exp (-(r * (1 : ℝ))) * (r * (1 : ℝ)) ^ m /
                (m.factorial : ℝ)) • ω.convolutionPower m) ≤
            ENNReal.ofReal ((Real.exp (-r) * (k.factorial : ℝ) * Ck) *
              ((r * Real.exp 1) ^ m / (m.factorial : ℝ))) := fun m ↦ by
          rw [lintegral_smul_measure, smul_eq_mul]
          have hmem_m : MemLp (fun z : EuclideanSpace ℝ (Fin n) ↦ z) (ENNReal.ofReal (k : ℝ))
              (ω.convolutionPower m) := by
            rw [ENNReal.ofReal_natCast]
            exact Measure.memLp_id_convolutionPower hω_mem m
          have hint_m : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ k)
              (ω.convolutionPower m) := by
            have hmem_m' : MemLp (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) k
                (ω.convolutionPower m) :=
              Measure.memLp_id_convolutionPower hω_mem m
            exact hmem_m'.integrable_norm_pow'
          have hlint_m : ∫⁻ z : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (‖z‖ ^ k)
              ∂(ω.convolutionPower m) =
              ENNReal.ofReal (∫ z : EuclideanSpace ℝ (Fin n), ‖z‖ ^ k ∂(ω.convolutionPower m)) :=
            (ofReal_integral_eq_lintegral_ofReal hint_m
              (ae_of_all _ fun z ↦ pow_nonneg (norm_nonneg z) k)).symm
          rw [hlint_m, ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hp : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          have hrpow := Measure.integral_norm_rpow_convolutionPower_le hp (by
            rwa [ENNReal.ofReal_natCast]) m
          simp only [Real.rpow_natCast] at hrpow
          have hmk : (m : ℝ) ^ k ≤ (k.factorial : ℝ) * (Real.exp 1) ^ m := by
            have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg m) (k + 1)
            have hle : (m : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (m : ℝ) :=
              (Finset.single_le_sum (fun j _ ↦ div_nonneg (pow_nonneg (Nat.cast_nonneg m) j)
                (Nat.cast_nonneg _)) (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans hsum
            have hexp : Real.exp (m : ℝ) = (Real.exp 1) ^ m := by
              rw [← Real.exp_nat_mul, mul_one]
            rw [hexp, div_le_iff₀ (by positivity)] at hle
            exact hle.trans_eq (mul_comm _ _)
          have hle_int : ∫ z : EuclideanSpace ℝ (Fin n), ‖z‖ ^ k ∂(ω.convolutionPower m) ≤
              (k.factorial : ℝ) * (Real.exp 1) ^ m * Ck :=
            hrpow.trans (mul_le_mul_of_nonneg_right hmk hCk_nn)
          have hle_prod := mul_le_mul_of_nonneg_left hle_int
            (by positivity : 0 ≤ Real.exp (-(r * 1)) * (r * 1) ^ m / (m.factorial : ℝ))
          refine hle_prod.trans_eq ?_
          simp only [mul_one, mul_pow]
          ring
        have hsum_term : Summable fun m : ℕ ↦
            (Real.exp (-r) * (k.factorial : ℝ) * Ck) *
              ((r * Real.exp 1) ^ m / (m.factorial : ℝ)) :=
          (Real.summable_pow_div_factorial (r * Real.exp 1)).mul_left _
        refine lt_of_le_of_lt (tsum_le_tsum hterm) ?_
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity) hsum_term]
        exact ENNReal.ofReal_lt_top
      exact ⟨(continuous_norm.pow k).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun z ↦ pow_nonneg (norm_nonneg z) k)).mpr
          hlint⟩

private lemma abs_exp_sub_one_sub_le {R θ : ℝ} (hR : 0 ≤ R) (hθ : |θ| ≤ R) :
    |Real.exp θ - 1 - θ| ≤ Real.exp R * θ ^ 2 := by
  have h1 : ∀ t : ℝ, |t| ≤ R → |Real.exp t - 1| ≤ Real.exp R * |t| := fun t ht ↦ by
    have heq : Real.exp t - 1 = ∫ s in (0 : ℝ)..t, Real.exp s := by
      have hid := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ Real.hasDerivAt_exp s) (Real.continuous_exp.intervalIntegrable 0 t)
      rw [Real.exp_zero] at hid
      exact hid.symm
    rw [heq, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := Real.exp R) fun s hs ↦ ?_
      ).trans_eq (by simp)
    have hs_mem : s ∈ Set.Icc (-R) R := by
      rcases Set.mem_uIoc.mp hs with ⟨h0, hst⟩ | ⟨ht0, hs0⟩
      · exact ⟨by linarith [abs_le.mp ht], hst.trans (abs_le.mp ht).2⟩
      · exact ⟨(abs_le.mp ht).1.trans ht0.le, hs0.trans hR⟩
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos s)]
    exact Real.exp_le_exp.mpr hs_mem.2
  have heq2 : Real.exp θ - 1 - θ = ∫ t in (0 : ℝ)..θ, (Real.exp t - 1) := by
    have hderiv : ∀ t : ℝ, HasDerivAt (fun x ↦ Real.exp x - 1 - x) (Real.exp t - 1) t := fun t ↦
      ((Real.hasDerivAt_exp t).sub_const (1 : ℝ)).fun_sub (hasDerivAt_id t)
    have hid := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hderiv t) ((Real.continuous_exp.sub continuous_const).intervalIntegrable 0 θ)
    simp only [Real.exp_zero, sub_self, sub_zero] at hid
    exact hid.symm
  rw [heq2, ← Real.norm_eq_abs]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := Real.exp R * |θ|)
    (a := (0 : ℝ)) (b := θ) (f := fun t ↦ Real.exp t - 1) fun t ht ↦ by
      have ht_le : |t| ≤ |θ| := by
        rcases Set.mem_uIoc.mp ht with ⟨h0, hst⟩ | ⟨ht0, hs0⟩
        · rw [abs_of_pos h0]; exact hst.trans (le_abs_self θ)
        · rw [abs_of_nonpos hs0]; exact (neg_le_abs θ).trans' (by linarith)
      rw [Real.norm_eq_abs]
      exact (h1 t (ht_le.trans hθ)).trans (mul_le_mul_of_nonneg_left ht_le (Real.exp_pos R).le)
  refine hbd.trans_eq ?_
  rw [sub_zero, mul_assoc, ← sq, sq_abs]

private lemma lintegral_exp_inner_conv
    (η₁ η₂ : Measure (EuclideanSpace ℝ (Fin n))) [SFinite η₂]
    (u : EuclideanSpace ℝ (Fin n)) :
    ∫⁻ z : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (Real.exp ⟪z, u⟫) ∂(η₁ ∗ η₂) =
      (∫⁻ x : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (Real.exp ⟪x, u⟫) ∂η₁) *
        (∫⁻ y : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (Real.exp ⟪y, u⟫) ∂η₂) := by
  have hmeas : Measurable (fun z : EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal (Real.exp ⟪z, u⟫)) :=
    (Real.continuous_exp.comp ((innerSL ℝ u).continuous.congr fun z ↦ by
      simp [innerSL_apply_apply, real_inner_comm])).measurable.ennreal_ofReal
  rw [Measure.lintegral_conv hmeas]
  have hstep : ∀ x : EuclideanSpace ℝ (Fin n),
      (∫⁻ y : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (Real.exp ⟪x + y, u⟫) ∂η₂) =
        ENNReal.ofReal (Real.exp ⟪x, u⟫) *
          ∫⁻ y : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (Real.exp ⟪y, u⟫) ∂η₂ := fun x ↦ by
    have hcon : (fun y : EuclideanSpace ℝ (Fin n) ↦ ENNReal.ofReal (Real.exp ⟪x + y, u⟫)) =
        fun y ↦ ENNReal.ofReal (Real.exp ⟪x, u⟫) * ENNReal.ofReal (Real.exp ⟪y, u⟫) :=
      funext fun y ↦ by
        rw [inner_add_left, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
    rw [hcon, lintegral_const_mul _ hmeas]
  simp_rw [hstep]
  exact lintegral_mul_const _ hmeas

private lemma lintegral_exp_inner_compoundPoissonSemigroup_eq
    (ν : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure ν]
    (hν : ∀ᵐ z ∂ν, ‖z‖ < 1) (u : EuclideanSpace ℝ (Fin n)) :
    ∫⁻ z : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (Real.exp ⟪z, u⟫)
        ∂(compoundPoissonSemigroup ν 1) =
      ENNReal.ofReal (Real.exp (∫ z : EuclideanSpace ℝ (Fin n), (Real.exp ⟪z, u⟫ - 1) ∂ν)) := by
  by_cases hν0 : ν Set.univ = 0
  · have hz : ν = 0 := Measure.measure_univ_eq_zero.mp hν0
    rw [hz, compoundPoissonSemigroup_zero_measure, lintegral_dirac]
    simp
  · let ω := ProbabilityTheory.cond ν Set.univ
    have hprob_ω : IsProbabilityMeasure ω := ProbabilityTheory.cond_isProbabilityMeasure hν0
    have hω_eq : ω = (ν Set.univ)⁻¹ • ν := by
      ext s _
      rw [_root_.smul_apply, smul_eq_mul,
        ProbabilityTheory.cond_apply MeasurableSet.univ ν s, Set.univ_inter]
    have hpow : ∀ m : ℕ,
        ∫⁻ z : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (Real.exp ⟪z, u⟫) ∂(ω.convolutionPower m) =
          (∫⁻ z : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (Real.exp ⟪z, u⟫) ∂ω) ^ m := by
      intro m
      induction m with
      | zero => simp [Measure.convolutionPower_zero]
      | succ m ih =>
        rw [Measure.convolutionPower_succ, lintegral_exp_inner_conv, ih, pow_succ]
    have hcont_exp : Continuous fun z : EuclideanSpace ℝ (Fin n) ↦ Real.exp ⟪z, u⟫ :=
      Real.continuous_exp.comp (by fun_prop)
    have hae_bd : ∀ᵐ z ∂ν, ‖Real.exp ⟪z, u⟫‖ ≤ Real.exp ‖u‖ := by
      filter_upwards [hν] with z hz
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.mpr ?_
      exact (le_abs_self _).trans ((abs_real_inner_le_norm z u).trans
        (by nlinarith [norm_nonneg u]))
    have hint_ν : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ Real.exp ⟪z, u⟫) ν :=
      Integrable.of_bound hcont_exp.aestronglyMeasurable (Real.exp ‖u‖) hae_bd
    have hint_ω : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ Real.exp ⟪z, u⟫) ω :=
      hω_eq ▸ hint_ν.smul_measure (ENNReal.inv_ne_top.mpr hν0)
    let M : ℝ := ∫ z : EuclideanSpace ℝ (Fin n), Real.exp ⟪z, u⟫ ∂ω
    have hM_nn : 0 ≤ M := integral_nonneg fun _ ↦ (Real.exp_pos _).le
    have hlint_ω : ∫⁻ z : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (Real.exp ⟪z, u⟫) ∂ω =
        ENNReal.ofReal M :=
      (ofReal_integral_eq_lintegral_ofReal hint_ω
        (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)).symm
    let r : ℝ := ν.real Set.univ
    have hr_nn : 0 ≤ r := measureReal_nonneg
    have hrM : r * M = ∫ z : EuclideanSpace ℝ (Fin n), Real.exp ⟪z, u⟫ ∂ν := by
      have hsm : M = (ν Set.univ).toReal⁻¹ * ∫ z, Real.exp ⟪z, u⟫ ∂ν := by
        dsimp only [M]
        rw [hω_eq, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
      dsimp only [r]
      rw [hsm, measureReal_def]
      have hpos : (ν Set.univ).toReal ≠ 0 :=
        ENNReal.toReal_ne_zero.mpr ⟨hν0, measure_ne_top ν Set.univ⟩
      field_simp [hpos]
    have hint_sub : ∫ z : EuclideanSpace ℝ (Fin n), (Real.exp ⟪z, u⟫ - 1) ∂ν = r * M - r := by
      rw [integral_sub hint_ν (integrable_const (1 : ℝ)), integral_const, smul_eq_mul, mul_one,
        ← hrM]
    have hcp := compoundPoissonSemigroup_eq_sum ν 1
    simp only [NNReal.coe_one, mul_one] at hcp
    rw [hcp, lintegral_sum_measure]
    have hterm_eq : ∀ m : ℕ,
        ∫⁻ z : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (Real.exp ⟪z, u⟫)
          ∂(ENNReal.ofReal (Real.exp (-r) * r ^ m / (m.factorial : ℝ)) •
            ω.convolutionPower m) =
        ENNReal.ofReal (Real.exp (-r) * ((r * M) ^ m / (m.factorial : ℝ))) := fun m ↦ by
      rw [lintegral_smul_measure, smul_eq_mul, hpow, hlint_ω, ← ENNReal.ofReal_pow hM_nn,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [mul_pow]
      ring
    rw [tsum_congr hterm_eq]
    have hsum_exp : Summable fun m : ℕ ↦ Real.exp (-r) * ((r * M) ^ m / (m.factorial : ℝ)) :=
      (Real.summable_pow_div_factorial (r * M)).mul_left _
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity) hsum_exp, tsum_mul_left,
      ← congrFun NormedSpace.exp_eq_tsum_div (r * M), ← Real.exp_eq_exp_ℝ, ← Real.exp_add,
      show -r + r * M = r * M - r by ring, ← hint_sub]

private lemma integrable_compShift_of_isFiniteMeasure (ν : Measure (EuclideanSpace ℝ (Fin n)))
    [IsFiniteMeasure ν] :
    Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ (1 / (1 + ‖z‖ ^ 2)) • z) ν := by
  refine Integrable.of_bound ?_ (1 : ℝ) (ae_of_all _ fun z ↦ ?_)
  · exact (((continuous_const.div (continuous_const.add (continuous_norm.pow 2))
      fun z ↦ (by positivity : (0 : ℝ) < 1 + ‖z‖ ^ 2).ne')).smul
      continuous_id).aestronglyMeasurable
  · rw [norm_smul, Real.norm_eq_abs, one_div, abs_inv,
      abs_of_pos (by positivity : (0 : ℝ) < 1 + ‖z‖ ^ 2), inv_mul_le_one₀ (by positivity)]
    nlinarith [sq_nonneg (‖z‖ - 1 / 2)]

private lemma integrable_exp_inner_levyKhintchineSemigroup_of_ae_norm_lt_one
    (τs : LevyTriplet n) (hτs : ∀ᵐ z ∂τs.levyMeasure, ‖z‖ < 1)
    (u : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ Real.exp ⟪z, u⟫)
      (levyKhintchineSemigroup τs 1) := by
  let s : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun k ↦
    {z : EuclideanSpace ℝ (Fin n) | (1 : ℝ) / ((k : ℝ) + 1) ≤ ‖z‖}
  let νk : ℕ → Measure (EuclideanSpace ℝ (Fin n)) := fun k ↦ τs.levyMeasure.restrict (s k)
  let ck : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦
    ∫ z : EuclideanSpace ℝ (Fin n), (1 / (1 + ‖z‖ ^ 2)) • z ∂(νk k)
  let Gk : ℕ → Measure (EuclideanSpace ℝ (Fin n)) := fun k ↦
    multivariateGaussian (τs.drift - ck k) τs.cov
  let CPk : ℕ → Measure (EuclideanSpace ℝ (Fin n)) := fun k ↦
    compoundPoissonSemigroup (νk k) 1
  let Pk : ℕ → Measure (EuclideanSpace ℝ (Fin n)) := fun k ↦ Gk k ∗ CPk k
  have hfin_ν : ∀ k : ℕ, IsFiniteMeasure (νk k) := fun k ↦
    τs.isLevyMeasure.isFiniteMeasure_restrict_norm_ge (ε := (1 : ℝ) / ((k : ℝ) + 1)) (by positivity)
  have hprob_P : ∀ k : ℕ, IsProbabilityMeasure (Pk k) := fun k ↦ by
    have := hfin_ν k
    infer_instance
  let μseq : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin n)) := fun k ↦ ⟨Pk k, hprob_P k⟩
  have hchar_P : ∀ (k : ℕ) (v : EuclideanSpace ℝ (Fin n)),
      charFun (Pk k) v =
        Complex.exp ((⟪τs.drift, v⟫ : ℂ) * Complex.I -
          (((1 / 2 : ℝ) * (v.ofLp ⬝ᵥ τs.cov.mulVec v.ofLp) : ℝ) : ℂ) +
          ∫ z in s k, levyKhintchineKernel v z ∂τs.levyMeasure) := fun k v ↦ by
    have := hfin_ν k
    have hcancel : ∫ z : EuclideanSpace ℝ (Fin n),
          (Complex.exp ((⟪z, v⟫ : ℂ) * Complex.I) - 1) ∂(νk k) =
        (∫ z : EuclideanSpace ℝ (Fin n), levyKhintchineKernel v z ∂(νk k)) +
          (((⟪ck k, v⟫ : ℝ) : ℂ) * Complex.I) := by
      have hint_ker :=
        (integrable_levyKhintchineKernel τs.isLevyMeasure v).restrict (s := s k)
      have hint_comp : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦
          (((⟪(1 / (1 + ‖z‖ ^ 2)) • z, v⟫ : ℝ) : ℂ) * Complex.I)) (νk k) := by
        refine (((innerSL ℝ v).integrable_comp
          (integrable_compShift_of_isFiniteMeasure (νk k))).ofReal.mul_const Complex.I).congr
          (ae_of_all _ fun z ↦ ?_)
        dsimp only
        rw [innerSL_apply_apply ℝ, real_inner_comm]
        rfl
      have hcon : (fun z : EuclideanSpace ℝ (Fin n) ↦
            Complex.exp ((⟪z, v⟫ : ℂ) * Complex.I) - 1) =
          fun z ↦ levyKhintchineKernel v z +
            (((⟪(1 / (1 + ‖z‖ ^ 2)) • z, v⟫ : ℝ) : ℂ) * Complex.I) := funext fun z ↦ by
        rw [levyKhintchineKernel_def, real_inner_smul_left, one_div, mul_comm (1 + ‖z‖ ^ 2)⁻¹,
          ← div_eq_mul_inv]
        ring
      rw [hcon, integral_add hint_ker hint_comp, integral_mul_const, integral_complex_ofReal]
      congr 2
      have hic : ⟪ck k, v⟫ = ∫ z, ⟪(1 / (1 + ‖z‖ ^ 2)) • z, v⟫ ∂(νk k) := by
        have h := ((innerSL ℝ v).integral_comp_comm
          (integrable_compShift_of_isFiniteMeasure (νk k))).symm
        dsimp only [ck]
        rw [real_inner_comm]
        refine h.trans (integral_congr_ae (ae_of_all _ fun z ↦ ?_))
        dsimp only
        rw [innerSL_apply_apply ℝ, real_inner_comm]
      rw [hic]
    rw [show Pk k = Gk k ∗ CPk k from rfl, charFun_conv,
      charFun_multivariateGaussian τs.cov_posSemidef, charFun_compoundPoissonSemigroup,
      ← Complex.exp_add]
    congr 1
    rw [NNReal.coe_one, Complex.ofReal_one, one_mul, hcancel, inner_sub_right,
      real_inner_comm v τs.drift, real_inner_comm v (ck k)]
    push_cast
    ring
  have htend_char : ∀ v : EuclideanSpace ℝ (Fin n),
      Tendsto (fun k : ℕ ↦ charFun (μseq k : Measure (EuclideanSpace ℝ (Fin n))) v) atTop
        (𝓝 (charFun (levyKhintchineSemigroup τs 1) v)) := fun v ↦ by
    rw [charFun_levyKhintchineSemigroup, NNReal.coe_one, Complex.ofReal_one, one_mul,
      levyKhintchineExponent_def]
    have hint_tend : Tendsto (fun k : ℕ ↦
          ∫ z in s k, levyKhintchineKernel v z ∂τs.levyMeasure) atTop
        (𝓝 (∫ z : EuclideanSpace ℝ (Fin n), levyKhintchineKernel v z ∂τs.levyMeasure)) := by
      have hmeas : ∀ k : ℕ, MeasurableSet (s k) := fun k ↦
        (isClosed_le continuous_const continuous_norm).measurableSet
      simp_rw [← integral_indicator (hmeas _)]
      refine MeasureTheory.tendsto_integral_of_dominated_convergence
        (fun z ↦ ‖levyKhintchineKernel v z‖)
        (fun k ↦ (integrable_levyKhintchineKernel τs.isLevyMeasure v).aestronglyMeasurable.indicator
          (hmeas k))
        (integrable_levyKhintchineKernel τs.isLevyMeasure v).norm
        (fun k ↦ ae_of_all _ fun z ↦ norm_indicator_le_norm_self _ _) ?_
      have hae : ∀ᵐ z ∂τs.levyMeasure, z ≠ 0 := by
        rw [ae_iff]
        simpa [not_not] using τs.isLevyMeasure.measure_singleton_zero
      filter_upwards [hae] with z hz
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hz)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop N] with k hk
      have hle : (1 : ℝ) / ((k : ℝ) + 1) ≤ ‖z‖ :=
        le_trans (one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right hk 1)) hN.le
      exact (Set.indicator_of_mem hle _).symm
    have hcont : Continuous fun w : ℂ ↦
        Complex.exp ((⟪τs.drift, v⟫ : ℂ) * Complex.I -
          (((1 / 2 : ℝ) * (v.ofLp ⬝ᵥ τs.cov.mulVec v.ofLp) : ℝ) : ℂ) + w) := by fun_prop
    refine (hcont.tendsto _).comp hint_tend |>.congr' (Eventually.of_forall fun k ↦ ?_)
    exact (hchar_P k v).symm
  have hcont0 : ContinuousAt (charFun (levyKhintchineSemigroup τs 1)) 0 := by
    have hfun : charFun (levyKhintchineSemigroup τs 1) =
        fun v ↦ Complex.exp ((1 : ℂ) * levyKhintchineExponent τs v) := by
      ext v
      exact charFun_levyKhintchineSemigroup τs 1 v
    rw [hfun]
    exact (Complex.continuous_exp.comp
      (continuous_const.mul (continuous_levyKhintchineExponent τs))).continuousAt
  obtain ⟨μ₀, ⟨hμ₀_char, hμ₀_tend⟩, _⟩ :=
    TauCeti.exists_probabilityMeasure_of_tendsto_charFun (μ := μseq) hcont0 htend_char
  have hμ₀_eq : (μ₀ : Measure (EuclideanSpace ℝ (Fin n))) = levyKhintchineSemigroup τs 1 :=
    Measure.ext_of_charFun hμ₀_char
  let Cu : ℝ := Real.exp ‖u‖ * ‖u‖ ^ 2 + ‖u‖
  let K : ℝ := ⟪τs.drift, u⟫ + (u.ofLp ⬝ᵥ τs.cov.mulVec u.ofLp) / 2 +
    Cu * ∫ z : EuclideanSpace ℝ (Fin n), min (1 : ℝ) (‖z‖ ^ 2) ∂τs.levyMeasure
  have hunif : ∀ k : ℕ,
      ∫⁻ z : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (Real.exp ⟪z, u⟫) ∂(Pk k) ≤
        ENNReal.ofReal (Real.exp K) := fun k ↦ by
    have := hfin_ν k
    have hG : ∫⁻ x : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (Real.exp ⟪x, u⟫) ∂(Gk k) =
        ENNReal.ofReal (Real.exp (⟪τs.drift - ck k, u⟫ +
          (u.ofLp ⬝ᵥ τs.cov.mulVec u.ofLp) / 2)) := by
      let Lu : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) := innerSL ℝ u
      have hLu_eq : (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.exp ⟪x, u⟫) =
          fun x ↦ Real.exp (1 * Lu x) := funext fun x ↦ by
        simp [Lu, innerSL_apply_apply, real_inner_comm]
      have hmap_g : (Gk k).map Lu =
          gaussianReal ((Gk k)[Lu]) (Var[Lu; Gk k]).toNNReal :=
        IsGaussian.map_eq_gaussianReal Lu
      have hint_G : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.exp ⟪x, u⟫) (Gk k) := by
        rw [hLu_eq]
        change Integrable ((fun t : ℝ ↦ Real.exp (1 * t)) ∘ Lu) (Gk k)
        refine (integrable_map_measure
          (Continuous.aestronglyMeasurable (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (1 * t)))
          Lu.continuous.aemeasurable).mp ?_
        rw [hmap_g]
        exact integrable_exp_mul_gaussianReal 1
      rw [← ofReal_integral_eq_lintegral_ofReal hint_G (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
      congr 1
      have hmean : (Gk k)[Lu] = ⟪τs.drift - ck k, u⟫ := by
        rw [ContinuousLinearMap.integral_comp_id_comm IsGaussian.integrable_id,
          integral_id_multivariateGaussian]
        simp [Lu, innerSL_apply_apply, real_inner_comm]
      have hvar : Var[Lu; Gk k] = u.ofLp ⬝ᵥ τs.cov.mulVec u.ofLp := by
        have hLu_fn : (Lu : EuclideanSpace ℝ (Fin n) → ℝ) = fun x ↦ ⟪u, x⟫ :=
          funext fun x ↦ innerSL_apply_apply ℝ u x
        rw [hLu_fn, ← covariance_self (by fun_prop),
          ← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id u u,
          covarianceBilin_multivariateGaussian τs.cov_posSemidef u u]
      have hvar_nn : 0 ≤ u.ofLp ⬝ᵥ τs.cov.mulVec u.ofLp :=
        τs.cov_posSemidef.dotProduct_mulVec_nonneg u.ofLp
      have hint_eq : ∫ x : EuclideanSpace ℝ (Fin n), Real.exp ⟪x, u⟫ ∂(Gk k) =
          mgf Lu (Gk k) 1 := by
        simp [mgf, Lu, innerSL_apply_apply, real_inner_comm]
      rw [hint_eq, ← mgf_id_map Lu.continuous.aemeasurable, hmap_g, mgf_id_gaussianReal, hmean,
        hvar, Real.coe_toNNReal _ hvar_nn]
      simp
    have hae_k : ∀ᵐ z ∂(νk k), ‖z‖ < 1 := ae_restrict_of_ae hτs
    have hCP := lintegral_exp_inner_compoundPoissonSemigroup_eq (νk k) hae_k u
    rw [show Pk k = Gk k ∗ CPk k from rfl, lintegral_exp_inner_conv, hG, hCP,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have hcb : ⟪τs.drift - ck k, u⟫ = ⟪τs.drift, u⟫ - ⟪ck k, u⟫ := inner_sub_left _ _ _
    have hck_int : ⟪ck k, u⟫ =
        ∫ z : EuclideanSpace ℝ (Fin n), ⟪z, u⟫ / (1 + ‖z‖ ^ 2) ∂(νk k) := by
      have hcomm := ((innerSL ℝ u).integral_comp_comm
        (integrable_compShift_of_isFiniteMeasure (νk k))).symm
      simpa [ck, innerSL_apply_apply, real_inner_comm, real_inner_smul_left,
        div_eq_mul_inv, mul_comm] using hcomm
    have hint1 : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ Real.exp ⟪z, u⟫ - 1) (νk k) := by
      refine Integrable.of_bound (by fun_prop) (Real.exp ‖u‖ + 1) ?_
      filter_upwards [hae_k] with z hz
      have hbd : |Real.exp ⟪z, u⟫| ≤ Real.exp ‖u‖ := by
        rw [abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr ((le_abs_self _).trans ((abs_real_inner_le_norm z u).trans
          (by nlinarith [norm_nonneg u])))
      rw [Real.norm_eq_abs]
      calc |Real.exp ⟪z, u⟫ - 1|
          ≤ |Real.exp ⟪z, u⟫| + |(1 : ℝ)| := abs_sub _ _
        _ ≤ Real.exp ‖u‖ + 1 := by rw [abs_one]; linarith [hbd]
    have hint2 : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦
        ⟪z, u⟫ / (1 + ‖z‖ ^ 2)) (νk k) := by
      refine Integrable.of_bound ?_ ‖u‖ ?_
      · exact (((innerSL ℝ u).continuous.congr fun z ↦ by
            simp [innerSL_apply_apply, real_inner_comm]).div
          (continuous_const.add (continuous_norm.pow 2))
          fun z ↦ (by positivity : (0 : ℝ) < 1 + ‖z‖ ^ 2).ne').aestronglyMeasurable
      filter_upwards [hae_k] with z hz
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 + ‖z‖ ^ 2)]
      have hnum : |⟪z, u⟫| ≤ ‖u‖ :=
        (abs_real_inner_le_norm z u).trans (by nlinarith [norm_nonneg u])
      exact (div_le_self (abs_nonneg _) (by linarith [sq_nonneg ‖z‖])).trans hnum
    have hdiff_eq : (∫ z, (Real.exp ⟪z, u⟫ - 1) ∂(νk k)) - ⟪ck k, u⟫ =
        ∫ z, (Real.exp ⟪z, u⟫ - 1 - ⟪z, u⟫ / (1 + ‖z‖ ^ 2)) ∂(νk k) := by
      rw [hck_int, ← integral_sub hint1 hint2]
    have hbd_int : ∫ z, (Real.exp ⟪z, u⟫ - 1 - ⟪z, u⟫ / (1 + ‖z‖ ^ 2)) ∂(νk k) ≤
        Cu * ∫ z : EuclideanSpace ℝ (Fin n), min (1 : ℝ) (‖z‖ ^ 2) ∂τs.levyMeasure := by
      have hmin_k : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ Cu * min (1 : ℝ) (‖z‖ ^ 2))
          (νk k) :=
        (τs.isLevyMeasure.integrable_min_one_norm_sq.restrict).const_mul Cu
      have hpt : ∀ᵐ z ∂(νk k),
          Real.exp ⟪z, u⟫ - 1 - ⟪z, u⟫ / (1 + ‖z‖ ^ 2) ≤ Cu * min (1 : ℝ) (‖z‖ ^ 2) := by
        filter_upwards [hae_k] with z hz
        have hiu : |⟪z, u⟫| ≤ ‖u‖ :=
          (abs_real_inner_le_norm z u).trans (by nlinarith [norm_nonneg u])
        have ht1 : Real.exp ⟪z, u⟫ - 1 - ⟪z, u⟫ ≤ Real.exp ‖u‖ * ⟪z, u⟫ ^ 2 :=
          (le_abs_self _).trans (abs_exp_sub_one_sub_le (norm_nonneg u) hiu)
        have ht1' : Real.exp ‖u‖ * ⟪z, u⟫ ^ 2 ≤ Real.exp ‖u‖ * ‖u‖ ^ 2 * ‖z‖ ^ 2 := by
          have hsq : ⟪z, u⟫ ^ 2 ≤ ‖u‖ ^ 2 * ‖z‖ ^ 2 := by
            rw [← sq_abs ⟪z, u⟫]
            exact (pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm z u) 2).trans_eq
              (by rw [mul_pow, mul_comm])
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hsq (Real.exp_pos _).le
        have hrem : ⟪z, u⟫ - ⟪z, u⟫ / (1 + ‖z‖ ^ 2) ≤ ‖u‖ * ‖z‖ ^ 2 := by
          have hden : 0 < 1 + ‖z‖ ^ 2 := by positivity
          rw [show ⟪z, u⟫ - ⟪z, u⟫ / (1 + ‖z‖ ^ 2) = ⟪z, u⟫ * (‖z‖ ^ 2 / (1 + ‖z‖ ^ 2)) by
            field_simp [hden.ne']; ring]
          refine (le_abs_self _).trans ?_
          rw [abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg _) hden.le)]
          calc |⟪z, u⟫| * (‖z‖ ^ 2 / (1 + ‖z‖ ^ 2))
              ≤ (‖z‖ * ‖u‖) * (‖z‖ ^ 2 / (1 + ‖z‖ ^ 2)) :=
                mul_le_mul_of_nonneg_right (abs_real_inner_le_norm z u)
                  (div_nonneg (sq_nonneg _) hden.le)
            _ ≤ (1 * ‖u‖) * ‖z‖ ^ 2 :=
                mul_le_mul (mul_le_mul_of_nonneg_right hz.le (norm_nonneg u))
                  (div_le_self (sq_nonneg _) (by linarith [sq_nonneg ‖z‖]))
                  (div_nonneg (sq_nonneg _) hden.le) (by positivity)
            _ = ‖u‖ * ‖z‖ ^ 2 := by ring
        have hmin_eq : min (1 : ℝ) (‖z‖ ^ 2) = ‖z‖ ^ 2 :=
          min_eq_right (by nlinarith [norm_nonneg z, (hz : ‖z‖ < 1)])
        rw [hmin_eq]
        dsimp only [Cu]
        linarith
      have hle_k : ∫ z, (Real.exp ⟪z, u⟫ - 1 - ⟪z, u⟫ / (1 + ‖z‖ ^ 2)) ∂(νk k) ≤
          ∫ z, Cu * min (1 : ℝ) (‖z‖ ^ 2) ∂(νk k) :=
        integral_mono_ae (hint1.sub hint2) hmin_k hpt
      rw [integral_const_mul] at hle_k
      refine hle_k.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact setIntegral_le_integral τs.isLevyMeasure.integrable_min_one_norm_sq
        (ae_of_all _ fun _ ↦ le_min zero_le_one (sq_nonneg _))
    dsimp only [K]
    linarith [hcb, hdiff_eq, hbd_int]
  have hbound_N : ∀ N : ℕ,
      ∫ z : EuclideanSpace ℝ (Fin n), min (N : ℝ) (Real.exp ⟪z, u⟫)
          ∂(levyKhintchineSemigroup τs 1) ≤ Real.exp K := fun N ↦ by
    let fN : BoundedContinuousFunction (EuclideanSpace ℝ (Fin n)) ℝ :=
      BoundedContinuousFunction.ofNormedAddCommGroup
      (fun z ↦ min (N : ℝ) (Real.exp ⟪z, u⟫))
      (continuous_const.min (Real.continuous_exp.comp (by fun_prop))) N fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (Nat.cast_nonneg N) (Real.exp_pos _).le)]
        exact min_le_left _ _
    have hfN_eq : ∀ z, fN z = min (N : ℝ) (Real.exp ⟪z, u⟫) := fun _ ↦ rfl
    have htend_N := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ₀_tend) fN
    rw [hμ₀_eq] at htend_N
    refine le_of_tendsto' htend_N fun k ↦ ?_
    change ∫ z : EuclideanSpace ℝ (Fin n), fN z ∂(Pk k) ≤ Real.exp K
    have hfN_nn : 0 ≤ᵐ[Pk k] fun z ↦ fN z :=
      ae_of_all _ fun z ↦ le_min (Nat.cast_nonneg N) (Real.exp_pos _).le
    rw [integral_eq_lintegral_of_nonneg_ae hfN_nn fN.continuous.aestronglyMeasurable,
      ← ENNReal.toReal_ofReal (Real.exp_pos K).le]
    refine ENNReal.toReal_mono ENNReal.ofReal_ne_top ((lintegral_mono fun z ↦ ?_).trans (hunif k))
    exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
  have hlint_fin : ∫⁻ z : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (Real.exp ⟪z, u⟫)
      ∂(levyKhintchineSemigroup τs 1) < ⊤ := by
    have hsup : ∫⁻ z : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (Real.exp ⟪z, u⟫)
          ∂(levyKhintchineSemigroup τs 1) ≤
        ⨆ N : ℕ, ∫⁻ z : EuclideanSpace ℝ (Fin n),
          ENNReal.ofReal (min (N : ℝ) (Real.exp ⟪z, u⟫)) ∂(levyKhintchineSemigroup τs 1) := by
      rw [← lintegral_iSup]
      · refine lintegral_mono fun z ↦ ?_
        obtain ⟨N, hN⟩ := exists_nat_ge (Real.exp ⟪z, u⟫)
        exact le_iSup_of_le N (ENNReal.ofReal_le_ofReal (by rw [min_eq_right hN]))
      · exact fun N ↦ (continuous_const.min (Real.continuous_exp.comp
          (by fun_prop))).measurable.ennreal_ofReal
      · intro a b hab z
        exact ENNReal.ofReal_le_ofReal (min_le_min_right _ (Nat.cast_le.mpr hab))
    refine lt_of_le_of_lt hsup (lt_of_le_of_lt (iSup_le fun N ↦ ?_)
      (ENNReal.ofReal_lt_top (r := Real.exp K)))
    have hint_N : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦
        min (N : ℝ) (Real.exp ⟪z, u⟫)) (levyKhintchineSemigroup τs 1) := by
      refine Integrable.of_bound (continuous_const.min (Real.continuous_exp.comp
        (by fun_prop))).aestronglyMeasurable N (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (Nat.cast_nonneg N) (Real.exp_pos _).le)]
      exact min_le_left _ _
    rw [← ofReal_integral_eq_lintegral_ofReal hint_N
      (ae_of_all _ fun z ↦ le_min (Nat.cast_nonneg N) (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal (hbound_N N)
  exact ⟨(Real.continuous_exp.comp (by fun_prop)).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)).mpr hlint_fin⟩

private lemma integrable_norm_pow_smallJump_levyKhintchineSemigroup (τs : LevyTriplet n)
    (hτs : ∀ᵐ z ∂τs.levyMeasure, ‖z‖ < 1) (k : ℕ) :
    Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ k)
      (levyKhintchineSemigroup τs 1) := by
  let μ₂ := levyKhintchineSemigroup τs 1
  have hcoord : ∀ (i : Fin n) (m : ℕ),
      Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ |z i| ^ m) μ₂ :=
    fun i m ↦ by
      have hpos := integrable_exp_inner_levyKhintchineSemigroup_of_ae_norm_lt_one τs hτs
        (EuclideanSpace.single i 1)
      have hneg := integrable_exp_inner_levyKhintchineSemigroup_of_ae_norm_lt_one τs hτs
        (-(EuclideanSpace.single i 1))
      have hpos' : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦
          Real.exp ((1 : ℝ) * (z i))) μ₂ := hpos.congr (ae_of_all _ fun z ↦ by
        simp [EuclideanSpace.inner_single_right])
      have hneg' : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦
          Real.exp ((-(1 : ℝ)) * (z i))) μ₂ := hneg.congr (ae_of_all _ fun z ↦ by
        simp [inner_neg_right, EuclideanSpace.inner_single_right])
      exact ProbabilityTheory.integrable_pow_abs_of_integrable_exp_mul one_ne_zero hpos' hneg' m
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact integrable_const (1 : ℝ)
  · have heven : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ (2 * k)) μ₂ := by
      have hsum_int : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦
          (n : ℝ) ^ k * ∑ i : Fin n, |z i| ^ (2 * k)) μ₂ :=
        (integrable_finsetSum Finset.univ fun i _ ↦ hcoord i (2 * k)).const_mul _
      refine hsum_int.mono' (continuous_norm.pow (2 * k)).aestronglyMeasurable
        (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg z) _), pow_mul,
        EuclideanSpace.norm_sq_eq]
      have hsq : ∑ i : Fin n, ‖z i‖ ^ 2 ≤ (n : ℝ) * 0 + ∑ i : Fin n, z.ofLp i ^ 2 := by
        simp [Real.norm_eq_abs, sq_abs]
      have heq : (∑ i : Fin n, ‖z i‖ ^ 2) ^ k = (∑ i : Fin n, z.ofLp i ^ 2) ^ k := by
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
      rw [heq]
      refine (sum_sq_pow_le_card_pow_sum k hk z.ofLp).trans (mul_le_mul_of_nonneg_left ?_
        (pow_nonneg (Nat.cast_nonneg n) k))
      exact Finset.sum_le_sum fun i _ ↦ by rw [← abs_pow]; exact le_abs_self _
    refine ((integrable_const (1 : ℝ)).add heven).mono' (continuous_norm.pow k).aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg z) k)]
    exact norm_pow_le_one_add_norm_pow_two_mul z k

/-- **Backward all-moments existence `(ii) → (i)`**: if every monomial of total degree $\ge 2$ is
integrable in absolute value under `τ.levyMeasure.map WithLp.ofLp`, then `(levyKhintchineSemigroup τ
1).map WithLp.ofLp` is a probability measure admitting finite polynomial moments of all orders. -/
theorem integrable_monomials_fromLp_levyKhintchineSemigroup (τ : LevyTriplet n)
    (hτ : ∀ α : Fin n →₀ ℕ, 2 ≤ multiDeg α →
      Integrable (fun x : Fin n → ℝ ↦ |∏ i : Fin n, x i ^ α i|)
        (τ.levyMeasure.map WithLp.ofLp)) :
    IsProbabilityMeasure ((levyKhintchineSemigroup τ 1).map WithLp.ofLp) ∧
      ∀ α : Fin n →₀ ℕ, Integrable (fun x : Fin n → ℝ ↦ ∏ i : Fin n, x i ^ α i)
        ((levyKhintchineSemigroup τ 1).map WithLp.ofLp) := by
  have hmeas_of : Measurable (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → (Fin n → ℝ)) :=
    (eucEquivM n).continuous.measurable
  have hprob : IsProbabilityMeasure ((levyKhintchineSemigroup τ 1).map WithLp.ofLp) :=
    (Measure.isProbabilityMeasure_map_iff hmeas_of.aemeasurable).mpr inferInstance
  let ν₁ := bigJumpMeasure τ.levyMeasure 1
  have : IsFiniteMeasure ν₁ := isFiniteMeasure_bigJumpMeasure τ.isLevyMeasure one_pos
  have hτ_norm : ∀ m : ℕ, 2 ≤ m →
      Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ m) τ.levyMeasure := fun m hm ↦ by
    have hnorm := integrable_norm_pow_of_ge_two_integrable_abs_monomials hτ hm
    exact (integrable_map_measure
      ((continuous_norm.pow m).comp (eucEquivM n).symm.continuous).aestronglyMeasurable
      hmeas_of.aemeasurable).mp (hnorm.congr (ae_of_all _ fun x ↦ by simp))
  have hν₁_norm : ∀ k : ℕ, Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ k) ν₁ := fun k ↦ by
    have hle : ν₁ ≤ τ.levyMeasure := by
      dsimp only [ν₁]
      rw [bigJumpMeasure_def]
      split_ifs
      · exact le_rfl
      · exact Measure.restrict_le_self
    have hk2 : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ 1 + ‖z‖ ^ (k + 2)) ν₁ :=
      (integrable_const (1 : ℝ)).add ((hτ_norm (k + 2) (by omega)).mono_measure hle)
    refine hk2.mono' (continuous_norm.pow k).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg z) k)]
    by_cases hz : ‖z‖ ≤ 1
    · exact (pow_le_one₀ (norm_nonneg z) hz).trans
        (le_add_of_nonneg_right (pow_nonneg (norm_nonneg z) _))
    · exact (pow_le_pow_right₀ (not_le.mp hz).le (by omega)).trans
        (le_add_of_nonneg_left zero_le_one)
  have hμ₁_norm : ∀ k : ℕ, Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ k)
      (compoundPoissonSemigroup ν₁ 1) :=
    integrable_norm_pow_compoundPoissonSemigroup ν₁ hν₁_norm
  let τs := τ.smallJump 1
  have hτs_ae : ∀ᵐ z ∂τs.levyMeasure, ‖z‖ < 1 := by
    dsimp only [τs]
    rw [LevyTriplet.smallJump_levyMeasure, smallJumpMeasure_def]
    split_ifs
    · simp
    · exact ae_restrict_mem (isOpen_lt continuous_norm continuous_const).measurableSet
  have hμ₂_norm : ∀ k : ℕ, Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ k)
      (levyKhintchineSemigroup τs 1) :=
    integrable_norm_pow_smallJump_levyKhintchineSemigroup τs hτs_ae
  have hE_norm : ∀ k : ℕ, Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ k)
      (levyKhintchineSemigroup τ 1) := fun k ↦ by
    rw [levyKhintchineSemigroup_eq_conv_bigJump τ one_pos 1]
    let μ₁ := compoundPoissonSemigroup ν₁ 1
    let μ₂ := levyKhintchineSemigroup τs 1
    have hmeas_k : Measurable (fun z : EuclideanSpace ℝ (Fin n) ↦ ENNReal.ofReal (‖z‖ ^ k)) :=
      (continuous_norm.pow k).measurable.ennreal_ofReal
    have hlint : ∫⁻ z : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (‖z‖ ^ k) ∂(μ₁ ∗ μ₂) < ⊤ := by
      rw [Measure.lintegral_conv hmeas_k]
      have hbound : ∀ x y : EuclideanSpace ℝ (Fin n),
          ENNReal.ofReal (‖x + y‖ ^ k) ≤
            ENNReal.ofReal ((2 : ℝ) ^ k) *
              (ENNReal.ofReal (‖x‖ ^ k) + ENNReal.ofReal (‖y‖ ^ k)) := fun x y ↦ by
        rw [← ENNReal.ofReal_add (pow_nonneg (norm_nonneg x) k) (pow_nonneg (norm_nonneg y) k),
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have htri : ‖x + y‖ ≤ 2 * max ‖x‖ ‖y‖ :=
          (norm_add_le x y).trans (by linarith [le_max_left ‖x‖ ‖y‖, le_max_right ‖x‖ ‖y‖])
        calc ‖x + y‖ ^ k
            ≤ (2 * max ‖x‖ ‖y‖) ^ k := pow_le_pow_left₀ (norm_nonneg _) htri k
          _ = 2 ^ k * (max ‖x‖ ‖y‖) ^ k := mul_pow _ _ _
          _ ≤ 2 ^ k * (‖x‖ ^ k + ‖y‖ ^ k) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rcases le_total ‖x‖ ‖y‖ with h | h
              · rw [max_eq_right h]; exact le_add_of_nonneg_left (pow_nonneg (norm_nonneg x) k)
              · rw [max_eq_left h]; exact le_add_of_nonneg_right (pow_nonneg (norm_nonneg y) k)
      have h1 : (∫⁻ x : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (‖x‖ ^ k) ∂μ₁) < ⊤ :=
        (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x ↦ pow_nonneg (norm_nonneg x) k)).mp
          (hμ₁_norm k).2
      have h2 : (∫⁻ y : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (‖y‖ ^ k) ∂μ₂) < ⊤ :=
        (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y ↦ pow_nonneg (norm_nonneg y) k)).mp
          (hμ₂_norm k).2
      have hstep : ∀ x : EuclideanSpace ℝ (Fin n),
          (∫⁻ y : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (‖x + y‖ ^ k) ∂μ₂) ≤
            ENNReal.ofReal ((2 : ℝ) ^ k) *
              (ENNReal.ofReal (‖x‖ ^ k) * μ₂ Set.univ +
                ∫⁻ y : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (‖y‖ ^ k) ∂μ₂) := fun x ↦ by
        refine (lintegral_mono fun y ↦ hbound x y).trans ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_left' aemeasurable_const, lintegral_const]
      refine lt_of_le_of_lt (lintegral_mono hstep) ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_add_right' _ aemeasurable_const,
        lintegral_mul_const' _ _ (measure_ne_top μ₂ Set.univ), lintegral_const]
      simp only [measure_univ, mul_one]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨h1, h2⟩)
    exact ⟨(continuous_norm.pow k).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun z ↦ pow_nonneg (norm_nonneg z) k)).mpr hlint⟩
  refine ⟨hprob, fun α ↦ ?_⟩
  refine (integrable_map_measure
    (continuous_finsetProd _ fun i _ ↦ (continuous_apply i).pow (α i)).aestronglyMeasurable
    hmeas_of.aemeasurable).mpr ?_
  refine (hE_norm (multiDeg α)).mono'
    ((continuous_finsetProd _ fun i _ ↦ (continuous_apply i).pow (α i)).comp
      (eucEquivM n).continuous).aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  dsimp only [Function.comp_def]
  rw [Real.norm_eq_abs]
  simpa using abs_monomial_le_norm_pow z.ofLp α

end BigJumpSmallJumpMoments

end Papers.arxiv_2602_10926
end
