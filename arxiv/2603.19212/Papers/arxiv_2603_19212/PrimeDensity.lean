module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy Schlitt, "Multiplication Tables for
   Integers with Restricted Prime Factors", arXiv:2603.19212v2, https://arxiv.org/abs/2603.19212.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.EulerProduct.MeisselMertens
public import Mathlib.Data.Nat.Prime.Nth
public import Papers.arxiv_2603_19212.Defs

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ClassicalPNT
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.InvLog
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.PrimeCounting
import TauCeti.Analysis.SpecialFunctions.LogIntegral

/-!
# Prime Reciprocal Sums and Prime Density Witnesses

Formalizes Lemma 2.1 of Jeremy Schlitt, *Multiplication tables for
integers with restricted prime factors* (`arXiv:2603.19212v2`), sharp interval and complement prime
reciprocal estimates, and genuine `HasPrimeDensity` witnesses from the classical PNT.

## Main declarations

- `primeRecipSumIn`, `primeRecipSumIn_def`, `primeRecipSumIn_nonneg`, `primeRecipSumIn_mono`,
  `primeCountIn_eq_card_filter`, `primeCountIn_mono`, `primeRecipSumIn_sub_eq_sum_Ioc`
- `primeDensityError`, `primeDensityConst`, `abs_primeDensityConst_le`,
  `abs_primeRecipSumIn_sub_le`
- `abs_sum_inv_primes_in_Ioc_sub_le`, `abs_sum_inv_primes_in_Ioc_sub_div_log_le`,
  `abs_sum_inv_primes_in_Ioc_four_mul_sub_le`, `abs_sum_inv_primes_notMem_sub_le`
- `hasPrimeDensity_allPrimes`, `two_mem_nthPrime_mul`, `hasPrimeDensity_nthPrime_mul`

## Source correspondence

`MTP_arxiv_v1.tex` (`arXiv:2603.19212v2`):
- `\label{defining Q}` (Lemma 2.1): `primeRecipSumIn`, `primeDensityError`, `primeDensityConst`,
  `abs_primeDensityConst_le`, `abs_primeRecipSumIn_sub_le`

## Formalization Notes

In the proof of Lemma 2.1 (`MTP_arxiv_v1.tex`, lines 298 and 303), Stieltjes integration of
`π_Q(t) = δ t / log t + E_Q(t)` omits `-δ ∫_2^x dt / (t (log t)^2) = -δ / log 2 + δ / log x`,
which cancels `-E_Q(2⁻) / 2 = δ / log 2`. The exact limit constant is
`∫_2^∞ E_Q(t) / t^2 dt - δ log log 2`, and the statement of Lemma 2.1 holds unmodified.
-/

@[expose] public section

namespace Papers.arxiv_2603_19212

open MeasureTheory Set Finset

/-! ### Prime Reciprocal Sums and Counting Bridges -/

/-- Sum of reciprocals `∑_{p ∈ Q, 1 ≤ p ≤ x} 1 / p`. -/
noncomputable def primeRecipSumIn (Q : Set ℕ) (x : ℝ) : ℝ :=
  ∑ p ∈ @Finset.filter ℕ (· ∈ Q) (Classical.decPred _) (Finset.Icc 1 ⌊x⌋₊), (1 : ℝ) / (p : ℝ)

/-- Definitional unfolding of `primeRecipSumIn` for any `DecidablePred (· ∈ Q)`. -/
lemma primeRecipSumIn_def (Q : Set ℕ) (x : ℝ) [DecidablePred (· ∈ Q)] :
    primeRecipSumIn Q x =
      ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (· ∈ Q), (1 : ℝ) / (p : ℝ) := by
  unfold primeRecipSumIn; congr 1; ext p; simp

/-- `primeRecipSumIn Q x` is nonnegative for every `Q` and `x`. -/
lemma primeRecipSumIn_nonneg (Q : Set ℕ) (x : ℝ) : 0 ≤ primeRecipSumIn Q x :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

/-- `primeRecipSumIn Q` is monotone in the upper cutoff `x`. -/
lemma primeRecipSumIn_mono (Q : Set ℕ) : Monotone (primeRecipSumIn Q) := by
  classical
  intro x y hxy
  rw [primeRecipSumIn_def, primeRecipSumIn_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right (Nat.floor_mono hxy)))
    fun _ _ _ ↦ by positivity

/-- Bridge between the `Set.ncard`-based `primeCountIn Q x` and the filtered `Finset.Icc` card. -/
lemma primeCountIn_eq_card_filter (Q : Set ℕ) (x : ℝ) [DecidablePred (· ∈ Q)] :
    primeCountIn Q x = ((Finset.Icc 1 ⌊x⌋₊).filter (· ∈ Q)).card := by
  rw [primeCountIn_def, ← Set.ncard_coe_finset]
  congr 1; ext p
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨fun ⟨hpQ, hp1, hpx⟩ ↦ ⟨⟨hp1, (Nat.le_floor_iff ?_).mpr hpx⟩, hpQ⟩,
    fun ⟨⟨hp1, hpfl⟩, hpQ⟩ ↦ ⟨hpQ, hp1, (Nat.cast_le.mpr hpfl).trans (Nat.floor_le ?_)⟩⟩
  · linarith [(Nat.one_le_cast (α := ℝ)).mpr hp1]
  · by_contra hlt; push Not at hlt; rw [Nat.floor_of_nonpos hlt.le] at hpfl; omega

/-- `primeCountIn Q` is monotone in the upper cutoff `x`. -/
lemma primeCountIn_mono (Q : Set ℕ) : Monotone (primeCountIn Q) := by
  classical
  intro _ _ hxy
  rw [primeCountIn_eq_card_filter, primeCountIn_eq_card_filter]
  exact Finset.card_le_card
    (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right (Nat.floor_mono hxy)))

/-- Difference of `primeRecipSumIn` over `A ≤ B` as a sum over `Finset.Ioc ⌊A⌋₊ ⌊B⌋₊`. -/
lemma primeRecipSumIn_sub_eq_sum_Ioc (Q : Set ℕ) [DecidablePred (· ∈ Q)] {A B : ℝ} (hAB : A ≤ B) :
    primeRecipSumIn Q B - primeRecipSumIn Q A =
      ∑ p ∈ (Finset.Ioc ⌊A⌋₊ ⌊B⌋₊).filter (· ∈ Q), (1 : ℝ) / (p : ℝ) := by
  have hfl : ⌊A⌋₊ ≤ ⌊B⌋₊ := Nat.floor_mono hAB
  have hunion : (Finset.Icc 1 ⌊B⌋₊).filter (· ∈ Q) =
      (Finset.Icc 1 ⌊A⌋₊).filter (· ∈ Q) ∪ (Finset.Ioc ⌊A⌋₊ ⌊B⌋₊).filter (· ∈ Q) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
    refine ⟨fun ⟨⟨hp1, hpB⟩, hpQ⟩ ↦ (le_or_gt p ⌊A⌋₊).imp (fun h ↦ ⟨⟨hp1, h⟩, hpQ⟩)
      (fun h ↦ ⟨⟨h, hpB⟩, hpQ⟩), fun h ↦ h.elim (fun ⟨⟨hp1, hpA⟩, hpQ⟩ ↦
        ⟨⟨hp1, hpA.trans hfl⟩, hpQ⟩) (fun ⟨⟨hpA, hpB⟩, hpQ⟩ ↦ ⟨⟨by omega, hpB⟩, hpQ⟩)⟩
  have hdisj : Disjoint ((Finset.Icc 1 ⌊A⌋₊).filter (· ∈ Q))
      ((Finset.Ioc ⌊A⌋₊ ⌊B⌋₊).filter (· ∈ Q)) :=
    Finset.disjoint_left.mpr fun p h1 h2 ↦ by
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
  rw [primeRecipSumIn_def, primeRecipSumIn_def, hunion, Finset.sum_union hdisj, add_sub_cancel_left]

/-! ### Prime Density Error, Constant, and Lemma 2.1 -/

/-- Prime counting error term `E_Q(t) = π_Q(t) - δ t / log t` (eq. (2.2)). -/
noncomputable def primeDensityError (Q : Set ℕ) (δ t : ℝ) : ℝ :=
  (primeCountIn Q t : ℝ) - δ * t / Real.log t

/-- Definitional unfolding of `primeDensityError`. -/
lemma primeDensityError_def (Q : Set ℕ) (δ t : ℝ) :
    primeDensityError Q δ t = (primeCountIn Q t : ℝ) - δ * t / Real.log t := rfl

/-- The asymptotic constant `C(Q) = ∫_2^∞ E_Q(t) / t^2 dt - δ log log 2` in Lemma 2.1, equal to
`lim_{x → ∞} (∑_{p ∈ Q, p ≤ x} 1 / p - δ log log x)`. -/
noncomputable def primeDensityConst (Q : Set ℕ) (δ : ℝ) : ℝ :=
  (∫ t in Set.Ioi (2 : ℝ), primeDensityError Q δ t / t ^ 2) - δ * Real.log (Real.log 2)

/-- Definitional unfolding of `primeDensityConst`. -/
lemma primeDensityConst_def (Q : Set ℕ) (δ : ℝ) :
    primeDensityConst Q δ =
      (∫ t in Set.Ioi (2 : ℝ), primeDensityError Q δ t / t ^ 2) -
        δ * Real.log (Real.log 2) := rfl

private lemma log_two_gt_half : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]

private lemma abs_log_log_two_le_one : |Real.log (Real.log 2)| ≤ 1 := by
  have hl1 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hlow : -Real.log 2 < Real.log (Real.log 2) := by
    rw [← Real.log_inv]
    exact Real.log_lt_log (by norm_num) (by simpa [one_div] using log_two_gt_half)
  have hhi : Real.log (Real.log 2) < 0 := by
    rw [← Real.log_one]; exact Real.log_lt_log (Real.log_pos one_lt_two) hl1
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma primeRecipSumIn_eq_div_add_integral {Q : Set ℕ} (hprime : ∀ p ∈ Q, p.Prime)
    (x : ℝ) :
    primeRecipSumIn Q x =
      (primeCountIn Q x : ℝ) / x +
        ∫ t in Set.Ioc (2 : ℝ) x, (primeCountIn Q t : ℝ) / t ^ 2 := by
  classical
  let c : ℕ → ℝ := fun n ↦ if n ∈ Q then 1 else 0
  have hc0 : c 0 = 0 := ite_eq_right_iff.mpr fun h0 ↦ absurd (hprime 0 h0) Nat.not_prime_zero
  have hc1 : c 1 = 0 := ite_eq_right_iff.mpr fun h1 ↦ absurd (hprime 1 h1) Nat.not_prime_one
  have hIoc (n : ℕ) : Finset.Ioc 0 n = Finset.Icc 1 n := by ext k; simp; omega
  have hc_sum (t : ℝ) : ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k = (primeCountIn Q t : ℝ) := by
    rw [Finset.Icc_eq_cons_Ioc (Nat.zero_le _), Finset.sum_cons, hc0, zero_add, hIoc,
      primeCountIn_eq_card_filter, ← Finset.sum_filter]; simp [Finset.sum_const]
  have hf_deriv : ∀ t ∈ Set.Icc (2 : ℝ) x, HasDerivAt (fun u : ℝ ↦ u⁻¹) (-(t ^ 2)⁻¹) t :=
    fun t ht ↦ hasDerivAt_inv (by linarith [ht.1] : t ≠ 0)
  have hf_int : IntegrableOn (deriv (fun u : ℝ ↦ u⁻¹)) (Set.Icc 2 x) :=
    (((continuousOn_id.pow 2).inv₀ fun t (ht : t ∈ Set.Icc 2 x) ↦
      (sq_pos_of_pos (by linarith [ht.1] : (0 : ℝ) < t)).ne').neg).integrableOn_Icc.congr_fun
      (fun t ht ↦ ((hf_deriv t ht).deriv).symm) measurableSet_Icc
  have habel := sum_mul_eq_sub_integral_mul₁ c hc0 hc1 x
    (fun t ht ↦ (hf_deriv t ht).differentiableAt) hf_int
  have hlhs : ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, (k : ℝ)⁻¹ * c k = primeRecipSumIn Q x := by
    rw [Finset.Icc_eq_cons_Ioc (Nat.zero_le _), Finset.sum_cons, hc0, mul_zero, zero_add, hIoc,
      primeRecipSumIn_def, Finset.sum_filter]
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [c, one_div]; split_ifs <;> ring
  have hint_eq : ∫ t in Set.Ioc (2 : ℝ) x, deriv (fun u : ℝ ↦ u⁻¹) t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k
      = -∫ t in Set.Ioc (2 : ℝ) x, (primeCountIn Q t : ℝ) / t ^ 2 := by
    rw [← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
      rw [(hf_deriv t (Set.Ioc_subset_Icc_self ht)).deriv, hc_sum]; ring
  rw [hlhs, hc_sum, hint_eq, sub_neg_eq_add] at habel
  simpa only [inv_mul_eq_div] using habel

private lemma abs_primeDensityError_div_le {Q : Set ℕ} {δ κ t : ℝ}
    (hQ : HasPrimeDensity Q δ κ) (ht : 2 ≤ t) :
    |primeDensityError Q δ t / t| ≤ κ / (Real.log t) ^ 2 := by
  have ht0 : 0 < t := by linarith
  rw [abs_div, abs_of_pos ht0]
  exact (div_le_div_of_nonneg_right (hQ.2.2.2.2 t ht) ht0.le).trans_eq (by field_simp [ht0.ne'])

private lemma norm_primeDensityError_div_sq_le {Q : Set ℕ} {δ κ t : ℝ}
    (hQ : HasPrimeDensity Q δ κ) (ht : 2 ≤ t) :
    ‖primeDensityError Q δ t / t ^ 2‖ ≤ κ * (t⁻¹ / Real.log t ^ 2) := by
  have ht0 : 0 < t := by linarith
  have hlog : 0 < Real.log t := Real.log_pos (one_lt_two.trans_le ht)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos ht0)]
  exact (div_le_div_of_nonneg_right (hQ.2.2.2.2 t ht) (sq_nonneg t)).trans_eq
    (by field_simp [ht0.ne', hlog.ne'])

private lemma integrableOn_primeDensityError_div_sq {Q : Set ℕ} {δ κ a : ℝ}
    (hQ : HasPrimeDensity Q δ κ) (ha : 2 ≤ a) :
    IntegrableOn (fun t : ℝ ↦ primeDensityError Q δ t / t ^ 2) (Set.Ioi a) := by
  have hm : Measurable (fun t : ℝ ↦ primeDensityError Q δ t / t ^ 2) :=
    (((Nat.mono_cast.comp (primeCountIn_mono Q)).measurable.sub
      ((measurable_const.mul measurable_id).div Real.measurable_log)).div
      (measurable_id.pow_const 2))
  exact ((integrableOn_inv_div_log_sq_Ioi (one_lt_two.trans_le ha)).const_mul κ).mono'
    hm.aestronglyMeasurable.restrict ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht : a < t) ↦
      norm_primeDensityError_div_sq_le hQ (ha.trans ht.le))

private lemma abs_integral_primeDensityError_div_sq_Ioi_le {Q : Set ℕ} {δ κ a : ℝ}
    (hQ : HasPrimeDensity Q δ κ) (ha : 2 ≤ a) :
    |∫ t in Set.Ioi a, primeDensityError Q δ t / t ^ 2| ≤ κ / Real.log a := by
  rw [← Real.norm_eq_abs, div_eq_mul_inv,
    ← integral_inv_div_log_sq_Ioi (one_lt_two.trans_le ha), ← integral_const_mul]
  exact norm_integral_le_of_norm_le
    ((integrableOn_inv_div_log_sq_Ioi (one_lt_two.trans_le ha)).const_mul κ)
    ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht : a < t) ↦
      norm_primeDensityError_div_sq_le hQ (ha.trans ht.le))

private lemma primeRecipSumIn_eq_main_add_integral {Q : Set ℕ} {δ κ x : ℝ}
    (hQ : HasPrimeDensity Q δ κ) (hx : 2 ≤ x) :
    primeRecipSumIn Q x =
      δ * Real.log (Real.log x) - δ * Real.log (Real.log 2) +
        δ / Real.log x + primeDensityError Q δ x / x +
        ∫ t in Set.Ioc (2 : ℝ) x, primeDensityError Q δ t / t ^ 2 := by
  have hterm : (primeCountIn Q x : ℝ) / x = δ / Real.log x + primeDensityError Q δ x / x := by
    rw [primeDensityError_def]; field_simp [(by linarith : x ≠ 0)]; ring
  have hmain_int : IntegrableOn (fun t : ℝ ↦ δ * (t⁻¹ / Real.log t)) (Set.Ioc 2 x) := by
    have hcont : ContinuousOn (fun t : ℝ ↦ t⁻¹ / Real.log t) (Set.Icc 2 x) := by
      simpa only [pow_one] using (TauCeti.Real.continuousOn_inv_div_log_pow 1).mono
        fun t (ht : t ∈ Set.Icc 2 x) ↦ one_lt_two.trans_le ht.1
    exact (hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).const_mul δ
  have herr_int : IntegrableOn (fun t : ℝ ↦ primeDensityError Q δ t / t ^ 2) (Set.Ioc 2 x) :=
    (integrableOn_primeDensityError_div_sq hQ le_rfl).mono_set Set.Ioc_subset_Ioi_self
  have hsplit : ∫ t in Set.Ioc (2 : ℝ) x, (primeCountIn Q t : ℝ) / t ^ 2 =
      δ * (Real.log (Real.log x) - Real.log (Real.log 2)) +
        ∫ t in Set.Ioc (2 : ℝ) x, primeDensityError Q δ t / t ^ 2 := by
    rw [← integral_inv_div_log one_lt_two (one_lt_two.trans_le hx),
      intervalIntegral.integral_of_le hx, ← integral_const_mul, ← integral_add hmain_int herr_int]
    exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
      rw [primeDensityError_def]; field_simp [(by linarith [ht.1] : t ≠ 0)]; ring
  rw [primeRecipSumIn_eq_div_add_integral hQ.1 x, hterm, hsplit]; ring

/-- Lemma 2.1 (constant bound): `|C(Q)| ≤ 3 κ`. -/
theorem abs_primeDensityConst_le {Q : Set ℕ} {δ κ : ℝ} (hQ : HasPrimeDensity Q δ κ) :
    |primeDensityConst Q δ| ≤ 3 * κ := by
  have hκ2 : 2 ≤ κ := hQ.2.2.2.1
  have hint : |∫ t in Set.Ioi (2 : ℝ), primeDensityError Q δ t / t ^ 2| ≤ 2 * κ :=
    (abs_integral_primeDensityError_div_sq_Ioi_le hQ le_rfl).trans <|
      (div_le_div_of_nonneg_left (by linarith : 0 ≤ κ) (by norm_num : (0 : ℝ) < 1 / 2)
        log_two_gt_half.le).trans_eq (by ring)
  have hlog : |δ * Real.log (Real.log 2)| ≤ κ := by
    rw [abs_mul, abs_of_pos hQ.2.1]
    nlinarith [abs_log_log_two_le_one, abs_nonneg (Real.log (Real.log 2)), hQ.2.1, hQ.2.2.1]
  rw [primeDensityConst_def]; exact (abs_sub _ _).trans (by linarith)

/-- **Lemma 2.1**: for `HasPrimeDensity Q δ κ` and `2 ≤ x`,
`|∑_{p ∈ Q, p ≤ x} 1 / p - (δ log log x + C(Q))| ≤ 4 κ / log x`. -/
theorem abs_primeRecipSumIn_sub_le {Q : Set ℕ} {δ κ x : ℝ}
    (hQ : HasPrimeDensity Q δ κ) (hx : 2 ≤ x) :
    |primeRecipSumIn Q x - (δ * Real.log (Real.log x) + primeDensityConst Q δ)| ≤
      4 * κ / Real.log x := by
  have hκ0 : 0 ≤ κ := by linarith [hQ.2.2.2.1]
  have hlogx : 0 < Real.log x := Real.log_pos (one_lt_two.trans_le hx)
  have hlog2x : (1 / 2 : ℝ) < Real.log x := log_two_gt_half.trans_le (Real.log_le_log two_pos hx)
  have hsplit : ∫ t in Set.Ioc (2 : ℝ) x, primeDensityError Q δ t / t ^ 2 =
      (∫ t in Set.Ioi (2 : ℝ), primeDensityError Q δ t / t ^ 2) -
        ∫ t in Set.Ioi x, primeDensityError Q δ t / t ^ 2 := by
    have h1 : IntegrableOn (fun t : ℝ ↦ primeDensityError Q δ t / t ^ 2) (Set.Ioc 2 x) :=
      (integrableOn_primeDensityError_div_sq hQ le_rfl).mono_set Set.Ioc_subset_Ioi_self
    rw [← Set.Ioc_union_Ioi_eq_Ioi hx, setIntegral_union Set.Ioc_disjoint_Ioi_same
      measurableSet_Ioi h1 (integrableOn_primeDensityError_div_sq hQ hx)]; ring
  have h1 : |δ / Real.log x| ≤ (κ / 2) / Real.log x := by
    rw [abs_of_pos (div_pos hQ.2.1 hlogx)]
    exact div_le_div_of_nonneg_right (by linarith [hQ.2.2.1, hQ.2.2.2.1]) hlogx.le
  have h2 : |primeDensityError Q δ x / x| ≤ 2 * κ / Real.log x :=
    (abs_primeDensityError_div_le hQ hx).trans <| by
      rw [sq, ← div_div]
      exact (div_le_div_of_nonneg_left (div_nonneg hκ0 hlogx.le) (by norm_num : (0 : ℝ) < 1 / 2)
        hlog2x.le).trans_eq (by ring)
  have h3 := abs_integral_primeDensityError_div_sq_Ioi_le hQ hx
  rw [show primeRecipSumIn Q x - (δ * Real.log (Real.log x) + primeDensityConst Q δ) =
      δ / Real.log x + primeDensityError Q δ x / x -
        ∫ t in Set.Ioi x, primeDensityError Q δ t / t ^ 2 by
      rw [primeRecipSumIn_eq_main_add_integral hQ hx, primeDensityConst_def, hsplit]; ring]
  exact (((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
    ((add_le_add (add_le_add h1 h2) h3).trans_eq (by ring))).trans
    (div_le_div_of_nonneg_right (by linarith : κ / 2 + 2 * κ + κ ≤ 4 * κ) hlogx.le)

/-! ### Sharp Interval and Complement Prime Reciprocal Estimates -/

/-- Sharp interval estimate for `∑_{p ∈ Q, A < p ≤ B} 1 / p` against `δ log (log B / log A)`. -/
theorem abs_sum_inv_primes_in_Ioc_sub_le {Q : Set ℕ} {δ κ A B : ℝ}
    (hQ : HasPrimeDensity Q δ κ) (hA : 2 ≤ A) (hAB : A ≤ B) :
    |(primeRecipSumIn Q B - primeRecipSumIn Q A) - δ * Real.log (Real.log B / Real.log A)| ≤
      2 * κ / (Real.log A) ^ 2 + (κ + δ) * (1 / Real.log A - 1 / Real.log B) := by
  have hB : 2 ≤ B := hA.trans hAB
  have hlogA : 0 < Real.log A := Real.log_pos (one_lt_two.trans_le hA)
  have hlogB : 0 < Real.log B := Real.log_pos (one_lt_two.trans_le hB)
  have hlogAB : Real.log A ≤ Real.log B := Real.log_le_log (by linarith) hAB
  have hsplit : (∫ t in Set.Ioc (2 : ℝ) B, primeDensityError Q δ t / t ^ 2) -
      ∫ t in Set.Ioc (2 : ℝ) A, primeDensityError Q δ t / t ^ 2 =
      ∫ t in Set.Ioc A B, primeDensityError Q δ t / t ^ 2 := by
    have h1 : IntegrableOn (fun t : ℝ ↦ primeDensityError Q δ t / t ^ 2) (Set.Ioc 2 A) :=
      (integrableOn_primeDensityError_div_sq hQ le_rfl).mono_set Set.Ioc_subset_Ioi_self
    have h2 : IntegrableOn (fun t : ℝ ↦ primeDensityError Q δ t / t ^ 2) (Set.Ioc A B) :=
      (integrableOn_primeDensityError_div_sq hQ hA).mono_set Set.Ioc_subset_Ioi_self
    rw [← Set.Ioc_union_Ioc_eq_Ioc hA hAB,
      setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc h1 h2]; ring
  have hEA := abs_primeDensityError_div_le hQ hA
  have hEB : |primeDensityError Q δ B / B| ≤ κ / (Real.log A) ^ 2 :=
    (abs_primeDensityError_div_le hQ hB).trans <| div_le_div_of_nonneg_left
      (by linarith [hQ.2.2.2.1]) (sq_pos_of_pos hlogA) (pow_le_pow_left₀ hlogA.le hlogAB 2)
  have hint : |∫ t in Set.Ioc A B, primeDensityError Q δ t / t ^ 2| ≤
      κ * (1 / Real.log A - 1 / Real.log B) := by
    have hmaj : IntegrableOn (fun t : ℝ ↦ κ * (t⁻¹ / Real.log t ^ 2)) (Set.Ioc A B) :=
      IntegrableOn.mono_set ((integrableOn_inv_div_log_sq_Ioi (one_lt_two.trans_le hA)).const_mul κ)
        Set.Ioc_subset_Ioi_self
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le hmaj ((ae_restrict_mem measurableSet_Ioc).mono
      fun t ht ↦ norm_primeDensityError_div_sq_le hQ (hA.trans ht.1.le))).trans_eq ?_
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hAB,
      integral_inv_div_log_sq (one_lt_two.trans_le hA) (one_lt_two.trans_le hB)]
    simp only [one_div]
  have hδterm : |δ * (1 / Real.log B - 1 / Real.log A)| =
      δ * (1 / Real.log A - 1 / Real.log B) := by
    rw [abs_mul, abs_of_pos hQ.2.1, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le hlogA hlogAB))]
  rw [show (primeRecipSumIn Q B - primeRecipSumIn Q A) - δ * Real.log (Real.log B / Real.log A) =
      (primeDensityError Q δ B / B - primeDensityError Q δ A / A) +
        (∫ t in Set.Ioc A B, primeDensityError Q δ t / t ^ 2) +
        δ * (1 / Real.log B - 1 / Real.log A) by
      rw [primeRecipSumIn_eq_main_add_integral hQ hB, primeRecipSumIn_eq_main_add_integral hQ hA,
        Real.log_div hlogB.ne' hlogA.ne', ← hsplit]; ring]
  exact (((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add (abs_sub _ _) le_rfl)) le_rfl)).trans (by linarith :
      _ ≤ (κ / (Real.log A) ^ 2 + κ / (Real.log A) ^ 2) +
        κ * (1 / Real.log A - 1 / Real.log B) + δ * (1 / Real.log A - 1 / Real.log B))).trans_eq
    (by ring)

private lemma abs_log_one_add_sub_le_sq {u : ℝ} (hu : 0 ≤ u) :
    |Real.log (1 + u) - u| ≤ u ^ 2 := by
  have h1u : 0 < 1 + u := by linarith
  have hhi := Real.log_le_sub_one_of_pos h1u
  have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1u)
  rw [Real.log_inv] at hinv
  have hfrac : u - (1 - (1 + u)⁻¹) = u ^ 2 / (1 + u) := by field_simp [h1u.ne']; ring
  have hle : u ^ 2 / (1 + u) ≤ u ^ 2 := div_le_self (sq_nonneg u) (by linarith)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Linearized interval prime reciprocal sum against `δ log (B / A) / log A` for `2 ≤ A ≤ B`. -/
theorem abs_sum_inv_primes_in_Ioc_sub_div_log_le {Q : Set ℕ} {δ κ A B : ℝ}
    (hQ : HasPrimeDensity Q δ κ) (hA : 2 ≤ A) (hAB : A ≤ B) :
    |(primeRecipSumIn Q B - primeRecipSumIn Q A) - δ * Real.log (B / A) / Real.log A| ≤
      (2 * κ + (κ + δ) * Real.log (B / A) + δ * (Real.log (B / A)) ^ 2) / (Real.log A) ^ 2 := by
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  have hlogA : 0 < Real.log A := Real.log_pos (one_lt_two.trans_le hA)
  have hlogB : 0 < Real.log B := Real.log_pos (one_lt_two.trans_le (hA.trans hAB))
  have hlogAB : Real.log A ≤ Real.log B := Real.log_le_log hA0 hAB
  have hBA_nn : 0 ≤ Real.log (B / A) := by rw [Real.log_div hB0.ne' hA0.ne']; linarith
  set u : ℝ := Real.log (B / A) / Real.log A
  have hlog_err : |δ * Real.log (Real.log B / Real.log A) - δ * Real.log (B / A) / Real.log A| ≤
      δ * (Real.log (B / A)) ^ 2 / (Real.log A) ^ 2 := by
    have hratio : Real.log B / Real.log A = 1 + u := by
      simp only [u, Real.log_div hB0.ne' hA0.ne']; field_simp [hlogA.ne']; ring
    rw [show δ * Real.log (Real.log B / Real.log A) - δ * Real.log (B / A) / Real.log A =
        δ * (Real.log (1 + u) - u) by rw [hratio]; simp only [u]; ring,
      abs_mul, abs_of_pos hQ.2.1]
    exact (mul_le_mul_of_nonneg_left (abs_log_one_add_sub_le_sq (div_nonneg hBA_nn hlogA.le))
      hQ.2.1.le).trans_eq (by simp only [div_pow]; ring)
  have hinv_le : 1 / Real.log A - 1 / Real.log B ≤ Real.log (B / A) / (Real.log A) ^ 2 := by
    rw [show 1 / Real.log A - 1 / Real.log B = Real.log (B / A) / (Real.log A * Real.log B) by
        rw [Real.log_div hB0.ne' hA0.ne']; field_simp [hlogA.ne', hlogB.ne'], sq]
    exact div_le_div_of_nonneg_left hBA_nn (mul_pos hlogA hlogA)
      (mul_le_mul_of_nonneg_left hlogAB hlogA.le)
  have htri : |(primeRecipSumIn Q B - primeRecipSumIn Q A) - δ * Real.log (B / A) / Real.log A| ≤
      |(primeRecipSumIn Q B - primeRecipSumIn Q A) - δ * Real.log (Real.log B / Real.log A)| +
        |δ * Real.log (Real.log B / Real.log A) - δ * Real.log (B / A) / Real.log A| := by
    simpa [sub_eq_add_neg, add_assoc] using abs_add_le
      ((primeRecipSumIn Q B - primeRecipSumIn Q A) - δ * Real.log (Real.log B / Real.log A))
      (δ * Real.log (Real.log B / Real.log A) - δ * Real.log (B / A) / Real.log A)
  have hbase := abs_sum_inv_primes_in_Ioc_sub_le hQ hA hAB
  have hmul := mul_le_mul_of_nonneg_left hinv_le (by linarith [hQ.2.1, hQ.2.2.2.1] : 0 ≤ κ + δ)
  exact (by linarith : _ ≤ 2 * κ / (Real.log A) ^ 2 +
    (κ + δ) * (Real.log (B / A) / (Real.log A) ^ 2) +
    δ * (Real.log (B / A)) ^ 2 / (Real.log A) ^ 2).trans_eq (by ring)

/-- Direct specialization of `abs_sum_inv_primes_in_Ioc_sub_div_log_le` to `B = 4 * A`. -/
theorem abs_sum_inv_primes_in_Ioc_four_mul_sub_le {Q : Set ℕ} {δ κ A : ℝ}
    (hQ : HasPrimeDensity Q δ κ) (hA : 2 ≤ A) :
    |(primeRecipSumIn Q (4 * A) - primeRecipSumIn Q A) - δ * Real.log 4 / Real.log A| ≤
      (2 * κ + (κ + δ) * Real.log 4 + δ * (Real.log 4) ^ 2) / (Real.log A) ^ 2 := by
  have h := abs_sum_inv_primes_in_Ioc_sub_div_log_le hQ hA (by linarith : A ≤ 4 * A)
  rwa [mul_div_cancel_right₀ (4 : ℝ) (by linarith : A ≠ 0)] at h

/-- Complement prime reciprocal sum estimate: for `HasPrimeDensity Q δ κ` and `2 ≤ x`,
the sum of `1 / p` over primes `p ≤ x` outside `Q` is `(1 - δ) log log x + (B - C(Q))` up to
`12 κ / log x`. -/
theorem abs_sum_inv_primes_notMem_sub_le {Q : Set ℕ} [DecidablePred (· ∈ Q)] {δ κ x : ℝ}
    (hQ : HasPrimeDensity Q δ κ) (hx : 2 ≤ x) :
    |(∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ p ∉ Q), (1 : ℝ) / (p : ℝ)) -
        ((1 - δ) * Real.log (Real.log x) +
          (EulerProduct.meisselMertensConstant - primeDensityConst Q δ))| ≤
      12 * κ / Real.log x := by
  have hlogx : 0 < Real.log x := Real.log_pos (one_lt_two.trans_le hx)
  have hsplit : EulerProduct.mertensSecondSum x = primeRecipSumIn Q x +
      ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ p ∉ Q), (1 : ℝ) / (p : ℝ) := by
    rw [EulerProduct.mertensSecondSum_eq, Nat.primesLE_eq_filter_Icc_one, primeRecipSumIn_def]
    have hunion : (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime = (Finset.Icc 1 ⌊x⌋₊).filter (· ∈ Q) ∪
        (Finset.Icc 1 ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ p ∉ Q) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_union]
      exact ⟨fun ⟨hI, hP⟩ ↦ if hpQ : p ∈ Q then Or.inl ⟨hI, hpQ⟩ else Or.inr ⟨hI, hP, hpQ⟩,
        fun h ↦ h.elim (fun ⟨hI, hQ'⟩ ↦ ⟨hI, hQ.1 p hQ'⟩) (fun ⟨hI, hP, _⟩ ↦ ⟨hI, hP⟩)⟩
    have hdisj : Disjoint ((Finset.Icc 1 ⌊x⌋₊).filter (· ∈ Q))
        ((Finset.Icc 1 ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ p ∉ Q)) :=
      Finset.disjoint_left.mpr fun p h1 h2 ↦ by
        simp only [Finset.mem_filter] at h1 h2; exact h2.2.2 h1.2
    rw [hunion, Finset.sum_union hdisj]
  rw [show (∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ p ∉ Q), (1 : ℝ) / (p : ℝ)) -
      ((1 - δ) * Real.log (Real.log x) +
        (EulerProduct.meisselMertensConstant - primeDensityConst Q δ)) =
      (EulerProduct.mertensSecondSum x - Real.log (Real.log x) -
          EulerProduct.meisselMertensConstant) -
        (primeRecipSumIn Q x - (δ * Real.log (Real.log x) + primeDensityConst Q δ)) by
      linarith [hsplit]]
  refine ((abs_sub _ _).trans (add_le_add
    (EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hx)
    (abs_primeRecipSumIn_sub_le hQ hx))).trans ?_
  rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith [hQ.2.2.2.1]) hlogx.le

/-! ### Intended-Domain `HasPrimeDensity` Witnesses from Classical PNT -/

private lemma primeCountIn_allPrimes_eq_div_add_integral (x : ℝ) :
    (primeCountIn {p : ℕ | p.Prime} x : ℝ) =
      Chebyshev.theta x / Real.log x +
        ∫ t in Set.Ioc (2 : ℝ) x, Chebyshev.theta t * (t⁻¹ / Real.log t ^ 2) := by
  let c : ℕ → ℝ := fun n ↦ if n.Prime then Real.log (n : ℝ) else 0
  let f : ℝ → ℝ := fun t ↦ (Real.log t)⁻¹
  have hc0 : c 0 = 0 := by simp [c]
  have hc1 : c 1 = 0 := by simp [c]
  have hc_sum (t : ℝ) : ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k = Chebyshev.theta t := by
    rw [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter]
  have hf_deriv : ∀ t ∈ Set.Icc (2 : ℝ) x, HasDerivAt f (-t⁻¹ / Real.log t ^ 2) t := fun t ht ↦
    Real.hasDerivAt_inv_log (by linarith [ht.1]) (by linarith [ht.1]) (by linarith [ht.1])
  have hf_int : IntegrableOn (deriv f) (Set.Icc 2 x) :=
    (((TauCeti.Real.continuousOn_inv_div_log_pow 2).mono fun t (ht : t ∈ Set.Icc 2 x) ↦
      one_lt_two.trans_le ht.1).integrableOn_Icc.neg).congr_fun
      (fun t ht ↦ by rw [Pi.neg_apply, (hf_deriv t ht).deriv]; ring) measurableSet_Icc
  have habel := sum_mul_eq_sub_integral_mul₁ c hc0 hc1 x
    (fun t ht ↦ (hf_deriv t ht).differentiableAt) hf_int
  have hlhs : ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, f k * c k = (primeCountIn {p : ℕ | p.Prime} x : ℝ) := by
    classical
    rw [Finset.Icc_eq_cons_Ioc (Nat.zero_le _), Finset.sum_cons, hc0, mul_zero, zero_add,
      show Finset.Ioc 0 ⌊x⌋₊ = Finset.Icc 1 ⌊x⌋₊ by ext k; simp; omega,
      primeCountIn_eq_card_filter, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [c, f, Set.mem_ofPred_eq, Nat.cast_one]
    split_ifs with hk
    · exact inv_mul_cancel₀ (Real.log_pos (by exact_mod_cast hk.one_lt)).ne'
    · ring
  have hint_eq : ∫ t in Set.Ioc (2 : ℝ) x, deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k =
      -∫ t in Set.Ioc (2 : ℝ) x, Chebyshev.theta t * (t⁻¹ / Real.log t ^ 2) := by
    rw [← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
      rw [(hf_deriv t (Set.Ioc_subset_Icc_self ht)).deriv, hc_sum]; ring
  rw [hlhs, hc_sum, hint_eq, sub_neg_eq_add] at habel
  simpa only [f, inv_mul_eq_div] using habel

private lemma sq_log_le_four_mul {x : ℝ} (hx : 1 ≤ x) : (Real.log x) ^ 2 ≤ 4 * x := by
  have hx0 : 0 ≤ x := by linarith
  have hsq := (Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith))).trans
    (sub_le_self _ zero_le_one)
  rw [Real.log_sqrt hx0] at hsq
  exact (pow_le_pow_left₀ (Real.log_nonneg hx) (by linarith : Real.log x ≤ 2 * Real.sqrt x)
    2).trans_eq (by rw [mul_pow, Real.sq_sqrt hx0]; ring)

private lemma integral_inv_log_sq_le_const {x : ℝ} (hx : 2 ≤ x) :
    (∫ t in (2 : ℝ)..x, (Real.log t ^ 2)⁻¹) ≤ 68 * x / (Real.log x) ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (one_lt_two.trans_le hx)
  rcases le_or_gt x 4 with hx4 | hx4
  · have hlog4 : Real.log x ≤ 2 * Real.log 2 := (Real.log_le_log hx0 hx4).trans_eq <| by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
    have hsq : (Real.log x) ^ 2 ≤ 4 * (Real.log 2) ^ 2 :=
      (pow_le_pow_left₀ hlogx.le hlog4 2).trans_eq (by ring)
    refine (TauCeti.Real.integral_inv_log_pow_le 2 one_lt_two hx).trans <|
      (div_le_div_of_nonneg_right (by linarith : x - 2 ≤ x) (sq_nonneg _)).trans ?_
    rw [div_le_div_iff₀ (sq_pos_of_pos (Real.log_pos one_lt_two)) (sq_pos_of_pos hlogx)]; nlinarith
  · have hsq2 : 2 ≤ Real.sqrt x := by
      have h4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [← h4]; exact Real.sqrt_le_sqrt hx4.le
    have hsqx : Real.sqrt x ≤ x := Real.sqrt_le_self_iff.mpr (Or.inr (by linarith))
    have hsqrt_le : Real.sqrt x ≤ 16 * x / (Real.log x) ^ 2 := by
      have h1 := sq_log_le_four_mul (by linarith : 1 ≤ Real.sqrt x)
      rw [Real.log_sqrt hx0.le] at h1; rw [le_div_iff₀ (sq_pos_of_pos hlogx)]
      nlinarith [Real.mul_self_sqrt hx0.le, Real.sqrt_nonneg x]
    have hb1 : (∫ t in (2 : ℝ)..Real.sqrt x, (Real.log t ^ 2)⁻¹) ≤ 64 * x / (Real.log x) ^ 2 :=
      (((TauCeti.Real.integral_inv_log_pow_le 2 one_lt_two hsq2).trans
        (div_le_div_of_nonneg_right (by linarith : Real.sqrt x - 2 ≤ Real.sqrt x)
          (sq_nonneg _))).trans
        (div_le_div_of_nonneg_left (Real.sqrt_nonneg x) (by norm_num : (0 : ℝ) < 1 / 4)
          (by nlinarith [log_two_gt_half]))).trans
        (by rw [div_div_eq_mul_div, div_one, mul_comm]
            exact (mul_le_mul_of_nonneg_left hsqrt_le (by norm_num)).trans_eq (by ring))
    have hb2 : (∫ t in Real.sqrt x..x, (Real.log t ^ 2)⁻¹) ≤ 4 * x / (Real.log x) ^ 2 :=
      (TauCeti.Real.integral_inv_log_pow_le 2 (by linarith) hsqx).trans <| by
        rw [Real.log_sqrt hx0.le, show (x - Real.sqrt x) / (Real.log x / 2) ^ 2 =
          4 * (x - Real.sqrt x) / (Real.log x) ^ 2 by field_simp [hlogx.ne']; ring]
        exact div_le_div_of_nonneg_right (by linarith [Real.sqrt_nonneg x]) (sq_nonneg _)
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := Real.sqrt x)
      (TauCeti.Real.intervalIntegrable_inv_log_pow 2 one_lt_two (by linarith))
      (TauCeti.Real.intervalIntegrable_inv_log_pow 2 (by linarith) (by linarith))]
    exact (add_le_add hb1 hb2).trans_eq (by ring)

/-- The set of all primes satisfies `HasPrimeDensity {p | p.Prime} 1 κ` for some `κ ≥ 2`. -/
theorem hasPrimeDensity_allPrimes : ∃ κ : ℝ, HasPrimeDensity {p : ℕ | p.Prime} 1 κ := by
  obtain ⟨c, C, hc, hC, htheta⟩ := Chebyshev.exists_abs_theta_sub_self_le_exp_sqrt_log
  let κ : ℝ := max 2 (4 * C / c ^ 2 + 68 * Real.log 4)
  refine ⟨κ, fun _ hp ↦ hp, zero_lt_one, le_rfl, le_max_left _ _, fun x hx ↦ ?_⟩
  have hlogx : 0 < Real.log x := Real.log_pos (one_lt_two.trans_le hx)
  have hexp_le : Real.exp (-c * Real.sqrt (Real.log x)) ≤ 4 / (c ^ 2 * Real.log x) := by
    set u : ℝ := c * Real.sqrt (Real.log x)
    have hq : u ^ 2 / 4 ≤ Real.exp u := by
      have h1 := Real.add_one_le_exp (u / 2)
      have h2 : (u / 2 + 1) ^ 2 ≤ Real.exp u := by
        rw [show u = u / 2 + u / 2 by ring, Real.exp_add]
        nlinarith [Real.exp_pos (u / 2), mul_nonneg hc.le (Real.sqrt_nonneg (Real.log x))]
      nlinarith [mul_nonneg hc.le (Real.sqrt_nonneg (Real.log x))]
    rw [show -c * Real.sqrt (Real.log x) = -u by ring, Real.exp_neg,
      inv_le_iff_one_le_mul₀ (Real.exp_pos u),
      ← div_le_iff₀' (by positivity : (0 : ℝ) < 4 / (c ^ 2 * Real.log x)), one_div_div,
      show c ^ 2 * Real.log x = u ^ 2 by simp only [u, mul_pow, Real.sq_sqrt hlogx.le]]
    exact hq
  have hterm1 : |(Chebyshev.theta x - x) / Real.log x| ≤
      (4 * C / c ^ 2) * x / (Real.log x) ^ 2 := by
    rw [abs_div, abs_of_pos hlogx]
    calc |Chebyshev.theta x - x| / Real.log x
        ≤ (C * x * Real.exp (-c * Real.sqrt (Real.log x))) / Real.log x :=
          div_le_div_of_nonneg_right (htheta x hx) hlogx.le
      _ ≤ (C * x * (4 / (c ^ 2 * Real.log x))) / Real.log x := by gcongr
      _ = (4 * C / c ^ 2) * x / (Real.log x) ^ 2 := by field_simp [hc.ne', hlogx.ne']
  have hint_nonneg : 0 ≤ ∫ t in Set.Ioc (2 : ℝ) x, Chebyshev.theta t * (t⁻¹ / Real.log t ^ 2) :=
    setIntegral_nonneg measurableSet_Ioc fun t ht ↦ mul_nonneg (Chebyshev.theta_nonneg t)
      (div_nonneg (inv_nonneg.mpr (by linarith [ht.1])) (sq_nonneg _))
  have hint_int : IntegrableOn (fun t : ℝ ↦ Chebyshev.theta t * (t⁻¹ / Real.log t ^ 2))
      (Set.Ioc 2 x) :=
    ((integrableOn_mul_sum_Icc (fun k : ℕ ↦ if k.Prime then Real.log (k : ℝ) else 0) zero_le_two
      ((TauCeti.Real.continuousOn_inv_div_log_pow 2).mono fun t (ht : t ∈ Set.Icc 2 x) ↦
        one_lt_two.trans_le ht.1).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self).congr_fun
      (fun t _ ↦ by rw [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter, mul_comm]) measurableSet_Ioc
  have hint_ub : ∫ t in Set.Ioc (2 : ℝ) x, Chebyshev.theta t * (t⁻¹ / Real.log t ^ 2) ≤
      (68 * Real.log 4) * x / (Real.log x) ^ 2 := by
    have hinv := (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mp
      (TauCeti.Real.intervalIntegrable_inv_log_pow 2 one_lt_two (one_lt_two.trans_le hx))
    refine (setIntegral_mono_on hint_int (hinv.const_mul (Real.log 4)) measurableSet_Ioc
      fun t ht ↦ ?_).trans ?_
    · have ht0 : 0 < t := by linarith [ht.1]
      exact (mul_le_mul_of_nonneg_right (Chebyshev.theta_le_log4_mul_x ht0.le)
        (by positivity)).trans_eq (by field_simp [ht0.ne'])
    · rw [integral_const_mul, ← intervalIntegral.integral_of_le hx]
      exact (mul_le_mul_of_nonneg_left (integral_inv_log_sq_le_const hx)
        (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4))).trans_eq (by ring)
  rw [show (primeCountIn {p : ℕ | p.Prime} x : ℝ) - 1 * x / Real.log x =
      (Chebyshev.theta x - x) / Real.log x +
        ∫ t in Set.Ioc (2 : ℝ) x, Chebyshev.theta t * (t⁻¹ / Real.log t ^ 2) by
      rw [primeCountIn_allPrimes_eq_div_add_integral x, one_mul, sub_div]; ring]
  have htri := abs_add_le ((Chebyshev.theta x - x) / Real.log x)
    (∫ t in Set.Ioc (2 : ℝ) x, Chebyshev.theta t * (t⁻¹ / Real.log t ^ 2))
  rw [abs_of_nonneg hint_nonneg] at htri
  have hsum : |(Chebyshev.theta x - x) / Real.log x| +
      ∫ t in Set.Ioc (2 : ℝ) x, Chebyshev.theta t * (t⁻¹ / Real.log t ^ 2) ≤
      (4 * C / c ^ 2 + 68 * Real.log 4) * x / (Real.log x) ^ 2 :=
    (add_le_add hterm1 hint_ub).trans_eq (by ring)
  refine (htri.trans hsum).trans ?_
  gcongr; exact le_max_right _ _

/-- `2` belongs to every arithmetic-index prime progression `{p_{m j} : j ∈ ℕ}`. -/
lemma two_mem_nthPrime_mul {m : ℕ} :
    2 ∈ {p : ℕ | ∃ j : ℕ, p = Nat.nth Nat.Prime (m * j)} :=
  ⟨0, by simp [Nat.nth_prime_zero_eq_two]⟩

private lemma primeCountIn_nthPrime_mul_eq {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    primeCountIn {p : ℕ | ∃ j : ℕ, p = Nat.nth Nat.Prime (m * j)} x =
      (primeCountIn {p : ℕ | p.Prime} x + m - 1) / m := by
  classical
  set Qm : Set ℕ := {p : ℕ | ∃ j : ℕ, p = Nat.nth Nat.Prime (m * j)}
  have hN : primeCountIn {p : ℕ | p.Prime} x = Nat.count Nat.Prime (⌊x⌋₊ + 1) := by
    rw [primeCountIn_eq_card_filter, show Nat.count Nat.Prime (⌊x⌋₊ + 1) =
        (Nat.primesLE ⌊x⌋₊).card from (Nat.primesLE_card_eq_primeCounting ⌊x⌋₊).symm]
    congr 1; rw [Nat.primesLE_eq_filter_Icc_one]; ext p; simp
  set N : ℕ := Nat.count Nat.Prime (⌊x⌋₊ + 1)
  have hbij : (Finset.Icc 1 ⌊x⌋₊).filter (· ∈ Qm) =
      (Finset.range ((N + m - 1) / m)).image (fun j ↦ Nat.nth Nat.Prime (m * j)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range, Qm,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨_, hpfl⟩, ⟨j, rfl⟩⟩
      refine ⟨j, ?_, rfl⟩
      have hlt : m * j < N :=
        (Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime).mpr (Nat.lt_succ_of_le hpfl)
      have hdiv : (m * (j + 1)) / m ≤ (N + m - 1) / m :=
        Nat.div_le_div_right (by rw [mul_add, mul_one]; omega)
      rw [Nat.mul_div_right _ (by omega)] at hdiv; omega
    · rintro ⟨j, hj, rfl⟩
      have hmj : m * j < N := by
        have h1 : m * (j + 1) ≤ m * ((N + m - 1) / m) := Nat.mul_le_mul_left m (by omega)
        have h2 := Nat.mul_div_le (N + m - 1) m
        rw [mul_add, mul_one] at h1; omega
      have hlt := (Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime).mp hmj
      exact ⟨⟨(Nat.prime_nth_prime (m * j)).one_le, Nat.lt_succ_iff.mp hlt⟩, ⟨j, rfl⟩⟩
  have hinj : Set.InjOn (fun j : ℕ ↦ Nat.nth Nat.Prime (m * j))
      ↑(Finset.range ((N + m - 1) / m)) := fun _ _ _ _ h ↦
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < m)
      ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective h)
  rw [primeCountIn_eq_card_filter, hbij, Finset.card_image_of_injOn hinj, Finset.card_range, hN]

/-- Every `m`-th prime progression `{p_{m j} : j ∈ ℕ}` (`m ≥ 1`) satisfies `HasPrimeDensity` with
density `1 / m` and contains `2`. -/
theorem hasPrimeDensity_nthPrime_mul {m : ℕ} (hm : 1 ≤ m) :
    ∃ κ : ℝ, HasPrimeDensity {p : ℕ | ∃ j : ℕ, p = Nat.nth Nat.Prime (m * j)}
      (1 / (m : ℝ)) κ := by
  obtain ⟨κ₀, hκ₀⟩ := hasPrimeDensity_allPrimes
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hκ0 : 0 ≤ κ₀ := by linarith [hκ₀.2.2.2.1]
  refine ⟨κ₀ + 4, fun p ⟨j, hj⟩ ↦ hj ▸ Nat.prime_nth_prime (m * j),
    one_div_pos.mpr hm_pos, div_le_one_of_le₀ hm1 hm_pos.le, by linarith [hκ₀.2.2.2.1],
    fun x hx ↦ ?_⟩
  have hlogx : 0 < Real.log x := Real.log_pos (one_lt_two.trans_le hx)
  set N : ℕ := primeCountIn {p : ℕ | p.Prime} x
  set K : ℕ := (N + m - 1) / m
  have hK_lo : (N : ℝ) ≤ (m : ℝ) * (K : ℝ) := by
    have hrem := Nat.div_add_mod (N + m - 1) m
    have hmod : (N + m - 1) % m < m := Nat.mod_lt _ (by omega)
    exact_mod_cast (show N ≤ m * K by dsimp only [K]; omega)
  have hK_hi : (m : ℝ) * (K : ℝ) ≤ (N : ℝ) + (m : ℝ) := by
    exact_mod_cast (Nat.mul_div_le (N + m - 1) m).trans (by omega : N + m - 1 ≤ N + m)
  have hK_err : |(K : ℝ) - (N : ℝ) / (m : ℝ)| ≤ 1 := abs_le.mpr
    ⟨by have := (div_le_iff₀ hm_pos).mpr (by linarith : (N : ℝ) ≤ (K : ℝ) * (m : ℝ)); linarith,
     by have := (le_div_iff₀ hm_pos).mpr (by linarith : (K : ℝ) * (m : ℝ) ≤ (N : ℝ) + (m : ℝ))
        rw [add_div, div_self hm_pos.ne'] at this; linarith⟩
  have h1_le : (1 : ℝ) ≤ 4 * x / (Real.log x) ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hlogx), one_mul]; exact sq_log_le_four_mul (by linarith)
  have hN_err : |(N : ℝ) - x / Real.log x| ≤ κ₀ * x / (Real.log x) ^ 2 := by
    simpa [N] using hκ₀.2.2.2.2 x hx
  rw [primeCountIn_nthPrime_mul_eq hm x,
    show (K : ℝ) - 1 / (m : ℝ) * x / Real.log x =
        ((K : ℝ) - (N : ℝ) / (m : ℝ)) + ((N : ℝ) - x / Real.log x) / (m : ℝ) by
      field_simp [hm_pos.ne']; ring]
  have hbound : |(K : ℝ) - (N : ℝ) / (m : ℝ)| + |((N : ℝ) - x / Real.log x) / (m : ℝ)| ≤
      4 * x / (Real.log x) ^ 2 + κ₀ * x / (Real.log x) ^ 2 := by
    rw [abs_div, abs_of_pos hm_pos]
    exact (add_le_add hK_err (div_le_div_of_nonneg_right hN_err hm_pos.le)).trans
      (add_le_add h1_le (div_le_self (by positivity) hm1))
  exact ((abs_add_le _ _).trans hbound).trans_eq (by ring)

end Papers.arxiv_2603_19212
