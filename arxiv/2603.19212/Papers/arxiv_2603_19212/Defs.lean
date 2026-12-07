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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Probability.Distributions.OrderStatistic.Joint

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Squarefree

/-!
# Core Definitions and Phase-Transition Functions

Core mathematical definitions and regularity of the phase-transition functions for the
formalization of Jeremy Schlitt, *Multiplication tables for integers with restricted prime
factors* (`arXiv:2603.19212v2`).

## Main declarations

- `Papers.arxiv_2603_19212.HasPrimeDensity`, `Papers.arxiv_2603_19212.primeCountIn`,
  `Papers.arxiv_2603_19212.restrictedInts`, `Papers.arxiv_2603_19212.divisorCountIn`,
  `Papers.arxiv_2603_19212.squarefreeDivisorCountIn`, `Papers.arxiv_2603_19212.multTableCard`,
  `Papers.arxiv_2603_19212.restrictedIntsCount`
- `Papers.arxiv_2603_19212.fordEta`, `Papers.arxiv_2603_19212.transitionExp`,
  `Papers.arxiv_2603_19212.transitionFactor`, `Papers.arxiv_2603_19212.poissonParam`,
  `Papers.arxiv_2603_19212.thresholdIdx`, `Papers.arxiv_2603_19212.poissonWeightedSum`
- `Papers.arxiv_2603_19212.divisorIntervals`, `Papers.arxiv_2603_19212.divisorPropinquity`,
  `Papers.arxiv_2603_19212.closeDivisorPairs`, `Papers.arxiv_2603_19212.smoothSquarefree`
- `Papers.arxiv_2603_19212.smirnovRegion`, `Papers.arxiv_2603_19212.smirnovProb`,
  `Papers.arxiv_2603_19212.weakBarrierEvent`, `Papers.arxiv_2603_19212.strongBarrierEvent`,
  `Papers.arxiv_2603_19212.lowerBarrierRegion`, `Papers.arxiv_2603_19212.upperSimplexRegion`,
  `Papers.arxiv_2603_19212.upperIntegrand`, `Papers.arxiv_2603_19212.upperSimplexIntegral`,
  `Papers.arxiv_2603_19212.upperBarrierRegion`
- `Papers.arxiv_2603_19212.hasDerivAt_transitionExp_critical`,
  `Papers.arxiv_2603_19212.continuousAt_transitionFactor_critical`

## Source correspondence

`MTP_arxiv_v1.tex` (`arXiv:2603.19212v2`):
- `\label{definition of delta}`: `HasPrimeDensity`, `primeCountIn`
- Section 1: `restrictedInts`,
  `divisorCountIn`, `multTableCard`, `fordEta`, `transitionExp`, `transitionFactor`,
  `poissonParam`, `thresholdIdx`, `poissonWeightedSum`
- `\label{def L}`, `\label{cauchy schwarz L}`: `divisorIntervals`, `divisorPropinquity`,
  `closeDivisorPairs`
- `\label{lem from L to Yk}`, `\label{def Qk}`: `lowerBarrierRegion`,
  `upperSimplexIntegral`, `upperBarrierRegion`, `smirnovRegion`, `smirnovProb`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_19212

open MeasureTheory Set Finset
open scoped ENNReal

/-! ### Prime Sets, Restricted Integers, and Divisor Counts -/

/-- Prime counting function `#(Q ∩ [1, x])` for a set of natural numbers `Q`. -/
noncomputable def primeCountIn (Q : Set ℕ) (x : ℝ) : ℕ :=
  Set.ncard {p : ℕ | p ∈ Q ∧ 1 ≤ p ∧ (p : ℝ) ≤ x}

/-- Definitional unfolding of `primeCountIn`. -/
lemma primeCountIn_def (Q : Set ℕ) (x : ℝ) :
    primeCountIn Q x = Set.ncard {p : ℕ | p ∈ Q ∧ 1 ≤ p ∧ (p : ℝ) ≤ x} := rfl

/-- Relative prime density condition (eq. (1.2)): `Q` is a set of primes with density `δ ∈ (0, 1]`
and error parameter `κ ≥ 2` such that `|#(Q ∩ [1, x]) - δ x / log x| ≤ κ x / (log x)^2`
for all `x ≥ 2`. -/
def HasPrimeDensity (Q : Set ℕ) (δ κ : ℝ) : Prop :=
  (∀ p ∈ Q, p.Prime) ∧ 0 < δ ∧ δ ≤ 1 ∧ 2 ≤ κ ∧
    ∀ x : ℝ, 2 ≤ x →
      |(primeCountIn Q x : ℝ) - δ * x / Real.log x| ≤ κ * x / (Real.log x) ^ 2

/-- Characterization of `HasPrimeDensity`. -/
@[simp, grind =]
lemma hasPrimeDensity_iff {Q : Set ℕ} {δ κ : ℝ} :
    HasPrimeDensity Q δ κ ↔
      (∀ p ∈ Q, p.Prime) ∧ 0 < δ ∧ δ ≤ 1 ∧ 2 ≤ κ ∧
        ∀ x : ℝ, 2 ≤ x →
          |(primeCountIn Q x : ℝ) - δ * x / Real.log x| ≤ κ * x / (Real.log x) ^ 2 :=
  Iff.rfl

/-- The set `S_Q` of positive integers whose prime factors all lie in `Q`. -/
def restrictedInts (Q : Set ℕ) : Set ℕ :=
  {n : ℕ | 1 ≤ n ∧ ∀ p ∈ n.primeFactors, p ∈ Q}

/-- Membership characterization of `restrictedInts`. -/
@[simp, grind =]
lemma mem_restrictedInts_iff {Q : Set ℕ} {n : ℕ} :
    n ∈ restrictedInts Q ↔ 1 ≤ n ∧ ∀ p ∈ n.primeFactors, p ∈ Q := Iff.rfl

/-- `1` belongs to `restrictedInts Q` for every `Q`. -/
lemma one_mem_restrictedInts (Q : Set ℕ) : 1 ∈ restrictedInts Q := by
  refine ⟨le_rfl, fun p hp ↦ ?_⟩
  simp at hp

/-- `0` does not belong to `restrictedInts Q`. -/
lemma zero_notMem_restrictedInts (Q : Set ℕ) : 0 ∉ restrictedInts Q := by
  simp [restrictedInts]

/-- Equivalent divisibility characterization of `restrictedInts`. -/
lemma mem_restrictedInts_iff_dvd {Q : Set ℕ} {n : ℕ} :
    n ∈ restrictedInts Q ↔ 1 ≤ n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p ∈ Q := by
  simp only [mem_restrictedInts_iff, Nat.mem_primeFactors, ne_eq]
  refine and_congr_right fun hn ↦ ?_
  have hn0 : n ≠ 0 := by omega
  constructor
  · intro h p hp hpn; exact h p ⟨hp, hpn, hn0⟩
  · intro h p ⟨hp, hpn, _⟩; exact h p hp hpn

/-- `restrictedInts Q` is closed under taking positive divisors. -/
lemma mem_restrictedInts_of_dvd {Q : Set ℕ} {d n : ℕ} (hdn : d ∣ n)
    (hn : n ∈ restrictedInts Q) : d ∈ restrictedInts Q := by
  rw [mem_restrictedInts_iff_dvd] at hn ⊢
  have hd0 : d ≠ 0 := fun h ↦ by
    rw [h, zero_dvd_iff] at hdn
    omega
  exact ⟨Nat.pos_of_ne_zero hd0, fun p hp hpd ↦ hn.2 p hp (hpd.trans hdn)⟩

/-- `restrictedInts Q` is closed under multiplication. -/
lemma mul_mem_restrictedInts {Q : Set ℕ} {a b : ℕ} (ha : a ∈ restrictedInts Q)
    (hb : b ∈ restrictedInts Q) : a * b ∈ restrictedInts Q := by
  rw [mem_restrictedInts_iff_dvd] at ha hb ⊢
  refine ⟨Nat.mul_pos ha.1 hb.1, fun p hp hpab ↦ ?_⟩
  rcases hp.dvd_mul.mp hpab with hpa | hpb
  · exact ha.2 p hp hpa
  · exact hb.2 p hp hpb

/-- Count `H_Q(x, y, z)` of integers `n ∈ S_Q ∩ [1, x]` having a divisor `d ∈ (y, z]`. -/
noncomputable def divisorCountIn (Q : Set ℕ) (x y z : ℝ) : ℕ :=
  Set.ncard {n : ℕ | n ∈ restrictedInts Q ∧ (n : ℝ) ≤ x ∧
    ∃ d : ℕ, d ∣ n ∧ y < (d : ℝ) ∧ (d : ℝ) ≤ z}

/-- Definitional unfolding of `divisorCountIn`. -/
lemma divisorCountIn_def (Q : Set ℕ) (x y z : ℝ) :
    divisorCountIn Q x y z =
      Set.ncard {n : ℕ | n ∈ restrictedInts Q ∧ (n : ℝ) ≤ x ∧
        ∃ d : ℕ, d ∣ n ∧ y < (d : ℝ) ∧ (d : ℝ) ≤ z} := rfl

/-- Classical `H(x, y, z)` counting all positive integers `n ≤ x` with a divisor in `(y, z]`. -/
noncomputable def divisorCountAll (x y z : ℝ) : ℕ :=
  divisorCountIn {p : ℕ | p.Prime} x y z

/-- Definitional unfolding of `divisorCountAll`. -/
lemma divisorCountAll_def (x y z : ℝ) :
    divisorCountAll x y z = divisorCountIn {p : ℕ | p.Prime} x y z := rfl

/-- Count `H_Q^*(x, y, z)` of squarefree integers `n ∈ S_Q ∩ [1, x]` having a divisor in
`(y, z]`. -/
noncomputable def squarefreeDivisorCountIn (Q : Set ℕ) (x y z : ℝ) : ℕ :=
  Set.ncard {n : ℕ | n ∈ restrictedInts Q ∧ Squarefree n ∧ (n : ℝ) ≤ x ∧
    ∃ d : ℕ, d ∣ n ∧ y < (d : ℝ) ∧ (d : ℝ) ≤ z}

/-- Definitional unfolding of `squarefreeDivisorCountIn`. -/
lemma squarefreeDivisorCountIn_def (Q : Set ℕ) (x y z : ℝ) :
    squarefreeDivisorCountIn Q x y z =
      Set.ncard {n : ℕ | n ∈ restrictedInts Q ∧ Squarefree n ∧ (n : ℝ) ≤ x ∧
        ∃ d : ℕ, d ∣ n ∧ y < (d : ℝ) ∧ (d : ℝ) ≤ z} := rfl

/-- Restricted multiplication table cardinality `A_Q(N) = #{ab : a, b ∈ S_Q ∩ [1, N]}`. -/
noncomputable def multTableCard (Q : Set ℕ) (N : ℝ) : ℕ :=
  Set.ncard {m : ℕ | ∃ a b : ℕ, a ∈ restrictedInts Q ∧ (a : ℝ) ≤ N ∧
    b ∈ restrictedInts Q ∧ (b : ℝ) ≤ N ∧ m = a * b}

/-- Definitional unfolding of `multTableCard`. -/
lemma multTableCard_def (Q : Set ℕ) (N : ℝ) :
    multTableCard Q N =
      Set.ncard {m : ℕ | ∃ a b : ℕ, a ∈ restrictedInts Q ∧ (a : ℝ) ≤ N ∧
        b ∈ restrictedInts Q ∧ (b : ℝ) ≤ N ∧ m = a * b} := rfl

/-- Count `|S_Q(N)| = #(S_Q ∩ [1, N])`. -/
noncomputable def restrictedIntsCount (Q : Set ℕ) (N : ℝ) : ℕ :=
  Set.ncard {a : ℕ | a ∈ restrictedInts Q ∧ (a : ℝ) ≤ N}

/-- Definitional unfolding of `restrictedIntsCount`. -/
lemma restrictedIntsCount_def (Q : Set ℕ) (N : ℝ) :
    restrictedIntsCount Q N = Set.ncard {a : ℕ | a ∈ restrictedInts Q ∧ (a : ℝ) ≤ N} := rfl

/-! ### Phase-Transition Functions and Poisson Sum -/

/-- The Erdős–Ford multiplication table constant `η = 1 - (1 + log log 2) / log 2`. -/
noncomputable def fordEta : ℝ :=
  1 - (1 + Real.log (Real.log 2)) / Real.log 2

/-- Definitional unfolding of `fordEta`. -/
lemma fordEta_def : fordEta = 1 - (1 + Real.log (Real.log 2)) / Real.log 2 := rfl

/-- Exponent function `G(δ)` of `log y` in Theorem 1.2. -/
noncomputable def transitionExp (δ : ℝ) : ℝ :=
  if δ ≤ 1 / Real.log 4 then 1 - δ
  else δ - (1 + Real.log (δ * Real.log 2)) / Real.log 2

/-- Definitional unfolding of `transitionExp`. -/
lemma transitionExp_def (δ : ℝ) :
    transitionExp δ =
      if δ ≤ 1 / Real.log 4 then 1 - δ
      else δ - (1 + Real.log (δ * Real.log 2)) / Real.log 2 := rfl

/-- Phase-transition factor `E(y; δ)` in Theorem 1.2. -/
noncomputable def transitionFactor (y δ : ℝ) : ℝ :=
  if δ ≤ 1 / Real.log 4 then
    max (1 / Real.log 4 - δ) (1 / Real.sqrt (Real.log (Real.log y)))
  else
    1 / ((Real.log (Real.log y)) ^ ((3 : ℝ) / 2) *
      max ((δ - 1 / Real.log 4) ^ 2) (1 / Real.log (Real.log y)))

/-- Definitional unfolding of `transitionFactor`. -/
lemma transitionFactor_def (y δ : ℝ) :
    transitionFactor y δ =
      if δ ≤ 1 / Real.log 4 then
        max (1 / Real.log 4 - δ) (1 / Real.sqrt (Real.log (Real.log y)))
      else
        1 / ((Real.log (Real.log y)) ^ ((3 : ℝ) / 2) *
          max ((δ - 1 / Real.log 4) ^ 2) (1 / Real.log (Real.log y))) := rfl

/-- Poisson rate parameter `λ = 2 δ log log y`. -/
noncomputable def poissonParam (δ y : ℝ) : ℝ :=
  2 * δ * Real.log (Real.log y)

/-- Definitional unfolding of `poissonParam`. -/
lemma poissonParam_def (δ y : ℝ) :
    poissonParam δ y = 2 * δ * Real.log (Real.log y) := rfl

/-- Threshold integer `v = ⌊(log log y) / log 2⌋₊`. -/
noncomputable def thresholdIdx (y : ℝ) : ℕ :=
  ⌊Real.log (Real.log y) / Real.log 2⌋₊

/-- Definitional unfolding of `thresholdIdx`. -/
lemma thresholdIdx_def (y : ℝ) :
    thresholdIdx y = ⌊Real.log (Real.log y) / Real.log 2⌋₊ := rfl

/-- The weighted Poisson partial sum `∑_{1 ≤ k ≤ v} (λ^k / k!) · (v - k + 1) / v`. -/
noncomputable def poissonWeightedSum (lam : ℝ) (v : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 v,
    (lam ^ k / (k.factorial : ℝ)) * ((((v - k + 1 : ℕ) : ℝ)) / (v : ℝ))

/-- Definitional unfolding of `poissonWeightedSum`. -/
lemma poissonWeightedSum_def (lam : ℝ) (v : ℕ) :
    poissonWeightedSum lam v =
      ∑ k ∈ Finset.Icc 1 v,
        (lam ^ k / (k.factorial : ℝ)) * ((((v - k + 1 : ℕ) : ℝ)) / (v : ℝ)) := rfl

/-- Evaluation of `transitionExp` at `δ = 1` recovers `fordEta`. -/
lemma transitionExp_one : transitionExp 1 = fordEta := by
  have hlog4 : (1 : ℝ) / Real.log 4 < 1 := by
    rw [div_lt_one (Real.log_pos (by norm_num))]
    have h2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
    linarith
  simp only [transitionExp, fordEta, not_le.mpr hlog4, ↓reduceIte, one_mul]

/-- Value of the right branch of `transitionExp` at the critical point `δ = 1 / log 4`. -/
lemma transitionExp_right_at_critical :
    (1 / Real.log 4) - (1 + Real.log ((1 / Real.log 4) * Real.log 2)) / Real.log 2 =
      1 - 1 / Real.log 4 := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
  have hprod : (1 / Real.log 4) * Real.log 2 = (2 : ℝ)⁻¹ := by
    rw [hlog4]; field_simp [hlog2.ne']
  rw [hprod, Real.log_inv, hlog4]
  field_simp [hlog2.ne']
  ring

/-- `transitionExp` is differentiable at the critical point `δ = 1 / log 4` with derivative `-1`. -/
theorem hasDerivAt_transitionExp_critical :
    HasDerivAt transitionExp (-1) (1 / Real.log 4) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
  have hc_pos : (0 : ℝ) < 1 / Real.log 4 := div_pos one_pos (Real.log_pos (by norm_num))
  have hleft : HasDerivWithinAt (fun δ : ℝ ↦ 1 - δ) (-1) (Set.Iic (1 / Real.log 4))
      (1 / Real.log 4) := by
    have h := (hasDerivAt_const (1 / Real.log 4) (1 : ℝ)).sub (hasDerivAt_id (1 / Real.log 4))
    have h' : HasDerivAt (fun δ : ℝ ↦ 1 - δ) (-1) (1 / Real.log 4) := by
      simpa [Pi.sub_def] using h
    exact h'.hasDerivWithinAt
  have hright_at : HasDerivAt
      (fun δ : ℝ ↦ δ - (1 + Real.log (δ * Real.log 2)) / Real.log 2) (-1) (1 / Real.log 4) := by
    have hmul : HasDerivAt (fun δ : ℝ ↦ δ * Real.log 2) (Real.log 2) (1 / Real.log 4) := by
      simpa using (hasDerivAt_id (1 / Real.log 4)).mul_const (Real.log 2)
    have harg : (1 / Real.log 4) * Real.log 2 ≠ 0 := (mul_pos hc_pos hlog2).ne'
    have hlog : HasDerivAt (fun δ : ℝ ↦ Real.log (δ * Real.log 2))
        (Real.log 2 / ((1 / Real.log 4) * Real.log 2)) (1 / Real.log 4) := hmul.log harg
    have hdiv : HasDerivAt (fun δ : ℝ ↦ (1 + Real.log (δ * Real.log 2)) / Real.log 2)
        ((Real.log 2 / ((1 / Real.log 4) * Real.log 2)) / Real.log 2) (1 / Real.log 4) := by
      simpa using (hlog.const_add 1).div_const (Real.log 2)
    have hsub := (hasDerivAt_id (1 / Real.log 4)).sub hdiv
    refine hsub.congr_deriv ?_
    rw [hlog4]; field_simp [hlog2.ne']; ring
  have hleft' : HasDerivWithinAt transitionExp (-1) (Set.Iic (1 / Real.log 4)) (1 / Real.log 4) :=
    hleft.congr (fun δ hδ ↦ by
      unfold transitionExp; split_ifs with h
      · rfl
      · exact absurd (Set.mem_Iic.mp hδ) h)
      (by
        unfold transitionExp; split_ifs with h
        · rfl
        · exact absurd le_rfl h)
  have hright' : HasDerivWithinAt transitionExp (-1) (Set.Ici (1 / Real.log 4)) (1 / Real.log 4) :=
    hright_at.hasDerivWithinAt.congr (fun δ hδ ↦ by
      rcases eq_or_lt_of_le (Set.mem_Ici.mp hδ) with rfl | hlt
      · unfold transitionExp; split_ifs with h
        · exact transitionExp_right_at_critical.symm
        · exact absurd le_rfl h
      · unfold transitionExp; split_ifs with h
        · exact absurd h (not_le.mpr hlt)
        · rfl)
      (by unfold transitionExp; split_ifs with h
          · exact transitionExp_right_at_critical.symm
          · exact absurd le_rfl h)
  have hunion : HasDerivWithinAt transitionExp (-1)
      (Set.Iic (1 / Real.log 4) ∪ Set.Ici (1 / Real.log 4)) (1 / Real.log 4) :=
    hleft'.union hright'
  rw [Set.Iic_union_Ici] at hunion
  exact hasDerivWithinAt_univ.mp hunion

/-- For `y > e`, the phase-transition factor `δ ↦ E(y; δ)` is continuous at `δ = 1 / log 4`. -/
theorem continuousAt_transitionFactor_critical {y : ℝ} (hy : Real.exp 1 < y) :
    ContinuousAt (transitionFactor y) (1 / Real.log 4) := by
  have hlogy : 1 < Real.log y := by
    have := Real.log_lt_log (Real.exp_pos 1) hy
    rwa [Real.log_exp] at this
  have hll : 0 < Real.log (Real.log y) := Real.log_pos hlogy
  let L := Real.log (Real.log y)
  have hval_right :
      1 / (L ^ ((3 : ℝ) / 2) * max (((1 / Real.log 4) - 1 / Real.log 4) ^ 2) (1 / L)) =
        1 / Real.sqrt L := by
    have hmax : max (((1 / Real.log 4) - 1 / Real.log 4) ^ 2) (1 / L) = 1 / L := by
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact max_eq_right (by positivity)
    rw [hmax, Real.sqrt_eq_rpow]
    have hpow : L ^ ((3 : ℝ) / 2) * (1 / L) = L ^ ((1 : ℝ) / 2) := by
      rw [mul_one_div, ← Real.rpow_sub_one hll.ne']
      congr 1; norm_num
    rw [hpow]
  have hval_left :
      max (1 / Real.log 4 - 1 / Real.log 4) (1 / Real.sqrt L) = 1 / Real.sqrt L := by
    simp only [sub_self]
    exact max_eq_right (by positivity)
  have hcont_left : ContinuousWithinAt (transitionFactor y) (Set.Iic (1 / Real.log 4))
      (1 / Real.log 4) := by
    have hc : ContinuousAt (fun δ : ℝ ↦ max (1 / Real.log 4 - δ) (1 / Real.sqrt L))
        (1 / Real.log 4) := by fun_prop
    exact hc.continuousWithinAt.congr
      (fun δ hδ ↦ by
        unfold transitionFactor; split_ifs with h
        · rfl
        · exact absurd (Set.mem_Iic.mp hδ) h)
      (by
        unfold transitionFactor; split_ifs with h
        · rfl
        · exact absurd le_rfl h)
  have hcont_right : ContinuousWithinAt (transitionFactor y) (Set.Ici (1 / Real.log 4))
      (1 / Real.log 4) := by
    have hden_pos :
        0 < L ^ ((3 : ℝ) / 2) * max ((1 / Real.log 4 - 1 / Real.log 4) ^ 2) (1 / L) := by
      positivity
    have hc : ContinuousAt
        (fun δ : ℝ ↦ 1 / (L ^ ((3 : ℝ) / 2) * max ((δ - 1 / Real.log 4) ^ 2) (1 / L)))
        (1 / Real.log 4) :=
      continuousAt_const.div
        (continuousAt_const.mul (((continuousAt_id.sub continuousAt_const).pow 2).max
          continuousAt_const)) hden_pos.ne'
    refine hc.continuousWithinAt.congr (fun δ hδ ↦ ?_) ?_
    · rcases eq_or_lt_of_le (Set.mem_Ici.mp hδ) with rfl | hlt
      · unfold transitionFactor; split_ifs with h
        · exact hval_left.trans hval_right.symm
        · exact absurd le_rfl h
      · unfold transitionFactor; split_ifs with h
        · exact absurd h (not_le.mpr hlt)
        · rfl
    · unfold transitionFactor; split_ifs with h
      · exact hval_left.trans hval_right.symm
      · exact absurd le_rfl h
  exact continuousAt_iff_continuous_left_right.mpr ⟨hcont_left, hcont_right⟩

/-! ### Divisor Propinquity `L(a)`, `W(a)`, and Smooth Squarefree Integers -/

/-- The union of logarithmic divisor intervals `L_set(a) = ⋃_{d ∣ a} (log d - log 2, log d]`. -/
noncomputable def divisorIntervals (a : ℕ) : Set ℝ :=
  ⋃ d ∈ a.divisors, Set.Ioc (Real.log (d : ℝ) - Real.log 2) (Real.log (d : ℝ))

/-- Definitional unfolding of `divisorIntervals`. -/
lemma divisorIntervals_def (a : ℕ) :
    divisorIntervals a =
      ⋃ d ∈ a.divisors, Set.Ioc (Real.log (d : ℝ) - Real.log 2) (Real.log (d : ℝ)) := rfl

/-- Divisor propinquity measure `L(a) = meas(⋃_{d ∣ a} (log d - log 2, log d])`. -/
noncomputable def divisorPropinquity (a : ℕ) : ℝ :=
  (volume (divisorIntervals a)).toReal

/-- Definitional unfolding of `divisorPropinquity`. -/
lemma divisorPropinquity_def (a : ℕ) :
    divisorPropinquity a = (volume (divisorIntervals a)).toReal := rfl

/-- Count `W(a) = #{(d, d') : d ∣ a, d' ∣ a, |log(d / d')| ≤ log 2}` of close divisor pairs. -/
noncomputable def closeDivisorPairs (a : ℕ) : ℕ :=
  Set.ncard {p : ℕ × ℕ | p.1 ∈ a.divisors ∧ p.2 ∈ a.divisors ∧
    |Real.log ((p.1 : ℝ) / (p.2 : ℝ))| ≤ Real.log 2}

/-- Definitional unfolding of `closeDivisorPairs`. -/
lemma closeDivisorPairs_def (a : ℕ) :
    closeDivisorPairs a =
      Set.ncard {p : ℕ × ℕ | p.1 ∈ a.divisors ∧ p.2 ∈ a.divisors ∧
        |Real.log ((p.1 : ℝ) / (p.2 : ℝ))| ≤ Real.log 2} := rfl

/-- The set `P(z)` of squarefree positive integers whose prime factors are all at most `z`. -/
def smoothSquarefree (z : ℝ) : Set ℕ :=
  {a : ℕ | 1 ≤ a ∧ Squarefree a ∧ ∀ p ∈ a.primeFactors, (p : ℝ) ≤ z}

/-- Membership characterization of `smoothSquarefree`. -/
@[simp, grind =]
lemma mem_smoothSquarefree_iff {z : ℝ} {a : ℕ} :
    a ∈ smoothSquarefree z ↔ 1 ≤ a ∧ Squarefree a ∧ ∀ p ∈ a.primeFactors, (p : ℝ) ≤ z := Iff.rfl

/-! ### Smirnov Order Statistics and Simplex Regions -/

/-- The constrained simplex `S_k(u, v) = {0 ≤ ξ_1 ≤ ... ≤ ξ_k ≤ 1 : ξ_i ≥ (i - u) / v}`. -/
def smirnovRegion (k : ℕ) (u v : ℝ) : Set (Fin k → ℝ) :=
  {ξ | (∀ i, 0 ≤ ξ i) ∧ (∀ i, ξ i ≤ 1) ∧ Monotone ξ ∧
    ∀ i : Fin k, ((i.1 + 1 : ℝ) - u) / v ≤ ξ i}

/-- Membership characterization of `smirnovRegion`. -/
@[simp, grind =]
lemma mem_smirnovRegion_iff {k : ℕ} {u v : ℝ} {ξ : Fin k → ℝ} :
    ξ ∈ smirnovRegion k u v ↔
      (∀ i, 0 ≤ ξ i) ∧ (∀ i, ξ i ≤ 1) ∧ Monotone ξ ∧
        ∀ i : Fin k, ((i.1 + 1 : ℝ) - u) / v ≤ ξ i := Iff.rfl

/-- Generalized Smirnov probability `Q_k(u, v) = P(ξ_i ≥ (i - u) / v for 1 ≤ i ≤ k)` for the order
statistics `ξ_1 ≤ ... ≤ ξ_k` of `k` i.i.d. `Uniform(0, 1)` samples. -/
noncomputable def smirnovProb (k : ℕ) (u v : ℝ) : ℝ :=
  (Measure.pi fun _ : Fin k ↦ TauCeti.Probability.uniformMeasure 0 1).real
    {x : Fin k → ℝ | ∀ i : Fin k,
      ((i.1 + 1 : ℝ) - u) / v ≤ TauCeti.orderStatistic i x}

/-- Definitional unfolding of `smirnovProb`. -/
lemma smirnovProb_def (k : ℕ) (u v : ℝ) :
    smirnovProb k u v =
      (Measure.pi fun _ : Fin k ↦ TauCeti.Probability.uniformMeasure 0 1).real
        {x : Fin k → ℝ | ∀ i : Fin k,
          ((i.1 + 1 : ℝ) - u) / v ≤ TauCeti.orderStatistic i x} := rfl

/-- The weak barrier event `B = ⋂_{i=1}^k {ξ_i ≥ (i - 1) / v}` for uniform order statistics. -/
def weakBarrierEvent (k : ℕ) (v : ℝ) : Set (Fin k → ℝ) :=
  {x | ∀ i : Fin k, ((i.1 : ℝ)) / v ≤ TauCeti.orderStatistic i x}

/-- Membership characterization of `weakBarrierEvent`. -/
@[simp, grind =]
lemma mem_weakBarrierEvent_iff {k : ℕ} {v : ℝ} {x : Fin k → ℝ} :
    x ∈ weakBarrierEvent k v ↔ ∀ i : Fin k, ((i.1 : ℝ)) / v ≤ TauCeti.orderStatistic i x := Iff.rfl

/-- The strong barrier event `B_strong` of Lemma 6.2 for uniform order statistics. -/
noncomputable def strongBarrierEvent (k : ℕ) (v C ε : ℝ) : Set (Fin k → ℝ) :=
  {x | ∀ i : Fin k,
    max (((i.1 : ℝ)) / v)
      (((i.1 + 1 : ℝ) + ((min (i.1 + 1) (k - (i.1 + 1)) : ℕ) : ℝ) ^ ((1 : ℝ) / 6 - ε) - C) / v)
      ≤ TauCeti.orderStatistic i x}

/-- Membership characterization of `strongBarrierEvent`. -/
@[simp, grind =]
lemma mem_strongBarrierEvent_iff {k : ℕ} {v C ε : ℝ} {x : Fin k → ℝ} :
    x ∈ strongBarrierEvent k v C ε ↔
      ∀ i : Fin k,
        max (((i.1 : ℝ)) / v)
          (((i.1 + 1 : ℝ) +
            ((min (i.1 + 1) (k - (i.1 + 1)) : ℕ) : ℝ) ^ ((1 : ℝ) / 6 - ε) - C) / v)
          ≤ TauCeti.orderStatistic i x := Iff.rfl

/-- The lower-bound barrier region `Y_k(ṽ, C)` of Lemma 3.6 in `[0, 1]^k`. -/
def lowerBarrierRegion (k M : ℕ) (vTilde C : ℝ) : Set (Fin k → ℝ) :=
  {ξ | (∀ i, 0 ≤ ξ i) ∧ (∀ i, ξ i ≤ 1) ∧ Monotone ξ ∧
    (∀ i : ℕ, 1 ≤ i → M + i ^ 2 ≤ k →
      (∀ h1 : M + i ^ 2 - 1 < k, (i : ℝ) / vTilde < ξ ⟨M + i ^ 2 - 1, h1⟩) ∧
      (∀ h2 : k - (M + i ^ 2) < k, ξ ⟨k - (M + i ^ 2), h2⟩ < 1 - (i : ℝ) / vTilde)) ∧
    ∀ i : Fin k,
      max (i.1 : ℝ)
        ((i.1 + 1 : ℝ) + ((min (i.1 + 1) (k - (i.1 + 1)) : ℕ) : ℝ) ^ ((1 : ℝ) / 7) - C)
        ≤ vTilde * ξ i}

/-- Membership characterization of `lowerBarrierRegion`. -/
@[simp, grind =]
lemma mem_lowerBarrierRegion_iff {k M : ℕ} {vTilde C : ℝ} {ξ : Fin k → ℝ} :
    ξ ∈ lowerBarrierRegion k M vTilde C ↔
      (∀ i, 0 ≤ ξ i) ∧ (∀ i, ξ i ≤ 1) ∧ Monotone ξ ∧
        (∀ i : ℕ, 1 ≤ i → M + i ^ 2 ≤ k →
          (∀ h1 : M + i ^ 2 - 1 < k, (i : ℝ) / vTilde < ξ ⟨M + i ^ 2 - 1, h1⟩) ∧
          (∀ h2 : k - (M + i ^ 2) < k, ξ ⟨k - (M + i ^ 2), h2⟩ < 1 - (i : ℝ) / vTilde)) ∧
        ∀ i : Fin k,
          max (i.1 : ℝ)
            ((i.1 + 1 : ℝ) + ((min (i.1 + 1) (k - (i.1 + 1)) : ℕ) : ℝ) ^ ((1 : ℝ) / 7) - C)
            ≤ vTilde * ξ i := Iff.rfl

/-- The ordered unit simplex `{ξ ∈ [0, 1]^k : ξ_1 ≤ ... ≤ ξ_k}`. -/
def upperSimplexRegion (k : ℕ) : Set (Fin k → ℝ) :=
  {ξ | (∀ i, 0 ≤ ξ i) ∧ (∀ i, ξ i ≤ 1) ∧ Monotone ξ}

/-- Membership characterization of `upperSimplexRegion`. -/
@[simp, grind =]
lemma mem_upperSimplexRegion_iff {k : ℕ} {ξ : Fin k → ℝ} :
    ξ ∈ upperSimplexRegion k ↔ (∀ i, 0 ≤ ξ i) ∧ (∀ i, ξ i ≤ 1) ∧ Monotone ξ := Iff.rfl

/-- The integrand `min_{0 ≤ j ≤ k} 2^{-j} (2^{v ξ_1} + ... + 2^{v ξ_j} + 1)` of `U_k(v)`. -/
noncomputable def upperIntegrand (k : ℕ) (v : ℝ) (ξ : Fin k → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun j : Fin (k + 1) ↦
    (2 : ℝ) ^ (-(j.1 : ℝ)) *
      ((∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < j.1), (2 : ℝ) ^ (v * ξ i)) + 1)

/-- Definitional unfolding of `upperIntegrand`. -/
lemma upperIntegrand_def (k : ℕ) (v : ℝ) (ξ : Fin k → ℝ) :
    upperIntegrand k v ξ =
      Finset.univ.inf' Finset.univ_nonempty fun j : Fin (k + 1) ↦
        (2 : ℝ) ^ (-(j.1 : ℝ)) *
          ((∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < j.1), (2 : ℝ) ^ (v * ξ i)) + 1) := rfl

/-- The upper-bound multivariate simplex integral `U_k(v)` (eq. (4.3)). -/
noncomputable def upperSimplexIntegral (k : ℕ) (v : ℝ) : ℝ :=
  ∫ ξ in upperSimplexRegion k, upperIntegrand k v ξ

/-- Definitional unfolding of `upperSimplexIntegral`. -/
lemma upperSimplexIntegral_def (k : ℕ) (v : ℝ) :
    upperSimplexIntegral k v = ∫ ξ in upperSimplexRegion k, upperIntegrand k v ξ := rfl

/-- The auxiliary region `T(k, v, γ)` of Section 4 (Koukoulopoulos Lemma 3.3.3). -/
def upperBarrierRegion (k : ℕ) (v γ : ℝ) : Set (Fin k → ℝ) :=
  {ξ | ξ ∈ upperSimplexRegion k ∧
    ∀ j : Fin k,
      (2 : ℝ) ^ ((j.1 + 1 : ℝ) - γ) ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 ≤ j.1), (2 : ℝ) ^ (v * ξ i)}

/-- Membership characterization of `upperBarrierRegion`. -/
@[simp, grind =]
lemma mem_upperBarrierRegion_iff {k : ℕ} {v γ : ℝ} {ξ : Fin k → ℝ} :
    ξ ∈ upperBarrierRegion k v γ ↔
      ξ ∈ upperSimplexRegion k ∧
        ∀ j : Fin k,
          (2 : ℝ) ^ ((j.1 + 1 : ℝ) - γ) ≤
            ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 ≤ j.1), (2 : ℝ) ^ (v * ξ i) := Iff.rfl

end Papers.arxiv_2603_19212
