module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong Liu, "Ramp, Plateau, and Wormholes
   without Averaging, and Hyper-non-perturbative Structures in Gravity", arXiv:2608.02743 (v2),
   https://arxiv.org/abs/2608.02743. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.LSeries.Dirichlet

/-!
# Ramp in Distributions of Zeros of the Riemann Zeta Function without Averaging

Formalization of Appendix A of `arXiv:2608.02743v2`
(`erratic_draft_revised.tex`, lines 3248--3330):

* Smooth Weyl-like zero density `riemannSmoothDensity` and truncated prime-power oscillatory
  density `riemannOscSum` (`eqs A.1-A.3`).
* Product-to-sum cosine identity `riemannOsc_cos_mul_cos`, expanded product
  `riemannOscSum_mul_eq`, unique prime-power log pairing `primeLog_mul_eq_iff`,
  exact diagonal extraction via time averaging `tendsto_riemannOscSum_prod_bohrMean`, and its
  complex real-part form `riemannDiagSum_eq_re`.
* Uniform convergence of higher prime-power traversals (`k ≥ 2`) for `1 ≤ σ`, logarithmic
  derivative identity `-ζ'(s)/ζ(s) = ∑_p ∑_{k ≥ 1} log p / p^{ks}` and differentiated identity
  `∂_s(ζ'/ζ)(s) = ∑_p ∑_{k ≥ 1} k (log p)^2 / p^{ks}`, plus splitting into the
  singular `k = 1` sum and a uniformly bounded `k ≥ 2` remainder.
* Laurent expansion of `∂_s(ζ'/ζ)(s)` near `s = 1`, evaluation along `s = 1 - iω`, Case-1
  erratum disproof `eq_A_9_erratum` for the omitted `(2π²)⁻¹` factor in the middle expression of
  `eq (A.9)`, sharp repair `eq_A_9_repair` recovering `-(2π² ω²)⁻¹`, and non-vacuity witnesses.

All theorems are proved under standard Lean axioms.

## Source correspondence

* `erratic_draft_revised.tex` (`arXiv:2608.02743v2`), Appendix A:
  `\label{eyn}`, and the unlabelled equations `(A.1)`--`(A.3)`,
  `(A.5)`, and `(A.9)`.

## Formalization Notes

* In `eq (A.9)` (line 3317), the middle expression `Re ∂_s(ζ'/ζ)|_{s = 1 - iω}` omits the factor
  `(2π²)⁻¹` carried from `\label{ywn}`: `Re ∂_s(ζ'/ζ)|_{s = 1 - iω} = -ω⁻² + O(1)`, so adding
  `(2π² ω²)⁻¹` diverges to `-∞` as `ω → 0` (`eq_A_9_erratum`). Restoring `(2π²)⁻¹` recovers the
  universal ramp `-(2π² ω²)⁻¹ + O(1)` (`eq_A_9_repair`).
-/

public section

namespace Papers.arxiv_2608_02743

open Asymptotics Filter MeasureTheory Set
open scoped Interval Topology ArithmeticFunction.vonMangoldt

/-! ### Smooth and Oscillatory Riemann Zero Density -/

section SmoothAndOscillatory

/-- Smooth Weyl-like background density `(2π)⁻¹ log(t / (2π))` of Riemann zeta zeros. -/
noncomputable def riemannSmoothDensity (t : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * Real.log (t / (2 * Real.pi))

/-- Definitional unfolding for `riemannSmoothDensity`. -/
theorem riemannSmoothDensity_def :
    riemannSmoothDensity = fun t : ℝ ↦ (2 * Real.pi)⁻¹ * Real.log (t / (2 * Real.pi)) := by rfl

@[simp] theorem riemannSmoothDensity_apply (t : ℝ) :
    riemannSmoothDensity t = (2 * Real.pi)⁻¹ * Real.log (t / (2 * Real.pi)) := by rfl

/-- Truncated prime-power oscillatory density over primes `P` and traversals `1 ≤ k ≤ K`. -/
noncomputable def riemannOscSum (P : Finset Nat.Primes) (K : ℕ) (t : ℝ) : ℝ :=
  -(Real.pi)⁻¹ *
    ∑ p ∈ P, ∑ k ∈ Finset.Icc 1 K,
      (Real.log (p : ℝ) / (p : ℝ) ^ ((k : ℝ) / 2)) * Real.cos ((k : ℝ) * t * Real.log (p : ℝ))

/-- Definitional unfolding for `riemannOscSum`. -/
theorem riemannOscSum_def :
    riemannOscSum = fun (P : Finset Nat.Primes) (K : ℕ) (t : ℝ) ↦ -(Real.pi)⁻¹ *
      ∑ p ∈ P, ∑ k ∈ Finset.Icc 1 K,
        (Real.log (p : ℝ) / (p : ℝ) ^ ((k : ℝ) / 2)) *
          Real.cos ((k : ℝ) * t * Real.log (p : ℝ)) := by rfl

@[simp] theorem riemannOscSum_apply (P : Finset Nat.Primes) (K : ℕ) (t : ℝ) :
    riemannOscSum P K t = -(Real.pi)⁻¹ *
      ∑ p ∈ P, ∑ k ∈ Finset.Icc 1 K,
        (Real.log (p : ℝ) / (p : ℝ) ^ ((k : ℝ) / 2)) *
          Real.cos ((k : ℝ) * t * Real.log (p : ℝ)) := by rfl

/-- Filtered diagonal prime-power sum
`(2π²)⁻¹ ∑_{p ∈ P} ∑_{1 ≤ k ≤ K} (log p)² / p^k cos(kω log p)`. -/
noncomputable def riemannDiagSum (P : Finset Nat.Primes) (K : ℕ) (ω : ℝ) : ℝ :=
  (2 * Real.pi ^ 2)⁻¹ *
    ∑ p ∈ P, ∑ k ∈ Finset.Icc 1 K,
      ((Real.log (p : ℝ)) ^ 2 / (p : ℝ) ^ k) * Real.cos ((k : ℝ) * ω * Real.log (p : ℝ))

/-- Definitional unfolding for `riemannDiagSum`. -/
theorem riemannDiagSum_def :
    riemannDiagSum = fun (P : Finset Nat.Primes) (K : ℕ) (ω : ℝ) ↦ (2 * Real.pi ^ 2)⁻¹ *
      ∑ p ∈ P, ∑ k ∈ Finset.Icc 1 K,
        ((Real.log (p : ℝ)) ^ 2 / (p : ℝ) ^ k) * Real.cos ((k : ℝ) * ω * Real.log (p : ℝ)) := by
  rfl

@[simp] theorem riemannDiagSum_apply (P : Finset Nat.Primes) (K : ℕ) (ω : ℝ) :
    riemannDiagSum P K ω = (2 * Real.pi ^ 2)⁻¹ *
      ∑ p ∈ P, ∑ k ∈ Finset.Icc 1 K,
        ((Real.log (p : ℝ)) ^ 2 / (p : ℝ) ^ k) * Real.cos ((k : ℝ) * ω * Real.log (p : ℝ)) := by
  rfl

end SmoothAndOscillatory

/-! ### Cosine Product Split, Prime Diagonal Pairing, and Bohr Mean Extraction -/

section DiagonalPairing

/-- Product-to-sum cosine decomposition for shifted prime-power oscillatory phases. -/
theorem riemannOsc_cos_mul_cos (p p' : Nat.Primes) (k k' : ℕ) (t ω : ℝ) :
    Real.cos ((k : ℝ) * (t + ω / 2) * Real.log (p : ℝ)) *
        Real.cos ((k' : ℝ) * (t - ω / 2) * Real.log (p' : ℝ)) =
      2⁻¹ * Real.cos (((k : ℝ) * Real.log (p : ℝ) + (k' : ℝ) * Real.log (p' : ℝ)) * t +
          (ω / 2) * ((k : ℝ) * Real.log (p : ℝ) - (k' : ℝ) * Real.log (p' : ℝ))) +
      2⁻¹ * Real.cos (((k : ℝ) * Real.log (p : ℝ) - (k' : ℝ) * Real.log (p' : ℝ)) * t +
          (ω / 2) * ((k : ℝ) * Real.log (p : ℝ) + (k' : ℝ) * Real.log (p' : ℝ))) := by
  let a := (k : ℝ) * (t + ω / 2) * Real.log (p : ℝ)
  let b := (k' : ℝ) * (t - ω / 2) * Real.log (p' : ℝ)
  have h1 : ((k : ℝ) * Real.log (p : ℝ) + (k' : ℝ) * Real.log (p' : ℝ)) * t +
      (ω / 2) * ((k : ℝ) * Real.log (p : ℝ) - (k' : ℝ) * Real.log (p' : ℝ)) = a + b := by
    dsimp only [a, b]; ring
  have h2 : ((k : ℝ) * Real.log (p : ℝ) - (k' : ℝ) * Real.log (p' : ℝ)) * t +
      (ω / 2) * ((k : ℝ) * Real.log (p : ℝ) + (k' : ℝ) * Real.log (p' : ℝ)) = a - b := by
    dsimp only [a, b]; ring
  rw [h1, h2, Real.cos_add, Real.cos_sub]; dsimp only [a, b]; ring

/-- Expanded double prime-power sum for the shifted oscillatory product. -/
theorem riemannOscSum_mul_eq (P : Finset Nat.Primes) (K : ℕ) (t ω : ℝ) :
    riemannOscSum P K (t + ω / 2) * riemannOscSum P K (t - ω / 2) =
      (Real.pi ^ 2)⁻¹ *
        ∑ p ∈ P, ∑ p' ∈ P, ∑ k ∈ Finset.Icc 1 K, ∑ k' ∈ Finset.Icc 1 K,
          (Real.log (p : ℝ) * Real.log (p' : ℝ) /
            ((p : ℝ) ^ ((k : ℝ) / 2) * (p' : ℝ) ^ ((k' : ℝ) / 2))) *
          (Real.cos ((k : ℝ) * (t + ω / 2) * Real.log (p : ℝ)) *
            Real.cos ((k' : ℝ) * (t - ω / 2) * Real.log (p' : ℝ))) := by
  simp only [riemannOscSum_apply]
  rw [mul_mul_mul_comm, show (-(Real.pi)⁻¹) * (-(Real.pi)⁻¹) = (Real.pi ^ 2)⁻¹ by ring]; congr 1
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p' _ ↦ ?_
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k' _ ↦ by ring

private lemma prime_one_lt_real (p : Nat.Primes) : (1 : ℝ) < (p : ℝ) := by
  exact_mod_cast p.prop.one_lt

private lemma prime_pos_real (p : Nat.Primes) : (0 : ℝ) < (p : ℝ) :=
  zero_lt_one.trans (prime_one_lt_real p)

private lemma prime_log_pos (p : Nat.Primes) : 0 < Real.log (p : ℝ) :=
  Real.log_pos (prime_one_lt_real p)

private lemma prime_log_coe (p : Nat.Primes) : (Real.log (p : ℝ) : ℂ) = Complex.log (p : ℂ) := by
  rw [show (p : ℂ) = ((p : ℝ) : ℂ) from by norm_cast, Complex.ofReal_log (prime_pos_real p).le]

/-- Positivity of the prime-power phase frequency `k * log p` for `1 ≤ k`. -/
theorem primeLog_mul_pos (p : Nat.Primes) {k : ℕ} (hk : 1 ≤ k) :
    0 < (k : ℝ) * Real.log (p : ℝ) := mul_pos (by exact_mod_cast hk) (prime_log_pos p)

/-- The sum frequency `k * log p + k' * log p'` is strictly positive for `1 ≤ k, k'`. -/
theorem primeLog_mul_add_pos (p p' : Nat.Primes) {k k' : ℕ} (hk : 1 ≤ k) (hk' : 1 ≤ k') :
    0 < (k : ℝ) * Real.log (p : ℝ) + (k' : ℝ) * Real.log (p' : ℝ) :=
  add_pos (primeLog_mul_pos p hk) (primeLog_mul_pos p' hk')

private lemma prime_pow_eq_iff (p p' : Nat.Primes) {k k' : ℕ} (hk : 1 ≤ k) (hk' : 1 ≤ k') :
    (p : ℕ) ^ k = (p' : ℕ) ^ k' ↔ p = p' ∧ k = k' := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have hdvd : (p : ℕ) ∣ (p' : ℕ) ^ k' := h ▸ dvd_pow_self (p : ℕ) (by omega)
  have hpeq : p = p' := Subtype.ext <|
    (Nat.prime_dvd_prime_iff_eq p.prop p'.prop).mp (p.prop.dvd_of_dvd_pow hdvd)
  subst hpeq; exact ⟨rfl, Nat.pow_right_injective p.prop.two_le h⟩

/-- Unique prime-power pairing: `k * log p = k' * log p'` for `1 ≤ k, k'` forces `p = p'`
and `k = k'`. -/
theorem primeLog_mul_eq_iff (p p' : Nat.Primes) {k k' : ℕ} (hk : 1 ≤ k) (hk' : 1 ≤ k') :
    (k : ℝ) * Real.log (p : ℝ) = (k' : ℝ) * Real.log (p' : ℝ) ↔ p = p' ∧ k = k' := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have hpowR : (p : ℝ) ^ k = (p' : ℝ) ^ k' :=
    Real.log_injOn_pos (Set.mem_Ioi.mpr (pow_pos (prime_pos_real p) k))
      (Set.mem_Ioi.mpr (pow_pos (prime_pos_real p') k')) (by simpa [Real.log_pow] using h)
  exact (prime_pow_eq_iff p p' hk hk').mp (by exact_mod_cast hpowR)

private lemma tendsto_inv_mul_integral_cos (α φ : ℝ) :
    Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, Real.cos (α * t + φ))
      atTop (𝓝 (if α = 0 then Real.cos φ else 0)) := by
  by_cases hα : α = 0
  · subst hα; simp only [zero_mul, zero_add, ite_true]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hT.ne', one_mul]
  · simp only [hα, ite_false]
    have hderiv (t : ℝ) : HasDerivAt (fun x : ℝ ↦ Real.sin (α * x + φ) / α)
        (Real.cos (α * t + φ)) t := by
      have h1 : HasDerivAt (fun x : ℝ ↦ α * x + φ) α t := by
        simpa using ((hasDerivAt_id t).const_mul α).add_const φ
      simpa [mul_div_cancel_right₀ _ hα] using
        ((Real.hasDerivAt_sin (α * t + φ)).comp t h1).div_const α
    have hint (T : ℝ) : T⁻¹ * ∫ t in (0 : ℝ)..T, Real.cos (α * t + φ) =
        T⁻¹ * ((Real.sin (α * T + φ) - Real.sin φ) / α) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
        (Continuous.intervalIntegrable (by fun_prop) _ _), mul_zero, zero_add, sub_div]
    refine squeeze_zero_norm' ?_ (by simpa using tendsto_inv_atTop_zero.const_mul (2 / |α|))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    rw [hint T, norm_mul, Real.norm_eq_abs, abs_inv, abs_of_pos hT, Real.norm_eq_abs, abs_div,
      mul_comm T⁻¹]
    refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (abs_nonneg α))
      (inv_nonneg.mpr hT.le)
    calc |Real.sin (α * T + φ) - Real.sin φ|
        ≤ |Real.sin (α * T + φ)| + |Real.sin φ| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
      _ = 2 := by norm_num

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (l : ι → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun T ↦ ∑ i ∈ s, f i T) atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma rpow_half_mul_self_eq_pow (p : Nat.Primes) (k : ℕ) :
    (p : ℝ) ^ ((k : ℝ) / 2) * (p : ℝ) ^ ((k : ℝ) / 2) = (p : ℝ) ^ k := by
  rw [← Real.rpow_add (prime_pos_real p), add_halves, Real.rpow_natCast]

/-- Time-average (Bohr mean) extraction of the diagonal prime-power sum from the shifted product
of truncated oscillatory densities. -/
theorem tendsto_riemannOscSum_prod_bohrMean (P : Finset Nat.Primes) (K : ℕ) (ω : ℝ) :
    Tendsto
      (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T,
        riemannOscSum P K (t + ω / 2) * riemannOscSum P K (t - ω / 2))
      atTop (𝓝 (riemannDiagSum P K ω)) := by
  classical
  let Q := (P ×ˢ Finset.Icc 1 K) ×ˢ (P ×ˢ Finset.Icc 1 K)
  let c : (Nat.Primes × ℕ) × (Nat.Primes × ℕ) → ℝ := fun q ↦
    Real.log (q.1.1 : ℝ) * Real.log (q.2.1 : ℝ) /
      ((q.1.1 : ℝ) ^ ((q.1.2 : ℝ) / 2) * (q.2.1 : ℝ) ^ ((q.2.2 : ℝ) / 2))
  let αp : (Nat.Primes × ℕ) × (Nat.Primes × ℕ) → ℝ := fun q ↦
    (q.1.2 : ℝ) * Real.log (q.1.1 : ℝ) + (q.2.2 : ℝ) * Real.log (q.2.1 : ℝ)
  let αm : (Nat.Primes × ℕ) × (Nat.Primes × ℕ) → ℝ := fun q ↦
    (q.1.2 : ℝ) * Real.log (q.1.1 : ℝ) - (q.2.2 : ℝ) * Real.log (q.2.1 : ℝ)
  have hrew (t : ℝ) :
      riemannOscSum P K (t + ω / 2) * riemannOscSum P K (t - ω / 2) =
        (Real.pi ^ 2)⁻¹ * ∑ q ∈ Q,
          (c q * 2⁻¹ * Real.cos (αp q * t + (ω / 2) * αm q) +
            c q * 2⁻¹ * Real.cos (αm q * t + (ω / 2) * αp q)) := by
    rw [riemannOscSum_mul_eq]; congr 1
    simp only [Q, Finset.sum_product]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun p' _ ↦
      Finset.sum_congr rfl fun k' _ ↦ ?_
    rw [riemannOsc_cos_mul_cos p p' k k' t ω]; simp only [c, αp, αm]; ring
  have hterm (q : (Nat.Primes × ℕ) × (Nat.Primes × ℕ)) (hq : q ∈ Q) :
      Tendsto
        (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T,
          (c q * 2⁻¹ * Real.cos (αp q * t + (ω / 2) * αm q) +
            c q * 2⁻¹ * Real.cos (αm q * t + (ω / 2) * αp q)))
        atTop (𝓝 (if q.1 = q.2 then
          c q * 2⁻¹ * Real.cos ((q.2.2 : ℝ) * ω * Real.log (q.2.1 : ℝ)) else 0)) := by
    have hk1 : 1 ≤ q.1.2 :=
      (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp hq).1).2).1
    have hk2 : 1 ≤ q.2.2 :=
      (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp hq).2).2).1
    have hαp_ne : αp q ≠ 0 := (primeLog_mul_add_pos q.1.1 q.2.1 hk1 hk2).ne'
    have hsum := ((tendsto_inv_mul_integral_cos (αp q) ((ω / 2) * αm q)).const_mul (c q * 2⁻¹)).add
      ((tendsto_inv_mul_integral_cos (αm q) ((ω / 2) * αp q)).const_mul (c q * 2⁻¹))
    have hEq (T : ℝ) :
        T⁻¹ * ∫ t in (0 : ℝ)..T,
          (c q * 2⁻¹ * Real.cos (αp q * t + (ω / 2) * αm q) +
            c q * 2⁻¹ * Real.cos (αm q * t + (ω / 2) * αp q)) =
        c q * 2⁻¹ * (T⁻¹ * ∫ t in (0 : ℝ)..T, Real.cos (αp q * t + (ω / 2) * αm q)) +
        c q * 2⁻¹ * (T⁻¹ * ∫ t in (0 : ℝ)..T, Real.cos (αm q * t + (ω / 2) * αp q)) := by
      rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]; ring
    refine (hsum.congr fun T ↦ (hEq T).symm).trans ?_
    simp only [hαp_ne, ite_false, mul_zero, zero_add]
    have hiff : αm q = 0 ↔ q.1 = q.2 := by
      rw [show αm q = (q.1.2 : ℝ) * Real.log (q.1.1 : ℝ) -
          (q.2.2 : ℝ) * Real.log (q.2.1 : ℝ) from rfl,
        sub_eq_zero, primeLog_mul_eq_iff q.1.1 q.2.1 hk1 hk2, Prod.ext_iff]
    by_cases hqq : q.1 = q.2
    · have harg : (ω / 2) * αp q = (q.2.2 : ℝ) * ω * Real.log (q.2.1 : ℝ) := by
        simp only [αp, hqq]; ring
      simp only [hiff.mpr hqq, hqq, ite_true, harg]; rfl
    · simp only [show αm q ≠ 0 from fun h ↦ hqq (hiff.mp h), hqq, ite_false, mul_zero]; rfl
  have hQlim := (tendsto_finset_sum_real Q _ _ hterm).const_mul (Real.pi ^ 2)⁻¹
  have hcongr (T : ℝ) :
      T⁻¹ * ∫ t in (0 : ℝ)..T,
          riemannOscSum P K (t + ω / 2) * riemannOscSum P K (t - ω / 2) =
        (Real.pi ^ 2)⁻¹ * ∑ q ∈ Q, T⁻¹ * ∫ t in (0 : ℝ)..T,
          (c q * 2⁻¹ * Real.cos (αp q * t + (ω / 2) * αm q) +
            c q * 2⁻¹ * Real.cos (αm q * t + (ω / 2) * αp q)) := by
    simp_rw [hrew]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum
      (fun q _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _), mul_left_comm, Finset.mul_sum]
  refine (hQlim.congr fun T ↦ (hcongr T).symm).trans ?_
  have hval :
      (Real.pi ^ 2)⁻¹ * ∑ q ∈ Q,
          (if q.1 = q.2 then
            c q * 2⁻¹ * Real.cos ((q.2.2 : ℝ) * ω * Real.log (q.2.1 : ℝ)) else 0) =
        riemannDiagSum P K ω := by
    rw [riemannDiagSum_apply]
    simp only [Q, Finset.sum_product, Finset.sum_ite_eq, Finset.mem_product]
    rw [show (2 * Real.pi ^ 2)⁻¹ = (Real.pi ^ 2)⁻¹ * 2⁻¹ by ring, mul_assoc]
    congr 1; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [hp, hk, and_self, ite_true, c, rpow_half_mul_self_eq_pow]; ring
  rw [hval]

private lemma prime_cpow_mul_eq (p : Nat.Primes) (k : ℕ) (z : ℂ) :
    ((p : ℂ) ^ k) ^ z = (p : ℂ) ^ (((k : ℕ) : ℂ) * z) := by
  have hp : (0 : ℝ) < (p : ℝ) := prime_pos_real p
  rw [show (p : ℂ) ^ k = (((p : ℝ) ^ k : ℝ) : ℂ) by norm_cast,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (pow_pos hp k).ne'),
    show (p : ℂ) = ((p : ℝ) : ℂ) by norm_cast,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne')]
  congr 1
  rw [← Complex.ofReal_log (pow_pos hp k).le, ← Complex.ofReal_log hp.le, Real.log_pow]
  push_cast; ring

/-- Complex real-part representation of the filtered diagonal prime-power sum. -/
theorem riemannDiagSum_eq_re (P : Finset Nat.Primes) (K : ℕ) (ω : ℝ) :
    riemannDiagSum P K ω =
      (2 * Real.pi ^ 2)⁻¹ *
        (∑ p ∈ P, ∑ k ∈ Finset.Icc 1 K,
          ((Real.log (p : ℝ) : ℂ) ^ 2 /
            ((p : ℂ) ^ k) ^ (1 - Complex.I * (ω : ℂ)))).re := by
  rw [riemannDiagSum_apply, Complex.re_sum]; congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Complex.re_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hp : (0 : ℝ) < (p : ℝ) := prime_pos_real p
  rw [prime_cpow_mul_eq]
  have hcpow : (p : ℂ) ^ (((k : ℕ) : ℂ) * (1 - Complex.I * (ω : ℂ))) =
      (((p : ℝ) ^ k : ℝ) : ℂ) *
        Complex.exp (-(((k : ℝ) * ω * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I) := by
    rw [show (p : ℂ) = ((p : ℝ) : ℂ) by norm_cast,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne'),
      ← Complex.ofReal_log hp.le,
      show ((Real.log (p : ℝ) : ℂ)) * (((k : ℕ) : ℂ) * (1 - Complex.I * (ω : ℂ))) =
        (((k : ℝ) * Real.log (p : ℝ) : ℝ) : ℂ) +
          (-(((k : ℝ) * ω * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_add, ← Complex.ofReal_exp, ← Real.log_pow, Real.exp_log (pow_pos hp k)]
  rw [hcpow, div_mul_eq_div_div,
    div_eq_mul_inv _ (Complex.exp (-(((k : ℝ) * ω * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I)),
    ← Complex.exp_neg, neg_mul, neg_neg,
    show (Real.log (p : ℝ) : ℂ) ^ 2 / (((p : ℝ) ^ k : ℝ) : ℂ) =
      (((Real.log (p : ℝ)) ^ 2 / (p : ℝ) ^ k : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

end DiagonalPairing

/-! ### Higher-Traversal Convergence (`k ≥ 2`) and Zeta Logarithmic Derivative Identity -/

section ZetaLogDerivSeries

private lemma summable_log_sq_div_nat_sq :
    Summable (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ (2 : ℕ)) := by
  have hdom := (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)).mul_left 16
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hdom
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog : Real.log (n : ℝ) ≤ 4 * (n : ℝ) ^ (1 / 4 : ℝ) := by
      have h := Real.log_le_rpow_div hn_pos.le (by norm_num : (0 : ℝ) < 1 / 4); linarith
    have hsq : (Real.log (n : ℝ)) ^ 2 ≤ 16 * (n : ℝ) ^ (1 / 2 : ℝ) := by
      have h1 := pow_le_pow_left₀
        (Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)) hlog 2
      have h2 : (4 * (n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = 16 * (n : ℝ) ^ (1 / 2 : ℝ) := by
        rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hn_pos.le]
        norm_num
      linarith
    have hpow : (n : ℝ) ^ (1 / 2 : ℝ) / (n : ℝ) ^ (2 : ℕ) = ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
      rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_sub hn_pos, ← Real.rpow_neg hn_pos.le]
      norm_num
    calc (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ (2 : ℕ)
        ≤ (16 * (n : ℝ) ^ (1 / 2 : ℝ)) / (n : ℝ) ^ (2 : ℕ) :=
          div_le_div_of_nonneg_right hsq (by positivity)
      _ = 16 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by rw [← hpow]; ring

private lemma hasSum_add_two_mul_inv_pow_add_two {x : ℝ} (hx : 1 < x) :
    HasSum (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) / x ^ (k + 2)) ((2 * x - 1) / (x * (x - 1) ^ 2)) := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hr0 : 0 ≤ x⁻¹ := inv_nonneg.mpr hx0.le
  have hr1 : x⁻¹ < 1 := inv_lt_one_of_one_lt₀ hx
  have hnorm : ‖x⁻¹‖ < 1 := by rw [Real.norm_of_nonneg hr0]; exact hr1
  have hsum := ((hasSum_coe_mul_geometric_of_norm_lt_one hnorm).mul_left (x ^ 2)⁻¹).add
    ((hasSum_geometric_of_lt_one hr0 hr1).mul_left (2 * (x ^ 2)⁻¹))
  have hval : (x ^ 2)⁻¹ * (x⁻¹ / (1 - x⁻¹) ^ 2) + 2 * (x ^ 2)⁻¹ * (1 - x⁻¹)⁻¹ =
      (2 * x - 1) / (x * (x - 1) ^ 2) := by
    have hxne : x ≠ 0 := hx0.ne'
    have hxm1 : x - 1 ≠ 0 := sub_ne_zero.mpr hx.ne'
    field_simp; ring
  rw [hval] at hsum
  exact hsum.congr_fun fun k ↦ by push_cast; rw [pow_add, div_eq_mul_inv, mul_inv, inv_pow]; ring

/-- Convergence of the weighted higher-traversal (`k ≥ 2`) prime-power sum
`∑_p ∑_{k ≥ 2} k (log p)² / p^{kσ}` for every `1 ≤ σ`. -/
theorem summable_higher_traversal_weighted {σ : ℝ} (hσ : 1 ≤ σ) :
    Summable (fun pk : Nat.Primes × ℕ ↦
      (((pk.2 + 2 : ℕ) : ℝ) * (Real.log (pk.1 : ℝ)) ^ 2) /
        (pk.1 : ℝ) ^ (((pk.2 + 2 : ℕ) : ℝ) * σ)) := by
  have hbase : Summable (fun pk : Nat.Primes × ℕ ↦
      (((pk.2 + 2 : ℕ) : ℝ) * (Real.log (pk.1 : ℝ)) ^ 2) / (pk.1 : ℝ) ^ (pk.2 + 2)) := by
    rw [summable_prod_of_nonneg (fun _ ↦ by positivity)]
    refine ⟨fun p ↦ ((hasSum_add_two_mul_inv_pow_add_two (prime_one_lt_real p)).mul_left
      ((Real.log (p : ℝ)) ^ 2)).summable.congr fun k ↦ by ring, ?_⟩
    refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ by positivity) (fun p ↦ ?_)
      ((summable_log_sq_div_nat_sq.comp_injective Subtype.val_injective).mul_left 8)
    have hp1 := prime_one_lt_real p
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.prop.two_le
    rw [(((hasSum_add_two_mul_inv_pow_add_two hp1).mul_left ((Real.log (p : ℝ)) ^ 2)).congr_fun
      fun k ↦ by ring).tsum_eq]
    have hfrac : (2 * (p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) - 1) ^ 2) ≤ 8 / (p : ℝ) ^ (2 : ℕ) := by
      have hden : (p : ℝ) * ((p : ℝ) / 2) ^ 2 ≤ (p : ℝ) * ((p : ℝ) - 1) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 2) (by linarith)
      calc (2 * (p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) - 1) ^ 2)
          ≤ (2 * (p : ℝ)) / ((p : ℝ) * ((p : ℝ) / 2) ^ 2) :=
            div_le_div₀ (by linarith) (by linarith) (by positivity) hden
        _ = 8 / (p : ℝ) ^ (2 : ℕ) := by
            have hp0 : (p : ℝ) ≠ 0 := by linarith
            field_simp; ring
    calc (Real.log (p : ℝ)) ^ 2 * ((2 * (p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) - 1) ^ 2))
        ≤ (Real.log (p : ℝ)) ^ 2 * (8 / (p : ℝ) ^ (2 : ℕ)) :=
          mul_le_mul_of_nonneg_left hfrac (sq_nonneg _)
      _ = 8 * ((Real.log (p : ℝ)) ^ 2 / (p : ℝ) ^ (2 : ℕ)) := by ring
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun pk ↦ ?_) hbase
  have hpow : (pk.1 : ℝ) ^ (pk.2 + 2) ≤ (pk.1 : ℝ) ^ (((pk.2 + 2 : ℕ) : ℝ) * σ) := by
    rw [← Real.rpow_natCast (pk.1 : ℝ) (pk.2 + 2)]
    exact Real.rpow_le_rpow_of_exponent_le (prime_one_lt_real pk.1).le
      (le_mul_of_one_le_right (by positivity) hσ)
  exact div_le_div_of_nonneg_left (by positivity) (pow_pos (prime_pos_real pk.1) _) hpow

/-- Convergence of the unweighted higher-traversal (`k ≥ 2`) prime-power sum
`∑_p ∑_{k ≥ 2} (log p)² / p^{kσ}` for every `1 ≤ σ`. -/
theorem summable_higher_traversal {σ : ℝ} (hσ : 1 ≤ σ) :
    Summable (fun pk : Nat.Primes × ℕ ↦
      (Real.log (pk.1 : ℝ)) ^ 2 / (pk.1 : ℝ) ^ (((pk.2 + 2 : ℕ) : ℝ) * σ)) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun pk ↦ ?_)
    (summable_higher_traversal_weighted hσ)
  refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (prime_pos_real pk.1).le _)
  have hk : (1 : ℝ) ≤ ((pk.2 + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  nlinarith [sq_nonneg (Real.log (pk.1 : ℝ))]

/-- Uniform bound on the complex weighted higher-traversal (`k ≥ 2`) sum across `1 ≤ s.re`. -/
theorem exists_bound_higher_traversal_weighted :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, 1 ≤ s.re →
      Summable (fun pk : Nat.Primes × ℕ ↦
        (((pk.2 + 2 : ℕ) : ℂ) * (Complex.log (pk.1 : ℂ)) ^ 2) /
          (pk.1 : ℂ) ^ (((pk.2 + 2 : ℕ) : ℂ) * s)) ∧
      ‖∑' p : Nat.Primes, ∑' k : ℕ,
        (((k + 2 : ℕ) : ℂ) * (Complex.log (p : ℂ)) ^ 2) /
          (p : ℂ) ^ (((k + 2 : ℕ) : ℂ) * s)‖ ≤ C := by
  let g : Nat.Primes × ℕ → ℝ := fun pk ↦
    (((pk.2 + 2 : ℕ) : ℝ) * (Real.log (pk.1 : ℝ)) ^ 2) /
      (pk.1 : ℝ) ^ (((pk.2 + 2 : ℕ) : ℝ) * 1)
  have hg : Summable g := summable_higher_traversal_weighted le_rfl
  refine ⟨∑' pk, g pk, tsum_nonneg fun _ ↦ by positivity, fun s hs ↦ ?_⟩
  have hnorm (pk : Nat.Primes × ℕ) :
      ‖(((pk.2 + 2 : ℕ) : ℂ) * (Complex.log (pk.1 : ℂ)) ^ 2) /
        (pk.1 : ℂ) ^ (((pk.2 + 2 : ℕ) : ℂ) * s)‖ ≤ g pk := by
    have hp := prime_pos_real pk.1
    rw [← prime_log_coe, norm_div, norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (prime_log_pos pk.1).le,
      show (pk.1 : ℂ) = ((pk.1 : ℝ) : ℂ) by norm_cast,
      Complex.norm_cpow_eq_rpow_re_of_pos hp,
      show ((((pk.2 + 2 : ℕ) : ℂ) * s).re) = ((pk.2 + 2 : ℕ) : ℝ) * s.re by simp]
    exact div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hp _)
      (Real.rpow_le_rpow_of_exponent_le (prime_one_lt_real pk.1).le
        (mul_le_mul_of_nonneg_left hs (by positivity)))
  have hsum := Summable.of_norm_bounded hg hnorm
  refine ⟨hsum, ?_⟩
  rw [← hsum.tsum_prod' hsum.prod_factor]
  exact (norm_tsum_le_tsum_norm hsum.norm).trans (hsum.norm.tsum_le_tsum hnorm hg)

private lemma primePow_injective :
    Function.Injective (fun pk : Nat.Primes × ℕ ↦ (pk.1 : ℕ) ^ (pk.2 + 1)) := by
  intro ⟨p₁, k₁⟩ ⟨p₂, k₂⟩ h
  have ⟨hp, hk⟩ := (prime_pow_eq_iff p₁ p₂ (Nat.succ_pos k₁) (Nat.succ_pos k₂)).mp h
  exact Prod.ext hp (Nat.succ.inj hk)

private lemma support_subset_range_primePow {f : ℕ → ℂ} (hf : ∀ n, ¬IsPrimePow n → f n = 0) :
    Function.support f ⊆ Set.range (fun pk : Nat.Primes × ℕ ↦ (pk.1 : ℕ) ^ (pk.2 + 1)) := by
  intro n hn
  have hpp : IsPrimePow n := by by_contra h; exact hn (hf n h)
  rcases hpp with ⟨p, k, hp, hk, rfl⟩
  exact ⟨(⟨p, hp.nat_prime⟩, k - 1), by simp [Nat.sub_add_cancel hk]⟩

private lemma LSeries_vonMangoldt_abscissa_lt {s : ℂ} (hs : 1 < s.re) :
    LSeries.abscissaOfAbsConv (fun n ↦ (Λ n : ℂ)) < (s.re : EReal) := by
  let σ : ℝ := (1 + s.re) / 2
  have h1σ : 1 < σ := by dsimp only [σ]; linarith
  have hσs : σ < s.re := by dsimp only [σ]; linarith
  have hsum := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (σ : ℂ)) (by simpa using h1σ)
  exact lt_of_le_of_lt (by simpa using hsum.abscissaOfAbsConv_le) (EReal.coe_lt_coe_iff.mpr hσs)

private lemma prime_pow_cpow (p : Nat.Primes) (k : ℕ) (s : ℂ) :
    (((p : ℕ) ^ (k + 1) : ℕ) : ℂ) ^ s = (p : ℂ) ^ (((k + 1 : ℕ) : ℂ) * s) := by
  simpa [Nat.cast_pow] using prime_cpow_mul_eq p (k + 1) s

private lemma term_logMul_vonMangoldt_primePow (s : ℂ) (pk : Nat.Primes × ℕ) :
    LSeries.term (LSeries.logMul (fun m ↦ (Λ m : ℂ))) s ((pk.1 : ℕ) ^ (pk.2 + 1)) =
      (((pk.2 + 1 : ℕ) : ℂ) * (Complex.log (pk.1 : ℂ)) ^ 2) /
        (pk.1 : ℂ) ^ (((pk.2 + 1 : ℕ) : ℂ) * s) := by
  have hne : (pk.1 : ℕ) ^ (pk.2 + 1) ≠ 0 := pow_ne_zero _ pk.1.prop.ne_zero
  rw [LSeries.term_of_ne_zero hne, LSeries.logMul,
    ArithmeticFunction.vonMangoldt_apply_pow (Nat.succ_ne_zero pk.2),
    ArithmeticFunction.vonMangoldt_apply_prime pk.1.prop, prime_pow_cpow]
  have hlogpow : Complex.log (((pk.1 : ℕ) ^ (pk.2 + 1) : ℕ) : ℂ) =
      ((pk.2 + 1 : ℕ) : ℂ) * Complex.log (pk.1 : ℂ) := by
    rw [show (((pk.1 : ℕ) ^ (pk.2 + 1) : ℕ) : ℂ) = (((pk.1 : ℝ) ^ (pk.2 + 1) : ℝ) : ℂ) by simp,
      ← Complex.ofReal_log (pow_pos (prime_pos_real pk.1) _).le, Real.log_pow, ← prime_log_coe]
    push_cast; rfl
  rw [hlogpow, prime_log_coe]; ring

/-- Prime-power expansion of the negative logarithmic derivative of the Riemann zeta function
for `1 < s.re`. -/
theorem neg_logDeriv_riemannZeta_eq_tsum {s : ℂ} (hs : 1 < s.re) :
    -(deriv riemannZeta s / riemannZeta s) =
      ∑' p : Nat.Primes, ∑' k : ℕ,
        Complex.log (p : ℂ) / (p : ℂ) ^ (((k + 1 : ℕ) : ℂ) * s) := by
  have hL : -(deriv riemannZeta s / riemannZeta s) = LSeries (fun n ↦ (Λ n : ℂ)) s := by
    rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs, neg_div]
  rw [hL]
  have hsupp : Function.support (fun n : ℕ ↦ LSeries.term (fun m ↦ (Λ m : ℂ)) s n) ⊆
      Set.range (fun pk : Nat.Primes × ℕ ↦ (pk.1 : ℕ) ^ (pk.2 + 1)) :=
    support_subset_range_primePow fun n hn ↦ by
      by_cases hn0 : n = 0
      · simp [hn0]
      · simp [LSeries.term_of_ne_zero hn0, ArithmeticFunction.vonMangoldt_apply, hn]
  have hbij : LSeries (fun n ↦ (Λ n : ℂ)) s =
      ∑' pk : Nat.Primes × ℕ, LSeries.term (fun m ↦ (Λ m : ℂ)) s ((pk.1 : ℕ) ^ (pk.2 + 1)) :=
    (primePow_injective.tsum_eq hsupp).symm
  have hterm (pk : Nat.Primes × ℕ) :
      LSeries.term (fun m ↦ (Λ m : ℂ)) s ((pk.1 : ℕ) ^ (pk.2 + 1)) =
        Complex.log (pk.1 : ℂ) / (pk.1 : ℂ) ^ (((pk.2 + 1 : ℕ) : ℂ) * s) := by
    rw [LSeries.term_of_ne_zero (pow_ne_zero _ pk.1.prop.ne_zero),
      ArithmeticFunction.vonMangoldt_apply_pow (Nat.succ_ne_zero pk.2),
      ArithmeticFunction.vonMangoldt_apply_prime pk.1.prop, prime_pow_cpow, prime_log_coe]
  have hsumP :=
    ((ArithmeticFunction.LSeriesSummable_vonMangoldt hs).comp_injective primePow_injective).congr
      hterm
  rw [hbij, tsum_congr hterm, hsumP.tsum_prod' hsumP.prod_factor]

/-- Differentiated prime-power series for `∂_s (ζ'/ζ)(s)` on the half-plane `1 < s.re`. -/
theorem deriv_logDeriv_riemannZeta_eq_tsum {s : ℂ} (hs : 1 < s.re) :
    deriv (fun z ↦ deriv riemannZeta z / riemannZeta z) s =
      ∑' p : Nat.Primes, ∑' k : ℕ,
        (((k + 1 : ℕ) : ℂ) * (Complex.log (p : ℂ)) ^ 2) /
          (p : ℂ) ^ (((k + 1 : ℕ) : ℂ) * s) := by
  have heq : (fun z ↦ deriv riemannZeta z / riemannZeta z) =ᶠ[𝓝 s]
      (fun z ↦ -LSeries (fun n ↦ (Λ n : ℂ)) z) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with z hz
    rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hz, neg_div, neg_neg]
  rw [heq.deriv_eq, deriv.fun_neg, LSeries_deriv (LSeries_vonMangoldt_abscissa_lt hs), neg_neg]
  have hsumN := LSeriesSummable_logMul_of_lt_re (LSeries_vonMangoldt_abscissa_lt hs)
  have hsupp : Function.support
      (fun n : ℕ ↦ LSeries.term (LSeries.logMul (fun m ↦ (Λ m : ℂ))) s n) ⊆
      Set.range (fun pk : Nat.Primes × ℕ ↦ (pk.1 : ℕ) ^ (pk.2 + 1)) :=
    support_subset_range_primePow fun n hn ↦ by
      by_cases hn0 : n = 0
      · simp [hn0]
      · simp [LSeries.term_of_ne_zero hn0, LSeries.logMul, ArithmeticFunction.vonMangoldt_apply, hn]
  have hbij : LSeries (LSeries.logMul (fun n ↦ (Λ n : ℂ))) s =
      ∑' pk : Nat.Primes × ℕ,
        LSeries.term (LSeries.logMul (fun m ↦ (Λ m : ℂ))) s ((pk.1 : ℕ) ^ (pk.2 + 1)) :=
    (primePow_injective.tsum_eq hsupp).symm
  have hsumP :=
    (hsumN.comp_injective primePow_injective).congr (term_logMul_vonMangoldt_primePow s)
  rw [hbij, tsum_congr (term_logMul_vonMangoldt_primePow s), hsumP.tsum_prod' hsumP.prod_factor]

/-- Decomposition of `∂_s (ζ'/ζ)(s)` into the singular `k = 1` prime sum and the uniformly
bounded `k ≥ 2` higher-traversal remainder on `1 < s.re`. -/
theorem deriv_logDeriv_riemannZeta_split {s : ℂ} (hs : 1 < s.re) :
    deriv (fun z ↦ deriv riemannZeta z / riemannZeta z) s =
      (∑' p : Nat.Primes, (Complex.log (p : ℂ)) ^ 2 / (p : ℂ) ^ s) +
      (∑' p : Nat.Primes, ∑' k : ℕ,
        (((k + 2 : ℕ) : ℂ) * (Complex.log (p : ℂ)) ^ 2) /
          (p : ℂ) ^ (((k + 2 : ℕ) : ℂ) * s)) := by
  rw [deriv_logDeriv_riemannZeta_eq_tsum hs]
  have hsumAll : Summable (fun pk : Nat.Primes × ℕ ↦
      (((pk.2 + 1 : ℕ) : ℂ) * (Complex.log (pk.1 : ℂ)) ^ 2) /
        (pk.1 : ℂ) ^ (((pk.2 + 1 : ℕ) : ℂ) * s)) :=
    ((LSeriesSummable_logMul_of_lt_re (LSeries_vonMangoldt_abscissa_lt hs)).comp_injective
      primePow_injective).congr (term_logMul_vonMangoldt_primePow s)
  have hsum1 : Summable (fun p : Nat.Primes ↦ (Complex.log (p : ℂ)) ^ 2 / (p : ℂ) ^ s) := by
    simpa [Function.comp_def] using hsumAll.comp_injective (i := fun p : Nat.Primes ↦ (p, 0))
      (fun _ _ h ↦ (Prod.ext_iff.mp h).1)
  have hsum2 := (exists_bound_higher_traversal_weighted.choose_spec.2 s hs.le).1
  have hsum2p : Summable (fun p : Nat.Primes ↦ ∑' k : ℕ,
      (((k + 2 : ℕ) : ℂ) * (Complex.log (p : ℂ)) ^ 2) /
        (p : ℂ) ^ (((k + 2 : ℕ) : ℂ) * s)) :=
    (hsum2.hasSum.prod_fiberwise fun p ↦ (hsum2.prod_factor p).hasSum).summable
  rw [← hsum1.tsum_add hsum2p]
  refine tsum_congr fun p ↦ ?_
  have h0 := (hsumAll.prod_factor p).tsum_eq_zero_add
  simpa [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using h0

end ZetaLogDerivSeries

/-! ### Laurent Expansion, Case-1 Erratum Disproof, and Sharp Ramp Repair -/

section LaurentAndRamp

/-- Laurent expansion of `∂_s (ζ'/ζ)(s)` near `s = 1`:
`∂_s (ζ'/ζ)(s) - (s - 1)⁻² = O(1)` as `s → 1`, `s ≠ 1`. -/
theorem deriv_logDeriv_riemannZeta_sub_isBigO :
    (fun s : ℂ ↦
      deriv (fun z ↦ deriv riemannZeta z / riemannZeta z) s - (s - 1) ^ (-2 : ℤ))
      =O[𝓝[≠] (1 : ℂ)] (fun _ ↦ (1 : ℂ)) := by
  let g : ℂ → ℂ := fun z ↦ deriv riemannZeta₁ z / riemannZeta₁ z
  obtain ⟨U, hU_sub, hU_open, h1U⟩ := mem_nhds_iff.mp riemannZeta₁_ne_zero_of_near_one
  have hg_diff : DifferentiableOn ℂ g U := fun z hz ↦
    ((differentiable_riemannZeta₁.deriv z).div (differentiable_riemannZeta₁ z)
      (hU_sub hz)).differentiableWithinAt
  have hdg_O : deriv g =O[𝓝[≠] (1 : ℂ)] (fun _ ↦ (1 : ℂ)) :=
    ((hg_diff.deriv hU_open).continuousOn.continuousAt
      (hU_open.mem_nhds h1U)).isBigO.mono nhdsWithin_le_nhds
  refine hdg_O.congr' ?_ .rfl
  obtain ⟨V, hV_sub, hV_open, h1V⟩ :=
    mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp log_deriv_riemannZeta_eq_neg_inv_sub_add)
  obtain ⟨W, hW_sub, hW_open, h1W⟩ :=
    mem_nhds_iff.mp (Filter.inter_mem (hV_open.mem_nhds h1V) (hU_open.mem_nhds h1U))
  refine eventually_nhdsWithin_iff.mpr ?_
  filter_upwards [hW_open.mem_nhds h1W] with s hs hsne
  have heq : (fun z ↦ deriv riemannZeta z / riemannZeta z) =ᶠ[𝓝 s]
      (fun z ↦ -(z - 1)⁻¹ + g z) := by
    filter_upwards [(hW_open.sdiff isClosed_singleton).mem_nhds ⟨hs, hsne⟩] with z ⟨hzW, hzne⟩
    exact hV_sub (hW_sub hzW).1 hzne
  have hinv : HasDerivAt (fun z : ℂ ↦ -(z - 1)⁻¹) ((s - 1) ^ (-2 : ℤ)) s := by
    have h1 : HasDerivAt (fun z : ℂ ↦ z - 1) 1 s := (hasDerivAt_id s).sub_const (1 : ℂ)
    convert (h1.fun_inv (sub_ne_zero.mpr hsne)).fun_neg using 1
    rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]; ring
  have hg_at : DifferentiableAt ℂ g s :=
    (hg_diff s (hW_sub hs).2).differentiableAt (hU_open.mem_nhds (hW_sub hs).2)
  rw [heq.deriv_eq, (hinv.fun_add hg_at.hasDerivAt).deriv, add_sub_cancel_left]

private lemma tendsto_one_sub_I_mul_nhdsWithin :
    Tendsto (fun ω : ℝ ↦ (1 : ℂ) - Complex.I * (ω : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have hcont : Continuous (fun ω : ℝ ↦ (1 : ℂ) - Complex.I * (ω : ℂ)) := by fun_prop
    simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with ω (hω : ω ≠ 0) h
    rcases mul_eq_zero.mp (sub_eq_self.mp h) with hI | hωc
    · exact Complex.I_ne_zero hI
    · exact hω (Complex.ofReal_eq_zero.mp hωc)

private lemma one_sub_I_mul_sub_one_zpow_neg_two (ω : ℝ) :
    (((1 : ℂ) - Complex.I * (ω : ℂ)) - 1) ^ (-2 : ℤ) = -(((ω ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) := by
  rw [show (1 : ℂ) - Complex.I * (ω : ℂ) - 1 = -(Complex.I * (ω : ℂ)) by ring,
    zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, neg_sq, mul_pow,
    Complex.I_sq, neg_one_mul, inv_neg]
  push_cast; rfl

/-- Evaluation of the real part of `∂_s (ζ'/ζ)(1 - iω)` near `ω = 0`:
`Re ∂_s (ζ'/ζ)(1 - iω) + ω⁻² = O(1)`. -/
theorem deriv_logDeriv_riemannZeta_re_add_inv_sq_isBigO :
    (fun ω : ℝ ↦
      (deriv (fun z ↦ deriv riemannZeta z / riemannZeta z)
        (1 - Complex.I * (ω : ℂ))).re + (ω ^ 2)⁻¹)
      =O[𝓝[≠] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) := by
  have hcomp := deriv_logDeriv_riemannZeta_sub_isBigO.comp_tendsto tendsto_one_sub_I_mul_nhdsWithin
  rw [Asymptotics.isBigO_iff] at hcomp ⊢
  rcases hcomp with ⟨C, hC⟩
  refine ⟨C, ?_⟩
  filter_upwards [hC] with ω hω
  simp only [Function.comp_apply, norm_one] at hω ⊢
  rw [one_sub_I_mul_sub_one_zpow_neg_two, sub_neg_eq_add] at hω
  have hre : (deriv (fun z ↦ deriv riemannZeta z / riemannZeta z)
      (1 - Complex.I * (ω : ℂ)) + (((ω ^ 2 : ℝ)⁻¹ : ℝ) : ℂ)).re =
      (deriv (fun z ↦ deriv riemannZeta z / riemannZeta z)
        (1 - Complex.I * (ω : ℂ))).re + (ω ^ 2)⁻¹ := by
    rw [Complex.add_re, Complex.ofReal_re]
  rw [Real.norm_eq_abs, ← hre]
  exact (Complex.abs_re_le_norm _).trans hω

/-- Sharp ramp asymptotic with the restored `(2π²)⁻¹` normalization factor:
`(2π²)⁻¹ Re ∂_s (ζ'/ζ)(1 - iω) + (2π² ω²)⁻¹ = O(1)` as `ω → 0`, `ω ≠ 0`. -/
theorem eq_A_9_repair :
    (fun ω : ℝ ↦
      (2 * Real.pi ^ 2)⁻¹ *
        (deriv (fun z ↦ deriv riemannZeta z / riemannZeta z)
          (1 - Complex.I * (ω : ℂ))).re +
      (2 * Real.pi ^ 2 * ω ^ 2)⁻¹)
      =O[𝓝[≠] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) := by
  refine (deriv_logDeriv_riemannZeta_re_add_inv_sq_isBigO.const_mul_left
    (2 * Real.pi ^ 2)⁻¹).congr' (Eventually.of_forall fun ω ↦ by rw [mul_inv]; ring) .rfl

/-- Disproof of the unnormalized asymptotic without `(2π²)⁻¹`:
`Re ∂_s (ζ'/ζ)(1 - iω) + (2π² ω²)⁻¹ → -∞` as `ω → 0`, `ω ≠ 0`. -/
theorem eq_A_9_erratum :
    Tendsto
      (fun ω : ℝ ↦
        (deriv (fun z ↦ deriv riemannZeta z / riemannZeta z)
          (1 - Complex.I * (ω : ℂ))).re +
        (2 * Real.pi ^ 2 * ω ^ 2)⁻¹)
      (𝓝[≠] (0 : ℝ)) atBot := by
  rcases Asymptotics.isBigO_iff.mp deriv_logDeriv_riemannZeta_re_add_inv_sq_isBigO with ⟨C, hC⟩
  have hcoeff : 0 < 1 - (2 * Real.pi ^ 2)⁻¹ := by
    have h2pi : (1 : ℝ) < 2 * Real.pi ^ 2 := by nlinarith [Real.two_le_pi]
    linarith [inv_lt_one_of_one_lt₀ h2pi]
  have hsq : Tendsto (fun ω : ℝ ↦ ω ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous (fun ω : ℝ ↦ ω ^ 2) := by fun_prop
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ω (hω : ω ≠ 0)
      exact sq_pos_of_ne_zero hω
  have hbot : Tendsto (fun ω : ℝ ↦ C - (1 - (2 * Real.pi ^ 2)⁻¹) * (ω ^ 2)⁻¹)
      (𝓝[≠] (0 : ℝ)) atBot := by
    have hneg := tendsto_neg_atTop_atBot.comp
      ((tendsto_inv_nhdsGT_zero.comp hsq).const_mul_atTop hcoeff)
    simpa [sub_eq_add_neg] using tendsto_const_nhds.add_atBot hneg
  refine tendsto_atBot_mono' (𝓝[≠] (0 : ℝ)) ?_ hbot
  filter_upwards [hC] with ω hω
  simp only [Real.norm_eq_abs, norm_one, mul_one] at hω
  have hle := (le_abs_self _).trans hω
  have hsplit : (deriv (fun z ↦ deriv riemannZeta z / riemannZeta z)
      (1 - Complex.I * (ω : ℂ))).re + (2 * Real.pi ^ 2 * ω ^ 2)⁻¹ =
      ((deriv (fun z ↦ deriv riemannZeta z / riemannZeta z)
        (1 - Complex.I * (ω : ℂ))).re + (ω ^ 2)⁻¹) -
      (1 - (2 * Real.pi ^ 2)⁻¹) * (ω ^ 2)⁻¹ := by rw [mul_inv]; ring
  linarith

/-- Consequence of `eq_A_9_erratum`: the unnormalized difference is not bounded near `ω = 0`. -/
theorem eq_A_9_erratum_not_isBigO :
    ¬ ((fun ω : ℝ ↦
        (deriv (fun z ↦ deriv riemannZeta z / riemannZeta z)
          (1 - Complex.I * (ω : ℂ))).re +
        (2 * Real.pi ^ 2 * ω ^ 2)⁻¹)
        =O[𝓝[≠] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ))) := by
  intro hO
  rcases Asymptotics.isBigO_iff.mp hO with ⟨C, hC⟩
  have hlt := eq_A_9_erratum.eventually (eventually_lt_atBot (-C))
  have hbot : ∀ᶠ ω in 𝓝[≠] (0 : ℝ), False := by
    filter_upwards [hC, hlt] with ω hω1 hω2
    simp only [Real.norm_eq_abs, norm_one, mul_one] at hω1
    linarith [neg_le_of_abs_le hω1]
  exact hbot.exists.choose_spec

end LaurentAndRamp

/-! ### Non-Vacuity Witnesses -/

section Witnesses

/-- Non-vacuity witness for diagonal prime-power pairing on `P = {2, 3}`, `K = 2`. -/
theorem witness_prime_diagonal :
    let P : Finset Nat.Primes := {⟨2, Nat.prime_two⟩, ⟨3, Nat.prime_three⟩}
    0 < riemannDiagSum P 2 0 ∧
      Tendsto
        (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T,
          riemannOscSum P 2 (t + 0 / 2) * riemannOscSum P 2 (t - 0 / 2))
        atTop (𝓝 (riemannDiagSum P 2 0)) := by
  intro P
  refine ⟨?_, tendsto_riemannOscSum_prod_bohrMean P 2 0⟩
  rw [riemannDiagSum_apply]
  refine mul_pos (by positivity) (Finset.sum_pos (fun p _ ↦ ?_)
    ⟨⟨2, Nat.prime_two⟩, Finset.mem_insert_self _ _⟩)
  refine Finset.sum_pos (fun k _ ↦ ?_) ⟨1, by simp⟩
  simp only [mul_zero, zero_mul, Real.cos_zero, mul_one]
  exact div_pos (sq_pos_of_pos (prime_log_pos p)) (pow_pos (prime_pos_real p) k)

/-- Non-vacuity witness for the repaired ramp asymptotic and the `s = 2` Dirichlet series split. -/
theorem witness_eq_A_9_repair :
    (∃ C δ : ℝ, 0 < δ ∧ ∀ ω : ℝ, ω ≠ 0 → |ω| < δ →
      |(2 * Real.pi ^ 2)⁻¹ *
          (deriv (fun z ↦ deriv riemannZeta z / riemannZeta z)
            (1 - Complex.I * (ω : ℂ))).re +
        (2 * Real.pi ^ 2 * ω ^ 2)⁻¹| ≤ C) ∧
    deriv (fun z ↦ deriv riemannZeta z / riemannZeta z) 2 =
      (∑' p : Nat.Primes, (Complex.log (p : ℂ)) ^ 2 / (p : ℂ) ^ (2 : ℂ)) +
      (∑' p : Nat.Primes, ∑' k : ℕ,
        (((k + 2 : ℕ) : ℂ) * (Complex.log (p : ℂ)) ^ 2) /
          (p : ℂ) ^ (((k + 2 : ℕ) : ℂ) * (2 : ℂ))) := by
  refine ⟨?_, deriv_logDeriv_riemannZeta_split (by norm_num : (1 : ℝ) < (2 : ℂ).re)⟩
  rcases Asymptotics.isBigO_iff.mp eq_A_9_repair with ⟨C, hC⟩
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hC
  rcases hC with ⟨δ, hδ, hball⟩
  refine ⟨C, δ, hδ, fun ω hω hlt ↦ ?_⟩
  simpa [Real.norm_eq_abs] using hball (by simpa [Real.dist_eq] using hlt) hω

end Witnesses

end Papers.arxiv_2608_02743
