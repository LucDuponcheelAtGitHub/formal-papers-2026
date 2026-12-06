module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William F. Klostermeyer, "Prime Nullspace
   Matrices and Even Dominating Sets", arXiv:2610.31475v3, https://arxiv.org/abs/2610.31475v3.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.LightsOut.GridSpectrum
public import PaperLib.NumberTheory.FibonacciPolynomial.CharTwo
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2610_31475.FastPolyVerify

import Mathlib.Tactic.Ring

/-!
# Incremental $\mathbb{F}_2[X]$ Range Verification and Even-Index Reduction

Supports exhaustive verification of Section 3 Updates (`prime2.tex`, `arXiv:2610.31475v3`)
below `10,000` via two mechanisms:

1. **Incremental Fibonacci-polynomial stepping (`checkStepLoop`, `checkRangeInc`)**: advances
   `(F_n(X), F_{n+1}(X))` and `(F_n(X + 1), F_{n+1}(X + 1))` across intervals `[lo, lo + cnt)`
   using two-step characteristic-two recurrences and verifies coprimality at odd indices outside
   `tenThousandNullspacePrimes`.
2. **Even-index algebraic reduction (`not_existsNullspaceMatrix_two_mul_of_not_dvd_three`)**: uses
   `F_{2k}(X) = X F_k(X)^2` over `ZMod 2` to rule out `(2k - 1) × (2k - 1)` nullspace matrices
   whenever `3 ∤ k` and `(k - 1) × (k - 1)` admits no nullspace matrix.
-/

public section

open PaperLib
open scoped Polynomial

namespace Papers.arxiv_2610_31475

/-- List of all `18` nullspace-primes strictly below `10,000`. -/
@[expose, nolint defsWithUnderscore] def tenThousandNullspacePrimes : List ℕ :=
  [5, 6, 17, 31, 33, 63, 127, 129, 171, 257, 511, 683, 2047, 2731, 2979, 3277, 3641, 8191]

/-- Definitional unfolding of `tenThousandNullspacePrimes`. -/
lemma tenThousandNullspacePrimes_def :
    tenThousandNullspacePrimes =
      [5, 6, 17, 31, 33, 63, 127, 129, 171, 257, 511, 683,
        2047, 2731, 2979, 3277, 3641, 8191] :=
  rfl

/-- Membership characterization for `tenThousandNullspacePrimes`. -/
lemma mem_tenThousandNullspacePrimes_iff (p : ℕ) :
    p ∈ tenThousandNullspacePrimes ↔
      p = 5 ∨ p = 6 ∨ p = 17 ∨ p = 31 ∨ p = 33 ∨ p = 63 ∨
        p = 127 ∨ p = 129 ∨ p = 171 ∨ p = 257 ∨ p = 511 ∨ p = 683 ∨
        p = 2047 ∨ p = 2731 ∨ p = 2979 ∨ p = 3277 ∨ p = 3641 ∨ p = 8191 := by
  simp [tenThousandNullspacePrimes]

section EvenReduction

private lemma zmod2_two_eq_zero' : (2 : (ZMod 2)[X]) = 0 := by
  simpa only [map_ofNat, Nat.cast_ofNat, map_zero] using
    congrArg Polynomial.C (CharP.cast_eq_zero (ZMod 2) 2)

private lemma fibonacciPoly_eval_one_charTwo (k : ℕ) :
    (Polynomial.fibonacciPoly (ZMod 2) k).eval 1 = if 3 ∣ k then 0 else 1 := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    rw [Polynomial.fibonacciPoly_add_two, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_X, one_mul, ih1, ih0]
    by_cases h0 : 3 ∣ k
    · have h1 : ¬ 3 ∣ k + 1 := by omega
      have h2 : ¬ 3 ∣ k + 2 := by omega
      simp [h0, h1, h2]
    · by_cases h1 : 3 ∣ k + 1
      · have h2 : ¬ 3 ∣ k + 2 := by omega
        simp [h0, h1, h2]
      · have h2 : 3 ∣ k + 2 := by omega
        simp only [h0, h1, h2, ↓reduceIte]
        decide

private lemma isCoprime_X_of_eval_zero_ne_zero {f : (ZMod 2)[X]} (hf : f.eval 0 ≠ 0) :
    IsCoprime Polynomial.X f := by
  have hz : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  have hev : f.eval 0 = 1 := hz _ hf
  have hc0 : f.coeff 0 = 1 := by simpa only [Polynomial.coeff_zero_eq_eval_zero] using hev
  have hdvd : Polynomial.X ∣ f - Polynomial.C (f.coeff 0) :=
    Polynomial.X_dvd_iff.mpr (by simp)
  rcases hdvd with ⟨q, hq⟩
  refine ⟨-q, 1, ?_⟩
  have hq' : f - 1 = Polynomial.X * q := by simpa [hc0] using hq
  calc
    (-q) * Polynomial.X + 1 * f = f - Polynomial.X * q := by ring
    _ = 1 := by rw [← hq']; ring

private lemma isCoprime_of_eval_one_ne_zero {f : (ZMod 2)[X]} (hf : f.eval 1 ≠ 0) :
    IsCoprime f (Polynomial.X + 1) := by
  let g : (ZMod 2)[X] := f.comp (Polynomial.X + 1)
  have hg : g.eval 0 ≠ 0 := by
    simpa [g, Polynomial.eval_comp] using hf
  rcases isCoprime_X_of_eval_zero_ne_zero hg with ⟨u, v, huv⟩
  refine ⟨v.comp (Polynomial.X + 1), u.comp (Polynomial.X + 1), ?_⟩
  have hcomp := congrArg (fun p : (ZMod 2)[X] ↦ p.comp (Polynomial.X + 1)) huv
  simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.X_comp,
    Polynomial.one_comp, g, Polynomial.comp_X_add_one_involutive] at hcomp
  simpa [mul_comm, add_comm] using hcomp

private lemma isCoprime_X_X_add_one :
    IsCoprime (Polynomial.X : (ZMod 2)[X]) (Polynomial.X + 1) := by
  refine ⟨1, 1, ?_⟩
  calc
    1 * (Polynomial.X : (ZMod 2)[X]) + 1 * (Polynomial.X + 1)
      = (2 : (ZMod 2)[X]) * Polynomial.X + 1 := by ring
    _ = 1 := by rw [zmod2_two_eq_zero', zero_mul, zero_add]

private lemma isCoprime_of_isUnit_gcd_poly {u v : (ZMod 2)[X]}
    (h : IsUnit (EuclideanDomain.gcd u v)) : IsCoprime u v := by
  rcases h with ⟨w, hw⟩
  refine ⟨EuclideanDomain.gcdA u v * (w⁻¹ : (ZMod 2)[X]ˣ),
    EuclideanDomain.gcdB u v * (w⁻¹ : (ZMod 2)[X]ˣ), ?_⟩
  calc
    EuclideanDomain.gcdA u v * (w⁻¹ : (ZMod 2)[X]ˣ) * u +
        EuclideanDomain.gcdB u v * (w⁻¹ : (ZMod 2)[X]ˣ) * v
      = (u * EuclideanDomain.gcdA u v + v * EuclideanDomain.gcdB u v) *
          (w⁻¹ : (ZMod 2)[X]ˣ) := by ring
    _ = EuclideanDomain.gcd u v * (w⁻¹ : (ZMod 2)[X]ˣ) := by
        rw [← EuclideanDomain.gcd_eq_gcd_ab]
    _ = 1 := by rw [← hw]; exact Units.mul_inv w

/-- If `k ≥ 2`, `3 ∤ k`, and no `(k - 1) × (k - 1)` nullspace matrix exists over `ZMod 2`, then
no `(2 * k - 1) × (2 * k - 1)` nullspace matrix exists over `ZMod 2`. -/
theorem not_existsNullspaceMatrix_two_mul_of_not_dvd_three {k : ℕ} (hk : 2 ≤ k)
    (hk3 : ¬ 3 ∣ k)
    (hno : ¬ Combinatorics.LightsOut.ExistsNullspaceMatrix (k - 1) (k - 1)) :
    ¬ Combinatorics.LightsOut.ExistsNullspaceMatrix (2 * k - 1) (2 * k - 1) := by
  have hk1 : 1 ≤ k - 1 := by omega
  have hks : (k - 1) + 1 = k := by omega
  have h2k1 : 1 ≤ 2 * k - 1 := by omega
  have h2ks : (2 * k - 1) + 1 = 2 * k := by omega
  rw [Combinatorics.LightsOut.existsNullspaceMatrix_iff_not_isUnit_gcd hk1 hk1, hks, not_not] at hno
  have hcop_k : IsCoprime (Polynomial.fibonacciPoly (ZMod 2) k)
      ((Polynomial.fibonacciPoly (ZMod 2) k).comp (Polynomial.X + 1)) :=
    isCoprime_of_isUnit_gcd_poly hno
  have hev : (Polynomial.fibonacciPoly (ZMod 2) k).eval 1 ≠ 0 := by
    rw [fibonacciPoly_eval_one_charTwo, ite_eq_right (fun hc ↦ absurd hc hk3)]
    decide
  have hcop_X_fk1 : IsCoprime Polynomial.X
      ((Polynomial.fibonacciPoly (ZMod 2) k).comp (Polynomial.X + 1)) := by
    have hev0 : ((Polynomial.fibonacciPoly (ZMod 2) k).comp (Polynomial.X + 1)).eval 0 ≠ 0 := by
      simpa [Polynomial.eval_comp] using hev
    exact isCoprime_X_of_eval_zero_ne_zero hev0
  have hcop_fk_X1 : IsCoprime (Polynomial.fibonacciPoly (ZMod 2) k) (Polynomial.X + 1) :=
    isCoprime_of_eval_one_ne_zero hev
  have hcop_left : IsCoprime (Polynomial.fibonacciPoly (ZMod 2) (2 * k))
      ((Polynomial.fibonacciPoly (ZMod 2) (2 * k)).comp (Polynomial.X + 1)) := by
    rw [Polynomial.fibonacciPoly_two_mul_charTwo, Polynomial.mul_comp, Polynomial.pow_comp,
      Polynomial.X_comp]
    refine IsCoprime.mul_left ?_ ?_
    · exact isCoprime_X_X_add_one.mul_right (hcop_X_fk1.pow_right)
    · exact (hcop_fk_X1.mul_right (hcop_k.pow_right)).pow_left
  rw [Combinatorics.LightsOut.existsNullspaceMatrix_iff_not_isUnit_gcd h2k1 h2k1, h2ks, not_not]
  rcases hcop_left with ⟨u, v, huv⟩
  refine isUnit_of_dvd_one ?_
  have hdvd : EuclideanDomain.gcd (Polynomial.fibonacciPoly (ZMod 2) (2 * k))
      ((Polynomial.fibonacciPoly (ZMod 2) (2 * k)).comp (Polynomial.X + 1)) ∣
      u * Polynomial.fibonacciPoly (ZMod 2) (2 * k) +
        v * (Polynomial.fibonacciPoly (ZMod 2) (2 * k)).comp (Polynomial.X + 1) :=
    dvd_add
      (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_left _ _) u)
      (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_right _ _) v)
  rwa [huv] at hdvd

end EvenReduction

section IncrementalLoop

/-- Incremental step loop verifying coprimality of `(F_n(X), F_n(X + 1))` for all odd integers
`n ∈ [lo, lo + cnt)` not divisible by any element of `tenThousandNullspacePrimes`. -/
@[expose, nolint defsWithUnderscore] def checkStepLoop (cnt n fa fb sa sb : ℕ) : Bool :=
  match cnt with
  | 0 => true
  | c + 1 =>
    let ok :=
      match Nat.beq (n % 2) 1 && !(tenThousandNullspacePrimes.any fun p ↦ Nat.beq (n % p) 0) with
      | true => isCoprimeNat n fa sa
      | false => true
    match ok with
    | false => false
    | true =>
      forceNat fb fun fb' ↦
      forceNat ((2 * fb) ^^^ fa) fun fc' ↦
      forceNat sb fun sb' ↦
      forceNat (((2 * sb) ^^^ sb) ^^^ sa) fun sc' ↦
      checkStepLoop c (n + 1) fb' fc' sb' sc'

/-- Incremental range verifier checking odd integers in `[lo, lo + cnt)` outside
`tenThousandNullspacePrimes`. -/
@[expose, nolint defsWithUnderscore] def checkRangeInc (lo cnt : ℕ) : Bool :=
  let d := Nat.log2 (lo + cnt + 2) + 1
  let (fa, fb) := fibF2 d 15 lo
  let sa := shift1F2 d fa
  let sb := shift1F2 d fb
  checkStepLoop cnt lo fa fb sa sb

private lemma not_existsNullspaceMatrix_of_isCoprime_fib {n : ℕ} (hn2 : 2 ≤ n)
    (hcop : IsCoprime (Polynomial.fibonacciPoly (ZMod 2) n)
      ((Polynomial.fibonacciPoly (ZMod 2) n).comp (Polynomial.X + 1))) :
    ¬ Combinatorics.LightsOut.ExistsNullspaceMatrix (n - 1) (n - 1) := by
  have hm1 : 1 ≤ n - 1 := by omega
  have hns : (n - 1) + 1 = n := by omega
  rw [Combinatorics.LightsOut.existsNullspaceMatrix_iff_not_isUnit_gcd hm1 hm1, hns, not_not]
  rcases hcop with ⟨u, v, huv⟩
  refine isUnit_of_dvd_one ?_
  have hdvd : EuclideanDomain.gcd (Polynomial.fibonacciPoly (ZMod 2) n)
      ((Polynomial.fibonacciPoly (ZMod 2) n).comp (Polynomial.X + 1)) ∣
      u * Polynomial.fibonacciPoly (ZMod 2) n +
        v * (Polynomial.fibonacciPoly (ZMod 2) n).comp (Polynomial.X + 1) :=
    dvd_add
      (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_left _ _) u)
      (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_right _ _) v)
  rwa [huv] at hdvd

private lemma checkStepLoop_sound (cnt n fa fb sa sb : ℕ)
    (hn2 : 2 ≤ n)
    (hfa : ofNatF2 fa = Polynomial.fibonacciPoly (ZMod 2) n)
    (hfb : ofNatF2 fb = Polynomial.fibonacciPoly (ZMod 2) (n + 1))
    (hsa : ofNatF2 sa = (Polynomial.fibonacciPoly (ZMod 2) n).comp (Polynomial.X + 1))
    (hsb : ofNatF2 sb = (Polynomial.fibonacciPoly (ZMod 2) (n + 1)).comp (Polynomial.X + 1))
    (hcheck : checkStepLoop cnt n fa fb sa sb = true) :
    ∀ m : ℕ, n ≤ m → m < n + cnt → m % 2 = 1 →
      (∀ p ∈ tenThousandNullspacePrimes, ¬ p ∣ m) →
      ¬ Combinatorics.LightsOut.ExistsNullspaceMatrix (m - 1) (m - 1) := by
  induction cnt generalizing n fa fb sa sb with
  | zero =>
    intro m hm1 hm2
    omega
  | succ c ih =>
    intro m hm1 hm2 hm_odd hndvd
    dsimp only [checkStepLoop] at hcheck
    cases hcond : Nat.beq (n % 2) 1 &&
        !(tenThousandNullspacePrimes.any fun p ↦ Nat.beq (n % p) 0) with
    | true =>
      rw [hcond] at hcheck
      dsimp only at hcheck
      cases hcop_bool : isCoprimeNat n fa sa with
      | false =>
        rw [hcop_bool] at hcheck
        simp at hcheck
      | true =>
        rw [hcop_bool] at hcheck
        dsimp only at hcheck
        simp only [forceNat_eq] at hcheck
        rcases eq_or_lt_of_le hm1 with rfl | hm_gt
        · have hcop : IsCoprime (Polynomial.fibonacciPoly (ZMod 2) n)
              ((Polynomial.fibonacciPoly (ZMod 2) n).comp (Polynomial.X + 1)) := by
            simpa [hfa, hsa] using isCoprime_of_isCoprimeNat n fa sa hcop_bool
          exact not_existsNullspaceMatrix_of_isCoprime_fib hn2 hcop
        · have hfc : ofNatF2 ((2 * fb) ^^^ fa) = Polynomial.fibonacciPoly (ZMod 2) (n + 2) := by
            rw [ofNatF2_xor, ofNatF2_two_mul, hfb, hfa, Polynomial.fibonacciPoly_add_two]
          have hsc : ofNatF2 (((2 * sb) ^^^ sb) ^^^ sa) =
              (Polynomial.fibonacciPoly (ZMod 2) (n + 2)).comp (Polynomial.X + 1) := by
            rw [ofNatF2_xor, ofNatF2_xor, ofNatF2_two_mul, hsb, hsa,
              Polynomial.fibonacciPoly_add_two, Polynomial.add_comp, Polynomial.mul_comp,
              Polynomial.X_comp]
            ring
          exact ih (n + 1) fb ((2 * fb) ^^^ fa) sb (((2 * sb) ^^^ sb) ^^^ sa) (by omega)
            hfb hfc hsb hsc hcheck m (by omega) (by omega) hm_odd hndvd
    | false =>
      rw [hcond] at hcheck
      dsimp only at hcheck
      simp only [forceNat_eq] at hcheck
      rcases eq_or_lt_of_le hm1 with rfl | hm_gt
      · exfalso
        have h1 : Nat.beq (n % 2) 1 = true := Nat.beq_eq.mpr hm_odd
        have h2 : tenThousandNullspacePrimes.any (fun p ↦ Nat.beq (n % p) 0) = false := by
          cases hany : tenThousandNullspacePrimes.any fun p ↦ Nat.beq (n % p) 0 with
          | false => rfl
          | true =>
            obtain ⟨p, hp_mem, hp_mod⟩ := List.any_eq_true.mp hany
            exact absurd (Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp hp_mod)) (hndvd p hp_mem)
        simp only [Bool.and_eq_false_iff, Bool.not_eq_false', h1, h2] at hcond
        cases hcond with
        | inl h => exact Bool.noConfusion h
        | inr h => exact Bool.noConfusion h
      · have hfc : ofNatF2 ((2 * fb) ^^^ fa) = Polynomial.fibonacciPoly (ZMod 2) (n + 2) := by
          rw [ofNatF2_xor, ofNatF2_two_mul, hfb, hfa, Polynomial.fibonacciPoly_add_two]
        have hsc : ofNatF2 (((2 * sb) ^^^ sb) ^^^ sa) =
            (Polynomial.fibonacciPoly (ZMod 2) (n + 2)).comp (Polynomial.X + 1) := by
          rw [ofNatF2_xor, ofNatF2_xor, ofNatF2_two_mul, hsb, hsa,
            Polynomial.fibonacciPoly_add_two, Polynomial.add_comp, Polynomial.mul_comp,
            Polynomial.X_comp]
          ring
        exact ih (n + 1) fb ((2 * fb) ^^^ fa) sb (((2 * sb) ^^^ sb) ^^^ sa) (by omega)
          hfb hfc hsb hsc hcheck m (by omega) (by omega) hm_odd hndvd

/-- Soundness of `checkRangeInc`: truth implies that no odd `n ∈ [lo, lo + cnt)` outside
`tenThousandNullspacePrimes` admits an `(n - 1) × (n - 1)` nullspace matrix over `ZMod 2`. -/
theorem not_existsNullspaceMatrix_odd_of_checkRangeInc {lo cnt : ℕ}
    (hlo : 2 ≤ lo) (hhi : lo + cnt ≤ 32768)
    (hcheck : checkRangeInc lo cnt = true) :
    ∀ n : ℕ, lo ≤ n → n < lo + cnt → n % 2 = 1 →
      (∀ p ∈ tenThousandNullspacePrimes, ¬ p ∣ n) →
      ¬ Combinatorics.LightsOut.ExistsNullspaceMatrix (n - 1) (n - 1) := by
  rcases Nat.eq_zero_or_pos cnt with rfl | hcnt
  · intro n hn1 hn2
    omega
  · set d := Nat.log2 (lo + cnt + 2) + 1
    have hlog : lo + cnt + 2 < 2 ^ d := by
      simpa [d, Nat.log2_eq_log_two] using
        Nat.lt_pow_succ_log_self (by decide : 1 < 2) (lo + cnt + 2)
    have hf : lo < 2 ^ 15 := by omega
    have hd : lo + 1 ≤ 2 ^ d := by omega
    obtain ⟨hfa, hfb⟩ := ofNatF2_fibF2 d 15 lo hf hd
    have hfa_lt : (fibF2 d 15 lo).1 < pow2pow' d := by
      rw [pow2pow'_eq]
      have hdeg : (ofNatF2 (fibF2 d 15 lo).1).natDegree < 2 ^ d := by
        rw [hfa]
        rcases natDegree_fibonacciPoly_le lo with h | rfl
        · exact lt_of_lt_of_le h (by omega)
        · omega
      exact lt_two_pow_of_natDegree_lt Nat.one_le_two_pow hdeg
    have hfb_lt : (fibF2 d 15 lo).2 < pow2pow' d := by
      rw [pow2pow'_eq]
      have hdeg : (ofNatF2 (fibF2 d 15 lo).2).natDegree < 2 ^ d := by
        rw [hfb]
        rcases natDegree_fibonacciPoly_le (lo + 1) with h | h
        · exact lt_of_lt_of_le h hd
        · omega
      exact lt_two_pow_of_natDegree_lt Nat.one_le_two_pow hdeg
    have hsa : ofNatF2 (shift1F2 d (fibF2 d 15 lo).1) =
        (Polynomial.fibonacciPoly (ZMod 2) lo).comp (Polynomial.X + 1) := by
      rw [ofNatF2_shift1F2 d _ hfa_lt, hfa]
    have hsb : ofNatF2 (shift1F2 d (fibF2 d 15 lo).2) =
        (Polynomial.fibonacciPoly (ZMod 2) (lo + 1)).comp (Polynomial.X + 1) := by
      rw [ofNatF2_shift1F2 d _ hfb_lt, hfb]
    exact checkStepLoop_sound cnt lo (fibF2 d 15 lo).1 (fibF2 d 15 lo).2
      (shift1F2 d (fibF2 d 15 lo).1) (shift1F2 d (fibF2 d 15 lo).2)
      hlo hfa hfb hsa hsb hcheck

end IncrementalLoop

end Papers.arxiv_2610_31475
