module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artatrana Suna, Prasanta Kumar Ray, "On
   Mersenne-Bernoulli and Mersenne-Euler polynomials", arXiv:2607.01269 (v1),
   https://arxiv.org/abs/2607.01269. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_01269.Calculus

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Mersenne Moment Integrals and Closed-Form $M$-Binomial Recurrences

This module formalizes the polynomial moment integrals $\int_0^1 x^n B_{m,M}(x)\,d_M(x)$ and
$\int_0^1 x^n E_{m,M}(x)\,d_M(x)$ (Theorems 2.13 and 2.14) and the closed-form $M$-binomial
recurrences for the sequences $\{C_n\}$ and $\{D_n\}$ (Theorems 2.15 and 2.16) from Section 2
(lines 467–555) of Artatrana Suna and Prasanta Kumar Ray,
*On Mersenne-Bernoulli and Mersenne-Euler polynomials* (`arXiv:2607.01269v1`).

## Main declarations

- `mersenneMomentWeight`: the rational weight
  $w_{m,n,k} = (-1)^{k-1} \binom{n+1}{k}_M /
  (2^{\frac{n(n+1)-(n-k)(n-k+1)}{2}} \binom{m+k}{k}_M)$
- `mersenneIntegral_X_pow_mul_mersenneBernoulliPoly`,
  `mersenneIntegral_X_sq_mul_mersenneBernoulliPoly_one_ne_printed`: Theorem 2.13 (repaired formula
  from line 492) and counterexample to the printed $\frac{1}{2^n}$ prefactor at $(m, n) = (1, 2)$
- `mersenneIntegral_X_pow_mul_mersenneEulerPoly`,
  `mersenneIntegral_X_mul_mersenneEulerPoly_one_ne_printed`: Theorem 2.14 (repaired exponent
  $\frac{n(n+1)}{2} - 1$ in the trailing term) and counterexample at $(m, n) = (1, 1)$
- `mersenneRecSeqC`, `mersenneRecSeqC_eq`: Theorem 2.15, $C_n = (-1)^n 2^{\frac{n(n-1)}{2}}$
- `mersenneRecSeqD`, `mersenneRecSeqD_eq`, `sum_mersenneBinom_neg_one_pow_two_pow`:
  Theorem 2.16, $D_n = (-1)^n 2^{\frac{n(n-1)}{2}}$ and $M$-Pascal orthogonality

## Source correspondence

- `Bernoulli_Mersenne.tex`, Section 2 (lines 467–555):
  - Theorem at lines 467–472: `mersenneIntegral_X_pow_mul_mersenneBernoulliPoly`
  - Theorem at lines 495–501: `mersenneIntegral_X_pow_mul_mersenneEulerPoly`
  - Theorem at lines 521–526: `mersenneRecSeqC`, `mersenneRecSeqC_eq`
  - Theorem at lines 537–542: `mersenneRecSeqD`, `mersenneRecSeqD_eq`,
    `sum_mersenneBinom_neg_one_pow_two_pow`
-/

public section

open Finset

namespace Papers.arxiv_2607_01269

/-! ### Theorems 2.13 and 2.14: moment integrals $\int_0^1 x^n B_{m,M}(x)\,d_M(x)$ and
$\int_0^1 x^n E_{m,M}(x)\,d_M(x)$ -/

/-- Factorial ratio identity: for $k \le n$,
$\frac{1}{M_{n+1}} \frac{\binom{n+1}{k}_M}{\binom{m+k}{k}_M} =
\frac{M_n! M_m!}{M_{n+1-k}! M_{m+k}!}$. -/
private lemma one_div_mersenne_mul_binom_div_binom (m n k : ℕ) (hkn : k ≤ n) :
    (1 / (mersenne (n + 1) : ℚ)) * ((mersenneBinom (n + 1) k : ℚ) / (mersenneBinom (m + k) k : ℚ)) =
      ((mersenneFactorial n : ℚ) * (mersenneFactorial m : ℚ)) /
        ((mersenneFactorial (n + 1 - k) : ℚ) * (mersenneFactorial (m + k) : ℚ)) := by
  have h1 : (mersenneBinom (n + 1) k : ℚ) *
      ((mersenneFactorial k : ℚ) * (mersenneFactorial (n + 1 - k) : ℚ)) =
      (mersenneFactorial (n + 1) : ℚ) := by
    exact_mod_cast mersenneBinom_mul_factorial (by omega : k ≤ n + 1)
  have h2 : (mersenneBinom (m + k) k : ℚ) *
      ((mersenneFactorial k : ℚ) * (mersenneFactorial m : ℚ)) =
      (mersenneFactorial (m + k) : ℚ) := by
    have h := mersenneBinom_mul_factorial (n := m + k) (k := k) (by omega : k ≤ m + k)
    rw [Nat.add_sub_cancel] at h
    exact_mod_cast h
  have hfac : (mersenneFactorial (n + 1) : ℚ) =
      (mersenneFactorial n : ℚ) * (mersenne (n + 1) : ℚ) := by
    exact_mod_cast mersenneFactorial_succ n
  have hbin_pos : ∀ a b : ℕ, b ≤ a → (mersenneBinom a b : ℚ) ≠ 0 := by
    intro a b hba
    have hpos : 0 < mersenneBinom a b := by
      have hf := mersenneBinom_mul_factorial hba
      by_contra h0
      simp only [not_lt, Nat.le_zero] at h0
      rw [h0, zero_mul] at hf
      exact mersenneFactorial_ne_zero a hf.symm
    exact Nat.cast_ne_zero.mpr hpos.ne'
  have hb_mk := hbin_pos (m + k) k (by omega)
  have hm_n1 : (mersenne (n + 1) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mersenne_pos.mpr (Nat.succ_pos n)).ne'
  have hf_k : (mersenneFactorial k : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mersenneFactorial_ne_zero k)
  have hf_nk : (mersenneFactorial (n + 1 - k) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mersenneFactorial_ne_zero (n + 1 - k))
  have hf_mk : (mersenneFactorial (m + k) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mersenneFactorial_ne_zero (m + k))
  have hb1_eq : (mersenneBinom (n + 1) k : ℚ) =
      (mersenneFactorial (n + 1) : ℚ) /
        ((mersenneFactorial k : ℚ) * (mersenneFactorial (n + 1 - k) : ℚ)) := by
    rw [eq_div_iff (mul_ne_zero hf_k hf_nk)]; exact h1
  have hb2_eq : (mersenneBinom (m + k) k : ℚ) =
      (mersenneFactorial (m + k) : ℚ) /
        ((mersenneFactorial k : ℚ) * (mersenneFactorial m : ℚ)) := by
    have hf_m : (mersenneFactorial m : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (mersenneFactorial_ne_zero m)
    rw [eq_div_iff (mul_ne_zero hf_k hf_m)]; exact h2
  rw [hb1_eq, hb2_eq, hfac]
  have hf_m : (mersenneFactorial m : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mersenneFactorial_ne_zero m)
  field_simp

/-- The rational weight
$w_{m,n,k} = \frac{(-1)^{k-1} \binom{n+1}{k}_M}{2^{\frac{n(n+1)-(n-k)(n-k+1)}{2}} \binom{m+k}{k}_M}$
appearing in Theorems 2.13 and 2.14. -/
def mersenneMomentWeight (m n k : ℕ) : ℚ :=
  (-1 : ℚ) ^ (k - 1) * (mersenneBinom (n + 1) k : ℚ) /
    ((2 : ℚ) ^ ((n * (n + 1) - (n - k) * (n - k + 1)) / 2) * (mersenneBinom (m + k) k : ℚ))

/-- Definitional unfolding of `mersenneMomentWeight`. -/
theorem mersenneMomentWeight_def (m n k : ℕ) :
    mersenneMomentWeight m n k =
      (-1 : ℚ) ^ (k - 1) * (mersenneBinom (n + 1) k : ℚ) /
        ((2 : ℚ) ^ ((n * (n + 1) - (n - k) * (n - k + 1)) / 2) *
          (mersenneBinom (m + k) k : ℚ)) := by
  rw [mersenneMomentWeight]

private lemma one_div_mersenne_mul_mersenneMomentWeight (m n k : ℕ) (hkn : k ≤ n) :
    (1 / (mersenne (n + 1) : ℚ)) * mersenneMomentWeight m n k =
      (-1 : ℚ) ^ (k - 1) / (2 : ℚ) ^ ((n * (n + 1) - (n - k) * (n - k + 1)) / 2) *
        (((mersenneFactorial n : ℚ) * (mersenneFactorial m : ℚ)) /
          ((mersenneFactorial (n + 1 - k) : ℚ) * (mersenneFactorial (m + k) : ℚ))) := by
  have h := one_div_mersenne_mul_binom_div_binom m n k hkn
  simp only [mersenneMomentWeight]
  calc
    (1 / (mersenne (n + 1) : ℚ)) *
        ((-1 : ℚ) ^ (k - 1) * (mersenneBinom (n + 1) k : ℚ) /
          ((2 : ℚ) ^ ((n * (n + 1) - (n - k) * (n - k + 1)) / 2) *
            (mersenneBinom (m + k) k : ℚ)))
        = (-1 : ℚ) ^ (k - 1) / (2 : ℚ) ^ ((n * (n + 1) - (n - k) * (n - k + 1)) / 2) *
            ((1 / (mersenne (n + 1) : ℚ)) *
              ((mersenneBinom (n + 1) k : ℚ) / (mersenneBinom (m + k) k : ℚ))) := by ring
    _ = (-1 : ℚ) ^ (k - 1) / (2 : ℚ) ^ ((n * (n + 1) - (n - k) * (n - k + 1)) / 2) *
          (((mersenneFactorial n : ℚ) * (mersenneFactorial m : ℚ)) /
            ((mersenneFactorial (n + 1 - k) : ℚ) * (mersenneFactorial (m + k) : ℚ))) := by rw [h]

private lemma mersenneMomentWeight_one (m n : ℕ) (hn : 1 ≤ n) :
    (1 / (mersenne (n + 1) : ℚ)) * mersenneMomentWeight m n 1 =
      1 / ((2 : ℚ) ^ n * (mersenne (m + 1) : ℚ)) := by
  rw [one_div_mersenne_mul_mersenneMomentWeight m n 1 hn, Nat.sub_self, pow_zero,
    Nat.add_sub_cancel]
  have hexp : (n * (n + 1) - (n - 1) * (n - 1 + 1)) / 2 = n := by
    have h1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
    rw [h1]
    have hmul1 : n * (n + 1) = n * n + n := by ring
    have hmul2 : (n - 1) * n + n = n * n := by
      calc
        (n - 1) * n + n = (n - 1 + 1) * n := by ring
        _ = n * n := by rw [Nat.sub_add_cancel hn]
    omega
  rw [hexp]
  have hfac : (mersenneFactorial (m + 1) : ℚ) =
      (mersenneFactorial m : ℚ) * (mersenne (m + 1) : ℚ) := by
    exact_mod_cast mersenneFactorial_succ m
  have hfn : (mersenneFactorial n : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mersenneFactorial_ne_zero n)
  have hfm : (mersenneFactorial m : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mersenneFactorial_ne_zero m)
  have hmm : (mersenne (m + 1) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mersenne_pos.mpr (Nat.succ_pos m)).ne'
  rw [hfac]
  field_simp

private lemma mersenneMomentWeight_shift (m n k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (1 / (mersenne (n + 2) : ℚ)) * mersenneMomentWeight m (n + 1) (k + 1) =
      -((mersenne (n + 1) : ℚ) / ((2 : ℚ) ^ (n + 1) * (mersenne (m + 1) : ℚ))) *
        ((1 / (mersenne (n + 1) : ℚ)) * mersenneMomentWeight (m + 1) n k) := by
  rw [one_div_mersenne_mul_mersenneMomentWeight m (n + 1) (k + 1) (by omega),
    one_div_mersenne_mul_mersenneMomentWeight (m + 1) n k hkn]
  have hexp : ((n + 1) * (n + 2) - (n + 1 - (k + 1)) * (n + 1 - (k + 1) + 1)) / 2 =
      (n + 1) + (n * (n + 1) - (n - k) * (n - k + 1)) / 2 := by
    have hsub : n + 1 - (k + 1) = n - k := by omega
    rw [hsub]
    have hquad : (n + 1) * (n + 2) = 2 * (n + 1) + n * (n + 1) := by ring
    have hle : (n - k) * (n - k + 1) ≤ n * (n + 1) :=
      Nat.mul_le_mul (Nat.sub_le n k) (Nat.add_le_add_right (Nat.sub_le n k) 1)
    omega
  have hsign : (-1 : ℚ) ^ (k + 1 - 1) = -(-1 : ℚ) ^ (k - 1) := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simp [pow_succ]
  have hsub : n + 1 + 1 - (k + 1) = n + 1 - k := by omega
  have hmk : m + (k + 1) = m + 1 + k := by omega
  have hfn : (mersenneFactorial (n + 1) : ℚ) =
      (mersenneFactorial n : ℚ) * (mersenne (n + 1) : ℚ) := by
    exact_mod_cast mersenneFactorial_succ n
  have hfm : (mersenneFactorial (m + 1) : ℚ) =
      (mersenneFactorial m : ℚ) * (mersenne (m + 1) : ℚ) := by
    exact_mod_cast mersenneFactorial_succ m
  have hmm : (mersenne (m + 1) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mersenne_pos.mpr (Nat.succ_pos m)).ne'
  rw [hexp, pow_add, hsign, hsub, hmk, hfn, hfm]
  field_simp

section MomentIntegrals

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Single-step integration-by-parts recurrence for $\int_0^1 x^n B_{m,M}(x)\,d_M(x)$ (line 485):
for $m \ge 1$ and $n \ge 1$,
$\int_0^1 x^n B_{m,M}(x)\,d_M(x) = \frac{1}{2^n} \left(\frac{B_{m+1,M}}{M_{m+1}} -
\frac{M_n}{M_{m+1}} \int_0^1 x^{n-1} B_{m+1,M}(x)\,d_M(x)\right)$. -/
private lemma mersenneIntegral_X_pow_mul_mersenneBernoulliPoly_step
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    mersenneIntegral (Polynomial.X ^ n * mersenneBernoulliPolyOver R m) 0 1 =
      algebraMap ℚ R (1 / (2 : ℚ) ^ n) *
        (algebraMap ℚ R (mersenneBernoulli (m + 1) / (mersenne (m + 1) : ℚ)) -
          algebraMap ℚ R ((mersenne n : ℚ) / (mersenne (m + 1) : ℚ)) *
            mersenneIntegral
              (Polynomial.X ^ (n - 1) * mersenneBernoulliPolyOver R (m + 1)) 0 1) := by
  have hcomp : (Polynomial.X ^ n : Polynomial R).comp (2 * Polynomial.X) =
      ((2 : R) ^ n) • Polynomial.X ^ n := by
    rw [Polynomial.X_pow_comp, mul_pow, ← Polynomial.C_ofNat, ← Polynomial.C_pow,
      ← Polynomial.smul_eq_C_mul]
  have hderivB : mersenneDeriv
      (algebraMap ℚ R (1 / (mersenne (m + 1) : ℚ)) • mersenneBernoulliPolyOver R (m + 1)) =
      mersenneBernoulliPolyOver R m := by
    rw [map_smul, mersenneDeriv_mersenneBernoulliPolyOver (by omega : 1 ≤ m + 1),
      Nat.succ_sub_one, smul_smul]
    have hdiv : algebraMap ℚ R (1 / (mersenne (m + 1) : ℚ)) * (mersenne (m + 1) : R) = 1 := by
      rw [← map_natCast (algebraMap ℚ R), ← map_mul]
      have hq : (1 / (mersenne (m + 1) : ℚ)) * (mersenne (m + 1) : ℚ) = 1 := by
        have : (mersenne (m + 1) : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (mersenne_pos.mpr (Nat.succ_pos m)).ne'
        field_simp
      rw [hq, map_one]
    rw [hdiv, one_smul]
  have hibp := mersenneIntegral_comp_two_mul_mersenneDeriv
    (algebraMap ℚ R (1 / (mersenne (m + 1) : ℚ)) • mersenneBernoulliPolyOver R (m + 1))
    (Polynomial.X ^ n : Polynomial R) 0 1
  rw [hcomp, hderivB, smul_mul_assoc, mersenneDeriv_X_pow] at hibp
  have hlin1 := mersenneIntegral_linear ((2 : R) ^ n) 0
    (Polynomial.X ^ n * mersenneBernoulliPolyOver R m) 0 0 1
  simp only [zero_smul, add_zero, zero_mul] at hlin1
  rw [hlin1] at hibp
  have hn0 : n ≠ 0 := by omega
  have hbeval1 : ((algebraMap ℚ R (1 / (mersenne (m + 1) : ℚ)) •
      mersenneBernoulliPolyOver R (m + 1)) * (Polynomial.X ^ n : Polynomial R)).eval 1 =
      algebraMap ℚ R (mersenneBernoulli (m + 1) / (mersenne (m + 1) : ℚ)) := by
    simp only [Polynomial.eval_mul, Polynomial.eval_smul, Polynomial.eval_X_pow, one_pow,
      mul_one, mersenneBernoulliPoly_eval_one (by omega : 2 ≤ m + 1), smul_eq_mul, ← map_mul]
    congr 1; ring
  have hbeval0 : ((algebraMap ℚ R (1 / (mersenne (m + 1) : ℚ)) •
      mersenneBernoulliPolyOver R (m + 1)) * (Polynomial.X ^ n : Polynomial R)).eval 0 = 0 := by
    simp [zero_pow hn0]
  have hlin2 := mersenneIntegral_linear
    (algebraMap ℚ R (1 / (mersenne (m + 1) : ℚ)) * (mersenne n : R)) 0
    (mersenneBernoulliPolyOver R (m + 1) * Polynomial.X ^ (n - 1)) 0 0 1
  simp only [zero_smul, add_zero, zero_mul] at hlin2
  have hassoc : (algebraMap ℚ R (1 / (mersenne (m + 1) : ℚ)) •
      mersenneBernoulliPolyOver R (m + 1)) * ((mersenne n : R) • Polynomial.X ^ (n - 1)) =
      (algebraMap ℚ R (1 / (mersenne (m + 1) : ℚ)) * (mersenne n : R)) •
        (mersenneBernoulliPolyOver R (m + 1) * Polynomial.X ^ (n - 1)) := by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [hbeval1, hbeval0, sub_zero, hassoc, hlin2,
    mul_comm (mersenneBernoulliPolyOver R (m + 1)) (Polynomial.X ^ (n - 1))] at hibp
  have h2pow : algebraMap ℚ R (1 / (2 : ℚ) ^ n) * (2 : R) ^ n = 1 := by
    rw [← map_ofNat (algebraMap ℚ R), ← map_pow, ← map_mul]
    have hq : (1 / (2 : ℚ) ^ n) * (2 : ℚ) ^ n = 1 := by field_simp
    rw [hq, map_one]
  calc
    mersenneIntegral (Polynomial.X ^ n * mersenneBernoulliPolyOver R m) 0 1
        = (algebraMap ℚ R (1 / (2 : ℚ) ^ n) * (2 : R) ^ n) *
            mersenneIntegral (Polynomial.X ^ n * mersenneBernoulliPolyOver R m) 0 1 := by
            rw [h2pow, one_mul]
    _ = algebraMap ℚ R (1 / (2 : ℚ) ^ n) *
          ((2 : R) ^ n *
            mersenneIntegral (Polynomial.X ^ n * mersenneBernoulliPolyOver R m) 0 1) := by
          ring
    _ = algebraMap ℚ R (1 / (2 : ℚ) ^ n) *
          (algebraMap ℚ R (mersenneBernoulli (m + 1) / (mersenne (m + 1) : ℚ)) -
            algebraMap ℚ R ((mersenne n : ℚ) / (mersenne (m + 1) : ℚ)) *
              mersenneIntegral
                (Polynomial.X ^ (n - 1) * mersenneBernoulliPolyOver R (m + 1)) 0 1) := by
          rw [hibp]
          congr 2
          rw [← map_natCast (algebraMap ℚ R), ← map_mul]
          congr 2
          ring

/-- Theorem 2.13 (lines 467–472, repaired formula from line 492): for all $m, n \ge 1$,
$\int_0^1 x^n B_{m,M}(x)\,d_M(x) = \frac{1}{M_{n+1}} \sum_{k=1}^n w_{m,n,k} B_{m+k,M}$. -/
theorem mersenneIntegral_X_pow_mul_mersenneBernoulliPoly
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    mersenneIntegral (Polynomial.X ^ n * mersenneBernoulliPolyOver R m) 0 1 =
      algebraMap ℚ R ((1 / (mersenne (n + 1) : ℚ)) *
        ∑ k ∈ Icc 1 n, mersenneMomentWeight m n k * mersenneBernoulli (m + k)) := by
  induction n generalizing m with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      have hstep := mersenneIntegral_X_pow_mul_mersenneBernoulliPoly_step (R := R) hm le_rfl
      simp only [Nat.sub_self, pow_zero, one_mul,
        mersenneIntegral_mersenneBernoulliPoly_zero_one (by omega : 1 ≤ m + 1), mul_zero,
        sub_zero] at hstep
      rw [hstep, Nat.zero_add, Finset.Icc_self, Finset.sum_singleton, ← mul_assoc,
        mersenneMomentWeight_one m 1 le_rfl, ← map_mul]
      congr 1
      ring
    | succ d =>
      have hstep := mersenneIntegral_X_pow_mul_mersenneBernoulliPoly_step (R := R) hm (by omega)
      rw [Nat.add_sub_cancel, ih (by omega : 1 ≤ m + 1) (by omega)] at hstep
      rw [hstep, ← map_mul, ← map_sub, ← map_mul]
      congr 1
      have hsplit : ∑ k ∈ Icc 1 (d + 2),
          mersenneMomentWeight m (d + 2) k * mersenneBernoulli (m + k) =
          mersenneMomentWeight m (d + 2) 1 * mersenneBernoulli (m + 1) +
            ∑ k ∈ Icc 1 (d + 1),
              mersenneMomentWeight m (d + 2) (k + 1) * mersenneBernoulli (m + (k + 1)) := by
        rw [← Finset.Ico_succ_right_eq_Icc, ← Finset.Ico_succ_right_eq_Icc,
          Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range]
        simp only [Order.succ_eq_add_one, Nat.add_sub_cancel, Finset.sum_range_succ',
          Nat.zero_add, add_comm 1]
        rw [add_comm _ (mersenneMomentWeight m (d + 2) 1 * mersenneBernoulli (m + 1))]
      rw [hsplit, mul_add]
      conv_rhs => rw [Finset.mul_sum]
      have hw1 := mersenneMomentWeight_one m (d + 2) (by omega)
      have htail : (∑ k ∈ Icc 1 (d + 1),
          (1 / (mersenne (d + 1 + 1 + 1) : ℚ)) *
            (mersenneMomentWeight m (d + 2) (k + 1) * mersenneBernoulli (m + (k + 1)))) =
          -((mersenne (d + 2) : ℚ) / ((2 : ℚ) ^ (d + 2) * (mersenne (m + 1) : ℚ))) *
            ∑ k ∈ Icc 1 (d + 1),
              (1 / (mersenne (d + 2) : ℚ)) *
                (mersenneMomentWeight (m + 1) (d + 1) k * mersenneBernoulli (m + 1 + k)) := by
        rw [Finset.mul_sum]
        refine sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_Icc] at hk
        have hsh := mersenneMomentWeight_shift m (d + 1) k hk.1 hk.2
        have hidx : m + (k + 1) = m + 1 + k := by omega
        rw [hidx]
        calc
          (1 / (mersenne (d + 1 + 1 + 1) : ℚ)) *
              (mersenneMomentWeight m (d + 2) (k + 1) * mersenneBernoulli (m + 1 + k))
              = ((1 / (mersenne (d + 3) : ℚ)) * mersenneMomentWeight m (d + 2) (k + 1)) *
                  mersenneBernoulli (m + 1 + k) := by ring
          _ = (-((mersenne (d + 2) : ℚ) / ((2 : ℚ) ^ (d + 2) * (mersenne (m + 1) : ℚ))) *
                ((1 / (mersenne (d + 2) : ℚ)) * mersenneMomentWeight (m + 1) (d + 1) k)) *
                mersenneBernoulli (m + 1 + k) := by rw [hsh]
          _ = -((mersenne (d + 2) : ℚ) / ((2 : ℚ) ^ (d + 2) * (mersenne (m + 1) : ℚ))) *
                ((1 / (mersenne (d + 2) : ℚ)) *
                  (mersenneMomentWeight (m + 1) (d + 1) k * mersenneBernoulli (m + 1 + k))) := by
                ring
      rw [htail]
      calc
        (1 / (2 : ℚ) ^ (d + 2)) *
            (mersenneBernoulli (m + 1) / (mersenne (m + 1) : ℚ) -
              (mersenne (d + 2) : ℚ) / (mersenne (m + 1) : ℚ) *
                ((1 / (mersenne (d + 2) : ℚ)) *
                  ∑ k ∈ Icc 1 (d + 1),
                    mersenneMomentWeight (m + 1) (d + 1) k * mersenneBernoulli (m + 1 + k)))
            = (1 / ((2 : ℚ) ^ (d + 2) * (mersenne (m + 1) : ℚ))) * mersenneBernoulli (m + 1) -
                ((mersenne (d + 2) : ℚ) / ((2 : ℚ) ^ (d + 2) * (mersenne (m + 1) : ℚ))) *
                  ((1 / (mersenne (d + 2) : ℚ)) *
                    ∑ k ∈ Icc 1 (d + 1),
                      mersenneMomentWeight (m + 1) (d + 1) k * mersenneBernoulli (m + 1 + k)) := by
              ring
        _ = (1 / (mersenne (d + 1 + 1 + 1) : ℚ)) *
              (mersenneMomentWeight m (d + 2) 1 * mersenneBernoulli (m + 1)) +
              -((mersenne (d + 2) : ℚ) / ((2 : ℚ) ^ (d + 2) * (mersenne (m + 1) : ℚ))) *
                ∑ k ∈ Icc 1 (d + 1),
                  (1 / (mersenne (d + 2) : ℚ)) *
                    (mersenneMomentWeight (m + 1) (d + 1) k * mersenneBernoulli (m + 1 + k)) := by
              rw [← hw1, Finset.mul_sum]
              ring

/-- Counterexample to the printed $\frac{1}{2^n}$ prefactor in Theorem 2.13 (line 470) at
$(m, n) = (1, 2)$: $\int_0^1 x^2 B_{1,M}(x)\,d_M(x) = \frac{2}{105} \ne \frac{1}{45}$. -/
theorem mersenneIntegral_X_sq_mul_mersenneBernoulliPoly_one_ne_printed :
    mersenneIntegral (Polynomial.X ^ 2 * mersenneBernoulliPoly 1) 0 1 ≠
      (1 / (2 : ℚ) ^ 2) * ∑ k ∈ Icc 1 2,
        (-1 : ℚ) ^ (k - 1) * (mersenneBinom 3 k : ℚ) /
          ((mersenne 3 : ℚ) * (mersenneBinom (1 + k) k : ℚ)) * mersenneBernoulli (1 + k) := by
  have hint : mersenneIntegral (Polynomial.X ^ 2 * mersenneBernoulliPoly 1) 0 1 =
      (1 / (mersenne 3 : ℚ)) *
        ∑ k ∈ Icc 1 2, mersenneMomentWeight 1 2 k * mersenneBernoulli (1 + k) := by
    simpa [mersenneBernoulliPoly_def] using
      mersenneIntegral_X_pow_mul_mersenneBernoulliPoly (R := ℚ) le_rfl (by decide : 1 ≤ 2)
  rw [hint]
  have hb32 : mersenneBinom 3 2 = 7 := by
    rw [← @mersenneBinom_sub_self 3 2 (by decide), mersenneBinom_one_right]; norm_num [mersenne]
  rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range]
  simp only [Order.succ_eq_add_one, sum_range_succ, Nat.reduceAdd, mersenneMomentWeight,
    mersenneBinom_one_right, hb32, mersenneBernoulli_two, mersenneBernoulli_three]
  norm_num [mersenne]

/-- Single-step integration-by-parts recurrence for $\int_0^1 x^n E_{m,M}(x)\,d_M(x)$ (line 514):
for $m \ge 1$ and $n \ge 1$,
$\int_0^1 x^n E_{m,M}(x)\,d_M(x) = \frac{1}{2^n} \left(\frac{-E_{m+1,M}}{M_{m+1}} -
\frac{M_n}{M_{m+1}} \int_0^1 x^{n-1} E_{m+1,M}(x)\,d_M(x)\right)$. -/
private lemma mersenneIntegral_X_pow_mul_mersenneEulerPoly_step
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    mersenneIntegral (Polynomial.X ^ n * mersenneEulerPolyOver R m) 0 1 =
      algebraMap ℚ R (1 / (2 : ℚ) ^ n) *
        (algebraMap ℚ R (-mersenneEuler (m + 1) / (mersenne (m + 1) : ℚ)) -
          algebraMap ℚ R ((mersenne n : ℚ) / (mersenne (m + 1) : ℚ)) *
            mersenneIntegral (Polynomial.X ^ (n - 1) * mersenneEulerPolyOver R (m + 1)) 0 1) := by
  have hcomp : (Polynomial.X ^ n : Polynomial R).comp (2 * Polynomial.X) =
      ((2 : R) ^ n) • Polynomial.X ^ n := by
    rw [Polynomial.X_pow_comp, mul_pow, ← Polynomial.C_ofNat, ← Polynomial.C_pow,
      ← Polynomial.smul_eq_C_mul]
  have hderivE : mersenneDeriv
      (algebraMap ℚ R (1 / (mersenne (m + 1) : ℚ)) • mersenneEulerPolyOver R (m + 1)) =
      mersenneEulerPolyOver R m := by
    rw [map_smul, mersenneDeriv_mersenneEulerPolyOver (by omega : 1 ≤ m + 1),
      Nat.succ_sub_one, smul_smul]
    have hdiv : algebraMap ℚ R (1 / (mersenne (m + 1) : ℚ)) * (mersenne (m + 1) : R) = 1 := by
      rw [← map_natCast (algebraMap ℚ R), ← map_mul]
      have hq : (1 / (mersenne (m + 1) : ℚ)) * (mersenne (m + 1) : ℚ) = 1 := by
        have : (mersenne (m + 1) : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (mersenne_pos.mpr (Nat.succ_pos m)).ne'
        field_simp
      rw [hq, map_one]
    rw [hdiv, one_smul]
  have hibp := mersenneIntegral_comp_two_mul_mersenneDeriv
    (algebraMap ℚ R (1 / (mersenne (m + 1) : ℚ)) • mersenneEulerPolyOver R (m + 1))
    (Polynomial.X ^ n : Polynomial R) 0 1
  rw [hcomp, hderivE, smul_mul_assoc, mersenneDeriv_X_pow] at hibp
  have hlin1 := mersenneIntegral_linear ((2 : R) ^ n) 0
    (Polynomial.X ^ n * mersenneEulerPolyOver R m) 0 0 1
  simp only [zero_smul, add_zero, zero_mul] at hlin1
  rw [hlin1] at hibp
  have hn0 : n ≠ 0 := by omega
  have heeval1 : ((algebraMap ℚ R (1 / (mersenne (m + 1) : ℚ)) •
      mersenneEulerPolyOver R (m + 1)) * (Polynomial.X ^ n : Polynomial R)).eval 1 =
      algebraMap ℚ R (-mersenneEuler (m + 1) / (mersenne (m + 1) : ℚ)) := by
    simp only [Polynomial.eval_mul, Polynomial.eval_smul, Polynomial.eval_X_pow, one_pow,
      mul_one, mersenneEulerPoly_eval_one (by omega : 1 ≤ m + 1), smul_eq_mul, ← map_neg,
      ← map_mul]
    congr 1; ring
  have heeval0 : ((algebraMap ℚ R (1 / (mersenne (m + 1) : ℚ)) •
      mersenneEulerPolyOver R (m + 1)) * (Polynomial.X ^ n : Polynomial R)).eval 0 = 0 := by
    simp [zero_pow hn0]
  have hlin2 := mersenneIntegral_linear
    (algebraMap ℚ R (1 / (mersenne (m + 1) : ℚ)) * (mersenne n : R)) 0
    (mersenneEulerPolyOver R (m + 1) * Polynomial.X ^ (n - 1)) 0 0 1
  simp only [zero_smul, add_zero, zero_mul] at hlin2
  have hassoc : (algebraMap ℚ R (1 / (mersenne (m + 1) : ℚ)) •
      mersenneEulerPolyOver R (m + 1)) * ((mersenne n : R) • Polynomial.X ^ (n - 1)) =
      (algebraMap ℚ R (1 / (mersenne (m + 1) : ℚ)) * (mersenne n : R)) •
        (mersenneEulerPolyOver R (m + 1) * Polynomial.X ^ (n - 1)) := by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [heeval1, heeval0, sub_zero, hassoc, hlin2,
    mul_comm (mersenneEulerPolyOver R (m + 1)) (Polynomial.X ^ (n - 1))] at hibp
  have h2pow : algebraMap ℚ R (1 / (2 : ℚ) ^ n) * (2 : R) ^ n = 1 := by
    rw [← map_ofNat (algebraMap ℚ R), ← map_pow, ← map_mul]
    have hq : (1 / (2 : ℚ) ^ n) * (2 : ℚ) ^ n = 1 := by field_simp
    rw [hq, map_one]
  calc
    mersenneIntegral (Polynomial.X ^ n * mersenneEulerPolyOver R m) 0 1
        = (algebraMap ℚ R (1 / (2 : ℚ) ^ n) * (2 : R) ^ n) *
            mersenneIntegral (Polynomial.X ^ n * mersenneEulerPolyOver R m) 0 1 := by
            rw [h2pow, one_mul]
    _ = algebraMap ℚ R (1 / (2 : ℚ) ^ n) *
          ((2 : R) ^ n * mersenneIntegral (Polynomial.X ^ n * mersenneEulerPolyOver R m) 0 1) := by
          ring
    _ = algebraMap ℚ R (1 / (2 : ℚ) ^ n) *
          (algebraMap ℚ R (-mersenneEuler (m + 1) / (mersenne (m + 1) : ℚ)) -
            algebraMap ℚ R ((mersenne n : ℚ) / (mersenne (m + 1) : ℚ)) *
              mersenneIntegral (Polynomial.X ^ (n - 1) * mersenneEulerPolyOver R (m + 1)) 0 1) := by
          rw [hibp]
          congr 2
          rw [← map_natCast (algebraMap ℚ R), ← map_mul]
          congr 2
          ring

/-- Theorem 2.14 (lines 495–501, repaired exponent $\frac{n(n+1)}{2} - 1$ in the trailing term):
for all $m, n \ge 1$,
$\int_0^1 x^n E_{m,M}(x)\,d_M(x) = \frac{1}{M_{n+1}} \sum_{k=1}^n
\frac{(-1)^k \binom{n+1}{k}_M}{2^{\frac{n(n+1)-(n-k)(n-k+1)}{2}} \binom{m+k}{k}_M} E_{m+k,M} +
\frac{(-1)^{n-1}}{2^{\frac{n(n+1)}{2} - 1}} \frac{E_{m+n+1,M}}{M_{m+n+1} \binom{m+n}{n}_M}$. -/
theorem mersenneIntegral_X_pow_mul_mersenneEulerPoly
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    mersenneIntegral (Polynomial.X ^ n * mersenneEulerPolyOver R m) 0 1 =
      algebraMap ℚ R ((1 / (mersenne (n + 1) : ℚ)) *
        ∑ k ∈ Icc 1 n, (-mersenneMomentWeight m n k) * mersenneEuler (m + k) +
        (-1 : ℚ) ^ (n - 1) / (2 : ℚ) ^ (n * (n + 1) / 2 - 1) *
          (mersenneEuler (m + n + 1) /
            ((mersenne (m + n + 1) : ℚ) * (mersenneBinom (m + n) n : ℚ)))) := by
  induction n generalizing m with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      have hstep := mersenneIntegral_X_pow_mul_mersenneEulerPoly_step (R := R) hm le_rfl
      simp only [Nat.sub_self, pow_zero, one_mul,
        mersenneIntegral_mersenneEulerPoly_zero_one (by omega : 1 ≤ m + 1)] at hstep
      rw [hstep, ← map_mul, ← map_sub, ← map_mul, Finset.Icc_self, Finset.sum_singleton,
        mersenneBinom_one_right]
      congr 1
      have hw1 := mersenneMomentWeight_one m 1 le_rfl
      calc
        (1 / (2 : ℚ) ^ 1) * (-mersenneEuler (m + 1) / (mersenne (m + 1) : ℚ) -
            (mersenne 1 : ℚ) / (mersenne (m + 1) : ℚ) *
              (-2 * mersenneEuler (m + 2) / (mersenne (m + 2) : ℚ)))
            = -((1 / ((2 : ℚ) ^ 1 * (mersenne (m + 1) : ℚ))) * mersenneEuler (m + 1)) +
                (mersenne 1 : ℚ) * mersenneEuler (m + 2) /
                  ((mersenne (m + 2) : ℚ) * (mersenne (m + 1) : ℚ)) := by ring
        _ = (1 / (mersenne 2 : ℚ)) * (-mersenneMomentWeight m 1 1 * mersenneEuler (m + 1)) +
              (-1 : ℚ) ^ 0 / (2 : ℚ) ^ 0 *
                (mersenneEuler (m + 2) /
                  ((mersenne (m + 2) : ℚ) * (mersenne (m + 1) : ℚ))) := by
              rw [← hw1]; simp [mersenne]
              ring
    | succ d =>
      have hstep := mersenneIntegral_X_pow_mul_mersenneEulerPoly_step (R := R) hm (by omega)
      rw [Nat.add_sub_cancel, ih (by omega : 1 ≤ m + 1) (by omega)] at hstep
      rw [hstep, ← map_mul, ← map_sub, ← map_mul]
      congr 1
      have hsplit : ∑ k ∈ Icc 1 (d + 2),
          (-mersenneMomentWeight m (d + 2) k) * mersenneEuler (m + k) =
          (-mersenneMomentWeight m (d + 2) 1) * mersenneEuler (m + 1) +
            ∑ k ∈ Icc 1 (d + 1),
              (-mersenneMomentWeight m (d + 2) (k + 1)) * mersenneEuler (m + (k + 1)) := by
        rw [← Finset.Ico_succ_right_eq_Icc, ← Finset.Ico_succ_right_eq_Icc,
          Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range]
        simp only [Order.succ_eq_add_one, Nat.add_sub_cancel, Finset.sum_range_succ',
          Nat.zero_add, add_comm 1]
        rw [add_comm _ ((-mersenneMomentWeight m (d + 2) 1) * mersenneEuler (m + 1))]
      conv_rhs => rw [hsplit, mul_add, Finset.mul_sum]
      have hw1 := mersenneMomentWeight_one m (d + 2) (by omega)
      have htail : (∑ k ∈ Icc 1 (d + 1),
          (1 / (mersenne (d + 1 + 1 + 1) : ℚ)) *
            ((-mersenneMomentWeight m (d + 2) (k + 1)) * mersenneEuler (m + (k + 1)))) =
          -((mersenne (d + 2) : ℚ) / ((2 : ℚ) ^ (d + 2) * (mersenne (m + 1) : ℚ))) *
            ∑ k ∈ Icc 1 (d + 1),
              (1 / (mersenne (d + 2) : ℚ)) *
                ((-mersenneMomentWeight (m + 1) (d + 1) k) * mersenneEuler (m + 1 + k)) := by
        rw [Finset.mul_sum]
        refine sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_Icc] at hk
        have hsh := mersenneMomentWeight_shift m (d + 1) k hk.1 hk.2
        have hidx : m + (k + 1) = m + 1 + k := by omega
        rw [hidx]
        calc
          (1 / (mersenne (d + 1 + 1 + 1) : ℚ)) *
              ((-mersenneMomentWeight m (d + 2) (k + 1)) * mersenneEuler (m + 1 + k))
              = -(((1 / (mersenne (d + 3) : ℚ)) * mersenneMomentWeight m (d + 2) (k + 1)) *
                  mersenneEuler (m + 1 + k)) := by ring
          _ = -((-((mersenne (d + 2) : ℚ) / ((2 : ℚ) ^ (d + 2) * (mersenne (m + 1) : ℚ))) *
                ((1 / (mersenne (d + 2) : ℚ)) * mersenneMomentWeight (m + 1) (d + 1) k)) *
                mersenneEuler (m + 1 + k)) := by rw [hsh]
          _ = -((mersenne (d + 2) : ℚ) / ((2 : ℚ) ^ (d + 2) * (mersenne (m + 1) : ℚ))) *
                ((1 / (mersenne (d + 2) : ℚ)) *
                  ((-mersenneMomentWeight (m + 1) (d + 1) k) * mersenneEuler (m + 1 + k))) := by
                ring
      have hlast : -((mersenne (d + 2) : ℚ) / ((2 : ℚ) ^ (d + 2) * (mersenne (m + 1) : ℚ))) *
          ((-1 : ℚ) ^ (d + 1 - 1) / (2 : ℚ) ^ ((d + 1) * (d + 2) / 2 - 1) *
            (mersenneEuler (m + 1 + (d + 1) + 1) /
              ((mersenne (m + 1 + (d + 1) + 1) : ℚ) *
                (mersenneBinom (m + 1 + (d + 1)) (d + 1) : ℚ)))) =
          (-1 : ℚ) ^ (d + 2 - 1) / (2 : ℚ) ^ ((d + 2) * (d + 3) / 2 - 1) *
            (mersenneEuler (m + (d + 2) + 1) /
              ((mersenne (m + (d + 2) + 1) : ℚ) * (mersenneBinom (m + (d + 2)) (d + 2) : ℚ))) := by
        have hfac1 : (mersenneBinom (m + 1 + (d + 1)) (d + 1) : ℚ) *
            ((mersenneFactorial (d + 1) : ℚ) * (mersenneFactorial (m + 1) : ℚ)) =
            (mersenneFactorial (m + (d + 2)) : ℚ) := by
          have hf := mersenneBinom_mul_factorial
            (n := m + 1 + (d + 1)) (k := d + 1) (by omega)
          have hs1 : m + 1 + (d + 1) - (d + 1) = m + 1 := by omega
          have hs2 : m + 1 + (d + 1) = m + (d + 2) := by omega
          rw [hs1] at hf
          have hfr : mersenneFactorial (m + 1 + (d + 1)) = mersenneFactorial (m + (d + 2)) := by
            rw [hs2]
          rw [hfr] at hf
          exact_mod_cast hf
        have hfac2 : (mersenneBinom (m + (d + 2)) (d + 2) : ℚ) *
            ((mersenneFactorial (d + 2) : ℚ) * (mersenneFactorial m : ℚ)) =
            (mersenneFactorial (m + (d + 2)) : ℚ) := by
          have hf := mersenneBinom_mul_factorial
            (n := m + (d + 2)) (k := d + 2) (by omega)
          rw [Nat.add_sub_cancel] at hf
          exact_mod_cast hf
        have hfd : (mersenneFactorial (d + 2) : ℚ) =
            (mersenneFactorial (d + 1) : ℚ) * (mersenne (d + 2) : ℚ) := by
          exact_mod_cast mersenneFactorial_succ (d + 1)
        have hfm : (mersenneFactorial (m + 1) : ℚ) =
            (mersenneFactorial m : ℚ) * (mersenne (m + 1) : ℚ) := by
          exact_mod_cast mersenneFactorial_succ m
        have hfd1 : (mersenneFactorial (d + 1) : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (mersenneFactorial_ne_zero (d + 1))
        have hfm0 : (mersenneFactorial m : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (mersenneFactorial_ne_zero m)
        have hmm : (mersenne (m + 1) : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (mersenne_pos.mpr (Nat.succ_pos m)).ne'
        have hmd : (mersenne (d + 2) : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (mersenne_pos.mpr (Nat.succ_pos (d + 1))).ne'
        have htot : (mersenne (m + (d + 2) + 1) : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (mersenne_pos.mpr (Nat.succ_pos (m + (d + 2)))).ne'
        have hfmtot : (mersenneFactorial (m + (d + 2)) : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (mersenneFactorial_ne_zero (m + (d + 2)))
        have hb1_eq : (mersenneBinom (m + 1 + (d + 1)) (d + 1) : ℚ) =
            (mersenneFactorial (m + (d + 2)) : ℚ) /
              ((mersenneFactorial (d + 1) : ℚ) * (mersenneFactorial (m + 1) : ℚ)) := by
          rw [eq_div_iff (mul_ne_zero hfd1 (by rw [hfm]; exact mul_ne_zero hfm0 hmm))]; exact hfac1
        have hb2_eq : (mersenneBinom (m + (d + 2)) (d + 2) : ℚ) =
            (mersenneFactorial (m + (d + 2)) : ℚ) /
              ((mersenneFactorial (d + 2) : ℚ) * (mersenneFactorial m : ℚ)) := by
          rw [eq_div_iff (mul_ne_zero (by rw [hfd]; exact mul_ne_zero hfd1 hmd) hfm0)]; exact hfac2
        have hexp : (d + 2) * (d + 3) / 2 - 1 = (d + 2) + ((d + 1) * (d + 2) / 2 - 1) := by
          have hquad : (d + 2) * (d + 3) = 2 * (d + 2) + (d + 1) * (d + 2) := by ring
          have h1 : 1 ≤ (d + 1) * (d + 2) / 2 := by
            have : 2 ≤ (d + 1) * (d + 2) :=
              Nat.mul_le_mul (by omega : 1 ≤ d + 1) (by omega : 2 ≤ d + 2)
            omega
          omega
        have hsign : (-1 : ℚ) ^ (d + 2 - 1) = -(-1 : ℚ) ^ (d + 1 - 1) := by
          simp [pow_succ]
        have hidx1 : m + 1 + (d + 1) + 1 = m + (d + 2) + 1 := by omega
        rw [hb1_eq, hb2_eq, hfd, hfm, hexp, pow_add, hsign, hidx1]
        field_simp
        ring
      rw [htail]
      calc
        (1 / (2 : ℚ) ^ (d + 2)) *
            (-mersenneEuler (m + 1) / (mersenne (m + 1) : ℚ) -
              (mersenne (d + 2) : ℚ) / (mersenne (m + 1) : ℚ) *
                ((1 / (mersenne (d + 2) : ℚ)) *
                  ∑ k ∈ Icc 1 (d + 1),
                    (-mersenneMomentWeight (m + 1) (d + 1) k) * mersenneEuler (m + 1 + k) +
                  (-1 : ℚ) ^ (d + 1 - 1) / (2 : ℚ) ^ ((d + 1) * (d + 2) / 2 - 1) *
                    (mersenneEuler (m + 1 + (d + 1) + 1) /
                      ((mersenne (m + 1 + (d + 1) + 1) : ℚ) *
                        (mersenneBinom (m + 1 + (d + 1)) (d + 1) : ℚ)))))
            = -((1 / ((2 : ℚ) ^ (d + 2) * (mersenne (m + 1) : ℚ))) * mersenneEuler (m + 1)) +
                (-((mersenne (d + 2) : ℚ) / ((2 : ℚ) ^ (d + 2) * (mersenne (m + 1) : ℚ))) *
                  ∑ k ∈ Icc 1 (d + 1),
                    (1 / (mersenne (d + 2) : ℚ)) *
                      ((-mersenneMomentWeight (m + 1) (d + 1) k) * mersenneEuler (m + 1 + k))) +
                (-((mersenne (d + 2) : ℚ) / ((2 : ℚ) ^ (d + 2) * (mersenne (m + 1) : ℚ))) *
                  ((-1 : ℚ) ^ (d + 1 - 1) / (2 : ℚ) ^ ((d + 1) * (d + 2) / 2 - 1) *
                    (mersenneEuler (m + 1 + (d + 1) + 1) /
                      ((mersenne (m + 1 + (d + 1) + 1) : ℚ) *
                        (mersenneBinom (m + 1 + (d + 1)) (d + 1) : ℚ))))) := by
              simp only [Finset.mul_sum]
              ring_nf
              simp only [Finset.mul_sum, Finset.sum_mul]
              congr 1
              refine Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = (1 / (mersenne (d + 1 + 1 + 1) : ℚ)) *
              ((-mersenneMomentWeight m (d + 2) 1) * mersenneEuler (m + 1)) +
              (-((mersenne (d + 2) : ℚ) / ((2 : ℚ) ^ (d + 2) * (mersenne (m + 1) : ℚ))) *
                ∑ k ∈ Icc 1 (d + 1),
                  (1 / (mersenne (d + 2) : ℚ)) *
                    ((-mersenneMomentWeight (m + 1) (d + 1) k) * mersenneEuler (m + 1 + k))) +
              (-1 : ℚ) ^ (d + 2 - 1) / (2 : ℚ) ^ ((d + 2) * (d + 3) / 2 - 1) *
                (mersenneEuler (m + (d + 2) + 1) /
                  ((mersenne (m + (d + 2) + 1) : ℚ) *
                    (mersenneBinom (m + (d + 2)) (d + 2) : ℚ))) := by
              rw [← hw1, hlast, Finset.mul_sum]
              ring

/-- Counterexample to the printed exponent $\frac{n(n+1)}{2}$ in the trailing term of
Theorem 2.14 (line 499) at $(m, n) = (1, 1)$:
$\int_0^1 x E_{1,M}(x)\,d_M(x) = -\frac{1}{42} \ne -\frac{11}{336}$. -/
theorem mersenneIntegral_X_mul_mersenneEulerPoly_one_ne_printed :
    mersenneIntegral (Polynomial.X ^ 1 * mersenneEulerPoly 1) 0 1 ≠
      (1 / (mersenne 2 : ℚ)) * (-mersenneMomentWeight 1 1 1 * mersenneEuler 2) +
        (-1 : ℚ) ^ 0 / (2 : ℚ) ^ (1 * 2 / 2) *
          (mersenneEuler 3 / ((mersenne 3 : ℚ) * (mersenneBinom 2 1 : ℚ))) := by
  have hint : mersenneIntegral (Polynomial.X ^ 1 * mersenneEulerPoly 1) 0 1 =
      (1 / (mersenne 2 : ℚ)) *
        ∑ k ∈ Icc 1 1, (-mersenneMomentWeight 1 1 k) * mersenneEuler (1 + k) +
        (-1 : ℚ) ^ 0 / (2 : ℚ) ^ 0 *
          (mersenneEuler 3 / ((mersenne 3 : ℚ) * (mersenneBinom 2 1 : ℚ))) := by
    simpa [mersenneEulerPoly_def] using
      mersenneIntegral_X_pow_mul_mersenneEulerPoly (R := ℚ) le_rfl le_rfl
  rw [hint, Finset.Icc_self, Finset.sum_singleton]
  simp only [Nat.reduceAdd, mersenneMomentWeight, mersenneBinom_one_right,
    mersenneEuler_two, mersenneEuler_three]
  norm_num [mersenne]

end MomentIntegrals

/-! ### Theorems 2.15 and 2.16: closed-form $M$-binomial recurrences -/

/-- The sequence $\{C_n\}_{n \ge 0}$ of Theorem 2.15 (line 523), defined recursively by
$C_0 = 1$ and $C_n = -\frac{1}{M_n} \sum_{k=0}^{n-1} \binom{n+1}{k}_M C_k$ for $n \ge 1$. -/
def mersenneRecSeqC : ℕ → ℚ
  | 0 => 1
  | n + 1 => -(1 / (mersenne (n + 1) : ℚ)) *
      ∑ k ∈ (range (n + 1)).attach, (mersenneBinom (n + 2) k.1 : ℚ) * mersenneRecSeqC k.1
termination_by n => n
decreasing_by
  have := mem_range.mp k.2
  omega

@[simp]
theorem mersenneRecSeqC_zero : mersenneRecSeqC 0 = 1 := by simp [mersenneRecSeqC]

theorem mersenneRecSeqC_succ (n : ℕ) :
    mersenneRecSeqC (n + 1) =
      -(1 / (mersenne (n + 1) : ℚ)) *
        ∑ k ∈ range (n + 1), (mersenneBinom (n + 2) k : ℚ) * mersenneRecSeqC k := by
  rw [mersenneRecSeqC.eq_2,
    Finset.sum_attach (range (n + 1))
      (fun k ↦ (mersenneBinom (n + 2) k : ℚ) * mersenneRecSeqC k)]

/-- Theorem 2.15 (lines 521–526): $C_n = (-1)^n 2^{\frac{n(n-1)}{2}}$ for all $n \ge 0$. -/
theorem mersenneRecSeqC_eq (n : ℕ) :
    mersenneRecSeqC n = (-1 : ℚ) ^ n * (2 : ℚ) ^ (n * (n - 1) / 2) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [mersenneRecSeqC,
        Finset.sum_attach (range (m + 1))
          (fun k ↦ (mersenneBinom (m + 2) k : ℚ) * mersenneRecSeqC k),
        Nat.add_sub_cancel]
      have hsub : ∀ k ∈ range (m + 1),
          mersenneRecSeqC k = (-1 : ℚ) ^ k * (2 : ℚ) ^ (k * (k - 1) / 2) :=
        fun k hk ↦ ih k (mem_range.mp hk)
      rw [Finset.sum_congr rfl fun k hk ↦ by rw [hsub k hk]]
      cases m with
      | zero =>
        simp [mersenne]
      | succ d =>
        rw [sum_range_succ']
        have hd3 : d + 1 + 2 = d + 3 := by omega
        simp only [Nat.add_sub_cancel, hd3]
        have hpas : (∑ k ∈ range (d + 1),
            (mersenneBinom (d + 3) (k + 1) : ℚ) *
              ((-1 : ℚ) ^ (k + 1) * (2 : ℚ) ^ ((k + 1) * k / 2))) =
            (∑ k ∈ range (d + 1),
              (2 : ℚ) ^ (k + 1) * (mersenneBinom (d + 2) (k + 1) : ℚ) *
                ((-1 : ℚ) ^ (k + 1) * (2 : ℚ) ^ ((k + 1) * k / 2))) +
              ∑ k ∈ range (d + 1),
                (mersenneBinom (d + 2) k : ℚ) *
                  ((-1 : ℚ) ^ (k + 1) * (2 : ℚ) ^ ((k + 1) * k / 2)) := by
          rw [← Finset.sum_add_distrib]
          refine sum_congr rfl fun k _ ↦ ?_
          have hrec : (mersenneBinom (d + 3) (k + 1) : ℚ) =
              (2 : ℚ) ^ (k + 1) * (mersenneBinom (d + 2) (k + 1) : ℚ) +
                (mersenneBinom (d + 2) k : ℚ) := by
            exact_mod_cast mersenneBinom_succ_succ (d + 2) k
          rw [hrec]
          ring
        rw [hpas]
        have h1 : (1 : ℚ) * ((-1 : ℚ) ^ 0 * (2 : ℚ) ^ (0 * (0 - 1) / 2)) +
            ∑ k ∈ range (d + 1),
              (2 : ℚ) ^ (k + 1) * (mersenneBinom (d + 2) (k + 1) : ℚ) *
                ((-1 : ℚ) ^ (k + 1) * (2 : ℚ) ^ ((k + 1) * k / 2)) =
            ∑ k ∈ range (d + 2),
              (mersenneBinom (d + 2) k : ℚ) *
                ((-1 : ℚ) ^ k * (2 : ℚ) ^ (k * (k + 1) / 2)) := by
          conv_rhs => rw [sum_range_succ', mersenneBinom_zero_right, add_comm]
          simp only [Nat.cast_one, Nat.zero_mul, Nat.zero_div, pow_zero, mul_one]
          congr 1
          refine Finset.sum_congr (M := ℚ) rfl fun k _ ↦ ?_
          have hexp : (k + 1) + (k + 1) * k / 2 = (k + 1) * (k + 2) / 2 := by
            have heven : Even ((k + 1) * k) := by
              rcases Nat.even_or_odd k with hk | hk
              · exact hk.mul_left _
              · exact (hk.add_odd odd_one).mul_right _
            obtain ⟨t, ht⟩ := heven
            have hmul : (k + 1) * (k + 2) = 2 * (k + 1 + t) := by linarith
            omega
          calc
            (2 : ℚ) ^ (k + 1) * (mersenneBinom (d + 2) (k + 1) : ℚ) *
                ((-1 : ℚ) ^ (k + 1) * (2 : ℚ) ^ ((k + 1) * k / 2))
                = (mersenneBinom (d + 2) (k + 1) : ℚ) *
                    ((-1 : ℚ) ^ (k + 1) * ((2 : ℚ) ^ (k + 1) * (2 : ℚ) ^ ((k + 1) * k / 2))) := by
                    ring
            _ = (mersenneBinom (d + 2) (k + 1) : ℚ) *
                  ((-1 : ℚ) ^ (k + 1) * (2 : ℚ) ^ ((k + 1) * (k + 2) / 2)) := by
                  rw [← pow_add, hexp]
        have h2 : (∑ k ∈ range (d + 1),
            (mersenneBinom (d + 2) k : ℚ) *
              ((-1 : ℚ) ^ (k + 1) * (2 : ℚ) ^ ((k + 1) * k / 2))) =
            -∑ k ∈ range (d + 1),
              (mersenneBinom (d + 2) k : ℚ) *
                ((-1 : ℚ) ^ k * (2 : ℚ) ^ (k * (k + 1) / 2)) := by
          rw [← Finset.sum_neg_distrib]
          refine sum_congr rfl fun k _ ↦ ?_
          rw [pow_succ (-1 : ℚ) k, Nat.mul_comm (k + 1) k]
          ring
        simp only [mersenneBinom_zero_right, Nat.cast_one] at h1 ⊢
        rw [add_comm _ (1 * _), ← add_assoc, h1, h2, sum_range_succ]
        have hcancel : (∑ x ∈ range (d + 1),
              (mersenneBinom (d + 1 + 1) x : ℚ) *
                ((-1 : ℚ) ^ x * (2 : ℚ) ^ (x * (x + 1) / 2))) +
            (mersenneBinom (d + 1 + 1) (d + 1) : ℚ) *
              ((-1 : ℚ) ^ (d + 1) * (2 : ℚ) ^ ((d + 1) * (d + 1 + 1) / 2)) +
            -∑ k ∈ range (d + 1),
              (mersenneBinom (d + 1 + 1) k : ℚ) *
                ((-1 : ℚ) ^ k * (2 : ℚ) ^ (k * (k + 1) / 2)) =
            (mersenneBinom (d + 2) (d + 1) : ℚ) *
              ((-1 : ℚ) ^ (d + 1) * (2 : ℚ) ^ ((d + 1) * (d + 2) / 2)) := by
          have hd12 : d + 1 + 1 = d + 2 := by omega
          rw [hd12]
          ring
        rw [hcancel]
        have hb : mersenneBinom (d + 2) (d + 1) = mersenne (d + 2) := by
          rw [← @mersenneBinom_sub_self (d + 2) (d + 1) (by omega),
            show d + 2 - (d + 1) = 1 by omega, mersenneBinom_one_right]
        rw [hb]
        have hm0 : (mersenne (d + 2) : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (mersenne_pos.mpr (Nat.succ_pos (d + 1))).ne'
        rw [pow_succ (-1 : ℚ) (d + 1), Nat.mul_comm (d + 1) (d + 1 + 1)]
        field_simp

/-- The sequence $\{D_n\}_{n \ge 0}$ of Theorem 2.16 (line 539), defined recursively by
$D_0 = 1$ and $D_n = -\sum_{k=0}^{n-1} \binom{n}{k}_M D_k$ for $n \ge 1$. -/
def mersenneRecSeqD : ℕ → ℚ
  | 0 => 1
  | n + 1 => -∑ k ∈ (range (n + 1)).attach,
      (mersenneBinom (n + 1) k.1 : ℚ) * mersenneRecSeqD k.1
termination_by n => n
decreasing_by
  have := mem_range.mp k.2
  omega

@[simp]
theorem mersenneRecSeqD_zero : mersenneRecSeqD 0 = 1 := by simp [mersenneRecSeqD]

theorem mersenneRecSeqD_succ (n : ℕ) :
    mersenneRecSeqD (n + 1) =
      -∑ k ∈ range (n + 1), (mersenneBinom (n + 1) k : ℚ) * mersenneRecSeqD k := by
  rw [mersenneRecSeqD.eq_2,
    Finset.sum_attach (range (n + 1))
      (fun k ↦ (mersenneBinom (n + 1) k : ℚ) * mersenneRecSeqD k)]

/-- Theorem 2.16 (lines 537–542): $D_n = (-1)^n 2^{\frac{n(n-1)}{2}}$ for all $n \ge 0$. -/
theorem mersenneRecSeqD_eq (n : ℕ) :
    mersenneRecSeqD n = (-1 : ℚ) ^ n * (2 : ℚ) ^ (n * (n - 1) / 2) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [mersenneRecSeqD,
        Finset.sum_attach (range (m + 1))
          (fun k ↦ (mersenneBinom (m + 1) k : ℚ) * mersenneRecSeqD k),
        Nat.add_sub_cancel]
      have hsub : ∀ k ∈ range (m + 1),
          mersenneRecSeqD k = (-1 : ℚ) ^ k * (2 : ℚ) ^ (k * (k - 1) / 2) :=
        fun k hk ↦ ih k (mem_range.mp hk)
      rw [Finset.sum_congr rfl fun k hk ↦ by rw [hsub k hk]]
      cases m with
      | zero => simp
      | succ d =>
        rw [sum_range_succ']
        have hd2 : d + 1 + 1 = d + 2 := by omega
        simp only [Nat.add_sub_cancel, hd2]
        have hpas : (∑ k ∈ range (d + 1),
            (mersenneBinom (d + 2) (k + 1) : ℚ) *
              ((-1 : ℚ) ^ (k + 1) * (2 : ℚ) ^ ((k + 1) * k / 2))) =
            (∑ k ∈ range (d + 1),
              (2 : ℚ) ^ (k + 1) * (mersenneBinom (d + 1) (k + 1) : ℚ) *
                ((-1 : ℚ) ^ (k + 1) * (2 : ℚ) ^ ((k + 1) * k / 2))) +
              ∑ k ∈ range (d + 1),
                (mersenneBinom (d + 1) k : ℚ) *
                  ((-1 : ℚ) ^ (k + 1) * (2 : ℚ) ^ ((k + 1) * k / 2)) := by
          rw [← Finset.sum_add_distrib]
          refine sum_congr rfl fun k _ ↦ ?_
          have hrec : (mersenneBinom (d + 2) (k + 1) : ℚ) =
              (2 : ℚ) ^ (k + 1) * (mersenneBinom (d + 1) (k + 1) : ℚ) +
                (mersenneBinom (d + 1) k : ℚ) := by
            exact_mod_cast mersenneBinom_succ_succ (d + 1) k
          rw [hrec]
          ring
        rw [hpas]
        have h1 : (1 : ℚ) * ((-1 : ℚ) ^ 0 * (2 : ℚ) ^ (0 * (0 - 1) / 2)) +
            ∑ k ∈ range (d + 1),
              (2 : ℚ) ^ (k + 1) * (mersenneBinom (d + 1) (k + 1) : ℚ) *
                ((-1 : ℚ) ^ (k + 1) * (2 : ℚ) ^ ((k + 1) * k / 2)) =
            ∑ k ∈ range (d + 2),
              (mersenneBinom (d + 1) k : ℚ) *
                ((-1 : ℚ) ^ k * (2 : ℚ) ^ (k * (k + 1) / 2)) := by
          conv_rhs => rw [sum_range_succ', mersenneBinom_zero_right, add_comm]
          simp only [Nat.cast_one, Nat.zero_mul, Nat.zero_div, pow_zero, mul_one]
          congr 1
          refine Finset.sum_congr (M := ℚ) rfl fun k _ ↦ ?_
          have hexp : (k + 1) + (k + 1) * k / 2 = (k + 1) * (k + 2) / 2 := by
            have heven : Even ((k + 1) * k) := by
              rcases Nat.even_or_odd k with hk | hk
              · exact hk.mul_left _
              · exact (hk.add_odd odd_one).mul_right _
            obtain ⟨t, ht⟩ := heven
            have hmul : (k + 1) * (k + 2) = 2 * (k + 1 + t) := by linarith
            omega
          calc
            (2 : ℚ) ^ (k + 1) * (mersenneBinom (d + 1) (k + 1) : ℚ) *
                ((-1 : ℚ) ^ (k + 1) * (2 : ℚ) ^ ((k + 1) * k / 2))
                = (mersenneBinom (d + 1) (k + 1) : ℚ) *
                    ((-1 : ℚ) ^ (k + 1) * ((2 : ℚ) ^ (k + 1) * (2 : ℚ) ^ ((k + 1) * k / 2))) := by
                    ring
            _ = (mersenneBinom (d + 1) (k + 1) : ℚ) *
                  ((-1 : ℚ) ^ (k + 1) * (2 : ℚ) ^ ((k + 1) * (k + 2) / 2)) := by
                  rw [← pow_add, hexp]
        have h2 : (∑ k ∈ range (d + 1),
            (mersenneBinom (d + 1) k : ℚ) *
              ((-1 : ℚ) ^ (k + 1) * (2 : ℚ) ^ ((k + 1) * k / 2))) =
            -∑ k ∈ range (d + 1),
              (mersenneBinom (d + 1) k : ℚ) *
                ((-1 : ℚ) ^ k * (2 : ℚ) ^ (k * (k + 1) / 2)) := by
          rw [← Finset.sum_neg_distrib]
          refine sum_congr rfl fun k _ ↦ ?_
          rw [pow_succ (-1 : ℚ) k, Nat.mul_comm (k + 1) k]
          ring
        simp only [mersenneBinom_zero_right, Nat.cast_one] at h1 ⊢
        rw [add_comm _ (1 * _), ← add_assoc, h1, h2, sum_range_succ, add_right_comm,
          add_neg_cancel, zero_add, mersenneBinom_self, Nat.cast_one, one_mul,
          pow_succ (-1 : ℚ) (d + 1), Nat.mul_comm (d + 1) (d + 1 + 1)]
        ring

/-- Orthogonality corollary of Theorem 2.16: for every $m \ge 0$,
$\sum_{k=0}^m \binom{m}{k}_M (-1)^k 2^{\frac{k(k-1)}{2}} = \delta_{m,0}$. -/
theorem sum_mersenneBinom_neg_one_pow_two_pow (m : ℕ) :
    (∑ k ∈ range (m + 1),
        (mersenneBinom m k : ℚ) * ((-1 : ℚ) ^ k * (2 : ℚ) ^ (k * (k - 1) / 2))) =
      if m = 0 then 1 else 0 := by
  cases m with
  | zero => simp
  | succ d =>
    have hD := mersenneRecSeqD_eq (d + 1)
    rw [mersenneRecSeqD.eq_2,
      Finset.sum_attach (range (d + 1))
        (fun k ↦ (mersenneBinom (d + 1) k : ℚ) * mersenneRecSeqD k),
      Nat.add_sub_cancel] at hD
    have hsub : ∀ k ∈ range (d + 1),
        mersenneRecSeqD k = (-1 : ℚ) ^ k * (2 : ℚ) ^ (k * (k - 1) / 2) :=
      fun k _ ↦ mersenneRecSeqD_eq k
    rw [Finset.sum_congr rfl fun k hk ↦ by rw [hsub k hk]] at hD
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have hsub1 : (d + 1) * (d + 1 - 1) / 2 = (d + 1) * d / 2 := rfl
    rw [sum_range_succ, mersenneBinom_self, Nat.cast_one, one_mul, hsub1]
    linarith

end Papers.arxiv_2607_01269
