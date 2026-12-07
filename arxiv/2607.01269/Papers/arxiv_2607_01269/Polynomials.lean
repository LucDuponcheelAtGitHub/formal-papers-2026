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

public import Papers.arxiv_2607_01269.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.RingTheory.PowerSeries.Inverse

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Mersenne-Bernoulli and Mersenne-Euler Numbers and Polynomials

This module formalizes the definitions, generating functions, addition theorems, recurrences,
explicit low-degree evaluations, and mixed convolution identities for the Mersenne-Bernoulli
and Mersenne-Euler numbers and polynomials from Section 2 (lines 104–320) of
Artatrana Suna and Prasanta Kumar Ray, *On Mersenne-Bernoulli and Mersenne-Euler polynomials*
(`arXiv:2607.01269v1`).

## Main declarations

- `mersenneExpDivX`, `mersenneBernoulliSeries`, `mersenneExpAddOneHalf`, `mersenneEulerSeries`:
  formal generating power series $\frac{e_M^t - 1}{t}$, $\frac{t}{e_M^t - 1}$,
  $\frac{e_M^t + 1}{2}$, and $\frac{2}{e_M^t + 1}$ over any commutative $\mathbb{Q}$-algebra
- `mersenneBernoulli`, `mersenneEuler`: the Mersenne-Bernoulli numbers $B_{n,M} \in \mathbb{Q}$
  and Mersenne-Euler numbers $E_{n,M} \in \mathbb{Q}$
- `mersenneBernoulliPoly`, `mersenneEulerPoly`, `mersenneBernoulliPolyOver`,
  `mersenneEulerPolyOver`: the Mersenne-Bernoulli polynomials $B_{n,M}(X)$ and Mersenne-Euler
  polynomials $E_{n,M}(X)$ and their base-changes to any commutative $\mathbb{Q}$-algebra
- `mersenneBernoulliPoly_monic`, `mersenneBernoulliPoly_natDegree`, `mersenneEulerPoly_monic`,
  `mersenneEulerPoly_natDegree`, `mersenneBernoulliPolyOver_monic`,
  `mersenneBernoulliPolyOver_natDegree`, `mersenneEulerPolyOver_monic`,
  `mersenneEulerPolyOver_natDegree`: monicity and degree $n$
- `monomial_eq_sum_mersenneBernoulliPoly`, `sum_mersenneBinom_div_mersenne_mul_mersenneBernoulli`:
  Proposition 2.1 and Eq. `(8)` (line 129)
- `evalMBinom_mersenneBernoulliPoly`, `evalMBinom_mersenneEulerPoly`:
  Theorem 2.2 (lines 133–142), $M$-binomial addition laws
- `mersenneBernoulliPoly_shift_one`, `mersenneEulerPoly_shift_one`,
  `mersenneBernoulliPoly_eval_one`, `mersenneEulerPoly_eval_one`:
  Theorem 2.3 and endpoint evaluations Eq. `(9)` (line 181) and Eq. `(10)` (line 185)
- `mersenneBernoulliPoly_eq_sub_sum`, `mersenneEulerPoly_eq_sub_sum`,
  `mersenneBernoulli_eq_neg_div_sum`, `mersenneEuler_eq_neg_half_sum`:
  Corollary 2.4 and recursions `(11)`–`(15)`
- `mersenneBernoulliPoly_eval`, `mersenneEulerPoly_eval`:
  Theorem 2.5 (lines 236–245)
- `mersenneEulerPoly_pred_eq_sum`, `mersenneBernoulliPoly_eq_add_sum`,
  `sum_mersenneBinom_mersenneBernoulli_mersenneEuler`:
  Theorems 2.6 and 2.7 and Corollary 2.8

## Source correspondence

- `Bernoulli_Mersenne.tex`, Section 2 (lines 104–320):
  - Generating functions `(6)` (line 106) and `(7)` (line 110): `mersenneBernoulliPolyGen_eq`,
    `mersenneEulerPolyGen_eq`
  - Proposition 2.1 (lines 114–119) and Eq. `(8)` (line 129):
    `monomial_eq_sum_mersenneBernoulliPoly`, `sum_mersenneBinom_div_mersenne_mul_mersenneBernoulli`
  - Theorem 2.2 (lines 133–142):
    `evalMBinom_mersenneBernoulliPoly`, `evalMBinom_mersenneEulerPoly`
  - Theorem 2.3 (lines 153–162) and Eqs. `(9)`–`(10)`:
    `mersenneBernoulliPoly_shift_one`, `mersenneEulerPoly_shift_one`,
    `mersenneBernoulliPoly_eval_one`, `mersenneEulerPoly_eval_one`
  - Corollary 2.4 (lines 188–197) and Eqs. `(11)`–`(15)`:
    `mersenneBernoulliPoly_eq_sub_sum`, `mersenneEulerPoly_eq_sub_sum`,
    `mersenneBernoulli_eq_neg_div_sum`, `mersenneEuler_eq_neg_half_sum`,
    `mersenneBernoulli_eq_sum`, `mersenneEuler_eq_neg_sum`, `sum_mersenneBinom_mersenneEuler`
  - Theorem 2.5 (lines 236–245) and explicit terms (lines 255–268):
    `mersenneBernoulliPoly_eval`, `mersenneEulerPoly_eval`, `mersenneBernoulliPoly_monic`,
    `mersenneBernoulliPoly_natDegree`, `mersenneEulerPoly_monic`, `mersenneEulerPoly_natDegree`,
    `mersenneBernoulli_zero`, `mersenneBernoulli_one`, `mersenneBernoulli_two`,
    `mersenneBernoulli_three`, `mersenneEuler_zero`, `mersenneEuler_one`,
    `mersenneEuler_two`, `mersenneEuler_three`
  - Theorems 2.6–2.7 (lines 270–298) and Corollary 2.8 (lines 312–317):
    `mersenneEulerPoly_pred_eq_sum`, `mersenneBernoulliPoly_eq_add_sum`,
    `sum_mersenneBinom_mersenneBernoulli_mersenneEuler`

## Formalization notes

- Eq. `(10)` (line 186) states $E_{n,M}(1) = -E_{n,M}$ for all $n \ge 0$; for $n = 0$,
  $E_{0,M}(1) = 1 \ne -1 = -E_{0,M}$. `mersenneEulerPoly_eval_one` states the valid range
  $1 \le n$, and `mersenneEulerPoly_zero_eval_one_ne_neg` records the $n = 0$ counterexample.
-/

public section

open Finset
open scoped PowerSeries

namespace Papers.arxiv_2607_01269

/-! ### Generating power series $\frac{t}{e_M^t - 1}$ and $\frac{2}{e_M^t + 1}$ -/

section GeneratingSeries

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The divided $M$-exponential power series
$\frac{e_M^t - 1}{t} = \sum_{n=0}^{\infty} \frac{t^n}{M_{n+1}!} \in R\llbracket X \rrbracket$. -/
def mersenneExpDivX : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ algebraMap ℚ R (1 / (mersenneFactorial (n + 1) : ℚ))

/-- Definitional unfolding of `mersenneExpDivX`. -/
theorem mersenneExpDivX_def :
    mersenneExpDivX R =
      PowerSeries.mk fun n ↦ algebraMap ℚ R (1 / (mersenneFactorial (n + 1) : ℚ)) := by
  unfold mersenneExpDivX
  rfl

variable {R}

@[simp, grind =]
theorem coeff_mersenneExpDivX (n : ℕ) :
    PowerSeries.coeff n (mersenneExpDivX R) =
      algebraMap ℚ R (1 / (mersenneFactorial (n + 1) : ℚ)) := by
  rw [mersenneExpDivX_def, PowerSeries.coeff_mk]

variable (R)

@[simp, grind =]
theorem constantCoeff_mersenneExpDivX : PowerSeries.constantCoeff (mersenneExpDivX R) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_mersenneExpDivX]
  simp

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve `mersenneExpDivX`. -/
@[simp]
theorem map_mersenneExpDivX {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) :
    PowerSeries.map f (mersenneExpDivX R) = mersenneExpDivX S := by
  ext n
  simp [RingHom.map_rat_algebraMap]

/-- Multiplying `mersenneExpDivX R` by `PowerSeries.X` yields `mersenneExp 1 - 1`. -/
theorem X_mul_mersenneExpDivX :
    (PowerSeries.X : R⟦X⟧) * mersenneExpDivX R = mersenneExp 1 - 1 := by
  ext (_ | n) <;> simp [PowerSeries.coeff_succ_X_mul]

/-- The $M$-Bernoulli exponential generating series
$\frac{t}{e_M^t - 1} \in R\llbracket X \rrbracket$,
defined as the multiplicative inverse of `mersenneExpDivX R`. -/
noncomputable def mersenneBernoulliSeries : R⟦X⟧ :=
  PowerSeries.invOfUnit (mersenneExpDivX R) 1

/-- Definitional unfolding of `mersenneBernoulliSeries`. -/
theorem mersenneBernoulliSeries_def :
    mersenneBernoulliSeries R = PowerSeries.invOfUnit (mersenneExpDivX R) 1 := by
  unfold mersenneBernoulliSeries
  rfl

/-- Right inverse relation $\frac{e_M^t - 1}{t} \cdot \frac{t}{e_M^t - 1} = 1$. -/
theorem mersenneExpDivX_mul_mersenneBernoulliSeries :
    mersenneExpDivX R * mersenneBernoulliSeries R = 1 := by
  rw [mersenneBernoulliSeries_def]
  exact PowerSeries.mul_invOfUnit (mersenneExpDivX R) 1 (constantCoeff_mersenneExpDivX R)

/-- Left inverse relation $\frac{t}{e_M^t - 1} \cdot \frac{e_M^t - 1}{t} = 1$. -/
theorem mersenneBernoulliSeries_mul_mersenneExpDivX :
    mersenneBernoulliSeries R * mersenneExpDivX R = 1 := by
  rw [mul_comm]
  exact mersenneExpDivX_mul_mersenneBernoulliSeries R

/-- Fundamental generating relation $\frac{t}{e_M^t - 1} (e_M^t - 1) = t$. -/
theorem mersenneBernoulliSeries_mul_exp_sub_one :
    mersenneBernoulliSeries R * (mersenneExp 1 - 1) = PowerSeries.X := by
  calc
    mersenneBernoulliSeries R * (mersenneExp 1 - 1)
        = mersenneBernoulliSeries R * (PowerSeries.X * mersenneExpDivX R) := by
            rw [X_mul_mersenneExpDivX]
    _ = (mersenneBernoulliSeries R * mersenneExpDivX R) * PowerSeries.X := by ring
    _ = PowerSeries.X := by rw [mersenneBernoulliSeries_mul_mersenneExpDivX, one_mul]

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve
`mersenneBernoulliSeries`. -/
@[simp]
theorem map_mersenneBernoulliSeries {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) :
    PowerSeries.map f (mersenneBernoulliSeries R) = mersenneBernoulliSeries S := by
  have h1 : PowerSeries.map f (mersenneBernoulliSeries R) * mersenneExpDivX S = 1 := by
    rw [← map_mersenneExpDivX R f, ← map_mul, mersenneBernoulliSeries_mul_mersenneExpDivX, map_one]
  calc
    PowerSeries.map f (mersenneBernoulliSeries R)
        = PowerSeries.map f (mersenneBernoulliSeries R) *
            (mersenneExpDivX S * mersenneBernoulliSeries S) := by
            rw [mersenneExpDivX_mul_mersenneBernoulliSeries, mul_one]
    _ = (PowerSeries.map f (mersenneBernoulliSeries R) * mersenneExpDivX S) *
          mersenneBernoulliSeries S := by ring
    _ = mersenneBernoulliSeries S := by rw [h1, one_mul]

/-- The shifted $M$-exponential power series $\frac{e_M^t + 1}{2} =
1 + \frac{1}{2}\sum_{n=1}^{\infty} \frac{t^n}{M_n!} \in R\llbracket X \rrbracket$. -/
def mersenneExpAddOneHalf : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ algebraMap ℚ R (if n = 0 then 1 else 1 / (2 * (mersenneFactorial n : ℚ)))

/-- Definitional unfolding of `mersenneExpAddOneHalf`. -/
theorem mersenneExpAddOneHalf_def :
    mersenneExpAddOneHalf R =
      PowerSeries.mk fun n ↦
        algebraMap ℚ R (if n = 0 then 1 else 1 / (2 * (mersenneFactorial n : ℚ))) := by
  unfold mersenneExpAddOneHalf
  rfl

variable {R}

@[simp, grind =]
theorem coeff_mersenneExpAddOneHalf (n : ℕ) :
    PowerSeries.coeff n (mersenneExpAddOneHalf R) =
      algebraMap ℚ R (if n = 0 then 1 else 1 / (2 * (mersenneFactorial n : ℚ))) := by
  rw [mersenneExpAddOneHalf_def, PowerSeries.coeff_mk]

variable (R)

@[simp, grind =]
theorem constantCoeff_mersenneExpAddOneHalf :
    PowerSeries.constantCoeff (mersenneExpAddOneHalf R) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_mersenneExpAddOneHalf]
  simp

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve
`mersenneExpAddOneHalf`. -/
@[simp]
theorem map_mersenneExpAddOneHalf {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) :
    PowerSeries.map f (mersenneExpAddOneHalf R) = mersenneExpAddOneHalf S := by
  ext n
  simp [RingHom.map_rat_algebraMap]

/-- Multiplying `mersenneExpAddOneHalf R` by `2` yields `mersenneExp 1 + 1`. -/
theorem two_mul_mersenneExpAddOneHalf :
    (2 : R⟦X⟧) * mersenneExpAddOneHalf R = mersenneExp 1 + 1 := by
  ext (_ | n)
  · simp [two_mul]
  · rw [two_mul]
    simp only [map_add, coeff_mersenneExpAddOneHalf, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ↓reduceIte, coeff_mersenneExp, one_pow, one_mul, PowerSeries.coeff_one]
    have hq : (1 / (2 * (mersenneFactorial (n + 1) : ℚ))) +
        (1 / (2 * (mersenneFactorial (n + 1) : ℚ))) =
        1 / (mersenneFactorial (n + 1) : ℚ) := by ring
    rw [← map_add, hq, add_zero]

/-- The $M$-Euler exponential generating series $\frac{2}{e_M^t + 1} \in R\llbracket X \rrbracket$,
defined as the multiplicative inverse of `mersenneExpAddOneHalf R`. -/
noncomputable def mersenneEulerSeries : R⟦X⟧ :=
  PowerSeries.invOfUnit (mersenneExpAddOneHalf R) 1

/-- Definitional unfolding of `mersenneEulerSeries`. -/
theorem mersenneEulerSeries_def :
    mersenneEulerSeries R = PowerSeries.invOfUnit (mersenneExpAddOneHalf R) 1 := by
  unfold mersenneEulerSeries
  rfl

/-- Right inverse relation $\frac{e_M^t + 1}{2} \cdot \frac{2}{e_M^t + 1} = 1$. -/
theorem mersenneExpAddOneHalf_mul_mersenneEulerSeries :
    mersenneExpAddOneHalf R * mersenneEulerSeries R = 1 := by
  rw [mersenneEulerSeries_def]
  exact PowerSeries.mul_invOfUnit (mersenneExpAddOneHalf R) 1
    (constantCoeff_mersenneExpAddOneHalf R)

/-- Left inverse relation $\frac{2}{e_M^t + 1} \cdot \frac{e_M^t + 1}{2} = 1$. -/
theorem mersenneEulerSeries_mul_mersenneExpAddOneHalf :
    mersenneEulerSeries R * mersenneExpAddOneHalf R = 1 := by
  rw [mul_comm]
  exact mersenneExpAddOneHalf_mul_mersenneEulerSeries R

/-- Fundamental generating relation $\frac{2}{e_M^t + 1} (e_M^t + 1) = 2$. -/
theorem mersenneEulerSeries_mul_exp_add_one :
    mersenneEulerSeries R * (mersenneExp 1 + 1) = 2 := by
  calc
    mersenneEulerSeries R * (mersenneExp 1 + 1)
        = mersenneEulerSeries R * ((2 : R⟦X⟧) * mersenneExpAddOneHalf R) := by
            rw [two_mul_mersenneExpAddOneHalf]
    _ = 2 * (mersenneEulerSeries R * mersenneExpAddOneHalf R) := by ring
    _ = 2 := by rw [mersenneEulerSeries_mul_mersenneExpAddOneHalf, mul_one]

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve `mersenneEulerSeries`. -/
@[simp]
theorem map_mersenneEulerSeries {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) :
    PowerSeries.map f (mersenneEulerSeries R) = mersenneEulerSeries S := by
  have h1 : PowerSeries.map f (mersenneEulerSeries R) * mersenneExpAddOneHalf S = 1 := by
    rw [← map_mersenneExpAddOneHalf R f, ← map_mul, mersenneEulerSeries_mul_mersenneExpAddOneHalf,
      map_one]
  calc
    PowerSeries.map f (mersenneEulerSeries R)
        = PowerSeries.map f (mersenneEulerSeries R) *
            (mersenneExpAddOneHalf S * mersenneEulerSeries S) := by
            rw [mersenneExpAddOneHalf_mul_mersenneEulerSeries, mul_one]
    _ = (PowerSeries.map f (mersenneEulerSeries R) * mersenneExpAddOneHalf S) *
          mersenneEulerSeries S := by ring
    _ = mersenneEulerSeries S := by rw [h1, one_mul]

end GeneratingSeries

/-! ### Mersenne-Bernoulli and Mersenne-Euler numbers and polynomials -/

/-- The $n$-th Mersenne-Bernoulli number $B_{n,M} \in \mathbb{Q}$, defined from the formal
generating expansion $\frac{t}{e_M^t - 1} = \sum_{n=0}^{\infty} B_{n,M} \frac{t^n}{M_n!}$. -/
noncomputable def mersenneBernoulli (n : ℕ) : ℚ :=
  PowerSeries.coeff n (mersenneBernoulliSeries ℚ) * (mersenneFactorial n : ℚ)

/-- Definitional unfolding of `mersenneBernoulli`. -/
theorem mersenneBernoulli_def (n : ℕ) :
    mersenneBernoulli n =
      PowerSeries.coeff n (mersenneBernoulliSeries ℚ) * (mersenneFactorial n : ℚ) := by
  unfold mersenneBernoulli
  rfl

/-- Coefficient extraction from `mersenneBernoulliSeries R` over any commutative
$\mathbb{Q}$-algebra `R`: $[X^n] \frac{t}{e_M^t - 1} = \frac{B_{n,M}}{M_n!}$. -/
theorem coeff_mersenneBernoulliSeries {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) :
    PowerSeries.coeff n (mersenneBernoulliSeries R) =
      algebraMap ℚ R (mersenneBernoulli n / (mersenneFactorial n : ℚ)) := by
  rw [← map_mersenneBernoulliSeries ℚ (algebraMap ℚ R), PowerSeries.coeff_map,
    mersenneBernoulli_def]
  have hfac : (mersenneFactorial n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (mersenneFactorial_ne_zero n)
  congr 1
  field_simp

/-- The $n$-th Mersenne-Euler number $E_{n,M} \in \mathbb{Q}$, defined from the formal generating
expansion $\frac{2}{e_M^t + 1} = \sum_{n=0}^{\infty} E_{n,M} \frac{t^n}{M_n!}$. -/
noncomputable def mersenneEuler (n : ℕ) : ℚ :=
  PowerSeries.coeff n (mersenneEulerSeries ℚ) * (mersenneFactorial n : ℚ)

/-- Definitional unfolding of `mersenneEuler`. -/
theorem mersenneEuler_def (n : ℕ) :
    mersenneEuler n =
      PowerSeries.coeff n (mersenneEulerSeries ℚ) * (mersenneFactorial n : ℚ) := by
  unfold mersenneEuler
  rfl

/-- Coefficient extraction from `mersenneEulerSeries R` over any commutative $\mathbb{Q}$-algebra
`R`: $[X^n] \frac{2}{e_M^t + 1} = \frac{E_{n,M}}{M_n!}$. -/
theorem coeff_mersenneEulerSeries {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) :
    PowerSeries.coeff n (mersenneEulerSeries R) =
      algebraMap ℚ R (mersenneEuler n / (mersenneFactorial n : ℚ)) := by
  rw [← map_mersenneEulerSeries ℚ (algebraMap ℚ R), PowerSeries.coeff_map,
    mersenneEuler_def]
  have hfac : (mersenneFactorial n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (mersenneFactorial_ne_zero n)
  congr 1
  field_simp

/-- The $n$-th Mersenne-Bernoulli polynomial
$B_{n,M}(X) = \sum_{k=0}^n \binom{n}{k}_M B_{k,M} X^{n-k} \in \mathbb{Q}[X]$. -/
noncomputable def mersenneBernoulliPoly (n : ℕ) : Polynomial ℚ :=
  ∑ k ∈ range (n + 1), Polynomial.monomial (n - k) ((mersenneBinom n k : ℚ) * mersenneBernoulli k)

/-- Definitional unfolding of `mersenneBernoulliPoly`. -/
theorem mersenneBernoulliPoly_def (n : ℕ) :
    mersenneBernoulliPoly n =
      ∑ k ∈ range (n + 1),
        Polynomial.monomial (n - k) ((mersenneBinom n k : ℚ) * mersenneBernoulli k) := by
  unfold mersenneBernoulliPoly
  rfl

/-- The $n$-th Mersenne-Euler polynomial
$E_{n,M}(X) = \sum_{k=0}^n \binom{n}{k}_M E_{k,M} X^{n-k} \in \mathbb{Q}[X]$. -/
noncomputable def mersenneEulerPoly (n : ℕ) : Polynomial ℚ :=
  ∑ k ∈ range (n + 1), Polynomial.monomial (n - k) ((mersenneBinom n k : ℚ) * mersenneEuler k)

/-- Definitional unfolding of `mersenneEulerPoly`. -/
theorem mersenneEulerPoly_def (n : ℕ) :
    mersenneEulerPoly n =
      ∑ k ∈ range (n + 1),
        Polynomial.monomial (n - k) ((mersenneBinom n k : ℚ) * mersenneEuler k) := by
  unfold mersenneEulerPoly
  rfl

/-- Base-change of `mersenneBernoulliPoly n` to any commutative $\mathbb{Q}$-algebra `R`. -/
noncomputable def mersenneBernoulliPolyOver (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    Polynomial R :=
  (mersenneBernoulliPoly n).map (algebraMap ℚ R)

/-- Base-change of `mersenneEulerPoly n` to any commutative $\mathbb{Q}$-algebra `R`. -/
noncomputable def mersenneEulerPolyOver (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    Polynomial R :=
  (mersenneEulerPoly n).map (algebraMap ℚ R)

/-- Explicit expansion of `mersenneBernoulliPolyOver R n`. -/
theorem mersenneBernoulliPolyOver_eq_sum (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    mersenneBernoulliPolyOver R n =
      ∑ k ∈ range (n + 1),
        Polynomial.monomial (n - k)
          ((mersenneBinom n k : R) * algebraMap ℚ R (mersenneBernoulli k)) := by
  simp [mersenneBernoulliPolyOver, mersenneBernoulliPoly_def, Polynomial.map_sum,
    Polynomial.map_monomial, map_natCast]

/-- Explicit expansion of `mersenneEulerPolyOver R n`. -/
theorem mersenneEulerPolyOver_eq_sum (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    mersenneEulerPolyOver R n =
      ∑ k ∈ range (n + 1),
        Polynomial.monomial (n - k)
          ((mersenneBinom n k : R) * algebraMap ℚ R (mersenneEuler k)) := by
  simp [mersenneEulerPolyOver, mersenneEulerPoly_def, Polynomial.map_sum,
    Polynomial.map_monomial, map_natCast]

@[simp, grind =]
theorem mersenneBernoulliPolyOver_rat (n : ℕ) :
    mersenneBernoulliPolyOver ℚ n = mersenneBernoulliPoly n := by
  simp [mersenneBernoulliPolyOver]

@[simp, grind =]
theorem mersenneEulerPolyOver_rat (n : ℕ) :
    mersenneEulerPolyOver ℚ n = mersenneEulerPoly n := by
  simp [mersenneEulerPolyOver]

private lemma eval_finset_sum_poly {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial R) (x : R) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

/-- Theorem 2.5 (lines 236–245, first identity): evaluation formula
$B_{n,M}(x) = \sum_{k=0}^n \binom{n}{k}_M B_{k,M} x^{n-k}$ in any commutative $\mathbb{Q}$-algebra
`R`. -/
theorem mersenneBernoulliPoly_eval {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) (x : R) :
    (mersenneBernoulliPolyOver R n).eval x =
      ∑ k ∈ range (n + 1),
        (mersenneBinom n k : R) * algebraMap ℚ R (mersenneBernoulli k) * x ^ (n - k) := by
  simp [mersenneBernoulliPolyOver_eq_sum, eval_finset_sum_poly, Polynomial.eval_monomial]

/-- Theorem 2.5 (lines 236–245, second identity): evaluation formula
$E_{n,M}(x) = \sum_{k=0}^n \binom{n}{k}_M E_{k,M} x^{n-k}$ in any commutative $\mathbb{Q}$-algebra
`R`. -/
theorem mersenneEulerPoly_eval {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) (x : R) :
    (mersenneEulerPolyOver R n).eval x =
      ∑ k ∈ range (n + 1),
        (mersenneBinom n k : R) * algebraMap ℚ R (mersenneEuler k) * x ^ (n - k) := by
  simp [mersenneEulerPolyOver_eq_sum, eval_finset_sum_poly, Polynomial.eval_monomial]

/-- Evaluation at $x = 0$ recovers $B_{n,M}$. -/
@[simp, grind =]
theorem mersenneBernoulliPoly_eval_zero {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) :
    (mersenneBernoulliPolyOver R n).eval 0 = algebraMap ℚ R (mersenneBernoulli n) := by
  rw [mersenneBernoulliPoly_eval, sum_range_succ,
    Finset.sum_eq_zero (fun k hk ↦ by
      have := mem_range.mp hk
      simp [zero_pow (by omega : n - k ≠ 0)]),
    zero_add]
  simp

/-- Evaluation at $x = 0$ recovers $E_{n,M}$. -/
@[simp, grind =]
theorem mersenneEulerPoly_eval_zero {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) :
    (mersenneEulerPolyOver R n).eval 0 = algebraMap ℚ R (mersenneEuler n) := by
  rw [mersenneEulerPoly_eval, sum_range_succ,
    Finset.sum_eq_zero (fun k hk ↦ by
      have := mem_range.mp hk
      simp [zero_pow (by omega : n - k ≠ 0)]),
    zero_add]
  simp

private lemma algebraMap_rat_poly (R : Type*) [CommRing R] [Algebra ℚ R] (q : ℚ) :
    algebraMap ℚ (Polynomial R) q = Polynomial.C (algebraMap ℚ R q) :=
  rfl

private lemma map_C_mersenneExp_one (R : Type*) [CommRing R] [Algebra ℚ R] :
    PowerSeries.map (Polynomial.C : R →+* Polynomial R) (mersenneExp 1) = mersenneExp 1 := by
  ext k : 1
  rw [PowerSeries.coeff_map, coeff_mersenneExp, coeff_mersenneExp, one_pow, one_pow,
    one_mul, one_mul, algebraMap_rat_poly]

private lemma poly_eq_of_mul_inv_mersenneFactorial {R : Type*} [CommRing R] [Algebra ℚ R]
    (n : ℕ) {p q : Polynomial R}
    (h : p * algebraMap ℚ (Polynomial R) (1 / (mersenneFactorial n : ℚ)) =
      q * algebraMap ℚ (Polynomial R) (1 / (mersenneFactorial n : ℚ))) :
    p = q := by
  have hmul : (algebraMap ℚ (Polynomial R) (1 / (mersenneFactorial n : ℚ))) *
      (mersenneFactorial n : Polynomial R) = 1 := by
    rw [← map_natCast (algebraMap ℚ (Polynomial R)), ← map_mul]
    have hq : (1 / (mersenneFactorial n : ℚ)) * (mersenneFactorial n : ℚ) = 1 := by
      have : (mersenneFactorial n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (mersenneFactorial_ne_zero n)
      field_simp
    rw [hq, map_one]
  calc
    p = p * (algebraMap ℚ (Polynomial R) (1 / (mersenneFactorial n : ℚ)) *
          (mersenneFactorial n : Polynomial R)) := by rw [hmul, mul_one]
    _ = (p * algebraMap ℚ (Polynomial R) (1 / (mersenneFactorial n : ℚ))) *
          (mersenneFactorial n : Polynomial R) := by ring
    _ = (q * algebraMap ℚ (Polynomial R) (1 / (mersenneFactorial n : ℚ))) *
          (mersenneFactorial n : Polynomial R) := by rw [h]
    _ = q * (algebraMap ℚ (Polynomial R) (1 / (mersenneFactorial n : ℚ)) *
          (mersenneFactorial n : Polynomial R)) := by ring
    _ = q := by rw [hmul, mul_one]

/-! ### Generating functions for $B_{n,M}(X)$ and $E_{n,M}(X)$ -/

section PolyGenerating

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The formal $M$-exponential generating series of the Mersenne-Bernoulli polynomials
$\sum_{n=0}^{\infty} B_{n,M}(X) \frac{t^n}{M_n!} \in (R[X])\llbracket X \rrbracket$. -/
noncomputable def mersenneBernoulliPolyGen : (Polynomial R)⟦X⟧ :=
  PowerSeries.mk fun n ↦
    mersenneBernoulliPolyOver R n * Polynomial.C (algebraMap ℚ R (1 / (mersenneFactorial n : ℚ)))

/-- Definitional unfolding of `mersenneBernoulliPolyGen`. -/
theorem mersenneBernoulliPolyGen_def :
    mersenneBernoulliPolyGen R =
      PowerSeries.mk fun n ↦
        mersenneBernoulliPolyOver R n *
          Polynomial.C (algebraMap ℚ R (1 / (mersenneFactorial n : ℚ))) := by
  rw [mersenneBernoulliPolyGen]

/-- The formal $M$-exponential generating series of the Mersenne-Euler polynomials
$\sum_{n=0}^{\infty} E_{n,M}(X) \frac{t^n}{M_n!} \in (R[X])\llbracket X \rrbracket$. -/
noncomputable def mersenneEulerPolyGen : (Polynomial R)⟦X⟧ :=
  PowerSeries.mk fun n ↦
    mersenneEulerPolyOver R n * Polynomial.C (algebraMap ℚ R (1 / (mersenneFactorial n : ℚ)))

/-- Definitional unfolding of `mersenneEulerPolyGen`. -/
theorem mersenneEulerPolyGen_def :
    mersenneEulerPolyGen R =
      PowerSeries.mk fun n ↦
        mersenneEulerPolyOver R n *
          Polynomial.C (algebraMap ℚ R (1 / (mersenneFactorial n : ℚ))) := by
  rw [mersenneEulerPolyGen]

private lemma map_C_mersenneBernoulliSeries :
    PowerSeries.map Polynomial.C (mersenneBernoulliSeries R) =
      PowerSeries.mk fun k ↦
        Polynomial.C (algebraMap ℚ R (mersenneBernoulli k)) *
          algebraMap ℚ (Polynomial R) (1 / (mersenneFactorial k : ℚ)) := by
  ext k : 1
  rw [PowerSeries.coeff_map, coeff_mersenneBernoulliSeries, PowerSeries.coeff_mk,
    algebraMap_rat_poly, ← Polynomial.C_mul, ← map_mul]
  congr 2
  ring

/-- Eq. `(6)` (line 106):
$\sum_{n=0}^{\infty} B_{n,M}(X) \frac{t^n}{M_n!} = \frac{t}{e_M^t - 1} e_M^{Xt}$. -/
theorem mersenneBernoulliPolyGen_eq :
    mersenneBernoulliPolyGen R =
      PowerSeries.map Polynomial.C (mersenneBernoulliSeries R) * mersenneExp Polynomial.X := by
  ext n : 1
  rw [mersenneBernoulliPolyGen, PowerSeries.coeff_mk, map_C_mersenneBernoulliSeries,
    mersenneExp_def, coeff_mul_mersenne_egf, mersenneBernoulliPolyOver_eq_sum, algebraMap_rat_poly]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul, Polynomial.C_eq_natCast]

private lemma map_C_mersenneEulerSeries :
    PowerSeries.map Polynomial.C (mersenneEulerSeries R) =
      PowerSeries.mk fun k ↦
        Polynomial.C (algebraMap ℚ R (mersenneEuler k)) *
          algebraMap ℚ (Polynomial R) (1 / (mersenneFactorial k : ℚ)) := by
  ext k : 1
  rw [PowerSeries.coeff_map, coeff_mersenneEulerSeries, PowerSeries.coeff_mk,
    algebraMap_rat_poly, ← Polynomial.C_mul, ← map_mul]
  congr 2
  ring

/-- Eq. `(7)`:
$\sum_{n=0}^{\infty} E_{n,M}(X) \frac{t^n}{M_n!} = \frac{2}{e_M^t + 1} e_M^{Xt}$. -/
theorem mersenneEulerPolyGen_eq :
    mersenneEulerPolyGen R =
      PowerSeries.map Polynomial.C (mersenneEulerSeries R) * mersenneExp Polynomial.X := by
  ext n : 1
  rw [mersenneEulerPolyGen, PowerSeries.coeff_mk, map_C_mersenneEulerSeries,
    mersenneExp_def, coeff_mul_mersenne_egf, mersenneEulerPolyOver_eq_sum, algebraMap_rat_poly]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul, Polynomial.C_eq_natCast]

end PolyGenerating

/-! ### Proposition 2.1, Addition Theorem 2.2, Shift Theorem 2.3, and Corollary 2.4 -/

/-- Unfolding `mersenneBernoulliPolyGen R` via `algebraMap ℚ (Polynomial R)`. -/
theorem mersenneBernoulliPolyGen_eq_mk_over (R : Type*) [CommRing R] [Algebra ℚ R] :
    mersenneBernoulliPolyGen R =
      PowerSeries.mk fun k ↦
        mersenneBernoulliPolyOver R k *
          algebraMap ℚ (Polynomial R) (1 / (mersenneFactorial k : ℚ)) := by
  ext k : 1
  rw [mersenneBernoulliPolyGen, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    algebraMap_rat_poly]

/-- Unfolding `mersenneEulerPolyGen R` via `algebraMap ℚ (Polynomial R)`. -/
theorem mersenneEulerPolyGen_eq_mk_over (R : Type*) [CommRing R] [Algebra ℚ R] :
    mersenneEulerPolyGen R =
      PowerSeries.mk fun k ↦
        mersenneEulerPolyOver R k *
          algebraMap ℚ (Polynomial R) (1 / (mersenneFactorial k : ℚ)) := by
  ext k : 1
  rw [mersenneEulerPolyGen, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    algebraMap_rat_poly]

/-- Proposition 2.1 (lines 114–119): for every $n \ge 0$ and $x \in R$,
$x^n = \sum_{k=0}^n \binom{n}{k}_M \frac{1}{M_{k+1}} B_{n-k,M}(x)$. -/
theorem monomial_eq_sum_mersenneBernoulliPoly {R : Type*} [CommRing R] [Algebra ℚ R]
    (n : ℕ) (x : R) :
    x ^ n =
      ∑ k ∈ range (n + 1),
        (mersenneBinom n k : R) * algebraMap ℚ R (1 / (mersenne (k + 1) : ℚ)) *
          (mersenneBernoulliPolyOver R (n - k)).eval x := by
  have hps : mersenneExp (Polynomial.X : Polynomial R) =
      PowerSeries.map Polynomial.C (mersenneExpDivX R) * mersenneBernoulliPolyGen R := by
    calc
      mersenneExp (Polynomial.X : Polynomial R)
          = (PowerSeries.map Polynomial.C (mersenneExpDivX R * mersenneBernoulliSeries R)) *
              mersenneExp Polynomial.X := by
              rw [mersenneExpDivX_mul_mersenneBernoulliSeries, map_one, one_mul]
      _ = PowerSeries.map Polynomial.C (mersenneExpDivX R) * mersenneBernoulliPolyGen R := by
              rw [map_mul, mul_assoc, ← mersenneBernoulliPolyGen_eq]
  have h1 : PowerSeries.map Polynomial.C (mersenneExpDivX R) =
      PowerSeries.mk fun k ↦
        Polynomial.C (algebraMap ℚ R (1 / (mersenne (k + 1) : ℚ))) *
          algebraMap ℚ (Polynomial R) (1 / (mersenneFactorial k : ℚ)) := by
    ext k : 1
    simp only [PowerSeries.coeff_map, coeff_mersenneExpDivX, PowerSeries.coeff_mk,
      algebraMap_rat_poly, ← map_mul]
    congr 2
    have hfac : (mersenneFactorial (k + 1) : ℚ) =
        (mersenneFactorial k : ℚ) * (mersenne (k + 1) : ℚ) := by
      exact_mod_cast mersenneFactorial_succ k
    rw [hfac]
    field_simp
  have hcoeff := congrArg (PowerSeries.coeff n) hps
  rw [coeff_mersenneExp, h1, mersenneBernoulliPolyGen_eq_mk_over R,
    coeff_mul_mersenne_egf] at hcoeff
  have hpoly := poly_eq_of_mul_inv_mersenneFactorial n hcoeff
  have heval := congrArg (Polynomial.eval x) hpoly
  simp only [Polynomial.eval_X_pow, eval_finset_sum_poly, Polynomial.eval_mul,
    Polynomial.eval_natCast, Polynomial.eval_C] at heval
  exact heval

/-- Eq. `(8)` (line 129): for every $n \ge 0$,
$\sum_{k=0}^n \binom{n}{k}_M \frac{1}{M_{k+1}} B_{n-k,M} = M_n! \delta_{n,0}$. -/
theorem sum_mersenneBinom_div_mersenne_mul_mersenneBernoulli {R : Type*} [CommRing R] [Algebra ℚ R]
    (n : ℕ) :
    (∑ k ∈ range (n + 1),
        (mersenneBinom n k : R) * algebraMap ℚ R (1 / (mersenne (k + 1) : ℚ)) *
          algebraMap ℚ R (mersenneBernoulli (n - k))) =
      if n = 0 then (mersenneFactorial n : R) else 0 := by
  have h := (monomial_eq_sum_mersenneBernoulliPoly (R := R) n 0).symm
  simp only [mersenneBernoulliPoly_eval_zero] at h
  cases n with
  | zero => simpa using h
  | succ n => simpa using h

/-- Theorem 2.2 (lines 133–142, first part): $M$-binomial addition theorem
$B_{n,M}(x +_M y) = \sum_{k=0}^n \binom{n}{k}_M B_{k,M}(x) y^{n-k}$. -/
theorem evalMBinom_mersenneBernoulliPoly {R : Type*} [CommRing R] [Algebra ℚ R]
    (n : ℕ) (x y : R) :
    evalMBinom (mersenneBernoulliPolyOver R n) x y =
      ∑ k ∈ range (n + 1),
        (mersenneBinom n k : R) * (mersenneBernoulliPolyOver R k).eval x * y ^ (n - k) := by
  have hps : mersenneBernoulliPolyGen R * mersenneExp (Polynomial.C y) =
      PowerSeries.map Polynomial.C (mersenneBernoulliSeries R) *
        (mersenneExp Polynomial.X * mersenneExp (Polynomial.C y)) := by
    rw [mersenneBernoulliPolyGen_eq, mul_assoc]
  have hcoeff := congrArg (PowerSeries.coeff n) hps
  have hlhs : PowerSeries.coeff n (mersenneBernoulliPolyGen R * mersenneExp (Polynomial.C y)) =
      (∑ k ∈ range (n + 1),
        (mersenneBinom n k : Polynomial R) * mersenneBernoulliPolyOver R k *
          Polynomial.C y ^ (n - k)) *
        algebraMap ℚ (Polynomial R) (1 / (mersenneFactorial n : ℚ)) := by
    have hB : mersenneExp (Polynomial.C y) =
        PowerSeries.mk fun k ↦
          Polynomial.C y ^ k *
            algebraMap ℚ (Polynomial R) (1 / (mersenneFactorial k : ℚ)) := mersenneExp_def _
    rw [mersenneBernoulliPolyGen_eq_mk_over R, hB, coeff_mul_mersenne_egf]
  have hrhs : PowerSeries.coeff n
      (PowerSeries.map Polynomial.C (mersenneBernoulliSeries R) *
        (mersenneExp Polynomial.X * mersenneExp (Polynomial.C y))) =
      (∑ k ∈ range (n + 1),
        (mersenneBinom n k : Polynomial R) * Polynomial.C (algebraMap ℚ R (mersenneBernoulli k)) *
          mBinomPow (n - k) Polynomial.X (Polynomial.C y)) *
        algebraMap ℚ (Polynomial R) (1 / (mersenneFactorial n : ℚ)) := by
    rw [map_C_mersenneBernoulliSeries, mersenneExp_mul_mersenneExp, coeff_mul_mersenne_egf]
  rw [hlhs, hrhs] at hcoeff
  have hpoly := poly_eq_of_mul_inv_mersenneFactorial n hcoeff
  have heval := congrArg (Polynomial.eval x) hpoly
  simp only [eval_finset_sum_poly, Polynomial.eval_mul, Polynomial.eval_natCast,
    Polynomial.eval_C, Polynomial.eval_pow] at heval
  rw [heval, mersenneBernoulliPolyOver_eq_sum]
  have hsum_eval : evalMBinom
      (∑ k ∈ range (n + 1),
        Polynomial.monomial (n - k)
          ((mersenneBinom n k : R) * algebraMap ℚ R (mersenneBernoulli k)))
      x y =
      ∑ k ∈ range (n + 1),
        (mersenneBinom n k : R) * algebraMap ℚ R (mersenneBernoulli k) * mBinomPow (n - k) x y := by
    induction range (n + 1) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [sum_insert ha, sum_insert ha, evalMBinom_add, evalMBinom_monomial, ih]
  rw [hsum_eval]
  refine sum_congr rfl fun k _ ↦ ?_
  have hmp : (mBinomPow (n - k) (Polynomial.X : Polynomial R) (Polynomial.C y)).eval x =
      mBinomPow (n - k) x y := by
    simp [mBinomPow_def, eval_finset_sum_poly]
  rw [hmp]

/-- Theorem 2.2 (lines 133–142, second part): $M$-binomial addition theorem
$E_{n,M}(x +_M y) = \sum_{k=0}^n \binom{n}{k}_M E_{k,M}(x) y^{n-k}$. -/
theorem evalMBinom_mersenneEulerPoly {R : Type*} [CommRing R] [Algebra ℚ R]
    (n : ℕ) (x y : R) :
    evalMBinom (mersenneEulerPolyOver R n) x y =
      ∑ k ∈ range (n + 1),
        (mersenneBinom n k : R) * (mersenneEulerPolyOver R k).eval x * y ^ (n - k) := by
  have hps : mersenneEulerPolyGen R * mersenneExp (Polynomial.C y) =
      PowerSeries.map Polynomial.C (mersenneEulerSeries R) *
        (mersenneExp Polynomial.X * mersenneExp (Polynomial.C y)) := by
    rw [mersenneEulerPolyGen_eq, mul_assoc]
  have hcoeff := congrArg (PowerSeries.coeff n) hps
  have hlhs : PowerSeries.coeff n (mersenneEulerPolyGen R * mersenneExp (Polynomial.C y)) =
      (∑ k ∈ range (n + 1),
        (mersenneBinom n k : Polynomial R) * mersenneEulerPolyOver R k *
          Polynomial.C y ^ (n - k)) *
        algebraMap ℚ (Polynomial R) (1 / (mersenneFactorial n : ℚ)) := by
    have hB : mersenneExp (Polynomial.C y) =
        PowerSeries.mk fun k ↦
          Polynomial.C y ^ k *
            algebraMap ℚ (Polynomial R) (1 / (mersenneFactorial k : ℚ)) := mersenneExp_def _
    rw [mersenneEulerPolyGen_eq_mk_over R, hB, coeff_mul_mersenne_egf]
  have hrhs : PowerSeries.coeff n
      (PowerSeries.map Polynomial.C (mersenneEulerSeries R) *
        (mersenneExp Polynomial.X * mersenneExp (Polynomial.C y))) =
      (∑ k ∈ range (n + 1),
        (mersenneBinom n k : Polynomial R) * Polynomial.C (algebraMap ℚ R (mersenneEuler k)) *
          mBinomPow (n - k) Polynomial.X (Polynomial.C y)) *
        algebraMap ℚ (Polynomial R) (1 / (mersenneFactorial n : ℚ)) := by
    rw [map_C_mersenneEulerSeries, mersenneExp_mul_mersenneExp, coeff_mul_mersenne_egf]
  rw [hlhs, hrhs] at hcoeff
  have hpoly := poly_eq_of_mul_inv_mersenneFactorial n hcoeff
  have heval := congrArg (Polynomial.eval x) hpoly
  simp only [eval_finset_sum_poly, Polynomial.eval_mul, Polynomial.eval_natCast,
    Polynomial.eval_C, Polynomial.eval_pow] at heval
  rw [heval, mersenneEulerPolyOver_eq_sum]
  have hsum_eval : evalMBinom
      (∑ k ∈ range (n + 1),
        Polynomial.monomial (n - k) ((mersenneBinom n k : R) * algebraMap ℚ R (mersenneEuler k)))
      x y =
      ∑ k ∈ range (n + 1),
        (mersenneBinom n k : R) * algebraMap ℚ R (mersenneEuler k) * mBinomPow (n - k) x y := by
    induction range (n + 1) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [sum_insert ha, sum_insert ha, evalMBinom_add, evalMBinom_monomial, ih]
  rw [hsum_eval]
  refine sum_congr rfl fun k _ ↦ ?_
  have hmp : (mBinomPow (n - k) (Polynomial.X : Polynomial R) (Polynomial.C y)).eval x =
      mBinomPow (n - k) x y := by
    simp [mBinomPow_def, eval_finset_sum_poly]
  rw [hmp]

/-- Theorem 2.3 (lines 153–162, first difference identity): for $n \ge 1$,
$B_{n,M}(x +_M 1) - B_{n,M}(x) = M_n x^{n-1}$. -/
theorem mersenneBernoulliPoly_shift_one {R : Type*} [CommRing R] [Algebra ℚ R]
    {n : ℕ} (hn : 1 ≤ n) (x : R) :
    evalMBinom (mersenneBernoulliPolyOver R n) x 1 - (mersenneBernoulliPolyOver R n).eval x =
      (mersenne n : R) * x ^ (n - 1) := by
  have hps : mersenneBernoulliPolyGen R * mersenneExp 1 - mersenneBernoulliPolyGen R =
      PowerSeries.X * mersenneExp (Polynomial.X : Polynomial R) := by
    calc
      mersenneBernoulliPolyGen R * mersenneExp 1 - mersenneBernoulliPolyGen R
          = mersenneBernoulliPolyGen R * (mersenneExp 1 - 1) := by ring
      _ = (PowerSeries.map Polynomial.C (mersenneBernoulliSeries R) *
            mersenneExp Polynomial.X) * (mersenneExp 1 - 1) := by
            rw [mersenneBernoulliPolyGen_eq]
      _ = PowerSeries.map Polynomial.C (mersenneBernoulliSeries R) *
            (PowerSeries.map Polynomial.C (mersenneExp 1 - 1) * mersenneExp Polynomial.X) := by
            rw [map_sub, map_C_mersenneExp_one, map_one]; ring
      _ = PowerSeries.map Polynomial.C (mersenneBernoulliSeries R * (mersenneExp 1 - 1)) *
            mersenneExp Polynomial.X := by rw [map_mul]; ring
      _ = PowerSeries.X * mersenneExp Polynomial.X := by
            rw [mersenneBernoulliSeries_mul_exp_sub_one, PowerSeries.map_X]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hcoeff := congrArg (PowerSeries.coeff (m + 1)) hps
  have hlhs : PowerSeries.coeff (m + 1)
      (mersenneBernoulliPolyGen R * mersenneExp 1 - mersenneBernoulliPolyGen R) =
      (∑ k ∈ range (m + 2),
          (mersenneBinom (m + 1) k : Polynomial R) * mersenneBernoulliPolyOver R k -
        mersenneBernoulliPolyOver R (m + 1)) *
        algebraMap ℚ (Polynomial R) (1 / (mersenneFactorial (m + 1) : ℚ)) := by
    rw [map_sub, sub_mul]
    congr 1
    · have hB : (mersenneExp (1 : Polynomial R)) =
          PowerSeries.mk fun k ↦
            (1 : Polynomial R) *
              algebraMap ℚ (Polynomial R) (1 / (mersenneFactorial k : ℚ)) := by
        ext k : 1
        rw [coeff_mersenneExp, one_pow, one_mul, PowerSeries.coeff_mk, one_mul]
      rw [mersenneBernoulliPolyGen_eq_mk_over R, hB, coeff_mul_mersenne_egf]
      simp only [mul_one]
    · rw [mersenneBernoulliPolyGen, PowerSeries.coeff_mk, algebraMap_rat_poly]
  have hrhs : PowerSeries.coeff (m + 1)
      (PowerSeries.X * mersenneExp (Polynomial.X : Polynomial R)) =
      ((mersenne (m + 1) : Polynomial R) * Polynomial.X ^ m) *
        algebraMap ℚ (Polynomial R) (1 / (mersenneFactorial (m + 1) : ℚ)) := by
    rw [PowerSeries.coeff_succ_X_mul, coeff_mersenneExp, algebraMap_rat_poly]
    have hfac : (mersenneFactorial (m + 1) : ℚ) =
        (mersenneFactorial m : ℚ) * (mersenne (m + 1) : ℚ) := by
      exact_mod_cast mersenneFactorial_succ m
    have hq : (1 / (mersenneFactorial m : ℚ)) =
        (mersenne (m + 1) : ℚ) * (1 / (mersenneFactorial (m + 1) : ℚ)) := by
      rw [hfac]
      have hm0 : (mersenneFactorial m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (mersenneFactorial_ne_zero m)
      have hs0 : (mersenne (m + 1) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (mersenne_pos.mpr (Nat.succ_pos m)).ne'
      field_simp
    rw [hq, map_mul, map_natCast, Polynomial.C_mul, Polynomial.C_eq_natCast, algebraMap_rat_poly]
    ring
  rw [hlhs, hrhs] at hcoeff
  have hpoly := poly_eq_of_mul_inv_mersenneFactorial (m + 1) hcoeff
  have heval := congrArg (Polynomial.eval x) hpoly
  simp only [Polynomial.eval_sub, eval_finset_sum_poly, Polynomial.eval_mul,
    Polynomial.eval_natCast, Polynomial.eval_X_pow] at heval
  rw [evalMBinom_mersenneBernoulliPoly]
  simpa [Nat.add_sub_cancel] using heval

/-- Theorem 2.3 (lines 153–162, second identity): for every $n \ge 0$,
$E_{n,M}(x +_M 1) + E_{n,M}(x) = 2 x^n$. -/
theorem mersenneEulerPoly_shift_one {R : Type*} [CommRing R] [Algebra ℚ R]
    (n : ℕ) (x : R) :
    evalMBinom (mersenneEulerPolyOver R n) x 1 + (mersenneEulerPolyOver R n).eval x =
      2 * x ^ n := by
  have hps : mersenneEulerPolyGen R * mersenneExp 1 + mersenneEulerPolyGen R =
      2 * mersenneExp (Polynomial.X : Polynomial R) := by
    calc
      mersenneEulerPolyGen R * mersenneExp 1 + mersenneEulerPolyGen R
          = mersenneEulerPolyGen R * (mersenneExp 1 + 1) := by ring
      _ = (PowerSeries.map Polynomial.C (mersenneEulerSeries R) *
            mersenneExp Polynomial.X) * (mersenneExp 1 + 1) := by
            rw [mersenneEulerPolyGen_eq]
      _ = PowerSeries.map Polynomial.C (mersenneEulerSeries R * (mersenneExp 1 + 1)) *
            mersenneExp Polynomial.X := by
            rw [map_mul, map_add, map_C_mersenneExp_one, map_one]; ring
      _ = 2 * mersenneExp Polynomial.X := by
            rw [mersenneEulerSeries_mul_exp_add_one, map_ofNat]
  have hcoeff := congrArg (PowerSeries.coeff n) hps
  have hlhs : PowerSeries.coeff n
      (mersenneEulerPolyGen R * mersenneExp 1 + mersenneEulerPolyGen R) =
      (∑ k ∈ range (n + 1), (mersenneBinom n k : Polynomial R) * mersenneEulerPolyOver R k +
        mersenneEulerPolyOver R n) *
        algebraMap ℚ (Polynomial R) (1 / (mersenneFactorial n : ℚ)) := by
    rw [map_add, add_mul]
    congr 1
    · have hB : (mersenneExp (1 : Polynomial R)) =
          PowerSeries.mk fun k ↦
            (1 : Polynomial R) *
              algebraMap ℚ (Polynomial R) (1 / (mersenneFactorial k : ℚ)) := by
        ext k : 1
        rw [coeff_mersenneExp, one_pow, one_mul, PowerSeries.coeff_mk, one_mul]
      rw [mersenneEulerPolyGen_eq_mk_over R, hB, coeff_mul_mersenne_egf]
      simp only [mul_one]
    · rw [mersenneEulerPolyGen, PowerSeries.coeff_mk, algebraMap_rat_poly]
  have hrhs : PowerSeries.coeff n (2 * mersenneExp (Polynomial.X : Polynomial R)) =
      (2 * Polynomial.X ^ n) *
        algebraMap ℚ (Polynomial R) (1 / (mersenneFactorial n : ℚ)) := by
    rw [two_mul, map_add, coeff_mersenneExp, ← two_mul]
    ring
  rw [hlhs, hrhs] at hcoeff
  have hpoly := poly_eq_of_mul_inv_mersenneFactorial n hcoeff
  have heval := congrArg (Polynomial.eval x) hpoly
  simp only [Polynomial.eval_add, eval_finset_sum_poly, Polynomial.eval_mul,
    Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_X_pow] at heval
  rw [evalMBinom_mersenneEulerPoly]
  simp only [one_pow, mul_one]
  exact heval

/-- Eq. `(9)` (line 181): $B_{n,M}(1) = B_{n,M}$ for all $n \ge 2$. -/
theorem mersenneBernoulliPoly_eval_one {R : Type*} [CommRing R] [Algebra ℚ R]
    {n : ℕ} (hn : 2 ≤ n) :
    (mersenneBernoulliPolyOver R n).eval 1 = algebraMap ℚ R (mersenneBernoulli n) := by
  have h := mersenneBernoulliPoly_shift_one (R := R) (by omega : 1 ≤ n) 0
  have hn1 : n - 1 ≠ 0 := by omega
  simp only [evalMBinom_zero_left, mersenneBernoulliPoly_eval_zero, zero_pow hn1, mul_zero] at h
  exact sub_eq_zero.mp h

/-- Eq. `(10)` (line 185): $E_{n,M}(1) = -E_{n,M}$ for all $n \ge 1$. -/
theorem mersenneEulerPoly_eval_one {R : Type*} [CommRing R] [Algebra ℚ R]
    {n : ℕ} (hn : 1 ≤ n) :
    (mersenneEulerPolyOver R n).eval 1 = -algebraMap ℚ R (mersenneEuler n) := by
  have h := mersenneEulerPoly_shift_one (R := R) n 0
  have hn0 : n ≠ 0 := by omega
  simp only [evalMBinom_zero_left, mersenneEulerPoly_eval_zero, zero_pow hn0, mul_zero] at h
  exact eq_neg_of_add_eq_zero_left h

/-- Counterexample to the $n = 0$ case of Eq. `(10)` (line 186): $E_{0,M}(1) = 1 \ne -1 =
-E_{0,M}$. -/
theorem mersenneEulerPoly_zero_eval_one_ne_neg :
    (mersenneEulerPoly 0).eval 1 ≠ -mersenneEuler 0 := by
  have h0 : mersenneEuler 0 = 1 := by
    rw [mersenneEuler_def]
    simp [mersenneEulerSeries_def]
  rw [mersenneEulerPoly_def, sum_range_one]
  simp [h0]
  norm_num

/-- Corollary 2.4 (first part, line 191): for $n \ge 1$,
$B_{n,M}(x) = x^n - \frac{1}{M_{n+1}} \sum_{k=0}^{n-1} \binom{n+1}{k}_M B_{k,M}(x)$. -/
theorem mersenneBernoulliPoly_eq_sub_sum {R : Type*} [CommRing R] [Algebra ℚ R]
    {n : ℕ} (hn : 1 ≤ n) (x : R) :
    (mersenneBernoulliPolyOver R n).eval x =
      x ^ n - algebraMap ℚ R (1 / (mersenne (n + 1) : ℚ)) *
        ∑ k ∈ range n, (mersenneBinom (n + 1) k : R) * (mersenneBernoulliPolyOver R k).eval x := by
  have h := mersenneBernoulliPoly_shift_one (R := R) (by omega : 1 ≤ n + 1) x
  have hbn : mersenneBinom (n + 1) n = mersenne (n + 1) := by
    rw [← mersenneBinom_sub_self (Nat.le_succ n), (by omega : n.succ - n = 1),
      mersenneBinom_one_right]
  rw [evalMBinom_mersenneBernoulliPoly, sum_range_succ, sum_range_succ] at h
  simp only [mersenneBinom_self, Nat.cast_one, one_mul, mul_one, hbn, one_pow,
    Nat.add_sub_cancel] at h
  have hmul : (mersenne (n + 1) : R) * (mersenneBernoulliPolyOver R n).eval x =
      (mersenne (n + 1) : R) * x ^ n -
        ∑ k ∈ range n, (mersenneBinom (n + 1) k : R) * (mersenneBernoulliPolyOver R k).eval x := by
    linear_combination h
  have hdiv : algebraMap ℚ R (1 / (mersenne (n + 1) : ℚ)) * (mersenne (n + 1) : R) = 1 := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul]
    have hq : (1 / (mersenne (n + 1) : ℚ)) * (mersenne (n + 1) : ℚ) = 1 := by
      have : (mersenne (n + 1) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (mersenne_pos.mpr (Nat.succ_pos n)).ne'
      field_simp
    rw [hq, map_one]
  calc
    (mersenneBernoulliPolyOver R n).eval x
        = (algebraMap ℚ R (1 / (mersenne (n + 1) : ℚ)) * (mersenne (n + 1) : R)) *
            (mersenneBernoulliPolyOver R n).eval x := by rw [hdiv, one_mul]
    _ = algebraMap ℚ R (1 / (mersenne (n + 1) : ℚ)) *
          ((mersenne (n + 1) : R) * (mersenneBernoulliPolyOver R n).eval x) := by ring
    _ = (algebraMap ℚ R (1 / (mersenne (n + 1) : ℚ)) * (mersenne (n + 1) : R)) * x ^ n -
          algebraMap ℚ R (1 / (mersenne (n + 1) : ℚ)) *
            ∑ k ∈ range n,
              (mersenneBinom (n + 1) k : R) * (mersenneBernoulliPolyOver R k).eval x := by
          rw [hmul]; ring
    _ = x ^ n - algebraMap ℚ R (1 / (mersenne (n + 1) : ℚ)) *
          ∑ k ∈ range n,
            (mersenneBinom (n + 1) k : R) * (mersenneBernoulliPolyOver R k).eval x := by
          rw [hdiv, one_mul]

/-- Corollary 2.4 (second part, line 195): for $n \ge 1$,
$E_{n,M}(x) = x^n - \frac{1}{2} \sum_{k=0}^{n-1} \binom{n}{k}_M E_{k,M}(x)$. -/
theorem mersenneEulerPoly_eq_sub_sum {R : Type*} [CommRing R] [Algebra ℚ R]
    {n : ℕ} (hn : 1 ≤ n) (x : R) :
    (mersenneEulerPolyOver R n).eval x =
      x ^ n - algebraMap ℚ R (1 / 2) *
        ∑ k ∈ range n, (mersenneBinom n k : R) * (mersenneEulerPolyOver R k).eval x := by
  have _ := hn
  have h := mersenneEulerPoly_shift_one (R := R) n x
  rw [evalMBinom_mersenneEulerPoly, sum_range_succ] at h
  simp only [mersenneBinom_self, Nat.cast_one, one_mul, mul_one, one_pow] at h
  have htwo : (2 : R) * (mersenneEulerPolyOver R n).eval x =
      (2 : R) * x ^ n -
        ∑ k ∈ range n, (mersenneBinom n k : R) * (mersenneEulerPolyOver R k).eval x := by
    linear_combination h
  have hhalf : algebraMap ℚ R (1 / 2) * (2 : R) = 1 := by
    rw [← map_ofNat (algebraMap ℚ R), ← map_mul]
    norm_num
  calc
    (mersenneEulerPolyOver R n).eval x
        = (algebraMap ℚ R (1 / 2) * 2) * (mersenneEulerPolyOver R n).eval x := by
            rw [hhalf, one_mul]
    _ = algebraMap ℚ R (1 / 2) * ((2 : R) * (mersenneEulerPolyOver R n).eval x) := by ring
    _ = (algebraMap ℚ R (1 / 2) * 2) * x ^ n -
          algebraMap ℚ R (1 / 2) *
            ∑ k ∈ range n, (mersenneBinom n k : R) * (mersenneEulerPolyOver R k).eval x := by
          rw [htwo]; ring
    _ = x ^ n - algebraMap ℚ R (1 / 2) *
          ∑ k ∈ range n, (mersenneBinom n k : R) * (mersenneEulerPolyOver R k).eval x := by
          rw [hhalf, one_mul]

/-- Eq. `(11)` (line 217): recursion
$B_{n,M} = -\frac{1}{M_{n+1}} \sum_{k=0}^{n-1} \binom{n+1}{k}_M B_{k,M}$ for $n \ge 1$. -/
theorem mersenneBernoulli_eq_neg_div_sum {n : ℕ} (hn : 1 ≤ n) :
    mersenneBernoulli n =
      -(1 / (mersenne (n + 1) : ℚ)) *
        ∑ k ∈ range n, (mersenneBinom (n + 1) k : ℚ) * mersenneBernoulli k := by
  have h := mersenneBernoulliPoly_eq_sub_sum (R := ℚ) hn 0
  have hn0 : n ≠ 0 := by omega
  simp only [mersenneBernoulliPoly_eval_zero, zero_pow hn0, zero_sub,
    Algebra.algebraMap_self, RingHom.id_apply] at h
  linarith

/-- Eq. `(12)` (line 221): recursion
$E_{n,M} = -\frac{1}{2} \sum_{k=0}^{n-1} \binom{n}{k}_M E_{k,M}$ for $n \ge 1$. -/
theorem mersenneEuler_eq_neg_half_sum {n : ℕ} (hn : 1 ≤ n) :
    mersenneEuler n = -(1 / 2 : ℚ) * ∑ k ∈ range n, (mersenneBinom n k : ℚ) * mersenneEuler k := by
  have h := mersenneEulerPoly_eq_sub_sum (R := ℚ) hn 0
  have hn0 : n ≠ 0 := by omega
  simp only [mersenneEulerPoly_eval_zero, zero_pow hn0, zero_sub,
    Algebra.algebraMap_self, RingHom.id_apply] at h
  linarith

/-- Eq. `(13)` (line 225): $B_{n,M} = \sum_{k=0}^n \binom{n}{k}_M B_{k,M}$ for $n \ge 2$. -/
theorem mersenneBernoulli_eq_sum {n : ℕ} (hn : 2 ≤ n) :
    mersenneBernoulli n = ∑ k ∈ range (n + 1), (mersenneBinom n k : ℚ) * mersenneBernoulli k := by
  have h := mersenneBernoulliPoly_eval_one (R := ℚ) hn
  rw [mersenneBernoulliPoly_eval] at h
  simpa using h.symm

/-- Eq. `(14)` (line 229):
$E_{n,M} = -\sum_{k=0}^n \binom{n}{k}_M E_{k,M}$ for $n \ge 1$. -/
theorem mersenneEuler_eq_neg_sum {n : ℕ} (hn : 1 ≤ n) :
    mersenneEuler n = -∑ k ∈ range (n + 1), (mersenneBinom n k : ℚ) * mersenneEuler k := by
  have h := mersenneEulerPoly_eval_one (R := ℚ) hn
  rw [mersenneEulerPoly_eval] at h
  simpa [eq_neg_iff_add_eq_zero, add_comm] using h

/-- Eq. `(15)` (line 233): $\sum_{k=0}^n \binom{n}{k}_M E_{k,M} + E_{n,M} = 2 \delta_{n,0}$
for all $n \ge 0$. -/
theorem sum_mersenneBinom_mersenneEuler (n : ℕ) :
    (∑ k ∈ range (n + 1), (mersenneBinom n k : ℚ) * mersenneEuler k) + mersenneEuler n =
      if n = 0 then 2 else 0 := by
  have h := mersenneEulerPoly_shift_one (R := ℚ) n 0
  simp only [evalMBinom_zero_left, mersenneEulerPoly_eval_zero, Algebra.algebraMap_self,
    RingHom.id_apply] at h
  rw [mersenneEulerPoly_eval] at h
  cases n with
  | zero => simpa using h
  | succ n => simpa using h

/-! ### Explicit low-degree values and monicity (lines 255–268) -/

/-- Each Mersenne-Bernoulli polynomial $B_{n,M}(X)$ is monic (line 255). -/
theorem mersenneBernoulliPoly_monic (n : ℕ) : (mersenneBernoulliPoly n).Monic := by
  rw [mersenneBernoulliPoly_def, sum_range_succ']
  have hB0 : mersenneBernoulli 0 = 1 := by
    rw [mersenneBernoulli_def]
    simp [mersenneBernoulliSeries_def]
  simp only [Nat.sub_zero, mersenneBinom_zero_right, Nat.cast_one, one_mul, hB0,
    Polynomial.monomial_one_right_eq_X_pow, add_comm]
  refine Polynomial.monic_X_pow_add ?_
  refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun k hk ↦ ?_
  have hkn : k < n := mem_range.mp hk
  exact lt_of_le_of_lt (Polynomial.degree_monomial_le _ _) (Nat.cast_lt.mpr (by omega))

/-- Each Mersenne-Bernoulli polynomial $B_{n,M}(X)$ has degree $n$ (line 255). -/
theorem mersenneBernoulliPoly_natDegree (n : ℕ) : (mersenneBernoulliPoly n).natDegree = n := by
  rw [mersenneBernoulliPoly_def, sum_range_succ']
  have hB0 : mersenneBernoulli 0 = 1 := by
    rw [mersenneBernoulli_def]
    simp [mersenneBernoulliSeries_def]
  simp only [Nat.sub_zero, mersenneBinom_zero_right, Nat.cast_one, one_mul, hB0,
    Polynomial.monomial_one_right_eq_X_pow]
  have hlt :
      (∑ k ∈ range n,
        Polynomial.monomial (n - (k + 1))
          ((mersenneBinom n (k + 1) : ℚ) * mersenneBernoulli (k + 1))).degree <
        (Polynomial.X ^ n : Polynomial ℚ).degree := by
    rw [Polynomial.degree_X_pow]
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun k hk ↦ ?_
    have hkn : k < n := mem_range.mp hk
    exact lt_of_le_of_lt (Polynomial.degree_monomial_le _ _) (Nat.cast_lt.mpr (by omega))
  exact Polynomial.natDegree_eq_of_degree_eq_some
    (by rw [Polynomial.degree_add_eq_right_of_degree_lt hlt, Polynomial.degree_X_pow])

/-- Over any commutative $\mathbb{Q}$-algebra `R`, $B_{n,M}(X)$ is monic. -/
theorem mersenneBernoulliPolyOver_monic {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) :
    (mersenneBernoulliPolyOver R n).Monic :=
  (mersenneBernoulliPoly_monic n).map (algebraMap ℚ R)

/-- Over any nontrivial commutative $\mathbb{Q}$-algebra `R`, $B_{n,M}(X)$ has degree $n$. -/
theorem mersenneBernoulliPolyOver_natDegree {R : Type*} [CommRing R] [Algebra ℚ R]
    [Nontrivial R] (n : ℕ) : (mersenneBernoulliPolyOver R n).natDegree = n := by
  rw [mersenneBernoulliPolyOver, (mersenneBernoulliPoly_monic n).natDegree_map,
    mersenneBernoulliPoly_natDegree]

/-- Each Mersenne-Euler polynomial $E_{n,M}(X)$ is monic (line 255). -/
theorem mersenneEulerPoly_monic (n : ℕ) : (mersenneEulerPoly n).Monic := by
  rw [mersenneEulerPoly_def, sum_range_succ']
  have hE0 : mersenneEuler 0 = 1 := by
    rw [mersenneEuler_def]
    simp [mersenneEulerSeries_def]
  simp only [Nat.sub_zero, mersenneBinom_zero_right, Nat.cast_one, one_mul, hE0,
    Polynomial.monomial_one_right_eq_X_pow, add_comm]
  refine Polynomial.monic_X_pow_add ?_
  refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun k hk ↦ ?_
  have hkn : k < n := mem_range.mp hk
  exact lt_of_le_of_lt (Polynomial.degree_monomial_le _ _) (Nat.cast_lt.mpr (by omega))

/-- Each Mersenne-Euler polynomial $E_{n,M}(X)$ has degree $n$ (line 255). -/
theorem mersenneEulerPoly_natDegree (n : ℕ) : (mersenneEulerPoly n).natDegree = n := by
  rw [mersenneEulerPoly_def, sum_range_succ']
  have hE0 : mersenneEuler 0 = 1 := by
    rw [mersenneEuler_def]
    simp [mersenneEulerSeries_def]
  simp only [Nat.sub_zero, mersenneBinom_zero_right, Nat.cast_one, one_mul, hE0,
    Polynomial.monomial_one_right_eq_X_pow]
  have hlt :
      (∑ k ∈ range n,
        Polynomial.monomial (n - (k + 1))
          ((mersenneBinom n (k + 1) : ℚ) * mersenneEuler (k + 1))).degree <
        (Polynomial.X ^ n : Polynomial ℚ).degree := by
    rw [Polynomial.degree_X_pow]
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun k hk ↦ ?_
    have hkn : k < n := mem_range.mp hk
    exact lt_of_le_of_lt (Polynomial.degree_monomial_le _ _) (Nat.cast_lt.mpr (by omega))
  exact Polynomial.natDegree_eq_of_degree_eq_some
    (by rw [Polynomial.degree_add_eq_right_of_degree_lt hlt, Polynomial.degree_X_pow])

/-- Over any commutative $\mathbb{Q}$-algebra `R`, $E_{n,M}(X)$ is monic. -/
theorem mersenneEulerPolyOver_monic {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) :
    (mersenneEulerPolyOver R n).Monic :=
  (mersenneEulerPoly_monic n).map (algebraMap ℚ R)

/-- Over any nontrivial commutative $\mathbb{Q}$-algebra `R`, $E_{n,M}(X)$ has degree $n$. -/
theorem mersenneEulerPolyOver_natDegree {R : Type*} [CommRing R] [Algebra ℚ R]
    [Nontrivial R] (n : ℕ) : (mersenneEulerPolyOver R n).natDegree = n := by
  rw [mersenneEulerPolyOver, (mersenneEulerPoly_monic n).natDegree_map,
    mersenneEulerPoly_natDegree]

@[simp, grind =]
theorem mersenneBernoulli_zero : mersenneBernoulli 0 = 1 := by
  rw [mersenneBernoulli_def]; simp [mersenneBernoulliSeries_def]

@[simp, grind =]
theorem mersenneBernoulli_one : mersenneBernoulli 1 = -1 / 3 := by
  rw [mersenneBernoulli_eq_neg_div_sum le_rfl, sum_range_one, mersenneBinom_zero_right]
  norm_num [mersenne]

@[simp, grind =]
theorem mersenneBernoulli_two : mersenneBernoulli 2 = 4 / 21 := by
  rw [mersenneBernoulli_eq_neg_div_sum (by decide : 1 ≤ 2), sum_range_succ, sum_range_one,
    mersenneBinom_zero_right, mersenneBinom_one_right]
  norm_num [mersenne]

@[simp, grind =]
theorem mersenneBernoulli_three : mersenneBernoulli 3 = -8 / 45 := by
  have hb42 : mersenneBinom 4 2 = 35 := by
    rw [mersenneBinom_succ_succ 3 1, mersenneBinom_succ_succ 2 1, mersenneBinom_self 2,
      mersenneBinom_one_right 2, mersenneBinom_one_right 3]
    norm_num [mersenne]
  rw [mersenneBernoulli_eq_neg_div_sum (by decide : 1 ≤ 3), sum_range_succ, sum_range_succ,
    sum_range_one, mersenneBinom_zero_right, mersenneBinom_one_right, hb42]
  norm_num [mersenne]

@[simp, grind =]
theorem mersenneEuler_zero : mersenneEuler 0 = 1 := by
  rw [mersenneEuler_def]; simp [mersenneEulerSeries_def]

@[simp, grind =]
theorem mersenneEuler_one : mersenneEuler 1 = -1 / 2 := by
  rw [mersenneEuler_eq_neg_half_sum le_rfl, sum_range_one, mersenneBinom_zero_right]
  norm_num

@[simp, grind =]
theorem mersenneEuler_two : mersenneEuler 2 = 1 / 4 := by
  rw [mersenneEuler_eq_neg_half_sum (by decide : 1 ≤ 2), sum_range_succ, sum_range_one,
    mersenneBinom_zero_right, mersenneBinom_one_right]
  norm_num [mersenne]

@[simp, grind =]
theorem mersenneEuler_three : mersenneEuler 3 = 3 / 8 := by
  have hb32 : mersenneBinom 3 2 = 7 := by
    rw [← mersenneBinom_sub_self (by decide : 2 ≤ 3), mersenneBinom_one_right]
    norm_num [mersenne]
  rw [mersenneEuler_eq_neg_half_sum (by decide : 1 ≤ 3), sum_range_succ, sum_range_succ,
    sum_range_one, mersenneBinom_zero_right, mersenneBinom_one_right, hb32]
  norm_num [mersenne]

/-! ### Mixed identities between $B_{n,M}(x)$ and $E_{n,M}(x)$ (Theorems 2.6, 2.7, Corollary 2.8) -/

/-- Theorem 2.6 (lines 270–275): for $n \ge 1$,
$E_{n-1,M}(x) = \frac{-2}{M_n} \sum_{k=1}^n \binom{n}{k}_M E_{k,M} B_{n-k,M}(x)$. -/
theorem mersenneEulerPoly_pred_eq_sum {R : Type*} [CommRing R] [Algebra ℚ R]
    {n : ℕ} (hn : 1 ≤ n) (x : R) :
    (mersenneEulerPolyOver R (n - 1)).eval x =
      algebraMap ℚ R (-2 / (mersenne n : ℚ)) *
        ∑ k ∈ Icc 1 n,
          (mersenneBinom n k : R) * algebraMap ℚ R (mersenneEuler k) *
            (mersenneBernoulliPolyOver R (n - k)).eval x := by
  have hps : PowerSeries.X * mersenneEulerPolyGen R =
      2 * (mersenneBernoulliPolyGen R -
        PowerSeries.map Polynomial.C (mersenneEulerSeries R) * mersenneBernoulliPolyGen R) := by
    have hid : (mersenneExp (1 : R) - 1) * mersenneEulerSeries R =
        2 * (1 - mersenneEulerSeries R) := by
      have hsum : mersenneEulerSeries R * (mersenneExp (1 : R) + 1) = 2 :=
        mersenneEulerSeries_mul_exp_add_one R
      calc
        (mersenneExp (1 : R) - 1) * mersenneEulerSeries R
            = mersenneEulerSeries R * (mersenneExp 1 + 1) - 2 * mersenneEulerSeries R := by ring
        _ = 2 - 2 * mersenneEulerSeries R := by rw [hsum]
        _ = 2 * (1 - mersenneEulerSeries R) := by ring
    have hX : (PowerSeries.X : (Polynomial R)⟦X⟧) =
        PowerSeries.map Polynomial.C (mersenneBernoulliSeries R) * (mersenneExp 1 - 1) := by
      have h0 := congrArg (PowerSeries.map (Polynomial.C : R →+* Polynomial R))
        (mersenneBernoulliSeries_mul_exp_sub_one R)
      rw [map_mul, PowerSeries.map_X, map_sub, map_C_mersenneExp_one, map_one] at h0
      exact h0.symm
    calc
      PowerSeries.X * mersenneEulerPolyGen R
          = (PowerSeries.map Polynomial.C (mersenneBernoulliSeries R) * (mersenneExp 1 - 1)) *
              mersenneEulerPolyGen R := by rw [hX]
      _ = PowerSeries.map Polynomial.C
            ((mersenneExp (1 : R) - 1) * mersenneEulerSeries R) *
            mersenneBernoulliPolyGen R := by
            rw [mersenneEulerPolyGen_eq, mersenneBernoulliPolyGen_eq, map_mul, map_sub,
              map_C_mersenneExp_one, map_one]
            ring
      _ = 2 * (mersenneBernoulliPolyGen R -
            PowerSeries.map Polynomial.C (mersenneEulerSeries R) * mersenneBernoulliPolyGen R) := by
            rw [hid, map_mul, map_sub, map_ofNat, map_one]
            ring
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hcoeff := congrArg (PowerSeries.coeff (m + 1)) hps
  have hlhs : PowerSeries.coeff (m + 1) (PowerSeries.X * mersenneEulerPolyGen R) =
      ((mersenne (m + 1) : Polynomial R) * mersenneEulerPolyOver R m) *
        algebraMap ℚ (Polynomial R) (1 / (mersenneFactorial (m + 1) : ℚ)) := by
    rw [PowerSeries.coeff_succ_X_mul, mersenneEulerPolyGen, PowerSeries.coeff_mk,
      algebraMap_rat_poly]
    have hfac : (mersenneFactorial (m + 1) : ℚ) =
        (mersenneFactorial m : ℚ) * (mersenne (m + 1) : ℚ) := by
      exact_mod_cast mersenneFactorial_succ m
    have hq : (1 / (mersenneFactorial m : ℚ)) =
        (mersenne (m + 1) : ℚ) * (1 / (mersenneFactorial (m + 1) : ℚ)) := by
      rw [hfac]
      have hm0 : (mersenneFactorial m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (mersenneFactorial_ne_zero m)
      have hs0 : (mersenne (m + 1) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (mersenne_pos.mpr (Nat.succ_pos m)).ne'
      field_simp
    rw [hq, map_mul, map_natCast, Polynomial.C_mul, Polynomial.C_eq_natCast]
    ring
  have hrhs : PowerSeries.coeff (m + 1)
      (2 * (mersenneBernoulliPolyGen R -
        PowerSeries.map Polynomial.C (mersenneEulerSeries R) * mersenneBernoulliPolyGen R)) =
      (-2 * ∑ k ∈ Icc 1 (m + 1),
        (mersenneBinom (m + 1) k : Polynomial R) *
          Polynomial.C (algebraMap ℚ R (mersenneEuler k)) *
          mersenneBernoulliPolyOver R (m + 1 - k)) *
        algebraMap ℚ (Polynomial R) (1 / (mersenneFactorial (m + 1) : ℚ)) := by
    have hB0 : PowerSeries.coeff (m + 1) (mersenneBernoulliPolyGen R) =
        mersenneBernoulliPolyOver R (m + 1) *
          algebraMap ℚ (Polynomial R) (1 / (mersenneFactorial (m + 1) : ℚ)) := by
      rw [mersenneBernoulliPolyGen, PowerSeries.coeff_mk, algebraMap_rat_poly]
    have hsum_icc : (∑ x ∈ range (m + 1),
        (mersenneBinom (m + 1) (x + 1) : Polynomial R) *
          Polynomial.C (algebraMap ℚ R (mersenneEuler (x + 1))) *
          mersenneBernoulliPolyOver R (m + 1 - (x + 1))) =
        ∑ k ∈ Icc 1 (m + 1),
          (mersenneBinom (m + 1) k : Polynomial R) *
            Polynomial.C (algebraMap ℚ R (mersenneEuler k)) *
            mersenneBernoulliPolyOver R (m + 1 - k) := by
      rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
      simp only [Nat.add_comm 1, Order.succ_eq_add_one, Nat.add_sub_cancel]
    rw [two_mul, map_add, map_sub, hB0, map_C_mersenneEulerSeries,
      mersenneBernoulliPolyGen_eq_mk_over R, coeff_mul_mersenne_egf, sum_range_succ']
    have hE0 : mersenneEuler 0 = 1 := mersenneEuler_zero
    rw [mersenneBinom_zero_right, Nat.cast_one, one_mul, hE0, map_one, Polynomial.C_1,
      one_mul, Nat.sub_zero, hsum_icc]
    ring
  rw [hlhs, hrhs] at hcoeff
  have hpoly := poly_eq_of_mul_inv_mersenneFactorial (m + 1) hcoeff
  have heval := congrArg (Polynomial.eval x) hpoly
  simp only [Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_neg,
    Polynomial.eval_ofNat, eval_finset_sum_poly, Polynomial.eval_C] at heval
  have hdiv : algebraMap ℚ R (-2 / (mersenne (m + 1) : ℚ)) * (mersenne (m + 1) : R) = -2 := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul]
    have hq : (-2 / (mersenne (m + 1) : ℚ)) * (mersenne (m + 1) : ℚ) = -2 := by
      have : (mersenne (m + 1) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (mersenne_pos.mpr (Nat.succ_pos m)).ne'
      field_simp
    rw [hq, map_neg, map_ofNat]
  have hhalf : (-2 : R) * (-algebraMap ℚ R (1 / 2)) = 1 := by
    have h2 : (2 : R) * algebraMap ℚ R (1 / 2) = 1 := by
      rw [← map_ofNat (algebraMap ℚ R), ← map_mul]; norm_num
    linear_combination h2
  calc
    (mersenneEulerPolyOver R m).eval x
        = (algebraMap ℚ R (-2 / (mersenne (m + 1) : ℚ)) * (mersenne (m + 1) : R)) *
            (mersenneEulerPolyOver R m).eval x * (-algebraMap ℚ R (1 / 2)) := by
            rw [hdiv]
            calc
              (mersenneEulerPolyOver R m).eval x
                  = (-2 * (-algebraMap ℚ R (1 / 2))) * (mersenneEulerPolyOver R m).eval x := by
                      rw [hhalf, one_mul]
              _ = -2 * (mersenneEulerPolyOver R m).eval x * (-algebraMap ℚ R (1 / 2)) := by ring
    _ = algebraMap ℚ R (-2 / (mersenne (m + 1) : ℚ)) *
          ((mersenne (m + 1) : R) * (mersenneEulerPolyOver R m).eval x) *
          (-algebraMap ℚ R (1 / 2)) := by ring
    _ = algebraMap ℚ R (-2 / (mersenne (m + 1) : ℚ)) *
          (-2 * ∑ k ∈ Icc 1 (m + 1),
            (mersenneBinom (m + 1) k : R) * algebraMap ℚ R (mersenneEuler k) *
              (mersenneBernoulliPolyOver R (m + 1 - k)).eval x) *
          (-algebraMap ℚ R (1 / 2)) := by
          rw [heval]
    _ = (-2 * (-algebraMap ℚ R (1 / 2))) * (algebraMap ℚ R (-2 / (mersenne (m + 1) : ℚ)) *
          ∑ k ∈ Icc 1 (m + 1),
            (mersenneBinom (m + 1) k : R) * algebraMap ℚ R (mersenneEuler k) *
              (mersenneBernoulliPolyOver R (m + 1 - k)).eval x) := by ring
    _ = algebraMap ℚ R (-2 / (mersenne (m + 1) : ℚ)) *
          ∑ k ∈ Icc 1 (m + 1),
            (mersenneBinom (m + 1) k : R) * algebraMap ℚ R (mersenneEuler k) *
              (mersenneBernoulliPolyOver R (m + 1 - k)).eval x := by rw [hhalf, one_mul]

/-- Theorem 2.7 (lines 293–298, repaired with $E_{n-1,M}(x)$): for $n \ge 1$,
$B_{n,M}(x) = \frac{M_n E_{n-1,M}(x)}{2} + \sum_{k=0}^n \binom{n}{k}_M B_{k,M} E_{n-k,M}(x)$. -/
theorem mersenneBernoulliPoly_eq_add_sum {R : Type*} [CommRing R] [Algebra ℚ R]
    {n : ℕ} (hn : 1 ≤ n) (x : R) :
    (mersenneBernoulliPolyOver R n).eval x =
      algebraMap ℚ R ((mersenne n : ℚ) / 2) * (mersenneEulerPolyOver R (n - 1)).eval x +
        ∑ k ∈ range (n + 1),
          (mersenneBinom n k : R) * algebraMap ℚ R (mersenneBernoulli k) *
            (mersenneEulerPolyOver R (n - k)).eval x := by
  have hps : mersenneBernoulliPolyGen R =
      (PowerSeries.C (Polynomial.C (algebraMap ℚ R (1 / 2))) * PowerSeries.X +
        PowerSeries.map Polynomial.C (mersenneBernoulliSeries R)) *
        mersenneEulerPolyGen R := by
    have hid : mersenneBernoulliSeries R =
        (PowerSeries.C (algebraMap ℚ R (1 / 2)) * PowerSeries.X + mersenneBernoulliSeries R) *
          mersenneEulerSeries R := by
      calc
        mersenneBernoulliSeries R
            = mersenneBernoulliSeries R * (mersenneExpAddOneHalf R * mersenneEulerSeries R) := by
                rw [mersenneExpAddOneHalf_mul_mersenneEulerSeries, mul_one]
        _ = (mersenneBernoulliSeries R * mersenneExpAddOneHalf R) * mersenneEulerSeries R := by ring
        _ = (PowerSeries.C (algebraMap ℚ R (1 / 2)) * PowerSeries.X + mersenneBernoulliSeries R) *
              mersenneEulerSeries R := by
              congr 1
              have hhalf : algebraMap ℚ R (1 / 2) * (2 : R) = 1 := by
                rw [← map_ofNat (algebraMap ℚ R), ← map_mul]; norm_num
              have h2 : (2 : R⟦X⟧) * (mersenneBernoulliSeries R * mersenneExpAddOneHalf R) =
                  (2 : R⟦X⟧) * (PowerSeries.C (algebraMap ℚ R (1 / 2)) * PowerSeries.X +
                    mersenneBernoulliSeries R) := by
                calc
                  (2 : R⟦X⟧) * (mersenneBernoulliSeries R * mersenneExpAddOneHalf R)
                      = mersenneBernoulliSeries R * ((2 : R⟦X⟧) * mersenneExpAddOneHalf R) := by
                          ring
                  _ = mersenneBernoulliSeries R * (mersenneExp 1 + 1) := by
                        rw [two_mul_mersenneExpAddOneHalf]
                  _ = mersenneBernoulliSeries R * (mersenneExp 1 - 1) +
                        2 * mersenneBernoulliSeries R := by ring
                  _ = PowerSeries.X + 2 * mersenneBernoulliSeries R := by
                        rw [mersenneBernoulliSeries_mul_exp_sub_one]
                  _ = (2 : R⟦X⟧) * (PowerSeries.C (algebraMap ℚ R (1 / 2)) * PowerSeries.X +
                        mersenneBernoulliSeries R) := by
                        ext (_ | k)
                        · simp [two_mul]
                        · simp only [two_mul, map_add, PowerSeries.coeff_C_mul]
                          cases k with
                          | zero =>
                            rw [PowerSeries.coeff_one_X]
                            linear_combination hhalf.symm
                          | succ k =>
                            have hX0 :
                                PowerSeries.coeff (k + 1 + 1) (PowerSeries.X : R⟦X⟧) = 0 := by
                              rw [PowerSeries.coeff_X]
                              exact ite_eq_right_iff.mpr fun h ↦ by omega
                            rw [hX0]
                            ring
              ext k
              have h2k := congrArg (PowerSeries.coeff k) h2
              rw [two_mul, two_mul, map_add, map_add] at h2k
              calc
                PowerSeries.coeff k (mersenneBernoulliSeries R * mersenneExpAddOneHalf R)
                    = algebraMap ℚ R (1 / 2) *
                        (PowerSeries.coeff k (mersenneBernoulliSeries R * mersenneExpAddOneHalf R) +
                          PowerSeries.coeff k
                            (mersenneBernoulliSeries R * mersenneExpAddOneHalf R)) := by
                        linear_combination
                          PowerSeries.coeff k
                              (mersenneBernoulliSeries R * mersenneExpAddOneHalf R) *
                            hhalf.symm
                _ = algebraMap ℚ R (1 / 2) *
                      (PowerSeries.coeff k
                          (PowerSeries.C (algebraMap ℚ R (1 / 2)) * PowerSeries.X +
                            mersenneBernoulliSeries R) +
                        PowerSeries.coeff k
                          (PowerSeries.C (algebraMap ℚ R (1 / 2)) * PowerSeries.X +
                            mersenneBernoulliSeries R)) := by rw [h2k]
                _ = PowerSeries.coeff k
                      (PowerSeries.C (algebraMap ℚ R (1 / 2)) * PowerSeries.X +
                        mersenneBernoulliSeries R) := by
                      linear_combination
                        PowerSeries.coeff k
                          (PowerSeries.C (algebraMap ℚ R (1 / 2)) * PowerSeries.X +
                            mersenneBernoulliSeries R) *
                          hhalf
    calc
      mersenneBernoulliPolyGen R
          = PowerSeries.map Polynomial.C (mersenneBernoulliSeries R) *
              mersenneExp Polynomial.X := mersenneBernoulliPolyGen_eq R
      _ = PowerSeries.map Polynomial.C
            ((PowerSeries.C (algebraMap ℚ R (1 / 2)) * PowerSeries.X + mersenneBernoulliSeries R) *
              mersenneEulerSeries R) *
            mersenneExp Polynomial.X := by
            conv_lhs => rw [hid]
      _ = PowerSeries.map Polynomial.C
            (PowerSeries.C (algebraMap ℚ R (1 / 2)) * PowerSeries.X + mersenneBernoulliSeries R) *
            mersenneEulerPolyGen R := by
            rw [map_mul, mul_assoc, ← mersenneEulerPolyGen_eq]
      _ = (PowerSeries.C (Polynomial.C (algebraMap ℚ R (1 / 2))) * PowerSeries.X +
            PowerSeries.map Polynomial.C (mersenneBernoulliSeries R)) *
            mersenneEulerPolyGen R := by
            rw [map_add, map_mul, PowerSeries.map_C, PowerSeries.map_X]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hcoeff := congrArg (PowerSeries.coeff (m + 1)) hps
  rw [add_mul, map_add] at hcoeff
  have h1 : PowerSeries.coeff (m + 1)
      ((PowerSeries.C (Polynomial.C (algebraMap ℚ R (1 / 2))) * PowerSeries.X) *
        mersenneEulerPolyGen R) =
      (Polynomial.C (algebraMap ℚ R ((mersenne (m + 1) : ℚ) / 2)) * mersenneEulerPolyOver R m) *
        algebraMap ℚ (Polynomial R) (1 / (mersenneFactorial (m + 1) : ℚ)) := by
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      mersenneEulerPolyGen, PowerSeries.coeff_mk, algebraMap_rat_poly]
    have hfac : (mersenneFactorial (m + 1) : ℚ) =
        (mersenneFactorial m : ℚ) * (mersenne (m + 1) : ℚ) := by
      exact_mod_cast mersenneFactorial_succ m
    have hq : (1 / 2 : ℚ) * (1 / (mersenneFactorial m : ℚ)) =
        ((mersenne (m + 1) : ℚ) / 2) * (1 / (mersenneFactorial (m + 1) : ℚ)) := by
      rw [hfac]
      have hm0 : (mersenneFactorial m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (mersenneFactorial_ne_zero m)
      have hs0 : (mersenne (m + 1) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (mersenne_pos.mpr (Nat.succ_pos m)).ne'
      field_simp
    calc
      Polynomial.C (algebraMap ℚ R (1 / 2)) *
          (mersenneEulerPolyOver R m *
            Polynomial.C (algebraMap ℚ R (1 / (mersenneFactorial m : ℚ))))
          = mersenneEulerPolyOver R m *
              Polynomial.C (algebraMap ℚ R ((1 / 2 : ℚ) * (1 / (mersenneFactorial m : ℚ)))) := by
              rw [map_mul, Polynomial.C_mul]; ring
      _ = (Polynomial.C (algebraMap ℚ R ((mersenne (m + 1) : ℚ) / 2)) *
            mersenneEulerPolyOver R m) *
            Polynomial.C (algebraMap ℚ R (1 / (mersenneFactorial (m + 1) : ℚ))) := by
            rw [hq, map_mul, Polynomial.C_mul]; ring
  have h2 : PowerSeries.coeff (m + 1)
      (PowerSeries.map Polynomial.C (mersenneBernoulliSeries R) * mersenneEulerPolyGen R) =
      (∑ k ∈ range (m + 2),
        (mersenneBinom (m + 1) k : Polynomial R) *
          Polynomial.C (algebraMap ℚ R (mersenneBernoulli k)) *
          mersenneEulerPolyOver R (m + 1 - k)) *
        algebraMap ℚ (Polynomial R) (1 / (mersenneFactorial (m + 1) : ℚ)) := by
    rw [map_C_mersenneBernoulliSeries, mersenneEulerPolyGen_eq_mk_over R, coeff_mul_mersenne_egf]
  have hlhs : PowerSeries.coeff (m + 1) (mersenneBernoulliPolyGen R) =
      mersenneBernoulliPolyOver R (m + 1) *
        algebraMap ℚ (Polynomial R) (1 / (mersenneFactorial (m + 1) : ℚ)) := by
    rw [mersenneBernoulliPolyGen, PowerSeries.coeff_mk, algebraMap_rat_poly]
  rw [hlhs, h1, h2, ← add_mul] at hcoeff
  have hpoly := poly_eq_of_mul_inv_mersenneFactorial (m + 1) hcoeff
  have heval := congrArg (Polynomial.eval x) hpoly
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    eval_finset_sum_poly, Polynomial.eval_natCast] at heval
  exact heval

/-- Counterexample to the printed $E_{n-1,M}$ term in Theorem 2.7 (line 296) at $n = 2, x = 1$:
$B_{2,M}(1) = \frac{4}{21}$, whereas replacing $E_{1,M}(1)$ by $E_{1,M} = -\frac{1}{2}$ yields
$-\frac{55}{42}$. -/
theorem mersenneBernoulliPoly_two_eval_one_ne_printed :
    (mersenneBernoulliPoly 2).eval 1 ≠
      (mersenne 2 : ℚ) * mersenneEuler 1 / 2 +
        ∑ k ∈ range 3,
          (mersenneBinom 2 k : ℚ) * mersenneBernoulli k *
            (mersenneEulerPoly (2 - k)).eval 1 := by
  have h2 : (mersenneBernoulliPoly 2).eval 1 = mersenneBernoulli 2 := by
    simpa using mersenneBernoulliPoly_eval_one (R := ℚ) (by decide : 2 ≤ 2)
  rw [h2, sum_range_succ, sum_range_succ, sum_range_one, mersenneBinom_zero_right,
    mersenneBinom_one_right, mersenneBinom_self]
  simp only [Nat.sub_zero, Nat.sub_self, mersenneEulerPoly_def,
    sum_range_succ, mersenneBinom_zero_right, mersenneBinom_one_right,
    mersenneBinom_self, Polynomial.eval_add, Polynomial.eval_monomial]
  norm_num [mersenne]

/-- Corollary 2.8 (lines 312–317): for $n \ge 1$,
$\sum_{k=0}^n \binom{n}{k}_M B_{k,M} E_{n-k,M} = \frac{-M_n E_{n-1,M}}{2} + B_{n,M}$. -/
theorem sum_mersenneBinom_mersenneBernoulli_mersenneEuler {n : ℕ} (hn : 1 ≤ n) :
    (∑ k ∈ range (n + 1), (mersenneBinom n k : ℚ) * mersenneBernoulli k * mersenneEuler (n - k)) =
      -(mersenne n : ℚ) * mersenneEuler (n - 1) / 2 + mersenneBernoulli n := by
  have h := mersenneBernoulliPoly_eq_add_sum (R := ℚ) hn 0
  simp only [mersenneBernoulliPoly_eval_zero, mersenneEulerPoly_eval_zero] at h
  change mersenneBernoulli n =
    (mersenne n : ℚ) / 2 * mersenneEuler (n - 1) +
      ∑ k ∈ range (n + 1),
        (mersenneBinom n k : ℚ) * mersenneBernoulli k * mersenneEuler (n - k) at h
  linarith

end Papers.arxiv_2607_01269
