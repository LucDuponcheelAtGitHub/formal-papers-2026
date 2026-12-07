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

public import PaperLib.Analysis.QCalculus.Basic
public import Papers.arxiv_2607_01269.Polynomials

import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Mersenne-Derivative, Mersenne-Integral, and Convolution Identities

This module formalizes the $M$-derivative operator $\mathcal{D}^t$, the $M$-integral
$\int_a^b F(x)\,d_M(x)$, integration by parts, and quadratic convolution identities for
$B_{n,M}$ and $E_{n,M}$ from Section 2 (lines 321–465) of Artatrana Suna and Prasanta Kumar Ray,
*On Mersenne-Bernoulli and Mersenne-Euler polynomials* (`arXiv:2607.01269v1`). (Moment integrals
and closed-form $M$-binomial recurrences from lines 467–555 are formalized in
`Papers.arxiv_2607_01269.Moments`.)

## Main declarations

- `mersenneDeriv`, `mersenneDeriv_X_pow`, `mersenneDeriv_mul`: the polynomial $M$-derivative
  linear map $\mathcal{D}_M : R[X] \to_R R[X]$ sending $X^n \mapsto M_n X^{n-1}$ and its
  $q$-Leibniz product rule
- `pointwiseMersenneDeriv`, `pointwiseMersenneDeriv_eq_qDeriv`: the pointwise function
  operator $\mathcal{D}^t(f)(t) = 0$ if $t = 0$ else $\frac{f(2t) - f(t)}{t}$ and its bridge to
  Jackson's $2$-derivative `QCalculus.qDeriv 2`
- `mersenneDerivSeries`, `X_mul_mersenneDerivSeries`, `mersenneDerivSeries_mersenneExp`:
  the formal power-series $M$-derivative $\mathcal{D}^t : R\llbracket X \rrbracket \to_R
  R\llbracket X \rrbracket$, including property `iii.` ($\mathcal{D}^t(e_M^{xt}) = x e_M^{xt}$)
- `mersenneDeriv_mersenneBernoulliPolyOver`, `mersenneDeriv_mersenneEulerPolyOver`:
  Proposition 2.9 (lines 341–350), $\mathcal{D}_M B_{n,M} = M_n B_{n-1,M}$ and
  $\mathcal{D}_M E_{n,M} = M_n E_{n-1,M}$
- `sum_mersenneBinom_two_pow_mersenneBernoulli`, `sum_mersenneBinom_two_pow_mersenneEuler`:
  Theorems 2.10 and 2.11, quadratic $2^k$-weighted convolution identities
- `mersenneAntideriv`, `mersenneIntegral`, `mersenneIntegral_mersenneDeriv`,
  `mersenneIntegral_by_parts`, `mersenneIntegral_X_pow_zero_one`: polynomial $M$-integral and
  integration by parts `(19)`–`(20)` (lines 442–446)
- `mersenneIntegral_mersenneBernoulliPoly_zero_one`,
  `mersenneIntegral_mersenneEulerPoly_zero_one`: Proposition 2.12

## Source correspondence

- `Bernoulli_Mersenne.tex`, Section 2 (lines 321–465):
  - Mersenne-derivative Eq. `(16)` and properties `i.`–`iii.`: `mersenneDeriv`,
    `pointwiseMersenneDeriv`, `pointwiseMersenneDeriv_linear`, `pointwiseMersenneDeriv_mul`,
    `pointwiseMersenneDeriv_inv`, `pointwiseMersenneDeriv_const`,
    `pointwiseMersenneDeriv_pow_of_ne_zero`, `mersenneDerivSeries`,
    `mersenneDerivSeries_C`, `mersenneDerivSeries_X_pow`, `mersenneDerivSeries_mersenneExp`
  - Proposition 2.9 (lines 341–350): `mersenneDeriv_mersenneBernoulliPolyOver`,
    `mersenneDeriv_mersenneEulerPolyOver`
  - Theorems at lines 363–409: `sum_mersenneBinom_two_pow_mersenneBernoulli`,
    `sum_mersenneBinom_two_pow_mersenneEuler`
  - Mersenne-integral and Eqs. `(19)`–`(20)` (lines 442–446): `mersenneIntegral`,
    `mersenneIntegral_mersenneDeriv`, `mersenneIntegral_by_parts`,
    `mersenneIntegral_comp_two_mul_mersenneDeriv`, `mersenneIntegral_X_pow_zero_one`
  - Proposition at lines 453–462: `mersenneIntegral_mersenneBernoulliPoly_zero_one`,
    `mersenneIntegral_mersenneEulerPoly_zero_one`
-/

public section

open Finset
open scoped PowerSeries

namespace Papers.arxiv_2607_01269

/-! ### Polynomial and pointwise Mersenne-derivative operators -/

section MersenneDeriv

variable {R : Type*} [CommRing R]

/-- The algebraic Mersenne-derivative linear operator $\mathcal{D}_M : R[X] \to_R R[X]$ sending
$X^n \mapsto M_n X^{n-1}$ (with $\mathcal{D}_M(1) = 0$). -/
noncomputable def mersenneDeriv : Polynomial R →ₗ[R] Polynomial R where
  toFun P := P.sum fun n c ↦ Polynomial.monomial (n - 1) ((mersenne n : R) * c)
  map_add' P Q := by
    rw [Polynomial.sum_add_index _ _ _ (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [mul_add])]
  map_smul' a P := by
    rw [Polynomial.sum_smul_index' _ _ _ (fun _ ↦ by simp), RingHom.id_apply]
    simp only [Polynomial.sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [smul_eq_mul, Polynomial.smul_monomial, smul_eq_mul]
    ring_nf

@[simp, grind =]
theorem mersenneDeriv_monomial (n : ℕ) (c : R) :
    mersenneDeriv (Polynomial.monomial n c) =
      Polynomial.monomial (n - 1) ((mersenne n : R) * c) := by
  rw [mersenneDeriv, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.sum_monomial_index]
  simp

@[simp, grind =]
theorem mersenneDeriv_C (c : R) : mersenneDeriv (Polynomial.C c) = 0 := by
  rw [← Polynomial.monomial_zero_left, mersenneDeriv_monomial]
  simp

@[simp, grind =]
theorem mersenneDeriv_X_pow (n : ℕ) :
    mersenneDeriv (Polynomial.X ^ n : Polynomial R) =
      (mersenne n : R) • Polynomial.X ^ (n - 1) := by
  rw [← Polynomial.monomial_one_one_eq_X, Polynomial.monomial_pow, Polynomial.monomial_pow,
    one_pow, one_pow, mersenneDeriv_monomial, mul_one, Polynomial.smul_monomial, smul_eq_mul,
    mul_one, one_mul, one_mul]

/-- Additivity identity $M_{a + b} = 2^b M_a + M_b$ in `ℕ`. -/
theorem mersenne_add (a b : ℕ) : mersenne (a + b) = 2 ^ b * mersenne a + mersenne b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, mersenne_succ, ih, mersenne_succ, pow_succ]
    ring

/-- Characteristic identity $M_n + 1 = 2^n$ in `ℕ`. -/
theorem mersenne_add_one (n : ℕ) : mersenne n + 1 = 2 ^ n := by
  induction n with
  | zero => simp [mersenne]
  | succ n ih => rw [mersenne_succ, pow_succ]; omega

/-- Polynomial $M$-Leibniz product rule:
$\mathcal{D}_M(P Q) = Q(2X) \mathcal{D}_M(P) + P \mathcal{D}_M(Q)$. -/
theorem mersenneDeriv_mul (P Q : Polynomial R) :
    mersenneDeriv (P * Q) = Q.comp (2 * Polynomial.X) * mersenneDeriv P + P * mersenneDeriv Q := by
  refine Polynomial.induction_on' P ?_ ?_
  · intro P₁ P₂ ih₁ ih₂
    rw [add_mul, map_add, ih₁, ih₂, map_add, mul_add, add_mul]
    ring
  · intro m a
    refine Polynomial.induction_on' Q ?_ ?_
    · intro Q₁ Q₂ ih₁ ih₂
      rw [mul_add, map_add, ih₁, ih₂, Polynomial.add_comp, add_mul, map_add, mul_add]
      ring
    · intro n b
      rw [Polynomial.monomial_mul_monomial, mersenneDeriv_monomial, mersenneDeriv_monomial,
        mersenneDeriv_monomial, Polynomial.monomial_comp, Polynomial.monomial_mul_monomial,
        mersenne_add, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
      cases m with
      | zero =>
        simp only [mersenne_zero, Nat.cast_zero, zero_mul, Polynomial.monomial_zero_right,
          zero_add, mul_zero]
        congr 1
        ring
      | succ m =>
        cases n with
        | zero =>
          simp only [mersenne_zero, Nat.cast_zero, zero_mul, Polynomial.monomial_zero_right,
            add_zero, mul_zero, pow_zero, mul_one]
          rw [Polynomial.C_mul_monomial]
          congr 1
          ring
        | succ n =>
          have h1 : m + 1 + (n + 1) - 1 = n + 1 + m := by omega
          have h2 : m + 1 + (n + 1 - 1) = n + 1 + m := by omega
          rw [h1, h2]
          simp only [Nat.add_sub_cancel, mul_pow, ← Polynomial.C_ofNat, Nat.cast_ofNat]
          rw [← Polynomial.C_pow, Polynomial.C_mul_X_pow_eq_monomial,
            Polynomial.C_mul_monomial, Polynomial.monomial_mul_monomial,
            ← map_add (Polynomial.monomial (n + 1 + m))]
          congr 1
          ring

/-- Pointwise evaluation identity $t \cdot (\mathcal{D}_M P)(t) = P(2t) - P(t)$. -/
theorem mul_eval_mersenneDeriv (P : Polynomial R) (t : R) :
    t * (mersenneDeriv P).eval t = P.eval (2 * t) - P.eval t := by
  refine Polynomial.induction_on' P ?_ ?_
  · intro P₁ P₂ ih₁ ih₂
    simp only [map_add, Polynomial.eval_add, mul_add, ih₁, ih₂]
    ring
  · intro n c
    rw [mersenneDeriv_monomial, Polynomial.eval_monomial, Polynomial.eval_monomial,
      Polynomial.eval_monomial]
    cases n with
    | zero => simp
    | succ n =>
      simp only [Nat.add_sub_cancel]
      have hM : (mersenne (n + 1) : R) + 1 = (2 : R) ^ (n + 1) := by
        have hcast : ((mersenne (n + 1) + 1 : ℕ) : R) = ((2 ^ (n + 1) : ℕ) : R) :=
          congrArg Nat.cast (mersenne_add_one (n + 1))
        push_cast at hcast
        exact hcast
      calc
        t * ((mersenne (n + 1) : R) * c * t ^ n)
            = ((mersenne (n + 1) : R) + 1 - 1) * c * (t * t ^ n) := by ring
        _ = ((2 : R) ^ (n + 1) - 1) * c * t ^ (n + 1) := by rw [hM, ← pow_succ']
        _ = c * (2 * t) ^ (n + 1) - c * t ^ (n + 1) := by rw [mul_pow]; ring

end MersenneDeriv

section PointwiseDeriv

/-- The paper's pointwise Mersenne-derivative operator (Eq. `(16)`, line 323):
$\mathcal{D}^t(f)(t) = 0$ if $t = 0$, and $\frac{f(2t) - f(t)}{t}$ otherwise. -/
noncomputable def pointwiseMersenneDeriv {K : Type*} [Field K] (f : K → K) (t : K) : K := by
  classical
  exact if t = 0 then 0 else (f (2 * t) - f t) / t

/-- Definitional unfolding of `pointwiseMersenneDeriv`. -/
theorem pointwiseMersenneDeriv_def {K : Type*} [Field K] (f : K → K) (t : K) :
    pointwiseMersenneDeriv f t =
      (by classical exact if t = 0 then 0 else (f (2 * t) - f t) / t) := by
  rw [pointwiseMersenneDeriv]

/-- Evaluation of `pointwiseMersenneDeriv` at $t = 0$. -/
@[simp, grind =]
theorem pointwiseMersenneDeriv_zero {K : Type*} [Field K] (f : K → K) :
    pointwiseMersenneDeriv f 0 = 0 := by
  simp [pointwiseMersenneDeriv]

/-- Evaluation of `pointwiseMersenneDeriv` away from $t = 0$. -/
theorem pointwiseMersenneDeriv_of_ne_zero {K : Type*} [Field K] (f : K → K) {t : K}
    (ht : t ≠ 0) :
    pointwiseMersenneDeriv f t = (f (2 * t) - f t) / t := by
  simp [pointwiseMersenneDeriv, ht]

/-- Away from $t = 0$, `pointwiseMersenneDeriv` agrees with Jackson's $2$-derivative
`QCalculus.qDeriv 2`. -/
theorem pointwiseMersenneDeriv_eq_qDeriv {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (f : 𝕜 → 𝕜) {t : 𝕜} (ht : t ≠ 0) :
    pointwiseMersenneDeriv f t = QCalculus.qDeriv (2 : 𝕜) f t := by
  simp only [pointwiseMersenneDeriv, ht, ↓reduceIte, QCalculus.qDeriv_of_ne_zero ht]
  have h1 : (1 - (2 : 𝕜)) * t = -t := by ring
  rw [h1, div_neg, ← neg_div, neg_sub]

/-- Away from $t = 0$, `pointwiseMersenneDeriv` on a polynomial agrees with `mersenneDeriv`. -/
theorem pointwiseMersenneDeriv_poly_of_ne_zero {K : Type*} [Field K]
    (P : Polynomial K) {t : K} (ht : t ≠ 0) :
    pointwiseMersenneDeriv (fun x ↦ P.eval x) t = (mersenneDeriv P).eval t := by
  simp only [pointwiseMersenneDeriv, ht, ↓reduceIte]
  rw [← mul_eval_mersenneDeriv, mul_div_cancel_left₀ _ ht]

/-- Linearity of `pointwiseMersenneDeriv` (line 330). -/
theorem pointwiseMersenneDeriv_linear {K : Type*} [Field K] (a b : K) (f g : K → K) (t : K) :
    pointwiseMersenneDeriv (fun x ↦ a * f x + b * g x) t =
      a * pointwiseMersenneDeriv f t + b * pointwiseMersenneDeriv g t := by
  by_cases ht : t = 0
  · simp [pointwiseMersenneDeriv, ht]
  · simp only [pointwiseMersenneDeriv, ht, ↓reduceIte]
    ring

/-- Product rule for `pointwiseMersenneDeriv` (line 331):
$\mathcal{D}^t(fg)(t) = g(2t)\mathcal{D}^t(f)(t) + f(t)\mathcal{D}^t(g)(t)$. -/
theorem pointwiseMersenneDeriv_mul {K : Type*} [Field K] (f g : K → K) (t : K) :
    pointwiseMersenneDeriv (fun x ↦ f x * g x) t =
      g (2 * t) * pointwiseMersenneDeriv f t + f t * pointwiseMersenneDeriv g t := by
  by_cases ht : t = 0
  · simp [pointwiseMersenneDeriv, ht]
  · simp only [pointwiseMersenneDeriv, ht, ↓reduceIte]
    field_simp
    ring

/-- Reciprocal rule for `pointwiseMersenneDeriv` (line 333):
$\mathcal{D}^t(1/f)(t) = \frac{-\mathcal{D}^t(f)(t)}{f(t) f(2t)}$ when $f(t) \ne 0$ and
$f(2t) \ne 0$. -/
theorem pointwiseMersenneDeriv_inv {K : Type*} [Field K] (f : K → K) (t : K)
    (hft : f t ≠ 0) (hf2t : f (2 * t) ≠ 0) :
    pointwiseMersenneDeriv (fun x ↦ (f x)⁻¹) t =
      -pointwiseMersenneDeriv f t / (f t * f (2 * t)) := by
  by_cases ht : t = 0
  · simp [pointwiseMersenneDeriv, ht]
  · simp only [pointwiseMersenneDeriv, ht, ↓reduceIte]
    field_simp
    ring

/-- Constant rule $\mathcal{D}^t(c) = 0$ (line 336, property `i.`). -/
theorem pointwiseMersenneDeriv_const {K : Type*} [Field K] (c t : K) :
    pointwiseMersenneDeriv (fun _ ↦ c) t = 0 := by
  by_cases ht : t = 0 <;> simp [pointwiseMersenneDeriv, ht]

/-- Monomial rule $\mathcal{D}^t(t^n) = M_n t^{n-1}$ away from $t = 0$
(line 337, property `ii.`). -/
theorem pointwiseMersenneDeriv_pow_of_ne_zero {K : Type*} [Field K] (n : ℕ) {t : K} (ht : t ≠ 0) :
    pointwiseMersenneDeriv (fun x ↦ x ^ n) t = (mersenne n : K) * t ^ (n - 1) := by
  have h := pointwiseMersenneDeriv_poly_of_ne_zero (Polynomial.X ^ n : Polynomial K) ht
  simpa using h

/-- Counterexample at $n = 1, t = 0$ to line 337: $\mathcal{D}^0(\mathrm{id}) = 0 \ne 1 =
M_1 \cdot 0^0$. -/
theorem pointwiseMersenneDeriv_id_zero_ne :
    pointwiseMersenneDeriv (fun x : ℚ ↦ x) 0 ≠ (mersenne 1 : ℚ) * (0 : ℚ) ^ 0 := by
  simp [pointwiseMersenneDeriv, mersenne]

end PointwiseDeriv

section PowerSeriesDeriv

variable {R : Type*} [CommRing R]

/-- The formal power-series Mersenne-derivative linear operator
$\mathcal{D}^t : R\llbracket X \rrbracket \to_R R\llbracket X \rrbracket$, sending
$\sum_{n=0}^{\infty} a_n t^n \mapsto \sum_{n=0}^{\infty} M_{n+1} a_{n+1} t^n$. -/
noncomputable def mersenneDerivSeries : R⟦X⟧ →ₗ[R] R⟦X⟧ where
  toFun f := PowerSeries.mk fun n ↦ (mersenne (n + 1) : R) * PowerSeries.coeff (n + 1) f
  map_add' f g := by
    ext n
    simp [mul_add]
  map_smul' a f := by
    ext n
    simp only [PowerSeries.coeff_mk, smul_eq_mul, RingHom.id_apply, PowerSeries.coeff_smul]
    ring

@[simp, grind =]
theorem coeff_mersenneDerivSeries (f : R⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (mersenneDerivSeries f) =
      (mersenne (n + 1) : R) * PowerSeries.coeff (n + 1) f := by
  simp [mersenneDerivSeries]

/-- Difference identity $t \cdot \mathcal{D}^t(f)(t) = f(2t) - f(t)$ in
$R\llbracket X \rrbracket$. -/
theorem X_mul_mersenneDerivSeries (f : R⟦X⟧) :
    (PowerSeries.X : R⟦X⟧) * mersenneDerivSeries f = PowerSeries.rescale (2 : R) f - f := by
  ext n
  rw [map_sub, PowerSeries.coeff_rescale]
  cases n with
  | zero => simp
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, coeff_mersenneDerivSeries]
    have hM : (mersenne (n + 1) : R) + 1 = (2 : R) ^ (n + 1) := by
      have hcast : ((mersenne (n + 1) + 1 : ℕ) : R) = ((2 ^ (n + 1) : ℕ) : R) :=
        congrArg Nat.cast (mersenne_add_one (n + 1))
      push_cast at hcast
      exact hcast
    rw [← hM]
    ring

/-- Constant rule $\mathcal{D}^t(c) = 0$ on formal power series (line 336, property `i.`). -/
@[simp, grind =]
theorem mersenneDerivSeries_C (c : R) : mersenneDerivSeries (PowerSeries.C c) = 0 := by
  ext n
  simp

/-- Monomial rule $\mathcal{D}^t(t^n) = M_n t^{n-1}$ on formal power series
(line 337, property `ii.`). -/
@[simp, grind =]
theorem mersenneDerivSeries_X_pow (n : ℕ) :
    mersenneDerivSeries (PowerSeries.X ^ n : R⟦X⟧) =
      (mersenne n : R) • (PowerSeries.X ^ (n - 1) : R⟦X⟧) := by
  ext m
  rw [coeff_mersenneDerivSeries, PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_X_pow,
    PowerSeries.coeff_X_pow]
  cases n with
  | zero => simp
  | succ k =>
    simp only [Nat.succ_sub_one]
    by_cases hmk : m = k
    · subst hmk
      simp
    · simp [hmk]

/-- Exponential rule $\mathcal{D}^t(e_M^{xt}) = x e_M^{xt}$ (line 338, property `iii.`). -/
theorem mersenneDerivSeries_mersenneExp [Algebra ℚ R] (x : R) :
    mersenneDerivSeries (mersenneExp x) = PowerSeries.C x * mersenneExp x := by
  ext n
  rw [coeff_mersenneDerivSeries, coeff_mersenneExp, PowerSeries.coeff_C_mul, coeff_mersenneExp]
  have hfac : (mersenneFactorial (n + 1) : ℚ) =
      (mersenneFactorial n : ℚ) * (mersenne (n + 1) : ℚ) := by
    exact_mod_cast mersenneFactorial_succ n
  have hM : (mersenne (n + 1) : ℚ) ≠ 0 := by
    rw [mersenne]
    exact_mod_cast Nat.sub_ne_zero_iff_lt.mpr (Nat.one_lt_two_pow (Nat.succ_ne_zero n))
  have hF : (mersenneFactorial n : ℚ) ≠ 0 := by
    exact_mod_cast mersenneFactorial_ne_zero n
  have hq : (mersenne (n + 1) : ℚ) * (1 / (mersenneFactorial (n + 1) : ℚ)) =
      1 / (mersenneFactorial n : ℚ) := by
    rw [hfac]
    field_simp
  have hR := congrArg (algebraMap ℚ R) hq
  rw [map_mul, map_natCast] at hR
  calc
    (mersenne (n + 1) : R) * (x ^ (n + 1) * algebraMap ℚ R (1 / (mersenneFactorial (n + 1) : ℚ)))
        = x * (x ^ n * ((mersenne (n + 1) : R) *
            algebraMap ℚ R (1 / (mersenneFactorial (n + 1) : ℚ)))) := by
          rw [pow_succ']
          ring
    _ = x * (x ^ n * algebraMap ℚ R (1 / (mersenneFactorial n : ℚ))) := by rw [hR]

/-- Scalar-action form of property `iii.` (line 338):
$\mathcal{D}^t(e_M^{xt}) = x \cdot e_M^{xt}$. -/
theorem mersenneDerivSeries_mersenneExp_smul [Algebra ℚ R] (x : R) :
    mersenneDerivSeries (mersenneExp x) = x • mersenneExp x := by
  rw [mersenneDerivSeries_mersenneExp, Algebra.smul_def]
  rfl

end PowerSeriesDeriv

/-! ### Proposition 2.9: $M$-derivatives of $B_{n,M}$ and $E_{n,M}$ -/

/-- Proposition 2.9 (lines 341–350, first identity): for $n \ge 1$,
$\mathcal{D}_M(B_{n,M}) = M_n B_{n-1,M}$ in $R[X]$. -/
theorem mersenneDeriv_mersenneBernoulliPolyOver {R : Type*} [CommRing R] [Algebra ℚ R]
    {n : ℕ} (hn : 1 ≤ n) :
    mersenneDeriv (mersenneBernoulliPolyOver R n) =
      (mersenne n : R) • mersenneBernoulliPolyOver R (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [mersenneBernoulliPolyOver_eq_sum, mersenneBernoulliPolyOver_eq_sum, map_sum,
    sum_range_succ, Nat.sub_self, mersenneDeriv_monomial, Nat.zero_sub, mersenne_zero,
    Nat.cast_zero, zero_mul, Polynomial.monomial_zero_right, add_zero, Finset.smul_sum,
    Nat.succ_sub_one]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hsub : m + 1 - k - 1 = m - k := by omega
  rw [mersenneDeriv_monomial, hsub, Polynomial.smul_monomial]
  congr 1
  have hbin : mersenneBinom (m + 1) k * mersenne (m + 1 - k) =
      mersenne (m + 1) * mersenneBinom m k := by
    rw [mersenneBinom_def, mersenneBinom_def, mersenne_eq_qInt_two, mersenne_eq_qInt_two]
    exact QAnalogue.qBinom_mul_qInt_sub (2 : ℕ) m k
  have hbinR : (mersenneBinom (m + 1) k : R) * (mersenne (m + 1 - k) : R) =
      (mersenne (m + 1) : R) * (mersenneBinom m k : R) := by
    have hcast := congrArg (Nat.cast : ℕ → R) hbin
    push_cast at hcast
    exact hcast
  calc
    (mersenne (m + 1 - k) : R) * ((mersenneBinom (m + 1) k : R) *
        algebraMap ℚ R (mersenneBernoulli k))
        = ((mersenneBinom (m + 1) k : R) * (mersenne (m + 1 - k) : R)) *
            algebraMap ℚ R (mersenneBernoulli k) := by ring
    _ = ((mersenne (m + 1) : R) * (mersenneBinom m k : R)) *
          algebraMap ℚ R (mersenneBernoulli k) := by rw [hbinR]
    _ = (mersenne (m + 1) : R) • ((mersenneBinom m k : R) *
          algebraMap ℚ R (mersenneBernoulli k)) := by rw [smul_eq_mul]; ring

/-- Proposition 2.9 (lines 341–350, second identity): for $n \ge 1$,
$\mathcal{D}_M(E_{n,M}) = M_n E_{n-1,M}$ in $R[X]$. -/
theorem mersenneDeriv_mersenneEulerPolyOver {R : Type*} [CommRing R] [Algebra ℚ R]
    {n : ℕ} (hn : 1 ≤ n) :
    mersenneDeriv (mersenneEulerPolyOver R n) =
      (mersenne n : R) • mersenneEulerPolyOver R (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [mersenneEulerPolyOver_eq_sum, mersenneEulerPolyOver_eq_sum, map_sum,
    sum_range_succ, Nat.sub_self, mersenneDeriv_monomial, Nat.zero_sub, mersenne_zero,
    Nat.cast_zero, zero_mul, Polynomial.monomial_zero_right, add_zero, Finset.smul_sum,
    Nat.succ_sub_one]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hsub : m + 1 - k - 1 = m - k := by omega
  rw [mersenneDeriv_monomial, hsub, Polynomial.smul_monomial]
  congr 1
  have hbin : mersenneBinom (m + 1) k * mersenne (m + 1 - k) =
      mersenne (m + 1) * mersenneBinom m k := by
    rw [mersenneBinom_def, mersenneBinom_def, mersenne_eq_qInt_two, mersenne_eq_qInt_two]
    exact QAnalogue.qBinom_mul_qInt_sub (2 : ℕ) m k
  have hbinR : (mersenneBinom (m + 1) k : R) * (mersenne (m + 1 - k) : R) =
      (mersenne (m + 1) : R) * (mersenneBinom m k : R) := by
    have hcast := congrArg (Nat.cast : ℕ → R) hbin
    push_cast at hcast
    exact hcast
  calc
    (mersenne (m + 1 - k) : R) * ((mersenneBinom (m + 1) k : R) *
        algebraMap ℚ R (mersenneEuler k))
        = ((mersenneBinom (m + 1) k : R) * (mersenne (m + 1 - k) : R)) *
            algebraMap ℚ R (mersenneEuler k) := by ring
    _ = ((mersenne (m + 1) : R) * (mersenneBinom m k : R)) *
          algebraMap ℚ R (mersenneEuler k) := by rw [hbinR]
    _ = (mersenne (m + 1) : R) • ((mersenneBinom m k : R) *
          algebraMap ℚ R (mersenneEuler k)) := by rw [smul_eq_mul]; ring

/-- Pointwise Proposition 2.9 for $x \ne 0$. -/
theorem pointwiseMersenneDeriv_mersenneBernoulliPoly_of_ne_zero {K : Type*} [Field K]
    [Algebra ℚ K] {n : ℕ} (hn : 1 ≤ n) {x : K} (hx : x ≠ 0) :
    pointwiseMersenneDeriv (fun t ↦ (mersenneBernoulliPolyOver K n).eval t) x =
      (mersenne n : K) * (mersenneBernoulliPolyOver K (n - 1)).eval x := by
  rw [pointwiseMersenneDeriv_poly_of_ne_zero _ hx, mersenneDeriv_mersenneBernoulliPolyOver hn,
    Polynomial.eval_smul, smul_eq_mul]

/-- Pointwise Proposition 2.9 for $E_{n,M}$ with $x \ne 0$. -/
theorem pointwiseMersenneDeriv_mersenneEulerPoly_of_ne_zero {K : Type*} [Field K]
    [Algebra ℚ K] {n : ℕ} (hn : 1 ≤ n) {x : K} (hx : x ≠ 0) :
    pointwiseMersenneDeriv (fun t ↦ (mersenneEulerPolyOver K n).eval t) x =
      (mersenne n : K) * (mersenneEulerPolyOver K (n - 1)).eval x := by
  rw [pointwiseMersenneDeriv_poly_of_ne_zero _ hx, mersenneDeriv_mersenneEulerPolyOver hn,
    Polynomial.eval_smul, smul_eq_mul]

/-! ### Theorems 2.10 and 2.11: quadratic convolutions of $B_{n,M}$ and $E_{n,M}$ -/

private lemma rescale_two_mersenneExp_sub_one :
    PowerSeries.rescale (2 : ℚ) (mersenneExp 1 - 1) =
      (1 + PowerSeries.X) * (mersenneExp 1 - 1) + PowerSeries.X := by
  ext n
  rw [map_sub, map_sub, map_one, PowerSeries.coeff_rescale, coeff_mersenneExp, one_pow, one_mul,
    PowerSeries.coeff_one]
  cases n with
  | zero => simp
  | succ n =>
    rw [add_mul, one_mul, map_add, map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X]
    cases n with
    | zero =>
      norm_num [mersenneFactorial_one]
    | succ m =>
      have hne1 : m + 1 + 1 ≠ 1 := by omega
      simp only [map_sub, coeff_mersenneExp, one_pow, one_mul, PowerSeries.coeff_one,
        hne1, Nat.succ_ne_zero, ↓reduceIte, sub_zero, Algebra.algebraMap_self, RingHom.id_apply]
      have hfac : (mersenneFactorial (m + 2) : ℚ) =
          (mersenneFactorial (m + 1) : ℚ) * (mersenne (m + 2) : ℚ) := by
        exact_mod_cast mersenneFactorial_succ (m + 1)
      have hM : (mersenne (m + 2) : ℚ) + 1 = (2 : ℚ) ^ (m + 2) := by
        have hcast : ((mersenne (m + 2) + 1 : ℕ) : ℚ) = ((2 ^ (m + 2) : ℕ) : ℚ) :=
          congrArg Nat.cast (mersenne_add_one (m + 2))
        push_cast at hcast
        exact hcast
      have hfac1 : (mersenneFactorial (m + 1) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (mersenneFactorial_ne_zero (m + 1))
      have hM0 : (mersenne (m + 2) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (mersenne_pos.mpr (Nat.succ_pos (m + 1))).ne'
      rw [hfac]
      field_simp
      linarith

/-- Theorem 2.10 (lines 363–368): for $n \ge 1$,
$\sum_{k=0}^n \binom{n}{k}_M 2^k B_{k,M} B_{n-k,M} =
-2\left(M_{n-1} B_{n,M} + 2^{n-2} M_n B_{n-1,M}\right)$. -/
theorem sum_mersenneBinom_two_pow_mersenneBernoulli {n : ℕ} (hn : 1 ≤ n) :
    (∑ k ∈ range (n + 1),
        (mersenneBinom n k : ℚ) * (2 : ℚ) ^ k * mersenneBernoulli k * mersenneBernoulli (n - k)) =
      -2 * ((mersenne (n - 1) : ℚ) * mersenneBernoulli n +
        (2 : ℚ) ^ ((n : ℤ) - 2) * (mersenne n : ℚ) * mersenneBernoulli (n - 1)) := by
  let B : ℚ⟦X⟧ := mersenneBernoulliSeries ℚ
  let B₂ : ℚ⟦X⟧ := PowerSeries.rescale (2 : ℚ) B
  have hB : B * (mersenneExp 1 - 1) = PowerSeries.X :=
    mersenneBernoulliSeries_mul_exp_sub_one ℚ
  have hB₂ : B₂ * PowerSeries.rescale (2 : ℚ) (mersenneExp 1 - 1) = 2 * PowerSeries.X := by
    have hr := congrArg (PowerSeries.rescale (2 : ℚ)) hB
    rw [map_mul, PowerSeries.rescale_X] at hr
    change B₂ * PowerSeries.rescale (2 : ℚ) (mersenneExp 1 - 1) = PowerSeries.C 2 * PowerSeries.X
    exact hr
  have hmulX : (B * B₂) * PowerSeries.X =
      ((1 - PowerSeries.X) * B₂ - 2 * (B₂ - B)) * PowerSeries.X := by
    have h1 : B * (B₂ * PowerSeries.rescale (2 : ℚ) (mersenneExp 1 - 1)) =
        B * (2 * PowerSeries.X) := by rw [hB₂]
    rw [rescale_two_mersenneExp_sub_one] at h1
    have h2 : B * (B₂ * ((1 + PowerSeries.X) * (mersenneExp 1 - 1) + PowerSeries.X)) =
        (1 + PowerSeries.X) * (B * (mersenneExp 1 - 1)) * B₂ + (B * B₂) * PowerSeries.X := by
      ring
    rw [h2, hB] at h1
    linear_combination h1
  have hps : B * B₂ = (1 - PowerSeries.X) * B₂ - 2 * (B₂ - B) :=
    PowerSeries.mul_X_cancel hmulX
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hcoeff := congrArg (PowerSeries.coeff (m + 1)) hps
  have hlhs : PowerSeries.coeff (m + 1) (B * B₂) =
      (∑ k ∈ range (m + 2),
        (mersenneBinom (m + 1) k : ℚ) * (2 : ℚ) ^ k * mersenneBernoulli k *
          mersenneBernoulli (m + 1 - k)) * (1 / (mersenneFactorial (m + 1) : ℚ)) := by
    have hA : B = PowerSeries.mk fun k ↦
        mersenneBernoulli k * algebraMap ℚ ℚ (1 / (mersenneFactorial k : ℚ)) := by
      ext k; simp [B, coeff_mersenneBernoulliSeries, div_eq_mul_inv]
    have hA2 : B₂ = PowerSeries.mk fun k ↦
        ((2 : ℚ) ^ k * mersenneBernoulli k) * algebraMap ℚ ℚ (1 / (mersenneFactorial k : ℚ)) := by
      ext k; simp [B₂, PowerSeries.coeff_rescale, B, coeff_mersenneBernoulliSeries, div_eq_mul_inv]
      ring
    rw [hA, hA2, coeff_mul_mersenne_egf]
    simp only [Finset.sum_mul, Algebra.algebraMap_self, RingHom.id_apply]
    rw [← Finset.sum_range_reflect
      (fun k ↦ (mersenneBinom (m + 1) k : ℚ) * mersenneBernoulli k *
        ((2 : ℚ) ^ (m + 1 - k) * mersenneBernoulli (m + 1 - k)) *
        (1 / (mersenneFactorial (m + 1) : ℚ))) (m + 2)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m + 1 := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hidx : m + 2 - 1 - k = m + 1 - k := Nat.succ_sub_one (m + 1) ▸ rfl
    rw [hidx, @mersenneBinom_sub_self (m + 1) k hkm, Nat.sub_sub_self hkm]
    ring
  have hrhs : PowerSeries.coeff (m + 1) ((1 - PowerSeries.X) * B₂ - 2 * (B₂ - B)) =
      (-2 * ((mersenne m : ℚ) * mersenneBernoulli (m + 1) +
        (2 : ℚ) ^ (((m + 1 : ℕ) : ℤ) - 2) * (mersenne (m + 1) : ℚ) * mersenneBernoulli m)) *
        (1 / (mersenneFactorial (m + 1) : ℚ)) := by
    have hsplit : (1 - PowerSeries.X) * B₂ - 2 * (B₂ - B) =
        B₂ - PowerSeries.X * B₂ - B₂ * 2 + B * 2 := by ring
    rw [hsplit, map_add, map_sub, map_sub, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_mul_ofNat, PowerSeries.coeff_mul_ofNat]
    simp only [B₂, PowerSeries.coeff_rescale, B, coeff_mersenneBernoulliSeries,
      Algebra.algebraMap_self, RingHom.id_apply, div_eq_mul_inv]
    have hfac : (mersenneFactorial (m + 1) : ℚ) =
        (mersenneFactorial m : ℚ) * (mersenne (m + 1) : ℚ) := by
      exact_mod_cast mersenneFactorial_succ m
    have hinv : (mersenneFactorial m : ℚ)⁻¹ =
        (mersenne (m + 1) : ℚ) * (mersenneFactorial (m + 1) : ℚ)⁻¹ := by
      rw [hfac]
      have hm0 : (mersenneFactorial m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (mersenneFactorial_ne_zero m)
      have hs0 : (mersenne (m + 1) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (mersenne_pos.mpr (Nat.succ_pos m)).ne'
      field_simp
    have hM0 : (mersenne m : ℚ) + 1 = (2 : ℚ) ^ m := by
      have hcast : ((mersenne m + 1 : ℕ) : ℚ) = ((2 ^ m : ℕ) : ℚ) :=
        congrArg Nat.cast (mersenne_add_one m)
      push_cast at hcast
      exact hcast
    have hzpow : (2 : ℚ) ^ m = 2 * (2 : ℚ) ^ (((m + 1 : ℕ) : ℤ) - 2) := by
      have hexp : (m : ℤ) = 1 + ((((m + 1 : ℕ) : ℤ) - 2)) := by omega
      calc
        (2 : ℚ) ^ m = (2 : ℚ) ^ (m : ℤ) := (zpow_natCast (2 : ℚ) m).symm
        _ = (2 : ℚ) ^ (1 + ((((m + 1 : ℕ) : ℤ) - 2))) := by rw [hexp]
        _ = 2 * (2 : ℚ) ^ (((m + 1 : ℕ) : ℤ) - 2) := by
              rw [zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_one]
    rw [hinv, hzpow, pow_succ, ← hM0]
    ring
  rw [hlhs, hrhs] at hcoeff
  have hfac0 : (1 / (mersenneFactorial (m + 1) : ℚ)) ≠ 0 := by
    have : (mersenneFactorial (m + 1) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (mersenneFactorial_ne_zero (m + 1))
    positivity
  simpa using mul_right_cancel₀ hfac0 hcoeff

/-- Theorem 2.11 (lines 404–409): for $n \ge 1$,
$\sum_{k=0}^n \binom{n}{k}_M 2^k E_{k,M} E_{n-k,M} = 2\left(2^n E_{n,M} + E_{n+1,M}\right)$. -/
theorem sum_mersenneBinom_two_pow_mersenneEuler {n : ℕ} (hn : 1 ≤ n) :
    (∑ k ∈ range (n + 1),
        (mersenneBinom n k : ℚ) * (2 : ℚ) ^ k * mersenneEuler k * mersenneEuler (n - k)) =
      2 * ((2 : ℚ) ^ n * mersenneEuler n + mersenneEuler (n + 1)) := by
  have _ := hn
  let E : ℚ⟦X⟧ := mersenneEulerSeries ℚ
  let E₂ : ℚ⟦X⟧ := PowerSeries.rescale (2 : ℚ) E
  have hE : E * (mersenneExp 1 + 1) = 2 :=
    mersenneEulerSeries_mul_exp_add_one ℚ
  have hE₂ : E₂ * PowerSeries.rescale (2 : ℚ) (mersenneExp 1 + 1) = 2 := by
    have hr := congrArg (PowerSeries.rescale (2 : ℚ)) hE
    rw [map_mul, map_ofNat] at hr
    exact hr
  have hplus : PowerSeries.rescale (2 : ℚ) (mersenneExp 1 + 1) =
      (1 + PowerSeries.X) * (mersenneExp 1 + 1) - PowerSeries.X := by
    have hsub : PowerSeries.rescale (2 : ℚ) (mersenneExp 1 - 1) =
        PowerSeries.rescale (2 : ℚ) (mersenneExp 1 + 1) - 2 := by
      rw [map_sub, map_add, map_one]; ring
    have h0 := rescale_two_mersenneExp_sub_one
    rw [hsub] at h0
    linear_combination h0
  have hps : PowerSeries.X * (E * E₂) = 2 * (1 + PowerSeries.X) * E₂ - 2 * E := by
    have h1 : E * (E₂ * PowerSeries.rescale (2 : ℚ) (mersenneExp 1 + 1)) = 2 * E := by
      rw [hE₂]; ring
    rw [hplus] at h1
    have h2 : E * (E₂ * ((1 + PowerSeries.X) * (mersenneExp 1 + 1) - PowerSeries.X)) =
        (1 + PowerSeries.X) * (E * (mersenneExp 1 + 1)) * E₂ - PowerSeries.X * (E * E₂) := by
      ring
    rw [h2, hE] at h1
    linear_combination -h1
  have hcoeff := congrArg (PowerSeries.coeff (n + 1)) hps
  have hlhs : PowerSeries.coeff (n + 1) (PowerSeries.X * (E * E₂)) =
      ((mersenne (n + 1) : ℚ) * ∑ k ∈ range (n + 1),
        (mersenneBinom n k : ℚ) * (2 : ℚ) ^ k * mersenneEuler k * mersenneEuler (n - k)) *
        (1 / (mersenneFactorial (n + 1) : ℚ)) := by
    have hA : E = PowerSeries.mk fun k ↦
        mersenneEuler k * algebraMap ℚ ℚ (1 / (mersenneFactorial k : ℚ)) := by
      ext k; simp [E, coeff_mersenneEulerSeries, div_eq_mul_inv]
    have hA2 : E₂ = PowerSeries.mk fun k ↦
        ((2 : ℚ) ^ k * mersenneEuler k) * algebraMap ℚ ℚ (1 / (mersenneFactorial k : ℚ)) := by
      ext k; simp [E₂, PowerSeries.coeff_rescale, E, coeff_mersenneEulerSeries, div_eq_mul_inv]
      ring
    rw [PowerSeries.coeff_succ_X_mul, hA, hA2, coeff_mul_mersenne_egf]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    have hfac : (mersenneFactorial (n + 1) : ℚ) =
        (mersenneFactorial n : ℚ) * (mersenne (n + 1) : ℚ) := by
      exact_mod_cast mersenneFactorial_succ n
    have hq : (1 / (mersenneFactorial n : ℚ)) =
        (mersenne (n + 1) : ℚ) * (1 / (mersenneFactorial (n + 1) : ℚ)) := by
      rw [hfac]
      have hn0 : (mersenneFactorial n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (mersenneFactorial_ne_zero n)
      have hs0 : (mersenne (n + 1) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (mersenne_pos.mpr (Nat.succ_pos n)).ne'
      field_simp
    rw [hq]
    have hsum : (∑ k ∈ range (n + 1),
        (mersenneBinom n k : ℚ) * mersenneEuler k * ((2 : ℚ) ^ (n - k) * mersenneEuler (n - k))) =
        ∑ k ∈ range (n + 1),
          (mersenneBinom n k : ℚ) * (2 : ℚ) ^ k * mersenneEuler k * mersenneEuler (n - k) := by
      rw [← Finset.sum_range_reflect
        (fun k ↦ (mersenneBinom n k : ℚ) * mersenneEuler k *
          ((2 : ℚ) ^ (n - k) * mersenneEuler (n - k))) (n + 1)]
      refine sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
      have hidx : n + 1 - 1 - k = n - k := Nat.succ_sub_one n ▸ rfl
      rw [hidx, @mersenneBinom_sub_self n k hkn, Nat.sub_sub_self hkn]
      ring
    rw [hsum]
    ring
  have hrhs : PowerSeries.coeff (n + 1) (2 * (1 + PowerSeries.X) * E₂ - 2 * E) =
      ((mersenne (n + 1) : ℚ) * (2 * ((2 : ℚ) ^ n * mersenneEuler n + mersenneEuler (n + 1)))) *
        (1 / (mersenneFactorial (n + 1) : ℚ)) := by
    have hsplit : 2 * (1 + PowerSeries.X) * E₂ - 2 * E =
        E₂ * 2 + (PowerSeries.X * E₂) * 2 - E * 2 := by ring
    rw [hsplit, map_sub, map_add, PowerSeries.coeff_mul_ofNat, PowerSeries.coeff_mul_ofNat,
      PowerSeries.coeff_mul_ofNat, PowerSeries.coeff_succ_X_mul]
    simp only [E₂, PowerSeries.coeff_rescale, E, coeff_mersenneEulerSeries,
      Algebra.algebraMap_self, RingHom.id_apply, div_eq_mul_inv]
    have hfac : (mersenneFactorial (n + 1) : ℚ) =
        (mersenneFactorial n : ℚ) * (mersenne (n + 1) : ℚ) := by
      exact_mod_cast mersenneFactorial_succ n
    have hinv : (mersenneFactorial n : ℚ)⁻¹ =
        (mersenne (n + 1) : ℚ) * (mersenneFactorial (n + 1) : ℚ)⁻¹ := by
      rw [hfac]
      have hn0 : (mersenneFactorial n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (mersenneFactorial_ne_zero n)
      have hs0 : (mersenne (n + 1) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (mersenne_pos.mpr (Nat.succ_pos n)).ne'
      field_simp
    have hM1 : (mersenne (n + 1) : ℚ) + 1 = (2 : ℚ) ^ (n + 1) := by
      have hcast : ((mersenne (n + 1) + 1 : ℕ) : ℚ) = ((2 ^ (n + 1) : ℕ) : ℚ) :=
        congrArg Nat.cast (mersenne_add_one (n + 1))
      push_cast at hcast
      exact hcast
    rw [hinv, pow_succ]
    calc
      (2 : ℚ) ^ n * 2 * (mersenneEuler (n + 1) * (mersenneFactorial (n + 1) : ℚ)⁻¹) * 2 +
          (2 : ℚ) ^ n * (mersenneEuler n * ((mersenne (n + 1) : ℚ) *
            (mersenneFactorial (n + 1) : ℚ)⁻¹)) * 2 -
          mersenneEuler (n + 1) * (mersenneFactorial (n + 1) : ℚ)⁻¹ * 2
          = 2 * (((2 : ℚ) ^ (n + 1) - 1) * mersenneEuler (n + 1) +
              (mersenne (n + 1) : ℚ) * (2 : ℚ) ^ n * mersenneEuler n) *
              (mersenneFactorial (n + 1) : ℚ)⁻¹ := by rw [pow_succ]; ring
      _ = (mersenne (n + 1) : ℚ) * (2 * ((2 : ℚ) ^ n * mersenneEuler n + mersenneEuler (n + 1))) *
            (1 * (mersenneFactorial (n + 1) : ℚ)⁻¹) := by
          have : (2 : ℚ) ^ (n + 1) - 1 = (mersenne (n + 1) : ℚ) := by linarith
          rw [this]; ring
  rw [hlhs, hrhs] at hcoeff
  have hfac0 : (1 / (mersenneFactorial (n + 1) : ℚ)) ≠ 0 := by
    have : (mersenneFactorial (n + 1) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (mersenneFactorial_ne_zero (n + 1))
    positivity
  have hm0 : (mersenne (n + 1) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mersenne_pos.mpr (Nat.succ_pos n)).ne'
  exact mul_left_cancel₀ hm0 (mul_right_cancel₀ hfac0 hcoeff)

/-! ### Polynomial Mersenne-integral, integration by parts, and moment integrals -/

section MersenneIntegral

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The canonical polynomial anti-$M$-derivative linear map $I_M : R[X] \to_R R[X]$ sending
$X^n \mapsto \frac{1}{M_{n+1}} X^{n+1}$. -/
noncomputable def mersenneAntideriv : Polynomial R →ₗ[R] Polynomial R where
  toFun P := P.sum fun n c ↦
    Polynomial.monomial (n + 1) (algebraMap ℚ R (1 / (mersenne (n + 1) : ℚ)) * c)
  map_add' P Q := by
    rw [Polynomial.sum_add_index _ _ _ (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [mul_add])]
  map_smul' a P := by
    rw [Polynomial.sum_smul_index' _ _ _ (fun _ ↦ by simp), RingHom.id_apply]
    simp only [Polynomial.sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [smul_eq_mul, Polynomial.smul_monomial, smul_eq_mul]
    ring_nf

@[simp, grind =]
theorem mersenneAntideriv_monomial (n : ℕ) (c : R) :
    mersenneAntideriv (Polynomial.monomial n c) =
      Polynomial.monomial (n + 1) (algebraMap ℚ R (1 / (mersenne (n + 1) : ℚ)) * c) := by
  rw [mersenneAntideriv, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.sum_monomial_index]
  simp

/-- Right inverse property $\mathcal{D}_M(I_M(P)) = P$ for all $P \in R[X]$. -/
theorem mersenneDeriv_mersenneAntideriv (P : Polynomial R) :
    mersenneDeriv (mersenneAntideriv P) = P := by
  refine Polynomial.induction_on' P ?_ ?_
  · intro P₁ P₂ ih₁ ih₂
    rw [map_add, map_add, ih₁, ih₂]
  · intro n c
    rw [mersenneAntideriv_monomial, mersenneDeriv_monomial, Nat.add_sub_cancel]
    have hdiv : (mersenne (n + 1) : R) * algebraMap ℚ R (1 / (mersenne (n + 1) : ℚ)) = 1 := by
      rw [← map_natCast (algebraMap ℚ R), ← map_mul]
      have hq : (mersenne (n + 1) : ℚ) * (1 / (mersenne (n + 1) : ℚ)) = 1 := by
        have : (mersenne (n + 1) : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (mersenne_pos.mpr (Nat.succ_pos n)).ne'
        field_simp
      rw [hq, map_one]
    calc
      Polynomial.monomial n ((mersenne (n + 1) : R) *
          (algebraMap ℚ R (1 / (mersenne (n + 1) : ℚ)) * c))
          = Polynomial.monomial n (((mersenne (n + 1) : R) *
              algebraMap ℚ R (1 / (mersenne (n + 1) : ℚ))) * c) := by ring_nf
      _ = Polynomial.monomial n c := by rw [hdiv, one_mul]

/-- The definite Mersenne-integral $\int_a^b P(x)\,d_M(x) = (I_M P)(b) - (I_M P)(a)$ on
polynomials $P \in R[X]$ (line 430). -/
noncomputable def mersenneIntegral (P : Polynomial R) (a b : R) : R :=
  (mersenneAntideriv P).eval b - (mersenneAntideriv P).eval a

/-- Definitional unfolding of `mersenneIntegral`. -/
theorem mersenneIntegral_def (P : Polynomial R) (a b : R) :
    mersenneIntegral P a b = (mersenneAntideriv P).eval b - (mersenneAntideriv P).eval a := by
  unfold mersenneIntegral
  rfl

/-- Fundamental theorem of $M$-calculus (line 430):
$\int_a^b \mathcal{D}_M(F)(x)\,d_M(x) = F(b) - F(a)$ for every $F \in R[X]$. -/
theorem mersenneIntegral_mersenneDeriv (F : Polynomial R) (a b : R) :
    mersenneIntegral (mersenneDeriv F) a b = F.eval b - F.eval a := by
  have hdiff : mersenneDeriv (mersenneAntideriv (mersenneDeriv F) - F) = 0 := by
    rw [map_sub, mersenneDeriv_mersenneAntideriv, sub_self]
  have hconst : ∀ G : Polynomial R, mersenneDeriv G = 0 → G.eval b - G.eval a = 0 := by
    intro G hG
    have hcoeff : ∀ k : ℕ, 1 ≤ k → G.coeff k = 0 := by
      intro k hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      have hc := congrArg (fun Q : Polynomial R ↦ Q.coeff m) hG
      rw [Polynomial.coeff_zero] at hc
      have hsum : (mersenneDeriv G).coeff m = (mersenne (m + 1) : R) * G.coeff (m + 1) := by
        rw [mersenneDeriv, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Polynomial.sum, Polynomial.finsetSum_coeff]
        simp only [Polynomial.coeff_monomial]
        rw [Finset.sum_eq_single (m + 1)]
        · simp
        · intro d hd hne
          by_cases hd0 : d = 0
          · subst hd0; simp [mersenne_zero]
          · rw [Finsupp.single_apply, ite_eq_right (by omega)]
        · intro hnot
          have hc0 : G.coeff (m + 1) = 0 := Polynomial.notMem_support_iff.mp hnot
          simp [hc0]
      rw [hsum] at hc
      have hdiv : algebraMap ℚ R (1 / (mersenne (m + 1) : ℚ)) * (mersenne (m + 1) : R) = 1 := by
        rw [← map_natCast (algebraMap ℚ R), ← map_mul]
        have hq : (1 / (mersenne (m + 1) : ℚ)) * (mersenne (m + 1) : ℚ) = 1 := by
          have : (mersenne (m + 1) : ℚ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (mersenne_pos.mpr (Nat.succ_pos m)).ne'
          field_simp
        rw [hq, map_one]
      calc
        G.coeff (m + 1)
            = (algebraMap ℚ R (1 / (mersenne (m + 1) : ℚ)) * (mersenne (m + 1) : R)) *
                G.coeff (m + 1) := by rw [hdiv, one_mul]
        _ = algebraMap ℚ R (1 / (mersenne (m + 1) : ℚ)) *
              ((mersenne (m + 1) : R) * G.coeff (m + 1)) := by ring
        _ = 0 := by rw [hc, mul_zero]
    have hG0 : G = Polynomial.C (G.coeff 0) := by
      ext (_ | k)
      · simp
      · simp [hcoeff (k + 1) (Nat.succ_pos k)]
    rw [hG0]
    simp
  have h0 := hconst _ hdiff
  simp only [Polynomial.eval_sub] at h0
  rw [mersenneIntegral_def]
  linear_combination h0

/-- Linearity of `mersenneIntegral` (line 433). -/
theorem mersenneIntegral_linear (α β : R) (P Q : Polynomial R) (a b : R) :
    mersenneIntegral (α • P + β • Q) a b =
      α * mersenneIntegral P a b + β * mersenneIntegral Q a b := by
  simp only [mersenneIntegral_def, map_add, map_smul, Polynomial.eval_add, Polynomial.eval_smul,
    smul_eq_mul]
  ring

/-- Integration by parts for `mersenneIntegral` (Eq. `(19)`, line 442):
$\int_a^b f(x) \mathcal{D}_M(g)(x)\,d_M(x) = f(b)g(b) - f(a)g(a) -
\int_a^b \mathcal{D}_M(f)(x) g(2x)\,d_M(x)$. -/
theorem mersenneIntegral_by_parts (f g : Polynomial R) (a b : R) :
    mersenneIntegral (f * mersenneDeriv g) a b =
      (f * g).eval b - (f * g).eval a -
        mersenneIntegral (mersenneDeriv f * g.comp (2 * Polynomial.X)) a b := by
  have h := mersenneIntegral_mersenneDeriv (f * g) a b
  rw [mersenneDeriv_mul, mul_comm (g.comp (2 * Polynomial.X)) (mersenneDeriv f)] at h
  have hlin := mersenneIntegral_linear (1 : R) 1
    (mersenneDeriv f * g.comp (2 * Polynomial.X)) (f * mersenneDeriv g) a b
  simp only [one_smul, one_mul] at hlin
  rw [hlin] at h
  linear_combination h

/-- Swapped integration by parts (Eq. `(20)`, line 446):
$\int_a^b g(2x) \mathcal{D}_M(f)(x)\,d_M(x) = f(b)g(b) - f(a)g(a) -
\int_a^b f(x) \mathcal{D}_M(g)(x)\,d_M(x)$. -/
theorem mersenneIntegral_comp_two_mul_mersenneDeriv (f g : Polynomial R) (a b : R) :
    mersenneIntegral (g.comp (2 * Polynomial.X) * mersenneDeriv f) a b =
      (f * g).eval b - (f * g).eval a - mersenneIntegral (f * mersenneDeriv g) a b := by
  have h := mersenneIntegral_by_parts f g a b
  rw [mul_comm (mersenneDeriv f) (g.comp (2 * Polynomial.X))] at h
  linear_combination h

/-- Basic power integral $\int_0^1 x^n\,d_M(x) = \frac{1}{M_{n+1}}$ (line 450). -/
@[simp, grind =]
theorem mersenneIntegral_X_pow_zero_one (n : ℕ) :
    mersenneIntegral (Polynomial.X ^ n : Polynomial R) 0 1 =
      algebraMap ℚ R (1 / (mersenne (n + 1) : ℚ)) := by
  rw [mersenneIntegral_def, ← Polynomial.monomial_one_one_eq_X, Polynomial.monomial_pow, one_pow,
    mersenneAntideriv_monomial, mul_one]
  simp

/-- Proposition 2.12 (lines 453–462): for $n \ge 1$,
$\int_0^1 B_{n,M}(x)\,d_M(x) = 0$ and
$\int_0^1 E_{n,M}(x)\,d_M(x) = \frac{-2 E_{n+1,M}}{M_{n+1}}$. -/
theorem mersenneIntegral_mersenneBernoulliPoly_zero_one {n : ℕ} (hn : 1 ≤ n) :
    mersenneIntegral (mersenneBernoulliPolyOver R n) 0 1 = 0 := by
  have hderiv := mersenneDeriv_mersenneBernoulliPolyOver (R := R) (by omega : 1 ≤ n + 1)
  rw [Nat.add_sub_cancel] at hderiv
  have hint := congrArg (fun P ↦ mersenneIntegral P 0 1) hderiv
  rw [mersenneIntegral_mersenneDeriv, mersenneBernoulliPoly_eval_one (by omega : 2 ≤ n + 1),
    mersenneBernoulliPoly_eval_zero, sub_self] at hint
  have hlin := mersenneIntegral_linear (mersenne (n + 1) : R) 0
    (mersenneBernoulliPolyOver R n) 0 0 1
  simp only [zero_smul, add_zero, zero_mul] at hlin
  rw [hlin] at hint
  have hdiv : algebraMap ℚ R (1 / (mersenne (n + 1) : ℚ)) * (mersenne (n + 1) : R) = 1 := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul]
    have hq : (1 / (mersenne (n + 1) : ℚ)) * (mersenne (n + 1) : ℚ) = 1 := by
      have : (mersenne (n + 1) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (mersenne_pos.mpr (Nat.succ_pos n)).ne'
      field_simp
    rw [hq, map_one]
  calc
    mersenneIntegral (mersenneBernoulliPolyOver R n) 0 1
        = (algebraMap ℚ R (1 / (mersenne (n + 1) : ℚ)) * (mersenne (n + 1) : R)) *
            mersenneIntegral (mersenneBernoulliPolyOver R n) 0 1 := by rw [hdiv, one_mul]
    _ = algebraMap ℚ R (1 / (mersenne (n + 1) : ℚ)) *
          ((mersenne (n + 1) : R) * mersenneIntegral (mersenneBernoulliPolyOver R n) 0 1) := by ring
    _ = 0 := by rw [← hint, mul_zero]

/-- Proposition 2.12 (second identity, line 460): for $n \ge 1$,
$\int_0^1 E_{n,M}(x)\,d_M(x) = \frac{-2 E_{n+1,M}}{M_{n+1}}$. -/
theorem mersenneIntegral_mersenneEulerPoly_zero_one {n : ℕ} (hn : 1 ≤ n) :
    mersenneIntegral (mersenneEulerPolyOver R n) 0 1 =
      algebraMap ℚ R (-2 * mersenneEuler (n + 1) / (mersenne (n + 1) : ℚ)) := by
  have hderiv := mersenneDeriv_mersenneEulerPolyOver (R := R) (by omega : 1 ≤ n + 1)
  rw [Nat.add_sub_cancel] at hderiv
  have hint := congrArg (fun P ↦ mersenneIntegral P 0 1) hderiv
  rw [mersenneIntegral_mersenneDeriv, mersenneEulerPoly_eval_one (by omega : 1 ≤ n + 1),
    mersenneEulerPoly_eval_zero] at hint
  have hlin := mersenneIntegral_linear (mersenne (n + 1) : R) 0
    (mersenneEulerPolyOver R n) 0 0 1
  simp only [zero_smul, add_zero, zero_mul] at hlin
  rw [hlin] at hint
  have hdiv : algebraMap ℚ R (1 / (mersenne (n + 1) : ℚ)) * (mersenne (n + 1) : R) = 1 := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul]
    have hq : (1 / (mersenne (n + 1) : ℚ)) * (mersenne (n + 1) : ℚ) = 1 := by
      have : (mersenne (n + 1) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (mersenne_pos.mpr (Nat.succ_pos n)).ne'
      field_simp
    rw [hq, map_one]
  calc
    mersenneIntegral (mersenneEulerPolyOver R n) 0 1
        = (algebraMap ℚ R (1 / (mersenne (n + 1) : ℚ)) * (mersenne (n + 1) : R)) *
            mersenneIntegral (mersenneEulerPolyOver R n) 0 1 := by rw [hdiv, one_mul]
    _ = algebraMap ℚ R (1 / (mersenne (n + 1) : ℚ)) *
          ((mersenne (n + 1) : R) * mersenneIntegral (mersenneEulerPolyOver R n) 0 1) := by ring
    _ = algebraMap ℚ R (1 / (mersenne (n + 1) : ℚ)) *
          (-algebraMap ℚ R (mersenneEuler (n + 1)) - algebraMap ℚ R (mersenneEuler (n + 1))) := by
          rw [hint.symm]
    _ = algebraMap ℚ R (-2 * mersenneEuler (n + 1) / (mersenne (n + 1) : ℚ)) := by
          rw [← map_neg, ← map_sub, ← map_mul]
          congr 1
          ring


end MersenneIntegral

end Papers.arxiv_2607_01269
