module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bishal Deb, "Generalised hyperbolic
   polynomials: combinatorial interpretation and real-rootedness", arXiv:2610.37931,
   https://arxiv.org/abs/2610.37931. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Int.ModEq
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Papers.arxiv_2610_37931.GenHyperbolicPoly

/-!
# Reduced Hyperbolic Polynomials

This module formalizes the $(p, q)$-reduced hyperbolic polynomials
$\widehat{X}_n^{\langle p, q \rangle}(\mathsf{X}, \mathsf{Y})$ in Section 3 of Bishal Deb,
*Generalised hyperbolic polynomials: combinatorial interpretation and real-rootedness*
(`arXiv:2610.37931v1`).

Given $p, q \ge 2$ and $n \ge 0$, let $r_n \in \{0, \dots, p - 1\}$ and
$s_n \in \{0, \dots, q - 1\}$ be the unique remainders satisfying
$r_n \equiv 1 - n \pmod{p}$ and $s_n \equiv -n \pmod{q}$. Factoring out $x^{r_n} y^{s_n}$ from the
$(p, q)$-hyperbolic polynomial $X_n^{\langle p, q \rangle}(x, y)$ yields a homogeneous polynomial
$\widehat{X}_n^{\langle p, q \rangle}(\mathsf{X}, \mathsf{Y})$ in $\mathsf{X} = x^p$ and
$\mathsf{Y} = y^q$ governed by a four-branch differential recurrence driven by the scaled Euler
derivation $p \partial_{\mathsf{X}} + q \partial_{\mathsf{Y}}$.

## Main declarations

* `Papers.arxiv_2610_37931.GenHyperbolic.remR`, `GenHyperbolic.remS`, `GenHyperbolic.ceilDiv`:
  the modular remainders $r_n \equiv 1 - n \pmod{p}$ and $s_n \equiv -n \pmod{q}$ and
  natural-number ceiling division $\lceil a / b \rceil$, together with modular congruences
  (`remR_modEq`, `remS_modEq`), step recurrences (`remR_succ_of_pos`, `remR_succ_of_zero`,
  `remS_succ_of_pos`, `remS_succ_of_zero`), and ceiling-division identities
  (`add_remR_eq_mul_ceilDiv`, `add_remS_eq_mul_ceilDiv`).
* `Papers.arxiv_2610_37931.GenHyperbolic.powSubst`, `GenHyperbolic.scaleOp`: the monomial power
  substitution $(\mathsf{X}, \mathsf{Y}) \mapsto (x^p, y^q)$ and the scaled Euler derivation
  $p \partial_{\mathsf{X}} + q \partial_{\mathsf{Y}}$ on `MvPolynomial (Fin 2) R`, together with
  injectivity (`powSubst_injective`, `eq_of_mul_X_pow_powSubst_eq`), homogeneity preservation
  (`isHomogeneous_scaleOp`), and the intertwining identity (`deltaOp_powSubst`,
  `mul_X_deltaOp_powSubst`).
* `Papers.arxiv_2610_37931.GenHyperbolic.reducedHypPoly`: the $(p, q)$-reduced hyperbolic
  polynomials $\widehat{X}_n^{\langle p, q \rangle}(\mathsf{X}, \mathsf{Y})$ defined by the
  four-branch recurrence, with ring-homomorphism transport (`reducedHypPoly_map`,
  `reducedHypPoly_eq_map_nat`), coefficient non-negativity (`reducedHypPoly_coeff_nonneg`), and
  explicit low-order formulas (`reducedHypPoly_one`, `reducedHypPoly_two`, `reducedHypPoly_three`,
  `reducedHypPoly_two_two`).
* `Papers.arxiv_2610_37931.GenHyperbolic.reducedDeg`,
  `GenHyperbolic.isHomogeneous_reducedHypPoly`,
  `GenHyperbolic.genHypPoly_eq_mul_powSubst_reducedHypPoly`,
  `GenHyperbolic.reducedHypPoly_ne_zero`, `GenHyperbolic.totalDegree_reducedHypPoly`: homogeneity
  of $\widehat{X}_n^{\langle p, q \rangle}$ of degree
  $n - \lceil (n - 1) / p \rceil - \lceil n / q \rceil$, the factorization
  $X_n^{\langle p, q \rangle}(x, y) =
  x^{r_n} y^{s_n} \widehat{X}_n^{\langle p, q \rangle}(x^p, y^q)$,
  strict positivity at $(1, 1)$ (`aeval_one_one_reducedHypPoly_pos`), non-vanishing,
  and the degree recurrences (`reducedDeg_succ_recurrence`, `reducedDeg_diag_div_add`,
  `one_le_reducedDeg_of_ge_three`).

## Source correspondence

From `Gentrig_realrooted_v2.tex` (`arXiv:2610.37931v1`, Section 3):
* `\label{prop.realrooted}` and `\label{eq.Xhat.recurrences}`: `GenHyperbolic.reducedHypPoly`,
  `GenHyperbolic.reducedHypPoly_succ_pos_pos`, `GenHyperbolic.reducedHypPoly_succ_zero_pos`,
  `GenHyperbolic.reducedHypPoly_succ_pos_zero`, `GenHyperbolic.reducedHypPoly_succ_zero_zero`,
  `GenHyperbolic.isHomogeneous_reducedHypPoly`,
  `GenHyperbolic.genHypPoly_eq_mul_powSubst_reducedHypPoly`.
* `\label{eq.compute.xhat0123}`: `GenHyperbolic.reducedHypPoly_zero`,
  `GenHyperbolic.reducedHypPoly_one`, `GenHyperbolic.reducedHypPoly_two`,
  `GenHyperbolic.reducedHypPoly_three`.
* `\label{lem.homogenous.delta}` and `\label{eq.homogenous.delta}`:
  `GenHyperbolic.deltaOp_powSubst`, `GenHyperbolic.mul_X_deltaOp_powSubst`,
  `GenHyperbolic.mul_X_deltaOp_powSubst_eq_powSubst`.
* `\label{cor.reduced.combinter}` (degree formula) and Remark `\label{eq.degree.recurrences}`:
  `GenHyperbolic.reducedDeg`, `GenHyperbolic.totalDegree_reducedHypPoly`,
  `GenHyperbolic.reducedDeg_succ_recurrence`, `GenHyperbolic.reducedDeg_diag_succ_recurrence`,
  `GenHyperbolic.reducedDeg_diag_div_add`, `GenHyperbolic.one_le_reducedDeg_of_ge_three`.

## Formalization Notes

* In `\label{lem.homogenous.delta}`, the paper assumes $f(x, y) \in \mathbb{Z}[x, y]$ is
  homogeneous; the proof verifies the identity monomial by monomial without using homogeneity, so
  `GenHyperbolic.deltaOp_powSubst` and `GenHyperbolic.mul_X_deltaOp_powSubst` hold for arbitrary
  bivariate polynomials over any commutative semiring whenever $1 \le p$ and $1 \le q$.
-/

@[expose] public section

namespace Papers.arxiv_2610_37931

namespace GenHyperbolic

open MvPolynomial

/-! ### Modular remainders and ceiling division -/

/-- The unique remainder $r_n \in \{0, \dots, p - 1\}$ (for $1 \le p$) satisfying
$r_n \equiv 1 - n \pmod{p}$. -/
def remR (p n : ℕ) : ℕ := if n = 0 then 1 % p else (p - (n - 1) % p) % p

/-- The unique remainder $s_n \in \{0, \dots, q - 1\}$ (for $1 \le q$) satisfying
$s_n \equiv -n \pmod{q}$. -/
def remS (q n : ℕ) : ℕ := (q - n % q) % q

/-- Natural-number ceiling division $\lceil a / b \rceil = \lfloor (a + b - 1) / b \rfloor$. -/
def ceilDiv (a b : ℕ) : ℕ := (a + b - 1) / b

/-- Definitional unfolding of `GenHyperbolic.remR`. -/
theorem remR_def (p n : ℕ) : remR p n = if n = 0 then 1 % p else (p - (n - 1) % p) % p := rfl

/-- Definitional unfolding of `GenHyperbolic.remS`. -/
theorem remS_def (q n : ℕ) : remS q n = (q - n % q) % q := rfl

/-- Definitional unfolding of `GenHyperbolic.ceilDiv`. -/
theorem ceilDiv_def (a b : ℕ) : ceilDiv a b = (a + b - 1) / b := rfl

/-- Value of `remR p 0` as `1 % p`. -/
@[simp, grind =]
theorem remR_zero (p : ℕ) : remR p 0 = 1 % p := rfl

/-- Value of `remR p (n + 1)` as `(p - n % p) % p`. -/
@[simp, grind =]
theorem remR_succ (p n : ℕ) : remR p (n + 1) = (p - n % p) % p := rfl

/-- Shift relation $r_{n + 1} = s_n$ when both are taken modulo $p$. -/
theorem remR_succ_eq_remS (p n : ℕ) : remR p (n + 1) = remS p n := rfl

/-- At $n = 0$, $s_0 = 0$. -/
@[simp, grind =]
theorem remS_zero (q : ℕ) : remS q 0 = 0 := by simp [remS_def]

/-- Ceiling division of `0` by any `b` is `0`. -/
@[simp, grind =]
theorem ceilDiv_zero (b : ℕ) : ceilDiv 0 b = 0 := by
  rw [ceilDiv_def]
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  · exact Nat.div_eq_of_lt (by omega)

/-- Upper bound `remR p n < p` for `1 ≤ p`. -/
theorem remR_lt {p : ℕ} (hp : 1 ≤ p) (n : ℕ) : remR p n < p := by
  rcases n with _ | n <;> exact Nat.mod_lt _ hp

/-- Upper bound `remS q n < q` for `1 ≤ q`. -/
theorem remS_lt {q : ℕ} (hq : 1 ≤ q) (n : ℕ) : remS q n < q := Nat.mod_lt _ hq

/-- Modular congruence $s_n \equiv -n \pmod{q}$ for $2 \le q$. -/
theorem remS_modEq {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    (remS q n : ℤ) ≡ -(n : ℤ) [ZMOD (q : ℤ)] := by
  rw [remS_def]
  have hlt : n % q < q := Nat.mod_lt n (by omega)
  have hcast : ((q - n % q : ℕ) : ℤ) = (q : ℤ) - ((n % q : ℕ) : ℤ) := by omega
  calc
    (((q - n % q) % q : ℕ) : ℤ) ≡ ((q - n % q : ℕ) : ℤ) [ZMOD (q : ℤ)] := by
      rw [Int.natCast_mod]; exact Int.mod_modEq _ _
    _ = (q : ℤ) - ((n % q : ℕ) : ℤ) := hcast
    _ ≡ 0 - (n : ℤ) [ZMOD (q : ℤ)] := by
      refine Int.ModEq.sub (Int.modEq_zero_iff_dvd.mpr (dvd_refl _)) ?_
      rw [Int.natCast_mod]; exact Int.mod_modEq (n : ℤ) (q : ℤ)
    _ = -(n : ℤ) := by ring

/-- Modular congruence $r_n \equiv 1 - n \pmod{p}$ for $2 \le p$. -/
theorem remR_modEq {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    (remR p n : ℤ) ≡ 1 - (n : ℤ) [ZMOD (p : ℤ)] := by
  rcases n with _ | n
  · rw [remR_zero, Nat.mod_eq_of_lt hp]; simp
  · rw [remR_succ_eq_remS]
    simpa [Nat.cast_add, sub_eq_add_neg, add_comm] using remS_modEq hp n

/-- Step recurrence for `remS`: if `0 < remS q n` and `2 ≤ q`, then
`remS q (n + 1) = remS q n - 1`. -/
theorem remS_succ_of_pos {q n : ℕ} (hq : 2 ≤ q) (hs : 0 < remS q n) :
    remS q (n + 1) = remS q n - 1 := by
  simp_rw [remS_def] at hs ⊢
  have hmod_lt : n % q < q := Nat.mod_lt n (by omega)
  have hmod_pos : 0 < n % q := by
    rcases Nat.eq_zero_or_pos (n % q) with h0 | hpos; · simp [h0] at hs
    exact hpos
  rw [Nat.mod_eq_of_lt (by omega : q - n % q < q)]
  by_cases hlast : n % q + 1 = q
  · rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < q), hlast, Nat.mod_self, Nat.sub_zero,
      Nat.mod_self]; omega
  · rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < q),
      Nat.mod_eq_of_lt (by omega : n % q + 1 < q), Nat.mod_eq_of_lt (by omega)]; omega

/-- Step recurrence for `remS`: if `remS q n = 0` and `2 ≤ q`, then
`remS q (n + 1) = q - 1`. -/
theorem remS_succ_of_zero {q n : ℕ} (hq : 2 ≤ q) (hs : remS q n = 0) :
    remS q (n + 1) = q - 1 := by
  simp_rw [remS_def] at hs ⊢
  have hmod_lt : n % q < q := Nat.mod_lt n (by omega)
  have hmod_zero : n % q = 0 := by
    by_contra hne; rw [Nat.mod_eq_of_lt (by omega : q - n % q < q)] at hs; omega
  rw [Nat.add_mod, hmod_zero, zero_add, Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt hq,
    Nat.mod_eq_of_lt (by omega)]

/-- Step recurrence for `remR`: if `0 < remR p n` and `2 ≤ p`, then
`remR p (n + 1) = remR p n - 1`. -/
theorem remR_succ_of_pos {p n : ℕ} (hp : 2 ≤ p) (hr : 0 < remR p n) :
    remR p (n + 1) = remR p n - 1 := by
  rcases n with _ | n; · rw [remR_zero, Nat.mod_eq_of_lt hp, remR_succ]; simp
  exact remS_succ_of_pos hp hr

/-- Step recurrence for `remR`: if `remR p n = 0` and `2 ≤ p`, then
`remR p (n + 1) = p - 1`. -/
theorem remR_succ_of_zero {p n : ℕ} (hp : 2 ≤ p) (hr : remR p n = 0) :
    remR p (n + 1) = p - 1 := by
  rcases n with _ | n; · rw [remR_zero, Nat.mod_eq_of_lt hp] at hr; omega
  exact remS_succ_of_zero hp hr

/-- Ceiling-division identity $n + s_n = q \lceil n / q \rceil$ for $2 \le q$. -/
theorem add_remS_eq_mul_ceilDiv {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    n + remS q n = q * ceilDiv n q := by
  rw [remS_def, ceilDiv_def]
  have hdiv : q * (n / q) + n % q = n := Nat.div_add_mod n q
  have hlt : n % q < q := Nat.mod_lt n (by omega)
  rcases Nat.eq_zero_or_pos (n % q) with h0 | hpos
  · have hn : n = q * (n / q) := by omega
    have hcd : (q * (n / q) + q - 1) / q = n / q := by
      have hrew : q * (n / q) + q - 1 = (q - 1) + q * (n / q) := by omega
      rw [hrew, Nat.add_mul_div_left _ _ (by omega : 0 < q), Nat.div_eq_of_lt (by omega), zero_add]
    rw [h0, Nat.sub_zero, Nat.mod_self, add_zero]
    nth_rw 2 [hn]; rw [hcd, ← hn]
  · have hrem : (q - n % q) % q = q - n % q := Nat.mod_eq_of_lt (by omega)
    have hcd : (n + q - 1) / q = n / q + 1 := by
      have hrew : n + q - 1 = (n % q - 1) + q * (n / q + 1) := by
        nth_rw 1 [← hdiv]; rw [Nat.mul_add, mul_one]; omega
      rw [hrew, Nat.add_mul_div_left _ _ (by omega : 0 < q), Nat.div_eq_of_lt (by omega), zero_add]
    rw [hrem, hcd, Nat.mul_add, mul_one]; omega

/-- Ceiling-division identity $(n - 1) + r_n = p \lceil (n - 1) / p \rceil$ for $2 \le p$ and
$1 \le n$. -/
theorem add_remR_eq_mul_ceilDiv {p n : ℕ} (hp : 2 ≤ p) (hn : 1 ≤ n) :
    n - 1 + remR p n = p * ceilDiv (n - 1) p := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel, remR_succ_eq_remS]
  exact add_remS_eq_mul_ceilDiv hp m

/-- Explicit value $r_0 = 1$ for $2 \le p$. -/
theorem remR_zero_of_two_le {p : ℕ} (hp : 2 ≤ p) : remR p 0 = 1 := Nat.mod_eq_of_lt hp

/-- Explicit value $r_1 = 0$. -/
theorem remR_one (p : ℕ) : remR p 1 = 0 := by simp [remR_succ]

/-- Explicit value $r_2 = p - 1$ for $2 \le p$. -/
theorem remR_two {p : ℕ} (hp : 2 ≤ p) : remR p 2 = p - 1 := by
  rw [remR_succ, Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt (by omega)]

/-- Explicit value $r_3 = p - 2$ for $3 \le p$. -/
theorem remR_three {p : ℕ} (hp : 3 ≤ p) : remR p 3 = p - 2 := by
  rw [remR_succ, Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt (by omega)]

/-- Explicit value $s_1 = q - 1$ for $2 \le q$. -/
theorem remS_one {q : ℕ} (hq : 2 ≤ q) : remS q 1 = q - 1 := by
  rw [remS_def, Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt (by omega)]

/-- Explicit value $s_2 = q - 2$ for $2 \le q$. -/
theorem remS_two {q : ℕ} (hq : 2 ≤ q) : remS q 2 = q - 2 := by
  rw [remS_def]; rcases eq_or_lt_of_le hq with rfl | hq3
  · simp
  · rw [Nat.mod_eq_of_lt hq3, Nat.mod_eq_of_lt (by omega)]

/-- Explicit value $s_3 = q - 3$ for $3 \le q$. -/
theorem remS_three {q : ℕ} (hq : 3 ≤ q) : remS q 3 = q - 3 := by
  rw [remS_def]; rcases eq_or_lt_of_le hq with rfl | hq4
  · simp
  · rw [Nat.mod_eq_of_lt hq4, Nat.mod_eq_of_lt (by omega)]

/-! ### Power substitution and scaled Euler derivation -/

/-- The $R$-algebra endomorphism $(\mathsf{X}, \mathsf{Y}) \mapsto (x^p, y^q)$ on
`MvPolynomial (Fin 2) R`. -/
noncomputable def powSubst (R : Type*) [CommSemiring R] (p q : ℕ) :
    MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R :=
  aeval ![X 0 ^ p, X 1 ^ q]

/-- Definitional unfolding of `GenHyperbolic.powSubst`. -/
theorem powSubst_def (R : Type*) [CommSemiring R] (p q : ℕ) :
    powSubst R p q = aeval ![X 0 ^ p, X 1 ^ q] := rfl

/-- The scaled Euler derivation $p \frac{\partial}{\partial \mathsf{X}} +
q \frac{\partial}{\partial \mathsf{Y}}$ on `MvPolynomial (Fin 2) R`. -/
noncomputable def scaleOp (R : Type*) [CommSemiring R] (p q : ℕ) :
    Derivation R (MvPolynomial (Fin 2) R) (MvPolynomial (Fin 2) R) :=
  (p : MvPolynomial (Fin 2) R) • pderiv 0 + (q : MvPolynomial (Fin 2) R) • pderiv 1

/-- Definitional unfolding of `GenHyperbolic.scaleOp`. -/
theorem scaleOp_def (R : Type*) [CommSemiring R] (p q : ℕ) :
    scaleOp R p q =
      (p : MvPolynomial (Fin 2) R) • pderiv 0 + (q : MvPolynomial (Fin 2) R) • pderiv 1 := rfl

section Operators

variable {R : Type*} [CommSemiring R]

/-- Evaluation of `GenHyperbolic.powSubst` on a bivariate polynomial `f`. -/
@[simp, grind =]
theorem powSubst_apply (p q : ℕ) (f : MvPolynomial (Fin 2) R) :
    powSubst R p q f = aeval ![X 0 ^ p, X 1 ^ q] f := rfl

/-- Action of `powSubst` on the first indeterminate `X 0`. -/
theorem powSubst_X_zero (p q : ℕ) : powSubst R p q (X 0) = X 0 ^ p := by simp

/-- Action of `powSubst` on the second indeterminate `X 1`. -/
theorem powSubst_X_one (p q : ℕ) : powSubst R p q (X 1) = X 1 ^ q := by simp

private lemma fin2_finsupp_eq (s : Fin 2 →₀ ℕ) :
    s = Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1) := by
  ext i; fin_cases i <;> simp

/-- Action of `powSubst` on a monomial `monomial s a`. -/
theorem powSubst_monomial (p q : ℕ) (s : Fin 2 →₀ ℕ) (a : R) :
    powSubst R p q (monomial s a) =
      monomial (Finsupp.single 0 (p * s 0) + Finsupp.single 1 (q * s 1)) a := by
  nth_rw 1 [fin2_finsupp_eq s]
  rw [monomial_eq, map_mul, powSubst_apply, aeval_C, algebraMap_eq,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ rfl), Fin.prod_univ_two,
    map_mul, map_pow, map_pow, powSubst_X_zero, powSubst_X_one]
  simp only [Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add]
  rw [← pow_mul, ← pow_mul, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul,
    C_mul_monomial, mul_one]

/-- `powSubst` commutes with coefficient ring homomorphisms `MvPolynomial.map φ`. -/
theorem powSubst_map {S : Type*} [CommSemiring S] (φ : R →+* S) (p q : ℕ)
    (f : MvPolynomial (Fin 2) R) :
    powSubst S p q (MvPolynomial.map φ f) = MvPolynomial.map φ (powSubst R p q f) := by
  induction f using MvPolynomial.induction_on' with
  | add g h hg hh => simp only [map_add, hg, hh]
  | monomial s a => rw [map_monomial, powSubst_monomial, powSubst_monomial, map_monomial]

/-- Coefficient extraction after multiplying `powSubst R p q f` by $x^r y^s$ when $1 \le p$ and
$1 \le q$. -/
theorem coeff_mul_X_pow_powSubst {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (r s : ℕ)
    (f : MvPolynomial (Fin 2) R) (m : Fin 2 →₀ ℕ) :
    (X 0 ^ r * X 1 ^ s * powSubst R p q f).coeff
        (Finsupp.single 0 (r + p * m 0) + Finsupp.single 1 (s + q * m 1)) =
      f.coeff m := by
  induction f using MvPolynomial.induction_on' with
  | add g h hg hh =>
    simp only [map_add, mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hg, hh]
  | monomial u a =>
    rw [powSubst_monomial, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial,
      monomial_mul_monomial, one_mul, one_mul, coeff_monomial, coeff_monomial]
    have hexp :
        Finsupp.single (0 : Fin 2) r + Finsupp.single 1 s +
            (Finsupp.single 0 (p * u 0) + Finsupp.single 1 (q * u 1)) =
          Finsupp.single 0 (r + p * u 0) + Finsupp.single 1 (s + q * u 1) := by
      ext i; fin_cases i <;> simp [add_assoc, add_left_comm, add_comm]
    rw [hexp]
    have hinj :
        Finsupp.single (0 : Fin 2) (r + p * u 0) + Finsupp.single 1 (s + q * u 1) =
          Finsupp.single 0 (r + p * m 0) + Finsupp.single 1 (s + q * m 1) ↔ u = m := by
      refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
      have h0 := DFunLike.congr_fun h 0
      have h1 := DFunLike.congr_fun h 1
      simp only [Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add] at h0 h1
      rw [fin2_finsupp_eq u, fin2_finsupp_eq m,
        Nat.eq_of_mul_eq_mul_left hp (Nat.add_left_cancel h0),
        Nat.eq_of_mul_eq_mul_left hq (Nat.add_left_cancel h1)]
    simp only [hinj]

/-- Cancellation of both $x^r y^s$ and `powSubst R p q` over any commutative semiring when
$1 \le p$ and $1 \le q$. -/
theorem eq_of_mul_X_pow_powSubst_eq {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (r s : ℕ)
    {f g : MvPolynomial (Fin 2) R}
    (h : X 0 ^ r * X 1 ^ s * powSubst R p q f = X 0 ^ r * X 1 ^ s * powSubst R p q g) :
    f = g := by
  ext m
  rw [← coeff_mul_X_pow_powSubst hp hq r s f m, ← coeff_mul_X_pow_powSubst hp hq r s g m, h]

/-- `powSubst R p q` is injective over any commutative semiring whenever $1 \le p$ and $1 \le q$. -/
theorem powSubst_injective {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    Function.Injective (powSubst R p q) := fun _ _ h ↦
  eq_of_mul_X_pow_powSubst_eq hp hq 0 0 (by simpa using h)

/-- Evaluation of `GenHyperbolic.scaleOp` on a bivariate polynomial `f`. -/
@[simp, grind =]
theorem scaleOp_apply (p q : ℕ) (f : MvPolynomial (Fin 2) R) :
    scaleOp R p q f =
      (p : MvPolynomial (Fin 2) R) * pderiv 0 f + (q : MvPolynomial (Fin 2) R) * pderiv 1 f := by
  simp [scaleOp_def]

/-- Action of `scaleOp` on `X 0`. -/
theorem scaleOp_X_zero (p q : ℕ) : scaleOp R p q (X 0) = (p : MvPolynomial (Fin 2) R) := by simp

/-- Action of `scaleOp` on `X 1`. -/
theorem scaleOp_X_one (p q : ℕ) : scaleOp R p q (X 1) = (q : MvPolynomial (Fin 2) R) := by simp

/-- Action of `scaleOp` on a monomial `monomial s a`. -/
theorem scaleOp_monomial (p q : ℕ) (s : Fin 2 →₀ ℕ) (a : R) :
    scaleOp R p q (monomial s a) =
      monomial (s - Finsupp.single 0 1) (a * (p * s 0 : ℕ)) +
        monomial (s - Finsupp.single 1 1) (a * (q * s 1 : ℕ)) := by
  rw [scaleOp_apply, pderiv_monomial, pderiv_monomial, ← C_eq_natCast, ← C_eq_natCast,
    C_mul_monomial, C_mul_monomial]
  congr 2 <;> · push_cast; ring

/-- `scaleOp` commutes with coefficient ring homomorphisms `MvPolynomial.map φ`. -/
theorem scaleOp_map {S : Type*} [CommSemiring S] (φ : R →+* S) (p q : ℕ)
    (f : MvPolynomial (Fin 2) R) :
    scaleOp S p q (MvPolynomial.map φ f) = MvPolynomial.map φ (scaleOp R p q f) := by
  simp [pderiv_map]

private lemma isHomogeneous_pderiv {σ : Type*} {f : MvPolynomial σ R} {d : ℕ}
    (hf : f.IsHomogeneous d) (i : σ) :
    (pderiv i f).IsHomogeneous (d - 1) := by
  intro m hm
  rw [coeff_pderiv] at hm
  have hw := hf (left_ne_zero_of_mul hm)
  rw [map_add, Finsupp.weight_single, Pi.one_apply, one_smul] at hw; omega

/-- If `f` is homogeneous of degree `d`, then `scaleOp R p q f` is homogeneous of degree `d - 1`. -/
theorem isHomogeneous_scaleOp (p q : ℕ) {f : MvPolynomial (Fin 2) R} {d : ℕ}
    (hf : f.IsHomogeneous d) :
    (scaleOp R p q f).IsHomogeneous (d - 1) := by
  rw [scaleOp_apply, ← C_eq_natCast, ← C_eq_natCast]
  exact ((isHomogeneous_pderiv hf 0).C_mul _).add ((isHomogeneous_pderiv hf 1).C_mul _)

/-- If `f` is homogeneous of degree `0`, then `scaleOp R p q f = 0`. -/
theorem scaleOp_eq_zero_of_isHomogeneous_zero (p q : ℕ) {f : MvPolynomial (Fin 2) R}
    (hf : f.IsHomogeneous 0) :
    scaleOp R p q f = 0 := by
  have hpderiv : ∀ i : Fin 2, pderiv i f = 0 := fun i ↦ by
    ext m
    have hdeg : (m + Finsupp.single i 1).degree ≠ 0 := by
      rw [Finsupp.degree_eq_weight_one, map_add, Finsupp.weight_single]; simp
    rw [coeff_pderiv, hf.coeff_eq_zero hdeg, zero_mul]; simp
  rw [scaleOp_apply, hpderiv 0, hpderiv 1, mul_zero, mul_zero, add_zero]

/-! ### Intertwining of `deltaOp` and `powSubst` -/

private lemma X_mul_pow_pred (i : Fin 2) (m : ℕ) (hm : 1 ≤ m) :
    (X i : MvPolynomial (Fin 2) R) * X i ^ (m - 1) = X i ^ m := by
  rw [← pow_succ']; congr 1; omega

/-- Chain-rule intertwining identity
$\Delta^{\langle p, q \rangle}(f(x^p, y^q)) = x^{p - 1} y^{q - 1}
((p \partial_{\mathsf{X}} + q \partial_{\mathsf{Y}}) f)(x^p, y^q)$ for $1 \le p$ and $1 \le q$. -/
theorem deltaOp_powSubst {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (f : MvPolynomial (Fin 2) R) :
    deltaOp R p q (powSubst R p q f) =
      X 0 ^ (p - 1) * X 1 ^ (q - 1) * powSubst R p q (scaleOp R p q f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [powSubst_apply, aeval_C, algebraMap_eq, deltaOp_apply, pderiv_C, pderiv_C, scaleOp_apply,
      pderiv_C, pderiv_C]; simp
  | add g h hg hh => rw [map_add, map_add, hg, hh, map_add, map_add, mul_add]
  | mul_X g i ih =>
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · rw [map_mul, powSubst_X_zero, Derivation.leibniz, ih, deltaOp_apply, pderiv_pow, pderiv_pow,
        pderiv_X_self, pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), Derivation.leibniz,
        scaleOp_X_zero, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, map_add, map_mul,
        map_mul, powSubst_X_zero, map_natCast]
      simp only [mul_zero, mul_one, zero_add]
      rw [← X_mul_pow_pred (R := R) 0 p hp]; ring
    · rw [map_mul, powSubst_X_one, Derivation.leibniz, ih, deltaOp_apply, pderiv_pow, pderiv_pow,
        pderiv_X_self, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), Derivation.leibniz,
        scaleOp_X_one, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, map_add, map_mul,
        map_mul, powSubst_X_one, map_natCast]
      simp only [mul_zero, mul_one, add_zero]
      rw [← X_mul_pow_pred (R := R) 1 q hq]; ring

/-- Multiplied intertwining identity
$x y \Delta^{\langle p, q \rangle}(f(x^p, y^q)) = x^p y^q
((p \partial_{\mathsf{X}} + q \partial_{\mathsf{Y}}) f)(x^p, y^q)$ for $1 \le p$ and $1 \le q$. -/
theorem mul_X_deltaOp_powSubst {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (f : MvPolynomial (Fin 2) R) :
    X 0 * X 1 * deltaOp R p q (powSubst R p q f) =
      X 0 ^ p * X 1 ^ q * powSubst R p q (scaleOp R p q f) := by
  rw [deltaOp_powSubst hp hq, ← X_mul_pow_pred (R := R) 0 p hp, ← X_mul_pow_pred (R := R) 1 q hq]
  ring

/-- Substitution form of the multiplied intertwining identity:
$x y \Delta^{\langle p, q \rangle}(f(x^p, y^q)) =
(\mathsf{X} \mathsf{Y} (p \partial_{\mathsf{X}} + q \partial_{\mathsf{Y}}) f)(x^p, y^q)$ for
$1 \le p$ and $1 \le q$. -/
theorem mul_X_deltaOp_powSubst_eq_powSubst {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (f : MvPolynomial (Fin 2) R) :
    X 0 * X 1 * deltaOp R p q (powSubst R p q f) =
      powSubst R p q (X 0 * X 1 * scaleOp R p q f) := by
  rw [mul_X_deltaOp_powSubst hp hq, map_mul, map_mul, powSubst_X_zero, powSubst_X_one]

/-- If `f` is homogeneous of degree `d`, then `X 0 * X 1 * scaleOp R p q f` is homogeneous of
degree `d + 1`. -/
theorem isHomogeneous_mul_X_scaleOp (p q : ℕ) {f : MvPolynomial (Fin 2) R} {d : ℕ}
    (hf : f.IsHomogeneous d) :
    (X 0 * X 1 * scaleOp R p q f).IsHomogeneous (d + 1) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [scaleOp_eq_zero_of_isHomogeneous_zero p q hf, mul_zero]
    exact isHomogeneous_zero (Fin 2) R 1
  · have hxy : ((X 0 : MvPolynomial (Fin 2) R) * X 1).IsHomogeneous 2 :=
      (isHomogeneous_X R 0).mul (isHomogeneous_X R 1)
    have hdeg : 2 + (d - 1) = d + 1 := by omega
    exact hdeg ▸ hxy.mul (isHomogeneous_scaleOp p q hf)

end Operators

/-! ### Reduced hyperbolic polynomials -/

/-- The $n$-th $(p, q)$-reduced hyperbolic polynomial
$\widehat{X}_n^{\langle p, q \rangle}(\mathsf{X}, \mathsf{Y})$ in `MvPolynomial (Fin 2) R`,
defined recursively from $\widehat{X}_0 = 1$ via the four-branch differential recurrence. -/
noncomputable def reducedHypPoly (R : Type*) [CommSemiring R] (p q : ℕ) :
    ℕ → MvPolynomial (Fin 2) R
  | 0 => 1
  | n + 1 =>
    if remR p n = 0 then
      if remS q n = 0 then scaleOp R p q (reducedHypPoly R p q n)
      else (remS q n : MvPolynomial (Fin 2) R) * reducedHypPoly R p q n +
        X 1 * scaleOp R p q (reducedHypPoly R p q n)
    else
      if remS q n = 0 then (remR p n : MvPolynomial (Fin 2) R) * reducedHypPoly R p q n +
        X 0 * scaleOp R p q (reducedHypPoly R p q n)
      else ((remR p n : MvPolynomial (Fin 2) R) * X 1 +
          (remS q n : MvPolynomial (Fin 2) R) * X 0) * reducedHypPoly R p q n +
        X 0 * X 1 * scaleOp R p q (reducedHypPoly R p q n)

/-- Definitional unfolding of `GenHyperbolic.reducedHypPoly`. -/
theorem reducedHypPoly_def (R : Type*) [CommSemiring R] (p q n : ℕ) :
    reducedHypPoly R p q n =
      match n with
      | 0 => 1
      | m + 1 =>
        if remR p m = 0 then
          if remS q m = 0 then scaleOp R p q (reducedHypPoly R p q m)
          else (remS q m : MvPolynomial (Fin 2) R) * reducedHypPoly R p q m +
            X 1 * scaleOp R p q (reducedHypPoly R p q m)
        else
          if remS q m = 0 then (remR p m : MvPolynomial (Fin 2) R) * reducedHypPoly R p q m +
            X 0 * scaleOp R p q (reducedHypPoly R p q m)
          else ((remR p m : MvPolynomial (Fin 2) R) * X 1 +
              (remS q m : MvPolynomial (Fin 2) R) * X 0) * reducedHypPoly R p q m +
            X 0 * X 1 * scaleOp R p q (reducedHypPoly R p q m) := by
  cases n <;> rfl

section ReducedHypPolyBasic

variable {R : Type*} [CommSemiring R]

/-- Initial condition $\widehat{X}_0^{\langle p, q \rangle}(\mathsf{X}, \mathsf{Y}) = 1$. -/
@[simp, grind =]
theorem reducedHypPoly_zero (p q : ℕ) : reducedHypPoly R p q 0 = 1 := rfl

/-- Step unfolding of `reducedHypPoly R p q (n + 1)`. -/
theorem reducedHypPoly_succ (p q n : ℕ) :
    reducedHypPoly R p q (n + 1) =
      if remR p n = 0 then
        if remS q n = 0 then scaleOp R p q (reducedHypPoly R p q n)
        else (remS q n : MvPolynomial (Fin 2) R) * reducedHypPoly R p q n +
          X 1 * scaleOp R p q (reducedHypPoly R p q n)
      else
        if remS q n = 0 then (remR p n : MvPolynomial (Fin 2) R) * reducedHypPoly R p q n +
          X 0 * scaleOp R p q (reducedHypPoly R p q n)
        else ((remR p n : MvPolynomial (Fin 2) R) * X 1 +
            (remS q n : MvPolynomial (Fin 2) R) * X 0) * reducedHypPoly R p q n +
          X 0 * X 1 * scaleOp R p q (reducedHypPoly R p q n) := rfl

/-- Recurrence branch when $r_n > 0$ and $s_n > 0$:
$\widehat{X}_{n + 1} = (r_n \mathsf{Y} + s_n \mathsf{X}) \widehat{X}_n +
\mathsf{X} \mathsf{Y} (p \partial_{\mathsf{X}} + q \partial_{\mathsf{Y}}) \widehat{X}_n$. -/
theorem reducedHypPoly_succ_pos_pos (p q n : ℕ) (hr : 0 < remR p n) (hs : 0 < remS q n) :
    reducedHypPoly R p q (n + 1) =
      ((remR p n : MvPolynomial (Fin 2) R) * X 1 +
          (remS q n : MvPolynomial (Fin 2) R) * X 0) * reducedHypPoly R p q n +
        X 0 * X 1 * scaleOp R p q (reducedHypPoly R p q n) := by
  rw [reducedHypPoly_succ, ite_eq_right (Nat.ne_of_gt hr), ite_eq_right (Nat.ne_of_gt hs)]

/-- Recurrence branch when $r_n = 0$ and $s_n > 0$:
$\widehat{X}_{n + 1} = s_n \widehat{X}_n +
\mathsf{Y} (p \partial_{\mathsf{X}} + q \partial_{\mathsf{Y}}) \widehat{X}_n$. -/
theorem reducedHypPoly_succ_zero_pos (p q n : ℕ) (hr : remR p n = 0) (hs : 0 < remS q n) :
    reducedHypPoly R p q (n + 1) =
      (remS q n : MvPolynomial (Fin 2) R) * reducedHypPoly R p q n +
        X 1 * scaleOp R p q (reducedHypPoly R p q n) := by
  rw [reducedHypPoly_succ, ite_eq_left hr, ite_eq_right (Nat.ne_of_gt hs)]

/-- Recurrence branch when $r_n > 0$ and $s_n = 0$:
$\widehat{X}_{n + 1} = r_n \widehat{X}_n +
\mathsf{X} (p \partial_{\mathsf{X}} + q \partial_{\mathsf{Y}}) \widehat{X}_n$. -/
theorem reducedHypPoly_succ_pos_zero (p q n : ℕ) (hr : 0 < remR p n) (hs : remS q n = 0) :
    reducedHypPoly R p q (n + 1) =
      (remR p n : MvPolynomial (Fin 2) R) * reducedHypPoly R p q n +
        X 0 * scaleOp R p q (reducedHypPoly R p q n) := by
  rw [reducedHypPoly_succ, ite_eq_right (Nat.ne_of_gt hr), ite_eq_left hs]

/-- Recurrence branch when $r_n = 0$ and $s_n = 0$:
$\widehat{X}_{n + 1} = (p \partial_{\mathsf{X}} + q \partial_{\mathsf{Y}}) \widehat{X}_n$. -/
theorem reducedHypPoly_succ_zero_zero (p q n : ℕ) (hr : remR p n = 0) (hs : remS q n = 0) :
    reducedHypPoly R p q (n + 1) = scaleOp R p q (reducedHypPoly R p q n) := by
  rw [reducedHypPoly_succ, ite_eq_left hr, ite_eq_left hs]

/-- Coefficient ring homomorphisms preserve `GenHyperbolic.reducedHypPoly`. -/
theorem reducedHypPoly_map {S : Type*} [CommSemiring S] (φ : R →+* S) (p q n : ℕ) :
    MvPolynomial.map φ (reducedHypPoly R p q n) = reducedHypPoly S p q n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [reducedHypPoly_succ, reducedHypPoly_succ]; split_ifs <;> simp [← pderiv_map, ih]

/-- Explicit value $\widehat{X}_1^{\langle p, q \rangle}(\mathsf{X}, \mathsf{Y}) = 1$ for
$2 \le p$. -/
theorem reducedHypPoly_one {p : ℕ} (hp : 2 ≤ p) (q : ℕ) : reducedHypPoly R p q 1 = 1 := by
  have hr0 : remR p 0 = 1 := remR_zero_of_two_le hp
  rw [reducedHypPoly_succ_pos_zero p q 0 (by omega) (remS_zero q), hr0, reducedHypPoly_zero]; simp

/-- Explicit value $\widehat{X}_2^{\langle p, q \rangle}(\mathsf{X}, \mathsf{Y}) = q - 1$ for
$2 \le p$ and $2 \le q$. -/
theorem reducedHypPoly_two {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    reducedHypPoly R p q 2 = ((q - 1 : ℕ) : MvPolynomial (Fin 2) R) := by
  rw [reducedHypPoly_succ_zero_pos p q 1 (remR_one p) (by rw [remS_one hq]; omega), remS_one hq,
    reducedHypPoly_one hp q]; simp

/-- Explicit value $\widehat{X}_3^{\langle p, q \rangle}(\mathsf{X}, \mathsf{Y}) =
(q - 1)((q - 2) \mathsf{X} + (p - 1) \mathsf{Y})$ for $3 \le p$ and $3 \le q$. -/
theorem reducedHypPoly_three {p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) :
    reducedHypPoly R p q 3 = ((q - 1 : ℕ) : MvPolynomial (Fin 2) R) *
      (((q - 2 : ℕ) : MvPolynomial (Fin 2) R) * X 0 +
        ((p - 1 : ℕ) : MvPolynomial (Fin 2) R) * X 1) := by
  have hr2 : remR p 2 = p - 1 := remR_two (by omega)
  have hs2 : remS q 2 = q - 2 := remS_two (by omega)
  rw [reducedHypPoly_succ_pos_pos p q 2 (by omega) (by omega), hr2, hs2,
    reducedHypPoly_two (by omega) (by omega), scaleOp_apply]
  simp only [Derivation.map_natCast, mul_zero, add_zero]; ring

/-- For $p = q = 2$, $\widehat{X}_n^{\langle 2, 2 \rangle}(\mathsf{X}, \mathsf{Y}) = 1$ for all
$n \ge 0$. -/
theorem reducedHypPoly_two_two (n : ℕ) : reducedHypPoly R 2 2 n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · have hr : remR 2 (2 * k) = 1 := by
        rcases k with _ | k; · rfl
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, remR_succ]; omega
      have hs : remS 2 (2 * k) = 0 := by rw [remS_def]; omega
      rw [reducedHypPoly_succ_pos_zero 2 2 (2 * k) (by omega) hs, hr, ih]; simp
    · have hr : remR 2 (2 * k + 1) = 0 := by rw [remR_succ]; omega
      have hs : remS 2 (2 * k + 1) = 1 := by rw [remS_def]; omega
      rw [reducedHypPoly_succ_zero_pos 2 2 (2 * k + 1) hr (by omega), hs, ih]; simp

end ReducedHypPolyBasic

/-- Every `reducedHypPoly R p q n` is the canonical image of the universal natural-number
polynomial `reducedHypPoly ℕ p q n`. -/
theorem reducedHypPoly_eq_map_nat (R : Type*) [CommSemiring R] (p q n : ℕ) :
    reducedHypPoly R p q n = MvPolynomial.map (algebraMap ℕ R) (reducedHypPoly ℕ p q n) :=
  (reducedHypPoly_map (algebraMap ℕ R) p q n).symm

section ReducedHypPolyOrderedCoeff

variable {R : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]

/-- All coefficients of $\widehat{X}_n^{\langle p, q \rangle}(\mathsf{X}, \mathsf{Y})$ over an
ordered commutative semiring are non-negative. -/
theorem reducedHypPoly_coeff_nonneg (p q n : ℕ) (m : Fin 2 →₀ ℕ) :
    0 ≤ (reducedHypPoly R p q n).coeff m := by
  rw [reducedHypPoly_eq_map_nat R, MvPolynomial.coeff_map, eq_natCast]
  exact Nat.cast_nonneg _

end ReducedHypPolyOrderedCoeff

/-! ### Degree formulas, homogeneity, factorization, and non-vanishing -/

/-- The homogeneous degree $n - \lceil (n - 1) / p \rceil - \lceil n / q \rceil$ of
$\widehat{X}_n^{\langle p, q \rangle}(\mathsf{X}, \mathsf{Y})$. -/
def reducedDeg (p q n : ℕ) : ℕ := n - ceilDiv (n - 1) p - ceilDiv n q

/-- Definitional unfolding of `GenHyperbolic.reducedDeg`. -/
theorem reducedDeg_def (p q n : ℕ) : reducedDeg p q n = n - ceilDiv (n - 1) p - ceilDiv n q := rfl

/-- At $n = 0$, `reducedDeg p q 0 = 0`. -/
@[simp, grind =]
theorem reducedDeg_zero (p q : ℕ) : reducedDeg p q 0 = 0 := by simp [reducedDeg_def]

private lemma ceilDiv_le_succ_half {q : ℕ} (hq : 2 ≤ q) (n : ℕ) : ceilDiv n q ≤ (n + 1) / 2 := by
  rw [ceilDiv_def, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul (by omega), Nat.succ_mul]
  have hmul : ((n + 1) / 2) * 2 ≤ ((n + 1) / 2) * q := Nat.mul_le_mul_left _ hq; omega

private lemma ceilDiv_pred_le_half {p : ℕ} (hp : 2 ≤ p) (n : ℕ) : ceilDiv (n - 1) p ≤ n / 2 := by
  rcases n with _ | m
  · simp
  · simpa [Nat.add_sub_cancel] using ceilDiv_le_succ_half hp m

private lemma add_ceilDiv_le {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (n : ℕ) :
    ceilDiv (n - 1) p + ceilDiv n q ≤ n := by
  have h1 := ceilDiv_pred_le_half hp n; have h2 := ceilDiv_le_succ_half hq n; omega

private lemma ceilDiv_succ_of_remS_zero {q : ℕ} (hq : 2 ≤ q) {n : ℕ} (hs : remS q n = 0) :
    ceilDiv (n + 1) q = ceilDiv n q + 1 := by
  have h1 := add_remS_eq_mul_ceilDiv hq n; have h2 := add_remS_eq_mul_ceilDiv hq (n + 1)
  rw [hs, add_zero] at h1; rw [remS_succ_of_zero hq hs] at h2
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < q)
    (by rw [Nat.mul_add, mul_one, ← h1, ← h2]; omega)

private lemma ceilDiv_succ_of_remS_pos {q : ℕ} (hq : 2 ≤ q) {n : ℕ} (hs : 0 < remS q n) :
    ceilDiv (n + 1) q = ceilDiv n q := by
  have h1 := add_remS_eq_mul_ceilDiv hq n; have h2 := add_remS_eq_mul_ceilDiv hq (n + 1)
  rw [remS_succ_of_pos hq hs] at h2
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) (by rw [← h1, ← h2]; omega)

private lemma ceilDiv_of_remR_zero {p : ℕ} (hp : 2 ≤ p) {n : ℕ} (hr : remR p n = 0) :
    ceilDiv n p = ceilDiv (n - 1) p + 1 := by
  rcases n with _ | m; · rw [remR_zero_of_two_le hp] at hr; omega
  exact ceilDiv_succ_of_remS_zero hp hr

private lemma ceilDiv_of_remR_pos {p : ℕ} (hp : 2 ≤ p) {n : ℕ} (hr : 0 < remR p n) :
    ceilDiv n p = ceilDiv (n - 1) p := by
  rcases n with _ | m; · simp
  exact ceilDiv_succ_of_remS_pos hp hr

/-- When $2 \le p$, $2 \le q$, and $r_n = s_n = 0$, the degree `reducedDeg p q n` is at least
`1`. -/
theorem one_le_reducedDeg_of_remR_zero_remS_zero {p q n : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hr : remR p n = 0) (hs : remS q n = 0) : 1 ≤ reducedDeg p q n := by
  have hn1 : 1 ≤ n := by
    rcases n with _ | m; · rw [remR_zero_of_two_le hp] at hr; omega
    omega
  have h1 := add_remR_eq_mul_ceilDiv hp hn1; have h2 := add_remS_eq_mul_ceilDiv hq n
  rw [hr, add_zero] at h1; rw [hs, add_zero] at h2
  have ha : 2 * ceilDiv (n - 1) p ≤ n - 1 := (Nat.mul_le_mul_right _ hp).trans_eq h1.symm
  have hb : 2 * ceilDiv n q ≤ n := (Nat.mul_le_mul_right _ hq).trans_eq h2.symm
  rw [reducedDeg_def]; omega

/-- Degree step when $r_n > 0$ and $s_n > 0$:
`reducedDeg p q (n + 1) = reducedDeg p q n + 1`. -/
theorem reducedDeg_succ_pos_pos {p q n : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hr : 0 < remR p n) (hs : 0 < remS q n) : reducedDeg p q (n + 1) = reducedDeg p q n + 1 := by
  have hbound := add_ceilDiv_le hp hq n
  rw [reducedDeg_def, reducedDeg_def, Nat.add_sub_cancel, ceilDiv_of_remR_pos hp hr,
    ceilDiv_succ_of_remS_pos hq hs]; omega

/-- Degree step when $r_n = 0$ and $s_n > 0$:
`reducedDeg p q (n + 1) = reducedDeg p q n`. -/
theorem reducedDeg_succ_zero_pos {p q n : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hr : remR p n = 0) (hs : 0 < remS q n) : reducedDeg p q (n + 1) = reducedDeg p q n := by
  have hbound := add_ceilDiv_le hp hq n
  rw [reducedDeg_def, reducedDeg_def, Nat.add_sub_cancel, ceilDiv_of_remR_zero hp hr,
    ceilDiv_succ_of_remS_pos hq hs]; omega

/-- Degree step when $r_n > 0$ and $s_n = 0$:
`reducedDeg p q (n + 1) = reducedDeg p q n`. -/
theorem reducedDeg_succ_pos_zero {p q n : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hr : 0 < remR p n) (hs : remS q n = 0) : reducedDeg p q (n + 1) = reducedDeg p q n := by
  have hbound := add_ceilDiv_le hp hq n
  rw [reducedDeg_def, reducedDeg_def, Nat.add_sub_cancel, ceilDiv_of_remR_pos hp hr,
    ceilDiv_succ_of_remS_zero hq hs]; omega

/-- Degree step when $r_n = 0$ and $s_n = 0$:
`reducedDeg p q (n + 1) = reducedDeg p q n - 1`. -/
theorem reducedDeg_succ_zero_zero {p q n : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hr : remR p n = 0) (hs : remS q n = 0) : reducedDeg p q (n + 1) = reducedDeg p q n - 1 := by
  have hpos := one_le_reducedDeg_of_remR_zero_remS_zero hp hq hr hs; rw [reducedDeg_def] at hpos
  rw [reducedDeg_def, reducedDeg_def, Nat.add_sub_cancel, ceilDiv_of_remR_zero hp hr,
    ceilDiv_succ_of_remS_zero hq hs]; omega

/-- Three-case recurrence for `reducedDeg p q (n + 1)` when $2 \le p$ and $2 \le q$. -/
theorem reducedDeg_succ_recurrence {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (n : ℕ) :
    reducedDeg p q (n + 1) =
      if 0 < remR p n ∧ 0 < remS q n then reducedDeg p q n + 1
      else if remR p n = 0 ∧ remS q n = 0 then reducedDeg p q n - 1
      else reducedDeg p q n := by
  rcases Nat.eq_zero_or_pos (remR p n) with hr | hr <;>
    rcases Nat.eq_zero_or_pos (remS q n) with hs | hs
  · rw [reducedDeg_succ_zero_zero hp hq hr hs]; simp [hr, hs]
  · rw [reducedDeg_succ_zero_pos hp hq hr hs]; simp [hr, Nat.ne_of_gt hs]
  · rw [reducedDeg_succ_pos_zero hp hq hr hs]; simp [Nat.ne_of_gt hr, hs]
  · rw [reducedDeg_succ_pos_pos hp hq hr hs]; simp [hr, hs]

/-- Diagonal degree recurrence ($p = q \ge 2$): `reducedDeg p p (n + 1)` equals
`reducedDeg p p n` if $p \mid n$ or $p \mid n - 1$, and `reducedDeg p p n + 1` otherwise. -/
theorem reducedDeg_diag_succ_recurrence {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    reducedDeg p p (n + 1) =
      if (p : ℤ) ∣ (n : ℤ) ∨ (p : ℤ) ∣ (n : ℤ) - 1 then reducedDeg p p n
      else reducedDeg p p n + 1 := by
  have hs_iff : ∀ k : ℕ, remS p k = 0 ↔ (p : ℤ) ∣ (k : ℤ) := fun k ↦ by
    rw [Int.natCast_dvd_natCast, Nat.dvd_iff_mod_eq_zero, remS_def]
    have hlt : k % p < p := Nat.mod_lt k (by omega)
    refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
    by_contra hne; rw [Nat.mod_eq_of_lt (by omega)] at h; omega
  rcases n with _ | m
  · have hr0 : 0 < remR p 0 := by rw [remR_zero_of_two_le hp]; omega
    rw [reducedDeg_succ_pos_zero hp hp hr0 (remS_zero p)]; simp
  · have hr_iff : remR p (m + 1) = 0 ↔ (p : ℤ) ∣ ((m + 1 : ℕ) : ℤ) - 1 := by
      rw [remR_succ_eq_remS, hs_iff m]; push_cast; simp
    have hnot_both : ¬ (remR p (m + 1) = 0 ∧ remS p (m + 1) = 0) := fun ⟨hr, hs⟩ ↦ by
      have hd_one : (p : ℤ) ∣ 1 := by simpa using dvd_sub ((hs_iff (m + 1)).mp hs) (hr_iff.mp hr)
      have hle : (p : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one hd_one
      omega
    rcases Nat.eq_zero_or_pos (remR p (m + 1)) with hr | hr <;>
      rcases Nat.eq_zero_or_pos (remS p (m + 1)) with hs | hs
    · exact False.elim (hnot_both ⟨hr, hs⟩)
    · rw [reducedDeg_succ_zero_pos hp hp hr hs, ite_eq_left (Or.inr (hr_iff.mp hr))]
    · rw [reducedDeg_succ_pos_zero hp hp hr hs, ite_eq_left (Or.inl ((hs_iff (m + 1)).mp hs))]
    · have hnd1 : ¬ (p : ℤ) ∣ ((m + 1 : ℕ) : ℤ) := mt (hs_iff (m + 1)).mpr (Nat.ne_of_gt hs)
      have hnd2 : ¬ (p : ℤ) ∣ ((m + 1 : ℕ) : ℤ) - 1 := mt hr_iff.mpr (Nat.ne_of_gt hr)
      rw [reducedDeg_succ_pos_pos hp hp hr hs, ite_eq_right (by tauto)]

private lemma ceilDiv_mul_add_succ {p : ℕ} (hp : 1 ≤ p) (k r : ℕ) (hr : r < p) :
    ceilDiv (p * k + (r + 1)) p = k + 1 := by
  rw [ceilDiv_def]
  have hrew : p * k + (r + 1) + p - 1 = r + p * (k + 1) := by rw [Nat.mul_add, mul_one]; omega
  rw [hrew, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hr, zero_add]

/-- Closed-form diagonal degree formula for $2 \le p$ and $0 \le l < p$:
`reducedDeg p p (p * k + l)` equals `(p - 2) * k` for $l \le 2$ and
`(p - 2) * k + (l - 2)` for $2 < l < p$. -/
theorem reducedDeg_diag_div_add {p : ℕ} (hp : 2 ≤ p) (k l : ℕ) (hl : l < p) :
    reducedDeg p p (p * k + l) = if l ≤ 2 then (p - 2) * k else (p - 2) * k + (l - 2) := by
  have hp1 : 1 ≤ p := by omega
  have hk_mul : (p - 2) * k = p * k - 2 * k := Nat.sub_mul p 2 k
  have hpk : 2 * k ≤ p * k := Nat.mul_le_mul_right k hp
  have hcd_pk : ceilDiv (p * k) p = k := by
    rcases k with _ | k; · simp
    simpa [Nat.mul_add, mul_one, Nat.sub_add_cancel hp1] using
      ceilDiv_mul_add_succ hp1 k (p - 1) (by omega)
  rcases l with _ | _ | l
  · rw [add_zero, ite_eq_left (by omega), hk_mul, reducedDeg_def, hcd_pk]
    have hcd1 : ceilDiv (p * k - 1) p = k := by
      rcases k with _ | k; · simp
      have hrew : p * (k + 1) - 1 = p * k + (p - 2 + 1) := by rw [Nat.mul_add, mul_one]; omega
      rw [hrew, ceilDiv_mul_add_succ hp1 k (p - 2) (by omega)]
    rw [hcd1]; omega
  · rw [ite_eq_left (by omega), hk_mul, reducedDeg_def, Nat.add_sub_cancel, hcd_pk,
      ceilDiv_mul_add_succ hp1 k 0 hp1]; omega
  · have h1 : ceilDiv (p * k + (l + 2) - 1) p = k + 1 := by
      rw [show p * k + (l + 2) - 1 = p * k + (l + 1) by omega,
        ceilDiv_mul_add_succ hp1 k l (by omega)]
    rw [reducedDeg_def, h1, ceilDiv_mul_add_succ hp1 k (l + 1) (by omega), hk_mul]
    rcases l with _ | l
    · rw [ite_eq_left (by omega)]; omega
    · rw [ite_eq_right (by omega)]; omega

/-- For $3 \le p$, $3 \le q$, and $3 \le n$, `reducedDeg p q n` is at least `1`. -/
theorem one_le_reducedDeg_of_ge_three {p q n : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) (hn : 3 ≤ n) :
    1 ≤ reducedDeg p q n := by
  have h1 : ceilDiv (n - 1) p ≤ (n + 1) / 3 := by
    rw [ceilDiv_def, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul (by omega), Nat.succ_mul]
    have hmul := Nat.mul_le_mul_left ((n + 1) / 3) hp; omega
  have h2 : ceilDiv n q ≤ (n + 2) / 3 := by
    rw [ceilDiv_def, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul (by omega), Nat.succ_mul]
    have hmul := Nat.mul_le_mul_left ((n + 2) / 3) hq; omega
  rw [reducedDeg_def]; omega

/-- For $2 \le p$ and $2 \le q$, $\widehat{X}_n^{\langle p, q \rangle}(\mathsf{X}, \mathsf{Y})$ is
homogeneous of degree `reducedDeg p q n`. -/
theorem isHomogeneous_reducedHypPoly {R : Type*} [CommSemiring R] {p q : ℕ} (hp : 2 ≤ p)
    (hq : 2 ≤ q) (n : ℕ) :
    (reducedHypPoly R p q n).IsHomogeneous (reducedDeg p q n) := by
  induction n with
  | zero => rw [reducedHypPoly_zero, reducedDeg_zero]; exact isHomogeneous_one (Fin 2) R
  | succ n ih =>
    set d := reducedDeg p q n
    have hXi_mul : ∀ i : Fin 2,
        (X i * scaleOp R p q (reducedHypPoly R p q n)).IsHomogeneous d := fun i ↦ by
      rcases Nat.eq_zero_or_pos d with hd0 | hd
      · rw [scaleOp_eq_zero_of_isHomogeneous_zero p q (hd0 ▸ ih), mul_zero, hd0]
        exact isHomogeneous_zero (Fin 2) R 0
      · exact (show 1 + (d - 1) = d by omega) ▸
          (isHomogeneous_X R i).mul (isHomogeneous_scaleOp p q ih)
    rcases Nat.eq_zero_or_pos (remR p n) with hr | hr <;>
      rcases Nat.eq_zero_or_pos (remS q n) with hs | hs
    · rw [reducedHypPoly_succ_zero_zero p q n hr hs, reducedDeg_succ_zero_zero hp hq hr hs]
      exact isHomogeneous_scaleOp p q ih
    · rw [reducedHypPoly_succ_zero_pos p q n hr hs, reducedDeg_succ_zero_pos hp hq hr hs,
        ← C_eq_natCast]
      exact (ih.C_mul _).add (hXi_mul 1)
    · rw [reducedHypPoly_succ_pos_zero p q n hr hs, reducedDeg_succ_pos_zero hp hq hr hs,
        ← C_eq_natCast]
      exact (ih.C_mul _).add (hXi_mul 0)
    · rw [reducedHypPoly_succ_pos_pos p q n hr hs, reducedDeg_succ_pos_pos hp hq hr hs,
        ← C_eq_natCast, ← C_eq_natCast]
      have h1 : (C (remR p n : R) * (X 1 : MvPolynomial (Fin 2) R) +
          C (remS q n : R) * X 0).IsHomogeneous 1 :=
        (isHomogeneous_C_mul_X _ _).add (isHomogeneous_C_mul_X _ _)
      exact ((add_comm 1 d ▸ h1.mul ih)).add (isHomogeneous_mul_X_scaleOp p q ih)

private lemma X_pow_eq_pred_mul {R : Type*} [CommSemiring R] {i : Fin 2} {m : ℕ} (hm : 0 < m) :
    (X i : MvPolynomial (Fin 2) R) ^ m = X i ^ (m - 1) * X i := by
  rw [← pow_succ]; congr 1; omega

/-- Factorization theorem: for $2 \le p$ and $2 \le q$,
$X_n^{\langle p, q \rangle}(x, y) =
x^{r_n} y^{s_n} \widehat{X}_n^{\langle p, q \rangle}(x^p, y^q)$. -/
theorem genHypPoly_eq_mul_powSubst_reducedHypPoly {R : Type*} [CommSemiring R] {p q : ℕ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (n : ℕ) :
    genHypPoly R p q n =
      X 0 ^ remR p n * X 1 ^ remS q n * powSubst R p q (reducedHypPoly R p q n) := by
  have hp1 : 1 ≤ p := by omega
  have hq1 : 1 ≤ q := by omega
  induction n with
  | zero =>
    rw [genHypPoly_zero, remR_zero_of_two_le hp, remS_zero, reducedHypPoly_zero]; simp
  | succ n ih =>
    rw [genHypPoly_succ, ih, Derivation.leibniz, deltaOp_powSubst hp1 hq1, deltaOp_apply]
    simp only [Derivation.leibniz, pderiv_pow, pderiv_X_self,
      pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
      pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul, mul_one, mul_zero, add_zero,
      zero_add]
    rcases Nat.eq_zero_or_pos (remR p n) with hr | hr <;>
      rcases Nat.eq_zero_or_pos (remS q n) with hs | hs
    · rw [remR_succ_of_zero hp hr, remS_succ_of_zero hq hs,
        reducedHypPoly_succ_zero_zero p q n hr hs, hr, hs]
      simp only [pow_zero, Nat.cast_zero, zero_mul, mul_zero, add_zero, one_mul]
    · rw [remR_succ_of_zero hp hr, remS_succ_of_pos hq hs,
        reducedHypPoly_succ_zero_pos p q n hr hs, hr]
      simp only [pow_zero, Nat.cast_zero, zero_mul, mul_zero, add_zero, one_mul, map_add, map_mul,
        map_natCast, powSubst_X_one]
      rw [X_pow_eq_pred_mul hs, ← X_mul_pow_pred (R := R) 1 q hq1]; ring
    · rw [remR_succ_of_pos hp hr, remS_succ_of_zero hq hs,
        reducedHypPoly_succ_pos_zero p q n hr hs, hs]
      simp only [pow_zero, Nat.cast_zero, zero_mul, mul_zero, mul_one, zero_add, map_add, map_mul,
        map_natCast, powSubst_X_zero]
      rw [X_pow_eq_pred_mul hr, ← X_mul_pow_pred (R := R) 0 p hp1]; ring
    · rw [remR_succ_of_pos hp hr, remS_succ_of_pos hq hs,
        reducedHypPoly_succ_pos_pos p q n hr hs]
      simp only [map_add, map_mul, map_natCast, powSubst_X_zero, powSubst_X_one]
      rw [X_pow_eq_pred_mul hr, X_pow_eq_pred_mul hs, ← X_mul_pow_pred (R := R) 0 p hp1,
        ← X_mul_pow_pred (R := R) 1 q hq1]; ring

private lemma aeval_one_one_monomial {R : Type*} [CommSemiring R] (s : Fin 2 →₀ ℕ) (a : R) :
    aeval ![(1 : R), 1] (monomial s a) = a := by
  nth_rw 1 [fin2_finsupp_eq s]
  rw [monomial_eq, map_mul, aeval_C,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ rfl), Fin.prod_univ_two]
  simp

private lemma aeval_one_one_map_natCast {R : Type*} [CommSemiring R]
    (g : MvPolynomial (Fin 2) ℕ) :
    aeval ![(1 : R), 1] (MvPolynomial.map (algebraMap ℕ R) g) =
      ((aeval ![(1 : ℕ), 1] g : ℕ) : R) := by
  induction g using MvPolynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ => rw [map_add, map_add, map_add, Nat.cast_add, ih₁, ih₂]
  | monomial s a => rw [map_monomial, aeval_one_one_monomial, aeval_one_one_monomial, eq_natCast]

private lemma two_mul_deg_le_aeval_one_one_scaleOp {p q d : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    {f : MvPolynomial (Fin 2) ℕ} (hf : f.IsHomogeneous d) :
    2 * d * aeval ![(1 : ℕ), 1] f ≤ aeval ![(1 : ℕ), 1] (scaleOp ℕ p q f) := by
  rw [f.as_sum, map_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun s hs ↦ ?_
  have hw : s 0 + s 1 = d := by
    have h1 := hf (mem_support_iff.mp hs)
    nth_rw 1 [fin2_finsupp_eq s] at h1
    rw [map_add, Finsupp.weight_single, Finsupp.weight_single] at h1; simpa using h1
  rw [scaleOp_monomial, map_add, aeval_one_one_monomial, aeval_one_one_monomial,
    aeval_one_one_monomial]
  have hpq : 2 * d ≤ p * s 0 + q * s 1 := by
    have hp0 := Nat.mul_le_mul_right (s 0) hp; have hq1 := Nat.mul_le_mul_right (s 1) hq; omega
  calc
    2 * d * f.coeff s = f.coeff s * (2 * d) := by ring
    _ ≤ f.coeff s * (p * s 0 + q * s 1) := Nat.mul_le_mul_left _ hpq
    _ = f.coeff s * (p * s 0) + f.coeff s * (q * s 1) := by ring

/-- Over `ℕ`, evaluating $\widehat{X}_n^{\langle p, q \rangle}$ at $(1, 1)$ yields at least `1`
whenever $2 \le p$ and $2 \le q$. -/
theorem one_le_aeval_one_one_reducedHypPoly {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (n : ℕ) :
    1 ≤ aeval ![(1 : ℕ), 1] (reducedHypPoly ℕ p q n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases Nat.eq_zero_or_pos (remR p n) with hr | hr <;>
      rcases Nat.eq_zero_or_pos (remS q n) with hs | hs
    · rw [reducedHypPoly_succ_zero_zero p q n hr hs]
      have hd := one_le_reducedDeg_of_remR_zero_remS_zero hp hq hr hs
      have hle := two_mul_deg_le_aeval_one_one_scaleOp hp hq
        (isHomogeneous_reducedHypPoly (R := ℕ) hp hq n)
      nlinarith
    · rw [reducedHypPoly_succ_zero_pos p q n hr hs, map_add, map_mul, map_mul, map_natCast]
      simp only [aeval_X, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul, Nat.cast_id]
      nlinarith
    · rw [reducedHypPoly_succ_pos_zero p q n hr hs, map_add, map_mul, map_mul, map_natCast]
      simp only [aeval_X, Matrix.cons_val_zero, one_mul, Nat.cast_id]; nlinarith
    · rw [reducedHypPoly_succ_pos_pos p q n hr hs]
      simp only [map_add, map_mul, map_natCast, aeval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, one_mul, Nat.cast_id]; nlinarith

/-- Over any nontrivial ordered commutative semiring,
$\widehat{X}_n^{\langle p, q \rangle}(1, 1) > 0$ for all $2 \le p$, $2 \le q$, and $n \ge 0$. -/
theorem aeval_one_one_reducedHypPoly_pos {R : Type*} [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] [Nontrivial R] {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (n : ℕ) :
    0 < aeval ![(1 : R), 1] (reducedHypPoly R p q n) := by
  rw [reducedHypPoly_eq_map_nat R, aeval_one_one_map_natCast]
  exact Nat.cast_pos.mpr (one_le_aeval_one_one_reducedHypPoly hp hq n)

/-- Over any characteristic-zero commutative semiring (including `ℕ`, `ℤ`, `ℚ`, `ℝ`, `ℂ`, and any
nontrivial ordered commutative semiring), $\widehat{X}_n^{\langle p, q \rangle} \ne 0$ for all
$2 \le p$, $2 \le q$, and $n \ge 0$. -/
theorem reducedHypPoly_ne_zero {R : Type*} [CommSemiring R] [CharZero R] {p q : ℕ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (n : ℕ) : reducedHypPoly R p q n ≠ 0 := fun hzero ↦ by
  have heval : ((aeval ![(1 : ℕ), 1] (reducedHypPoly ℕ p q n) : ℕ) : R) = 0 := by
    rw [← aeval_one_one_map_natCast, ← reducedHypPoly_eq_map_nat R, hzero, map_zero]
  exact (Nat.ne_of_gt (one_le_aeval_one_one_reducedHypPoly hp hq n)) (Nat.cast_eq_zero.mp heval)

/-- Total degree formula: over any characteristic-zero commutative semiring, when $2 \le p$ and
$2 \le q$, $\deg \widehat{X}_n^{\langle p, q \rangle} =
n - \lceil (n - 1) / p \rceil - \lceil n / q \rceil$. -/
theorem totalDegree_reducedHypPoly {R : Type*} [CommSemiring R] [CharZero R] {p q : ℕ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (n : ℕ) :
    (reducedHypPoly R p q n).totalDegree = reducedDeg p q n :=
  (isHomogeneous_reducedHypPoly hp hq n).totalDegree (reducedHypPoly_ne_zero hp hq n)

end GenHyperbolic

end Papers.arxiv_2610_37931
