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

public import Mathlib.RingTheory.PowerSeries.Derivative

import Mathlib.Data.Fin.Tuple.Reflection
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Generalised Hyperbolic Polynomials and Their Exponential Generating Functions

This module formalizes the algebraic foundations of the $(p, q)$-hyperbolic differential operator
$\Delta^{\langle p, q \rangle} = x^{p - 1} \partial_y + y^{q - 1} \partial_x$, the generalised
hyperbolic polynomials $X_n^{\langle p, q \rangle}(x, y) = (\Delta^{\langle p, q \rangle})^n(x)$
and $Y_n^{\langle p, q \rangle}(x, y) = (\Delta^{\langle p, q \rangle})^n(y)$, their degenerate and
special parameter regimes, and their formal exponential generating series over $\mathbb{Q}$-algebras
from Bishal Deb, *Generalised hyperbolic polynomials: combinatorial interpretation and
real-rootedness* (`arXiv:2610.37931v1`).

## Main declarations

* `Papers.arxiv_2610_37931.GenHyperbolic.deltaOp`: the $(p, q)$-hyperbolic derivation
  $x^{p - 1} \partial_y + y^{q - 1} \partial_x$ on `MvPolynomial (Fin 2) R`, together with
  `deltaOp_def`, `deltaOp_apply`, `deltaOp_X_zero`, `deltaOp_X_one`, `deltaOp_monomial`,
  `deltaOp_map`, and `deltaOp_rename_swap`.
* `Papers.arxiv_2610_37931.GenHyperbolic.genHypPoly`, `GenHyperbolic.genHypPolyY`: the
  generalised hyperbolic polynomials $X_n^{\langle p, q \rangle}(x, y)$ and
  $Y_n^{\langle p, q \rangle}(x, y)$, together with ring-homomorphism transport (`genHypPoly_map`,
  `genHypPoly_eq_map_nat`) and coefficient non-negativity over ordered commutative semirings
  (`genHypPoly_coeff_nonneg`, `genHypPolyY_coeff_nonneg`).
* `Papers.arxiv_2610_37931.GenHyperbolic.genHypPoly_eq_zero_of_q_eq_one`,
  `GenHyperbolic.genHypPoly_eq_zero_of_p_eq_one`: vanishing in the degenerate regimes $q = 1$
  ($n \ge 2$) and $p = 1$ ($1 \le q$, $n \ge q + 1$).
* `Papers.arxiv_2610_37931.GenHyperbolic.genHypPolyY_eq_rename_swap`,
  `GenHyperbolic.aeval_genHypPolyY`: variable-parameter duality
  $Y_n^{\langle p, q \rangle}(x, y) = X_n^{\langle q, p \rangle}(y, x)$.
* `Papers.arxiv_2610_37931.GenHyperbolic.genHypPoly_one`, `GenHyperbolic.genHypPoly_two`,
  `GenHyperbolic.genHypPoly_three`, `GenHyperbolic.genHypPoly_two_two_even`,
  `GenHyperbolic.genHypPoly_two_two_odd`, `GenHyperbolic.genHypPoly_three_three_zero` through
  `GenHyperbolic.genHypPoly_three_three_five`, `GenHyperbolic.genHypPoly_q_eq_two_succ`,
  `GenHyperbolic.aeval_genHypPoly_q_eq_two_succ`: low-order formulas, $(2, 2)$ parity periodicity,
  Dixon–Schett $(3, 3)$ polynomials for $0 \le n \le 5$, and the index-shift identity
  $X_{n + 1}^{\langle p, 2 \rangle}(x, y) = X_n^{\langle 2, p \rangle}(y, x)$.
* `Papers.arxiv_2610_37931.GenHyperbolic.deltaEgfHom`, `GenHyperbolic.genHypEGF`,
  `GenHyperbolic.genHypYEGF`, `GenHyperbolic.derivative_genHypEGF`,
  `GenHyperbolic.derivative_genHypYEGF`, `GenHyperbolic.genHypEGF_curve`: the formal Taylor ring
  homomorphism of $\Delta^{\langle p, q \rangle}$ and the formal ODE system and generalised Lamé
  curve identity for the exponential generating functions
  $\mathscr{X}^{\langle p, q \rangle}(t; x, y)$ and
  $\mathscr{Y}^{\langle p, q \rangle}(t; x, y)$.

## Source correspondence

From `Gentrig_realrooted_v2.tex` (`arXiv:2610.37931v1`):
* Section 1, `\label{eq.def.gentrig}` and immediate observations: `GenHyperbolic.deltaOp`,
  `GenHyperbolic.genHypPoly`, `GenHyperbolic.genHypPolyY`,
  `GenHyperbolic.genHypPoly_eq_zero_of_q_eq_one`, `GenHyperbolic.genHypPoly_eq_zero_of_p_eq_one`,
  `GenHyperbolic.genHypPoly_coeff_nonneg`.
* Section 1, `\label{eq.xy}`: `GenHyperbolic.genHypPolyY_eq_rename_swap`,
  `GenHyperbolic.aeval_genHypPolyY`.
* Section 1, `\label{eq.compute.xpq0123}`: `GenHyperbolic.genHypPoly_zero`,
  `GenHyperbolic.genHypPoly_one`, `GenHyperbolic.genHypPoly_two`, `GenHyperbolic.genHypPoly_three`.
* Section 2.1, special cases $p = q = 2$, $p = q = 3$, and `\label{eq.p2q2id}`:
  `GenHyperbolic.genHypPoly_two_two_even`, `GenHyperbolic.genHypPoly_two_two_odd`,
  `GenHyperbolic.genHypPoly_three_three_zero` through `GenHyperbolic.genHypPoly_three_three_five`,
  `GenHyperbolic.genHypPoly_q_eq_two_succ`, `GenHyperbolic.aeval_genHypPoly_q_eq_two_succ`.
* Section 2.2, `\label{eq.egf.ODE}` and `\label{eq.egf.curve}`: `GenHyperbolic.genHypEGF`,
  `GenHyperbolic.genHypYEGF`, `GenHyperbolic.genHypYEGF_eq_map_rename_swap`,
  `GenHyperbolic.derivative_genHypEGF`, `GenHyperbolic.derivative_genHypYEGF`,
  `GenHyperbolic.genHypEGF_curve`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_37931

namespace GenHyperbolic

open MvPolynomial

/-! ### The $(p, q)$-hyperbolic differential operator -/

/-- The $(p, q)$-hyperbolic differential operator
$\Delta^{\langle p, q \rangle} = x^{p - 1} \frac{\partial}{\partial y} +
y^{q - 1} \frac{\partial}{\partial x}$ as an $R$-derivation on `MvPolynomial (Fin 2) R`, where
`X 0` represents $x$ and `X 1` represents $y$. -/
noncomputable def deltaOp (R : Type*) [CommSemiring R] (p q : ℕ) :
    Derivation R (MvPolynomial (Fin 2) R) (MvPolynomial (Fin 2) R) :=
  (X 0 : MvPolynomial (Fin 2) R) ^ (p - 1) • pderiv 1 +
    (X 1 : MvPolynomial (Fin 2) R) ^ (q - 1) • pderiv 0

/-- Definitional unfolding of `GenHyperbolic.deltaOp`. -/
theorem deltaOp_def (R : Type*) [CommSemiring R] (p q : ℕ) :
    deltaOp R p q =
      (X 0 : MvPolynomial (Fin 2) R) ^ (p - 1) • pderiv 1 +
        (X 1 : MvPolynomial (Fin 2) R) ^ (q - 1) • pderiv 0 :=
  rfl

section DeltaOpLemmas

variable {R : Type*} [CommSemiring R]

/-- Evaluation of `GenHyperbolic.deltaOp` on a bivariate polynomial `f`. -/
@[simp, grind =]
theorem deltaOp_apply (p q : ℕ) (f : MvPolynomial (Fin 2) R) :
    deltaOp R p q f = X 0 ^ (p - 1) * pderiv 1 f + X 1 ^ (q - 1) * pderiv 0 f := by
  simp [deltaOp_def]

/-- Action of `GenHyperbolic.deltaOp` on the first indeterminate `X 0`. -/
theorem deltaOp_X_zero (p q : ℕ) :
    deltaOp R p q (X 0) = X 1 ^ (q - 1) := by
  simp

/-- Action of `GenHyperbolic.deltaOp` on the second indeterminate `X 1`. -/
theorem deltaOp_X_one (p q : ℕ) :
    deltaOp R p q (X 1) = X 0 ^ (p - 1) := by
  simp

/-- Action of `GenHyperbolic.deltaOp` on a single monomial `monomial s a`. -/
theorem deltaOp_monomial (p q : ℕ) (s : Fin 2 →₀ ℕ) (a : R) :
    deltaOp R p q (monomial s a) =
      monomial (s - Finsupp.single 1 1 + Finsupp.single 0 (p - 1)) (a * s 1) +
        monomial (s - Finsupp.single 0 1 + Finsupp.single 1 (q - 1)) (a * s 0) := by
  rw [deltaOp_apply, pderiv_monomial, pderiv_monomial, X_pow_eq_monomial, X_pow_eq_monomial,
    monomial_mul_monomial, monomial_mul_monomial, one_mul, one_mul,
    add_comm (Finsupp.single 0 (p - 1)), add_comm (Finsupp.single 1 (q - 1))]

/-- `GenHyperbolic.deltaOp` commutes with coefficient ring homomorphisms `MvPolynomial.map φ`. -/
theorem deltaOp_map {S : Type*} [CommSemiring S] (φ : R →+* S) (p q : ℕ)
    (f : MvPolynomial (Fin 2) R) :
    deltaOp S p q (MvPolynomial.map φ f) = MvPolynomial.map φ (deltaOp R p q f) := by
  simp [pderiv_map]

/-- Swapping the indeterminates `X 0` and `X 1` via `Equiv.swap 0 1` intertwines
`deltaOp R p q` with `deltaOp R q p`. -/
theorem deltaOp_rename_swap (p q : ℕ) (f : MvPolynomial (Fin 2) R) :
    deltaOp R p q (rename (Equiv.swap 0 1) f) = rename (Equiv.swap 0 1) (deltaOp R q p f) := by
  have h1 : pderiv (1 : Fin 2) (rename (Equiv.swap (0 : Fin 2) 1) f) =
      rename (Equiv.swap 0 1) (pderiv 0 f) := by
    simpa using pderiv_rename (Equiv.injective (Equiv.swap (0 : Fin 2) 1)) 0 f
  have h0 : pderiv (0 : Fin 2) (rename (Equiv.swap (0 : Fin 2) 1) f) =
      rename (Equiv.swap 0 1) (pderiv 1 f) := by
    simpa using pderiv_rename (Equiv.injective (Equiv.swap (0 : Fin 2) 1)) 1 f
  have hx0 : (X 0 : MvPolynomial (Fin 2) R) = rename (Equiv.swap 0 1) (X 1) := by
    rw [rename_X, Equiv.swap_apply_right]
  have hx1 : (X 1 : MvPolynomial (Fin 2) R) = rename (Equiv.swap 0 1) (X 0) := by
    rw [rename_X, Equiv.swap_apply_left]
  calc
    deltaOp R p q (rename (Equiv.swap 0 1) f) =
        (X 0 : MvPolynomial (Fin 2) R) ^ (p - 1) * rename (Equiv.swap 0 1) (pderiv 0 f) +
          (X 1 : MvPolynomial (Fin 2) R) ^ (q - 1) * rename (Equiv.swap 0 1) (pderiv 1 f) := by
      rw [deltaOp_apply, h1, h0]
    _ = rename (Equiv.swap 0 1) (X 1) ^ (p - 1) * rename (Equiv.swap 0 1) (pderiv 0 f) +
          rename (Equiv.swap 0 1) (X 0) ^ (q - 1) * rename (Equiv.swap 0 1) (pderiv 1 f) := by
      rw [← hx0, ← hx1]
    _ = rename (Equiv.swap 0 1) (deltaOp R q p f) := by
      rw [deltaOp_apply, map_add, map_mul, map_mul, map_pow, map_pow, add_comm]

end DeltaOpLemmas

/-! ### Generalised hyperbolic polynomials and coefficient positivity -/

/-- The $n$-th $(p, q)$-hyperbolic polynomial
$X_n^{\langle p, q \rangle}(x, y) = (\Delta^{\langle p, q \rangle})^n(x)$ in
`MvPolynomial (Fin 2) R`. -/
noncomputable def genHypPoly (R : Type*) [CommSemiring R] (p q n : ℕ) :
    MvPolynomial (Fin 2) R :=
  (deltaOp R p q)^[n] (X 0)

/-- The $n$-th companion $(p, q)$-hyperbolic polynomial
$Y_n^{\langle p, q \rangle}(x, y) = (\Delta^{\langle p, q \rangle})^n(y)$ in
`MvPolynomial (Fin 2) R`. -/
noncomputable def genHypPolyY (R : Type*) [CommSemiring R] (p q n : ℕ) :
    MvPolynomial (Fin 2) R :=
  (deltaOp R p q)^[n] (X 1)

/-- Definitional unfolding of `GenHyperbolic.genHypPoly`. -/
theorem genHypPoly_def (R : Type*) [CommSemiring R] (p q n : ℕ) :
    genHypPoly R p q n = (deltaOp R p q)^[n] (X 0) :=
  rfl

/-- Definitional unfolding of `GenHyperbolic.genHypPolyY`. -/
theorem genHypPolyY_def (R : Type*) [CommSemiring R] (p q n : ℕ) :
    genHypPolyY R p q n = (deltaOp R p q)^[n] (X 1) :=
  rfl

section GenHypPolyLemmas

variable {R : Type*} [CommSemiring R]

/-- At $n = 0$, $X_0^{\langle p, q \rangle}(x, y) = x$. -/
@[simp, grind =]
theorem genHypPoly_zero (p q : ℕ) : genHypPoly R p q 0 = X 0 :=
  rfl

/-- Step recurrence $X_{n + 1}^{\langle p, q \rangle} =
\Delta^{\langle p, q \rangle}(X_n^{\langle p, q \rangle})$. -/
theorem genHypPoly_succ (p q n : ℕ) :
    genHypPoly R p q (n + 1) = deltaOp R p q (genHypPoly R p q n) :=
  Function.iterate_succ_apply' (deltaOp R p q) n (X 0)

/-- At $n = 0$, $Y_0^{\langle p, q \rangle}(x, y) = y$. -/
@[simp, grind =]
theorem genHypPolyY_zero (p q : ℕ) : genHypPolyY R p q 0 = X 1 :=
  rfl

/-- Step recurrence $Y_{n + 1}^{\langle p, q \rangle} =
\Delta^{\langle p, q \rangle}(Y_n^{\langle p, q \rangle})$. -/
theorem genHypPolyY_succ (p q n : ℕ) :
    genHypPolyY R p q (n + 1) = deltaOp R p q (genHypPolyY R p q n) :=
  Function.iterate_succ_apply' (deltaOp R p q) n (X 1)

/-- Coefficient ring homomorphisms preserve `GenHyperbolic.genHypPoly`. -/
theorem genHypPoly_map {S : Type*} [CommSemiring S] (φ : R →+* S) (p q n : ℕ) :
    MvPolynomial.map φ (genHypPoly R p q n) = genHypPoly S p q n := by
  induction n with
  | zero => simp
  | succ n ih => rw [genHypPoly_succ, genHypPoly_succ, ← deltaOp_map, ih]

/-- Coefficient ring homomorphisms preserve `GenHyperbolic.genHypPolyY`. -/
theorem genHypPolyY_map {S : Type*} [CommSemiring S] (φ : R →+* S) (p q n : ℕ) :
    MvPolynomial.map φ (genHypPolyY R p q n) = genHypPolyY S p q n := by
  induction n with
  | zero => simp
  | succ n ih => rw [genHypPolyY_succ, genHypPolyY_succ, ← deltaOp_map, ih]

end GenHypPolyLemmas

/-- Every `genHypPoly R p q n` is the canonical image of the universal natural-number polynomial
`genHypPoly ℕ p q n`. -/
theorem genHypPoly_eq_map_nat (R : Type*) [CommSemiring R] (p q n : ℕ) :
    genHypPoly R p q n = MvPolynomial.map (algebraMap ℕ R) (genHypPoly ℕ p q n) :=
  (genHypPoly_map (algebraMap ℕ R) p q n).symm

/-- Every `genHypPolyY R p q n` is the canonical image of the universal natural-number polynomial
`genHypPolyY ℕ p q n`. -/
theorem genHypPolyY_eq_map_nat (R : Type*) [CommSemiring R] (p q n : ℕ) :
    genHypPolyY R p q n = MvPolynomial.map (algebraMap ℕ R) (genHypPolyY ℕ p q n) :=
  (genHypPolyY_map (algebraMap ℕ R) p q n).symm

section OrderedCoeff

variable {R : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]

/-- All coefficients of $X_n^{\langle p, q \rangle}(x, y)$ over an ordered commutative semiring are
non-negative. -/
theorem genHypPoly_coeff_nonneg (p q n : ℕ) (m : Fin 2 →₀ ℕ) :
    0 ≤ (genHypPoly R p q n).coeff m := by
  rw [genHypPoly_eq_map_nat R, MvPolynomial.coeff_map, eq_natCast]
  exact Nat.cast_nonneg _

/-- All coefficients of $Y_n^{\langle p, q \rangle}(x, y)$ over an ordered commutative semiring are
non-negative. -/
theorem genHypPolyY_coeff_nonneg (p q n : ℕ) (m : Fin 2 →₀ ℕ) :
    0 ≤ (genHypPolyY R p q n).coeff m := by
  rw [genHypPolyY_eq_map_nat R, MvPolynomial.coeff_map, eq_natCast]
  exact Nat.cast_nonneg _

end OrderedCoeff

/-! ### Degenerate cases, variable symmetry, and explicit special regimes -/

private lemma iterate_zero_of_apply_zero {α : Type*} [Zero α] (f : α → α) (hf : f 0 = 0)
    (k : ℕ) : f^[k] 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, hf]

section PropertiesAndSpecialCases

variable {R : Type*} [CommSemiring R]

private lemma iterate_deltaOp_one_pow_X_one (q m : ℕ) :
    (deltaOp R 1 q)^[m + 1] (X 1 ^ m) = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : deltaOp R 1 q (X 1 ^ (m + 1)) = (m + 1 : ℕ) • X 1 ^ m := by
      simp [nsmul_eq_mul]
    have hsmul : ∀ (c : ℕ) (k : ℕ) (g : MvPolynomial (Fin 2) R),
        (deltaOp R 1 q)^[k] (c • g) = c • (deltaOp R 1 q)^[k] g := by
      intro c k
      induction k with
      | zero => intro g; rfl
      | succ k ihk =>
        intro g
        rw [Function.iterate_succ_apply', ihk, map_nsmul, Function.iterate_succ_apply']
    rw [Function.iterate_succ_apply, hstep, hsmul, ih, smul_zero]

/-- Degenerate regime $q = 1$: for all $n \ge 2$, $X_n^{\langle p, 1 \rangle}(x, y) = 0$. -/
theorem genHypPoly_eq_zero_of_q_eq_one (p : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    genHypPoly R p 1 n = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [genHypPoly_def, Function.iterate_add_apply]
  have h2 : (deltaOp R p 1)^[2] (X 0) = 0 := by simp [Function.iterate_succ_apply']
  rw [h2]
  exact iterate_zero_of_apply_zero (deltaOp R p 1) (map_zero _) k

/-- Degenerate regime $p = 1$: when $1 \le q$ and $q + 1 \le n$,
$X_n^{\langle 1, q \rangle}(x, y) = 0$. -/
theorem genHypPoly_eq_zero_of_p_eq_one {q n : ℕ} (hq : 1 ≤ q) (hn : q + 1 ≤ n) :
    genHypPoly R 1 q n = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hq
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [genHypPoly_def, Function.iterate_add_apply, Function.iterate_succ_apply, deltaOp_X_zero,
    Nat.add_sub_cancel, iterate_deltaOp_one_pow_X_one]
  exact iterate_zero_of_apply_zero (deltaOp R 1 (m + 1)) (map_zero _) k

/-- Variable-parameter symmetry $Y_n^{\langle p, q \rangle}(x, y) =
X_n^{\langle q, p \rangle}(y, x)$ expressed via `MvPolynomial.rename (Equiv.swap 0 1)`. -/
theorem genHypPolyY_eq_rename_swap (p q n : ℕ) :
    genHypPolyY R p q n = rename (Equiv.swap 0 1) (genHypPoly R q p n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [genHypPolyY_succ, genHypPoly_succ, ih, deltaOp_rename_swap]

/-- Evaluation form of $Y_n^{\langle p, q \rangle}(a, b) = X_n^{\langle q, p \rangle}(b, a)$ in any
commutative $R$-algebra $S$. -/
theorem aeval_genHypPolyY {S : Type*} [CommSemiring S] [Algebra R S] (p q n : ℕ) (a b : S) :
    aeval ![a, b] (genHypPolyY R p q n) = aeval ![b, a] (genHypPoly R q p n) := by
  rw [genHypPolyY_eq_rename_swap, aeval_rename]
  congr 1
  ext i
  fin_cases i <;> simp

/-- Explicit value $X_1^{\langle p, q \rangle}(x, y) = y^{q - 1}$. -/
theorem genHypPoly_one (p q : ℕ) :
    genHypPoly R p q 1 = X 1 ^ (q - 1) := by
  rw [genHypPoly_succ, genHypPoly_zero, deltaOp_X_zero]

/-- Explicit value $X_2^{\langle p, q \rangle}(x, y) = (q - 1) x^{p - 1} y^{q - 2}$. -/
theorem genHypPoly_two (p q : ℕ) :
    genHypPoly R p q 2 =
      ((q - 1 : ℕ) : MvPolynomial (Fin 2) R) * X 0 ^ (p - 1) * X 1 ^ (q - 2) := by
  rw [genHypPoly_succ, genHypPoly_one, deltaOp_apply, pderiv_pow, pderiv_pow]
  have hsub : q - 1 - 1 = q - 2 := Nat.sub_sub q 1 1
  simp only [pderiv_X_self, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), mul_one, mul_zero,
    add_zero, hsub]
  ring

/-- Explicit value $X_3^{\langle p, q \rangle}(x, y) =
(q - 1) x^{p - 2} y^{q - 3} ((q - 2) x^p + (p - 1) y^q)$ for $2 \le p$ and $3 \le q$. -/
theorem genHypPoly_three {p q : ℕ} (hp : 2 ≤ p) (hq : 3 ≤ q) :
    genHypPoly R p q 3 =
      ((q - 1 : ℕ) : MvPolynomial (Fin 2) R) * X 0 ^ (p - 2) * X 1 ^ (q - 3) *
        (((q - 2 : ℕ) : MvPolynomial (Fin 2) R) * X 0 ^ p +
          ((p - 1 : ℕ) : MvPolynomial (Fin 2) R) * X 1 ^ q) := by
  rw [genHypPoly_succ, genHypPoly_two, deltaOp_apply]
  have hp1 : p - 1 - 1 = p - 2 := Nat.sub_sub p 1 1
  have hq2 : q - 2 - 1 = q - 3 := Nat.sub_sub q 2 1
  have hx1 : (X 0 : MvPolynomial (Fin 2) R) ^ (p - 1) = X 0 * X 0 ^ (p - 2) := by
    rw [← pow_succ']; congr 1; omega
  have hx2 : (X 0 : MvPolynomial (Fin 2) R) ^ p = X 0 ^ 2 * X 0 ^ (p - 2) := by
    rw [← pow_add]; congr 1; omega
  have hy1 : (X 1 : MvPolynomial (Fin 2) R) ^ (q - 2) = X 1 * X 1 ^ (q - 3) := by
    rw [← pow_succ']; congr 1; omega
  have hy2 : (X 1 : MvPolynomial (Fin 2) R) ^ (q - 1) = X 1 ^ 2 * X 1 ^ (q - 3) := by
    rw [← pow_add]; congr 1; omega
  have hy3 : (X 1 : MvPolynomial (Fin 2) R) ^ q = X 1 ^ 3 * X 1 ^ (q - 3) := by
    rw [← pow_add]; congr 1; omega
  simp only [Derivation.leibniz, pderiv_pow, pderiv_X_self,
    pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Derivation.map_natCast, add_zero, zero_add, mul_zero, mul_one, smul_eq_mul, hp1, hq2]
  rw [hx1, hx2, hy1, hy2, hy3]
  ring

private lemma pderiv_ofNat_eq_zero (i : Fin 2) (n : ℕ) [n.AtLeastTwo] :
    pderiv i (ofNat(n) : MvPolynomial (Fin 2) R) = 0 := by
  rw [← Nat.cast_ofNat (R := MvPolynomial (Fin 2) R), Derivation.map_natCast]

/-- Even-index parity formula for $(2, 2)$-hyperbolic polynomials:
$X_{2n}^{\langle 2, 2 \rangle}(x, y) = x$. -/
theorem genHypPoly_two_two_even (n : ℕ) :
    genHypPoly R 2 2 (2 * n) = X 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, genHypPoly_succ, genHypPoly_succ, ih, deltaOp_X_zero, pow_one, deltaOp_X_one,
      pow_one]

/-- Odd-index parity formula for $(2, 2)$-hyperbolic polynomials:
$X_{2n + 1}^{\langle 2, 2 \rangle}(x, y) = y$. -/
theorem genHypPoly_two_two_odd (n : ℕ) :
    genHypPoly R 2 2 (2 * n + 1) = X 1 := by
  rw [genHypPoly_succ, genHypPoly_two_two_even, deltaOp_X_zero, pow_one]

/-- Dixon–Schett polynomial $X_0^{\langle 3, 3 \rangle}(x, y) = x$. -/
theorem genHypPoly_three_three_zero :
    genHypPoly R 3 3 0 = X 0 :=
  rfl

/-- Dixon–Schett polynomial $X_1^{\langle 3, 3 \rangle}(x, y) = y^2$. -/
theorem genHypPoly_three_three_one :
    genHypPoly R 3 3 1 = X 1 ^ 2 := by
  simpa using genHypPoly_one (R := R) 3 3

/-- Dixon–Schett polynomial $X_2^{\langle 3, 3 \rangle}(x, y) = 2 x^2 y$. -/
theorem genHypPoly_three_three_two :
    genHypPoly R 3 3 2 = 2 * X 0 ^ 2 * X 1 := by
  simpa using genHypPoly_two (R := R) 3 3

/-- Dixon–Schett polynomial $X_3^{\langle 3, 3 \rangle}(x, y) = 2 x (x^3 + 2 y^3)$. -/
theorem genHypPoly_three_three_three :
    genHypPoly R 3 3 3 = 2 * X 0 * (X 0 ^ 3 + 2 * X 1 ^ 3) := by
  rw [genHypPoly_three (by decide : 2 ≤ 3) (by decide : 3 ≤ 3)]
  norm_num

/-- Dixon–Schett polynomial $X_4^{\langle 3, 3 \rangle}(x, y) = 4 y^2 (5 x^3 + y^3)$. -/
theorem genHypPoly_three_three_four :
    genHypPoly R 3 3 4 = 4 * X 1 ^ 2 * (5 * X 0 ^ 3 + X 1 ^ 3) := by
  rw [genHypPoly_succ, genHypPoly_three_three_three, deltaOp_apply]
  simp only [Derivation.leibniz, map_add, pderiv_pow, pderiv_X_self,
    pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
    pderiv_ofNat_eq_zero, add_zero, zero_add, mul_zero, mul_one, smul_eq_mul]
  norm_num
  ring

/-- Dixon–Schett polynomial $X_5^{\langle 3, 3 \rangle}(x, y) = 40 x^2 y (x^3 + 2 y^3)$. -/
theorem genHypPoly_three_three_five :
    genHypPoly R 3 3 5 = 40 * X 0 ^ 2 * X 1 * (X 0 ^ 3 + 2 * X 1 ^ 3) := by
  rw [genHypPoly_succ, genHypPoly_three_three_four, deltaOp_apply]
  simp only [Derivation.leibniz, map_add, pderiv_pow, pderiv_X_self,
    pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
    pderiv_ofNat_eq_zero, add_zero, zero_add, mul_zero, mul_one, smul_eq_mul]
  norm_num
  ring

/-- Index-shift identity $X_{n + 1}^{\langle p, 2 \rangle}(x, y) =
X_n^{\langle 2, p \rangle}(y, x)$ expressed via `MvPolynomial.rename (Equiv.swap 0 1)`. -/
theorem genHypPoly_q_eq_two_succ (p n : ℕ) :
    genHypPoly R p 2 (n + 1) = rename (Equiv.swap 0 1) (genHypPoly R 2 p n) := by
  rw [genHypPoly_def, Function.iterate_succ_apply, deltaOp_X_zero, pow_one, ← genHypPolyY_def,
    genHypPolyY_eq_rename_swap]

/-- Evaluation form of $X_{n + 1}^{\langle p, 2 \rangle}(a, b) =
X_n^{\langle 2, p \rangle}(b, a)$ in any commutative $R$-algebra $S$. -/
theorem aeval_genHypPoly_q_eq_two_succ {S : Type*} [CommSemiring S] [Algebra R S]
    (p n : ℕ) (a b : S) :
    aeval ![a, b] (genHypPoly R p 2 (n + 1)) = aeval ![b, a] (genHypPoly R 2 p n) := by
  rw [genHypPoly_q_eq_two_succ, ← genHypPolyY_eq_rename_swap, aeval_genHypPolyY]

end PropertiesAndSpecialCases

/-! ### Formal exponential generating functions and the generalised Lamé curve -/

private lemma iterate_derivation_add {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    (D : Derivation R A A) (n : ℕ) (a b : A) :
    D^[n] (a + b) = D^[n] a + D^[n] b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_add, Function.iterate_succ_apply',
      Function.iterate_succ_apply']

private lemma iterate_derivation_mul {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    (D : Derivation R A A) (n : ℕ) (a b : A) :
    D^[n] (a * b) =
      ∑ ij ∈ Finset.antidiagonal n, (n.choose ij.1 : A) * (D^[ij.1] a * D^[ij.2] b) := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  dsimp only
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    have hterm : ∀ k ∈ Finset.range (n + 1),
        D ((n.choose k : A) * (D^[k] a * D^[n - k] b)) =
          (n.choose k : A) * (D^[k + 1] a * D^[n - k] b) +
            (n.choose k : A) * (D^[k] a * D^[n + 1 - k] b) := by
      intro k hk
      have hsub : (n - k).succ = n + 1 - k := by
        have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        omega
      rw [D.leibniz, D.map_natCast, smul_zero, add_zero, D.leibniz, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, ← Function.iterate_succ_apply' D k a,
        ← Function.iterate_succ_apply' D (n - k) b, hsub]
      change (n.choose k : A) * (D^[k] a * D^[n + 1 - k] b + D^[n - k] b * D^[k + 1] a) = _
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ (fun k ↦ (n.choose k : A) * (D^[k + 1] a * D^[n - k] b)) n,
      Nat.choose_self, Nat.sub_self]
    rw [Finset.sum_range_succ' (fun k ↦ (n.choose k : A) * (D^[k] a * D^[n + 1 - k] b)) n]
    rw [Finset.sum_range_succ'
      (fun k ↦ ((n + 1).choose k : A) * (D^[k] a * D^[n + 1 - k] b)) (n + 1)]
    rw [Finset.sum_range_succ
      (fun k ↦ ((n + 1).choose (k + 1) : A) * (D^[k + 1] a * D^[n + 1 - (k + 1)] b)) n]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Function.iterate_zero_apply,
      Nat.sub_zero, Nat.choose_self, Nat.sub_self]
    have hsum :
        ∑ k ∈ Finset.range n, (n.choose k : A) * (D^[k + 1] a * D^[n - k] b) +
            ∑ k ∈ Finset.range n,
              (n.choose (k + 1) : A) * (D^[k + 1] a * D^[n + 1 - (k + 1)] b) =
          ∑ k ∈ Finset.range n,
            ((n + 1).choose (k + 1) : A) * (D^[k + 1] a * D^[n + 1 - (k + 1)] b) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hsub : n + 1 - (k + 1) = n - k := Nat.succ_sub_succ_eq_sub n k
      rw [hsub, Nat.choose_succ_succ, Nat.cast_add]
      ring
    calc
      (∑ x ∈ Finset.range n, (n.choose x : A) * (D^[x + 1] a * D^[n - x] b) + D^[n + 1] a * b) +
          (∑ k ∈ Finset.range n,
              (n.choose (k + 1) : A) * (D^[k + 1] a * D^[n + 1 - (k + 1)] b) +
            a * D^[n + 1] b) =
        (∑ k ∈ Finset.range n, (n.choose k : A) * (D^[k + 1] a * D^[n - k] b) +
            ∑ k ∈ Finset.range n,
              (n.choose (k + 1) : A) * (D^[k + 1] a * D^[n + 1 - (k + 1)] b)) +
          D^[n + 1] a * b + a * D^[n + 1] b := by ring
      _ = (∑ k ∈ Finset.range n,
              ((n + 1).choose (k + 1) : A) * (D^[k + 1] a * D^[n + 1 - (k + 1)] b) +
            D^[n + 1] a * b) + a * D^[n + 1] b := by
        rw [hsum]

/-- The formal Taylor exponential generating series homomorphism
$h \mapsto \sum_{n = 0}^{\infty} \frac{1}{n!} (\Delta^{\langle p, q \rangle})^n(h)\, X^n$ from
`MvPolynomial (Fin 2) R` into `PowerSeries (MvPolynomial (Fin 2) R)`. -/
noncomputable def deltaEgfHom (R : Type*) [CommRing R] [Algebra ℚ R] (p q : ℕ) :
    MvPolynomial (Fin 2) R →+* PowerSeries (MvPolynomial (Fin 2) R) where
  toFun h := PowerSeries.mk fun n ↦
    algebraMap ℚ R (Nat.factorial n : ℚ)⁻¹ • (deltaOp R p q)^[n] h
  map_one' := by
    refine PowerSeries.ext fun n ↦ ?_
    rcases n with _ | n
    · simp
    · rw [PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero n), PowerSeries.coeff_mk,
        Function.iterate_succ_apply, Derivation.map_one_eq_zero,
        iterate_zero_of_apply_zero (deltaOp R p q) (map_zero _) n, smul_zero]
  map_mul' a b := by
    refine PowerSeries.ext fun n ↦ ?_
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul, iterate_derivation_mul, smul_eq_C_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, smul_eq_C_mul, smul_eq_C_mul]
    have hij_eq : ij.1 + ij.2 = n := Finset.mem_antidiagonal.mp hij
    have hchoose :
        C (algebraMap ℚ R (Nat.factorial n : ℚ)⁻¹) * (n.choose ij.1 : MvPolynomial (Fin 2) R) =
          C (algebraMap ℚ R (Nat.factorial ij.1 : ℚ)⁻¹) *
            C (algebraMap ℚ R (Nat.factorial ij.2 : ℚ)⁻¹) := by
      rw [← map_natCast C (n.choose ij.1), ← map_mul, ← map_mul]
      congr 1
      rw [← map_natCast (algebraMap ℚ R) (n.choose ij.1), ← map_mul, ← map_mul]
      congr 1
      have hi_le : ij.1 ≤ n := hij_eq ▸ Nat.le_add_right ij.1 ij.2
      have hsub : n - ij.1 = ij.2 := by omega
      have hfac_n : (Nat.factorial n : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hfac_i : (Nat.factorial ij.1 : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ij.1)
      have hfac_j : (Nat.factorial ij.2 : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ij.2)
      have hchoose_q :
          (n.choose ij.1 : ℚ) * (Nat.factorial ij.1 : ℚ) * (Nat.factorial ij.2 : ℚ) =
            (Nat.factorial n : ℚ) := by
        exact_mod_cast (hsub ▸ Nat.choose_mul_factorial_mul_factorial hi_le)
      field_simp
      linear_combination hchoose_q
    linear_combination (deltaOp R p q)^[ij.1] a * (deltaOp R p q)^[ij.2] b * hchoose
  map_zero' := by
    refine PowerSeries.ext fun n ↦ ?_
    rw [PowerSeries.coeff_mk, map_zero,
      iterate_zero_of_apply_zero (deltaOp R p q) (map_zero _) n, smul_zero]
  map_add' a b := by
    refine PowerSeries.ext fun n ↦ ?_
    rw [PowerSeries.coeff_mk, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      iterate_derivation_add, smul_add]

/-- The formal exponential generating function
$\mathscr{X}^{\langle p, q \rangle}(t; x, y) =
\sum_{n = 0}^{\infty} X_n^{\langle p, q \rangle}(x, y) \frac{t^n}{n!}$
in `PowerSeries (MvPolynomial (Fin 2) R)`. -/
noncomputable def genHypEGF (R : Type*) [CommRing R] [Algebra ℚ R] (p q : ℕ) :
    PowerSeries (MvPolynomial (Fin 2) R) :=
  PowerSeries.mk fun n ↦ algebraMap ℚ R (Nat.factorial n : ℚ)⁻¹ • genHypPoly R p q n

/-- The companion formal exponential generating function
$\mathscr{Y}^{\langle p, q \rangle}(t; x, y) =
\sum_{n = 0}^{\infty} Y_n^{\langle p, q \rangle}(x, y) \frac{t^n}{n!}$
in `PowerSeries (MvPolynomial (Fin 2) R)`. -/
noncomputable def genHypYEGF (R : Type*) [CommRing R] [Algebra ℚ R] (p q : ℕ) :
    PowerSeries (MvPolynomial (Fin 2) R) :=
  PowerSeries.mk fun n ↦ algebraMap ℚ R (Nat.factorial n : ℚ)⁻¹ • genHypPolyY R p q n

/-- Definitional unfolding of `GenHyperbolic.genHypEGF`. -/
theorem genHypEGF_def (R : Type*) [CommRing R] [Algebra ℚ R] (p q : ℕ) :
    genHypEGF R p q =
      PowerSeries.mk fun n ↦ algebraMap ℚ R (Nat.factorial n : ℚ)⁻¹ • genHypPoly R p q n :=
  rfl

/-- Definitional unfolding of `GenHyperbolic.genHypYEGF`. -/
theorem genHypYEGF_def (R : Type*) [CommRing R] [Algebra ℚ R] (p q : ℕ) :
    genHypYEGF R p q =
      PowerSeries.mk fun n ↦ algebraMap ℚ R (Nat.factorial n : ℚ)⁻¹ • genHypPolyY R p q n :=
  rfl

section ExponentialGeneratingFunction

open scoped PowerSeries

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Definitional unfolding of `GenHyperbolic.deltaEgfHom` on a polynomial `h`. -/
theorem deltaEgfHom_def (p q : ℕ) (h : MvPolynomial (Fin 2) R) :
    deltaEgfHom R p q h =
      PowerSeries.mk fun n ↦ algebraMap ℚ R (Nat.factorial n : ℚ)⁻¹ • (deltaOp R p q)^[n] h :=
  rfl

/-- The `n`-th coefficient of `deltaEgfHom R p q h` is
$(n!)^{-1} (\Delta^{\langle p, q \rangle})^n h$. -/
@[simp, grind =]
theorem coeff_deltaEgfHom (p q n : ℕ) (h : MvPolynomial (Fin 2) R) :
    PowerSeries.coeff n (deltaEgfHom R p q h) =
      algebraMap ℚ R (Nat.factorial n : ℚ)⁻¹ • (deltaOp R p q)^[n] h := by
  rw [deltaEgfHom_def, PowerSeries.coeff_mk]

/-- The constant coefficient of `deltaEgfHom R p q h` is `h`. -/
@[simp, grind =]
theorem constantCoeff_deltaEgfHom (p q : ℕ) (h : MvPolynomial (Fin 2) R) :
    PowerSeries.constantCoeff (deltaEgfHom R p q h) = h := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_deltaEgfHom]
  simp

/-- Formal differentiation intertwines `deltaEgfHom R p q` with `deltaOp R p q`:
$\frac{d}{dX}(\Phi_{\Delta}(h)) = \Phi_{\Delta}(\Delta(h))$. -/
theorem derivative_deltaEgfHom (p q : ℕ) (h : MvPolynomial (Fin 2) R) :
    d⁄dX (deltaEgfHom R p q h) = deltaEgfHom R p q (deltaOp R p q h) := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [PowerSeries.coeff_derivative, coeff_deltaEgfHom, coeff_deltaEgfHom,
    Function.iterate_succ_apply, smul_eq_C_mul, smul_eq_C_mul]
  have hcast : (n + 1 : MvPolynomial (Fin 2) R) = C (algebraMap ℚ R (n + 1 : ℚ)) := by
    rw [map_add, map_natCast, map_one, map_add, map_natCast, map_one]
  have hfac :
      C (algebraMap ℚ R (Nat.factorial (n + 1) : ℚ)⁻¹) * (n + 1 : MvPolynomial (Fin 2) R) =
        C (algebraMap ℚ R (Nat.factorial n : ℚ)⁻¹) := by
    rw [hcast, ← map_mul, ← map_mul]
    congr 1
    have hn1 : (n : ℚ) + 1 ≠ 0 := by positivity
    have hfn : (Nat.factorial n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
    field_simp
  linear_combination (deltaOp R p q)^[n] (deltaOp R p q h) * hfac

/-- If $\Delta^{\langle p, q \rangle}(h) = 0$, then `deltaEgfHom R p q h` is the constant power
series `PowerSeries.C h`. -/
theorem deltaEgfHom_eq_C_of_deltaOp_eq_zero {p q : ℕ} {h : MvPolynomial (Fin 2) R}
    (hh : deltaOp R p q h = 0) :
    deltaEgfHom R p q h = PowerSeries.C h := by
  refine PowerSeries.ext fun n ↦ ?_
  rcases n with _ | n
  · simp
  · rw [coeff_deltaEgfHom, PowerSeries.coeff_succ_C, Function.iterate_succ_apply, hh,
      iterate_zero_of_apply_zero (deltaOp R p q) (map_zero _) n, smul_zero]

/-- The `n`-th coefficient of `genHypEGF R p q` is $(n!)^{-1} X_n^{\langle p, q \rangle}(x, y)$. -/
@[simp, grind =]
theorem coeff_genHypEGF (p q n : ℕ) :
    PowerSeries.coeff n (genHypEGF R p q) =
      algebraMap ℚ R (Nat.factorial n : ℚ)⁻¹ • genHypPoly R p q n :=
  PowerSeries.coeff_mk n _

/-- The `n`-th coefficient of `genHypYEGF R p q` is $(n!)^{-1} Y_n^{\langle p, q \rangle}(x, y)$. -/
@[simp, grind =]
theorem coeff_genHypYEGF (p q n : ℕ) :
    PowerSeries.coeff n (genHypYEGF R p q) =
      algebraMap ℚ R (Nat.factorial n : ℚ)⁻¹ • genHypPolyY R p q n :=
  PowerSeries.coeff_mk n _

/-- The constant coefficient of `genHypEGF R p q` is `X 0`. -/
@[simp, grind =]
theorem constantCoeff_genHypEGF (p q : ℕ) :
    PowerSeries.constantCoeff (genHypEGF R p q) = X 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_genHypEGF]
  simp

/-- The constant coefficient of `genHypYEGF R p q` is `X 1`. -/
@[simp, grind =]
theorem constantCoeff_genHypYEGF (p q : ℕ) :
    PowerSeries.constantCoeff (genHypYEGF R p q) = X 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_genHypYEGF]
  simp

/-- `genHypEGF R p q` is the image of `X 0` under `deltaEgfHom R p q`. -/
theorem deltaEgfHom_X_zero (p q : ℕ) :
    deltaEgfHom R p q (X 0) = genHypEGF R p q :=
  rfl

/-- `genHypYEGF R p q` is the image of `X 1` under `deltaEgfHom R p q`. -/
theorem deltaEgfHom_X_one (p q : ℕ) :
    deltaEgfHom R p q (X 1) = genHypYEGF R p q :=
  rfl

/-- Symmetry $\mathscr{Y}^{\langle p, q \rangle}(t; x, y) =
\mathscr{X}^{\langle q, p \rangle}(t; y, x)$ as formal power series over
`MvPolynomial (Fin 2) R`. -/
theorem genHypYEGF_eq_map_rename_swap (p q : ℕ) :
    genHypYEGF R p q =
      PowerSeries.map (rename (Equiv.swap 0 1)).toRingHom (genHypEGF R q p) := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [coeff_genHypYEGF, PowerSeries.coeff_map, coeff_genHypEGF, genHypPolyY_eq_rename_swap]
  exact (map_smul (rename (Equiv.swap (0 : Fin 2) 1)) _ _).symm

/-- First ODE for the exponential generating functions:
$\frac{d}{dX} \mathscr{X}^{\langle p, q \rangle} = (\mathscr{Y}^{\langle p, q \rangle})^{q - 1}$. -/
theorem derivative_genHypEGF (p q : ℕ) :
    d⁄dX (genHypEGF R p q) = (genHypYEGF R p q) ^ (q - 1) := by
  rw [← deltaEgfHom_X_zero, derivative_deltaEgfHom, deltaOp_X_zero, map_pow, deltaEgfHom_X_one]

/-- Second ODE for the exponential generating functions:
$\frac{d}{dX} \mathscr{Y}^{\langle p, q \rangle} = (\mathscr{X}^{\langle p, q \rangle})^{p - 1}$. -/
theorem derivative_genHypYEGF (p q : ℕ) :
    d⁄dX (genHypYEGF R p q) = (genHypEGF R p q) ^ (p - 1) := by
  rw [← deltaEgfHom_X_one, derivative_deltaEgfHom, deltaOp_X_one, map_pow, deltaEgfHom_X_zero]

/-- Generalised Lamé curve conservation law for the formal exponential generating functions:
$q (\mathscr{X}^{\langle p, q \rangle})^p - p (\mathscr{Y}^{\langle p, q \rangle})^q =
q x^p - p y^q$. -/
theorem genHypEGF_curve (p q : ℕ) :
    (q : PowerSeries (MvPolynomial (Fin 2) R)) * (genHypEGF R p q) ^ p -
        (p : PowerSeries (MvPolynomial (Fin 2) R)) * (genHypYEGF R p q) ^ q =
      PowerSeries.C ((q : MvPolynomial (Fin 2) R) * X 0 ^ p -
        (p : MvPolynomial (Fin 2) R) * X 1 ^ q) := by
  have hconst : deltaOp R p q
      ((q : MvPolynomial (Fin 2) R) * X 0 ^ p - (p : MvPolynomial (Fin 2) R) * X 1 ^ q) = 0 := by
    rw [map_sub, deltaOp_apply, deltaOp_apply]
    simp only [Derivation.leibniz, Derivation.map_natCast, pderiv_pow, pderiv_X_self,
      pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
      add_zero, zero_add, mul_zero, mul_one, smul_eq_mul]
    ring
  calc
    (q : PowerSeries (MvPolynomial (Fin 2) R)) * (genHypEGF R p q) ^ p -
        (p : PowerSeries (MvPolynomial (Fin 2) R)) * (genHypYEGF R p q) ^ q =
      deltaEgfHom R p q
        ((q : MvPolynomial (Fin 2) R) * X 0 ^ p - (p : MvPolynomial (Fin 2) R) * X 1 ^ q) := by
      simp [← deltaEgfHom_X_zero, ← deltaEgfHom_X_one]
    _ = PowerSeries.C ((q : MvPolynomial (Fin 2) R) * X 0 ^ p -
        (p : MvPolynomial (Fin 2) R) * X 1 ^ q) :=
      deltaEgfHom_eq_C_of_deltaOp_eq_zero hconst

end ExponentialGeneratingFunction

end GenHyperbolic

end Papers.arxiv_2610_37931
