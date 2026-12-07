module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Telveenus, "Permutation Polynomials over
   Z_n and T-quaternion Rings", arXiv:2608.09136 (v2), https://arxiv.org/abs/2608.09136.
   Original paper copyright (c) 2026 A. Telveenus, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5,
   Disclaimer of Warranties and Limitation of Liability). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author or
   licensors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Data.Nat.Totient
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Papers.arxiv_2608_09136.Defs

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Quaternion.NormForm

/-!
# Quaternions and T-Quaternion Rings over Commutative Rings

This module formalizes Section 1 and Section 2 of A. Telveenus, *"Permutation Polynomials over
$\mathbb{Z}_n$ and T-quaternion Rings"* (`arXiv:2608.09136v2`, lines 57–158):

1. **Pure unit quaternion powers and invertibility in $\mathbb{H}[R]$**: $u^2 = -1$ and $u^4 = 1$
   for pure imaginary quaternions of norm-square $1$, the unit criterion
   $q \in U(\mathbb{H}[R]) \iff \|q\|^2 \in U(R)$ with explicit norm-conjugate inverse, the
   opposite-oriented quaternion ring $\mathbb{H}[R]^{\mathrm{op}}$ and its canonical $R$-algebra
   isomorphism `Quaternion.starAe`, the $2 \times 2$ matrix power formula for $q = w + u$ with
   $\|u\|^2 = 1$, the finite-ring unit characterization via positive-exponent torsion and
   $4 \times 4$ right-multiplication recurrence matrix, and $|U(\mathbb{H}[\mathbb{Z}_{2^t}])| =
   \varphi(|\mathbb{H}[\mathbb{Z}_{2^t}]|)$.
2. **Commutativity in $\mathbb{H}[R]$ and subring vs. ideal structure of $\mathcal{S}_R$**:
   characterization of $PQ = QP$ by vanishing imaginary cross-products when $2 \in R$ is
   left-regular, commutativity of the T-quaternion subring $\mathcal{S}_R$, and proof that
   $\mathcal{S}_R$ is neither a left, right, nor two-sided ideal of $\mathbb{H}[R]$ whenever $R$ is
   nontrivial.
3. **Field criterion and unit-group cardinalities of $\mathcal{S}_{\mathbb{Z}_n}$**: complete
   characterization of when $\mathcal{S}_{\mathbb{Z}_n}$ is a field, exact unit counts at inert,
   split, and ramified primes ($n = 2, 3$), unconditional proof of the prime-power reduction
   conjecture $|U(\mathcal{S}_{\mathbb{Z}_{p^e}})| = p^{2(e - 1)} |U(\mathcal{S}_{\mathbb{Z}_p})|$,
   and unconditional proofs of the prime-factorization product formula and its corollaries for
   $n = 2^s 3^t$ and products of split primes $p_r > 3$.

## Main declarations

- `TQuaternion.natCard_quaternion`, `TQuaternion.sq_eq_neg_one_of_re_eq_zero_of_normSq_eq_one`,
  `TQuaternion.pow_four_eq_one_of_re_eq_zero_of_normSq_eq_one`,
  `TQuaternion.im_sq_eq_neg_one_of_normSq_im_eq_one`,
  `TQuaternion.im_pow_four_eq_one_of_normSq_im_eq_one`,
  `TQuaternion.isUnit_quaternion_iff_isUnit_normSq`: pure unit identities and norm-unit criterion.
- `TQuaternion.op_basis_orientation`, `TQuaternion.nonempty_algEquiv_mop`,
  `TQuaternion.nonempty_ringEquiv_mop`, `TQuaternion.pureUnitPowMatrix`,
  `TQuaternion.pow_eq_pureUnitPowMatrix_mulVec`,
  `TQuaternion.exists_ne_pow_pureUnitPowMatrix_of_unbound_scalar`: opposite-orientation isomorphism
  and $2 \times 2$ pure-unit power matrix recurrence.
- `TQuaternion.isUnit_iff_exists_pow_eq_one`, `TQuaternion.setOf_isUnit_eq_setOf_exists_pow_eq_one`,
  `TQuaternion.quatPowMatrix`, `TQuaternion.quatPowVec`, `TQuaternion.pow_eq_quatPowVec`,
  `TQuaternion.natCard_units_quaternion_zmod_two_pow`: finite-ring unit torsion, $4 \times 4$
  recurrence, and $|U(\mathbb{H}[\mathbb{Z}_{2^t}])|$.
- `TQuaternion.commute_of_im_cross_eq`,
  `TQuaternion.mul_eq_mul_iff_im_cross_eq_of_isLeftRegular_two`,
  `TQuaternion.mul_eq_mul_iff_im_cross_eq`, `TQuaternion.commute_and_im_cross_ne_zmod_two`,
  `TQuaternion.tQuaternionSubring_mul_comm`, `TQuaternion.not_leftIdeal_tQuaternionSubring`,
  `TQuaternion.not_rightIdeal_tQuaternionSubring`,
  `TQuaternion.not_exists_ideal_coe_eq_tQuaternionSubring`,
  `TQuaternion.not_exists_twoSidedIdeal_coe_eq_tQuaternionSubring`: commutativity and non-ideal
  structure.
- `TQuaternion.isField_zmod_iff`, `TQuaternion.splitRingEquiv`,
  `TQuaternion.natCard_units_zmod_two`, `TQuaternion.natCard_units_zmod_three`,
  `TQuaternion.natCard_units_zmod_prime_of_not_isSquare`,
  `TQuaternion.natCard_units_zmod_prime_of_isSquare`, `TQuaternion.zmodPrimePowEquiv`,
  `TQuaternion.tQuaternionZModPrimePowEquiv`, `TQuaternion.isUnit_zmod_prime_pow_iff`,
  `TQuaternion.natCard_units_zmod_prime_pow`, `TQuaternion.natCard_units_zmod_prod_prime_pow`,
  `TQuaternion.natCard_units_zmod_eq_prod_primeFactors`,
  `TQuaternion.natCard_units_zmod_two_pow_mul_three_pow`,
  `TQuaternion.natCard_units_zmod_eq_totient_sq`: field criterion, prime-power unit reduction, and
  factorization formulas.

## Source correspondence

- Section 1 (`T-quaternions.tex`, line 66):
  `TQuaternion.sq_eq_neg_one_of_re_eq_zero_of_normSq_eq_one`,
  `TQuaternion.pow_four_eq_one_of_re_eq_zero_of_normSq_eq_one`,
  `TQuaternion.im_sq_eq_neg_one_of_normSq_im_eq_one`,
  `TQuaternion.im_pow_four_eq_one_of_normSq_im_eq_one`.
- Section 2, Proposition 1–Theorem 4 (`\label{t1}`, lines 71–124):
  `TQuaternion.isUnit_quaternion_iff_isUnit_normSq`, `TQuaternion.mul_inv_normSq_smul_star`,
  `TQuaternion.inv_normSq_smul_star_mul`, `TQuaternion.op_basis_orientation`,
  `TQuaternion.nonempty_algEquiv_mop`, `TQuaternion.nonempty_ringEquiv_mop`,
  `TQuaternion.pureUnitPowMatrix`, `TQuaternion.pow_eq_pureUnitPowMatrix_mulVec`,
  `TQuaternion.isUnit_iff_exists_pow_eq_one`, `TQuaternion.setOf_isUnit_eq_setOf_exists_pow_eq_one`,
  `TQuaternion.quatPowMatrix`, `TQuaternion.quatPowVec`, `TQuaternion.quatPowVec_one`,
  `TQuaternion.quatPowVec_sub_one`, `TQuaternion.pow_eq_quatPowVec`.
- Section 2, Propositions 5–7 (`\label{rd21}`, lines 125–135):
  `TQuaternion.natCard_units_quaternion_zmod_two_pow`, `TQuaternion.commute_of_im_cross_eq`,
  `TQuaternion.mul_eq_mul_iff_im_cross_eq_of_isLeftRegular_two`,
  `TQuaternion.mul_eq_mul_iff_im_cross_eq`, `TQuaternion.tQuaternionSubring_mul_comm`,
  `TQuaternion.not_leftIdeal_tQuaternionSubring`, `TQuaternion.not_rightIdeal_tQuaternionSubring`,
  `TQuaternion.not_exists_ideal_coe_eq_tQuaternionSubring`,
  `TQuaternion.not_exists_twoSidedIdeal_coe_eq_tQuaternionSubring`.
- Section 2, Theorem 8–Corollary 12 (`\label{rd22}`–`\label{rd24}`, lines 136–158):
  `TQuaternion.isField_zmod_iff`, `TQuaternion.natCard_units_zmod_prime_of_not_isSquare`,
  `TQuaternion.natCard_units_zmod_prime_of_isSquare`, `TQuaternion.natCard_units_zmod_prime_pow`,
  `TQuaternion.natCard_units_zmod_prod_prime_pow`,
  `TQuaternion.natCard_units_zmod_eq_prod_primeFactors`,
  `TQuaternion.natCard_units_zmod_two_pow_mul_three_pow`,
  `TQuaternion.natCard_units_zmod_eq_totient_sq`.
-/

@[expose] public section

open scoped Quaternion
open Finset MulOpposite

namespace Papers.«arxiv_2608_09136»

namespace TQuaternion

section FiniteAndCard

private instance instFiniteQuaternion {R : Type*} [Zero R] [One R] [Neg R] [Finite R] :
    Finite ℍ[R] :=
  Finite.of_equiv (R × R × R × R) (Quaternion.equivProd R).symm

/-- Over any carrier `R` equipped with `0`, `1`, and `-`, `Nat.card ℍ[R] = Nat.card R ^ 4`. -/
@[simp]
theorem natCard_quaternion (R : Type*) [Zero R] [One R] [Neg R] :
    Nat.card ℍ[R] = Nat.card R ^ 4 := by
  rw [Nat.card_congr (Quaternion.equivProd R)]
  simp only [Nat.card_prod]
  ring

end FiniteAndCard

section PureUnitAndUnits

variable {R : Type*} [CommRing R]

/-- Over any commutative ring $R$, a pure imaginary quaternion $u \in \mathbb{H}[R]$
($u.\mathrm{re} = 0$) with norm-square $1$ satisfies $u^2 = -1$. -/
theorem sq_eq_neg_one_of_re_eq_zero_of_normSq_eq_one {u : ℍ[R]} (hre : u.re = 0)
    (hn : Quaternion.normSq u = 1) : u ^ 2 = -1 := by
  have him : u.im = u := by simpa [hre] using u.re_add_im
  rw [← him, Quaternion.im_sq, him, hn, Quaternion.coe_one]

/-- Over any commutative ring $R$, a pure imaginary quaternion $u \in \mathbb{H}[R]$
($u.\mathrm{re} = 0$) with norm-square $1$ satisfies $u^4 = 1$. -/
theorem pow_four_eq_one_of_re_eq_zero_of_normSq_eq_one {u : ℍ[R]} (hre : u.re = 0)
    (hn : Quaternion.normSq u = 1) : u ^ 4 = 1 := by
  have h2 := sq_eq_neg_one_of_re_eq_zero_of_normSq_eq_one hre hn
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h2, neg_one_sq]

/-- If the imaginary part $u = q.\mathrm{im}$ of $q \in \mathbb{H}[R]$ has norm-square $1$, then
$u^2 = -1$. -/
theorem im_sq_eq_neg_one_of_normSq_im_eq_one {q : ℍ[R]} (hn : Quaternion.normSq q.im = 1) :
    q.im ^ 2 = -1 :=
  sq_eq_neg_one_of_re_eq_zero_of_normSq_eq_one (Quaternion.re_im q) hn

/-- If the imaginary part $u = q.\mathrm{im}$ of $q \in \mathbb{H}[R]$ has norm-square $1$, then
$u^4 = 1$. -/
theorem im_pow_four_eq_one_of_normSq_im_eq_one {q : ℍ[R]} (hn : Quaternion.normSq q.im = 1) :
    q.im ^ 4 = 1 :=
  pow_four_eq_one_of_re_eq_zero_of_normSq_eq_one (Quaternion.re_im q) hn

/-- Over any commutative ring $R$, a quaternion $q \in \mathbb{H}[R]$ is invertible in
$\mathbb{H}[R]$ if and only if its norm-square `Quaternion.normSq q` is invertible in $R$. -/
theorem isUnit_quaternion_iff_isUnit_normSq (q : ℍ[R]) :
    IsUnit q ↔ IsUnit (Quaternion.normSq q) := by
  rw [Quaternion.normSq_eq_normForm, QuaternionAlgebra.isUnit_iff_normForm_isUnit]

/-- Right inverse identity $q \cdot (\|q\|^{-2} q^*) = 1$ in $\mathbb{H}[R]$ when
$\|q\|^2 = u \in R^\times$. -/
theorem mul_inv_normSq_smul_star (q : ℍ[R]) {u : Rˣ} (hu : (u : R) = Quaternion.normSq q) :
    q * ((u⁻¹ : Rˣ) • star q) = 1 := by
  rw [Units.smul_def, Algebra.mul_smul_comm, Quaternion.self_mul_star, ← hu, Quaternion.smul_coe,
    Units.inv_mul, Quaternion.coe_one]

/-- Left inverse identity $(\|q\|^{-2} q^*) \cdot q = 1$ in $\mathbb{H}[R]$ when
$\|q\|^2 = u \in R^\times$. -/
theorem inv_normSq_smul_star_mul (q : ℍ[R]) {u : Rˣ} (hu : (u : R) = Quaternion.normSq q) :
    ((u⁻¹ : Rˣ) • star q) * q = 1 := by
  rw [Units.smul_def, Algebra.smul_mul_assoc, Quaternion.star_mul_self, ← hu, Quaternion.smul_coe,
    Units.inv_mul, Quaternion.coe_one]

end PureUnitAndUnits

section OppositeOrientation

variable {R : Type*} [CommRing R]

/-- In the opposite quaternion ring $\mathbb{H}[R]^{\mathrm{op}}$, the standard imaginary basis
elements $i^{\mathrm{op}}, j^{\mathrm{op}}, k^{\mathrm{op}}$ square to $-1$ and multiply with the
reversed orientation ($i^{\mathrm{op}} j^{\mathrm{op}} = -k^{\mathrm{op}}$,
$j^{\mathrm{op}} i^{\mathrm{op}} = k^{\mathrm{op}}$, etc.). -/
theorem op_basis_orientation :
    let i : ℍ[R]ᵐᵒᵖ := op ⟨0, 1, 0, 0⟩
    let j : ℍ[R]ᵐᵒᵖ := op ⟨0, 0, 1, 0⟩
    let k : ℍ[R]ᵐᵒᵖ := op ⟨0, 0, 0, 1⟩
    i ^ 2 = -1 ∧ j ^ 2 = -1 ∧ k ^ 2 = -1 ∧
      i * j = -k ∧ j * k = -i ∧ k * i = -j ∧
      j * i = k ∧ k * j = i ∧ i * k = j := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [sq, ← op_mul, ← op_neg, ← op_one] <;>
    congr 1 <;>
    ext <;> simp

variable (R) in
/-- Existence of an $R$-algebra isomorphism $\mathbb{H}[R] \simeq_R \mathbb{H}[R]^{\mathrm{op}}$
between the quaternion algebra and its opposite-oriented quaternion algebra (witnessed by
`Quaternion.starAe`). -/
theorem nonempty_algEquiv_mop : Nonempty (ℍ[R] ≃ₐ[R] ℍ[R]ᵐᵒᵖ) :=
  ⟨Quaternion.starAe⟩

variable (R) in
/-- Existence of a ring isomorphism $\mathbb{H}[R] \simeq+* \mathbb{H}[R]^{\mathrm{op}}$ between the
quaternion ring and its opposite-oriented quaternion ring. -/
theorem nonempty_ringEquiv_mop : Nonempty (ℍ[R] ≃+* ℍ[R]ᵐᵒᵖ) :=
  ⟨Quaternion.starAe.toRingEquiv⟩

end OppositeOrientation

section PureUnitPowMatrix

variable {R : Type*} [CommRing R]

/-- The $2 \times 2$ transition matrix $\begin{pmatrix} w & -1 \\ 1 & w \end{pmatrix}$ governing
powers of $q = w + u \in \mathbb{H}[R]$ when $u = q.\mathrm{im}$ has norm-square $1$. -/
def pureUnitPowMatrix (w : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![w, -1], ![1, w]]

/-- Definitional unfolding of `TQuaternion.pureUnitPowMatrix`. -/
theorem pureUnitPowMatrix_def (w : R) :
    pureUnitPowMatrix w = Matrix.of ![![w, -1], ![1, w]] := rfl

/-- `(0, 0)`-entry of `TQuaternion.pureUnitPowMatrix`. -/
@[simp] theorem pureUnitPowMatrix_apply_zero_zero (w : R) : pureUnitPowMatrix w 0 0 = w := rfl

/-- `(0, 1)`-entry of `TQuaternion.pureUnitPowMatrix`. -/
@[simp] theorem pureUnitPowMatrix_apply_zero_one (w : R) : pureUnitPowMatrix w 0 1 = -1 := rfl

/-- `(1, 0)`-entry of `TQuaternion.pureUnitPowMatrix`. -/
@[simp] theorem pureUnitPowMatrix_apply_one_zero (w : R) : pureUnitPowMatrix w 1 0 = 1 := rfl

/-- `(1, 1)`-entry of `TQuaternion.pureUnitPowMatrix`. -/
@[simp] theorem pureUnitPowMatrix_apply_one_one (w : R) : pureUnitPowMatrix w 1 1 = w := rfl

/-- For $q = w + u \in \mathbb{H}[R]$ with $w = q.\mathrm{re}$, $u = q.\mathrm{im}$, and
$\|u\|^2 = 1$, every positive power $q^n$ ($n \ge 1$) equals $q_n + q_n' u$ where
$(q_n, q_n')^\top = \begin{pmatrix} w & -1 \\ 1 & w \end{pmatrix}^{n - 1} (w, 1)^\top$. -/
theorem pow_eq_pureUnitPowMatrix_mulVec {q : ℍ[R]} (hu : Quaternion.normSq q.im = 1)
    {n : ℕ} (hn : 0 < n) :
    let v := (pureUnitPowMatrix q.re ^ (n - 1)).mulVec ![q.re, 1]
    q ^ n = (v 0 : ℍ[R]) + v 1 • q.im := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  clear hn
  have hu2 : q.im ^ 2 = -1 := im_sq_eq_neg_one_of_normSq_im_eq_one hu
  have hq : q = (q.re : ℍ[R]) + q.im := q.re_add_im.symm
  induction m with
  | zero =>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, ← hq]
  | succ m ih =>
    dsimp only at ih ⊢
    rw [Nat.succ_sub_one] at ih ⊢
    set v := (pureUnitPowMatrix q.re ^ m).mulVec ![q.re, 1]
    have hv : (pureUnitPowMatrix q.re ^ (m + 1)).mulVec ![q.re, 1] =
        (pureUnitPowMatrix q.re).mulVec v := by
      rw [pow_succ', Matrix.mulVec_mulVec]
    rw [hv, pow_succ', ih]
    nth_rw 1 [hq]
    have hv0 : ((pureUnitPowMatrix q.re).mulVec v) 0 = q.re * v 0 - v 1 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    have hv1 : ((pureUnitPowMatrix q.re).mulVec v) 1 = v 0 + q.re * v 1 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hv0, hv1]
    calc ((q.re : ℍ[R]) + q.im) * ((v 0 : ℍ[R]) + v 1 • q.im)
        = (q.re : ℍ[R]) * (v 0 : ℍ[R]) + (q.re : ℍ[R]) * (v 1 • q.im) +
            q.im * (v 0 : ℍ[R]) + q.im * (v 1 • q.im) := by
          rw [mul_add, add_mul, add_mul]
          abel
      _ = ((q.re * v 0 : R) : ℍ[R]) + (q.re * v 1) • q.im +
            v 0 • q.im + v 1 • (q.im ^ 2) := by
          rw [← Quaternion.coe_mul, Quaternion.coe_mul_eq_smul, smul_smul,
            Quaternion.mul_coe_eq_smul, Algebra.mul_smul_comm, ← sq]
      _ = ((q.re * v 0 - v 1 : R) : ℍ[R]) + (v 0 + q.re * v 1) • q.im := by
          rw [hu2, smul_neg, ← Quaternion.coe_one, Quaternion.smul_coe, mul_one,
            Quaternion.coe_sub, add_smul]
          abel

/-- Counterexample over $\mathbb{Z}$ demonstrating that replacing $q.\mathrm{re}$ by an independent
scalar $a$ in the $2 \times 2$ matrix formula fails already at $q = i$, $a = 1$, $n = 1$. -/
theorem exists_ne_pow_pureUnitPowMatrix_of_unbound_scalar :
    ∃ (q : ℍ[ℤ]) (a : ℤ) (n : ℕ),
      Quaternion.normSq q.im = 1 ∧ 0 < n ∧
        let v := (pureUnitPowMatrix a ^ (n - 1)).mulVec ![a, 1]
        q ^ n ≠ (v 0 : ℍ[ℤ]) + v 1 • q.im := by
  refine ⟨⟨0, 1, 0, 0⟩, 1, 1, ?_, Nat.one_pos, ?_⟩
  · simp [Quaternion.normSq_def']
  · intro v h
    have hre := congrArg QuaternionAlgebra.re h
    simp [v] at hre

end PureUnitPowMatrix

section FiniteUnitsAndRecurrence

/-- Over a finite commutative ring $R$, an element $q \in \mathbb{H}[R]$ is a unit if and only if
$q^s = 1$ for some positive integer $s$. -/
theorem isUnit_iff_exists_pow_eq_one {R : Type*} [CommRing R] [Finite R] (q : ℍ[R]) :
    IsUnit q ↔ ∃ s : ℕ, 0 < s ∧ q ^ s = 1 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨u, rfl⟩
    refine ⟨orderOf u, orderOf_pos u, ?_⟩
    rw [← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one]
  · rintro ⟨s, hs, hpow⟩
    refine ⟨⟨q, q ^ (s - 1), ?_, ?_⟩, rfl⟩
    · rw [← pow_succ', Nat.sub_add_cancel hs, hpow]
    · rw [← pow_succ, Nat.sub_add_cancel hs, hpow]

/-- Set-equality form of `TQuaternion.isUnit_iff_exists_pow_eq_one` over a finite commutative
ring. -/
theorem setOf_isUnit_eq_setOf_exists_pow_eq_one (R : Type*) [CommRing R] [Finite R] :
    {q : ℍ[R] | IsUnit q} = {q : ℍ[R] | ∃ s : ℕ, 0 < s ∧ q ^ s = 1} :=
  Set.ext isUnit_iff_exists_pow_eq_one

variable {R : Type*} [CommRing R]

/-- The $4 \times 4$ right-multiplication matrix representing $r \mapsto r \cdot q$ in the standard
basis $(1, i, j, k)$ of $\mathbb{H}[R]$. -/
def quatPowMatrix (q : ℍ[R]) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of ![![q.re, -q.imI, -q.imJ, -q.imK],
    ![q.imI, q.re, q.imK, -q.imJ],
    ![q.imJ, -q.imK, q.re, q.imI],
    ![q.imK, q.imJ, -q.imI, q.re]]

/-- Definitional unfolding of `TQuaternion.quatPowMatrix`. -/
theorem quatPowMatrix_def (q : ℍ[R]) :
    quatPowMatrix q =
      Matrix.of ![![q.re, -q.imI, -q.imJ, -q.imK],
        ![q.imI, q.re, q.imK, -q.imJ],
        ![q.imJ, -q.imK, q.re, q.imI],
        ![q.imK, q.imJ, -q.imI, q.re]] := rfl

/-- Coordinate vector sequence $(q_s, q_s', q_s'', q_s''')^\top \in R^4$ for $q^s \in \mathbb{H}[R]$
defined recursively via `TQuaternion.quatPowMatrix`. -/
def quatPowVec (q : ℍ[R]) : ℕ → Fin 4 → R
  | 0 => ![1, 0, 0, 0]
  | s + 1 => (quatPowMatrix q).mulVec (quatPowVec q s)

/-- Base vector `quatPowVec q 0 = ![1, 0, 0, 0]`. -/
@[simp] theorem quatPowVec_zero (q : ℍ[R]) : quatPowVec q 0 = ![1, 0, 0, 0] := rfl

/-- Step recurrence `quatPowVec q (s + 1) = (quatPowMatrix q).mulVec (quatPowVec q s)`. -/
@[simp]
theorem quatPowVec_succ (q : ℍ[R]) (s : ℕ) :
    quatPowVec q (s + 1) = (quatPowMatrix q).mulVec (quatPowVec q s) := rfl

/-- Initial condition at $s = 1$: `quatPowVec q 1 = ![q.re, q.imI, q.imJ, q.imK]`. -/
theorem quatPowVec_one (q : ℍ[R]) : quatPowVec q 1 = ![q.re, q.imI, q.imJ, q.imK] := by
  ext i; fin_cases i <;> simp [quatPowMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- One-step recurrence `quatPowVec q s = (quatPowMatrix q).mulVec (quatPowVec q (s - 1))` for
$s > 1$. -/
theorem quatPowVec_sub_one (q : ℍ[R]) {s : ℕ} (hs : 1 < s) :
    quatPowVec q s = (quatPowMatrix q).mulVec (quatPowVec q (s - 1)) := by
  conv_lhs => rw [← Nat.sub_add_cancel (Nat.one_le_of_lt hs)]
  rfl

/-- For every $q \in \mathbb{H}[R]$ and $s \in \mathbb{N}$, the coordinates of $q^s$ are given by
`quatPowVec q s`. -/
theorem pow_eq_quatPowVec (q : ℍ[R]) (s : ℕ) :
    q ^ s = ⟨quatPowVec q s 0, quatPowVec q s 1, quatPowVec q s 2, quatPowVec q s 3⟩ := by
  induction s with
  | zero => ext <;> simp
  | succ s ih =>
    rw [pow_succ, ih]
    ext <;> simp [quatPowMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

end FiniteUnitsAndRecurrence

section UnitsZModTwoPow

private noncomputable def unitsEquivSubtypeIsUnit (M : Type*) [Monoid M] :
    Mˣ ≃ {x : M // IsUnit x} :=
  Equiv.ofBijective (fun u ↦ ⟨(u : M), u.isUnit⟩)
    ⟨fun _ _ h ↦ Units.ext (congrArg Subtype.val h), fun ⟨_, hx⟩ ↦ ⟨hx.unit, rfl⟩⟩

private lemma isUnit_zmod_two_pow_iff_castHom {t : ℕ} (ht : t ≠ 0) (x : ZMod (2 ^ t)) :
    IsUnit x ↔ ZMod.castHom (dvd_pow_self 2 ht) (ZMod 2) x = 1 := by
  have : NeZero (2 ^ t) := ⟨by positivity⟩
  have hu2 : ∀ y : ZMod 2, IsUnit y ↔ y = 1 := by decide
  rw [← hu2]
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  conv_rhs => rw [← ZMod.natCast_zmod_val x, map_natCast]
  rw [ZMod.isUnit_iff_coprime, ZMod.isUnit_iff_coprime,
    Nat.coprime_pow_right_iff (Nat.pos_of_ne_zero ht)]

private lemma natCard_castHom_eq_one_two_pow {t : ℕ} (ht : t ≠ 0) :
    Nat.card {u : ZMod (2 ^ t) // ZMod.castHom (dvd_pow_self 2 ht) (ZMod 2) u = 1} =
      2 ^ (t - 1) := by
  let φ : ZMod (2 ^ t) →+* ZMod 2 := ZMod.castHom (dvd_pow_self 2 ht) (ZMod 2)
  have hadd1 : ∀ y : ZMod 2, y = 1 ↔ ¬ (y + 1 = 1) := by decide
  have hsub1 : ∀ y : ZMod 2, ¬ (y = 1) ↔ y - 1 = 1 := by decide
  let shift : {u : ZMod (2 ^ t) // φ u = 1} ≃ {u : ZMod (2 ^ t) // ¬ φ u = 1} :=
    { toFun := fun u ↦ ⟨u.1 + 1, by rw [map_add, map_one, ← hadd1]; exact u.2⟩
      invFun := fun u ↦ ⟨u.1 - 1, by rw [map_sub, map_one, ← hsub1]; exact u.2⟩
      left_inv := fun u ↦ Subtype.ext (add_sub_cancel_right u.1 1)
      right_inv := fun u ↦ Subtype.ext (sub_add_cancel u.1 1) }
  have hsum : Nat.card {u : ZMod (2 ^ t) // φ u = 1} +
      Nat.card {u : ZMod (2 ^ t) // ¬ φ u = 1} = 2 ^ t := by
    rw [← Nat.card_sum, Nat.card_congr (Equiv.sumCompl (fun u : ZMod (2 ^ t) ↦ φ u = 1)),
      Nat.card_zmod]
  have hpow : 2 ^ t = 2 * 2 ^ (t - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (Nat.pos_of_ne_zero ht), pow_succ']
  rw [← Nat.card_congr shift] at hsum
  linarith [hsum.trans hpow]

/-- Over $\mathbb{Z}_{2^t}$ ($t \in \mathbb{N}$), the cardinality of the quaternion unit group
$U(\mathbb{H}[\mathbb{Z}_{2^t}])$ equals $\varphi(|\mathbb{H}[\mathbb{Z}_{2^t}]|)$. -/
theorem natCard_units_quaternion_zmod_two_pow (t : ℕ) :
    Nat.card (ℍ[ZMod (2 ^ t)])ˣ = Nat.totient (Nat.card ℍ[ZMod (2 ^ t)]) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [pow_zero, natCard_quaternion, Nat.card_zmod, one_pow, Nat.totient_one]
    have : Subsingleton (ℍ[ZMod 1])ˣ := ⟨fun _ _ ↦ Units.ext (Subsingleton.elim _ _)⟩
    exact Nat.card_unique
  · let φ : ZMod (2 ^ t) →+* ZMod 2 := ZMod.castHom (dvd_pow_self 2 ht) (ZMod 2)
    have hsq2 : ∀ y : ZMod 2, y ^ 2 = y := by decide
    have hunit : ∀ q : ℍ[ZMod (2 ^ t)], IsUnit q ↔ φ (q.re + q.imI + q.imJ + q.imK) = 1 := by
      intro q
      rw [isUnit_quaternion_iff_isUnit_normSq, isUnit_zmod_two_pow_iff_castHom ht,
        Quaternion.normSq_def']
      simp only [φ, map_add, map_pow, hsq2]
    let e : {q : ℍ[ZMod (2 ^ t)] // IsUnit q} ≃
        ZMod (2 ^ t) × ZMod (2 ^ t) × ZMod (2 ^ t) × {u : ZMod (2 ^ t) // φ u = 1} :=
      { toFun := fun q ↦ (q.1.re, q.1.imI, q.1.imJ,
          ⟨q.1.re + q.1.imI + q.1.imJ + q.1.imK, (hunit q.1).mp q.2⟩)
        invFun := fun p ↦ ⟨⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1 - (p.1 + p.2.1 + p.2.2.1)⟩, by
          rw [hunit]; dsimp only
          have heq : p.1 + p.2.1 + p.2.2.1 + (p.2.2.2.1 - (p.1 + p.2.1 + p.2.2.1)) = p.2.2.2.1 :=
            by ring
          rw [heq]; exact p.2.2.2.2⟩
        left_inv := fun q ↦ Subtype.ext (by ext <;> simp)
        right_inv := fun ⟨w, x, y, u⟩ ↦
          Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Subtype.ext (by dsimp only; ring)))) }
    rw [Nat.card_congr (unitsEquivSubtypeIsUnit _), Nat.card_congr e]
    simp only [φ, Nat.card_prod, Nat.card_zmod, natCard_castHom_eq_one_two_pow ht,
      natCard_quaternion, ← pow_mul, mul_comm t 4,
      Nat.totient_prime_pow Nat.prime_two (by omega : 0 < 4 * t)]
    rw [show 2 - 1 = 1 by rfl, mul_one, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add, ← pow_add]
    congr 1; omega

end UnitsZModTwoPow

section CommutativityAndIdeals

variable {R : Type*} [CommRing R]

/-- Over any commutative ring $R$, if two quaternions $P, Q \in \mathbb{H}[R]$ satisfy the three
cross-product equations $y_1 z_2 = z_1 y_2$, $z_1 x_2 = x_1 z_2$, and $x_1 y_2 = y_1 x_2$, then
$PQ = QP$. -/
theorem commute_of_im_cross_eq {P Q : ℍ[R]}
    (hyz : P.imJ * Q.imK = P.imK * Q.imJ)
    (hzx : P.imK * Q.imI = P.imI * Q.imK)
    (hxy : P.imI * Q.imJ = P.imJ * Q.imI) : P * Q = Q * P := by
  ext
  · simp only [Quaternion.re_mul]; ring
  · simp only [Quaternion.imI_mul]; linear_combination 2 * hyz
  · simp only [Quaternion.imJ_mul]; linear_combination 2 * hzx
  · simp only [Quaternion.imK_mul]; linear_combination 2 * hxy

/-- When $2 \in R$ is left-regular, two quaternions $P, Q \in \mathbb{H}[R]$ commute if and only if
$y_1 z_2 = z_1 y_2$, $z_1 x_2 = x_1 z_2$, and $x_1 y_2 = y_1 x_2$. -/
theorem mul_eq_mul_iff_im_cross_eq_of_isLeftRegular_two (h2 : IsLeftRegular (2 : R))
    (P Q : ℍ[R]) :
    P * Q = Q * P ↔
      P.imJ * Q.imK = P.imK * Q.imJ ∧
        P.imK * Q.imI = P.imI * Q.imK ∧
        P.imI * Q.imJ = P.imJ * Q.imI := by
  refine ⟨fun h ↦ ⟨?_, ?_, ?_⟩, fun ⟨hyz, hzx, hxy⟩ ↦ commute_of_im_cross_eq hyz hzx hxy⟩
  · apply sub_eq_zero.mp (h2 ?_)
    have hI := congrArg QuaternionAlgebra.imI h
    simp only [Quaternion.imI_mul] at hI; linear_combination hI
  · apply sub_eq_zero.mp (h2 ?_)
    have hJ := congrArg QuaternionAlgebra.imJ h
    simp only [Quaternion.imJ_mul] at hJ; linear_combination hJ
  · apply sub_eq_zero.mp (h2 ?_)
    have hK := congrArg QuaternionAlgebra.imK h
    simp only [Quaternion.imK_mul] at hK; linear_combination hK

/-- Over a commutative ring $R$ that is either an integral domain of characteristic $\ne 2$ or a
ring in which $2 \in R^\times$, $PQ = QP$ in $\mathbb{H}[R]$ if and only if
$y_1 z_2 = z_1 y_2$, $z_1 x_2 = x_1 z_2$, and $x_1 y_2 = y_1 x_2$. -/
theorem mul_eq_mul_iff_im_cross_eq (hR : (IsDomain R ∧ (2 : R) ≠ 0) ∨ IsUnit (2 : R))
    (P Q : ℍ[R]) :
    P * Q = Q * P ↔
      P.imJ * Q.imK = P.imK * Q.imJ ∧
        P.imK * Q.imI = P.imI * Q.imK ∧
        P.imI * Q.imJ = P.imJ * Q.imI := by
  refine mul_eq_mul_iff_im_cross_eq_of_isLeftRegular_two ?_ P Q
  rcases hR with ⟨hdom, h20⟩ | hu2
  · let _ := hdom; exact fun _ _ hab ↦ mul_left_cancel₀ h20 hab
  · exact hu2.isRegular.left

/-- Characteristic-$2$ integral-domain counterexample on $\mathbb{Z}_2$: $\mathbb{Z}_2$ is an
integral domain, $i = \langle 0, 1, 0, 0 \rangle$ and $j = \langle 0, 0, 1, 0 \rangle$ commute in
$\mathbb{H}[\mathbb{Z}_2]$ ($k = -k$), yet $x_1 y_2 = 1 \ne 0 = y_1 x_2$. -/
theorem commute_and_im_cross_ne_zmod_two :
    IsDomain (ZMod 2) ∧
      let P : ℍ[ZMod 2] := ⟨0, 1, 0, 0⟩
      let Q : ℍ[ZMod 2] := ⟨0, 0, 1, 0⟩
      P * Q = Q * P ∧ P.imI * Q.imJ ≠ P.imJ * Q.imI := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨inferInstance, ?_, by decide⟩
  ext <;> decide

/-- Elements of `TQuaternion.tQuaternionSubring R` commute with each other inside
$\mathbb{H}[R]$. -/
theorem tQuaternionSubring_mul_comm {p q : ℍ[R]} (hp : p ∈ tQuaternionSubring R)
    (hq : q ∈ tQuaternionSubring R) : p * q = q * p := by
  rw [mem_tQuaternionSubring_iff] at hp hq
  refine commute_of_im_cross_eq ?_ ?_ ?_ <;> simp [hp.1, hp.2, hq.1, hq.2]

/-- Over any nontrivial commutative ring $R$, the T-quaternion subring $\mathcal{S}_R$ is not closed
under left multiplication by arbitrary elements of $\mathbb{H}[R]$. -/
theorem not_leftIdeal_tQuaternionSubring [Nontrivial R] :
    ¬ ∀ p q : ℍ[R], q ∈ tQuaternionSubring R → p * q ∈ tQuaternionSubring R := by
  intro h
  have hmem : (⟨0, 1, 0, 0⟩ : ℍ[R]) * 1 ∈ tQuaternionSubring R :=
    h ⟨0, 1, 0, 0⟩ 1 (tQuaternionSubring R).one_mem
  rw [mul_one, mem_tQuaternionSubring_iff] at hmem
  exact one_ne_zero hmem.1

/-- Over any nontrivial commutative ring $R$, the T-quaternion subring $\mathcal{S}_R$ is not closed
under right multiplication by arbitrary elements of $\mathbb{H}[R]$. -/
theorem not_rightIdeal_tQuaternionSubring [Nontrivial R] :
    ¬ ∀ p q : ℍ[R], q ∈ tQuaternionSubring R → q * p ∈ tQuaternionSubring R := by
  intro h
  have hmem : (1 : ℍ[R]) * ⟨0, 1, 0, 0⟩ ∈ tQuaternionSubring R :=
    h ⟨0, 1, 0, 0⟩ 1 (tQuaternionSubring R).one_mem
  rw [one_mul, mem_tQuaternionSubring_iff] at hmem
  exact one_ne_zero hmem.1

/-- Over any nontrivial commutative ring $R$, `tQuaternionSubring R` is not the underlying set of
any left `Ideal ℍ[R]`. -/
theorem not_exists_ideal_coe_eq_tQuaternionSubring [Nontrivial R] :
    ¬ ∃ I : Ideal ℍ[R], (I : Set ℍ[R]) = (tQuaternionSubring R : Set ℍ[R]) := by
  rintro ⟨I, hI⟩
  apply not_leftIdeal_tQuaternionSubring (R := R)
  intro p q hq
  have hqI : q ∈ I := by rw [← SetLike.mem_coe, hI]; exact hq
  have hpqI : p * q ∈ I := I.mul_mem_left p hqI
  rwa [← SetLike.mem_coe, hI] at hpqI

/-- Over any nontrivial commutative ring $R$, `tQuaternionSubring R` is not the underlying set of
any `TwoSidedIdeal ℍ[R]`. -/
theorem not_exists_twoSidedIdeal_coe_eq_tQuaternionSubring [Nontrivial R] :
    ¬ ∃ I : TwoSidedIdeal ℍ[R], (I : Set ℍ[R]) = (tQuaternionSubring R : Set ℍ[R]) := by
  rintro ⟨I, hI⟩
  apply not_leftIdeal_tQuaternionSubring (R := R)
  intro p q hq
  have hqI : q ∈ I := by rw [← SetLike.mem_coe, hI]; exact hq
  have hpqI : p * q ∈ I := I.mul_mem_left p q hqI
  rwa [← SetLike.mem_coe, hI] at hpqI

end CommutativityAndIdeals

section FieldAndPrimeUnits

private lemma mk_natCast_ne_zero {m n : ℕ} (hm0 : 0 < m) (hmn : m < n) :
    (mk (m : ZMod n) 0 : TQuaternion (ZMod n)) ≠ 0 := by
  intro h0
  have hm_eq : (m : ZMod n) = 0 := by simpa using congrArg re h0
  exact absurd (Nat.le_of_dvd hm0 ((ZMod.natCast_eq_zero_iff m n).mp hm_eq)) (by omega)

/-- For every $n \in \mathbb{N}$, the T-quaternion ring $\mathcal{S}_{\mathbb{Z}_n}$ is a field if
and only if $n > 3$, $n$ is prime, and $n - 3$ is not a square in $\mathbb{Z}_n$. -/
theorem isField_zmod_iff (n : ℕ) :
    IsField (TQuaternion (ZMod n)) ↔ 3 < n ∧ n.Prime ∧ ¬ IsSquare ((n : ZMod n) - 3) := by
  refine ⟨fun hf ↦ ?_, fun ⟨hgt, hn, hsq⟩ ↦ ?_⟩
  · let _ : Field (TQuaternion (ZMod n)) := hf.toField
    have hn0 : n ≠ 0 := by
      rintro rfl
      have hne : (mk (2 : ZMod 0) 0 : TQuaternion (ZMod 0)) ≠ 0 :=
        fun h0 ↦ by simpa using congrArg re h0
      have hu := isUnit_mk_iff.mp (isUnit_iff_ne_zero.mpr hne)
      have h4 : (2 : ZMod 0) ^ 2 + 3 * 0 ^ 2 = ((4 : ℕ) : ZMod 0) := by norm_num
      have h41 := ZMod.eq_one_of_isUnit_natCast (h4 ▸ hu)
      omega
    have hn1 : n ≠ 1 := fun h1 ↦ by
      subst h1; exact not_subsingleton (TQuaternion (ZMod 1)) inferInstance
    have : NeZero n := ⟨hn0⟩
    have hprime : n.Prime := by
      by_contra hnp
      obtain ⟨d, ⟨k, hk⟩, hd1, hdn⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hnp
      have hk1 : 1 < k := by nlinarith
      have hkn : k < n := by nlinarith
      have hprod : (mk (d : ZMod n) 0 : TQuaternion (ZMod n)) * mk (k : ZMod n) 0 = 0 := by
        rw [mk_mul_mk]; ext <;> simp [← Nat.cast_mul, ← hk]
      exact mul_ne_zero (mk_natCast_ne_zero (by omega) hdn)
        (mk_natCast_ne_zero (by omega) hkn) hprod
    have hgt : 3 < n := by
      have := hprime.two_le
      by_contra! hle
      rcases (by omega : n = 2 ∨ n = 3) with rfl | rfl
      · have hne : (mk (1 : ZMod 2) 1 : TQuaternion (ZMod 2)) ≠ 0 :=
          fun h0 ↦ by simpa using congrArg re h0
        exact absurd (isUnit_mk_iff.mp (isUnit_iff_ne_zero.mpr hne)) (by decide)
      · have hne : (mk (0 : ZMod 3) 1 : TQuaternion (ZMod 3)) ≠ 0 :=
          fun h0 ↦ by simpa using congrArg imDiag h0
        exact absurd (isUnit_mk_iff.mp (isUnit_iff_ne_zero.mpr hne)) (by decide)
    have hnsq : ¬ IsSquare ((n : ZMod n) - 3) := by
      rintro ⟨r, hr⟩
      have : Fact n.Prime := ⟨hprime⟩
      have hne : (mk r 1 : TQuaternion (ZMod n)) ≠ 0 :=
        fun h0 ↦ by simpa using congrArg imDiag h0
      have hu := isUnit_mk_iff.mp (isUnit_iff_ne_zero.mpr hne)
      have hzero : r ^ 2 + 3 * (1 : ZMod n) ^ 2 = 0 := by rw [sq, ← hr, ZMod.natCast_self]; ring
      exact not_isUnit_zero (hzero ▸ hu)
    exact ⟨hgt, hprime, hnsq⟩
  · have : Fact n.Prime := ⟨hn⟩
    refine ⟨exists_pair_ne _, mul_comm, fun {q} hq0 ↦ ?_⟩
    suffices IsUnit q from this.exists_right_inv
    rw [isUnit_iff, isUnit_iff_ne_zero]
    intro h0
    by_cases him : q.imDiag = 0
    · rw [him] at h0
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
        sq_eq_zero_iff] at h0
      exact hq0 (ext (h0.trans re_zero.symm) (him.trans imDiag_zero.symm))
    · apply hsq
      refine ⟨q.re * q.imDiag⁻¹, ?_⟩
      rw [ZMod.natCast_self, zero_sub]
      field_simp [him]
      linear_combination -h0

private def unitsSubtypeEquivNormSq (R : Type*) [CommRing R] :
    {q : TQuaternion R // IsUnit q} ≃ {p : R × R // IsUnit (p.1 ^ 2 + 3 * p.2 ^ 2)} where
  toFun q := ⟨(q.1.re, q.1.imDiag), isUnit_iff.mp q.2⟩
  invFun p := ⟨mk p.1.1 p.1.2, isUnit_mk_iff.mpr p.2⟩
  left_inv q := Subtype.ext (mk_re_imDiag q.1)
  right_inv _ := Subtype.ext rfl

/-- Cardinality of the unit group $U(\mathcal{S}_{\mathbb{Z}_2})$ is $2$. -/
theorem natCard_units_zmod_two : Nat.card (TQuaternion (ZMod 2))ˣ = 2 := by
  rw [Nat.card_congr (unitsEquivSubtypeIsUnit _), Nat.card_congr (unitsSubtypeEquivNormSq _),
    Nat.card_eq_fintype_card]
  decide

/-- Cardinality of the unit group $U(\mathcal{S}_{\mathbb{Z}_3})$ is $6$. -/
theorem natCard_units_zmod_three : Nat.card (TQuaternion (ZMod 3))ˣ = 6 := by
  rw [Nat.card_congr (unitsEquivSubtypeIsUnit _), Nat.card_congr (unitsSubtypeEquivNormSq _),
    Nat.card_eq_fintype_card]
  decide

/-- For any prime $n$ such that $n - 3$ is not a square in $\mathbb{Z}_n$,
$|U(\mathcal{S}_{\mathbb{Z}_n})| = n^2 - 1$. -/
theorem natCard_units_zmod_prime_of_not_isSquare {n : ℕ} (hn : n.Prime)
    (hsq : ¬ IsSquare ((n : ZMod n) - 3)) :
    Nat.card (TQuaternion (ZMod n))ˣ = n ^ 2 - 1 := by
  have hgt : 3 < n := by
    have := hn.two_le
    by_contra! hle
    rcases (by omega : n = 2 ∨ n = 3) with rfl | rfl
    · exact hsq ⟨1, by decide⟩
    · exact hsq ⟨0, by decide⟩
  let _ : Field (TQuaternion (ZMod n)) := (isField_zmod_iff n).mpr ⟨hgt, hn, hsq⟩ |>.toField
  rw [Nat.card_units, natCard_zmod]

private lemma two_ne_zero_zmod {n : ℕ} (hgt : 3 < n) : (2 : ZMod n) ≠ 0 := by
  have : NeZero n := ⟨by omega⟩
  exact fun h ↦ absurd (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff 2 n).mp h)) (by omega)

private lemma root_neg_three_ne_zero {n : ℕ} (hgt : 3 < n) {r : ZMod n} (hr : r * r = -3) :
    r ≠ 0 := by
  have : NeZero n := ⟨by omega⟩
  rintro rfl
  have h3 : (3 : ZMod n) = 0 := by linear_combination hr
  exact absurd (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff 3 n).mp h3)) (by omega)

/-- Explicit splitting ring isomorphism $\mathcal{S}_{\mathbb{Z}_n} \simeq+*
\mathbb{Z}_n \times \mathbb{Z}_n$ for a prime $n > 3$ given a square root $r \in \mathbb{Z}_n$ of
$-3$, sending $w + a\omega \mapsto (w + ra, w - ra)$. -/
def splitRingEquiv {n : ℕ} [Fact n.Prime] (hgt : 3 < n) {r : ZMod n} (hr : r * r = -3) :
    TQuaternion (ZMod n) ≃+* ZMod n × ZMod n where
  toFun q := (q.re + r * q.imDiag, q.re - r * q.imDiag)
  invFun uv := mk ((uv.1 + uv.2) * 2⁻¹) ((uv.1 - uv.2) * (2 * r)⁻¹)
  left_inv q := by
    have h2 := two_ne_zero_zmod hgt
    have hr0 := root_neg_three_ne_zero hgt hr
    ext
    · simp only [re_mk]; field_simp [h2]; ring
    · simp only [imDiag_mk]; field_simp [h2, hr0]; ring
  right_inv uv := by
    have h2 := two_ne_zero_zmod hgt
    have hr0 := root_neg_three_ne_zero hgt hr
    ext <;> (simp only [re_mk, imDiag_mk]; field_simp [h2, hr0]; ring)
  map_mul' p q := by
    ext
    · simp only [re_mul, imDiag_mul, Prod.fst_mul]; linear_combination -(p.imDiag * q.imDiag) * hr
    · simp only [re_mul, imDiag_mul, Prod.snd_mul]; linear_combination -(p.imDiag * q.imDiag) * hr
  map_add' p q := by ext <;> simp <;> ring

/-- Forward application of `TQuaternion.splitRingEquiv`. -/
@[simp, grind =]
theorem splitRingEquiv_apply {n : ℕ} [Fact n.Prime] (hgt : 3 < n) {r : ZMod n} (hr : r * r = -3)
    (q : TQuaternion (ZMod n)) :
    splitRingEquiv hgt hr q = (q.re + r * q.imDiag, q.re - r * q.imDiag) := rfl

/-- Inverse application of `TQuaternion.splitRingEquiv`. -/
@[simp, grind =]
theorem splitRingEquiv_symm_apply {n : ℕ} [Fact n.Prime] (hgt : 3 < n) {r : ZMod n}
    (hr : r * r = -3) (uv : ZMod n × ZMod n) :
    (splitRingEquiv hgt hr).symm uv =
      mk ((uv.1 + uv.2) * 2⁻¹) ((uv.1 - uv.2) * (2 * r)⁻¹) := rfl

/-- For any prime $n > 3$ such that $n - 3$ is a square in $\mathbb{Z}_n$,
$|U(\mathcal{S}_{\mathbb{Z}_n})| = (n - 1)^2$. -/
theorem natCard_units_zmod_prime_of_isSquare {n : ℕ} (hgt : 3 < n) (hn : n.Prime)
    (hsq : IsSquare ((n : ZMod n) - 3)) :
    Nat.card (TQuaternion (ZMod n))ˣ = (n - 1) ^ 2 := by
  have : Fact n.Prime := ⟨hn⟩
  obtain ⟨r, hr⟩ := hsq
  have hr' : r * r = -3 := by simpa [ZMod.natCast_self] using hr.symm
  rw [Nat.card_congr
      ((Units.mapEquiv (splitRingEquiv hgt hr').toMulEquiv).trans MulEquiv.prodUnits).toEquiv,
    Nat.card_prod, Nat.card_units, Nat.card_zmod, sq]

/-- Ramified prime $n = 2$ witness: $2$ is prime and $2 - 3 \equiv 1^2$ is a square in
$\mathbb{Z}_2$, while $|U(\mathcal{S}_{\mathbb{Z}_2})| = 2 \ne (2 - 1)^2$. -/
theorem isSquare_and_natCard_units_ne_pred_sq_two :
    Nat.Prime 2 ∧ IsSquare ((2 : ZMod 2) - 3) ∧
      Nat.card (TQuaternion (ZMod 2))ˣ ≠ (2 - 1) ^ 2 :=
  ⟨Nat.prime_two, ⟨1, by decide⟩, by rw [natCard_units_zmod_two]; decide⟩

/-- Ramified prime $n = 3$ witness: $3$ is prime and $3 - 3 \equiv 0^2$ is a square in
$\mathbb{Z}_3$, while $|U(\mathcal{S}_{\mathbb{Z}_3})| = 6 \ne (3 - 1)^2$. -/
theorem isSquare_and_natCard_units_ne_pred_sq_three :
    Nat.Prime 3 ∧ IsSquare ((3 : ZMod 3) - 3) ∧
      Nat.card (TQuaternion (ZMod 3))ˣ ≠ (3 - 1) ^ 2 :=
  ⟨Nat.prime_three, ⟨0, by decide⟩, by rw [natCard_units_zmod_three]; decide⟩

end FieldAndPrimeUnits

section PrimePowerAndFactorization

/-- Reduction-fiber bijection $\mathbb{Z}_{p^e} \simeq \mathbb{Z}_p \times \mathrm{Fin}(p^{e - 1})$
splitting $x \in \mathbb{Z}_{p^e}$ into its residue modulo $p$ and quotient
$\lfloor x / p \rfloor$. -/
def zmodPrimePowEquiv {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    ZMod (p ^ e) ≃ ZMod p × Fin (p ^ (e - 1)) where
  toFun x :=
    have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
    (ZMod.castHom (dvd_pow_self p he.ne') (ZMod p) x,
      ⟨x.val / p, Nat.div_lt_of_lt_mul (by
        rw [← pow_succ', Nat.sub_add_cancel he]; exact ZMod.val_lt x)⟩)
  invFun rk := ((rk.1.val + p * rk.2.1 : ℕ) : ZMod (p ^ e))
  left_inv x := by
    have : NeZero p := ⟨hp.ne_zero⟩
    have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
    have hcast : (ZMod.castHom (dvd_pow_self p he.ne') (ZMod p) x).val = x.val % p := by
      conv_lhs => rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.val_natCast]
    dsimp only; rw [hcast, Nat.mod_add_div, ZMod.natCast_zmod_val]
  right_inv := fun ⟨r, k⟩ ↦ by
    have : NeZero p := ⟨hp.ne_zero⟩
    have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
    have hlt : r.val + p * k.1 < p ^ e := by
      have hr : r.val < p := ZMod.val_lt r
      have hk : p * (k.1 + 1) ≤ p ^ e := by
        calc p * (k.1 + 1) ≤ p * p ^ (e - 1) := Nat.mul_le_mul_left p k.2
          _ = p ^ e := by rw [← pow_succ', Nat.sub_add_cancel he]
      linarith
    refine Prod.ext ?_ (Fin.ext ?_)
    · dsimp only
      rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
        ZMod.natCast_zmod_val]
    · dsimp only
      rw [ZMod.val_natCast_of_lt hlt, Nat.add_mul_div_left _ _ hp.pos,
        Nat.div_eq_of_lt (ZMod.val_lt r), zero_add]

/-- First component of `TQuaternion.zmodPrimePowEquiv` is reduction modulo $p$. -/
@[simp]
theorem zmodPrimePowEquiv_fst {p e : ℕ} (hp : p.Prime) (he : 0 < e) (x : ZMod (p ^ e)) :
    (zmodPrimePowEquiv hp he x).1 = ZMod.castHom (dvd_pow_self p he.ne') (ZMod p) x := rfl

/-- Reduction-fiber bijection $\mathcal{S}_{\mathbb{Z}_{p^e}} \simeq \mathcal{S}_{\mathbb{Z}_p}
\times \mathrm{Fin}(p^{e - 1}) \times \mathrm{Fin}(p^{e - 1})$ lifting the mod-$p$ ring
homomorphism `TQuaternion.map (ZMod.castHom ...)`. -/
def tQuaternionZModPrimePowEquiv {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    TQuaternion (ZMod (p ^ e)) ≃
      TQuaternion (ZMod p) × Fin (p ^ (e - 1)) × Fin (p ^ (e - 1)) where
  toFun q :=
    (map (ZMod.castHom (dvd_pow_self p he.ne') (ZMod p)) q,
      (zmodPrimePowEquiv hp he q.re).2,
      (zmodPrimePowEquiv hp he q.imDiag).2)
  invFun t :=
    mk ((zmodPrimePowEquiv hp he).symm (t.1.re, t.2.1))
      ((zmodPrimePowEquiv hp he).symm (t.1.imDiag, t.2.2))
  left_inv q := by
    ext
    · dsimp only
      rw [re_mk, re_map, ← zmodPrimePowEquiv_fst hp he]
      exact (zmodPrimePowEquiv hp he).symm_apply_apply q.re
    · dsimp only
      rw [imDiag_mk, imDiag_map, ← zmodPrimePowEquiv_fst hp he]
      exact (zmodPrimePowEquiv hp he).symm_apply_apply q.imDiag
  right_inv := fun ⟨q₀, k₁, k₂⟩ ↦ by
    have h₁ := (zmodPrimePowEquiv hp he).apply_symm_apply (q₀.re, k₁)
    have h₂ := (zmodPrimePowEquiv hp he).apply_symm_apply (q₀.imDiag, k₂)
    dsimp only; simp only [Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · ext
      · rw [re_map, re_mk, ← zmodPrimePowEquiv_fst hp he]; exact congrArg Prod.fst h₁
      · rw [imDiag_map, imDiag_mk, ← zmodPrimePowEquiv_fst hp he]; exact congrArg Prod.fst h₂
    · rw [re_mk]; exact congrArg Prod.snd h₁
    · rw [imDiag_mk]; exact congrArg Prod.snd h₂

/-- First component of `TQuaternion.tQuaternionZModPrimePowEquiv` is mod-$p$ reduction. -/
@[simp]
theorem tQuaternionZModPrimePowEquiv_fst {p e : ℕ} (hp : p.Prime) (he : 0 < e)
    (q : TQuaternion (ZMod (p ^ e))) :
    (tQuaternionZModPrimePowEquiv hp he q).1 =
      map (ZMod.castHom (dvd_pow_self p he.ne') (ZMod p)) q := rfl

private lemma isUnit_zmod_prime_pow_iff_scalar {p e : ℕ} (hp : p.Prime) (he : 0 < e)
    (x : ZMod (p ^ e)) :
    IsUnit x ↔ IsUnit (ZMod.castHom (dvd_pow_self p he.ne') (ZMod p) x) := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  conv_rhs => rw [← ZMod.natCast_zmod_val x, map_natCast]
  rw [ZMod.isUnit_iff_coprime, ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff he]

/-- A T-quaternion over $\mathbb{Z}_{p^e}$ ($p$ prime, $e > 0$) is a unit if and only if its
reduction modulo $p$ in $\mathcal{S}_{\mathbb{Z}_p}$ is a unit. -/
theorem isUnit_zmod_prime_pow_iff {p e : ℕ} (hp : p.Prime) (he : 0 < e)
    (q : TQuaternion (ZMod (p ^ e))) :
    IsUnit q ↔ IsUnit (map (ZMod.castHom (dvd_pow_self p he.ne') (ZMod p)) q) := by
  let φ := ZMod.castHom (dvd_pow_self p he.ne') (ZMod p)
  rw [isUnit_iff, isUnit_iff, re_map, imDiag_map, isUnit_zmod_prime_pow_iff_scalar hp he]
  have hmap : φ (q.re ^ 2 + 3 * q.imDiag ^ 2) = (φ q.re) ^ 2 + 3 * (φ q.imDiag) ^ 2 := by
    simp [map_ofNat]
  rw [hmap]

/-- Prime-power unit reduction formula: for every prime $p$ and integer $e > 0$,
$|U(\mathcal{S}_{\mathbb{Z}_{p^e}})| = p^{2(e - 1)} |U(\mathcal{S}_{\mathbb{Z}_p})|$. -/
theorem natCard_units_zmod_prime_pow {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    Nat.card (TQuaternion (ZMod (p ^ e)))ˣ =
      p ^ (2 * (e - 1)) * Nat.card (TQuaternion (ZMod p))ˣ := by
  let eFiber : {q : TQuaternion (ZMod (p ^ e)) // IsUnit q} ≃
      {q₀ : TQuaternion (ZMod p) // IsUnit q₀} × Fin (p ^ (e - 1)) × Fin (p ^ (e - 1)) :=
    { toFun := fun q ↦
        (⟨(tQuaternionZModPrimePowEquiv hp he q.1).1,
          (isUnit_zmod_prime_pow_iff hp he q.1).mp q.2⟩,
          (tQuaternionZModPrimePowEquiv hp he q.1).2)
      invFun := fun t ↦
        ⟨(tQuaternionZModPrimePowEquiv hp he).symm (t.1.1, t.2), by
          rw [isUnit_zmod_prime_pow_iff hp he, ← tQuaternionZModPrimePowEquiv_fst hp he,
            (tQuaternionZModPrimePowEquiv hp he).apply_symm_apply]
          exact t.1.2⟩
      left_inv := fun q ↦ Subtype.ext ((tQuaternionZModPrimePowEquiv hp he).symm_apply_apply q.1)
      right_inv := fun ⟨⟨q₀, hq₀⟩, r⟩ ↦ by
        have h := (tQuaternionZModPrimePowEquiv hp he).apply_symm_apply (q₀, r)
        dsimp only; simp only [Prod.mk.injEq]
        exact ⟨Subtype.ext (congrArg Prod.fst h), congrArg Prod.snd h⟩ }
  rw [Nat.card_congr (unitsEquivSubtypeIsUnit _), Nat.card_congr eFiber,
    Nat.card_prod, Nat.card_prod, ← Nat.card_congr (unitsEquivSubtypeIsUnit _),
    Nat.card_fin, two_mul, pow_add]
  ring

private lemma natCard_units_zmod_one : Nat.card (TQuaternion (ZMod 1))ˣ = 1 := by
  have : Subsingleton (TQuaternion (ZMod 1))ˣ := ⟨fun _ _ ↦ Units.ext (Subsingleton.elim _ _)⟩
  exact Nat.card_unique

/-- Multiplicativity of $|U(\mathcal{S}_{\mathbb{Z}_n})|$ across a finite product of pairwise
coprime moduli. -/
theorem natCard_units_zmod_finset_prod {ι : Type*} (s : Finset ι) (m : ι → ℕ)
    (hcop : Set.Pairwise (s : Set ι) (fun i j ↦ Nat.Coprime (m i) (m j))) :
    Nat.card (TQuaternion (ZMod (∏ i ∈ s, m i)))ˣ =
      ∏ i ∈ s, Nat.card (TQuaternion (ZMod (m i)))ˣ := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp only [prod_empty]; exact natCard_units_zmod_one
  | cons a s ha ih =>
    rw [prod_cons, prod_cons]
    have hcop_a : Nat.Coprime (m a) (∏ i ∈ s, m i) :=
      Nat.Coprime.prod_right fun i hi ↦
        hcop (mem_cons_self a s) (mem_cons_of_mem hi) (fun h ↦ ha (h ▸ hi))
    rw [natCard_units_zmod_mul hcop_a, ih (hcop.mono (subset_cons ha))]

/-- Unconditional prime-power product formula for $|U(\mathcal{S}_{\mathbb{Z}_n})|$ over distinct
primes $p_1, \dots, p_l$ with positive exponents $e_1, \dots, e_l$. -/
theorem natCard_units_zmod_prod_prime_pow {l : ℕ} {p e : Fin l → ℕ}
    (hp : ∀ r, (p r).Prime) (he : ∀ r, 0 < e r)
    (hpair : Pairwise (fun r s ↦ p r ≠ p s)) :
    Nat.card (TQuaternion (ZMod (∏ r, p r ^ e r)))ˣ =
      ∏ r, (p r ^ (2 * (e r - 1)) * Nat.card (TQuaternion (ZMod (p r)))ˣ) := by
  rw [natCard_units_zmod_finset_prod univ (fun r ↦ p r ^ e r)]
  · refine prod_congr rfl fun r _ ↦ natCard_units_zmod_prime_pow (hp r) (he r)
  · intro r _ s _ hrs
    exact ((Nat.coprime_primes (hp r) (hp s)).mpr (hpair hrs)).pow (e r) (e s)

/-- Unconditional prime-factorization formula for $|U(\mathcal{S}_{\mathbb{Z}_n})|$ for every
nonzero natural number $n$. -/
theorem natCard_units_zmod_eq_prod_primeFactors {n : ℕ} (hn : n ≠ 0) :
    Nat.card (TQuaternion (ZMod n))ˣ =
      ∏ p ∈ n.primeFactors, (p ^ (2 * (n.factorization p - 1)) *
        Nat.card (TQuaternion (ZMod p))ˣ) := by
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn]
  rw [natCard_units_zmod_finset_prod n.primeFactors (fun p ↦ p ^ n.factorization p)]
  · refine prod_congr rfl fun p hp ↦ ?_
    obtain ⟨hp_prime, hp_dvd, _⟩ := Nat.mem_primeFactors.mp hp
    exact natCard_units_zmod_prime_pow hp_prime (hp_prime.factorization_pos_of_dvd hn hp_dvd)
  · intro p hp q hq hpq
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow _ _

/-- For all integers $s, t \ge 0$ and $n = 2^s 3^t$,
$|U(\mathcal{S}_{\mathbb{Z}_n})| = n \varphi(n)$. -/
theorem natCard_units_zmod_two_pow_mul_three_pow (s t : ℕ) :
    Nat.card (TQuaternion (ZMod (2 ^ s * 3 ^ t)))ˣ =
      (2 ^ s * 3 ^ t) * Nat.totient (2 ^ s * 3 ^ t) := by
  have hcop : Nat.Coprime (2 ^ s) (3 ^ t) := (by decide : Nat.Coprime 2 3).pow s t
  have h2 : Nat.card (TQuaternion (ZMod (2 ^ s)))ˣ = 2 ^ s * Nat.totient (2 ^ s) := by
    rcases eq_or_ne s 0 with rfl | hs
    · rw [pow_zero, Nat.totient_one]; exact natCard_units_zmod_one
    · have hs' : 0 < s := Nat.pos_of_ne_zero hs
      rw [natCard_units_zmod_prime_pow Nat.prime_two hs', natCard_units_zmod_two,
        Nat.totient_prime_pow Nat.prime_two hs', show 2 - 1 = 1 by rfl, mul_one,
        mul_comm (2 ^ _) 2, ← pow_succ', ← pow_add]
      congr 1; omega
  have h3 : Nat.card (TQuaternion (ZMod (3 ^ t)))ˣ = 3 ^ t * Nat.totient (3 ^ t) := by
    rcases eq_or_ne t 0 with rfl | ht
    · rw [pow_zero, Nat.totient_one]; exact natCard_units_zmod_one
    · have ht' : 0 < t := Nat.pos_of_ne_zero ht
      rw [natCard_units_zmod_prime_pow Nat.prime_three ht', natCard_units_zmod_three,
        Nat.totient_prime_pow Nat.prime_three ht', show (6 : ℕ) = 3 * (3 - 1) by rfl,
        ← mul_assoc, ← pow_succ, ← mul_assoc, ← pow_add]
      congr 2; omega
  rw [natCard_units_zmod_mul hcop, Nat.totient_mul hcop, h2, h3]; ring

private lemma totient_finset_prod {ι : Type*} (s : Finset ι) (m : ι → ℕ)
    (hcop : Set.Pairwise (s : Set ι) (fun i j ↦ Nat.Coprime (m i) (m j))) :
    Nat.totient (∏ i ∈ s, m i) = ∏ i ∈ s, Nat.totient (m i) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [prod_cons, prod_cons, Nat.totient_mul, ih (hcop.mono (subset_cons ha))]
    exact Nat.Coprime.prod_right fun i hi ↦
      hcop (mem_cons_self a s) (mem_cons_of_mem hi) (fun h ↦ ha (h ▸ hi))

/-- For strictly increasing primes $3 < p_1 < \dots < p_l$ such that $p_r - 3$ is a square in
$\mathbb{Z}_{p_r}$ for every $r$, $|U(\mathcal{S}_{\mathbb{Z}_n})| = \varphi(n)^2$ where
$n = \prod_{r = 1}^l p_r^{e_r}$. -/
theorem natCard_units_zmod_eq_totient_sq {l : ℕ} {p e : Fin l → ℕ}
    (hp : ∀ r, (p r).Prime) (hgt : ∀ r, 3 < p r) (hmono : StrictMono p)
    (hsq : ∀ r, IsSquare ((p r : ZMod (p r)) - 3)) :
    Nat.card (TQuaternion (ZMod (∏ r, p r ^ e r)))ˣ =
      (Nat.totient (∏ r, p r ^ e r)) ^ 2 := by
  have hcop : Set.Pairwise ((univ : Finset (Fin l)) : Set (Fin l))
      (fun r s ↦ Nat.Coprime (p r ^ e r) (p s ^ e s)) :=
    fun r _ s _ hrs ↦
      ((Nat.coprime_primes (hp r) (hp s)).mpr (hmono.injective.ne hrs)).pow (e r) (e s)
  rw [natCard_units_zmod_finset_prod univ _ hcop, totient_finset_prod univ _ hcop, ← prod_pow]
  refine prod_congr rfl fun r _ ↦ ?_
  rcases eq_or_ne (e r) 0 with hr0 | hr0
  · rw [hr0, pow_zero, Nat.totient_one, one_pow]; exact natCard_units_zmod_one
  · have he_pos : 0 < e r := Nat.pos_of_ne_zero hr0
    rw [natCard_units_zmod_prime_pow (hp r) he_pos,
      natCard_units_zmod_prime_of_isSquare (hgt r) (hp r) (hsq r),
      Nat.totient_prime_pow (hp r) he_pos, mul_pow, ← pow_mul, mul_comm _ 2]

end PrimePowerAndFactorization

end TQuaternion

end Papers.«arxiv_2608_09136»
