module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aranya Chakraborty, Daniel Gottesman,
   "No-Go Theorem on Fault Tolerant Gadgets for Multiple Logical Qubits", arXiv:2602.13395,
   https://arxiv.org/abs/2602.13395, DOI: https://doi.org/10.1103/y14y-7kp3. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.AdjoinRoot
public import Papers.arxiv_2602_13395.CliffordGroup

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis
import TauCeti.NumberTheory.PrimitivePrimeDivisors.Zsigmondy

/-!
# Symplectic Element Orders, Weyl's Formula, Lemmas 2–4, and Appendix A Examples

This module formalizes the finite-field and symplectic-order machinery from §II.C, §III.A, and
Appendix A of Aranya Chakraborty and Daniel Gottesman, *"No-Go Theorem on Fault Tolerant Gadgets
for Multiple Logical Qubits"* (`arXiv:2602.13395`):

* §II.C Example (`main.tex:168-190`): the field $\mathbb{F}_9 \cong \mathbb{F}_3[x]/(x^2 + x + 2)$
  and the explicit cycle of powers $\alpha^1, \dots, \alpha^8 = 1$.
* **Lemma 2 [Zsigmondy's Theorem]** (`main.tex:303-308`): existence of an even-exponent primitive
  prime divisor $p \mid 2^{2k} - 1$ not dividing $2^{2i} - 1$ for any $1 \le i < k$, built directly
  on `TauCeti.exists_prime_dvd_pow_sub_pow`.
* **Lemma 3 [Existence Lemma]** (`main.tex:314-434`): construction of $V, W \in \mathrm{Sp}(2k, 2)$
  of orders $2^k - 1$ (via $\mathbb{F}_{2^k}$) and $2^k + 1$ (via $\mathbb{F}_{2^{2k}}$ and the
  alternating non-degenerate trace form $B(a, b) = \mathrm{Tr}(\theta(a b^{2^k} - a^{2^k} b))$),
  yielding prime-order elements for every prime $p \mid 2^{2k} - 1$.
* **Weyl's Formula & Lemma 4 [Uniqueness Lemma]** (`main.tex:437-457`): exact cardinality
  $|\mathrm{Sp}(2k, 2)| = 2^{k^2} \prod_{i=1}^k (2^{2i} - 1)$ proved by orbit-stabilizer induction
  on hyperbolic pairs, Lagrange divisibility, and non-existence of order-$p$ elements in
  $\mathrm{Sp}(2m, 2)$ for $m < k$. We also record the formalization-note disproof of the $i = 0$
  lower-bound typo in Eqs. (439)/(446)/(454).
* **Appendix A Examples** (`main.tex:855-950`): explicit $4 \times 4$ symplectic matrices $V$
  (order $3$) and $W$ (order $5$), together with the $\mathbb{F}_{16} = \mathbb{F}_2[x]/(x^4+x+1)$
  trace form, symplectic basis $\{1, \alpha^5, \alpha^3, \alpha^4\}$, and multiplication
  verification.

## Main definitions

* `Papers.arxiv_2602_13395.polyF9`, `Papers.arxiv_2602_13395.alphaF9`: §II.C $\mathbb{F}_9$
  example.
* `Papers.arxiv_2602_13395.appendixCp`, `Papers.arxiv_2602_13395.appendixV`,
  `Papers.arxiv_2602_13395.polyF16`, `Papers.arxiv_2602_13395.alphaF16`,
  `Papers.arxiv_2602_13395.appendixTraceFormF16`, `Papers.arxiv_2602_13395.appendixBasisF16`,
  `Papers.arxiv_2602_13395.appendixW`: Appendix A constructions.

## Main results

* `Papers.arxiv_2602_13395.orderOf_alphaF9`: $\mathrm{ord}(\alpha) = 8$ in $\mathbb{F}_9$.
* `Papers.arxiv_2602_13395.exists_zsigmondy_prime_even`: **Lemma 2**.
* `Papers.arxiv_2602_13395.exists_symplectic_order_two_pow_sub_one`,
  `Papers.arxiv_2602_13395.exists_symplectic_order_two_pow_add_one`,
  `Papers.arxiv_2602_13395.exists_symplectic_order_prime_of_dvd`: **Lemma 3**.
* `Papers.arxiv_2602_13395.natCard_symplecticGroup_zmod_two`,
  `Papers.arxiv_2602_13395.orderOf_symplectic_dvd`,
  `Papers.arxiv_2602_13395.not_dvd_orderOf_symplectic_of_lt`: Weyl's formula & **Lemma 4**.
* `Papers.arxiv_2602_13395.natCard_symplecticGroup_zero_index_ne`: Formalization-note disproof of
  the $i = 0$ product bound in Eqs. (439)/(446)/(454).
* `Papers.arxiv_2602_13395.orderOf_appendixV`, `Papers.arxiv_2602_13395.orderOf_appendixW`:
  Appendix A order verifications.
-/

public section

noncomputable section

open Finset Matrix Polynomial
open scoped BigOperators

namespace Papers.arxiv_2602_13395

/-! ### 1. Section II.C Example: `F_9 = F_3[x] / (x^2 + x + 2)` -/

section ExampleF9

/-- Primitive polynomial $f(x) = x^2 + x + 2 \in \mathbb{F}_3[x]$ (§II.C, Eq. (170)). -/
def polyF9 : Polynomial (ZMod 3) := X ^ 2 + X + C 2

/-- `polyF9` is monic of degree `2`. -/
theorem monic_polyF9 : polyF9.Monic := by
  unfold polyF9
  have hdeg : (X + C (2 : ZMod 3)).natDegree < (X ^ 2 : Polynomial (ZMod 3)).natDegree := by
    rw [natDegree_X_pow, natDegree_X_add_C]; omega
  rw [add_assoc]
  exact (monic_X_pow 2).add_of_left (degree_lt_degree hdeg)

/-- `polyF9` has degree `2`. -/
theorem natDegree_polyF9 : polyF9.natDegree = 2 := by
  unfold polyF9
  rw [add_assoc, natDegree_add_eq_left_of_natDegree_lt]
  · exact natDegree_X_pow 2
  · rw [natDegree_X_pow, natDegree_X_add_C]; omega

/-- `polyF9` is irreducible over `ZMod 3` (§II.C, Eq. (170)). -/
theorem irreducible_polyF9 : Irreducible polyF9 := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · rw [natDegree_polyF9]; decide
  · intro x hx
    rw [Polynomial.IsRoot, polyF9] at hx
    simp only [eval_add, eval_pow, eval_X, eval_C] at hx
    revert x hx
    decide

/-- Residue class $\alpha = x \bmod (x^2 + x + 2)$ in $\mathbb{F}_9$ (§II.C, line 172). -/
def alphaF9 : AdjoinRoot polyF9 := AdjoinRoot.root polyF9

private lemma char3_F9 : (3 : AdjoinRoot polyF9) = 0 := by
  have h : AdjoinRoot.of polyF9 (3 : ZMod 3) = 0 := by
    rw [show (3 : ZMod 3) = 0 by decide, map_zero]
  rw [map_ofNat] at h
  exact h

/-- Relation $\alpha^2 = 2\alpha + 1$ in $\mathbb{F}_9$ (§II.C, line 172). -/
theorem alphaF9_sq : alphaF9 ^ 2 = 2 * alphaF9 + 1 := by
  have hroot : Polynomial.eval₂ (AdjoinRoot.of polyF9) alphaF9 (X ^ 2 + X + C 2) = 0 :=
    AdjoinRoot.eval₂_root polyF9
  rw [Polynomial.eval₂_add, Polynomial.eval₂_add, Polynomial.eval₂_pow,
    Polynomial.eval₂_X, Polynomial.eval₂_C, map_ofNat] at hroot
  have h3 := char3_F9
  linear_combination hroot - (alphaF9 + 1) * h3

/-- Explicit powers $\alpha^1, \dots, \alpha^8$ generating $\mathbb{F}_9^\times$
(§II.C, Eq. (180)-(189)). -/
theorem alphaF9_powers :
    alphaF9 ^ 1 = alphaF9 ∧
    alphaF9 ^ 2 = 2 * alphaF9 + 1 ∧
    alphaF9 ^ 3 = 2 * alphaF9 + 2 ∧
    alphaF9 ^ 4 = 2 ∧
    alphaF9 ^ 5 = 2 * alphaF9 ∧
    alphaF9 ^ 6 = alphaF9 + 2 ∧
    alphaF9 ^ 7 = alphaF9 + 1 ∧
    alphaF9 ^ 8 = 1 := by
  have h3 := char3_F9
  have h2 : alphaF9 ^ 2 = 2 * alphaF9 + 1 := alphaF9_sq
  have h3p : alphaF9 ^ 3 = 2 * alphaF9 + 2 := by
    calc alphaF9 ^ 3 = alphaF9 ^ 2 * alphaF9 := by ring
      _ = (2 * alphaF9 + 1) * alphaF9 := by rw [h2]
      _ = 2 * alphaF9 ^ 2 + alphaF9 := by ring
      _ = 2 * (2 * alphaF9 + 1) + alphaF9 := by rw [h2]
      _ = 2 * alphaF9 + 2 + 3 * alphaF9 := by ring
      _ = 2 * alphaF9 + 2 := by rw [h3, zero_mul, add_zero]
  have h4 : alphaF9 ^ 4 = 2 := by
    calc alphaF9 ^ 4 = alphaF9 ^ 3 * alphaF9 := by ring
      _ = (2 * alphaF9 + 2) * alphaF9 := by rw [h3p]
      _ = 2 * alphaF9 ^ 2 + 2 * alphaF9 := by ring
      _ = 2 * (2 * alphaF9 + 1) + 2 * alphaF9 := by rw [h2]
      _ = 2 + 2 * 3 * alphaF9 := by ring
      _ = 2 := by rw [h3]; ring
  have h5 : alphaF9 ^ 5 = 2 * alphaF9 := by rw [pow_succ, h4]
  have h6 : alphaF9 ^ 6 = alphaF9 + 2 := by
    calc alphaF9 ^ 6 = alphaF9 ^ 5 * alphaF9 := by ring
      _ = 2 * alphaF9 ^ 2 := by rw [h5]; ring
      _ = 2 * (2 * alphaF9 + 1) := by rw [h2]
      _ = alphaF9 + 2 + 3 * alphaF9 := by ring
      _ = alphaF9 + 2 := by rw [h3]; ring
  have h7 : alphaF9 ^ 7 = alphaF9 + 1 := by
    calc alphaF9 ^ 7 = alphaF9 ^ 6 * alphaF9 := by ring
      _ = (alphaF9 + 2) * alphaF9 := by rw [h6]
      _ = alphaF9 ^ 2 + 2 * alphaF9 := by ring
      _ = (2 * alphaF9 + 1) + 2 * alphaF9 := by rw [h2]
      _ = alphaF9 + 1 + 3 * alphaF9 := by ring
      _ = alphaF9 + 1 := by rw [h3]; ring
  have h8 : alphaF9 ^ 8 = 1 := by
    calc alphaF9 ^ 8 = alphaF9 ^ 7 * alphaF9 := by ring
      _ = (alphaF9 + 1) * alphaF9 := by rw [h7]
      _ = alphaF9 ^ 2 + alphaF9 := by ring
      _ = (2 * alphaF9 + 1) + alphaF9 := by rw [h2]
      _ = 1 + 3 * alphaF9 := by ring
      _ = 1 := by rw [h3]; ring
  exact ⟨pow_one _, h2, h3p, h4, h5, h6, h7, h8⟩

/-- Uniqueness of representation $a_0 + a_1 \alpha$ in $\mathbb{F}_9$ (§II.C, Eq. (174)). -/
theorem existsUnique_F9_linear_comb (x : AdjoinRoot polyF9) :
    ∃! p : ZMod 3 × ZMod 3,
      x = AdjoinRoot.of polyF9 p.1 + AdjoinRoot.of polyF9 p.2 * alphaF9 := by
  let pb := AdjoinRoot.powerBasis' monic_polyF9
  have hdim : pb.dim = 2 := by simp [pb, natDegree_polyF9]
  let c0 : ZMod 3 := pb.basis.repr x ⟨0, by omega⟩
  let c1 : ZMod 3 := pb.basis.repr x ⟨1, by omega⟩
  have hrepr : ∀ y : AdjoinRoot polyF9,
      y = AdjoinRoot.of polyF9 (pb.basis.repr y ⟨0, by omega⟩) +
        AdjoinRoot.of polyF9 (pb.basis.repr y ⟨1, by omega⟩) * alphaF9 := by
    intro y
    have hs := (pb.basis.sum_repr y).symm
    have hfin2 : (Finset.univ : Finset (Fin pb.dim)) =
        {⟨0, by omega⟩, ⟨1, by omega⟩} := by
      ext ⟨i, hi⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Fin.mk.injEq, true_iff]
      omega
    rw [hfin2, Finset.sum_pair (by intro h; simp at h)] at hs
    simpa [pb, Algebra.smul_def, alphaF9, pow_zero, pow_one, mul_one] using hs
  refine ⟨(c0, c1), hrepr x, ?_⟩
  rintro ⟨a0, a1⟩ hx
  have hb0 : pb.basis ⟨0, by omega⟩ = 1 := by simp [pb]
  have hb1 : pb.basis ⟨1, by omega⟩ = alphaF9 := by simp [pb, alphaF9]
  have hx' : x = a0 • pb.basis ⟨0, by omega⟩ + a1 • pb.basis ⟨1, by omega⟩ := by
    simpa [hb0, hb1, Algebra.smul_def] using hx
  have h0 : pb.basis.repr x ⟨0, by omega⟩ = a0 := by
    rw [hx', map_add, map_smul, map_smul, pb.basis.repr_self, pb.basis.repr_self]
    simp
  have h1 : pb.basis.repr x ⟨1, by omega⟩ = a1 := by
    rw [hx', map_add, map_smul, map_smul, pb.basis.repr_self, pb.basis.repr_self]
    simp
  exact Prod.ext h0.symm h1.symm

/-- The element $\alpha$ has multiplicative order `8` in $\mathbb{F}_9$ (§II.C, line 177). -/
theorem orderOf_alphaF9 : orderOf alphaF9 = 8 := by
  have hpow := alphaF9_powers
  have hdvd : orderOf alphaF9 ∣ 8 := orderOf_dvd_of_pow_eq_one hpow.2.2.2.2.2.2.2
  have hne : alphaF9 ^ 4 ≠ 1 := by
    rw [hpow.2.2.2.1]
    intro h21
    obtain ⟨p, _, huniq⟩ := existsUnique_F9_linear_comb 1
    have h1 : (1 : AdjoinRoot polyF9) =
        AdjoinRoot.of polyF9 ((1 : ZMod 3), (0 : ZMod 3)).1 +
          AdjoinRoot.of polyF9 ((1 : ZMod 3), (0 : ZMod 3)).2 * alphaF9 := by
      simp
    have h2 : (1 : AdjoinRoot polyF9) =
        AdjoinRoot.of polyF9 ((2 : ZMod 3), (0 : ZMod 3)).1 +
          AdjoinRoot.of polyF9 ((2 : ZMod 3), (0 : ZMod 3)).2 * alphaF9 := by
      simp only [map_zero, zero_mul, add_zero]
      rw [map_ofNat]
      exact h21.symm
    have hp1 : ((1 : ZMod 3), (0 : ZMod 3)) = p := huniq ((1 : ZMod 3), (0 : ZMod 3)) h1
    have hp2 : ((2 : ZMod 3), (0 : ZMod 3)) = p := huniq ((2 : ZMod 3), (0 : ZMod 3)) h2
    have h12 : (1 : ZMod 3) = 2 := congrArg Prod.fst (hp1.trans hp2.symm)
    revert h12; decide
  have hpos : 0 < orderOf alphaF9 := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr
    ⟨8, by omega, hpow.2.2.2.2.2.2.2⟩)
  have hle : orderOf alphaF9 ≤ 8 := Nat.le_of_dvd (by omega) hdvd
  interval_cases h : orderOf alphaF9
  · exfalso; apply hne
    have h1 : alphaF9 ^ 1 = 1 := h ▸ pow_orderOf_eq_one alphaF9
    rw [pow_one] at h1; simp [h1]
  · exfalso; apply hne
    have h2 : alphaF9 ^ 2 = 1 := h ▸ pow_orderOf_eq_one alphaF9
    calc alphaF9 ^ 4 = (alphaF9 ^ 2) ^ 2 := by ring
      _ = 1 := by rw [h2, one_pow]
  · exfalso; exact absurd hdvd (by decide)
  · exfalso; apply hne; exact h ▸ pow_orderOf_eq_one alphaF9
  · exfalso; exact absurd hdvd (by decide)
  · exfalso; exact absurd hdvd (by decide)
  · exfalso; exact absurd hdvd (by decide)
  · rfl

end ExampleF9

/-! ### 2. Lemma 2 (Zsigmondy's Theorem for Even Exponents) -/

section LemmaTwo

/-- **Lemma 2 [Zsigmondy's Theorem]** (`main.tex:303-308`): for every $k \ge 1$, there exists a
prime $p$ dividing $2^{2k} - 1$ that does not divide $2^{2i} - 1$ for any $1 \le i < k$.
Note that for $k = 3$ ($2k = 6$), $p = 7$ divides $2^6 - 1 = 63$ while avoiding $2^2 - 1 = 3$
and $2^4 - 1 = 15$, so the even-exponent version holds without exceptions. -/
theorem exists_zsigmondy_prime_even {k : ℕ} (hk : 1 ≤ k) :
    ∃ p : ℕ, p.Prime ∧ p ∣ 2 ^ (2 * k) - 1 ∧
      ∀ i : ℕ, 1 ≤ i → i < k → ¬ p ∣ 2 ^ (2 * i) - 1 := by
  by_cases hk1 : k = 1
  · subst hk1
    refine ⟨3, by decide, by decide, fun i hi1 hilt ↦ by omega⟩
  by_cases hk2 : k = 2
  · subst hk2
    refine ⟨5, by decide, by decide, fun i hi1 hilt ↦ ?_⟩
    have hi : i = 1 := by omega
    subst hi; decide
  by_cases hk3 : k = 3
  · subst hk3
    refine ⟨7, by decide, by decide, fun i hi1 hilt ↦ ?_⟩
    have : i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl <;> decide
  · have hk4 : 4 ≤ k := by omega
    obtain ⟨p, hp, hdvd, hprim⟩ := TauCeti.exists_prime_dvd_pow_sub_pow
      (a := 2) (b := 1) (n := 2 * k) (by omega) (by omega) (by decide) (by omega)
      (fun h2 ↦ by omega) (fun h6 ↦ by omega)
    refine ⟨p, hp, by simpa using hdvd, fun i hi1 hilt ↦ ?_⟩
    simpa using hprim (2 * i) (by omega) (by omega)

/-- Any prime $p$ dividing $2^{2k} - 1$ ($k \ge 1$) is odd and divides either $2^k - 1$ or
$2^k + 1$ (`main.tex:311`). -/
theorem prime_ne_two_and_dvd_sub_or_add {k p : ℕ} (hk : 1 ≤ k) (hp : p.Prime)
    (hdvd : p ∣ 2 ^ (2 * k) - 1) :
    p ≠ 2 ∧ (p ∣ 2 ^ k - 1 ∨ p ∣ 2 ^ k + 1) := by
  have hodd : ¬ 2 ∣ 2 ^ (2 * k) - 1 := by
    have h2 : 2 ∣ 2 ^ (2 * k) := dvd_pow_self 2 (by omega)
    have hge : 1 ≤ 2 ^ (2 * k) := Nat.one_le_pow _ _ (by omega)
    intro hdiv
    have h1 : 2 ∣ 1 := by
      have hsum : (2 ^ (2 * k) - 1) + 1 = 2 ^ (2 * k) := Nat.sub_add_cancel hge
      exact (Nat.dvd_add_right hdiv).mp (hsum ▸ h2)
    omega
  have hp2 : p ≠ 2 := fun h ↦ hodd (h ▸ hdvd)
  have hfac : (2 ^ k - 1) * (2 ^ k + 1) = 2 ^ (2 * k) - 1 := by
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by omega)
    have h2 : 1 ≤ 2 ^ (2 * k) := Nat.one_le_pow _ _ (by omega)
    zify [h1, h2]
    rw [pow_mul']
    ring
  rw [← hfac] at hdvd
  exact ⟨hp2, hp.dvd_mul.mp hdvd⟩

end LemmaTwo

/-! ### 3. Lemma 3 (Existence of Symplectic Elements of Orders `2^k - 1` and `2^k + 1`) -/

section LemmaThree

private lemma mulLeft_toMatrix_pow {K : Type*} [Field K] [Algebra (ZMod 2) K] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι (ZMod 2) K) (x : K) (r : ℕ) :
    (LinearMap.toMatrix b b (LinearMap.mulLeft (ZMod 2) x)) ^ r =
      LinearMap.toMatrix b b (LinearMap.mulLeft (ZMod 2) (x ^ r)) := by
  induction r with
  | zero =>
    have h1 : LinearMap.mulLeft (ZMod 2) (1 : K) = LinearMap.id := by
      ext y; simp
    rw [pow_zero, pow_zero, h1, LinearMap.toMatrix_id]
  | succ r ih =>
    have hmul : LinearMap.mulLeft (ZMod 2) (x ^ (r + 1)) =
        (LinearMap.mulLeft (ZMod 2) (x ^ r)).comp (LinearMap.mulLeft (ZMod 2) x) := by
      ext y; simp [pow_succ]
    rw [pow_succ, ih, hmul, LinearMap.toMatrix_comp b b b]

private lemma orderOf_mulLeft_toMatrix {K : Type*} [Field K] [Algebra (ZMod 2) K] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι (ZMod 2) K) (x : K) :
    orderOf (LinearMap.toMatrix b b (LinearMap.mulLeft (ZMod 2) x)) = orderOf x := by
  have hiff : ∀ r : ℕ,
      (LinearMap.toMatrix b b (LinearMap.mulLeft (ZMod 2) x)) ^ r = 1 ↔ x ^ r = 1 := by
    intro r
    rw [mulLeft_toMatrix_pow, ← LinearMap.toMatrix_id (v₁ := b)]
    constructor
    · intro h
      have hlin := (LinearMap.toMatrix b b).injective h
      have h1 := congrArg (fun f : K →ₗ[ZMod 2] K ↦ f 1) hlin
      simpa using h1
    · intro h
      congr 1; ext y; simp [h]
  exact orderOf_eq_orderOf_iff.mpr hiff

private lemma zmod2_pow_two_pow (c : ZMod 2) (n : ℕ) : c ^ (2 ^ n) = c := by
  have h2 : c ^ 2 = c := by revert c; decide
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_mul, ih, h2]

/-- **Lemma 3(a)** (`main.tex:314, 320-368`): for every $k \ge 1$, there exists
$V \in \mathrm{Sp}(2k, 2)$ with $\mathrm{ord}(V) = 2^k - 1$, constructed as the block-diagonal
matrix $\mathrm{diag}(C, (C^{-1})^T)$ from multiplication by a primitive element of
$\mathbb{F}_{2^k}$. -/
theorem exists_symplectic_order_two_pow_sub_one {k : ℕ} (hk : 1 ≤ k) :
    ∃ V : Matrix.symplecticGroup (Fin k) (ZMod 2), orderOf V = 2 ^ k - 1 := by
  let K := GaloisField 2 k
  have hk0 : k ≠ 0 := by omega
  have hfin : Module.finrank (ZMod 2) K = k := GaloisField.finrank 2 hk0
  have hcard : Nat.card K = 2 ^ k := GaloisField.card 2 k hk0
  have hucard : Nat.card Kˣ = 2 ^ k - 1 := by rw [Nat.card_units, hcard]
  obtain ⟨u, hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Kˣ)
  rw [hucard] at hu
  let α : K := u.1
  let β : K := (u⁻¹ : Kˣ).1
  have hα_ord : orderOf α = 2 ^ k - 1 := by
    change orderOf (u : K) = 2 ^ k - 1
    rw [orderOf_units, hu]
  let b : Module.Basis (Fin k) (ZMod 2) K := Module.finBasisOfFinrankEq (ZMod 2) K hfin
  let C : Matrix (Fin k) (Fin k) (ZMod 2) :=
    LinearMap.toMatrix b b (LinearMap.mulLeft (ZMod 2) α)
  let Cinv : Matrix (Fin k) (Fin k) (ZMod 2) :=
    LinearMap.toMatrix b b (LinearMap.mulLeft (ZMod 2) β)
  have hCinvC : Cinv * C = 1 := by
    have hcomp : (LinearMap.mulLeft (ZMod 2) β).comp (LinearMap.mulLeft (ZMod 2) α) =
        LinearMap.id := by
      ext y; simp [α, β]
    rw [← LinearMap.toMatrix_comp b b b, hcomp, LinearMap.toMatrix_id]
  let Vmat : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) (ZMod 2) :=
    Matrix.fromBlocks C 0 0 Cinvᵀ
  have hVmem : Vmat ∈ Matrix.symplecticGroup (Fin k) (ZMod 2) := by
    rw [SymplecticGroup.mem_iff', Matrix.J]
    simp only [Vmat, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
      Matrix.transpose_transpose, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul, add_zero, zero_add, neg_zero]
    have htr : Cᵀ * Cinvᵀ = 1 := by rw [← Matrix.transpose_mul, hCinvC, Matrix.transpose_one]
    rw [htr, hCinvC]
  let V : Matrix.symplecticGroup (Fin k) (ZMod 2) := ⟨Vmat, hVmem⟩
  have hVpow : ∀ r : ℕ, (V ^ r).1 = Matrix.fromBlocks (C ^ r) 0 0 ((Cinv ^ r)ᵀ) := by
    intro r
    induction r with
    | zero =>
      simp only [pow_zero, Submonoid.coe_one, Matrix.transpose_one]
      exact Matrix.fromBlocks_one.symm
    | succ r ih =>
      rw [pow_succ, Submonoid.coe_mul, ih]
      change Matrix.fromBlocks (C ^ r) 0 0 (Cinv ^ r)ᵀ * Matrix.fromBlocks C 0 0 Cinvᵀ = _
      simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
      rw [pow_succ, ← Matrix.transpose_mul, ← pow_succ']
  have hVord : orderOf V = orderOf C := by
    apply orderOf_eq_orderOf_iff.mpr
    intro r
    constructor
    · intro h
      have hm := congrArg Subtype.val h
      rw [hVpow r, Submonoid.coe_one, ← Matrix.fromBlocks_one] at hm
      exact (Matrix.fromBlocks_inj.mp hm).1
    · intro hCr
      have hCinvr : Cinv ^ r = 1 := by
        have hmul : Cinv ^ r * C ^ r = 1 := by
          rw [← Commute.mul_pow (by
            have hCCinv : C * Cinv = 1 := by
              have hcomp : (LinearMap.mulLeft (ZMod 2) α).comp (LinearMap.mulLeft (ZMod 2) β) =
                  LinearMap.id := by ext y; simp [α, β]
              rw [← LinearMap.toMatrix_comp b b b, hcomp, LinearMap.toMatrix_id]
            exact hCinvC.trans hCCinv.symm), hCinvC, one_pow]
        simpa [hCr] using hmul
      apply Subtype.ext
      rw [hVpow r, hCr, hCinvr, Matrix.transpose_one, Matrix.fromBlocks_one, Submonoid.coe_one]
  refine ⟨V, ?_⟩
  rw [hVord, orderOf_mulLeft_toMatrix, hα_ord]

private lemma galoisField_trace_pow_two_pow {m k : ℕ} (x : GaloisField 2 m) :
    Algebra.trace (ZMod 2) (GaloisField 2 m) (x ^ (2 ^ k)) =
      Algebra.trace (ZMod 2) (GaloisField 2 m) x := by
  let L := GaloisField 2 m
  have hinj : Function.Injective (algebraMap (ZMod 2) L) := (algebraMap (ZMod 2) L).injective
  apply hinj
  have hcard2 : Nat.card (ZMod 2) = 2 := by rw [Nat.card_eq_fintype_card, ZMod.card]
  have htr : ∀ y : L, algebraMap (ZMod 2) L (Algebra.trace (ZMod 2) L y) =
      ∑ i ∈ Finset.range (Module.finrank (ZMod 2) L), y ^ (2 ^ i) := fun y ↦ by
    simpa [hcard2] using FiniteField.algebraMap_trace_eq_sum_pow (K := ZMod 2) (L := L) (x := y)
  have hpow_sum : ∀ (s : Finset ℕ) (f : ℕ → L),
      (∑ i ∈ s, f i) ^ (2 ^ k) = ∑ i ∈ s, (f i) ^ (2 ^ k) := by
    intro s f
    induction s using Finset.cons_induction with
    | empty =>
      simp only [Finset.sum_empty]
      exact zero_pow (pow_ne_zero k (by omega))
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, add_pow_char_pow (p := 2) (n := k), ih]
  calc algebraMap (ZMod 2) L (Algebra.trace (ZMod 2) L (x ^ (2 ^ k)))
      = ∑ i ∈ Finset.range (Module.finrank (ZMod 2) L), (x ^ (2 ^ k)) ^ (2 ^ i) := htr _
    _ = ∑ i ∈ Finset.range (Module.finrank (ZMod 2) L), (x ^ (2 ^ i)) ^ (2 ^ k) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← pow_mul, ← pow_mul, mul_comm]
    _ = (∑ i ∈ Finset.range (Module.finrank (ZMod 2) L), x ^ (2 ^ i)) ^ (2 ^ k) :=
        (hpow_sum _ _).symm
    _ = (algebraMap (ZMod 2) L (Algebra.trace (ZMod 2) L x)) ^ (2 ^ k) := by rw [← htr]
    _ = algebraMap (ZMod 2) L ((Algebra.trace (ZMod 2) L x) ^ (2 ^ k)) := (map_pow _ _ _).symm
    _ = algebraMap (ZMod 2) L (Algebra.trace (ZMod 2) L x) := by rw [zmod2_pow_two_pow]

private lemma galoisField_trace_nondegenerate {m : ℕ} (hm : 1 ≤ m) {a : GaloisField 2 m}
    (ha : a ≠ 0) :
    ∃ b : GaloisField 2 m, Algebra.trace (ZMod 2) (GaloisField 2 m) (a * b) ≠ 0 := by
  classical
  let L := GaloisField 2 m
  cases nonempty_fintype L
  by_contra h
  push Not at h
  have hall : ∀ x : L, Algebra.trace (ZMod 2) L x = 0 := by
    intro x
    have := h (a⁻¹ * x)
    rwa [← mul_assoc, mul_inv_cancel₀ ha, one_mul] at this
  have hfin : Module.finrank (ZMod 2) L = m := GaloisField.finrank 2 (by omega)
  have hcard2 : Nat.card (ZMod 2) = 2 := by rw [Nat.card_eq_fintype_card, ZMod.card]
  have hcardL : Fintype.card L = 2 ^ m := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 m (by omega)
  let P : Polynomial L := ∑ i ∈ Finset.range m, (X : Polynomial L) ^ (2 ^ i)
  have hP_ne : P ≠ 0 := by
    intro hP0
    have hcoeff : (Polynomial.lcoeff L (2 ^ (m - 1))) P = 0 := by rw [hP0, map_zero]
    rw [show P = ∑ i ∈ Finset.range m, (X : Polynomial L) ^ (2 ^ i) from rfl, map_sum] at hcoeff
    rw [Finset.sum_eq_single (m - 1)] at hcoeff
    · simp [Polynomial.lcoeff_apply, coeff_X_pow] at hcoeff
    · intro i _ hne
      have hnepow : 2 ^ (m - 1) ≠ 2 ^ i := fun heq ↦
        hne ((Nat.pow_right_injective (by omega : 2 ≤ 2) heq).symm)
      simp [Polynomial.lcoeff_apply, coeff_X_pow, hnepow]
    · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
  have hdeg : P.natDegree ≤ 2 ^ (m - 1) := by
    refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun i hi ↦ ?_⟩
    rw [Finset.mem_range] at hi
    simp only [Function.comp_apply, natDegree_X_pow]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hroot : ∀ x : L, x ∈ P.roots.toFinset := by
    intro x
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot]
    have htr := FiniteField.algebraMap_trace_eq_sum_pow (K := ZMod 2) (L := L) (x := x)
    rw [hall x, map_zero, hfin, hcard2] at htr
    change Polynomial.evalRingHom x P = 0
    rw [show P = ∑ i ∈ Finset.range m, (X : Polynomial L) ^ (2 ^ i) from rfl, map_sum]
    simpa [map_pow] using htr.symm
  have hle1 : Fintype.card L ≤ P.roots.toFinset.card :=
    Finset.card_le_card (fun x _ ↦ hroot x)
  have hle2 : P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
  have hle3 : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
  have hlt : 2 ^ (m - 1) < 2 ^ m := Nat.pow_lt_pow_right (by omega) (by omega)
  omega

/-- **Lemma 3(b)** (`main.tex:314, 370-431`): for every $k \ge 1$, there exists
$W \in \mathrm{Sp}(2k, 2)$ with $\mathrm{ord}(W) = 2^k + 1$, constructed via multiplication by
$t = \alpha^{2^k - 1}$ on $\mathbb{F}_{2^{2k}}$ preserving the alternating non-degenerate trace
form $B(a, b) = \mathrm{Tr}_{\mathbb{F}_{2^{2k}}/\mathbb{F}_2}(\alpha (a b^{2^k} - a^{2^k} b))$. -/
theorem exists_symplectic_order_two_pow_add_one {k : ℕ} (hk : 1 ≤ k) :
    ∃ W : Matrix.symplecticGroup (Fin k) (ZMod 2), orderOf W = 2 ^ k + 1 := by
  let L := GaloisField 2 (2 * k)
  have h2k0 : 2 * k ≠ 0 := by omega
  have hfin : Module.finrank (ZMod 2) L = 2 * k := GaloisField.finrank 2 h2k0
  have hcard : Nat.card L = 2 ^ (2 * k) := GaloisField.card 2 (2 * k) h2k0
  have hucard : Nat.card Lˣ = 2 ^ (2 * k) - 1 := by rw [Nat.card_units, hcard]
  obtain ⟨u, hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Lˣ)
  rw [hucard] at hu
  let α : L := u.1
  have hα_ord : orderOf α = 2 ^ (2 * k) - 1 := by
    change orderOf (u : L) = 2 ^ (2 * k) - 1
    rw [orderOf_units, hu]
  have hfac : (2 ^ k - 1) * (2 ^ k + 1) = 2 ^ (2 * k) - 1 := by
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by omega)
    have h2 : 1 ≤ 2 ^ (2 * k) := Nat.one_le_pow _ _ (by omega)
    zify [h1, h2]; rw [pow_mul']; ring
  let tu : Lˣ := u ^ (2 ^ k - 1)
  let t : L := tu.1
  have ht_ord : orderOf t = 2 ^ k + 1 := by
    change orderOf (tu : L) = 2 ^ k + 1
    rw [orderOf_units, show tu = u ^ (2 ^ k - 1) from rfl, orderOf_pow, hu]
    have hpos : 0 < 2 ^ k - 1 := by
      have : 2 ≤ 2 ^ k := by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) hk
      omega
    rw [← hfac, Nat.gcd_eq_right (dvd_mul_right _ _), Nat.mul_div_cancel_left _ hpos]
  have ht_pow : t ^ (2 ^ k + 1) = 1 := ht_ord ▸ pow_orderOf_eq_one t
  have hfro_invol : ∀ x : L, (x ^ (2 ^ k)) ^ (2 ^ k) = x := fun x ↦ by
    rw [← pow_mul, ← pow_add, ← two_mul]
    by_cases hx : x = 0
    · subst hx; exact zero_pow (pow_ne_zero _ (by omega))
    · let ux : Lˣ := Units.mk0 x hx
      have hdvd : orderOf ux ∣ 2 ^ (2 * k) - 1 := hucard ▸ orderOf_dvd_natCard ux
      have hpow1 : ux ^ (2 ^ (2 * k) - 1) = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd
      have hx1 : x ^ (2 ^ (2 * k) - 1) = 1 := congrArg Units.val hpow1
      have hge1 : 1 ≤ 2 ^ (2 * k) := Nat.one_le_pow _ _ (by omega)
      calc x ^ (2 ^ (2 * k))
          = x ^ ((2 ^ (2 * k) - 1) + 1) := by rw [Nat.sub_add_cancel hge1]
        _ = x ^ (2 ^ (2 * k) - 1) * x := pow_succ _ _
        _ = x := by rw [hx1, one_mul]
  have hα_ne : α ^ (2 ^ k) - α ≠ 0 := by
    intro h0
    have heq : α ^ (2 ^ k) = α := sub_eq_zero.mp h0
    have hα0 : α ≠ 0 := u.ne_zero
    have h1 : α ^ (2 ^ k - 1) = 1 := by
      apply mul_right_cancel₀ hα0
      rw [one_mul, ← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega)), heq]
    have hdvd : orderOf α ∣ 2 ^ k - 1 := orderOf_dvd_of_pow_eq_one h1
    rw [hα_ord] at hdvd
    have hlt : 2 ^ k - 1 < 2 ^ (2 * k) - 1 := by
      have hpowlt : 2 ^ k < 2 ^ (2 * k) := Nat.pow_lt_pow_right (by omega) (by omega)
      have h1le : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by omega)
      omega
    have hpos : 0 < 2 ^ k - 1 := by
      have : 2 ≤ 2 ^ k := by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) hk
      omega
    exact absurd (Nat.le_of_dvd hpos hdvd) (by omega)
  have hsmul_frob : ∀ (c : ZMod 2) (x : L), (c • x) ^ (2 ^ k) = c • (x ^ (2 ^ k)) := by
    intro c x
    rw [Algebra.smul_def, Algebra.smul_def, mul_pow, ← map_pow, zmod2_pow_two_pow]
  let B : LinearMap.BilinForm (ZMod 2) L :=
    LinearMap.mk₂ (ZMod 2)
      (fun a b ↦ Algebra.trace (ZMod 2) L (α * (a * b ^ (2 ^ k) - a ^ (2 ^ k) * b)))
      (fun a₁ a₂ b ↦ by
        rw [add_pow_char_pow (p := 2) (n := k)]
        rw [← map_add]; congr 1; ring)
      (fun c a b ↦ by
        rw [hsmul_frob, ← map_smul]; congr 1
        simp only [Algebra.smul_def]; ring)
      (fun a b₁ b₂ ↦ by
        rw [add_pow_char_pow (p := 2) (n := k)]
        rw [← map_add]; congr 1; ring)
      (fun c a b ↦ by
        rw [hsmul_frob, ← map_smul]; congr 1
        simp only [Algebra.smul_def]; ring)
  have hB_alt : B.IsAlt := by
    intro a
    change Algebra.trace (ZMod 2) L (α * (a * a ^ (2 ^ k) - a ^ (2 ^ k) * a)) = 0
    have : a * a ^ (2 ^ k) - a ^ (2 ^ k) * a = 0 := by ring
    rw [this, mul_zero, map_zero]
  have hB_eq : ∀ a b : L,
      B a b = Algebra.trace (ZMod 2) L ((α ^ (2 ^ k) - α) * a ^ (2 ^ k) * b) := by
    intro a b
    change Algebra.trace (ZMod 2) L (α * (a * b ^ (2 ^ k) - a ^ (2 ^ k) * b)) = _
    rw [mul_sub, map_sub]
    have htr1 : Algebra.trace (ZMod 2) L (α * (a * b ^ (2 ^ k))) =
        Algebra.trace (ZMod 2) L (α ^ (2 ^ k) * a ^ (2 ^ k) * b) := by
      rw [← galoisField_trace_pow_two_pow (k := k) (α * (a * b ^ (2 ^ k)))]
      congr 1
      rw [mul_pow, mul_pow, hfro_invol, mul_assoc]
    rw [htr1, ← map_sub]
    congr 1; ring
  have hB_nd : B.Nondegenerate := by
    have hleft : ∀ a : L, (∀ b : L, B a b = 0) → a = 0 := by
      intro a ha
      by_contra ha0
      have hne : (α ^ (2 ^ k) - α) * a ^ (2 ^ k) ≠ 0 :=
        mul_ne_zero hα_ne (pow_ne_zero _ ha0)
      obtain ⟨b, hb⟩ := galoisField_trace_nondegenerate (m := 2 * k) (by omega) hne
      exact hb ((hB_eq a b).symm.trans (ha b))
    refine ⟨hleft, fun b hb ↦ hleft b fun a ↦ ?_⟩
    have hskew : B b a = -B a b := (hB_alt.neg_eq a b).symm
    rw [hskew, hb a, neg_zero]
  obtain ⟨m, b, hb⟩ := hB_alt.exists_basis_toMatrix_eq_J hB_nd
  have hm : m = k := by
    have h1 := Module.finrank_eq_card_basis b
    rw [hfin, Fintype.card_sum, Fintype.card_fin] at h1
    omega
  rcases hm with rfl
  let f : L →ₗ[ZMod 2] L := LinearMap.mulLeft (ZMod 2) t
  have hBf : B.comp f f = B := by
    apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
    change Algebra.trace (ZMod 2) L
        (α * ((t * x) * (t * y) ^ (2 ^ m) - (t * x) ^ (2 ^ m) * (t * y))) =
      Algebra.trace (ZMod 2) L (α * (x * y ^ (2 ^ m) - x ^ (2 ^ m) * y))
    congr 1
    have hmul : (t * x) * (t * y) ^ (2 ^ m) - (t * x) ^ (2 ^ m) * (t * y) =
        t ^ (2 ^ m + 1) * (x * y ^ (2 ^ m) - x ^ (2 ^ m) * y) := by
      rw [mul_pow, mul_pow, pow_succ]; ring
    rw [hmul, ht_pow, one_mul]
  let Wmat : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (ZMod 2) := LinearMap.toMatrix b b f
  have hWmem : Wmat ∈ Matrix.symplecticGroup (Fin m) (ZMod 2) := by
    rw [SymplecticGroup.mem_iff']
    have htm := LinearMap.BilinForm.toMatrix_comp b b B f f
    rw [hBf, hb] at htm
    exact htm.symm
  let W : Matrix.symplecticGroup (Fin m) (ZMod 2) := ⟨Wmat, hWmem⟩
  refine ⟨W, ?_⟩
  have hWord : orderOf W = orderOf Wmat :=
    orderOf_eq_orderOf_iff.mpr fun r ↦ by
      constructor
      · intro h; exact congrArg Subtype.val h
      · intro h; exact Subtype.ext h
  rw [hWord]
  change orderOf (LinearMap.toMatrix b b (LinearMap.mulLeft (ZMod 2) t)) = 2 ^ m + 1
  rw [orderOf_mulLeft_toMatrix, ht_ord]

/-- Combining Lemma 2 and Lemma 3 (`main.tex:434`): for any $k \ge 1$ and any prime $p$ dividing
$2^{2k} - 1$, there exists $U \in \mathrm{Sp}(2k, 2)$ of exact order $p$. -/
theorem exists_symplectic_order_prime_of_dvd {k p : ℕ} (hk : 1 ≤ k) (hp : p.Prime)
    (hdvd : p ∣ 2 ^ (2 * k) - 1) :
    ∃ U : Matrix.symplecticGroup (Fin k) (ZMod 2), orderOf U = p := by
  have hp_pos : 0 < p := hp.pos
  rcases (prime_ne_two_and_dvd_sub_or_add hk hp hdvd).2 with hsub | hadd
  · obtain ⟨V, hV⟩ := exists_symplectic_order_two_pow_sub_one hk
    obtain ⟨q, hq⟩ := hsub
    refine ⟨V ^ q, ?_⟩
    rw [orderOf_pow, hV, hq]
    have hq_pos : 0 < q := by
      by_contra h0
      have hq0 : q = 0 := by omega
      rw [hq0, mul_zero] at hq
      have : 2 ≤ 2 ^ k := by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) hk
      omega
    rw [Nat.gcd_eq_right (dvd_mul_left q p), Nat.mul_div_cancel _ hq_pos]
  · obtain ⟨W, hW⟩ := exists_symplectic_order_two_pow_add_one hk
    obtain ⟨q, hq⟩ := hadd
    refine ⟨W ^ q, ?_⟩
    rw [orderOf_pow, hW, hq]
    have hq_pos : 0 < q := by
      by_contra h0
      have hq0 : q = 0 := by omega
      rw [hq0, mul_zero] at hq
      have : 0 < 2 ^ k + 1 := Nat.succ_pos _
      omega
    rw [Nat.gcd_eq_right (dvd_mul_left q p), Nat.mul_div_cancel _ hq_pos]

/-- Unitary-level lift of Lemma 3(a) via `cliffordToSymplectic_surjective`: there exists
$V \in \mathrm{Cl}_k$ whose projective image in $\mathrm{Sp}(2k, 2)$ has order $2^k - 1$. -/
theorem exists_clifford_projective_order_two_pow_sub_one {k : ℕ} (hk : 1 ≤ k) :
    ∃ V : CliffordGroup (Fin k), orderOf (cliffordToSymplectic V) = 2 ^ k - 1 := by
  obtain ⟨M, hM⟩ := exists_symplectic_order_two_pow_sub_one hk
  obtain ⟨V, hV⟩ := cliffordToSymplectic_surjective (ι := Fin k) M
  exact ⟨V, by rw [hV, hM]⟩

/-- Unitary-level lift of Lemma 3(b) via `cliffordToSymplectic_surjective`: there exists
$W \in \mathrm{Cl}_k$ whose projective image in $\mathrm{Sp}(2k, 2)$ has order $2^k + 1$. -/
theorem exists_clifford_projective_order_two_pow_add_one {k : ℕ} (hk : 1 ≤ k) :
    ∃ W : CliffordGroup (Fin k), orderOf (cliffordToSymplectic W) = 2 ^ k + 1 := by
  obtain ⟨M, hM⟩ := exists_symplectic_order_two_pow_add_one hk
  obtain ⟨W, hW⟩ := cliffordToSymplectic_surjective (ι := Fin k) M
  exact ⟨W, by rw [hW, hM]⟩

end LemmaThree

/-! ### 4. Weyl's Order Formula and Lemma 4 (Uniqueness Lemma) -/

section LemmaFour

private lemma exists_stdSympForm_ne_zero {k : ℕ} {u : Fin k ⊕ Fin k → ZMod 2} (hu : u ≠ 0) :
    ∃ v : Fin k ⊕ Fin k → ZMod 2, stdSympForm u v ≠ 0 := by
  have hex : ∃ i : Fin k ⊕ Fin k, u i ≠ 0 := by
    by_contra h; push Not at h; exact hu (funext h)
  obtain ⟨i, hq⟩ := hex
  cases i with
  | inl q =>
    refine ⟨Pi.single (.inr q) 1, ?_⟩
    rw [stdSympForm_eq_sum]
    have hsum : (∑ r : Fin k, (u (.inl r) * (Pi.single (.inr q) (1 : ZMod 2) :
        Fin k ⊕ Fin k → ZMod 2) (.inr r) +
        u (.inr r) * (Pi.single (.inr q) (1 : ZMod 2) : Fin k ⊕ Fin k → ZMod 2) (.inl r))) =
        u (.inl q) := by
      rw [Finset.sum_eq_single q]
      · simp
      · intro r _ hr; simp [Pi.single_eq_of_ne (show Sum.inr r ≠ Sum.inr q by simpa using hr)]
      · intro h; exact (h (Finset.mem_univ q)).elim
    rw [hsum]; exact hq
  | inr q =>
    refine ⟨Pi.single (.inl q) 1, ?_⟩
    rw [stdSympForm_eq_sum]
    have hsum : (∑ r : Fin k, (u (.inl r) * (Pi.single (.inl q) (1 : ZMod 2) :
        Fin k ⊕ Fin k → ZMod 2) (.inr r) +
        u (.inr r) * (Pi.single (.inl q) (1 : ZMod 2) : Fin k ⊕ Fin k → ZMod 2) (.inl r))) =
        u (.inr q) := by
      rw [Finset.sum_eq_single q]
      · simp
      · intro r _ hr; simp [Pi.single_eq_of_ne (show Sum.inl r ≠ Sum.inl q by simpa using hr)]
      · intro h; exact (h (Finset.mem_univ q)).elim
    rw [hsum]; exact hq

private lemma card_hyperbolic_mates {k : ℕ} (hk : 1 ≤ k) {u : Fin k ⊕ Fin k → ZMod 2}
    (hu : u ≠ 0) :
    Fintype.card { v : Fin k ⊕ Fin k → ZMod 2 // stdSympForm u v = 1 } = 2 ^ (2 * k - 1) := by
  obtain ⟨v₀, hv₀⟩ := exists_stdSympForm_ne_zero hu
  have hv₀1 : stdSympForm u v₀ = 1 := by
    have hcases : stdSympForm u v₀ = 0 ∨ stdSympForm u v₀ = 1 := by
      generalize stdSympForm u v₀ = c; revert c; decide
    exact hcases.resolve_left hv₀
  have hadd_self : ∀ w : Fin k ⊕ Fin k → ZMod 2, w + v₀ + v₀ = w := fun w ↦ by
    ext x; simp only [Pi.add_apply]; generalize w x = a; generalize v₀ x = b; revert a b; decide
  let e : { v : Fin k ⊕ Fin k → ZMod 2 // stdSympForm u v = 0 } ≃
      { v : Fin k ⊕ Fin k → ZMod 2 // stdSympForm u v = 1 } :=
    { toFun := fun v ↦ ⟨v.1 + v₀, by
        rw [stdSympForm_add_right, v.2, hv₀1, zero_add]⟩
      invFun := fun v ↦ ⟨v.1 + v₀, by
        rw [stdSympForm_add_right, v.2, hv₀1]; decide⟩
      left_inv := fun v ↦ Subtype.ext (hadd_self v.1)
      right_inv := fun v ↦ Subtype.ext (hadd_self v.1) }
  have hpart : Fintype.card { v : Fin k ⊕ Fin k → ZMod 2 // stdSympForm u v = 0 } +
      Fintype.card { v : Fin k ⊕ Fin k → ZMod 2 // stdSympForm u v = 1 } =
      Fintype.card (Fin k ⊕ Fin k → ZMod 2) := by
    have heq1 : Fintype.card { v : Fin k ⊕ Fin k → ZMod 2 // stdSympForm u v = 1 } =
        Fintype.card { v : Fin k ⊕ Fin k → ZMod 2 // ¬ stdSympForm u v = 0 } := by
      refine Fintype.card_congr (Equiv.subtypeEquivRight fun v ↦ ?_)
      change stdSympForm u v = 1 ↔ stdSympForm u v ≠ 0
      generalize stdSympForm u v = c; revert c; decide
    rw [heq1, Fintype.card_subtype_compl (fun v ↦ stdSympForm u v = 0)]
    have hle := Fintype.card_subtype_le (fun v ↦ stdSympForm u v = 0)
    omega
  have htot : Fintype.card (Fin k ⊕ Fin k → ZMod 2) = 2 ^ (2 * k) := by
    simp [ZMod.card, two_mul]
  have hce := Fintype.card_congr e
  rw [hce, htot] at hpart
  have hpow : 2 ^ (2 * k) = 2 * 2 ^ (2 * k - 1) := by
    conv_lhs => rw [show 2 * k = (2 * k - 1) + 1 by omega, pow_succ']
  omega

private lemma card_hyperbolic_pairs (m : ℕ) :
    Nat.card { p : (Fin (m + 1) ⊕ Fin (m + 1) → ZMod 2) ×
        (Fin (m + 1) ⊕ Fin (m + 1) → ZMod 2) // stdSympForm p.1 p.2 = 1 } =
      (2 ^ (2 * (m + 1)) - 1) * 2 ^ (2 * m + 1) := by
  rw [Nat.card_eq_fintype_card]
  let V := Fin (m + 1) ⊕ Fin (m + 1) → ZMod 2
  let eSigma : { p : V × V // stdSympForm p.1 p.2 = 1 } ≃
      Σ u : V, { v : V // stdSympForm u v = 1 } :=
    { toFun := fun p ↦ ⟨p.1.1, ⟨p.1.2, p.2⟩⟩
      invFun := fun s ↦ ⟨(s.1, s.2.1), s.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr eSigma, Fintype.card_sigma]
  have h0 : Fintype.card { v : V // stdSympForm (0 : V) v = 1 } = 0 := by
    rw [Fintype.card_eq_zero_iff]
    refine ⟨fun ⟨v, hv⟩ ↦ ?_⟩
    have : stdSympForm (0 : Fin (m + 1) ⊕ Fin (m + 1) → ZMod 2) v = 0 := by
      simp [stdSympForm_eq_sum]
    rw [this] at hv; revert hv; decide
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : V)), h0, zero_add]
  have hconst : ∀ u ∈ Finset.univ.erase (0 : V),
      Fintype.card { v : V // stdSympForm u v = 1 } = 2 ^ (2 * m + 1) := by
    intro u hu
    have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu).1
    have hc := card_hyperbolic_mates (k := m + 1) (by omega) hu0
    simpa [show 2 * (m + 1) - 1 = 2 * m + 1 by omega] using hc
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, smul_eq_mul]
  have hcardV : Fintype.card V = 2 ^ (2 * (m + 1)) := by
    simp [V, ZMod.card, two_mul]
  rw [hcardV]

/-- **Weyl's Order Formula** (`main.tex:445`, with lower index repaired from `0` to `1`):
$|\mathrm{Sp}(2k, 2)| = 2^{k^2} \prod_{i=1}^k (2^{2i} - 1)$. -/
theorem natCard_symplecticGroup_zmod_two (k : ℕ) :
    Nat.card (Matrix.symplecticGroup (Fin k) (ZMod 2)) =
      2 ^ (k ^ 2) * ∏ i ∈ Finset.Icc 1 k, (2 ^ (2 * i) - 1) := by
  induction k with
  | zero =>
    have huniq : Unique (Matrix.symplecticGroup (Fin 0) (ZMod 2)) :=
      { default := 1
        uniq := fun M ↦ by ext i; exact Sum.elim Fin.elim0 Fin.elim0 i }
    simp
  | succ m ih =>
    let V := Fin (m + 1) ⊕ Fin (m + 1) → ZMod 2
    let Hyp := { p : V × V // stdSympForm p.1 p.2 = 1 }
    let e₀ : V := Pi.single (.inl 0) 1
    let f₀ : V := Pi.single (.inr 0) 1
    have hpair0 : stdSympForm e₀ f₀ = 1 := by
      rw [stdSympForm_eq_sum, Fin.sum_univ_succ]; simp [e₀, f₀]
    let g : Hyp → Matrix.symplecticGroup (Fin (m + 1)) (ZMod 2) :=
      fun p ↦ (exists_symplectic_map_hyperbolic hpair0 p.2).choose
    have hg_e : ∀ p : Hyp, (g p).1 *ᵥ e₀ = p.1.1 :=
      fun p ↦ (exists_symplectic_map_hyperbolic hpair0 p.2).choose_spec.1
    have hg_f : ∀ p : Hyp, (g p).1 *ᵥ f₀ = p.1.2 :=
      fun p ↦ (exists_symplectic_map_hyperbolic hpair0 p.2).choose_spec.2
    have hemb_e : ∀ S : Matrix.symplecticGroup (Fin m) (ZMod 2),
        (embedSympSucc S).1 *ᵥ e₀ = e₀ := fun S ↦ by
      rw [embedSympSucc_mulVec]
      have h0 : Sum.elim (fun b : Fin m ↦ e₀ (.inl b.succ))
          (fun b : Fin m ↦ e₀ (.inr b.succ)) = 0 := by
        ext z; cases z <;> simp [e₀]
      rw [h0, Matrix.mulVec_zero]
      ext x; cases x with
      | inl a => refine Fin.cases ?_ (fun a ↦ ?_) a <;> simp [e₀]
      | inr a => refine Fin.cases ?_ (fun a ↦ ?_) a <;> simp [e₀]
    have hemb_f : ∀ S : Matrix.symplecticGroup (Fin m) (ZMod 2),
        (embedSympSucc S).1 *ᵥ f₀ = f₀ := fun S ↦ by
      rw [embedSympSucc_mulVec]
      have h0 : Sum.elim (fun b : Fin m ↦ f₀ (.inl b.succ))
          (fun b : Fin m ↦ f₀ (.inr b.succ)) = 0 := by
        ext z; cases z <;> simp [f₀]
      rw [h0, Matrix.mulVec_zero]
      ext x; cases x with
      | inl a => refine Fin.cases ?_ (fun a ↦ ?_) a <;> simp [f₀]
      | inr a => refine Fin.cases ?_ (fun a ↦ ?_) a <;> simp [f₀]
    let φ : Hyp × Matrix.symplecticGroup (Fin m) (ZMod 2) →
        Matrix.symplecticGroup (Fin (m + 1)) (ZMod 2) :=
      fun x ↦ g x.1 * embedSympSucc x.2
    have hφ_bij : Function.Bijective φ := by
      constructor
      · rintro ⟨p₁, S₁⟩ ⟨p₂, S₂⟩ h12
        have he12 : (g p₁ * embedSympSucc S₁).1 *ᵥ e₀ = (g p₂ * embedSympSucc S₂).1 *ᵥ e₀ :=
          congrArg (fun M : Matrix.symplecticGroup (Fin (m + 1)) (ZMod 2) ↦ M.1 *ᵥ e₀) h12
        have hf12 : (g p₁ * embedSympSucc S₁).1 *ᵥ f₀ = (g p₂ * embedSympSucc S₂).1 *ᵥ f₀ :=
          congrArg (fun M : Matrix.symplecticGroup (Fin (m + 1)) (ZMod 2) ↦ M.1 *ᵥ f₀) h12
        simp only [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, hemb_e, hemb_f, hg_e, hg_f]
          at he12 hf12
        have hp : p₁ = p₂ := Subtype.ext (Prod.ext he12 hf12)
        subst hp
        have hS : embedSympSucc S₁ = embedSympSucc S₂ := mul_left_cancel h12
        exact Prod.ext rfl (embedSympSucc_injective m hS)
      · intro M
        let p : Hyp := ⟨(M.1 *ᵥ e₀, M.1 *ᵥ f₀), by
          rw [mem_symplecticGroup_iff_stdSympForm.mp M.2, hpair0]⟩
        let N := (g p)⁻¹ * M
        have hNe : N.1 *ᵥ e₀ = e₀ := by
          have h1 : (g p).1 *ᵥ (N.1 *ᵥ e₀) = (g p).1 *ᵥ e₀ := by
            rw [Matrix.mulVec_mulVec, ← Submonoid.coe_mul]
            change ((g p) * ((g p)⁻¹ * M)).1 *ᵥ e₀ = _
            rw [mul_inv_cancel_left, hg_e]
          have h2 := congrArg (fun w ↦ (g p)⁻¹.1 *ᵥ w) h1
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
            ← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one, Matrix.one_mul,
            Matrix.one_mulVec] at h2
          exact h2
        have hNf : N.1 *ᵥ f₀ = f₀ := by
          have h1 : (g p).1 *ᵥ (N.1 *ᵥ f₀) = (g p).1 *ᵥ f₀ := by
            rw [Matrix.mulVec_mulVec, ← Submonoid.coe_mul]
            change ((g p) * ((g p)⁻¹ * M)).1 *ᵥ f₀ = _
            rw [mul_inv_cancel_left, hg_f]
          have h2 := congrArg (fun w ↦ (g p)⁻¹.1 *ᵥ w) h1
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
            ← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one, Matrix.one_mul,
            Matrix.one_mulVec] at h2
          exact h2
        obtain ⟨S, hS⟩ := exists_embedSympSucc_of_fix N hNe hNf
        refine ⟨(p, S), ?_⟩
        change g p * embedSympSucc S = M
        rw [← hS]; simp [N]
    have hcard_eq := Nat.card_congr (Equiv.ofBijective φ hφ_bij)
    rw [Nat.card_prod, card_hyperbolic_pairs m, ih] at hcard_eq
    rw [← hcard_eq]
    have hprod : ∏ i ∈ Finset.Icc 1 (m + 1), (2 ^ (2 * i) - 1) =
        (∏ i ∈ Finset.Icc 1 m, (2 ^ (2 * i) - 1)) * (2 ^ (2 * (m + 1)) - 1) := by
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.prod_insert (by simp), mul_comm]
    rw [hprod]
    have hexp : 2 ^ (2 * m + 1) * 2 ^ (m ^ 2) = 2 ^ ((m + 1) ^ 2) := by
      rw [← pow_add]; congr 1; ring
    calc (2 ^ (2 * (m + 1)) - 1) * 2 ^ (2 * m + 1) *
            (2 ^ (m ^ 2) * ∏ i ∈ Finset.Icc 1 m, (2 ^ (2 * i) - 1))
        = (2 ^ (2 * m + 1) * 2 ^ (m ^ 2)) *
            ((∏ i ∈ Finset.Icc 1 m, (2 ^ (2 * i) - 1)) * (2 ^ (2 * (m + 1)) - 1)) := by ring
      _ = 2 ^ ((m + 1) ^ 2) *
            ((∏ i ∈ Finset.Icc 1 m, (2 ^ (2 * i) - 1)) * (2 ^ (2 * (m + 1)) - 1)) := by
          rw [hexp]

/-- Cardinality of the projective Clifford group `ProjectiveCliffordGroup (Fin k)`
(`main.tex:449`). -/
theorem natCard_projectiveCliffordGroup (k : ℕ) :
    Nat.card (ProjectiveCliffordGroup (Fin k)) =
      2 ^ (k ^ 2) * ∏ i ∈ Finset.Icc 1 k, (2 ^ (2 * i) - 1) := by
  rw [Nat.card_congr (projectiveCliffordEquivSymplectic (ι := Fin k)).toEquiv,
    natCard_symplecticGroup_zmod_two]

/-- **Lemma 4 [Uniqueness Lemma]** (`main.tex:437-454`, repaired lower bound `i = 1`):
the order of every $M \in \mathrm{Sp}(2k, 2)$ divides
$2^{k^2} \prod_{i=1}^k (2^{2i} - 1)$. -/
theorem orderOf_symplectic_dvd (k : ℕ) (M : Matrix.symplecticGroup (Fin k) (ZMod 2)) :
    orderOf M ∣ 2 ^ (k ^ 2) * ∏ i ∈ Finset.Icc 1 k, (2 ^ (2 * i) - 1) := by
  rw [← natCard_symplecticGroup_zmod_two]
  exact orderOf_dvd_natCard M

/-- **Lemma 4 [Uniqueness Lemma, projective Clifford form]** (`main.tex:437-454`):
the order of every $U \in \mathrm{Proj\ Cl}_k$ divides
$2^{k^2} \prod_{i=1}^k (2^{2i} - 1)$. -/
theorem orderOf_projectiveClifford_dvd (k : ℕ) (U : ProjectiveCliffordGroup (Fin k)) :
    orderOf U ∣ 2 ^ (k ^ 2) * ∏ i ∈ Finset.Icc 1 k, (2 ^ (2 * i) - 1) := by
  have heq : orderOf U = orderOf (projectiveCliffordEquivSymplectic U) :=
    (MulEquiv.orderOf_eq projectiveCliffordEquivSymplectic U).symm
  rw [heq]
  exact orderOf_symplectic_dvd k _

private lemma prime_dvd_finset_prod {ι : Type*} {p : ℕ} (hp : p.Prime)
    {s : Finset ι} {f : ι → ℕ} (h : p ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at h
    exact absurd (Nat.le_of_dvd (by omega) h) (by have := hp.two_le; omega)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases hp.dvd_mul.mp h with hfa | hfs
    · exact ⟨a, Finset.mem_insert_self _ _, hfa⟩
    · obtain ⟨i, hi, hfi⟩ := ih hfs
      exact ⟨i, Finset.mem_insert_of_mem hi, hfi⟩

/-- **Uniqueness Corollary** (`main.tex:457`): if $p$ is an odd prime not dividing $2^{2i} - 1$
for any $1 \le i < k$, then $p$ cannot divide the order of any element of $\mathrm{Sp}(2m, 2)$
with $m < k$. -/
theorem not_dvd_orderOf_symplectic_of_lt {k m p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hndvd : ∀ i : ℕ, 1 ≤ i → i < k → ¬ p ∣ 2 ^ (2 * i) - 1) (hm : m < k)
    (M : Matrix.symplecticGroup (Fin m) (ZMod 2)) :
    ¬ p ∣ orderOf M := by
  intro hdiv
  have hdvd := dvd_trans hdiv (orderOf_symplectic_dvd m M)
  rcases hp.dvd_mul.mp hdvd with hpow | hprod
  · have h2 : p ∣ 2 := hp.dvd_of_dvd_pow hpow
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
  · obtain ⟨i, hi, hpi⟩ := prime_dvd_finset_prod hp hprod
    rw [Finset.mem_Icc] at hi
    exact hndvd i hi.1 (by omega) hpi

/-- **Formalization Note witness** (`main.tex:439, 446, 454`): the printed lower limit `i = 0` in
$2^{k^2} \prod_{i=0}^k (2^{2i} - 1)$ evaluates to `0` (because the `i = 0` factor is $2^0 - 1 = 0$),
so it never equals $|\mathrm{Sp}(2k, 2)|$. -/
theorem natCard_symplecticGroup_zero_index_ne (k : ℕ) :
    Nat.card (Matrix.symplecticGroup (Fin k) (ZMod 2)) ≠
      2 ^ (k ^ 2) * ∏ i ∈ Finset.Icc 0 k, (2 ^ (2 * i) - 1) := by
  have hzero : ∏ i ∈ Finset.Icc 0 k, (2 ^ (2 * i) - 1) = 0 :=
    Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le k⟩) (by norm_num)
  rw [hzero, mul_zero]
  have hpos : 0 < Nat.card (Matrix.symplecticGroup (Fin k) (ZMod 2)) :=
    Nat.card_pos_iff.mpr ⟨⟨1⟩, Subtype.finite⟩
  omega

end LemmaFour

/-! ### 5. Appendix A Explicit Constructions (`k = 2`, Orders `3` and `5`) -/

section AppendixA

/-- Companion matrix $C_p = \begin{bmatrix} 0 & 1 \\ 1 & 1 \end{bmatrix}$ of $x^2 + x + 1$
(Appendix A(a), Eq. (869)). -/
def appendixCp : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 0
    | 0, 1 => 1
    | 1, 0 => 1
    | 1, 1 => 1

/-- `appendixCp` has multiplicative order `3` (Appendix A(a), line 875). -/
theorem orderOf_appendixCp : orderOf appendixCp = 3 :=
  orderOf_eq_prime (by decide) (by decide)

/-- Explicit symplectic matrix $V \in \mathrm{Sp}(4, 2)$ of order `3`
(Appendix A(a), Eq. (883)). -/
def appendixV : Matrix.symplecticGroup (Fin 2) (ZMod 2) :=
  ⟨Matrix.of fun i j ↦ match i, j with
    | .inl 0, .inl 0 => 0 | .inl 0, .inl 1 => 1
    | .inl 1, .inl 0 => 1 | .inl 1, .inl 1 => 1
    | .inr 0, .inr 0 => 1 | .inr 0, .inr 1 => 1
    | .inr 1, .inr 0 => 1 | .inr 1, .inr 1 => 0
    | _, _ => 0, by rw [SymplecticGroup.mem_iff']; decide⟩

/-- `appendixV` has order `3` (Appendix A(a), line 894). -/
theorem orderOf_appendixV : orderOf appendixV = 3 :=
  orderOf_eq_prime (Subtype.ext (by decide))
    (fun h ↦ by have := congrArg Subtype.val h; revert this; decide)

/-- Primitive polynomial $p(x) = x^4 + x + 1 \in \mathbb{F}_2[x]$ (Appendix A(b), Eq. (900)). -/
def polyF16 : Polynomial (ZMod 2) := X ^ 4 + X + 1

/-- `polyF16` is monic of degree `4`. -/
theorem monic_polyF16 : polyF16.Monic := by
  unfold polyF16
  have hdeg : (X + (1 : Polynomial (ZMod 2))).natDegree <
      (X ^ 4 : Polynomial (ZMod 2)).natDegree := by
    rw [natDegree_X_pow, show (1 : Polynomial (ZMod 2)) = C 1 from (map_one C).symm,
      natDegree_X_add_C]; omega
  rw [add_assoc]
  exact (monic_X_pow 4).add_of_left (degree_lt_degree hdeg)

/-- `polyF16` has degree `4`. -/
theorem natDegree_polyF16 : polyF16.natDegree = 4 := by
  unfold polyF16
  rw [add_assoc, natDegree_add_eq_left_of_natDegree_lt]
  · exact natDegree_X_pow 4
  · rw [natDegree_X_pow, show (1 : Polynomial (ZMod 2)) = C 1 from (map_one C).symm,
      natDegree_X_add_C]; omega

private lemma poly_eq_monic_quad {q : Polynomial (ZMod 2)} (hqm : q.Monic) (hqd : q.natDegree = 2) :
    q = X ^ 2 + C (q.coeff 1) * X + C (q.coeff 0) := by
  have hc2 : q.coeff 2 = 1 := by
    have h := hqm.leadingCoeff; rwa [Polynomial.leadingCoeff, hqd] at h
  ext n
  rcases n with _ | _ | _ | n
  · simp [coeff_X_pow]
  · simp [coeff_X_pow]
  · rw [hc2]; simp [coeff_X_pow]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    simp [coeff_X_pow]

private lemma poly_eq_monic_lin {a : Polynomial (ZMod 2)} (ham : a.Monic) (had : a.natDegree = 1) :
    a = X + C (a.coeff 0) := by
  have hc1 : a.coeff 1 = 1 := by
    have h := ham.leadingCoeff; rwa [Polynomial.leadingCoeff, had] at h
  ext n
  rcases n with _ | _ | n
  · simp [coeff_X]
  · rw [hc1]; simp [coeff_X]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    simp [coeff_X]

/-- `polyF16` is irreducible over `ZMod 2` (Appendix A(b), Eq. (900)). -/
theorem irreducible_polyF16 : Irreducible polyF16 := by
  have hdeg4 : polyF16.natDegree = 4 := natDegree_polyF16
  have hno_root : ∀ x : ZMod 2, ¬ polyF16.IsRoot x := by
    intro x hx
    rw [Polynomial.IsRoot, polyF16] at hx
    simp only [eval_add, eval_pow, eval_X, eval_one] at hx
    revert x hx; decide
  have hno_quad : ∀ q : Polynomial (ZMod 2), q.Monic → q.natDegree = 2 → ¬ q ∣ polyF16 := by
    intro q hq_mon hq_deg ⟨r, hr⟩
    have hr_ne : r ≠ 0 := by
      intro hr0; rw [hr0, mul_zero] at hr
      exact absurd (congrArg Polynomial.natDegree hr) (by simp [hdeg4])
    have hr_mon : r.Monic := by
      have hlead := congrArg Polynomial.leadingCoeff hr
      rw [Polynomial.leadingCoeff_mul, hq_mon.leadingCoeff, one_mul,
        monic_polyF16.leadingCoeff] at hlead
      exact hlead.symm
    have hr_deg : r.natDegree = 2 := by
      have hd := congrArg Polynomial.natDegree hr
      rw [Polynomial.natDegree_mul hq_mon.ne_zero hr_ne, hq_deg, hdeg4] at hd
      omega
    have hq_form := poly_eq_monic_quad hq_mon hq_deg
    have hr_form := poly_eq_monic_quad hr_mon hr_deg
    set a1 := q.coeff 1; set a0 := q.coeff 0; set b1 := r.coeff 1; set b0 := r.coeff 0
    have hexp : polyF16 =
        X ^ 4 + C (a1 + b1) * X ^ 3 + C (a0 + b0 + a1 * b1) * X ^ 2 +
          C (a1 * b0 + a0 * b1) * X + C (a0 * b0) := by
      rw [hr, hq_form, hr_form]
      simp only [map_add, map_mul]
      ring
    have hc0 := congrArg (fun p : Polynomial (ZMod 2) ↦ p.coeff 0) hexp
    have hc1 := congrArg (fun p : Polynomial (ZMod 2) ↦ p.coeff 1) hexp
    have hc2 := congrArg (fun p : Polynomial (ZMod 2) ↦ p.coeff 2) hexp
    have hc3 := congrArg (fun p : Polynomial (ZMod 2) ↦ p.coeff 3) hexp
    simp only [polyF16, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_one, coeff_C,
      mul_zero, mul_one, zero_add, add_zero, ↓reduceIte,
      show (0 : ℕ) ≠ 4 by decide, show (1 : ℕ) ≠ 4 by decide, show (2 : ℕ) ≠ 4 by decide,
      show (3 : ℕ) ≠ 4 by decide, show (0 : ℕ) ≠ 3 by decide, show (1 : ℕ) ≠ 3 by decide,
      show (2 : ℕ) ≠ 3 by decide, show (0 : ℕ) ≠ 2 by decide, show (1 : ℕ) ≠ 2 by decide,
      show (3 : ℕ) ≠ 2 by decide, show (1 : ℕ) ≠ 0 by decide,
      show (2 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 0 by decide]
      at hc0 hc1 hc2 hc3
    have hkill : ∀ x1 x0 y1 y0 : ZMod 2,
        1 = x0 * y0 → 1 = x1 * y0 + x0 * y1 → 0 = x0 + y0 + x1 * y1 → 0 = x1 + y1 → False := by
      decide
    exact hkill a1 a0 b1 b0 hc0 hc1 hc2 hc3
  rw [irreducible_iff]
  refine ⟨fun hu ↦ by
    have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, ?_⟩
  intro a b hab
  have ha0 : a ≠ 0 := by intro h; rw [h, zero_mul] at hab; exact monic_polyF16.ne_zero hab
  have hb0 : b ≠ 0 := by intro h; rw [h, mul_zero] at hab; exact monic_polyF16.ne_zero hab
  have hdeg_sum : a.natDegree + b.natDegree = 4 := by
    rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg4]
  by_cases ha_deg : a.natDegree = 0
  · left
    exact Polynomial.isUnit_iff_degree_eq_zero.mpr
      (by rw [Polynomial.degree_eq_natDegree ha0, ha_deg]; rfl)
  by_cases hb_deg : b.natDegree = 0
  · right
    exact Polynomial.isUnit_iff_degree_eq_zero.mpr
      (by rw [Polynomial.degree_eq_natDegree hb0, hb_deg]; rfl)
  by_cases ha1 : a.natDegree = 1
  · exfalso
    have ham : a.Monic := by
      have hne : a.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr ha0
      change a.leadingCoeff = 1; generalize a.leadingCoeff = c at hne; revert c hne; decide
    have hroot : polyF16.IsRoot (a.coeff 0) := by
      rw [Polynomial.IsRoot, hab, eval_mul]
      have hev : a.eval (a.coeff 0) = 0 := by
        have hlin : (X + C (a.coeff 0)).eval (a.coeff 0) = 0 := by
          rw [eval_add, eval_X, eval_C]; generalize a.coeff 0 = c; revert c; decide
        rwa [← poly_eq_monic_lin ham ha1] at hlin
      rw [hev, zero_mul]
    exact hno_root (a.coeff 0) hroot
  by_cases hb1 : b.natDegree = 1
  · exfalso
    have hbm : b.Monic := by
      have hne : b.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hb0
      change b.leadingCoeff = 1; generalize b.leadingCoeff = c at hne; revert c hne; decide
    have hroot : polyF16.IsRoot (b.coeff 0) := by
      rw [Polynomial.IsRoot, hab, eval_mul]
      have hev : b.eval (b.coeff 0) = 0 := by
        have hlin : (X + C (b.coeff 0)).eval (b.coeff 0) = 0 := by
          rw [eval_add, eval_X, eval_C]; generalize b.coeff 0 = c; revert c; decide
        rwa [← poly_eq_monic_lin hbm hb1] at hlin
      rw [hev, mul_zero]
    exact hno_root (b.coeff 0) hroot
  · exfalso
    have ha2 : a.natDegree = 2 := by omega
    have ha_mon : a.Monic := by
      have hne : a.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr ha0
      change a.leadingCoeff = 1; generalize a.leadingCoeff = c at hne; revert c hne; decide
    exact hno_quad a ha_mon ha2 ⟨b, hab⟩

/-- Residue class $\alpha = x \bmod (x^4 + x + 1)$ in $\mathbb{F}_{16}$
(Appendix A(b), line 903). -/
def alphaF16 : AdjoinRoot polyF16 := AdjoinRoot.root polyF16

private lemma char2_F16 : (2 : AdjoinRoot polyF16) = 0 := by
  have h : AdjoinRoot.of polyF16 (2 : ZMod 2) = 0 := by
    rw [show (2 : ZMod 2) = 0 by decide, map_zero]
  rw [map_ofNat] at h
  exact h

/-- Characteristic-2 relation $\alpha^4 = \alpha + 1$ in $\mathbb{F}_{16}$. -/
theorem alphaF16_pow_four : alphaF16 ^ 4 = alphaF16 + 1 := by
  have hroot : Polynomial.eval₂ (AdjoinRoot.of polyF16) alphaF16 (X ^ 4 + X + 1) = 0 :=
    AdjoinRoot.eval₂_root polyF16
  rw [Polynomial.eval₂_add, Polynomial.eval₂_add, Polynomial.eval₂_pow,
    Polynomial.eval₂_X, Polynomial.eval₂_one] at hroot
  have h2 := char2_F16
  linear_combination hroot - (alphaF16 + 1) * h2

/-- Trace linear functional $\mathrm{Tr}_{\mathbb{F}_{16}/\mathbb{F}_2}$ on
`AdjoinRoot polyF16` (Appendix A(b), Eq. (915)). -/
def traceF16 : AdjoinRoot polyF16 →ₗ[ZMod 2] ZMod 2 :=
  Algebra.trace (ZMod 2) (AdjoinRoot polyF16)

/-- Non-degenerate alternating bilinear form
$B(a, b) = \mathrm{Tr}_{\mathbb{F}_{16}/\mathbb{F}_2}(\alpha (a b^4 - a^4 b))$ on
$\mathbb{F}_{16}$ (Appendix A(b), Eq. (915)). -/
def appendixTraceFormF16 (a b : AdjoinRoot polyF16) : ZMod 2 :=
  traceF16 (alphaF16 * (a * b ^ 4 - a ^ 4 * b))

/-- Symplectic basis $\{1, \alpha^5, \alpha^3, \alpha^4\}$ of $\mathbb{F}_{16}$
(Appendix A(b), line 925). -/
def appendixBasisF16 : Fin 2 ⊕ Fin 2 → AdjoinRoot polyF16
  | .inl 0 => 1
  | .inl 1 => alphaF16 ^ 5
  | .inr 0 => alphaF16 ^ 3
  | .inr 1 => alphaF16 ^ 4

/-- Explicit symplectic matrix $W \in \mathrm{Sp}(4, 2)$ of order `5`
(Appendix A(b), Eq. (939)). -/
def appendixW : Matrix.symplecticGroup (Fin 2) (ZMod 2) :=
  ⟨Matrix.of fun i j ↦ match i, j with
    | .inl 0, .inl 0 => 0 | .inl 0, .inl 1 => 0 | .inl 0, .inr 0 => 1 | .inl 0, .inr 1 => 0
    | .inl 1, .inl 0 => 0 | .inl 1, .inl 1 => 1 | .inl 1, .inr 0 => 1 | .inl 1, .inr 1 => 0
    | .inr 0, .inl 0 => 1 | .inr 0, .inl 1 => 0 | .inr 0, .inr 0 => 1 | .inr 0, .inr 1 => 1
    | .inr 1, .inl 0 => 0 | .inr 1, .inl 1 => 1 | .inr 1, .inr 0 => 1 | .inr 1, .inr 1 => 1,
    by rw [SymplecticGroup.mem_iff']; decide⟩

/-- `appendixW` has order `5` (Appendix A(b), line 949). -/
theorem orderOf_appendixW : orderOf appendixW = 5 :=
  @orderOf_eq_prime _ _ appendixW 5 ⟨by decide⟩ (Subtype.ext (by decide))
    (fun h ↦ by have := congrArg Subtype.val h; revert this; decide)

private lemma alphaF16_pow_table :
    alphaF16 ^ 5 = alphaF16 ^ 2 + alphaF16 ∧
    alphaF16 ^ 6 = alphaF16 ^ 3 + alphaF16 ^ 2 ∧
    alphaF16 ^ 7 = alphaF16 ^ 3 + alphaF16 + 1 ∧
    alphaF16 ^ 8 = alphaF16 ^ 2 + 1 ∧
    alphaF16 ^ 9 = alphaF16 ^ 3 + alphaF16 ∧
    alphaF16 ^ 10 = alphaF16 ^ 2 + alphaF16 + 1 ∧
    alphaF16 ^ 11 = alphaF16 ^ 3 + alphaF16 ^ 2 + alphaF16 ∧
    alphaF16 ^ 12 = alphaF16 ^ 3 + alphaF16 ^ 2 + alphaF16 + 1 ∧
    alphaF16 ^ 13 = alphaF16 ^ 3 + alphaF16 ^ 2 + 1 ∧
    alphaF16 ^ 14 = alphaF16 ^ 3 + 1 ∧
    alphaF16 ^ 15 = 1 := by
  have h2 := char2_F16
  have h4 := alphaF16_pow_four
  have h5 : alphaF16 ^ 5 = alphaF16 ^ 2 + alphaF16 := by
    calc alphaF16 ^ 5 = alphaF16 ^ 4 * alphaF16 := by ring
      _ = (alphaF16 + 1) * alphaF16 := by rw [h4]
      _ = alphaF16 ^ 2 + alphaF16 := by ring
  have h6 : alphaF16 ^ 6 = alphaF16 ^ 3 + alphaF16 ^ 2 := by
    calc alphaF16 ^ 6 = alphaF16 ^ 5 * alphaF16 := by ring
      _ = (alphaF16 ^ 2 + alphaF16) * alphaF16 := by rw [h5]
      _ = alphaF16 ^ 3 + alphaF16 ^ 2 := by ring
  have h7 : alphaF16 ^ 7 = alphaF16 ^ 3 + alphaF16 + 1 := by
    calc alphaF16 ^ 7 = alphaF16 ^ 6 * alphaF16 := by ring
      _ = (alphaF16 ^ 3 + alphaF16 ^ 2) * alphaF16 := by rw [h6]
      _ = alphaF16 ^ 4 + alphaF16 ^ 3 := by ring
      _ = (alphaF16 + 1) + alphaF16 ^ 3 := by rw [h4]
      _ = alphaF16 ^ 3 + alphaF16 + 1 := by ring
  have h8 : alphaF16 ^ 8 = alphaF16 ^ 2 + 1 := by
    calc alphaF16 ^ 8 = (alphaF16 ^ 4) ^ 2 := by ring
      _ = (alphaF16 + 1) ^ 2 := by rw [h4]
      _ = alphaF16 ^ 2 + 1 + 2 * alphaF16 := by ring
      _ = alphaF16 ^ 2 + 1 := by rw [h2]; ring
  have h9 : alphaF16 ^ 9 = alphaF16 ^ 3 + alphaF16 := by
    calc alphaF16 ^ 9 = alphaF16 ^ 8 * alphaF16 := by ring
      _ = (alphaF16 ^ 2 + 1) * alphaF16 := by rw [h8]
      _ = alphaF16 ^ 3 + alphaF16 := by ring
  have h10 : alphaF16 ^ 10 = alphaF16 ^ 2 + alphaF16 + 1 := by
    calc alphaF16 ^ 10 = alphaF16 ^ 9 * alphaF16 := by ring
      _ = (alphaF16 ^ 3 + alphaF16) * alphaF16 := by rw [h9]
      _ = alphaF16 ^ 4 + alphaF16 ^ 2 := by ring
      _ = (alphaF16 + 1) + alphaF16 ^ 2 := by rw [h4]
      _ = alphaF16 ^ 2 + alphaF16 + 1 := by ring
  have h11 : alphaF16 ^ 11 = alphaF16 ^ 3 + alphaF16 ^ 2 + alphaF16 := by
    calc alphaF16 ^ 11 = alphaF16 ^ 10 * alphaF16 := by ring
      _ = (alphaF16 ^ 2 + alphaF16 + 1) * alphaF16 := by rw [h10]
      _ = alphaF16 ^ 3 + alphaF16 ^ 2 + alphaF16 := by ring
  have h12 : alphaF16 ^ 12 = alphaF16 ^ 3 + alphaF16 ^ 2 + alphaF16 + 1 := by
    calc alphaF16 ^ 12 = alphaF16 ^ 11 * alphaF16 := by ring
      _ = (alphaF16 ^ 3 + alphaF16 ^ 2 + alphaF16) * alphaF16 := by rw [h11]
      _ = alphaF16 ^ 4 + alphaF16 ^ 3 + alphaF16 ^ 2 := by ring
      _ = (alphaF16 + 1) + alphaF16 ^ 3 + alphaF16 ^ 2 := by rw [h4]
      _ = alphaF16 ^ 3 + alphaF16 ^ 2 + alphaF16 + 1 := by ring
  have h13 : alphaF16 ^ 13 = alphaF16 ^ 3 + alphaF16 ^ 2 + 1 := by
    calc alphaF16 ^ 13 = alphaF16 ^ 12 * alphaF16 := by ring
      _ = (alphaF16 ^ 3 + alphaF16 ^ 2 + alphaF16 + 1) * alphaF16 := by rw [h12]
      _ = alphaF16 ^ 4 + alphaF16 ^ 3 + alphaF16 ^ 2 + alphaF16 := by ring
      _ = (alphaF16 + 1) + alphaF16 ^ 3 + alphaF16 ^ 2 + alphaF16 := by rw [h4]
      _ = alphaF16 ^ 3 + alphaF16 ^ 2 + 1 + 2 * alphaF16 := by ring
      _ = alphaF16 ^ 3 + alphaF16 ^ 2 + 1 := by rw [h2]; ring
  have h14 : alphaF16 ^ 14 = alphaF16 ^ 3 + 1 := by
    calc alphaF16 ^ 14 = alphaF16 ^ 13 * alphaF16 := by ring
      _ = (alphaF16 ^ 3 + alphaF16 ^ 2 + 1) * alphaF16 := by rw [h13]
      _ = alphaF16 ^ 4 + alphaF16 ^ 3 + alphaF16 := by ring
      _ = (alphaF16 + 1) + alphaF16 ^ 3 + alphaF16 := by rw [h4]
      _ = alphaF16 ^ 3 + 1 + 2 * alphaF16 := by ring
      _ = alphaF16 ^ 3 + 1 := by rw [h2]; ring
  have h15 : alphaF16 ^ 15 = 1 := by
    calc alphaF16 ^ 15 = alphaF16 ^ 14 * alphaF16 := by ring
      _ = (alphaF16 ^ 3 + 1) * alphaF16 := by rw [h14]
      _ = alphaF16 ^ 4 + alphaF16 := by ring
      _ = (alphaF16 + 1) + alphaF16 := by rw [h4]
      _ = 1 + 2 * alphaF16 := by ring
      _ = 1 := by rw [h2]; ring
  exact ⟨h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩

/-- Verification of Eq. (929)–(933) in Appendix A(b): multiplication by $\alpha^3$ on the basis
$\{1, \alpha^5, \alpha^3, \alpha^4\}$ has column matrix `appendixW`. -/
theorem appendixW_action_on_appendixBasisF16 (j : Fin 2 ⊕ Fin 2) :
    alphaF16 ^ 3 * appendixBasisF16 j =
      ∑ i : Fin 2 ⊕ Fin 2, (appendixW.1 i j) • appendixBasisF16 i := by
  have h2 := char2_F16
  have h4 := alphaF16_pow_four
  have htab := alphaF16_pow_table
  rcases j with a | a <;> fin_cases a
  · simp only [appendixBasisF16, appendixW, Fintype.sum_sum_type, Fin.sum_univ_two,
      Matrix.of_apply, zero_smul, one_smul, zero_add, add_zero, mul_one]
  · simp only [appendixBasisF16, appendixW, Fintype.sum_sum_type, Fin.sum_univ_two,
      Matrix.of_apply, zero_smul, one_smul, zero_add]
    calc alphaF16 ^ 3 * alphaF16 ^ 5 = alphaF16 ^ 8 := by ring
      _ = alphaF16 ^ 2 + 1 := htab.2.2.2.1
      _ = (alphaF16 ^ 2 + alphaF16) + (alphaF16 + 1) - 2 * alphaF16 := by ring
      _ = alphaF16 ^ 5 + alphaF16 ^ 4 := by rw [htab.1, h4, h2]; ring
  · simp only [appendixBasisF16, appendixW, Fintype.sum_sum_type, Fin.sum_univ_two,
      Matrix.of_apply, one_smul]
    calc alphaF16 ^ 3 * alphaF16 ^ 3 = alphaF16 ^ 6 := by ring
      _ = alphaF16 ^ 3 + alphaF16 ^ 2 := htab.2.1
      _ = 1 + (alphaF16 ^ 2 + alphaF16) + alphaF16 ^ 3 + (alphaF16 + 1) -
            2 * (alphaF16 + 1) := by ring
      _ = (1 + alphaF16 ^ 5) + (alphaF16 ^ 3 + alphaF16 ^ 4) := by
          rw [htab.1, h4, h2]; ring
  · simp only [appendixBasisF16, appendixW, Fintype.sum_sum_type, Fin.sum_univ_two,
      Matrix.of_apply, zero_smul, one_smul, zero_add, add_zero]
    calc alphaF16 ^ 3 * alphaF16 ^ 4 = alphaF16 ^ 7 := by ring
      _ = alphaF16 ^ 3 + alphaF16 + 1 := htab.2.2.1
      _ = alphaF16 ^ 3 + alphaF16 ^ 4 := by rw [h4]; ring

private lemma traceF16_basis_vals :
    traceF16 1 = 0 ∧ traceF16 alphaF16 = 0 ∧
      traceF16 (alphaF16 ^ 2) = 0 ∧ traceF16 (alphaF16 ^ 3) = 1 := by
  let pb := AdjoinRoot.powerBasis' monic_polyF16
  have hdim : pb.dim = 4 := by simp [pb, natDegree_polyF16]
  have htr : ∀ x : AdjoinRoot polyF16,
      traceF16 x = ∑ i : Fin pb.dim, pb.basis.repr (x * pb.basis i) i := fun x ↦ by
    change Algebra.trace (ZMod 2) (AdjoinRoot polyF16) x = _
    rw [Algebra.trace_eq_matrix_trace pb.basis]
    simp only [Matrix.trace, Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul]
  have h4 := alphaF16_pow_four
  have htab := alphaF16_pow_table
  have hbasis : ∀ (i : Fin pb.dim), pb.basis i = alphaF16 ^ (i : ℕ) := fun i ↦ by
    simp [pb, alphaF16]
  have hrepr_pow : ∀ (k : ℕ) (hk : k < pb.dim) (i : Fin pb.dim),
      pb.basis.repr (alphaF16 ^ k) i = if (i : ℕ) = k then 1 else 0 := by
    intro k hk i
    rw [← hbasis ⟨k, hk⟩, pb.basis.repr_self, Finsupp.single_apply]
    by_cases h : (⟨k, hk⟩ : Fin pb.dim) = i
    · subst h; simp
    · have hne : (i : ℕ) ≠ k := fun heq ↦ h (Fin.ext heq.symm)
      simp [h, hne]
  have hfin4 : ∀ f : Fin pb.dim → ZMod 2,
      ∑ i : Fin pb.dim, f i =
        f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ := by
    intro f
    have hset : (Finset.univ : Finset (Fin pb.dim)) =
        {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩} := by
      ext ⟨n, hn⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        Fin.mk.injEq, true_iff]; omega
    rw [hset, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_pair (by intro h; simp at h)]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [htr, hfin4]
    simp only [hbasis, one_mul, hrepr_pow 0 (by omega), hrepr_pow 1 (by omega),
      hrepr_pow 2 (by omega), hrepr_pow 3 (by omega), ↓reduceIte]
    decide
  · rw [htr, hfin4]
    simp only [hbasis]
    have e0 : alphaF16 * alphaF16 ^ 0 = alphaF16 ^ 1 := by ring
    have e1 : alphaF16 * alphaF16 ^ 1 = alphaF16 ^ 2 := by ring
    have e2 : alphaF16 * alphaF16 ^ 2 = alphaF16 ^ 3 := by ring
    have e3 : alphaF16 * alphaF16 ^ 3 = alphaF16 ^ 1 + alphaF16 ^ 0 := by
      calc alphaF16 * alphaF16 ^ 3 = alphaF16 ^ 4 := by ring
        _ = alphaF16 ^ 1 + alphaF16 ^ 0 := by rw [h4]; ring
    rw [e0, e1, e2, e3, map_add, Finsupp.add_apply]
    simp only [hrepr_pow 0 (by omega), hrepr_pow 1 (by omega), hrepr_pow 2 (by omega),
      hrepr_pow 3 (by omega)]
    norm_num
  · rw [htr, hfin4]
    simp only [hbasis]
    have e0 : alphaF16 ^ 2 * alphaF16 ^ 0 = alphaF16 ^ 2 := by ring
    have e1 : alphaF16 ^ 2 * alphaF16 ^ 1 = alphaF16 ^ 3 := by ring
    have e2 : alphaF16 ^ 2 * alphaF16 ^ 2 = alphaF16 ^ 1 + alphaF16 ^ 0 := by
      calc alphaF16 ^ 2 * alphaF16 ^ 2 = alphaF16 ^ 4 := by ring
        _ = alphaF16 ^ 1 + alphaF16 ^ 0 := by rw [h4]; ring
    have e3 : alphaF16 ^ 2 * alphaF16 ^ 3 = alphaF16 ^ 2 + alphaF16 ^ 1 := by
      calc alphaF16 ^ 2 * alphaF16 ^ 3 = alphaF16 ^ 5 := by ring
        _ = alphaF16 ^ 2 + alphaF16 ^ 1 := by rw [htab.1]; ring
    rw [e0, e1, e2, e3, map_add, map_add, Finsupp.add_apply, Finsupp.add_apply]
    simp only [hrepr_pow 0 (by omega), hrepr_pow 1 (by omega), hrepr_pow 2 (by omega),
      hrepr_pow 3 (by omega)]
    norm_num
  · rw [htr, hfin4]
    simp only [hbasis]
    have e0 : alphaF16 ^ 3 * alphaF16 ^ 0 = alphaF16 ^ 3 := by ring
    have e1 : alphaF16 ^ 3 * alphaF16 ^ 1 = alphaF16 ^ 1 + alphaF16 ^ 0 := by
      calc alphaF16 ^ 3 * alphaF16 ^ 1 = alphaF16 ^ 4 := by ring
        _ = alphaF16 ^ 1 + alphaF16 ^ 0 := by rw [h4]; ring
    have e2 : alphaF16 ^ 3 * alphaF16 ^ 2 = alphaF16 ^ 2 + alphaF16 ^ 1 := by
      calc alphaF16 ^ 3 * alphaF16 ^ 2 = alphaF16 ^ 5 := by ring
        _ = alphaF16 ^ 2 + alphaF16 ^ 1 := by rw [htab.1]; ring
    have e3 : alphaF16 ^ 3 * alphaF16 ^ 3 = alphaF16 ^ 3 + alphaF16 ^ 2 := by
      calc alphaF16 ^ 3 * alphaF16 ^ 3 = alphaF16 ^ 6 := by ring
        _ = alphaF16 ^ 3 + alphaF16 ^ 2 := htab.2.1
    rw [e0, e1, e2, e3, map_add, map_add, map_add, Finsupp.add_apply, Finsupp.add_apply,
      Finsupp.add_apply]
    simp only [hrepr_pow 0 (by omega), hrepr_pow 1 (by omega), hrepr_pow 2 (by omega),
      hrepr_pow 3 (by omega)]
    norm_num; decide

/-- Verification of Eq. (922) in Appendix A(b): the basis `{1, α^5, α^3, α^4}` is symplectic
with respect to `appendixTraceFormF16`, i.e.,
$B(\text{basis}_i, \text{basis}_j) = J_{ij}$. -/
theorem appendixTraceFormF16_basis (i j : Fin 2 ⊕ Fin 2) :
    appendixTraceFormF16 (appendixBasisF16 i) (appendixBasisF16 j) =
      Matrix.J (Fin 2) (ZMod 2) i j := by
  have h2 := char2_F16
  have h4 := alphaF16_pow_four
  have htab := alphaF16_pow_table
  have htr := traceF16_basis_vals
  have hneg : ∀ x : AdjoinRoot polyF16, -x = x := fun x ↦ by
    calc -x = -x + 2 * x := by rw [h2]; ring
      _ = x := by ring
  have hpow_mod : ∀ r : ℕ, alphaF16 ^ r = alphaF16 ^ (r % 15) := fun r ↦ by
    conv_lhs => rw [← Nat.div_add_mod r 15]
    rw [pow_add, pow_mul, htab.2.2.2.2.2.2.2.2.2.2, one_pow, one_mul]
  have htr_pow : ∀ r : ℕ,
      traceF16 (alphaF16 ^ r) =
        if r % 15 ∈ ({3, 6, 7, 9, 11, 12, 13, 14} : Finset ℕ) then 1 else 0 := by
    intro r
    rw [hpow_mod r]
    have hlt : r % 15 < 15 := Nat.mod_lt r (by omega)
    generalize r % 15 = m at hlt
    interval_cases m <;>
      simp [htr.1, htr.2.1, htr.2.2.1, htr.2.2.2, h4, htab.1, htab.2.1, htab.2.2.1,
        htab.2.2.2.1, htab.2.2.2.2.1, htab.2.2.2.2.2.1, htab.2.2.2.2.2.2.1,
        htab.2.2.2.2.2.2.2.1, htab.2.2.2.2.2.2.2.2.1, htab.2.2.2.2.2.2.2.2.2.1,
        map_add]
  have hJ : ∀ i j : Fin 2 ⊕ Fin 2, Matrix.J (Fin 2) (ZMod 2) i j =
      match i, j with
      | .inl a, .inr b => if a = b then 1 else 0
      | .inr a, .inl b => if a = b then 1 else 0
      | _, _ => 0 := by
    intro a b
    rcases a with a | a <;> rcases b with b | b <;> fin_cases a <;> fin_cases b <;> decide
  rw [hJ]
  rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
    simp only [appendixTraceFormF16, appendixBasisF16, sub_eq_add_neg, hneg, mul_add, map_add,
      one_pow, one_mul, mul_one, ← pow_mul, ← pow_succ', ← pow_add]
  all_goals
    try rw [htr.2.1]
  all_goals
    try rw [htr_pow, htr_pow]
  all_goals
    try rw [htr_pow]
  all_goals decide

end AppendixA

end Papers.arxiv_2602_13395
