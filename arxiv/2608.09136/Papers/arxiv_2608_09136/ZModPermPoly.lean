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

public import Papers.arxiv_2608_09136.CompletePermutation

import TauCeti.Data.ZMod.Count
import TauCeti.Data.ZMod.LocalRing

/-!
# Permutation and Complete Permutation Polynomials over $\mathbb{Z}_n$

This module formalizes Section 3 of A. Telveenus, *"Permutation Polynomials over $\mathbb{Z}_n$ and
T-quaternion Rings"* (`arXiv:2608.09136v2`), characterizing and enumerating linear, quadratic, and
cubic permutation polynomials and complete permutation polynomials over modular integer rings
$\mathbb{Z}_n$:

1. **Absence of quadratic permutation polynomials over $\mathbb{Z}_p$**: for every odd prime
   $p > 2$ (and in particular $p > 3$), no polynomial of exact natural degree $2$ in
   $(\mathbb{Z}/p\mathbb{Z})[X]$ permutes $\mathbb{Z}/p\mathbb{Z}$.
2. **Hensel reduction and coefficient criteria over $\mathbb{Z}_{p^e}$ ($p > 3$ prime, $e > 1$)**:
   if $f \in (\mathbb{Z}/p^e\mathbb{Z})[X]$ is a permutation polynomial, its reduction modulo $p$
   permutes $\mathbb{Z}/p\mathbb{Z}$ and has nowhere-vanishing formal derivative on
   $\mathbb{Z}/p\mathbb{Z}$. Combining a finite-field square-set intersection bound for depressed
   cubics with the odd-prime quadratic obstruction shows that for $p > 3$ prime and $e > 1$,
   $A X^3 + B X^2 + C_0 X + D \in (\mathbb{Z}/p^e\mathbb{Z})[X]$ permutes $\mathbb{Z}/p^e\mathbb{Z}$
   if and only if $A$ and $B$ are non-units and $C_0$ is a unit.
3. **Exact enumeration of low-degree permutation and complete permutation polynomials**:
   - Over $\mathbb{Z}_n$, there are $n \phi(n)$ linear permutation polynomials for every $n > 1$
     (and $n \phi(n)$ bijective affine maps $x \mapsto a x + b$ for every $n > 0$, including the
     trivial ring $n = 1$ where all polynomials have natural degree $0$).
   - Over $\mathbb{Z}_{p^e}$ with prime $p > 3$ and $e > 1$ ($n = p^e$), there are $n \phi(n)$
     linear, $(n - \phi(n) - 1) n \phi(n)$ quadratic, and
     $(n - \phi(n) - 1)(n - \phi(n)) n \phi(n)$ cubic permutation polynomials.
   - Over $\mathbb{Z}_{p^e}$ ($p$ prime, $e > 0$), the number of twin units $u$ with both $u$ and
     $u + 1$ invertible equals $\phi(p^e) - p^{e - 1} = p^{e - 1}(p - 2)$, yielding for $n = p^e$
     ($p > 3$ prime, $e > 1$) the counts $n(\phi(n) - p^{e - 1})$,
     $(n - \phi(n) - 1) n (\phi(n) - p^{e - 1})$, and
     $(n - \phi(n) - 1)(n - \phi(n)) n (\phi(n) - p^{e - 1})$ of linear, quadratic, and cubic
     complete permutation polynomials, instantiated concretely at $n = 25 = 5^2$.

## Main declarations

- `TQuaternion.natCard_isUnit_and_isUnit_add_one_prime_pow`: twin-unit count
  $|\{u \in \mathbb{Z}/p^e\mathbb{Z} \mid u, u + 1 \in (\mathbb{Z}/p^e\mathbb{Z})^\times\}| =
  \phi(p^e) - p^{e - 1}$ for prime $p$ and $e > 0$.
- `TQuaternion.isPermutation_map_of_surjective`: reduction of a permutation polynomial along a
  surjective ring homomorphism onto a finite semiring.
- `TQuaternion.not_isPermutation_of_natDegree_eq_two_zmod_prime`,
  `TQuaternion.not_exists_quadratic_isPermutation_zmod_prime`,
  `TQuaternion.natCard_quadratic_isPermutation_zmod_prime`: nonexistence of quadratic permutation
  polynomials over $\mathbb{Z}/p\mathbb{Z}$ for odd primes $p$.
- `TQuaternion.quadratic_isPermutation_zmod_prime_pow_iff`,
  `TQuaternion.cubic_isPermutation_zmod_prime_pow_iff`,
  `TQuaternion.quadratic_isCompletePermutation_zmod_prime_pow_iff`,
  `TQuaternion.cubic_isCompletePermutation_zmod_prime_pow_iff`: coefficient characterizations over
  $\mathbb{Z}/p^e\mathbb{Z}$ ($p > 3$ prime, $e > 1$).
- `TQuaternion.natCard_linear_isPermutation_zmod`, `TQuaternion.natCard_affine_bijective_zmod`:
  enumeration of linear permutation polynomials ($n > 1$) and affine bijections ($n > 0$) over
  $\mathbb{Z}/n\mathbb{Z}$.
- `TQuaternion.natCard_linear_isPermutation_zmod_prime_pow`,
  `TQuaternion.natCard_quadratic_isPermutation_zmod_prime_pow`,
  `TQuaternion.natCard_cubic_isPermutation_zmod_prime_pow`,
  `TQuaternion.natCard_lowDegree_isPermutation_zmod_prime_pow`: counts of degree-$1, 2, 3$
  permutation polynomials over $\mathbb{Z}_{p^e}$ ($p > 3$ prime, $e > 1$).
- `TQuaternion.natCard_linear_isCompletePermutation_zmod_prime_pow`,
  `TQuaternion.natCard_quadratic_isCompletePermutation_zmod_prime_pow`,
  `TQuaternion.natCard_cubic_isCompletePermutation_zmod_prime_pow`,
  `TQuaternion.natCard_lowDegree_isCompletePermutation_zmod_prime_pow`: counts of degree-$1, 2, 3$
  complete permutation polynomials over $\mathbb{Z}_{p^e}$ ($p > 3$ prime, $e > 1$).
- `TQuaternion.natCard_lowDegree_isPermutation_zmod_25`,
  `TQuaternion.natCard_lowDegree_isCompletePermutation_zmod_25`,
  `TQuaternion.isCompletePermutation_cubic_witness_zmod_25`: concrete $n = 25$ benchmarks and
  explicit cubic complete permutation witness $5 X^3 + 5 X^2 + X \in (\mathbb{Z}/25\mathbb{Z})[X]$.

## Source correspondence

- Section 3 (`T-quaternions.tex`, lines 159–204):
  - `\label{rd25}` (Theorem 13, lines 162–187):
    `TQuaternion.quadratic_isPermutation_zmod_prime_pow_iff`,
    `TQuaternion.cubic_isPermutation_zmod_prime_pow_iff`,
    `TQuaternion.natCard_linear_isPermutation_zmod_prime_pow`,
    `TQuaternion.natCard_quadratic_isPermutation_zmod_prime_pow`,
    `TQuaternion.natCard_cubic_isPermutation_zmod_prime_pow`,
    `TQuaternion.natCard_lowDegree_isPermutation_zmod_prime_pow`.
  - Proposition 14 (lines 188–193):
    `TQuaternion.not_isPermutation_of_natDegree_eq_two_zmod_prime`,
    `TQuaternion.not_exists_quadratic_isPermutation_zmod_prime`,
    `TQuaternion.natCard_quadratic_isPermutation_zmod_prime`.
  - Remark 1 (lines 194–196):
    `TQuaternion.natCard_linear_isPermutation_zmod`,
    `TQuaternion.natCard_affine_bijective_zmod`.
  - Theorem 15 (lines 197–203):
    `TQuaternion.natCard_isUnit_and_isUnit_add_one_prime_pow`,
    `TQuaternion.quadratic_isCompletePermutation_zmod_prime_pow_iff`,
    `TQuaternion.cubic_isCompletePermutation_zmod_prime_pow_iff`,
    `TQuaternion.natCard_linear_isCompletePermutation_zmod_prime_pow`,
    `TQuaternion.natCard_quadratic_isCompletePermutation_zmod_prime_pow`,
    `TQuaternion.natCard_cubic_isCompletePermutation_zmod_prime_pow`,
    `TQuaternion.natCard_lowDegree_isCompletePermutation_zmod_prime_pow`.
-/

@[expose] public section

open Finset Polynomial
open scoped Polynomial

namespace Papers.«arxiv_2608_09136»

namespace TQuaternion

section TwinUnitsZMod

private lemma zmod_natCast_ne_zero_of_pos_of_lt {m n : ℕ} (hm : 0 < m) (hmn : m < n) :
    (m : ZMod n) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt hm hmn

/-- For every prime $p$ and positive exponent $e > 0$, the number of twin units
$u \in \mathbb{Z}/p^e\mathbb{Z}$ such that both $u$ and $u + 1$ are invertible in
$\mathbb{Z}/p^e\mathbb{Z}$ equals $\phi(p^e) - p^{e - 1} = p^{e - 1}(p - 2)$. -/
theorem natCard_isUnit_and_isUnit_add_one_prime_pow {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    Nat.card {u : ZMod (p ^ e) // IsUnit u ∧ IsUnit (u + 1)} =
      (p ^ e).totient - p ^ (e - 1) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  let hdiv : p ∣ p ^ e := dvd_pow_self p (Nat.ne_of_gt he)
  have hcast : ∀ u : ZMod (p ^ e), ZMod.castHom hdiv (ZMod p) u = (u.val : ZMod p) := fun u ↦ by
    rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  have hiff : ∀ u : ZMod (p ^ e),
      (IsUnit u ∧ IsUnit (u + 1)) ↔ (u.val : ZMod p) ≠ 0 ∧ (u.val : ZMod p) + 1 ≠ 0 := fun u ↦ by
    rw [ZMod.isUnit_prime_pow_iff_castHom_ne_zero p e he u,
      ZMod.isUnit_prime_pow_iff_castHom_ne_zero p e he (u + 1), map_add, map_one, hcast]
  have hbase : #{y : ZMod p | y ≠ 0 ∧ y + 1 ≠ 0} = p - 2 := by
    have hset : ({y : ZMod p | y ≠ 0 ∧ y + 1 ≠ 0} : Finset (ZMod p)) =
        (Finset.univ.erase 0).erase (-1) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
        add_eq_zero_iff_eq_neg]
      tauto
    have hneg1 : (-1 : ZMod p) ∈ (Finset.univ.erase (0 : ZMod p)) :=
      Finset.mem_erase.mpr ⟨neg_ne_zero.mpr one_ne_zero, Finset.mem_univ _⟩
    rw [hset, Finset.card_erase_of_mem hneg1, Finset.card_erase_of_mem (Finset.mem_univ 0),
      Finset.card_univ, ZMod.card, Nat.sub_sub]
  have hmul := ZMod.mul_card_filter_natCast_val hdiv (fun y : ZMod p ↦ y ≠ 0 ∧ y + 1 ≠ 0)
  have hpe : p ^ e = p * p ^ (e - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel he, pow_succ']
  have hmul' : p * #{u : ZMod (p ^ e) | (u.val : ZMod p) ≠ 0 ∧ (u.val : ZMod p) + 1 ≠ 0} =
      p * (p ^ (e - 1) * (p - 2)) := by
    rw [hmul, hbase, hpe, mul_assoc]
  have hcard : #{u : ZMod (p ^ e) | (u.val : ZMod p) ≠ 0 ∧ (u.val : ZMod p) + 1 ≠ 0} =
      p ^ (e - 1) * (p - 2) := Nat.eq_of_mul_eq_mul_left hp.pos hmul'
  have hsub : Nat.card {u : ZMod (p ^ e) // IsUnit u ∧ IsUnit (u + 1)} =
      #{u : ZMod (p ^ e) | (u.val : ZMod p) ≠ 0 ∧ (u.val : ZMod p) + 1 ≠ 0} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine congrArg Finset.card (Finset.ext fun u ↦ ?_)
    simp [hiff]
  rw [hsub, hcard, Nat.totient_prime_pow hp he]
  calc p ^ (e - 1) * (p - 2)
      = p ^ (e - 1) * (p - 1 - 1) := by rw [Nat.sub_sub]
    _ = p ^ (e - 1) * (p - 1) - p ^ (e - 1) * 1 := Nat.mul_sub_left_distrib _ _ _
    _ = p ^ (e - 1) * (p - 1) - p ^ (e - 1) := by rw [mul_one]

end TwinUnitsZMod

section HenselReduction

/-- If $\varphi : R \to+* S$ is a surjective ring homomorphism onto a finite semiring $S$, then
mapping any permutation polynomial $f \in R[X]$ along $\varphi$ yields a permutation polynomial of
$S$. -/
theorem isPermutation_map_of_surjective {R S : Type*} [Semiring R] [Semiring S] [Finite S]
    {φ : R →+* S} (hφ : Function.Surjective φ) {f : R[X]} (hf : f.IsPermutation) :
    (f.map φ).IsPermutation := by
  rw [isPermutation_iff_surjective]
  intro y
  obtain ⟨Y, rfl⟩ := hφ y
  obtain ⟨x, hx⟩ := (isPermutation_iff.mp hf).2 Y
  dsimp only at hx
  refine ⟨φ x, ?_⟩
  dsimp only
  rw [eval_map, eval₂_at_apply, hx]

private lemma eval_derivative_map_castHom_ne_zero {p e : ℕ} (hp : p.Prime) (he : 1 < e)
    {f : (ZMod (p ^ e))[X]} (hf : f.IsPermutation) (x₀ : ZMod p) :
    (f.map (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p))).derivative.eval x₀ ≠ 0 := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  let hdiv : p ∣ p ^ e := dvd_pow_self p (by omega)
  let π : ZMod (p ^ e) →+* ZMod p := ZMod.castHom hdiv (ZMod p)
  obtain ⟨x, rfl⟩ := ZMod.castHom_surjective hdiv x₀
  intro hzero
  have hπd : π (f.derivative.eval x) = 0 := by
    rwa [Polynomial.derivative_map, eval_map, eval₂_at_apply] at hzero
  have hdvd_val : p ∣ (f.derivative.eval x).val := by
    rw [← ZMod.natCast_eq_zero_iff, ZMod.natCast_val, ← ZMod.castHom_apply]
    exact hπd
  let δ : ZMod (p ^ e) := ((p ^ (e - 1) : ℕ) : ZMod (p ^ e))
  have hδ_ne : δ ≠ 0 :=
    zmod_natCast_ne_zero_of_pos_of_lt (pow_pos hp.pos _)
      (Nat.pow_lt_pow_right hp.one_lt (by omega))
  have hδ_sq : δ ^ 2 = 0 := by
    change (((p ^ (e - 1) : ℕ) : ZMod (p ^ e))) ^ 2 = 0
    rw [← Nat.cast_pow, ← pow_mul, ZMod.natCast_eq_zero_iff]
    exact pow_dvd_pow p (by omega)
  have hδ_mul : δ * f.derivative.eval x = 0 := by
    rcases hdvd_val with ⟨k, hk⟩
    have hval : ((f.derivative.eval x).val : ZMod (p ^ e)) = f.derivative.eval x :=
      ZMod.natCast_zmod_val _
    rw [← hval, hk]
    change (((p ^ (e - 1) : ℕ) : ZMod (p ^ e))) * ((p * k : ℕ) : ZMod (p ^ e)) = 0
    rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    refine ⟨k, ?_⟩
    calc p ^ (e - 1) * (p * k)
        = (p ^ (e - 1) * p) * k := by ring
      _ = p ^ e * k := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have heq : f.eval (x + δ) = f.eval x := by
    rw [eval_add_of_sq_eq_zero f x δ hδ_sq, mul_comm, hδ_mul, add_zero]
  have hxδ : x + δ = x := (isPermutation_iff.mp hf).1 heq
  exact hδ_ne (add_eq_left.mp hxδ)

end HenselReduction

section PrimeFieldQuadratic

/-- For every odd prime $p > 2$, no polynomial of exact natural degree $2$ in
$(\mathbb{Z}/p\mathbb{Z})[X]$ is a permutation polynomial. -/
theorem not_isPermutation_of_natDegree_eq_two_zmod_prime {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    {f : (ZMod p)[X]} (hd : f.natDegree = 2) : ¬ f.IsPermutation := by
  have : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    simpa using zmod_natCast_ne_zero_of_pos_of_lt (by omega : 0 < 2) hp2
  have ha : f.coeff 2 ≠ 0 := coeff_ne_zero_of_natDegree_eq (by omega) hd
  have hf_eq : f = C (f.coeff 2) * X ^ 2 + C (f.coeff 1) * X + C (f.coeff 0) :=
    congrArg Subtype.val ((quadraticPolyEquiv (ZMod p)).symm_apply_apply ⟨f, hd⟩).symm
  let s : ZMod p := -f.coeff 1 * (2 * f.coeff 2)⁻¹
  intro hf
  have hinj := (isPermutation_iff.mp hf).1
  have h2a : (2 : ZMod p) * f.coeff 2 ≠ 0 := mul_ne_zero h2 ha
  have heval : f.eval (s + 1) = f.eval (s - 1) := by
    rw [hf_eq]
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, s]
    field_simp [h2a]
    ring
  have hxeq : s + 1 = s - 1 := hinj heval
  exact h2 (by linear_combination hxeq)

/-- For every prime $p > 3$, there does not exist a quadratic permutation polynomial in
$(\mathbb{Z}/p\mathbb{Z})[X]$. -/
theorem not_exists_quadratic_isPermutation_zmod_prime {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    ¬ ∃ f : (ZMod p)[X], f.natDegree = 2 ∧ f.IsPermutation := by
  rintro ⟨f, hd, hf⟩
  exact not_isPermutation_of_natDegree_eq_two_zmod_prime hp (by omega) hd hf

/-- For every prime $p > 3$, the `Nat.card` of quadratic permutation polynomials in
$(\mathbb{Z}/p\mathbb{Z})[X]$ is $0$. -/
theorem natCard_quadratic_isPermutation_zmod_prime {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Nat.card {f : (ZMod p)[X] // f.natDegree = 2 ∧ f.IsPermutation} = 0 :=
  Nat.card_eq_zero.mpr (.inl ⟨fun ⟨f, hd, hf⟩ ↦
    not_isPermutation_of_natDegree_eq_two_zmod_prime hp (by omega) hd hf⟩)

end PrimeFieldQuadratic

section PrimePowerCharacterization

private lemma card_add_one_le_two_mul_card_squares {p : ℕ} [Fact p.Prime] :
    p + 1 ≤ 2 * #(Finset.univ.image (fun u : ZMod p ↦ u ^ 2)) := by
  let U : Finset (ZMod p) := Finset.univ.erase 0
  let S₀ : Finset (ZMod p) := U.image (fun u : ZMod p ↦ u ^ 2)
  let S₁ : Finset (ZMod p) := Finset.univ.image (fun u : ZMod p ↦ u ^ 2)
  have h0S₀ : (0 : ZMod p) ∉ S₀ := by
    intro h0
    obtain ⟨u, huU, hu0⟩ := Finset.mem_image.mp h0
    exact (Finset.mem_erase.mp huU).1 (sq_eq_zero_iff.mp hu0)
  have hsub : insert (0 : ZMod p) S₀ ⊆ S₁ := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw₀
    · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp⟩
    · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hw₀
      exact Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩
  have hS₀S₁ : #S₀ + 1 ≤ #S₁ := by
    have := Finset.card_le_card hsub
    rwa [Finset.card_insert_of_notMem h0S₀] at this
  have hfib : #U = ∑ w ∈ S₀, #{u ∈ U | u ^ 2 = w} :=
    Finset.card_eq_sum_card_fiberwise fun u hu ↦ Finset.mem_image_of_mem _ hu
  have hfib_le : ∀ w ∈ S₀, #{u ∈ U | u ^ 2 = w} ≤ 2 := fun w hw ↦ by
    obtain ⟨u₀, _, rfl⟩ := Finset.mem_image.mp hw
    have hsub_pair : ({u ∈ U | u ^ 2 = u₀ ^ 2} : Finset (ZMod p)) ⊆ {u₀, -u₀} := fun u hu ↦ by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (Finset.mem_filter.mp hu).2 with rfl | rfl <;> simp
    exact (Finset.card_le_card hsub_pair).trans
      ((Finset.card_insert_le _ _).trans (by simp))
  have hU_le : p - 1 ≤ #S₀ * 2 := by
    have hU_card : #U = p - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod p)), Finset.card_univ, ZMod.card]
    rw [← hU_card, hfib]
    exact (Finset.sum_le_sum hfib_le).trans (by simp)
  have hp_pos : 1 ≤ p := (Fact.out : p.Prime).pos
  change p + 1 ≤ 2 * #S₁
  omega

private lemma not_injective_depressed_cubic_of_forall_ne_zero {p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (γ : ZMod p) (hinj : Function.Injective fun y : ZMod p ↦ y ^ 3 + γ * y)
    (hderiv : ∀ y : ZMod p, 3 * y ^ 2 + γ ≠ 0) : False := by
  have : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    simpa using zmod_natCast_ne_zero_of_pos_of_lt (by omega : 0 < 2) (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := by
    simpa using zmod_natCast_ne_zero_of_pos_of_lt (by omega : 0 < 3) hp3
  have h4 : (4 : ZMod p) ≠ 0 := by
    have : (2 : ZMod p) * 2 ≠ 0 := mul_ne_zero h2 h2
    norm_num at this ⊢
    exact this
  let S₁ : Finset (ZMod p) := Finset.univ.image (fun u : ZMod p ↦ u ^ 2)
  let S₂ : Finset (ZMod p) := S₁.image (fun z : ZMod p ↦ -4 * γ - 3 * z)
  have hS₁ : p + 1 ≤ 2 * #S₁ := card_add_one_le_two_mul_card_squares
  have hS₂ : #S₂ = #S₁ := Finset.card_image_of_injective S₁ fun z₁ z₂ hz ↦ by
    have hsub : (3 : ZMod p) * (z₁ - z₂) = 0 := by linear_combination -hz
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left h3)
  have hunion : #(S₁ ∪ S₂) ≤ p := (Finset.card_le_univ _).trans_eq (ZMod.card p)
  have hinter : #(S₁ ∪ S₂) + #(S₁ ∩ S₂) = #S₁ + #S₂ := Finset.card_union_add_card_inter S₁ S₂
  have hne : (S₁ ∩ S₂).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨w, hw⟩ := hne
  obtain ⟨hw₁, hw₂⟩ := Finset.mem_inter.mp hw
  obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hw₁
  obtain ⟨z, hz, hzu⟩ := Finset.mem_image.mp hw₂
  obtain ⟨y₂, -, rfl⟩ := Finset.mem_image.mp hz
  let y₁ : ZMod p := (u - y₂) * 2⁻¹
  have hy₁_two : 2 * y₁ = u - y₂ := by
    simp only [y₁]
    field_simp [h2]
  have hquad4 : (4 : ZMod p) * (y₁ ^ 2 + y₁ * y₂ + y₂ ^ 2 + γ) = 0 := by
    linear_combination (2 * y₁ + u + y₂) * hy₁_two - hzu
  have hquad : y₁ ^ 2 + y₁ * y₂ + y₂ ^ 2 + γ = 0 :=
    (mul_eq_zero.mp hquad4).resolve_left h4
  have hcube : y₁ ^ 3 + γ * y₁ = y₂ ^ 3 + γ * y₂ := by
    apply sub_eq_zero.mp
    linear_combination (y₁ - y₂) * hquad
  have hy_eq : y₁ = y₂ := hinj hcube
  refine hderiv y₂ ?_
  rw [hy_eq] at hquad
  linear_combination hquad

private lemma not_cubic_isPermutation_and_derivative_ne_zero_zmod_prime {p : ℕ} (hp : p.Prime)
    (hp3 : 3 < p) {a : ZMod p} (ha : a ≠ 0) (b c d : ZMod p)
    (hf : (C a * X ^ 3 + C b * X ^ 2 + C c * X + C d : (ZMod p)[X]).IsPermutation)
    (hd : ∀ x : ZMod p,
      (C a * X ^ 3 + C b * X ^ 2 + C c * X + C d : (ZMod p)[X]).derivative.eval x ≠ 0) :
    False := by
  have : Fact p.Prime := ⟨hp⟩
  have h3 : (3 : ZMod p) ≠ 0 := by
    simpa using zmod_natCast_ne_zero_of_pos_of_lt (by omega : 0 < 3) hp3
  have h3a : 3 * a ≠ 0 := mul_ne_zero h3 ha
  let g : (ZMod p)[X] := C a * X ^ 3 + C b * X ^ 2 + C c * X + C d
  let s : ZMod p := -b * (3 * a)⁻¹
  have hs : 3 * a * s + b = 0 := by
    simp only [s]
    field_simp [h3a]
    ring
  let γ : ZMod p := a⁻¹ * (3 * a * s ^ 2 + 2 * b * s + c)
  have hγ : a * γ = 3 * a * s ^ 2 + 2 * b * s + c := mul_inv_cancel_left₀ ha _
  have hshift_eval : ∀ y : ZMod p, g.eval (y + s) - g.eval s = a * (y ^ 3 + γ * y) := fun y ↦ by
    simp only [g, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    linear_combination y ^ 2 * hs - y * hγ
  have hshift_deriv : ∀ y : ZMod p, g.derivative.eval (y + s) = a * (3 * y ^ 2 + γ) := fun y ↦ by
    simp only [g, derivative_add, derivative_mul, derivative_C, zero_mul, zero_add,
      derivative_X_pow, derivative_X, mul_one, eval_add, eval_mul, eval_C, eval_pow, eval_X,
      eval_zero, Nat.cast_ofNat]
    linear_combination 2 * y * hs - hγ
  refine not_injective_depressed_cubic_of_forall_ne_zero hp hp3 γ
    (fun y₁ y₂ hy ↦ ?_) (fun y hy ↦ ?_)
  · have hgeval : g.eval (y₁ + s) = g.eval (y₂ + s) := by
      have := congrArg (a * ·) hy
      rw [← hshift_eval y₁, ← hshift_eval y₂] at this
      linear_combination this
    exact add_right_cancel ((isPermutation_iff.mp hf).1 hgeval)
  · exact hd (y + s) (by rw [hshift_deriv y, hy, mul_zero])

/-- Over $\mathbb{Z}/p^e\mathbb{Z}$ with prime $p > 3$ and $e > 1$, a polynomial
$A X^3 + B X^2 + C_0 X + D$ is a permutation polynomial if and only if $A$ and $B$ are non-units
and $C_0$ is a unit. -/
theorem cubic_isPermutation_zmod_prime_pow_iff {p e : ℕ} (hp : p.Prime) (hp3 : 3 < p) (he : 1 < e)
    {A B C₀ D : ZMod (p ^ e)} :
    (C A * X ^ 3 + C B * X ^ 2 + C C₀ * X + C D : (ZMod (p ^ e))[X]).IsPermutation ↔
      ¬ IsUnit A ∧ ¬ IsUnit B ∧ IsUnit C₀ := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  let hdiv : p ∣ p ^ e := dvd_pow_self p (by omega)
  let π : ZMod (p ^ e) →+* ZMod p := ZMod.castHom hdiv (ZMod p)
  have hunit : ∀ x : ZMod (p ^ e), IsUnit x ↔ π x ≠ 0 :=
    ZMod.isUnit_prime_pow_iff_castHom_ne_zero p e (by omega)
  refine ⟨fun hf ↦ ?_, fun ⟨hA, hB, hC⟩ ↦ ?_⟩
  · have hf_map : ((C A * X ^ 3 + C B * X ^ 2 + C C₀ * X + C D).map π).IsPermutation :=
      isPermutation_map_of_surjective (ZMod.castHom_surjective hdiv) hf
    have hderiv_map : ∀ x : ZMod p,
        ((C A * X ^ 3 + C B * X ^ 2 + C C₀ * X + C D).map π).derivative.eval x ≠ 0 :=
      eval_derivative_map_castHom_ne_zero hp he hf
    have hmap_eq : (C A * X ^ 3 + C B * X ^ 2 + C C₀ * X + C D).map π =
        C (π A) * X ^ 3 + C (π B) * X ^ 2 + C (π C₀) * X + C (π D) := by simp
    rw [hmap_eq] at hf_map hderiv_map
    have hA_nu : ¬ IsUnit A := fun huA ↦
      not_cubic_isPermutation_and_derivative_ne_zero_zmod_prime hp hp3 ((hunit A).mp huA)
        (π B) (π C₀) (π D) hf_map hderiv_map
    have hπA : π A = 0 := not_not.mp ((not_congr (hunit A)).mp hA_nu)
    rw [hπA, C_0, zero_mul, zero_add] at hf_map
    have hB_nu : ¬ IsUnit B := fun huB ↦
      not_isPermutation_of_natDegree_eq_two_zmod_prime hp (by omega)
        (natDegree_quadratic_eq_two ((hunit B).mp huB) (π C₀) (π D)) hf_map
    have hπB : π B = 0 := not_not.mp ((not_congr (hunit B)).mp hB_nu)
    rw [hπB, C_0, zero_mul, zero_add] at hf_map
    have hC_u : IsUnit C₀ :=
      (hunit C₀).mpr (isPermutation_C_mul_X_add_C_iff.mp hf_map).ne_zero
    exact ⟨hA_nu, hB_nu, hC_u⟩
  · have hπA : π A = 0 := not_not.mp ((not_congr (hunit A)).mp hA)
    have hπB : π B = 0 := not_not.mp ((not_congr (hunit B)).mp hB)
    have hπC : π C₀ ≠ 0 := (hunit C₀).mp hC
    rw [isPermutation_iff_injective]
    intro x₁ x₂ hx
    have hdiff : (x₁ - x₂) * (A * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2) + B * (x₁ + x₂) + C₀) = 0 := by
      have hx' : (C A * X ^ 3 + C B * X ^ 2 + C C₀ * X + C D).eval x₁ -
          (C A * X ^ 3 + C B * X ^ 2 + C C₀ * X + C D).eval x₂ = 0 := sub_eq_zero.mpr hx
      simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X] at hx'
      linear_combination hx'
    have hfactor_unit : IsUnit (A * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2) + B * (x₁ + x₂) + C₀) := by
      rw [hunit]
      simpa [map_add, map_mul, hπA, hπB] using hπC
    rcases hfactor_unit with ⟨u, hu⟩
    rw [← hu] at hdiff
    have hzero : x₁ - x₂ = 0 := by
      simpa [mul_assoc] using congrArg (· * (↑u⁻¹ : ZMod (p ^ e))) hdiff
    exact sub_eq_zero.mp hzero

/-- Over $\mathbb{Z}/p^e\mathbb{Z}$ with prime $p > 3$ and $e > 1$, a polynomial
$A X^2 + B X + D$ is a permutation polynomial if and only if $A$ is a non-unit and $B$ is a unit. -/
theorem quadratic_isPermutation_zmod_prime_pow_iff {p e : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (he : 1 < e) {A B D : ZMod (p ^ e)} :
    (C A * X ^ 2 + C B * X + C D : (ZMod (p ^ e))[X]).IsPermutation ↔ ¬ IsUnit A ∧ IsUnit B := by
  have : Nontrivial (ZMod (p ^ e)) :=
    ZMod.nontrivial_iff.mpr (one_lt_pow₀ hp.one_lt (by omega)).ne'
  have hrew : (C A * X ^ 2 + C B * X + C D : (ZMod (p ^ e))[X]) =
      C 0 * X ^ 3 + C A * X ^ 2 + C B * X + C D := by simp
  rw [hrew, cubic_isPermutation_zmod_prime_pow_iff hp hp3 he]
  exact ⟨fun ⟨_, hA, hB⟩ ↦ ⟨hA, hB⟩, fun ⟨hA, hB⟩ ↦ ⟨not_isUnit_zero, hA, hB⟩⟩

/-- Over $\mathbb{Z}/p^e\mathbb{Z}$ with prime $p > 3$ and $e > 1$, a polynomial
$A X^3 + B X^2 + C_0 X + D$ is a complete permutation polynomial if and only if $A$ and $B$ are
non-units and both $C_0$ and $C_0 + 1$ are units. -/
theorem cubic_isCompletePermutation_zmod_prime_pow_iff {p e : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (he : 1 < e) {A B C₀ D : ZMod (p ^ e)} :
    IsCompletePermutation
        (C A * X ^ 3 + C B * X ^ 2 + C C₀ * X + C D : (ZMod (p ^ e))[X]) ↔
      ¬ IsUnit A ∧ ¬ IsUnit B ∧ IsUnit C₀ ∧ IsUnit (C₀ + 1) := by
  have hadd : (C A * X ^ 3 + C B * X ^ 2 + C C₀ * X + C D + X : (ZMod (p ^ e))[X]) =
      C A * X ^ 3 + C B * X ^ 2 + C (C₀ + 1) * X + C D := by
    simp only [C_add, C_1]
    ring
  rw [isCompletePermutation_iff, hadd, cubic_isPermutation_zmod_prime_pow_iff hp hp3 he,
    cubic_isPermutation_zmod_prime_pow_iff hp hp3 he]
  tauto

/-- Over $\mathbb{Z}/p^e\mathbb{Z}$ with prime $p > 3$ and $e > 1$, a polynomial
$A X^2 + B X + D$ is a complete permutation polynomial if and only if $A$ is a non-unit and both
$B$ and $B + 1$ are units. -/
theorem quadratic_isCompletePermutation_zmod_prime_pow_iff {p e : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (he : 1 < e) {A B D : ZMod (p ^ e)} :
    IsCompletePermutation (C A * X ^ 2 + C B * X + C D : (ZMod (p ^ e))[X]) ↔
      ¬ IsUnit A ∧ IsUnit B ∧ IsUnit (B + 1) := by
  have hadd : (C A * X ^ 2 + C B * X + C D + X : (ZMod (p ^ e))[X]) =
      C A * X ^ 2 + C (B + 1) * X + C D := by
    simp only [C_add, C_1]
    ring
  rw [isCompletePermutation_iff, hadd, quadratic_isPermutation_zmod_prime_pow_iff hp hp3 he,
    quadratic_isPermutation_zmod_prime_pow_iff hp hp3 he]
  tauto

end PrimePowerCharacterization

section Enumeration

private noncomputable def isUnitEquivUnits (M : Type*) [Monoid M] : {a : M // IsUnit a} ≃ Mˣ where
  toFun a := a.2.unit
  invFun u := ⟨u, u.isUnit⟩
  left_inv a := Subtype.ext (IsUnit.unit_spec a.2)
  right_inv u := Units.ext (IsUnit.unit_spec u.isUnit)

private lemma natCard_isUnit_zmod {n : ℕ} (hn : 0 < n) :
    Nat.card {a : ZMod n // IsUnit a} = n.totient := by
  have : NeZero n := ⟨hn.ne'⟩
  rw [Nat.card_congr (isUnitEquivUnits (ZMod n)), Nat.card_eq_fintype_card,
    ZMod.card_units_eq_totient]

private lemma natCard_not_isUnit_zmod {n : ℕ} (hn : 0 < n) :
    Nat.card {a : ZMod n // ¬ IsUnit a} = n - n.totient := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  have hu : Fintype.card {a : ZMod n // IsUnit a} = n.totient := by
    rw [← Nat.card_eq_fintype_card, natCard_isUnit_zmod hn]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, ZMod.card, hu]

private lemma natCard_ne_zero_and_not_isUnit_zmod {n : ℕ} (hn : 1 < n) :
    Nat.card {a : ZMod n // a ≠ 0 ∧ ¬ IsUnit a} = n - n.totient - 1 := by
  classical
  have : NeZero n := ⟨by omega⟩
  have : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr (by omega)
  have hnu : #{a : ZMod n | ¬ IsUnit a} = n - n.totient := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, natCard_not_isUnit_zmod (by omega)]
  have herase : ({a : ZMod n | a ≠ 0 ∧ ¬ IsUnit a} : Finset (ZMod n)) =
      ({a : ZMod n | ¬ IsUnit a} : Finset (ZMod n)).erase 0 := by
    ext a
    simp [Finset.mem_erase]
  have h0 : (0 : ZMod n) ∈ ({a : ZMod n | ¬ IsUnit a} : Finset (ZMod n)) := by
    simp
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, herase, Finset.card_erase_of_mem h0, hnu]

private lemma natCard_quadratic_of_coeff_pred {R : Type*} [Semiring R] {P : R[X] → Prop}
    {Qa Qb : R → Prop}
    (hP : ∀ a b d : R, P (C a * X ^ 2 + C b * X + C d) ↔ Qa a ∧ Qb b) :
    Nat.card {f : R[X] // f.natDegree = 2 ∧ P f} =
      Nat.card {a : R // a ≠ 0 ∧ Qa a} * Nat.card R * Nat.card {b : R // Qb b} := by
  have hdecomp : ∀ (g : R[X]), g.natDegree = 2 →
      g = C (g.coeff 2) * X ^ 2 + C (g.coeff 1) * X + C (g.coeff 0) :=
    fun g hg ↦ congrArg Subtype.val ((quadraticPolyEquiv R).symm_apply_apply ⟨g, hg⟩).symm
  let e : {f : R[X] // f.natDegree = 2 ∧ P f} ≃
      ({a : R // a ≠ 0 ∧ Qa a} × R) × {b : R // Qb b} :=
    { toFun := fun f ↦
        have hfg : Qa (f.1.coeff 2) ∧ Qb (f.1.coeff 1) :=
          (hP _ _ _).mp (hdecomp f.1 f.2.1 ▸ f.2.2)
        ((⟨f.1.coeff 2, coeff_ne_zero_of_natDegree_eq (by omega) f.2.1, hfg.1⟩, f.1.coeff 0),
          ⟨f.1.coeff 1, hfg.2⟩)
      invFun := fun p ↦
        ⟨C p.1.1.1 * X ^ 2 + C p.2.1 * X + C p.1.2,
          natDegree_quadratic_eq_two p.1.1.2.1 p.2.1 p.1.2,
          (hP _ _ _).mpr ⟨p.1.1.2.2, p.2.2⟩⟩
      left_inv := fun f ↦ Subtype.ext (hdecomp f.1 f.2.1).symm
      right_inv := fun ⟨⟨⟨a, ha⟩, d⟩, ⟨b, hb⟩⟩ ↦
        Prod.ext (Prod.ext (Subtype.ext (by simp)) (by simp)) (Subtype.ext (by simp)) }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_prod]

private lemma natCard_cubic_of_coeff_pred {R : Type*} [Semiring R] {P : R[X] → Prop}
    {Qa Qb Qc : R → Prop}
    (hP : ∀ a b c d : R, P (C a * X ^ 3 + C b * X ^ 2 + C c * X + C d) ↔ Qa a ∧ Qb b ∧ Qc c) :
    Nat.card {f : R[X] // f.natDegree = 3 ∧ P f} =
      Nat.card {a : R // a ≠ 0 ∧ Qa a} * Nat.card {b : R // Qb b} *
        Nat.card R * Nat.card {c : R // Qc c} := by
  have hdecomp : ∀ (g : R[X]), g.natDegree = 3 →
      g = C (g.coeff 3) * X ^ 3 + C (g.coeff 2) * X ^ 2 + C (g.coeff 1) * X + C (g.coeff 0) :=
    fun g hg ↦ congrArg Subtype.val ((cubicPolyEquiv R).symm_apply_apply ⟨g, hg⟩).symm
  let e : {f : R[X] // f.natDegree = 3 ∧ P f} ≃
      (({a : R // a ≠ 0 ∧ Qa a} × {b : R // Qb b}) × R) × {c : R // Qc c} :=
    { toFun := fun f ↦
        have hfg : Qa (f.1.coeff 3) ∧ Qb (f.1.coeff 2) ∧ Qc (f.1.coeff 1) :=
          (hP _ _ _ _).mp (hdecomp f.1 f.2.1 ▸ f.2.2)
        (((⟨f.1.coeff 3, coeff_ne_zero_of_natDegree_eq (by omega) f.2.1, hfg.1⟩,
            ⟨f.1.coeff 2, hfg.2.1⟩), f.1.coeff 0),
          ⟨f.1.coeff 1, hfg.2.2⟩)
      invFun := fun p ↦
        ⟨C p.1.1.1.1 * X ^ 3 + C p.1.1.2.1 * X ^ 2 + C p.2.1 * X + C p.1.2,
          natDegree_cubic_eq_three p.1.1.1.2.1 p.1.1.2.1 p.2.1 p.1.2,
          (hP _ _ _ _).mpr ⟨p.1.1.1.2.2, p.1.1.2.2, p.2.2⟩⟩
      left_inv := fun f ↦ Subtype.ext (hdecomp f.1 f.2.1).symm
      right_inv := fun ⟨⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, d⟩, ⟨c, hc⟩⟩ ↦
        Prod.ext (Prod.ext (Prod.ext (Subtype.ext (by simp)) (Subtype.ext (by simp))) (by simp))
          (Subtype.ext (by simp)) }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_prod, Nat.card_prod]

/-- For every integer $n > 1$, the `Nat.card` of linear permutation polynomials
($\mathrm{natDegree} = 1$) in $(\mathbb{Z}/n\mathbb{Z})[X]$ equals $n \phi(n)$. -/
theorem natCard_linear_isPermutation_zmod {n : ℕ} (hn : 1 < n) :
    Nat.card {f : (ZMod n)[X] // f.natDegree = 1 ∧ f.IsPermutation} = n * n.totient := by
  have : NeZero n := ⟨by omega⟩
  have : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr (by omega)
  rw [natCard_linear_isPermutation (ZMod n), Nat.card_zmod, Nat.card_eq_fintype_card,
    ZMod.card_units_eq_totient]

/-- For every positive integer $n > 0$ (including $n = 1$), the `Nat.card` of coefficient pairs
$(a, b) \in (\mathbb{Z}/n\mathbb{Z}) \times (\mathbb{Z}/n\mathbb{Z})$ whose affine evaluation map
$x \mapsto a x + b$ is bijective equals $n \phi(n)$. -/
theorem natCard_affine_bijective_zmod {n : ℕ} (hn : 0 < n) :
    Nat.card {ab : ZMod n × ZMod n // Function.Bijective (fun x : ZMod n ↦ ab.1 * x + ab.2)} =
      n * n.totient := by
  have hbij : ∀ a b : ZMod n,
      Function.Bijective (fun x : ZMod n ↦ a * x + b) ↔ IsUnit a := fun a b ↦ by
    have hfn : (fun x : ZMod n ↦ a * x + b) = fun x : ZMod n ↦ (C a * X + C b).eval x := by
      ext x
      simp
    rw [hfn, ← isPermutation_iff, isPermutation_C_mul_X_add_C_iff]
  let e : {ab : ZMod n × ZMod n // Function.Bijective (fun x : ZMod n ↦ ab.1 * x + ab.2)} ≃
      ZMod n × {a : ZMod n // IsUnit a} :=
    { toFun := fun ab ↦ (ab.1.2, ⟨ab.1.1, (hbij _ _).mp ab.2⟩)
      invFun := fun p ↦ ⟨(p.2.1, p.1), (hbij _ _).mpr p.2.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_zmod, natCard_isUnit_zmod hn]

/-- If $n = p^e$ with prime $p > 3$ and $e > 1$, then $(\mathbb{Z}/n\mathbb{Z})[X]$ contains
$n \phi(n)$ linear, $(n - \phi(n) - 1) n \phi(n)$ quadratic, and
$(n - \phi(n) - 1)(n - \phi(n)) n \phi(n)$ cubic permutation polynomials. -/
theorem natCard_lowDegree_isPermutation_zmod_prime_pow {n p e : ℕ} (hn : n = p ^ e)
    (hp : p.Prime) (hp3 : 3 < p) (he : 1 < e) :
    Nat.card {f : (ZMod n)[X] // f.natDegree = 1 ∧ f.IsPermutation} = n * n.totient ∧
      Nat.card {f : (ZMod n)[X] // f.natDegree = 2 ∧ f.IsPermutation} =
        (n - n.totient - 1) * n * n.totient ∧
      Nat.card {f : (ZMod n)[X] // f.natDegree = 3 ∧ f.IsPermutation} =
        (n - n.totient - 1) * (n - n.totient) * n * n.totient := by
  subst hn
  have hn1 : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
  refine ⟨natCard_linear_isPermutation_zmod hn1, ?_, ?_⟩
  · rw [natCard_quadratic_of_coeff_pred
        (fun a b d ↦ quadratic_isPermutation_zmod_prime_pow_iff hp hp3 he),
      natCard_ne_zero_and_not_isUnit_zmod hn1, Nat.card_zmod,
      natCard_isUnit_zmod (by omega)]
  · rw [natCard_cubic_of_coeff_pred
        (fun a b c d ↦ cubic_isPermutation_zmod_prime_pow_iff hp hp3 he),
      natCard_ne_zero_and_not_isUnit_zmod hn1, natCard_not_isUnit_zmod (by omega),
      Nat.card_zmod, natCard_isUnit_zmod (by omega)]

/-- If $n = p^e$ with prime $p > 3$ and $e > 1$, the `Nat.card` of linear permutation polynomials
in $(\mathbb{Z}/n\mathbb{Z})[X]$ equals $n \phi(n)$. -/
theorem natCard_linear_isPermutation_zmod_prime_pow {n p e : ℕ} (hn : n = p ^ e)
    (hp : p.Prime) (hp3 : 3 < p) (he : 1 < e) :
    Nat.card {f : (ZMod n)[X] // f.natDegree = 1 ∧ f.IsPermutation} = n * n.totient :=
  (natCard_lowDegree_isPermutation_zmod_prime_pow hn hp hp3 he).1

/-- If $n = p^e$ with prime $p > 3$ and $e > 1$, the `Nat.card` of quadratic permutation polynomials
in $(\mathbb{Z}/n\mathbb{Z})[X]$ equals $(n - \phi(n) - 1) n \phi(n)$. -/
theorem natCard_quadratic_isPermutation_zmod_prime_pow {n p e : ℕ} (hn : n = p ^ e)
    (hp : p.Prime) (hp3 : 3 < p) (he : 1 < e) :
    Nat.card {f : (ZMod n)[X] // f.natDegree = 2 ∧ f.IsPermutation} =
      (n - n.totient - 1) * n * n.totient :=
  (natCard_lowDegree_isPermutation_zmod_prime_pow hn hp hp3 he).2.1

/-- If $n = p^e$ with prime $p > 3$ and $e > 1$, the `Nat.card` of cubic permutation polynomials in
$(\mathbb{Z}/n\mathbb{Z})[X]$ equals $(n - \phi(n) - 1)(n - \phi(n)) n \phi(n)$. -/
theorem natCard_cubic_isPermutation_zmod_prime_pow {n p e : ℕ} (hn : n = p ^ e)
    (hp : p.Prime) (hp3 : 3 < p) (he : 1 < e) :
    Nat.card {f : (ZMod n)[X] // f.natDegree = 3 ∧ f.IsPermutation} =
      (n - n.totient - 1) * (n - n.totient) * n * n.totient :=
  (natCard_lowDegree_isPermutation_zmod_prime_pow hn hp hp3 he).2.2

/-- If $n = p^e$ with prime $p > 3$ and $e > 1$, then $(\mathbb{Z}/n\mathbb{Z})[X]$ contains
$n (\phi(n) - p^{e - 1})$ linear, $(n - \phi(n) - 1) n (\phi(n) - p^{e - 1})$ quadratic, and
$(n - \phi(n) - 1)(n - \phi(n)) n (\phi(n) - p^{e - 1})$ cubic complete permutation polynomials. -/
theorem natCard_lowDegree_isCompletePermutation_zmod_prime_pow {n p e : ℕ} (hn : n = p ^ e)
    (hp : p.Prime) (hp3 : 3 < p) (he : 1 < e) :
    Nat.card {f : (ZMod n)[X] // f.natDegree = 1 ∧ IsCompletePermutation f} =
        n * (n.totient - p ^ (e - 1)) ∧
      Nat.card {f : (ZMod n)[X] // f.natDegree = 2 ∧ IsCompletePermutation f} =
        (n - n.totient - 1) * n * (n.totient - p ^ (e - 1)) ∧
      Nat.card {f : (ZMod n)[X] // f.natDegree = 3 ∧ IsCompletePermutation f} =
        (n - n.totient - 1) * (n - n.totient) * n * (n.totient - p ^ (e - 1)) := by
  subst hn
  have hn1 : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
  have : Nontrivial (ZMod (p ^ e)) := ZMod.nontrivial_iff.mpr hn1.ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [natCard_linear_isCompletePermutation (ZMod (p ^ e)), Nat.card_zmod,
      natCard_isUnit_and_isUnit_add_one_prime_pow hp (by omega)]
  · rw [natCard_quadratic_of_coeff_pred
        (fun a b d ↦ quadratic_isCompletePermutation_zmod_prime_pow_iff hp hp3 he),
      natCard_ne_zero_and_not_isUnit_zmod hn1, Nat.card_zmod,
      natCard_isUnit_and_isUnit_add_one_prime_pow hp (by omega)]
  · rw [natCard_cubic_of_coeff_pred
        (fun a b c d ↦ cubic_isCompletePermutation_zmod_prime_pow_iff hp hp3 he),
      natCard_ne_zero_and_not_isUnit_zmod hn1, natCard_not_isUnit_zmod (by omega),
      Nat.card_zmod, natCard_isUnit_and_isUnit_add_one_prime_pow hp (by omega)]

/-- If $n = p^e$ with prime $p > 3$ and $e > 1$, the `Nat.card` of linear complete permutation
polynomials in $(\mathbb{Z}/n\mathbb{Z})[X]$ equals $n (\phi(n) - p^{e - 1})$. -/
theorem natCard_linear_isCompletePermutation_zmod_prime_pow {n p e : ℕ} (hn : n = p ^ e)
    (hp : p.Prime) (hp3 : 3 < p) (he : 1 < e) :
    Nat.card {f : (ZMod n)[X] // f.natDegree = 1 ∧ IsCompletePermutation f} =
      n * (n.totient - p ^ (e - 1)) :=
  (natCard_lowDegree_isCompletePermutation_zmod_prime_pow hn hp hp3 he).1

/-- If $n = p^e$ with prime $p > 3$ and $e > 1$, the `Nat.card` of quadratic complete permutation
polynomials in $(\mathbb{Z}/n\mathbb{Z})[X]$ equals
$(n - \phi(n) - 1) n (\phi(n) - p^{e - 1})$. -/
theorem natCard_quadratic_isCompletePermutation_zmod_prime_pow {n p e : ℕ} (hn : n = p ^ e)
    (hp : p.Prime) (hp3 : 3 < p) (he : 1 < e) :
    Nat.card {f : (ZMod n)[X] // f.natDegree = 2 ∧ IsCompletePermutation f} =
      (n - n.totient - 1) * n * (n.totient - p ^ (e - 1)) :=
  (natCard_lowDegree_isCompletePermutation_zmod_prime_pow hn hp hp3 he).2.1

/-- If $n = p^e$ with prime $p > 3$ and $e > 1$, the `Nat.card` of cubic complete permutation
polynomials in $(\mathbb{Z}/n\mathbb{Z})[X]$ equals
$(n - \phi(n) - 1)(n - \phi(n)) n (\phi(n) - p^{e - 1})$. -/
theorem natCard_cubic_isCompletePermutation_zmod_prime_pow {n p e : ℕ} (hn : n = p ^ e)
    (hp : p.Prime) (hp3 : 3 < p) (he : 1 < e) :
    Nat.card {f : (ZMod n)[X] // f.natDegree = 3 ∧ IsCompletePermutation f} =
      (n - n.totient - 1) * (n - n.totient) * n * (n.totient - p ^ (e - 1)) :=
  (natCard_lowDegree_isCompletePermutation_zmod_prime_pow hn hp hp3 he).2.2

end Enumeration

section Benchmarks

/-- Concrete instantiation at $n = 25 = 5^2$: $(\mathbb{Z}/25\mathbb{Z})[X]$ has exactly $500$
linear, $2000$ quadratic, and $10000$ cubic permutation polynomials. -/
theorem natCard_lowDegree_isPermutation_zmod_25 :
    Nat.card {f : (ZMod 25)[X] // f.natDegree = 1 ∧ f.IsPermutation} = 500 ∧
      Nat.card {f : (ZMod 25)[X] // f.natDegree = 2 ∧ f.IsPermutation} = 2000 ∧
      Nat.card {f : (ZMod 25)[X] // f.natDegree = 3 ∧ f.IsPermutation} = 10000 := by
  have hp5 : Nat.Prime 5 := by decide
  have htot : (25 : ℕ).totient = 20 := by
    change (5 ^ 2).totient = 20
    rw [Nat.totient_prime_pow hp5 (by omega)]
    norm_num
  have h := natCard_lowDegree_isPermutation_zmod_prime_pow (n := 25) (p := 5) (e := 2)
    rfl hp5 (by omega) (by omega)
  simpa [htot] using h

/-- Concrete instantiation at $n = 25 = 5^2$: $(\mathbb{Z}/25\mathbb{Z})[X]$ has exactly $375$
linear, $1500$ quadratic, and $7500$ cubic complete permutation polynomials. -/
theorem natCard_lowDegree_isCompletePermutation_zmod_25 :
    Nat.card {f : (ZMod 25)[X] // f.natDegree = 1 ∧ IsCompletePermutation f} = 375 ∧
      Nat.card {f : (ZMod 25)[X] // f.natDegree = 2 ∧ IsCompletePermutation f} = 1500 ∧
      Nat.card {f : (ZMod 25)[X] // f.natDegree = 3 ∧ IsCompletePermutation f} = 7500 := by
  have hp5 : Nat.Prime 5 := by decide
  have htot : (25 : ℕ).totient = 20 := by
    change (5 ^ 2).totient = 20
    rw [Nat.totient_prime_pow hp5 (by omega)]
    norm_num
  have h := natCard_lowDegree_isCompletePermutation_zmod_prime_pow (n := 25) (p := 5) (e := 2)
    rfl hp5 (by omega) (by omega)
  simpa [htot] using h

/-- Explicit cubic complete permutation polynomial witness over $\mathbb{Z}/25\mathbb{Z}$:
$5 X^3 + 5 X^2 + X$ has natural degree $3$ and is a complete permutation polynomial of
$\mathbb{Z}/25\mathbb{Z}$. -/
theorem isCompletePermutation_cubic_witness_zmod_25 :
    (5 * X ^ 3 + 5 * X ^ 2 + X : (ZMod 25)[X]).natDegree = 3 ∧
      IsCompletePermutation (5 * X ^ 3 + 5 * X ^ 2 + X : (ZMod 25)[X]) := by
  have hp5 : Nat.Prime 5 := by decide
  have h5_ne : (5 : ZMod (5 ^ 2)) ≠ 0 := by decide
  have h5_nu : ¬ IsUnit (5 : ZMod (5 ^ 2)) := by
    rw [show (5 : ZMod (5 ^ 2)) = ((5 : ℕ) : ZMod 25) from rfl, ZMod.isUnit_iff_coprime]
    decide
  have h1_u : IsUnit (1 : ZMod (5 ^ 2)) := isUnit_one
  have h2_u : IsUnit ((1 : ZMod (5 ^ 2)) + 1) := by
    rw [show (1 : ZMod (5 ^ 2)) + 1 = ((2 : ℕ) : ZMod 25) by norm_num, ZMod.isUnit_iff_coprime]
    decide
  have hrew : (5 * X ^ 3 + 5 * X ^ 2 + X : (ZMod (5 ^ 2))[X]) =
      C (5 : ZMod (5 ^ 2)) * X ^ 3 + C (5 : ZMod (5 ^ 2)) * X ^ 2 +
        C (1 : ZMod (5 ^ 2)) * X + C (0 : ZMod (5 ^ 2)) := by simp [C_ofNat]
  change (5 * X ^ 3 + 5 * X ^ 2 + X : (ZMod (5 ^ 2))[X]).natDegree = 3 ∧
    IsCompletePermutation (5 * X ^ 3 + 5 * X ^ 2 + X : (ZMod (5 ^ 2))[X])
  rw [hrew]
  exact ⟨natDegree_cubic_eq_three h5_ne 5 1 0,
    (cubic_isCompletePermutation_zmod_prime_pow_iff hp5 (by omega) (by omega)).mpr
      ⟨h5_nu, h5_nu, h1_u, h2_u⟩⟩

end Benchmarks

end TQuaternion

end Papers.«arxiv_2608_09136»
