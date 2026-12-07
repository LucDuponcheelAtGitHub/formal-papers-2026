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
public import Papers.arxiv_2608_09136.QuaternionRings

/-!
# Linear and Complete Linear Permutation Polynomials over T-Quaternion Rings

This module formalizes the linear and complete linear permutation polynomial results of Section 4
of A. Telveenus, *"Permutation Polynomials over $\mathbb{Z}_n$ and T-quaternion Rings"*
(`arXiv:2608.09136v2`, lines 205–249):

1. **Enumeration of linear permutation polynomials over $\mathcal{S}_{\mathbb{Z}_n}$**: for every
   $n > 1$, the number of linear permutation polynomials $AX + B \in \mathcal{S}_{\mathbb{Z}_n}[X]$
   equals $n^2 \prod_r p_r^{2(e_r - 1)} |U(\mathcal{S}_{\mathbb{Z}_{p_r}})|$, proved unconditionally
   both in indexed prime-power product form and via `Nat.primeFactors`.
2. **Impossibility of linear complete permutation polynomials for even $n$**: for every even
   $n \in \mathbb{N}$ (including $n = 0$), $\mathcal{S}_{\mathbb{Z}_n}$ has no twin units
   $A, A + 1 \in U(\mathcal{S}_{\mathbb{Z}_n})$ and hence zero linear complete permutation
   polynomials.
3. **Powers of $3$ ($n = 3^t$, $t \ge 1$)**: $\mathcal{S}_{\mathbb{Z}_{3^t}}$ has $3^{2t - 1}$ twin
   units (and $3^{2t - 1}$ homogeneous linear complete permutation polynomials $AX$), and therefore
   $3^{2t} \cdot 3^{2t - 1} = 3^{4t - 1}$ linear complete permutation polynomials $AX + B$.
4. **Unconditional closed-form resolution of the prime-power twin-unit conjecture ($p > 3$)**: we
   define the exact prime constant `TQuaternion.twinUnitConst p` — equal to $(p - 2)^2$ when $-3$
   is a square in $\mathbb{Z}_p$ and $p^2 - 2$ otherwise — and prove unconditionally for all primes
   $p > 3$ and $e > 0$ that $\mathcal{S}_{\mathbb{Z}_{p^e}}$ has
   `twinUnitConst p * p ^ (2 * e - 2)` twin units (and homogeneous linear complete permutation
   polynomials $AX$) and `twinUnitConst p * p ^ (4 * e - 2)` full linear complete permutation
   polynomials $AX + B$, matching all ten benchmark primes $5 \le p \le 37$ in the paper's table.

## Main declarations

- `TQuaternion.natCard_linear_isPermutation_tQuaternion_zmod_prod`,
  `TQuaternion.natCard_linear_isPermutation_tQuaternion_zmod`: unconditional enumeration of linear
  permutation polynomials over $\mathcal{S}_{\mathbb{Z}_n}$.
- `TQuaternion.not_exists_twinUnit_tQuaternion_zmod_of_even`,
  `TQuaternion.not_exists_linear_isCompletePermutation_tQuaternion_zmod_of_even`,
  `TQuaternion.natCard_linear_isCompletePermutation_tQuaternion_zmod_of_even`: absence of twin
  units and linear complete permutation polynomials over $\mathcal{S}_{\mathbb{Z}_n}$ for all even
  $n$.
- `TQuaternion.natCard_twinUnits_tQuaternion_zmod_prime_pow_eq`: general prime-power reduction
  $|T(\mathcal{S}_{\mathbb{Z}_{p^e}})| = |T(\mathcal{S}_{\mathbb{Z}_p})| \cdot p^{2(e - 1)}$ for
  twin units over any prime $p$ and $e > 0$.
- `TQuaternion.natCard_twinUnits_tQuaternion_zmod_three_pow`,
  `TQuaternion.natCard_homog_linear_isCompletePermutation_tQuaternion_zmod_three_pow`,
  `TQuaternion.natCard_linear_isCompletePermutation_tQuaternion_zmod_three_pow`,
  `TQuaternion.natCard_linear_isCompletePermutation_tQuaternion_zmod_three_eq_and_ne`: twin-unit,
  homogeneous linear, and full linear complete permutation counts for $n = 3^t$.
- `TQuaternion.twinUnitConst`,
  `TQuaternion.natCard_twinUnits_tQuaternion_zmod_prime`,
  `TQuaternion.natCard_twinUnits_tQuaternion_zmod_prime_pow`,
  `TQuaternion.natCard_homog_linear_isCompletePermutation_tQuaternion_zmod_prime_pow`,
  `TQuaternion.natCard_linear_isCompletePermutation_tQuaternion_zmod_prime_pow`,
  `TQuaternion.natCard_linear_isCompletePermutation_zmod_five_and_twentyFive`,
  `TQuaternion.twinUnitConst_first_ten_primes`: closed-form prime-power twin-unit and linear
  complete permutation counts for primes $p > 3$ and verification of the ten-prime table.

## Source correspondence

- Section 4, Theorem 16 (`T-quaternions.tex`, lines 207–212):
  `TQuaternion.natCard_linear_isPermutation_tQuaternion_zmod_prod`,
  `TQuaternion.natCard_linear_isPermutation_tQuaternion_zmod` (proved unconditionally).
- Section 4, Proposition 17 (lines 213–218):
  `TQuaternion.not_exists_twinUnit_tQuaternion_zmod_of_even`,
  `TQuaternion.not_exists_linear_isCompletePermutation_tQuaternion_zmod_of_even`,
  `TQuaternion.natCard_linear_isCompletePermutation_tQuaternion_zmod_of_even`.
- Section 4, Proposition 18 (lines 219–224):
  `TQuaternion.natCard_twinUnits_tQuaternion_zmod_three_pow`,
  `TQuaternion.natCard_homog_linear_isCompletePermutation_tQuaternion_zmod_three_pow`,
  `TQuaternion.natCard_linear_isCompletePermutation_tQuaternion_zmod_three_pow`.
- Section 4, Conjecture 19 & Remark 2 (lines 227–248, Programme-2 lines 388–417):
  `TQuaternion.twinUnitConst`,
  `TQuaternion.natCard_twinUnits_tQuaternion_zmod_prime`,
  `TQuaternion.natCard_twinUnits_tQuaternion_zmod_prime_pow`,
  `TQuaternion.natCard_homog_linear_isCompletePermutation_tQuaternion_zmod_prime_pow`,
  `TQuaternion.natCard_linear_isCompletePermutation_tQuaternion_zmod_prime_pow`,
  `TQuaternion.twinUnitConst_first_ten_primes` (proved unconditionally in closed form).
-/

@[expose] public section

open scoped Polynomial
open Finset Polynomial

namespace Papers.«arxiv_2608_09136»

namespace TQuaternion

section LinearPermutation

/-- Unconditional enumeration of linear permutation polynomials over $\mathcal{S}_{\mathbb{Z}_n}$
for $n = \prod_{r = 1}^l p_r^{e_r}$ with $l > 0$, distinct primes $p_r$, and positive exponents
$e_r$. -/
theorem natCard_linear_isPermutation_tQuaternion_zmod_prod {l : ℕ} (hl : 0 < l)
    {p e : Fin l → ℕ} (hp : ∀ r, (p r).Prime) (he : ∀ r, 0 < e r)
    (hpair : Pairwise (fun r s ↦ p r ≠ p s)) :
    let n := ∏ r, p r ^ e r
    Nat.card {f : (TQuaternion (ZMod n))[X] // f.natDegree = 1 ∧ f.IsPermutation} =
      n ^ 2 * ∏ r, (p r ^ (2 * (e r - 1)) * Nat.card (TQuaternion (ZMod (p r)))ˣ) := by
  intro n
  have hn1 : 1 < n := by
    let r₀ : Fin l := ⟨0, hl⟩
    have hr₀ : 1 < p r₀ ^ e r₀ := Nat.one_lt_pow (he r₀).ne' (hp r₀).one_lt
    have hrest : 1 ≤ ∏ r ∈ univ.erase r₀, p r ^ e r :=
      Nat.one_le_iff_ne_zero.mpr <|
        prod_ne_zero_iff.mpr fun r _ ↦ pow_ne_zero (e r) (hp r).ne_zero
    have hmul := mul_prod_erase univ (fun r ↦ p r ^ e r) (mem_univ r₀)
    change 1 < ∏ r, p r ^ e r
    rw [← hmul]
    nlinarith
  have : Fact (1 < n) := ⟨hn1⟩
  rw [natCard_linear_isPermutation, natCard_zmod,
    natCard_units_zmod_prod_prime_pow hp he hpair]

/-- Unconditional enumeration of linear permutation polynomials over $\mathcal{S}_{\mathbb{Z}_n}$
for every integer $n > 1$ in terms of the prime factorization of $n$. -/
theorem natCard_linear_isPermutation_tQuaternion_zmod {n : ℕ} (hn : 1 < n) :
    Nat.card {f : (TQuaternion (ZMod n))[X] // f.natDegree = 1 ∧ f.IsPermutation} =
      n ^ 2 * ∏ p ∈ n.primeFactors,
        (p ^ (2 * (n.factorization p - 1)) * Nat.card (TQuaternion (ZMod p))ˣ) := by
  have : Fact (1 < n) := ⟨hn⟩
  rw [natCard_linear_isPermutation, natCard_zmod,
    natCard_units_zmod_eq_prod_primeFactors (by omega)]

end LinearPermutation

section EvenModulus

/-- For every even natural number $n$ (including $n = 0$), $\mathcal{S}_{\mathbb{Z}_n}$ contains no
twin units $q, q + 1 \in U(\mathcal{S}_{\mathbb{Z}_n})$. -/
theorem not_exists_twinUnit_tQuaternion_zmod_of_even {n : ℕ} (hn : Even n) :
    ¬ ∃ q : TQuaternion (ZMod n), IsUnit q ∧ IsUnit (q + 1) := by
  rintro ⟨q, hq, hq1⟩
  let φ : ZMod n →+* ZMod 2 := ZMod.castHom (even_iff_two_dvd.mp hn) (ZMod 2)
  have hu2 : ∀ y : ZMod 2, IsUnit y → y = 1 := by decide
  have h0 : φ (q.re ^ 2 + 3 * q.imDiag ^ 2) = 1 := hu2 _ ((isUnit_iff.mp hq).map φ)
  have h1 : φ ((q.re + 1) ^ 2 + 3 * q.imDiag ^ 2) = 1 := by
    have hq1' := (isUnit_iff.mp hq1).map φ
    simpa [re_add, re_one, imDiag_add, imDiag_one] using hu2 _ hq1'
  have hdiff : ((q.re + 1) ^ 2 + 3 * q.imDiag ^ 2) - (q.re ^ 2 + 3 * q.imDiag ^ 2) =
      2 * q.re + 1 := by ring
  have hmap := congrArg φ hdiff
  rw [map_sub, h1, h0, sub_self, map_add, map_mul, map_ofNat, map_one] at hmap
  have h2z : (2 : ZMod 2) = 0 := rfl
  rw [h2z, zero_mul, zero_add] at hmap
  exact zero_ne_one hmap

/-- For every even natural number $n$, there is no linear complete permutation polynomial over
$\mathcal{S}_{\mathbb{Z}_n}$. -/
theorem not_exists_linear_isCompletePermutation_tQuaternion_zmod_of_even {n : ℕ} (hn : Even n) :
    ¬ ∃ f : (TQuaternion (ZMod n))[X], f.natDegree = 1 ∧ IsCompletePermutation f := by
  rintro ⟨f, hdeg, hcp⟩
  have hlin : f = C (f.coeff 1) * X + C (f.coeff 0) :=
    congrArg Subtype.val ((linearPolyEquiv (TQuaternion (ZMod n))).symm_apply_apply ⟨f, hdeg⟩).symm
  have htwin := isCompletePermutation_C_mul_X_add_C_iff.mp (hlin ▸ hcp)
  exact not_exists_twinUnit_tQuaternion_zmod_of_even hn ⟨f.coeff 1, htwin⟩

/-- For every even natural number $n$, the `Nat.card` of linear complete permutation polynomials
over $\mathcal{S}_{\mathbb{Z}_n}$ is $0$. -/
theorem natCard_linear_isCompletePermutation_tQuaternion_zmod_of_even {n : ℕ} (hn : Even n) :
    Nat.card {f : (TQuaternion (ZMod n))[X] // f.natDegree = 1 ∧ IsCompletePermutation f} = 0 := by
  have : IsEmpty {f : (TQuaternion (ZMod n))[X] // f.natDegree = 1 ∧ IsCompletePermutation f} :=
    ⟨fun f ↦ not_exists_linear_isCompletePermutation_tQuaternion_zmod_of_even hn ⟨f.1, f.2⟩⟩
  exact Nat.card_of_isEmpty

end EvenModulus

section PrimePowerTwinUnitLift

private lemma isTwinUnit_zmod_prime_pow_iff {p e : ℕ} (hp : p.Prime) (he : 0 < e)
    (q : TQuaternion (ZMod (p ^ e))) :
    (IsUnit q ∧ IsUnit (q + 1)) ↔
      (IsUnit (map (ZMod.castHom (dvd_pow_self p he.ne') (ZMod p)) q) ∧
        IsUnit (map (ZMod.castHom (dvd_pow_self p he.ne') (ZMod p)) q + 1)) := by
  rw [isUnit_zmod_prime_pow_iff hp he q, isUnit_zmod_prime_pow_iff hp he (q + 1), map_add, map_one]

/-- Prime-power reduction for twin units in $\mathcal{S}_{\mathbb{Z}_{p^e}}$: for any prime $p$ and
integer $e > 0$, the number of twin units in $\mathcal{S}_{\mathbb{Z}_{p^e}}$ equals
$p^{2(e - 1)}$ times the number of twin units in $\mathcal{S}_{\mathbb{Z}_p}$. -/
theorem natCard_twinUnits_tQuaternion_zmod_prime_pow_eq {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    Nat.card {q : TQuaternion (ZMod (p ^ e)) // IsUnit q ∧ IsUnit (q + 1)} =
      Nat.card {q : TQuaternion (ZMod p) // IsUnit q ∧ IsUnit (q + 1)} * p ^ (2 * (e - 1)) := by
  let eFiber : {q : TQuaternion (ZMod (p ^ e)) // IsUnit q ∧ IsUnit (q + 1)} ≃
      {q₀ : TQuaternion (ZMod p) // IsUnit q₀ ∧ IsUnit (q₀ + 1)} ×
        Fin (p ^ (e - 1)) × Fin (p ^ (e - 1)) :=
    { toFun := fun q ↦
        (⟨(tQuaternionZModPrimePowEquiv hp he q.1).1,
          (isTwinUnit_zmod_prime_pow_iff hp he q.1).mp q.2⟩,
          (tQuaternionZModPrimePowEquiv hp he q.1).2)
      invFun := fun t ↦
        ⟨(tQuaternionZModPrimePowEquiv hp he).symm (t.1.1, t.2), by
          rw [isTwinUnit_zmod_prime_pow_iff hp he, ← tQuaternionZModPrimePowEquiv_fst hp he,
            (tQuaternionZModPrimePowEquiv hp he).apply_symm_apply]
          exact t.1.2⟩
      left_inv := fun q ↦ Subtype.ext ((tQuaternionZModPrimePowEquiv hp he).symm_apply_apply q.1)
      right_inv := fun ⟨⟨q₀, hq₀⟩, r⟩ ↦ by
        have h := (tQuaternionZModPrimePowEquiv hp he).apply_symm_apply (q₀, r)
        dsimp only
        simp only [Prod.mk.injEq]
        exact ⟨Subtype.ext (congrArg Prod.fst h), congrArg Prod.snd h⟩ }
  rw [Nat.card_congr eFiber, Nat.card_prod, Nat.card_prod, Nat.card_fin, two_mul, pow_add]

end PrimePowerTwinUnitLift

section PowersOfThree

private lemma natCard_twinUnits_tQuaternion_zmod_three :
    Nat.card {q : TQuaternion (ZMod 3) // IsUnit q ∧ IsUnit (q + 1)} = 3 := by
  let e : {q : TQuaternion (ZMod 3) // IsUnit q ∧ IsUnit (q + 1)} ≃
      {p : ZMod 3 × ZMod 3 //
        IsUnit (p.1 ^ 2 + 3 * p.2 ^ 2) ∧ IsUnit ((p.1 + 1) ^ 2 + 3 * p.2 ^ 2)} :=
    { toFun := fun q ↦
        ⟨(q.1.re, q.1.imDiag), isUnit_iff.mp q.2.1, by
          simpa [re_add, re_one, imDiag_add, imDiag_one] using isUnit_iff.mp q.2.2⟩
      invFun := fun p ↦
        ⟨mk p.1.1 p.1.2, isUnit_mk_iff.mpr p.2.1, by
          rw [← mk_one_zero, mk_add_mk, add_zero, isUnit_mk_iff]
          exact p.2.2⟩
      left_inv := fun q ↦ Subtype.ext (mk_re_imDiag q.1)
      right_inv := fun _ ↦ Subtype.ext rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  decide

/-- For every integer $t > 0$, $\mathcal{S}_{\mathbb{Z}_{3^t}}$ has $3^{2t - 1}$ twin units
$q, q + 1 \in U(\mathcal{S}_{\mathbb{Z}_{3^t}})$. -/
theorem natCard_twinUnits_tQuaternion_zmod_three_pow {t : ℕ} (ht : 0 < t) :
    Nat.card {q : TQuaternion (ZMod (3 ^ t)) // IsUnit q ∧ IsUnit (q + 1)} =
      3 ^ (2 * t - 1) := by
  rw [natCard_twinUnits_tQuaternion_zmod_prime_pow_eq Nat.prime_three ht,
    natCard_twinUnits_tQuaternion_zmod_three, ← pow_succ']
  congr 1
  omega

/-- For every integer $t > 0$, there are $3^{2t - 1}$ homogeneous ($f_0 = 0$) linear complete
permutation polynomials $AX \in \mathcal{S}_{\mathbb{Z}_{3^t}}[X]$. -/
theorem natCard_homog_linear_isCompletePermutation_tQuaternion_zmod_three_pow
    {t : ℕ} (ht : 0 < t) :
    Nat.card {f : (TQuaternion (ZMod (3 ^ t)))[X] //
        f.natDegree = 1 ∧ f.coeff 0 = 0 ∧ IsCompletePermutation f} =
      3 ^ (2 * t - 1) := by
  have : Fact (1 < 3 ^ t) := ⟨Nat.one_lt_pow ht.ne' (by decide)⟩
  rw [natCard_homog_linear_isCompletePermutation,
    natCard_twinUnits_tQuaternion_zmod_three_pow ht]

/-- For every integer $t > 0$, there are $3^{4t - 1}$ linear complete permutation polynomials
$AX + B \in \mathcal{S}_{\mathbb{Z}_{3^t}}[X]$ ($3^{2t}$ constant terms times $3^{2t - 1}$ twin
units). -/
theorem natCard_linear_isCompletePermutation_tQuaternion_zmod_three_pow {t : ℕ} (ht : 0 < t) :
    Nat.card {f : (TQuaternion (ZMod (3 ^ t)))[X] // f.natDegree = 1 ∧ IsCompletePermutation f} =
      3 ^ (4 * t - 1) := by
  have : Fact (1 < 3 ^ t) := ⟨Nat.one_lt_pow ht.ne' (by decide)⟩
  rw [natCard_linear_isCompletePermutation, natCard_zmod,
    natCard_twinUnits_tQuaternion_zmod_three_pow ht, ← pow_mul, ← pow_add]
  congr 1
  omega

/-- At $t = 1$ ($n = 3$), $\mathcal{S}_{\mathbb{Z}_3}$ has $27 = 3^3$ linear complete permutation
polynomials $AX + B$, rather than $3^{2 \cdot 1 - 1} = 3$ (which counts only homogeneous $AX$). -/
theorem natCard_linear_isCompletePermutation_tQuaternion_zmod_three_eq_and_ne :
    Nat.card {f : (TQuaternion (ZMod 3))[X] // f.natDegree = 1 ∧ IsCompletePermutation f} = 27 ∧
      Nat.card {f : (TQuaternion (ZMod 3))[X] // f.natDegree = 1 ∧ IsCompletePermutation f} ≠
        3 ^ (2 * 1 - 1) := by
  have h3 : Nat.card {f : (TQuaternion (ZMod 3))[X] //
      f.natDegree = 1 ∧ IsCompletePermutation f} = 27 := by
    simpa using natCard_linear_isCompletePermutation_tQuaternion_zmod_three_pow Nat.one_pos
  exact ⟨h3, by rw [h3]; decide⟩

end PowersOfThree

section OddPrimesGreaterThanThree

/-- Scoped computable decidability of `IsSquare` on `ZMod n` for every `n : ℕ`. -/
scoped instance instDecidablePredIsSquareZMod (n : ℕ) : DecidablePred (IsSquare : ZMod n → Prop) :=
  match n with
  | 0 => inferInstanceAs (DecidablePred (IsSquare : ℤ → Prop))
  | _ + 1 => inferInstance

/-- Closed-form twin-unit proportionality constant $C_p$ for $\mathcal{S}_{\mathbb{Z}_p}$:
$(p - 2)^2$ when $p - 3$ is a square in $\mathbb{Z}_p$, and $p^2 - 2$ otherwise. -/
def twinUnitConst (p : ℕ) : ℕ :=
  if IsSquare ((p : ZMod p) - 3) then (p - 2) ^ 2 else p ^ 2 - 2

/-- Definitional unfolding of `TQuaternion.twinUnitConst`. -/
theorem twinUnitConst_def (p : ℕ) :
    twinUnitConst p = if IsSquare ((p : ZMod p) - 3) then (p - 2) ^ 2 else p ^ 2 - 2 := rfl

/-- Value of `twinUnitConst p` when $p - 3$ is a square in $\mathbb{Z}_p$. -/
theorem twinUnitConst_of_isSquare {p : ℕ} (h : IsSquare ((p : ZMod p) - 3)) :
    twinUnitConst p = (p - 2) ^ 2 :=
  ite_eq_left h

/-- Value of `twinUnitConst p` when $p - 3$ is not a square in $\mathbb{Z}_p$. -/
theorem twinUnitConst_of_not_isSquare {p : ℕ} (h : ¬ IsSquare ((p : ZMod p) - 3)) :
    twinUnitConst p = p ^ 2 - 2 :=
  ite_eq_right h

private lemma natCard_twinUnits_field (K : Type*) [Field K] [Finite K] :
    Nat.card {x : K // IsUnit x ∧ IsUnit (x + 1)} = Nat.card K - 2 := by
  let _ := Fintype.ofFinite K
  classical
  let S : Finset K := (univ.erase 0).erase (-1)
  have hmem : (-1 : K) ∈ (univ : Finset K).erase 0 :=
    mem_erase.mpr ⟨neg_ne_zero.mpr one_ne_zero, mem_univ _⟩
  have hS_card : #S = Nat.card K - 2 := by
    rw [Nat.card_eq_fintype_card, card_erase_of_mem hmem, card_erase_of_mem (mem_univ 0),
      card_univ]
    omega
  have hiff : ∀ x : K, (IsUnit x ∧ IsUnit (x + 1)) ↔ x ∈ S := by
    intro x
    simp only [S, mem_erase, mem_univ, true_and, isUnit_iff_ne_zero, ne_eq,
      add_eq_zero_iff_eq_neg, and_comm]
  rw [Nat.card_congr (Equiv.subtypeEquivRight hiff), Nat.card_eq_fintype_card, Fintype.card_coe,
    hS_card]

private def twinUnitsEquivOfRingEquiv {A B : Type*} [Semiring A] [Semiring B] (e : A ≃+* B) :
    {a : A // IsUnit a ∧ IsUnit (a + 1)} ≃ {b : B // IsUnit b ∧ IsUnit (b + 1)} where
  toFun a :=
    ⟨e a.1, a.2.1.map e, by
      have h := a.2.2.map e
      rwa [map_add, map_one] at h⟩
  invFun b :=
    ⟨e.symm b.1, b.2.1.map e.symm, by
      have h := b.2.2.map e.symm
      rwa [map_add, map_one] at h⟩
  left_inv a := Subtype.ext (e.symm_apply_apply a.1)
  right_inv b := Subtype.ext (e.apply_symm_apply b.1)

private def twinUnitsProdEquiv (A B : Type*) [Semiring A] [Semiring B] :
    {x : A × B // IsUnit x ∧ IsUnit (x + 1)} ≃
      {a : A // IsUnit a ∧ IsUnit (a + 1)} × {b : B // IsUnit b ∧ IsUnit (b + 1)} where
  toFun x :=
    ⟨⟨x.1.1, (Prod.isUnit_iff.mp x.2.1).1, (Prod.isUnit_iff.mp x.2.2).1⟩,
      ⟨x.1.2, (Prod.isUnit_iff.mp x.2.1).2, (Prod.isUnit_iff.mp x.2.2).2⟩⟩
  invFun p :=
    ⟨(p.1.1, p.2.1), Prod.isUnit_iff.mpr ⟨p.1.2.1, p.2.2.1⟩,
      Prod.isUnit_iff.mpr ⟨p.1.2.2, p.2.2.2⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl

/-- For every prime $p > 3$, the number of twin units in $\mathcal{S}_{\mathbb{Z}_p}$ equals
`twinUnitConst p` (namely $(p - 2)^2$ in the split case and $p^2 - 2$ in the inert field case). -/
theorem natCard_twinUnits_tQuaternion_zmod_prime {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Nat.card {q : TQuaternion (ZMod p) // IsUnit q ∧ IsUnit (q + 1)} = twinUnitConst p := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hsq : IsSquare ((p : ZMod p) - 3)
  · rw [twinUnitConst_of_isSquare hsq]
    obtain ⟨r, hr⟩ := hsq
    have hr' : r * r = -3 := by simpa [ZMod.natCast_self] using hr.symm
    rw [Nat.card_congr (twinUnitsEquivOfRingEquiv (splitRingEquiv hp3 hr')),
      Nat.card_congr (twinUnitsProdEquiv _ _), Nat.card_prod,
      natCard_twinUnits_field (ZMod p), Nat.card_zmod, sq]
  · rw [twinUnitConst_of_not_isSquare hsq]
    let _ : Field (TQuaternion (ZMod p)) := (isField_zmod_iff p).mpr ⟨hp3, hp, hsq⟩ |>.toField
    rw [natCard_twinUnits_field (TQuaternion (ZMod p)), natCard_zmod]

/-- Closed-form prime-power twin-unit formula: for every prime $p > 3$ and integer $e > 0$,
$\mathcal{S}_{\mathbb{Z}_{p^e}}$ has `twinUnitConst p * p ^ (2 * e - 2)` twin units. -/
theorem natCard_twinUnits_tQuaternion_zmod_prime_pow {p e : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (he : 0 < e) :
    Nat.card {q : TQuaternion (ZMod (p ^ e)) // IsUnit q ∧ IsUnit (q + 1)} =
      twinUnitConst p * p ^ (2 * e - 2) := by
  rw [natCard_twinUnits_tQuaternion_zmod_prime_pow_eq hp he,
    natCard_twinUnits_tQuaternion_zmod_prime hp hp3]
  congr 2
  omega

/-- Closed-form count of homogeneous ($f_0 = 0$) linear complete permutation polynomials
$AX \in \mathcal{S}_{\mathbb{Z}_{p^e}}[X]$ for every prime $p > 3$ and integer $e > 0$:
`twinUnitConst p * p ^ (2 * e - 2)`. -/
theorem natCard_homog_linear_isCompletePermutation_tQuaternion_zmod_prime_pow
    {p e : ℕ} (hp : p.Prime) (hp3 : 3 < p) (he : 0 < e) :
    Nat.card {f : (TQuaternion (ZMod (p ^ e)))[X] //
        f.natDegree = 1 ∧ f.coeff 0 = 0 ∧ IsCompletePermutation f} =
      twinUnitConst p * p ^ (2 * e - 2) := by
  have : Fact (1 < p ^ e) := ⟨Nat.one_lt_pow he.ne' (by omega)⟩
  rw [natCard_homog_linear_isCompletePermutation,
    natCard_twinUnits_tQuaternion_zmod_prime_pow hp hp3 he]

/-- Closed-form count of all linear complete permutation polynomials
$AX + B \in \mathcal{S}_{\mathbb{Z}_{p^e}}[X]$ for every prime $p > 3$ and integer $e > 0$:
`twinUnitConst p * p ^ (4 * e - 2)`. -/
theorem natCard_linear_isCompletePermutation_tQuaternion_zmod_prime_pow
    {p e : ℕ} (hp : p.Prime) (hp3 : 3 < p) (he : 0 < e) :
    Nat.card {f : (TQuaternion (ZMod (p ^ e)))[X] //
        f.natDegree = 1 ∧ IsCompletePermutation f} =
      twinUnitConst p * p ^ (4 * e - 2) := by
  have : Fact (1 < p ^ e) := ⟨Nat.one_lt_pow he.ne' (by omega)⟩
  rw [natCard_linear_isCompletePermutation, natCard_zmod,
    natCard_twinUnits_tQuaternion_zmod_prime_pow hp hp3 he,
    mul_comm ((p ^ e) ^ 2), mul_assoc, ← pow_mul, ← pow_add]
  congr 2
  omega

/-- Concrete scaling check at $p = 5$ ($e = 1$ vs. $e = 2$): $\mathcal{S}_{\mathbb{Z}_5}$ has
$575 = 23 \cdot 5^2$ linear complete permutation polynomials $AX + B$, while
$\mathcal{S}_{\mathbb{Z}_{25}}$ has $359375 = 23 \cdot 5^6 = 575 \cdot 5^4 \ne 575 \cdot 5^2$. -/
theorem natCard_linear_isCompletePermutation_zmod_five_and_twentyFive :
    Nat.card {f : (TQuaternion (ZMod 5))[X] // f.natDegree = 1 ∧ IsCompletePermutation f} = 575 ∧
      Nat.card {f : (TQuaternion (ZMod 25))[X] //
          f.natDegree = 1 ∧ IsCompletePermutation f} = 359375 ∧
      Nat.card {f : (TQuaternion (ZMod 25))[X] // f.natDegree = 1 ∧ IsCompletePermutation f} ≠
        Nat.card {f : (TQuaternion (ZMod 5))[X] // f.natDegree = 1 ∧ IsCompletePermutation f} *
          5 ^ (2 * 2 - 2) := by
  have hp5 : Nat.Prime 5 := by decide
  have hc5 : twinUnitConst 5 = 23 := by decide
  have h5 : Nat.card {f : (TQuaternion (ZMod 5))[X] //
      f.natDegree = 1 ∧ IsCompletePermutation f} = 575 := by
    simpa [hc5] using
      natCard_linear_isCompletePermutation_tQuaternion_zmod_prime_pow hp5 (by decide) Nat.one_pos
  have h25 : Nat.card {f : (TQuaternion (ZMod 25))[X] //
      f.natDegree = 1 ∧ IsCompletePermutation f} = 359375 := by
    have := natCard_linear_isCompletePermutation_tQuaternion_zmod_prime_pow
      hp5 (by decide) (by decide : 0 < 2)
    rw [hc5] at this
    simpa using this
  exact ⟨h5, h25, by rw [h5, h25]; decide⟩

/-- Exact values of `twinUnitConst p` for the first ten primes $p > 3$ ($5 \le p \le 37$). -/
theorem twinUnitConst_first_ten_primes :
    twinUnitConst 5 = 23 ∧
      twinUnitConst 7 = 25 ∧
      twinUnitConst 11 = 119 ∧
      twinUnitConst 13 = 121 ∧
      twinUnitConst 17 = 287 ∧
      twinUnitConst 19 = 289 ∧
      twinUnitConst 23 = 527 ∧
      twinUnitConst 29 = 839 ∧
      twinUnitConst 31 = 841 ∧
      twinUnitConst 37 = 1225 := by
  decide

end OddPrimesGreaterThanThree

end TQuaternion

end Papers.«arxiv_2608_09136»
