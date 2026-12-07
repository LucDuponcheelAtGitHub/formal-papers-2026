module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahid Nourozi, Roxana Smarandache, David G.
   M. Mitchell, "Quantum LDPC Codes from Polynomial Minors", arXiv:2610.19459 (v1),
   https://arxiv.org/abs/2610.19459. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_19459.CirculantRing
public import PaperLib.InformationTheory.Coding.CyclicCode
public import Mathlib.Algebra.EuclideanDomain.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.PrincipalIdealDomain
public import TauCeti.FieldTheory.Finite.EulerCriterion
public import TauCeti.InformationTheory.Coding.GeneratorParityCheck

import Mathlib.Algebra.Field.ZMod

/-!
# Residue Conditions, Multiplier Criterion, and Small-Weight Codewords

This module formalizes Sections III-C, III-D, III-E, and IV-C of Nourozi, Smarandache, and
Mitchell, *Quantum LDPC Codes from Polynomial Minors* (`arXiv:2610.19459v1`):

1. Shifted `2 × 3` minors `shiftMinor1`, `shiftMinor2`, `shiftMinor3`.
2. Residue-field rank-one characterization and finite-field cube-root counting over
   `𝔽₂[X] / ⟨p⟩`.
3. Chinese Remainder Theorem existence of polynomials `(a, b, c)` realizing prescribed factors
   `g` and `f` of `X^N + 1` for odd `N`.
4. Generator-matrix multiplier invariance: multiplying
   `z = (Δ₁, Δ₂, Δ₃)` by `q ∈ 𝔽₂[X]` preserves the row space (and parity-check code) of the
   circulant expansion iff `IsCoprime q ((X^N + 1) / g₁)`.
5. Remainder-collision construction producing low-weight multiples of
   `g` of Hamming weight at most `|S| + |T|` (in particular `≤ 6` for `|S| = |T| = 3` and `≤ 5`
   for `|S| = 2, |T| = 3`).

## Main declarations

* `Papers.arxiv_2610_19459.shiftMinor1`, `Papers.arxiv_2610_19459.shiftMinor2`,
  `Papers.arxiv_2610_19459.shiftMinor3`: the three shifted `2 × 3` minors in `(ZMod 2)[X]`.
* `Papers.arxiv_2610_19459.shiftMinors_dvd_iff_exists_cubic`,
  `Papers.arxiv_2610_19459.shiftMinors_zero_dvd_iff_exists_unity`,
  `Papers.arxiv_2610_19459.shiftMinors_zero_dvd_of_mk_eq`: Proposition 6 and its `t = 0` /
  `ℓ = 1` specializations.
* `Papers.arxiv_2610_19459.existsUnique_cubeRoot_X_pow_of_odd_natDegree`,
  `Papers.arxiv_2610_19459.exists_cubeRoot_X_pow_iff_of_even_natDegree`,
  `Papers.arxiv_2610_19459.ncard_cubeRoots_X_pow_of_even_natDegree`: existence and counting of
  solutions to `ℓ^3 = X^t` in `𝔽₂[X] / ⟨p⟩`.
* `Papers.arxiv_2610_19459.exists_poly_of_crt_residue_conditions`: Section III-D CRT existence.
* `Papers.arxiv_2610_19459.blockCirculant_smul_generatedBy_eq_iff`,
  `Papers.arxiv_2610_19459.blockCirculant_smul_checkedBy_eq_iff`: Proposition 7.
* `Papers.arxiv_2610_19459.remSum`, `Papers.arxiv_2610_19459.dvd_sum_X_pow_add_of_remSum_eq`,
  `Papers.arxiv_2610_19459.card_support_sum_X_pow_add_le`: Section IV-C remainder collision.

## Source correspondence

* `Minors-Code-latest.tex` (`arXiv:2610.19459v1`), Sections III-C,
  III-D, III-E, and IV-C: Proposition 6, Eq. (31).

## Formalization Notes

None.
-/

public section

open Polynomial Matrix Finset
open scoped BigOperators

namespace Papers.arxiv_2610_19459

/-! ### 1. Shifted `2 × 3` minors in `(ZMod 2)[X]` -/

/-- First shifted `2 × 3` minor `Δ₁(a, b, c) = b² + a c` in `(ZMod 2)[X]`. -/
@[expose] noncomputable def shiftMinor1 (a b c : (ZMod 2)[X]) : (ZMod 2)[X] := b ^ 2 + a * c

/-- Second shifted `2 × 3` minor `Δ₂(t; a, b, c) = a b + Xᵗ c²` in `(ZMod 2)[X]`. -/
@[expose] noncomputable def shiftMinor2 (t : ℕ) (a b c : (ZMod 2)[X]) : (ZMod 2)[X] :=
  a * b + X ^ t * c ^ 2

/-- Third shifted `2 × 3` minor `Δ₃(t; a, b, c) = a² + Xᵗ b c` in `(ZMod 2)[X]`. -/
@[expose] noncomputable def shiftMinor3 (t : ℕ) (a b c : (ZMod 2)[X]) : (ZMod 2)[X] :=
  a ^ 2 + X ^ t * b * c

/-- Defining equation for `shiftMinor1`. -/
theorem shiftMinor1_def (a b c : (ZMod 2)[X]) : shiftMinor1 a b c = b ^ 2 + a * c := rfl

/-- Defining equation for `shiftMinor2`. -/
theorem shiftMinor2_def (t : ℕ) (a b c : (ZMod 2)[X]) :
    shiftMinor2 t a b c = a * b + X ^ t * c ^ 2 := rfl

/-- Defining equation for `shiftMinor3`. -/
theorem shiftMinor3_def (t : ℕ) (a b c : (ZMod 2)[X]) :
    shiftMinor3 t a b c = a ^ 2 + X ^ t * b * c := rfl

private lemma shiftMinor1_sub_dvd {p a b c a' b' c' : (ZMod 2)[X]}
    (ha : p ∣ a - a') (hb : p ∣ b - b') (hc : p ∣ c - c') :
    p ∣ shiftMinor1 a b c - shiftMinor1 a' b' c' := by
  rw [show shiftMinor1 a b c - shiftMinor1 a' b' c' =
      (b + b') * (b - b') + (a - a') * c + a' * (c - c') by
    rw [shiftMinor1_def, shiftMinor1_def]; ring]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_right hb _) (dvd_mul_of_dvd_left ha _))
    (dvd_mul_of_dvd_right hc _)

private lemma shiftMinor2_sub_dvd (t : ℕ) {p a b c a' b' c' : (ZMod 2)[X]}
    (ha : p ∣ a - a') (hb : p ∣ b - b') (hc : p ∣ c - c') :
    p ∣ shiftMinor2 t a b c - shiftMinor2 t a' b' c' := by
  rw [show shiftMinor2 t a b c - shiftMinor2 t a' b' c' =
      (a - a') * b + a' * (b - b') + X ^ t * (c + c') * (c - c') by
    rw [shiftMinor2_def, shiftMinor2_def]; ring]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_right hb _))
    (dvd_mul_of_dvd_right hc _)

private lemma shiftMinor3_sub_dvd (t : ℕ) {p a b c a' b' c' : (ZMod 2)[X]}
    (ha : p ∣ a - a') (hb : p ∣ b - b') (hc : p ∣ c - c') :
    p ∣ shiftMinor3 t a b c - shiftMinor3 t a' b' c' := by
  rw [show shiftMinor3 t a b c - shiftMinor3 t a' b' c' =
      (a + a') * (a - a') + X ^ t * (b - b') * c + X ^ t * b' * (c - c') by
    rw [shiftMinor3_def, shiftMinor3_def]; ring]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_right ha _)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hb _) _)) (dvd_mul_of_dvd_right hc _)

/-! ### 2. Section III-C: Residue rank-one condition (Proposition 6) and cube-root count -/

private lemma dvd_iff_quotMk_eq_zero (p u : (ZMod 2)[X]) :
    p ∣ u ↔ Ideal.Quotient.mk (Ideal.span ({p} : Set (ZMod 2)[X])) u = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

private lemma residueField_charP {p : (ZMod 2)[X]} (hp : Irreducible p) :
    CharP ((ZMod 2)[X] ⧸ Ideal.span ({p} : Set (ZMod 2)[X])) 2 := by
  refine ⟨fun n ↦ ?_⟩
  rw [← map_natCast (Ideal.Quotient.mk _), ← dvd_iff_quotMk_eq_zero]
  refine ⟨fun hpn ↦ ?_, fun h2n ↦ ?_⟩
  · by_contra h2n
    have h1 : (n : ZMod 2) = 1 := by
      have hm : n % 2 = 1 := by omega
      rw [← ZMod.natCast_mod n 2, hm]; rfl
    rw [← map_natCast C n, h1, map_one] at hpn
    exact hp.not_isUnit (isUnit_of_dvd_one hpn)
  · rw [← map_natCast C n, (ZMod.natCast_eq_zero_iff n 2).mpr h2n, map_zero]; exact dvd_zero p

private lemma residueField_mk_X_ne_zero {N : ℕ} [NeZero N] {p : (ZMod 2)[X]}
    (hp : Irreducible p) (hpN : p ∣ polyModulus N) :
    Ideal.Quotient.mk (Ideal.span ({p} : Set (ZMod 2)[X])) X ≠ 0 := by
  rw [ne_eq, ← dvd_iff_quotMk_eq_zero]; intro hpX
  have hdvd1 : p ∣ (1 : (ZMod 2)[X]) := by
    rw [show (1 : (ZMod 2)[X]) = polyModulus N - X ^ N by rw [polyModulus_def]; ring]
    exact dvd_sub hpN (dvd_pow hpX (NeZero.ne N))
  exact hp.not_isUnit (isUnit_of_dvd_one hdvd1)

private noncomputable def residueFieldLinearEquivFun {p : (ZMod 2)[X]} (hp : Irreducible p) :
    ((ZMod 2)[X] ⧸ Ideal.span ({p} : Set (ZMod 2)[X])) ≃ₗ[ZMod 2]
      (Fin p.natDegree → ZMod 2) := by
  let I := Ideal.span ({p} : Set (ZMod 2)[X])
  have hpdeg : p.natDegree ≠ 0 := (Irreducible.natDegree_pos hp).ne'
  refine (LinearEquiv.ofBijective
    { toFun := fun q : Polynomial.degreeLT (ZMod 2) p.natDegree ↦ Ideal.Quotient.mk I q.1
      map_add' := fun _ _ ↦ map_add _ _ _
      map_smul' := fun c q ↦ by
        change Ideal.Quotient.mk I (c • q.1) = c • Ideal.Quotient.mk I q.1
        rw [Algebra.smul_def, Algebra.smul_def, map_mul]; rfl } ⟨?_, ?_⟩).symm.trans
    (Polynomial.degreeLTEquiv (ZMod 2) p.natDegree)
  · intro q₁ q₂ hq; apply Subtype.ext
    have hdvd : p ∣ q₁.1 - q₂.1 := (dvd_iff_quotMk_eq_zero p _).mpr (sub_eq_zero.mpr hq)
    by_contra hne
    have hsub : q₁.1 - q₂.1 ≠ 0 := sub_ne_zero.mpr hne
    have hdeg_lt : (q₁.1 - q₂.1).natDegree < p.natDegree :=
      lt_of_le_of_lt (Polynomial.natDegree_sub_le q₁.1 q₂.1) (max_lt
        (if h1 : q₁.1 = 0 then by
            rw [h1, Polynomial.natDegree_zero]; exact Irreducible.natDegree_pos hp
          else (Polynomial.natDegree_lt_iff_degree_lt h1).mpr (Polynomial.mem_degreeLT.mp q₁.2))
        (if h2 : q₂.1 = 0 then by
            rw [h2, Polynomial.natDegree_zero]; exact Irreducible.natDegree_pos hp
          else (Polynomial.natDegree_lt_iff_degree_lt h2).mpr (Polynomial.mem_degreeLT.mp q₂.2)))
    exact hsub (Polynomial.eq_zero_of_dvd_of_natDegree_lt hdvd hdeg_lt)
  · intro x; obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hrem_mem : f % p ∈ Polynomial.degreeLT (ZMod 2) p.natDegree := by
      rw [Polynomial.mem_degreeLT]
      by_cases hr0 : f % p = 0
      · rw [hr0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
      · rw [Polynomial.degree_eq_natDegree hr0]
        exact Nat.cast_lt.mpr (Polynomial.natDegree_mod_lt f hpdeg)
    refine ⟨⟨f % p, hrem_mem⟩, ?_⟩
    change Ideal.Quotient.mk I (f % p) = Ideal.Quotient.mk I f
    rw [eq_comm, ← sub_eq_zero, ← map_sub, ← dvd_iff_quotMk_eq_zero]
    exact ⟨f / p, (eq_sub_iff_add_eq'.mpr (EuclideanDomain.mod_add_div f p)).symm⟩

private lemma residueField_finite {p : (ZMod 2)[X]} (hp : Irreducible p) :
    Finite ((ZMod 2)[X] ⧸ Ideal.span ({p} : Set (ZMod 2)[X])) :=
  Finite.of_equiv _ (residueFieldLinearEquivFun hp).toEquiv.symm

private lemma residueField_natCard {p : (ZMod 2)[X]} (hp : Irreducible p) :
    Nat.card ((ZMod 2)[X] ⧸ Ideal.span ({p} : Set (ZMod 2)[X])) = 2 ^ p.natDegree := by
  rw [Nat.card_congr (residueFieldLinearEquivFun hp).toEquiv, Nat.card_fun, Nat.card_zmod,
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- **Proposition 6**: for an irreducible divisor
`p ∣ X^N + 1` and polynomials `a, b, c ∈ 𝔽₂[X]` not all divisible by `p`, the three shifted
minors vanish modulo `p` if and only if in the residue field `K = 𝔽₂[X] / ⟨p⟩` there exist nonzero
`s, ℓ ∈ K` with `ℓ^3 = X^t` and `(a, b, c) = (s, s ℓ⁻¹, s (ℓ^2)⁻¹)` modulo `p`. -/
theorem shiftMinors_dvd_iff_exists_cubic {N : ℕ} [NeZero N] {p : (ZMod 2)[X]}
    (hp : Irreducible p) (hpN : p ∣ polyModulus N) (t : ℕ) (a b c : (ZMod 2)[X])
    (hnotall : ¬ (p ∣ a ∧ p ∣ b ∧ p ∣ c)) :
    let _ := PrincipalIdealRing.isMaximal_of_irreducible hp
    let _ := Ideal.Quotient.field (Ideal.span ({p} : Set (ZMod 2)[X]))
    (p ∣ shiftMinor1 a b c ∧ p ∣ shiftMinor2 t a b c ∧ p ∣ shiftMinor3 t a b c) ↔
      ∃ (s ℓ : (ZMod 2)[X] ⧸ Ideal.span ({p} : Set (ZMod 2)[X])),
        s ≠ 0 ∧ ℓ ≠ 0 ∧
        ℓ ^ 3 = (Ideal.Quotient.mk (Ideal.span ({p} : Set (ZMod 2)[X])) X) ^ t ∧
        Ideal.Quotient.mk (Ideal.span ({p} : Set (ZMod 2)[X])) a = s ∧
        Ideal.Quotient.mk (Ideal.span ({p} : Set (ZMod 2)[X])) b = s * ℓ⁻¹ ∧
        Ideal.Quotient.mk (Ideal.span ({p} : Set (ZMod 2)[X])) c = s * (ℓ ^ 2)⁻¹ := by
  intro _ _
  let I := Ideal.span ({p} : Set (ZMod 2)[X])
  let _ : Field ((ZMod 2)[X] ⧸ I) := Ideal.Quotient.field I
  let mk : (ZMod 2)[X] →+* ((ZMod 2)[X] ⧸ I) := Ideal.Quotient.mk I
  have hchar : CharP ((ZMod 2)[X] ⧸ I) 2 := residueField_charP hp
  have hxt0 : mk X ^ t ≠ 0 := pow_ne_zero t (residueField_mk_X_ne_zero hp hpN)
  constructor
  · rintro ⟨hm1, hm2, hm3⟩
    rw [dvd_iff_quotMk_eq_zero, shiftMinor1_def, map_add, map_pow, map_mul] at hm1
    rw [dvd_iff_quotMk_eq_zero, shiftMinor2_def, map_add, map_mul, map_mul, map_pow, map_pow] at hm2
    rw [dvd_iff_quotMk_eq_zero, shiftMinor3_def, map_add, map_pow, map_mul, map_mul, map_pow] at hm3
    have heq1 : mk b ^ 2 = mk a * mk c := CharTwo.add_eq_zero.mp hm1
    have heq2 : mk a * mk b = mk X ^ t * mk c ^ 2 := CharTwo.add_eq_zero.mp hm2
    have heq3 : mk a ^ 2 = mk X ^ t * mk b * mk c := CharTwo.add_eq_zero.mp hm3
    have ha0 : mk a ≠ 0 := by
      intro ha
      have hb : mk b = 0 := (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp (by rw [heq1, ha, zero_mul])
      have hc : mk c = 0 := (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp
        ((mul_eq_zero.mp (by rw [← heq2, ha, zero_mul])).resolve_left hxt0)
      exact hnotall ⟨(dvd_iff_quotMk_eq_zero p a).mpr ha,
        (dvd_iff_quotMk_eq_zero p b).mpr hb, (dvd_iff_quotMk_eq_zero p c).mpr hc⟩
    have hb0 : mk b ≠ 0 := fun hb ↦ ha0 ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp
      (by rw [heq3, hb, mul_zero, zero_mul]))
    have hℓ : mk a * (mk b)⁻¹ ≠ 0 := mul_ne_zero ha0 (inv_ne_zero hb0)
    have hb_rel : mk b = mk a * (mk a * (mk b)⁻¹)⁻¹ := by
      rw [mul_inv, inv_inv, ← mul_assoc, mul_inv_cancel₀ ha0, one_mul]
    have hc_rel : mk c = mk a * ((mk a * (mk b)⁻¹) ^ 2)⁻¹ := by
      have hc_eq : mk c = mk b ^ 2 * (mk a)⁻¹ := by rw [heq1]; field_simp [ha0]
      rw [hc_eq, mul_pow, mul_inv, inv_pow, inv_inv, ← inv_pow, sq ((mk a)⁻¹)]
      field_simp [ha0]
    refine ⟨mk a, mk a * (mk b)⁻¹, ha0, hℓ, ?_, rfl, hb_rel, hc_rel⟩
    have hsq : mk a ^ 2 * (mk a * (mk b)⁻¹) ^ 3 = mk a ^ 2 * mk X ^ t := by
      calc
        mk a ^ 2 * (mk a * (mk b)⁻¹) ^ 3
            = (mk X ^ t * mk b * mk c) * (mk a * (mk b)⁻¹) ^ 3 := by rw [← heq3]
        _ = (mk X ^ t * (mk a * (mk a * (mk b)⁻¹)⁻¹) * (mk a * ((mk a * (mk b)⁻¹) ^ 2)⁻¹)) *
              (mk a * (mk b)⁻¹) ^ 3 := by
              conv_lhs => arg 1; rw [hb_rel, hc_rel]
        _ = mk a ^ 2 * mk X ^ t * (((mk a * (mk b)⁻¹)⁻¹ * (mk a * (mk b)⁻¹)) *
              (((mk a * (mk b)⁻¹) ^ 2)⁻¹ * (mk a * (mk b)⁻¹) ^ 2)) := by ring
        _ = mk a ^ 2 * mk X ^ t := by
              rw [inv_mul_cancel₀ hℓ, inv_mul_cancel₀ (pow_ne_zero 2 hℓ), mul_one, mul_one]
    exact mul_left_cancel₀ (pow_ne_zero 2 ha0) hsq
  · rintro ⟨s, ℓ, _, hℓ0, hℓ3, ha, hb, hc⟩
    rw [dvd_iff_quotMk_eq_zero, shiftMinor1_def, map_add, map_pow, map_mul]
    rw [dvd_iff_quotMk_eq_zero, shiftMinor2_def, map_add, map_mul, map_mul, map_pow, map_pow]
    rw [dvd_iff_quotMk_eq_zero, shiftMinor3_def, map_add, map_pow, map_mul, map_mul, map_pow]
    change mk b ^ 2 + mk a * mk c = 0 ∧
      mk a * mk b + mk X ^ t * mk c ^ 2 = 0 ∧ mk a ^ 2 + mk X ^ t * mk b * mk c = 0
    rw [ha, hb, hc, ← hℓ3]
    refine ⟨?_, ?_, ?_⟩
    · rw [show (s * ℓ⁻¹) ^ 2 = s * (s * (ℓ ^ 2)⁻¹) by rw [mul_pow, inv_pow]; ring,
        CharTwo.add_self_eq_zero]
    · have hcancel : ℓ ^ 3 * ((ℓ ^ 2)⁻¹) ^ 2 = ℓ⁻¹ := by
        apply mul_right_cancel₀ hℓ0
        rw [inv_mul_cancel₀ hℓ0,
          show ℓ ^ 3 * ((ℓ ^ 2)⁻¹) ^ 2 * ℓ = (ℓ ^ 2 * (ℓ ^ 2)⁻¹) ^ 2 by ring,
          mul_inv_cancel₀ (pow_ne_zero 2 hℓ0), one_pow]
      rw [show s * (s * ℓ⁻¹) = ℓ ^ 3 * (s * (ℓ ^ 2)⁻¹) ^ 2 by
        calc s * (s * ℓ⁻¹) = s ^ 2 * ℓ⁻¹ := by ring
          _ = s ^ 2 * (ℓ ^ 3 * ((ℓ ^ 2)⁻¹) ^ 2) := by rw [hcancel]
          _ = ℓ ^ 3 * (s * (ℓ ^ 2)⁻¹) ^ 2 := by ring, CharTwo.add_self_eq_zero]
    · have hcancel : ℓ ^ 3 * (ℓ⁻¹ * (ℓ ^ 2)⁻¹) = 1 := by
        rw [show ℓ ^ 3 = ℓ * ℓ ^ 2 by ring, mul_mul_mul_comm, mul_inv_cancel₀ hℓ0,
          mul_inv_cancel₀ (pow_ne_zero 2 hℓ0), mul_one]
      rw [show s ^ 2 = ℓ ^ 3 * (s * ℓ⁻¹) * (s * (ℓ ^ 2)⁻¹) by
        calc s ^ 2 = s ^ 2 * (ℓ ^ 3 * (ℓ⁻¹ * (ℓ ^ 2)⁻¹)) := by rw [hcancel, mul_one]
          _ = ℓ ^ 3 * (s * ℓ⁻¹) * (s * (ℓ ^ 2)⁻¹) := by ring, CharTwo.add_self_eq_zero]

/-- **Specialization of Proposition 6 to `t = 0`**: for irreducible
`p ∣ X^N + 1` and `(a, b, c)` not all zero modulo `p`, the three `t = 0` shifted minors vanish
modulo `p` iff `(a, b, c) = (s, s ℓ², s ℓ)` in `𝔽₂[X] / ⟨p⟩` for some nonzero `s, ℓ` with
`ℓ^3 = 1`. -/
theorem shiftMinors_zero_dvd_iff_exists_unity {N : ℕ} [NeZero N] {p : (ZMod 2)[X]}
    (hp : Irreducible p) (hpN : p ∣ polyModulus N) (a b c : (ZMod 2)[X])
    (hnotall : ¬ (p ∣ a ∧ p ∣ b ∧ p ∣ c)) :
    let _ := PrincipalIdealRing.isMaximal_of_irreducible hp
    let _ := Ideal.Quotient.field (Ideal.span ({p} : Set (ZMod 2)[X]))
    (p ∣ shiftMinor1 a b c ∧ p ∣ shiftMinor2 0 a b c ∧ p ∣ shiftMinor3 0 a b c) ↔
      ∃ (s ℓ : (ZMod 2)[X] ⧸ Ideal.span ({p} : Set (ZMod 2)[X])),
        s ≠ 0 ∧ ℓ ≠ 0 ∧ ℓ ^ 3 = 1 ∧
        Ideal.Quotient.mk (Ideal.span ({p} : Set (ZMod 2)[X])) a = s ∧
        Ideal.Quotient.mk (Ideal.span ({p} : Set (ZMod 2)[X])) b = s * ℓ ^ 2 ∧
        Ideal.Quotient.mk (Ideal.span ({p} : Set (ZMod 2)[X])) c = s * ℓ := by
  intro _ _
  let I := Ideal.span ({p} : Set (ZMod 2)[X])
  let _ : Field ((ZMod 2)[X] ⧸ I) := Ideal.Quotient.field I
  have hcubic := shiftMinors_dvd_iff_exists_cubic hp hpN 0 a b c hnotall
  dsimp only at hcubic; rw [hcubic]; simp only [pow_zero]
  refine exists_congr fun s ↦ exists_congr fun ℓ ↦ ?_
  have hinv_iff : ∀ hℓ3 : ℓ ^ 3 = 1, ℓ⁻¹ = ℓ ^ 2 ∧ (ℓ ^ 2)⁻¹ = ℓ := fun hℓ3 ↦
    ⟨inv_eq_of_mul_eq_one_right (by rw [← pow_succ', hℓ3]),
     inv_eq_of_mul_eq_one_right (by rw [← pow_succ, hℓ3])⟩
  exact ⟨fun ⟨hs, hℓ0, hℓ3, ha, hb, hc⟩ ↦ let ⟨h1, h2⟩ := hinv_iff hℓ3
      ⟨hs, hℓ0, hℓ3, ha, by rw [hb, h1], by rw [hc, h2]⟩,
    fun ⟨hs, hℓ0, hℓ3, ha, hb, hc⟩ ↦ let ⟨h1, h2⟩ := hinv_iff hℓ3
      ⟨hs, hℓ0, hℓ3, ha, by rw [hb, h1], by rw [hc, h2]⟩⟩

/-- **Equal-residue specialization**: if `a ≡ b ≡ c (mod p)`, then all three
`t = 0` shifted minors vanish modulo `p`. -/
theorem shiftMinors_zero_dvd_of_mk_eq {p : (ZMod 2)[X]} (hp : Irreducible p)
    {a b c : (ZMod 2)[X]}
    (hab : Ideal.Quotient.mk (Ideal.span ({p} : Set (ZMod 2)[X])) a =
      Ideal.Quotient.mk (Ideal.span ({p} : Set (ZMod 2)[X])) b)
    (hbc : Ideal.Quotient.mk (Ideal.span ({p} : Set (ZMod 2)[X])) b =
      Ideal.Quotient.mk (Ideal.span ({p} : Set (ZMod 2)[X])) c) :
    p ∣ shiftMinor1 a b c ∧ p ∣ shiftMinor2 0 a b c ∧ p ∣ shiftMinor3 0 a b c := by
  let I := Ideal.span ({p} : Set (ZMod 2)[X])
  have _ : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hp
  let _ : Field ((ZMod 2)[X] ⧸ I) := Ideal.Quotient.field I
  let mk : (ZMod 2)[X] →+* ((ZMod 2)[X] ⧸ I) := Ideal.Quotient.mk I
  have _ : CharP ((ZMod 2)[X] ⧸ I) 2 := residueField_charP hp
  have hac : mk a = mk c := hab.trans hbc
  refine ⟨?_, ?_, ?_⟩
  · rw [dvd_iff_quotMk_eq_zero, shiftMinor1_def, map_add, map_pow, map_mul]
    change mk b ^ 2 + mk a * mk c = 0; rw [← hab, ← hac, ← sq, CharTwo.add_self_eq_zero]
  · rw [dvd_iff_quotMk_eq_zero, shiftMinor2_def, pow_zero, one_mul, map_add, map_mul, map_pow]
    change mk a * mk b + mk c ^ 2 = 0; rw [← hab, ← hac, ← sq, CharTwo.add_self_eq_zero]
  · rw [dvd_iff_quotMk_eq_zero, shiftMinor3_def, pow_zero, one_mul, map_add, map_pow, map_mul]
    change mk a ^ 2 + mk b * mk c = 0; rw [← hab, ← hac, ← sq, CharTwo.add_self_eq_zero]

private lemma two_pow_mod_three_of_odd {r : ℕ} (hr : Odd r) : 2 ^ r % 3 = 2 := by
  obtain ⟨k, rfl⟩ := hr
  induction k with
  | zero => decide
  | succ k ih => rw [show 2 ^ (2 * (k + 1) + 1) = 4 * 2 ^ (2 * k + 1) by ring, Nat.mul_mod, ih]

private lemma three_dvd_two_pow_sub_one_of_even {r : ℕ} (hr : Even r) : 3 ∣ 2 ^ r - 1 := by
  obtain ⟨k, rfl⟩ := hr
  have hmod : 2 ^ (k + k) % 3 = 1 := by
    induction k with
    | zero => decide
    | succ k ih => rw [show 2 ^ (k + 1 + (k + 1)) = 4 * 2 ^ (k + k) by ring, Nat.mul_mod, ih]
  have hge : 1 ≤ 2 ^ (k + k) := Nat.one_le_two_pow; omega

/-- **Unique cube root in odd-degree extensions (Section III-C)**: when `p ∣ X^N + 1` is
irreducible of odd degree, `ℓ^3 = X^t` has a unique solution `ℓ ∈ 𝔽₂[X] / ⟨p⟩` for every `t`. -/
theorem existsUnique_cubeRoot_X_pow_of_odd_natDegree {N : ℕ} [NeZero N] {p : (ZMod 2)[X]}
    (hp : Irreducible p) (hpN : p ∣ polyModulus N) (hodd : Odd p.natDegree) (t : ℕ) :
    ∃! ℓ : (ZMod 2)[X] ⧸ Ideal.span ({p} : Set (ZMod 2)[X]),
      ℓ ^ 3 = (Ideal.Quotient.mk (Ideal.span ({p} : Set (ZMod 2)[X])) X) ^ t := by
  let I := Ideal.span ({p} : Set (ZMod 2)[X])
  have _ : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hp
  let _ : Field ((ZMod 2)[X] ⧸ I) := Ideal.Quotient.field I
  have _ : Finite ((ZMod 2)[X] ⧸ I) := residueField_finite hp
  let _ : Fintype ((ZMod 2)[X] ⧸ I) := Fintype.ofFinite _
  have hcard : Fintype.card ((ZMod 2)[X] ⧸ I) = 2 ^ p.natDegree := by
    rw [← Nat.card_eq_fintype_card]; exact residueField_natCard hp
  let a : ((ZMod 2)[X] ⧸ I) := (Ideal.Quotient.mk I X) ^ t
  have ha0 : a ≠ 0 := pow_ne_zero t (residueField_mk_X_ne_zero hp hpN)
  by_cases hp1 : p.natDegree = 1
  · have hcube_id : ∀ y : ((ZMod 2)[X] ⧸ I), y ^ 3 = y := fun y ↦ by
      by_cases hy0 : y = 0
      · subst hy0; simp
      · have h1 : 2 ^ p.natDegree - 1 = 1 := by rw [hp1]; decide
        have hpow := FiniteField.pow_card_sub_one_eq_one y hy0
        rw [hcard, h1, pow_one] at hpow
        calc
          y ^ 3 = y ^ 2 * y := by ring
          _ = 1 ^ 2 * y := by rw [hpow]
          _ = y := by ring
    exact ⟨a, hcube_id a, fun y hy ↦ (hcube_id y).symm.trans hy⟩
  · have hdeg3 : 3 ≤ p.natDegree := by
      have hpos : 0 < p.natDegree := Irreducible.natDegree_pos hp
      obtain ⟨k, hk⟩ := hodd
      omega
    have hge8 : 8 ≤ 2 ^ p.natDegree :=
      le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by omega) hdeg3)
    have hmod3 : 2 ^ p.natDegree % 3 = 2 := two_pow_mod_three_of_odd hodd
    have hm1 : 1 < 2 ^ p.natDegree - 1 := by omega
    let m : ℕ := 2 ^ p.natDegree - 1
    have _ : NeZero m := ⟨by dsimp only [m]; omega⟩
    have hcop : Nat.Coprime 3 m :=
      (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr (by dsimp only [m]; omega)
    let u : (ZMod m)ˣ := ZMod.unitOfCoprime 3 hcop
    let d : ℕ := (u⁻¹ : (ZMod m)ˣ).val.val
    have hd : (3 * d) % m = 1 := by
      have hcast : ((3 * d : ℕ) : ZMod m) = (1 : ZMod m) := by
        have hu : ((3 : ℕ) : ZMod m) = (u : ZMod m) := ZMod.coe_unitOfCoprime 3 hcop
        rw [Nat.cast_mul, hu, ZMod.natCast_zmod_val, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      have hval := congrArg ZMod.val hcast
      rw [ZMod.val_natCast, show (1 : ZMod m) = ((1 : ℕ) : ZMod m) from Nat.cast_one.symm,
        ZMod.val_natCast, Nat.mod_eq_of_lt hm1] at hval
      exact hval
    have hpow_one : ∀ y : ((ZMod 2)[X] ⧸ I), y ≠ 0 → y ^ (3 * d) = y := fun y hy0 ↦ by
      have hq : 3 * d = m * ((3 * d) / m) + 1 := by have := Nat.div_add_mod (3 * d) m; omega
      have hm_eq : m = Fintype.card ((ZMod 2)[X] ⧸ I) - 1 := by dsimp only [m]; omega
      rw [hq, pow_add, pow_mul, pow_one, hm_eq, FiniteField.pow_card_sub_one_eq_one y hy0,
        one_pow, one_mul]
    refine ⟨a ^ d, by dsimp only; rw [← pow_mul, mul_comm d 3, hpow_one a ha0], fun y hy ↦ ?_⟩
    have hy0 : y ≠ 0 := fun h ↦ ha0 (by dsimp only [a]; rw [← hy, h, zero_pow (by decide)])
    rw [← hpow_one y hy0, pow_mul y 3 d, hy]

/-- **Even-degree cube-root criterion (Section III-C)**: when `p ∣ X^N + 1` is irreducible of
even degree `r = p.natDegree`, `ℓ^3 = X^t` is solvable in `𝔽₂[X] / ⟨p⟩` if and only if
`(X^t)^((2^r - 1) / 3) = 1` modulo `p`. -/
theorem exists_cubeRoot_X_pow_iff_of_even_natDegree {N : ℕ} [NeZero N] {p : (ZMod 2)[X]}
    (hp : Irreducible p) (hpN : p ∣ polyModulus N) (heven : Even p.natDegree) (t : ℕ) :
    (∃ ℓ : (ZMod 2)[X] ⧸ Ideal.span ({p} : Set (ZMod 2)[X]),
      ℓ ^ 3 = (Ideal.Quotient.mk (Ideal.span ({p} : Set (ZMod 2)[X])) X) ^ t) ↔
      ((Ideal.Quotient.mk (Ideal.span ({p} : Set (ZMod 2)[X])) X) ^ t) ^
        ((2 ^ p.natDegree - 1) / 3) = 1 := by
  let I := Ideal.span ({p} : Set (ZMod 2)[X])
  have _ : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hp
  let _ : Field ((ZMod 2)[X] ⧸ I) := Ideal.Quotient.field I
  have _ : Finite ((ZMod 2)[X] ⧸ I) := residueField_finite hp
  have hcard : Nat.card ((ZMod 2)[X] ⧸ I) = 2 ^ p.natDegree := residueField_natCard hp
  have hdvd3 : 3 ∣ Nat.card ((ZMod 2)[X] ⧸ I) - 1 := by
    rw [hcard]; exact three_dvd_two_pow_sub_one_of_even heven
  have ha0 : (Ideal.Quotient.mk I X) ^ t ≠ 0 :=
    pow_ne_zero t (residueField_mk_X_ne_zero hp hpN)
  have heuler := TauCeti.FiniteField.exists_pow_eq_iff_pow_card_sub_one_div_eq_one hdvd3 ha0
  rwa [hcard] at heuler

/-- **Even-degree cube-root multiplicity (Section III-C)**: when `p ∣ X^N + 1` is irreducible of
even degree `r = p.natDegree` and `(X^t)^((2^r - 1) / 3) = 1` modulo `p`, there are
precisely three solutions `ℓ ∈ 𝔽₂[X] / ⟨p⟩` to `ℓ^3 = X^t`. -/
theorem ncard_cubeRoots_X_pow_of_even_natDegree {N : ℕ} [NeZero N] {p : (ZMod 2)[X]}
    (hp : Irreducible p) (hpN : p ∣ polyModulus N) (heven : Even p.natDegree) (t : ℕ)
    (hsat : ((Ideal.Quotient.mk (Ideal.span ({p} : Set (ZMod 2)[X])) X) ^ t) ^
      ((2 ^ p.natDegree - 1) / 3) = 1) :
    {ℓ : (ZMod 2)[X] ⧸ Ideal.span ({p} : Set (ZMod 2)[X]) |
      ℓ ^ 3 = (Ideal.Quotient.mk (Ideal.span ({p} : Set (ZMod 2)[X])) X) ^ t}.ncard = 3 := by
  classical
  let I := Ideal.span ({p} : Set (ZMod 2)[X])
  have _ : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hp
  let _ : Field ((ZMod 2)[X] ⧸ I) := Ideal.Quotient.field I
  have _ : Finite ((ZMod 2)[X] ⧸ I) := residueField_finite hp
  let a : ((ZMod 2)[X] ⧸ I) := (Ideal.Quotient.mk I X) ^ t
  have ha0 : a ≠ 0 := pow_ne_zero t (residueField_mk_X_ne_zero hp hpN)
  obtain ⟨ℓ₀, hℓ₀⟩ := (exists_cubeRoot_X_pow_iff_of_even_natDegree hp hpN heven t).mpr hsat
  have hℓ₀0 : ℓ₀ ≠ 0 := fun h ↦ ha0 (by dsimp only [a]; rw [← hℓ₀, h, zero_pow (by decide)])
  have hdvd3 : 3 ∣ Nat.card ((ZMod 2)[X] ⧸ I)ˣ := by
    rw [Nat.card_units, residueField_natCard hp]; exact three_dvd_two_pow_sub_one_of_even heven
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' (G := ((ZMod 2)[X] ⧸ I)ˣ) 3 hdvd3
  let ω : ((ZMod 2)[X] ⧸ I) := (u : ((ZMod 2)[X] ⧸ I))
  have hω3 : ω ^ 3 = 1 := congrArg Units.val (hu ▸ pow_orderOf_eq_one u)
  have hω_ne1 : ω ≠ 1 := fun h1 ↦ by
    have hu1 : u = 1 := Units.ext h1; rw [hu1, orderOf_one] at hu; omega
  have hω2_ne1 : ω ^ 2 ≠ 1 := fun h2 ↦ by
    have hdvd2 := orderOf_dvd_of_pow_eq_one (Units.ext h2 : u ^ 2 = 1); rw [hu] at hdvd2; omega
  have hω2_ne_ω : ω ^ 2 ≠ ω := fun h21 ↦
    hω_ne1 (mul_left_cancel₀ u.ne_zero (by rw [← sq, h21, mul_one]))
  let S : Set ((ZMod 2)[X] ⧸ I) := {ℓ₀, ℓ₀ * ω, ℓ₀ * ω ^ 2}
  have hS_card : S.ncard = 3 := by
    rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_singleton]
    · simp only [Set.mem_singleton_iff]
      exact fun h ↦ hω2_ne_ω (mul_left_cancel₀ hℓ₀0 h).symm
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      refine ⟨fun h ↦ hω_ne1 (mul_left_cancel₀ hℓ₀0 (h.symm.trans (mul_one ℓ₀).symm)),
        fun h ↦ hω2_ne1 (mul_left_cancel₀ hℓ₀0 (h.symm.trans (mul_one ℓ₀).symm))⟩
  have hS_sub : S ⊆ {ℓ : ((ZMod 2)[X] ⧸ I) | ℓ ^ 3 = a} := by
    intro ℓ hℓ; simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hℓ
    rcases hℓ with rfl | rfl | rfl
    · exact hℓ₀
    · rw [Set.mem_ofPred_eq, mul_pow, hℓ₀, hω3, mul_one]
    · rw [Set.mem_ofPred_eq, mul_pow, hℓ₀, ← pow_mul, mul_comm 2 3, pow_mul, hω3, one_pow, mul_one]
  have hset_le : {ℓ : ((ZMod 2)[X] ⧸ I) | ℓ ^ 3 = a}.ncard ≤ 3 := by
    let P3 : (((ZMod 2)[X] ⧸ I))[X] := X ^ 3 - C a
    have hP3_ne : P3 ≠ 0 := (monic_X_pow_sub_C a (by decide : 3 ≠ 0)).ne_zero
    have hsub_roots : {ℓ : ((ZMod 2)[X] ⧸ I) | ℓ ^ 3 = a} ⊆ (P3.roots.toFinset : Set _) := by
      intro ℓ hℓ
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP3_ne,
        Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C, hℓ, sub_self]
    calc
      {ℓ : ((ZMod 2)[X] ⧸ I) | ℓ ^ 3 = a}.ncard
          ≤ (P3.roots.toFinset : Set _).ncard := Set.ncard_le_ncard hsub_roots
      _ = P3.roots.toFinset.card := Set.ncard_coe_finset _
      _ ≤ P3.roots.card := Multiset.toFinset_card_le _
      _ ≤ P3.natDegree := Polynomial.card_roots' P3
      _ = 3 := Polynomial.natDegree_X_pow_sub_C a
  exact le_antisymm hset_le (calc 3 = S.ncard := hS_card.symm
    _ ≤ _ := Set.ncard_le_ncard hS_sub)

/-! ### 3. Section III-D: Chinese Remainder Theorem polynomial construction -/

/-- For odd `N`, `polyModulus N = X ^ N + 1` is squarefree over `ZMod 2`. -/
theorem squarefree_polyModulus_of_odd {N : ℕ} (hN : Odd N) :
    Squarefree (polyModulus N) := by
  rw [polyModulus_eq_X_pow_sub_one, ← C_1 (R := ZMod 2)]
  refine (Polynomial.separable_X_pow_sub_C (1 : ZMod 2) ?_ one_ne_zero).squarefree
  intro hcast
  exact (Nat.not_even_iff_odd.mpr hN)
    (even_iff_two_dvd.mpr ((ZMod.natCast_eq_zero_iff N 2).mp hcast))

private lemma associated_eq_self_zmod2 {u v : (ZMod 2)[X]} (h : Associated u v) : u = v := by
  obtain ⟨w, rfl⟩ := h
  have hdeg : (w : (ZMod 2)[X]).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit w.isUnit
  have hlc : (w : (ZMod 2)[X]).leadingCoeff = 1 :=
    (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) _ (Polynomial.leadingCoeff_ne_zero.mpr w.ne_zero)
  have heqC := Polynomial.eq_C_of_natDegree_eq_zero hdeg
  have hcoeff0 : (w : (ZMod 2)[X]).coeff 0 = 1 := by
    have hlc' := congrArg Polynomial.leadingCoeff heqC
    rw [hlc, Polynomial.leadingCoeff_C] at hlc'; exact hlc'.symm
  rw [heqC, hcoeff0, map_one, mul_one]

private lemma finset_prod_factors_of_squarefree {P : (ZMod 2)[X]} (hP0 : P ≠ 0)
    (hsq : Squarefree P) :
    ∏ p ∈ (UniqueFactorizationMonoid.factors P).toFinset, p = P := by
  classical
  let F := UniqueFactorizationMonoid.factors P
  have hassoc := UniqueFactorizationMonoid.factors_pow_count_prod hP0
  have hcount : ∀ p ∈ F.toFinset, F.count p = 1 := fun p hp ↦ by
    have hpos : 0 < F.count p := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hp)
    have hle : F.count p ≤ 1 := by
      by_contra hgt
      have hirr := UniqueFactorizationMonoid.irreducible_of_factor p (Multiset.mem_toFinset.mp hp)
      have hdvd_prod := Finset.dvd_prod_of_mem (fun q ↦ q ^ F.count q) hp
      have hp2 : p * p ∣ p ^ F.count p := by rw [← sq]; exact pow_dvd_pow p (by omega)
      exact (squarefree_iff_no_irreducibles hP0).mp hsq p hirr
        (dvd_trans (dvd_trans hp2 hdvd_prod) hassoc.dvd)
    omega
  rw [← Finset.prod_congr rfl fun p hp ↦ by rw [hcount p hp, pow_one]] at hassoc
  exact associated_eq_self_zmod2 hassoc

private lemma prime_dvd_finset_prod {p : (ZMod 2)[X]} (hp : Prime p) (T : Finset (ZMod 2)[X])
    (hdvd : p ∣ ∏ q ∈ T, q) : ∃ q ∈ T, p ∣ q := by
  classical
  induction T using Finset.induction_on with
  | empty => rw [Finset.prod_empty] at hdvd; exact absurd (isUnit_of_dvd_one hdvd) hp.not_isUnit
  | @insert a T ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hp.dvd_mul.mp hdvd with hpa | hpT
    · exact ⟨a, Finset.mem_insert_self a T, hpa⟩
    · obtain ⟨q, hqT, hpq⟩ := ih hpT; exact ⟨q, Finset.mem_insert_of_mem hqT, hpq⟩

private lemma dvd_of_dvd_finset_prod_irreducible (T : Finset (ZMod 2)[X])
    (hirr : ∀ p ∈ T, Irreducible p) {d m : (ZMod 2)[X]}
    (hd : d ∣ ∏ p ∈ T, p) (hm : ∀ p ∈ T, p ∣ d → p ∣ m) : d ∣ m := by
  classical
  induction T using Finset.induction_on generalizing d with
  | empty => rw [Finset.prod_empty] at hd; exact (isUnit_of_dvd_one hd).dvd
  | @insert p T hpT ih =>
    rw [Finset.prod_insert hpT] at hd
    have hp : Irreducible p := hirr p (Finset.mem_insert_self p T)
    have hprime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp
    have hirrT : ∀ q ∈ T, Irreducible q := fun q hq ↦ hirr q (Finset.mem_insert_of_mem hq)
    by_cases hpd : p ∣ d
    · obtain ⟨d', rfl⟩ := hpd
      have hd' : d' ∣ ∏ q ∈ T, q := (mul_dvd_mul_iff_left hp.ne_zero).mp hd
      have hd'm : d' ∣ m := ih hirrT hd' fun q hq hqd' ↦
        hm q (Finset.mem_insert_of_mem hq) (dvd_mul_of_dvd_right hqd' p)
      have hpm : p ∣ m := hm p (Finset.mem_insert_self p T) (dvd_mul_right p d')
      have hnot_pd' : ¬ (p ∣ d') := by
        intro hpd'
        obtain ⟨q, hqT, hpq⟩ := prime_dvd_finset_prod hprime T (dvd_trans hpd' hd')
        exact hpT ((associated_eq_self_zmod2 (hp.associated_of_dvd (hirrT q hqT) hpq)) ▸ hqT)
      exact ((Irreducible.coprime_iff_not_dvd hp).mpr hnot_pd').mul_dvd hpm hd'm
    · have hcop : IsCoprime p d := (Irreducible.coprime_iff_not_dvd hp).mpr hpd
      exact ih hirrT (hcop.symm.dvd_of_dvd_mul_left hd) fun q hq hqd ↦
        hm q (Finset.mem_insert_of_mem hq) hqd

/-- **Section III-D CRT existence theorem**: for odd `N`, any shift `t`, and factors `g, f` with
`g * f ∣ X^N + 1`, if for each irreducible factor `p` of `f` we are given residues
`(a_p, b_p, c_p)` not all divisible by `p` and satisfying the shift-`t` rank-one minor
conditions modulo `p`, then the Chinese Remainder Theorem produces `a, b, c ∈ 𝔽₂[X]` satisfying
the local residue conditions modulo `g` and `f` with exact entry gcd
`gcd(a, b, c, X^N + 1) = g` and exact minor gcd `gcd(Δ₁, Δ₂, Δ₃, X^N + 1) = g * f`. -/
theorem exists_poly_of_crt_residue_conditions {N : ℕ} [NeZero N] (hN : Odd N) (t : ℕ)
    {g f : (ZMod 2)[X]} (hgf : g * f ∣ polyModulus N)
    (res : ∀ p : (ZMod 2)[X], Irreducible p → p ∣ f →
      (ZMod 2)[X] × (ZMod 2)[X] × (ZMod 2)[X])
    (hres : ∀ p (hp : Irreducible p) (hpf : p ∣ f),
      ¬ (p ∣ (res p hp hpf).1 ∧ p ∣ (res p hp hpf).2.1 ∧ p ∣ (res p hp hpf).2.2) ∧
      p ∣ shiftMinor1 (res p hp hpf).1 (res p hp hpf).2.1 (res p hp hpf).2.2 ∧
      p ∣ shiftMinor2 t (res p hp hpf).1 (res p hp hpf).2.1 (res p hp hpf).2.2 ∧
      p ∣ shiftMinor3 t (res p hp hpf).1 (res p hp hpf).2.1 (res p hp hpf).2.2) :
    ∃ a b c : (ZMod 2)[X],
      g ∣ a ∧ g ∣ b ∧ g ∣ c ∧
      (∀ p (hp : Irreducible p) (hpf : p ∣ f),
        p ∣ a - (res p hp hpf).1 ∧
        p ∣ b - (res p hp hpf).2.1 ∧
        p ∣ c - (res p hp hpf).2.2) ∧
      EuclideanDomain.gcd a
        (EuclideanDomain.gcd b (EuclideanDomain.gcd c (polyModulus N))) = g ∧
      EuclideanDomain.gcd (shiftMinor1 a b c)
        (EuclideanDomain.gcd (shiftMinor2 t a b c)
          (EuclideanDomain.gcd (shiftMinor3 t a b c) (polyModulus N))) = g * f := by
  classical
  let P := polyModulus N
  have hP0 : P ≠ 0 := polyModulus_ne_zero N
  have hsq : Squarefree P := squarefree_polyModulus_of_odd hN
  let S := (UniqueFactorizationMonoid.factors P).toFinset
  have hS_prod : ∏ p ∈ S, p = P := finset_prod_factors_of_squarefree hP0 hsq
  have hS_irr : ∀ p ∈ S, Irreducible p := fun p hp ↦
    UniqueFactorizationMonoid.irreducible_of_factor p (Multiset.mem_toFinset.mp hp)
  let I : S → Ideal (ZMod 2)[X] := fun p ↦ Ideal.span ({(p : (ZMod 2)[X])} : Set (ZMod 2)[X])
  have hI_cop : Pairwise (Function.onFun IsCoprime I) := by
    intro p q hpq
    change IsCoprime (Ideal.span ({p.1} : Set (ZMod 2)[X])) (Ideal.span ({q.1} : Set (ZMod 2)[X]))
    rw [Ideal.isCoprime_span_singleton_iff, Irreducible.coprime_iff_not_dvd (hS_irr p.1 p.2)]
    intro hdvd
    exact hpq (Subtype.ext (associated_eq_self_zmod2
      ((hS_irr p.1 p.2).associated_of_dvd (hS_irr q.1 q.2) hdvd)))
  let target : S → (ZMod 2)[X] × (ZMod 2)[X] × (ZMod 2)[X] := fun p ↦
    if _ : p.1 ∣ g then (0, 0, 0)
    else if hpf : p.1 ∣ f then res p.1 (hS_irr p.1 p.2) hpf else (1, 0, 0)
  obtain ⟨a, ha⟩ := Ideal.exists_forall_sub_mem_ideal hI_cop (fun p : S ↦ (target p).1)
  obtain ⟨b, hb⟩ := Ideal.exists_forall_sub_mem_ideal hI_cop (fun p : S ↦ (target p).2.1)
  obtain ⟨c, hc⟩ := Ideal.exists_forall_sub_mem_ideal hI_cop (fun p : S ↦ (target p).2.2)
  have ha_dvd : ∀ p : S, p.1 ∣ a - (target p).1 := fun p ↦ Ideal.mem_span_singleton.mp (ha p)
  have hb_dvd : ∀ p : S, p.1 ∣ b - (target p).2.1 := fun p ↦ Ideal.mem_span_singleton.mp (hb p)
  have hc_dvd : ∀ p : S, p.1 ∣ c - (target p).2.2 := fun p ↦ Ideal.mem_span_singleton.mp (hc p)
  have hg_dvd_P : g ∣ P := dvd_of_mul_right_dvd hgf
  have hg_of_dvd : ∀ x : (ZMod 2)[X], (∀ p ∈ S, p ∣ g → p ∣ x) → g ∣ x := fun x hx ↦
    dvd_of_dvd_finset_prod_irreducible S hS_irr (hS_prod.symm ▸ hg_dvd_P) hx
  have hg_abc : g ∣ a ∧ g ∣ b ∧ g ∣ c := by
    refine ⟨hg_of_dvd a fun p hp hpg ↦ ?_, hg_of_dvd b fun p hp hpg ↦ ?_,
      hg_of_dvd c fun p hp hpg ↦ ?_⟩
    · have hsub := ha_dvd ⟨p, hp⟩
      simp only [target, hpg, ↓reduceDIte, sub_zero] at hsub; exact hsub
    · have hsub := hb_dvd ⟨p, hp⟩
      simp only [target, hpg, ↓reduceDIte, sub_zero] at hsub; exact hsub
    · have hsub := hc_dvd ⟨p, hp⟩
      simp only [target, hpg, ↓reduceDIte, sub_zero] at hsub; exact hsub
  have hf_sub : ∀ {p : (ZMod 2)[X]} (hp : p ∈ S) (hpf : p ∣ f),
      p ∣ a - (res p (hS_irr p hp) hpf).1 ∧
      p ∣ b - (res p (hS_irr p hp) hpf).2.1 ∧
      p ∣ c - (res p (hS_irr p hp) hpf).2.2 := by
    intro p hp hpf
    have hnotg : ¬ (p ∣ g) := fun hpg ↦ (squarefree_iff_no_irreducibles hP0).mp hsq p
      (hS_irr p hp) (dvd_trans (mul_dvd_mul hpg hpf) hgf)
    have h1 := ha_dvd ⟨p, hp⟩; have h2 := hb_dvd ⟨p, hp⟩; have h3 := hc_dvd ⟨p, hp⟩
    simp only [target, hnotg, hpf, ↓reduceDIte] at h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have hf_sub_all : ∀ p (hp : Irreducible p) (hpf : p ∣ f),
      p ∣ a - (res p hp hpf).1 ∧
      p ∣ b - (res p hp hpf).2.1 ∧
      p ∣ c - (res p hp hpf).2.2 := by
    intro p hp hpf
    have hpP : p ∣ ∏ q ∈ S, q := hS_prod.symm ▸ dvd_trans hpf (dvd_of_mul_left_dvd hgf)
    obtain ⟨q, hqS, hpq⟩ := prime_dvd_finset_prod
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp hp) S hpP
    have hpS : p ∈ S :=
      (associated_eq_self_zmod2 (hp.associated_of_dvd (hS_irr q hqS) hpq)) ▸ hqS
    exact hf_sub hpS hpf
  let D_abc := EuclideanDomain.gcd a (EuclideanDomain.gcd b (EuclideanDomain.gcd c P))
  have hg_dvd_D_abc : g ∣ D_abc :=
    EuclideanDomain.dvd_gcd hg_abc.1
      (EuclideanDomain.dvd_gcd hg_abc.2.1 (EuclideanDomain.dvd_gcd hg_abc.2.2 hg_dvd_P))
  have hD_abc_dvd_P : D_abc ∣ P := dvd_trans (EuclideanDomain.gcd_dvd_right _ _)
    (dvd_trans (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_right _ _))
  have hD_abc_dvd_g : D_abc ∣ g := by
    refine dvd_of_dvd_finset_prod_irreducible S hS_irr (hS_prod.symm ▸ hD_abc_dvd_P)
      fun p hp hpD ↦ ?_
    by_contra hnotg
    have hpa : p ∣ a := dvd_trans hpD (EuclideanDomain.gcd_dvd_left _ _)
    have hpb : p ∣ b := dvd_trans hpD
      (dvd_trans (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_left _ _))
    have hpc : p ∣ c := dvd_trans hpD (dvd_trans (EuclideanDomain.gcd_dvd_right _ _)
      (dvd_trans (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_left _ _)))
    by_cases hpf : p ∣ f
    · obtain ⟨ha_sub, hb_sub, hc_sub⟩ := hf_sub hp hpf
      have ha_res : p ∣ (res p (hS_irr p hp) hpf).1 := by
        rw [show (res p (hS_irr p hp) hpf).1 = a - (a - (res p (hS_irr p hp) hpf).1) by ring]
        exact dvd_sub hpa ha_sub
      have hb_res : p ∣ (res p (hS_irr p hp) hpf).2.1 := by
        rw [show (res p (hS_irr p hp) hpf).2.1 = b - (b - (res p (hS_irr p hp) hpf).2.1) by ring]
        exact dvd_sub hpb hb_sub
      have hc_res : p ∣ (res p (hS_irr p hp) hpf).2.2 := by
        rw [show (res p (hS_irr p hp) hpf).2.2 = c - (c - (res p (hS_irr p hp) hpf).2.2) by ring]
        exact dvd_sub hpc hc_sub
      exact (hres p (hS_irr p hp) hpf).1 ⟨ha_res, hb_res, hc_res⟩
    · have h1 := ha_dvd ⟨p, hp⟩
      simp only [target, hnotg, hpf, ↓reduceDIte] at h1
      have hp1 : p ∣ (1 : (ZMod 2)[X]) := by
        rw [show (1 : (ZMod 2)[X]) = a - (a - 1) by ring]
        exact dvd_sub hpa h1
      exact (hS_irr p hp).not_isUnit (isUnit_of_dvd_one hp1)
  have hgf_of_dvd : ∀ M : (ZMod 2)[X], (∀ p ∈ S, p ∣ g → p ∣ M) →
      (∀ p (hp : p ∈ S) (hpf : p ∣ f), p ∣ M) → g * f ∣ M := by
    intro M hMg hMf
    refine dvd_of_dvd_finset_prod_irreducible S hS_irr (hS_prod.symm ▸ hgf) fun p hp hpgf ↦ ?_
    rcases (UniqueFactorizationMonoid.irreducible_iff_prime.mp (hS_irr p hp)).dvd_mul.mp hpgf
      with hpg | hpf
    · exact hMg p hp hpg
    · exact hMf p hp hpf
  let D := EuclideanDomain.gcd (shiftMinor1 a b c)
    (EuclideanDomain.gcd (shiftMinor2 t a b c) (EuclideanDomain.gcd (shiftMinor3 t a b c) P))
  have hgf_dvd_D : g * f ∣ D := by
    refine EuclideanDomain.dvd_gcd (hgf_of_dvd _ (fun p _ hpg ↦ ?_) (fun p hp hpf ↦ ?_))
      (EuclideanDomain.dvd_gcd (hgf_of_dvd _ (fun p _ hpg ↦ ?_) (fun p hp hpf ↦ ?_))
        (EuclideanDomain.dvd_gcd (hgf_of_dvd _ (fun p _ hpg ↦ ?_) (fun p hp hpf ↦ ?_)) hgf))
    · rw [shiftMinor1_def]; exact dvd_add (dvd_pow (dvd_trans hpg hg_abc.2.1) two_ne_zero)
        (dvd_mul_of_dvd_left (dvd_trans hpg hg_abc.1) c)
    · obtain ⟨h1, h2, h3⟩ := hf_sub hp hpf
      rw [show shiftMinor1 a b c = (shiftMinor1 a b c - shiftMinor1 (res p (hS_irr p hp) hpf).1
        (res p (hS_irr p hp) hpf).2.1 (res p (hS_irr p hp) hpf).2.2) +
        shiftMinor1 (res p (hS_irr p hp) hpf).1 (res p (hS_irr p hp) hpf).2.1
          (res p (hS_irr p hp) hpf).2.2 by ring]
      exact dvd_add (shiftMinor1_sub_dvd h1 h2 h3) (hres p (hS_irr p hp) hpf).2.1
    · rw [shiftMinor2_def]; exact dvd_add (dvd_mul_of_dvd_left (dvd_trans hpg hg_abc.1) b)
        (dvd_mul_of_dvd_right (dvd_pow (dvd_trans hpg hg_abc.2.2) two_ne_zero) _)
    · obtain ⟨h1, h2, h3⟩ := hf_sub hp hpf
      rw [show shiftMinor2 t a b c =
          (shiftMinor2 t a b c - shiftMinor2 t (res p (hS_irr p hp) hpf).1
            (res p (hS_irr p hp) hpf).2.1 (res p (hS_irr p hp) hpf).2.2) +
          shiftMinor2 t (res p (hS_irr p hp) hpf).1 (res p (hS_irr p hp) hpf).2.1
            (res p (hS_irr p hp) hpf).2.2 by ring]
      exact dvd_add (shiftMinor2_sub_dvd t h1 h2 h3) (hres p (hS_irr p hp) hpf).2.2.1
    · rw [shiftMinor3_def]; exact dvd_add (dvd_pow (dvd_trans hpg hg_abc.1) two_ne_zero)
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_trans hpg hg_abc.2.1) _) _)
    · obtain ⟨h1, h2, h3⟩ := hf_sub hp hpf
      rw [show shiftMinor3 t a b c =
          (shiftMinor3 t a b c - shiftMinor3 t (res p (hS_irr p hp) hpf).1
            (res p (hS_irr p hp) hpf).2.1 (res p (hS_irr p hp) hpf).2.2) +
          shiftMinor3 t (res p (hS_irr p hp) hpf).1 (res p (hS_irr p hp) hpf).2.1
            (res p (hS_irr p hp) hpf).2.2 by ring]
      exact dvd_add (shiftMinor3_sub_dvd t h1 h2 h3) (hres p (hS_irr p hp) hpf).2.2.2
  have hD_dvd_P : D ∣ P := dvd_trans (EuclideanDomain.gcd_dvd_right _ _)
    (dvd_trans (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_right _ _))
  have hD_dvd_m3 : D ∣ shiftMinor3 t a b c := dvd_trans (EuclideanDomain.gcd_dvd_right _ _)
    (dvd_trans (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_left _ _))
  have hD_dvd_gf : D ∣ g * f := by
    refine dvd_of_dvd_finset_prod_irreducible S hS_irr (hS_prod.symm ▸ hD_dvd_P) fun p hp hpD ↦ ?_
    by_contra hnotgf
    have hnotg : ¬ (p ∣ g) := fun hpg ↦ hnotgf (dvd_mul_of_dvd_left hpg f)
    have hnotf : ¬ (p ∣ f) := fun hpf ↦ hnotgf (dvd_mul_of_dvd_right hpf g)
    have h1 := ha_dvd ⟨p, hp⟩; have h2 := hb_dvd ⟨p, hp⟩; have h3 := hc_dvd ⟨p, hp⟩
    simp only [target, hnotg, hnotf, ↓reduceDIte] at h1 h2 h3
    have hm_diff := shiftMinor3_sub_dvd t h1 h2 h3
    rw [show shiftMinor3 t 1 0 0 = 1 by rw [shiftMinor3_def]; ring] at hm_diff
    have hp1 : p ∣ (1 : (ZMod 2)[X]) := by
      rw [show (1 : (ZMod 2)[X]) = shiftMinor3 t a b c - (shiftMinor3 t a b c - 1) by ring]
      exact dvd_sub (dvd_trans hpD hD_dvd_m3) hm_diff
    exact (hS_irr p hp).not_isUnit (isUnit_of_dvd_one hp1)
  exact ⟨a, b, c, hg_abc.1, hg_abc.2.1, hg_abc.2.2, hf_sub_all,
    associated_eq_self_zmod2 (associated_of_dvd_dvd hD_abc_dvd_g hg_dvd_D_abc),
    associated_eq_self_zmod2 (associated_of_dvd_dvd hD_dvd_gf hgf_dvd_D)⟩

/-! ### 4. Section III-E: Multiplier invariance criterion (Proposition 7) -/

/-- Greatest common divisor `g₁ = gcd(Δ₁, Δ₂, Δ₃, X^N + 1)` of the canonical representatives of
`z = (Δ₁, Δ₂, Δ₃) ∈ (R_N)³` with `polyModulus N`. -/
@[expose] noncomputable def minorGcdModulus (N : ℕ) [NeZero N] (z : Fin 3 → PolyQuotRing N) :
    (ZMod 2)[X] :=
  EuclideanDomain.gcd (polyRep N (z 0))
    (EuclideanDomain.gcd (polyRep N (z 1))
      (EuclideanDomain.gcd (polyRep N (z 2)) (polyModulus N)))

/-- Defining equation for `minorGcdModulus`. -/
theorem minorGcdModulus_def (N : ℕ) [NeZero N] (z : Fin 3 → PolyQuotRing N) :
    minorGcdModulus N z =
      EuclideanDomain.gcd (polyRep N (z 0))
        (EuclideanDomain.gcd (polyRep N (z 1))
          (EuclideanDomain.gcd (polyRep N (z 2)) (polyModulus N))) := rfl

private lemma minorGcdModulus_dvd_polyModulus (N : ℕ) [NeZero N] (z : Fin 3 → PolyQuotRing N) :
    minorGcdModulus N z ∣ polyModulus N :=
  dvd_trans (EuclideanDomain.gcd_dvd_right _ _)
    (dvd_trans (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_right _ _))

private lemma minorGcdModulus_ne_zero (N : ℕ) [NeZero N] (z : Fin 3 → PolyQuotRing N) :
    minorGcdModulus N z ≠ 0 :=
  ne_zero_of_dvd_ne_zero (polyModulus_ne_zero N) (minorGcdModulus_dvd_polyModulus N z)

private lemma minorGcdModulus_dvd_polyRep (N : ℕ) [NeZero N] (z : Fin 3 → PolyQuotRing N)
    (j : Fin 3) : minorGcdModulus N z ∣ polyRep N (z j) := by
  fin_cases j
  · exact EuclideanDomain.gcd_dvd_left _ _
  · exact dvd_trans (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_left _ _)
  · exact dvd_trans (EuclideanDomain.gcd_dvd_right _ _)
      (dvd_trans (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_left _ _))

private noncomputable def polyRowMap (N : ℕ) [NeZero N] (z : Fin 3 → PolyQuotRing N) :
    PolyQuotRing N →ₗ[ZMod 2] (Fin 3 × Fin N → ZMod 2) where
  toFun r jc := polyQuotEquivCodeword N (r * z jc.1) jc.2
  map_add' r₁ r₂ := by ext ⟨j, c⟩; simp [add_mul]
  map_smul' s r := by ext ⟨j, c⟩; simp

private lemma vecMul_blockCirculant_oneRow (N : ℕ) [NeZero N] (z : Fin 3 → PolyQuotRing N)
    (v : Fin 1 × Fin N → ZMod 2) :
    v ᵥ* blockCirculant N (Matrix.of fun (_ : Fin 1) j ↦ z j) =
      polyRowMap N z ((polyQuotEquivCodeword N).symm (fun k ↦ v (0, k))) := by
  ext ⟨j, c⟩
  let w : Fin N → ZMod 2 := fun k ↦ v (0, k)
  let r : PolyQuotRing N := (polyQuotEquivCodeword N).symm w
  have hr : polyQuotEquivCodeword N r = w := (polyQuotEquivCodeword N).apply_symm_apply w
  have hrow0 : ∀ k : Fin N, polyCirculant N r 0 k = w k := fun k ↦ by
    have h0 := congrFun (polyCirculant_row_zero N r) k
    rw [Matrix.row_apply] at h0; exact h0.trans (congrFun hr k)
  rw [Matrix.vecMul, dotProduct, Fintype.sum_prod_type]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    blockCirculant_apply, Matrix.of_apply]
  change ∑ k : Fin N, w k * polyCirculant N (z j) k c = polyQuotEquivCodeword N (r * z j) c
  simp_rw [← hrow0]
  rw [← Matrix.mul_apply, ← polyCirculantHom_apply, ← polyCirculantHom_apply, ← map_mul,
    polyCirculantHom_apply]
  have h0c := congrFun (polyCirculant_row_zero N (r * z j)) c
  rw [Matrix.row_apply] at h0c; exact h0c

private lemma generatedBy_blockCirculant_oneRow (N : ℕ) [NeZero N]
    (z : Fin 3 → PolyQuotRing N) :
    (blockCirculant N (Matrix.of fun (_ : Fin 1) j ↦ z j)).generatedBy =
      LinearMap.range (polyRowMap N z) := by
  ext x; rw [Matrix.mem_generatedBy_iff, LinearMap.mem_range]
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨(polyQuotEquivCodeword N).symm (fun k ↦ v (0, k)),
      (vecMul_blockCirculant_oneRow N z v).symm⟩
  · rintro ⟨r, rfl⟩
    refine ⟨fun ⟨_, k⟩ ↦ polyQuotEquivCodeword N r k, ?_⟩
    rw [vecMul_blockCirculant_oneRow]; congr 1
    exact (polyQuotEquivCodeword N).symm_apply_apply r

private lemma mem_ker_polyRowMap_iff (N : ℕ) [NeZero N] (z : Fin 3 → PolyQuotRing N)
    (u : (ZMod 2)[X]) :
    polyQuotMk N u ∈ LinearMap.ker (polyRowMap N z) ↔
      (polyModulus N / minorGcdModulus N z) ∣ u := by
  rw [LinearMap.mem_ker]
  have hiff1 : polyRowMap N z (polyQuotMk N u) = 0 ↔
      ∀ j : Fin 3, polyQuotMk N u * z j = 0 := by
    constructor
    · intro h j; apply (polyQuotEquivCodeword N).injective; rw [map_zero]; ext c
      exact congrFun h (j, c)
    · intro h; ext ⟨j, c⟩
      change polyQuotEquivCodeword N (polyQuotMk N u * z j) c = 0
      rw [h j, map_zero, Pi.zero_apply]
  rw [hiff1]
  have hiff2 : (∀ j : Fin 3, polyQuotMk N u * z j = 0) ↔
      ∀ j : Fin 3, polyModulus N ∣ u * polyRep N (z j) := by
    refine forall_congr' fun j ↦ ?_
    conv_lhs => rw [← polyQuotMk_polyRep N (z j), ← map_mul, ← map_zero (polyQuotMk N),
      polyQuotMk_eq_iff, sub_zero]
  rw [hiff2]
  let g₁ := minorGcdModulus N z
  let Q := polyModulus N / g₁
  have hg₁0 : g₁ ≠ 0 := minorGcdModulus_ne_zero N z
  have hg₁Q : g₁ * Q = polyModulus N :=
    EuclideanDomain.mul_div_cancel' hg₁0 (minorGcdModulus_dvd_polyModulus N z)
  obtain ⟨w0, hw0⟩ := minorGcdModulus_dvd_polyRep N z 0
  obtain ⟨w1, hw1⟩ := minorGcdModulus_dvd_polyRep N z 1
  obtain ⟨w2, hw2⟩ := minorGcdModulus_dvd_polyRep N z 2
  change (∀ j : Fin 3, polyModulus N ∣ u * polyRep N (z j)) ↔ Q ∣ u
  constructor
  · intro hall
    have hQw : ∀ (j : Fin 3) (wj : (ZMod 2)[X]),
        polyRep N (z j) = g₁ * wj → Q ∣ u * wj := by
      intro j wj hwj; have hj := hall j
      rw [← hg₁Q, hwj, show u * (g₁ * wj) = g₁ * (u * wj) by ring] at hj
      exact (mul_dvd_mul_iff_left hg₁0).mp hj
    have hQw0 := hQw 0 w0 hw0; have hQw1 := hQw 1 w1 hw1; have hQw2 := hQw 2 w2 hw2
    let g2 := EuclideanDomain.gcd w2 Q
    let g1 := EuclideanDomain.gcd w1 g2
    let d := EuclideanDomain.gcd w0 g1
    have hg₁d : g₁ * d ∣ g₁ := by
      refine EuclideanDomain.dvd_gcd ?_ (EuclideanDomain.dvd_gcd ?_ (EuclideanDomain.dvd_gcd ?_ ?_))
      · rw [hw0]; exact mul_dvd_mul_left g₁ (EuclideanDomain.gcd_dvd_left _ _)
      · rw [hw1]; exact mul_dvd_mul_left g₁
          (dvd_trans (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_left _ _))
      · rw [hw2]; exact mul_dvd_mul_left g₁
          (dvd_trans (EuclideanDomain.gcd_dvd_right _ _)
            (dvd_trans (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_left _ _)))
      · rw [← hg₁Q]; exact mul_dvd_mul_left g₁
          (dvd_trans (EuclideanDomain.gcd_dvd_right _ _)
            (dvd_trans (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_right _ _)))
    have hd_unit : IsUnit d :=
      isUnit_of_dvd_one ((mul_dvd_mul_iff_left hg₁0).mp (by simpa using hg₁d : g₁ * d ∣ g₁ * 1))
    have hQ2 : Q ∣ u * g2 := by
      dsimp only [g2]; rw [EuclideanDomain.gcd_eq_gcd_ab w2 Q,
        show u * (w2 * EuclideanDomain.gcdA w2 Q + Q * EuclideanDomain.gcdB w2 Q) =
          (u * w2) * EuclideanDomain.gcdA w2 Q + Q * (u * EuclideanDomain.gcdB w2 Q) by ring]
      exact dvd_add (dvd_mul_of_dvd_left hQw2 _) (dvd_mul_right Q _)
    have hQ1 : Q ∣ u * g1 := by
      dsimp only [g1]; rw [EuclideanDomain.gcd_eq_gcd_ab w1 g2,
        show u * (w1 * EuclideanDomain.gcdA w1 g2 + g2 * EuclideanDomain.gcdB w1 g2) =
          (u * w1) * EuclideanDomain.gcdA w1 g2 + (u * g2) * EuclideanDomain.gcdB w1 g2 by ring]
      exact dvd_add (dvd_mul_of_dvd_left hQw1 _) (dvd_mul_of_dvd_left hQ2 _)
    have hQ0 : Q ∣ u * d := by
      dsimp only [d]; rw [EuclideanDomain.gcd_eq_gcd_ab w0 g1,
        show u * (w0 * EuclideanDomain.gcdA w0 g1 + g1 * EuclideanDomain.gcdB w0 g1) =
          (u * w0) * EuclideanDomain.gcdA w0 g1 + (u * g1) * EuclideanDomain.gcdB w0 g1 by ring]
      exact dvd_add (dvd_mul_of_dvd_left hQw0 _) (dvd_mul_of_dvd_left hQ1 _)
    exact hd_unit.dvd_mul_right.mp hQ0
  · intro hQu j
    obtain ⟨wj, hwj⟩ := minorGcdModulus_dvd_polyRep N z j
    rw [← hg₁Q, hwj, show u * (g₁ * wj) = g₁ * (u * wj) by ring]
    exact mul_dvd_mul_left g₁ (dvd_mul_of_dvd_left hQu wj)

/-- Multiplying `z = (Δ₁, Δ₂, Δ₃)` by `q` always yields a subcode of the row space of the
circulant expansion of `z`. -/
theorem blockCirculant_smul_generatedBy_le (N : ℕ) [NeZero N]
    (z : Fin 3 → PolyQuotRing N) (q : (ZMod 2)[X]) :
    (blockCirculant N (Matrix.of fun (_ : Fin 1) j ↦ polyQuotMk N q * z j)).generatedBy ≤
      (blockCirculant N (Matrix.of fun (_ : Fin 1) j ↦ z j)).generatedBy := by
  rw [generatedBy_blockCirculant_oneRow, generatedBy_blockCirculant_oneRow]
  rintro x ⟨r, rfl⟩
  refine ⟨r * polyQuotMk N q, ?_⟩
  ext ⟨j, c⟩; dsimp only [polyRowMap, LinearMap.coe_mk, AddHom.coe_mk]; rw [mul_assoc]

/-- **Proposition 7**: the row spaces of the circulant
expansions of `z = (Δ₁, Δ₂, Δ₃)` and `q • z` coincide if and only if
`IsCoprime q ((X^N + 1) / g₁)`, where `g₁ = gcd(Δ₁, Δ₂, Δ₃, X^N + 1)`. -/
theorem blockCirculant_smul_generatedBy_eq_iff (N : ℕ) [NeZero N]
    (z : Fin 3 → PolyQuotRing N) (q : (ZMod 2)[X]) :
    (blockCirculant N (Matrix.of fun (_ : Fin 1) j ↦ polyQuotMk N q * z j)).generatedBy =
      (blockCirculant N (Matrix.of fun (_ : Fin 1) j ↦ z j)).generatedBy ↔
    IsCoprime q (polyModulus N / minorGcdModulus N z) := by
  constructor
  · intro heq
    rw [generatedBy_blockCirculant_oneRow, generatedBy_blockCirculant_oneRow] at heq
    obtain ⟨r, hr⟩ : polyRowMap N z 1 ∈
        LinearMap.range (polyRowMap N (fun j ↦ polyQuotMk N q * z j)) := by
      rw [heq]; exact ⟨1, rfl⟩
    obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective r
    have hker : polyQuotMk N (1 - v * q) ∈ LinearMap.ker (polyRowMap N z) := by
      rw [LinearMap.mem_ker, map_sub, LinearMap.map_sub, sub_eq_zero]
      ext ⟨j, c⟩
      have hjc := congrFun hr (j, c)
      dsimp only [polyRowMap, LinearMap.coe_mk, AddHom.coe_mk] at hjc
      rw [← mul_assoc] at hjc; exact hjc.symm
    obtain ⟨w, hw⟩ := (mem_ker_polyRowMap_iff N z (1 - v * q)).mp hker
    refine ⟨v, w, ?_⟩
    rw [mul_comm w, ← hw]
    ring
  · rintro ⟨v, w, hvw⟩
    refine le_antisymm (blockCirculant_smul_generatedBy_le N z q) ?_
    rw [generatedBy_blockCirculant_oneRow, generatedBy_blockCirculant_oneRow]
    rintro x ⟨s, rfl⟩
    have hker : polyQuotMk N (1 - v * q) ∈ LinearMap.ker (polyRowMap N z) := by
      rw [mem_ker_polyRowMap_iff]
      exact ⟨w, by rw [← hvw]; ring⟩
    rw [LinearMap.mem_ker, map_sub, LinearMap.map_sub, sub_eq_zero] at hker
    refine ⟨s * polyQuotMk N v, ?_⟩
    ext ⟨j, c⟩
    have hj : polyQuotMk N v * polyQuotMk N q * z j = z j := by
      apply (polyQuotEquivCodeword N).injective; ext c'
      have hc' := (congrFun hker (j, c')).symm
      dsimp only [polyRowMap, LinearMap.coe_mk, AddHom.coe_mk] at hc'
      rwa [map_one, one_mul, map_mul (polyQuotMk N)] at hc'
    dsimp only [polyRowMap, LinearMap.coe_mk, AddHom.coe_mk]
    refine congrArg (fun u ↦ polyQuotEquivCodeword N u c) ?_
    calc
      s * polyQuotMk N v * (polyQuotMk N q * z j)
          = s * (polyQuotMk N v * polyQuotMk N q * z j) := by ring
      _ = s * z j := by rw [hj]

/-- Equivalent gcd form of Proposition 7: row-space equality holds iff
`EuclideanDomain.gcd q ((X^N + 1) / g₁) = 1`. -/
theorem blockCirculant_smul_generatedBy_eq_iff_gcd (N : ℕ) [NeZero N]
    (z : Fin 3 → PolyQuotRing N) (q : (ZMod 2)[X]) :
    (blockCirculant N (Matrix.of fun (_ : Fin 1) j ↦ polyQuotMk N q * z j)).generatedBy =
      (blockCirculant N (Matrix.of fun (_ : Fin 1) j ↦ z j)).generatedBy ↔
    EuclideanDomain.gcd q (polyModulus N / minorGcdModulus N z) = 1 := by
  rw [blockCirculant_smul_generatedBy_eq_iff]
  constructor
  · rintro ⟨a, b, hab⟩
    have hdvd : EuclideanDomain.gcd q (polyModulus N / minorGcdModulus N z) ∣ 1 := by
      rw [← hab]
      exact dvd_add (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_left _ _) a)
        (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_right _ _) b)
    exact associated_eq_self_zmod2 (associated_one_iff_isUnit.mpr (isUnit_of_dvd_one hdvd))
  · intro h1
    refine ⟨EuclideanDomain.gcdA q (polyModulus N / minorGcdModulus N z),
      EuclideanDomain.gcdB q (polyModulus N / minorGcdModulus N z), ?_⟩
    have hbez := EuclideanDomain.gcd_eq_gcd_ab q (polyModulus N / minorGcdModulus N z)
    rw [h1] at hbez; rw [mul_comm _ q, mul_comm _ (_ / _)]; exact hbez.symm

/-- Parity-check code form of Proposition 7: multiplying `z = (Δ₁, Δ₂, Δ₃)` by `q` preserves
`C_Z = ker H_Z` if and only if `IsCoprime q ((X^N + 1) / g₁)`. -/
theorem blockCirculant_smul_checkedBy_eq_iff (N : ℕ) [NeZero N]
    (z : Fin 3 → PolyQuotRing N) (q : (ZMod 2)[X]) :
    (blockCirculant N (Matrix.of fun (_ : Fin 1) j ↦ polyQuotMk N q * z j)).checkedBy =
      (blockCirculant N (Matrix.of fun (_ : Fin 1) j ↦ z j)).checkedBy ↔
    IsCoprime q (polyModulus N / minorGcdModulus N z) := by
  rw [Matrix.checkedBy_eq_iff_generatedBy_eq, blockCirculant_smul_generatedBy_eq_iff]

/-! ### 5. Section IV-C: Remainder collision and small-weight codewords -/

/-- Remainder `r(S) = (∑ i ∈ S, X^i) mod g` of an exponent set `S` modulo `g`. -/
@[expose] noncomputable def remSum (g : (ZMod 2)[X]) (S : Finset ℕ) : (ZMod 2)[X] :=
  (∑ i ∈ S, X ^ i) %ₘ g

/-- Defining equation for `remSum`. -/
theorem remSum_def (g : (ZMod 2)[X]) (S : Finset ℕ) :
    remSum g S = (∑ i ∈ S, X ^ i) %ₘ g := rfl

/-- **Section IV-C remainder collision**: if `remSum g S = remSum g T`
for monic `g`, then `g` divides `(∑ i ∈ S, X^i) + (∑ j ∈ T, X^j)`. -/
theorem dvd_sum_X_pow_add_of_remSum_eq {g : (ZMod 2)[X]} (hg : g.Monic) {S T : Finset ℕ}
    (hrem : remSum g S = remSum g T) :
    g ∣ (∑ i ∈ S, (X : (ZMod 2)[X]) ^ i) + (∑ j ∈ T, (X : (ZMod 2)[X]) ^ j) := by
  rw [← Polynomial.modByMonic_eq_zero_iff_dvd hg, ← CharTwo.sub_eq_add,
    Polynomial.sub_modByMonic]
  exact sub_eq_zero.mpr hrem

private lemma support_sum_X_pow_subset (S : Finset ℕ) :
    (∑ i ∈ S, (X : (ZMod 2)[X]) ^ i).support ⊆ S := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha]
    refine Finset.Subset.trans Polynomial.support_add (Finset.union_subset ?_ ?_)
    · rw [Polynomial.support_X_pow]
      exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self a S)
    · exact Finset.Subset.trans ih (Finset.subset_insert a S)

/-- The Hamming weight (number of nonzero coefficients) of `(∑ i ∈ S, X^i) + (∑ j ∈ T, X^j)` is
at most `S.card + T.card`. -/
theorem card_support_sum_X_pow_add_le (S T : Finset ℕ) :
    ((∑ i ∈ S, (X : (ZMod 2)[X]) ^ i) + (∑ j ∈ T, (X : (ZMod 2)[X]) ^ j)).support.card ≤
      S.card + T.card := by
  classical
  calc
    ((∑ i ∈ S, (X : (ZMod 2)[X]) ^ i) + (∑ j ∈ T, (X : (ZMod 2)[X]) ^ j)).support.card
        ≤ ((∑ i ∈ S, (X : (ZMod 2)[X]) ^ i).support ∪
            (∑ j ∈ T, (X : (ZMod 2)[X]) ^ j).support).card :=
          Finset.card_le_card Polynomial.support_add
    _ ≤ (∑ i ∈ S, (X : (ZMod 2)[X]) ^ i).support.card +
          (∑ j ∈ T, (X : (ZMod 2)[X]) ^ j).support.card := Finset.card_union_le _ _
    _ ≤ S.card + T.card := Nat.add_le_add
          (Finset.card_le_card (support_sum_X_pow_subset S))
          (Finset.card_le_card (support_sum_X_pow_subset T))

/-- Colliding exponent sets of sizes `3` and `3` yield a polynomial of weight at most `6`. -/
theorem card_support_sum_X_pow_add_le_six_of_card_three {S T : Finset ℕ}
    (hS : S.card = 3) (hT : T.card = 3) :
    ((∑ i ∈ S, (X : (ZMod 2)[X]) ^ i) + (∑ j ∈ T, (X : (ZMod 2)[X]) ^ j)).support.card ≤ 6 := by
  have h := card_support_sum_X_pow_add_le S T; omega

/-- Colliding exponent sets of sizes `2` and `3` yield a polynomial of weight at most `5`. -/
theorem card_support_sum_X_pow_add_le_five_of_card_two_three {S T : Finset ℕ}
    (hS : S.card = 2) (hT : T.card = 3) :
    ((∑ i ∈ S, (X : (ZMod 2)[X]) ^ i) + (∑ j ∈ T, (X : (ZMod 2)[X]) ^ j)).support.card ≤ 5 := by
  have h := card_support_sum_X_pow_add_le S T; omega

/-- When `remSum g S = remSum g T` for monic `g` and `S, T ⊆ range N`, the colliding sum defines
a codeword in `TauCeti.cyclicCodeOfGenPoly N g` of Hamming weight at most `S.card + T.card`. -/
theorem polyToCodeword_sum_X_pow_add_mem_cyclicCodeOfGenPoly {N : ℕ}
    {g : (ZMod 2)[X]} (hg : g.Monic) {S T : Finset ℕ}
    (hSN : ∀ i ∈ S, i < N) (hTN : ∀ j ∈ T, j < N) (hrem : remSum g S = remSum g T) :
    let f : (ZMod 2)[X] := (∑ i ∈ S, X ^ i) + (∑ j ∈ T, X ^ j)
    TauCeti.polyToCodeword N f ∈ TauCeti.cyclicCodeOfGenPoly N g ∧
      hammingNorm (TauCeti.polyToCodeword N f) ≤ S.card + T.card := by
  let f : (ZMod 2)[X] := (∑ i ∈ S, X ^ i) + (∑ j ∈ T, X ^ j)
  have hf_supp : f.support ⊆ S ∪ T :=
    Finset.Subset.trans Polynomial.support_add
      (Finset.union_subset_union (support_sum_X_pow_subset S) (support_sum_X_pow_subset T))
  have hf_deg : f.degree < (N : WithBot ℕ) := by
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro m hm; by_contra hm0
    rcases Finset.mem_union.mp (hf_supp (Polynomial.mem_support_iff.mpr hm0)) with hmS | hmT
    · exact Nat.not_lt.mpr hm (hSN m hmS)
    · exact Nat.not_lt.mpr hm (hTN m hmT)
  refine ⟨TauCeti.polyToCodeword_mem_cyclicCodeOfGenPoly_of_degree_lt hf_deg
    (dvd_sum_X_pow_add_of_remSum_eq hg hrem), ?_⟩
  have hnorm_le : hammingNorm (TauCeti.polyToCodeword N f) ≤ f.support.card := by
    rw [hammingNorm]
    refine Finset.card_le_card_of_injOn (fun i : Fin N ↦ (i : ℕ))
      (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hi
    exact Polynomial.mem_support_iff.mpr hi
  exact le_trans hnorm_le (card_support_sum_X_pow_add_le S T)

end Papers.arxiv_2610_19459
