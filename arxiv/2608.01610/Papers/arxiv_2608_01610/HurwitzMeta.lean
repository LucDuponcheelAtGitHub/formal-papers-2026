module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Fried, "Conjugation invariants
   determine the metacommutation permutation only up to relabelling", arXiv:2608.01610 (v2),
   https://arxiv.org/abs/2608.01610v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.QuadraticForm.FourSquares.HurwitzShell
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Irreducible.Defs
public import Mathlib.Algebra.Quaternion
public import Mathlib.RingTheory.Ideal.Quotient.Operations

import Mathlib.Tactic.FieldSimp

/-!
# Hurwitz Quaternions Modulo `p`, Left-Associate Classes, and Metacommutation

This module sets up the arithmetic of the Hurwitz maximal quaternion order `HurwitzQuaternion`
needed for Conway–Smith metacommutation on norm-`p` prime classes (`arXiv:2608.01610v2`,
Sections 1–2), reusing `HurwitzQuaternion.CoordDvd` and
`HurwitzQuaternion.card_normShell_of_odd_prime` from
`PaperLib.NumberTheory.QuadraticForm.FourSquares.HurwitzShell` under standard Lean axioms.

## Main declarations

* `qI`, `qJ`, `qK`, `qRho`, `unitI`, `unitJ`, `unitK`, `unitRho`: standard basis units of
  `HurwitzQuaternion` and their conjugation relations.
* `tr`, `unitsEquivNormShellOne`, `card_hurwitzUnits`, `irreducible_of_normSq_prime`: reduced
  trace, the `24`-element unit group, and irreducibility of norm-prime elements.
* `ModPEq`, `HurwitzMod`, `modPHom`, `modPQuotientEquiv`, `modPQuotientAlgEquiv`: congruence
  modulo `p * HurwitzQuaternion`, the `ZMod p`-algebra structure on
  `HurwitzQuaternion ⧸ Ideal.span {p}`, and `HurwitzMod p ≃ₐ[ZMod p] ℍ[ZMod p]`.
* `card_normShell_of_odd_prime`, `LeftAssoc`, `HurwitzPrime`, `LeftAssocClass`,
  `card_leftAssocClass`, `exists_metacommutation`, `piQPerm`, `rhoPerm`, `piQPerm_conj_unit`:
  prime norm-shell cardinality, the `p + 1` left-associate classes, Conway–Smith metacommutation,
  and unit-conjugation equivariance.

## Source correspondence

* `metacommutation_note.tex` (`arXiv:2608.01610v2`):
  * Section 1: Hurwitz order, units, trace, prime classes `LeftAssocClass`, metacommutation
    `exists_metacommutation`, permutations `piQPerm` and `rhoPerm`.
  * Section 2: quotient algebra `HurwitzMod p ≃ₐ[ZMod p] ℍ[ZMod p]`,
    equivariance identity `\eqref{eq:equiv}` (`piQPerm_conj_unit`).

## Formalization Notes

None.
-/

public section

open scoped Quaternion
open HurwitzQuaternion

namespace Papers.arxiv_2608_01610

/-! ### Part 1: Hurwitz Units, Reduced Trace, and Irreducibility -/

/-- The quaternion unit `i` in `HurwitzQuaternion`. -/
@[expose] def qI : HurwitzQuaternion := ⟨0, 1, 0, 0⟩
/-- The quaternion unit `j` in `HurwitzQuaternion`. -/
@[expose] def qJ : HurwitzQuaternion := ⟨0, 0, 1, 0⟩
/-- The quaternion unit `k = -1 - i - j + 2 ρ` in `HurwitzQuaternion`. -/
@[expose] def qK : HurwitzQuaternion := ⟨-1, -1, -1, 2⟩
/-- The Hurwitz generator `ρ = (1 + i + j + k) / 2` in `HurwitzQuaternion`. -/
@[expose] def qRho : HurwitzQuaternion := ⟨0, 0, 0, 1⟩
/-- The quaternion unit `i` viewed in `HurwitzQuaternionˣ`. -/
@[expose] def unitI : HurwitzQuaternionˣ :=
  ⟨qI, -qI, by ext <;> simp [qI], by ext <;> simp [qI]⟩
/-- The quaternion unit `j` viewed in `HurwitzQuaternionˣ`. -/
@[expose] def unitJ : HurwitzQuaternionˣ :=
  ⟨qJ, -qJ, by ext <;> simp [qJ], by ext <;> simp [qJ]⟩
/-- The quaternion unit `k` viewed in `HurwitzQuaternionˣ`. -/
@[expose] def unitK : HurwitzQuaternionˣ :=
  ⟨qK, -qK, by ext <;> simp [qK], by ext <;> simp [qK]⟩
/-- The Hurwitz unit `ρ = (1 + i + j + k) / 2` viewed in `HurwitzQuaternionˣ`. -/
@[expose] def unitRho : HurwitzQuaternionˣ :=
  ⟨qRho, star qRho, by ext <;> simp [qRho], by ext <;> simp [qRho]⟩

/-- Coercion of `unitI` to `HurwitzQuaternion` is `qI`. -/
@[simp] theorem coe_unitI : (unitI : HurwitzQuaternion) = qI := rfl
/-- Coercion of `unitI⁻¹` to `HurwitzQuaternion` is `-qI`. -/
@[simp] theorem coe_inv_unitI : (↑unitI⁻¹ : HurwitzQuaternion) = -qI := rfl
/-- Coercion of `unitJ` to `HurwitzQuaternion` is `qJ`. -/
@[simp] theorem coe_unitJ : (unitJ : HurwitzQuaternion) = qJ := rfl
/-- Coercion of `unitJ⁻¹` to `HurwitzQuaternion` is `-qJ`. -/
@[simp] theorem coe_inv_unitJ : (↑unitJ⁻¹ : HurwitzQuaternion) = -qJ := rfl
/-- Coercion of `unitK` to `HurwitzQuaternion` is `qK`. -/
@[simp] theorem coe_unitK : (unitK : HurwitzQuaternion) = qK := rfl
/-- Coercion of `unitK⁻¹` to `HurwitzQuaternion` is `-qK`. -/
@[simp] theorem coe_inv_unitK : (↑unitK⁻¹ : HurwitzQuaternion) = -qK := rfl
/-- Coercion of `unitRho` to `HurwitzQuaternion` is `qRho`. -/
@[simp] theorem coe_unitRho : (unitRho : HurwitzQuaternion) = qRho := rfl
/-- Coercion of `unitRho⁻¹` to `HurwitzQuaternion` is `star qRho`. -/
@[simp] theorem coe_inv_unitRho : (↑unitRho⁻¹ : HurwitzQuaternion) = star qRho := rfl
/-- `qI ^ 2 = -1`. -/
@[simp] theorem qI_sq : qI ^ 2 = -1 := by ext <;> simp [qI, sq]
/-- `qJ ^ 2 = -1`. -/
@[simp] theorem qJ_sq : qJ ^ 2 = -1 := by ext <;> simp [qJ, sq]
/-- `qK ^ 2 = -1`. -/
@[simp] theorem qK_sq : qK ^ 2 = -1 := by ext <;> simp [qK, sq]
/-- `qI * qJ = qK`. -/
@[simp] theorem qI_mul_qJ : qI * qJ = qK := by ext <;> simp [qI, qJ, qK]
/-- `qJ * qI = -qK`. -/
@[simp] theorem qJ_mul_qI : qJ * qI = -qK := by ext <;> simp [qI, qJ, qK]
/-- `qRho ^ 2 = qRho - 1`. -/
theorem qRho_sq : qRho ^ 2 = qRho - 1 := by ext <;> simp [qRho, sq]
/-- Conjugating `qI` by `unitRho` gives `qJ`. -/
theorem unitRho_conj_qI : (unitRho : HurwitzQuaternion) * qI * ↑unitRho⁻¹ = qJ := by
  ext <;> simp [qI, qJ, qRho]
/-- Conjugating `qJ` by `unitRho` gives `qK`. -/
theorem unitRho_conj_qJ : (unitRho : HurwitzQuaternion) * qJ * ↑unitRho⁻¹ = qK := by
  ext <;> simp [qJ, qK, qRho]
/-- Conjugating `qK` by `unitRho` gives `qI`. -/
theorem unitRho_conj_qK : (unitRho : HurwitzQuaternion) * qK * ↑unitRho⁻¹ = qI := by
  ext <;> simp [qI, qK, qRho]
/-- Conjugating `qI` by `unitJ` gives `-qI`. -/
theorem unitJ_conj_qI : (unitJ : HurwitzQuaternion) * qI * ↑unitJ⁻¹ = -qI := by
  ext <;> simp [qI, qJ]

/-- Integer reduced trace `2 * x.a + x.d` on `HurwitzQuaternion` (equal to `x + star x`). -/
@[expose] def tr (x : HurwitzQuaternion) : ℤ := 2 * x.a + x.d
/-- Defining formula for `tr`. -/
theorem tr_def (x : HurwitzQuaternion) : tr x = 2 * x.a + x.d := rfl
/-- Reduced trace of `0`. -/
@[simp] theorem tr_zero : tr 0 = 0 := rfl
/-- Reduced trace of `1`. -/
@[simp] theorem tr_one : tr 1 = 2 := rfl
/-- Reduced trace is additive. -/
@[simp] theorem tr_add (x y : HurwitzQuaternion) : tr (x + y) = tr x + tr y := by
  simp only [tr_def, a_add, d_add]; ring
/-- Reduced trace commutes with negation. -/
@[simp] theorem tr_neg (x : HurwitzQuaternion) : tr (-x) = -tr x := by
  simp only [tr_def, a_neg, d_neg]; ring
/-- Reduced trace commutes with subtraction. -/
@[simp] theorem tr_sub (x y : HurwitzQuaternion) : tr (x - y) = tr x - tr y := by
  simp only [tr_def, a_sub, d_sub]; ring
/-- Reduced trace is invariant under quaternion conjugation. -/
@[simp] theorem tr_star (x : HurwitzQuaternion) : tr (star x) = tr x := by
  simp only [tr_def, a_star, d_star]; ring
/-- Reduced trace of an integer cast `n` is `2 * n`. -/
@[simp] theorem tr_intCast (n : ℤ) : tr (n : HurwitzQuaternion) = 2 * n := by
  simp only [tr_def, a_intCast, d_intCast, add_zero]
/-- Identity `x + star x = (tr x : HurwitzQuaternion)`. -/
theorem add_star_self (x : HurwitzQuaternion) : x + star x = (tr x : HurwitzQuaternion) := by
  ext <;> simp only [a_add, b_add, c_add, d_add, a_star, b_star, c_star, d_star,
    a_intCast, b_intCast, c_intCast, d_intCast, tr_def] <;> ring
/-- Cyclic symmetry `tr (x * y) = tr (y * x)` of the reduced trace. -/
theorem tr_mul_comm (x y : HurwitzQuaternion) : tr (x * y) = tr (y * x) := by
  simp only [tr_def, a_mul, d_mul]; ring
/-- Reduced trace is invariant under unit conjugation. -/
@[simp] theorem tr_conj_unit (u : HurwitzQuaternionˣ) (x : HurwitzQuaternion) :
    tr ((u : HurwitzQuaternion) * x * ↑u⁻¹) = tr x := by
  rw [tr_mul_comm, ← mul_assoc, Units.inv_mul, one_mul]
/-- Reduced norm is invariant under unit conjugation. -/
theorem normSq_conj_unit (u : HurwitzQuaternionˣ) (x : HurwitzQuaternion) :
    ((u : HurwitzQuaternion) * x * ↑u⁻¹).normSq = x.normSq := by
  have hu := (HurwitzQuaternion.isUnit_iff_normSq_eq_one _).mp u.isUnit
  have huinv := (HurwitzQuaternion.isUnit_iff_normSq_eq_one _).mp u⁻¹.isUnit
  rw [normSq_mul, normSq_mul, hu, huinv, one_mul, mul_one]

/-- Equivalence between `HurwitzQuaternionˣ` and `HurwitzQuaternion.normShell 1`. -/
@[expose] def unitsEquivNormShellOne :
    HurwitzQuaternionˣ ≃ {u : HurwitzQuaternion // u ∈ HurwitzQuaternion.normShell 1} where
  toFun u :=
    ⟨u, mem_normShell_iff.mpr ((isUnit_iff_normSq_eq_one (u : HurwitzQuaternion)).mp u.isUnit)⟩
  invFun u := ⟨u.1, star u.1,
    by simp [mul_star_self, mem_normShell_iff.mp u.2],
    by simp [star_mul_self, mem_normShell_iff.mp u.2]⟩
  left_inv _ := Units.ext rfl
  right_inv _ := Subtype.ext rfl

/-- Scoped computable `Fintype` instance on `HurwitzQuaternionˣ`. -/
scoped instance instFintypeHurwitzUnits : Fintype HurwitzQuaternionˣ :=
  Fintype.ofEquiv _ unitsEquivNormShellOne.symm

/-- The Hurwitz unit group `HurwitzQuaternionˣ` has cardinality `24`. -/
theorem card_hurwitzUnits : Fintype.card HurwitzQuaternionˣ = 24 := by
  rw [Fintype.card_congr unitsEquivNormShellOne, Fintype.card_coe, card_normShell_one]

/-- Every Hurwitz quaternion of prime reduced norm `p` is irreducible in `HurwitzQuaternion`. -/
theorem irreducible_of_normSq_prime {p : ℕ} (hp : p.Prime) {P : HurwitzQuaternion}
    (hP : P.normSq = (p : ℤ)) : Irreducible P := by
  refine ⟨fun hu ↦ ?_, fun {a b} hab ↦ ?_⟩
  · have h1 := (isUnit_iff_normSq_eq_one P).mp hu
    rw [hP] at h1
    exact hp.ne_one (Int.ofNat.inj h1)
  · have hn : a.normSq * b.normSq = (p : ℤ) := by
      have := congrArg normSq hab
      rw [hP, normSq_mul] at this
      exact this.symm
    have ha_nn := normSq_nonneg a
    have hb_nn := normSq_nonneg b
    have hnat : a.normSq.toNat * b.normSq.toNat = p := by
      zify
      rw [Int.toNat_of_nonneg ha_nn, Int.toNat_of_nonneg hb_nn, hn]
    rcases hp.eq_one_or_self_of_dvd a.normSq.toNat ⟨b.normSq.toNat, hnat.symm⟩ with ha1 | hap
    · left
      rw [isUnit_iff_normSq_eq_one]
      have := Int.toNat_of_nonneg ha_nn
      omega
    · right
      rw [isUnit_iff_normSq_eq_one]
      have hb1 : b.normSq.toNat = 1 := by
        rw [hap] at hnat
        exact Nat.mul_left_cancel hp.pos (by simpa using hnat)
      have := Int.toNat_of_nonneg hb_nn
      omega

/-! ### Part 2: Congruence Modulo `p` and Quotient Algebra `HurwitzMod p` -/

private lemma intCast_mul_comm (m : ℤ) (x : HurwitzQuaternion) :
    (m : HurwitzQuaternion) * x = x * (m : HurwitzQuaternion) := by ext <;> simp [mul_comm]
private lemma intCast_ne_zero {m : ℤ} (hm : m ≠ 0) : (m : HurwitzQuaternion) ≠ 0 :=
  fun h ↦ hm (by simpa using congrArg HurwitzQuaternion.a h)
private lemma mul_left_cancel_hurwitz {a x y : HurwitzQuaternion} (ha : a ≠ 0)
    (h : a * x = a * y) : x = y := by
  apply toRatQuaternion_injective
  have ha' : toRatQuaternion a ≠ 0 := fun h0 ↦ ha (toRatQuaternion_injective (by simpa using h0))
  exact mul_left_cancel₀ ha' (by rw [← map_mul, ← map_mul, h])
private lemma mul_right_cancel_hurwitz {a x y : HurwitzQuaternion} (ha : a ≠ 0)
    (h : x * a = y * a) : x = y := by
  apply toRatQuaternion_injective
  have ha' : toRatQuaternion a ≠ 0 := fun h0 ↦ ha (toRatQuaternion_injective (by simpa using h0))
  exact mul_right_cancel₀ ha' (by rw [← map_mul, ← map_mul, h])

/-- Congruence `x ≡ y (mod p H)` on `HurwitzQuaternion`. -/
@[expose] def ModPEq (p : ℕ) (x y : HurwitzQuaternion) : Prop := CoordDvd (p : ℤ) (x - y)
/-- Defining equivalence for `ModPEq`. -/
theorem modPEq_def (p : ℕ) (x y : HurwitzQuaternion) :
    ModPEq p x y ↔ CoordDvd (p : ℤ) (x - y) := Iff.rfl
/-- `ModPEq p x y` holds iff `x - y = (p : HurwitzQuaternion) * q` for some `q`. -/
theorem modPEq_iff_exists_sub_eq_mul {p : ℕ} {x y : HurwitzQuaternion} :
    ModPEq p x y ↔ ∃ q : HurwitzQuaternion, x - y = ((p : ℤ) : HurwitzQuaternion) * q :=
  coordDvd_iff_exists_mul
/-- Reflexivity of `ModPEq p`. -/
theorem modPEq_refl (p : ℕ) (x : HurwitzQuaternion) : ModPEq p x x := by
  rw [modPEq_def, sub_self, coordDvd_iff]
  exact ⟨dvd_zero _, dvd_zero _, dvd_zero _, dvd_zero _⟩
/-- Symmetry of `ModPEq p`. -/
theorem modPEq_symm {p : ℕ} {x y : HurwitzQuaternion} (h : ModPEq p x y) : ModPEq p y x := by
  rw [modPEq_def, ← neg_sub, coordDvd_iff]
  rw [modPEq_def, coordDvd_iff] at h
  simp only [a_neg, b_neg, c_neg, d_neg]
  exact ⟨h.1.neg_right, h.2.1.neg_right, h.2.2.1.neg_right, h.2.2.2.neg_right⟩
/-- Transitivity of `ModPEq p`. -/
theorem modPEq_trans {p : ℕ} {x y z : HurwitzQuaternion}
    (h1 : ModPEq p x y) (h2 : ModPEq p y z) : ModPEq p x z := by
  rw [modPEq_def, show x - z = (x - y) + (y - z) by abel]
  exact CoordDvd.add h1 h2
/-- `ModPEq p x y` holds iff `x - y ∈ Ideal.span {(p : HurwitzQuaternion)}`. -/
theorem modPEq_iff_sub_mem_idealSpan {p : ℕ} {x y : HurwitzQuaternion} :
    ModPEq p x y ↔ x - y ∈ Ideal.span {((p : ℤ) : HurwitzQuaternion)} := by
  rw [modPEq_iff_exists_sub_eq_mul, Submodule.mem_span_singleton]
  exact ⟨fun ⟨q, hq⟩ ↦ ⟨q, by rw [smul_eq_mul, ← intCast_mul_comm, ← hq]⟩,
    fun ⟨q, hq⟩ ↦ ⟨q, by rw [← hq, smul_eq_mul, intCast_mul_comm]⟩⟩

/-- Scoped two-sided ideal instance for principal integer ideals in `HurwitzQuaternion`. -/
scoped instance instIsTwoSidedIdealSpanIntCast (m : ℤ) :
    (Ideal.span {((m : ℤ) : HurwitzQuaternion)}).IsTwoSided := by
  refine ⟨fun b ha ↦ ?_⟩
  rw [Submodule.mem_span_singleton] at ha ⊢
  obtain ⟨r, rfl⟩ := ha
  exact ⟨r * b, by rw [smul_eq_mul, smul_eq_mul, mul_assoc, ← intCast_mul_comm, ← mul_assoc]⟩

/-- Quotient ring `HurwitzQuaternion / p * HurwitzQuaternion`. -/
abbrev HurwitzMod (p : ℕ) : Type :=
  HurwitzQuaternion ⧸ Ideal.span {((p : ℤ) : HurwitzQuaternion)}

/-- Scoped characteristic `p` instance on `HurwitzMod p`. -/
scoped instance instCharPHurwitzMod (p : ℕ) : CharP (HurwitzMod p) p := by
  refine ⟨fun n ↦ ?_⟩
  change (Ideal.Quotient.mk (Ideal.span {((p : ℤ) : HurwitzQuaternion)})
    ((n : ℕ) : HurwitzQuaternion) = 0) ↔ p ∣ n
  rw [Ideal.Quotient.eq_zero_iff_mem, show ((n : ℕ) : HurwitzQuaternion) =
    (((n : ℤ) : HurwitzQuaternion) - 0) by simp, ← modPEq_iff_sub_mem_idealSpan,
    modPEq_def, sub_zero, coordDvd_iff]
  simp only [a_intCast, b_intCast, c_intCast, d_intCast, dvd_zero, and_true]
  exact Int.natCast_dvd_natCast

/-- Scoped `ZMod p`-algebra instance on `HurwitzMod p`. -/
scoped instance instAlgebraZModHurwitzMod (p : ℕ) : Algebra (ZMod p) (HurwitzMod p) :=
  ZMod.algebra (HurwitzMod p) p

/-- Equality in `HurwitzMod p` holds iff the representatives satisfy `ModPEq p`. -/
theorem hurwitzMod_mk_eq_mk_iff (p : ℕ) (x y : HurwitzQuaternion) :
    (Ideal.Quotient.mk _ x : HurwitzMod p) = Ideal.Quotient.mk _ y ↔ ModPEq p x y := by
  rw [Ideal.Quotient.eq, modPEq_iff_sub_mem_idealSpan]

/-- In `ZMod p` for an odd prime `p`, `2 ≠ 0`. -/
theorem zmod_two_ne_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h; have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
  exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left (Fact.out : p.Prime).ne_one)

/-- Canonical reduction ring homomorphism `HurwitzQuaternion →+* ℍ[ZMod p]` for an odd prime `p`. -/
@[expose] def modPHom {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    HurwitzQuaternion →+* ℍ[ZMod p] where
  toFun x :=
    ⟨(x.a : ZMod p) + (x.d : ZMod p) / 2, (x.b : ZMod p) + (x.d : ZMod p) / 2,
     (x.c : ZMod p) + (x.d : ZMod p) / 2, (x.d : ZMod p) / 2⟩
  map_one' := by ext <;> simp
  map_mul' x y := by have h2 := zmod_two_ne_zero hp2; ext <;> simp <;> field_simp <;> ring
  map_zero' := by ext <;> simp
  map_add' x y := by have h2 := zmod_two_ne_zero hp2; ext <;> simp <;> field_simp <;> ring

/-- Coordinate formula for `modPHom`. -/
theorem modPHom_apply {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (x : HurwitzQuaternion) :
    modPHom hp2 x =
      ⟨(x.a : ZMod p) + (x.d : ZMod p) / 2, (x.b : ZMod p) + (x.d : ZMod p) / 2,
       (x.c : ZMod p) + (x.d : ZMod p) / 2, (x.d : ZMod p) / 2⟩ := rfl
/-- `modPHom` commutes with quaternion conjugation `star`. -/
@[simp] theorem modPHom_star {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (x : HurwitzQuaternion) :
    modPHom hp2 (star x) = star (modPHom hp2 x) := by
  have h2 := zmod_two_ne_zero hp2; ext <;> simp [modPHom_apply] <;> field_simp <;> ring
/-- The kernel of `modPHom` consists precisely of elements satisfying `CoordDvd (p : ℤ) x`. -/
theorem modPHom_eq_zero_iff {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (x : HurwitzQuaternion) :
    modPHom hp2 x = 0 ↔ CoordDvd (p : ℤ) x := by
  have h2 := zmod_two_ne_zero hp2; rw [QuaternionAlgebra.ext_iff]
  simp only [modPHom_apply, QuaternionAlgebra.re_zero, QuaternionAlgebra.imI_zero,
    QuaternionAlgebra.imJ_zero, QuaternionAlgebra.imK_zero, coordDvd_iff,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  refine ⟨fun ⟨ha, hb, hc, hd⟩ ↦ ?_, fun ⟨ha, hb, hc, hd⟩ ↦ by simp [ha, hb, hc, hd]⟩
  have hd0 : (x.d : ZMod p) = 0 := (div_eq_zero_iff.mp hd).resolve_right h2
  rw [hd0, zero_div, add_zero] at ha hb hc; exact ⟨ha, hb, hc, hd0⟩
/-- Two Hurwitz quaternions have the same image under `modPHom` iff `ModPEq p x y`. -/
theorem modPHom_eq_iff {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (x y : HurwitzQuaternion) :
    modPHom hp2 x = modPHom hp2 y ↔ ModPEq p x y := by
  rw [← sub_eq_zero, ← map_sub, modPHom_eq_zero_iff, modPEq_def]

/-- Norm compatibility `normSq (modPHom hp2 x) = (x.normSq : ZMod p)`. -/
theorem normSq_modPHom {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (x : HurwitzQuaternion) :
    Quaternion.normSq (modPHom hp2 x) = (x.normSq : ZMod p) := by
  have h2 := zmod_two_ne_zero hp2
  simp only [Quaternion.normSq_def', modPHom_apply, normSq_def]; push_cast; field_simp; ring

private def zmodLift (p : ℕ) (q : ℍ[ZMod p]) : HurwitzQuaternion :=
  ⟨(q.re - q.imK).val, (q.imI - q.imK).val, (q.imJ - q.imK).val, (2 * q.imK).val⟩
private lemma modPHom_zmodLift {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (q : ℍ[ZMod p]) :
    modPHom hp2 (zmodLift p q) = q := by
  have h2 := zmod_two_ne_zero hp2; ext <;> simp [modPHom_apply, zmodLift] <;> field_simp <;> ring

/-- Reduction modulo an odd prime `p` is surjective onto `ℍ[ZMod p]`. -/
theorem modPHom_surjective {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    Function.Surjective (modPHom hp2) := fun q ↦ ⟨zmodLift p q, modPHom_zmodLift hp2 q⟩

private def modPQuotientHom {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    HurwitzMod p →+* ℍ[ZMod p] :=
  Ideal.Quotient.lift (Ideal.span {((p : ℤ) : HurwitzQuaternion)}) (modPHom hp2) (fun _ hx ↦ by
    rw [Submodule.mem_span_singleton] at hx; obtain ⟨r, rfl⟩ := hx; rw [modPHom_eq_zero_iff hp2]
    exact (coordDvd_iff_exists_mul.mpr ⟨1, by simp⟩).mul_left r)

/-- Quotient ring isomorphism `HurwitzMod p ≃+* ℍ[ZMod p]` for an odd prime `p`. -/
def modPQuotientEquiv {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    HurwitzMod p ≃+* ℍ[ZMod p] :=
  { toFun := modPQuotientHom hp2
    invFun := fun q ↦ Ideal.Quotient.mk _ (zmodLift p q)
    left_inv := fun x ↦ Quotient.inductionOn' x fun a ↦ by
      change Ideal.Quotient.mk _ (zmodLift p (modPQuotientHom hp2 (Ideal.Quotient.mk _ a))) =
        Ideal.Quotient.mk _ a
      rw [Ideal.Quotient.eq, ← modPEq_iff_sub_mem_idealSpan, ← modPHom_eq_iff hp2]
      simp [modPQuotientHom, Ideal.Quotient.lift_mk, modPHom_zmodLift]
    right_inv := fun q ↦ by
      change modPQuotientHom hp2 (Ideal.Quotient.mk _ (zmodLift p q)) = q
      simp [modPQuotientHom, Ideal.Quotient.lift_mk, modPHom_zmodLift]
    map_mul' := (modPQuotientHom hp2).map_mul
    map_add' := (modPQuotientHom hp2).map_add }

/-- Evaluation of `modPQuotientEquiv` on a quotient class. -/
@[simp] theorem modPQuotientEquiv_mk {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (x : HurwitzQuaternion) :
    modPQuotientEquiv hp2 (Ideal.Quotient.mk _ x) = modPHom hp2 x := by
  change modPQuotientHom hp2 (Ideal.Quotient.mk _ x) = _
  simp [modPQuotientHom, Ideal.Quotient.lift_mk]

/-- `ZMod p`-algebra isomorphism `HurwitzMod p ≃ₐ[ZMod p] ℍ[ZMod p]` for an odd prime `p`. -/
def modPQuotientAlgEquiv {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    HurwitzMod p ≃ₐ[ZMod p] ℍ[ZMod p] where
  toRingEquiv := modPQuotientEquiv hp2
  commutes' r := by
    change modPQuotientEquiv hp2 (algebraMap (ZMod p) (HurwitzMod p) r) =
      algebraMap (ZMod p) ℍ[ZMod p] r
    have hr : r = ((r.val : ℕ) : ZMod p) := (ZMod.natCast_zmod_val r).symm
    conv_lhs => rw [hr, map_natCast, map_natCast]
    conv_rhs => rw [hr, map_natCast]

/-- Evaluation of `modPQuotientAlgEquiv` on a quotient class. -/
@[simp] theorem modPQuotientAlgEquiv_mk {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (x : HurwitzQuaternion) :
    modPQuotientAlgEquiv hp2 (Ideal.Quotient.mk _ x) = modPHom hp2 x :=
  modPQuotientEquiv_mk hp2 x

/-- Congruence of `x` to an integer mod `p H` iff `Ideal.Quotient.mk _ x` is scalar in
`HurwitzMod p`. -/
theorem exists_modPEq_intCast_iff_quotient {p : ℕ} [Fact p.Prime] (x : HurwitzQuaternion) :
    (∃ n : ℤ, ModPEq p x (n : HurwitzQuaternion)) ↔
      ∃ c : ZMod p, (Ideal.Quotient.mk _ x : HurwitzMod p) =
        algebraMap (ZMod p) (HurwitzMod p) c := by
  refine ⟨fun ⟨n, hn⟩ ↦ ⟨(n : ZMod p), ?_⟩, fun ⟨c, hc⟩ ↦ ?_⟩
  · have heq : (Ideal.Quotient.mk _ x : HurwitzMod p) =
        Ideal.Quotient.mk _ (n : HurwitzQuaternion) :=
      (hurwitzMod_mk_eq_mk_iff p x n).mpr hn
    rw [heq, map_intCast, map_intCast]
  · refine ⟨(c.val : ℤ), (hurwitzMod_mk_eq_mk_iff p x ((c.val : ℤ) : HurwitzQuaternion)).mp ?_⟩
    have hval : (Ideal.Quotient.mk _ ((c.val : ℤ) : HurwitzQuaternion) : HurwitzMod p) =
        algebraMap (ZMod p) (HurwitzMod p) c := by
      calc (Ideal.Quotient.mk _ ((c.val : ℤ) : HurwitzQuaternion) : HurwitzMod p)
          = ((c.val : ℕ) : HurwitzMod p) := by norm_cast
        _ = algebraMap (ZMod p) (HurwitzMod p) ((c.val : ℕ) : ZMod p) := (map_natCast _ _).symm
        _ = algebraMap (ZMod p) (HurwitzMod p) c := by rw [ZMod.natCast_zmod_val]
    exact hc.trans hval.symm

/-- Congruence of `x` to an integer mod `p H` iff `modPHom hp2 x` is scalar in `ℍ[ZMod p]`. -/
theorem exists_modPEq_intCast_iff {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (x : HurwitzQuaternion) :
    (∃ n : ℤ, ModPEq p x (n : HurwitzQuaternion)) ↔
      ∃ c : ZMod p, modPHom hp2 x = algebraMap (ZMod p) ℍ[ZMod p] c := by
  rw [exists_modPEq_intCast_iff_quotient]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, by rw [← modPQuotientAlgEquiv_mk hp2 x, hc, AlgEquiv.commutes]⟩
  · rintro ⟨c, hc⟩
    refine ⟨c, (modPQuotientAlgEquiv hp2).injective ?_⟩
    rw [modPQuotientAlgEquiv_mk, hc, AlgEquiv.commutes]

/-! ### Part 3: Norm Shells, Left-Associate Classes, and Metacommutation -/

/-- For every odd prime `p`, `HurwitzQuaternion.normShell p` has cardinality `24 * (p + 1)`. -/
theorem card_normShell_of_odd_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (HurwitzQuaternion.normShell p).card = 24 * (p + 1) :=
  HurwitzQuaternion.card_normShell_of_odd_prime hp (hp.odd_of_ne_two hp2)

/-- Left-associate equivalence relation on `HurwitzQuaternion`: `x = u * y` for a unit `u`. -/
@[expose] def LeftAssoc (x y : HurwitzQuaternion) : Prop :=
  ∃ u : HurwitzQuaternionˣ, x = (u : HurwitzQuaternion) * y

/-- Defining equivalence for `LeftAssoc`. -/
theorem leftAssoc_def (x y : HurwitzQuaternion) :
    LeftAssoc x y ↔ ∃ u : HurwitzQuaternionˣ, x = (u : HurwitzQuaternion) * y := Iff.rfl

/-- Characterization of `LeftAssoc` via `HurwitzQuaternion.normShell 1`. -/
theorem leftAssoc_iff_exists_mem_normShell_one (x y : HurwitzQuaternion) :
    LeftAssoc x y ↔ ∃ u ∈ HurwitzQuaternion.normShell 1, x = u * y :=
  ⟨fun ⟨u, hu⟩ ↦ ⟨u, mem_normShell_iff.mpr ((isUnit_iff_normSq_eq_one _).mp u.isUnit), hu⟩,
   fun ⟨u, hu, hx⟩ ↦ ⟨unitsEquivNormShellOne.symm ⟨u, hu⟩, by simp [unitsEquivNormShellOne, hx]⟩⟩

/-- Computable `DecidableRel` instance for `LeftAssoc`. -/
instance instDecidableRelLeftAssoc : DecidableRel LeftAssoc := fun x y ↦
  decidable_of_iff (∃ u ∈ HurwitzQuaternion.normShell 1, x = u * y)
    (leftAssoc_iff_exists_mem_normShell_one x y).symm

/-- Reflexivity of `LeftAssoc`. -/
theorem leftAssoc_refl (x : HurwitzQuaternion) : LeftAssoc x x := ⟨1, by simp⟩

/-- Symmetry of `LeftAssoc`. -/
theorem leftAssoc_symm {x y : HurwitzQuaternion} (h : LeftAssoc x y) : LeftAssoc y x := by
  obtain ⟨u, rfl⟩ := h; exact ⟨u⁻¹, by simp [← mul_assoc]⟩

/-- Transitivity of `LeftAssoc`. -/
theorem leftAssoc_trans {x y z : HurwitzQuaternion}
    (h1 : LeftAssoc x y) (h2 : LeftAssoc y z) : LeftAssoc x z := by
  obtain ⟨u, rfl⟩ := h1; obtain ⟨v, rfl⟩ := h2; exact ⟨u * v, by simp [mul_assoc]⟩

/-- Left-associate criterion for primes of norm `p`:
`LeftAssoc P₁ P₂ ↔ CoordDvd p (P₁ * star P₂)`. -/
theorem leftAssoc_iff_coordDvd_mul_star {p : ℕ} (hp : p.Prime)
    {P₁ P₂ : HurwitzQuaternion} (hP₁ : P₁.normSq = (p : ℤ)) (hP₂ : P₂.normSq = (p : ℤ)) :
    LeftAssoc P₁ P₂ ↔ CoordDvd (p : ℤ) (P₁ * star P₂) := by
  constructor
  · rintro ⟨u, hu⟩
    exact coordDvd_iff_exists_mul.mpr
      ⟨u, by rw [hu, mul_assoc, mul_star_self, hP₂, intCast_mul_comm]⟩
  · intro h; obtain ⟨u, hu⟩ := coordDvd_iff_exists_mul.mp h
    have hu_norm : u.normSq = 1 := by
      have hn := congrArg normSq hu
      rw [normSq_mul, normSq_star, normSq_mul, normSq_intCast, hP₁, hP₂] at hn
      have hp_pos : (0 : ℤ) < p := Int.natCast_pos.mpr hp.pos; nlinarith
    obtain ⟨u₀, hu₀⟩ := (isUnit_iff_normSq_eq_one u).mpr hu_norm
    have hstar_ne : star P₂ ≠ 0 := normSq_pos_iff.mp (by
      rw [normSq_star, hP₂]; exact Int.natCast_pos.mpr hp.pos)
    exact ⟨u₀, mul_right_cancel_hurwitz hstar_ne (by
      rw [hu, mul_assoc, mul_star_self, hP₂, ← hu₀, intCast_mul_comm])⟩

/-- Subtype of Hurwitz quaternions of reduced norm `p`. -/
abbrev HurwitzPrime (p : ℕ) : Type :=
  {P : HurwitzQuaternion // P ∈ HurwitzQuaternion.normShell p}

/-- The setoid of left-associate Hurwitz quaternions on `HurwitzPrime p`. -/
@[expose] def leftAssocSetoid (p : ℕ) : Setoid (HurwitzPrime p) where
  r P₁ P₂ := LeftAssoc P₁.1 P₂.1
  iseqv := ⟨fun P ↦ leftAssoc_refl P.1, fun h ↦ leftAssoc_symm h, fun h1 h2 ↦ leftAssoc_trans h1 h2⟩

/-- Computable `DecidableRel` instance on `(leftAssocSetoid p).r`. -/
instance instDecidableRelLeftAssocSetoid (p : ℕ) : DecidableRel (leftAssocSetoid p).r :=
  fun P₁ P₂ ↦ instDecidableRelLeftAssoc P₁.1 P₂.1

/-- Type of left-associate classes `\mathcal{C}_p` of Hurwitz primes of norm `p`. -/
@[expose] def LeftAssocClass (p : ℕ) : Type := Quotient (leftAssocSetoid p)

/-- Computable `Fintype` instance on `LeftAssocClass p`. -/
instance instFintypeLeftAssocClass (p : ℕ) : Fintype (LeftAssocClass p) :=
  Quotient.fintype (leftAssocSetoid p)

/-- Computable `DecidableEq` instance on `LeftAssocClass p`. -/
instance instDecidableEqLeftAssocClass (p : ℕ) : DecidableEq (LeftAssocClass p) :=
  Quotient.decidableEq

/-- Constructor for `LeftAssocClass p` from a Hurwitz quaternion `P` with `P.normSq = p`. -/
@[expose] def mkLeftAssocClass {p : ℕ} (P : HurwitzQuaternion) (hP : P.normSq = (p : ℤ)) :
    LeftAssocClass p :=
  Quotient.mk (leftAssocSetoid p) ⟨P, mem_normShell_iff.mpr hP⟩

/-- Induction principle for `LeftAssocClass p`. -/
@[cases_eliminator, induction_eliminator]
theorem LeftAssocClass.ind {p : ℕ} {motive : LeftAssocClass p → Prop}
    (h : ∀ (P : HurwitzQuaternion) (hP : P.normSq = (p : ℤ)), motive (mkLeftAssocClass P hP))
    (C : LeftAssocClass p) : motive C :=
  Quotient.inductionOn C fun P ↦ h P.1 (mem_normShell_iff.mp P.2)

/-- Equality of left-associate classes reduces to `LeftAssoc`. -/
@[simp] theorem mkLeftAssocClass_eq_iff {p : ℕ} {P₁ P₂ : HurwitzQuaternion}
    (hP₁ : P₁.normSq = (p : ℤ)) (hP₂ : P₂.normSq = (p : ℤ)) :
    mkLeftAssocClass P₁ hP₁ = mkLeftAssocClass P₂ hP₂ ↔ LeftAssoc P₁ P₂ :=
  Quotient.eq (r := leftAssocSetoid p)

/-- For every odd prime `p`, there are `p + 1` left-associate classes of norm-`p` Hurwitz primes. -/
theorem card_leftAssocClass {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Fintype.card (LeftAssocClass p) = p + 1 := by
  let q : HurwitzPrime p → LeftAssocClass p := fun P ↦ Quotient.mk (leftAssocSetoid p) P
  have hfib : Fintype.card (HurwitzPrime p) =
      ∑ C : LeftAssocClass p, (Finset.univ.filter fun P : HurwitzPrime p ↦ q P = C).card := by
    simpa [Fintype.card] using (Finset.card_eq_sum_card_fiberwise (f := q)
      (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _))
  have hconst : ∀ C : LeftAssocClass p,
      (Finset.univ.filter fun P : HurwitzPrime p ↦ q P = C).card = 24 := by
    intro C; induction C with | h P₀ hP₀ =>
    have hP₀_ne : P₀ ≠ 0 := normSq_pos_iff.mp (by rw [hP₀]; exact Int.natCast_pos.mpr hp.pos)
    have hmem : ∀ u : HurwitzQuaternionˣ,
        (u : HurwitzQuaternion) * P₀ ∈ HurwitzQuaternion.normShell p := fun u ↦ by
      rw [mem_normShell_iff, normSq_mul,
        (isUnit_iff_normSq_eq_one (u : HurwitzQuaternion)).mp u.isUnit, one_mul, hP₀]
    have himg : (Finset.univ.filter fun P : HurwitzPrime p ↦ q P = mkLeftAssocClass P₀ hP₀) =
        Finset.univ.image (fun u : HurwitzQuaternionˣ ↦
          (⟨(u : HurwitzQuaternion) * P₀, hmem u⟩ : HurwitzPrime p)) := by
      ext P; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      rw [show (q P = mkLeftAssocClass P₀ hP₀) ↔ LeftAssoc P.1 P₀ from
        Quotient.eq (r := leftAssocSetoid p)]
      exact ⟨fun ⟨u, hu⟩ ↦ ⟨u, Subtype.ext hu.symm⟩,
        fun ⟨u, hu⟩ ↦ ⟨u, (congrArg Subtype.val hu).symm⟩⟩
    rw [himg, Finset.card_image_of_injective _ (fun u v h ↦ Units.ext
      (mul_right_cancel_hurwitz hP₀_ne (congrArg Subtype.val h))),
      Finset.card_univ, card_hurwitzUnits]
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hfib
  rw [show Fintype.card (HurwitzPrime p) = 24 * (p + 1) by
    rw [Fintype.card_coe, card_normShell_of_odd_prime hp hp2]] at hfib; omega

/-- Conway–Smith metacommutation theorem: given `P` of prime norm `p` and `Q` with `¬ p ∣ Q.normSq`,
`P * Q = Q' * P'` with `Q'.normSq = Q.normSq`, `P'.normSq = p`, up to `(Q' * u⁻¹, u * P')`. -/
theorem exists_metacommutation {p : ℕ} (hp : p.Prime) {P Q : HurwitzQuaternion}
    (hP : P.normSq = (p : ℤ)) (hQ : ¬ ((p : ℤ) ∣ Q.normSq)) :
    ∃ Q' P' : HurwitzQuaternion,
      Q'.normSq = Q.normSq ∧ P'.normSq = (p : ℤ) ∧ P * Q = Q' * P' ∧
      ∀ Q'' P'' : HurwitzQuaternion,
        Q''.normSq = Q.normSq → P''.normSq = (p : ℤ) → P * Q = Q'' * P'' →
        ∃ u : HurwitzQuaternionˣ, Q'' = Q' * ↑u⁻¹ ∧ P'' = (u : HurwitzQuaternion) * P' := by
  have hdvd : (p : ℤ) ∣ (P * Q).normSq := ⟨Q.normSq, by rw [normSq_mul, hP]⟩
  have hndvd : ¬ CoordDvd p (P * Q) := by
    intro h; obtain ⟨R, hR⟩ := coordDvd_iff_exists_mul.mp h
    have hn := congrArg normSq hR; rw [normSq_mul, normSq_mul, normSq_intCast, hP] at hn
    have hp_pos : (0 : ℤ) < p := Int.natCast_pos.mpr hp.pos; exact hQ ⟨R.normSq, by nlinarith⟩
  obtain ⟨P', hP'_mem, hdvd_P', horbit⟩ :=
    exists_normShell_orbit_of_prime_dvd_normSq hp hdvd hndvd
  have hP'_norm : P'.normSq = p := mem_normShell_iff.mp hP'_mem
  obtain ⟨Q', hQ'⟩ := coordDvd_iff_exists_mul.mp hdvd_P'
  have hp_ne : ((p : ℤ) : HurwitzQuaternion) ≠ 0 :=
    intCast_ne_zero (Int.natCast_ne_zero.mpr hp.ne_zero)
  have hmul : P * Q = Q' * P' := by
    refine mul_left_cancel_hurwitz hp_ne ?_
    calc ((p : ℤ) : HurwitzQuaternion) * (P * Q)
        = (P * Q) * ((p : ℤ) : HurwitzQuaternion) := intCast_mul_comm p (P * Q)
      _ = ((P * Q) * star P') * P' := by simp only [mul_assoc, star_mul_self, hP'_norm]
      _ = ((p : ℤ) : HurwitzQuaternion) * (Q' * P') := by rw [hQ', mul_assoc]
  have hQ'_norm : Q'.normSq = Q.normSq := by
    have hn := congrArg normSq hmul; rw [normSq_mul, normSq_mul, hP, hP'_norm] at hn
    have hp_pos : (0 : ℤ) < p := Int.natCast_pos.mpr hp.pos; nlinarith
  refine ⟨Q', P', hQ'_norm, hP'_norm, hmul, fun Q'' P'' hQ'' hP'' hmul'' ↦ ?_⟩
  have hdvd_P'' : CoordDvd p (P * Q * star P'') := coordDvd_iff_exists_mul.mpr ⟨Q'', by
    rw [hmul'', mul_assoc, mul_star_self, hP'', intCast_mul_comm]⟩
  obtain ⟨u, hu_mem, hP''_eq⟩ := (horbit P'').mp ⟨mem_normShell_iff.mpr hP'', hdvd_P''⟩
  let u₀ := unitsEquivNormShellOne.symm ⟨u, hu_mem⟩
  have hu₀_val : (u₀ : HurwitzQuaternion) = u := rfl
  refine ⟨u₀, ?_, by rwa [hu₀_val]⟩
  have hP''_ne : P'' ≠ 0 := normSq_pos_iff.mp (by rw [hP'']; exact Int.natCast_pos.mpr hp.pos)
  refine mul_right_cancel_hurwitz hP''_ne ?_
  calc Q'' * P'' = Q' * P' := hmul''.symm.trans hmul
    _ = Q' * (↑u₀⁻¹ * ((u₀ : HurwitzQuaternion) * P')) := by simp [← mul_assoc]
    _ = (Q' * ↑u₀⁻¹) * P'' := by rw [← mul_assoc, hu₀_val, ← hP''_eq]

/-- Metacommutation for primes `P` and `Q` of distinct prime norms `p ≠ q`. -/
theorem exists_metacommutation_of_prime_ne {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {P Q : HurwitzQuaternion} (hP : P.normSq = (p : ℤ)) (hQ : Q.normSq = (q : ℤ)) :
    ∃ Q' P' : HurwitzQuaternion,
      Q'.normSq = (q : ℤ) ∧ P'.normSq = (p : ℤ) ∧ P * Q = Q' * P' ∧
      ∀ Q'' P'' : HurwitzQuaternion,
        Q''.normSq = (q : ℤ) → P''.normSq = (p : ℤ) → P * Q = Q'' * P'' →
        ∃ u : HurwitzQuaternionˣ, Q'' = Q' * ↑u⁻¹ ∧ P'' = (u : HurwitzQuaternion) * P' := by
  have hndvd : ¬ ((p : ℤ) ∣ Q.normSq) := by
    rw [hQ, Int.natCast_dvd_natCast]
    exact fun h ↦ hpq ((Nat.dvd_prime hq).mp h |>.resolve_left hp.ne_one)
  simpa only [hQ] using exists_metacommutation hp hP hndvd

private lemma exists_metacommut_prime {p : ℕ} (hp : p.Prime) (P : HurwitzPrime p)
    {Q : HurwitzQuaternion} (hQ : ¬ ((p : ℤ) ∣ Q.normSq)) :
    ∃ P' : HurwitzPrime p, ∃ Q' : HurwitzQuaternion,
      Q'.normSq = Q.normSq ∧ P.1 * Q = Q' * P'.1 := by
  obtain ⟨Q', P', hQ', hP', hmul, _⟩ := exists_metacommutation hp (mem_normShell_iff.mp P.2) hQ
  exact ⟨⟨P', mem_normShell_iff.mpr hP'⟩, Q', hQ', hmul⟩
private noncomputable def piQRep {p : ℕ} (hp : p.Prime) (P : HurwitzPrime p)
    {Q : HurwitzQuaternion} (hQ : ¬ ((p : ℤ) ∣ Q.normSq)) : HurwitzPrime p :=
  Classical.choose (exists_metacommut_prime hp P hQ)
private lemma piQRep_spec {p : ℕ} (hp : p.Prime) (P : HurwitzPrime p)
    {Q : HurwitzQuaternion} (hQ : ¬ ((p : ℤ) ∣ Q.normSq)) :
    ∃ Q' : HurwitzQuaternion, Q'.normSq = Q.normSq ∧ P.1 * Q = Q' * (piQRep hp P hQ).1 :=
  Classical.choose_spec (exists_metacommut_prime hp P hQ)

private noncomputable def piQFun {p : ℕ} (hp : p.Prime) {Q : HurwitzQuaternion}
    (hQ : ¬ ((p : ℤ) ∣ Q.normSq)) : LeftAssocClass p → LeftAssocClass p :=
  Quotient.lift
    (fun P : HurwitzPrime p ↦
      (mkLeftAssocClass (piQRep hp P hQ).1 (mem_normShell_iff.mp (piQRep hp P hQ).2) :
        LeftAssocClass p))
    (fun P₁ P₂ ⟨u, hu⟩ ↦ by
      obtain ⟨Q₁', hQ₁', hmul₁⟩ := piQRep_spec hp P₁ hQ
      obtain ⟨Q₂', hQ₂', hmul₂⟩ := piQRep_spec hp P₂ hQ
      have hmul' : P₁.1 * Q = ((u : HurwitzQuaternion) * Q₂') * (piQRep hp P₂ hQ).1 := by
        rw [hu, mul_assoc, hmul₂, mul_assoc]
      have hQ_eq : ((u : HurwitzQuaternion) * Q₂').normSq = Q.normSq := by
        rw [normSq_mul, (isUnit_iff_normSq_eq_one _).mp u.isUnit, one_mul, hQ₂']
      obtain ⟨_, _, _, _, _, huniq₀⟩ := exists_metacommutation hp (mem_normShell_iff.mp P₁.2) hQ
      obtain ⟨v₁, _, hv₁⟩ := huniq₀ Q₁' (piQRep hp P₁ hQ).1 hQ₁'
        (mem_normShell_iff.mp (piQRep hp P₁ hQ).2) hmul₁
      obtain ⟨v₂, _, hv₂⟩ := huniq₀ ((u : HurwitzQuaternion) * Q₂') (piQRep hp P₂ hQ).1 hQ_eq
        (mem_normShell_iff.mp (piQRep hp P₂ hQ).2) hmul'
      rw [mkLeftAssocClass_eq_iff]; refine ⟨v₁ * v₂⁻¹, ?_⟩
      rw [hv₁, hv₂, Units.val_mul, mul_assoc,
        ← mul_assoc (↑v₂⁻¹ : HurwitzQuaternion), Units.inv_mul, one_mul])

private lemma piQFun_mkLeftAssocClass_eq_iff {p : ℕ} (hp : p.Prime) {Q : HurwitzQuaternion}
    (hQ : ¬ ((p : ℤ) ∣ Q.normSq)) {P P' : HurwitzQuaternion}
    (hP : P.normSq = (p : ℤ)) (hP' : P'.normSq = (p : ℤ)) :
    piQFun hp hQ (mkLeftAssocClass P hP) = mkLeftAssocClass P' hP' ↔
      ∃ Q' : HurwitzQuaternion, Q'.normSq = Q.normSq ∧ P * Q = Q' * P' := by
  let P_sub : HurwitzPrime p := ⟨P, mem_normShell_iff.mpr hP⟩
  obtain ⟨Q₀', hQ₀', hmul₀⟩ := piQRep_spec hp P_sub hQ
  have hlhs : piQFun hp hQ (mkLeftAssocClass P hP) =
      mkLeftAssocClass (piQRep hp P_sub hQ).1 (mem_normShell_iff.mp (piQRep hp P_sub hQ).2) := by
    dsimp only [piQFun, mkLeftAssocClass]; exact Quotient.lift_mk (s := leftAssocSetoid p) _ _ P_sub
  rw [hlhs, mkLeftAssocClass_eq_iff]
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨Q₀' * u, by
    rw [normSq_mul, (isUnit_iff_normSq_eq_one _).mp u.isUnit, mul_one, hQ₀'], by
    rw [show P = P_sub.1 from rfl, hmul₀, hu, mul_assoc]⟩, fun ⟨Q', hQ', hmul⟩ ↦ ?_⟩
  obtain ⟨_, _, _, _, _, huniq₁⟩ := exists_metacommutation hp hP hQ
  obtain ⟨v₀, _, hv₀⟩ := huniq₁ Q₀' (piQRep hp P_sub hQ).1 hQ₀'
    (mem_normShell_iff.mp (piQRep hp P_sub hQ).2) hmul₀
  obtain ⟨v, _, hv⟩ := huniq₁ Q' P' hQ' hP' hmul
  exact ⟨v₀ * v⁻¹, by rw [hv₀, hv, Units.val_mul, mul_assoc,
    ← mul_assoc (↑v⁻¹ : HurwitzQuaternion), Units.inv_mul, one_mul]⟩

private lemma piQFun_star_comp {p : ℕ} (hp : p.Prime) {Q : HurwitzQuaternion}
    (hQ : ¬ ((p : ℤ) ∣ Q.normSq)) (hQs : ¬ ((p : ℤ) ∣ (star Q).normSq))
    (C : LeftAssocClass p) : piQFun hp hQs (piQFun hp hQ C) = C := by
  induction C with | h P hP =>
  obtain ⟨Q', P', hQ', hP', hmul, _⟩ := exists_metacommutation hp hP hQ
  rw [(piQFun_mkLeftAssocClass_eq_iff hp hQ hP hP').mpr ⟨Q', hQ', hmul⟩,
    piQFun_mkLeftAssocClass_eq_iff hp hQs hP' hP]
  refine ⟨star Q', by rw [normSq_star, normSq_star, hQ'], ?_⟩
  have hq_ne : (Q.normSq : HurwitzQuaternion) ≠ 0 := intCast_ne_zero (fun h0 ↦ hQ ⟨0, by simp [h0]⟩)
  refine mul_left_cancel_hurwitz hq_ne ?_
  calc (Q.normSq : HurwitzQuaternion) * (P' * star Q)
      = (Q'.normSq : HurwitzQuaternion) * (P' * star Q) := by rw [hQ']
    _ = star Q' * (Q' * P') * star Q := by rw [← star_mul_self]; simp only [mul_assoc]
    _ = (star Q' * P) * (Q * star Q) := by rw [← hmul]; simp only [mul_assoc]
    _ = (Q.normSq : HurwitzQuaternion) * (star Q' * P) := by rw [mul_star_self, intCast_mul_comm]

/-- The metacommutation permutation `\pi_Q` on `LeftAssocClass p` when `p` is prime and does not
divide `Q.normSq` (and the identity permutation otherwise). -/
noncomputable def piQPerm (p : ℕ) (Q : HurwitzQuaternion) : Equiv.Perm (LeftAssocClass p) :=
  if h : p.Prime ∧ ¬ ((p : ℤ) ∣ Q.normSq) then
    have hQs : ¬ ((p : ℤ) ∣ (star Q).normSq) := by simpa [normSq_star] using h.2
    { toFun := piQFun h.1 h.2, invFun := piQFun h.1 hQs, left_inv := piQFun_star_comp h.1 h.2 hQs
      right_inv := fun C ↦ by
        simpa [star_star] using piQFun_star_comp h.1 hQs (by simpa [star_star] using h.2) C }
  else Equiv.refl _

/-- Characterization of `piQPerm p Q` on left-associate classes. -/
theorem piQPerm_mkLeftAssocClass_eq_iff {p : ℕ} (hp : p.Prime) {Q : HurwitzQuaternion}
    (hQ : ¬ ((p : ℤ) ∣ Q.normSq)) {P P' : HurwitzQuaternion}
    (hP : P.normSq = (p : ℤ)) (hP' : P'.normSq = (p : ℤ)) :
    piQPerm p Q (mkLeftAssocClass P hP) = mkLeftAssocClass P' hP' ↔
      ∃ Q' : HurwitzQuaternion, Q'.normSq = Q.normSq ∧ P * Q = Q' * P' := by
  simp only [piQPerm]; split_ifs with h
  · exact piQFun_mkLeftAssocClass_eq_iff hp hQ hP hP'
  · exact False.elim (h ⟨hp, hQ⟩)

/-- Direct evaluation of `piQPerm p Q` from `P * Q = Q' * P'`. -/
theorem piQPerm_mkLeftAssocClass_of_mul_eq {p : ℕ} (hp : p.Prime)
    {Q Q' P P' : HurwitzQuaternion} (hQ : ¬ ((p : ℤ) ∣ Q.normSq))
    (hP : P.normSq = (p : ℤ)) (hP' : P'.normSq = (p : ℤ)) (hQ' : Q'.normSq = Q.normSq)
    (hmul : P * Q = Q' * P') :
    piQPerm p Q (mkLeftAssocClass P hP) = mkLeftAssocClass P' hP' :=
  (piQPerm_mkLeftAssocClass_eq_iff hp hQ hP hP').mpr ⟨Q', hQ', hmul⟩

private def conjPrime (p : ℕ) (u : HurwitzQuaternionˣ) (P : HurwitzPrime p) : HurwitzPrime p :=
  ⟨(u : HurwitzQuaternion) * P.1 * ↑u⁻¹,
    mem_normShell_iff.mpr (by rw [normSq_conj_unit, mem_normShell_iff.mp P.2])⟩

private lemma conjPrime_wd {p : ℕ} (u : HurwitzQuaternionˣ) {P₁ P₂ : HurwitzPrime p}
    (h : (leftAssocSetoid p).r P₁ P₂) :
    (leftAssocSetoid p).r (conjPrime p u P₁) (conjPrime p u P₂) := by
  obtain ⟨v, hv⟩ := h; refine ⟨u * v * u⁻¹, ?_⟩
  change (u : HurwitzQuaternion) * P₁.1 * ↑u⁻¹ =
    ↑(u * v * u⁻¹) * ((u : HurwitzQuaternion) * P₂.1 * ↑u⁻¹)
  rw [hv, Units.val_mul, Units.val_mul]
  calc (u : HurwitzQuaternion) * (↑v * P₂.1) * ↑u⁻¹
      = (u : HurwitzQuaternion) * ↑v * (↑u⁻¹ * (u : HurwitzQuaternion)) * P₂.1 * ↑u⁻¹ := by
          rw [Units.inv_mul, mul_one]; simp only [mul_assoc]
    _ = ((u : HurwitzQuaternion) * ↑v * ↑u⁻¹) * ((u : HurwitzQuaternion) * P₂.1 * ↑u⁻¹) := by
          simp only [mul_assoc]

private def rhoFun (p : ℕ) (u : HurwitzQuaternionˣ) : LeftAssocClass p → LeftAssocClass p :=
  Quotient.map' (conjPrime p u) (fun _ _ h ↦ conjPrime_wd u h)

private lemma rhoFun_mkLeftAssocClass {p : ℕ} (u : HurwitzQuaternionˣ)
    (P : HurwitzQuaternion) (hP : P.normSq = (p : ℤ)) :
    rhoFun p u (mkLeftAssocClass P hP) =
      mkLeftAssocClass ((u : HurwitzQuaternion) * P * ↑u⁻¹) (by rw [normSq_conj_unit, hP]) := rfl

/-- Unit conjugation permutation `\rho_u` on `LeftAssocClass p`, sending `[P]` to `[u*P*u⁻¹]`. -/
def rhoPerm (p : ℕ) (u : HurwitzQuaternionˣ) : Equiv.Perm (LeftAssocClass p) where
  toFun := rhoFun p u
  invFun := rhoFun p u⁻¹
  left_inv C := by
    induction C with | h P hP =>
    rw [rhoFun_mkLeftAssocClass, rhoFun_mkLeftAssocClass, mkLeftAssocClass_eq_iff, inv_inv]
    rw [← mul_assoc (↑u⁻¹ : HurwitzQuaternion) (↑u * P),
      ← mul_assoc (↑u⁻¹ : HurwitzQuaternion) ↑u P, Units.inv_mul, one_mul,
      mul_assoc, Units.inv_mul, mul_one]
    exact leftAssoc_refl P
  right_inv C := by
    induction C with | h P hP =>
    rw [rhoFun_mkLeftAssocClass, rhoFun_mkLeftAssocClass, mkLeftAssocClass_eq_iff, inv_inv]
    rw [← mul_assoc (u : HurwitzQuaternion) (↑u⁻¹ * P),
      ← mul_assoc (u : HurwitzQuaternion) ↑u⁻¹ P, Units.mul_inv, one_mul,
      mul_assoc, Units.mul_inv, mul_one]
    exact leftAssoc_refl P

/-- Action of `rhoPerm p u` on `mkLeftAssocClass P hP`. -/
@[simp] theorem rhoPerm_mkLeftAssocClass {p : ℕ} (u : HurwitzQuaternionˣ)
    (P : HurwitzQuaternion) (hP : P.normSq = (p : ℤ)) :
    rhoPerm p u (mkLeftAssocClass P hP) =
      mkLeftAssocClass ((u : HurwitzQuaternion) * P * ↑u⁻¹) (by rw [normSq_conj_unit, hP]) := by
  change rhoFun p u (mkLeftAssocClass P hP) = _; exact rhoFun_mkLeftAssocClass u P hP

/-- Unit conjugation as a homomorphism `HurwitzQuaternionˣ →* Equiv.Perm (LeftAssocClass p)`. -/
def rhoPermHom (p : ℕ) : HurwitzQuaternionˣ →* Equiv.Perm (LeftAssocClass p) where
  toFun := rhoPerm p
  map_one' := by ext C; induction C with | h P hP => simp
  map_mul' u v := by
    ext C; induction C with | h P hP =>
    simp only [Equiv.Perm.mul_apply, rhoPerm_mkLeftAssocClass]
    rw [mkLeftAssocClass_eq_iff]; simp only [Units.val_mul, mul_inv_rev, mul_assoc]
    exact leftAssoc_refl _

/-- Value of `rhoPermHom p` at `u` is `rhoPerm p u`. -/
@[simp] theorem rhoPermHom_apply (p : ℕ) (u : HurwitzQuaternionˣ) :
    rhoPermHom p u = rhoPerm p u := by simp [rhoPermHom]

/-- Equivariance of metacommutation under unit conjugation:
`\pi_{u Q u⁻¹} = \rho_u \pi_Q \rho_u⁻¹`. -/
theorem piQPerm_conj_unit {p : ℕ} (hp : p.Prime) {Q : HurwitzQuaternion}
    (hQ : ¬ ((p : ℤ) ∣ Q.normSq)) (u : HurwitzQuaternionˣ) :
    piQPerm p ((u : HurwitzQuaternion) * Q * ↑u⁻¹) =
      rhoPerm p u * piQPerm p Q * (rhoPerm p u)⁻¹ := by
  have hQu : ¬ ((p : ℤ) ∣ ((u : HurwitzQuaternion) * Q * ↑u⁻¹).normSq) := by
    rw [normSq_conj_unit]; exact hQ
  ext C; induction C with | h P hP =>
  have hinv : (rhoPerm p u)⁻¹ = rhoPerm p u⁻¹ := by
    rw [← rhoPermHom_apply, ← rhoPermHom_apply, map_inv]
  simp only [Equiv.Perm.mul_apply, hinv, rhoPerm_mkLeftAssocClass]
  have hP' : ((↑u⁻¹ : HurwitzQuaternion) * P * ↑u⁻¹⁻¹).normSq = p := by rw [normSq_conj_unit, hP]
  obtain ⟨Q', P', hQ', hP'', hmul, _⟩ := exists_metacommutation hp hP' hQ
  rw [piQPerm_mkLeftAssocClass_of_mul_eq hp hQ hP' hP'' hQ' hmul, rhoPerm_mkLeftAssocClass]
  have hmul_conj : P * ((u : HurwitzQuaternion) * Q * ↑u⁻¹) =
      ((u : HurwitzQuaternion) * Q' * ↑u⁻¹) * ((u : HurwitzQuaternion) * P' * ↑u⁻¹) := by
    calc P * ((u : HurwitzQuaternion) * Q * ↑u⁻¹)
        = (u : HurwitzQuaternion) * (((↑u⁻¹ : HurwitzQuaternion) * P * ↑u⁻¹⁻¹) * Q) * ↑u⁻¹ := by
            simp only [inv_inv, mul_assoc, Units.mul_inv_cancel_left]
      _ = ((u : HurwitzQuaternion) * Q' * ↑u⁻¹) * ((u : HurwitzQuaternion) * P' * ↑u⁻¹) := by
            rw [hmul]; simp only [mul_assoc, Units.inv_mul_cancel_left]
  exact piQPerm_mkLeftAssocClass_of_mul_eq hp hQu hP (by rw [normSq_conj_unit, hP''])
    (by rw [normSq_conj_unit, normSq_conj_unit, hQ']) hmul_conj

end Papers.arxiv_2608_01610
