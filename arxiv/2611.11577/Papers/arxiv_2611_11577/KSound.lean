module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Levit, "No regular icosahedron has
   a rational point on every face: a proof checked in Lean", arXiv:2611.11577 (v1),
   https://arxiv.org/abs/2611.11577v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_11577.Defs
public import Papers.arxiv_2611_11577.KCheck
import Mathlib.Tactic

/-!
# Soundness of the `ℤ[φ]` and Certificate-Tree Arithmetic

Connects the purely natural-number kernel checker arithmetic in `KCheck.lean` to exact real-valued
evaluations over `ℤ[φ]`, univariate and bivariate quadratic polynomials over `[-1, 1]` and
`[-1, 1]^2`, separated `FTerm` bounds, and the leaf checkers `checkFTermPair` and `checkPairR`.

## Main declarations

- `Papers.arxiv_2611_11577.evZPhi`: evaluation of `ZPhi` in `ℝ`, with arithmetic and exact sign
  soundness (`evZPhi_pos`, `evZPhi_nonneg`, `evZPhi_abs`, `evZPhi_minZero`).
- `Papers.arxiv_2611_11577.evVec3`, `evalPoly1`, `evalPoly1Vec`, `evalPoly2`, `evalPolyVec`:
  real evaluations of `Vec3`, `Poly1`, `Poly1Vec`, `Poly2`, and `PolyVec`.
- `Papers.arxiv_2611_11577.evalPoly1_minRest_le`, `evalPoly1_l1Rest_bound`,
  `evalPoly2_minRest_le`, `evalPoly2_l1Rest_bound`: polynomial remainder bounds on `[-1, 1]` and
  `[-1, 1]^2`.
- `Papers.arxiv_2611_11577.FTerm.Bounds`, `mkFTermXY_bounds`, `mkFTermZ_bounds`,
  `addFTerm_bounds`, `subFTerm_bounds`: soundness of separated `FTerm` bounds.
- `Papers.arxiv_2611_11577.checkFTermPair_sound`, `checkPairR_sound`: soundness of the complex
  and real leaf separation checks.

## Source correspondence

- `icosahedron-rational-faces-en.tex`, Sections 4.1–4.2
  (`arXiv:2611.11577v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2611_11577

open Matrix

/-! ### `ZPhi` Evaluation and Arithmetic Soundness -/

/-- Evaluation of a `ZPhi` element `(ap - am) + (bp - bm) φ` in `ℝ`. -/
noncomputable def evZPhi (x : ZPhi) : ℝ :=
  ((x.ap : ℝ) - (x.am : ℝ)) + ((x.bp : ℝ) - (x.bm : ℝ)) * φ

/-- Definitional unfolding of `evZPhi`. -/
theorem evZPhi_def :
    evZPhi = fun x ↦ ((x.ap : ℝ) - (x.am : ℝ)) + ((x.bp : ℝ) - (x.bm : ℝ)) * φ := by
  unfold evZPhi
  rfl

/-- Evaluation formula for `evZPhi`. -/
@[simp]
theorem evZPhi_apply (x : ZPhi) :
    evZPhi x = ((x.ap : ℝ) - (x.am : ℝ)) + ((x.bp : ℝ) - (x.bm : ℝ)) * φ := by
  unfold evZPhi
  rfl

/-- Evaluating the zero `ZPhi` element yields `0`. -/
theorem evZPhi_zero : evZPhi ⟨0, 0, 0, 0⟩ = 0 := by
  simp

private theorem nat_sub_cast_sub (a b : ℕ) :
    ((a - b : ℕ) : ℝ) - ((b - a : ℕ) : ℝ) = (a : ℝ) - (b : ℝ) := by
  rcases le_total a b with h | h
  · have h0 : a - b = 0 := Nat.sub_eq_zero_of_le h
    rw [h0, Nat.cast_sub h]
    simp
  · have h0 : b - a = 0 := Nat.sub_eq_zero_of_le h
    rw [h0, Nat.cast_sub h]
    simp

/-- Normalization preserves `evZPhi`. -/
theorem evZPhi_norm (x : ZPhi) : evZPhi (ZPhi.norm x) = evZPhi x := by
  have h : ZPhi.norm x = ⟨x.ap - x.am, x.am - x.ap, x.bp - x.bm, x.bm - x.bp⟩ := rfl
  rw [h]
  simp only [evZPhi_apply, nat_sub_cast_sub]

/-- `evZPhi` respects addition. -/
theorem evZPhi_add (x y : ZPhi) : evZPhi (ZPhi.add x y) = evZPhi x + evZPhi y := by
  have h : ZPhi.add x y = ⟨x.ap + y.ap, x.am + y.am, x.bp + y.bp, x.bm + y.bm⟩ := rfl
  rw [h]
  simp only [evZPhi_apply, Nat.cast_add]
  ring

/-- `evZPhi` respects subtraction. -/
theorem evZPhi_sub (x y : ZPhi) : evZPhi (ZPhi.sub x y) = evZPhi x - evZPhi y := by
  have h : ZPhi.sub x y = ⟨x.ap + y.am, x.am + y.ap, x.bp + y.bm, x.bm + y.bp⟩ := rfl
  rw [h]
  simp only [evZPhi_apply, Nat.cast_add]
  ring

/-- `evZPhi` respects negation. -/
theorem evZPhi_neg (x : ZPhi) : evZPhi (ZPhi.neg x) = -evZPhi x := by
  have h : ZPhi.neg x = ⟨x.am, x.ap, x.bm, x.bp⟩ := rfl
  rw [h]
  simp only [evZPhi_apply]
  ring

/-- `evZPhi` respects multiplication in `ℤ[φ]`. -/
theorem evZPhi_mul (x y : ZPhi) : evZPhi (ZPhi.mul x y) = evZPhi x * evZPhi y := by
  have h : ZPhi.mul x y =
      ⟨x.ap * y.ap + x.am * y.am + x.bp * y.bp + x.bm * y.bm,
       x.ap * y.am + x.am * y.ap + x.bp * y.bm + x.bm * y.bp,
       x.ap * y.bp + x.am * y.bm + x.bp * y.ap + x.bm * y.am + x.bp * y.bp + x.bm * y.bm,
       x.ap * y.bm + x.am * y.bp + x.bp * y.am + x.bm * y.ap + x.bp * y.bm + x.bm * y.bp⟩ := rfl
  rw [h]
  simp only [evZPhi_apply, Nat.cast_add, Nat.cast_mul]
  linear_combination -(((x.bp : ℝ) - (x.bm : ℝ)) * ((y.bp : ℝ) - (y.bm : ℝ))) * φ_sq

/-- `evZPhi` respects natural-number scalar multiplication. -/
theorem evZPhi_smulNat (k : ℕ) (x : ZPhi) :
    evZPhi (ZPhi.smulNat k x) = (k : ℝ) * evZPhi x := by
  have h : ZPhi.smulNat k x = ⟨k * x.ap, k * x.am, k * x.bp, k * x.bm⟩ := rfl
  rw [h]
  simp only [evZPhi_apply, Nat.cast_mul]
  ring

/-- `evZPhi` respects signed integer difference scalar multiplication. -/
theorem evZPhi_smulDiff (sp sm : ℕ) (x : ZPhi) :
    evZPhi (ZPhi.smulDiff sp sm x) = ((sp : ℝ) - (sm : ℝ)) * evZPhi x := by
  have h : ZPhi.smulDiff sp sm x =
      ⟨sp * x.ap + sm * x.am, sp * x.am + sm * x.ap,
       sp * x.bp + sm * x.bm, sp * x.bm + sm * x.bp⟩ := rfl
  rw [h]
  simp only [evZPhi_apply, Nat.cast_add, Nat.cast_mul]
  ring

private theorem two_mul_evZPhi_eq (ap am bp bm : ℕ) :
    2 * evZPhi ⟨ap, am, bp, bm⟩ =
      (((2 * ap + bp : ℕ) : ℝ) - ((2 * am + bm : ℕ) : ℝ)) +
        ((bp : ℝ) - (bm : ℝ)) * Real.sqrt 5 := by
  rw [evZPhi_apply, φ_eq]
  push_cast
  ring

private theorem sqNat_eq (n : ℕ) : sqNat n = n ^ 2 := by
  have h : sqNat n = n * n := rfl
  rw [h, sq]

private theorem lt_of_sq_lt_sq {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 < b ^ 2) : a < b := by
  by_contra hab
  push Not at hab
  exact absurd h (not_lt.mpr (by nlinarith))

private theorem sq_lt_sq_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (h : a < b) : a ^ 2 < b ^ 2 := by
  nlinarith

private theorem le_of_sq_le_sq {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_contra hab
  push Not at hab
  exact absurd h (not_le.mpr (by nlinarith))

private theorem sq_le_sq_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) : a ^ 2 ≤ b ^ 2 := by
  nlinarith

private theorem posAux_eq (ap am bp bm : ℕ) :
    ZPhi.posAux ap am bp bm =
      cond (Nat.ble (2 * ap + bp) (2 * am + bm))
        (cond (Nat.ble bp bm) false
          (Nat.ble (sqNat (2 * am + bm - (2 * ap + bp)) + 1) (5 * sqNat (bp - bm))))
        (cond (Nat.ble bm bp) true
          (Nat.ble (5 * sqNat (bm - bp) + 1) (sqNat (2 * ap + bp - (2 * am + bm))))) := rfl

private theorem nonnegAux_eq (ap am bp bm : ℕ) :
    ZPhi.nonnegAux ap am bp bm =
      cond (Nat.ble (2 * ap + bp) (2 * am + bm))
        (cond (Nat.ble bp bm)
          (cond (Nat.beq (2 * ap + bp) (2 * am + bm)) (Nat.beq bp bm) false)
          (Nat.ble (sqNat (2 * am + bm - (2 * ap + bp))) (5 * sqNat (bp - bm))))
        (cond (Nat.ble bm bp) true
          (Nat.ble (5 * sqNat (bm - bp)) (sqNat (2 * ap + bp - (2 * am + bm))))) := rfl

private theorem posAux_iff (ap am bp bm : ℕ) :
    ZPhi.posAux ap am bp bm = true ↔ 0 < evZPhi ⟨ap, am, bp, bm⟩ := by
  have h2 : 0 < evZPhi ⟨ap, am, bp, bm⟩ ↔ 0 < 2 * evZPhi ⟨ap, am, bp, bm⟩ := by
    constructor <;> intro h <;> linarith
  rw [h2, two_mul_evZPhi_eq, posAux_eq]
  have h5pos : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have h5sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  cases hw : Nat.ble (2 * ap + bp) (2 * am + bm)
  · have hwm : 2 * am + bm < 2 * ap + bp := by
      rw [← Nat.not_le, ← Nat.ble_eq]
      simp [hw]
    have hwmR : ((2 * am + bm : ℕ) : ℝ) < ((2 * ap + bp : ℕ) : ℝ) := by exact_mod_cast hwm
    cases hb : Nat.ble bm bp
    · have hbp : bp < bm := by
        rw [← Nat.not_le, ← Nat.ble_eq]
        simp [hb]
      have hsub1 : ((bp : ℝ) - (bm : ℝ)) = -(((bm - bp : ℕ) : ℝ)) := by
        rw [Nat.cast_sub (le_of_lt hbp)]
        ring
      have hsub2 : ((2 * ap + bp : ℕ) : ℝ) - ((2 * am + bm : ℕ) : ℝ) =
          (((2 * ap + bp - (2 * am + bm) : ℕ) : ℝ)) := by
        rw [Nat.cast_sub (le_of_lt hwm)]
      simp only [Bool.cond_false, Nat.ble_eq, sqNat_eq]
      rw [hsub1, hsub2]
      set dw := 2 * ap + bp - (2 * am + bm)
      set db := bm - bp
      have hdb0 : (0 : ℝ) ≤ (db : ℝ) * Real.sqrt 5 :=
        mul_nonneg (Nat.cast_nonneg _) h5pos.le
      have hsq5 : ((db : ℝ) * Real.sqrt 5) ^ 2 = 5 * (db : ℝ) ^ 2 := by
        rw [mul_pow, h5sq]; ring
      constructor
      · intro h
        have hR : 5 * (db : ℝ) ^ 2 + 1 ≤ (dw : ℝ) ^ 2 := by exact_mod_cast h
        have hlt2 : ((db : ℝ) * Real.sqrt 5) ^ 2 < (dw : ℝ) ^ 2 := by linarith
        have hlt : (db : ℝ) * Real.sqrt 5 < (dw : ℝ) :=
          lt_of_sq_lt_sq (Nat.cast_nonneg _) hlt2
        linarith
      · intro h
        have hlt : (db : ℝ) * Real.sqrt 5 < (dw : ℝ) := by linarith
        have hsq : 5 * (db : ℝ) ^ 2 < (dw : ℝ) ^ 2 := by
          rw [← hsq5]
          exact sq_lt_sq_of_nonneg hdb0 hlt
        have hnat : 5 * db ^ 2 < dw ^ 2 := by exact_mod_cast hsq
        omega
    · have hbp : bm ≤ bp := Nat.ble_eq.mp hb
      have hbpR : (bm : ℝ) ≤ (bp : ℝ) := by exact_mod_cast hbp
      simp only [Bool.cond_false, Bool.cond_true, true_iff]
      nlinarith
  · have hwm : 2 * ap + bp ≤ 2 * am + bm := Nat.ble_eq.mp hw
    have hwmR : ((2 * ap + bp : ℕ) : ℝ) ≤ ((2 * am + bm : ℕ) : ℝ) := by exact_mod_cast hwm
    cases hb : Nat.ble bp bm
    · have hbp : bm < bp := by
        rw [← Nat.not_le, ← Nat.ble_eq]
        simp [hb]
      have hsub1 : ((bp : ℝ) - (bm : ℝ)) = ((bp - bm : ℕ) : ℝ) := by
        rw [Nat.cast_sub (le_of_lt hbp)]
      have hsub2 : ((2 * ap + bp : ℕ) : ℝ) - ((2 * am + bm : ℕ) : ℝ) =
          -(((2 * am + bm - (2 * ap + bp) : ℕ) : ℝ)) := by
        rw [Nat.cast_sub hwm]
        ring
      simp only [Bool.cond_true, Bool.cond_false, Nat.ble_eq, sqNat_eq]
      rw [hsub1, hsub2]
      set dw := 2 * am + bm - (2 * ap + bp)
      set db := bp - bm
      have hdb0 : (0 : ℝ) ≤ (db : ℝ) * Real.sqrt 5 :=
        mul_nonneg (Nat.cast_nonneg _) h5pos.le
      have hsq5 : ((db : ℝ) * Real.sqrt 5) ^ 2 = 5 * (db : ℝ) ^ 2 := by
        rw [mul_pow, h5sq]; ring
      constructor
      · intro h
        have hR : (dw : ℝ) ^ 2 + 1 ≤ 5 * (db : ℝ) ^ 2 := by exact_mod_cast h
        have hlt2 : (dw : ℝ) ^ 2 < ((db : ℝ) * Real.sqrt 5) ^ 2 := by linarith
        have hlt : (dw : ℝ) < (db : ℝ) * Real.sqrt 5 := lt_of_sq_lt_sq hdb0 hlt2
        linarith
      · intro h
        have hlt : (dw : ℝ) < (db : ℝ) * Real.sqrt 5 := by linarith
        have hsq : (dw : ℝ) ^ 2 < 5 * (db : ℝ) ^ 2 := by
          rw [← hsq5]
          exact sq_lt_sq_of_nonneg (Nat.cast_nonneg _) hlt
        have hnat : dw ^ 2 < 5 * db ^ 2 := by exact_mod_cast hsq
        omega
    · have hbp : bp ≤ bm := Nat.ble_eq.mp hb
      have hbpR : (bp : ℝ) ≤ (bm : ℝ) := by exact_mod_cast hbp
      simp only [Bool.cond_true, Bool.false_eq_true, false_iff, not_lt]
      nlinarith

private theorem nonnegAux_iff (ap am bp bm : ℕ) :
    ZPhi.nonnegAux ap am bp bm = true ↔ 0 ≤ evZPhi ⟨ap, am, bp, bm⟩ := by
  have h2 : 0 ≤ evZPhi ⟨ap, am, bp, bm⟩ ↔ 0 ≤ 2 * evZPhi ⟨ap, am, bp, bm⟩ := by
    constructor <;> intro h <;> linarith
  rw [h2, two_mul_evZPhi_eq, nonnegAux_eq]
  have h5pos : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have h5sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  cases hw : Nat.ble (2 * ap + bp) (2 * am + bm)
  · have hwm : 2 * am + bm < 2 * ap + bp := by
      rw [← Nat.not_le, ← Nat.ble_eq]
      simp [hw]
    cases hb : Nat.ble bm bp
    · have hbp : bp < bm := by
        rw [← Nat.not_le, ← Nat.ble_eq]
        simp [hb]
      have hsub1 : ((bp : ℝ) - (bm : ℝ)) = -(((bm - bp : ℕ) : ℝ)) := by
        rw [Nat.cast_sub (le_of_lt hbp)]
        ring
      have hsub2 : ((2 * ap + bp : ℕ) : ℝ) - ((2 * am + bm : ℕ) : ℝ) =
          (((2 * ap + bp - (2 * am + bm) : ℕ) : ℝ)) := by
        rw [Nat.cast_sub (le_of_lt hwm)]
      simp only [Bool.cond_false, Nat.ble_eq, sqNat_eq]
      rw [hsub1, hsub2]
      set dw := 2 * ap + bp - (2 * am + bm)
      set db := bm - bp
      have hdb0 : (0 : ℝ) ≤ (db : ℝ) * Real.sqrt 5 :=
        mul_nonneg (Nat.cast_nonneg _) h5pos.le
      have hsq5 : ((db : ℝ) * Real.sqrt 5) ^ 2 = 5 * (db : ℝ) ^ 2 := by
        rw [mul_pow, h5sq]; ring
      constructor
      · intro h
        have hR : 5 * (db : ℝ) ^ 2 ≤ (dw : ℝ) ^ 2 := by exact_mod_cast h
        have hle2 : ((db : ℝ) * Real.sqrt 5) ^ 2 ≤ (dw : ℝ) ^ 2 := by linarith
        have hle : (db : ℝ) * Real.sqrt 5 ≤ (dw : ℝ) :=
          le_of_sq_le_sq (Nat.cast_nonneg _) hle2
        linarith
      · intro h
        have hle : (db : ℝ) * Real.sqrt 5 ≤ (dw : ℝ) := by linarith
        have hsq : 5 * (db : ℝ) ^ 2 ≤ (dw : ℝ) ^ 2 := by
          rw [← hsq5]
          exact sq_le_sq_of_nonneg hdb0 hle
        exact_mod_cast hsq
    · have hbp : bm ≤ bp := Nat.ble_eq.mp hb
      have hbpR : (bm : ℝ) ≤ (bp : ℝ) := by exact_mod_cast hbp
      have hwmR : ((2 * am + bm : ℕ) : ℝ) ≤ ((2 * ap + bp : ℕ) : ℝ) := by
        exact_mod_cast le_of_lt hwm
      simp only [Bool.cond_false, Bool.cond_true, true_iff]
      nlinarith
  · have hwm : 2 * ap + bp ≤ 2 * am + bm := Nat.ble_eq.mp hw
    have hwmR : ((2 * ap + bp : ℕ) : ℝ) ≤ ((2 * am + bm : ℕ) : ℝ) := by exact_mod_cast hwm
    cases hb : Nat.ble bp bm
    · have hbp : bm < bp := by
        rw [← Nat.not_le, ← Nat.ble_eq]
        simp [hb]
      have hsub1 : ((bp : ℝ) - (bm : ℝ)) = ((bp - bm : ℕ) : ℝ) := by
        rw [Nat.cast_sub (le_of_lt hbp)]
      have hsub2 : ((2 * ap + bp : ℕ) : ℝ) - ((2 * am + bm : ℕ) : ℝ) =
          -(((2 * am + bm - (2 * ap + bp) : ℕ) : ℝ)) := by
        rw [Nat.cast_sub hwm]
        ring
      simp only [Bool.cond_true, Bool.cond_false, Nat.ble_eq, sqNat_eq]
      rw [hsub1, hsub2]
      set dw := 2 * am + bm - (2 * ap + bp)
      set db := bp - bm
      have hdb0 : (0 : ℝ) ≤ (db : ℝ) * Real.sqrt 5 :=
        mul_nonneg (Nat.cast_nonneg _) h5pos.le
      have hsq5 : ((db : ℝ) * Real.sqrt 5) ^ 2 = 5 * (db : ℝ) ^ 2 := by
        rw [mul_pow, h5sq]; ring
      constructor
      · intro h
        have hR : (dw : ℝ) ^ 2 ≤ 5 * (db : ℝ) ^ 2 := by exact_mod_cast h
        have hle2 : (dw : ℝ) ^ 2 ≤ ((db : ℝ) * Real.sqrt 5) ^ 2 := by linarith
        have hle : (dw : ℝ) ≤ (db : ℝ) * Real.sqrt 5 := le_of_sq_le_sq hdb0 hle2
        linarith
      · intro h
        have hle : (dw : ℝ) ≤ (db : ℝ) * Real.sqrt 5 := by linarith
        have hsq : (dw : ℝ) ^ 2 ≤ 5 * (db : ℝ) ^ 2 := by
          rw [← hsq5]
          exact sq_le_sq_of_nonneg (Nat.cast_nonneg _) hle
        exact_mod_cast hsq
    · have hbp : bp ≤ bm := Nat.ble_eq.mp hb
      have hbpR : (bp : ℝ) ≤ (bm : ℝ) := by exact_mod_cast hbp
      simp only [Bool.cond_true]
      cases hweq : Nat.beq (2 * ap + bp) (2 * am + bm)
      · have hne : 2 * ap + bp ≠ 2 * am + bm := fun h ↦ by simp [h] at hweq
        have hltR : ((2 * ap + bp : ℕ) : ℝ) < ((2 * am + bm : ℕ) : ℝ) := by
          exact_mod_cast lt_of_le_of_ne hwm hne
        simp only [Bool.cond_false, Bool.false_eq_true, false_iff, not_le]
        nlinarith
      · have heqw : 2 * ap + bp = 2 * am + bm := Nat.beq_eq.mp hweq
        cases hbeq : Nat.beq bp bm
        · have hne : bp ≠ bm := fun h ↦ by simp [h] at hbeq
          have hltR : (bp : ℝ) < (bm : ℝ) := by exact_mod_cast lt_of_le_of_ne hbp hne
          simp only [Bool.cond_true, Bool.false_eq_true, false_iff, not_le, heqw]
          nlinarith
        · have heqb : bp = bm := Nat.beq_eq.mp hbeq
          have heqa : ap = am := by omega
          simp [heqa, heqb]

/-- Exact strict positivity test `ZPhi.pos` implies `0 < evZPhi x`. -/
theorem evZPhi_pos {x : ZPhi} (h : ZPhi.pos x = true) : 0 < evZPhi x :=
  (posAux_iff x.ap x.am x.bp x.bm).mp h

/-- Equivalence between `ZPhi.pos x = true` and `0 < evZPhi x`. -/
theorem evZPhi_pos_iff (x : ZPhi) : ZPhi.pos x = true ↔ 0 < evZPhi x :=
  posAux_iff x.ap x.am x.bp x.bm

/-- Equivalence between `ZPhi.nonneg x = true` and `0 ≤ evZPhi x`. -/
theorem evZPhi_nonneg (x : ZPhi) : ZPhi.nonneg x = true ↔ 0 ≤ evZPhi x :=
  nonnegAux_iff x.ap x.am x.bp x.bm

/-- `ZPhi.abs` evaluates to the real absolute value `|evZPhi x|`. -/
theorem evZPhi_abs (x : ZPhi) : evZPhi (ZPhi.abs x) = |evZPhi x| := by
  have habs : ZPhi.abs x =
      cond (ZPhi.nonnegAux (x.ap - x.am) (x.am - x.ap) (x.bp - x.bm) (x.bm - x.bp))
        ⟨x.ap - x.am, x.am - x.ap, x.bp - x.bm, x.bm - x.bp⟩
        ⟨x.am - x.ap, x.ap - x.am, x.bm - x.bp, x.bp - x.bm⟩ := rfl
  rw [habs]
  have hnorm : evZPhi ⟨x.ap - x.am, x.am - x.ap, x.bp - x.bm, x.bm - x.bp⟩ = evZPhi x :=
    evZPhi_norm x
  have hneg : evZPhi ⟨x.am - x.ap, x.ap - x.am, x.bm - x.bp, x.bp - x.bm⟩ = -evZPhi x := by
    rw [← hnorm]
    exact evZPhi_neg ⟨x.ap - x.am, x.am - x.ap, x.bp - x.bm, x.bm - x.bp⟩
  have hiff : ZPhi.nonnegAux (x.ap - x.am) (x.am - x.ap) (x.bp - x.bm) (x.bm - x.bp) = true ↔
      0 ≤ evZPhi x := by
    rw [nonnegAux_iff, hnorm]
  cases h : ZPhi.nonnegAux (x.ap - x.am) (x.am - x.ap) (x.bp - x.bm) (x.bm - x.bp)
  · have hlt : evZPhi x < 0 := lt_of_not_ge (by rw [← hiff, h]; decide)
    rw [Bool.cond_false, hneg, abs_of_neg hlt]
  · have hge : 0 ≤ evZPhi x := hiff.mp h
    rw [Bool.cond_true, hnorm, abs_of_nonneg hge]

/-- `ZPhi.minZero` evaluates to `min (evZPhi x) 0`. -/
theorem evZPhi_minZero (x : ZPhi) : evZPhi (ZPhi.minZero x) = min (evZPhi x) 0 := by
  have hmin : ZPhi.minZero x =
      cond (ZPhi.nonnegAux (x.ap - x.am) (x.am - x.ap) (x.bp - x.bm) (x.bm - x.bp))
        ⟨0, 0, 0, 0⟩
        ⟨x.ap - x.am, x.am - x.ap, x.bp - x.bm, x.bm - x.bp⟩ := rfl
  rw [hmin]
  have hnorm : evZPhi ⟨x.ap - x.am, x.am - x.ap, x.bp - x.bm, x.bm - x.bp⟩ = evZPhi x :=
    evZPhi_norm x
  have hiff : ZPhi.nonnegAux (x.ap - x.am) (x.am - x.ap) (x.bp - x.bm) (x.bm - x.bp) = true ↔
      0 ≤ evZPhi x := by
    rw [nonnegAux_iff, hnorm]
  cases h : ZPhi.nonnegAux (x.ap - x.am) (x.am - x.ap) (x.bp - x.bm) (x.bm - x.bp)
  · have hlt : evZPhi x < 0 := lt_of_not_ge (by rw [← hiff, h]; decide)
    rw [Bool.cond_false, hnorm, min_eq_left (le_of_lt hlt)]
  · have hge : 0 ≤ evZPhi x := hiff.mp h
    rw [Bool.cond_true, evZPhi_zero, min_eq_right hge]

/-! ### Vector and Polynomial Evaluations and Remainder Bounds -/

/-- Evaluation of a `Vec3` in `ℝ^3`. -/
noncomputable def evVec3 (v : Vec3) : Fin 3 → ℝ :=
  ![evZPhi v.x, evZPhi v.y, evZPhi v.z]

/-- Definitional unfolding of `evVec3`. -/
theorem evVec3_def : evVec3 = fun v ↦ ![evZPhi v.x, evZPhi v.y, evZPhi v.z] := by
  unfold evVec3
  rfl

/-- Componentwise evaluation formula for `evVec3`. -/
@[simp]
theorem evVec3_apply (v : Vec3) : evVec3 v = ![evZPhi v.x, evZPhi v.y, evZPhi v.z] := by
  unfold evVec3
  rfl

/-- Evaluation of a univariate quadratic `Poly1` at `τ : ℝ`. -/
noncomputable def evalPoly1 (p : Poly1) (τ : ℝ) : ℝ :=
  evZPhi p.c0 + evZPhi p.c1 * τ + evZPhi p.c2 * τ ^ 2

/-- Definitional unfolding of `evalPoly1`. -/
theorem evalPoly1_def :
    evalPoly1 = fun p τ ↦ evZPhi p.c0 + evZPhi p.c1 * τ + evZPhi p.c2 * τ ^ 2 := by
  unfold evalPoly1
  rfl

/-- Evaluation formula for `evalPoly1`. -/
@[simp]
theorem evalPoly1_apply (p : Poly1) (τ : ℝ) :
    evalPoly1 p τ = evZPhi p.c0 + evZPhi p.c1 * τ + evZPhi p.c2 * τ ^ 2 := by
  unfold evalPoly1
  rfl

/-- Evaluation of a 3-vector of univariate quadratic polynomials `Poly1Vec` at `τ : ℝ`. -/
noncomputable def evalPoly1Vec (p : Poly1Vec) (τ : ℝ) : Fin 3 → ℝ :=
  ![evalPoly1 p.x τ, evalPoly1 p.y τ, evalPoly1 p.z τ]

/-- Definitional unfolding of `evalPoly1Vec`. -/
theorem evalPoly1Vec_def :
    evalPoly1Vec = fun p τ ↦ ![evalPoly1 p.x τ, evalPoly1 p.y τ, evalPoly1 p.z τ] := by
  unfold evalPoly1Vec
  rfl

/-- Componentwise evaluation formula for `evalPoly1Vec`. -/
@[simp]
theorem evalPoly1Vec_apply (p : Poly1Vec) (τ : ℝ) :
    evalPoly1Vec p τ = ![evalPoly1 p.x τ, evalPoly1 p.y τ, evalPoly1 p.z τ] := by
  unfold evalPoly1Vec
  rfl

/-- Evaluation of a bivariate quadratic `Poly2` at `(s, t) : ℝ × ℝ`. -/
noncomputable def evalPoly2 (p : Poly2) (s t : ℝ) : ℝ :=
  evZPhi p.c0 + evZPhi p.cs * s + evZPhi p.ct * t + evZPhi p.css * s ^ 2 +
    evZPhi p.cst * (s * t) + evZPhi p.ctt * t ^ 2

/-- Definitional unfolding of `evalPoly2`. -/
theorem evalPoly2_def :
    evalPoly2 = fun p s t ↦ evZPhi p.c0 + evZPhi p.cs * s + evZPhi p.ct * t +
      evZPhi p.css * s ^ 2 + evZPhi p.cst * (s * t) + evZPhi p.ctt * t ^ 2 := by
  unfold evalPoly2
  rfl

/-- Evaluation formula for `evalPoly2`. -/
@[simp]
theorem evalPoly2_apply (p : Poly2) (s t : ℝ) :
    evalPoly2 p s t = evZPhi p.c0 + evZPhi p.cs * s + evZPhi p.ct * t + evZPhi p.css * s ^ 2 +
      evZPhi p.cst * (s * t) + evZPhi p.ctt * t ^ 2 := by
  unfold evalPoly2
  rfl

/-- Evaluation of a 3-vector of bivariate quadratic polynomials `PolyVec` at `(s, t)`. -/
noncomputable def evalPolyVec (p : PolyVec) (s t : ℝ) : Fin 3 → ℝ :=
  ![evalPoly2 p.x s t, evalPoly2 p.y s t, evalPoly2 p.z s t]

/-- Definitional unfolding of `evalPolyVec`. -/
theorem evalPolyVec_def :
    evalPolyVec = fun p s t ↦ ![evalPoly2 p.x s t, evalPoly2 p.y s t, evalPoly2 p.z s t] := by
  unfold evalPolyVec
  rfl

/-- Componentwise evaluation formula for `evalPolyVec`. -/
@[simp]
theorem evalPolyVec_apply (p : PolyVec) (s t : ℝ) :
    evalPolyVec p s t = ![evalPoly2 p.x s t, evalPoly2 p.y s t, evalPoly2 p.z s t] := by
  unfold evalPolyVec
  rfl

private theorem neg_abs_le_mul {a u : ℝ} (hu : |u| ≤ 1) : -|a| ≤ a * u := by
  have h1 : |a * u| ≤ |a| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg a) hu
  linarith [neg_le_of_abs_le h1]

private theorem min_zero_le_mul_sq {a u : ℝ} (hu : |u| ≤ 1) : min a 0 ≤ a * u ^ 2 := by
  have hu2_nonneg : 0 ≤ u ^ 2 := sq_nonneg u
  have hu2_le : u ^ 2 ≤ 1 := by
    calc u ^ 2 = |u| ^ 2 := (sq_abs u).symm
      _ ≤ 1 ^ 2 := by nlinarith [abs_nonneg u]
      _ = 1 := by norm_num
  rcases le_total a 0 with ha | ha
  · rw [min_eq_left ha]
    nlinarith
  · rw [min_eq_right ha]
    exact mul_nonneg ha hu2_nonneg

private theorem poly1_minRest_eq (p : Poly1) :
    Poly1.minRest p = ZPhi.sub (ZPhi.minZero p.c2) (ZPhi.abs p.c1) := rfl

private theorem poly1_l1Rest_eq (p : Poly1) :
    Poly1.l1Rest p = ZPhi.add (ZPhi.abs p.c1) (ZPhi.abs p.c2) := rfl

private theorem poly2_minRest_eq (p : Poly2) :
    Poly2.minRest p =
      ZPhi.sub (ZPhi.add (ZPhi.minZero p.css) (ZPhi.minZero p.ctt))
        (ZPhi.add (ZPhi.abs p.cs) (ZPhi.add (ZPhi.abs p.ct) (ZPhi.abs p.cst))) := rfl

private theorem poly2_l1Rest_eq (p : Poly2) :
    Poly2.l1Rest p =
      ZPhi.add (ZPhi.abs p.cs) (ZPhi.add (ZPhi.abs p.ct)
        (ZPhi.add (ZPhi.abs p.css) (ZPhi.add (ZPhi.abs p.cst) (ZPhi.abs p.ctt)))) := rfl

private theorem polyScaleDiff_eq (sp sm : ℕ) (p : Poly2) :
    polyScaleDiff sp sm p =
      ⟨ZPhi.smulDiff sp sm p.c0, ZPhi.smulDiff sp sm p.cs, ZPhi.smulDiff sp sm p.ct,
       ZPhi.smulDiff sp sm p.css, ZPhi.smulDiff sp sm p.cst, ZPhi.smulDiff sp sm p.ctt⟩ := rfl

private theorem polySub_eq (a b : Poly2) :
    polySub a b =
      ⟨ZPhi.sub a.c0 b.c0, ZPhi.sub a.cs b.cs, ZPhi.sub a.ct b.ct,
       ZPhi.sub a.css b.css, ZPhi.sub a.cst b.cst, ZPhi.sub a.ctt b.ctt⟩ := rfl

private theorem polyAdd_eq (a b : Poly2) :
    polyAdd a b =
      ⟨ZPhi.add a.c0 b.c0, ZPhi.add a.cs b.cs, ZPhi.add a.ct b.ct,
       ZPhi.add a.css b.css, ZPhi.add a.cst b.cst, ZPhi.add a.ctt b.ctt⟩ := rfl

private theorem polyNorm_eq (p : Poly2) :
    polyNorm p =
      ⟨ZPhi.norm p.c0, ZPhi.norm p.cs, ZPhi.norm p.ct,
       ZPhi.norm p.css, ZPhi.norm p.cst, ZPhi.norm p.ctt⟩ := rfl

/-- `Poly1.minRest` lower-bounds the non-constant part of `evalPoly1` on `[-1, 1]`. -/
theorem evalPoly1_minRest_le (p : Poly1) {τ : ℝ} (hτ : |τ| ≤ 1) :
    evZPhi (Poly1.minRest p) ≤ evalPoly1 p τ - evZPhi p.c0 := by
  rw [poly1_minRest_eq, evZPhi_sub, evZPhi_minZero, evZPhi_abs, evalPoly1_apply]
  have h1 : -|evZPhi p.c1| ≤ evZPhi p.c1 * τ := neg_abs_le_mul hτ
  have h2 : min (evZPhi p.c2) 0 ≤ evZPhi p.c2 * τ ^ 2 := min_zero_le_mul_sq hτ
  linarith

/-- `Poly1.l1Rest` upper-bounds `|evalPoly1 p τ - evZPhi p.c0|` on `[-1, 1]`. -/
theorem evalPoly1_l1Rest_bound (p : Poly1) {τ : ℝ} (hτ : |τ| ≤ 1) :
    |evalPoly1 p τ - evZPhi p.c0| ≤ evZPhi (Poly1.l1Rest p) := by
  rw [poly1_l1Rest_eq, evZPhi_add, evZPhi_abs, evZPhi_abs, evalPoly1_apply]
  have h1 : |evZPhi p.c1 * τ| ≤ |evZPhi p.c1| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hτ
  have h2 : |evZPhi p.c2 * τ ^ 2| ≤ |evZPhi p.c2| := by
    rw [abs_mul, abs_pow]
    have hτ2 : |τ| ^ 2 ≤ 1 := by nlinarith [abs_nonneg τ]
    exact mul_le_of_le_one_right (abs_nonneg _) hτ2
  calc |evZPhi p.c0 + evZPhi p.c1 * τ + evZPhi p.c2 * τ ^ 2 - evZPhi p.c0|
      = |evZPhi p.c1 * τ + evZPhi p.c2 * τ ^ 2| := by ring_nf
    _ ≤ |evZPhi p.c1 * τ| + |evZPhi p.c2 * τ ^ 2| := abs_add_le _ _
    _ ≤ |evZPhi p.c1| + |evZPhi p.c2| := add_le_add h1 h2

private theorem abs_mul_le_one {s t : ℝ} (hs : |s| ≤ 1) (ht : |t| ≤ 1) : |s * t| ≤ 1 := by
  rw [abs_mul]
  calc |s| * |t| ≤ 1 * 1 := mul_le_mul hs ht (abs_nonneg t) zero_le_one
    _ = 1 := mul_one 1

/-- `Poly2.minRest` lower-bounds the non-constant part of `evalPoly2` on `[-1, 1]^2`. -/
theorem evalPoly2_minRest_le (p : Poly2) {s t : ℝ} (hs : |s| ≤ 1) (ht : |t| ≤ 1) :
    evZPhi (Poly2.minRest p) ≤ evalPoly2 p s t - evZPhi p.c0 := by
  rw [poly2_minRest_eq, evZPhi_sub, evZPhi_add, evZPhi_add, evZPhi_add,
    evZPhi_minZero, evZPhi_minZero, evZPhi_abs, evZPhi_abs, evZPhi_abs, evalPoly2_apply]
  have hst : |s * t| ≤ 1 := abs_mul_le_one hs ht
  have hs1 : -|evZPhi p.cs| ≤ evZPhi p.cs * s := neg_abs_le_mul hs
  have ht1 : -|evZPhi p.ct| ≤ evZPhi p.ct * t := neg_abs_le_mul ht
  have hst1 : -|evZPhi p.cst| ≤ evZPhi p.cst * (s * t) := neg_abs_le_mul hst
  have hs2 : min (evZPhi p.css) 0 ≤ evZPhi p.css * s ^ 2 := min_zero_le_mul_sq hs
  have ht2 : min (evZPhi p.ctt) 0 ≤ evZPhi p.ctt * t ^ 2 := min_zero_le_mul_sq ht
  linarith

/-- `Poly2.l1Rest` upper-bounds `|evalPoly2 p s t - evZPhi p.c0|` on `[-1, 1]^2`. -/
theorem evalPoly2_l1Rest_bound (p : Poly2) {s t : ℝ} (hs : |s| ≤ 1) (ht : |t| ≤ 1) :
    |evalPoly2 p s t - evZPhi p.c0| ≤ evZPhi (Poly2.l1Rest p) := by
  rw [poly2_l1Rest_eq, evZPhi_add, evZPhi_add, evZPhi_add, evZPhi_add,
    evZPhi_abs, evZPhi_abs, evZPhi_abs, evZPhi_abs, evZPhi_abs, evalPoly2_apply]
  have hst : |s * t| ≤ 1 := abs_mul_le_one hs ht
  have hs2 : |s| ^ 2 ≤ 1 := by nlinarith [abs_nonneg s]
  have ht2 : |t| ^ 2 ≤ 1 := by nlinarith [abs_nonneg t]
  have h1 : |evZPhi p.cs * s| ≤ |evZPhi p.cs| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hs
  have h2 : |evZPhi p.ct * t| ≤ |evZPhi p.ct| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) ht
  have h3 : |evZPhi p.css * s ^ 2| ≤ |evZPhi p.css| := by
    rw [abs_mul, abs_pow]; exact mul_le_of_le_one_right (abs_nonneg _) hs2
  have h4 : |evZPhi p.cst * (s * t)| ≤ |evZPhi p.cst| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hst
  have h5 : |evZPhi p.ctt * t ^ 2| ≤ |evZPhi p.ctt| := by
    rw [abs_mul, abs_pow]; exact mul_le_of_le_one_right (abs_nonneg _) ht2
  have heq :
      evZPhi p.c0 + evZPhi p.cs * s + evZPhi p.ct * t + evZPhi p.css * s ^ 2 +
          evZPhi p.cst * (s * t) + evZPhi p.ctt * t ^ 2 - evZPhi p.c0 =
        evZPhi p.cs * s + evZPhi p.ct * t + evZPhi p.css * s ^ 2 +
          evZPhi p.cst * (s * t) + evZPhi p.ctt * t ^ 2 := by ring
  rw [heq]
  linarith [
    abs_add_le (evZPhi p.cs * s + evZPhi p.ct * t + evZPhi p.css * s ^ 2 +
      evZPhi p.cst * (s * t)) (evZPhi p.ctt * t ^ 2),
    abs_add_le (evZPhi p.cs * s + evZPhi p.ct * t + evZPhi p.css * s ^ 2)
      (evZPhi p.cst * (s * t)),
    abs_add_le (evZPhi p.cs * s + evZPhi p.ct * t) (evZPhi p.css * s ^ 2),
    abs_add_le (evZPhi p.cs * s) (evZPhi p.ct * t)]

/-- `evalPoly2` respects scaling by an integer difference `sp - sm`. -/
theorem evalPoly2_polyScaleDiff (sp sm : ℕ) (p : Poly2) (s t : ℝ) :
    evalPoly2 (polyScaleDiff sp sm p) s t = ((sp : ℝ) - (sm : ℝ)) * evalPoly2 p s t := by
  rw [polyScaleDiff_eq]
  simp only [evalPoly2_apply, evZPhi_smulDiff]
  ring

/-- `evalPoly2` respects subtraction. -/
theorem evalPoly2_polySub (a b : Poly2) (s t : ℝ) :
    evalPoly2 (polySub a b) s t = evalPoly2 a s t - evalPoly2 b s t := by
  rw [polySub_eq]
  simp only [evalPoly2_apply, evZPhi_sub]
  ring

/-- `evalPoly2` respects addition. -/
theorem evalPoly2_polyAdd (a b : Poly2) (s t : ℝ) :
    evalPoly2 (polyAdd a b) s t = evalPoly2 a s t + evalPoly2 b s t := by
  rw [polyAdd_eq]
  simp only [evalPoly2_apply, evZPhi_add]
  ring

/-- `polyNorm` preserves `evalPoly2`. -/
theorem evalPoly2_polyNorm (p : Poly2) (s t : ℝ) :
    evalPoly2 (polyNorm p) s t = evalPoly2 p s t := by
  rw [polyNorm_eq]
  simp only [evalPoly2_apply, evZPhi_norm]

/-! ### `FTerm` Bounds and Leaf Checker Soundness -/

/-- Specification asserting that an `FTerm` `f` provides a valid separated quadratic
approximation with cross-term `ℓ^1` error bound `f.cross` for a function
`val : ℝ → ℝ → ℝ → ℝ → ℝ` on `[-1, 1]^4`. -/
def FTerm.Bounds (f : FTerm) (val : ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  evZPhi f.pst.c0 = 0 ∧ evZPhi f.pstp.c0 = 0 ∧
    ∀ s t s' t' : ℝ, |s| ≤ 1 → |t| ≤ 1 → |s'| ≤ 1 → |t'| ≤ 1 →
      |val s t s' t' - (evZPhi f.const + evalPoly2 f.pst s t + evalPoly2 f.pstp s' t')| ≤
        evZPhi f.cross

/-- Equivalence unfolding `FTerm.Bounds`. -/
@[simp]
theorem FTerm.bounds_iff (f : FTerm) (val : ℝ → ℝ → ℝ → ℝ → ℝ) :
    FTerm.Bounds f val ↔
      evZPhi f.pst.c0 = 0 ∧ evZPhi f.pstp.c0 = 0 ∧
        ∀ s t s' t' : ℝ, |s| ≤ 1 → |t| ≤ 1 → |s'| ≤ 1 → |t'| ≤ 1 →
          |val s t s' t' - (evZPhi f.const + evalPoly2 f.pst s t + evalPoly2 f.pstp s' t')| ≤
            evZPhi f.cross := by
  unfold FTerm.Bounds
  rfl

private theorem mkFTermXY_eq (a : PolyVec) (l1x l1y : ZPhi) (xp xm y : ℕ) (r : PolyVec) :
    mkFTermXY a l1x l1y xp xm y r =
      let wx := polyNorm (polySub (polyScaleDiff xp xm r.x) (polyScaleDiff y 0 r.y))
      let wy := polyNorm (polyAdd (polyScaleDiff y 0 r.x) (polyScaleDiff xp xm r.y))
      let const := ZPhi.norm (ZPhi.add (ZPhi.mul a.x.c0 wx.c0) (ZPhi.mul a.y.c0 wy.c0))
      let pst : Poly2 :=
        ⟨⟨0, 0, 0, 0⟩,
         ZPhi.norm (ZPhi.add (ZPhi.mul a.x.cs wx.c0) (ZPhi.mul a.y.cs wy.c0)),
         ZPhi.norm (ZPhi.add (ZPhi.mul a.x.ct wx.c0) (ZPhi.mul a.y.ct wy.c0)),
         ZPhi.norm (ZPhi.add (ZPhi.mul a.x.css wx.c0) (ZPhi.mul a.y.css wy.c0)),
         ZPhi.norm (ZPhi.add (ZPhi.mul a.x.cst wx.c0) (ZPhi.mul a.y.cst wy.c0)),
         ZPhi.norm (ZPhi.add (ZPhi.mul a.x.ctt wx.c0) (ZPhi.mul a.y.ctt wy.c0))⟩
      let pstp : Poly2 :=
        ⟨⟨0, 0, 0, 0⟩,
         ZPhi.norm (ZPhi.add (ZPhi.mul a.x.c0 wx.cs) (ZPhi.mul a.y.c0 wy.cs)),
         ZPhi.norm (ZPhi.add (ZPhi.mul a.x.c0 wx.ct) (ZPhi.mul a.y.c0 wy.ct)),
         ZPhi.norm (ZPhi.add (ZPhi.mul a.x.c0 wx.css) (ZPhi.mul a.y.c0 wy.css)),
         ZPhi.norm (ZPhi.add (ZPhi.mul a.x.c0 wx.cst) (ZPhi.mul a.y.c0 wy.cst)),
         ZPhi.norm (ZPhi.add (ZPhi.mul a.x.c0 wx.ctt) (ZPhi.mul a.y.c0 wy.ctt))⟩
      let cross := ZPhi.norm
        (ZPhi.add (ZPhi.mul l1x (Poly2.l1Rest wx)) (ZPhi.mul l1y (Poly2.l1Rest wy)))
      ⟨const, pst, pstp, cross⟩ := rfl

private theorem mkFTermZ_eq (a : PolyVec) (l1z : ZPhi) (d : ℕ) (rz : Poly2) :
    mkFTermZ a l1z d rz =
      let wz := polyNorm (polyScaleDiff d 0 rz)
      let const := ZPhi.norm (ZPhi.mul a.z.c0 wz.c0)
      let pst : Poly2 :=
        ⟨⟨0, 0, 0, 0⟩,
         ZPhi.norm (ZPhi.mul a.z.cs wz.c0),
         ZPhi.norm (ZPhi.mul a.z.ct wz.c0),
         ZPhi.norm (ZPhi.mul a.z.css wz.c0),
         ZPhi.norm (ZPhi.mul a.z.cst wz.c0),
         ZPhi.norm (ZPhi.mul a.z.ctt wz.c0)⟩
      let pstp : Poly2 :=
        ⟨⟨0, 0, 0, 0⟩,
         ZPhi.norm (ZPhi.mul a.z.c0 wz.cs),
         ZPhi.norm (ZPhi.mul a.z.c0 wz.ct),
         ZPhi.norm (ZPhi.mul a.z.c0 wz.css),
         ZPhi.norm (ZPhi.mul a.z.c0 wz.cst),
         ZPhi.norm (ZPhi.mul a.z.c0 wz.ctt)⟩
      let cross := ZPhi.norm (ZPhi.mul l1z (Poly2.l1Rest wz))
      ⟨const, pst, pstp, cross⟩ := rfl

private theorem addFTerm_eq (xy z : FTerm) :
    addFTerm xy z =
      ⟨ZPhi.add xy.const z.const, polyAdd xy.pst z.pst, polyAdd xy.pstp z.pstp,
       ZPhi.add xy.cross z.cross⟩ := rfl

private theorem subFTerm_eq (xy z : FTerm) :
    subFTerm xy z =
      ⟨ZPhi.sub xy.const z.const, polySub xy.pst z.pst, polySub xy.pstp z.pstp,
       ZPhi.add xy.cross z.cross⟩ := rfl

private theorem checkFTermPair_eq (t1 t2 : FTerm) :
    checkFTermPair t1 t2 =
      ZPhi.pos (ZPhi.norm (ZPhi.sub (ZPhi.add (ZPhi.sub t1.const t2.const)
        (ZPhi.add (Poly2.minRest (polySub t1.pst t2.pst))
          (Poly2.minRest (polySub t1.pstp t2.pstp))))
        (ZPhi.add t1.cross t2.cross))) := rfl

/-- `mkFTermXY` satisfies `FTerm.Bounds` for the `(x, y)`-contribution to `a · w`. -/
theorem mkFTermXY_bounds (a : PolyVec) (xp xm y : ℕ) (r : PolyVec) :
    FTerm.Bounds (mkFTermXY a (Poly2.l1Rest a.x) (Poly2.l1Rest a.y) xp xm y r)
      fun s t s' t' ↦
        evalPoly2 a.x s t *
            (((xp : ℝ) - xm) * evalPoly2 r.x s' t' - (y : ℝ) * evalPoly2 r.y s' t') +
          evalPoly2 a.y s t *
            ((y : ℝ) * evalPoly2 r.x s' t' + ((xp : ℝ) - xm) * evalPoly2 r.y s' t') := by
  rw [mkFTermXY_eq]
  set wx := polyNorm (polySub (polyScaleDiff xp xm r.x) (polyScaleDiff y 0 r.y))
  set wy := polyNorm (polyAdd (polyScaleDiff y 0 r.x) (polyScaleDiff xp xm r.y))
  refine ⟨evZPhi_zero, evZPhi_zero, ?_⟩
  intro s t s' t' hs ht hs' ht'
  have hwx : evalPoly2 wx s' t' =
      ((xp : ℝ) - xm) * evalPoly2 r.x s' t' - (y : ℝ) * evalPoly2 r.y s' t' := by
    simp only [wx, evalPoly2_polyNorm, evalPoly2_polySub, evalPoly2_polyScaleDiff,
      Nat.cast_zero, sub_zero]
  have hwy : evalPoly2 wy s' t' =
      (y : ℝ) * evalPoly2 r.x s' t' + ((xp : ℝ) - xm) * evalPoly2 r.y s' t' := by
    simp only [wy, evalPoly2_polyNorm, evalPoly2_polyAdd, evalPoly2_polyScaleDiff,
      Nat.cast_zero, sub_zero]
  have hpst :
      evalPoly2 ⟨⟨0, 0, 0, 0⟩,
          ZPhi.norm (ZPhi.add (ZPhi.mul a.x.cs wx.c0) (ZPhi.mul a.y.cs wy.c0)),
          ZPhi.norm (ZPhi.add (ZPhi.mul a.x.ct wx.c0) (ZPhi.mul a.y.ct wy.c0)),
          ZPhi.norm (ZPhi.add (ZPhi.mul a.x.css wx.c0) (ZPhi.mul a.y.css wy.c0)),
          ZPhi.norm (ZPhi.add (ZPhi.mul a.x.cst wx.c0) (ZPhi.mul a.y.cst wy.c0)),
          ZPhi.norm (ZPhi.add (ZPhi.mul a.x.ctt wx.c0) (ZPhi.mul a.y.ctt wy.c0))⟩ s t =
        (evalPoly2 a.x s t - evZPhi a.x.c0) * evZPhi wx.c0 +
          (evalPoly2 a.y s t - evZPhi a.y.c0) * evZPhi wy.c0 := by
    simp only [evalPoly2_apply, evZPhi_zero, evZPhi_norm, evZPhi_add, evZPhi_mul]
    ring
  have hpstp :
      evalPoly2 ⟨⟨0, 0, 0, 0⟩,
          ZPhi.norm (ZPhi.add (ZPhi.mul a.x.c0 wx.cs) (ZPhi.mul a.y.c0 wy.cs)),
          ZPhi.norm (ZPhi.add (ZPhi.mul a.x.c0 wx.ct) (ZPhi.mul a.y.c0 wy.ct)),
          ZPhi.norm (ZPhi.add (ZPhi.mul a.x.c0 wx.css) (ZPhi.mul a.y.c0 wy.css)),
          ZPhi.norm (ZPhi.add (ZPhi.mul a.x.c0 wx.cst) (ZPhi.mul a.y.c0 wy.cst)),
          ZPhi.norm (ZPhi.add (ZPhi.mul a.x.c0 wx.ctt) (ZPhi.mul a.y.c0 wy.ctt))⟩ s' t' =
        evZPhi a.x.c0 * (evalPoly2 wx s' t' - evZPhi wx.c0) +
          evZPhi a.y.c0 * (evalPoly2 wy s' t' - evZPhi wy.c0) := by
    simp only [evalPoly2_apply, evZPhi_zero, evZPhi_norm, evZPhi_add, evZPhi_mul]
    ring
  have hconst :
      evZPhi (ZPhi.norm (ZPhi.add (ZPhi.mul a.x.c0 wx.c0) (ZPhi.mul a.y.c0 wy.c0))) =
        evZPhi a.x.c0 * evZPhi wx.c0 + evZPhi a.y.c0 * evZPhi wy.c0 := by
    simp only [evZPhi_norm, evZPhi_add, evZPhi_mul]
  have hdiff :
      evalPoly2 a.x s t *
            (((xp : ℝ) - xm) * evalPoly2 r.x s' t' - (y : ℝ) * evalPoly2 r.y s' t') +
          evalPoly2 a.y s t *
            ((y : ℝ) * evalPoly2 r.x s' t' + ((xp : ℝ) - xm) * evalPoly2 r.y s' t') -
        (evZPhi (ZPhi.norm (ZPhi.add (ZPhi.mul a.x.c0 wx.c0) (ZPhi.mul a.y.c0 wy.c0))) +
          evalPoly2 ⟨⟨0, 0, 0, 0⟩,
            ZPhi.norm (ZPhi.add (ZPhi.mul a.x.cs wx.c0) (ZPhi.mul a.y.cs wy.c0)),
            ZPhi.norm (ZPhi.add (ZPhi.mul a.x.ct wx.c0) (ZPhi.mul a.y.ct wy.c0)),
            ZPhi.norm (ZPhi.add (ZPhi.mul a.x.css wx.c0) (ZPhi.mul a.y.css wy.c0)),
            ZPhi.norm (ZPhi.add (ZPhi.mul a.x.cst wx.c0) (ZPhi.mul a.y.cst wy.c0)),
            ZPhi.norm (ZPhi.add (ZPhi.mul a.x.ctt wx.c0) (ZPhi.mul a.y.ctt wy.c0))⟩ s t +
          evalPoly2 ⟨⟨0, 0, 0, 0⟩,
            ZPhi.norm (ZPhi.add (ZPhi.mul a.x.c0 wx.cs) (ZPhi.mul a.y.c0 wy.cs)),
            ZPhi.norm (ZPhi.add (ZPhi.mul a.x.c0 wx.ct) (ZPhi.mul a.y.c0 wy.ct)),
            ZPhi.norm (ZPhi.add (ZPhi.mul a.x.c0 wx.css) (ZPhi.mul a.y.c0 wy.css)),
            ZPhi.norm (ZPhi.add (ZPhi.mul a.x.c0 wx.cst) (ZPhi.mul a.y.c0 wy.cst)),
            ZPhi.norm (ZPhi.add (ZPhi.mul a.x.c0 wx.ctt) (ZPhi.mul a.y.c0 wy.ctt))⟩ s' t') =
        (evalPoly2 a.x s t - evZPhi a.x.c0) * (evalPoly2 wx s' t' - evZPhi wx.c0) +
          (evalPoly2 a.y s t - evZPhi a.y.c0) * (evalPoly2 wy s' t' - evZPhi wy.c0) := by
    rw [← hwx, ← hwy, hconst, hpst, hpstp]
    ring
  rw [hdiff, evZPhi_norm, evZPhi_add, evZPhi_mul, evZPhi_mul]
  have hax := evalPoly2_l1Rest_bound a.x hs ht
  have hay := evalPoly2_l1Rest_bound a.y hs ht
  have hwxB := evalPoly2_l1Rest_bound wx hs' ht'
  have hwyB := evalPoly2_l1Rest_bound wy hs' ht'
  have hmulx :
      |evalPoly2 a.x s t - evZPhi a.x.c0| * |evalPoly2 wx s' t' - evZPhi wx.c0| ≤
        evZPhi (Poly2.l1Rest a.x) * evZPhi (Poly2.l1Rest wx) :=
    mul_le_mul hax hwxB (abs_nonneg _) (le_trans (abs_nonneg _) hax)
  have hmuly :
      |evalPoly2 a.y s t - evZPhi a.y.c0| * |evalPoly2 wy s' t' - evZPhi wy.c0| ≤
        evZPhi (Poly2.l1Rest a.y) * evZPhi (Poly2.l1Rest wy) :=
    mul_le_mul hay hwyB (abs_nonneg _) (le_trans (abs_nonneg _) hay)
  calc |(evalPoly2 a.x s t - evZPhi a.x.c0) * (evalPoly2 wx s' t' - evZPhi wx.c0) +
          (evalPoly2 a.y s t - evZPhi a.y.c0) * (evalPoly2 wy s' t' - evZPhi wy.c0)|
      ≤ |(evalPoly2 a.x s t - evZPhi a.x.c0) * (evalPoly2 wx s' t' - evZPhi wx.c0)| +
          |(evalPoly2 a.y s t - evZPhi a.y.c0) * (evalPoly2 wy s' t' - evZPhi wy.c0)| :=
        abs_add_le _ _
    _ = |evalPoly2 a.x s t - evZPhi a.x.c0| * |evalPoly2 wx s' t' - evZPhi wx.c0| +
          |evalPoly2 a.y s t - evZPhi a.y.c0| * |evalPoly2 wy s' t' - evZPhi wy.c0| := by
        rw [abs_mul, abs_mul]
    _ ≤ evZPhi (Poly2.l1Rest a.x) * evZPhi (Poly2.l1Rest wx) +
          evZPhi (Poly2.l1Rest a.y) * evZPhi (Poly2.l1Rest wy) := add_le_add hmulx hmuly

/-- `mkFTermZ` satisfies `FTerm.Bounds` for the `+d · z` contribution to `a · w`. -/
theorem mkFTermZ_bounds (a : PolyVec) (d : ℕ) (rz : Poly2) :
    FTerm.Bounds (mkFTermZ a (Poly2.l1Rest a.z) d rz)
      fun s t s' t' ↦ evalPoly2 a.z s t * ((d : ℝ) * evalPoly2 rz s' t') := by
  rw [mkFTermZ_eq]
  set wz := polyNorm (polyScaleDiff d 0 rz)
  refine ⟨evZPhi_zero, evZPhi_zero, ?_⟩
  intro s t s' t' hs ht hs' ht'
  have hwz : evalPoly2 wz s' t' = (d : ℝ) * evalPoly2 rz s' t' := by
    simp only [wz, evalPoly2_polyNorm, evalPoly2_polyScaleDiff, Nat.cast_zero, sub_zero]
  have hpst :
      evalPoly2 ⟨⟨0, 0, 0, 0⟩,
          ZPhi.norm (ZPhi.mul a.z.cs wz.c0),
          ZPhi.norm (ZPhi.mul a.z.ct wz.c0),
          ZPhi.norm (ZPhi.mul a.z.css wz.c0),
          ZPhi.norm (ZPhi.mul a.z.cst wz.c0),
          ZPhi.norm (ZPhi.mul a.z.ctt wz.c0)⟩ s t =
        (evalPoly2 a.z s t - evZPhi a.z.c0) * evZPhi wz.c0 := by
    simp only [evalPoly2_apply, evZPhi_zero, evZPhi_norm, evZPhi_mul]
    ring
  have hpstp :
      evalPoly2 ⟨⟨0, 0, 0, 0⟩,
          ZPhi.norm (ZPhi.mul a.z.c0 wz.cs),
          ZPhi.norm (ZPhi.mul a.z.c0 wz.ct),
          ZPhi.norm (ZPhi.mul a.z.c0 wz.css),
          ZPhi.norm (ZPhi.mul a.z.c0 wz.cst),
          ZPhi.norm (ZPhi.mul a.z.c0 wz.ctt)⟩ s' t' =
        evZPhi a.z.c0 * (evalPoly2 wz s' t' - evZPhi wz.c0) := by
    simp only [evalPoly2_apply, evZPhi_zero, evZPhi_norm, evZPhi_mul]
    ring
  have hconst : evZPhi (ZPhi.norm (ZPhi.mul a.z.c0 wz.c0)) = evZPhi a.z.c0 * evZPhi wz.c0 := by
    simp only [evZPhi_norm, evZPhi_mul]
  have hdiff :
      evalPoly2 a.z s t * ((d : ℝ) * evalPoly2 rz s' t') -
        (evZPhi (ZPhi.norm (ZPhi.mul a.z.c0 wz.c0)) +
          evalPoly2 ⟨⟨0, 0, 0, 0⟩,
            ZPhi.norm (ZPhi.mul a.z.cs wz.c0),
            ZPhi.norm (ZPhi.mul a.z.ct wz.c0),
            ZPhi.norm (ZPhi.mul a.z.css wz.c0),
            ZPhi.norm (ZPhi.mul a.z.cst wz.c0),
            ZPhi.norm (ZPhi.mul a.z.ctt wz.c0)⟩ s t +
          evalPoly2 ⟨⟨0, 0, 0, 0⟩,
            ZPhi.norm (ZPhi.mul a.z.c0 wz.cs),
            ZPhi.norm (ZPhi.mul a.z.c0 wz.ct),
            ZPhi.norm (ZPhi.mul a.z.c0 wz.css),
            ZPhi.norm (ZPhi.mul a.z.c0 wz.cst),
            ZPhi.norm (ZPhi.mul a.z.c0 wz.ctt)⟩ s' t') =
        (evalPoly2 a.z s t - evZPhi a.z.c0) * (evalPoly2 wz s' t' - evZPhi wz.c0) := by
    rw [← hwz, hconst, hpst, hpstp]
    ring
  rw [hdiff, evZPhi_norm, evZPhi_mul, abs_mul]
  have haz := evalPoly2_l1Rest_bound a.z hs ht
  have hwzB := evalPoly2_l1Rest_bound wz hs' ht'
  exact mul_le_mul haz hwzB (abs_nonneg _) (le_trans (abs_nonneg _) haz)

/-- `addFTerm` combines two `FTerm.Bounds` certificates by addition. -/
theorem addFTerm_bounds {f₁ f₂ : FTerm} {v₁ v₂ : ℝ → ℝ → ℝ → ℝ → ℝ}
    (h₁ : FTerm.Bounds f₁ v₁) (h₂ : FTerm.Bounds f₂ v₂) :
    FTerm.Bounds (addFTerm f₁ f₂) (fun s t s' t' ↦ v₁ s t s' t' + v₂ s t s' t') := by
  rcases h₁ with ⟨h1p, h1pp, h1b⟩
  rcases h₂ with ⟨h2p, h2pp, h2b⟩
  rw [addFTerm_eq]
  refine ⟨?_, ?_, ?_⟩
  · change evZPhi (ZPhi.add f₁.pst.c0 f₂.pst.c0) = 0
    rw [evZPhi_add, h1p, h2p, add_zero]
  · change evZPhi (ZPhi.add f₁.pstp.c0 f₂.pstp.c0) = 0
    rw [evZPhi_add, h1pp, h2pp, add_zero]
  · intro s t s' t' hs ht hs' ht'
    have hb1 := h1b s t s' t' hs ht hs' ht'
    have hb2 := h2b s t s' t' hs ht hs' ht'
    simp only [evZPhi_add, evalPoly2_polyAdd]
    have hsplit :
        v₁ s t s' t' + v₂ s t s' t' -
          (evZPhi f₁.const + evZPhi f₂.const + (evalPoly2 f₁.pst s t + evalPoly2 f₂.pst s t) +
            (evalPoly2 f₁.pstp s' t' + evalPoly2 f₂.pstp s' t')) =
          (v₁ s t s' t' - (evZPhi f₁.const + evalPoly2 f₁.pst s t + evalPoly2 f₁.pstp s' t')) +
            (v₂ s t s' t' -
              (evZPhi f₂.const + evalPoly2 f₂.pst s t + evalPoly2 f₂.pstp s' t')) := by ring
    rw [hsplit]
    exact le_trans (abs_add_le _ _) (add_le_add hb1 hb2)

/-- `subFTerm` combines two `FTerm.Bounds` certificates by subtraction. -/
theorem subFTerm_bounds {f₁ f₂ : FTerm} {v₁ v₂ : ℝ → ℝ → ℝ → ℝ → ℝ}
    (h₁ : FTerm.Bounds f₁ v₁) (h₂ : FTerm.Bounds f₂ v₂) :
    FTerm.Bounds (subFTerm f₁ f₂) (fun s t s' t' ↦ v₁ s t s' t' - v₂ s t s' t') := by
  rcases h₁ with ⟨h1p, h1pp, h1b⟩
  rcases h₂ with ⟨h2p, h2pp, h2b⟩
  rw [subFTerm_eq]
  refine ⟨?_, ?_, ?_⟩
  · change evZPhi (ZPhi.sub f₁.pst.c0 f₂.pst.c0) = 0
    rw [evZPhi_sub, h1p, h2p, sub_zero]
  · change evZPhi (ZPhi.sub f₁.pstp.c0 f₂.pstp.c0) = 0
    rw [evZPhi_sub, h1pp, h2pp, sub_zero]
  · intro s t s' t' hs ht hs' ht'
    have hb1 := h1b s t s' t' hs ht hs' ht'
    have hb2 := h2b s t s' t' hs ht hs' ht'
    simp only [evZPhi_sub, evZPhi_add, evalPoly2_polySub]
    have hsplit :
        v₁ s t s' t' - v₂ s t s' t' -
          (evZPhi f₁.const - evZPhi f₂.const + (evalPoly2 f₁.pst s t - evalPoly2 f₂.pst s t) +
            (evalPoly2 f₁.pstp s' t' - evalPoly2 f₂.pstp s' t')) =
          (v₁ s t s' t' - (evZPhi f₁.const + evalPoly2 f₁.pst s t + evalPoly2 f₁.pstp s' t')) -
            (v₂ s t s' t' -
              (evZPhi f₂.const + evalPoly2 f₂.pst s t + evalPoly2 f₂.pstp s' t')) := by ring
    rw [hsplit]
    exact le_trans (abs_sub _ _) (add_le_add hb1 hb2)

/-- Soundness of `checkFTermPair`: if `f₁` bounds `v₁`, `f₂` bounds `v₂`, and
`checkFTermPair f₁ f₂ = true`, then `v₂ < v₁` pointwise on `[-1, 1]^4`. -/
theorem checkFTermPair_sound {f₁ f₂ : FTerm} {v₁ v₂ : ℝ → ℝ → ℝ → ℝ → ℝ}
    (h₁ : FTerm.Bounds f₁ v₁) (h₂ : FTerm.Bounds f₂ v₂)
    (hc : checkFTermPair f₁ f₂ = true) :
    ∀ s t s' t' : ℝ, |s| ≤ 1 → |t| ≤ 1 → |s'| ≤ 1 → |t'| ≤ 1 →
      v₂ s t s' t' < v₁ s t s' t' := by
  intro s t s' t' hs ht hs' ht'
  rcases h₁ with ⟨h1p, h1pp, h1b⟩
  rcases h₂ with ⟨h2p, h2pp, h2b⟩
  have hb1 := abs_le.mp (h1b s t s' t' hs ht hs' ht')
  have hb2 := abs_le.mp (h2b s t s' t' hs ht hs' ht')
  rw [checkFTermPair_eq] at hc
  have hpos := evZPhi_pos hc
  rw [evZPhi_norm, evZPhi_sub, evZPhi_add, evZPhi_sub, evZPhi_add, evZPhi_add] at hpos
  have hpst := evalPoly2_minRest_le (polySub f₁.pst f₂.pst) hs ht
  have hpstp := evalPoly2_minRest_le (polySub f₁.pstp f₂.pstp) hs' ht'
  have hc0pst : evZPhi (polySub f₁.pst f₂.pst).c0 = 0 := by
    rw [polySub_eq]
    simp only [evZPhi_sub, h1p, h2p, sub_zero]
  have hc0pstp : evZPhi (polySub f₁.pstp f₂.pstp).c0 = 0 := by
    rw [polySub_eq]
    simp only [evZPhi_sub, h1pp, h2pp, sub_zero]
  rw [hc0pst, sub_zero, evalPoly2_polySub] at hpst
  rw [hc0pstp, sub_zero, evalPoly2_polySub] at hpstp
  linarith

private theorem checkPairR_eq (a1 a2 : PolyVec) (l1a1 l1a2 : ZPhi × ZPhi × ZPhi)
    (w1 w2 : Poly1Vec) :
    checkPairR a1 a2 l1a1 l1a2 w1 w2 =
      let const := ZPhi.sub
        (ZPhi.add (ZPhi.mul a1.x.c0 w1.x.c0)
          (ZPhi.add (ZPhi.mul a1.y.c0 w1.y.c0) (ZPhi.mul a1.z.c0 w1.z.c0)))
        (ZPhi.add (ZPhi.mul a2.x.c0 w2.x.c0)
          (ZPhi.add (ZPhi.mul a2.y.c0 w2.y.c0) (ZPhi.mul a2.z.c0 w2.z.c0)))
      let pst : Poly2 :=
        ⟨⟨0, 0, 0, 0⟩,
         ZPhi.sub
           (ZPhi.add (ZPhi.mul a1.x.cs w1.x.c0)
             (ZPhi.add (ZPhi.mul a1.y.cs w1.y.c0) (ZPhi.mul a1.z.cs w1.z.c0)))
           (ZPhi.add (ZPhi.mul a2.x.cs w2.x.c0)
             (ZPhi.add (ZPhi.mul a2.y.cs w2.y.c0) (ZPhi.mul a2.z.cs w2.z.c0))),
         ZPhi.sub
           (ZPhi.add (ZPhi.mul a1.x.ct w1.x.c0)
             (ZPhi.add (ZPhi.mul a1.y.ct w1.y.c0) (ZPhi.mul a1.z.ct w1.z.c0)))
           (ZPhi.add (ZPhi.mul a2.x.ct w2.x.c0)
             (ZPhi.add (ZPhi.mul a2.y.ct w2.y.c0) (ZPhi.mul a2.z.ct w2.z.c0))),
         ZPhi.sub
           (ZPhi.add (ZPhi.mul a1.x.css w1.x.c0)
             (ZPhi.add (ZPhi.mul a1.y.css w1.y.c0) (ZPhi.mul a1.z.css w1.z.c0)))
           (ZPhi.add (ZPhi.mul a2.x.css w2.x.c0)
             (ZPhi.add (ZPhi.mul a2.y.css w2.y.c0) (ZPhi.mul a2.z.css w2.z.c0))),
         ZPhi.sub
           (ZPhi.add (ZPhi.mul a1.x.cst w1.x.c0)
             (ZPhi.add (ZPhi.mul a1.y.cst w1.y.c0) (ZPhi.mul a1.z.cst w1.z.c0)))
           (ZPhi.add (ZPhi.mul a2.x.cst w2.x.c0)
             (ZPhi.add (ZPhi.mul a2.y.cst w2.y.c0) (ZPhi.mul a2.z.cst w2.z.c0))),
         ZPhi.sub
           (ZPhi.add (ZPhi.mul a1.x.ctt w1.x.c0)
             (ZPhi.add (ZPhi.mul a1.y.ctt w1.y.c0) (ZPhi.mul a1.z.ctt w1.z.c0)))
           (ZPhi.add (ZPhi.mul a2.x.ctt w2.x.c0)
             (ZPhi.add (ZPhi.mul a2.y.ctt w2.y.c0) (ZPhi.mul a2.z.ctt w2.z.c0)))⟩
      let ptau : Poly1 :=
        ⟨⟨0, 0, 0, 0⟩,
         ZPhi.sub
           (ZPhi.add (ZPhi.mul a1.x.c0 w1.x.c1)
             (ZPhi.add (ZPhi.mul a1.y.c0 w1.y.c1) (ZPhi.mul a1.z.c0 w1.z.c1)))
           (ZPhi.add (ZPhi.mul a2.x.c0 w2.x.c1)
             (ZPhi.add (ZPhi.mul a2.y.c0 w2.y.c1) (ZPhi.mul a2.z.c0 w2.z.c1))),
         ZPhi.sub
           (ZPhi.add (ZPhi.mul a1.x.c0 w1.x.c2)
             (ZPhi.add (ZPhi.mul a1.y.c0 w1.y.c2) (ZPhi.mul a1.z.c0 w1.z.c2)))
           (ZPhi.add (ZPhi.mul a2.x.c0 w2.x.c2)
             (ZPhi.add (ZPhi.mul a2.y.c0 w2.y.c2) (ZPhi.mul a2.z.c0 w2.z.c2)))⟩
      let cross :=
        ZPhi.add (ZPhi.mul l1a1.1 (Poly1.l1Rest w1.x))
        (ZPhi.add (ZPhi.mul l1a1.2.1 (Poly1.l1Rest w1.y))
        (ZPhi.add (ZPhi.mul l1a1.2.2 (Poly1.l1Rest w1.z))
        (ZPhi.add (ZPhi.mul l1a2.1 (Poly1.l1Rest w2.x))
        (ZPhi.add (ZPhi.mul l1a2.2.1 (Poly1.l1Rest w2.y))
                  (ZPhi.mul l1a2.2.2 (Poly1.l1Rest w2.z))))))
      let lb := ZPhi.sub (ZPhi.add const (ZPhi.add (Poly2.minRest pst) (Poly1.minRest ptau))) cross
      ZPhi.pos (ZPhi.norm lb) := rfl

/-- Soundness of `checkPairR`: if `checkPairR a1 a2 (l1Vec a1) (l1Vec a2) w1 w2 = true`, then
`dotProduct (evalPolyVec a2 s t) (evalPoly1Vec w2 τ) <`
`dotProduct (evalPolyVec a1 s t) (evalPoly1Vec w1 τ)` for all `|s|, |t|, |τ| ≤ 1`. -/
theorem checkPairR_sound (a1 a2 : PolyVec) (w1 w2 : Poly1Vec)
    (hc : checkPairR a1 a2 (l1Vec a1) (l1Vec a2) w1 w2 = true) :
    ∀ s t τ : ℝ, |s| ≤ 1 → |t| ≤ 1 → |τ| ≤ 1 →
      dotProduct (evalPolyVec a2 s t) (evalPoly1Vec w2 τ) <
        dotProduct (evalPolyVec a1 s t) (evalPoly1Vec w1 τ) := by
  intro s t τ hs ht hτ
  rw [checkPairR_eq] at hc
  have hpos := evZPhi_pos hc
  rw [evZPhi_norm] at hpos
  set const := ZPhi.sub
    (ZPhi.add (ZPhi.mul a1.x.c0 w1.x.c0)
      (ZPhi.add (ZPhi.mul a1.y.c0 w1.y.c0) (ZPhi.mul a1.z.c0 w1.z.c0)))
    (ZPhi.add (ZPhi.mul a2.x.c0 w2.x.c0)
      (ZPhi.add (ZPhi.mul a2.y.c0 w2.y.c0) (ZPhi.mul a2.z.c0 w2.z.c0)))
  set pst : Poly2 :=
    ⟨⟨0, 0, 0, 0⟩,
     ZPhi.sub
       (ZPhi.add (ZPhi.mul a1.x.cs w1.x.c0)
         (ZPhi.add (ZPhi.mul a1.y.cs w1.y.c0) (ZPhi.mul a1.z.cs w1.z.c0)))
       (ZPhi.add (ZPhi.mul a2.x.cs w2.x.c0)
         (ZPhi.add (ZPhi.mul a2.y.cs w2.y.c0) (ZPhi.mul a2.z.cs w2.z.c0))),
     ZPhi.sub
       (ZPhi.add (ZPhi.mul a1.x.ct w1.x.c0)
         (ZPhi.add (ZPhi.mul a1.y.ct w1.y.c0) (ZPhi.mul a1.z.ct w1.z.c0)))
       (ZPhi.add (ZPhi.mul a2.x.ct w2.x.c0)
         (ZPhi.add (ZPhi.mul a2.y.ct w2.y.c0) (ZPhi.mul a2.z.ct w2.z.c0))),
     ZPhi.sub
       (ZPhi.add (ZPhi.mul a1.x.css w1.x.c0)
         (ZPhi.add (ZPhi.mul a1.y.css w1.y.c0) (ZPhi.mul a1.z.css w1.z.c0)))
       (ZPhi.add (ZPhi.mul a2.x.css w2.x.c0)
         (ZPhi.add (ZPhi.mul a2.y.css w2.y.c0) (ZPhi.mul a2.z.css w2.z.c0))),
     ZPhi.sub
       (ZPhi.add (ZPhi.mul a1.x.cst w1.x.c0)
         (ZPhi.add (ZPhi.mul a1.y.cst w1.y.c0) (ZPhi.mul a1.z.cst w1.z.c0)))
       (ZPhi.add (ZPhi.mul a2.x.cst w2.x.c0)
         (ZPhi.add (ZPhi.mul a2.y.cst w2.y.c0) (ZPhi.mul a2.z.cst w2.z.c0))),
     ZPhi.sub
       (ZPhi.add (ZPhi.mul a1.x.ctt w1.x.c0)
         (ZPhi.add (ZPhi.mul a1.y.ctt w1.y.c0) (ZPhi.mul a1.z.ctt w1.z.c0)))
       (ZPhi.add (ZPhi.mul a2.x.ctt w2.x.c0)
         (ZPhi.add (ZPhi.mul a2.y.ctt w2.y.c0) (ZPhi.mul a2.z.ctt w2.z.c0)))⟩
  set ptau : Poly1 :=
    ⟨⟨0, 0, 0, 0⟩,
     ZPhi.sub
       (ZPhi.add (ZPhi.mul a1.x.c0 w1.x.c1)
         (ZPhi.add (ZPhi.mul a1.y.c0 w1.y.c1) (ZPhi.mul a1.z.c0 w1.z.c1)))
       (ZPhi.add (ZPhi.mul a2.x.c0 w2.x.c1)
         (ZPhi.add (ZPhi.mul a2.y.c0 w2.y.c1) (ZPhi.mul a2.z.c0 w2.z.c1))),
     ZPhi.sub
       (ZPhi.add (ZPhi.mul a1.x.c0 w1.x.c2)
         (ZPhi.add (ZPhi.mul a1.y.c0 w1.y.c2) (ZPhi.mul a1.z.c0 w1.z.c2)))
       (ZPhi.add (ZPhi.mul a2.x.c0 w2.x.c2)
         (ZPhi.add (ZPhi.mul a2.y.c0 w2.y.c2) (ZPhi.mul a2.z.c0 w2.z.c2)))⟩
  set cross :=
    ZPhi.add (ZPhi.mul (l1Vec a1).1 (Poly1.l1Rest w1.x))
    (ZPhi.add (ZPhi.mul (l1Vec a1).2.1 (Poly1.l1Rest w1.y))
    (ZPhi.add (ZPhi.mul (l1Vec a1).2.2 (Poly1.l1Rest w1.z))
    (ZPhi.add (ZPhi.mul (l1Vec a2).1 (Poly1.l1Rest w2.x))
    (ZPhi.add (ZPhi.mul (l1Vec a2).2.1 (Poly1.l1Rest w2.y))
              (ZPhi.mul (l1Vec a2).2.2 (Poly1.l1Rest w2.z))))))
  have hpst := evalPoly2_minRest_le pst hs ht
  have hptau := evalPoly1_minRest_le ptau hτ
  have hc0pst : evZPhi pst.c0 = 0 := evZPhi_zero
  have hc0ptau : evZPhi ptau.c0 = 0 := evZPhi_zero
  rw [hc0pst, sub_zero] at hpst
  rw [hc0ptau, sub_zero] at hptau
  have ha1x := evalPoly2_l1Rest_bound a1.x hs ht
  have ha1y := evalPoly2_l1Rest_bound a1.y hs ht
  have ha1z := evalPoly2_l1Rest_bound a1.z hs ht
  have ha2x := evalPoly2_l1Rest_bound a2.x hs ht
  have ha2y := evalPoly2_l1Rest_bound a2.y hs ht
  have ha2z := evalPoly2_l1Rest_bound a2.z hs ht
  have hw1x := evalPoly1_l1Rest_bound w1.x hτ
  have hw1y := evalPoly1_l1Rest_bound w1.y hτ
  have hw1z := evalPoly1_l1Rest_bound w1.z hτ
  have hw2x := evalPoly1_l1Rest_bound w2.x hτ
  have hw2y := evalPoly1_l1Rest_bound w2.y hτ
  have hw2z := evalPoly1_l1Rest_bound w2.z hτ
  have hprod (u v A B : ℝ) (hu : |u| ≤ A) (hv : |v| ≤ B) : -(A * B) ≤ u * v ∧ u * v ≤ A * B := by
    have h : |u * v| ≤ A * B := by
      rw [abs_mul]
      exact mul_le_mul hu hv (abs_nonneg v) (le_trans (abs_nonneg u) hu)
    exact abs_le.mp h
  have hp1x := hprod _ _ _ _ ha1x hw1x
  have hp1y := hprod _ _ _ _ ha1y hw1y
  have hp1z := hprod _ _ _ _ ha1z hw1z
  have hp2x := hprod _ _ _ _ ha2x hw2x
  have hp2y := hprod _ _ _ _ ha2y hw2y
  have hp2z := hprod _ _ _ _ ha2z hw2z
  have hcross_eq :
      evZPhi cross =
        evZPhi (Poly2.l1Rest a1.x) * evZPhi (Poly1.l1Rest w1.x) +
        evZPhi (Poly2.l1Rest a1.y) * evZPhi (Poly1.l1Rest w1.y) +
        evZPhi (Poly2.l1Rest a1.z) * evZPhi (Poly1.l1Rest w1.z) +
        evZPhi (Poly2.l1Rest a2.x) * evZPhi (Poly1.l1Rest w2.x) +
        evZPhi (Poly2.l1Rest a2.y) * evZPhi (Poly1.l1Rest w2.y) +
        evZPhi (Poly2.l1Rest a2.z) * evZPhi (Poly1.l1Rest w2.z) := by
    have hl1 : ∀ v : PolyVec,
        l1Vec v = (Poly2.l1Rest v.x, Poly2.l1Rest v.y, Poly2.l1Rest v.z) := fun _ ↦ rfl
    simp only [cross, hl1, evZPhi_add, evZPhi_mul]
    ring
  have hdot :
      dotProduct (evalPolyVec a1 s t) (evalPoly1Vec w1 τ) -
        dotProduct (evalPolyVec a2 s t) (evalPoly1Vec w2 τ) =
      evZPhi const + evalPoly2 pst s t + evalPoly1 ptau τ +
        ((evalPoly2 a1.x s t - evZPhi a1.x.c0) * (evalPoly1 w1.x τ - evZPhi w1.x.c0) +
         (evalPoly2 a1.y s t - evZPhi a1.y.c0) * (evalPoly1 w1.y τ - evZPhi w1.y.c0) +
         (evalPoly2 a1.z s t - evZPhi a1.z.c0) * (evalPoly1 w1.z τ - evZPhi w1.z.c0) -
         (evalPoly2 a2.x s t - evZPhi a2.x.c0) * (evalPoly1 w2.x τ - evZPhi w2.x.c0) -
         (evalPoly2 a2.y s t - evZPhi a2.y.c0) * (evalPoly1 w2.y τ - evZPhi w2.y.c0) -
         (evalPoly2 a2.z s t - evZPhi a2.z.c0) * (evalPoly1 w2.z τ - evZPhi w2.z.c0)) := by
    simp only [dotProduct, Fin.sum_univ_three, evalPolyVec_apply, evalPoly1Vec_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    simp only [const, pst, ptau, evalPoly2_apply, evalPoly1_apply, evZPhi_zero, evZPhi_sub,
      evZPhi_add, evZPhi_mul]
    ring
  rw [evZPhi_sub, evZPhi_add, evZPhi_add, hcross_eq] at hpos
  linarith

end Papers.arxiv_2611_11577
