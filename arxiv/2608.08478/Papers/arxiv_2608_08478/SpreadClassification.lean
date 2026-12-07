module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jitendra Prajapati, "A counterexample to
   the Etzion-Silberstein conjecture", arXiv:2608.08478 (v2), https://arxiv.org/abs/2608.08478v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_08478.Defs
import Papers.arxiv_2608_08478.SpreadData
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases

/-!
# Classification of Binary `[4 × 4, 4, 4]` Spread Codes

This module proves unconditionally under standard Lean axioms that the three explicit binary
`[4 × 4, 4, 4]` spread-code representatives `spreadField`, `spreadII`, and `spreadIII` are indeed
spread codes, and that every binary `[4 × 4, 4, 4]` spread code is left--right equivalent to one
of these three representatives.

## Main declarations

* `Papers.arxiv_2608_08478.isSpreadCode4_spreadField`: `spreadField` is a binary
  `[4 × 4, 4, 4]` spread code.
* `Papers.arxiv_2608_08478.isSpreadCode4_spreadII`: `spreadII` is a binary `[4 × 4, 4, 4]`
  spread code.
* `Papers.arxiv_2608_08478.isSpreadCode4_spreadIII`: `spreadIII` is a binary `[4 × 4, 4, 4]`
  spread code.
* `Papers.arxiv_2608_08478.exists_lrEquiv_three_spreads`: every binary `[4 × 4, 4, 4]` spread
  code is left--right equivalent to `spreadField`, `spreadII`, or `spreadIII`.

## Source correspondence

* `main.tex` (`arXiv:2608.08478v2`), Section 4 (lines 207--234),
  proving the classification of binary `[4 × 4, 4, 4]` spread codes (cited from de la Cruz,
  Kiermaier, Wassermann, and Willems 2016, Example 1(b)) unconditionally from first principles.

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2608_08478

/-! ### 1. Bridge Between `Vec4`/`BMat4` and `ZMod 2` Matrices -/

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private def b2z (b : Bool) : ZMod 2 := if b then 1 else 0

private def z2b (x : ZMod 2) : Bool := decide (x = 1)

private lemma b2z_xor (a b : Bool) : b2z (a ^^ b) = b2z a + b2z b := by
  cases a <;> cases b <;> decide

private lemma b2z_z2b (x : ZMod 2) : b2z (z2b x) = x := by
  rcases zmod2_cases x with rfl | rfl <;> decide

private lemma z2b_b2z (b : Bool) : z2b (b2z b) = b := by
  cases b <;> decide

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  rcases zmod2_cases x with rfl | rfl <;> decide

private lemma zmod2_add_eq_zero_iff (x y : ZMod 2) : x + y = 0 ↔ x = y := by
  rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases y with rfl | rfl <;> decide

private lemma zmod2_vec_add_self {n : ℕ} (v : Fin n → ZMod 2) : v + v = 0 := by
  ext i; exact zmod2_add_self (v i)

private def Vec4.toVec (v : Vec4) : Fin 4 → ZMod 2 :=
  ![b2z v.b0, b2z v.b1, b2z v.b2, b2z v.b3]

private def Vec4.ofVec (v : Fin 4 → ZMod 2) : Vec4 :=
  ⟨z2b (v 0), z2b (v 1), z2b (v 2), z2b (v 3)⟩

private lemma Vec4.toVec_ofVec (v : Fin 4 → ZMod 2) : (Vec4.ofVec v).toVec = v := by
  ext i
  fin_cases i <;> simp [Vec4.toVec, Vec4.ofVec, b2z_z2b]

private lemma Vec4.ofVec_toVec (v : Vec4) : Vec4.ofVec v.toVec = v := by
  rcases v with ⟨b0, b1, b2, b3⟩
  simp [Vec4.ofVec, Vec4.toVec, z2b_b2z]

private lemma Vec4.toVec_injective : Function.Injective Vec4.toVec :=
  Function.LeftInverse.injective Vec4.ofVec_toVec

private lemma Vec4.toVec_zero : Vec4.zero.toVec = 0 := by
  ext i; fin_cases i <;> simp [Vec4.toVec, b2z]

private lemma Vec4.toVec_e0 : Vec4.e0.toVec = Pi.single 0 1 := by
  ext i; fin_cases i <;> simp [Vec4.toVec, b2z]

private lemma Vec4.toVec_e1 : Vec4.e1.toVec = Pi.single 1 1 := by
  ext i; fin_cases i <;> simp [Vec4.toVec, b2z]

private lemma Vec4.toVec_e2 : Vec4.e2.toVec = Pi.single 2 1 := by
  ext i; fin_cases i <;> simp [Vec4.toVec, b2z]

private lemma Vec4.toVec_e3 : Vec4.e3.toVec = Pi.single 3 1 := by
  ext i; fin_cases i <;> simp [Vec4.toVec, b2z]

private lemma Vec4.toVec_xor (u v : Vec4) : (u.xor v).toVec = u.toVec + v.toVec := by
  ext i
  fin_cases i <;> simp [Vec4.toVec, b2z_xor]

private lemma Vec4.xor_eq_zero_iff (u v : Vec4) : u.xor v = Vec4.zero ↔ u = v := by
  rw [← Vec4.toVec_injective.eq_iff, ← Vec4.toVec_injective.eq_iff,
    Vec4.toVec_xor, Vec4.toVec_zero]
  constructor
  · intro h; ext i; exact (zmod2_add_eq_zero_iff _ _).mp (congr_fun h i)
  · intro h; rw [h]; exact zmod2_vec_add_self _

private def BMat4.col (A : BMat4) : Fin 4 → Vec4 :=
  ![A.c0, A.c1, A.c2, A.c3]

private def BMat4.toMat (A : BMat4) : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  Matrix.of fun i j ↦ (A.col j).toVec i

private def BMat4.ofMat (M : Matrix (Fin 4) (Fin 4) (ZMod 2)) : BMat4 :=
  ⟨Vec4.ofVec (fun i ↦ M i 0), Vec4.ofVec (fun i ↦ M i 1),
   Vec4.ofVec (fun i ↦ M i 2), Vec4.ofVec (fun i ↦ M i 3)⟩

private lemma BMat4.toMat_ofMat (M : Matrix (Fin 4) (Fin 4) (ZMod 2)) :
    (BMat4.ofMat M).toMat = M := by
  ext i j
  fin_cases j <;> simp [BMat4.toMat, BMat4.col, BMat4.ofMat, Vec4.toVec_ofVec]

private lemma BMat4.toMat_id : BMat4.id.toMat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [BMat4.toMat, BMat4.col, Vec4.toVec, b2z]

private lemma BMat4.toMat_xor (A B : BMat4) : (A.xor B).toMat = A.toMat + B.toMat := by
  ext i j
  fin_cases j <;> simp [BMat4.toMat, BMat4.col, Vec4.toVec_xor]

private lemma BMat4.toVec_mulVec (A : BMat4) (v : Vec4) :
    (A.mulVec v).toVec = A.toMat *ᵥ v.toVec := by
  ext i
  rw [BMat4.mulVec_def]
  simp only [Vec4.toVec_xor, Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
    BMat4.toMat, Matrix.of_apply, BMat4.col, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  have hcond : ∀ (b : Bool) (c : Vec4),
      (if b = true then c else Vec4.zero).toVec i = c.toVec i * b2z b := by
    intro b c; cases b <;> simp [b2z, Vec4.toVec_zero]
  rw [hcond, hcond, hcond, hcond]
  simp only [Vec4.toVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma BMat4.toMat_mul (A B : BMat4) : (A.mul B).toMat = A.toMat * B.toMat := by
  ext i j
  have hcol : ∀ k : Fin 4, (A.mul B).toMat i k = (A.toMat *ᵥ (B.col k).toVec) i := fun k ↦ by
    fin_cases k <;> simp [BMat4.toMat, BMat4.col, BMat4.toVec_mulVec]
  rw [hcol j]
  simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, BMat4.toMat]

private lemma BMat4.toMat_ofUInt16 (w : UInt16) :
    (BMat4.ofUInt16 w).toMat = matOfUInt16 w := by
  ext i j
  rw [BMat4.toMat, Matrix.of_apply, BMat4.ofUInt16_def, matOfUInt16_apply]
  fin_cases i <;> fin_cases j <;> simp [BMat4.col, Vec4.toVec, b2z]

private lemma isUnit_det_iff_forall_mulVec_ne_zero (M : Matrix (Fin 4) (Fin 4) (ZMod 2)) :
    IsUnit M.det ↔ ∀ v : Fin 4 → ZMod 2, v ≠ 0 → M *ᵥ v ≠ 0 := by
  constructor
  · intro hdet v hv hMv
    apply hv
    have h1 : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hdet
    calc v = (1 : Matrix (Fin 4) (Fin 4) (ZMod 2)) *ᵥ v := by simp
      _ = (M⁻¹ * M) *ᵥ v := by rw [h1]
      _ = M⁻¹ *ᵥ (M *ᵥ v) := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by simp [hMv]
  · intro hinj0
    have hinj : Function.Injective M.mulVecLin := by
      intro u v huv
      by_contra hne
      have hsub : u - v ≠ 0 := sub_ne_zero.mpr hne
      have h0 : M *ᵥ (u - v) = 0 := by
        simpa [Matrix.mulVecLin_apply, Matrix.mulVec_sub, sub_eq_zero] using huv
      exact hinj0 (u - v) hsub h0
    have hbij : Function.Bijective M.mulVecLin :=
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    let e := LinearEquiv.ofBijective M.mulVecLin hbij
    let N : Matrix (Fin 4) (Fin 4) (ZMod 2) := Matrix.of fun i j ↦ e.symm (Pi.single j 1) i
    have hMN : M * N = 1 := by
      ext i j
      have hcol : M *ᵥ (fun k ↦ N k j) = Pi.single j 1 := e.apply_symm_apply (Pi.single j 1)
      have hi := congr_fun hcol i
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply, Pi.single_apply,
        eq_comm] using hi
    have hdet : M.det * N.det = 1 := by rw [← Matrix.det_mul, hMN, Matrix.det_one]
    exact isUnit_iff_exists_inv.mpr ⟨N.det, hdet⟩

private lemma BMat4.isInv_iff_forall_mulVec (A : BMat4) :
    A.isInv = true ↔ ∀ v : Vec4, v ≠ Vec4.zero → A.mulVec v ≠ Vec4.zero := by
  have hne : ∀ u w : Vec4, (u != w) = true ↔ u.toVec + w.toVec ≠ 0 := fun u w ↦ by
    rw [bne_iff_ne, ne_eq, ← Vec4.xor_eq_zero_iff, ← ne_eq, ← Vec4.toVec_injective.ne_iff,
      Vec4.toVec_xor, Vec4.toVec_zero]
  have hne0 : ∀ u : Vec4, (u != Vec4.zero) = true ↔ u.toVec ≠ 0 := fun u ↦ by
    rw [bne_iff_ne, ← Vec4.toVec_injective.ne_iff, Vec4.toVec_zero]
  have hmv : ∀ b0 b1 b2 b3 : Bool, (A.mulVec ⟨b0, b1, b2, b3⟩).toVec =
      (if b0 then A.c0.toVec else 0) + (if b1 then A.c1.toVec else 0) +
      (if b2 then A.c2.toVec else 0) + (if b3 then A.c3.toVec else 0) := by
    intro b0 b1 b2 b3
    rw [BMat4.mulVec_def]
    simp only [Vec4.toVec_xor, apply_ite Vec4.toVec, Vec4.toVec_zero, add_assoc]
  rw [BMat4.isInv_def, BMat4.ok1_def, BMat4.ok2_def, BMat4.ok3_def]
  simp only [Bool.and_eq_true, and_assoc, hne0, hne, Vec4.toVec_xor]
  constructor
  · rintro ⟨hc0, hc1, h10, hc2, h20, h21, h201,
      hc3, h30, h31, h301, h32, h302, h312, h3012⟩ v hv
    rcases v with ⟨b0, b1, b2, b3⟩
    rw [← Vec4.toVec_injective.ne_iff, Vec4.toVec_zero, hmv]
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3
    · exfalso; apply hv; apply Vec4.toVec_injective
      ext i; fin_cases i <;> simp [Vec4.toVec, b2z]
    · simpa using hc3
    · simpa using hc2
    · simpa [add_comm] using h32
    · simpa using hc1
    · simpa [add_comm] using h31
    · simpa [add_comm] using h21
    · simpa [add_comm, add_left_comm, add_assoc] using h312
    · simpa using hc0
    · simpa [add_comm] using h30
    · simpa [add_comm] using h20
    · simpa [add_comm, add_left_comm, add_assoc] using h302
    · simpa [add_comm] using h10
    · simpa [add_comm, add_left_comm, add_assoc] using h301
    · simpa [add_comm, add_left_comm, add_assoc] using h201
    · simpa [add_comm, add_left_comm, add_assoc] using h3012
  · intro hall
    have hv : ∀ b0 b1 b2 b3 : Bool, (b0 = true ∨ b1 = true ∨ b2 = true ∨ b3 = true) →
        (if b0 then A.c0.toVec else 0) + (if b1 then A.c1.toVec else 0) +
        (if b2 then A.c2.toVec else 0) + (if b3 then A.c3.toVec else 0) ≠ 0 := by
      intro b0 b1 b2 b3 hb
      rw [← hmv, ← Vec4.toVec_zero, Vec4.toVec_injective.ne_iff]
      refine hall ⟨b0, b1, b2, b3⟩ fun h ↦ ?_
      rcases hb with rfl | rfl | rfl | rfl
      · have := congrArg Vec4.b0 h; simp at this
      · have := congrArg Vec4.b1 h; simp at this
      · have := congrArg Vec4.b2 h; simp at this
      · have := congrArg Vec4.b3 h; simp at this
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using hv true false false false (by simp)
    · simpa using hv false true false false (by simp)
    · simpa [add_comm] using hv true true false false (by simp)
    · simpa using hv false false true false (by simp)
    · simpa [add_comm] using hv true false true false (by simp)
    · simpa [add_comm] using hv false true true false (by simp)
    · simpa [add_comm, add_left_comm, add_assoc] using hv true true true false (by simp)
    · simpa using hv false false false true (by simp)
    · simpa [add_comm] using hv true false false true (by simp)
    · simpa [add_comm] using hv false true false true (by simp)
    · simpa [add_comm, add_left_comm, add_assoc] using hv true true false true (by simp)
    · simpa [add_comm] using hv false false true true (by simp)
    · simpa [add_comm, add_left_comm, add_assoc] using hv true false true true (by simp)
    · simpa [add_comm, add_left_comm, add_assoc] using hv false true true true (by simp)
    · simpa [add_comm, add_left_comm, add_assoc] using hv true true true true (by simp)

private lemma BMat4.isInv_iff (A : BMat4) : A.isInv = true ↔ IsUnit A.toMat.det := by
  rw [BMat4.isInv_iff_forall_mulVec, isUnit_det_iff_forall_mulVec_ne_zero]
  constructor
  · intro h v hv
    have hv' : Vec4.ofVec v ≠ Vec4.zero := fun heq ↦
      hv (by rw [← Vec4.toVec_ofVec v, heq, Vec4.toVec_zero])
    have hmul := h (Vec4.ofVec v) hv'
    intro h0
    apply hmul
    apply Vec4.toVec_injective
    rw [BMat4.toVec_mulVec, Vec4.toVec_ofVec, Vec4.toVec_zero, h0]
  · intro h v hv h0
    have hv' : v.toVec ≠ 0 := fun heq ↦
      hv (Vec4.toVec_injective (heq.trans Vec4.toVec_zero.symm))
    apply h v.toVec hv'
    rw [← BMat4.toVec_mulVec, h0, Vec4.toVec_zero]

/-! ### 2. Verification of the Three Reference Spread Codes -/

private def refSpread : Fin 3 → Submodule (ZMod 2) (Matrix (Fin 4) (Fin 4) (ZMod 2))
  | ⟨0, _⟩ => spreadField
  | ⟨1, _⟩ => spreadII
  | ⟨2, _⟩ => spreadIII

private lemma refSpread_eq_span (cls : Fin 3) :
    refSpread cls =
      Submodule.span (ZMod 2) (Set.range fun i : Fin 4 ↦ (spreadBasisMat cls i).toMat) := by
  have hEq := spreadBasisMat_eq_ofUInt16
  fin_cases cls
  · change spreadField = _
    rw [spreadField_def]
    congr 1; ext M
    simp only [Set.mem_range]
    refine exists_congr fun i ↦ ?_
    fin_cases i <;> simp [hEq, BMat4.toMat_ofUInt16]
  · change spreadII = _
    rw [spreadII_def]
    congr 1; ext M
    simp only [Set.mem_range]
    refine exists_congr fun i ↦ ?_
    fin_cases i <;> simp [hEq, BMat4.toMat_ofUInt16]
  · change spreadIII = _
    rw [spreadIII_def]
    congr 1; ext M
    simp only [Set.mem_range]
    refine exists_congr fun i ↦ ?_
    fin_cases i <;> simp [hEq, BMat4.toMat_ofUInt16]

private lemma toMat_zero_bmat :
    (⟨Vec4.zero, Vec4.zero, Vec4.zero, Vec4.zero⟩ : BMat4).toMat = 0 := by
  ext i j; fin_cases j <;> simp [BMat4.toMat, BMat4.col, Vec4.toVec_zero]

private lemma sum_spreadBasisMat_eq_spreadComb (cls : Fin 3) (c : Fin 4 → ZMod 2) :
    (∑ i : Fin 4, c i • (spreadBasisMat cls i).toMat) =
      (spreadComb cls (z2b (c 0)) (z2b (c 1)) (z2b (c 2)) (z2b (c 3))).toMat := by
  rw [Fin.sum_univ_four, spreadComb_def, BMat4.toMat_xor, BMat4.toMat_xor, BMat4.toMat_xor]
  have hterm : ∀ (x : ZMod 2) (M : BMat4),
      x • M.toMat =
        (if z2b x = true then M else ⟨Vec4.zero, Vec4.zero, Vec4.zero, Vec4.zero⟩).toMat := by
    intro x M
    rcases zmod2_cases x with rfl | rfl
    · simp [z2b, toMat_zero_bmat]
    · simp [z2b]
  simp only [hterm, add_assoc]

private lemma isSpreadCode4_refSpread (cls : Fin 3) : IsSpreadCode4 (refSpread cls) := by
  rw [isSpreadCode4_iff, refSpread_eq_span cls]
  have hcomb_inv : ∀ c : Fin 4 → ZMod 2, c ≠ 0 →
      IsUnit (∑ i : Fin 4, c i • (spreadBasisMat cls i).toMat).det := by
    intro c hc
    rw [sum_spreadBasisMat_eq_spreadComb, ← BMat4.isInv_iff]
    refine spreadBasis_all_inv cls _ _ _ _ ?_
    by_contra hfalse
    have h0 : z2b (c 0) = false ∧ z2b (c 1) = false ∧ z2b (c 2) = false ∧ z2b (c 3) = false := by
      cases h0' : z2b (c 0) <;> cases h1' : z2b (c 1) <;>
        cases h2' : z2b (c 2) <;> cases h3' : z2b (c 3) <;> simp_all
    apply hc
    ext i
    fin_cases i
    · change c 0 = 0; rw [← b2z_z2b (c 0), h0.1]; rfl
    · change c 1 = 0; rw [← b2z_z2b (c 1), h0.2.1]; rfl
    · change c 2 = 0; rw [← b2z_z2b (c 2), h0.2.2.1]; rfl
    · change c 3 = 0; rw [← b2z_z2b (c 3), h0.2.2.2]; rfl
  have hli : LinearIndependent (ZMod 2) (fun i : Fin 4 ↦ (spreadBasisMat cls i).toMat) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne
    have hc_ne : c ≠ 0 := fun h0 ↦ hne fun i ↦ by rw [h0]; rfl
    have hunit := hcomb_inv c hc_ne
    rw [hc, Matrix.det_zero] at hunit
    exact not_isUnit_zero hunit
  refine ⟨?_, ?_⟩
  · rw [finrank_span_eq_card hli, Fintype.card_fin]
  · intro A hA hA0
    rw [Submodule.mem_span_range_iff_exists_fun] at hA
    rcases hA with ⟨c, rfl⟩
    refine hcomb_inv c fun hc ↦ hA0 ?_
    simp [hc]

/-- The field-class code `spreadField` is a binary `[4 × 4, 4, 4]` spread code. -/
theorem isSpreadCode4_spreadField : IsSpreadCode4 spreadField :=
  isSpreadCode4_refSpread 0

/-- The class II code `spreadII` is a binary `[4 × 4, 4, 4]` spread code. -/
theorem isSpreadCode4_spreadII : IsSpreadCode4 spreadII :=
  isSpreadCode4_refSpread 1

/-- The class III code `spreadIII` is a binary `[4 × 4, 4, 4]` spread code. -/
theorem isSpreadCode4_spreadIII : IsSpreadCode4 spreadIII :=
  isSpreadCode4_refSpread 2

private lemma mem_refSpread_of_memSpreadSpan {cls : Fin 3} {M : BMat4}
    (h : memSpreadSpan cls M = true) : M.toMat ∈ refSpread cls := by
  rw [memSpreadSpan_eq_true_iff] at h
  rcases h with ⟨a0, a1, a2, a3, rfl⟩
  rw [refSpread_eq_span cls, Submodule.mem_span_range_iff_exists_fun]
  refine ⟨![b2z a0, b2z a1, b2z a2, b2z a3], ?_⟩
  rw [sum_spreadBasisMat_eq_spreadComb]
  simp [z2b_b2z]

/-! ### 3. Normalization and Three-Representative Conjugacy Reduction -/

private noncomputable def glOfIsUnitDet {M : Matrix (Fin 4) (Fin 4) (ZMod 2)} (h : IsUnit M.det) :
    Matrix.GeneralLinearGroup (Fin 4) (ZMod 2) :=
  Matrix.nonsingInvUnit M h

private lemma glOfIsUnitDet_val {M : Matrix (Fin 4) (Fin 4) (ZMod 2)} (h : IsUnit M.det) :
    (glOfIsUnitDet h).1 = M := rfl

private lemma isSpreadCode4_of_lrEquiv
    {S₁ S₂ : Submodule (ZMod 2) (Matrix (Fin 4) (Fin 4) (ZMod 2))}
    (hEq : LREquiv S₁ S₂) (hS₁ : IsSpreadCode4 S₁) : IsSpreadCode4 S₂ := by
  rw [lrEquiv_iff] at hEq
  rcases hEq with ⟨gL, gR, rfl⟩
  rw [isSpreadCode4_iff] at hS₁ ⊢
  refine ⟨by rw [LinearEquiv.finrank_map_eq, hS₁.1], ?_⟩
  rintro _ ⟨M, hM, rfl⟩ hne
  simp only [LinearEquiv.coe_coe, lrAction_apply]
  have hM0 : M ≠ 0 := fun h0 ↦ hne (by simp [h0])
  rw [Matrix.det_mul, Matrix.det_mul]
  exact ((Matrix.isUnit_iff_isUnit_det gL.1).mp gL.isUnit).mul (hS₁.2 M hM hM0) |>.mul
    ((Matrix.isUnit_iff_isUnit_det gR.1).mp gR.isUnit)

private lemma exists_lrEquiv_one_mem
    {S : Submodule (ZMod 2) (Matrix (Fin 4) (Fin 4) (ZMod 2))} (hS : IsSpreadCode4 S) :
    ∃ S₁ : Submodule (ZMod 2) (Matrix (Fin 4) (Fin 4) (ZMod 2)),
      LREquiv S S₁ ∧ IsSpreadCode4 S₁ ∧ (1 : Matrix (Fin 4) (Fin 4) (ZMod 2)) ∈ S₁ := by
  have hne : S ≠ ⊥ := by
    intro hbot
    have hdim := ((isSpreadCode4_iff S).mp hS).1
    rw [hbot, finrank_bot] at hdim
    omega
  obtain ⟨S₀, hS₀, hS₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  let g₀ := glOfIsUnitDet (((isSpreadCode4_iff S).mp hS).2 S₀ hS₀ hS₀_ne)
  let S₁ := S.map (lrAction g₀⁻¹ 1).toLinearMap
  have hEq : LREquiv S S₁ := (lrEquiv_iff S S₁).mpr ⟨g₀⁻¹, 1, rfl⟩
  refine ⟨S₁, hEq, isSpreadCode4_of_lrEquiv hEq hS, ?_⟩
  refine ⟨S₀, hS₀, ?_⟩
  simp only [LinearEquiv.coe_coe, lrAction_apply, Units.val_one, Matrix.mul_one]
  exact Units.inv_mul g₀

private lemma exists_nonscalar_mem
    {S : Submodule (ZMod 2) (Matrix (Fin 4) (Fin 4) (ZMod 2))} (hS : IsSpreadCode4 S) :
    ∃ A ∈ S, A ≠ 0 ∧ A ≠ 1 := by
  have hnotle : ¬ S ≤ Submodule.span (ZMod 2) {(1 : Matrix (Fin 4) (Fin 4) (ZMod 2))} := by
    intro hle
    have h1 := Submodule.finrank_mono hle
    have h2 : Module.finrank (ZMod 2)
        (Submodule.span (ZMod 2) {(1 : Matrix (Fin 4) (Fin 4) (ZMod 2))}) ≤ 1 :=
      (finrank_span_le_card _).trans (by simp)
    have hdim := ((isSpreadCode4_iff S).mp hS).1
    omega
  rw [IsConcreteLE.not_le_iff_exists] at hnotle
  rcases hnotle with ⟨A, hA, hAnot⟩
  refine ⟨A, hA, ?_, ?_⟩
  · intro h0; subst h0; exact hAnot (Submodule.zero_mem _)
  · intro h1; subst h1; exact hAnot (Submodule.subset_span (Set.mem_singleton _))

private lemma colMat_isUnit_det {f : Fin 4 → (Fin 4 → ZMod 2)}
    (hf : LinearIndependent (ZMod 2) f) :
    IsUnit (Matrix.of fun i j ↦ f j i).det := by
  rw [isUnit_det_iff_forall_mulVec_ne_zero]
  intro x hx h0
  apply hx
  rw [Fintype.linearIndependent_iff] at hf
  exact funext (hf x (by
    ext i
    have hi := congr_fun h0 i
    simpa [Matrix.mulVec, dotProduct, mul_comm, Finset.sum_apply] using hi))

private lemma colMat_mulVec_single (f : Fin 4 → (Fin 4 → ZMod 2)) (j : Fin 4) :
    (Matrix.of fun i k ↦ f k i) *ᵥ Pi.single j 1 = f j := by
  ext i
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

private lemma linearIndependent_pair_of_no_eig {A : Matrix (Fin 4) (Fin 4) (ZMod 2)}
    (hno0 : ∀ v : Fin 4 → ZMod 2, v ≠ 0 → A *ᵥ v ≠ 0)
    (hno1 : ∀ v : Fin 4 → ZMod 2, v ≠ 0 → A *ᵥ v ≠ v)
    {v : Fin 4 → ZMod 2} (hv : v ≠ 0) :
    LinearIndependent (ZMod 2) ![v, A *ᵥ v] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_two] at hc
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hc
  have h01 : c 0 = 0 ∧ c 1 = 0 := by
    rcases zmod2_cases (c 0) with hca | hca <;> rcases zmod2_cases (c 1) with hcb | hcb
    · exact ⟨hca, hcb⟩
    · rw [hca, hcb, zero_smul, one_smul, zero_add] at hc
      exact (hno0 v hv hc).elim
    · rw [hca, hcb, zero_smul, one_smul, add_zero] at hc
      exact (hv hc).elim
    · rw [hca, hcb, one_smul, one_smul] at hc
      have heq : A *ᵥ v = v := by
        ext i
        exact ((zmod2_add_eq_zero_iff (v i) ((A *ᵥ v) i)).mp (congr_fun hc i)).symm
      exact (hno1 v hv heq).elim
  intro i; fin_cases i
  · exact h01.1
  · exact h01.2

private lemma sq_eq_add_of_no_cyclic {A : Matrix (Fin 4) (Fin 4) (ZMod 2)}
    (hA : IsUnit A.det) (hA1 : IsUnit (A + 1).det)
    (hnc : ∀ v : Fin 4 → ZMod 2,
      ¬ LinearIndependent (ZMod 2) ![v, A *ᵥ v, A *ᵥ (A *ᵥ v), A *ᵥ (A *ᵥ (A *ᵥ v))])
    (v : Fin 4 → ZMod 2) :
    A *ᵥ (A *ᵥ v) = v + A *ᵥ v := by
  have hno0 : ∀ w : Fin 4 → ZMod 2, w ≠ 0 → A *ᵥ w ≠ 0 :=
    (isUnit_det_iff_forall_mulVec_ne_zero A).mp hA
  have hno1 : ∀ w : Fin 4 → ZMod 2, w ≠ 0 → A *ᵥ w ≠ w := fun w hw heq ↦ by
    have h0 : (A + 1) *ᵥ w = 0 := by
      rw [Matrix.add_mulVec, Matrix.one_mulVec, heq, zmod2_vec_add_self]
    exact (isUnit_det_iff_forall_mulVec_ne_zero (A + 1)).mp hA1 w hw h0
  by_cases hv : v = 0
  · subst hv; simp
  by_contra hne
  have hli3 : LinearIndependent (ZMod 2) ![v, A *ᵥ v, A *ᵥ (A *ᵥ v)] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_three] at hc
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc
    have h012 : c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0 := by
      rcases zmod2_cases (c 0) with h0 | h0 <;>
        rcases zmod2_cases (c 1) with h1 | h1 <;>
        rcases zmod2_cases (c 2) with h2 | h2
      · exact ⟨h0, h1, h2⟩
      · simp only [h0, h1, h2, zero_smul, one_smul, zero_add] at hc
        exact (hno0 _ (hno0 v hv) hc).elim
      · simp only [h0, h1, h2, zero_smul, one_smul, zero_add, add_zero] at hc
        exact (hno0 v hv hc).elim
      · simp only [h0, h1, h2, zero_smul, one_smul, zero_add] at hc
        have heq : A *ᵥ (A *ᵥ v) = A *ᵥ v := by
          ext i; exact ((zmod2_add_eq_zero_iff _ _).mp (congr_fun hc i)).symm
        exact (hno1 _ (hno0 v hv) heq).elim
      · simp only [h0, h1, h2, zero_smul, one_smul, add_zero] at hc
        exact (hv hc).elim
      · simp only [h0, h1, h2, zero_smul, one_smul, add_zero] at hc
        have heq : A *ᵥ (A *ᵥ v) = v := by
          ext i; exact ((zmod2_add_eq_zero_iff _ _).mp (congr_fun hc i)).symm
        have hwne : v + A *ᵥ v ≠ 0 := fun h0 ↦
          hno1 v hv (by ext i; exact ((zmod2_add_eq_zero_iff _ _).mp (congr_fun h0 i)).symm)
        have hfix : A *ᵥ (v + A *ᵥ v) = v + A *ᵥ v := by
          rw [Matrix.mulVec_add, heq, add_comm]
        exact (hno1 _ hwne hfix).elim
      · simp only [h0, h1, h2, zero_smul, one_smul, add_zero] at hc
        have heq : A *ᵥ v = v := by
          ext i; exact ((zmod2_add_eq_zero_iff _ _).mp (congr_fun hc i)).symm
        exact (hno1 v hv heq).elim
      · simp only [h0, h1, h2, one_smul] at hc
        apply (hne ?_).elim
        ext i
        exact ((zmod2_add_eq_zero_iff ((v + A *ᵥ v) i) ((A *ᵥ (A *ᵥ v)) i)).mp
          (congr_fun hc i)).symm
    intro i; fin_cases i
    · exact h012.1
    · exact h012.2.1
    · exact h012.2.2
  -- Since `v` is not cyclic, `A³ v ∈ span {v, A v, A² v}`.
  let W := Submodule.span (ZMod 2) (Set.range ![v, A *ᵥ v, A *ᵥ (A *ᵥ v)])
  have hA3_mem : A *ᵥ (A *ᵥ (A *ᵥ v)) ∈ W := by
    have hdep := hnc v
    rw [Fintype.linearIndependent_iff] at hdep
    push Not at hdep
    rcases hdep with ⟨c, hc, ⟨i0, hi0⟩⟩
    have hc3 : c 3 = 1 := by
      rcases zmod2_cases (c 3) with h30 | h31
      · exfalso
        rw [Fin.sum_univ_four, h30, zero_smul, add_zero] at hc
        have h012 := (Fintype.linearIndependent_iff.mp hli3) (fun i : Fin 3 ↦ c i.castSucc) (by
          simpa [Fin.sum_univ_three] using hc)
        apply hi0
        fin_cases i0
        · exact h012 0
        · exact h012 1
        · exact h012 2
        · exact h30
      · exact h31
    rw [Fin.sum_univ_four, hc3, one_smul] at hc
    have heq : A *ᵥ (A *ᵥ (A *ᵥ v)) = c 0 • v + c 1 • (A *ᵥ v) + c 2 • (A *ᵥ (A *ᵥ v)) := by
      ext i
      have hi := congr_fun hc i
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.add_apply,
        Pi.zero_apply] at hi
      exact ((zmod2_add_eq_zero_iff _ _).mp hi).symm
    rw [heq]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)
  -- Define `B : Matrix (Fin 3) (Fin 4) (ZMod 2)` with rows `v, A v, A² v`.
  let B : Matrix (Fin 3) (Fin 4) (ZMod 2) := Matrix.of ![v, A *ᵥ v, A *ᵥ (A *ᵥ v)]
  have hBt_inj : Function.Injective Bᵀ.mulVecLin := by
    intro x y hxy
    have hxy' : Bᵀ *ᵥ x = Bᵀ *ᵥ y := hxy
    have hsub : Bᵀ *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy', sub_self]
    have h0 := (Fintype.linearIndependent_iff.mp hli3) (x - y) (by
      ext i
      have hi := congr_fun hsub i
      simpa [B, Matrix.mulVec, dotProduct, mul_comm, Finset.sum_apply] using hi)
    exact sub_eq_zero.mp (funext h0)
  have hrankB : B.rank = 3 := by
    rw [← Matrix.rank_transpose, Matrix.rank, LinearMap.finrank_range_of_inj hBt_inj,
      Module.finrank_pi, Fintype.card_fin]
  have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker B.mulVecLin) = 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    rw [← Matrix.rank, hrankB, Module.finrank_pi, Fintype.card_fin] at hrn
    omega
  have hker_ne : LinearMap.ker B.mulVecLin ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hker_dim; omega
  obtain ⟨u, hu_ker, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  -- Show `u ⬝ᵥ x = 0` for all `x ∈ W`.
  have hu_orth : ∀ x ∈ W, dotProduct x u = 0 := by
    intro x hx
    refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb ↦ by
      rw [add_dotProduct, ha, hb, add_zero]) (fun r a _ ha ↦ by
      rw [smul_dotProduct, ha, smul_zero]) hx
    rintro _ ⟨j, rfl⟩
    have hj := congr_fun (LinearMap.mem_ker.mp hu_ker) j
    exact hj
  -- Show `Aᵀ *ᵥ u ∈ ker B.mulVecLin`.
  have hAtu_ker : Aᵀ *ᵥ u ∈ LinearMap.ker B.mulVecLin := by
    rw [LinearMap.mem_ker]
    ext j
    change dotProduct (B j) (Aᵀ *ᵥ u) = 0
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    have hmem : A *ᵥ B j ∈ W := by
      fin_cases j
      · exact Submodule.subset_span ⟨1, rfl⟩
      · exact Submodule.subset_span ⟨2, rfl⟩
      · exact hA3_mem
    exact hu_orth _ hmem
  -- Since `finrank (ker B.mulVecLin) = 1`, `ker B.mulVecLin = span {u}`, so `Aᵀ *ᵥ u = c • u`.
  have hspan_u : Submodule.span (ZMod 2) {u} = LinearMap.ker B.mulVecLin := by
    refine Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu_ker)) ?_
    rw [finrank_span_singleton hu_ne, hker_dim]
  rw [← hspan_u, Submodule.mem_span_singleton] at hAtu_ker
  rcases hAtu_ker with ⟨c, hc⟩
  rcases zmod2_cases c with rfl | rfl
  · rw [zero_smul] at hc
    have hAt : IsUnit Aᵀ.det := by simpa [Matrix.det_transpose] using hA
    exact (isUnit_det_iff_forall_mulVec_ne_zero Aᵀ).mp hAt u hu_ne hc.symm
  · rw [one_smul] at hc
    have hAt1 : IsUnit (Aᵀ + 1).det := by
      have : Aᵀ + 1 = (A + 1)ᵀ := by simp
      rw [this, Matrix.det_transpose]; exact hA1
    have h0 : (Aᵀ + 1) *ᵥ u = 0 := by
      rw [Matrix.add_mulVec, Matrix.one_mulVec, ← hc, zmod2_vec_add_self]
    exact (isUnit_det_iff_forall_mulVec_ne_zero (Aᵀ + 1)).mp hAt1 u hu_ne h0

private lemma exists_lrEquiv_canon
    {S₁ : Submodule (ZMod 2) (Matrix (Fin 4) (Fin 4) (ZMod 2))}
    (hS₁ : IsSpreadCode4 S₁) (h1 : (1 : Matrix (Fin 4) (Fin 4) (ZMod 2)) ∈ S₁) :
    ∃ (idx : Fin 3) (S₂ : Submodule (ZMod 2) (Matrix (Fin 4) (Fin 4) (ZMod 2))),
      LREquiv S₁ S₂ ∧ IsSpreadCode4 S₂ ∧
      (1 : Matrix (Fin 4) (Fin 4) (ZMod 2)) ∈ S₂ ∧ (canonMat idx).toMat ∈ S₂ := by
  obtain ⟨A, hA_mem, hA0, hA1⟩ := exists_nonscalar_mem hS₁
  have hA_det : IsUnit A.det := ((isSpreadCode4_iff S₁).mp hS₁).2 A hA_mem hA0
  have hA1_ne : A + 1 ≠ 0 := fun h0 ↦ hA1 (by
    ext i j; exact (zmod2_add_eq_zero_iff (A i j) ((1 : Matrix (Fin 4) (Fin 4) (ZMod 2)) i j)).mp
      (congr_fun (congr_fun h0 i) j))
  have hA1_det : IsUnit (A + 1).det :=
    ((isSpreadCode4_iff S₁).mp hS₁).2 (A + 1) (Submodule.add_mem _ hA_mem h1) hA1_ne
  by_cases hcyc : ∃ v : Fin 4 → ZMod 2,
      LinearIndependent (ZMod 2) ![v, A *ᵥ v, A *ᵥ (A *ᵥ v), A *ᵥ (A *ᵥ (A *ᵥ v))]
  · rcases hcyc with ⟨v, hv⟩
    let f : Fin 4 → (Fin 4 → ZMod 2) := ![v, A *ᵥ v, A *ᵥ (A *ᵥ v), A *ᵥ (A *ᵥ (A *ᵥ v))]
    let P : Matrix (Fin 4) (Fin 4) (ZMod 2) := Matrix.of fun i j ↦ f j i
    have hP_det : IsUnit P.det := colMat_isUnit_det hv
    let gP := glOfIsUnitDet hP_det
    let S' := S₁.map (lrAction gP⁻¹ gP).toLinearMap
    have hEq' : LREquiv S₁ S' := (lrEquiv_iff S₁ S').mpr ⟨gP⁻¹, gP, rfl⟩
    have hS' : IsSpreadCode4 S' := isSpreadCode4_of_lrEquiv hEq' hS₁
    have h1' : (1 : Matrix (Fin 4) (Fin 4) (ZMod 2)) ∈ S' :=
      ⟨1, h1, by simp [lrAction_apply]⟩
    let M : Matrix (Fin 4) (Fin 4) (ZMod 2) := gP⁻¹.1 * A * gP.1
    have hM_mem : M ∈ S' := ⟨A, hA_mem, by simp [M, lrAction_apply]⟩
    have hM_det : IsUnit M.det := by
      have hM0 : M ≠ 0 := fun h0 ↦ hA0 (by
        calc A = gP.1 * M * gP⁻¹.1 := by simp [M, Matrix.mul_assoc]
          _ = 0 := by rw [h0]; simp)
      exact ((isSpreadCode4_iff S').mp hS').2 M hM_mem hM0
    have hM1_det : IsUnit (M + 1).det := by
      have hM1_mem : M + 1 ∈ S' := Submodule.add_mem _ hM_mem h1'
      have hM1_ne : M + 1 ≠ 0 := fun h0 ↦ hA1_ne (by
        have h : gP⁻¹.1 * (A + 1) * gP.1 = 0 := by
          simpa [M, Matrix.mul_add, Matrix.add_mul] using h0
        calc A + 1 = gP.1 * (gP⁻¹.1 * (A + 1) * gP.1) * gP⁻¹.1 := by simp [Matrix.mul_assoc]
          _ = 0 := by rw [h]; simp)
      exact ((isSpreadCode4_iff S').mp hS').2 (M + 1) hM1_mem hM1_ne
    -- Identify the first three columns of `M` as `e₁, e₂, e₃`.
    have hP_eq : P = gP.1 := (glOfIsUnitDet_val hP_det).symm
    have hPM : P * M = A * P := by
      rw [hP_eq]; simp [M, Matrix.mul_assoc]
    have hP_inj : Function.Injective P.mulVec := by
      intro x y hxy
      by_contra hne
      have h0 : P *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
      exact (isUnit_det_iff_forall_mulVec_ne_zero P).mp hP_det (x - y) (sub_ne_zero.mpr hne) h0
    have hcol : ∀ (j k : Fin 4), A *ᵥ f j = f k → M *ᵥ Pi.single j 1 = Pi.single k 1 := by
      intro j k hjk
      apply hP_inj
      rw [Matrix.mulVec_mulVec, hPM, ← Matrix.mulVec_mulVec, colMat_mulVec_single, hjk,
        colMat_mulVec_single]
    have hMc0 : M *ᵥ Pi.single 0 1 = Pi.single 1 1 := hcol 0 1 rfl
    have hMc1 : M *ᵥ Pi.single 1 1 = Pi.single 2 1 := hcol 1 2 rfl
    have hMc2 : M *ᵥ Pi.single 2 1 = Pi.single 3 1 := hcol 2 3 rfl
    have hMcol_eq : ∀ (i j : Fin 4), (M *ᵥ Pi.single j 1) i = M i j := fun i j ↦ by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    let c3 : Vec4 := Vec4.ofVec fun i ↦ M i 3
    let Mb : BMat4 := ⟨Vec4.e1, Vec4.e2, Vec4.e3, c3⟩
    have hMb_eq : Mb.toMat = M := by
      ext i j
      have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases hj with rfl | rfl | rfl | rfl
      · rw [← hMcol_eq i 0, hMc0]
        simp [Mb, BMat4.toMat, BMat4.col, Vec4.toVec_e1]
      · rw [← hMcol_eq i 1, hMc1]
        simp [Mb, BMat4.toMat, BMat4.col, Vec4.toVec_e2]
      · rw [← hMcol_eq i 2, hMc2]
        simp [Mb, BMat4.toMat, BMat4.col, Vec4.toVec_e3]
      · simp [Mb, BMat4.toMat, BMat4.col, c3, Vec4.toVec_ofVec]
    have hMb_inv : Mb.isInv = true := (BMat4.isInv_iff Mb).mpr (by rw [hMb_eq]; exact hM_det)
    have hMb1_inv : (Mb.xor BMat4.id).isInv = true :=
      (BMat4.isInv_iff _).mpr (by rw [BMat4.toMat_xor, hMb_eq, BMat4.toMat_id]; exact hM1_det)
    have hcanon := companion_four_cases c3 hMb_inv hMb1_inv
    rcases hcanon with h0 | h1c | hA1c | h1111
    · exact ⟨0, S', hEq', hS', h1', by rw [← h0, hMb_eq]; exact hM_mem⟩
    · exact ⟨1, S', hEq', hS', h1', by rw [← h1c, hMb_eq]; exact hM_mem⟩
    · rcases canonA1_lr with ⟨hL_inv, hR_inv, hLMR, hLIR⟩
      change Mb = _ at hA1c
      let gL := glOfIsUnitDet ((BMat4.isInv_iff _).mp hL_inv)
      let gR := glOfIsUnitDet ((BMat4.isInv_iff _).mp hR_inv)
      let S₂ := S'.map (lrAction gL gR).toLinearMap
      have hEq2 : LREquiv S₁ S₂ := lrEquiv_trans hEq' ((lrEquiv_iff S' S₂).mpr ⟨gL, gR, rfl⟩)
      refine ⟨0, S₂, hEq2, isSpreadCode4_of_lrEquiv hEq2 hS₁, ?_, ?_⟩
      · refine ⟨M, hM_mem, ?_⟩
        simp only [LinearEquiv.coe_coe, lrAction_apply, gL, gR, glOfIsUnitDet_val]
        rw [← hMb_eq, hA1c, ← BMat4.toMat_mul, ← BMat4.toMat_mul, hLMR, BMat4.toMat_id]
      · refine ⟨1, h1', ?_⟩
        simp only [LinearEquiv.coe_coe, lrAction_apply, gL, gR, glOfIsUnitDet_val]
        rw [← BMat4.toMat_id, ← BMat4.toMat_mul, ← BMat4.toMat_mul, hLIR]
    · rcases comp1111_lr with ⟨hL_inv, hR_inv, hLMR, hLIR⟩
      change Mb = _ at h1111
      let gL := glOfIsUnitDet ((BMat4.isInv_iff _).mp hL_inv)
      let gR := glOfIsUnitDet ((BMat4.isInv_iff _).mp hR_inv)
      let S₂ := S'.map (lrAction gL gR).toLinearMap
      have hEq2 : LREquiv S₁ S₂ := lrEquiv_trans hEq' ((lrEquiv_iff S' S₂).mpr ⟨gL, gR, rfl⟩)
      refine ⟨0, S₂, hEq2, isSpreadCode4_of_lrEquiv hEq2 hS₁, ?_, ?_⟩
      · refine ⟨M + 1, Submodule.add_mem _ hM_mem h1', ?_⟩
        simp only [LinearEquiv.coe_coe, lrAction_apply, gL, gR, glOfIsUnitDet_val]
        rw [← hMb_eq, h1111, ← BMat4.toMat_id, ← BMat4.toMat_xor,
          ← BMat4.toMat_mul, ← BMat4.toMat_mul, hLMR, BMat4.toMat_id]
      · refine ⟨1, h1', ?_⟩
        simp only [LinearEquiv.coe_coe, lrAction_apply, gL, gR, glOfIsUnitDet_val]
        rw [← BMat4.toMat_id, ← BMat4.toMat_mul, ← BMat4.toMat_mul, hLIR]
  · push Not at hcyc
    have hsq : ∀ v : Fin 4 → ZMod 2, A *ᵥ (A *ᵥ v) = v + A *ᵥ v :=
      sq_eq_add_of_no_cyclic hA_det hA1_det hcyc
    have hno0 : ∀ w : Fin 4 → ZMod 2, w ≠ 0 → A *ᵥ w ≠ 0 :=
      (isUnit_det_iff_forall_mulVec_ne_zero A).mp hA_det
    have hno1 : ∀ w : Fin 4 → ZMod 2, w ≠ 0 → A *ᵥ w ≠ w := fun w hw heq ↦ by
      have h0 : (A + 1) *ᵥ w = 0 := by
        rw [Matrix.add_mulVec, Matrix.one_mulVec, heq, zmod2_vec_add_self]
      exact (isUnit_det_iff_forall_mulVec_ne_zero (A + 1)).mp hA1_det w hw h0
    let v₁ : Fin 4 → ZMod 2 := Pi.single 0 1
    have hv₁ : v₁ ≠ 0 := by intro h; simpa [v₁] using congr_fun h 0
    let U : Submodule (ZMod 2) (Fin 4 → ZMod 2) :=
      Submodule.span (ZMod 2) (Set.range ![v₁, A *ᵥ v₁])
    have hU_inv : ∀ x ∈ U, A *ᵥ x ∈ U := by
      intro x hx
      refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb ↦ by
        rw [Matrix.mulVec_add]; exact Submodule.add_mem _ ha hb) (fun r a _ ha ↦ by
        rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ _ ha) hx
      rintro _ ⟨j, rfl⟩
      fin_cases j
      · exact Submodule.subset_span ⟨1, rfl⟩
      · change A *ᵥ (A *ᵥ v₁) ∈ U
        rw [hsq v₁]
        exact Submodule.add_mem _ (Submodule.subset_span ⟨0, rfl⟩)
          (Submodule.subset_span ⟨1, rfl⟩)
    have hU_ne_top : U ≠ ⊤ := by
      intro htop
      have hle : Module.finrank (ZMod 2) U ≤ 2 :=
        (finrank_span_le_card _).trans (by
          calc (Set.range ![v₁, A *ᵥ v₁]).toFinset.card
              ≤ (Finset.univ.image ![v₁, A *ᵥ v₁]).card := by
                refine Finset.card_le_card fun x hx ↦ ?_
                rw [Set.mem_toFinset, Set.mem_range] at hx
                rcases hx with ⟨j, rfl⟩
                exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
            _ ≤ (Finset.univ : Finset (Fin 2)).card := Finset.card_image_le
            _ = 2 := by simp)
      rw [htop, finrank_top, Module.finrank_pi, Fintype.card_fin] at hle
      omega
    obtain ⟨v₂, hv₂_not⟩ : ∃ v₂ : Fin 4 → ZMod 2, v₂ ∉ U := by
      by_contra hall; push Not at hall
      exact hU_ne_top (Submodule.eq_top_iff'.mpr hall)
    have hli4 : LinearIndependent (ZMod 2) ![v₁, A *ᵥ v₁, v₂, A *ᵥ v₂] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      rw [Fin.sum_univ_four] at hc
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc
      have hcd : c 2 = 0 ∧ c 3 = 0 := by
        have hmemU : c 2 • v₂ + c 3 • (A *ᵥ v₂) ∈ U := by
          have heq : c 2 • v₂ + c 3 • (A *ᵥ v₂) = c 0 • v₁ + c 1 • (A *ᵥ v₁) := by
            ext i
            have hi := congr_fun hc i
            simp only [Pi.add_apply, Pi.zero_apply] at hi
            have : (c 0 • v₁ + c 1 • (A *ᵥ v₁)) i + (c 2 • v₂ + c 3 • (A *ᵥ v₂)) i = 0 := by
              simpa [add_assoc] using hi
            exact ((zmod2_add_eq_zero_iff _ _).mp this).symm
          rw [heq]
          exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
            (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
        rcases zmod2_cases (c 2) with hd2 | hd2 <;> rcases zmod2_cases (c 3) with hd3 | hd3
        · exact ⟨hd2, hd3⟩
        · rw [hd2, hd3, zero_smul, zero_add, one_smul] at hmemU
          have h1 := hU_inv _ hmemU
          rw [hsq v₂] at h1
          have hv2 : v₂ ∈ U := by
            have := Submodule.add_mem _ h1 hmemU
            simpa [add_assoc, zmod2_vec_add_self] using this
          exact (hv₂_not hv2).elim
        · rw [hd2, hd3, zero_smul, add_zero, one_smul] at hmemU
          exact (hv₂_not hmemU).elim
        · rw [hd2, hd3, one_smul, one_smul] at hmemU
          have h1 := hU_inv _ hmemU
          rw [Matrix.mulVec_add, hsq v₂] at h1
          have hv2 : v₂ ∈ U := by
            rwa [add_left_comm, zmod2_vec_add_self, add_zero] at h1
          exact (hv₂_not hv2).elim
      rw [hcd.1, hcd.2, zero_smul, zero_smul, add_zero, add_zero] at hc
      have h01 := (Fintype.linearIndependent_iff.mp
        (linearIndependent_pair_of_no_eig hno0 hno1 hv₁)) ![c 0, c 1] (by
        simpa [Fin.sum_univ_two] using hc)
      intro i; fin_cases i
      · exact h01 0
      · exact h01 1
      · exact hcd.1
      · exact hcd.2
    let f : Fin 4 → (Fin 4 → ZMod 2) := ![v₁, A *ᵥ v₁, v₂, A *ᵥ v₂]
    let P : Matrix (Fin 4) (Fin 4) (ZMod 2) := Matrix.of fun i j ↦ f j i
    have hP_det : IsUnit P.det := colMat_isUnit_det hli4
    let gP := glOfIsUnitDet hP_det
    let S₂ := S₁.map (lrAction gP⁻¹ gP).toLinearMap
    have hEq2 : LREquiv S₁ S₂ := (lrEquiv_iff S₁ S₂).mpr ⟨gP⁻¹, gP, rfl⟩
    refine ⟨2, S₂, hEq2, isSpreadCode4_of_lrEquiv hEq2 hS₁,
      ⟨1, h1, by simp [lrAction_apply]⟩, ⟨A, hA_mem, ?_⟩⟩
    simp only [LinearEquiv.coe_coe, lrAction_apply]
    rcases canonMat_two_cols with ⟨hc20, hc21, hc22, hc23⟩
    have hcolC2 : ∀ j : Fin 4, (canonMat 2).toMat *ᵥ Pi.single j 1 = ((canonMat 2).col j).toVec :=
      fun j ↦ by
        ext i
        simp [BMat4.toMat, Matrix.mulVec, dotProduct, Pi.single_apply]
    have hP_eq : P = gP.1 := (glOfIsUnitDet_val hP_det).symm
    have hmul : P * (gP⁻¹.1 * A * gP.1) = P * (canonMat 2).toMat := by
      ext i j
      have hcol_eq : (P * (gP⁻¹.1 * A * gP.1)) *ᵥ Pi.single j 1 =
          (P * (canonMat 2).toMat) *ᵥ Pi.single j 1 := by
        have hLHS : P * (gP⁻¹.1 * A * gP.1) = A * P := by
          rw [hP_eq]; simp [Matrix.mul_assoc]
        rw [hLHS, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, colMat_mulVec_single, hcolC2]
        have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
        rcases hj with rfl | rfl | rfl | rfl
        · simp only [BMat4.col, Matrix.cons_val_zero, hc20, Vec4.toVec_e1, P, colMat_mulVec_single]
          rfl
        · simp only [BMat4.col, Matrix.cons_val_one, Matrix.cons_val_zero, hc21, Vec4.toVec_xor,
            Vec4.toVec_e0, Vec4.toVec_e1, Matrix.mulVec_add, P, colMat_mulVec_single]
          exact hsq v₁
        · simp only [BMat4.col, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, hc22,
            Vec4.toVec_e3, P, colMat_mulVec_single]
          rfl
        · simp only [BMat4.col, Matrix.cons_val, hc23, Vec4.toVec_xor, Vec4.toVec_e2,
            Vec4.toVec_e3, Matrix.mulVec_add, P, colMat_mulVec_single]
          exact hsq v₂
      have := congr_fun hcol_eq i
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this
    calc gP⁻¹.1 * A * gP.1
        = gP⁻¹.1 * (P * (gP⁻¹.1 * A * gP.1)) := by
            rw [hP_eq]; simp [Matrix.mul_assoc]
      _ = gP⁻¹.1 * (P * (canonMat 2).toMat) := by rw [hmul]
      _ = (canonMat 2).toMat := by
            rw [hP_eq, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel,
              Units.val_one, Matrix.one_mul]

/-! ### 4. First-Column Basis and Final Classification Theorem -/

private lemma mat_ne_zero_of_c0_ne_zero {X : BMat4} (hc0 : X.c0 ≠ Vec4.zero) :
    X.toMat ≠ 0 := by
  intro h0
  apply hc0
  apply Vec4.toVec_injective
  rw [Vec4.toVec_zero]
  ext i
  have := congr_fun (congr_fun h0 i) 0
  simpa [BMat4.toMat, BMat4.col] using this

private lemma exists_lrEquiv_refSpread_of_canon {idx : Fin 3}
    {S₂ : Submodule (ZMod 2) (Matrix (Fin 4) (Fin 4) (ZMod 2))}
    (hS₂ : IsSpreadCode4 S₂) (h1 : (1 : Matrix (Fin 4) (Fin 4) (ZMod 2)) ∈ S₂)
    (hA : (canonMat idx).toMat ∈ S₂) :
    ∃ cls : Fin 3, LREquiv S₂ (refSpread cls) := by
  -- Evaluate column 0 on `S₂`: injective hence surjective onto `Fin 4 → ZMod 2`.
  let eval0 : S₂ →ₗ[ZMod 2] (Fin 4 → ZMod 2) :=
    { toFun := fun X ↦ X.1 *ᵥ Pi.single 0 1
      map_add' := fun X Y ↦ Matrix.add_mulVec X.1 Y.1 _
      map_smul' := fun r X ↦ Matrix.smul_mulVec r X.1 _ }
  have heval_inj : Function.Injective eval0 := by
    intro X Y hXY
    apply Subtype.ext
    by_contra hne
    have hsub_mem : X.1 - Y.1 ∈ S₂ := Submodule.sub_mem _ X.2 Y.2
    have hsub_ne : X.1 - Y.1 ≠ 0 := sub_ne_zero.mpr hne
    have hdet := ((isSpreadCode4_iff S₂).mp hS₂).2 (X.1 - Y.1) hsub_mem hsub_ne
    have he0 : (Pi.single 0 1 : Fin 4 → ZMod 2) ≠ 0 := by
      intro h; simpa using congr_fun h 0
    have h0 : (X.1 - Y.1) *ᵥ Pi.single 0 1 = 0 := by
      rw [Matrix.sub_mulVec]; exact sub_eq_zero.mpr hXY
    exact (isUnit_det_iff_forall_mulVec_ne_zero _).mp hdet _ he0 h0
  have heval_surj : Function.Surjective eval0 :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [((isSpreadCode4_iff S₂).mp hS₂).1, Module.finrank_pi, Fintype.card_fin])).mp heval_inj
  obtain ⟨⟨B_mat, hB_mem⟩, hB_col⟩ := heval_surj (Pi.single 2 1)
  obtain ⟨⟨C_mat, hC_mem⟩, hC_col⟩ := heval_surj (Pi.single 3 1)
  let B := BMat4.ofMat B_mat
  let C := BMat4.ofMat C_mat
  have hB_toMat : B.toMat = B_mat := BMat4.toMat_ofMat B_mat
  have hC_toMat : C.toMat = C_mat := BMat4.toMat_ofMat C_mat
  have hB_c0 : B.c0 = Vec4.e2 := by
    apply Vec4.toVec_injective
    rw [Vec4.toVec_e2]
    ext i
    have hi := congr_fun hB_col i
    have h1 : B.c0.toVec i = B_mat i 0 := by
      simpa [B, BMat4.ofMat] using congr_fun (Vec4.toVec_ofVec (fun r ↦ B_mat r 0)) i
    rw [h1]
    simpa [eval0, Matrix.mulVec, dotProduct] using hi
  have hC_c0 : C.c0 = Vec4.e3 := by
    apply Vec4.toVec_injective
    rw [Vec4.toVec_e3]
    ext i
    have hi := congr_fun hC_col i
    have h1 : C.c0.toVec i = C_mat i 0 := by
      simpa [C, BMat4.ofMat] using congr_fun (Vec4.toVec_ofVec (fun r ↦ C_mat r 0)) i
    rw [h1]
    simpa [eval0, Matrix.mulVec, dotProduct] using hi
  have hinv_of_mem : ∀ X : BMat4, X.toMat ∈ S₂ → X.c0 ≠ Vec4.zero → X.isInv = true :=
    fun X hmem hc0 ↦ (BMat4.isInv_iff X).mpr
      (((isSpreadCode4_iff S₂).mp hS₂).2 X.toMat hmem (mat_ne_zero_of_c0_ne_zero hc0))
  have hne_b2 : ∀ u : Vec4, u.b2 = true → u ≠ Vec4.zero := fun u hu h0 ↦ by
    have := congrArg Vec4.b2 h0; simp [hu] at this
  have hne_b3 : ∀ u : Vec4, u.b3 = true → u ≠ Vec4.zero := fun u hu h0 ↦ by
    have := congrArg Vec4.b3 h0; simp [hu] at this
  have hB_sp : isSpread3 (canonMat idx) B = true := by
    rw [isSpread3_eq_true_iff]
    refine ⟨hinv_of_mem _ (by rwa [hB_toMat]) (hne_b2 _ (by simp [hB_c0])),
      hinv_of_mem _ (by
          rw [BMat4.toMat_xor, hB_toMat, BMat4.toMat_id]
          exact Submodule.add_mem _ hB_mem h1)
        (hne_b2 _ (by simp [hB_c0])),
      hinv_of_mem _ (by
          rw [BMat4.toMat_xor, hB_toMat]
          exact Submodule.add_mem _ hB_mem hA)
        (hne_b2 _ (by simp [hB_c0, canonMat_c0])),
      hinv_of_mem _ (by
          rw [BMat4.toMat_xor, BMat4.toMat_xor, hB_toMat, BMat4.toMat_id]
          exact Submodule.add_mem _ (Submodule.add_mem _ hB_mem hA) h1)
        (hne_b2 _ (by simp [hB_c0, canonMat_c0]))⟩
  have hC_sp : isSpread3 (canonMat idx) C = true := by
    rw [isSpread3_eq_true_iff]
    refine ⟨hinv_of_mem _ (by rwa [hC_toMat]) (hne_b3 _ (by simp [hC_c0])),
      hinv_of_mem _ (by
          rw [BMat4.toMat_xor, hC_toMat, BMat4.toMat_id]
          exact Submodule.add_mem _ hC_mem h1)
        (hne_b3 _ (by simp [hC_c0])),
      hinv_of_mem _ (by
          rw [BMat4.toMat_xor, hC_toMat]
          exact Submodule.add_mem _ hC_mem hA)
        (hne_b3 _ (by simp [hC_c0, canonMat_c0])),
      hinv_of_mem _ (by
          rw [BMat4.toMat_xor, BMat4.toMat_xor, hC_toMat, BMat4.toMat_id]
          exact Submodule.add_mem _ (Submodule.add_mem _ hC_mem hA) h1)
        (hne_b3 _ (by simp [hC_c0, canonMat_c0]))⟩
  have hBC_mem : (B.xor C).toMat ∈ S₂ := by
    rw [BMat4.toMat_xor, hB_toMat, hC_toMat]; exact Submodule.add_mem _ hB_mem hC_mem
  have hBC_sp : isSpread3 (canonMat idx) (B.xor C) = true := by
    rw [isSpread3_eq_true_iff]
    refine ⟨hinv_of_mem _ hBC_mem (hne_b2 _ (by simp [hB_c0, hC_c0])),
      hinv_of_mem _ (by
          rw [BMat4.toMat_xor, BMat4.toMat_id]
          exact Submodule.add_mem _ hBC_mem h1)
        (hne_b2 _ (by simp [hB_c0, hC_c0])),
      hinv_of_mem _ (by
          rw [BMat4.toMat_xor]
          exact Submodule.add_mem _ hBC_mem hA)
        (hne_b2 _ (by simp [hB_c0, hC_c0, canonMat_c0])),
      hinv_of_mem _ (by
          rw [BMat4.toMat_xor, BMat4.toMat_xor, BMat4.toMat_id]
          exact Submodule.add_mem _ (Submodule.add_mem _ hBC_mem hA) h1)
        (hne_b2 _ (by simp [hB_c0, hC_c0, canonMat_c0]))⟩
  obtain ⟨cls, L, R, hL_inv, hR_inv, hI_m, hA_m, hB_m, hC_m⟩ :=
    exists_cert_of_spread idx B C hB_c0 hC_c0 hB_sp hC_sp hBC_sp
  -- Show `S₂ = span {1, canonMat idx, B_mat, C_mat}` by linear independence of first columns.
  let gen : Fin 4 → Matrix (Fin 4) (Fin 4) (ZMod 2) :=
    ![1, (canonMat idx).toMat, B_mat, C_mat]
  have hgen_li : LinearIndependent (ZMod 2) gen := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc0 : ∀ i : Fin 4, (∑ j : Fin 4, c j • gen j) i 0 = c i := fun i ↦ by
      rw [Fin.sum_univ_four]
      simp only [gen, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      have hAcol : (canonMat idx).toMat i 0 = (Pi.single 1 (1 : ZMod 2) : Fin 4 → ZMod 2) i := by
        rw [BMat4.toMat, Matrix.of_apply, BMat4.col, Matrix.cons_val_zero, canonMat_c0,
          Vec4.toVec_e1]
      have hBcol : B_mat i 0 = (Pi.single 2 (1 : ZMod 2) : Fin 4 → ZMod 2) i := by
        simpa [eval0, Matrix.mulVec, dotProduct] using congr_fun hB_col i
      have hCcol : C_mat i 0 = (Pi.single 3 (1 : ZMod 2) : Fin 4 → ZMod 2) i := by
        simpa [eval0, Matrix.mulVec, dotProduct] using congr_fun hC_col i
      rw [hAcol, hBcol, hCcol]
      fin_cases i <;> simp [Matrix.one_apply]
    intro i
    rw [← hc0 i, hc]
    rfl
  have hspan_eq : Submodule.span (ZMod 2) (Set.range gen) = S₂ := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      fin_cases j
      · exact h1
      · exact hA
      · exact hB_mem
      · exact hC_mem
    · rw [finrank_span_eq_card hgen_li, Fintype.card_fin, ((isSpreadCode4_iff S₂).mp hS₂).1]
  let gL := glOfIsUnitDet ((BMat4.isInv_iff L).mp hL_inv)
  let gR := glOfIsUnitDet ((BMat4.isInv_iff R).mp hR_inv)
  refine ⟨cls, (lrEquiv_iff S₂ (refSpread cls)).mpr ⟨gL, gR, ?_⟩⟩
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rw [← hspan_eq, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    simp only [LinearEquiv.coe_coe, lrAction_apply, gL, gR, glOfIsUnitDet_val]
    fin_cases j
    · simpa [gen, BMat4.toMat_mul, BMat4.toMat_id] using mem_refSpread_of_memSpreadSpan hI_m
    · simpa [gen, BMat4.toMat_mul] using mem_refSpread_of_memSpreadSpan hA_m
    · simpa [gen, BMat4.toMat_mul, hB_toMat] using mem_refSpread_of_memSpreadSpan hB_m
    · simpa [gen, BMat4.toMat_mul, hC_toMat] using mem_refSpread_of_memSpreadSpan hC_m
  · rw [LinearEquiv.finrank_map_eq, ((isSpreadCode4_iff S₂).mp hS₂).1,
      ((isSpreadCode4_iff (refSpread cls)).mp (isSpreadCode4_refSpread cls)).1]

/-- Full unconditional classification of binary `[4 × 4, 4, 4]` spread codes: every binary
`[4 × 4, 4, 4]` spread code is left--right equivalent to `spreadField`, `spreadII`, or
`spreadIII`. -/
theorem exists_lrEquiv_three_spreads
    {S : Submodule (ZMod 2) (Matrix (Fin 4) (Fin 4) (ZMod 2))} (hS : IsSpreadCode4 S) :
    LREquiv S spreadField ∨ LREquiv S spreadII ∨ LREquiv S spreadIII := by
  obtain ⟨S₁, hEq1, hS₁, h1⟩ := exists_lrEquiv_one_mem hS
  obtain ⟨idx, S₂, hEq2, hS₂, h1₂, hA₂⟩ := exists_lrEquiv_canon hS₁ h1
  obtain ⟨cls, hEq3⟩ := exists_lrEquiv_refSpread_of_canon hS₂ h1₂ hA₂
  have hEq : LREquiv S (refSpread cls) := lrEquiv_trans hEq1 (lrEquiv_trans hEq2 hEq3)
  fin_cases cls
  · exact Or.inl hEq
  · exact Or.inr (Or.inl hEq)
  · exact Or.inr (Or.inr hEq)

end Papers.arxiv_2608_08478
