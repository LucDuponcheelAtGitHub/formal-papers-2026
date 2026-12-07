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

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Papers.arxiv_2608_08478.KernelFilterFieldData
import Papers.arxiv_2608_08478.KernelFilterNonField
import Papers.arxiv_2608_08478.KernelFilterNonFieldData
import Papers.arxiv_2608_08478.Refutation
import Papers.arxiv_2608_08478.SpreadClassification

/-!
# Field-Class Dual-Coset Filtering, Orbit Reduction, and Kernel-Lift Elimination

This module combines the reusable dual-coset rank filter (`KernelFilterNonField`), the
kernel-verified field-class coset and 70-triangle orbit-reduction certificates
(`KernelFilterFieldData`), and Proposition 5 (`Refutation.no_lift_fieldOrbitRep`) to prove
`not_hasKernelLift_mrdField : ¬ HasKernelLift mrdField` under standard Lean axioms only.

Concretely:
1. Any kernel lift of `mrdField` yields a 10-dimensional kernel `K ≤ mrdField` cut out by two
   distinct nonzero zero-first-row coset representatives `a, b : Fin 4096` such that all `16`
   matrices in each of the three cosets `a`, `b`, and `xorFin4096 a b` have rank at least `3`.
2. The packed witness table `certField` eliminates all `4065` nonzero cosets outside the `30`
   entries of `allowedField`, forcing `{a, b, xorFin4096 a b}` to form one of the `70` canonical
   XOR-triangles `(u, v)` (`u < v < u ^^^ v`) in `allowedField`.
3. Every canonical triangle `(u, v)` is mapped by an explicit pair `(A, B) ∈ GL(4, 2) × GL(4, 2)`
   in `fieldOrbitCerts` so that `M ↦ A * M * B` sends one of the four orbit representatives
   `fieldKernel (fieldOrbitRep oi).1 (fieldOrbitRep oi).2` into `K`.
4. Left--right transport of a row-space-avoiding linear map (`no_lift_of_lr_hom`) contradicts
   `no_lift_fieldOrbitRep oi`.

## Main declarations

* `Papers.arxiv_2608_08478.traceInner_lr`: adjointness of left--right multiplication under
  `RankMetric.traceInner`.
* `Papers.arxiv_2608_08478.no_lift_of_lr_hom`: transport of non-existence of row-space-avoiding
  linear maps along an invertible left--right map `M ↦ A * M * B`.
* `Papers.arxiv_2608_08478.not_hasKernelLift_mrdField`: `mrdField` admits no kernel lift.

## Source correspondence

* `main.tex` (`arXiv:2608.08478v2`), Section 5 (lines 285--335),
  elimination of the field-class binary `[4 × 4, 12, 2]` MRD code.

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2608_08478

/-! ### 1. Pure-Arithmetic Bit-Matrix Bridge -/

private def matOfNatF (w : Nat) : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  Matrix.of fun i j ↦ ((w / 2 ^ (4 * i.val + j.val) % 2 : Nat) : ZMod 2)

private lemma bit_eq_div_mod_f (n k : Nat) : (n >>> k) &&& 1 = n / 2 ^ k % 2 := by
  rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]

private lemma zmod2_ite_eq_cast (b : Nat) (hb : b < 2) :
    (if b = 1 then (1 : ZMod 2) else 0) = (b : ZMod 2) := by
  interval_cases b <;> decide

private lemma zmod2_cast_mod2 (n : Nat) : ((n % 2 : Nat) : ZMod 2) = (n : ZMod 2) := by
  simp

private lemma matOfNatF_eq_matOfUInt16 (w : UInt16) :
    matOfNatF w.toNat = matOfUInt16 w := by
  ext i j
  rw [matOfNatF, Matrix.of_apply, matOfUInt16_apply, bit_eq_div_mod_f]
  exact (zmod2_ite_eq_cast _ (Nat.mod_lt _ (by omega))).symm

private lemma rowZeroEmbed_toNat_eq (u : Fin 4096) : (rowZeroEmbed u).toNat = u.val * 16 := by
  rw [rowZeroEmbed_def]
  change (u.val <<< 4) % 65536 = u.val * 16
  rw [Nat.shiftLeft_eq]
  have hu := u.isLt
  omega

private lemma matOfNatF_rowZeroEmbed (u : Fin 4096) :
    matOfNatF (u.val * 16) = matOfUInt16 (rowZeroEmbed u) := by
  rw [← rowZeroEmbed_toNat_eq u, matOfNatF_eq_matOfUInt16]

private lemma matOfNatF_id :
    matOfNatF 0x8421 = (1 : Matrix (Fin 4) (Fin 4) (ZMod 2)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private lemma pack4_bit (x0 x1 x2 x3 : Nat) (h0 : x0 < 16) (h1 : x1 < 16) (h2 : x2 < 16)
    (i j : Fin 4) :
    (x0 + x1 * 16 + x2 * 256 + x3 * 4096) / 2 ^ (4 * i.val + j.val) % 2 =
      (match i with | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3) / 2 ^ j.val % 2 := by
  fin_cases i <;> fin_cases j <;> (dsimp; norm_num; omega)

private lemma packBits4_bit (b0 b1 b2 b3 : Nat)
    (h0 : b0 < 2) (h1 : b1 < 2) (h2 : b2 < 2) (h3 : b3 < 2) (j : Fin 4) :
    (b0 + b1 * 2 + b2 * 4 + b3 * 8) / 2 ^ j.val % 2 =
      match j with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 := by
  fin_cases j <;> (dsimp; norm_num; omega)

private lemma nibble_bit (n r j : Nat) (hr : r < 4) (hj : j < 4) :
    (n / 16 ^ r % 16) / 2 ^ j % 2 = n / 2 ^ (4 * r + j) % 2 := by
  interval_cases r <;> interval_cases j <;> omega

private lemma zmod2_nibble_bit (n r j : Nat) (hr : r < 4) (hj : j < 4) :
    (((n / 16 ^ r % 16) / 2 ^ j : Nat) : ZMod 2) = ((n / 2 ^ (4 * r + j) : Nat) : ZMod 2) := by
  rw [← zmod2_cast_mod2 ((n / 16 ^ r % 16) / 2 ^ j),
    ← zmod2_cast_mod2 (n / 2 ^ (4 * r + j)), nibble_bit n r j hr hj]

private lemma mulRowFast_lt (r b : Nat) : mulRowFast r b < 16 := by
  rw [mulRowFast_def]
  dsimp only
  omega

private lemma mulRowFast_bit (r b : Nat) (j : Fin 4) :
    ((mulRowFast r b / 2 ^ j.val % 2 : Nat) : ZMod 2) =
      ∑ k : Fin 4, ((r / 2 ^ k.val % 2 : Nat) : ZMod 2) * matOfNatF b k j := by
  rw [mulRowFast_def]
  rw [packBits4_bit _ _ _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
    (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) j]
  rw [Fin.sum_univ_four]
  have h0 := zmod2_nibble_bit b 0 j.val (by omega) j.isLt
  have h1 := zmod2_nibble_bit b 1 j.val (by omega) j.isLt
  have h2 := zmod2_nibble_bit b 2 j.val (by omega) j.isLt
  have h3 := zmod2_nibble_bit b 3 j.val (by omega) j.isLt
  fin_cases j <;>
    (dsimp only;
     rw [zmod2_cast_mod2];
     simp only [matOfNatF, Matrix.of_apply, Nat.cast_add, Nat.cast_mul];
     norm_num at h0 h1 h2 h3 ⊢)
  all_goals rw [h0, h1, h2, h3]

private lemma matOfNatF_mulMatFast (a b : Nat) :
    matOfNatF (mulMatFast a b) = matOfNatF a * matOfNatF b := by
  ext i j
  rw [Matrix.mul_apply, matOfNatF, Matrix.of_apply, mulMatFast_def]
  rw [pack4_bit _ _ _ _ (mulRowFast_lt _ _) (mulRowFast_lt _ _) (mulRowFast_lt _ _) i j]
  fin_cases i
  · dsimp only
    rw [mulRowFast_bit]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [matOfNatF, Matrix.of_apply]
    congr 2
    have := nibble_bit a 0 k.val (by omega) k.isLt
    simpa using this
  · dsimp only
    rw [mulRowFast_bit]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [matOfNatF, Matrix.of_apply]
    congr 2
    have := nibble_bit a 1 k.val (by omega) k.isLt
    simpa using this
  · dsimp only
    rw [mulRowFast_bit]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [matOfNatF, Matrix.of_apply]
    congr 2
    have := nibble_bit a 2 k.val (by omega) k.isLt
    simpa [show (16 : Nat) ^ 2 = 256 by norm_num] using this
  · dsimp only
    rw [mulRowFast_bit]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [matOfNatF, Matrix.of_apply]
    congr 2
    have := nibble_bit a 3 k.val (by omega) k.isLt
    simpa [show (16 : Nat) ^ 3 = 4096 by norm_num] using this

private lemma matOfNatF_transMatFast (a : Nat) :
    matOfNatF (transMatFast a) = (matOfNatF a)ᵀ := by
  ext i j
  rw [Matrix.transpose_apply, matOfNatF, matOfNatF, Matrix.of_apply, Matrix.of_apply,
    transMatFast_def]
  rw [pack4_bit _ _ _ _ (by omega) (by omega) (by omega) i j]
  fin_cases i <;>
    (dsimp only;
     rw [packBits4_bit _ _ _ _ (by omega) (by omega) (by omega) (by omega) j];
     fin_cases j <;> (dsimp only; congr 1; omega))

private lemma xor6Nibble_lt (x0 x1 x2 x3 x4 x5 c : Nat) :
    xor6Nibble x0 x1 x2 x3 x4 x5 c < 16 := by
  rw [xor6Nibble_def]
  dsimp only
  omega

private lemma matOfNatF_xorComb6 (g0 g1 g2 g3 g4 g5 c : Nat) :
    matOfNatF (xorComb6 g0 g1 g2 g3 g4 g5 c) =
      ((c % 2 : Nat) : ZMod 2) • matOfNatF g0 +
      ((c / 2 % 2 : Nat) : ZMod 2) • matOfNatF g1 +
      ((c / 4 % 2 : Nat) : ZMod 2) • matOfNatF g2 +
      ((c / 8 % 2 : Nat) : ZMod 2) • matOfNatF g3 +
      ((c / 16 % 2 : Nat) : ZMod 2) • matOfNatF g4 +
      ((c / 32 % 2 : Nat) : ZMod 2) • matOfNatF g5 := by
  ext i j
  simp only [matOfNatF, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    xorComb6_def]
  rw [pack4_bit _ _ _ _ (xor6Nibble_lt ..) (xor6Nibble_lt ..) (xor6Nibble_lt ..) i j]
  have h0 := zmod2_nibble_bit g0 i.val j.val i.isLt j.isLt
  have h1 := zmod2_nibble_bit g1 i.val j.val i.isLt j.isLt
  have h2 := zmod2_nibble_bit g2 i.val j.val i.isLt j.isLt
  have h3 := zmod2_nibble_bit g3 i.val j.val i.isLt j.isLt
  have h4 := zmod2_nibble_bit g4 i.val j.val i.isLt j.isLt
  have h5 := zmod2_nibble_bit g5 i.val j.val i.isLt j.isLt
  fin_cases i <;>
    (dsimp only;
     rw [xor6Nibble_def,
       packBits4_bit _ _ _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
         (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) j];
     fin_cases j <;>
       (dsimp only;
        rw [zmod2_cast_mod2];
        simp only [Nat.cast_add, Nat.cast_mul];
        norm_num at h0 h1 h2 h3 h4 h5 ⊢))
  all_goals rw [h0, h1, h2, h3, h4, h5]

private lemma xor4Nat_lt (a b : Nat) : xor4Nat a b < 16 := by
  rw [xor4Nat_def]; omega

private lemma xor16Nat_lt (a b : Nat) : xor16Nat a b < 65536 := by
  rw [xor16Nat_def]
  have h0 := xor4Nat_lt (a % 16) (b % 16)
  have h1 := xor4Nat_lt (a / 16 % 16) (b / 16 % 16)
  have h2 := xor4Nat_lt (a / 256 % 16) (b / 256 % 16)
  have h3 := xor4Nat_lt (a / 4096 % 16) (b / 4096 % 16)
  omega

private lemma testBit_eq_div_mod_f (n k : Nat) : n.testBit k = decide (n / 2 ^ k % 2 = 1) := by
  rw [Nat.testBit, Nat.and_comm, bit_eq_div_mod_f]
  have hm : n / 2 ^ k % 2 < 2 := Nat.mod_lt _ (by omega)
  interval_cases (n / 2 ^ k % 2) <;> decide

private lemma xor16Nat_eq_xor {a b : Nat} (ha : a < 65536) (hb : b < 65536) :
    xor16Nat a b = a ^^^ b := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 16
  · let i : Fin 4 := ⟨k / 4, by omega⟩
    let j : Fin 4 := ⟨k % 4, by omega⟩
    have h4 : 4 * i.val + j.val = k := by dsimp [i, j]; omega
    rw [testBit_eq_div_mod_f, Nat.testBit_xor, testBit_eq_div_mod_f, testBit_eq_div_mod_f, ← h4]
    rw [xor16Nat_def, pack4_bit _ _ _ _ (xor4Nat_lt ..) (xor4Nat_lt ..) (xor4Nat_lt ..) i j]
    have hstep : ∀ (x y : Nat) (jv : Fin 4),
        xor4Nat x y / 2 ^ jv.val % 2 = (x / 2 ^ jv.val % 2 + y / 2 ^ jv.val % 2) % 2 := by
      intro x y jv
      rw [xor4Nat_def, packBits4_bit _ _ _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
        (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) jv]
      fin_cases jv <;> simp
    have hbit : ∀ (iv jv : Fin 4),
        (match iv with
         | 0 => xor4Nat (a % 16) (b % 16)
         | 1 => xor4Nat (a / 16 % 16) (b / 16 % 16)
         | 2 => xor4Nat (a / 256 % 16) (b / 256 % 16)
         | 3 => xor4Nat (a / 4096 % 16) (b / 4096 % 16)) / 2 ^ jv.val % 2 =
        (a / 2 ^ (4 * iv.val + jv.val) % 2 + b / 2 ^ (4 * iv.val + jv.val) % 2) % 2 := by
      intro iv jv
      fin_cases iv
      · dsimp only
        rw [hstep, show a % 16 = a / 16 ^ 0 % 16 by simp, show b % 16 = b / 16 ^ 0 % 16 by simp,
          nibble_bit a 0 jv.val (by omega) jv.isLt, nibble_bit b 0 jv.val (by omega) jv.isLt]
      · dsimp only
        rw [hstep, show a / 16 % 16 = a / 16 ^ 1 % 16 by simp,
          show b / 16 % 16 = b / 16 ^ 1 % 16 by simp,
          nibble_bit a 1 jv.val (by omega) jv.isLt, nibble_bit b 1 jv.val (by omega) jv.isLt]
      · dsimp only
        rw [hstep, show a / 256 % 16 = a / 16 ^ 2 % 16 by norm_num,
          show b / 256 % 16 = b / 16 ^ 2 % 16 by norm_num,
          nibble_bit a 2 jv.val (by omega) jv.isLt, nibble_bit b 2 jv.val (by omega) jv.isLt]
      · dsimp only
        rw [hstep, show a / 4096 % 16 = a / 16 ^ 3 % 16 by norm_num,
          show b / 4096 % 16 = b / 16 ^ 3 % 16 by norm_num,
          nibble_bit a 3 jv.val (by omega) jv.isLt, nibble_bit b 3 jv.val (by omega) jv.isLt]
    rw [hbit i j]
    have ha1 : a / 2 ^ (4 * i.val + j.val) % 2 < 2 := Nat.mod_lt _ (by omega)
    have hb1 : b / 2 ^ (4 * i.val + j.val) % 2 < 2 := Nat.mod_lt _ (by omega)
    generalize a / 2 ^ (4 * i.val + j.val) % 2 = pa at ha1
    generalize b / 2 ^ (4 * i.val + j.val) % 2 = pb at hb1
    interval_cases pa <;> interval_cases pb <;> decide
  · have hpow : 65536 ≤ 2 ^ k := by
      calc 65536 = 2 ^ 16 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    have hlt1 : xor16Nat a b < 2 ^ k := lt_of_lt_of_le (xor16Nat_lt a b) hpow
    have hlt2 : a ^^^ b < 2 ^ k :=
      lt_of_lt_of_le (Nat.xor_lt_two_pow (n := 16) ha hb) hpow
    rw [Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2]

/-! ### 2. Trace Inner Product Adjointness and Left--Right Lift Transport -/

/-- Left--right multiplication is adjoint to transpose left--right multiplication under
`RankMetric.traceInner`. -/
theorem traceInner_lr (A M B G : Matrix (Fin 4) (Fin 4) (ZMod 2)) :
    RankMetric.traceInner (A * M * B) G = RankMetric.traceInner M (Aᵀ * G * Bᵀ) := by
  rw [RankMetric.traceInner_def, RankMetric.traceInner_def]
  calc ((A * M * B) * Gᵀ).trace
      = (A * (M * B * Gᵀ)).trace := by simp [Matrix.mul_assoc]
    _ = ((M * B * Gᵀ) * A).trace := Matrix.trace_mul_comm A _
    _ = (M * (B * Gᵀ * A)).trace := by simp [Matrix.mul_assoc]
    _ = (M * (Aᵀ * G * Bᵀ)ᵀ).trace := by simp [Matrix.transpose_mul, Matrix.mul_assoc]

private lemma mul_eq_one_comm_f {A B : Matrix (Fin 4) (Fin 4) (ZMod 2)} (h : A * B = 1) :
    B * A = 1 := by
  have hdet : IsUnit A.det := by
    have := congrArg Matrix.det h
    rw [Matrix.det_mul, Matrix.det_one] at this
    exact isUnit_iff_exists_inv.mpr ⟨B.det, this⟩
  have hB : B = A⁻¹ := by
    calc B = 1 * B := (Matrix.one_mul B).symm
      _ = (A⁻¹ * A) * B := by rw [Matrix.nonsing_inv_mul _ hdet]
      _ = A⁻¹ * (A * B) := Matrix.mul_assoc _ _ _
      _ = A⁻¹ := by rw [h, Matrix.mul_one]
  rw [hB, Matrix.nonsing_inv_mul _ hdet]

private lemma mem_rowSpace_iff_vecMul {w : Fin 4 → ZMod 2}
    {M : Matrix (Fin 4) (Fin 4) (ZMod 2)} :
    w ∈ rowSpace M ↔ ∃ v : Fin 4 → ZMod 2, v ᵥ* M = w := by
  constructor
  · intro hw
    rw [rowSpace_def] at hw
    change w ∈ Submodule.span (ZMod 2) (Set.range fun i : Fin 4 ↦ M i) at hw
    rw [Submodule.mem_span_range_iff_exists_fun] at hw
    rcases hw with ⟨v, rfl⟩
    exact ⟨v, by ext j; simp [Matrix.vecMul, dotProduct]⟩
  · rintro ⟨v, rfl⟩
    rw [rowSpace_def]
    have hsum : v ᵥ* M = ∑ i : Fin 4, v i • M i := by ext j; simp [Matrix.vecMul, dotProduct]
    rw [hsum]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- **Left--Right Lift Transport Lemma**: If `A, B ∈ GL(4, 2)` map a subspace `K₁` into `K₂` via
`M ↦ A * M * B`, and `K₁` admits no row-space-avoiding linear map on its rank-`2` matrices, then
neither does `K₂`. -/
theorem no_lift_of_lr_hom
    {K₁ K₂ : Submodule (ZMod 2) (Matrix (Fin 4) (Fin 4) (ZMod 2))}
    {A Ainv B Binv : Matrix (Fin 4) (Fin 4) (ZMod 2)}
    (hA : A * Ainv = 1) (hB : B * Binv = 1)
    (hmap : ∀ M : K₁, A * M.1 * B ∈ K₂)
    (hNo1 : ¬ ∃ R : K₁ →ₗ[ZMod 2] (Fin 4 → ZMod 2),
      ∀ M : K₁, M.1.rank = 2 → R M ∉ rowSpace M.1) :
    ¬ ∃ R : K₂ →ₗ[ZMod 2] (Fin 4 → ZMod 2),
      ∀ N : K₂, N.1.rank = 2 → R N ∉ rowSpace N.1 := by
  rintro ⟨R, hAvoid⟩
  have hAL : Ainv * A = 1 := mul_eq_one_comm_f hA
  have hBL : Binv * B = 1 := mul_eq_one_comm_f hB
  let R' : K₁ →ₗ[ZMod 2] (Fin 4 → ZMod 2) :=
    { toFun := fun M ↦ R ⟨A * M.1 * B, hmap M⟩ ᵥ* Binv
      map_add' := fun M₁ M₂ ↦ by
        have h : (⟨A * (M₁.1 + M₂.1) * B, hmap (M₁ + M₂)⟩ : K₂) =
            ⟨A * M₁.1 * B, hmap M₁⟩ + ⟨A * M₂.1 * B, hmap M₂⟩ := by
          ext; simp [Matrix.mul_add, Matrix.add_mul]
        change R ⟨A * (M₁.1 + M₂.1) * B, _⟩ ᵥ* Binv = _
        rw [h, map_add, Matrix.add_vecMul]
      map_smul' := fun c M ↦ by
        have h : (⟨A * (c • M.1) * B, hmap (c • M)⟩ : K₂) = c • ⟨A * M.1 * B, hmap M⟩ := by
          ext; simp
        change R ⟨A * (c • M.1) * B, _⟩ ᵥ* Binv = _
        rw [h, map_smul, Matrix.smul_vecMul]; rfl }
  apply hNo1
  refine ⟨R', fun M hrank hmem ↦ ?_⟩
  rcases mem_rowSpace_iff_vecMul.mp hmem with ⟨u, hu⟩
  have hRmem : R ⟨A * M.1 * B, hmap M⟩ ∈ rowSpace (A * M.1 * B) := by
    rw [mem_rowSpace_iff_vecMul]
    refine ⟨u ᵥ* Ainv, ?_⟩
    calc (u ᵥ* Ainv) ᵥ* (A * M.1 * B)
        = u ᵥ* (Ainv * (A * M.1 * B)) := Matrix.vecMul_vecMul _ _ _
      _ = u ᵥ* ((Ainv * A) * (M.1 * B)) := by simp [Matrix.mul_assoc]
      _ = (u ᵥ* M.1) ᵥ* B := by rw [hAL, Matrix.one_mul, ← Matrix.vecMul_vecMul]
      _ = R' M ᵥ* B := by rw [hu]
      _ = (R ⟨A * M.1 * B, hmap M⟩ ᵥ* Binv) ᵥ* B := rfl
      _ = R ⟨A * M.1 * B, hmap M⟩ := by rw [Matrix.vecMul_vecMul, hBL, Matrix.vecMul_one]
  have hrank' : (A * M.1 * B).rank = 2 := by
    have hAdet : IsUnit A.det := by
      have := congrArg Matrix.det hA
      rw [Matrix.det_mul, Matrix.det_one] at this
      exact isUnit_iff_exists_inv.mpr ⟨Ainv.det, this⟩
    have hBdet : IsUnit B.det := by
      have := congrArg Matrix.det hB
      rw [Matrix.det_mul, Matrix.det_one] at this
      exact isUnit_iff_exists_inv.mpr ⟨Binv.det, this⟩
    rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hBdet,
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ hAdet, hrank]
  exact hAvoid ⟨A * M.1 * B, hmap M⟩ hrank' hRmem

/-! ### 3. Soundness of the `70`-Triangle Orbit-Reduction Certificate -/

private lemma traceInner_add_right (M X Y : Matrix (Fin 4) (Fin 4) (ZMod 2)) :
    RankMetric.traceInner M (X + Y) =
      RankMetric.traceInner M X + RankMetric.traceInner M Y := by
  simp only [RankMetric.traceInner_eq_sum, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

private lemma traceInner_smul_right (M X : Matrix (Fin 4) (Fin 4) (ZMod 2)) (c : ZMod 2) :
    RankMetric.traceInner M (c • X) = c * RankMetric.traceInner M X := by
  simp only [RankMetric.traceInner_eq_sum, Matrix.smul_apply, smul_eq_mul, mul_left_comm,
    ← Finset.mul_sum]

private lemma fieldOrbitRepNat_eq (oi : Fin 4) :
    fieldOrbitRepNat oi.val = ((fieldOrbitRep oi).1.toNat, (fieldOrbitRep oi).2.toNat) := by
  rw [fieldOrbitRepNat_def, fieldOrbitRep_apply]
  fin_cases oi <;> decide

private lemma checkAnn6_sound {r1 r2 matAt matBt : Nat} :
    ∀ {gs cs : List Nat},
      checkAnn6 r1 r2 matAt matBt gs cs = true →
      ∀ g ∈ gs, ∃ c, mulMatFast (mulMatFast matAt g) matBt =
        xorComb6 0x829f 0x41de 0x29f7 0x1dea r1 r2 c
  | [], [], _, _, hg => by simp at hg
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | g0 :: gs, c0 :: cs, h, g, hg => by
    rw [checkAnn6_cons_cons] at h
    split_ifs at h with hcond
    simp only [Bool.and_eq_true, Nat.beq_eq] at hcond
    rcases List.mem_cons.mp hg with rfl | hg'
    · exact ⟨c0, hcond.2⟩
    · exact checkAnn6_sound h g hg'

private lemma checkFieldOrbitCert_sound {cert : FieldOrbitCert}
    (hc : checkFieldOrbitCert cert = true)
    {u v : Fin 4096} (hu : cert.u = u.val) (hv : cert.v = v.val) :
    ∃ (oi : Fin 4) (A Ainv B Binv : Matrix (Fin 4) (Fin 4) (ZMod 2)),
      A * Ainv = 1 ∧ B * Binv = 1 ∧
      ∀ M : fieldKernel (fieldOrbitRep oi).1 (fieldOrbitRep oi).2,
        A * M.1 * B ∈ mrdField ∧
        RankMetric.traceInner (A * M.1 * B) (matOfUInt16 (rowZeroEmbed u)) = 0 ∧
        RankMetric.traceInner (A * M.1 * B) (matOfUInt16 (rowZeroEmbed v)) = 0 := by
  rw [checkFieldOrbitCert_def] at hc
  dsimp only at hc
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨⟨horb, _⟩, _⟩, _⟩, _⟩, hAeq⟩, hBeq⟩, hann⟩
  let oi : Fin 4 := ⟨cert.orbIdx, horb⟩
  let A := matOfNatF cert.matA
  let Ainv := matOfNatF cert.matAinv
  let B := matOfNatF cert.matB
  let Binv := matOfNatF cert.matBinv
  refine ⟨oi, A, Ainv, B, Binv, ?_, ?_, ?_⟩
  · change matOfNatF cert.matA * matOfNatF cert.matAinv = 1
    rw [← matOfNatF_mulMatFast, hAeq, matOfNatF_id]
  · change matOfNatF cert.matB * matOfNatF cert.matBinv = 1
    rw [← matOfNatF_mulMatFast, hBeq, matOfNatF_id]
  · intro M
    have hM := (mem_fieldKernel_iff _ _ _).mp M.2
    rcases hM with ⟨hM_mrd, hM_r1, hM_r2⟩
    have hM_basis : ∀ i : Fin 4,
        RankMetric.traceInner M.1 (matOfUInt16 (spreadFieldBasis i)) = 0 := by
      intro i
      rw [mrdField_def, RankMetric.mem_delsarteDual_iff, spreadField_def] at hM_mrd
      rw [RankMetric.traceInner_comm]
      exact hM_mrd _ (Submodule.subset_span ⟨i, rfl⟩)
    have hM_g0 : RankMetric.traceInner M.1 (matOfNatF 0x829f) = 0 := by
      have h0 := hM_basis 0
      simpa [spreadFieldBasis_apply, ← matOfNatF_eq_matOfUInt16] using h0
    have hM_g1 : RankMetric.traceInner M.1 (matOfNatF 0x41de) = 0 := by
      have h1 := hM_basis 1
      simpa [spreadFieldBasis_apply, ← matOfNatF_eq_matOfUInt16] using h1
    have hM_g2 : RankMetric.traceInner M.1 (matOfNatF 0x29f7) = 0 := by
      have h2 := hM_basis 2
      simpa [spreadFieldBasis_apply, ← matOfNatF_eq_matOfUInt16] using h2
    have hM_g3 : RankMetric.traceInner M.1 (matOfNatF 0x1dea) = 0 := by
      have h3 := hM_basis 3
      simpa [spreadFieldBasis_apply, ← matOfNatF_eq_matOfUInt16] using h3
    have hrep := fieldOrbitRepNat_eq oi
    have hrep1 : (fieldOrbitRepNat cert.orbIdx).1 = (fieldOrbitRep oi).1.toNat :=
      congrArg Prod.fst hrep
    have hrep2 : (fieldOrbitRepNat cert.orbIdx).2 = (fieldOrbitRep oi).2.toNat :=
      congrArg Prod.snd hrep
    have hM_g4 : RankMetric.traceInner M.1 (matOfNatF (fieldOrbitRepNat cert.orbIdx).1) = 0 := by
      rw [hrep1, matOfNatF_eq_matOfUInt16]; exact hM_r1
    have hM_g5 : RankMetric.traceInner M.1 (matOfNatF (fieldOrbitRepNat cert.orbIdx).2) = 0 := by
      rw [hrep2, matOfNatF_eq_matOfUInt16]; exact hM_r2
    have horth : ∀ g ∈ [0x829f, 0x41de, 0x29f7, 0x1dea, cert.u * 16, cert.v * 16],
        RankMetric.traceInner (A * M.1 * B) (matOfNatF g) = 0 := by
      intro g hg
      obtain ⟨c, hceq⟩ := checkAnn6_sound hann g hg
      rw [traceInner_lr]
      have hprod : Aᵀ * matOfNatF g * Bᵀ =
          matOfNatF (xorComb6 0x829f 0x41de 0x29f7 0x1dea
            (fieldOrbitRepNat cert.orbIdx).1 (fieldOrbitRepNat cert.orbIdx).2 c) := by
        dsimp only [A, B]
        rw [← matOfNatF_transMatFast, ← matOfNatF_transMatFast,
          ← matOfNatF_mulMatFast, ← matOfNatF_mulMatFast, hceq]
      rw [hprod, matOfNatF_xorComb6]
      simp only [traceInner_add_right, traceInner_smul_right,
        hM_g0, hM_g1, hM_g2, hM_g3, hM_g4, hM_g5, mul_zero, add_zero]
    refine ⟨?_, ?_, ?_⟩
    · rw [mrdField_def, RankMetric.mem_delsarteDual_iff, spreadField_def]
      intro X hX
      induction hX using Submodule.span_induction with
      | mem Y hY =>
        rcases hY with ⟨i, rfl⟩
        dsimp only
        rw [RankMetric.traceInner_comm, ← matOfNatF_eq_matOfUInt16]
        fin_cases i <;> exact horth _ (by simp [spreadFieldBasis_apply])
      | zero => simp [RankMetric.traceInner_eq_sum]
      | add X₁ X₂ _ _ h₁ h₂ =>
        rw [RankMetric.traceInner_comm, traceInner_add_right,
          RankMetric.traceInner_comm _ X₁, RankMetric.traceInner_comm _ X₂, h₁, h₂, add_zero]
      | smul c X₁ _ h₁ =>
        rw [RankMetric.traceInner_comm, traceInner_smul_right,
          RankMetric.traceInner_comm _ X₁, h₁, mul_zero]
    · rw [← matOfNatF_rowZeroEmbed, ← hu]
      exact horth _ (by simp)
    · rw [← matOfNatF_rowZeroEmbed, ← hv]
      exact horth _ (by simp)

private lemma memNatList_of_mem {x : Nat} :
    ∀ {xs : List Nat}, x ∈ xs → memNatList x xs = true
  | [], h => by simp at h
  | y :: ys, h => by
    rw [memNatList_cons]
    rcases List.mem_cons.mp h with rfl | hy
    · simp
    · split_ifs
      · rfl
      · exact memNatList_of_mem hy

private lemma exists_mem_of_hasCertPair {u v : Nat} :
    ∀ {certs : List FieldOrbitCert},
      hasCertPair u v certs = true → ∃ c ∈ certs, c.u = u ∧ c.v = v
  | [], h => by simp at h
  | c :: cs, h => by
    rw [hasCertPair_cons] at h
    split_ifs at h with hcond
    · simp only [Bool.and_eq_true, Nat.beq_eq] at hcond
      exact ⟨c, List.mem_cons_self .., hcond.1, hcond.2⟩
    · obtain ⟨c', hc', hu, hv⟩ := exists_mem_of_hasCertPair h
      exact ⟨c', List.mem_cons_of_mem _ hc', hu, hv⟩

private lemma checkFieldOrbitCert_of_mem :
    ∀ {certs : List FieldOrbitCert},
      checkFieldOrbitCerts certs = true → ∀ c ∈ certs, checkFieldOrbitCert c = true
  | [], _, _, h => by simp at h
  | c0 :: cs, hall, c, hmem => by
    rw [checkFieldOrbitCerts_cons] at hall
    split_ifs at hall with hc0
    rcases List.mem_cons.mp hmem with rfl | htail
    · exact hc0
    · exact checkFieldOrbitCert_of_mem hall c htail

private lemma checkTrianglesForU_sound {u : Nat} {allowed : List Nat}
    {certs : List FieldOrbitCert} :
    ∀ {vs : List Nat},
      checkTrianglesForU u allowed certs vs = true →
      ∀ v ∈ vs, u < v → v < xor16Nat u v → xor16Nat u v ∈ allowed →
        hasCertPair u v certs = true
  | [], _, _, hv, _, _, _ => by simp at hv
  | v0 :: vs, h, v, hv, huv, hvw, hw => by
    rw [checkTrianglesForU_cons] at h
    dsimp only at h
    rcases List.mem_cons.mp hv with rfl | htail
    · have hcond : (Nat.blt u v && Nat.blt v (xor16Nat u v) &&
          memNatList (xor16Nat u v) allowed) = true := by
        simp only [Bool.and_eq_true, Nat.blt_eq]
        exact ⟨⟨huv, hvw⟩, memNatList_of_mem hw⟩
      rw [hcond] at h
      simp only [↓reduceIte] at h
      split_ifs at h with hhas
      exact hhas
    · split_ifs at h <;> exact checkTrianglesForU_sound h v htail huv hvw hw

private lemma checkTrianglesLoop_sound {allowed : List Nat} {certs : List FieldOrbitCert} :
    ∀ {us : List Nat},
      checkTrianglesLoop allowed certs us = true →
      ∀ u ∈ us, ∀ v ∈ allowed, u < v → v < xor16Nat u v → xor16Nat u v ∈ allowed →
        hasCertPair u v certs = true
  | [], _, _, hu, _, _, _, _, _ => by simp at hu
  | u0 :: us, h, u, hu, v, hv, huv, hvw, hw => by
    rw [checkTrianglesLoop_cons] at h
    split_ifs at h with hu0
    rcases List.mem_cons.mp hu with rfl | htail
    · exact checkTrianglesForU_sound hu0 v hv huv hvw hw
    · exact checkTrianglesLoop_sound h u htail v hv huv hvw hw

private lemma exists_cert_of_triangle {u v : Fin 4096}
    (hu : u.val ∈ allowedField) (hv : v.val ∈ allowedField)
    (hw : (xorFin4096 u v).val ∈ allowedField)
    (huv : u.val < v.val) (hvw : v.val < (xorFin4096 u v).val) :
    ∃ cert ∈ fieldOrbitCerts,
      cert.u = u.val ∧ cert.v = v.val ∧ checkFieldOrbitCert cert = true := by
  have hxor : xor16Nat u.val v.val = (xorFin4096 u v).val := by
    rw [xorFin4096_val]
    exact xor16Nat_eq_xor (lt_trans u.isLt (by norm_num)) (lt_trans v.isLt (by norm_num))
  have hcov : checkTrianglesLoop allowedField fieldOrbitCerts allowedField = true := by
    rw [← checkTrianglesCovered_def]; exact checkTrianglesCovered_ok
  have hhas : hasCertPair u.val v.val fieldOrbitCerts = true :=
    checkTrianglesLoop_sound hcov u.val hu v.val hv huv (hxor.symm ▸ hvw) (hxor.symm ▸ hw)
  obtain ⟨cert, hmem, hcu, hcv⟩ := exists_mem_of_hasCertPair hhas
  exact ⟨cert, hmem, hcu, hcv, checkFieldOrbitCert_of_mem checkFieldOrbitCerts_ok cert hmem⟩

/-! ### 4. Canonical Triangle Sorting and Elimination of `mrdField` -/

private lemma xorFin4096_assoc (x y z : Fin 4096) :
    xorFin4096 (xorFin4096 x y) z = xorFin4096 x (xorFin4096 y z) := by
  apply Fin.ext
  simp [Nat.xor_assoc]

private lemma xorFin4096_cancel_left (x y : Fin 4096) :
    xorFin4096 x (xorFin4096 x y) = y := by
  rw [← xorFin4096_assoc, xorFin4096_self, xorFin4096_zero_left]

private lemma xorFin4096_cancel_right (x y : Fin 4096) :
    xorFin4096 (xorFin4096 x y) y = x := by
  rw [xorFin4096_assoc, xorFin4096_self, xorFin4096_zero_right]

private lemma traceInner_rowZeroEmbed_xor {M : Matrix (Fin 4) (Fin 4) (ZMod 2)}
    {x y : Fin 4096}
    (hx : RankMetric.traceInner M (matOfUInt16 (rowZeroEmbed x)) = 0)
    (hy : RankMetric.traceInner M (matOfUInt16 (rowZeroEmbed y)) = 0) :
    RankMetric.traceInner M (matOfUInt16 (rowZeroEmbed (xorFin4096 x y))) = 0 := by
  rw [rowZeroEmbed_xor, matOfUInt16_xor, traceInner_add_right, hx, hy, add_zero]

private lemma exists_canonical_triangle {a b : Fin 4096}
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hab : a ≠ b)
    {K : Submodule (ZMod 2) (Matrix (Fin 4) (Fin 4) (ZMod 2))}
    (hK : ∀ M, M ∈ K ↔
      M ∈ mrdField ∧
      RankMetric.traceInner M (matOfUInt16 (rowZeroEmbed a)) = 0 ∧
      RankMetric.traceInner M (matOfUInt16 (rowZeroEmbed b)) = 0) :
    ∃ u v : Fin 4096,
      u ∈ ({a, b, xorFin4096 a b} : Finset (Fin 4096)) ∧
      v ∈ ({a, b, xorFin4096 a b} : Finset (Fin 4096)) ∧
      xorFin4096 u v ∈ ({a, b, xorFin4096 a b} : Finset (Fin 4096)) ∧
      u.val < v.val ∧ v.val < (xorFin4096 u v).val ∧
      ∀ M, M ∈ mrdField →
        RankMetric.traceInner M (matOfUInt16 (rowZeroEmbed u)) = 0 →
        RankMetric.traceInner M (matOfUInt16 (rowZeroEmbed v)) = 0 → M ∈ K := by
  set c := xorFin4096 a b
  have hac : a ≠ c := by
    intro h
    apply hb0
    calc b = xorFin4096 a c := (xorFin4096_cancel_left a b).symm
      _ = xorFin4096 a a := by rw [← h]
      _ = 0 := xorFin4096_self a
  have hbc : b ≠ c := by
    intro h
    apply ha0
    calc a = xorFin4096 c b := (xorFin4096_cancel_right a b).symm
      _ = xorFin4096 b b := by rw [← h]
      _ = 0 := xorFin4096_self b
  have hab_ne : a.val ≠ b.val := fun h ↦ hab (Fin.ext h)
  have hac_ne : a.val ≠ c.val := fun h ↦ hac (Fin.ext h)
  have hbc_ne : b.val ≠ c.val := fun h ↦ hbc (Fin.ext h)
  have hxc_ab : xorFin4096 a b = c := rfl
  have hxc_ba : xorFin4096 b a = c := xorFin4096_comm b a
  have hxc_ac : xorFin4096 a c = b := xorFin4096_cancel_left a b
  have hxc_ca : xorFin4096 c a = b := (xorFin4096_comm c a).trans hxc_ac
  have hxc_bc : xorFin4096 b c = a := by
    rw [xorFin4096_comm]; exact xorFin4096_cancel_right a b
  have hxc_cb : xorFin4096 c b = a := xorFin4096_cancel_right a b
  by_cases h1 : a.val < b.val
  · by_cases h2 : b.val < c.val
    · refine ⟨a, b, by simp, by simp, by simp [hxc_ab, c], h1, by rwa [hxc_ab], ?_⟩
      intro M hm ha hb; exact (hK M).mpr ⟨hm, ha, hb⟩
    · by_cases h3 : a.val < c.val
      · refine ⟨a, c, by simp, by simp [c], by simp [hxc_ac], h3, by rw [hxc_ac]; omega, ?_⟩
        intro M hm ha hc
        refine (hK M).mpr ⟨hm, ha, ?_⟩
        rw [← hxc_ac]; exact traceInner_rowZeroEmbed_xor ha hc
      · refine ⟨c, a, by simp [c], by simp, by simp [hxc_ca], by omega, by rwa [hxc_ca], ?_⟩
        intro M hm hc ha
        refine (hK M).mpr ⟨hm, ha, ?_⟩
        rw [← hxc_ca]; exact traceInner_rowZeroEmbed_xor hc ha
  · by_cases h2 : a.val < c.val
    · refine ⟨b, a, by simp, by simp, by simp [hxc_ba, c], by omega, by rwa [hxc_ba], ?_⟩
      intro M hm hb ha; exact (hK M).mpr ⟨hm, ha, hb⟩
    · by_cases h3 : b.val < c.val
      · refine ⟨b, c, by simp, by simp [c], by simp [hxc_bc], h3, by rw [hxc_bc]; omega, ?_⟩
        intro M hm hb hc
        refine (hK M).mpr ⟨hm, ?_, hb⟩
        rw [← hxc_bc]; exact traceInner_rowZeroEmbed_xor hb hc
      · refine ⟨c, b, by simp [c], by simp, by simp [hxc_cb], by omega, by rw [hxc_cb]; omega, ?_⟩
        intro M hm hc hb
        refine (hK M).mpr ⟨hm, ?_, hb⟩
        rw [← hxc_cb]; exact traceInner_rowZeroEmbed_xor hc hb

private lemma spreadTableField_matches :
    ∀ k : Fin 16,
      spreadTableField.get k.val = (spreadElem spreadFieldBasis (UInt8.ofNat k.val)).toNat := by
  intro k
  rw [SpreadTable16.get_def, spreadTableField_def, spreadElem_def, spreadFieldBasis_def]
  fin_cases k <;> decide

/-- **Field-Class Elimination**: The Delsarte dual `mrdField` of the field-class binary
`[4 × 4, 4, 4]` spread code admits no kernel lift. -/
theorem not_hasKernelLift_mrdField : ¬ HasKernelLift mrdField := by
  intro hlift
  rw [mrdField_def, spreadField_def] at hlift
  have hS : IsSpreadCode4
      (Submodule.span (ZMod 2) (Set.range (fun i : Fin 4 ↦ matOfUInt16 (spreadFieldBasis i)))) := by
    rw [← spreadField_def]; exact isSpreadCode4_spreadField
  obtain ⟨K, a, b, ha0, hb0, hab, hK_iff, ⟨R, hTriple⟩, hgood⟩ :=
    exists_two_good_cosets_of_spreadCode4 spreadFieldBasis hS hlift
  have hK_mrd : ∀ M, M ∈ K ↔
      M ∈ mrdField ∧
      RankMetric.traceInner M (matOfUInt16 (rowZeroEmbed a)) = 0 ∧
      RankMetric.traceInner M (matOfUInt16 (rowZeroEmbed b)) = 0 := by
    intro M
    simpa only [mrdField_def, spreadField_def] using hK_iff M
  have hmem_allowed : ∀ w ∈ ({a, b, xorFin4096 a b} : Finset (Fin 4096)), w ≠ 0 →
      w.val ∈ allowedField := by
    intro w hw hw0
    by_contra hnot
    obtain ⟨k, hk, hrk⟩ := exists_rank_le_two_of_checkCosetCert spreadTableField_matches
      certField_shape checkCosetCert_certField hw0 hnot
    have hge := hgood w hw k hk
    omega
  obtain ⟨u, v, hu_tri, hv_tri, hw_tri, huv_lt, hvw_lt, hK_of_uv⟩ :=
    exists_canonical_triangle ha0 hb0 hab hK_mrd
  have hu_ne0 : u ≠ 0 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu_tri
    rcases hu_tri with rfl | rfl | rfl
    · exact ha0
    · exact hb0
    · exact xorFin4096_ne_zero_of_ne hab
  have hv_ne0 : v ≠ 0 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv_tri
    rcases hv_tri with rfl | rfl | rfl
    · exact ha0
    · exact hb0
    · exact xorFin4096_ne_zero_of_ne hab
  have hw_ne0 : xorFin4096 u v ≠ 0 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw_tri
    rcases hw_tri with h | h | h <;> rw [h]
    · exact ha0
    · exact hb0
    · exact xorFin4096_ne_zero_of_ne hab
  have hu_mem : u.val ∈ allowedField := hmem_allowed u hu_tri hu_ne0
  have hv_mem : v.val ∈ allowedField := hmem_allowed v hv_tri hv_ne0
  have hw_mem : (xorFin4096 u v).val ∈ allowedField := hmem_allowed (xorFin4096 u v) hw_tri hw_ne0
  obtain ⟨cert, _, hcu, hcv, hcert_ok⟩ :=
    exists_cert_of_triangle hu_mem hv_mem hw_mem huv_lt hvw_lt
  obtain ⟨oi, A, Ainv, B, Binv, hA, hB, hmap⟩ := checkFieldOrbitCert_sound hcert_ok hcu hcv
  have hAvoid : ∀ N : K, N.1.rank = 2 → R N ∉ rowSpace N.1 := by
    have hT := (isKernelLiftTriple_iff _ _ _).mp hTriple
    exact hT.2.2.2
  have hNoK := no_lift_of_lr_hom hA hB
    (fun M ↦ let hm := hmap M; hK_of_uv (A * M.1 * B) hm.1 hm.2.1 hm.2.2)
    (no_lift_fieldOrbitRep oi)
  exact hNoK ⟨R, hAvoid⟩

end Papers.arxiv_2608_08478
