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
public import Papers.arxiv_2608_08478.Reduction
public import Papers.arxiv_2608_08478.KernelFilterNonFieldData

import Papers.arxiv_2608_08478.SpreadClassification
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Dual-Coset Rank Filter and Elimination of Non-Field Spread Classes II and III

This module builds a reusable dual-coset rank filtering framework over `UInt16` and proves under
standard Lean axioms that neither of the two non-field binary `[4 × 4, 12, 2]` MRD codes
(`mrdII` and `mrdIII`) admits a kernel-lift pair `(K, R)`.

The reusable framework (`mulVecU16`, `rank_le_two_of_two_ker_u16`, `spreadElem`, `xorFin4096`,
`rowZeroEmbed`, `exists_two_good_cosets_of_hasKernelLift`, `exists_two_good_cosets_of_spreadCode4`,
and `exists_rank_le_two_of_checkCosetCert`) is also designed to be imported directly by the
field-class elimination module.

## Main declarations

* `Papers.arxiv_2608_08478.vecOfU8`, `Papers.arxiv_2608_08478.mulVecU16`,
  `Papers.arxiv_2608_08478.rank_le_two_of_two_ker_u16`: 4-bit vector multiplication on `UInt16`
  matrices and the two-kernel-vector rank-`≤ 2` criterion.
* `Papers.arxiv_2608_08478.spreadElem`, `Papers.arxiv_2608_08478.matOfUInt16_spreadElem_mem`:
  4-bit indexing of the `16` elements of a spread code from its `4` basis words.
* `Papers.arxiv_2608_08478.xorFin4096`, `Papers.arxiv_2608_08478.rowZeroEmbed`,
  `Papers.arxiv_2608_08478.rowZeroEmbed_mem_spread_eq_zero`: canonical zero-first-row
  `12`-dimensional complement valid for every binary `[4 × 4, 4, 4]` spread code.
* `Papers.arxiv_2608_08478.exists_two_good_cosets_of_hasKernelLift`,
  `Papers.arxiv_2608_08478.exists_two_good_cosets_of_spreadCode4`: master dual-coset existence
  theorem producing a pair `(a, b)` of distinct nonzero cosets whose span in `K^\perp` has minimum
  rank `≥ 3`.
* `Papers.arxiv_2608_08478.exists_rank_le_two_of_checkCosetCert`: soundness of the packed
  witness-table verifier `checkCosetCert`.
* `Papers.arxiv_2608_08478.not_hasKernelLift_mrdII`: `mrdII` admits no kernel lift.
* `Papers.arxiv_2608_08478.not_hasKernelLift_mrdIII`: `mrdIII` admits no kernel lift.

## Source correspondence

* `main.tex` (`arXiv:2608.08478v2`), Section 5 (lines 285--320),
  elimination of the non-field MRD classes II and III.

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2608_08478

/-! ### 1. 4-Bit Vectors, `mulVecU16`, and Two-Kernel Rank-`≤ 2` Criterion -/

/-- Decode the low 4 bits of a `UInt8` into a binary 4-vector `Fin 4 → ZMod 2`. -/
def vecOfU8 (v : UInt8) : Fin 4 → ZMod 2 :=
  fun j ↦ if (v.toNat >>> j.val) &&& 1 = 1 then 1 else 0

/-- Unfolding characterization of `vecOfU8`. -/
theorem vecOfU8_def (v : UInt8) :
    vecOfU8 v = fun j : Fin 4 ↦ if (v.toNat >>> j.val) &&& 1 = 1 then 1 else 0 := by
  rfl

@[simp] theorem vecOfU8_apply (v : UInt8) (j : Fin 4) :
    vecOfU8 v j = if (v.toNat >>> j.val) &&& 1 = 1 then 1 else 0 := by
  rfl

@[simp] theorem vecOfU8_zero : vecOfU8 0 = 0 := by
  ext j; simp [vecOfU8_apply]

/-- `vecOfU8` is injective on 4-bit integers (`< 16`). -/
theorem vecOfU8_inj {u v : UInt8} (hu : u < 16) (hv : v < 16)
    (h : vecOfU8 u = vecOfU8 v) : u = v := by
  apply UInt8.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 4
  · let j : Fin 4 := ⟨k, hk⟩
    have hj := congr_fun h j
    simp only [vecOfU8_apply] at hj
    have hj' : (if (u.toNat >>> k) &&& 1 = 1 then (1 : ZMod 2) else 0) =
        (if (v.toNat >>> k) &&& 1 = 1 then 1 else 0) := hj
    have hEq : ((u.toNat >>> k) &&& 1 = 1) ↔ ((v.toNat >>> k) &&& 1 = 1) := by
      by_cases hu' : (u.toNat >>> k) &&& 1 = 1 <;>
        by_cases hv' : (v.toNat >>> k) &&& 1 = 1 <;> simp_all
    have htb : ∀ n : ℕ, n.testBit k = decide ((n >>> k) &&& 1 = 1) := fun n ↦ by
      rw [Nat.testBit, Nat.and_comm, Nat.and_one_is_mod]
      have hm : (n >>> k) % 2 < 2 := Nat.mod_lt _ (by omega)
      interval_cases ((n >>> k) % 2) <;> decide
    rw [htb u.toNat, htb v.toNat, decide_eq_decide]
    exact hEq
  · have hpow : 16 ≤ 2 ^ k := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    have hu' : u.toNat < 2 ^ k := lt_of_lt_of_le (hu : u.toNat < 16) hpow
    have hv' : v.toNat < 2 ^ k := lt_of_lt_of_le (hv : v.toNat < 16) hpow
    rw [Nat.testBit_lt_two_pow hu', Nat.testBit_lt_two_pow hv']

/-- Multiply the `4 × 4` binary matrix `matOfUInt16 m` on the left against the 4-bit vector `v`,
returning the 4-bit result as a `UInt8` in `{0, ..., 15}`. -/
def mulVecU16 (m : UInt16) (v : UInt8) : UInt8 :=
  let r0 := dot4Nat (m.toNat % 16) v.toNat
  let r1 := dot4Nat (m.toNat / 16 % 16) v.toNat
  let r2 := dot4Nat (m.toNat / 256 % 16) v.toNat
  let r3 := dot4Nat (m.toNat / 4096 % 16) v.toNat
  UInt8.ofNat (r0 + 2 * r1 + 4 * r2 + 8 * r3)

/-- Unfolding characterization of `mulVecU16`. -/
theorem mulVecU16_def (m : UInt16) (v : UInt8) :
    mulVecU16 m v =
      UInt8.ofNat
        (dot4Nat (m.toNat % 16) v.toNat +
          2 * dot4Nat (m.toNat / 16 % 16) v.toNat +
          4 * dot4Nat (m.toNat / 256 % 16) v.toNat +
          8 * dot4Nat (m.toNat / 4096 % 16) v.toNat) := by
  rfl

private lemma bit_eq_div_mod (n k : ℕ) : (n >>> k) &&& 1 = n / 2 ^ k % 2 := by
  rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]

private lemma dot4Nat_lt_two (a v : ℕ) : dot4Nat a v < 2 := by
  rw [dot4Nat_def]; exact Nat.mod_lt _ (by omega)

private lemma mulVecU16_lt_16 (m : UInt16) (v : UInt8) : mulVecU16 m v < 16 := by
  rw [mulVecU16_def]
  have h0 := dot4Nat_lt_two (m.toNat % 16) v.toNat
  have h1 := dot4Nat_lt_two (m.toNat / 16 % 16) v.toNat
  have h2 := dot4Nat_lt_two (m.toNat / 256 % 16) v.toNat
  have h3 := dot4Nat_lt_two (m.toNat / 4096 % 16) v.toNat
  change (dot4Nat _ _ + 2 * dot4Nat _ _ + 4 * dot4Nat _ _ + 8 * dot4Nat _ _) % 256 < 16
  omega

private lemma zmod2_ite_eq_natCast (b : ℕ) (hb : b < 2) :
    (if b = 1 then (1 : ZMod 2) else 0) = (b : ZMod 2) := by
  interval_cases b <;> decide

private lemma dot4Nat_cast_zmod2 (a v : ℕ) :
    ((dot4Nat a v : ℕ) : ZMod 2) =
      ((a % 2 : ℕ) : ZMod 2) * ((v % 2 : ℕ) : ZMod 2) +
      ((a / 2 % 2 : ℕ) : ZMod 2) * ((v / 2 % 2 : ℕ) : ZMod 2) +
      ((a / 4 % 2 : ℕ) : ZMod 2) * ((v / 4 % 2 : ℕ) : ZMod 2) +
      ((a / 8 % 2 : ℕ) : ZMod 2) * ((v / 8 % 2 : ℕ) : ZMod 2) := by
  rw [dot4Nat_def]
  have hmod : ∀ n : ℕ, ((n % 2 : ℕ) : ZMod 2) = (n : ZMod 2) := fun n ↦ by
    simp
  rw [hmod]
  push_cast
  rfl

/-- `mulVecU16` matches matrix-vector multiplication `matOfUInt16 m *ᵥ vecOfU8 v` over `ZMod 2`. -/
theorem vecOfU8_mulVecU16 (m : UInt16) (v : UInt8) :
    vecOfU8 (mulVecU16 m v) = (matOfUInt16 m) *ᵥ (vecOfU8 v) := by
  ext i
  rw [vecOfU8_apply, mulVecU16_def, bit_eq_div_mod]
  set r0 := dot4Nat (m.toNat % 16) v.toNat
  set r1 := dot4Nat (m.toNat / 16 % 16) v.toNat
  set r2 := dot4Nat (m.toNat / 256 % 16) v.toNat
  set r3 := dot4Nat (m.toNat / 4096 % 16) v.toNat
  have hr0 : r0 < 2 := dot4Nat_lt_two _ _
  have hr1 : r1 < 2 := dot4Nat_lt_two _ _
  have hr2 : r2 < 2 := dot4Nat_lt_two _ _
  have hr3 : r3 < 2 := dot4Nat_lt_two _ _
  have hval : (UInt8.ofNat (r0 + 2 * r1 + 4 * r2 + 8 * r3)).toNat =
      r0 + 2 * r1 + 4 * r2 + 8 * r3 := by
    change (r0 + 2 * r1 + 4 * r2 + 8 * r3) % 256 = _
    omega
  rw [hval, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  simp only [matOfUInt16_apply, vecOfU8_apply, bit_eq_div_mod]
  have hcast : ∀ a b : ℕ,
      (if a % 2 = 1 then (1 : ZMod 2) else 0) * (if b % 2 = 1 then (1 : ZMod 2) else 0) =
        ((a % 2 : ℕ) : ZMod 2) * ((b % 2 : ℕ) : ZMod 2) := fun a b ↦ by
    rw [zmod2_ite_eq_natCast _ (Nat.mod_lt _ (by omega)),
      zmod2_ite_eq_natCast _ (Nat.mod_lt _ (by omega))]
  have hrow : ∀ (rowVal k : ℕ), rowVal = m.toNat / 2 ^ k % 16 →
      (rowVal % 2 = m.toNat / 2 ^ k % 2) ∧
      (rowVal / 2 % 2 = m.toNat / 2 ^ (k + 1) % 2) ∧
      (rowVal / 4 % 2 = m.toNat / 2 ^ (k + 2) % 2) ∧
      (rowVal / 8 % 2 = m.toNat / 2 ^ (k + 3) % 2) := by
    intro rowVal k hrv
    subst hrv
    have hpow : ∀ t : ℕ, m.toNat / 2 ^ (k + t) = m.toNat / 2 ^ k / 2 ^ t := fun t ↦ by
      rw [pow_add, Nat.div_div_eq_div_mul]
    refine ⟨by omega, ?_, ?_, ?_⟩
    · rw [hpow 1]; norm_num; omega
    · rw [hpow 2]; norm_num; omega
    · rw [hpow 3]; norm_num; omega
  fin_cases i
  · have hlhs : (r0 + 2 * r1 + 4 * r2 + 8 * r3) / 2 ^ 0 % 2 = r0 := by omega
    rw [hlhs, zmod2_ite_eq_natCast r0 hr0, dot4Nat_cast_zmod2]
    rcases hrow (m.toNat % 16) 0 (by simp) with ⟨h0, h1, h2, h3⟩
    simp only [hcast]
    rw [h0, h1, h2, h3]
    norm_num
  · have hlhs : (r0 + 2 * r1 + 4 * r2 + 8 * r3) / 2 ^ 1 % 2 = r1 := by omega
    rw [hlhs, zmod2_ite_eq_natCast r1 hr1, dot4Nat_cast_zmod2]
    rcases hrow (m.toNat / 16 % 16) 4 (by norm_num) with ⟨h0, h1, h2, h3⟩
    simp only [hcast]
    rw [h0, h1, h2, h3]
    norm_num
  · have hlhs : (r0 + 2 * r1 + 4 * r2 + 8 * r3) / 2 ^ 2 % 2 = r2 := by omega
    rw [hlhs, zmod2_ite_eq_natCast r2 hr2, dot4Nat_cast_zmod2]
    rcases hrow (m.toNat / 256 % 16) 8 (by norm_num) with ⟨h0, h1, h2, h3⟩
    simp only [hcast]
    rw [h0, h1, h2, h3]
    norm_num
  · have hlhs : (r0 + 2 * r1 + 4 * r2 + 8 * r3) / 2 ^ 3 % 2 = r3 := by omega
    rw [hlhs, zmod2_ite_eq_natCast r3 hr3, dot4Nat_cast_zmod2]
    rcases hrow (m.toNat / 4096 % 16) 12 (by norm_num) with ⟨h0, h1, h2, h3⟩
    simp only [hcast]
    rw [h0, h1, h2, h3]
    norm_num

/-- `mulVecU16 m v = 0` iff `vecOfU8 v` lies in the right kernel of `matOfUInt16 m`. -/
theorem mulVecU16_eq_zero_iff (m : UInt16) (v : UInt8) :
    mulVecU16 m v = 0 ↔ (matOfUInt16 m) *ᵥ (vecOfU8 v) = 0 := by
  constructor
  · intro h
    rw [← vecOfU8_mulVecU16, h, vecOfU8_zero]
  · intro h
    apply vecOfU8_inj (mulVecU16_lt_16 m v) (by decide)
    rw [vecOfU8_mulVecU16, h, vecOfU8_zero]

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  rcases x with ⟨v, hv⟩
  interval_cases v
  · left; rfl
  · right; rfl

private lemma linearIndependent_pair_zmod2 {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {v1 v2 : V} (hv1 : v1 ≠ 0) (hv2 : v2 ≠ 0) (hne : v1 ≠ v2) :
    LinearIndependent (ZMod 2) ![v1, v2] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  rw [Fin.sum_univ_two] at hc
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
  have hc0 : c 0 = 0 ∧ c 1 = 0 := by
    rcases zmod2_eq_zero_or_one (c 0) with h0 | h0 <;>
      rcases zmod2_eq_zero_or_one (c 1) with h1 | h1
    · exact ⟨h0, h1⟩
    · exfalso; rw [h0, h1, zero_smul, one_smul, zero_add] at hc; exact hv2 hc
    · exfalso; rw [h0, h1, one_smul, zero_smul, add_zero] at hc; exact hv1 hc
    · exfalso
      rw [h0, h1, one_smul, one_smul] at hc
      apply hne
      have h2 : v1 + v1 = 0 := by
        have := (two_smul (ZMod 2) v1).symm
        have hzero : (2 : ZMod 2) = 0 := by decide
        simpa [hzero] using this
      calc v1 = v1 + (v1 + v2) := by rw [hc, add_zero]
        _ = (v1 + v1) + v2 := by rw [add_assoc]
        _ = v2 := by rw [h2, zero_add]
  fin_cases i
  · exact hc0.1
  · exact hc0.2

/-- **Two-Kernel Rank-`≤ 2` Criterion**: If `matOfUInt16 m` annihilates two distinct nonzero
4-bit vectors `n1, n2 < 16`, then `(matOfUInt16 m).rank ≤ 2`. -/
theorem rank_le_two_of_two_ker_u16 {m : UInt16} {n1 n2 : UInt8}
    (hn1 : n1 ≠ 0) (hn2 : n2 ≠ 0) (hne : n1 ≠ n2) (hlt1 : n1 < 16) (hlt2 : n2 < 16)
    (h1 : mulVecU16 m n1 = 0) (h2 : mulVecU16 m n2 = 0) :
    (matOfUInt16 m).rank ≤ 2 := by
  let v1 := vecOfU8 n1
  let v2 := vecOfU8 n2
  have hv1 : v1 ≠ 0 := fun h0 ↦ hn1 (vecOfU8_inj hlt1 (by decide) (h0.trans vecOfU8_zero.symm))
  have hv2 : v2 ≠ 0 := fun h0 ↦ hn2 (vecOfU8_inj hlt2 (by decide) (h0.trans vecOfU8_zero.symm))
  have hvne : v1 ≠ v2 := fun h ↦ hne (vecOfU8_inj hlt1 hlt2 h)
  have hli : LinearIndependent (ZMod 2) ![v1, v2] := linearIndependent_pair_zmod2 hv1 hv2 hvne
  have hker1 : v1 ∈ LinearMap.ker (matOfUInt16 m).mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact (mulVecU16_eq_zero_iff m n1).mp h1
  have hker2 : v2 ∈ LinearMap.ker (matOfUInt16 m).mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact (mulVecU16_eq_zero_iff m n2).mp h2
  have hle : Submodule.span (ZMod 2) (Set.range ![v1, v2]) ≤
      LinearMap.ker (matOfUInt16 m).mulVecLin := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact hker1
    · exact hker2
  have hspan_dim : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range ![v1, v2])) = 2 := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hker_ge : 2 ≤ Module.finrank (ZMod 2) (LinearMap.ker (matOfUInt16 m).mulVecLin) :=
    le_trans (le_of_eq hspan_dim.symm) (Submodule.finrank_mono hle)
  have hrn := LinearMap.finrank_range_add_finrank_ker (matOfUInt16 m).mulVecLin
  rw [Module.finrank_fin_fun] at hrn
  change Module.finrank (ZMod 2) (LinearMap.range (matOfUInt16 m).mulVecLin) ≤ 2
  omega

/-! ### 2. Spread-Code Elements, Zero-First-Row Embedding, and Master Dual-Coset Lemma -/

/-- The binary linear combination of `basis 0, ..., basis 3` selected by the low 4 bits of `k`. -/
def spreadElem (basis : Fin 4 → UInt16) (k : UInt8) : UInt16 :=
  (if (k.toNat &&& 1) = 1 then basis 0 else 0) ^^^
  (if ((k.toNat >>> 1) &&& 1) = 1 then basis 1 else 0) ^^^
  (if ((k.toNat >>> 2) &&& 1) = 1 then basis 2 else 0) ^^^
  (if ((k.toNat >>> 3) &&& 1) = 1 then basis 3 else 0)

/-- Unfolding characterization of `spreadElem`. -/
theorem spreadElem_def (basis : Fin 4 → UInt16) (k : UInt8) :
    spreadElem basis k =
      (if (k.toNat &&& 1) = 1 then basis 0 else 0) ^^^
      (if ((k.toNat >>> 1) &&& 1) = 1 then basis 1 else 0) ^^^
      (if ((k.toNat >>> 2) &&& 1) = 1 then basis 2 else 0) ^^^
      (if ((k.toNat >>> 3) &&& 1) = 1 then basis 3 else 0) := by
  rfl

/-- Every `spreadElem basis k` decodes to an element of the span of `matOfUInt16 ∘ basis`. -/
theorem matOfUInt16_spreadElem_mem (basis : Fin 4 → UInt16) (k : UInt8) :
    matOfUInt16 (spreadElem basis k) ∈
      Submodule.span (ZMod 2) (Set.range (fun i : Fin 4 ↦ matOfUInt16 (basis i))) := by
  rw [spreadElem_def, matOfUInt16_xor, matOfUInt16_xor, matOfUInt16_xor]
  have hmem : ∀ (c : Prop) [Decidable c] (i : Fin 4),
      matOfUInt16 (if c then basis i else 0) ∈
        Submodule.span (ZMod 2) (Set.range (fun j : Fin 4 ↦ matOfUInt16 (basis j))) := by
    intro c _ i
    split_ifs
    · exact Submodule.subset_span ⟨i, rfl⟩
    · simp
  exact Submodule.add_mem _
    (Submodule.add_mem _ (Submodule.add_mem _ (hmem _ 0) (hmem _ 1)) (hmem _ 2)) (hmem _ 3)

/-- Bitwise XOR on `Fin 4096` (the `12`-bit vector space `\mathbb{F}_2^{12}`). -/
def xorFin4096 (a b : Fin 4096) : Fin 4096 :=
  ⟨a.val ^^^ b.val, Nat.xor_lt_two_pow (n := 12) a.isLt b.isLt⟩

@[simp] theorem xorFin4096_val (a b : Fin 4096) :
    (xorFin4096 a b).val = a.val ^^^ b.val := by
  rfl

/-- `xorFin4096` is commutative. -/
theorem xorFin4096_comm (a b : Fin 4096) : xorFin4096 a b = xorFin4096 b a := by
  apply Fin.ext; simp [Nat.xor_comm]

@[simp] theorem xorFin4096_self (a : Fin 4096) : xorFin4096 a a = 0 := by
  apply Fin.ext; simp

@[simp] theorem xorFin4096_zero_left (a : Fin 4096) : xorFin4096 0 a = a := by
  apply Fin.ext; simp

@[simp] theorem xorFin4096_zero_right (a : Fin 4096) : xorFin4096 a 0 = a := by
  apply Fin.ext; simp

/-- Distinct elements of `Fin 4096` have nonzero XOR. -/
theorem xorFin4096_ne_zero_of_ne {a b : Fin 4096} (h : a ≠ b) : xorFin4096 a b ≠ 0 := by
  intro heq
  apply h
  apply Fin.ext
  have hval : a.val ^^^ b.val = 0 := congrArg Fin.val heq
  apply Nat.eq_of_testBit_eq
  intro k
  have htb := congrArg (fun n ↦ n.testBit k) hval
  rw [Nat.testBit_xor, Nat.zero_testBit] at htb
  cases ha : a.val.testBit k <;> cases hb : b.val.testBit k <;> simp_all

/-- Canonical embedding of `Fin 4096` into the `12`-dimensional subspace of `4 × 4` binary
matrices whose top row (bits `0..3`) is identically zero. -/
def rowZeroEmbed (i : Fin 4096) : UInt16 :=
  UInt16.ofNat (i.val <<< 4)

/-- Unfolding characterization of `rowZeroEmbed`. -/
theorem rowZeroEmbed_def (i : Fin 4096) : rowZeroEmbed i = UInt16.ofNat (i.val <<< 4) := by
  rfl

private lemma rowZeroEmbed_toNat (i : Fin 4096) : (rowZeroEmbed i).toNat = i.val * 16 := by
  rw [rowZeroEmbed_def]
  change (i.val <<< 4) % 65536 = i.val * 16
  rw [Nat.shiftLeft_eq]
  have hi := i.isLt
  omega

@[simp] theorem rowZeroEmbed_zero : rowZeroEmbed 0 = 0 := by
  apply UInt16.toNat_inj.mp
  rw [rowZeroEmbed_toNat]
  rfl

/-- `rowZeroEmbed` converts `xorFin4096` to `UInt16` XOR. -/
theorem rowZeroEmbed_xor (a b : Fin 4096) :
    rowZeroEmbed (xorFin4096 a b) = rowZeroEmbed a ^^^ rowZeroEmbed b := by
  apply UInt16.toNat_inj.mp
  rw [UInt16.toNat_xor, rowZeroEmbed_toNat, rowZeroEmbed_toNat, rowZeroEmbed_toNat,
    xorFin4096_val]
  have h1 : ∀ n : ℕ, n * 16 = n <<< 4 := fun n ↦ by rw [Nat.shiftLeft_eq]
  rw [h1, h1, h1, Nat.shiftLeft_xor_distrib]

/-- `rowZeroEmbed` is injective. -/
theorem rowZeroEmbed_injective : Function.Injective rowZeroEmbed := by
  intro a b hab
  have hnat := congrArg UInt16.toNat hab
  rw [rowZeroEmbed_toNat, rowZeroEmbed_toNat] at hnat
  exact Fin.ext (by omega)

/-- Every matrix in the image of `rowZeroEmbed` has top row equal to `0`. -/
theorem matOfUInt16_rowZeroEmbed_zero_row (i : Fin 4096) :
    matOfUInt16 (rowZeroEmbed i) 0 = 0 := by
  ext j
  rw [matOfUInt16_apply, rowZeroEmbed_toNat, bit_eq_div_mod]
  fin_cases j <;> simp <;> omega

/-- For any binary `[4 × 4, 4, 4]` spread code `S`, the zero-first-row subspace intersects `S`
trivially: `matOfUInt16 (rowZeroEmbed i) ∈ S → i = 0`. -/
theorem rowZeroEmbed_mem_spread_eq_zero
    {S : Submodule (ZMod 2) (Matrix (Fin 4) (Fin 4) (ZMod 2))} (hS : IsSpreadCode4 S)
    {i : Fin 4096} (hi : matOfUInt16 (rowZeroEmbed i) ∈ S) : i = 0 := by
  by_contra hne
  have hM0 : matOfUInt16 (rowZeroEmbed i) ≠ 0 := by
    intro h0
    apply hne
    apply rowZeroEmbed_injective
    apply matOfUInt16_injective
    rw [h0, rowZeroEmbed_zero, matOfUInt16_zero]
  have hdet : IsUnit (matOfUInt16 (rowZeroEmbed i)).det :=
    ((isSpreadCode4_iff S).mp hS).2 _ hi hM0
  have hzero : (matOfUInt16 (rowZeroEmbed i)).det = 0 :=
    Matrix.det_eq_zero_of_row_eq_zero 0 (fun j ↦ congr_fun (matOfUInt16_rowZeroEmbed_zero_row i) j)
  rw [hzero] at hdet
  exact not_isUnit_zero hdet

/-- **Master Dual-Coset Existence Theorem**: Let `S` be the 4-dimensional span of `basis` and let
`embed : Fin 4096 → UInt16` be an injective `\mathbb{F}_2`-linear map whose image meets `S`
trivially. If `RankMetric.delsarteDual S` admits a kernel lift, then there exist a 10-dimensional
subspace `K` with a kernel lift and two distinct nonzero coset indices `a, b : Fin 4096` such that
`K = {M ∈ S^\perp | ⟨M, embed a⟩ = 0 ∧ ⟨M, embed b⟩ = 0}` and every element of the three cosets
`a, b, a ^^^ b` has rank at least `3`. -/
theorem exists_two_good_cosets_of_hasKernelLift
    (basis : Fin 4 → UInt16)
    (hS_dim : Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) (Set.range (fun i : Fin 4 ↦ matOfUInt16 (basis i)))) = 4)
    (embed : Fin 4096 → UInt16)
    (hembed0 : embed 0 = 0)
    (hembed_xor : ∀ a b : Fin 4096, embed (xorFin4096 a b) = embed a ^^^ embed b)
    (hembed_inj : Function.Injective embed)
    (hembed_disj : ∀ i : Fin 4096,
      matOfUInt16 (embed i) ∈
        Submodule.span (ZMod 2) (Set.range (fun j : Fin 4 ↦ matOfUInt16 (basis j))) → i = 0)
    (hlift : HasKernelLift (RankMetric.delsarteDual
      (Submodule.span (ZMod 2) (Set.range (fun i : Fin 4 ↦ matOfUInt16 (basis i)))))) :
    ∃ (K : Submodule (ZMod 2) (Matrix (Fin 4) (Fin 4) (ZMod 2))) (a b : Fin 4096),
      a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧
      (∀ M, M ∈ K ↔
        M ∈ RankMetric.delsarteDual
          (Submodule.span (ZMod 2) (Set.range (fun i : Fin 4 ↦ matOfUInt16 (basis i)))) ∧
        RankMetric.traceInner M (matOfUInt16 (embed a)) = 0 ∧
        RankMetric.traceInner M (matOfUInt16 (embed b)) = 0) ∧
      (∃ R : K →ₗ[ZMod 2] (Fin 4 → ZMod 2),
        IsKernelLiftTriple
          (RankMetric.delsarteDual
            (Submodule.span (ZMod 2) (Set.range (fun i : Fin 4 ↦ matOfUInt16 (basis i)))))
          K R) ∧
      ∀ w ∈ ({a, b, xorFin4096 a b} : Finset (Fin 4096)), ∀ k : UInt8, k < 16 →
        3 ≤ (matOfUInt16 (embed w ^^^ spreadElem basis k)).rank := by
  set S : Submodule (ZMod 2) (Matrix (Fin 4) (Fin 4) (ZMod 2)) :=
    Submodule.span (ZMod 2) (Set.range (fun i : Fin 4 ↦ matOfUInt16 (basis i)))
  rcases (hasKernelLift_iff _).mp hlift with ⟨K, R, hTriple⟩
  have hT := (isKernelLiftTriple_iff _ _ _).mp hTriple
  rcases hT with ⟨_, hK_le, hK_dim, _⟩
  let Kperp := RankMetric.delsarteDual K
  have hKperp_dim : Module.finrank (ZMod 2) Kperp = 6 := by
    rw [RankMetric.finrank_delsarteDual, hK_dim]; norm_num
  have hS_le_Kperp : S ≤ Kperp := by
    rw [← RankMetric.delsarteDual_delsarteDual S]
    exact RankMetric.delsarteDual_antitone hK_le
  -- Define the 12-dimensional complement W = range (matOfUInt16 ∘ embed).
  let W : Submodule (ZMod 2) (Matrix (Fin 4) (Fin 4) (ZMod 2)) := {
    carrier := Set.range (fun i : Fin 4096 ↦ matOfUInt16 (embed i))
    zero_mem' := ⟨0, by dsimp only; rw [hembed0, matOfUInt16_zero]⟩
    add_mem' := by
      rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
      exact ⟨xorFin4096 a b, by dsimp only; rw [hembed_xor, matOfUInt16_xor]⟩
    smul_mem' := by
      rintro c _ ⟨a, rfl⟩
      rcases zmod2_eq_zero_or_one c with rfl | rfl
      · exact ⟨0, by dsimp only; rw [hembed0, matOfUInt16_zero, zero_smul]⟩
      · exact ⟨a, by dsimp only; rw [one_smul]⟩
  }
  have hf_inj : Function.Injective (fun i : Fin 4096 ↦ matOfUInt16 (embed i)) :=
    matOfUInt16_injective.comp hembed_inj
  have hW_card : Nat.card W = 4096 := by
    have e : Fin 4096 ≃ W := Equiv.ofBijective
      (fun i ↦ ⟨matOfUInt16 (embed i), ⟨i, rfl⟩⟩)
      ⟨fun i j hij ↦ hf_inj (congrArg Subtype.val hij), fun ⟨_, i, hi⟩ ↦ ⟨i, Subtype.ext hi⟩⟩
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hW_dim : Module.finrank (ZMod 2) W = 12 := by
    have hpow := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := W)
    rw [hW_card, Nat.card_zmod] at hpow
    have h2 : (2 : ℕ) ^ 12 = 4096 := by norm_num
    rw [← h2] at hpow
    exact (Nat.pow_right_injective (by omega : 2 ≤ 2) hpow).symm
  have hSW_inf : S ⊓ W = ⊥ := by
    rw [eq_bot_iff]
    rintro M ⟨hMS, i, rfl⟩
    dsimp only at hMS ⊢
    have hi0 : i = 0 := hembed_disj i hMS
    rw [hi0, hembed0, matOfUInt16_zero]
    exact Submodule.zero_mem ⊥
  have hSW_dim : Module.finrank (ZMod 2) ↥(S ⊔ W) = 16 := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq S W
    rw [hS_dim, hW_dim, hSW_inf, finrank_bot] at hsum
    omega
  have hKW_sup_dim : Module.finrank (ZMod 2) ↥(Kperp ⊔ W) = 16 := by
    have hle16 : Module.finrank (ZMod 2) ↥(Kperp ⊔ W) ≤ 16 := by
      have htop := Submodule.finrank_le (Kperp ⊔ W)
      rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self] at htop
      simpa using htop
    have hge16 : 16 ≤ Module.finrank (ZMod 2) ↥(Kperp ⊔ W) := by
      rw [← hSW_dim]
      exact Submodule.finrank_mono (sup_le_sup_right hS_le_Kperp W)
    omega
  have hKW_inf_dim : Module.finrank (ZMod 2) ↥(Kperp ⊓ W) = 2 := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq Kperp W
    rw [hKW_sup_dim, hKperp_dim, hW_dim] at hsum
    omega
  -- Pick two distinct nonzero elements A, B ∈ Kperp ⊓ W.
  classical
  have hKW_card : Fintype.card ↥(Kperp ⊓ W) = 4 := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod 2),
      Nat.card_zmod, hKW_inf_dim]
    norm_num
  have hcard_nz : 1 < (Finset.univ.erase (0 : ↥(Kperp ⊓ W))).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hKW_card]
    omega
  obtain ⟨⟨A, hA⟩, hAmem, ⟨B, hB⟩, hBmem, hAB_sub⟩ := Finset.one_lt_card.mp hcard_nz
  have hA0 : A ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hAmem).1 (Subtype.ext h0)
  have hB0 : B ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hBmem).1 (Subtype.ext h0)
  have hAB : A ≠ B := fun h ↦ hAB_sub (Subtype.ext h)
  rcases hA.2 with ⟨a, ha_eq⟩
  rcases hB.2 with ⟨b, hb_eq⟩
  dsimp only at ha_eq hb_eq
  have ha0 : a ≠ 0 := fun h0 ↦ hA0 (by rw [← ha_eq, h0, hembed0, matOfUInt16_zero])
  have hb0 : b ≠ 0 := fun h0 ↦ hB0 (by rw [← hb_eq, h0, hembed0, matOfUInt16_zero])
  have hab : a ≠ b := fun h ↦ hAB (by rw [← ha_eq, ← hb_eq, h])
  -- Prove Kperp = S ⊔ span {A, B}.
  have hliAB : LinearIndependent (ZMod 2) ![A, B] := linearIndependent_pair_zmod2 hA0 hB0 hAB
  have hspan_le : Submodule.span (ZMod 2) (Set.range ![A, B]) ≤ Kperp ⊓ W := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact hA
    · exact hB
  have hspan_eq_inf : Submodule.span (ZMod 2) (Set.range ![A, B]) = Kperp ⊓ W := by
    apply Submodule.eq_of_le_of_finrank_eq hspan_le
    rw [finrank_span_eq_card hliAB, Fintype.card_fin, hKW_inf_dim]
  have hKperp_eq : S ⊔ Submodule.span (ZMod 2) (Set.range ![A, B]) = Kperp := by
    rw [hspan_eq_inf]
    have hle : S ⊔ (Kperp ⊓ W) ≤ Kperp := sup_le hS_le_Kperp inf_le_left
    apply Submodule.eq_of_le_of_finrank_eq hle
    have hinf_bot : S ⊓ (Kperp ⊓ W) = ⊥ := by
      rw [eq_bot_iff]
      intro M hM
      have hMW : M ∈ S ⊓ W := ⟨hM.1, hM.2.2⟩
      rwa [hSW_inf] at hMW
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq S (Kperp ⊓ W)
    rw [hS_dim, hKW_inf_dim, hinf_bot, finrank_bot] at hsum
    omega
  refine ⟨K, a, b, ha0, hb0, hab, ?_, ⟨R, hTriple⟩, ?_⟩
  · intro M
    have hKM : M ∈ K ↔ M ∈ RankMetric.delsarteDual Kperp := by
      rw [RankMetric.delsarteDual_delsarteDual]
    rw [hKM, ← hKperp_eq, RankMetric.delsarteDual_sup, Submodule.mem_inf]
    constructor
    · rintro ⟨hMS, hMAB⟩
      rw [RankMetric.mem_delsarteDual_iff] at hMAB
      refine ⟨hMS, ?_, ?_⟩
      · rw [RankMetric.traceInner_comm, ha_eq]
        exact hMAB A (Submodule.subset_span ⟨0, rfl⟩)
      · rw [RankMetric.traceInner_comm, hb_eq]
        exact hMAB B (Submodule.subset_span ⟨1, rfl⟩)
    · rintro ⟨hMS, hMa, hMb⟩
      refine ⟨hMS, RankMetric.mem_delsarteDual_iff.mpr fun X hX ↦ ?_⟩
      rw [Submodule.mem_span_range_iff_exists_fun] at hX
      rcases hX with ⟨c, rfl⟩
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have hAM : RankMetric.traceInner A M = 0 := by
        rw [RankMetric.traceInner_comm, ← ha_eq]; exact hMa
      have hBM : RankMetric.traceInner B M = 0 := by
        rw [RankMetric.traceInner_comm, ← hb_eq]; exact hMb
      rw [RankMetric.traceInner_eq_sum] at hAM hBM ⊢
      calc ∑ i : Fin 4, ∑ j : Fin 4, (c 0 • A + c 1 • B) i j * M i j
          = c 0 * (∑ i : Fin 4, ∑ j : Fin 4, A i j * M i j) +
              c 1 * (∑ i : Fin 4, ∑ j : Fin 4, B i j * M i j) := by
            simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_mul,
              Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
        _ = 0 := by rw [hAM, hBM]; ring
  · intro w hw k _
    have hw_ne0 : w ≠ 0 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact ha0
      · exact hb0
      · exact xorFin4096_ne_zero_of_ne hab
    have hw_mem : matOfUInt16 (embed w) ∈ Kperp := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · rw [ha_eq]; exact hA.1
      · rw [hb_eq]; exact hB.1
      · rw [hembed_xor, matOfUInt16_xor, ha_eq, hb_eq]
        exact Kperp.add_mem hA.1 hB.1
    have hs_mem : matOfUInt16 (spreadElem basis k) ∈ S := matOfUInt16_spreadElem_mem basis k
    have hX_mem : matOfUInt16 (embed w ^^^ spreadElem basis k) ∈ Kperp := by
      rw [matOfUInt16_xor]
      exact Kperp.add_mem hw_mem (hS_le_Kperp hs_mem)
    have hX_ne0 : matOfUInt16 (embed w ^^^ spreadElem basis k) ≠ 0 := by
      intro h0
      rw [matOfUInt16_xor] at h0
      have heq : matOfUInt16 (embed w) = matOfUInt16 (spreadElem basis k) := by
        have hself : matOfUInt16 (spreadElem basis k) + matOfUInt16 (spreadElem basis k) = 0 := by
          rw [← matOfUInt16_xor, UInt16.xor_self, matOfUInt16_zero]
        calc matOfUInt16 (embed w)
            = (matOfUInt16 (embed w) + matOfUInt16 (spreadElem basis k)) +
                matOfUInt16 (spreadElem basis k) := by rw [add_assoc, hself, add_zero]
          _ = matOfUInt16 (spreadElem basis k) := by rw [h0, zero_add]
      exact hw_ne0 (hembed_disj w (heq ▸ hs_mem))
    exact rank_ge_three_of_mem_delsarteDual_of_kernelLift hTriple hX_mem hX_ne0

/-- Specialization of `exists_two_good_cosets_of_hasKernelLift` to any binary `[4 × 4, 4, 4]`
spread code using the canonical zero-first-row embedding `rowZeroEmbed`. -/
theorem exists_two_good_cosets_of_spreadCode4
    (basis : Fin 4 → UInt16)
    (hS : IsSpreadCode4
      (Submodule.span (ZMod 2) (Set.range (fun i : Fin 4 ↦ matOfUInt16 (basis i)))))
    (hlift : HasKernelLift (RankMetric.delsarteDual
      (Submodule.span (ZMod 2) (Set.range (fun i : Fin 4 ↦ matOfUInt16 (basis i)))))) :
    ∃ (K : Submodule (ZMod 2) (Matrix (Fin 4) (Fin 4) (ZMod 2))) (a b : Fin 4096),
      a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧
      (∀ M, M ∈ K ↔
        M ∈ RankMetric.delsarteDual
          (Submodule.span (ZMod 2) (Set.range (fun i : Fin 4 ↦ matOfUInt16 (basis i)))) ∧
        RankMetric.traceInner M (matOfUInt16 (rowZeroEmbed a)) = 0 ∧
        RankMetric.traceInner M (matOfUInt16 (rowZeroEmbed b)) = 0) ∧
      (∃ R : K →ₗ[ZMod 2] (Fin 4 → ZMod 2),
        IsKernelLiftTriple
          (RankMetric.delsarteDual
            (Submodule.span (ZMod 2) (Set.range (fun i : Fin 4 ↦ matOfUInt16 (basis i)))))
          K R) ∧
      ∀ w ∈ ({a, b, xorFin4096 a b} : Finset (Fin 4096)), ∀ k : UInt8, k < 16 →
        3 ≤ (matOfUInt16 (rowZeroEmbed w ^^^ spreadElem basis k)).rank :=
  exists_two_good_cosets_of_hasKernelLift basis ((isSpreadCode4_iff _).mp hS).1
    rowZeroEmbed rowZeroEmbed_zero rowZeroEmbed_xor rowZeroEmbed_injective
    (fun _ hi ↦ rowZeroEmbed_mem_spread_eq_zero hS hi) hlift

/-! ### 3. Soundness of the Packed Witness-Table Checker -/

private lemma xor_div_pow_mod_two (a b k : ℕ) :
    (a ^^^ b) / 2 ^ k % 2 = (a / 2 ^ k % 2 + b / 2 ^ k % 2) % 2 := by
  have htb : ∀ n : ℕ, n.testBit k = decide (n / 2 ^ k % 2 = 1) := fun n ↦ by
    rw [Nat.testBit, Nat.and_comm, bit_eq_div_mod]
    have hm : n / 2 ^ k % 2 < 2 := Nat.mod_lt _ (by omega)
    interval_cases (n / 2 ^ k % 2) <;> rfl
  have hxor := Nat.testBit_xor a b k
  rw [htb, htb, htb] at hxor
  have ha : a / 2 ^ k % 2 < 2 := Nat.mod_lt _ (by omega)
  have hb : b / 2 ^ k % 2 < 2 := Nat.mod_lt _ (by omega)
  have hab : (a ^^^ b) / 2 ^ k % 2 < 2 := Nat.mod_lt _ (by omega)
  interval_cases (a / 2 ^ k % 2) <;> interval_cases (b / 2 ^ k % 2) <;>
    interval_cases ((a ^^^ b) / 2 ^ k % 2) <;> simp_all

private lemma zmod2_cast_mod_two (n : ℕ) : ((n % 2 : ℕ) : ZMod 2) = (n : ZMod 2) := by
  simp

private lemma dot4Nat_xor_eq_zero_iff (a b v : ℕ) :
    dot4Nat (a ^^^ b) v = 0 ↔ dot4Nat a v = dot4Nat b v := by
  have hbit : ∀ k : ℕ, (((a ^^^ b) / 2 ^ k % 2 : ℕ) : ZMod 2) =
      ((a / 2 ^ k % 2 : ℕ) : ZMod 2) + ((b / 2 ^ k % 2 : ℕ) : ZMod 2) := fun k ↦ by
    rw [xor_div_pow_mod_two, zmod2_cast_mod_two, Nat.cast_add]
  have h0 : (((a ^^^ b) % 2 : ℕ) : ZMod 2) =
      ((a % 2 : ℕ) : ZMod 2) + ((b % 2 : ℕ) : ZMod 2) := by
    simpa using hbit 0
  have h1 : (((a ^^^ b) / 2 % 2 : ℕ) : ZMod 2) =
      ((a / 2 % 2 : ℕ) : ZMod 2) + ((b / 2 % 2 : ℕ) : ZMod 2) := by
    simpa using hbit 1
  have h2 : (((a ^^^ b) / 4 % 2 : ℕ) : ZMod 2) =
      ((a / 4 % 2 : ℕ) : ZMod 2) + ((b / 4 % 2 : ℕ) : ZMod 2) := by
    simpa using hbit 2
  have h3 : (((a ^^^ b) / 8 % 2 : ℕ) : ZMod 2) =
      ((a / 8 % 2 : ℕ) : ZMod 2) + ((b / 8 % 2 : ℕ) : ZMod 2) := by
    simpa using hbit 3
  have hsum : ((dot4Nat (a ^^^ b) v : ℕ) : ZMod 2) =
      ((dot4Nat a v : ℕ) : ZMod 2) + ((dot4Nat b v : ℕ) : ZMod 2) := by
    rw [dot4Nat_cast_zmod2, dot4Nat_cast_zmod2, dot4Nat_cast_zmod2, h0, h1, h2, h3]
    ring
  have hab_lt := dot4Nat_lt_two (a ^^^ b) v
  have ha_lt := dot4Nat_lt_two a v
  have hb_lt := dot4Nat_lt_two b v
  generalize dot4Nat (a ^^^ b) v = x at hab_lt hsum
  generalize dot4Nat a v = y at ha_lt hsum
  generalize dot4Nat b v = z at hb_lt hsum
  interval_cases x <;> interval_cases y <;> interval_cases z <;> revert hsum <;> decide

private lemma xor_nibble_eq (x y r : ℕ) :
    (x ^^^ y) / 16 ^ r % 16 = (x / 16 ^ r % 16) ^^^ (y / 16 ^ r % 16) := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 4
  · have hdiv : ∀ n : ℕ, (n / 16 ^ r % 16).testBit k = n.testBit (4 * r + k) := fun n ↦ by
      rw [Nat.testBit, Nat.testBit, Nat.and_comm, Nat.and_comm 1, bit_eq_div_mod, bit_eq_div_mod]
      have h16 : 16 ^ r = 2 ^ (4 * r) := by rw [pow_mul]; norm_num
      rw [h16, pow_add, ← Nat.div_div_eq_div_mul]
      have hmod : n / 2 ^ (4 * r) % 16 / 2 ^ k % 2 = n / 2 ^ (4 * r) / 2 ^ k % 2 := by
        interval_cases k <;> omega
      rw [hmod]
    rw [Nat.testBit_xor, hdiv, hdiv, hdiv, Nat.testBit_xor]
  · have hpow : 16 ≤ 2 ^ k := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    have hlt1 : (x ^^^ y) / 16 ^ r % 16 < 2 ^ k :=
      lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hpow
    have hlt2 : (x / 16 ^ r % 16) ^^^ (y / 16 ^ r % 16) < 2 ^ k :=
      lt_of_lt_of_le
        (Nat.xor_lt_two_pow (n := 4) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))) hpow
    rw [Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2]

/-- Soundness of `mulVecZeroNat` relative to `mulVecU16` on `rowZeroEmbed i ^^^ s`. -/
theorem mulVecU16_eq_zero_of_mulVecZeroNat (s : UInt16) (i : Fin 4096) {v : ℕ} (hv : v < 16)
    (h : mulVecZeroNat s.toNat i.val v = true) :
    mulVecU16 (rowZeroEmbed i ^^^ s) (UInt8.ofNat v) = 0 := by
  rw [mulVecZeroNat_def] at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨hr0, hr1⟩, hr2⟩, hr3⟩
  rw [mulVecU16_def]
  have hv_toNat : (UInt8.ofNat v).toNat = v := by
    change v % 256 = v; omega
  have hm_toNat : (rowZeroEmbed i ^^^ s).toNat = (i.val * 16) ^^^ s.toNat := by
    rw [UInt16.toNat_xor, rowZeroEmbed_toNat]
  rw [hv_toNat, hm_toNat]
  have hn0 : ((i.val * 16) ^^^ s.toNat) % 16 = s.toNat % 16 := by
    have := xor_nibble_eq (i.val * 16) s.toNat 0
    simp only [pow_zero, Nat.div_one, Nat.mul_mod_left, Nat.zero_xor] at this
    exact this
  have hn1 : ((i.val * 16) ^^^ s.toNat) / 16 % 16 = (i.val % 16) ^^^ (s.toNat / 16 % 16) := by
    have := xor_nibble_eq (i.val * 16) s.toNat 1
    simp only [pow_one, Nat.mul_div_cancel _ (by omega : 0 < 16)] at this
    exact this
  have hn2 : ((i.val * 16) ^^^ s.toNat) / 256 % 16 =
      (i.val / 16 % 16) ^^^ (s.toNat / 256 % 16) := by
    have := xor_nibble_eq (i.val * 16) s.toNat 2
    have hdiv : i.val * 16 / 256 = i.val / 16 := by omega
    simpa [hdiv] using this
  have hn3 : ((i.val * 16) ^^^ s.toNat) / 4096 % 16 =
      (i.val / 256 % 16) ^^^ (s.toNat / 4096 % 16) := by
    have := xor_nibble_eq (i.val * 16) s.toNat 3
    have hdiv : i.val * 16 / 4096 = i.val / 256 := by omega
    simpa [hdiv] using this
  rw [hn0, hn1, hn2, hn3]
  have hd1 : dot4Nat ((i.val % 16) ^^^ (s.toNat / 16 % 16)) v = 0 :=
    (dot4Nat_xor_eq_zero_iff _ _ _).mpr hr1
  have hd2 : dot4Nat ((i.val / 16 % 16) ^^^ (s.toNat / 256 % 16)) v = 0 :=
    (dot4Nat_xor_eq_zero_iff _ _ _).mpr hr2
  have hd3 : dot4Nat ((i.val / 256 % 16) ^^^ (s.toNat / 4096 % 16)) v = 0 :=
    (dot4Nat_xor_eq_zero_iff _ _ _).mpr hr3
  rw [hr0, hd1, hd2, hd3]
  rfl

private lemma exists_checkOne_of_checkPack8 {t : SpreadTable16} {allowed : List Nat}
    {base p idx : ℕ} (hp : checkPack8 t allowed base p = true)
    (hlo : base ≤ idx) (hhi : idx < base + 8) :
    ∃ w : ℕ, checkOne t allowed idx w = true := by
  rw [checkPack8_def] at hp
  simp only [Bool.and_eq_true] at hp
  rcases hp with ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
  have hcases : idx = base ∨ idx = base + 1 ∨ idx = base + 2 ∨ idx = base + 3 ∨
      idx = base + 4 ∨ idx = base + 5 ∨ idx = base + 6 ∨ idx = base + 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, h0⟩
  · exact ⟨_, h1⟩
  · exact ⟨_, h2⟩
  · exact ⟨_, h3⟩
  · exact ⟨_, h4⟩
  · exact ⟨_, h5⟩
  · exact ⟨_, h6⟩
  · exact ⟨_, h7⟩

private lemma exists_checkOne_of_checkChunk {t : SpreadTable16} {allowed : List Nat}
    (ps : List Nat) (base idx : ℕ) (hc : checkChunk t allowed base ps = true)
    (hlo : base ≤ idx) (hhi : idx < base + 8 * ps.length) :
    ∃ w : ℕ, checkOne t allowed idx w = true := by
  induction ps generalizing base with
  | nil => simp at hhi; omega
  | cons p ps ih =>
    rw [checkChunk_cons, Bool.and_eq_true] at hc
    by_cases hlt : idx < base + 8
    · exact exists_checkOne_of_checkPack8 hc.1 hlo hlt
    · exact ih (base + 8) hc.2 (by omega) (by simp at hhi; omega)

private lemma exists_checkOne_of_checkCosetCert {t : SpreadTable16} {allowed : List Nat}
    (cs : List (List Nat)) (base idx : ℕ)
    (hlen : ∀ c ∈ cs, c.length = 32)
    (hc : checkCosetCert t allowed base cs = true)
    (hlo : base ≤ idx) (hhi : idx < base + 256 * cs.length) :
    ∃ w : ℕ, checkOne t allowed idx w = true := by
  induction cs generalizing base with
  | nil => simp at hhi; omega
  | cons c cs ih =>
    rw [checkCosetCert_cons, Bool.and_eq_true] at hc
    have hc32 : c.length = 32 := hlen c (List.mem_cons_self ..)
    by_cases hlt : idx < base + 256
    · exact exists_checkOne_of_checkChunk c base idx hc.1 hlo (by omega)
    · exact ih (base + 256) (fun c' hc' ↦ hlen c' (List.mem_cons_of_mem _ hc')) hc.2
        (by omega) (by simp at hhi; omega)

/-- **Soundness of `checkCosetCert`**: If `t` matches `spreadElem basis` on `0..15`, `cert` has
shape `16 × 32` (`4096` packed witnesses), and `checkCosetCert t allowed 0 cert = true`, then
every nonzero coset index `i : Fin 4096` outside `allowed` contains a matrix of rank at most `2`. -/
theorem exists_rank_le_two_of_checkCosetCert
    {basis : Fin 4 → UInt16} {t : SpreadTable16} {allowed : List Nat}
    {cert : List (List Nat)}
    (htbl : ∀ k : Fin 16, t.get k.val = (spreadElem basis (UInt8.ofNat k.val)).toNat)
    (hshape : cert.length = 16 ∧ ∀ c ∈ cert, c.length = 32)
    (hcert : checkCosetCert t allowed 0 cert = true)
    {i : Fin 4096} (hi0 : i ≠ 0) (hi_not : i.val ∉ allowed) :
    ∃ k : UInt8, k < 16 ∧
      (matOfUInt16 (rowZeroEmbed i ^^^ spreadElem basis k)).rank ≤ 2 := by
  have hi_ne0 : i.val ≠ 0 := fun h0 ↦ hi0 (Fin.ext h0)
  obtain ⟨w, hw⟩ := exists_checkOne_of_checkCosetCert cert 0 i.val hshape.2 hcert
    (Nat.zero_le _) (by rw [hshape.1]; exact i.isLt)
  rw [checkOne_def] at hw
  split_ifs at hw with hw0
  · simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hw
    rcases hw with h0 | hmem
    · exact absurd h0 hi_ne0
    · exact absurd hmem hi_not
  · simp only [Bool.and_eq_true, bne_iff_ne] at hw
    rcases hw with ⟨⟨⟨⟨hn1_0, hn2_0⟩, hne⟩, hmv1⟩, hmv2⟩
    let kNat := w % 16
    let n1Nat := w / 16 % 16
    let n2Nat := w / 256 % 16
    have hk_lt : kNat < 16 := Nat.mod_lt _ (by omega)
    have hn1_lt : n1Nat < 16 := Nat.mod_lt _ (by omega)
    have hn2_lt : n2Nat < 16 := Nat.mod_lt _ (by omega)
    let kU8 : UInt8 := UInt8.ofNat kNat
    let n1U8 : UInt8 := UInt8.ofNat n1Nat
    let n2U8 : UInt8 := UInt8.ofNat n2Nat
    have hkU8_lt : kU8 < 16 := by change kNat % 256 < 16; omega
    have hn1U8_lt : n1U8 < 16 := by change n1Nat % 256 < 16; omega
    have hn2U8_lt : n2U8 < 16 := by change n2Nat % 256 < 16; omega
    have hn1U8_ne0 : n1U8 ≠ 0 := fun h ↦ hn1_0 (by
      have := congrArg UInt8.toNat h; change n1Nat % 256 = 0 at this; omega)
    have hn2U8_ne0 : n2U8 ≠ 0 := fun h ↦ hn2_0 (by
      have := congrArg UInt8.toNat h; change n2Nat % 256 = 0 at this; omega)
    have hn12_ne : n1U8 ≠ n2U8 := fun h ↦ hne (by
      have := congrArg UInt8.toNat h; change n1Nat % 256 = n2Nat % 256 at this; omega)
    have hs_eq : t.get kNat = (spreadElem basis kU8).toNat := htbl ⟨kNat, hk_lt⟩
    rw [hs_eq] at hmv1 hmv2
    refine ⟨kU8, hkU8_lt, rank_le_two_of_two_ker_u16 hn1U8_ne0 hn2U8_ne0 hn12_ne
      hn1U8_lt hn2U8_lt ?_ ?_⟩
    · exact mulVecU16_eq_zero_of_mulVecZeroNat (spreadElem basis kU8) i hn1_lt hmv1
    · exact mulVecU16_eq_zero_of_mulVecZeroNat (spreadElem basis kU8) i hn2_lt hmv2

/-- Soundness of `hasNoXorTriangle`: if `hasNoXorTriangle allowed = true`, no two distinct elements
`a, b : Fin 4096` can have `a.val, b.val, (xorFin4096 a b).val ∈ allowed`. -/
theorem eq_of_hasNoXorTriangle {allowed : List Nat} (h : hasNoXorTriangle allowed = true)
    {a b : Fin 4096} (ha : a.val ∈ allowed) (hb : b.val ∈ allowed)
    (hab : (xorFin4096 a b).val ∈ allowed) : a = b := by
  rw [hasNoXorTriangle_def, List.all_eq_true] at h
  have h1 := h a.val ha
  rw [List.all_eq_true] at h1
  have h2 := h1 b.val hb
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at h2
  rcases h2 with heq | hnot
  · exact Fin.ext heq
  · exfalso
    have hct : allowed.contains (a.val ^^^ b.val) = true := List.contains_iff_mem.mpr hab
    rw [hnot] at hct
    exact Bool.false_ne_true hct

/-! ### 4. Elimination of Non-Field Spread Classes II and III -/

private lemma spreadTableII_matches :
    ∀ k : Fin 16,
      spreadTableII.get k.val = (spreadElem spreadIIBasis (UInt8.ofNat k.val)).toNat := by
  intro k
  rw [SpreadTable16.get_def, spreadTableII_def, spreadElem_def, spreadIIBasis_def]
  fin_cases k <;> decide

private lemma spreadTableIII_matches :
    ∀ k : Fin 16,
      spreadTableIII.get k.val = (spreadElem spreadIIIBasis (UInt8.ofNat k.val)).toNat := by
  intro k
  rw [SpreadTable16.get_def, spreadTableIII_def, spreadElem_def, spreadIIIBasis_def]
  fin_cases k <;> decide

/-- **Class II Elimination**: The Delsarte dual `mrdII` of the class II binary `[4 × 4, 4, 4]`
spread code admits no kernel lift. -/
theorem not_hasKernelLift_mrdII : ¬ HasKernelLift mrdII := by
  intro hlift
  rw [mrdII_def, spreadII_def] at hlift
  have hS : IsSpreadCode4
      (Submodule.span (ZMod 2) (Set.range (fun i : Fin 4 ↦ matOfUInt16 (spreadIIBasis i)))) := by
    rw [← spreadII_def]; exact isSpreadCode4_spreadII
  obtain ⟨_, a, _, ha0, _, _, _, _, hgood⟩ :=
    exists_two_good_cosets_of_spreadCode4 spreadIIBasis hS hlift
  obtain ⟨k, hk, hrk⟩ := exists_rank_le_two_of_checkCosetCert spreadTableII_matches certII_shape
    checkCosetCert_certII ha0 (by simp)
  have hge := hgood a (by simp) k hk
  omega

/-- **Class III Elimination**: The Delsarte dual `mrdIII` of the class III binary `[4 × 4, 4, 4]`
spread code admits no kernel lift. -/
theorem not_hasKernelLift_mrdIII : ¬ HasKernelLift mrdIII := by
  intro hlift
  rw [mrdIII_def, spreadIII_def] at hlift
  have hS : IsSpreadCode4
      (Submodule.span (ZMod 2) (Set.range (fun i : Fin 4 ↦ matOfUInt16 (spreadIIIBasis i)))) := by
    rw [← spreadIII_def]; exact isSpreadCode4_spreadIII
  obtain ⟨_, a, b, ha0, hb0, hab, _, _, hgood⟩ :=
    exists_two_good_cosets_of_spreadCode4 spreadIIIBasis hS hlift
  have hmem_allowed : ∀ w ∈ ({a, b, xorFin4096 a b} : Finset (Fin 4096)), w ≠ 0 →
      w.val ∈ allowedIII := by
    intro w hw hw0
    by_contra hnot
    obtain ⟨k, hk, hrk⟩ := exists_rank_le_two_of_checkCosetCert spreadTableIII_matches
      certIII_shape checkCosetCert_certIII hw0 hnot
    have hge := hgood w hw k hk
    omega
  have ha_mem : a.val ∈ allowedIII := hmem_allowed a (by simp) ha0
  have hb_mem : b.val ∈ allowedIII := hmem_allowed b (by simp) hb0
  have hab_mem : (xorFin4096 a b).val ∈ allowedIII :=
    hmem_allowed (xorFin4096 a b) (by simp) (xorFin4096_ne_zero_of_ne hab)
  exact hab (eq_of_hasNoXorTriangle hasNoXorTriangle_allowedIII ha_mem hb_mem hab_mem)

end Papers.arxiv_2608_08478
