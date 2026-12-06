module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sriram Nagaraj, "Joint Lyapunov
   Certificates for K-Agent Generative AI Governance: Stochastic Stability, Emergent Ensemble
   Risk, and Zero-Knowledge Governance Attestation", arXiv:2608.09087v1,
   https://arxiv.org/abs/2608.09087. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.RankOneCS
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.EquivFin
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Genuine Width-`t ≥ 3` MDS-Matrix Poseidon Sponge Hash and R1CS Gadget

This module formalizes the Poseidon arithmetic-friendly sponge hash (`H(A, γ, Key)` in Section 6.3
Step 4 and Eq. (22) of `arXiv:2608.09087v1`) and its shared `RankOneCS` gadget under standard
Lean axioms:

1. **Maximum Distance Separable (MDS) matrices**: `IsMDSMatrix` (nonsingularity of every square
   submatrix), linear bijection `IsMDSMatrix.mulVec_bijective`, and the concrete `3 × 3` circulant
   MDS matrix `poseidonDefaultMDS3 = ![![2, 1, 1], ![1, 2, 1], ![1, 1, 2]]` proved MDS over any
   field with `2 ≠ 0` and `3 ≠ 0`.
2. **HADES Poseidon permutation (`poseidonPerm`)**: state width `t ≥ 3` (rate `1`, nonzero
   capacity `c = t - 1 ≥ 2`), `2 * Rf ≥ 2` full rounds and `Rp` partial rounds, round constants
   `rc`, invertible S-box `x ↦ x ^ 5` (`poseidonSbox`), and full-permutation bijectivity over `ℝ`
   and over `ZMod p` whenever `Nat.Coprime 5 (p - 1)`.
3. **Sponge commitment and binding**: `poseidonSpongeHash` absorbing `(A, γ, key)` into rate
   lane `0` while keeping capacity lanes `1, …, t - 1` isolated from message injection, proving
   `poseidonSponge_capacity_obstruction` and defining the explicit collision-resistance/binding
   predicate `PoseidonBindingAt`.
4. **Shared R1CS gadget (`PoseidonWit`, `PoseidonRow`)**: exact constraint-satisfaction
   equivalence `poseidonRows_satisfies_iff` reused by both `choleskyCertR1CS` and
   `choleskyRangeR1CS`.
-/

public section

namespace Papers.arxiv_2608_09087

open scoped BigOperators Matrix
open Computability

/-! ### Section 1: MDS Matrices and Invertibility -/

/-- A `t × t` matrix `M` over a commutative ring is Maximum Distance Separable (MDS) if every
`k × k` square submatrix (`1 ≤ k ≤ t`) has nonzero determinant. -/
@[nolint defsWithUnderscore]
def IsMDSMatrix {F : Type*} [CommRing F] {t : ℕ} (M : Matrix (Fin t) (Fin t) F) : Prop :=
  ∀ {k : ℕ}, 1 ≤ k → k ≤ t → ∀ (rows cols : Fin k ↪ Fin t),
    (M.submatrix rows cols).det ≠ 0

theorem isMDSMatrix_def {F : Type*} [CommRing F] {t : ℕ} (M : Matrix (Fin t) (Fin t) F) :
    IsMDSMatrix M =
      (∀ {k : ℕ}, 1 ≤ k → k ≤ t → ∀ (rows cols : Fin k ↪ Fin t),
        (M.submatrix rows cols).det ≠ 0) := by rfl

/-- Any MDS matrix of dimension `t ≥ 1` has nonzero determinant. -/
theorem IsMDSMatrix.det_ne_zero {F : Type*} [CommRing F] {t : ℕ} (ht : 1 ≤ t)
    {M : Matrix (Fin t) (Fin t) F} (hM : IsMDSMatrix M) : M.det ≠ 0 := by
  have h := hM ht le_rfl (Function.Embedding.refl (Fin t)) (Function.Embedding.refl (Fin t))
  have heq : M.submatrix (Function.Embedding.refl (Fin t)) (Function.Embedding.refl (Fin t)) = M :=
    by ext i j; rfl
  rwa [heq] at h

/-- Over a field, multiplication by any MDS matrix (`t ≥ 1`) is a bijection. -/
theorem IsMDSMatrix.mulVec_bijective {F : Type*} [Field F] {t : ℕ} (ht : 1 ≤ t)
    {M : Matrix (Fin t) (Fin t) F} (hM : IsMDSMatrix M) :
    Function.Bijective M.mulVec := by
  have hdet : IsUnit M.det := isUnit_iff_ne_zero.mpr (IsMDSMatrix.det_ne_zero ht hM)
  refine ⟨fun u v huv ↦ ?_, fun y ↦ ⟨M⁻¹.mulVec y, ?_⟩⟩
  · calc u = (1 : Matrix (Fin t) (Fin t) F).mulVec u := by simp
      _ = (M⁻¹ * M).mulVec u := by rw [Matrix.nonsing_inv_mul M hdet]
      _ = M⁻¹.mulVec (M.mulVec u) := by rw [Matrix.mulVec_mulVec]
      _ = M⁻¹.mulVec (M.mulVec v) := by rw [huv]
      _ = (M⁻¹ * M).mulVec v := by rw [← Matrix.mulVec_mulVec]
      _ = (1 : Matrix (Fin t) (Fin t) F).mulVec v := by rw [Matrix.nonsing_inv_mul M hdet]
      _ = v := by simp
  · rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec]

/-- Standard `3 × 3` circulant MDS matrix `circ(2, 1, 1)`. -/
@[nolint defsWithUnderscore]
def poseidonDefaultMDS3 (F : Type*) [CommRing F] : Matrix (Fin 3) (Fin 3) F :=
  ![![2, 1, 1], ![1, 2, 1], ![1, 1, 2]]

theorem poseidonDefaultMDS3_def (F : Type*) [CommRing F] :
    poseidonDefaultMDS3 F = ![![2, 1, 1], ![1, 2, 1], ![1, 1, 2]] := by rfl

@[simp] theorem poseidonDefaultMDS3_apply (F : Type*) [CommRing F] (i j : Fin 3) :
    poseidonDefaultMDS3 F i j = if i = j then 2 else 1 := by
  fin_cases i <;> fin_cases j <;> rfl

/-- `poseidonDefaultMDS3 F` is an MDS matrix over any field `F` with `(2 : F) ≠ 0` and
`(3 : F) ≠ 0`. -/
theorem isMDSMatrix_poseidonDefaultMDS3 {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    IsMDSMatrix (poseidonDefaultMDS3 F) := by
  intro k hk1 hk3 rows cols
  have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hk_cases with rfl | rfl | rfl
  · simp only [Matrix.det_unique, Fin.default_eq_zero, Matrix.submatrix_apply,
      poseidonDefaultMDS3_apply]
    split_ifs <;> [exact h2; exact one_ne_zero]
  · have hrow : rows 0 ≠ rows 1 := rows.injective.ne (by decide)
    have hcol : cols 0 ≠ cols 1 := cols.injective.ne (by decide)
    rw [Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply, poseidonDefaultMDS3_apply]
    set r0 := rows 0; set r1 := rows 1; set c0 := cols 0; set c1 := cols 1
    clear_value r0 r1 c0 c1
    fin_cases r0 <;> fin_cases r1 <;> fin_cases c0 <;> fin_cases c1 <;>
      simp_all <;> ring_nf <;> first
        | exact one_ne_zero
        | exact neg_ne_zero.mpr one_ne_zero
        | exact h3
        | exact neg_ne_zero.mpr h3
  · have hrow_bij : Function.Bijective rows :=
      (Fintype.bijective_iff_injective_and_card _).mpr ⟨rows.injective, rfl⟩
    have hcol_bij : Function.Bijective cols :=
      (Fintype.bijective_iff_injective_and_card _).mpr ⟨cols.injective, rfl⟩
    let σr : Equiv.Perm (Fin 3) := Equiv.ofBijective rows hrow_bij
    let σc : Equiv.Perm (Fin 3) := Equiv.ofBijective cols hcol_bij
    have hsub : ((poseidonDefaultMDS3 F).submatrix rows cols).det =
        (σr.sign : ℤ) * (σc.sign : ℤ) * (poseidonDefaultMDS3 F).det := by
      have h1 : (poseidonDefaultMDS3 F).submatrix rows cols =
          ((poseidonDefaultMDS3 F).submatrix σr id).submatrix id σc := rfl
      rw [h1, ← Matrix.det_transpose (((poseidonDefaultMDS3 F).submatrix σr id).submatrix id σc),
        Matrix.transpose_submatrix, Matrix.det_permute σc, Matrix.det_transpose,
        Matrix.det_permute σr]
      ring
    rw [hsub]
    have hdet3 : (poseidonDefaultMDS3 F).det = 4 := by
      rw [Matrix.det_fin_three]
      simp [poseidonDefaultMDS3]
      ring
    have h4 : (4 : F) ≠ 0 := by
      have : (4 : F) = 2 * 2 := by ring
      rw [this]
      exact mul_ne_zero h2 h2
    rw [hdet3]
    have hsr : ((σr.sign : ℤ) : F) = 1 ∨ ((σr.sign : ℤ) : F) = -1 := by
      rcases Int.units_eq_one_or σr.sign with h | h <;> simp [h]
    have hsc : ((σc.sign : ℤ) : F) = 1 ∨ ((σc.sign : ℤ) : F) = -1 := by
      rcases Int.units_eq_one_or σc.sign with h | h <;> simp [h]
    rcases hsr with h1 | h1 <;> rcases hsc with h2' | h2' <;> simp [h1, h2', h4]

/-! ### Section 2: HADES Poseidon Parameters, S-Box, and Permutation -/

/-- Validated HADES Poseidon sponge parameters over a commutative ring `F`:
width `t ≥ 3` (rate `1`, nonzero capacity `c = t - 1 ≥ 2`), `2 * Rf ≥ 2` full rounds, `Rp` partial
rounds, round constants `rc`, and an MDS mixing matrix `mds`. -/
structure PoseidonParams (F : Type*) [CommRing F] (t Rf Rp : ℕ) where
  /-- State width `t ≥ 3`, ensuring nonzero sponge capacity `c = t - 1 ≥ 2`. -/
  ht : 3 ≤ t
  /-- Half full-round count `Rf ≥ 1` (`2 * Rf` total full rounds). -/
  hRf : 1 ≤ Rf
  /-- Per-round additive constants of shape `(2 * Rf + Rp) × t`. -/
  rc : Fin (2 * Rf + Rp) → Fin t → F
  /-- Linear mixing matrix of shape `t × t`. -/
  mds : Matrix (Fin t) (Fin t) F
  /-- MDS property guaranteeing full branch number and linear invertibility. -/
  hmds : IsMDSMatrix mds

attribute [nolint defsWithUnderscore] PoseidonParams.rc PoseidonParams.mds

/-- Concrete `t = 3, Rf = 1, Rp = 1` Poseidon parameters over any field with `2 ≠ 0, 3 ≠ 0`. -/
@[nolint defsWithUnderscore]
def mkPoseidonParams3 {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (rc : Fin 3 → Fin 3 → F) : PoseidonParams F 3 1 1 where
  ht := le_rfl
  hRf := le_rfl
  rc := rc
  mds := poseidonDefaultMDS3 F
  hmds := isMDSMatrix_poseidonDefaultMDS3 h2 h3

/-- Standard Poseidon quintic S-box `x ↦ x ^ 5`. -/
@[nolint defsWithUnderscore]
def poseidonSbox {F : Type*} [CommRing F] (x : F) : F := x ^ 5

theorem poseidonSbox_def {F : Type*} [CommRing F] (x : F) : poseidonSbox x = x ^ 5 := by rfl

@[simp] theorem poseidonSbox_apply {F : Type*} [CommRing F] (x : F) :
    poseidonSbox x = x ^ 5 := by rfl

/-- Over `ZMod p` for any prime `p` with `Nat.Coprime 5 (p - 1)`, the quintic S-box `x ↦ x ^ 5`
is a bijection. -/
theorem poseidonSbox_bijective_zmod {p : ℕ} [Fact (Nat.Prime p)]
    (hcop : Nat.Coprime 5 (p - 1)) :
    Function.Bijective (poseidonSbox (F := ZMod p)) := by
  have hp : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  by_cases hp2 : p = 2
  · subst hp2
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun x y hxy ↦ ?_, rfl⟩
    fin_cases x <;> fin_cases y <;> first | rfl | (exfalso; revert hxy; decide)
  · have hm : 1 < p - 1 := by omega
    have hne : NeZero (p - 1) := ⟨by omega⟩
    let u : (ZMod (p - 1))ˣ := ZMod.unitOfCoprime 5 hcop
    let d : ℕ := ((u⁻¹ : (ZMod (p - 1))ˣ) : ZMod (p - 1)).val
    have hinv : (u : ZMod (p - 1)) * ((u⁻¹ : (ZMod (p - 1))ˣ) : ZMod (p - 1)) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hu : (u : ZMod (p - 1)) = (5 : ZMod (p - 1)) := ZMod.coe_unitOfCoprime 5 hcop
    have hd_mod : (5 * d) % (p - 1) = 1 := by
      have hcast : ((5 * d : ℕ) : ZMod (p - 1)) = ((1 : ℕ) : ZMod (p - 1)) := by
        simp [d, hu, Nat.cast_mul]
      have hval := congr_arg ZMod.val hcast
      rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hm] at hval
    have hd_pos : 0 < d := by
      rcases Nat.eq_zero_or_pos d with hd0 | hdpos
      · simp [hd0] at hd_mod
      · exact hdpos
    have hleft : Function.LeftInverse (fun y : ZMod p ↦ y ^ d) (poseidonSbox (F := ZMod p)) := by
      intro x
      dsimp [poseidonSbox]
      rw [← pow_mul]
      have hdiv : 5 * d = 1 + (p - 1) * ((5 * d) / (p - 1)) := by
        have hdm := Nat.div_add_mod (5 * d) (p - 1)
        omega
      by_cases hx : x = 0
      · subst hx
        have hpos5d : 0 < 5 * d := by omega
        simp [zero_pow hpos5d.ne']
      · rw [hdiv, pow_add, pow_one, pow_mul]
        have hflt : x ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx
        simp [hflt]
    exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hleft.injective, rfl⟩

/-- Over `ℝ`, the quintic S-box `x ↦ x ^ 5` is a bijection. -/
theorem poseidonSbox_bijective_real : Function.Bijective (poseidonSbox (F := ℝ)) := by
  have hmono : StrictMono (poseidonSbox (F := ℝ)) := by
    intro a b hab
    exact Odd.strictMono_pow (by decide : Odd 5) hab
  refine ⟨hmono.injective, fun y ↦ ?_⟩
  by_cases hy : 0 ≤ y
  · refine ⟨y ^ ((1 : ℝ) / 5), ?_⟩
    dsimp [poseidonSbox]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy]
    norm_num
  · have hy' : 0 ≤ -y := by linarith
    refine ⟨-((-y) ^ ((1 : ℝ) / 5)), ?_⟩
    dsimp [poseidonSbox]
    have h5 : (-((-y) ^ ((1 : ℝ) / 5))) ^ 5 = -(((-y) ^ ((1 : ℝ) / 5)) ^ 5) := by ring
    rw [h5, ← Real.rpow_natCast, ← Real.rpow_mul hy']
    norm_num

/-- Predicate identifying the `2 * Rf` full rounds (initial `Rf` and final `Rf` rounds) among
`2 * Rf + Rp` rounds. -/
@[nolint defsWithUnderscore]
def isFullRound (Rf Rp : ℕ) (ℓ : Fin (2 * Rf + Rp)) : Prop :=
  ℓ.1 < Rf ∨ Rf + Rp ≤ ℓ.1

@[nolint defsWithUnderscore]
instance instDecidableIsFullRound (Rf Rp : ℕ) (ℓ : Fin (2 * Rf + Rp)) :
    Decidable (isFullRound Rf Rp ℓ) :=
  inferInstanceAs (Decidable (ℓ.1 < Rf ∨ Rf + Rp ≤ ℓ.1))

/-- Map full-round index `f : Fin (2 * Rf)` into `Fin (2 * Rf + Rp)`. -/
@[nolint defsWithUnderscore]
def fullIdxToRound (Rf Rp : ℕ) (f : Fin (2 * Rf)) : Fin (2 * Rf + Rp) :=
  if hf : f.1 < Rf then ⟨f.1, by omega⟩ else ⟨f.1 + Rp, by omega⟩

/-- Map partial-round index `p : Fin Rp` into `Fin (2 * Rf + Rp)`. -/
@[nolint defsWithUnderscore]
def partIdxToRound (Rf Rp : ℕ) (p : Fin Rp) : Fin (2 * Rf + Rp) :=
  ⟨Rf + p.1, by omega⟩

theorem isFullRound_fullIdxToRound (Rf Rp : ℕ) (f : Fin (2 * Rf)) :
    isFullRound Rf Rp (fullIdxToRound Rf Rp f) := by
  dsimp [isFullRound, fullIdxToRound]
  split_ifs with h
  · left; exact h
  · right; dsimp; omega

theorem not_isFullRound_partIdxToRound (Rf Rp : ℕ) (p : Fin Rp) :
    ¬ isFullRound Rf Rp (partIdxToRound Rf Rp p) := by
  dsimp [isFullRound, partIdxToRound]
  omega

theorem fullIdxToRound_injective (Rf Rp : ℕ) : Function.Injective (fullIdxToRound Rf Rp) := by
  intro a b hab
  have hval := congr_arg Fin.val hab
  dsimp [fullIdxToRound] at hval
  split_ifs at hval with ha hb <;> dsimp at hval <;> ext <;> omega

theorem partIdxToRound_injective (Rf Rp : ℕ) : Function.Injective (partIdxToRound Rf Rp) := by
  intro a b hab
  have hval := congr_arg Fin.val hab
  dsimp [partIdxToRound] at hval
  ext; omega

/-- One HADES Poseidon round: AddRoundConstants, full or partial quintic S-box layer, and MDS
matrix multiplication. -/
@[nolint defsWithUnderscore]
def poseidonRound {F : Type*} [CommRing F] {t Rf Rp : ℕ}
    (params : PoseidonParams F t Rf Rp) (ℓ : Fin (2 * Rf + Rp)) (s : Fin t → F) :
    Fin t → F :=
  let u : Fin t → F := fun j ↦ s j + params.rc ℓ j
  let v : Fin t → F := fun j ↦
    if isFullRound Rf Rp ℓ ∨ j.1 = 0 then poseidonSbox (u j) else u j
  params.mds *ᵥ v

/-- Iterated HADES Poseidon rounds after executing the first `n` rounds. -/
@[nolint defsWithUnderscore]
def poseidonRoundSeq {F : Type*} [CommRing F] {t Rf Rp : ℕ}
    (params : PoseidonParams F t Rf Rp) (s : Fin t → F) : ℕ → Fin t → F
  | 0 => s
  | n + 1 =>
    if hn : n < 2 * Rf + Rp then
      poseidonRound params ⟨n, hn⟩ (poseidonRoundSeq params s n)
    else poseidonRoundSeq params s n

@[simp] theorem poseidonRoundSeq_zero {F : Type*} [CommRing F] {t Rf Rp : ℕ}
    (params : PoseidonParams F t Rf Rp) (s : Fin t → F) :
    poseidonRoundSeq params s 0 = s := by rfl

theorem poseidonRoundSeq_succ_of_lt {F : Type*} [CommRing F] {t Rf Rp : ℕ}
    (params : PoseidonParams F t Rf Rp) (s : Fin t → F) {n : ℕ} (hn : n < 2 * Rf + Rp) :
    poseidonRoundSeq params s (n + 1) =
      poseidonRound params ⟨n, hn⟩ (poseidonRoundSeq params s n) := by
  change (if hn' : n < 2 * Rf + Rp then poseidonRound params ⟨n, hn'⟩ (poseidonRoundSeq params s n)
    else poseidonRoundSeq params s n) = _
  simp [hn]

/-- Complete `(2 * Rf + Rp)`-round HADES Poseidon permutation on `Fin t → F`. -/
@[nolint defsWithUnderscore]
def poseidonPerm {F : Type*} [CommRing F] {t Rf Rp : ℕ}
    (params : PoseidonParams F t Rf Rp) (s : Fin t → F) : Fin t → F :=
  poseidonRoundSeq params s (2 * Rf + Rp)

theorem poseidonRound_bijective_of_sbox {F : Type*} [Field F] {t Rf Rp : ℕ}
    (params : PoseidonParams F t Rf Rp)
    (hsbox : Function.Bijective (poseidonSbox (F := F))) (ℓ : Fin (2 * Rf + Rp)) :
    Function.Bijective (poseidonRound params ℓ) := by
  have ht1 : 1 ≤ t := by have := params.ht; omega
  have hmds : Function.Bijective params.mds.mulVec :=
    IsMDSMatrix.mulVec_bijective ht1 params.hmds
  have harc : Function.Bijective (fun s : Fin t → F ↦ fun j ↦ s j + params.rc ℓ j) := by
    refine ⟨fun a b hab ↦ funext fun j ↦ ?_, fun y ↦ ⟨fun j ↦ y j - params.rc ℓ j, ?_⟩⟩
    · have hj := congr_fun hab j
      simpa using hj
    · ext j; ring
  have hsub : Function.Bijective (fun u : Fin t → F ↦ fun j : Fin t ↦
      if isFullRound Rf Rp ℓ ∨ j.1 = 0 then poseidonSbox (u j) else u j) := by
    refine ⟨fun a b hab ↦ funext fun j ↦ ?_, fun y ↦ ?_⟩
    · have hj := congr_fun hab j
      dsimp only at hj
      split_ifs at hj with h
      · exact hsbox.1 hj
      · exact hj
    · choose inv hinv using hsbox.2
      refine ⟨fun j ↦ if isFullRound Rf Rp ℓ ∨ j.1 = 0 then inv (y j) else y j, ?_⟩
      ext j
      dsimp only
      split_ifs with h
      · exact hinv (y j)
      · rfl
  have hcomp : poseidonRound params ℓ =
      params.mds.mulVec ∘
        ((fun u : Fin t → F ↦ fun j : Fin t ↦
          if isFullRound Rf Rp ℓ ∨ j.1 = 0 then poseidonSbox (u j) else u j) ∘
         (fun s : Fin t → F ↦ fun j ↦ s j + params.rc ℓ j)) := rfl
  rw [hcomp]
  exact hmds.comp (hsub.comp harc)

/-- Over `ZMod p` with `Nat.Coprime 5 (p - 1)`, `poseidonPerm` is a bijection on
`Fin t → ZMod p`. -/
theorem poseidonPerm_bijective_zmod {p t Rf Rp : ℕ} [Fact (Nat.Prime p)]
    (hcop : Nat.Coprime 5 (p - 1)) (params : PoseidonParams (ZMod p) t Rf Rp) :
    Function.Bijective (poseidonPerm params) := by
  have hseq : ∀ n, Function.Bijective (fun s ↦ poseidonRoundSeq params s n) := by
    intro n
    induction n with
    | zero => exact Function.bijective_id
    | succ n ih =>
      by_cases hn : n < 2 * Rf + Rp
      · have hfn : (fun s ↦ poseidonRoundSeq params s (n + 1)) =
            (poseidonRound params ⟨n, hn⟩) ∘ (fun s ↦ poseidonRoundSeq params s n) := by
          ext s j; simp [poseidonRoundSeq, hn]
        rw [hfn]
        exact (poseidonRound_bijective_of_sbox params (poseidonSbox_bijective_zmod hcop)
          ⟨n, hn⟩).comp ih
      · have hfn : (fun s ↦ poseidonRoundSeq params s (n + 1)) =
            (fun s ↦ poseidonRoundSeq params s n) := by
          ext s j; simp [poseidonRoundSeq, hn]
        rw [hfn]
        exact ih
  exact hseq (2 * Rf + Rp)

/-- Over `ℝ`, `poseidonPerm` is a bijection on `Fin t → ℝ`. -/
theorem poseidonPerm_bijective_real {t Rf Rp : ℕ} (params : PoseidonParams ℝ t Rf Rp) :
    Function.Bijective (poseidonPerm params) := by
  have hseq : ∀ n, Function.Bijective (fun s ↦ poseidonRoundSeq params s n) := by
    intro n
    induction n with
    | zero => exact Function.bijective_id
    | succ n ih =>
      by_cases hn : n < 2 * Rf + Rp
      · have hfn : (fun s ↦ poseidonRoundSeq params s (n + 1)) =
            (poseidonRound params ⟨n, hn⟩) ∘ (fun s ↦ poseidonRoundSeq params s n) := by
          ext s j; simp [poseidonRoundSeq, hn]
        rw [hfn]
        exact (poseidonRound_bijective_of_sbox params poseidonSbox_bijective_real ⟨n, hn⟩).comp ih
      · have hfn : (fun s ↦ poseidonRoundSeq params s (n + 1)) =
            (fun s ↦ poseidonRoundSeq params s n) := by
          ext s j; simp [poseidonRoundSeq, hn]
        rw [hfn]
        exact ih
  exact hseq (2 * Rf + Rp)

/-! ### Section 3: Poseidon Sponge Commitment and Capacity Separation -/

/-- Flattened message stream `(A_{0,0}, …, A_{K-1,K-1}, γ, key)` absorbed by the Poseidon
sponge. -/
@[nolint defsWithUnderscore]
def hashMsg {F : Type*} {K : ℕ} (A : Matrix (Fin K) (Fin K) F) (γ key : F)
    (t : Fin (K * K + 2)) : F :=
  if h : t.1 < K * K then
    have hK : 0 < K := Nat.pos_of_ne_zero (by rintro rfl; simp at h)
    A ⟨t.1 / K, Nat.div_lt_of_lt_mul h⟩ ⟨t.1 % K, Nat.mod_lt _ hK⟩
  else if t.1 = K * K then γ
  else key

theorem hashMsg_def {F : Type*} {K : ℕ} (A : Matrix (Fin K) (Fin K) F) (γ key : F) :
    hashMsg A γ key = fun t : Fin (K * K + 2) ↦
      if h : t.1 < K * K then
        have hK : 0 < K := Nat.pos_of_ne_zero (by rintro rfl; simp at h)
        A ⟨t.1 / K, Nat.div_lt_of_lt_mul h⟩ ⟨t.1 % K, Nat.mod_lt _ hK⟩
      else if t.1 = K * K then γ
      else key := by rfl

/-- Sponge state after absorbing the first `n` message elements into rate lane `0` (preserving
capacity lanes `1, …, t - 1`) and applying `poseidonPerm params` at each step. -/
@[nolint defsWithUnderscore]
def poseidonSpongeState {F : Type*} [CommRing F] {K t Rf Rp : ℕ}
    (params : PoseidonParams F t Rf Rp) (msg : Fin (K * K + 2) → F) :
    ℕ → Fin t → F
  | 0 => 0
  | n + 1 =>
    if hn : n < K * K + 2 then
      let sPrev := poseidonSpongeState params msg n
      let sAbsorb := sPrev + Pi.single ⟨0, by have := params.ht; omega⟩ (msg ⟨n, hn⟩)
      poseidonPerm params sAbsorb
    else poseidonSpongeState params msg n

@[simp] theorem poseidonSpongeState_zero {F : Type*} [CommRing F] {K t Rf Rp : ℕ}
    (params : PoseidonParams F t Rf Rp) (msg : Fin (K * K + 2) → F) :
    poseidonSpongeState params msg 0 = 0 := by rfl

theorem poseidonSpongeState_succ_of_lt {F : Type*} [CommRing F] {K t Rf Rp : ℕ}
    (params : PoseidonParams F t Rf Rp) (msg : Fin (K * K + 2) → F) {n : ℕ}
    (hn : n < K * K + 2) :
    poseidonSpongeState params msg (n + 1) =
      poseidonPerm params
        (poseidonSpongeState params msg n +
          Pi.single ⟨0, by have := params.ht; omega⟩ (msg ⟨n, hn⟩)) := by
  simp [poseidonSpongeState, hn]

/-- Poseidon sponge commitment `H(A, γ, key)`: absorb `(A, γ, key)` into rate lane `0` of a
width-`t ≥ 3` Poseidon permutation (with capacity `c = t - 1 ≥ 2`) and squeeze rate lane `0`. -/
@[nolint defsWithUnderscore]
def poseidonSpongeHash {F : Type*} [CommRing F] {K t Rf Rp : ℕ}
    (params : PoseidonParams F t Rf Rp) (A : Matrix (Fin K) (Fin K) F) (γ key : F) : F :=
  poseidonSpongeState params (hashMsg A γ key) (K * K + 2) ⟨0, by have := params.ht; omega⟩

theorem poseidonSpongeHash_def {F : Type*} [CommRing F] {K t Rf Rp : ℕ}
    (params : PoseidonParams F t Rf Rp) (A : Matrix (Fin K) (Fin K) F) (γ key : F) :
    poseidonSpongeHash params A γ key =
      poseidonSpongeState params (hashMsg A γ key) (K * K + 2)
        ⟨0, by have := params.ht; omega⟩ := by rfl

/-- Prefix states up to `n ≤ K * K + 1` do not depend on the final `key` input. -/
theorem poseidonSpongeState_prefix_eq {F : Type*} [CommRing F] {K t Rf Rp : ℕ}
    (params : PoseidonParams F t Rf Rp) (A : Matrix (Fin K) (Fin K) F) (γ key₁ key₂ : F) :
    ∀ n ≤ K * K + 1,
      poseidonSpongeState params (hashMsg A γ key₁) n =
        poseidonSpongeState params (hashMsg A γ key₂) n := by
  intro n hn
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn_lt : n < K * K + 2 := by omega
    rw [poseidonSpongeState_succ_of_lt params _ hn_lt,
        poseidonSpongeState_succ_of_lt params _ hn_lt]
    rw [ih (by omega)]
    have hmsg : hashMsg A γ key₁ ⟨n, hn_lt⟩ = hashMsg A γ key₂ ⟨n, hn_lt⟩ := by
      dsimp [hashMsg]
      split_ifs with h1 h2
      · rfl
      · rfl
      · exfalso; omega
    rw [hmsg]

/-- **Capacity-lane obstruction to last-message key cancellation**: unlike a width-1 zero-capacity
sponge, `key` is absorbed exclusively into rate lane `0`, so if two configurations `(A₁, γ₁)` and
`(A₂, γ₂)` differ in any capacity lane `j` (`0 < j.1`) prior to absorbing `key`, no choices of
`key₁, key₂` can match the pre-permutation states (nor the post-permutation full states over `ℝ` or
over `ZMod p` when `Nat.Coprime 5 (p - 1)`). -/
theorem poseidonSponge_capacity_obstruction {F : Type*} [CommRing F] {K t Rf Rp : ℕ}
    (params : PoseidonParams F t Rf Rp) (A₁ A₂ : Matrix (Fin K) (Fin K) F)
    (γ₁ γ₂ : F) (j : Fin t) (hj : 0 < j.1)
    (hcap : poseidonSpongeState params (hashMsg A₁ γ₁ 0) (K * K + 1) j ≠
      poseidonSpongeState params (hashMsg A₂ γ₂ 0) (K * K + 1) j) :
    ∀ key₁ key₂ : F,
      poseidonSpongeState params (hashMsg A₁ γ₁ key₁) (K * K + 1) +
          Pi.single ⟨0, by have := params.ht; omega⟩ key₁ ≠
        poseidonSpongeState params (hashMsg A₂ γ₂ key₂) (K * K + 1) +
          Pi.single ⟨0, by have := params.ht; omega⟩ key₂ := by
  intro key₁ key₂ heq
  have hj_eval := congr_fun heq j
  have hne0 : j ≠ ⟨0, by have := params.ht; omega⟩ := fun h ↦ by
    have hval := congr_arg Fin.val h
    change j.1 = 0 at hval
    omega
  simp only [Pi.add_apply, Pi.single_apply, hne0, ↓reduceIte, add_zero] at hj_eval
  rw [poseidonSpongeState_prefix_eq params A₁ γ₁ key₁ 0 (K * K + 1) le_rfl,
      poseidonSpongeState_prefix_eq params A₂ γ₂ key₂ 0 (K * K + 1) le_rfl] at hj_eval
  exact hcap hj_eval

private lemma poseidonPerm_zero_of_rc_zero {t Rf Rp : ℕ}
    (params : PoseidonParams ℝ t Rf Rp) (hrc : ∀ ℓ j, params.rc ℓ j = 0) :
    poseidonPerm params 0 = 0 := by
  have hround : ∀ ℓ, poseidonRound params ℓ 0 = 0 := fun ℓ ↦ by
    ext i; simp [poseidonRound, poseidonSbox, hrc, Matrix.mulVec, dotProduct]
  have hseq : ∀ n, poseidonRoundSeq params 0 n = 0 := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      by_cases hn : n < 2 * Rf + Rp
      · rw [poseidonRoundSeq_succ_of_lt params 0 hn, ih]; exact hround ⟨n, hn⟩
      · simp [poseidonRoundSeq, hn, ih]
  exact hseq (2 * Rf + Rp)

private lemma poseidonSpongeState_eq_zero_of_msg_zero {K t Rf Rp : ℕ}
    (params : PoseidonParams ℝ t Rf Rp) (hrc : ∀ ℓ j, params.rc ℓ j = 0)
    (msg : Fin (K * K + 2) → ℝ) (hmsg : ∀ m : Fin (K * K + 2), m.1 < K * K + 1 → msg m = 0) :
    ∀ n ≤ K * K + 1, poseidonSpongeState params msg n = 0 := by
  intro n hn
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn1 : n < K * K + 1 := by omega
    have hn2 : n < K * K + 2 := by omega
    rw [poseidonSpongeState_succ_of_lt params msg hn2, ih (by omega), hmsg ⟨n, hn2⟩ hn1]
    simp only [Pi.single_zero, add_zero]; exact poseidonPerm_zero_of_rc_zero params hrc

private lemma poseidonRound_pos_of_nonneg_exists_pos {t Rf Rp : ℕ}
    (params : PoseidonParams ℝ t Rf Rp) (hrc : ∀ ℓ j, 0 ≤ params.rc ℓ j)
    (hmds : ∀ i j, 1 ≤ params.mds i j) {s : Fin t → ℝ}
    (hs_nn : ∀ j, 0 ≤ s j) (hs_pos : ∃ j, 0 < s j) (ℓ : Fin (2 * Rf + Rp)) :
    ∀ i, 0 < poseidonRound params ℓ s i := by
  intro i; dsimp [poseidonRound]; rw [Matrix.mulVec_apply]
  let v : Fin t → ℝ := fun j ↦
    if isFullRound Rf Rp ℓ ∨ j.1 = 0 then poseidonSbox (s j + params.rc ℓ j)
    else s j + params.rc ℓ j
  have hv_nn : ∀ j, 0 ≤ v j := fun j ↦ by
    have hu := add_nonneg (hs_nn j) (hrc ℓ j); dsimp [v]
    split_ifs <;> [exact pow_nonneg hu 5; exact hu]
  obtain ⟨j₀, hj₀⟩ := hs_pos
  have hv_pos : 0 < v j₀ := by
    have hu := add_pos_of_pos_of_nonneg hj₀ (hrc ℓ j₀); dsimp [v]
    split_ifs <;> [exact pow_pos hu 5; exact hu]
  exact lt_of_lt_of_le (mul_pos (lt_of_lt_of_le zero_lt_one (hmds i j₀)) hv_pos)
    (Finset.single_le_sum (fun j _ ↦ mul_nonneg (le_trans zero_le_one (hmds i j)) (hv_nn j))
      (Finset.mem_univ j₀))

private lemma poseidonPerm_pos_of_nonneg_exists_pos {t Rf Rp : ℕ}
    (params : PoseidonParams ℝ t Rf Rp) (hrc : ∀ ℓ j, 0 ≤ params.rc ℓ j)
    (hmds : ∀ i j, 1 ≤ params.mds i j) {s : Fin t → ℝ}
    (hs_nn : ∀ j, 0 ≤ s j) (hs_pos : ∃ j, 0 < s j) :
    ∀ i, 0 < poseidonPerm params s i := by
  have hseq : ∀ n, 1 ≤ n → n ≤ 2 * Rf + Rp → ∀ i, 0 < poseidonRoundSeq params s n i := by
    intro n hn1 hn2
    induction n with
    | zero => omega
    | succ n ih =>
      have hn_lt : n < 2 * Rf + Rp := by omega
      rw [poseidonRoundSeq_succ_of_lt params s hn_lt]
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · rw [poseidonRoundSeq_zero]
        exact poseidonRound_pos_of_nonneg_exists_pos params hrc hmds hs_nn hs_pos ⟨0, hn_lt⟩
      · have ih' := ih hn_pos (by omega)
        have ht_pos : 0 < t := by have := params.ht; omega
        exact poseidonRound_pos_of_nonneg_exists_pos params hrc hmds
          (fun j ↦ (ih' j).le) ⟨⟨0, ht_pos⟩, ih' ⟨0, ht_pos⟩⟩ ⟨n, hn_lt⟩
  exact hseq (2 * Rf + Rp) (by have := params.hRf; omega) le_rfl

private lemma poseidonSpongeState_pos_of_head_pos {K t Rf Rp : ℕ}
    (params : PoseidonParams ℝ t Rf Rp) (hrc : ∀ ℓ j, 0 ≤ params.rc ℓ j)
    (hmds : ∀ i j, 1 ≤ params.mds i j) (msg : Fin (K * K + 2) → ℝ)
    (hmsg_nn : ∀ m, 0 ≤ msg m) (hm0 : 0 < K * K + 2) (hmsg0 : 0 < msg ⟨0, hm0⟩) :
    ∀ n, 1 ≤ n → n ≤ K * K + 1 → ∀ i, 0 < poseidonSpongeState params msg n i := by
  intro n hn1 hn2
  induction n with
  | zero => omega
  | succ n ih =>
    have hn_lt : n < K * K + 2 := by omega
    rw [poseidonSpongeState_succ_of_lt params msg hn_lt]
    refine poseidonPerm_pos_of_nonneg_exists_pos params hrc hmds (fun j ↦ ?_) ?_
    · simp only [Pi.add_apply, Pi.single_apply]
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · rw [poseidonSpongeState_zero, Pi.zero_apply, zero_add]
        split_ifs <;> [exact hmsg_nn _; exact le_rfl]
      · have ih' := ih hn_pos (by omega) j
        split_ifs <;> [exact add_nonneg ih'.le (hmsg_nn _); (rw [add_zero]; exact ih'.le)]
    · refine ⟨⟨0, by have := params.ht; omega⟩, ?_⟩
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · simpa [poseidonSpongeState_zero] using hmsg0
      · simpa using add_pos_of_pos_of_nonneg (ih hn_pos (by omega) _) (hmsg_nn _)

private lemma poseidonSponge_capacity_obstruction_of
    (params : PoseidonParams ℝ 3 1 1) (hrc0 : ∀ ℓ k, params.rc ℓ k = 0)
    (hmds : ∀ i k, 1 ≤ params.mds i k) (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ)
    (hA₁_zero : A₁ = 0) (hA₂_nn : ∀ i k, 0 ≤ A₂ i k) (hA₂_pos : 0 < A₂ 0 0) :
    0 < (⟨1, by decide⟩ : Fin 3).1 ∧
      poseidonSpongeState params (hashMsg A₁ 0 0) (2 * 2 + 1) ⟨1, by decide⟩ ≠
        poseidonSpongeState params (hashMsg A₂ 0 0) (2 * 2 + 1) ⟨1, by decide⟩ ∧
      (∀ key₁ key₂ : ℝ,
        poseidonSpongeState params (hashMsg A₁ 0 key₁) (2 * 2 + 1) + Pi.single ⟨0, by decide⟩ key₁ ≠
          poseidonSpongeState params (hashMsg A₂ 0 key₂) (2 * 2 + 1) +
            Pi.single ⟨0, by decide⟩ key₂) ∧
      (∀ key₁ key₂ : ℝ, poseidonSpongeState params (hashMsg A₁ 0 key₁) (2 * 2 + 2) ≠
        poseidonSpongeState params (hashMsg A₂ 0 key₂) (2 * 2 + 2)) := by
  have hrc_nn : ∀ ℓ k, 0 ≤ params.rc ℓ k := fun ℓ k ↦ (hrc0 ℓ k).ge
  have hA₁ : poseidonSpongeState params (hashMsg A₁ 0 0) (2 * 2 + 1) ⟨1, by decide⟩ = 0 :=
    congr_fun (poseidonSpongeState_eq_zero_of_msg_zero params hrc0 (hashMsg A₁ 0 0)
      (fun m hm ↦ by fin_cases m <;> simp [hashMsg, hA₁_zero] at hm ⊢) (2 * 2 + 1) le_rfl)
      ⟨1, by decide⟩
  have hA₂_msg0 : 0 < hashMsg A₂ 0 0 ⟨0, by decide⟩ := hA₂_pos
  have hcap : poseidonSpongeState params (hashMsg A₁ 0 0) (2 * 2 + 1) ⟨1, by decide⟩ ≠
      poseidonSpongeState params (hashMsg A₂ 0 0) (2 * 2 + 1) ⟨1, by decide⟩ := by
    rw [hA₁]; refine ne_of_lt ?_; generalize hneq : (2 * 2 + 1 : ℕ) = n
    exact poseidonSpongeState_pos_of_head_pos (K := 2) params hrc_nn hmds (hashMsg A₂ 0 0)
      (fun m ↦ by dsimp [hashMsg]; split_ifs <;> [exact hA₂_nn _ _; exact le_rfl; exact le_rfl])
      (by decide) hA₂_msg0 n (by omega) (by omega) ⟨1, by decide⟩
  have hpre := poseidonSponge_capacity_obstruction params A₁ A₂ 0 0 ⟨1, by decide⟩ (by decide) hcap
  refine ⟨by decide, hcap, hpre, fun key₁ key₂ heq ↦ ?_⟩
  rw [poseidonSpongeState_succ_of_lt params (hashMsg A₁ 0 key₁) (n := 2 * 2 + 1) (by decide),
    poseidonSpongeState_succ_of_lt params (hashMsg A₂ 0 key₂) (n := 2 * 2 + 1) (by decide),
    show hashMsg A₁ 0 key₁ ⟨2 * 2 + 1, by decide⟩ = key₁ from rfl,
    show hashMsg A₂ 0 key₂ ⟨2 * 2 + 1, by decide⟩ = key₂ from rfl] at heq
  exact hpre key₁ key₂ ((poseidonPerm_bijective_real params).injective heq)

/-- **Unconditional capacity-lane non-cancellation witness**: for `t = 3, Rf = 1, Rp = 1` over `ℝ`,
distinct `2 × 2` matrices `A₁ = 0` and `A₂ = ![![1, 0], ![0, 0]]` diverge strictly on capacity lane
`1` before absorbing `key`, preventing any `(key₁, key₂)` from matching either the pre-permutation
or post-permutation states at the final step. -/
theorem poseidonSponge_capacity_obstruction_witness :
    ∃ (params : PoseidonParams ℝ 3 1 1) (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ) (j : Fin 3),
      0 < j.1 ∧
      poseidonSpongeState params (hashMsg A₁ 0 0) (2 * 2 + 1) j ≠
        poseidonSpongeState params (hashMsg A₂ 0 0) (2 * 2 + 1) j ∧
      (∀ key₁ key₂ : ℝ,
        poseidonSpongeState params (hashMsg A₁ 0 key₁) (2 * 2 + 1) +
            Pi.single ⟨0, by decide⟩ key₁ ≠
          poseidonSpongeState params (hashMsg A₂ 0 key₂) (2 * 2 + 1) +
            Pi.single ⟨0, by decide⟩ key₂) ∧
      (∀ key₁ key₂ : ℝ,
        poseidonSpongeState params (hashMsg A₁ 0 key₁) (2 * 2 + 2) ≠
          poseidonSpongeState params (hashMsg A₂ 0 key₂) (2 * 2 + 2)) := by
  let params : PoseidonParams ℝ 3 1 1 :=
    mkPoseidonParams3 (F := ℝ) (by norm_num) (by norm_num) (fun _ _ ↦ 0)
  let A₁ : Matrix (Fin 2) (Fin 2) ℝ := 0
  let A₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
  refine ⟨params, A₁, A₂, ⟨1, by decide⟩, poseidonSponge_capacity_obstruction_of params
    (fun _ _ ↦ rfl) (fun i k ↦ by
      change 1 ≤ poseidonDefaultMDS3 ℝ i k
      rw [poseidonDefaultMDS3_apply]; split_ifs <;> norm_num)
    A₁ A₂ rfl (fun i k ↦ by fin_cases i <;> fin_cases k <;> norm_num [A₂]) (by norm_num [A₂])⟩

/-- Explicit commitment-binding / second-preimage-resistance hypothesis at a pair of openings
`(A₀, γ₀, key₀)` and `(A₁, γ₁, key₁)`: matching Poseidon outputs bind `(A₁, γ₁) = (A₀, γ₀)`. -/
@[nolint defsWithUnderscore]
def PoseidonBindingAt {F : Type*} [CommRing F] {K t Rf Rp : ℕ}
    (params : PoseidonParams F t Rf Rp) (A₀ A₁ : Matrix (Fin K) (Fin K) F)
    (γ₀ γ₁ key₀ key₁ : F) : Prop :=
  poseidonSpongeHash params A₁ γ₁ key₁ = poseidonSpongeHash params A₀ γ₀ key₀ →
    A₁ = A₀ ∧ γ₁ = γ₀

theorem poseidonBindingAt_def {F : Type*} [CommRing F] {K t Rf Rp : ℕ}
    (params : PoseidonParams F t Rf Rp) (A₀ A₁ : Matrix (Fin K) (Fin K) F)
    (γ₀ γ₁ key₀ key₁ : F) :
    PoseidonBindingAt params A₀ A₁ γ₀ γ₁ key₀ key₁ =
      (poseidonSpongeHash params A₁ γ₁ key₁ = poseidonSpongeHash params A₀ γ₀ key₀ →
        A₁ = A₀ ∧ γ₁ = γ₀) := by rfl

/-! ### Section 4: Shared Poseidon Sponge R1CS Gadget -/

/-- Private witness wire index type for the `K * K + 2`-step Poseidon sponge gadget. -/
@[nolint defsWithUnderscore]
abbrev PoseidonWit (K t Rf Rp : ℕ) : Type :=
  Fin (K * K + 2) ×
    (((Fin 3 × Fin (2 * Rf) × Fin t) ⊕ (Fin 3 × Fin Rp)) ⊕ (Fin (2 * Rf + Rp) × Fin t))

private def pwFullSq {K t Rf Rp : ℕ} (step : Fin (K * K + 2)) (f : Fin (2 * Rf)) (j : Fin t) :
    PoseidonWit K t Rf Rp :=
  (step, .inl (.inl (0, f, j)))

private def pwFullQd {K t Rf Rp : ℕ} (step : Fin (K * K + 2)) (f : Fin (2 * Rf)) (j : Fin t) :
    PoseidonWit K t Rf Rp :=
  (step, .inl (.inl (1, f, j)))

private def pwFullSb {K t Rf Rp : ℕ} (step : Fin (K * K + 2)) (f : Fin (2 * Rf)) (j : Fin t) :
    PoseidonWit K t Rf Rp :=
  (step, .inl (.inl (2, f, j)))

private def pwPartSq {K t Rf Rp : ℕ} (step : Fin (K * K + 2)) (p : Fin Rp) :
    PoseidonWit K t Rf Rp :=
  (step, .inl (.inr (0, p)))

private def pwPartQd {K t Rf Rp : ℕ} (step : Fin (K * K + 2)) (p : Fin Rp) :
    PoseidonWit K t Rf Rp :=
  (step, .inl (.inr (1, p)))

private def pwPartSb {K t Rf Rp : ℕ} (step : Fin (K * K + 2)) (p : Fin Rp) :
    PoseidonWit K t Rf Rp :=
  (step, .inl (.inr (2, p)))

private def pwSt {K t Rf Rp : ℕ} (step : Fin (K * K + 2)) (ℓ : Fin (2 * Rf + Rp)) (j : Fin t) :
    PoseidonWit K t Rf Rp :=
  (step, .inr (ℓ, j))

/-- Number of private witness wires in the Poseidon sponge gadget. -/
@[nolint defsWithUnderscore]
def poseidonNumWit (K t Rf Rp : ℕ) : ℕ :=
  (K * K + 2) * (8 * Rf * t + Rp * (3 + t))

/-- Definitional expansion of `poseidonNumWit`. -/
theorem poseidonNumWit_def (K t Rf Rp : ℕ) :
    poseidonNumWit K t Rf Rp = (K * K + 2) * (8 * Rf * t + Rp * (3 + t)) := by rfl

theorem card_poseidonWit (K t Rf Rp : ℕ) :
    Fintype.card (PoseidonWit K t Rf Rp) = poseidonNumWit K t Rf Rp := by
  dsimp [PoseidonWit, poseidonNumWit]
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  ring

/-- Constraint row index type for the `K * K + 2`-step Poseidon sponge gadget plus final output
equality constraint. -/
@[nolint defsWithUnderscore]
abbrev PoseidonRow (K t Rf Rp : ℕ) : Type := PoseidonWit K t Rf Rp ⊕ Unit

private def prFullSq {K t Rf Rp : ℕ} (step : Fin (K * K + 2)) (f : Fin (2 * Rf)) (j : Fin t) :
    PoseidonRow K t Rf Rp :=
  .inl (pwFullSq step f j)

private def prFullQd {K t Rf Rp : ℕ} (step : Fin (K * K + 2)) (f : Fin (2 * Rf)) (j : Fin t) :
    PoseidonRow K t Rf Rp :=
  .inl (pwFullQd step f j)

private def prFullSb {K t Rf Rp : ℕ} (step : Fin (K * K + 2)) (f : Fin (2 * Rf)) (j : Fin t) :
    PoseidonRow K t Rf Rp :=
  .inl (pwFullSb step f j)

private def prPartSq {K t Rf Rp : ℕ} (step : Fin (K * K + 2)) (p : Fin Rp) :
    PoseidonRow K t Rf Rp :=
  .inl (pwPartSq step p)

private def prPartQd {K t Rf Rp : ℕ} (step : Fin (K * K + 2)) (p : Fin Rp) :
    PoseidonRow K t Rf Rp :=
  .inl (pwPartQd step p)

private def prPartSb {K t Rf Rp : ℕ} (step : Fin (K * K + 2)) (p : Fin Rp) :
    PoseidonRow K t Rf Rp :=
  .inl (pwPartSb step p)

private def prSt {K t Rf Rp : ℕ} (step : Fin (K * K + 2)) (ℓ : Fin (2 * Rf + Rp)) (i : Fin t) :
    PoseidonRow K t Rf Rp :=
  .inl (pwSt step ℓ i)

private def prOut {K t Rf Rp : ℕ} : PoseidonRow K t Rf Rp :=
  .inr ()

/-- Number of rank-1 constraints in the Poseidon sponge gadget. -/
@[nolint defsWithUnderscore]
def poseidonConstraints (K t Rf Rp : ℕ) : ℕ :=
  (K * K + 2) * (8 * Rf * t + Rp * (3 + t)) + 1

/-- Definitional expansion of `poseidonConstraints`. -/
theorem poseidonConstraints_def (K t Rf Rp : ℕ) :
    poseidonConstraints K t Rf Rp = (K * K + 2) * (8 * Rf * t + Rp * (3 + t)) + 1 := by rfl

theorem card_poseidonRow (K t Rf Rp : ℕ) :
    Fintype.card (PoseidonRow K t Rf Rp) = poseidonConstraints K t Rf Rp := by
  dsimp [PoseidonRow]
  simp only [Fintype.card_sum, card_poseidonWit, Fintype.card_unique, poseidonConstraints,
    poseidonNumWit]

/-- Canonical round input vector (after AddRoundConstants) at sponge step `step` and round `ℓ`. -/
@[nolint defsWithUnderscore]
def poseidonStepRoundIn {F : Type*} [CommRing F] {K t Rf Rp : ℕ}
    (params : PoseidonParams F t Rf Rp) (msg : Fin (K * K + 2) → F)
    (step : Fin (K * K + 2)) (ℓ : Fin (2 * Rf + Rp)) (j : Fin t) : F :=
  let sAbsorb : Fin t → F :=
    poseidonSpongeState params msg step.1 +
      Pi.single ⟨0, by have := params.ht; omega⟩ (msg step)
  poseidonRoundSeq params sAbsorb ℓ.1 j + params.rc ℓ j

/-- Canonical witness assignment for all wires of `PoseidonWit K t Rf Rp`. -/
@[nolint defsWithUnderscore]
def poseidonWitAssign {F : Type*} [CommRing F] {K t Rf Rp : ℕ}
    (params : PoseidonParams F t Rf Rp) (A : Matrix (Fin K) (Fin K) F) (γ key : F) :
    PoseidonWit K t Rf Rp → F
  | (step, .inl (.inl (k, f, j))) =>
      let u := poseidonStepRoundIn params (hashMsg A γ key) step (fullIdxToRound Rf Rp f) j
      if k.1 = 0 then u ^ 2 else if k.1 = 1 then u ^ 4 else u ^ 5
  | (step, .inl (.inr (k, p))) =>
      let u := poseidonStepRoundIn params (hashMsg A γ key) step (partIdxToRound Rf Rp p)
        ⟨0, by have := params.ht; omega⟩
      if k.1 = 0 then u ^ 2 else if k.1 = 1 then u ^ 4 else u ^ 5
  | (step, .inr (ℓ, j)) =>
      let msg := hashMsg A γ key
      let sAbsorb := poseidonSpongeState params msg step.1 +
        Pi.single ⟨0, by have := params.ht; omega⟩ (msg step)
      poseidonRoundSeq params sAbsorb (ℓ.1 + 1) j

/-- Evaluation of `poseidonWitAssign` on a full-round squaring wire. -/
@[simp] theorem poseidonWitAssign_fullSq {F : Type*} [CommRing F] {K t Rf Rp : ℕ}
    (params : PoseidonParams F t Rf Rp) (A : Matrix (Fin K) (Fin K) F) (γ key : F)
    (step : Fin (K * K + 2)) (f : Fin (2 * Rf)) (j : Fin t) :
    poseidonWitAssign params A γ key (step, .inl (.inl (0, f, j))) =
      (poseidonStepRoundIn params (hashMsg A γ key) step
        (fullIdxToRound Rf Rp f) j) ^ 2 := by
  change (if (0 : ℕ) = 0 then _ else _) = _
  simp

/-- Evaluation of `poseidonWitAssign` on a post-round state wire. -/
@[simp] theorem poseidonWitAssign_st {F : Type*} [CommRing F] {K t Rf Rp : ℕ}
    (params : PoseidonParams F t Rf Rp) (A : Matrix (Fin K) (Fin K) F) (γ key : F)
    (step : Fin (K * K + 2)) (ℓ : Fin (2 * Rf + Rp)) (j : Fin t) :
    poseidonWitAssign params A γ key (step, .inr (ℓ, j)) =
      poseidonRoundSeq params
        (poseidonSpongeState params (hashMsg A γ key) step.1 +
          Pi.single ⟨0, by have := params.ht; omega⟩ (hashMsg A γ key step))
        (ℓ.1 + 1) j := by
  simp [poseidonWitAssign]

/-- Wire-mapping specification embedding the Poseidon sponge gadget into an enclosing R1CS of total
wire length `N`. -/
structure PoseidonWireMap (N K t Rf Rp : ℕ) where
  /-- Constant wire `1` index in the enclosing R1CS witness vector. -/
  cWire : Fin N
  /-- Public coupling strength `γ` wire index. -/
  gammaWire : Fin N
  /-- Public Poseidon commitment digest `H_pub` wire index. -/
  hashWire : Fin N
  /-- Private sponge key wire index. -/
  keyWire : Fin N
  /-- Private interaction matrix `A i j` wire indices. -/
  aWire : Fin K → Fin K → Fin N
  /-- Private Poseidon intermediate state and S-box wire indices. -/
  pWire : PoseidonWit K t Rf Rp → Fin N

attribute [nolint defsWithUnderscore] PoseidonWireMap.cWire PoseidonWireMap.gammaWire
  PoseidonWireMap.hashWire PoseidonWireMap.keyWire PoseidonWireMap.aWire PoseidonWireMap.pWire

private noncomputable def pMsgRow {F : Type*} [CommRing F] {N K t Rf Rp : ℕ}
    (wm : PoseidonWireMap N K t Rf Rp) (step : Fin (K * K + 2)) : Fin N → F :=
  if h : step.1 < K * K then
    have hK : 0 < K := Nat.pos_of_ne_zero (by rintro rfl; simp at h)
    Pi.single (wm.aWire ⟨step.1 / K, Nat.div_lt_of_lt_mul h⟩ ⟨step.1 % K, Nat.mod_lt _ hK⟩) 1
  else if step.1 = K * K then Pi.single wm.gammaWire 1
  else Pi.single wm.keyWire 1

private noncomputable def pRoundInRow {F : Type*} [CommRing F] {N K t Rf Rp : ℕ}
    (params : PoseidonParams F t Rf Rp) (wm : PoseidonWireMap N K t Rf Rp)
    (step : Fin (K * K + 2)) (ℓ : Fin (2 * Rf + Rp)) (j : Fin t) : Fin N → F :=
  let prevSt : Fin N → F :=
    if hℓ : 0 < ℓ.1 then
      Pi.single (wm.pWire (pwSt step ⟨ℓ.1 - 1, by omega⟩ j)) 1
    else
      (if hstep : 0 < step.1 then
        let lastRound : Fin (2 * Rf + Rp) :=
          ⟨2 * Rf + Rp - 1, by have := params.hRf; omega⟩
        Pi.single (wm.pWire (pwSt ⟨step.1 - 1, by omega⟩ lastRound j)) 1
      else 0) +
      (if j.1 = 0 then pMsgRow wm step else 0)
  prevSt + Pi.single wm.cWire (params.rc ℓ j)

private noncomputable def pPostSboxRow {F : Type*} [CommRing F] {N K t Rf Rp : ℕ}
    (params : PoseidonParams F t Rf Rp) (wm : PoseidonWireMap N K t Rf Rp)
    (step : Fin (K * K + 2)) (ℓ : Fin (2 * Rf + Rp)) (j : Fin t) : Fin N → F :=
  if hfull : ℓ.1 < Rf then
    Pi.single (wm.pWire (pwFullSb step ⟨ℓ.1, by omega⟩ j)) 1
  else if htail : Rf + Rp ≤ ℓ.1 then
    Pi.single (wm.pWire (pwFullSb step ⟨ℓ.1 - Rp, by omega⟩ j)) 1
  else if j.1 = 0 then
    Pi.single (wm.pWire (pwPartSb step ⟨ℓ.1 - Rf, by omega⟩)) 1
  else
    pRoundInRow params wm step ℓ j

/-- Left linear-combination row for the Poseidon sponge R1CS gadget. -/
@[nolint defsWithUnderscore]
noncomputable def poseidonRowU {F : Type*} [CommRing F] {N K t Rf Rp : ℕ}
    (params : PoseidonParams F t Rf Rp) (wm : PoseidonWireMap N K t Rf Rp) :
    PoseidonRow K t Rf Rp → Fin N → F
  | .inl (step, .inl (.inl (k, f, j))) =>
      if k.1 = 0 then pRoundInRow params wm step (fullIdxToRound Rf Rp f) j
      else if k.1 = 1 then Pi.single (wm.pWire (pwFullSq step f j)) 1
      else Pi.single (wm.pWire (pwFullQd step f j)) 1
  | .inl (step, .inl (.inr (k, p))) =>
      if k.1 = 0 then
        pRoundInRow params wm step (partIdxToRound Rf Rp p) ⟨0, by have := params.ht; omega⟩
      else if k.1 = 1 then Pi.single (wm.pWire (pwPartSq step p)) 1
      else Pi.single (wm.pWire (pwPartQd step p)) 1
  | .inl (_, .inr (_, _)) => Pi.single wm.cWire 1
  | .inr () => Pi.single wm.cWire 1

/-- Right linear-combination row for the Poseidon sponge R1CS gadget. -/
@[nolint defsWithUnderscore]
noncomputable def poseidonRowV {F : Type*} [CommRing F] {N K t Rf Rp : ℕ}
    (params : PoseidonParams F t Rf Rp) (wm : PoseidonWireMap N K t Rf Rp) :
    PoseidonRow K t Rf Rp → Fin N → F
  | .inl (step, .inl (.inl (k, f, j))) =>
      if k.1 = 0 then pRoundInRow params wm step (fullIdxToRound Rf Rp f) j
      else if k.1 = 1 then Pi.single (wm.pWire (pwFullSq step f j)) 1
      else pRoundInRow params wm step (fullIdxToRound Rf Rp f) j
  | .inl (step, .inl (.inr (k, p))) =>
      if k.1 = 0 then
        pRoundInRow params wm step (partIdxToRound Rf Rp p) ⟨0, by have := params.ht; omega⟩
      else if k.1 = 1 then Pi.single (wm.pWire (pwPartSq step p)) 1
      else pRoundInRow params wm step (partIdxToRound Rf Rp p) ⟨0, by have := params.ht; omega⟩
  | .inl (step, .inr (ℓ, i)) => ∑ j : Fin t, params.mds i j • pPostSboxRow params wm step ℓ j
  | .inr () =>
      let lastRound : Fin (2 * Rf + Rp) := ⟨2 * Rf + Rp - 1, by have := params.hRf; omega⟩
      Pi.single (wm.pWire (pwSt ⟨K * K + 1, by omega⟩ lastRound ⟨0, by have := params.ht; omega⟩)) 1

/-- Output linear-combination row for the Poseidon sponge R1CS gadget. -/
@[nolint defsWithUnderscore]
noncomputable def poseidonRowW {F : Type*} [CommRing F] {N K t Rf Rp : ℕ}
    (wm : PoseidonWireMap N K t Rf Rp) : PoseidonRow K t Rf Rp → Fin N → F
  | .inl w => Pi.single (wm.pWire w) 1
  | .inr () => Pi.single wm.hashWire 1

private lemma dotProduct_single {F : Type*} [CommRing F] {N : ℕ}
    (k : Fin N) (c : F) (z : Fin N → F) :
    Pi.single k c ⬝ᵥ z = c * z k := by
  simp [dotProduct, Pi.single_apply]

private lemma pMsgRow_dot {F : Type*} [CommRing F] {N K t Rf Rp : ℕ}
    (wm : PoseidonWireMap N K t Rf Rp) (z : Fin N → F) (step : Fin (K * K + 2)) :
    pMsgRow wm step ⬝ᵥ z =
      hashMsg (Matrix.of fun i j ↦ z (wm.aWire i j)) (z wm.gammaWire) (z wm.keyWire) step := by
  dsimp [pMsgRow, hashMsg]
  split_ifs with h1 h2 <;> simp

private lemma pRoundInRow_dot {F : Type*} [CommRing F] {N K t Rf Rp : ℕ}
    (params : PoseidonParams F t Rf Rp) (wm : PoseidonWireMap N K t Rf Rp)
    (z : Fin N → F) (hc : z wm.cWire = 1)
    (step : Fin (K * K + 2)) (ℓ : Fin (2 * Rf + Rp)) (j : Fin t) :
    pRoundInRow params wm step ℓ j ⬝ᵥ z =
      (if hℓ : 0 < ℓ.1 then z (wm.pWire (pwSt step ⟨ℓ.1 - 1, by omega⟩ j))
       else
         (if hstep : 0 < step.1 then
           z (wm.pWire (pwSt ⟨step.1 - 1, by omega⟩
             ⟨2 * Rf + Rp - 1, by have := params.hRf; omega⟩ j))
          else 0) +
         (if j.1 = 0 then
           hashMsg (Matrix.of fun i k ↦ z (wm.aWire i k)) (z wm.gammaWire) (z wm.keyWire) step
          else 0)) +
      params.rc ℓ j := by
  dsimp [pRoundInRow]
  rw [add_dotProduct, dotProduct_single, hc, mul_one]
  split_ifs with hℓ hstep hj
  · simp
  · simp [add_dotProduct, pMsgRow_dot]
  · simp
  · simp [pMsgRow_dot]
  · simp

private lemma pPostSboxRow_dot {F : Type*} [CommRing F] {N K t Rf Rp : ℕ}
    (params : PoseidonParams F t Rf Rp) (wm : PoseidonWireMap N K t Rf Rp)
    (z : Fin N → F)
    (step : Fin (K * K + 2)) (ℓ : Fin (2 * Rf + Rp)) (j : Fin t) :
    pPostSboxRow params wm step ℓ j ⬝ᵥ z =
      if hfull : ℓ.1 < Rf then z (wm.pWire (pwFullSb step ⟨ℓ.1, by omega⟩ j))
      else if htail : Rf + Rp ≤ ℓ.1 then z (wm.pWire (pwFullSb step ⟨ℓ.1 - Rp, by omega⟩ j))
      else if j.1 = 0 then z (wm.pWire (pwPartSb step ⟨ℓ.1 - Rf, by omega⟩))
      else pRoundInRow params wm step ℓ j ⬝ᵥ z := by
  dsimp [pPostSboxRow]
  split_ifs <;> simp

private lemma poseidonRow_prFullSq {F : Type*} [CommRing F] {N K t Rf Rp : ℕ}
    (params : PoseidonParams F t Rf Rp) (wm : PoseidonWireMap N K t Rf Rp) (z : Fin N → F)
    (step : Fin (K * K + 2)) (f : Fin (2 * Rf)) (j : Fin t) :
    (poseidonRowU params wm (prFullSq step f j) ⬝ᵥ z) *
        (poseidonRowV params wm (prFullSq step f j) ⬝ᵥ z) =
      poseidonRowW wm (prFullSq step f j) ⬝ᵥ z ↔
    (pRoundInRow params wm step (fullIdxToRound Rf Rp f) j ⬝ᵥ z) *
        (pRoundInRow params wm step (fullIdxToRound Rf Rp f) j ⬝ᵥ z) =
      z (wm.pWire (pwFullSq step f j)) := by
  change ((if (0 : ℕ) = 0 then _ else _) ⬝ᵥ z) * ((if (0 : ℕ) = 0 then _ else _) ⬝ᵥ z) =
      Pi.single (wm.pWire (pwFullSq step f j)) 1 ⬝ᵥ z ↔ _
  simp

private lemma poseidonRow_prFullQd {F : Type*} [CommRing F] {N K t Rf Rp : ℕ}
    (params : PoseidonParams F t Rf Rp) (wm : PoseidonWireMap N K t Rf Rp) (z : Fin N → F)
    (step : Fin (K * K + 2)) (f : Fin (2 * Rf)) (j : Fin t) :
    (poseidonRowU params wm (prFullQd step f j) ⬝ᵥ z) *
        (poseidonRowV params wm (prFullQd step f j) ⬝ᵥ z) =
      poseidonRowW wm (prFullQd step f j) ⬝ᵥ z ↔
    z (wm.pWire (pwFullSq step f j)) * z (wm.pWire (pwFullSq step f j)) =
      z (wm.pWire (pwFullQd step f j)) := by
  change ((if (1 : ℕ) = 0 then _ else if (1 : ℕ) = 1 then _ else _) ⬝ᵥ z) *
      ((if (1 : ℕ) = 0 then _ else if (1 : ℕ) = 1 then _ else _) ⬝ᵥ z) =
      Pi.single (wm.pWire (pwFullQd step f j)) 1 ⬝ᵥ z ↔ _
  simp

private lemma poseidonRow_prFullSb {F : Type*} [CommRing F] {N K t Rf Rp : ℕ}
    (params : PoseidonParams F t Rf Rp) (wm : PoseidonWireMap N K t Rf Rp) (z : Fin N → F)
    (step : Fin (K * K + 2)) (f : Fin (2 * Rf)) (j : Fin t) :
    (poseidonRowU params wm (prFullSb step f j) ⬝ᵥ z) *
        (poseidonRowV params wm (prFullSb step f j) ⬝ᵥ z) =
      poseidonRowW wm (prFullSb step f j) ⬝ᵥ z ↔
    z (wm.pWire (pwFullQd step f j)) *
        (pRoundInRow params wm step (fullIdxToRound Rf Rp f) j ⬝ᵥ z) =
      z (wm.pWire (pwFullSb step f j)) := by
  change ((if (2 : ℕ) = 0 then _ else if (2 : ℕ) = 1 then _ else _) ⬝ᵥ z) *
      ((if (2 : ℕ) = 0 then _ else if (2 : ℕ) = 1 then _ else _) ⬝ᵥ z) =
      Pi.single (wm.pWire (pwFullSb step f j)) 1 ⬝ᵥ z ↔ _
  simp

private lemma poseidonRow_prPartSq {F : Type*} [CommRing F] {N K t Rf Rp : ℕ}
    (params : PoseidonParams F t Rf Rp) (wm : PoseidonWireMap N K t Rf Rp) (z : Fin N → F)
    (step : Fin (K * K + 2)) (p : Fin Rp) :
    (poseidonRowU params wm (prPartSq step p) ⬝ᵥ z) *
        (poseidonRowV params wm (prPartSq step p) ⬝ᵥ z) =
      poseidonRowW wm (prPartSq step p) ⬝ᵥ z ↔
    (pRoundInRow params wm step (partIdxToRound Rf Rp p) ⟨0, by have := params.ht; omega⟩ ⬝ᵥ z) *
        (pRoundInRow params wm step (partIdxToRound Rf Rp p)
          ⟨0, by have := params.ht; omega⟩ ⬝ᵥ z) =
      z (wm.pWire (pwPartSq step p)) := by
  change ((if (0 : ℕ) = 0 then _ else _) ⬝ᵥ z) * ((if (0 : ℕ) = 0 then _ else _) ⬝ᵥ z) =
      Pi.single (wm.pWire (pwPartSq step p)) 1 ⬝ᵥ z ↔ _
  simp

private lemma poseidonRow_prPartQd {F : Type*} [CommRing F] {N K t Rf Rp : ℕ}
    (params : PoseidonParams F t Rf Rp) (wm : PoseidonWireMap N K t Rf Rp) (z : Fin N → F)
    (step : Fin (K * K + 2)) (p : Fin Rp) :
    (poseidonRowU params wm (prPartQd step p) ⬝ᵥ z) *
        (poseidonRowV params wm (prPartQd step p) ⬝ᵥ z) =
      poseidonRowW wm (prPartQd step p) ⬝ᵥ z ↔
    z (wm.pWire (pwPartSq step p)) * z (wm.pWire (pwPartSq step p)) =
      z (wm.pWire (pwPartQd step p)) := by
  change ((if (1 : ℕ) = 0 then _ else if (1 : ℕ) = 1 then _ else _) ⬝ᵥ z) *
      ((if (1 : ℕ) = 0 then _ else if (1 : ℕ) = 1 then _ else _) ⬝ᵥ z) =
      Pi.single (wm.pWire (pwPartQd step p)) 1 ⬝ᵥ z ↔ _
  simp

private lemma poseidonRow_prPartSb {F : Type*} [CommRing F] {N K t Rf Rp : ℕ}
    (params : PoseidonParams F t Rf Rp) (wm : PoseidonWireMap N K t Rf Rp) (z : Fin N → F)
    (step : Fin (K * K + 2)) (p : Fin Rp) :
    (poseidonRowU params wm (prPartSb step p) ⬝ᵥ z) *
        (poseidonRowV params wm (prPartSb step p) ⬝ᵥ z) =
      poseidonRowW wm (prPartSb step p) ⬝ᵥ z ↔
    z (wm.pWire (pwPartQd step p)) *
        (pRoundInRow params wm step (partIdxToRound Rf Rp p)
          ⟨0, by have := params.ht; omega⟩ ⬝ᵥ z) =
      z (wm.pWire (pwPartSb step p)) := by
  change ((if (2 : ℕ) = 0 then _ else if (2 : ℕ) = 1 then _ else _) ⬝ᵥ z) *
      ((if (2 : ℕ) = 0 then _ else if (2 : ℕ) = 1 then _ else _) ⬝ᵥ z) =
      Pi.single (wm.pWire (pwPartSb step p)) 1 ⬝ᵥ z ↔ _
  simp

private lemma poseidonRow_prSt {F : Type*} [CommRing F] {N K t Rf Rp : ℕ}
    (params : PoseidonParams F t Rf Rp) (wm : PoseidonWireMap N K t Rf Rp) (z : Fin N → F)
    (hc : z wm.cWire = 1) (step : Fin (K * K + 2)) (ℓ : Fin (2 * Rf + Rp)) (i : Fin t) :
    (poseidonRowU params wm (prSt step ℓ i) ⬝ᵥ z) *
        (poseidonRowV params wm (prSt step ℓ i) ⬝ᵥ z) =
      poseidonRowW wm (prSt step ℓ i) ⬝ᵥ z ↔
    (∑ j : Fin t, params.mds i j * (pPostSboxRow params wm step ℓ j ⬝ᵥ z)) =
      z (wm.pWire (pwSt step ℓ i)) := by
  change (Pi.single wm.cWire 1 ⬝ᵥ z) *
      ((∑ j : Fin t, params.mds i j • pPostSboxRow params wm step ℓ j) ⬝ᵥ z) =
      Pi.single (wm.pWire (pwSt step ℓ i)) 1 ⬝ᵥ z ↔ _
  simp [hc, sum_dotProduct, smul_dotProduct, smul_eq_mul]

private lemma poseidonRow_prOut {F : Type*} [CommRing F] {N K t Rf Rp : ℕ}
    (params : PoseidonParams F t Rf Rp) (wm : PoseidonWireMap N K t Rf Rp) (z : Fin N → F)
    (hc : z wm.cWire = 1) :
    (poseidonRowU params wm (prOut (K := K) (t := t) (Rf := Rf) (Rp := Rp)) ⬝ᵥ z) *
        (poseidonRowV params wm (prOut (K := K) (t := t) (Rf := Rf) (Rp := Rp)) ⬝ᵥ z) =
      poseidonRowW wm (prOut (K := K) (t := t) (Rf := Rf) (Rp := Rp)) ⬝ᵥ z ↔
    z (wm.pWire (pwSt ⟨K * K + 1, by omega⟩
        ⟨2 * Rf + Rp - 1, by have := params.hRf; omega⟩
        ⟨0, by have := params.ht; omega⟩)) = z wm.hashWire := by
  change (Pi.single wm.cWire 1 ⬝ᵥ z) *
      (Pi.single (wm.pWire (pwSt ⟨K * K + 1, by omega⟩
        ⟨2 * Rf + Rp - 1, by have := params.hRf; omega⟩
        ⟨0, by have := params.ht; omega⟩)) 1 ⬝ᵥ z) =
      Pi.single wm.hashWire 1 ⬝ᵥ z ↔ _
  simp [hc]

private lemma poseidonWitAssign_pwFullSb {F : Type*} [CommRing F] {K t Rf Rp : ℕ}
    (params : PoseidonParams F t Rf Rp) (A : Matrix (Fin K) (Fin K) F) (γ key : F)
    (step : Fin (K * K + 2)) (f : Fin (2 * Rf)) (j : Fin t) :
    poseidonWitAssign params A γ key (pwFullSb step f j) =
      (poseidonStepRoundIn params (hashMsg A γ key) step (fullIdxToRound Rf Rp f) j) ^ 5 := by
  change (if (2 : ℕ) = 0 then _ else if (2 : ℕ) = 1 then _ else _) = _
  simp

private lemma poseidonWitAssign_pwPartSb {F : Type*} [CommRing F] {K t Rf Rp : ℕ}
    (params : PoseidonParams F t Rf Rp) (A : Matrix (Fin K) (Fin K) F) (γ key : F)
    (step : Fin (K * K + 2)) (p : Fin Rp) :
    poseidonWitAssign params A γ key (pwPartSb step p) =
      (poseidonStepRoundIn params (hashMsg A γ key) step (partIdxToRound Rf Rp p)
        ⟨0, by have := params.ht; omega⟩) ^ 5 := by
  change (if (2 : ℕ) = 0 then _ else if (2 : ℕ) = 1 then _ else _) = _
  simp

private lemma poseidonWitAssign_pwSt {F : Type*} [CommRing F] {K t Rf Rp : ℕ}
    (params : PoseidonParams F t Rf Rp) (A : Matrix (Fin K) (Fin K) F) (γ key : F)
    (step : Fin (K * K + 2)) (ℓ : Fin (2 * Rf + Rp)) (j : Fin t) :
    poseidonWitAssign params A γ key (pwSt step ℓ j) =
      poseidonRoundSeq params
        (poseidonSpongeState params (hashMsg A γ key) step.1 +
          Pi.single ⟨0, by have := params.ht; omega⟩ (hashMsg A γ key step))
        (ℓ.1 + 1) j := rfl

/-- **Shared Poseidon R1CS correctness theorem**: for any wire assignment `z : Fin N → F` with
`z wm.cWire = 1`, `z` satisfies every `PoseidonRow` constraint if and only if
`poseidonSpongeHash params A_z γ_z key_z = z wm.hashWire` and every Poseidon witness wire agrees
with `poseidonWitAssign params A_z γ_z key_z`. -/
theorem poseidonRows_satisfies_iff {F : Type*} [CommRing F] {N K t Rf Rp : ℕ}
    (params : PoseidonParams F t Rf Rp) (wm : PoseidonWireMap N K t Rf Rp)
    (z : Fin N → F) (hc : z wm.cWire = 1) :
    (∀ r : PoseidonRow K t Rf Rp,
      (poseidonRowU params wm r ⬝ᵥ z) * (poseidonRowV params wm r ⬝ᵥ z) =
        (poseidonRowW wm r ⬝ᵥ z)) ↔
    poseidonSpongeHash params (Matrix.of fun i j ↦ z (wm.aWire i j))
        (z wm.gammaWire) (z wm.keyWire) = z wm.hashWire ∧
      ∀ idx : PoseidonWit K t Rf Rp,
        z (wm.pWire idx) =
          poseidonWitAssign params (Matrix.of fun i j ↦ z (wm.aWire i j))
            (z wm.gammaWire) (z wm.keyWire) idx := by
  let A_z : Matrix (Fin K) (Fin K) F := Matrix.of fun i j ↦ z (wm.aWire i j)
  let γ_z : F := z wm.gammaWire
  let key_z : F := z wm.keyWire
  let msg := hashMsg A_z γ_z key_z
  have h0 : 0 < t := by have := params.ht; omega
  have hRf_pos : 0 < 2 * Rf + Rp := by have := params.hRf; omega
  constructor
  · intro hsat
    have hst_step : ∀ (n : ℕ) (hn : n < K * K + 2) (m : ℕ) (hm : m < 2 * Rf + Rp) (j : Fin t),
        z (wm.pWire (pwSt ⟨n, hn⟩ ⟨m, hm⟩ j)) =
          poseidonRoundSeq params
            (poseidonSpongeState params msg n + Pi.single ⟨0, h0⟩ (msg ⟨n, hn⟩))
            (m + 1) j := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ihn =>
        intro hn m
        induction m using Nat.strong_induction_on with
        | _ m ihm =>
          intro hm j
          let step : Fin (K * K + 2) := ⟨n, hn⟩
          let ℓ : Fin (2 * Rf + Rp) := ⟨m, hm⟩
          have hst_row := (poseidonRow_prSt params wm z hc step ℓ j).mp (hsat (prSt step ℓ j))
          have hprev : ∀ k : Fin t,
              pRoundInRow params wm step ℓ k ⬝ᵥ z =
                poseidonRoundSeq params
                  (poseidonSpongeState params msg n + Pi.single ⟨0, h0⟩ (msg step)) m k +
                  params.rc ℓ k := by
            intro k
            rw [pRoundInRow_dot params wm z hc step ℓ k]
            by_cases hm0 : 0 < m
            · have hm_lt : m - 1 < m := by omega
              have hm_lt' : m - 1 < 2 * Rf + Rp := by omega
              have ihk := ihm (m - 1) hm_lt hm_lt' k
              have hm_eq : m - 1 + 1 = m := by omega
              simp only [ℓ, hm0, ↓reduceDIte, hm_eq] at ihk ⊢
              rw [ihk]
            · have hm_eq0 : m = 0 := by omega
              simp only [ℓ, hm_eq0, lt_self_iff_false, ↓reduceDIte, poseidonRoundSeq_zero,
                Pi.add_apply, Pi.single_apply]
              by_cases hn0 : 0 < n
              · have hn_lt : n - 1 < n := by omega
                have hn_lt' : n - 1 < K * K + 2 := by omega
                have hl_lt : 2 * Rf + Rp - 1 < 2 * Rf + Rp := by omega
                have ih_prev := ihn (n - 1) hn_lt hn_lt' (2 * Rf + Rp - 1) hl_lt k
                have hl_eq : 2 * Rf + Rp - 1 + 1 = 2 * Rf + Rp := by omega
                have hn_eq : n - 1 + 1 = n := by omega
                rw [hl_eq] at ih_prev
                have hsp : poseidonSpongeState params msg n k =
                    poseidonRoundSeq params (poseidonSpongeState params msg (n - 1) +
                      Pi.single ⟨0, h0⟩ (msg ⟨n - 1, hn_lt'⟩)) (2 * Rf + Rp) k := by
                  conv_lhs => rw [← hn_eq, poseidonSpongeState_succ_of_lt params msg hn_lt']
                  rfl
                simp only [step, hn0, ↓reduceDIte]
                rw [ih_prev, ← hsp]
                by_cases hk0 : k.1 = 0
                · have hk_eq : k = ⟨0, h0⟩ := Fin.ext hk0
                  subst hk_eq; simp [A_z, γ_z, key_z, msg]
                · have hk_ne : k ≠ ⟨0, h0⟩ := fun h ↦ hk0 (congr_arg Fin.val h)
                  simp [hk0, hk_ne]
              · have hn_eq0 : n = 0 := by omega
                simp only [step, hn_eq0, lt_self_iff_false, ↓reduceDIte, poseidonSpongeState_zero,
                  Pi.zero_apply, zero_add]
                by_cases hk0 : k.1 = 0
                · have hk_eq : k = ⟨0, h0⟩ := Fin.ext hk0
                  subst hk_eq; simp [A_z, γ_z, key_z, msg]
                · have hk_ne : k ≠ ⟨0, h0⟩ := fun h ↦ hk0 (congr_arg Fin.val h)
                  simp [hk0, hk_ne]
          have hpost : ∀ k : Fin t,
              pPostSboxRow params wm step ℓ k ⬝ᵥ z =
                if isFullRound Rf Rp ℓ ∨ k.1 = 0 then
                  poseidonSbox (poseidonRoundSeq params
                    (poseidonSpongeState params msg n + Pi.single ⟨0, h0⟩ (msg step)) m k +
                    params.rc ℓ k)
                else
                  poseidonRoundSeq params
                    (poseidonSpongeState params msg n + Pi.single ⟨0, h0⟩ (msg step)) m k +
                    params.rc ℓ k := by
            intro k
            rw [pPostSboxRow_dot]
            by_cases h1 : ℓ.1 < Rf
            · have hf : (⟨ℓ.1, by omega⟩ : Fin (2 * Rf)).1 < Rf := h1
              have hfr : fullIdxToRound Rf Rp ⟨ℓ.1, by omega⟩ = ℓ := by
                apply Fin.ext; dsimp [fullIdxToRound]; simp only [hf]; rfl
              have hsq := (poseidonRow_prFullSq params wm z step ⟨ℓ.1, by omega⟩ k).mp
                (hsat (prFullSq step ⟨ℓ.1, by omega⟩ k))
              have hqd := (poseidonRow_prFullQd params wm z step ⟨ℓ.1, by omega⟩ k).mp
                (hsat (prFullQd step ⟨ℓ.1, by omega⟩ k))
              have hsb := (poseidonRow_prFullSb params wm z step ⟨ℓ.1, by omega⟩ k).mp
                (hsat (prFullSb step ⟨ℓ.1, by omega⟩ k))
              rw [hfr, hprev k] at hsq hsb
              have hfull : isFullRound Rf Rp ℓ := Or.inl h1
              simp only [h1, ↓reduceDIte, hfull, true_or, ↓reduceIte, poseidonSbox]
              rw [← hsb, ← hqd, ← hsq]; ring
            · by_cases h2 : Rf + Rp ≤ ℓ.1
              · have hf : ¬ (⟨ℓ.1 - Rp, by omega⟩ : Fin (2 * Rf)).1 < Rf := by
                  dsimp; omega
                have hfr : fullIdxToRound Rf Rp ⟨ℓ.1 - Rp, by omega⟩ = ℓ := by
                  apply Fin.ext; dsimp [fullIdxToRound]
                  simp only [hf]; dsimp; omega
                have hsq := (poseidonRow_prFullSq params wm z step ⟨ℓ.1 - Rp, by omega⟩ k).mp
                  (hsat (prFullSq step ⟨ℓ.1 - Rp, by omega⟩ k))
                have hqd := (poseidonRow_prFullQd params wm z step ⟨ℓ.1 - Rp, by omega⟩ k).mp
                  (hsat (prFullQd step ⟨ℓ.1 - Rp, by omega⟩ k))
                have hsb := (poseidonRow_prFullSb params wm z step ⟨ℓ.1 - Rp, by omega⟩ k).mp
                  (hsat (prFullSb step ⟨ℓ.1 - Rp, by omega⟩ k))
                rw [hfr, hprev k] at hsq hsb
                have hfull : isFullRound Rf Rp ℓ := Or.inr h2
                simp only [h1, ↓reduceDIte, h2, hfull, true_or, ↓reduceIte, poseidonSbox]
                rw [← hsb, ← hqd, ← hsq]; ring
              · have hnotfull : ¬ isFullRound Rf Rp ℓ := by
                  intro h; rcases h with h | h <;> contradiction
                by_cases hk0 : k.1 = 0
                · have hk_eq : k = ⟨0, h0⟩ := Fin.ext hk0
                  have hpr : partIdxToRound Rf Rp ⟨ℓ.1 - Rf, by omega⟩ = ℓ := by
                    ext; dsimp [partIdxToRound]; omega
                  have hsq := (poseidonRow_prPartSq params wm z step ⟨ℓ.1 - Rf, by omega⟩).mp
                    (hsat (prPartSq step ⟨ℓ.1 - Rf, by omega⟩))
                  have hqd := (poseidonRow_prPartQd params wm z step ⟨ℓ.1 - Rf, by omega⟩).mp
                    (hsat (prPartQd step ⟨ℓ.1 - Rf, by omega⟩))
                  have hsb := (poseidonRow_prPartSb params wm z step ⟨ℓ.1 - Rf, by omega⟩).mp
                    (hsat (prPartSb step ⟨ℓ.1 - Rf, by omega⟩))
                  rw [hpr, hprev ⟨0, h0⟩] at hsq hsb
                  simp only [h1, ↓reduceDIte, h2, hnotfull, false_or, ↓reduceIte, poseidonSbox,
                    hk_eq]
                  rw [← hsb, ← hqd, ← hsq]; ring
                · simp only [h1, ↓reduceDIte, h2, hk0, hnotfull, or_self, ↓reduceIte, hprev k]
          rw [← hst_row, poseidonRoundSeq_succ_of_lt params _ hm]
          simp_rw [hpost]
          rfl
    have hsp_last : poseidonSpongeState params msg (K * K + 2) ⟨0, h0⟩ =
        z (wm.pWire (pwSt ⟨K * K + 1, by omega⟩ ⟨2 * Rf + Rp - 1, by omega⟩ ⟨0, h0⟩)) := by
      have hst_last := hst_step (K * K + 1) (by omega) (2 * Rf + Rp - 1) (by omega) ⟨0, h0⟩
      have hl_eq : 2 * Rf + Rp - 1 + 1 = 2 * Rf + Rp := by omega
      rw [hl_eq] at hst_last
      rw [hst_last, poseidonSpongeState_succ_of_lt params msg (n := K * K + 1) (by omega)]
      rfl
    have hout := (poseidonRow_prOut params wm z hc).mp (hsat prOut)
    refine ⟨?_, ?_⟩
    · rw [poseidonSpongeHash_def, show (⟨0, by omega⟩ : Fin t) = ⟨0, h0⟩ from rfl, hsp_last]
      exact hout
    · have hRoundIn_eq : ∀ (step : Fin (K * K + 2)) (ℓ : Fin (2 * Rf + Rp)) (j : Fin t),
          pRoundInRow params wm step ℓ j ⬝ᵥ z = poseidonStepRoundIn params msg step ℓ j := by
        intro step ℓ j
        rw [pRoundInRow_dot params wm z hc step ℓ j]
        dsimp [poseidonStepRoundIn]
        by_cases hℓ : 0 < ℓ.1
        · have hm_eq : ℓ.1 - 1 + 1 = ℓ.1 := by omega
          have hst_prev := hst_step step.1 step.2 (ℓ.1 - 1) (by omega) j
          rw [hm_eq] at hst_prev
          simp only [hℓ, ↓reduceDIte]
          rw [hst_prev]
        · have hℓ0 : ℓ.1 = 0 := by omega
          simp only [hℓ0, lt_self_iff_false, ↓reduceDIte, poseidonRoundSeq_zero,
            Pi.add_apply, Pi.single_apply]
          by_cases hstep : 0 < step.1
          · have hst_prev := hst_step (step.1 - 1) (by omega) (2 * Rf + Rp - 1) (by omega) j
            have hl_eq : 2 * Rf + Rp - 1 + 1 = 2 * Rf + Rp := by omega
            have hn_eq : step.1 - 1 + 1 = step.1 := by omega
            rw [hl_eq] at hst_prev
            have hsp : poseidonSpongeState params msg step.1 j =
                poseidonRoundSeq params (poseidonSpongeState params msg (step.1 - 1) +
                  Pi.single ⟨0, h0⟩ (msg ⟨step.1 - 1, by omega⟩)) (2 * Rf + Rp) j := by
              conv_lhs =>
                rw [← hn_eq,
                  poseidonSpongeState_succ_of_lt params msg (n := step.1 - 1) (by omega)]
              rfl
            simp only [hstep, ↓reduceDIte]
            rw [hst_prev, ← hsp]
            by_cases hj0 : j.1 = 0
            · have hj_eq : j = ⟨0, h0⟩ := Fin.ext hj0
              subst hj_eq; simp [A_z, γ_z, key_z, msg]
            · have hj_ne : j ≠ ⟨0, h0⟩ := fun h ↦ hj0 (congr_arg Fin.val h)
              simp [hj0, hj_ne]
          · have hstep0 : step.1 = 0 := by omega
            simp only [hstep0, lt_self_iff_false, ↓reduceDIte, poseidonSpongeState_zero,
              Pi.zero_apply, zero_add]
            by_cases hj0 : j.1 = 0
            · have hj_eq : j = ⟨0, h0⟩ := Fin.ext hj0
              subst hj_eq; simp [A_z, γ_z, key_z, msg]
            · have hj_ne : j ≠ ⟨0, h0⟩ := fun h ↦ hj0 (congr_arg Fin.val h)
              simp [hj0, hj_ne]
      intro idx
      rcases idx with ⟨step, (⟨k, f, j⟩ | ⟨k, p⟩) | ⟨ℓ, j⟩⟩
      · have hsq := (poseidonRow_prFullSq params wm z step f j).mp (hsat (prFullSq step f j))
        have hqd := (poseidonRow_prFullQd params wm z step f j).mp (hsat (prFullQd step f j))
        have hsb := (poseidonRow_prFullSb params wm z step f j).mp (hsat (prFullSb step f j))
        rw [hRoundIn_eq] at hsq hsb
        fin_cases k
        · change z (wm.pWire (pwFullSq step f j)) = _
          dsimp [poseidonWitAssign]; rw [← hsq]; ring
        · change z (wm.pWire (pwFullQd step f j)) = _
          dsimp [poseidonWitAssign]; rw [← hqd, ← hsq]; ring
        · change z (wm.pWire (pwFullSb step f j)) = _
          dsimp [poseidonWitAssign]; rw [← hsb, ← hqd, ← hsq]; ring
      · have hsq := (poseidonRow_prPartSq params wm z step p).mp (hsat (prPartSq step p))
        have hqd := (poseidonRow_prPartQd params wm z step p).mp (hsat (prPartQd step p))
        have hsb := (poseidonRow_prPartSb params wm z step p).mp (hsat (prPartSb step p))
        rw [hRoundIn_eq] at hsq hsb
        fin_cases k
        · change z (wm.pWire (pwPartSq step p)) = _
          dsimp [poseidonWitAssign]; rw [← hsq]; ring
        · change z (wm.pWire (pwPartQd step p)) = _
          dsimp [poseidonWitAssign]; rw [← hqd, ← hsq]; ring
        · change z (wm.pWire (pwPartSb step p)) = _
          dsimp [poseidonWitAssign]; rw [← hsb, ← hqd, ← hsq]; ring
      · exact hst_step step.1 step.2 ℓ.1 ℓ.2 j
  · rintro ⟨hhash, hassign⟩
    have hRoundIn_eq : ∀ (step : Fin (K * K + 2)) (ℓ : Fin (2 * Rf + Rp)) (j : Fin t),
        pRoundInRow params wm step ℓ j ⬝ᵥ z = poseidonStepRoundIn params msg step ℓ j := by
      intro step ℓ j
      rw [pRoundInRow_dot params wm z hc step ℓ j]
      dsimp [poseidonStepRoundIn]
      by_cases hℓ : 0 < ℓ.1
      · have hm_eq : ℓ.1 - 1 + 1 = ℓ.1 := by omega
        simp only [hℓ, ↓reduceDIte]
        rw [hassign (pwSt step ⟨ℓ.1 - 1, by omega⟩ j), poseidonWitAssign_pwSt]
        rw [hm_eq]
      · have hℓ0 : ℓ.1 = 0 := by omega
        simp only [hℓ0, lt_self_iff_false, ↓reduceDIte, poseidonRoundSeq_zero,
          Pi.add_apply, Pi.single_apply]
        by_cases hstep : 0 < step.1
        · have hl_eq : 2 * Rf + Rp - 1 + 1 = 2 * Rf + Rp := by omega
          have hn_eq : step.1 - 1 + 1 = step.1 := by omega
          have hst_prev :=
            (hassign (pwSt ⟨step.1 - 1, by omega⟩ ⟨2 * Rf + Rp - 1, by omega⟩ j)).trans
              (poseidonWitAssign_pwSt params _ _ _ _ _ _)
          dsimp only [] at hst_prev
          rw [hl_eq] at hst_prev
          have hsp : poseidonSpongeState params msg step.1 j =
              poseidonRoundSeq params (poseidonSpongeState params msg (step.1 - 1) +
                Pi.single ⟨0, h0⟩ (msg ⟨step.1 - 1, by omega⟩)) (2 * Rf + Rp) j := by
            conv_lhs =>
              rw [← hn_eq, poseidonSpongeState_succ_of_lt params msg (n := step.1 - 1) (by omega)]
            rfl
          simp only [hstep, ↓reduceDIte]
          rw [hst_prev, ← hsp]
          by_cases hj0 : j.1 = 0
          · have hj_eq : j = ⟨0, h0⟩ := Fin.ext hj0
            subst hj_eq; simp [A_z, γ_z, key_z, msg]
          · have hj_ne : j ≠ ⟨0, h0⟩ := fun h ↦ hj0 (congr_arg Fin.val h)
            simp [hj0, hj_ne]
        · have hstep0 : step.1 = 0 := by omega
          simp only [hstep0, lt_self_iff_false, ↓reduceDIte, poseidonSpongeState_zero,
            Pi.zero_apply, zero_add]
          by_cases hj0 : j.1 = 0
          · have hj_eq : j = ⟨0, h0⟩ := Fin.ext hj0
            subst hj_eq; simp [A_z, γ_z, key_z, msg]
          · have hj_ne : j ≠ ⟨0, h0⟩ := fun h ↦ hj0 (congr_arg Fin.val h)
            simp [hj0, hj_ne]
    intro r
    rcases r with ⟨step, (⟨k, f, j⟩ | ⟨k, p⟩) | ⟨ℓ, i⟩⟩ | ⟨⟩
    · fin_cases k
      · change (poseidonRowU params wm (prFullSq step f j) ⬝ᵥ z) *
            (poseidonRowV params wm (prFullSq step f j) ⬝ᵥ z) =
          poseidonRowW wm (prFullSq step f j) ⬝ᵥ z
        rw [poseidonRow_prFullSq, hRoundIn_eq, hassign (pwFullSq step f j)]
        dsimp [poseidonWitAssign, pwFullSq]; ring
      · change (poseidonRowU params wm (prFullQd step f j) ⬝ᵥ z) *
            (poseidonRowV params wm (prFullQd step f j) ⬝ᵥ z) =
          poseidonRowW wm (prFullQd step f j) ⬝ᵥ z
        rw [poseidonRow_prFullQd, hassign (pwFullSq step f j), hassign (pwFullQd step f j)]
        dsimp [poseidonWitAssign, pwFullSq, pwFullQd]; ring
      · change (poseidonRowU params wm (prFullSb step f j) ⬝ᵥ z) *
            (poseidonRowV params wm (prFullSb step f j) ⬝ᵥ z) =
          poseidonRowW wm (prFullSb step f j) ⬝ᵥ z
        rw [poseidonRow_prFullSb, hRoundIn_eq, hassign (pwFullQd step f j),
          hassign (pwFullSb step f j)]
        dsimp [poseidonWitAssign, pwFullQd, pwFullSb]; ring
    · fin_cases k
      · change (poseidonRowU params wm (prPartSq step p) ⬝ᵥ z) *
            (poseidonRowV params wm (prPartSq step p) ⬝ᵥ z) =
          poseidonRowW wm (prPartSq step p) ⬝ᵥ z
        rw [poseidonRow_prPartSq, hRoundIn_eq, hassign (pwPartSq step p)]
        dsimp [poseidonWitAssign, pwPartSq]; ring
      · change (poseidonRowU params wm (prPartQd step p) ⬝ᵥ z) *
            (poseidonRowV params wm (prPartQd step p) ⬝ᵥ z) =
          poseidonRowW wm (prPartQd step p) ⬝ᵥ z
        rw [poseidonRow_prPartQd, hassign (pwPartSq step p), hassign (pwPartQd step p)]
        dsimp [poseidonWitAssign, pwPartSq, pwPartQd]; ring
      · change (poseidonRowU params wm (prPartSb step p) ⬝ᵥ z) *
            (poseidonRowV params wm (prPartSb step p) ⬝ᵥ z) =
          poseidonRowW wm (prPartSb step p) ⬝ᵥ z
        rw [poseidonRow_prPartSb, hRoundIn_eq, hassign (pwPartQd step p),
          hassign (pwPartSb step p)]
        dsimp [poseidonWitAssign, pwPartQd, pwPartSb]; ring
    · change (poseidonRowU params wm (prSt step ℓ i) ⬝ᵥ z) *
          (poseidonRowV params wm (prSt step ℓ i) ⬝ᵥ z) =
        poseidonRowW wm (prSt step ℓ i) ⬝ᵥ z
      rw [poseidonRow_prSt params wm z hc step ℓ i, hassign (pwSt step ℓ i),
        poseidonWitAssign_pwSt]
      rw [poseidonRoundSeq_succ_of_lt params _ ℓ.2]
      simp_rw [pPostSboxRow_dot]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      by_cases h1 : ℓ.1 < Rf
      · have hfull : isFullRound Rf Rp ℓ := Or.inl h1
        have hf : (⟨ℓ.1, by omega⟩ : Fin (2 * Rf)).1 < Rf := h1
        have hfr : fullIdxToRound Rf Rp ⟨ℓ.1, by omega⟩ = ℓ := by
          apply Fin.ext; dsimp [fullIdxToRound]; simp only [hf]; rfl
        simp only [h1, ↓reduceDIte, hfull, true_or, ↓reduceIte, poseidonSbox]
        rw [hassign (pwFullSb step ⟨ℓ.1, by omega⟩ j), poseidonWitAssign_pwFullSb, hfr]
        rfl
      · by_cases h2 : Rf + Rp ≤ ℓ.1
        · have hfull : isFullRound Rf Rp ℓ := Or.inr h2
          have hnf : ¬ (⟨ℓ.1 - Rp, by omega⟩ : Fin (2 * Rf)).1 < Rf := by dsimp; omega
          have hfr : fullIdxToRound Rf Rp ⟨ℓ.1 - Rp, by omega⟩ = ℓ := by
            apply Fin.ext; dsimp [fullIdxToRound]; simp only [hnf]; dsimp; omega
          simp only [h1, ↓reduceDIte, h2, hfull, true_or, ↓reduceIte, poseidonSbox]
          rw [hassign (pwFullSb step ⟨ℓ.1 - Rp, by omega⟩ j), poseidonWitAssign_pwFullSb, hfr]
          rfl
        · have hnotfull : ¬ isFullRound Rf Rp ℓ := by
            intro h; rcases h with h | h <;> contradiction
          by_cases hj0 : j.1 = 0
          · have hj_eq : j = ⟨0, h0⟩ := Fin.ext hj0
            have hpr : partIdxToRound Rf Rp ⟨ℓ.1 - Rf, by omega⟩ = ℓ := by
              ext; dsimp [partIdxToRound]; omega
            simp only [h1, ↓reduceDIte, h2, hnotfull, false_or, ↓reduceIte, poseidonSbox,
              hj_eq]
            rw [hassign (pwPartSb step ⟨ℓ.1 - Rf, by omega⟩), poseidonWitAssign_pwPartSb, hpr]
            rfl
          · simp only [h1, ↓reduceDIte, h2, hj0, hnotfull, or_self, ↓reduceIte, hRoundIn_eq]
            rfl
    · change (poseidonRowU params wm (prOut (K := K) (t := t) (Rf := Rf) (Rp := Rp)) ⬝ᵥ z) *
          (poseidonRowV params wm (prOut (K := K) (t := t) (Rf := Rf) (Rp := Rp)) ⬝ᵥ z) =
        poseidonRowW wm (prOut (K := K) (t := t) (Rf := Rf) (Rp := Rp)) ⬝ᵥ z
      rw [poseidonRow_prOut params wm z hc,
        hassign (pwSt ⟨K * K + 1, by omega⟩ ⟨2 * Rf + Rp - 1, by omega⟩ ⟨0, h0⟩),
        poseidonWitAssign_pwSt]
      dsimp only []
      have hl_eq : 2 * Rf + Rp - 1 + 1 = 2 * Rf + Rp := by omega
      rw [hl_eq]
      have hsp : poseidonSpongeState params msg (K * K + 2) ⟨0, h0⟩ =
          poseidonRoundSeq params
            (poseidonSpongeState params msg (K * K + 1) +
              Pi.single ⟨0, h0⟩ (msg ⟨K * K + 1, by omega⟩)) (2 * Rf + Rp) ⟨0, h0⟩ := by
        rw [poseidonSpongeState_succ_of_lt params msg (n := K * K + 1) (by omega)]
        rfl
      rw [← hsp]
      exact hhash

end Papers.arxiv_2608_09087

end
