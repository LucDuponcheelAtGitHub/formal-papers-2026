module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keita Ishizuka, "The Closure of LCD-to-GI
   Reductions via Generalized Inner Products", arXiv:2605.23120 (v2),
   https://arxiv.org/abs/2605.23120v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.GraphIsomorphismPillar
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Papers.arxiv_2605_23120.Characterization

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Algorithmic and Quasipolynomial-Time Complexity

Formalizes Proposition `\label{prop:complexity}` of Keita Ishizuka, *"The Closure of LCD-to-GI
Reductions via Generalized Inner Products"* (`arXiv:2605.23120v2`). Stage 1 operation bounds,
completeness, and the unweighted `SimpleGraph` gadget equivalence are proved under standard Lean
axioms; `giReduction_quasipoly_time_via_babai` additionally uses the allowlisted
`PaperLib.Computability.babai_graphIso_quasiPolyTime` megatheorem.

## Main declarations

* `OpResult`, `gaussJordanOp`, `GIStage1Result`, `giReductionStage1`,
  `giReductionStage1_ops_le`, `giReductionStage1_eq_giReductionAlg`: `O(n^3)` Stage 1 reduction.
* `GadgetVertex`, `weightedMatrixToSimpleGraph`, `toFinSimpleGraph`, `isGraphIso_iff_gadget_iso`,
  `toFinSimpleGraph_mem_graphIsoLanguage_iff`: `O(n^2 log q)` unweighted `SimpleGraph` gadget.
* `giReduction_quasipoly_time_via_babai`, `giReduction_stage1_witness_zmod3`: Babai
  quasipolynomial bound and `[4, 2]₃` non-vacuity witness.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2605_23120

open Matrix Module Submodule TauCeti
open scoped Matrix

section FieldOperationComplexity

/-- Computational result paired with an exact count of arithmetic field operations. -/
structure OpResult (α : Type*) where
  /-- Computed return value. -/
  val : α
  /-- Number of field arithmetic operations performed. -/
  ops : ℕ

/-- Counted `m × p` by `p × r` matrix multiplication over a field (`2 * m * p * r` field ops). -/
def mulMatOp {m p r : ℕ} {F : Type*} [Field F]
    (A : Matrix (Fin m) (Fin p) F) (B : Matrix (Fin p) (Fin r) F) :
    OpResult (Matrix (Fin m) (Fin r) F) :=
  ⟨A * B, 2 * m * p * r⟩

/-- Counted row-vector by `k × n` matrix product (`2 * k * n` field ops). -/
def vecMulOp {k n : ℕ} {F : Type*} [Field F]
    (c : Fin k → F) (G : Matrix (Fin k) (Fin n) F) : OpResult (Fin n → F) :=
  ⟨c ᵥ* G, 2 * k * n⟩

/-- Counted dot product of length-`n` vectors (`2 * n` field ops). -/
def dotProductOp {n : ℕ} {F : Type*} [Field F] (u v : Fin n → F) : OpResult F :=
  ⟨u ⬝ᵥ v, 2 * n⟩

/-- Counted construction of the permutation-invariant matrix `I + b • J` (`n ^ 2` field ops). -/
def affineAllOnesOp (n : ℕ) {F : Type*} [Field F] (b : F) :
    OpResult (Matrix (Fin n) (Fin n) F) :=
  ⟨Matrix.of fun i j ↦ (if i = j then (1 : F) else 0) + b, n * n⟩

private lemma affineAllOnesOp_val {n : ℕ} {F : Type*} [Field F] (b : F) :
    (affineAllOnesOp n b).val = affineAllOnes 1 b := by
  ext i j; simp [affineAllOnesOp, affineAllOnes_apply]

/-- Internal state of computable Gauss-Jordan elimination on a `k × k` matrix. -/
structure GJState (k : ℕ) (F : Type*) where
  /-- Accumulated invertible left-multiplier matrix. -/
  E : Matrix (Fin k) (Fin k) F
  /-- Current working matrix `E * A`. -/
  W : Matrix (Fin k) (Fin k) F
  /-- Number of pivot rows processed so far. -/
  r : ℕ
  /-- Cumulative field operation count. -/
  ops : ℕ

private def swapRows {k : ℕ} {F : Type*} (M : Matrix (Fin k) (Fin k) F) (r i : Fin k) :
    Matrix (Fin k) (Fin k) F :=
  Matrix.of fun a b ↦ M (Equiv.swap r i a) b

private lemma swapRows_eq_mul {k : ℕ} {F : Type*} [Field F]
    (M : Matrix (Fin k) (Fin k) F) (r i : Fin k) :
    swapRows M r i = (Equiv.swap r i).permMatrix F * M := by
  ext a b; simp only [swapRows, Matrix.of_apply, Matrix.mul_apply, Equiv.Perm.permMatrix]
  rw [Finset.sum_eq_single (Equiv.swap r i a)] <;> [simp; (intro l _ hl; simp [Ne.symm hl]); simp]

private lemma isUnit_swapPermMatrix {k : ℕ} {F : Type*} [Field F] (r i : Fin k) :
    IsUnit ((Equiv.swap r i).permMatrix F) :=
  have hsq : (Equiv.swap r i).permMatrix F * (Equiv.swap r i).permMatrix F = 1 := by
    rw [← permMatrix_mul, Equiv.swap_mul_self, permMatrix_one]
  ⟨⟨_, _, hsq, hsq⟩, rfl⟩

private def scaleRow {k : ℕ} {F : Type*} [Mul F]
    (M : Matrix (Fin k) (Fin k) F) (r : Fin k) (α : F) : Matrix (Fin k) (Fin k) F :=
  Matrix.of fun a b ↦ if a = r then α * M a b else M a b

private def scaleElemMat {k : ℕ} {F : Type*} [Field F] (r : Fin k) (α : F) :
    Matrix (Fin k) (Fin k) F :=
  Matrix.diagonal fun a ↦ if a = r then α else 1

private lemma scaleRow_eq_mul {k : ℕ} {F : Type*} [Field F]
    (M : Matrix (Fin k) (Fin k) F) (r : Fin k) (α : F) :
    scaleRow M r α = scaleElemMat r α * M := by
  ext a b; by_cases ha : a = r <;> simp [scaleRow, scaleElemMat, Matrix.diagonal_mul, ha]

private lemma isUnit_scaleElemMat {k : ℕ} {F : Type*} [Field F]
    {r : Fin k} {α : F} (hα : α ≠ 0) : IsUnit (scaleElemMat r α) := by
  refine ⟨⟨scaleElemMat r α, scaleElemMat r α⁻¹, ?_, ?_⟩, rfl⟩ <;>
  · ext a b; simp only [scaleElemMat, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
      Matrix.one_apply]
    by_cases hab : a = b
    · subst hab; by_cases har : a = r <;> simp [har, mul_inv_cancel₀ hα, inv_mul_cancel₀ hα]
    · simp [hab]

private def elimCol {k : ℕ} {F : Type*} [Field F]
    (M : Matrix (Fin k) (Fin k) F) (r : Fin k) (col : Fin k → F) : Matrix (Fin k) (Fin k) F :=
  Matrix.of fun a b ↦ if a = r then M a b else M a b - col a * M r b

private def elimMat {k : ℕ} {F : Type*} [Field F] (r : Fin k) (col : Fin k → F) :
    Matrix (Fin k) (Fin k) F :=
  Matrix.of fun a b ↦ if a ≠ r ∧ b = r then col a else 0

private lemma elimCol_eq_mul {k : ℕ} {F : Type*} [Field F]
    (M : Matrix (Fin k) (Fin k) F) (r : Fin k) (col : Fin k → F) :
    elimCol M r col = (1 - elimMat r col) * M := by
  rw [Matrix.sub_mul, Matrix.one_mul]; ext a b
  simp only [elimCol, Matrix.of_apply, Matrix.sub_apply, Matrix.mul_apply, elimMat]
  by_cases ha : a = r <;> simp [ha]

private lemma isUnit_one_sub_elimMat {k : ℕ} {F : Type*} [Field F] (r : Fin k) (col : Fin k → F) :
    IsUnit (1 - elimMat r col) := by
  have hsq : elimMat r col * elimMat r col = 0 := by
    ext a b; simp only [Matrix.mul_apply, elimMat, Matrix.of_apply, Matrix.zero_apply]
    exact Finset.sum_eq_zero fun l _ ↦ by by_cases hl : l = r <;> simp [hl]
  refine ⟨⟨1 - elimMat r col, 1 + elimMat r col, ?_, ?_⟩, rfl⟩ <;>
    simp [mul_add, add_mul, sub_mul, mul_sub, hsq]

private def findPivot {k : ℕ} {F : Type*} [Field F] [DecidableEq F]
    (W : Matrix (Fin k) (Fin k) F) (r : ℕ) (c : Fin k) : Option (Fin k) :=
  (List.finRange k).find? fun i ↦ decide (r ≤ i.1 ∧ W i c ≠ 0)

private lemma findPivot_some {k : ℕ} {F : Type*} [Field F] [DecidableEq F]
    {W : Matrix (Fin k) (Fin k) F} {r : ℕ} {c i : Fin k} (h : findPivot W r c = some i) :
    r ≤ i.1 ∧ W i c ≠ 0 := by
  rw [findPivot] at h
  exact of_decide_eq_true (List.find?_some (p := fun j : Fin k ↦ decide (r ≤ j.1 ∧ W j c ≠ 0)) h)

private lemma findPivot_none {k : ℕ} {F : Type*} [Field F] [DecidableEq F]
    {W : Matrix (Fin k) (Fin k) F} {r : ℕ} {c : Fin k} (h : findPivot W r c = none) :
    ∀ s : Fin k, r ≤ s.1 → W s c = 0 := fun s hs ↦ by
  by_contra hne
  exact absurd (decide_eq_true ⟨hs, hne⟩) (List.find?_eq_none.mp h s (List.mem_finRange s))

private def gjStep {k : ℕ} {F : Type*} [Field F] [DecidableEq F]
    (c : Fin k) (st : GJState k F) : GJState k F :=
  if hr : st.r < k then
    match findPivot st.W st.r c with
    | none => st
    | some i =>
      let rFin : Fin k := ⟨st.r, hr⟩
      let E₁ := swapRows st.E rFin i; let W₁ := swapRows st.W rFin i
      let E₂ := scaleRow E₁ rFin (W₁ rFin c)⁻¹; let W₂ := scaleRow W₁ rFin (W₁ rFin c)⁻¹
      let col : Fin k → F := fun a ↦ W₂ a c
      { E := elimCol E₂ rFin col, W := elimCol W₂ rFin col, r := st.r + 1,
        ops := st.ops + (1 + 2 * k + 4 * k * (k - 1)) }
  else st

private def gaussJordanGo {k : ℕ} {F : Type*} [Field F] [DecidableEq F]
    (A : Matrix (Fin k) (Fin k) F) : (c : ℕ) → c ≤ k → GJState k F
  | 0, _ => { E := 1, W := A, r := 0, ops := 0 }
  | c + 1, hc => gjStep ⟨c, hc⟩ (gaussJordanGo A c (Nat.le_of_lt hc))

/-- Explicit computable Gauss-Jordan elimination on a `k × k` matrix `A`, returning the invertible
left-multiplier `E`, reduced form `W = E * A`, rank `r`, and field operation count `ops`. -/
def gaussJordanOp {k : ℕ} {F : Type*} [Field F] [DecidableEq F]
    (A : Matrix (Fin k) (Fin k) F) : GJState k F :=
  gaussJordanGo A k le_rfl

private def GJInv {k : ℕ} {F : Type*} [Field F]
    (A : Matrix (Fin k) (Fin k) F) (c : ℕ) (st : GJState k F) : Prop :=
  st.r ≤ c ∧ st.r ≤ k ∧ IsUnit st.E ∧ st.W = st.E * A ∧ st.ops ≤ 4 * c * k ^ 2 ∧
  (∃ piv : Fin st.r → Fin k, StrictMono piv ∧ (∀ t : Fin st.r, (piv t).1 < c) ∧
    (∀ (t : Fin st.r) (ht : t.1 < k), st.W ⟨t.1, ht⟩ (piv t) = 1 ∧
      ∀ s : Fin k, s.1 ≠ t.1 → st.W s (piv t) = 0)) ∧
  (∀ s : Fin k, st.r ≤ s.1 → ∀ j : Fin k, j.1 < c → st.W s j = 0)

private lemma gjInv_zero {k : ℕ} {F : Type*} [Field F] (A : Matrix (Fin k) (Fin k) F) :
    GJInv A 0 { E := 1, W := A, r := 0, ops := 0 } :=
  ⟨le_rfl, Nat.zero_le k, isUnit_one, (Matrix.one_mul A).symm, by simp,
    ⟨Fin.elim0, fun a ↦ Fin.elim0 a, fun t ↦ Fin.elim0 t, fun t ↦ Fin.elim0 t⟩,
    fun _ _ _ hj ↦ by omega⟩

private lemma gjInv_step {k : ℕ} {F : Type*} [Field F] [DecidableEq F]
    {A : Matrix (Fin k) (Fin k) F} {c : ℕ} (hc : c < k) {st : GJState k F}
    (hinv : GJInv A c st) : GJInv A (c + 1) (gjStep ⟨c, hc⟩ st) := by
  rcases hinv with ⟨hr_le, _, hunitE, hW_eq, hops, ⟨piv, hmono, hpiv_lt, hpiv_col⟩, hzero⟩
  have hr : st.r < k := lt_of_le_of_lt hr_le hc
  simp only [gjStep, hr, ↓reduceDIte]
  rcases hfp : findPivot st.W st.r ⟨c, hc⟩ with _ | i
  · refine ⟨Nat.le_succ_of_le hr_le, hr.le, hunitE, hW_eq, hops.trans (by nlinarith),
      ⟨piv, hmono, fun t ↦ Nat.lt_succ_of_lt (hpiv_lt t), hpiv_col⟩, fun s hs j hj ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjc | hjc
    · exact hzero s hs j hjc
    · rw [show j = ⟨c, hc⟩ from Fin.ext hjc]; exact findPivot_none hfp s hs
  · obtain ⟨hi_ge, hi_ne⟩ := findPivot_some hfp
    dsimp only; set rFin : Fin k := ⟨st.r, hr⟩
    set E₁ := swapRows st.E rFin i; set W₁ := swapRows st.W rFin i
    set invP := (W₁ rFin ⟨c, hc⟩)⁻¹
    set E₂ := scaleRow E₁ rFin invP; set W₂ := scaleRow W₁ rFin invP
    set col : Fin k → F := fun a ↦ W₂ a ⟨c, hc⟩
    set E₃ := elimCol E₂ rFin col; set W₃ := elimCol W₂ rFin col
    have hW₁_piv : W₁ rFin ⟨c, hc⟩ ≠ 0 := by simpa [W₁, swapRows] using hi_ne
    have hunitE₃ : IsUnit E₃ := by
      dsimp only [E₃, E₂, E₁]; rw [elimCol_eq_mul, scaleRow_eq_mul, swapRows_eq_mul]
      exact (isUnit_one_sub_elimMat rFin col).mul ((isUnit_scaleElemMat (inv_ne_zero hW₁_piv)).mul
        ((isUnit_swapPermMatrix rFin i).mul hunitE))
    have hW₃_eq : W₃ = E₃ * A := by
      simp only [E₃, W₃, E₂, W₂, E₁, W₁, elimCol_eq_mul, scaleRow_eq_mul, swapRows_eq_mul, hW_eq,
        Matrix.mul_assoc]
    have hops₃ : st.ops + (1 + 2 * k + 4 * k * (k - 1)) ≤ 4 * (c + 1) * k ^ 2 := by
      have hk1 : 1 ≤ k := Nat.succ_le_of_lt (Nat.zero_lt_of_lt hc)
      exact (Nat.add_le_add hops (by zify [hk1]; nlinarith :
        1 + 2 * k + 4 * k * (k - 1) ≤ 4 * k ^ 2)).trans_eq (by ring)
    have hW₂_col : ∀ (t : Fin st.r) (ht : t.1 < k), W₂ ⟨t.1, ht⟩ (piv t) = 1 ∧
        ∀ s : Fin k, s.1 ≠ t.1 → W₂ s (piv t) = 0 := fun t ht ↦ by
      have htr : (⟨t.1, ht⟩ : Fin k) ≠ rFin := Fin.ne_of_val_ne (by dsimp [rFin]; omega)
      have hti : (⟨t.1, ht⟩ : Fin k) ≠ i := Fin.ne_of_val_ne (by dsimp; omega)
      refine ⟨by simpa [W₂, scaleRow, W₁, swapRows, htr, Equiv.swap_apply_of_ne_of_ne htr hti]
          using (hpiv_col t ht).1, fun s hs ↦ ?_⟩
      have hsw_ne : (Equiv.swap rFin i s).1 ≠ t.1 := by
        by_cases hsr : s = rFin; · subst hsr; rw [Equiv.swap_apply_left]; omega
        · by_cases hsi : s = i; · subst hsi; rw [Equiv.swap_apply_right]; dsimp [rFin]; omega
          · rwa [Equiv.swap_apply_of_ne_of_ne hsr hsi]
      by_cases hsr : s = rFin
      · subst hsr; simpa [W₂, scaleRow, W₁, swapRows] using Or.inr ((hpiv_col t ht).2 _ hsw_ne)
      · simpa [W₂, scaleRow, W₁, swapRows, hsr] using (hpiv_col t ht).2 _ hsw_ne
    have hW₂_zero : ∀ s : Fin k, st.r ≤ s.1 → ∀ j : Fin k, j.1 < c → W₂ s j = 0 :=
      fun s hs j hj ↦ by
        have hge : ∀ u : Fin k, st.r ≤ u.1 → st.r ≤ (Equiv.swap rFin i u).1 := fun u hu ↦ by
          by_cases hur : u = rFin; · subst hur; simpa [Equiv.swap_apply_left] using hi_ge
          · by_cases hui : u = i; · subst hui; simp [rFin, Equiv.swap_apply_right]
            · simpa [Equiv.swap_apply_of_ne_of_ne hur hui] using hu
        by_cases hsr : s = rFin
        · subst hsr; simpa [W₂, scaleRow, W₁, swapRows] using
            Or.inr (hzero _ (hge rFin (by simp [rFin])) j hj)
        · simpa [W₂, scaleRow, W₁, swapRows, hsr] using hzero _ (hge s hs) j hj
    have hW₂_piv : W₂ rFin ⟨c, hc⟩ = 1 := by simp [W₂, scaleRow, invP, inv_mul_cancel₀ hW₁_piv]
    have hW₃_new : W₃ rFin ⟨c, hc⟩ = 1 ∧ ∀ s : Fin k, s.1 ≠ st.r → W₃ s ⟨c, hc⟩ = 0 :=
      ⟨by simp [W₃, elimCol, hW₂_piv], fun s hs ↦ by
        simp [W₃, elimCol, show s ≠ rFin from fun h ↦ hs (by subst h; rfl), col, hW₂_piv]⟩
    let piv' : Fin (st.r + 1) → Fin k := fun t ↦ if ht : t.1 < st.r then piv ⟨t.1, ht⟩ else ⟨c, hc⟩
    have hpiv'_mono : StrictMono piv' := fun a b hab ↦ by
      by_cases ha : a.1 < st.r <;> by_cases hb : b.1 < st.r <;> simp only [piv', ha, ↓reduceDIte,
        hb]
      · exact hmono (Fin.mk_lt_mk.mpr (Fin.mk_lt_mk.mp hab))
      · exact hpiv_lt ⟨a.1, ha⟩
      all_goals omega
    have hpiv'_lt : ∀ t : Fin (st.r + 1), (piv' t).1 < c + 1 := fun t ↦ by
      by_cases ht : t.1 < st.r <;> simp only [piv', ht, ↓reduceDIte]
      · exact Nat.lt_succ_of_lt (hpiv_lt ⟨t.1, ht⟩)
      · omega
    have hpiv'_col : ∀ (t : Fin (st.r + 1)) (htk : t.1 < k), W₃ ⟨t.1, htk⟩ (piv' t) = 1 ∧
        ∀ s : Fin k, s.1 ≠ t.1 → W₃ s (piv' t) = 0 := fun t htk ↦ by
      by_cases ht : t.1 < st.r <;> simp only [piv', ht, ↓reduceDIte]
      · have hr0 := (hW₂_col ⟨t.1, ht⟩ htk).2 rFin (by simp [rFin]; omega)
        have hne : (⟨t.1, htk⟩ : Fin k) ≠ rFin := Fin.ne_of_val_ne (by dsimp [rFin]; omega)
        refine ⟨by simp [W₃, elimCol, hne, hr0, (hW₂_col ⟨t.1, ht⟩ htk).1], fun s hs ↦ ?_⟩
        by_cases hsr : s = rFin <;> simp [W₃, elimCol, hsr, hr0, (hW₂_col ⟨t.1, ht⟩ htk).2 s hs]
      · exact ⟨by convert hW₃_new.1 using 2; simp [rFin, show t.1 = st.r by omega],
          fun s hs ↦ hW₃_new.2 s (by omega)⟩
    refine ⟨Nat.add_le_add_right hr_le 1, hr, hunitE₃, hW₃_eq, hops₃,
      ⟨piv', hpiv'_mono, hpiv'_lt, hpiv'_col⟩, fun s hs j hj ↦ ?_⟩
    dsimp only at hs; have hsr : s ≠ rFin := fun h ↦ by subst h; simp [rFin] at hs
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjc | hjc
    · simp [W₃, elimCol, hsr, hW₂_zero s (by omega) j hjc, hW₂_zero rFin (by simp [rFin]) j hjc]
    · rw [show j = ⟨c, hc⟩ from Fin.ext hjc]; exact hW₃_new.2 s (by omega)

private lemma gaussJordanGo_inv {k : ℕ} {F : Type*} [Field F] [DecidableEq F]
    (A : Matrix (Fin k) (Fin k) F) : ∀ c (hc : c ≤ k), GJInv A c (gaussJordanGo A c hc)
  | 0, _ => gjInv_zero A
  | c + 1, hc => gjInv_step hc (gaussJordanGo_inv A c (Nat.le_of_lt hc))

private lemma rank_mul_left_eq_of_isUnit {k : ℕ} {F : Type*} [Field F]
    {E A : Matrix (Fin k) (Fin k) F} (hE : IsUnit E) : (E * A).rank = A.rank := by
  have hmap : LinearMap.range (E * A).mulVecLin =
      Submodule.map E.mulVecLin (LinearMap.range A.mulVecLin) := by
    ext y; simp only [LinearMap.mem_range, Submodule.mem_map, Matrix.mulVecLin_apply]
    exact ⟨fun ⟨v, hv⟩ ↦ ⟨A *ᵥ v, ⟨v, rfl⟩, hv ▸ Matrix.mulVec_mulVec v E A⟩,
      fun ⟨_, ⟨v, rfl⟩, hy⟩ ↦ ⟨v, hy ▸ (Matrix.mulVec_mulVec v E A).symm⟩⟩
  change Module.finrank F ↥(LinearMap.range (E * A).mulVecLin) =
    Module.finrank F ↥(LinearMap.range A.mulVecLin)
  rw [hmap]; exact (Submodule.equivMapOfInjective E.mulVecLin
    (Matrix.mulVec_injective_iff_isUnit.mpr hE) _).finrank_eq.symm

private lemma strictMono_fin_val_eq {r k : ℕ} (hrk : r = k) {f : Fin r → Fin k}
    (hf : StrictMono f) : ∀ t : Fin r, (f t).1 = t.1 := by
  have hge : ∀ i (hi : i < r), i ≤ (f ⟨i, hi⟩).1 := fun i ↦ by
    induction i with
    | zero => intro _; exact Nat.zero_le _
    | succ i ih =>
      intro hi; have := ih (Nat.lt_of_succ_lt hi)
      have hlt : (f ⟨i, Nat.lt_of_succ_lt hi⟩).1 < (f ⟨i + 1, hi⟩).1 :=
        hf (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))
      omega
  have hle : ∀ d i, i + d = r - 1 → ∀ hi : i < r, (f ⟨i, hi⟩).1 ≤ i := fun d ↦ by
    induction d with
    | zero => intro i _ hi; have hlt : (f ⟨i, hi⟩).1 < r := hrk ▸ (f ⟨i, hi⟩).2; omega
    | succ d ih =>
      intro i _ hi; have hi1 : i + 1 < r := by omega
      have := ih (i + 1) (by omega) hi1
      have hlt : (f ⟨i, hi⟩).1 < (f ⟨i + 1, hi1⟩).1 := hf (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))
      omega
  exact fun t ↦ le_antisymm (hle (r - 1 - t.1) t.1 (by omega) t.2) (hge t.1 t.2)

/-- Specification of `gaussJordanOp`: for any `A : Matrix (Fin k) (Fin k) F`,
`gaussJordanOp A` uses at most `4 * k ^ 3` field operations, computes `r = A.rank`, produces
`E = A⁻¹` when `r = k`, and produces a nonzero left-kernel vector `E.row ⟨r, hr⟩` when `r < k`. -/
theorem gaussJordanOp_spec {k : ℕ} {F : Type*} [Field F] [DecidableEq F]
    (A : Matrix (Fin k) (Fin k) F) :
    let res := gaussJordanOp A
    res.ops ≤ 4 * k ^ 3 ∧ res.r = A.rank ∧ IsUnit res.E ∧ res.W = res.E * A ∧
      (res.r = k → IsUnit A ∧ res.E = A⁻¹) ∧
      (∀ hr : res.r < k, res.E.row ⟨res.r, hr⟩ ≠ 0 ∧ res.E.row ⟨res.r, hr⟩ ᵥ* A = 0) := by
  intro res; have hinv : GJInv A k res := gaussJordanGo_inv A k le_rfl
  rcases hinv with ⟨_, hr_le, hunitE, hW_eq, hops, ⟨piv, hmono, _, hpiv_col⟩, hzero⟩
  have hrank : res.r = A.rank := by
    let finK (t : Fin res.r) : Fin k := ⟨t.1, Nat.lt_of_lt_of_le t.2 hr_le⟩
    have hfinK : Function.Injective finK := fun _ _ h ↦ Fin.ext (congrArg (fun x : Fin k ↦ x.1) h)
    let b : Fin res.r → Fin k → F := fun t ↦ Pi.single (finK t) (1 : F)
    have hrange : LinearMap.range res.W.mulVecLin = Submodule.span F (Set.range b) := by
      refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
      · rintro _ ⟨v, rfl⟩
        have hy : res.W *ᵥ v = ∑ t : Fin res.r, (res.W *ᵥ v) (finK t) • b t := by
          ext s; simp only [b, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
            mul_ite, mul_one, mul_zero]
          by_cases hs : s.1 < res.r
          · rw [Finset.sum_eq_single ⟨s.1, hs⟩] <;>
              [simp [finK]; (intro t _ ht; simp [show s ≠ finK t from fun h ↦ ht (hfinK h.symm)]);
                simp]
          · rw [Finset.sum_eq_zero fun t _ ↦ by simp [show s ≠ finK t from fun h ↦ hs (h ▸ t.2)]]
            simp only [Matrix.mulVec, dotProduct]
            exact Finset.sum_eq_zero fun j _ ↦ by rw [hzero s (by omega) j j.2, zero_mul]
        change res.W *ᵥ v ∈ Submodule.span F (Set.range b); rw [hy]
        exact Submodule.sum_mem _ fun t _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
      · rintro _ ⟨t, rfl⟩; refine ⟨Pi.single (piv t) (1 : F), ?_⟩
        ext s; simp only [Matrix.mulVecLin_apply, Matrix.mulVec_single_one, b, Pi.single_apply]
        by_cases hs : s.1 = t.1
        · have hseq : s = finK t := Fin.ext hs; subst hseq
          simp only [↓reduceIte]; exact (hpiv_col t (finK t).2).1
        · simp only [show s ≠ finK t from fun h ↦ hs (congrArg Fin.val h), ↓reduceIte]
          exact (hpiv_col t (finK t).2).2 s hs
    have hli : LinearIndependent F b := by
      rw [Fintype.linearIndependent_iff]; intro c hc t₀
      have hev := congrFun hc (finK t₀)
      simp only [b, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite,
        mul_one, mul_zero, Pi.zero_apply] at hev
      rw [Finset.sum_eq_single t₀] at hev <;> [simpa using hev;
        (intro t _ ht; simp [(hfinK.ne ht).symm]); simp]
    have hW_rank : res.W.rank = res.r := by
      change Module.finrank F ↥(LinearMap.range res.W.mulVecLin) = res.r
      rw [hrange, finrank_span_eq_card hli, Fintype.card_fin]
    rw [← hW_rank, hW_eq, rank_mul_left_eq_of_isUnit hunitE]
  refine ⟨hops.trans_eq (by ring), hrank, hunitE, hW_eq, ?_, ?_⟩
  · intro hrk; have hid := strictMono_fin_val_eq hrk hmono
    have hEA : res.E * A = 1 := hW_eq.symm.trans (by
      ext i j; by_cases hij : i = j
      · subst hij; simpa [Fin.ext (hid ⟨i.1, by omega⟩)] using (hpiv_col ⟨i.1, by omega⟩ i.2).1
      · simpa [Matrix.one_apply, hij, Fin.ext (hid ⟨j.1, by omega⟩)] using
          (hpiv_col ⟨j.1, by omega⟩ j.2).2 i (fun h ↦ hij (Fin.ext h)))
    exact ⟨⟨⟨A, res.E, mul_eq_one_comm.mp hEA, hEA⟩, rfl⟩, (Matrix.inv_eq_left_inv hEA).symm⟩
  · intro hr; let i₀ : Fin k := ⟨res.r, hr⟩
    refine ⟨fun h0 ↦ ?_, funext fun j ↦ by
      change (res.E * A) i₀ j = 0; rw [← hW_eq]; exact hzero i₀ le_rfl j j.2⟩
    have hsingle : (Pi.single i₀ (1 : F)) ᵥ* res.E = 0 := by
      ext j; simp only [Matrix.vecMul, dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; exact congrFun h0 j
    simpa using congrFun ((Matrix.vecMul_injective_iff_isUnit.mpr hunitE)
      (hsingle.trans (Matrix.zero_vecMul res.E).symm)) i₀

/-- Outcome of Stage 1 of the PEP-to-GI reduction. -/
inductive GIStage1Outcome (F : Type*) (n : ℕ) where
  /-- Early termination without any GI query. -/
  | done (res : GIReductionResult)
  /-- Single GI query on two `n × n` weighted adjacency matrices. -/
  | query (A₁ A₂ : Matrix (Fin n) (Fin n) F)

/-- Result of Stage 1 of `giReductionAlg`, pairing its outcome with the exact field op count. -/
structure GIStage1Result (F : Type*) (n : ℕ) where
  /-- Either an early decision or the single GI query pair `(Pi₁, Pi₂)`. -/
  outcome : GIStage1Outcome F n
  /-- Total field arithmetic operations executed in Stage 1. -/
  ops : ℕ

private def defaultScale (n : ℕ) (F : Type*) [Field F] [DecidableEq F] : F :=
  if 1 + (n : F) ≠ 0 then 1 else -1

/-- Explicit computable Stage 1 of `giReductionAlg` on `k × n` generator matrices `G₁, G₂`. -/
def giReductionStage1 {k n : ℕ} {F : Type*} [Field F] [DecidableEq F]
    (G₁ G₂ : Matrix (Fin k) (Fin n) F) : GIStage1Result F n :=
  let Gr₁ := mulMatOp G₁ G₁ᵀ; let Gr₂ := mulMatOp G₂ G₂ᵀ
  let gj₁ := gaussJordanOp Gr₁.val; let gj₂ := gaussJordanOp Gr₂.val
  let ops0 := Gr₁.ops + Gr₂.ops + gj₁.ops + gj₂.ops
  let h₁ := k - gj₁.r; let h₂ := k - gj₂.r
  if h₁ ≠ h₂ then ⟨.done .notEquiv, ops0⟩
  else if 2 ≤ h₁ then ⟨.done .notGIReducible, ops0⟩
  else if h₁ = 0 then
    let P₁ := mulMatOp G₁ᵀ gj₁.E; let Pi₁ := mulMatOp P₁.val G₁
    let P₂ := mulMatOp G₂ᵀ gj₂.E; let Pi₂ := mulMatOp P₂.val G₂
    ⟨.query Pi₁.val Pi₂.val, ops0 + P₁.ops + Pi₁.ops + P₂.ops + Pi₂.ops⟩
  else if hlt₁ : gj₁.r < k then
    if hlt₂ : gj₂.r < k then
      let x₁ := vecMulOp (gj₁.E.row ⟨gj₁.r, hlt₁⟩) G₁
      let x₂ := vecMulOp (gj₂.E.row ⟨gj₂.r, hlt₂⟩) G₂
      let d₁ := dotProductOp x₁.val (1 : Fin n → F)
      let d₂ := dotProductOp x₂.val (1 : Fin n → F)
      let ops1 := ops0 + x₁.ops + x₂.ops + d₁.ops + d₂.ops
      let s₁ : Bool := decide (d₁.val ≠ 0); let s₂ : Bool := decide (d₂.val ≠ 0)
      if s₁ ≠ s₂ then ⟨.done .notEquiv, ops1⟩
      else if !s₁ then ⟨.done .notGIReducible, ops1⟩
      else
        let M := affineAllOnesOp n (defaultScale n F)
        let GM₁ := mulMatOp G₁ M.val; let GrM₁ := mulMatOp GM₁.val G₁ᵀ
        let GM₂ := mulMatOp G₂ M.val; let GrM₂ := mulMatOp GM₂.val G₂ᵀ
        let gjM₁ := gaussJordanOp GrM₁.val; let gjM₂ := gaussJordanOp GrM₂.val
        let MG₁t := mulMatOp M.val G₁ᵀ; let Q₁ := mulMatOp MG₁t.val gjM₁.E
        let Pi₁ := mulMatOp Q₁.val G₁
        let MG₂t := mulMatOp M.val G₂ᵀ; let Q₂ := mulMatOp MG₂t.val gjM₂.E
        let Pi₂ := mulMatOp Q₂.val G₂
        ⟨.query Pi₁.val Pi₂.val, ops1 + (n + 2) + M.ops + GM₁.ops + GrM₁.ops + GM₂.ops +
          GrM₂.ops + gjM₁.ops + gjM₂.ops + MG₁t.ops + Q₁.ops + Pi₁.ops + MG₂t.ops + Q₂.ops +
          Pi₂.ops⟩
    else ⟨.done .notGIReducible, ops0⟩
  else ⟨.done .notGIReducible, ops0⟩

private lemma nat_stage1_ops_arith (k n g₁ g₂ m₁ m₂ : ℕ) (hkn : k ≤ n) (hn1 : 1 ≤ n)
    (hg₁ : g₁ ≤ 4 * k ^ 3) (hg₂ : g₂ ≤ 4 * k ^ 3)
    (hm₁ : m₁ ≤ 4 * k ^ 3) (hm₂ : m₂ ≤ 4 * k ^ 3) :
    2 * k * n * k + 2 * k * n * k + g₁ + g₂ + 2 * k * n + 2 * k * n + 2 * n + 2 * n +
      (n + 2) + n * n + 2 * k * n * n + 2 * k * n * k + 2 * k * n * n + 2 * k * n * k +
      m₁ + m₂ + 2 * n * n * k + 2 * n * k * k + 2 * n * k * n + 2 * n * n * k +
      2 * n * k * k + 2 * n * k * n ≤ 52 * n ^ 3 := by
  have hk2 : k * k ≤ n * n := Nat.mul_le_mul hkn hkn
  have hk3 : k ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left hkn 3
  have h1 : k * k * n ≤ n ^ 3 := (Nat.mul_le_mul_right n hk2).trans_eq (by ring)
  have h2 : k * n * n ≤ n ^ 3 :=
    (Nat.mul_le_mul_right n (Nat.mul_le_mul_right n hkn)).trans_eq (by ring)
  have h3 : n * k * k ≤ n ^ 3 := by
    rw [mul_assoc]; exact (Nat.mul_le_mul_left n hk2).trans_eq (by ring)
  have h4 : k * n ≤ n ^ 3 :=
    ((Nat.mul_le_mul_right n hkn).trans (Nat.le_mul_of_pos_right _ hn1)).trans_eq (by ring)
  have h5 : n ≤ n ^ 3 := (Nat.le_mul_of_pos_right n (Nat.mul_pos hn1 hn1)).trans_eq (by ring)
  have h6 : n * n ≤ n ^ 3 := (Nat.le_mul_of_pos_right _ hn1).trans_eq (by ring)
  have h7 : 1 ≤ n ^ 3 := one_le_pow₀ hn1
  nlinarith

/-- Stage 1 uses at most `52 * n ^ 3` field operations whenever `k ≤ n`. -/
theorem giReductionStage1_ops_le {k n : ℕ} {F : Type*} [Field F] [DecidableEq F]
    (hkn : k ≤ n) (G₁ G₂ : Matrix (Fin k) (Fin n) F) :
    (giReductionStage1 G₁ G₂).ops ≤ 52 * n ^ 3 := by
  dsimp only [giReductionStage1]
  have hgj₁ := (gaussJordanOp_spec (mulMatOp G₁ G₁ᵀ).val).1
  have hgj₂ := (gaussJordanOp_spec (mulMatOp G₂ G₂ᵀ).val).1
  simp only [mulMatOp] at hgj₁ hgj₂
  have hk3 : k ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left hkn 3
  have hk2n : 2 * k * n * k ≤ 2 * n ^ 3 := by
    have := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right n (Nat.pow_le_pow_left hkn 2)); linarith
  have hops0 : (mulMatOp G₁ G₁ᵀ).ops + (mulMatOp G₂ G₂ᵀ).ops +
      (gaussJordanOp (mulMatOp G₁ G₁ᵀ).val).ops +
      (gaussJordanOp (mulMatOp G₂ G₂ᵀ).val).ops ≤ 12 * n ^ 3 := by simp only [mulMatOp]; linarith
  have hops1 : ∀ hlt : (gaussJordanOp (mulMatOp G₁ G₁ᵀ).val).r < k,
      2 * k * n * k + 2 * k * n * k + (gaussJordanOp (G₁ * G₁ᵀ)).ops +
        (gaussJordanOp (G₂ * G₂ᵀ)).ops + 2 * k * n + 2 * k * n + 2 * n + 2 * n ≤ 52 * n ^ 3 :=
    fun hlt ↦ (Nat.le_add_right _ _).trans (by
      simpa only [add_assoc] using nat_stage1_ops_arith k n _ _ 0 0 hkn
        (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt) hkn)
        hgj₁ hgj₂ (Nat.zero_le _) (Nat.zero_le _))
  split_ifs with hne hge2 h0 hlt₁ hlt₂ hs hns₁
  · exact hops0.trans (by omega)
  · exact hops0.trans (by omega)
  · have h2nk : 2 * n * k * n ≤ 2 * n ^ 3 := by
      have := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right n (Nat.mul_le_mul_right n hkn)); linarith
    have hnk2 : 2 * n * k * k ≤ 2 * n ^ 3 := by
      have := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left n (Nat.mul_le_mul hkn hkn)); linarith
    simp only [mulMatOp] at hops0 ⊢; linarith
  · simp only [mulMatOp, vecMulOp, dotProductOp]; exact hops1 hlt₁
  · simp only [mulMatOp, vecMulOp, dotProductOp]; exact hops1 hlt₁
  · have hn1 : 1 ≤ n := Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt₁) hkn
    have hm₁ := (gaussJordanOp_spec (mulMatOp (mulMatOp G₁
      (affineAllOnesOp n (defaultScale n F)).val).val G₁ᵀ).val).1
    have hm₂ := (gaussJordanOp_spec (mulMatOp (mulMatOp G₂
      (affineAllOnesOp n (defaultScale n F)).val).val G₂ᵀ).val).1
    simp only [mulMatOp, vecMulOp, dotProductOp, affineAllOnesOp] at hm₁ hm₂ ⊢
    exact nat_stage1_ops_arith k n _ _ _ _ hkn hn1 hgj₁ hgj₂ hm₁ hm₂
  all_goals exact hops0.trans (by omega)

private lemma finrank_hull_eq_sub_rank' {k n : ℕ} {F : Type*} [Field F]
    {C : LinearCode F (Fin n)} {G : Matrix (Fin k) (Fin n) F}
    (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row) :
    Module.finrank F ↥(C ⊓ C.euclideanDual) = k - (G * Gᵀ).rank := by
  rw [← mHull_one C, finrank_mHull_eq_sub_rank hG hli 1, Matrix.mul_one]

private lemma isGIReducible_iff_of_permEquiv {n : ℕ} {F : Type*} [Field F]
    {C₁ C₂ : LinearCode F (Fin n)} (h : IsPermutationEquivalent C₁ C₂) :
    IsGIReducible C₁ ↔ IsGIReducible C₂ := by
  have hfwd : ∀ {A B : LinearCode F (Fin n)},
      IsPermutationEquivalent A B → IsGIReducible A → IsGIReducible B := fun hAB hA ↦ by
    rw [isPermutationEquivalent_iff_exists_permCode] at hAB; obtain ⟨π, rfl⟩ := hAB
    rw [isGIReducible_iff_exists_isMLCD] at hA ⊢
    obtain ⟨a, b, hunit, hLCD⟩ := hA; exact ⟨a, b, hunit, hLCD.permCode π⟩
  exact ⟨hfwd h, hfwd h.symm⟩

private lemma two_ne_zero_of_hull_dot_one {n : ℕ} {F : Type*} [Field F]
    {C : LinearCode F (Fin n)} {x : Fin n → F}
    (hxH : x ∈ C ⊓ C.euclideanDual) (hx1 : x ⬝ᵥ (1 : Fin n → F) ≠ 0) : (2 : F) ≠ 0 := by
  intro h2
  have hsq : ∀ s : Finset (Fin n), (∑ i ∈ s, x i) ^ 2 = ∑ i ∈ s, x i * x i := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq, h2, zero_mul, zero_mul, add_zero, ih,
        sq]
  exact hx1 (sq_eq_zero_iff.mp (by
    simpa [dotProduct] using
      (hsq Finset.univ).trans (Submodule.mem_euclideanDual.mp hxH.2 x hxH.1)))

private lemma two_le_of_hull_dim_one {n : ℕ} {F : Type*} [Field F]
    {C : LinearCode F (Fin n)} (hdim : Module.finrank F ↥(C ⊓ C.euclideanDual) = 1) : 2 ≤ n := by
  by_contra hn
  have hbot : C ⊓ C.euclideanDual = ⊥ := by
    rw [eq_bot_iff]; intro x hx; rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
    · ext i; exact Fin.elim0 i
    · ext i; fin_cases i; simpa [dotProduct, Fin.sum_univ_one] using
        Submodule.mem_euclideanDual.mp hx.2 x hx.1
  rw [hbot, finrank_bot] at hdim; exact zero_ne_one hdim

private lemma hull_span_of_leftKer {k n : ℕ} {F : Type*} [Field F]
    {C : LinearCode F (Fin n)} {G : Matrix (Fin k) (Fin n) F}
    (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row)
    (hh1 : k - (G * Gᵀ).rank = 1) {c : Fin k → F} (hc0 : c ≠ 0) (hc_ker : c ᵥ* (G * Gᵀ) = 0) :
    C.euclideanHull = Submodule.span F {c ᵥ* G} ∧
      ((c ᵥ* G) ⬝ᵥ (1 : Fin n → F) ≠ 0 ↔ IsGIReducible C) := by
  have hhull : Module.finrank F C.euclideanHull = 1 := by
    rw [Submodule.euclideanHull_def]; exact (finrank_hull_eq_sub_rank' hG hli).trans hh1
  have hx_mem : c ᵥ* G ∈ C.euclideanHull := by
    have h := ((hG.kerMulTransposeEquivEuclideanHull hli) ⟨c, LinearMap.mem_ker.mpr hc_ker⟩).2
    rwa [hG.coe_kerMulTransposeEquivEuclideanHull_apply hli ⟨c, LinearMap.mem_ker.mpr hc_ker⟩] at h
  have hx0 : c ᵥ* G ≠ 0 := fun hx ↦
    hc0 ((Matrix.vecMul_injective_iff.mpr hli) (hx.trans (Matrix.zero_vecMul G).symm))
  have hspan : C.euclideanHull = Submodule.span F {c ᵥ* G} :=
    (Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx_mem))
      (by rw [finrank_span_singleton hx0, hhull])).symm
  have hxH : c ᵥ* G ∈ C ⊓ C.euclideanDual := by rwa [← Submodule.euclideanHull_def]
  have hdim : Module.finrank F ↥(C ⊓ C.euclideanDual) = 1 := by rwa [← Submodule.euclideanHull_def]
  refine ⟨hspan, ?_⟩
  rw [isGIReducible_iff_forall_ne_zero]; refine ⟨fun hdot ↦ Or.inr ⟨hdim, fun y hyH hy0 ↦ ?_⟩, ?_⟩
  · rw [← Submodule.euclideanHull_def, hspan, Submodule.mem_span_singleton] at hyH
    obtain ⟨r, rfl⟩ := hyH; rw [smul_dotProduct, smul_eq_mul]
    exact mul_ne_zero (fun h ↦ hy0 (by simp [h])) hdot
  · rintro (hLCD | ⟨-, hfor⟩)
    · rw [Submodule.isLCD_iff_inf_eq_bot.mp hLCD,
      finrank_bot] at hdim; exact absurd hdim (by decide)
    · exact hfor (c ᵥ* G) hxH hx0

private lemma defaultScale_spec {n : ℕ} {F : Type*} [Field F] [DecidableEq F]
    (h2ne : (2 : F) ≠ 0) : let b := defaultScale n F; b ≠ 0 ∧ 1 + (n : F) * b ≠ 0 := by
  dsimp only [defaultScale]; split_ifs with h1
  · exact ⟨one_ne_zero, by simpa only [mul_one] using h1⟩
  · push Not at h1; refine ⟨neg_ne_zero.mpr one_ne_zero, ?_⟩
    have hn_eq : (n : F) = -1 := by linear_combination h1
    rw [hn_eq, neg_mul_neg, one_mul, one_add_one_eq_two]; exact h2ne

private lemma stage1_proj_eq_codeProj {k n : ℕ} {F : Type*} [Field F] [DecidableEq F]
    {C : LinearCode F (Fin n)} {G : Matrix (Fin k) (Fin n) F}
    (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row)
    (b : F) (hLCD : IsMLCD (affineAllOnes 1 b) C) :
    (affineAllOnesOp n b).val * Gᵀ *
        (gaussJordanOp (G * (affineAllOnesOp n b).val * Gᵀ)).E * G =
      codeProj C (affineAllOnes 1 b) := by
  let M : Matrix (Fin n) (Fin n) F := affineAllOnes 1 b
  have hM : (affineAllOnesOp n b).val = M := by
    ext i j; simp [affineAllOnesOp, M, affineAllOnes_apply]
  have hrank_eq : (G * M * Gᵀ).rank = k := by
    simpa using rank_mul_left_eq_of_isUnit (A := (1 : Matrix (Fin k) (Fin k) F))
      ((isMLCD_iff_isUnit_gram hG hli M).mp hLCD)
  have hE : (gaussJordanOp (G * M * Gᵀ)).E = (G * M * Gᵀ)⁻¹ :=
    ((gaussJordanOp_spec (G * M * Gᵀ)).2.2.2.2.1 ((gaussJordanOp_spec (G * M * Gᵀ)).2.1.trans
      hrank_eq)).2
  rw [codeProj_eq_genProj hG hli (transpose_affineAllOnes 1 b) hLCD, genProj_def, hM]
  change M * Gᵀ * (gaussJordanOp (G * M * Gᵀ)).E * G = M * Gᵀ * (G * M * Gᵀ)⁻¹ * G; rw [hE]

private lemma rank_gram_le {k n : ℕ} {F : Type*} [Field F] (G : Matrix (Fin k) (Fin n) F) :
    (G * Gᵀ).rank ≤ k :=
  (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun F)

private lemma not_isGIReducible_of_hull_ge_two {n : ℕ} {F : Type*} [Field F]
    {C : LinearCode F (Fin n)} {h : ℕ} (hdim : Module.finrank F ↥(C ⊓ C.euclideanDual) = h)
    (hge2 : 2 ≤ h) : ¬ IsGIReducible C := by
  rw [isGIReducible_iff]; rintro (hLCD | ⟨hh, -⟩)
  · rw [Submodule.isLCD_iff_inf_eq_bot.mp hLCD, finrank_bot] at hdim; omega
  · omega

private lemma stage1_proj_one_eq_codeProj {k n : ℕ} {F : Type*} [Field F] [DecidableEq F]
    {C : LinearCode F (Fin n)} {G : Matrix (Fin k) (Fin n) F}
    (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row) (hLCD : C.IsLCD)
    (hE : (gaussJordanOp (G * Gᵀ)).E = (G * Gᵀ)⁻¹) :
    Gᵀ * (gaussJordanOp (G * Gᵀ)).E * G = codeProj C 1 := by
  rw [codeProj_eq_genProj hG hli Matrix.transpose_one ((isMLCD_one_iff C).mpr hLCD), genProj_def,
    Matrix.one_mul, Matrix.mul_one, hE]

private def Stage1Post {k n : ℕ} {F : Type*} [Field F]
    (C₁ C₂ : LinearCode F (Fin n)) (G₁ G₂ : Matrix (Fin k) (Fin n) F)
    (out : GIStage1Outcome F n) : Prop :=
  (∀ r : GIReductionResult, out = .done r → giReductionAlg G₁ G₂ = r) ∧
  (∀ Pi₁ Pi₂ : Matrix (Fin n) (Fin n) F, out = .query Pi₁ Pi₂ →
    IsGIReducible C₁ ∧ IsGIReducible C₂ ∧
    (IsGraphIso Pi₁ Pi₂ ↔ IsPermutationEquivalent C₁ C₂) ∧
    giReductionAlg G₁ G₂ =
      by classical exact if IsGraphIso Pi₁ Pi₂ then .equiv else .notEquiv)

/-- Algorithmic equivalence between `giReductionStage1` and `giReductionAlg`: whenever Stage 1
terminates early with `.done r`, `giReductionAlg G₁ G₂ = r`; whenever it returns `.query Pi₁ Pi₂`,
both codes are GI-reducible, `IsGraphIso Pi₁ Pi₂ ↔ IsPermutationEquivalent C₁ C₂`, and
`giReductionAlg G₁ G₂ = if IsGraphIso Pi₁ Pi₂ then .equiv else .notEquiv`. -/
theorem giReductionStage1_eq_giReductionAlg {k n : ℕ} {F : Type*} [Field F] [DecidableEq F]
    {C₁ C₂ : LinearCode F (Fin n)} {G₁ G₂ : Matrix (Fin k) (Fin n) F}
    (hG₁ : C₁.IsGeneratorMatrix G₁) (hli₁ : LinearIndependent F G₁.row)
    (hG₂ : C₂.IsGeneratorMatrix G₂) (hli₂ : LinearIndependent F G₂.row) :
    (∀ r : GIReductionResult,
      (giReductionStage1 G₁ G₂).outcome = .done r → giReductionAlg G₁ G₂ = r) ∧
    (∀ Pi₁ Pi₂ : Matrix (Fin n) (Fin n) F,
      (giReductionStage1 G₁ G₂).outcome = .query Pi₁ Pi₂ →
        IsGIReducible C₁ ∧ IsGIReducible C₂ ∧
        (IsGraphIso Pi₁ Pi₂ ↔ IsPermutationEquivalent C₁ C₂) ∧
        giReductionAlg G₁ G₂ =
          by classical exact if IsGraphIso Pi₁ Pi₂ then .equiv else .notEquiv) := by
  have hgj₁ := gaussJordanOp_spec (G₁ * G₁ᵀ); have hgj₂ := gaussJordanOp_spec (G₂ * G₂ᵀ)
  have hr₁ : (gaussJordanOp (G₁ * G₁ᵀ)).r = (G₁ * G₁ᵀ).rank := hgj₁.2.1
  have hr₂ : (gaussJordanOp (G₂ * G₂ᵀ)).r = (G₂ * G₂ᵀ).rank := hgj₂.2.1
  have hdim₁ : Module.finrank F ↥(C₁ ⊓ C₁.euclideanDual) = k - (gaussJordanOp (G₁ * G₁ᵀ)).r := by
    rw [hr₁, finrank_hull_eq_sub_rank' hG₁ hli₁]
  have hdim₂ : Module.finrank F ↥(C₂ ⊓ C₂.euclideanDual) = k - (gaussJordanOp (G₂ * G₂ᵀ)).r := by
    rw [hr₂, finrank_hull_eq_sub_rank' hG₂ hli₂]
  change Stage1Post C₁ C₂ G₁ G₂ (giReductionStage1 G₁ G₂).outcome
  have mk_done : ∀ {r₀}, giReductionAlg G₁ G₂ = r₀ → Stage1Post C₁ C₂ G₁ G₂ (.done r₀) :=
    fun hr₀ ↦ ⟨fun _ h ↦ (by cases h; exact hr₀), fun _ _ h ↦ (by cases h)⟩
  have mk_query : ∀ {M₁ M₂}, IsGIReducible C₁ → IsGIReducible C₂ →
      (IsGraphIso M₁ M₂ ↔ IsPermutationEquivalent C₁ C₂) →
      Stage1Post C₁ C₂ G₁ G₂ (.query M₁ M₂) := fun hGI₁ hGI₂ hiso ↦
    ⟨fun _ h ↦ (by cases h), fun Pi₁ Pi₂ hq ↦ by
      obtain ⟨rfl, rfl⟩ := GIStage1Outcome.query.inj hq
      have hdec := giReductionAlg_decides_of_isGIReducible hG₁ hli₁ hG₂ hli₂ (Or.inl hGI₁)
      refine ⟨hGI₁, hGI₂, hiso, ?_⟩
      split_ifs with hg <;> [exact hdec.1.mpr (hiso.mp hg); exact hdec.2.mpr (mt hiso.mpr hg)]⟩
  have mk1 : ∀ {C : LinearCode F (Fin n)} {G : Matrix (Fin k) (Fin n) F},
      C.IsGeneratorMatrix G → LinearIndependent F G.row →
      ∀ (hlt : (gaussJordanOp (G * Gᵀ)).r < k), k - (gaussJordanOp (G * Gᵀ)).r = 1 →
      let c := (gaussJordanOp (G * Gᵀ)).E.row ⟨(gaussJordanOp (G * Gᵀ)).r, hlt⟩
      C.euclideanHull = Submodule.span F {c ᵥ* G} ∧
      ((c ᵥ* G) ⬝ᵥ (1 : Fin n → F) ≠ 0 ↔ IsGIReducible C) := fun {C G} hG hli hlt hh ↦ by
    obtain ⟨hc0, hker⟩ := (gaussJordanOp_spec (G * Gᵀ)).2.2.2.2.2 hlt
    exact hull_span_of_leftKer hG hli (by rw [← (gaussJordanOp_spec (G * Gᵀ)).2.1]; exact hh)
      hc0 hker
  dsimp only [giReductionStage1]
  split_ifs with hne hge2 h0 hlt₁ hlt₂ hs hns₁
  · dsimp only [mulMatOp] at hne
    refine mk_done ((giReductionAlg_eq_notEquiv_iff hG₁ hli₁ hG₂ hli₂).mpr ⟨fun heq ↦
      hne ?_, Or.inl (by rw [hdim₁, hdim₂]; exact hne)⟩)
    rw [isPermutationEquivalent_iff_exists_permCode] at heq; obtain ⟨π, rfl⟩ := heq
    rw [← Submodule.euclideanHull_def, finrank_euclideanHull_permCode,
      Submodule.euclideanHull_def] at hdim₂
    exact hdim₁.symm.trans hdim₂
  · dsimp only [mulMatOp] at hne hge2; push Not at hne
    exact mk_done ((giReductionAlg_eq_notGIReducible_iff hG₁ hli₁ hG₂ hli₂).mpr
      ⟨by rw [hdim₁, hdim₂, hne], not_isGIReducible_of_hull_ge_two hdim₁ hge2,
        not_isGIReducible_of_hull_ge_two hdim₂ (hne ▸ hge2)⟩)
  · dsimp only [mulMatOp] at hne h0 ⊢; push Not at hne
    have hgjr₁ : (gaussJordanOp (G₁ * G₁ᵀ)).r = k := by
      have := rank_gram_le G₁; rw [hr₁] at h0 ⊢; omega
    have hgjr₂ : (gaussJordanOp (G₂ * G₂ᵀ)).r = k := by
      have := rank_gram_le G₂; rw [hr₂]; omega
    obtain ⟨hunit₁, hE₁⟩ := hgj₁.2.2.2.2.1 hgjr₁; obtain ⟨hunit₂, hE₂⟩ := hgj₂.2.2.2.2.1 hgjr₂
    have hLCD₁ := (massey_isLCD_iff_isUnit hG₁ hli₁).mpr hunit₁
    have hLCD₂ := (massey_isLCD_iff_isUnit hG₂ hli₂).mpr hunit₂
    refine mk_query ((isGIReducible_iff C₁).mpr (Or.inl hLCD₁))
      ((isGIReducible_iff C₂).mpr (Or.inl hLCD₂)) ?_
    rw [stage1_proj_one_eq_codeProj hG₁ hli₁ hLCD₁ hE₁,
      stage1_proj_one_eq_codeProj hG₂ hli₂ hLCD₂ hE₂]
    exact (bardet_gi_reduction hLCD₁ hLCD₂).symm
  · dsimp only [mulMatOp, vecMulOp, dotProductOp] at hne hge2 h0 hlt₁ hlt₂ hs
    push Not at hne
    obtain ⟨_, hiff₁⟩ := mk1 hG₁ hli₁ hlt₁ (by omega)
    obtain ⟨_, hiff₂⟩ := mk1 hG₂ hli₂ hlt₂ (by omega)
    have hnot : ¬ (IsGIReducible C₁ ↔ IsGIReducible C₂) := fun heqv ↦ by
      by_cases hx : IsGIReducible C₁
      · exact hs (by simp [hiff₁.mpr hx, hiff₂.mpr (heqv.mp hx)])
      · exact hs (by simp [mt hiff₁.mp hx, mt hiff₂.mp (mt heqv.mpr hx)])
    have hor : IsGIReducible C₁ ∨ IsGIReducible C₂ := by
      by_cases h1 : IsGIReducible C₁
      exacts [Or.inl h1, Or.inr (by_contra fun h2 ↦ hnot (iff_of_false h1 h2))]
    exact mk_done ((giReductionAlg_eq_notEquiv_iff hG₁ hli₁ hG₂ hli₂).mpr
      ⟨fun heq ↦ hnot (isGIReducible_iff_of_permEquiv heq), Or.inr hor⟩)
  · dsimp only [mulMatOp, vecMulOp, dotProductOp] at hne hge2 h0 hlt₁ hlt₂ hs hns₁
    push Not at hne hs
    obtain ⟨_, hiff₁⟩ := mk1 hG₁ hli₁ hlt₁ (by omega)
    obtain ⟨_, hiff₂⟩ := mk1 hG₂ hli₂ hlt₂ (by omega)
    exact mk_done ((giReductionAlg_eq_notGIReducible_iff hG₁ hli₁ hG₂ hli₂).mpr
      ⟨by rw [hdim₁, hdim₂, hne], fun h ↦ by have := hiff₁.mpr h; simp_all,
        fun h ↦ by have := hiff₂.mpr h; simp_all⟩)
  · dsimp only [mulMatOp, vecMulOp, dotProductOp] at hne hge2 h0 hlt₁ hlt₂ hs hns₁ ⊢
    push Not at hne hs
    obtain ⟨hspan₁, hiff₁⟩ := mk1 hG₁ hli₁ hlt₁ (by omega)
    obtain ⟨hspan₂, hiff₂⟩ := mk1 hG₂ hli₂ hlt₂ (by omega)
    have hd₁ : ((gaussJordanOp (G₁ * G₁ᵀ)).E.row
        ⟨(gaussJordanOp (G₁ * G₁ᵀ)).r, hlt₁⟩ ᵥ* G₁) ⬝ᵥ (1 : Fin n → F) ≠ 0 :=
      fun h0 ↦ hns₁ (by simp [h0])
    have hd₂ : ((gaussJordanOp (G₂ * G₂ᵀ)).E.row
        ⟨(gaussJordanOp (G₂ * G₂ᵀ)).r, hlt₂⟩ ᵥ* G₂) ⬝ᵥ (1 : Fin n → F) ≠ 0 :=
      fun h0 ↦ by have := hs; simp [hd₁, h0] at this
    have hGI₁ := hiff₁.mp hd₁
    have hGI₂ := hiff₂.mp hd₂
    have hx₁H : ((gaussJordanOp (G₁ * G₁ᵀ)).E.row
        ⟨(gaussJordanOp (G₁ * G₁ᵀ)).r, hlt₁⟩ ᵥ* G₁) ∈ C₁ ⊓ C₁.euclideanDual := by
      rw [← Submodule.euclideanHull_def, hspan₁]; exact Submodule.subset_span (Set.mem_singleton _)
    obtain ⟨hb0, hnb⟩ := defaultScale_spec (n := n) (two_ne_zero_of_hull_dot_one hx₁H hd₁)
    have hunitM : IsUnit (affineAllOnes (n := n) 1 (defaultScale n F)) :=
      (isUnit_affineAllOnes_iff (two_le_of_hull_dim_one (by rw [hdim₁]; omega)) 1 _).mpr
        ⟨one_ne_zero, hnb⟩
    have hMLCD₁ := isMLCD_affineAllOnes_of_hull_eq_span_singleton hspan₁ hd₁ hunitM hb0
    have hMLCD₂ := isMLCD_affineAllOnes_of_hull_eq_span_singleton hspan₂ hd₂ hunitM hb0
    refine mk_query hGI₁ hGI₂ ?_
    rw [stage1_proj_eq_codeProj hG₁ hli₁ _ hMLCD₁, stage1_proj_eq_codeProj hG₂ hli₂ _ hMLCD₂]
    exact (isPermutationEquivalent_iff_isGraphIso_affineAllOnes hMLCD₁ hMLCD₂).symm
  · dsimp only [mulMatOp] at hne h0 hlt₂; push Not at hne
    have hrg := rank_gram_le G₂; rw [← hr₂] at hrg; omega
  · dsimp only [mulMatOp] at h0 hlt₁; omega

end FieldOperationComplexity

section SimpleGraphGadget

/-- Binary bit decomposition of elements of a finite field `F` into `Nat.clog 2 (Fintype.card F)`
bits via `Fintype.equivFin F`. -/
noncomputable def weightBit {F : Type*} [Fintype F]
    (x : F) (r : Fin (Nat.clog 2 (Fintype.card F))) : Bool :=
  (Fintype.equivFin F x).1.testBit r.1

/-- `weightBit` is injective on `F`: equal bit representations imply equal field elements. -/
theorem weightBit_injective {F : Type*} [Fintype F] {x y : F}
    (h : ∀ r : Fin (Nat.clog 2 (Fintype.card F)), weightBit x r = weightBit y r) : x = y := by
  let B := Nat.clog 2 (Fintype.card F)
  have hx : (Fintype.equivFin F x).1 < 2 ^ B :=
    lt_of_lt_of_le (Fintype.equivFin F x).2 (Nat.le_pow_clog (by decide) _)
  have hy : (Fintype.equivFin F y).1 < 2 ^ B :=
    lt_of_lt_of_le (Fintype.equivFin F y).2 (Nat.le_pow_clog (by decide) _)
  refine (Fintype.equivFin F).injective (Fin.ext (Nat.eq_of_testBit_eq fun k ↦ ?_))
  by_cases hk : k < B
  · exact h ⟨k, hk⟩
  · have hBk := not_lt.mp hk
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hBk)),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) hBk))]

/-- Vertex type of the unweighted undirected simple-graph gadget encoding an `n × n` weighted
directed graph with `B`-bit edge weights. -/
inductive GadgetVertex (n B : ℕ) where
  /-- Main vertex representing vertex `i`. -/
  | main : Fin n → GadgetVertex n B
  /-- Tail gadget vertex for directed pair `(i, j)`. -/
  | tail : Fin n × Fin n → GadgetVertex n B
  /-- Degree-1 pendant leaf attached to `tail (i, j)`. -/
  | tailLeaf : Fin n × Fin n → GadgetVertex n B
  /-- Head gadget vertex for directed pair `(i, j)`. -/
  | head : Fin n × Fin n → GadgetVertex n B
  /-- Pair of degree-1 pendant leaves attached to `head (i, j)`. -/
  | headLeaf : Fin n × Fin n × Fin 2 → GadgetVertex n B
  /-- Midpoint vertex for directed pair `(i, j)`. -/
  | mid : Fin n × Fin n → GadgetVertex n B
  /-- Bit-index node `(i, j, r)` linking `mid (i, j)` and `anchor r`. -/
  | bitNode : Fin n × Fin n × Fin B → GadgetVertex n B
  /-- Pendant bit leaf at `(i, j, r)`, attached iff `weightBit (A i j) r = true`. -/
  | bitLeaf : Fin n × Fin n × Fin B → GadgetVertex n B
  /-- Bit-index anchor `r` (`0 ≤ r < B`). -/
  | anchor : Fin B → GadgetVertex n B
  /-- Pair of degree-1 pendant leaves attached to `anchor r`. -/
  | anchorLeaf : Fin B × Fin 2 → GadgetVertex n B
  /-- Triangle flag attached to `anchor 0`, forming a unique `K_4`. -/
  | k3Flag : Fin 3 → GadgetVertex n B
  deriving DecidableEq

/-- Explicit equivalence between `GadgetVertex n B` and nested finite sums. -/
def gadgetVertexToSum (n B : ℕ) :
    GadgetVertex n B ≃
      ((Fin n ⊕ (Fin n × Fin n)) ⊕ ((Fin n × Fin n) ⊕ (Fin n × Fin n))) ⊕
      (((Fin n × Fin n × Fin 2) ⊕ (Fin n × Fin n)) ⊕
        ((Fin n × Fin n × Fin B) ⊕ (Fin n × Fin n × Fin B))) ⊕
      ((Fin B ⊕ (Fin B × Fin 2)) ⊕ Fin 3) where
  toFun
    | .main a => .inl (.inl (.inl a))
    | .tail a => .inl (.inl (.inr a))
    | .tailLeaf a => .inl (.inr (.inl a))
    | .head a => .inl (.inr (.inr a))
    | .headLeaf a => .inr (.inl (.inl (.inl a)))
    | .mid a => .inr (.inl (.inl (.inr a)))
    | .bitNode a => .inr (.inl (.inr (.inl a)))
    | .bitLeaf a => .inr (.inl (.inr (.inr a)))
    | .anchor a => .inr (.inr (.inl (.inl a)))
    | .anchorLeaf a => .inr (.inr (.inl (.inr a)))
    | .k3Flag a => .inr (.inr (.inr a))
  invFun
    | .inl (.inl (.inl a)) => .main a
    | .inl (.inl (.inr a)) => .tail a
    | .inl (.inr (.inl a)) => .tailLeaf a
    | .inl (.inr (.inr a)) => .head a
    | .inr (.inl (.inl (.inl a))) => .headLeaf a
    | .inr (.inl (.inl (.inr a))) => .mid a
    | .inr (.inl (.inr (.inl a))) => .bitNode a
    | .inr (.inl (.inr (.inr a))) => .bitLeaf a
    | .inr (.inr (.inl (.inl a))) => .anchor a
    | .inr (.inr (.inl (.inr a))) => .anchorLeaf a
    | .inr (.inr (.inr a)) => .k3Flag a
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with ((_ | _) | (_ | _)) | ((_ | _) | (_ | _)) | ((_ | _) | _) <;> rfl

/-- Explicit finite enumeration instance on `GadgetVertex n B`. -/
instance instFintypeGadgetVertex (n B : ℕ) : Fintype (GadgetVertex n B) :=
  Fintype.ofEquiv _ (gadgetVertexToSum n B).symm

/-- Exact vertex count of `GadgetVertex n B`. -/
theorem card_gadgetVertex (n B : ℕ) :
    Fintype.card (GadgetVertex n B) = n + 6 * n ^ 2 + 2 * n ^ 2 * B + 3 * B + 3 := by
  rw [Fintype.card_congr (gadgetVertexToSum n B)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring

/-- Upper bound `Fintype.card (GadgetVertex n B) ≤ 15 * n ^ 2 * B` for `1 ≤ n` and `1 ≤ B`. -/
theorem card_gadgetVertex_le {n B : ℕ} (hn : 1 ≤ n) (hB : 1 ≤ B) :
    Fintype.card (GadgetVertex n B) ≤ 15 * n ^ 2 * B := by
  rw [card_gadgetVertex]
  have : n ≤ n ^ 2 * B ∧ n ^ 2 ≤ n ^ 2 * B ∧ B ≤ n ^ 2 * B ∧ 1 ≤ n ^ 2 * B :=
    ⟨by nlinarith, Nat.le_mul_of_pos_right _ hB, Nat.le_mul_of_pos_left _ (by nlinarith),
      by nlinarith⟩
  linarith

private noncomputable def gadgetEdge {n : ℕ} {F : Type*} [Fintype F]
    (A : Matrix (Fin n) (Fin n) F) :
    GadgetVertex n (Nat.clog 2 (Fintype.card F)) →
      GadgetVertex n (Nat.clog 2 (Fintype.card F)) → Prop
  | .k3Flag a, .k3Flag b => a ≠ b
  | .anchor r, .k3Flag _ => r.1 = 0
  | .anchor r, .anchor s => r.1 + 1 = s.1 ∨ s.1 + 1 = r.1
  | .anchor r, .anchorLeaf p => r = p.1
  | .anchor r, .bitNode p => r = p.2.2
  | .mid p, .bitNode q => p.1 = q.1 ∧ p.2 = q.2.1
  | .bitNode p, .bitLeaf q => p = q ∧ weightBit (A p.1 p.2.1) p.2.2 = true
  | .mid p, .tail q => p = q
  | .tail p, .tailLeaf q => p = q
  | .tail p, .main i => p.1 = i
  | .mid p, .head q => p = q
  | .head p, .headLeaf q => p.1 = q.1 ∧ p.2 = q.2.1
  | .head p, .main j => p.2 = j
  | _, _ => False

/-- Standard unweighted undirected `SimpleGraph` encoding an `n × n` weighted directed graph
over a finite field `F` using `O(n^2 log q)` vertices. -/
noncomputable def weightedMatrixToSimpleGraph {n : ℕ} {F : Type*} [Fintype F]
    (A : Matrix (Fin n) (Fin n) F) :
    SimpleGraph (GadgetVertex n (Nat.clog 2 (Fintype.card F))) where
  Adj u v := gadgetEdge A u v ∨ gadgetEdge A v u
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by rcases h with h | h <;> cases u <;> simp [gadgetEdge] at h⟩

private lemma conj_permMatrix_apply {n : ℕ} {F : Type*} [Field F]
    (π : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin n) F) (i j : Fin n) :
    ((π.permMatrix F)ᵀ * A * π.permMatrix F) (π i) (π j) = A i j := by
  have hp : π.permMatrix F *ᵥ Pi.single (π j) (1 : F) = Pi.single j 1 := by
    ext x; simp [Pi.single_apply, π.injective.eq_iff]
  have h : ((π.permMatrix F)ᵀ * A * π.permMatrix F) *ᵥ Pi.single (π j) 1 =
      (π⁻¹).permMatrix F *ᵥ (A *ᵥ Pi.single j 1) := by
    rw [← Matrix.mulVec_mulVec, hp, ← Matrix.mulVec_mulVec, Matrix.transpose_permMatrix]
  simpa [Matrix.mulVec_single_one, Matrix.permMatrix_mulVec] using congrFun h (π i)

private lemma isGraphIso_iff_entrywise {n : ℕ} {F : Type*} [Field F]
    (A₁ A₂ : Matrix (Fin n) (Fin n) F) :
    IsGraphIso A₁ A₂ ↔
      ∃ π : Equiv.Perm (Fin n), ∀ i j : Fin n, A₁ i j = A₂ (π i) (π j) := by
  rw [isGraphIso_def]; refine exists_congr fun π ↦ ⟨fun h i j ↦ ?_, fun h ↦ ?_⟩
  · rw [← h, conj_permMatrix_apply]
  · ext u v; obtain ⟨i, rfl⟩ := π.surjective u; obtain ⟨j, rfl⟩ := π.surjective v
    rw [conj_permMatrix_apply, h]

private def mapGV {n B : ℕ} (f : Fin n → Fin n) : GadgetVertex n B → GadgetVertex n B
  | .main i => .main (f i)
  | .tail p => .tail (f p.1, f p.2)
  | .tailLeaf p => .tailLeaf (f p.1, f p.2)
  | .head p => .head (f p.1, f p.2)
  | .headLeaf p => .headLeaf (f p.1, f p.2.1, p.2.2)
  | .mid p => .mid (f p.1, f p.2)
  | .bitNode p => .bitNode (f p.1, f p.2.1, p.2.2)
  | .bitLeaf p => .bitLeaf (f p.1, f p.2.1, p.2.2)
  | .anchor r => .anchor r
  | .anchorLeaf p => .anchorLeaf p
  | .k3Flag a => .k3Flag a

private def gadgetEquiv {n B : ℕ} (π : Equiv.Perm (Fin n)) :
    GadgetVertex n B ≃ GadgetVertex n B where
  toFun := mapGV π
  invFun := mapGV π.symm
  left_inv x := by cases x <;> simp [mapGV]
  right_inv x := by cases x <;> simp [mapGV]

private lemma gadgetEdge_map {n : ℕ} {F : Type*} [Fintype F]
    {A₁ A₂ : Matrix (Fin n) (Fin n) F} (π : Equiv.Perm (Fin n))
    (h : ∀ i j : Fin n, A₁ i j = A₂ (π i) (π j))
    (u v : GadgetVertex n (Nat.clog 2 (Fintype.card F))) :
    gadgetEdge A₂ (gadgetEquiv π u) (gadgetEquiv π v) ↔ gadgetEdge A₁ u v := by
  cases u <;> cases v <;> simp [gadgetEdge, gadgetEquiv, mapGV, Prod.ext_iff, π.injective.eq_iff,
    ← h]

private lemma adj_k3_imp {n : ℕ} {F : Type*} [Fintype F] {A : Matrix (Fin n) (Fin n) F}
    {a : Fin 3} {x : GadgetVertex n (Nat.clog 2 (Fintype.card F))}
    (h : (weightedMatrixToSimpleGraph A).Adj (.k3Flag a) x) :
    (∃ r, x = .anchor r ∧ r.1 = 0) ∨ ∃ b, x = .k3Flag b ∧ a ≠ b := by
  cases x <;> rcases h with h | h <;> simp only [gadgetEdge] at h
  exacts [Or.inl ⟨_, rfl, h⟩, Or.inr ⟨_, rfl, h⟩, Or.inr ⟨_, rfl, h.symm⟩]

private lemma adj_anchor_imp {n : ℕ} {F : Type*} [Fintype F] {A : Matrix (Fin n) (Fin n) F}
    {r : Fin (Nat.clog 2 (Fintype.card F))} {x : GadgetVertex n (Nat.clog 2 (Fintype.card F))}
    (h : (weightedMatrixToSimpleGraph A).Adj (.anchor r) x) :
    (∃ s, x = .anchor s ∧ (r.1 + 1 = s.1 ∨ s.1 + 1 = r.1)) ∨
    (∃ c, x = .anchorLeaf (r, c)) ∨ (∃ i j, x = .bitNode (i, j, r)) ∨
    (r.1 = 0 ∧ ∃ b, x = .k3Flag b) := by
  cases x <;> rcases h with h | h <;> simp only [gadgetEdge] at h
  exacts [Or.inr (Or.inr (Or.inl ⟨_, _, by subst h; rfl⟩)), Or.inl ⟨_, rfl, h⟩,
    Or.inl ⟨_, rfl, h.symm⟩, Or.inr (Or.inl ⟨_, by subst h; rfl⟩),
    Or.inr (Or.inr (Or.inr ⟨h, _, rfl⟩))]

private lemma adj_mid_imp {n : ℕ} {F : Type*} [Fintype F] {A : Matrix (Fin n) (Fin n) F}
    {i j : Fin n} {x : GadgetVertex n (Nat.clog 2 (Fintype.card F))}
    (h : (weightedMatrixToSimpleGraph A).Adj (.mid (i, j)) x) :
    (∃ r, x = .bitNode (i, j, r)) ∨ x = .tail (i, j) ∨ x = .head (i, j) := by
  cases x <;> rcases h with h | h <;> simp only [gadgetEdge] at h
  exacts [Or.inr (Or.inl (congrArg _ h.symm)), Or.inr (Or.inr (congrArg _ h.symm)),
    Or.inl ⟨_, congrArg GadgetVertex.bitNode (Prod.ext h.1.symm (Prod.ext h.2.symm rfl))⟩]

private lemma adj_bitNode_imp {n : ℕ} {F : Type*} [Fintype F] {A : Matrix (Fin n) (Fin n) F}
    {i j : Fin n} {r : Fin (Nat.clog 2 (Fintype.card F))}
    {x : GadgetVertex n (Nat.clog 2 (Fintype.card F))}
    (h : (weightedMatrixToSimpleGraph A).Adj (.bitNode (i, j, r)) x) :
    x = .anchor r ∨ x = .mid (i, j) ∨ (x = .bitLeaf (i, j, r) ∧ weightBit (A i j) r = true) := by
  cases x <;> rcases h with h | h <;> simp only [gadgetEdge] at h
  exacts [Or.inr (Or.inl (congrArg GadgetVertex.mid (Prod.ext h.1 h.2))),
    Or.inr (Or.inr ⟨congrArg _ h.1.symm, h.2⟩), Or.inl (congrArg _ h)]

private lemma adj_tail_imp {n : ℕ} {F : Type*} [Fintype F] {A : Matrix (Fin n) (Fin n) F}
    {i j : Fin n} {x : GadgetVertex n (Nat.clog 2 (Fintype.card F))}
    (h : (weightedMatrixToSimpleGraph A).Adj (.tail (i, j)) x) :
    x = .mid (i, j) ∨ x = .tailLeaf (i, j) ∨ x = .main i := by
  cases x <;> rcases h with h | h <;> simp only [gadgetEdge] at h
  exacts [Or.inr (Or.inr (congrArg _ h.symm)), Or.inr (Or.inl (congrArg _ h.symm)),
    Or.inl (congrArg _ h)]

private lemma adj_head_imp {n : ℕ} {F : Type*} [Fintype F] {A : Matrix (Fin n) (Fin n) F}
    {i j : Fin n} {x : GadgetVertex n (Nat.clog 2 (Fintype.card F))}
    (h : (weightedMatrixToSimpleGraph A).Adj (.head (i, j)) x) :
    x = .mid (i, j) ∨ (∃ c, x = .headLeaf (i, j, c)) ∨ x = .main j := by
  cases x <;> rcases h with h | h <;> simp only [gadgetEdge] at h
  exacts [Or.inr (Or.inr (congrArg _ h.symm)),
    Or.inr (Or.inl ⟨_, congrArg GadgetVertex.headLeaf (Prod.ext h.1.symm (Prod.ext h.2.symm rfl))⟩),
    Or.inl (congrArg _ h)]

private lemma adj_main_imp {n : ℕ} {F : Type*} [Fintype F] {A : Matrix (Fin n) (Fin n) F}
    {i : Fin n} {x : GadgetVertex n (Nat.clog 2 (Fintype.card F))}
    (h : (weightedMatrixToSimpleGraph A).Adj (.main i) x) :
    (∃ j, x = .tail (i, j)) ∨ (∃ j, x = .head (j, i)) := by
  cases x <;> rcases h with h | h <;> simp only [gadgetEdge] at h
  exacts [Or.inl ⟨_, congrArg GadgetVertex.tail (Prod.ext h rfl)⟩,
    Or.inr ⟨_, congrArg GadgetVertex.head (Prod.ext rfl h)⟩]

private def IsPendant {V : Type*} (G : SimpleGraph V) (u v : V) : Prop :=
  G.Adj u v ∧ ∀ w, G.Adj u w → w = v

private lemma iso_map_isPendant {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (φ : G₁ ≃g G₂) {u v : V₁} (h : IsPendant G₁ u v) : IsPendant G₂ (φ u) (φ v) :=
  ⟨φ.map_rel_iff.mpr h.1, fun w hw ↦ by
    simpa using congrArg φ (h.2 (φ.symm w) (φ.map_rel_iff.mp (by simpa using hw)))⟩

private lemma isPendant_anchorLeaf {n : ℕ} {F : Type*} [Fintype F]
    (A : Matrix (Fin n) (Fin n) F) (r : Fin (Nat.clog 2 (Fintype.card F))) (c : Fin 2) :
    IsPendant (weightedMatrixToSimpleGraph A) (.anchorLeaf (r, c)) (.anchor r) :=
  ⟨Or.inr rfl, fun w hw ↦ by
    cases w <;> rcases hw with hw | hw <;> simp only [gadgetEdge] at hw; exact congrArg _ hw⟩

private lemma isPendant_tailLeaf {n : ℕ} {F : Type*} [Fintype F]
    (A : Matrix (Fin n) (Fin n) F) (i j : Fin n) :
    IsPendant (weightedMatrixToSimpleGraph A) (.tailLeaf (i, j)) (.tail (i, j)) :=
  ⟨Or.inr rfl, fun w hw ↦ by
    cases w <;> rcases hw with hw | hw <;> simp only [gadgetEdge] at hw; exact congrArg _ hw⟩

private lemma isPendant_headLeaf {n : ℕ} {F : Type*} [Fintype F]
    (A : Matrix (Fin n) (Fin n) F) (i j : Fin n) (c : Fin 2) :
    IsPendant (weightedMatrixToSimpleGraph A) (.headLeaf (i, j, c)) (.head (i, j)) :=
  ⟨Or.inr ⟨rfl, rfl⟩, fun w hw ↦ by
    cases w <;> rcases hw with hw | hw <;> simp only [gadgetEdge] at hw
    exact congrArg GadgetVertex.head (Prod.ext hw.1 hw.2)⟩

private lemma isPendant_bitLeaf {n : ℕ} {F : Type*} [Fintype F]
    {A : Matrix (Fin n) (Fin n) F} {i j : Fin n}
    {r : Fin (Nat.clog 2 (Fintype.card F))} (hw : weightBit (A i j) r = true) :
    IsPendant (weightedMatrixToSimpleGraph A) (.bitLeaf (i, j, r)) (.bitNode (i, j, r)) :=
  ⟨Or.inr ⟨rfl, hw⟩, fun w hw' ↦ by
    cases w <;> rcases hw' with hw' | hw' <;> simp only [gadgetEdge] at hw'; exact congrArg _ hw'.1⟩

private lemma not_triangle_of_isPendant {V : Type*} {G : SimpleGraph V} {u p v w : V}
    (hp : IsPendant G u p) (huv : G.Adj u v) (hvw : G.Adj v w) (hwu : G.Adj w u) : False := by
  rw [hp.2 v huv, hp.2 w (G.adj_symm hwu)] at hvw; exact G.loopless.irrefl p hvw

private lemma gadget_triangle_mem {n : ℕ} {F : Type*} [Fintype F]
    {A : Matrix (Fin n) (Fin n) F} {u v w : GadgetVertex n (Nat.clog 2 (Fintype.card F))}
    (huv : (weightedMatrixToSimpleGraph A).Adj u v) (hvw : (weightedMatrixToSimpleGraph A).Adj v w)
    (hwu : (weightedMatrixToSimpleGraph A).Adj w u) :
    (∃ r, u = .anchor r ∧ r.1 = 0) ∨ ∃ a, u = .k3Flag a := by
  have hwu' := (weightedMatrixToSimpleGraph A).adj_symm hwu
  cases u with
  | k3Flag a => exact Or.inr ⟨a, rfl⟩
  | anchor r =>
    by_cases hr : r.1 = 0; · exact Or.inl ⟨r, rfl, hr⟩
    · exfalso
      rcases adj_anchor_imp huv with ⟨s, rfl, hs⟩ | ⟨c, rfl⟩ | ⟨i, j, rfl⟩ | ⟨h0, _⟩ <;>
        rcases adj_anchor_imp hwu' with ⟨s', rfl, hs'⟩ | ⟨c', rfl⟩ | ⟨i', j', rfl⟩ | ⟨h0', _⟩ <;>
        rcases hvw with h | h <;> simp only [gadgetEdge] at h <;>
        first | exact hr h0 | exact hr h0' | omega
  | main _ => exfalso; rcases adj_main_imp huv with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      rcases adj_main_imp hwu' with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact hvw.elim id id
  | tail p => exfalso; rcases p with ⟨i, j⟩; rcases adj_tail_imp huv with rfl | rfl | rfl <;>
      rcases adj_tail_imp hwu' with rfl | rfl | rfl <;> exact hvw.elim id id
  | head p => exfalso; rcases p with ⟨i, j⟩; rcases adj_head_imp huv with rfl | ⟨_, rfl⟩ | rfl <;>
      rcases adj_head_imp hwu' with rfl | ⟨_, rfl⟩ | rfl <;> exact hvw.elim id id
  | mid p => exfalso; rcases p with ⟨i, j⟩; rcases adj_mid_imp huv with ⟨_, rfl⟩ | rfl | rfl <;>
      rcases adj_mid_imp hwu' with ⟨_, rfl⟩ | rfl | rfl <;> exact hvw.elim id id
  | bitNode p =>
    exfalso; rcases p with ⟨i, j, r⟩
    rcases adj_bitNode_imp huv with rfl | rfl | ⟨rfl, _⟩ <;>
      rcases adj_bitNode_imp hwu' with rfl | rfl | ⟨rfl, _⟩ <;>
      rcases hvw with h | h <;> simp only [gadgetEdge] at h; all_goals omega
  | anchorLeaf p =>
    exact False.elim (not_triangle_of_isPendant (isPendant_anchorLeaf A p.1 p.2) huv hvw hwu)
  | tailLeaf p =>
    exact False.elim (not_triangle_of_isPendant (isPendant_tailLeaf A p.1 p.2) huv hvw hwu)
  | headLeaf p =>
    exact False.elim (not_triangle_of_isPendant (isPendant_headLeaf A p.1 p.2.1 p.2.2) huv hvw hwu)
  | bitLeaf _ =>
    exfalso; have huv' := huv; cases v <;> rcases huv with h1 | h1 <;> simp only [gadgetEdge] at h1
    rcases h1 with ⟨rfl, hw1⟩
    exact not_triangle_of_isPendant (isPendant_bitLeaf hw1) huv' hvw hwu

private lemma gadget_isPendant_imp {n : ℕ} {F : Type*} [Fintype F] [Field F] (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) F} {u v : GadgetVertex n (Nat.clog 2 (Fintype.card F))}
    (h : IsPendant (weightedMatrixToSimpleGraph A) u v) :
    (∃ p : Fin n × Fin n, u = .tailLeaf p ∧ v = .tail p) ∨
      (∃ (p : Fin n × Fin n) (c : Fin 2), u = .headLeaf (p.1, p.2, c) ∧ v = .head p) ∨
      (∃ (p : Fin n × Fin n) (r : Fin (Nat.clog 2 (Fintype.card F))),
        u = .bitLeaf (p.1, p.2, r) ∧ v = .bitNode (p.1, p.2, r) ∧
        weightBit (A p.1 p.2) r = true) ∨
      (∃ (r : Fin (Nat.clog 2 (Fintype.card F))) (c : Fin 2),
        u = .anchorLeaf (r, c) ∧ v = .anchor r) := by
  have hB : 0 < Nat.clog 2 (Fintype.card F) := Nat.clog_pos (by decide) Fintype.one_lt_card
  let i₀ : Fin n := ⟨0, hn⟩; let a₀ : Fin (Nat.clog 2 (Fintype.card F)) := ⟨0, hB⟩
  cases u with
  | main i =>
    cases (h.2 (.tail (i, i₀)) (Or.inr rfl)).trans (h.2 (.head (i₀, i)) (Or.inr rfl)).symm
  | tail p => cases (h.2 (.mid p) (Or.inr rfl)).trans (h.2 (.main p.1) (Or.inl rfl)).symm
  | head p => cases (h.2 (.mid p) (Or.inr rfl)).trans (h.2 (.main p.2) (Or.inl rfl)).symm
  | mid p => cases (h.2 (.tail p) (Or.inl rfl)).trans (h.2 (.head p) (Or.inl rfl)).symm
  | bitNode p =>
    cases (h.2 (.anchor p.2.2) (Or.inr rfl)).trans
      (h.2 (.mid (p.1, p.2.1)) (Or.inr ⟨rfl, rfl⟩)).symm
  | anchor r =>
    cases (h.2 (.anchorLeaf (r, 0)) (Or.inl rfl)).trans (h.2 (.anchorLeaf (r, 1)) (Or.inl rfl)).symm
  | k3Flag a =>
    have ha : a.1 < 3 := a.2; let b : Fin 3 := ⟨(a.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩
    have hab : a ≠ b := by simp [b, Fin.ext_iff]; omega
    cases (h.2 (.anchor a₀) (Or.inr rfl)).trans (h.2 (.k3Flag b) (Or.inl hab)).symm
  | tailLeaf p =>
    left; refine ⟨p, rfl, ?_⟩
    cases v <;> rcases h.1 with h0 | h0 <;> simp only [gadgetEdge] at h0; exact congrArg _ h0
  | headLeaf p =>
    right; left; refine ⟨(p.1, p.2.1), p.2.2, rfl, ?_⟩
    cases v <;> rcases h.1 with h0 | h0 <;> simp only [gadgetEdge] at h0
    exact congrArg GadgetVertex.head (Prod.ext h0.1 h0.2)
  | bitLeaf p =>
    right; right; left; refine ⟨(p.1, p.2.1), p.2.2, rfl, ?_⟩
    cases v <;> rcases h.1 with h0 | h0 <;> simp only [gadgetEdge] at h0
    exact ⟨congrArg _ h0.1, by simpa [h0.1] using h0.2⟩
  | anchorLeaf p =>
    right; right; right; refine ⟨p.1, p.2, rfl, ?_⟩
    cases v <;> rcases h.1 with h0 | h0 <;> simp only [gadgetEdge] at h0; exact congrArg _ h0

private lemma isPendant_to_tail_eq {n : ℕ} {F : Type*} [Fintype F] [Field F] (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) F} {u : GadgetVertex n (Nat.clog 2 (Fintype.card F))}
    {p : Fin n × Fin n} (h : IsPendant (weightedMatrixToSimpleGraph A) u (.tail p)) :
    u = .tailLeaf p := by
  rcases gadget_isPendant_imp hn h with ⟨q, rfl, hq⟩ | ⟨_, _, _, hq⟩ | ⟨_, _, _, hq, _⟩ |
    ⟨_, _, _, hq⟩ <;> first | exact congrArg _ (GadgetVertex.tail.inj hq).symm | cases hq

private lemma isPendant_to_bitNode_eq {n : ℕ} {F : Type*} [Fintype F] [Field F] (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) F} {u : GadgetVertex n (Nat.clog 2 (Fintype.card F))}
    {q : Fin n × Fin n × Fin (Nat.clog 2 (Fintype.card F))}
    (h : IsPendant (weightedMatrixToSimpleGraph A) u (.bitNode q)) :
    u = .bitLeaf q ∧ weightBit (A q.1 q.2.1) q.2.2 = true := by
  rcases gadget_isPendant_imp hn h with ⟨_, _, hq⟩ | ⟨_, _, _, hq⟩ | ⟨p, r, rfl, hq, hw⟩ |
    ⟨_, _, _, hq⟩ <;>
    first | (have hq' := GadgetVertex.bitNode.inj hq; subst hq'; exact ⟨rfl, hw⟩) | cases hq

private lemma iso_map_adj {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (φ : G₁ ≃g G₂) {u : V₁} {u' : V₂} (v : V₁) (h : φ u = u') (ha : G₁.Adj u v) :
    G₂.Adj u' (φ v) := h ▸ φ.map_rel_iff.mpr ha

private lemma phi_anchor_zero {n : ℕ} {F : Type*} [Fintype F]
    {A₁ A₂ : Matrix (Fin n) (Fin n) F}
    (φ : weightedMatrixToSimpleGraph A₁ ≃g weightedMatrixToSimpleGraph A₂)
    (hB : 0 < Nat.clog 2 (Fintype.card F)) :
    φ (.anchor ⟨0, hB⟩) = .anchor ⟨0, hB⟩ ∧
      ∀ a : Fin 3, ∃ b : Fin 3, φ (.k3Flag a) = .k3Flag b := by
  let a₀ : Fin (Nat.clog 2 (Fintype.card F)) := ⟨0, hB⟩
  have htri : ∀ x, ((weightedMatrixToSimpleGraph A₁).Adj x (.anchor a₀) ∧
      ∃ y z, (weightedMatrixToSimpleGraph A₁).Adj x y ∧
        (weightedMatrixToSimpleGraph A₁).Adj y z ∧ (weightedMatrixToSimpleGraph A₁).Adj z x) ∨
      x = .anchor a₀ → φ x = .anchor a₀ ∨ ∃ b : Fin 3, φ x = .k3Flag b := fun x hx ↦ by
    obtain ⟨v, w, hv, hw, hwu⟩ : ∃ v w, (weightedMatrixToSimpleGraph A₂).Adj (φ x) v ∧
        (weightedMatrixToSimpleGraph A₂).Adj v w ∧
        (weightedMatrixToSimpleGraph A₂).Adj w (φ x) := by
      rcases hx with ⟨_, y, z, h1, h2, h3⟩ | rfl
      · exact ⟨φ y, φ z, φ.map_rel_iff.mpr h1, φ.map_rel_iff.mpr h2, φ.map_rel_iff.mpr h3⟩
      · exact ⟨φ (.k3Flag 0), φ (.k3Flag 1), φ.map_rel_iff.mpr (Or.inl rfl),
          φ.map_rel_iff.mpr (Or.inl (by decide : (0 : Fin 3) ≠ 1)), φ.map_rel_iff.mpr (Or.inr rfl)⟩
    exact (gadget_triangle_mem hv hw hwu).elim
      (fun ⟨r, hr, hr0⟩ ↦ Or.inl (hr.trans (congrArg _ (Fin.ext hr0)))) Or.inr
  have ha0 : φ (.anchor a₀) = .anchor a₀ := by
    by_contra hne; rcases htri (.anchor a₀) (Or.inr rfl) with h | ⟨a, ha⟩; · exact hne h
    have hin4 : ∀ u, (weightedMatrixToSimpleGraph A₁).Adj (.anchor a₀) u →
        φ u = .anchor a₀ ∨ ∃ b : Fin 3, φ u = .k3Flag b := fun u hu ↦
      (adj_k3_imp (ha ▸ φ.map_rel_iff.mpr hu)).elim
        (fun ⟨r, hr, hr0⟩ ↦ Or.inl (hr.trans (congrArg _ (Fin.ext hr0))))
        (fun ⟨b, hb, _⟩ ↦ Or.inr ⟨b, hb⟩)
    let dom : Fin 5 → GadgetVertex n (Nat.clog 2 (Fintype.card F)) :=
      ![.anchor a₀, .k3Flag 0, .k3Flag 1, .k3Flag 2, .anchorLeaf (a₀, 0)]
    let f : Fin 5 → Fin 4 := fun i ↦ match φ (dom i) with
      | .anchor _ => 0 | .k3Flag b => ⟨b.1 + 1, by omega⟩ | _ => 0
    have hcard : Fintype.card (Fin 5) ≤ Fintype.card (Fin 4) :=
      Fintype.card_le_of_injective f fun i j hij ↦ by
        have hdom : ∀ t : Fin 5, φ (dom t) = .anchor a₀ ∨ ∃ b : Fin 3, φ (dom t) = .k3Flag b :=
          fun t ↦ by fin_cases t <;> first | exact Or.inr ⟨a, ha⟩ | exact hin4 _ (Or.inl rfl)
        have heqφ : φ (dom i) = φ (dom j) := by
          rcases hdom i with hi | ⟨bi, hi⟩ <;> rcases hdom j with hj | ⟨bj, hj⟩ <;>
            simp only [f, hi, hj] at hij
          · exact hi.trans hj.symm
          · exact absurd (congrArg Fin.val hij) (by dsimp; omega)
          · exact absurd (congrArg Fin.val hij) (by dsimp; omega)
          · have hv := congrArg Fin.val hij; dsimp at hv
            exact hi.trans ((congrArg GadgetVertex.k3Flag (Fin.ext (by omega))).trans hj.symm)
        have heq := φ.injective heqφ; fin_cases i <;> fin_cases j <;> simp [dom] at heq ⊢
    simp at hcard
  refine ⟨ha0, fun a ↦ ?_⟩; have ha : a.1 < 3 := a.2
  rcases htri (.k3Flag a) (Or.inl ⟨Or.inr rfl, .anchor a₀,
    .k3Flag ⟨(a.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩, Or.inr rfl, Or.inl rfl,
    Or.inl (Fin.ne_of_val_ne (by dsimp; omega))⟩) with h | ⟨b, hb⟩
  · exact absurd (φ.injective (h.trans ha0.symm)) (by simp)
  · exact ⟨b, hb⟩

private lemma phi_k3Flag_surj {n : ℕ} {F : Type*} [Fintype F]
    {A₁ A₂ : Matrix (Fin n) (Fin n) F}
    (φ : weightedMatrixToSimpleGraph A₁ ≃g weightedMatrixToSimpleGraph A₂)
    (hk3 : ∀ a : Fin 3, ∃ b : Fin 3, φ (.k3Flag a) = .k3Flag b) :
    ∀ b : Fin 3, ∃ a : Fin 3, φ (.k3Flag a) = .k3Flag b := fun b ↦ by
  have hg : Function.Injective (fun a ↦ (hk3 a).choose) := fun a₁ a₂ heq ↦ GadgetVertex.k3Flag.inj
    (φ.injective ((hk3 a₁).choose_spec.trans
      ((congrArg _ heq).trans (hk3 a₂).choose_spec.symm)))
  obtain ⟨a, rfl⟩ := Finite.injective_iff_surjective.mp hg b
  exact ⟨a, (hk3 a).choose_spec⟩

private lemma phi_anchor_all {n : ℕ} (hn : 1 ≤ n) {F : Type*} [Field F] [Fintype F]
    {A₁ A₂ : Matrix (Fin n) (Fin n) F}
    (φ : weightedMatrixToSimpleGraph A₁ ≃g weightedMatrixToSimpleGraph A₂)
    (hB : 0 < Nat.clog 2 (Fintype.card F)) :
    ∀ r : ℕ, ∀ hr : r < Nat.clog 2 (Fintype.card F), φ (.anchor ⟨r, hr⟩) = .anchor ⟨r, hr⟩ := by
  obtain ⟨ha0, hk3⟩ := phi_anchor_zero φ hB; have hk3_surj := phi_k3Flag_surj φ hk3
  intro r; induction r using Nat.strong_induction_on with
  | ind r ih =>
    cases r with
    | zero => intro _; exact ha0
    | succ r =>
      intro hr; let r₀ : Fin (Nat.clog 2 (Fintype.card F)) := ⟨r, by omega⟩
      let r₁ : Fin (Nat.clog 2 (Fintype.card F)) := ⟨r + 1, hr⟩
      have hadj := iso_map_adj φ (.anchor r₁) (ih r (Nat.lt_succ_self r) (by omega))
        (Or.inl (Or.inl rfl))
      have hp0 := iso_map_isPendant φ (isPendant_anchorLeaf A₁ r₁ 0)
      have hp1 := iso_map_isPendant φ (isPendant_anchorLeaf A₁ r₁ 1)
      rcases adj_anchor_imp hadj with ⟨s, hφ, hs⟩ | ⟨c, hφ⟩ | ⟨i, j, hφ⟩ | ⟨_, b, hφ⟩
      · rcases hs with hs | hs
        · exact hφ.trans (congrArg GadgetVertex.anchor (Fin.ext (by dsimp [r₀, r₁] at hs ⊢; omega)))
        · have heq_a := ih s.1 (by dsimp [r₀] at hs; omega) s.2; rw [Fin.eta] at heq_a
          have hs_eq := congrArg Fin.val
            (GadgetVertex.anchor.inj (φ.injective (heq_a.trans hφ.symm)))
          dsimp [r₀, r₁] at hs hs_eq; omega
      · rw [hφ] at hp0
        rcases gadget_isPendant_imp hn hp0 with ⟨_, _, hq⟩ | ⟨_, _, _, hq⟩ | ⟨_, _, _, hq, _⟩ |
          ⟨_, _, _, hq⟩ <;> cases hq
      · rw [hφ] at hp0 hp1
        have h := φ.injective
          ((isPendant_to_bitNode_eq hn hp0).1.trans (isPendant_to_bitNode_eq hn hp1).1.symm)
        cases h
      · obtain ⟨a, ha⟩ := hk3_surj b; exact absurd (φ.injective (hφ.trans ha.symm)) (by simp)

private lemma phi_bit0_all {n : ℕ} (hn : 1 ≤ n) {F : Type*} [Field F] [Fintype F]
    {A₁ A₂ : Matrix (Fin n) (Fin n) F}
    (φ : weightedMatrixToSimpleGraph A₁ ≃g weightedMatrixToSimpleGraph A₂)
    (hB : 0 < Nat.clog 2 (Fintype.card F)) (i j : Fin n) :
    ∃ i' j' : Fin n, φ (.bitNode (i, j, ⟨0, hB⟩)) = .bitNode (i', j', ⟨0, hB⟩) := by
  let a₀ : Fin (Nat.clog 2 (Fintype.card F)) := ⟨0, hB⟩
  obtain ⟨ha0, hk3⟩ := phi_anchor_zero φ hB
  have hk3_surj := phi_k3Flag_surj φ hk3; have hanchor := phi_anchor_all hn φ hB
  rcases adj_anchor_imp (iso_map_adj φ (.bitNode (i, j, a₀)) ha0 (Or.inl rfl)) with
      ⟨s, hφ, _⟩ | ⟨c, hφ⟩ | ⟨i', j', hφ⟩ | ⟨_, b, hφ⟩
  · have h_eq := hanchor s.1 s.2; rw [Fin.eta] at h_eq
    exact absurd (φ.injective (hφ.trans h_eq.symm)) (by simp)
  · have h := φ.injective (((isPendant_anchorLeaf A₂ a₀ c).2 _
      (iso_map_adj φ (.mid (i, j)) hφ (Or.inr ⟨rfl, rfl⟩))).trans ha0.symm)
    cases h
  · exact ⟨i', j', hφ⟩
  · obtain ⟨a, ha⟩ := hk3_surj b; exact absurd (φ.injective (hφ.trans ha.symm)) (by simp)

private lemma phi_mid_all {n : ℕ} (hn : 1 ≤ n) {F : Type*} [Field F] [Fintype F]
    {A₁ A₂ : Matrix (Fin n) (Fin n) F}
    (φ : weightedMatrixToSimpleGraph A₁ ≃g weightedMatrixToSimpleGraph A₂)
    (hB : 0 < Nat.clog 2 (Fintype.card F)) (i j : Fin n) :
    ∃ i' j' : Fin n,
      (∀ r : Fin (Nat.clog 2 (Fintype.card F)), weightBit (A₁ i j) r = weightBit (A₂ i' j') r) ∧
      φ (.main i) = .main i' ∧ φ (.main j) = .main j' := by
  have hanchor := phi_anchor_all hn φ hB; obtain ⟨i', j', hb0⟩ := phi_bit0_all hn φ hB i j
  have hmid_eq : φ (.mid (i, j)) = .mid (i', j') := by
    rcases adj_bitNode_imp (iso_map_adj φ (.mid (i, j)) hb0 (Or.inr ⟨rfl, rfl⟩)) with
        hφ | hφ | ⟨hφ, hw⟩
    · exact absurd (φ.injective (hφ.trans (hanchor 0 hB).symm)) (by simp)
    · exact hφ
    · have h := φ.injective (((isPendant_bitLeaf hw).2 _
        (iso_map_adj φ (.tail (i, j)) hφ (Or.inl rfl))).trans
        ((isPendant_bitLeaf hw).2 _ (iso_map_adj φ (.head (i, j)) hφ (Or.inl rfl))).symm)
      cases h
  have hbit_all : ∀ r, φ (.bitNode (i, j, r)) = .bitNode (i', j', r) := fun r ↦ by
    have ha := iso_map_adj φ (.bitNode (i, j, r)) (hanchor r.1 r.2) (Or.inl rfl)
    have hm := iso_map_adj φ (.bitNode (i, j, r)) hmid_eq (Or.inl ⟨rfl, rfl⟩)
    rcases adj_mid_imp hm with ⟨r', hφ⟩ | hφ | hφ
    · rw [hφ] at ha; rcases adj_anchor_imp ha with ⟨_, he, _⟩ | ⟨_, he⟩ | ⟨_, _, he⟩ |
        ⟨_, _, he⟩ <;> cases he; exact hφ
    all_goals (rw [hφ] at ha; rcases ha with h | h <;> exact False.elim h)
  have hbits : ∀ r, weightBit (A₁ i j) r = weightBit (A₂ i' j') r := fun r ↦
    Bool.eq_iff_iff.mpr
      ⟨fun htr ↦ (isPendant_to_bitNode_eq hn
        (hbit_all r ▸ iso_map_isPendant φ (isPendant_bitLeaf htr))).2,
       fun htr ↦ (isPendant_to_bitNode_eq hn ((φ.symm_apply_eq.mpr (hbit_all r).symm) ▸
        iso_map_isPendant φ.symm (isPendant_bitLeaf htr))).2⟩
  have htail : φ (.tail (i, j)) = .tail (i', j') := by
    rcases adj_mid_imp (iso_map_adj φ (.tail (i, j)) hmid_eq (Or.inl rfl)) with ⟨r'', hφ⟩ | hφ | hφ
    · exact absurd (φ.injective (hφ.trans (hbit_all r'').symm)) (by simp)
    · exact hφ
    · have hp0 := iso_map_isPendant φ.symm (isPendant_headLeaf A₂ i' j' 0)
      have hp1 := iso_map_isPendant φ.symm (isPendant_headLeaf A₂ i' j' 1)
      rw [φ.symm_apply_eq.mpr hφ.symm] at hp0 hp1
      have h := φ.symm.injective
        ((isPendant_to_tail_eq hn hp0).trans (isPendant_to_tail_eq hn hp1).symm)
      cases h
  have hhead : φ (.head (i, j)) = .head (i', j') := by
    rcases adj_mid_imp (iso_map_adj φ (.head (i, j)) hmid_eq (Or.inl rfl)) with ⟨r'', hφ⟩ | hφ | hφ
    · exact absurd (φ.injective (hφ.trans (hbit_all r'').symm)) (by simp)
    · exact absurd (φ.injective (hφ.trans htail.symm)) (by simp)
    · exact hφ
  have hmain_i : φ (.main i) = .main i' := by
    rcases adj_tail_imp (iso_map_adj φ (.main i) htail (Or.inl rfl)) with hφ | hφ | hφ
    · exact absurd (φ.injective (hφ.trans hmid_eq.symm)) (by simp)
    · have hp := iso_map_isPendant φ.symm (isPendant_tailLeaf A₂ i' j')
      rw [φ.symm_apply_eq.mpr hφ.symm, φ.symm_apply_eq.mpr htail.symm] at hp
      exact absurd (isPendant_to_tail_eq hn hp) (by simp)
    · exact hφ
  have hmain_j : φ (.main j) = .main j' := by
    rcases adj_head_imp (iso_map_adj φ (.main j) hhead (Or.inl rfl)) with hφ | ⟨c, hφ⟩ | hφ
    · exact absurd (φ.injective (hφ.trans hmid_eq.symm)) (by simp)
    · have hp := iso_map_isPendant φ.symm (isPendant_headLeaf A₂ i' j' c)
      rw [φ.symm_apply_eq.mpr hφ.symm, φ.symm_apply_eq.mpr hhead.symm] at hp
      rcases gadget_isPendant_imp hn hp with ⟨_, hq, _⟩ | ⟨_, _, hq, _⟩ | ⟨_, _, hq, _, _⟩ |
        ⟨_, _, hq, _⟩ <;> cases hq
    · exact hφ
  exact ⟨i', j', hbits, hmain_i, hmain_j⟩

/-- Exact gadget equivalence: for `1 ≤ n` and finite field `F`, two
`n × n` weighted matrices are permutation-conjugate (`IsGraphIso`) if and only if their
unweighted undirected gadget graphs are isomorphic. -/
theorem isGraphIso_iff_gadget_iso {n : ℕ} (hn : 1 ≤ n) {F : Type*} [Field F] [Fintype F]
    (A₁ A₂ : Matrix (Fin n) (Fin n) F) :
    IsGraphIso A₁ A₂ ↔
      Nonempty (weightedMatrixToSimpleGraph A₁ ≃g weightedMatrixToSimpleGraph A₂) := by
  constructor
  · intro h; rw [isGraphIso_iff_entrywise] at h; obtain ⟨π, hπ⟩ := h
    refine ⟨{ toEquiv := gadgetEquiv π, map_rel_iff' := ?_ }⟩
    intro u v; simp only [weightedMatrixToSimpleGraph, gadgetEdge_map π hπ]
  · rintro ⟨φ⟩; rw [isGraphIso_iff_entrywise]
    have hB : 0 < Nat.clog 2 (Fintype.card F) := Nat.clog_pos (by decide) Fintype.one_lt_card
    let j₀ : Fin n := ⟨0, hn⟩; let f : Fin n → Fin n := fun i ↦ (phi_mid_all hn φ hB i j₀).choose
    have hf_spec : ∀ i, φ (.main i) = .main (f i) :=
      fun i ↦ (phi_mid_all hn φ hB i j₀).choose_spec.choose_spec.2.1
    have hf_inj : Function.Injective f := fun a b hab ↦ GadgetVertex.main.inj
      (φ.injective ((hf_spec a).trans ((congrArg GadgetVertex.main hab).trans (hf_spec b).symm)))
    refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩),
      fun i j ↦ ?_⟩
    obtain ⟨i', j', hbits, hmi, hmj⟩ := phi_mid_all hn φ hB i j
    change A₁ i j = A₂ (f i) (f j)
    rw [GadgetVertex.main.inj ((hf_spec i).symm.trans hmi),
      GadgetVertex.main.inj ((hf_spec j).symm.trans hmj)]
    exact weightBit_injective hbits

/-- Converts an `n × n` weighted matrix `A` over a finite field `F` into a canonical finite
simple graph `Σ n : ℕ, SimpleGraph (Fin n)` on `Fintype.card (GadgetVertex n B)` vertices. -/
noncomputable def toFinSimpleGraph {n : ℕ} {F : Type*} [Fintype F]
    (A : Matrix (Fin n) (Fin n) F) : (Σ n : ℕ, SimpleGraph (Fin n)) :=
  ⟨Fintype.card (GadgetVertex n (Nat.clog 2 (Fintype.card F))),
    let e := Fintype.equivFin (GadgetVertex n (Nat.clog 2 (Fintype.card F)))
    { Adj := fun a b ↦ (weightedMatrixToSimpleGraph A).Adj (e.symm a) (e.symm b)
      symm := ⟨fun _ _ h ↦ (weightedMatrixToSimpleGraph A).adj_symm h⟩
      loopless := ⟨fun _ h ↦ (weightedMatrixToSimpleGraph A).loopless.irrefl _ h⟩ }⟩

private noncomputable def gadgetToFinIso {n : ℕ} {F : Type*} [Fintype F]
    (A : Matrix (Fin n) (Fin n) F) : weightedMatrixToSimpleGraph A ≃g (toFinSimpleGraph A).2 where
  toEquiv := Fintype.equivFin _
  map_rel_iff' := by
    intro a b
    change (weightedMatrixToSimpleGraph A).Adj ((Fintype.equivFin _).symm (Fintype.equivFin _ a))
      ((Fintype.equivFin _).symm (Fintype.equivFin _ b)) ↔ (weightedMatrixToSimpleGraph A).Adj a b
    simp only [Equiv.symm_apply_apply]

/-- Correctness of `toFinSimpleGraph` with respect to `PaperLib.Computability.graphIsoLanguage`. -/
theorem toFinSimpleGraph_mem_graphIsoLanguage_iff {n : ℕ} (hn : 1 ≤ n)
    {F : Type*} [Field F] [Fintype F] (A₁ A₂ : Matrix (Fin n) (Fin n) F) :
    (toFinSimpleGraph A₁, toFinSimpleGraph A₂) ∈ PaperLib.Computability.graphIsoLanguage ↔
      IsGraphIso A₁ A₂ := by
  rw [PaperLib.Computability.mem_graphIsoLanguage_iff, isGraphIso_iff_gadget_iso hn]
  exact ⟨fun ⟨e⟩ ↦ ⟨(gadgetToFinIso A₁).trans (e.trans (gadgetToFinIso A₂).symm)⟩,
    fun ⟨e⟩ ↦ ⟨(gadgetToFinIso A₁).symm.trans (e.trans (gadgetToFinIso A₂))⟩⟩

end SimpleGraphGadget

section QuasipolynomialComplexity

/-- Quasipolynomial-time complexity of `giReductionAlg` via Babai's theorem: Stage 1 executes at
most `52 * n ^ 3` field operations and makes at most one Graph Isomorphism query on simple graphs
with `N ≤ 15 * n ^ 2 * Nat.clog 2 q` vertices, encoding length
`L ≤ 1350 * (n ^ 2 * Nat.clog 2 q) ^ 2`, and Babai TM2 runtime bounded uniformly by
`⌈2 ^ (C_qp * (log₂ (max 2 (n * Nat.clog 2 q))) ^ c₀)⌉`. -/
theorem giReduction_quasipoly_time_via_babai.{u} :
    ∃ (c₀ : ℕ) (C₀ C_qp : ℝ) (_ : 1 ≤ c₀) (_ : 0 < C₀) (_ : 0 < C_qp)
      (C_field C_vert C_enc : ℕ)
      (d : (Σ n : ℕ, SimpleGraph (Fin n)) × (Σ n : ℕ, SimpleGraph (Fin n)) → Bool),
      Computability.ComputableInTime PaperLib.Computability.encodeGraphPair Computability.encodeBool
        (fun L ↦ Nat.ceil (Real.rpow 2 (C₀ * (Real.logb 2 L) ^ c₀))) d ∧
      ∀ {k n : ℕ} {F : Type u} [Field F] [Fintype F] [DecidableEq F]
        (_ : 1 ≤ n) (_ : k ≤ n) {C₁ C₂ : LinearCode F (Fin n)} {G₁ G₂ : Matrix (Fin k) (Fin n) F},
        C₁.IsGeneratorMatrix G₁ → LinearIndependent F G₁.row →
        C₂.IsGeneratorMatrix G₂ → LinearIndependent F G₂.row →
        (giReductionStage1 G₁ G₂).ops ≤ C_field * n ^ 3 ∧
        (∀ r : GIReductionResult,
          (giReductionStage1 G₁ G₂).outcome = .done r → giReductionAlg G₁ G₂ = r) ∧
        (∀ Pi₁ Pi₂ : Matrix (Fin n) (Fin n) F,
          (giReductionStage1 G₁ G₂).outcome = .query Pi₁ Pi₂ →
            let B := Nat.clog 2 (Fintype.card F)
            let L := (PaperLib.Computability.encodeGraphPair
              (toFinSimpleGraph Pi₁, toFinSimpleGraph Pi₂)).length
            IsGIReducible C₁ ∧ IsGIReducible C₂ ∧
            (d (toFinSimpleGraph Pi₁, toFinSimpleGraph Pi₂) = true ↔
              IsPermutationEquivalent C₁ C₂) ∧
            giReductionAlg G₁ G₂ =
              (if d (toFinSimpleGraph Pi₁, toFinSimpleGraph Pi₂) then .equiv else .notEquiv) ∧
            (toFinSimpleGraph Pi₁).1 ≤ C_vert * n ^ 2 * B ∧
            (toFinSimpleGraph Pi₂).1 ≤ C_vert * n ^ 2 * B ∧
            L ≤ C_enc * (n ^ 2 * B) ^ 2 ∧
            Real.rpow 2 (C₀ * (Real.logb 2 L) ^ c₀) ≤
              Real.rpow 2 (C_qp * (Real.logb 2 (max 2 (n * B))) ^ c₀) ∧
            Nat.ceil (Real.rpow 2 (C₀ * (Real.logb 2 L) ^ c₀)) ≤
              Nat.ceil (Real.rpow 2 (C_qp * (Real.logb 2 (max 2 (n * B))) ^ c₀))) := by
  obtain ⟨c₀, C₀, hc₀, hC₀, d, hd_dec, hd_time⟩ :=
    PaperLib.Computability.babai_graphIso_quasiPolyTime
  refine ⟨c₀, C₀, C₀ * (17 : ℝ) ^ c₀, hc₀, hC₀, by positivity, 52, 15, 1350, d, hd_time, ?_⟩
  intro k n F _ _ _ hn hkn C₁ C₂ G₁ G₂ hG₁ hli₁ hG₂ hli₂
  obtain ⟨hdone, hquery⟩ := giReductionStage1_eq_giReductionAlg hG₁ hli₁ hG₂ hli₂
  refine ⟨giReductionStage1_ops_le hkn G₁ G₂, hdone, fun Pi₁ Pi₂ hq ↦ ?_⟩
  dsimp only; obtain ⟨hGI₁, hGI₂, hiso, halg⟩ := hquery Pi₁ Pi₂ hq
  have hd_iff : d (toFinSimpleGraph Pi₁, toFinSimpleGraph Pi₂) = true ↔
      IsPermutationEquivalent C₁ C₂ := by
    rw [← hd_dec, toFinSimpleGraph_mem_graphIsoLanguage_iff hn, hiso]
  have halg' : giReductionAlg G₁ G₂ =
      if d (toFinSimpleGraph Pi₁, toFinSimpleGraph Pi₂) then .equiv else .notEquiv := by
    rw [halg]; by_cases h : IsGraphIso Pi₁ Pi₂
    · simp [h, hd_iff.mpr (hiso.mp h)]
    · simp [h, mt (fun ht ↦ hiso.mpr (hd_iff.mp ht)) h]
  let B := Nat.clog 2 (Fintype.card F); let N := Fintype.card (GadgetVertex n B)
  let L := (PaperLib.Computability.encodeGraphPair
    (toFinSimpleGraph Pi₁, toFinSimpleGraph Pi₂)).length
  have hB : 1 ≤ B := Nat.clog_pos (by decide) Fintype.one_lt_card
  have hN : N ≤ 15 * n ^ 2 * B := card_gadgetVertex_le hn hB
  have hL_le : L ≤ 1350 * (n ^ 2 * B) ^ 2 := by
    have hL_eq : L = (N + 1 + N * N) + (N + 1 + N * N) :=
      PaperLib.Computability.length_encodeGraphPair (toFinSimpleGraph Pi₁, toFinSimpleGraph Pi₂)
    rw [hL_eq]; nlinarith [show 1 ≤ 15 * n ^ 2 * B by nlinarith,
      show N ≤ (15 * n ^ 2 * B) ^ 2 by nlinarith]
  let M := max 2 (n * B)
  have hLM : L ≤ M ^ 17 := by
    have h1350 : 1350 ≤ M ^ 11 :=
      (by norm_num : 1350 ≤ 2 ^ 11).trans (Nat.pow_le_pow_left (le_max_left 2 _) 11)
    have hnb6 : (n ^ 2 * B) ^ 2 ≤ M ^ 6 := (by ring : (n ^ 2 * B) ^ 2 = n ^ 4 * B ^ 2).trans_le
      ((Nat.mul_le_mul (Nat.pow_le_pow_left ((Nat.le_mul_of_pos_right n hB).trans
        (le_max_right 2 _)) 4) (Nat.pow_le_pow_left ((Nat.le_mul_of_pos_left B hn).trans
        (le_max_right 2 _)) 2)).trans_eq (by ring))
    exact hL_le.trans ((Nat.mul_le_mul h1350 hnb6).trans_eq (by ring))
  have hL_pos : (0 : ℝ) < (L : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2)
      (PaperLib.Computability.two_le_length_encodeGraphPair
        (toFinSimpleGraph Pi₁, toFinSimpleGraph Pi₂))
  have hlog_nn : 0 ≤ Real.logb 2 (L : ℝ) :=
    le_trans zero_le_one (PaperLib.Computability.one_le_logb_two_length_encodeGraphPair _)
  have hLM_r : (L : ℝ) ≤ (M : ℝ) ^ 17 := by exact_mod_cast hLM
  have hlog_le : Real.logb 2 (L : ℝ) ≤ 17 * Real.logb 2 (M : ℝ) :=
    (Real.logb_le_logb_of_le (by norm_num) hL_pos hLM_r).trans_eq (by rw [Real.logb_pow]; norm_num)
  have hrpow_le : Real.rpow 2 (C₀ * (Real.logb 2 (L : ℝ)) ^ c₀) ≤
      Real.rpow 2 ((C₀ * (17 : ℝ) ^ c₀) * (Real.logb 2 (M : ℝ)) ^ c₀) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) ((mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ hlog_nn hlog_le c₀).trans_eq (mul_pow _ _ _)) hC₀.le).trans_eq (by ring))
  rw [show (M : ℝ) = max (2 : ℝ) ((n : ℝ) * (B : ℝ)) by simp [M, Nat.cast_max]] at hrpow_le
  exact ⟨hGI₁, hGI₂, hd_iff, halg', hN, hN, hL_le, hrpow_le, Nat.ceil_mono hrpow_le⟩

/-- Concrete non-vacuity witness for `giReductionStage1` and the simple-graph gadget on `[4, 2]₃`
codes over `ZMod 3`: Stage 1 issues a `.query` on two `4 × 4` matrices using at most `52 * 4 ^ 3`
field ops, and `toFinSimpleGraph` encodes them into `PaperLib.Computability.graphIsoLanguage`
with at most `15 * 16 * 2` vertices. -/
theorem giReduction_stage1_witness_zmod3 :
    let G₁ : Matrix (Fin 2) (Fin 4) (ZMod 3) := !![1, 1, 0, 0; 0, 1, 1, 0]
    let G₂ : Matrix (Fin 2) (Fin 4) (ZMod 3) := !![1, 1, 0, 0; 1, 0, 1, 0]
    (giReductionStage1 G₁ G₂).ops ≤ 52 * 4 ^ 3 ∧
      ∃ Pi₁ Pi₂ : Matrix (Fin 4) (Fin 4) (ZMod 3),
        (giReductionStage1 G₁ G₂).outcome = .query Pi₁ Pi₂ ∧
        IsGraphIso Pi₁ Pi₂ ∧
        (toFinSimpleGraph Pi₁, toFinSimpleGraph Pi₂) ∈ PaperLib.Computability.graphIsoLanguage ∧
        (toFinSimpleGraph Pi₁).1 ≤ 15 * 16 * 2 ∧
        (toFinSimpleGraph Pi₂).1 ≤ 15 * 16 * 2 := by
  intro G₁ G₂
  obtain ⟨hG₁, hli₁, hG₂, hli₂, -, -, -, -, -, -, heq, halg⟩ := giReductionAlg_equiv_witness_zmod3
  obtain ⟨hdone, hquery⟩ := giReductionStage1_eq_giReductionAlg hG₁ hli₁ hG₂ hli₂
  refine ⟨giReductionStage1_ops_le (by decide : 2 ≤ 4) G₁ G₂, ?_⟩
  rcases hres : (giReductionStage1 G₁ G₂).outcome with r | ⟨Pi₁, Pi₂⟩
  · exfalso; have hne := halg.symm.trans (hdone r hres)
    dsimp only [giReductionStage1] at hres; split_ifs at hres <;> cases hres <;> cases hne
  · obtain ⟨-, -, hiso, -⟩ := hquery Pi₁ Pi₂ hres
    have hgi : IsGraphIso Pi₁ Pi₂ := hiso.mpr heq
    have hN : (toFinSimpleGraph Pi₁).1 ≤ 15 * 16 * 2 := by
      dsimp only [toFinSimpleGraph]
      rw [show Nat.clog 2 (Fintype.card (ZMod 3)) = 2 by rw [ZMod.card]; decide]
      exact (card_gadgetVertex_le (n := 4) (B := 2) (by decide) (by decide)).trans_eq (by decide)
    exact ⟨Pi₁, Pi₂, rfl, hgi,
      (toFinSimpleGraph_mem_graphIsoLanguage_iff (by decide : 1 ≤ 4) Pi₁ Pi₂).mpr hgi, hN, hN⟩

end QuasipolynomialComplexity

end Papers.arxiv_2605_23120
