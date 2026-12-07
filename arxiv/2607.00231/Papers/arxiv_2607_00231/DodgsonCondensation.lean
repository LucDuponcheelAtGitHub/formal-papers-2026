module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roozbeh Gharakhloo, Nicholas S. Witte, "The
   $2j-k$ and $j-2k$ Bi-orthogonal Polynomials on the Unit Circle: Further Properties and
   Riemann-Hilbert Characterizations", arXiv:2607.00231, https://arxiv.org/abs/2607.00231.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Determinant.Condensation
public import Papers.arxiv_2607_00231.SlantedMoments

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Dodgson Condensation and Slanted Moment Determinant Identities

General single-index and two-index minor removal (`matrixMinor1`, `matrixMinor2`), the Dodgson
condensation (Desnanot--Jacobi) identity for arbitrary row/column deletions over any commutative
ring, and determinant Dodgson identities for the $2j-k$ and $j-2k$ slanted moment matrices and
bordered determinant $\overset{\circ}{D}_n^{(r)}$, following Gharakhloo and Witte
(`arXiv:2607.00231v1`).

## Main declarations

* `matrixMinor1`, `matrixMinor2`: matrix minors removing one or two ordered rows and columns.
* `dodgson_condensation`: general Dodgson condensation identity Eq. (20).
* `detD_dodgson`, `detD_dodgson_corner`, `detD_dodgson_r_add_two`, `detD_dodgson_shift_one`,
  `detE_dodgson`: slanted moment determinant Dodgson identities.
* `circDetD_dodgson_identity`, `circDetD_dodgson_identity_add_two`: Dodgson identity
  Eq. (284) for the bordered determinant $\overset{\circ}{D}_n^{(r)}$.
* `detD_delta_add_eta_ratio`, `detD_mixed_shift_ratio`, `section8_fiveTerm_eq_circDetD_ratio`,
  `section8_fiveTerm_eq_zero`, `section8_sixTerm_eq_zero`: rational recurrence and Section 8
  Dodgson simplifications over a field.

## Source correspondence

* Section 1 Eq. (20): `matrixMinor1`, `matrixMinor2`, `dodgson_condensation`.
* Section 2 Eqs. (63)–(65) and `[GW] (6.35)`:
  `detD_dodgson_corner`, `detD_delta_add_eta_ratio`.
* Section 8 bordered determinant and intermediate Dodgson reductions: `circDetD_dodgson_identity`,
  `section8_fiveTerm_eq_circDetD_ratio`, `section8_fiveTerm_eq_zero`,
  `section8_sixTerm_eq_circDetD_ratio`, `section8_sixTerm_eq_zero`.
-/

public section

namespace Papers.arxiv_2607_00231

/-! ### General Matrix Minors and Dodgson Condensation -/

section MinorDefs

variable {R : Type*}

/-- Minor of an `(n + 1) × (n + 1)` matrix obtained by deleting row `j` and column `k`. -/
def matrixMinor1 {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (j k : Fin (n + 1)) :
    Matrix (Fin n) (Fin n) R :=
  M.submatrix j.succAbove k.succAbove

/-- Definitional formula for `matrixMinor1`. -/
theorem matrixMinor1_def {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (j k : Fin (n + 1)) :
    matrixMinor1 M j k = M.submatrix j.succAbove k.succAbove := by
  unfold matrixMinor1; rfl

/-- Entrywise evaluation of `matrixMinor1`. -/
@[simp, grind =] theorem matrixMinor1_apply {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (j k : Fin (n + 1)) (a b : Fin n) :
    matrixMinor1 M j k a b = M (j.succAbove a) (k.succAbove b) := by
  unfold matrixMinor1; rfl

/-- Transpose of `matrixMinor1`. -/
theorem matrixMinor1_transpose {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (j k : Fin (n + 1)) :
    (matrixMinor1 M j k).transpose = matrixMinor1 M.transpose k j := by
  ext a b; simp

/-- Minor of an `(m + 2) × (m + 2)` matrix obtained by deleting rows `j₁ < j₂` and columns
`k₁ < k₂` in order. -/
def matrixMinor2 {m : ℕ} (M : Matrix (Fin (m + 2)) (Fin (m + 2)) R)
    (j₁ j₂ k₁ k₂ : Fin (m + 2)) (hj : j₁ < j₂) (hk : k₁ < k₂) : Matrix (Fin m) (Fin m) R :=
  M.submatrix
    (j₂.succAbove ∘ (⟨j₁.val, by omega⟩ : Fin (m + 1)).succAbove)
    (k₂.succAbove ∘ (⟨k₁.val, by omega⟩ : Fin (m + 1)).succAbove)

/-- Definitional formula for `matrixMinor2`. -/
theorem matrixMinor2_def {m : ℕ} (M : Matrix (Fin (m + 2)) (Fin (m + 2)) R)
    (j₁ j₂ k₁ k₂ : Fin (m + 2)) (hj : j₁ < j₂) (hk : k₁ < k₂) :
    matrixMinor2 M j₁ j₂ k₁ k₂ hj hk =
      M.submatrix
        (j₂.succAbove ∘ (⟨j₁.val, by omega⟩ : Fin (m + 1)).succAbove)
        (k₂.succAbove ∘ (⟨k₁.val, by omega⟩ : Fin (m + 1)).succAbove) := by
  unfold matrixMinor2; rfl

/-- Entrywise evaluation of `matrixMinor2`. -/
@[simp, grind =] theorem matrixMinor2_apply {m : ℕ}
    (M : Matrix (Fin (m + 2)) (Fin (m + 2)) R) (j₁ j₂ k₁ k₂ : Fin (m + 2))
    (hj : j₁ < j₂) (hk : k₁ < k₂) (a b : Fin m) :
    matrixMinor2 M j₁ j₂ k₁ k₂ hj hk a b =
      M (j₂.succAbove ((⟨j₁.val, by omega⟩ : Fin (m + 1)).succAbove a))
        (k₂.succAbove ((⟨k₁.val, by omega⟩ : Fin (m + 1)).succAbove b)) := by
  unfold matrixMinor2; rfl

/-- Transpose of `matrixMinor2`. -/
theorem matrixMinor2_transpose {m : ℕ} (M : Matrix (Fin (m + 2)) (Fin (m + 2)) R)
    (j₁ j₂ k₁ k₂ : Fin (m + 2)) (hj : j₁ < j₂) (hk : k₁ < k₂) :
    (matrixMinor2 M j₁ j₂ k₁ k₂ hj hk).transpose =
      matrixMinor2 M.transpose k₁ k₂ j₁ j₂ hk hj := by
  ext a b; simp

/-- Deleting row/column `0` and `Fin.last (m + 1)` recovers `Matrix.interiorCore`. -/
theorem matrixMinor2_zero_last {m : ℕ} (M : Matrix (Fin (m + 2)) (Fin (m + 2)) R) :
    matrixMinor2 M 0 (Fin.last (m + 1)) 0 (Fin.last (m + 1))
        (Fin.lt_def.mpr (Nat.zero_lt_succ _)) (Fin.lt_def.mpr (Nat.zero_lt_succ _)) =
      Matrix.interiorCore M := by
  ext a b
  simp [Matrix.interiorCore_apply]

end MinorDefs

section GeneralDodgson

variable {R : Type*} [CommRing R]

private lemma det_submatrix_perm {n : ℕ} (N : Matrix (Fin n) (Fin n) R)
    (α β : Equiv.Perm (Fin n)) :
    (N.submatrix α β).det =
      ((Equiv.Perm.sign α : ℤ) : R) * ((Equiv.Perm.sign β : ℤ) : R) * N.det := by
  have h : N.submatrix α β = (N.submatrix α id).submatrix id β := rfl
  rw [h, Matrix.det_permute', Matrix.det_permute]
  ring

private def twoCornerPerm {m : ℕ} (j₁ j₂ : Fin (m + 2)) : Equiv.Perm (Fin (m + 2)) :=
  Fin.cycleIcc j₂ (Fin.last (m + 1)) * j₁.cycleRange.symm

private lemma cycleRange_symm_castSucc {m : ℕ} {j₁ j₂ : Fin (m + 2)} (hj : j₁ < j₂)
    (x : Fin (m + 1)) :
    j₁.cycleRange.symm x.castSucc =
      ((⟨j₁.val, by omega⟩ : Fin (m + 1)).cycleRange.symm x).castSucc := by
  cases x using Fin.cases with
  | zero => ext; simp
  | succ i =>
    change j₁.cycleRange.symm i.castSucc.succ = _
    rw [Fin.cycleRange_symm_succ, Fin.cycleRange_symm_succ]
    ext; simp only [Fin.succAbove, Fin.val_castSucc]
    split_ifs with h1 h2 h2 <;> try rfl
    · exact absurd (Fin.lt_def.mp h1) (not_lt.mpr (Fin.le_def.mp (not_lt.mp h2)))
    · exact absurd (Fin.lt_def.mp h2) (not_lt.mpr (Fin.le_def.mp (not_lt.mp h1)))

private lemma twoCornerPerm_last_succAbove {m : ℕ} {j₁ j₂ : Fin (m + 2)} (hj : j₁ < j₂)
    (x : Fin (m + 1)) :
    twoCornerPerm j₁ j₂ ((Fin.last (m + 1)).succAbove x) =
      j₂.succAbove ((⟨j₁.val, by omega⟩ : Fin (m + 1)).cycleRange.symm x) := by
  simp only [twoCornerPerm, Equiv.Perm.mul_apply, Fin.succAbove_last]
  rw [cycleRange_symm_castSucc hj]
  simpa using congrFun (Fin.cycleIcc_comp_succAbove j₂ (Fin.last (m + 1)) (Fin.le_last j₂))
    ((⟨j₁.val, by omega⟩ : Fin (m + 1)).cycleRange.symm x)

private lemma cycleIcc_succAbove {m : ℕ} {j₁ j₂ : Fin (m + 2)} (hj : j₁ < j₂)
    (x : Fin (m + 1)) :
    Fin.cycleIcc j₂ (Fin.last (m + 1)) (j₁.succAbove x) =
      j₁.succAbove (Fin.cycleIcc ⟨j₂.val - 1, by omega⟩ (Fin.last m) x) := by
  have hjv : j₁.val < j₂.val := Fin.lt_def.mp hj
  let j₂' : Fin (m + 1) := ⟨j₂.val - 1, by omega⟩
  rcases lt_or_ge x j₂' with hlt | hge
  · have hltv : x.val < j₂.val - 1 := Fin.lt_def.mp hlt
    have hlt2 : j₁.succAbove x < j₂ := by
      simp only [Fin.succAbove]
      split_ifs with h
      · exact Fin.lt_def.mpr (by have := Fin.lt_def.mp h; omega)
      · exact Fin.lt_def.mpr (by simp only [Fin.val_succ]; omega)
    rw [Fin.cycleIcc_of_lt hlt, Fin.cycleIcc_of_lt hlt2]
  · have hgev : j₂.val - 1 ≤ x.val := Fin.le_def.mp hge
    rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega)),
      Fin.cycleIcc_of_le_of_le (Fin.le_def.mpr (by simp; omega)) (Fin.le_last _),
      Fin.cycleIcc_of_le_of_le hge (Fin.le_last _)]
    by_cases hx : x = Fin.last m
    · subst hx; simp only [↓reduceIte]
      rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp [j₂']; omega))]
      ext; simp [j₂']; omega
    · have hxlt : x < Fin.last m := lt_of_le_of_ne (Fin.le_last x) hx
      have hxs : x.succ ≠ Fin.last (m + 1) := fun h ↦
        hx (Fin.ext (by simpa using congrArg Fin.val h))
      have hxsl : x.succ < Fin.last (m + 1) := lt_of_le_of_ne (Fin.le_last _) hxs
      simp only [hx, ↓reduceIte, ite_eq_right_iff.mpr (fun h ↦ absurd h hxs)]
      rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by
        rw [Fin.val_castSucc, Fin.val_add_one_of_lt hxlt]; omega))]
      ext; simp [Fin.val_add_one_of_lt hxlt, Fin.val_add_one_of_lt hxsl]

private lemma twoCornerPerm_zero_succAbove {m : ℕ} {j₁ j₂ : Fin (m + 2)} (hj : j₁ < j₂)
    (x : Fin (m + 1)) :
    twoCornerPerm j₁ j₂ ((0 : Fin (m + 2)).succAbove x) =
      j₁.succAbove (Fin.cycleIcc ⟨j₂.val - 1, by omega⟩ (Fin.last m) x) := by
  simp only [twoCornerPerm, Equiv.Perm.mul_apply, Fin.zero_succAbove, Fin.cycleRange_symm_succ]
  exact cycleIcc_succAbove hj x

private lemma twoCornerPerm_interior {m : ℕ} {j₁ j₂ : Fin (m + 2)} (hj : j₁ < j₂) (i : Fin m) :
    twoCornerPerm j₁ j₂ i.castSucc.succ =
      j₂.succAbove ((⟨j₁.val, by omega⟩ : Fin (m + 1)).succAbove i) := by
  have hi : i.castSucc.succ = (Fin.last (m + 1)).succAbove i.succ := by ext; simp
  rw [hi, twoCornerPerm_last_succAbove hj, Fin.cycleRange_symm_succ]

private lemma sign_twoCornerPerm {m : ℕ} {j₁ j₂ : Fin (m + 2)} (hj : j₁ < j₂) :
    Equiv.Perm.sign (twoCornerPerm j₁ j₂) =
      Equiv.Perm.sign (Fin.cycleIcc (⟨j₂.val - 1, by omega⟩ : Fin (m + 1)) (Fin.last m)) *
        Equiv.Perm.sign ((⟨j₁.val, by omega⟩ : Fin (m + 1)).cycleRange.symm) := by
  have hjv : j₁.val < j₂.val := Fin.lt_def.mp hj
  rw [twoCornerPerm, Equiv.Perm.sign_mul, ← Equiv.Perm.inv_def, Equiv.Perm.sign_inv,
    ← Equiv.Perm.inv_def, Equiv.Perm.sign_inv,
    Fin.sign_cycleIcc_of_le (Fin.le_last _), Fin.sign_cycleIcc_of_le (Fin.le_last _),
    Fin.sign_cycleRange, Fin.sign_cycleRange,
    show (Fin.last (m + 1) : ℕ) - j₂.val =
      (Fin.last m : ℕ) - (⟨j₂.val - 1, by omega⟩ : Fin (m + 1)).val by simp; omega]

/-- **Dodgson condensation identity** (Eq. (20)): for any `(m + 2) × (m + 2)` matrix
`M` over a commutative ring and ordered row/column pairs `j₁ < j₂`, `k₁ < k₂`,
`M.det * det(M{j₁, j₂; k₁, k₂}) = det(M{j₁; k₁}) * det(M{j₂; k₂}) - det(M{j₁; k₂}) *
det(M{j₂; k₁})`. -/
theorem dodgson_condensation {m : ℕ} (M : Matrix (Fin (m + 2)) (Fin (m + 2)) R)
    (j₁ j₂ k₁ k₂ : Fin (m + 2)) (hj : j₁ < j₂) (hk : k₁ < k₂) :
    M.det * (matrixMinor2 M j₁ j₂ k₁ k₂ hj hk).det =
      (matrixMinor1 M j₁ k₁).det * (matrixMinor1 M j₂ k₂).det -
        (matrixMinor1 M j₁ k₂).det * (matrixMinor1 M j₂ k₁).det := by
  let σ : Equiv.Perm (Fin (m + 2)) := twoCornerPerm j₁ j₂
  let τ : Equiv.Perm (Fin (m + 2)) := twoCornerPerm k₁ k₂
  let σ₀ : Equiv.Perm (Fin (m + 1)) := Fin.cycleIcc ⟨j₂.val - 1, by omega⟩ (Fin.last m)
  let σ₁ : Equiv.Perm (Fin (m + 1)) := (⟨j₁.val, by omega⟩ : Fin (m + 1)).cycleRange.symm
  let τ₀ : Equiv.Perm (Fin (m + 1)) := Fin.cycleIcc ⟨k₂.val - 1, by omega⟩ (Fin.last m)
  let τ₁ : Equiv.Perm (Fin (m + 1)) := (⟨k₁.val, by omega⟩ : Fin (m + 1)).cycleRange.symm
  let A : Matrix (Fin (m + 2)) (Fin (m + 2)) R := M.submatrix σ τ
  have hdj := Matrix.det_interiorCore_mul_det A
  have hcore : Matrix.interiorCore A = matrixMinor2 M j₁ j₂ k₁ k₂ hj hk := by
    ext a b; simp only [Matrix.interiorCore_apply, A, Matrix.submatrix_apply, matrixMinor2_apply]
    rw [show σ a.castSucc.succ = _ from twoCornerPerm_interior hj a,
      show τ b.castSucc.succ = _ from twoCornerPerm_interior hk b]
  have hll : A.submatrix (Fin.last (m + 1)).succAbove (Fin.last (m + 1)).succAbove =
      (matrixMinor1 M j₂ k₂).submatrix σ₁ τ₁ := by
    ext a b; simp only [A, Matrix.submatrix_apply, matrixMinor1_apply]
    rw [show σ _ = _ from twoCornerPerm_last_succAbove hj a,
      show τ _ = _ from twoCornerPerm_last_succAbove hk b]
  have hzz : A.submatrix (0 : Fin (m + 2)).succAbove (0 : Fin (m + 2)).succAbove =
      (matrixMinor1 M j₁ k₁).submatrix σ₀ τ₀ := by
    ext a b; simp only [A, Matrix.submatrix_apply, matrixMinor1_apply]
    rw [show σ _ = _ from twoCornerPerm_zero_succAbove hj a,
      show τ _ = _ from twoCornerPerm_zero_succAbove hk b]
  have hlz : A.submatrix (Fin.last (m + 1)).succAbove (0 : Fin (m + 2)).succAbove =
      (matrixMinor1 M j₂ k₁).submatrix σ₁ τ₀ := by
    ext a b; simp only [A, Matrix.submatrix_apply, matrixMinor1_apply]
    rw [show σ _ = _ from twoCornerPerm_last_succAbove hj a,
      show τ _ = _ from twoCornerPerm_zero_succAbove hk b]
  have hzl : A.submatrix (0 : Fin (m + 2)).succAbove (Fin.last (m + 1)).succAbove =
      (matrixMinor1 M j₁ k₂).submatrix σ₀ τ₁ := by
    ext a b; simp only [A, Matrix.submatrix_apply, matrixMinor1_apply]
    rw [show σ _ = _ from twoCornerPerm_zero_succAbove hj a,
      show τ _ = _ from twoCornerPerm_last_succAbove hk b]
  rw [hcore, show A.det = _ from det_submatrix_perm M σ τ, hll, hzz, hlz, hzl,
    det_submatrix_perm _ σ₁ τ₁, det_submatrix_perm _ σ₀ τ₀,
    det_submatrix_perm _ σ₁ τ₀, det_submatrix_perm _ σ₀ τ₁] at hdj
  set u : ℤˣ := Equiv.Perm.sign σ * Equiv.Perm.sign τ
  have hu : ((u : ℤ) : R) = ((Equiv.Perm.sign σ : ℤ) : R) * ((Equiv.Perm.sign τ : ℤ) : R) := by
    simp [u]
  have hστ : ((u : ℤ) : R) = ((Equiv.Perm.sign σ₀ : ℤ) : R) * ((Equiv.Perm.sign σ₁ : ℤ) : R) *
      (((Equiv.Perm.sign τ₀ : ℤ) : R) * ((Equiv.Perm.sign τ₁ : ℤ) : R)) := by
    simp only [u, σ, τ, sign_twoCornerPerm hj, sign_twoCornerPerm hk, Units.val_mul, Int.cast_mul]
    rfl
  have hsq : ((u : ℤ) : R) ^ 2 = 1 := by
    rcases Int.units_eq_one_or u with h | h <;> simp [h]
  have hdj' : ((u : ℤ) : R) * (M.det * (matrixMinor2 M j₁ j₂ k₁ k₂ hj hk).det) =
      ((u : ℤ) : R) * ((matrixMinor1 M j₁ k₁).det * (matrixMinor1 M j₂ k₂).det -
        (matrixMinor1 M j₁ k₂).det * (matrixMinor1 M j₂ k₁).det) := by
    linear_combination hdj +
      M.det * (matrixMinor2 M j₁ j₂ k₁ k₂ hj hk).det * hu -
      ((matrixMinor1 M j₁ k₁).det * (matrixMinor1 M j₂ k₂).det -
        (matrixMinor1 M j₁ k₂).det * (matrixMinor1 M j₂ k₁).det) * hστ
  linear_combination ((u : ℤ) : R) * hdj' -
    (M.det * (matrixMinor2 M j₁ j₂ k₁ k₂ hj hk).det -
      ((matrixMinor1 M j₁ k₁).det * (matrixMinor1 M j₂ k₂).det -
        (matrixMinor1 M j₁ k₂).det * (matrixMinor1 M j₂ k₁).det)) * hsq

end GeneralDodgson

/-! ### Slanted Moment Determinant Dodgson Identities -/

section SlantedDodgson

variable {R : Type*} [CommRing R]

/-- Base Dodgson condensation identity for `detD` applied to `momentMatD w r (n + 2)`. -/
theorem detD_dodgson (w : ℤ → R) (r : ℤ) (n : ℕ) :
    detD w r (n + 2) * detD w (r + 1) n =
      detD w r (n + 1) * detD w (r + 1) (n + 1) -
        detD w (r - 1) (n + 1) * detD w (r + 2) (n + 1) := by
  have hdj := Matrix.det_interiorCore_mul_det (momentMatD w r (n + 2))
  have hcore : Matrix.interiorCore (momentMatD w r (n + 2)) = momentMatD w (r + 1) n := by
    ext i j; simp; congr 1; ring
  have hll : (momentMatD w r (n + 2)).submatrix (Fin.last (n + 1)).succAbove
      (Fin.last (n + 1)).succAbove = momentMatD w r (n + 1) := by ext i j; simp
  have hzz : (momentMatD w r (n + 2)).submatrix (0 : Fin (n + 2)).succAbove
      (0 : Fin (n + 2)).succAbove = momentMatD w (r + 1) (n + 1) := by
    ext i j; simp; congr 1; ring
  have hlz : (momentMatD w r (n + 2)).submatrix (Fin.last (n + 1)).succAbove
      (0 : Fin (n + 2)).succAbove = momentMatD w (r - 1) (n + 1) := by
    ext i j; simp; congr 1; ring
  have hzl : (momentMatD w r (n + 2)).submatrix (0 : Fin (n + 2)).succAbove
      (Fin.last (n + 1)).succAbove = momentMatD w (r + 2) (n + 1) := by
    ext i j; simp; congr 1; ring
  rw [hcore, hll, hzz, hlz, hzl] at hdj
  simp only [detD_def]; linear_combination hdj

/-- `[GW] (6.35)` / Section 8 corner Dodgson identity for `detD`:
`D_{n+2}^{(r-2)} D_n^{(r-1)} = D_{n+1}^{(r-2)} D_{n+1}^{(r-1)} - D_{n+1}^{(r-3)} D_{n+1}^{(r)}`.
-/
theorem detD_dodgson_corner (w : ℤ → R) (r : ℤ) (n : ℕ) :
    detD w (r - 2) (n + 2) * detD w (r - 1) n =
      detD w (r - 2) (n + 1) * detD w (r - 1) (n + 1) -
        detD w (r - 3) (n + 1) * detD w r (n + 1) := by
  have h := detD_dodgson w (r - 2) n
  rwa [show r - 2 + 1 = r - 1 by ring, show r - 2 - 1 = r - 3 by ring,
    show r - 2 + 2 = r by ring] at h

/-- Shifted Dodgson identity for `detD` at offset `r + 2`. -/
theorem detD_dodgson_r_add_two (w : ℤ → R) (r : ℤ) (n : ℕ) :
    detD w (r + 2) (n + 2) * detD w (r + 3) n =
      detD w (r + 2) (n + 1) * detD w (r + 3) (n + 1) -
        detD w (r + 1) (n + 1) * detD w (r + 4) (n + 1) := by
  have h := detD_dodgson w (r + 2) n
  rwa [show r + 2 + 1 = r + 3 by ring, show r + 2 - 1 = r + 1 by ring,
    show r + 2 + 2 = r + 4 by ring] at h

/-- Shifted Dodgson identity for `detD` at order `n + 1` (`1 ≤ n`):
`D_{n+1}^{(r)} D_{n-1}^{(r+1)} = D_n^{(r+1)} D_n^{(r)} - D_n^{(r+2)} D_n^{(r-1)}`. -/
theorem detD_dodgson_shift_one (w : ℤ → R) (r : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    detD w r (n + 1) * detD w (r + 1) (n - 1) =
      detD w (r + 1) n * detD w r n -
        detD w (r + 2) n * detD w (r - 1) n := by
  rcases Nat.exists_eq_add_of_le' hn with ⟨k, rfl⟩
  have h := detD_dodgson w r k
  simp only [Nat.add_sub_cancel]
  linear_combination h

/-- Subtraction-indexed form of `detD_dodgson_corner` for `2 ≤ n`, matching Section 8:
`D_n^{(r-2)} D_{n-2}^{(r-1)} = D_{n-1}^{(r-2)} D_{n-1}^{(r-1)} - D_{n-1}^{(r-3)} D_{n-1}^{(r)}`.
-/
theorem detD_dodgson_corner_sub (w : ℤ → R) (r : ℤ) {n : ℕ} (hn : 2 ≤ n) :
    detD w (r - 2) n * detD w (r - 1) (n - 2) =
      detD w (r - 2) (n - 1) * detD w (r - 1) (n - 1) -
        detD w (r - 3) (n - 1) * detD w r (n - 1) := by
  rcases Nat.exists_eq_add_of_le' hn with ⟨k, rfl⟩
  simpa [show k + 2 - 1 = k + 1 by omega] using detD_dodgson_corner w r k

/-- Dodgson condensation identity for `detE` via transpose duality `detE_eq_detD_neg`. -/
theorem detE_dodgson (w : ℤ → R) (s : ℤ) (n : ℕ) :
    detE w s (n + 2) * detE w (s - 1) n =
      detE w s (n + 1) * detE w (s - 1) (n + 1) -
        detE w (s + 1) (n + 1) * detE w (s - 2) (n + 1) := by
  simp only [detE_eq_detD_neg]
  have h := detD_dodgson (fun k ↦ w (-k)) (-s) n
  rwa [show -s + 1 = -(s - 1) by ring, show -s - 1 = -(s + 1) by ring,
    show -s + 2 = -(s - 2) by ring] at h

private lemma det_eq_sign_mul_minor_of_last_col {k : ℕ}
    (N : Matrix (Fin (k + 1)) (Fin (k + 1)) R) (a : Fin (k + 1))
    (hcol : ∀ j : Fin (k + 1), N j (Fin.last k) = if j = a then 1 else 0) :
    N.det = (-1 : R) ^ ((a : ℕ) + k) * (matrixMinor1 N a (Fin.last k)).det := by
  rw [Matrix.det_succ_column N (Fin.last k), Finset.sum_eq_single a]
  · simp [hcol a, matrixMinor1_def]
  · intro i _ hi; simp [hcol i, hi]
  · intro ha; exact absurd (Finset.mem_univ a) ha

private lemma succAbove_one_zero {m : ℕ} :
    ((1 : Fin (m + 2)).succAbove 0 : ℕ) = 0 := by
  rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simp))]; rfl

private lemma succAbove_one_of_ne_zero {m : ℕ} {a : Fin (m + 1)} (ha : (a : ℕ) ≠ 0) :
    ((1 : Fin (m + 2)).succAbove a : ℕ) = (a : ℕ) + 1 := by
  rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega)), Fin.val_succ]

private lemma succAbove_k1_castSucc {n : ℕ} (b : Fin (n + 1)) :
    ((⟨n + 1, by omega⟩ : Fin (n + 3)).succAbove b.castSucc : ℕ) = b := by
  rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simp; omega)),
    Fin.val_castSucc, Fin.val_castSucc]

private lemma succAbove_k1_last {n : ℕ} :
    ((⟨n + 1, by omega⟩ : Fin (n + 3)).succAbove (Fin.last (n + 1)) : ℕ) = n + 2 := by
  rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp)), Fin.val_succ, Fin.val_last]

private def circBordMat (w : ℤ → R) (r : ℤ) (k : ℕ) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) R :=
  Matrix.of fun j c ↦
    if (c : ℕ) < k then w (2 * (j : ℤ) - (c : ℤ) + (r - 4))
    else if (j : ℕ) = 1 then 1 else 0

private lemma det_circBordMat (w : ℤ → R) (r : ℤ) (m : ℕ) :
    (circBordMat w r (m + 1)).det = (-1 : R) ^ (1 + (m + 1)) * circDetD w r (m + 1) := by
  have hcol : ∀ j : Fin (m + 2), circBordMat w r (m + 1) j (Fin.last (m + 1)) =
      if j = (1 : Fin (m + 2)) then 1 else 0 := fun j ↦ by
    simp only [circBordMat, Matrix.of_apply, Fin.val_last, lt_self_iff_false, ↓reduceIte,
      Fin.ext_iff, Fin.val_one]
  rw [det_eq_sign_mul_minor_of_last_col (circBordMat w r (m + 1)) 1 hcol, circDetD_def]
  simp only [Fin.val_one]; congr 2; ext a b
  simp only [matrixMinor1_apply, circBordMat, Matrix.of_apply, Fin.succAbove_last,
    Fin.val_castSucc, b.isLt, ↓reduceIte, circMatD_apply]
  by_cases ha : (a : ℕ) = 0
  · obtain rfl : a = 0 := Fin.ext ha
    simp only [Fin.val_zero, ↓reduceIte, succAbove_one_zero, Int.ofNat_zero, mul_zero, zero_sub]
    congr 1; ring
  · simp only [ha, ↓reduceIte, succAbove_one_of_ne_zero ha, Nat.cast_add, Nat.cast_one]
    congr 1; ring

/-- Bordered determinant Dodgson identity Eq. (284) at order `n + 2`:
`\overset{\circ}{D}_{n+2}^{(r)} D_{n+1}^{(r-2)} - \overset{\circ}{D}_{n+1}^{(r)}
D_{n+2}^{(r-2)} - D_{n+2}^{(r-4)} D_{n+1}^{(r)} = 0`. -/
theorem circDetD_dodgson_identity_add_two (w : ℤ → R) (r : ℤ) (n : ℕ) :
    circDetD w r (n + 2) * detD w (r - 2) (n + 1) -
      circDetD w r (n + 1) * detD w (r - 2) (n + 2) -
      detD w (r - 4) (n + 2) * detD w r (n + 1) = 0 := by
  let M : Matrix (Fin (n + 3)) (Fin (n + 3)) R := circBordMat w r (n + 2)
  let j₁ : Fin (n + 3) := 0
  let j₂ : Fin (n + 3) := Fin.last (n + 2)
  let k₁ : Fin (n + 3) := ⟨n + 1, by omega⟩
  let k₂ : Fin (n + 3) := Fin.last (n + 2)
  have hj : j₁ < j₂ := Fin.lt_def.mpr (Nat.zero_lt_succ _)
  have hk : k₁ < k₂ := Fin.lt_def.mpr (by simp [k₁, k₂])
  have hcond := dodgson_condensation M j₁ j₂ k₁ k₂ hj hk
  have hM : M.det = (-1 : R) ^ (1 + (n + 2)) * circDetD w r (n + 2) :=
    det_circBordMat w r (n + 1)
  have hMinor2 : (matrixMinor2 M j₁ j₂ k₁ k₂ hj hk).det = detD w (r - 2) (n + 1) := by
    rw [detD_def]; congr 1; ext a b
    have hj0 : ((⟨j₁.val, by omega⟩ : Fin (n + 2)).succAbove a : ℕ) = (a : ℕ) + 1 := by
      have h0 : (⟨j₁.val, by omega⟩ : Fin (n + 2)) = 0 := by ext; simp [j₁]
      rw [h0, Fin.zero_succAbove, Fin.val_succ]
    have hkb : ((⟨n + 1, by omega⟩ : Fin (n + 2)).succAbove b : ℕ) = (b : ℕ) := by
      rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simp; omega)), Fin.val_castSucc]
    simp only [matrixMinor2_apply, j₂, k₁, k₂, Fin.succAbove_last, Fin.val_castSucc,
      M, circBordMat, Matrix.of_apply, hj0, hkb, lt_trans b.isLt (by omega : n + 1 < n + 2),
      ↓reduceIte, momentMatD_apply]
    congr 1; push_cast; ring
  have hM01 : (matrixMinor1 M j₁ k₁).det = (-1 : R) ^ (0 + (n + 1)) * detD w r (n + 1) := by
    let N := matrixMinor1 M j₁ k₁
    have hcol : ∀ j : Fin (n + 2), N j (Fin.last (n + 1)) = if j = 0 then 1 else 0 := fun j ↦ by
      simp only [N, matrixMinor1_apply, j₁, Fin.zero_succAbove, M, circBordMat, Matrix.of_apply,
        k₁, succAbove_k1_last, lt_self_iff_false, ↓reduceIte, Fin.val_succ]
      by_cases hj0 : j = 0 <;> simp [hj0]
    rw [det_eq_sign_mul_minor_of_last_col N 0 hcol, detD_def]; congr 2; ext a b
    simp only [N, matrixMinor1_apply, Fin.zero_succAbove, Fin.succAbove_last, j₁, M,
      circBordMat, Matrix.of_apply, k₁, succAbove_k1_castSucc,
      lt_trans b.isLt (by omega : n + 1 < n + 2), ↓reduceIte, momentMatD_apply, Fin.val_succ,
      Nat.cast_add, Nat.cast_one]
    congr 1; ring
  have hM22 : (matrixMinor1 M j₂ k₂).det = detD w (r - 4) (n + 2) := by
    rw [detD_def]; congr 1; ext a b; simp [j₂, k₂, M, circBordMat]
  have hM02 : (matrixMinor1 M j₁ k₂).det = detD w (r - 2) (n + 2) := by
    rw [detD_def]; congr 1; ext a b
    simp only [matrixMinor1_apply, j₁, k₂, Fin.zero_succAbove, Fin.succAbove_last, M,
      circBordMat, Matrix.of_apply, Fin.val_castSucc, b.isLt, ↓reduceIte, momentMatD_apply,
      Fin.val_succ, Nat.cast_add, Nat.cast_one]
    congr 1; ring
  have hM21 : (matrixMinor1 M j₂ k₁).det = (-1 : R) ^ (1 + (n + 1)) * circDetD w r (n + 1) := by
    have hsub : matrixMinor1 M j₂ k₁ = circBordMat w r (n + 1) := by
      ext a b
      simp only [matrixMinor1_apply, j₂, Fin.succAbove_last, Fin.val_castSucc, M, circBordMat,
        Matrix.of_apply]
      by_cases hb : (b : ℕ) < n + 1
      · have hkb : (k₁.succAbove b : ℕ) = (b : ℕ) := by
          rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simp [k₁]; omega)),
            Fin.val_castSucc]
        simp [hb, hkb, lt_trans hb (by omega : n + 1 < n + 2)]
      · obtain rfl : b = Fin.last (n + 1) := by ext; simp; omega
        simp [k₁, succAbove_k1_last]
    rw [hsub, det_circBordMat]
  rw [hM, hMinor2, hM01, hM22, hM02, hM21] at hcond
  have hsq : (-1 : R) ^ (n + 3) * (-1 : R) ^ (n + 3) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have h1 : (-1 : R) ^ (n + 3) * (-1 : R) ^ (1 + (n + 2)) = 1 := by
    simpa [show 1 + (n + 2) = n + 3 by omega] using hsq
  have h2 : (-1 : R) ^ (n + 3) * (-1 : R) ^ (0 + (n + 1)) = 1 := by
    rw [← pow_add, show n + 3 + (0 + (n + 1)) = 2 * (n + 2) by omega,
      pow_mul, neg_one_sq, one_pow]
  have h3 : (-1 : R) ^ (n + 3) * (-1 : R) ^ (1 + (n + 1)) = -1 := by
    rw [← pow_add, show n + 3 + (1 + (n + 1)) = 2 * (n + 2) + 1 by omega,
      pow_add, pow_mul, neg_one_sq, one_pow]; ring
  linear_combination (-1 : R) ^ (n + 3) * hcond -
    circDetD w r (n + 2) * detD w (r - 2) (n + 1) * h1 +
    detD w r (n + 1) * detD w (r - 4) (n + 2) * h2 -
    detD w (r - 2) (n + 2) * circDetD w r (n + 1) * h3

/-- Bordered determinant Dodgson identity Eq. (284) (`GW2.tex:4567, 4599`) for `2 ≤ n`:
`\overset{\circ}{D}_n^{(r)} D_{n-1}^{(r-2)} - \overset{\circ}{D}_{n-1}^{(r)} D_n^{(r-2)} -
D_n^{(r-4)} D_{n-1}^{(r)} = 0`. -/
theorem circDetD_dodgson_identity (w : ℤ → R) (r : ℤ) {n : ℕ} (hn : 2 ≤ n) :
    circDetD w r n * detD w (r - 2) (n - 1) -
      circDetD w r (n - 1) * detD w (r - 2) n -
      detD w (r - 4) n * detD w r (n - 1) = 0 := by
  rcases Nat.exists_eq_add_of_le' hn with ⟨k, rfl⟩
  simpa [show k + 2 - 1 = k + 1 by omega] using circDetD_dodgson_identity_add_two w r k

/-- Sharpness of `2 ≤ n` in `circDetD_dodgson_identity`: at `n = 1` the three-term expression
evaluates to `-w (r - 2)`. -/
theorem circDetD_dodgson_identity_one (w : ℤ → R) (r : ℤ) :
    circDetD w r 1 * detD w (r - 2) 0 -
      circDetD w r 0 * detD w (r - 2) 1 -
      detD w (r - 4) 1 * detD w r 0 = -w (r - 2) := by
  simp only [circDetD_one, detD_zero, circDetD_zero, detD_one]
  ring

end SlantedDodgson

/-! ### Field-Level Dodgson Ratio Simplifications -/

section FieldSimplifications

variable {K : Type*} [Field K]

/-- Section 2 Eqs. (63)--(65) determinant-ratio
simplification via `detD_dodgson_corner`. -/
theorem detD_delta_add_eta_ratio (w : ℤ → K) (r : ℤ) (n : ℕ)
    (h1 : detD w (r - 1) n ≠ 0) (h2 : detD w r (n + 1) ≠ 0)
    (h3 : detD w (r - 2) (n + 1) ≠ 0) :
    -(detD w (r - 1) (n + 1) / detD w (r - 1) n) * (detD w r n / detD w r (n + 1)) +
        detD w r n * detD w (r - 3) (n + 1) /
          (detD w (r - 1) n * detD w (r - 2) (n + 1)) =
      -(detD w (r - 2) (n + 2) / detD w (r - 2) (n + 1)) *
        (detD w r n / detD w r (n + 1)) := by
  have hd := detD_dodgson_corner w r n
  field_simp [h1, h2, h3]
  linear_combination detD w r n * hd

/-- Mixed shift determinant-ratio identity underlying `[GW] (4.14)` and `(4.27)`. -/
theorem detD_mixed_shift_ratio (w : ℤ → K) (r : ℤ) (n : ℕ)
    (h1 : detD w (r + 1) n ≠ 0) (h2 : detD w r (n + 1) ≠ 0)
    (h3 : detD w (r + 2) (n + 1) ≠ 0) :
    -(detD w (r + 1) (n + 1) / detD w (r + 1) n) *
          (detD w (r + 2) n / detD w (r + 2) (n + 1)) +
        (detD w r (n + 2) / detD w r (n + 1)) *
          (detD w (r + 2) n / detD w (r + 2) (n + 1)) =
      -(detD w (r + 2) n * detD w (r - 1) (n + 1)) /
        (detD w r (n + 1) * detD w (r + 1) n) := by
  have hd := detD_dodgson w r n
  field_simp [h1, h2, h3]
  linear_combination detD w (r + 2) n * hd

/-- Section 8 intermediate 5-term Dodgson reduction (`GW2.tex:4559--4568`) for `1 ≤ n`. -/
theorem section8_fiveTerm_eq_circDetD_ratio (w : ℤ → K) (r : ℤ) {n : ℕ} (hn : 1 ≤ n)
    (hDr1 : detD w r (n - 1) ≠ 0) (hDr21 : detD w (r - 2) (n - 1) ≠ 0)
    (hDr : detD w r n ≠ 0) (hDr1n : detD w (r - 1) n ≠ 0) :
    circDetD w r n / detD w r (n - 1) -
        detD w (r - 2) n / detD w (r - 2) (n - 1) *
          (circDetD w r (n - 1) / detD w r (n - 1)) +
        detD w (r - 2) (n + 1) * detD w (r - 2) n * detD w (r - 1) (n - 1) /
          (detD w r n * detD w (r - 2) (n - 1) * detD w (r - 1) n) +
        detD w (r - 3) (n + 1) / detD w (r - 1) n -
        (detD w (r - 2) n) ^ 2 / (detD w (r - 2) (n - 1) * detD w r n) =
      (circDetD w r n * detD w (r - 2) (n - 1) -
          circDetD w r (n - 1) * detD w (r - 2) n -
          detD w (r - 4) n * detD w r (n - 1)) /
        (detD w r (n - 1) * detD w (r - 2) (n - 1)) := by
  rcases Nat.exists_eq_add_of_le' hn with ⟨k, rfl⟩
  simp only [Nat.add_sub_cancel, Nat.add_assoc] at hDr1 hDr21 hDr hDr1n ⊢
  have hd1 := detD_dodgson_corner w r k
  have hd2 := detD_dodgson_corner w (r - 1) k
  rw [show r - 1 - 2 = r - 3 by ring, show r - 1 - 1 = r - 2 by ring,
    show r - 1 - 3 = r - 4 by ring] at hd2
  field_simp [hDr1, hDr21, hDr, hDr1n]
  linear_combination
    detD w r k * detD w (r - 2) (k + 1) * hd1 + detD w r k * detD w r (k + 1) * hd2

/-- Vanishing of the Section 8 5-term expression for `2 ≤ n`. -/
theorem section8_fiveTerm_eq_zero (w : ℤ → K) (r : ℤ) {n : ℕ} (hn : 2 ≤ n)
    (hDr1 : detD w r (n - 1) ≠ 0) (hDr21 : detD w (r - 2) (n - 1) ≠ 0)
    (hDr : detD w r n ≠ 0) (hDr1n : detD w (r - 1) n ≠ 0) :
    circDetD w r n / detD w r (n - 1) -
        detD w (r - 2) n / detD w (r - 2) (n - 1) *
          (circDetD w r (n - 1) / detD w r (n - 1)) +
        detD w (r - 2) (n + 1) * detD w (r - 2) n * detD w (r - 1) (n - 1) /
          (detD w r n * detD w (r - 2) (n - 1) * detD w (r - 1) n) +
        detD w (r - 3) (n + 1) / detD w (r - 1) n -
        (detD w (r - 2) n) ^ 2 / (detD w (r - 2) (n - 1) * detD w r n) = 0 := by
  rw [section8_fiveTerm_eq_circDetD_ratio w r (by omega) hDr1 hDr21 hDr hDr1n,
    circDetD_dodgson_identity w r hn, zero_div]

/-- Even-order (`n = 2 * m`, `1 ≤ m`) specialization of `section8_fiveTerm_eq_zero` for
Eq. (281) in Section 8 (`GW2.tex:4559--4568`). -/
theorem section8_fiveTerm_even_eq_zero (w : ℤ → K) (r : ℤ) {m : ℕ} (hm : 1 ≤ m)
    (hDr1 : detD w r (2 * m - 1) ≠ 0) (hDr21 : detD w (r - 2) (2 * m - 1) ≠ 0)
    (hDr : detD w r (2 * m) ≠ 0) (hDr1n : detD w (r - 1) (2 * m) ≠ 0) :
    circDetD w r (2 * m) / detD w r (2 * m - 1) -
        detD w (r - 2) (2 * m) / detD w (r - 2) (2 * m - 1) *
          (circDetD w r (2 * m - 1) / detD w r (2 * m - 1)) +
        detD w (r - 2) (2 * m + 1) * detD w (r - 2) (2 * m) *
            detD w (r - 1) (2 * m - 1) /
          (detD w r (2 * m) * detD w (r - 2) (2 * m - 1) * detD w (r - 1) (2 * m)) +
        detD w (r - 3) (2 * m + 1) / detD w (r - 1) (2 * m) -
        (detD w (r - 2) (2 * m)) ^ 2 /
          (detD w (r - 2) (2 * m - 1) * detD w r (2 * m)) = 0 :=
  section8_fiveTerm_eq_zero w r (by omega) hDr1 hDr21 hDr hDr1n

/-- Section 8 three-variation Dodgson reduction of the 6-term `Q'`-relation
(`GW2.tex:4587--4599`) for `3 ≤ n`. -/
theorem section8_sixTerm_eq_circDetD_ratio (w : ℤ → K) (r : ℤ) {n : ℕ} (hn : 3 ≤ n)
    (hDr1 : detD w r (n - 1) ≠ 0) (hDr21 : detD w (r - 2) (n - 1) ≠ 0)
    (hDr41 : detD w (r - 4) (n - 1) ≠ 0) (hDr31 : detD w (r - 3) (n - 1) ≠ 0)
    (hDr42 : detD w (r - 4) (n - 2) ≠ 0) :
    circDetD w r n / detD w r (n - 1) -
        detD w (r - 2) n / detD w (r - 2) (n - 1) *
          (circDetD w r (n - 1) / detD w r (n - 1)) -
        detD w (r - 2) (n - 1) / detD w r (n - 1) *
          (detD w (r - 4) n / detD w (r - 4) (n - 1)) +
        detD w (r - 3) n / detD w (r - 3) (n - 1) *
          (detD w (r - 4) n / detD w (r - 4) (n - 1)) *
          (detD w (r - 2) (n - 2) / detD w r (n - 1)) +
        detD w (r - 3) (n - 2) / detD w (r - 3) (n - 1) *
          (detD w (r - 2) n / detD w (r - 2) (n - 1)) *
          (detD w (r - 4) n / detD w (r - 4) (n - 2)) *
          (detD w (r - 2) (n - 2) / detD w r (n - 1)) -
        detD w (r - 4) n / detD w (r - 4) (n - 2) *
          (detD w (r - 2) n / detD w (r - 2) (n - 1)) *
          (detD w (r - 2) (n - 3) / detD w r (n - 1)) =
      (circDetD w r n * detD w (r - 2) (n - 1) -
          circDetD w r (n - 1) * detD w (r - 2) n -
          detD w (r - 4) n * detD w r (n - 1)) /
        (detD w r (n - 1) * detD w (r - 2) (n - 1)) := by
  rcases Nat.exists_eq_add_of_le' hn with ⟨k, rfl⟩
  simp only [show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 = k + 1 by omega,
    show k + 3 - 3 = k by omega] at hDr1 hDr21 hDr41 hDr31 hDr42 ⊢
  have hd1 := detD_dodgson_corner w (r - 1) (k + 1)
  have hd2 := detD_dodgson_corner w (r - 1) k
  have hd3 := detD_dodgson_corner w r (k + 1)
  rw [show r - 1 - 2 = r - 3 by ring, show r - 1 - 1 = r - 2 by ring,
    show r - 1 - 3 = r - 4 by ring] at hd1 hd2
  simp only [Nat.add_assoc] at hd1 hd3
  field_simp [hDr1, hDr21, hDr41, hDr31, hDr42]
  linear_combination
    detD w (r - 4) (k + 3) * detD w (r - 2) (k + 2) * detD w (r - 4) (k + 1) * hd1 -
    detD w (r - 4) (k + 3) * detD w (r - 2) (k + 3) * detD w (r - 4) (k + 2) * hd2 +
    detD w (r - 4) (k + 3) * detD w (r - 4) (k + 2) * detD w (r - 4) (k + 1) * hd3

/-- Vanishing of the Section 8 6-term `Q'`-expression (`GW2.tex:4587--4599`) for `3 ≤ n`. -/
theorem section8_sixTerm_eq_zero (w : ℤ → K) (r : ℤ) {n : ℕ} (hn : 3 ≤ n)
    (hDr1 : detD w r (n - 1) ≠ 0) (hDr21 : detD w (r - 2) (n - 1) ≠ 0)
    (hDr41 : detD w (r - 4) (n - 1) ≠ 0) (hDr31 : detD w (r - 3) (n - 1) ≠ 0)
    (hDr42 : detD w (r - 4) (n - 2) ≠ 0) :
    circDetD w r n / detD w r (n - 1) -
        detD w (r - 2) n / detD w (r - 2) (n - 1) *
          (circDetD w r (n - 1) / detD w r (n - 1)) -
        detD w (r - 2) (n - 1) / detD w r (n - 1) *
          (detD w (r - 4) n / detD w (r - 4) (n - 1)) +
        detD w (r - 3) n / detD w (r - 3) (n - 1) *
          (detD w (r - 4) n / detD w (r - 4) (n - 1)) *
          (detD w (r - 2) (n - 2) / detD w r (n - 1)) +
        detD w (r - 3) (n - 2) / detD w (r - 3) (n - 1) *
          (detD w (r - 2) n / detD w (r - 2) (n - 1)) *
          (detD w (r - 4) n / detD w (r - 4) (n - 2)) *
          (detD w (r - 2) (n - 2) / detD w r (n - 1)) -
        detD w (r - 4) n / detD w (r - 4) (n - 2) *
          (detD w (r - 2) n / detD w (r - 2) (n - 1)) *
          (detD w (r - 2) (n - 3) / detD w r (n - 1)) = 0 := by
  rw [section8_sixTerm_eq_circDetD_ratio w r hn hDr1 hDr21 hDr41 hDr31 hDr42,
    circDetD_dodgson_identity w r (by omega), zero_div]

end FieldSimplifications

end Papers.arxiv_2607_00231
