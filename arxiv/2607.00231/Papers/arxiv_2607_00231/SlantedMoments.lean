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

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Tactic.Ring

/-!
# Slanted Moment Matrices and Determinants

Core $2j-k$ and $j-2k$ slanted moment matrices, bordered determinant families, and
transpose/index-reversal duality over arbitrary commutative rings, following Gharakhloo and Witte
(`arXiv:2607.00231v1`).

## Main declarations

* `momentMatD`, `detD`: the $2j-k$ slanted moment matrix $\boldsymbol{D}_n^{(r)}$ and determinant
  $D_n^{(r)}$.
* `momentMatE`, `detE`: the $j-2k$ slanted moment matrix $\boldsymbol{E}_n^{(s)}$ and determinant
  $E_n^{(s)}$.
* `circMatD`, `circDetD`: the bordered $2j-k$ matrix and determinant $\overset{\circ}{D}_n^{(r)}$.
* `hatMatE`, `hatDetE`: the bordered $j-2k$ matrix and determinant $\widehat{E}_n^{(s)}$.
* `momentMatE_eq_transpose_momentMatD`, `detE_eq_detD_neg`: index-reversal duality.

## Source correspondence

* Section 1 Eqs. (3)--(4): `momentMatD`, `detD`, `momentMatE`, `detE`.
* Section 6 Eq. (195): `circMatD`, `circDetD`.
* Section 1 Eq. (37): `hatMatE`, `hatDetE`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_00231

/-! ### Slanted Moment Matrices and Determinants -/

section SlantedMoments

section RingDefs

variable {R : Type*}

/-- The $n\times n$ slanted moment matrix $\boldsymbol{D}_n^{(r)}$ with $(j,k)$-entry
$w_{2j - k + r}$ ($0\le j,k < n$). -/
def momentMatD (w : ℤ → R) (r : ℤ) (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun j k : Fin n ↦ w (2 * (j : ℤ) - (k : ℤ) + r)

/-- Definitional formula for `momentMatD`. -/
theorem momentMatD_def (w : ℤ → R) (r : ℤ) (n : ℕ) :
    momentMatD w r n = Matrix.of fun j k : Fin n ↦ w (2 * (j : ℤ) - (k : ℤ) + r) := by
  unfold momentMatD; rfl

/-- Entrywise evaluation of `momentMatD`. -/
@[simp, grind =] theorem momentMatD_apply (w : ℤ → R) (r : ℤ) {n : ℕ} (j k : Fin n) :
    momentMatD w r n j k = w (2 * (j : ℤ) - (k : ℤ) + r) := by
  unfold momentMatD; rfl

/-- The $n\times n$ slanted moment matrix $\boldsymbol{E}_n^{(s)}$ with $(j,k)$-entry
$w_{j - 2k + s}$ ($0\le j,k < n$). -/
def momentMatE (w : ℤ → R) (s : ℤ) (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun j k : Fin n ↦ w ((j : ℤ) - 2 * (k : ℤ) + s)

/-- Definitional formula for `momentMatE`. -/
theorem momentMatE_def (w : ℤ → R) (s : ℤ) (n : ℕ) :
    momentMatE w s n = Matrix.of fun j k : Fin n ↦ w ((j : ℤ) - 2 * (k : ℤ) + s) := by
  unfold momentMatE; rfl

/-- Entrywise evaluation of `momentMatE`. -/
@[simp, grind =] theorem momentMatE_apply (w : ℤ → R) (s : ℤ) {n : ℕ} (j k : Fin n) :
    momentMatE w s n j k = w ((j : ℤ) - 2 * (k : ℤ) + s) := by
  unfold momentMatE; rfl

/-- Transpose duality between `momentMatE` and `momentMatD` under index reversal. -/
theorem momentMatE_eq_transpose_momentMatD (w : ℤ → R) (s : ℤ) (n : ℕ) :
    momentMatE w s n = (momentMatD (fun k ↦ w (-k)) (-s) n).transpose := by
  ext j k
  simp only [momentMatE_apply, Matrix.transpose_apply, momentMatD_apply]
  congr 1; ring

/-- The $n\times n$ bordered $2j-k$ matrix whose row $0$ is $w_{r-4-k}$ and whose row $j\ge 1$
is $w_{r+2(j-1)-k}$. -/
def circMatD (w : ℤ → R) (r : ℤ) (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun j k : Fin n ↦
    if (j : ℕ) = 0 then w (r - 4 - (k : ℤ)) else w (r + 2 * ((j : ℤ) - 1) - (k : ℤ))

/-- Definitional formula for `circMatD`. -/
theorem circMatD_def (w : ℤ → R) (r : ℤ) (n : ℕ) :
    circMatD w r n = Matrix.of fun j k : Fin n ↦
      if (j : ℕ) = 0 then w (r - 4 - (k : ℤ)) else w (r + 2 * ((j : ℤ) - 1) - (k : ℤ)) := by
  unfold circMatD; rfl

/-- Entrywise evaluation of `circMatD`. -/
@[simp, grind =] theorem circMatD_apply (w : ℤ → R) (r : ℤ) {n : ℕ} (j k : Fin n) :
    circMatD w r n j k =
      if (j : ℕ) = 0 then w (r - 4 - (k : ℤ)) else w (r + 2 * ((j : ℤ) - 1) - (k : ℤ)) := by
  unfold circMatD; rfl

/-- Row-zero entry of `circMatD`. -/
theorem circMatD_apply_zero (w : ℤ → R) (r : ℤ) {n : ℕ} (k : Fin (n + 1)) :
    circMatD w r (n + 1) 0 k = w (r - 4 - (k : ℤ)) := by
  simp

/-- Positive-row entry of `circMatD`. -/
theorem circMatD_apply_succ (w : ℤ → R) (r : ℤ) {n : ℕ} (j k : Fin (n + 1))
    (hj : 0 < (j : ℕ)) :
    circMatD w r (n + 1) j k = w (r + 2 * ((j : ℤ) - 1) - (k : ℤ)) := by
  simp [hj.ne']

/-- The $n\times n$ bordered $j-2k$ matrix whose row $0$ is $w_{s-2k}$ and whose row $j\ge 1$ is
$w_{s+(j+1)-2k}$. -/
def hatMatE (w : ℤ → R) (s : ℤ) (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun j k : Fin n ↦
    if (j : ℕ) = 0 then w (s - 2 * (k : ℤ)) else w (s + ((j : ℤ) + 1) - 2 * (k : ℤ))

/-- Definitional formula for `hatMatE`. -/
theorem hatMatE_def (w : ℤ → R) (s : ℤ) (n : ℕ) :
    hatMatE w s n = Matrix.of fun j k : Fin n ↦
      if (j : ℕ) = 0 then w (s - 2 * (k : ℤ)) else w (s + ((j : ℤ) + 1) - 2 * (k : ℤ)) := by
  unfold hatMatE; rfl

/-- Entrywise evaluation of `hatMatE`. -/
@[simp, grind =] theorem hatMatE_apply (w : ℤ → R) (s : ℤ) {n : ℕ} (j k : Fin n) :
    hatMatE w s n j k =
      if (j : ℕ) = 0 then w (s - 2 * (k : ℤ)) else w (s + ((j : ℤ) + 1) - 2 * (k : ℤ)) := by
  unfold hatMatE; rfl

/-- Row-zero entry of `hatMatE`. -/
theorem hatMatE_apply_zero (w : ℤ → R) (s : ℤ) {n : ℕ} (k : Fin (n + 1)) :
    hatMatE w s (n + 1) 0 k = w (s - 2 * (k : ℤ)) := by
  simp

/-- Positive-row entry of `hatMatE`. -/
theorem hatMatE_apply_succ (w : ℤ → R) (s : ℤ) {n : ℕ} (j k : Fin (n + 1))
    (hj : 0 < (j : ℕ)) :
    hatMatE w s (n + 1) j k = w (s + ((j : ℤ) + 1) - 2 * (k : ℤ)) := by
  simp [hj.ne']

end RingDefs

section CommRingDets

variable {R : Type*} [CommRing R]

/-- The $2j-k$ slanted moment determinant $D_n^{(r)} = \det \boldsymbol{D}_n^{(r)}$. -/
def detD (w : ℤ → R) (r : ℤ) (n : ℕ) : R :=
  (momentMatD w r n).det

/-- Definitional formula for `detD`. -/
theorem detD_def (w : ℤ → R) (r : ℤ) (n : ℕ) :
    detD w r n = (momentMatD w r n).det := by
  unfold detD; rfl

/-- Base case `detD w r 0 = 1`. -/
@[simp, grind =] theorem detD_zero (w : ℤ → R) (r : ℤ) :
    detD w r 0 = 1 := by
  rw [detD_def]
  exact Matrix.det_isEmpty

/-- Base case `detD w r 1 = w r`. -/
@[simp, grind =] theorem detD_one (w : ℤ → R) (r : ℤ) :
    detD w r 1 = w r := by
  simp [detD_def, Matrix.det_unique]

/-- The $j-2k$ slanted moment determinant $E_n^{(s)} = \det \boldsymbol{E}_n^{(s)}$. -/
def detE (w : ℤ → R) (s : ℤ) (n : ℕ) : R :=
  (momentMatE w s n).det

/-- Definitional formula for `detE`. -/
theorem detE_def (w : ℤ → R) (s : ℤ) (n : ℕ) :
    detE w s n = (momentMatE w s n).det := by
  unfold detE; rfl

/-- Base case `detE w s 0 = 1`. -/
@[simp, grind =] theorem detE_zero (w : ℤ → R) (s : ℤ) :
    detE w s 0 = 1 := by
  rw [detE_def]
  exact Matrix.det_isEmpty

/-- Base case `detE w s 1 = w s`. -/
@[simp, grind =] theorem detE_one (w : ℤ → R) (s : ℤ) :
    detE w s 1 = w s := by
  simp [detE_def, Matrix.det_unique]

/-- Determinant duality `detE w s n = detD (fun k ↦ w (-k)) (-s) n`. -/
theorem detE_eq_detD_neg (w : ℤ → R) (s : ℤ) (n : ℕ) :
    detE w s n = detD (fun k ↦ w (-k)) (-s) n := by
  rw [detE_def, momentMatE_eq_transpose_momentMatD, Matrix.det_transpose, ← detD_def]

/-- The bordered $2j-k$ determinant $\overset{\circ}{D}_n^{(r)} = \det \mathrm{circMatD}(w, r, n)$.
-/
def circDetD (w : ℤ → R) (r : ℤ) (n : ℕ) : R :=
  (circMatD w r n).det

/-- Definitional formula for `circDetD`. -/
theorem circDetD_def (w : ℤ → R) (r : ℤ) (n : ℕ) :
    circDetD w r n = (circMatD w r n).det := by
  unfold circDetD; rfl

/-- Base case `circDetD w r 0 = 1`. -/
@[simp, grind =] theorem circDetD_zero (w : ℤ → R) (r : ℤ) :
    circDetD w r 0 = 1 := by
  rw [circDetD_def]
  exact Matrix.det_isEmpty

/-- Base case `circDetD w r 1 = w (r - 4)`. -/
@[simp, grind =] theorem circDetD_one (w : ℤ → R) (r : ℤ) :
    circDetD w r 1 = w (r - 4) := by
  simp [circDetD_def, Matrix.det_unique]

/-- The bordered $j-2k$ determinant $\widehat{E}_n^{(s)} = \det \mathrm{hatMatE}(w, s, n)$. -/
def hatDetE (w : ℤ → R) (s : ℤ) (n : ℕ) : R :=
  (hatMatE w s n).det

/-- Definitional formula for `hatDetE`. -/
theorem hatDetE_def (w : ℤ → R) (s : ℤ) (n : ℕ) :
    hatDetE w s n = (hatMatE w s n).det := by
  unfold hatDetE; rfl

/-- Base case `hatDetE w s 0 = 1`. -/
@[simp, grind =] theorem hatDetE_zero (w : ℤ → R) (s : ℤ) :
    hatDetE w s 0 = 1 := by
  rw [hatDetE_def]
  exact Matrix.det_isEmpty

/-- Base case `hatDetE w s 1 = w s`. -/
@[simp, grind =] theorem hatDetE_one (w : ℤ → R) (s : ℤ) :
    hatDetE w s 1 = w s := by
  simp [hatDetE_def, Matrix.det_unique]

end CommRingDets

end SlantedMoments

end Papers.arxiv_2607_00231
