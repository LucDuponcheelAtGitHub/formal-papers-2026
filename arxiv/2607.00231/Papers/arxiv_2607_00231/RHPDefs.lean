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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Topology.Instances.Matrix
public import Papers.arxiv_2607_00231.PairingsAndTransforms
public import Papers.arxiv_2607_00231.RecurrenceDefs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Ring

/-!
# $3\times 3$ Riemann--Hilbert Matrices, Jumps, and Solution Predicates

Canonical unnormalized and normalized $3\times 3$ matrix functions (`matrixXi`, `matrixY`,
`matrixPhi`, `matrixX`), unit-circle jump matrices (`jumpMatrixY`, `jumpMatrixX`), scaling and
intertwining matrices (`matrixLambda`, `matrixL`, `matrixY1Inf`, `matrixX1Inf`, `matrixPsi`), and
Riemann--Hilbert solution predicates (`IsYRHPSolutionCore`, `IsYRHPSolution`,
`IsXRHPSolutionCore`, `IsXRHPSolution`), following Gharakhloo and Witte (`arXiv:2607.00231v1`).

## Main declarations

* `matrixXi`, `matrixY`, `matrixPhi`, `matrixX`: $3\times 3$ matrix realizations of the $2j-k$
  and $j-2k$ polynomial/Cauchy systems.
* `jumpJ1`, `jumpJ2`, `jumpMatrixY`, `jumpK1`, `jumpK2`, `jumpMatrixX`: upper-triangular jump
  matrices on the unit circle.
* `matrixLambda`, `matrixL`, `matrixY1Inf`, `matrixX1Inf`, `matrixPsi`: infinity scaling,
  intertwining symmetry matrix, leading residue matrix $E_{21}$, and comparison matrix
  $\boldsymbol{\Psi}_m$.
* `IsYRHPSolutionCore`, `IsYRHPSolution`, `IsXRHPSolutionCore`, `IsXRHPSolution`: core and full
  Riemann--Hilbert problem conditions **RH-Y1**--**RH-Y3** and **RH-X1**--**RH-X3**.

## Source correspondence

* Section 1 Eq. (25), Eqs. (28)--(31),
  Eq. (32): `matrixXi`, `matrixY`, `jumpMatrixY`, `matrixLambda`, `matrixL`,
  `IsYRHPSolution`.
* Section 1 Eq. (34), Eqs. (42)--(44),
  Eq. (45): `matrixPhi`, `matrixX`, `jumpMatrixX`, `IsXRHPSolution`.
* Section 8 Eq. (262): `matrixPsi`.

## Formalization notes

None.
-/

public section

open Asymptotics Bornology Metric Set

namespace Papers.arxiv_2607_00231

/-! ### $3\times 3$ Riemann--Hilbert Matrices and Symmetries -/

section RHPMatrices

/-- The unnormalized $3\times 3$ matrix $\boldsymbol{\Xi}_m(z; r)$ built from $P_k(z; r)$,
$\mathscr{D}_k(z; r)$, and $G_k(z; r)$ ($k = 2m, 2m-1, 2m-2$). -/
noncomputable def matrixXi (w : ℂ → ℂ) (r : ℤ) (m : ℕ) (z : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | 0, 0 => (polyP (circleMoment w) r (2 * m)).eval z
    | 0, 1 => (oddPartQuot (polyP (circleMoment w) r (2 * m))).eval z
    | 0, 2 => z ^ 4 * assocG w r (2 * m) z
    | 1, 0 => (polyP (circleMoment w) r (2 * m - 1)).eval z
    | 1, 1 => (oddPartQuot (polyP (circleMoment w) r (2 * m - 1))).eval z
    | 1, 2 => z ^ 2 * assocG w r (2 * m - 1) z
    | 2, 0 => (polyP (circleMoment w) r (2 * m - 2)).eval z
    | 2, 1 => (oddPartQuot (polyP (circleMoment w) r (2 * m - 2))).eval z
    | 2, 2 => assocG w r (2 * m - 2) z

/-- Definitional formula for `matrixXi`. -/
theorem matrixXi_def (w : ℂ → ℂ) (r : ℤ) (m : ℕ) (z : ℂ) :
    matrixXi w r m z = Matrix.of fun i j : Fin 3 ↦
      match i, j with
      | 0, 0 => (polyP (circleMoment w) r (2 * m)).eval z
      | 0, 1 => (oddPartQuot (polyP (circleMoment w) r (2 * m))).eval z
      | 0, 2 => z ^ 4 * assocG w r (2 * m) z
      | 1, 0 => (polyP (circleMoment w) r (2 * m - 1)).eval z
      | 1, 1 => (oddPartQuot (polyP (circleMoment w) r (2 * m - 1))).eval z
      | 1, 2 => z ^ 2 * assocG w r (2 * m - 1) z
      | 2, 0 => (polyP (circleMoment w) r (2 * m - 2)).eval z
      | 2, 1 => (oddPartQuot (polyP (circleMoment w) r (2 * m - 2))).eval z
      | 2, 2 => assocG w r (2 * m - 2) z := by
  unfold matrixXi; rfl

@[simp, grind =] theorem matrixXi_apply (w : ℂ → ℂ) (r : ℤ) (m : ℕ) (z : ℂ) (i j : Fin 3) :
    matrixXi w r m z i j =
      match i, j with
      | 0, 0 => (polyP (circleMoment w) r (2 * m)).eval z
      | 0, 1 => (oddPartQuot (polyP (circleMoment w) r (2 * m))).eval z
      | 0, 2 => z ^ 4 * assocG w r (2 * m) z
      | 1, 0 => (polyP (circleMoment w) r (2 * m - 1)).eval z
      | 1, 1 => (oddPartQuot (polyP (circleMoment w) r (2 * m - 1))).eval z
      | 1, 2 => z ^ 2 * assocG w r (2 * m - 1) z
      | 2, 0 => (polyP (circleMoment w) r (2 * m - 2)).eval z
      | 2, 1 => (oddPartQuot (polyP (circleMoment w) r (2 * m - 2))).eval z
      | 2, 2 => assocG w r (2 * m - 2) z := by
  unfold matrixXi; rfl

/-- The normalized $2j-k$ Riemann--Hilbert matrix $\boldsymbol{Y}_m(z; r) =
\boldsymbol{A}_m(r)^{-1} \boldsymbol{\Xi}_m(z; r)$. -/
noncomputable def matrixY (w : ℂ → ℂ) (r : ℤ) (m : ℕ) (z : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (matrixA (circleMoment w) r m)⁻¹ * matrixXi w r m z

/-- Definitional formula for `matrixY`. -/
theorem matrixY_def (w : ℂ → ℂ) (r : ℤ) (m : ℕ) (z : ℂ) :
    matrixY w r m z = (matrixA (circleMoment w) r m)⁻¹ * matrixXi w r m z := by
  unfold matrixY; rfl

/-- The unnormalized $3\times 3$ matrix $\boldsymbol{\Phi}_m(z; s)$ built from $S_k^*(z; s)$
and $H_k(z; s)$ ($k = 2m, 2m-1, 2m-2$). -/
noncomputable def matrixPhi (w : ℂ → ℂ) (s : ℤ) (m : ℕ) (z : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | 0, 0 => (recipPoly (2 * m) (polyS (circleMoment w) s (2 * m))).eval z
    | 0, 1 => (oddPartQuot (recipPoly (2 * m) (polyS (circleMoment w) s (2 * m)))).eval z
    | 0, 2 => assocH w s (2 * m) z
    | 1, 0 => z * (recipPoly (2 * m - 1) (polyS (circleMoment w) s (2 * m - 1))).eval z
    | 1, 1 => (oddPartQuot
        (Polynomial.X * recipPoly (2 * m - 1) (polyS (circleMoment w) s (2 * m - 1)))).eval z
    | 1, 2 => assocH w s (2 * m - 1) z
    | 2, 0 => z ^ 2 * (recipPoly (2 * m - 2) (polyS (circleMoment w) s (2 * m - 2))).eval z
    | 2, 1 => (oddPartQuot
        (Polynomial.X ^ 2 * recipPoly (2 * m - 2) (polyS (circleMoment w) s (2 * m - 2)))).eval z
    | 2, 2 => assocH w s (2 * m - 2) z

/-- Definitional formula for `matrixPhi`. -/
theorem matrixPhi_def (w : ℂ → ℂ) (s : ℤ) (m : ℕ) (z : ℂ) :
    matrixPhi w s m z = Matrix.of fun i j : Fin 3 ↦
      match i, j with
      | 0, 0 => (recipPoly (2 * m) (polyS (circleMoment w) s (2 * m))).eval z
      | 0, 1 => (oddPartQuot (recipPoly (2 * m) (polyS (circleMoment w) s (2 * m)))).eval z
      | 0, 2 => assocH w s (2 * m) z
      | 1, 0 => z * (recipPoly (2 * m - 1) (polyS (circleMoment w) s (2 * m - 1))).eval z
      | 1, 1 => (oddPartQuot
          (Polynomial.X * recipPoly (2 * m - 1) (polyS (circleMoment w) s (2 * m - 1)))).eval z
      | 1, 2 => assocH w s (2 * m - 1) z
      | 2, 0 => z ^ 2 * (recipPoly (2 * m - 2) (polyS (circleMoment w) s (2 * m - 2))).eval z
      | 2, 1 => (oddPartQuot (Polynomial.X ^ 2 *
          recipPoly (2 * m - 2) (polyS (circleMoment w) s (2 * m - 2)))).eval z
      | 2, 2 => assocH w s (2 * m - 2) z := by
  unfold matrixPhi; rfl

@[simp, grind =] theorem matrixPhi_apply (w : ℂ → ℂ) (s : ℤ) (m : ℕ) (z : ℂ) (i j : Fin 3) :
    matrixPhi w s m z i j =
      match i, j with
      | 0, 0 => (recipPoly (2 * m) (polyS (circleMoment w) s (2 * m))).eval z
      | 0, 1 => (oddPartQuot (recipPoly (2 * m) (polyS (circleMoment w) s (2 * m)))).eval z
      | 0, 2 => assocH w s (2 * m) z
      | 1, 0 => z * (recipPoly (2 * m - 1) (polyS (circleMoment w) s (2 * m - 1))).eval z
      | 1, 1 => (oddPartQuot
          (Polynomial.X * recipPoly (2 * m - 1) (polyS (circleMoment w) s (2 * m - 1)))).eval z
      | 1, 2 => assocH w s (2 * m - 1) z
      | 2, 0 => z ^ 2 * (recipPoly (2 * m - 2) (polyS (circleMoment w) s (2 * m - 2))).eval z
      | 2, 1 => (oddPartQuot (Polynomial.X ^ 2 *
          recipPoly (2 * m - 2) (polyS (circleMoment w) s (2 * m - 2)))).eval z
      | 2, 2 => assocH w s (2 * m - 2) z := by
  unfold matrixPhi; rfl

/-- The normalized $j-2k$ Riemann--Hilbert matrix $\boldsymbol{X}_m(z; s) =
\boldsymbol{B}_m(s)^{-1} \boldsymbol{\Phi}_m(z; s)$. -/
noncomputable def matrixX (w : ℂ → ℂ) (s : ℤ) (m : ℕ) (z : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (matrixB (circleMoment w) s m)⁻¹ * matrixPhi w s m z

/-- Definitional formula for `matrixX`. -/
theorem matrixX_def (w : ℂ → ℂ) (s : ℤ) (m : ℕ) (z : ℂ) :
    matrixX w s m z = (matrixB (circleMoment w) s m)⁻¹ * matrixPhi w s m z := by
  unfold matrixX; rfl

/-- First nontrivial jump entry $\mathcal{j}_1(z; m, r) = z^{-4m-r+4}(w(z) + (-1)^r w(-z))$
for the $\boldsymbol{Y}$-RHP. -/
noncomputable def jumpJ1 (w : ℂ → ℂ) (m : ℕ) (r : ℤ) (z : ℂ) : ℂ :=
  z ^ (-4 * (m : ℤ) - r + 4) * (w z + (-1 : ℂ) ^ r * w (-z))

/-- Definitional formula for `jumpJ1`. -/
theorem jumpJ1_def (w : ℂ → ℂ) (m : ℕ) (r : ℤ) (z : ℂ) :
    jumpJ1 w m r z = z ^ (-4 * (m : ℤ) - r + 4) * (w z + (-1 : ℂ) ^ r * w (-z)) := by
  unfold jumpJ1; rfl

/-- Second nontrivial jump entry $\mathcal{j}_2(z; m, r) = 2(-1)^{r+1} z^{-4m-r+5} w(-z)$
for the $\boldsymbol{Y}$-RHP. -/
noncomputable def jumpJ2 (w : ℂ → ℂ) (m : ℕ) (r : ℤ) (z : ℂ) : ℂ :=
  2 * (-1 : ℂ) ^ (r + 1) * z ^ (-4 * (m : ℤ) - r + 5) * w (-z)

/-- Definitional formula for `jumpJ2`. -/
theorem jumpJ2_def (w : ℂ → ℂ) (m : ℕ) (r : ℤ) (z : ℂ) :
    jumpJ2 w m r z = 2 * (-1 : ℂ) ^ (r + 1) * z ^ (-4 * (m : ℤ) - r + 5) * w (-z) := by
  unfold jumpJ2; rfl

/-- The $3\times 3$ upper-triangular jump matrix for the $\boldsymbol{Y}$-RHP. -/
noncomputable def jumpMatrixY (w : ℂ → ℂ) (m : ℕ) (r : ℤ) (z : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => 0
    | 0, 2 => jumpJ1 w m r z
    | 1, 0 => 0
    | 1, 1 => 1
    | 1, 2 => jumpJ2 w m r z
    | 2, 0 => 0
    | 2, 1 => 0
    | 2, 2 => 1

/-- Definitional formula for `jumpMatrixY`. -/
theorem jumpMatrixY_def (w : ℂ → ℂ) (m : ℕ) (r : ℤ) (z : ℂ) :
    jumpMatrixY w m r z = Matrix.of fun i j : Fin 3 ↦
      match i, j with
      | 0, 0 => 1
      | 0, 1 => 0
      | 0, 2 => jumpJ1 w m r z
      | 1, 0 => 0
      | 1, 1 => 1
      | 1, 2 => jumpJ2 w m r z
      | 2, 0 => 0
      | 2, 1 => 0
      | 2, 2 => 1 := by
  unfold jumpMatrixY; rfl

@[simp, grind =] theorem jumpMatrixY_apply (w : ℂ → ℂ) (m : ℕ) (r : ℤ) (z : ℂ) (i j : Fin 3) :
    jumpMatrixY w m r z i j =
      match i, j with
      | 0, 0 => 1
      | 0, 1 => 0
      | 0, 2 => jumpJ1 w m r z
      | 1, 0 => 0
      | 1, 1 => 1
      | 1, 2 => jumpJ2 w m r z
      | 2, 0 => 0
      | 2, 1 => 0
      | 2, 2 => 1 := by
  unfold jumpMatrixY; rfl

@[simp, grind =] theorem jumpMatrixY_det (w : ℂ → ℂ) (m : ℕ) (r : ℤ) (z : ℂ) :
    (jumpMatrixY w m r z).det = 1 := by
  simp [jumpMatrixY_def, Matrix.det_fin_three]

/-- First nontrivial jump entry $\mathcal{k}_1(z; m, s) = z^{-2m-s-2}(w(z) + (-1)^s w(-z))$
for the $\boldsymbol{X}$-RHP. -/
noncomputable def jumpK1 (w : ℂ → ℂ) (m : ℕ) (s : ℤ) (z : ℂ) : ℂ :=
  z ^ (-2 * (m : ℤ) - s - 2) * (w z + (-1 : ℂ) ^ s * w (-z))

/-- Definitional formula for `jumpK1`. -/
theorem jumpK1_def (w : ℂ → ℂ) (m : ℕ) (s : ℤ) (z : ℂ) :
    jumpK1 w m s z = z ^ (-2 * (m : ℤ) - s - 2) * (w z + (-1 : ℂ) ^ s * w (-z)) := by
  unfold jumpK1; rfl

/-- Second nontrivial jump entry $\mathcal{k}_2(z; m, s) = 2(-1)^{s+1} z^{-2m-s-1} w(-z)$
for the $\boldsymbol{X}$-RHP. -/
noncomputable def jumpK2 (w : ℂ → ℂ) (m : ℕ) (s : ℤ) (z : ℂ) : ℂ :=
  2 * (-1 : ℂ) ^ (s + 1) * z ^ (-2 * (m : ℤ) - s - 1) * w (-z)

/-- Definitional formula for `jumpK2`. -/
theorem jumpK2_def (w : ℂ → ℂ) (m : ℕ) (s : ℤ) (z : ℂ) :
    jumpK2 w m s z = 2 * (-1 : ℂ) ^ (s + 1) * z ^ (-2 * (m : ℤ) - s - 1) * w (-z) := by
  unfold jumpK2; rfl

/-- The $3\times 3$ upper-triangular jump matrix for the $\boldsymbol{X}$-RHP. -/
noncomputable def jumpMatrixX (w : ℂ → ℂ) (m : ℕ) (s : ℤ) (z : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => 0
    | 0, 2 => jumpK1 w m s z
    | 1, 0 => 0
    | 1, 1 => 1
    | 1, 2 => jumpK2 w m s z
    | 2, 0 => 0
    | 2, 1 => 0
    | 2, 2 => 1

/-- Definitional formula for `jumpMatrixX`. -/
theorem jumpMatrixX_def (w : ℂ → ℂ) (m : ℕ) (s : ℤ) (z : ℂ) :
    jumpMatrixX w m s z = Matrix.of fun i j : Fin 3 ↦
      match i, j with
      | 0, 0 => 1
      | 0, 1 => 0
      | 0, 2 => jumpK1 w m s z
      | 1, 0 => 0
      | 1, 1 => 1
      | 1, 2 => jumpK2 w m s z
      | 2, 0 => 0
      | 2, 1 => 0
      | 2, 2 => 1 := by
  unfold jumpMatrixX; rfl

@[simp, grind =] theorem jumpMatrixX_apply (w : ℂ → ℂ) (m : ℕ) (s : ℤ) (z : ℂ) (i j : Fin 3) :
    jumpMatrixX w m s z i j =
      match i, j with
      | 0, 0 => 1
      | 0, 1 => 0
      | 0, 2 => jumpK1 w m s z
      | 1, 0 => 0
      | 1, 1 => 1
      | 1, 2 => jumpK2 w m s z
      | 2, 0 => 0
      | 2, 1 => 0
      | 2, 2 => 1 := by
  unfold jumpMatrixX; rfl

@[simp, grind =] theorem jumpMatrixX_det (w : ℂ → ℂ) (m : ℕ) (s : ℤ) (z : ℂ) :
    (jumpMatrixX w m s z).det = 1 := by
  simp [jumpMatrixX_def, Matrix.det_fin_three]

/-- The diagonal scaling matrix $\boldsymbol{\Lambda}_m(z) =
\mathrm{diag}(z^{2m}, z^{2m-2}, z^{-4m+2})$. -/
noncomputable def matrixLambda (m : ℕ) (z : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | 0, 0 => z ^ (2 * (m : ℤ))
    | 1, 1 => z ^ (2 * (m : ℤ) - 2)
    | 2, 2 => z ^ (-4 * (m : ℤ) + 2)
    | _, _ => 0

/-- Definitional formula for `matrixLambda`. -/
theorem matrixLambda_def (m : ℕ) (z : ℂ) :
    matrixLambda m z = Matrix.of fun i j : Fin 3 ↦
      match i, j with
      | 0, 0 => z ^ (2 * (m : ℤ))
      | 1, 1 => z ^ (2 * (m : ℤ) - 2)
      | 2, 2 => z ^ (-4 * (m : ℤ) + 2)
      | _, _ => 0 := by
  unfold matrixLambda; rfl

@[simp, grind =] theorem matrixLambda_apply (m : ℕ) (z : ℂ) (i j : Fin 3) :
    matrixLambda m z i j =
      match i, j with
      | 0, 0 => z ^ (2 * (m : ℤ))
      | 1, 1 => z ^ (2 * (m : ℤ) - 2)
      | 2, 2 => z ^ (-4 * (m : ℤ) + 2)
      | _, _ => 0 := by
  unfold matrixLambda; rfl

private lemma neg_zpow_of_even (z : ℂ) {n : ℤ} (hn : Even n) : (-z) ^ n = z ^ n := by
  rw [neg_eq_neg_one_mul, mul_zpow, hn.neg_one_zpow, one_mul]

private lemma neg_zpow_of_odd (z : ℂ) {n : ℤ} (hn : Odd n) : (-z) ^ n = -(z ^ n) := by
  rw [neg_eq_neg_one_mul, mul_zpow, hn.neg_one_zpow, neg_one_mul]

/-- Evenness `matrixLambda m (-z) = matrixLambda m z`. -/
theorem matrixLambda_neg (m : ℕ) (z : ℂ) :
    matrixLambda m (-z) = matrixLambda m z := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [matrixLambda_apply]
  · exact neg_zpow_of_even z ⟨m, by omega⟩
  · exact neg_zpow_of_even z ⟨m - 1, by omega⟩
  · exact neg_zpow_of_even z ⟨-2 * m + 1, by omega⟩

/-- Determinant `det (matrixLambda m z) = 1` for `z ≠ 0`. -/
theorem matrixLambda_det (m : ℕ) {z : ℂ} (hz : z ≠ 0) :
    (matrixLambda m z).det = 1 := by
  simp only [matrixLambda_def, Matrix.det_fin_three]
  simp only [Matrix.of_apply, zero_mul, mul_zero, sub_zero, add_zero]
  rw [mul_assoc, ← zpow_add₀ hz, ← zpow_add₀ hz,
    show 2 * (m : ℤ) + (2 * (m : ℤ) - 2 + (-4 * (m : ℤ) + 2)) = 0 by ring, zpow_zero]

/-- Explicit inverse of `matrixLambda m z` for `z ≠ 0`. -/
theorem matrixLambda_inv (m : ℕ) {z : ℂ} (hz : z ≠ 0) :
    (matrixLambda m z)⁻¹ = Matrix.of fun i j : Fin 3 ↦
      match i, j with
      | 0, 0 => z ^ (-2 * (m : ℤ))
      | 1, 1 => z ^ (-2 * (m : ℤ) + 2)
      | 2, 2 => z ^ (4 * (m : ℤ) - 2)
      | _, _ => 0 := by
  refine Matrix.inv_eq_left_inv ?_
  have h00 : (z ^ (2 * (m : ℤ)))⁻¹ * z ^ (2 * (m : ℤ)) = 1 :=
    inv_mul_cancel₀ (zpow_ne_zero _ hz)
  have h11 : z ^ (-(2 * (m : ℤ)) + 2) * z ^ (2 * (m : ℤ) - 2) = 1 := by
    rw [← zpow_add₀ hz, ← zpow_zero z]; congr 1; ring
  have h22 : z ^ (4 * (m : ℤ) - 2) * z ^ (-(4 * (m : ℤ)) + 2) = 1 := by
    rw [← zpow_add₀ hz, ← zpow_zero z]; congr 1; ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, matrixLambda_apply, h00, h11, h22]

/-- The lower-triangular intertwining matrix $\boldsymbol{L}(z)$ with $(2,1)$-entry $2z$. -/
def matrixL (z : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | 0, 0 => 1
    | 1, 0 => 2 * z
    | 1, 1 => 1
    | 2, 2 => 1
    | _, _ => 0

/-- Definitional formula for `matrixL`. -/
theorem matrixL_def (z : ℂ) :
    matrixL z = Matrix.of fun i j : Fin 3 ↦
      match i, j with
      | 0, 0 => 1
      | 1, 0 => 2 * z
      | 1, 1 => 1
      | 2, 2 => 1
      | _, _ => 0 := by
  unfold matrixL; rfl

@[simp, grind =] theorem matrixL_apply (z : ℂ) (i j : Fin 3) :
    matrixL z i j =
      match i, j with
      | 0, 0 => 1
      | 1, 0 => 2 * z
      | 1, 1 => 1
      | 2, 2 => 1
      | _, _ => 0 := by
  unfold matrixL; rfl

@[simp, grind =] theorem matrixL_det (z : ℂ) :
    (matrixL z).det = 1 := by
  simp [matrixL_def, Matrix.det_fin_three]

/-- The elementary matrix $E_{21}$ appearing as $\overset{\infty}{\boldsymbol{Y}}_1(m, r)$. -/
def matrixY1Inf : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j : Fin 3 ↦ if i = 1 ∧ j = 0 then 1 else 0

/-- Definitional formula for `matrixY1Inf`. -/
theorem matrixY1Inf_def :
    matrixY1Inf = Matrix.of fun i j : Fin 3 ↦ if i = 1 ∧ j = 0 then 1 else 0 := by
  unfold matrixY1Inf; rfl

@[simp, grind =] theorem matrixY1Inf_apply (i j : Fin 3) :
    matrixY1Inf i j = if i = 1 ∧ j = 0 then 1 else 0 := by
  unfold matrixY1Inf; rfl

/-- The elementary matrix $E_{21}$ appearing as $\overset{\infty}{\boldsymbol{X}}_1(m, s)$. -/
def matrixX1Inf : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j : Fin 3 ↦ if i = 1 ∧ j = 0 then 1 else 0

/-- Definitional formula for `matrixX1Inf`. -/
theorem matrixX1Inf_def :
    matrixX1Inf = Matrix.of fun i j : Fin 3 ↦ if i = 1 ∧ j = 0 then 1 else 0 := by
  unfold matrixX1Inf; rfl

@[simp, grind =] theorem matrixX1Inf_apply (i j : Fin 3) :
    matrixX1Inf i j = if i = 1 ∧ j = 0 then 1 else 0 := by
  unfold matrixX1Inf; rfl

/-- Conjugation identity $\boldsymbol{\Lambda}_m(z) \boldsymbol{L}(z) \boldsymbol{\Lambda}_m(z)^{-1}
= I + 2 z^{-1} E_{21}$ for $z \neq 0$. -/
theorem matrixLambda_mul_matrixL_mul_inv (m : ℕ) {z : ℂ} (hz : z ≠ 0) :
    matrixLambda m z * matrixL z * (matrixLambda m z)⁻¹ = 1 + (2 * z⁻¹) • matrixY1Inf := by
  rw [matrixLambda_inv m hz]
  have h00 : z ^ (2 * (m : ℤ)) * (z ^ (2 * (m : ℤ)))⁻¹ = 1 :=
    mul_inv_cancel₀ (zpow_ne_zero _ hz)
  have h10 : z ^ (2 * (m : ℤ) - 2) * (2 * z) * (z ^ (2 * (m : ℤ)))⁻¹ = 2 * z⁻¹ := by
    have hz1 : z ^ (2 * (m : ℤ) - 2) = z ^ (2 * (m : ℤ)) * (z * z)⁻¹ := by
      rw [sub_eq_add_neg, zpow_add₀ hz, zpow_neg, zpow_two]
    have hnz : z ^ (2 * (m : ℤ)) ≠ 0 := zpow_ne_zero _ hz
    rw [hz1]
    field_simp [hz, hnz]
  have h11 : z ^ (2 * (m : ℤ) - 2) * z ^ (-(2 * (m : ℤ)) + 2) = 1 := by
    rw [← zpow_add₀ hz, ← zpow_zero z]; congr 1; ring
  have h22 : z ^ (-(4 * (m : ℤ)) + 2) * z ^ (4 * (m : ℤ) - 2) = 1 := by
    rw [← zpow_add₀ hz, ← zpow_zero z]; congr 1; ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, matrixLambda_apply, matrixL_apply,
      matrixY1Inf_apply, h00, h10, h11, h22]

/-- Jump intertwining identity $\boldsymbol{J}_Y(-z) \boldsymbol{L}(z) =
\boldsymbol{L}(z) \boldsymbol{J}_Y(z)$ for $z \neq 0$. -/
theorem jumpMatrixY_intertwine (w : ℂ → ℂ) (m : ℕ) (r : ℤ) {z : ℂ} (hz : z ≠ 0) :
    jumpMatrixY w m r (-z) * matrixL z = matrixL z * jumpMatrixY w m r z := by
  have hj1 : jumpJ1 w m r (-z) = jumpJ1 w m r z := by
    rw [jumpJ1_def, jumpJ1_def, neg_neg]
    have hev : Even (-4 * (m : ℤ) - r + 4) ↔ Even r :=
      ⟨fun ⟨k, hk⟩ ↦ ⟨-k - 2 * m + 2, by omega⟩, fun ⟨k, hk⟩ ↦ ⟨-k - 2 * m + 2, by omega⟩⟩
    by_cases hr : Even r
    · rw [neg_zpow_of_even z (hev.mpr hr), hr.neg_one_zpow]; ring
    · have hodd : Odd r := Int.not_even_iff_odd.mp hr
      have hodd2 : Odd (-4 * (m : ℤ) - r + 4) := by
        rw [← Int.not_even_iff_odd, hev]; exact hr
      rw [neg_zpow_of_odd z hodd2, hodd.neg_one_zpow]; ring
  have hj2 : jumpJ2 w m r (-z) = jumpJ2 w m r z + 2 * z * jumpJ1 w m r z := by
    rw [jumpJ2_def, jumpJ2_def, jumpJ1_def, neg_neg]
    have hev2 : Even (-4 * (m : ℤ) - r + 5) ↔ Odd r :=
      ⟨fun ⟨k, hk⟩ ↦ ⟨-k - 2 * m + 2, by omega⟩, fun ⟨k, hk⟩ ↦ ⟨-k - 2 * m + 2, by omega⟩⟩
    have hzpow : z ^ (-4 * (m : ℤ) - r + 5) = z * z ^ (-4 * (m : ℤ) - r + 4) := by
      rw [show (-4 * (m : ℤ) - r + 5) = 1 + (-4 * (m : ℤ) - r + 4) by ring,
        zpow_add₀ hz, zpow_one]
    have hpow1 : (-1 : ℂ) ^ (r + 1) = -((-1 : ℂ) ^ r) := by
      rw [zpow_add₀ (by norm_num), zpow_one]; ring
    by_cases hr : Even r
    · have hodd2 : Odd (-4 * (m : ℤ) - r + 5) := by
        rw [← Int.not_even_iff_odd, hev2]; exact Int.not_odd_iff_even.mpr hr
      rw [neg_zpow_of_odd z hodd2, hpow1, hr.neg_one_zpow, hzpow]; ring
    · have ho : Odd r := Int.not_even_iff_odd.mp hr
      rw [neg_zpow_of_even z (hev2.mpr ho), hpow1, ho.neg_one_zpow, hzpow]; ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, hj1, hj2]; ring

/-- The comparison matrix $\boldsymbol{\Psi}_m(z) = \boldsymbol{Y}_{m+1}(z)
\mathrm{diag}(1, 1, z^4) \boldsymbol{Y}_m(z)^{-1}$ relating adjacent $\boldsymbol{Y}$-RHP
solutions. -/
noncomputable def matrixPsi (Y1 Y0 : ℂ → Matrix (Fin 3) (Fin 3) ℂ) (z : ℂ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  Y1 z * (Matrix.of fun i j : Fin 3 ↦ if i = j then (if i = 2 then z ^ 4 else 1) else 0) *
    (Y0 z)⁻¹

/-- Definitional formula for `matrixPsi`. -/
theorem matrixPsi_def (Y1 Y0 : ℂ → Matrix (Fin 3) (Fin 3) ℂ) (z : ℂ) :
    matrixPsi Y1 Y0 z = Y1 z *
      (Matrix.of fun i j : Fin 3 ↦ if i = j then (if i = 2 then z ^ 4 else 1) else 0) *
      (Y0 z)⁻¹ := by
  unfold matrixPsi; rfl

end RHPMatrices

/-! ### Riemann--Hilbert Problem Predicates -/

section RHPPredicates

/-- Core $2j-k$ Riemann--Hilbert problem conditions (**RH-Y1**, **RH-Y2**, and first-order
normalization at infinity in **RH-Y3**). -/
def IsYRHPSolutionCore (w : ℂ → ℂ) (m : ℕ) (r : ℤ)
    (Y : ℂ → Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  1 ≤ m ∧
    (∀ i j : Fin 3, DifferentiableOn ℂ (fun z ↦ Y z i j) (Metric.sphere (0 : ℂ) 1)ᶜ) ∧
    (∃ Yp Ym : ℂ → Matrix (Fin 3) (Fin 3) ℂ,
      ContinuousOn Yp (Metric.closedBall (0 : ℂ) 1) ∧
      Set.EqOn Yp Y (Metric.ball (0 : ℂ) 1) ∧
      ContinuousOn Ym (Metric.ball (0 : ℂ) 1)ᶜ ∧
      Set.EqOn Ym Y (Metric.closedBall (0 : ℂ) 1)ᶜ ∧
      ∀ ζ ∈ Metric.sphere (0 : ℂ) 1, Yp ζ = Ym ζ * jumpMatrixY w m r ζ) ∧
    (∀ i j : Fin 3,
      (fun z : ℂ ↦ (Y z * (matrixLambda m z)⁻¹ - (1 + z⁻¹ • matrixY1Inf)) i j)
        =O[Bornology.cobounded ℂ] (fun z : ℂ ↦ z ^ (-2 : ℤ)))

/-- Definitional formula for `IsYRHPSolutionCore`. -/
theorem IsYRHPSolutionCore_def (w : ℂ → ℂ) (m : ℕ) (r : ℤ)
    (Y : ℂ → Matrix (Fin 3) (Fin 3) ℂ) :
    IsYRHPSolutionCore w m r Y ↔
      1 ≤ m ∧
        (∀ i j : Fin 3, DifferentiableOn ℂ (fun z ↦ Y z i j) (Metric.sphere (0 : ℂ) 1)ᶜ) ∧
        (∃ Yp Ym : ℂ → Matrix (Fin 3) (Fin 3) ℂ,
          ContinuousOn Yp (Metric.closedBall (0 : ℂ) 1) ∧
          Set.EqOn Yp Y (Metric.ball (0 : ℂ) 1) ∧
          ContinuousOn Ym (Metric.ball (0 : ℂ) 1)ᶜ ∧
          Set.EqOn Ym Y (Metric.closedBall (0 : ℂ) 1)ᶜ ∧
          ∀ ζ ∈ Metric.sphere (0 : ℂ) 1, Yp ζ = Ym ζ * jumpMatrixY w m r ζ) ∧
        (∀ i j : Fin 3,
          (fun z : ℂ ↦ (Y z * (matrixLambda m z)⁻¹ - (1 + z⁻¹ • matrixY1Inf)) i j)
            =O[Bornology.cobounded ℂ] (fun z : ℂ ↦ z ^ (-2 : ℤ))) := by
  unfold IsYRHPSolutionCore; rfl

/-- Full $2j-k$ Riemann--Hilbert problem conditions (**RH-Y1**--**RH-Y3**), strengthening
the infinity asymptotics to an $O(z^{-3})$ expansion with $\overset{\infty}{Y}_{2,31} \neq 0$. -/
def IsYRHPSolution (w : ℂ → ℂ) (m : ℕ) (r : ℤ)
    (Y : ℂ → Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  1 ≤ m ∧
    (∀ i j : Fin 3, DifferentiableOn ℂ (fun z ↦ Y z i j) (Metric.sphere (0 : ℂ) 1)ᶜ) ∧
    (∃ Yp Ym : ℂ → Matrix (Fin 3) (Fin 3) ℂ,
      ContinuousOn Yp (Metric.closedBall (0 : ℂ) 1) ∧
      Set.EqOn Yp Y (Metric.ball (0 : ℂ) 1) ∧
      ContinuousOn Ym (Metric.ball (0 : ℂ) 1)ᶜ ∧
      Set.EqOn Ym Y (Metric.closedBall (0 : ℂ) 1)ᶜ ∧
      ∀ ζ ∈ Metric.sphere (0 : ℂ) 1, Yp ζ = Ym ζ * jumpMatrixY w m r ζ) ∧
    (∃ Y2 : Matrix (Fin 3) (Fin 3) ℂ, Y2 2 0 ≠ 0 ∧
      ∀ i j : Fin 3,
        (fun z : ℂ ↦ (Y z * (matrixLambda m z)⁻¹ -
          (1 + z⁻¹ • matrixY1Inf + z ^ (-2 : ℤ) • Y2)) i j)
          =O[Bornology.cobounded ℂ] (fun z : ℂ ↦ z ^ (-3 : ℤ)))

/-- Definitional formula for `IsYRHPSolution`. -/
theorem IsYRHPSolution_def (w : ℂ → ℂ) (m : ℕ) (r : ℤ)
    (Y : ℂ → Matrix (Fin 3) (Fin 3) ℂ) :
    IsYRHPSolution w m r Y ↔
      1 ≤ m ∧
        (∀ i j : Fin 3, DifferentiableOn ℂ (fun z ↦ Y z i j) (Metric.sphere (0 : ℂ) 1)ᶜ) ∧
        (∃ Yp Ym : ℂ → Matrix (Fin 3) (Fin 3) ℂ,
          ContinuousOn Yp (Metric.closedBall (0 : ℂ) 1) ∧
          Set.EqOn Yp Y (Metric.ball (0 : ℂ) 1) ∧
          ContinuousOn Ym (Metric.ball (0 : ℂ) 1)ᶜ ∧
          Set.EqOn Ym Y (Metric.closedBall (0 : ℂ) 1)ᶜ ∧
          ∀ ζ ∈ Metric.sphere (0 : ℂ) 1, Yp ζ = Ym ζ * jumpMatrixY w m r ζ) ∧
        (∃ Y2 : Matrix (Fin 3) (Fin 3) ℂ, Y2 2 0 ≠ 0 ∧
          ∀ i j : Fin 3,
            (fun z : ℂ ↦ (Y z * (matrixLambda m z)⁻¹ -
              (1 + z⁻¹ • matrixY1Inf + z ^ (-2 : ℤ) • Y2)) i j)
              =O[Bornology.cobounded ℂ] (fun z : ℂ ↦ z ^ (-3 : ℤ))) := by
  unfold IsYRHPSolution; rfl

private lemma isBigO_zpow_neg_three_cobounded :
    (fun z : ℂ ↦ z ^ (-3 : ℤ)) =O[Bornology.cobounded ℂ] (fun z : ℂ ↦ z ^ (-2 : ℤ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, ?_⟩
  filter_upwards [isBounded_def.mp
    (isBounded_closedBall : Bornology.IsBounded (Metric.closedBall (0 : ℂ) 1))] with z hz
  rw [Set.mem_compl_iff, mem_closedBall_zero_iff, not_le] at hz
  have hzpos : 0 < ‖z‖ := lt_trans zero_lt_one hz
  rw [one_mul, norm_zpow, norm_zpow]
  exact zpow_le_zpow_right₀ hz.le (by norm_num)

/-- A full `IsYRHPSolution` satisfies `IsYRHPSolutionCore`. -/
theorem IsYRHPSolution.toCore {w : ℂ → ℂ} {m : ℕ} {r : ℤ}
    {Y : ℂ → Matrix (Fin 3) (Fin 3) ℂ} (h : IsYRHPSolution w m r Y) :
    IsYRHPSolutionCore w m r Y := by
  rw [IsYRHPSolution_def] at h
  rw [IsYRHPSolutionCore_def]
  rcases h with ⟨hm, hdiff, hbdry, Y2, _, hO⟩
  refine ⟨hm, hdiff, hbdry, fun i j ↦ ?_⟩
  have h1 := (hO i j).trans isBigO_zpow_neg_three_cobounded
  have h2 : (fun z : ℂ ↦ z ^ (-2 : ℤ) * Y2 i j) =O[Bornology.cobounded ℂ]
      (fun z : ℂ ↦ z ^ (-2 : ℤ)) := by
    have hmul : (fun z : ℂ ↦ z ^ (-2 : ℤ) * Y2 i j) = fun z : ℂ ↦ Y2 i j * z ^ (-2 : ℤ) := by
      ext z; ring
    rw [hmul]
    exact (Asymptotics.isBigO_refl (fun z : ℂ ↦ z ^ (-2 : ℤ)) _).const_mul_left (Y2 i j)
  simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h1.add h2

/-- Core $j-2k$ Riemann--Hilbert problem conditions (**RH-X1**, **RH-X2**, and first-order
normalization at infinity in **RH-X3**). -/
def IsXRHPSolutionCore (w : ℂ → ℂ) (m : ℕ) (s : ℤ)
    (X : ℂ → Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  1 ≤ m ∧
    (∀ i j : Fin 3, DifferentiableOn ℂ (fun z ↦ X z i j) (Metric.sphere (0 : ℂ) 1)ᶜ) ∧
    (∃ Xp Xm : ℂ → Matrix (Fin 3) (Fin 3) ℂ,
      ContinuousOn Xp (Metric.closedBall (0 : ℂ) 1) ∧
      Set.EqOn Xp X (Metric.ball (0 : ℂ) 1) ∧
      ContinuousOn Xm (Metric.ball (0 : ℂ) 1)ᶜ ∧
      Set.EqOn Xm X (Metric.closedBall (0 : ℂ) 1)ᶜ ∧
      ∀ ζ ∈ Metric.sphere (0 : ℂ) 1, Xp ζ = Xm ζ * jumpMatrixX w m s ζ) ∧
    (∀ i j : Fin 3,
      (fun z : ℂ ↦ (X z * (matrixLambda m z)⁻¹ - (1 + z⁻¹ • matrixX1Inf)) i j)
        =O[Bornology.cobounded ℂ] (fun z : ℂ ↦ z ^ (-2 : ℤ)))

/-- Definitional formula for `IsXRHPSolutionCore`. -/
theorem IsXRHPSolutionCore_def (w : ℂ → ℂ) (m : ℕ) (s : ℤ)
    (X : ℂ → Matrix (Fin 3) (Fin 3) ℂ) :
    IsXRHPSolutionCore w m s X ↔
      1 ≤ m ∧
        (∀ i j : Fin 3, DifferentiableOn ℂ (fun z ↦ X z i j) (Metric.sphere (0 : ℂ) 1)ᶜ) ∧
        (∃ Xp Xm : ℂ → Matrix (Fin 3) (Fin 3) ℂ,
          ContinuousOn Xp (Metric.closedBall (0 : ℂ) 1) ∧
          Set.EqOn Xp X (Metric.ball (0 : ℂ) 1) ∧
          ContinuousOn Xm (Metric.ball (0 : ℂ) 1)ᶜ ∧
          Set.EqOn Xm X (Metric.closedBall (0 : ℂ) 1)ᶜ ∧
          ∀ ζ ∈ Metric.sphere (0 : ℂ) 1, Xp ζ = Xm ζ * jumpMatrixX w m s ζ) ∧
        (∀ i j : Fin 3,
          (fun z : ℂ ↦ (X z * (matrixLambda m z)⁻¹ - (1 + z⁻¹ • matrixX1Inf)) i j)
            =O[Bornology.cobounded ℂ] (fun z : ℂ ↦ z ^ (-2 : ℤ))) := by
  unfold IsXRHPSolutionCore; rfl

/-- Full $j-2k$ Riemann--Hilbert problem conditions (**RH-X1**--**RH-X3**), including the
$O(z^{-3})$ expansion, the refined third-column expansion with $\boldsymbol{\phi}$, and the
three rank-$3$ nondegeneracy conditions on $\boldsymbol{v}_0, \boldsymbol{v}_1, \boldsymbol{v}_2,
\boldsymbol{e}_3, \boldsymbol{\phi}$. -/
def IsXRHPSolution (w : ℂ → ℂ) (m : ℕ) (s : ℤ)
    (X : ℂ → Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  1 ≤ m ∧
    (∀ i j : Fin 3, DifferentiableOn ℂ (fun z ↦ X z i j) (Metric.sphere (0 : ℂ) 1)ᶜ) ∧
    (∃ Xp Xm : ℂ → Matrix (Fin 3) (Fin 3) ℂ,
      ContinuousOn Xp (Metric.closedBall (0 : ℂ) 1) ∧
      Set.EqOn Xp X (Metric.ball (0 : ℂ) 1) ∧
      ContinuousOn Xm (Metric.ball (0 : ℂ) 1)ᶜ ∧
      Set.EqOn Xm X (Metric.closedBall (0 : ℂ) 1)ᶜ ∧
      ∀ ζ ∈ Metric.sphere (0 : ℂ) 1, Xp ζ = Xm ζ * jumpMatrixX w m s ζ) ∧
    (∃ X2 : Matrix (Fin 3) (Fin 3) ℂ,
      ∀ i j : Fin 3,
        (fun z : ℂ ↦ (X z * (matrixLambda m z)⁻¹ -
          (1 + z⁻¹ • matrixX1Inf + z ^ (-2 : ℤ) • X2)) i j)
          =O[Bornology.cobounded ℂ] (fun z : ℂ ↦ z ^ (-3 : ℤ))) ∧
    (∃ φ : Fin 3 → ℂ,
      (∀ i : Fin 3,
        (fun z : ℂ ↦ z ^ (4 * (m : ℤ) - 2) * X z i 2 -
          (if i = 2 then (1 : ℂ) else 0) - φ i * z ^ (-2 : ℤ))
          =O[Bornology.cobounded ℂ] (fun z : ℂ ↦ z ^ (-4 : ℤ))) ∧
      let v : ℕ → Fin 3 → ℂ :=
        fun j i ↦ (Nat.factorial j : ℂ)⁻¹ * iteratedDeriv j (fun z ↦ X z i 0) 0
      let e3 : Fin 3 → ℂ := fun i ↦ if i = 2 then 1 else 0
      let cols : (Fin 3 → ℂ) → (Fin 3 → ℂ) → (Fin 3 → ℂ) → Matrix (Fin 3) (Fin 3) ℂ :=
        fun c0 c1 c2 ↦ Matrix.of fun i j ↦ match j with | 0 => c0 i | 1 => c1 i | 2 => c2 i
      (cols (v 0) e3 φ).rank = 3 ∧
      (cols (v 0) (v 1) e3).rank = 3 ∧
      (cols (v 0) (v 1) (v 2)).rank = 3)

/-- Definitional formula for `IsXRHPSolution`. -/
theorem IsXRHPSolution_def (w : ℂ → ℂ) (m : ℕ) (s : ℤ)
    (X : ℂ → Matrix (Fin 3) (Fin 3) ℂ) :
    IsXRHPSolution w m s X ↔
      1 ≤ m ∧
        (∀ i j : Fin 3, DifferentiableOn ℂ (fun z ↦ X z i j) (Metric.sphere (0 : ℂ) 1)ᶜ) ∧
        (∃ Xp Xm : ℂ → Matrix (Fin 3) (Fin 3) ℂ,
          ContinuousOn Xp (Metric.closedBall (0 : ℂ) 1) ∧
          Set.EqOn Xp X (Metric.ball (0 : ℂ) 1) ∧
          ContinuousOn Xm (Metric.ball (0 : ℂ) 1)ᶜ ∧
          Set.EqOn Xm X (Metric.closedBall (0 : ℂ) 1)ᶜ ∧
          ∀ ζ ∈ Metric.sphere (0 : ℂ) 1, Xp ζ = Xm ζ * jumpMatrixX w m s ζ) ∧
        (∃ X2 : Matrix (Fin 3) (Fin 3) ℂ,
          ∀ i j : Fin 3,
            (fun z : ℂ ↦ (X z * (matrixLambda m z)⁻¹ -
              (1 + z⁻¹ • matrixX1Inf + z ^ (-2 : ℤ) • X2)) i j)
              =O[Bornology.cobounded ℂ] (fun z : ℂ ↦ z ^ (-3 : ℤ))) ∧
        (∃ φ : Fin 3 → ℂ,
          (∀ i : Fin 3,
            (fun z : ℂ ↦ z ^ (4 * (m : ℤ) - 2) * X z i 2 -
              (if i = 2 then (1 : ℂ) else 0) - φ i * z ^ (-2 : ℤ))
              =O[Bornology.cobounded ℂ] (fun z : ℂ ↦ z ^ (-4 : ℤ))) ∧
          let v : ℕ → Fin 3 → ℂ :=
            fun j i ↦ (Nat.factorial j : ℂ)⁻¹ * iteratedDeriv j (fun z ↦ X z i 0) 0
          let e3 : Fin 3 → ℂ := fun i ↦ if i = 2 then 1 else 0
          let cols : (Fin 3 → ℂ) → (Fin 3 → ℂ) → (Fin 3 → ℂ) → Matrix (Fin 3) (Fin 3) ℂ :=
            fun c0 c1 c2 ↦ Matrix.of fun i j ↦ match j with | 0 => c0 i | 1 => c1 i | 2 => c2 i
          (cols (v 0) e3 φ).rank = 3 ∧
          (cols (v 0) (v 1) e3).rank = 3 ∧
          (cols (v 0) (v 1) (v 2)).rank = 3) := by
  unfold IsXRHPSolution; rfl

/-- A full `IsXRHPSolution` satisfies `IsXRHPSolutionCore`. -/
theorem IsXRHPSolution.toCore {w : ℂ → ℂ} {m : ℕ} {s : ℤ}
    {X : ℂ → Matrix (Fin 3) (Fin 3) ℂ} (h : IsXRHPSolution w m s X) :
    IsXRHPSolutionCore w m s X := by
  rw [IsXRHPSolution_def] at h
  rw [IsXRHPSolutionCore_def]
  rcases h with ⟨hm, hdiff, hbdry, ⟨X2, hO⟩, _⟩
  refine ⟨hm, hdiff, hbdry, fun i j ↦ ?_⟩
  have h1 := (hO i j).trans isBigO_zpow_neg_three_cobounded
  have h2 : (fun z : ℂ ↦ z ^ (-2 : ℤ) * X2 i j) =O[Bornology.cobounded ℂ]
      (fun z : ℂ ↦ z ^ (-2 : ℤ)) := by
    have hmul : (fun z : ℂ ↦ z ^ (-2 : ℤ) * X2 i j) = fun z : ℂ ↦ X2 i j * z ^ (-2 : ℤ) := by
      ext z; ring
    rw [hmul]
    exact (Asymptotics.isBigO_refl (fun z : ℂ ↦ z ^ (-2 : ℤ)) _).const_mul_left (X2 i j)
  simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h1.add h2

end RHPPredicates

end Papers.arxiv_2607_00231
