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

public import Papers.arxiv_2607_00231.Polynomials

import Mathlib.Tactic.Ring

/-!
# Recurrence, Basis-Multiplication, and RHP Normalization Coefficients

Pure-degree recurrence coefficients ($\delta_n^{(r)}, \eta_n^{(r)}, \beta_n^{(r)},
\alpha_n^{(r)}$), multiplication-by-$z$ and -$z^2$ coefficients ($\mathscr{A}, \mathscr{B},
\mathscr{C}, \mathscr{D}$), asymptotic constants ($\mathfrak{g}_n^{(r)}, \mathfrak{h}_n^{(r)}$),
and RHP normalization matrices $\boldsymbol{A}_m(r)$, $\boldsymbol{B}_m(s)$ and generic-weight
determinant ratio, following Gharakhloo and Witte (`arXiv:2607.00231v1`).

## Main declarations

* `recCoeffDelta`, `recCoeffEta`, `recCoeffBeta`, `recCoeffAlpha`: third-order pure-degree
  recurrence coefficients for the $2j-k$ system.
* `seqSubLead`, `seqMultA0`--`seqMultC2`, `multCoeffA0`--`multCoeffD2`: multiplication-action
  coefficients in monic polynomial bases.
* `gCoeff`, `hCoeff`, `matrixA`, `matrixB`, `genericWeightDet`: normalization matrices and
  coefficients for the $2j-k$ and $j-2k$ Riemann--Hilbert problems.

## Source correspondence

* Section 2 Eqs. (56)--(59): `recCoeffDelta`, `recCoeffEta`, `recCoeffBeta`,
  `recCoeffAlpha`.
* Section 3 Eqs. (105)--(111), Eqs. (128)--(135): `multCoeffA0`--`D2`.
* Section 1 Eqs. (23)--(27), Eqs. (35)--(38), and
  Section 6 Eq. (194): `gCoeff`, `hCoeff`, `matrixA`, `matrixB`, `genericWeightDet`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_00231

/-! ### Recurrence and Multiplication Coefficients -/

section RecurrenceAndMult

variable {K : Type*} [Field K]

/-- Pure-degree recurrence coefficient $\delta_n^{(r)} = -h_n^{(r-1)} / h_n^{(r)}$. -/
def recCoeffDelta (w : ℤ → K) (r : ℤ) (n : ℕ) : K :=
  -normH w (r - 1) n / normH w r n

/-- Definitional formula for `recCoeffDelta`. -/
theorem recCoeffDelta_def (w : ℤ → K) (r : ℤ) (n : ℕ) :
    recCoeffDelta w r n = -normH w (r - 1) n / normH w r n := by
  unfold recCoeffDelta; rfl

@[simp, grind =] theorem recCoeffDelta_zero (w : ℤ → K) (r : ℤ) :
    recCoeffDelta w r 0 = -w (r - 1) / w r := by
  simp [recCoeffDelta_def]

/-- Pure-degree recurrence coefficient $\eta_n^{(r)} = D_n^{(r+2)} D_{n+1}^{(r-1)} /
(D_{n+1}^{(r)} D_n^{(r+1)})$. -/
def recCoeffEta (w : ℤ → K) (r : ℤ) (n : ℕ) : K :=
  (detD w (r + 2) n * detD w (r - 1) (n + 1)) / (detD w r (n + 1) * detD w (r + 1) n)

/-- Definitional formula for `recCoeffEta`. -/
theorem recCoeffEta_def (w : ℤ → K) (r : ℤ) (n : ℕ) :
    recCoeffEta w r n =
      (detD w (r + 2) n * detD w (r - 1) (n + 1)) / (detD w r (n + 1) * detD w (r + 1) n) := by
  unfold recCoeffEta; rfl

@[simp, grind =] theorem recCoeffEta_zero (w : ℤ → K) (r : ℤ) :
    recCoeffEta w r 0 = w (r - 1) / w r := by
  simp [recCoeffEta_def]

/-- Pure-degree recurrence coefficient $\beta_n^{(r)} = -h_n^{(r+2)} / h_n^{(r)}$. -/
def recCoeffBeta (w : ℤ → K) (r : ℤ) (n : ℕ) : K :=
  -normH w (r + 2) n / normH w r n

/-- Definitional formula for `recCoeffBeta`. -/
theorem recCoeffBeta_def (w : ℤ → K) (r : ℤ) (n : ℕ) :
    recCoeffBeta w r n = -normH w (r + 2) n / normH w r n := by
  unfold recCoeffBeta; rfl

@[simp, grind =] theorem recCoeffBeta_zero (w : ℤ → K) (r : ℤ) :
    recCoeffBeta w r 0 = -w (r + 2) / w r := by
  simp [recCoeffBeta_def]

/-- Pure-degree recurrence coefficient $\alpha_n^{(r)} = D_n^{(r-1)} D_{n+1}^{(r+2)} /
(D_{n+1}^{(r)} D_n^{(r+1)})$. -/
def recCoeffAlpha (w : ℤ → K) (r : ℤ) (n : ℕ) : K :=
  (detD w (r - 1) n * detD w (r + 2) (n + 1)) / (detD w r (n + 1) * detD w (r + 1) n)

/-- Definitional formula for `recCoeffAlpha`. -/
theorem recCoeffAlpha_def (w : ℤ → K) (r : ℤ) (n : ℕ) :
    recCoeffAlpha w r n =
      (detD w (r - 1) n * detD w (r + 2) (n + 1)) / (detD w r (n + 1) * detD w (r + 1) n) := by
  unfold recCoeffAlpha; rfl

@[simp, grind =] theorem recCoeffAlpha_zero (w : ℤ → K) (r : ℤ) :
    recCoeffAlpha w r 0 = w (r + 2) / w r := by
  simp [recCoeffAlpha_def]

/-- Subleading coefficient `(P n).coeff (n - j)` for an arbitrary sequence `P : ℕ → Polynomial K`
when `j ≤ n`, and `0` otherwise. -/
noncomputable def seqSubLead (P : ℕ → Polynomial K) (n j : ℕ) : K :=
  if j ≤ n then (P n).coeff (n - j) else 0

/-- Definitional formula for `seqSubLead`. -/
theorem seqSubLead_def (P : ℕ → Polynomial K) (n j : ℕ) :
    seqSubLead P n j = if j ≤ n then (P n).coeff (n - j) else 0 := by
  unfold seqSubLead; rfl

@[simp, grind =] theorem seqSubLead_of_le (P : ℕ → Polynomial K) {n j : ℕ} (h : j ≤ n) :
    seqSubLead P n j = (P n).coeff (n - j) := by
  rw [seqSubLead_def, ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn h))]

@[simp, grind =] theorem seqSubLead_of_gt (P : ℕ → Polynomial K) {n j : ℕ} (h : n < j) :
    seqSubLead P n j = 0 := by
  rw [seqSubLead_def, ite_eq_right_iff.mpr (fun hn ↦ False.elim (Nat.not_le.mpr h hn))]

@[simp, grind =] theorem seqSubLead_polyP (w : ℤ → K) (r : ℤ) (n j : ℕ) :
    seqSubLead (polyP w r) n j = subLeadP w r n j := by
  rw [seqSubLead_def, subLeadP_def]

@[simp, grind =] theorem seqSubLead_polyQ (w : ℤ → K) (r : ℤ) (n j : ℕ) :
    seqSubLead (polyQ w r) n j = subLeadQ w r n j := by
  rw [seqSubLead_def, subLeadQ_def]

@[simp, grind =] theorem seqSubLead_polyR (w : ℤ → K) (s : ℤ) (n j : ℕ) :
    seqSubLead (polyR w s) n j = subLeadR w s n j := by
  rw [seqSubLead_def, subLeadR_def]

@[simp, grind =] theorem seqSubLead_polyS (w : ℤ → K) (s : ℤ) (n j : ℕ) :
    seqSubLead (polyS w s) n j = subLeadS w s n j := by
  rw [seqSubLead_def, subLeadS_def]

/-- First $z$-multiplication coefficient for a monic polynomial sequence `P`. -/
noncomputable def seqMultA0 (P : ℕ → Polynomial K) (n : ℕ) : K :=
  seqSubLead P n 1 - seqSubLead P (n + 1) 1

/-- Definitional formula for `seqMultA0`. -/
theorem seqMultA0_def (P : ℕ → Polynomial K) (n : ℕ) :
    seqMultA0 P n = seqSubLead P n 1 - seqSubLead P (n + 1) 1 := by
  unfold seqMultA0; rfl

/-- Second $z$-multiplication coefficient for a monic polynomial sequence `P`. -/
noncomputable def seqMultA1 (P : ℕ → Polynomial K) (n : ℕ) : K :=
  seqSubLead P n 1 * seqSubLead P (n + 1) 1 - (seqSubLead P n 1) ^ 2 +
    seqSubLead P n 2 - seqSubLead P (n + 1) 2

/-- Definitional formula for `seqMultA1`. -/
theorem seqMultA1_def (P : ℕ → Polynomial K) (n : ℕ) :
    seqMultA1 P n = seqSubLead P n 1 * seqSubLead P (n + 1) 1 - (seqSubLead P n 1) ^ 2 +
      seqSubLead P n 2 - seqSubLead P (n + 1) 2 := by
  unfold seqMultA1; rfl

/-- Third $z$-multiplication coefficient for a monic polynomial sequence `P`. -/
noncomputable def seqMultA2 (P : ℕ → Polynomial K) (n : ℕ) : K :=
  (seqSubLead P n 1 - seqSubLead P (n + 1) 1) *
      (seqSubLead P n 1 * seqSubLead P (n - 1) 1 - seqSubLead P n 2) -
    seqSubLead P (n - 1) 1 * (seqSubLead P n 2 - seqSubLead P (n + 1) 2) +
    seqSubLead P n 3 - seqSubLead P (n + 1) 3

/-- Definitional formula for `seqMultA2`. -/
theorem seqMultA2_def (P : ℕ → Polynomial K) (n : ℕ) :
    seqMultA2 P n =
      (seqSubLead P n 1 - seqSubLead P (n + 1) 1) *
          (seqSubLead P n 1 * seqSubLead P (n - 1) 1 - seqSubLead P n 2) -
        seqSubLead P (n - 1) 1 * (seqSubLead P n 2 - seqSubLead P (n + 1) 2) +
        seqSubLead P n 3 - seqSubLead P (n + 1) 3 := by
  unfold seqMultA2; rfl

/-- First $z^2$-multiplication coefficient for a monic polynomial sequence `P`. -/
noncomputable def seqMultC0 (P : ℕ → Polynomial K) (n : ℕ) : K :=
  seqSubLead P n 1 - seqSubLead P (n + 2) 1

/-- Definitional formula for `seqMultC0`. -/
theorem seqMultC0_def (P : ℕ → Polynomial K) (n : ℕ) :
    seqMultC0 P n = seqSubLead P n 1 - seqSubLead P (n + 2) 1 := by
  unfold seqMultC0; rfl

/-- Second $z^2$-multiplication coefficient for a monic polynomial sequence `P`. -/
noncomputable def seqMultC1 (P : ℕ → Polynomial K) (n : ℕ) : K :=
  seqSubLead P (n + 1) 1 * seqSubLead P (n + 2) 1 - seqSubLead P (n + 2) 2 -
    seqSubLead P n 1 * seqSubLead P (n + 1) 1 + seqSubLead P n 2

/-- Definitional formula for `seqMultC1`. -/
theorem seqMultC1_def (P : ℕ → Polynomial K) (n : ℕ) :
    seqMultC1 P n =
      seqSubLead P (n + 1) 1 * seqSubLead P (n + 2) 1 - seqSubLead P (n + 2) 2 -
        seqSubLead P n 1 * seqSubLead P (n + 1) 1 + seqSubLead P n 2 := by
  unfold seqMultC1; rfl

/-- Third $z^2$-multiplication coefficient for a monic polynomial sequence `P`. -/
noncomputable def seqMultC2 (P : ℕ → Polynomial K) (n : ℕ) : K :=
  seqSubLead P (n + 1) 1 * (seqSubLead P n 1) ^ 2 -
    (seqSubLead P n 2 + seqSubLead P (n + 1) 2 +
      seqSubLead P (n + 1) 1 * seqSubLead P (n + 2) 1 - seqSubLead P (n + 2) 2) *
      seqSubLead P n 1 +
    seqSubLead P n 3 + seqSubLead P (n + 1) 2 * seqSubLead P (n + 2) 1 -
    seqSubLead P (n + 2) 3

/-- Definitional formula for `seqMultC2`. -/
theorem seqMultC2_def (P : ℕ → Polynomial K) (n : ℕ) :
    seqMultC2 P n =
      seqSubLead P (n + 1) 1 * (seqSubLead P n 1) ^ 2 -
        (seqSubLead P n 2 + seqSubLead P (n + 1) 2 +
          seqSubLead P (n + 1) 1 * seqSubLead P (n + 2) 1 - seqSubLead P (n + 2) 2) *
          seqSubLead P n 1 +
        seqSubLead P n 3 + seqSubLead P (n + 1) 2 * seqSubLead P (n + 2) 1 -
        seqSubLead P (n + 2) 3 := by
  unfold seqMultC2; rfl

/-- Multiplication-by-$z$ coefficient $\mathscr{A}_{n,0}^{(r)}$ in the $P$-basis. -/
noncomputable def multCoeffA0 (w : ℤ → K) (r : ℤ) (n : ℕ) : K := seqMultA0 (polyP w r) n

/-- Definitional formula for `multCoeffA0`. -/
theorem multCoeffA0_def (w : ℤ → K) (r : ℤ) (n : ℕ) :
    multCoeffA0 w r n = seqMultA0 (polyP w r) n := by
  unfold multCoeffA0; rfl

/-- Multiplication-by-$z$ coefficient $\mathscr{A}_{n,1}^{(r)}$ in the $P$-basis. -/
noncomputable def multCoeffA1 (w : ℤ → K) (r : ℤ) (n : ℕ) : K := seqMultA1 (polyP w r) n

/-- Definitional formula for `multCoeffA1`. -/
theorem multCoeffA1_def (w : ℤ → K) (r : ℤ) (n : ℕ) :
    multCoeffA1 w r n = seqMultA1 (polyP w r) n := by
  unfold multCoeffA1; rfl

/-- Multiplication-by-$z$ coefficient $\mathscr{A}_{n,2}^{(r)}$ in the $P$-basis. -/
noncomputable def multCoeffA2 (w : ℤ → K) (r : ℤ) (n : ℕ) : K := seqMultA2 (polyP w r) n

/-- Definitional formula for `multCoeffA2`. -/
theorem multCoeffA2_def (w : ℤ → K) (r : ℤ) (n : ℕ) :
    multCoeffA2 w r n = seqMultA2 (polyP w r) n := by
  unfold multCoeffA2; rfl

/-- Multiplication-by-$z$ coefficient $\mathscr{B}_{n,0}^{(r)}$ in the $Q$-basis. -/
noncomputable def multCoeffB0 (w : ℤ → K) (r : ℤ) (n : ℕ) : K := seqMultA0 (polyQ w r) n

/-- Definitional formula for `multCoeffB0`. -/
theorem multCoeffB0_def (w : ℤ → K) (r : ℤ) (n : ℕ) :
    multCoeffB0 w r n = seqMultA0 (polyQ w r) n := by
  unfold multCoeffB0; rfl

/-- Multiplication-by-$z$ coefficient $\mathscr{B}_{n,1}^{(r)}$ in the $Q$-basis. -/
noncomputable def multCoeffB1 (w : ℤ → K) (r : ℤ) (n : ℕ) : K := seqMultA1 (polyQ w r) n

/-- Definitional formula for `multCoeffB1`. -/
theorem multCoeffB1_def (w : ℤ → K) (r : ℤ) (n : ℕ) :
    multCoeffB1 w r n = seqMultA1 (polyQ w r) n := by
  unfold multCoeffB1; rfl

/-- Multiplication-by-$z$ coefficient $\mathscr{B}_{n,2}^{(r)}$ in the $Q$-basis. -/
noncomputable def multCoeffB2 (w : ℤ → K) (r : ℤ) (n : ℕ) : K := seqMultA2 (polyQ w r) n

/-- Definitional formula for `multCoeffB2`. -/
theorem multCoeffB2_def (w : ℤ → K) (r : ℤ) (n : ℕ) :
    multCoeffB2 w r n = seqMultA2 (polyQ w r) n := by
  unfold multCoeffB2; rfl

/-- Multiplication-by-$z^2$ coefficient $\mathscr{C}_{n,0}^{(r)}$ in the $P$-basis. -/
noncomputable def multCoeffC0 (w : ℤ → K) (r : ℤ) (n : ℕ) : K := seqMultC0 (polyP w r) n

/-- Definitional formula for `multCoeffC0`. -/
theorem multCoeffC0_def (w : ℤ → K) (r : ℤ) (n : ℕ) :
    multCoeffC0 w r n = seqMultC0 (polyP w r) n := by
  unfold multCoeffC0; rfl

/-- Multiplication-by-$z^2$ coefficient $\mathscr{C}_{n,1}^{(r)}$ in the $P$-basis. -/
noncomputable def multCoeffC1 (w : ℤ → K) (r : ℤ) (n : ℕ) : K := seqMultC1 (polyP w r) n

/-- Definitional formula for `multCoeffC1`. -/
theorem multCoeffC1_def (w : ℤ → K) (r : ℤ) (n : ℕ) :
    multCoeffC1 w r n = seqMultC1 (polyP w r) n := by
  unfold multCoeffC1; rfl

/-- Multiplication-by-$z^2$ coefficient $\mathscr{C}_{n,2}^{(r)}$ in the $P$-basis. -/
noncomputable def multCoeffC2 (w : ℤ → K) (r : ℤ) (n : ℕ) : K := seqMultC2 (polyP w r) n

/-- Definitional formula for `multCoeffC2`. -/
theorem multCoeffC2_def (w : ℤ → K) (r : ℤ) (n : ℕ) :
    multCoeffC2 w r n = seqMultC2 (polyP w r) n := by
  unfold multCoeffC2; rfl

/-- Multiplication-by-$z^2$ coefficient $\mathscr{D}_{n,0}^{(r)}$ in the $Q$-basis. -/
noncomputable def multCoeffD0 (w : ℤ → K) (r : ℤ) (n : ℕ) : K := seqMultC0 (polyQ w r) n

/-- Definitional formula for `multCoeffD0`. -/
theorem multCoeffD0_def (w : ℤ → K) (r : ℤ) (n : ℕ) :
    multCoeffD0 w r n = seqMultC0 (polyQ w r) n := by
  unfold multCoeffD0; rfl

/-- Multiplication-by-$z^2$ coefficient $\mathscr{D}_{n,1}^{(r)}$ in the $Q$-basis. -/
noncomputable def multCoeffD1 (w : ℤ → K) (r : ℤ) (n : ℕ) : K := seqMultC1 (polyQ w r) n

/-- Definitional formula for `multCoeffD1`. -/
theorem multCoeffD1_def (w : ℤ → K) (r : ℤ) (n : ℕ) :
    multCoeffD1 w r n = seqMultC1 (polyQ w r) n := by
  unfold multCoeffD1; rfl

/-- Multiplication-by-$z^2$ coefficient $\mathscr{D}_{n,2}^{(r)}$ in the $Q$-basis. -/
noncomputable def multCoeffD2 (w : ℤ → K) (r : ℤ) (n : ℕ) : K := seqMultC2 (polyQ w r) n

/-- Definitional formula for `multCoeffD2`. -/
theorem multCoeffD2_def (w : ℤ → K) (r : ℤ) (n : ℕ) :
    multCoeffD2 w r n = seqMultC2 (polyQ w r) n := by
  unfold multCoeffD2; rfl

/-- Leading normalization coefficient $\mathfrak{g}_n^{(r)} = -2(-1)^n D_{n+1}^{(r-2)} / D_n^{(r)}$
in the large-$z$ expansion of $G_n(z; r)$. -/
def gCoeff (w : ℤ → K) (r : ℤ) (n : ℕ) : K :=
  -2 * (-1 : K) ^ n * (detD w (r - 2) (n + 1) / detD w r n)

/-- Definitional formula for `gCoeff`. -/
theorem gCoeff_def (w : ℤ → K) (r : ℤ) (n : ℕ) :
    gCoeff w r n = -2 * (-1 : K) ^ n * (detD w (r - 2) (n + 1) / detD w r n) := by
  unfold gCoeff; rfl

@[simp, grind =] theorem gCoeff_zero (w : ℤ → K) (r : ℤ) :
    gCoeff w r 0 = -2 * w (r - 2) := by
  simp [gCoeff_def]

/-- Subleading normalization coefficient $\mathfrak{h}_n^{(r)} = -2(-1)^n
\overset{\circ}{D}_{n+1}^{(r)} / D_n^{(r)}$ in the large-$z$ expansion of $G_n(z; r)$. -/
def hCoeff (w : ℤ → K) (r : ℤ) (n : ℕ) : K :=
  -2 * (-1 : K) ^ n * (circDetD w r (n + 1) / detD w r n)

/-- Definitional formula for `hCoeff`. -/
theorem hCoeff_def (w : ℤ → K) (r : ℤ) (n : ℕ) :
    hCoeff w r n = -2 * (-1 : K) ^ n * (circDetD w r (n + 1) / detD w r n) := by
  unfold hCoeff; rfl

@[simp, grind =] theorem hCoeff_zero (w : ℤ → K) (r : ℤ) :
    hCoeff w r 0 = -2 * w (r - 4) := by
  simp [hCoeff_def]

/-- Normalization matrix $\boldsymbol{A}_m(r)$ for the $2j-k$ Riemann--Hilbert problem. -/
noncomputable def matrixA (w : ℤ → K) (r : ℤ) (m : ℕ) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => subLeadP w r (2 * m) 1
    | 0, 2 => gCoeff w r (2 * m)
    | 1, 0 => 0
    | 1, 1 => 1
    | 1, 2 => gCoeff w r (2 * m - 1)
    | 2, 0 => 0
    | 2, 1 => 0
    | 2, 2 => gCoeff w r (2 * m - 2)

/-- Definitional formula for `matrixA`. -/
theorem matrixA_def (w : ℤ → K) (r : ℤ) (m : ℕ) :
    matrixA w r m = Matrix.of fun i j : Fin 3 ↦
      match i, j with
      | 0, 0 => 1
      | 0, 1 => subLeadP w r (2 * m) 1
      | 0, 2 => gCoeff w r (2 * m)
      | 1, 0 => 0
      | 1, 1 => 1
      | 1, 2 => gCoeff w r (2 * m - 1)
      | 2, 0 => 0
      | 2, 1 => 0
      | 2, 2 => gCoeff w r (2 * m - 2) := by
  unfold matrixA; rfl

@[simp, grind =] theorem matrixA_apply (w : ℤ → K) (r : ℤ) (m : ℕ) (i j : Fin 3) :
    matrixA w r m i j =
      match i, j with
      | 0, 0 => 1
      | 0, 1 => subLeadP w r (2 * m) 1
      | 0, 2 => gCoeff w r (2 * m)
      | 1, 0 => 0
      | 1, 1 => 1
      | 1, 2 => gCoeff w r (2 * m - 1)
      | 2, 0 => 0
      | 2, 1 => 0
      | 2, 2 => gCoeff w r (2 * m - 2) := by
  unfold matrixA; rfl

/-- Determinant of `matrixA`: $\det \boldsymbol{A}_m(r) = \mathfrak{g}_{2m-2}^{(r)}$. -/
@[simp, grind =] theorem matrixA_det (w : ℤ → K) (r : ℤ) (m : ℕ) :
    (matrixA w r m).det = gCoeff w r (2 * m - 2) := by
  simp [matrixA_def, Matrix.det_fin_three]

/-- Normalization matrix $\boldsymbol{B}_m(s)$ for the $j-2k$ Riemann--Hilbert problem. -/
noncomputable def matrixB (w : ℤ → K) (s : ℤ) (m : ℕ) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | 0, 0 => (polyS w s (2 * m)).eval 0
    | 0, 1 => (polyS w s (2 * m)).derivative.eval 0
    | 0, 2 => 0
    | 1, 0 => (polyS w s (2 * m - 1)).eval 0
    | 1, 1 => (polyS w s (2 * m - 1)).derivative.eval 0
    | 1, 2 => 0
    | 2, 0 => (polyS w s (2 * m - 2)).eval 0
    | 2, 1 => (polyS w s (2 * m - 2)).derivative.eval 0
    | 2, 2 => -2 * normG w s (2 * m - 2)

/-- Definitional formula for `matrixB`. -/
theorem matrixB_def (w : ℤ → K) (s : ℤ) (m : ℕ) :
    matrixB w s m = Matrix.of fun i j : Fin 3 ↦
      match i, j with
      | 0, 0 => (polyS w s (2 * m)).eval 0
      | 0, 1 => (polyS w s (2 * m)).derivative.eval 0
      | 0, 2 => 0
      | 1, 0 => (polyS w s (2 * m - 1)).eval 0
      | 1, 1 => (polyS w s (2 * m - 1)).derivative.eval 0
      | 1, 2 => 0
      | 2, 0 => (polyS w s (2 * m - 2)).eval 0
      | 2, 1 => (polyS w s (2 * m - 2)).derivative.eval 0
      | 2, 2 => -2 * normG w s (2 * m - 2) := by
  unfold matrixB; rfl

@[simp, grind =] theorem matrixB_apply (w : ℤ → K) (s : ℤ) (m : ℕ) (i j : Fin 3) :
    matrixB w s m i j =
      match i, j with
      | 0, 0 => (polyS w s (2 * m)).eval 0
      | 0, 1 => (polyS w s (2 * m)).derivative.eval 0
      | 0, 2 => 0
      | 1, 0 => (polyS w s (2 * m - 1)).eval 0
      | 1, 1 => (polyS w s (2 * m - 1)).derivative.eval 0
      | 1, 2 => 0
      | 2, 0 => (polyS w s (2 * m - 2)).eval 0
      | 2, 1 => (polyS w s (2 * m - 2)).derivative.eval 0
      | 2, 2 => -2 * normG w s (2 * m - 2) := by
  unfold matrixB; rfl

/-- Determinant of `matrixB`. -/
theorem matrixB_det (w : ℤ → K) (s : ℤ) (m : ℕ) :
    (matrixB w s m).det = -2 * normG w s (2 * m - 2) *
      ((polyS w s (2 * m)).eval 0 * (polyS w s (2 * m - 1)).derivative.eval 0 -
        (polyS w s (2 * m - 1)).eval 0 * (polyS w s (2 * m)).derivative.eval 0) := by
  simp [matrixB_def, Matrix.det_fin_three]
  ring

/-- The generic-weight determinant ratio $(E_{2m}^{(s+1)} \widehat{E}_{2m-1}^{(s)} -
E_{2m-1}^{(s+1)} \widehat{E}_{2m}^{(s)}) / (E_{2m}^{(s)} E_{2m-1}^{(s)})$ governing
invertibility of $\boldsymbol{B}_m(s)$. -/
def genericWeightDet (w : ℤ → K) (s : ℤ) (m : ℕ) : K :=
  (detE w (s + 1) (2 * m) * hatDetE w s (2 * m - 1) -
    detE w (s + 1) (2 * m - 1) * hatDetE w s (2 * m)) /
    (detE w s (2 * m) * detE w s (2 * m - 1))

/-- Definitional formula for `genericWeightDet`. -/
theorem genericWeightDet_def (w : ℤ → K) (s : ℤ) (m : ℕ) :
    genericWeightDet w s m =
      (detE w (s + 1) (2 * m) * hatDetE w s (2 * m - 1) -
        detE w (s + 1) (2 * m - 1) * hatDetE w s (2 * m)) /
        (detE w s (2 * m) * detE w s (2 * m - 1)) := by
  unfold genericWeightDet; rfl

end RecurrenceAndMult

end Papers.arxiv_2607_00231
