module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Augusto Ferrante, "On the Lyapunov equation
   with the state matrix in companion form", arXiv:2606.16492 (v1),
   https://arxiv.org/abs/2606.16492. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_16492.Prerequisites.Analysis.Matrix.CompanionLyapunov
public import PaperLib.Analysis.Matrix.Cholesky
public import Mathlib.Data.Matrix.Mul

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Companion Lyapunov Equation Setup, Conjecture, and Problem Simplifications

This module formalizes Section 1 and Section 2 of Augusto Ferrante, *"On the Lyapunov equation with
the state matrix in companion form"* (`arXiv:2606.16492v1`,
`Companion-Lyapunov.tex`):

1. **Companion matrix in top-row / superdiagonal form, Hurwitz polynomials, and Lyapunov solver**:
   `Papers.arxiv_2606_16492.companionTop` (`(Matrix.companion n a)ᵀ`), characteristic polynomial
   and Hurwitz stability characterizations (`charpoly_companionTop`,
   `isHurwitzStable_companionTop_iff`), `IsHurwitzPoly`, `HasOnlyRealEigenvalues`,
   `HasOnlyRealRoots`, `IsEntrywiseNonneg`, and the algebraic Lyapunov solver `lyapunovSolution`
   for $X A + A^\top X = -Q$.
2. **Coefficient positivity, symmetry and positive semidefiniteness, Conjecture, and corner
   identities**:
   positivity of all coefficients of a monic real Hurwitz polynomial
   (`coeff_pos_of_monic_hurwitz`), real-root factorization
   (`exists_pos_roots_of_monic_hurwitz_real`), symmetry and positive semidefiniteness of
   `lyapunovSolution A Q` via the infinite-horizon controllability Gramian
   (`isSymm_lyapunovSolution`, `posSemidef_lyapunovSolution`), equivalence with
   `Matrix.FortunaCompanionLyapunovConjecture` (`conjecture_one_one_iff`), and nonnegativity of
   diagonal and corner entries (`diag_nonneg_of_lyapunov`,
   `corner_eq_and_nonneg_of_companion_lyapunov`).
3. **Problem simplifications (rank-1 reduction and distinct-root perturbation)**:
   Cholesky rank-1 decomposition of $Q$ (`posSemidef_eq_sum_vecMulVec`,
   `entrywiseNonneg_of_rankOne`), continuity of `lyapunovSolution` at Hurwitz-stable matrices
   (`continuousAt_lyapunovSolution`), perturbation of repeated real roots to strictly increasing
   positive roots (`exists_strictMono_roots_tendsto`), and the full reduction of the main theorem
   to distinct positive real roots and rank-1 right-hand sides
   (`entrywiseNonneg_of_distinct_pos_roots_rankOne`,
   `entrywiseNonneg_of_distinct_pos_roots_rankOne_of_eq`).

## Main declarations

- `Papers.arxiv_2606_16492.companionTop`, `Papers.arxiv_2606_16492.companionTop_def`,
  `Papers.arxiv_2606_16492.companionTop_apply`,
  `Papers.arxiv_2606_16492.companionTop_castSucc_apply`,
  `Papers.arxiv_2606_16492.companionTop_last_apply`,
  `Papers.arxiv_2606_16492.charpoly_companionTop`,
  `Papers.arxiv_2606_16492.isHurwitzStable_companionTop_iff`.
- `Papers.arxiv_2606_16492.IsHurwitzPoly`, `Papers.arxiv_2606_16492.isHurwitzPoly_def`,
  `Papers.arxiv_2606_16492.isHurwitzPoly_iff`,
  `Papers.arxiv_2606_16492.HasOnlyRealEigenvalues`,
  `Papers.arxiv_2606_16492.hasOnlyRealEigenvalues_def`,
  `Papers.arxiv_2606_16492.hasOnlyRealEigenvalues_iff`,
  `Papers.arxiv_2606_16492.HasOnlyRealRoots`, `Papers.arxiv_2606_16492.hasOnlyRealRoots_def`,
  `Papers.arxiv_2606_16492.hasOnlyRealRoots_iff`,
  `Papers.arxiv_2606_16492.hasOnlyRealEigenvalues_companionTop_iff`,
  `Papers.arxiv_2606_16492.IsEntrywiseNonneg`,
  `Papers.arxiv_2606_16492.isEntrywiseNonneg_def`,
  `Papers.arxiv_2606_16492.isEntrywiseNonneg_iff`.
- `Papers.arxiv_2606_16492.lyapunovSolution`, `Papers.arxiv_2606_16492.lyapunovSolution_def`,
  `Papers.arxiv_2606_16492.mul_lyapunovSolution_add`,
  `Papers.arxiv_2606_16492.lyapunovSolution_eq_of_eq`,
  `Papers.arxiv_2606_16492.lyapunovSolution_add_right`,
  `Papers.arxiv_2606_16492.lyapunovSolution_smul_right`.
- `Papers.arxiv_2606_16492.coeff_pos_of_monic_hurwitz`,
  `Papers.arxiv_2606_16492.exists_pos_roots_of_monic_hurwitz_real`,
  `Papers.arxiv_2606_16492.lyapunovSolution_eq_infiniteControllabilityGramian`,
  `Papers.arxiv_2606_16492.isSymm_lyapunovSolution`,
  `Papers.arxiv_2606_16492.posSemidef_lyapunovSolution`,
  `Papers.arxiv_2606_16492.conjecture_one_one_iff`,
  `Papers.arxiv_2606_16492.diag_nonneg_of_lyapunov`,
  `Papers.arxiv_2606_16492.corner_eq_and_nonneg_of_companion_lyapunov`.
- `Papers.arxiv_2606_16492.posSemidef_eq_sum_vecMulVec`,
  `Papers.arxiv_2606_16492.entrywiseNonneg_of_rankOne`,
  `Papers.arxiv_2606_16492.continuousAt_lyapunovSolution`,
  `Papers.arxiv_2606_16492.exists_strictMono_roots_tendsto`,
  `Papers.arxiv_2606_16492.entrywiseNonneg_of_distinct_pos_roots_rankOne`,
  `Papers.arxiv_2606_16492.entrywiseNonneg_of_distinct_pos_roots_rankOne_of_eq`.

## Source correspondence

- Source file: `Companion-Lyapunov.tex` (`arXiv:2606.16492v1`).
- Section 1:
  - `\label{carpol}`: `IsHurwitzPoly`, `coeff_pos_of_monic_hurwitz`,
    `exists_pos_roots_of_monic_hurwitz_real`.
  - `\label{compA}`: `companionTop`, `charpoly_companionTop`, `isHurwitzStable_companionTop_iff`,
    `HasOnlyRealEigenvalues`, `HasOnlyRealRoots`, `hasOnlyRealEigenvalues_companionTop_iff`.
  - `\label{lyap-gen}`: `lyapunovSolution`, `mul_lyapunovSolution_add`,
    `lyapunovSolution_eq_of_eq`, `isSymm_lyapunovSolution`, `posSemidef_lyapunovSolution`.
  - `\label{conj}`: `IsEntrywiseNonneg`, `conjecture_one_one_iff`, `diag_nonneg_of_lyapunov`,
    `corner_eq_and_nonneg_of_companion_lyapunov`.
- Section 2 (*Problem simplification*):
  - Rank-1 decomposition: `posSemidef_eq_sum_vecMulVec`, `entrywiseNonneg_of_rankOne`.
  - Perturbation to distinct eigenvalues: `continuousAt_lyapunovSolution`,
    `exists_strictMono_roots_tendsto`, `entrywiseNonneg_of_distinct_pos_roots_rankOne`,
    `entrywiseNonneg_of_distinct_pos_roots_rankOne_of_eq`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter PaperLib Polynomial Topology
open scoped Matrix

namespace Papers.arxiv_2606_16492

/-! ### 1. Companion Matrix, Hurwitz Polynomials, and Lyapunov Equation -/

section CompanionAndLyapunov

/-- The $n \times n$ companion matrix in superdiagonal / bottom-row coefficient form associated to
a polynomial $a \in \mathbb{R}[X]$, with $1$ on the superdiagonal ($j = i + 1$ for $i + 1 < n$)
and negated coefficients $-a_j$ in the final row. -/
def companionTop (n : ℕ) (a : ℝ[X]) : Matrix (Fin n) (Fin n) ℝ :=
  (Matrix.companion n a)ᵀ

/-- Definitional expansion of `companionTop`. -/
theorem companionTop_def (n : ℕ) (a : ℝ[X]) :
    companionTop n a = (Matrix.companion n a)ᵀ := rfl

/-- Entrywise evaluation of `companionTop`. -/
@[simp, grind =]
theorem companionTop_apply (n : ℕ) (a : ℝ[X]) (i j : Fin n) :
    companionTop n a i j =
      if i.1 + 1 < n then (if j.1 = i.1 + 1 then 1 else 0) else -a.coeff j.1 := by
  rw [companionTop_def, Matrix.transpose_apply, Matrix.companion_apply]

/-- Entries in a non-final row `i.castSucc` of `companionTop (d + 1) a` form the standard
superdiagonal shift. -/
@[simp high]
theorem companionTop_castSucc_apply (d : ℕ) (a : ℝ[X]) (i : Fin d) (j : Fin (d + 1)) :
    companionTop (d + 1) a i.castSucc j = if j = i.succ then 1 else 0 := by
  rw [companionTop_def, Matrix.transpose_apply, Matrix.companion_castSucc_apply]

/-- Entries in the final row `Fin.last d` of `companionTop (d + 1) a` equal the negated
polynomial coefficients `-a.coeff j.1`. -/
@[simp high]
theorem companionTop_last_apply (d : ℕ) (a : ℝ[X]) (j : Fin (d + 1)) :
    companionTop (d + 1) a (Fin.last d) j = -a.coeff j.1 := by
  rw [companionTop_def, Matrix.transpose_apply, Matrix.companion_last_apply]

/-- For a monic polynomial $a \in \mathbb{R}[X]$ of degree $n$, the characteristic polynomial of
`companionTop n a` equals $a$. -/
theorem charpoly_companionTop {n : ℕ} {a : ℝ[X]} (ha : a.Monic) (hdeg : a.natDegree = n) :
    (companionTop n a).charpoly = a := by
  rw [companionTop_def, Matrix.charpoly_transpose]
  refine Matrix.charpoly_companion ha ?_
  rw [← hdeg, Polynomial.degree_eq_natDegree ha.ne_zero]

/-- A real polynomial $a \in \mathbb{R}[X]$ is *Hurwitz* if every complex root $z \in \mathbb{C}$
of $a$ satisfies $\mathrm{Re}(z) < 0$. -/
def IsHurwitzPoly (a : ℝ[X]) : Prop :=
  ∀ z : ℂ, Polynomial.aeval z a = 0 → z.re < 0

/-- Definitional expansion of `IsHurwitzPoly`. -/
theorem isHurwitzPoly_def (a : ℝ[X]) :
    IsHurwitzPoly a = (∀ z : ℂ, Polynomial.aeval z a = 0 → z.re < 0) := rfl

/-- Characterization of `IsHurwitzPoly`. -/
theorem isHurwitzPoly_iff (a : ℝ[X]) :
    IsHurwitzPoly a ↔ ∀ z : ℂ, Polynomial.aeval z a = 0 → z.re < 0 := Iff.rfl

/-- For a monic polynomial $a \in \mathbb{R}[X]$ of degree $n$, `companionTop n a` is Hurwitz
stable if and only if $a$ is a Hurwitz polynomial. -/
theorem isHurwitzStable_companionTop_iff {n : ℕ} {a : ℝ[X]} (ha : a.Monic)
    (hdeg : a.natDegree = n) :
    (companionTop n a).IsHurwitzStable ↔ IsHurwitzPoly a := by
  rw [Matrix.isHurwitzStable_iff, isHurwitzPoly_iff, charpoly_companionTop ha hdeg]

/-- A real $n \times n$ matrix $A$ has *only real eigenvalues* if every complex root
$z \in \mathbb{C}$ of its characteristic polynomial satisfies $\mathrm{Im}(z) = 0$. -/
def HasOnlyRealEigenvalues {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ z : ℂ, Polynomial.aeval z A.charpoly = 0 → z.im = 0

/-- Definitional expansion of `HasOnlyRealEigenvalues`. -/
theorem hasOnlyRealEigenvalues_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    HasOnlyRealEigenvalues A = (∀ z : ℂ, Polynomial.aeval z A.charpoly = 0 → z.im = 0) := rfl

/-- Characterization of `HasOnlyRealEigenvalues`. -/
theorem hasOnlyRealEigenvalues_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    HasOnlyRealEigenvalues A ↔ ∀ z : ℂ, Polynomial.aeval z A.charpoly = 0 → z.im = 0 := Iff.rfl

/-- A real polynomial $a \in \mathbb{R}[X]$ has *only real roots* if every complex root
$z \in \mathbb{C}$ of $a$ satisfies $\mathrm{Im}(z) = 0$. -/
def HasOnlyRealRoots (a : ℝ[X]) : Prop :=
  ∀ z : ℂ, Polynomial.aeval z a = 0 → z.im = 0

/-- Definitional expansion of `HasOnlyRealRoots`. -/
theorem hasOnlyRealRoots_def (a : ℝ[X]) :
    HasOnlyRealRoots a = (∀ z : ℂ, Polynomial.aeval z a = 0 → z.im = 0) := rfl

/-- Characterization of `HasOnlyRealRoots`. -/
theorem hasOnlyRealRoots_iff (a : ℝ[X]) :
    HasOnlyRealRoots a ↔ ∀ z : ℂ, Polynomial.aeval z a = 0 → z.im = 0 := Iff.rfl

/-- For a monic polynomial $a \in \mathbb{R}[X]$ of degree $n$, `companionTop n a` has only real
eigenvalues if and only if $a$ has only real roots. -/
theorem hasOnlyRealEigenvalues_companionTop_iff {n : ℕ} {a : ℝ[X]} (ha : a.Monic)
    (hdeg : a.natDegree = n) :
    HasOnlyRealEigenvalues (companionTop n a) ↔ HasOnlyRealRoots a := by
  rw [hasOnlyRealEigenvalues_iff, hasOnlyRealRoots_iff, charpoly_companionTop ha hdeg]

/-- A real $n \times n$ matrix $X$ is *entrywise nonnegative* if $0 \le X_{ij}$ for all
$i, j \in \mathrm{Fin}\, n$. -/
def IsEntrywiseNonneg {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j : Fin n, 0 ≤ X i j

/-- Definitional expansion of `IsEntrywiseNonneg`. -/
theorem isEntrywiseNonneg_def {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    IsEntrywiseNonneg X = (∀ i j : Fin n, 0 ≤ X i j) := rfl

/-- Characterization of `IsEntrywiseNonneg`. -/
theorem isEntrywiseNonneg_iff {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    IsEntrywiseNonneg X ↔ ∀ i j : Fin n, 0 ≤ X i j := Iff.rfl

/-- Solution operator for the continuous-time Lyapunov equation $X A + A^\top X = -Q$,
defined as `Matrix.lyapunovTransposeSolve A (-Q)`. When $A$ is Hurwitz stable, this is the
unique solution of $X A + A^\top X = -Q$. -/
def lyapunovSolution {n : ℕ} (A Q : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.lyapunovTransposeSolve A (-Q)

/-- Definitional expansion of `lyapunovSolution`. -/
theorem lyapunovSolution_def {n : ℕ} (A Q : Matrix (Fin n) (Fin n) ℝ) :
    lyapunovSolution A Q = Matrix.lyapunovTransposeSolve A (-Q) := rfl

/-- When $A$ is Hurwitz stable, `lyapunovSolution A Q` solves $X A + A^\top X = -Q$. -/
theorem mul_lyapunovSolution_add {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHurwitzStable) (Q : Matrix (Fin n) (Fin n) ℝ) :
    lyapunovSolution A Q * A + Aᵀ * lyapunovSolution A Q = -Q :=
  hA.mul_lyapunovTransposeSolve_add (-Q)

/-- When $A$ is Hurwitz stable, any solution $X$ of $X A + A^\top X = -Q$ coincides with
`lyapunovSolution A Q`. -/
theorem lyapunovSolution_eq_of_eq {n : ℕ} {A Q X : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHurwitzStable) (h : X * A + Aᵀ * X = -Q) :
    lyapunovSolution A Q = X :=
  hA.lyapunovTransposeSolve_eq_of_eq h

/-- `lyapunovSolution A` is additive in the right-hand side `Q`. -/
theorem lyapunovSolution_add_right {n : ℕ} (A Q₁ Q₂ : Matrix (Fin n) (Fin n) ℝ) :
    lyapunovSolution A (Q₁ + Q₂) = lyapunovSolution A Q₁ + lyapunovSolution A Q₂ := by
  rw [lyapunovSolution_def, lyapunovSolution_def, lyapunovSolution_def, neg_add,
    Matrix.lyapunovTransposeSolve_add_right]

/-- `lyapunovSolution A` is $\mathbb{R}$-homogeneous in the right-hand side `Q`. -/
theorem lyapunovSolution_smul_right {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) :
    lyapunovSolution A (c • Q) = c • lyapunovSolution A Q := by
  rw [lyapunovSolution_def, lyapunovSolution_def, ← smul_neg,
    Matrix.lyapunovTransposeSolve_smul_right]

end CompanionAndLyapunov

/-! ### 2. Coefficient Positivity, Semidefiniteness, Conjecture, and Corner Identities -/

section CoefficientPositivityAndConjecture

private lemma coeff_mul_X_zero (q : ℝ[X]) : (q * Polynomial.X).coeff 0 = 0 := by
  rw [Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, mul_zero]

private lemma exists_complex_root_of_natDegree_pos {a : ℝ[X]} (ha : a.Monic)
    (hdeg : 0 < a.natDegree) :
    ∃ z : ℂ, Polynomial.aeval z a = 0 := by
  let aC : ℂ[X] := a.map (algebraMap ℝ ℂ)
  have haC : aC.Monic := ha.map (algebraMap ℝ ℂ)
  have hdegC : 0 < aC.natDegree := by
    rwa [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective]
  have hdeg_pos : 0 < aC.degree := by
    rw [Polynomial.degree_eq_natDegree haC.ne_zero]
    exact Nat.cast_pos.mpr hdegC
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root aC hdeg_pos.ne'
  refine ⟨z, ?_⟩
  rw [Polynomial.aeval_def, ← Polynomial.eval_map]
  exact hz

private lemma isHurwitzPoly_of_mul_left {q f : ℝ[X]} (hhurw : IsHurwitzPoly (q * f)) :
    IsHurwitzPoly q := by
  intro w hw
  apply hhurw w
  rw [map_mul, hw, zero_mul]

private lemma monic_left_of_mul {a q f : ℝ[X]} (ha_eq : a = q * f) (ha : a.Monic)
    (hf : f.Monic) :
    q.Monic := by
  have h1 : q.leadingCoeff * 1 = 1 := by
    calc q.leadingCoeff * 1
        = q.leadingCoeff * f.leadingCoeff := by rw [hf.leadingCoeff]
      _ = (q * f).leadingCoeff := (Polynomial.leadingCoeff_mul q f).symm
      _ = a.leadingCoeff := by rw [← ha_eq]
      _ = 1 := ha.leadingCoeff
  simpa [Polynomial.Monic] using h1

private lemma exists_pos_linear_factor_of_real_root {n : ℕ} {a : ℝ[X]} (ha : a.Monic)
    (hdeg : a.natDegree = n + 1) (hhurw : IsHurwitzPoly a) {z : ℂ}
    (hz : Polynomial.aeval z a = 0) (hz_im : z.im = 0) :
    ∃ (μ : ℝ) (q : ℝ[X]),
      0 < μ ∧ q.Monic ∧ q.natDegree = n ∧ IsHurwitzPoly q ∧
        a = q * (Polynomial.X + Polynomial.C μ) := by
  have hz_re : z.re < 0 := hhurw z hz
  let μ : ℝ := -z.re
  have hμ : 0 < μ := neg_pos.mpr hz_re
  have hz_eq : ((-μ : ℝ) : ℂ) = z := Complex.ext (by simp [μ]) (by simp [hz_im])
  have hroot_R : a.IsRoot (-μ) := by
    rw [Polynomial.IsRoot.def]
    have haeval : algebraMap ℝ ℂ (a.eval (-μ)) = 0 := by
      change (algebraMap ℝ ℂ) (a.eval₂ (RingHom.id ℝ) (-μ)) = 0
      rw [Polynomial.hom_eval₂, RingHom.comp_id, ← Polynomial.aeval_def,
        show algebraMap ℝ ℂ (-μ) = ((-μ : ℝ) : ℂ) from rfl, hz_eq, hz]
    exact Complex.ofReal_eq_zero.mp haeval
  have hdvd : Polynomial.X + Polynomial.C μ ∣ a := by
    have hd := Polynomial.dvd_iff_isRoot.mpr hroot_R
    rwa [map_neg, sub_neg_eq_add] at hd
  obtain ⟨q, ha_eq⟩ := dvd_iff_exists_eq_mul_left.mp hdvd
  let f : ℝ[X] := Polynomial.X + Polynomial.C μ
  have hf_monic : f.Monic := Polynomial.monic_X_add_C μ
  have hf_deg : f.natDegree = 1 := Polynomial.natDegree_X_add_C μ
  have hq_monic : q.Monic := monic_left_of_mul ha_eq ha hf_monic
  have hq_deg : q.natDegree = n := by
    have hmul_deg := Polynomial.natDegree_mul hq_monic.ne_zero hf_monic.ne_zero
    rw [← ha_eq, hdeg, hf_deg] at hmul_deg
    omega
  exact ⟨μ, q, hμ, hq_monic, hq_deg, isHurwitzPoly_of_mul_left (ha_eq ▸ hhurw), ha_eq⟩

private lemma exists_pos_quad_factor_of_nonreal_root {n : ℕ} {a : ℝ[X]} (ha : a.Monic)
    (hdeg : a.natDegree = n + 2) (hhurw : IsHurwitzPoly a) {z : ℂ}
    (hz : Polynomial.aeval z a = 0) (hz_im : z.im ≠ 0) :
    ∃ (b₁ b₀ : ℝ) (q : ℝ[X]),
      0 < b₁ ∧ 0 < b₀ ∧ q.Monic ∧ q.natDegree = n ∧ IsHurwitzPoly q ∧
        a = q * (Polynomial.X ^ 2 + Polynomial.C b₁ * Polynomial.X + Polynomial.C b₀) := by
  have hz_re : z.re < 0 := hhurw z hz
  let b₁ : ℝ := -2 * z.re
  let b₀ : ℝ := z.re ^ 2 + z.im ^ 2
  have hb₁ : 0 < b₁ := by dsimp [b₁]; linarith
  have hb₀ : 0 < b₀ := by dsimp [b₀]; positivity
  let f : ℝ[X] := Polynomial.X ^ 2 + Polynomial.C b₁ * Polynomial.X + Polynomial.C b₀
  have hlin_deg : (Polynomial.C b₁ * Polynomial.X + Polynomial.C b₀).degree <
      (Polynomial.X ^ 2 : ℝ[X]).degree := by
    rw [Polynomial.degree_X_pow]
    calc (Polynomial.C b₁ * Polynomial.X + Polynomial.C b₀).degree
        ≤ max (Polynomial.C b₁ * Polynomial.X).degree (Polynomial.C b₀).degree :=
          Polynomial.degree_add_le _ _
      _ ≤ 1 := max_le
          ((Polynomial.degree_mul_le _ _).trans
            (add_le_add Polynomial.degree_C_le Polynomial.degree_X_le))
          (Polynomial.degree_C_le.trans (by norm_num))
      _ < (2 : ℕ) := by norm_num
  have hf_eq : f = Polynomial.X ^ 2 + (Polynomial.C b₁ * Polynomial.X + Polynomial.C b₀) := by
    dsimp [f]; ring
  have hf_monic : f.Monic := by
    rw [hf_eq]
    exact (Polynomial.monic_X_pow 2).add_of_left hlin_deg
  have hf_deg : f.natDegree = 2 := by
    rw [hf_eq, Polynomial.natDegree_add_eq_left_of_degree_lt hlin_deg, Polynomial.natDegree_X_pow]
  have hf_root : Polynomial.aeval z f = 0 := by
    simp only [f, map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    apply Complex.ext
    · simp only [sq, Complex.add_re, Complex.mul_re, Complex.zero_re]
      dsimp [b₁, b₀]
      ring
    · simp only [sq, Complex.add_im, Complex.mul_im, Complex.zero_im]
      dsimp [b₁, b₀]
      ring
  have hdvd : f ∣ a := by
    rw [← Polynomial.modByMonic_eq_zero_iff_dvd hf_monic]
    set r : ℝ[X] := a %ₘ f
    have hr_deg : r.degree < (2 : ℕ) := by
      have hlt := Polynomial.degree_modByMonic_lt a hf_monic
      rwa [Polynomial.degree_eq_natDegree hf_monic.ne_zero, hf_deg] at hlt
    have hr_eq : r = Polynomial.C (r.coeff 1) * Polynomial.X + Polynomial.C (r.coeff 0) := by
      ext m
      rcases m with _ | _ | m
      · simp
      · simp
      · have hm : (2 : ℕ) ≤ m + 2 := by omega
        have hzero : r.coeff (m + 2) = 0 :=
          Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hr_deg (WithBot.coe_le_coe.mpr hm))
        rw [hzero]
        simp
    have hr_aeval : Polynomial.aeval z r = 0 := by
      have hdiv := Polynomial.modByMonic_add_div a f
      have h := congrArg (Polynomial.aeval z) hdiv
      rw [map_add, map_mul, hf_root, zero_mul, add_zero, hz] at h
      exact h
    have hr_val : (r.coeff 1 : ℂ) * z + (r.coeff 0 : ℂ) = 0 := by
      rw [hr_eq] at hr_aeval
      simpa using hr_aeval
    have hc1 : r.coeff 1 = 0 := by
      have him := congrArg Complex.im hr_val
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, Complex.zero_im] at him
      exact (mul_eq_zero.mp him).resolve_right hz_im
    have hc0 : r.coeff 0 = 0 := by
      rw [hc1, Complex.ofReal_zero, zero_mul, zero_add] at hr_val
      exact Complex.ofReal_eq_zero.mp hr_val
    rw [hr_eq, hc1, hc0]
    simp
  obtain ⟨q, ha_eq⟩ := dvd_iff_exists_eq_mul_left.mp hdvd
  have hq_monic : q.Monic := monic_left_of_mul ha_eq ha hf_monic
  have hq_deg : q.natDegree = n := by
    have hmul_deg := Polynomial.natDegree_mul hq_monic.ne_zero hf_monic.ne_zero
    rw [← ha_eq, hdeg, hf_deg] at hmul_deg
    omega
  exact ⟨b₁, b₀, q, hb₁, hb₀, hq_monic, hq_deg, isHurwitzPoly_of_mul_left (ha_eq ▸ hhurw), ha_eq⟩

private lemma coeff_nonneg_and_pos_of_monic_bound {q : ℝ[X]} (hq : q.Monic)
    (hlow : ∀ j : Fin q.natDegree, 0 < q.coeff j.1) :
    (∀ m : ℕ, 0 ≤ q.coeff m) ∧ (∀ m : ℕ, m ≤ q.natDegree → 0 < q.coeff m) := by
  have hpos : ∀ m : ℕ, m ≤ q.natDegree → 0 < q.coeff m := by
    intro m hm
    rcases lt_or_eq_of_le hm with hlt | rfl
    · exact hlow ⟨m, hlt⟩
    · rw [Polynomial.coeff_natDegree, hq.leadingCoeff]
      exact zero_lt_one
  refine ⟨fun m ↦ ?_, hpos⟩
  by_cases hm : m ≤ q.natDegree
  · exact (hpos m hm).le
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hm)]

/-- Every coefficient $a_k$ ($0 \le k < n$) of a monic real Hurwitz polynomial $a$ of degree $n$
is strictly positive. -/
theorem coeff_pos_of_monic_hurwitz {n : ℕ} {a : ℝ[X]} (ha : a.Monic) (hdeg : a.natDegree = n)
    (hhurw : IsHurwitzPoly a) :
    ∀ k : Fin n, 0 < a.coeff k.1 := by
  induction n using Nat.strongRecOn generalizing a with
  | ind n ih =>
    rcases n with _ | m
    · intro k
      exact Fin.elim0 k
    · obtain ⟨z, hz⟩ := exists_complex_root_of_natDegree_pos ha (by omega)
      by_cases hz_im : z.im = 0
      · obtain ⟨μ, q, hμ, hq_monic, hq_deg, hq_hurw, ha_eq⟩ :=
          exists_pos_linear_factor_of_real_root ha hdeg hhurw hz hz_im
        have hq_ih : ∀ j : Fin q.natDegree, 0 < q.coeff j.1 := fun j ↦
          ih q.natDegree (by omega) hq_monic rfl hq_hurw j
        obtain ⟨hq_nonneg, hq_pos⟩ := coeff_nonneg_and_pos_of_monic_bound hq_monic hq_ih
        intro k
        have hcoeff : a.coeff k.1 =
            (q * Polynomial.X).coeff k.1 + μ * q.coeff k.1 := by
          rw [ha_eq, mul_add, Polynomial.coeff_add, mul_comm q (Polynomial.C μ),
            Polynomial.coeff_C_mul]
        rw [hcoeff]
        rcases hk0 : k.1 with _ | r
        · rw [coeff_mul_X_zero, zero_add]
          exact mul_pos hμ (hq_pos 0 (Nat.zero_le _))
        · rw [Polynomial.coeff_mul_X]
          have hr_le : r ≤ q.natDegree := by omega
          exact add_pos_of_pos_of_nonneg (hq_pos r hr_le) (mul_nonneg hμ.le (hq_nonneg (r + 1)))
      · have hm_pos : 1 ≤ m := by
          by_contra hm0
          have hm_eq : m = 0 := by omega
          subst hm_eq
          have hdeg1 : a.natDegree = 1 := hdeg
          have ha_lin : a = Polynomial.X + Polynomial.C (a.coeff 0) := by
            ext i
            rcases i with _ | _ | i
            · simp
            · have hc1 : a.coeff 1 = 1 := by
                rw [← hdeg1, Polynomial.coeff_natDegree, ha.leadingCoeff]
              simp [hc1]
            · have hi : a.natDegree < i + 2 := by omega
              rw [Polynomial.coeff_eq_zero_of_natDegree_lt hi, Polynomial.coeff_add,
                Polynomial.coeff_X, Polynomial.coeff_C, ite_eq_right (by omega),
                ite_eq_right (by omega), add_zero]
          have hz_lin : Polynomial.aeval z (Polynomial.X + Polynomial.C (a.coeff 0)) = 0 := by
            rwa [← ha_lin]
          have hzr : z + (a.coeff 0 : ℂ) = 0 := by
            simpa using hz_lin
          have him := congrArg Complex.im hzr
          simp only [Complex.add_im, Complex.ofReal_im, add_zero, Complex.zero_im] at him
          exact hz_im him
        obtain ⟨d, rfl⟩ : ∃ d : ℕ, m = d + 1 := ⟨m - 1, by omega⟩
        obtain ⟨b₁, b₀, q, hb₁, hb₀, hq_monic, hq_deg, hq_hurw, ha_eq⟩ :=
          exists_pos_quad_factor_of_nonreal_root ha hdeg hhurw hz hz_im
        have hq_ih : ∀ j : Fin q.natDegree, 0 < q.coeff j.1 := fun j ↦
          ih q.natDegree (by omega) hq_monic rfl hq_hurw j
        obtain ⟨hq_nonneg, hq_pos⟩ := coeff_nonneg_and_pos_of_monic_bound hq_monic hq_ih
        intro k
        have ha_expand : a =
            q * Polynomial.X ^ 2 + Polynomial.C b₁ * (q * Polynomial.X) + Polynomial.C b₀ * q := by
          rw [ha_eq]
          ring
        have hcoeff : a.coeff k.1 =
            (q * Polynomial.X ^ 2).coeff k.1 + b₁ * (q * Polynomial.X).coeff k.1 +
              b₀ * q.coeff k.1 := by
          rw [ha_expand, Polynomial.coeff_add, Polynomial.coeff_add,
            Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
        rw [hcoeff]
        rcases hk0 : k.1 with _ | _ | r
        · rw [Polynomial.coeff_mul_X_pow', ite_eq_right (by omega), coeff_mul_X_zero,
            mul_zero, zero_add, zero_add]
          exact mul_pos hb₀ (hq_pos 0 (Nat.zero_le _))
        · rw [Polynomial.coeff_mul_X_pow', ite_eq_right (by omega), Polynomial.coeff_mul_X,
            zero_add]
          exact add_pos_of_pos_of_nonneg (mul_pos hb₁ (hq_pos 0 (Nat.zero_le _)))
            (mul_nonneg hb₀.le (hq_nonneg 1))
        · rw [Polynomial.coeff_mul_X_pow', ite_eq_left (by omega), Polynomial.coeff_mul_X]
          have hr_eq : r + 1 + 1 - 2 = r := by omega
          rw [hr_eq]
          have hr_le : r ≤ q.natDegree := by omega
          have h1 : 0 < q.coeff r + b₁ * q.coeff (r + 1) :=
            add_pos_of_pos_of_nonneg (hq_pos r hr_le) (mul_nonneg hb₁.le (hq_nonneg (r + 1)))
          exact add_pos_of_pos_of_nonneg h1 (mul_nonneg hb₀.le (hq_nonneg (r + 2)))

/-- Every monic real Hurwitz polynomial $a$ of degree $n$ having only real roots factors as
$a(X) = \prod_{i=0}^{n-1} (X + \lambda_i)$ with $\lambda_i > 0$. -/
theorem exists_pos_roots_of_monic_hurwitz_real {n : ℕ} {a : ℝ[X]} (ha : a.Monic)
    (hdeg : a.natDegree = n) (hhurw : IsHurwitzPoly a) (hreal : HasOnlyRealRoots a) :
    ∃ lam : Fin n → ℝ,
      (∀ i, 0 < lam i) ∧ a = ∏ i : Fin n, (Polynomial.X + Polynomial.C (lam i)) := by
  induction n generalizing a with
  | zero =>
    refine ⟨Fin.elim0, fun i ↦ Fin.elim0 i, ?_⟩
    rw [Finset.univ_eq_empty, Finset.prod_empty]
    exact Polynomial.eq_one_of_monic_natDegree_zero ha hdeg
  | succ d ih =>
    obtain ⟨z, hz⟩ := exists_complex_root_of_natDegree_pos ha (by omega)
    obtain ⟨μ, q, hμ, hq_monic, hq_deg, hq_hurw, ha_eq⟩ :=
      exists_pos_linear_factor_of_real_root ha hdeg hhurw hz (hreal z hz)
    have hq_real : HasOnlyRealRoots q := by
      intro w hw
      apply hreal w
      rw [ha_eq, map_mul, hw, zero_mul]
    obtain ⟨lam', hlam'_pos, hq_prod⟩ := ih hq_monic hq_deg hq_hurw hq_real
    refine ⟨Fin.snoc lam' μ, fun i ↦ ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa using hμ
      · simpa using hlam'_pos j
    · rw [Fin.prod_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rw [← hq_prod, ← ha_eq]

/-- When $A$ is Hurwitz stable and $Q$ is positive semidefinite, `lyapunovSolution A Q` equals
the infinite-horizon controllability Gramian
`Matrix.infiniteControllabilityGramian Aᵀ hQ.choleskyLowerᵀ`. -/
theorem lyapunovSolution_eq_infiniteControllabilityGramian {n : ℕ}
    {A Q : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHurwitzStable) (hQ : Q.PosSemidef) :
    lyapunovSolution A Q = Matrix.infiniteControllabilityGramian Aᵀ hQ.choleskyLowerᵀ := by
  have hQ_fac : Q = hQ.choleskyLowerᵀ * hQ.choleskyLowerᵀᵀ := by
    rw [Matrix.transpose_transpose]
    exact hQ.eq_transpose_choleskyLower_mul_self
  conv_lhs => rw [lyapunovSolution_def, hQ_fac]
  exact hA.lyapunovTransposeSolve_neg_mul_transpose_eq_gramian hQ.choleskyLowerᵀ

/-- When $A$ is Hurwitz stable and $Q$ is positive semidefinite, `lyapunovSolution A Q` is
symmetric. -/
theorem isSymm_lyapunovSolution {n : ℕ} {A Q : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHurwitzStable) (hQ : Q.PosSemidef) :
    (lyapunovSolution A Q).IsSymm := by
  rw [lyapunovSolution_eq_infiniteControllabilityGramian hA hQ]
  exact Matrix.isSymm_infiniteControllabilityGramian Aᵀ hQ.choleskyLowerᵀ

/-- When $A$ is Hurwitz stable and $Q$ is positive semidefinite, `lyapunovSolution A Q` is
positive semidefinite. -/
theorem posSemidef_lyapunovSolution {n : ℕ} {A Q : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHurwitzStable) (hQ : Q.PosSemidef) :
    (lyapunovSolution A Q).PosSemidef := by
  rw [lyapunovSolution_eq_infiniteControllabilityGramian hA hQ]
  exact Matrix.posSemidef_infiniteControllabilityGramian Aᵀ hQ.choleskyLowerᵀ

/-- The companion Lyapunov entrywise nonnegativity conjecture for `companionTop n a` is
equivalent to `Matrix.FortunaCompanionLyapunovConjecture`. -/
theorem conjecture_one_one_iff :
    (∀ (n : ℕ) (a : ℝ[X]), a.Monic → a.natDegree = n → IsHurwitzPoly a →
      ∀ (Q X : Matrix (Fin n) (Fin n) ℝ), Q.PosSemidef →
        X * companionTop n a + (companionTop n a)ᵀ * X = -Q →
        IsEntrywiseNonneg X) ↔
      Matrix.FortunaCompanionLyapunovConjecture := by
  rw [Matrix.fortunaCompanionLyapunovConjecture_iff]
  simp only [companionTop_def, Matrix.transpose_transpose, isHurwitzPoly_iff,
    isEntrywiseNonneg_iff]

/-- For Hurwitz-stable $A$ and positive semidefinite $Q$, every diagonal entry of
`lyapunovSolution A Q` is nonnegative. -/
theorem diag_nonneg_of_lyapunov {n : ℕ} {A Q : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHurwitzStable) (hQ : Q.PosSemidef) (i : Fin n) :
    0 ≤ lyapunovSolution A Q i i :=
  (posSemidef_lyapunovSolution hA hQ).diag_nonneg

/-- For a monic Hurwitz polynomial $a \in \mathbb{R}[X]$ of degree $d + 1$ and positive
semidefinite $Q$, the solution $X$ of
$X\,\mathrm{companionTop}(d+1,a) + \mathrm{companionTop}(d+1,a)^\top X = -Q$ satisfies
$X_{0, d} = Q_{0, 0} / (2 a_0)$, $X_{0, d} \ge 0$, and $X_{d, 0} \ge 0$. -/
theorem corner_eq_and_nonneg_of_companion_lyapunov {d : ℕ} {a : ℝ[X]} (ha : a.Monic)
    (hdeg : a.natDegree = d + 1) (hhurw : IsHurwitzPoly a)
    {Q X : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hQ : Q.PosSemidef)
    (hX : X * companionTop (d + 1) a + (companionTop (d + 1) a)ᵀ * X = -Q) :
    X 0 (Fin.last d) = Q 0 0 / (2 * a.coeff 0) ∧
      0 ≤ X 0 (Fin.last d) ∧ 0 ≤ X (Fin.last d) 0 := by
  have hA : (companionTop (d + 1) a).IsHurwitzStable :=
    (isHurwitzStable_companionTop_iff ha hdeg).mpr hhurw
  have hX_eq : lyapunovSolution (companionTop (d + 1) a) Q = X :=
    lyapunovSolution_eq_of_eq hA hX
  have hX_symm : X.IsSymm := hX_eq ▸ isSymm_lyapunovSolution hA hQ
  have hcol0 : ∀ k : Fin (d + 1),
      companionTop (d + 1) a k 0 = if k = Fin.last d then -a.coeff 0 else 0 := by
    intro k
    refine Fin.lastCases ?_ (fun j ↦ ?_) k
    · simp
    · rw [companionTop_castSucc_apply, ite_eq_right (Fin.succ_ne_zero j).symm,
        ite_eq_right (Fin.castSucc_lt_last j).ne]
  have h00 := congrFun (congrFun hX 0) 0
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.neg_apply] at h00
  have hXA00 : ∑ k : Fin (d + 1), X 0 k * companionTop (d + 1) a k 0 =
      X 0 (Fin.last d) * (-a.coeff 0) := by
    rw [Finset.sum_eq_single (Fin.last d)]
    · rw [hcol0, ite_eq_left rfl]
    · intro k _ hk
      rw [hcol0, ite_eq_right hk, mul_zero]
    · intro hk
      exact absurd (Finset.mem_univ (Fin.last d)) hk
  have hATX00 : ∑ k : Fin (d + 1), (companionTop (d + 1) a)ᵀ 0 k * X k 0 =
      (-a.coeff 0) * X (Fin.last d) 0 := by
    rw [Finset.sum_eq_single (Fin.last d)]
    · rw [Matrix.transpose_apply, hcol0, ite_eq_left rfl]
    · intro k _ hk
      rw [Matrix.transpose_apply, hcol0, ite_eq_right hk, zero_mul]
    · intro hk
      exact absurd (Finset.mem_univ (Fin.last d)) hk
  have hsym0 : X (Fin.last d) 0 = X 0 (Fin.last d) :=
    congrFun (congrFun hX_symm 0) (Fin.last d)
  rw [hXA00, hATX00, hsym0] at h00
  have hmul_eq : X 0 (Fin.last d) * (2 * a.coeff 0) = Q 0 0 := by linarith
  have ha0_pos : 0 < a.coeff 0 :=
    coeff_pos_of_monic_hurwitz ha hdeg hhurw ⟨0, Nat.zero_lt_succ d⟩
  have h2a0_pos : 0 < 2 * a.coeff 0 := by linarith
  have hcorner : X 0 (Fin.last d) = Q 0 0 / (2 * a.coeff 0) :=
    eq_div_of_mul_eq h2a0_pos.ne' hmul_eq
  have hnonneg1 : 0 ≤ X 0 (Fin.last d) := by
    rw [hcorner]
    exact div_nonneg hQ.diag_nonneg h2a0_pos.le
  have hnonneg2 : 0 ≤ X (Fin.last d) 0 := by
    rwa [hsym0]
  exact ⟨hcorner, hnonneg1, hnonneg2⟩

end CoefficientPositivityAndConjecture

/-! ### 3. Problem Simplifications: Rank-1 Reduction and Distinct-Root Perturbation -/

section ProblemSimplification

/-- Any positive semidefinite real $n \times n$ matrix $Q$ decomposes as a sum of $n$ rank-1
positive semidefinite matrices formed from the rows of its canonical Cholesky factor. -/
theorem posSemidef_eq_sum_vecMulVec {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef) :
    Q = ∑ k : Fin n,
      Matrix.vecMulVec (fun i ↦ hQ.choleskyLower k i) (fun i ↦ hQ.choleskyLower k i) := by
  conv_lhs => rw [hQ.eq_transpose_choleskyLower_mul_self]
  ext i j
  rw [Matrix.mul_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.transpose_apply, Matrix.vecMulVec_apply]

/-- For a Hurwitz-stable matrix $A$, if `lyapunovSolution A (Matrix.vecMulVec q q)` is entrywise
nonnegative for every vector $q \in \mathbb{R}^n$, then `lyapunovSolution A Q` is entrywise
nonnegative for every positive semidefinite matrix $Q$. -/
theorem entrywiseNonneg_of_rankOne {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHurwitzStable)
    (hrank1 : ∀ q : Fin n → ℝ, IsEntrywiseNonneg (lyapunovSolution A (Matrix.vecMulVec q q)))
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef) :
    IsEntrywiseNonneg (lyapunovSolution A Q) := by
  let qRow : Fin n → Fin n → ℝ := fun k i ↦ hQ.choleskyLower k i
  let XSum : Matrix (Fin n) (Fin n) ℝ :=
    ∑ k : Fin n, lyapunovSolution A (Matrix.vecMulVec (qRow k) (qRow k))
  have hsum_eq : XSum * A + Aᵀ * XSum = -Q := by
    dsimp [XSum]
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    have hterm : ∀ k : Fin n,
        lyapunovSolution A (Matrix.vecMulVec (qRow k) (qRow k)) * A +
          Aᵀ * lyapunovSolution A (Matrix.vecMulVec (qRow k) (qRow k)) =
        -(Matrix.vecMulVec (qRow k) (qRow k)) := fun k ↦
      mul_lyapunovSolution_add hA (Matrix.vecMulVec (qRow k) (qRow k))
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_neg_distrib]
    congr 1
    exact (posSemidef_eq_sum_vecMulVec hQ).symm
  rw [lyapunovSolution_eq_of_eq hA hsum_eq]
  intro i j
  dsimp only [XSum]
  rw [Matrix.sum_apply]
  exact Finset.sum_nonneg fun k _ ↦ hrank1 (qRow k) i j

/-- Continuity of `(A, Q) ↦ lyapunovSolution A Q` at `(A₀, Q₀)` whenever `A₀` is Hurwitz
stable. -/
theorem continuousAt_lyapunovSolution {n : ℕ} {A₀ Q₀ : Matrix (Fin n) (Fin n) ℝ}
    (hA₀ : A₀.IsHurwitzStable) :
    ContinuousAt
      (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦ lyapunovSolution p.1 p.2)
      (A₀, Q₀) := by
  have hcont : ContinuousAt
      (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦
        Matrix.lyapunovTransposeSolve p.1 p.2) (A₀, -Q₀) :=
    Matrix.continuousAt_lyapunovTransposeSolve_of_hurwitz hA₀
  have hmap : Continuous (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦
      (p.1, -p.2)) :=
    continuous_fst.prodMk continuous_snd.neg
  change ContinuousAt
    ((fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦
      Matrix.lyapunovTransposeSolve p.1 p.2) ∘
      fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦ (p.1, -p.2)) (A₀, Q₀)
  exact ContinuousAt.comp
    (f := fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦ (p.1, -p.2))
    (x := (A₀, Q₀)) hcont hmap.continuousAt

private lemma tendsto_prod_X_add_C_coeff {n : ℕ} (s : Finset (Fin n))
    {f : ℕ → Fin n → ℝ} {g : Fin n → ℝ}
    (hf : ∀ i ∈ s, Tendsto (fun k ↦ f k i) atTop (𝓝 (g i))) (m : ℕ) :
    Tendsto (fun k ↦ (∏ i ∈ s, (Polynomial.X + Polynomial.C (f k i))).coeff m)
      atTop (𝓝 ((∏ i ∈ s, (Polynomial.X + Polynomial.C (g i))).coeff m)) := by
  classical
  induction s using Finset.induction_on generalizing m with
  | empty =>
    simp only [Finset.prod_empty]
    exact tendsto_const_nhds
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    have hfa : Tendsto (fun k ↦ f k a) atTop (𝓝 (g a)) :=
      hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, Tendsto (fun k ↦ f k i) atTop (𝓝 (g i)) :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rcases m with _ | d
    · have h0 : ∀ (c : ℝ) (Q : ℝ[X]),
          ((Polynomial.X + Polynomial.C c) * Q).coeff 0 = c * Q.coeff 0 := fun c Q ↦ by
        simp [Polynomial.mul_coeff_zero]
      simp_rw [h0]
      exact hfa.mul (ih hfs 0)
    · have hsucc : ∀ (c : ℝ) (Q : ℝ[X]),
          ((Polynomial.X + Polynomial.C c) * Q).coeff (d + 1) =
            Q.coeff d + c * Q.coeff (d + 1) := fun c Q ↦ by
        rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
      simp_rw [hsucc]
      exact (ih hfs d).add (hfa.mul (ih hfs (d + 1)))

/-- Any monic real Hurwitz polynomial $a_0$ of degree $n$ with only real roots is the limit
(in companion-matrix topology) of monic polynomials $\prod_{i=0}^{n-1} (X + \lambda_{k,i})$
having strictly increasing positive roots $0 < \lambda_{k,0} < \dots < \lambda_{k,n-1}$. -/
theorem exists_strictMono_roots_tendsto {n : ℕ} {a₀ : ℝ[X]} (ha₀ : a₀.Monic)
    (hdeg : a₀.natDegree = n) (hhurw : IsHurwitzPoly a₀) (hreal : HasOnlyRealRoots a₀) :
    ∃ lam : ℕ → Fin n → ℝ,
      (∀ k i, 0 < lam k i) ∧
      (∀ k, StrictMono (lam k)) ∧
      Tendsto
        (fun k ↦ companionTop n (∏ i : Fin n, (Polynomial.X + Polynomial.C (lam k i))))
        atTop (𝓝 (companionTop n a₀)) := by
  obtain ⟨μ, hμ_pos, ha₀_prod⟩ := exists_pos_roots_of_monic_hurwitz_real ha₀ hdeg hhurw hreal
  let μ₀ : Fin n → ℝ := μ ∘ Tuple.sort μ
  have hμ₀_pos : ∀ i : Fin n, 0 < μ₀ i := fun i ↦ hμ_pos (Tuple.sort μ i)
  have hμ₀_mono : Monotone μ₀ := Tuple.monotone_sort μ
  have ha₀_sort : a₀ = ∏ i : Fin n, (Polynomial.X + Polynomial.C (μ₀ i)) := by
    rw [ha₀_prod]
    exact (Fintype.prod_bijective (Tuple.sort μ) (Tuple.sort μ).bijective _ _
      (fun _ ↦ rfl)).symm
  let lam : ℕ → Fin n → ℝ := fun k i ↦ μ₀ i + (i.1 : ℝ) / ((k : ℝ) + 1)
  refine ⟨lam, fun k i ↦ ?_, fun k i j hij ↦ ?_, ?_⟩
  · have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hdiv_nonneg : (0 : ℝ) ≤ (i.1 : ℝ) / ((k : ℝ) + 1) := by positivity
    dsimp [lam]
    linarith [hμ₀_pos i]
  · have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hlt : (i.1 : ℝ) / ((k : ℝ) + 1) < (j.1 : ℝ) / ((k : ℝ) + 1) :=
      div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) hk_pos
    exact add_lt_add_of_le_of_lt (hμ₀_mono hij.le) hlt
  · have hlam_tendsto : ∀ i : Fin n, Tendsto (fun k : ℕ ↦ lam k i) atTop (𝓝 (μ₀ i)) := by
      intro i
      have hdiv : Tendsto (fun k : ℕ ↦ (i.1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) := by
        simpa [Nat.cast_add, Nat.cast_one] using
          (tendsto_add_atTop_iff_nat 1).2 (tendsto_const_div_atTop_nhds_zero_nat (i.1 : ℝ))
      simpa [lam] using tendsto_const_nhds.add hdiv
    have hcoeff : ∀ m : ℕ,
        Tendsto (fun k : ℕ ↦ (∏ i : Fin n, (Polynomial.X + Polynomial.C (lam k i))).coeff m)
          atTop (𝓝 (a₀.coeff m)) := by
      intro m
      rw [ha₀_sort]
      exact tendsto_prod_X_add_C_coeff Finset.univ (fun i _ ↦ hlam_tendsto i) m
    refine tendsto_pi_nhds.mpr fun r ↦ tendsto_pi_nhds.mpr fun c ↦ ?_
    simp only [companionTop_apply]
    split_ifs with hr hc
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
    · exact (hcoeff c.1).neg

private lemma monic_natDegree_hurwitz_prod_X_add_C {n : ℕ} {lam : Fin n → ℝ}
    (hpos : ∀ i, 0 < lam i) :
    let a := ∏ i : Fin n, (Polynomial.X + Polynomial.C (lam i))
    a.Monic ∧ a.natDegree = n ∧ IsHurwitzPoly a := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · exact Polynomial.monic_prod_of_monic Finset.univ
      (fun i ↦ Polynomial.X + Polynomial.C (lam i)) (fun i _ ↦ Polynomial.monic_X_add_C (lam i))
  · rw [Polynomial.natDegree_prod_of_monic Finset.univ _
      (fun i _ ↦ Polynomial.monic_X_add_C (lam i))]
    simp
  · intro z hz
    rw [map_prod, Finset.prod_eq_zero_iff] at hz
    obtain ⟨i, _, hi⟩ := hz
    simp only [map_add, Polynomial.aeval_X, Polynomial.aeval_C] at hi
    have hzr : z = -((lam i : ℝ) : ℂ) := eq_neg_of_add_eq_zero_left hi
    rw [hzr, Complex.neg_re, Complex.ofReal_re]
    exact neg_lt_zero.mpr (hpos i)

/-- If entrywise nonnegativity holds for all companion Lyapunov equations with distinct
positive real roots $0 < \lambda_0 < \dots < \lambda_{n-1}$ and rank-1 right-hand sides
$Q = q q^\top$, then it holds for all monic real Hurwitz polynomials $a_0$ of degree $n$ with
only real roots and all positive semidefinite $Q$. -/
theorem entrywiseNonneg_of_distinct_pos_roots_rankOne {n : ℕ}
    (h_distinct : ∀ (lam : Fin n → ℝ), (∀ i, 0 < lam i) → StrictMono lam →
      ∀ q : Fin n → ℝ,
        IsEntrywiseNonneg
          (lyapunovSolution (companionTop n (∏ i : Fin n, (Polynomial.X + Polynomial.C (lam i))))
            (Matrix.vecMulVec q q)))
    {a₀ : ℝ[X]} (ha₀ : a₀.Monic) (hdeg : a₀.natDegree = n)
    (hhurw : IsHurwitzPoly a₀) (hreal : HasOnlyRealRoots a₀)
    {Q X : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    (hX : X * companionTop n a₀ + (companionTop n a₀)ᵀ * X = -Q) :
    IsEntrywiseNonneg X := by
  obtain ⟨lam, hlam_pos, hlam_mono, h_tendsto⟩ :=
    exists_strictMono_roots_tendsto ha₀ hdeg hhurw hreal
  let aSeq : ℕ → ℝ[X] := fun k ↦ ∏ i : Fin n, (Polynomial.X + Polynomial.C (lam k i))
  have hnonneg_k : ∀ k : ℕ, IsEntrywiseNonneg (lyapunovSolution (companionTop n (aSeq k)) Q) := by
    intro k
    obtain ⟨ha_k, hdeg_k, hhurw_k⟩ := monic_natDegree_hurwitz_prod_X_add_C (hlam_pos k)
    have hAk : (companionTop n (aSeq k)).IsHurwitzStable :=
      (isHurwitzStable_companionTop_iff ha_k hdeg_k).mpr hhurw_k
    exact entrywiseNonneg_of_rankOne hAk (h_distinct (lam k) (hlam_pos k) (hlam_mono k)) hQ
  have hA₀ : (companionTop n a₀).IsHurwitzStable :=
    (isHurwitzStable_companionTop_iff ha₀ hdeg).mpr hhurw
  have hcont : ContinuousAt
      (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦ lyapunovSolution p.1 p.2)
      (companionTop n a₀, Q) :=
    continuousAt_lyapunovSolution hA₀
  have h_pair : Tendsto (fun k ↦ (companionTop n (aSeq k), Q)) atTop (𝓝 (companionTop n a₀, Q)) :=
    h_tendsto.prodMk_nhds tendsto_const_nhds
  have h_sol_tendsto :
      Tendsto (fun k ↦ lyapunovSolution (companionTop n (aSeq k)) Q) atTop
        (𝓝 (lyapunovSolution (companionTop n a₀) Q)) :=
    hcont.tendsto.comp h_pair
  rw [lyapunovSolution_eq_of_eq hA₀ hX] at h_sol_tendsto
  intro i j
  have h_i : Tendsto (fun k ↦ lyapunovSolution (companionTop n (aSeq k)) Q i) atTop (𝓝 (X i)) :=
    tendsto_pi_nhds.mp h_sol_tendsto i
  have h_ij : Tendsto (fun k ↦ lyapunovSolution (companionTop n (aSeq k)) Q i j) atTop
      (𝓝 (X i j)) :=
    tendsto_pi_nhds.mp h_i j
  exact ge_of_tendsto' h_ij fun k ↦ hnonneg_k k i j

/-- Equation-form corollary of `entrywiseNonneg_of_distinct_pos_roots_rankOne`: if every
solution $X$ of $X\,\mathrm{companionTop}(n, a) + \mathrm{companionTop}(n, a)^\top X = -q q^\top$
for $a(X) = \prod_i (X + \lambda_i)$ with $0 < \lambda_0 < \dots < \lambda_{n-1}$ is entrywise
nonnegative, then the same holds for every monic real Hurwitz polynomial $a_0$ of degree $n$ with
only real roots and every positive semidefinite $Q$. -/
theorem entrywiseNonneg_of_distinct_pos_roots_rankOne_of_eq {n : ℕ}
    (h_distinct : ∀ (lam : Fin n → ℝ), (∀ i, 0 < lam i) → StrictMono lam →
      ∀ (q : Fin n → ℝ) (X : Matrix (Fin n) (Fin n) ℝ),
        let a := ∏ i : Fin n, (Polynomial.X + Polynomial.C (lam i))
        X * companionTop n a + (companionTop n a)ᵀ * X = -Matrix.vecMulVec q q →
        IsEntrywiseNonneg X)
    {a₀ : ℝ[X]} (ha₀ : a₀.Monic) (hdeg : a₀.natDegree = n)
    (hhurw : IsHurwitzPoly a₀) (hreal : HasOnlyRealRoots a₀)
    {Q X : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    (hX : X * companionTop n a₀ + (companionTop n a₀)ᵀ * X = -Q) :
    IsEntrywiseNonneg X := by
  refine entrywiseNonneg_of_distinct_pos_roots_rankOne ?_ ha₀ hdeg hhurw hreal hQ hX
  intro lam hpos hmono q
  obtain ⟨ha, hdeg_a, hhurw_a⟩ := monic_natDegree_hurwitz_prod_X_add_C hpos
  have hA :
      (companionTop n (∏ i : Fin n, (Polynomial.X + Polynomial.C (lam i)))).IsHurwitzStable :=
    (isHurwitzStable_companionTop_iff ha hdeg_a).mpr hhurw_a
  exact h_distinct lam hpos hmono q _ (mul_lyapunovSolution_add hA (Matrix.vecMulVec q q))

end ProblemSimplification

end Papers.arxiv_2606_16492
