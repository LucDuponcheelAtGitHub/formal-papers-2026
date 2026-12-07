module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rongbiao Thomas Wang, Chi-Kwong Li,
   Lek-Heng Lim, "Generalized matrix nearness problems II", arXiv:2605.30181,
   https://arxiv.org/abs/2605.30181. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.NuclearNorm
public import PaperLib.Analysis.Matrix.SchattenNorm
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.LinearAlgebra.Matrix.KroneckerRearrangement
public import TauCeti.Analysis.Convex.Subdifferential
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial

import PaperLib.Analysis.Matrix.VonNeumannTrace

/-!
# Core Definitions for Generalized Matrix Nearness Problems II

This module defines the generalized matrix nearness optimization problems, orthogonally invariant
norms, extended Schatten `p`-norms (`p ∈ [1, ∞]`), Frobenius subdifferentials, the structured
matrix constraint sets of Sections 1 and 3, and the Dykstra alternating-direction iteration of
Algorithm 2.

## Main declarations

* `Papers.arxiv_2605_30181.IsNearnessMinimizer`: global minimizer predicate for
  `min_{X ∈ S} f (A - B * X * C)`.
* `Papers.arxiv_2605_30181.IsOrthogonallyInvariant`: orthogonal invariance `f (U * X * V) = f X`.
* `Papers.arxiv_2605_30181.schattenExtendedNorm`: unified Schatten `p`-norm for `p : ℝ≥0∞`
  (`p = 1` nuclear, `1 < p < ∞` Schatten `p`, `p = ⊤` spectral).
* `Papers.arxiv_2605_30181.matSubdiff`: subdifferential of `f : Matrix m n ℝ → ℝ` with respect
  to the Frobenius trace inner product.
* `Papers.arxiv_2605_30181.rankConstraintSet`, `Papers.arxiv_2605_30181.frobeniusBallSet`,
  `Papers.arxiv_2605_30181.productConstraintSet`,
  `Papers.arxiv_2605_30181.eigenvalueConstraintSet`,
  `Papers.arxiv_2605_30181.eigenvectorConstraintSet`, `Papers.arxiv_2605_30181.symmetricSet`,
  `Papers.arxiv_2605_30181.skewSymmetricSet`, `Papers.arxiv_2605_30181.toeplitzSet`,
  `Papers.arxiv_2605_30181.hankelSet`, `Papers.arxiv_2605_30181.circulantSet`,
  `Papers.arxiv_2605_30181.posSemidefSet`, `Papers.arxiv_2605_30181.correlationSet`,
  `Papers.arxiv_2605_30181.nonnegEntrySet`, `Papers.arxiv_2605_30181.stochasticSet`,
  `Papers.arxiv_2605_30181.doublyStochasticSet`,
  `Papers.arxiv_2605_30181.kroneckerRankConstraintSet`,
  `Papers.arxiv_2605_30181.partialTraceConstraintSet`: feasible constraint families.
* `Papers.arxiv_2605_30181.IsDykstraSequence`: recurrence defining Algorithm 2.

## Source correspondence

Corresponds to `arXiv.tex` (`arXiv:2605.30181`):
* Section 1 (items (1)–(7), lines 108–114): constraint sets.
* Section 2 (Conventions and notations, `(2.3)`): `schattenExtendedNorm`,
  `IsOrthogonallyInvariant`, `matSubdiff`.
* Sections 3.3–3.4:
  `kroneckerRankConstraintSet`, `partialTraceConstraintSet`.
* Section 5.1 (Algorithm 2, `(5.2)`–`(5.4)`):
  `IsDykstraSequence`.

## Formalization Notes

None in the definitions below; see `README.md#formalization-notes` for discrepancies in
Proposition 3.5, Corollary 3.6, Section 5.1 (Lemmas 5.1–5.2 and Theorem 5.3), and Lemma 5.6.
-/

public section

namespace Papers.arxiv_2605_30181

open scoped ENNReal Kronecker Matrix Matrix.Norms.Frobenius

/-! ### 1. Generalized Nearness Objectives and Orthogonal Invariance -/

section Objective

variable {m n p q : Type*} [Fintype p] [Fintype q]

/-- `Xstar` is a global minimizer of `X ↦ f (A - B * X * C)` over `S`. -/
@[expose] def IsNearnessMinimizer (f : Matrix m n ℝ → ℝ) (A : Matrix m n ℝ)
    (B : Matrix m p ℝ) (C : Matrix q n ℝ) (S : Set (Matrix p q ℝ))
    (Xstar : Matrix p q ℝ) : Prop :=
  Xstar ∈ S ∧ IsMinOn (fun X ↦ f (A - B * X * C)) S Xstar

/-- Definitional expansion of `IsNearnessMinimizer`. -/
theorem isNearnessMinimizer_def (f : Matrix m n ℝ → ℝ) (A : Matrix m n ℝ)
    (B : Matrix m p ℝ) (C : Matrix q n ℝ) (S : Set (Matrix p q ℝ))
    (Xstar : Matrix p q ℝ) :
    IsNearnessMinimizer f A B C S Xstar ↔
      Xstar ∈ S ∧ ∀ X ∈ S, f (A - B * Xstar * C) ≤ f (A - B * X * C) := by
  simp [IsNearnessMinimizer, isMinOn_iff]

/-- Characterization of `IsNearnessMinimizer`. -/
theorem isNearnessMinimizer_iff {f : Matrix m n ℝ → ℝ} {A : Matrix m n ℝ}
    {B : Matrix m p ℝ} {C : Matrix q n ℝ} {S : Set (Matrix p q ℝ)}
    {Xstar : Matrix p q ℝ} :
    IsNearnessMinimizer f A B C S Xstar ↔
      Xstar ∈ S ∧ ∀ X ∈ S, f (A - B * Xstar * C) ≤ f (A - B * X * C) := by
  simp [IsNearnessMinimizer, isMinOn_iff]

end Objective

section OrthogonalInvariance

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- A real matrix function `f : Matrix m n ℝ → ℝ` is *orthogonally invariant* if
`f (U * X * V) = f X` for all orthogonal matrices `U ∈ O(m)` and `V ∈ O(n)`. -/
@[expose] def IsOrthogonallyInvariant (f : Matrix m n ℝ → ℝ) : Prop :=
  ∀ (U : Matrix.orthogonalGroup m ℝ) (V : Matrix.orthogonalGroup n ℝ) (X : Matrix m n ℝ),
    f ((U : Matrix m m ℝ) * X * (V : Matrix n n ℝ)) = f X

/-- Definitional expansion of `IsOrthogonallyInvariant`. -/
theorem isOrthogonallyInvariant_def (f : Matrix m n ℝ → ℝ) :
    IsOrthogonallyInvariant f ↔
      ∀ (U : Matrix.orthogonalGroup m ℝ) (V : Matrix.orthogonalGroup n ℝ) (X : Matrix m n ℝ),
        f ((U : Matrix m m ℝ) * X * (V : Matrix n n ℝ)) = f X :=
  Iff.rfl

/-- Every Schatten `p`-norm (`Matrix.schattenNorm p`) is orthogonally invariant. -/
theorem isOrthogonallyInvariant_schattenNorm (p : ℝ) :
    IsOrthogonallyInvariant (Matrix.schattenNorm p (m := m) (n := n) (𝕜 := ℝ)) := by
  intro U V X
  rw [Matrix.schattenNorm_mul_unitary p ((U : Matrix m m ℝ) * X) V,
    Matrix.schattenNorm_unitary_mul p U X]

/-- The nuclear norm `Matrix.nuclearNorm` is orthogonally invariant. -/
theorem isOrthogonallyInvariant_nuclearNorm :
    IsOrthogonallyInvariant (Matrix.nuclearNorm (m := m) (n := n)) := by
  intro U V X
  have hU : (U : Matrix m m ℝ)ᵀ * (U : Matrix m m ℝ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using U.2.1
  have hV' : ((V : Matrix n n ℝ)ᵀ)ᵀ * (V : Matrix n n ℝ)ᵀ = 1 := by
    rw [Matrix.transpose_transpose]
    simpa [Matrix.star_eq_conjTranspose] using V.2.2
  calc Matrix.nuclearNorm ((U : Matrix m m ℝ) * X * (V : Matrix n n ℝ))
      = Matrix.nuclearNorm ((U : Matrix m m ℝ) * (X * ((V : Matrix n n ℝ)ᵀ)ᵀ)) := by
          rw [Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = Matrix.nuclearNorm (X * ((V : Matrix n n ℝ)ᵀ)ᵀ) :=
          Matrix.nuclearNorm_mul_left_of_transpose_mul_self hU _
    _ = Matrix.nuclearNorm X :=
          Matrix.nuclearNorm_mul_transpose_of_transpose_mul_self hV' X

/-- The spectral norm `Matrix.spectralNorm` is orthogonally invariant. -/
theorem isOrthogonallyInvariant_spectralNorm :
    IsOrthogonallyInvariant (Matrix.spectralNorm (m := m) (n := n)) := by
  intro U V X
  have hU : (U : Matrix m m ℝ).IsOrthonormalCols :=
    Matrix.isOrthonormalCols_iff.mpr (by simpa [Matrix.star_eq_conjTranspose] using U.2.1)
  have hV' : ((V : Matrix n n ℝ)ᵀ).IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff, Matrix.transpose_transpose]
    simpa [Matrix.star_eq_conjTranspose] using V.2.2
  calc Matrix.spectralNorm ((U : Matrix m m ℝ) * X * (V : Matrix n n ℝ))
      = Matrix.spectralNorm ((U : Matrix m m ℝ) * (X * ((V : Matrix n n ℝ)ᵀ)ᵀ)) := by
          rw [Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = Matrix.spectralNorm (X * ((V : Matrix n n ℝ)ᵀ)ᵀ) :=
          hU.spectralNorm_mul_left _
    _ = Matrix.spectralNorm X :=
          hV'.spectralNorm_mul_transpose_right X

/-- The Frobenius norm is orthogonally invariant. -/
theorem isOrthogonallyInvariant_frobeniusNorm :
    IsOrthogonallyInvariant (fun X : Matrix m n ℝ ↦ ‖X‖) := by
  intro U V X
  have hU : (U : Matrix m m ℝ).IsOrthonormalCols :=
    Matrix.isOrthonormalCols_iff.mpr (by simpa [Matrix.star_eq_conjTranspose] using U.2.1)
  have hV' : ((V : Matrix n n ℝ)ᵀ).IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff, Matrix.transpose_transpose]
    simpa [Matrix.star_eq_conjTranspose] using V.2.2
  calc ‖(U : Matrix m m ℝ) * X * (V : Matrix n n ℝ)‖
      = ‖(U : Matrix m m ℝ) * (X * ((V : Matrix n n ℝ)ᵀ)ᵀ)‖ := by
          rw [Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = ‖X * ((V : Matrix n n ℝ)ᵀ)ᵀ‖ :=
          hU.frobenius_norm_mul_left_eq _
    _ = ‖X‖ :=
          hV'.frobenius_norm_mul_transpose_right X

end OrthogonalInvariance

/-! ### 2. Extended Schatten `p`-Norms and Subdifferentials -/

section Schatten

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- Extended Schatten `p`-norm for `p : ℝ≥0∞`: equals `Matrix.spectralNorm X` when `p = ⊤`,
`Matrix.nuclearNorm X` when `p = 1`, and `Matrix.schattenNorm p.toReal X` otherwise. -/
@[expose] noncomputable def schattenExtendedNorm (p : ℝ≥0∞) (X : Matrix m n ℝ) : ℝ :=
  if p = ⊤ then Matrix.spectralNorm X
  else if p = 1 then Matrix.nuclearNorm X
  else Matrix.schattenNorm p.toReal X

/-- Definitional expansion of `schattenExtendedNorm`. -/
theorem schattenExtendedNorm_def (p : ℝ≥0∞) (X : Matrix m n ℝ) :
    schattenExtendedNorm p X =
      if p = ⊤ then Matrix.spectralNorm X
      else if p = 1 then Matrix.nuclearNorm X
      else Matrix.schattenNorm p.toReal X := rfl

@[simp]
theorem schattenExtendedNorm_top (X : Matrix m n ℝ) :
    schattenExtendedNorm ⊤ X = Matrix.spectralNorm X := by
  simp [schattenExtendedNorm]

@[simp]
theorem schattenExtendedNorm_one (X : Matrix m n ℝ) :
    schattenExtendedNorm 1 X = Matrix.nuclearNorm X := by
  simp [schattenExtendedNorm]

@[simp]
theorem schattenExtendedNorm_two (X : Matrix m n ℝ) :
    schattenExtendedNorm 2 X = ‖X‖ := by
  have h2top : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have h2one : (2 : ℝ≥0∞) ≠ 1 := by norm_num
  simp only [schattenExtendedNorm_def, h2top, h2one, ↓reduceIte]
  norm_num
  apply (sq_eq_sq₀ (Matrix.schattenNorm_nonneg 2 X) (norm_nonneg X)).mp
  rw [Matrix.schattenNorm_two_sq_eq_re_trace_conjTranspose_mul, RCLike.re_to_real,
    Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.frobeniusBilin_eq_trace_transpose_mul,
    Matrix.frobeniusBilin_self_eq_norm_sq]

theorem schattenExtendedNorm_of_ne_top_ne_one {p : ℝ≥0∞} (htop : p ≠ ⊤) (hone : p ≠ 1)
    (X : Matrix m n ℝ) :
    schattenExtendedNorm p X = Matrix.schattenNorm p.toReal X := by
  simp only [schattenExtendedNorm_def, htop, hone, ↓reduceIte]

end Schatten

section Subdiff

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Subdifferential of a real matrix function `f : Matrix m n ℝ → ℝ` with respect to the
Frobenius trace inner product `⟨G, Y - X⟩_F = tr(Gᵀ * (Y - X))`. -/
@[expose] def matSubdiff (f : Matrix m n ℝ → ℝ) (X : Matrix m n ℝ) : Set (Matrix m n ℝ) :=
  TauCeti.subdifferential (Matrix.frobeniusBilin m n) (fun Z ↦ (f Z : EReal)) X

/-- Definitional expansion of `matSubdiff`. -/
theorem matSubdiff_def (f : Matrix m n ℝ → ℝ) (X : Matrix m n ℝ) :
    matSubdiff f X =
      TauCeti.subdifferential (Matrix.frobeniusBilin m n) (fun Z ↦ (f Z : EReal)) X := rfl

/-- Characterization of `G ∈ matSubdiff f X`: `f Y - f X ≥ tr(Gᵀ * (Y - X))` for all `Y`. -/
@[simp]
theorem mem_matSubdiff_iff {f : Matrix m n ℝ → ℝ} {X G : Matrix m n ℝ} :
    G ∈ matSubdiff f X ↔ ∀ Y : Matrix m n ℝ, f X + (Gᵀ * (Y - X)).trace ≤ f Y := by
  rw [matSubdiff_def, TauCeti.mem_subdifferential_coe_iff]
  simp only [Matrix.frobeniusBilin_eq_trace_transpose_mul]
  refine forall_congr' fun Y ↦ ?_
  have htr : ((Y - X)ᵀ * G).trace = (Gᵀ * (Y - X)).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [htr]

end Subdiff

/-! ### 3. Structured Matrix Constraint Sets -/

section Constraints

variable {p q a b : Type*} [Fintype p] [Fintype q]

/-- Rank constraint set `{X : Matrix p q ℝ | X.rank ≤ r}`. -/
@[expose] def rankConstraintSet (r : ℕ) : Set (Matrix p q ℝ) :=
  {X | X.rank ≤ r}

/-- Frobenius norm ball `{X : Matrix p q ℝ | ‖X‖ ≤ ρ}`. -/
@[expose] def frobeniusBallSet (ρ : ℝ) : Set (Matrix p q ℝ) :=
  {X | ‖X‖ ≤ ρ}

/-- Two-sided linear matrix equation constraint `{X : Matrix p q ℝ | F * X * G = H}`. -/
@[expose] def productConstraintSet (F : Matrix a p ℝ) (G : Matrix q b ℝ) (H : Matrix a b ℝ) :
    Set (Matrix p q ℝ) :=
  {X | F * X * G = H}

/-- Prescribed eigenvalue constraint `{X : Matrix p p ℝ | ∃ v ≠ 0, X *ᵥ v = lam • v}`. -/
@[expose] def eigenvalueConstraintSet (lam : ℝ) : Set (Matrix p p ℝ) :=
  {X | ∃ v : p → ℝ, v ≠ 0 ∧ X *ᵥ v = lam • v}

/-- Prescribed eigenvector constraint `{X : Matrix p p ℝ | X *ᵥ v = lam • v}`. -/
@[expose] def eigenvectorConstraintSet (v : p → ℝ) (lam : ℝ) : Set (Matrix p p ℝ) :=
  {X | X *ᵥ v = lam • v}

/-- Symmetric matrix constraint `{X : Matrix p p ℝ | X.IsSymm}`. -/
@[expose] def symmetricSet : Set (Matrix p p ℝ) :=
  {X | X.IsSymm}

/-- Skew-symmetric matrix constraint `{X : Matrix p p ℝ | Xᵀ = -X}`. -/
@[expose] def skewSymmetricSet : Set (Matrix p p ℝ) :=
  {X | Xᵀ = -X}

/-- Toeplitz matrix constraint `{X : Matrix (Fin p) (Fin q) ℝ | X i j depends only on i - j}`. -/
@[expose] def toeplitzSet (p q : ℕ) : Set (Matrix (Fin p) (Fin q) ℝ) :=
  {X | ∀ (i : Fin p) (j : Fin q) (i' : Fin p) (j' : Fin q),
    (i : ℤ) - (j : ℤ) = (i' : ℤ) - (j' : ℤ) → X i j = X i' j'}

/-- Hankel matrix constraint `{X : Matrix (Fin p) (Fin q) ℝ | X i j depends only on i + j}`. -/
@[expose] def hankelSet (p q : ℕ) : Set (Matrix (Fin p) (Fin q) ℝ) :=
  {X | ∀ (i : Fin p) (j : Fin q) (i' : Fin p) (j' : Fin q),
    (i : ℕ) + (j : ℕ) = (i' : ℕ) + (j' : ℕ) → X i j = X i' j'}

/-- Circulant matrix constraint `{X : Matrix (Fin n) (Fin n) ℝ | ∀ i j, X i j = X 0 (j - i)}`. -/
@[expose] def circulantSet (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {X | ∀ i j : Fin n, X i j = X ⟨0, i.pos⟩ (j - i)}

/-- Positive semidefinite matrix cone `{X : Matrix p p ℝ | X.PosSemidef}`. -/
@[expose] def posSemidefSet : Set (Matrix p p ℝ) :=
  {X | X.PosSemidef}

/-- Correlation matrix set `{X : Matrix p p ℝ | X.PosSemidef ∧ ∀ i, X i i = 1}`. -/
@[expose] def correlationSet : Set (Matrix p p ℝ) :=
  {X | X.PosSemidef ∧ ∀ i, X i i = 1}

/-- Entrywise nonnegative matrix cone `{X : Matrix p q ℝ | ∀ i j, 0 ≤ X i j}`. -/
@[expose] def nonnegEntrySet : Set (Matrix p q ℝ) :=
  {X | ∀ i j, 0 ≤ X i j}

/-- Row-stochastic matrix set `{X : Matrix p p ℝ | (∀ i j, 0 ≤ X i j) ∧ ∀ i, ∑ j, X i j = 1}`. -/
@[expose] def stochasticSet : Set (Matrix p p ℝ) :=
  {X | (∀ i j, 0 ≤ X i j) ∧ ∀ i, ∑ j, X i j = 1}

/-- Doubly stochastic matrix set (Birkhoff polytope). -/
@[expose] def doublyStochasticSet : Set (Matrix p p ℝ) :=
  {X | (∀ i j, 0 ≤ X i j) ∧ (∀ i, ∑ j, X i j = 1) ∧ ∀ j, ∑ i, X i j = 1}

/-- Kronecker rank constraint set `{X : Matrix (p₁ × p₂) (q₁ × q₂) ℝ | X.kroneckerRank ≤ r}`. -/
@[expose] def kroneckerRankConstraintSet {p₁ p₂ q₁ q₂ : Type*} [Fintype p₁] [Fintype q₁]
    (r : ℕ) : Set (Matrix (p₁ × p₂) (q₁ × q₂) ℝ) :=
  {X | X.kroneckerRank ≤ r}

/-- Prescribed left partial-trace eigenmatrix constraint set
`{X : Matrix (p × p) (p × p) ℝ | ∃ W ≠ 0, partialTraceLeft (X * (W ⊗ₖ 1)) = lam • W}`. -/
@[expose] def partialTraceConstraintSet [DecidableEq p] (lam : ℝ) :
    Set (Matrix (p × p) (p × p) ℝ) :=
  {X | ∃ W : Matrix p p ℝ, W ≠ 0 ∧
    Matrix.partialTraceLeft (X * (W ⊗ₖ (1 : Matrix p p ℝ))) = lam • W}

end Constraints

/-! ### 4. Dykstra Alternating-Direction Iteration (Algorithm 2) -/

section Dykstra

variable {m n p q : Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype q]

/-- A sequence `(X, Y, Δ)` satisfies the Dykstra alternating-direction recurrence of
Algorithm 2 for `min_{X ∈ S} f (A - B * X * C)` with penalty parameter `μ > 0`. -/
@[expose] def IsDykstraSequence (f : Matrix m n ℝ → ℝ) (A : Matrix m n ℝ)
    (B : Matrix m p ℝ) (C : Matrix q n ℝ) (S : Set (Matrix p q ℝ)) (μ : ℝ)
    (X : ℕ → Matrix p q ℝ) (Y : ℕ → Matrix m n ℝ) (Δ : ℕ → Matrix m n ℝ) : Prop :=
  (∀ k : ℕ, X (k + 1) ∈ S ∧
    IsMinOn (fun X' ↦ ‖Y k - A + B * X' * C - Δ k‖ ^ 2) S (X (k + 1))) ∧
  (∀ k : ℕ, IsMinOn
    (fun Y' ↦ f Y' + (μ / 2) * ‖Y' - A + B * X (k + 1) * C - Δ k‖ ^ 2)
    Set.univ (Y (k + 1))) ∧
  (∀ k : ℕ, Δ (k + 1) = Δ k - Y (k + 1) + A - B * X (k + 1) * C)

/-- Definitional expansion of `IsDykstraSequence`. -/
theorem isDykstraSequence_def (f : Matrix m n ℝ → ℝ) (A : Matrix m n ℝ)
    (B : Matrix m p ℝ) (C : Matrix q n ℝ) (S : Set (Matrix p q ℝ)) (μ : ℝ)
    (X : ℕ → Matrix p q ℝ) (Y : ℕ → Matrix m n ℝ) (Δ : ℕ → Matrix m n ℝ) :
    IsDykstraSequence f A B C S μ X Y Δ ↔
      (∀ k : ℕ, X (k + 1) ∈ S ∧
        IsMinOn (fun X' ↦ ‖Y k - A + B * X' * C - Δ k‖ ^ 2) S (X (k + 1))) ∧
      (∀ k : ℕ, IsMinOn
        (fun Y' ↦ f Y' + (μ / 2) * ‖Y' - A + B * X (k + 1) * C - Δ k‖ ^ 2)
        Set.univ (Y (k + 1))) ∧
      (∀ k : ℕ, Δ (k + 1) = Δ k - Y (k + 1) + A - B * X (k + 1) * C) :=
  Iff.rfl

end Dykstra

end Papers.arxiv_2605_30181
