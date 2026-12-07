module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liviu-Gabriel Marcoci, "Structural
   Properties of the Köthe Dual of the Matricial Bloch Space", arXiv:2607.17846 (v1),
   https://arxiv.org/abs/2607.17846. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_17846.Preliminaries
public import Papers.arxiv_2607_17846.Failure
public import Papers.arxiv_2607_17846.Sufficient
public import Papers.arxiv_2607_17846.Necessary

/-!
# Structural Properties of the Köthe Dual of the Matricial Bloch Space

Root umbrella module for the Lean 4 formalization of Liviu-Gabriel Marcoci's paper
*"Structural Properties of the Köthe Dual of the Matricial Bloch Space"* (`arXiv:2607.17846v1`,
compiled source `main-v3__2_.tex`). All definitions, lemmas, propositions, theorems,
corollaries, and remarks from Sections 1–5 — together with the Banach space structure on
$\mathcal{B}(D, \ell_2)$ and closed-graph finiteness of $\|A\|_K$ on $\mathcal{B}(D, \ell_2)^K$
— are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Module overview

* `Papers.«arxiv-2607.17846».Preliminaries`: Section 2 ($\ell_2(\mathbb{N}^+)$, diagonals,
  Schatten classes, dyadic mixed-norm spaces, matricial Bloch spaces, diagonal projections,
  coefficient estimates, and Toeplitz embeddings).
* `Papers.«arxiv-2607.17846».Failure`: Section 3 and Theorem A ($\mathcal{M}_\infty(2,1)
  \not\subset \mathcal{B}(D, \ell_2)^K$, placement dichotomy for $A^{(1)}, A^{(2)}$,
  impossibility of permutation-invariant diagonal descriptions, Schatten variants, and the little
  matricial Bloch space).
* `Papers.«arxiv-2607.17846».Sufficient`: Section 4 ($\mathcal{R}(2,1) + \mathcal{C}(2,1) \subset
  \mathcal{B}(D, \ell_2)^K$, $\mathcal{M}_1 \subset \mathcal{R}(2,1) \cap \mathcal{C}(2,1)$,
  and incomparability of $\mathcal{R}(2,1)$ and $\mathcal{C}(2,1)$).
* `Papers.«arxiv-2607.17846».Necessary.BlockMajorants`: dyadic polynomial blocks (`lem:blocks`)
  and analytic polynomial majorants (`lem:majorant`).
* `Papers.«arxiv-2607.17846».Necessary.BanachDual`: complex Banach space completeness of
  $\mathcal{B}(D, \ell_2)$ and closed-graph finiteness of $\|A\|_K$ on $\mathcal{B}(D, \ell_2)^K$.
* `Papers.«arxiv-2607.17846».Necessary`: Section 5, Theorem B, and Theorem C (Toeplitz-test
  characterization of $\mathcal{M}_{S_1}(2,1)$, strict inclusion $\mathcal{B}(D, \ell_2)^K
  \subsetneq \mathcal{M}_{S_1}(2,1)$, two-sided quantitative sandwich, and Toeplitz comparison
  remarks `rem:notoeplitz` and `rem:scalarcomparison`).
-/

public section

namespace Papers.arxiv_2607_17846

open scoped ENNReal

/-- Combined structural characterization of $\mathcal{B}(D, \ell_2)^K$: placement dichotomy and
impossibility of diagonal descriptions, two-sided quantitative sandwich with closed-graph finiteness
of $\|A\|_K$, and Toeplitz-test characterization of $\mathcal{M}_{S_1}(2,1)$. -/
theorem main_theorems_A_B_C :
    ((∃ A₁ A₂ : UpperTriMatrix,
        A₁ ∈ MS1 ∧ A₂ ∈ MS1 ∧
        (∀ k : ℕ, ∃ σ : ℕ+ ≃ ℕ+, ∀ l : ℕ+, diagEntry A₁ k (σ l) = diagEntry A₂ k l) ∧
        A₂ ∈ kotheDual (MatricialBloch : Set UpperTriMatrix) ∧
        A₁ ∉ kotheDual (MatricialBloch : Set UpperTriMatrix)) ∧
      (∀ Φ : UpperTriMatrix → ℝ≥0∞, IsDiagPermInvariant Φ → ∀ S : Set (ℕ → ℝ≥0∞),
        {A : UpperTriMatrix | (fun k : ℕ ↦ Φ (diagMat A k)) ∈ S} ≠
          (kotheDual (MatricialBloch : Set UpperTriMatrix) : Set UpperTriMatrix)) ∧
      ¬ (MInf ≤ kotheDual (MatricialBloch : Set UpperTriMatrix)) ∧
      ¬ (MS1 ≤ kotheDual (MatricialBloch : Set UpperTriMatrix))) ∧
    ((R21 ⊔ C21 ≤ kotheDual (MatricialBloch : Set UpperTriMatrix) ∧
        kotheDual (MatricialBloch : Set UpperTriMatrix) < MS1) ∧
      (∀ A B : UpperTriMatrix, B ∈ MatricialBloch →
        mOneENorm (schurMul A B) ≤
          ENNReal.ofReal 16 * min (r21ENorm A) (c21ENorm A) * blochENorm B) ∧
      (∀ A : UpperTriMatrix, ms1ENorm A ≤ ENNReal.ofReal 1170000 * kotheDualENorm A) ∧
      (∀ A : UpperTriMatrix, A ∈ kotheDual (MatricialBloch : Set UpperTriMatrix) →
        kotheDualENorm A < ⊤) ∧
      (Set.Nonempty ((kotheDual (MatricialBloch : Set UpperTriMatrix) : Set UpperTriMatrix) \
          (R21 : Set UpperTriMatrix)) ∧
        Set.Nonempty ((kotheDual (MatricialBloch : Set UpperTriMatrix) : Set UpperTriMatrix) \
          (C21 : Set UpperTriMatrix)))) ∧
    ((∀ A : UpperTriMatrix,
        (∀ B : UpperTriMatrix, IsToeplitz B → B ∈ MatricialBloch → schurMul A B ∈ MOne) ↔
          A ∈ MS1) ∧
      (∀ A : UpperTriMatrix,
        sigmaENorm A ≤ ENNReal.ofReal 16 * ms1ENorm A ∧
          ms1ENorm A ≤ ENNReal.ofReal 1170000 * sigmaENorm A)) :=
  ⟨theorem_A, theorem_B, theorem_C⟩

end Papers.arxiv_2607_17846
