module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdellah Aznag, Robin Bowers, Rachel
   Cummings, Jason Hartline, Matthew vonAllmen, Bo Waggoner, "Sample Complexity of Peer
   Prediction", arXiv:2608.16838 (v1), https://arxiv.org/abs/2608.16838. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2608_16838.Defs
public import Papers.arxiv_2608_16838.TallyMatrices

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.ProbabilityMassFunction.Finite
import TauCeti.RingTheory.MvPolynomial.ZariskiClosure

/-!
# Binary-Alphabet Data Processing Inequality and Estimator Search-Space Reductions

Section 3.3 matrix decomposition and differentiable binary-alphabet data processing inequality
together with Appendix C search-space reductions for Aznag, Bowers, Cummings, Hartline,
vonAllmen, and Waggoner, "Sample Complexity of Peer Prediction" (`arXiv:2608.16838v1`).

## Main declarations

* `shiftColZero`, `swapMatrix`, `stochastic_matrix_decomposition`: elementary $2 \times 2$
  column-stochastic building blocks and four-factor decomposition.
* `colShiftDir`, `rowShiftDir`, `fderiv_colShiftDir_eq`, `fderiv_rowShiftDir_eq`,
  `binary_alphabet_row_dpi_iff_deriv`, `binary_alphabet_col_dpi_iff_deriv`: differential
  characterization of the binary-alphabet row and column data processing inequalities.
* `eq_of_tallyExpectation_eq`, `rowPermTally`, `colPermTally`,
  `tally_rowPerm_invariant_of_isRowMutualInformation`,
  `tally_colPerm_invariant_of_isColMutualInformation`,
  `tally_alphabet_invariant_of_isMutualInformation`: polynomial uniqueness of tally-matrix
  estimators and alphabet invariance of sample-order-invariant mutual information estimators.
* `independence_induced_linear_constraints`: linear constraints on sample-order-invariant
  estimators induced by vanishing on independent play.
* `transposeTally`, `tallyShiftRow`, `tallyShiftCol`, `tallyPoly`,
  `cor_binary_dpi_row_estimator`, `cor_binary_dpi_col_estimator`: binary-alphabet row and
  column data processing inequalities directly in terms of tally-matrix estimators.

## Source correspondence

* `arxiv-main.tex`: Section 3.3.
* `app-fixed-sample-proofs.tex`: proofs of `Theorem 17` and `Theorem 18`.
* `app-extended-search-space-reductions.tex`: Appendix C.

## Source remarks

In the proof of `Theorem 17`
(`app-fixed-sample-proofs.tex:164`), the source writes the WLOG row-swap condition as
$1 - \varepsilon \le \varepsilon$ rather than $1 - \varepsilon \le \delta$ (equivalently
$S_{0,0} \le S_{0,1}$, i.e. $1 - \delta \le \varepsilon$); the former fails to keep
$\lambda_1 = (1 - \delta) / \varepsilon \in [0, 1]$ on matrices such as
$\begin{pmatrix} 1/2 & 1/4 \\ 1/2 & 3/4 \end{pmatrix}$. Swapping rows whenever $S_{0,1} < S_{0,0}$
yields the exact four-factor decomposition with $\lambda_1, \lambda_2 \in [0, 1]$ for every
$2 \times 2$ column-stochastic matrix, and all results are proved under standard Lean axioms.
-/

noncomputable section

namespace Papers.arxiv_2608_16838

open scoped BigOperators Matrix Matrix.Norms.Elementwise
open Filter ProbabilityTheory Topology

public section

/-! ### Part 1: Binary Column-Stochastic Matrix Decomposition -/

section StochasticDecomposition

/-- Elementary $2 \times 2$ column-stochastic matrix shifting weight `l` from row `1` to row `0`:
`l • !![1, 1; 0, 0] + (1 - l) • 1 = !![1, l; 0, 1 - l]`. -/
def shiftColZero (l : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, l; 0, 1 - l]

/-- The $2 \times 2$ row-swap permutation matrix `!![0, 1; 1, 0]`. -/
def swapMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1; 1, 0]

lemma shiftColZero_def (l : ℝ) : shiftColZero l = !![1, l; 0, 1 - l] := (rfl)

lemma swapMatrix_def : swapMatrix = !![0, 1; 1, 0] := (rfl)

@[simp, grind =]
lemma shiftColZero_zero_zero (l : ℝ) : shiftColZero l 0 0 = 1 := (rfl)

@[simp, grind =]
lemma shiftColZero_zero_one (l : ℝ) : shiftColZero l 0 1 = l := (rfl)

@[simp, grind =]
lemma shiftColZero_one_zero (l : ℝ) : shiftColZero l 1 0 = 0 := (rfl)

@[simp, grind =]
lemma shiftColZero_one_one (l : ℝ) : shiftColZero l 1 1 = 1 - l := (rfl)

lemma swapMatrix_eq_permMatrix : swapMatrix = (Equiv.swap (0 : Fin 2) 1).permMatrix ℝ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [swapMatrix_def, Equiv.Perm.permMatrix, PEquiv.toMatrix, Equiv.toPEquiv]

lemma isColStochasticRect_shiftColZero {l : ℝ} (hl : l ∈ Set.Icc (0 : ℝ) 1) :
    IsColStochasticRect (shiftColZero l) := by
  rw [isColStochasticRect_iff]
  refine ⟨fun i j ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp <;> linarith [hl.1, hl.2]
  · fin_cases j <;> simp [Fin.sum_univ_two]

lemma isColStochasticRect_swapMatrix : IsColStochasticRect swapMatrix := by
  rw [swapMatrix_eq_permMatrix]
  exact isColStochasticRect_iff_mem_colStochastic.mpr Matrix.permMatrix_mem_colStochastic

private lemma shiftColZero_mul_swapMatrix_mul_shiftColZero (l₁ l₂ : ℝ) :
    shiftColZero l₂ * swapMatrix * shiftColZero l₁ =
      !![l₂, 1 - l₁ * (1 - l₂); 1 - l₂, l₁ * (1 - l₂)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [shiftColZero_def, swapMatrix_def, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma permMatrix_mul_apply {n m : ℕ} (σ : Equiv.Perm (Fin n))
    (M : Matrix (Fin n) (Fin m) ℝ) (i : Fin n) (j : Fin m) :
    (σ.permMatrix ℝ * M) i j = M (σ i) j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ i)]
  · simp [Equiv.Perm.permMatrix, PEquiv.toMatrix, Equiv.toPEquiv]
  · intro l _ hl
    have hne : σ i ≠ l := hl.symm
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix, Equiv.toPEquiv, hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma mul_permMatrix_apply {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (τ : Equiv.Perm (Fin m)) (i : Fin n) (j : Fin m) :
    (M * τ.permMatrix ℝ) i j = M i (τ⁻¹ j) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (τ⁻¹ j)]
  · simp [Equiv.Perm.permMatrix, PEquiv.toMatrix, Equiv.toPEquiv]
  · intro l _ hl
    have hne : τ l ≠ j := fun h ↦ hl (by simp [← h])
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix, Equiv.toPEquiv, hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Stochastic matrix decomposition: every $2 \times
2$ column-stochastic matrix factors as a row permutation followed by `shiftColZero l₂`,
`swapMatrix`, and `shiftColZero l₁` with `l₁, l₂ ∈ [0, 1]`. -/
theorem stochastic_matrix_decomposition (S : Matrix (Fin 2) (Fin 2) ℝ)
    (hS : IsColStochasticRect S) :
    ∃ (σ : Equiv.Perm (Fin 2)) (l₁ l₂ : ℝ),
      l₁ ∈ Set.Icc (0 : ℝ) 1 ∧ l₂ ∈ Set.Icc (0 : ℝ) 1 ∧
      S = σ.permMatrix ℝ * shiftColZero l₂ * swapMatrix * shiftColZero l₁ := by
  rw [isColStochasticRect_iff] at hS
  have h00 : 0 ≤ S 0 0 := hS.1 0 0
  have h01 : 0 ≤ S 0 1 := hS.1 0 1
  have h10 : 0 ≤ S 1 0 := hS.1 1 0
  have h11 : 0 ≤ S 1 1 := hS.1 1 1
  have hc0 : S 0 0 + S 1 0 = 1 := by simpa [Fin.sum_univ_two] using hS.2 0
  have hc1 : S 0 1 + S 1 1 = 1 := by simpa [Fin.sum_univ_two] using hS.2 1
  by_cases hle : S 0 0 ≤ S 0 1
  · let l₁ : ℝ := if S 1 0 = 0 then 0 else S 1 1 / S 1 0
    let l₂ : ℝ := S 0 0
    refine ⟨1, l₁, l₂, ?_, ⟨h00, by linarith⟩, ?_⟩
    · dsimp [l₁]
      split_ifs with h10z
      · exact ⟨le_rfl, zero_le_one⟩
      · have h10pos : 0 < S 1 0 := lt_of_le_of_ne h10 (Ne.symm h10z)
        exact ⟨div_nonneg h11 (le_of_lt h10pos), (div_le_one h10pos).mpr (by linarith)⟩
    · rw [Matrix.permMatrix_one, one_mul, shiftColZero_mul_swapMatrix_mul_shiftColZero]
      have hprod : l₁ * (1 - l₂) = S 1 1 := by
        dsimp [l₁, l₂]
        have h1m : 1 - S 0 0 = S 1 0 := by linarith
        rw [h1m]
        split_ifs with h10z
        · linarith
        · exact div_mul_cancel₀ _ h10z
      ext i j
      fin_cases i <;> fin_cases j <;> simp [l₂, hprod] <;> linarith
  · push Not at hle
    have h00pos : 0 < S 0 0 := lt_of_le_of_lt h01 hle
    let l₁ : ℝ := S 0 1 / S 0 0
    let l₂ : ℝ := S 1 0
    refine ⟨Equiv.swap 0 1, l₁, l₂,
      ⟨div_nonneg h01 (le_of_lt h00pos), (div_le_one h00pos).mpr (le_of_lt hle)⟩,
      ⟨h10, by linarith⟩, ?_⟩
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (shiftColZero l₂),
      shiftColZero_mul_swapMatrix_mul_shiftColZero]
    have hprod : l₁ * (1 - l₂) = S 0 1 := by
      dsimp [l₁, l₂]
      have h1m : 1 - S 1 0 = S 0 0 := by linarith
      rw [h1m]
      exact div_mul_cancel₀ _ (ne_of_gt h00pos)
    ext i j
    rw [permMatrix_mul_apply]
    fin_cases i <;> fin_cases j <;> simp [l₂, hprod] <;> linarith

end StochasticDecomposition

/-! ### Part 2: Differentiable Binary-Alphabet Data Processing Inequality -/

section BinaryAlphabetDPI

/-- Infinitesimal row-shift direction
`d/dl (shiftColZero l * M) = !![M 1 0, M 1 1; -M 1 0, -M 1 1]`. -/
def colShiftDir (M : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![M 1 0, M 1 1; -M 1 0, -M 1 1]

/-- Infinitesimal column-shift direction
`d/dl (M * (shiftColZero l)ᵀ) = !![M 0 1, -M 0 1; M 1 1, -M 1 1]`. -/
def rowShiftDir (M : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![M 0 1, -M 0 1; M 1 1, -M 1 1]

lemma colShiftDir_def (M : Matrix (Fin 2) (Fin 2) ℝ) :
    colShiftDir M = !![M 1 0, M 1 1; -M 1 0, -M 1 1] := (rfl)

lemma rowShiftDir_def (M : Matrix (Fin 2) (Fin 2) ℝ) :
    rowShiftDir M = !![M 0 1, -M 0 1; M 1 1, -M 1 1] := (rfl)

lemma shiftColZero_mul (l : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    shiftColZero l * M = M + l • colShiftDir M := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [colShiftDir_def] <;> ring

lemma colShiftDir_shiftColZero_mul (l : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    colShiftDir (shiftColZero l * M) = (1 - l) • colShiftDir M := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [colShiftDir_def, Matrix.mul_apply, Fin.sum_univ_two]

lemma transpose_colShiftDir_transpose (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (colShiftDir Mᵀ)ᵀ = rowShiftDir M := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [colShiftDir_def, rowShiftDir_def]

private lemma colShiftDir_eq_linear_comb (M : Matrix (Fin 2) (Fin 2) ℝ) :
    colShiftDir M =
      M 1 0 • (Matrix.single 0 0 (1 : ℝ) - Matrix.single 1 0 1) +
      M 1 1 • (Matrix.single 0 1 (1 : ℝ) - Matrix.single 1 1 1) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [colShiftDir_def, Matrix.single]

private lemma rowShiftDir_eq_linear_comb (M : Matrix (Fin 2) (Fin 2) ℝ) :
    rowShiftDir M =
      M 0 1 • (Matrix.single 0 0 (1 : ℝ) - Matrix.single 0 1 1) +
      M 1 1 • (Matrix.single 1 0 (1 : ℝ) - Matrix.single 1 1 1) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rowShiftDir_def, Matrix.single]

/-- Coordinate partial-derivative expansion of the directional derivative along `colShiftDir M`. -/
theorem fderiv_colShiftDir_eq (G_ext : Matrix (Fin 2) (Fin 2) ℝ → ℝ)
    (M : Matrix (Fin 2) (Fin 2) ℝ) :
    fderiv ℝ G_ext M (colShiftDir M) =
      (fderiv ℝ G_ext M (Matrix.single 0 0 1) -
        fderiv ℝ G_ext M (Matrix.single 1 0 1)) * M 1 0 +
      (fderiv ℝ G_ext M (Matrix.single 0 1 1) -
        fderiv ℝ G_ext M (Matrix.single 1 1 1)) * M 1 1 := by
  rw [colShiftDir_eq_linear_comb, map_add, map_smul, map_smul, map_sub, map_sub,
    smul_eq_mul, smul_eq_mul]
  ring

/-- Coordinate partial-derivative expansion of the directional derivative along `rowShiftDir M`. -/
theorem fderiv_rowShiftDir_eq (G_ext : Matrix (Fin 2) (Fin 2) ℝ → ℝ)
    (M : Matrix (Fin 2) (Fin 2) ℝ) :
    fderiv ℝ G_ext M (rowShiftDir M) =
      (fderiv ℝ G_ext M (Matrix.single 0 0 1) -
        fderiv ℝ G_ext M (Matrix.single 0 1 1)) * M 0 1 +
      (fderiv ℝ G_ext M (Matrix.single 1 0 1) -
        fderiv ℝ G_ext M (Matrix.single 1 1 1)) * M 1 1 := by
  rw [rowShiftDir_eq_linear_comb, map_add, map_smul, map_smul, map_sub, map_sub,
    smul_eq_mul, smul_eq_mul]
  ring

private lemma hasDerivAt_shiftPath (G_ext : Matrix (Fin 2) (Fin 2) ℝ → ℝ)
    (hdiff : Differentiable ℝ G_ext) (M : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ G_ext (M + s • colShiftDir M))
      (fderiv ℝ G_ext (M + t • colShiftDir M) (colShiftDir M)) t := by
  have hsmul : HasDerivAt (fun s : ℝ ↦ s • colShiftDir M) (colShiftDir M) t := by
    have hL := (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
      (colShiftDir M)).hasFDerivAt (x := t)
    have hfun : ⇑((ContinuousLinearMap.id ℝ ℝ).smulRight (colShiftDir M)) =
        fun s : ℝ ↦ s • colShiftDir M := funext fun _ ↦ rfl
    simpa [hfun, one_smul] using hL.hasDerivAt
  have hline : HasDerivAt (fun s : ℝ ↦ M + s • colShiftDir M) (colShiftDir M) t :=
    hsmul.const_add M
  exact (hdiff (M + t • colShiftDir M)).hasFDerivAt.comp_hasDerivAt t hline

/-- Binary-alphabet row data processing inequality: a
differentiable function of $2 \times 2$ joint distributions satisfies the row DPI iff it is row
permutation invariant and its directional derivative along `colShiftDir (jointMatrix F)` is
nonpositive for every `F`. -/
theorem binary_alphabet_row_dpi_iff_deriv (G_ext : Matrix (Fin 2) (Fin 2) ℝ → ℝ)
    (hdiff : Differentiable ℝ G_ext) :
    (∀ (F : PMF (Fin 2 × Fin 2)) (S : Matrix (Fin 2) (Fin 2) ℝ) (hS : IsColStochasticRect S),
      G_ext (jointMatrix (rowGarble S hS F)) ≤ G_ext (jointMatrix F)) ↔
    (∀ (F : PMF (Fin 2 × Fin 2)) (σ : Equiv.Perm (Fin 2)),
      G_ext (jointMatrix (rowGarble (σ.permMatrix ℝ)
        (isColStochasticRect_iff_mem_colStochastic.mpr Matrix.permMatrix_mem_colStochastic) F)) =
        G_ext (jointMatrix F)) ∧
    (∀ F : PMF (Fin 2 × Fin 2),
      fderiv ℝ G_ext (jointMatrix F) (colShiftDir (jointMatrix F)) ≤ 0) := by
  constructor
  · intro hdpi
    refine ⟨fun F σ ↦ ?_, fun F ↦ ?_⟩
    · have h1 : IsColStochasticRect (σ.permMatrix ℝ) :=
        isColStochasticRect_iff_mem_colStochastic.mpr Matrix.permMatrix_mem_colStochastic
      have h2 : IsColStochasticRect (σ⁻¹.permMatrix ℝ) :=
        isColStochasticRect_iff_mem_colStochastic.mpr Matrix.permMatrix_mem_colStochastic
      have hle₁ := hdpi F (σ.permMatrix ℝ) h1
      have hle₂ := hdpi (rowGarble (σ.permMatrix ℝ) h1 F) (σ⁻¹.permMatrix ℝ) h2
      rw [rowGarble_rowGarble] at hle₂
      have hmul : σ⁻¹.permMatrix ℝ * σ.permMatrix ℝ = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]
      have hid :
          rowGarble (σ⁻¹.permMatrix ℝ * σ.permMatrix ℝ) (isColStochasticRect_mul h2 h1) F = F :=
        jointMatrix_injective (by simp [hmul])
      rw [hid] at hle₂
      exact le_antisymm hle₁ hle₂
    · let φ : ℝ → ℝ := fun s ↦ G_ext (jointMatrix F + s • colShiftDir (jointMatrix F))
      have hderiv0 : HasDerivAt φ
          (fderiv ℝ G_ext (jointMatrix F) (colShiftDir (jointMatrix F))) 0 := by
        simpa [φ] using hasDerivAt_shiftPath G_ext hdiff (jointMatrix F) 0
      have htend := hderiv0.tendsto_slope_zero_right
      have hmem : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
        Filter.mem_of_superset (inter_mem_nhdsWithin (Set.Ioi 0) (Iio_mem_nhds zero_lt_one))
          fun _ ht ↦ ⟨ht.1, ht.2⟩
      have hev : ∀ᶠ t : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          t⁻¹ • (φ (0 + t) - φ 0) ≤ 0 := by
        filter_upwards [hmem] with t ht
        have hle : φ t ≤ φ 0 := by
          have htcc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
          have h := hdpi F (shiftColZero t) (isColStochasticRect_shiftColZero htcc)
          rw [jointMatrix_rowGarble, shiftColZero_mul] at h
          simpa [φ] using h
        rw [zero_add, smul_eq_mul]
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt ht.1)) (sub_nonpos.mpr hle)
      exact le_of_tendsto htend hev
  · rintro ⟨hperm, hderiv⟩ F S hS
    have hshift : ∀ (F' : PMF (Fin 2 × Fin 2)) (l : ℝ) (hl : l ∈ Set.Icc (0 : ℝ) 1),
        G_ext (jointMatrix (rowGarble (shiftColZero l) (isColStochasticRect_shiftColZero hl) F')) ≤
          G_ext (jointMatrix F') := by
      intro F' l hl
      let φ : ℝ → ℝ := fun s ↦ G_ext (jointMatrix F' + s • colShiftDir (jointMatrix F'))
      have hφ_diff : Differentiable ℝ φ := fun s ↦
        (hasDerivAt_shiftPath G_ext hdiff (jointMatrix F') s).differentiableAt
      have hφ_anti : AntitoneOn φ (Set.Icc (0 : ℝ) 1) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc (0 : ℝ) 1) hφ_diff.continuous.continuousOn
          hφ_diff.differentiableOn fun t ht ↦ ?_
        rw [interior_Icc] at ht
        have htcc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
        let Ft : PMF (Fin 2 × Fin 2) :=
          rowGarble (shiftColZero t) (isColStochasticRect_shiftColZero htcc) F'
        have hFt : jointMatrix Ft = jointMatrix F' + t • colShiftDir (jointMatrix F') := by
          rw [jointMatrix_rowGarble, shiftColZero_mul]
        have hdir : colShiftDir (jointMatrix Ft) = (1 - t) • colShiftDir (jointMatrix F') := by
          rw [jointMatrix_rowGarble, colShiftDir_shiftColZero_mul]
        have hd : deriv φ t =
            fderiv ℝ G_ext (jointMatrix Ft) (colShiftDir (jointMatrix F')) := by
          rw [(hasDerivAt_shiftPath G_ext hdiff (jointMatrix F') t).deriv, hFt]
        rw [hd]
        have hsc : fderiv ℝ G_ext (jointMatrix Ft) (colShiftDir (jointMatrix Ft)) =
            (1 - t) * fderiv ℝ G_ext (jointMatrix Ft) (colShiftDir (jointMatrix F')) := by
          rw [hdir, map_smul, smul_eq_mul]
        have hle0 := hderiv Ft
        rw [hsc] at hle0
        exact nonpos_of_mul_nonpos_right hle0 (sub_pos.mpr ht.2)
      have h0l := hφ_anti ⟨le_rfl, zero_le_one⟩ hl hl.1
      rw [jointMatrix_rowGarble, shiftColZero_mul]
      simpa [φ] using h0l
    rcases stochastic_matrix_decomposition S hS with ⟨σ, l₁, l₂, hl₁, hl₂, rfl⟩
    have hσ : IsColStochasticRect (σ.permMatrix ℝ) :=
      isColStochasticRect_iff_mem_colStochastic.mpr Matrix.permMatrix_mem_colStochastic
    let F₁ := rowGarble (shiftColZero l₁) (isColStochasticRect_shiftColZero hl₁) F
    let F₂ := rowGarble swapMatrix isColStochasticRect_swapMatrix F₁
    let F₃ := rowGarble (shiftColZero l₂) (isColStochasticRect_shiftColZero hl₂) F₂
    let F₄ := rowGarble (σ.permMatrix ℝ) hσ F₃
    have hEq : rowGarble (σ.permMatrix ℝ * shiftColZero l₂ * swapMatrix * shiftColZero l₁) hS F =
        F₄ := jointMatrix_injective (by simp [F₄, F₃, F₂, F₁, Matrix.mul_assoc])
    rw [hEq]
    have hstep4 : G_ext (jointMatrix F₄) = G_ext (jointMatrix F₃) := hperm F₃ σ
    have hstep3 : G_ext (jointMatrix F₃) ≤ G_ext (jointMatrix F₂) := hshift F₂ l₂ hl₂
    have hstep2 : G_ext (jointMatrix F₂) = G_ext (jointMatrix F₁) := by
      have hF₂ : F₂ = rowGarble ((Equiv.swap (0 : Fin 2) 1).permMatrix ℝ)
          (isColStochasticRect_iff_mem_colStochastic.mpr Matrix.permMatrix_mem_colStochastic) F₁ :=
        jointMatrix_injective (by simp [F₂, swapMatrix_eq_permMatrix])
      rw [hF₂]
      exact hperm F₁ (Equiv.swap 0 1)
    have hstep1 : G_ext (jointMatrix F₁) ≤ G_ext (jointMatrix F) := hshift F l₁ hl₁
    linarith

private lemma colGarble_le_iff_rowGarble_transpose (G : PMF (Fin 2 × Fin 2) → ℝ) :
    (∀ (F : PMF (Fin 2 × Fin 2)) (T : Matrix (Fin 2) (Fin 2) ℝ) (hT : IsRowStochasticRect T),
      G (colGarble F T hT) ≤ G F) ↔
    (∀ (F : PMF (Fin 2 × Fin 2)) (S : Matrix (Fin 2) (Fin 2) ℝ) (hS : IsColStochasticRect S),
      G (transposePMF (rowGarble S hS F)) ≤ G (transposePMF F)) := by
  constructor
  · intro hcol F S hS
    have h := hcol (transposePMF F) Sᵀ ((transpose_isRowStochasticRect_iff S).mpr hS)
    rwa [← transposePMF_rowGarble S hS F] at h
  · intro hrow F T hT
    have h := hrow (transposePMF F) Tᵀ ((transpose_isColStochasticRect_iff T).mpr hT)
    rwa [← transposePMF_colGarble F T hT, transposePMF_transposePMF,
      transposePMF_transposePMF] at h

private lemma colGarble_perm_iff_rowGarble_transpose (G : PMF (Fin 2 × Fin 2) → ℝ) :
    (∀ (F : PMF (Fin 2 × Fin 2)) (τ : Equiv.Perm (Fin 2)),
      G (colGarble F (τ.permMatrix ℝ)
        (isRowStochasticRect_iff_mem_rowStochastic.mpr Matrix.permMatrix_mem_rowStochastic)) =
        G F) ↔
    (∀ (F : PMF (Fin 2 × Fin 2)) (σ : Equiv.Perm (Fin 2)),
      G (transposePMF (rowGarble (σ.permMatrix ℝ)
        (isColStochasticRect_iff_mem_colStochastic.mpr Matrix.permMatrix_mem_colStochastic) F)) =
        G (transposePMF F)) := by
  constructor
  · intro hcol F σ
    have h := hcol (transposePMF F) σ⁻¹
    have htr : colGarble (transposePMF F) (σ⁻¹.permMatrix ℝ)
        (isRowStochasticRect_iff_mem_rowStochastic.mpr Matrix.permMatrix_mem_rowStochastic) =
        transposePMF (rowGarble (σ.permMatrix ℝ)
          (isColStochasticRect_iff_mem_colStochastic.mpr Matrix.permMatrix_mem_colStochastic)
          F) :=
      jointMatrix_injective (by simp [Matrix.transpose_mul, Matrix.transpose_permMatrix])
    rwa [htr] at h
  · intro hrow F τ
    have h := hrow (transposePMF F) τ⁻¹
    have htr : rowGarble (τ⁻¹.permMatrix ℝ)
        (isColStochasticRect_iff_mem_colStochastic.mpr Matrix.permMatrix_mem_colStochastic)
        (transposePMF F) =
        transposePMF (colGarble F (τ.permMatrix ℝ)
          (isRowStochasticRect_iff_mem_rowStochastic.mpr Matrix.permMatrix_mem_rowStochastic)) :=
      jointMatrix_injective (by simp [Matrix.transpose_mul, Matrix.transpose_permMatrix])
    rwa [htr, transposePMF_transposePMF, transposePMF_transposePMF] at h

private def transposeCLM : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.transpose
      map_add' := fun A B ↦ Matrix.transpose_add A B
      map_smul' := fun c A ↦ Matrix.transpose_smul c A }

/-- Binary-alphabet column data processing inequality (transpose corollary of `Theorem 18`): a
differentiable function of $2 \times 2$ joint distributions satisfies the column DPI iff it is
column permutation invariant and its directional derivative along `rowShiftDir (jointMatrix F)` is
nonpositive for every `F`. -/
theorem binary_alphabet_col_dpi_iff_deriv (G_ext : Matrix (Fin 2) (Fin 2) ℝ → ℝ)
    (hdiff : Differentiable ℝ G_ext) :
    (∀ (F : PMF (Fin 2 × Fin 2)) (T : Matrix (Fin 2) (Fin 2) ℝ) (hT : IsRowStochasticRect T),
      G_ext (jointMatrix (colGarble F T hT)) ≤ G_ext (jointMatrix F)) ↔
    (∀ (F : PMF (Fin 2 × Fin 2)) (τ : Equiv.Perm (Fin 2)),
      G_ext (jointMatrix (colGarble F (τ.permMatrix ℝ)
        (isRowStochasticRect_iff_mem_rowStochastic.mpr Matrix.permMatrix_mem_rowStochastic))) =
        G_ext (jointMatrix F)) ∧
    (∀ F : PMF (Fin 2 × Fin 2),
      fderiv ℝ G_ext (jointMatrix F) (rowShiftDir (jointMatrix F)) ≤ 0) := by
  let G_T : Matrix (Fin 2) (Fin 2) ℝ → ℝ := fun M ↦ G_ext (transposeCLM M)
  have hdiffT : Differentiable ℝ G_T := fun M ↦
    (hdiff (transposeCLM M)).comp M transposeCLM.differentiableAt
  have hiff := binary_alphabet_row_dpi_iff_deriv G_T hdiffT
  have hGT_eq : ∀ F : PMF (Fin 2 × Fin 2),
      G_T (jointMatrix F) = G_ext (jointMatrix (transposePMF F)) :=
    fun F ↦ by simp [G_T, transposeCLM]
  simp_rw [hGT_eq] at hiff
  have hLHS := colGarble_le_iff_rowGarble_transpose (fun F ↦ G_ext (jointMatrix F))
  have hPerm := colGarble_perm_iff_rowGarble_transpose (fun F ↦ G_ext (jointMatrix F))
  have hfderiv : ∀ F : PMF (Fin 2 × Fin 2),
      fderiv ℝ G_T (jointMatrix (transposePMF F)) (colShiftDir (jointMatrix (transposePMF F))) =
        fderiv ℝ G_ext (jointMatrix F) (rowShiftDir (jointMatrix F)) := by
    intro F
    have hcomp : HasFDerivAt G_T
        ((fderiv ℝ G_ext (transposeCLM (jointMatrix (transposePMF F)))).comp transposeCLM)
        (jointMatrix (transposePMF F)) :=
      (hdiff _).hasFDerivAt.comp _ transposeCLM.hasFDerivAt
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
    change fderiv ℝ G_ext (jointMatrix (transposePMF F))ᵀ
      (colShiftDir (jointMatrix (transposePMF F)))ᵀ = _
    rw [jointMatrix_transposePMF, Matrix.transpose_transpose, transpose_colShiftDir_transpose]
  have hDeriv :
      (∀ F : PMF (Fin 2 × Fin 2),
        fderiv ℝ G_ext (jointMatrix F) (rowShiftDir (jointMatrix F)) ≤ 0) ↔
      (∀ F : PMF (Fin 2 × Fin 2),
        fderiv ℝ G_T (jointMatrix F) (colShiftDir (jointMatrix F)) ≤ 0) := by
    constructor
    · intro h F
      have h' := h (transposePMF F)
      rwa [← hfderiv (transposePMF F), transposePMF_transposePMF] at h'
    · intro h F
      rw [← hfderiv F]
      exact h (transposePMF F)
  exact hLHS.trans (hiff.trans (and_congr hPerm.symm hDeriv.symm))

end BinaryAlphabetDPI

/-! ### Part 3: Polynomial Uniqueness and Alphabet Invariance of Estimators -/

section PolynomialUniqueness

private lemma factorial_prod_ne_zero {k n m : ℕ} (q : TallyMatrix k n m) :
    ((k.factorial : ℝ) / (∏ i : Fin n, ∏ j : Fin m, ((q.toFun i j).factorial : ℝ))) ≠ 0 := by
  refine div_ne_zero (by exact_mod_cast Nat.factorial_ne_zero k) ?_
  refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
  exact_mod_cast Nat.factorial_ne_zero _

/-- Uniqueness of sample-order-invariant tally-matrix estimators: two functions `h₁, h₂` on
`TallyMatrix k n m` with identical `tallyExpectation` on every joint distribution `F` coincide
pointwise (requiring nonempty alphabets `n, m > 0`). -/
theorem eq_of_tallyExpectation_eq {k n m : ℕ} [NeZero n] [NeZero m]
    {h₁ h₂ : TallyMatrix k n m → ℝ}
    (heq : ∀ F : PMF (Fin n × Fin m), tallyExpectation F h₁ = tallyExpectation F h₂) :
    h₁ = h₂ := by
  let d : TallyMatrix k n m → ((Fin n × Fin m) →₀ ℕ) :=
    fun q ↦ Finsupp.equivFunOnFinite.symm (fun p ↦ q.toFun p.1 p.2)
  have hd_inj : Function.Injective d := by
    intro q₁ q₂ h
    ext i j
    simpa [d] using DFunLike.congr_fun h (i, j)
  let c : TallyMatrix k n m → ℝ := fun q ↦
    ((k.factorial : ℝ) / (∏ i : Fin n, ∏ j : Fin m, ((q.toFun i j).factorial : ℝ))) *
      (h₁ q - h₂ q)
  let P : MvPolynomial (Fin n × Fin m) ℝ :=
    ∑ q : TallyMatrix k n m, MvPolynomial.monomial (d q) (c q)
  have hvan : P ∈ MvPolynomial.vanishingIdeal ℝ
      (Set.univ.pi fun _ : Fin n × Fin m ↦ Set.Ioi (0 : ℝ)) := by
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro x hx
    have hxpos : ∀ p : Fin n × Fin m, 0 < x p := fun p ↦ hx p (Set.mem_univ p)
    let S : ℝ := ∑ p : Fin n × Fin m, x p
    have hSpos : 0 < S :=
      Finset.sum_pos (fun p _ ↦ hxpos p) ⟨((0 : Fin n), (0 : Fin m)), Finset.mem_univ _⟩
    let M : Matrix (Fin n) (Fin m) ℝ := fun i j ↦ x (i, j) / S
    have hM : IsJointMatrix M := (isJointMatrix_iff M).mpr ⟨
      fun i j ↦ div_nonneg (le_of_lt (hxpos (i, j))) (le_of_lt hSpos),
      by
        simp_rw [M, ← Finset.sum_div]
        rw [← Fintype.sum_prod_type' (f := fun i j ↦ x (i, j))]
        exact div_self (ne_of_gt hSpos)⟩
    let F : PMF (Fin n × Fin m) := ofJointMatrix M hM
    have hF : ∀ i j, x (i, j) = S * jointMatrix F i j := fun i j ↦ by
      rw [jointMatrix_ofJointMatrix]
      exact (mul_div_cancel₀ _ (ne_of_gt hSpos)).symm
    have haeval : MvPolynomial.aeval x P =
        S ^ k * (tallyExpectation F h₁ - tallyExpectation F h₂) := by
      rw [map_sum, ← tallyExpectation_sub, tallyExpectation_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
      have hprod :
          (∏ p : Fin n × Fin m, x p ^ (d q p)) =
            S ^ k * ∏ i : Fin n, ∏ j : Fin m, (jointMatrix F i j) ^ (q.toFun i j) := by
        rw [Fintype.prod_prod_type]
        have hstep :
            (∏ i : Fin n, ∏ j : Fin m, x (i, j) ^ (d q (i, j))) =
              ∏ i : Fin n, ∏ j : Fin m,
                (S ^ (q.toFun i j) * (jointMatrix F i j) ^ (q.toFun i j)) := by
          refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
          have hdq : d q (i, j) = q.toFun i j := by simp [d]
          rw [hdq, hF i j, mul_pow]
        rw [hstep]
        simp_rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, q.sum_eq]
      rw [hprod, multinomialProb_def]
      dsimp [c]
      ring
    rw [haeval, heq F, sub_self, mul_zero]
  have hbot : MvPolynomial.vanishingIdeal ℝ
      (Set.univ.pi fun _ : Fin n × Fin m ↦ Set.Ioi (0 : ℝ)) = ⊥ :=
    MvPolynomial.vanishingIdeal_pi_eq_bot (fun _ ↦ Set.Ioi_infinite 0)
  rw [hbot, Ideal.mem_bot] at hvan
  funext q
  have hcoeff : P.coeff (d q) = 0 := by simp [hvan]
  have hcoeffP : P.coeff (d q) = c q := by
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single q]
    · simp [MvPolynomial.coeff_monomial]
    · intro q' _ hne
      simp [MvPolynomial.coeff_monomial, hd_inj.ne hne]
    · intro h
      exact absurd (Finset.mem_univ q) h
  rw [hcoeffP] at hcoeff
  exact sub_eq_zero.mp ((mul_eq_zero.mp hcoeff).resolve_left (factorial_prod_ne_zero q))

/-- Row permutation of a tally matrix: `(rowPermTally σ q).toFun i j = q.toFun (σ⁻¹ i) j`. -/
def rowPermTally {k n m : ℕ} (σ : Equiv.Perm (Fin n)) (q : TallyMatrix k n m) :
    TallyMatrix k n m where
  toFun i j := q.toFun (σ⁻¹ i) j
  sum_eq := by
    rw [Equiv.sum_comp σ⁻¹ (fun i ↦ ∑ j : Fin m, q.toFun i j)]
    exact q.sum_eq

/-- Column permutation of a tally matrix: `(colPermTally q τ).toFun i j = q.toFun i (τ⁻¹ j)`. -/
def colPermTally {k n m : ℕ} (q : TallyMatrix k n m) (τ : Equiv.Perm (Fin m)) :
    TallyMatrix k n m where
  toFun i j := q.toFun i (τ⁻¹ j)
  sum_eq := by
    have hinner : ∀ i : Fin n, (∑ j : Fin m, q.toFun i (τ⁻¹ j)) = ∑ j : Fin m, q.toFun i j :=
      fun i ↦ Equiv.sum_comp τ⁻¹ (fun j ↦ q.toFun i j)
    simp_rw [hinner]
    exact q.sum_eq

@[simp, grind =]
lemma rowPermTally_toFun {k n m : ℕ} (σ : Equiv.Perm (Fin n)) (q : TallyMatrix k n m)
    (i : Fin n) (j : Fin m) :
    (rowPermTally σ q).toFun i j = q.toFun (σ⁻¹ i) j := (rfl)

@[simp, grind =]
lemma colPermTally_toFun {k n m : ℕ} (q : TallyMatrix k n m) (τ : Equiv.Perm (Fin m))
    (i : Fin n) (j : Fin m) :
    (colPermTally q τ).toFun i j = q.toFun i (τ⁻¹ j) := (rfl)

lemma rowPermTally_inv_rowPermTally {k n m : ℕ} (σ : Equiv.Perm (Fin n)) (q : TallyMatrix k n m) :
    rowPermTally σ⁻¹ (rowPermTally σ q) = q := by
  ext i j; simp

lemma colPermTally_colPermTally_inv {k n m : ℕ} (q : TallyMatrix k n m) (τ : Equiv.Perm (Fin m)) :
    colPermTally (colPermTally q τ) τ⁻¹ = q := by
  ext i j; simp

lemma tallyExpectation_rowGarble_permMatrix {k n m : ℕ} (σ : Equiv.Perm (Fin n))
    (F : PMF (Fin n × Fin m)) (h : TallyMatrix k n m → ℝ) :
    tallyExpectation (rowGarble (σ.permMatrix ℝ)
      (isColStochasticRect_iff_mem_colStochastic.mpr Matrix.permMatrix_mem_colStochastic) F) h =
      tallyExpectation F (fun q ↦ h (rowPermTally σ⁻¹ q)) := by
  rw [tallyExpectation_def, tallyExpectation_def]
  let e : TallyMatrix k n m ≃ TallyMatrix k n m :=
    { toFun := rowPermTally σ⁻¹
      invFun := rowPermTally σ
      left_inv := fun q ↦ by ext i j; simp
      right_inv := fun q ↦ by ext i j; simp }
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  dsimp [e]
  congr 1
  rw [multinomialProb_def, multinomialProb_def]
  congr 1
  · congr 1
    simp only [rowPermTally_toFun, inv_inv]
    exact Equiv.prod_comp σ (fun i ↦ ∏ j : Fin m, ((q.toFun i j).factorial : ℝ))
  · simp only [jointMatrix_rowGarble, permMatrix_mul_apply, rowPermTally_toFun, inv_inv]
    exact Equiv.prod_comp σ (fun i ↦ ∏ j : Fin m, (jointMatrix F i j) ^ (q.toFun i j))

lemma tallyExpectation_colGarble_permMatrix {k n m : ℕ} (τ : Equiv.Perm (Fin m))
    (F : PMF (Fin n × Fin m)) (h : TallyMatrix k n m → ℝ) :
    tallyExpectation (colGarble F (τ.permMatrix ℝ)
      (isRowStochasticRect_iff_mem_rowStochastic.mpr Matrix.permMatrix_mem_rowStochastic)) h =
      tallyExpectation F (fun q ↦ h (colPermTally q τ)) := by
  rw [tallyExpectation_def, tallyExpectation_def]
  let e : TallyMatrix k n m ≃ TallyMatrix k n m :=
    { toFun := fun q ↦ colPermTally q τ
      invFun := fun q ↦ colPermTally q τ⁻¹
      left_inv := fun q ↦ by ext i j; simp
      right_inv := fun q ↦ by ext i j; simp }
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  dsimp [e]
  congr 1
  rw [multinomialProb_def, multinomialProb_def]
  congr 1
  · congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [colPermTally_toFun]
    exact Equiv.prod_comp τ⁻¹ (fun j ↦ ((q.toFun i j).factorial : ℝ))
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [jointMatrix_colGarble, mul_permMatrix_apply, colPermTally_toFun]
    exact Equiv.prod_comp τ⁻¹ (fun j ↦ (jointMatrix F i j) ^ (q.toFun i j))

/-- Row-alphabet invariance for sample-order-invariant row mutual information estimators. -/
theorem tally_rowPerm_invariant_of_isRowMutualInformation {k n m : ℕ}
    {h : TallyMatrix k n m → ℝ}
    (hMI : IsRowMutualInformation (fun F : PMF (Fin n × Fin m) ↦ tallyExpectation F h))
    (σ : Equiv.Perm (Fin n)) (q : TallyMatrix k n m) :
    h (rowPermTally σ q) = h q := by
  by_cases hn : n = 0
  · subst hn; have hq : rowPermTally σ q = q := by ext i; exact i.elim0
    rw [hq]
  · by_cases hm : m = 0
    · subst hm; have hq : rowPermTally σ q = q := by ext _ j; exact j.elim0
      rw [hq]
    · have : NeZero n := ⟨hn⟩
      have : NeZero m := ⟨hm⟩
      have heq : ∀ F : PMF (Fin n × Fin m),
          tallyExpectation F (fun q' ↦ h (rowPermTally σ q')) = tallyExpectation F h := by
        intro F
        have h1 := tallyExpectation_rowGarble_permMatrix σ⁻¹ F h
        simp only [inv_inv] at h1
        rw [← h1]
        exact hMI.row_perm σ⁻¹ F
      exact congrFun (eq_of_tallyExpectation_eq heq) q

/-- Column-alphabet invariance for sample-order-invariant column mutual information estimators. -/
theorem tally_colPerm_invariant_of_isColMutualInformation {k n m : ℕ}
    {h : TallyMatrix k n m → ℝ}
    (hMI : IsColMutualInformation (fun F : PMF (Fin n × Fin m) ↦ tallyExpectation F h))
    (τ : Equiv.Perm (Fin m)) (q : TallyMatrix k n m) :
    h (colPermTally q τ) = h q := by
  by_cases hn : n = 0
  · subst hn; have hq : colPermTally q τ = q := by ext i; exact i.elim0
    rw [hq]
  · by_cases hm : m = 0
    · subst hm; have hq : colPermTally q τ = q := by ext _ j; exact j.elim0
      rw [hq]
    · have : NeZero n := ⟨hn⟩
      have : NeZero m := ⟨hm⟩
      have heq : ∀ F : PMF (Fin n × Fin m),
          tallyExpectation F (fun q' ↦ h (colPermTally q' τ)) = tallyExpectation F h := by
        intro F
        rw [← tallyExpectation_colGarble_permMatrix τ F h]
        exact hMI.col_perm τ F
      exact congrFun (eq_of_tallyExpectation_eq heq) q

/-- Alphabet invariance of sample-order-invariant mutual information estimators. -/
theorem tally_alphabet_invariant_of_isMutualInformation {k n m : ℕ}
    {h : TallyMatrix k n m → ℝ}
    (hMI : IsMutualInformation (fun F : PMF (Fin n × Fin m) ↦ tallyExpectation F h)) :
    (∀ (q : TallyMatrix k n m) (σ : Equiv.Perm (Fin n)), h (rowPermTally σ q) = h q) ∧
    (∀ (q : TallyMatrix k n m) (τ : Equiv.Perm (Fin m)), h (colPermTally q τ) = h q) := by
  have hMI' := (isMutualInformation_iff _).mp hMI
  have hrow : IsRowMutualInformation (fun F ↦ tallyExpectation F h) :=
    (isRowMutualInformation_iff _).mpr ⟨hMI'.1, hMI'.2.2⟩
  have hcol : IsColMutualInformation (fun F ↦ tallyExpectation F h) :=
    (isColMutualInformation_iff _).mpr ⟨hMI'.2.1, hMI'.2.2⟩
  exact ⟨fun q σ ↦ tally_rowPerm_invariant_of_isRowMutualInformation hrow σ q,
    fun q τ ↦ tally_colPerm_invariant_of_isColMutualInformation hcol τ q⟩

end PolynomialUniqueness

/-! ### Part 4: Independence-Induced Linear Constraints -/

section IndependenceConstraints

/-- Independence-induced linear constraints:
if a sample-order-invariant `k`-sample estimator `h` has zero expectation on every independent
joint distribution, then for every row-sum profile `r : Fin n → ℕ` and column-sum profile
`c : Fin m → ℕ` (in particular every antitone pair summing to `k`), the multinomial-weighted sum
of `h q` over tally matrices with row sums `r` and column sums `c` vanishes. -/
theorem independence_induced_linear_constraints {k n m : ℕ} [NeZero n] [NeZero m]
    {h : TallyMatrix k n m → ℝ}
    (hind : ∀ F : PMF (Fin n × Fin m), IsIndependentPlay F → tallyExpectation F h = 0)
    (r : Fin n → ℕ) (c : Fin m → ℕ) :
    ∑ q ∈ Finset.univ.filter (fun q : TallyMatrix k n m ↦
        (∀ i : Fin n, ∑ j : Fin m, q.toFun i j = r i) ∧
        (∀ j : Fin m, ∑ i : Fin n, q.toFun i j = c j)),
      ((k.factorial : ℝ) / (∏ i : Fin n, ∏ j : Fin m, ((q.toFun i j).factorial : ℝ))) * h q =
      0 := by
  let e : TallyMatrix k n m → ((Fin n ⊕ Fin m) →₀ ℕ) := fun q ↦
    Finsupp.equivFunOnFinite.symm (Sum.elim (fun i ↦ ∑ j : Fin m, q.toFun i j)
      (fun j ↦ ∑ i : Fin n, q.toFun i j))
  let w : TallyMatrix k n m → ℝ := fun q ↦
    ((k.factorial : ℝ) / (∏ i : Fin n, ∏ j : Fin m, ((q.toFun i j).factorial : ℝ))) * h q
  let Q : MvPolynomial (Fin n ⊕ Fin m) ℝ :=
    ∑ q : TallyMatrix k n m, MvPolynomial.monomial (e q) (w q)
  have hvan : Q ∈ MvPolynomial.vanishingIdeal ℝ
      (Set.univ.pi fun _ : Fin n ⊕ Fin m ↦ Set.Ioi (0 : ℝ)) := by
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro z hz
    have hzpos : ∀ s : Fin n ⊕ Fin m, 0 < z s := fun s ↦ hz s (Set.mem_univ s)
    let Sv : ℝ := ∑ i : Fin n, z (Sum.inl i)
    let Sw : ℝ := ∑ j : Fin m, z (Sum.inr j)
    have hSv : 0 < Sv := Finset.sum_pos (fun i _ ↦ hzpos (Sum.inl i)) ⟨0, Finset.mem_univ _⟩
    have hSw : 0 < Sw := Finset.sum_pos (fun j _ ↦ hzpos (Sum.inr j)) ⟨0, Finset.mem_univ _⟩
    have hv : IsProbDist (fun i : Fin n ↦ z (Sum.inl i) / Sv) :=
      ⟨fun i ↦ div_nonneg (le_of_lt (hzpos _)) (le_of_lt hSv), by
        rw [← Finset.sum_div]; exact div_self (ne_of_gt hSv)⟩
    have hw : IsProbDist (fun j : Fin m ↦ z (Sum.inr j) / Sw) :=
      ⟨fun j ↦ div_nonneg (le_of_lt (hzpos _)) (le_of_lt hSw), by
        rw [← Finset.sum_div]; exact div_self (ne_of_gt hSw)⟩
    let M : Matrix (Fin n) (Fin m) ℝ :=
      Matrix.vecMulVec (fun i ↦ (hv.toPMF i).toReal) (fun j ↦ (hw.toPMF j).toReal)
    have hM : IsJointMatrix M := (isJointMatrix_iff M).mpr ⟨
      fun i j ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      by
        simp only [M, Matrix.vecMulVec_apply]
        simp_rw [← Finset.mul_sum, PMF.sum_toReal_eq_one hw.toPMF, mul_one]
        exact PMF.sum_toReal_eq_one hv.toPMF⟩
    let F : PMF (Fin n × Fin m) := ofJointMatrix M hM
    have hFind : IsIndependentPlay F :=
      (isIndependentPlay_iff_jointMatrix F).mpr ⟨hv.toPMF, hw.toPMF, jointMatrix_ofJointMatrix _ _⟩
    have haeval : MvPolynomial.aeval z Q = Sv ^ k * Sw ^ k * tallyExpectation F h := by
      rw [map_sum, tallyExpectation_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Fintype.prod_sum_type]
      have hL : (∏ i : Fin n, z (Sum.inl i) ^ (e q (Sum.inl i))) =
          Sv ^ k * ∏ i : Fin n, (hv.toPMF i).toReal ^ (∑ j : Fin m, q.toFun i j) := by
        have h1 : ∀ i : Fin n, z (Sum.inl i) = Sv * (hv.toPMF i).toReal := fun i ↦ by
          rw [IsProbDist.toReal_toPMF_apply]
          exact (mul_div_cancel₀ _ (ne_of_gt hSv)).symm
        have hstep :
            (∏ i : Fin n, z (Sum.inl i) ^ (e q (Sum.inl i))) =
              ∏ i : Fin n,
                (Sv ^ (∑ j : Fin m, q.toFun i j) *
                  (hv.toPMF i).toReal ^ (∑ j : Fin m, q.toFun i j)) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          have heq : e q (Sum.inl i) = ∑ j : Fin m, q.toFun i j := by simp [e]
          rw [heq, h1 i, mul_pow]
        rw [hstep, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, q.sum_eq]
      have hR : (∏ j : Fin m, z (Sum.inr j) ^ (e q (Sum.inr j))) =
          Sw ^ k * ∏ j : Fin m, (hw.toPMF j).toReal ^ (∑ i : Fin n, q.toFun i j) := by
        have h1 : ∀ j : Fin m, z (Sum.inr j) = Sw * (hw.toPMF j).toReal := fun j ↦ by
          rw [IsProbDist.toReal_toPMF_apply]
          exact (mul_div_cancel₀ _ (ne_of_gt hSw)).symm
        have hstep :
            (∏ j : Fin m, z (Sum.inr j) ^ (e q (Sum.inr j))) =
              ∏ j : Fin m,
                (Sw ^ (∑ i : Fin n, q.toFun i j) *
                  (hw.toPMF j).toReal ^ (∑ i : Fin n, q.toFun i j)) := by
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          have heq : e q (Sum.inr j) = ∑ i : Fin n, q.toFun i j := by simp [e]
          rw [heq, h1 j, mul_pow]
        have hsum_col : (∑ j : Fin m, ∑ i : Fin n, q.toFun i j) = k := by
          rw [Finset.sum_comm]; exact q.sum_eq
        rw [hstep, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum_col]
      have hFprod :
          (∏ i : Fin n, ∏ j : Fin m, (jointMatrix F i j) ^ (q.toFun i j)) =
            (∏ i : Fin n, (hv.toPMF i).toReal ^ (∑ j : Fin m, q.toFun i j)) *
            (∏ j : Fin m, (hw.toPMF j).toReal ^ (∑ i : Fin n, q.toFun i j)) := by
        have h1 : ∀ i j, (jointMatrix F i j) ^ (q.toFun i j) =
            (hv.toPMF i).toReal ^ (q.toFun i j) * (hw.toPMF j).toReal ^ (q.toFun i j) := by
          intro i j; rw [jointMatrix_ofJointMatrix]; simp [M, Matrix.vecMulVec_apply, mul_pow]
        simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
        congr 1
        rw [Finset.prod_comm]
        simp_rw [Finset.prod_pow_eq_pow_sum]
      rw [hL, hR, multinomialProb_def, hFprod]
      dsimp [w]
      ring
    rw [haeval, hind F hFind, mul_zero]
  have hbot : MvPolynomial.vanishingIdeal ℝ
      (Set.univ.pi fun _ : Fin n ⊕ Fin m ↦ Set.Ioi (0 : ℝ)) = ⊥ :=
    MvPolynomial.vanishingIdeal_pi_eq_bot (fun _ ↦ Set.Ioi_infinite 0)
  rw [hbot, Ideal.mem_bot] at hvan
  let d_rc : (Fin n ⊕ Fin m) →₀ ℕ := Finsupp.equivFunOnFinite.symm (Sum.elim r c)
  have hcoeff : Q.coeff d_rc = 0 := by simp [hvan]
  rw [MvPolynomial.coeff_sum] at hcoeff
  have hfilt :
      (∑ q : TallyMatrix k n m, (MvPolynomial.monomial (e q) (w q)).coeff d_rc) =
        ∑ q ∈ Finset.univ.filter (fun q : TallyMatrix k n m ↦
          (∀ i : Fin n, ∑ j : Fin m, q.toFun i j = r i) ∧
          (∀ j : Fin m, ∑ i : Fin n, q.toFun i j = c j)), w q := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [MvPolynomial.coeff_monomial]
    have hiff : e q = d_rc ↔
        (∀ i : Fin n, ∑ j : Fin m, q.toFun i j = r i) ∧
        (∀ j : Fin m, ∑ i : Fin n, q.toFun i j = c j) := by
      constructor
      · intro h
        exact ⟨fun i ↦ by simpa [e, d_rc] using DFunLike.congr_fun h (Sum.inl i),
          fun j ↦ by simpa [e, d_rc] using DFunLike.congr_fun h (Sum.inr j)⟩
      · rintro ⟨hr, hc⟩
        ext s
        cases s with
        | inl i => simpa [e, d_rc] using hr i
        | inr j => simpa [e, d_rc] using hc j
    by_cases hcond : e q = d_rc
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h),
        ite_eq_left_iff.mpr (fun h ↦ absurd (hiff.mp hcond) h)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond),
        ite_eq_right_iff.mpr (fun h ↦ absurd (hiff.mpr h) hcond)]
  rwa [hfilt] at hcoeff

end IndependenceConstraints

/-! ### Part 5: Binary-Alphabet Data Processing Inequality for Estimators -/

section EstimatorBinaryDPI

/-- Transpose of a tally matrix: `(transposeTally q).toFun j i = q.toFun i j`. -/
def transposeTally {k n m : ℕ} (q : TallyMatrix k n m) : TallyMatrix k m n where
  toFun j i := q.toFun i j
  sum_eq := by rw [Finset.sum_comm]; exact q.sum_eq

@[simp, grind =]
lemma transposeTally_toFun {k n m : ℕ} (q : TallyMatrix k n m) (j : Fin m) (i : Fin n) :
    (transposeTally q).toFun j i = q.toFun i j := (rfl)

lemma transposeTally_transposeTally {k n m : ℕ} (q : TallyMatrix k n m) :
    transposeTally (transposeTally q) = q := by
  ext i j; rfl

lemma tallyExpectation_transposePMF {k n m : ℕ} (F : PMF (Fin n × Fin m))
    (h : TallyMatrix k m n → ℝ) :
    tallyExpectation (transposePMF F) h =
      tallyExpectation F (fun q ↦ h (transposeTally q)) := by
  rw [tallyExpectation_def, tallyExpectation_def]
  let e : TallyMatrix k n m ≃ TallyMatrix k m n :=
    { toFun := transposeTally
      invFun := transposeTally
      left_inv := transposeTally_transposeTally
      right_inv := transposeTally_transposeTally }
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  dsimp [e]
  congr 1
  rw [multinomialProb_def, multinomialProb_def]
  congr 1
  · congr 1
    rw [Finset.prod_comm]
    rfl
  · rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
    simp

/-- Shift one count in column `j` from row `1` to row `0`: adds `1` at `(0, j)` and subtracts `1`
at `(1, j)`. -/
def tallyShiftRow {k : ℕ} (q : TallyMatrix k 2 2) (j : Fin 2) (hq : 0 < q.toFun 1 j) :
    TallyMatrix k 2 2 where
  toFun i j' :=
    if j' = j then (if i = 0 then q.toFun 0 j + 1 else q.toFun 1 j - 1) else q.toFun i j'
  sum_eq := by
    have hqsum := q.sum_eq
    fin_cases j <;> simp [Fin.sum_univ_two] at hq hqsum ⊢ <;> omega

/-- Shift one count in row `i` from column `1` to column `0`: adds `1` at `(i, 0)` and subtracts
`1` at `(i, 1)`. -/
def tallyShiftCol {k : ℕ} (q : TallyMatrix k 2 2) (i : Fin 2) (hq : 0 < q.toFun i 1) :
    TallyMatrix k 2 2 where
  toFun i' j :=
    if i' = i then (if j = 0 then q.toFun i 0 + 1 else q.toFun i 1 - 1) else q.toFun i' j
  sum_eq := by
    have hqsum := q.sum_eq
    fin_cases i <;> simp [Fin.sum_univ_two] at hq hqsum ⊢ <;> omega

@[simp, grind =]
lemma tallyShiftRow_toFun {k : ℕ} (q : TallyMatrix k 2 2) (j : Fin 2) (hq : 0 < q.toFun 1 j)
    (i j' : Fin 2) :
    (tallyShiftRow q j hq).toFun i j' =
      if j' = j then (if i = 0 then q.toFun 0 j + 1 else q.toFun 1 j - 1) else q.toFun i j' :=
  (rfl)

@[simp, grind =]
lemma tallyShiftCol_toFun {k : ℕ} (q : TallyMatrix k 2 2) (i : Fin 2) (hq : 0 < q.toFun i 1)
    (i' j : Fin 2) :
    (tallyShiftCol q i hq).toFun i' j =
      if i' = i then (if j = 0 then q.toFun i 0 + 1 else q.toFun i 1 - 1) else q.toFun i' j :=
  (rfl)

private lemma transposeTally_tallyShiftRow {k : ℕ} (q : TallyMatrix k 2 2) (i : Fin 2)
    (hq : 0 < q.toFun i 1) :
    transposeTally (tallyShiftRow (transposeTally q) i hq) = tallyShiftCol q i hq := by
  ext i' j
  fin_cases i <;> fin_cases i' <;> fin_cases j <;> simp

private def tallyShiftRowDown {k : ℕ} (q : TallyMatrix k 2 2) (j : Fin 2) (hq : 0 < q.toFun 0 j) :
    TallyMatrix k 2 2 where
  toFun i j' :=
    if j' = j then (if i = 0 then q.toFun 0 j - 1 else q.toFun 1 j + 1) else q.toFun i j'
  sum_eq := by
    have hqsum := q.sum_eq
    fin_cases j <;> simp [Fin.sum_univ_two] at hq hqsum ⊢ <;> omega

/-- Smooth polynomial extension of `tallyExpectation · h` to all real `n × m` matrices. -/
def tallyPoly {k n m : ℕ} (h : TallyMatrix k n m → ℝ) (M : Matrix (Fin n) (Fin m) ℝ) : ℝ :=
  ∑ q : TallyMatrix k n m,
    ((k.factorial : ℝ) / (∏ i : Fin n, ∏ j : Fin m, ((q.toFun i j).factorial : ℝ))) *
      (∏ i : Fin n, ∏ j : Fin m, (M i j) ^ (q.toFun i j)) * h q

lemma tallyPoly_def {k n m : ℕ} (h : TallyMatrix k n m → ℝ) (M : Matrix (Fin n) (Fin m) ℝ) :
    tallyPoly h M =
      ∑ q : TallyMatrix k n m,
        ((k.factorial : ℝ) / (∏ i : Fin n, ∏ j : Fin m, ((q.toFun i j).factorial : ℝ))) *
          (∏ i : Fin n, ∏ j : Fin m, (M i j) ^ (q.toFun i j)) * h q := (rfl)

@[simp, grind =]
lemma tallyPoly_jointMatrix {k n m : ℕ} (h : TallyMatrix k n m → ℝ)
    (F : PMF (Fin n × Fin m)) :
    tallyPoly h (jointMatrix F) = tallyExpectation F h := by
  rw [tallyPoly_def, tallyExpectation_def]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [multinomialProb_def]

private lemma differentiableAt_finset_prod {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → E → ℝ) (x : E) (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    DifferentiableAt ℝ (fun y ↦ ∏ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [differentiableAt_const]
  | insert a s ha ih =>
    have hfun : (fun y ↦ ∏ i ∈ insert a s, f i y) = fun y ↦ f a y * ∏ i ∈ s, f i y := by
      funext y; exact Finset.prod_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma differentiable_tallyPoly {k n m : ℕ} (h : TallyMatrix k n m → ℝ) :
    Differentiable ℝ (tallyPoly h) := by
  intro M
  change DifferentiableAt ℝ (fun N : Matrix (Fin n) (Fin m) ℝ ↦
    ∑ q : TallyMatrix k n m,
      ((k.factorial : ℝ) / (∏ i : Fin n, ∏ j : Fin m, ((q.toFun i j).factorial : ℝ))) *
        (∏ i : Fin n, ∏ j : Fin m, (N i j) ^ (q.toFun i j)) * h q) M
  refine DifferentiableAt.fun_sum fun q _ ↦ ?_
  refine ((differentiableAt_const _).mul ?_).mul (differentiableAt_const _)
  refine differentiableAt_finset_prod Finset.univ _ M fun i _ ↦ ?_
  refine differentiableAt_finset_prod Finset.univ _ M fun j _ ↦ ?_
  let coord : Matrix (Fin n) (Fin m) ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun N ↦ N i j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  exact coord.differentiableAt.pow (q.toFun i j)

private lemma hasDerivAt_monomial_shiftPath {k : ℕ} (q : TallyMatrix k 2 2)
    (M : Matrix (Fin 2) (Fin 2) ℝ) :
    HasDerivAt
      (fun t : ℝ ↦
        ∏ i : Fin 2, ∏ j : Fin 2, ((M + t • colShiftDir M) i j) ^ (q.toFun i j))
      ((q.toFun 0 0 : ℝ) * M 0 0 ^ (q.toFun 0 0 - 1) * M 0 1 ^ q.toFun 0 1 *
          M 1 0 ^ (q.toFun 1 0 + 1) * M 1 1 ^ q.toFun 1 1 +
       (q.toFun 0 1 : ℝ) * M 0 0 ^ q.toFun 0 0 * M 0 1 ^ (q.toFun 0 1 - 1) *
          M 1 0 ^ q.toFun 1 0 * M 1 1 ^ (q.toFun 1 1 + 1) -
       ((q.toFun 1 0 : ℝ) + (q.toFun 1 1 : ℝ)) *
          (M 0 0 ^ q.toFun 0 0 * M 0 1 ^ q.toFun 0 1 *
            M 1 0 ^ q.toFun 1 0 * M 1 1 ^ q.toFun 1 1)) 0 := by
  have heq : (fun t : ℝ ↦
      ∏ i : Fin 2, ∏ j : Fin 2, ((M + t • colShiftDir M) i j) ^ (q.toFun i j)) =
      fun t : ℝ ↦
        ((M 0 0 + t * M 1 0) ^ q.toFun 0 0 * (M 0 1 + t * M 1 1) ^ q.toFun 0 1) *
        ((M 1 0 + t * (-M 1 0)) ^ q.toFun 1 0 * (M 1 1 + t * (-M 1 1)) ^ q.toFun 1 1) := by
    funext t
    simp [Fin.prod_univ_two, colShiftDir_def]
  rw [heq]
  have h00 : HasDerivAt (fun t : ℝ ↦ (M 0 0 + t * M 1 0) ^ q.toFun 0 0)
      ((q.toFun 0 0 : ℝ) * M 0 0 ^ (q.toFun 0 0 - 1) * M 1 0) 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ M 0 0 + t * M 1 0) (M 1 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (M 1 0)).const_add (M 0 0)
    simpa using hlin.fun_pow (q.toFun 0 0)
  have h01 : HasDerivAt (fun t : ℝ ↦ (M 0 1 + t * M 1 1) ^ q.toFun 0 1)
      ((q.toFun 0 1 : ℝ) * M 0 1 ^ (q.toFun 0 1 - 1) * M 1 1) 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ M 0 1 + t * M 1 1) (M 1 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (M 1 1)).const_add (M 0 1)
    simpa using hlin.fun_pow (q.toFun 0 1)
  have h10 : HasDerivAt (fun t : ℝ ↦ (M 1 0 + t * (-M 1 0)) ^ q.toFun 1 0)
      (-((q.toFun 1 0 : ℝ) * M 1 0 ^ q.toFun 1 0)) 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ M 1 0 + t * (-M 1 0)) (-M 1 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (-M 1 0)).const_add (M 1 0)
    have hp := hlin.fun_pow (q.toFun 1 0)
    have hval : (q.toFun 1 0 : ℝ) * (M 1 0 + 0 * -M 1 0) ^ (q.toFun 1 0 - 1) * -M 1 0 =
        -((q.toFun 1 0 : ℝ) * M 1 0 ^ q.toFun 1 0) := by
      cases hn : q.toFun 1 0 with
      | zero => simp
      | succ r => simp [pow_succ]; ring
    rwa [hval] at hp
  have h11 : HasDerivAt (fun t : ℝ ↦ (M 1 1 + t * (-M 1 1)) ^ q.toFun 1 1)
      (-((q.toFun 1 1 : ℝ) * M 1 1 ^ q.toFun 1 1)) 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ M 1 1 + t * (-M 1 1)) (-M 1 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (-M 1 1)).const_add (M 1 1)
    have hp := hlin.fun_pow (q.toFun 1 1)
    have hval : (q.toFun 1 1 : ℝ) * (M 1 1 + 0 * -M 1 1) ^ (q.toFun 1 1 - 1) * -M 1 1 =
        -((q.toFun 1 1 : ℝ) * M 1 1 ^ q.toFun 1 1) := by
      cases hn : q.toFun 1 1 with
      | zero => simp
      | succ r => simp [pow_succ]; ring
    rwa [hval] at hp
  have hcomb := (h00.fun_mul h01).fun_mul (h10.fun_mul h11)
  convert hcomb using 1
  simp only [zero_mul, add_zero, pow_succ]
  ring

private lemma factorial_shift_ratio (a b : ℕ) (ha : 0 < a) :
    (a : ℝ) / ((a.factorial : ℝ) * (b.factorial : ℝ)) =
      ((b + 1 : ℕ) : ℝ) / (((a - 1).factorial : ℝ) * ((b + 1).factorial : ℝ)) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ha)
  have h1 : ((r + 1).factorial : ℝ) = ((r + 1 : ℕ) : ℝ) * (r.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ r
  have h2 : ((b + 1).factorial : ℝ) = ((b + 1 : ℕ) : ℝ) * (b.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ b
  have hne1 : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hne2 : ((b + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hne3 : (r.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
  have hne4 : (b.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero b
  change ((r + 1 : ℕ) : ℝ) / (((r + 1).factorial : ℝ) * (b.factorial : ℝ)) =
    ((b + 1 : ℕ) : ℝ) / ((r.factorial : ℝ) * ((b + 1).factorial : ℝ))
  rw [h1, h2]
  field_simp

private lemma sum_tallyShiftRow_col {k : ℕ} (h : TallyMatrix k 2 2 → ℝ)
    (F : PMF (Fin 2 × Fin 2)) (j : Fin 2) :
    (∑ q : TallyMatrix k 2 2,
      ((k.factorial : ℝ) / (∏ i : Fin 2, ∏ j' : Fin 2, ((q.toFun i j').factorial : ℝ))) *
        (q.toFun 0 j : ℝ) *
        (jointMatrix F 0 j ^ (q.toFun 0 j - 1) * jointMatrix F 1 j ^ (q.toFun 1 j + 1) *
          (jointMatrix F 0 (1 - j) ^ q.toFun 0 (1 - j) *
            jointMatrix F 1 (1 - j) ^ q.toFun 1 (1 - j))) * h q) =
      ∑ q : TallyMatrix k 2 2, multinomialProb F q *
        (if hq : 0 < q.toFun 1 j then h (tallyShiftRow q j hq) * (q.toFun 1 j : ℝ) else 0) := by
  have hL :
      (∑ q : TallyMatrix k 2 2,
        ((k.factorial : ℝ) / (∏ i : Fin 2, ∏ j' : Fin 2, ((q.toFun i j').factorial : ℝ))) *
          (q.toFun 0 j : ℝ) *
          (jointMatrix F 0 j ^ (q.toFun 0 j - 1) * jointMatrix F 1 j ^ (q.toFun 1 j + 1) *
            (jointMatrix F 0 (1 - j) ^ q.toFun 0 (1 - j) *
              jointMatrix F 1 (1 - j) ^ q.toFun 1 (1 - j))) * h q) =
        ∑ q ∈ Finset.univ.filter (fun q : TallyMatrix k 2 2 ↦ 0 < q.toFun 0 j),
          ((k.factorial : ℝ) / (∏ i : Fin 2, ∏ j' : Fin 2, ((q.toFun i j').factorial : ℝ))) *
            (q.toFun 0 j : ℝ) *
            (jointMatrix F 0 j ^ (q.toFun 0 j - 1) * jointMatrix F 1 j ^ (q.toFun 1 j + 1) *
              (jointMatrix F 0 (1 - j) ^ q.toFun 0 (1 - j) *
                jointMatrix F 1 (1 - j) ^ q.toFun 1 (1 - j))) * h q := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases hq : 0 < q.toFun 0 j
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hq h)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hq)]
      have hz : q.toFun 0 j = 0 := Nat.eq_zero_of_not_pos hq
      simp [hz]
  have hR :
      (∑ q : TallyMatrix k 2 2, multinomialProb F q *
          (if hq : 0 < q.toFun 1 j then h (tallyShiftRow q j hq) * (q.toFun 1 j : ℝ) else 0)) =
        ∑ q ∈ Finset.univ.filter (fun q : TallyMatrix k 2 2 ↦ 0 < q.toFun 1 j),
          multinomialProb F q *
            (if hq : 0 < q.toFun 1 j then h (tallyShiftRow q j hq) * (q.toFun 1 j : ℝ) else 0) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases hq : 0 < q.toFun 1 j
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hq h)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hq),
        dite_eq_right_iff.mpr (fun h ↦ absurd h hq), mul_zero]
  rw [hL, hR]
  refine Finset.sum_bij (fun q hq ↦ tallyShiftRowDown q j (Finset.mem_filter.mp hq).2)
    (fun q hq ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [tallyShiftRowDown]⟩)
    (fun q₁ h₁ q₂ h₂ heq ↦ by
      have hq₁ := (Finset.mem_filter.mp h₁).2
      have hq₂ := (Finset.mem_filter.mp h₂).2
      ext i j'
      have hij := congrArg (fun q : TallyMatrix k 2 2 ↦ q.toFun i j') heq
      fin_cases j <;> fin_cases i <;> fin_cases j' <;>
        simp [tallyShiftRowDown] at hq₁ hq₂ hij ⊢ <;> omega)
    (fun q' hq' ↦ by
      have hpos := (Finset.mem_filter.mp hq').2
      refine ⟨tallyShiftRow q' j hpos,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [tallyShiftRow]⟩, ?_⟩
      ext i j'
      fin_cases j <;> fin_cases i <;> fin_cases j' <;>
        simp [tallyShiftRowDown, tallyShiftRow] at hpos ⊢ <;> omega)
    fun q hq ↦ ?_
  have hpos : 0 < q.toFun 0 j := (Finset.mem_filter.mp hq).2
  have hpos' : 0 < (tallyShiftRowDown q j hpos).toFun 1 j := by simp [tallyShiftRowDown]
  rw [dite_eq_left_of_eq_true (eq_true hpos')]
  have hback : tallyShiftRow (tallyShiftRowDown q j hpos) j hpos' = q := by
    ext i j'
    fin_cases j <;> fin_cases i <;> fin_cases j' <;>
      simp [tallyShiftRow, tallyShiftRowDown] at hpos ⊢ <;> omega
  rw [hback, multinomialProb_def]
  have hfac := factorial_shift_ratio (q.toFun 0 j) (q.toFun 1 j) hpos
  fin_cases j
  · simp only [Fin.prod_univ_two, tallyShiftRowDown, ↓reduceIte, Fin.zero_eta, Fin.isValue,
      Fin.one_eq_zero_iff, sub_zero] at hfac ⊢
    have hc_eq :
        (k.factorial : ℝ) /
            (((q.toFun 0 0).factorial : ℝ) * ((q.toFun 0 1).factorial : ℝ) *
              (((q.toFun 1 0).factorial : ℝ) * ((q.toFun 1 1).factorial : ℝ))) *
            (q.toFun 0 0 : ℝ) =
        (k.factorial : ℝ) /
            ((((q.toFun 0 0 - 1).factorial : ℝ) * ((q.toFun 0 1).factorial : ℝ)) *
              (((q.toFun 1 0 + 1).factorial : ℝ) * ((q.toFun 1 1).factorial : ℝ))) *
            ((q.toFun 1 0 + 1 : ℕ) : ℝ) := by
      calc
        _ = (k.factorial : ℝ) / (((q.toFun 0 1).factorial : ℝ) * ((q.toFun 1 1).factorial : ℝ)) *
              ((q.toFun 0 0 : ℝ) /
                (((q.toFun 0 0).factorial : ℝ) * ((q.toFun 1 0).factorial : ℝ))) := by ring
        _ = (k.factorial : ℝ) / (((q.toFun 0 1).factorial : ℝ) * ((q.toFun 1 1).factorial : ℝ)) *
              (((q.toFun 1 0 + 1 : ℕ) : ℝ) /
                (((q.toFun 0 0 - 1).factorial : ℝ) * ((q.toFun 1 0 + 1).factorial : ℝ))) := by
              rw [hfac]
        _ = _ := by ring
    push_cast at hc_eq ⊢
    calc
      _ = ((k.factorial : ℝ) /
            (((q.toFun 0 0).factorial : ℝ) * ((q.toFun 0 1).factorial : ℝ) *
              (((q.toFun 1 0).factorial : ℝ) * ((q.toFun 1 1).factorial : ℝ))) *
            (q.toFun 0 0 : ℝ)) *
            (jointMatrix F 0 0 ^ (q.toFun 0 0 - 1) * jointMatrix F 0 1 ^ q.toFun 0 1 *
              (jointMatrix F 1 0 ^ (q.toFun 1 0 + 1) * jointMatrix F 1 1 ^ q.toFun 1 1) * h q) := by
            ring
      _ = _ := by rw [hc_eq]; ring
  · simp only [Fin.prod_univ_two, tallyShiftRowDown, ↓reduceIte, Fin.mk_one, Fin.isValue,
      Fin.zero_eq_one_iff, Fin.one_eq_zero_iff, sub_self] at hfac ⊢
    have hc_eq :
        (k.factorial : ℝ) /
            (((q.toFun 0 0).factorial : ℝ) * ((q.toFun 0 1).factorial : ℝ) *
              (((q.toFun 1 0).factorial : ℝ) * ((q.toFun 1 1).factorial : ℝ))) *
            (q.toFun 0 1 : ℝ) =
        (k.factorial : ℝ) /
            ((((q.toFun 0 0).factorial : ℝ) * ((q.toFun 0 1 - 1).factorial : ℝ)) *
              (((q.toFun 1 0).factorial : ℝ) * ((q.toFun 1 1 + 1).factorial : ℝ))) *
            ((q.toFun 1 1 + 1 : ℕ) : ℝ) := by
      calc
        _ = (k.factorial : ℝ) / (((q.toFun 0 0).factorial : ℝ) * ((q.toFun 1 0).factorial : ℝ)) *
              ((q.toFun 0 1 : ℝ) /
                (((q.toFun 0 1).factorial : ℝ) * ((q.toFun 1 1).factorial : ℝ))) := by ring
        _ = (k.factorial : ℝ) / (((q.toFun 0 0).factorial : ℝ) * ((q.toFun 1 0).factorial : ℝ)) *
              (((q.toFun 1 1 + 1 : ℕ) : ℝ) /
                (((q.toFun 0 1 - 1).factorial : ℝ) * ((q.toFun 1 1 + 1).factorial : ℝ))) := by
              rw [hfac]
        _ = _ := by ring
    push_cast at hc_eq ⊢
    calc
      _ = ((k.factorial : ℝ) /
            (((q.toFun 0 0).factorial : ℝ) * ((q.toFun 0 1).factorial : ℝ) *
              (((q.toFun 1 0).factorial : ℝ) * ((q.toFun 1 1).factorial : ℝ))) *
            (q.toFun 0 1 : ℝ)) *
            (jointMatrix F 0 0 ^ q.toFun 0 0 * jointMatrix F 0 1 ^ (q.toFun 0 1 - 1) *
              (jointMatrix F 1 0 ^ q.toFun 1 0 * jointMatrix F 1 1 ^ (q.toFun 1 1 + 1)) * h q) := by
            ring
      _ = _ := by rw [hc_eq]; ring

private lemma fderiv_tallyPoly_colShiftDir {k : ℕ} (h : TallyMatrix k 2 2 → ℝ)
    (F : PMF (Fin 2 × Fin 2)) :
    fderiv ℝ (tallyPoly h) (jointMatrix F) (colShiftDir (jointMatrix F)) =
      tallyExpectation F (fun q ↦
        (if h0 : 0 < q.toFun 1 0 then
          (h (tallyShiftRow q 0 h0) - h q) * (q.toFun 1 0 : ℝ) else 0) +
        (if h1 : 0 < q.toFun 1 1 then
          (h (tallyShiftRow q 1 h1) - h q) * (q.toFun 1 1 : ℝ) else 0)) := by
  let M := jointMatrix F
  have hderiv1 : HasDerivAt (fun t : ℝ ↦ tallyPoly h (M + t • colShiftDir M))
      (fderiv ℝ (tallyPoly h) M (colShiftDir M)) 0 := by
    simpa using hasDerivAt_shiftPath (tallyPoly h) (differentiable_tallyPoly h) M 0
  let c : TallyMatrix k 2 2 → ℝ := fun q ↦
    (k.factorial : ℝ) / (∏ i : Fin 2, ∏ j : Fin 2, ((q.toFun i j).factorial : ℝ))
  have hderiv2 : HasDerivAt (fun t : ℝ ↦ tallyPoly h (M + t • colShiftDir M))
      (∑ q : TallyMatrix k 2 2, c q *
        ((q.toFun 0 0 : ℝ) * M 0 0 ^ (q.toFun 0 0 - 1) * M 0 1 ^ q.toFun 0 1 *
            M 1 0 ^ (q.toFun 1 0 + 1) * M 1 1 ^ q.toFun 1 1 +
         (q.toFun 0 1 : ℝ) * M 0 0 ^ q.toFun 0 0 * M 0 1 ^ (q.toFun 0 1 - 1) *
            M 1 0 ^ q.toFun 1 0 * M 1 1 ^ (q.toFun 1 1 + 1) -
         ((q.toFun 1 0 : ℝ) + (q.toFun 1 1 : ℝ)) *
            (M 0 0 ^ q.toFun 0 0 * M 0 1 ^ q.toFun 0 1 *
              M 1 0 ^ q.toFun 1 0 * M 1 1 ^ q.toFun 1 1)) * h q) 0 := by
    have hfun : (fun t : ℝ ↦ tallyPoly h (M + t • colShiftDir M)) = fun t ↦
        ∑ q : TallyMatrix k 2 2,
          c q * (∏ i : Fin 2, ∏ j : Fin 2, ((M + t • colShiftDir M) i j) ^ (q.toFun i j)) *
            h q := rfl
    rw [hfun]
    refine HasDerivAt.fun_sum fun q _ ↦ ?_
    exact ((hasDerivAt_monomial_shiftPath q M).const_mul (c q)).mul_const (h q)
  have hEq : fderiv ℝ (tallyPoly h) M (colShiftDir M) =
      (∑ q : TallyMatrix k 2 2, c q * (q.toFun 0 0 : ℝ) *
          (M 0 0 ^ (q.toFun 0 0 - 1) * M 1 0 ^ (q.toFun 1 0 + 1) *
            (M 0 (1 - 0) ^ q.toFun 0 (1 - 0) * M 1 (1 - 0) ^ q.toFun 1 (1 - 0))) * h q) +
      (∑ q : TallyMatrix k 2 2, c q * (q.toFun 0 1 : ℝ) *
          (M 0 1 ^ (q.toFun 0 1 - 1) * M 1 1 ^ (q.toFun 1 1 + 1) *
            (M 0 (1 - 1) ^ q.toFun 0 (1 - 1) * M 1 (1 - 1) ^ q.toFun 1 (1 - 1))) * h q) -
      (∑ q : TallyMatrix k 2 2, multinomialProb F q * (h q * (q.toFun 1 0 : ℝ))) -
      (∑ q : TallyMatrix k 2 2, multinomialProb F q * (h q * (q.toFun 1 1 : ℝ))) := by
    rw [hderiv1.unique hderiv2]
    simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [multinomialProb_def]
    simp only [Fin.prod_univ_two, sub_zero, sub_self, M, c]
    ring
  rw [hEq, sum_tallyShiftRow_col h F 0, sum_tallyShiftRow_col h F 1, tallyExpectation_def]
  simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  by_cases h0 : 0 < q.toFun 1 0 <;> by_cases h1 : 0 < q.toFun 1 1
  · simp [h0, h1]; ring
  · have hz1 : q.toFun 1 1 = 0 := Nat.eq_zero_of_not_pos h1
    simp [h0, hz1]; ring
  · have hz0 : q.toFun 1 0 = 0 := Nat.eq_zero_of_not_pos h0
    simp [h1, hz0]; ring
  · have hz0 : q.toFun 1 0 = 0 := Nat.eq_zero_of_not_pos h0
    have hz1 : q.toFun 1 1 = 0 := Nat.eq_zero_of_not_pos h1
    simp [hz0, hz1]

/-- Binary-alphabet row data processing inequality for sample-order-invariant estimators:
`tallyExpectation · h`
satisfies the row DPI iff it is row-permutation invariant and the expected finite-difference
tally-shift expression is nonpositive for all $2 \times 2$ joint distributions `F`. -/
theorem cor_binary_dpi_row_estimator {k : ℕ} (h : TallyMatrix k 2 2 → ℝ) :
    (∀ (F : PMF (Fin 2 × Fin 2)) (S : Matrix (Fin 2) (Fin 2) ℝ) (hS : IsColStochasticRect S),
      tallyExpectation (rowGarble S hS F) h ≤ tallyExpectation F h) ↔
    (∀ (F : PMF (Fin 2 × Fin 2)) (σ : Equiv.Perm (Fin 2)),
      tallyExpectation (rowGarble (σ.permMatrix ℝ)
        (isColStochasticRect_iff_mem_colStochastic.mpr Matrix.permMatrix_mem_colStochastic) F) h =
        tallyExpectation F h) ∧
    (∀ F : PMF (Fin 2 × Fin 2),
      tallyExpectation F (fun q ↦
        (if h0 : 0 < q.toFun 1 0 then
          (h (tallyShiftRow q 0 h0) - h q) * (q.toFun 1 0 : ℝ) else 0) +
        (if h1 : 0 < q.toFun 1 1 then
          (h (tallyShiftRow q 1 h1) - h q) * (q.toFun 1 1 : ℝ) else 0)) ≤ 0) := by
  have hiff := binary_alphabet_row_dpi_iff_deriv (tallyPoly h) (differentiable_tallyPoly h)
  simpa only [tallyPoly_jointMatrix, fderiv_tallyPoly_colShiftDir] using hiff

/-- Binary-alphabet column data processing inequality for sample-order-invariant estimators:
`tallyExpectation · h`
satisfies the column DPI iff it is column-permutation invariant and the expected finite-difference
column-shift expression is nonpositive for all $2 \times 2$ joint distributions `F`. -/
theorem cor_binary_dpi_col_estimator {k : ℕ} (h : TallyMatrix k 2 2 → ℝ) :
    (∀ (F : PMF (Fin 2 × Fin 2)) (T : Matrix (Fin 2) (Fin 2) ℝ) (hT : IsRowStochasticRect T),
      tallyExpectation (colGarble F T hT) h ≤ tallyExpectation F h) ↔
    (∀ (F : PMF (Fin 2 × Fin 2)) (τ : Equiv.Perm (Fin 2)),
      tallyExpectation (colGarble F (τ.permMatrix ℝ)
        (isRowStochasticRect_iff_mem_rowStochastic.mpr Matrix.permMatrix_mem_rowStochastic)) h =
        tallyExpectation F h) ∧
    (∀ F : PMF (Fin 2 × Fin 2),
      tallyExpectation F (fun q ↦
        (if h0 : 0 < q.toFun 0 1 then
          (h (tallyShiftCol q 0 h0) - h q) * (q.toFun 0 1 : ℝ) else 0) +
        (if h1 : 0 < q.toFun 1 1 then
          (h (tallyShiftCol q 1 h1) - h q) * (q.toFun 1 1 : ℝ) else 0)) ≤ 0) := by
  let h' : TallyMatrix k 2 2 → ℝ := fun q ↦ h (transposeTally q)
  have hiff := cor_binary_dpi_row_estimator h'
  have htr_eq : ∀ F : PMF (Fin 2 × Fin 2),
      tallyExpectation F h' = tallyExpectation (transposePMF F) h := fun F ↦
    (tallyExpectation_transposePMF F h).symm
  simp_rw [htr_eq] at hiff
  have hLHS := colGarble_le_iff_rowGarble_transpose (fun F ↦ tallyExpectation F h)
  have hPerm := colGarble_perm_iff_rowGarble_transpose (fun F ↦ tallyExpectation F h)
  have hstep : ∀ F : PMF (Fin 2 × Fin 2),
      tallyExpectation (transposePMF F) (fun q ↦
        (if h0 : 0 < q.toFun 1 0 then
          (h' (tallyShiftRow q 0 h0) - h' q) * (q.toFun 1 0 : ℝ) else 0) +
        (if h1 : 0 < q.toFun 1 1 then
          (h' (tallyShiftRow q 1 h1) - h' q) * (q.toFun 1 1 : ℝ) else 0)) =
      tallyExpectation F (fun q ↦
        (if h0 : 0 < q.toFun 0 1 then
          (h (tallyShiftCol q 0 h0) - h q) * (q.toFun 0 1 : ℝ) else 0) +
        (if h1 : 0 < q.toFun 1 1 then
          (h (tallyShiftCol q 1 h1) - h q) * (q.toFun 1 1 : ℝ) else 0)) := by
    intro F
    rw [tallyExpectation_transposePMF]
    refine congrArg (tallyExpectation F) (funext fun q ↦ ?_)
    simp only [h', transposeTally_toFun, transposeTally_transposeTally]
    congr 1
  have hShift :
      (∀ F : PMF (Fin 2 × Fin 2),
        tallyExpectation F (fun q ↦
          (if h0 : 0 < q.toFun 0 1 then
            (h (tallyShiftCol q 0 h0) - h q) * (q.toFun 0 1 : ℝ) else 0) +
          (if h1 : 0 < q.toFun 1 1 then
            (h (tallyShiftCol q 1 h1) - h q) * (q.toFun 1 1 : ℝ) else 0)) ≤ 0) ↔
      (∀ F : PMF (Fin 2 × Fin 2),
        tallyExpectation F (fun q ↦
          (if h0 : 0 < q.toFun 1 0 then
            (h' (tallyShiftRow q 0 h0) - h' q) * (q.toFun 1 0 : ℝ) else 0) +
          (if h1 : 0 < q.toFun 1 1 then
            (h' (tallyShiftRow q 1 h1) - h' q) * (q.toFun 1 1 : ℝ) else 0)) ≤ 0) := by
    constructor
    · intro hc F
      have h1 := hc (transposePMF F)
      rwa [← hstep (transposePMF F), transposePMF_transposePMF] at h1
    · intro hr F
      rw [← hstep F]
      exact hr (transposePMF F)
  exact hLHS.trans (hiff.trans (and_congr hPerm.symm hShift.symm))

end EstimatorBinaryDPI

end

end Papers.arxiv_2608_16838
