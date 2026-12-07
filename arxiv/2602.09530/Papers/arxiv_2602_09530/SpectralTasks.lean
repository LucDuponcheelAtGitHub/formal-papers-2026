module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zihang Liu, Oleg Balabanov, Yaoqing Yang, Michael W. Mahoney, "Learning to Discover Iterative
Spectral Algorithms", arXiv:2602.09530 (v1), https://arxiv.org/abs/2602.09530. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.NumericalAnalysis.LinearAlgebra.ChebyshevSmoother
public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Polynomial
public import Papers.arxiv_2602_09530.Defs

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.LinearAlgebra.Lagrange
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Spectral Task Metrics, Diagonal Reductions, and Iterative Baselines

This module formalizes the downstream numerical linear algebra task metrics, spectral diagonal
reductions, metric scale-invariance (Sections 3.1 and 4.3), and classical iterative baselines for
`arXiv:2602.09530v2` (Sections 5.1 and 5.4, and Appendices A.2, C.2, and E).

## Main declarations

- **Task 1 (Eigenvalue separation)**:
  `Papers.arxiv_2602_09530.eigenTopMin`, `Papers.arxiv_2602_09530.eigenCourantDenom`,
  `Papers.arxiv_2602_09530.eigenSeparationMetric`,
  `Papers.arxiv_2602_09530.matrixEigenSeparationMetric`,
  `Papers.arxiv_2602_09530.eigenSeparationMetric_C_mul`,
  `Papers.arxiv_2602_09530.matrixEigenSeparationMetric_C_mul`,
  `Papers.arxiv_2602_09530.eigenSeparationMetric_eq_of_antitone`,
  `Papers.arxiv_2602_09530.eigenSeparationMetric_X_pow`,
  `Papers.arxiv_2602_09530.log_eigenSeparationMetric_X_pow`, and
  `Papers.arxiv_2602_09530.chebyshevEigenFilter`.
- **Task 2 (Preconditioned linear systems)**:
  `Papers.arxiv_2602_09530.linsolveNormalizedResidual`,
  `Papers.arxiv_2602_09530.linsolveNormalizedResidual_C_mul`,
  `Papers.arxiv_2602_09530.linsolveSpectralResidual`,
  `Papers.arxiv_2602_09530.linsolveNormalizedResidual_eq_spectral`,
  `Papers.arxiv_2602_09530.linsolveNormalizedResidual_mem_Icc`,
  `Papers.arxiv_2602_09530.richardsonBaselineResidual`,
  `Papers.arxiv_2602_09530.richardsonBaselineResidual_eq_linsolveNormalizedResidual_one`,
  `Papers.arxiv_2602_09530.chebyshevPrecondPoly`,
  `Papers.arxiv_2602_09530.norm_one_sub_X_mul_chebyshevPrecondPoly`,
  `Papers.arxiv_2602_09530.chebyshevPrecondPoly_minimax_optimal`,
  `Papers.arxiv_2602_09530.chebyshevPrecondPoly_minimax_unique`, and
  `Papers.arxiv_2602_09530.chebyshevPrecondPoly_residual_le`.
- **Task 3 (Matrix inverse square root and covariance whitening)**:
  `Papers.arxiv_2602_09530.invSqrtRelError`, `Papers.arxiv_2602_09530.whiteningResidual`,
  `Papers.arxiv_2602_09530.invSqrtRelError_eq_spectral`,
  `Papers.arxiv_2602_09530.whiteningResidual_eq_spectral`,
  `Papers.arxiv_2602_09530.whiteningResidual_le_invSqrtRelError`,
  `Papers.arxiv_2602_09530.invSqrtRelError_eq_zero_iff`,
  `Papers.arxiv_2602_09530.whiteningResidual_eq_zero_iff`, and
  `Papers.arxiv_2602_09530.posDef_gram_add_smul_one`.

## Source correspondence

- `eigenSeparationMetric_C_mul`, `matrixEigenSeparationMetric_C_mul`,
  `linsolveNormalizedResidual_C_mul`: `sections/problem_setup.tex` (Section 3.1) and
  `sections/methodology.tex` (`\label{sec:training}`, Section 4.3).
- `eigenSeparationMetric`, `eigenSeparationMetric_X_pow`, `log_eigenSeparationMetric_X_pow`:
  `sections/appendix.tex` (`\label{eq:obj_eigenproblem}`,
  Appendices A.2 and C.2).
- `chebyshevEigenFilter`: `sections/appendix.tex` (`\label{sec:realworld_appendix}`, Appendix E).
- `linsolveNormalizedResidual`, `linsolveSpectralResidual`, `richardsonBaselineResidual`:
  `sections/appendix.tex` (`\label{eq:obj_linsolve}`, Appendices A.2 and C.2).
- `chebyshevPrecondPoly`, `norm_one_sub_X_mul_chebyshevPrecondPoly`,
  `chebyshevPrecondPoly_minimax_optimal`, `chebyshevPrecondPoly_minimax_unique`,
  `chebyshevPrecondPoly_residual_le`: `sections/appendix.tex` (`\label{sec:realworld_appendix}`,
  Appendix E).
- `invSqrtRelError`, `whiteningResidual`, `posDef_gram_add_smul_one`:
  `sections/experiments.tex` (`\label{sec:experiments}`, Sections 5.1 and 5.4) and
  `sections/appendix.tex` (`\label{eq:obj_matrix_function}`,
  Appendix A.2).

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2602_09530

open Matrix Polynomial
open scoped Matrix.Norms.L2Operator MatrixOrder

public section

/-! ### 1. Eigenvalue Separation Metric and Power/Chebyshev Spectral Filters -/

private lemma topK_filter_nonempty {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) :
    (Finset.univ.filter (fun i : Fin m ↦ i.1 < k)).Nonempty :=
  ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩

private lemma card_filter_lt_fin {m k : ℕ} (hkm : k ≤ m) :
    (Finset.univ.filter (fun i : Fin m ↦ i.1 < k)).card = k := by
  have heq : (Finset.univ.filter (fun i : Fin m ↦ i.1 < k)) =
      Finset.univ.map (Fin.castLEEmb hkm) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
    exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, by rintro ⟨j, rfl⟩; exact j.2⟩
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma powersetCard_univ_nonempty {m l : ℕ} (hlm : l ≤ m) :
    (Finset.powersetCard l (Finset.univ : Finset (Fin m))).Nonempty :=
  ⟨Finset.univ.filter (fun i : Fin m ↦ i.1 < l),
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, card_filter_lt_fin hlm⟩⟩

private lemma mem_powersetCard_nonempty {m l : ℕ} (hl : 1 ≤ l) {I : Finset (Fin m)}
    (hI : I ∈ Finset.powersetCard l (Finset.univ : Finset (Fin m))) : I.Nonempty :=
  Finset.card_pos.mp (by have := (Finset.mem_powersetCard.mp hI).2; omega)

/-- Numerator $\min_{0 \le i < k} |P(\lambda_i)|$ of the eigenvalue separation metric on a
finite spectrum vector `lam : Fin m → ℝ` (`1 ≤ k ≤ m`). -/
noncomputable def eigenTopMin {m : ℕ} (lam : Fin m → ℝ) (k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m)
    (P : ℝ[X]) : ℝ :=
  (Finset.univ.filter (fun i : Fin m ↦ i.1 < k)).inf'
    (topK_filter_nonempty hk hkm) (fun i ↦ |P.eval (lam i)|)

/-- Definitional unfolding of `eigenTopMin` for any proof of nonemptiness of the top-`k` filter. -/
theorem eigenTopMin_def {m : ℕ} (lam : Fin m → ℝ) (k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m)
    (P : ℝ[X]) (h : (Finset.univ.filter (fun i : Fin m ↦ i.1 < k)).Nonempty) :
    eigenTopMin lam k hk hkm P =
      (Finset.univ.filter (fun i : Fin m ↦ i.1 < k)).inf' h (fun i ↦ |P.eval (lam i)|) := by
  rfl

/-- Courant-Fischer subset max-min denominator
$\max_{|I| = l} \min_{j \in I} |P(\lambda_j)|$ for Ritz subspace dimension `l` (`1 ≤ l ≤ m`). -/
noncomputable def eigenCourantDenom {m : ℕ} (lam : Fin m → ℝ) (l : ℕ) (hl : 1 ≤ l) (hlm : l ≤ m)
    (P : ℝ[X]) : ℝ :=
  (Finset.powersetCard l (Finset.univ : Finset (Fin m))).attach.sup'
    (Finset.attach_nonempty_iff.mpr (powersetCard_univ_nonempty hlm))
    (fun I ↦ I.1.inf' (mem_powersetCard_nonempty hl I.2) (fun j ↦ |P.eval (lam j)|))

/-- Definitional unfolding of `eigenCourantDenom`. -/
theorem eigenCourantDenom_def {m : ℕ} (lam : Fin m → ℝ) (l : ℕ) (hl : 1 ≤ l) (hlm : l ≤ m)
    (P : ℝ[X])
    (hS : (Finset.powersetCard l (Finset.univ : Finset (Fin m))).attach.Nonempty)
    (hI : ∀ I : {I // I ∈ Finset.powersetCard l (Finset.univ : Finset (Fin m))}, I.1.Nonempty) :
    eigenCourantDenom lam l hl hlm P =
      (Finset.powersetCard l (Finset.univ : Finset (Fin m))).attach.sup' hS
        (fun I ↦ I.1.inf' (hI I) (fun j ↦ |P.eval (lam j)|)) := by
  rfl

/-- Eigenvalue separation metric $r(\mathbf{X}) = \mathrm{eigenTopMin} / \mathrm{eigenCourantDenom}$
after applying a polynomial spectral transform `P`. -/
noncomputable def eigenSeparationMetric {m : ℕ} (lam : Fin m → ℝ) (k l : ℕ)
    (hk : 1 ≤ k) (hkm : k ≤ m) (hl : 1 ≤ l) (hlm : l ≤ m) (P : ℝ[X]) : ℝ :=
  eigenTopMin lam k hk hkm P / eigenCourantDenom lam l hl hlm P

/-- Definitional unfolding of `eigenSeparationMetric`. -/
theorem eigenSeparationMetric_def {m : ℕ} (lam : Fin m → ℝ) (k l : ℕ)
    (hk : 1 ≤ k) (hkm : k ≤ m) (hl : 1 ≤ l) (hlm : l ≤ m) (P : ℝ[X]) :
    eigenSeparationMetric lam k l hk hkm hl hlm P =
      eigenTopMin lam k hk hkm P / eigenCourantDenom lam l hl hlm P := by
  rfl

/-- Matrix-level eigenvalue separation metric for a real symmetric matrix `X` evaluated on its
decreasing eigenvalue list `hX.eigenvalues₀`. -/
noncomputable def matrixEigenSeparationMetric {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℝ} (hX : X.IsHermitian) (k l : ℕ)
    (hk : 1 ≤ k) (hkm : k ≤ Fintype.card n) (hl : 1 ≤ l) (hlm : l ≤ Fintype.card n)
    (P : ℝ[X]) : ℝ :=
  eigenSeparationMetric hX.eigenvalues₀ k l hk hkm hl hlm P

/-- Definitional unfolding of `matrixEigenSeparationMetric`. -/
theorem matrixEigenSeparationMetric_def {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℝ} (hX : X.IsHermitian) (k l : ℕ)
    (hk : 1 ≤ k) (hkm : k ≤ Fintype.card n) (hl : 1 ≤ l) (hlm : l ≤ Fintype.card n)
    (P : ℝ[X]) :
    matrixEigenSeparationMetric hX k l hk hkm hl hlm P =
      eigenSeparationMetric hX.eigenvalues₀ k l hk hkm hl hlm P := by
  rfl

/-- `eigenTopMin` is always nonnegative. -/
theorem eigenTopMin_nonneg {m : ℕ} (lam : Fin m → ℝ) (k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m)
    (P : ℝ[X]) : 0 ≤ eigenTopMin lam k hk hkm P := by
  rw [eigenTopMin_def lam k hk hkm P (topK_filter_nonempty hk hkm)]
  exact Finset.le_inf' _ _ fun _ _ ↦ abs_nonneg _

/-- `eigenCourantDenom` is always nonnegative. -/
theorem eigenCourantDenom_nonneg {m : ℕ} (lam : Fin m → ℝ) (l : ℕ) (hl : 1 ≤ l) (hlm : l ≤ m)
    (P : ℝ[X]) : 0 ≤ eigenCourantDenom lam l hl hlm P := by
  have hS := Finset.attach_nonempty_iff.mpr (powersetCard_univ_nonempty hlm)
  rw [eigenCourantDenom_def lam l hl hlm P hS (fun I ↦ mem_powersetCard_nonempty hl I.2)]
  obtain ⟨I₀, hI₀⟩ := hS
  exact (Finset.le_inf' _ _ fun _ _ ↦ abs_nonneg _).trans
    (Finset.le_sup' (fun I : {I // I ∈ Finset.powersetCard l (Finset.univ : Finset (Fin m))} ↦
      I.1.inf' (mem_powersetCard_nonempty hl I.2) (fun j ↦ |P.eval (lam j)|)) hI₀)

/-- `eigenSeparationMetric` is always nonnegative. -/
theorem eigenSeparationMetric_nonneg {m : ℕ} (lam : Fin m → ℝ) (k l : ℕ)
    (hk : 1 ≤ k) (hkm : k ≤ m) (hl : 1 ≤ l) (hlm : l ≤ m) (P : ℝ[X]) :
    0 ≤ eigenSeparationMetric lam k l hk hkm hl hlm P := by
  rw [eigenSeparationMetric_def]
  exact div_nonneg (eigenTopMin_nonneg lam k hk hkm P) (eigenCourantDenom_nonneg lam l hl hlm P)

private lemma inf'_const_mul_of_nonneg {α : Type*} {s : Finset α} (hs : s.Nonempty) {c : ℝ}
    (hc : 0 ≤ c) (f : α → ℝ) :
    s.inf' hs (fun a ↦ c * f a) = c * s.inf' hs f := by
  obtain ⟨a₀, ha₀, hmin⟩ := Finset.exists_mem_eq_inf' hs f
  refine le_antisymm ?_ (Finset.le_inf' _ _ fun a ha ↦ ?_)
  · rw [hmin]
    exact Finset.inf'_le (fun a ↦ c * f a) ha₀
  · exact mul_le_mul_of_nonneg_left (Finset.inf'_le f ha) hc

private lemma sup'_const_mul_of_nonneg {α : Type*} {s : Finset α} (hs : s.Nonempty) {c : ℝ}
    (hc : 0 ≤ c) (f : α → ℝ) :
    s.sup' hs (fun a ↦ c * f a) = c * s.sup' hs f := by
  obtain ⟨a₀, ha₀, hmax⟩ := Finset.exists_mem_eq_sup' hs f
  refine le_antisymm (Finset.sup'_le _ _ fun a ha ↦ ?_) ?_
  · exact mul_le_mul_of_nonneg_left (Finset.le_sup' f ha) hc
  · rw [hmax]
    exact Finset.le_sup' (fun a ↦ c * f a) ha₀

/-- Scale-invariance of `eigenSeparationMetric`: multiplying a spectral filter polynomial `P` by
any nonzero scalar `s ≠ 0` leaves `eigenSeparationMetric` unchanged. -/
theorem eigenSeparationMetric_C_mul {m : ℕ} (lam : Fin m → ℝ) (k l : ℕ)
    (hk : 1 ≤ k) (hkm : k ≤ m) (hl : 1 ≤ l) (hlm : l ≤ m) (P : ℝ[X])
    {s : ℝ} (hs : s ≠ 0) :
    eigenSeparationMetric lam k l hk hkm hl hlm (Polynomial.C s * P) =
      eigenSeparationMetric lam k l hk hkm hl hlm P := by
  have htop : eigenTopMin lam k hk hkm (Polynomial.C s * P) =
      |s| * eigenTopMin lam k hk hkm P := by
    rw [eigenTopMin_def lam k hk hkm _ (topK_filter_nonempty hk hkm),
      eigenTopMin_def lam k hk hkm _ (topK_filter_nonempty hk hkm)]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, abs_mul]
    exact inf'_const_mul_of_nonneg _ (abs_nonneg s) _
  have hbot : eigenCourantDenom lam l hl hlm (Polynomial.C s * P) =
      |s| * eigenCourantDenom lam l hl hlm P := by
    have hS := Finset.attach_nonempty_iff.mpr (powersetCard_univ_nonempty hlm)
    rw [eigenCourantDenom_def lam l hl hlm _ hS (fun I ↦ mem_powersetCard_nonempty hl I.2),
      eigenCourantDenom_def lam l hl hlm _ hS (fun I ↦ mem_powersetCard_nonempty hl I.2)]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, abs_mul]
    have hinner : ∀ I : {I // I ∈ Finset.powersetCard l (Finset.univ : Finset (Fin m))},
        I.1.inf' (mem_powersetCard_nonempty hl I.2) (fun j ↦ |s| * |P.eval (lam j)|) =
          |s| * I.1.inf' (mem_powersetCard_nonempty hl I.2) (fun j ↦ |P.eval (lam j)|) := fun I ↦
      inf'_const_mul_of_nonneg _ (abs_nonneg s) _
    simp only [hinner]
    exact sup'_const_mul_of_nonneg _ (abs_nonneg s) _
  rw [eigenSeparationMetric_def, eigenSeparationMetric_def, htop, hbot,
    mul_div_mul_left _ _ (abs_ne_zero.mpr hs)]

/-- Scale-invariance of `matrixEigenSeparationMetric` under multiplication of `P` by any nonzero
scalar `s ≠ 0`. -/
theorem matrixEigenSeparationMetric_C_mul {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℝ} (hX : X.IsHermitian) (k l : ℕ)
    (hk : 1 ≤ k) (hkm : k ≤ Fintype.card n) (hl : 1 ≤ l) (hlm : l ≤ Fintype.card n)
    (P : ℝ[X]) {s : ℝ} (hs : s ≠ 0) :
    matrixEigenSeparationMetric hX k l hk hkm hl hlm (Polynomial.C s * P) =
      matrixEigenSeparationMetric hX k l hk hkm hl hlm P :=
  eigenSeparationMetric_C_mul hX.eigenvalues₀ k l hk hkm hl hlm P hs

/-- When `|P(lam i)|` is antitone in `i`, `eigenTopMin` equals the `k`-th transformed magnitude
`|P(lam (k - 1))|`. -/
theorem eigenTopMin_eq_of_antitone {m : ℕ} {lam : Fin m → ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hkm : k ≤ m) {P : ℝ[X]} (hsort : Antitone (fun i : Fin m ↦ |P.eval (lam i)|)) :
    eigenTopMin lam k hk hkm P = |P.eval (lam ⟨k - 1, by omega⟩)| := by
  rw [eigenTopMin_def lam k hk hkm P (topK_filter_nonempty hk hkm)]
  let i₀ : Fin m := ⟨k - 1, by omega⟩
  have hi₀ : i₀ ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < k) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [i₀]; omega⟩
  refine le_antisymm (Finset.inf'_le _ hi₀) (Finset.le_inf' _ _ fun i hi ↦ ?_)
  have hik : i.1 < k := (Finset.mem_filter.mp hi).2
  exact hsort (Fin.le_def.mpr (by dsimp [i₀]; omega))

/-- Discrete Courant-Fischer identity: when `|P(lam i)|` is antitone in `i`, the subset max-min
`eigenCourantDenom` over all `l`-element subsets equals `|P(lam (l - 1))|`. -/
theorem eigenCourantDenom_eq_of_antitone {m : ℕ} {lam : Fin m → ℝ} {l : ℕ} (hl : 1 ≤ l)
    (hlm : l ≤ m) {P : ℝ[X]} (hsort : Antitone (fun i : Fin m ↦ |P.eval (lam i)|)) :
    eigenCourantDenom lam l hl hlm P = |P.eval (lam ⟨l - 1, by omega⟩)| := by
  have hS := Finset.attach_nonempty_iff.mpr (powersetCard_univ_nonempty hlm)
  rw [eigenCourantDenom_def lam l hl hlm P hS (fun I ↦ mem_powersetCard_nonempty hl I.2)]
  let j₀ : Fin m := ⟨l - 1, by omega⟩
  refine le_antisymm (Finset.sup'_le _ _ fun I _ ↦ ?_) ?_
  · have hcard : I.1.card = l := (Finset.mem_powersetCard.mp I.2).2
    have hex : ∃ j ∈ I.1, l - 1 ≤ j.1 := by
      by_contra! hlt
      have hsub : I.1 ⊆ Finset.univ.filter (fun j : Fin m ↦ j.1 < l - 1) := fun j hj ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt j hj⟩
      have hle := Finset.card_le_card hsub
      rw [hcard, card_filter_lt_fin (by omega)] at hle
      omega
    obtain ⟨j, hjI, hjl⟩ := hex
    exact (Finset.inf'_le _ hjI).trans (hsort (Fin.le_def.mpr hjl))
  · let I₀ : Finset (Fin m) := Finset.univ.filter (fun i : Fin m ↦ i.1 < l)
    have hI₀_mem : I₀ ∈ Finset.powersetCard l (Finset.univ : Finset (Fin m)) :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, card_filter_lt_fin hlm⟩
    have hI₀_inf :
        I₀.inf' (mem_powersetCard_nonempty hl hI₀_mem) (fun j ↦ |P.eval (lam j)|) =
          |P.eval (lam j₀)| := by
      rw [← eigenTopMin_def lam l hl hlm P (mem_powersetCard_nonempty hl hI₀_mem),
        eigenTopMin_eq_of_antitone hl hlm hsort]
    rw [← hI₀_inf]
    exact Finset.le_sup'
      (fun I : {I // I ∈ Finset.powersetCard l (Finset.univ : Finset (Fin m))} ↦
        I.1.inf' (mem_powersetCard_nonempty hl I.2) (fun j ↦ |P.eval (lam j)|))
      (Finset.mem_attach _ ⟨I₀, hI₀_mem⟩)

/-- When `|P(lam i)|` is sorted in decreasing order, `eigenSeparationMetric` reduces to the exact
spectral ratio `|P(lam (k - 1))| / |P(lam (l - 1))|`. -/
theorem eigenSeparationMetric_eq_of_antitone {m : ℕ} {lam : Fin m → ℝ} {k l : ℕ}
    (hk : 1 ≤ k) (hkm : k ≤ m) (hl : 1 ≤ l) (hlm : l ≤ m) {P : ℝ[X]}
    (hsort : Antitone (fun i : Fin m ↦ |P.eval (lam i)|)) :
    eigenSeparationMetric lam k l hk hkm hl hlm P =
      |P.eval (lam ⟨k - 1, by omega⟩)| / |P.eval (lam ⟨l - 1, by omega⟩)| := by
  rw [eigenSeparationMetric_def, eigenTopMin_eq_of_antitone hk hkm hsort,
    eigenCourantDenom_eq_of_antitone hl hlm hsort]

/-- When `k ≤ l`, `|P(lam i)|` is antitone, and `P(lam (l - 1)) ≠ 0`, the eigenvalue separation
metric is at least `1`. -/
theorem one_le_eigenSeparationMetric_of_antitone {m : ℕ} {lam : Fin m → ℝ} {k l : ℕ}
    (hk : 1 ≤ k) (hkm : k ≤ m) (hl : 1 ≤ l) (hlm : l ≤ m) (hkl : k ≤ l) {P : ℝ[X]}
    (hsort : Antitone (fun i : Fin m ↦ |P.eval (lam i)|))
    (hne : P.eval (lam ⟨l - 1, by omega⟩) ≠ 0) :
    1 ≤ eigenSeparationMetric lam k l hk hkm hl hlm P := by
  rw [eigenSeparationMetric_eq_of_antitone hk hkm hl hlm hsort,
    one_le_div (abs_pos.mpr hne)]
  exact hsort (Fin.le_def.mpr (by dsimp; omega))

private lemma inf'_pow_of_nonneg {α : Type*} {s : Finset α} (hs : s.Nonempty) {f : α → ℝ}
    (hf : ∀ a ∈ s, 0 ≤ f a) (d : ℕ) :
    s.inf' hs (fun a ↦ f a ^ d) = s.inf' hs f ^ d := by
  obtain ⟨a₀, ha₀, hmin⟩ := Finset.exists_mem_eq_inf' hs f
  refine le_antisymm ?_ (Finset.le_inf' _ _ fun a ha ↦ ?_)
  · rw [hmin]
    exact Finset.inf'_le (fun a ↦ f a ^ d) ha₀
  · rw [hmin]
    exact pow_le_pow_left₀ (hf a₀ ha₀) (hmin ▸ Finset.inf'_le f ha) d

private lemma sup'_pow_of_nonneg {α : Type*} {s : Finset α} (hs : s.Nonempty) {f : α → ℝ}
    (hf : ∀ a ∈ s, 0 ≤ f a) (d : ℕ) :
    s.sup' hs (fun a ↦ f a ^ d) = s.sup' hs f ^ d := by
  obtain ⟨a₀, ha₀, hmax⟩ := Finset.exists_mem_eq_sup' hs f
  refine le_antisymm (Finset.sup'_le _ _ fun a ha ↦ ?_) ?_
  · rw [hmax]
    exact pow_le_pow_left₀ (hf a ha) (hmax ▸ Finset.le_sup' f ha) d
  · rw [hmax]
    exact Finset.le_sup' (fun a ↦ f a ^ d) ha₀

/-- Strict positivity of `eigenTopMin`, `eigenCourantDenom`, and `eigenSeparationMetric` whenever
`P` has no roots on the spectrum `lam`. -/
theorem eigenSeparationMetric_pos_of_ne_zero {m : ℕ} {lam : Fin m → ℝ} (k l : ℕ)
    (hk : 1 ≤ k) (hkm : k ≤ m) (hl : 1 ≤ l) (hlm : l ≤ m) {P : ℝ[X]}
    (hne : ∀ i : Fin m, P.eval (lam i) ≠ 0) :
    0 < eigenTopMin lam k hk hkm P ∧
      0 < eigenCourantDenom lam l hl hlm P ∧
      0 < eigenSeparationMetric lam k l hk hkm hl hlm P := by
  have htop : 0 < eigenTopMin lam k hk hkm P := by
    rw [eigenTopMin_def lam k hk hkm P (topK_filter_nonempty hk hkm), Finset.lt_inf'_iff]
    exact fun i _ ↦ abs_pos.mpr (hne i)
  have hbot : 0 < eigenCourantDenom lam l hl hlm P := by
    have hS := Finset.attach_nonempty_iff.mpr (powersetCard_univ_nonempty hlm)
    rw [eigenCourantDenom_def lam l hl hlm P hS (fun I ↦ mem_powersetCard_nonempty hl I.2),
      Finset.lt_sup'_iff]
    obtain ⟨I₀, hI₀⟩ := hS
    refine ⟨I₀, hI₀, (Finset.lt_inf'_iff _).mpr fun j _ ↦ abs_pos.mpr (hne j)⟩
  exact ⟨htop, hbot, by rw [eigenSeparationMetric_def]; exact div_pos htop hbot⟩

/-- Power-method baseline identity: for $P(X) = X^d$ on a nonzero spectrum `lam`,
the eigenvalue separation metric equals the $d$-th power of the single-step subspace separation
metric (`P(X) = X`). -/
theorem eigenSeparationMetric_X_pow {m : ℕ} {lam : Fin m → ℝ} (k l : ℕ)
    (hk : 1 ≤ k) (hkm : k ≤ m) (hl : 1 ≤ l) (hlm : l ≤ m)
    (hlam : ∀ i : Fin m, lam i ≠ 0) (d : ℕ) :
    eigenSeparationMetric lam k l hk hkm hl hlm (Polynomial.X ^ d) =
      eigenSeparationMetric lam k l hk hkm hl hlm Polynomial.X ^ d := by
  have hbot_pos : 0 < eigenCourantDenom lam l hl hlm Polynomial.X :=
    (eigenSeparationMetric_pos_of_ne_zero k l hk hkm hl hlm
      (P := Polynomial.X) (fun i ↦ by simpa using hlam i)).2.1
  have htop : eigenTopMin lam k hk hkm (Polynomial.X ^ d) =
      eigenTopMin lam k hk hkm Polynomial.X ^ d := by
    rw [eigenTopMin_def lam k hk hkm _ (topK_filter_nonempty hk hkm),
      eigenTopMin_def lam k hk hkm _ (topK_filter_nonempty hk hkm)]
    simp only [Polynomial.eval_pow, Polynomial.eval_X, abs_pow]
    exact inf'_pow_of_nonneg _ (fun _ _ ↦ abs_nonneg _) d
  have hbot : eigenCourantDenom lam l hl hlm (Polynomial.X ^ d) =
      eigenCourantDenom lam l hl hlm Polynomial.X ^ d := by
    have hS := Finset.attach_nonempty_iff.mpr (powersetCard_univ_nonempty hlm)
    rw [eigenCourantDenom_def lam l hl hlm _ hS (fun I ↦ mem_powersetCard_nonempty hl I.2),
      eigenCourantDenom_def lam l hl hlm _ hS (fun I ↦ mem_powersetCard_nonempty hl I.2)]
    simp only [Polynomial.eval_pow, Polynomial.eval_X, abs_pow]
    have hinner : ∀ I : {I // I ∈ Finset.powersetCard l (Finset.univ : Finset (Fin m))},
        I.1.inf' (mem_powersetCard_nonempty hl I.2) (fun j ↦ |lam j| ^ d) =
          I.1.inf' (mem_powersetCard_nonempty hl I.2) (fun j ↦ |lam j|) ^ d := fun I ↦
      inf'_pow_of_nonneg _ (fun _ _ ↦ abs_nonneg _) d
    simp only [hinner]
    exact sup'_pow_of_nonneg _ (fun I _ ↦ Finset.le_inf' _ _ fun _ _ ↦ abs_nonneg _) d
  rw [eigenSeparationMetric_def, eigenSeparationMetric_def, htop, hbot]
  field_simp [hbot_pos.ne']
  rw [← mul_pow, mul_div_cancel₀ _ hbot_pos.ne']

/-- Logarithmic power-method baseline identity: on any nonzero spectrum `lam`,
$\log r(\mathbf{X}; X^d) = d \log r_{\mathrm{subspace}}(\mathbf{X})$. -/
theorem log_eigenSeparationMetric_X_pow {m : ℕ} {lam : Fin m → ℝ} (k l : ℕ)
    (hk : 1 ≤ k) (hkm : k ≤ m) (hl : 1 ≤ l) (hlm : l ≤ m)
    (hlam : ∀ i : Fin m, lam i ≠ 0) (d : ℕ) :
    Real.log (eigenSeparationMetric lam k l hk hkm hl hlm (Polynomial.X ^ d)) =
      (d : ℝ) * Real.log (eigenSeparationMetric lam k l hk hkm hl hlm Polynomial.X) := by
  have hr_pos : 0 < eigenSeparationMetric lam k l hk hkm hl hlm Polynomial.X :=
    (eigenSeparationMetric_pos_of_ne_zero k l hk hkm hl hlm
      (P := Polynomial.X) (fun i ↦ by simpa using hlam i)).2.2
  rw [eigenSeparationMetric_X_pow k l hk hkm hl hlm hlam d,
    ← Real.rpow_natCast, Real.log_rpow hr_pos]

/-- For a positive spectrum `lam` ordered in decreasing magnitude (`Antitone lam`), the power
baseline satisfies `eigenSeparationMetric ... (X ^ d) = (lam (k - 1) / lam (l - 1)) ^ d` and
`Real.log (eigenSeparationMetric ... (X ^ d)) = d * Real.log (lam (k - 1) / lam (l - 1))`. -/
theorem log_eigenSeparationMetric_X_pow_of_pos_antitone {m : ℕ} {lam : Fin m → ℝ}
    {k l : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) (hl : 1 ≤ l) (hlm : l ≤ m)
    (hpos : ∀ i : Fin m, 0 < lam i) (hsort : Antitone lam) (d : ℕ) :
    eigenSeparationMetric lam k l hk hkm hl hlm (Polynomial.X ^ d) =
        (lam ⟨k - 1, by omega⟩ / lam ⟨l - 1, by omega⟩) ^ d ∧
      Real.log (eigenSeparationMetric lam k l hk hkm hl hlm (Polynomial.X ^ d)) =
        (d : ℝ) * Real.log (lam ⟨k - 1, by omega⟩ / lam ⟨l - 1, by omega⟩) := by
  have hlam : ∀ i : Fin m, lam i ≠ 0 := fun i ↦ (hpos i).ne'
  have hsort_abs : Antitone (fun i : Fin m ↦ |(Polynomial.X : ℝ[X]).eval (lam i)|) := by
    intro i j hij
    simp only [Polynomial.eval_X, abs_of_pos (hpos i), abs_of_pos (hpos j)]
    exact hsort hij
  have hbase : eigenSeparationMetric lam k l hk hkm hl hlm Polynomial.X =
      lam ⟨k - 1, by omega⟩ / lam ⟨l - 1, by omega⟩ := by
    rw [eigenSeparationMetric_eq_of_antitone hk hkm hl hlm hsort_abs]
    simp only [Polynomial.eval_X, abs_of_pos (hpos _)]
  exact ⟨by rw [eigenSeparationMetric_X_pow k l hk hkm hl hlm hlam d, hbase],
    by rw [log_eigenSeparationMetric_X_pow k l hk hkm hl hlm hlam d, hbase]⟩

/-- Chebyshev eigenproblem filter $P_d(\lambda) = T_d((2\lambda - (a + b)) / (b - a))$ mapping a
non-target spectral interval $[a, b]$ to $[-1, 1]$. -/
noncomputable def chebyshevEigenFilter (d : ℕ) (a b : ℝ) : ℝ[X] :=
  (Polynomial.Chebyshev.T ℝ d).comp
    (Polynomial.C (2 / (b - a)) * Polynomial.X - Polynomial.C ((a + b) / (b - a)))

/-- Definitional unfolding of `chebyshevEigenFilter`. -/
theorem chebyshevEigenFilter_def (d : ℕ) (a b : ℝ) :
    chebyshevEigenFilter d a b =
      (Polynomial.Chebyshev.T ℝ d).comp
        (Polynomial.C (2 / (b - a)) * Polynomial.X - Polynomial.C ((a + b) / (b - a))) := by
  rfl

/-- `chebyshevEigenFilter d a b` damps all non-target eigenvalues in $[a, b]$ to magnitude
at most `1` and strictly amplifies every target eigenvalue outside $[a, b]$ when $d \ge 1$. -/
theorem chebyshevEigenFilter_damping_and_amplification {d : ℕ} (hd : 1 ≤ d) {a b : ℝ}
    (hab : a < b) :
    (∀ μ ∈ Set.Icc a b, |(chebyshevEigenFilter d a b).eval μ| ≤ 1) ∧
      (∀ μ : ℝ, μ ∉ Set.Icc a b → 1 < |(chebyshevEigenFilter d a b).eval μ|) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have heval : ∀ μ : ℝ, (chebyshevEigenFilter d a b).eval μ =
      (Polynomial.Chebyshev.T ℝ d).eval ((2 * μ - (a + b)) / (b - a)) := fun μ ↦ by
    rw [chebyshevEigenFilter_def, Polynomial.eval_comp, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_C]
    congr 1
    field_simp [hba.ne']
  refine ⟨fun μ hμ ↦ ?_, fun μ hμ ↦ ?_⟩
  · rw [heval μ]
    refine Polynomial.Chebyshev.abs_eval_T_real_le_one d ?_
    rw [abs_div, abs_of_pos hba, div_le_one hba, abs_le]
    exact ⟨by linarith [hμ.1], by linarith [hμ.2]⟩
  · rw [heval μ]
    have hdz : (d : ℤ) ≠ 0 := by omega
    refine Polynomial.Chebyshev.one_lt_abs_eval_T_real hdz ?_
    rw [abs_div, abs_of_pos hba, one_lt_div hba, lt_abs]
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hμ
    rcases hμ with hlt | hgt
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)

/-! ### 2. Preconditioned Linear Systems, Spectral Reduction, and Richardson/Chebyshev Bounds -/

private lemma conjStarAlgAut_aeval {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℝ} (hX : X.IsHermitian) (q : ℝ[X]) :
    aeval X q =
      Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) hX.eigenvectorUnitary
        (diagonal (fun i ↦ q.eval (hX.eigenvalues i))) := by
  let φ := Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) hX.eigenvectorUnitary
  let ψ : Matrix n n ℝ →ₐ[ℝ] Matrix n n ℝ := φ.toAlgEquiv.toAlgHom
  have hspec : X = ψ (diagonal hX.eigenvalues) := hX.spectral_theorem
  have hdiag : aeval (diagonal hX.eigenvalues) q =
      diagonal (fun i ↦ q.eval (hX.eigenvalues i)) := by
    have hconj := Matrix.aeval_conj_diagonal (I := n) (R := ℝ) (V := 1)
      (A := diagonal hX.eigenvalues) isUnit_one hX.eigenvalues (by simp) q
    simpa using hconj
  calc aeval X q
      = aeval (ψ (diagonal hX.eigenvalues)) q := by rw [← hspec]
    _ = ψ (aeval (diagonal hX.eigenvalues) q) :=
        Polynomial.aeval_algHom_apply ψ (diagonal hX.eigenvalues) q
    _ = φ (diagonal (fun i ↦ q.eval (hX.eigenvalues i))) := by rw [hdiag]; rfl

private lemma norm_conjStarAlgAut_diagonal {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (U : unitary (Matrix n n ℝ)) (f : n → ℝ) :
    ‖Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) U (diagonal f)‖ =
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |f i|) := by
  rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
    CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
  obtain ⟨i₀⟩ := ‹Nonempty n›
  have hsup_nonneg : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |f i|) :=
    (abs_nonneg (f i₀)).trans (Finset.le_sup' (fun i ↦ |f i|) (Finset.mem_univ i₀))
  refine le_antisymm ((pi_norm_le_iff_of_nonneg hsup_nonneg).mpr fun i ↦ ?_)
    (Finset.sup'_le _ _ fun i _ ↦ ?_)
  · rw [Real.norm_eq_abs]
    exact Finset.le_sup' (fun j ↦ |f j|) (Finset.mem_univ i)
  · have hle := norm_le_pi_norm f i
    rwa [Real.norm_eq_abs] at hle

/-- Euclidean operator norm of a polynomial `q(X)` of a real symmetric matrix `X` on a nonempty
finite index type: `‖aeval X q‖ = max_i |q(λ_i(X))|`. -/
theorem l2_opNorm_aeval_isHermitian {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {X : Matrix n n ℝ} (hX : X.IsHermitian) (q : ℝ[X]) :
    ‖aeval X q‖ =
      Finset.univ.sup' Finset.univ_nonempty (fun i : n ↦ |q.eval (hX.eigenvalues i)|) := by
  rw [conjStarAlgAut_aeval hX q, norm_conjStarAlgAut_diagonal]

/-- Normalized operator-norm residual
$r(\mathbf{X}) = \|\mathbf{I} - \|P(\mathbf{X})\mathbf{X}\|_2^{-1} P(\mathbf{X})\mathbf{X}\|_2$
for preconditioned linear systems. -/
noncomputable def linsolveNormalizedResidual {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℝ) (P : ℝ[X]) : ℝ :=
  ‖(1 : Matrix n n ℝ) - (‖aeval X P * X‖)⁻¹ • (aeval X P * X)‖

/-- Definitional unfolding of `linsolveNormalizedResidual`. -/
theorem linsolveNormalizedResidual_def {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℝ) (P : ℝ[X]) :
    linsolveNormalizedResidual X P =
      ‖(1 : Matrix n n ℝ) - (‖aeval X P * X‖)⁻¹ • (aeval X P * X)‖ := by
  rfl

/-- Positive scalar-multiplication invariance of `linsolveNormalizedResidual`: scaling a
preconditioner polynomial `P` by `s > 0` leaves the normalized operator-norm residual unchanged. -/
theorem linsolveNormalizedResidual_C_mul {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℝ) (P : ℝ[X]) {s : ℝ} (hs : 0 < s) :
    linsolveNormalizedResidual X (Polynomial.C s * P) = linsolveNormalizedResidual X P := by
  have hsmul : aeval X (Polynomial.C s * P) * X = s • (aeval X P * X) := by
    rw [← Polynomial.smul_eq_C_mul, map_smul, Matrix.smul_mul]
  rw [linsolveNormalizedResidual_def, linsolveNormalizedResidual_def, hsmul, norm_smul,
    Real.norm_of_nonneg hs.le, mul_inv, smul_smul, mul_right_comm, inv_mul_cancel₀ hs.ne',
    one_mul]

/-- Eigenvalue-level formula for the normalized preconditioned linear system residual on a
real symmetric matrix `X`. -/
noncomputable def linsolveSpectralResidual {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {X : Matrix n n ℝ} (hX : X.IsHermitian) (P : ℝ[X]) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j : n ↦
    |1 - P.eval (hX.eigenvalues j) * hX.eigenvalues j /
      Finset.univ.sup' Finset.univ_nonempty (fun i : n ↦
        |P.eval (hX.eigenvalues i) * hX.eigenvalues i|)|)

/-- Definitional unfolding of `linsolveSpectralResidual`. -/
theorem linsolveSpectralResidual_def {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {X : Matrix n n ℝ} (hX : X.IsHermitian) (P : ℝ[X]) :
    linsolveSpectralResidual hX P =
      Finset.univ.sup' Finset.univ_nonempty (fun j : n ↦
        |1 - P.eval (hX.eigenvalues j) * hX.eigenvalues j /
          Finset.univ.sup' Finset.univ_nonempty (fun i : n ↦
            |P.eval (hX.eigenvalues i) * hX.eigenvalues i|)|) := by
  rfl

/-- Exact spectral reduction of the linear-system objective: for any real symmetric matrix `X`
with `aeval X P * X ≠ 0`, `linsolveNormalizedResidual X P = linsolveSpectralResidual hX P`. -/
theorem linsolveNormalizedResidual_eq_spectral {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {X : Matrix n n ℝ} (hX : X.IsHermitian) {P : ℝ[X]} (hPX : aeval X P * X ≠ 0) :
    linsolveNormalizedResidual X P = linsolveSpectralResidual hX P := by
  let φ := Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) hX.eigenvectorUnitary
  have hmul : aeval X P * X = aeval X (P * Polynomial.X) := by simp [map_mul]
  have hnorm_pos : 0 < ‖aeval X P * X‖ := norm_pos_iff.mpr hPX
  have hnorm_eq : ‖aeval X P * X‖ = Finset.univ.sup' Finset.univ_nonempty
      (fun i : n ↦ |P.eval (hX.eigenvalues i) * hX.eigenvalues i|) := by
    rw [hmul, l2_opNorm_aeval_isHermitian hX (P * Polynomial.X)]
    simp only [Polynomial.eval_mul, Polynomial.eval_X]
  set s := ‖aeval X P * X‖
  have hmat : (1 : Matrix n n ℝ) - s⁻¹ • (aeval X P * X) =
      φ (diagonal (fun j : n ↦ 1 - P.eval (hX.eigenvalues j) * hX.eigenvalues j / s)) := by
    have h1 : (1 : Matrix n n ℝ) = φ (diagonal (fun _ : n ↦ (1 : ℝ))) := by
      rw [diagonal_one, map_one]
    have h2 : aeval X P * X =
        φ (diagonal (fun j : n ↦ P.eval (hX.eigenvalues j) * hX.eigenvalues j)) := by
      rw [hmul, conjStarAlgAut_aeval hX (P * Polynomial.X)]
      dsimp [φ]
      simp only [Polynomial.eval_mul, Polynomial.eval_X]
    have hinv : ∀ j : n, s⁻¹ * (P.eval (hX.eigenvalues j) * hX.eigenvalues j) =
        P.eval (hX.eigenvalues j) * hX.eigenvalues j / s := fun j ↦ by
      field_simp [hnorm_pos.ne']
    rw [h1, h2, ← map_smul, ← map_sub]
    congr 1
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, diagonal_apply, smul_eq_mul]
    split_ifs <;> simp [hinv]
  rw [linsolveNormalizedResidual_def, linsolveSpectralResidual_def, ← hnorm_eq, hmat,
    norm_conjStarAlgAut_diagonal]

/-- Normalization places `linsolveNormalizedResidual X P` inside `[0, 2]` whenever
`aeval X P * X ≠ 0`. -/
theorem linsolveNormalizedResidual_mem_Icc {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (X : Matrix n n ℝ) {P : ℝ[X]} (hPX : aeval X P * X ≠ 0) :
    0 ≤ linsolveNormalizedResidual X P ∧ linsolveNormalizedResidual X P ≤ 2 := by
  rw [linsolveNormalizedResidual_def]
  refine ⟨norm_nonneg _, ?_⟩
  have hpos : 0 < ‖aeval X P * X‖ := norm_pos_iff.mpr hPX
  have hunit : ‖(‖aeval X P * X‖)⁻¹ • (aeval X P * X)‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
  have hone : ‖(1 : Matrix n n ℝ)‖ = 1 := norm_one
  calc ‖(1 : Matrix n n ℝ) - (‖aeval X P * X‖)⁻¹ • (aeval X P * X)‖
      ≤ ‖(1 : Matrix n n ℝ)‖ + ‖(‖aeval X P * X‖)⁻¹ • (aeval X P * X)‖ := norm_sub_le _ _
    _ = 2 := by linarith

/-- Richardson baseline residual
$r_{\mathrm{Richardson}}(\mathbf{X}) = 1 - \lambda_{\min} / \lambda_{\max}$
for a positive-definite real matrix `X`. -/
noncomputable def richardsonBaselineResidual {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {X : Matrix n n ℝ} (hX : X.PosDef) : ℝ :=
  1 - hX.isHermitian.minEigenvalue / hX.isHermitian.maxEigenvalue

/-- Definitional unfolding of `richardsonBaselineResidual`. -/
theorem richardsonBaselineResidual_def {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {X : Matrix n n ℝ} (hX : X.PosDef) :
    richardsonBaselineResidual hX =
      1 - hX.isHermitian.minEigenvalue / hX.isHermitian.maxEigenvalue := by
  rfl

/-- For positive-definite `X`, the Richardson baseline residual coincides with the unpreconditioned
(`P = 1`) normalized linear-system residual `linsolveNormalizedResidual X 1`. -/
theorem richardsonBaselineResidual_eq_linsolveNormalizedResidual_one
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] {X : Matrix n n ℝ} (hX : X.PosDef) :
    richardsonBaselineResidual hX = linsolveNormalizedResidual X 1 := by
  have hmin_pos : 0 < hX.isHermitian.minEigenvalue := hX.minEigenvalue_pos
  have hmax_pos : 0 < hX.isHermitian.maxEigenvalue :=
    hmin_pos.trans_le hX.isHermitian.minEigenvalue_le_maxEigenvalue
  have hX_ne : aeval X (1 : ℝ[X]) * X ≠ 0 := by
    rw [map_one, Matrix.one_mul]
    intro h0
    have hnorm : ‖X‖ = 0 := by rw [h0, norm_zero]
    rw [hX.posSemidef.l2_opNorm_eq_maxEigenvalue] at hnorm
    linarith
  rw [linsolveNormalizedResidual_eq_spectral hX.isHermitian hX_ne, linsolveSpectralResidual_def,
    richardsonBaselineResidual_def]
  simp only [Polynomial.eval_one, one_mul]
  have hsup_lam :
      Finset.univ.sup' Finset.univ_nonempty (fun i : n ↦ |hX.isHermitian.eigenvalues i|) =
        hX.isHermitian.maxEigenvalue := by
    obtain ⟨i_max, hi_max⟩ := hX.isHermitian.isGreatest_range_eigenvalues_maxEigenvalue.1
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
    · rw [abs_of_pos (hX.eigenvalues_pos i)]
      exact hX.isHermitian.eigenvalues_le_maxEigenvalue i
    · have hle := Finset.le_sup'
        (fun i : n ↦ |hX.isHermitian.eigenvalues i|) (Finset.mem_univ i_max)
      rwa [hi_max, abs_of_pos hmax_pos] at hle
  rw [hsup_lam]
  obtain ⟨i_min, hi_min⟩ := hX.isHermitian.isLeast_range_eigenvalues_minEigenvalue.1
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun j _ ↦ ?_)
  · have hle := Finset.le_sup'
      (fun j : n ↦ |1 - hX.isHermitian.eigenvalues j / hX.isHermitian.maxEigenvalue|)
      (Finset.mem_univ i_min)
    have hnonneg : 0 ≤ 1 - hX.isHermitian.minEigenvalue / hX.isHermitian.maxEigenvalue :=
      sub_nonneg.mpr ((div_le_one hmax_pos).mpr hX.isHermitian.minEigenvalue_le_maxEigenvalue)
    rwa [hi_min, abs_of_nonneg hnonneg] at hle
  · have hj_le : hX.isHermitian.eigenvalues j ≤ hX.isHermitian.maxEigenvalue :=
      hX.isHermitian.eigenvalues_le_maxEigenvalue j
    have hj_ge : hX.isHermitian.minEigenvalue ≤ hX.isHermitian.eigenvalues j :=
      hX.isHermitian.minEigenvalue_le_eigenvalues j
    have hnonneg : 0 ≤ 1 - hX.isHermitian.eigenvalues j / hX.isHermitian.maxEigenvalue :=
      sub_nonneg.mpr ((div_le_one hmax_pos).mpr hj_le)
    rw [abs_of_nonneg hnonneg]
    exact sub_le_sub_left (div_le_div_of_nonneg_right hj_ge hmax_pos.le) 1

/-- At recurrence depth `d = 0`, the `AutoSpec` three-term polynomial `threeTermPoly c 0`
recovers `richardsonBaselineResidual hX`. -/
theorem linsolveNormalizedResidual_threeTermPoly_zero
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] (c : ThreeTermCoeffs ℝ)
    {X : Matrix n n ℝ} (hX : X.PosDef) :
    linsolveNormalizedResidual X (threeTermPoly c 0) = richardsonBaselineResidual hX := by
  rw [threeTermPoly_zero, richardsonBaselineResidual_eq_linsolveNormalizedResidual_one]

/-- For positive-definite `X`, `richardsonBaselineResidual hX` lies in `[0, 1)` and equals
`1 - (‖X‖ * ‖X⁻¹‖)⁻¹` in terms of the Euclidean condition number `‖X‖ * ‖X⁻¹‖`. -/
theorem richardsonBaselineResidual_bounds_and_cond
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] {X : Matrix n n ℝ} (hX : X.PosDef) :
    0 ≤ richardsonBaselineResidual hX ∧
      richardsonBaselineResidual hX < 1 ∧
      richardsonBaselineResidual hX = 1 - (‖X‖ * ‖X⁻¹‖)⁻¹ := by
  have hmin_pos : 0 < hX.isHermitian.minEigenvalue := hX.minEigenvalue_pos
  have hmax_pos : 0 < hX.isHermitian.maxEigenvalue :=
    hmin_pos.trans_le hX.isHermitian.minEigenvalue_le_maxEigenvalue
  rw [richardsonBaselineResidual_def, hX.l2_opNorm_mul_l2_opNorm_inv, inv_div]
  refine ⟨sub_nonneg.mpr ((div_le_one hmax_pos).mpr hX.isHermitian.minEigenvalue_le_maxEigenvalue),
    sub_lt_self 1 (div_pos hmin_pos hmax_pos), rfl⟩

/-- Degree-$(d-1)$ Chebyshev polynomial preconditioner
$P_d(\lambda) = (1 - R_d(\lambda)) / \lambda$ associated with `Polynomial.chebyshevResidualPoly`
on $[\alpha, \beta]$. -/
noncomputable def chebyshevPrecondPoly (d : ℕ) (α β : ℝ) : ℝ[X] :=
  (1 - Polynomial.chebyshevResidualPoly d α β).divX

/-- Definitional unfolding of `chebyshevPrecondPoly`. -/
theorem chebyshevPrecondPoly_def (d : ℕ) (α β : ℝ) :
    chebyshevPrecondPoly d α β = (1 - Polynomial.chebyshevResidualPoly d α β).divX := by
  rfl

/-- Exact factorization `1 - X * chebyshevPrecondPoly d α β = chebyshevResidualPoly d α β`
and degree bound `chebyshevPrecondPoly d α β ∈ Polynomial.degreeLT ℝ d` for `1 ≤ d` and
`0 < α < β`. -/
theorem one_sub_X_mul_chebyshevPrecondPoly {d : ℕ} (hd : 1 ≤ d) {α β : ℝ} (hα : 0 < α)
    (hαβ : α < β) :
    1 - Polynomial.X * chebyshevPrecondPoly d α β = Polynomial.chebyshevResidualPoly d α β ∧
      chebyshevPrecondPoly d α β ∈ Polynomial.degreeLT ℝ d := by
  have hc0 : (1 - Polynomial.chebyshevResidualPoly d α β).coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.chebyshevResidualPoly_eval_zero hd hα hαβ, sub_self]
  have hfac : Polynomial.X * chebyshevPrecondPoly d α β =
      1 - Polynomial.chebyshevResidualPoly d α β := by
    have hdiv := Polynomial.X_mul_divX_add (1 - Polynomial.chebyshevResidualPoly d α β)
    rw [hc0, Polynomial.C_0, add_zero] at hdiv
    exact hdiv
  refine ⟨by rw [hfac, sub_sub_cancel], ?_⟩
  rw [chebyshevPrecondPoly_def, Polynomial.mem_degreeLT]
  rcases eq_or_ne (1 - Polynomial.chebyshevResidualPoly d α β) 0 with h0 | hne
  · simp [h0]
  · have hdeg_mem := (Polynomial.mem_residualPolySet_iff.mp
      (Polynomial.chebyshevResidualPoly_mem_residualPolySet hd hα hαβ)).1
    exact (Polynomial.degree_divX_lt hne).trans_le
      ((Polynomial.degree_sub_le 1 _).trans
        (max_le (Polynomial.degree_one_le.trans (WithBot.coe_le_coe.mpr (Nat.zero_le d)))
          (Polynomial.mem_degreeLE.mp hdeg_mem)))

/-- Exact uniform residual norm of `chebyshevPrecondPoly d α β` on `[α, β]` (`1 ≤ d`, `0 < α < β`):
`‖1 - X P_d‖_{C([α, β])} = T_d((β + α) / (β - α))⁻¹`. -/
theorem norm_one_sub_X_mul_chebyshevPrecondPoly {d : ℕ} (hd : 1 ≤ d) {α β : ℝ}
    (hα : 0 < α) (hαβ : α < β) :
    ‖(1 - Polynomial.X * chebyshevPrecondPoly d α β).toContinuousMapOn (Set.Icc α β)‖ =
      ((Polynomial.Chebyshev.T ℝ d).eval ((β + α) / (β - α)))⁻¹ := by
  rw [(one_sub_X_mul_chebyshevPrecondPoly hd hα hαβ).1]
  set M := ((Polynomial.Chebyshev.T ℝ d).eval ((β + α) / (β - α)))⁻¹
  have hT_pos : 0 < (Polynomial.Chebyshev.T ℝ d).eval ((β + α) / (β - α)) :=
    zero_lt_one.trans (Polynomial.one_lt_chebyshev_T_eval_ratio hd hα hαβ)
  have hM_nonneg : 0 ≤ M := inv_nonneg.mpr hT_pos.le
  refine le_antisymm ((ContinuousMap.norm_le _ hM_nonneg).mpr fun x ↦ ?_) ?_
  · simpa [Real.norm_eq_abs] using Polynomial.abs_eval_chebyshevResidualPoly_le hd hα hαβ x.2
  · let x₀ : Set.Icc α β := ⟨α, Set.left_mem_Icc.mpr hαβ.le⟩
    have hsub : β - α ≠ 0 := sub_ne_zero.mpr hαβ.ne'
    have harg : (β + α - 2 * α) / (β - α) = 1 := by
      have hnum : β + α - 2 * α = β - α := by ring
      rw [hnum, div_self hsub]
    have heval : (Polynomial.chebyshevResidualPoly d α β).eval α = M := by
      rw [Polynomial.chebyshevResidualPoly_eval d hαβ.ne α, harg,
        Polynomial.Chebyshev.T_eval_one, mul_one]
    have hle := ContinuousMap.norm_coe_le_norm
      ((Polynomial.chebyshevResidualPoly d α β).toContinuousMapOn (Set.Icc α β)) x₀
    simpa [x₀, Real.norm_eq_abs, heval, abs_of_nonneg hM_nonneg] using hle

private lemma eq_chebyshevPrecondPoly_of_norm_le {d : ℕ} (hd : 1 ≤ d) {α β : ℝ}
    (hα : 0 < α) (hαβ : α < β) {q : ℝ[X]} (hq : q ∈ Polynomial.degreeLT ℝ d)
    (hnorm : ‖(1 - Polynomial.X * q).toContinuousMapOn (Set.Icc α β)‖ ≤
      ((Polynomial.Chebyshev.T ℝ d).eval ((β + α) / (β - α)))⁻¹) :
    q = chebyshevPrecondPoly d α β := by
  have hsub : 0 < β - α := sub_pos.mpr hαβ
  set x₀ : ℝ := (β + α) / (β - α)
  have hx₀ : 1 < x₀ := by rw [one_lt_div hsub]; linarith
  set T₀ : ℝ := (Polynomial.Chebyshev.T ℝ d).eval x₀
  have hT₀_pos : 0 < T₀ := zero_lt_one.trans (Polynomial.one_lt_chebyshev_T_eval_ratio hd hα hαβ)
  set Q : ℝ[X] := 1 - Polynomial.X * q
  set ψ : ℝ[X] := Polynomial.C ((β + α) / 2) - Polynomial.C ((β - α) / 2) * Polynomial.X
  set S : ℝ[X] := Polynomial.C T₀ * Q.comp ψ
  have hXq_deg : (Polynomial.X * q).natDegree ≤ d := by
    rcases eq_or_ne q 0 with rfl | hq0
    · simp
    · have hlt := Polynomial.degree_eq_natDegree hq0 ▸ Polynomial.mem_degreeLT.mp hq
      have hq_nat : q.natDegree < d := WithBot.coe_lt_coe.mp hlt
      rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hq0, Polynomial.natDegree_X]; omega
  have hQ_deg : Q.natDegree ≤ d :=
    (Polynomial.natDegree_sub_le 1 (Polynomial.X * q)).trans (max_le (by simp) hXq_deg)
  have hψ_deg : ψ.natDegree ≤ 1 := (Polynomial.natDegree_sub_le _ _).trans
    (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
  have hS_deg : S.degree ≤ d := Polynomial.degree_le_of_natDegree_le
    ((Polynomial.natDegree_C_mul_le T₀ _).trans
      (by rw [Polynomial.natDegree_comp]; exact (Nat.mul_le_mul hQ_deg hψ_deg).trans (by simp)))
  have hS_bnd : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |S.eval t| ≤ 1 := fun t ht ↦ by
    have hy : ψ.eval t ∈ Set.Icc α β := by
      simp only [ψ, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
      constructor <;> nlinarith [ht.1, ht.2]
    have hQy : |Q.eval (ψ.eval t)| ≤ T₀⁻¹ := by
      simpa [Real.norm_eq_abs] using
        (ContinuousMap.norm_coe_le_norm (Q.toContinuousMapOn (Set.Icc α β)) ⟨ψ.eval t, hy⟩).trans
          hnorm
    have hSeval : S.eval t = T₀ * Q.eval (ψ.eval t) := by simp [S]
    rw [hSeval, abs_mul, abs_of_pos hT₀_pos]
    exact (mul_le_mul_of_nonneg_left hQy hT₀_pos.le).trans_eq (mul_inv_cancel₀ hT₀_pos.ne')
  let s : Finset ℕ := Finset.range (d + 1)
  let v : ℕ → ℝ := Polynomial.Chebyshev.node d
  let c : ℕ → ℝ := fun i ↦ (Lagrange.basis s v i).eval x₀
  have hvs : Set.InjOn v s := (Polynomial.Chebyshev.strictAntiOn_node d).injOn
  have hsum_eval : ∀ P : ℝ[X], P.degree ≤ d → Polynomial.Chebyshev.sumNodes d c P = P.eval x₀ :=
    fun P hP ↦ by
      have hlt : P.degree < s.card := by
        rw [Finset.card_range]; exact hP.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self d))
      conv_rhs => rw [Lagrange.eq_interpolate hvs hlt]
      rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, Polynomial.Chebyshev.sumNodes,
        ← Nat.range_succ_eq_Iic d]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Polynomial.eval_mul, Polynomial.eval_C]
  have hcpos : ∀ i ≤ d, 0 < (-1) ^ i * c i := fun i hi ↦ by
    have hbasis : c i = (∏ j ∈ s.erase i, (v i - v j))⁻¹ * ∏ j ∈ s.erase i, (x₀ - v j) := by
      simp only [c, Lagrange.basis, Lagrange.basisDivisor, Polynomial.eval_prod,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
        Finset.prod_mul_distrib, Finset.prod_inv_distrib]
    rw [hbasis, ← mul_assoc]
    refine mul_pos ?_ (Finset.prod_pos fun j _ ↦
      by linarith [(Polynomial.Chebyshev.node_mem_Icc (n := d) (i := j)).2])
    have hp := inv_pos.mpr (Polynomial.Chebyshev.zero_lt_prod_node_sub_node hi)
    rwa [mul_inv, ← inv_pow, inv_neg_one] at hp
  have hS_x₀ : S.eval x₀ = T₀ := by
    have hψ_x₀ : ψ.eval x₀ = 0 := by
      simp only [ψ, x₀, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul,
        Polynomial.eval_X]
      field_simp [hsub.ne']; ring
    simp [S, Q, hψ_x₀]
  have hST : S = Polynomial.Chebyshev.T ℝ d :=
    (Polynomial.Chebyshev.sumNodes_eq_sumNodes_T_iff hcpos hS_deg hS_bnd).mp
      (by rw [hsum_eval S hS_deg, hsum_eval (Polynomial.Chebyshev.T ℝ d) (by simp), hS_x₀])
  have hψ_comp : ψ.comp (Polynomial.chebyshevAffineMap α β) = Polynomial.X := by
    simp only [ψ, Polynomial.chebyshevAffineMap_def, Polynomial.sub_comp, Polynomial.C_comp,
      Polynomial.mul_comp, Polynomial.X_comp]
    rw [mul_sub, ← mul_assoc, ← Polynomial.C_mul, ← Polynomial.C_mul]
    have hc1 : (β - α) / 2 * ((β + α) / (β - α)) = (β + α) / 2 := by field_simp [hsub.ne']
    have hc2 : (β - α) / 2 * (2 / (β - α)) = 1 := by field_simp [hsub.ne']
    rw [hc1, hc2, Polynomial.C_1, one_mul, sub_sub_cancel]
  have hQ_eq : Q = Polynomial.chebyshevResidualPoly d α β := by
    have hcomp :=
      congr_arg (fun P : ℝ[X] ↦ Polynomial.C T₀⁻¹ * P.comp (Polynomial.chebyshevAffineMap α β)) hST
    dsimp [S] at hcomp
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.comp_assoc, hψ_comp, Polynomial.comp_X,
      ← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hT₀_pos.ne', Polynomial.C_1,
      one_mul] at hcomp
    exact hcomp.trans (Polynomial.chebyshevResidualPoly_def d α β).symm
  have hfac := (one_sub_X_mul_chebyshevPrecondPoly hd hα hαβ).1
  have hmul_eq : Polynomial.X * q = Polynomial.X * chebyshevPrecondPoly d α β := by
    calc Polynomial.X * q = 1 - Q := by dsimp [Q]; ring
      _ = 1 - Polynomial.chebyshevResidualPoly d α β := by rw [hQ_eq]
      _ = Polynomial.X * chebyshevPrecondPoly d α β := by rw [← hfac]; ring
  exact mul_left_cancel₀ Polynomial.X_ne_zero hmul_eq

/-- **Chebyshev Preconditioner Minimax Optimality**: for `1 ≤ d` and `0 < α < β`,
`chebyshevPrecondPoly d α β` minimizes the uniform residual norm
`max_{λ ∈ [α, β]} |1 - λ q(λ)|` over all polynomials `q` of degree `< d`. -/
theorem chebyshevPrecondPoly_minimax_optimal {d : ℕ} (hd : 1 ≤ d) {α β : ℝ}
    (hα : 0 < α) (hαβ : α < β) {q : ℝ[X]} (hq : q ∈ Polynomial.degreeLT ℝ d) :
    ‖(1 - Polynomial.X * chebyshevPrecondPoly d α β).toContinuousMapOn (Set.Icc α β)‖ ≤
      ‖(1 - Polynomial.X * q).toContinuousMapOn (Set.Icc α β)‖ := by
  by_contra! hlt
  have hnorm_eq := norm_one_sub_X_mul_chebyshevPrecondPoly hd hα hαβ
  have hq_eq := eq_chebyshevPrecondPoly_of_norm_le hd hα hαβ hq (hlt.le.trans_eq hnorm_eq)
  exact hlt.ne (congr_arg (fun p ↦ ‖(1 - Polynomial.X * p).toContinuousMapOn (Set.Icc α β)‖) hq_eq)

/-- **Chebyshev Preconditioner Minimax Uniqueness**: among polynomials `q` of degree `< d`
(`1 ≤ d`, `0 < α < β`), `chebyshevPrecondPoly d α β` is the unique minimizer attaining the minimax
uniform residual norm on `[α, β]`. -/
theorem chebyshevPrecondPoly_minimax_unique {d : ℕ} (hd : 1 ≤ d) {α β : ℝ}
    (hα : 0 < α) (hαβ : α < β) {q : ℝ[X]} (hq : q ∈ Polynomial.degreeLT ℝ d) :
    ‖(1 - Polynomial.X * q).toContinuousMapOn (Set.Icc α β)‖ =
      ‖(1 - Polynomial.X * chebyshevPrecondPoly d α β).toContinuousMapOn (Set.Icc α β)‖ ↔
        q = chebyshevPrecondPoly d α β := by
  refine ⟨fun heq ↦ eq_chebyshevPrecondPoly_of_norm_le hd hα hαβ hq
    (heq.trans (norm_one_sub_X_mul_chebyshevPrecondPoly hd hα hαβ)).le,
    fun h ↦ by rw [h]⟩

/-- **Chebyshev Preconditioner Residual Bound**: for any positive-definite real matrix `X` whose
spectrum lies in `[α, β]` (`0 < α < β`) and `1 ≤ d`,
`‖I - P_d(X) X‖₂ ≤ T_d((β + α) / (β - α))⁻¹`. -/
theorem chebyshevPrecondPoly_residual_le {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {X : Matrix n n ℝ} (hX : X.PosDef) {d : ℕ} (hd : 1 ≤ d) {α β : ℝ}
    (hα : 0 < α) (hαβ : α < β)
    (hmin : α ≤ hX.isHermitian.minEigenvalue) (hmax : hX.isHermitian.maxEigenvalue ≤ β) :
    ‖(1 : Matrix n n ℝ) - aeval X (chebyshevPrecondPoly d α β) * X‖ ≤
      ((Polynomial.Chebyshev.T ℝ d).eval ((β + α) / (β - α)))⁻¹ := by
  have hpoly : 1 - chebyshevPrecondPoly d α β * Polynomial.X =
      Polynomial.chebyshevResidualPoly d α β := by
    rw [mul_comm, (one_sub_X_mul_chebyshevPrecondPoly hd hα hαβ).1]
  have hres : (1 : Matrix n n ℝ) - aeval X (chebyshevPrecondPoly d α β) * X =
      aeval X (Polynomial.chebyshevResidualPoly d α β) := by
    simpa only [map_sub, map_one, map_mul, aeval_X] using congr_arg (aeval X) hpoly
  rw [hres, l2_opNorm_aeval_isHermitian hX.isHermitian]
  refine Finset.sup'_le _ _ fun i _ ↦
    Polynomial.abs_eval_chebyshevResidualPoly_le hd hα hαβ ⟨?_, ?_⟩
  · exact hmin.trans (hX.isHermitian.minEigenvalue_le_eigenvalues i)
  · exact (hX.isHermitian.eigenvalues_le_maxEigenvalue i).trans hmax

/-! ### 3. Matrix Inverse Square Root and Covariance Whitening -/

/-- Worst-case operator-norm relative error `‖I - P(X) X^{1/2}‖₂` for approximating `X^{-1/2}`
by a matrix polynomial `P(X)`. -/
noncomputable def invSqrtRelError {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℝ) (P : ℝ[X]) : ℝ :=
  ‖(1 : Matrix n n ℝ) - aeval X P * CFC.sqrt X‖

/-- Definitional unfolding of `invSqrtRelError`. -/
theorem invSqrtRelError_def {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℝ) (P : ℝ[X]) :
    invSqrtRelError X P = ‖(1 : Matrix n n ℝ) - aeval X P * CFC.sqrt X‖ := by
  rfl

/-- Covariance whitening operator-norm residual `‖P(X) X P(X) - I‖₂`. -/
noncomputable def whiteningResidual {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℝ) (P : ℝ[X]) : ℝ :=
  ‖aeval X P * X * aeval X P - 1‖

/-- Definitional unfolding of `whiteningResidual`. -/
theorem whiteningResidual_def {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℝ) (P : ℝ[X]) :
    whiteningResidual X P = ‖aeval X P * X * aeval X P - 1‖ := by
  rfl

private lemma cfcSqrt_eq_conjStarAlgAut_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℝ} (hX : X.PosSemidef) :
    CFC.sqrt X =
      Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) hX.isHermitian.eigenvectorUnitary
        (diagonal (fun i ↦ Real.sqrt (hX.isHermitian.eigenvalues i))) := by
  let φ := Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) hX.isHermitian.eigenvectorUnitary
  let S := φ (diagonal (fun i ↦ Real.sqrt (hX.isHermitian.eigenvalues i)))
  let R := φ (diagonal (fun i ↦ Real.sqrt (Real.sqrt (hX.isHermitian.eigenvalues i))))
  have hR_star : star R = R := by
    dsimp [R]
    rw [← map_star]
    congr 1
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [hij, hij.symm]
  have hS_eq_RR : S = star R * R := by
    rw [hR_star]
    dsimp [S, R]
    rw [← map_mul, diagonal_mul_diagonal]
    congr 2
    ext i
    exact (Real.mul_self_sqrt (Real.sqrt_nonneg _)).symm
  have hS_nonneg : 0 ≤ S := hS_eq_RR ▸ star_mul_self_nonneg R
  have hSS : S * S = X := by
    dsimp [S]
    rw [← map_mul, diagonal_mul_diagonal]
    have hsq : (fun i ↦ Real.sqrt (hX.isHermitian.eigenvalues i) *
        Real.sqrt (hX.isHermitian.eigenvalues i)) = hX.isHermitian.eigenvalues := by
      ext i
      exact Real.mul_self_sqrt (hX.eigenvalues_nonneg i)
    rw [hsq]
    exact hX.isHermitian.spectral_theorem.symm
  exact CFC.sqrt_unique hSS hS_nonneg

/-- For positive-definite `X`, `invSqrtRelError X P = ‖(hX.invSqrt - aeval X P) * CFC.sqrt X‖`. -/
theorem invSqrtRelError_eq_sub_invSqrt_mul_sqrt {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℝ} (hX : X.PosDef) (P : ℝ[X]) :
    invSqrtRelError X P = ‖(hX.invSqrt - aeval X P) * CFC.sqrt X‖ := by
  rw [invSqrtRelError_def, Matrix.sub_mul, hX.invSqrt_mul_sqrt]

/-- Spectral reduction of the inverse square-root relative error:
`invSqrtRelError X P = max_i |1 - P(λ_i(X)) √(λ_i(X))|`. -/
theorem invSqrtRelError_eq_spectral {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {X : Matrix n n ℝ} (hX : X.PosDef) (P : ℝ[X]) :
    invSqrtRelError X P = Finset.univ.sup' Finset.univ_nonempty
      (fun i : n ↦
        |1 - P.eval (hX.isHermitian.eigenvalues i) *
          Real.sqrt (hX.isHermitian.eigenvalues i)|) := by
  let φ := Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) hX.isHermitian.eigenvectorUnitary
  have hmat : (1 : Matrix n n ℝ) - aeval X P * CFC.sqrt X =
      φ (diagonal (fun i ↦
        1 - P.eval (hX.isHermitian.eigenvalues i) *
          Real.sqrt (hX.isHermitian.eigenvalues i))) := by
    have h1 : (1 : Matrix n n ℝ) = φ (diagonal (fun _ : n ↦ (1 : ℝ))) := by
      rw [diagonal_one, map_one]
    rw [h1, conjStarAlgAut_aeval hX.isHermitian P, cfcSqrt_eq_conjStarAlgAut_diagonal hX.posSemidef,
      ← map_mul, diagonal_mul_diagonal, ← map_sub]
    congr 1
    ext i j
    simp only [Matrix.sub_apply, diagonal_apply]
    split_ifs <;> simp
  rw [invSqrtRelError_def, hmat, norm_conjStarAlgAut_diagonal]

/-- Spectral reduction of the covariance whitening residual:
`whiteningResidual X P = max_i |P(λ_i(X))^2 * λ_i(X) - 1|`. -/
theorem whiteningResidual_eq_spectral {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {X : Matrix n n ℝ} (hX : X.PosDef) (P : ℝ[X]) :
    whiteningResidual X P = Finset.univ.sup' Finset.univ_nonempty
      (fun i : n ↦
        |P.eval (hX.isHermitian.eigenvalues i) ^ 2 * hX.isHermitian.eigenvalues i - 1|) := by
  have hq : aeval X P * X * aeval X P - 1 = aeval X (P ^ 2 * Polynomial.X - 1) := by
    have hcomm : X * aeval X P = aeval X P * X := by
      simpa only [map_mul, aeval_X] using congr_arg (aeval X) (mul_comm Polynomial.X P)
    rw [sq]
    simp only [map_sub, map_one, map_mul, aeval_X, Matrix.mul_assoc, hcomm]
  rw [whiteningResidual_def, hq, l2_opNorm_aeval_isHermitian hX.isHermitian]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one]

/-- Quadratic perturbation bound relating covariance whitening to inverse square-root error:
`whiteningResidual X P ≤ invSqrtRelError X P * (2 + invSqrtRelError X P)`. -/
theorem whiteningResidual_le_invSqrtRelError {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {X : Matrix n n ℝ} (hX : X.PosDef) (P : ℝ[X]) :
    whiteningResidual X P ≤ invSqrtRelError X P * (2 + invSqrtRelError X P) := by
  rw [whiteningResidual_eq_spectral hX P]
  set E := invSqrtRelError X P
  refine Finset.sup'_le _ _ fun i _ ↦ ?_
  set e := 1 - P.eval (hX.isHermitian.eigenvalues i) * Real.sqrt (hX.isHermitian.eigenvalues i)
  have he_le : |e| ≤ E := by
    rw [show E = _ from invSqrtRelError_eq_spectral hX P]
    exact Finset.le_sup'
      (fun j : n ↦
        |1 - P.eval (hX.isHermitian.eigenvalues j) * Real.sqrt (hX.isHermitian.eigenvalues j)|)
      (Finset.mem_univ i)
  have hsq : P.eval (hX.isHermitian.eigenvalues i) ^ 2 * hX.isHermitian.eigenvalues i - 1 =
      e * (e - 2) := by
    have hlam : Real.sqrt (hX.isHermitian.eigenvalues i) ^ 2 = hX.isHermitian.eigenvalues i :=
      Real.sq_sqrt (hX.posSemidef.eigenvalues_nonneg i)
    calc P.eval (hX.isHermitian.eigenvalues i) ^ 2 * hX.isHermitian.eigenvalues i - 1
        = (P.eval (hX.isHermitian.eigenvalues i) *
            Real.sqrt (hX.isHermitian.eigenvalues i)) ^ 2 - 1 := by
          rw [mul_pow, hlam]
      _ = (1 - e) ^ 2 - 1 := by dsimp [e]; ring
      _ = e * (e - 2) := by ring
  rw [hsq, abs_mul]
  have htri : |e - 2| ≤ 2 + |e| := by
    have := abs_sub e 2
    linarith [show |(2 : ℝ)| = 2 by norm_num]
  have hE_nonneg : 0 ≤ E := (abs_nonneg e).trans he_le
  calc |e| * |e - 2|
      ≤ |e| * (2 + |e|) := mul_le_mul_of_nonneg_left htri (abs_nonneg e)
    _ ≤ E * (2 + E) := mul_le_mul he_le (by linarith) (by positivity) hE_nonneg

/-- For positive-definite `X`, `invSqrtRelError X P = 0` if and only if `aeval X P = hX.invSqrt`. -/
theorem invSqrtRelError_eq_zero_iff {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℝ} (hX : X.PosDef) (P : ℝ[X]) :
    invSqrtRelError X P = 0 ↔ aeval X P = hX.invSqrt := by
  rw [invSqrtRelError_def, norm_eq_zero, sub_eq_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, hX.invSqrt_mul_sqrt]⟩
  calc aeval X P
      = aeval X P * (CFC.sqrt X * hX.invSqrt) := by rw [hX.sqrt_mul_invSqrt, Matrix.mul_one]
    _ = (aeval X P * CFC.sqrt X) * hX.invSqrt := (Matrix.mul_assoc _ _ _).symm
    _ = hX.invSqrt := by rw [← h, Matrix.one_mul]

/-- When `P` is nonnegative on the spectrum of positive-definite `X`, `whiteningResidual X P = 0`
if and only if `aeval X P = hX.invSqrt` (equivalently `invSqrtRelError X P = 0`). -/
theorem whiteningResidual_eq_zero_iff {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℝ} (hX : X.PosDef) {P : ℝ[X]}
    (hP_nonneg : ∀ i : n, 0 ≤ P.eval (hX.isHermitian.eigenvalues i)) :
    whiteningResidual X P = 0 ↔ aeval X P = hX.invSqrt := by
  refine ⟨fun hw ↦ ?_, fun hP ↦ ?_⟩
  · by_cases hne : Nonempty n
    · rw [← invSqrtRelError_eq_zero_iff hX P, invSqrtRelError_eq_spectral hX P]
      rw [whiteningResidual_eq_spectral hX P] at hw
      refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_)
        (by obtain ⟨i₀⟩ := hne
            exact (abs_nonneg _).trans
              (Finset.le_sup' (fun j : n ↦ |1 - P.eval (hX.isHermitian.eigenvalues j) *
                Real.sqrt (hX.isHermitian.eigenvalues j)|) (Finset.mem_univ i₀)))
      have hi0 :
          |P.eval (hX.isHermitian.eigenvalues i) ^ 2 * hX.isHermitian.eigenvalues i - 1| ≤ 0 :=
        hw ▸ Finset.le_sup'
          (fun j : n ↦
            |P.eval (hX.isHermitian.eigenvalues j) ^ 2 * hX.isHermitian.eigenvalues j - 1|)
          (Finset.mem_univ i)
      have hprod1 : P.eval (hX.isHermitian.eigenvalues i) ^ 2 * hX.isHermitian.eigenvalues i = 1 :=
        sub_eq_zero.mp (abs_nonpos_iff.mp hi0)
      have hsq : (P.eval (hX.isHermitian.eigenvalues i) *
          Real.sqrt (hX.isHermitian.eigenvalues i)) ^ 2 = 1 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (hX.posSemidef.eigenvalues_nonneg i), hprod1, one_pow]
      have hmul1 : P.eval (hX.isHermitian.eigenvalues i) *
          Real.sqrt (hX.isHermitian.eigenvalues i) = 1 :=
        (sq_eq_sq₀ (mul_nonneg (hP_nonneg i) (Real.sqrt_nonneg _)) zero_le_one).mp hsq
      rw [hmul1, sub_self, abs_zero]
    · have : IsEmpty n := not_nonempty_iff.mp hne
      exact Subsingleton.elim _ _
  · rw [whiteningResidual_def, hP, hX.invSqrt_mul_self_mul_invSqrt, sub_self, norm_zero]

/-- Regularized feature Gram matrix `A * Aᵀ + lam • 1` is positive definite for every real
feature matrix `A : Matrix n m ℝ` and `0 < lam`. -/
theorem posDef_gram_add_smul_one {n m : Type*} [Finite n] [DecidableEq n] [Fintype m]
    (A : Matrix n m ℝ) {lam : ℝ} (hlam : 0 < lam) :
    (A * Aᵀ + lam • (1 : Matrix n n ℝ)).PosDef := by
  have hgram : (A * Aᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose] using
      Matrix.posSemidef_conjTranspose_mul_self Aᵀ
  have hreg : (lam • (1 : Matrix n n ℝ)).PosDef := Matrix.PosDef.one.smul hlam
  refine ⟨hgram.isHermitian.add hreg.isHermitian, fun x hx ↦ ?_⟩
  have hsum : (x.sum fun i xi ↦ x.sum fun j xj ↦
      star xi * (A * Aᵀ + lam • (1 : Matrix n n ℝ)) i j * xj) =
    (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (A * Aᵀ) i j * xj) +
      (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (lam • (1 : Matrix n n ℝ)) i j * xj) := by
    simp only [Matrix.add_apply, mul_add, add_mul, Finsupp.sum_add]
  rw [hsum]
  exact add_pos_of_nonneg_of_pos (hgram.2 x) (hreg.2 hx)

end

end Papers.arxiv_2602_09530
