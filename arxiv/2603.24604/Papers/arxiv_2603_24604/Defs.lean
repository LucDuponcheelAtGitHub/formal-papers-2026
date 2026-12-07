module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Xuekang Liu, Bruno Clerckx,
   "Analog Computing with Hybrid Couplers and Phase Shifters", arXiv:2603.24604 (v2),
   https://arxiv.org/abs/2603.24604. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.LinearAlgebra.Matrix.NonnegCyclic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Logic.Equiv.Fin.Basic
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Analog Computing with Hybrid Couplers and Phase Shifters: Core Definitions

This module provides the foundational definitions and basic equational APIs for the multiport
microwave linear analog computer (MiLAC) model, matrix block/Kronecker/permutation infrastructure,
primitive circuit components, series and parallel interconnections, and layered coupler-phase
decompositions from *"Analog Computing with Hybrid Couplers and Phase Shifters"* by Matteo Nerini,
Xuekang Liu, and Bruno Clerckx (`arXiv:2603.24604v2`), in Lean with standard Lean axioms.

## Main declarations
- `portVoltage`, `portCurrent`: Multiport wave-voltage-current relations (Section II).
- `castDim`, `castDimReal`, `diagBlock`, `kroneckerFin`, `oddEvenEquiv`, `oddEvenPerm`,
  `blockDiagTwo`: Matrix dimension casts, block-diagonals, Kronecker products, permutation
  helpers (on `Matrix.IsPermutationMatrix`), and odd-even permutations.
- `IsMatchedScattering`, `transmissionMatrix`, `matchedReciprocalScattering`,
  `hybridCouplerTransmission`, `hybridCouplerScattering`, `phaseShifterTransmission`,
  `phaseShifterScattering`, `interconnectionTransmission`, `interconnectionScattering`,
  `permNetworkScattering`, `examplePermMatrix4`, `seriesScattering`, `parallelScattering`,
  `couplerPhaseBlock`, `phaseShiftDiag`, `layerBlockDiag`, `IsLayerBlockDiag`,
  `angleModTwoPi`, `alternatingLayerProd`, `HasCouplerPhaseDecomposition`,
  `IsImplementableNetwork`: Component scattering matrices, interconnections, and layered
  implementability definitions (Sections III–IV).

## Source correspondence
- Section II (`\label{sec:model}`, `main.tex:206`): `portVoltage`, `portCurrent`.
- Section III, Definitions 1–6, Eqs. (`eq:Pexample`), (`eq:matched`),
  (`eq:theor`), (`eq:Dell`), (`eq:Dellc`): `hybridCouplerScattering`, `phaseShifterScattering`,
  `interconnectionScattering`, `permNetworkScattering`, `examplePermMatrix4`,
  `IsImplementableNetwork`, `seriesScattering`, `parallelScattering`, `IsMatchedScattering`,
  `transmissionMatrix`, `matchedReciprocalScattering`, `couplerPhaseBlock`, `phaseShiftDiag`,
  `layerBlockDiag`, `IsLayerBlockDiag`, `alternatingLayerProd`, `HasCouplerPhaseDecomposition`.
- Section V, Definition 7: `oddEvenPerm`.

## Formalization Notes
None.
-/
@[expose] public section
namespace Papers.arxiv_2603_24604

open Matrix
open scoped Matrix Kronecker

/-! ### Section II: Port Voltages and Currents -/

/-- Port voltage vector $\mathbf{v} = \mathbf{a} + \mathbf{b}$ in terms of incident waves
$\mathbf{a}$ and reflected waves $\mathbf{b}$. -/
def portVoltage {α : Type*} (a b : α → ℂ) : α → ℂ := a + b

theorem portVoltage_def {α : Type*} (a b : α → ℂ) : portVoltage a b = a + b := rfl

@[simp] theorem portVoltage_apply {α : Type*} (a b : α → ℂ) (i : α) :
    portVoltage a b i = a i + b i := rfl

/-- Port current vector $\mathbf{i} = Z_0^{-1}(\mathbf{a} - \mathbf{b})$ for characteristic
impedance $Z_0$. -/
noncomputable def portCurrent {α : Type*} (Z₀ : ℂ) (a b : α → ℂ) : α → ℂ := Z₀⁻¹ • (a - b)

theorem portCurrent_def {α : Type*} (Z₀ : ℂ) (a b : α → ℂ) :
    portCurrent Z₀ a b = Z₀⁻¹ • (a - b) := rfl

@[simp] theorem portCurrent_apply {α : Type*} (Z₀ : ℂ) (a b : α → ℂ) (i : α) :
    portCurrent Z₀ a b i = Z₀⁻¹ * (a i - b i) := rfl

/-! ### Matrix Infrastructure: Casts, Block Diagonal, Kronecker, and Permutations -/

/-- Reindexing of a $K \times K$ complex matrix to an $N \times N$ matrix along $K = N$. -/
def castDim {K N : ℕ} (h : K = N) (M : Matrix (Fin K) (Fin K) ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  M.submatrix (Fin.cast h.symm) (Fin.cast h.symm)

theorem castDim_def {K N : ℕ} (h : K = N) (M : Matrix (Fin K) (Fin K) ℂ) :
    castDim h M = M.submatrix (Fin.cast h.symm) (Fin.cast h.symm) := rfl

@[simp] theorem castDim_apply {K N : ℕ} (h : K = N) (M : Matrix (Fin K) (Fin K) ℂ)
    (i j : Fin N) : castDim h M i j = M (Fin.cast h.symm i) (Fin.cast h.symm j) := rfl

@[simp] theorem castDim_rfl {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) : castDim rfl M = M := rfl

@[simp] theorem castDim_trans {K M N : ℕ} (h₁ : K = M) (h₂ : M = N)
    (A : Matrix (Fin K) (Fin K) ℂ) :
    castDim h₂ (castDim h₁ A) = castDim (h₁.trans h₂) A := by ext; rfl

@[simp] theorem castDim_mul {K N : ℕ} (h : K = N) (A B : Matrix (Fin K) (Fin K) ℂ) :
    castDim h A * castDim h B = castDim h (A * B) := by subst h; rfl

@[simp] theorem castDim_one {K N : ℕ} (h : K = N) :
    castDim h (1 : Matrix (Fin K) (Fin K) ℂ) = 1 := by subst h; rfl

@[simp] theorem castDim_zero {K N : ℕ} (h : K = N) :
    castDim h (0 : Matrix (Fin K) (Fin K) ℂ) = 0 := by subst h; rfl

@[simp] theorem castDim_smul {K N : ℕ} (h : K = N) (c : ℂ) (A : Matrix (Fin K) (Fin K) ℂ) :
    castDim h (c • A) = c • castDim h A := by subst h; rfl

@[simp] theorem castDim_transpose {K N : ℕ} (h : K = N) (A : Matrix (Fin K) (Fin K) ℂ) :
    (castDim h A)ᵀ = castDim h Aᵀ := by subst h; rfl

@[simp] theorem castDim_conjTranspose {K N : ℕ} (h : K = N) (A : Matrix (Fin K) (Fin K) ℂ) :
    (castDim h A)ᴴ = castDim h Aᴴ := by subst h; rfl

/-- Reindexing of a $K \times K$ real matrix to an $N \times N$ real matrix along $K = N$. -/
def castDimReal {K N : ℕ} (h : K = N) (M : Matrix (Fin K) (Fin K) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  M.submatrix (Fin.cast h.symm) (Fin.cast h.symm)

theorem castDimReal_def {K N : ℕ} (h : K = N) (M : Matrix (Fin K) (Fin K) ℝ) :
    castDimReal h M = M.submatrix (Fin.cast h.symm) (Fin.cast h.symm) := rfl

@[simp] theorem castDimReal_apply {K N : ℕ} (h : K = N) (M : Matrix (Fin K) (Fin K) ℝ)
    (i j : Fin N) : castDimReal h M i j = M (Fin.cast h.symm i) (Fin.cast h.symm j) := rfl

@[simp] theorem castDimReal_rfl {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    castDimReal rfl M = M := rfl

@[simp] theorem castDimReal_trans {K M N : ℕ} (h₁ : K = M) (h₂ : M = N)
    (A : Matrix (Fin K) (Fin K) ℝ) :
    castDimReal h₂ (castDimReal h₁ A) = castDimReal (h₁.trans h₂) A := by ext; rfl

@[simp] theorem castDimReal_mul {K N : ℕ} (h : K = N) (A B : Matrix (Fin K) (Fin K) ℝ) :
    castDimReal h A * castDimReal h B = castDimReal h (A * B) := by subst h; rfl

@[simp] theorem castDimReal_one {K N : ℕ} (h : K = N) :
    castDimReal h (1 : Matrix (Fin K) (Fin K) ℝ) = 1 := by subst h; rfl

@[simp] theorem castDimReal_smul {K N : ℕ} (h : K = N) (c : ℝ) (A : Matrix (Fin K) (Fin K) ℝ) :
    castDimReal h (c • A) = c • castDimReal h A := by subst h; rfl

@[simp] theorem castDimReal_transpose {K N : ℕ} (h : K = N) (A : Matrix (Fin K) (Fin K) ℝ) :
    (castDimReal h A)ᵀ = castDimReal h Aᵀ := by subst h; rfl

theorem castDimReal_map_ofReal {K N : ℕ} (h : K = N) (M : Matrix (Fin K) (Fin K) ℝ) :
    (castDimReal h M).map Complex.ofReal = castDim h (M.map Complex.ofReal) := by
  subst h; rfl

private theorem finSumFinEquiv_symm_of_lt {N M : ℕ} (i : Fin (N + M)) (h : i.val < N) :
    finSumFinEquiv.symm i = Sum.inl ⟨i.val, h⟩ := by
  apply finSumFinEquiv.injective; simp

private theorem finSumFinEquiv_symm_of_not_lt {N M : ℕ} (i : Fin (N + M)) (h : ¬ i.val < N) :
    finSumFinEquiv.symm i = Sum.inr ⟨i.val - N, by omega⟩ := by
  apply finSumFinEquiv.injective
  ext; simp only [Equiv.apply_symm_apply, finSumFinEquiv_apply_right, Fin.val_natAdd]; omega

/-- Direct sum $\mathrm{diag}(\mathbf{A}, \mathbf{B}) \in \mathbb{C}^{(N + M) \times (N + M)}$
indexed on `Fin (N + M)` via `finSumFinEquiv`. -/
def diagBlock {N M : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (B : Matrix (Fin M) (Fin M) ℂ) :
    Matrix (Fin (N + M)) (Fin (N + M)) ℂ :=
  (Matrix.fromBlocks A 0 0 B).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

theorem diagBlock_def {N M : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (B : Matrix (Fin M) (Fin M) ℂ) :
    diagBlock A B =
      (Matrix.fromBlocks A 0 0 B).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := rfl

@[simp] theorem diagBlock_mul {N M : ℕ} (A₁ A₂ : Matrix (Fin N) (Fin N) ℂ)
    (B₁ B₂ : Matrix (Fin M) (Fin M) ℂ) :
    diagBlock A₁ B₁ * diagBlock A₂ B₂ = diagBlock (A₁ * A₂) (B₁ * B₂) := by
  dsimp [diagBlock]; rw [submatrix_mul_equiv, fromBlocks_multiply]; simp

@[simp] theorem diagBlock_one {N M : ℕ} :
    diagBlock (1 : Matrix (Fin N) (Fin N) ℂ) (1 : Matrix (Fin M) (Fin M) ℂ) = 1 := by
  dsimp [diagBlock]; rw [fromBlocks_one, submatrix_one_equiv]

@[simp] theorem diagBlock_zero {N M : ℕ} :
    diagBlock (0 : Matrix (Fin N) (Fin N) ℂ) (0 : Matrix (Fin M) (Fin M) ℂ) = 0 := by
  ext; simp [diagBlock]

@[simp] theorem diagBlock_transpose {N M : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (B : Matrix (Fin M) (Fin M) ℂ) : (diagBlock A B)ᵀ = diagBlock Aᵀ Bᵀ := by
  ext i j; rcases h₁ : finSumFinEquiv.symm i with i₁ | i₂ <;>
    rcases h₂ : finSumFinEquiv.symm j with j₁ | j₂ <;> simp [diagBlock, h₁, h₂]

@[simp] theorem diagBlock_conjTranspose {N M : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (B : Matrix (Fin M) (Fin M) ℂ) : (diagBlock A B)ᴴ = diagBlock Aᴴ Bᴴ := by
  ext i j; rcases h₁ : finSumFinEquiv.symm i with i₁ | i₂ <;>
    rcases h₂ : finSumFinEquiv.symm j with j₁ | j₂ <;> simp [diagBlock, h₁, h₂]

@[simp] theorem diagBlock_smul {N M : ℕ} (c : ℂ) (A : Matrix (Fin N) (Fin N) ℂ)
    (B : Matrix (Fin M) (Fin M) ℂ) : diagBlock (c • A) (c • B) = c • diagBlock A B := by
  ext i j; rcases h₁ : finSumFinEquiv.symm i with i₁ | i₂ <;>
    rcases h₂ : finSumFinEquiv.symm j with j₁ | j₂ <;> simp [diagBlock, h₁, h₂]

theorem diagBlock_apply {N M : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (B : Matrix (Fin M) (Fin M) ℂ)
    (i j : Fin (N + M)) :
    diagBlock A B i j =
      if hi : i.val < N then if hj : j.val < N then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
      else if hj : j.val < N then 0 else B ⟨i.val - N, by omega⟩ ⟨j.val - N, by omega⟩ := by
  dsimp [diagBlock]; split_ifs with hi hj hj <;>
    simp [finSumFinEquiv_symm_of_lt, finSumFinEquiv_symm_of_not_lt, hi, hj]

/-- Kronecker product $\mathbf{A} \otimes \mathbf{B} \in \mathbb{C}^{(M N) \times (M N)}$
indexed on `Fin (M * N)` via `finProdFinEquiv`. -/
def kroneckerFin {M N : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) (B : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin (M * N)) (Fin (M * N)) ℂ :=
  (A ⊗ₖ B).submatrix finProdFinEquiv.symm finProdFinEquiv.symm

theorem kroneckerFin_def {M N : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) (B : Matrix (Fin N) (Fin N) ℂ) :
    kroneckerFin A B = (A ⊗ₖ B).submatrix finProdFinEquiv.symm finProdFinEquiv.symm := rfl

@[simp] theorem kroneckerFin_apply {M N : ℕ} (A : Matrix (Fin M) (Fin M) ℂ)
    (B : Matrix (Fin N) (Fin N) ℂ) (i j : Fin (M * N)) :
    kroneckerFin A B i j = A i.divNat j.divNat * B i.modNat j.modNat := rfl

/-- Mixed-product property for `kroneckerFin`. -/
@[simp] theorem kroneckerFin_mul {M N : ℕ} (A₁ A₂ : Matrix (Fin M) (Fin M) ℂ)
    (B₁ B₂ : Matrix (Fin N) (Fin N) ℂ) :
    kroneckerFin A₁ B₁ * kroneckerFin A₂ B₂ = kroneckerFin (A₁ * A₂) (B₁ * B₂) := by
  dsimp [kroneckerFin]; rw [submatrix_mul_equiv, ← mul_kronecker_mul]

@[simp] theorem kroneckerFin_one {M N : ℕ} :
    kroneckerFin (1 : Matrix (Fin M) (Fin M) ℂ) (1 : Matrix (Fin N) (Fin N) ℂ) = 1 := by
  dsimp [kroneckerFin]; rw [one_kronecker_one, submatrix_one_equiv]

@[simp] theorem kroneckerFin_transpose {M N : ℕ} (A : Matrix (Fin M) (Fin M) ℂ)
    (B : Matrix (Fin N) (Fin N) ℂ) : (kroneckerFin A B)ᵀ = kroneckerFin Aᵀ Bᵀ := by ext; rfl

@[simp] theorem kroneckerFin_conjTranspose {M N : ℕ} (A : Matrix (Fin M) (Fin M) ℂ)
    (B : Matrix (Fin N) (Fin N) ℂ) : (kroneckerFin A B)ᴴ = kroneckerFin Aᴴ Bᴴ := by ext; simp

@[simp] theorem kroneckerFin_smul_left {M N : ℕ} (c : ℂ) (A : Matrix (Fin M) (Fin M) ℂ)
    (B : Matrix (Fin N) (Fin N) ℂ) : kroneckerFin (c • A) B = c • kroneckerFin A B := by
  ext; simp [mul_assoc]

@[simp] theorem kroneckerFin_smul_right {M N : ℕ} (c : ℂ) (A : Matrix (Fin M) (Fin M) ℂ)
    (B : Matrix (Fin N) (Fin N) ℂ) : kroneckerFin A (c • B) = c • kroneckerFin A B := by
  ext; simp [mul_left_comm]

private theorem permMatrix_apply_ite {N : ℕ} (σ : Equiv.Perm (Fin N)) (i k : Fin N) :
    σ.permMatrix ℂ i k = if σ i = k then 1 else 0 := by
  simp [Equiv.Perm.permMatrix]

theorem isPermutationMatrix_permMatrix {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    Matrix.IsPermutationMatrix (σ.permMatrix ℂ) := ⟨σ, rfl⟩

theorem isPermutationMatrix_one {N : ℕ} :
    Matrix.IsPermutationMatrix (1 : Matrix (Fin N) (Fin N) ℂ) :=
  ⟨1, Matrix.permMatrix_one.symm⟩

theorem isPermutationMatrix_mul {N : ℕ} {P Q : Matrix (Fin N) (Fin N) ℂ}
    (hP : Matrix.IsPermutationMatrix P) (hQ : Matrix.IsPermutationMatrix Q) :
    Matrix.IsPermutationMatrix (P * Q) := by
  rcases hP with ⟨σ, rfl⟩; rcases hQ with ⟨τ, rfl⟩
  exact ⟨τ * σ, (Matrix.permMatrix_mul τ σ).symm⟩

theorem isPermutationMatrix_transpose {N : ℕ} {P : Matrix (Fin N) (Fin N) ℂ}
    (hP : Matrix.IsPermutationMatrix P) : Matrix.IsPermutationMatrix Pᵀ := by
  rcases hP with ⟨σ, rfl⟩; exact ⟨σ⁻¹, Matrix.transpose_permMatrix σ⟩

theorem isPermutationMatrix_conjTranspose_eq_transpose {N : ℕ} {P : Matrix (Fin N) (Fin N) ℂ}
    (hP : Matrix.IsPermutationMatrix P) : Pᴴ = Pᵀ := by
  rcases hP with ⟨σ, rfl⟩; rw [Matrix.conjTranspose_permMatrix, Matrix.transpose_permMatrix]

theorem isPermutationMatrix_conjTranspose {N : ℕ} {P : Matrix (Fin N) (Fin N) ℂ}
    (hP : Matrix.IsPermutationMatrix P) : Matrix.IsPermutationMatrix Pᴴ := by
  rw [isPermutationMatrix_conjTranspose_eq_transpose hP]
  exact isPermutationMatrix_transpose hP

theorem isPermutationMatrix_mem_unitaryGroup {N : ℕ} {P : Matrix (Fin N) (Fin N) ℂ}
    (hP : Matrix.IsPermutationMatrix P) : P ∈ Matrix.unitaryGroup (Fin N) ℂ := by
  rcases hP with ⟨σ, rfl⟩; exact Matrix.permMatrix_mem_unitary σ

theorem isPermutationMatrix_mul_conjTranspose {N : ℕ} {P : Matrix (Fin N) (Fin N) ℂ}
    (hP : Matrix.IsPermutationMatrix P) : P * Pᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.mp (isPermutationMatrix_mem_unitaryGroup hP)

theorem isPermutationMatrix_conjTranspose_mul {N : ℕ} {P : Matrix (Fin N) (Fin N) ℂ}
    (hP : Matrix.IsPermutationMatrix P) : Pᴴ * P = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp (isPermutationMatrix_mem_unitaryGroup hP)

theorem isPermutationMatrix_mul_transpose {N : ℕ} {P : Matrix (Fin N) (Fin N) ℂ}
    (hP : Matrix.IsPermutationMatrix P) : P * Pᵀ = 1 := by
  rw [← isPermutationMatrix_conjTranspose_eq_transpose hP]
  exact isPermutationMatrix_mul_conjTranspose hP

theorem isPermutationMatrix_transpose_mul {N : ℕ} {P : Matrix (Fin N) (Fin N) ℂ}
    (hP : Matrix.IsPermutationMatrix P) : Pᵀ * P = 1 := by
  rw [← isPermutationMatrix_conjTranspose_eq_transpose hP]
  exact isPermutationMatrix_conjTranspose_mul hP

theorem isPermutationMatrix_castDim {K N : ℕ} (h : K = N) {P : Matrix (Fin K) (Fin K) ℂ}
    (hP : Matrix.IsPermutationMatrix P) : Matrix.IsPermutationMatrix (castDim h P) := by
  subst h; exact hP

theorem isPermutationMatrix_diagBlock {N M : ℕ} {P : Matrix (Fin N) (Fin N) ℂ}
    {Q : Matrix (Fin M) (Fin M) ℂ} (hP : Matrix.IsPermutationMatrix P)
    (hQ : Matrix.IsPermutationMatrix Q) : Matrix.IsPermutationMatrix (diagBlock P Q) := by
  rcases hP with ⟨σ, rfl⟩; rcases hQ with ⟨τ, rfl⟩
  let e : Equiv.Perm (Fin (N + M)) :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr σ τ).trans finSumFinEquiv)
  refine ⟨e, ?_⟩; ext i k
  change (fromBlocks (σ.permMatrix ℂ) 0 0 (τ.permMatrix ℂ))
      (finSumFinEquiv.symm i) (finSumFinEquiv.symm k) = e.permMatrix ℂ i k
  have he : e i = k ↔ Equiv.sumCongr σ τ (finSumFinEquiv.symm i) = finSumFinEquiv.symm k := by
    dsimp [e]; rw [← finSumFinEquiv.symm.apply_eq_iff_eq, Equiv.symm_apply_apply]
  rcases hi : finSumFinEquiv.symm i with i₁ | i₂ <;>
    rcases hk : finSumFinEquiv.symm k with k₁ | k₂ <;>
    simp [Equiv.Perm.permMatrix, he, hi, hk]

theorem isPermutationMatrix_kroneckerFin {M N : ℕ} {P : Matrix (Fin M) (Fin M) ℂ}
    {Q : Matrix (Fin N) (Fin N) ℂ} (hP : Matrix.IsPermutationMatrix P)
    (hQ : Matrix.IsPermutationMatrix Q) : Matrix.IsPermutationMatrix (kroneckerFin P Q) := by
  rcases hP with ⟨σ, rfl⟩; rcases hQ with ⟨τ, rfl⟩
  let e : Equiv.Perm (Fin (M * N)) :=
    finProdFinEquiv.symm.trans ((Equiv.prodCongr σ τ).trans finProdFinEquiv)
  refine ⟨e, ?_⟩; ext i k; simp only [kroneckerFin_apply, permMatrix_apply_ite]
  have hiff : e i = k ↔ σ i.divNat = k.divNat ∧ τ i.modNat = k.modNat := by
    dsimp [e]; rw [← finProdFinEquiv.symm.apply_eq_iff_eq, Equiv.symm_apply_apply]
    exact Prod.ext_iff
  by_cases h1 : σ i.divNat = k.divNat <;> by_cases h2 : τ i.modNat = k.modNat <;>
    simp [hiff, h1, h2]

/-- The odd-even permutation on `Fin N` sending indices $< \lceil N/2 \rceil$ to even indices and
remaining indices to odd indices. -/
def oddEvenEquiv (N : ℕ) : Equiv.Perm (Fin N) where
  toFun i :=
    if h : i.val < (N + 1) / 2 then ⟨2 * i.val, by omega⟩
    else ⟨2 * (i.val - (N + 1) / 2) + 1, by omega⟩
  invFun k :=
    if h : k.val % 2 = 0 then ⟨k.val / 2, by omega⟩
    else ⟨(N + 1) / 2 + k.val / 2, by omega⟩
  left_inv i := by ext; dsimp only; split_ifs with h1 h2 h2 <;> dsimp at h2 ⊢ <;> omega
  right_inv k := by ext; dsimp only; split_ifs with h1 h2 h2 <;> dsimp at h2 ⊢ <;> omega

theorem oddEvenEquiv_apply (N : ℕ) (i : Fin N) :
    oddEvenEquiv N i =
      if h : i.val < (N + 1) / 2 then ⟨2 * i.val, by omega⟩
      else ⟨2 * (i.val - (N + 1) / 2) + 1, by omega⟩ := rfl

theorem oddEvenEquiv_symm_apply (N : ℕ) (k : Fin N) :
    (oddEvenEquiv N).symm k =
      if h : k.val % 2 = 0 then ⟨k.val / 2, by omega⟩
      else ⟨(N + 1) / 2 + k.val / 2, by omega⟩ := rfl

/-- Odd-even permutation matrix $\tilde{\mathbf{P}}_N \in \{0, 1\}^{N \times N}$. -/
def oddEvenPerm (N : ℕ) : Matrix (Fin N) (Fin N) ℂ := (oddEvenEquiv N).permMatrix ℂ

theorem oddEvenPerm_def (N : ℕ) : oddEvenPerm N = (oddEvenEquiv N).permMatrix ℂ := rfl

theorem oddEvenPerm_apply (N : ℕ) (i k : Fin N) :
    oddEvenPerm N i k = if oddEvenEquiv N i = k then 1 else 0 :=
  permMatrix_apply_ite (oddEvenEquiv N) i k

theorem isPermutationMatrix_oddEvenPerm (N : ℕ) :
    Matrix.IsPermutationMatrix (oddEvenPerm N) :=
  isPermutationMatrix_permMatrix (oddEvenEquiv N)

@[simp] theorem oddEvenPerm_one : oddEvenPerm 1 = 1 := by
  ext i k; fin_cases i; fin_cases k; simp [oddEvenPerm, oddEvenEquiv]

@[simp] theorem oddEvenPerm_two : oddEvenPerm 2 = 1 := by
  ext i k; fin_cases i <;> fin_cases k <;> simp [oddEvenPerm, oddEvenEquiv]

@[simp] theorem oddEvenPerm_mul_transpose (N : ℕ) : oddEvenPerm N * (oddEvenPerm N)ᵀ = 1 :=
  isPermutationMatrix_mul_transpose (isPermutationMatrix_oddEvenPerm N)

@[simp] theorem oddEvenPerm_transpose_mul (N : ℕ) : (oddEvenPerm N)ᵀ * oddEvenPerm N = 1 :=
  isPermutationMatrix_transpose_mul (isPermutationMatrix_oddEvenPerm N)

/-- Block-diagonal matrix $\mathrm{diag}(\mathbf{B}_0, \ldots, \mathbf{B}_{C-1}) \in
\mathbb{C}^{2C \times 2C}$ of $C$ blocks of size $2 \times 2$. -/
def blockDiagTwo (C : ℕ) (B : Fin C → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin (2 * C)) (Fin (2 * C)) ℂ :=
  Matrix.of fun i k ↦
    if i.val / 2 = k.val / 2 then
      B ⟨i.val / 2, by omega⟩ ⟨i.val % 2, by omega⟩ ⟨k.val % 2, by omega⟩
    else 0

theorem blockDiagTwo_def (C : ℕ) (B : Fin C → Matrix (Fin 2) (Fin 2) ℂ) :
    blockDiagTwo C B = Matrix.of fun i k ↦
      if i.val / 2 = k.val / 2 then
        B ⟨i.val / 2, by omega⟩ ⟨i.val % 2, by omega⟩ ⟨k.val % 2, by omega⟩
      else 0 := rfl

@[simp] theorem blockDiagTwo_apply (C : ℕ) (B : Fin C → Matrix (Fin 2) (Fin 2) ℂ)
    (i k : Fin (2 * C)) :
    blockDiagTwo C B i k =
      if i.val / 2 = k.val / 2 then
        B ⟨i.val / 2, by omega⟩ ⟨i.val % 2, by omega⟩ ⟨k.val % 2, by omega⟩
      else 0 := rfl

@[simp] theorem blockDiagTwo_mul (C : ℕ) (B₁ B₂ : Fin C → Matrix (Fin 2) (Fin 2) ℂ) :
    blockDiagTwo C B₁ * blockDiagTwo C B₂ = blockDiagTwo C (fun c ↦ B₁ c * B₂ c) := by
  ext i k; simp only [Matrix.mul_apply, blockDiagTwo_apply]
  by_cases hik : i.val / 2 = k.val / 2
  · simp only [hik, ↓reduceIte]
    let j0 : Fin (2 * C) := ⟨2 * (k.val / 2), by omega⟩
    let j1 : Fin (2 * C) := ⟨2 * (k.val / 2) + 1, by omega⟩
    rw [Fin.sum_univ_two, ← Finset.sum_subset (s₁ := {j0, j1}) (Finset.subset_univ _)]
    · rw [Finset.sum_pair]
      · have hj0d : j0.val / 2 = k.val / 2 := by dsimp [j0]; omega
        have hj0m : (⟨j0.val % 2, by omega⟩ : Fin 2) = 0 := by ext; dsimp [j0]; omega
        have hj1d : j1.val / 2 = k.val / 2 := by dsimp [j1]; omega
        have hj1m : (⟨j1.val % 2, by omega⟩ : Fin 2) = 1 := by ext; dsimp [j1]; omega
        simp [hj0d, hj0m, hj1d, hj1m]
      · intro hEq; have := congr_arg Fin.val hEq; dsimp [j0, j1] at this; omega
    · intro j _ hj; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      have hjd : j.val / 2 ≠ k.val / 2 := by
        intro hEq
        rcases (by omega : j.val = 2 * (k.val / 2) ∨ j.val = 2 * (k.val / 2) + 1) with h | h
        · exact hj.1 (Fin.ext h)
        · exact hj.2 (Fin.ext h)
      simp [hjd]
  · simp only [hik, ↓reduceIte]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hij : i.val / 2 = j.val / 2
    · have hjk : j.val / 2 ≠ k.val / 2 := fun h ↦ hik (hij.trans h); simp [hjk]
    · simp [hij]

@[simp] theorem blockDiagTwo_conjTranspose (C : ℕ) (B : Fin C → Matrix (Fin 2) (Fin 2) ℂ) :
    (blockDiagTwo C B)ᴴ = blockDiagTwo C (fun c ↦ (B c)ᴴ) := by
  ext i k; simp only [conjTranspose_apply, blockDiagTwo_apply, eq_comm (a := k.val / 2)]
  split_ifs with h <;> simp [h]

/-! ### Section III: Matched Networks, Primitive Components, Interconnections & Layered Form -/

/-- A $2N$-port scattering matrix $\mathbf{S}$ is matched if $\mathbf{S}_{11} = \mathbf{0}_N$
and $\mathbf{S}_{22} = \mathbf{0}_N$. -/
def IsMatchedScattering {N : ℕ} (S : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) : Prop :=
  S.toBlocks₁₁ = 0 ∧ S.toBlocks₂₂ = 0

theorem isMatchedScattering_iff {N : ℕ} (S : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) :
    IsMatchedScattering S ↔ S.toBlocks₁₁ = 0 ∧ S.toBlocks₂₂ = 0 := Iff.rfl

/-- The transmission scattering matrix $\bar{\mathbf{S}} = \mathbf{S}_{21} \in \mathbb{C}^{N
\times N}$ of a $2N$-port network. -/
def transmissionMatrix {N : ℕ} (S : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℂ := S.toBlocks₂₁

theorem transmissionMatrix_def {N : ℕ} (S : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) :
    transmissionMatrix S = S.toBlocks₂₁ := rfl

/-- The $2N \times 2N$ scattering matrix $\begin{bmatrix} \mathbf{0}_N & \bar{\mathbf{S}}^T \\
\bar{\mathbf{S}} & \mathbf{0}_N \end{bmatrix}$ of a matched reciprocal $2N$-port network. -/
def matchedReciprocalScattering {N : ℕ} (Sbar : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ := Matrix.fromBlocks 0 Sbarᵀ Sbar 0

theorem matchedReciprocalScattering_def {N : ℕ} (Sbar : Matrix (Fin N) (Fin N) ℂ) :
    matchedReciprocalScattering Sbar = Matrix.fromBlocks 0 Sbarᵀ Sbar 0 := rfl

@[simp] theorem isMatchedScattering_matchedReciprocalScattering {N : ℕ}
    (Sbar : Matrix (Fin N) (Fin N) ℂ) :
    IsMatchedScattering (matchedReciprocalScattering Sbar) := ⟨rfl, rfl⟩

@[simp] theorem transmissionMatrix_matchedReciprocalScattering {N : ℕ}
    (Sbar : Matrix (Fin N) (Fin N) ℂ) :
    transmissionMatrix (matchedReciprocalScattering Sbar) = Sbar := rfl

@[simp] theorem matchedReciprocalScattering_transpose {N : ℕ}
    (Sbar : Matrix (Fin N) (Fin N) ℂ) :
    (matchedReciprocalScattering Sbar)ᵀ = matchedReciprocalScattering Sbar := by
  simp [matchedReciprocalScattering, fromBlocks_transpose]

/-- The $2 \times 2$ transmission scattering matrix $\frac{1}{\sqrt{2}} \begin{bmatrix} j & 1
\\ 1 & j \end{bmatrix}$ of a hybrid coupler. -/
noncomputable def hybridCouplerTransmission : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / Real.sqrt 2 : ℂ) • ![![Complex.I, 1], ![1, Complex.I]]

theorem hybridCouplerTransmission_def :
    hybridCouplerTransmission = (1 / Real.sqrt 2 : ℂ) • ![![Complex.I, 1], ![1, Complex.I]] := rfl

@[simp] theorem hybridCouplerTransmission_apply (i k : Fin 2) :
    hybridCouplerTransmission i k =
      (1 / Real.sqrt 2 : ℂ) * (![![Complex.I, 1], ![1, Complex.I]] i k) := rfl

/-- The $4 \times 4$ scattering matrix of a hybrid coupler partitioned into $2 \times 2$ blocks. -/
noncomputable def hybridCouplerScattering : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  Matrix.fromBlocks 0 hybridCouplerTransmissionᵀ hybridCouplerTransmission 0

theorem hybridCouplerScattering_def :
    hybridCouplerScattering =
      Matrix.fromBlocks 0 hybridCouplerTransmissionᵀ hybridCouplerTransmission 0 := rfl

theorem hybridCouplerScattering_eq_matchedReciprocal :
    hybridCouplerScattering = matchedReciprocalScattering hybridCouplerTransmission := rfl

/-- The $1 \times 1$ transmission scattering matrix $[e^{j\theta}]$ of a phase shifter. -/
noncomputable def phaseShifterTransmission (θ : ℝ) : Matrix (Fin 1) (Fin 1) ℂ :=
  Matrix.of fun _ _ ↦ Complex.exp (Complex.I * θ)

theorem phaseShifterTransmission_def (θ : ℝ) :
    phaseShifterTransmission θ = Matrix.of fun _ _ ↦ Complex.exp (Complex.I * θ) := rfl

@[simp] theorem phaseShifterTransmission_apply (θ : ℝ) (i k : Fin 1) :
    phaseShifterTransmission θ i k = Complex.exp (Complex.I * θ) := rfl

/-- The $2 \times 2$ scattering matrix of a phase shifter with phase shift $\theta$. -/
noncomputable def phaseShifterScattering (θ : ℝ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ :=
  Matrix.fromBlocks 0 (phaseShifterTransmission θ)ᵀ (phaseShifterTransmission θ) 0

theorem phaseShifterScattering_def (θ : ℝ) :
    phaseShifterScattering θ =
      Matrix.fromBlocks 0 (phaseShifterTransmission θ)ᵀ (phaseShifterTransmission θ) 0 := rfl

theorem phaseShifterScattering_eq_matchedReciprocal (θ : ℝ) :
    phaseShifterScattering θ = matchedReciprocalScattering (phaseShifterTransmission θ) := rfl

/-- The $1 \times 1$ transmission scattering matrix $[1]$ of an ideal 2-port interconnection. -/
def interconnectionTransmission : Matrix (Fin 1) (Fin 1) ℂ := 1

theorem interconnectionTransmission_def :
    interconnectionTransmission = (1 : Matrix (Fin 1) (Fin 1) ℂ) := rfl

/-- The $2 \times 2$ scattering matrix of a 2-port interconnection. -/
def interconnectionScattering : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ :=
  Matrix.fromBlocks 0 1 1 0

theorem interconnectionScattering_def :
    interconnectionScattering = Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℂ) 1 1 0 := rfl

/-- The $2N \times 2N$ scattering matrix of a $2N$-port permutation network with matrix
$\mathbf{P}$. -/
def permNetworkScattering {N : ℕ} (P : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ := Matrix.fromBlocks 0 Pᵀ P 0

theorem permNetworkScattering_def {N : ℕ} (P : Matrix (Fin N) (Fin N) ℂ) :
    permNetworkScattering P = Matrix.fromBlocks 0 Pᵀ P 0 := rfl

theorem permNetworkScattering_eq_matchedReciprocal {N : ℕ} (P : Matrix (Fin N) (Fin N) ℂ) :
    permNetworkScattering P = matchedReciprocalScattering P := rfl

/-- Illustrative $4 \times 4$ cyclic permutation matrix $\mathbf{P}$. -/
def examplePermMatrix4 : Matrix (Fin 4) (Fin 4) ℂ :=
  ![![0, 0, 0, 1], ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0]]

theorem examplePermMatrix4_def :
    examplePermMatrix4 = ![![0, 0, 0, 1], ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0]] := rfl

/-- Scattering matrix $\mathbf{S} \in \mathbb{C}^{2N \times 2N}$ of the series interconnection
of two $2N$-port networks $\mathbf{Q}$ and $\mathbf{R}$. -/
noncomputable def seriesScattering {N : ℕ} (Q R : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ :=
  Matrix.fromBlocks
    (Q.toBlocks₁₁ +
      Q.toBlocks₁₂ * (1 - R.toBlocks₁₁ * Q.toBlocks₂₂)⁻¹ * R.toBlocks₁₁ * Q.toBlocks₂₁)
    (Q.toBlocks₁₂ * (1 - R.toBlocks₁₁ * Q.toBlocks₂₂)⁻¹ * R.toBlocks₁₂)
    (R.toBlocks₂₁ * (1 - Q.toBlocks₂₂ * R.toBlocks₁₁)⁻¹ * Q.toBlocks₂₁)
    (R.toBlocks₂₂ +
      R.toBlocks₂₁ * (1 - Q.toBlocks₂₂ * R.toBlocks₁₁)⁻¹ * Q.toBlocks₂₂ * R.toBlocks₁₂)

theorem seriesScattering_def {N : ℕ} (Q R : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) :
    seriesScattering Q R = Matrix.fromBlocks
      (Q.toBlocks₁₁ +
        Q.toBlocks₁₂ * (1 - R.toBlocks₁₁ * Q.toBlocks₂₂)⁻¹ * R.toBlocks₁₁ * Q.toBlocks₂₁)
      (Q.toBlocks₁₂ * (1 - R.toBlocks₁₁ * Q.toBlocks₂₂)⁻¹ * R.toBlocks₁₂)
      (R.toBlocks₂₁ * (1 - Q.toBlocks₂₂ * R.toBlocks₁₁)⁻¹ * Q.toBlocks₂₁)
      (R.toBlocks₂₂ +
        R.toBlocks₂₁ * (1 - Q.toBlocks₂₂ * R.toBlocks₁₁)⁻¹ * Q.toBlocks₂₂ * R.toBlocks₁₂) := rfl

/-- Parallel interconnection scattering matrix $\mathbf{S} \in \mathbb{C}^{(2N+2M) \times
(2N+2M)}$ with blocks $\mathbf{S}_{XY} = \mathrm{diag}(\mathbf{Q}_{XY}, \mathbf{R}_{XY})$. -/
def parallelScattering {N M : ℕ} (Q : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ)
    (R : Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) ℂ) :
    Matrix (Fin (N + M) ⊕ Fin (N + M)) (Fin (N + M) ⊕ Fin (N + M)) ℂ :=
  Matrix.fromBlocks
    (diagBlock Q.toBlocks₁₁ R.toBlocks₁₁) (diagBlock Q.toBlocks₁₂ R.toBlocks₁₂)
    (diagBlock Q.toBlocks₂₁ R.toBlocks₂₁) (diagBlock Q.toBlocks₂₂ R.toBlocks₂₂)

theorem parallelScattering_def {N M : ℕ} (Q : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ)
    (R : Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) ℂ) :
    parallelScattering Q R = Matrix.fromBlocks
      (diagBlock Q.toBlocks₁₁ R.toBlocks₁₁) (diagBlock Q.toBlocks₁₂ R.toBlocks₁₂)
      (diagBlock Q.toBlocks₂₁ R.toBlocks₂₁) (diagBlock Q.toBlocks₂₂ R.toBlocks₂₂) := rfl

/-- Coupler-phase $2 \times 2$ block $\mathbf{D}_{\ell, c}$ with free phases
$\theta_{11}, \theta_{12}, \theta_{21}$ and $\theta_{22} = \pi - \theta_{11} + \theta_{12} +
\theta_{21}$. -/
noncomputable def couplerPhaseBlock (θ₁₁ θ₁₂ θ₂₁ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / Real.sqrt 2 : ℂ) • ![![Complex.exp (Complex.I * θ₁₁), Complex.exp (Complex.I * θ₁₂)],
    ![Complex.exp (Complex.I * θ₂₁), Complex.exp (Complex.I * (Real.pi - θ₁₁ + θ₁₂ + θ₂₁ : ℝ))]]

theorem couplerPhaseBlock_def (θ₁₁ θ₁₂ θ₂₁ : ℝ) :
    couplerPhaseBlock θ₁₁ θ₁₂ θ₂₁ =
      (1 / Real.sqrt 2 : ℂ) • ![![Complex.exp (Complex.I * θ₁₁), Complex.exp (Complex.I * θ₁₂)],
        ![Complex.exp (Complex.I * θ₂₁),
          Complex.exp (Complex.I * (Real.pi - θ₁₁ + θ₁₂ + θ₂₁ : ℝ))]] := rfl

@[simp] theorem couplerPhaseBlock_apply (θ₁₁ θ₁₂ θ₂₁ : ℝ) (i k : Fin 2) :
    couplerPhaseBlock θ₁₁ θ₁₂ θ₂₁ i k =
      (1 / Real.sqrt 2 : ℂ) *
        (![![Complex.exp (Complex.I * θ₁₁), Complex.exp (Complex.I * θ₁₂)],
          ![Complex.exp (Complex.I * θ₂₁),
            Complex.exp (Complex.I * (Real.pi - θ₁₁ + θ₁₂ + θ₂₁ : ℝ))]] i k) := rfl

/-- Diagonal phase-shifter matrix $\mathrm{diag}(e^{j\theta_1}, \ldots, e^{j\theta_S})$. -/
noncomputable def phaseShiftDiag (S : ℕ) (θ : Fin S → ℝ) : Matrix (Fin S) (Fin S) ℂ :=
  Matrix.diagonal fun s ↦ Complex.exp (Complex.I * θ s)

theorem phaseShiftDiag_def (S : ℕ) (θ : Fin S → ℝ) :
    phaseShiftDiag S θ = Matrix.diagonal fun s ↦ Complex.exp (Complex.I * θ s) := rfl

@[simp] theorem phaseShiftDiag_apply (S : ℕ) (θ : Fin S → ℝ) (i k : Fin S) :
    phaseShiftDiag S θ i k = if i = k then Complex.exp (Complex.I * θ i) else 0 := by
  simp [phaseShiftDiag, Matrix.diagonal_apply]

/-- Layer block-diagonal matrix $\mathbf{D}_\ell \in \mathbb{C}^{N \times N}$ ($2C + S = N$)
with $C$ blocks of size $2 \times 2$ and $S$ scalar phase shifts. -/
noncomputable def layerBlockDiag {N : ℕ} (C S : ℕ) (h : 2 * C + S = N)
    (θ₁₁ θ₁₂ θ₂₁ : Fin C → ℝ) (θ : Fin S → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  castDim h (diagBlock (blockDiagTwo C (fun c ↦ couplerPhaseBlock (θ₁₁ c) (θ₁₂ c) (θ₂₁ c)))
    (phaseShiftDiag S θ))

theorem layerBlockDiag_def {N : ℕ} (C S : ℕ) (h : 2 * C + S = N)
    (θ₁₁ θ₁₂ θ₂₁ : Fin C → ℝ) (θ : Fin S → ℝ) :
    layerBlockDiag C S h θ₁₁ θ₁₂ θ₂₁ θ =
      castDim h (diagBlock (blockDiagTwo C (fun c ↦ couplerPhaseBlock (θ₁₁ c) (θ₁₂ c) (θ₂₁ c)))
        (phaseShiftDiag S θ)) := rfl

/-- Predicate characterizing an $N \times N$ `layerBlockDiag` matrix with phases in
$[0, 2\pi)$. -/
def IsLayerBlockDiag {N : ℕ} (D : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  ∃ (C S : ℕ) (h : 2 * C + S = N) (θ₁₁ θ₁₂ θ₂₁ : Fin C → ℝ) (θ : Fin S → ℝ),
    (∀ c, θ₁₁ c ∈ Set.Ico 0 (2 * Real.pi) ∧ θ₁₂ c ∈ Set.Ico 0 (2 * Real.pi) ∧
      θ₂₁ c ∈ Set.Ico 0 (2 * Real.pi)) ∧
    (∀ s, θ s ∈ Set.Ico 0 (2 * Real.pi)) ∧
    D = layerBlockDiag C S h θ₁₁ θ₁₂ θ₂₁ θ

theorem isLayerBlockDiag_iff {N : ℕ} (D : Matrix (Fin N) (Fin N) ℂ) :
    IsLayerBlockDiag D ↔
      ∃ (C S : ℕ) (h : 2 * C + S = N) (θ₁₁ θ₁₂ θ₂₁ : Fin C → ℝ) (θ : Fin S → ℝ),
        (∀ c, θ₁₁ c ∈ Set.Ico 0 (2 * Real.pi) ∧ θ₁₂ c ∈ Set.Ico 0 (2 * Real.pi) ∧
          θ₂₁ c ∈ Set.Ico 0 (2 * Real.pi)) ∧
        (∀ s, θ s ∈ Set.Ico 0 (2 * Real.pi)) ∧
        D = layerBlockDiag C S h θ₁₁ θ₁₂ θ₂₁ θ := Iff.rfl

/-- Reduction of a real angle $x \in \mathbb{R}$ modulo $2\pi$ into $[0, 2\pi)$. -/
noncomputable def angleModTwoPi (x : ℝ) : ℝ := x - 2 * Real.pi * ⌊x / (2 * Real.pi)⌋

theorem angleModTwoPi_def (x : ℝ) :
    angleModTwoPi x = x - 2 * Real.pi * ⌊x / (2 * Real.pi)⌋ := rfl

/-- Alternating product $\mathbf{P}_L\mathbf{D}_L\cdots\mathbf{P}_1\mathbf{D}_1\mathbf{P}_0$. -/
def alternatingLayerProd {N : ℕ} :
    (L : ℕ) → (P D : ℕ → Matrix (Fin N) (Fin N) ℂ) → Matrix (Fin N) (Fin N) ℂ
  | 0, P, _ => P 0
  | m + 1, P, D => P (m + 1) * D (m + 1) * alternatingLayerProd m P D

@[simp] theorem alternatingLayerProd_zero {N : ℕ} (P D : ℕ → Matrix (Fin N) (Fin N) ℂ) :
    alternatingLayerProd 0 P D = P 0 := rfl

@[simp] theorem alternatingLayerProd_succ {N : ℕ} (m : ℕ)
    (P D : ℕ → Matrix (Fin N) (Fin N) ℂ) :
    alternatingLayerProd (m + 1) P D = P (m + 1) * D (m + 1) * alternatingLayerProd m P D := rfl

@[simp] theorem alternatingLayerProd_one {N : ℕ} (P D : ℕ → Matrix (Fin N) (Fin N) ℂ) :
    alternatingLayerProd 1 P D = P 1 * D 1 * P 0 := rfl

/-- Layered coupler-phase decomposition $\bar{\mathbf{S}} = \mathbf{P}_L \mathbf{D}_L \cdots
\mathbf{P}_1 \mathbf{D}_1 \mathbf{P}_0$. -/
def HasCouplerPhaseDecomposition {N : ℕ} (Sbar : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  ∃ (L : ℕ) (P D : ℕ → Matrix (Fin N) (Fin N) ℂ),
    (∀ ℓ ≤ L, Matrix.IsPermutationMatrix (P ℓ)) ∧
    (∀ ℓ, 1 ≤ ℓ → ℓ ≤ L → IsLayerBlockDiag (D ℓ)) ∧
    Sbar = alternatingLayerProd L P D

theorem hasCouplerPhaseDecomposition_iff {N : ℕ} (Sbar : Matrix (Fin N) (Fin N) ℂ) :
    HasCouplerPhaseDecomposition Sbar ↔
      ∃ (L : ℕ) (P D : ℕ → Matrix (Fin N) (Fin N) ℂ),
        (∀ ℓ ≤ L, Matrix.IsPermutationMatrix (P ℓ)) ∧
        (∀ ℓ, 1 ≤ ℓ → ℓ ≤ L → IsLayerBlockDiag (D ℓ)) ∧
        Sbar = alternatingLayerProd L P D := Iff.rfl

/-- Inductive characterization of $2N$-port microwave networks implementable with hybrid couplers,
phase shifters, interconnections, and permutation networks connected in series and parallel. -/
inductive IsImplementableNetwork : ∀ {N : ℕ}, Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ → Prop
  | hybridCoupler : IsImplementableNetwork hybridCouplerScattering
  | phaseShifter (θ : ℝ) (hθ : θ ∈ Set.Ico 0 (2 * Real.pi)) :
      IsImplementableNetwork (phaseShifterScattering θ)
  | interconnection : IsImplementableNetwork interconnectionScattering
  | permNetwork {N : ℕ} (P : Matrix (Fin N) (Fin N) ℂ) (hP : Matrix.IsPermutationMatrix P) :
      IsImplementableNetwork (permNetworkScattering P)
  | series {N : ℕ} {Q R : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ}
      (hQ : IsImplementableNetwork Q) (hR : IsImplementableNetwork R) :
      IsImplementableNetwork (seriesScattering Q R)
  | parallel {N M : ℕ} {Q : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ}
      {R : Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) ℂ}
      (hQ : IsImplementableNetwork Q) (hR : IsImplementableNetwork R) :
      IsImplementableNetwork (parallelScattering Q R)

end Papers.arxiv_2603_24604
