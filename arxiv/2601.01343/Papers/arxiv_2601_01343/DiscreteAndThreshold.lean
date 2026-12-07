module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenjie Zhong, Zhipeng Li, Shangzhi Xu,
   Xiaohu Li, Luodan Zhang, Jianjun Yuan, "A Globally Convergent Variational Framework for Mode
   Number Detection via Spectral Cutting Curves", arXiv:2601.01343 (v3),
   https://arxiv.org/abs/2601.01343. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Nonparametric.KernelDensity
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Spatial Five-Point Discretization, Corollary 1 Repairs, and Gaussian KDE Mode Extraction

Formalizes the finite-difference matrix discretization and KDE postprocessing of
`arXiv:2601.01343v3`:

- **Section 3.1 & Supplementary Section 1** (`fdG1`–`fdG4`, `fdB`, `colHadamard`,
  `discretePaperMatrix`): five-point central-difference matrices, clamped boundary matrix `B`,
  column-vector Hadamard broadcasting associativity `(\ref{ode_equation})`.
- **Corollary 1 (`main.tex:276–278`) & structural repairs**:
  - Concrete singularity counterexample `discretePaperMatrix_four_singular` (`N = 4`,
    `α = ![1, 37/4, 5, 37/4, 1] > 0`, nonzero kernel vector `![0, 0, 1, 0, 0]`).
  - Repair 1 (`isUnit_discretePaperMatrix_const`): nonsingularity for constant `α > 0` (`N ≥ 4`)
    via discrete integration by parts factoring through `fdD2ᵀ * fdD2`.
  - Repair 2 (`posDef_divFormMatrix`, `isUnit_divFormMatrix`): symmetric divergence-form stencil
    `D₂ᵀ diag(2α) D₂ + Bᵀ B` is strictly positive definite (`Matrix.PosDef`) for all positive
    weights `α > 0` and all `N ≥ 2`.
- **Section 3.3 KDE Postprocessing** (`stdGaussianKernel`, `kdeDensity`,
  `exists_isMaxOn_kdeDensity`, `modeProtrusion`): standard Gaussian kernel density estimator
  via `ProbabilityTheory.gaussianPDFReal` and `ProbabilityTheory.parzenRosenblattKDE`, existence of
  the global threshold maximizer `t* = argmax φ(t)`, and positive mode protrusion extraction.

## Main declarations

* `Papers.arxiv_2601_01343.fdG1`..`fdG4`, `Papers.arxiv_2601_01343.fdB`,
  `Papers.arxiv_2601_01343.colHadamard`, `Papers.arxiv_2601_01343.discretePaperMatrix`:
  Section 3.1 finite-difference operators and Hadamard broadcasting.
* `Papers.arxiv_2601_01343.discretePaperMatrix_four_singular`,
  `Papers.arxiv_2601_01343.isUnit_discretePaperMatrix_const`,
  `Papers.arxiv_2601_01343.divFormMatrix`, `Papers.arxiv_2601_01343.posDef_divFormMatrix`:
  Corollary 1 counterexample and unconditional/constant-weight invertibility repairs.
* `Papers.arxiv_2601_01343.kdeDensity`,
  `Papers.arxiv_2601_01343.exists_isMaxOn_kdeDensity`,
  `Papers.arxiv_2601_01343.modeProtrusion`: Section 3.3 KDE threshold and mode isolation.

## Source correspondence

* `main.tex` (`arXiv:2601.01343v3`):
  * Eq. `(\ref{ode_equation})` (lines 202–207, 559–596): `colHadamard`, `colHadamard_mulVec`,
    `discretePaperMatrix`.
  * Corollary 1 (lines 276–278): `discretePaperMatrix_four_singular`,
    `isUnit_discretePaperMatrix_const`, `posDef_divFormMatrix`.
  * Section 3.3 (lines 621–631): `kdeDensity`, `exists_isMaxOn_kdeDensity`, `modeProtrusion`.
* `ex_supplement.tex`:
  * Section 1 (`\label{Matrices}`, lines 1–97): `fdG1`–`fdG4`, `fdB`.

## Formalization Notes

Documents and resolves the singularity discrepancy in Corollary 1 (`main.tex:276–278`,
`ex_supplement.tex:64–68`) at `N = 4` (`discretePaperMatrix_four_singular`), with both
constant-`α` (`isUnit_discretePaperMatrix_const`) and symmetric divergence-form
(`posDef_divFormMatrix`) repairs.
-/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Real Set Topology
open scoped Matrix Topology

namespace Papers.arxiv_2601_01343

/-! ### Five-point central difference matrices, Hadamard broadcasting, and boundary conditions -/

section FiniteDifference

/-- Stencil row placement of a 5-point stencil `w : Fin 5 → ℝ` at interior row `i : Fin (N - 3)`
aligned at columns `i, i + 1, i + 2, i + 3, i + 4` of `Fin (N + 1)`. -/
def fdRow (N : ℕ) (w : Fin 5 → ℝ) (i : Fin (N - 3)) (j : Fin (N + 1)) : ℝ :=
  if h : i.val ≤ j.val ∧ j.val < i.val + 5 then w ⟨j.val - i.val, by omega⟩ else 0

/-- Five-point central first-derivative matrix `G^{(1)} = A^{(1)} ∈ ℝ^{(N - 3) × (N + 1)}`
(`ex_supplement.tex:19-25`). -/
def fdG1 (N : ℕ) : Matrix (Fin (N - 3)) (Fin (N + 1)) ℝ :=
  Matrix.of fun i j ↦ (12 : ℝ)⁻¹ * fdRow N ![1, -8, 0, 8, -1] i j

/-- Five-point central second-derivative matrix `G^{(2)} = A^{(2)} ∈ ℝ^{(N - 3) × (N + 1)}`
(`ex_supplement.tex:28-34`). -/
def fdG2 (N : ℕ) : Matrix (Fin (N - 3)) (Fin (N + 1)) ℝ :=
  Matrix.of fun i j ↦ (12 : ℝ)⁻¹ * fdRow N ![-1, 16, -30, 16, -1] i j

/-- Five-point central third-derivative matrix `G^{(3)} = A^{(3)} ∈ ℝ^{(N - 3) × (N + 1)}`
(`ex_supplement.tex:37-43`). -/
def fdG3 (N : ℕ) : Matrix (Fin (N - 3)) (Fin (N + 1)) ℝ :=
  Matrix.of fun i j ↦ (2 : ℝ)⁻¹ * fdRow N ![-1, 2, 0, -2, 1] i j

/-- Five-point central fourth-derivative matrix `G^{(4)} = A^{(4)} ∈ ℝ^{(N - 3) × (N + 1)}`
(`ex_supplement.tex:46-52`). -/
def fdG4 (N : ℕ) : Matrix (Fin (N - 3)) (Fin (N + 1)) ℝ :=
  Matrix.of fun i j ↦ fdRow N ![1, -4, 6, -4, 1] i j

/-- Clamped boundary row matrix `B ∈ ℝ^{4 × (N + 1)}` (`ex_supplement.tex:56-61`):
rows enforce `g_0`, `g_N`, `g_1 - g_0`, and `g_N - g_{N-1}`. -/
def fdB (N : ℕ) : Matrix (Fin 4) (Fin (N + 1)) ℝ :=
  Matrix.of fun r j ↦
    match r with
    | 0 => if j.val = 0 then 1 else 0
    | 1 => if j.val = N then 1 else 0
    | 2 => (if j.val = 1 then 1 else 0) - (if j.val = 0 then 1 else 0)
    | 3 => (if j.val = N then 1 else 0) - (if j.val + 1 = N then 1 else 0)

/-- Three-point second-difference matrix `D₂ ∈ ℝ^{(N - 1) × (N + 1)}` with rows
`(D₂ g)_j = g_j - 2 g_{j+1} + g_{j+2}`. -/
def fdD2 (N : ℕ) : Matrix (Fin (N - 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun j k ↦
    (if k.val = j.val then (1 : ℝ) else 0) -
      2 * (if k.val = j.val + 1 then 1 else 0) +
      (if k.val = j.val + 2 then 1 else 0)

/-- Column-vector Hadamard broadcast `v ⊙ A := (Matrix.of fun i _ ↦ v i) ⊙ A`
(`main.tex:590`). -/
def colHadamard {m n : Type*} (v : m → ℝ) (A : Matrix m n ℝ) : Matrix m n ℝ :=
  (Matrix.of fun i _ ↦ v i) ⊙ A

/-- Defining entry formula for `colHadamard`. -/
@[simp]
theorem colHadamard_apply {m n : Type*} (v : m → ℝ) (A : Matrix m n ℝ) (i : m) (j : n) :
    colHadamard v A i j = v i * A i j :=
  rfl

/-- Associativity of column-vector Hadamard broadcasting with matrix-vector multiplication
`(\ref{ode_equation})` (`main.tex:592`): `((v ⊙ B) *ᵥ g)_i = v_i * (B *ᵥ g)_i`. -/
theorem colHadamard_mulVec {m n : Type*} [Fintype n] (v : m → ℝ) (B : Matrix m n ℝ)
    (g : n → ℝ) :
    colHadamard v B *ᵥ g = fun i ↦ v i * (B *ᵥ g) i := by
  ext i
  simp only [mulVec, dotProduct, colHadamard_apply, mul_assoc, ← Finset.mul_sum]

/-- Interior finite-difference block
`(2 A^{(2)} α) ⊙ G^{(2)} + (4 A^{(1)} α) ⊙ G^{(3)} + (2 α_interior) ⊙ G^{(4)}`
(`ex_supplement.tex:66`). -/
def discretePaperInterior (N : ℕ) (α : Fin (N + 1) → ℝ) :
    Matrix (Fin (N - 3)) (Fin (N + 1)) ℝ :=
  colHadamard (fun i ↦ 2 * (fdG2 N *ᵥ α) i) (fdG2 N) +
    colHadamard (fun i ↦ 4 * (fdG1 N *ᵥ α) i) (fdG3 N) +
    colHadamard (fun i : Fin (N - 3) ↦ 2 * α ⟨i.val + 2, by omega⟩) (fdG4 N)

/-- Block matrix stacking the `N - 3` interior rows above the 4 boundary rows `fdB N`. -/
def discretePaperBlock (N : ℕ) (α : Fin (N + 1) → ℝ) :
    Matrix (Fin (N - 3) ⊕ Fin 4) (Fin (N + 1)) ℝ :=
  Matrix.of (Sum.elim (discretePaperInterior N α) (fdB N))

/-- Square `(N + 1) × (N + 1)` linear system matrix of `ex_supplement.tex:65-68` for `3 ≤ N`. -/
def discretePaperMatrix (N : ℕ) (hN : 3 ≤ N) (α : Fin (N + 1) → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  (discretePaperBlock N α).submatrix ((finCongr (by omega : N + 1 = (N - 3) + 4)).trans
    finSumFinEquiv.symm) id

private lemma fdRow_mulVec_eq (N : ℕ) (w : Fin 5 → ℝ) (g : Fin (N + 1) → ℝ)
    (i : Fin (N - 3)) :
    (Matrix.of (fdRow N w) *ᵥ g) i =
      w 0 * g ⟨i.val, by omega⟩ + w 1 * g ⟨i.val + 1, by omega⟩ +
        w 2 * g ⟨i.val + 2, by omega⟩ + w 3 * g ⟨i.val + 3, by omega⟩ +
        w 4 * g ⟨i.val + 4, by omega⟩ := by
  have hi := i.isLt
  simp only [mulVec, dotProduct, Matrix.of_apply]
  let S : Finset (Fin (N + 1)) :=
    {⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩, ⟨i.val + 2, by omega⟩,
      ⟨i.val + 3, by omega⟩, ⟨i.val + 4, by omega⟩}
  have hsub : (∑ j : Fin (N + 1), fdRow N w i j * g j) = ∑ j ∈ S, fdRow N w i j * g j := by
    refine (Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ ?_).symm
    have hnot : ¬ (i.val ≤ j.val ∧ j.val < i.val + 5) := by
      intro ⟨hlo, hhi⟩
      apply hj
      simp only [S, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      omega
    simp [fdRow, hnot]
  rw [hsub]
  simp only [S]
  rw [Finset.sum_insert (by simp [Fin.ext_iff]),
    Finset.sum_insert (by simp [Fin.ext_iff]),
    Finset.sum_insert (by simp [Fin.ext_iff]),
    Finset.sum_insert (by simp [Fin.ext_iff]),
    Finset.sum_singleton]
  simp only [fdRow]
  have ha0 : i.val ≤ i.val ∧ i.val < i.val + 5 := by omega
  have ha1 : i.val ≤ i.val + 1 ∧ i.val + 1 < i.val + 5 := by omega
  have ha2 : i.val ≤ i.val + 2 ∧ i.val + 2 < i.val + 5 := by omega
  have ha3 : i.val ≤ i.val + 3 ∧ i.val + 3 < i.val + 5 := by omega
  have ha4 : i.val ≤ i.val + 4 ∧ i.val + 4 < i.val + 5 := by omega
  rw [dite_eq_left ha0, dite_eq_left ha1, dite_eq_left ha2, dite_eq_left ha3,
    dite_eq_left ha4]
  have k0 : (⟨i.val - i.val, by omega⟩ : Fin 5) = 0 := by ext; simp
  have k1 : (⟨i.val + 1 - i.val, by omega⟩ : Fin 5) = 1 := by ext; simp
  have k2 : (⟨i.val + 2 - i.val, by omega⟩ : Fin 5) = 2 := by ext; simp
  have k3 : (⟨i.val + 3 - i.val, by omega⟩ : Fin 5) = 3 := by ext; simp
  have k4 : (⟨i.val + 4 - i.val, by omega⟩ : Fin 5) = 4 := by ext; simp
  rw [k0, k1, k2, k3, k4]
  ring

private lemma fdG1_mulVec_const (N : ℕ) (c : ℝ) : fdG1 N *ᵥ (fun _ ↦ c) = 0 := by
  ext i
  have hrow : (fdG1 N *ᵥ fun _ ↦ c) i = (12 : ℝ)⁻¹ * (Matrix.of (fdRow N ![1, -8, 0, 8, -1]) *ᵥ
      fun _ ↦ c) i := by
    simp [fdG1, mulVec, dotProduct, mul_assoc, ← Finset.mul_sum]
  rw [hrow, fdRow_mulVec_eq]
  norm_num

private lemma fdG2_mulVec_const (N : ℕ) (c : ℝ) : fdG2 N *ᵥ (fun _ ↦ c) = 0 := by
  ext i
  have hrow : (fdG2 N *ᵥ fun _ ↦ c) i = (12 : ℝ)⁻¹ * (Matrix.of (fdRow N ![-1, 16, -30, 16, -1]) *ᵥ
      fun _ ↦ c) i := by
    simp [fdG2, mulVec, dotProduct, mul_assoc, ← Finset.mul_sum]
  rw [hrow, fdRow_mulVec_eq]
  norm_num
  ring

private lemma fdG4_mulVec_eq (N : ℕ) (g : Fin (N + 1) → ℝ) (i : Fin (N - 3)) :
    (fdG4 N *ᵥ g) i =
      g ⟨i.val, by omega⟩ - 4 * g ⟨i.val + 1, by omega⟩ + 6 * g ⟨i.val + 2, by omega⟩ -
        4 * g ⟨i.val + 3, by omega⟩ + g ⟨i.val + 4, by omega⟩ := by
  have hrow : fdG4 N *ᵥ g = Matrix.of (fdRow N ![1, -4, 6, -4, 1]) *ᵥ g := rfl
  rw [hrow, fdRow_mulVec_eq]
  norm_num
  ring

private lemma fdD2_mulVec_eq (N : ℕ) (g : Fin (N + 1) → ℝ) (j : Fin (N - 1)) :
    (fdD2 N *ᵥ g) j =
      g ⟨j.val, by omega⟩ - 2 * g ⟨j.val + 1, by omega⟩ + g ⟨j.val + 2, by omega⟩ := by
  simp only [mulVec, dotProduct, fdD2, Matrix.of_apply, add_mul, sub_mul, mul_assoc]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hs0 : (∑ k : Fin (N + 1), (if k.val = j.val then (1 : ℝ) else 0) * g k) =
      g ⟨j.val, by omega⟩ := by
    rw [Finset.sum_eq_single ⟨j.val, by omega⟩]
    · simp
    · intro k _ hk
      have hne : k.val ≠ j.val := fun h ↦ hk (Fin.ext h)
      simp [hne]
    · simp
  have hs1 : (∑ k : Fin (N + 1), 2 * ((if k.val = j.val + 1 then (1 : ℝ) else 0) * g k)) =
      2 * g ⟨j.val + 1, by omega⟩ := by
    rw [← Finset.mul_sum, Finset.sum_eq_single ⟨j.val + 1, by omega⟩]
    · simp
    · intro k _ hk
      have hne : k.val ≠ j.val + 1 := fun h ↦ hk (Fin.ext h)
      simp [hne]
    · simp
  have hs2 : (∑ k : Fin (N + 1), (if k.val = j.val + 2 then (1 : ℝ) else 0) * g k) =
      g ⟨j.val + 2, by omega⟩ := by
    rw [Finset.sum_eq_single ⟨j.val + 2, by omega⟩]
    · simp
    · intro k _ hk
      have hne : k.val ≠ j.val + 2 := fun h ↦ hk (Fin.ext h)
      simp [hne]
    · simp
  rw [hs0, hs1, hs2]

private lemma fdB_mulVec_eq {N : ℕ} (hN : 2 ≤ N) (g : Fin (N + 1) → ℝ) :
    (fdB N *ᵥ g) 0 = g ⟨0, by omega⟩ ∧
      (fdB N *ᵥ g) 1 = g ⟨N, by omega⟩ ∧
      (fdB N *ᵥ g) 2 = g ⟨1, by omega⟩ - g ⟨0, by omega⟩ ∧
      (fdB N *ᵥ g) 3 = g ⟨N, by omega⟩ - g ⟨N - 1, by omega⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [mulVec, dotProduct, fdB, Matrix.of_apply]
  · rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp
    · intro j _ hj
      have hne : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
      simp [hne]
    · simp
  · rw [Finset.sum_eq_single ⟨N, by omega⟩]
    · simp
    · intro j _ hj
      have hne : j.val ≠ N := fun h ↦ hj (Fin.ext h)
      simp [hne]
    · simp
  · simp only [sub_mul, Finset.sum_sub_distrib]
    have h1 : (∑ j : Fin (N + 1), (if j.val = 1 then (1 : ℝ) else 0) * g j) =
        g ⟨1, by omega⟩ := by
      rw [Finset.sum_eq_single ⟨1, by omega⟩]
      · simp
      · intro j _ hj
        have hne : j.val ≠ 1 := fun h ↦ hj (Fin.ext h)
        simp [hne]
      · simp
    have h0 : (∑ j : Fin (N + 1), (if j.val = 0 then (1 : ℝ) else 0) * g j) =
        g ⟨0, by omega⟩ := by
      rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · simp
      · intro j _ hj
        have hne : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
        simp [hne]
      · simp
    rw [h1, h0]
  · simp only [sub_mul, Finset.sum_sub_distrib]
    have hN' : (∑ j : Fin (N + 1), (if j.val = N then (1 : ℝ) else 0) * g j) =
        g ⟨N, by omega⟩ := by
      rw [Finset.sum_eq_single ⟨N, by omega⟩]
      · simp
      · intro j _ hj
        have hne : j.val ≠ N := fun h ↦ hj (Fin.ext h)
        simp [hne]
      · simp
    have hNm1 : (∑ j : Fin (N + 1), (if j.val + 1 = N then (1 : ℝ) else 0) * g j) =
        g ⟨N - 1, by omega⟩ := by
      rw [Finset.sum_eq_single ⟨N - 1, by omega⟩]
      · simp [(by omega : N - 1 + 1 = N)]
      · intro j _ hj
        have hne : j.val + 1 ≠ N := fun h ↦ hj (Fin.ext (by dsimp; omega))
        simp [hne]
      · simp
    rw [hN', hNm1]

private lemma eq_zero_of_fdD2_eq_zero_of_fdB_eq_zero {N : ℕ} (hN : 2 ≤ N) {g : Fin (N + 1) → ℝ}
    (hd2 : fdD2 N *ᵥ g = 0) (hb : fdB N *ᵥ g = 0) : g = 0 := by
  have hb' := fdB_mulVec_eq hN g
  rw [hb] at hb'
  have hg0 : g ⟨0, by omega⟩ = 0 := by simpa using hb'.1.symm
  have hg1 : g ⟨1, by omega⟩ = 0 := by
    have h2 : (0 : ℝ) = g ⟨1, by omega⟩ - g ⟨0, by omega⟩ := hb'.2.2.1
    linarith
  have hall : ∀ k ≤ N, ∀ hk : k < N + 1, g ⟨k, hk⟩ = 0 := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hkN hk
      rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hkpos
      · exact hg0
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hkpos) with rfl | hge2
        · exact hg1
        · obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j + 2 := ⟨k - 2, by omega⟩
          have hj : j < N - 1 := by omega
          have h0 := congrArg (fun f ↦ f ⟨j, hj⟩) hd2
          rw [fdD2_mulVec_eq, Pi.zero_apply] at h0
          have ih0 := ih j (by omega) (by omega) (by omega)
          have ih1 := ih (j + 1) (by omega) (by omega) (by omega)
          linarith
  ext k
  exact hall k.val (by omega) k.isLt

/-! ### Corollary 1 counterexample (`N = 4`) and two algebraic repairs -/

/-- **Erratum 2 (Corollary 1 counterexample at `N = 4`, `main.tex:276–278`,
`ex_supplement.tex:65–69`)**: for `N = 4` and strictly positive weight vector
`α = ![1, 37 / 4, 5, 37 / 4, 1]`, the discrete system matrix `discretePaperMatrix 4 _ α` has
nonzero vector `![0, 0, 1, 0, 0]` in its kernel, hence is singular (`¬ IsUnit` and `det = 0`). -/
theorem discretePaperMatrix_four_singular :
    let α : Fin 5 → ℝ := ![1, 37 / 4, 5, 37 / 4, 1]
    (∀ i, 0 < α i) ∧
      ∃ g : Fin 5 → ℝ, g ≠ 0 ∧ discretePaperMatrix 4 (by decide) α *ᵥ g = 0 ∧
        ¬ IsUnit (discretePaperMatrix 4 (by decide) α) := by
  intro α
  have hmul : discretePaperMatrix 4 (by decide) α *ᵥ ![0, 0, 1, 0, 0] = 0 := by
    ext i
    change (discretePaperBlock 4 α *ᵥ ![0, 0, 1, 0, 0])
        (((finCongr (by decide : 4 + 1 = (4 - 3) + 4)).trans finSumFinEquiv.symm) i) = 0
    fin_cases i
    · change (discretePaperBlock 4 α *ᵥ ![0, 0, 1, 0, 0]) (Sum.inl 0) = 0
      have hg2 : (fdG2 4 *ᵥ α) 0 = 12 := by
        have h0 : fdG2 4 *ᵥ α =
            fun idx ↦ (12 : ℝ)⁻¹ * (Matrix.of (fdRow 4 ![-1, 16, -30, 16, -1]) *ᵥ α) idx := by
          ext idx
          simp [fdG2, mulVec, dotProduct, mul_assoc, ← Finset.mul_sum]
        rw [h0]
        dsimp only
        rw [fdRow_mulVec_eq]
        norm_num [α]
      have hg3 : (fdG3 4 *ᵥ ![0, 0, 1, 0, 0]) 0 = 0 := by
        have h0 : fdG3 4 *ᵥ ![0, 0, 1, 0, 0] =
            fun idx ↦ (2 : ℝ)⁻¹ * (Matrix.of (fdRow 4 ![-1, 2, 0, -2, 1]) *ᵥ
              ![0, 0, 1, 0, 0]) idx := by
          ext idx
          simp [fdG3, mulVec, dotProduct, mul_assoc, ← Finset.mul_sum]
        rw [h0]
        dsimp only
        rw [fdRow_mulVec_eq]
        norm_num
      have hrow : (discretePaperBlock 4 α *ᵥ ![0, 0, 1, 0, 0]) (Sum.inl 0) =
          (discretePaperInterior 4 α *ᵥ ![0, 0, 1, 0, 0]) 0 := rfl
      rw [hrow]
      simp only [discretePaperInterior, add_mulVec, colHadamard_mulVec, Pi.add_apply, hg2, hg3]
      have hg2v : (fdG2 4 *ᵥ ![0, 0, 1, 0, 0]) 0 = -30 / 12 := by
        have h0 : fdG2 4 *ᵥ ![0, 0, 1, 0, 0] =
            fun idx ↦ (12 : ℝ)⁻¹ * (Matrix.of (fdRow 4 ![-1, 16, -30, 16, -1]) *ᵥ
              ![0, 0, 1, 0, 0]) idx := by
          ext idx
          simp [fdG2, mulVec, dotProduct, mul_assoc, ← Finset.mul_sum]
        rw [h0]
        dsimp only
        rw [fdRow_mulVec_eq]
        norm_num
      have hg4v : (fdG4 4 *ᵥ ![0, 0, 1, 0, 0]) 0 = 6 := by
        rw [fdG4_mulVec_eq]
        norm_num
      rw [hg2v, hg4v]
      norm_num [α]
    · change (fdB 4 *ᵥ ![0, 0, 1, 0, 0]) 0 = 0
      simp [fdB, mulVec, dotProduct]
    · change (fdB 4 *ᵥ ![0, 0, 1, 0, 0]) 1 = 0
      simp [fdB, mulVec, dotProduct, Fin.sum_univ_five]
    · change (fdB 4 *ᵥ ![0, 0, 1, 0, 0]) 2 = 0
      simp [fdB, mulVec, dotProduct, Fin.sum_univ_five]
    · change (fdB 4 *ᵥ ![0, 0, 1, 0, 0]) 3 = 0
      simp [fdB, mulVec, dotProduct, Fin.sum_univ_five]
  refine ⟨fun i ↦ by fin_cases i <;> norm_num [α], ![0, 0, 1, 0, 0], ?_, hmul, ?_⟩
  · intro h
    have := congrArg (fun v ↦ v 2) h
    norm_num at this
  · intro hu
    have hinj := Matrix.mulVec_injective_of_isUnit hu
    have h0 : discretePaperMatrix 4 (by decide) α *ᵥ ![0, 0, 1, 0, 0] =
        discretePaperMatrix 4 (by decide) α *ᵥ 0 := by
      rw [mulVec_zero, hmul]
    have hvec := hinj h0
    have h2 := congrArg (fun v ↦ v 2) hvec
    norm_num at h2

/-- Smooth (`C^∞`) positive interpolant `αfn(x) = 5 + 96 (x - 1/2)^2 - 448 (x - 1/2)^4 ≥ 1` on
`[0, 1]` whose uniform grid samples `(αfn (i / 4))_{i=0}^4` reproduce the singular `N = 4` matrix
of `discretePaperMatrix_four_singular`. -/
theorem discretePaperMatrix_four_singular_interpolant :
    ∃ αfn : ℝ → ℝ,
      ContDiff ℝ ⊤ αfn ∧
      (∀ x ∈ Icc (0 : ℝ) 1, 1 ≤ αfn x) ∧
      (∀ i : Fin 5, αfn ((i.val : ℝ) / 4) = (![1, 37 / 4, 5, 37 / 4, 1] : Fin 5 → ℝ) i) ∧
      ¬ IsUnit (discretePaperMatrix 4 (by decide) fun i : Fin 5 ↦ αfn ((i.val : ℝ) / 4)) := by
  let αfn : ℝ → ℝ := fun x ↦ 5 + 96 * (x - 1 / 2) ^ 2 - 448 * (x - 1 / 2) ^ 4
  have hcd : ContDiff ℝ ⊤ αfn := by
    dsimp only [αfn]
    fun_prop
  have hge : ∀ x ∈ Icc (0 : ℝ) 1, 1 ≤ αfn x := by
    intro x hx
    let u : ℝ := (x - 1 / 2) ^ 2
    have hu0 : 0 ≤ u := sq_nonneg _
    have hu1 : 4 * u ≤ 1 := by
      dsimp only [u]
      have hx1 : -1 / 2 ≤ x - 1 / 2 := by linarith [hx.1]
      have hx2 : x - 1 / 2 ≤ 1 / 2 := by linarith [hx.2]
      nlinarith
    have hid : αfn x - 1 = 4 * (1 - 4 * u) * (1 + 28 * u) := by
      dsimp only [αfn, u]
      ring
    nlinarith [mul_nonneg (mul_nonneg zero_le_four (sub_nonneg.2 hu1))
      (by linarith : 0 ≤ 1 + 28 * u)]
  have hsamp : ∀ i : Fin 5,
      αfn ((i.val : ℝ) / 4) = (![1, 37 / 4, 5, 37 / 4, 1] : Fin 5 → ℝ) i := by
    intro i
    fin_cases i <;> norm_num [αfn]
  have hvec : (fun i : Fin 5 ↦ αfn ((i.val : ℝ) / 4)) = ![1, 37 / 4, 5, 37 / 4, 1] :=
    funext hsamp
  refine ⟨αfn, hcd, hge, hsamp, ?_⟩
  rw [hvec]
  obtain ⟨_, _, _, _, hns⟩ := discretePaperMatrix_four_singular
  exact hns

private lemma fdD2_transpose_mulVec_interior {N : ℕ} (g : Fin (N + 1) → ℝ) (i : Fin (N - 3)) :
    ((fdD2 N)ᵀ *ᵥ (fdD2 N *ᵥ g)) ⟨i.val + 2, by omega⟩ = (fdG4 N *ᵥ g) i := by
  have hi := i.isLt
  set d := fdD2 N *ᵥ g
  have hsum : ((fdD2 N)ᵀ *ᵥ d) ⟨i.val + 2, by omega⟩ =
      d ⟨i.val, by omega⟩ - 2 * d ⟨i.val + 1, by omega⟩ + d ⟨i.val + 2, by omega⟩ := by
    simp only [mulVec, dotProduct, Matrix.transpose_apply, fdD2, Matrix.of_apply,
      sub_mul, add_mul, mul_assoc]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have ha : (∑ j : Fin (N - 1), (if i.val + 2 = j.val then (1 : ℝ) else 0) * d j) =
        d ⟨i.val + 2, by omega⟩ := by
      rw [Finset.sum_eq_single ⟨i.val + 2, by omega⟩]
      · simp
      · intro j _ hj; simp [show i.val + 2 ≠ j.val from fun h ↦ hj (Fin.ext h.symm)]
      · simp
    have hb : (∑ j : Fin (N - 1), 2 * ((if i.val + 2 = j.val + 1 then (1 : ℝ) else 0) * d j)) =
        2 * d ⟨i.val + 1, by omega⟩ := by
      rw [← Finset.mul_sum, Finset.sum_eq_single ⟨i.val + 1, by omega⟩]
      · simp [(by omega : i.val + 2 = i.val + 1 + 1)]
      · intro j _ hj
        rw [ite_eq_right (fun h ↦ False.elim (hj (Fin.ext (by dsimp; omega)))), zero_mul]
      · simp
    have hc : (∑ j : Fin (N - 1), (if i.val + 2 = j.val + 2 then (1 : ℝ) else 0) * d j) =
        d ⟨i.val, by omega⟩ := by
      rw [Finset.sum_eq_single ⟨i.val, by omega⟩]
      · simp
      · intro j _ hj
        rw [ite_eq_right (fun h ↦ False.elim (hj (Fin.ext (by dsimp; omega)))), zero_mul]
      · simp
    rw [ha, hb, hc]
    ring
  rw [hsum]
  simp only [d, fdD2_mulVec_eq, fdG4_mulVec_eq]
  ring

/-- **Repair 1 of Corollary 1 (constant `α₀ > 0`, all `N ≥ 4`)**: when `α` is constant `α₀ > 0`,
`discretePaperMatrix N _ (fun _ ↦ α₀)` is invertible (`IsUnit`) for every `4 ≤ N`. -/
theorem isUnit_discretePaperMatrix_const {N : ℕ} (hN : 4 ≤ N) {α₀ : ℝ} (hα : 0 < α₀) :
    IsUnit (discretePaperMatrix N (by omega) (fun _ ↦ α₀)) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  suffices hker : ∀ g : Fin (N + 1) → ℝ,
      discretePaperMatrix N (by omega) (fun _ ↦ α₀) *ᵥ g = 0 → g = 0 from
    fun g₁ g₂ h ↦ sub_eq_zero.1 (hker (g₁ - g₂) (by rw [Matrix.mulVec_sub, h, sub_self]))
  intro g hg
  have hblk : discretePaperBlock N (fun _ ↦ α₀) *ᵥ g = 0 := by
    ext r
    have hsub := congrArg (fun v ↦ v ⟨(finSumFinEquiv r).val, by omega⟩) hg
    have hidx : ((finCongr (by omega : N + 1 = (N - 3) + 4)).trans finSumFinEquiv.symm)
        ⟨(finSumFinEquiv r).val, by omega⟩ = r := by
      apply finSumFinEquiv.injective
      ext
      simp
    change (discretePaperBlock N (fun _ ↦ α₀) *ᵥ g)
        (((finCongr (by omega : N + 1 = (N - 3) + 4)).trans finSumFinEquiv.symm)
          ⟨(finSumFinEquiv r).val, by omega⟩) = 0 at hsub
    rwa [hidx] at hsub
  have hg4 : fdG4 N *ᵥ g = 0 := by
    ext i
    have htop := congrArg (fun v ↦ v (Sum.inl i)) hblk
    have hrow : (discretePaperBlock N (fun _ ↦ α₀) *ᵥ g) (Sum.inl i) =
        (discretePaperInterior N (fun _ ↦ α₀) *ᵥ g) i := rfl
    rw [hrow, Pi.zero_apply] at htop
    simp only [discretePaperInterior, add_mulVec, colHadamard_mulVec, Pi.add_apply,
      fdG1_mulVec_const, fdG2_mulVec_const, Pi.zero_apply, mul_zero, zero_mul, add_zero,
      zero_add] at htop
    exact (mul_eq_zero.1 htop).resolve_left (mul_ne_zero two_ne_zero hα.ne')
  have hb : fdB N *ᵥ g = 0 := by
    ext r
    exact congrArg (fun v ↦ v (Sum.inr r)) hblk
  have hb' := fdB_mulVec_eq (by omega) g
  rw [hb] at hb'
  simp only [Pi.zero_apply] at hb'
  have hg0 : g ⟨0, by omega⟩ = 0 := hb'.1.symm
  have hg1 : g ⟨1, by omega⟩ = 0 := by linarith [hb'.2.2.1]
  have hgN : g ⟨N, by omega⟩ = 0 := hb'.2.1.symm
  have hgNm1 : g ⟨N - 1, by omega⟩ = 0 := by linarith [hb'.2.2.2]
  have hd2_sq : (fdD2 N *ᵥ g) ⬝ᵥ (fdD2 N *ᵥ g) = 0 := by
    have hibp : (fdD2 N *ᵥ g) ⬝ᵥ (fdD2 N *ᵥ g) = g ⬝ᵥ ((fdD2 N)ᵀ *ᵥ (fdD2 N *ᵥ g)) := by
      have h0 : g ⬝ᵥ ((fdD2 N)ᵀ *ᵥ (fdD2 N *ᵥ g)) = (fdD2 N *ᵥ g) ⬝ᵥ (fdD2 N *ᵥ g) := by
        rw [dotProduct_mulVec, vecMul_transpose]
      exact h0.symm
    rw [hibp, dotProduct]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk0 : k.val = 0
    · have hk : k = ⟨0, by omega⟩ := Fin.ext hk0
      rw [hk, hg0, zero_mul]
    · by_cases hk1 : k.val = 1
      · have hk : k = ⟨1, by omega⟩ := Fin.ext hk1
        rw [hk, hg1, zero_mul]
      · by_cases hkNm1 : k.val = N - 1
        · have hk : k = ⟨N - 1, by omega⟩ := Fin.ext hkNm1
          rw [hk, hgNm1, zero_mul]
        · by_cases hkN : k.val = N
          · have hk : k = ⟨N, by omega⟩ := Fin.ext hkN
            rw [hk, hgN, zero_mul]
          · set i : Fin (N - 3) := ⟨k.val - 2, by omega⟩
            have hk_eq : k = ⟨i.val + 2, by omega⟩ := Fin.ext (by simp only [i]; omega)
            rw [hk_eq, fdD2_transpose_mulVec_interior g i]
            have hi0 := congrArg (fun v ↦ v i) hg4
            simp only [Pi.zero_apply] at hi0
            rw [hi0, mul_zero]
  have hd2 : fdD2 N *ᵥ g = 0 := by
    ext j
    have hsum_nn : ∀ a ∈ (Finset.univ : Finset (Fin (N - 1))), 0 ≤ (fdD2 N *ᵥ g) a ^ 2 :=
      fun a _ ↦ sq_nonneg _
    have hdot : ∑ a : Fin (N - 1), (fdD2 N *ᵥ g) a ^ 2 = 0 := by
      simpa only [dotProduct, sq] using hd2_sq
    have hj := (Finset.sum_eq_zero_iff_of_nonneg hsum_nn).1 hdot j (Finset.mem_univ j)
    exact sq_eq_zero_iff.1 hj
  exact eq_zero_of_fdD2_eq_zero_of_fdB_eq_zero (by omega) hd2 hb

/-- Symmetric divergence-form 4th-order discretization `D₂ᵀ diag(2α) D₂ + Bᵀ B`
(`Repair 2` of Corollary 1, valid for arbitrary positive weights `α` and all `N ≥ 2`). -/
def divFormMatrix (N : ℕ) (α : Fin (N - 1) → ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  (fdD2 N)ᵀ * Matrix.diagonal (fun j ↦ 2 * α j) * fdD2 N + (fdB N)ᵀ * fdB N

/-- **Repair 2 of Corollary 1 (`divFormMatrix`)**: for every `2 ≤ N` and every strictly positive
weight vector `α : Fin (N - 1) → ℝ`, `divFormMatrix N α` is symmetric positive definite
(`Matrix.PosDef`), hence invertible (`IsUnit`) with strictly positive determinant. -/
theorem posDef_divFormMatrix {N : ℕ} (hN : 2 ≤ N) {α : Fin (N - 1) → ℝ} (hα : ∀ j, 0 < α j) :
    (divFormMatrix N α).PosDef := by
  have hsymm1 : ((fdD2 N)ᵀ * Matrix.diagonal (fun j ↦ 2 * α j) * fdD2 N).IsHermitian := by
    ext i j
    simp [Matrix.mul_apply, Matrix.diagonal, Matrix.conjTranspose_apply, mul_comm, mul_left_comm,
      mul_assoc]
  have hsymm2 : ((fdB N)ᵀ * fdB N).IsHermitian := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_conjTranspose_mul_self (fdB N)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (hsymm1.add hsymm2) fun g hg ↦ ?_
  simp only [star_trivial, divFormMatrix, Matrix.add_mulVec, dotProduct_add]
  have hquad1 : g ⬝ᵥ (((fdD2 N)ᵀ * Matrix.diagonal (fun j ↦ 2 * α j) * fdD2 N) *ᵥ g) =
      ∑ j : Fin (N - 1), 2 * α j * (fdD2 N *ᵥ g) j ^ 2 := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
      ← Matrix.mulVec_mulVec, dotProduct]
    simp only [mulVec, dotProduct, Matrix.diagonal_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single j (fun x _ hx ↦ by simp [hx.symm]) (by simp)]
    simp only [↓reduceIte]
    ring
  have hquad2 : g ⬝ᵥ (((fdB N)ᵀ * fdB N) *ᵥ g) = ∑ r : Fin 4, (fdB N *ᵥ g) r ^ 2 := by
    rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, dotProduct]
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hquad1, hquad2]
  have hnn1 : 0 ≤ ∑ j : Fin (N - 1), 2 * α j * (fdD2 N *ᵥ g) j ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (mul_nonneg zero_le_two (hα j).le) (sq_nonneg _)
  have hnn2 : 0 ≤ ∑ r : Fin 4, (fdB N *ᵥ g) r ^ 2 :=
    Finset.sum_nonneg fun r _ ↦ sq_nonneg _
  refine lt_of_le_of_ne (add_nonneg hnn1 hnn2) fun h0 ↦ ?_
  have h1z : ∑ j : Fin (N - 1), 2 * α j * (fdD2 N *ᵥ g) j ^ 2 = 0 := by linarith
  have h2z : ∑ r : Fin 4, (fdB N *ᵥ g) r ^ 2 = 0 := by linarith
  have hd2 : fdD2 N *ᵥ g = 0 := by
    ext j
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
      mul_nonneg (mul_nonneg zero_le_two (hα a).le) (sq_nonneg _)).1 h1z j (Finset.mem_univ j)
    have hsq := (mul_eq_zero.1 hterm).resolve_left (mul_ne_zero two_ne_zero (hα j).ne')
    exact sq_eq_zero_iff.1 hsq
  have hb : fdB N *ᵥ g = 0 := by
    ext r
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ sq_nonneg _).1 h2z r
      (Finset.mem_univ r)
    exact sq_eq_zero_iff.1 hterm
  exact hg (eq_zero_of_fdD2_eq_zero_of_fdB_eq_zero hN hd2 hb)

/-- Invertibility and positivity of the determinant of `divFormMatrix`. -/
theorem isUnit_divFormMatrix {N : ℕ} (hN : 2 ≤ N) {α : Fin (N - 1) → ℝ} (hα : ∀ j, 0 < α j) :
    IsUnit (divFormMatrix N α) ∧ 0 < (divFormMatrix N α).det :=
  let hpd := posDef_divFormMatrix hN hα
  ⟨hpd.isUnit, hpd.det_pos⟩

end FiniteDifference

/-! ### Gaussian KDE postprocessing (`Section 3.3`) and threshold peak existence -/

section KDEThreshold

/-- Standard unit-variance Gaussian kernel `gaussianPDFReal 0 1` (`main.tex:624–626`). -/
def stdGaussianKernel : ℝ → ℝ :=
  ProbabilityTheory.gaussianPDFReal 0 1

/-- Explicit formula for `stdGaussianKernel`. -/
theorem stdGaussianKernel_apply (u : ℝ) :
    stdGaussianKernel u = (√(2 * π))⁻¹ * rexp (-(u ^ 2 / 2)) := by
  simp only [stdGaussianKernel, ProbabilityTheory.gaussianPDFReal, NNReal.coe_one, mul_one,
    sub_zero]
  ring_nf

/-- Symmetry `stdGaussianKernel (-u) = stdGaussianKernel u`. -/
theorem stdGaussianKernel_neg (u : ℝ) : stdGaussianKernel (-u) = stdGaussianKernel u := by
  simp [stdGaussianKernel_apply]

/-- Positivity `0 < stdGaussianKernel u` everywhere. -/
theorem stdGaussianKernel_pos (u : ℝ) : 0 < stdGaussianKernel u :=
  ProbabilityTheory.gaussianPDFReal_pos 0 1 u one_ne_zero

/-- `stdGaussianKernel` is a `ProbabilityTheory.IsDensityKernel`. -/
theorem isDensityKernel_stdGaussian : ProbabilityTheory.IsDensityKernel stdGaussianKernel :=
  ⟨ProbabilityTheory.integrable_gaussianPDFReal 0 1,
    ProbabilityTheory.gaussianPDFReal_nonneg 0 1,
    ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 one_ne_zero⟩

/-- `stdGaussianKernel` is a second-order kernel (`ProbabilityTheory.IsSecondOrderKernel`). -/
theorem isSecondOrderKernel_stdGaussian :
    ProbabilityTheory.IsSecondOrderKernel stdGaussianKernel := by
  have heq1 : (fun u : ℝ ↦ u * stdGaussianKernel u) =
      fun u ↦ (√(2 * π))⁻¹ * (u * rexp (-(1 / 2 : ℝ) * u ^ 2)) := by
    ext u
    rw [stdGaussianKernel_apply]
    ring_nf
  have heq2 : (fun u : ℝ ↦ u ^ 2 * stdGaussianKernel u) =
      fun u ↦ (√(2 * π))⁻¹ * (u ^ (2 : ℝ) * rexp (-(1 / 2 : ℝ) * u ^ 2)) := by
    ext u
    rw [stdGaussianKernel_apply, Real.rpow_two]
    ring_nf
  have hK1 : Integrable (fun u ↦ u * stdGaussianKernel u) volume := by
    rw [heq1]
    exact (integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
  have hK2 : Integrable (fun u ↦ u ^ 2 * stdGaussianKernel u) volume := by
    rw [heq2]
    exact (integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (-1 : ℝ) < 2)).const_mul _
  exact ProbabilityTheory.isSecondOrderKernel_of_even stdGaussianKernel_neg
    isDensityKernel_stdGaussian.integrable isDensityKernel_stdGaussian.integral_eq_one hK1 hK2

/-- Parzen–Rosenblatt Gaussian KDE `φ(t) = (m h)⁻¹ ∑_{j=1}^m K((t - r_j)/h)` (`main.tex:624`). -/
def kdeDensity {m : ℕ} (h : ℝ) (r : Fin m → ℝ) (t : ℝ) : ℝ :=
  ProbabilityTheory.parzenRosenblattKDE stdGaussianKernel h r t

/-- Defining formula for `kdeDensity`. -/
theorem kdeDensity_def {m : ℕ} (h : ℝ) (r : Fin m → ℝ) (t : ℝ) :
    kdeDensity h r t =
      ((m : ℝ)⁻¹) * ∑ j : Fin m, h⁻¹ * stdGaussianKernel ((t - r j) / h) := by
  simp [kdeDensity, ProbabilityTheory.parzenRosenblattKDE_apply,
    ProbabilityTheory.scaledKernel_apply]

/-- Continuity of `kdeDensity h r` on `ℝ`. -/
theorem continuous_kdeDensity {m : ℕ} (h : ℝ) (r : Fin m → ℝ) : Continuous (kdeDensity h r) := by
  have hfn : kdeDensity h r =
      fun t ↦ ((m : ℝ)⁻¹) * ∑ j : Fin m,
        h⁻¹ * ((√(2 * π))⁻¹ * rexp (-(((t - r j) / h) ^ 2 / 2))) := by
    ext t
    rw [kdeDensity_def]
    simp_rw [stdGaussianKernel_apply]
  rw [hfn]
  fun_prop

/-- Positivity of `kdeDensity h r t` for nonempty samples (`0 < m`) and `0 < h`. -/
theorem kdeDensity_pos {m : ℕ} (hm : 0 < m) {h : ℝ} (hh : 0 < h) (r : Fin m → ℝ) (t : ℝ) :
    0 < kdeDensity h r t := by
  rw [kdeDensity_def]
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  refine mul_pos (inv_pos.2 (Nat.cast_pos.2 hm)) ?_
  exact Finset.sum_pos (fun j _ ↦ mul_pos (inv_pos.2 hh) (stdGaussianKernel_pos _))
    Finset.univ_nonempty

/-- Vanishing at infinity (`t → ±∞`): `Tendsto (kdeDensity h r) (cocompact ℝ) (𝓝 0)`. -/
theorem tendsto_kdeDensity_cocompact {m : ℕ} {h : ℝ} (hh : 0 < h) (r : Fin m → ℝ) :
    Tendsto (kdeDensity h r) (cocompact ℝ) (𝓝 0) := by
  have hterm : ∀ j : Fin m,
      Tendsto (fun t ↦ h⁻¹ * stdGaussianKernel ((t - r j) / h)) (cocompact ℝ) (𝓝 0) := by
    intro j
    have habs : Tendsto (fun t : ℝ ↦ |t - r j| / h) (cocompact ℝ) atTop := by
      have hlow : ∀ t : ℝ, (‖t‖ - |r j|) / h ≤ |t - r j| / h := fun t ↦ by
        refine div_le_div_of_nonneg_right ?_ hh.le
        rw [Real.norm_eq_abs]
        exact sub_le_iff_le_add.2 (by
          calc |t| = |(t - r j) + r j| := by ring_nf
            _ ≤ |t - r j| + |r j| := abs_add_le _ _)
      have hsub : Tendsto (fun t : ℝ ↦ (‖t‖ - |r j|) / h) (cocompact ℝ) atTop :=
        ((tendsto_norm_cocompact_atTop (E := ℝ)).atTop_add tendsto_const_nhds).atTop_div_const hh
      exact tendsto_atTop_mono hlow hsub
    have hsq : Tendsto (fun t : ℝ ↦ ((t - r j) / h) ^ 2 / 2) (cocompact ℝ) atTop := by
      have heq : (fun t : ℝ ↦ ((t - r j) / h) ^ 2 / 2) =
          fun t ↦ (|t - r j| / h) ^ 2 / 2 := by
        ext t
        rw [div_pow, div_pow, sq_abs]
      rw [heq]
      exact ((tendsto_pow_atTop two_ne_zero).comp habs).atTop_div_const zero_lt_two
    have hexp : Tendsto (fun t : ℝ ↦ h⁻¹ * ((√(2 * π))⁻¹ * rexp (-(((t - r j) / h) ^ 2 / 2))))
        (cocompact ℝ) (𝓝 (h⁻¹ * ((√(2 * π))⁻¹ * 0))) :=
      tendsto_const_nhds.mul
        (tendsto_const_nhds.mul (tendsto_exp_atBot.comp (Filter.tendsto_neg_atBot_iff.2 hsq)))
    have hfn : (fun t ↦ h⁻¹ * stdGaussianKernel ((t - r j) / h)) =
        fun t ↦ h⁻¹ * ((√(2 * π))⁻¹ * rexp (-(((t - r j) / h) ^ 2 / 2))) := by
      ext t
      rw [stdGaussianKernel_apply]
    rw [hfn]
    simpa only [mul_zero] using hexp
  have hfn : kdeDensity h r =
      fun t ↦ ((m : ℝ)⁻¹) * ∑ j : Fin m, h⁻¹ * stdGaussianKernel ((t - r j) / h) :=
    funext (kdeDensity_def h r)
  rw [hfn]
  have hsum : ∀ s : Finset (Fin m),
      Tendsto (fun t ↦ ∑ j ∈ s, h⁻¹ * stdGaussianKernel ((t - r j) / h)) (cocompact ℝ) (𝓝 0) := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert a s has ih =>
      simp_rw [Finset.sum_insert has]
      simpa only [zero_add] using (hterm a).add ih
  simpa only [mul_zero] using tendsto_const_nhds.mul (hsum Finset.univ)

/-- Existence of a global maximizer `t* = argmax_t φ(t)` of the KDE threshold density
(`main.tex:628`). -/
theorem exists_isMaxOn_kdeDensity {m : ℕ} (hm : 0 < m) {h : ℝ} (hh : 0 < h) (r : Fin m → ℝ) :
    ∃ tStar : ℝ, IsMaxOn (kdeDensity h r) univ tStar := by
  let t0 : ℝ := r ⟨0, hm⟩
  have hpos : 0 < kdeDensity h r t0 := kdeDensity_pos hm hh r t0
  have hev := (tendsto_kdeDensity_cocompact hh r).eventually (Iio_mem_nhds hpos)
  obtain ⟨K, hKcpt, hK⟩ := Filter.mem_cocompact.1 hev
  let C : Set ℝ := K ∪ {t0}
  have hCcpt : IsCompact C := hKcpt.union isCompact_singleton
  have hCne : C.Nonempty := ⟨t0, Or.inr rfl⟩
  obtain ⟨tStar, htStarC, hmaxC⟩ :=
    hCcpt.exists_isMaxOn hCne (continuous_kdeDensity h r).continuousOn
  refine ⟨tStar, fun t _ ↦ ?_⟩
  by_cases htC : t ∈ C
  · exact hmaxC htC
  · have htK : t ∉ K := fun hk ↦ htC (Or.inl hk)
    have hlt : kdeDensity h r t < kdeDensity h r t0 := hK htK
    exact hlt.le.trans (hmaxC (Or.inr rfl))

/-- Isolated spectral mode protrusion above the denoised baseline `f - g - t*` (`main.tex:630`):
`x ↦ max (f x - g x - tStar) 0`. -/
def modeProtrusion (f g : ℝ → ℝ) (tStar x : ℝ) : ℝ :=
  max (f x - g x - tStar) 0

/-- Active mode frequency support `{x | tStar < f x - g x}` (`main.tex:630`). -/
def modeSupport (f g : ℝ → ℝ) (tStar : ℝ) : Set ℝ :=
  {x | tStar < f x - g x}

/-- Positivity characterization: `0 < modeProtrusion f g tStar x ↔ x ∈ modeSupport f g tStar`. -/
@[simp, grind =]
theorem modeProtrusion_pos_iff (f g : ℝ → ℝ) (tStar x : ℝ) :
    0 < modeProtrusion f g tStar x ↔ x ∈ modeSupport f g tStar := by
  simp [modeProtrusion, modeSupport, sub_pos]

end KDEThreshold

end Papers.arxiv_2601_01343
