module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Gootzen and Michelle S. Chong,
   "Secure estimator design for Lur'e-type systems with nonuniformly and synchronously sampled
   measurements under attacks [extended version]", arXiv:2604.23217 (v1),
   https://arxiv.org/abs/2604.23217. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md. -/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Lp.Matrix
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

import PaperLib.Analysis.Matrix.HermitianInverse
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Strict Block Schur Complements, Block Matrices, and Convex Perturbation Bounds

This module provides block-matrix Schur complement reductions and perturbed convex-combination
eigenvalue bounds supporting the LMI and Lyapunov-Krasovskii analysis of Gootzen and Chong
(2026), *"Secure estimator design for Lur'e-type systems with nonuniformly and synchronously
sampled measurements under attacks [extended version]"* (`arXiv:2604.23217v1`), building directly
on `Matrix.IsHermitian.minEigenvalue`, `Matrix.IsHermitian.maxEigenvalue`
(`PaperLib.Analysis.Matrix.HermitianInverse`), and `Matrix.Norms.L2Operator` (`‖M‖` from
`Mathlib.Analysis.CStarAlgebra.Matrix`):

- **Strict `Matrix.PosDef` block Schur complement equivalences**:
  `Papers.«arxiv-2604.23217».posDef_fromBlocks₂₂_iff`,
  `Papers.«arxiv-2604.23217».posDef_fromBlocks₁₁_iff`.
- **Block-matrix lifting**: `Papers.«arxiv-2604.23217».blockMat` on `Fin k × ι`,
  product-splitting equivalence `Papers.«arxiv-2604.23217».finSuccProdEquiv`, block Schur
  complement equivalences `Papers.«arxiv-2604.23217».blockMat_schur_posSemidef_iff` and
  `Papers.«arxiv-2604.23217».blockMat_schur_posDef_iff`, principal-block restriction
  `Papers.«arxiv-2604.23217».blockMat_submatrix_blockSubIdx`, and single-block quadratic
  reduction `Papers.«arxiv-2604.23217».singleBlockQuad`.
- **Perturbed convex combination lemma**:
  `Papers.«arxiv-2604.23217».exists_eps_kappa_convex_neg_of_hermitian`, proving existence of
  `ε ∈ (0, 1)` and `κ > 0` yielding uniform negative definiteness of
  `R₁ + (τ / (1 - ε)) • R₂ + (T̄ - τ) • R₃` across `τ ∈ [0, T̄]`.

## Main declarations

- `Papers.«arxiv-2604.23217».posDef_fromBlocks₂₂_iff`,
  `Papers.«arxiv-2604.23217».posDef_fromBlocks₁₁_iff`.
- `Papers.«arxiv-2604.23217».blockMat`, `Papers.«arxiv-2604.23217».finSuccProdEquiv`,
  `Papers.«arxiv-2604.23217».blockSubIdx`,
  `Papers.«arxiv-2604.23217».blockMat_submatrix_blockSubIdx`,
  `Papers.«arxiv-2604.23217».blockMat_schur_posSemidef_iff`,
  `Papers.«arxiv-2604.23217».blockMat_schur_posDef_iff`,
  `Papers.«arxiv-2604.23217».singleBlockQuad`.
- `Papers.«arxiv-2604.23217».exists_eps_kappa_convex_neg_of_hermitian`.

## Source correspondence

- `main-v1.tex`, Theorem 1 (`main-v1.tex:337-359`) and Appendix A (Eq. `(38)`, `main-v1.tex:872`).
-/

public section

open Matrix WithLp Set
open scoped ComplexOrder

namespace Papers.arxiv_2604_23217

/-! ### 1. Strict Positive-Definite Block Schur Complements -/

section BlockSchur

lemma posDef_fromBlocks₂₂_iff {m n : Type*} [Finite m] [Fintype n] [DecidableEq n]
    (A : Matrix m m ℝ) (B : Matrix m n ℝ) {D : Matrix n n ℝ} (hD : D.PosDef) :
    (fromBlocks A B Bᵀ D).PosDef ↔ (A - B * D⁻¹ * Bᵀ).PosDef := by
  classical
  have _ := Fintype.ofFinite m
  have _ : Invertible D := hD.isUnit.invertible
  have hS_herm : (A - B * D⁻¹ * Bᵀ).IsHermitian ↔ (fromBlocks A B Bᵀ D).IsHermitian := by
    have hD_herm := IsHermitian.fromBlocks₂₂ A B hD.1
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hD_herm.symm
  constructor
  · intro h
    refine PosDef.of_dotProduct_mulVec_pos (hS_herm.mpr h.1) fun x hx ↦ ?_
    let v : m ⊕ n → ℝ := Sum.elim x (-((D⁻¹ * Bᵀ) *ᵥ x))
    have hv : v ≠ 0 := by
      intro h0
      apply hx
      ext i
      exact congr_fun h0 (Sum.inl i)
    have hpos := h.dotProduct_mulVec_pos hv
    have hschur := schur_complement_eq₂₂ A B x (-((D⁻¹ * Bᵀ) *ᵥ x)) hD.1
    have hblock : v ⬝ᵥ (fromBlocks A B Bᵀ D *ᵥ v) = x ⬝ᵥ ((A - B * D⁻¹ * Bᵀ) *ᵥ x) := by
      simpa [v, Matrix.mul_assoc, Matrix.conjTranspose_eq_transpose_of_trivial, dotProduct_mulVec,
        star_trivial] using hschur
    simpa [star_trivial, hblock] using hpos
  · intro hS
    refine PosDef.of_dotProduct_mulVec_pos (hS_herm.mp hS.1) fun v hv ↦ ?_
    have hschur := schur_complement_eq₂₂ A B (v ∘ Sum.inl) (v ∘ Sum.inr) hD.1
    have hv_eq : Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) = v := Sum.elim_comp_inl_inr v
    rw [hv_eq] at hschur
    have hblock : v ⬝ᵥ (fromBlocks A B Bᵀ D *ᵥ v) =
        ((D⁻¹ * Bᵀ) *ᵥ (v ∘ Sum.inl) + v ∘ Sum.inr) ⬝ᵥ
            (D *ᵥ ((D⁻¹ * Bᵀ) *ᵥ (v ∘ Sum.inl) + v ∘ Sum.inr)) +
          (v ∘ Sum.inl) ⬝ᵥ ((A - B * D⁻¹ * Bᵀ) *ᵥ (v ∘ Sum.inl)) := by
      simpa [Matrix.mul_assoc, Matrix.conjTranspose_eq_transpose_of_trivial, dotProduct_mulVec,
        star_trivial] using hschur
    simp only [star_trivial]
    rw [hblock]
    by_cases h1 : v ∘ Sum.inl = 0
    · have h2 : v ∘ Sum.inr ≠ 0 := by
        intro h20
        apply hv
        ext x
        rcases x with i | j
        · exact congr_fun h1 i
        · exact congr_fun h20 j
      have hterm1 : (v ∘ Sum.inl) ⬝ᵥ ((A - B * D⁻¹ * Bᵀ) *ᵥ (v ∘ Sum.inl)) = 0 := by simp [h1]
      have harg2 : (D⁻¹ * Bᵀ) *ᵥ (v ∘ Sum.inl) + v ∘ Sum.inr ≠ 0 := by simpa [h1] using h2
      have hterm2 := hD.dotProduct_mulVec_pos harg2
      simp only [star_trivial] at hterm2
      linarith
    · have hterm1 := hS.dotProduct_mulVec_pos h1
      have hterm2 :=
        hD.posSemidef.dotProduct_mulVec_nonneg ((D⁻¹ * Bᵀ) *ᵥ (v ∘ Sum.inl) + v ∘ Sum.inr)
      simp only [star_trivial] at hterm1 hterm2
      linarith

lemma posDef_fromBlocks₁₁_iff {m n : Type*} [Fintype m] [Finite n] [DecidableEq m]
    {A : Matrix m m ℝ} (B : Matrix m n ℝ) (D : Matrix n n ℝ) (hA : A.PosDef) :
    (fromBlocks A B Bᵀ D).PosDef ↔ (D - Bᵀ * A⁻¹ * B).PosDef := by
  classical
  have _ := Fintype.ofFinite n
  have heq : (fromBlocks A B Bᵀ D) =
      (fromBlocks D Bᵀ B A).submatrix ⇑(Equiv.sumComm m n) ⇑(Equiv.sumComm m n) := by
    ext x y
    rcases x with i | j <;> rcases y with i' | j' <;> rfl
  have hswap : (fromBlocks A B Bᵀ D).PosDef ↔ (fromBlocks D Bᵀ B A).PosDef := by
    rw [heq]
    exact ⟨fun h ↦ by simpa using h.submatrix (Equiv.sumComm n m).injective,
      fun h ↦ h.submatrix (Equiv.sumComm m n).injective⟩
  rw [hswap]
  simpa using posDef_fromBlocks₂₂_iff D Bᵀ hA

end BlockSchur

/-! ### 2. Block Matrices and Product-Splitting Equivalences -/

section BlockMatrices

/-- Assemble a `k × k` grid of `ι × ι` matrices into a single matrix on `Fin k × ι`. -/
@[expose] def blockMat {k : ℕ} {ι : Type*} (B : Fin k → Fin k → Matrix ι ι ℝ) :
    Matrix (Fin k × ι) (Fin k × ι) ℝ :=
  Matrix.of fun (a, i) (b, j) ↦ B a b i j

lemma blockMat_def {k : ℕ} {ι : Type*} (B : Fin k → Fin k → Matrix ι ι ℝ) :
    blockMat B = Matrix.of fun (a, i) (b, j) ↦ B a b i j := rfl

@[simp]
lemma blockMat_apply {k : ℕ} {ι : Type*} (B : Fin k → Fin k → Matrix ι ι ℝ)
    (a b : Fin k) (i j : ι) :
    blockMat B (a, i) (b, j) = B a b i j := rfl

lemma blockMat_add {k : ℕ} {ι : Type*} (B₁ B₂ : Fin k → Fin k → Matrix ι ι ℝ) :
    blockMat B₁ + blockMat B₂ = blockMat (fun a b ↦ B₁ a b + B₂ a b) := by
  ext ⟨a, i⟩ ⟨b, j⟩; rfl

lemma blockMat_sub {k : ℕ} {ι : Type*} (B₁ B₂ : Fin k → Fin k → Matrix ι ι ℝ) :
    blockMat B₁ - blockMat B₂ = blockMat (fun a b ↦ B₁ a b - B₂ a b) := by
  ext ⟨a, i⟩ ⟨b, j⟩; rfl

lemma blockMat_neg {k : ℕ} {ι : Type*} (B : Fin k → Fin k → Matrix ι ι ℝ) :
    -blockMat B = blockMat (fun a b ↦ -B a b) := by
  ext ⟨a, i⟩ ⟨b, j⟩; rfl

lemma blockMat_smul {k : ℕ} {ι : Type*} (c : ℝ) (B : Fin k → Fin k → Matrix ι ι ℝ) :
    c • blockMat B = blockMat (fun a b ↦ c • B a b) := by
  ext ⟨a, i⟩ ⟨b, j⟩; rfl

lemma blockMat_one {k : ℕ} {ι : Type*} [DecidableEq ι] :
    (1 : Matrix (Fin k × ι) (Fin k × ι) ℝ) =
      blockMat (fun a b ↦ if a = b then (1 : Matrix ι ι ℝ) else 0) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  by_cases hab : a = b <;> by_cases hij : i = j <;> simp [hab, hij, Matrix.one_apply]

lemma blockMat_isHermitian {k : ℕ} {ι : Type*} (B : Fin k → Fin k → Matrix ι ι ℝ)
    (hB : ∀ a b, (B a b)ᵀ = B b a) : (blockMat B).IsHermitian := by
  ext ⟨a, i⟩ ⟨b, j⟩
  have hij := congr_fun (congr_fun (hB b a) i) j
  simpa [Matrix.conjTranspose_apply] using hij

lemma dotProduct_blockMat_mulVec {k : ℕ} {ι : Type*} [Fintype ι]
    (B : Fin k → Fin k → Matrix ι ι ℝ) (x y : Fin k × ι → ℝ) :
    x ⬝ᵥ (blockMat B *ᵥ y) =
      ∑ a : Fin k, ∑ b : Fin k, (fun i ↦ x (a, i)) ⬝ᵥ (B a b *ᵥ fun j ↦ y (b, j)) := by
  simp only [dotProduct, mulVec, Fintype.sum_prod_type, blockMat_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]

lemma singleBlockQuad {k : ℕ} {ι : Type*} [Fintype ι] (M : Fin k → Fin k → Matrix ι ι ℝ)
    (a : Fin k) (w : ι → ℝ) :
    let v : Fin k × ι → ℝ := fun (b, i) ↦ if b = a then w i else 0
    v ⬝ᵥ (blockMat M *ᵥ v) = w ⬝ᵥ (M a a *ᵥ w) := by
  intro v
  rw [dotProduct_blockMat_mulVec]
  have hzero : ∀ b : Fin k, b ≠ a → (fun j ↦ v (b, j)) = 0 := fun b hba ↦ by
    ext j; simp [v, hba]
  have heq : (fun j ↦ v (a, j)) = w := by ext j; simp [v]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single a]
    · simp [heq]
    · intro b _ hba
      rw [hzero b hba, mulVec_zero, dotProduct_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro b _ hba
    have hb : (fun i ↦ v (b, i)) = 0 := hzero b hba
    simp [hb]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Embedding of block-vector indices `Fin k × ι₀` onto the `o`-th observer block
`Fin k × (Ω × ι₀)`. -/
@[expose] def blockSubIdx {Ω ι₀ : Type*} (k : ℕ) (o : Ω) (p : Fin k × ι₀) :
    Fin k × (Ω × ι₀) :=
  (p.1, (o, p.2))

lemma blockSubIdx_def {Ω ι₀ : Type*} (k : ℕ) (o : Ω) (p : Fin k × ι₀) :
    blockSubIdx k o p = (p.1, (o, p.2)) := rfl

lemma blockSubIdx_injective {Ω ι₀ : Type*} (k : ℕ) (o : Ω) :
    Function.Injective (blockSubIdx (ι₀ := ι₀) k o) := by
  intro ⟨a₁, i₁⟩ ⟨a₂, i₂⟩ h
  simp only [blockSubIdx, Prod.mk.injEq] at h
  exact Prod.ext h.1 h.2.2

lemma blockMat_submatrix_blockSubIdx {Ω ι₀ : Type*} {k : ℕ}
    (B : Fin k → Fin k → Matrix (Ω × ι₀) (Ω × ι₀) ℝ) (o : Ω) :
    (blockMat B).submatrix (blockSubIdx k o) (blockSubIdx k o) =
      blockMat (fun a b ↦ (B a b).submatrix (Prod.mk o) (Prod.mk o)) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  rfl

/-- Equivalence splitting `Fin (k + 1) × ι` into `(Fin k × ι) ⊕ ι` at the last block row/col. -/
def finSuccProdEquiv (k : ℕ) (ι : Type*) : (Fin k × ι) ⊕ ι ≃ Fin (k + 1) × ι where
  toFun
    | Sum.inl (a, i) => (a.castSucc, i)
    | Sum.inr i => (Fin.last k, i)
  invFun p :=
    if h : p.1.1 < k then Sum.inl (⟨p.1.1, h⟩, p.2) else Sum.inr p.2
  left_inv x := by
    rcases x with ⟨⟨a, ha⟩, i⟩ | i
    · simp [ha]
    · simp
  right_inv p := by
    rcases p with ⟨⟨a, ha⟩, i⟩
    by_cases h : a < k
    · simp [h]
    · have ha_eq : a = k := by omega
      ext
      · simp [ha_eq]
      · simp [h]

lemma blockMat_submatrix_finSuccProdEquiv {k : ℕ} {ι : Type*}
    (B : Fin (k + 1) → Fin (k + 1) → Matrix ι ι ℝ) :
    (blockMat B).submatrix (finSuccProdEquiv k ι) (finSuccProdEquiv k ι) =
      fromBlocks
        (blockMat fun a b : Fin k ↦ B a.castSucc b.castSucc)
        (Matrix.of fun (a, i) j ↦ B a.castSucc (Fin.last k) i j)
        (Matrix.of fun i (b, j) ↦ B (Fin.last k) b.castSucc i j)
        (B (Fin.last k) (Fin.last k)) := by
  ext x y
  rcases x with ⟨a, i⟩ | i <;> rcases y with ⟨b, j⟩ | j <;> rfl

private lemma blockMat_schur_submatrix_eq {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Fin (k + 1) → Fin (k + 1) → Matrix ι ι ℝ)
    (hSym : ∀ a b, (B a b)ᵀ = B b a) :
    let Btr : Matrix (Fin k × ι) ι ℝ := Matrix.of fun (a, i) j ↦ B a.castSucc (Fin.last k) i j
    blockMat (fun a b : Fin k ↦ B a.castSucc b.castSucc) -
        Btr * (B (Fin.last k) (Fin.last k))⁻¹ * Btrᵀ =
      blockMat (fun a b : Fin k ↦
        B a.castSucc b.castSucc -
          B a.castSucc (Fin.last k) * (B (Fin.last k) (Fin.last k))⁻¹ *
            B (Fin.last k) b.castSucc) := by
  intro Btr
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [Matrix.sub_apply, blockMat_apply, Matrix.mul_apply]
  congr 1
  simp only [Btr, Matrix.of_apply, Matrix.transpose_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  have hba : B b.castSucc (Fin.last k) j r = B (Fin.last k) b.castSucc r j := by
    have := congr_fun (congr_fun (hSym (Fin.last k) b.castSucc) j) r
    simpa [Matrix.transpose_apply] using this.symm
  rw [hba]

lemma blockMat_schur_posSemidef_iff {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Fin (k + 1) → Fin (k + 1) → Matrix ι ι ℝ)
    (hSym : ∀ a b, (B a b)ᵀ = B b a)
    (hD : (B (Fin.last k) (Fin.last k)).PosDef) :
    (blockMat B).PosSemidef ↔
      (blockMat fun a b : Fin k ↦
        B a.castSucc b.castSucc -
          B a.castSucc (Fin.last k) * (B (Fin.last k) (Fin.last k))⁻¹ *
            B (Fin.last k) b.castSucc).PosSemidef := by
  have heq : (blockMat B).PosSemidef ↔
      ((blockMat B).submatrix (finSuccProdEquiv k ι) (finSuccProdEquiv k ι)).PosSemidef :=
    (posSemidef_submatrix_equiv (finSuccProdEquiv k ι)).symm
  rw [heq, blockMat_submatrix_finSuccProdEquiv]
  let Btr : Matrix (Fin k × ι) ι ℝ := Matrix.of fun (a, i) j ↦ B a.castSucc (Fin.last k) i j
  have hBbl : (Matrix.of fun i (b, j) ↦ B (Fin.last k) b.castSucc i j) = Btrᴴ := by
    ext i ⟨b, j⟩
    have := congr_fun (congr_fun (hSym b.castSucc (Fin.last k)) i) j
    simpa [Btr, Matrix.conjTranspose_apply, Matrix.transpose_apply] using this.symm
  have _ : Invertible (B (Fin.last k) (Fin.last k)) := hD.isUnit.invertible
  change (fromBlocks (blockMat fun a b ↦ B a.castSucc b.castSucc) Btr
      (Matrix.of fun i (b, j) ↦ B (Fin.last k) b.castSucc i j)
      (B (Fin.last k) (Fin.last k))).PosSemidef ↔ _
  rw [hBbl, PosDef.fromBlocks₂₂ _ Btr hD, Matrix.conjTranspose_eq_transpose_of_trivial,
    blockMat_schur_submatrix_eq B hSym]

lemma blockMat_schur_posDef_iff {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Fin (k + 1) → Fin (k + 1) → Matrix ι ι ℝ)
    (hSym : ∀ a b, (B a b)ᵀ = B b a)
    (hD : (B (Fin.last k) (Fin.last k)).PosDef) :
    (blockMat B).PosDef ↔
      (blockMat fun a b : Fin k ↦
        B a.castSucc b.castSucc -
          B a.castSucc (Fin.last k) * (B (Fin.last k) (Fin.last k))⁻¹ *
            B (Fin.last k) b.castSucc).PosDef := by
  have heq : (blockMat B).PosDef ↔
      ((blockMat B).submatrix (finSuccProdEquiv k ι) (finSuccProdEquiv k ι)).PosDef := by
    constructor
    · intro h
      exact h.submatrix (finSuccProdEquiv k ι).injective
    · intro h
      have h' := h.submatrix (finSuccProdEquiv k ι).symm.injective
      simpa [Matrix.submatrix_submatrix] using h'
  rw [heq, blockMat_submatrix_finSuccProdEquiv]
  let Btr : Matrix (Fin k × ι) ι ℝ := Matrix.of fun (a, i) j ↦ B a.castSucc (Fin.last k) i j
  have hBbl : (Matrix.of fun i (b, j) ↦ B (Fin.last k) b.castSucc i j) = Btrᵀ := by
    ext i ⟨b, j⟩
    have := congr_fun (congr_fun (hSym b.castSucc (Fin.last k)) i) j
    simpa [Btr, Matrix.transpose_apply] using this.symm
  change (fromBlocks (blockMat fun a b ↦ B a.castSucc b.castSucc) Btr
      (Matrix.of fun i (b, j) ↦ B (Fin.last k) b.castSucc i j)
      (B (Fin.last k) (Fin.last k))).PosDef ↔ _
  rw [hBbl, posDef_fromBlocks₂₂_iff _ Btr hD]
  rw [blockMat_schur_submatrix_eq B hSym]

end BlockMatrices

/-! ### 3. Perturbed Convex Combination Bound -/

section ConvexPerturbation

/-- General convexity and $\varepsilon$-perturbation bound for time-varying symmetric combinations
$R_1 + \frac{\tau}{1-\varepsilon} R_2 + (\bar{T} - \tau) R_3$: whenever `-(R₁ + T̄ R₂)` and
`-(R₁ + T̄ R₃)` are positive definite and `R₂` is Hermitian, there exist `ε ∈ (0, 1)` and
`κ > 0` such that the quadratic form is bounded above by `-κ ‖v‖²` for all `τ ∈ [0, T̄]`. -/
theorem exists_eps_kappa_convex_neg_of_hermitian {α : Type*} [Fintype α] [Nonempty α]
    {R1 R2 R3 : Matrix α α ℝ} {Tmax : ℝ}
    (hT : 0 < Tmax) (hR2herm : R2.IsHermitian)
    (h2 : (-(R1 + Tmax • R2)).PosDef) (h3 : (-(R1 + Tmax • R3)).PosDef) :
    ∃ ε ∈ Ioo (0 : ℝ) 1, ∃ κ > (0 : ℝ), ∀ τ ∈ Icc (0 : ℝ) Tmax,
      ∀ v : EuclideanSpace ℝ α,
        ofLp v ⬝ᵥ ((R1 + (τ / (1 - ε)) • R2 + (Tmax - τ) • R3) *ᵥ ofLp v) ≤
          -(κ * ‖v‖ ^ 2) := by
  classical
  have hm2 : 0 < h2.isHermitian.minEigenvalue := h2.minEigenvalue_pos
  have hm3 : 0 < h3.isHermitian.minEigenvalue := h3.minEigenvalue_pos
  set κ0 : ℝ := min h2.isHermitian.minEigenvalue h3.isHermitian.minEigenvalue
  have hκ0 : 0 < κ0 := lt_min hm2 hm3
  set c4 : ℝ := max 1 (Tmax * hR2herm.maxEigenvalue)
  have hc4_pos : 0 < c4 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set ε : ℝ := min (1 / 2) (κ0 / (4 * c4))
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hκ0 (by positivity))
  have hε_lt_one : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hε_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_bound : ε / (1 - ε) * c4 ≤ κ0 / 2 := by
    have h1mε : 1 / 2 ≤ 1 - ε := by linarith
    have hε_le : ε ≤ κ0 / (4 * c4) := min_le_right _ _
    have hdiv : ε / (1 - ε) ≤ ε / (1 / 2) :=
      div_le_div_of_nonneg_left hε_pos.le (by norm_num) h1mε
    have hmul : ε / (1 / 2) * c4 ≤ (κ0 / (4 * c4)) * 2 * c4 := by
      have : ε / (1 / 2) = 2 * ε := by ring
      rw [this]
      nlinarith [hc4_pos]
    have hfrac : (κ0 / (4 * c4)) * 2 * c4 = κ0 / 2 := by
      field_simp [hc4_pos.ne']
      ring
    exact le_trans (mul_le_mul_of_nonneg_right hdiv hc4_pos.le) (hmul.trans_eq hfrac)
  refine ⟨ε, ⟨hε_pos, hε_lt_one⟩, κ0 / 2, half_pos hκ0, fun τ hτ v ↦ ?_⟩
  set ψ : ℝ := τ / Tmax
  have hψ0 : 0 ≤ ψ := div_nonneg hτ.1 hT.le
  have hψ1 : ψ ≤ 1 := (div_le_one hT).mpr hτ.2
  have h1mψ : 0 ≤ 1 - ψ := sub_nonneg.mpr hψ1
  have hTne : Tmax ≠ 0 := hT.ne'
  have h1mε_ne : 1 - ε ≠ 0 := sub_ne_zero.mpr hε_lt_one.ne'
  have hdecomp :
      R1 + (τ / (1 - ε)) • R2 + (Tmax - τ) • R3 =
        (1 - ψ) • (R1 + Tmax • R3) + ψ • (R1 + Tmax • R2) +
          (ψ * (ε / (1 - ε)) * Tmax) • R2 := by
    ext a b
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hτ_eq : τ = ψ * Tmax := by simp [ψ, hTne]
    rw [hτ_eq]
    field_simp [h1mε_ne]
    ring
  have hdot_norm : ofLp v ⬝ᵥ ofLp v = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [dotProduct, Real.norm_eq_abs, sq]
  have hb2 : ofLp v ⬝ᵥ ((R1 + Tmax • R2) *ᵥ ofLp v) ≤ -(κ0 * ‖v‖ ^ 2) := by
    have h := h2.isHermitian.minEigenvalue_mul_dotProduct_le (ofLp v)
    rw [hdot_norm] at h
    have hneg : ofLp v ⬝ᵥ ((-(R1 + Tmax • R2)) *ᵥ ofLp v) =
        -(ofLp v ⬝ᵥ ((R1 + Tmax • R2) *ᵥ ofLp v)) := by
      rw [Matrix.neg_mulVec, dotProduct_neg]
    have hκ : κ0 * ‖v‖ ^ 2 ≤ h2.isHermitian.minEigenvalue * ‖v‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
    linarith
  have hb3 : ofLp v ⬝ᵥ ((R1 + Tmax • R3) *ᵥ ofLp v) ≤ -(κ0 * ‖v‖ ^ 2) := by
    have h := h3.isHermitian.minEigenvalue_mul_dotProduct_le (ofLp v)
    rw [hdot_norm] at h
    have hneg : ofLp v ⬝ᵥ ((-(R1 + Tmax • R3)) *ᵥ ofLp v) =
        -(ofLp v ⬝ᵥ ((R1 + Tmax • R3) *ᵥ ofLp v)) := by
      rw [Matrix.neg_mulVec, dotProduct_neg]
    have hκ : κ0 * ‖v‖ ^ 2 ≤ h3.isHermitian.minEigenvalue * ‖v‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
    linarith
  have hbR2 : Tmax * (ofLp v ⬝ᵥ (R2 *ᵥ ofLp v)) ≤ c4 * ‖v‖ ^ 2 := by
    have h := hR2herm.dotProduct_le_maxEigenvalue_mul (ofLp v)
    rw [hdot_norm] at h
    have hmul := mul_le_mul_of_nonneg_left h hT.le
    calc
      Tmax * (ofLp v ⬝ᵥ (R2 *ᵥ ofLp v))
        ≤ (Tmax * hR2herm.maxEigenvalue) * ‖v‖ ^ 2 := by linarith
      _ ≤ c4 * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
  have hcoeff_nn : 0 ≤ ψ * (ε / (1 - ε)) :=
    mul_nonneg hψ0 (div_nonneg hε_pos.le (sub_pos.mpr hε_lt_one).le)
  rw [hdecomp]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    at hb2 hb3
  have h1 : (1 - ψ) * (ofLp v ⬝ᵥ R1 *ᵥ ofLp v + Tmax * (ofLp v ⬝ᵥ R3 *ᵥ ofLp v)) ≤
      (1 - ψ) * (-(κ0 * ‖v‖ ^ 2)) := mul_le_mul_of_nonneg_left hb3 h1mψ
  have h2_le : ψ * (ofLp v ⬝ᵥ R1 *ᵥ ofLp v + Tmax * (ofLp v ⬝ᵥ R2 *ᵥ ofLp v)) ≤
      ψ * (-(κ0 * ‖v‖ ^ 2)) := mul_le_mul_of_nonneg_left hb2 hψ0
  have h3_le : (ψ * (ε / (1 - ε)) * Tmax) * (ofLp v ⬝ᵥ (R2 *ᵥ ofLp v)) ≤
      (ψ * (ε / (1 - ε))) * (c4 * ‖v‖ ^ 2) := by
    rw [mul_assoc (ψ * (ε / (1 - ε))) Tmax]
    exact mul_le_mul_of_nonneg_left hbR2 hcoeff_nn
  have h4_le : ψ * (ε / (1 - ε)) * c4 ≤ κ0 / 2 := by
    calc
      ψ * (ε / (1 - ε)) * c4 = ψ * (ε / (1 - ε) * c4) := by ring
      _ ≤ 1 * (ε / (1 - ε) * c4) :=
            mul_le_mul_of_nonneg_right hψ1
              (mul_nonneg (div_nonneg hε_pos.le (sub_pos.mpr hε_lt_one).le) hc4_pos.le)
      _ = ε / (1 - ε) * c4 := one_mul _
      _ ≤ κ0 / 2 := hε_bound
  have h5_le : (ψ * (ε / (1 - ε))) * (c4 * ‖v‖ ^ 2) ≤ (κ0 / 2) * ‖v‖ ^ 2 := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h4_le (sq_nonneg _)
  linarith

end ConvexPerturbation

end Papers.arxiv_2604_23217
