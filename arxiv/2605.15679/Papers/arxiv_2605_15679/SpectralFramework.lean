module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mattia Scomparin, "Spectral separation of
   variables from equivalent Lagrangian systems", arXiv:2605.15679 (v1),
   https://arxiv.org/abs/2605.15679v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_15679.Defs
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Spectral Coordinates and Spectral Block Framework

This module formalizes the orthogonal spectral coordinate transformation `x = Qᵀ q` (Definition 2.5)
and the eigenspace block decomposition `SpectralFramework` (Definition 3.1) from Sections 2 and 3 of
Mattia Scomparin, *Spectral separation of variables from equivalent Lagrangian systems*
(`arXiv:2605.15679v1`).

## Main declarations

* `spectralCoord`, `spectralPotential`: orthogonal spectral coordinates `x = Qᵀ q` and pullback
  potentials `U(Q x)`.
* `SpectralFramework`: orthogonal spectral block decomposition
  `Qᵀ A Q = diag(λ₁ I_{m₁}, …, λᵣ I_{mᵣ})` of a real symmetric matrix `A`.
* `SpectralFramework.blockCoord`, `SpectralFramework.blockEmbed`: linear projections and embeddings
  for the eigenspace blocks `x_{(k)}`.
* `SpectralFramework.ofIsSymm`: canonical construction of a `SpectralFramework` for every real
  symmetric matrix `A` via `Matrix.IsHermitian.eigenvectorUnitary`.

## Source correspondence

* Section 2 (`sec:mmm`), Remark `eq:diag` and Definition `eq:xCoord`.
* Section 3 (`sec:sep`), Definition `def:spectral`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2605_15679/Errata.lean`.
-/

public section

namespace Papers.arxiv_2605_15679

open Matrix

section SpectralCoords

variable {n : ℕ}

/-- Spectral coordinates `x = Qᵀ q` associated with an orthogonal matrix `Q`. -/
noncomputable def spectralCoord (Q : Matrix (Fin n) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  mulVecCLM Qᵀ q

/-- Definitional unfolding of `spectralCoord`. -/
theorem spectralCoord_def (Q : Matrix (Fin n) (Fin n) ℝ) :
    spectralCoord Q = mulVecCLM Qᵀ := by
  rfl

@[simp]
theorem spectralCoord_apply_ofLp (Q : Matrix (Fin n) (Fin n) ℝ) (q : EuclideanSpace ℝ (Fin n)) :
    (spectralCoord Q q).ofLp = Qᵀ *ᵥ q.ofLp := by
  rw [spectralCoord_def, mulVecCLM_apply_ofLp]

@[simp]
theorem spectralCoord_apply_coord (Q : Matrix (Fin n) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (spectralCoord Q q).ofLp i = ∑ j : Fin n, Q j i * q.ofLp j := by
  simp [spectralCoord_def]

/-- The pullback potential `x ↦ U(Q x)` expressed in spectral coordinates `x = Qᵀ q`. -/
noncomputable def spectralPotential (Q : Matrix (Fin n) (Fin n) ℝ)
    (U : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  U (mulVecCLM Q x)

/-- Definitional unfolding of `spectralPotential`. -/
theorem spectralPotential_def (Q : Matrix (Fin n) (Fin n) ℝ)
    (U : EuclideanSpace ℝ (Fin n) → ℝ) :
    spectralPotential Q U = fun x ↦ U (mulVecCLM Q x) := by
  rfl

@[simp]
theorem spectralPotential_apply (Q : Matrix (Fin n) (Fin n) ℝ)
    (U : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    spectralPotential Q U x = U (mulVecCLM Q x) := by
  rfl

/-- Recovering `q = Q x` from `x = Qᵀ q` for orthogonal `Q`. -/
theorem mulVecCLM_spectralCoord {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) (q : EuclideanSpace ℝ (Fin n)) :
    mulVecCLM Q (spectralCoord Q q) = q :=
  mulVecCLM_mulVecCLM_transpose hQ q

/-- Recovering `x = Qᵀ (Q x)` for orthogonal `Q`. -/
theorem spectralCoord_mulVecCLM {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    spectralCoord Q (mulVecCLM Q x) = x :=
  mulVecCLM_transpose_mulVecCLM hQ x

/-- `U(Q (Qᵀ q)) = U(q)` for orthogonal `Q`. -/
theorem spectralPotential_spectralCoord {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) (U : EuclideanSpace ℝ (Fin n) → ℝ)
    (q : EuclideanSpace ℝ (Fin n)) :
    spectralPotential Q U (spectralCoord Q q) = U q := by
  rw [spectralPotential_apply, mulVecCLM_spectralCoord hQ]

/-- Smoothness preservation: if `U` is `C^k`, then `spectralPotential Q U` is `C^k`. -/
theorem contDiff_spectralPotential {k : WithTop ℕ∞} (Q : Matrix (Fin n) (Fin n) ℝ)
    {U : EuclideanSpace ℝ (Fin n) → ℝ} (hU : ContDiff ℝ k U) :
    ContDiff ℝ k (spectralPotential Q U) :=
  hU.comp (mulVecCLM Q).contDiff

/-- Spectral block decomposition of a real symmetric `n × n` matrix `A`: an orthogonal matrix
`Q ∈ O(n)` diagonalizing `A` into `numBlocks` distinct eigenvalue blocks `eigval k` assigned to
coordinates via `block : Fin n → Fin numBlocks`. -/
structure SpectralFramework {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) where
  /-- Orthogonal matrix whose columns form an orthonormal eigenbasis of `A`. -/
  Q : Matrix (Fin n) (Fin n) ℝ
  /-- Orthogonality of `Q`, i.e., `Q ∈ O(n)`. -/
  Q_mem_orthogonal : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ
  /-- Number of distinct eigenspace blocks `r`. -/
  numBlocks : ℕ
  /-- The distinct eigenvalues `λ₁, …, λᵣ` of `A`. -/
  eigval : Fin numBlocks → ℝ
  /-- The block eigenvalues are pairwise distinct. -/
  eigval_injective : Function.Injective eigval
  /-- Assignment of each spectral coordinate index `i ∈ Fin n` to its eigenspace block. -/
  block : Fin n → Fin numBlocks
  /-- Diagonalization `Qᵀ A Q = diag(λ_{block 1}, …, λ_{block n})`. -/
  diag_eq : Qᵀ * A * Q = Matrix.diagonal (eigval ∘ block)

namespace SpectralFramework

variable {A : Matrix (Fin n) (Fin n) ℝ} (F : SpectralFramework A)

/-- The eigenvalue `λ_i = F.eigval (F.block i)` associated with spectral coordinate `i`. -/
def eigenvalue (i : Fin n) : ℝ :=
  F.eigval (F.block i)

/-- Definitional unfolding of `SpectralFramework.eigenvalue`. -/
theorem eigenvalue_def (i : Fin n) : F.eigenvalue i = F.eigval (F.block i) := by
  rfl

@[simp]
theorem eigenvalue_apply (i : Fin n) : F.eigenvalue i = F.eigval (F.block i) := by
  rfl

/-- The index subtype `{i : Fin n // F.block i = k}` for the `k`-th eigenspace block. -/
abbrev BlockIdx (k : Fin F.numBlocks) : Type :=
  {i : Fin n // F.block i = k}

/-- Linear projection extracting the `k`-th block spectral coordinates `x_{(k)}`. -/
noncomputable def blockCoord (k : Fin F.numBlocks) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (F.BlockIdx k) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (fun i : F.BlockIdx k ↦ x.ofLp i.1)
      map_add' := fun x y ↦ by ext i; rfl
      map_smul' := fun c x ↦ by ext i; rfl }

/-- Definitional unfolding of `SpectralFramework.blockCoord`. -/
theorem blockCoord_def (k : Fin F.numBlocks) (x : EuclideanSpace ℝ (Fin n)) :
    F.blockCoord k x = WithLp.toLp 2 (fun i : F.BlockIdx k ↦ x.ofLp i.1) := by
  rfl

@[simp]
theorem blockCoord_apply_coord (k : Fin F.numBlocks) (x : EuclideanSpace ℝ (Fin n))
    (i : F.BlockIdx k) :
    (F.blockCoord k x).ofLp i = x.ofLp i.1 := by
  rfl

/-- Linear embedding inserting `k`-th block coordinates `y` into `EuclideanSpace ℝ (Fin n)` with
zeros outside block `k`. -/
noncomputable def blockEmbed (k : Fin F.numBlocks) :
    EuclideanSpace ℝ (F.BlockIdx k) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y ↦ WithLp.toLp 2 (fun i : Fin n ↦
        if h : F.block i = k then y.ofLp ⟨i, h⟩ else 0)
      map_add' := fun y z ↦ by
        ext i
        by_cases h : F.block i = k <;> simp [h]
      map_smul' := fun c y ↦ by
        ext i
        by_cases h : F.block i = k <;> simp [h] }

/-- Definitional unfolding of `SpectralFramework.blockEmbed`. -/
theorem blockEmbed_def (k : Fin F.numBlocks) (y : EuclideanSpace ℝ (F.BlockIdx k)) :
    F.blockEmbed k y = WithLp.toLp 2 (fun i : Fin n ↦
      if h : F.block i = k then y.ofLp ⟨i, h⟩ else 0) := by
  rfl

@[simp]
theorem blockEmbed_apply_coord (k : Fin F.numBlocks) (y : EuclideanSpace ℝ (F.BlockIdx k))
    (i : Fin n) :
    (F.blockEmbed k y).ofLp i = if h : F.block i = k then y.ofLp ⟨i, h⟩ else 0 := by
  rfl

@[simp]
theorem blockCoord_blockEmbed_same (k : Fin F.numBlocks) (y : EuclideanSpace ℝ (F.BlockIdx k)) :
    F.blockCoord k (F.blockEmbed k y) = y := by
  ext ⟨i, hi⟩
  simp [hi]

theorem blockCoord_blockEmbed_ne {k l : Fin F.numBlocks} (hkl : k ≠ l)
    (y : EuclideanSpace ℝ (F.BlockIdx l)) :
    F.blockCoord k (F.blockEmbed l y) = 0 := by
  ext ⟨i, hi⟩
  have hne : F.block i ≠ l := by rw [hi]; exact hkl
  simp [hne]

/-- Orthogonal block decomposition identity `x = ∑_k blockEmbed k (blockCoord k x)`. -/
theorem sum_blockEmbed_blockCoord (x : EuclideanSpace ℝ (Fin n)) :
    ∑ k : Fin F.numBlocks, F.blockEmbed k (F.blockCoord k x) = x := by
  ext i
  have hval : (∑ k : Fin F.numBlocks, F.blockEmbed k (F.blockCoord k x)).ofLp i =
      ∑ k : Fin F.numBlocks, (F.blockEmbed k (F.blockCoord k x)).ofLp i := by
    simp
  rw [hval, Finset.sum_eq_single (F.block i)]
  · simp
  · intro k _ hkne
    have : ¬ F.block i = k := Ne.symm hkne
    simp [this]
  · intro hmem
    exact (hmem (Finset.mem_univ _)).elim

/-- Embedding a single basis vector `e_i` of block `k` gives `EuclideanSpace.single i.1 1`. -/
theorem blockEmbed_single (k : Fin F.numBlocks) (i : F.BlockIdx k) :
    F.blockEmbed k (EuclideanSpace.single i (1 : ℝ)) = EuclideanSpace.single i.1 (1 : ℝ) := by
  ext j
  by_cases hj : j = i.1
  · subst hj
    simp [i.2]
  · by_cases hblk : F.block j = k
    · have hne : (⟨j, hblk⟩ : F.BlockIdx k) ≠ i := fun h ↦ hj (congrArg Subtype.val h)
      simp [hblk, hj, hne]
    · simp [hblk, hj]

/-- Projecting a standard basis vector `e_j` onto block `k` gives `e_⟨j, h⟩` if `F.block j = k`
and `0` otherwise. -/
theorem blockCoord_single_eq (k : Fin F.numBlocks) {j : Fin n} (hj : F.block j = k) :
    F.blockCoord k (EuclideanSpace.single j (1 : ℝ)) = EuclideanSpace.single ⟨j, hj⟩ (1 : ℝ) := by
  ext ⟨i, hi⟩
  by_cases hij : i = j
  · subst hij
    simp
  · have hne : (⟨i, hi⟩ : F.BlockIdx k) ≠ ⟨j, hj⟩ := fun h ↦ hij (congrArg Subtype.val h)
    simp [hij, hne]

/-- Projecting a standard basis vector `e_j` onto a block `k ≠ F.block j` yields `0`. -/
theorem blockCoord_single_ne {k : Fin F.numBlocks} {j : Fin n} (hj : F.block j ≠ k) :
    F.blockCoord k (EuclideanSpace.single j (1 : ℝ)) = 0 := by
  ext ⟨i, hi⟩
  have hne : i ≠ j := fun h ↦ hj (h ▸ hi)
  simp [hne]

/-- Pythagoras across spectral blocks: `‖x‖² = ∑_k ‖x_{(k)}‖²`. -/
theorem norm_sq_eq_sum_blockCoord (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ^ 2 = ∑ k : Fin F.numBlocks, ‖F.blockCoord k x‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, blockCoord_apply_coord]
  rw [← Finset.sum_fiberwise_of_maps_to (g := F.block) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact Finset.sum_subtype (p := fun i : Fin n ↦ F.block i = k)
    (Finset.univ.filter fun i : Fin n ↦ F.block i = k)
    (fun i ↦ by simp) (fun i ↦ (x.ofLp i) ^ 2)

/-- Weighted spectral norm identity `∑_i λ_i x_i² = ∑_k λ_k ‖x_{(k)}‖²`. -/
theorem weighted_norm_sq_eq_sum_blockCoord (x : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, F.eigenvalue i * (x.ofLp i) ^ 2 =
      ∑ k : Fin F.numBlocks, F.eigval k * ‖F.blockCoord k x‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, blockCoord_apply_coord,
    Finset.mul_sum]
  rw [← Finset.sum_fiberwise_of_maps_to (g := F.block) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_subtype (p := fun i : Fin n ↦ F.block i = k)
    (Finset.univ.filter fun i : Fin n ↦ F.block i = k)
    (fun i ↦ by simp) (fun i ↦ F.eigenvalue i * (x.ofLp i) ^ 2)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [eigenvalue_apply, i.2]

/-- Any matrix admitting a `SpectralFramework` is symmetric. -/
theorem isSymm {A : Matrix (Fin n) (Fin n) ℝ} (F : SpectralFramework A) : A.IsSymm := by
  have hQ1 : F.Q * F.Qᵀ = 1 := by
    have h := F.Q_mem_orthogonal
    rwa [Matrix.mem_orthogonalGroup_iff] at h
  have hA : A = F.Q * Matrix.diagonal F.eigenvalue * F.Qᵀ := by
    calc
      A = (F.Q * F.Qᵀ) * A * (F.Q * F.Qᵀ) := by rw [hQ1, Matrix.one_mul, Matrix.mul_one]
      _ = F.Q * (F.Qᵀ * A * F.Q) * F.Qᵀ := by simp [Matrix.mul_assoc]
      _ = F.Q * Matrix.diagonal F.eigenvalue * F.Qᵀ := by rw [F.diag_eq]; rfl
  rw [Matrix.IsSymm, hA]
  simp [Matrix.transpose_mul, Matrix.mul_assoc]

/-- Invertibility of `A` implies that every eigenvalue `F.eigenvalue i` is nonzero. -/
theorem eigenvalue_ne_zero (hA : IsUnit A.det) (i : Fin n) : F.eigenvalue i ≠ 0 := by
  have hQ1 : F.Q * F.Qᵀ = 1 := by
    have h := F.Q_mem_orthogonal
    rwa [Matrix.mem_orthogonalGroup_iff] at h
  have hdet : (Matrix.diagonal F.eigenvalue).det = A.det := by
    have h := congrArg Matrix.det F.diag_eq
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at h
    have hQdet : F.Q.det * F.Q.det = 1 := by
      have h1 := congrArg Matrix.det hQ1
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
      exact h1
    have hcalc : F.Q.det * A.det * F.Q.det = A.det := by
      calc
        F.Q.det * A.det * F.Q.det = (F.Q.det * F.Q.det) * A.det := by ring
        _ = A.det := by rw [hQdet, one_mul]
    simpa [eigenvalue, hcalc] using h.symm
  have hprod : ∏ j : Fin n, F.eigenvalue j ≠ 0 := by
    rw [← Matrix.det_diagonal, hdet]
    exact hA.ne_zero
  intro hi
  exact hprod (Finset.prod_eq_zero (Finset.mem_univ i) hi)

/-- Existence of a canonical `SpectralFramework` for every real symmetric matrix `A`, constructed
from `Matrix.IsHermitian.eigenvectorUnitary` and `Matrix.IsHermitian.eigenvalues`. -/
noncomputable def ofIsSymm {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    SpectralFramework A := by
  classical
  have hH : A.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hA
  let U := hH.eigenvectorUnitary
  let S : Finset ℝ := Finset.univ.image hH.eigenvalues
  let e : Fin S.card ≃ {x : ℝ // x ∈ S} := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  refine
    { Q := (U : Matrix (Fin n) (Fin n) ℝ)
      Q_mem_orthogonal := by
        rw [Matrix.mem_orthogonalGroup_iff]
        have hU := U.2.2
        simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hU
      numBlocks := S.card
      eigval := fun k ↦ (e k).1
      eigval_injective := Subtype.val_injective.comp e.injective
      block := fun i ↦ e.symm ⟨hH.eigenvalues i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
      diag_eq := ?_ }
  have hspec := hH.conjStarAlgAut_star_eigenvectorUnitary
  have hfun : (fun i ↦ (e (e.symm ⟨hH.eigenvalues i,
      Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)).1) = hH.eigenvalues := by
    funext i
    simp
  rw [show (fun k ↦ (e k).1) ∘ (fun i ↦ e.symm ⟨hH.eigenvalues i,
      Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩) = hH.eigenvalues from hfun]
  simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using hspec

/-- For `n = 0`, `SpectralFramework.ofIsSymm` has `0` eigenspace blocks. -/
theorem ofIsSymm_numBlocks_zero {A : Matrix (Fin 0) (Fin 0) ℝ} (hA : A.IsSymm) :
    (ofIsSymm hA).numBlocks = 0 := by
  dsimp [ofIsSymm]
  exact Finset.card_eq_zero.mpr (Finset.image_eq_empty.mpr Finset.univ_eq_empty)

end SpectralFramework

end SpectralCoords

end Papers.arxiv_2605_15679
