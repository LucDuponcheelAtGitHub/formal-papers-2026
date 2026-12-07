module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Hazelden, Laura Driscoll, Eli
   Shlizerman, Eric Shea-Brown, "The Global Empirical NTK: Self-Referential Bias and
   Dimensionality of Gradient Descent Learning", arXiv:2605.08746 (v2),
   https://arxiv.org/abs/2605.08746. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2605_08746.PartialTraceViews

import PaperLib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Algebra.Order.Star.Real
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Space-Time Rank Bottlenecks and Separable Propagator Bounds for the Global Empirical NTK

This module formalizes the positive-semidefinite partial-trace kernel analysis, the space-time
rank-bottleneck theorem, the Kronecker-separable propagator bound, and a concrete $2 \times 2$
sharpness witness of `arXiv:2605.08746v2` under standard Lean axioms. Building on
`Papers.arxiv_2605_08746.PartialTraceViews`, we establish:

1. **Positive-semidefinite preservation across partial-trace views**: for any self-adjoint
   positive-semidefinite operator $\Phi : \mathbb{R}^{\kappa \times \nu} \to_L
   \mathbb{R}^{\kappa \times \nu}$ (and in particular `globalNTK`), its standard-basis matrix
   `matrixOpRepr Φ`, reduced temporal view `ntkTemp Φ`, reduced spatial view `ntkSpace Φ`, and
   3-tensor reduced views `ntkBatch Φ` and `ntkTime Φ` are all positive-semidefinite.
2. **Space-time kernel orthogonality and rank bottleneck**: every
   $u \in \ker(\mathrm{ntkTemp}\,\Phi)$ satisfies $u^\top (\Phi E) = 0$, yielding the column-space
   inclusion `(F1)` $\mathrm{im}(\Phi E) \subseteq \mathrm{im}(\mathrm{ntkTemp}\,\Phi)$, and every
   $v \in \ker(\mathrm{ntkSpace}\,\Phi)$ satisfies $(\Phi E) v = 0$, yielding the row-space
   inclusion `(F2)` $\mathrm{im}((\Phi E)^\top) \subseteq \mathrm{im}(\mathrm{ntkSpace}\,\Phi)$ and
   the rank bottleneck
   $\mathrm{rank}(\delta h) \le \min(\mathrm{rank}(\mathrm{NTK}_S^{\mathrm{space}}),
   \mathrm{rank}(\mathrm{NTK}_S^{\mathrm{temp}}))$.
3. **Kronecker-separable propagator bound and `Fin 2` witness**: when
   $\mathcal{P}_{\mathrm{sep}}(Z) = P_{\mathrm{temp}} Z P_{\mathrm{space}}^\top$ and
   $\mathcal{K}_{\mathrm{core}}(Z) = (V V^\top) Z$, every induced correction satisfies
   $\mathrm{rank}(\delta h) \le \mathrm{rank}(V V^\top) = \mathrm{rank}(V)$, and a concrete
   `Fin 2` witness verifies strict bottlenecking from full spatial rank $2$ down to rank $1$.

## Main declarations

- `Papers.arxiv_2605_08746.posSemidef_matrixOpRepr`,
  `Papers.arxiv_2605_08746.posSemidef_ntkTemp`,
  `Papers.arxiv_2605_08746.posSemidef_ntkSpace`,
  `Papers.arxiv_2605_08746.posSemidef_ntkBatch`,
  `Papers.arxiv_2605_08746.posSemidef_ntkTime`.
- `Papers.arxiv_2605_08746.transpose_apply_mulVec_eq_zero_of_mem_ker_ntkTemp`,
  `Papers.arxiv_2605_08746.apply_mulVec_eq_zero_of_mem_ker_ntkSpace`,
  `Papers.arxiv_2605_08746.range_mulVecLin_le_ntkTemp`,
  `Papers.arxiv_2605_08746.range_transpose_mulVecLin_le_ntkSpace`,
  `Papers.arxiv_2605_08746.rank_apply_le_min_ntkSpace_ntkTemp`,
  `Papers.arxiv_2605_08746.rank_globalNTK_apply_le_min`,
  `Papers.arxiv_2605_08746.rank_firstOrderStateStep_le_min`.
- `Papers.arxiv_2605_08746.separableNTK`,
  `Papers.arxiv_2605_08746.rank_separable_propagator_ntk_apply_le_gram`,
  `Papers.arxiv_2605_08746.rank_separable_propagator_ntk_apply_le`,
  `Papers.arxiv_2605_08746.spacetime_bottleneck_sharp_fin_two`.

## Source correspondence

Corresponds to `main_arxiv.tex` (`arXiv:2605.08746v2`),
Section 4.3 (`\label{prop:spacetime}`, `main_arxiv.tex:537-560`), Appendix A.1.3
(`main_arxiv.tex:818-847`), and Appendix A.4 (`\label{subsec:stproofap}`,
`main_arxiv.tex:1138-1219`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_08746

open scoped Matrix Kronecker RealInnerProductSpace

/-! ### 1. Space-Time Rank Bottleneck and Positive-Semidefinite Kernel Analysis -/

section PSDHelper

private lemma range_mulVecLin_le_of_ker_le {m n : Type*} [Fintype m] [Fintype n]
    {M : Matrix m n ℝ} {N : Matrix m m ℝ} (hN : N.IsHermitian)
    (hker : LinearMap.ker N.mulVecLin ≤ LinearMap.ker Mᵀ.mulVecLin) :
    LinearMap.range M.mulVecLin ≤ LinearMap.range N.mulVecLin := by
  rintro w ⟨z, rfl⟩
  have htop : LinearMap.ker N.mulVecLin ⊔ LinearMap.range N.mulVecLin = ⊤ := by
    have hc := N.isCompl_ker_mulVecLin_range_mulVecLin_conjTranspose
    rw [hN.eq] at hc
    exact hc.sup_eq_top
  obtain ⟨u, hu, _, ⟨r, rfl⟩, hu_add⟩ :=
    Submodule.mem_sup.mp (htop.symm ▸ Submodule.mem_top : M.mulVecLin z ∈ _)
  have hNu : N *ᵥ u = 0 := hu
  have hMu : Mᵀ *ᵥ u = 0 := hker hu
  have hNT : Nᵀ = N := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hN.eq
  have huy : u ⬝ᵥ (N *ᵥ r) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hNT, hNu, zero_dotProduct]
  have huw : u ⬝ᵥ (M *ᵥ z) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hMu, zero_dotProduct]
  have huu : u ⬝ᵥ u = 0 := by
    have hsum : u ⬝ᵥ (u + N *ᵥ r) = u ⬝ᵥ (M *ᵥ z) := congr_arg (u ⬝ᵥ ·) hu_add
    rw [dotProduct_add, huy, huw, add_zero] at hsum
    exact hsum
  have hu0 : u = 0 := dotProduct_self_eq_zero.mp huu
  rw [hu0, zero_add] at hu_add
  exact ⟨r, hu_add⟩

end PSDHelper

section SpaceTimeBottleneck

variable {κ ν : Type*} [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]

/-- If `Φ : Matrix κ ν ℝ →L[ℝ] Matrix κ ν ℝ` is self-adjoint and positive-semidefinite for the
Frobenius inner product, then its standard-basis matrix `matrixOpRepr Φ` is positive-semidefinite.
-/
theorem posSemidef_matrixOpRepr {Φ : Matrix κ ν ℝ →L[ℝ] Matrix κ ν ℝ}
    (hAdj : ContinuousLinearMap.adjoint Φ = Φ) (hPSD : ∀ Z, 0 ≤ ⟪Z, Φ Z⟫) :
    (matrixOpRepr Φ).PosSemidef := by
  have hHerm : (matrixOpRepr Φ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, ← matrixOpRepr_adjoint,
      hAdj]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun w ↦ ?_
  let Z : Matrix κ ν ℝ := Matrix.of (Function.curry w)
  have hZ : Function.uncurry Z = w := rfl
  rw [star_trivial, ← hZ, ← frobenius_inner_apply_eq_dotProduct_matrixOpRepr]
  exact hPSD Z

/-- Positive-semidefiniteness of the reduced temporal view `ntkTemp Φ` for any self-adjoint
positive-semidefinite operator `Φ`. -/
theorem posSemidef_ntkTemp {Φ : Matrix κ ν ℝ →L[ℝ] Matrix κ ν ℝ}
    (hAdj : ContinuousLinearMap.adjoint Φ = Φ) (hPSD : ∀ Z, 0 ≤ ⟪Z, Φ Z⟫) :
    (ntkTemp Φ).PosSemidef :=
  (posSemidef_matrixOpRepr hAdj hPSD).partialTraceRight.smul (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- Positive-semidefiniteness of the reduced spatial view `ntkSpace Φ` for any self-adjoint
positive-semidefinite operator `Φ`. -/
theorem posSemidef_ntkSpace {Φ : Matrix κ ν ℝ →L[ℝ] Matrix κ ν ℝ}
    (hAdj : ContinuousLinearMap.adjoint Φ = Φ) (hPSD : ∀ Z, 0 ≤ ⟪Z, Φ Z⟫) :
    (ntkSpace Φ).PosSemidef :=
  (posSemidef_matrixOpRepr hAdj hPSD).partialTraceLeft.smul (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- Positive-semidefiniteness of the reduced batch-by-batch view `ntkBatch Φ` for any self-adjoint
positive-semidefinite operator `Φ` on `Matrix (β × τ) ν ℝ`. -/
theorem posSemidef_ntkBatch {β τ : Type*} [Fintype β] [DecidableEq β] [Fintype τ] [DecidableEq τ]
    {Φ : Matrix (β × τ) ν ℝ →L[ℝ] Matrix (β × τ) ν ℝ}
    (hAdj : ContinuousLinearMap.adjoint Φ = Φ) (hPSD : ∀ Z, 0 ≤ ⟪Z, Φ Z⟫) :
    (ntkBatch Φ).PosSemidef :=
  (posSemidef_ntkTemp hAdj hPSD).partialTraceRight.smul (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- Positive-semidefiniteness of the reduced time-by-time view `ntkTime Φ` for any self-adjoint
positive-semidefinite operator `Φ` on `Matrix (β × τ) ν ℝ`. -/
theorem posSemidef_ntkTime {β τ : Type*} [Fintype β] [DecidableEq β] [Fintype τ] [DecidableEq τ]
    {Φ : Matrix (β × τ) ν ℝ →L[ℝ] Matrix (β × τ) ν ℝ}
    (hAdj : ContinuousLinearMap.adjoint Φ = Φ) (hPSD : ∀ Z, 0 ≤ ⟪Z, Φ Z⟫) :
    (ntkTime Φ).PosSemidef :=
  (posSemidef_ntkTemp hAdj hPSD).partialTraceLeft.smul (inv_nonneg.mpr (Nat.cast_nonneg _))

omit [DecidableEq κ] [DecidableEq ν] in
/-- For a self-adjoint positive-semidefinite operator `Φ` on `Matrix κ ν ℝ`, the Frobenius
quadratic form `⟪Z, Φ Z⟫` vanishes if and only if `Φ Z = 0`. -/
theorem inner_apply_self_eq_zero_iff {Φ : Matrix κ ν ℝ →L[ℝ] Matrix κ ν ℝ}
    (hAdj : ContinuousLinearMap.adjoint Φ = Φ) (hPSD : ∀ Z, 0 ≤ ⟪Z, Φ Z⟫)
    (Z : Matrix κ ν ℝ) :
    ⟪Z, Φ Z⟫ = 0 ↔ Φ Z = 0 := by
  classical
  rw [frobenius_inner_apply_eq_dotProduct_matrixOpRepr]
  have hzero := (posSemidef_matrixOpRepr hAdj hPSD).dotProduct_mulVec_zero_iff
    (x := Function.uncurry Z)
  rw [star_trivial] at hzero
  rw [hzero]
  refine ⟨fun h ↦ Matrix.ext fun i j ↦ ?_, fun h ↦ funext fun ⟨i, j⟩ ↦ ?_⟩
  · rw [apply_eq_matrixOpRepr_mulVec_uncurry, h]
    rfl
  · rw [← apply_eq_matrixOpRepr_mulVec_uncurry, h]
    rfl

/-- When `ν` is nonempty, any vector `u ∈ ker(ntkTemp Φ)` annihilates every coordinate-expanded
probe `Φ (u e_jᵀ) = 0`. -/
theorem apply_vecMulVec_single_eq_zero_of_mem_ker_ntkTemp [Nonempty ν]
    {Φ : Matrix κ ν ℝ →L[ℝ] Matrix κ ν ℝ}
    (hAdj : ContinuousLinearMap.adjoint Φ = Φ) (hPSD : ∀ Z, 0 ≤ ⟪Z, Φ Z⟫)
    {u : κ → ℝ} (hu : u ∈ LinearMap.ker (ntkTemp Φ).mulVecLin) (j : ν) :
    Φ (Matrix.vecMulVec u (Pi.single j 1)) = 0 := by
  have hquad : u ⬝ᵥ (ntkTemp Φ *ᵥ u) = 0 := by
    change u ⬝ᵥ (ntkTemp Φ).mulVecLin u = 0
    rw [LinearMap.mem_ker.mp hu, dotProduct_zero]
  rw [dotProduct_ntkTemp_mulVec] at hquad
  have hν : (Fintype.card ν : ℝ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hsum : ∑ b : ν,
      ⟪Matrix.vecMulVec u (Pi.single b 1), Φ (Matrix.vecMulVec u (Pi.single b 1))⟫ = 0 :=
    (mul_eq_zero.mp hquad).resolve_left hν
  have hj : ⟪Matrix.vecMulVec u (Pi.single j 1), Φ (Matrix.vecMulVec u (Pi.single j 1))⟫ = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ hPSD _).mp hsum j (Finset.mem_univ j)
  exact (inner_apply_self_eq_zero_iff hAdj hPSD _).mp hj

/-- Temporal kernel orthogonality: when `ν` is nonempty, every `u ∈ ker(ntkTemp Φ)` is orthogonal
to all columns of `Φ E`, i.e. `(Φ E)ᵀ *ᵥ u = 0` (`uᵀ (Φ E) = 0`). -/
theorem transpose_apply_mulVec_eq_zero_of_mem_ker_ntkTemp [Nonempty ν]
    {Φ : Matrix κ ν ℝ →L[ℝ] Matrix κ ν ℝ}
    (hAdj : ContinuousLinearMap.adjoint Φ = Φ) (hPSD : ∀ Z, 0 ≤ ⟪Z, Φ Z⟫)
    {u : κ → ℝ} (hu : u ∈ LinearMap.ker (ntkTemp Φ).mulVecLin) (E : Matrix κ ν ℝ) :
    (Φ E)ᵀ *ᵥ u = 0 := by
  ext j
  have heq : ((Φ E)ᵀ *ᵥ u) j = u ⬝ᵥ (Φ E *ᵥ Pi.single j 1) := by
    rw [Matrix.mulVec_transpose]
    simp only [Matrix.vecMul, dotProduct, Matrix.mulVec]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      simp [Pi.single_eq_of_ne hb]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  rw [heq, ← frobenius_inner_vecMulVec_single_right, ← ContinuousLinearMap.adjoint_inner_left,
    hAdj, apply_vecMulVec_single_eq_zero_of_mem_ker_ntkTemp hAdj hPSD hu j, inner_zero_left,
    Pi.zero_apply]

/-- Row-vector form `u ᵥ* Φ E = 0` of temporal kernel orthogonality for `u ∈ ker(ntkTemp Φ)`. -/
theorem vecMul_apply_eq_zero_of_mem_ker_ntkTemp [Nonempty ν]
    {Φ : Matrix κ ν ℝ →L[ℝ] Matrix κ ν ℝ}
    (hAdj : ContinuousLinearMap.adjoint Φ = Φ) (hPSD : ∀ Z, 0 ≤ ⟪Z, Φ Z⟫)
    {u : κ → ℝ} (hu : u ∈ LinearMap.ker (ntkTemp Φ).mulVecLin) (E : Matrix κ ν ℝ) :
    u ᵥ* Φ E = 0 := by
  rw [← Matrix.mulVec_transpose]
  exact transpose_apply_mulVec_eq_zero_of_mem_ker_ntkTemp hAdj hPSD hu E

/-- When `κ` is nonempty, any vector `v ∈ ker(ntkSpace Φ)` annihilates every coordinate-expanded
probe `Φ (e_i vᵀ) = 0`. -/
theorem apply_single_vecMulVec_eq_zero_of_mem_ker_ntkSpace [Nonempty κ]
    {Φ : Matrix κ ν ℝ →L[ℝ] Matrix κ ν ℝ}
    (hAdj : ContinuousLinearMap.adjoint Φ = Φ) (hPSD : ∀ Z, 0 ≤ ⟪Z, Φ Z⟫)
    {v : ν → ℝ} (hv : v ∈ LinearMap.ker (ntkSpace Φ).mulVecLin) (i : κ) :
    Φ (Matrix.vecMulVec (Pi.single i 1) v) = 0 := by
  have hquad : v ⬝ᵥ (ntkSpace Φ *ᵥ v) = 0 := by
    change v ⬝ᵥ (ntkSpace Φ).mulVecLin v = 0
    rw [LinearMap.mem_ker.mp hv, dotProduct_zero]
  rw [dotProduct_ntkSpace_mulVec] at hquad
  have hκ : (Fintype.card κ : ℝ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hsum : ∑ a : κ,
      ⟪Matrix.vecMulVec (Pi.single a 1) v, Φ (Matrix.vecMulVec (Pi.single a 1) v)⟫ = 0 :=
    (mul_eq_zero.mp hquad).resolve_left hκ
  have hi : ⟪Matrix.vecMulVec (Pi.single i 1) v, Φ (Matrix.vecMulVec (Pi.single i 1) v)⟫ = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ hPSD _).mp hsum i (Finset.mem_univ i)
  exact (inner_apply_self_eq_zero_iff hAdj hPSD _).mp hi

/-- Spatial kernel orthogonality: when `κ` is nonempty, every `v ∈ ker(ntkSpace Φ)` lies in the
right kernel of `Φ E`, i.e. `Φ E *ᵥ v = 0`. -/
theorem apply_mulVec_eq_zero_of_mem_ker_ntkSpace [Nonempty κ]
    {Φ : Matrix κ ν ℝ →L[ℝ] Matrix κ ν ℝ}
    (hAdj : ContinuousLinearMap.adjoint Φ = Φ) (hPSD : ∀ Z, 0 ≤ ⟪Z, Φ Z⟫)
    {v : ν → ℝ} (hv : v ∈ LinearMap.ker (ntkSpace Φ).mulVecLin) (E : Matrix κ ν ℝ) :
    Φ E *ᵥ v = 0 := by
  ext i
  have heq : (Φ E *ᵥ v) i = v ⬝ᵥ ((Φ E)ᵀ *ᵥ Pi.single i 1) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp; ring
    · intro a _ ha
      simp [Pi.single_eq_of_ne ha]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [heq, ← frobenius_inner_vecMulVec_single_left, ← ContinuousLinearMap.adjoint_inner_left,
    hAdj, apply_single_vecMulVec_eq_zero_of_mem_ker_ntkSpace hAdj hPSD hv i, inner_zero_left,
    Pi.zero_apply]

/-- Temporal column-space inclusion `(F1)`: for any self-adjoint positive-semidefinite operator
`Φ` and any matrix `E : Matrix κ ν ℝ`, `range (Φ E) ≤ range (ntkTemp Φ)`. -/
theorem range_mulVecLin_le_ntkTemp {Φ : Matrix κ ν ℝ →L[ℝ] Matrix κ ν ℝ}
    (hAdj : ContinuousLinearMap.adjoint Φ = Φ) (hPSD : ∀ Z, 0 ≤ ⟪Z, Φ Z⟫)
    (E : Matrix κ ν ℝ) :
    LinearMap.range (Φ E).mulVecLin ≤ LinearMap.range (ntkTemp Φ).mulVecLin := by
  rcases isEmpty_or_nonempty ν with hν | hν
  · rintro w ⟨z, rfl⟩
    rw [Subsingleton.elim z 0, map_zero]
    exact Submodule.zero_mem _
  · refine range_mulVecLin_le_of_ker_le (posSemidef_ntkTemp hAdj hPSD).isHermitian fun u hu ↦ ?_
    exact transpose_apply_mulVec_eq_zero_of_mem_ker_ntkTemp hAdj hPSD hu E

/-- Spatial row-space inclusion `(F2)`: for any self-adjoint positive-semidefinite operator `Φ` and
any matrix `E : Matrix κ ν ℝ`, `range (Φ E)ᵀ ≤ range (ntkSpace Φ)`. -/
theorem range_transpose_mulVecLin_le_ntkSpace {Φ : Matrix κ ν ℝ →L[ℝ] Matrix κ ν ℝ}
    (hAdj : ContinuousLinearMap.adjoint Φ = Φ) (hPSD : ∀ Z, 0 ≤ ⟪Z, Φ Z⟫)
    (E : Matrix κ ν ℝ) :
    LinearMap.range (Φ E)ᵀ.mulVecLin ≤ LinearMap.range (ntkSpace Φ).mulVecLin := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · rintro w ⟨z, rfl⟩
    rw [Subsingleton.elim z 0, map_zero]
    exact Submodule.zero_mem _
  · refine range_mulVecLin_le_of_ker_le (posSemidef_ntkSpace hAdj hPSD).isHermitian fun v hv ↦ ?_
    rw [Matrix.transpose_transpose]
    exact apply_mulVec_eq_zero_of_mem_ker_ntkSpace hAdj hPSD hv E

/-- **Space-Time Operator Rank Bottleneck**: For any self-adjoint positive-semidefinite operator
`Φ : Matrix κ ν ℝ →L[ℝ] Matrix κ ν ℝ` and any matrix `E : Matrix κ ν ℝ`, the rank of `Φ E` is
bounded above by the minimum of the spatial and temporal partial-trace ranks. -/
theorem rank_apply_le_min_ntkSpace_ntkTemp {Φ : Matrix κ ν ℝ →L[ℝ] Matrix κ ν ℝ}
    (hAdj : ContinuousLinearMap.adjoint Φ = Φ) (hPSD : ∀ Z, 0 ≤ ⟪Z, Φ Z⟫)
    (E : Matrix κ ν ℝ) :
    (Φ E).rank ≤ min (ntkSpace Φ).rank (ntkTemp Φ).rank := by
  refine le_min ?_ ?_
  · rw [← Matrix.rank_transpose (Φ E)]
    exact Submodule.finrank_mono (range_transpose_mulVecLin_le_ntkSpace hAdj hPSD E)
  · exact Submodule.finrank_mono (range_mulVecLin_le_ntkTemp hAdj hPSD E)

/-- Negated perturbation form `δh = -Φ E` of the space-time operator rank bottleneck. -/
theorem rank_neg_apply_le_min_ntkSpace_ntkTemp {Φ : Matrix κ ν ℝ →L[ℝ] Matrix κ ν ℝ}
    (hAdj : ContinuousLinearMap.adjoint Φ = Φ) (hPSD : ∀ Z, 0 ≤ ⟪Z, Φ Z⟫)
    (E : Matrix κ ν ℝ) :
    (-Φ E).rank ≤ min (ntkSpace Φ).rank (ntkTemp Φ).rank := by
  rw [Matrix.rank_neg]
  exact rank_apply_le_min_ntkSpace_ntkTemp hAdj hPSD E

end SpaceTimeBottleneck

section GlobalNTKSpaceTime

variable {κ ν X P : Type*} [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]

omit [DecidableEq κ] [DecidableEq ν] in
private lemma inner_right_globalNTK_nonneg (F : Matrix κ ν ℝ → X → P → Matrix κ ν ℝ)
    (h : Matrix κ ν ℝ) (x : X) (θ : P) (Z : Matrix κ ν ℝ) :
    0 ≤ ⟪Z, globalNTK F h x θ Z⟫ := by
  rw [real_inner_comm]
  exact inner_globalNTK_self_nonneg F h x θ Z

/-- The reduced temporal view `ntkTemp (globalNTK F h x θ)` of any global-state empirical NTK on
`Matrix κ ν ℝ` is positive-semidefinite. -/
theorem posSemidef_ntkTemp_globalNTK (F : Matrix κ ν ℝ → X → P → Matrix κ ν ℝ)
    (h : Matrix κ ν ℝ) (x : X) (θ : P) :
    (ntkTemp (globalNTK F h x θ)).PosSemidef :=
  posSemidef_ntkTemp (adjoint_globalNTK F h x θ) (inner_right_globalNTK_nonneg F h x θ)

/-- The reduced spatial view `ntkSpace (globalNTK F h x θ)` of any global-state empirical NTK on
`Matrix κ ν ℝ` is positive-semidefinite. -/
theorem posSemidef_ntkSpace_globalNTK (F : Matrix κ ν ℝ → X → P → Matrix κ ν ℝ)
    (h : Matrix κ ν ℝ) (x : X) (θ : P) :
    (ntkSpace (globalNTK F h x θ)).PosSemidef :=
  posSemidef_ntkSpace (adjoint_globalNTK F h x θ) (inner_right_globalNTK_nonneg F h x θ)

/-- Column-space inclusion `range (globalNTK F h x θ E) ≤ range (ntkTemp (globalNTK F h x θ))`. -/
theorem range_globalNTK_mulVecLin_le_ntkTemp (F : Matrix κ ν ℝ → X → P → Matrix κ ν ℝ)
    (h : Matrix κ ν ℝ) (x : X) (θ : P) (E : Matrix κ ν ℝ) :
    LinearMap.range (globalNTK F h x θ E).mulVecLin ≤
      LinearMap.range (ntkTemp (globalNTK F h x θ)).mulVecLin :=
  range_mulVecLin_le_ntkTemp (adjoint_globalNTK F h x θ) (inner_right_globalNTK_nonneg F h x θ) E

/-- Row-space inclusion `range (globalNTK F h x θ E)ᵀ ≤ range (ntkSpace (globalNTK F h x θ))`. -/
theorem range_globalNTK_transpose_mulVecLin_le_ntkSpace (F : Matrix κ ν ℝ → X → P → Matrix κ ν ℝ)
    (h : Matrix κ ν ℝ) (x : X) (θ : P) (E : Matrix κ ν ℝ) :
    LinearMap.range (globalNTK F h x θ E)ᵀ.mulVecLin ≤
      LinearMap.range (ntkSpace (globalNTK F h x θ)).mulVecLin :=
  range_transpose_mulVecLin_le_ntkSpace
    (adjoint_globalNTK F h x θ) (inner_right_globalNTK_nonneg F h x θ) E

/-- **Space-Time $\mathrm{NTK}_S$ Rank Bottleneck**: For any global implicit model on
`Matrix κ ν ℝ` and any input error matrix `E : Matrix κ ν ℝ`, the correction
`δh = globalNTK F h x θ E` has matrix rank at most
`min (ntkSpace (globalNTK F h x θ)).rank (ntkTemp (globalNTK F h x θ)).rank`. -/
theorem rank_globalNTK_apply_le_min (F : Matrix κ ν ℝ → X → P → Matrix κ ν ℝ)
    (h : Matrix κ ν ℝ) (x : X) (θ : P) (E : Matrix κ ν ℝ) :
    (globalNTK F h x θ E).rank ≤
      min (ntkSpace (globalNTK F h x θ)).rank (ntkTemp (globalNTK F h x θ)).rank :=
  rank_apply_le_min_ntkSpace_ntkTemp
    (adjoint_globalNTK F h x θ) (inner_right_globalNTK_nonneg F h x θ) E

/-- **Space-Time $\mathrm{NTK}_S$ Rank Bottleneck (Steepest-Descent Sign)**: For any global
implicit model on `Matrix κ ν ℝ` and any error matrix `E : Matrix κ ν ℝ`, the negated update
`-globalNTK F h x θ E` satisfies the same spatial and temporal rank bottleneck. -/
theorem rank_neg_globalNTK_apply_le_min (F : Matrix κ ν ℝ → X → P → Matrix κ ν ℝ)
    (h : Matrix κ ν ℝ) (x : X) (θ : P) (E : Matrix κ ν ℝ) :
    (-globalNTK F h x θ E).rank ≤
      min (ntkSpace (globalNTK F h x θ)).rank (ntkTemp (globalNTK F h x θ)).rank :=
  rank_neg_apply_le_min_ntkSpace_ntkTemp
    (adjoint_globalNTK F h x θ) (inner_right_globalNTK_nonneg F h x θ) E

/-- Direct rank bottleneck on the first-order steepest-descent state step `firstOrderStateStep` of a
well-posed $C^1$ global implicit model on `Matrix κ ν ℝ`. -/
theorem rank_firstOrderStateStep_le_min {F : Matrix κ ν ℝ → X → P → Matrix κ ν ℝ}
    {L : Matrix κ ν ℝ → ℝ} {h : Matrix κ ν ℝ} {x : X} {θ : P}
    (hF0 : F h x θ = 0) (cdf : ContDiffAt ℝ 1 (uncurriedConstraint F x) (θ, h))
    (hInv : (stateJacobian F h x θ).IsInvertible) (hL : DifferentiableAt ℝ L h) :
    (firstOrderStateStep L (implicitStateMap cdf hInv) θ).rank ≤
      min (ntkSpace (globalNTK F h x θ)).rank (ntkTemp (globalNTK F h x θ)).rank := by
  rw [firstOrderStateStep_eq_neg_globalNTK hF0 cdf hInv hL]
  exact rank_neg_globalNTK_apply_le_min F h x θ (globalError L h)

end GlobalNTKSpaceTime

/-! ### 2. Separable Propagator Rank Bound -/

section SeparablePropagator

private lemma rank_smul_le {m n : Type*} [Fintype n] (c : ℝ) (M : Matrix m n ℝ) :
    (c • M).rank ≤ M.rank := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ (IsUnit.mk0 _ hc).mem_nonZeroDivisors]

section GeneralSeparable

variable {κ ν μ : Type*} [Fintype κ] [Fintype ν] [Fintype μ]

/-- Explicit action of $\mathrm{NTK}_{\mathrm{sep}} := \mathcal{P}_{\mathrm{sep}} \circ
\mathcal{K}_{\mathrm{core}} \circ \mathcal{P}_{\mathrm{sep}}^*$ when
$\mathcal{P}_{\mathrm{sep}}(Z) = P_{\mathrm{temp}} Z P_{\mathrm{space}}^\top$ and
$\mathcal{K}_{\mathrm{core}}(Z) = (V V^\top) Z$. -/
theorem separable_propagator_ntk_apply
    {P_sep K_core : Matrix κ ν ℝ →L[ℝ] Matrix κ ν ℝ}
    (P_temp : Matrix κ κ ℝ) (P_space : Matrix ν ν ℝ) (V : Matrix κ μ ℝ)
    (hP : ∀ Z, P_sep Z = P_temp * Z * P_spaceᵀ)
    (hK : ∀ Z, K_core Z = (V * Vᵀ) * Z) (E : Matrix κ ν ℝ) :
    (P_sep.comp (K_core.comp (ContinuousLinearMap.adjoint P_sep))) E =
      (P_temp * (V * Vᵀ) * P_tempᵀ) * E * (P_space * P_spaceᵀ) := by
  have hP_eq : P_sep = separableMatrixOp P_temp P_space := by
    ext Z i j
    exact congr_fun₂ (hP Z) i j
  rw [hP_eq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    adjoint_separableMatrixOp, separableMatrixOp_apply, hK, separableMatrixOp_apply]
  simp only [Matrix.transpose_transpose, Matrix.mul_assoc]

/-- Self-adjointness of $\mathcal{P} \circ \mathcal{K}_{\mathrm{core}} \circ \mathcal{P}^*$ when
$\mathcal{K}_{\mathrm{core}}(Z) = (V V^\top) Z$. -/
private lemma adjoint_comp_gram_comp_adjoint
    (P_op : Matrix κ ν ℝ →L[ℝ] Matrix κ ν ℝ)
    {K_core : Matrix κ ν ℝ →L[ℝ] Matrix κ ν ℝ} (V : Matrix κ μ ℝ)
    (hK : ∀ Z, K_core Z = (V * Vᵀ) * Z) :
    ContinuousLinearMap.adjoint (P_op.comp (K_core.comp (ContinuousLinearMap.adjoint P_op))) =
      P_op.comp (K_core.comp (ContinuousLinearMap.adjoint P_op)) := by
  classical
  have hK_eq : K_core = separableMatrixOp (V * Vᵀ) (1 : Matrix ν ν ℝ) := by
    ext Z i j
    simp [hK Z]
  have hK_adj : ContinuousLinearMap.adjoint K_core = K_core := by
    rw [hK_eq, adjoint_separableMatrixOp, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_one]
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, hK_adj, ContinuousLinearMap.comp_assoc]

/-- Positive-semidefiniteness of $\mathcal{P} \circ \mathcal{K}_{\mathrm{core}} \circ
\mathcal{P}^*$ when $\mathcal{K}_{\mathrm{core}}(Z) = (V V^\top) Z$. -/
private lemma inner_comp_gram_comp_adjoint_nonneg
    (P_op : Matrix κ ν ℝ →L[ℝ] Matrix κ ν ℝ)
    {K_core : Matrix κ ν ℝ →L[ℝ] Matrix κ ν ℝ} (V : Matrix κ μ ℝ)
    (hK : ∀ Z, K_core Z = (V * Vᵀ) * Z) (Z : Matrix κ ν ℝ) :
    0 ≤ ⟪Z, (P_op.comp (K_core.comp (ContinuousLinearMap.adjoint P_op))) Z⟫ := by
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.adjoint_inner_left, hK]
  set A := ContinuousLinearMap.adjoint P_op Z
  have hnorm : ⟪A, (V * Vᵀ) * A⟫ = ‖Vᵀ * A‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, frobenius_inner_eq_trace_transpose_mul,
      frobenius_inner_eq_trace_transpose_mul]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [hnorm]
  exact sq_nonneg _

/-- Bundled separable global-state NTK $\mathrm{NTK}_{\mathrm{sep}} := \mathcal{P}_{\mathrm{sep}}
\circ ((V V^\top) \otimes I_\nu) \circ \mathcal{P}_{\mathrm{sep}}^*$ for a Kronecker-separable
propagator $\mathcal{P}_{\mathrm{sep}}(Z) = P_{\mathrm{temp}} Z P_{\mathrm{space}}^\top$. -/
noncomputable def separableNTK [DecidableEq ν] (P_temp : Matrix κ κ ℝ) (P_space : Matrix ν ν ℝ)
    (V : Matrix κ μ ℝ) : Matrix κ ν ℝ →L[ℝ] Matrix κ ν ℝ :=
  (separableMatrixOp P_temp P_space).comp
    ((separableMatrixOp (V * Vᵀ) (1 : Matrix ν ν ℝ)).comp
      (ContinuousLinearMap.adjoint (separableMatrixOp P_temp P_space)))

/-- `separableNTK` reduces to the single Kronecker-separable operator
`separableMatrixOp (P_temp * (V * Vᵀ) * P_tempᵀ) (P_space * P_spaceᵀ)`. -/
theorem separableNTK_eq_separableMatrixOp [DecidableEq ν] (P_temp : Matrix κ κ ℝ)
    (P_space : Matrix ν ν ℝ) (V : Matrix κ μ ℝ) :
    separableNTK P_temp P_space V =
      separableMatrixOp (P_temp * (V * Vᵀ) * P_tempᵀ) (P_space * P_spaceᵀ) := by
  rw [separableNTK, adjoint_separableMatrixOp, separableMatrixOp_comp, separableMatrixOp_comp,
    Matrix.one_mul, ← Matrix.mul_assoc P_temp (V * Vᵀ) P_tempᵀ]

@[simp, grind =]
theorem separableNTK_apply [DecidableEq ν] (P_temp : Matrix κ κ ℝ) (P_space : Matrix ν ν ℝ)
    (V : Matrix κ μ ℝ) (E : Matrix κ ν ℝ) :
    separableNTK P_temp P_space V E =
      (P_temp * (V * Vᵀ) * P_tempᵀ) * E * (P_space * P_spaceᵀ) := by
  rw [separableNTK_eq_separableMatrixOp, separableMatrixOp_apply, Matrix.transpose_mul,
    Matrix.transpose_transpose]

end GeneralSeparable

section SeparableWithPartialTrace

variable {κ ν μ : Type*} [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν] [Fintype μ]

/-- Explicit reduced temporal view of `separableNTK`. -/
theorem ntkTemp_separableNTK (P_temp : Matrix κ κ ℝ) (P_space : Matrix ν ν ℝ)
    (V : Matrix κ μ ℝ) :
    ntkTemp (separableNTK P_temp P_space V) =
      ((Fintype.card ν : ℝ)⁻¹ * (P_space * P_spaceᵀ).trace) • (P_temp * (V * Vᵀ) * P_tempᵀ) := by
  rw [separableNTK_eq_separableMatrixOp, ntkTemp_separableMatrixOp]

/-- For a Kronecker-separable propagator, the temporal partial-trace rank of `NTK_sep` is bounded
above by `(V * Vᵀ).rank`. -/
theorem rank_ntkTemp_separable_propagator_le
    {P_sep K_core : Matrix κ ν ℝ →L[ℝ] Matrix κ ν ℝ}
    (P_temp : Matrix κ κ ℝ) (P_space : Matrix ν ν ℝ) (V : Matrix κ μ ℝ)
    (hP : ∀ Z, P_sep Z = P_temp * Z * P_spaceᵀ)
    (hK : ∀ Z, K_core Z = (V * Vᵀ) * Z) :
    (ntkTemp (P_sep.comp (K_core.comp (ContinuousLinearMap.adjoint P_sep)))).rank ≤
      (V * Vᵀ).rank := by
  have heq : P_sep.comp (K_core.comp (ContinuousLinearMap.adjoint P_sep)) =
      separableNTK P_temp P_space V := by
    ext E i j
    rw [separable_propagator_ntk_apply P_temp P_space V hP hK E, separableNTK_apply]
  rw [heq, ntkTemp_separableNTK]
  exact (rank_smul_le _ _).trans
    ((Matrix.rank_mul_le_left _ P_tempᵀ).trans (Matrix.rank_mul_le_right P_temp (V * Vᵀ)))

/-- Specialization of `rank_ntkTemp_separable_propagator_le` to `separableNTK`. -/
theorem rank_ntkTemp_separableNTK_le (P_temp : Matrix κ κ ℝ) (P_space : Matrix ν ν ℝ)
    (V : Matrix κ μ ℝ) :
    (ntkTemp (separableNTK P_temp P_space V)).rank ≤ (V * Vᵀ).rank :=
  rank_ntkTemp_separable_propagator_le P_temp P_space V (fun _ ↦ rfl) (fun Z ↦ by simp)

end SeparableWithPartialTrace

section SeparableRankBounds

variable {κ ν μ : Type*} [Fintype κ] [Fintype ν] [Fintype μ]

/-- **Separable Propagator Rank Bound (Gram Form)**: When the propagator factors across time and
space as $\mathcal{P}_{\mathrm{sep}}(Z) = P_{\mathrm{temp}} Z P_{\mathrm{space}}^\top$ and
$\mathcal{K}_{\mathrm{core}}(Z) = (V V^\top) Z$, every induced correction
$\delta h =
(\mathcal{P}_{\mathrm{sep}} \mathcal{K}_{\mathrm{core}} \mathcal{P}_{\mathrm{sep}}^*)(E)$
satisfies $\mathrm{rank}(\delta h) \le \mathrm{rank}(V V^\top)$. -/
theorem rank_separable_propagator_ntk_apply_le_gram
    {P_sep K_core : Matrix κ ν ℝ →L[ℝ] Matrix κ ν ℝ}
    (P_temp : Matrix κ κ ℝ) (P_space : Matrix ν ν ℝ) (V : Matrix κ μ ℝ)
    (hP : ∀ Z, P_sep Z = P_temp * Z * P_spaceᵀ)
    (hK : ∀ Z, K_core Z = (V * Vᵀ) * Z) (E : Matrix κ ν ℝ) :
    ((P_sep.comp (K_core.comp (ContinuousLinearMap.adjoint P_sep))) E).rank ≤ (V * Vᵀ).rank := by
  classical
  have hAdj := adjoint_comp_gram_comp_adjoint P_sep V hK
  have hPSD := inner_comp_gram_comp_adjoint_nonneg P_sep V hK
  exact (rank_apply_le_min_ntkSpace_ntkTemp hAdj hPSD E).trans
    ((min_le_right _ _).trans (rank_ntkTemp_separable_propagator_le P_temp P_space V hP hK))

/-- **Separable Propagator Rank Bound (Weight-Site Factor Form)**: Under a Kronecker-separable
propagator, every induced correction satisfies $\mathrm{rank}(\delta h) \le \mathrm{rank}(V)$. -/
theorem rank_separable_propagator_ntk_apply_le
    {P_sep K_core : Matrix κ ν ℝ →L[ℝ] Matrix κ ν ℝ}
    (P_temp : Matrix κ κ ℝ) (P_space : Matrix ν ν ℝ) (V : Matrix κ μ ℝ)
    (hP : ∀ Z, P_sep Z = P_temp * Z * P_spaceᵀ)
    (hK : ∀ Z, K_core Z = (V * Vᵀ) * Z) (E : Matrix κ ν ℝ) :
    ((P_sep.comp (K_core.comp (ContinuousLinearMap.adjoint P_sep))) E).rank ≤ V.rank := by
  rw [← Matrix.rank_self_mul_transpose V]
  exact rank_separable_propagator_ntk_apply_le_gram P_temp P_space V hP hK E

/-- Specialization of `rank_separable_propagator_ntk_apply_le_gram` to `separableNTK`. -/
theorem rank_separableNTK_apply_le_gram [DecidableEq ν] (P_temp : Matrix κ κ ℝ)
    (P_space : Matrix ν ν ℝ) (V : Matrix κ μ ℝ) (E : Matrix κ ν ℝ) :
    (separableNTK P_temp P_space V E).rank ≤ (V * Vᵀ).rank :=
  rank_separable_propagator_ntk_apply_le_gram P_temp P_space V (fun _ ↦ rfl) (fun Z ↦ by simp) E

/-- Specialization of `rank_separable_propagator_ntk_apply_le` to `separableNTK`. -/
theorem rank_separableNTK_apply_le [DecidableEq ν] (P_temp : Matrix κ κ ℝ)
    (P_space : Matrix ν ν ℝ) (V : Matrix κ μ ℝ) (E : Matrix κ ν ℝ) :
    (separableNTK P_temp P_space V E).rank ≤ V.rank :=
  rank_separable_propagator_ntk_apply_le P_temp P_space V (fun _ ↦ rfl) (fun Z ↦ by simp) E

end SeparableRankBounds

end SeparablePropagator

/-! ### 3. Non-Degenerate `Fin 2` Witness of Strict Space-Time Rank Bottlenecking -/

section FinTwoWitness

/-- Concrete `2 × 2` (`Fin 2`) witness showing that for `Φ = (v vᵀ) ⊗ₖ 1` with `v = (1, 0)ᵀ` and
full-rank error matrix `E = 1`:
1. `Φ` is self-adjoint and positive-semidefinite on `Matrix (Fin 2) (Fin 2) ℝ`;
2. `(ntkSpace Φ).rank = 2` (full spatial rank) and `E.rank = 2` (full-rank error signal);
3. `(ntkTemp Φ).rank = 1`, forcing `(Φ E).rank = 1 = min (ntkSpace Φ).rank (ntkTemp Φ).rank < 2`.
-/
theorem spacetime_bottleneck_sharp_fin_two :
    let v : Fin 2 → ℝ := Pi.single 0 1
    let Φ : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
      separableMatrixOp (Matrix.vecMulVec v v) 1
    let E : Matrix (Fin 2) (Fin 2) ℝ := 1
    ContinuousLinearMap.adjoint Φ = Φ ∧
    (∀ Z, 0 ≤ ⟪Z, Φ Z⟫) ∧
    E.rank = 2 ∧
    (ntkSpace Φ).rank = 2 ∧
    (ntkTemp Φ).rank = 1 ∧
    (Φ E).rank = 1 := by
  let v : Fin 2 → ℝ := Pi.single 0 1
  let Φ : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
    separableMatrixOp (Matrix.vecMulVec v v) 1
  let E : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hv_ne : v ≠ 0 := fun h ↦ by
    have h0 := congr_fun h 0
    simp [v] at h0
  have hAdj : ContinuousLinearMap.adjoint Φ = Φ := by
    simp [Φ, adjoint_separableMatrixOp]
  have hPSD : ∀ Z, 0 ≤ ⟪Z, Φ Z⟫ := fun Z ↦ by
    let V : Matrix (Fin 2) Unit ℝ := Matrix.of fun i _ ↦ v i
    have hVV : V * Vᵀ = Matrix.vecMulVec v v := by
      ext i j
      simp [V, Matrix.mul_apply, Matrix.vecMulVec_apply]
    have hΦ_eq : Φ = (ContinuousLinearMap.id ℝ _).comp
        (Φ.comp (ContinuousLinearMap.adjoint (.id ℝ _))) := by
      rw [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.comp_id,
        ContinuousLinearMap.id_comp]
    rw [hΦ_eq]
    exact inner_comp_gram_comp_adjoint_nonneg (.id ℝ _) V
      (fun W ↦ by simp [Φ, hVV]) Z
  have hE : E.rank = 2 := by simp [E]
  have hSpace : (ntkSpace Φ).rank = 2 := by
    dsimp [Φ]
    exact (rank_ntkSpace_separableMatrixOp_vecMulVec_one hv_ne).trans (Fintype.card_fin 2)
  have hTemp_eq : ntkTemp Φ = Matrix.vecMulVec v v := ntkTemp_separableMatrixOp_one _
  have hΦE : Φ E = Matrix.vecMulVec v v := by
    simp [Φ, E]
  have hvv_rank : (Matrix.vecMulVec v v).rank = 1 := by
    refine le_antisymm (Matrix.rank_vecMulVec_le v v) ?_
    rw [Nat.one_le_iff_ne_zero]
    intro hr0
    have h0 : Matrix.vecMulVec v v *ᵥ v = 0 := by
      have hbot : LinearMap.range (Matrix.vecMulVec v v).mulVecLin = ⊥ :=
        Submodule.finrank_eq_zero.mp hr0
      have hmem : (Matrix.vecMulVec v v).mulVecLin v ∈ (⊥ : Submodule ℝ (Fin 2 → ℝ)) :=
        hbot ▸ LinearMap.mem_range_self _ v
      exact (Submodule.mem_bot ℝ).mp hmem
    have h1 := congr_fun h0 0
    simp [v, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply] at h1
  have hTemp_rank : (ntkTemp Φ).rank = 1 := by rw [hTemp_eq]; exact hvv_rank
  have hΦE_rank : (Φ E).rank = 1 := by rw [hΦE]; exact hvv_rank
  exact ⟨hAdj, hPSD, hE, hSpace, hTemp_rank, hΦE_rank⟩

end FinTwoWitness

end Papers.arxiv_2605_08746
