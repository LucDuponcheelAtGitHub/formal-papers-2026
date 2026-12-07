module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Sinclair, "An operator-theory
   construction on geometric lattices", arXiv:2603.24949 (v2), https://arxiv.org/abs/2603.24949.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_24949.DiamondProduct
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Operator.Completeness
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Radial Compression and Jacobi Coefficients

This module formalizes Section 4 ("Radial Compression and Jacobi Coefficients") of Thomas Sinclair,
"An operator-theory construction on geometric lattices" (`arXiv:2603.24949v2`) in Lean with
standard axioms: layer cardinalities `layerCard`, orthonormal radial vectors `radialVec` spanning
`radialSubspace`, orthogonal projection `radialProj`, symmetric compression `radialCompression`,
tridiagonal Jacobi coefficients `jacobiBeta` and cover-sum formula `jacobiBeta_eq_sum_covBy`,
tridiagonal matrix `jacobiMatrixOf` with continuant determinant recurrence `jacobiDetPoly_succ` and
repaired $(0,0)$-resolvent, plus order-automorphism radial invariance and vacuum moment reduction.

## Main declarations

- `layerCard`, `radialVec`, `intRadialVec`, `inner_radialVec`, `orthonormal_radialVec`,
  `radialSubspace`, `radialBasis`, `radialProj`, `radialCompression`,
  `isSymmetric_radialCompression`
- `jacobiBeta`, `intJacobiBeta`, `radialCompression_radialVec`,
  `inner_radialVec_radialCompression_self`, `atomCount`, `atomCount_strictMono`,
  `card_atoms_diamondProd_eq_of_covBy`, `jacobiBeta_eq_sum_covBy`,
  `jacobiBeta_nonneg`, `jacobiBeta_pos`
- `jacobiMatrixOf`, `latticeJacobiMatrix`, `leadingJacobiMinor`, `trailingJacobiMinor`,
  `jacobiDetPoly`, `jacobiDetEval`, `jacobiDetPoly_succ`, `jacobiDetEval_succ`,
  `jacobiResolvent_zero_eq_trailing_div_det`, `jacobiResolvent_last_eq_leading_div_det`,
  `jacobiResolvent_zero_eq_leading_div_det_of_symm`, `radialRestriction`,
  `inner_radialVec_zero_inverse_radialRestriction`, `hasSum_jacobiResolvent_zero`
- `orderIsoIsometry`, `orderIsoIsometry_hamiltonian`, `orderIsoIsometry_radialVec`,
  `radialSubspace_invariant_of_rank_transitive`, `vacuum_pow_moment_eq_jacobi_of_invariant`,
  `vacuum_aeval_moment_eq_jacobi_of_invariant`

## Source correspondence

- Def. 4.1 (`jacobi-v1.tex`, 303-316): `layerCard`, `radialVec`, `intRadialVec`, `radialSubspace`,
  `radialBasis`, `inner_radialVec`, `orthonormal_radialVec`.
- Prop. 4.2 (`jacobi-v1.tex`, 320-334): `radialProj`, `radialCompression`,
  `isSymmetric_radialCompression`, `jacobiBeta`, `intJacobiBeta`, `radialCompression_radialVec`.
- Def. 4.3, Lem. 4.4, Thm. 4.5 (`\label{thm:beta-formula}`, 341-410): `atomCount`,
  `card_atoms_diamondProd_eq_of_covBy`, `jacobiBeta_eq_sum_covBy`, `jacobiBeta_pos`.
- Prop. 4.6, Cor. 4.7 (`\label{prop:det-rec}`, 415-459): `jacobiMatrixOf`,
  `jacobiDetPoly_succ`, `jacobiResolvent_zero_eq_trailing_div_det`, `hasSum_jacobiResolvent_zero`.
- Rem. 4.8, Lem. 4.9 (`\label{lem:vacuum-moment-compression}`, 461-494): `orderIsoIsometry`,
  `radialSubspace_invariant_of_rank_transitive`, `vacuum_pow_moment_eq_jacobi_of_invariant`.

## Formalization Notes

- **Corollary 4.7 (`\label{prop:resolvent}`, `jacobi-v1.tex`, `arXiv:2603.24949v2`, line 453)**:
  The source states $G(t) = \langle \rho_0, (I - tJ)^{-1}\rho_0 \rangle = D_{r-1}(t)/D_r(t)$, where
  $D_k(t) = \det(I - tJ_k)$ uses the *leading* principal minor. Cramer's rule gives
  $((I - tJ)^{-1})_{0,0} = \det(I - t J_{[1..r]}) / D_r(t)$ via the *trailing* $r\times r$ minor
  (`jacobiResolvent_zero_eq_trailing_div_det`), while $D_{r-1}(t)/D_r(t) = ((I - tJ)^{-1})_{r,r}$
  (`jacobiResolvent_last_eq_leading_div_det`). They coincide under palindromic symmetry
  $\beta_{r-1-k} = \beta_k$ (`jacobiResolvent_zero_eq_leading_div_det_of_symm`) and differ for
  $r = 2$ with $\beta_0^2 \neq \beta_1^2$ (`jacobiResolvent_zero_ne_leading_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2603_24949

/-! ### 1. Layer Cardinalities, Radial Vectors, and Orthogonal Projection -/

section RadialVectors

/-- Number of elements $n_k = |L_k|$ of rank `k` in a finite preorder `L`. -/
noncomputable def layerCard (L : Type*) [Preorder L] [Fintype L] (k : ℕ) : ℕ :=
  (rankLayer L k).card

/-- Definitional formula for `layerCard`. -/
lemma layerCard_def (L : Type*) [Preorder L] [Fintype L] (k : ℕ) :
    layerCard L k = (rankLayer L k).card := rfl

/-- At rank `0`, the layer cardinality equals `1` since $L_0 = \{\bot\}$. -/
@[simp, grind =]
theorem layerCard_zero (L : Type*) [PartialOrder L] [OrderBot L] [Fintype L] :
    layerCard L 0 = 1 := by
  have h : rankLayer L 0 = {(⊥ : L)} := by ext x; simp
  rw [layerCard_def, h, Finset.card_singleton]

/-- At the top rank `latticeRank L`, the layer cardinality equals `1` since $L_r = \{\top\}$. -/
theorem layerCard_latticeRank (L : Type*) [PartialOrder L] [OrderTop L] [Fintype L] :
    layerCard L (latticeRank L) = 1 := by
  have h : rankLayer L (latticeRank L) = {(⊤ : L)} := by ext x; simp
  rw [layerCard_def, h, Finset.card_singleton]

/-- Every rank `k ≤ latticeRank L` is nonempty in a finite bounded upper-modular lattice. -/
theorem layerCard_pos (L : Type*) [Lattice L] [BoundedOrder L] [Fintype L]
    [IsUpperModularLattice L] {k : ℕ} (hk : k ≤ latticeRank L) : 0 < layerCard L k := by
  obtain ⟨x, hx⟩ := exists_rk_eq (L := L) hk; exact Finset.card_pos.mpr ⟨x, mem_rankLayer.mpr hx⟩

/-- Above the lattice rank, every rank layer has cardinality `0`. -/
theorem layerCard_eq_zero_of_gt (L : Type*) [PartialOrder L] [OrderTop L] [Fintype L] {k : ℕ}
    (hk : latticeRank L < k) : layerCard L k = 0 := by
  rw [layerCard_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro x hx; have := rk_le_latticeRank x; rw [mem_rankLayer] at hx; omega

/-- Normalized rank-radial vector $\rho_k = n_k^{-1/2} \sum_{x \in L_k} e_x$. -/
noncomputable def radialVec (L : Type*) [Preorder L] [Fintype L] (k : ℕ) :
    EuclideanSpace ℝ L :=
  ((Real.sqrt (layerCard L k))⁻¹ : ℝ) • ∑ x ∈ rankLayer L k, basisVec x

/-- Definitional formula for `radialVec`. -/
lemma radialVec_def (L : Type*) [Preorder L] [Fintype L] (k : ℕ) :
    radialVec L k = ((Real.sqrt (layerCard L k))⁻¹ : ℝ) • ∑ x ∈ rankLayer L k, basisVec x := rfl

/-- Above `latticeRank L`, the radial vector vanishes. -/
theorem radialVec_eq_zero_of_gt (L : Type*) [PartialOrder L] [OrderTop L] [Fintype L] {k : ℕ}
    (hk : latticeRank L < k) : radialVec L k = 0 := by
  simp [radialVec_def, Finset.card_eq_zero.mp (layerCard_eq_zero_of_gt L hk)]

/-- Integer-indexed radial vector $\rho_k$, returning `radialVec L k.toNat` for $k \ge 0$ and `0`
for $k < 0$. -/
noncomputable def intRadialVec (L : Type*) [Preorder L] [Fintype L] (k : ℤ) :
    EuclideanSpace ℝ L :=
  if 0 ≤ k then radialVec L k.toNat else 0

/-- On nonnegative integers `k : ℕ`, `intRadialVec L k` equals `radialVec L k`. -/
@[simp, grind =]
lemma intRadialVec_natCast (L : Type*) [Preorder L] [Fintype L] (k : ℕ) :
    intRadialVec L k = radialVec L k := by simp [intRadialVec]

/-- On negative integers `k < 0`, `intRadialVec L k` vanishes. -/
@[simp, grind =]
lemma intRadialVec_of_neg (L : Type*) [Preorder L] [Fintype L] {k : ℤ} (hk : k < 0) :
    intRadialVec L k = 0 := by simp [intRadialVec, hk.not_ge]

/-- Above `latticeRank L`, `intRadialVec L k` vanishes. -/
theorem intRadialVec_eq_zero_of_gt (L : Type*) [PartialOrder L] [OrderTop L] [Fintype L] {k : ℤ}
    (hk : (latticeRank L : ℤ) < k) : intRadialVec L k = 0 := by
  simp only [intRadialVec, show (0 : ℤ) ≤ k by omega, ↓reduceIte]
  exact radialVec_eq_zero_of_gt L (by omega)

/-- The rank-`0` radial vector is `basisVec ⊥`. -/
@[simp]
theorem radialVec_zero (L : Type*) [PartialOrder L] [OrderBot L] [Fintype L] :
    radialVec L 0 = basisVec (⊥ : L) := by
  have h : rankLayer L 0 = {(⊥ : L)} := by ext x; simp
  rw [radialVec_def, layerCard_zero, h]; simp

/-- The top-rank radial vector is `basisVec ⊤`. -/
theorem radialVec_latticeRank (L : Type*) [PartialOrder L] [OrderTop L] [Fintype L] :
    radialVec L (latticeRank L) = basisVec (⊤ : L) := by
  have h : rankLayer L (latticeRank L) = {(⊤ : L)} := by ext x; simp
  rw [radialVec_def, layerCard_latticeRank, h]; simp

/-- Every radial vector `radialVec L k` lies in `rankSubspace L k`. -/
theorem radialVec_mem_rankSubspace (L : Type*) [Preorder L] [Fintype L] (k : ℕ) :
    radialVec L k ∈ rankSubspace L k :=
  Submodule.smul_mem _ _ (Submodule.sum_mem _ fun _ hx ↦
    basisVec_mem_rankSubspace (mem_rankLayer.mp hx))

/-- Inner product of a lattice basis vector with `radialVec L k`. -/
lemma inner_basisVec_radialVec (L : Type*) [Preorder L] [Fintype L] (k : ℕ) (x : L) :
    inner ℝ (basisVec x) (radialVec L k) =
      if rk x = k then (Real.sqrt (layerCard L k))⁻¹ else 0 := by
  classical
  rw [radialVec_def, inner_smul_right, inner_sum]
  simp only [inner_basisVec]
  by_cases hxk : rk x = k
  · rw [Finset.sum_eq_single x]
    · simp [hxk]
    · intro y _ hyx; simp [hyx.symm]
    · intro h; exact (h (mem_rankLayer.mpr hxk)).elim
  · have hsum : (∑ y ∈ rankLayer L k, @ite ℝ (x = y) (Classical.propDecidable _) 1 0) = 0 :=
      Finset.sum_eq_zero fun y hy ↦ by simp [show x ≠ y from fun h ↦ hxk (h ▸ mem_rankLayer.mp hy)]
    simp [hxk, hsum]

/-- Radial vectors of distinct ranks are orthogonal. -/
theorem inner_radialVec_eq_zero_of_ne (L : Type*) [Preorder L] [Fintype L] {k j : ℕ}
    (hkj : k ≠ j) : inner ℝ (radialVec L k) (radialVec L j) = 0 :=
  orthogonalFamily_rankSubspace L hkj ⟨_, radialVec_mem_rankSubspace L k⟩
    ⟨_, radialVec_mem_rankSubspace L j⟩

/-- Orthonormality of radial vectors up to `latticeRank L`. -/
theorem inner_radialVec (L : Type*) [Lattice L] [BoundedOrder L] [Fintype L]
    [IsUpperModularLattice L] {k j : ℕ} (hk : k ≤ latticeRank L) (hj : j ≤ latticeRank L) :
    inner ℝ (radialVec L k) (radialVec L j) = if k = j then 1 else 0 := by
  by_cases hkj : k = j
  · subst hkj
    simp only [↓reduceIte]
    nth_rw 1 [radialVec_def]
    rw [inner_smul_left, sum_inner]
    simp only [inner_basisVec_radialVec, starRingEnd_apply, star_trivial]
    have hsum : (∑ x ∈ rankLayer L k,
        if rk x = k then (Real.sqrt (layerCard L k))⁻¹ else 0) =
        (layerCard L k : ℝ) * (Real.sqrt (layerCard L k))⁻¹ := by
      have : ∀ x ∈ rankLayer L k, (if rk x = k then (Real.sqrt (layerCard L k))⁻¹ else 0) =
          (Real.sqrt (layerCard L k))⁻¹ := fun x hx ↦ by simp [mem_rankLayer.mp hx]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, layerCard_def]
    have hpos : (0 : ℝ) < layerCard L k := Nat.cast_pos.mpr (layerCard_pos L hk)
    have hsqrt : Real.sqrt (layerCard L k) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    rw [hsum]; field_simp [hsqrt]
    exact (Real.sq_sqrt hpos.le).symm
  · simp [hkj, inner_radialVec_eq_zero_of_ne L hkj]

/-- The family `{radialVec L i.val}` indexed by `Fin (latticeRank L + 1)` is orthonormal. -/
theorem orthonormal_radialVec (L : Type*) [Lattice L] [BoundedOrder L] [Fintype L]
    [IsUpperModularLattice L] :
    Orthonormal ℝ (fun i : Fin (latticeRank L + 1) ↦ radialVec L i.val) := by
  rw [orthonormal_iff_ite]; intro i j
  rw [inner_radialVec L (Nat.lt_succ_iff.mp i.isLt) (Nat.lt_succ_iff.mp j.isLt)]
  by_cases hij : i = j
  · simp [hij]
  · simp [hij, show i.val ≠ j.val from fun h ↦ hij (Fin.ext h)]

/-- The radial subspace $\mathcal{R} = \mathrm{span}\{\rho_0, \dots, \rho_r\}$. -/
noncomputable def radialSubspace (L : Type*) [Preorder L] [OrderTop L] [Fintype L] :
    Submodule ℝ (EuclideanSpace ℝ L) :=
  Submodule.span ℝ (Set.range fun i : Fin (latticeRank L + 1) ↦ radialVec L i.val)

/-- Definitional formula for `radialSubspace`. -/
lemma radialSubspace_def (L : Type*) [Preorder L] [OrderTop L] [Fintype L] :
    radialSubspace L =
      Submodule.span ℝ (Set.range fun i : Fin (latticeRank L + 1) ↦ radialVec L i.val) := rfl

/-- For `k ≤ latticeRank L`, `radialVec L k` belongs to `radialSubspace L`. -/
lemma radialVec_mem_radialSubspace (L : Type*) [Preorder L] [OrderTop L] [Fintype L] {k : ℕ}
    (hk : k ≤ latticeRank L) : radialVec L k ∈ radialSubspace L :=
  Submodule.subset_span ⟨⟨k, Nat.lt_succ_of_le hk⟩, rfl⟩

/-- Every `intRadialVec L k` belongs to `radialSubspace L`. -/
lemma intRadialVec_mem_radialSubspace (L : Type*) [PartialOrder L] [OrderTop L] [Fintype L]
    (k : ℤ) : intRadialVec L k ∈ radialSubspace L := by
  by_cases hk0 : 0 ≤ k
  · by_cases hkr : k ≤ latticeRank L
    · simp only [intRadialVec, hk0, ↓reduceIte]
      exact radialVec_mem_radialSubspace L (by omega)
    · rw [intRadialVec_eq_zero_of_gt L (not_le.mp hkr)]; exact Submodule.zero_mem _
  · rw [intRadialVec_of_neg L (not_le.mp hk0)]; exact Submodule.zero_mem _

/-- The canonical orthonormal basis of `radialSubspace L` given by the radial vectors. -/
noncomputable def radialBasis (L : Type*) [Lattice L] [BoundedOrder L] [Fintype L]
    [IsUpperModularLattice L] :
    OrthonormalBasis (Fin (latticeRank L + 1)) ℝ (radialSubspace L) :=
  OrthonormalBasis.mk
    (v := fun i : Fin (latticeRank L + 1) ↦
      ⟨radialVec L i.val, radialVec_mem_radialSubspace L (Nat.lt_succ_iff.mp i.isLt)⟩)
    (by rw [orthonormal_iff_ite]
        exact fun i j ↦ (orthonormal_iff_ite.mp (orthonormal_radialVec L)) i j)
    (by rintro ⟨v, hv⟩ -; rw [radialSubspace_def] at hv
        refine Submodule.span_induction (p := fun y hy ↦ (⟨y, hy⟩ : radialSubspace L) ∈
            Submodule.span ℝ (Set.range _))
          (fun _ ⟨i, hi⟩ ↦ Submodule.subset_span ⟨i, Subtype.ext hi⟩)
          (Submodule.zero_mem _) (fun _ _ _ _ ha hb ↦ Submodule.add_mem _ ha hb)
          (fun c _ _ ha ↦ Submodule.smul_mem _ c ha) hv)

/-- Coercion of `radialBasis L i` to `EuclideanSpace ℝ L` is `radialVec L i.val`. -/
@[simp]
lemma coe_radialBasis_apply (L : Type*) [Lattice L] [BoundedOrder L] [Fintype L]
    [IsUpperModularLattice L] (i : Fin (latticeRank L + 1)) :
    (radialBasis L i : EuclideanSpace ℝ L) = radialVec L i.val := by simp [radialBasis]

/-- Orthogonal projection $P_{\mathrm{rad}}$ onto `radialSubspace L`. -/
noncomputable def radialProj (L : Type*) [Preorder L] [OrderTop L] [Fintype L] :
    EuclideanSpace ℝ L →ₗ[ℝ] EuclideanSpace ℝ L :=
  ((radialSubspace L).starProjection).toLinearMap

/-- Definitional formula for `radialProj`. -/
lemma radialProj_def (L : Type*) [Preorder L] [OrderTop L] [Fintype L] :
    radialProj L = ((radialSubspace L).starProjection).toLinearMap := rfl

/-- Every vector in the image of `radialProj L` lies in `radialSubspace L`. -/
@[simp]
lemma radialProj_mem_radialSubspace (L : Type*) [Preorder L] [OrderTop L] [Fintype L]
    (v : EuclideanSpace ℝ L) : radialProj L v ∈ radialSubspace L :=
  (radialSubspace L).starProjection_apply_mem v

/-- The radial projection fixes `radialVec L k` for `k ≤ latticeRank L`. -/
theorem radialProj_radialVec (L : Type*) [Preorder L] [OrderTop L] [Fintype L] {k : ℕ}
    (hk : k ≤ latticeRank L) : radialProj L (radialVec L k) = radialVec L k :=
  Submodule.starProjection_eq_self_iff.mpr (radialVec_mem_radialSubspace L hk)

/-- Explicit expansion of `radialProj L v` in the orthonormal radial basis. -/
theorem radialProj_eq_sum_inner_radialVec (L : Type*) [Lattice L] [BoundedOrder L] [Fintype L]
    [IsUpperModularLattice L] (v : EuclideanSpace ℝ L) :
    radialProj L v =
      ∑ j : Fin (latticeRank L + 1), inner ℝ (radialVec L j.val) v • radialVec L j.val := by
  change (radialSubspace L).starProjection v = _
  refine Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_
  · exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (radialVec_mem_radialSubspace L (Nat.lt_succ_iff.mp j.isLt))
  · rw [Submodule.mem_orthogonal]; intro w hw; rw [radialSubspace_def] at hw
    induction hw using Submodule.span_induction with
    | mem _ hy =>
      obtain ⟨i, rfl⟩ := hy
      rw [real_inner_comm, inner_sub_left, sum_inner]
      have hsum : (∑ j : Fin (latticeRank L + 1),
          inner ℝ (inner ℝ (radialVec L j.val) v • radialVec L j.val) (radialVec L i.val)) =
          inner ℝ v (radialVec L i.val) := by
        simp only [inner_smul_left, starRingEnd_apply, star_trivial]
        rw [Finset.sum_eq_single i]
        · have hself := inner_radialVec L (Nat.lt_succ_iff.mp i.isLt) (Nat.lt_succ_iff.mp i.isLt)
          simp only [↓reduceIte] at hself; rw [hself, mul_one, real_inner_comm]
        · intro j _ hji; rw [inner_radialVec_eq_zero_of_ne L (fun h ↦ hji (Fin.ext h)), mul_zero]
        · simp
      rw [hsum, sub_self]
    | zero => simp
    | add _ _ _ _ ihu ihw => rw [inner_add_left, ihu, ihw, add_zero]
    | smul _ _ _ ihu => rw [inner_smul_left, ihu, mul_zero]

/-- Radial compression $J = P_{\mathrm{rad}} H P_{\mathrm{rad}}$ of the lattice Hamiltonian. -/
noncomputable def radialCompression (L : Type*) [Lattice L] [BoundedOrder L] [Fintype L] :
    EuclideanSpace ℝ L →ₗ[ℝ] EuclideanSpace ℝ L :=
  (radialProj L).comp ((hamiltonian L).comp (radialProj L))

/-- Definitional formula for `radialCompression`. -/
lemma radialCompression_def (L : Type*) [Lattice L] [BoundedOrder L] [Fintype L] :
    radialCompression L = (radialProj L).comp ((hamiltonian L).comp (radialProj L)) := rfl

/-- The radial compression `radialCompression L` is symmetric (self-adjoint). -/
theorem isSymmetric_radialCompression (L : Type*) [Lattice L] [BoundedOrder L] [Fintype L] :
    (radialCompression L).IsSymmetric := by
  intro u v
  change inner ℝ ((radialSubspace L).starProjection (hamiltonian L (radialProj L u))) v =
    inner ℝ u ((radialSubspace L).starProjection (hamiltonian L (radialProj L v)))
  rw [Submodule.inner_starProjection_left_eq_right (radialSubspace L), isSymmetric_hamiltonian L]
  exact Submodule.inner_starProjection_left_eq_right (radialSubspace L) _ _

end RadialVectors

/-! ### 2. Jacobi Coefficients and the Explicit Combinatorial Formula -/

section JacobiCoefficients

/-- The $k$-th Jacobi coefficient $\beta_k = \langle \rho_k, H \rho_{k+1} \rangle$. -/
noncomputable def jacobiBeta (L : Type*) [Lattice L] [BoundedOrder L] [Fintype L] (k : ℕ) : ℝ :=
  inner ℝ (radialVec L k) (hamiltonian L (radialVec L (k + 1)))

/-- Definitional formula for `jacobiBeta`. -/
lemma jacobiBeta_def (L : Type*) [Lattice L] [BoundedOrder L] [Fintype L] (k : ℕ) :
    jacobiBeta L k = inner ℝ (radialVec L k) (hamiltonian L (radialVec L (k + 1))) := rfl

/-- Integer-indexed Jacobi coefficient $\beta_k$, vanishing for $k < 0$. -/
noncomputable def intJacobiBeta (L : Type*) [Lattice L] [BoundedOrder L] [Fintype L] (k : ℤ) :
    ℝ :=
  if 0 ≤ k then jacobiBeta L k.toNat else 0

/-- On nonnegative integers `k : ℕ`, `intJacobiBeta L k` equals `jacobiBeta L k`. -/
@[simp, grind =]
lemma intJacobiBeta_natCast (L : Type*) [Lattice L] [BoundedOrder L] [Fintype L] (k : ℕ) :
    intJacobiBeta L k = jacobiBeta L k := by simp [intJacobiBeta]

/-- On negative integers `k < 0`, `intJacobiBeta L k` vanishes. -/
@[simp, grind =]
lemma intJacobiBeta_of_neg (L : Type*) [Lattice L] [BoundedOrder L] [Fintype L] {k : ℤ}
    (hk : k < 0) : intJacobiBeta L k = 0 := by simp [intJacobiBeta, hk.not_ge]

/-- Boundary convention $\beta_{-1} = 0$. -/
theorem intJacobiBeta_neg_one (L : Type*) [Lattice L] [BoundedOrder L] [Fintype L] :
    intJacobiBeta L (-1) = 0 := intJacobiBeta_of_neg L (by omega)

/-- Above or at `latticeRank L`, `jacobiBeta L k = 0`. -/
theorem jacobiBeta_eq_zero_of_ge (L : Type*) [Lattice L] [BoundedOrder L] [Fintype L] {k : ℕ}
    (hk : latticeRank L ≤ k) : jacobiBeta L k = 0 := by
  rw [jacobiBeta_def, radialVec_eq_zero_of_gt L (Nat.lt_succ_of_le hk), map_zero, inner_zero_right]

/-- Boundary convention $\beta_r = 0$ at $r = \mathrm{latticeRank}\,L$. -/
theorem intJacobiBeta_latticeRank (L : Type*) [Lattice L] [BoundedOrder L] [Fintype L] :
    intJacobiBeta L (latticeRank L) = 0 := by
  rw [intJacobiBeta_natCast]; exact jacobiBeta_eq_zero_of_ge L le_rfl

private lemma inner_radialVec_hamiltonian_radialVec_eq_zero_of_ne (L : Type*) [Lattice L]
    [BoundedOrder L] [Fintype L] [IsUpperModularLattice L] {j k : ℕ}
    (h1 : j + 1 ≠ k) (h2 : k + 1 ≠ j) :
    inner ℝ (radialVec L j) (hamiltonian L (radialVec L k)) = 0 := by
  have hmap := map_hamiltonian_intRankSubspace_le (L := L) k
    ⟨radialVec L k, by rw [intRankSubspace_natCast]; exact radialVec_mem_rankSubspace L k, rfl⟩
  have hle : intRankSubspace L ((k : ℤ) - 1) ⊔ intRankSubspace L ((k : ℤ) + 1) ≤
      (rankSubspace L j)ᗮ := by
    refine sup_le ?_ ?_
    · by_cases hk0 : k = 0
      · subst hk0; rw [Nat.cast_zero, zero_sub, intRankSubspace_of_neg (by omega)]; exact bot_le
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        rw [show (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) by omega]
        intro u hu; rw [intRankSubspace_natCast] at hu; rw [Submodule.mem_orthogonal]; intro v hv
        rw [real_inner_comm]
        exact orthogonalFamily_rankSubspace L (by omega : m ≠ j) ⟨u, hu⟩ ⟨v, hv⟩
    · rw [show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by omega]
      intro u hu; rw [intRankSubspace_natCast] at hu; rw [Submodule.mem_orthogonal]; intro v hv
      rw [real_inner_comm]
      exact orthogonalFamily_rankSubspace L (by omega : k + 1 ≠ j) ⟨u, hu⟩ ⟨v, hv⟩
  have horth := hle hmap
  rw [Submodule.mem_orthogonal] at horth
  exact horth (radialVec L j) (radialVec_mem_rankSubspace L j)

/-- Tridiagonal action of `radialCompression L` on radial basis vectors:
$J\rho_k = \beta_{k-1}\rho_{k-1} + \beta_k\rho_{k+1}$ for $0 \le k \le r$. -/
theorem radialCompression_radialVec (L : Type*) [Lattice L] [BoundedOrder L] [Fintype L]
    [IsUpperModularLattice L] {k : ℕ} (hk : k ≤ latticeRank L) :
    radialCompression L (radialVec L k) =
      intJacobiBeta L ((k : ℤ) - 1) • intRadialVec L ((k : ℤ) - 1) +
        intJacobiBeta L (k : ℤ) • intRadialVec L ((k : ℤ) + 1) := by
  rw [radialCompression_def, LinearMap.comp_apply, LinearMap.comp_apply,
    radialProj_radialVec L hk, radialProj_eq_sum_inner_radialVec]
  have hfilt : ∀ j : Fin (latticeRank L + 1), j.val + 1 ≠ k → k + 1 ≠ j.val →
      inner ℝ (radialVec L j.val) (hamiltonian L (radialVec L k)) • radialVec L j.val = 0 :=
    fun j h1 h2 ↦ by rw [inner_radialVec_hamiltonian_radialVec_eq_zero_of_ne L h1 h2, zero_smul]
  rw [show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by omega, intJacobiBeta_natCast,
    intRadialVec_natCast]
  by_cases hk0 : k = 0
  · subst hk0
    simp only [Nat.cast_zero, zero_sub, intJacobiBeta_neg_one, zero_smul, zero_add]
    by_cases hr0 : latticeRank L = 0
    · rw [Finset.sum_eq_zero (fun j _ ↦ hfilt j (by omega) (by omega)),
        jacobiBeta_eq_zero_of_ge L (by omega), zero_smul]
    · rw [Finset.sum_eq_single ⟨1, by omega⟩]
      · dsimp only; rw [jacobiBeta_def, real_inner_comm, isSymmetric_hamiltonian L]
      · intro j _ hj1; have hne : j.val ≠ 1 := fun h ↦ hj1 (Fin.ext h)
        exact hfilt j (by omega) (by omega)
      · simp
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    rw [Nat.succ_eq_add_one, show (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) by omega,
      intJacobiBeta_natCast, intRadialVec_natCast]
    by_cases hkr : m + 1 = latticeRank L
    · have hge : latticeRank L ≤ m + 1 := by omega
      rw [jacobiBeta_eq_zero_of_ge L hge, zero_smul, add_zero,
        Finset.sum_eq_single ⟨m, by omega⟩]
      · rfl
      · intro j _ hjm; have hne : j.val ≠ m := fun h ↦ hjm (Fin.ext h)
        exact hfilt j (by omega) (by omega)
      · simp
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨m, by omega⟩ : Fin (latticeRank L + 1))),
        Finset.sum_eq_single (⟨m + 2, by omega⟩ : Fin (latticeRank L + 1))]
      · simp only [jacobiBeta_def]; congr 1; rw [real_inner_comm, isSymmetric_hamiltonian L]
      · intro j hj hne; rw [Finset.mem_erase] at hj
        have h1 : j.val ≠ m := fun h ↦ hj.1 (Fin.ext h)
        have h2 : j.val ≠ m + 2 := fun h ↦ hne (Fin.ext h)
        exact hfilt j (by omega) (by omega)
      · intro hmem; exfalso; apply hmem
        rw [Finset.mem_erase]; exact ⟨Fin.ne_of_val_ne (by simp), Finset.mem_univ _⟩

/-- Every diagonal entry of `radialCompression L` in the radial basis vanishes. -/
theorem inner_radialVec_radialCompression_self (L : Type*) [Lattice L] [BoundedOrder L]
    [Fintype L] [IsUpperModularLattice L] (k : ℕ) :
    inner ℝ (radialVec L k) (radialCompression L (radialVec L k)) = 0 := by
  by_cases hk : k ≤ latticeRank L
  · rw [radialCompression_def, LinearMap.comp_apply, LinearMap.comp_apply,
      radialProj_radialVec L hk]
    change inner ℝ (radialVec L k)
      ((radialSubspace L).starProjection (hamiltonian L (radialVec L k))) = 0
    rw [← Submodule.inner_starProjection_left_eq_right (radialSubspace L)]
    change inner ℝ (radialProj L (radialVec L k)) (hamiltonian L (radialVec L k)) = 0
    rw [radialProj_radialVec L hk]
    exact inner_radialVec_hamiltonian_radialVec_eq_zero_of_ne L (by omega) (by omega)
  · rw [radialVec_eq_zero_of_gt L (not_le.mp hk), inner_zero_left]

/-- Number $a(x)$ of atoms below $x \in L$. -/
noncomputable def atomCount {L : Type*} [PartialOrder L] [OrderBot L] [Fintype L] (x : L) : ℕ := by
  classical
  exact (Finset.univ.filter fun p : L ↦ IsAtom p ∧ p ≤ x).card

/-- Definitional formula for `atomCount`. -/
lemma atomCount_def {L : Type*} [PartialOrder L] [OrderBot L] [Fintype L] (x : L) :
    atomCount x = (@Finset.filter L (fun p : L ↦ IsAtom p ∧ p ≤ x)
      (Classical.decPred _) Finset.univ).card := by
  classical
  rw [atomCount]; congr 1; ext p; simp

/-- The bottom element has `0` atoms below it. -/
@[simp]
theorem atomCount_bot {L : Type*} [PartialOrder L] [OrderBot L] [Fintype L] :
    atomCount (⊥ : L) = 0 := by
  classical
  rw [atomCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp; have hp' : IsAtom p ∧ p ≤ (⊥ : L) := by simpa using hp
  exact hp'.1.1 (le_bot_iff.mp hp'.2)

/-- Every atom has `atomCount a = 1`. -/
@[simp]
theorem atomCount_of_isAtom {L : Type*} [PartialOrder L] [OrderBot L] [Fintype L] {a : L}
    (ha : IsAtom a) : atomCount a = 1 := by
  classical
  have hfilt : @Finset.filter L (fun p : L ↦ IsAtom p ∧ p ≤ a) (Classical.decPred _) Finset.univ =
      {a} := by
    ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun ⟨hp, hpa⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨ha, le_rfl⟩⟩
    by_contra hne; exact hp.1 (ha.2 p (lt_of_le_of_ne hpa hne))
  rw [atomCount_def, hfilt, Finset.card_singleton]

/-- The atom count `atomCount` is monotone. -/
theorem atomCount_mono {L : Type*} [PartialOrder L] [OrderBot L] [Fintype L] :
    Monotone (atomCount (L := L)) := by
  intro x y hxy; classical
  rw [atomCount_def, atomCount_def]
  refine Finset.card_le_card fun p hp ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact ⟨hp.1, hp.2.trans hxy⟩

/-- On an atomistic poset, `atomCount` is strictly monotone. -/
theorem atomCount_strictMono {L : Type*} [PartialOrder L] [OrderBot L] [Fintype L]
    [IsAtomistic L] : StrictMono (atomCount (L := L)) := by
  intro x y hxy; classical
  have hnot : ¬ y ≤ x := not_le_of_gt hxy
  rw [le_iff_atom_le_imp] at hnot; push Not at hnot
  obtain ⟨p, hp_atom, hpy, hpx⟩ := hnot
  rw [atomCount_def, atomCount_def]
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun q hq ↦ ?_) |>.mpr
    ⟨p, by simpa using ⟨hp_atom, hpy⟩, fun hm ↦ hpx (by simpa using hm : IsAtom p ∧ p ≤ x).2⟩)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢; exact ⟨hq.1, hq.2.trans hxy.le⟩

/-- Lattice characterization of atoms $p$ satisfying $x \wedge p = \bot$ and $x \vee p = y$ when
$x \lessdot y$. -/
theorem isAtom_inf_bot_sup_eq_iff_le_not_le {L : Type*} [Lattice L] [BoundedOrder L]
    {x y p : L} (hxy : x ⋖ y) :
    (IsAtom p ∧ x ⊓ p = ⊥ ∧ x ⊔ p = y) ↔ (IsAtom p ∧ p ≤ y ∧ ¬ p ≤ x) := by
  refine ⟨fun ⟨hp, hinf, hsup⟩ ↦ ⟨hp, hsup ▸ le_sup_right, fun hpx ↦
    hp.1 (by simpa [inf_eq_right.mpr hpx] using hinf)⟩, fun ⟨hp, hpy, hpx⟩ ↦ ⟨hp, ?_, ?_⟩⟩
  · rcases hp.le_iff.mp inf_le_right with hbot | hp_eq
    · exact hbot
    · exact (hpx (hp_eq ▸ inf_le_left)).elim
  · have hlt : x < x ⊔ p := lt_of_le_of_ne le_sup_left fun h ↦ hpx (h ▸ le_sup_right)
    have hle : x ⊔ p ≤ y := sup_le hxy.le hpy
    exact le_antisymm hle (by_contra fun hnot ↦ hxy.2 hlt (lt_of_le_of_ne hle (fun h ↦ hnot h.ge)))

/-- When $x \lessdot y$, the number of atoms $p$ with $e_x \diamond e_p = e_y$ equals
$a(y) - a(x)$. -/
theorem card_atoms_diamondProd_eq_of_covBy {L : Type*} [Lattice L] [BoundedOrder L] [Fintype L]
    {x y : L} (hxy : x ⋖ y) :
    (@Finset.filter L (fun p ↦ IsAtom p ∧ diamondProd (basisVec x) (basisVec p) = basisVec y)
      (Classical.decPred _) Finset.univ).card = atomCount y - atomCount x := by
  classical
  let Sy := @Finset.filter L (fun p : L ↦ IsAtom p ∧ p ≤ y) (Classical.decPred _) Finset.univ
  let Sx := @Finset.filter L (fun p : L ↦ IsAtom p ∧ p ≤ x) (Classical.decPred _) Finset.univ
  have heq : (@Finset.filter L
      (fun p ↦ IsAtom p ∧ diamondProd (basisVec x) (basisVec p) = basisVec y)
      (Classical.decPred _) Finset.univ) = Sy \ Sx := by
    ext p; simp only [Sy, Sx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      diamondProd_basisVec]
    constructor
    · rintro ⟨hp, hdp⟩; split_ifs at hdp with hinf
      · have hc := (isAtom_inf_bot_sup_eq_iff_le_not_le hxy).mp ⟨hp, hinf, basisVec_injective hdp⟩
        exact ⟨⟨hc.1, hc.2.1⟩, fun h ↦ hc.2.2 h.2⟩
      · exact ((basisVec_ne_zero y) hdp.symm).elim
    · rintro ⟨⟨hp, hpy⟩, hnot⟩
      obtain ⟨_, hinf, hsup⟩ := (isAtom_inf_bot_sup_eq_iff_le_not_le hxy).mpr
        ⟨hp, hpy, fun h ↦ hnot ⟨hp, h⟩⟩
      simp [hp, hinf, hsup]
  have hsub : Sx ⊆ Sy := fun p hp ↦ by
    simp only [Sx, Sy, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact ⟨hp.1, hp.2.trans hxy.le⟩
  rw [atomCount_def y, atomCount_def x, heq, Finset.card_sdiff_of_subset hsub]

private lemma sum_atoms_inner_creationOp {L : Type*} [Lattice L] [BoundedOrder L] [Fintype L]
    [IsUpperModularLattice L] {x y : L} [Decidable (x ⋖ y)] :
    (∑ a ∈ atomsFinset L, inner ℝ (creationOp a (basisVec x)) (basisVec y)) =
      if x ⋖ y then (atomCount y : ℝ) - (atomCount x : ℝ) else 0 := by
  classical
  have hterm : ∀ a : L, inner ℝ (creationOp a (basisVec x)) (basisVec y) =
      if diamondProd (basisVec x) (basisVec a) = basisVec y then (1 : ℝ) else 0 := by
    intro a; rw [creationOp_apply, diamondProd_comm, diamondProd_basisVec]
    by_cases hinf : x ⊓ a = ⊥
    · simp only [hinf, ↓reduceIte, inner_basisVec]
      split_ifs with h1 h2 h3
      · rfl
      · exact (h2 (by simp [h1])).elim
      · exact (h1 (basisVec_injective (by simpa [hinf] using h3))).elim
      · rfl
    · simp only [hinf, ↓reduceIte, inner_zero_left]
      exact (ite_eq_right_iff.mpr fun h ↦ ((basisVec_ne_zero y) h.symm).elim).symm
  simp_rw [hterm]
  by_cases hcov : x ⋖ y
  · simp only [hcov, ↓reduceIte, Finset.sum_boole]
    have hfilt : (atomsFinset L).filter (fun a ↦ diamondProd (basisVec x) (basisVec a) = basisVec y)
        = @Finset.filter L (fun p ↦ IsAtom p ∧ diamondProd (basisVec x) (basisVec p) = basisVec y)
          (Classical.decPred _) Finset.univ := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, mem_atomsFinset, true_and]
    rw [hfilt, card_atoms_diamondProd_eq_of_covBy hcov, Nat.cast_sub (atomCount_mono hcov.le)]
  · simp only [hcov, ↓reduceIte]
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    simp only [ite_eq_right_iff]; intro hdp; rw [diamondProd_basisVec] at hdp
    split_ifs at hdp with hinf
    · exfalso; apply hcov; rw [← basisVec_injective hdp, sup_comm]
      exact IsUpperModularLattice.covBy_sup_of_inf_covBy
        (by rw [inf_comm, hinf]; exact (mem_atomsFinset.mp ha).bot_covBy)
    · exact ((basisVec_ne_zero y) hdp.symm).elim

/-- Explicit combinatorial formula for the Jacobi coefficients:
$\beta_k = (2\sqrt{n_k n_{k+1}})^{-1} \sum_{\mathrm{rk}(x) = k,\, x \lessdot y} (a(y) - a(x))$. -/
theorem jacobiBeta_eq_sum_covBy {L : Type*} [Lattice L] [BoundedOrder L] [Fintype L]
    [IsUpperModularLattice L] {k : ℕ} (hk : k < latticeRank L) :
    jacobiBeta L k =
      (1 / (2 * Real.sqrt ((layerCard L k : ℝ) * (layerCard L (k + 1) : ℝ)))) *
        ∑ xy ∈ @Finset.filter (L × L) (fun xy ↦ rk xy.1 = k ∧ xy.1 ⋖ xy.2)
          (Classical.decPred _) Finset.univ,
          ((atomCount xy.2 : ℝ) - (atomCount xy.1 : ℝ)) := by
  classical
  let A : EuclideanSpace ℝ L →ₗ[ℝ] EuclideanSpace ℝ L := ∑ a ∈ atomsFinset L, creationOp a
  have hA_mem : A (radialVec L (k + 1)) ∈ rankSubspace L (k + 2) := by
    change (∑ a ∈ atomsFinset L, creationOp a) (radialVec L (k + 1)) ∈ rankSubspace L (k + 2)
    rw [LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun a ha ↦ map_creationOp_rankSubspace_le (mem_atomsFinset.mp ha)
      (k + 1) ⟨radialVec L (k + 1), radialVec_mem_rankSubspace L (k + 1), rfl⟩
  have hadj : inner ℝ (LinearMap.adjoint A (radialVec L k)) (radialVec L (k + 1)) = 0 := by
    rw [real_inner_comm, LinearMap.adjoint_inner_right, real_inner_comm]
    exact orthogonalFamily_rankSubspace L (by omega : k ≠ k + 2)
      ⟨_, radialVec_mem_rankSubspace L k⟩ ⟨_, hA_mem⟩
  have hbeta_half : jacobiBeta L k =
      (1 / 2 : ℝ) * inner ℝ (A (radialVec L k)) (radialVec L (k + 1)) := by
    rw [jacobiBeta_def, ← isSymmetric_hamiltonian L, hamiltonian_eq_half_sum_creationOp L]
    change inner ℝ (((1 / 2 : ℝ) • (A + LinearMap.adjoint A)) (radialVec L k)) _ = _
    rw [LinearMap.smul_apply, LinearMap.add_apply, inner_smul_left, inner_add_left, hadj,
      add_zero, starRingEnd_apply, star_trivial]
  have hsumA : ∀ x : L, A (basisVec x) = ∑ a ∈ atomsFinset L, creationOp a (basisVec x) :=
    fun x ↦ LinearMap.sum_apply _ _ _
  have hArad : inner ℝ (A (radialVec L k)) (radialVec L (k + 1)) =
      ((Real.sqrt (layerCard L k))⁻¹ * (Real.sqrt (layerCard L (k + 1)))⁻¹) *
        ∑ x ∈ rankLayer L k, ∑ y ∈ rankLayer L (k + 1),
          ∑ a ∈ atomsFinset L, inner ℝ (creationOp a (basisVec x)) (basisVec y) := by
    rw [radialVec_def L k, radialVec_def L (k + 1), map_smul, inner_smul_left, inner_smul_right,
      starRingEnd_apply, star_trivial, map_sum, sum_inner]
    simp_rw [hsumA, inner_sum, sum_inner]; rw [← mul_assoc]
  have hsum_eq : (∑ x ∈ rankLayer L k, ∑ y ∈ rankLayer L (k + 1),
      ∑ a ∈ atomsFinset L, inner ℝ (creationOp a (basisVec x)) (basisVec y)) =
      ∑ xy ∈ @Finset.filter (L × L) (fun xy ↦ rk xy.1 = k ∧ xy.1 ⋖ xy.2)
        (Classical.decPred _) Finset.univ, ((atomCount xy.2 : ℝ) - (atomCount xy.1 : ℝ)) := by
    simp_rw [sum_atoms_inner_creationOp]; rw [← Finset.sum_product']
    have hprod_filt : (∑ xy ∈ (rankLayer L k ×ˢ rankLayer L (k + 1)).filter (fun xy ↦ xy.1 ⋖ xy.2),
        ((atomCount xy.2 : ℝ) - (atomCount xy.1 : ℝ))) =
        ∑ xy ∈ @Finset.filter (L × L) (fun xy ↦ rk xy.1 = k ∧ xy.1 ⋖ xy.2)
          (Classical.decPred _) Finset.univ, ((atomCount xy.2 : ℝ) - (atomCount xy.1 : ℝ)) := by
      congr 1; ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_product, mem_rankLayer, Finset.mem_univ, true_and]
      exact ⟨fun ⟨⟨hx, _⟩, hcov⟩ ↦ ⟨hx, hcov⟩,
        fun ⟨hx, hcov⟩ ↦ ⟨⟨hx, (rk_covBy hcov).trans (congrArg (· + 1) hx)⟩, hcov⟩⟩
    rw [← hprod_filt, Finset.sum_filter]
  have hpos : (0 : ℝ) < (layerCard L k : ℝ) * (layerCard L (k + 1) : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (layerCard_pos L hk.le)) (Nat.cast_pos.mpr (layerCard_pos L hk))
  have hden : 2 * Real.sqrt ((layerCard L k : ℝ) * (layerCard L (k + 1) : ℝ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hpos).ne'
  rw [hbeta_half, hArad, hsum_eq,
    show (Real.sqrt (layerCard L k))⁻¹ * (Real.sqrt (layerCard L (k + 1)))⁻¹ =
      (Real.sqrt ((layerCard L k : ℝ) * (layerCard L (k + 1) : ℝ)))⁻¹ by
      rw [Real.sqrt_mul (Nat.cast_nonneg _), mul_inv], ← mul_assoc]
  congr 1; rw [eq_div_iff hden]
  rw [show ∀ x : ℝ, (1 / 2 : ℝ) * x⁻¹ * (2 * x) = x⁻¹ * x * (1 / 2 * 2) from fun _ ↦ by ring,
    inv_mul_cancel₀ (Real.sqrt_pos.mpr hpos).ne', one_mul]; norm_num

/-- Every Jacobi coefficient $\beta_k$ is nonnegative. -/
theorem jacobiBeta_nonneg (L : Type*) [Lattice L] [BoundedOrder L] [Fintype L]
    [IsUpperModularLattice L] (k : ℕ) : 0 ≤ jacobiBeta L k := by
  by_cases hk : k < latticeRank L
  · rw [jacobiBeta_eq_sum_covBy hk]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun xy hxy ↦ ?_)
    have hxy' : rk xy.1 = k ∧ xy.1 ⋖ xy.2 := by simpa using hxy
    have hle : (atomCount xy.1 : ℝ) ≤ (atomCount xy.2 : ℝ) :=
      Nat.cast_le.mpr (atomCount_mono hxy'.2.le)
    linarith
  · rw [jacobiBeta_eq_zero_of_ge L (not_lt.mp hk)]

/-- On a finite geometric lattice (`IsUpperModularLattice`, `IsAtomistic`), every Jacobi
coefficient $\beta_k$ for $k < \mathrm{latticeRank}\,L$ is strictly positive. -/
theorem jacobiBeta_pos (L : Type*) [Lattice L] [BoundedOrder L] [Fintype L]
    [IsUpperModularLattice L] [IsAtomistic L] {k : ℕ} (hk : k < latticeRank L) :
    0 < jacobiBeta L k := by
  classical
  rw [jacobiBeta_eq_sum_covBy hk]
  have hk_pos : (0 : ℝ) < layerCard L k := Nat.cast_pos.mpr (layerCard_pos L hk.le)
  have hk1_pos : (0 : ℝ) < layerCard L (k + 1) := Nat.cast_pos.mpr (layerCard_pos L hk)
  obtain ⟨x, hx⟩ := exists_rk_eq (L := L) hk.le
  have hx_lt : x < ⊤ := lt_of_le_of_ne le_top fun h ↦ by
    have : rk x = latticeRank L := h ▸ rfl; omega
  let S : Finset L := Finset.univ.filter (fun y : L ↦ x < y)
  have hS_top : ⊤ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_lt⟩
  obtain ⟨y, hyS, hy_min⟩ := Finset.exists_min_image S rk ⟨⊤, hS_top⟩
  have hxy_lt : x < y := (Finset.mem_filter.mp hyS).2
  have hxy_cov : x ⋖ y := ⟨hxy_lt, fun z hxz hzy ↦ by
    have := hy_min z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxz⟩)
    have := rk_strictMono hzy; omega⟩
  have hterm : (0 : ℝ) < (atomCount y : ℝ) - (atomCount x : ℝ) := by
    have : (atomCount x : ℝ) < (atomCount y : ℝ) := Nat.cast_lt.mpr (atomCount_strictMono hxy_lt)
    linarith
  refine mul_pos (by positivity) (Finset.sum_pos' (fun xy hxy ↦ ?_)
    ⟨(x, y), by simpa using ⟨hx, hxy_cov⟩, hterm⟩)
  have hxy' : rk xy.1 = k ∧ xy.1 ⋖ xy.2 := by simpa using hxy
  have : (atomCount xy.1 : ℝ) ≤ (atomCount xy.2 : ℝ) :=
    Nat.cast_le.mpr (atomCount_mono hxy'.2.le)
  linarith

end JacobiCoefficients

/-! ### 3. Jacobi Matrix, Continuant Recurrence, and Resolvent -/

section JacobiMatrix

/-- Symmetric tridiagonal $(r+1)\times(r+1)$ Jacobi matrix associated with off-diagonal sequence
`β : ℕ → ℝ`. -/
def jacobiMatrixOf (r : ℕ) (β : ℕ → ℝ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
  Matrix.of fun i j ↦
    if i.val + 1 = j.val then β i.val
    else if j.val + 1 = i.val then β j.val
    else 0

/-- Definitional entry formula for `jacobiMatrixOf`. -/
lemma jacobiMatrixOf_apply (r : ℕ) (β : ℕ → ℝ) (i j : Fin (r + 1)) :
    jacobiMatrixOf r β i j =
      if i.val + 1 = j.val then β i.val
      else if j.val + 1 = i.val then β j.val
      else 0 := rfl

/-- Every `jacobiMatrixOf r β` is symmetric. -/
theorem jacobiMatrixOf_isSymm (r : ℕ) (β : ℕ → ℝ) : (jacobiMatrixOf r β).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, jacobiMatrixOf_apply, jacobiMatrixOf_apply]
  split_ifs <;> first | rfl | omega

/-- The radial Jacobi matrix $J$ of a finite bounded lattice $L$. -/
noncomputable def latticeJacobiMatrix (L : Type*) [Lattice L] [BoundedOrder L] [Fintype L] :
    Matrix (Fin (latticeRank L + 1)) (Fin (latticeRank L + 1)) ℝ :=
  jacobiMatrixOf (latticeRank L) (jacobiBeta L)

/-- Matrix representation of `radialCompression L` in the radial basis `{radialVec L i.val}`. -/
theorem inner_radialVec_radialCompression_radialVec (L : Type*) [Lattice L] [BoundedOrder L]
    [Fintype L] [IsUpperModularLattice L] (i j : Fin (latticeRank L + 1)) :
    inner ℝ (radialVec L i.val) (radialCompression L (radialVec L j.val)) =
      latticeJacobiMatrix L i j := by
  have hi : i.val ≤ latticeRank L := Nat.lt_succ_iff.mp i.isLt
  have hj : j.val ≤ latticeRank L := Nat.lt_succ_iff.mp j.isLt
  rw [radialCompression_radialVec L hj, inner_add_right, inner_smul_right, inner_smul_right,
    latticeJacobiMatrix, jacobiMatrixOf_apply]
  have h1 : intJacobiBeta L ((j.val : ℤ) - 1) *
      inner ℝ (radialVec L i.val) (intRadialVec L ((j.val : ℤ) - 1)) =
      if i.val + 1 = j.val then jacobiBeta L i.val else 0 := by
    by_cases hj0 : j.val = 0
    · simp [hj0]
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hj0
      have hmj : j.val = m + 1 := hm
      rw [show ((j.val : ℤ) - 1) = (m : ℤ) by omega, intJacobiBeta_natCast, intRadialVec_natCast,
        inner_radialVec L hi (by omega)]
      by_cases h : i.val + 1 = j.val
      · simp [show i.val = m by omega, hmj]
      · simp [h, show i.val ≠ m by omega]
  have h2 : intJacobiBeta L (j.val : ℤ) *
      inner ℝ (radialVec L i.val) (intRadialVec L ((j.val : ℤ) + 1)) =
      if j.val + 1 = i.val then jacobiBeta L j.val else 0 := by
    rw [show ((j.val : ℤ) + 1) = ((j.val + 1 : ℕ) : ℤ) by omega, intJacobiBeta_natCast,
      intRadialVec_natCast]
    by_cases hjm : j.val + 1 ≤ latticeRank L
    · rw [inner_radialVec L hi hjm]
      by_cases h : j.val + 1 = i.val
      · simp [← h]
      · simp [h, show i.val ≠ j.val + 1 from fun h0 ↦ h h0.symm]
    · rw [jacobiBeta_eq_zero_of_ge L (by omega), zero_mul]
      simp [show ¬ j.val + 1 = i.val by omega]
  rw [h1, h2]
  by_cases h1' : i.val + 1 = j.val
  · simp only [h1', show ¬ j.val + 1 = i.val by omega, ↓reduceIte, add_zero]
  · by_cases h2' : j.val + 1 = i.val <;> simp only [h1', h2', ↓reduceIte, zero_add]

/-- Leading $(k+1)\times(k+1)$ principal minor $J_k$ of `jacobiMatrixOf r β`. -/
def leadingJacobiMinor (r : ℕ) (β : ℕ → ℝ) (k : ℕ) (hk : k ≤ r) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  (jacobiMatrixOf r β).submatrix (Fin.castLE (Nat.add_le_add_right hk 1))
    (Fin.castLE (Nat.add_le_add_right hk 1))

/-- The leading $(k+1)\times(k+1)$ minor of `jacobiMatrixOf r β` is `jacobiMatrixOf k β`. -/
@[simp]
theorem leadingJacobiMinor_eq (r : ℕ) (β : ℕ → ℝ) (k : ℕ) (hk : k ≤ r) :
    leadingJacobiMinor r β k hk = jacobiMatrixOf k β := by ext i j; rfl

/-- Trailing (lower-right) $r \times r$ principal minor of `jacobiMatrixOf r β` obtained by
deleting row `0` and column `0`. -/
def trailingJacobiMinor (r : ℕ) (β : ℕ → ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  (jacobiMatrixOf r β).submatrix Fin.succ Fin.succ

/-- The trailing $(m+1) \times (m+1)$ principal minor of `jacobiMatrixOf (m + 1) β` equals
`jacobiMatrixOf m (fun k ↦ β (k + 1))`. -/
theorem trailingJacobiMinor_succ (m : ℕ) (β : ℕ → ℝ) :
    trailingJacobiMinor (m + 1) β = jacobiMatrixOf m (fun k ↦ β (k + 1)) := by
  ext i j; simp [trailingJacobiMinor, jacobiMatrixOf]

/-- Determinant polynomial $D_k(t) = \det(I - t J_k)$ for $k \ge 0$ and $D_k(t) = 1$ for
$k < 0$. -/
noncomputable def jacobiDetPoly (β : ℕ → ℝ) (k : ℤ) : Polynomial ℝ :=
  if k < 0 then 1
  else (1 - (Polynomial.X : Polynomial ℝ) •
    (jacobiMatrixOf k.toNat β).map (Polynomial.C : ℝ →+* Polynomial ℝ)).det

/-- Real evaluation $D_k(t) = \det(I - t J_k)$ for $k \ge 0$ and $1$ for $k < 0$. -/
noncomputable def jacobiDetEval (β : ℕ → ℝ) (k : ℤ) (t : ℝ) : ℝ :=
  if k < 0 then 1 else (1 - t • jacobiMatrixOf k.toNat β).det

private lemma jacobiDetPoly_natCast (β : ℕ → ℝ) (n : ℕ) :
    jacobiDetPoly β n = (1 - (Polynomial.X : Polynomial ℝ) •
      (jacobiMatrixOf n β).map (Polynomial.C : ℝ →+* Polynomial ℝ)).det := by
  simp [jacobiDetPoly]

/-- Evaluating `jacobiDetPoly β k` at `t` recovers `jacobiDetEval β k t`. -/
theorem jacobiDetPoly_eval (β : ℕ → ℝ) (k : ℤ) (t : ℝ) :
    (jacobiDetPoly β k).eval t = jacobiDetEval β k t := by
  by_cases hk : k < 0
  · simp [jacobiDetPoly, jacobiDetEval, hk]
  · simp only [jacobiDetPoly, jacobiDetEval, hk, ↓reduceIte]
    change (Polynomial.evalRingHom t) (1 - (Polynomial.X : Polynomial ℝ) •
      (jacobiMatrixOf k.toNat β).map (Polynomial.C : ℝ →+* Polynomial ℝ)).det = _
    rw [RingHom.map_det]; congr 1; ext i j; simp [Matrix.one_apply]
    split_ifs <;> simp [mul_comm]

/-- Base case $D_{-1}(t) = 1$ as a polynomial. -/
@[simp]
theorem jacobiDetPoly_neg_one (β : ℕ → ℝ) : jacobiDetPoly β (-1) = 1 := by simp [jacobiDetPoly]

/-- Base case $D_{-1}(t) = 1$ as a real function. -/
@[simp]
theorem jacobiDetEval_neg_one (β : ℕ → ℝ) (t : ℝ) : jacobiDetEval β (-1) t = 1 := by
  simp [jacobiDetEval]

/-- Base case $D_0(t) = 1$ as a polynomial. -/
@[simp]
theorem jacobiDetPoly_zero (β : ℕ → ℝ) : jacobiDetPoly β 0 = 1 := by
  rw [← Nat.cast_zero, jacobiDetPoly_natCast, Matrix.det_fin_one]; simp [jacobiMatrixOf]

/-- Base case $D_0(t) = 1$ as a real function. -/
@[simp]
theorem jacobiDetEval_zero (β : ℕ → ℝ) (t : ℝ) : jacobiDetEval β 0 t = 1 := by
  rw [← jacobiDetPoly_eval, jacobiDetPoly_zero, Polynomial.eval_one]

/-- Continuant determinant recurrence $D_{k+1} = D_k - \beta_k^2 X^2 D_{k-1}$ in
`Polynomial ℝ`. -/
theorem jacobiDetPoly_succ (β : ℕ → ℝ) (k : ℕ) :
    jacobiDetPoly β (k + 1) =
      jacobiDetPoly β k -
        Polynomial.C (β k ^ 2) * Polynomial.X ^ 2 * jacobiDetPoly β ((k : ℤ) - 1) := by
  cases k with
  | zero =>
    rw [Nat.cast_zero, zero_add, zero_sub, jacobiDetPoly_zero, jacobiDetPoly_neg_one, mul_one,
      show (1 : ℤ) = ((1 : ℕ) : ℤ) by rfl, jacobiDetPoly_natCast, Matrix.det_fin_two]
    simp [jacobiMatrixOf_apply, map_pow]; ring
  | succ m =>
    set k := m + 1
    rw [show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by omega, show ((k : ℤ) - 1) = (m : ℤ) by omega,
      jacobiDetPoly_natCast, jacobiDetPoly_natCast, jacobiDetPoly_natCast]
    let A : Matrix (Fin (k + 2)) (Fin (k + 2)) (Polynomial ℝ) :=
      1 - (Polynomial.X : Polynomial ℝ) •
        (jacobiMatrixOf (k + 1) β).map (Polynomial.C : ℝ →+* Polynomial ℝ)
    change A.det = _
    rw [Matrix.det_succ_row A (Fin.last (k + 1))]
    let j1 : Fin (k + 2) := (Fin.last k).castSucc; let j2 : Fin (k + 2) := Fin.last (k + 1)
    have hsum : (∑ j : Fin (k + 2), (-1 : Polynomial ℝ) ^ ((Fin.last (k + 1) : ℕ) + (j : ℕ)) *
        A (Fin.last (k + 1)) j * (A.submatrix (Fin.last (k + 1)).succAbove j.succAbove).det) =
        (-1 : Polynomial ℝ) ^ ((Fin.last (k + 1) : ℕ) + (j2 : ℕ)) * A (Fin.last (k + 1)) j2 *
          (A.submatrix (Fin.last (k + 1)).succAbove j2.succAbove).det +
        (-1 : Polynomial ℝ) ^ ((Fin.last (k + 1) : ℕ) + (j1 : ℕ)) * A (Fin.last (k + 1)) j1 *
          (A.submatrix (Fin.last (k + 1)).succAbove j1.succAbove).det := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j2)]
      refine congrArg _ (Finset.sum_eq_single j1 (fun j hj hne ↦ ?_) fun h ↦
        (h (Finset.mem_erase.mpr ⟨Fin.ne_of_lt (by simp [j1, j2]), Finset.mem_univ _⟩)).elim)
      have hjv1 : j.val ≠ k + 1 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
      have hjv2 : j.val ≠ k := fun h ↦ hne (Fin.ext h)
      have hA0 : A (Fin.last (k + 1)) j = 0 := by
        dsimp only [A]; rw [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
          Matrix.map_apply, jacobiMatrixOf_apply]
        simp only [Fin.ext_iff, Fin.val_last, show k + 1 ≠ j.val by omega,
          show k + 1 + 1 ≠ j.val by omega, show j.val + 1 ≠ k + 1 by omega, ↓reduceIte]; simp
      rw [hA0, mul_zero, zero_mul]
    have hterm2 : (-1 : Polynomial ℝ) ^ ((Fin.last (k + 1) : ℕ) + (j2 : ℕ)) *
        A (Fin.last (k + 1)) j2 *
        (A.submatrix (Fin.last (k + 1)).succAbove j2.succAbove).det =
        (1 - (Polynomial.X : Polynomial ℝ) •
          (jacobiMatrixOf k β).map (Polynomial.C : ℝ →+* Polynomial ℝ)).det := by
      have hsign : (-1 : Polynomial ℝ) ^ ((Fin.last (k + 1) : ℕ) + (j2 : ℕ)) = 1 := by
        simp only [j2, Fin.val_last, ← two_mul]; exact (even_two_mul _).neg_one_pow
      have hsub : A.submatrix (Fin.last (k + 1)).succAbove j2.succAbove =
          1 - (Polynomial.X : Polynomial ℝ) •
            (jacobiMatrixOf k β).map (Polynomial.C : ℝ →+* Polynomial ℝ) := by
        refine Matrix.ext fun i j ↦ ?_; dsimp only [A, j2]
        rw [Matrix.submatrix_apply, Fin.succAbove_last,
          Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply,
          jacobiMatrixOf_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
          Matrix.map_apply, jacobiMatrixOf_apply]
        simp only [Fin.castSucc_inj, Fin.val_castSucc]
      rw [hsign, show A (Fin.last (k + 1)) j2 = 1 by simp [A, j2, jacobiMatrixOf],
        hsub, one_mul, one_mul]
    have hterm1 : (-1 : Polynomial ℝ) ^ ((Fin.last (k + 1) : ℕ) + (j1 : ℕ)) *
        A (Fin.last (k + 1)) j1 *
        (A.submatrix (Fin.last (k + 1)).succAbove j1.succAbove).det =
        -(Polynomial.C (β k ^ 2) * Polynomial.X ^ 2 * (1 - (Polynomial.X : Polynomial ℝ) •
          (jacobiMatrixOf m β).map (Polynomial.C : ℝ →+* Polynomial ℝ)).det) := by
      let B := A.submatrix (Fin.last (k + 1)).succAbove j1.succAbove
      have hj1_last : j1.succAbove (Fin.last k) = Fin.last (k + 1) := by simp [Fin.succAbove, j1]
      have hj1_cs : ∀ i : Fin k, j1.succAbove (Fin.castSucc i) = i.castSucc.castSucc := fun i ↦ by
        simp [Fin.succAbove, j1, Fin.lt_def, i.isLt]
      have hB_det : B.det = (-1 : Polynomial ℝ) ^ ((Fin.last k : ℕ) + (Fin.last k : ℕ)) *
          B (Fin.last k) (Fin.last k) *
          (B.submatrix (Fin.last k).succAbove (Fin.last k).succAbove).det := by
        rw [Matrix.det_succ_column B (Fin.last k), Finset.sum_eq_single (Fin.last k)]
        · intro i _ hi
          have : i.val < k := by have := i.isLt; have : i.val ≠ k := fun h ↦ hi (Fin.ext h); omega
          have hB0 : B i (Fin.last k) = 0 := by
            dsimp only [B, A]; rw [Matrix.submatrix_apply, Fin.succAbove_last, hj1_last,
              Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply,
              jacobiMatrixOf_apply]
            simp only [Fin.ext_iff, Fin.val_last, Fin.val_castSucc, show i.val ≠ k + 1 by omega,
              show i.val + 1 ≠ k + 1 by omega, show k + 1 + 1 ≠ i.val by omega, ↓reduceIte]; simp
          rw [hB0, mul_zero, zero_mul]
        · simp
      have hB_sub : B.submatrix (Fin.last k).succAbove (Fin.last k).succAbove =
          1 - (Polynomial.X : Polynomial ℝ) •
            (jacobiMatrixOf m β).map (Polynomial.C : ℝ →+* Polynomial ℝ) := by
        refine Matrix.ext fun i j ↦ ?_; dsimp only [B, A]
        rw [Matrix.submatrix_apply, Matrix.submatrix_apply, Fin.succAbove_last,
          Fin.succAbove_last, hj1_cs, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
          Matrix.map_apply, jacobiMatrixOf_apply, Matrix.sub_apply, Matrix.one_apply,
          Matrix.smul_apply, Matrix.map_apply, jacobiMatrixOf_apply]
        simp only [Fin.castSucc_inj, Fin.val_castSucc]
      have hB_kk : B (Fin.last k) (Fin.last k) = -(Polynomial.X * Polynomial.C (β k)) := by
        dsimp only [B, A]; rw [Matrix.submatrix_apply, Fin.succAbove_last, hj1_last,
          Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply,
          jacobiMatrixOf_apply]
        simp only [Fin.ext_iff, Fin.val_last, Fin.val_castSucc, show k ≠ k + 1 by omega,
          ↓reduceIte, zero_sub, smul_eq_mul]
      have hA_lk : A (Fin.last (k + 1)) j1 = -(Polynomial.X * Polynomial.C (β k)) := by
        dsimp only [A, j1]; rw [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
          Matrix.map_apply, jacobiMatrixOf_apply]
        simp only [Fin.ext_iff, Fin.val_last, Fin.val_castSucc, show k + 1 ≠ k by omega,
          show k + 1 + 1 ≠ k by omega, ↓reduceIte, zero_sub, smul_eq_mul]
      have hsign1 : (-1 : Polynomial ℝ) ^ ((Fin.last (k + 1) : ℕ) + (j1 : ℕ)) = -1 := by
        simp only [j1, Fin.val_last, Fin.val_castSucc, show k + 1 + k = 2 * k + 1 by omega,
          pow_add, pow_mul]; norm_num
      have hsign2 : (-1 : Polynomial ℝ) ^ ((Fin.last k : ℕ) + (Fin.last k : ℕ)) = 1 := by
        simp only [Fin.val_last, ← two_mul]; exact (even_two_mul _).neg_one_pow
      rw [hB_det, hB_sub, hB_kk, hA_lk, hsign1, hsign2]; simp only [map_pow]; ring
    rw [hsum, hterm2, hterm1]; ring

/-- Continuant determinant recurrence $D_{k+1}(t) = D_k(t) - \beta_k^2 t^2 D_{k-1}(t)$ in
$\mathbb{R}$. -/
theorem jacobiDetEval_succ (β : ℕ → ℝ) (k : ℕ) (t : ℝ) :
    jacobiDetEval β (k + 1) t =
      jacobiDetEval β k t - β k ^ 2 * t ^ 2 * jacobiDetEval β ((k : ℤ) - 1) t := by
  rw [← jacobiDetPoly_eval, ← jacobiDetPoly_eval, ← jacobiDetPoly_eval]
  simpa [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow] using
    congrArg (Polynomial.eval t) (jacobiDetPoly_succ β k)

/-- True $(0,0)$-resolvent formula:
$((I - tJ)^{-1})_{0,0} = \det(I - t J_{[1..r]}) / D_r(t)$ via the trailing $r\times r$ minor. -/
theorem jacobiResolvent_zero_eq_trailing_div_det (r : ℕ) (β : ℕ → ℝ) (t : ℝ)
    (hdet : jacobiDetEval β r t ≠ 0) :
    (1 - t • jacobiMatrixOf r β)⁻¹ 0 0 =
      (1 - t • trailingJacobiMinor r β).det / jacobiDetEval β r t := by
  have hdet_mat : (1 - t • jacobiMatrixOf r β).det = jacobiDetEval β r t := by simp [jacobiDetEval]
  rw [Matrix.nonsing_inv_apply _ (hdet_mat ▸ hdet.isUnit), Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_fin_succ_eq_det_submatrix]
  simp only [Fin.val_zero, add_zero, pow_zero, one_mul, Fin.succAbove_zero]
  have hsub : (1 - t • jacobiMatrixOf r β).submatrix Fin.succ Fin.succ =
      1 - t • trailingJacobiMinor r β := by ext i j; simp [trailingJacobiMinor, Matrix.one_apply]
  rw [hsub, Units.val_inv_eq_inv_val, IsUnit.unit_spec, hdet_mat, div_eq_inv_mul]

/-- Determinant of the $0 \times 0$ trailing minor factor at $r = 0$ is `1`. -/
theorem det_one_sub_smul_trailingJacobiMinor_zero (β : ℕ → ℝ) (t : ℝ) :
    (1 - t • trailingJacobiMinor 0 β).det = 1 := Matrix.det_isEmpty

/-- Determinant of `(1 - t • trailingJacobiMinor (m + 1) β)` in terms of shifted `jacobiDetEval`. -/
theorem det_one_sub_smul_trailingJacobiMinor_succ (m : ℕ) (β : ℕ → ℝ) (t : ℝ) :
    (1 - t • trailingJacobiMinor (m + 1) β).det = jacobiDetEval (fun k ↦ β (k + 1)) m t := by
  rw [trailingJacobiMinor_succ]; simp [jacobiDetEval]

/-- Top-rank $(r,r)$-resolvent formula:
$((I - tJ)^{-1})_{r,r} = D_{r-1}(t) / D_r(t)$ via the leading $r\times r$ minor. -/
theorem jacobiResolvent_last_eq_leading_div_det (r : ℕ) (β : ℕ → ℝ) (t : ℝ)
    (hdet : jacobiDetEval β r t ≠ 0) :
    (1 - t • jacobiMatrixOf r β)⁻¹ (Fin.last r) (Fin.last r) =
      jacobiDetEval β ((r : ℤ) - 1) t / jacobiDetEval β r t := by
  have hdet_mat : (1 - t • jacobiMatrixOf r β).det = jacobiDetEval β r t := by simp [jacobiDetEval]
  rw [Matrix.nonsing_inv_apply _ (hdet_mat ▸ hdet.isUnit), Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_fin_succ_eq_det_submatrix]
  have hsign : (-1 : ℝ) ^ ((Fin.last r : ℕ) + (Fin.last r : ℕ)) = 1 := by
    simp only [Fin.val_last, ← two_mul]; exact (even_two_mul _).neg_one_pow
  rw [hsign, one_mul, Fin.succAbove_last]
  have hsub_det : ((1 - t • jacobiMatrixOf r β).submatrix Fin.castSucc Fin.castSucc).det =
      jacobiDetEval β ((r : ℤ) - 1) t := by
    cases r with
    | zero => simp [Matrix.det_isEmpty]
    | succ m =>
      rw [show (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) by omega]
      simp only [jacobiDetEval, show ¬((m : ℤ) < 0) by omega, ↓reduceIte, Int.toNat_natCast]
      congr 1; ext i j; simp [Matrix.one_apply, jacobiMatrixOf, Fin.ext_iff]
  rw [hsub_det, Units.val_inv_eq_inv_val, IsUnit.unit_spec, hdet_mat, div_eq_inv_mul]

/-- Under palindromic symmetry $\beta_{r-1-k} = \beta_k$, the trailing and leading $r\times r$
minor determinants coincide. -/
theorem trailingJacobiMinor_det_eq_leading_of_symm (r : ℕ) (β : ℕ → ℝ) (t : ℝ)
    (hsym : ∀ k < r, β (r - 1 - k) = β k) :
    (1 - t • trailingJacobiMinor r β).det = jacobiDetEval β ((r : ℤ) - 1) t := by
  cases r with
  | zero => simp [Matrix.det_isEmpty]
  | succ m =>
    rw [det_one_sub_smul_trailingJacobiMinor_succ, show (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) by omega]
    simp only [jacobiDetEval, show ¬((m : ℤ) < 0) by omega, ↓reduceIte, Int.toNat_natCast]
    rw [← Matrix.det_submatrix_equiv_self Fin.revPerm (1 - t • jacobiMatrixOf m β)]
    congr 1; ext i j; have hi := i.isLt; have hj := j.isLt
    simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
      Fin.revPerm_apply, Fin.rev_inj, smul_eq_mul]
    congr 2; simp only [jacobiMatrixOf_apply, Fin.val_rev]
    by_cases h1 : i.val + 1 = j.val
    · have hl : (if i.val + 1 = j.val then β (i.val + 1)
          else if j.val + 1 = i.val then β (j.val + 1) else 0) = β (i.val + 1) := by
        simp only [h1, ↓reduceIte]
      have ha : ¬ m + 1 - (i.val + 1) + 1 = m + 1 - (j.val + 1) := by omega
      have hb : m + 1 - (j.val + 1) + 1 = m + 1 - (i.val + 1) := by omega
      have hr : (if m + 1 - (i.val + 1) + 1 = m + 1 - (j.val + 1) then β (m + 1 - (i.val + 1))
          else if m + 1 - (j.val + 1) + 1 = m + 1 - (i.val + 1) then β (m + 1 - (j.val + 1))
          else 0) = β (m + 1 - (j.val + 1)) := by simp only [ha, hb, ↓reduceIte]
      rw [hl, hr, show m + 1 - (j.val + 1) = (m + 1) - 1 - (i.val + 1) by omega]
      exact (hsym (i.val + 1) (by omega)).symm
    · by_cases h2 : j.val + 1 = i.val
      · have hl : (if i.val + 1 = j.val then β (i.val + 1)
            else if j.val + 1 = i.val then β (j.val + 1) else 0) = β (j.val + 1) := by
          simp only [h1, h2, ↓reduceIte]
        have ha : m + 1 - (i.val + 1) + 1 = m + 1 - (j.val + 1) := by omega
        have hr : (if m + 1 - (i.val + 1) + 1 = m + 1 - (j.val + 1) then β (m + 1 - (i.val + 1))
            else if m + 1 - (j.val + 1) + 1 = m + 1 - (i.val + 1) then β (m + 1 - (j.val + 1))
            else 0) = β (m + 1 - (i.val + 1)) := by simp only [ha, ↓reduceIte]
        rw [hl, hr, show m + 1 - (i.val + 1) = (m + 1) - 1 - (j.val + 1) by omega]
        exact (hsym (j.val + 1) (by omega)).symm
      · have ha : ¬ m + 1 - (i.val + 1) + 1 = m + 1 - (j.val + 1) := by omega
        have hb : ¬ m + 1 - (j.val + 1) + 1 = m + 1 - (i.val + 1) := by omega
        simp only [h1, h2, ha, hb, ↓reduceIte]

/-- Under palindromic symmetry $\beta_{r-1-k} = \beta_k$, the $(0,0)$-resolvent equals
$D_{r-1}(t)/D_r(t)$. -/
theorem jacobiResolvent_zero_eq_leading_div_det_of_symm (r : ℕ) (β : ℕ → ℝ) (t : ℝ)
    (hdet : jacobiDetEval β r t ≠ 0) (hsym : ∀ k < r, β (r - 1 - k) = β k) :
    (1 - t • jacobiMatrixOf r β)⁻¹ 0 0 =
      jacobiDetEval β ((r : ℤ) - 1) t / jacobiDetEval β r t := by
  rw [jacobiResolvent_zero_eq_trailing_div_det r β t hdet,
    trailingJacobiMinor_det_eq_leading_of_symm r β t hsym]

/-- Restriction of `radialCompression L` to the radial subspace `radialSubspace L`. -/
noncomputable def radialRestriction (L : Type*) [Lattice L] [BoundedOrder L] [Fintype L] :
    radialSubspace L →ₗ[ℝ] radialSubspace L :=
  (radialCompression L).restrict fun _ _ ↦ radialProj_mem_radialSubspace L _

/-- Application formula for `radialRestriction`. -/
@[simp]
lemma coe_radialRestriction_apply (L : Type*) [Lattice L] [BoundedOrder L] [Fintype L]
    (v : radialSubspace L) :
    (radialRestriction L v : EuclideanSpace ℝ L) = radialCompression L (v : EuclideanSpace ℝ L) :=
  rfl

/-- In `radialBasis L`, the matrix of `radialRestriction L` is `latticeJacobiMatrix L`. -/
theorem toMatrix_radialRestriction (L : Type*) [Lattice L] [BoundedOrder L] [Fintype L]
    [IsUpperModularLattice L] :
    LinearMap.toMatrix (radialBasis L).toBasis (radialBasis L).toBasis (radialRestriction L) =
      latticeJacobiMatrix L := by
  ext i j; rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply]
  change inner ℝ ((radialBasis L i : EuclideanSpace ℝ L))
    ((radialRestriction L (radialBasis L j) : EuclideanSpace ℝ L)) = latticeJacobiMatrix L i j
  rw [coe_radialRestriction_apply, coe_radialBasis_apply, coe_radialBasis_apply]
  exact inner_radialVec_radialCompression_radialVec L i j

private noncomputable def radialResolventInv (L : Type*) [Lattice L] [BoundedOrder L] [Fintype L]
    [IsUpperModularLattice L] (t : ℝ) : radialSubspace L →ₗ[ℝ] radialSubspace L :=
  (LinearMap.toMatrixAlgEquiv (radialBasis L).toBasis).symm (1 - t • latticeJacobiMatrix L)⁻¹

private lemma radialResolventInv_spec (L : Type*) [Lattice L] [BoundedOrder L] [Fintype L]
    [IsUpperModularLattice L] (t : ℝ)
    (hdet : jacobiDetEval (jacobiBeta L) (latticeRank L) t ≠ 0) :
    ((1 : radialSubspace L →ₗ[ℝ] radialSubspace L) - t • radialRestriction L) *
        radialResolventInv L t = 1 ∧
      radialResolventInv L t *
        ((1 : radialSubspace L →ₗ[ℝ] radialSubspace L) - t • radialRestriction L) = 1 := by
  let e := LinearMap.toMatrixAlgEquiv (radialBasis L).toBasis
  let A := 1 - t • latticeJacobiMatrix L
  have hdet' : A.det ≠ 0 := by
    simpa [A, jacobiDetEval, latticeJacobiMatrix,
      show ¬((latticeRank L : ℤ) < 0) by omega] using hdet
  have heT : e ((1 : radialSubspace L →ₗ[ℝ] radialSubspace L) - t • radialRestriction L) = A := by
    rw [map_sub, map_one, map_smul]; change 1 - t • LinearMap.toMatrix _ _ (radialRestriction L) = A
    rw [toMatrix_radialRestriction L]
  have heR : e (radialResolventInv L t) = A⁻¹ := e.apply_symm_apply A⁻¹
  refine ⟨e.injective ?_, e.injective ?_⟩ <;> rw [map_mul, heT, heR, map_one]
  · exact Matrix.mul_nonsing_inv A hdet'.isUnit
  · exact Matrix.nonsing_inv_mul A hdet'.isUnit

/-- Operator-inverse representation of the $(0,0)$-resolvent on `radialSubspace L`:
$\langle \rho_0, (I - t J|_{\mathcal{R}})^{-1} \rho_0 \rangle = ((I - t J)^{-1})_{0,0}$. -/
theorem inner_radialVec_zero_inverse_radialRestriction (L : Type*) [Lattice L] [BoundedOrder L]
    [Fintype L] [IsUpperModularLattice L] (t : ℝ)
    (hdet : jacobiDetEval (jacobiBeta L) (latticeRank L) t ≠ 0) :
    inner ℝ (radialBasis L 0)
      (Ring.inverse ((1 : radialSubspace L →ₗ[ℝ] radialSubspace L) -
        t • radialRestriction L) (radialBasis L 0)) =
      (1 - t • latticeJacobiMatrix L)⁻¹ 0 0 := by
  obtain ⟨hmul1, hmul2⟩ := radialResolventInv_spec L t hdet
  let u : (radialSubspace L →ₗ[ℝ] radialSubspace L)ˣ := ⟨_, radialResolventInv L t, hmul1, hmul2⟩
  have hinv : Ring.inverse ((1 : radialSubspace L →ₗ[ℝ] radialSubspace L) -
      t • radialRestriction L) = radialResolventInv L t := Ring.inverse_unit u
  have hmat : (LinearMap.toMatrixAlgEquiv (radialBasis L).toBasis) (radialResolventInv L t) =
      (1 - t • latticeJacobiMatrix L)⁻¹ := (LinearMap.toMatrixAlgEquiv _).apply_symm_apply _
  rw [hinv, ← hmat]
  change inner ℝ (radialBasis L 0) _ =
    LinearMap.toMatrix (radialBasis L).toBasis (radialBasis L).toBasis (radialResolventInv L t) 0 0
  rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis]

/-- On `EuclideanSpace ℝ L`, the $(0,0)$-resolvent of `radialCompression L` equals the
$(0,0)$-resolvent of `latticeJacobiMatrix L`. -/
theorem inner_radialVec_zero_inverse_radialCompression (L : Type*) [Lattice L] [BoundedOrder L]
    [Fintype L] [IsUpperModularLattice L] (t : ℝ)
    (hdet : jacobiDetEval (jacobiBeta L) (latticeRank L) t ≠ 0) :
    inner ℝ (radialVec L 0)
      (Ring.inverse ((1 : EuclideanSpace ℝ L →ₗ[ℝ] EuclideanSpace ℝ L) -
        t • radialCompression L) (radialVec L 0)) =
      (1 - t • latticeJacobiMatrix L)⁻¹ 0 0 := by
  obtain ⟨hmul1, hmul2⟩ := radialResolventInv_spec L t hdet
  let T : EuclideanSpace ℝ L →ₗ[ℝ] EuclideanSpace ℝ L := 1 - t • radialCompression L
  have hT_inj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]; intro v hv
    have hv' : v = t • radialCompression L v := sub_eq_zero.mp hv
    have hv_mem : v ∈ radialSubspace L := by
      rw [hv']; exact Submodule.smul_mem _ _ (radialProj_mem_radialSubspace L _)
    have hmul := congrArg (fun f ↦ f ⟨v, hv_mem⟩) hmul2
    change radialResolventInv L t ((1 - t • radialRestriction L) ⟨v, hv_mem⟩) = ⟨v, hv_mem⟩ at hmul
    rw [show ((1 - t • radialRestriction L) ⟨v, hv_mem⟩) = 0 from Subtype.ext hv, map_zero] at hmul
    exact congrArg Subtype.val hmul.symm
  let eT := LinearEquiv.ofBijective T ⟨hT_inj, LinearMap.surjective_of_injective hT_inj⟩
  let uT : (EuclideanSpace ℝ L →ₗ[ℝ] EuclideanSpace ℝ L)ˣ :=
    ⟨T, eT.symm.toLinearMap, LinearMap.ext eT.apply_symm_apply, LinearMap.ext eT.symm_apply_apply⟩
  let w : radialSubspace L := radialResolventInv L t (radialBasis L 0)
  have hw_eq : T (w : EuclideanSpace ℝ L) = radialVec L 0 := by
    have hmul := congrArg (fun f ↦ f (radialBasis L 0)) hmul1
    change (1 - t • radialRestriction L) w = radialBasis L 0 at hmul
    simpa [T, radialBasis] using congrArg Subtype.val hmul
  have hinv_T : Ring.inverse T (radialVec L 0) = (w : EuclideanSpace ℝ L) := by
    change Ring.inverse (uT : EuclideanSpace ℝ L →ₗ[ℝ] EuclideanSpace ℝ L) (radialVec L 0) = _
    rw [Ring.inverse_unit, ← hw_eq]; exact eT.symm_apply_apply (w : EuclideanSpace ℝ L)
  have hinv_res : Ring.inverse ((1 : radialSubspace L →ₗ[ℝ] radialSubspace L) -
      t • radialRestriction L) (radialBasis L 0) = w := by
    let u : (radialSubspace L →ₗ[ℝ] radialSubspace L)ˣ := ⟨_, radialResolventInv L t, hmul1, hmul2⟩
    exact congrArg (fun f ↦ f (radialBasis L 0)) (Ring.inverse_unit u)
  rw [hinv_T, show radialVec L 0 = (radialBasis L 0 : EuclideanSpace ℝ L) by simp, ← hinv_res]
  exact inner_radialVec_zero_inverse_radialRestriction L t hdet

/-- Neumann power series for the $(0,0)$-resolvent of `jacobiMatrixOf r β` when
`‖(t • Matrix.toEuclideanLin (jacobiMatrixOf r β)).toContinuousLinearMap‖ < 1`. -/
theorem hasSum_jacobiResolvent_zero (r : ℕ) (β : ℕ → ℝ) (t : ℝ)
    (ht : ‖(t • Matrix.toEuclideanLin (jacobiMatrixOf r β)).toContinuousLinearMap‖ < 1) :
    HasSum
      (fun m : ℕ ↦ t ^ m *
        inner ℝ (EuclideanSpace.single (0 : Fin (r + 1)) 1)
          (((Matrix.toEuclideanLin (jacobiMatrixOf r β)) ^ m)
            (EuclideanSpace.single (0 : Fin (r + 1)) 1)))
      ((1 - t • jacobiMatrixOf r β)⁻¹ 0 0) := by
  let e := Matrix.toEuclideanCLM (n := Fin (r + 1)) (𝕜 := ℝ); let J_clm := e (jacobiMatrixOf r β)
  have ht' : ‖t • J_clm‖ < 1 := by
    have heq : t • J_clm =
        (t • Matrix.toEuclideanLin (jacobiMatrixOf r β)).toContinuousLinearMap := by ext x; rfl
    rwa [heq]
  let e0 : EuclideanSpace ℝ (Fin (r + 1)) := EuclideanSpace.single (0 : Fin (r + 1)) 1
  let φ : (EuclideanSpace ℝ (Fin (r + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (r + 1))) →L[ℝ] ℝ :=
    (innerSL ℝ e0).comp (ContinuousLinearMap.apply ℝ _ e0)
  have hpow : ∀ m : ℕ, (J_clm ^ m) e0 = ((Matrix.toEuclideanLin (jacobiMatrixOf r β)) ^ m) e0 := by
    intro m; induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', pow_succ']; change J_clm ((J_clm ^ m) e0) =
        Matrix.toEuclideanLin (jacobiMatrixOf r β)
          (((Matrix.toEuclideanLin (jacobiMatrixOf r β)) ^ m) e0)
      rw [ih]; rfl
  have hterm : ∀ m : ℕ, φ ((t • J_clm) ^ m) =
      t ^ m * inner ℝ e0 (((Matrix.toEuclideanLin (jacobiMatrixOf r β)) ^ m) e0) := fun m ↦ by
    simp only [φ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      innerSL_apply_apply, smul_pow, smul_apply]; rw [inner_smul_right, hpow m]
  have hrhs : φ (Ring.inverse (1 - t • J_clm)) = (1 - t • jacobiMatrixOf r β)⁻¹ 0 0 := by
    let A := 1 - t • jacobiMatrixOf r β
    have h1 : 1 - t • J_clm = e A := by simp [A, J_clm, map_sub, map_one, map_smul]
    have hunitA : IsUnit A := by
      have h := (h1 ▸ IsUnit.one_sub_of_norm_lt_one ht').map e.symm.toMonoidHom
      change IsUnit (e.symm (e A)) at h; rwa [e.symm_apply_apply] at h
    let uA := hunitA.unit; let v := Units.map e.toMonoidHom uA
    have hv : (v : _ →L[ℝ] _) = 1 - t • J_clm := h1.symm
    let B : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ := ↑uA⁻¹
    have hinvA : B = A⁻¹ := by
      rw [← mul_one B,
        ← Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hunitA),
        ← mul_assoc, ← hunitA.unit_spec, Units.inv_mul, one_mul]
    have hinv : Ring.inverse (1 - t • J_clm) = e A⁻¹ := by
      rw [← hv, Ring.inverse_unit]; exact congrArg e hinvA
    rw [hinv]; change inner ℝ e0 (e A⁻¹ e0) = A⁻¹ 0 0
    rw [Matrix.inner_toEuclideanCLM]; simp [e0, Matrix.mulVec_single, dotProduct]
  simpa [Function.comp_def, hterm, hrhs] using
    (hasSum_geom_series_inverse (t • J_clm) ht').map φ φ.continuous

/-- Separation between the $(0,0)$-resolvent of a $3 \times 3$ symmetric tridiagonal Jacobi
matrix and its leading-minor ratio $D_1(t)/D_2(t)$ whenever $\beta_0^2 \neq \beta_1^2$, $t \neq 0$,
and $D_2(t) \neq 0$. -/
theorem jacobiResolvent_zero_ne_leading_of_sq_ne (β : ℕ → ℝ) (t : ℝ) (ht : t ≠ 0)
    (hbeta : β 0 ^ 2 ≠ β 1 ^ 2) (hdet : jacobiDetEval β 2 t ≠ 0) :
    (1 - t • jacobiMatrixOf 2 β)⁻¹ 0 0 ≠
      jacobiDetEval β 1 t / jacobiDetEval β 2 t := by
  rw [jacobiResolvent_zero_eq_trailing_div_det 2 β t hdet,
    det_one_sub_smul_trailingJacobiMinor_succ 1 β t]
  have htrail : jacobiDetEval (fun k ↦ β (k + 1)) 1 t = 1 - β 1 ^ 2 * t ^ 2 := by
    have h := jacobiDetEval_succ (fun k ↦ β (k + 1)) 0 t
    simp only [Nat.cast_zero, zero_add, zero_sub, jacobiDetEval_zero, jacobiDetEval_neg_one] at h
    linarith
  have hlead : jacobiDetEval β 1 t = 1 - β 0 ^ 2 * t ^ 2 := by
    have h := jacobiDetEval_succ β 0 t
    simp only [Nat.cast_zero, zero_add, zero_sub, jacobiDetEval_zero, jacobiDetEval_neg_one] at h
    linarith
  rw [show ((1 : ℕ) : ℤ) = 1 from rfl, show ((2 : ℕ) : ℤ) = 2 from rfl, htrail, hlead]
  intro heq; exact hbeta (mul_right_cancel₀ (pow_ne_zero 2 ht)
    (by have := (div_left_inj₀ hdet).mp heq; linarith))

/-- Concrete witness at $r = 2$, $\beta = (1, 2, \dots)$, and $t = 1/2$ showing that the
$(0,0)$-resolvent differs from the leading-minor ratio $D_1(t)/D_2(t)$. -/
theorem jacobiResolvent_zero_ne_leading_counterexample :
    let β : ℕ → ℝ := fun k ↦ if k = 0 then 1 else 2
    (1 - (1 / 2 : ℝ) • jacobiMatrixOf 2 β)⁻¹ 0 0 ≠
      jacobiDetEval β 1 (1 / 2) / jacobiDetEval β 2 (1 / 2) := by
  intro β
  refine jacobiResolvent_zero_ne_leading_of_sq_ne β (1 / 2) (by norm_num) (by norm_num [β]) ?_
  have h1 : jacobiDetEval β 1 (1 / 2) = 1 - β 0 ^ 2 * (1 / 2) ^ 2 := by
    have h := jacobiDetEval_succ β 0 (1 / 2)
    simp only [Nat.cast_zero, zero_add, zero_sub, jacobiDetEval_zero, jacobiDetEval_neg_one] at h
    linarith
  have h2 : jacobiDetEval β 2 (1 / 2) =
      jacobiDetEval β 1 (1 / 2) - β 1 ^ 2 * (1 / 2) ^ 2 * jacobiDetEval β 0 (1 / 2) :=
    jacobiDetEval_succ β 1 (1 / 2)
  rw [h2, h1, jacobiDetEval_zero]; norm_num [β]

end JacobiMatrix

/-! ### 4. Automorphism Invariance and Vacuum Moment Compression -/

section AutomorphismInvariance

/-- Order-automorphism $\sigma \in \mathrm{Aut}(L)$ lifted to an orthogonal isometry on
$\mathbb{R}[L]$ permuting basis vectors. -/
noncomputable def orderIsoIsometry {L : Type*} [Preorder L] [Fintype L] (σ : L ≃o L) :
    EuclideanSpace ℝ L ≃ₗᵢ[ℝ] EuclideanSpace ℝ L :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ.toEquiv

/-- Action of `orderIsoIsometry σ` on lattice basis vectors. -/
@[simp]
theorem orderIsoIsometry_basisVec {L : Type*} [Preorder L] [Fintype L] (σ : L ≃o L) (x : L) :
    orderIsoIsometry σ (basisVec x) = basisVec (σ x) := by
  classical
  rw [basisVec_def, basisVec_def, orderIsoIsometry, EuclideanSpace.piLpCongrLeft_single]; rfl

/-- Order isomorphisms preserve `Order.height` and hence `rk`. -/
theorem rk_orderIso {L : Type*} [Preorder L] (σ : L ≃o L) (x : L) : rk (σ x) = rk x := by
  have hle : ∀ (τ : L ≃o L) (y : L), Order.height (τ y) ≤ Order.height y := fun τ y ↦ by
    rw [Order.height_le_iff]
    exact fun p hp ↦ Order.length_le_height (p := p.map τ.symm τ.symm.strictMono)
      (τ.symm_apply_le.mpr hp)
  have hle' := hle σ.symm (σ x); rw [σ.symm_apply_apply] at hle'
  have heq : Order.height (σ x) = Order.height x := le_antisymm (hle σ x) hle'
  simp [rk_def, heq]

/-- Order automorphisms preserve `IsAtom`. -/
lemma isAtom_orderIso_iff {L : Type*} [PartialOrder L] [OrderBot L] (σ : L ≃o L) (a : L) :
    IsAtom (σ a) ↔ IsAtom a := by
  refine ⟨fun h ↦ ⟨fun ha ↦ h.1 (ha ▸ σ.map_bot), fun z hz ↦ ?_⟩,
    fun h ↦ ⟨fun ha ↦ h.1 (σ.injective (ha.trans σ.map_bot.symm)), fun z hz ↦ ?_⟩⟩
  · exact σ.injective ((h.2 (σ z) (σ.strictMono hz)).trans σ.map_bot.symm)
  · exact (σ.symm_apply_eq.mp (h.2 (σ.symm z) (by simpa using σ.symm.strictMono hz))).trans
      σ.map_bot

/-- `orderIsoIsometry σ` preserves the diamond product on $\mathbb{R}[L]$. -/
theorem orderIsoIsometry_diamondProd {L : Type*} [Lattice L] [BoundedOrder L] [Fintype L]
    (σ : L ≃o L) (u v : EuclideanSpace ℝ L) :
    orderIsoIsometry σ (diamondProd u v) =
      diamondProd (orderIsoIsometry σ u) (orderIsoIsometry σ v) := by
  have hbasis : ∀ x y : L,
      orderIsoIsometry σ (diamondProd (basisVec x) (basisVec y)) =
        diamondProd (orderIsoIsometry σ (basisVec x)) (orderIsoIsometry σ (basisVec y)) := by
    intro x y; classical
    rw [orderIsoIsometry_basisVec, orderIsoIsometry_basisVec, diamondProd_basisVec,
      diamondProd_basisVec]
    have hinf : σ x ⊓ σ y = ⊥ ↔ x ⊓ y = ⊥ := by
      conv_lhs => rw [← σ.map_inf, ← σ.map_bot]
      exact σ.injective.eq_iff
    split_ifs with h1 h2 h3
    · rw [orderIsoIsometry_basisVec, σ.map_sup]
    · exact (h2 (hinf.mpr h1)).elim
    · exact (h1 (hinf.mp h3)).elim
    · simp
  have huv : ∀ x : L, orderIsoIsometry σ (diamondProd (basisVec x) v) =
      diamondProd (orderIsoIsometry σ (basisVec x)) (orderIsoIsometry σ v) := fun x ↦ by
    rw [← sum_inner_basisVec v]; simp only [map_sum, map_smul, hbasis]
  rw [← sum_inner_basisVec u]; simp only [map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, huv]

/-- `orderIsoIsometry σ` commutes with the lattice Hamiltonian `hamiltonian L`. -/
theorem orderIsoIsometry_hamiltonian {L : Type*} [Lattice L] [BoundedOrder L] [Fintype L]
    (σ : L ≃o L) (v : EuclideanSpace ℝ L) :
    orderIsoIsometry σ (hamiltonian L v) = hamiltonian L (orderIsoIsometry σ v) := by
  have hcre : ∀ (x : L) (w : EuclideanSpace ℝ L),
      orderIsoIsometry σ (creationOp x w) = creationOp (σ x) (orderIsoIsometry σ w) := fun x w ↦ by
    rw [creationOp_apply, orderIsoIsometry_diamondProd, orderIsoIsometry_basisVec, creationOp_apply]
  have hadj : ∀ (a : L) (w : EuclideanSpace ℝ L),
      orderIsoIsometry σ (LinearMap.adjoint (creationOp a) w) =
        LinearMap.adjoint (creationOp (σ a)) (orderIsoIsometry σ w) := by
    intro a w; refine ext_inner_left ℝ fun u ↦ ?_
    rw [← sum_inner_basisVec u]; simp only [sum_inner, inner_smul_left]
    refine Finset.sum_congr rfl fun y _ ↦ congrArg _ ?_
    obtain ⟨z, rfl⟩ := σ.surjective y
    rw [← orderIsoIsometry_basisVec σ z, LinearIsometryEquiv.inner_map_map,
      LinearMap.adjoint_inner_right, LinearMap.adjoint_inner_right,
      ← (orderIsoIsometry σ).inner_map_map (creationOp a (basisVec z)) w, hcre a (basisVec z),
      orderIsoIsometry_basisVec]
  rw [hamiltonian_def, LinearMap.sum_apply, map_sum, LinearMap.sum_apply]
  refine Finset.sum_bij (fun a _ ↦ σ a)
    (fun a ha ↦ mem_atomsFinset.mpr ((isAtom_orderIso_iff σ a).mpr (mem_atomsFinset.mp ha)))
    (fun _ _ _ _ h ↦ σ.injective h)
    (fun b hb ↦ ⟨σ.symm b, mem_atomsFinset.mpr ((isAtom_orderIso_iff σ (σ.symm b)).mp
      (by simp [mem_atomsFinset.mp hb])), σ.apply_symm_apply b⟩)
    (fun a _ ↦ by simp only [atomHamiltonian_def, LinearMap.smul_apply, LinearMap.add_apply,
      map_smul, map_add, hcre, hadj])

/-- `orderIsoIsometry σ` fixes every radial vector `radialVec L k`. -/
theorem orderIsoIsometry_radialVec {L : Type*} [Preorder L] [Fintype L] (σ : L ≃o L) (k : ℕ) :
    orderIsoIsometry σ (radialVec L k) = radialVec L k := by
  nth_rw 1 [radialVec_def]
  rw [map_smul, map_sum]; congr 1; simp_rw [orderIsoIsometry_basisVec]
  refine Finset.sum_bij (fun x _ ↦ σ x)
    (fun x hx ↦ by rw [mem_rankLayer, rk_orderIso]; exact mem_rankLayer.mp hx)
    (fun _ _ _ _ h ↦ σ.injective h)
    (fun y hy ↦ ⟨σ.symm y, (by simpa [mem_rankLayer, rk_orderIso] using hy), σ.apply_symm_apply y⟩)
    (fun _ _ ↦ rfl)

/-- If the order-automorphism group acts transitively on each rank layer, then `radialSubspace L`
is invariant under `hamiltonian L`. -/
theorem radialSubspace_invariant_of_rank_transitive {L : Type*} [Lattice L] [BoundedOrder L]
    [Fintype L] (htrans : ∀ x y : L, rk x = rk y → ∃ σ : L ≃o L, σ x = y) :
    ∀ v ∈ radialSubspace L, hamiltonian L v ∈ radialSubspace L := by
  classical
  have hrad : ∀ k : ℕ, k ≤ latticeRank L → hamiltonian L (radialVec L k) ∈ radialSubspace L := by
    intro k _
    let w : EuclideanSpace ℝ L := hamiltonian L (radialVec L k)
    have hfix : ∀ σ : L ≃o L, orderIsoIsometry σ w = w := fun σ ↦ by
      change orderIsoIsometry σ (hamiltonian L (radialVec L k)) = hamiltonian L (radialVec L k)
      rw [orderIsoIsometry_hamiltonian, orderIsoIsometry_radialVec]
    have hconst : ∀ x y : L, rk x = rk y → inner ℝ (basisVec x) w = inner ℝ (basisVec y) w := by
      intro x y hrk; obtain ⟨σ, hxy⟩ := htrans x y hrk
      rw [← hxy, ← orderIsoIsometry_basisVec σ x]; nth_rw 2 [← hfix σ]
      exact ((orderIsoIsometry σ).inner_map_map (basisVec x) w).symm
    have hw_decomp : w = ∑ j : Fin (latticeRank L + 1),
        ∑ x ∈ rankLayer L j.val, inner ℝ (basisVec x) w • basisVec x := by
      nth_rw 1 [← sum_inner_basisVec w]
      have hpart : (Finset.univ : Finset L) =
          (Finset.univ : Finset (Fin (latticeRank L + 1))).biUnion (fun j ↦ rankLayer L j.val) := by
        ext x; simp only [Finset.mem_univ, Finset.mem_biUnion, mem_rankLayer, true_and, true_iff]
        exact ⟨⟨rk x, Nat.lt_succ_of_le (rk_le_latticeRank x)⟩, rfl⟩
      conv_lhs => rw [hpart]
      exact Finset.sum_biUnion fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun x hxi hxj ↦
        hij (Fin.ext ((mem_rankLayer.mp hxi).symm.trans (mem_rankLayer.mp hxj)))
    change w ∈ radialSubspace L; rw [hw_decomp]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    by_cases hne : (rankLayer L j.val).Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne
      have hcongr : (∑ x ∈ rankLayer L j.val, inner ℝ (basisVec x) w • basisVec x) =
          inner ℝ (basisVec x₀) w • ∑ x ∈ rankLayer L j.val, basisVec x := by
        rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun x hx ↦
          by rw [hconst x x₀ ((mem_rankLayer.mp hx).trans (mem_rankLayer.mp hx₀).symm)]
      have hpos : (0 : ℝ) < layerCard L j.val := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x₀, hx₀⟩)
      have hsqrt : Real.sqrt (layerCard L j.val) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      rw [hcongr, show inner ℝ (basisVec x₀) w • ∑ x ∈ rankLayer L j.val, basisVec x =
          (inner ℝ (basisVec x₀) w * Real.sqrt (layerCard L j.val)) • radialVec L j.val by
        rw [radialVec_def, smul_smul]; congr 1; field_simp [hsqrt]]
      exact Submodule.smul_mem _ _ (radialVec_mem_radialSubspace L (Nat.lt_succ_iff.mp j.isLt))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; exact Submodule.zero_mem _
  intro v hv; rw [radialSubspace_def] at hv
  induction hv using Submodule.span_induction with
  | mem _ hy => obtain ⟨i, rfl⟩ := hy; exact hrad i.val (Nat.lt_succ_iff.mp i.isLt)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ ihu ihw => rw [map_add]; exact Submodule.add_mem _ ihu ihw
  | smul c _ _ ihu => rw [map_smul]; exact Submodule.smul_mem _ c ihu

private lemma radialCompression_eq_hamiltonian_of_invariant {L : Type*} [Lattice L]
    [BoundedOrder L] [Fintype L]
    (hinv : ∀ v ∈ radialSubspace L, hamiltonian L v ∈ radialSubspace L)
    {v : EuclideanSpace ℝ L} (hv : v ∈ radialSubspace L) :
    radialCompression L v = hamiltonian L v := by
  change (radialSubspace L).starProjection (hamiltonian L ((radialSubspace L).starProjection v)) = _
  rw [Submodule.starProjection_eq_self_iff.mpr hv,
    Submodule.starProjection_eq_self_iff.mpr (hinv v hv)]

private lemma radialRestriction_pow_apply_eq_hamiltonian {L : Type*} [Lattice L] [BoundedOrder L]
    [Fintype L] (hinv : ∀ v ∈ radialSubspace L, hamiltonian L v ∈ radialSubspace L)
    (k : ℕ) (v : radialSubspace L) :
    ((radialRestriction L ^ k) v : EuclideanSpace ℝ L) =
      (hamiltonian L ^ k) (v : EuclideanSpace ℝ L) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ']; change (radialRestriction L ((radialRestriction L ^ k) v) : _) =
      hamiltonian L ((hamiltonian L ^ k) (v : EuclideanSpace ℝ L))
    rw [coe_radialRestriction_apply, ih]
    exact radialCompression_eq_hamiltonian_of_invariant hinv (ih ▸ ((radialRestriction L ^ k) v).2)

private lemma repr_radialRestriction_eq_toEuclideanLin {L : Type*} [Lattice L] [BoundedOrder L]
    [Fintype L] [IsUpperModularLattice L] (v : radialSubspace L) :
    (radialBasis L).repr (radialRestriction L v) =
      Matrix.toEuclideanLin (latticeJacobiMatrix L) ((radialBasis L).repr v) := by
  ext i; rw [OrthonormalBasis.repr_apply_apply]
  have hLHS : inner ℝ (radialBasis L i) (radialRestriction L v) =
      ∑ j : Fin (latticeRank L + 1),
        latticeJacobiMatrix L i j * ((radialBasis L).repr v).ofLp j := by
    conv_lhs => rw [← (radialBasis L).sum_repr' v]
    rw [map_sum, inner_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, inner_smul_right, OrthonormalBasis.repr_apply_apply]
    have hij : inner ℝ (radialBasis L i) (radialRestriction L (radialBasis L j)) =
        latticeJacobiMatrix L i j := by
      change inner ℝ (radialBasis L i : EuclideanSpace ℝ L)
        (radialRestriction L (radialBasis L j) : EuclideanSpace ℝ L) = _
      rw [coe_radialRestriction_apply, coe_radialBasis_apply, coe_radialBasis_apply]
      exact inner_radialVec_radialCompression_radialVec L i j
    rw [hij, mul_comm]
  rw [hLHS]; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private lemma repr_radialRestriction_pow {L : Type*} [Lattice L] [BoundedOrder L] [Fintype L]
    [IsUpperModularLattice L] (k : ℕ) (v : radialSubspace L) :
    (radialBasis L).repr ((radialRestriction L ^ k) v) =
      ((Matrix.toEuclideanLin (latticeJacobiMatrix L)) ^ k) ((radialBasis L).repr v) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ']; change (radialBasis L).repr (radialRestriction L _) =
      Matrix.toEuclideanLin (latticeJacobiMatrix L)
        (((Matrix.toEuclideanLin (latticeJacobiMatrix L)) ^ k) ((radialBasis L).repr v))
    rw [repr_radialRestriction_eq_toEuclideanLin, ih]

/-- When `radialSubspace L` is `hamiltonian L`-invariant, every vacuum power moment equals the
corresponding $(0,0)$-power moment of `latticeJacobiMatrix L`. -/
theorem vacuum_pow_moment_eq_jacobi_of_invariant {L : Type*} [Lattice L] [BoundedOrder L]
    [Fintype L] [IsUpperModularLattice L]
    (hinv : ∀ v ∈ radialSubspace L, hamiltonian L v ∈ radialSubspace L) (k : ℕ) :
    inner ℝ (basisVec (⊥ : L)) ((hamiltonian L ^ k) (basisVec (⊥ : L))) =
      inner ℝ (EuclideanSpace.single (0 : Fin (latticeRank L + 1)) 1)
        (((Matrix.toEuclideanLin (latticeJacobiMatrix L)) ^ k)
          (EuclideanSpace.single (0 : Fin (latticeRank L + 1)) 1)) := by
  let u : radialSubspace L := radialBasis L 0
  have hu_val : (u : EuclideanSpace ℝ L) = basisVec (⊥ : L) := by simp [u]
  have hu_repr : (radialBasis L).repr u = EuclideanSpace.single 0 1 := by
    ext i; simp [u, OrthonormalBasis.repr_self, EuclideanSpace.single]
  rw [← hu_val, ← radialRestriction_pow_apply_eq_hamiltonian hinv k u]
  change inner ℝ u ((radialRestriction L ^ k) u) = _
  rw [← (radialBasis L).repr.inner_map_map u ((radialRestriction L ^ k) u),
    repr_radialRestriction_pow k u, hu_repr]

/-- When `radialSubspace L` is `hamiltonian L`-invariant, every polynomial vacuum expectation
equals the corresponding $(0,0)$-expectation of `latticeJacobiMatrix L`. -/
theorem vacuum_aeval_moment_eq_jacobi_of_invariant {L : Type*} [Lattice L] [BoundedOrder L]
    [Fintype L] [IsUpperModularLattice L]
    (hinv : ∀ v ∈ radialSubspace L, hamiltonian L v ∈ radialSubspace L) (p : Polynomial ℝ) :
    inner ℝ (basisVec (⊥ : L)) ((Polynomial.aeval (hamiltonian L) p) (basisVec (⊥ : L))) =
      inner ℝ (EuclideanSpace.single (0 : Fin (latticeRank L + 1)) 1)
        ((Polynomial.aeval (Matrix.toEuclideanLin (latticeJacobiMatrix L)) p)
          (EuclideanSpace.single (0 : Fin (latticeRank L + 1)) 1)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, inner_add_right, hp, hq]
  | monomial n a =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul, LinearMap.smul_apply, inner_smul_right]
    exact congrArg (a * ·) (vacuum_pow_moment_eq_jacobi_of_invariant hinv n)

end AutomorphismInvariance

end Papers.arxiv_2603_24949
