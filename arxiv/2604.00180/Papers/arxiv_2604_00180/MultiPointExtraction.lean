module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Suhan Zhong, Jinling Zhou, Jiawang Nie, and Xindong Tang, "Sparse Copositive Polynomial
Optimization", arXiv:2604.00180 (v1), https://arxiv.org/abs/2604.00180. Original paper
copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import «Papers».arxiv_2604_00180.Problem
public import PaperLib.Optimization.SumOfSquares.FlatTruncation

import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Flat-Truncation Atomic Decomposition and Multi-Point Minimizer Extraction

Formalizes Section 3 (from Eq. (3.8) through Example 3.6) of Zhong–Zhou–Nie–Tang,
*Sparse Copositive Polynomial Optimization* (`arXiv:2604.00180v1`):

1. **Flat-truncation atomic decomposition (Eqs. (3.8)–(3.9))**:
   `IsAtomicSupportedOnNonnegOrthant` characterizing finitely atomic representations of clique
   truncated multi-sequences supported on `ℝ_+^{Δ_i}`, together with
   `isAtomicSupportedOnNonnegOrthant_of_isFlatMomentMatrix` deriving the decomposition from
   Curto–Fialkow flat truncation and PSD coordinate localizing matrices.
2. **Theorem 3.4 (`isMomentTight_and_isMinimizer_of_atomicDecomp`)**:
   when `P` has no inequality constraints `C x ≥ d` (`m₂ = 0`), a moment minimizer `yStar` at order
   `k` admits nonnegative-orthant atomic decompositions at order `t ∈ [k₀, k]` whose supports
   contain `restrictVec (P.Δ i) xStar` for a feasible point `xStar ∈ P.feasibleSet`, and
   `P.momentOptVal t = P.momentOptVal k`, the relaxation is tight (`P.IsMomentTight k`) and
   `xStar` is a global minimizer (`P.IsMinimizer xStar`).
3. **Remark 3.5 counterexample (`remark35Problem`, `remark35_counterexample`)**:
   one-variable problem `min x^4 - 3 x^2` on `0 ≤ x ≤ 1/2` showing that Theorem 3.4 fails when an
   inequality constraint `C x ≥ d` is present (`f_{min} = -11/16 > -1 = f_2^{smo} = f_2^{spa}`,
   `x^* = 0` is in the support of `y^*` and feasible, yet not a minimizer).
4. **Example 3.6 (`example36Problem`, `example36_minimizers_and_tight`)**:
   four-variable chained-clique quartic problem with `Δ = ![{0, 1}, {1, 2}, {2, 3}]`, extracting
   the two global minimizers `(1, 2, 1, 2)` and `(2, 1, 2, 1)` with
   `f_{min} = f_2^{smo} = f_2^{spa} = -39`.

## Main declarations

- `Papers.arxiv_2604_00180.IsAtomicSupportedOnNonnegOrthant`,
  `Papers.arxiv_2604_00180.isAtomicSupportedOnNonnegOrthant_def`,
  `Papers.arxiv_2604_00180.isAtomicSupportedOnNonnegOrthant_iff`,
  `Papers.arxiv_2604_00180.isAtomicSupportedOnNonnegOrthant_of_isFlatMomentMatrix`,
  `Papers.arxiv_2604_00180.isMomentTight_and_isMinimizer_of_atomicDecomp`,
  `Papers.arxiv_2604_00180.remark35Problem`,
  `Papers.arxiv_2604_00180.remark35_counterexample`,
  `Papers.arxiv_2604_00180.eq39_not_supported_in_K_witness`,
  `Papers.arxiv_2604_00180.example36Cliques`,
  `Papers.arxiv_2604_00180.example36Problem`,
  `Papers.arxiv_2604_00180.example36_minimizers_and_tight`.

## Source correspondence

- Sec. 3 (Eqs. (3.8)–(3.9)):
  `IsAtomicSupportedOnNonnegOrthant`, `isAtomicSupportedOnNonnegOrthant_of_isFlatMomentMatrix`.
- Theorem 3.4: `isMomentTight_and_isMinimizer_of_atomicDecomp`.
- Remark 3.5: `remark35Problem`, `remark35_counterexample`, `eq39_not_supported_in_K_witness`.
- Example 3.6:
  `example36Cliques`, `example36Problem`, `example36_minimizers_and_tight`.
-/

public section

open MvPolynomial Optimization.SumOfSquares
open scoped Matrix

namespace Papers.arxiv_2604_00180

/-! ### 1. Flat-Truncation Atomic Decomposition -/

section AtomicDecomposition

/-- A degree-`2 * t` clique truncated multi-sequence `y_sub` admits a finitely atomic
representation supported on `S ⊆ ℝ_+^Δ` (Eq. (3.9)):
`y_sub = ∑ j, θ j • [u j]_{2t}` with `θ j > 0`, `∑ j, θ j = 1`, `u j ≥ 0`, and
`S = Set.range u`. -/
def IsAtomicSupportedOnNonnegOrthant {n : ℕ} {Δ : Finset (Fin n)} (t : ℕ)
    (y_sub : BoundedDegreeIndex Δ (2 * t) → ℝ) (S : Set (Δ → ℝ)) : Prop :=
  ∃ (r : ℕ) (θ : Fin r → ℝ) (u : Fin r → Δ → ℝ),
    (∀ j, 0 < θ j) ∧ (∑ j, θ j = 1) ∧ (∀ j, ∀ s, 0 ≤ u j s) ∧
    S = Set.range u ∧ y_sub = ∑ j, θ j • monomialVec (2 * t) (u j)

/-- Definitional formula for `Papers.arxiv_2604_00180.IsAtomicSupportedOnNonnegOrthant`. -/
theorem isAtomicSupportedOnNonnegOrthant_def {n : ℕ} {Δ : Finset (Fin n)} (t : ℕ)
    (y_sub : BoundedDegreeIndex Δ (2 * t) → ℝ) (S : Set (Δ → ℝ)) :
    IsAtomicSupportedOnNonnegOrthant t y_sub S =
      (∃ (r : ℕ) (θ : Fin r → ℝ) (u : Fin r → Δ → ℝ),
        (∀ j, 0 < θ j) ∧ (∑ j, θ j = 1) ∧ (∀ j, ∀ s, 0 ≤ u j s) ∧
        S = Set.range u ∧ y_sub = ∑ j, θ j • monomialVec (2 * t) (u j)) := by rfl

@[grind =] theorem isAtomicSupportedOnNonnegOrthant_iff {n : ℕ} {Δ : Finset (Fin n)}
    {t : ℕ} {y_sub : BoundedDegreeIndex Δ (2 * t) → ℝ} {S : Set (Δ → ℝ)} :
    IsAtomicSupportedOnNonnegOrthant t y_sub S ↔
      ∃ (r : ℕ) (θ : Fin r → ℝ) (u : Fin r → Δ → ℝ),
        (∀ j, 0 < θ j) ∧ (∑ j, θ j = 1) ∧ (∀ j, ∀ s, 0 ≤ u j s) ∧
        S = Set.range u ∧ y_sub = ∑ j, θ j • monomialVec (2 * t) (u j) := Iff.rfl

/-- **Curto–Fialkow Flat-Truncation Atomic Decomposition (Eqs. (3.8)–(3.9))**:
if `1 ≤ t ≤ k`, `y (zeroSparseIndex Δ k) = 1`,
`(momentMat y i).PosSemidef`, `∀ s, (localizingCoordMat y i s).PosSemidef`, and
`IsFlatMomentMatrix t 1 (subRiesz y i)` (`rank M_{Δ_i}^{(t-1)} = rank M_{Δ_i}^{(t)}`), then
`subTms (truncTms t htk y) i` admits a finite atomic decomposition supported on
`{u : Δ i → ℝ | ∀ s, 0 ≤ u s}`. -/
theorem isAtomicSupportedOnNonnegOrthant_of_isFlatMomentMatrix {n m k t : ℕ}
    {Δ : Fin m → Finset (Fin n)} (ht : 1 ≤ t) (htk : t ≤ k) {y : SparseTms Δ k}
    (hy0 : y (zeroSparseIndex Δ k) = 1) (i : Fin m)
    (hM : (momentMat y i).PosSemidef)
    (hloc : ∀ s : Δ i, (localizingCoordMat y i s).PosSemidef)
    (hflat : IsFlatMomentMatrix t 1 (subRiesz y i)) :
    ∃ S : Set (Δ i → ℝ), S.Finite ∧
      IsAtomicSupportedOnNonnegOrthant t (subTms (truncTms t htk y) i) S := by
  let inc : BoundedDegreeIndex (Δ i) t → BoundedDegreeIndex (Δ i) k :=
    fun α ↦ ⟨α.1, α.2.trans htk⟩
  have hM_t_eq : momentMatrix t (subRiesz y i) = (momentMat y i).submatrix inc inc := by
    ext α β; rw [Matrix.submatrix_apply, momentMat_apply, momentMatrix_apply]
  have hM_t : (momentMatrix t (subRiesz y i)).PosSemidef := by
    rw [hM_t_eq]; exact hM.submatrix inc
  let inc_loc : BoundedDegreeIndex (Δ i) (t - 1) → BoundedDegreeIndex (Δ i) (k - 1) :=
    fun α ↦ ⟨α.1, α.2.trans (Nat.sub_le_sub_right htk 1)⟩
  have hloc_t : ∀ s : Δ i, (localizingMatrix (t - 1) (X s) (subRiesz y i)).PosSemidef :=
    fun s ↦ by
      have h_eq : localizingMatrix (t - 1) (X s) (subRiesz y i) =
          (localizingCoordMat y i s).submatrix inc_loc inc_loc := by
        ext α β
        rw [Matrix.submatrix_apply, localizingCoordMat_apply, localizingMatrix_apply]
      rw [h_eq]; exact (hloc s).submatrix inc_loc
  obtain ⟨pts, w, interp, _, hw_pos, hw_sum, _, hrep, hinterp_deg, hinterp_eval⟩ :=
    exists_atomic_rep_of_isFlatMomentMatrix hM_t hflat
  refine ⟨Set.range pts, Set.finite_range pts,
    (momentMatrix t (subRiesz y i)).rank, w, pts, hw_pos, ?_, fun j s ↦ ?_, rfl, ?_⟩
  · rwa [subRiesz_one, hy0] at hw_sum
  · have hnn := eval_nonneg_of_posSemidef_localizingMatrix
      ht (le_refl 1) (by rw [totalDegree_X]; omega)
      hw_pos hrep hinterp_deg hinterp_eval (hloc_t s) j
    simpa only [eval_X] using hnn
  · ext α
    simp only [subTms_apply, truncTms_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    let αk : BoundedDegreeIndex (Δ i) (2 * k) := ⟨α.1, α.2.trans (Nat.mul_le_mul_left 2 htk)⟩
    have hdeg : (monomial α.1 (1 : ℝ)).totalDegree ≤ 2 * t :=
      (totalDegree_monomial_le α.1 1).trans α.2
    have hval : y ⟨(embedIndex i α).1, mem_sparseIndexSet_iff.mpr
        ⟨(mem_sparseIndexSet_iff.mp (embedIndex i α).2).1.trans (Nat.mul_le_mul_left 2 htk),
          (mem_sparseIndexSet_iff.mp (embedIndex i α).2).2⟩⟩ =
        subRiesz y i (monomial α.1 1) := by
      rw [subRiesz_monomial y i αk]
      exact congrArg y (Subtype.ext (by simp only [embedIndex_coe]; rfl))
    rw [hval, hrep (monomial α.1 1) hdeg]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [eval_monomial_eq_monomialVec (d := 2 * t) (pts j) α]

end AtomicDecomposition

/-! ### 2. Linearity Helpers and Rank-One Moment / Localizing Matrices -/

section SparseTmsHelpers

private lemma totalDegree_sub_le {σ : Type*} (p q : MvPolynomial σ ℝ) :
    (p - q).totalDegree ≤ max p.totalDegree q.totalDegree := by
  rw [sub_eq_add_neg, show -q = (-1 : ℝ) • q by simp]
  exact (totalDegree_add _ _).trans (max_le_max_left _ (totalDegree_smul_le (-1 : ℝ) q))

private lemma totalDegree_ofNat_le {σ : Type*} (k : ℕ) [k.AtLeastTwo] :
    (OfNat.ofNat k : MvPolynomial σ ℝ).totalDegree ≤ 0 := by
  rw [← map_ofNat C k, totalDegree_C]

private lemma projVec_add {n m k : ℕ} {Δ : Fin m → Finset (Fin n)} (y₁ y₂ : SparseTms Δ k) :
    projVec Δ (y₁ + y₂) = projVec Δ y₁ + projVec Δ y₂ := by
  classical
  ext j; simp only [projVec_def, Pi.add_apply]; split_ifs <;> simp

private lemma projVec_smul {n m k : ℕ} {Δ : Fin m → Finset (Fin n)} (c : ℝ) (y : SparseTms Δ k) :
    projVec Δ (c • y) = c • projVec Δ y := by
  classical
  ext j; simp only [projVec_def, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp

private lemma projVec_sub {n m k : ℕ} {Δ : Fin m → Finset (Fin n)} (y₁ y₂ : SparseTms Δ k) :
    projVec Δ (y₁ - y₂) = projVec Δ y₁ - projVec Δ y₂ := by
  rw [sub_eq_add_neg, show -y₂ = (-1 : ℝ) • y₂ by ext; simp, projVec_add, projVec_smul]
  ext j; simp [sub_eq_add_neg]

private lemma subTms_add {n m k : ℕ} {Δ : Fin m → Finset (Fin n)} (y₁ y₂ : SparseTms Δ k)
    (i : Fin m) : subTms (y₁ + y₂) i = subTms y₁ i + subTms y₂ i := by
  ext α; simp [subTms_apply]

private lemma subTms_smul {n m k : ℕ} {Δ : Fin m → Finset (Fin n)} (c : ℝ) (y : SparseTms Δ k)
    (i : Fin m) : subTms (c • y) i = c • subTms y i := by
  ext α; simp [subTms_apply]

private lemma subTms_sub {n m k : ℕ} {Δ : Fin m → Finset (Fin n)} (y₁ y₂ : SparseTms Δ k)
    (i : Fin m) : subTms (y₁ - y₂) i = subTms y₁ i - subTms y₂ i := by
  ext α; simp [subTms_apply]

private lemma truncatedRieszMap_add {σ : Type*} [Fintype σ] (d : ℕ)
    (y₁ y₂ : BoundedDegreeIndex σ (2 * d) → ℝ) :
    truncatedRieszMap d (y₁ + y₂) = truncatedRieszMap d y₁ + truncatedRieszMap d y₂ :=
  LinearMap.ext fun p ↦ by
    simp only [truncatedRieszMap_apply, LinearMap.add_apply, Pi.add_apply, mul_add,
      Finset.sum_add_distrib]

private lemma truncatedRieszMap_smul {σ : Type*} [Fintype σ] (d : ℕ) (c : ℝ)
    (y : BoundedDegreeIndex σ (2 * d) → ℝ) :
    truncatedRieszMap d (c • y) = c • truncatedRieszMap d y :=
  LinearMap.ext fun p ↦ by
    simp only [truncatedRieszMap_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ by ring

private lemma momentMat_add {n m k : ℕ} {Δ : Fin m → Finset (Fin n)} (y₁ y₂ : SparseTms Δ k)
    (i : Fin m) : momentMat (y₁ + y₂) i = momentMat y₁ i + momentMat y₂ i := by
  simp only [momentMat_def, subRiesz_def, subTms_add, truncatedRieszMap_add, momentMatrix_add]

private lemma momentMat_smul {n m k : ℕ} {Δ : Fin m → Finset (Fin n)} (c : ℝ) (y : SparseTms Δ k)
    (i : Fin m) : momentMat (c • y) i = c • momentMat y i := by
  simp only [momentMat_def, subRiesz_def, subTms_smul, truncatedRieszMap_smul, momentMatrix_smul]

private lemma localizingCoordMat_add {n m k : ℕ} {Δ : Fin m → Finset (Fin n)}
    (y₁ y₂ : SparseTms Δ k) (i : Fin m) (j : Δ i) :
    localizingCoordMat (y₁ + y₂) i j = localizingCoordMat y₁ i j + localizingCoordMat y₂ i j := by
  simp only [localizingCoordMat_def, subRiesz_def, subTms_add, truncatedRieszMap_add,
    localizingMatrix_add_map]

private lemma localizingCoordMat_smul {n m k : ℕ} {Δ : Fin m → Finset (Fin n)} (c : ℝ)
    (y : SparseTms Δ k) (i : Fin m) (j : Δ i) :
    localizingCoordMat (c • y) i j = c • localizingCoordMat y i j := by
  simp only [localizingCoordMat_def, subRiesz_def, subTms_smul, truncatedRieszMap_smul,
    localizingMatrix_smul_map]

private lemma momentMatrix_monomialVec_posSemidef {σ : Type*} [Fintype σ] (t : ℕ) (v : σ → ℝ) :
    (momentMatrix t (truncatedRieszMap t (monomialVec (2 * t) v))).PosSemidef := by
  have heq : momentMatrix t (truncatedRieszMap t (monomialVec (2 * t) v)) =
      Matrix.vecMulVec (monomialVec t v) (monomialVec t v) := by
    ext α β
    have hdeg : (α.1 + β.1).degree ≤ 2 * t := by rw [map_add]; have := α.2; have := β.2; omega
    rw [momentMatrix_apply, truncatedRieszMap_monomial t (monomialVec (2 * t) v) ⟨α.1 + β.1, hdeg⟩,
      Matrix.vecMulVec_apply, monomialVec_apply, monomialVec_apply, monomialVec_apply]
    simp only [Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]
  rw [heq]
  simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (monomialVec t v)

private lemma localizingMatrix_X_monomialVec_posSemidef {σ : Type*} [Fintype σ] {t : ℕ}
    (ht : 1 ≤ t) (s : σ) {v : σ → ℝ} (hv : 0 ≤ v s) :
    (localizingMatrix (t - 1) (X s) (truncatedRieszMap t (monomialVec (2 * t) v))).PosSemidef := by
  have heq : localizingMatrix (t - 1) (X s) (truncatedRieszMap t (monomialVec (2 * t) v)) =
      v s • Matrix.vecMulVec (monomialVec (t - 1) v) (monomialVec (t - 1) v) := by
    ext α β
    have hdeg : (Finsupp.single s 1 + (α.1 + β.1)).degree ≤ 2 * t := by
      rw [map_add, Finsupp.degree_single, map_add]; have := α.2; have := β.2; omega
    have hmon : (X s : MvPolynomial σ ℝ) * monomial (α.1 + β.1) 1 =
        monomial (Finsupp.single s 1 + (α.1 + β.1)) 1 := by
      rw [X, monomial_mul_monomial, one_mul]
    rw [localizingMatrix_apply, hmon,
      truncatedRieszMap_monomial t (monomialVec (2 * t) v) ⟨_, hdeg⟩,
      Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
      monomialVec_apply, monomialVec_apply, monomialVec_apply]
    simp only [Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]
    rw [Finset.prod_eq_single s]
    · simp
    · intro j _ hjs; simp [Finsupp.single_eq_of_ne hjs]
    · intro hs; exact absurd (Finset.mem_univ s) hs
  rw [heq]
  exact (by simpa only [star_trivial] using
    Matrix.posSemidef_vecMulVec_self_star (monomialVec (t - 1) v) :
    (Matrix.vecMulVec (monomialVec (t - 1) v) (monomialVec (t - 1) v)).PosSemidef).smul hv

private lemma isMomentTight_and_isMinimizer_of_evalTms_eq {n m m₁ m₂ k : ℕ}
    {P : SparseCopositiveProblem n m m₁ m₂} (hk : 1 ≤ k) (hΔ : IsCliqueCover P.Δ)
    (hk₀ : P.initOrder ≤ k) {yStar : SparseTms P.Δ k} (hyStar : P.IsMomentMinimizer k yStar)
    {xStar : Fin n → ℝ} (hxStar : xStar ∈ P.feasibleSet)
    (heq : P.evalTms yStar = eval xStar P.objective) :
    P.IsMomentTight k ∧ P.IsMinimizer xStar := by
  have htight : P.IsMomentTight k := by
    rw [SparseCopositiveProblem.isMomentTight_iff]
    refine le_antisymm (momentOptVal_le_optVal hk hΔ hk₀) ?_
    rw [hyStar.momentOptVal_eq, heq]
    exact optVal_le_of_mem hxStar
  refine ⟨htight, SparseCopositiveProblem.isMinimizer_iff.mpr ⟨hxStar, fun z hz ↦ ?_⟩⟩
  have hle : ((eval xStar P.objective : ℝ) : EReal) ≤ ((eval z P.objective : ℝ) : EReal) := by
    rw [← heq, ← hyStar.momentOptVal_eq, SparseCopositiveProblem.isMomentTight_iff.mp htight]
    exact optVal_le_of_mem hz
  exact EReal.coe_le_coe_iff.mp hle

private lemma momentMat_two_point_posSemidef {n m k : ℕ} (Δ : Fin m → Finset (Fin n))
    (x₁ x₂ : Fin n → ℝ) (i : Fin m) :
    (momentMat ((1 / 2 : ℝ) •
      (pointEvalSparseTms Δ k x₁ + pointEvalSparseTms Δ k x₂)) i).PosSemidef := by
  rw [momentMat_smul, momentMat_add]
  exact ((momentMat_pointEvalSparseTms_posSemidef Δ k x₁ i).add
    (momentMat_pointEvalSparseTms_posSemidef Δ k x₂ i)).smul (by norm_num)

private lemma localizingCoordMat_two_point_posSemidef {n m k : ℕ} (Δ : Fin m → Finset (Fin n))
    {x₁ x₂ : Fin n → ℝ} (hx₁ : ∀ j, 0 ≤ x₁ j) (hx₂ : ∀ j, 0 ≤ x₂ j) (i : Fin m) (s : Δ i) :
    (localizingCoordMat ((1 / 2 : ℝ) •
      (pointEvalSparseTms Δ k x₁ + pointEvalSparseTms Δ k x₂)) i s).PosSemidef := by
  rw [localizingCoordMat_smul, localizingCoordMat_add]
  exact ((localizingCoordMat_pointEvalSparseTms_posSemidef Δ k hx₁ i s).add
    (localizingCoordMat_pointEvalSparseTms_posSemidef Δ k hx₂ i s)).smul (by norm_num)

end SparseTmsHelpers

/-! ### 3. Theorem 3.4: Multi-Point Minimizer Extraction -/

section Theorem34

/-- **Multi-Point Minimizer Extraction (Theorem 3.4)**:
suppose `P` has no inequality constraints `C x ≥ d` (`m₂ = 0`), `1 ≤ m`, `Δ` is a clique cover,
`1 ≤ t`, `P.initOrder ≤ t ≤ k`, `yStar` is a minimizer of the `k`th-order sparse moment
relaxation, `subTms (truncTms t htk yStar) i` admits a nonnegative-orthant atomic decomposition
supported on `S_i` with `restrictVec (P.Δ i) xStar ∈ S_i` for every `i`, `xStar ∈ P.feasibleSet`,
and `P.momentOptVal t = P.momentOptVal k`. Then the `k`th-order sparse moment relaxation is tight
(`P.IsMomentTight k`) and `xStar` is a global minimizer of `P` (`P.IsMinimizer xStar`). -/
theorem isMomentTight_and_isMinimizer_of_atomicDecomp {n m m₁ t k : ℕ}
    {P : SparseCopositiveProblem n m m₁ 0} (hm : 1 ≤ m) (hΔ : IsCliqueCover P.Δ)
    (ht : 1 ≤ t) (ht₀ : P.initOrder ≤ t) (htk : t ≤ k)
    {yStar : SparseTms P.Δ k} (hyStar : P.IsMomentMinimizer k yStar)
    {xStar : Fin n → ℝ} (hxStar : xStar ∈ P.feasibleSet)
    (hdecomp : ∀ i, ∃ S : Set (P.Δ i → ℝ),
      IsAtomicSupportedOnNonnegOrthant t (subTms (truncTms t htk yStar) i) S ∧
        restrictVec (P.Δ i) xStar ∈ S)
    (ht_eq : P.momentOptVal t = P.momentOptVal k) :
    P.IsMomentTight k ∧ P.IsMinimizer xStar := by
  classical
  have hk₀ : P.initOrder ≤ k := ht₀.trans htk
  have hk : 1 ≤ k := ht.trans htk
  choose S hS hxS using hdecomp
  choose r θ u hθ_pos hθ_sum hu_nonneg hS_range hy_decomp using hS
  have hex_idx : ∀ i : Fin m, ∃ j₀ : Fin (r i), u i j₀ = restrictVec (P.Δ i) xStar := fun i ↦ by
    have hmem : restrictVec (P.Δ i) xStar ∈ Set.range (u i) := hS_range i ▸ hxS i
    exact Set.mem_range.mp hmem
  choose j₀ hj₀ using hex_idx
  let y_t : SparseTms P.Δ t := truncTms t htk yStar
  let y_hat : SparseTms P.Δ t := pointEvalSparseTms P.Δ t xStar
  have hy_t_feas : P.IsMomentFeasible t y_t :=
    (SparseCopositiveProblem.isMomentMinimizer_iff.mp hyStar).1.truncTms ht htk
  have hy_hat_feas : P.IsMomentFeasible t y_hat := pointEvalSparseTms_isMomentFeasible ht hΔ hxStar
  have hsub_hat : ∀ i : Fin m, subTms y_hat i = monomialVec (2 * t) (restrictVec (P.Δ i) xStar) :=
    fun i ↦ by
      ext α; dsimp only [y_hat]; rw [subTms_apply, pointEvalSparseTms_apply, monomialVec_apply]
      have h1 : (∏ j : Fin n, xStar j ^ (embedIndex i α).1 j) =
          eval xStar (monomial (α.1.mapDomain Subtype.val) (1 : ℝ)) := by
        rw [eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), embedIndex_coe]
      have h2 := eval_liftPoly (P.Δ i) xStar (monomial α.1 (1 : ℝ)); rw [liftPoly_monomial] at h2
      rw [h1, h2, eval_monomial_eq_monomialVec, monomialVec_apply]
  let ρ_vec : Fin m → ℝ := fun i ↦ θ i (j₀ i)
  have hρ_pos : ∀ i : Fin m, 0 < ρ_vec i := fun i ↦ hθ_pos i (j₀ i)
  have hρ_le_one : ∀ i : Fin m, ρ_vec i ≤ 1 := fun i ↦ by
    calc θ i (j₀ i) ≤ ∑ j : Fin (r i), θ i j :=
          Finset.single_le_sum (fun j _ ↦ (hθ_pos i j).le) (Finset.mem_univ (j₀ i))
      _ = 1 := hθ_sum i
  have huniv_ne : (Finset.univ : Finset (Fin m)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩
  let ρ : ℝ := Finset.univ.inf' huniv_ne ρ_vec
  have hρ_gt : 0 < ρ := (Finset.lt_inf'_iff huniv_ne).mpr fun i _ ↦ hρ_pos i
  have hρ_le : ∀ i : Fin m, ρ ≤ ρ_vec i := fun i ↦ Finset.inf'_le ρ_vec (Finset.mem_univ i)
  have hρ_one : ρ ≤ 1 := (hρ_le ⟨0, hm⟩).trans (hρ_le_one ⟨0, hm⟩)
  have hsub_split : ∀ i : Fin m,
      subTms y_t i - ρ • subTms y_hat i =
        (ρ_vec i - ρ) • monomialVec (2 * t) (restrictVec (P.Δ i) xStar) +
          ∑ j ∈ Finset.univ.erase (j₀ i), θ i j • monomialVec (2 * t) (u i j) := fun i ↦ by
    have hsum_split := (Finset.add_sum_erase Finset.univ
      (fun j ↦ θ i j • monomialVec (2 * t) (u i j)) (Finset.mem_univ (j₀ i))).symm
    rw [hy_decomp i, hsum_split, hj₀ i, hsub_hat i]
    ext α; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ρ_vec]; ring
  rcases lt_or_eq_of_le hρ_one with hρ_lt | hρ_eq
  · have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ_lt
    let y_tilde : SparseTms P.Δ t := (1 / (1 - ρ)) • (y_t - ρ • y_hat)
    have hy_t_f := SparseCopositiveProblem.isMomentFeasible_iff.mp hy_t_feas
    have hy_hat_f := SparseCopositiveProblem.isMomentFeasible_iff.mp hy_hat_feas
    have hxStar_f := SparseCopositiveProblem.isFeasible_iff.mp
      (SparseCopositiveProblem.mem_feasibleSet_iff.mp hxStar)
    have hy_tilde_feas : P.IsMomentFeasible t y_tilde := by
      rw [SparseCopositiveProblem.isMomentFeasible_iff]
      refine ⟨?_, fun r ↦ r.elim0, fun i ↦ ?_, fun i s ↦ ?_, ?_⟩
      · rw [projVec_smul, projVec_sub, projVec_smul, Matrix.mulVec_smul, Matrix.mulVec_sub,
          Matrix.mulVec_smul, hy_t_f.1, hy_hat_f.1]
        ext r; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        field_simp [h1mρ.ne']
      · have hmat : momentMat y_tilde i = (1 / (1 - ρ)) •
            ((ρ_vec i - ρ) •
              momentMatrix t
                (truncatedRieszMap t (monomialVec (2 * t) (restrictVec (P.Δ i) xStar))) +
              ∑ j ∈ Finset.univ.erase (j₀ i),
                θ i j • momentMatrix t (truncatedRieszMap t (monomialVec (2 * t) (u i j)))) := by
          rw [momentMat_def, subRiesz_def, subTms_smul, subTms_sub, subTms_smul,
            hsub_split i, truncatedRieszMap_smul, truncatedRieszMap_add, truncatedRieszMap_smul,
            momentMatrix_smul, momentMatrix_add, momentMatrix_smul]
          congr 2; ext α β
          simp only [momentMatrix_apply, truncatedRieszMap_apply, Finset.sum_apply, Pi.smul_apply,
            smul_eq_mul, Matrix.sum_apply, Matrix.smul_apply, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hmat]
        refine ((momentMatrix_monomialVec_posSemidef t _).smul (sub_nonneg.mpr (hρ_le i)) |>.add
          ?_).smul (one_div_nonneg.mpr h1mρ.le)
        refine Finset.sum_induction _ (fun M : Matrix _ _ ℝ ↦ M.PosSemidef)
          (fun _ _ hA hB ↦ hA.add hB) Matrix.PosSemidef.zero fun j _ ↦ ?_
        exact (momentMatrix_monomialVec_posSemidef t (u i j)).smul (hθ_pos i j).le
      · have hloc_mat : localizingCoordMat y_tilde i s = (1 / (1 - ρ)) •
            ((ρ_vec i - ρ) • localizingMatrix (t - 1) (X s)
              (truncatedRieszMap t (monomialVec (2 * t) (restrictVec (P.Δ i) xStar))) +
              ∑ j ∈ Finset.univ.erase (j₀ i),
                θ i j • localizingMatrix (t - 1) (X s)
                  (truncatedRieszMap t (monomialVec (2 * t) (u i j)))) := by
          rw [localizingCoordMat_def, subRiesz_def, subTms_smul, subTms_sub, subTms_smul,
            hsub_split i, truncatedRieszMap_smul, truncatedRieszMap_add, truncatedRieszMap_smul,
            localizingMatrix_smul_map, localizingMatrix_add_map, localizingMatrix_smul_map]
          congr 2; ext α β
          simp only [localizingMatrix_apply, truncatedRieszMap_apply, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul, Matrix.sum_apply, Matrix.smul_apply, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hloc_mat]
        refine (((localizingMatrix_X_monomialVec_posSemidef ht s
          (by rw [restrictVec_apply]; exact hxStar_f.2.2 s.1)).smul
            (sub_nonneg.mpr (hρ_le i))).add ?_).smul (one_div_nonneg.mpr h1mρ.le)
        refine Finset.sum_induction _ (fun M : Matrix _ _ ℝ ↦ M.PosSemidef)
          (fun _ _ hA hB ↦ hA.add hB) Matrix.PosSemidef.zero fun j _ ↦ ?_
        exact (localizingMatrix_X_monomialVec_posSemidef ht s (hu_nonneg i j s)).smul
          (hθ_pos i j).le
      · simp only [y_tilde, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hy_t_f.2.2.2.2,
          hy_hat_f.2.2.2.2]
        field_simp [h1mρ.ne']
    have hcomb : y_t = ρ • y_hat + (1 - ρ) • y_tilde := by
      ext α; simp only [y_tilde, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      field_simp [h1mρ.ne']; ring
    have heval_comb : P.evalTms yStar = ρ * P.evalTms y_hat + (1 - ρ) * P.evalTms y_tilde := by
      rw [← evalTms_truncTms_eq ht₀ htk yStar]
      change P.evalTms y_t = _
      rw [hcomb, P.evalTms_add, P.evalTms_smul, P.evalTms_smul]
    have hle_hat : P.evalTms yStar ≤ P.evalTms y_hat := EReal.coe_le_coe_iff.mp <| by
      rw [← hyStar.momentOptVal_eq, ← ht_eq]
      exact SparseCopositiveProblem.momentOptVal_le_of_isMomentFeasible hy_hat_feas
    have hle_tilde : P.evalTms yStar ≤ P.evalTms y_tilde := EReal.coe_le_coe_iff.mp <| by
      rw [← hyStar.momentOptVal_eq, ← ht_eq]
      exact SparseCopositiveProblem.momentOptVal_le_of_isMomentFeasible hy_tilde_feas
    have heval_eq : P.evalTms yStar = eval xStar P.objective := by
      rw [← evalTms_pointEvalSparseTms P ht₀ xStar]
      change P.evalTms yStar = P.evalTms y_hat
      nlinarith
    exact isMomentTight_and_isMinimizer_of_evalTms_eq hk hΔ hk₀ hyStar hxStar heval_eq
  · have hρ_all : ∀ i : Fin m, ρ_vec i = 1 := fun i ↦
      le_antisymm (hρ_le_one i) (hρ_eq ▸ hρ_le i)
    have herase_zero : ∀ i : Fin m, ∀ j ∈ Finset.univ.erase (j₀ i), θ i j = 0 := fun i j hj ↦ by
      have hsum_er : ∑ l ∈ Finset.univ.erase (j₀ i), θ i l = 0 := by
        have h := Finset.add_sum_erase Finset.univ (θ i) (Finset.mem_univ (j₀ i))
        have h0 : θ i (j₀ i) = 1 := hρ_all i
        linarith [hθ_sum i]
      exact le_antisymm
        (hsum_er ▸ Finset.single_le_sum (fun l _ ↦ (hθ_pos i l).le) hj) (hθ_pos i j).le
    have hsub_eq : ∀ i : Fin m, subTms y_t i = subTms y_hat i := fun i ↦ by
      have h0 := hsub_split i
      rw [hρ_eq, hρ_all i, sub_self, zero_smul, zero_add] at h0
      have hsum0 : (∑ j ∈ Finset.univ.erase (j₀ i), θ i j • monomialVec (2 * t) (u i j)) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by rw [herase_zero i j hj, zero_smul]
      rw [hsum0] at h0
      exact sub_eq_zero.mp (by simpa using h0)
    have heval_eq : P.evalTms yStar = eval xStar P.objective := by
      rw [← evalTms_truncTms_eq ht₀ htk yStar, ← evalTms_pointEvalSparseTms P ht₀ xStar]
      change P.evalTms y_t = P.evalTms y_hat
      simp only [SparseCopositiveProblem.evalTms_def, subRiesz_def, hsub_eq]
    exact isMomentTight_and_isMinimizer_of_evalTms_eq hk hΔ hk₀ hyStar hxStar heval_eq

end Theorem34

/-! ### 4. Remark 3.5 Counterexample (Necessity of `m₂ = 0`) -/

section Remark35

/-- The one-variable constrained sparse copositive problem of Remark 3.5:
minimize `x_0^4 - 3 x_0^2` subject to `-x_0 ≥ -1/2` (`x_0 ≤ 1/2`) and `x_0 ≥ 0`. -/
@[expose] noncomputable def remark35Problem : SparseCopositiveProblem 1 1 0 1 where
  Δ := fun _ ↦ ({0} : Finset (Fin 1))
  f := fun _ ↦
    let u : MvPolynomial ({0} : Finset (Fin 1)) ℝ := X ⟨0, Finset.mem_singleton_self 0⟩
    u ^ 4 - 3 * u ^ 2
  A := 0
  b := 0
  C := Matrix.of fun _ _ ↦ -1
  d := ![-1 / 2]

private lemma remark35Problem_eval_objective (x : Fin 1 → ℝ) :
    eval x remark35Problem.objective = x 0 ^ 4 - 3 * x 0 ^ 2 := by
  simp [remark35Problem, SparseCopositiveProblem.objective_def]

private lemma remark35Problem_mem_feasibleSet_iff {x : Fin 1 → ℝ} :
    x ∈ remark35Problem.feasibleSet ↔ 0 ≤ x 0 ∧ x 0 ≤ 1 / 2 := by
  simp only [SparseCopositiveProblem.mem_feasibleSet_iff, SparseCopositiveProblem.isFeasible_iff,
    remark35Problem, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Fin.isValue, Matrix.of_apply,
    Matrix.cons_val_fin_one, Fin.forall_fin_one]
  constructor
  · rintro ⟨_, h1, h2⟩; exact ⟨h2, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨by ext r; exact r.elim0, by linarith, h1⟩

/-- **Remark 3.5 Counterexample**: when an inequality constraint `C x ≥ d` is present, Theorem 3.4
can fail. For `remark35Problem` (`min x^4 - 3 x^2` s.t. `0 ≤ x ≤ 1/2`), `optVal = -11/16` (attained
at `![1/2]`), `x^* = 0` is feasible with `f(0) = 0 > -11/16` (not a minimizer), and
`y^* = (1/2) ([0]_4 + [1]_4)` is moment-feasible at order `2` with atomic support `{![0], ![1]}`
containing `0` and `evalTms y^* = -1`, while `(2, 0, ![2])` is SOS-feasible at order `2` with bound
`-1`, so `sosOptVal 2 = momentOptVal 2 = -1 < -11/16` and `¬ IsMomentTight 2`. -/
theorem remark35_counterexample :
    let yStar : SparseTms remark35Problem.Δ 2 :=
      (1 / 2 : ℝ) •
        (pointEvalSparseTms remark35Problem.Δ 2 0 + pointEvalSparseTms remark35Problem.Δ 2 ![1])
    IsCliqueCover remark35Problem.Δ ∧
      remark35Problem.IsMinimizer ![1 / 2] ∧
      remark35Problem.optVal = ((-11 / 16 : ℝ) : EReal) ∧
      (0 : Fin 1 → ℝ) ∈ remark35Problem.feasibleSet ∧
      eval (0 : Fin 1 → ℝ) remark35Problem.objective = 0 ∧
      ¬ remark35Problem.IsMinimizer 0 ∧
      remark35Problem.IsMomentFeasible 2 yStar ∧
      remark35Problem.evalTms yStar = -1 ∧
      IsAtomicSupportedOnNonnegOrthant 2 (subTms (truncTms 2 le_rfl yStar) 0)
        {restrictVec (remark35Problem.Δ 0) 0, restrictVec (remark35Problem.Δ 0) ![1]} ∧
      restrictVec (remark35Problem.Δ 0) 0 ∈
        ({restrictVec (remark35Problem.Δ 0) 0, restrictVec (remark35Problem.Δ 0) ![1]} :
          Set (remark35Problem.Δ 0 → ℝ)) ∧
      remark35Problem.IsSOSFeasible 2 (-1) 0 ![2] ∧
      remark35Problem.sosOptVal 2 = (-1 : EReal) ∧
      remark35Problem.momentOptVal 2 = (-1 : EReal) ∧
      ¬ remark35Problem.IsMomentTight 2 := by
  intro yStar
  have hΔ : IsCliqueCover remark35Problem.Δ := isCliqueCover_iff.mpr fun j ↦ by
    fin_cases j; exact ⟨0, Finset.mem_singleton_self 0⟩
  have hk₀ : remark35Problem.initOrder ≤ 2 := remark35Problem.initOrder_le_iff.mpr <| by
    rw [SparseCopositiveProblem.objective_def, Fin.sum_univ_one, liftPoly_totalDegree]
    dsimp only [remark35Problem]
    refine (totalDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (totalDegree_pow _ 4).trans (by simp)
    · exact (totalDegree_mul _ _).trans
        (Nat.add_le_add ((totalDegree_ofNat_le 3).trans (by omega))
          ((totalDegree_pow _ 2).trans (by simp)))
  have hhalf_feas : (![1 / 2] : Fin 1 → ℝ) ∈ remark35Problem.feasibleSet :=
    remark35Problem_mem_feasibleSet_iff.mpr ⟨by norm_num, by norm_num⟩
  have hhalf_eval : eval (![1 / 2] : Fin 1 → ℝ) remark35Problem.objective = -11 / 16 := by
    rw [remark35Problem_eval_objective]; norm_num
  have hhalf_min : remark35Problem.IsMinimizer ![1 / 2] := by
    refine SparseCopositiveProblem.isMinimizer_iff.mpr ⟨hhalf_feas, fun z hz ↦ ?_⟩
    obtain ⟨hz0, hzhalf⟩ := remark35Problem_mem_feasibleSet_iff.mp hz
    rw [hhalf_eval, remark35Problem_eval_objective]
    have hsq1 : z 0 ^ 2 - 1 / 4 ≤ 0 := by nlinarith
    have hsq2 : z 0 ^ 2 - 11 / 4 ≤ 0 := by linarith
    have hprod := mul_nonneg_of_nonpos_of_nonpos hsq1 hsq2
    linarith
  have hopt : remark35Problem.optVal = ((-11 / 16 : ℝ) : EReal) := by
    rw [hhalf_min.optVal_eq, hhalf_eval]
  have h0_feas : (0 : Fin 1 → ℝ) ∈ remark35Problem.feasibleSet :=
    remark35Problem_mem_feasibleSet_iff.mpr ⟨le_rfl, by norm_num⟩
  have h0_eval : eval (0 : Fin 1 → ℝ) remark35Problem.objective = 0 := by
    rw [remark35Problem_eval_objective]; norm_num
  have h0_not_min : ¬ remark35Problem.IsMinimizer 0 := fun h0 ↦ by
    have hle := (SparseCopositiveProblem.isMinimizer_iff.mp h0).2 ![1 / 2] hhalf_feas; linarith
  have hyStar_feas : remark35Problem.IsMomentFeasible 2 yStar := by
    rw [SparseCopositiveProblem.isMomentFeasible_iff]
    refine ⟨by ext r; exact r.elim0, fun r ↦ ?_, fun i ↦ ?_, fun i s ↦ ?_, ?_⟩
    · fin_cases r
      have hproj : projVec remark35Problem.Δ yStar = ![1 / 2] := by
        simp only [yStar, projVec_smul, projVec_add,
          projVec_pointEvalSparseTms (by omega : 1 ≤ 2) hΔ]
        ext j; fin_cases j; simp
      rw [hproj]; simp [remark35Problem, Matrix.mulVec, dotProduct]; norm_num
    · fin_cases i; exact momentMat_two_point_posSemidef remark35Problem.Δ 0 ![1] 0
    · fin_cases i
      exact localizingCoordMat_two_point_posSemidef remark35Problem.Δ
        (fun j ↦ by simp) (fun j ↦ by fin_cases j; simp) 0 s
    · simp [yStar]; norm_num
  have hyStar_eval : remark35Problem.evalTms yStar = -1 := by
    simp only [yStar, SparseCopositiveProblem.evalTms_smul, SparseCopositiveProblem.evalTms_add,
      evalTms_pointEvalSparseTms remark35Problem hk₀, remark35Problem_eval_objective]
    norm_num
  have hatomic : IsAtomicSupportedOnNonnegOrthant 2 (subTms (truncTms 2 le_rfl yStar) 0)
      {restrictVec (remark35Problem.Δ 0) 0, restrictVec (remark35Problem.Δ 0) ![1]} := by
    refine ⟨2, ![1 / 2, 1 / 2],
      ![restrictVec (remark35Problem.Δ 0) 0, restrictVec (remark35Problem.Δ 0) ![1]],
      fun j ↦ by fin_cases j <;> norm_num, by simp; norm_num,
      fun j s ↦ by fin_cases j <;> simp, ?_, ?_⟩
    · ext v
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact ⟨fun h ↦ h.imp Eq.symm Eq.symm, fun h ↦ h.imp Eq.symm Eq.symm⟩
    · ext α
      have htrunc : truncTms 2 le_rfl yStar = yStar := by ext β; simp
      rw [htrunc]
      simp only [yStar, subTms_apply, pointEvalSparseTms_apply,
        Fin.sum_univ_two, Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, monomialVec_apply]
      have hmon : ∀ x : Fin 1 → ℝ, (∏ j : Fin 1, x j ^ (embedIndex 0 α).1 j) =
          ∏ s : remark35Problem.Δ 0, restrictVec (remark35Problem.Δ 0) x s ^ α.1 s := fun x ↦ by
        have h1 : (∏ j : Fin 1, x j ^ (embedIndex 0 α).1 j) =
            eval x (monomial (α.1.mapDomain Subtype.val) (1 : ℝ)) := by
          rw [eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
            embedIndex_coe]
        have h2 := eval_liftPoly (remark35Problem.Δ 0) x (monomial α.1 (1 : ℝ))
        rw [liftPoly_monomial] at h2
        rw [h1, h2, eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
      rw [hmon 0]
      simp only [restrictVec_apply, Matrix.cons_val_fin_one, one_pow, Finset.prod_const_one]; ring
  have hsos : remark35Problem.IsSOSFeasible 2 (-1) 0 ![2] := by
    refine SparseCopositiveProblem.isSOSFeasible_iff.mpr
      ⟨fun r ↦ by fin_cases r; norm_num, ?_⟩
    let i0 : remark35Problem.Δ 0 := ⟨0, Finset.mem_singleton_self 0⟩
    let u : MvPolynomial (remark35Problem.Δ 0) ℝ := X i0
    let q0 : MvPolynomial (remark35Problem.Δ 0) ℝ := (u ^ 2 - u) ^ 2 + 2 * u * (u - 1) ^ 2
    have hpoly : remark35Problem.objective - remark35Problem.lagrangePoly 0 ![2] - C (-1) =
        liftPoly (remark35Problem.Δ 0) q0 := by
      refine MvPolynomial.funext fun x ↦ ?_
      have hlhs :
          eval x (remark35Problem.objective - remark35Problem.lagrangePoly 0 ![2] - C (-1)) =
            x 0 * 2 - x 0 ^ 2 * 3 + x 0 ^ 4 := by
        simp [remark35Problem, SparseCopositiveProblem.objective_def,
          SparseCopositiveProblem.lagrangePoly_def]; ring
      have hrhs : eval x (liftPoly (remark35Problem.Δ 0) q0) =
          (x 0 ^ 2 - x 0) ^ 2 + 2 * x 0 * (x 0 - 1) ^ 2 := by
        simp only [eval_liftPoly, q0, u, i0, map_add, map_sub, map_mul, map_pow, map_one,
          map_ofNat, eval_X, restrictVec_apply]
      rw [hlhs, hrhs]; ring
    rw [hpoly]
    refine isSparseQMod_of_liftPoly remark35Problem.Δ 0 ?_
    have hsq1 : IsBoundedDegreeSOS 2 ((u ^ 2 - u) ^ 2) := isBoundedDegreeSOS_sq <| by
      refine (totalDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact (totalDegree_pow _ 2).trans (by simp [u])
      · simp [u]
    have hsq2 : IsBoundedDegreeSOS (2 - 1) ((2 : ℝ) • (u - 1) ^ 2) :=
      (isBoundedDegreeSOS_sq <| by
        refine (totalDegree_sub_le _ _).trans (max_le ?_ ?_)
        · simp [u]
        · simp).smul (by norm_num)
    have hq0_eq : q0 = (u ^ 2 - u) ^ 2 + X i0 * ((2 : ℝ) • (u - 1) ^ 2) := by
      simp only [q0, u, smul_eq_C_mul, map_ofNat]; ring
    rw [hq0_eq]
    exact (isNonnegOrthantQMod_of_isBoundedDegreeSOS hsq1).add
      (isNonnegOrthantQMod_X_mul_of_isBoundedDegreeSOS (by omega : 1 ≤ 2) i0 hsq2)
  have hsos_eq : remark35Problem.sosOptVal 2 = (-1 : EReal) :=
    le_antisymm
      ((sosOptVal_le_momentOptVal (by omega : 1 ≤ 2) hΔ).trans <|
        (SparseCopositiveProblem.momentOptVal_le_of_isMomentFeasible hyStar_feas).trans
          (by rw [hyStar_eval]; rfl))
      (SparseCopositiveProblem.le_sosOptVal_of_isSOSFeasible hsos)
  have hmom_eq : remark35Problem.momentOptVal 2 = (-1 : EReal) :=
    le_antisymm
      ((SparseCopositiveProblem.momentOptVal_le_of_isMomentFeasible hyStar_feas).trans
        (by rw [hyStar_eval]; rfl))
      (hsos_eq ▸ sosOptVal_le_momentOptVal (by omega : 1 ≤ 2) hΔ)
  refine ⟨hΔ, hhalf_min, hopt, h0_feas, h0_eval, h0_not_min, hyStar_feas, hyStar_eval,
    hatomic, Set.mem_insert _ _, hsos, hsos_eq, hmom_eq, fun htight ↦ ?_⟩
  rw [SparseCopositiveProblem.isMomentTight_iff, hmom_eq, hopt] at htight
  have hne : (-1 : ℝ) ≠ -11 / 16 := by norm_num
  exact hne (EReal.coe_eq_coe_iff.mp htight)

/-- Explicit witness confirming the support-set correction for eq. (3.9)
(`SpaCop_arXiv_1st.tex:749`): in `remark35Problem`, `y^* = (1/2)([0]_4 + [1]_4)` is moment-feasible
and flat at `t = 2` with support `{![0], ![1]} ⊆ ℝ_+^{Δ_0}`, yet
`![1] ∉ remark35Problem.feasibleSet`. -/
theorem eq39_not_supported_in_K_witness :
    let yStar : SparseTms remark35Problem.Δ 2 :=
      (1 / 2 : ℝ) •
        (pointEvalSparseTms remark35Problem.Δ 2 0 + pointEvalSparseTms remark35Problem.Δ 2 ![1])
    remark35Problem.IsMomentFeasible 2 yStar ∧
      IsAtomicSupportedOnNonnegOrthant 2 (subTms (truncTms 2 le_rfl yStar) 0)
        {restrictVec (remark35Problem.Δ 0) 0, restrictVec (remark35Problem.Δ 0) ![1]} ∧
      (![1] : Fin 1 → ℝ) ∉ remark35Problem.feasibleSet := by
  intro yStar
  have h := remark35_counterexample
  refine ⟨h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, fun hmem ↦ ?_⟩
  have hle := (remark35Problem_mem_feasibleSet_iff.mp hmem).2
  norm_num at hle

end Remark35

/-! ### 5. Example 3.6: Four-Variable Multi-Point Extraction -/

section Example36

/-- Clique family `Δ = ![{0, 1}, {1, 2}, {2, 3}]` of Example 3.6. -/
@[expose] def example36Cliques : Fin 3 → Finset (Fin 4) := ![{0, 1}, {1, 2}, {2, 3}]

/-- Left variable index of clique `i` in Example 3.6. -/
@[expose] def example36Left : (i : Fin 3) → example36Cliques i
  | ⟨0, _⟩ => ⟨0, by simp [example36Cliques]⟩
  | ⟨1, _⟩ => ⟨1, by simp [example36Cliques]⟩
  | ⟨2, _⟩ => ⟨2, by simp [example36Cliques]⟩

/-- Right variable index of clique `i` in Example 3.6. -/
@[expose] def example36Right : (i : Fin 3) → example36Cliques i
  | ⟨0, _⟩ => ⟨1, by simp [example36Cliques]⟩
  | ⟨1, _⟩ => ⟨2, by simp [example36Cliques]⟩
  | ⟨2, _⟩ => ⟨3, by simp [example36Cliques]⟩

/-- The four-variable chained-clique sparse copositive optimization problem of Example 3.6:
minimize `f_1(x_1, x_2) + f_2(x_2, x_3) + f_3(x_3, x_4)`
subject to `x_1 + 2 x_2 + 2 x_3 + x_4 = 9`, `x_1 + x_4 ≥ 3`, and `x ≥ 0`. -/
@[expose] noncomputable def example36Problem : SparseCopositiveProblem 4 3 1 1 where
  Δ := example36Cliques
  f := fun i ↦
    let u : MvPolynomial (example36Cliques i) ℝ := X (example36Left i)
    let v : MvPolynomial (example36Cliques i) ℝ := X (example36Right i)
    u ^ 2 * v ^ 2 + u ^ 2 - 2 * u * v + v ^ 2 - 6 * u - 6 * v
  A := Matrix.of fun _ j ↦ (![1, 2, 2, 1] : Fin 4 → ℝ) j
  b := ![9]
  C := Matrix.of fun _ j ↦ (![1, 0, 0, 1] : Fin 4 → ℝ) j
  d := ![3]

private lemma example36Problem_eval_objective (x : Fin 4 → ℝ) :
    eval x example36Problem.objective =
      (x 0 ^ 2 * x 1 ^ 2 + x 0 ^ 2 - 2 * x 0 * x 1 + x 1 ^ 2 - 6 * x 0 - 6 * x 1) +
        (x 1 ^ 2 * x 2 ^ 2 + x 1 ^ 2 - 2 * x 1 * x 2 + x 2 ^ 2 - 6 * x 1 - 6 * x 2) +
        (x 2 ^ 2 * x 3 ^ 2 + x 2 ^ 2 - 2 * x 2 * x 3 + x 3 ^ 2 - 6 * x 2 - 6 * x 3) := by
  simp only [example36Problem, SparseCopositiveProblem.objective_def, eval_liftPoly,
    Fin.sum_univ_three, Fin.isValue, map_add, map_sub, map_mul, map_pow, map_ofNat, eval_X,
    restrictVec_apply, example36Left, example36Right]

/-- **Example 3.6**: for `example36Problem`,
`(2, 0, 0)` is SOS-feasible at order `2` with bound `-39`, the two points
`x^{*,1} = ![1, 2, 1, 2]` and `x^{*,2} = ![2, 1, 2, 1]` are both global minimizers with optimal
value `-39`, the equal-weight two-atom moment sequence `y^* = (1/2)([x^{*,1}]_4 + [x^{*,2}]_4)`
is a moment minimizer at order `2` with atomic decompositions on all three cliques, and the
sparse Moment–SOS hierarchy is tight at order `2`. -/
theorem example36_minimizers_and_tight :
    let x1 : Fin 4 → ℝ := ![1, 2, 1, 2]
    let x2 : Fin 4 → ℝ := ![2, 1, 2, 1]
    let yStar : SparseTms example36Problem.Δ 2 :=
      (1 / 2 : ℝ) •
        (pointEvalSparseTms example36Problem.Δ 2 x1 + pointEvalSparseTms example36Problem.Δ 2 x2)
    IsCliqueCover example36Problem.Δ ∧
      example36Problem.IsSOSFeasible 2 (-39) 0 0 ∧
      example36Problem.IsMinimizer x1 ∧
      example36Problem.IsMinimizer x2 ∧
      example36Problem.optVal = ((-39 : ℝ) : EReal) ∧
      example36Problem.IsMomentMinimizer 2 yStar ∧
      (∀ i : Fin 3, IsAtomicSupportedOnNonnegOrthant 2 (subTms (truncTms 2 le_rfl yStar) i)
        {restrictVec (example36Problem.Δ i) x1, restrictVec (example36Problem.Δ i) x2}) ∧
      example36Problem.IsSOSTight 2 ∧
      example36Problem.IsMomentTight 2 ∧
      example36Problem.IsHierarchyTight := by
  intro x1 x2 yStar
  have hΔ : IsCliqueCover example36Problem.Δ := isCliqueCover_iff.mpr fun j ↦ by
    fin_cases j
    · exact ⟨0, by simp [example36Problem, example36Cliques]⟩
    · exact ⟨0, by simp [example36Problem, example36Cliques]⟩
    · exact ⟨1, by simp [example36Problem, example36Cliques]⟩
    · exact ⟨2, by simp [example36Problem, example36Cliques]⟩
  have hk₀ : example36Problem.initOrder ≤ 2 := example36Problem.initOrder_le_iff.mpr <| by
    rw [SparseCopositiveProblem.objective_def]
    refine totalDegree_finsetSum_le fun i _ ↦ ?_
    rw [liftPoly_totalDegree]; dsimp only [example36Problem]
    refine (totalDegree_sub_le _ _).trans (max_le ?_
      ((totalDegree_mul _ _).trans (Nat.add_le_add ((totalDegree_ofNat_le 6).trans (by omega))
        (by simp))))
    refine (totalDegree_sub_le _ _).trans (max_le ?_
      ((totalDegree_mul _ _).trans (Nat.add_le_add ((totalDegree_ofNat_le 6).trans (by omega))
        (by simp))))
    refine (totalDegree_add _ _).trans (max_le ?_
      ((totalDegree_pow _ 2).trans (by simp)))
    refine (totalDegree_sub_le _ _).trans (max_le ?_
      ((totalDegree_mul _ _).trans
        (Nat.add_le_add ((totalDegree_mul _ _).trans
          (Nat.add_le_add ((totalDegree_ofNat_le 2).trans (by omega)) (by simp))) (by simp))))
    refine (totalDegree_add _ _).trans (max_le ?_
      ((totalDegree_pow _ 2).trans (by simp)))
    exact (totalDegree_mul _ _).trans
      (Nat.add_le_add ((totalDegree_pow _ 2).trans (by simp))
        ((totalDegree_pow _ 2).trans (by simp)))
  have hsos : example36Problem.IsSOSFeasible 2 (-39) 0 0 := by
    refine SparseCopositiveProblem.isSOSFeasible_iff.mpr
      ⟨fun _ ↦ le_rfl, isSparseQMod_iff.mpr ?_⟩
    let q : (i : Fin 3) → MvPolynomial (example36Cliques i) ℝ := fun i ↦
      (X (example36Left i) * X (example36Right i) - 2) ^ 2 +
        (X (example36Left i) + X (example36Right i) - 3) ^ 2
    have hobj_eq : example36Problem.objective - example36Problem.lagrangePoly 0 0 - C (-39) =
        ∑ i : Fin 3, liftPoly (example36Cliques i) (q i) := by
      refine MvPolynomial.funext fun x ↦ ?_
      have hlhs :
          eval x (example36Problem.objective - example36Problem.lagrangePoly 0 0 - C (-39)) =
            eval x example36Problem.objective + 39 := by
        simp [example36Problem, SparseCopositiveProblem.lagrangePoly_def]
      have hrhs : eval x (∑ i : Fin 3, liftPoly (example36Cliques i) (q i)) =
          ((x 0 * x 1 - 2) ^ 2 + (x 0 + x 1 - 3) ^ 2) +
            ((x 1 * x 2 - 2) ^ 2 + (x 1 + x 2 - 3) ^ 2) +
            ((x 2 * x 3 - 2) ^ 2 + (x 2 + x 3 - 3) ^ 2) := by
        rw [Fin.sum_univ_three, map_add, map_add, eval_liftPoly, eval_liftPoly, eval_liftPoly]
        dsimp only [q]
        simp only [Fin.isValue, map_add, map_sub, map_mul, map_pow, map_ofNat, eval_X,
          restrictVec_apply, example36Left, example36Right]
      rw [hlhs, example36Problem_eval_objective, hrhs]; ring
    rw [hobj_eq]
    refine ⟨q, fun i ↦ ?_, rfl⟩
    dsimp only [example36Problem, q]
    have hsq1 : IsBoundedDegreeSOS 2
        ((X (example36Left i) * X (example36Right i) - 2 :
          MvPolynomial (example36Cliques i) ℝ) ^ 2) := isBoundedDegreeSOS_sq <| by
      refine (totalDegree_sub_le _ _).trans (max_le ?_ ((totalDegree_ofNat_le 2).trans (by omega)))
      exact (totalDegree_mul _ _).trans (by simp)
    have hsq2 : IsBoundedDegreeSOS 2
        ((X (example36Left i) + X (example36Right i) - 3 :
          MvPolynomial (example36Cliques i) ℝ) ^ 2) := isBoundedDegreeSOS_sq <| by
      refine (totalDegree_sub_le _ _).trans (max_le ?_ ((totalDegree_ofNat_le 3).trans (by omega)))
      exact (totalDegree_add _ _).trans (max_le (by simp) (by simp))
    exact (isNonnegOrthantQMod_of_isBoundedDegreeSOS hsq1).add
      (isNonnegOrthantQMod_of_isBoundedDegreeSOS hsq2)
  have hx1_feas : x1 ∈ example36Problem.feasibleSet := by
    rw [SparseCopositiveProblem.mem_feasibleSet_iff, SparseCopositiveProblem.isFeasible_iff]
    refine ⟨?_, fun r ↦ ?_, fun j ↦ ?_⟩
    · ext r; fin_cases r
      simp [example36Problem, x1, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; norm_num
    · fin_cases r
      simp [example36Problem, x1, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; norm_num
    · fin_cases j <;> simp [x1]
  have hx2_feas : x2 ∈ example36Problem.feasibleSet := by
    rw [SparseCopositiveProblem.mem_feasibleSet_iff, SparseCopositiveProblem.isFeasible_iff]
    refine ⟨?_, fun r ↦ ?_, fun j ↦ ?_⟩
    · ext r; fin_cases r
      simp [example36Problem, x2, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; norm_num
    · fin_cases r
      simp [example36Problem, x2, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; norm_num
    · fin_cases j <;> simp [x2]
  have hx1_eval : eval x1 example36Problem.objective = -39 := by
    rw [example36Problem_eval_objective]; simp [x1]; norm_num
  have hx2_eval : eval x2 example36Problem.objective = -39 := by
    rw [example36Problem_eval_objective]; simp [x2]; norm_num
  have hlower : ∀ z ∈ example36Problem.feasibleSet, -39 ≤ eval z example36Problem.objective :=
    fun z hz ↦ by
      have h := sosFeasible_le_evalTms (by omega : 1 ≤ 2) hΔ hsos
        (pointEvalSparseTms_isMomentFeasible (by omega : 1 ≤ 2) hΔ hz)
      rwa [evalTms_pointEvalSparseTms example36Problem hk₀ z] at h
  have hx1_min : example36Problem.IsMinimizer x1 :=
    SparseCopositiveProblem.isMinimizer_iff.mpr ⟨hx1_feas, fun z hz ↦ hx1_eval ▸ hlower z hz⟩
  have hx2_min : example36Problem.IsMinimizer x2 :=
    SparseCopositiveProblem.isMinimizer_iff.mpr ⟨hx2_feas, fun z hz ↦ hx2_eval ▸ hlower z hz⟩
  have hopt : example36Problem.optVal = ((-39 : ℝ) : EReal) := by
    rw [hx1_min.optVal_eq, hx1_eval]
  have hyStar_feas : example36Problem.IsMomentFeasible 2 yStar := by
    rw [SparseCopositiveProblem.isMomentFeasible_iff]
    have hproj : projVec example36Problem.Δ yStar = (1 / 2 : ℝ) • (x1 + x2) := by
      simp only [yStar, projVec_smul, projVec_add,
        projVec_pointEvalSparseTms (by omega : 1 ≤ 2) hΔ]
    refine ⟨?_, fun r ↦ ?_, fun i ↦ ?_, fun i s ↦ ?_, ?_⟩
    · rw [hproj]; ext r; fin_cases r
      simp [example36Problem, x1, x2, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; norm_num
    · rw [hproj]; fin_cases r
      simp [example36Problem, x1, x2, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; norm_num
    · exact momentMat_two_point_posSemidef example36Problem.Δ x1 x2 i
    · exact localizingCoordMat_two_point_posSemidef example36Problem.Δ
        (fun j ↦ by fin_cases j <;> simp [x1])
        (fun j ↦ by fin_cases j <;> simp [x2]) i s
    · simp [yStar]; norm_num
  have hyStar_eval : example36Problem.evalTms yStar = -39 := by
    simp only [yStar, SparseCopositiveProblem.evalTms_smul, SparseCopositiveProblem.evalTms_add,
      evalTms_pointEvalSparseTms example36Problem hk₀, hx1_eval, hx2_eval]
    norm_num
  have hyStar_min : example36Problem.IsMomentMinimizer 2 yStar :=
    SparseCopositiveProblem.isMomentMinimizer_iff.mpr
      ⟨hyStar_feas, fun z hz ↦ hyStar_eval ▸ sosFeasible_le_evalTms (by omega : 1 ≤ 2) hΔ hsos hz⟩
  have hatomic : ∀ i : Fin 3,
      IsAtomicSupportedOnNonnegOrthant 2 (subTms (truncTms 2 le_rfl yStar) i)
        {restrictVec (example36Problem.Δ i) x1,
         restrictVec (example36Problem.Δ i) x2} := fun i ↦ by
    refine ⟨2, ![1 / 2, 1 / 2],
      ![restrictVec (example36Problem.Δ i) x1, restrictVec (example36Problem.Δ i) x2],
      fun j ↦ by fin_cases j <;> norm_num, by simp; norm_num,
      fun j s ↦ ?_, ?_, ?_⟩
    · fin_cases j <;> fin_cases i <;> fin_cases s <;>
        simp [x1, x2, example36Problem, example36Cliques]
    · ext v
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact ⟨fun h ↦ h.imp Eq.symm Eq.symm, fun h ↦ h.imp Eq.symm Eq.symm⟩
    · ext α
      have htrunc : truncTms 2 le_rfl yStar = yStar := by ext β; simp
      rw [htrunc]
      simp only [yStar, subTms_apply, pointEvalSparseTms_apply,
        Fin.sum_univ_two, Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, monomialVec_apply]
      have hmon : ∀ x : Fin 4 → ℝ, (∏ j : Fin 4, x j ^ (embedIndex i α).1 j) =
          ∏ s : example36Problem.Δ i, restrictVec (example36Problem.Δ i) x s ^ α.1 s := fun x ↦ by
        have h1 : (∏ j : Fin 4, x j ^ (embedIndex i α).1 j) =
            eval x (monomial (α.1.mapDomain Subtype.val) (1 : ℝ)) := by
          rw [eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
            embedIndex_coe]
        have h2 := eval_liftPoly (example36Problem.Δ i) x (monomial α.1 (1 : ℝ))
        rw [liftPoly_monomial] at h2
        rw [h1, h2, eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
      rw [hmon x1, hmon x2]; ring
  have hsos_tight : example36Problem.IsSOSTight 2 := by
    rw [SparseCopositiveProblem.isSOSTight_iff, hopt]
    exact le_antisymm
      ((sosOptVal_le_momentOptVal (by omega : 1 ≤ 2) hΔ).trans
        ((momentOptVal_le_optVal (by omega : 1 ≤ 2) hΔ hk₀).trans (by rw [hopt])))
      (SparseCopositiveProblem.le_sosOptVal_of_isSOSFeasible hsos)
  have hmom_tight : example36Problem.IsMomentTight 2 := by
    rw [SparseCopositiveProblem.isMomentTight_iff, hyStar_min.momentOptVal_eq, hyStar_eval, hopt]
  exact ⟨hΔ, hsos, hx1_min, hx2_min, hopt, hyStar_min, hatomic, hsos_tight, hmom_tight,
    SparseCopositiveProblem.isHierarchyTight_iff.mpr ⟨2, by omega, hk₀, hsos_tight, hmom_tight⟩⟩

end Example36

end Papers.arxiv_2604_00180

end
