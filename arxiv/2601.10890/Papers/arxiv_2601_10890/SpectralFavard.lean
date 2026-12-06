module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amílcar Branquinho, Ana Foulquié-Moreno,
   Manuel Mañas, "Spectral theory for Markov chains with transition matrix admitting a
   stochastic bidiagonal factorization", arXiv:2601.10890, https://arxiv.org/abs/2601.10890.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_10890.TruncatedSpectral
public import Papers.arxiv_2601_10890.WeakStarMeasures

import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.Topology.Algebra.Polynomial

/-!
# Canonical Initial Conditions, Christoffel Positivity, and Favard Spectral Theorem

Canonical PBF initial condition matrices `(ξ, ν)` with strictly positive Christoffel numbers
`(ρ, μ)`, discrete spectral measure matrices, biorthogonality and multiple orthogonality relations,
and the Favard spectral representation theorem on `[0, 1]` for stochastic transition matrices
admitting a normalized PBF in *Spectral theory for Markov chains with transition matrix admitting a
stochastic bidiagonal factorization* (`arXiv:2601.10890`). All declarations are proved under
standard Lean axioms.

## Main declarations

* Canonical PBF initial conditions & Christoffel positivity: `canonUpperSemi`, `canonLowerSemi`,
  `canonUpsilon`, `canonXi`, `canonLambdaT`, `canonNu`, `isLowerUnitriangular_canonUpsilon`,
  `isLowerUnitriangular_canonXi`, `isLowerUnitriangular_canonLambdaT`,
  `isLowerUnitriangular_canonNu`, `christoffelRho_canonXi_pos`, `christoffelMu_canonNu_pos`.
* Discrete spectral measures: `discreteSpectralMeasure`, `isFiniteMeasure_discreteSpectralMeasure`,
  `integral_discreteSpectralMeasure`, `discreteSpectralMeasure_compl_Icc_eq_zero`,
  `discreteSpectralMeasure_univ_toReal_le`, `discrete_biorthogonality`,
  `discrete_spectral_representation`, `discrete_left_orthogonality`,
  `discrete_right_orthogonality`.
* Favard spectral theorem: `SpectralMeasureMatrix`, `exists_favard_spectral_measures`,
  `exists_spectralMeasureMatrix`.
-/

public section

namespace Papers.arxiv_2601_10890

open Filter Matrix MeasureTheory Polynomial ProbabilityTheory Topology
open scoped BigOperators ENNReal Polynomial

/-! ### Private semi-infinite product and measure helpers -/

private lemma truncMat_semiListProd_of_lower_aux (N : ℕ) :
    ∀ (l : List (ℕ → ℕ → ℝ)), (∀ A ∈ l, ∀ i j, i < j → A i j = 0) →
      truncMat N (semiListProd l) = (l.map (truncMat N)).prod
  | [], _ => by simp
  | A :: l, hl => by
    rw [semiListProd_cons, truncMat_semiMul_of_lower N (hl A List.mem_cons_self),
      truncMat_semiListProd_of_lower_aux N l (fun B hB ↦ hl B (List.mem_cons_of_mem A hB)),
      List.map_cons, List.prod_cons]

private lemma semiListProd_eq_zero_of_upper_aux :
    ∀ (l : List (ℕ → ℕ → ℝ)), (∀ A ∈ l, ∀ i j, j < i → A i j = 0) →
      ∀ i j, j < i → semiListProd l i j = 0
  | [], _, i, j, hij => by simp [show i ≠ j by omega]
  | A :: l, hl, i, j, hij => by
    rw [semiListProd_cons, semiMul_apply]
    refine (tsum_congr fun k ↦ ?_).trans tsum_zero
    by_cases hki : k < i
    · simp [hl A List.mem_cons_self i k hki]
    · simp [semiListProd_eq_zero_of_upper_aux l (fun B hB ↦ hl B (List.mem_cons_of_mem A hB))
        k j (by omega)]

private lemma semiListProd_eq_zero_of_lower_aux :
    ∀ (l : List (ℕ → ℕ → ℝ)), (∀ A ∈ l, ∀ i j, i < j → A i j = 0) →
      ∀ i j, i < j → semiListProd l i j = 0
  | [], _, i, j, hij => by simp [show i ≠ j by omega]
  | A :: l, hl, i, j, hij => by
    rw [semiListProd_cons, semiMul_apply]
    refine (tsum_congr fun k ↦ ?_).trans tsum_zero
    by_cases hik : i < k
    · simp [hl A List.mem_cons_self i k hik]
    · simp [semiListProd_eq_zero_of_lower_aux l (fun B hB ↦ hl B (List.mem_cons_of_mem A hB))
        k j (by omega)]

private lemma truncMat_semiListProd_of_upper_aux (N : ℕ) :
    ∀ (l : List (ℕ → ℕ → ℝ)), (∀ A ∈ l, ∀ i j, j < i → A i j = 0) →
      truncMat N (semiListProd l) = (l.map (truncMat N)).prod
  | [], _ => by simp
  | A :: l, hl => by
    have hl' : ∀ B ∈ l, ∀ i j, j < i → B i j = 0 := fun B hB ↦ hl B (List.mem_cons_of_mem A hB)
    rw [semiListProd_cons, truncMat_semiMul_of_upper N (semiListProd_eq_zero_of_upper_aux l hl'),
      truncMat_semiListProd_of_upper_aux N l hl', List.map_cons, List.prod_cons]

private lemma semiListProd_diag_eq_one_of_upper :
    ∀ (l : List (ℕ → ℕ → ℝ)),
      (∀ A ∈ l, (∀ i, A i i = 1) ∧ (∀ i j, j < i → A i j = 0)) →
      ∀ i, semiListProd l i i = 1
  | [], _, i => by simp
  | A :: l, hl, i => by
    have hA := hl A List.mem_cons_self; have hl' := fun B hB ↦ hl B (List.mem_cons_of_mem A hB)
    rw [semiListProd_cons, semiMul_apply, tsum_eq_single i]
    · rw [hA.1 i, semiListProd_diag_eq_one_of_upper l hl' i, mul_one]
    · intro k hki; rcases lt_or_gt_of_ne hki with hlt | hgt
      · rw [hA.2 i k hlt, zero_mul]
      · rw [semiListProd_eq_zero_of_upper_aux l (fun B hB ↦ (hl' B hB).2) k i hgt, mul_zero]

private lemma semiListProd_diag_eq_one_of_lower :
    ∀ (l : List (ℕ → ℕ → ℝ)),
      (∀ A ∈ l, (∀ i, A i i = 1) ∧ (∀ i j, i < j → A i j = 0)) →
      ∀ i, semiListProd l i i = 1
  | [], _, i => by simp
  | A :: l, hl, i => by
    have hA := hl A List.mem_cons_self; have hl' := fun B hB ↦ hl B (List.mem_cons_of_mem A hB)
    rw [semiListProd_cons, semiMul_apply, tsum_eq_single i]
    · rw [hA.1 i, semiListProd_diag_eq_one_of_lower l hl' i, mul_one]
    · intro k hki; rcases lt_or_gt_of_ne hki with hlt | hgt
      · rw [semiListProd_eq_zero_of_lower_aux l (fun B hB ↦ (hl' B hB).2) k i hlt, mul_zero]
      · rw [hA.2 i k hgt, zero_mul]

private lemma semiMul_pos_of_term_aux {A B : ℕ → ℕ → ℝ} (hA : Kernel.IsRowFiniteMatrix A)
    (hAnn : ∀ i k, 0 ≤ A i k) (hBnn : ∀ k j, 0 ≤ B k j) {i j k : ℕ}
    (h1 : 0 < A i k) (h2 : 0 < B k j) : 0 < semiMul A B i j := by
  rw [semiMul_apply, tsum_mul_eq_sum_of_isRowFiniteMatrix hA]
  exact lt_of_lt_of_le (mul_pos h1 h2)
    (Finset.single_le_sum (fun m _ ↦ mul_nonneg (hAnn i m) (hBnn m j))
      ((Set.Finite.mem_toFinset (hA i)).mpr (ne_of_gt h1)))

private lemma semiListProd_lower_nonneg_pos_aux :
    ∀ (l : List (ℕ → ℕ → ℝ)), (∀ A ∈ l, IsPosLowerBidiag A) →
      (∀ i j, 0 ≤ semiListProd l i j) ∧
        (∀ i j, j ≤ i → i ≤ j + l.length → 0 < semiListProd l i j)
  | [], _ => ⟨fun i j ↦ by simp only [semiListProd_nil, semiOne_apply]; split_ifs <;> norm_num,
      fun i j h1 h2 ↦ by
        have hij : i = j := by simp at h2; omega
        subst hij; simp [semiListProd_nil, semiOne_apply]⟩
  | A :: l, hl => by
    have hA := hl A List.mem_cons_self
    have ih := semiListProd_lower_nonneg_pos_aux l fun B hB ↦ hl B (List.mem_cons_of_mem A hB)
    refine ⟨fun i j ↦ tsum_nonneg fun k ↦ mul_nonneg (hA.nonneg i k) (ih.1 k j), fun i j h1 h2 ↦ ?_⟩
    rw [List.length_cons] at h2
    by_cases hle : i ≤ j + l.length
    · exact semiMul_pos_of_term_aux hA.isRowFiniteMatrix hA.nonneg ih.1 (hA.1 i) (ih.2 i j h1 hle)
    · rw [show i = (j + l.length) + 1 by omega]
      exact semiMul_pos_of_term_aux hA.isRowFiniteMatrix hA.nonneg ih.1
        (hA.2.1 (j + l.length)) (ih.2 (j + l.length) j (by omega) le_rfl)

private lemma semiListProd_upper_nonneg_pos_aux :
    ∀ (l : List (ℕ → ℕ → ℝ)), (∀ A ∈ l, IsPosUpperBidiag A) →
      (∀ i j, 0 ≤ semiListProd l i j) ∧
        (∀ i j, i ≤ j → j ≤ i + l.length → 0 < semiListProd l i j)
  | [], _ => ⟨fun i j ↦ by simp only [semiListProd_nil, semiOne_apply]; split_ifs <;> norm_num,
      fun i j h1 h2 ↦ by
        have hij : i = j := by simp at h2; omega
        subst hij; simp [semiListProd_nil, semiOne_apply]⟩
  | A :: l, hl => by
    have hA := hl A List.mem_cons_self
    have ih := semiListProd_upper_nonneg_pos_aux l fun B hB ↦ hl B (List.mem_cons_of_mem A hB)
    refine ⟨fun i j ↦ tsum_nonneg fun k ↦ mul_nonneg (hA.nonneg i k) (ih.1 k j), fun i j h1 h2 ↦ ?_⟩
    rw [List.length_cons] at h2
    by_cases hle : j ≤ i + l.length
    · exact semiMul_pos_of_term_aux hA.isRowFiniteMatrix hA.nonneg ih.1 (hA.1 i) (ih.2 i j h1 hle)
    · exact semiMul_pos_of_term_aux hA.isRowFiniteMatrix hA.nonneg ih.1 (hA.2.1 i)
        (ih.2 (i + 1) j (by omega) (by omega))

private lemma det_listProd_eq_one {n : ℕ} :
    ∀ (L : List (Matrix (Fin n) (Fin n) ℝ)), (∀ M ∈ L, M.det = 1) → L.prod.det = 1
  | [], _ => Matrix.det_one
  | M :: L, hL => by
    rw [List.prod_cons, Matrix.det_mul, hL M List.mem_cons_self, one_mul]
    exact det_listProd_eq_one L fun B hB ↦ hL B (List.mem_cons_of_mem M hB)

private lemma charpoly_conj_of_det_eq_one {n : ℕ} (P M : Matrix (Fin n) (Fin n) ℝ)
    (hP : P.det = 1) : (P * M * P⁻¹).charpoly = M.charpoly := by
  have hunit : IsUnit P.det := by rw [hP]; exact isUnit_one
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul P hunit, Matrix.one_mul]

private lemma charpoly_inv_conj_of_det_eq_one {n : ℕ} (Q M : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Q.det = 1) : (Q⁻¹ * M * Q).charpoly = M.charpoly := by
  have hunit : IsUnit Q.det := by rw [hQ]; exact isUnit_one
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv Q hunit, Matrix.one_mul]

private lemma truncMat_pow_eq_zero_of_add_lt_right {p q N : ℕ} {T : ℕ → ℕ → ℝ}
    (hT : IsBanded p q T) :
    ∀ (k : ℕ) {i j : Fin (N + 1)}, i.1 + k * q < j.1 → ((truncMat N T) ^ k) i j = 0
  | 0, i, j, hij => by
    simp only [pow_zero, Matrix.one_apply]
    exact ite_eq_right_iff.mpr fun h ↦ by subst h; omega
  | k + 1, i, j, hij => by
    rw [pow_succ, Matrix.mul_apply]; refine Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases hr : i.1 + k * q < r.1
    · rw [truncMat_pow_eq_zero_of_add_lt_right hT k hr, zero_mul]
    · have hk : i.1 + (k + 1) * q = i.1 + k * q + q := by ring
      rw [truncMat_apply, hT.eq_zero_of_add_lt_right (by omega : r.1 + q < j.1), mul_zero]

private lemma truncMat_pow_eq_zero_of_add_lt_left {p q N : ℕ} {T : ℕ → ℕ → ℝ}
    (hT : IsBanded p q T) :
    ∀ (k : ℕ) {i j : Fin (N + 1)}, j.1 + k * p < i.1 → ((truncMat N T) ^ k) i j = 0
  | 0, i, j, hij => by
    simp only [pow_zero, Matrix.one_apply]
    exact ite_eq_right_iff.mpr fun h ↦ by subst h; omega
  | k + 1, i, j, hij => by
    rw [pow_succ, Matrix.mul_apply]; refine Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases hr : r.1 + k * p < i.1
    · rw [truncMat_pow_eq_zero_of_add_lt_left hT k hr, zero_mul]
    · have hk : j.1 + (k + 1) * p = j.1 + k * p + p := by ring
      rw [truncMat_apply, hT.eq_zero_of_add_lt_left (by omega : j.1 + p < r.1), mul_zero]

private lemma finset_sum_measure_apply {ι : Type*} (s : Finset ι) (μ : ι → Measure ℝ) (A : Set ℝ) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

private lemma integrable_finset_sum_measure_aux {ι : Type*} (s : Finset ι) (μ : ι → Measure ℝ)
    {f : ℝ → ℝ} (hf : ∀ i ∈ s, Integrable f (μ i)) : Integrable f (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (integrable_add_measure).mpr ⟨hf a (Finset.mem_insert_self a s),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)⟩

private lemma integral_finset_sum_measure_aux {ι : Type*} (s : Finset ι) (μ : ι → Measure ℝ)
    {f : ℝ → ℝ} (hf : ∀ i ∈ s, Integrable f (μ i)) :
    ∫ x, f x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫ x, f x ∂(μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hf' : ∀ i ∈ s, Integrable f (μ i) := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha,
      integral_add_measure (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_measure_aux s μ hf'),
      ih hf', Finset.sum_insert ha]

private lemma tendsto_finset_sum_aux {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (c : ι → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (c i))) :
    Tendsto (fun r ↦ ∑ i ∈ s, f i r) atTop (𝓝 (∑ i ∈ s, c i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### 1. Canonical PBF initial conditions and Christoffel positivity -/

/-- Partial upper-factor product `U_{b-1} ⋯ U_0` (semi-infinite) associated with `b : Fin q`. -/
noncomputable def canonUpperSemi {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (b : Fin q) : ℕ → ℕ → ℝ :=
  semiListProd ((List.ofFn F.U).take b.1).reverse

/-- Partial lower-factor product `L_0 ⋯ L_{a-1}` (semi-infinite) associated with `a : Fin p`. -/
noncomputable def canonLowerSemi {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (a : Fin p) : ℕ → ℕ → ℝ :=
  semiListProd ((List.ofFn F.L).take a.1)

private lemma canonUpperSemi_mem {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (b : Fin q) :
    ∀ A ∈ ((List.ofFn F.U).take b.1).reverse, IsNormPosUpperBidiag A := fun A hA ↦ by
  rw [List.mem_reverse] at hA
  rcases List.mem_ofFn.mp (List.mem_of_mem_take hA) with ⟨s, rfl⟩; exact F.hU s

private lemma canonLowerSemi_mem {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (a : Fin p) :
    ∀ A ∈ (List.ofFn F.L).take a.1, IsNormPosLowerBidiag A := fun A hA ↦ by
  rcases List.mem_ofFn.mp (List.mem_of_mem_take hA) with ⟨r, rfl⟩; exact F.hL r

private lemma canonUpperSemi_length {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (b : Fin q) :
    (((List.ofFn F.U).take b.1).reverse).length = b.1 := by
  rw [List.length_reverse, List.length_take, List.length_ofFn, min_eq_left (le_of_lt b.2)]

private lemma canonLowerSemi_length {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (a : Fin p) :
    ((List.ofFn F.L).take a.1).length = a.1 := by
  rw [List.length_take, List.length_ofFn, min_eq_left (le_of_lt a.2)]

private lemma canonUpperSemi_nonneg {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (b : Fin q) (i j : ℕ) :
    0 ≤ canonUpperSemi F b i j :=
  (semiListProd_upper_nonneg_pos_aux _ fun A hA ↦
    (canonUpperSemi_mem F b A hA).isPosUpperBidiag).1 i j

private lemma canonLowerSemi_nonneg {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (a : Fin p) (i j : ℕ) :
    0 ≤ canonLowerSemi F a i j :=
  (semiListProd_lower_nonneg_pos_aux _ fun A hA ↦
    (canonLowerSemi_mem F a A hA).isPosLowerBidiag).1 i j

private lemma canonUpperSemi_pos_pivot {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (b : Fin q) : 0 < canonUpperSemi F b 0 b.1 := by
  have h := (semiListProd_upper_nonneg_pos_aux _ fun A hA ↦
    (canonUpperSemi_mem F b A hA).isPosUpperBidiag).2 0 b.1 (Nat.zero_le _)
  rw [canonUpperSemi_length] at h; exact h (by omega)

private lemma canonLowerSemi_pos_pivot {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (a : Fin p) : 0 < canonLowerSemi F a a.1 0 := by
  have h := (semiListProd_lower_nonneg_pos_aux _ fun A hA ↦
    (canonLowerSemi_mem F a A hA).isPosLowerBidiag).2 a.1 0 (Nat.zero_le _)
  rw [canonLowerSemi_length] at h; exact h (by omega)

private lemma canonUpperSemi_diag {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (b : Fin q) (i : ℕ) :
    canonUpperSemi F b i i = 1 :=
  semiListProd_diag_eq_one_of_upper _ (fun A hA ↦
    ⟨(canonUpperSemi_mem F b A hA).1,
      fun _ _ hrc ↦ (canonUpperSemi_mem F b A hA).isPosUpperBidiag.eq_zero_of_lt hrc⟩) i

private lemma canonLowerSemi_diag {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (a : Fin p) (i : ℕ) :
    canonLowerSemi F a i i = 1 :=
  semiListProd_diag_eq_one_of_lower _ (fun A hA ↦
    ⟨(canonLowerSemi_mem F a A hA).1,
      fun _ _ hrc ↦ (canonLowerSemi_mem F a A hA).isPosLowerBidiag.eq_zero_of_lt hrc⟩) i

private lemma canonUpperSemi_eq_zero_of_lt_row {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (b : Fin q) {i j : ℕ} (h : j < i) :
    canonUpperSemi F b i j = 0 :=
  semiListProd_eq_zero_of_upper_aux _ (fun A hA _ _ hrc ↦
    (canonUpperSemi_mem F b A hA).isPosUpperBidiag.eq_zero_of_lt hrc) i j h

private lemma canonLowerSemi_eq_zero_of_lt_col {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (a : Fin p) {i j : ℕ} (h : i < j) :
    canonLowerSemi F a i j = 0 :=
  semiListProd_eq_zero_of_lower_aux _ (fun A hA _ _ hrc ↦
    (canonLowerSemi_mem F a A hA).isPosLowerBidiag.eq_zero_of_lt hrc) i j h

private lemma canonUpperSemi_eq_zero_of_lt_col {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (b : Fin q) {i j : ℕ} (h : i + b.1 < j) :
    canonUpperSemi F b i j = 0 := by
  have hB := semiListProd_isBanded (p := 0) (q := 1) (((List.ofFn F.U).take b.1).reverse)
    fun A hA ↦ (canonUpperSemi_mem F b A hA).isPosUpperBidiag.isBanded
  rw [canonUpperSemi_length, mul_one] at hB; exact hB.eq_zero_of_add_lt_right h

private lemma canonLowerSemi_eq_zero_of_lt_row {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (a : Fin p) {i j : ℕ} (h : j + a.1 < i) :
    canonLowerSemi F a i j = 0 := by
  have hB := semiListProd_isBanded (p := 1) (q := 0) ((List.ofFn F.L).take a.1)
    fun A hA ↦ (canonLowerSemi_mem F a A hA).isPosLowerBidiag.isBanded
  rw [canonLowerSemi_length, mul_one] at hB; exact hB.eq_zero_of_add_lt_left h

/-- Canonical lower unitriangular matrix `Υ = ξ⁻¹` extracted from the normalized upper bidiagonal
factors of `F`. -/
noncomputable def canonUpsilon {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) : Matrix (Fin q) (Fin q) ℝ :=
  fun b j ↦ (canonUpperSemi F b 0 b.1)⁻¹ * canonUpperSemi F b 0 j.1

theorem canonUpsilon_def {p q : ℕ} {T : ℕ → ℕ → ℝ} (F : NormPosBidiagFactorization p q T) :
    canonUpsilon F = fun b j ↦ (canonUpperSemi F b 0 b.1)⁻¹ * canonUpperSemi F b 0 j.1 := by rfl

@[simp] theorem canonUpsilon_apply {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (b j : Fin q) :
    canonUpsilon F b j = (canonUpperSemi F b 0 b.1)⁻¹ * canonUpperSemi F b 0 j.1 := by rfl

theorem canonUpsilon_nonneg {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (b j : Fin q) : 0 ≤ canonUpsilon F b j :=
  mul_nonneg (inv_nonneg.mpr (canonUpperSemi_pos_pivot F b).le) (canonUpperSemi_nonneg F b 0 j.1)

theorem isLowerUnitriangular_canonUpsilon {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) : IsLowerUnitriangular (canonUpsilon F) :=
  isLowerUnitriangular_iff.mpr
    ⟨fun b ↦ by rw [canonUpsilon_apply, inv_mul_cancel₀ (ne_of_gt (canonUpperSemi_pos_pivot F b))],
      fun b j hbj ↦ by
        rw [canonUpsilon_apply,
          canonUpperSemi_eq_zero_of_lt_col F b (j := j.1) (by rw [zero_add]; exact hbj),
          mul_zero]⟩

/-- Canonical right initial condition matrix `ξ = Υ⁻¹` for a normalized PBF. -/
noncomputable def canonXi {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) : Matrix (Fin q) (Fin q) ℝ :=
  (canonUpsilon F)⁻¹

theorem canonXi_def {p q : ℕ} {T : ℕ → ℕ → ℝ} (F : NormPosBidiagFactorization p q T) :
    canonXi F = (canonUpsilon F)⁻¹ := by rfl

theorem isLowerUnitriangular_canonXi {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) : IsLowerUnitriangular (canonXi F) :=
  (isLowerUnitriangular_canonUpsilon F).inv

theorem canonXi_inv {p q : ℕ} {T : ℕ → ℕ → ℝ} (F : NormPosBidiagFactorization p q T) :
    (canonXi F)⁻¹ = canonUpsilon F := by
  calc (canonXi F)⁻¹ = (canonXi F)⁻¹ * (canonXi F * canonUpsilon F) := by
        rw [canonXi_def, (isLowerUnitriangular_canonUpsilon F).nonsing_inv_mul, Matrix.mul_one]
    _ = canonUpsilon F := by
        rw [← Matrix.mul_assoc, (isLowerUnitriangular_canonXi F).nonsing_inv_mul, Matrix.one_mul]

/-- Canonical lower unitriangular matrix `Λᵀ = ν⁻¹` extracted from the normalized lower bidiagonal
factors of `F`. -/
noncomputable def canonLambdaT {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) : Matrix (Fin p) (Fin p) ℝ :=
  fun a i ↦ (canonLowerSemi F a a.1 0)⁻¹ * canonLowerSemi F a i.1 0

theorem canonLambdaT_def {p q : ℕ} {T : ℕ → ℕ → ℝ} (F : NormPosBidiagFactorization p q T) :
    canonLambdaT F = fun a i ↦ (canonLowerSemi F a a.1 0)⁻¹ * canonLowerSemi F a i.1 0 := by rfl

@[simp] theorem canonLambdaT_apply {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (a i : Fin p) :
    canonLambdaT F a i = (canonLowerSemi F a a.1 0)⁻¹ * canonLowerSemi F a i.1 0 := by rfl

theorem canonLambdaT_nonneg {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (a i : Fin p) : 0 ≤ canonLambdaT F a i :=
  mul_nonneg (inv_nonneg.mpr (canonLowerSemi_pos_pivot F a).le) (canonLowerSemi_nonneg F a i.1 0)

theorem isLowerUnitriangular_canonLambdaT {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) : IsLowerUnitriangular (canonLambdaT F) :=
  isLowerUnitriangular_iff.mpr
    ⟨fun a ↦ by rw [canonLambdaT_apply, inv_mul_cancel₀ (ne_of_gt (canonLowerSemi_pos_pivot F a))],
      fun a i hai ↦ by
        rw [canonLambdaT_apply,
          canonLowerSemi_eq_zero_of_lt_row F a (i := i.1) (by rw [zero_add]; exact hai),
          mul_zero]⟩

/-- Canonical left initial condition matrix `ν = (Λᵀ)⁻¹` for a normalized PBF. -/
noncomputable def canonNu {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) : Matrix (Fin p) (Fin p) ℝ :=
  (canonLambdaT F)⁻¹

theorem canonNu_def {p q : ℕ} {T : ℕ → ℕ → ℝ} (F : NormPosBidiagFactorization p q T) :
    canonNu F = (canonLambdaT F)⁻¹ := by rfl

theorem isLowerUnitriangular_canonNu {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) : IsLowerUnitriangular (canonNu F) :=
  (isLowerUnitriangular_canonLambdaT F).inv

theorem canonNu_inv {p q : ℕ} {T : ℕ → ℕ → ℝ} (F : NormPosBidiagFactorization p q T) :
    (canonNu F)⁻¹ = canonLambdaT F := by
  calc (canonNu F)⁻¹ = (canonNu F)⁻¹ * (canonNu F * canonLambdaT F) := by
        rw [canonNu_def, (isLowerUnitriangular_canonLambdaT F).nonsing_inv_mul, Matrix.mul_one]
    _ = canonLambdaT F := by
        rw [← Matrix.mul_assoc, (isLowerUnitriangular_canonNu F).nonsing_inv_mul, Matrix.one_mul]

/-- Strict positivity of every right Christoffel number `ρ^{[N]}_{k,b}` under the canonical PBF
initial condition `canonXi F`. -/
theorem christoffelRho_canonXi_pos {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q)
    (N : ℕ) (k : Fin (N + 1)) (b : Fin q) :
    0 < christoffelRho q T (canonXi F) N (truncEig F hp hq N k) b := by
  set lam := truncEig F hp hq N
  set u := detRightEigvec q T (canonXi F) N (lam k)
  set D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := Matrix.diagonal (fun i : Fin (N + 1) ↦ F.Δ i.1)
  set P := truncMat N (canonUpperSemi F b)
  set lL := (List.ofFn F.L).map (truncMat N)
  set lU_take := (((List.ofFn F.U).take b.1).reverse).map (truncMat N)
  set lU_drop := (((List.ofFn F.U).drop b.1).reverse).map (truncMat N)
  have hP_eq : P = lU_take.prod := truncMat_semiListProd_of_upper_aux N _ fun A hA i j hij ↦
    (canonUpperSemi_mem F b A hA).isPosUpperBidiag.eq_zero_of_lt hij
  have hP_det : P.det = 1 := by
    rw [hP_eq]; refine det_listProd_eq_one _ fun M hM ↦ ?_
    rcases List.mem_map.mp hM with ⟨A, hA, rfl⟩
    rw [truncMat_upper_eq_finUnitUpperBidiagMat (canonUpperSemi_mem F b A hA) N]
    exact Matrix.det_finUnitUpperBidiagMat _
  have hP_unit : IsUnit P.det := by rw [hP_det]; exact isUnit_one
  have hT_split : truncMat N T = lL.prod * D * lU_drop.prod * P := by
    rw [(F.truncMat N).factor_eq]
    have hL_f : (F.truncMat N).L = fun r ↦ truncMat N (F.L r) := funext (F.truncMat_L N)
    have hΔ_f : (F.truncMat N).Δ = fun i : Fin (N + 1) ↦ F.Δ i.1 := funext (F.truncMat_Δ N)
    have hU_f : (F.truncMat N).U = fun s ↦ truncMat N (F.U s) := funext (F.truncMat_U N)
    rw [hL_f, hΔ_f, hU_f]
    have hL_eq : (List.ofFn fun r : Fin p ↦ truncMat N (F.L r)) = lL :=
      show (List.ofFn fun r : Fin p ↦ truncMat N (F.L r)) = (List.ofFn F.L).map (truncMat N) by
        rw [List.map_ofFn]; rfl
    have hU_eq : (List.ofFn fun s : Fin q ↦ truncMat N (F.U s)).reverse = lU_drop ++ lU_take := by
      have hsp : (List.ofFn F.U).reverse =
          ((List.ofFn F.U).drop b.1).reverse ++ ((List.ofFn F.U).take b.1).reverse := by
        rw [← List.reverse_append, List.take_append_drop]
      calc (List.ofFn fun s : Fin q ↦ truncMat N (F.U s)).reverse
          = ((List.ofFn F.U).reverse).map (truncMat N) := by
            rw [List.map_reverse, List.map_ofFn]; rfl
        _ = lU_drop ++ lU_take := by rw [hsp, List.map_append]
    rw [hL_eq, hU_eq, List.prod_append, hP_eq]; simp only [Matrix.mul_assoc]; rfl
  set A_b := P * truncMat N T * P⁻¹
  have hA_b_prod : A_b = (lU_take ++ lL ++ [D] ++ lU_drop).prod := by
    rw [show A_b = P * truncMat N T * P⁻¹ from rfl, hT_split]
    calc P * (lL.prod * D * lU_drop.prod * P) * P⁻¹
        = P * lL.prod * D * lU_drop.prod * (P * P⁻¹) := by simp only [Matrix.mul_assoc]
      _ = lU_take.prod * lL.prod * D * lU_drop.prod := by
            rw [Matrix.mul_nonsing_inv P hP_unit, Matrix.mul_one, hP_eq]
      _ = (lU_take ++ lL ++ [D] ++ lU_drop).prod := by simp [List.prod_append, Matrix.mul_assoc]
  have hA_b_osc : A_b.IsOscillatory := by
    rw [hA_b_prod]; refine Matrix.isOscillatory_listProd_unitBidiag _ ?_ ?_ ?_
    · intro M hM; simp only [List.mem_append, List.mem_singleton] at hM
      rcases hM with ((h1 | h2) | rfl) | h3
      · rcases List.mem_map.mp h1 with ⟨U, hU, rfl⟩
        have hU' := canonUpperSemi_mem F b U hU
        exact Or.inr (Or.inl ⟨fun i ↦ U i.1 (i.1 + 1), fun i _ ↦ (hU'.2.1 i.1).le,
          truncMat_upper_eq_finUnitUpperBidiagMat hU' N⟩)
      · rcases List.mem_map.mp h2 with ⟨L, hL, rfl⟩
        rcases List.mem_ofFn.mp hL with ⟨r, rfl⟩
        exact Or.inl ⟨fun j ↦ F.L r (j.1 + 1) j.1, fun j _ ↦ ((F.hL r).2.1 j.1).le,
          truncMat_lower_eq_finUnitLowerBidiagMat (F.hL r) N⟩
      · exact Or.inr (Or.inr ⟨fun i ↦ F.Δ i.1, fun i ↦ F.hΔ i.1, rfl⟩)
      · rcases List.mem_map.mp h3 with ⟨U, hU, rfl⟩
        rw [List.mem_reverse] at hU
        rcases List.mem_ofFn.mp (List.mem_of_mem_drop hU) with ⟨s, rfl⟩
        exact Or.inr (Or.inl ⟨fun i ↦ F.U s i.1 (i.1 + 1), fun i _ ↦ ((F.hU s).2.1 i.1).le,
          truncMat_upper_eq_finUnitUpperBidiagMat (F.hU s) N⟩)
    · refine ⟨fun j ↦ F.L ⟨0, hp⟩ (j.1 + 1) j.1, fun j _ ↦ (F.hL ⟨0, hp⟩).2.1 j.1, ?_⟩
      rw [← truncMat_lower_eq_finUnitLowerBidiagMat (F.hL ⟨0, hp⟩) N]; simp only [List.mem_append]
      exact Or.inl (Or.inl (Or.inr (List.mem_map.mpr
        ⟨F.L ⟨0, hp⟩, List.mem_ofFn.mpr ⟨⟨0, hp⟩, rfl⟩, rfl⟩)))
    · refine ⟨fun i ↦ F.U b i.1 (i.1 + 1), fun i _ ↦ (F.hU b).2.1 i.1, ?_⟩
      rw [← truncMat_upper_eq_finUnitUpperBidiagMat (F.hU b) N]; simp only [List.mem_append]
      have hlen : 0 < ((List.ofFn F.U).drop b.1).length := by
        rw [List.length_drop, List.length_ofFn]; omega
      have hb_drop : F.U b ∈ (List.ofFn F.U).drop b.1 := by
        have hget : ((List.ofFn F.U).drop b.1)[0]'hlen = F.U b := by simp
        exact hget ▸ List.getElem_mem hlen
      exact Or.inr (List.mem_map.mpr ⟨F.U b, List.mem_reverse.mpr hb_drop, rfl⟩)
  have hA_b_cp : A_b.charpoly = ∏ j : Fin (N + 1), (Polynomial.X - Polynomial.C (lam j)) := by
    rw [charpoly_conj_of_det_eq_one P (truncMat N T) hP_det]
    exact truncMat_charpoly_eq_prod_truncEig F hp hq N
  set v : Fin (N + 1) → ℝ := P *ᵥ u
  have hA_b_v : A_b *ᵥ v = lam k • v := by
    have hTu := truncMat_mulVec_detRightEigvec hq F.isBanded
      (fun m ↦ ne_of_gt (F.extreme_superdiag_pos m)) (isLowerUnitriangular_canonXi F) N
      (charPolyN_eval_truncEig F hp hq N k)
    calc A_b *ᵥ v = (P * truncMat N T * (P⁻¹ * P)) *ᵥ u := by
          simp only [A_b, v, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = P *ᵥ (truncMat N T *ᵥ u) := by
          rw [Matrix.nonsing_inv_mul P hP_unit, Matrix.mul_one, Matrix.mulVec_mulVec]
      _ = lam k • v := by rw [hTu, Matrix.mulVec_smul]
  have hv_last : v (Fin.last N) = (charPolyN T N).eval (lam k) := by
    have hrow : v (Fin.last N) = u (Fin.last N) := by
      rw [show v (Fin.last N) = ∑ j : Fin (N + 1), P (Fin.last N) j * u j from rfl,
        Finset.sum_eq_single (Fin.last N)]
      · rw [show P (Fin.last N) (Fin.last N) = canonUpperSemi F b N N from rfl,
          canonUpperSemi_diag, one_mul]
      · intro j _ hj
        have hlt : j.1 < N := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.2) (fun h ↦ hj (Fin.ext h))
        rw [show P (Fin.last N) j = canonUpperSemi F b N j.1 from rfl,
          canonUpperSemi_eq_zero_of_lt_row F b hlt, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hrow, show u (Fin.last N) = detRightEigvec q T (canonXi F) N (lam k) (Fin.last N) from rfl,
      detRightEigvec_apply, Fin.val_last]
    simpa using congrArg (Polynomial.eval (lam k))
      (betaConst_mul_detPolyR_self hq F.isBanded (fun m ↦ ne_of_gt (F.extreme_superdiag_pos m))
        (isLowerUnitriangular_canonXi F) N)
  have hv_ne : v ≠ 0 := fun h0 ↦
    charPolyN_eval_truncEig_ne_zero F hp hq N k (by rw [← hv_last, h0]; rfl)
  have hsign := hA_b_osc.eigenvector_boundary_sign (Nat.succ_pos N) (truncEig_strictAnti F hp hq N)
    hA_b_cp hv_ne hA_b_v
  have hv0 : v ⟨0, Nat.succ_pos N⟩ =
      canonUpperSemi F b 0 b.1 * christoffelRho q T (canonXi F) N (lam k) b := by
    rw [christoffelRho_apply, canonXi_inv, Matrix.mulVec, dotProduct, Finset.mul_sum]
    have hsum : (∑ j : Fin q, canonUpperSemi F b 0 b.1 * (canonUpsilon F b j *
          if hj : j.1 ≤ N then u ⟨j.1, Nat.lt_succ_of_le hj⟩ else 0)) =
        ∑ j : Fin q,
          if hj : j.1 ≤ N then canonUpperSemi F b 0 j.1 * u ⟨j.1, Nat.lt_succ_of_le hj⟩ else 0 :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [canonUpsilon_apply, ← mul_assoc, ← mul_assoc,
          mul_inv_cancel₀ (ne_of_gt (canonUpperSemi_pos_pivot F b)), one_mul]
        split_ifs <;> ring
    rw [hsum]
    let g : ℕ → ℝ := fun j ↦
      if hj : j ≤ N then canonUpperSemi F b 0 j * u ⟨j, Nat.lt_succ_of_le hj⟩ else 0
    have hlhs : v ⟨0, Nat.succ_pos N⟩ = ∑ j ∈ Finset.range (N + 1), g j := by
      rw [show v ⟨0, Nat.succ_pos N⟩ = ∑ j : Fin (N + 1), P ⟨0, Nat.succ_pos N⟩ j * u j from rfl,
        ← Fin.sum_univ_eq_sum_range g (N + 1)]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [g, Nat.lt_succ_iff.mp j.2, P]
    rw [hlhs, Fin.sum_univ_eq_sum_range g q]
    have hmin1 : ∑ j ∈ Finset.range (N + 1), g j = ∑ j ∈ Finset.range (min (N + 1) q), g j := by
      symm; refine Finset.sum_subset (Finset.range_mono (min_le_left _ _)) fun j hj hnot ↦ ?_
      rw [Finset.mem_range] at hj hnot; simp only [g]
      split_ifs with hle
      · rw [canonUpperSemi_eq_zero_of_lt_col F b (by have := b.2; omega), zero_mul]
      · rfl
    have hmin2 : ∑ j ∈ Finset.range q, g j = ∑ j ∈ Finset.range (min (N + 1) q), g j := by
      symm; refine Finset.sum_subset (Finset.range_mono (min_le_right _ _)) fun j hj hnot ↦ ?_
      rw [Finset.mem_range] at hj hnot; simp [g, show ¬ (j ≤ N) by omega]
    rw [hmin1, hmin2]
  have hbdry : 0 < (-1 : ℝ) ^ k.1 * (v ⟨0, Nat.succ_pos N⟩ * v (Fin.last N)) := hsign.2.2.2.2
  rw [hv0, hv_last] at hbdry
  have hrearr : (-1 : ℝ) ^ k.1 * (canonUpperSemi F b 0 b.1 *
      christoffelRho q T (canonXi F) N (lam k) b * (charPolyN T N).eval (lam k)) =
      christoffelRho q T (canonXi F) N (lam k) b *
        (canonUpperSemi F b 0 b.1 * ((-1 : ℝ) ^ k.1 * (charPolyN T N).eval (lam k))) := by ring
  rw [hrearr] at hbdry
  exact pos_of_mul_pos_left hbdry
    (mul_pos (canonUpperSemi_pos_pivot F b) (charPolyN_sign_truncEig F hp hq N k)).le

/-- Strict positivity of every left Christoffel number `μ^{[N]}_{k,a}` under the canonical PBF
initial condition `canonNu F`. -/
theorem christoffelMu_canonNu_pos {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q)
    (N : ℕ) (k : Fin (N + 1)) (a : Fin p) :
    0 < christoffelMu p T (canonNu F) N (truncEig F hp hq N k) a := by
  set lam := truncEig F hp hq N
  set w := detLeftEigvec p T (canonNu F) N (lam k)
  set D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := Matrix.diagonal (fun i : Fin (N + 1) ↦ F.Δ i.1)
  set Q := truncMat N (canonLowerSemi F a)
  set lL_take := ((List.ofFn F.L).take a.1).map (truncMat N)
  set lL_drop := ((List.ofFn F.L).drop a.1).map (truncMat N)
  set lU := (List.ofFn F.U).reverse.map (truncMat N)
  have hQ_eq : Q = lL_take.prod := truncMat_semiListProd_of_lower_aux N _ fun A hA i j hij ↦
    (canonLowerSemi_mem F a A hA).isPosLowerBidiag.eq_zero_of_lt hij
  have hQ_det : Q.det = 1 := by
    rw [hQ_eq]; refine det_listProd_eq_one _ fun M hM ↦ ?_
    rcases List.mem_map.mp hM with ⟨A, hA, rfl⟩
    rw [truncMat_lower_eq_finUnitLowerBidiagMat (canonLowerSemi_mem F a A hA) N]
    exact Matrix.det_finUnitLowerBidiagMat _
  have hQ_unit : IsUnit Q.det := by rw [hQ_det]; exact isUnit_one
  have hT_split : truncMat N T = Q * lL_drop.prod * D * lU.prod := by
    rw [(F.truncMat N).factor_eq]
    have hL_f : (F.truncMat N).L = fun r ↦ truncMat N (F.L r) := funext (F.truncMat_L N)
    have hΔ_f : (F.truncMat N).Δ = fun i : Fin (N + 1) ↦ F.Δ i.1 := funext (F.truncMat_Δ N)
    have hU_f : (F.truncMat N).U = fun s ↦ truncMat N (F.U s) := funext (F.truncMat_U N)
    rw [hL_f, hΔ_f, hU_f]
    have hL_eq : (List.ofFn fun r : Fin p ↦ truncMat N (F.L r)) = lL_take ++ lL_drop := by
      have hsp : List.ofFn F.L = (List.ofFn F.L).take a.1 ++ (List.ofFn F.L).drop a.1 :=
        (List.take_append_drop a.1 _).symm
      calc (List.ofFn fun r : Fin p ↦ truncMat N (F.L r))
          = (List.ofFn F.L).map (truncMat N) := by rw [List.map_ofFn]; rfl
        _ = lL_take ++ lL_drop := by rw [hsp, List.map_append]
    have hU_eq : (List.ofFn fun s : Fin q ↦ truncMat N (F.U s)).reverse = lU :=
      show (List.ofFn fun s : Fin q ↦ truncMat N (F.U s)).reverse =
          ((List.ofFn F.U).reverse).map (truncMat N) by
        rw [List.map_reverse, List.map_ofFn]; rfl
    rw [hL_eq, hU_eq, List.prod_append, hQ_eq]
  set B_a := Q⁻¹ * truncMat N T * Q
  have hB_a_prod : B_a = (lL_drop ++ [D] ++ lU ++ lL_take).prod := by
    rw [show B_a = Q⁻¹ * truncMat N T * Q from rfl, hT_split]
    calc Q⁻¹ * (Q * lL_drop.prod * D * lU.prod) * Q
        = (Q⁻¹ * Q) * lL_drop.prod * D * lU.prod * Q := by simp only [Matrix.mul_assoc]
      _ = lL_drop.prod * D * lU.prod * lL_take.prod := by
            rw [Matrix.nonsing_inv_mul Q hQ_unit, Matrix.one_mul, hQ_eq]
      _ = (lL_drop ++ [D] ++ lU ++ lL_take).prod := by simp [List.prod_append, Matrix.mul_assoc]
  have hB_a_osc : B_a.IsOscillatory := by
    rw [hB_a_prod]; refine Matrix.isOscillatory_listProd_unitBidiag _ ?_ ?_ ?_
    · intro M hM; simp only [List.mem_append, List.mem_singleton] at hM
      rcases hM with ((h1 | rfl) | h2) | h3
      · rcases List.mem_map.mp h1 with ⟨L, hL, rfl⟩
        rcases List.mem_ofFn.mp (List.mem_of_mem_drop hL) with ⟨r, rfl⟩
        exact Or.inl ⟨fun j ↦ F.L r (j.1 + 1) j.1, fun j _ ↦ ((F.hL r).2.1 j.1).le,
          truncMat_lower_eq_finUnitLowerBidiagMat (F.hL r) N⟩
      · exact Or.inr (Or.inr ⟨fun i ↦ F.Δ i.1, fun i ↦ F.hΔ i.1, rfl⟩)
      · rcases List.mem_map.mp h2 with ⟨U, hU, rfl⟩
        rw [List.mem_reverse] at hU; rcases List.mem_ofFn.mp hU with ⟨s, rfl⟩
        exact Or.inr (Or.inl ⟨fun i ↦ F.U s i.1 (i.1 + 1), fun i _ ↦ ((F.hU s).2.1 i.1).le,
          truncMat_upper_eq_finUnitUpperBidiagMat (F.hU s) N⟩)
      · rcases List.mem_map.mp h3 with ⟨L, hL, rfl⟩
        have hL' := canonLowerSemi_mem F a L hL
        exact Or.inl ⟨fun j ↦ L (j.1 + 1) j.1, fun j _ ↦ (hL'.2.1 j.1).le,
          truncMat_lower_eq_finUnitLowerBidiagMat hL' N⟩
    · refine ⟨fun j ↦ F.L a (j.1 + 1) j.1, fun j _ ↦ (F.hL a).2.1 j.1, ?_⟩
      rw [← truncMat_lower_eq_finUnitLowerBidiagMat (F.hL a) N]; simp only [List.mem_append]
      have hlen : 0 < ((List.ofFn F.L).drop a.1).length := by
        rw [List.length_drop, List.length_ofFn]; omega
      have ha_drop : F.L a ∈ (List.ofFn F.L).drop a.1 := by
        have hget : ((List.ofFn F.L).drop a.1)[0]'hlen = F.L a := by simp
        exact hget ▸ List.getElem_mem hlen
      exact Or.inl (Or.inl (Or.inl (List.mem_map.mpr ⟨F.L a, ha_drop, rfl⟩)))
    · refine ⟨fun i ↦ F.U ⟨0, hq⟩ i.1 (i.1 + 1), fun i _ ↦ (F.hU ⟨0, hq⟩).2.1 i.1, ?_⟩
      rw [← truncMat_upper_eq_finUnitUpperBidiagMat (F.hU ⟨0, hq⟩) N]; simp only [List.mem_append]
      exact Or.inl (Or.inr (List.mem_map.mpr
        ⟨F.U ⟨0, hq⟩, List.mem_reverse.mpr (List.mem_ofFn.mpr ⟨⟨0, hq⟩, rfl⟩), rfl⟩))
  have hB_a_cp : B_a.charpoly = ∏ j : Fin (N + 1), (Polynomial.X - Polynomial.C (lam j)) := by
    rw [charpoly_inv_conj_of_det_eq_one Q (truncMat N T) hQ_det]
    exact truncMat_charpoly_eq_prod_truncEig F hp hq N
  set z : Fin (N + 1) → ℝ := w ᵥ* Q
  have hz_B_a : z ᵥ* B_a = lam k • z := by
    have hwT := detLeftEigvec_vecMul_truncMat hp F.isBanded
      (fun m ↦ ne_of_gt (F.extreme_subdiag_pos m)) (isLowerUnitriangular_canonNu F) N
      (charPolyN_eval_truncEig F hp hq N k)
    calc z ᵥ* B_a = w ᵥ* ((Q * Q⁻¹) * truncMat N T * Q) := by
          simp only [B_a, z, Matrix.vecMul_vecMul, Matrix.mul_assoc]
      _ = (w ᵥ* truncMat N T) ᵥ* Q := by
          rw [Matrix.mul_nonsing_inv Q hQ_unit, Matrix.one_mul, Matrix.vecMul_vecMul]
      _ = lam k • z := by rw [hwT, Matrix.smul_vecMul]
  have hz_last : z (Fin.last N) = ((charPolyN T (N + 1)).derivative.eval (lam k))⁻¹ := by
    have hcol : z (Fin.last N) = w (Fin.last N) := by
      rw [show z (Fin.last N) = ∑ i : Fin (N + 1), w i * Q i (Fin.last N) from rfl,
        Finset.sum_eq_single (Fin.last N)]
      · rw [show Q (Fin.last N) (Fin.last N) = canonLowerSemi F a N N from rfl,
          canonLowerSemi_diag, mul_one]
      · intro i _ hi
        have hlt : i.1 < N := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.2) (fun h ↦ hi (Fin.ext h))
        rw [show Q i (Fin.last N) = canonLowerSemi F a i.1 N from rfl,
          canonLowerSemi_eq_zero_of_lt_col F a hlt, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hcol, show w (Fin.last N) = detLeftEigvec p T (canonNu F) N (lam k) (Fin.last N) from rfl,
      detLeftEigvec_apply, Fin.val_last]
    have hself := congrArg (Polynomial.eval (lam k))
      (alphaConst_mul_detPolyQ_self hp F.isBanded (fun m ↦ ne_of_gt (F.extreme_subdiag_pos m))
        (isLowerUnitriangular_canonNu F) N)
    simp only [Polynomial.eval_mul, Polynomial.eval_C] at hself
    rw [show (alphaConst T p N / ((charPolyN T N).eval (lam k) *
          (charPolyN T (N + 1)).derivative.eval (lam k))) *
          (detPolyQ p T (canonNu F) N N).eval (lam k) =
        (alphaConst T p N * (detPolyQ p T (canonNu F) N N).eval (lam k)) /
          ((charPolyN T N).eval (lam k) *
            (charPolyN T (N + 1)).derivative.eval (lam k)) by ring,
      hself, div_mul_eq_div_div, div_self (charPolyN_eval_truncEig_ne_zero F hp hq N k), one_div]
  have hderiv_sign := charPolyN_derivative_sign_truncEig F hp hq N k
  have hderiv_ne : (charPolyN T (N + 1)).derivative.eval (lam k) ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hderiv_sign; exact lt_irrefl 0 hderiv_sign
  have hz_ne : z ≠ 0 := fun h0 ↦ inv_ne_zero hderiv_ne (by rw [← hz_last, h0]; rfl)
  have hsign := hB_a_osc.left_eigenvector_boundary_sign (Nat.succ_pos N)
    (truncEig_strictAnti F hp hq N) hB_a_cp hz_ne hz_B_a
  have hz0 : z ⟨0, Nat.succ_pos N⟩ =
      canonLowerSemi F a a.1 0 * christoffelMu p T (canonNu F) N (lam k) a := by
    rw [christoffelMu_apply, canonNu_inv, Matrix.mulVec, dotProduct, Finset.mul_sum]
    have hsum : (∑ i : Fin p, canonLowerSemi F a a.1 0 * (canonLambdaT F a i *
          if hi : i.1 ≤ N then w ⟨i.1, Nat.lt_succ_of_le hi⟩ else 0)) =
        ∑ i : Fin p,
          if hi : i.1 ≤ N then canonLowerSemi F a i.1 0 * w ⟨i.1, Nat.lt_succ_of_le hi⟩ else 0 :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [canonLambdaT_apply, ← mul_assoc, ← mul_assoc,
          mul_inv_cancel₀ (ne_of_gt (canonLowerSemi_pos_pivot F a)), one_mul]
        split_ifs <;> ring
    rw [hsum]
    let g : ℕ → ℝ := fun i ↦
      if hi : i ≤ N then canonLowerSemi F a i 0 * w ⟨i, Nat.lt_succ_of_le hi⟩ else 0
    have hlhs : z ⟨0, Nat.succ_pos N⟩ = ∑ i ∈ Finset.range (N + 1), g i := by
      rw [show z ⟨0, Nat.succ_pos N⟩ = ∑ i : Fin (N + 1), w i * Q i ⟨0, Nat.succ_pos N⟩ from rfl,
        ← Fin.sum_univ_eq_sum_range g (N + 1)]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp [g, Nat.lt_succ_iff.mp i.2, Q, mul_comm]
    rw [hlhs, Fin.sum_univ_eq_sum_range g p]
    have hmin1 : ∑ i ∈ Finset.range (N + 1), g i = ∑ i ∈ Finset.range (min (N + 1) p), g i := by
      symm; refine Finset.sum_subset (Finset.range_mono (min_le_left _ _)) fun i hi hnot ↦ ?_
      rw [Finset.mem_range] at hi hnot; simp only [g]
      split_ifs with hle
      · rw [canonLowerSemi_eq_zero_of_lt_row F a (by have := a.2; omega), zero_mul]
      · rfl
    have hmin2 : ∑ i ∈ Finset.range p, g i = ∑ i ∈ Finset.range (min (N + 1) p), g i := by
      symm; refine Finset.sum_subset (Finset.range_mono (min_le_right _ _)) fun i hi hnot ↦ ?_
      rw [Finset.mem_range] at hi hnot; simp [g, show ¬ (i ≤ N) by omega]
    rw [hmin1, hmin2]
  have hinv_sign : 0 < (-1 : ℝ) ^ k.1 * ((charPolyN T (N + 1)).derivative.eval (lam k))⁻¹ := by
    have hmul := mul_pos hderiv_sign (sq_pos_of_ne_zero (inv_ne_zero hderiv_ne))
    have heq : ((-1 : ℝ) ^ k.1 * (charPolyN T (N + 1)).derivative.eval (lam k)) *
        (((charPolyN T (N + 1)).derivative.eval (lam k))⁻¹) ^ 2 =
        (-1 : ℝ) ^ k.1 * ((charPolyN T (N + 1)).derivative.eval (lam k))⁻¹ := by
      field_simp [hderiv_ne]
    rwa [heq] at hmul
  have hbdry : 0 < (-1 : ℝ) ^ k.1 * (z ⟨0, Nat.succ_pos N⟩ * z (Fin.last N)) := hsign.2.2.2.2
  rw [hz0, hz_last] at hbdry
  have hrearr : (-1 : ℝ) ^ k.1 * (canonLowerSemi F a a.1 0 *
      christoffelMu p T (canonNu F) N (lam k) a *
        ((charPolyN T (N + 1)).derivative.eval (lam k))⁻¹) =
      christoffelMu p T (canonNu F) N (lam k) a *
        (canonLowerSemi F a a.1 0 *
          ((-1 : ℝ) ^ k.1 * ((charPolyN T (N + 1)).derivative.eval (lam k))⁻¹)) := by ring
  rw [hrearr] at hbdry
  exact pos_of_mul_pos_left hbdry (mul_pos (canonLowerSemi_pos_pivot F a) hinv_sign).le

/-! ### 3. Discrete matrix of positive spectral measures -/

/-- Discrete `(b, a)` spectral measure `ψ^{[N]}_{b,a}` supported at the eigenvalues of `T^{[N]}`
with strictly positive weights `ρ^{[N]}_{k,b} μ^{[N]}_{k,a}`. -/
noncomputable def discreteSpectralMeasure {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q)
    (N : ℕ) (b : Fin q) (a : Fin p) : Measure ℝ :=
  ∑ k : Fin (N + 1),
    ENNReal.ofReal
      (christoffelRho q T (canonXi F) N (truncEig F hp hq N k) b *
        christoffelMu p T (canonNu F) N (truncEig F hp hq N k) a) •
      Measure.dirac (truncEig F hp hq N k)

theorem discreteSpectralMeasure_def {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q)
    (N : ℕ) (b : Fin q) (a : Fin p) :
    discreteSpectralMeasure F hp hq N b a =
      ∑ k : Fin (N + 1),
        ENNReal.ofReal
          (christoffelRho q T (canonXi F) N (truncEig F hp hq N k) b *
            christoffelMu p T (canonNu F) N (truncEig F hp hq N k) a) •
          Measure.dirac (truncEig F hp hq N k) := by rfl

theorem isFiniteMeasure_discreteSpectralMeasure {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q)
    (N : ℕ) (b : Fin q) (a : Fin p) :
    IsFiniteMeasure (discreteSpectralMeasure F hp hq N b a) := by
  refine ⟨?_⟩
  rw [discreteSpectralMeasure_def, finset_sum_measure_apply]
  exact ENNReal.sum_lt_top.mpr fun k _ ↦ by simp

/-- Exact integration formula against the discrete spectral measure `ψ^{[N]}_{b,a}`. -/
theorem integral_discreteSpectralMeasure {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q)
    (N : ℕ) (b : Fin q) (a : Fin p) (f : ℝ → ℝ) :
    ∫ x, f x ∂(discreteSpectralMeasure F hp hq N b a) =
      ∑ k : Fin (N + 1),
        (christoffelRho q T (canonXi F) N (truncEig F hp hq N k) b *
          christoffelMu p T (canonNu F) N (truncEig F hp hq N k) a) *
          f (truncEig F hp hq N k) := by
  rw [discreteSpectralMeasure_def, integral_finset_sum_measure_aux]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal
      (mul_pos (christoffelRho_canonXi_pos F hp hq N k b)
        (christoffelMu_canonNu_pos F hp hq N k a)).le, smul_eq_mul]
  · intro k _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

/-- When `T` is stochastic, every discrete spectral measure `ψ^{[N]}_{b,a}` is supported in
`[0, 1]`. -/
theorem discreteSpectralMeasure_compl_Icc_eq_zero {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q)
    (hStoch : Kernel.IsStochasticMatrix T) (N : ℕ) (b : Fin q) (a : Fin p) :
    discreteSpectralMeasure F hp hq N b a (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
  rw [discreteSpectralMeasure_def, finset_sum_measure_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hmem : truncEig F hp hq N k ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(truncEig_pos F hp hq N k).le, (truncEig_lt_one_of_stochastic F hp hq hStoch N k).le⟩
  simp [Measure.dirac_apply' _ isClosed_Icc.measurableSet.compl, hmem]

/-- Uniform total-mass bound on `discreteSpectralMeasure F hp hq N b a`, independent of `N`. -/
theorem discreteSpectralMeasure_univ_toReal_le {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q)
    (N : ℕ) (b : Fin q) (a : Fin p) :
    (discreteSpectralMeasure F hp hq N b a Set.univ).toReal ≤
      ∑ m : Fin (min p q),
        canonUpsilon F b ⟨m.1, lt_of_lt_of_le m.2 (min_le_right _ _)⟩ *
          canonLambdaT F a ⟨m.1, lt_of_lt_of_le m.2 (min_le_left _ _)⟩ := by
  have huniv : (discreteSpectralMeasure F hp hq N b a Set.univ).toReal =
      ∑ k : Fin (N + 1),
        christoffelRho q T (canonXi F) N (truncEig F hp hq N k) b *
          christoffelMu p T (canonNu F) N (truncEig F hp hq N k) a := by
    simpa [Measure.real] using integral_discreteSpectralMeasure F hp hq N b a (fun _ ↦ (1 : ℝ))
  rw [huniv, sum_christoffelRho_mul_christoffelMu hp hq F.isBanded
    (fun m ↦ ne_of_gt (F.extreme_subdiag_pos m)) (fun m ↦ ne_of_gt (F.extreme_superdiag_pos m))
    (isLowerUnitriangular_canonNu F) (isLowerUnitriangular_canonXi F) N
    (truncEig_injective F hp hq N) (charPolyN_eval_truncEig F hp hq N)
    (charPolyN_eval_truncEig_ne_zero F hp hq N) b a, canonXi_inv, canonNu_inv]
  let f : ℕ → ℝ := fun m ↦
    if hm : m < min p q then
      canonUpsilon F b ⟨m, lt_of_lt_of_le hm (min_le_right _ _)⟩ *
        canonLambdaT F a ⟨m, lt_of_lt_of_le hm (min_le_left _ _)⟩
    else 0
  have hlhs : (∑ m : Fin (min (min p q) (N + 1)),
      canonUpsilon F b ⟨m.1, lt_of_lt_of_le m.2 (le_trans (min_le_left _ _) (min_le_right _ _))⟩ *
        canonLambdaT F a ⟨m.1, lt_of_lt_of_le m.2 (le_trans (min_le_left _ _) (min_le_left _ _))⟩) =
      ∑ m ∈ Finset.range (min (min p q) (N + 1)), f m := by
    rw [← Fin.sum_univ_eq_sum_range f (min (min p q) (N + 1))]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hm : m.1 < min p q := lt_of_lt_of_le m.2 (min_le_left _ _)
    simp only [f, hm, ↓reduceDIte]
  have hrhs : (∑ m : Fin (min p q),
      canonUpsilon F b ⟨m.1, lt_of_lt_of_le m.2 (min_le_right _ _)⟩ *
        canonLambdaT F a ⟨m.1, lt_of_lt_of_le m.2 (min_le_left _ _)⟩) =
      ∑ m ∈ Finset.range (min p q), f m := by
    rw [← Fin.sum_univ_eq_sum_range f (min p q)]
    exact Finset.sum_congr rfl fun m _ ↦ by simp only [f, m.2, ↓reduceDIte]
  rw [hlhs, hrhs]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (min_le_left _ _)) fun m _ _ ↦ ?_
  simp only [f]; split_ifs with hm
  · exact mul_nonneg (canonUpsilon_nonneg F b _) (canonLambdaT_nonneg F a _)
  · exact le_rfl

/-- Discrete spectral representation of `(T^{[N]})^k` with respect to `discreteSpectralMeasure`. -/
theorem discrete_spectral_representation {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q)
    (N k : ℕ) (n m : Fin (N + 1)) :
    ((truncMat N T) ^ k) n m =
      ∑ a : Fin p, ∑ b : Fin q,
        ∫ x, (rightRecPoly q T (canonXi F) b n.1).eval x * x ^ k *
          (leftRecPoly p T (canonNu F) a m.1).eval x ∂(discreteSpectralMeasure F hp hq N b a) := by
  set lam := truncEig F hp hq N
  have hpow := congrFun (congrFun
    (truncMat_pow_eq_eigvecMatU_mul_diagonal_mul_eigvecMatW hp hq F.isBanded
      (fun r ↦ ne_of_gt (F.extreme_subdiag_pos r)) (fun r ↦ ne_of_gt (F.extreme_superdiag_pos r))
      (isLowerUnitriangular_canonNu F) (isLowerUnitriangular_canonXi F) N
      (truncEig_injective F hp hq N) (charPolyN_eval_truncEig F hp hq N)
      (charPolyN_eval_truncEig_ne_zero F hp hq N) k) n) m
  rw [Matrix.mul_apply] at hpow
  simp only [Matrix.mul_diagonal, eigvecMatU_apply, eigvecMatW_apply] at hpow
  rw [hpow]; simp_rw [integral_discreteSpectralMeasure F hp hq N]
  calc ∑ j : Fin (N + 1),
          detRightEigvec q T (canonXi F) N (lam j) n * (lam j) ^ k *
            detLeftEigvec p T (canonNu F) N (lam j) m
      = ∑ j : Fin (N + 1), ∑ a : Fin p, ∑ b : Fin q,
          (christoffelRho q T (canonXi F) N (lam j) b *
            christoffelMu p T (canonNu F) N (lam j) a) *
          ((rightRecPoly q T (canonXi F) b n.1).eval (lam j) * (lam j) ^ k *
            (leftRecPoly p T (canonNu F) a m.1).eval (lam j)) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [detRightEigvec_eq_sum_christoffelRho hq F.isBanded
            (fun r ↦ ne_of_gt (F.extreme_superdiag_pos r)) (isLowerUnitriangular_canonXi F) N
            (charPolyN_eval_truncEig F hp hq N j) n,
          detLeftEigvec_eq_sum_christoffelMu hp F.isBanded
            (fun r ↦ ne_of_gt (F.extreme_subdiag_pos r)) (isLowerUnitriangular_canonNu F) N
            (charPolyN_eval_truncEig F hp hq N j) m]
        simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    _ = ∑ a : Fin p, ∑ b : Fin q, ∑ j : Fin (N + 1),
          (christoffelRho q T (canonXi F) N (lam j) b *
            christoffelMu p T (canonNu F) N (lam j) a) *
          ((rightRecPoly q T (canonXi F) b n.1).eval (lam j) * (lam j) ^ k *
            (leftRecPoly p T (canonNu F) a m.1).eval (lam j)) := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- Discrete biorthogonality of right and left recursion polynomials with respect to
`discreteSpectralMeasure`. -/
theorem discrete_biorthogonality {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q)
    (N : ℕ) (n m : Fin (N + 1)) :
    ∑ a : Fin p, ∑ b : Fin q,
      ∫ x, (rightRecPoly q T (canonXi F) b n.1).eval x *
        (leftRecPoly p T (canonNu F) a m.1).eval x ∂(discreteSpectralMeasure F hp hq N b a) =
      if n = m then 1 else 0 := by
  simpa [pow_zero, Matrix.one_apply] using (discrete_spectral_representation F hp hq N 0 n m).symm

/-- Discrete left multiple orthogonality of `A^{(a)}_m` against `x^k` for `b + k q < m`. -/
theorem discrete_left_orthogonality {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q)
    (N k : ℕ) (m : Fin (N + 1)) (b : Fin q) (hbk : b.1 + k * q < m.1) :
    ∑ a : Fin p,
      ∫ x, x ^ k * (leftRecPoly p T (canonNu F) a m.1).eval x
        ∂(discreteSpectralMeasure F hp hq N b a) = 0 := by
  have hbN : b.1 ≤ N := by omega
  have hUps_lt := (isLowerUnitriangular_iff.mp (isLowerUnitriangular_canonUpsilon F)).2
  have hzero : ∑ j : Fin q, canonUpsilon F b j *
      (if hj : j.1 ≤ N then ((truncMat N T) ^ k) ⟨j.1, Nat.lt_succ_of_le hj⟩ m else 0) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hbj : b < j
    · rw [hUps_lt b j hbj, zero_mul]
    · have hjN : j.1 ≤ N := le_trans (Nat.le_of_not_lt hbj) hbN
      simp only [hjN, ↓reduceDIte]
      rw [truncMat_pow_eq_zero_of_add_lt_right F.isBanded k (by omega : j.1 + k * q < m.1),
        mul_zero]
  have hexpand : ∑ j : Fin q, canonUpsilon F b j *
      (if hj : j.1 ≤ N then ((truncMat N T) ^ k) ⟨j.1, Nat.lt_succ_of_le hj⟩ m else 0) =
      ∑ a : Fin p,
        ∫ x, x ^ k * (leftRecPoly p T (canonNu F) a m.1).eval x
          ∂(discreteSpectralMeasure F hp hq N b a) := by
    have hstep : ∀ j : Fin q, canonUpsilon F b j *
        (if hj : j.1 ≤ N then ((truncMat N T) ^ k) ⟨j.1, Nat.lt_succ_of_le hj⟩ m else 0) =
        ∑ a : Fin p, ∑ c : Fin q, (canonUpsilon F b j * canonXi F j c) *
          ∫ x, x ^ k * (leftRecPoly p T (canonNu F) a m.1).eval x
            ∂(discreteSpectralMeasure F hp hq N c a) := fun j ↦ by
      by_cases hbj : b < j
      · rw [hUps_lt b j hbj]; simp
      · have hjN : j.1 ≤ N := le_trans (Nat.le_of_not_lt hbj) hbN
        simp only [hjN, ↓reduceDIte]
        rw [discrete_spectral_representation F hp hq N k ⟨j.1, Nat.lt_succ_of_le hjN⟩ m,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_
        simp_rw [rightRecPoly_of_lt c j.2, Polynomial.eval_C, mul_assoc, integral_const_mul]
    simp_rw [hstep]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]
    have hcoll : ∀ c : Fin q,
        (∑ j : Fin q, (canonUpsilon F b j * canonXi F j c) *
          ∫ x, x ^ k * (leftRecPoly p T (canonNu F) a m.1).eval x
            ∂(discreteSpectralMeasure F hp hq N c a)) =
        (if b = c then 1 else 0) *
          ∫ x, x ^ k * (leftRecPoly p T (canonNu F) a m.1).eval x
            ∂(discreteSpectralMeasure F hp hq N c a) := fun c ↦ by
      rw [← Finset.sum_mul]; congr 1
      have hmul := congrFun (congrFun (isLowerUnitriangular_canonUpsilon F).mul_nonsing_inv b) c
      simpa [Matrix.mul_apply, Matrix.one_apply, canonXi_def] using hmul
    simp_rw [hcoll]; simp
  rw [← hexpand, hzero]

/-- Discrete right multiple orthogonality of `B^{(b)}_m` against `x^k` for `a + k p < m`. -/
theorem discrete_right_orthogonality {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q)
    (N k : ℕ) (m : Fin (N + 1)) (a : Fin p) (hak : a.1 + k * p < m.1) :
    ∑ b : Fin q,
      ∫ x, (rightRecPoly q T (canonXi F) b m.1).eval x * x ^ k
        ∂(discreteSpectralMeasure F hp hq N b a) = 0 := by
  have haN : a.1 ≤ N := by omega
  have hLam_lt := (isLowerUnitriangular_iff.mp (isLowerUnitriangular_canonLambdaT F)).2
  have hzero : ∑ j : Fin p,
      (if hj : j.1 ≤ N then ((truncMat N T) ^ k) m ⟨j.1, Nat.lt_succ_of_le hj⟩ else 0) *
        canonLambdaT F a j = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases haj : a < j
    · rw [hLam_lt a j haj, mul_zero]
    · have hjN : j.1 ≤ N := le_trans (Nat.le_of_not_lt haj) haN
      simp only [hjN, ↓reduceDIte]
      rw [truncMat_pow_eq_zero_of_add_lt_left F.isBanded k (by omega : j.1 + k * p < m.1),
        zero_mul]
  have hexpand : ∑ j : Fin p,
      (if hj : j.1 ≤ N then ((truncMat N T) ^ k) m ⟨j.1, Nat.lt_succ_of_le hj⟩ else 0) *
        canonLambdaT F a j =
      ∑ b : Fin q,
        ∫ x, (rightRecPoly q T (canonXi F) b m.1).eval x * x ^ k
          ∂(discreteSpectralMeasure F hp hq N b a) := by
    have hstep : ∀ j : Fin p,
        (if hj : j.1 ≤ N then ((truncMat N T) ^ k) m ⟨j.1, Nat.lt_succ_of_le hj⟩ else 0) *
          canonLambdaT F a j =
        ∑ b : Fin q, ∑ c : Fin p, (canonLambdaT F a j * canonNu F j c) *
          ∫ x, (rightRecPoly q T (canonXi F) b m.1).eval x * x ^ k
            ∂(discreteSpectralMeasure F hp hq N b c) := fun j ↦ by
      by_cases haj : a < j
      · rw [hLam_lt a j haj]; simp
      · have hjN : j.1 ≤ N := le_trans (Nat.le_of_not_lt haj) haN
        simp only [hjN, ↓reduceDIte]
        rw [discrete_spectral_representation F hp hq N k m ⟨j.1, Nat.lt_succ_of_le hjN⟩,
          Finset.sum_mul]
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
        simp_rw [leftRecPoly_of_lt c j.2, Polynomial.eval_C, integral_mul_const]
        ring
    simp_rw [hstep]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_comm]
    have hcoll : ∀ c : Fin p,
        (∑ j : Fin p, (canonLambdaT F a j * canonNu F j c) *
          ∫ x, (rightRecPoly q T (canonXi F) b m.1).eval x * x ^ k
            ∂(discreteSpectralMeasure F hp hq N b c)) =
        (if a = c then 1 else 0) *
          ∫ x, (rightRecPoly q T (canonXi F) b m.1).eval x * x ^ k
            ∂(discreteSpectralMeasure F hp hq N b c) := fun c ↦ by
      rw [← Finset.sum_mul]; congr 1
      have hmul := congrFun (congrFun (isLowerUnitriangular_canonLambdaT F).mul_nonsing_inv a) c
      simpa [Matrix.mul_apply, Matrix.one_apply, canonNu_def] using hmul
    simp_rw [hcoll]; simp
  rw [← hexpand, hzero]

/-! ### 4. Favard spectral theorem on `[0, 1]` -/

/-- A `q × p` matrix of positive finite Borel measures supported on `[0, 1]` realizing the Favard
spectral representation, biorthogonality, and left/right multiple orthogonality for a normalized
positive bidiagonal factorization `F`. -/
structure SpectralMeasureMatrix {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) where
  /-- Matrix of positive Borel measures `ψ_{b, a}` on `ℝ`. -/
  meas : Fin q → Fin p → Measure ℝ
  /-- Every entry measure is finite. -/
  isFinite : ∀ b a, IsFiniteMeasure (meas b a)
  /-- Every entry measure is supported on `[0, 1]`. -/
  supp_Icc : ∀ b a, meas b a (Set.Icc (0 : ℝ) 1)ᶜ = 0
  /-- Spectral representation of all matrix powers `T^k`. -/
  spectral_rep : ∀ k n m : ℕ,
    semiPow T k n m =
      ∑ a : Fin p, ∑ b : Fin q,
        ∫ x in Set.Icc (0 : ℝ) 1,
          (rightRecPoly q T (canonXi F) b n).eval x * x ^ k *
            (leftRecPoly p T (canonNu F) a m).eval x ∂(meas b a)
  /-- Biorthogonality of right and left recursion polynomials. -/
  biorthogonal : ∀ n m : ℕ,
    ∑ a : Fin p, ∑ b : Fin q,
      ∫ x in Set.Icc (0 : ℝ) 1,
        (rightRecPoly q T (canonXi F) b n).eval x *
          (leftRecPoly p T (canonNu F) a m).eval x ∂(meas b a) =
      if n = m then 1 else 0
  /-- Left multiple orthogonality of `A^{(a)}_m` against `x^k` for `b + k q < m`. -/
  left_orth : ∀ (m k : ℕ) (b : Fin q), b.1 + k * q < m →
    ∑ a : Fin p,
      ∫ x in Set.Icc (0 : ℝ) 1,
        x ^ k * (leftRecPoly p T (canonNu F) a m).eval x ∂(meas b a) = 0
  /-- Right multiple orthogonality of `B^{(b)}_m` against `x^k` for `a + k p < m`. -/
  right_orth : ∀ (m k : ℕ) (a : Fin p), a.1 + k * p < m →
    ∑ b : Fin q,
      ∫ x in Set.Icc (0 : ℝ) 1,
        (rightRecPoly q T (canonXi F) b m).eval x * x ^ k ∂(meas b a) = 0

/-- **Favard Spectral Theorem**: every stochastic transition matrix `T` admitting a normalized
positive bidiagonal factorization with `p, q > 0` admits a `q × p` matrix of positive finite Borel
measures on `[0, 1]` satisfying the spectral representation for all powers `T^k`, biorthogonality,
and left/right multiple orthogonality of the canonical recursion polynomials. -/
theorem exists_favard_spectral_measures {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q)
    (hStoch : Kernel.IsStochasticMatrix T) :
    ∃ ψ : Fin q → Fin p → Measure ℝ,
      (∀ b a, IsFiniteMeasure (ψ b a)) ∧
      (∀ b a, ψ b a (Set.Icc (0 : ℝ) 1)ᶜ = 0) ∧
      (∀ k n m : ℕ,
        semiPow T k n m =
          ∑ a : Fin p, ∑ b : Fin q,
            ∫ x in Set.Icc (0 : ℝ) 1,
              (rightRecPoly q T (canonXi F) b n).eval x * x ^ k *
                (leftRecPoly p T (canonNu F) a m).eval x ∂(ψ b a)) ∧
      (∀ n m : ℕ,
        ∑ a : Fin p, ∑ b : Fin q,
          ∫ x in Set.Icc (0 : ℝ) 1,
            (rightRecPoly q T (canonXi F) b n).eval x *
              (leftRecPoly p T (canonNu F) a m).eval x ∂(ψ b a) =
          if n = m then 1 else 0) ∧
      (∀ (m k : ℕ) (b : Fin q), b.1 + k * q < m →
        ∑ a : Fin p,
          ∫ x in Set.Icc (0 : ℝ) 1,
            x ^ k * (leftRecPoly p T (canonNu F) a m).eval x ∂(ψ b a) = 0) ∧
      (∀ (m k : ℕ) (a : Fin p), a.1 + k * p < m →
        ∑ b : Fin q,
          ∫ x in Set.Icc (0 : ℝ) 1,
            (rightRecPoly q T (canonXi F) b m).eval x * x ^ k ∂(ψ b a) = 0) := by
  let M : ℝ := ∑ b : Fin q, ∑ a : Fin p, ∑ m : Fin (min p q),
    canonUpsilon F b ⟨m.1, lt_of_lt_of_le m.2 (min_le_right _ _)⟩ *
      canonLambdaT F a ⟨m.1, lt_of_lt_of_le m.2 (min_le_left _ _)⟩
  have hterm_nn : ∀ (b : Fin q) (a : Fin p),
      0 ≤ ∑ m : Fin (min p q),
        canonUpsilon F b ⟨m.1, lt_of_lt_of_le m.2 (min_le_right _ _)⟩ *
          canonLambdaT F a ⟨m.1, lt_of_lt_of_le m.2 (min_le_left _ _)⟩ := fun b a ↦
    Finset.sum_nonneg fun m _ ↦ mul_nonneg (canonUpsilon_nonneg F b _) (canonLambdaT_nonneg F a _)
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun b _ ↦ Finset.sum_nonneg fun a _ ↦ hterm_nn b a
  have hbound : ∀ (N : ℕ) (idx : Fin q × Fin p),
      (discreteSpectralMeasure F hp hq N idx.1 idx.2 Set.univ).toReal ≤ M := fun N idx ↦
    (discreteSpectralMeasure_univ_toReal_le F hp hq N idx.1 idx.2).trans
      ((Finset.single_le_sum (fun a _ ↦ hterm_nn idx.1 a) (Finset.mem_univ idx.2)).trans
        (Finset.single_le_sum (fun b _ ↦ Finset.sum_nonneg fun a _ ↦ hterm_nn b a)
          (Finset.mem_univ idx.1)))
  obtain ⟨ψ', φ, hφ_mono, hψ_fin, hψ_supp, _, hψ_conv⟩ :=
    exists_weakStar_limit_measure_matrix (ι := Fin q × Fin p)
      (fun N idx ↦ discreteSpectralMeasure F hp hq N idx.1 idx.2) hM_nn
      (fun N idx ↦ isFiniteMeasure_discreteSpectralMeasure F hp hq N idx.1 idx.2)
      (fun N idx ↦ discreteSpectralMeasure_compl_Icc_eq_zero F hp hq hStoch N idx.1 idx.2) hbound
  let ψ : Fin q → Fin p → Measure ℝ := fun b a ↦ ψ' (b, a)
  have hspec : ∀ k n m : ℕ,
      semiPow T k n m =
        ∑ a : Fin p, ∑ b : Fin q,
          ∫ x in Set.Icc (0 : ℝ) 1,
            (rightRecPoly q T (canonXi F) b n).eval x * x ^ k *
              (leftRecPoly p T (canonNu F) a m).eval x ∂(ψ b a) := fun k n m ↦ by
    have hlim := tendsto_finset_sum_aux Finset.univ
      (fun a r ↦ ∑ b : Fin q,
        ∫ x, (rightRecPoly q T (canonXi F) b n).eval x * x ^ k *
          (leftRecPoly p T (canonNu F) a m).eval x ∂(discreteSpectralMeasure F hp hq (φ r) b a))
      (fun a ↦ ∑ b : Fin q,
        ∫ x, (rightRecPoly q T (canonXi F) b n).eval x * x ^ k *
          (leftRecPoly p T (canonNu F) a m).eval x ∂(ψ b a))
      fun a _ ↦ tendsto_finset_sum_aux Finset.univ _ _ fun b _ ↦ hψ_conv (b, a) _
        ((((rightRecPoly q T (canonXi F) b n).continuous).mul (continuous_pow k)).mul
          (leftRecPoly p T (canonNu F) a m).continuous)
    have hev : ∀ᶠ r in atTop,
        (∑ a : Fin p, ∑ b : Fin q,
          ∫ x, (rightRecPoly q T (canonXi F) b n).eval x * x ^ k *
            (leftRecPoly p T (canonNu F) a m).eval x
            ∂(discreteSpectralMeasure F hp hq (φ r) b a)) = semiPow T k n m :=
      Filter.eventually_atTop.mpr ⟨max (n + k * q) m, fun r hr ↦ by
        have hφ_ge : max (n + k * q) m ≤ φ r := le_trans hr (hφ_mono.id_le r)
        have hn : n < φ r + 1 := by omega
        have hm : m < φ r + 1 := by omega
        rw [← discrete_spectral_representation F hp hq (φ r) k ⟨n, hn⟩ ⟨m, hm⟩]
        exact truncMat_semiPow_eq_pow F.isBanded k (i := ⟨n, hn⟩) (j := ⟨m, hm⟩) (by dsimp; omega)⟩
    rw [tendsto_nhds_unique (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)) hlim]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      integral_eq_setIntegral_Icc (hψ_supp (b, a)) _
  refine ⟨ψ, fun b a ↦ hψ_fin (b, a), fun b a ↦ hψ_supp (b, a), hspec, ?_, ?_, ?_⟩
  · intro n m; simpa [semiPow_zero, semiOne_apply, pow_zero] using (hspec 0 n m).symm
  · intro m k b hbk
    have hlim := tendsto_finset_sum_aux Finset.univ
      (fun a r ↦ ∫ x, x ^ k * (leftRecPoly p T (canonNu F) a m).eval x
        ∂(discreteSpectralMeasure F hp hq (φ r) b a))
      (fun a ↦ ∫ x, x ^ k * (leftRecPoly p T (canonNu F) a m).eval x ∂(ψ b a))
      fun a _ ↦ hψ_conv (b, a) _
        ((continuous_pow k).mul (leftRecPoly p T (canonNu F) a m).continuous)
    have hev : ∀ᶠ r in atTop,
        (∑ a : Fin p, ∫ x, x ^ k * (leftRecPoly p T (canonNu F) a m).eval x
          ∂(discreteSpectralMeasure F hp hq (φ r) b a)) = 0 :=
      Filter.eventually_atTop.mpr ⟨m, fun r hr ↦
        discrete_left_orthogonality F hp hq (φ r) k
          ⟨m, Nat.lt_succ_of_le (le_trans hr (hφ_mono.id_le r))⟩ b hbk⟩
    have heq := tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
    rw [Finset.sum_congr rfl fun a _ ↦ (integral_eq_setIntegral_Icc (hψ_supp (b, a)) _).symm, heq]
  · intro m k a hak
    have hlim := tendsto_finset_sum_aux Finset.univ
      (fun b r ↦ ∫ x, (rightRecPoly q T (canonXi F) b m).eval x * x ^ k
        ∂(discreteSpectralMeasure F hp hq (φ r) b a))
      (fun b ↦ ∫ x, (rightRecPoly q T (canonXi F) b m).eval x * x ^ k ∂(ψ b a))
      fun b _ ↦ hψ_conv (b, a) _
        (((rightRecPoly q T (canonXi F) b m).continuous).mul (continuous_pow k))
    have hev : ∀ᶠ r in atTop,
        (∑ b : Fin q, ∫ x, (rightRecPoly q T (canonXi F) b m).eval x * x ^ k
          ∂(discreteSpectralMeasure F hp hq (φ r) b a)) = 0 :=
      Filter.eventually_atTop.mpr ⟨m, fun r hr ↦
        discrete_right_orthogonality F hp hq (φ r) k
          ⟨m, Nat.lt_succ_of_le (le_trans hr (hφ_mono.id_le r))⟩ a hak⟩
    have heq := tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
    rw [Finset.sum_congr rfl fun b _ ↦ (integral_eq_setIntegral_Icc (hψ_supp (b, a)) _).symm, heq]

/-- Bundled form of the Favard spectral theorem: existence of a `SpectralMeasureMatrix F`. -/
theorem exists_spectralMeasureMatrix {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q)
    (hStoch : Kernel.IsStochasticMatrix T) : Nonempty (SpectralMeasureMatrix F) := by
  obtain ⟨ψ, hfin, hsupp, hspec, hbio, hleft, hright⟩ :=
    exists_favard_spectral_measures F hp hq hStoch
  exact ⟨⟨ψ, hfin, hsupp, hspec, hbio, hleft, hright⟩⟩

end Papers.arxiv_2601_10890
