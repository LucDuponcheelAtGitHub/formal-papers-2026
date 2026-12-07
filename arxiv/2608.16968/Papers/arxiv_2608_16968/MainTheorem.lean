module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maksim V. Kukushkin, Mikhail S. Arbatskiy,
   Dmitriy E. Balandin, Alexey V. Churov, "Diagonal Multi-omics Integration of Heterogeneous
   Datasets", arXiv:2608.16968 (v2), https://arxiv.org/abs/2608.16968. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.KNumericalRange.BergerConvexity
public import Papers.arxiv_2608_16968.ExtremalTrace

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Ky Fan Variational Principles and Main Extremal Trace Theorems

Formalization of the ambient and subspace-restricted Ky Fan variational trace bounds and the
minimax/maximax characterizations, spectral-gap uniqueness modulo `unitaryGroup (Fin m) ℂ`, and
scalar-connection generalized eigenframe representations for problems PI and PII under standard
Lean axioms.

## Main declarations

- `lemma_three_ambient_kyFan`, `lemma_three_ambient_kyFan_sum_inner`,
  `posSemidef_scaledSectorialPencil`, `scaledSectorialPencil_last_eigenvalue_eq_zero`,
  `subspace_kyFan_max_eq`, `subspace_kyFan_min_eq`:
  ambient and subspace-restricted Ky Fan bounds and kernel eigenvalue vanishing.
- `subspaceTopEnvelope_eq_complexSupport`:
  identification of the directional support envelope of `coupledNumericalRange` with the top-`m`
  subspace Ky Fan envelope.
- `theorem_two_pi_unique_of_gap`, `theorem_two_pii_unique_of_gap`, `theorem_two_repaired`,
  `theorem_two_scalar_connection`:
  minimax/maximax modulus identities, unique minimum-norm point and optimal PI angle,
  spectral-gap uniqueness modulo `unitaryGroup (Fin m) ℂ`, and scalar-connection eigenframes.

## Source correspondence

`Kukushkin.tex` (`arXiv:2608.16968v2`), Section 3.1 (`Kukushkin.tex:529–642`):
- Lemma 3 (`Kukushkin.tex:535–539`) and Eq. (10)–(11) (`Kukushkin.tex:536–612`):
  `lemma_three_ambient_kyFan`, `lemma_three_ambient_kyFan_sum_inner`,
  `scaledSectorialPencil_last_eigenvalue_eq_zero`, `subspace_kyFan_max_eq`, `subspace_kyFan_min_eq`.
- Theorem 2 (`Kukushkin.tex:624–642`): `theorem_two_repaired`, `theorem_two_pi_unique_of_gap`,
  `theorem_two_pii_unique_of_gap`, `theorem_two_scalar_connection`.

## Formalization Notes

See `README.md#formalization-notes`: Main Theorem 2 requires the `R(L)`-compressed pencil
for non-scalar `T_ζ` and a spectral gap (plus fixed optimal angle for PII) for uniqueness modulo
right `unitaryGroup (Fin m) ℂ`.
-/

public section

noncomputable section

open Complex Matrix Set Filter Topology
open scoped BigOperators ComplexOrder InnerProductSpace MatrixOrder Real

namespace Papers.arxiv_2608_16968

/-! ### 1. Ambient and Subspace Ky Fan Variational Principles -/

section KyFanSection

private lemma eigenvalues₀_eq_of_eq {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian)
    {i j : Fin (Fintype.card (Fin d))} (hij : (i : ℕ) = j) :
    hA.eigenvalues₀ i = hB.eigenvalues₀ j := by subst h; cases Fin.ext hij; rfl

/-- Ambient generalized Ky Fan maximum principle: `sSup` of
`X ↦ Re (tr(Xᴴ Ψ(θ) X))` over `ambientStiefelSet W ζ m` equals the sum of the `m` largest
eigenvalues of `scaledSectorialPencil W ζ θ` and is explicitly attained. -/
theorem lemma_three_ambient_kyFan {n m : ℕ} {W : Matrix (Fin n) (Fin n) ℂ} {ζ : Fin n → ℝ}
    (hT : (connectionMatrix W ζ).PosDef) (hm : m ≤ n) (θ : ℝ) :
    sSup ((fun X : Matrix (Fin n) (Fin m) ℂ ↦
        ((Xᴴ * sectorialHermitian W θ * X).trace).re) '' ambientStiefelSet W ζ m) =
      ∑ i : Fin m,
        (isHermitian_scaledSectorialPencil W ζ θ).eigenvalues₀ (Fin.castLE (by simp [hm]) i) ∧
    ∃ X ∈ ambientStiefelSet W ζ m, ((Xᴴ * sectorialHermitian W θ * X).trace).re =
        ∑ i : Fin m, (isHermitian_scaledSectorialPencil W ζ θ).eigenvalues₀
          (Fin.castLE (by simp [hm]) i) := by
  have hle : m ≤ Fintype.card (Fin n) := by simp [hm]
  obtain ⟨X₀, hX₀, htr₀⟩ := hT.exists_pencil_conjTranspose_mul_eq_one_re_trace_eq_sum_eigenvalues₀
    (isHermitian_sectorialHermitian W θ) (k := m) hle
  have hsum_eq : ∑ i : Fin m, (Matrix.isHermitian_inv_cfcSqrt_mul_mul_inv_cfcSqrt
      (isHermitian_sectorialHermitian W θ) (connectionMatrix W ζ)).eigenvalues₀
        (Fin.castLE hle i) =
      ∑ i : Fin m, (isHermitian_scaledSectorialPencil W ζ θ).eigenvalues₀
        (Fin.castLE (by simp [hm]) i) :=
    Finset.sum_congr rfl fun i _ ↦
      eigenvalues₀_eq_of_eq (scaledSectorialPencil_def W ζ θ).symm _ _ rfl
  have htr₀' : ((X₀ᴴ * sectorialHermitian W θ * X₀).trace).re =
      ∑ i : Fin m, (isHermitian_scaledSectorialPencil W ζ θ).eigenvalues₀
        (Fin.castLE (by simp [hm]) i) := by
    rw [← RCLike.re_eq_complex_re, htr₀, hsum_eq]
  have hX₀' : X₀ ∈ ambientStiefelSet W ζ m := mem_ambientStiefelSet_iff.mpr hX₀
  have hle_all : ∀ X ∈ ambientStiefelSet W ζ m, ((Xᴴ * sectorialHermitian W θ * X).trace).re ≤
      ∑ i : Fin m, (isHermitian_scaledSectorialPencil W ζ θ).eigenvalues₀
        (Fin.castLE (by simp [hm]) i) := fun X hX ↦ by
    rw [← RCLike.re_eq_complex_re, ← hsum_eq]
    exact hT.re_trace_pencil_le_sum_eigenvalues₀ (isHermitian_sectorialHermitian W θ) (k := m) hle
      (mem_ambientStiefelSet_iff.mp hX)
  exact ⟨le_antisymm
    (csSup_le ⟨_, X₀, hX₀', rfl⟩ (by rintro _ ⟨X, hX, rfl⟩; exact hle_all X hX))
    (htr₀' ▸ le_csSup ⟨_, by rintro _ ⟨X, hX, rfl⟩; exact hle_all X hX⟩ (mem_image_of_mem _ hX₀')),
    X₀, hX₀', htr₀'⟩

private lemma re_trace_sectorialHermitian_eq_sum_inner {n m : ℕ} (W : Matrix (Fin n) (Fin n) ℂ)
    (θ : ℝ) (X : Matrix (Fin n) (Fin m) ℂ) :
    ((Xᴴ * sectorialHermitian W θ * X).trace).re =
      ∑ j : Fin m, (⟪WithLp.toLp 2 (X.col j),
        (sectorialHermitian W θ).toEuclideanLin (WithLp.toLp 2 (X.col j))⟫_ℂ).re := by
  rw [show (Xᴴ * sectorialHermitian W θ * X).trace = ∑ j : Fin m,
      ⟪WithLp.toLp 2 (X.col j),
        (sectorialHermitian W θ).toEuclideanLin (WithLp.toLp 2 (X.col j))⟫_ℂ by
    simp only [PiLp.inner_apply, Matrix.toLpLin_apply, RCLike.inner_apply, ← RCLike.star_def,
      Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.mulVec, dotProduct, Matrix.col_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm.trans
      (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring),
    Complex.re_sum]

/-- Column inner-product form of the ambient generalized Ky Fan maximum principle: `sSup` of
`X ↦ ∑ j, Re ⟪x_j, Ψ(θ) x_j⟫` over `ambientStiefelSet W ζ m` equals the sum of the `m` largest
eigenvalues of `scaledSectorialPencil W ζ θ` and is explicitly attained. -/
theorem lemma_three_ambient_kyFan_sum_inner {n m : ℕ} {W : Matrix (Fin n) (Fin n) ℂ}
    {ζ : Fin n → ℝ} (hT : (connectionMatrix W ζ).PosDef) (hm : m ≤ n) (θ : ℝ) :
    sSup ((fun X : Matrix (Fin n) (Fin m) ℂ ↦
        ∑ j : Fin m, (⟪WithLp.toLp 2 (X.col j),
          (sectorialHermitian W θ).toEuclideanLin (WithLp.toLp 2 (X.col j))⟫_ℂ).re) ''
        ambientStiefelSet W ζ m) =
      ∑ i : Fin m,
        (isHermitian_scaledSectorialPencil W ζ θ).eigenvalues₀ (Fin.castLE (by simp [hm]) i) ∧
    ∃ X ∈ ambientStiefelSet W ζ m,
      ∑ j : Fin m, (⟪WithLp.toLp 2 (X.col j),
          (sectorialHermitian W θ).toEuclideanLin (WithLp.toLp 2 (X.col j))⟫_ℂ).re =
        ∑ i : Fin m, (isHermitian_scaledSectorialPencil W ζ θ).eigenvalues₀
          (Fin.castLE (by simp [hm]) i) := by
  have hfun : (fun X : Matrix (Fin n) (Fin m) ℂ ↦
        ∑ j : Fin m, (⟪WithLp.toLp 2 (X.col j),
          (sectorialHermitian W θ).toEuclideanLin (WithLp.toLp 2 (X.col j))⟫_ℂ).re) =
      fun X : Matrix (Fin n) (Fin m) ℂ ↦ ((Xᴴ * sectorialHermitian W θ * X).trace).re :=
    funext fun X ↦ (re_trace_sectorialHermitian_eq_sum_inner W θ X).symm
  rw [hfun]
  simpa only [← re_trace_sectorialHermitian_eq_sum_inner] using
    lemma_three_ambient_kyFan hT hm θ

/-- For `θ ∈ [0, π / 2]` and `IsCoupledWeight W`, `scaledSectorialPencil W ζ θ` is
positive semidefinite. -/
theorem posSemidef_scaledSectorialPencil {n : ℕ} {W : Matrix (Fin n) (Fin n) ℂ}
    (hW : IsCoupledWeight W) (ζ : Fin n → ℝ) {θ : ℝ} (hθ : θ ∈ Icc 0 (Real.pi / 2)) :
    (scaledSectorialPencil W ζ θ).PosSemidef := by
  let Sinv := (CFC.sqrt (connectionMatrix W ζ))⁻¹
  have hSinv_herm : Sinv.IsHermitian :=
    ((Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (connectionMatrix W ζ))).isHermitian).inv
  simpa only [scaledSectorialPencil_def, hSinv_herm.eq] using
    (posSemidef_sectorialHermitian hW hθ).conjTranspose_mul_mul_same Sinv

/-- For `1 ≤ n`, `θ ∈ [0, π / 2]`, `IsCoupledWeight W`, and `(connectionMatrix W ζ).PosDef`, the
smallest sorted eigenvalue of `scaledSectorialPencil W ζ θ` vanishes (`λ_{n - 1}(T(θ)) = 0`) and
every preceding eigenvalue `λ_i(T(θ))` for `i < n - 1` is strictly positive. -/
theorem scaledSectorialPencil_last_eigenvalue_eq_zero {n : ℕ} (hn : 1 ≤ n)
    {W : Matrix (Fin n) (Fin n) ℂ} (hW : IsCoupledWeight W) {ζ : Fin n → ℝ}
    (hT : (connectionMatrix W ζ).PosDef) {θ : ℝ} (hθ : θ ∈ Icc 0 (Real.pi / 2)) :
    (scaledSectorialPencil W ζ θ).PosSemidef ∧
      (isHermitian_scaledSectorialPencil W ζ θ).eigenvalues₀
        ⟨n - 1, by simp [Nat.sub_lt hn zero_lt_one]⟩ = 0 ∧
      ∀ i : Fin n, (i : ℕ) < n - 1 →
        0 < (isHermitian_scaledSectorialPencil W ζ θ).eigenvalues₀ ⟨i.1, by simp⟩ := by
  have hPSD := posSemidef_scaledSectorialPencil hW ζ hθ
  have hrank : (scaledSectorialPencil W ζ θ).rank = n - 1 := by
    rw [Matrix.rank_eq_finrank_range_toEuclideanLin]
    exact finrank_range_scaledSectorialPencil hW hT hθ
  refine ⟨hPSD, hPSD.eigenvalues₀_eq_zero_of_rank_le hrank.le
      ⟨n - 1, by simp [Nat.sub_lt hn zero_lt_one]⟩ (by simp), fun i hi ↦ ?_⟩
  by_contra hnot
  have hle0 := not_lt.mp hnot
  have hzero_ge : ∀ j : Fin (Fintype.card (Fin n)), (i : ℕ) ≤ (j : ℕ) →
      (isHermitian_scaledSectorialPencil W ζ θ).eigenvalues₀ j = 0 := fun j hj ↦ by
    have hant := (isHermitian_scaledSectorialPencil W ζ θ).eigenvalues₀_antitone
      (show (⟨i.1, by simp⟩ : Fin (Fintype.card (Fin n))) ≤ j from hj)
    linarith [hPSD.eigenvalues₀_nonneg j]
  have hcard_lt : (scaledSectorialPencil W ζ θ).rank < n - 1 := by
    rw [(isHermitian_scaledSectorialPencil W ζ θ).rank_eq_card_non_zero_eigenvalues₀]
    let f : {j : Fin (Fintype.card (Fin n)) //
        (isHermitian_scaledSectorialPencil W ζ θ).eigenvalues₀ j ≠ 0} → Fin i.1 :=
      fun j ↦ ⟨j.1.1, lt_of_not_ge fun hge ↦ j.2 (hzero_ge j.1 hge)⟩
    exact (Fintype.card_le_of_injective f fun _ _ h ↦
      Subtype.ext (Fin.ext (by simpa [f] using congrArg Fin.val h))).trans_lt (by simpa using hi)
  omega

private lemma sSup_image_eq_of_le_of_exists {α : Type*} {s : Set α} {f : α → ℝ} {c : ℝ}
    (hle : ∀ x ∈ s, f x ≤ c) {x₀ : α} (hx₀ : x₀ ∈ s) (hfx₀ : f x₀ = c) : sSup (f '' s) = c :=
  le_antisymm (csSup_le ⟨_, x₀, hx₀, rfl⟩ fun _ ⟨x, hx, h⟩ ↦ h ▸ hle x hx)
    (hfx₀ ▸ le_csSup ⟨c, fun _ ⟨x, hx, h⟩ ↦ h ▸ hle x hx⟩ (mem_image_of_mem _ hx₀))

private lemma sInf_image_eq_of_ge_of_exists {α : Type*} {s : Set α} {f : α → ℝ} {c : ℝ}
    (hge : ∀ x ∈ s, c ≤ f x) {x₀ : α} (hx₀ : x₀ ∈ s) (hfx₀ : f x₀ = c) : sInf (f '' s) = c :=
  le_antisymm (hfx₀ ▸ csInf_le ⟨c, fun _ ⟨x, hx, h⟩ ↦ h ▸ hge x hx⟩ (mem_image_of_mem _ hx₀))
    (le_csInf ⟨_, x₀, hx₀, rfl⟩ fun _ ⟨x, hx, h⟩ ↦ h ▸ hge x hx)

/-- Subspace-restricted Ky Fan maximum principle on `coupledStiefelSet W ζ m`. -/
theorem subspace_kyFan_max_eq {n m : ℕ} (hmn : m < n)
    {W : Matrix (Fin n) (Fin n) ℂ} {ζ : Fin n → ℝ} (hT : (connectionMatrix W ζ).PosDef)
    {V : Matrix (Fin n) (Fin (n - 1)) ℂ}
    (hV : V ∈ Matrix.stiefelSet (Fin n) (Fin (n - 1)) ℂ)
    (hrange : LinearMap.range V.toEuclideanLin =
      LinearMap.range (coupledLaplacian W).toEuclideanLin) (θ : ℝ) :
    sSup ((fun X : Matrix (Fin n) (Fin m) ℂ ↦
        ((Xᴴ * sectorialHermitian W θ * X).trace).re) '' coupledStiefelSet W ζ m) =
      2 * subspaceTopEnvelope W ζ V m (Nat.le_sub_one_of_lt hmn) θ ∧
    ∃ X ∈ coupledStiefelSet W ζ m, ((Xᴴ * sectorialHermitian W θ * X).trace).re =
        2 * subspaceTopEnvelope W ζ V m (Nat.le_sub_one_of_lt hmn) θ := by
  let TV := Vᴴ * connectionMatrix W ζ * V
  have hTV := posDef_conjTranspose_mul_connectionMatrix_mul hT hV
  let e := Matrix.subspaceWeightedStiefelHomeomorph (κ := Fin m) (connectionMatrix W ζ) hV hrange
  have hle : m ≤ Fintype.card (Fin (n - 1)) := by simp [Nat.le_sub_one_of_lt hmn]
  obtain ⟨Y₀, hY₀, htrY₀⟩ := hTV.exists_pencil_conjTranspose_mul_eq_one_re_trace_eq_sum_eigenvalues₀
    (Matrix.isHermitian_conjTranspose_mul_mul V (isHermitian_sectorialHermitian W θ)) hle
  let X₀ := (e ⟨Y₀, Matrix.mem_weightedComplexStiefelSet_iff.mpr hY₀⟩).1
  have hsum_eq : 2 * subspaceTopEnvelope W ζ V m (Nat.le_sub_one_of_lt hmn) θ =
      ∑ i : Fin m, (Matrix.isHermitian_inv_cfcSqrt_mul_mul_inv_cfcSqrt
        (Matrix.isHermitian_conjTranspose_mul_mul V (isHermitian_sectorialHermitian W θ))
        TV).eigenvalues₀ (Fin.castLE hle i) := by
    rw [subspaceTopEnvelope_def, ← mul_assoc, mul_one_div_cancel two_ne_zero, one_mul]
    exact Finset.sum_congr rfl fun i _ ↦
      eigenvalues₀_eq_of_eq (subspaceCompressedPencil_def W ζ V θ) _ _ rfl
  have htrX₀ : ((X₀ᴴ * sectorialHermitian W θ * X₀).trace).re =
      2 * subspaceTopEnvelope W ζ V m (Nat.le_sub_one_of_lt hmn) θ := by
    rw [hsum_eq, show X₀ = V * Y₀ from rfl, Matrix.conjTranspose_mul_mul_frame_mul,
      ← RCLike.re_eq_complex_re]; exact htrY₀
  have hX₀_mem : X₀ ∈ coupledStiefelSet W ζ m := (coupledStiefelSet_def W ζ m).symm ▸ (e _).2
  refine ⟨sSup_image_eq_of_le_of_exists (fun X hX ↦ ?_) hX₀_mem htrX₀, X₀, hX₀_mem, htrX₀⟩
  have hX' : X ∈ Matrix.subspaceWeightedStiefelSet
      (LinearMap.range (coupledLaplacian W).toEuclideanLin) (connectionMatrix W ζ) (Fin m) :=
    coupledStiefelSet_def W ζ m ▸ hX
  have hVY : V * (e.symm ⟨X, hX'⟩).1 = X := congrArg Subtype.val (e.right_inv ⟨X, hX'⟩)
  rw [← hVY, Matrix.conjTranspose_mul_mul_frame_mul, hsum_eq, ← RCLike.re_eq_complex_re]
  exact hTV.re_trace_pencil_le_sum_eigenvalues₀
    (Matrix.isHermitian_conjTranspose_mul_mul V (isHermitian_sectorialHermitian W θ)) hle
    (Matrix.mem_weightedComplexStiefelSet_iff.mp (e.symm ⟨X, hX'⟩).2)

/-- Subspace-restricted dual Ky Fan minimum principle on `coupledStiefelSet W ζ m`. -/
theorem subspace_kyFan_min_eq {n m : ℕ} (hmn : m < n)
    {W : Matrix (Fin n) (Fin n) ℂ} {ζ : Fin n → ℝ} (hT : (connectionMatrix W ζ).PosDef)
    {V : Matrix (Fin n) (Fin (n - 1)) ℂ}
    (hV : V ∈ Matrix.stiefelSet (Fin n) (Fin (n - 1)) ℂ)
    (hrange : LinearMap.range V.toEuclideanLin =
      LinearMap.range (coupledLaplacian W).toEuclideanLin) (θ : ℝ) :
    sInf ((fun X : Matrix (Fin n) (Fin m) ℂ ↦
        ((Xᴴ * sectorialHermitian W θ * X).trace).re) '' coupledStiefelSet W ζ m) =
      2 * subspaceBottomEnvelope W ζ V m (Nat.le_sub_one_of_lt hmn) θ ∧
    ∃ X ∈ coupledStiefelSet W ζ m, ((Xᴴ * sectorialHermitian W θ * X).trace).re =
        2 * subspaceBottomEnvelope W ζ V m (Nat.le_sub_one_of_lt hmn) θ := by
  let TV := Vᴴ * connectionMatrix W ζ * V
  have hTV := posDef_conjTranspose_mul_connectionMatrix_mul hT hV
  let e := Matrix.subspaceWeightedStiefelHomeomorph (κ := Fin m) (connectionMatrix W ζ) hV hrange
  have hle : m ≤ Fintype.card (Fin (n - 1)) := by simp [Nat.le_sub_one_of_lt hmn]
  obtain ⟨Y₀, hY₀, htrY₀⟩ :=
    hTV.exists_pencil_conjTranspose_mul_eq_one_re_trace_eq_sum_rev_eigenvalues₀
      (Matrix.isHermitian_conjTranspose_mul_mul V (isHermitian_sectorialHermitian W θ)) hle
  let X₀ := (e ⟨Y₀, Matrix.mem_weightedComplexStiefelSet_iff.mpr hY₀⟩).1
  have hsum_eq : 2 * subspaceBottomEnvelope W ζ V m (Nat.le_sub_one_of_lt hmn) θ =
      ∑ i : Fin m, (Matrix.isHermitian_inv_cfcSqrt_mul_mul_inv_cfcSqrt
        (Matrix.isHermitian_conjTranspose_mul_mul V (isHermitian_sectorialHermitian W θ))
        TV).eigenvalues₀ ((Fin.castLE hle i).rev) := by
    rw [subspaceBottomEnvelope_def, ← mul_assoc, mul_one_div_cancel two_ne_zero, one_mul]
    exact Finset.sum_congr rfl fun i _ ↦
      eigenvalues₀_eq_of_eq (subspaceCompressedPencil_def W ζ V θ) _ _ rfl
  have htrX₀ : ((X₀ᴴ * sectorialHermitian W θ * X₀).trace).re =
      2 * subspaceBottomEnvelope W ζ V m (Nat.le_sub_one_of_lt hmn) θ := by
    rw [hsum_eq, show X₀ = V * Y₀ from rfl, Matrix.conjTranspose_mul_mul_frame_mul,
      ← RCLike.re_eq_complex_re]; exact htrY₀
  have hX₀_mem : X₀ ∈ coupledStiefelSet W ζ m := (coupledStiefelSet_def W ζ m).symm ▸ (e _).2
  refine ⟨sInf_image_eq_of_ge_of_exists (fun X hX ↦ ?_) hX₀_mem htrX₀, X₀, hX₀_mem, htrX₀⟩
  have hX' : X ∈ Matrix.subspaceWeightedStiefelSet
      (LinearMap.range (coupledLaplacian W).toEuclideanLin) (connectionMatrix W ζ) (Fin m) :=
    coupledStiefelSet_def W ζ m ▸ hX
  have hVY : V * (e.symm ⟨X, hX'⟩).1 = X := congrArg Subtype.val (e.right_inv ⟨X, hX'⟩)
  rw [← hVY, Matrix.conjTranspose_mul_mul_frame_mul, hsum_eq, ← RCLike.re_eq_complex_re]
  exact hTV.sum_rev_eigenvalues₀_le_re_trace_pencil
    (Matrix.isHermitian_conjTranspose_mul_mul V (isHermitian_sectorialHermitian W θ)) hle
    (Matrix.mem_weightedComplexStiefelSet_iff.mp (e.symm ⟨X, hX'⟩).2)

end KyFanSection

/-! ### 2. Main Theorem 2: Minimax, Maximax, Uniqueness, and Scalar-Connection Eigenframes -/

section MainTheoremTwo

/-- Exact identification of `Matrix.complexSupport (coupledNumericalRange W ζ m)` with the
top-`m` subspace Ky Fan envelope along any orthonormal frame `V` spanning `R(L)`. -/
theorem subspaceTopEnvelope_eq_complexSupport {n m : ℕ} (hmn : m < n)
    {W : Matrix (Fin n) (Fin n) ℂ} {ζ : Fin n → ℝ} (hT : (connectionMatrix W ζ).PosDef)
    {V : Matrix (Fin n) (Fin (n - 1)) ℂ}
    (hV : V ∈ Matrix.stiefelSet (Fin n) (Fin (n - 1)) ℂ)
    (hrange : LinearMap.range V.toEuclideanLin =
      LinearMap.range (coupledLaplacian W).toEuclideanLin) (θ : ℝ) :
    Matrix.complexSupport (coupledNumericalRange W ζ m) θ =
      subspaceTopEnvelope W ζ V m (Nat.le_sub_one_of_lt hmn) θ := by
  have hsup := Matrix.complexSupport_subspaceWeightedKNumericalRange_eq_half_sum_eigenvalues₀
    (coupledLaplacian W) hT hV hrange (Nat.le_sub_one_of_lt hmn) θ
  rw [← coupledNumericalRange_def] at hsup
  rw [subspaceTopEnvelope_def]
  refine hsup.trans (congrArg ((1 / 2 : ℝ) * ·) <| Finset.sum_congr rfl fun i _ ↦ ?_)
  exact eigenvalues₀_eq_of_eq
    (by rw [subspaceCompressedPencil_def, conjTranspose_mul_sectorialHermitian_mul]) _ _ (by simp)

private lemma norm_coupledTrace_eq_sInf_of_mem_PI {n m : ℕ}
    {W : Matrix (Fin n) (Fin n) ℂ} {ζ : Fin n → ℝ} {X : Matrix (Fin n) (Fin m) ℂ}
    (hX : X ∈ problemPISet W ζ m) :
    ‖coupledTrace W X‖ = sInf (norm '' coupledNumericalRange W ζ m) := by
  obtain ⟨hX_st, hmin⟩ := mem_problemPISet_iff.mp hX
  exact le_antisymm
    (le_csInf ⟨_, coupledTrace W X, mem_coupledNumericalRange_iff.mpr ⟨X, hX_st, rfl⟩, rfl⟩
      fun _ ⟨_, hmem, h⟩ ↦ by
        obtain ⟨Y, hY, rfl⟩ := mem_coupledNumericalRange_iff.mp hmem; exact h ▸ hmin Y hY)
    (csInf_le ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ norm_nonneg _⟩
      ⟨coupledTrace W X, mem_coupledNumericalRange_iff.mpr ⟨X, hX_st, rfl⟩, rfl⟩)

private lemma norm_coupledTrace_eq_sSup_of_mem_PII {n m : ℕ}
    {W : Matrix (Fin n) (Fin n) ℂ} {ζ : Fin n → ℝ} {X : Matrix (Fin n) (Fin m) ℂ}
    (hX : X ∈ problemPIISet W ζ m) :
    ‖coupledTrace W X‖ = sSup (norm '' coupledNumericalRange W ζ m) := by
  obtain ⟨hX_st, hmax⟩ := mem_problemPIISet_iff.mp hX
  exact le_antisymm
    (le_csSup ⟨‖coupledTrace W X‖, fun _ ⟨_, hmem, h⟩ ↦ by
      obtain ⟨Y, hY, rfl⟩ := mem_coupledNumericalRange_iff.mp hmem; exact h ▸ hmax Y hY⟩
      ⟨coupledTrace W X, mem_coupledNumericalRange_iff.mpr ⟨X, hX_st, rfl⟩, rfl⟩)
    (csSup_le ⟨_, coupledTrace W X, mem_coupledNumericalRange_iff.mpr ⟨X, hX_st, rfl⟩, rfl⟩
      fun _ ⟨_, hmem, h⟩ ↦ by
        obtain ⟨Y, hY, rfl⟩ := mem_coupledNumericalRange_iff.mp hmem; exact h ▸ hmax Y hY)

private lemma subspacePencil_eigenvalues₀_eq {n d : ℕ}
    (W : Matrix (Fin n) (Fin n) ℂ) (ζ : Fin n → ℝ) (V : Matrix (Fin n) (Fin d) ℂ)
    (θ : ℝ) {i j : Fin (Fintype.card (Fin d))} (hij : (i : ℕ) = j) :
    (Matrix.isHermitian_inv_cfcSqrt_mul_mul_inv_cfcSqrt
      (Matrix.isHermitian_sectorialPencilHerm (Vᴴ * coupledLaplacian W * V) θ)
      (Vᴴ * connectionMatrix W ζ * V)).eigenvalues₀ i =
      (isHermitian_subspaceCompressedPencil W ζ V θ).eigenvalues₀ j :=
  eigenvalues₀_eq_of_eq
    (by rw [subspaceCompressedPencil_def, conjTranspose_mul_sectorialHermitian_mul]) _ _ hij

private lemma subspaceBottomEnvelope_eq_pencil {n m : ℕ} (hm : m ≤ n - 1)
    (hm' : m ≤ Fintype.card (Fin (n - 1))) (W : Matrix (Fin n) (Fin n) ℂ) (ζ : Fin n → ℝ)
    (V : Matrix (Fin n) (Fin (n - 1)) ℂ) (θ : ℝ) :
    subspaceBottomEnvelope W ζ V m hm θ = (1 / 2 : ℝ) * ∑ i : Fin m,
      (Matrix.isHermitian_inv_cfcSqrt_mul_mul_inv_cfcSqrt
        (Matrix.isHermitian_sectorialPencilHerm (Vᴴ * coupledLaplacian W * V) θ)
        (Vᴴ * connectionMatrix W ζ * V)).eigenvalues₀ ((Fin.castLE hm' i).rev) := by
  rw [subspaceBottomEnvelope_def]
  exact congrArg ((1 / 2 : ℝ) * ·) <| Finset.sum_congr rfl fun _ _ ↦
    (subspacePencil_eigenvalues₀_eq W ζ V θ (by simp)).symm

private lemma subspaceTopEnvelope_eq_pencil {n m : ℕ} (hm : m ≤ n - 1)
    (hm' : m ≤ Fintype.card (Fin (n - 1))) (W : Matrix (Fin n) (Fin n) ℂ) (ζ : Fin n → ℝ)
    (V : Matrix (Fin n) (Fin (n - 1)) ℂ) (θ : ℝ) :
    subspaceTopEnvelope W ζ V m hm θ = (1 / 2 : ℝ) * ∑ i : Fin m,
      (Matrix.isHermitian_inv_cfcSqrt_mul_mul_inv_cfcSqrt
        (Matrix.isHermitian_sectorialPencilHerm (Vᴴ * coupledLaplacian W * V) θ)
        (Vᴴ * connectionMatrix W ζ * V)).eigenvalues₀ (Fin.castLE hm' i) := by
  rw [subspaceTopEnvelope_def]
  exact congrArg ((1 / 2 : ℝ) * ·) <| Finset.sum_congr rfl fun _ _ ↦
    (subspacePencil_eigenvalues₀_eq W ζ V θ (by simp)).symm

private lemma sInf_norm_eq_sSup_subspaceBottomEnvelope {n m : ℕ} (hm : 0 < m) (hmn : m < n)
    {W : Matrix (Fin n) (Fin n) ℂ} (hW : IsCoupledWeight W) {ζ : Fin n → ℝ}
    (hT : (connectionMatrix W ζ).PosDef) {V : Matrix (Fin n) (Fin (n - 1)) ℂ}
    (hV : V ∈ Matrix.stiefelSet (Fin n) (Fin (n - 1)) ℂ)
    (hrange : LinearMap.range V.toEuclideanLin =
      LinearMap.range (coupledLaplacian W).toEuclideanLin) :
    sInf (norm '' coupledNumericalRange W ζ m) =
      sSup ((subspaceBottomEnvelope W ζ V m (Nat.le_sub_one_of_lt hmn)) ''
        Icc 0 (Real.pi / 2)) := by
  have h := Matrix.subspaceWeighted_min_norm_eq_max_kyFan (coupledLaplacian W) hT hV hrange
    (Nat.le_sub_one_of_lt hmn) (fun z hz ↦
      coupledNumericalRange_subset_openFirstQuadrant (ζ := ζ) hW hm z
        ((coupledNumericalRange_def W ζ m).symm ▸ hz))
  rw [← coupledNumericalRange_def] at h
  exact h.trans (congrArg sSup (Set.image_congr fun θ _ ↦
    (subspaceBottomEnvelope_eq_pencil (Nat.le_sub_one_of_lt hmn) _ W ζ V θ).symm))

private lemma sSup_norm_eq_sSup_subspaceTopEnvelope {n m : ℕ} (hm : 0 < m) (hmn : m < n)
    {W : Matrix (Fin n) (Fin n) ℂ} (hW : IsCoupledWeight W) {ζ : Fin n → ℝ}
    (hT : (connectionMatrix W ζ).PosDef) {V : Matrix (Fin n) (Fin (n - 1)) ℂ}
    (hV : V ∈ Matrix.stiefelSet (Fin n) (Fin (n - 1)) ℂ)
    (hrange : LinearMap.range V.toEuclideanLin =
      LinearMap.range (coupledLaplacian W).toEuclideanLin) :
    sSup (norm '' coupledNumericalRange W ζ m) =
      sSup ((subspaceTopEnvelope W ζ V m (Nat.le_sub_one_of_lt hmn)) ''
        Icc 0 (Real.pi / 2)) := by
  have h := Matrix.subspaceWeighted_max_norm_eq_max_kyFan (coupledLaplacian W) hT hV hrange
    (Nat.le_sub_one_of_lt hmn) (fun z hz ↦
      coupledNumericalRange_subset_openFirstQuadrant (ζ := ζ) hW hm z
        ((coupledNumericalRange_def W ζ m).symm ▸ hz))
  rw [← coupledNumericalRange_def] at h
  exact h.trans (congrArg sSup (Set.image_congr fun θ _ ↦
    (subspaceTopEnvelope_eq_pencil (Nat.le_sub_one_of_lt hmn) _ W ζ V θ).symm))

/-- Spectral-gap uniqueness modulo right `unitaryGroup (Fin m) ℂ` for `problemPISet W ζ m`. -/
theorem theorem_two_pi_unique_of_gap {n m : ℕ} (hm : 0 < m) (hmn : m < n) (hmn' : m < n - 1)
    {W : Matrix (Fin n) (Fin n) ℂ} (hW : IsCoupledWeight W) {ζ : Fin n → ℝ}
    (hT : (connectionMatrix W ζ).PosDef) {V : Matrix (Fin n) (Fin (n - 1)) ℂ}
    (hV : V ∈ Matrix.stiefelSet (Fin n) (Fin (n - 1)) ℂ)
    (hrange : LinearMap.range V.toEuclideanLin =
      LinearMap.range (coupledLaplacian W).toEuclideanLin)
    {θ₁ : ℝ} (hθ₁ : θ₁ ∈ Icc 0 (Real.pi / 2))
    (hmax : IsMaxOn (subspaceBottomEnvelope W ζ V m (Nat.le_sub_one_of_lt hmn))
      (Icc 0 (Real.pi / 2)) θ₁)
    (hgap : (isHermitian_subspaceCompressedPencil W ζ V θ₁).eigenvalues₀
        ⟨n - 1 - m, by simp; omega⟩ <
      (isHermitian_subspaceCompressedPencil W ζ V θ₁).eigenvalues₀
        ⟨n - 1 - m - 1, by simp; omega⟩) :
    ∀ X₁ ∈ problemPISet W ζ m, ∀ X₂ ∈ problemPISet W ζ m,
      ∃ Q ∈ Matrix.unitaryGroup (Fin m) ℂ, X₂ = X₁ * Q := by
  intro X₁ hX₁ X₂ hX₂
  have hmax' : IsMaxOn (fun θ ↦ (1 / 2 : ℝ) * ∑ i : Fin m,
      (Matrix.isHermitian_inv_cfcSqrt_mul_mul_inv_cfcSqrt
        (Matrix.isHermitian_sectorialPencilHerm (Vᴴ * coupledLaplacian W * V) θ)
        (Vᴴ * connectionMatrix W ζ * V)).eigenvalues₀
        ((Fin.castLE (by simp; omega) i).rev)) (Icc 0 (Real.pi / 2)) θ₁ := fun θ hθ ↦ by
    change (1 / 2 : ℝ) * ∑ i : Fin m, _ ≤ (1 / 2 : ℝ) * ∑ i : Fin m, _
    rw [← subspaceBottomEnvelope_eq_pencil (Nat.le_sub_one_of_lt hmn) (by simp; omega) W ζ V θ,
      ← subspaceBottomEnvelope_eq_pencil (Nat.le_sub_one_of_lt hmn) (by simp; omega) W ζ V θ₁]
    exact hmax hθ
  rw [← subspacePencil_eigenvalues₀_eq W ζ V θ₁
        (i := ⟨Fintype.card (Fin (n - 1)) - m, by simp; omega⟩)
        (j := ⟨n - 1 - m, by simp; omega⟩) (by simp),
      ← subspacePencil_eigenvalues₀_eq W ζ V θ₁
        (i := ⟨Fintype.card (Fin (n - 1)) - m - 1, by simp; omega⟩)
        (j := ⟨n - 1 - m - 1, by simp; omega⟩) (by simp)] at hgap
  exact Matrix.exists_unitaryGroup_mul_eq_of_subspaceWeighted_min_norm (coupledLaplacian W) hT hV
    hrange hmn' (fun z hz ↦ coupledNumericalRange_subset_openFirstQuadrant (ζ := ζ) hW hm z
      ((coupledNumericalRange_def W ζ m).symm ▸ hz)) hθ₁ hmax' hm hgap
    (coupledStiefelSet_def W ζ m ▸ (mem_problemPISet_iff.mp hX₁).1)
    (coupledStiefelSet_def W ζ m ▸ (mem_problemPISet_iff.mp hX₂).1)
    (by rw [← coupledTrace_def, ← coupledNumericalRange_def]
        exact norm_coupledTrace_eq_sInf_of_mem_PI hX₁)
    (by rw [← coupledTrace_def, ← coupledNumericalRange_def]
        exact norm_coupledTrace_eq_sInf_of_mem_PI hX₂)

/-- Spectral-gap uniqueness modulo right `unitaryGroup (Fin m) ℂ` for `problemPIISet W ζ m` at a
fixed optimal angle `θ₂`. -/
theorem theorem_two_pii_unique_of_gap {n m : ℕ} (hm : 0 < m) (hmn : m < n) (hmn' : m < n - 1)
    {W : Matrix (Fin n) (Fin n) ℂ} (hW : IsCoupledWeight W) {ζ : Fin n → ℝ}
    (hT : (connectionMatrix W ζ).PosDef) {V : Matrix (Fin n) (Fin (n - 1)) ℂ}
    (hV : V ∈ Matrix.stiefelSet (Fin n) (Fin (n - 1)) ℂ)
    (hrange : LinearMap.range V.toEuclideanLin =
      LinearMap.range (coupledLaplacian W).toEuclideanLin)
    {θ₂ : ℝ} (hθ₂ : θ₂ ∈ Icc 0 (Real.pi / 2))
    (hmax : IsMaxOn (subspaceTopEnvelope W ζ V m (Nat.le_sub_one_of_lt hmn))
      (Icc 0 (Real.pi / 2)) θ₂)
    (hgap : (isHermitian_subspaceCompressedPencil W ζ V θ₂).eigenvalues₀ ⟨m, by simp [hmn']⟩ <
      (isHermitian_subspaceCompressedPencil W ζ V θ₂).eigenvalues₀ ⟨m - 1, by simp; omega⟩) :
    ∀ X₁ ∈ problemPIISet W ζ m, ∀ X₂ ∈ problemPIISet W ζ m,
      Complex.arg (coupledTrace W X₁) = θ₂ → Complex.arg (coupledTrace W X₂) = θ₂ →
      ∃ Q ∈ Matrix.unitaryGroup (Fin m) ℂ, X₂ = X₁ * Q := by
  intro X₁ hX₁ X₂ hX₂ harg₁ harg₂
  have hmax' : IsMaxOn (fun θ ↦ (1 / 2 : ℝ) * ∑ i : Fin m,
      (Matrix.isHermitian_inv_cfcSqrt_mul_mul_inv_cfcSqrt
        (Matrix.isHermitian_sectorialPencilHerm (Vᴴ * coupledLaplacian W * V) θ)
        (Vᴴ * connectionMatrix W ζ * V)).eigenvalues₀
        (Fin.castLE (by simp; omega) i)) (Icc 0 (Real.pi / 2)) θ₂ := fun θ hθ ↦ by
    change (1 / 2 : ℝ) * ∑ i : Fin m, _ ≤ (1 / 2 : ℝ) * ∑ i : Fin m, _
    rw [← subspaceTopEnvelope_eq_pencil (Nat.le_sub_one_of_lt hmn) (by simp; omega) W ζ V θ,
      ← subspaceTopEnvelope_eq_pencil (Nat.le_sub_one_of_lt hmn) (by simp; omega) W ζ V θ₂]
    exact hmax hθ
  rw [← subspacePencil_eigenvalues₀_eq W ζ V θ₂
        (i := ⟨m, by simp [hmn']⟩) (j := ⟨m, by simp [hmn']⟩) rfl,
      ← subspacePencil_eigenvalues₀_eq W ζ V θ₂
        (i := ⟨m - 1, by simp; omega⟩) (j := ⟨m - 1, by simp; omega⟩) rfl] at hgap
  exact Matrix.exists_unitaryGroup_mul_eq_of_subspaceWeighted_max_norm (coupledLaplacian W) hT hV
    hrange hmn' (fun z hz ↦ coupledNumericalRange_subset_openFirstQuadrant (ζ := ζ) hW hm z
      ((coupledNumericalRange_def W ζ m).symm ▸ hz)) hθ₂ hmax' hm hgap
    (coupledStiefelSet_def W ζ m ▸ (mem_problemPIISet_iff.mp hX₁).1)
    (coupledStiefelSet_def W ζ m ▸ (mem_problemPIISet_iff.mp hX₂).1)
    (by rw [← coupledTrace_def, ← coupledNumericalRange_def]
        exact norm_coupledTrace_eq_sSup_of_mem_PII hX₁)
    (by rw [← coupledTrace_def, ← coupledNumericalRange_def]
        exact norm_coupledTrace_eq_sSup_of_mem_PII hX₂)
    (by rw [← coupledTrace_def]; exact harg₁)
    (by rw [← coupledTrace_def]; exact harg₂)

/-- Repaired Main Theorem 2: existence of extrema, exact minimax and maximax modulus
characterizations over `[0, π / 2]`, unique minimum-norm point `z₀` and optimal interior angle
`θ₁ = arg z₀ ∈ (0, π / 2)`, and spectral-gap uniqueness modulo `unitaryGroup (Fin m) ℂ`. -/
theorem theorem_two_repaired {n m : ℕ} (hm : 0 < m) (hmn : m < n)
    {W : Matrix (Fin n) (Fin n) ℂ} (hW : IsCoupledWeight W) {ζ : Fin n → ℝ}
    (hT : (connectionMatrix W ζ).PosDef) {V : Matrix (Fin n) (Fin (n - 1)) ℂ}
    (hV : V ∈ Matrix.stiefelSet (Fin n) (Fin (n - 1)) ℂ)
    (hrange : LinearMap.range V.toEuclideanLin =
      LinearMap.range (coupledLaplacian W).toEuclideanLin) :
    let K := coupledNumericalRange W ζ m
    let f₁ := subspaceBottomEnvelope W ζ V m (Nat.le_sub_one_of_lt hmn)
    let f₂ := subspaceTopEnvelope W ζ V m (Nat.le_sub_one_of_lt hmn)
    (problemPISet W ζ m).Nonempty ∧ (problemPIISet W ζ m).Nonempty ∧
      sInf (norm '' K) = sSup (f₁ '' Icc 0 (Real.pi / 2)) ∧
      sSup (norm '' K) = sSup (f₂ '' Icc 0 (Real.pi / 2)) ∧
      (∀ X₀ ∈ problemPISet W ζ m, ‖coupledTrace W X₀‖ = sSup (f₁ '' Icc 0 (Real.pi / 2))) ∧
      (∀ X₀ ∈ problemPIISet W ζ m, ‖coupledTrace W X₀‖ = sSup (f₂ '' Icc 0 (Real.pi / 2))) ∧
      (∃! z₀ ∈ K, ‖z₀‖ = sInf (norm '' K)) ∧
      (∃! θ₁ ∈ Icc 0 (Real.pi / 2), IsMaxOn f₁ (Icc 0 (Real.pi / 2)) θ₁) ∧
      (∀ z₀ ∈ K, ‖z₀‖ = sInf (norm '' K) →
        Complex.arg z₀ ∈ Ioo 0 (Real.pi / 2) ∧
          IsMaxOn f₁ (Icc 0 (Real.pi / 2)) (Complex.arg z₀)) ∧
      (∀ (hmn' : m < n - 1) (θ₁ : ℝ), θ₁ ∈ Icc 0 (Real.pi / 2) →
        IsMaxOn f₁ (Icc 0 (Real.pi / 2)) θ₁ →
        (isHermitian_subspaceCompressedPencil W ζ V θ₁).eigenvalues₀
            ⟨n - 1 - m, by simp; omega⟩ <
          (isHermitian_subspaceCompressedPencil W ζ V θ₁).eigenvalues₀
            ⟨n - 1 - m - 1, by simp; omega⟩ →
        ∀ X₁ ∈ problemPISet W ζ m, ∀ X₂ ∈ problemPISet W ζ m,
          ∃ Q ∈ Matrix.unitaryGroup (Fin m) ℂ, X₂ = X₁ * Q) ∧
      (∀ (hmn' : m < n - 1) (θ₂ : ℝ), θ₂ ∈ Icc 0 (Real.pi / 2) →
        IsMaxOn f₂ (Icc 0 (Real.pi / 2)) θ₂ →
        (isHermitian_subspaceCompressedPencil W ζ V θ₂).eigenvalues₀ ⟨m, by simp [hmn']⟩ <
          (isHermitian_subspaceCompressedPencil W ζ V θ₂).eigenvalues₀ ⟨m - 1, by simp; omega⟩ →
        ∀ X₁ ∈ problemPIISet W ζ m, ∀ X₂ ∈ problemPIISet W ζ m,
          Complex.arg (coupledTrace W X₁) = θ₂ → Complex.arg (coupledTrace W X₂) = θ₂ →
          ∃ Q ∈ Matrix.unitaryGroup (Fin m) ℂ, X₂ = X₁ * Q) := by
  intro K f₁ f₂
  have hn : 1 ≤ n := by omega
  have hKne : K.Nonempty :=
    (nonempty_coupledNumericalRange_iff hW hT).mpr (Nat.le_sub_one_of_lt hmn)
  have hKc : IsCompact K := isCompact_coupledNumericalRange hT
  have hKpos := coupledNumericalRange_subset_openFirstQuadrant (ζ := ζ) hW hm
  have hconv : Convex ℝ K := convex_coupledNumericalRange hT
  have hanti_eq := (subspace_antiSupport_strictConcave_unique_max hm hmn hW hT hV hrange).2.2.2
  have hmin_eq := sInf_norm_eq_sSup_subspaceBottomEnvelope hm hmn hW hT hV hrange
  have hmax_eq := sSup_norm_eq_sSup_subspaceTopEnvelope hm hmn hW hT hV hrange
  refine ⟨exists_mem_problemPISet hn hmn hW hT, exists_mem_problemPIISet hn hmn hW hT,
    hmin_eq, hmax_eq,
    fun X₀ hX₀ ↦ (norm_coupledTrace_eq_sInf_of_mem_PI hX₀).trans hmin_eq,
    fun X₀ hX₀ ↦ (norm_coupledTrace_eq_sSup_of_mem_PII hX₀).trans hmax_eq,
    Matrix.existsUnique_min_norm_of_convex hconv hKne hKc, ?_, ?_, ?_, ?_⟩
  · obtain ⟨θ₁, ⟨hθ₁, hmax₁⟩, huniq⟩ :=
      (subspace_antiSupport_strictConcave_unique_max hm hmn hW hT hV hrange).2.1
    refine ⟨θ₁, ⟨hθ₁, fun θ hθ ↦ ?_⟩, fun θ' ⟨hθ', hmax'⟩ ↦ huniq θ' ⟨hθ', fun θ hθ ↦ ?_⟩⟩
    · change f₁ θ ≤ f₁ θ₁; dsimp only [f₁]; rw [← hanti_eq θ, ← hanti_eq θ₁]; exact hmax₁ hθ
    · change Matrix.complexAntiSupport K θ ≤ Matrix.complexAntiSupport K θ'
      rw [hanti_eq θ, hanti_eq θ']; exact hmax' hθ
  · intro z₀ hz₀ hnorm_z₀
    obtain ⟨hθ_Ioo, _, hmax_anti⟩ :=
      Matrix.isMaxOn_complexAntiSupport_of_min_norm hconv hKne hKc hKpos hz₀ hnorm_z₀
    refine ⟨hθ_Ioo, fun θ hθ ↦ ?_⟩
    change f₁ θ ≤ f₁ (Complex.arg z₀); dsimp only [f₁]
    rw [← hanti_eq θ, ← hanti_eq (Complex.arg z₀)]; exact hmax_anti hθ
  · exact fun hmn' _ hθ₁ hmax₁ hgap X₁ hX₁ X₂ hX₂ ↦
      theorem_two_pi_unique_of_gap hm hmn hmn' hW hT hV hrange hθ₁ hmax₁ hgap X₁ hX₁ X₂ hX₂
  · exact fun hmn' _ hθ₂ hmax₂ hgap X₁ hX₁ X₂ hX₂ harg₁ harg₂ ↦
      theorem_two_pii_unique_of_gap hm hmn hmn' hW hT hV hrange hθ₂ hmax₂ hgap X₁ hX₁ X₂ hX₂
        harg₁ harg₂

private lemma cfcSqrt_smul_one {d : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    CFC.sqrt ((c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) = (Real.sqrt c : ℂ) • 1 := by
  let B : Matrix (Fin d) (Fin d) ℂ := (Real.sqrt c : ℂ) • 1
  refine CFC.sqrt_unique (by
      rw [show B * B = ((Real.sqrt c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) *
          ((Real.sqrt c : ℂ) • 1) from rfl,
        Matrix.smul_mul, Matrix.one_mul, smul_smul, ← Complex.ofReal_mul, Real.mul_self_sqrt hc])
    (Matrix.nonneg_iff_posSemidef.mpr <| Matrix.posSemidef_iff_dotProduct_mulVec.mpr
      ⟨by ext i j; by_cases hij : i = j <;> simp [Matrix.conjTranspose_apply, hij, eq_comm],
        fun x ↦ (show star x ⬝ᵥ (B *ᵥ x) =
          ((Real.sqrt c * ∑ i : Fin d, Complex.normSq (x i) : ℝ) : ℂ) by
          simp only [B, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, Complex.ofReal_mul,
            Complex.ofReal_sum]
          congr 1; simp [dotProduct, RCLike.star_def, Complex.conj_mul', Complex.normSq_eq_norm_sq])
          ▸ Complex.zero_le_real.2 (mul_nonneg (Real.sqrt_nonneg c)
            (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _))⟩)

private lemma inv_smul_one {d : ℕ} {r : ℝ} (hr : 0 < r) :
    ((r : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))⁻¹ = ((r⁻¹ : ℝ) : ℂ) • 1 :=
  Matrix.inv_eq_right_inv <| by
    rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hr.ne',
      Complex.ofReal_one, one_smul]

private lemma pos_of_posDef_eq_smul_one {n : ℕ} (hn : 0 < n) {T : Matrix (Fin n) (Fin n) ℂ}
    (hT : T.PosDef) {c : ℝ} (hc : T = (c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) : 0 < c := by
  let e₀ : Fin n → ℂ := Pi.single ⟨0, hn⟩ (1 : ℂ)
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hT).2
    (x := e₀) (Function.ne_iff.mpr ⟨⟨0, hn⟩, by simp [e₀]⟩)
  have hdot : star e₀ ⬝ᵥ e₀ = 1 := by simp [e₀, dotProduct, Pi.single_apply]
  rw [hc, Matrix.smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, hdot, mul_one] at hpos
  exact Complex.zero_lt_real.1 hpos

private lemma scaledSectorialPencil_of_scalar {n : ℕ} {W : Matrix (Fin n) (Fin n) ℂ}
    {ζ : Fin n → ℝ} {c : ℝ} (hcpos : 0 < c)
    (hc : connectionMatrix W ζ = (c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) (θ : ℝ) :
    scaledSectorialPencil W ζ θ = ((c⁻¹ : ℝ) : ℂ) • sectorialHermitian W θ := by
  rw [scaledSectorialPencil_def, hc, cfcSqrt_smul_one hcpos.le,
    inv_smul_one (Real.sqrt_pos.mpr hcpos), smul_mul_assoc, Matrix.one_mul, mul_smul_comm,
    Matrix.mul_one, smul_smul, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hcpos.le]

private lemma subspaceCompressedPencil_of_scalar {n d : ℕ} {W : Matrix (Fin n) (Fin n) ℂ}
    {ζ : Fin n → ℝ} {c : ℝ} (hcpos : 0 < c)
    (hc : connectionMatrix W ζ = (c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))
    {V : Matrix (Fin n) (Fin d) ℂ} (hV : V ∈ Matrix.stiefelSet (Fin n) (Fin d) ℂ)
    (θ : ℝ) : subspaceCompressedPencil W ζ V θ = Vᴴ * scaledSectorialPencil W ζ θ * V := by
  have hVc : Vᴴ * connectionMatrix W ζ * V = (c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    rw [hc, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mem_stiefelSet_iff.mp hV]
  rw [subspaceCompressedPencil_def, hVc, cfcSqrt_smul_one hcpos.le,
    inv_smul_one (Real.sqrt_pos.mpr hcpos), smul_mul_assoc, Matrix.one_mul, mul_smul_comm,
    Matrix.mul_one, smul_smul, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hcpos.le,
    scaledSectorialPencil_of_scalar hcpos hc, Matrix.mul_smul, Matrix.smul_mul]

private lemma proj_mul_sectorialHermitian_eq {n d : ℕ} {W : Matrix (Fin n) (Fin n) ℂ}
    (hW : IsCoupledWeight W) {V : Matrix (Fin n) (Fin d) ℂ}
    (hV : V ∈ Matrix.stiefelSet (Fin n) (Fin d) ℂ)
    (hrange : LinearMap.range V.toEuclideanLin =
      LinearMap.range (coupledLaplacian W).toEuclideanLin) (θ : ℝ) :
    (V * Vᴴ) * sectorialHermitian W θ = sectorialHermitian W θ := by
  refine frame_proj_mul_eq_self_of_col_mem_range hV hrange fun j ↦ ?_
  let S := LinearMap.range (coupledLaplacian W).toEuclideanLin
  rw [show WithLp.toLp 2 ((sectorialHermitian W θ).col j) =
      Complex.exp (-(θ : ℂ) * Complex.I) •
        (coupledLaplacian W).toEuclideanLin (WithLp.toLp 2 (Pi.single j 1)) +
      Complex.exp ((θ : ℂ) * Complex.I) •
        (coupledLaplacian W)ᴴ.toEuclideanLin (WithLp.toLp 2 (Pi.single j 1)) by
    ext i; simp [sectorialHermitian_apply, Matrix.mulVec, dotProduct, Pi.single_apply]]
  exact S.add_mem (S.smul_mem _ ⟨_, rfl⟩)
    (S.smul_mem _ (coupledLaplacian_conjTranspose_mapsTo_range hW _))

private lemma hermitian_trace_re_eq_sum {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) : A.trace.re = ∑ j : Fin (Fintype.card (Fin d)), hA.eigenvalues₀ j := by
  have ht := congrArg Complex.re hA.trace_eq_sum_eigenvalues
  rw [Complex.re_sum,
    ← (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))).sum_comp] at ht
  exact ht.trans (Finset.sum_congr rfl fun j _ ↦ by
    rw [hA.eigenvalues_apply_equivOfCardEq j]; rfl)

private lemma eigenvalues₀_subspaceCompressedPencil_eq_scaledSectorialPencil_of_scalar
    {n : ℕ} (hn : 1 ≤ n) {W : Matrix (Fin n) (Fin n) ℂ} (hW : IsCoupledWeight W)
    {ζ : Fin n → ℝ} (hT : (connectionMatrix W ζ).PosDef) {c : ℝ}
    (hc : connectionMatrix W ζ = (c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))
    {V : Matrix (Fin n) (Fin (n - 1)) ℂ}
    (hV : V ∈ Matrix.stiefelSet (Fin n) (Fin (n - 1)) ℂ)
    (hrange : LinearMap.range V.toEuclideanLin =
      LinearMap.range (coupledLaplacian W).toEuclideanLin)
    {θ : ℝ} (hθ : θ ∈ Icc 0 (Real.pi / 2)) (i : Fin (n - 1)) :
    (isHermitian_subspaceCompressedPencil W ζ V θ).eigenvalues₀ ⟨i.1, by simp⟩ =
      (isHermitian_scaledSectorialPencil W ζ θ).eigenvalues₀
        ⟨i.1, by simp only [Fintype.card_fin]; omega⟩ := by
  have hcpos := pos_of_posDef_eq_smul_one hn hT hc
  have hTV := subspaceCompressedPencil_of_scalar hcpos hc hV θ
  let hMV := isHermitian_subspaceCompressedPencil W ζ V θ
  let hM := isHermitian_scaledSectorialPencil W ζ θ
  have hn1 : Fintype.card (Fin (n - 1)) ≤ Fintype.card (Fin n) := by
    simp only [Fintype.card_fin]; omega
  let ιL : EuclideanSpace ℂ (Fin (n - 1)) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n) :=
    LinearMap.isometryOfInner V.toEuclideanLin fun x y ↦ by
      rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
      change ⟪x, (Vᴴ.toEuclideanLin ∘ₗ V.toEuclideanLin) y⟫_ℂ = ⟪x, y⟫_ℂ
      rw [Matrix.toEuclideanLin, Matrix.toEuclideanLin, ← Matrix.toLpLin_mul_same,
        Matrix.mem_stiefelSet_iff.mp hV, Matrix.toLpLin_one, LinearMap.id_apply]
  have hle : ∀ j : Fin (Fintype.card (Fin (n - 1))),
      hMV.eigenvalues₀ j ≤ hM.eigenvalues₀ (Fin.castLE hn1 j) := fun j ↦ by
    refine LinearMap.IsSymmetric.eigenvalues_le_eigenvalues_of_isometry
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM) (Matrix.isSymmetric_toEuclideanLin_iff.mpr hMV)
      finrank_euclideanSpace finrank_euclideanSpace ιL (fun x ↦ ?_) hn1 j
    change ⟪(subspaceCompressedPencil W ζ V θ).toEuclideanLin x, x⟫_ℂ =
      ⟪(scaledSectorialPencil W ζ θ).toEuclideanLin (V.toEuclideanLin x), V.toEuclideanLin x⟫_ℂ
    rw [hTV, ← inner_conj_symm, ← Matrix.inner_toEuclideanLin_toEuclideanLin, inner_conj_symm]
  have htr_eq : (subspaceCompressedPencil W ζ V θ).trace = (scaledSectorialPencil W ζ θ).trace := by
    have h1 := congrArg Matrix.conjTranspose (proj_mul_sectorialHermitian_eq hW hV hrange θ)
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      (isHermitian_sectorialHermitian W θ).eq] at h1
    rw [hTV, Matrix.mul_assoc Vᴴ, Matrix.trace_mul_comm Vᴴ, Matrix.mul_assoc _ V Vᴴ,
      scaledSectorialPencil_of_scalar hcpos hc, Matrix.smul_mul, h1]
  have hsum_n : ∑ j : Fin (Fintype.card (Fin (n - 1))),
      hM.eigenvalues₀ (Fin.castLE hn1 j) = ((scaledSectorialPencil W ζ θ).trace).re := by
    let f : Fin ((n - 1) + 1) → ℝ :=
      fun k ↦ hM.eigenvalues₀ ⟨k.1, by simp only [Fintype.card_fin]; omega⟩
    have hsplit := Fin.sum_univ_castSucc f
    rw [show f (Fin.last (n - 1)) = 0 from
      (scaledSectorialPencil_last_eigenvalue_eq_zero hn hW hT hθ).2.1, add_zero] at hsplit
    calc ∑ j : Fin (Fintype.card (Fin (n - 1))), hM.eigenvalues₀ (Fin.castLE hn1 j)
        = ∑ k : Fin (n - 1), f k.castSucc :=
          Fintype.sum_equiv (Fin.castOrderIso (Fintype.card_fin (n - 1))).toEquiv _ _ fun _ ↦ rfl
      _ = ∑ k : Fin ((n - 1) + 1), f k := hsplit.symm
      _ = ∑ j : Fin (Fintype.card (Fin n)), hM.eigenvalues₀ j :=
          Fintype.sum_equiv (Fin.castOrderIso (by simp [Nat.sub_add_cancel hn])).toEquiv _ _
            fun _ ↦ rfl
      _ = ((scaledSectorialPencil W ζ θ).trace).re := (hermitian_trace_re_eq_sum hM).symm
  have hsum_diff : ∑ j : Fin (Fintype.card (Fin (n - 1))),
      (hM.eigenvalues₀ (Fin.castLE hn1 j) - hMV.eigenvalues₀ j) = 0 := by
    rw [Finset.sum_sub_distrib, hsum_n, ← hermitian_trace_re_eq_sum hMV, htr_eq, sub_self]
  exact (sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
    sub_nonneg.mpr (hle j)).mp hsum_diff ⟨i.1, by simp⟩ (Finset.mem_univ _))).symm

private lemma exists_unitary_mul_col_eigenvector_of_mul_eq {d m : ℕ}
    {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.IsHermitian) {U : Matrix (Fin d) (Fin m) ℂ}
    (hMU : M * U = U * (Uᴴ * M * U)) :
    ∃ Q ∈ Matrix.unitaryGroup (Fin m) ℂ, ∀ j : Fin m, M *ᵥ (U * Q).col j =
      ((Matrix.isHermitian_conjTranspose_mul_mul U hM).eigenvalues₀
        (Fin.cast (Fintype.card_fin m).symm j) : ℂ) • (U * Q).col j := by
  let H := Uᴴ * M * U; have hH := Matrix.isHermitian_conjTranspose_mul_mul U hM
  let e : Fin m ≃ Fin m := (Fin.castOrderIso (Fintype.card_fin m).symm).toEquiv.trans
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m))))
  let Q : Matrix (Fin m) (Fin m) ℂ :=
    (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ).submatrix id e
  refine ⟨Q, (Matrix.mem_unitaryGroup_iff').mpr ?_, fun j ↦ ?_⟩
  · have hQ₀ : (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ)ᴴ *
        (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ) = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
    rw [Matrix.star_eq_conjTranspose, show Qᴴ * Q =
        ((hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ)ᴴ *
          (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ)).submatrix e e by
        ext a b; simp [Q, Matrix.mul_apply, Matrix.submatrix_apply],
      hQ₀, Matrix.submatrix_one _ e.injective]
  · have hcol : Q.col j = ⇑(hH.eigenvectorBasis (e j)) := by ext r; simp [Q, Matrix.col_apply]
    have hHQ : H *ᵥ Q.col j =
        (hH.eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm j) : ℂ) • Q.col j := by
      rw [hcol, hH.mulVec_eigenvectorBasis (e j), RCLike.real_smul_eq_coe_smul (K := ℂ),
        show e j = Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))
          (Fin.cast (Fintype.card_fin m).symm j) from rfl, hH.eigenvalues_apply_equivOfCardEq]; rfl
    rw [show (U * Q).col j = U *ᵥ Q.col j by
        ext a; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct],
      mulVec_mulVec, hMU, ← mulVec_mulVec, hHQ, mulVec_smul]

private lemma coupledStiefel_mul_unitary {n m : ℕ} {W : Matrix (Fin n) (Fin n) ℂ}
    {ζ : Fin n → ℝ} {X : Matrix (Fin n) (Fin m) ℂ} {Q : Matrix (Fin m) (Fin m) ℂ}
    (hX : X ∈ coupledStiefelSet W ζ m) (hQ : Q ∈ Matrix.unitaryGroup (Fin m) ℂ) :
    X * Q ∈ coupledStiefelSet W ζ m ∧ coupledTrace W (X * Q) = coupledTrace W X := by
  have hQQ : Qᴴ * Q = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hQ
  have hQQ' : Q * Qᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hQ
  refine ⟨mem_coupledStiefelSet_iff.mpr
      ⟨mul_right_col_mem_range _ (mem_coupledStiefelSet_iff.mp hX).1 Q, ?_⟩, ?_⟩
  · calc (X * Q)ᴴ * connectionMatrix W ζ * (X * Q) = Qᴴ * (Xᴴ * connectionMatrix W ζ * X) * Q := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [(mem_coupledStiefelSet_iff.mp hX).2, Matrix.mul_one, hQQ]
  · rw [coupledTrace_def]
    calc ((X * Q)ᴴ * coupledLaplacian W * (X * Q)).trace
        = (Qᴴ * ((Xᴴ * coupledLaplacian W * X) * Q)).trace := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = ((Xᴴ * coupledLaplacian W * X) * (Q * Qᴴ)).trace := by
          rw [Matrix.trace_mul_comm Qᴴ, Matrix.mul_assoc]
      _ = coupledTrace W X := by rw [hQQ', Matrix.mul_one, ← coupledTrace_def]

private lemma eigenvalues₀_neg_eq {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.IsHermitian)
    (j : Fin (Fintype.card (Fin d))) : hM.neg.eigenvalues₀ j = -hM.eigenvalues₀ j.rev := by
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM
  let w := (hT.eigenvectorBasis finrank_euclideanSpace).reindex Fin.revPerm
  have hw : ∀ r, (-M).toEuclideanLin (w r) = ((-hM.eigenvalues₀ r.rev : ℝ) : ℂ) • w r :=
    fun r ↦ by
      simp only [w, OrthonormalBasis.reindex_apply, Fin.revPerm_symm, Fin.revPerm_apply, map_neg,
        LinearMap.neg_apply, hT.apply_eigenvectorBasis finrank_euclideanSpace r.rev,
        Matrix.IsHermitian.eigenvalues₀, Complex.ofReal_neg, neg_smul]; rfl
  exact congrFun (LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM.neg) finrank_euclideanSpace w
    (fun _ _ hrs ↦ neg_le_neg (hM.eigenvalues₀_antitone (Fin.rev_le_rev.mpr hrs))) hw) j

private lemma re_exp_neg_arg_mul (z : ℂ) :
    (Complex.exp (-(Complex.arg z : ℂ) * Complex.I) * z).re = ‖z‖ := by
  rw [Matrix.re_exp_neg_mul_I_mul]
  calc z.re * Real.cos (Complex.arg z) + z.im * Real.sin (Complex.arg z)
      = ‖z‖ * (Real.cos (Complex.arg z) ^ 2 + Real.sin (Complex.arg z) ^ 2) := by
        rw [← Complex.norm_mul_cos_arg z, ← Complex.norm_mul_sin_arg z]; ring
    _ = ‖z‖ := by rw [Real.cos_sq_add_sin_sq, mul_one]

/-- Scalar-connection specialization (`T_ζ = c I`, `c > 0`): along any orthonormal frame `V`
spanning `R(L)`, the spectrum of `subspaceCompressedPencil W ζ V θ` on `[0, π / 2]` matches the
positive spectrum of `scaledSectorialPencil W ζ θ`, and every minimizer `X₁ ∈ problemPISet`
(resp. maximizer `X₂ ∈ problemPIISet`) rotates via `unitaryGroup (Fin m) ℂ` into a `T_ζ`-orthonormal
generalized eigenframe corresponding to the `m` smallest positive (resp. `m` largest) eigenvalues
of `scaledSectorialPencil W ζ θ`. -/
theorem theorem_two_scalar_connection {n m : ℕ} (hm : 0 < m) (hmn : m < n)
    {W : Matrix (Fin n) (Fin n) ℂ} (hW : IsCoupledWeight W) {ζ : Fin n → ℝ}
    (hT : (connectionMatrix W ζ).PosDef) {c : ℝ}
    (hc : connectionMatrix W ζ = (c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) :
    (∀ V ∈ Matrix.stiefelSet (Fin n) (Fin (n - 1)) ℂ,
      LinearMap.range V.toEuclideanLin = LinearMap.range (coupledLaplacian W).toEuclideanLin →
      ∀ θ ∈ Icc 0 (Real.pi / 2), ∀ i : Fin (n - 1),
        (isHermitian_subspaceCompressedPencil W ζ V θ).eigenvalues₀ ⟨i.1, by simp⟩ =
          (isHermitian_scaledSectorialPencil W ζ θ).eigenvalues₀ ⟨i.1, by simp; omega⟩) ∧
      (∀ X₁ ∈ problemPISet W ζ m, let θ₁ := Complex.arg (coupledTrace W X₁)
        θ₁ ∈ Ioo 0 (Real.pi / 2) ∧ ‖coupledTrace W X₁‖ = (1 / 2 : ℝ) * ∑ j : Fin m,
          (isHermitian_scaledSectorialPencil W ζ θ₁).eigenvalues₀
            ⟨n - 1 - m + j.1, by simp; omega⟩ ∧
        ∃ Q₁ ∈ Matrix.unitaryGroup (Fin m) ℂ, X₁ * Q₁ ∈ problemPISet W ζ m ∧
          ∀ j : Fin m, sectorialHermitian W θ₁ *ᵥ (X₁ * Q₁).col j =
            ((isHermitian_scaledSectorialPencil W ζ θ₁).eigenvalues₀
              ⟨n - 1 - m + j.1, by simp; omega⟩ : ℂ) • (connectionMatrix W ζ *ᵥ (X₁ * Q₁).col j)) ∧
      (∀ X₂ ∈ problemPIISet W ζ m, let θ₂ := Complex.arg (coupledTrace W X₂)
        θ₂ ∈ Ioo 0 (Real.pi / 2) ∧ ‖coupledTrace W X₂‖ = (1 / 2 : ℝ) * ∑ j : Fin m,
          (isHermitian_scaledSectorialPencil W ζ θ₂).eigenvalues₀ ⟨j.1, by simp; omega⟩ ∧
        ∃ Q₂ ∈ Matrix.unitaryGroup (Fin m) ℂ, X₂ * Q₂ ∈ problemPIISet W ζ m ∧
          ∀ j : Fin m, sectorialHermitian W θ₂ *ᵥ (X₂ * Q₂).col j =
            ((isHermitian_scaledSectorialPencil W ζ θ₂).eigenvalues₀ ⟨j.1, by simp; omega⟩ : ℂ) •
              (connectionMatrix W ζ *ᵥ (X₂ * Q₂).col j)) := by
  have hn : 1 ≤ n := by omega
  have hcpos := pos_of_posDef_eq_smul_one hn hT hc
  have hsqrtT : CFC.sqrt (connectionMatrix W ζ) = (Real.sqrt c : ℂ) • 1 :=
    hc ▸ cfcSqrt_smul_one hcpos.le
  have harg_Ioo : ∀ {X : Matrix (Fin n) (Fin m) ℂ}, X ∈ coupledStiefelSet W ζ m →
      Complex.arg (coupledTrace W X) ∈ Ioo 0 (Real.pi / 2) := fun {X} hX ↦ by
    have hpos := coupledTrace_pos_re_im_of_mem hW hm hX
    exact ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hpos.2.le) fun h0 ↦
        by linarith [(Complex.arg_eq_zero_iff.mp h0.symm).2],
      lt_of_le_of_ne (Complex.arg_le_pi_div_two_iff.mpr (Or.inl hpos.1.le)) fun hpi2 ↦
        by linarith [(Complex.arg_eq_pi_div_two_iff.mp hpi2).1]⟩
  have hre_arg : ∀ X : Matrix (Fin n) (Fin m) ℂ,
      ((Xᴴ * sectorialHermitian W (Complex.arg (coupledTrace W X)) * X).trace).re =
        2 * ‖coupledTrace W X‖ := fun X ↦ by
    have hr := Matrix.re_exp_neg_mul_I_trace_eq_half_re_trace_sectorialPencilHerm
      (coupledLaplacian W) (Complex.arg (coupledTrace W X)) X
    rw [← coupledTrace_def, ← sectorialHermitian_def, re_exp_neg_arg_mul] at hr; linarith
  have hX_gram : ∀ {X : Matrix (Fin n) (Fin m) ℂ}, X ∈ coupledStiefelSet W ζ m →
      ((Real.sqrt c : ℂ) • X)ᴴ * ((Real.sqrt c : ℂ) • X) = 1 := fun {X} hX ↦ by
    have h1 := (mem_coupledStiefelSet_iff.mp hX).2
    rw [hc, Matrix.mul_smul, Matrix.mul_one] at h1
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul, Real.mul_self_sqrt hcpos.le,
      ← Matrix.smul_mul, ← h1]
  have hcancel : ∀ {k l : ℕ} (A : Matrix (Fin k) (Fin l) ℂ) (M : Matrix (Fin k) (Fin k) ℂ),
      ((Real.sqrt c : ℂ) • A)ᴴ * (((c⁻¹ : ℝ) : ℂ) • M) * ((Real.sqrt c : ℂ) • A) =
        Aᴴ * M * A := fun A M ↦ by
    simp only [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul]
    rw [show Real.sqrt c * (c⁻¹ * Real.sqrt c) = 1 by
      rw [mul_left_comm, Real.mul_self_sqrt hcpos.le, inv_mul_cancel₀ hcpos.ne'],
      Complex.ofReal_one, one_smul]
  obtain ⟨V, hV, hrange⟩ := exists_coupledLaplacian_range_frame hW
  refine ⟨fun V' hV' hrange' θ hθ i ↦
      eigenvalues₀_subspaceCompressedPencil_eq_scaledSectorialPencil_of_scalar hn hW hT hc
        hV' hrange' hθ i, fun X₁ hX₁ ↦ ?_, fun X₂ hX₂ ↦ ?_⟩
  · intro θ₁
    have hX₁_st := (mem_problemPISet_iff.mp hX₁).1
    have hθ₁ := harg_Ioo hX₁_st; have hθ₁_Icc := Ioo_subset_Icc_self hθ₁
    have hspec := fun i : Fin (n - 1) ↦
      eigenvalues₀_subspaceCompressedPencil_eq_scaledSectorialPencil_of_scalar hn hW hT hc hV
        hrange hθ₁_Icc i
    let hM₁ := isHermitian_scaledSectorialPencil W ζ θ₁
    let hTV₁ := isHermitian_subspaceCompressedPencil W ζ V θ₁
    have hmin₁ := norm_coupledTrace_eq_sInf_of_mem_PI hX₁
    have htr_env : ((X₁ᴴ * sectorialHermitian W θ₁ * X₁).trace).re = ∑ i : Fin m,
        hTV₁.eigenvalues₀ ((Fin.castLE (by simp [Nat.le_sub_one_of_lt hmn]) i).rev) := by
      have hK_eq : sSup ((subspaceBottomEnvelope W ζ V m (Nat.le_sub_one_of_lt hmn)) ''
          Icc 0 (Real.pi / 2)) = subspaceBottomEnvelope W ζ V m (Nat.le_sub_one_of_lt hmn) θ₁ :=
        sSup_image_eq_of_le_of_exists (fun θ hθ ↦
          ((theorem_two_repaired hm hmn hW hT hV hrange).2.2.2.2.2.2.2.2.1 (coupledTrace W X₁)
            (mem_coupledNumericalRange_iff.mpr ⟨X₁, hX₁_st, rfl⟩) hmin₁).2 hθ) hθ₁_Icc rfl
      have hsub := congrArg (2 * ·) (hmin₁.trans
        ((sInf_norm_eq_sSup_subspaceBottomEnvelope hm hmn hW hT hV hrange).trans hK_eq))
      rw [← hre_arg X₁, subspaceBottomEnvelope_def] at hsub; linarith
    have hnorm_sum : ‖coupledTrace W X₁‖ = (1 / 2 : ℝ) * ∑ j : Fin m,
        hM₁.eigenvalues₀ ⟨n - 1 - m + j.1, by simp; omega⟩ := by
      have h1 : ‖coupledTrace W X₁‖ = (1 / 2 : ℝ) * ∑ i : Fin m,
          hTV₁.eigenvalues₀ ((Fin.castLE (by simp [Nat.le_sub_one_of_lt hmn]) i).rev) := by
        linarith [hre_arg X₁, htr_env]
      rw [h1]; refine congrArg ((1 / 2 : ℝ) * ·)
        ((Fintype.sum_equiv Fin.revPerm _ _ fun j ↦ ?_).symm)
      have hj : ((Fin.castLE (show m ≤ Fintype.card (Fin (n - 1)) by
          simp [Nat.le_sub_one_of_lt hmn]) (Fin.revPerm j)).rev).1 = n - 1 - m + j.1 := by
        simp only [Fin.val_rev, Fin.val_castLE, Fin.revPerm_apply, Fintype.card_fin]; omega
      exact (hspec ⟨n - 1 - m + j.1, by omega⟩).symm.trans
        (congrArg hTV₁.eigenvalues₀ (Fin.ext hj.symm))
    let Y₁ := Vᴴ * X₁
    have hVY₁ : V * Y₁ = X₁ := by
      dsimp only [Y₁]; rw [← Matrix.mul_assoc]
      exact frame_proj_mul_eq_self_of_col_mem_range hV hrange
        (mem_coupledStiefelSet_iff.mp hX₁_st).1
    let U₁ : Matrix (Fin (n - 1)) (Fin m) ℂ := (Real.sqrt c : ℂ) • Y₁
    have hU₁ : U₁ᴴ * U₁ = 1 := by
      have hYY : Y₁ᴴ * Y₁ = X₁ᴴ * X₁ := by
        dsimp only [Y₁]; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.mul_assoc, ← Matrix.mul_assoc V,
          frame_proj_mul_eq_self_of_col_mem_range hV hrange (mem_coupledStiefelSet_iff.mp hX₁_st).1]
      calc U₁ᴴ * U₁ = ((Real.sqrt c : ℂ) • X₁)ᴴ * ((Real.sqrt c : ℂ) • X₁) := by
            dsimp only [U₁]; simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
              hYY]
        _ = 1 := hX_gram hX₁_st
    have htr_U₁ : RCLike.re (U₁ᴴ * subspaceCompressedPencil W ζ V θ₁ * U₁).trace = ∑ i : Fin m,
        hTV₁.eigenvalues₀ ((Fin.castLE (by simp [Nat.le_sub_one_of_lt hmn]) i).rev) := by
      have hmid : Vᴴ * (((c⁻¹ : ℝ) : ℂ) • sectorialHermitian W θ₁) * V =
          ((c⁻¹ : ℝ) : ℂ) • (Vᴴ * sectorialHermitian W θ₁ * V) := by
        rw [Matrix.mul_smul, Matrix.smul_mul]
      have hquad : U₁ᴴ * subspaceCompressedPencil W ζ V θ₁ * U₁ =
          X₁ᴴ * sectorialHermitian W θ₁ * X₁ := by
        rw [subspaceCompressedPencil_of_scalar hcpos hc hV,
          scaledSectorialPencil_of_scalar hcpos hc, hmid]
        calc U₁ᴴ * (((c⁻¹ : ℝ) : ℂ) • (Vᴴ * sectorialHermitian W θ₁ * V)) * U₁
            = Y₁ᴴ * (Vᴴ * sectorialHermitian W θ₁ * V) * Y₁ := hcancel Y₁ _
          _ = (V * Y₁)ᴴ * sectorialHermitian W θ₁ * (V * Y₁) := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = X₁ᴴ * sectorialHermitian W θ₁ * X₁ := by rw [hVY₁]
      rw [hquad, RCLike.re_eq_complex_re, htr_env]
    have hle_m : m ≤ Fintype.card (Fin (n - 1)) := by simp [Nat.le_sub_one_of_lt hmn]
    have htr_neg : RCLike.re (U₁ᴴ * (-subspaceCompressedPencil W ζ V θ₁) * U₁).trace =
        ∑ i : Fin m, hTV₁.neg.eigenvalues₀ (Fin.castLE hle_m i) := by
      rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.trace_neg, map_neg, htr_U₁,
        ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ (eigenvalues₀_neg_eq hTV₁ (Fin.castLE hle_m i)).symm
    obtain ⟨Q₁, hQ₁, hQ₁_eig⟩ := exists_unitary_mul_col_eigenvector_of_mul_eq hTV₁ <| by
      simpa only [Matrix.neg_mul, Matrix.mul_neg, neg_neg] using
        congrArg (fun M ↦ -M)
          (hTV₁.neg.mul_eq_mul_conjTranspose_mul_of_re_trace_eq hle_m hU₁ htr_neg)
    have heig_match := ((hTV₁.re_trace_conjTranspose_mul_eq_sum_rev_eigenvalues₀_iff hle_m hU₁).mp
      htr_U₁).2
    refine ⟨hθ₁, hnorm_sum, Q₁, hQ₁, mem_problemPISet_iff.mpr
      ⟨(coupledStiefel_mul_unitary hX₁_st hQ₁).1, fun X hX ↦ by
        rw [(coupledStiefel_mul_unitary hX₁_st hQ₁).2]; exact (mem_problemPISet_iff.mp hX₁).2 X hX⟩,
      fun j ↦ ?_⟩
    have heig_TV : subspaceCompressedPencil W ζ V θ₁ *ᵥ (U₁ * Q₁).col j =
        (hM₁.eigenvalues₀ ⟨n - 1 - m + j.1, by simp; omega⟩ : ℂ) • (U₁ * Q₁).col j := by
      have h := hQ₁_eig j; rw [heig_match j] at h
      have hval : hTV₁.eigenvalues₀ (Fin.castLE hle_m j.rev).rev =
          hM₁.eigenvalues₀ ⟨n - 1 - m + j.1, by simp; omega⟩ :=
        (congrArg hTV₁.eigenvalues₀ (Fin.ext (by
          simp only [Fin.val_rev, Fin.val_castLE, Fintype.card_fin]; omega))).trans
          (hspec ⟨n - 1 - m + j.1, by omega⟩)
      rwa [hval] at h
    have hVYQ : V * (Vᴴ * X₁ * Q₁) = X₁ * Q₁ := by
      rw [← Matrix.mul_assoc V, ← Matrix.mul_assoc V,
        frame_proj_mul_eq_self_of_col_mem_range hV hrange (mem_coupledStiefelSet_iff.mp hX₁_st).1]
    have hV_UQ : V *ᵥ (U₁ * Q₁).col j = CFC.sqrt (connectionMatrix W ζ) *ᵥ (X₁ * Q₁).col j := by
      rw [hsqrtT, smul_mulVec, one_mulVec,
        show (U₁ * Q₁).col j = (Real.sqrt c : ℂ) • (Vᴴ * X₁ * Q₁).col j by
          ext a; simp [U₁, Y₁, Matrix.smul_mul, Matrix.mul_assoc, Matrix.col_apply], mulVec_smul]
      congr 1; ext a; simp [← hVYQ, Matrix.mulVec, dotProduct, Matrix.mul_apply]
    have hprojM₁ : (V * Vᴴ) * scaledSectorialPencil W ζ θ₁ = scaledSectorialPencil W ζ θ₁ := by
      rw [scaledSectorialPencil_of_scalar hcpos hc, Matrix.mul_smul,
        proj_mul_sectorialHermitian_eq hW hV hrange θ₁]
    have hLHS : scaledSectorialPencil W ζ θ₁ *ᵥ
          (CFC.sqrt (connectionMatrix W ζ) *ᵥ (X₁ * Q₁).col j) =
        V *ᵥ (subspaceCompressedPencil W ζ V θ₁ *ᵥ (U₁ * Q₁).col j) := by
      rw [← hV_UQ, ← hprojM₁]
      simp only [subspaceCompressedPencil_of_scalar hcpos hc hV, ← mulVec_mulVec, Matrix.mul_assoc]
    exact (generalized_eigenvector_iff_scaledSectorialPencil hT θ₁ ((X₁ * Q₁).col j) _).mpr
      (hLHS.trans (by rw [heig_TV, mulVec_smul, hV_UQ]))
  · intro θ₂
    have hX₂_st := (mem_problemPIISet_iff.mp hX₂).1
    have hθ₂ := harg_Ioo hX₂_st; have hθ₂_Icc := Ioo_subset_Icc_self hθ₂
    have hspec := fun i : Fin (n - 1) ↦
      eigenvalues₀_subspaceCompressedPencil_eq_scaledSectorialPencil_of_scalar hn hW hT hc hV
        hrange hθ₂_Icc i
    let hM₂ := isHermitian_scaledSectorialPencil W ζ θ₂
    have htop_le : ‖coupledTrace W X₂‖ ≤
        subspaceTopEnvelope W ζ V m (Nat.le_sub_one_of_lt hmn) θ₂ := by
      rw [← subspaceTopEnvelope_eq_complexSupport hmn hT hV hrange θ₂, Matrix.complexSupport_def,
        ← re_exp_neg_arg_mul (coupledTrace W X₂)]
      exact le_csSup ((isCompact_coupledNumericalRange hT).image
        (Complex.reCLM.continuous.comp (continuous_const.mul continuous_id))).bddAbove
        ⟨coupledTrace W X₂, mem_coupledNumericalRange_iff.mpr ⟨X₂, hX₂_st, rfl⟩, rfl⟩
    have htop_ge : subspaceTopEnvelope W ζ V m (Nat.le_sub_one_of_lt hmn) θ₂ ≤
        ‖coupledTrace W X₂‖ := by
      rw [norm_coupledTrace_eq_sSup_of_mem_PII hX₂,
        sSup_norm_eq_sSup_subspaceTopEnvelope hm hmn hW hT hV hrange]
      refine le_csSup ⟨‖coupledTrace W X₂‖, ?_⟩ ⟨θ₂, hθ₂_Icc, rfl⟩
      rintro _ ⟨θ, _, rfl⟩
      rw [← subspaceTopEnvelope_eq_complexSupport hmn hT hV hrange θ, Matrix.complexSupport_def]
      refine csSup_le
        ⟨_, coupledTrace W X₂, mem_coupledNumericalRange_iff.mpr ⟨X₂, hX₂_st, rfl⟩, rfl⟩ ?_
      rintro _ ⟨_, hmem, rfl⟩
      obtain ⟨Y, hY, rfl⟩ := mem_coupledNumericalRange_iff.mp hmem
      calc (Complex.exp (-(θ : ℂ) * Complex.I) * coupledTrace W Y).re
          ≤ ‖Complex.exp (-(θ : ℂ) * Complex.I) * coupledTrace W Y‖ := Complex.re_le_norm _
        _ = ‖coupledTrace W Y‖ := by
            rw [norm_mul, show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; rfl,
              Complex.norm_exp_ofReal_mul_I, one_mul]
        _ ≤ ‖coupledTrace W X₂‖ := (mem_problemPIISet_iff.mp hX₂).2 Y hY
    have hnorm_sum : ‖coupledTrace W X₂‖ = (1 / 2 : ℝ) * ∑ j : Fin m,
        hM₂.eigenvalues₀ ⟨j.1, by simp; omega⟩ := by
      rw [le_antisymm htop_le htop_ge, subspaceTopEnvelope_def]
      exact congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun j _ ↦ hspec ⟨j.1, by omega⟩)
    let U₂ : Matrix (Fin n) (Fin m) ℂ := (Real.sqrt c : ℂ) • X₂
    have hU₂ : U₂ᴴ * U₂ = 1 := hX_gram hX₂_st
    have hle_n : m ≤ Fintype.card (Fin n) := by simp [hmn.le]
    have htr_U₂ : RCLike.re (U₂ᴴ * scaledSectorialPencil W ζ θ₂ * U₂).trace =
        ∑ j : Fin m, hM₂.eigenvalues₀ (Fin.castLE hle_n j) := by
      have hquad : U₂ᴴ * scaledSectorialPencil W ζ θ₂ * U₂ =
          X₂ᴴ * sectorialHermitian W θ₂ * X₂ := by
        rw [scaledSectorialPencil_of_scalar hcpos hc, hcancel X₂ (sectorialHermitian W θ₂)]
      rw [hquad, RCLike.re_eq_complex_re, hre_arg X₂, hnorm_sum, ← mul_assoc,
        mul_one_div_cancel two_ne_zero, one_mul]
      exact Finset.sum_congr rfl fun j _ ↦ congrArg hM₂.eigenvalues₀ (Fin.ext rfl)
    obtain ⟨Q₂, hQ₂, hQ₂_eig⟩ := exists_unitary_mul_col_eigenvector_of_mul_eq hM₂
      (hM₂.mul_eq_mul_conjTranspose_mul_of_re_trace_eq hle_n hU₂ htr_U₂)
    have heig_match := ((hM₂.re_trace_conjTranspose_mul_eq_sum_eigenvalues₀_iff hle_n hU₂).mp
      htr_U₂).2
    refine ⟨hθ₂, hnorm_sum, Q₂, hQ₂, mem_problemPIISet_iff.mpr
      ⟨(coupledStiefel_mul_unitary hX₂_st hQ₂).1, fun X hX ↦ by
        rw [(coupledStiefel_mul_unitary hX₂_st hQ₂).2]
        exact (mem_problemPIISet_iff.mp hX₂).2 X hX⟩,
      fun j ↦ ?_⟩
    have hUQ₂ : (U₂ * Q₂).col j = CFC.sqrt (connectionMatrix W ζ) *ᵥ (X₂ * Q₂).col j := by
      rw [hsqrtT, smul_mulVec, one_mulVec,
        show (U₂ * Q₂).col j = (Real.sqrt c : ℂ) • (X₂ * Q₂).col j by
          ext a; simp [U₂, Matrix.smul_mul, Matrix.col_apply]]
    have heig_M := hQ₂_eig j
    rw [heig_match j, show Fin.castLE hle_n j = ⟨j.1, by simp; omega⟩ from Fin.ext rfl,
      hUQ₂] at heig_M
    exact (generalized_eigenvector_iff_scaledSectorialPencil hT θ₂ ((X₂ * Q₂).col j) _).mpr heig_M

end MainTheoremTwo

end Papers.arxiv_2608_16968
