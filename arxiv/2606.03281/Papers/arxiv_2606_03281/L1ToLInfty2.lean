module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arpita Mal, "Linear maps in
   $\mathcal{L}(\ell_{\MakeLowercase{p}},\mathcal{Y}) $ preserving parallel and TEA pairs",
   arXiv:2606.03281, https://arxiv.org/abs/2606.03281. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_03281.L1General

import Mathlib.Analysis.RCLike.Lemmas

/-!
# Parallel Pair Preservers in $\mathcal{L}(\ell_1^2, \ell_\infty^m)$ (`arXiv:2606.03281v1`)

Formalizes the second part of Section 3 of Arpita Mal, *Linear maps in
$\mathcal{L}(\ell_p, \mathcal{Y})$ preserving parallel and TEA pairs* (`arXiv:2606.03281v1`):
row-scaling normalization (`rowScalePiLpTop`), coordinate sets and trigonometric/quadratic
coefficients, sufficient and necessary conditions, and the full complex and real characterizations.

## Source correspondence

- Row normalization: `rowScalePiLpTop`, `exists_rowScalePiLpTop_normalize_col`,
  `exists_rowScalePiLpTop_normalize_finTwo`.
- Coordinate sets & coefficients: `coordC11`, `coordC12`, `coordC21`, `coordC22`, `coordC`,
  `alphaCoeff`, `coordAsPlus`, `coordAsMinus`, `coordAsZero`, `maxCosInter`, `SatisfiesEqGen`,
  `coordATheta`, `coordBTheta`, `betaCoeff`, `zetaCoeff`, `etaCoeff`.
- `\label{cor-03}`: `l1Two_to_lInftyFin_preservesParallelPairs_of_card_or_cos`,
  `l1Two_to_lInftyFin_preservesParallelPairs_of_card_or_phase`.
- `\label{prop-nec}`: `l1Two_to_lInftyFin_cos_union_le_and_two_le_card`.
- `\label{cor-com}`: `l1Two_to_lInftyFin_preservesParallelPairs_iff_of_inter_empty`.
- `\label{prop-04}`: `l1Two_to_lInftyFin_discriminant_le_zero_of_mem_coordBTheta`.
- `\label{th-com}`: `l1Two_to_lInftyFin_complex_preservesParallelPairs_iff`.
- `\label{th-comr}`: `l1Two_to_lInftyFin_real_preservesParallelPairs_iff`.

## Formalization Notes

None in the results formalized in this file.
-/

public section

namespace Papers.arxiv_2606_03281

open Filter NormedSpace Set Topology
open scoped ENNReal

/-! ### Unimodular row-scaling normalization on `ℓ_∞^ι` -/

section RowScaling

private lemma star_mul_self_eq_one_of_norm_eq_one {𝕜 : Type*} [RCLike 𝕜] {u : 𝕜} (hu : ‖u‖ = 1) :
    star u * u = 1 := by
  have hre : RCLike.re (star u * u) = 1 := by
    rw [RCLike.mul_re, RCLike.star_def, RCLike.conj_re, RCLike.conj_im]
    have hsq := RCLike.norm_sq_eq_def (z := u); rw [hu, one_pow] at hsq; nlinarith
  exact RCLike.ext (by simpa using hre)
    (by simp [RCLike.mul_im, RCLike.star_def, RCLike.conj_re, RCLike.conj_im, mul_comm])

/-- Coordinatewise unimodular row-scaling linear isometric equivalence on `ℓ_∞^ι` (`PiLp ∞`). -/
noncomputable def rowScalePiLpTop {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]
    (w : ι → 𝕜) (hw : ∀ i, ‖w i‖ = 1) :
    PiLp ∞ (fun _ : ι ↦ 𝕜) ≃ₗᵢ[𝕜] PiLp ∞ (fun _ : ι ↦ 𝕜) where
  toFun y := WithLp.toLp ∞ (fun i ↦ w i * y i)
  invFun y := WithLp.toLp ∞ (fun i ↦ star (w i) * y i)
  left_inv y := by
    ext i; change star (w i) * (w i * y i) = y i
    rw [← mul_assoc, star_mul_self_eq_one_of_norm_eq_one (hw i), one_mul]
  right_inv y := by
    ext i; change w i * (star (w i) * y i) = y i
    rw [← mul_assoc, mul_comm (w i), star_mul_self_eq_one_of_norm_eq_one (hw i), one_mul]
  map_add' _ _ := by ext i; simp [mul_add]
  map_smul' _ _ := by ext i; simp [mul_left_comm]
  norm_map' y := by
    simp only [PiLp.norm_eq_ciSup]; congr 1; ext i
    change ‖w i * y i‖ = ‖y i‖; rw [norm_mul, hw i, one_mul]

@[simp] theorem rowScalePiLpTop_apply {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]
    (w : ι → 𝕜) (hw : ∀ i, ‖w i‖ = 1) (y : PiLp ∞ (fun _ : ι ↦ 𝕜)) (i : ι) :
    rowScalePiLpTop w hw y i = w i * y i := by rfl

@[simp] theorem rowScalePiLpTop_symm_apply {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]
    (w : ι → 𝕜) (hw : ∀ i, ‖w i‖ = 1) (y : PiLp ∞ (fun _ : ι ↦ 𝕜)) (i : ι) :
    (rowScalePiLpTop w hw).symm y i = star (w i) * y i := by rfl

/-- Composing with `rowScalePiLpTop w hw` preserves and reflects `PreservesParallelPairs`. -/
@[simp] theorem preservesParallelPairs_rowScalePiLpTop_comp {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}
    (w : Fin m → 𝕜) (hw : ∀ i, ‖w i‖ = 1)
    (T : PiLp 1 (fun _ : Fin n ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜)) :
    PreservesParallelPairs 𝕜 ((rowScalePiLpTop w hw).toContinuousLinearMap.comp T) ↔
      PreservesParallelPairs 𝕜 T := by
  simp_rw [preservesParallelPairs_def]
  exact forall₂_congr fun _ _ ↦ imp_congr_right fun _ ↦ (rowScalePiLpTop w hw).isParallelPair_iff

/-- Composing with `rowScalePiLpTop w hw` preserves and reflects `PreservesTEAPairs`. -/
@[simp] theorem preservesTEAPairs_rowScalePiLpTop_comp {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}
    (w : Fin m → 𝕜) (hw : ∀ i, ‖w i‖ = 1)
    (T : PiLp 1 (fun _ : Fin n ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜)) :
    PreservesTEAPairs ((rowScalePiLpTop w hw).toContinuousLinearMap.comp T) ↔
      PreservesTEAPairs T := by
  simp_rw [preservesTEAPairs_def]
  exact forall₂_congr fun _ _ ↦ imp_congr_right fun _ ↦ (rowScalePiLpTop w hw).isTEAPair_iff

/-- Composing with `rowScalePiLpTop w hw` preserves operator rank. -/
theorem rank_rowScalePiLpTop_comp {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}
    (w : Fin m → 𝕜) (hw : ∀ i, ‖w i‖ = 1)
    (T : PiLp 1 (fun _ : Fin n ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜)) :
    ((rowScalePiLpTop w hw).toContinuousLinearMap.comp T).toLinearMap.rank =
      T.toLinearMap.rank := by
  let e := (rowScalePiLpTop w hw).toLinearEquiv
  have hr : LinearMap.range ((rowScalePiLpTop w hw).toContinuousLinearMap.comp T).toLinearMap =
      Submodule.map e.toLinearMap (LinearMap.range T.toLinearMap) := by
    rw [← LinearMap.range_comp]; rfl
  rw [LinearMap.rank, LinearMap.rank, hr]
  exact (Submodule.equivMapOfInjective e.toLinearMap e.injective _).symm.rank_eq

/-- Any bounded linear map `T : ℓ₁^n →L[𝕜] ℓ_∞^m` can be normalized by a unimodular row scaling
`rowScalePiLpTop w hw` so that column `j₀` has nonnegative real entries while preserving column
entry norms, column norms, rank, TEA pairs, and parallel pairs. -/
theorem exists_rowScalePiLpTop_normalize_col {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}
    (T : PiLp 1 (fun _ : Fin n ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜)) (j₀ : Fin n) :
    ∃ (w : Fin m → 𝕜) (hw : ∀ i, ‖w i‖ = 1),
      let T' : PiLp 1 (fun _ : Fin n ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜) :=
        (rowScalePiLpTop w hw).toContinuousLinearMap.comp T
      (∀ i, T' (PiLp.single 1 j₀ (1 : 𝕜)) i = (‖T' (PiLp.single 1 j₀ (1 : 𝕜)) i‖ : 𝕜)) ∧
      (∀ i j, ‖T' (PiLp.single 1 j (1 : 𝕜)) i‖ = ‖T (PiLp.single 1 j (1 : 𝕜)) i‖) ∧
      (∀ j, ‖T' (PiLp.single 1 j (1 : 𝕜))‖ = ‖T (PiLp.single 1 j (1 : 𝕜))‖) ∧
      (PreservesParallelPairs 𝕜 T' ↔ PreservesParallelPairs 𝕜 T) ∧
      (PreservesTEAPairs T' ↔ PreservesTEAPairs T) ∧
      T'.toLinearMap.rank = T.toLinearMap.rank := by
  classical
  let w : Fin m → 𝕜 := fun i ↦ if T (PiLp.single 1 j₀ (1 : 𝕜)) i = 0 then 1
    else (‖T (PiLp.single 1 j₀ (1 : 𝕜)) i‖ : 𝕜) / T (PiLp.single 1 j₀ (1 : 𝕜)) i
  have hw : ∀ i, ‖w i‖ = 1 := fun i ↦ by
    dsimp [w]; split_ifs with ht
    · exact norm_one
    · rw [norm_div, RCLike.norm_ofReal, abs_norm, div_self (norm_ne_zero_iff.mpr ht)]
  refine ⟨w, hw, fun i ↦ ?_, fun i j ↦ ?_, fun j ↦ (rowScalePiLpTop w hw).norm_map _,
    preservesParallelPairs_rowScalePiLpTop_comp w hw T,
    preservesTEAPairs_rowScalePiLpTop_comp w hw T, rank_rowScalePiLpTop_comp w hw T⟩
  · have hn : ‖w i * T (PiLp.single 1 j₀ (1 : 𝕜)) i‖ = ‖T (PiLp.single 1 j₀ (1 : 𝕜)) i‖ := by
      rw [norm_mul, hw i, one_mul]
    change w i * T (PiLp.single 1 j₀ (1 : 𝕜)) i = (‖w i * T (PiLp.single 1 j₀ (1 : 𝕜)) i‖ : 𝕜)
    rw [hn]; dsimp [w]; split_ifs with ht <;> [simp [ht]; exact div_mul_cancel₀ _ ht]
  · change ‖w i * T (PiLp.single 1 j (1 : 𝕜)) i‖ = ‖T (PiLp.single 1 j (1 : 𝕜)) i‖
    rw [norm_mul, hw i, one_mul]

/-- Specialization of `exists_rowScalePiLpTop_normalize_col` to `ℓ₁² →L[𝕜] ℓ_∞^m`, returning both
the nonnegative real column-0 normalization and polar angles `φ : Fin m → ℝ` for column 1. -/
theorem exists_rowScalePiLpTop_normalize_finTwo {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜)) :
    ∃ (w : Fin m → 𝕜) (hw : ∀ i, ‖w i‖ = 1) (φ : Fin m → ℝ),
      let T' : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜) :=
        (rowScalePiLpTop w hw).toContinuousLinearMap.comp T
      ((RCLike.I : 𝕜) = 0 → ∀ i, φ i = 0 ∨ φ i = Real.pi) ∧
      ((RCLike.I : 𝕜) ≠ 0 → ∀ i, φ i ∈ Set.Ico 0 (2 * Real.pi)) ∧
      (∀ i, T' (PiLp.single 1 0 (1 : 𝕜)) i = (‖T' (PiLp.single 1 0 (1 : 𝕜)) i‖ : 𝕜)) ∧
      (∀ i, T' (PiLp.single 1 1 (1 : 𝕜)) i =
        (‖T' (PiLp.single 1 1 (1 : 𝕜)) i‖ : 𝕜) * rclikePhase 𝕜 (φ i)) ∧
      (∀ i j, ‖T' (PiLp.single 1 j (1 : 𝕜)) i‖ = ‖T (PiLp.single 1 j (1 : 𝕜)) i‖) ∧
      (∀ j, ‖T' (PiLp.single 1 j (1 : 𝕜))‖ = ‖T (PiLp.single 1 j (1 : 𝕜))‖) ∧
      (PreservesParallelPairs 𝕜 T' ↔ PreservesParallelPairs 𝕜 T) ∧
      (PreservesTEAPairs T' ↔ PreservesTEAPairs T) ∧
      T'.toLinearMap.rank = T.toLinearMap.rank := by
  classical
  obtain ⟨w, hw, h0, hnorm, hcol, hpar, htea, hrank⟩ := exists_rowScalePiLpTop_normalize_col T 0
  let T' : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜) :=
    (rowScalePiLpTop w hw).toContinuousLinearMap.comp T
  have hunit : ∀ i, ∃ u : 𝕜, ‖u‖ = 1 ∧
      T' (PiLp.single 1 1 (1 : 𝕜)) i = (‖T' (PiLp.single 1 1 (1 : 𝕜)) i‖ : 𝕜) * u := fun i ↦ by
    by_cases ht : T' (PiLp.single 1 1 (1 : 𝕜)) i = 0
    · exact ⟨1, norm_one, by simp [ht]⟩
    · exact ⟨T' (PiLp.single 1 1 (1 : 𝕜)) i / (‖T' (PiLp.single 1 1 (1 : 𝕜)) i‖ : 𝕜),
        by rw [norm_div, RCLike.norm_ofReal, abs_norm, div_self (norm_ne_zero_iff.mpr ht)],
        (mul_div_cancel₀ _ (RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ht))).symm⟩
  choose u hu_norm hu_eq using hunit
  choose φ hφ_r hφ_c hφ_eq using fun i ↦ exists_rclikePhase_of_norm_eq_one (hu_norm i)
  refine ⟨w, hw, φ, fun hI i ↦ hφ_r i hI, fun hI i ↦ hφ_c i hI, h0, fun i ↦ ?_,
    hnorm, hcol, hpar, htea, hrank⟩
  have h := hu_eq i; rw [hφ_eq i] at h; exact h

end RowScaling

/-! ### Shared coordinate sets, coefficients, and quadratic norm identities -/

section TwoColCoordSets

variable {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}

/-- Coordinate set `C₁₁ = {i : Fin m | ‖T e₀ i‖ = ‖T e₀‖}`. -/
noncomputable def coordC11 (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜)) :
    Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun i ↦
    ‖T (PiLp.single 1 0 (1 : 𝕜)) i‖ = ‖T (PiLp.single 1 0 (1 : 𝕜))‖

/-- Coordinate set `C₁₂ = {i : Fin m | ‖T e₀ i‖ < ‖T e₀‖}`. -/
noncomputable def coordC12 (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜)) :
    Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun i ↦
    ‖T (PiLp.single 1 0 (1 : 𝕜)) i‖ < ‖T (PiLp.single 1 0 (1 : 𝕜))‖

/-- Coordinate set `C₂₁ = {i : Fin m | ‖T e₁ i‖ = ‖T e₁‖}`. -/
noncomputable def coordC21 (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜)) :
    Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun i ↦
    ‖T (PiLp.single 1 1 (1 : 𝕜)) i‖ = ‖T (PiLp.single 1 1 (1 : 𝕜))‖

/-- Coordinate set `C₂₂ = {i : Fin m | ‖T e₁ i‖ < ‖T e₁‖}`. -/
noncomputable def coordC22 (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜)) :
    Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun i ↦
    ‖T (PiLp.single 1 1 (1 : 𝕜)) i‖ < ‖T (PiLp.single 1 1 (1 : 𝕜))‖

/-- Complementary coordinate set `C = Finset.univ \ (C₁₁ ∩ C₂₁)`. -/
noncomputable def coordC (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜)) :
    Finset (Fin m) := Finset.univ \ (coordC11 T ∩ coordC21 T)

@[simp] theorem mem_coordC11 (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜))
    {i : Fin m} : i ∈ coordC11 T ↔
      ‖T (PiLp.single 1 0 (1 : 𝕜)) i‖ = ‖T (PiLp.single 1 0 (1 : 𝕜))‖ := by simp [coordC11]

@[simp] theorem mem_coordC12 (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜))
    {i : Fin m} : i ∈ coordC12 T ↔
      ‖T (PiLp.single 1 0 (1 : 𝕜)) i‖ < ‖T (PiLp.single 1 0 (1 : 𝕜))‖ := by simp [coordC12]

@[simp] theorem mem_coordC21 (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜))
    {i : Fin m} : i ∈ coordC21 T ↔
      ‖T (PiLp.single 1 1 (1 : 𝕜)) i‖ = ‖T (PiLp.single 1 1 (1 : 𝕜))‖ := by simp [coordC21]

@[simp] theorem mem_coordC22 (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜))
    {i : Fin m} : i ∈ coordC22 T ↔
      ‖T (PiLp.single 1 1 (1 : 𝕜)) i‖ < ‖T (PiLp.single 1 1 (1 : 𝕜))‖ := by simp [coordC22]

@[simp] theorem mem_coordC (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜))
    {i : Fin m} : i ∈ coordC T ↔ i ∉ coordC11 T ∩ coordC21 T := by simp [coordC]

/-- Every index belongs either to `coordC11 T` or to `coordC12 T`. -/
theorem mem_coordC11_or_mem_coordC12
    (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜)) (i : Fin m) :
    i ∈ coordC11 T ∨ i ∈ coordC12 T :=
  (eq_or_lt_of_le (PiLp.norm_apply_le (T (PiLp.single 1 0 (1 : 𝕜))) i)).imp
    (mem_coordC11 T).mpr (mem_coordC12 T).mpr

/-- Every index belongs either to `coordC21 T` or to `coordC22 T`. -/
theorem mem_coordC21_or_mem_coordC22
    (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜)) (i : Fin m) :
    i ∈ coordC21 T ∨ i ∈ coordC22 T :=
  (eq_or_lt_of_le (PiLp.norm_apply_le (T (PiLp.single 1 1 (1 : 𝕜))) i)).imp
    (mem_coordC21 T).mpr (mem_coordC22 T).mpr

/-- Decomposition `C = (C₁₁ ∩ C₂₂) ∪ (C₁₂ ∩ C₂₁) ∪ (C₁₂ ∩ C₂₂)`. -/
theorem coordC_eq_union (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜)) :
    coordC T =
      (coordC11 T ∩ coordC22 T) ∪ (coordC12 T ∩ coordC21 T) ∪ (coordC12 T ∩ coordC22 T) := by
  ext i; simp only [mem_coordC, Finset.mem_inter, mem_coordC11, mem_coordC21, Finset.mem_union,
    mem_coordC12, mem_coordC22]
  have h1 := PiLp.norm_apply_le (T (PiLp.single 1 0 (1 : 𝕜))) i
  have h2 := PiLp.norm_apply_le (T (PiLp.single 1 1 (1 : 𝕜))) i
  constructor
  · intro hn; rcases eq_or_lt_of_le h1 with e1 | l1 <;> rcases eq_or_lt_of_le h2 with e2 | l2 <;>
      [exact absurd ⟨e1, e2⟩ hn; exact Or.inl (Or.inl ⟨e1, l2⟩);
       exact Or.inl (Or.inr ⟨l1, e2⟩); exact Or.inr ⟨l1, l2⟩]
  · rintro ((⟨h1', h2'⟩ | ⟨h1', h2'⟩) | ⟨h1', h2'⟩) ⟨e1, e2⟩ <;> linarith

private lemma exists_max_norm_apply [NeZero m] (y : PiLp ∞ (fun _ : Fin m ↦ 𝕜)) :
    ∃ i : Fin m, ‖y i‖ = ‖y‖ :=
  let ⟨i, hi⟩ := Finite.exists_max (fun r : Fin m ↦ ‖y r‖)
  ⟨i, le_antisymm (PiLp.norm_apply_le _ i) (by rw [PiLp.norm_eq_ciSup]; exact ciSup_le hi)⟩

/-- Nonemptiness of `coordC11 T` when `m ≥ 1`. -/
theorem coordC11_nonempty [NeZero m]
    (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜)) : (coordC11 T).Nonempty :=
  let ⟨i, hi⟩ := exists_max_norm_apply (T (PiLp.single 1 0 (1 : 𝕜))); ⟨i, (mem_coordC11 T).mpr hi⟩

/-- Nonemptiness of `coordC21 T` when `m ≥ 1`. -/
theorem coordC21_nonempty [NeZero m]
    (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜)) : (coordC21 T).Nonempty :=
  let ⟨i, hi⟩ := exists_max_norm_apply (T (PiLp.single 1 1 (1 : 𝕜))); ⟨i, (mem_coordC21 T).mpr hi⟩

/-- Nonemptiness of `coordC11 T ∪ coordC21 T` when `m ≥ 1`. -/
theorem coordC11_union_coordC21_nonempty [NeZero m]
    (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜)) :
    (coordC11 T ∪ coordC21 T).Nonempty := (coordC11_nonempty T).mono Finset.subset_union_left

/-- If `T` preserves parallel pairs and `m ≥ 1`, then `C₁₁ ∩ C₂₁` is nonempty. -/
theorem coordC11_inter_coordC21_nonempty_of_preservesParallelPairs [NeZero m]
    (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜))
    (hT : PreservesParallelPairs 𝕜 T) : (coordC11 T ∩ coordC21 T).Nonempty := by
  have he01 : IsParallelPair 𝕜 (PiLp.single 1 0 (1 : 𝕜) : PiLp 1 (fun _ : Fin 2 ↦ 𝕜))
      (PiLp.single 1 1 (1 : 𝕜)) :=
    (PiLp.isParallelPair_one_rclike_iff).mpr ⟨1, norm_one, fun k ↦ by fin_cases k <;> simp⟩
  obtain ⟨i, hi0, hi1⟩ := PiLp.isParallelPair_top_rclike_iff.mp
    ((preservesParallelPairs_def 𝕜).mp hT _ _ he01)
  exact ⟨i, Finset.mem_inter.mpr ⟨(mem_coordC11 T).mpr hi0, (mem_coordC21 T).mpr hi1⟩⟩

/-- If `(C₁₁ ∩ C₂₂) ∪ (C₁₂ ∩ C₂₁) = ∅` and `m ≥ 1`, then `C₁₁ ∩ C₂₁` is nonempty. -/
theorem coordC11_inter_coordC21_nonempty_of_union_eq_empty [NeZero m]
    (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜))
    (h : (coordC11 T ∩ coordC22 T) ∪ (coordC12 T ∩ coordC21 T) = ∅) :
    (coordC11 T ∩ coordC21 T).Nonempty := by
  obtain ⟨i, hi11⟩ := coordC11_nonempty T
  exact ⟨i, Finset.mem_inter.mpr ⟨hi11, (mem_coordC21_or_mem_coordC22 T i).resolve_right
    fun hi22 ↦ Finset.notMem_empty i (h ▸ Finset.mem_union_left _
      (Finset.mem_inter.mpr ⟨hi11, hi22⟩))⟩⟩

/-- Coefficient `α_s = ‖t_{s,0}‖ * ‖t_{s,1}‖ / (k₀ * k₁)` for `s : Fin m`. -/
noncomputable def alphaCoeff (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜))
    (s : Fin m) : ℝ :=
  (‖T (PiLp.single 1 0 (1 : 𝕜)) s‖ * ‖T (PiLp.single 1 1 (1 : 𝕜)) s‖) /
    (‖T (PiLp.single 1 0 (1 : 𝕜))‖ * ‖T (PiLp.single 1 1 (1 : 𝕜))‖)

theorem alphaCoeff_def (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜))
    (s : Fin m) : alphaCoeff T s =
      (‖T (PiLp.single 1 0 (1 : 𝕜)) s‖ * ‖T (PiLp.single 1 1 (1 : 𝕜)) s‖) /
        (‖T (PiLp.single 1 0 (1 : 𝕜))‖ * ‖T (PiLp.single 1 1 (1 : 𝕜))‖) := by rfl

theorem alphaCoeff_nonneg (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜))
    (s : Fin m) : 0 ≤ alphaCoeff T s := by rw [alphaCoeff_def]; positivity

theorem alphaCoeff_le_one (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜))
    (s : Fin m) : alphaCoeff T s ≤ 1 :=
  div_le_one_of_le₀ (mul_le_mul (PiLp.norm_apply_le _ s) (PiLp.norm_apply_le _ s)
    (norm_nonneg _) (norm_nonneg _)) (by positivity)

theorem alphaCoeff_eq_one_of_mem
    (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜)) {s : Fin m}
    (hs : s ∈ coordC11 T ∩ coordC21 T) (hk0 : 0 < ‖T (PiLp.single 1 0 (1 : 𝕜))‖)
    (hk1 : 0 < ‖T (PiLp.single 1 1 (1 : 𝕜))‖) : alphaCoeff T s = 1 := by
  rw [Finset.mem_inter, mem_coordC11, mem_coordC21] at hs
  rw [alphaCoeff_def, hs.1, hs.2, div_self (mul_pos hk0 hk1).ne']

theorem alphaCoeff_lt_one_of_mem_coordC
    (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜)) {s : Fin m}
    (hs : s ∈ coordC T) (hk0 : 0 < ‖T (PiLp.single 1 0 (1 : 𝕜))‖)
    (hk1 : 0 < ‖T (PiLp.single 1 1 (1 : 𝕜))‖) : alphaCoeff T s < 1 := by
  rw [alphaCoeff_def, div_lt_one (mul_pos hk0 hk1)]
  rw [mem_coordC, Finset.mem_inter, mem_coordC11, mem_coordC21] at hs
  have h0 := PiLp.norm_apply_le (T (PiLp.single 1 0 (1 : 𝕜))) s
  have h1 := PiLp.norm_apply_le (T (PiLp.single 1 1 (1 : 𝕜))) s
  rcases eq_or_lt_of_le h0 with he0 | hl0
  · rw [he0]; exact mul_lt_mul_of_pos_left (lt_of_le_of_ne h1 fun he1 ↦ hs ⟨he0, he1⟩) hk0
  · exact (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_right hl0 hk1)

theorem alphaCoeff_mul_col_norms
    (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜))
    (hk0 : 0 < ‖T (PiLp.single 1 0 (1 : 𝕜))‖) (hk1 : 0 < ‖T (PiLp.single 1 1 (1 : 𝕜))‖)
    (s : Fin m) :
    alphaCoeff T s * (‖T (PiLp.single 1 0 (1 : 𝕜))‖ * ‖T (PiLp.single 1 1 (1 : 𝕜))‖) =
      ‖T (PiLp.single 1 0 (1 : 𝕜)) s‖ * ‖T (PiLp.single 1 1 (1 : 𝕜)) s‖ := by
  rw [alphaCoeff_def, div_mul_cancel₀ _ (mul_pos hk0 hk1).ne']

/-- Subset `A_s^+ = {i ∈ C₁₁ ∩ C₂₁ | cos(φ_i) - α_s cos(φ_s) > 0}`. -/
noncomputable def coordAsPlus (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜))
    (φ : Fin m → ℝ) (s : Fin m) : Finset (Fin m) := by
  classical
  exact (coordC11 T ∩ coordC21 T).filter
    fun i ↦ 0 < Real.cos (φ i) - alphaCoeff T s * Real.cos (φ s)

/-- Subset `A_s^- = {i ∈ C₁₁ ∩ C₂₁ | cos(φ_i) - α_s cos(φ_s) < 0}`. -/
noncomputable def coordAsMinus (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜))
    (φ : Fin m → ℝ) (s : Fin m) : Finset (Fin m) := by
  classical
  exact (coordC11 T ∩ coordC21 T).filter
    fun i ↦ Real.cos (φ i) - alphaCoeff T s * Real.cos (φ s) < 0

/-- Subset `A_s^0 = {i ∈ C₁₁ ∩ C₂₁ | cos(φ_i) = α_s cos(φ_s)}`. -/
noncomputable def coordAsZero (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜))
    (φ : Fin m → ℝ) (s : Fin m) : Finset (Fin m) := by
  classical
  exact (coordC11 T ∩ coordC21 T).filter
    fun i ↦ Real.cos (φ i) = alphaCoeff T s * Real.cos (φ s)

@[simp] theorem mem_coordAsPlus
    (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜)) (φ : Fin m → ℝ)
    {s i : Fin m} : i ∈ coordAsPlus T φ s ↔
      i ∈ coordC11 T ∩ coordC21 T ∧ 0 < Real.cos (φ i) - alphaCoeff T s * Real.cos (φ s) := by
  simp [coordAsPlus]

@[simp] theorem mem_coordAsMinus
    (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜)) (φ : Fin m → ℝ)
    {s i : Fin m} : i ∈ coordAsMinus T φ s ↔
      i ∈ coordC11 T ∩ coordC21 T ∧ Real.cos (φ i) - alphaCoeff T s * Real.cos (φ s) < 0 := by
  simp [coordAsMinus]

@[simp] theorem mem_coordAsZero
    (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜)) (φ : Fin m → ℝ)
    {s i : Fin m} : i ∈ coordAsZero T φ s ↔
      i ∈ coordC11 T ∩ coordC21 T ∧ Real.cos (φ i) = alphaCoeff T s * Real.cos (φ s) := by
  simp [coordAsZero]

/-- Every element of `C₁₁ ∩ C₂₁` lies in `A_s^+`, `A_s^-`, or `A_s^0`. -/
theorem mem_coordAs_trichotomy
    (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜))
    (φ : Fin m → ℝ) {s i : Fin m} (hi : i ∈ coordC11 T ∩ coordC21 T) :
    i ∈ coordAsPlus T φ s ∨ i ∈ coordAsMinus T φ s ∨ i ∈ coordAsZero T φ s := by
  rcases lt_trichotomy (Real.cos (φ i) - alphaCoeff T s * Real.cos (φ s)) 0 with h | h | h
  · exact Or.inr (Or.inl ((mem_coordAsMinus T φ).mpr ⟨hi, h⟩))
  · exact Or.inr (Or.inr ((mem_coordAsZero T φ).mpr ⟨hi, sub_eq_zero.mp h⟩))
  · exact Or.inl ((mem_coordAsPlus T φ).mpr ⟨hi, h⟩)

/-- For `s ∈ C` and `i ∈ A_s^0`, `sin(φ_i) ≠ α_s sin(φ_s)` because `α_s < 1`. -/
theorem sin_sub_alpha_mul_sin_ne_zero_of_mem_coordAsZero
    (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜))
    (φ : Fin m → ℝ) {s i : Fin m} (hs : s ∈ coordC T)
    (hk0 : 0 < ‖T (PiLp.single 1 0 (1 : 𝕜))‖) (hk1 : 0 < ‖T (PiLp.single 1 1 (1 : 𝕜))‖)
    (hi : i ∈ coordAsZero T φ s) : Real.sin (φ i) - alphaCoeff T s * Real.sin (φ s) ≠ 0 := by
  intro hsin
  have hsq : Real.cos (φ i) ^ 2 + Real.sin (φ i) ^ 2 =
      alphaCoeff T s ^ 2 * (Real.cos (φ s) ^ 2 + Real.sin (φ s) ^ 2) := by
    rw [((mem_coordAsZero T φ).mp hi).2, sub_eq_zero.mp hsin]; ring
  rw [Real.cos_sq_add_sin_sq, Real.cos_sq_add_sin_sq, mul_one] at hsq
  have hα0 := alphaCoeff_nonneg T s; have hα1 := alphaCoeff_lt_one_of_mem_coordC T hs hk0 hk1
  nlinarith

/-- Guarded maximum `max_{j ∈ C₁₁ ∩ C₂₁} cos(θ + φ_j)` over nonempty `C₁₁ ∩ C₂₁`. -/
noncomputable def maxCosInter (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜))
    (φ : Fin m → ℝ) (θ : ℝ) (h : (coordC11 T ∩ coordC21 T).Nonempty) : ℝ :=
  (coordC11 T ∩ coordC21 T).sup' h fun j ↦ Real.cos (θ + φ j)

theorem maxCosInter_def (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜))
    (φ : Fin m → ℝ) (θ : ℝ) (h : (coordC11 T ∩ coordC21 T).Nonempty) :
    maxCosInter T φ θ h = (coordC11 T ∩ coordC21 T).sup' h fun j ↦ Real.cos (θ + φ j) := by rfl

theorem cos_le_maxCosInter (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜))
    (φ : Fin m → ℝ) (θ : ℝ) (h : (coordC11 T ∩ coordC21 T).Nonempty)
    {j : Fin m} (hj : j ∈ coordC11 T ∩ coordC21 T) :
    Real.cos (θ + φ j) ≤ maxCosInter T φ θ h := Finset.le_sup' (fun j ↦ Real.cos (θ + φ j)) hj

theorem maxCosInter_le_iff (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜))
    (φ : Fin m → ℝ) (θ : ℝ) (h : (coordC11 T ∩ coordC21 T).Nonempty) {a : ℝ} :
    maxCosInter T φ θ h ≤ a ↔ ∀ j ∈ coordC11 T ∩ coordC21 T, Real.cos (θ + φ j) ≤ a :=
  Finset.sup'_le_iff h (fun j ↦ Real.cos (θ + φ j))

theorem le_maxCosInter_iff (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜))
    (φ : Fin m → ℝ) (θ : ℝ) (h : (coordC11 T ∩ coordC21 T).Nonempty) {a : ℝ} :
    a ≤ maxCosInter T φ θ h ↔ ∃ j ∈ coordC11 T ∩ coordC21 T, a ≤ Real.cos (θ + φ j) :=
  Finset.le_sup'_iff h

/-- The `(eq-gen)` domination condition: for every `θ ∈ [0, 2π)` and every `s ∈ C`,
`α_s cos(θ + φ_s) ≤ max_{j ∈ C₁₁ ∩ C₂₁} cos(θ + φ_j)`. -/
def SatisfiesEqGen (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜))
    (φ : Fin m → ℝ) (h : (coordC11 T ∩ coordC21 T).Nonempty) : Prop :=
  ∀ θ ∈ Set.Ico 0 (2 * Real.pi), ∀ s ∈ coordC T,
    alphaCoeff T s * Real.cos (θ + φ s) ≤ maxCosInter T φ θ h

theorem satisfiesEqGen_def (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜))
    (φ : Fin m → ℝ) (h : (coordC11 T ∩ coordC21 T).Nonempty) :
    SatisfiesEqGen T φ h ↔ ∀ θ ∈ Set.Ico 0 (2 * Real.pi), ∀ s ∈ coordC T,
      alphaCoeff T s * Real.cos (θ + φ s) ≤ maxCosInter T φ θ h := Iff.rfl

/-- Equivalent `Finset.sup'` formulation of `SatisfiesEqGen` when `C.Nonempty`. -/
theorem satisfiesEqGen_iff_sup' (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜))
    (φ : Fin m → ℝ) (h : (coordC11 T ∩ coordC21 T).Nonempty) (hC : (coordC T).Nonempty) :
    SatisfiesEqGen T φ h ↔ ∀ θ ∈ Set.Ico 0 (2 * Real.pi),
      (coordC T).sup' hC (fun s ↦ alphaCoeff T s * Real.cos (θ + φ s)) ≤ maxCosInter T φ θ h :=
  forall₂_congr fun _ _ ↦ (Finset.sup'_le_iff hC _).symm

/-- Maximizing index subset `A_θ = {s ∈ C₁₁ ∩ C₂₁ | cos(θ + φ_s) = maxCosInter}`. -/
noncomputable def coordATheta (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜))
    (φ : Fin m → ℝ) (θ : ℝ) (h : (coordC11 T ∩ coordC21 T).Nonempty) : Finset (Fin m) := by
  classical
  exact (coordC11 T ∩ coordC21 T).filter
    fun s ↦ Real.cos (θ + φ s) = maxCosInter T φ θ h

@[simp] theorem mem_coordATheta
    (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜)) (φ : Fin m → ℝ)
    (θ : ℝ) (h : (coordC11 T ∩ coordC21 T).Nonempty) {s : Fin m} : s ∈ coordATheta T φ θ h ↔
      s ∈ coordC11 T ∩ coordC21 T ∧ Real.cos (θ + φ s) = maxCosInter T φ θ h := by
  simp [coordATheta]

theorem coordATheta_nonempty (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜))
    (φ : Fin m → ℝ) (θ : ℝ) (h : (coordC11 T ∩ coordC21 T).Nonempty) :
    (coordATheta T φ θ h).Nonempty :=
  let ⟨s, hs, hmax⟩ := Finset.exists_mem_eq_sup' h (fun j ↦ Real.cos (θ + φ j))
  ⟨s, (mem_coordATheta T φ θ h).mpr ⟨hs, hmax.symm⟩⟩

/-- Violating `(C₁₂ ∩ C₂₂)` indices `B_θ = {r ∈ C₁₂ ∩ C₂₂ | maxCosInter < α_r cos(θ + φ_r)}`. -/
noncomputable def coordBTheta (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜))
    (φ : Fin m → ℝ) (θ : ℝ) (h : (coordC11 T ∩ coordC21 T).Nonempty) : Finset (Fin m) := by
  classical
  exact (coordC12 T ∩ coordC22 T).filter
    fun r ↦ maxCosInter T φ θ h < alphaCoeff T r * Real.cos (θ + φ r)

@[simp] theorem mem_coordBTheta
    (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜)) (φ : Fin m → ℝ)
    (θ : ℝ) (h : (coordC11 T ∩ coordC21 T).Nonempty) {r : Fin m} : r ∈ coordBTheta T φ θ h ↔
      r ∈ coordC12 T ∩ coordC22 T ∧
        maxCosInter T φ θ h < alphaCoeff T r * Real.cos (θ + φ r) := by simp [coordBTheta]

theorem mem_coordBTheta_iff_forall_mem_coordATheta
    (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜))
    (φ : Fin m → ℝ) (θ : ℝ) (h : (coordC11 T ∩ coordC21 T).Nonempty) {r : Fin m} :
    r ∈ coordBTheta T φ θ h ↔ r ∈ coordC12 T ∩ coordC22 T ∧
      ∀ j ∈ coordATheta T φ θ h, Real.cos (θ + φ j) < alphaCoeff T r * Real.cos (θ + φ r) := by
  rw [mem_coordBTheta]; refine and_congr_right fun _ ↦ ?_
  obtain ⟨j₀, hj₀⟩ := coordATheta_nonempty T φ θ h
  exact ⟨fun hlt j hj ↦ ((mem_coordATheta T φ θ h).mp hj).2 ▸ hlt,
    fun hj ↦ ((mem_coordATheta T φ θ h).mp hj₀).2 ▸ hj j₀ hj₀⟩

/-- Quadratic cross coefficient `β_r = k₀ k₁ maxCosInter - ‖t_{r,0}‖ ‖t_{r,1}‖ cos(θ + φ_r)`. -/
noncomputable def betaCoeff (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜))
    (φ : Fin m → ℝ) (θ : ℝ) (h : (coordC11 T ∩ coordC21 T).Nonempty) (r : Fin m) : ℝ :=
  ‖T (PiLp.single 1 0 (1 : 𝕜))‖ * ‖T (PiLp.single 1 1 (1 : 𝕜))‖ * maxCosInter T φ θ h -
    ‖T (PiLp.single 1 0 (1 : 𝕜)) r‖ * ‖T (PiLp.single 1 1 (1 : 𝕜)) r‖ * Real.cos (θ + φ r)

/-- Diagonal column-0 deficit `ζ_r = ‖t_{r,0}‖² - k₀²`. -/
noncomputable def zetaCoeff (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜))
    (r : Fin m) : ℝ :=
  ‖T (PiLp.single 1 0 (1 : 𝕜)) r‖ ^ 2 - ‖T (PiLp.single 1 0 (1 : 𝕜))‖ ^ 2

/-- Diagonal column-1 deficit `η_r = ‖t_{r,1}‖² - k₁²`. -/
noncomputable def etaCoeff (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜))
    (r : Fin m) : ℝ :=
  ‖T (PiLp.single 1 1 (1 : 𝕜)) r‖ ^ 2 - ‖T (PiLp.single 1 1 (1 : 𝕜))‖ ^ 2

theorem betaCoeff_def (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜))
    (φ : Fin m → ℝ) (θ : ℝ) (h : (coordC11 T ∩ coordC21 T).Nonempty) (r : Fin m) :
    betaCoeff T φ θ h r =
      ‖T (PiLp.single 1 0 (1 : 𝕜))‖ * ‖T (PiLp.single 1 1 (1 : 𝕜))‖ * maxCosInter T φ θ h -
        ‖T (PiLp.single 1 0 (1 : 𝕜)) r‖ * ‖T (PiLp.single 1 1 (1 : 𝕜)) r‖ *
          Real.cos (θ + φ r) := by rfl

theorem zetaCoeff_def (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜))
    (r : Fin m) : zetaCoeff T r =
      ‖T (PiLp.single 1 0 (1 : 𝕜)) r‖ ^ 2 - ‖T (PiLp.single 1 0 (1 : 𝕜))‖ ^ 2 := by rfl

theorem etaCoeff_def (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜))
    (r : Fin m) : etaCoeff T r =
      ‖T (PiLp.single 1 1 (1 : 𝕜)) r‖ ^ 2 - ‖T (PiLp.single 1 1 (1 : 𝕜))‖ ^ 2 := by rfl

theorem betaCoeff_eq_of_mem_coordATheta
    (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜))
    (φ : Fin m → ℝ) (θ : ℝ) (h : (coordC11 T ∩ coordC21 T).Nonempty)
    {j r : Fin m} (hj : j ∈ coordATheta T φ θ h) :
    betaCoeff T φ θ h r =
      ‖T (PiLp.single 1 0 (1 : 𝕜))‖ * ‖T (PiLp.single 1 1 (1 : 𝕜))‖ * Real.cos (θ + φ j) -
        ‖T (PiLp.single 1 0 (1 : 𝕜)) r‖ * ‖T (PiLp.single 1 1 (1 : 𝕜)) r‖ *
          Real.cos (θ + φ r) := by rw [betaCoeff_def, ((mem_coordATheta T φ θ h).mp hj).2]

theorem betaCoeff_neg_of_mem_coordBTheta
    (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜))
    (φ : Fin m → ℝ) (θ : ℝ) (h : (coordC11 T ∩ coordC21 T).Nonempty)
    (hk0 : 0 < ‖T (PiLp.single 1 0 (1 : 𝕜))‖) (hk1 : 0 < ‖T (PiLp.single 1 1 (1 : 𝕜))‖)
    {r : Fin m} (hr : r ∈ coordBTheta T φ θ h) : betaCoeff T φ θ h r < 0 := by
  have hmul := mul_lt_mul_of_pos_left ((mem_coordBTheta T φ θ h).mp hr).2 (mul_pos hk0 hk1)
  rw [mul_left_comm, ← mul_assoc, alphaCoeff_mul_col_norms T hk0 hk1 r] at hmul
  rw [betaCoeff_def]; linarith

theorem zetaCoeff_neg_of_mem_coordC12
    (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜))
    {r : Fin m} (hr : r ∈ coordC12 T) : zetaCoeff T r < 0 := by
  rw [zetaCoeff_def, sub_neg]
  exact pow_lt_pow_left₀ ((mem_coordC12 T).mp hr) (norm_nonneg _) (by norm_num)

theorem etaCoeff_neg_of_mem_coordC22
    (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜))
    {r : Fin m} (hr : r ∈ coordC22 T) : etaCoeff T r < 0 := by
  rw [etaCoeff_def, sub_neg]
  exact pow_lt_pow_left₀ ((mem_coordC22 T).mp hr) (norm_nonneg _) (by norm_num)

/-- Shift any real angle `θ` into `[0, 2π)` while preserving `cos (θ + x)` and `sin (θ + x)`. -/
theorem exists_mem_Ico_two_pi_trig_eq (θ : ℝ) :
    ∃ θ' ∈ Set.Ico 0 (2 * Real.pi),
      ∀ x : ℝ, Real.cos (θ' + x) = Real.cos (θ + x) ∧ Real.sin (θ' + x) = Real.sin (θ + x) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  let k : ℤ := ⌊θ / (2 * Real.pi)⌋
  refine ⟨θ - (k : ℝ) * (2 * Real.pi),
    ⟨by linarith [(le_div_iff₀ h2pi).mp (Int.floor_le (θ / (2 * Real.pi)))],
     by linarith [(div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (θ / (2 * Real.pi)))]⟩, fun x ↦ ?_⟩
  rw [show θ - (k : ℝ) * (2 * Real.pi) + x = (θ + x) + ((-k : ℤ) : ℝ) * (2 * Real.pi) by
    push_cast; ring]
  exact ⟨Real.cos_add_int_mul_two_pi (θ + x) (-k), Real.sin_add_int_mul_two_pi (θ + x) (-k)⟩

/-- `2π`-periodicity of `SatisfiesEqGen` over all `θ : ℝ`. -/
theorem satisfiesEqGen_forall_real
    (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜))
    (φ : Fin m → ℝ) (h : (coordC11 T ∩ coordC21 T).Nonempty)
    (heq : SatisfiesEqGen T φ h) (θ : ℝ) {s : Fin m} (hs : s ∈ coordC T) :
    alphaCoeff T s * Real.cos (θ + φ s) ≤ maxCosInter T φ θ h := by
  obtain ⟨θ', hθ', htrig⟩ := exists_mem_Ico_two_pi_trig_eq θ
  have h1 := (satisfiesEqGen_def T φ h).mp heq θ' hθ' s hs; rw [(htrig (φ s)).1] at h1
  exact h1.trans (Finset.sup'_le h _ fun j hj ↦ (htrig (φ j)).1 ▸ cos_le_maxCosInter T φ θ h hj)

end TwoColCoordSets

/-! ### Private two-coordinate norm-squared, phase, and quadratic helpers -/

section PrivateHelpers

private noncomputable def phaseVec (𝕜 : Type*) [RCLike 𝕜] (a b θ : ℝ) :
    PiLp 1 (fun _ : Fin 2 ↦ 𝕜) := WithLp.toLp 1 ![(a : 𝕜), (b : 𝕜) * rclikePhase 𝕜 θ]

private lemma norm_sq_piLp_finTwo_apply {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜)) (φ : Fin m → ℝ)
    (h0 : ∀ i, T (PiLp.single 1 0 (1 : 𝕜)) i = (‖T (PiLp.single 1 0 (1 : 𝕜)) i‖ : 𝕜))
    (hφ : ∀ i, T (PiLp.single 1 1 (1 : 𝕜)) i =
      (‖T (PiLp.single 1 1 (1 : 𝕜)) i‖ : 𝕜) * rclikePhase 𝕜 (φ i))
    (a b θ : ℝ) (hθ : ‖rclikePhase 𝕜 θ‖ = 1) (r : Fin m) :
    ‖T (phaseVec 𝕜 a b θ) r‖ ^ 2 = a ^ 2 * ‖T (PiLp.single 1 0 (1 : 𝕜)) r‖ ^ 2 +
      2 * a * b * ‖T (PiLp.single 1 0 (1 : 𝕜)) r‖ * ‖T (PiLp.single 1 1 (1 : 𝕜)) r‖ *
        Real.cos (θ + φ r) + b ^ 2 * ‖T (PiLp.single 1 1 (1 : 𝕜)) r‖ ^ 2 := by
  let x := phaseVec 𝕜 a b θ
  let u := T (PiLp.single 1 0 (1 : 𝕜)) r * rclikePhase 𝕜 0
  let v := T (PiLp.single 1 1 (1 : 𝕜)) r * rclikePhase 𝕜 θ
  have hx' : T x r = (a : 𝕜) * u + (b : 𝕜) * v := by
    rw [piLp_clm_apply_eq_sum 1 T x, Fin.sum_univ_two]
    have hx0 : x 0 = (a : 𝕜) := rfl; have hx1 : x 1 = (b : 𝕜) * rclikePhase 𝕜 θ := rfl
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx0, hx1, u, v, rclikePhase_zero,
      mul_one]; ring
  have hre : RCLike.re (star u * v) =
      ‖T (PiLp.single 1 0 (1 : 𝕜)) r‖ * ‖T (PiLp.single 1 1 (1 : 𝕜)) r‖ * Real.cos (θ + φ r) := by
    have hre' := rclike_re_star_mul_rclikePhase
      (by rw [rclikePhase_zero, mul_one]; exact h0 r) (hφ r)
      (by rw [rclikePhase_zero, norm_one]) hθ
    rwa [show (0 + 0 - θ - φ r : ℝ) = -(θ + φ r) by ring, Real.cos_neg] at hre'
  have hu : ‖u‖ = ‖T (PiLp.single 1 0 (1 : 𝕜)) r‖ := by simp [u]
  have hv : ‖v‖ = ‖T (PiLp.single 1 1 (1 : 𝕜)) r‖ := by rw [norm_mul, hθ, mul_one]
  have hns : ∀ w : 𝕜, RCLike.re (star w * w) = ‖w‖ ^ 2 := fun w ↦ by
    rw [RCLike.norm_sq_eq_def, RCLike.mul_re, RCLike.star_def, RCLike.conj_re, RCLike.conj_im]
    ring
  have hsym : RCLike.re (star v * u) = RCLike.re (star u * v) := by
    rw [show star v * u = star (star u * v) by simp [mul_comm], RCLike.star_def, RCLike.conj_re]
  have hprod : star ((a : 𝕜) * u + (b : 𝕜) * v) * ((a : 𝕜) * u + (b : 𝕜) * v) =
      ((a ^ 2 : ℝ) : 𝕜) * (star u * u) + ((a * b : ℝ) : 𝕜) * (star u * v) +
        ((a * b : ℝ) : 𝕜) * (star v * u) + ((b ^ 2 : ℝ) : 𝕜) * (star v * v) := by
    simp only [map_add, map_mul, RCLike.star_def, RCLike.conj_ofReal]; push_cast; ring
  rw [show T (phaseVec 𝕜 a b θ) r = T x r from rfl, hx', ← hns, hprod]
  simp only [map_add, RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im, zero_mul, sub_zero,
    hns, hu, hv, hsym, hre]; ring

private lemma isParallelPair_finTwo_nonneg_phase {𝕜 : Type*} [RCLike 𝕜]
    {a₁ b₁ a₂ b₂ θ : ℝ} (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁) (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂)
    (hθ : ‖rclikePhase 𝕜 θ‖ = 1) :
    IsParallelPair 𝕜 (phaseVec 𝕜 a₁ b₁ θ) (phaseVec 𝕜 a₂ b₂ θ) := by
  rw [PiLp.isParallelPair_one_rclike_iff]; refine ⟨1, norm_one, fun j ↦ ?_⟩; fin_cases j
  · simp [phaseVec, RCLike.conj_ofReal, abs_of_nonneg ha₁, abs_of_nonneg ha₂, RCLike.ofReal_mul]
  · change 1 * (star ((b₁ : 𝕜) * rclikePhase 𝕜 θ) * ((b₂ : 𝕜) * rclikePhase 𝕜 θ)) =
      ((‖(b₁ : 𝕜) * rclikePhase 𝕜 θ‖ * ‖(b₂ : 𝕜) * rclikePhase 𝕜 θ‖ : ℝ) : 𝕜)
    rw [one_mul, star_mul, RCLike.star_def, RCLike.conj_ofReal, ← RCLike.star_def,
      show star (rclikePhase 𝕜 θ) * (b₁ : 𝕜) * ((b₂ : 𝕜) * rclikePhase 𝕜 θ) =
        ((b₁ * b₂ : ℝ) : 𝕜) * (star (rclikePhase 𝕜 θ) * rclikePhase 𝕜 θ) by push_cast; ring,
      star_mul_self_eq_one_of_norm_eq_one hθ, mul_one]
    simp [norm_mul, hθ, abs_of_nonneg hb₁, abs_of_nonneg hb₂]

private lemma piLp_finTwo_polar_pair {𝕜 : Type*} [RCLike 𝕜]
    {x y : PiLp 1 (fun _ : Fin 2 ↦ 𝕜)} (hxy : IsParallelPair 𝕜 x y)
    (hx0 : x 0 ≠ 0) (hx1 : x 1 ≠ 0) :
    ∃ (μ u₀ : 𝕜) (θ : ℝ), ‖μ‖ = 1 ∧ ‖u₀‖ = 1 ∧
      ((RCLike.I : 𝕜) = 0 → θ = 0 ∨ θ = Real.pi) ∧
      ((RCLike.I : 𝕜) ≠ 0 → θ ∈ Set.Ico 0 (2 * Real.pi)) ∧
      x = u₀ • phaseVec 𝕜 ‖x 0‖ ‖x 1‖ θ ∧ μ • y = u₀ • phaseVec 𝕜 ‖y 0‖ ‖y 1‖ θ := by
  rw [PiLp.isParallelPair_one_rclike_iff] at hxy; rcases hxy with ⟨μ, hμ, hpair⟩
  let u₀ : 𝕜 := x 0 / (‖x 0‖ : 𝕜); let u₁ : 𝕜 := x 1 / (‖x 1‖ : 𝕜)
  have hnu : ∀ z : 𝕜, z ≠ 0 → ‖z / (‖z‖ : 𝕜)‖ = 1 := fun z hz ↦ by
    rw [norm_div, RCLike.norm_ofReal, abs_norm, div_self (norm_ne_zero_iff.mpr hz)]
  have hu₀ := hnu (x 0) hx0; have hu₁ := hnu (x 1) hx1
  obtain ⟨θ, hθ_r, hθ_c, hθ_eq⟩ := exists_rclikePhase_of_norm_eq_one
    (show ‖u₁ / u₀‖ = 1 by rw [norm_div, hu₁, hu₀, div_one])
  have hu₀_ne : u₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hu₀]; exact one_ne_zero)
  have hu₁_eq : u₀ * rclikePhase 𝕜 θ = u₁ := by rw [← hθ_eq, mul_div_cancel₀ _ hu₀_ne]
  have hy_c : ∀ j : Fin 2, x j ≠ 0 →
      (μ • y) j = ((‖y j‖ : ℝ) : 𝕜) * (x j / (‖x j‖ : 𝕜)) := fun j hxj ↦ by
    have hnj : ((‖x j‖ : ℝ) : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hxj)
    have hp : star (x j) * ((μ • y) j) = ((‖x j‖ * ‖y j‖ : ℝ) : 𝕜) := by
      change star (x j) * (μ * y j) = _; rw [mul_left_comm]; exact hpair j
    have hstar : x j * star (x j) = ((‖x j‖ ^ 2 : ℝ) : 𝕜) := RCLike.ext
      (by simp [RCLike.norm_sq_eq_def, RCLike.mul_re, RCLike.star_def, RCLike.conj_re,
        RCLike.conj_im])
      (by simp [RCLike.mul_im, RCLike.star_def, RCLike.conj_re, RCLike.conj_im, mul_comm])
    have hsq : ((‖x j‖ ^ 2 : ℝ) : 𝕜) * ((μ • y) j) = x j * ((‖x j‖ * ‖y j‖ : ℝ) : 𝕜) := by
      rw [← hstar, mul_assoc, hp]
    have h1 : ((‖x j‖ : ℝ) : 𝕜) * ((μ • y) j) = ((‖y j‖ : ℝ) : 𝕜) * x j :=
      mul_left_cancel₀ hnj (by push_cast at hsq ⊢; linear_combination hsq)
    rw [← mul_div_assoc, eq_div_iff hnj, mul_comm _ ((‖x j‖ : ℝ) : 𝕜)]; exact h1
  refine ⟨μ, u₀, θ, hμ, hu₀, hθ_r, hθ_c, ?_, ?_⟩
  · ext j; fin_cases j
    · change x 0 = u₀ * (‖x 0‖ : 𝕜)
      dsimp [u₀]; rw [div_mul_cancel₀ _ (RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx0))]
    · change x 1 = u₀ * ((‖x 1‖ : 𝕜) * rclikePhase 𝕜 θ); rw [mul_left_comm, hu₁_eq]
      dsimp [u₁]; rw [mul_div_cancel₀ _ (RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx1))]
  · ext j; fin_cases j
    · simpa [phaseVec, u₀, mul_comm] using hy_c 0 hx0
    · change (μ • y) 1 = u₀ * (((‖y 1‖ : ℝ) : 𝕜) * rclikePhase 𝕜 θ)
      rw [hy_c 1 hx1]; change ((‖y 1‖ : ℝ) : 𝕜) * u₁ = _; rw [mul_left_comm, hu₁_eq]

private lemma not_alpha_cos_gt_of_norm_sq {𝕜 : Type*} [RCLike 𝕜] {m : ℕ} [NeZero m]
    (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜))
    (hk0 : 0 < ‖T (PiLp.single 1 0 (1 : 𝕜))‖) (hk1 : 0 < ‖T (PiLp.single 1 1 (1 : 𝕜))‖)
    (φ : Fin m → ℝ) (θ : ℝ) (h_inter : (coordC11 T ∩ coordC21 T).Nonempty)
    {s : Fin m} (hs_lt : maxCosInter T φ θ h_inter < alphaCoeff T s * Real.cos (θ + φ s))
    (N : Finset (Fin m)) (c_fix c_var : Fin m → ℝ) (k_fix k_var : ℝ)
    (hk_fix : 0 < k_fix) (hk_var : 0 < k_var)
    (hprod : k_fix * k_var = ‖T (PiLp.single 1 0 (1 : 𝕜))‖ * ‖T (PiLp.single 1 1 (1 : 𝕜))‖)
    (hvar_nn : ∀ j, 0 ≤ c_var j) (hvar_le : ∀ j, c_var j ≤ k_var)
    (hinter : ∀ j ∈ N, c_var j = k_var → j ∈ coordC11 T ∩ coordC21 T)
    (hs_fix : c_fix s * k_var =
      ‖T (PiLp.single 1 0 (1 : 𝕜)) s‖ * ‖T (PiLp.single 1 1 (1 : 𝕜)) s‖)
    (hs_var : c_var s = k_var)
    (hpar : ∀ x : ℝ, 1 ≤ x → ∃ j ∈ N, c_fix j = k_fix ∧
      c_fix s ^ 2 + 2 * 1 * x * c_fix s * c_var s * Real.cos (θ + φ s) +
        x ^ 2 * c_var s ^ 2 ≤
      c_fix j ^ 2 + 2 * 1 * x * c_fix j * c_var j * Real.cos (θ + φ j) +
        x ^ 2 * c_var j ^ 2) : False := by
  classical
  have ha_s : 0 ≤ c_fix s := nonneg_of_mul_nonneg_left (hs_fix ▸ by positivity) hk_var
  let δ := alphaCoeff T s * Real.cos (θ + φ s) - maxCosInter T φ θ h_inter
  have hδ : 0 < δ := sub_pos.mpr hs_lt
  let M1 : ℝ := (k_fix ^ 2 - c_fix s ^ 2 + 1) / (2 * k_fix * k_var * δ)
  let f : Fin m → ℝ := fun j ↦ if c_var j < k_var then
    (|k_fix ^ 2 - c_fix s ^ 2| + 2 * (k_fix * c_var j + c_fix s * k_var) + 1) /
      (k_var ^ 2 - c_var j ^ 2) + 1 else 0
  let x : ℝ := max (max M1 (Finset.univ.sup' Finset.univ_nonempty f)) 1
  have hx1 : 1 ≤ x := le_max_right _ _; have hx_pos : 0 < x := by linarith
  obtain ⟨j, hjN, hj_fix, hj_le⟩ := hpar x hx1; rw [hj_fix, hs_var] at hj_le
  rcases eq_or_lt_of_le (hvar_le j) with hbj_eq | hbj_lt
  · have hmul_δ := (div_le_iff₀' (by positivity : 0 < 2 * k_fix * k_var * δ)).mp
      ((le_max_left M1 _).trans (le_max_left _ _) : M1 ≤ x)
    have hcos_j := cos_le_maxCosInter T φ θ h_inter (hinter j hjN hbj_eq)
    have hlin_s : k_fix * k_var * (alphaCoeff T s * Real.cos (θ + φ s)) =
        c_fix s * k_var * Real.cos (θ + φ s) := by
      rw [show k_fix * k_var * (alphaCoeff T s * Real.cos (θ + φ s)) =
          alphaCoeff T s * (k_fix * k_var) * Real.cos (θ + φ s) by ring,
        hprod, alphaCoeff_mul_col_norms T hk0 hk1 s, hs_fix]
    have hmul := mul_le_mul_of_nonneg_left
      (show δ ≤ alphaCoeff T s * Real.cos (θ + φ s) - Real.cos (θ + φ j) by dsimp [δ]; linarith)
      (mul_pos hk_fix hk_var).le
    rw [mul_sub] at hmul
    have hmul_lin := mul_le_mul_of_nonneg_left (show k_fix * k_var * δ ≤
      c_fix s * k_var * Real.cos (θ + φ s) - k_fix * k_var * Real.cos (θ + φ j) by linarith)
      (by positivity : 0 ≤ 2 * x)
    rw [hbj_eq] at hj_le; linarith
  · have hd : 0 < k_var ^ 2 - c_var j ^ 2 :=
      sub_pos.mpr (pow_lt_pow_left₀ hbj_lt (hvar_nn j) (by norm_num))
    have hle_M2 : f j ≤ x :=
      (Finset.le_sup' f (Finset.mem_univ j)).trans ((le_max_right M1 _).trans (le_max_left _ _))
    dsimp [f] at hle_M2; rw [ite_eq_left_iff.mpr fun h ↦ absurd hbj_lt h] at hle_M2
    have h1 : |k_fix ^ 2 - c_fix s ^ 2| + 2 * (k_fix * c_var j + c_fix s * k_var) + 1 <
        (k_var ^ 2 - c_var j ^ 2) * x := (div_lt_iff₀' hd).mp (by linarith)
    have hquad : |k_fix ^ 2 - c_fix s ^ 2| + 2 * (k_fix * c_var j + c_fix s * k_var) * x <
        (k_var ^ 2 - c_var j ^ 2) * x ^ 2 := by
      nlinarith [le_mul_of_one_le_right (abs_nonneg (k_fix ^ 2 - c_fix s ^ 2)) hx1,
        mul_lt_mul_of_pos_right h1 hx_pos]
    have hcos_bd1 := mul_le_mul_of_nonneg_left (abs_le.mp (Real.abs_cos_le_one (θ + φ j))).2
      (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hx_pos.le) hk_fix.le) (hvar_nn j))
    have hcos_bd2 := mul_le_mul_of_nonneg_left (abs_le.mp (Real.abs_cos_le_one (θ + φ s))).1
      (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hx_pos.le) ha_s) hk_var.le)
    have habs := le_abs_self (k_fix ^ 2 - c_fix s ^ 2); linarith

private lemma norm_apply_eq_norm_of_coord_eq_zero {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜))
    {j : Fin m} (hj : j ∈ coordC11 T ∩ coordC21 T)
    (z : PiLp 1 (fun _ : Fin 2 ↦ 𝕜)) (hz : z 0 = 0 ∨ z 1 = 0) : ‖T z j‖ = ‖T z‖ := by
  rw [Finset.mem_inter, mem_coordC11, mem_coordC21] at hj
  rcases hz with hz0 | hz1
  · rw [show z = z 1 • (PiLp.single 1 1 (1 : 𝕜) : PiLp 1 (fun _ : Fin 2 ↦ 𝕜)) by
      ext k; fin_cases k <;> simp [hz0], map_smul, PiLp.smul_apply, smul_eq_mul,
      norm_mul, norm_smul, hj.2]
  · rw [show z = z 0 • (PiLp.single 1 0 (1 : 𝕜) : PiLp 1 (fun _ : Fin 2 ↦ 𝕜)) by
      ext k; fin_cases k <;> simp [hz1], map_smul, PiLp.smul_apply, smul_eq_mul,
      norm_mul, norm_smul, hj.1]

private lemma cos_eq_one_or_neg_one_of_I_eq_zero {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜)) (φ : Fin m → ℝ)
    (hφ : ∀ i, T (PiLp.single 1 1 (1 : 𝕜)) i =
      (‖T (PiLp.single 1 1 (1 : 𝕜)) i‖ : 𝕜) * rclikePhase 𝕜 (φ i))
    (hI : (RCLike.I : 𝕜) = 0) {j : Fin m} (hj : T (PiLp.single 1 1 (1 : 𝕜)) j ≠ 0) :
    Real.cos (φ j) = 1 ∨ Real.cos (φ j) = -1 := by
  have hn := congrArg norm (hφ j); rw [norm_mul, RCLike.norm_ofReal, abs_norm] at hn
  have hcs : ‖rclikePhase 𝕜 (φ j)‖ = 1 :=
    mul_left_cancel₀ (norm_ne_zero_iff.mpr hj) (by simpa [mul_one] using hn.symm)
  rw [rclikePhase_def, hI, zero_mul, add_zero, RCLike.norm_ofReal] at hcs
  exact sq_eq_one_iff.mp (by rw [← sq_abs, hcs, one_pow])

private lemma sin_eq_zero_of_cos_eq_pm_one {x : ℝ} (h : Real.cos x = 1 ∨ Real.cos x = -1) :
    Real.sin x = 0 :=
  sq_eq_zero_iff.mp (by rcases h with h | h <;> nlinarith [Real.sin_sq_add_cos_sq x])

private lemma mem_union_and_coordC_of_mem_symmDiff {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜)) {s : Fin m}
    (hs : s ∈ (coordC11 T ∩ coordC22 T) ∪ (coordC12 T ∩ coordC21 T)) :
    s ∈ coordC11 T ∪ coordC21 T ∧ s ∈ coordC T := by
  rw [coordC_eq_union]
  exact (Finset.mem_union.mp hs).elim
    (fun h1 ↦ ⟨Finset.mem_union_left _ (Finset.mem_inter.mp h1).1,
      Finset.mem_union_left _ (Finset.mem_union_left _ h1)⟩)
    (fun h2 ↦ ⟨Finset.mem_union_right _ (Finset.mem_inter.mp h2).2,
      Finset.mem_union_left _ (Finset.mem_union_right _ h2)⟩)

private lemma mem_inter_of_symmDiff_empty {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜))
    (hne : (coordC11 T ∩ coordC22 T) ∪ (coordC12 T ∩ coordC21 T) = ∅)
    {i : Fin m} (hi : i ∈ coordC11 T ∪ coordC21 T) : i ∈ coordC11 T ∩ coordC21 T :=
  (Finset.mem_union.mp hi).elim
    (fun h ↦ Finset.mem_inter.mpr ⟨h, (mem_coordC21_or_mem_coordC22 T i).resolve_right fun h2 ↦
      Finset.notMem_empty i (hne ▸ Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h, h2⟩))⟩)
    (fun h ↦ Finset.mem_inter.mpr ⟨(mem_coordC11_or_mem_coordC12 T i).resolve_right fun h1 ↦
      Finset.notMem_empty i (hne ▸ Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨h1, h⟩)), h⟩)

private lemma quad_le_of_alpha_cos_le {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜))
    (hk0 : 0 < ‖T (PiLp.single 1 0 (1 : 𝕜))‖) (hk1 : 0 < ‖T (PiLp.single 1 1 (1 : 𝕜))‖)
    (φ : Fin m → ℝ) (θ c : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {s : Fin m}
    (hs : alphaCoeff T s * Real.cos (θ + φ s) ≤ c) :
    a ^ 2 * ‖T (PiLp.single 1 0 (1 : 𝕜)) s‖ ^ 2 +
      2 * a * b * ‖T (PiLp.single 1 0 (1 : 𝕜)) s‖ * ‖T (PiLp.single 1 1 (1 : 𝕜)) s‖ *
        Real.cos (θ + φ s) + b ^ 2 * ‖T (PiLp.single 1 1 (1 : 𝕜)) s‖ ^ 2 ≤
      a ^ 2 * ‖T (PiLp.single 1 0 (1 : 𝕜))‖ ^ 2 +
        2 * a * b * ‖T (PiLp.single 1 0 (1 : 𝕜))‖ * ‖T (PiLp.single 1 1 (1 : 𝕜))‖ * c +
        b ^ 2 * ‖T (PiLp.single 1 1 (1 : 𝕜))‖ ^ 2 := by
  have hsq0 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (PiLp.norm_apply_le (T (PiLp.single 1 0 (1 : 𝕜))) s) 2) (sq_nonneg a)
  have hsq1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (PiLp.norm_apply_le (T (PiLp.single 1 1 (1 : 𝕜))) s) 2) (sq_nonneg b)
  have hm := mul_le_mul_of_nonneg_right hs (mul_pos hk0 hk1).le
  rw [mul_right_comm, alphaCoeff_mul_col_norms T hk0 hk1 s] at hm
  have hcross := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2 * a * b); linarith

end PrivateHelpers

/-! ### Sufficient and necessary conditions, and full `ℂ`/`ℝ` characterizations -/

section ParallelPairCharacterizations

variable {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}

/-- **Sufficient condition in `ℒ(ℓ₁², ℓ_∞^m)`**: if `k₀, k₁ > 0` and either
`(1)` `|C₁₁ ∩ C₂₁| = m` or `(2)` `1 < |C₁₁ ∩ C₂₁| < m` together with `(eq-gen)` (for `𝕜 = ℂ`) or
`cos φ_i = 1, cos φ_j = -1` for some `i, j ∈ C₁₁ ∩ C₂₁` (for `𝕜 = ℝ`), then `T` preserves parallel
pairs. -/
theorem l1Two_to_lInftyFin_preservesParallelPairs_of_card_or_cos [NeZero m]
    (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜))
    (hk0 : 0 < ‖T (PiLp.single 1 0 (1 : 𝕜))‖) (hk1 : 0 < ‖T (PiLp.single 1 1 (1 : 𝕜))‖)
    (h0 : ∀ i, T (PiLp.single 1 0 (1 : 𝕜)) i = (‖T (PiLp.single 1 0 (1 : 𝕜)) i‖ : 𝕜))
    (φ : Fin m → ℝ)
    (hφ : ∀ i, T (PiLp.single 1 1 (1 : 𝕜)) i =
      (‖T (PiLp.single 1 1 (1 : 𝕜)) i‖ : 𝕜) * rclikePhase 𝕜 (φ i))
    (hcond : (coordC11 T ∩ coordC21 T).card = m ∨
      (1 < (coordC11 T ∩ coordC21 T).card ∧ (coordC11 T ∩ coordC21 T).card < m ∧
        ((RCLike.I : 𝕜) ≠ 0 → ∃ (h_inter : (coordC11 T ∩ coordC21 T).Nonempty)
            (hC : (coordC T).Nonempty),
          ∀ θ ∈ Set.Ico 0 (2 * Real.pi),
            (coordC T).sup' hC (fun r ↦ alphaCoeff T r * Real.cos (θ + φ r)) ≤
              maxCosInter T φ θ h_inter) ∧
        ((RCLike.I : 𝕜) = 0 →
          ∃ i ∈ coordC11 T ∩ coordC21 T, ∃ j ∈ coordC11 T ∩ coordC21 T,
            Real.cos (φ i) = 1 ∧ Real.cos (φ j) = -1))) :
    PreservesParallelPairs 𝕜 T := by
  let φ2 : Fin m → Fin 2 → ℝ := fun i j ↦ if j = 0 then 0 else φ i
  have hφ2 : ∀ r (j : Fin 2), T (PiLp.single 1 j (1 : 𝕜)) r =
      (‖T (PiLp.single 1 j (1 : 𝕜)) r‖ : 𝕜) * rclikePhase 𝕜 (φ2 r j) := fun r j ↦ by
    fin_cases j
    · change T (PiLp.single 1 0 (1 : 𝕜)) r =
        (‖T (PiLp.single 1 0 (1 : 𝕜)) r‖ : 𝕜) * rclikePhase 𝕜 0
      rw [rclikePhase_zero, mul_one]; exact h0 r
    · exact hφ r
  have hmem : ∀ s ∈ coordC11 T ∩ coordC21 T, ∀ j : Fin 2,
      ‖T (PiLp.single 1 j (1 : 𝕜)) s‖ = ‖T (PiLp.single 1 j (1 : 𝕜))‖ := fun s hs j ↦ by
    rw [Finset.mem_inter, mem_coordC11, mem_coordC21] at hs
    fin_cases j <;> [exact hs.1; exact hs.2]
  refine l1Fin_to_lInftyFin_preservesParallelPairs_of_cos_div T
    (fun j ↦ by fin_cases j <;> assumption) φ2 hφ2 fun Θ hΘ_r _ ↦ ?_
  have hcos_eq : ∀ r : Fin m,
      Real.cos (Θ 0 + φ2 r 0 - Θ 1 - φ2 r 1) = Real.cos ((Θ 1 - Θ 0) + φ r) := fun r ↦ by
    rw [show φ2 r 0 = 0 from rfl, show φ2 r 1 = φ r from rfl,
      show Θ 0 + 0 - Θ 1 - φ r = -(Θ 1 - Θ 0 + φ r) by ring, Real.cos_neg]
  rcases hcond with hfull | ⟨_, _, hCplx, hReal⟩
  · have h_univ : coordC11 T ∩ coordC21 T = Finset.univ := Finset.eq_univ_of_card _ (by simpa)
    obtain ⟨s, hs, hsmax⟩ := Finset.exists_mem_eq_sup' (h_univ ▸ Finset.univ_nonempty)
      (fun j ↦ Real.cos ((Θ 1 - Θ 0) + φ j))
    refine ⟨s, hmem s hs, fun r j l _ ↦ ?_⟩
    obtain ⟨rfl, rfl⟩ : j = 0 ∧ l = 1 := ⟨by omega, by omega⟩
    have hr_mem : r ∈ coordC11 T ∩ coordC21 T := h_univ ▸ Finset.mem_univ r
    rw [hcos_eq r, hcos_eq s]
    change alphaCoeff T r * Real.cos ((Θ 1 - Θ 0) + φ r) ≤ Real.cos ((Θ 1 - Θ 0) + φ s)
    rw [alphaCoeff_eq_one_of_mem T hr_mem hk0 hk1, one_mul, ← hsmax]
    exact Finset.le_sup' (fun k ↦ Real.cos ((Θ 1 - Θ 0) + φ k)) hr_mem
  · rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with hI | hI
    · obtain ⟨i, hi, j, hj, hci, hcj⟩ := hReal hI
      have hsi := sin_eq_zero_of_cos_eq_pm_one (Or.inl hci)
      have hsj := sin_eq_zero_of_cos_eq_pm_one (Or.inr hcj)
      obtain ⟨s, hs, hs1⟩ : ∃ s ∈ coordC11 T ∩ coordC21 T, Real.cos ((Θ 1 - Θ 0) + φ s) = 1 := by
        rcases hΘ_r hI 0 with h0' | h0' <;> rcases hΘ_r hI 1 with h1' | h1'
        · exact ⟨i, hi, by simp [h0', h1', hci]⟩
        · exact ⟨j, hj, by simp [h0', h1', Real.cos_add, hcj, hsj]⟩
        · exact ⟨j, hj, by simp [h0', h1', Real.cos_add, hcj, hsj]⟩
        · exact ⟨i, hi, by simp [h0', h1', hci]⟩
      refine ⟨s, hmem s hs, fun r a b _ ↦ ?_⟩
      obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 1 := ⟨by omega, by omega⟩
      rw [hcos_eq r, hcos_eq s, hs1]
      change alphaCoeff T r * Real.cos ((Θ 1 - Θ 0) + φ r) ≤ 1
      exact (le_abs_self _).trans <| by
        rw [abs_mul, abs_of_nonneg (alphaCoeff_nonneg T r)]
        simpa using mul_le_mul (alphaCoeff_le_one T r) (Real.abs_cos_le_one _)
          (abs_nonneg _) zero_le_one
    · obtain ⟨h_inter, _, hdom⟩ := hCplx
        (fun h0' ↦ by rw [h0', map_zero] at hI; exact zero_ne_one hI)
      obtain ⟨θ, hθ_mem, htrig⟩ := exists_mem_Ico_two_pi_trig_eq (Θ 1 - Θ 0)
      obtain ⟨s, hs, hsmax⟩ := Finset.exists_mem_eq_sup' h_inter (fun k ↦ Real.cos (θ + φ k))
      refine ⟨s, hmem s hs, fun r a b _ ↦ ?_⟩
      obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 1 := ⟨by omega, by omega⟩
      rw [hcos_eq r, hcos_eq s, ← (htrig (φ r)).1, ← (htrig (φ s)).1, ← hsmax]
      by_cases hr : r ∈ coordC11 T ∩ coordC21 T
      · change alphaCoeff T r * Real.cos (θ + φ r) ≤ maxCosInter T φ θ h_inter
        rw [alphaCoeff_eq_one_of_mem T hr hk0 hk1, one_mul]
        exact cos_le_maxCosInter T φ θ h_inter hr
      · exact (Finset.le_sup' (fun k ↦ alphaCoeff T k * Real.cos (θ + φ k))
          ((mem_coordC T).mpr hr)).trans (hdom θ hθ_mem)

/-- Variant of `\label{cor-03}` matching the literal `φ i = 0 ∧ φ j = Real.pi` real condition. -/
theorem l1Two_to_lInftyFin_preservesParallelPairs_of_card_or_phase [NeZero m]
    (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜))
    (hk0 : 0 < ‖T (PiLp.single 1 0 (1 : 𝕜))‖) (hk1 : 0 < ‖T (PiLp.single 1 1 (1 : 𝕜))‖)
    (h0 : ∀ i, T (PiLp.single 1 0 (1 : 𝕜)) i = (‖T (PiLp.single 1 0 (1 : 𝕜)) i‖ : 𝕜))
    (φ : Fin m → ℝ)
    (hφ : ∀ i, T (PiLp.single 1 1 (1 : 𝕜)) i =
      (‖T (PiLp.single 1 1 (1 : 𝕜)) i‖ : 𝕜) * rclikePhase 𝕜 (φ i))
    (hcond : (coordC11 T ∩ coordC21 T).card = m ∨
      (1 < (coordC11 T ∩ coordC21 T).card ∧ (coordC11 T ∩ coordC21 T).card < m ∧
        ((RCLike.I : 𝕜) ≠ 0 → ∃ (h_inter : (coordC11 T ∩ coordC21 T).Nonempty)
            (hC : (coordC T).Nonempty),
          ∀ θ ∈ Set.Ico 0 (2 * Real.pi),
            (coordC T).sup' hC (fun r ↦ alphaCoeff T r * Real.cos (θ + φ r)) ≤
              maxCosInter T φ θ h_inter) ∧
        ((RCLike.I : 𝕜) = 0 →
          ∃ i ∈ coordC11 T ∩ coordC21 T, ∃ j ∈ coordC11 T ∩ coordC21 T,
            φ i = 0 ∧ φ j = Real.pi))) :
    PreservesParallelPairs 𝕜 T := by
  refine l1Two_to_lInftyFin_preservesParallelPairs_of_card_or_cos T hk0 hk1 h0 φ hφ ?_
  rcases hcond with h1 | ⟨hgt, hlt, hCplx, hReal⟩
  · exact Or.inl h1
  · refine Or.inr ⟨hgt, hlt, hCplx, fun hI ↦ ?_⟩; obtain ⟨i, hi, j, hj, hφi, hφj⟩ := hReal hI
    exact ⟨i, hi, j, hj, by rw [hφi, Real.cos_zero], by rw [hφj, Real.cos_pi]⟩

/-- **Necessary condition in `ℒ(ℓ₁², ℓ_∞^m)`**: if `k₀, k₁ > 0`,
`(C₁₁ ∩ C₂₂) ∪ (C₁₂ ∩ C₂₁) ≠ ∅`, and `T` preserves parallel pairs, then `(1)` for each valid
angle `θ`, `max_{j ∈ C₁₁ ∩ C₂₁} cos(θ + φ_j) ≥ max_{s ∈ C₁₁ ∪ C₂₁} α_s cos(θ + φ_s)` and
`(2)` `|C₁₁ ∩ C₂₁| ≥ 2`. -/
theorem l1Two_to_lInftyFin_cos_union_le_and_two_le_card [NeZero m]
    (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜))
    (hk0 : 0 < ‖T (PiLp.single 1 0 (1 : 𝕜))‖) (hk1 : 0 < ‖T (PiLp.single 1 1 (1 : 𝕜))‖)
    (h0 : ∀ i, T (PiLp.single 1 0 (1 : 𝕜)) i = (‖T (PiLp.single 1 0 (1 : 𝕜)) i‖ : 𝕜))
    (φ : Fin m → ℝ)
    (hφ : ∀ i, T (PiLp.single 1 1 (1 : 𝕜)) i =
      (‖T (PiLp.single 1 1 (1 : 𝕜)) i‖ : 𝕜) * rclikePhase 𝕜 (φ i))
    (hnonempty : ((coordC11 T ∩ coordC22 T) ∪ (coordC12 T ∩ coordC21 T)).Nonempty)
    (hT : PreservesParallelPairs 𝕜 T) :
    (∃ h_inter : (coordC11 T ∩ coordC21 T).Nonempty,
      ∀ θ : ℝ,
        ((RCLike.I : 𝕜) ≠ 0 → θ ∈ Set.Ico 0 (2 * Real.pi)) →
        ((RCLike.I : 𝕜) = 0 → θ = 0 ∨ θ = Real.pi) →
        (coordC11 T ∪ coordC21 T).sup' (coordC11_union_coordC21_nonempty T)
          (fun s ↦ alphaCoeff T s * Real.cos (θ + φ s)) ≤ maxCosInter T φ θ h_inter) ∧
    2 ≤ (coordC11 T ∩ coordC21 T).card := by
  have h_inter := coordC11_inter_coordC21_nonempty_of_preservesParallelPairs T hT
  have h_ineq : ∀ θ : ℝ, ((RCLike.I : 𝕜) ≠ 0 → θ ∈ Set.Ico 0 (2 * Real.pi)) →
      ((RCLike.I : 𝕜) = 0 → θ = 0 ∨ θ = Real.pi) →
      (coordC11 T ∪ coordC21 T).sup' (coordC11_union_coordC21_nonempty T)
        (fun s ↦ alphaCoeff T s * Real.cos (θ + φ s)) ≤ maxCosInter T φ θ h_inter := by
    intro θ _ hθ_r; have hθ_norm : ‖rclikePhase 𝕜 θ‖ = 1 := norm_rclikePhase hθ_r
    rw [Finset.sup'_le_iff]; intro s hs_union
    by_cases hs_inter : s ∈ coordC11 T ∩ coordC21 T
    · rw [alphaCoeff_eq_one_of_mem T hs_inter hk0 hk1, one_mul]
      exact cos_le_maxCosInter T φ θ h_inter hs_inter
    · by_contra hlt; push Not at hlt
      rcases Finset.mem_union.mp hs_union with hs11 | hs21
      · refine not_alpha_cos_gt_of_norm_sq T hk0 hk1 φ θ h_inter hlt (coordC21 T)
          (fun j ↦ ‖T (PiLp.single 1 1 (1 : 𝕜)) j‖) (fun j ↦ ‖T (PiLp.single 1 0 (1 : 𝕜)) j‖)
          ‖T (PiLp.single 1 1 (1 : 𝕜))‖ ‖T (PiLp.single 1 0 (1 : 𝕜))‖ hk1 hk0 (mul_comm _ _)
          (fun _ ↦ norm_nonneg _) (fun j ↦ PiLp.norm_apply_le _ j)
          (fun j hj21 hj11 ↦ Finset.mem_inter.mpr ⟨(mem_coordC11 T).mpr hj11, hj21⟩)
          (by rw [mul_comm, (mem_coordC11 T).mp hs11]) ((mem_coordC11 T).mp hs11) fun x hx1 ↦ ?_
        have hp := (preservesParallelPairs_def 𝕜).mp hT (phaseVec 𝕜 x 1 θ) (phaseVec 𝕜 0 1 θ)
          (isParallelPair_finTwo_nonneg_phase (by linarith) zero_le_one le_rfl zero_le_one
            hθ_norm)
        rw [show phaseVec 𝕜 0 1 θ = rclikePhase 𝕜 θ • (PiLp.single 1 1 (1 : 𝕜) :
          PiLp 1 (fun _ : Fin 2 ↦ 𝕜)) by ext k; fin_cases k <;> simp [phaseVec], map_smul] at hp
        obtain ⟨j, hjv, hj1⟩ := PiLp.isParallelPair_top_rclike_iff.mp
          ((isParallelPair_smul_right_iff (norm_ne_zero_iff.mp (by simp [hθ_norm]))).mp hp)
        have hsq := pow_le_pow_left₀ (norm_nonneg _)
          (hjv ▸ PiLp.norm_apply_le (T (phaseVec 𝕜 x 1 θ)) s) 2
        rw [norm_sq_piLp_finTwo_apply T φ h0 hφ x 1 θ hθ_norm s,
          norm_sq_piLp_finTwo_apply T φ h0 hφ x 1 θ hθ_norm j] at hsq
        exact ⟨j, (mem_coordC21 T).mpr hj1, hj1, by linarith⟩
      · refine not_alpha_cos_gt_of_norm_sq T hk0 hk1 φ θ h_inter hlt (coordC11 T)
          (fun j ↦ ‖T (PiLp.single 1 0 (1 : 𝕜)) j‖) (fun j ↦ ‖T (PiLp.single 1 1 (1 : 𝕜)) j‖)
          ‖T (PiLp.single 1 0 (1 : 𝕜))‖ ‖T (PiLp.single 1 1 (1 : 𝕜))‖ hk0 hk1 rfl
          (fun _ ↦ norm_nonneg _) (fun j ↦ PiLp.norm_apply_le _ j)
          (fun j hj11 hj21 ↦ Finset.mem_inter.mpr ⟨hj11, (mem_coordC21 T).mpr hj21⟩)
          (by rw [(mem_coordC21 T).mp hs21]) ((mem_coordC21 T).mp hs21) fun x hx1 ↦ ?_
        have hp := (preservesParallelPairs_def 𝕜).mp hT (phaseVec 𝕜 1 x θ) (phaseVec 𝕜 1 0 θ)
          (isParallelPair_finTwo_nonneg_phase zero_le_one (by linarith) zero_le_one le_rfl
            hθ_norm)
        rw [show phaseVec 𝕜 1 0 θ = (PiLp.single 1 0 (1 : 𝕜) :
          PiLp 1 (fun _ : Fin 2 ↦ 𝕜)) by ext k; fin_cases k <;> simp [phaseVec]] at hp
        obtain ⟨j, hjv, hj0⟩ := PiLp.isParallelPair_top_rclike_iff.mp hp
        have hsq := pow_le_pow_left₀ (norm_nonneg _)
          (hjv ▸ PiLp.norm_apply_le (T (phaseVec 𝕜 1 x θ)) s) 2
        rw [norm_sq_piLp_finTwo_apply T φ h0 hφ 1 x θ hθ_norm s,
          norm_sq_piLp_finTwo_apply T φ h0 hφ 1 x θ hθ_norm j] at hsq
        exact ⟨j, (mem_coordC11 T).mpr hj0, hj0, by linarith⟩
  refine ⟨⟨h_inter, h_ineq⟩, ?_⟩; by_contra hlt2
  have hcard1 : (coordC11 T ∩ coordC21 T).card = 1 :=
    Nat.le_antisymm (Nat.lt_succ_iff.mp (lt_of_not_ge hlt2)) (Finset.card_pos.mpr h_inter)
  obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp hcard1
  have hi_mem : i ∈ coordC11 T ∩ coordC21 T := hi_eq ▸ Finset.mem_singleton_self i
  obtain ⟨s, hs⟩ := hnonempty
  obtain ⟨hs_union, hsC⟩ := mem_union_and_coordC_of_mem_symmDiff T hs
  have hα_lt := alphaCoeff_lt_one_of_mem_coordC T hsC hk0 hk1; have hα_nn := alphaCoeff_nonneg T s
  have contra_θ : ∀ θ : ℝ, ((RCLike.I : 𝕜) ≠ 0 → θ ∈ Set.Ico 0 (2 * Real.pi)) →
      ((RCLike.I : 𝕜) = 0 → θ = 0 ∨ θ = Real.pi) →
      Real.cos (θ + φ i) < alphaCoeff T s * Real.cos (θ + φ s) → False := fun θ hc hr hlt ↦ by
    have h2 := (Finset.le_sup' (fun k ↦ alphaCoeff T k * Real.cos (θ + φ k)) hs_union).trans
      (h_ineq θ hc hr)
    have hmax_i : maxCosInter T φ θ h_inter = Real.cos (θ + φ i) := by simp [maxCosInter, hi_eq]
    linarith
  rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with hI | hI
  · have hpm := cos_eq_one_or_neg_one_of_I_eq_zero T φ hφ hI (norm_ne_zero_iff.mp
      (by rw [(mem_coordC21 T).mp (Finset.mem_inter.mp hi_mem).2]; exact hk1.ne'))
    have hsin_i := sin_eq_zero_of_cos_eq_pm_one hpm
    rcases hpm with hci | hci
    · refine contra_θ Real.pi (fun hne ↦ absurd hI hne) (fun _ ↦ Or.inr rfl) ?_
      rw [Real.cos_add, Real.cos_pi, Real.sin_pi, hci]
      nlinarith [Real.neg_one_le_cos (Real.pi + φ s)]
    · refine contra_θ 0 (fun hne ↦ absurd hI hne) (fun _ ↦ Or.inl rfl) ?_
      rw [zero_add, hci]; nlinarith [Real.neg_one_le_cos (0 + φ s)]
  · have hIne : (RCLike.I : 𝕜) ≠ 0 := fun h0' ↦ by rw [h0', map_zero] at hI; exact zero_ne_one hI
    let c := Real.cos (φ i) - alphaCoeff T s * Real.cos (φ s)
    let d := Real.sin (φ i) - alphaCoeff T s * Real.sin (φ s)
    have hcd_ne : c ≠ 0 ∨ d ≠ 0 := by
      by_contra h00; push Not at h00
      have hsq : Real.cos (φ i) ^ 2 + Real.sin (φ i) ^ 2 =
          alphaCoeff T s ^ 2 * (Real.cos (φ s) ^ 2 + Real.sin (φ s) ^ 2) := by
        rw [sub_eq_zero.mp h00.1, sub_eq_zero.mp h00.2]; ring
      rw [Real.cos_sq_add_sin_sq, Real.cos_sq_add_sin_sq, mul_one] at hsq; nlinarith
    have hdiff : ∀ θ : ℝ, Real.cos (θ + φ i) - alphaCoeff T s * Real.cos (θ + φ s) =
        Real.cos θ * c - Real.sin θ * d := fun θ ↦ by
      rw [Real.cos_add, Real.cos_add]; dsimp [c, d]; ring
    have hc_mem : ∀ θ : ℝ, 0 ≤ θ → θ < 2 * Real.pi →
        ((RCLike.I : 𝕜) ≠ 0 → θ ∈ Set.Ico 0 (2 * Real.pi)) := fun θ h0 h2 _ ↦ ⟨h0, h2⟩
    have hr_abs : ∀ {θ : ℝ}, ((RCLike.I : 𝕜) = 0 → θ = 0 ∨ θ = Real.pi) :=
      fun h0' ↦ absurd h0' hIne
    rcases lt_trichotomy c 0 with hc | hc | hc
    · exact contra_θ 0 (hc_mem 0 le_rfl (by positivity)) hr_abs
        (by have := hdiff 0; rw [Real.cos_zero, Real.sin_zero] at this; linarith)
    · rcases lt_or_gt_of_ne (hcd_ne.resolve_left (not_not.mpr hc)) with hd | hd
      · have h3 : Real.cos (3 * Real.pi / 2) = 0 ∧ Real.sin (3 * Real.pi / 2) = -1 := by
          rw [show (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi by ring,
            Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
        exact contra_θ (3 * Real.pi / 2)
          (hc_mem _ (by positivity) (by linarith [Real.pi_pos])) hr_abs
          (by have := hdiff (3 * Real.pi / 2); rw [h3.1, h3.2] at this; linarith)
      · exact contra_θ (Real.pi / 2)
          (hc_mem _ (by positivity) (by linarith [Real.pi_pos])) hr_abs
          (by have := hdiff (Real.pi / 2); rw [Real.cos_pi_div_two, Real.sin_pi_div_two] at this
              linarith)
    · exact contra_θ Real.pi (hc_mem _ Real.pi_pos.le (by linarith [Real.pi_pos])) hr_abs
        (by have := hdiff Real.pi; rw [Real.cos_pi, Real.sin_pi] at this; linarith)

/-- **Characterization when `C₁₂ ∩ C₂₂ = ∅`**: assuming `k₀, k₁ > 0`,
`C.Nonempty`, and `C₁₂ ∩ C₂₂ = ∅`, `T` preserves parallel pairs if and only if `(1)` `(eq-gen)`
holds (over `ℂ`) or `∃ i, j ∈ C₁₁ ∩ C₂₁` with `cos φ_i = 1, cos φ_j = -1` (over `ℝ`), and `(2)`
`2 ≤ |C₁₁ ∩ C₂₁|`. -/
theorem l1Two_to_lInftyFin_preservesParallelPairs_iff_of_inter_empty [NeZero m]
    (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜))
    (hk0 : 0 < ‖T (PiLp.single 1 0 (1 : 𝕜))‖) (hk1 : 0 < ‖T (PiLp.single 1 1 (1 : 𝕜))‖)
    (h0 : ∀ i, T (PiLp.single 1 0 (1 : 𝕜)) i = (‖T (PiLp.single 1 0 (1 : 𝕜)) i‖ : 𝕜))
    (φ : Fin m → ℝ)
    (hφ : ∀ i, T (PiLp.single 1 1 (1 : 𝕜)) i =
      (‖T (PiLp.single 1 1 (1 : 𝕜)) i‖ : 𝕜) * rclikePhase 𝕜 (φ i))
    (hC : (coordC T).Nonempty) (h1222 : coordC12 T ∩ coordC22 T = ∅) :
    PreservesParallelPairs 𝕜 T ↔
      (((RCLike.I : 𝕜) ≠ 0 → ∃ h_inter : (coordC11 T ∩ coordC21 T).Nonempty,
          ∀ θ ∈ Set.Ico 0 (2 * Real.pi),
            (coordC T).sup' hC (fun s ↦ alphaCoeff T s * Real.cos (θ + φ s)) ≤
              maxCosInter T φ θ h_inter) ∧
        ((RCLike.I : 𝕜) = 0 →
          ∃ i ∈ coordC11 T ∩ coordC21 T, ∃ j ∈ coordC11 T ∩ coordC21 T,
            Real.cos (φ i) = 1 ∧ Real.cos (φ j) = -1)) ∧
      2 ≤ (coordC11 T ∩ coordC21 T).card := by
  have hC_eq : coordC T = (coordC11 T ∩ coordC22 T) ∪ (coordC12 T ∩ coordC21 T) := by
    rw [coordC_eq_union, h1222, Finset.union_empty]
  have hC_sub : coordC T ⊆ coordC11 T ∪ coordC21 T := fun s hs ↦ by
    rw [hC_eq, Finset.mem_union] at hs
    exact hs.elim (fun h1 ↦ Finset.mem_union_left _ (Finset.mem_inter.mp h1).1)
      (fun h2 ↦ Finset.mem_union_right _ (Finset.mem_inter.mp h2).2)
  constructor
  · intro hT
    obtain ⟨⟨h_inter, h_ineq⟩, hcard⟩ :=
      l1Two_to_lInftyFin_cos_union_le_and_two_le_card T hk0 hk1 h0 φ hφ (hC_eq ▸ hC) hT
    refine ⟨⟨fun hIne ↦ ⟨h_inter, fun θ hθ ↦ ?_⟩, fun hI ↦ ?_⟩, hcard⟩
    · exact (Finset.sup'_le hC _ fun s hs ↦ Finset.le_sup'
        (fun k ↦ alphaCoeff T k * Real.cos (θ + φ k)) (hC_sub hs)).trans
        (h_ineq θ (fun _ ↦ hθ) (fun h0' ↦ absurd h0' hIne))
    · obtain ⟨s, hsC⟩ := hC; have hs_u := hC_sub hsC
      have hα_lt := alphaCoeff_lt_one_of_mem_coordC T hsC hk0 hk1
      have hα_nn := alphaCoeff_nonneg T s
      have hpm : ∀ j ∈ coordC11 T ∩ coordC21 T, Real.cos (φ j) = 1 ∨ Real.cos (φ j) = -1 :=
        fun j hj ↦ cos_eq_one_or_neg_one_of_I_eq_zero T φ hφ hI (norm_ne_zero_iff.mp
          (by rw [(mem_coordC21 T).mp (Finset.mem_inter.mp hj).2]; exact hk1.ne'))
      have hex_one : ∀ θ : ℝ, (θ = 0 ∨ θ = Real.pi) →
          ∃ i ∈ coordC11 T ∩ coordC21 T, Real.cos (θ + φ i) = 1 := fun θ hθ ↦ by
        by_contra hno; push Not at hno
        have h2 := (Finset.le_sup' (fun k ↦ alphaCoeff T k * Real.cos (θ + φ k)) hs_u).trans
          (h_ineq θ (fun hne ↦ absurd hI hne) (fun _ ↦ hθ))
        have hmax : maxCosInter T φ θ h_inter ≤ -1 := (maxCosInter_le_iff T φ θ h_inter).mpr
          fun j hj ↦ by
            have hc := hpm j hj; have hs0 := sin_eq_zero_of_cos_eq_pm_one hc
            have h1 : Real.cos (θ + φ j) = 1 ∨ Real.cos (θ + φ j) = -1 := by
              rw [Real.cos_add, hs0, mul_zero, sub_zero]
              rcases hθ with rfl | rfl <;> rcases hc with h | h <;> simp [h]
            rw [h1.resolve_left (hno j hj)]
        nlinarith [Real.neg_one_le_cos (θ + φ s)]
      obtain ⟨i, hi, hci⟩ := hex_one 0 (Or.inl rfl)
      obtain ⟨j, hj, hcj⟩ := hex_one Real.pi (Or.inr rfl)
      rw [zero_add] at hci; rw [Real.cos_add, Real.cos_pi, Real.sin_pi] at hcj
      exact ⟨i, hi, j, hj, hci, by linarith⟩
  · rintro ⟨⟨hCplx, hReal⟩, hcard⟩
    have hltm : (coordC11 T ∩ coordC21 T).card < m := by
      have hpos := Finset.card_pos.mpr hC
      rw [coordC, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ] at hpos
      have hle := Finset.card_le_univ (coordC11 T ∩ coordC21 T)
      rw [Fintype.card_fin] at hpos hle; omega
    exact l1Two_to_lInftyFin_preservesParallelPairs_of_card_or_cos T hk0 hk1 h0 φ hφ
      (Or.inr ⟨by omega, hltm, fun hIne ↦ let ⟨hi, hd⟩ := hCplx hIne; ⟨hi, hC, hd⟩, hReal⟩)

/-- **Necessary discriminant condition on `C₁₂ ∩ C₂₂`**: if `T` preserves
parallel pairs, `k₀, k₁ > 0`, and `r ∈ B_θ`, then `β_r² - ζ_r η_r ≤ 0`. -/
theorem l1Two_to_lInftyFin_discriminant_le_zero_of_mem_coordBTheta [NeZero m]
    (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜))
    (hk0 : 0 < ‖T (PiLp.single 1 0 (1 : 𝕜))‖) (hk1 : 0 < ‖T (PiLp.single 1 1 (1 : 𝕜))‖)
    (h0 : ∀ i, T (PiLp.single 1 0 (1 : 𝕜)) i = (‖T (PiLp.single 1 0 (1 : 𝕜)) i‖ : 𝕜))
    (φ : Fin m → ℝ)
    (hφ : ∀ i, T (PiLp.single 1 1 (1 : 𝕜)) i =
      (‖T (PiLp.single 1 1 (1 : 𝕜)) i‖ : 𝕜) * rclikePhase 𝕜 (φ i))
    (hT : PreservesParallelPairs 𝕜 T) (θ : ℝ)
    (hθ_c : (RCLike.I : 𝕜) ≠ 0 → θ ∈ Set.Ico 0 (2 * Real.pi))
    (hθ_r : (RCLike.I : 𝕜) = 0 → θ = 0 ∨ θ = Real.pi)
    (h_inter : (coordC11 T ∩ coordC21 T).Nonempty)
    {r : Fin m} (hr : r ∈ coordBTheta T φ θ h_inter) :
    betaCoeff T φ θ h_inter r ^ 2 - zetaCoeff T r * etaCoeff T r ≤ 0 := by
  have hζ_neg := zetaCoeff_neg_of_mem_coordC12 T
    (Finset.mem_inter.mp ((mem_coordBTheta T φ θ h_inter).mp hr).1).1
  have hβ_neg := betaCoeff_neg_of_mem_coordBTheta T φ θ h_inter hk0 hk1 hr
  by_contra hpos; push Not at hpos
  let x : ℝ := betaCoeff T φ θ h_inter r / zetaCoeff T r
  have hx_pos : 0 < x := div_pos_of_neg_of_neg hβ_neg hζ_neg
  have hquad_pos : 0 < zetaCoeff T r * x ^ 2 - 2 * x * betaCoeff T φ θ h_inter r +
      etaCoeff T r := by
    rw [show zetaCoeff T r * x ^ 2 - 2 * x * betaCoeff T φ θ h_inter r + etaCoeff T r =
        (betaCoeff T φ θ h_inter r ^ 2 - zetaCoeff T r * etaCoeff T r) / (-zetaCoeff T r) by
      dsimp [x]; field_simp [hζ_neg.ne]; ring]
    exact div_pos hpos (neg_pos.mpr hζ_neg)
  have hθ_norm := norm_rclikePhase hθ_r
  obtain ⟨j, hj⟩ := coordATheta_nonempty T φ θ h_inter
  obtain ⟨hj_inter, hj_max⟩ := (mem_coordATheta T φ θ h_inter).mp hj
  obtain ⟨hj11, hj21⟩ := Finset.mem_inter.mp hj_inter
  let v := phaseVec 𝕜 x 1 θ
  have h_rj : ‖T v j‖ < ‖T v r‖ := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) <| by
    rw [norm_sq_piLp_finTwo_apply T φ h0 hφ x 1 θ hθ_norm j,
      norm_sq_piLp_finTwo_apply T φ h0 hφ x 1 θ hθ_norm r,
      (mem_coordC11 T).mp hj11, (mem_coordC21 T).mp hj21, hj_max]
    rw [betaCoeff_def, zetaCoeff_def, etaCoeff_def] at hquad_pos; linarith
  have h_union_le : ∀ i ∈ coordC11 T ∪ coordC21 T,
      alphaCoeff T i * Real.cos (θ + φ i) ≤ Real.cos (θ + φ j) := by
    rw [hj_max]
    by_cases hne : ((coordC11 T ∩ coordC22 T) ∪ (coordC12 T ∩ coordC21 T)).Nonempty
    · obtain ⟨⟨_, h_ineq⟩, _⟩ :=
        l1Two_to_lInftyFin_cos_union_le_and_two_le_card T hk0 hk1 h0 φ hφ hne hT
      exact fun i hi ↦ (Finset.le_sup' (fun k ↦ alphaCoeff T k * Real.cos (θ + φ k)) hi).trans
        (h_ineq θ hθ_c hθ_r)
    · intro i hi; have hi_i := mem_inter_of_symmDiff_empty T
        (Finset.not_nonempty_iff_eq_empty.mp hne) hi
      rw [alphaCoeff_eq_one_of_mem T hi_i hk0 hk1, one_mul]
      exact cos_le_maxCosInter T φ θ h_inter hi_i
  have h_ji : ∀ i ∈ coordC11 T ∪ coordC21 T, ‖T v i‖ ≤ ‖T v j‖ := fun i hi ↦
    le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) <| by
      rw [norm_sq_piLp_finTwo_apply T φ h0 hφ x 1 θ hθ_norm i,
        norm_sq_piLp_finTwo_apply T φ h0 hφ x 1 θ hθ_norm j,
        (mem_coordC11 T).mp hj11, (mem_coordC21 T).mp hj21]
      exact quad_le_of_alpha_cos_le T hk0 hk1 φ θ _ hx_pos.le zero_le_one (h_union_le i hi)
  have hpar_dom : IsParallelPair 𝕜 (PiLp.single 1 0 (1 : 𝕜) : PiLp 1 (fun _ : Fin 2 ↦ 𝕜)) v := by
    rw [show (PiLp.single 1 0 (1 : 𝕜) : PiLp 1 (fun _ : Fin 2 ↦ 𝕜)) = phaseVec 𝕜 1 0 θ by
      ext k; fin_cases k <;> simp [phaseVec]]
    exact isParallelPair_finTwo_nonneg_phase zero_le_one le_rfl hx_pos.le zero_le_one hθ_norm
  obtain ⟨i, hi_e0, hi_vx⟩ := PiLp.isParallelPair_top_rclike_iff.mp
    ((preservesParallelPairs_def 𝕜).mp hT _ _ hpar_dom)
  exact not_lt_of_ge ((hi_vx ▸ PiLp.norm_apply_le (T v) r).trans
    (h_ji i (Finset.mem_union_left _ ((mem_coordC11 T).mpr hi_e0)))) h_rj

private lemma l1Two_to_lInftyFin_complex_isParallelPair_of_both_ne_zero [NeZero m]
    (T : PiLp 1 (fun _ : Fin 2 ↦ ℂ) →L[ℂ] PiLp ∞ (fun _ : Fin m ↦ ℂ))
    (hk0 : 0 < ‖T (PiLp.single 1 0 (1 : ℂ))‖) (hk1 : 0 < ‖T (PiLp.single 1 1 (1 : ℂ))‖)
    (h0 : ∀ i, T (PiLp.single 1 0 (1 : ℂ)) i = (‖T (PiLp.single 1 0 (1 : ℂ)) i‖ : ℂ))
    (φ : Fin m → ℝ)
    (hφ : ∀ i, T (PiLp.single 1 1 (1 : ℂ)) i =
      (‖T (PiLp.single 1 1 (1 : ℂ)) i‖ : ℂ) * rclikePhase ℂ (φ i))
    (h_inter : (coordC11 T ∩ coordC21 T).Nonempty)
    (hpart1 : ((coordC11 T ∩ coordC22 T) ∪ (coordC12 T ∩ coordC21 T)).Nonempty →
      2 ≤ (coordC11 T ∩ coordC21 T).card ∧
      ∃ h_inter' : (coordC11 T ∩ coordC21 T).Nonempty,
        ∀ θ ∈ Set.Ico 0 (2 * Real.pi),
          (coordC11 T ∪ coordC21 T).sup' (coordC11_union_coordC21_nonempty T)
            (fun s ↦ alphaCoeff T s * Real.cos (θ + φ s)) ≤ maxCosInter T φ θ h_inter')
    (hpart2 : (coordC12 T ∩ coordC22 T).Nonempty →
      ∃ h_inter' : (coordC11 T ∩ coordC21 T).Nonempty,
        ∀ θ ∈ Set.Ico 0 (2 * Real.pi),
          coordBTheta T φ θ h_inter' = ∅ ∨
            ∀ r ∈ coordBTheta T φ θ h_inter',
              betaCoeff T φ θ h_inter' r ^ 2 - zetaCoeff T r * etaCoeff T r ≤ 0)
    {x y : PiLp 1 (fun _ : Fin 2 ↦ ℂ)} (hxy : IsParallelPair ℂ x y)
    (hx0 : x 0 ≠ 0) (hx1 : x 1 ≠ 0) : IsParallelPair ℂ (T x) (T y) := by
  obtain ⟨μ, u₀, θ, hμ, hu₀, _, hθ_c, hx_eq, hμy_eq⟩ := piLp_finTwo_polar_pair hxy hx0 hx1
  have hu₀_ne : u₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hu₀]; exact one_ne_zero)
  have hμ_ne : μ ≠ 0 := norm_ne_zero_iff.mp (by rw [hμ]; exact one_ne_zero)
  have hθ_norm : ‖rclikePhase ℂ θ‖ = 1 :=
    norm_rclikePhase (fun h0' ↦ absurd h0' Complex.I_ne_zero)
  obtain ⟨j, hj⟩ := coordATheta_nonempty T φ θ h_inter
  obtain ⟨hj_inter, hj_max⟩ := (mem_coordATheta T φ θ h_inter).mp hj
  obtain ⟨hj11, hj21⟩ := Finset.mem_inter.mp hj_inter
  have h_dom : ∀ (a b : ℝ), 0 ≤ a → 0 ≤ b → ∀ s : Fin m,
      ‖T (phaseVec ℂ a b θ) s‖ ≤ ‖T (phaseVec ℂ a b θ) j‖ := fun a b ha hb s ↦ by
    refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
    rw [norm_sq_piLp_finTwo_apply T φ h0 hφ a b θ hθ_norm s,
      norm_sq_piLp_finTwo_apply T φ h0 hφ a b θ hθ_norm j,
      (mem_coordC11 T).mp hj11, (mem_coordC21 T).mp hj21, hj_max]
    by_cases hsB : s ∈ coordBTheta T φ θ h_inter
    · have hs1222 := ((mem_coordBTheta T φ θ h_inter).mp hsB).1
      have hζ_neg := zetaCoeff_neg_of_mem_coordC12 T (Finset.mem_inter.mp hs1222).1
      have hdisc : betaCoeff T φ θ h_inter s ^ 2 - zetaCoeff T s * etaCoeff T s ≤ 0 :=
        ((hpart2 ⟨s, hs1222⟩).2 θ (hθ_c Complex.I_ne_zero)).elim
          (fun hB0 ↦ absurd (hB0 ▸ hsB) (Finset.notMem_empty s)) (fun hBa ↦ hBa s hsB)
      have hid : (-zetaCoeff T s) * ((-zetaCoeff T s) * a ^ 2 +
          2 * betaCoeff T φ θ h_inter s * a * b + (-etaCoeff T s) * b ^ 2) =
          ((-zetaCoeff T s) * a + betaCoeff T φ θ h_inter s * b) ^ 2 +
            (zetaCoeff T s * etaCoeff T s - betaCoeff T φ θ h_inter s ^ 2) * b ^ 2 := by ring
      have hdiff_nn := nonneg_of_mul_nonneg_right (hid ▸ add_nonneg (sq_nonneg _)
        (mul_nonneg (by linarith) (sq_nonneg _))) (neg_pos.mpr hζ_neg)
      rw [betaCoeff_def, zetaCoeff_def, etaCoeff_def] at hdiff_nn; linarith
    · have hs_le : alphaCoeff T s * Real.cos (θ + φ s) ≤ maxCosInter T φ θ h_inter := by
        rcases mem_coordC11_or_mem_coordC12 T s with hs11 | hs12 <;>
          rcases mem_coordC21_or_mem_coordC22 T s with hs21 | hs22
        · rw [alphaCoeff_eq_one_of_mem T (Finset.mem_inter.mpr ⟨hs11, hs21⟩) hk0 hk1, one_mul]
          exact cos_le_maxCosInter T φ θ h_inter (Finset.mem_inter.mpr ⟨hs11, hs21⟩)
        · exact (Finset.le_sup' (fun k ↦ alphaCoeff T k * Real.cos (θ + φ k))
            (Finset.mem_union_left _ hs11)).trans ((hpart1 ⟨s, Finset.mem_union_left _
              (Finset.mem_inter.mpr ⟨hs11, hs22⟩)⟩).2.2 θ (hθ_c Complex.I_ne_zero))
        · exact (Finset.le_sup' (fun k ↦ alphaCoeff T k * Real.cos (θ + φ k))
            (Finset.mem_union_right _ hs21)).trans ((hpart1 ⟨s, Finset.mem_union_right _
              (Finset.mem_inter.mpr ⟨hs12, hs21⟩)⟩).2.2 θ (hθ_c Complex.I_ne_zero))
        · by_contra hgt; push Not at hgt
          exact hsB ((mem_coordBTheta T φ θ h_inter).mpr ⟨Finset.mem_inter.mpr ⟨hs12, hs22⟩, hgt⟩)
      exact quad_le_of_alpha_cos_le T hk0 hk1 φ θ _ ha hb hs_le
  have hnorm_j : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      ‖T (phaseVec ℂ a b θ) j‖ = ‖T (phaseVec ℂ a b θ)‖ := fun a b ha hb ↦
    le_antisymm (PiLp.norm_apply_le _ j)
      (by rw [PiLp.norm_eq_ciSup]; exact ciSup_le (h_dom a b ha hb))
  have hpar_xy : IsParallelPair ℂ (T x) (T (μ • y)) := by
    rw [hx_eq, hμy_eq, map_smul, map_smul]
    exact (isParallelPair_smul_left_iff hu₀_ne).mpr ((isParallelPair_smul_right_iff hu₀_ne).mpr
      (PiLp.isParallelPair_top_rclike_iff.mpr ⟨j, hnorm_j _ _ (norm_nonneg _) (norm_nonneg _),
        hnorm_j _ _ (norm_nonneg _) (norm_nonneg _)⟩))
  rw [map_smul] at hpar_xy; exact (isParallelPair_smul_right_iff hμ_ne).mp hpar_xy

/-- **Full complex characterization in `ℒ(ℓ₁², ℓ_∞^m)`**: assuming `k₀, k₁ > 0`
and column-0 nonnegative normalization, `T : ℓ₁² →L[ℂ] ℓ_∞^m` preserves parallel pairs if and
only if `(1)` whenever `(C₁₁ ∩ C₂₂) ∪ (C₁₂ ∩ C₂₁) ≠ ∅`, `2 ≤ |C₁₁ ∩ C₂₁|` and `(eq-06)` holds
on `[0, 2π)`, and `(2)` whenever `C₁₂ ∩ C₂₂ ≠ ∅`, for each `θ ∈ [0, 2π)` either `B_θ = ∅` or
`β_r² - ζ_r η_r ≤ 0` for all `r ∈ B_θ`. -/
theorem l1Two_to_lInftyFin_complex_preservesParallelPairs_iff [NeZero m]
    (T : PiLp 1 (fun _ : Fin 2 ↦ ℂ) →L[ℂ] PiLp ∞ (fun _ : Fin m ↦ ℂ))
    (hk0 : 0 < ‖T (PiLp.single 1 0 (1 : ℂ))‖) (hk1 : 0 < ‖T (PiLp.single 1 1 (1 : ℂ))‖)
    (h0 : ∀ i, T (PiLp.single 1 0 (1 : ℂ)) i = (‖T (PiLp.single 1 0 (1 : ℂ)) i‖ : ℂ))
    (φ : Fin m → ℝ)
    (hφ : ∀ i, T (PiLp.single 1 1 (1 : ℂ)) i =
      (‖T (PiLp.single 1 1 (1 : ℂ)) i‖ : ℂ) * rclikePhase ℂ (φ i)) :
    PreservesParallelPairs ℂ T ↔
      (((coordC11 T ∩ coordC22 T) ∪ (coordC12 T ∩ coordC21 T)).Nonempty →
        2 ≤ (coordC11 T ∩ coordC21 T).card ∧
        ∃ h_inter : (coordC11 T ∩ coordC21 T).Nonempty,
          ∀ θ ∈ Set.Ico 0 (2 * Real.pi),
            (coordC11 T ∪ coordC21 T).sup' (coordC11_union_coordC21_nonempty T)
              (fun s ↦ alphaCoeff T s * Real.cos (θ + φ s)) ≤ maxCosInter T φ θ h_inter) ∧
      ((coordC12 T ∩ coordC22 T).Nonempty →
        ∃ h_inter : (coordC11 T ∩ coordC21 T).Nonempty,
          ∀ θ ∈ Set.Ico 0 (2 * Real.pi),
            coordBTheta T φ θ h_inter = ∅ ∨
              ∀ r ∈ coordBTheta T φ θ h_inter,
                betaCoeff T φ θ h_inter r ^ 2 - zetaCoeff T r * etaCoeff T r ≤ 0) := by
  constructor
  · intro hT
    have h_inter := coordC11_inter_coordC21_nonempty_of_preservesParallelPairs T hT
    refine ⟨fun hne ↦ ?_, fun _ ↦ ⟨h_inter, fun θ hθ ↦ Or.inr fun r hr ↦ ?_⟩⟩
    · obtain ⟨⟨h_inter', h_ineq⟩, hcard⟩ :=
        l1Two_to_lInftyFin_cos_union_le_and_two_le_card T hk0 hk1 h0 φ hφ hne hT
      exact ⟨hcard, h_inter', fun θ hθ ↦
        h_ineq θ (fun _ ↦ hθ) (fun h0' ↦ absurd h0' Complex.I_ne_zero)⟩
    · exact l1Two_to_lInftyFin_discriminant_le_zero_of_mem_coordBTheta T hk0 hk1 h0 φ hφ hT θ
        (fun _ ↦ hθ) (fun h0' ↦ absurd h0' Complex.I_ne_zero) h_inter hr
  · rintro ⟨hpart1, hpart2⟩
    have h_inter : (coordC11 T ∩ coordC21 T).Nonempty := by
      by_cases hne : ((coordC11 T ∩ coordC22 T) ∪ (coordC12 T ∩ coordC21 T)).Nonempty
      · exact Finset.card_pos.mp (by linarith [(hpart1 hne).1])
      · exact coordC11_inter_coordC21_nonempty_of_union_eq_empty T
          (Finset.not_nonempty_iff_eq_empty.mp hne)
    rw [preservesParallelPairs_def]; intro x y hxy
    by_cases hx : x 0 ≠ 0 ∧ x 1 ≠ 0
    · exact l1Two_to_lInftyFin_complex_isParallelPair_of_both_ne_zero T hk0 hk1 h0 φ hφ
        h_inter hpart1 hpart2 hxy hx.1 hx.2
    · by_cases hy : y 0 ≠ 0 ∧ y 1 ≠ 0
      · exact (l1Two_to_lInftyFin_complex_isParallelPair_of_both_ne_zero T hk0 hk1 h0 φ hφ
          h_inter hpart1 hpart2 hxy.symm hy.1 hy.2).symm
      · rw [not_and_or, not_not, not_not] at hx hy; obtain ⟨j, hj⟩ := h_inter
        exact PiLp.isParallelPair_top_rclike_iff.mpr
          ⟨j, norm_apply_eq_norm_of_coord_eq_zero T hj x hx,
            norm_apply_eq_norm_of_coord_eq_zero T hj y hy⟩

/-- **Full real characterization in `ℒ(ℓ₁², ℓ_∞^m)`**: assuming `k₀, k₁ > 0`
and column-0 nonnegative normalization, `T : ℓ₁² →L[ℝ] ℓ_∞^m` preserves parallel pairs if and
only if either `cos φ_i = 1` and `cos φ_j = -1` for some `i, j ∈ C₁₁ ∩ C₂₁`, or else
`(1)` `cos φ_i = cos φ_j` on `C₁₁ ∩ C₂₁`, `(2)` `(C₁₁ ∩ C₂₂) ∪ (C₁₂ ∩ C₂₁) = ∅`, and
`(3)` every row `r ∈ C₁₂ ∩ C₂₂` either vanishes or satisfies `‖t_{r,1}‖ k₀ = ‖t_{r,0}‖ k₁` and
`cos φ_r = cos φ_i` for some `i ∈ C₁₁ ∩ C₂₁`. -/
theorem l1Two_to_lInftyFin_real_preservesParallelPairs_iff [NeZero m]
    (T : PiLp 1 (fun _ : Fin 2 ↦ ℝ) →L[ℝ] PiLp ∞ (fun _ : Fin m ↦ ℝ))
    (hk0 : 0 < ‖T (PiLp.single 1 0 (1 : ℝ))‖) (hk1 : 0 < ‖T (PiLp.single 1 1 (1 : ℝ))‖)
    (h0 : ∀ i, T (PiLp.single 1 0 (1 : ℝ)) i = ‖T (PiLp.single 1 0 (1 : ℝ)) i‖)
    (φ : Fin m → ℝ)
    (hφ : ∀ i, T (PiLp.single 1 1 (1 : ℝ)) i = ‖T (PiLp.single 1 1 (1 : ℝ)) i‖ * Real.cos (φ i)) :
    PreservesParallelPairs ℝ T ↔
      (∃ i ∈ coordC11 T ∩ coordC21 T, ∃ j ∈ coordC11 T ∩ coordC21 T,
        Real.cos (φ i) = 1 ∧ Real.cos (φ j) = -1) ∨
      ((∀ i ∈ coordC11 T ∩ coordC21 T, ∀ j ∈ coordC11 T ∩ coordC21 T,
          Real.cos (φ i) = Real.cos (φ j)) ∧
        (coordC11 T ∩ coordC22 T) ∪ (coordC12 T ∩ coordC21 T) = ∅ ∧
        ∀ r ∈ coordC12 T ∩ coordC22 T,
          (T (PiLp.single 1 0 (1 : ℝ)) r = 0 ∧ T (PiLp.single 1 1 (1 : ℝ)) r = 0) ∨
          (‖T (PiLp.single 1 1 (1 : ℝ)) r‖ * ‖T (PiLp.single 1 0 (1 : ℝ))‖ =
            ‖T (PiLp.single 1 0 (1 : ℝ)) r‖ * ‖T (PiLp.single 1 1 (1 : ℝ))‖ ∧
            ∃ i ∈ coordC11 T ∩ coordC21 T, Real.cos (φ r) = Real.cos (φ i))) := by
  have hφ' : ∀ i, T (PiLp.single 1 1 (1 : ℝ)) i =
      (‖T (PiLp.single 1 1 (1 : ℝ)) i‖ : ℝ) * rclikePhase ℝ (φ i) := fun i ↦ by
    rw [rclikePhase_real]; exact hφ i
  have hcos_pm : ∀ {j : Fin m}, T (PiLp.single 1 1 (1 : ℝ)) j ≠ 0 →
      Real.cos (φ j) = 1 ∨ Real.cos (φ j) = -1 := fun {j} hne ↦
    cos_eq_one_or_neg_one_of_I_eq_zero T φ hφ' RCLike.I_to_real hne
  have ht21_ne : ∀ {j}, j ∈ coordC11 T ∩ coordC21 T → T (PiLp.single 1 1 (1 : ℝ)) j ≠ 0 :=
    fun hj ↦ norm_ne_zero_iff.mp
      (by rw [(mem_coordC21 T).mp (Finset.mem_inter.mp hj).2]; exact hk1.ne')
  constructor
  · intro hT
    have h_inter := coordC11_inter_coordC21_nonempty_of_preservesParallelPairs T hT
    by_cases hex : ∃ i ∈ coordC11 T ∩ coordC21 T, ∃ j ∈ coordC11 T ∩ coordC21 T,
        Real.cos (φ i) = 1 ∧ Real.cos (φ j) = -1
    · exact Or.inl hex
    · right
      have hconst : ∀ i ∈ coordC11 T ∩ coordC21 T, ∀ j ∈ coordC11 T ∩ coordC21 T,
          Real.cos (φ i) = Real.cos (φ j) := fun i hi j hj ↦ by
        rcases hcos_pm (ht21_ne hi) with hci | hci <;>
          rcases hcos_pm (ht21_ne hj) with hcj | hcj <;>
          [exact hci.trans hcj.symm; exact absurd ⟨i, hi, j, hj, hci, hcj⟩ hex;
           exact absurd ⟨j, hj, i, hi, hcj, hci⟩ hex; exact hci.trans hcj.symm]
      obtain ⟨i₀, hi₀⟩ := id h_inter; let θ : ℝ := if Real.cos (φ i₀) = 1 then Real.pi else 0
      have hθ_r : (RCLike.I : ℝ) = 0 → θ = 0 ∨ θ = Real.pi := fun _ ↦ by
        dsimp [θ]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
      have hcos_θ : ∀ j ∈ coordC11 T ∩ coordC21 T, Real.cos (θ + φ j) = -1 := fun j hj ↦ by
        have hsin_j := sin_eq_zero_of_cos_eq_pm_one (hcos_pm (ht21_ne hj))
        have heq := hconst j hj i₀ hi₀; dsimp [θ]; split_ifs with hc1
        · rw [Real.cos_add, Real.cos_pi, Real.sin_pi, heq, hc1]; ring
        · rw [zero_add, heq, (hcos_pm (ht21_ne hi₀)).resolve_left hc1]
      have hmax_neg1 : ∀ h' : (coordC11 T ∩ coordC21 T).Nonempty, maxCosInter T φ θ h' = -1 :=
        fun h' ↦ le_antisymm ((maxCosInter_le_iff T φ θ h').mpr fun j hj ↦ (hcos_θ j hj).le)
          ((le_maxCosInter_iff T φ θ h').mpr ⟨i₀, hi₀, (hcos_θ i₀ hi₀).ge⟩)
      have hunion_empty : (coordC11 T ∩ coordC22 T) ∪ (coordC12 T ∩ coordC21 T) = ∅ := by
        by_contra hne_u; have hne := Finset.nonempty_iff_ne_empty.mpr hne_u
        obtain ⟨⟨h_inter', h_ineq⟩, _⟩ :=
          l1Two_to_lInftyFin_cos_union_le_and_two_le_card T hk0 hk1 h0 φ hφ' hne hT
        obtain ⟨s, hs⟩ := hne; obtain ⟨hs_u, hsC⟩ := mem_union_and_coordC_of_mem_symmDiff T hs
        have hα_lt := alphaCoeff_lt_one_of_mem_coordC T hsC hk0 hk1
        have hα_nn := alphaCoeff_nonneg T s
        have h2 := (Finset.le_sup' (fun k ↦ alphaCoeff T k * Real.cos (θ + φ k)) hs_u).trans
          (h_ineq θ (fun h0' ↦ absurd rfl h0') hθ_r)
        rw [hmax_neg1 h_inter'] at h2; nlinarith [Real.neg_one_le_cos (θ + φ s)]
      refine ⟨hconst, hunion_empty, fun r hr1222 ↦ ?_⟩
      have hrC : r ∈ coordC T := by rw [coordC_eq_union]; exact Finset.mem_union_right _ hr1222
      have hα_lt := alphaCoeff_lt_one_of_mem_coordC T hrC hk0 hk1
      have hα_nn := alphaCoeff_nonneg T r
      have hrB : r ∈ coordBTheta T φ θ h_inter := (mem_coordBTheta T φ θ h_inter).mpr
        ⟨hr1222, by rw [hmax_neg1 h_inter]; nlinarith [Real.neg_one_le_cos (θ + φ r)]⟩
      have hdisc := l1Two_to_lInftyFin_discriminant_le_zero_of_mem_coordBTheta T hk0 hk1 h0 φ hφ'
        hT θ (fun h0' ↦ absurd rfl h0') hθ_r h_inter hrB
      have hβ_eq : betaCoeff T φ θ h_inter r =
          -‖T (PiLp.single 1 0 (1 : ℝ))‖ * ‖T (PiLp.single 1 1 (1 : ℝ))‖ -
            ‖T (PiLp.single 1 0 (1 : ℝ)) r‖ * ‖T (PiLp.single 1 1 (1 : ℝ)) r‖ *
              Real.cos (θ + φ r) := by rw [betaCoeff_def, hmax_neg1 h_inter]; ring
      by_cases htr1 : T (PiLp.single 1 1 (1 : ℝ)) r = 0
      · have hdisc0 : betaCoeff T φ θ h_inter r ^ 2 - zetaCoeff T r * etaCoeff T r =
            ‖T (PiLp.single 1 0 (1 : ℝ)) r‖ ^ 2 * ‖T (PiLp.single 1 1 (1 : ℝ))‖ ^ 2 := by
          rw [hβ_eq, zetaCoeff_def, etaCoeff_def, norm_eq_zero.mpr htr1]; ring
        have htr0 : ‖T (PiLp.single 1 0 (1 : ℝ)) r‖ ^ 2 = 0 :=
          le_antisymm (by nlinarith [hdisc0 ▸ hdisc, sq_pos_iff.mpr hk1.ne']) (sq_nonneg _)
        exact Or.inl ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp htr0), htr1⟩
      · right
        have hcos_θr : Real.cos (θ + φ r) = Real.cos θ * Real.cos (φ r) := by
          rw [Real.cos_add, sin_eq_zero_of_cos_eq_pm_one (hcos_pm htr1), mul_zero, sub_zero]
        have hcos_pm_θr : Real.cos (θ + φ r) = 1 ∨ Real.cos (θ + φ r) = -1 := by
          rw [hcos_θr]
          rcases hcos_pm htr1 with hcr | hcr <;> rcases hθ_r rfl with ht | ht <;> simp [ht, hcr]
        rcases hcos_pm_θr with h1 | hm1
        · exfalso
          have hdisc_pos : betaCoeff T φ θ h_inter r ^ 2 - zetaCoeff T r * etaCoeff T r =
              (‖T (PiLp.single 1 0 (1 : ℝ)) r‖ * ‖T (PiLp.single 1 1 (1 : ℝ))‖ +
                ‖T (PiLp.single 1 1 (1 : ℝ)) r‖ * ‖T (PiLp.single 1 0 (1 : ℝ))‖) ^ 2 := by
            rw [hβ_eq, zetaCoeff_def, etaCoeff_def, h1]; ring
          have htr1_pos := mul_pos (norm_pos_iff.mpr htr1) hk0
          nlinarith [hdisc_pos ▸ hdisc,
            mul_nonneg (norm_nonneg (T (PiLp.single 1 0 (1 : ℝ)) r)) hk1.le]
        · have hdisc_eq : betaCoeff T φ θ h_inter r ^ 2 - zetaCoeff T r * etaCoeff T r =
              (‖T (PiLp.single 1 1 (1 : ℝ)) r‖ * ‖T (PiLp.single 1 0 (1 : ℝ))‖ -
                ‖T (PiLp.single 1 0 (1 : ℝ)) r‖ * ‖T (PiLp.single 1 1 (1 : ℝ))‖) ^ 2 := by
            rw [hβ_eq, zetaCoeff_def, etaCoeff_def, hm1]; ring
          refine ⟨sub_eq_zero.mp
            (sq_eq_zero_iff.mp (le_antisymm (hdisc_eq ▸ hdisc) (sq_nonneg _))), i₀, hi₀, ?_⟩
          have hθ_eq : Real.cos θ * Real.cos (φ i₀) = -1 := by
            have := hcos_θ i₀ hi₀
            rwa [Real.cos_add, sin_eq_zero_of_cos_eq_pm_one (hcos_pm (ht21_ne hi₀)),
              mul_zero, sub_zero] at this
          rw [hcos_θr] at hm1
          rcases hθ_r rfl with ht | ht <;>
            simp only [ht, Real.cos_zero, Real.cos_pi] at hθ_eq hm1 <;> linarith
  · rintro (⟨i, hi, j, hj, hci, hcj⟩ | ⟨hconst, hunion_empty, hC1222⟩)
    · have hcard_gt := Finset.one_lt_card.mpr ⟨i, hi, j, hj, fun h ↦ by subst h; linarith⟩
      rcases lt_or_eq_of_le (Finset.card_le_univ (coordC11 T ∩ coordC21 T)) with hlt | heq <;>
        rw [Fintype.card_fin] at *
      · exact l1Two_to_lInftyFin_preservesParallelPairs_of_card_or_cos T hk0 hk1 h0 φ hφ'
          (Or.inr ⟨hcard_gt, hlt, fun hne ↦ absurd rfl hne, fun _ ↦ ⟨i, hi, j, hj, hci, hcj⟩⟩)
      · exact l1Two_to_lInftyFin_preservesParallelPairs_of_card_or_cos T hk0 hk1 h0 φ hφ'
          (Or.inl heq)
    · obtain ⟨j₀, hj₀⟩ := coordC11_inter_coordC21_nonempty_of_union_eq_empty T hunion_empty
      obtain ⟨hj₀11, hj₀21⟩ := Finset.mem_inter.mp hj₀
      rw [preservesParallelPairs_def]; intro x y _
      have hrow_scale : ∀ r : Fin m, ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧
          T (PiLp.single 1 0 (1 : ℝ)) r = c * T (PiLp.single 1 0 (1 : ℝ)) j₀ ∧
          T (PiLp.single 1 1 (1 : ℝ)) r = c * T (PiLp.single 1 1 (1 : ℝ)) j₀ := fun r ↦ by
        rcases mem_coordC11_or_mem_coordC12 T r with hr11 | hr12 <;>
          rcases mem_coordC21_or_mem_coordC22 T r with hr21 | hr22
        · exact ⟨1, zero_le_one, le_rfl,
            by rw [one_mul, h0 r, h0 j₀, (mem_coordC11 T).mp hr11, (mem_coordC11 T).mp hj₀11],
            by rw [one_mul, hφ r, hφ j₀, (mem_coordC21 T).mp hr21, (mem_coordC21 T).mp hj₀21,
              hconst r (Finset.mem_inter.mpr ⟨hr11, hr21⟩) j₀ hj₀]⟩
        · exact absurd (hunion_empty ▸ Finset.mem_union_left _
            (Finset.mem_inter.mpr ⟨hr11, hr22⟩)) (Finset.notMem_empty r)
        · exact absurd (hunion_empty ▸ Finset.mem_union_right _
            (Finset.mem_inter.mpr ⟨hr12, hr21⟩)) (Finset.notMem_empty r)
        · rcases hC1222 r (Finset.mem_inter.mpr ⟨hr12, hr22⟩) with ⟨hr0, hr1⟩ | ⟨heq, i, hi, hcos⟩
          · exact ⟨0, le_rfl, zero_le_one, by simp [hr0], by simp [hr1]⟩
          · let c : ℝ := ‖T (PiLp.single 1 0 (1 : ℝ)) r‖ / ‖T (PiLp.single 1 0 (1 : ℝ))‖
            refine ⟨c, div_nonneg (norm_nonneg _) hk0.le,
              div_le_one_of_le₀ (PiLp.norm_apply_le _ r) hk0.le, ?_, ?_⟩
            · rw [h0 r, h0 j₀, (mem_coordC11 T).mp hj₀11]; dsimp [c]
              rw [div_mul_cancel₀ _ hk0.ne']
            · rw [hφ r, hφ j₀, (mem_coordC21 T).mp hj₀21, hcos, hconst i hi j₀ hj₀,
                show ‖T (PiLp.single 1 1 (1 : ℝ)) r‖ = c * ‖T (PiLp.single 1 1 (1 : ℝ))‖ by
                  dsimp [c]; rw [div_mul_eq_mul_div, eq_comm, div_eq_iff hk0.ne']; exact heq.symm,
                mul_assoc]
      have hdom : ∀ z : PiLp 1 (fun _ : Fin 2 ↦ ℝ), ‖T z j₀‖ = ‖T z‖ := fun z ↦
        le_antisymm (PiLp.norm_apply_le _ j₀) (by
          rw [PiLp.norm_eq_ciSup]; refine ciSup_le fun r ↦ ?_
          obtain ⟨c, hc0, hc1, hr0, hr1⟩ := hrow_scale r
          have hTz_r : T z r = c * T z j₀ := by
            rw [piLp_clm_apply_eq_sum 1 T z, Fin.sum_univ_two]
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hr0, hr1]; ring
          rw [hTz_r, norm_mul, Real.norm_of_nonneg hc0]
          exact mul_le_of_le_one_left (norm_nonneg _) hc1)
      exact PiLp.isParallelPair_top_rclike_iff.mpr ⟨j₀, hdom x, hdom y⟩

end ParallelPairCharacterizations

end Papers.arxiv_2606_03281
