module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Lvov, "A dynamic point of view on
   universality for random matrices over finite local rings", arXiv:2609.10894v1,
   https://arxiv.org/abs/2609.10894v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_10894.IdealSubringOrbitMixing

import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Measure.Real

/-!
# Localized Good-Matrix Fourier Mixing and Failure Probability Bounds

Conditional total-variation mixing bound and exponential failure probability estimates for
`IsGoodMatrixForH0 H₀ M r K₀` when `(1 : R) ∈ H₀ := suppDiffSubgroup ξ` and `H₀` is not contained
in any proper unital subring of `R`.

## Main declarations

* `Papers.arxiv_2609_10894.coordH0SupportCard`,
  `Papers.arxiv_2609_10894.norm_integral_pi_prod_addChar_H0_le`: localized product-measure
  character integral bound using only characters nontrivial on `H₀`.
* `Papers.arxiv_2609_10894.schurLeftLift`, `Papers.arxiv_2609_10894.schurRightLift`,
  `Papers.arxiv_2609_10894.IsGoodMatrixForH0`: localized dual lifts and good-matrix predicate
  indexed by canonical sorted `r`-subsets `(S, T)`.
* `Papers.arxiv_2609_10894.probTvDist_cond_goodMatrixForH0_le`: conditional TV mixing bound for
  any `M` satisfying `IsGoodMatrixForH0 H₀ M r K₀`.
* `Papers.arxiv_2609_10894.prob_not_isGoodMatrixForH0_le`: union bound for `¬ IsGoodMatrixForH0`.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Matrix ENNReal NNReal Topology

namespace Papers.arxiv_2609_10894

/-! ### 1. Localized character support count, dual lifts, and canonical minor embeddings -/

section LocalizedGoodMatrix

/-- Number of coordinates `i : Fin n` where `η i` is nontrivial on `H₀`. -/
noncomputable def coordH0SupportCard {R : Type*} [AddCommGroup R] {n : ℕ}
    (H₀ : AddSubgroup R) (η : Fin n → AddChar R ℂ) : ℕ :=
  (@Finset.filter (Fin n) (fun i ↦ ∃ h ∈ H₀, η i h ≠ 1) (Classical.decPred _) Finset.univ).card

/-- Filtered-cardinality formula for `coordH0SupportCard`. -/
theorem coordH0SupportCard_eq_card_filter {R : Type*} [AddCommGroup R] {n : ℕ}
    (H₀ : AddSubgroup R) (η : Fin n → AddChar R ℂ)
    [DecidablePred fun i ↦ ∃ h ∈ H₀, η i h ≠ 1] :
    coordH0SupportCard H₀ η = (Finset.univ.filter fun i ↦ ∃ h ∈ H₀, η i h ≠ 1).card := by
  have h : (@Finset.filter (Fin n) (fun i ↦ ∃ h ∈ H₀, η i h ≠ 1) (Classical.decPred _)
      Finset.univ) = Finset.univ.filter (fun i ↦ ∃ h ∈ H₀, η i h ≠ 1) := by
    ext i; simp
  rw [coordH0SupportCard, h]

/-- Product-measure character integral bound localized to characters nontrivial on `H₀`. -/
theorem norm_integral_pi_prod_addChar_H0_le {R : Type*} [AddCommGroup R] [Finite R]
    [MeasurableSpace R] [MeasurableSingletonClass R] (ξ : Measure R) [IsProbabilityMeasure ξ]
    (H₀ : AddSubgroup R) {δ₀ : ℝ} (_hδ₀0 : 0 ≤ δ₀) (hδ₀1 : δ₀ ≤ 1)
    (hδ₀ : ∀ χ : AddChar R ℂ, (∃ h ∈ H₀, χ h ≠ 1) → ‖∫ r : R, (χ r : ℂ) ∂ξ‖ ≤ 1 - δ₀)
    {n : ℕ} (φ : Fin n → AddChar R ℂ) :
    ‖∫ x : Fin n → R, (∏ i : Fin n, (φ i (x i) : ℂ)) ∂(Measure.pi fun _ : Fin n ↦ ξ)‖ ≤
      (1 - δ₀) ^ coordH0SupportCard H₀ φ := by
  classical
  let _ : Fintype R := Fintype.ofFinite R
  let μ := Measure.pi fun _ : Fin n ↦ ξ
  have hint : ∫ x : Fin n → R, (∏ i : Fin n, (φ i (x i) : ℂ)) ∂μ =
      ∏ i : Fin n, ∫ r : R, (φ i r : ℂ) ∂ξ := by
    rw [integral_fintype Integrable.of_finite]
    have hsum_eq : ∑ x : Fin n → R, μ.real {x} • (∏ i : Fin n, (φ i (x i) : ℂ)) =
        ∑ x : Fin n → R, ∏ i : Fin n, ((ξ.real {x i} : ℂ) * (φ i (x i) : ℂ)) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Complex.real_smul, measureReal_pi_singleton, Complex.ofReal_prod,
        ← Finset.prod_mul_distrib]
    rw [hsum_eq, ← Fintype.prod_sum fun i r ↦ (ξ.real {r} : ℂ) * (φ i r : ℂ)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [integral_fintype Integrable.of_finite]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [Complex.real_smul]
  rw [hint, norm_prod]
  let p : Fin n → Prop := fun i ↦ ∃ h ∈ H₀, φ i h ≠ 1
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ p]
  have ha : ∏ i ∈ Finset.univ.filter p, ‖∫ r : R, (φ i r : ℂ) ∂ξ‖ ≤
      (1 - δ₀) ^ coordH0SupportCard H₀ φ := by
    calc ∏ i ∈ Finset.univ.filter p, ‖∫ r : R, (φ i r : ℂ) ∂ξ‖
        ≤ ∏ _i ∈ Finset.univ.filter p, (1 - δ₀) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
            fun i hi ↦ hδ₀ (φ i) (Finset.mem_filter.mp hi).2
      _ = (1 - δ₀) ^ (Finset.univ.filter p).card := Finset.prod_const _
      _ = (1 - δ₀) ^ coordH0SupportCard H₀ φ := by
          rw [coordH0SupportCard_eq_card_filter]
  have hb : ∏ i ∈ Finset.univ.filter (fun i ↦ ¬ p i), ‖∫ r : R, (φ i r : ℂ) ∂ξ‖ ≤ 1 := by
    calc ∏ i ∈ Finset.univ.filter (fun i ↦ ¬ p i), ‖∫ r : R, (φ i r : ℂ) ∂ξ‖
        ≤ ∏ _i ∈ Finset.univ.filter (fun i ↦ ¬ p i), (1 : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦
            (norm_integral_le_integral_norm _).trans_eq (by simp)
      _ = 1 := Finset.prod_const_one
  calc (∏ i ∈ Finset.univ.filter p, ‖∫ r : R, (φ i r : ℂ) ∂ξ‖) *
        (∏ i ∈ Finset.univ.filter (fun i ↦ ¬ p i), ‖∫ r : R, (φ i r : ℂ) ∂ξ‖)
      ≤ (1 - δ₀) ^ coordH0SupportCard H₀ φ * 1 :=
        mul_le_mul ha hb (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
          (pow_nonneg (sub_nonneg.mpr hδ₀1) _)
    _ = (1 - δ₀) ^ coordH0SupportCard H₀ φ := mul_one _

/-- Left dual lift of a non-pivot row character tuple `ψ` across `M.submatrix I J`. -/
@[expose]
noncomputable def schurLeftLift {R : Type*} [CommRing R] {n m r : ℕ}
    (M : Matrix (Fin n) (Fin m) R) (I : Fin r ↪ Fin n) (J : Fin r ↪ Fin m)
    (ψ : {i : Fin n // i ∉ Set.range I} → AddChar R ℂ) : Fin n → AddChar R ℂ :=
  fun i ↦ @dite (AddChar R ℂ) (i ∈ Set.range I) (Classical.propDecidable _)
    (fun hi ↦
      let k := Classical.choose hi
      ∏ i' : {i' : Fin n // i' ∉ Set.range I},
        smulAddChar (- ∑ l : Fin r, M i'.1 (J l) * (M.submatrix I J)⁻¹ l k) (ψ i'))
    (fun hi ↦ ψ ⟨i, hi⟩)

/-- Right dual lift of a non-pivot column character tuple `φ` across `M.submatrix I J`. -/
@[expose]
noncomputable def schurRightLift {R : Type*} [CommRing R] {n m r : ℕ}
    (M : Matrix (Fin n) (Fin m) R) (I : Fin r ↪ Fin n) (J : Fin r ↪ Fin m)
    (φ : {j : Fin m // j ∉ Set.range J} → AddChar R ℂ) : Fin m → AddChar R ℂ :=
  fun j ↦ @dite (AddChar R ℂ) (j ∈ Set.range J) (Classical.propDecidable _)
    (fun hj ↦
      let l := Classical.choose hj
      ∏ j' : {j' : Fin m // j' ∉ Set.range J},
        smulAddChar (- ∑ k : Fin r, M (I k) j'.1 * (M.submatrix I J)⁻¹ l k) (φ j'))
    (fun hj ↦ φ ⟨j, hj⟩)

/-- Identification `schurDualLeft M I J χ 0 = schurLeftLift M I J (charLeft I J χ)`. -/
theorem schurDualLeft_zero_eq_schurLeftLift {R : Type*} [CommRing R] {n m r : ℕ}
    (M : Matrix (Fin n) (Fin m) R) (I : Fin r ↪ Fin n) (J : Fin r ↪ Fin m)
    (χ : AddChar (({i : Fin n // i ∉ Set.range I} → R) ×
      ({j : Fin m // j ∉ Set.range J} → R) × R) ℂ) :
    schurDualLeft M I J χ 0 = schurLeftLift M I J (charLeft I J χ) := by
  ext i x
  by_cases hi : i ∈ Set.range I
  · have hl : schurDualLeft M I J χ 0 i =
        schurDualLeftBase M I J χ (Classical.choose hi) *
          smulAddChar (-(((M.submatrix I J)⁻¹).transpose *ᵥ 0) (Classical.choose hi))
            (charCorner I J χ) := dite_eq_left hi
    have hr : schurLeftLift M I J (charLeft I J χ) i =
        schurDualLeftBase M I J χ (Classical.choose hi) := dite_eq_left hi
    have h0 : (-(((M.submatrix I J)⁻¹).transpose *ᵥ 0) (Classical.choose hi)) = 0 := by simp
    rw [hl, hr, h0, smulAddChar_zero_left, mul_one]
  · have hl : schurDualLeft M I J χ 0 i = charLeft I J χ ⟨i, hi⟩ := dite_eq_right hi
    have hr : schurLeftLift M I J (charLeft I J χ) i = charLeft I J χ ⟨i, hi⟩ :=
      dite_eq_right hi
    rw [hl, hr]

/-- Identification `schurDualRight M I J χ = schurRightLift M I J (charRight I J χ)`. -/
theorem schurDualRight_eq_schurRightLift {R : Type*} [CommRing R] {n m r : ℕ}
    (M : Matrix (Fin n) (Fin m) R) (I : Fin r ↪ Fin n) (J : Fin r ↪ Fin m)
    (χ : AddChar (({i : Fin n // i ∉ Set.range I} → R) ×
      ({j : Fin m // j ∉ Set.range J} → R) × R) ℂ) :
    schurDualRight M I J χ = schurRightLift M I J (charRight I J χ) := by
  rfl

/-- Symmetry `schurRightLift M I J φ = schurLeftLift Mᵀ J I φ`. -/
theorem schurRightLift_eq_schurLeftLift_transpose {R : Type*} [CommRing R] {n m r : ℕ}
    (M : Matrix (Fin n) (Fin m) R) (I : Fin r ↪ Fin n) (J : Fin r ↪ Fin m)
    (φ : {j : Fin m // j ∉ Set.range J} → AddChar R ℂ) :
    schurRightLift M I J φ = schurLeftLift Mᵀ J I φ := by
  ext j x
  dsimp only [schurRightLift, schurLeftLift]
  split_ifs with hj
  · congr 1
    refine Finset.prod_congr rfl fun j' _ ↦ ?_
    congr 2
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change M (I k) j'.1 * (M.submatrix I J)⁻¹ (Classical.choose hj) k =
      Mᵀ j'.1 (I k) * ((Mᵀ).submatrix J I)⁻¹ k (Classical.choose hj)
    have hsub : (Mᵀ).submatrix J I = (M.submatrix I J)ᵀ := by ext a b; rfl
    rw [hsub, ← Matrix.transpose_nonsing_inv, Matrix.transpose_apply, Matrix.transpose_apply]
  · rfl

/-- Canonical strictly monotone `Fin r ↪ Fin n` embedding of a cardinality-`r` finset `S`. -/
@[expose]
noncomputable def embOfPowersetCard {n r : ℕ} (S : Finset (Fin n)) (hS : S.card = r) :
    Fin r ↪ Fin n :=
  (S.orderEmbOfFin hS).toEmbedding

private lemma exists_powersetCard_isUnit_submatrix_of_le_finrank_span
    {R : Type*} [CommRing R] [IsLocalRing R] {n m r : ℕ} (M : Matrix (Fin n) (Fin m) R)
    (hr : r ≤ Module.finrank (IsLocalRing.ResidueField R)
      (Submodule.span (IsLocalRing.ResidueField R)
        (Set.range (fun i : Fin n ↦ (M.map (IsLocalRing.residue R)) i)))) :
    ∃ (S : Finset (Fin n)) (hS : S.card = r) (T : Finset (Fin m)) (hT : T.card = r),
      IsUnit (M.submatrix (embOfPowersetCard S hS) (embOfPowersetCard T hT)) := by
  obtain ⟨I, J, hIJ⟩ := exists_isUnit_submatrix_of_le_finrank_span M hr
  let S : Finset (Fin n) := Finset.univ.image I
  let T : Finset (Fin m) := Finset.univ.image J
  have hS : S.card = r := by
    rw [Finset.card_image_of_injective _ I.injective, Finset.card_univ, Fintype.card_fin]
  have hT : T.card = r := by
    rw [Finset.card_image_of_injective _ J.injective, Finset.card_univ, Fintype.card_fin]
  let I₀ := embOfPowersetCard S hS
  let J₀ := embOfPowersetCard T hT
  have hrangeI : ∀ k : Fin r, I k ∈ Set.range I₀ := fun k ↦ by
    have hkS : I k ∈ S := Finset.mem_image_of_mem I (Finset.mem_univ k)
    have hrng : Set.range I₀ = (S : Set (Fin n)) := Finset.range_orderEmbOfFin S hS
    exact hrng ▸ hkS
  have hrangeJ : ∀ l : Fin r, J l ∈ Set.range J₀ := fun l ↦ by
    have hlT : J l ∈ T := Finset.mem_image_of_mem J (Finset.mem_univ l)
    have hrng : Set.range J₀ = (T : Set (Fin m)) := Finset.range_orderEmbOfFin T hT
    exact hrng ▸ hlT
  let fI : Fin r → Fin r := fun k ↦ Classical.choose (hrangeI k)
  let fJ : Fin r → Fin r := fun l ↦ Classical.choose (hrangeJ l)
  have hfI_eq : ∀ k : Fin r, I₀ (fI k) = I k := fun k ↦ Classical.choose_spec (hrangeI k)
  have hfJ_eq : ∀ l : Fin r, J₀ (fJ l) = J l := fun l ↦ Classical.choose_spec (hrangeJ l)
  have hfI_inj : Function.Injective fI := fun k₁ k₂ h ↦
    I.injective (by rw [← hfI_eq k₁, ← hfI_eq k₂, h])
  have hfJ_inj : Function.Injective fJ := fun l₁ l₂ h ↦
    J.injective (by rw [← hfJ_eq l₁, ← hfJ_eq l₂, h])
  let σI : Equiv.Perm (Fin r) := Equiv.ofBijective fI (Finite.injective_iff_bijective.mp hfI_inj)
  let σJ : Equiv.Perm (Fin r) := Equiv.ofBijective fJ (Finite.injective_iff_bijective.mp hfJ_inj)
  have hsub_eq : M.submatrix I J =
      (((M.submatrix I₀ J₀).submatrix σI id)ᵀ.submatrix σJ id)ᵀ := by
    ext k l
    change M (I k) (J l) = M (I₀ (fI k)) (J₀ (fJ l))
    rw [hfI_eq, hfJ_eq]
  have hdet_unit : IsUnit (M.submatrix I₀ J₀).det := by
    have hdet_eq : (M.submatrix I J).det =
        (Equiv.Perm.sign σJ : R) * ((Equiv.Perm.sign σI : R) * (M.submatrix I₀ J₀).det) := by
      rw [hsub_eq, Matrix.det_transpose, Matrix.det_permute, Matrix.det_transpose,
        Matrix.det_permute]
    rw [Matrix.isUnit_iff_isUnit_det] at hIJ
    have hunit : IsUnit ((Equiv.Perm.sign σJ : R) *
        ((Equiv.Perm.sign σI : R) * (M.submatrix I₀ J₀).det)) := hdet_eq ▸ hIJ
    exact (IsUnit.mul_iff.mp (IsUnit.mul_iff.mp hunit).2).2
  exact ⟨S, hS, T, hT, (Matrix.isUnit_iff_isUnit_det _).mpr hdet_unit⟩

private lemma exists_finset_powersetCard_subset {r K₀ : ℕ} (hKr : K₀ ≤ r)
    (supp : Finset (Fin r)) (hsupp : supp.card ≤ K₀) :
    ∃ T₀ ∈ Finset.powersetCard K₀ (Finset.univ : Finset (Fin r)), supp ⊆ T₀ := by
  have hrem : K₀ - supp.card ≤ (Finset.univ \ supp).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨E, hE_sub, hE_card⟩ := Finset.exists_subset_card_eq hrem
  have hdisj : Disjoint supp E :=
    Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦ (Finset.mem_sdiff.mp (hE_sub hx₂)).2 hx₁
  refine ⟨supp ∪ E, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
    Finset.subset_union_left⟩
  rw [Finset.card_union_of_disjoint hdisj, hE_card]
  omega

private lemma mem_hitH0Subgroup_iff_mulVec_mem {R : Type*} [CommRing R] {r : ℕ}
    (H₀ : AddSubgroup R) (A : Matrix (Fin r) (Fin r) R) (T₀ : Finset (Fin r))
    (K₀ : AddSubgroup R) (w : Fin r → H₀) :
    w ∈ hitH0Subgroup H₀ A T₀ K₀ ↔
      (fun k ↦ (w k : R)) ∈ (sparseVecSubgroup T₀ K₀).map A.mulVecLin.toAddMonoidHom :=
  Iff.rfl

end LocalizedGoodMatrix

/-! ### 2. Conditional TV mixing bound on `IsGoodMatrixForH0` -/

section ConditionalMixingH0

/-- Goodness predicate on `M : Matrix (Fin n) (Fin m) R` localized to `H₀`: high mod-`𝔪` rank,
hit-cardinality bounds on invertible `r × r` minors `(S, T)` and their transposes, and
localized `H₀`-support lower bounds on all nontrivial dual lifts. -/
def IsGoodMatrixForH0 {R : Type*} [CommRing R] [IsLocalRing R] {n m : ℕ}
    (H₀ : AddSubgroup R) (M : Matrix (Fin n) (Fin m) R) (r K₀ : ℕ) : Prop :=
  r ≤ Module.finrank (IsLocalRing.ResidueField R) (rowSpan M n) ∧
    (∀ (S : Finset (Fin n)) (hS : S.card = r) (T : Finset (Fin m)) (hT : T.card = r),
      let I := embOfPowersetCard S hS
      let J := embOfPowersetCard T hT
      IsUnit (M.submatrix I J) →
        (∀ (T₀ : Finset (Fin r)), T₀.card = K₀ → ∀ (χ : AddChar R ℂ), χ ≠ 1 →
          (Nat.card (hitH0Subgroup H₀ (M.submatrix I J).transpose T₀ (charMulKer H₀ χ)) : ℝ) ≤
            (4 / 5 : ℝ) ^ r * (Nat.card H₀ : ℝ) ^ r) ∧
        (∀ (T₀ : Finset (Fin r)), T₀.card = K₀ → ∀ (χ : AddChar R ℂ), χ ≠ 1 →
          (Nat.card (hitH0Subgroup H₀ (M.submatrix I J) T₀ (charMulKer H₀ χ)) : ℝ) ≤
            (4 / 5 : ℝ) ^ r * (Nat.card H₀ : ℝ) ^ r) ∧
        (∀ (ψ : {i : Fin n // i ∉ Set.range I} → AddChar R ℂ), (∃ i₀, ψ i₀ ≠ 1) →
          K₀ < coordH0SupportCard H₀ (schurLeftLift M I J ψ)) ∧
        (∀ (φ : {j : Fin m // j ∉ Set.range J} → AddChar R ℂ), (∃ j₀, φ j₀ ≠ 1) →
          K₀ < coordH0SupportCard H₀ (schurRightLift M I J φ)))

/-- Unfolding equivalence for `IsGoodMatrixForH0`. -/
@[simp]
theorem isGoodMatrixForH0_iff {R : Type*} [CommRing R] [IsLocalRing R] {n m : ℕ}
    (H₀ : AddSubgroup R) (M : Matrix (Fin n) (Fin m) R) (r K₀ : ℕ) :
    IsGoodMatrixForH0 H₀ M r K₀ ↔
      r ≤ Module.finrank (IsLocalRing.ResidueField R) (rowSpan M n) ∧
        (∀ (S : Finset (Fin n)) (hS : S.card = r) (T : Finset (Fin m)) (hT : T.card = r),
          let I := embOfPowersetCard S hS
          let J := embOfPowersetCard T hT
          IsUnit (M.submatrix I J) →
            (∀ (T₀ : Finset (Fin r)), T₀.card = K₀ → ∀ (χ : AddChar R ℂ), χ ≠ 1 →
              (Nat.card
                (hitH0Subgroup H₀ (M.submatrix I J).transpose T₀ (charMulKer H₀ χ)) : ℝ) ≤
                (4 / 5 : ℝ) ^ r * (Nat.card H₀ : ℝ) ^ r) ∧
            (∀ (T₀ : Finset (Fin r)), T₀.card = K₀ → ∀ (χ : AddChar R ℂ), χ ≠ 1 →
              (Nat.card (hitH0Subgroup H₀ (M.submatrix I J) T₀ (charMulKer H₀ χ)) : ℝ) ≤
                (4 / 5 : ℝ) ^ r * (Nat.card H₀ : ℝ) ^ r) ∧
            (∀ (ψ : {i : Fin n // i ∉ Set.range I} → AddChar R ℂ), (∃ i₀, ψ i₀ ≠ 1) →
              K₀ < coordH0SupportCard H₀ (schurLeftLift M I J ψ)) ∧
            (∀ (φ : {j : Fin m // j ∉ Set.range J} → AddChar R ℂ), (∃ j₀, φ j₀ ≠ 1) →
              K₀ < coordH0SupportCard H₀ (schurRightLift M I J φ))) :=
  Iff.rfl

private lemma norm_integral_schurCompress_of_corner_ne_one_H0
    {R : Type*} [CommRing R] [IsLocalRing R] [Finite R] [MeasurableSpace R]
    [MeasurableSingletonClass R] (ξ : Measure R) [IsProbabilityMeasure ξ]
    {H₀ : AddSubgroup R} (h1H₀ : (1 : R) ∈ H₀) {c₀ : R}
    (hH₀_eq1 : ξ ((c₀ + ·) '' (H₀ : Set R)) = 1)
    {η₀ δ₀ : ℝ} (hη₀0 : 0 ≤ η₀) (hη₀1 : η₀ ≤ 1)
    (hη₀ : ∀ (K : AddSubgroup R), K ≤ H₀ → K ≠ H₀ → ∀ c : R,
      ξ.real ((c + ·) '' (K : Set R)) ≤ 1 - η₀)
    (hδ₀0 : 0 ≤ δ₀) (hδ₀1 : δ₀ ≤ 1)
    (hδ₀ : ∀ (χ : AddChar R ℂ), (∃ h ∈ H₀, χ h ≠ 1) → ‖∫ r : R, (χ r : ℂ) ∂ξ‖ ≤ 1 - δ₀)
    {n m r K₀ : ℕ} (hKr : K₀ ≤ r) (M : Matrix (Fin n) (Fin m) R)
    (I : Fin r ↪ Fin n) (J : Fin r ↪ Fin m) (hIJ : IsUnit (M.submatrix I J))
    (χ : AddChar (({i : Fin n // i ∉ Set.range I} → R) ×
      ({j : Fin m // j ∉ Set.range J} → R) × R) ℂ)
    (_hcorner : charCorner I J χ ≠ 1)
    (hHitT : ∀ (T₀ : Finset (Fin r)), T₀.card = K₀ →
      (Nat.card (hitH0Subgroup H₀ (M.submatrix I J).transpose T₀
        (charMulKer H₀ (charCorner I J χ))) : ℝ) ≤
        (4 / 5 : ℝ) ^ r * (Nat.card H₀ : ℝ) ^ r) :
    let μ_b : Measure ((Fin n → R) × (Fin m → R) × R) :=
      (Measure.pi fun _ : Fin n ↦ ξ).prod ((Measure.pi fun _ : Fin m ↦ ξ).prod ξ)
    ‖∫ x, (χ (schurCompress M I J x) : ℂ) ∂μ_b‖ ≤
      (1 - δ₀) ^ (K₀ + 1) +
        (Nat.choose r K₀ : ℝ) * (1 - η₀) ^ ((r / 4) / Nat.clog 2 (Nat.card H₀)) := by
  classical
  let : Fintype R := Fintype.ofFinite R
  let μ_v : Measure (Fin n → R) := Measure.pi fun _ ↦ ξ
  let μ_w : Measure (Fin m → R) := Measure.pi fun _ ↦ ξ
  let μ_b : Measure ((Fin n → R) × (Fin m → R) × R) := μ_v.prod (μ_w.prod ξ)
  have hmeas_sum : ‖∫ x, (χ (schurCompress M I J x) : ℂ) ∂μ_b‖ ≤
      ∑ w : Fin m → R, μ_w.real {w} *
        ‖∫ v : Fin n → R, (∏ i : Fin n, (schurDualLeft M I J χ (w ∘ J) i (v i) : ℂ)) ∂μ_v‖ := by
    rw [integral_fintype Integrable.of_finite, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hrew : (∑ v : Fin n → R, ∑ w : Fin m → R, ∑ c : R,
          μ_b.real {(v, w, c)} • (χ (schurCompress M I J (v, w, c)) : ℂ)) =
        ∑ w : Fin m → R, ∑ c : R, (μ_w.real {w} * ξ.real {c}) •
          (((∏ j : {j : Fin m // j ∉ Set.range J},
            charRight I J χ j ((schurCompress M I J (0, w, c)).2.1 j)) * charCorner I J χ c) *
          (∫ v : Fin n → R,
            (∏ i : Fin n, (schurDualLeft M I J χ (w ∘ J) i (v i) : ℂ)) ∂μ_v)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [integral_fintype Integrable.of_finite, Finset.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have hpt : μ_b.real {(v, w, c)} = μ_v.real {v} * (μ_w.real {w} * ξ.real {c}) := by
        simp [μ_b, measureReal_def, ← Set.singleton_prod_singleton, Measure.prod_prod,
          ENNReal.toReal_mul]
      have h21 : (schurCompress M I J (v, w, c)).2.1 = (schurCompress M I J (0, w, c)).2.1 := by
        ext j; simp only [schurCompress_snd_fst]
      rw [hpt, addChar_schurCompress_apply, h21, Complex.real_smul, Complex.real_smul,
        Complex.real_smul]
      push_cast; ring
    rw [hrew]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ ↦
      (norm_sum_le _ _).trans (le_of_eq ?_))
    calc ∑ c : R, ‖(μ_w.real {w} * ξ.real {c}) •
            (((∏ j : {j : Fin m // j ∉ Set.range J},
              charRight I J χ j ((schurCompress M I J (0, w, c)).2.1 j)) * charCorner I J χ c) *
            ∫ v : Fin n → R,
              (∏ i : Fin n, (schurDualLeft M I J χ (w ∘ J) i (v i) : ℂ)) ∂μ_v)‖
        = ∑ c : R, (μ_w.real {w} * ξ.real {c}) *
            ‖∫ v : Fin n → R,
              (∏ i : Fin n, (schurDualLeft M I J χ (w ∘ J) i (v i) : ℂ)) ∂μ_v‖ := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [norm_smul, Real.norm_of_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg),
            norm_mul, norm_mul, norm_prod, AddChar.norm_apply,
            Finset.prod_eq_one (fun j _ ↦ AddChar.norm_apply _ _), one_mul, one_mul]
      _ = μ_w.real {w} *
            ‖∫ v : Fin n → R,
              (∏ i : Fin n, (schurDualLeft M I J χ (w ∘ J) i (v i) : ℂ)) ∂μ_v‖ := by
          have hξ1 : ∑ c : R, ξ.real {c} = 1 := by simp [sum_measureReal_singleton]
          simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hξ1, one_mul]
  let pJ : Fin m → Prop := fun j ↦ j ∈ Set.range J
  let eJ : Fin r ≃ {j : Fin m // pJ j} :=
    { toFun := fun l ↦ ⟨J l, ⟨l, rfl⟩⟩
      invFun := fun j ↦ Classical.choose j.2
      left_inv := fun l ↦ J.injective (Classical.choose_spec (⟨l, rfl⟩ : J l ∈ Set.range J))
      right_inv := fun ⟨_, hj⟩ ↦ Subtype.ext (Classical.choose_spec hj) }
  let eW : Fin r ⊕ {j : Fin m // ¬ pJ j} ≃ Fin m :=
    (eJ.sumCongr (Equiv.refl _)).trans (Equiv.sumCompl pJ)
  have hwJ_sum : ∑ w : Fin m → R, μ_w.real {w} *
        (1 - δ₀) ^ coordH0SupportCard H₀ (schurDualLeft M I J χ (w ∘ J)) =
      ∑ wJ : Fin r → R, (Measure.pi fun _ : Fin r ↦ ξ).real {wJ} *
        (1 - δ₀) ^ coordH0SupportCard H₀ (schurDualLeft M I J χ wJ) := by
    have hcomp : ∀ w : Fin m → R, w ∘ J = (piSumEquiv eW w).1 := fun _ ↦ rfl
    simp_rw [hcomp]
    have h1 := sum_pi_real_mul_piSumEquiv ξ eW
      (fun w : Fin m → R ↦
        (1 - δ₀) ^ coordH0SupportCard H₀ (schurDualLeft M I J χ (piSumEquiv eW w).1))
    simp only [smul_eq_mul, (piSumEquiv eW).apply_symm_apply] at h1
    change ∑ w : Fin m → R, μ_w.real {w} * _ = _
    rw [h1, ← Finset.sum_mul, sum_pi_real_univ, one_mul]
  have hbad_prob : (Measure.pi fun _ : Fin r ↦ ξ).real
        {wJ : Fin r → R | coordH0SupportCard H₀ (schurDualLeft M I J χ wJ) ≤ K₀} ≤
      (Nat.choose r K₀ : ℝ) * (1 - η₀) ^ ((r / 4) / Nat.clog 2 (Nat.card H₀)) := by
    let colSets := Finset.powersetCard K₀ (Finset.univ : Finset (Fin r))
    let ker := charMulKer H₀ (charCorner I J χ)
    let A := M.submatrix I J
    have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).mp hIJ
    have hAT_mul_AinvT : A.transpose * A⁻¹.transpose = 1 := by
      rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul A hAdet, Matrix.transpose_one]
    have hcover : {wJ : Fin r → R | coordH0SupportCard H₀ (schurDualLeft M I J χ wJ) ≤ K₀} ⊆
        ⋃ T₀ ∈ colSets, {wJ | ∀ k ∈ T₀ᶜ, ∀ h ∈ H₀, schurDualLeft M I J χ wJ (I k) h = 1} := by
      intro wJ hwJ
      simp only [Set.mem_ofPred_eq, coordH0SupportCard_eq_card_filter] at hwJ
      let suppI : Finset (Fin r) :=
        Finset.univ.filter fun k ↦ ∃ h ∈ H₀, schurDualLeft M I J χ wJ (I k) h ≠ 1
      have hcard_le : suppI.card ≤ K₀ := by
        refine (Finset.card_le_card_of_injOn I (fun k hk ↦ ?_)
          (fun _ _ _ _ h ↦ I.injective h)).trans hwJ
        exact Finset.mem_coe.mpr
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩)
      obtain ⟨T₀, hT₀_mem, hsupp_sub⟩ := exists_finset_powersetCard_subset hKr suppI hcard_le
      refine Set.mem_iUnion₂.mpr ⟨T₀, hT₀_mem, fun k hk h hh ↦ ?_⟩
      by_contra hne
      exact (Finset.mem_compl.mp hk)
        (hsupp_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hh, hne⟩))
    refine (measureReal_mono hcover (measure_ne_top _ _)).trans
      ((measureReal_biUnion_finset_le _ _).trans ?_)
    calc ∑ T₀ ∈ colSets, (Measure.pi fun _ : Fin r ↦ ξ).real
            {wJ | ∀ k ∈ T₀ᶜ, ∀ h ∈ H₀, schurDualLeft M I J χ wJ (I k) h = 1}
        ≤ ∑ _ ∈ colSets, (1 - η₀) ^ ((r / 4) / Nat.clog 2 (Nat.card H₀)) := by
          refine Finset.sum_le_sum fun T₀ hT₀ ↦ ?_
          have hT₀_card : T₀.card = K₀ := (Finset.mem_powersetCard.mp hT₀).2
          let S_ev : Set (Fin r → R) :=
            {wJ | ∀ k ∈ T₀ᶜ, ∀ h ∈ H₀, schurDualLeft M I J χ wJ (I k) h = 1}
          by_cases hne : ∃ w₀ : Fin r → R, w₀ ∈ S_ev
          · obtain ⟨w₀, hw₀⟩ := hne
            let U : AddSubgroup (Fin r → R) :=
              (sparseVecSubgroup T₀ ker).map A.transpose.mulVecLin.toAddMonoidHom
            have hS_sub : S_ev ⊆ (w₀ + ·) '' (U : Set (Fin r → R)) := by
              intro wJ hwJ
              refine ⟨wJ - w₀, ?_, add_sub_cancel w₀ wJ⟩
              refine AddSubgroup.mem_map.mpr ⟨A⁻¹.transpose *ᵥ (wJ - w₀), ?_, ?_⟩
              · intro k hk
                refine mem_charMulKer_iff.mpr fun h hh ↦ ?_
                have hIeq : Classical.choose (Set.mem_range_self (f := I) k) = k :=
                  I.injective (Classical.choose_spec (Set.mem_range_self (f := I) k))
                have hpt : ∀ w, (∀ k' ∈ T₀ᶜ, ∀ h' ∈ H₀, schurDualLeft M I J χ w (I k') h' = 1) →
                    (schurDualLeftBase M I J χ k) h *
                      (smulAddChar (- (A⁻¹.transpose *ᵥ w) k) (charCorner I J χ)) h = 1 :=
                  fun w hw ↦ by
                    have hw' := hw k (Finset.mem_compl.mpr hk) h hh
                    change (@dite (AddChar R ℂ) (I k ∈ Set.range I) (Classical.propDecidable _)
                      (fun hi ↦ schurDualLeftBase M I J χ (Classical.choose hi) *
                        smulAddChar (-((A⁻¹).transpose *ᵥ w) (Classical.choose hi))
                          (charCorner I J χ))
                      (fun hi ↦ charLeft I J χ ⟨I k, hi⟩)) h = 1 at hw'
                    rwa [dite_eq_left (Set.mem_range_self (f := I) k), hIeq] at hw'
                have heq : smulAddChar (- (A⁻¹.transpose *ᵥ wJ) k) (charCorner I J χ) h =
                    smulAddChar (- (A⁻¹.transpose *ᵥ w₀) k) (charCorner I J χ) h :=
                  (eq_inv_of_mul_eq_one_right (hpt wJ hwJ)).trans
                    (eq_inv_of_mul_eq_one_right (hpt w₀ hw₀)).symm
                change charCorner I J χ (((A⁻¹.transpose *ᵥ (wJ - w₀)) k) * h) = 1
                rw [Matrix.mulVec_sub, Pi.sub_apply, sub_mul, (charCorner I J χ).map_sub_eq_div]
                simp only [smulAddChar_apply, neg_mul, (charCorner I J χ).map_neg_eq_inv] at heq
                rw [inv_inj.mp heq, div_self (fun hzero ↦ absurd hzero
                  (by rw [← norm_eq_zero, AddChar.norm_apply]; norm_num))]
              · change A.transpose *ᵥ (A⁻¹.transpose *ᵥ (wJ - w₀)) = wJ - w₀
                rw [Matrix.mulVec_mulVec, hAT_mul_AinvT, Matrix.one_mulVec]
            have hcard_U : (Nat.card { w : Fin r → H₀ | (fun k ↦ (w k : R)) ∈ U } : ℝ) ≤
                (4 / 5 : ℝ) ^ r * (Nat.card H₀ : ℝ) ^ r := by
              rw [show { w : Fin r → H₀ | (fun k ↦ (w k : R)) ∈ U } =
                  (hitH0Subgroup H₀ A.transpose T₀ ker : Set (Fin r → H₀)) from
                Set.ext fun w ↦ (mem_hitH0Subgroup_iff_mulVec_mem H₀ A.transpose T₀ ker w).symm,
                Nat.card_coe_set_eq]
              exact hHitT T₀ hT₀_card
            exact (measureReal_mono hS_sub (measure_ne_top _ _)).trans
              (prob_pi_coset_inter_le_of_card_le ξ h1H₀ hH₀_eq1 hη₀0 hη₀1 hη₀ U hcard_U w₀)
          · have hempty : S_ev = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun wJ hw ↦ hne ⟨wJ, hw⟩
            change (Measure.pi fun _ : Fin r ↦ ξ).real S_ev ≤ _
            rw [hempty, measureReal_empty]; exact pow_nonneg (sub_nonneg.mpr hη₀1) _
      _ = (Nat.choose r K₀ : ℝ) * (1 - η₀) ^ ((r / 4) / Nat.clog 2 (Nat.card H₀)) := by
          simp [colSets]
  refine hmeas_sum.trans ?_
  calc ∑ w : Fin m → R, μ_w.real {w} *
        ‖∫ v : Fin n → R, (∏ i : Fin n, (schurDualLeft M I J χ (w ∘ J) i (v i) : ℂ)) ∂μ_v‖
      ≤ ∑ w : Fin m → R, μ_w.real {w} *
          (1 - δ₀) ^ coordH0SupportCard H₀ (schurDualLeft M I J χ (w ∘ J)) := by
        refine Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left
          (norm_integral_pi_prod_addChar_H0_le ξ H₀ hδ₀0 hδ₀1 hδ₀ _) measureReal_nonneg
    _ = ∑ wJ : Fin r → R, (Measure.pi fun _ : Fin r ↦ ξ).real {wJ} *
          (1 - δ₀) ^ coordH0SupportCard H₀ (schurDualLeft M I J χ wJ) := hwJ_sum
    _ ≤ ∑ wJ : Fin r → R, (Measure.pi fun _ : Fin r ↦ ξ).real {wJ} *
          ((if coordH0SupportCard H₀ (schurDualLeft M I J χ wJ) ≤ K₀ then 1 else 0) +
            (1 - δ₀) ^ (K₀ + 1)) := by
        refine Finset.sum_le_sum fun wJ _ ↦ mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
        split_ifs with hle
        · exact (pow_le_one₀ (sub_nonneg.mpr hδ₀1) (sub_le_self _ hδ₀0)).trans
            (le_add_of_nonneg_right (pow_nonneg (sub_nonneg.mpr hδ₀1) _))
        · rw [zero_add]
          exact pow_le_pow_of_le_one (sub_nonneg.mpr hδ₀1) (sub_le_self _ hδ₀0) (by omega)
    _ = (Measure.pi fun _ : Fin r ↦ ξ).real
          {wJ | coordH0SupportCard H₀ (schurDualLeft M I J χ wJ) ≤ K₀} + (1 - δ₀) ^ (K₀ + 1) := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_pi_real_univ, one_mul]
        congr 1
        rw [measureReal_eq_sum_filter, Finset.sum_filter]
        exact Finset.sum_congr rfl fun wJ _ ↦ by split_ifs <;> simp
    _ ≤ (1 - δ₀) ^ (K₀ + 1) +
          (Nat.choose r K₀ : ℝ) * (1 - η₀) ^ ((r / 4) / Nat.clog 2 (Nat.card H₀)) := by
        linarith [hbad_prob]

/-- Conditional total-variation mixing bound between the i.i.d. border orbit law and the uniform
border orbit law for a fixed top-left matrix `M` satisfying `IsGoodMatrixForH0 H₀ M r K₀`. -/
theorem probTvDist_cond_goodMatrixForH0_le
    {R : Type*} [CommRing R] [IsLocalRing R] [Fintype R] [MeasurableSpace R]
    [MeasurableSingletonClass R] (ξ : Measure R) [IsProbabilityMeasure ξ]
    {H₀ : AddSubgroup R} (h1H₀ : (1 : R) ∈ H₀) {c₀ : R}
    (hH₀_eq1 : ξ ((c₀ + ·) '' (H₀ : Set R)) = 1)
    {η₀ δ₀ : ℝ} (hη₀0 : 0 ≤ η₀) (hη₀1 : η₀ ≤ 1)
    (hη₀ : ∀ (K : AddSubgroup R), K ≤ H₀ → K ≠ H₀ → ∀ c : R,
      ξ.real ((c + ·) '' (K : Set R)) ≤ 1 - η₀)
    (hδ₀0 : 0 ≤ δ₀) (hδ₀1 : δ₀ ≤ 1)
    (hδ₀ : ∀ χ : AddChar R ℂ, (∃ h ∈ H₀, χ h ≠ 1) → ‖∫ r : R, (χ r : ℂ) ∂ξ‖ ≤ 1 - δ₀)
    {n m r K₀ : ℕ} (hKr : K₀ ≤ r)
    (M : Matrix (Fin n) (Fin m) R) (hM : IsGoodMatrixForH0 H₀ M r K₀) :
    let μ_iid : Measure ((Fin n → R) × (Fin m → R) × R) :=
      (Measure.pi fun _ : Fin n ↦ ξ).prod ((Measure.pi fun _ : Fin m ↦ ξ).prod ξ)
    let μ_unif : Measure ((Fin n → R) × (Fin m → R) × R) := uniformFinMeasure _
    let f : ((Fin n → R) × (Fin m → R) × R) → UnitriangularOrbit R (n + 1) (m + 1) :=
      fun p ↦ unitriangularOrbitMap (borderMat M p.1 p.2.1 p.2.2)
    probTvDist (μ_iid.map f) (μ_unif.map f) ≤
      (Nat.card R : ℝ) ^ ((n - r) + (m - r) + 1) *
        ((1 - δ₀) ^ (K₀ + 1) +
          (Nat.choose r K₀ : ℝ) * (1 - η₀) ^ ((r / 4) / Nat.clog 2 (Nat.card H₀))) := by
  classical
  have hrow_rank : r ≤ Module.finrank (IsLocalRing.ResidueField R)
      (Submodule.span (IsLocalRing.ResidueField R)
        (Set.range (fun i : Fin n ↦ (M.map (IsLocalRing.residue R)) i))) :=
    hM.1.trans (Submodule.finrank_mono (Submodule.span_mono fun v ⟨i, _, hv⟩ ↦ ⟨i, hv.symm⟩))
  obtain ⟨S, hS, T, hT, hIJ⟩ := exists_powersetCard_isUnit_submatrix_of_le_finrank_span M hrow_rank
  let I := embOfPowersetCard S hS
  let J := embOfPowersetCard T hT
  have hGoodST := hM.2 S hS T hT hIJ
  let G := ({i : Fin n // i ∉ Set.range I} → R) × ({j : Fin m // j ∉ Set.range J} → R) × R
  let μ_iid : Measure ((Fin n → R) × (Fin m → R) × R) :=
    (Measure.pi fun _ : Fin n ↦ ξ).prod ((Measure.pi fun _ : Fin m ↦ ξ).prod ξ)
  let μ_unif : Measure ((Fin n → R) × (Fin m → R) × R) := uniformFinMeasure _
  let f : ((Fin n → R) × (Fin m → R) × R) → UnitriangularOrbit R (n + 1) (m + 1) :=
    fun p ↦ unitriangularOrbitMap (borderMat M p.1 p.2.1 p.2.2)
  have hf_eq : f = schurOrbitMap M I J ∘ schurCompress M I J :=
    funext fun ⟨v, w, c⟩ ↦ unitriangularOrbitMap_borderMat_eq_schurOrbitMap M I J hIJ v w c
  have hmeas_c : Measurable (schurCompress M I J) := fun s _ ↦ (Set.toFinite _).measurableSet
  have hmeas_s : Measurable (schurOrbitMap M I J) := fun s _ ↦ (Set.toFinite _).measurableSet
  have htv_le : probTvDist (μ_iid.map f) (μ_unif.map f) ≤
      probTvDist (μ_iid.map (schurCompress M I J)) (uniformFinMeasure G) := by
    have hmap_u : μ_unif.map (schurCompress M I J) = uniformFinMeasure G := by
      convert uniformFinMeasure_map_schurCompress M I J
    rw [hf_eq, ← Measure.map_map hmeas_s hmeas_c, ← Measure.map_map hmeas_s hmeas_c, hmap_u]
    exact probTvDist_map_le _ _ hmeas_s
  let B : ℝ := (1 - δ₀) ^ (K₀ + 1) +
    (Nat.choose r K₀ : ℝ) * (1 - η₀) ^ ((r / 4) / Nat.clog 2 (Nat.card H₀))
  have hB0 : 0 ≤ B := add_nonneg (pow_nonneg (sub_nonneg.mpr hδ₀1) _)
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sub_nonneg.mpr hη₀1) _))
  have hchar_le : ∀ χ : AddChar G ℂ, χ ≠ 1 →
      ‖∫ y : G, (χ y : ℂ) ∂(μ_iid.map (schurCompress M I J))‖ ≤ B := fun χ hχ ↦ by
    rw [integral_map hmeas_c.aemeasurable (Integrable.of_finite.aestronglyMeasurable)]
    have hprod (hc1 : charCorner I J χ = 1) :
        ∫ x, (χ (schurCompress M I J x) : ℂ) ∂μ_iid =
          (∫ v : Fin n → R, (∏ i : Fin n, (schurDualLeft M I J χ 0 i (v i) : ℂ))
            ∂(Measure.pi fun _ ↦ ξ)) *
          (∫ w : Fin m → R, (∏ j : Fin m, (schurDualRight M I J χ j (w j) : ℂ))
            ∂(Measure.pi fun _ ↦ ξ)) := by
      simp_rw [integral_fintype Integrable.of_finite, Fintype.sum_prod_type]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      have hξ1 : ∑ c : R, ξ.real {c} = 1 := by simp [sum_measureReal_singleton]
      have hc_sum : (∑ c : R, μ_iid.real {(v, w, c)} •
          (χ (schurCompress M I J (v, w, c)) : ℂ)) =
          ((Measure.pi fun _ ↦ ξ).real {v} * (Measure.pi fun _ ↦ ξ).real {w}) •
            ((∏ i : Fin n, (schurDualLeft M I J χ 0 i (v i) : ℂ)) *
             (∏ j : Fin m, (schurDualRight M I J χ j (w j) : ℂ))) := by
        have hterm :
            ∀ c : R, μ_iid.real {(v, w, c)} • (χ (schurCompress M I J (v, w, c)) : ℂ) =
              ξ.real {c} • (((Measure.pi fun _ ↦ ξ).real {v} *
                  (Measure.pi fun _ ↦ ξ).real {w}) •
                ((∏ i : Fin n, (schurDualLeft M I J χ 0 i (v i) : ℂ)) *
                 (∏ j : Fin m, (schurDualRight M I J χ j (w j) : ℂ)))) := fun c ↦ by
          have hpt : μ_iid.real {(v, w, c)} =
              (Measure.pi fun _ ↦ ξ).real {v} *
                ((Measure.pi fun _ ↦ ξ).real {w} * ξ.real {c}) := by
            simp [μ_iid, measureReal_def, ← Set.singleton_prod_singleton, Measure.prod_prod,
              ENNReal.toReal_mul]
          rw [addChar_schurCompress_apply_corner_one M I J χ hc1, hpt, Complex.real_smul,
            Complex.real_smul, Complex.real_smul]; push_cast; ring
        simp_rw [hterm, ← Finset.sum_smul, hξ1, one_smul]
      rw [hc_sum, Complex.real_smul, Complex.real_smul, Complex.real_smul]; push_cast; ring
    rcases addChar_compressed_ne_one_cases I J χ hχ with h1 | ⟨hc1, i₀, hi₀⟩ | ⟨hc1, _, j₀, hj₀⟩
    · exact norm_integral_schurCompress_of_corner_ne_one_H0 ξ h1H₀ hH₀_eq1 hη₀0 hη₀1 hη₀
        hδ₀0 hδ₀1 hδ₀ hKr M I J hIJ χ h1 (fun T₀ hT₀ ↦ hGoodST.1 T₀ hT₀ (charCorner I J χ) h1)
    · rw [hprod hc1, norm_mul]
      have hw_le1 : ‖∫ w : Fin m → R, (∏ j : Fin m, (schurDualRight M I J χ j (w j) : ℂ))
          ∂(Measure.pi fun _ ↦ ξ)‖ ≤ 1 :=
        (norm_integral_pi_prod_addChar_H0_le ξ H₀ hδ₀0 hδ₀1 hδ₀ _).trans
          (pow_le_one₀ (sub_nonneg.mpr hδ₀1) (sub_le_self _ hδ₀0))
      have hgt : K₀ < coordH0SupportCard H₀ (schurDualLeft M I J χ 0) := by
        rw [schurDualLeft_zero_eq_schurLeftLift]
        exact hGoodST.2.2.1 (charLeft I J χ) ⟨i₀, hi₀⟩
      have hv_le : ‖∫ v : Fin n → R, (∏ i : Fin n, (schurDualLeft M I J χ 0 i (v i) : ℂ))
          ∂(Measure.pi fun _ ↦ ξ)‖ ≤ (1 - δ₀) ^ (K₀ + 1) :=
        (norm_integral_pi_prod_addChar_H0_le ξ H₀ hδ₀0 hδ₀1 hδ₀ _).trans
          (pow_le_pow_of_le_one (sub_nonneg.mpr hδ₀1) (sub_le_self _ hδ₀0) hgt)
      exact (mul_le_of_le_one_right (norm_nonneg _) hw_le1).trans
        (hv_le.trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _)
          (pow_nonneg (sub_nonneg.mpr hη₀1) _))))
    · rw [hprod hc1, norm_mul]
      have hv_le1 : ‖∫ v : Fin n → R, (∏ i : Fin n, (schurDualLeft M I J χ 0 i (v i) : ℂ))
          ∂(Measure.pi fun _ ↦ ξ)‖ ≤ 1 :=
        (norm_integral_pi_prod_addChar_H0_le ξ H₀ hδ₀0 hδ₀1 hδ₀ _).trans
          (pow_le_one₀ (sub_nonneg.mpr hδ₀1) (sub_le_self _ hδ₀0))
      have hgt : K₀ < coordH0SupportCard H₀ (schurDualRight M I J χ) := by
        rw [schurDualRight_eq_schurRightLift]
        exact hGoodST.2.2.2 (charRight I J χ) ⟨j₀, hj₀⟩
      have hw_le : ‖∫ w : Fin m → R, (∏ j : Fin m, (schurDualRight M I J χ j (w j) : ℂ))
          ∂(Measure.pi fun _ ↦ ξ)‖ ≤ (1 - δ₀) ^ (K₀ + 1) :=
        (norm_integral_pi_prod_addChar_H0_le ξ H₀ hδ₀0 hδ₀1 hδ₀ _).trans
          (pow_le_pow_of_le_one (sub_nonneg.mpr hδ₀1) (sub_le_self _ hδ₀0) hgt)
      exact (mul_le_of_le_one_left (norm_nonneg _) hv_le1).trans
        (hw_le.trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _)
          (pow_nonneg (sub_nonneg.mpr hη₀1) _))))
  have hfour := four_mul_probTvDist_sq_le_sum_sq_fourier (μ_iid.map (schurCompress M I J))
  have hcard_G : Fintype.card G = (Nat.card R) ^ ((n - r) + (m - r) + 1) := by
    have hI_card : Fintype.card {i : Fin n // i ∉ Set.range I} = n - r := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Set.card_range_of_injective I.injective,
        Fintype.card_fin]
    have hJ_card : Fintype.card {j : Fin m // j ∉ Set.range J} = m - r := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Set.card_range_of_injective J.injective,
        Fintype.card_fin]
    simp only [G, Fintype.card_prod, Fintype.card_fun, hI_card, hJ_card, Nat.card_eq_fintype_card]
    rw [pow_add, pow_add, pow_one, mul_assoc]
  have hsum_le : ∑ χ : AddChar G ℂ,
        (if χ = 1 then 0 else ‖∫ y : G, (χ y : ℂ) ∂(μ_iid.map (schurCompress M I J))‖ ^ 2) ≤
      (Fintype.card G : ℝ) * B ^ 2 := by
    calc ∑ χ : AddChar G ℂ, _
        ≤ ∑ _ : AddChar G ℂ, B ^ 2 := by
          refine Finset.sum_le_sum fun χ _ ↦ ?_
          split_ifs with h1
          · exact sq_nonneg _
          · exact pow_le_pow_left₀ (norm_nonneg _) (hchar_le χ h1) 2
      _ = (Fintype.card G : ℝ) * B ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, AddChar.card_eq, nsmul_eq_mul]
  have hG1 : (1 : ℝ) ≤ (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos (α := G)
  have hsq : (2 * probTvDist (μ_iid.map (schurCompress M I J)) (uniformFinMeasure G)) ^ 2 ≤
      ((Fintype.card G : ℝ) * B) ^ 2 := by
    calc (2 * probTvDist (μ_iid.map (schurCompress M I J)) (uniformFinMeasure G)) ^ 2
        = 4 * probTvDist (μ_iid.map (schurCompress M I J)) (uniformFinMeasure G) ^ 2 := by ring
      _ ≤ (Fintype.card G : ℝ) * B ^ 2 := hfour.trans hsum_le
      _ ≤ (Fintype.card G : ℝ) ^ 2 * B ^ 2 :=
          mul_le_mul_of_nonneg_right (le_self_pow₀ hG1 (by norm_num)) (sq_nonneg _)
      _ = ((Fintype.card G : ℝ) * B) ^ 2 := by ring
  have h2d : 2 * probTvDist (μ_iid.map (schurCompress M I J)) (uniformFinMeasure G) ≤
      (Fintype.card G : ℝ) * B :=
    le_of_sq_le_sq hsq (mul_nonneg (zero_le_one.trans hG1) hB0)
  have hd_le : probTvDist (μ_iid.map (schurCompress M I J)) (uniformFinMeasure G) ≤
      (Fintype.card G : ℝ) * B := by
    have := probTvDist_nonneg (μ_iid.map (schurCompress M I J)) (uniformFinMeasure G)
    linarith
  refine htv_le.trans (hd_le.trans (le_of_eq ?_))
  rw [hcard_G]; push_cast; rfl

end ConditionalMixingH0

/-! ### 3. Exponential union bounds for `¬ IsGoodMatrixForH0` -/

section BadMatrixUnionBounds

private noncomputable def sumComplOfEmbedding {α ι : Type*} (f : α ↪ ι) :
    α ⊕ {i : ι // i ∉ Set.range f} ≃ ι := by
  classical
  let p : ι → Prop := fun i ↦ i ∈ Set.range f
  let e : α ≃ {i : ι // p i} :=
    { toFun := fun a ↦ ⟨f a, ⟨a, rfl⟩⟩
      invFun := fun i ↦ Classical.choose i.2
      left_inv := fun a ↦ f.injective (Classical.choose_spec (⟨a, rfl⟩ : f a ∈ Set.range f))
      right_inv := fun ⟨_, hi⟩ ↦ Subtype.ext (Classical.choose_spec hi) }
  exact (e.sumCongr (Equiv.refl _)).trans (Equiv.sumCompl p)

private lemma sumComplOfEmbedding_inl {α ι : Type*} (f : α ↪ ι) (a : α) :
    sumComplOfEmbedding f (.inl a) = f a := by
  classical
  rfl

private lemma piSumEquiv_symm_apply_embedding {R α ι : Type*} (f : α ↪ ι)
    (u : α → R) (y : {i : ι // i ∉ Set.range f} → R) (a : α) :
    (piSumEquiv (sumComplOfEmbedding f)).symm (u, y) (f a) = u a := by
  rw [← sumComplOfEmbedding_inl f a]
  change Sum.elim u y ((sumComplOfEmbedding f).symm (sumComplOfEmbedding f (.inl a))) = u a
  rw [Equiv.symm_apply_apply]
  rfl

private lemma piSumEquiv_symm_apply_not_mem {R α ι : Type*} (f : α ↪ ι)
    (u : α → R) (y : {i : ι // i ∉ Set.range f} → R) {i : ι} (hi : i ∉ Set.range f) :
    (piSumEquiv (sumComplOfEmbedding f)).symm (u, y) i = y ⟨i, hi⟩ := by
  classical
  have h1 : sumComplOfEmbedding f (.inr ⟨i, hi⟩) = i := by
    dsimp only [sumComplOfEmbedding]
    rw [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply,
      Equiv.sumCompl_apply_inr]
  have h2 : (piSumEquiv (sumComplOfEmbedding f)).symm (u, y)
      (sumComplOfEmbedding f (.inr ⟨i, hi⟩)) = y ⟨i, hi⟩ := by
    change Sum.elim u y ((sumComplOfEmbedding f).symm (sumComplOfEmbedding f (.inr ⟨i, hi⟩))) =
      y ⟨i, hi⟩
    rw [Equiv.symm_apply_apply]; rfl
  rwa [h1] at h2

private lemma measureReal_pi_fst_eq {R ι α β : Type*} [Fintype ι] [Fintype α] [Finite β]
    [Finite R] [MeasurableSpace R] [MeasurableSingletonClass R] (ξ : Measure R)
    [IsProbabilityMeasure ξ] (e : α ⊕ β ≃ ι) (P : (α → R) → Prop) :
    (Measure.pi fun _ : ι ↦ ξ).real {x | P (piSumEquiv e x).1} =
      (Measure.pi fun _ : α ↦ ξ).real {u | P u} := by
  classical
  let _ : Fintype β := Fintype.ofFinite β
  let _ : Fintype R := Fintype.ofFinite R
  rw [measureReal_eq_sum_filter, Finset.sum_filter, measureReal_eq_sum_filter, Finset.sum_filter]
  have h1 : (∑ x : ι → R, if P (piSumEquiv e x).1 then (Measure.pi fun _ ↦ ξ).real {x} else 0) =
      ∑ x : ι → R, (Measure.pi fun _ ↦ ξ).real {x} •
        (if P (piSumEquiv e x).1 then (1 : ℝ) else 0) :=
    Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp
  rw [h1, sum_pi_real_mul_piSumEquiv ξ e]
  simp_rw [(piSumEquiv e).apply_symm_apply]
  have hconst : ∑ y : β → R, (Measure.pi fun _ : β ↦ ξ).real {y} •
        ∑ u : α → R, (Measure.pi fun _ : α ↦ ξ).real {u} • (if P u then (1 : ℝ) else 0) =
      (∑ y : β → R, (Measure.pi fun _ : β ↦ ξ).real {y}) *
        ∑ u : α → R, (Measure.pi fun _ : α ↦ ξ).real {u} • (if P u then (1 : ℝ) else 0) := by
    simp_rw [smul_eq_mul, ← Finset.sum_mul]
  rw [hconst, sum_pi_real_univ, one_mul]
  exact Finset.sum_congr rfl fun u _ ↦ by split_ifs <;> simp

private lemma iidMatMeasure_real_transpose {R : Type*} [Finite R] [MeasurableSpace R]
    [MeasurableSingletonClass R] (ξ : Measure R) [IsProbabilityMeasure ξ] (n m : ℕ)
    (P : Matrix (Fin m) (Fin n) R → Prop) :
    (iidMatMeasure ξ n m).real {x | P (matOfPair x)ᵀ} =
      (iidMatMeasure ξ m n).real {y | P (matOfPair y)} := by
  classical
  let _ : Fintype R := Fintype.ofFinite R
  let eT : Fin m × Fin n ≃ Fin n × Fin m := Equiv.prodComm (Fin m) (Fin n)
  let eFn : (Fin m × Fin n → R) ≃ (Fin n × Fin m → R) := Equiv.piCongrLeft (fun _ ↦ R) eT
  rw [iidMatMeasure_def, iidMatMeasure_def, measureReal_eq_sum_filter, measureReal_eq_sum_filter,
    Finset.sum_filter, Finset.sum_filter]
  refine (Fintype.sum_equiv eFn _ _ fun y ↦ ?_).symm
  have hmat : (matOfPair (eFn y))ᵀ = matOfPair y := by
    ext a b
    change eFn y (eT (a, b)) = y (a, b)
    simp [eFn]
  rw [hmat]
  by_cases hy : P (matOfPair y)
  · simp only [hy, ↓reduceIte, measureReal_pi_singleton]
    exact Fintype.prod_equiv eT (fun p ↦ ξ.real {y p}) (fun q ↦ ξ.real {eFn y q})
      fun p ↦ by simp [eFn]
  · simp [hy]

private lemma prob_hitT_single_le {R : Type*} [CommRing R] [Nontrivial R] [Finite R]
    [MeasurableSpace R] [MeasurableSingletonClass R] (ξ : Measure R) [IsProbabilityMeasure ξ]
    {H₀ : AddSubgroup R} (h1H₀ : (1 : R) ∈ H₀)
    (hSub : ∀ S : Subring R, S ≠ ⊤ → ¬ (H₀ ≤ S.toAddSubgroup))
    {δ₀ : ℝ} (hδ₀0 : 0 < δ₀) (hδ₀1 : δ₀ < 1)
    (hδ₀ : ∀ (χ : AddChar R ℂ), (∃ h ∈ H₀, χ h ≠ 1) → ‖∫ x, χ x ∂ξ‖ ≤ 1 - δ₀)
    {n m r E : ℕ} (hE_pos : 1 ≤ E)
    (hE_base : (40 * (Nat.card R : ℝ)) ^ 2 ≤ (6 / 5 : ℝ) ^ E)
    (hr_eps : Nat.card R * E ≤ r)
    (hr_delta : (Nat.card R : ℝ) * (1 - δ₀) ^ (r / (Nat.card R * E)) ≤ 1 / 20)
    (hr_det : (2 : ℝ) ^ (Nat.card R + 1) * (246 / 320 : ℝ) ^ r ≤ 1)
    (I : Fin r ↪ Fin n) (J : Fin r ↪ Fin m)
    (T₀ : Finset (Fin r)) (hT₀ : T₀.card ≤ r / E) (χ : AddChar R ℂ) (hχ : χ ≠ 1) :
    (iidMatMeasure ξ n m).real
        { x | (4 / 5 : ℝ) ^ r * (Nat.card H₀ : ℝ) ^ r <
          (Nat.card (hitH0Subgroup H₀ ((matOfPair x).submatrix I J).transpose T₀
            (charMulKer H₀ χ)) : ℝ) } ≤
      (2 : ℝ) ^ (Nat.card R + 1) * (5166 / 6400 : ℝ) ^ r := by
  let fIJ : Fin r × Fin r ↪ Fin n × Fin m :=
    { toFun := fun p ↦ (I p.2, J p.1)
      inj' := fun p₁ p₂ h ↦
        Prod.ext (J.injective (congrArg Prod.snd h)) (I.injective (congrArg Prod.fst h)) }
  have hsub_eq : ∀ x : Fin n × Fin m → R,
      ((matOfPair x).submatrix I J).transpose =
        matOfPair (piSumEquiv (sumComplOfEmbedding fIJ) x).1 := fun x ↦ by
    ext l k; rfl
  have hm_eq : (iidMatMeasure ξ n m).real
      { x | (4 / 5 : ℝ) ^ r * (Nat.card H₀ : ℝ) ^ r <
        (Nat.card (hitH0Subgroup H₀ ((matOfPair x).submatrix I J).transpose T₀
          (charMulKer H₀ χ)) : ℝ) } =
      (iidMatMeasure ξ r r).real
        { z | (4 / 5 : ℝ) ^ r * (Nat.card H₀ : ℝ) ^ r <
          (Nat.card (hitH0Subgroup H₀ (matOfPair z) T₀ (charMulKer H₀ χ)) : ℝ) } := by
    simp_rw [hsub_eq, iidMatMeasure_def]
    exact measureReal_pi_fst_eq ξ (sumComplOfEmbedding fIJ)
      (fun z ↦ (4 / 5 : ℝ) ^ r * (Nat.card H₀ : ℝ) ^ r <
        (Nat.card (hitH0Subgroup H₀ (matOfPair z) T₀ (charMulKer H₀ χ)) : ℝ))
  rw [hm_eq]
  exact prob_hitH0Subgroup_gt_le ξ h1H₀ hSub hδ₀0 hδ₀1 hδ₀ (charMulKer H₀ χ)
    (charMulKer_ne_top h1H₀ hχ) hE_pos hE_base hr_eps hr_delta hr_det T₀ hT₀

private lemma prob_hitT_fail_le {R : Type*} [CommRing R] [IsLocalRing R] [Finite R]
    [MeasurableSpace R] [MeasurableSingletonClass R] (ξ : Measure R) [IsProbabilityMeasure ξ]
    {H₀ : AddSubgroup R} (h1H₀ : (1 : R) ∈ H₀)
    (hSub : ∀ S : Subring R, S ≠ ⊤ → ¬ (H₀ ≤ S.toAddSubgroup))
    {δ₀ : ℝ} (hδ₀0 : 0 < δ₀) (hδ₀1 : δ₀ < 1)
    (hδ₀ : ∀ (χ : AddChar R ℂ), (∃ h ∈ H₀, χ h ≠ 1) → ‖∫ x, χ x ∂ξ‖ ≤ 1 - δ₀)
    {n m r K₀ E : ℕ} (hE_pos : 1 ≤ E)
    (hE_base : (40 * (Nat.card R : ℝ)) ^ 2 ≤ (6 / 5 : ℝ) ^ E)
    (hr_eps : Nat.card R * E ≤ r)
    (hr_delta : (Nat.card R : ℝ) * (1 - δ₀) ^ (r / (Nat.card R * E)) ≤ 1 / 20)
    (hr_det : (2 : ℝ) ^ (Nat.card R + 1) * (246 / 320 : ℝ) ^ r ≤ 1)
    (hK₀_le : K₀ ≤ r / E) :
    (iidMatMeasure ξ n m).real
        { x | ∃ (S : Finset (Fin n)) (hS : S.card = r) (T : Finset (Fin m)) (hT : T.card = r),
          IsUnit ((matOfPair x).submatrix (embOfPowersetCard S hS) (embOfPowersetCard T hT)) ∧
          ∃ (T₀ : Finset (Fin r)), T₀.card = K₀ ∧ ∃ χ : AddChar R ℂ, χ ≠ 1 ∧
            (4 / 5 : ℝ) ^ r * (Nat.card H₀ : ℝ) ^ r <
              (Nat.card (hitH0Subgroup H₀
                ((matOfPair x).submatrix (embOfPowersetCard S hS)
                  (embOfPowersetCard T hT)).transpose T₀ (charMulKer H₀ χ)) : ℝ) } ≤
      (n.choose r : ℝ) * (m.choose r : ℝ) * (r.choose K₀ : ℝ) * (Nat.card R : ℝ) *
        ((2 : ℝ) ^ (Nat.card R + 1) * (5166 / 6400 : ℝ) ^ r) := by
  classical
  let _ : Fintype R := Fintype.ofFinite R
  let candsS := Finset.powersetCard r (Finset.univ : Finset (Fin n))
  let candsT := Finset.powersetCard r (Finset.univ : Finset (Fin m))
  let candsT0 := Finset.powersetCard K₀ (Finset.univ : Finset (Fin r))
  let candsChi : Finset (AddChar R ℂ) := Finset.univ.filter (· ≠ 1)
  let ev : Finset (Fin n) × Finset (Fin m) × Finset (Fin r) × AddChar R ℂ →
      Set (Fin n × Fin m → R) := fun p ↦
    if hp : p.1.card = r ∧ p.2.1.card = r then
      { x | (4 / 5 : ℝ) ^ r * (Nat.card H₀ : ℝ) ^ r <
        (Nat.card (hitH0Subgroup H₀
          ((matOfPair x).submatrix (embOfPowersetCard p.1 hp.1)
            (embOfPowersetCard p.2.1 hp.2)).transpose p.2.2.1 (charMulKer H₀ p.2.2.2)) : ℝ) }
    else ∅
  have hcover : { x : Fin n × Fin m → R |
      ∃ (S : Finset (Fin n)) (hS : S.card = r) (T : Finset (Fin m)) (hT : T.card = r),
        IsUnit ((matOfPair x).submatrix (embOfPowersetCard S hS) (embOfPowersetCard T hT)) ∧
        ∃ (T₀ : Finset (Fin r)), T₀.card = K₀ ∧ ∃ χ : AddChar R ℂ, χ ≠ 1 ∧
          (4 / 5 : ℝ) ^ r * (Nat.card H₀ : ℝ) ^ r <
            (Nat.card (hitH0Subgroup H₀
              ((matOfPair x).submatrix (embOfPowersetCard S hS)
                (embOfPowersetCard T hT)).transpose T₀ (charMulKer H₀ χ)) : ℝ) } ⊆
      ⋃ p ∈ candsS ×ˢ (candsT ×ˢ (candsT0 ×ˢ candsChi)), ev p := by
    rintro x ⟨S, hS, T, hT, _, T₀, hT₀, χ, hχ, hx⟩
    refine Set.mem_iUnion₂.mpr ⟨(S, T, T₀, χ), ?_, ?_⟩
    · refine Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩,
        Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT⟩,
          Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT₀⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hχ⟩⟩⟩⟩
    · dsimp only [ev]; rw [dite_eq_left ⟨hS, hT⟩]; exact hx
  refine (measureReal_mono hcover (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ?_)
  let B := (2 : ℝ) ^ (Nat.card R + 1) * (5166 / 6400 : ℝ) ^ r
  calc ∑ p ∈ candsS ×ˢ (candsT ×ˢ (candsT0 ×ˢ candsChi)), (iidMatMeasure ξ n m).real (ev p)
      ≤ ∑ _ ∈ candsS ×ˢ (candsT ×ˢ (candsT0 ×ˢ candsChi)), B := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        rcases Finset.mem_product.mp hp with ⟨hpS, hp2⟩
        rcases Finset.mem_product.mp hp2 with ⟨hpT, hp3⟩
        rcases Finset.mem_product.mp hp3 with ⟨hpT0, hpChi⟩
        have hS : p.1.card = r := (Finset.mem_powersetCard.mp hpS).2
        have hT : p.2.1.card = r := (Finset.mem_powersetCard.mp hpT).2
        have hT0 : p.2.2.1.card = K₀ := (Finset.mem_powersetCard.mp hpT0).2
        have hChi : p.2.2.2 ≠ 1 := (Finset.mem_filter.mp hpChi).2
        dsimp only [ev]
        rw [dite_eq_left ⟨hS, hT⟩]
        exact prob_hitT_single_le ξ h1H₀ hSub hδ₀0 hδ₀1 hδ₀ hE_pos hE_base hr_eps hr_delta
          hr_det (embOfPowersetCard p.1 hS) (embOfPowersetCard p.2.1 hT) p.2.2.1 (hT0 ▸ hK₀_le)
          p.2.2.2 hChi
    _ = ((candsS ×ˢ (candsT ×ˢ (candsT0 ×ˢ candsChi))).card : ℝ) * B := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n.choose r : ℝ) * (m.choose r : ℝ) * (r.choose K₀ : ℝ) * (Nat.card R : ℝ) * B := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        simp only [Finset.card_product, candsS, candsT, candsT0, candsChi,
          Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Nat.cast_mul]
        have hchi_le : (Finset.filter (· ≠ (1 : AddChar R ℂ)) Finset.univ).card ≤ Nat.card R := by
          calc (Finset.filter (· ≠ (1 : AddChar R ℂ)) Finset.univ).card
              ≤ (Finset.univ : Finset (AddChar R ℂ)).card := Finset.card_filter_le _ _
            _ = Nat.card R := by
                rw [Finset.card_univ, AddChar.card_eq, Nat.card_eq_fintype_card]
        have hchi_real : ((Finset.filter (· ≠ (1 : AddChar R ℂ)) Finset.univ).card : ℝ) ≤
            (Nat.card R : ℝ) := by exact_mod_cast hchi_le
        calc (n.choose r : ℝ) * ((m.choose r : ℝ) * ((r.choose K₀ : ℝ) *
              ((Finset.filter (· ≠ (1 : AddChar R ℂ)) Finset.univ).card : ℝ)))
            ≤ (n.choose r : ℝ) * ((m.choose r : ℝ) * ((r.choose K₀ : ℝ) * (Nat.card R : ℝ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hchi_real (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
                (Nat.cast_nonneg _)
          _ = (n.choose r : ℝ) * (m.choose r : ℝ) * (r.choose K₀ : ℝ) * (Nat.card R : ℝ) := by
              ring

private lemma prob_hit_fail_le {R : Type*} [CommRing R] [IsLocalRing R] [Finite R]
    [MeasurableSpace R] [MeasurableSingletonClass R] (ξ : Measure R) [IsProbabilityMeasure ξ]
    {H₀ : AddSubgroup R} (h1H₀ : (1 : R) ∈ H₀)
    (hSub : ∀ S : Subring R, S ≠ ⊤ → ¬ (H₀ ≤ S.toAddSubgroup))
    {δ₀ : ℝ} (hδ₀0 : 0 < δ₀) (hδ₀1 : δ₀ < 1)
    (hδ₀ : ∀ (χ : AddChar R ℂ), (∃ h ∈ H₀, χ h ≠ 1) → ‖∫ x, χ x ∂ξ‖ ≤ 1 - δ₀)
    {n m r K₀ E : ℕ} (hE_pos : 1 ≤ E)
    (hE_base : (40 * (Nat.card R : ℝ)) ^ 2 ≤ (6 / 5 : ℝ) ^ E)
    (hr_eps : Nat.card R * E ≤ r)
    (hr_delta : (Nat.card R : ℝ) * (1 - δ₀) ^ (r / (Nat.card R * E)) ≤ 1 / 20)
    (hr_det : (2 : ℝ) ^ (Nat.card R + 1) * (246 / 320 : ℝ) ^ r ≤ 1)
    (hK₀_le : K₀ ≤ r / E) :
    (iidMatMeasure ξ n m).real
        { x | ∃ (S : Finset (Fin n)) (hS : S.card = r) (T : Finset (Fin m)) (hT : T.card = r),
          IsUnit ((matOfPair x).submatrix (embOfPowersetCard S hS) (embOfPowersetCard T hT)) ∧
          ∃ (T₀ : Finset (Fin r)), T₀.card = K₀ ∧ ∃ χ : AddChar R ℂ, χ ≠ 1 ∧
            (4 / 5 : ℝ) ^ r * (Nat.card H₀ : ℝ) ^ r <
              (Nat.card (hitH0Subgroup H₀
                ((matOfPair x).submatrix (embOfPowersetCard S hS)
                  (embOfPowersetCard T hT)) T₀ (charMulKer H₀ χ)) : ℝ) } ≤
      (n.choose r : ℝ) * (m.choose r : ℝ) * (r.choose K₀ : ℝ) * (Nat.card R : ℝ) *
        ((2 : ℝ) ^ (Nat.card R + 1) * (5166 / 6400 : ℝ) ^ r) := by
  let P : Matrix (Fin m) (Fin n) R → Prop := fun N ↦
    ∃ (T : Finset (Fin m)) (hT : T.card = r) (S : Finset (Fin n)) (hS : S.card = r),
      IsUnit (N.submatrix (embOfPowersetCard T hT) (embOfPowersetCard S hS)) ∧
      ∃ (T₀ : Finset (Fin r)), T₀.card = K₀ ∧ ∃ χ : AddChar R ℂ, χ ≠ 1 ∧
        (4 / 5 : ℝ) ^ r * (Nat.card H₀ : ℝ) ^ r <
          (Nat.card (hitH0Subgroup H₀
            (N.submatrix (embOfPowersetCard T hT)
              (embOfPowersetCard S hS)).transpose T₀ (charMulKer H₀ χ)) : ℝ)
  have heq : { x : Fin n × Fin m → R |
      ∃ (S : Finset (Fin n)) (hS : S.card = r) (T : Finset (Fin m)) (hT : T.card = r),
        IsUnit ((matOfPair x).submatrix (embOfPowersetCard S hS) (embOfPowersetCard T hT)) ∧
        ∃ (T₀ : Finset (Fin r)), T₀.card = K₀ ∧ ∃ χ : AddChar R ℂ, χ ≠ 1 ∧
          (4 / 5 : ℝ) ^ r * (Nat.card H₀ : ℝ) ^ r <
            (Nat.card (hitH0Subgroup H₀
              ((matOfPair x).submatrix (embOfPowersetCard S hS)
                (embOfPowersetCard T hT)) T₀ (charMulKer H₀ χ)) : ℝ) } =
      { x | P (matOfPair x)ᵀ } := by
    ext x
    simp only [Set.mem_ofPred_eq, P]
    constructor
    · rintro ⟨S, hS, T, hT, hU, T₀, hT0, χ, hχ, hcard⟩
      have hU' : IsUnit ((matOfPair x)ᵀ.submatrix (embOfPowersetCard T hT)
          (embOfPowersetCard S hS)) := by
        rw [show (matOfPair x)ᵀ.submatrix (embOfPowersetCard T hT) (embOfPowersetCard S hS) =
            ((matOfPair x).submatrix (embOfPowersetCard S hS) (embOfPowersetCard T hT))ᵀ from rfl]
        rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
        exact (Matrix.isUnit_iff_isUnit_det _).mp hU
      exact ⟨T, hT, S, hS, hU', T₀, hT0, χ, hχ, hcard⟩
    · rintro ⟨T, hT, S, hS, hU, T₀, hT0, χ, hχ, hcard⟩
      have hU' : IsUnit ((matOfPair x).submatrix (embOfPowersetCard S hS)
          (embOfPowersetCard T hT)) := by
        rw [Matrix.isUnit_iff_isUnit_det, ← Matrix.det_transpose]
        exact (Matrix.isUnit_iff_isUnit_det _).mp hU
      exact ⟨S, hS, T, hT, hU', T₀, hT0, χ, hχ, hcard⟩
  rw [heq, iidMatMeasure_real_transpose]
  refine (prob_hitT_fail_le ξ h1H₀ hSub hδ₀0 hδ₀1 hδ₀ hE_pos hE_base hr_eps hr_delta hr_det
    hK₀_le).trans_eq (by ring)

private lemma prob_leftDualLift_single_le {R : Type*} [CommRing R] [IsLocalRing R]
    [Finite R] [MeasurableSpace R] [MeasurableSingletonClass R] (ξ : Measure R)
    [IsProbabilityMeasure ξ] {H₀ : AddSubgroup R} (h1H₀ : (1 : R) ∈ H₀) {c₀ : R}
    (hH₀_eq1 : ξ ((c₀ + ·) '' (H₀ : Set R)) = 1)
    {η₀ : ℝ} (hη₀0 : 0 ≤ η₀) (hη₀1 : η₀ ≤ 1)
    (hη₀ : ∀ (K : AddSubgroup R), K ≤ H₀ → K ≠ H₀ → ∀ c : R,
      ξ.real ((c + ·) '' (K : Set R)) ≤ 1 - η₀)
    {n m r K₀ : ℕ} (I : Fin r ↪ Fin n) (J : Fin r ↪ Fin m) (T₀ : Finset (Fin r))
    (_hT₀ : T₀.card = K₀)
    (ψ : {i : Fin n // i ∉ Set.range I} → AddChar R ℂ)
    (i₀ : {i : Fin n // i ∉ Set.range I}) (_hi₀ : ψ i₀ ≠ 1) :
    (iidMatMeasure ξ n m).real
        { x | IsUnit ((matOfPair x).submatrix I J) ∧
          (Nat.card (hitH0Subgroup H₀ ((matOfPair x).submatrix I J).transpose T₀
            (charMulKer H₀ (ψ i₀))) : ℝ) ≤ (4 / 5 : ℝ) ^ r * (Nat.card H₀ : ℝ) ^ r ∧
          ∀ k ∈ T₀ᶜ, ∀ h ∈ H₀, schurLeftLift (matOfPair x) I J ψ (I k) h = 1 } ≤
      (1 - η₀) ^ ((r / 4) / Nat.clog 2 (Nat.card H₀)) := by
  classical
  let _ : Fintype R := Fintype.ofFinite R
  let fRow : Fin r ↪ Fin n × Fin m :=
    { toFun := fun l ↦ (i₀.1, J l)
      inj' := fun l₁ l₂ h ↦ J.injective (congrArg Prod.snd h) }
  let eRow := sumComplOfEmbedding fRow
  rw [iidMatMeasure_def]
  refine measureReal_pi_cond_le_of_equiv ξ eRow _ fun y ↦ ?_
  let fib : Set (Fin r → R) :=
    { u | IsUnit ((matOfPair ((piSumEquiv eRow).symm (u, y))).submatrix I J) ∧
      (Nat.card (hitH0Subgroup H₀ ((matOfPair ((piSumEquiv eRow).symm (u, y))).submatrix
        I J).transpose T₀ (charMulKer H₀ (ψ i₀))) : ℝ) ≤ (4 / 5 : ℝ) ^ r * (Nat.card H₀ : ℝ) ^ r ∧
      ∀ k ∈ T₀ᶜ, ∀ h ∈ H₀,
        schurLeftLift (matOfPair ((piSumEquiv eRow).symm (u, y))) I J ψ (I k) h = 1 }
  change (Measure.pi fun _ : Fin r ↦ ξ).real fib ≤ _
  by_cases hne : ∃ u₀ : Fin r → R, u₀ ∈ fib
  · obtain ⟨u₀, hu₀⟩ := hne
    let M₀ := matOfPair ((piSumEquiv eRow).symm (u₀, y))
    let A := M₀.submatrix I J
    have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).mp hu₀.1
    have hAT_mul_AinvT : A.transpose * A⁻¹.transpose = 1 := by
      rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul A hAdet, Matrix.transpose_one]
    have hIJ_indep : ∀ u : Fin r → R,
        (matOfPair ((piSumEquiv eRow).symm (u, y))).submatrix I J = A := fun u ↦ by
      ext k l
      have hnot : (I k, J l) ∉ Set.range fRow := by
        rintro ⟨l', hl'⟩
        exact i₀.2 ⟨k, (congrArg Prod.fst hl').symm⟩
      change (piSumEquiv eRow).symm (u, y) (I k, J l) =
        (piSumEquiv eRow).symm (u₀, y) (I k, J l)
      rw [piSumEquiv_symm_apply_not_mem fRow u y hnot,
        piSumEquiv_symm_apply_not_mem fRow u₀ y hnot]
    have hother_indep : ∀ (u : Fin r → R) (i' : {i : Fin n // i ∉ Set.range I}),
        i' ≠ i₀ → ∀ l : Fin r,
          matOfPair ((piSumEquiv eRow).symm (u, y)) i'.1 (J l) = M₀ i'.1 (J l) := by
      intro u i' hi' l
      have hnot : (i'.1, J l) ∉ Set.range fRow := by
        rintro ⟨l', hl'⟩
        exact hi' (Subtype.ext (congrArg Prod.fst hl').symm)
      change (piSumEquiv eRow).symm (u, y) (i'.1, J l) =
        (piSumEquiv eRow).symm (u₀, y) (i'.1, J l)
      rw [piSumEquiv_symm_apply_not_mem fRow u y hnot,
        piSumEquiv_symm_apply_not_mem fRow u₀ y hnot]
    have hi0_eq : ∀ u : Fin r → R, ∀ l : Fin r,
        matOfPair ((piSumEquiv eRow).symm (u, y)) i₀.1 (J l) = u l := fun u l ↦ by
      change (piSumEquiv eRow).symm (u, y) (fRow l) = u l
      exact piSumEquiv_symm_apply_embedding fRow u y l
    let ker := charMulKer H₀ (ψ i₀)
    let U : AddSubgroup (Fin r → R) :=
      (sparseVecSubgroup T₀ ker).map A.transpose.mulVecLin.toAddMonoidHom
    have hfib_sub : fib ⊆ (u₀ + ·) '' (U : Set (Fin r → R)) := by
      intro u hu
      refine ⟨u - u₀, ?_, add_sub_cancel u₀ u⟩
      refine AddSubgroup.mem_map.mpr ⟨A⁻¹.transpose *ᵥ (u - u₀), ?_, ?_⟩
      · intro k hk
        refine mem_charMulKer_iff.mpr fun h hh ↦ ?_
        have hIeq : Classical.choose (Set.mem_range_self (f := I) k) = k :=
          I.injective (Classical.choose_spec (Set.mem_range_self (f := I) k))
        have h1 := hu.2.2 k (Finset.mem_compl.mpr hk) h hh
        have h0 := hu₀.2.2 k (Finset.mem_compl.mpr hk) h hh
        dsimp only [schurLeftLift] at h1 h0
        rw [dite_eq_left (Set.mem_range_self (f := I) k), hIeq] at h1 h0
        have hsplit : ∀ (v : Fin r → R),
            (∏ i' : {i' : Fin n // i' ∉ Set.range I},
              smulAddChar (- ∑ l : Fin r,
                matOfPair ((piSumEquiv eRow).symm (v, y)) i'.1 (J l) *
                  ((matOfPair ((piSumEquiv eRow).symm (v, y))).submatrix I J)⁻¹ l k)
                (ψ i')) h =
            (∏ i' ∈ Finset.univ.erase i₀,
              smulAddChar (- ∑ l : Fin r, M₀ i'.1 (J l) * A⁻¹ l k) (ψ i') h) *
              smulAddChar (- ∑ l : Fin r, v l * A⁻¹ l k) (ψ i₀) h := fun v ↦ by
          rw [← Finset.mul_prod_erase (s := Finset.univ) (a := i₀) _ (Finset.mem_univ _),
            FunLike.coe_mul, Pi.mul_apply, prod_addChar_apply, mul_comm]
          congr 1
          · refine Finset.prod_congr rfl fun i' hi' ↦ ?_
            have hne' : i' ≠ i₀ := (Finset.mem_erase.mp hi').1
            rw [hIJ_indep v]
            congr 3
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [hother_indep v i' hne' l]
          · rw [hIJ_indep v]
            congr 3
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [hi0_eq v l]
        rw [hsplit u] at h1
        rw [hsplit u₀] at h0
        have heq : smulAddChar (- ∑ l : Fin r, u l * A⁻¹ l k) (ψ i₀) h =
            smulAddChar (- ∑ l : Fin r, u₀ l * A⁻¹ l k) (ψ i₀) h :=
          (eq_inv_of_mul_eq_one_right h1).trans (eq_inv_of_mul_eq_one_right h0).symm
        change ψ i₀ (((A⁻¹.transpose *ᵥ (u - u₀)) k) * h) = 1
        have hdot : (A⁻¹.transpose *ᵥ (u - u₀)) k =
            (∑ l : Fin r, u l * A⁻¹ l k) - (∑ l : Fin r, u₀ l * A⁻¹ l k) := by
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.sub_apply]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun l _ ↦ by ring
        rw [hdot, sub_mul, (ψ i₀).map_sub_eq_div]
        simp only [smulAddChar_apply, neg_mul, (ψ i₀).map_neg_eq_inv] at heq
        rw [inv_inj.mp heq, div_self (fun hzero ↦ absurd hzero
          (by rw [← norm_eq_zero, AddChar.norm_apply]; norm_num))]
      · change A.transpose *ᵥ (A⁻¹.transpose *ᵥ (u - u₀)) = u - u₀
        rw [Matrix.mulVec_mulVec, hAT_mul_AinvT, Matrix.one_mulVec]
    have hcard_U : (Nat.card { w : Fin r → H₀ | (fun k ↦ (w k : R)) ∈ U } : ℝ) ≤
        (4 / 5 : ℝ) ^ r * (Nat.card H₀ : ℝ) ^ r := by
      have heq_set : { w : Fin r → H₀ | (fun k ↦ (w k : R)) ∈ U } =
          (hitH0Subgroup H₀ A.transpose T₀ ker : Set (Fin r → H₀)) := by
        ext w
        exact (mem_hitH0Subgroup_iff_mulVec_mem H₀ A.transpose T₀ ker w).symm
      rw [heq_set, Nat.card_coe_set_eq]
      exact hu₀.2.1
    exact (measureReal_mono hfib_sub (measure_ne_top _ _)).trans
      (prob_pi_coset_inter_le_of_card_le ξ h1H₀ hH₀_eq1 hη₀0 hη₀1 hη₀ U hcard_U u₀)
  · have hempty : fib = ∅ := by
      ext u; simp only [Set.mem_empty_iff_false, iff_false]
      exact fun hu ↦ hne ⟨u, hu⟩
    rw [hempty, measureReal_empty]
    exact pow_nonneg (sub_nonneg.mpr hη₀1) _

private lemma prob_leftDualLift_fail_le {R : Type*} [CommRing R] [IsLocalRing R]
    [Finite R] [MeasurableSpace R] [MeasurableSingletonClass R] (ξ : Measure R)
    [IsProbabilityMeasure ξ] {H₀ : AddSubgroup R} (h1H₀ : (1 : R) ∈ H₀) {c₀ : R}
    (hH₀_eq1 : ξ ((c₀ + ·) '' (H₀ : Set R)) = 1)
    {η₀ : ℝ} (hη₀0 : 0 ≤ η₀) (hη₀1 : η₀ ≤ 1)
    (hη₀ : ∀ (K : AddSubgroup R), K ≤ H₀ → K ≠ H₀ → ∀ c : R,
      ξ.real ((c + ·) '' (K : Set R)) ≤ 1 - η₀)
    {n m r K₀ : ℕ} (hKr : K₀ ≤ r) :
    (iidMatMeasure ξ n m).real
        { x | ∃ (S : Finset (Fin n)) (hS : S.card = r) (T : Finset (Fin m)) (hT : T.card = r),
          IsUnit ((matOfPair x).submatrix (embOfPowersetCard S hS) (embOfPowersetCard T hT)) ∧
          (∀ (T₀ : Finset (Fin r)), T₀.card = K₀ → ∀ (χ : AddChar R ℂ), χ ≠ 1 →
            (Nat.card (hitH0Subgroup H₀
              ((matOfPair x).submatrix (embOfPowersetCard S hS)
                (embOfPowersetCard T hT)).transpose T₀ (charMulKer H₀ χ)) : ℝ) ≤
              (4 / 5 : ℝ) ^ r * (Nat.card H₀ : ℝ) ^ r) ∧
          ∃ (ψ : {i : Fin n // i ∉ Set.range (embOfPowersetCard S hS)} → AddChar R ℂ),
            (∃ i₀, ψ i₀ ≠ 1) ∧
            coordH0SupportCard H₀
              (schurLeftLift (matOfPair x) (embOfPowersetCard S hS)
                (embOfPowersetCard T hT) ψ) ≤ K₀ } ≤
      (n.choose r : ℝ) * (m.choose r : ℝ) * (r.choose K₀ : ℝ) * (Nat.card R : ℝ) ^ (n - r) *
        (1 - η₀) ^ ((r / 4) / Nat.clog 2 (Nat.card H₀)) := by
  classical
  let _ : Fintype R := Fintype.ofFinite R
  let candsS := Finset.powersetCard r (Finset.univ : Finset (Fin n))
  let candsT := Finset.powersetCard r (Finset.univ : Finset (Fin m))
  let candsT0 := Finset.powersetCard K₀ (Finset.univ : Finset (Fin r))
  let B := (1 - η₀) ^ ((r / 4) / Nat.clog 2 (Nat.card H₀))
  let setST : Finset (Fin n) → Finset (Fin m) → Set (Fin n × Fin m → R) := fun S T ↦
    if hST : S.card = r ∧ T.card = r then
      let I := embOfPowersetCard S hST.1
      let J := embOfPowersetCard T hST.2
      { x | IsUnit ((matOfPair x).submatrix I J) ∧
        (∀ (T₀ : Finset (Fin r)), T₀.card = K₀ → ∀ (χ : AddChar R ℂ), χ ≠ 1 →
          (Nat.card (hitH0Subgroup H₀ ((matOfPair x).submatrix I J).transpose T₀
            (charMulKer H₀ χ)) : ℝ) ≤ (4 / 5 : ℝ) ^ r * (Nat.card H₀ : ℝ) ^ r) ∧
        ∃ (ψ : {i : Fin n // i ∉ Set.range I} → AddChar R ℂ),
          (∃ i₀, ψ i₀ ≠ 1) ∧ coordH0SupportCard H₀ (schurLeftLift (matOfPair x) I J ψ) ≤ K₀ }
    else ∅
  have hcover : { x : Fin n × Fin m → R |
      ∃ (S : Finset (Fin n)) (hS : S.card = r) (T : Finset (Fin m)) (hT : T.card = r),
        IsUnit ((matOfPair x).submatrix (embOfPowersetCard S hS) (embOfPowersetCard T hT)) ∧
        (∀ (T₀ : Finset (Fin r)), T₀.card = K₀ → ∀ (χ : AddChar R ℂ), χ ≠ 1 →
          (Nat.card (hitH0Subgroup H₀
            ((matOfPair x).submatrix (embOfPowersetCard S hS)
              (embOfPowersetCard T hT)).transpose T₀ (charMulKer H₀ χ)) : ℝ) ≤
            (4 / 5 : ℝ) ^ r * (Nat.card H₀ : ℝ) ^ r) ∧
        ∃ (ψ : {i : Fin n // i ∉ Set.range (embOfPowersetCard S hS)} → AddChar R ℂ),
          (∃ i₀, ψ i₀ ≠ 1) ∧
          coordH0SupportCard H₀
            (schurLeftLift (matOfPair x) (embOfPowersetCard S hS)
              (embOfPowersetCard T hT) ψ) ≤ K₀ } ⊆
      ⋃ p ∈ candsS ×ˢ candsT, setST p.1 p.2 := by
    rintro x ⟨S, hS, T, hT, hx⟩
    refine Set.mem_iUnion₂.mpr ⟨(S, T), Finset.mem_product.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩,
       Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT⟩⟩, ?_⟩
    dsimp only [setST]; rw [dite_eq_left ⟨hS, hT⟩]; exact hx
  refine (measureReal_mono hcover (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ?_)
  have hterm : ∀ p ∈ candsS ×ˢ candsT, (iidMatMeasure ξ n m).real (setST p.1 p.2) ≤
      (r.choose K₀ : ℝ) * (Nat.card R : ℝ) ^ (n - r) * B := by
    intro p hp
    rcases Finset.mem_product.mp hp with ⟨hpS, hpT⟩
    have hS : p.1.card = r := (Finset.mem_powersetCard.mp hpS).2
    have hT : p.2.card = r := (Finset.mem_powersetCard.mp hpT).2
    let I := embOfPowersetCard p.1 hS
    let J := embOfPowersetCard p.2 hT
    dsimp only [setST]; rw [dite_eq_left ⟨hS, hT⟩]
    let candsPsi : Finset ({i : Fin n // i ∉ Set.range I} → AddChar R ℂ) :=
      Finset.univ.filter fun ψ ↦ ∃ i₀, ψ i₀ ≠ 1
    let subEv : Finset (Fin r) × ({i : Fin n // i ∉ Set.range I} → AddChar R ℂ) →
        Set (Fin n × Fin m → R) := fun q ↦
      if hq : q.2 ∈ candsPsi then
        let i₀ := Classical.choose (Finset.mem_filter.mp hq).2
        { x | IsUnit ((matOfPair x).submatrix I J) ∧
          (Nat.card (hitH0Subgroup H₀ ((matOfPair x).submatrix I J).transpose q.1
            (charMulKer H₀ (q.2 i₀))) : ℝ) ≤ (4 / 5 : ℝ) ^ r * (Nat.card H₀ : ℝ) ^ r ∧
          ∀ k ∈ q.1ᶜ, ∀ h ∈ H₀, schurLeftLift (matOfPair x) I J q.2 (I k) h = 1 }
      else ∅
    have hsub : { x : Fin n × Fin m → R | IsUnit ((matOfPair x).submatrix I J) ∧
          (∀ (T₀ : Finset (Fin r)), T₀.card = K₀ → ∀ (χ : AddChar R ℂ), χ ≠ 1 →
            (Nat.card (hitH0Subgroup H₀ ((matOfPair x).submatrix I J).transpose T₀
              (charMulKer H₀ χ)) : ℝ) ≤ (4 / 5 : ℝ) ^ r * (Nat.card H₀ : ℝ) ^ r) ∧
          ∃ (ψ : {i : Fin n // i ∉ Set.range I} → AddChar R ℂ),
            (∃ i₀, ψ i₀ ≠ 1) ∧ coordH0SupportCard H₀ (schurLeftLift (matOfPair x) I J ψ) ≤ K₀ } ⊆
        ⋃ q ∈ candsT0 ×ˢ candsPsi, subEv q := by
      rintro x ⟨hU, hHit, ψ, hψ_ne, hsupp⟩
      simp only [coordH0SupportCard_eq_card_filter] at hsupp
      let suppI : Finset (Fin r) :=
        Finset.univ.filter fun k ↦ ∃ h ∈ H₀, schurLeftLift (matOfPair x) I J ψ (I k) h ≠ 1
      have hcard_le : suppI.card ≤ K₀ := by
        refine (Finset.card_le_card_of_injOn I (fun k hk ↦ ?_)
          (fun _ _ _ _ h ↦ I.injective h)).trans hsupp
        exact Finset.mem_coe.mpr
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩)
      obtain ⟨T₀, hT₀_mem, hT₀_sub⟩ := exists_finset_powersetCard_subset hKr suppI hcard_le
      have hψ_mem : ψ ∈ candsPsi := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hψ_ne⟩
      refine Set.mem_iUnion₂.mpr ⟨(T₀, ψ), Finset.mem_product.mpr ⟨hT₀_mem, hψ_mem⟩, ?_⟩
      dsimp only [subEv]; rw [dite_eq_left hψ_mem]
      let i₀ := Classical.choose (Finset.mem_filter.mp hψ_mem).2
      have hi₀ : ψ i₀ ≠ 1 := Classical.choose_spec (Finset.mem_filter.mp hψ_mem).2
      refine ⟨hU, hHit T₀ (Finset.mem_powersetCard.mp hT₀_mem).2 (ψ i₀) hi₀, fun k hk h hh ↦ ?_⟩
      by_contra hne
      exact (Finset.mem_compl.mp hk)
        (hT₀_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hh, hne⟩))
    have hpsi_card : (candsPsi.card : ℝ) ≤ (Nat.card R : ℝ) ^ (n - r) := by
      have hI_card : Fintype.card {i : Fin n // i ∉ Set.range I} = n - r := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Set.card_range_of_injective I.injective,
          Fintype.card_fin]
      have hle : candsPsi.card ≤ Nat.card R ^ (n - r) := by
        calc candsPsi.card ≤ (Finset.univ : Finset ({i : Fin n // i ∉ Set.range I} →
              AddChar R ℂ)).card := Finset.card_filter_le _ _
          _ = (Fintype.card (AddChar R ℂ)) ^ (n - r) := by
              rw [Finset.card_univ, Fintype.card_fun, hI_card]
          _ = Nat.card R ^ (n - r) := by
              rw [AddChar.card_eq, Nat.card_eq_fintype_card]
      exact_mod_cast hle
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans
      ((measureReal_biUnion_finset_le _ _).trans ?_)
    calc ∑ q ∈ candsT0 ×ˢ candsPsi, (iidMatMeasure ξ n m).real (subEv q)
        ≤ ∑ _ ∈ candsT0 ×ˢ candsPsi, B := by
          refine Finset.sum_le_sum fun q hq ↦ ?_
          rcases Finset.mem_product.mp hq with ⟨hq1, hq2⟩
          dsimp only [subEv]; rw [dite_eq_left hq2]
          exact prob_leftDualLift_single_le ξ h1H₀ hH₀_eq1 hη₀0 hη₀1 hη₀ I J q.1
            (Finset.mem_powersetCard.mp hq1).2 q.2 _
            (Classical.choose_spec (Finset.mem_filter.mp hq2).2)
      _ = (candsT0.card : ℝ) * (candsPsi.card : ℝ) * B := by
          rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul, Nat.cast_mul, mul_assoc]
      _ ≤ (r.choose K₀ : ℝ) * (Nat.card R : ℝ) ^ (n - r) * B := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpsi_card
            (Nat.cast_nonneg _)) (by positivity) |>.trans_eq ?_
          simp [candsT0]
  calc ∑ p ∈ candsS ×ˢ candsT, (iidMatMeasure ξ n m).real (setST p.1 p.2)
      ≤ ∑ _ ∈ candsS ×ˢ candsT, (r.choose K₀ : ℝ) * (Nat.card R : ℝ) ^ (n - r) * B :=
        Finset.sum_le_sum hterm
    _ = ((candsS ×ˢ candsT).card : ℝ) * ((r.choose K₀ : ℝ) * (Nat.card R : ℝ) ^ (n - r) * B) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (n.choose r : ℝ) * (m.choose r : ℝ) * (r.choose K₀ : ℝ) * (Nat.card R : ℝ) ^ (n - r) *
          B := by
        simp [candsS, candsT, Finset.card_product]; ring

private lemma prob_rightDualLift_fail_le {R : Type*} [CommRing R] [IsLocalRing R]
    [Finite R] [MeasurableSpace R] [MeasurableSingletonClass R] (ξ : Measure R)
    [IsProbabilityMeasure ξ] {H₀ : AddSubgroup R} (h1H₀ : (1 : R) ∈ H₀) {c₀ : R}
    (hH₀_eq1 : ξ ((c₀ + ·) '' (H₀ : Set R)) = 1)
    {η₀ : ℝ} (hη₀0 : 0 ≤ η₀) (hη₀1 : η₀ ≤ 1)
    (hη₀ : ∀ (K : AddSubgroup R), K ≤ H₀ → K ≠ H₀ → ∀ c : R,
      ξ.real ((c + ·) '' (K : Set R)) ≤ 1 - η₀)
    {n m r K₀ : ℕ} (hKr : K₀ ≤ r) :
    (iidMatMeasure ξ n m).real
        { x | ∃ (S : Finset (Fin n)) (hS : S.card = r) (T : Finset (Fin m)) (hT : T.card = r),
          IsUnit ((matOfPair x).submatrix (embOfPowersetCard S hS) (embOfPowersetCard T hT)) ∧
          (∀ (T₀ : Finset (Fin r)), T₀.card = K₀ → ∀ (χ : AddChar R ℂ), χ ≠ 1 →
            (Nat.card (hitH0Subgroup H₀
              ((matOfPair x).submatrix (embOfPowersetCard S hS)
                (embOfPowersetCard T hT)) T₀ (charMulKer H₀ χ)) : ℝ) ≤
              (4 / 5 : ℝ) ^ r * (Nat.card H₀ : ℝ) ^ r) ∧
          ∃ (φ : {j : Fin m // j ∉ Set.range (embOfPowersetCard T hT)} → AddChar R ℂ),
            (∃ j₀, φ j₀ ≠ 1) ∧
            coordH0SupportCard H₀
              (schurRightLift (matOfPair x) (embOfPowersetCard S hS)
                (embOfPowersetCard T hT) φ) ≤ K₀ } ≤
      (n.choose r : ℝ) * (m.choose r : ℝ) * (r.choose K₀ : ℝ) * (Nat.card R : ℝ) ^ (m - r) *
        (1 - η₀) ^ ((r / 4) / Nat.clog 2 (Nat.card H₀)) := by
  let P : Matrix (Fin m) (Fin n) R → Prop := fun N ↦
    ∃ (T : Finset (Fin m)) (hT : T.card = r) (S : Finset (Fin n)) (hS : S.card = r),
      IsUnit (N.submatrix (embOfPowersetCard T hT) (embOfPowersetCard S hS)) ∧
      (∀ (T₀ : Finset (Fin r)), T₀.card = K₀ → ∀ (χ : AddChar R ℂ), χ ≠ 1 →
        (Nat.card (hitH0Subgroup H₀
          (N.submatrix (embOfPowersetCard T hT)
            (embOfPowersetCard S hS)).transpose T₀ (charMulKer H₀ χ)) : ℝ) ≤
          (4 / 5 : ℝ) ^ r * (Nat.card H₀ : ℝ) ^ r) ∧
      ∃ (φ : {j : Fin m // j ∉ Set.range (embOfPowersetCard T hT)} → AddChar R ℂ),
        (∃ j₀, φ j₀ ≠ 1) ∧
        coordH0SupportCard H₀
          (schurLeftLift N (embOfPowersetCard T hT) (embOfPowersetCard S hS) φ) ≤ K₀
  have heq : { x : Fin n × Fin m → R |
      ∃ (S : Finset (Fin n)) (hS : S.card = r) (T : Finset (Fin m)) (hT : T.card = r),
        IsUnit ((matOfPair x).submatrix (embOfPowersetCard S hS) (embOfPowersetCard T hT)) ∧
        (∀ (T₀ : Finset (Fin r)), T₀.card = K₀ → ∀ (χ : AddChar R ℂ), χ ≠ 1 →
          (Nat.card (hitH0Subgroup H₀
            ((matOfPair x).submatrix (embOfPowersetCard S hS)
              (embOfPowersetCard T hT)) T₀ (charMulKer H₀ χ)) : ℝ) ≤
            (4 / 5 : ℝ) ^ r * (Nat.card H₀ : ℝ) ^ r) ∧
        ∃ (φ : {j : Fin m // j ∉ Set.range (embOfPowersetCard T hT)} → AddChar R ℂ),
          (∃ j₀, φ j₀ ≠ 1) ∧
          coordH0SupportCard H₀
            (schurRightLift (matOfPair x) (embOfPowersetCard S hS)
              (embOfPowersetCard T hT) φ) ≤ K₀ } =
      { x | P (matOfPair x)ᵀ } := by
    ext x
    simp only [Set.mem_ofPred_eq, P]
    constructor
    · rintro ⟨S, hS, T, hT, hU, hHit, φ, hφ, hsupp⟩
      have hU' : IsUnit ((matOfPair x)ᵀ.submatrix (embOfPowersetCard T hT)
          (embOfPowersetCard S hS)) := by
        rw [show (matOfPair x)ᵀ.submatrix (embOfPowersetCard T hT) (embOfPowersetCard S hS) =
            ((matOfPair x).submatrix (embOfPowersetCard S hS) (embOfPowersetCard T hT))ᵀ from rfl]
        rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
        exact (Matrix.isUnit_iff_isUnit_det _).mp hU
      rw [schurRightLift_eq_schurLeftLift_transpose] at hsupp
      exact ⟨T, hT, S, hS, hU', hHit, φ, hφ, hsupp⟩
    · rintro ⟨T, hT, S, hS, hU, hHit, φ, hφ, hsupp⟩
      have hU' : IsUnit ((matOfPair x).submatrix (embOfPowersetCard S hS)
          (embOfPowersetCard T hT)) := by
        rw [Matrix.isUnit_iff_isUnit_det, ← Matrix.det_transpose]
        exact (Matrix.isUnit_iff_isUnit_det _).mp hU
      rw [← schurRightLift_eq_schurLeftLift_transpose] at hsupp
      exact ⟨S, hS, T, hT, hU', hHit, φ, hφ, hsupp⟩
  rw [heq, iidMatMeasure_real_transpose]
  refine (prob_leftDualLift_fail_le ξ h1H₀ hH₀_eq1 hη₀0 hη₀1 hη₀ hKr).trans_eq ?_
  ring

/-- Total-probability union bound for the failure of `IsGoodMatrixForH0 H₀ (matOfPair x) r K₀`. -/
theorem prob_not_isGoodMatrixForH0_le {R : Type*} [CommRing R] [IsLocalRing R]
    [Finite R] [MeasurableSpace R] [MeasurableSingletonClass R] (ξ : Measure R)
    [IsProbabilityMeasure ξ] {H₀ : AddSubgroup R} (h1H₀ : (1 : R) ∈ H₀)
    (hSub : ∀ S : Subring R, S ≠ ⊤ → ¬ (H₀ ≤ S.toAddSubgroup)) {c₀ : R}
    (hH₀_eq1 : ξ ((c₀ + ·) '' (H₀ : Set R)) = 1)
    {η₀ δ₀ : ℝ} (hη₀0 : 0 ≤ η₀) (hη₀1 : η₀ ≤ 1)
    (hη₀ : ∀ (K : AddSubgroup R), K ≤ H₀ → K ≠ H₀ → ∀ c : R,
      ξ.real ((c + ·) '' (K : Set R)) ≤ 1 - η₀)
    (hδ₀0 : 0 < δ₀) (hδ₀1 : δ₀ < 1)
    (hδ₀ : ∀ (χ : AddChar R ℂ), (∃ h ∈ H₀, χ h ≠ 1) → ‖∫ x, χ x ∂ξ‖ ≤ 1 - δ₀)
    {n m r K₀ E : ℕ} (hKr : K₀ ≤ r) (hE_pos : 1 ≤ E)
    (hE_base : (40 * (Nat.card R : ℝ)) ^ 2 ≤ (6 / 5 : ℝ) ^ E)
    (hr_eps : Nat.card R * E ≤ r)
    (hr_delta : (Nat.card R : ℝ) * (1 - δ₀) ^ (r / (Nat.card R * E)) ≤ 1 / 20)
    (hr_det : (2 : ℝ) ^ (Nat.card R + 1) * (246 / 320 : ℝ) ^ r ≤ 1)
    (hK₀_le : K₀ ≤ r / E) :
    (iidMatMeasure ξ n m).real { x | ¬ IsGoodMatrixForH0 H₀ (matOfPair x) r K₀ } ≤
      (2 : ℝ) ^ n * (1 - η₀) ^ ((m + 1 - r) * (n + 1 - r)) +
        2 * ((n.choose r : ℝ) * (m.choose r : ℝ) * (r.choose K₀ : ℝ) * (Nat.card R : ℝ) *
          ((2 : ℝ) ^ (Nat.card R + 1) * (5166 / 6400 : ℝ) ^ r)) +
        (n.choose r : ℝ) * (m.choose r : ℝ) * (r.choose K₀ : ℝ) *
          ((Nat.card R : ℝ) ^ (n - r) + (Nat.card R : ℝ) ^ (m - r)) *
          (1 - η₀) ^ ((r / 4) / Nat.clog 2 (Nat.card H₀)) := by
  have hmax_le : ∀ c : R, ξ.real ((c + ·) '' ((IsLocalRing.maximalIdeal R : Ideal R) : Set R)) ≤
      1 - η₀ := fun c ↦ by
    let K : AddSubgroup R := H₀ ⊓ (IsLocalRing.maximalIdeal R).toAddSubgroup
    have hK_le : K ≤ H₀ := inf_le_left
    have hK_ne : K ≠ H₀ := fun heq ↦ by
      have h1m : (1 : R) ∈ (IsLocalRing.maximalIdeal R).toAddSubgroup :=
        (heq ▸ h1H₀ : (1 : R) ∈ K).2
      exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top
        (Ideal.eq_top_of_isUnit_mem _ h1m isUnit_one)
    let Sm : Set R := (c + ·) '' ((IsLocalRing.maximalIdeal R : Ideal R) : Set R)
    let TH : Set R := (c₀ + ·) '' (H₀ : Set R)
    have hcompl : ξ THᶜ = 0 := by
      rw [measure_compl (Set.toFinite _).measurableSet (measure_ne_top _ _), hH₀_eq1,
        measure_univ, tsub_self]
    have hSm_eq : ξ.real Sm = ξ.real (Sm ∩ TH) := by
      have hs1 : ξ Sm ≤ ξ (Sm ∩ TH) := by
        have hsub' : Sm ⊆ (Sm ∩ TH) ∪ THᶜ := fun x hx ↦ by
          by_cases hxT : x ∈ TH
          · exact Or.inl ⟨hx, hxT⟩
          · exact Or.inr hxT
        exact (measure_mono hsub').trans ((measure_union_le _ _).trans (by rw [hcompl, add_zero]))
      have hs2 : ξ (Sm ∩ TH) ≤ ξ Sm := measure_mono Set.inter_subset_left
      rw [measureReal_def, measureReal_def, le_antisymm hs1 hs2]
    rw [hSm_eq]
    by_cases hne : (Sm ∩ TH).Nonempty
    · obtain ⟨x, ⟨m₁, hm₁, hxm⟩, ⟨h₁, hh₁, hxh⟩⟩ := hne
      have hsubK : Sm ∩ TH ⊆ (x + ·) '' (K : Set R) := by
        rintro y ⟨⟨m₂, hm₂, hym⟩, ⟨h₂, hh₂, hyh⟩⟩
        refine ⟨y - x, ⟨?_, ?_⟩, add_sub_cancel x y⟩
        · have hyx : y - x = h₂ - h₁ := by
            dsimp only at hyh hxh; rw [← hyh, ← hxh]; abel
          rw [hyx]; exact H₀.sub_mem hh₂ hh₁
        · have hyx : y - x = m₂ - m₁ := by
            dsimp only at hym hxm; rw [← hym, ← hxm]; abel
          rw [hyx]; exact (IsLocalRing.maximalIdeal R).sub_mem hm₂ hm₁
      exact (measureReal_mono hsubK (measure_ne_top _ _)).trans (hη₀ K hK_le hK_ne x)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, measureReal_empty]
      exact sub_nonneg.mpr hη₀1
  let RankBad : Set (Fin n × Fin m → R) :=
    { x | Module.finrank (IsLocalRing.ResidueField R) (rowSpan (matOfPair x) n) < r }
  let HitTBad : Set (Fin n × Fin m → R) :=
    { x | ∃ (S : Finset (Fin n)) (hS : S.card = r) (T : Finset (Fin m)) (hT : T.card = r),
      IsUnit ((matOfPair x).submatrix (embOfPowersetCard S hS) (embOfPowersetCard T hT)) ∧
      ∃ T₀ : Finset (Fin r), T₀.card = K₀ ∧ ∃ χ : AddChar R ℂ, χ ≠ 1 ∧
        (4 / 5 : ℝ) ^ r * (Nat.card H₀ : ℝ) ^ r < (Nat.card (hitH0Subgroup H₀
          ((matOfPair x).submatrix (embOfPowersetCard S hS) (embOfPowersetCard T hT)).transpose
          T₀ (charMulKer H₀ χ)) : ℝ) }
  let HitBad : Set (Fin n × Fin m → R) :=
    { x | ∃ (S : Finset (Fin n)) (hS : S.card = r) (T : Finset (Fin m)) (hT : T.card = r),
      IsUnit ((matOfPair x).submatrix (embOfPowersetCard S hS) (embOfPowersetCard T hT)) ∧
      ∃ T₀ : Finset (Fin r), T₀.card = K₀ ∧ ∃ χ : AddChar R ℂ, χ ≠ 1 ∧
        (4 / 5 : ℝ) ^ r * (Nat.card H₀ : ℝ) ^ r < (Nat.card (hitH0Subgroup H₀
          ((matOfPair x).submatrix (embOfPowersetCard S hS) (embOfPowersetCard T hT))
          T₀ (charMulKer H₀ χ)) : ℝ) }
  let LeftBad : Set (Fin n × Fin m → R) :=
    { x | ∃ (S : Finset (Fin n)) (hS : S.card = r) (T : Finset (Fin m)) (hT : T.card = r),
      IsUnit ((matOfPair x).submatrix (embOfPowersetCard S hS) (embOfPowersetCard T hT)) ∧
      (∀ T₀ : Finset (Fin r), T₀.card = K₀ → ∀ χ : AddChar R ℂ, χ ≠ 1 →
        (Nat.card (hitH0Subgroup H₀ ((matOfPair x).submatrix (embOfPowersetCard S hS)
          (embOfPowersetCard T hT)).transpose T₀ (charMulKer H₀ χ)) : ℝ) ≤
          (4 / 5 : ℝ) ^ r * (Nat.card H₀ : ℝ) ^ r) ∧
      ∃ ψ : {i : Fin n // i ∉ Set.range (embOfPowersetCard S hS)} → AddChar R ℂ, (∃ i₀, ψ i₀ ≠ 1) ∧
        coordH0SupportCard H₀
          (schurLeftLift (matOfPair x) (embOfPowersetCard S hS) (embOfPowersetCard T hT) ψ) ≤ K₀ }
  let RightBad : Set (Fin n × Fin m → R) :=
    { x | ∃ (S : Finset (Fin n)) (hS : S.card = r) (T : Finset (Fin m)) (hT : T.card = r),
      IsUnit ((matOfPair x).submatrix (embOfPowersetCard S hS) (embOfPowersetCard T hT)) ∧
      (∀ T₀ : Finset (Fin r), T₀.card = K₀ → ∀ χ : AddChar R ℂ, χ ≠ 1 →
        (Nat.card (hitH0Subgroup H₀ ((matOfPair x).submatrix (embOfPowersetCard S hS)
          (embOfPowersetCard T hT)) T₀ (charMulKer H₀ χ)) : ℝ) ≤
          (4 / 5 : ℝ) ^ r * (Nat.card H₀ : ℝ) ^ r) ∧
      ∃ φ : {j : Fin m // j ∉ Set.range (embOfPowersetCard T hT)} → AddChar R ℂ, (∃ j₀, φ j₀ ≠ 1) ∧
        coordH0SupportCard H₀
          (schurRightLift (matOfPair x) (embOfPowersetCard S hS) (embOfPowersetCard T hT) φ) ≤ K₀ }
  have hcover : { x : Fin n × Fin m → R | ¬ IsGoodMatrixForH0 H₀ (matOfPair x) r K₀ } ⊆
      RankBad ∪ HitTBad ∪ HitBad ∪ LeftBad ∪ RightBad := by
    intro x hx
    by_cases hR : Module.finrank (IsLocalRing.ResidueField R) (rowSpan (matOfPair x) n) < r
    · exact Or.inl (Or.inl (Or.inl (Or.inl hR)))
    · have hr_le := Nat.le_of_not_lt hR
      by_cases hHT : x ∈ HitTBad
      · exact Or.inl (Or.inl (Or.inl (Or.inr hHT)))
      · by_cases hH : x ∈ HitBad
        · exact Or.inl (Or.inl (Or.inr hH))
        · simp only [Set.mem_ofPred_eq, IsGoodMatrixForH0] at hx
          rw [not_and_or] at hx
          rcases hx with hxR | hx
          · exact absurd hr_le hxR
          · simp only [not_forall] at hx
            rcases hx with ⟨S, hS, T, hT, hU, hbad⟩
            have hHitT_ST : ∀ T₀ : Finset (Fin r), T₀.card = K₀ → ∀ χ : AddChar R ℂ, χ ≠ 1 →
                (Nat.card (hitH0Subgroup H₀ ((matOfPair x).submatrix (embOfPowersetCard S hS)
                  (embOfPowersetCard T hT)).transpose T₀ (charMulKer H₀ χ)) : ℝ) ≤
                  (4 / 5 : ℝ) ^ r * (Nat.card H₀ : ℝ) ^ r := fun T₀ hT₀ χ hχ ↦ by
              by_contra hgt; exact hHT ⟨S, hS, T, hT, hU, T₀, hT₀, χ, hχ, lt_of_not_ge hgt⟩
            have hHit_ST : ∀ T₀ : Finset (Fin r), T₀.card = K₀ → ∀ χ : AddChar R ℂ, χ ≠ 1 →
                (Nat.card (hitH0Subgroup H₀ ((matOfPair x).submatrix (embOfPowersetCard S hS)
                  (embOfPowersetCard T hT)) T₀ (charMulKer H₀ χ)) : ℝ) ≤
                  (4 / 5 : ℝ) ^ r * (Nat.card H₀ : ℝ) ^ r := fun T₀ hT₀ χ hχ ↦ by
              by_contra hgt; exact hH ⟨S, hS, T, hT, hU, T₀, hT₀, χ, hχ, lt_of_not_ge hgt⟩
            by_cases hL : ∃ ψ : {i : Fin n // i ∉ Set.range (embOfPowersetCard S hS)} →
                AddChar R ℂ, (∃ i₀, ψ i₀ ≠ 1) ∧ coordH0SupportCard H₀
                  (schurLeftLift (matOfPair x) (embOfPowersetCard S hS)
                    (embOfPowersetCard T hT) ψ) ≤ K₀
            · exact Or.inl (Or.inr ⟨S, hS, T, hT, hU, hHitT_ST, hL⟩)
            · push Not at hL
              refine Or.inr ⟨S, hS, T, hT, hU, hHit_ST, ?_⟩
              by_contra hR_not; push Not at hR_not
              exact hbad ⟨hHitT_ST, hHit_ST, fun ψ hψ ↦ hL ψ hψ, fun φ hφ ↦ hR_not φ hφ⟩
  have hRank := prob_finrank_rowSpan_lt_le_of_maximalIdeal ξ hη₀0 hη₀1 hmax_le n m r
  have hHitT := prob_hitT_fail_le ξ h1H₀ hSub hδ₀0 hδ₀1 hδ₀ hE_pos hE_base hr_eps hr_delta hr_det
    hK₀_le (n := n) (m := m)
  have hHit := prob_hit_fail_le ξ h1H₀ hSub hδ₀0 hδ₀1 hδ₀ hE_pos hE_base hr_eps hr_delta hr_det
    hK₀_le (n := n) (m := m)
  have hLeft := prob_leftDualLift_fail_le ξ h1H₀ hH₀_eq1 hη₀0 hη₀1 hη₀ hKr (n := n) (m := m)
  have hRight := prob_rightDualLift_fail_le ξ h1H₀ hH₀_eq1 hη₀0 hη₀1 hη₀ hKr (n := n) (m := m)
  have hu1 := measureReal_union_le (μ := iidMatMeasure ξ n m)
    (RankBad ∪ HitTBad ∪ HitBad ∪ LeftBad) RightBad
  have hu2 := measureReal_union_le (μ := iidMatMeasure ξ n m) (RankBad ∪ HitTBad ∪ HitBad) LeftBad
  have hu3 := measureReal_union_le (μ := iidMatMeasure ξ n m) (RankBad ∪ HitTBad) HitBad
  have hu4 := measureReal_union_le (μ := iidMatMeasure ξ n m) RankBad HitTBad
  have hm := measureReal_mono hcover (measure_ne_top (iidMatMeasure ξ n m) _)
  have hsum : (iidMatMeasure ξ n m).real { x | ¬ IsGoodMatrixForH0 H₀ (matOfPair x) r K₀ } ≤
      (2 : ℝ) ^ n * (1 - η₀) ^ ((m + 1 - r) * (n + 1 - r)) +
        ((n.choose r : ℝ) * (m.choose r : ℝ) * (r.choose K₀ : ℝ) * (Nat.card R : ℝ) *
          ((2 : ℝ) ^ (Nat.card R + 1) * (5166 / 6400 : ℝ) ^ r)) +
        ((n.choose r : ℝ) * (m.choose r : ℝ) * (r.choose K₀ : ℝ) * (Nat.card R : ℝ) *
          ((2 : ℝ) ^ (Nat.card R + 1) * (5166 / 6400 : ℝ) ^ r)) +
        ((n.choose r : ℝ) * (m.choose r : ℝ) * (r.choose K₀ : ℝ) * (Nat.card R : ℝ) ^ (n - r) *
          (1 - η₀) ^ ((r / 4) / Nat.clog 2 (Nat.card H₀))) +
        ((n.choose r : ℝ) * (m.choose r : ℝ) * (r.choose K₀ : ℝ) * (Nat.card R : ℝ) ^ (m - r) *
          (1 - η₀) ^ ((r / 4) / Nat.clog 2 (Nat.card H₀))) := by linarith
  refine hsum.trans_eq (by ring)

end BadMatrixUnionBounds

end Papers.arxiv_2609_10894
