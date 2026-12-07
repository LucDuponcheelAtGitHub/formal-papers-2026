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

public import Papers.arxiv_2609_10894.BorderSchurCompression
public import Papers.arxiv_2609_10894.DualExpansion

import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.MeasureTheory.Measure.Real

/-!
# Compressed Abelian Fourier Bounds and Conditional Good-Matrix Mixing

Fourier decomposition on the Schur-compressed border group $(I^c, J^c, R)$, dual character lifts
across an invertible $r \times r$ minor, corner-character decoupling, and the Plancherel
total-variation mixing bound conditioned on a good top-left matrix $M$.

## Main declarations

* `Papers.arxiv_2609_10894.IsGoodMatrix`, `Papers.arxiv_2609_10894.isGoodMatrix_iff`:
  high mod-$\mathfrak{m}$ rank and sparse left/right dual-expansion predicate on an
  $n \times m$ matrix over a finite commutative local ring.
* `Papers.arxiv_2609_10894.probTvDist_cond_goodMatrix_le`: conditional total-variation mixing
  bound between the i.i.d. border orbit law and the uniform border orbit law for any good
  top-left matrix $M$.

## Source correspondence

* Supports the conditional Fourier-analytic mixing step in the proof of Equation (2.2)
  (lines 233–253) in Section 2 of Nikita Lvov, *A dynamic point of view on universality for
  random matrices over finite local rings* (`arXiv:2609.10894v1`), proved under standard Lean
  axioms.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Matrix ENNReal

namespace Papers.arxiv_2609_10894

/-! ### 1. Product-measure character integral bounds -/

section FourierBounds

private lemma addChar_sum_apply {G : Type*} [AddCommGroup G] {ι : Type*} (s : Finset ι)
    (χ : AddChar G ℂ) (f : ι → G) :
    χ (∑ i ∈ s, f i) = ∏ i ∈ s, χ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, Finset.prod_insert hi, χ.map_add_eq_mul, ih]

private lemma integral_pi_prod_addChar {R ι : Type*} [Fintype ι] [AddCommGroup R] [Finite R]
    [MeasurableSpace R] [MeasurableSingletonClass R] (ξ : Measure R) [IsProbabilityMeasure ξ]
    (φ : ι → AddChar R ℂ) :
    ∫ x : ι → R, (∏ i : ι, (φ i (x i) : ℂ)) ∂(Measure.pi fun _ : ι ↦ ξ) =
      ∏ i : ι, ∫ r : R, (φ i r : ℂ) ∂ξ := by
  classical
  let : Fintype R := Fintype.ofFinite R
  rw [integral_fintype Integrable.of_finite]
  calc ∑ x : ι → R, (Measure.pi fun _ : ι ↦ ξ).real {x} • ∏ i : ι, (φ i (x i) : ℂ)
      = ∑ x : ι → R, ∏ i : ι, ((ξ.real {x i} : ℂ) * (φ i (x i) : ℂ)) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [measureReal_pi_singleton, Complex.real_smul, Complex.ofReal_prod,
          ← Finset.prod_mul_distrib]
    _ = ∏ i : ι, ∑ r : R, (ξ.real {r} : ℂ) * (φ i r : ℂ) :=
        (Fintype.prod_sum fun i r ↦ (ξ.real {r} : ℂ) * (φ i r : ℂ)).symm
    _ = ∏ i : ι, ∫ r : R, (φ i r : ℂ) ∂ξ :=
        Finset.prod_congr rfl fun i _ ↦ by
          rw [integral_fintype Integrable.of_finite]
          exact Finset.sum_congr rfl fun r _ ↦ Complex.real_smul.symm

/-- Product-measure character integral bound in terms of nontrivial character support size. -/
theorem norm_integral_pi_prod_addChar_le {R : Type*} [AddCommGroup R] [Finite R]
    [MeasurableSpace R] [MeasurableSingletonClass R] (ξ : Measure R) [IsProbabilityMeasure ξ]
    {δ : ℝ} (hδ : ∀ χ : AddChar R ℂ, χ ≠ 1 → ‖∫ r : R, (χ r : ℂ) ∂ξ‖ ≤ 1 - δ)
    {n : ℕ} (φ : Fin n → AddChar R ℂ) :
    ‖∫ x : Fin n → R, (∏ i : Fin n, (φ i (x i) : ℂ)) ∂(Measure.pi fun _ : Fin n ↦ ξ)‖ ≤
      (1 - δ) ^ charSupportCard φ := by
  classical
  rw [charSupportCard_eq_card_filter, integral_pi_prod_addChar, norm_prod]
  calc ∏ i : Fin n, ‖∫ r : R, (φ i r : ℂ) ∂ξ‖
      ≤ ∏ i : Fin n, (if φ i ≠ 1 then 1 - δ else 1) := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
        split_ifs with hne
        · exact hδ (φ i) hne
        · push Not at hne
          have h1 : (fun r : R ↦ (φ i r : ℂ)) = fun _ ↦ (1 : ℂ) := funext fun r ↦ by simp [hne]
          rw [h1, integral_const, probReal_univ, one_smul, norm_one]
    _ = (1 - δ) ^ (Finset.univ.filter fun i ↦ φ i ≠ 1).card := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i ↦ φ i ≠ 1)]
        have h1 : (∏ i ∈ Finset.univ.filter (fun i ↦ φ i ≠ 1), if φ i ≠ 1 then 1 - δ else 1) =
            (1 - δ) ^ (Finset.univ.filter fun i ↦ φ i ≠ 1).card := by
          rw [← Finset.prod_const]
          exact Finset.prod_congr rfl fun i hi ↦ ite_eq_left_iff.mpr fun h ↦
            absurd (Finset.mem_filter.mp hi).2 h
        have h2 :
            (∏ i ∈ Finset.univ.filter (fun i ↦ ¬ (φ i ≠ 1)), if φ i ≠ 1 then 1 - δ else 1) = 1 :=
          Finset.prod_eq_one fun i hi ↦ ite_eq_right_iff.mpr fun h ↦
            absurd h (Finset.mem_filter.mp hi).2
        rw [h1, h2, mul_one]

/-! ### 2. Compressed characters and dual lifts across an invertible minor -/

section CompressedCharacters

variable {R : Type*} [CommRing R] {n m r : ℕ} (I : Fin r ↪ Fin n) (J : Fin r ↪ Fin m)

/-- Left coordinate restriction of a compressed-border character `χ`. -/
def charLeft
    (χ : AddChar (({i : Fin n // i ∉ Set.range I} → R) ×
      ({j : Fin m // j ∉ Set.range J} → R) × R) ℂ)
    (i : {i : Fin n // i ∉ Set.range I}) : AddChar R ℂ :=
  χ.compAddMonoidHom
    { toFun := fun a ↦ (fun k ↦ if k.1 = i.1 then a else 0, 0, 0)
      map_zero' := by ext <;> simp
      map_add' := fun a b ↦ by
        refine Prod.ext (funext fun k ↦ ?_) (Prod.ext (zero_add 0).symm (zero_add 0).symm)
        change (if k.1 = i.1 then a + b else 0) =
          (if k.1 = i.1 then a else 0) + (if k.1 = i.1 then b else 0)
        split_ifs <;> simp }

/-- Right coordinate restriction of a compressed-border character `χ`. -/
def charRight
    (χ : AddChar (({i : Fin n // i ∉ Set.range I} → R) ×
      ({j : Fin m // j ∉ Set.range J} → R) × R) ℂ)
    (j : {j : Fin m // j ∉ Set.range J}) : AddChar R ℂ :=
  χ.compAddMonoidHom
    { toFun := fun b ↦ (0, fun k ↦ if k.1 = j.1 then b else 0, 0)
      map_zero' := by ext <;> simp
      map_add' := fun a b ↦ by
        refine Prod.ext (zero_add 0).symm (Prod.ext (funext fun k ↦ ?_) (zero_add 0).symm)
        change (if k.1 = j.1 then a + b else 0) =
          (if k.1 = j.1 then a else 0) + (if k.1 = j.1 then b else 0)
        split_ifs <;> simp }

/-- Corner coordinate restriction of a compressed-border character `χ`. -/
def charCorner
    (χ : AddChar (({i : Fin n // i ∉ Set.range I} → R) ×
      ({j : Fin m // j ∉ Set.range J} → R) × R) ℂ) : AddChar R ℂ :=
  χ.compAddMonoidHom
    { toFun := fun c ↦ (0, 0, c)
      map_zero' := rfl
      map_add' := fun _ _ ↦ by ext <;> simp }

/-- Factorization of a compressed-border character `χ (v₁, w₁, c₁)`. -/
theorem addChar_compressed_apply
    (χ : AddChar (({i : Fin n // i ∉ Set.range I} → R) ×
      ({j : Fin m // j ∉ Set.range J} → R) × R) ℂ)
    (v₁ : {i : Fin n // i ∉ Set.range I} → R) (w₁ : {j : Fin m // j ∉ Set.range J} → R)
    (c₁ : R) :
    χ (v₁, w₁, c₁) =
      (∏ i : {i // i ∉ Set.range I}, charLeft I J χ i (v₁ i)) *
        (∏ j : {j // j ∉ Set.range J}, charRight I J χ j (w₁ j)) *
        charCorner I J χ c₁ := by
  classical
  have hL : ∀ (i : {i // i ∉ Set.range I}) (a : R),
      Pi.single i a = (fun k : {i // i ∉ Set.range I} ↦ if k.1 = i.1 then a else 0) :=
    fun i a ↦ funext fun k ↦ by simp [Pi.single_apply, Subtype.ext_iff]
  have hR : ∀ (j : {j // j ∉ Set.range J}) (b : R),
      Pi.single j b = (fun k : {j // j ∉ Set.range J} ↦ if k.1 = j.1 then b else 0) :=
    fun j b ↦ funext fun k ↦ by simp [Pi.single_apply, Subtype.ext_iff]
  have hdecomp : (v₁, w₁, c₁) =
      (∑ i : {i // i ∉ Set.range I},
        (Pi.single i (v₁ i), (0 : {j // j ∉ Set.range J} → R), (0 : R))) +
        ((∑ j : {j // j ∉ Set.range J},
          ((0 : {i // i ∉ Set.range I} → R), Pi.single j (w₁ j), (0 : R))) +
          (0, 0, c₁)) := by
    refine Prod.ext (funext fun x ↦ ?_) (Prod.ext (funext fun y ↦ ?_) ?_)
    · simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
    · simp [Prod.snd_sum, Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
    · simp [Prod.snd_sum]
  rw [hdecomp, χ.map_add_eq_mul, χ.map_add_eq_mul, ← mul_assoc]
  congr 1; congr 1
  · exact (addChar_sum_apply Finset.univ χ
      (fun i ↦ (Pi.single i (v₁ i), (0 : {j // j ∉ Set.range J} → R), (0 : R)))).trans
      (Finset.prod_congr rfl fun i _ ↦ by
        dsimp only [charLeft]; rw [AddChar.compAddMonoidHom_apply, hL]; rfl)
  · exact (addChar_sum_apply Finset.univ χ
      (fun j ↦ ((0 : {i // i ∉ Set.range I} → R), Pi.single j (w₁ j), (0 : R)))).trans
      (Finset.prod_congr rfl fun j _ ↦ by
        dsimp only [charRight]; rw [AddChar.compAddMonoidHom_apply, hR]; rfl)

/-- Case split on a nontrivial compressed-border character `χ ≠ 1`. -/
theorem addChar_compressed_ne_one_cases
    (χ : AddChar (({i : Fin n // i ∉ Set.range I} → R) ×
      ({j : Fin m // j ∉ Set.range J} → R) × R) ℂ) (hχ : χ ≠ 1) :
    charCorner I J χ ≠ 1 ∨
      (charCorner I J χ = 1 ∧ ∃ i, charLeft I J χ i ≠ 1) ∨
      (charCorner I J χ = 1 ∧ (∀ i, charLeft I J χ i = 1) ∧ ∃ j, charRight I J χ j ≠ 1) := by
  by_cases hc : charCorner I J χ = 1
  · right
    by_cases hl : ∀ i, charLeft I J χ i = 1
    · right; refine ⟨hc, hl, ?_⟩; by_contra hr; push Not at hr; apply hχ; ext ⟨v₁, w₁, c₁⟩
      rw [addChar_compressed_apply I J χ v₁ w₁ c₁, hc, AddChar.one_eq_zero]; simp [hl, hr]
    · left; push Not at hl; exact ⟨hc, hl⟩
  · exact Or.inl hc

end CompressedCharacters

section DualLift

variable {R : Type*} [CommRing R] {n m r : ℕ}

/-- Base left dual lift of `charLeft I J χ` onto pivot rows `Fin r`. -/
@[expose]
noncomputable def schurDualLeftBase (M : Matrix (Fin n) (Fin m) R) (I : Fin r ↪ Fin n)
    (J : Fin r ↪ Fin m)
    (χ : AddChar (({i : Fin n // i ∉ Set.range I} → R) ×
      ({j : Fin m // j ∉ Set.range J} → R) × R) ℂ) : Fin r → AddChar R ℂ :=
  fun k ↦ ∏ i : {i : Fin n // i ∉ Set.range I},
    smulAddChar (- ∑ l : Fin r, M i.1 (J l) * (M.submatrix I J)⁻¹ l k) (charLeft I J χ i)

/-- Full left dual character tuple on `Fin n` induced by `χ` and `wJ : Fin r → R`. -/
@[expose]
noncomputable def schurDualLeft (M : Matrix (Fin n) (Fin m) R) (I : Fin r ↪ Fin n)
    (J : Fin r ↪ Fin m)
    (χ : AddChar (({i : Fin n // i ∉ Set.range I} → R) ×
      ({j : Fin m // j ∉ Set.range J} → R) × R) ℂ)
    (wJ : Fin r → R) : Fin n → AddChar R ℂ :=
  fun i ↦ @dite (AddChar R ℂ) (i ∈ Set.range I) (Classical.propDecidable _)
    (fun hi ↦
      let k := Classical.choose hi
      schurDualLeftBase M I J χ k *
        smulAddChar (- (((M.submatrix I J)⁻¹).transpose *ᵥ wJ) k) (charCorner I J χ))
    (fun hi ↦ charLeft I J χ ⟨i, hi⟩)

/-- Base right dual lift of `charRight I J χ` onto pivot columns `Fin r`. -/
@[expose]
noncomputable def schurDualRightBase (M : Matrix (Fin n) (Fin m) R) (I : Fin r ↪ Fin n)
    (J : Fin r ↪ Fin m)
    (χ : AddChar (({i : Fin n // i ∉ Set.range I} → R) ×
      ({j : Fin m // j ∉ Set.range J} → R) × R) ℂ) : Fin r → AddChar R ℂ :=
  fun l ↦ ∏ j : {j : Fin m // j ∉ Set.range J},
    smulAddChar (- ∑ k : Fin r, M (I k) j.1 * (M.submatrix I J)⁻¹ l k) (charRight I J χ j)

/-- Full right dual character tuple on `Fin m` induced by `χ`. -/
@[expose]
noncomputable def schurDualRight (M : Matrix (Fin n) (Fin m) R) (I : Fin r ↪ Fin n)
    (J : Fin r ↪ Fin m)
    (χ : AddChar (({i : Fin n // i ∉ Set.range I} → R) ×
      ({j : Fin m // j ∉ Set.range J} → R) × R) ℂ) : Fin m → AddChar R ℂ :=
  fun j ↦ @dite (AddChar R ℂ) (j ∈ Set.range J) (Classical.propDecidable _)
    (fun hj ↦ schurDualRightBase M I J χ (Classical.choose hj))
    (fun hj ↦ charRight I J χ ⟨j, hj⟩)

/-- Evaluation of `χ (schurCompress M I J (v, w, c))` via `schurDualLeft`. -/
theorem addChar_schurCompress_apply (M : Matrix (Fin n) (Fin m) R) (I : Fin r ↪ Fin n)
    (J : Fin r ↪ Fin m)
    (χ : AddChar (({i : Fin n // i ∉ Set.range I} → R) ×
      ({j : Fin m // j ∉ Set.range J} → R) × R) ℂ)
    (v : Fin n → R) (w : Fin m → R) (c : R) :
    χ (schurCompress M I J (v, w, c)) =
      (∏ i : Fin n, schurDualLeft M I J χ (w ∘ J) i (v i)) *
        (∏ j : {j : Fin m // j ∉ Set.range J},
          charRight I J χ j ((schurCompress M I J (v, w, c)).2.1 j)) *
        charCorner I J χ c := by
  classical
  let Ainv := (M.submatrix I J)⁻¹
  have hI : ∀ k : Fin r, Classical.choose (Set.mem_range_self (f := I) k) = k :=
    fun k ↦ I.injective (Classical.choose_spec (Set.mem_range_self (f := I) k))
  let p : Fin n → Prop := fun i ↦ i ∈ Set.range I
  let eI : Fin r ≃ {i : Fin n // p i} :=
    { toFun := fun k ↦ ⟨I k, ⟨k, rfl⟩⟩
      invFun := fun i ↦ Classical.choose i.2
      left_inv := fun k ↦ hI k
      right_inv := fun ⟨_, hi⟩ ↦ Subtype.ext (Classical.choose_spec hi) }
  have hleft_exp : (∏ i : {i : Fin n // i ∉ Set.range I},
        charLeft I J χ i ((schurCompress M I J (v, w, c)).1 i)) =
      (∏ i : {i // ¬ p i}, charLeft I J χ i (v i.1)) *
        (∏ k : Fin r, schurDualLeftBase M I J χ k (v (I k))) := by
    have hleft_prod : ∀ i : {i // ¬ p i},
        charLeft I J χ i ((schurCompress M I J (v, w, c)).1 i) = charLeft I J χ i (v i.1) *
          ∏ k : Fin r, smulAddChar (- ∑ l : Fin r, M i.1 (J l) * Ainv l k)
            (charLeft I J χ i) (v (I k)) := fun i ↦ by
      have hsum : (schurCompress M I J (v, w, c)).1 i =
          v i.1 + ∑ k : Fin r, (- ∑ l : Fin r, M i.1 (J l) * Ainv l k) * v (I k) := by
        rw [schurCompress_fst]
        simp only [Matrix.mulVec, dotProduct, Function.comp_apply, Ainv]
        rw [sub_eq_add_neg]; congr 1
        calc -(∑ l : Fin r, M i.1 (J l) * ∑ k : Fin r, (M.submatrix I J)⁻¹ l k * v (I k))
            = ∑ l : Fin r, ∑ k : Fin r, -(M i.1 (J l) * ((M.submatrix I J)⁻¹ l k * v (I k))) := by
              rw [← Finset.sum_neg_distrib]
              exact Finset.sum_congr rfl fun _ _ ↦ by
                rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          _ = ∑ k : Fin r, (-∑ l : Fin r, M i.1 (J l) * (M.submatrix I J)⁻¹ l k) * v (I k) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hsum, (charLeft I J χ i).map_add_eq_mul]; congr 1
      simp_rw [smulAddChar_apply]
      exact addChar_sum_apply Finset.univ (charLeft I J χ i)
        (fun k ↦ (- ∑ l : Fin r, M i.1 (J l) * Ainv l k) * v (I k))
    simp_rw [hleft_prod, Finset.prod_mul_distrib]; rw [Finset.prod_comm]
    congr 1
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [schurDualLeftBase, prod_addChar_apply]
  have hleft_full : (∏ i : Fin n, schurDualLeft M I J χ (w ∘ J) i (v i)) =
      (∏ k : Fin r, schurDualLeftBase M I J χ k (v (I k)) *
        smulAddChar (- (Ainv.transpose *ᵥ (w ∘ J)) k) (charCorner I J χ) (v (I k))) *
      (∏ i : {i // ¬ p i}, charLeft I J χ i (v i.1)) := by
    rw [← Fintype.prod_subtype_mul_prod_subtype p (fun i ↦ schurDualLeft M I J χ (w ∘ J) i (v i))]
    congr 1
    · convert (Fintype.prod_equiv eI
        (fun k ↦ schurDualLeftBase M I J χ k (v (I k)) *
          smulAddChar (- (Ainv.transpose *ᵥ (w ∘ J)) k) (charCorner I J χ) (v (I k)))
        (fun i : {i // p i} ↦ schurDualLeft M I J χ (w ∘ J) i.1 (v i.1)) fun k ↦ ?_).symm
      change schurDualLeftBase M I J χ k (v (I k)) *
          smulAddChar (- (Ainv.transpose *ᵥ (w ∘ J)) k) (charCorner I J χ) (v (I k)) =
        schurDualLeft M I J χ (w ∘ J) (I k) (v (I k))
      dsimp only [schurDualLeft]
      rw [dite_eq_left (Set.mem_range_self (f := I) k), hI k]; rfl
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      dsimp only [schurDualLeft]; rw [dite_eq_right i.2]
  have hcorner : charCorner I J χ ((schurCompress M I J (v, w, c)).2.2) =
      (∏ k : Fin r, smulAddChar (- (Ainv.transpose *ᵥ (w ∘ J)) k) (charCorner I J χ) (v (I k))) *
        charCorner I J χ c := by
    have hsum : (schurCompress M I J (v, w, c)).2.2 =
        (∑ k : Fin r, (- (Ainv.transpose *ᵥ (w ∘ J)) k) * v (I k)) + c := by
      rw [schurCompress_snd_snd]
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Function.comp_apply, Ainv]
      rw [sub_eq_add_neg, add_comm c]; congr 1
      calc -(∑ l : Fin r, w (J l) * ∑ k : Fin r, (M.submatrix I J)⁻¹ l k * v (I k))
          = ∑ l : Fin r, ∑ k : Fin r, -(w (J l) * ((M.submatrix I J)⁻¹ l k * v (I k))) := by
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun _ _ ↦ by
              rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        _ = ∑ k : Fin r, (-(∑ l : Fin r, (M.submatrix I J)⁻¹ l k * w (J l))) * v (I k) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum, (charCorner I J χ).map_add_eq_mul]; congr 1
    simp_rw [smulAddChar_apply]
    exact addChar_sum_apply Finset.univ (charCorner I J χ)
      (fun k ↦ (- (Ainv.transpose *ᵥ (w ∘ J)) k) * v (I k))
  rw [addChar_compressed_apply, hleft_exp, hcorner, hleft_full]
  simp only [Finset.prod_mul_distrib]; ring

/-- Factored evaluation of `χ (schurCompress M I J (v, w, c))` when `charCorner I J χ = 1`. -/
theorem addChar_schurCompress_apply_corner_one (M : Matrix (Fin n) (Fin m) R)
    (I : Fin r ↪ Fin n) (J : Fin r ↪ Fin m)
    (χ : AddChar (({i : Fin n // i ∉ Set.range I} → R) ×
      ({j : Fin m // j ∉ Set.range J} → R) × R) ℂ)
    (hc1 : charCorner I J χ = 1) (v : Fin n → R) (w : Fin m → R) (c : R) :
    χ (schurCompress M I J (v, w, c)) =
      (∏ i : Fin n, schurDualLeft M I J χ 0 i (v i)) *
        (∏ j : Fin m, schurDualRight M I J χ j (w j)) := by
  classical
  let Ainv := (M.submatrix I J)⁻¹
  have hJ : ∀ l : Fin r, Classical.choose (Set.mem_range_self (f := J) l) = l :=
    fun l ↦ J.injective (Classical.choose_spec (Set.mem_range_self (f := J) l))
  have hleft_eq : ∀ i : Fin n, schurDualLeft M I J χ (w ∘ J) i = schurDualLeft M I J χ 0 i := by
    intro i; ext x
    by_cases hi : i ∈ Set.range I
    · dsimp only [schurDualLeft]
      rw [dite_eq_left hi, dite_eq_left hi, hc1]
      simp [AddChar.one_eq_zero]
    · dsimp only [schurDualLeft]
      rw [dite_eq_right hi, dite_eq_right hi]
  have hright_eq : (∏ j : {j : Fin m // j ∉ Set.range J},
        charRight I J χ j ((schurCompress M I J (v, w, c)).2.1 j)) =
      ∏ j : Fin m, schurDualRight M I J χ j (w j) := by
    let p : Fin m → Prop := fun j ↦ j ∈ Set.range J
    let eJ : Fin r ≃ {j : Fin m // p j} :=
      { toFun := fun l ↦ ⟨J l, ⟨l, rfl⟩⟩
        invFun := fun j ↦ Classical.choose j.2
        left_inv := fun l ↦ hJ l
        right_inv := fun ⟨_, hj⟩ ↦ Subtype.ext (Classical.choose_spec hj) }
    rw [← Fintype.prod_subtype_mul_prod_subtype p (fun j ↦ schurDualRight M I J χ j (w j))]
    have hsplit1 :
        (∏ j : {j // ¬ p j}, charRight I J χ j ((schurCompress M I J (v, w, c)).2.1 j)) =
          (∏ j : {j // ¬ p j}, charRight I J χ j (w j.1)) *
            (∏ l : Fin r, schurDualRightBase M I J χ l (w (J l))) := by
      have hterm : ∀ j : {j // ¬ p j},
          charRight I J χ j ((schurCompress M I J (v, w, c)).2.1 j) = charRight I J χ j (w j.1) *
            ∏ l : Fin r, smulAddChar (- ∑ k : Fin r, M (I k) j.1 * Ainv l k)
              (charRight I J χ j) (w (J l)) := fun j ↦ by
        have hsum : (schurCompress M I J (v, w, c)).2.1 j =
            w j.1 + ∑ l : Fin r, (- ∑ k : Fin r, M (I k) j.1 * Ainv l k) * w (J l) := by
          rw [schurCompress_snd_fst]
          simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Function.comp_apply, Ainv]
          rw [sub_eq_add_neg]; congr 1
          calc -(∑ k : Fin r, M (I k) j.1 * ∑ l : Fin r, (M.submatrix I J)⁻¹ l k * w (J l))
              = ∑ k : Fin r, ∑ l : Fin r, -(M (I k) j.1 * ((M.submatrix I J)⁻¹ l k * w (J l))) := by
                rw [← Finset.sum_neg_distrib]
                exact Finset.sum_congr rfl fun _ _ ↦ by
                  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
            _ = ∑ l : Fin r, (-∑ k : Fin r, M (I k) j.1 * (M.submatrix I J)⁻¹ l k) * w (J l) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun l _ ↦ ?_
                rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
                exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hsum, (charRight I J χ j).map_add_eq_mul]; congr 1
        simp_rw [smulAddChar_apply]
        exact addChar_sum_apply Finset.univ (charRight I J χ j)
          (fun l ↦ (- ∑ k : Fin r, M (I k) j.1 * Ainv l k) * w (J l))
      simp_rw [hterm, Finset.prod_mul_distrib]; rw [Finset.prod_comm]; congr 1
      refine Finset.prod_congr rfl fun l _ ↦ ?_
      rw [schurDualRightBase, prod_addChar_apply]
    rw [hsplit1, mul_comm]; congr 1
    · convert Fintype.prod_equiv eJ
        (fun l ↦ schurDualRightBase M I J χ l (w (J l)))
        (fun j : {j // p j} ↦ schurDualRight M I J χ j.1 (w j.1)) fun l ↦ ?_
      change schurDualRightBase M I J χ l (w (J l)) = schurDualRight M I J χ (J l) (w (J l))
      dsimp only [schurDualRight]
      rw [dite_eq_left (Set.mem_range_self (f := J) l), hJ l]
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      dsimp only [schurDualRight]; rw [dite_eq_right j.2]
  rw [addChar_schurCompress_apply]; simp_rw [hleft_eq]; rw [hright_eq, hc1]
  simp [AddChar.one_eq_zero]

private lemma leftDualColCount_schurDualLeft_ge (M : Matrix (Fin n) (Fin m) R)
    (I : Fin r ↪ Fin n) (J : Fin r ↪ Fin m) (hIJ : IsUnit (M.submatrix I J))
    (χ : AddChar (({i : Fin n // i ∉ Set.range I} → R) ×
      ({j : Fin m // j ∉ Set.range J} → R) × R) ℂ) (hc1 : charCorner I J χ = 1) :
    r ≤ leftDualColCount M (schurDualLeft M I J χ 0) := by
  classical
  let A := M.submatrix I J
  have hmul : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det _).mp hIJ)
  have hvan : ∀ l₀ : Fin r,
      (∏ i : Fin n, smulAddChar (M i (J l₀)) (schurDualLeft M I J χ 0 i)) = 1 := fun l₀ ↦ by
    ext x; rw [prod_addChar_apply, AddChar.one_eq_zero, AddChar.zero_apply]
    let p : Fin n → Prop := fun i ↦ i ∈ Set.range I
    have hI : ∀ k : Fin r, Classical.choose (Set.mem_range_self (f := I) k) = k :=
      fun k ↦ I.injective (Classical.choose_spec (Set.mem_range_self (f := I) k))
    let eI : Fin r ≃ {i : Fin n // p i} :=
      { toFun := fun k ↦ ⟨I k, ⟨k, rfl⟩⟩
        invFun := fun i ↦ Classical.choose i.2
        left_inv := fun k ↦ hI k
        right_inv := fun ⟨_, hi⟩ ↦ Subtype.ext (Classical.choose_spec hi) }
    have hprod_split : (∏ i : Fin n, smulAddChar (M i (J l₀)) (schurDualLeft M I J χ 0 i) x) =
        (∏ i : {i // p i}, smulAddChar (M i.1 (J l₀)) (schurDualLeft M I J χ 0 i.1) x) *
          (∏ i : {i // ¬ p i}, smulAddChar (M i.1 (J l₀)) (schurDualLeft M I J χ 0 i.1) x) := by
      convert (Fintype.prod_subtype_mul_prod_subtype p
        (fun i ↦ smulAddChar (M i (J l₀)) (schurDualLeft M I J χ 0 i) x)).symm
    have hleft : (∏ i : {i // p i}, smulAddChar (M i.1 (J l₀)) (schurDualLeft M I J χ 0 i.1) x) =
        ∏ k : Fin r, (schurDualLeftBase M I J χ k) (M (I k) (J l₀) * x) := by
      convert (Fintype.prod_equiv eI
        (fun k ↦ (schurDualLeftBase M I J χ k) (M (I k) (J l₀) * x))
        (fun i : {i // p i} ↦ smulAddChar (M i.1 (J l₀)) (schurDualLeft M I J χ 0 i.1) x)
        fun k ↦ ?_).symm
      change (schurDualLeftBase M I J χ k) (M (I k) (J l₀) * x) =
        smulAddChar (M (I k) (J l₀)) (schurDualLeft M I J χ 0 (I k)) x
      dsimp only [schurDualLeft]
      rw [smulAddChar_apply, dite_eq_left (Set.mem_range_self (f := I) k), hI k, hc1,
        AddChar.one_eq_zero]
      simp
    have hswap : (∏ k : Fin r, (schurDualLeftBase M I J χ k) (M (I k) (J l₀) * x)) =
        ∏ i : {i // ¬ p i}, charLeft I J χ i ((- ∑ k : Fin r, M (I k) (J l₀) *
          ∑ l : Fin r, M i.1 (J l) * A⁻¹ l k) * x) := by
      simp_rw [schurDualLeftBase, prod_addChar_apply, smulAddChar_apply]
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hsum := (addChar_sum_apply Finset.univ (charLeft I J χ i) (fun k ↦
        (- ∑ l : Fin r, M i.1 (J l) * A⁻¹ l k) * (M (I k) (J l₀) * x))).symm
      refine hsum.trans (congrArg (charLeft I J χ i) ?_)
      rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hprod_split, hleft, hswap, mul_comm, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    dsimp only [schurDualLeft]
    rw [dite_eq_right i.2, smulAddChar_apply, ← (charLeft I J χ i).map_add_eq_mul]
    have hcoeff : ∑ k : Fin r, M (I k) (J l₀) * ∑ l : Fin r, M i.1 (J l) * A⁻¹ l k =
        M i.1 (J l₀) := by
      calc ∑ k : Fin r, M (I k) (J l₀) * ∑ l : Fin r, M i.1 (J l) * A⁻¹ l k
          = ∑ l : Fin r, M i.1 (J l) * (A⁻¹ * A) l l₀ := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            simp only [A, Matrix.mul_apply, Matrix.submatrix_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ ↦ by ring
        _ = M i.1 (J l₀) := by simp [hmul, Matrix.one_apply]
    rw [hcoeff]; simp
  rw [leftDualColCount_eq_card_filter]
  calc r = (Finset.univ : Finset (Fin r)).card := (Fintype.card_fin r).symm
    _ = (Finset.univ.image J).card := (Finset.card_image_of_injective _ J.injective).symm
    _ ≤ _ := Finset.card_le_card fun j hj ↦ by
        obtain ⟨l₀, _, rfl⟩ := Finset.mem_image.mp hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvan l₀⟩

private lemma rightDualRowCount_schurDualRight_ge (M : Matrix (Fin n) (Fin m) R)
    (I : Fin r ↪ Fin n) (J : Fin r ↪ Fin m) (hIJ : IsUnit (M.submatrix I J))
    (χ : AddChar (({i : Fin n // i ∉ Set.range I} → R) ×
      ({j : Fin m // j ∉ Set.range J} → R) × R) ℂ) :
    r ≤ rightDualRowCount M (schurDualRight M I J χ) := by
  classical
  let A := M.submatrix I J
  have hmul : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det _).mp hIJ)
  have hvan : ∀ k₀ : Fin r,
      (∏ j : Fin m, smulAddChar (M (I k₀) j) (schurDualRight M I J χ j)) = 1 := fun k₀ ↦ by
    ext x; rw [prod_addChar_apply, AddChar.one_eq_zero, AddChar.zero_apply]
    let p : Fin m → Prop := fun j ↦ j ∈ Set.range J
    have hJ : ∀ l : Fin r, Classical.choose (Set.mem_range_self (f := J) l) = l :=
      fun l ↦ J.injective (Classical.choose_spec (Set.mem_range_self (f := J) l))
    let eJ : Fin r ≃ {j : Fin m // p j} :=
      { toFun := fun l ↦ ⟨J l, ⟨l, rfl⟩⟩
        invFun := fun j ↦ Classical.choose j.2
        left_inv := fun l ↦ hJ l
        right_inv := fun ⟨_, hj⟩ ↦ Subtype.ext (Classical.choose_spec hj) }
    have hprod_split : (∏ j : Fin m, smulAddChar (M (I k₀) j) (schurDualRight M I J χ j) x) =
        (∏ j : {j // p j}, smulAddChar (M (I k₀) j.1) (schurDualRight M I J χ j.1) x) *
          (∏ j : {j // ¬ p j}, smulAddChar (M (I k₀) j.1) (schurDualRight M I J χ j.1) x) := by
      convert (Fintype.prod_subtype_mul_prod_subtype p
        (fun j ↦ smulAddChar (M (I k₀) j) (schurDualRight M I J χ j) x)).symm
    have hleft : (∏ j : {j // p j}, smulAddChar (M (I k₀) j.1) (schurDualRight M I J χ j.1) x) =
        ∏ l : Fin r, (schurDualRightBase M I J χ l) (M (I k₀) (J l) * x) := by
      convert (Fintype.prod_equiv eJ
        (fun l ↦ (schurDualRightBase M I J χ l) (M (I k₀) (J l) * x))
        (fun j : {j // p j} ↦ smulAddChar (M (I k₀) j.1) (schurDualRight M I J χ j.1) x)
        fun l ↦ ?_).symm
      change (schurDualRightBase M I J χ l) (M (I k₀) (J l) * x) =
        smulAddChar (M (I k₀) (J l)) (schurDualRight M I J χ (J l)) x
      dsimp only [schurDualRight]
      rw [smulAddChar_apply, dite_eq_left (Set.mem_range_self (f := J) l), hJ l]
    have hswap : (∏ l : Fin r, (schurDualRightBase M I J χ l) (M (I k₀) (J l) * x)) =
        ∏ j : {j // ¬ p j}, charRight I J χ j ((- ∑ l : Fin r, M (I k₀) (J l) *
          ∑ k : Fin r, M (I k) j.1 * A⁻¹ l k) * x) := by
      simp_rw [schurDualRightBase, prod_addChar_apply, smulAddChar_apply]
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hsum := (addChar_sum_apply Finset.univ (charRight I J χ j) (fun l ↦
        (- ∑ k : Fin r, M (I k) j.1 * A⁻¹ l k) * (M (I k₀) (J l) * x))).symm
      refine hsum.trans (congrArg (charRight I J χ j) ?_)
      rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hprod_split, hleft, hswap, mul_comm, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun j _ ↦ ?_
    dsimp only [schurDualRight]
    rw [dite_eq_right j.2, smulAddChar_apply, ← (charRight I J χ j).map_add_eq_mul]
    have hcoeff : ∑ l : Fin r, M (I k₀) (J l) * ∑ k : Fin r, M (I k) j.1 * A⁻¹ l k =
        M (I k₀) j.1 := by
      calc ∑ l : Fin r, M (I k₀) (J l) * ∑ k : Fin r, M (I k) j.1 * A⁻¹ l k
          = ∑ k : Fin r, M (I k) j.1 * (A * A⁻¹) k₀ k := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp only [A, Matrix.mul_apply, Matrix.submatrix_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun l _ ↦ by ring
        _ = M (I k₀) j.1 := by simp [hmul, Matrix.one_apply]
    rw [hcoeff]; simp
  rw [rightDualRowCount_eq_card_filter]
  calc r = (Finset.univ : Finset (Fin r)).card := (Fintype.card_fin r).symm
    _ = (Finset.univ.image I).card := (Finset.card_image_of_injective _ I.injective).symm
    _ ≤ _ := Finset.card_le_card fun i hi ↦ by
        obtain ⟨k₀, _, rfl⟩ := Finset.mem_image.mp hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvan k₀⟩

end DualLift

/-! ### 3. Corner-character decoupling and Plancherel TV mixing on good matrices -/

private lemma norm_integral_schurCompress_of_corner_ne_one {R : Type*} [CommRing R]
    [IsLocalRing R] [Finite R] [MeasurableSpace R] [MeasurableSingletonClass R] (ξ : Measure R)
    [IsProbabilityMeasure ξ] {η δ : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hη : ∀ (H : AddSubgroup R), H ≠ ⊤ → ∀ c : R, ξ.real ((c + ·) '' (H : Set R)) ≤ 1 - η)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hδ : ∀ χ : AddChar R ℂ, χ ≠ 1 → ‖∫ r : R, (χ r : ℂ) ∂ξ‖ ≤ 1 - δ)
    {n m r K₀ : ℕ} (hKr : K₀ ≤ r) (M : Matrix (Fin n) (Fin m) R)
    (I : Fin r ↪ Fin n) (J : Fin r ↪ Fin m) (hIJ : IsUnit (M.submatrix I J))
    (χ : AddChar (({i : Fin n // i ∉ Set.range I} → R) ×
      ({j : Fin m // j ∉ Set.range J} → R) × R) ℂ)
    (hcorner : charCorner I J χ ≠ 1) :
    let μ_b : Measure ((Fin n → R) × (Fin m → R) × R) :=
      (Measure.pi fun _ : Fin n ↦ ξ).prod ((Measure.pi fun _ : Fin m ↦ ξ).prod ξ)
    ‖∫ x, (χ (schurCompress M I J x) : ℂ) ∂μ_b‖ ≤
      (1 - δ) ^ (K₀ + 1) +
        (Nat.choose r K₀ : ℝ) * (1 - η) ^ ((r - K₀) / Nat.clog 2 (Nat.card R)) := by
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
        (1 - δ) ^ charSupportCard (schurDualLeft M I J χ (w ∘ J)) =
      ∑ wJ : Fin r → R, (Measure.pi fun _ : Fin r ↦ ξ).real {wJ} *
        (1 - δ) ^ charSupportCard (schurDualLeft M I J χ wJ) := by
    have hcomp : ∀ w : Fin m → R, w ∘ J = (piSumEquiv eW w).1 := fun _ ↦ rfl
    simp_rw [hcomp]
    have h1 := sum_pi_real_mul_piSumEquiv ξ eW
      (fun w : Fin m → R ↦ (1 - δ) ^ charSupportCard (schurDualLeft M I J χ (piSumEquiv eW w).1))
    simp only [smul_eq_mul, (piSumEquiv eW).apply_symm_apply] at h1
    change ∑ w : Fin m → R, μ_w.real {w} * _ = _
    rw [h1, ← Finset.sum_mul, sum_pi_real_univ, one_mul]
  have hbad_prob : (Measure.pi fun _ : Fin r ↦ ξ).real
        {wJ : Fin r → R | charSupportCard (schurDualLeft M I J χ wJ) ≤ K₀} ≤
      (Nat.choose r K₀ : ℝ) * (1 - η) ^ ((r - K₀) / Nat.clog 2 (Nat.card R)) := by
    let colSets := Finset.powersetCard K₀ (Finset.univ : Finset (Fin r))
    have hcover : {wJ : Fin r → R | charSupportCard (schurDualLeft M I J χ wJ) ≤ K₀} ⊆
        ⋃ T₀ ∈ colSets, {wJ | ∀ k ∈ T₀ᶜ, schurDualLeft M I J χ wJ (I k) = 1} := by
      intro wJ hwJ
      simp only [Set.mem_ofPred_eq, charSupportCard_eq_card_filter] at hwJ
      let suppI : Finset (Fin r) := Finset.univ.filter fun k ↦ schurDualLeft M I J χ wJ (I k) ≠ 1
      have hcard_le : suppI.card ≤ K₀ := by
        refine (Finset.card_le_card_of_injOn I (fun k hk ↦ ?_)
          (fun _ _ _ _ h ↦ I.injective h)).trans hwJ
        exact Finset.mem_coe.mpr
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩)
      have hrem : K₀ - suppI.card ≤ (Finset.univ \ suppI).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨E, hE_sub, hE_card⟩ := Finset.exists_subset_card_eq hrem
      let T₀ := suppI ∪ E
      have hdisj : Disjoint suppI E :=
        Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦ (Finset.mem_sdiff.mp (hE_sub hx₂)).2 hx₁
      have hT₀_card : T₀.card = K₀ := by
        rw [Finset.card_union_of_disjoint hdisj, hE_card]; omega
      refine Set.mem_iUnion₂.mpr ⟨T₀, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT₀_card⟩,
        fun k hk ↦ ?_⟩
      by_contra hne
      exact (Finset.mem_compl.mp hk) (Finset.mem_union_left E
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))
    refine (measureReal_mono hcover (measure_ne_top _ _)).trans
      ((measureReal_biUnion_finset_le _ _).trans ?_)
    calc ∑ T₀ ∈ colSets, (Measure.pi fun _ : Fin r ↦ ξ).real
            {wJ | ∀ k ∈ T₀ᶜ, schurDualLeft M I J χ wJ (I k) = 1}
        ≤ ∑ _ ∈ colSets, (1 - η) ^ ((r - K₀) / Nat.clog 2 (Nat.card R)) := by
          refine Finset.sum_le_sum fun T₀ hT₀ ↦ ?_
          have hT₀_card : T₀.card = K₀ := (Finset.mem_powersetCard.mp hT₀).2
          have hs1 : (T₀ᶜ : Finset (Fin r)).card = r - K₀ := by
            rw [Finset.card_compl, Fintype.card_fin, hT₀_card]
          let eS : Fin (r - K₀) ≃ ↥(T₀ᶜ : Finset (Fin r)) :=
            (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hs1])).symm
          let A := M.submatrix I J
          have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).mp hIJ
          let AinvT := A⁻¹.transpose
          have hAinvT_unit : IsUnit AinvT := (Matrix.isUnit_iff_isUnit_det _).mpr (by
            rw [Matrix.det_transpose]
            exact IsUnit.of_mul_eq_one A.det (by
              rw [← Matrix.det_mul, Matrix.nonsing_inv_mul A hAdet, Matrix.det_one]))
          let B : Matrix (Fin (r - K₀)) (Fin r) R := AinvT.submatrix (fun a ↦ (eS a).1) id
          have hB_span : r - K₀ ≤ Module.finrank (IsLocalRing.ResidueField R)
              (Submodule.span (IsLocalRing.ResidueField R)
                (Set.range (fun a ↦ (B.map (IsLocalRing.residue R)) a))) := by
            let res := IsLocalRing.residue R
            have hAbar_unit : IsUnit (AinvT.map res) := hAinvT_unit.map (RingHom.mapMatrix res)
            have hrow_li : LinearIndependent (IsLocalRing.ResidueField R)
                (fun k : Fin r ↦ (AinvT.map res) k) := by
              rw [Fintype.linearIndependent_iff]
              intro c hc k
              have hvm : (AinvT.map res).vecMul c = 0 := funext fun j ↦ by
                have := congrFun hc j; simpa [Matrix.vecMul, dotProduct] using this
              have hinv := (Matrix.isUnit_iff_isUnit_det _).mp hAbar_unit
              have h1 := congrArg (fun v ↦ (AinvT.map res)⁻¹.vecMul v) hvm
              rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hinv, Matrix.vecMul_one,
                Matrix.zero_vecMul] at h1
              exact congrFun h1 k
            have hB_li : LinearIndependent (IsLocalRing.ResidueField R)
                (fun a : Fin (r - K₀) ↦ (B.map res) a) :=
              hrow_li.comp (fun a ↦ (eS a).1) fun a₁ a₂ h ↦ eS.injective (Subtype.ext h)
            have hcard_eq := finrank_span_eq_card hB_li
            simp only [Fintype.card_fin] at hcard_eq
            exact hcard_eq.symm.le
          obtain ⟨I₀, J₀, hI₀J₀⟩ := exists_isUnit_submatrix_of_le_finrank_span B hB_span
          have hI₀_bij : Function.Bijective I₀ := Finite.injective_iff_bijective.mp I₀.injective
          let eI₀ : Equiv.Perm (Fin (r - K₀)) := Equiv.ofBijective I₀ hI₀_bij
          have hBJ₀ : IsUnit (B.submatrix id J₀) := by
            rw [Matrix.isUnit_iff_isUnit_det]
            have hperm : (B.submatrix id J₀).submatrix eI₀ id = B.submatrix I₀ J₀ := by
              ext a b; rfl
            have hdet_eq := Matrix.det_permute eI₀ (B.submatrix id J₀)
            rw [hperm] at hdet_eq
            have hmul_unit : IsUnit (((Equiv.Perm.sign eI₀ : ℤ) : R) * (B.submatrix id J₀).det) :=
              hdet_eq ▸ (Matrix.isUnit_iff_isUnit_det _).mp hI₀J₀
            exact (IsUnit.mul_iff.mp hmul_unit).2
          let H : AddSubgroup R :=
            { carrier := {z : R | smulAddChar z (charCorner I J χ) = 1}
              zero_mem' := smulAddChar_zero_left _
              add_mem' := fun {a b} ha hb ↦ by
                change smulAddChar (a + b) _ = 1; rw [smulAddChar_add_left, ha, hb, mul_one]
              neg_mem' := fun {a} ha ↦ by
                change smulAddChar (-a) _ = 1; rw [smulAddChar_neg_left, ha, inv_one] }
          have hH : H ≠ ⊤ := fun htop ↦ hcorner (by
            simpa [H] using (htop ▸ trivial : (1 : R) ∈ H))
          let P : Fin (r - K₀) → R → Prop := fun a x ↦
            schurDualLeftBase M I J χ (eS a).1 * smulAddChar (-x) (charCorner I J χ) = 1
          have hP : ∀ a x y, P a x → P a y → x - y ∈ H := fun a x y hx hy ↦ by
            change smulAddChar (x - y) (charCorner I J χ) = 1
            have h1 : smulAddChar (-x) (charCorner I J χ) =
                (schurDualLeftBase M I J χ (eS a).1)⁻¹ := eq_inv_of_mul_eq_one_right hx
            have h2 : smulAddChar (-y) (charCorner I J χ) =
                (schurDualLeftBase M I J χ (eS a).1)⁻¹ := eq_inv_of_mul_eq_one_right hy
            have heq : smulAddChar (-x) (charCorner I J χ) = smulAddChar (-y) (charCorner I J χ) :=
              h1.trans h2.symm
            rw [sub_eq_add_neg, smulAddChar_add_left, smulAddChar_neg_left, ← smulAddChar_neg_left,
              ← heq, smulAddChar_neg_left, mul_inv_cancel]
          have hsub : {wJ : Fin r → R | ∀ k ∈ T₀ᶜ, schurDualLeft M I J χ wJ (I k) = 1} ⊆
              {wJ | ∀ a : Fin (r - K₀), P a ((B *ᵥ wJ) a)} := by
            intro wJ hwJ a
            have hka : (eS a).1 ∈ T₀ᶜ := (eS a).2
            have hk := hwJ (eS a).1 hka
            have hIeq : Classical.choose (Set.mem_range_self (f := I) (eS a).1) = (eS a).1 :=
              I.injective (Classical.choose_spec (Set.mem_range_self (f := I) (eS a).1))
            dsimp only [schurDualLeft] at hk
            rw [dite_eq_left (Set.mem_range_self (f := I) (eS a).1), hIeq] at hk
            exact hk
          exact (measureReal_mono hsub (measure_ne_top _ _)).trans
            (prob_mulVec_mem_addSubgroup_coset_le ξ hη0 hη1 hη B J₀ hBJ₀ H hH P hP)
      _ = (Nat.choose r K₀ : ℝ) * (1 - η) ^ ((r - K₀) / Nat.clog 2 (Nat.card R)) := by
          simp [colSets]
  refine hmeas_sum.trans ?_
  calc ∑ w : Fin m → R, μ_w.real {w} *
        ‖∫ v : Fin n → R, (∏ i : Fin n, (schurDualLeft M I J χ (w ∘ J) i (v i) : ℂ)) ∂μ_v‖
      ≤ ∑ w : Fin m → R, μ_w.real {w} *
          (1 - δ) ^ charSupportCard (schurDualLeft M I J χ (w ∘ J)) := by
        refine Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left
          (norm_integral_pi_prod_addChar_le ξ hδ _) measureReal_nonneg
    _ = ∑ wJ : Fin r → R, (Measure.pi fun _ : Fin r ↦ ξ).real {wJ} *
          (1 - δ) ^ charSupportCard (schurDualLeft M I J χ wJ) := hwJ_sum
    _ ≤ ∑ wJ : Fin r → R, (Measure.pi fun _ : Fin r ↦ ξ).real {wJ} *
          ((if charSupportCard (schurDualLeft M I J χ wJ) ≤ K₀ then 1 else 0) +
            (1 - δ) ^ (K₀ + 1)) := by
        refine Finset.sum_le_sum fun wJ _ ↦ mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
        split_ifs with hle
        · exact (pow_le_one₀ (sub_nonneg.mpr hδ1) (sub_le_self _ hδ0)).trans
            (le_add_of_nonneg_right (pow_nonneg (sub_nonneg.mpr hδ1) _))
        · rw [zero_add]
          exact pow_le_pow_of_le_one (sub_nonneg.mpr hδ1) (sub_le_self _ hδ0) (by omega)
    _ = (Measure.pi fun _ : Fin r ↦ ξ).real
          {wJ | charSupportCard (schurDualLeft M I J χ wJ) ≤ K₀} + (1 - δ) ^ (K₀ + 1) := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_pi_real_univ, one_mul]
        congr 1
        rw [measureReal_eq_sum_filter, Finset.sum_filter]
        exact Finset.sum_congr rfl fun wJ _ ↦ by split_ifs <;> simp
    _ ≤ (1 - δ) ^ (K₀ + 1) +
          (Nat.choose r K₀ : ℝ) * (1 - η) ^ ((r - K₀) / Nat.clog 2 (Nat.card R)) := by
        linarith [hbad_prob]

/-- Goodness predicate on `M : Matrix (Fin n) (Fin m) R` bundling high mod-`𝔪` rank and sparse
left and right dual expansion. -/
def IsGoodMatrix {R : Type*} [CommRing R] [IsLocalRing R] {n m : ℕ}
    (M : Matrix (Fin n) (Fin m) R) (r K₀ : ℕ) : Prop :=
  r ≤ Module.finrank (IsLocalRing.ResidueField R) (rowSpan M n) ∧
    (∀ η : Fin n → AddChar R ℂ, 1 ≤ charSupportCard η → charSupportCard η ≤ K₀ →
      leftDualColCount M η < r) ∧
    (∀ ζ : Fin m → AddChar R ℂ, 1 ≤ charSupportCard ζ → charSupportCard ζ ≤ K₀ →
      rightDualRowCount M ζ < r)

/-- Equivalence unfolding `IsGoodMatrix`. -/
@[simp, grind =]
theorem isGoodMatrix_iff {R : Type*} [CommRing R] [IsLocalRing R] {n m : ℕ}
    (M : Matrix (Fin n) (Fin m) R) (r K₀ : ℕ) :
    IsGoodMatrix M r K₀ ↔
      r ≤ Module.finrank (IsLocalRing.ResidueField R) (rowSpan M n) ∧
        (∀ η : Fin n → AddChar R ℂ, 1 ≤ charSupportCard η → charSupportCard η ≤ K₀ →
          leftDualColCount M η < r) ∧
        (∀ ζ : Fin m → AddChar R ℂ, 1 ≤ charSupportCard ζ → charSupportCard ζ ≤ K₀ →
          rightDualRowCount M ζ < r) := by
  rfl

/-- Conditional total-variation mixing bound between the i.i.d. border orbit law and the uniform
border orbit law for a fixed top-left matrix `M` satisfying `IsGoodMatrix M r K₀`. -/
theorem probTvDist_cond_goodMatrix_le {R : Type*} [CommRing R] [IsLocalRing R]
    [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R] (ξ : Measure R)
    [IsProbabilityMeasure ξ] {η δ : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hη : ∀ (H : AddSubgroup R), H ≠ ⊤ → ∀ c : R, ξ.real ((c + ·) '' (H : Set R)) ≤ 1 - η)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hδ : ∀ χ : AddChar R ℂ, χ ≠ 1 → ‖∫ r : R, (χ r : ℂ) ∂ξ‖ ≤ 1 - δ)
    {n m r K₀ : ℕ} (hKr : K₀ ≤ r)
    (M : Matrix (Fin n) (Fin m) R) (hM : IsGoodMatrix M r K₀) :
    let μ_iid : Measure ((Fin n → R) × (Fin m → R) × R) :=
      (Measure.pi fun _ : Fin n ↦ ξ).prod ((Measure.pi fun _ : Fin m ↦ ξ).prod ξ)
    let μ_unif : Measure ((Fin n → R) × (Fin m → R) × R) := uniformFinMeasure _
    let f : ((Fin n → R) × (Fin m → R) × R) → UnitriangularOrbit R (n + 1) (m + 1) :=
      fun p ↦ unitriangularOrbitMap (borderMat M p.1 p.2.1 p.2.2)
    probTvDist (μ_iid.map f) (μ_unif.map f) ≤
      (Nat.card R : ℝ) ^ ((n - r) + (m - r) + 1) *
        ((1 - δ) ^ (K₀ + 1) +
          (Nat.choose r K₀ : ℝ) * (1 - η) ^ ((r - K₀) / Nat.clog 2 (Nat.card R))) := by
  classical
  have hrow_rank : r ≤ Module.finrank (IsLocalRing.ResidueField R)
      (Submodule.span (IsLocalRing.ResidueField R)
        (Set.range (fun i : Fin n ↦ (M.map (IsLocalRing.residue R)) i))) :=
    hM.1.trans (Submodule.finrank_mono (Submodule.span_mono fun v ⟨i, _, hv⟩ ↦ ⟨i, hv.symm⟩))
  obtain ⟨I, J, hIJ⟩ := exists_isUnit_submatrix_of_le_finrank_span M hrow_rank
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
  let B : ℝ := (1 - δ) ^ (K₀ + 1) +
    (Nat.choose r K₀ : ℝ) * (1 - η) ^ ((r - K₀) / Nat.clog 2 (Nat.card R))
  have hB0 : 0 ≤ B := add_nonneg (pow_nonneg (sub_nonneg.mpr hδ1) _)
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sub_nonneg.mpr hη1) _))
  have hchar_le : ∀ χ : AddChar G ℂ, χ ≠ 1 →
      ‖∫ y : G, (χ y : ℂ) ∂(μ_iid.map (schurCompress M I J))‖ ≤ B := fun χ hχ ↦ by
    rw [integral_map hmeas_c.aemeasurable (Integrable.of_finite.aestronglyMeasurable)]
    rcases addChar_compressed_ne_one_cases I J χ hχ with h1 | ⟨hc1, i₀, hi₀⟩ | ⟨hc1, hl1, j₀, hj₀⟩
    · exact norm_integral_schurCompress_of_corner_ne_one ξ hη0 hη1 hη hδ0 hδ1 hδ hKr M I J hIJ χ h1
    · have hprod : ∫ x, (χ (schurCompress M I J x) : ℂ) ∂μ_iid =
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
      rw [hprod, norm_mul]
      have hw_le1 : ‖∫ w : Fin m → R, (∏ j : Fin m, (schurDualRight M I J χ j (w j) : ℂ))
          ∂(Measure.pi fun _ ↦ ξ)‖ ≤ 1 :=
        (norm_integral_pi_prod_addChar_le ξ hδ _).trans
          (pow_le_one₀ (sub_nonneg.mpr hδ1) (sub_le_self _ hδ0))
      have hpos : 1 ≤ charSupportCard (schurDualLeft M I J χ 0) :=
        one_le_charSupportCard_of_ne_one (i := i₀.1) (by
          dsimp only [schurDualLeft]; rw [dite_eq_right i₀.2]; exact hi₀)
      have hcnt : r ≤ leftDualColCount M (schurDualLeft M I J χ 0) :=
        leftDualColCount_schurDualLeft_ge M I J hIJ χ hc1
      have hgt : K₀ < charSupportCard (schurDualLeft M I J χ 0) := by
        by_contra hle
        exact not_lt_of_ge hcnt (hM.2.1 _ hpos (not_lt.mp hle))
      have hv_le : ‖∫ v : Fin n → R, (∏ i : Fin n, (schurDualLeft M I J χ 0 i (v i) : ℂ))
          ∂(Measure.pi fun _ ↦ ξ)‖ ≤ (1 - δ) ^ (K₀ + 1) :=
        (norm_integral_pi_prod_addChar_le ξ hδ _).trans
          (pow_le_pow_of_le_one (sub_nonneg.mpr hδ1) (sub_le_self _ hδ0) hgt)
      exact (mul_le_of_le_one_right (norm_nonneg _) hw_le1).trans
        (hv_le.trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _)
          (pow_nonneg (sub_nonneg.mpr hη1) _))))
    · have hprod : ∫ x, (χ (schurCompress M I J x) : ℂ) ∂μ_iid =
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
      rw [hprod, norm_mul]
      have hv_le1 : ‖∫ v : Fin n → R, (∏ i : Fin n, (schurDualLeft M I J χ 0 i (v i) : ℂ))
          ∂(Measure.pi fun _ ↦ ξ)‖ ≤ 1 :=
        (norm_integral_pi_prod_addChar_le ξ hδ _).trans
          (pow_le_one₀ (sub_nonneg.mpr hδ1) (sub_le_self _ hδ0))
      have hpos : 1 ≤ charSupportCard (schurDualRight M I J χ) :=
        one_le_charSupportCard_of_ne_one (i := j₀.1) (by
          dsimp only [schurDualRight]; rw [dite_eq_right j₀.2]; exact hj₀)
      have hcnt : r ≤ rightDualRowCount M (schurDualRight M I J χ) :=
        rightDualRowCount_schurDualRight_ge M I J hIJ χ
      have hgt : K₀ < charSupportCard (schurDualRight M I J χ) := by
        by_contra hle
        exact not_lt_of_ge hcnt (hM.2.2 _ hpos (not_lt.mp hle))
      have hw_le : ‖∫ w : Fin m → R, (∏ j : Fin m, (schurDualRight M I J χ j (w j) : ℂ))
          ∂(Measure.pi fun _ ↦ ξ)‖ ≤ (1 - δ) ^ (K₀ + 1) :=
        (norm_integral_pi_prod_addChar_le ξ hδ _).trans
          (pow_le_pow_of_le_one (sub_nonneg.mpr hδ1) (sub_le_self _ hδ0) hgt)
      exact (mul_le_of_le_one_left (norm_nonneg _) hv_le1).trans
        (hw_le.trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _)
          (pow_nonneg (sub_nonneg.mpr hη1) _))))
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

end FourierBounds

end Papers.arxiv_2609_10894
