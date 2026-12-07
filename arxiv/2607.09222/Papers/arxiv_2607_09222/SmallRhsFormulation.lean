module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Friedrich Eisenbrand, Samuel Fiorini, Lars
   Rohwedder, and Jiaye Wei, "Polyhedral extended formulations that approximate the Gomory
   closure for packing problems", arXiv:2607.09222 (v1), https://arxiv.org/abs/2607.09222.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2607_09222.ExtendedFormulation
public import Papers.arxiv_2607_09222.SmallRhsCorrectness

/-!
# Small-RHS Extended Formulations and Depth-Independent Closure Approximation

This module formalizes the small-right-hand-side extended formulation lemma together with its sharp
`n = 1` boundary counterexample and repair, and proves the depth-independent Chvátal–Gomory
approximation theorem of Eisenbrand, Fiorini, Rohwedder, and Wei under standard Lean axioms:

- **Normalization of general packing polyhedra**:
  `normalizePackingMatrix`, reducing any `packingPolyhedron A b ⊆ [0, 1]^n` (`A ≥ 0`, `b ≥ 0`) to a
  unit-RHS `packingPolytope A'` with identical binary points and integer hull.
- **Small-RHS extended formulation**:
  `exists_small_rhs_ef_of_ne_one` (`Fintype.card n ≠ 1`, literal size bound
  `n ^ (2 * δ_max * Real.logb 2 n)`), `exists_small_rhs_ef` (unconditional `max 2 (...)` size
  bound for all dimensions), and the refutation `not_exists_small_rhs_ef_of_card_one` showing
  that literal size `1 ^ (2 * δ_max * Real.logb 2 1) = 1` fails at `Fintype.card n = 1`.
- **Depth-independent Gomory closure approximation**:
  `exists_depth_indep_cgClosure_approx_ef`, constructing for every `ε ∈ (0, 1 / 2)` a single
  polyhedral relaxation `E.proj` of `integerHull (packingPolytope A)` of size at most
  `m + n ^ ((2 / ε) * Real.logb 2 n)` that gives a `(1 + ε)^t`-approximation of
  `iteratedCGClosure t (packingPolytope A)` simultaneously for every `t : ℕ`.

## Main declarations

- `Papers.«arxiv-2607.09222».exists_small_rhs_ef_of_ne_one`
- `Papers.«arxiv-2607.09222».exists_small_rhs_ef`
- `Papers.«arxiv-2607.09222».not_exists_small_rhs_ef_of_card_one`
- `Papers.«arxiv-2607.09222».exists_depth_indep_cgClosure_approx_ef`

## Source correspondence

Formalizes Section 5 (`main/extended_formulations_small_rhs.tex`,
lines 12–82, Lemma 11 and Theorem 3) and Theorem 3 in
`main/introduction.tex` (lines 130–135) of `arXiv:2607.09222v1`.


- In `main/extended_formulations_small_rhs.tex` (lines 12–15, Lemma 11), the
  literal extended-formulation size formula `n ^ (2 * δ_max * log₂ n)` evaluates to `1 ^ 0 = 1`
  when `n = 1`. However, for `P = {x ∈ ℝ¹_{≥ 0} : 1 · x₀ ≤ 1} = [0, 1]`, any extended
  formulation capturing `0 ≤ x₀ ≤ 1` requires at least `2` inequalities (`size ≥ 2`). This is
  disproved in `not_exists_small_rhs_ef_of_card_one` and repaired cleanly by excluding `n = 1`
  (`exists_small_rhs_ef_of_ne_one`) or taking `max 2 (...)` (`exists_small_rhs_ef`). In
  Theorem 3, since `P ⊆ [0, 1]^1` forces `m ≥ 1`, `m + 1 ^ (...) ≥ 2` holds directly and the
  theorem holds verbatim in all dimensions.
-/

public section

namespace Papers.arxiv_2607_09222

open scoped Matrix Pointwise

/-! ### Normalization, coordinate reindexing, and binary cardinality bounds -/

section NormalizationAndHelpers

private noncomputable def reindexEF {n n' : Type*} [Fintype n] [Fintype n'] (e : n ≃ n')
    (E : LinearExtendedFormulation n) : LinearExtendedFormulation n' where
  numVars := E.numVars
  numIneqs := E.numIneqs
  C := Matrix.of fun r j' ↦ E.C r (e.symm j')
  D := E.D
  d := E.d

private lemma reindexEF_size {n n' : Type*} [Fintype n] [Fintype n'] (e : n ≃ n')
    (E : LinearExtendedFormulation n) : (reindexEF e E).size = E.size := by
  simp [LinearExtendedFormulation.size_def, reindexEF]

private lemma reindexEF_proj_iff {n n' : Type*} [Fintype n] [Fintype n'] (e : n ≃ n')
    (E : LinearExtendedFormulation n) (x' : n' → ℝ) :
    x' ∈ (reindexEF e E).proj ↔ (fun j ↦ x' (e j)) ∈ E.proj := by
  simp only [LinearExtendedFormulation.mem_proj_iff, reindexEF]
  refine exists_congr fun y ↦ forall_congr' fun r ↦ ?_
  have hmul :
      ((Matrix.of fun r' j' ↦ E.C r' (e.symm j')) *ᵥ x') r =
        (E.C *ᵥ fun j ↦ x' (e j)) r := by
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [← Equiv.sum_comp e fun j' ↦ E.C r (e.symm j') * x' j']
    exact Finset.sum_congr rfl fun j _ ↦ by simp
  rw [Pi.add_apply, Pi.add_apply, hmul]

private lemma card_inter_binaryPoints_le {n : Type*} [Fintype n] (S : Set (n → ℝ)) :
    (finite_inter_binaryPoints S).toFinset.card ≤ 2 ^ Fintype.card n := by
  classical
  let V : Finset (n → ℝ) := (finite_inter_binaryPoints S).toFinset
  let toSupp : (n → ℝ) → Finset n := fun x ↦ Finset.univ.filter fun j ↦ x j = 1
  have hinj : Set.InjOn toSupp (V : Set (n → ℝ)) := fun x₁ hx₁ x₂ hx₂ heq ↦ by
    have hx₁B : x₁ ∈ binaryPoints n := ((Set.Finite.mem_toFinset _).mp hx₁).2
    have hx₂B : x₂ ∈ binaryPoints n := ((Set.Finite.mem_toFinset _).mp hx₂).2
    ext j
    have hj_iff : x₁ j = 1 ↔ x₂ j = 1 := by simpa [toSupp] using Finset.ext_iff.mp heq j
    rcases hx₁B j with h1 | h1 <;> rcases hx₂B j with h2 | h2 <;> simp_all
  calc
    V.card = (V.image toSupp).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Finset n)).card := Finset.card_le_univ _
    _ = 2 ^ Fintype.card n := by simp

private noncomputable def normalizePackingMatrix {m n : Type*} (A : Matrix m n ℝ)
    (b : m → ℝ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ if b i = 0 then (if A i j = 0 then 0 else 2) else A i j / b i

private lemma normalizePackingMatrix_nonneg {m n : Type*} {A : Matrix m n ℝ} {b : m → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hb : 0 ≤ b) (i : m) (j : n) :
    0 ≤ normalizePackingMatrix A b i j := by
  dsimp only [normalizePackingMatrix, Matrix.of_apply]
  split_ifs
  · exact le_rfl
  · norm_num
  · exact div_nonneg (hA i j) (hb i)

private lemma packingPolytope_normalize_subset_Icc {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} (hA : ∀ i j, 0 ≤ A i j) (hb : 0 ≤ b)
    (hP : packingPolyhedron A b ⊆ Set.Icc 0 1) :
    packingPolytope (normalizePackingMatrix A b) ⊆ Set.Icc 0 1 := by
  classical
  intro x hx
  rcases mem_packingPolytope_iff.mp hx with ⟨hx0, hAx⟩
  refine ⟨hx0, fun k ↦ ?_⟩
  by_cases hzero : ∃ i : m, b i = 0 ∧ A i k ≠ 0
  · obtain ⟨i, hbi, haik⟩ := hzero
    have hnorm : normalizePackingMatrix A b i k = 2 := by
      simp [normalizePackingMatrix, hbi, haik]
    have hle1 : normalizePackingMatrix A b i k * x k ≤
        (normalizePackingMatrix A b *ᵥ x) i :=
      Finset.single_le_sum (f := fun j ↦ normalizePackingMatrix A b i j * x j)
        (fun j _ ↦ mul_nonneg (normalizePackingMatrix_nonneg hA hb i j) (hx0 j))
        (Finset.mem_univ k)
    have hmul2 : 2 * x k ≤ 1 := by
      simpa [hnorm] using hle1.trans (hAx i)
    change x k ≤ 1
    linarith
  · push Not at hzero
    let v : n → ℝ := fun j ↦ if j = k then x k else 0
    have hv_mem : v ∈ packingPolyhedron A b := by
      refine mem_packingPolyhedron_iff.mpr ⟨fun j ↦ ?_, fun i ↦ ?_⟩
      · dsimp only [v]; split_ifs; exacts [hx0 k, le_rfl]
      · have hmul : (A *ᵥ v) i = A i k * x k := by
          simp only [Matrix.mulVec, dotProduct, v]
          rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk]) (by simp)]
          simp
        change (A *ᵥ v) i ≤ b i
        rw [hmul]
        by_cases hbi0 : b i = 0
        · rw [hzero i hbi0, zero_mul, hbi0]
        · have hbi_pos : 0 < b i := lt_of_le_of_ne (hb i) (Ne.symm hbi0)
          have hnorm : normalizePackingMatrix A b i k = A i k / b i := by
            simp [normalizePackingMatrix, hbi0]
          have hle1 : (A i k / b i) * x k ≤ (normalizePackingMatrix A b *ᵥ x) i := by
            rw [← hnorm]
            exact Finset.single_le_sum (f := fun j ↦ normalizePackingMatrix A b i j * x j)
              (fun j _ ↦ mul_nonneg (normalizePackingMatrix_nonneg hA hb i j) (hx0 j))
              (Finset.mem_univ k)
          have hdiv_le : A i k * x k / b i ≤ 1 := by
            simpa [div_mul_eq_mul_div] using hle1.trans (hAx i)
          exact (div_le_one hbi_pos).mp hdiv_le
    simpa [v] using (hP hv_mem).2 k

private lemma packingPolytope_normalize_inter_binaryPoints {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} (hA : ∀ i j, 0 ≤ A i j) (hb : 0 ≤ b) :
    packingPolytope (normalizePackingMatrix A b) ∩ binaryPoints n =
      packingPolyhedron A b ∩ binaryPoints n := by
  ext y
  refine and_congr_left fun hyB ↦ ?_
  have hy0 : 0 ≤ y := (binaryPoints_subset_Icc_zero_one hyB).1
  simp only [mem_packingPolytope_iff, mem_packingPolyhedron_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  by_cases hbi0 : b i = 0
  · constructor
    · intro hi
      have hterm0 (j : n) : A i j * y j = 0 := by
        rcases hyB j with hyj0 | hyj1
        · simp [hyj0]
        · by_contra ha0
          have haij : A i j ≠ 0 := left_ne_zero_of_mul ha0
          have hnorm : normalizePackingMatrix A b i j = 2 := by
            simp [normalizePackingMatrix, hbi0, haij]
          have hle1 : normalizePackingMatrix A b i j * y j ≤
              (normalizePackingMatrix A b *ᵥ y) i :=
            Finset.single_le_sum (f := fun k ↦ normalizePackingMatrix A b i k * y k)
              (fun k _ ↦ mul_nonneg (normalizePackingMatrix_nonneg hA hb i k) (hy0 k))
              (Finset.mem_univ j)
          have h2le1 : (2 : ℝ) ≤ 1 := by simpa [hnorm, hyj1] using hle1.trans hi
          linarith
      change ∑ j : n, A i j * y j ≤ b i
      simp [hterm0, hbi0]
    · intro hi
      have hsum0 : ∑ j : n, A i j * y j = 0 := by
        have hle : ∑ j : n, A i j * y j ≤ 0 := by simpa [hbi0, Matrix.mulVec, dotProduct] using hi
        exact le_antisymm hle (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA i j) (hy0 j))
      have hterm0 (j : n) : normalizePackingMatrix A b i j * y j = 0 := by
        rcases hyB j with hyj0 | hyj1
        · simp [hyj0]
        · have hj0 : A i j * y j = 0 := by
            have hle0 := Finset.single_le_sum (f := fun k : n ↦ A i k * y k)
              (fun k _ ↦ mul_nonneg (hA i k) (hy0 k)) (Finset.mem_univ j)
            exact le_antisymm (hle0.trans_eq hsum0) (mul_nonneg (hA i j) (hy0 j))
          have haij0 : A i j = 0 := by simpa [hyj1] using hj0
          simp [normalizePackingMatrix, hbi0, haij0]
      change ∑ j : n, normalizePackingMatrix A b i j * y j ≤ 1
      simp [hterm0]
  · have hbi_pos : 0 < b i := lt_of_le_of_ne (hb i) (Ne.symm hbi0)
    have hmul_eq : (normalizePackingMatrix A b *ᵥ y) i = (A *ᵥ y) i / b i := by
      simp only [Matrix.mulVec, dotProduct, normalizePackingMatrix, Matrix.of_apply, hbi0,
        ↓reduceIte, div_mul_eq_mul_div, ← Finset.sum_div]
    change (normalizePackingMatrix A b *ᵥ y) i ≤ 1 ↔ (A *ᵥ y) i ≤ b i
    rw [hmul_eq, div_le_one hbi_pos]

private lemma integerHull_normalize_eq {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} (hA : ∀ i j, 0 ≤ A i j) (hb : 0 ≤ b)
    (hP : packingPolyhedron A b ⊆ Set.Icc 0 1) :
    integerHull (packingPolytope (normalizePackingMatrix A b)) =
      integerHull (packingPolyhedron A b) := by
  rw [integerHull_eq_convexHull_inter_binaryPoints_of_subset_Icc
        (packingPolytope_normalize_subset_Icc hA hb hP),
      integerHull_eq_convexHull_inter_binaryPoints_of_subset_Icc hP,
      packingPolytope_normalize_inter_binaryPoints hA hb]

private lemma valid_floor_of_valid_integerHull {n : Type*} [Fintype n] {P : Set (n → ℝ)}
    (hP : P ⊆ Set.Icc 0 1) {c : n → ℤ} {δ : ℝ}
    (hvalid : ∀ y ∈ integerHull P, (fun j ↦ (c j : ℝ)) ⬝ᵥ y ≤ δ) :
    ∀ y ∈ integerHull P, (fun j ↦ (c j : ℝ)) ⬝ᵥ y ≤ (⌊δ⌋ : ℝ) := by
  rw [integerHull_eq_convexHull_inter_binaryPoints_of_subset_Icc hP] at hvalid ⊢
  have hconv : Convex ℝ {y : n → ℝ | (fun j ↦ (c j : ℝ)) ⬝ᵥ y ≤ (⌊δ⌋ : ℝ)} := by
    intro u hu v hv a b ha hb hab
    simp only [Set.mem_ofPred_eq, dotProduct_add, dotProduct_smul, smul_eq_mul] at hu hv ⊢
    calc
      a * ((fun j ↦ (c j : ℝ)) ⬝ᵥ u) + b * ((fun j ↦ (c j : ℝ)) ⬝ᵥ v)
        ≤ a * (⌊δ⌋ : ℝ) + b * (⌊δ⌋ : ℝ) :=
          add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)
      _ = (a + b) * (⌊δ⌋ : ℝ) := by ring
      _ = (⌊δ⌋ : ℝ) := by rw [hab, one_mul]
  refine convexHull_min (fun y hy ↦ ?_) hconv
  · let z : ℤ := ∑ j : n, if y j = 1 then c j else 0
    have hdot_eq : (fun j ↦ (c j : ℝ)) ⬝ᵥ y = (z : ℝ) := by
      simp only [z, dotProduct, Int.cast_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases hy.2 j with hj0 | hj1
      · simp [hj0]
      · simp [hj1]
    have hzy : (z : ℝ) ≤ δ := hdot_eq ▸ hvalid y (subset_convexHull ℝ _ hy)
    rw [Set.mem_ofPred_eq, hdot_eq]
    exact_mod_cast Int.le_floor.mpr hzy

private lemma reindex_integerHull_iff {m n m' n' : Type*}
    [Fintype n] [Fintype n']
    (A : Matrix m n ℝ) (em : m ≃ m') (en : n ≃ n') (x : n → ℝ) :
    x ∈ integerHull (packingPolytope A) ↔
      (fun k : n' ↦ x (en.symm k)) ∈
        integerHull (packingPolytope (Matrix.of fun i k ↦ A (em.symm i) (en.symm k))) := by
  let A_fin : Matrix m' n' ℝ :=
    Matrix.of fun i k ↦ A (em.symm i) (en.symm k)
  let toFin : (n → ℝ) ≃ₗ[ℝ] (n' → ℝ) :=
    { toFun := fun y k ↦ y (en.symm k)
      invFun := fun z j ↦ z (en j)
      left_inv := fun y ↦ funext fun j ↦ by simp
      right_inv := fun z ↦ funext fun k ↦ by simp
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hmem_P (y : n → ℝ) : y ∈ packingPolytope A ↔ toFin y ∈ packingPolytope A_fin := by
    simp only [mem_packingPolytope_iff, toFin, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    refine and_congr ⟨fun h k ↦ h _, fun h j ↦ by simpa using h (en j)⟩ ?_
    have hrow (i : m') :
        (A_fin *ᵥ (fun k ↦ y (en.symm k))) i = (A *ᵥ y) (em.symm i) := by
      simp only [A_fin, Matrix.mulVec, dotProduct, Matrix.of_apply]
      exact Equiv.sum_comp en.symm fun j ↦ A (em.symm i) j * y j
    constructor
    · intro h i; change (A_fin *ᵥ _) i ≤ 1; rw [hrow i]; exact h (em.symm i)
    · intro h i; have hi := h (em i); change (A_fin *ᵥ _) (em i) ≤ 1 at hi; rwa [hrow,
        Equiv.symm_apply_apply] at hi
  have hmem_int (y : n → ℝ) : y ∈ intPoints n ↔ toFin y ∈ intPoints n' := by
    simp only [mem_intPoints_iff, toFin, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    exact ⟨fun h k ↦ h _, fun h j ↦ by simpa using h (en j)⟩
  have himg : toFin '' (packingPolytope A ∩ intPoints n) =
      packingPolytope A_fin ∩ intPoints n' := by
    ext z
    constructor
    · rintro ⟨y, ⟨hyP, hyZ⟩, rfl⟩
      exact ⟨(hmem_P y).mp hyP, (hmem_int y).mp hyZ⟩
    · rintro ⟨hzP, hzZ⟩
      refine ⟨toFin.symm z, ⟨(hmem_P _).mpr (by simpa using hzP),
        (hmem_int _).mpr (by simpa using hzZ)⟩, toFin.apply_symm_apply z⟩
  have himg_hull :
      toFin '' integerHull (packingPolytope A) = integerHull (packingPolytope A_fin) := by
    rw [integerHull_def, integerHull_def, ← himg]
    exact toFin.toLinearMap.image_convexHull (packingPolytope A ∩ intPoints n)
  rw [← himg_hull]
  exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ by
    have heq : y = x := toFin.injective hyx
    exact heq ▸ hy⟩

private lemma dotProduct_reindex_eq {n : Type*} [Fintype n] (en : n ≃ Fin (Fintype.card n))
    (c : n → ℤ) (x : n → ℝ) :
    (fun k : Fin (Fintype.card n) ↦ (c (en.symm k) : ℝ)) ⬝ᵥ (fun k ↦ x (en.symm k)) =
      (fun j ↦ (c j : ℝ)) ⬝ᵥ x := by
  simp only [dotProduct]
  exact Equiv.sum_comp en.symm fun j ↦ (c j : ℝ) * x j

end NormalizationAndHelpers

/-! ### Small-RHS extended formulation and `n = 1` boundary -/

section SmallRhsLemmas

private lemma small_n_hull_ef_bound {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} (hP : packingPolytope A ⊆ Set.Icc 0 1)
    (hN_ge3 : 3 ≤ Fintype.card n) (hN_le32 : Fintype.card n ≤ 32)
    {δ_max : ℕ} (hδ_max : 1 ≤ δ_max) :
    ∃ E : LinearExtendedFormulation n,
      (E.size : ℝ) ≤
        (Fintype.card n : ℝ) ^ (2 * (δ_max : ℝ) * Real.logb 2 (Fintype.card n : ℝ)) ∧
      integerHull (packingPolytope A) ⊆ E.proj ∧
      E.proj ⊆ {x | 0 ≤ x} ∧
      ∀ (c : n → ℤ) (δ : ℝ), δ ≤ (δ_max : ℝ) →
        (∀ y ∈ integerHull (packingPolytope A), (fun j ↦ (c j : ℝ)) ⬝ᵥ y ≤ δ) →
        ∀ x ∈ E.proj, (fun j ↦ (c j : ℝ)) ⬝ᵥ x ≤ δ := by
  classical
  let V : Finset (n → ℝ) := (finite_inter_binaryPoints (packingPolytope A)).toFinset
  let E : LinearExtendedFormulation n := LinearExtendedFormulation.ofConvexHull V
  have hE_proj : E.proj = integerHull (packingPolytope A) := by
    rw [LinearExtendedFormulation.ofConvexHull_proj,
      integerHull_eq_convexHull_inter_binaryPoints_of_subset_Icc hP]
    simp [V]
  have hV_card : V.card ≤ 2 ^ Fintype.card n := card_inter_binaryPoints_le (packingPolytope A)
  have hE_size_nat : E.size ≤ 2 * (Fintype.card n + 1) + 2 * 2 ^ Fintype.card n := by
    rw [LinearExtendedFormulation.ofConvexHull_size]; omega
  let N : ℕ := Fintype.card n
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hE_size_real : (E.size : ℝ) ≤ (N : ℝ) ^ (2 * Real.logb 2 (N : ℝ)) := by
    have hE_cast : (E.size : ℝ) ≤ ((2 * (N + 1) + 2 * 2 ^ N : ℕ) : ℝ) := by
      exact_mod_cast hE_size_nat
    by_cases h3 : N = 3
    · have hpow3 : (2 : ℝ) ^ (3 / 2 : ℝ) < (N : ℝ) := by
        have hlt : (2 : ℝ) ^ (3 : ℝ) < (N : ℝ) ^ (2 : ℝ) := by
          rw [h3]; norm_num
        have hr1 : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ (2 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by
          rw [← Real.rpow_mul (by norm_num)]; norm_num
        by_contra hge; push Not at hge
        have hle := Real.rpow_le_rpow (by positivity) hge (by norm_num : (0 : ℝ) ≤ 2)
        linarith
      have hlog : (3 / 2 : ℝ) < Real.logb 2 (N : ℝ) :=
        (Real.lt_logb_iff_rpow_lt (by norm_num) hN_pos).mpr hpow3
      have hexp : (3 : ℝ) ≤ 2 * Real.logb 2 (N : ℝ) := by linarith
      have h24 : ((2 * (N + 1) + 2 * 2 ^ N : ℕ) : ℝ) ≤ (N : ℝ) ^ (3 : ℝ) := by
        rw [h3]; norm_num
      exact hE_cast.trans (h24.trans (Real.rpow_le_rpow_of_exponent_le hN_ge1 hexp))
    · by_cases h7 : N ≤ 7
      · have hN4 : 4 ≤ N := by omega
        have hlog : (2 : ℝ) ≤ Real.logb 2 (N : ℝ) :=
          (Real.le_logb_iff_rpow_le (by norm_num) hN_pos).mpr (by
            have : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
            simpa [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num] using this)
        have hpoly : 2 * (N + 1) + 2 * 2 ^ N ≤ N ^ 4 := by
          interval_cases N <;> norm_num
        have hpow4 : ((2 * (N + 1) + 2 * 2 ^ N : ℕ) : ℝ) ≤ (N : ℝ) ^ (4 : ℝ) := by
          exact_mod_cast hpoly
        exact hE_cast.trans (hpow4.trans (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)))
      · by_cases h15 : N ≤ 15
        · have hN8 : 8 ≤ N := by omega
          have hlog : (3 : ℝ) ≤ Real.logb 2 (N : ℝ) :=
            (Real.le_logb_iff_rpow_le (by norm_num) hN_pos).mpr (by
              have : (8 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN8
              simpa [show (2 : ℝ) ^ (3 : ℝ) = 8 by norm_num] using this)
          have hpoly : 2 * (N + 1) + 2 * 2 ^ N ≤ N ^ 6 := by
            have h2N : 2 ^ N ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) h15
            have h86 : 8 ^ 6 ≤ N ^ 6 := Nat.pow_le_pow_left hN8 6
            omega
          have hpow6 : ((2 * (N + 1) + 2 * 2 ^ N : ℕ) : ℝ) ≤ (N : ℝ) ^ (6 : ℝ) := by
            exact_mod_cast hpoly
          exact hE_cast.trans (hpow6.trans (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)))
        · have hN16 : 16 ≤ N := by omega
          have hlog : (4 : ℝ) ≤ Real.logb 2 (N : ℝ) :=
            (Real.le_logb_iff_rpow_le (by norm_num) hN_pos).mpr (by
              have : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN16
              simpa [show (2 : ℝ) ^ (4 : ℝ) = 16 by norm_num] using this)
          have hpoly : 2 * (N + 1) + 2 * 2 ^ N ≤ N ^ 8 := by
            by_cases h30 : N ≤ 30
            · have h2N : 2 ^ N ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) h30
              have h168 : 16 ^ 8 ≤ N ^ 8 := Nat.pow_le_pow_left hN16 8
              omega
            · have h31_32 : N = 31 ∨ N = 32 := by omega
              rcases h31_32 with hN | hN <;> rw [hN] <;> norm_num
          have hpow8 : ((2 * (N + 1) + 2 * 2 ^ N : ℕ) : ℝ) ≤ (N : ℝ) ^ (8 : ℝ) := by
            exact_mod_cast hpoly
          exact hE_cast.trans (hpow8.trans (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)))
  have hlog_nonneg : 0 ≤ Real.logb 2 (N : ℝ) := Real.logb_nonneg (by norm_num) hN_ge1
  have hδ_cast : (1 : ℝ) ≤ (δ_max : ℝ) := by exact_mod_cast hδ_max
  have hexp_mono : 2 * Real.logb 2 (N : ℝ) ≤ 2 * (δ_max : ℝ) * Real.logb 2 (N : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hδ_cast (by norm_num : (0 : ℝ) ≤ 2)) hlog_nonneg
    simpa [mul_assoc] using hmul
  have hhull_nonneg : integerHull (packingPolytope A) ⊆ {x | 0 ≤ x} :=
    (integerHull_subset_of_convex (convex_packingPolytope A)).trans fun _ hx ↦ hx.1
  refine ⟨E, hE_size_real.trans (Real.rpow_le_rpow_of_exponent_le hN_ge1 hexp_mono),
    hE_proj ▸ Set.Subset.rfl, hE_proj ▸ hhull_nonneg, fun c δ _ hvalid x hx ↦ ?_⟩
  rw [hE_proj] at hx
  exact hvalid x hx

private lemma large_n_small_rhs_ef {m n : Type*} [Finite m] [Fintype n]
    {A : Matrix m n ℝ} (hA : ∀ i j, 0 ≤ A i j) (hP : packingPolytope A ⊆ Set.Icc 0 1)
    (hN_ge33 : 33 ≤ Fintype.card n) {δ_max : ℕ} (hδ_max : 1 ≤ δ_max) :
    ∃ E : LinearExtendedFormulation n,
      (E.size : ℝ) ≤
        (Fintype.card n : ℝ) ^ (2 * (δ_max : ℝ) * Real.logb 2 (Fintype.card n : ℝ)) ∧
      integerHull (packingPolytope A) ⊆ E.proj ∧
      E.proj ⊆ {x | 0 ≤ x} ∧
      ∀ (c : n → ℤ) (δ : ℝ), δ ≤ (δ_max : ℝ) →
        (∀ y ∈ integerHull (packingPolytope A), (fun j ↦ (c j : ℝ)) ⬝ᵥ y ≤ δ) →
        ∀ x ∈ E.proj, (fun j ↦ (c j : ℝ)) ⬝ᵥ x ≤ δ := by
  let _ := Fintype.ofFinite m
  let M : ℕ := Fintype.card m
  let N : ℕ := Fintype.card n
  let em : m ≃ Fin M := Fintype.equivFin m
  let en : n ≃ Fin N := Fintype.equivFin n
  let A_fin : Matrix (Fin M) (Fin N) ℝ := Matrix.of fun i k ↦ A (em.symm i) (en.symm k)
  have hA_fin : ∀ i k, 0 ≤ A_fin i k := fun i k ↦ hA (em.symm i) (en.symm k)
  have hP_fin : packingPolytope A_fin ⊆ Set.Icc 0 1 := by
    intro y hy
    let x : n → ℝ := fun j ↦ y (en j)
    have hxP : x ∈ packingPolytope A := by
      refine mem_packingPolytope_iff.mpr ⟨fun j ↦ hy.1 (en j), fun i ↦ ?_⟩
      have hmul : (A *ᵥ x) i = (A_fin *ᵥ y) (em i) := by
        simp only [A_fin, x, Matrix.mulVec, dotProduct, Matrix.of_apply, Equiv.symm_apply_apply]
        exact Fintype.sum_equiv en _ _ fun j ↦ by simp
      change (A *ᵥ x) i ≤ 1
      rw [hmul]
      exact hy.2 (em i)
    have hxI := hP hxP
    exact ⟨fun k ↦ by simpa [x] using hxI.1 (en.symm k),
      fun k ↦ by simpa [x] using hxI.2 (en.symm k)⟩
  let ℱ := feasibleSupports A_fin 1
  let T := yannakakisProtocol (Finset.univ : Finset (Fin N)) ℱ δ_max
  have hℱ_ne : ℱ.Nonempty := ⟨∅, by
    have h0 : (fun j : Fin N ↦ if j ∈ (∅ : Finset (Fin N)) then (1 : ℝ) else 0) = 0 := by
      ext; simp
    rw [mem_feasibleSupports_iff, h0]
    exact zero_mem_packingPolytope A_fin⟩
  have hℱ_down : IsDownwardClosedSupports ℱ := isDownwardClosedSupports_feasibleSupports hA_fin 1
  have hT_eval : ∀ (a : AliceInput N) (B : BobInput N),
      B ∈ ℱ → a.2 ≤ δ_max → (∀ Y ∈ ℱ, ∑ j ∈ Y, a.1 j ≤ a.2) →
      T.reachLabel a B = a.2 - ∑ j ∈ B, a.1 j := by
    intro a B hB ha hvalid
    simpa [T] using yannakakisProtocol_eval_eq_slack Finset.univ ℱ δ_max hℱ_ne hℱ_down hB ha
      (by simpa using hvalid)
  obtain ⟨E_fin, -, -, hE_fin_size, hE_fin_hull, hE_fin_nonneg, hE_fin_cuts⟩ :=
    yannakakis_ef_of_commTree hA_fin hP_fin T hT_eval
  let E : LinearExtendedFormulation n := reindexEF en.symm E_fin
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  let bound : ℝ := (N : ℝ) ^ (2 * (δ_max : ℝ) * Real.logb 2 (N : ℝ))
  have hlog5 : (5 : ℝ) ≤ Real.logb 2 (N : ℝ) :=
    (Real.le_logb_iff_rpow_le (by norm_num) hN_pos).mpr (by
      have h32 : (32 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 32 ≤ N)
      simpa [show (2 : ℝ) ^ (5 : ℝ) = 32 by norm_num] using h32)
  have hδ1 : (1 : ℝ) ≤ (δ_max : ℝ) := by exact_mod_cast hδ_max
  have hexp10 : (10 : ℝ) ≤ 2 * (δ_max : ℝ) * Real.logb 2 (N : ℝ) := by nlinarith
  have h8N_le_bound : 8 * (N : ℝ) ≤ bound := by
    have h8_le_N : (8 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 8 ≤ N)
    have hN2_le_N10 : (N : ℝ) ^ (2 : ℝ) ≤ (N : ℝ) ^ (10 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
    have hN10_le : (N : ℝ) ^ (10 : ℝ) ≤ bound :=
      Real.rpow_le_rpow_of_exponent_le hN_ge1 hexp10
    have hmul : 8 * (N : ℝ) ≤ (N : ℝ) * (N : ℝ) := mul_le_mul_of_nonneg_right h8_le_N hN_pos.le
    rw [show (N : ℝ) * (N : ℝ) = (N : ℝ) ^ (2 : ℝ) by
      rw [← sq]; exact (Real.rpow_natCast (N : ℝ) 2).symm] at hmul
    exact hmul.trans (hN2_le_N10.trans hN10_le)
  have hdepth := yannakakisProtocol_depth_add_three_le_logb (Finset.univ : Finset (Fin N)) ℱ
    hδ_max (by simpa using hN_ge33)
  rw [Finset.card_univ, Fintype.card_fin] at hdepth
  have h2pow_eq : (2 : ℝ) ^ (2 * (δ_max : ℝ) * (Real.logb 2 (N : ℝ)) ^ 2) = bound := by
    have hN_eq : (N : ℝ) = (2 : ℝ) ^ Real.logb 2 (N : ℝ) := (Real.rpow_logb (by norm_num)
      (by norm_num) hN_pos).symm
    conv_rhs => dsimp only [bound]; lhs; rw [hN_eq]
    rw [← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  have hpow_depth : (2 : ℝ) ^ ((T.depth + 3 : ℕ) : ℝ) ≤ bound := by
    rw [← h2pow_eq]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    simpa [T] using hdepth
  have h4pow : (4 * 2 ^ T.depth : ℝ) ≤ bound / 2 := by
    have h4eq : (4 * 2 ^ T.depth : ℝ) = (2 : ℝ) ^ ((T.depth + 3 : ℕ) : ℝ) / 2 := by
      rw [Real.rpow_natCast, pow_add]; norm_num; ring
    linarith
  have hE_size_bound : (E.size : ℝ) ≤ bound := by
    rw [reindexEF_size]
    have hcast : (E_fin.size : ℝ) ≤ 4 * (N : ℝ) + 4 * (2 : ℝ) ^ T.depth := by
      exact_mod_cast hE_fin_size
    linarith
  refine ⟨E, hE_size_bound, fun x hx ↦ ?_, fun x hx ↦ ?_, fun c δ hδ hvalid x hx ↦ ?_⟩
  · rw [reindexEF_proj_iff]
    exact hE_fin_hull (by simpa using (reindex_integerHull_iff A em en x).mp hx)
  · rw [reindexEF_proj_iff] at hx
    have hfin := hE_fin_nonneg _ hx
    intro j
    simpa using hfin (en j)
  · rw [reindexEF_proj_iff] at hx
    have hfl_valid : ∀ y ∈ integerHull (packingPolytope A),
        (fun j ↦ (c j : ℝ)) ⬝ᵥ y ≤ (⌊δ⌋ : ℝ) :=
      valid_floor_of_valid_integerHull hP hvalid
    have hδ_fl_le : ⌊δ⌋ ≤ (δ_max : ℤ) := by
      rw [Int.floor_le_iff]; push_cast; linarith
    let c_fin : Fin N → ℤ := fun k ↦ c (en.symm k)
    have hfin_valid : ∀ y_fin ∈ integerHull (packingPolytope A_fin),
        (fun k ↦ (c_fin k : ℝ)) ⬝ᵥ y_fin ≤ (⌊δ⌋ : ℝ) := by
      intro y_fin hy_fin
      let y : n → ℝ := fun j ↦ y_fin (en j)
      have hy_eq : (fun k ↦ y (en.symm k)) = y_fin := funext fun k ↦ by simp [y]
      have hy_hull : y ∈ integerHull (packingPolytope A) :=
        (reindex_integerHull_iff A em en y).mpr (hy_eq ▸ hy_fin)
      have hdot : (fun k ↦ (c_fin k : ℝ)) ⬝ᵥ y_fin = (fun j ↦ (c j : ℝ)) ⬝ᵥ y := by
        have hd := dotProduct_reindex_eq en c y
        rwa [hy_eq] at hd
      exact hdot ▸ hfl_valid y hy_hull
    have hcut := hE_fin_cuts c_fin ⌊δ⌋ hδ_fl_le hfin_valid _ hx
    have hdot_x : (fun k ↦ (c_fin k : ℝ)) ⬝ᵥ (fun k ↦ x (en.symm k)) =
        (fun j ↦ (c j : ℝ)) ⬝ᵥ x := dotProduct_reindex_eq en c x
    rw [hdot_x] at hcut
    exact hcut.trans (Int.floor_le δ)

private lemma exists_small_rhs_ef_unit_of_ne_one {m n : Type*} [Finite m] [Fintype n]
    {A : Matrix m n ℝ} (hA : ∀ i j, 0 ≤ A i j) (hP : packingPolytope A ⊆ Set.Icc 0 1)
    (hN_ne1 : Fintype.card n ≠ 1) {δ_max : ℕ} (hδ_max : 1 ≤ δ_max) :
    ∃ E : LinearExtendedFormulation n,
      (E.size : ℝ) ≤
        (Fintype.card n : ℝ) ^ (2 * (δ_max : ℝ) * Real.logb 2 (Fintype.card n : ℝ)) ∧
      integerHull (packingPolytope A) ⊆ E.proj ∧
      E.proj ⊆ {x | 0 ≤ x} ∧
      ∀ (c : n → ℤ) (δ : ℝ), δ ≤ (δ_max : ℝ) →
        (∀ y ∈ integerHull (packingPolytope A), (fun j ↦ (c j : ℝ)) ⬝ᵥ y ≤ δ) →
        ∀ x ∈ E.proj, (fun j ↦ (c j : ℝ)) ⬝ᵥ x ≤ δ := by
  let _ := Fintype.ofFinite m
  by_cases hN0 : Fintype.card n = 0
  · obtain ⟨E, hproj, _, _, hsize⟩ := ef_integerHull_packingPolytope_of_card_zero hN0 A
    have : IsEmpty n := Fintype.card_eq_zero_iff.mp hN0
    refine ⟨E, ?_, hproj ▸ Set.Subset.rfl, fun _ _ j ↦ IsEmpty.elim this j,
      fun c δ _ hvalid x hx ↦ hvalid x (hproj ▸ hx)⟩
    simp [hsize]
  · by_cases hN2 : Fintype.card n = 2
    · let en : Fin 2 ≃ n := (Fintype.equivFinOfCardEq hN2).symm
      let A2 : Matrix m (Fin 2) ℝ := Matrix.of fun i k ↦ A i (en k)
      have hA2 : ∀ i k, 0 ≤ A2 i k := fun i k ↦ hA i (en k)
      have hP2 : packingPolytope A2 ⊆ Set.Icc 0 1 := by
        intro y hy
        let x : n → ℝ := fun j ↦ y (en.symm j)
        have hxP : x ∈ packingPolytope A := by
          refine mem_packingPolytope_iff.mpr ⟨fun j ↦ hy.1 (en.symm j), fun i ↦ ?_⟩
          have hmul : (A *ᵥ x) i = (A2 *ᵥ y) i := by
            simp only [A2, x, Matrix.mulVec, dotProduct, Matrix.of_apply]
            exact Fintype.sum_equiv en.symm _ _ fun j ↦ by simp
          change (A *ᵥ x) i ≤ 1; rw [hmul]; exact hy.2 i
        have hxI := hP hxP
        exact ⟨fun k ↦ by simpa [x] using hxI.1 (en k), fun k ↦ by simpa [x] using hxI.2 (en k)⟩
      obtain ⟨E2, hE2_proj, _, _, hE2_size⟩ := ef_integerHull_packingPolytope_finTwo A2 hA2 hP2
      let E : LinearExtendedFormulation n := reindexEF en E2
      have hE_proj : E.proj = integerHull (packingPolytope A) := by
        ext x
        rw [reindexEF_proj_iff, hE2_proj]
        have hiff := reindex_integerHull_iff A (Equiv.refl m)
          (Fintype.equivFinOfCardEq hN2) x
        have hcomp : (fun k : Fin 2 ↦ x (en k)) =
            (fun k : Fin 2 ↦ x ((Fintype.equivFinOfCardEq hN2).symm k)) := rfl
        have hA_eq : A2 = Matrix.of fun i k ↦ A ((Equiv.refl m).symm i)
            ((Fintype.equivFinOfCardEq hN2).symm k) := rfl
        rw [hcomp, ← hA_eq] at hiff
        exact hiff.symm
      have hbound : (E.size : ℝ) ≤
          (2 : ℝ) ^ (2 * (δ_max : ℝ) * Real.logb 2 (2 : ℝ)) := by
        rw [Real.logb_self_eq_one (by norm_num), mul_one]
        have hE_le4 : (E.size : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) := by
          rw [reindexEF_size]
          have h4 : (E2.size : ℝ) ≤ 4 := by exact_mod_cast hE2_size
          linarith [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]
        have h2le : (2 : ℝ) ≤ 2 * (δ_max : ℝ) := by
          have h1 : (1 : ℝ) ≤ (δ_max : ℝ) := by exact_mod_cast hδ_max
          linarith
        exact hE_le4.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) h2le)
      have hhull_nonneg : integerHull (packingPolytope A) ⊆ {x | 0 ≤ x} :=
        (integerHull_subset_of_convex (convex_packingPolytope A)).trans fun _ hx ↦ hx.1
      refine ⟨E, by simpa [hN2] using hbound, hE_proj ▸ Set.Subset.rfl, hE_proj ▸ hhull_nonneg,
        fun c δ _ hvalid x hx ↦ hvalid x (hE_proj ▸ hx)⟩
    · by_cases hN32 : Fintype.card n ≤ 32
      · exact small_n_hull_ef_bound hP (by omega) hN32 hδ_max
      · exact large_n_small_rhs_ef hA hP (by omega) hδ_max

/-- **Small-RHS extended formulation (`n ≠ 1`).** For every packing polyhedron
`P = packingPolyhedron A b ⊆ [0, 1]^n` (`A ≥ 0`, `b ≥ 0`), `Fintype.card n ≠ 1`, and `δ_max ≥ 1`,
there exists a linear extended formulation `E` of size at most `n ^ (2 * δ_max * Real.logb 2 n)`
whose projection `E.proj ⊆ {x | 0 ≤ x}` contains `integerHull P` and captures every valid
integer-coefficient cut `c_ℝ ⬝ᵥ x ≤ δ` (`δ ≤ δ_max`). -/
theorem exists_small_rhs_ef_of_ne_one {m n : Type*} [Finite m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} (hA : ∀ i j, 0 ≤ A i j) (hb : 0 ≤ b)
    (hP : packingPolyhedron A b ⊆ Set.Icc 0 1) (hN_ne1 : Fintype.card n ≠ 1)
    {δ_max : ℕ} (hδ_max : 1 ≤ δ_max) :
    ∃ E : LinearExtendedFormulation n,
      (E.size : ℝ) ≤
        (Fintype.card n : ℝ) ^ (2 * (δ_max : ℝ) * Real.logb 2 (Fintype.card n : ℝ)) ∧
      integerHull (packingPolyhedron A b) ⊆ E.proj ∧
      E.proj ⊆ {x | 0 ≤ x} ∧
      ∀ (c : n → ℤ) (δ : ℝ), δ ≤ (δ_max : ℝ) →
        (∀ y ∈ integerHull (packingPolyhedron A b), (fun j ↦ (c j : ℝ)) ⬝ᵥ y ≤ δ) →
        ∀ x ∈ E.proj, (fun j ↦ (c j : ℝ)) ⬝ᵥ x ≤ δ := by
  let A' := normalizePackingMatrix A b
  have hA' : ∀ i j, 0 ≤ A' i j := normalizePackingMatrix_nonneg hA hb
  have hP' : packingPolytope A' ⊆ Set.Icc 0 1 := packingPolytope_normalize_subset_Icc hA hb hP
  have hhull_eq : integerHull (packingPolytope A') = integerHull (packingPolyhedron A b) :=
    integerHull_normalize_eq hA hb hP
  obtain ⟨E, hsize, hhull, hnonneg, hcuts⟩ :=
    exists_small_rhs_ef_unit_of_ne_one hA' hP' hN_ne1 hδ_max
  exact ⟨E, hsize, hhull_eq ▸ hhull, hnonneg, fun c δ hδ hvalid ↦
    hcuts c δ hδ (hhull_eq ▸ hvalid)⟩

/-- **Unconditional small-RHS extended formulation (repaired size bound for all `n`).** For every
packing polyhedron `P = packingPolyhedron A b ⊆ [0, 1]^n` (`A ≥ 0`, `b ≥ 0`) and `δ_max ≥ 1`, there
exists a linear extended formulation `E` of size at most `max 2 (n ^ (2 * δ_max * Real.logb 2 n))`
whose projection `E.proj ⊆ {x | 0 ≤ x}` contains `integerHull P` and captures every valid
integer-coefficient cut `c_ℝ ⬝ᵥ x ≤ δ` (`δ ≤ δ_max`). -/
theorem exists_small_rhs_ef {m n : Type*} [Finite m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} (hA : ∀ i j, 0 ≤ A i j) (hb : 0 ≤ b)
    (hP : packingPolyhedron A b ⊆ Set.Icc 0 1) {δ_max : ℕ} (hδ_max : 1 ≤ δ_max) :
    ∃ E : LinearExtendedFormulation n,
      (E.size : ℝ) ≤
        max 2 ((Fintype.card n : ℝ) ^ (2 * (δ_max : ℝ) * Real.logb 2 (Fintype.card n : ℝ))) ∧
      integerHull (packingPolyhedron A b) ⊆ E.proj ∧
      E.proj ⊆ {x | 0 ≤ x} ∧
      ∀ (c : n → ℤ) (δ : ℝ), δ ≤ (δ_max : ℝ) →
        (∀ y ∈ integerHull (packingPolyhedron A b), (fun j ↦ (c j : ℝ)) ⬝ᵥ y ≤ δ) →
        ∀ x ∈ E.proj, (fun j ↦ (c j : ℝ)) ⬝ᵥ x ≤ δ := by
  let _ := Fintype.ofFinite m
  by_cases hN1 : Fintype.card n = 1
  · let A' := normalizePackingMatrix A b
    have hA' : ∀ i j, 0 ≤ A' i j := normalizePackingMatrix_nonneg hA hb
    have hP' : packingPolytope A' ⊆ Set.Icc 0 1 := packingPolytope_normalize_subset_Icc hA hb hP
    have hhull_eq : integerHull (packingPolytope A') = integerHull (packingPolyhedron A b) :=
      integerHull_normalize_eq hA hb hP
    let en : Fin 1 ≃ n := (Fintype.equivFinOfCardEq hN1).symm
    let A1 : Matrix m (Fin 1) ℝ := Matrix.of fun i k ↦ A' i (en k)
    have hA1 : ∀ i k, 0 ≤ A1 i k := fun i k ↦ hA' i (en k)
    obtain ⟨E1, hE1_proj, _, _, hE1_size⟩ := ef_integerHull_packingPolytope_finOne A1 hA1
    let E : LinearExtendedFormulation n := reindexEF en E1
    have hE_proj : E.proj = integerHull (packingPolyhedron A b) := by
      rw [← hhull_eq]
      ext x
      rw [reindexEF_proj_iff, hE1_proj]
      have hiff := reindex_integerHull_iff A' (Equiv.refl m) (Fintype.equivFinOfCardEq hN1) x
      have hcomp : (fun k : Fin 1 ↦ x (en k)) =
          (fun k : Fin 1 ↦ x ((Fintype.equivFinOfCardEq hN1).symm k)) := rfl
      have hA_eq : A1 = Matrix.of fun i k ↦ A' ((Equiv.refl m).symm i)
          ((Fintype.equivFinOfCardEq hN1).symm k) := rfl
      rw [hcomp, ← hA_eq] at hiff
      exact hiff.symm
    have hE_size : (E.size : ℝ) ≤ 2 := by
      rw [reindexEF_size, hE1_size]; norm_num
    have hhull_nonneg : integerHull (packingPolyhedron A b) ⊆ {x | 0 ≤ x} :=
      (integerHull_subset_of_convex (convex_packingPolyhedron A b)).trans fun _ hx ↦ hx.1
    exact ⟨E, hE_size.trans (le_max_left _ _), hE_proj ▸ Set.Subset.rfl, hE_proj ▸ hhull_nonneg,
      fun c δ _ hvalid x hx ↦ hvalid x (hE_proj ▸ hx)⟩
  · obtain ⟨E, hsize, hhull, hnonneg, hcuts⟩ :=
      exists_small_rhs_ef_of_ne_one hA hb hP hN1 hδ_max
    exact ⟨E, hsize.trans (le_max_right _ _), hhull, hnonneg, hcuts⟩

/-- **Refutation of the literal `n = 1` size bound.** For
`P = {x : Fin 1 → ℝ | 0 ≤ x ∧ 1 *ᵥ x ≤ 1} = [0, 1]` and any `δ_max ≥ 1`, every linear extended
formulation containing `integerHull P` and valid for all integer cuts with `δ ≤ δ_max` must
have `E.size ≥ 2`, refuting `E.size ≤ 1 ^ (2 * δ_max * Real.logb 2 1) = 1`. -/
theorem not_exists_small_rhs_ef_of_card_one {δ_max : ℕ} (hδ_max : 1 ≤ δ_max) :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let b : Fin 1 → ℝ := 1
    (∀ i j, 0 ≤ A i j) ∧ (0 ≤ b) ∧ packingPolyhedron A b ⊆ Set.Icc 0 1 ∧
      ¬ ∃ E : LinearExtendedFormulation (Fin 1),
        (E.size : ℝ) ≤
          (Fintype.card (Fin 1) : ℝ) ^
            (2 * (δ_max : ℝ) * Real.logb 2 (Fintype.card (Fin 1) : ℝ)) ∧
        integerHull (packingPolyhedron A b) ⊆ E.proj ∧
        ∀ (c : Fin 1 → ℤ) (δ : ℝ), δ ≤ (δ_max : ℝ) →
          (∀ y ∈ integerHull (packingPolyhedron A b), (fun j ↦ (c j : ℝ)) ⬝ᵥ y ≤ δ) →
          ∀ x ∈ E.proj, (fun j ↦ (c j : ℝ)) ⬝ᵥ x ≤ δ := by
  dsimp only
  let A : Matrix (Fin 1) (Fin 1) ℝ := 1
  let b : Fin 1 → ℝ := 1
  have hA : ∀ i j, 0 ≤ A i j := fun i j ↦ by
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp [A]
  have hb : 0 ≤ b := fun _ ↦ zero_le_one
  have hP : packingPolyhedron A b ⊆ Set.Icc 0 1 := fun x hx ↦
    ⟨hx.1, fun j ↦ by rw [Subsingleton.elim j 0]; simpa [A, b] using hx.2 0⟩
  refine ⟨hA, hb, hP, ?_⟩
  rintro ⟨E, hsize, hhull, hcuts⟩
  have hbound1 : E.size ≤ 1 := by
    have hreal1 : (E.size : ℝ) ≤ 1 := by simpa using hsize
    exact_mod_cast hreal1
  have h0_mem : (0 : Fin 1 → ℝ) ∈ E.proj :=
    hhull (inter_intPoints_subset_integerHull _ ⟨zero_mem_packingPolyhedron hb, zero_mem_intPoints⟩)
  have h1_mem : (1 : Fin 1 → ℝ) ∈ E.proj :=
    hhull (inter_intPoints_subset_integerHull _
      ⟨⟨fun _ ↦ zero_le_one, fun i ↦ by rw [Subsingleton.elim i 0]; simp⟩,
       mem_intPoints_iff.mpr fun _ ↦ ⟨1, by simp⟩⟩)
  have hcut_lb : ∀ x ∈ E.proj, 0 ≤ x 0 := fun x hx ↦ by
    have hvalid0 : ∀ y ∈ integerHull (packingPolyhedron A b),
        (fun _ : Fin 1 ↦ ((-1 : ℤ) : ℝ)) ⬝ᵥ y ≤ (0 : ℝ) := fun y hy ↦ by
      have hy0 : 0 ≤ y 0 :=
        (hP (integerHull_subset_of_convex (convex_packingPolyhedron A b) hy)).1 0
      simpa [dotProduct] using hy0
    have hx0 := hcuts (fun _ ↦ -1) 0 (Nat.cast_nonneg _) hvalid0 x hx
    simp only [dotProduct, Finset.univ_unique, Fin.default_eq_zero, Int.cast_neg, Int.cast_one,
      neg_mul, one_mul, Finset.sum_singleton] at hx0
    linarith
  have hcut_ub : ∀ x ∈ E.proj, x 0 ≤ 1 := fun x hx ↦ by
    have hvalid1 : ∀ y ∈ integerHull (packingPolyhedron A b),
        (fun _ : Fin 1 ↦ ((1 : ℤ) : ℝ)) ⬝ᵥ y ≤ (1 : ℝ) := fun y hy ↦ by
      have hy1 := (hP (integerHull_subset_of_convex (convex_packingPolyhedron A b) hy)).2 0
      simpa [dotProduct] using hy1
    have hx1 := hcuts (fun _ ↦ 1) 1 (by exact_mod_cast hδ_max) hvalid1 x hx
    simpa [dotProduct] using hx1
  have hIneq_pos : 0 < E.numIneqs := by
    by_contra h0
    have h0' : E.numIneqs = 0 := Nat.eq_zero_of_not_pos h0
    have hneg_mem : (fun _ : Fin 1 ↦ (-1 : ℝ)) ∈ E.proj :=
      ⟨0, fun r ↦ Fin.elim0 (h0' ▸ r)⟩
    have hle := hcut_lb _ hneg_mem
    norm_num at hle
  have hVars0 : E.numVars = 0 := by
    rw [LinearExtendedFormulation.size_def] at hbound1; omega
  have hIneqs1 : E.numIneqs = 1 := by
    rw [LinearExtendedFormulation.size_def] at hbound1; omega
  let r0 : Fin E.numIneqs := ⟨0, hIneq_pos⟩
  let a : ℝ := E.C r0 0
  let rhs : ℝ := E.d r0
  have hD0 : ∀ y : Fin E.numVars → ℝ, E.D *ᵥ y = 0 := fun y ↦ by
    ext r; simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    exact Finset.sum_eq_zero fun k _ ↦ Fin.elim0 (hVars0 ▸ k)
  have h0_sat : 0 ≤ rhs := by
    obtain ⟨y, hy⟩ := h0_mem
    have hrow := hy r0
    rw [Pi.add_apply, Matrix.mulVec_zero, hD0 y, Pi.zero_apply, add_zero] at hrow
    simpa [rhs] using hrow
  have h1_sat : a ≤ rhs := by
    obtain ⟨y, hy⟩ := h1_mem
    have hrow := hy r0
    rw [Pi.add_apply, hD0 y, Pi.zero_apply, add_zero] at hrow
    simpa [a, rhs, Matrix.mulVec, dotProduct] using hrow
  by_cases ha0 : 0 ≤ a
  · have hm_mem : (fun _ : Fin 1 ↦ (-1 : ℝ)) ∈ E.proj := by
      refine ⟨fun k ↦ Fin.elim0 (hVars0 ▸ k), fun r ↦ ?_⟩
      have hr : r = r0 := Fin.ext (by omega)
      subst hr
      rw [Pi.add_apply, hD0 _, Pi.zero_apply, add_zero]
      have hval : (E.C *ᵥ fun _ : Fin 1 ↦ (-1 : ℝ)) r0 = -a := by
        simp [a, Matrix.mulVec, dotProduct]
      rw [hval]
      linarith
    have := hcut_lb _ hm_mem
    norm_num at this
  · have h2_mem : (fun _ : Fin 1 ↦ (2 : ℝ)) ∈ E.proj := by
      refine ⟨fun k ↦ Fin.elim0 (hVars0 ▸ k), fun r ↦ ?_⟩
      have hr : r = r0 := Fin.ext (by omega)
      subst hr
      rw [Pi.add_apply, hD0 _, Pi.zero_apply, add_zero]
      have hval : (E.C *ᵥ fun _ : Fin 1 ↦ (2 : ℝ)) r0 = 2 * a := by
        simp [a, Matrix.mulVec, dotProduct]; ring
      rw [hval]
      linarith [le_of_not_ge ha0, h1_sat]
    have := hcut_ub _ h2_mem
    norm_num at this

end SmallRhsLemmas

/-! ### Depth-independent Gomory closure approximation -/

section MainTheorem2

/-- **Depth-independent Gomory closure approximation.** Let `A : Matrix m n ℝ` be nonnegative with
`packingPolytope A ⊆ [0, 1]^n`, and let `0 < ε < 1 / 2`. Then there exists a linear extended
formulation `E` of size at most `m + n ^ ((2 / ε) * Real.logb 2 n)` whose projection `E.proj` is
a convex relaxation of `integerHull (packingPolytope A)` contained in `packingPolytope A` that
gives a `(1 + ε) ^ t`-approximation of `iteratedCGClosure t (packingPolytope A)` simultaneously
for every `t : ℕ`. -/
theorem exists_depth_indep_cgClosure_approx_ef {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} (hA : ∀ i j, 0 ≤ A i j) (hP : packingPolytope A ⊆ Set.Icc 0 1)
    {ε : ℝ} (hε : 0 < ε) (hε_lt : ε < 1 / 2) :
    ∃ E : LinearExtendedFormulation n,
      (E.size : ℝ) ≤
        (Fintype.card m : ℝ) +
          (Fintype.card n : ℝ) ^ ((2 / ε) * Real.logb 2 (Fintype.card n : ℝ)) ∧
      Convex ℝ E.proj ∧
      E.proj ⊆ packingPolytope A ∧
      integerHull (packingPolytope A) ⊆ E.proj ∧
      ∀ t : ℕ, E.proj ⊆ (1 + ε) ^ t • iteratedCGClosure t (packingPolytope A) := by
  have h1e_pos : 0 < 1 + ε := by linarith
  have hP_nonneg : packingPolytope A ⊆ {x | 0 ≤ x} := fun _ hx ↦ hx.1
  have hP_down : IsDownwardMonotone (packingPolytope A) := isDownwardMonotone_packingPolytope hA
  by_cases hN1 : Fintype.card n = 1
  · have : Nonempty n := Fintype.card_pos_iff.mp (by omega)
    have : Nonempty m := nonempty_row_of_packingPolytope_subset_Icc hP
    have hM1 : 1 ≤ Fintype.card m := Fintype.card_pos
    let en : Fin 1 ≃ n := (Fintype.equivFinOfCardEq hN1).symm
    let A1 : Matrix m (Fin 1) ℝ := Matrix.of fun i k ↦ A i (en k)
    have hA1 : ∀ i k, 0 ≤ A1 i k := fun i k ↦ hA i (en k)
    obtain ⟨E1, hE1_proj, _, _, hE1_size⟩ := ef_integerHull_packingPolytope_finOne A1 hA1
    let E : LinearExtendedFormulation n := reindexEF en E1
    have hE_proj : E.proj = integerHull (packingPolytope A) := by
      ext x
      rw [reindexEF_proj_iff, hE1_proj]
      have hiff := reindex_integerHull_iff A (Equiv.refl m) (Fintype.equivFinOfCardEq hN1) x
      have hcomp : (fun k : Fin 1 ↦ x (en k)) =
          (fun k : Fin 1 ↦ x ((Fintype.equivFinOfCardEq hN1).symm k)) := rfl
      have hA_eq : A1 = Matrix.of fun i k ↦ A ((Equiv.refl m).symm i)
          ((Fintype.equivFinOfCardEq hN1).symm k) := rfl
      rw [hcomp, ← hA_eq] at hiff
      exact hiff.symm
    have hE_size : (E.size : ℝ) ≤ (Fintype.card m : ℝ) +
        (Fintype.card n : ℝ) ^ ((2 / ε) * Real.logb 2 (Fintype.card n : ℝ)) := by
      rw [reindexEF_size, hE1_size, hN1]
      have hM_real : (1 : ℝ) ≤ (Fintype.card m : ℝ) := by exact_mod_cast hM1
      simp only [Nat.cast_one, Real.logb_one, mul_zero, Real.rpow_zero]
      push_cast
      linarith
    refine ⟨E, hE_size, E.convex_proj,
      hE_proj ▸ integerHull_subset_of_convex (convex_packingPolytope A),
      hE_proj ▸ Set.Subset.rfl, fun t x hx ↦ ?_⟩
    rw [hE_proj] at hx
    have hpow_ge1 : (1 : ℝ) ≤ (1 + ε) ^ t := one_le_pow₀ (by linarith)
    have hpow_pos : 0 < (1 + ε) ^ t := pow_pos h1e_pos t
    have hxt : x ∈ iteratedCGClosure t (packingPolytope A) :=
      integerHull_subset_iteratedCGClosure t (convex_packingPolytope A) hx
    have hxt0 : 0 ≤ x := (iteratedCGClosure_subset hxt).1
    have hdown := isDownwardMonotone_iteratedCGClosure hP_nonneg hP_down t
    have hinv_le : ((1 + ε) ^ t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpow_ge1
    have hscaled : ((1 + ε) ^ t)⁻¹ • x ∈ iteratedCGClosure t (packingPolytope A) :=
      hdown hxt (fun j ↦ mul_nonneg (inv_nonneg.mpr hpow_pos.le) (hxt0 j))
        fun j ↦ (mul_le_mul_of_nonneg_right hinv_le (hxt0 j)).trans_eq (one_mul _)
    exact ⟨((1 + ε) ^ t)⁻¹ • x, hscaled, smul_inv_smul₀ hpow_pos.ne' x⟩
  · let δ_max : ℕ := ⌊1 / ε⌋₊
    have h2_lt_inv : (2 : ℝ) < 1 / ε := by
      rw [lt_div_iff₀ hε]
      linarith
    have hδ_ge2 : 2 ≤ δ_max := (Nat.le_floor_iff (by positivity)).mpr h2_lt_inv.le
    have hδ_le : (δ_max : ℝ) ≤ 1 / ε := Nat.floor_le (by positivity)
    obtain ⟨E_R, hR_size, hR_hull, hR_nonneg, hR_cuts⟩ :=
      exists_small_rhs_ef_of_ne_one hA (fun _ ↦ zero_le_one) hP hN1 (by omega : 1 ≤ δ_max)
    let em : m ≃ Fin (Fintype.card m) := Fintype.equivFin m
    let A_row : Matrix (Fin (Fintype.card m)) n ℝ := Matrix.of fun i j ↦ A (em.symm i) j
    let E_A : LinearExtendedFormulation n :=
      LinearExtendedFormulation.ofHalfspaces (Fintype.card m) A_row 1
    let E : LinearExtendedFormulation n := E_A.inter E_R
    have hEA_proj : E_A.proj = {x : n → ℝ | A *ᵥ x ≤ 1} := by
      rw [LinearExtendedFormulation.ofHalfspaces_proj]
      ext x
      rw [Matrix.mem_halfspacePolyhedron_iff, Set.mem_ofPred_eq]
      constructor
      · intro h i
        have hi := h (em i)
        simpa [A_row, Matrix.mulVec, dotProduct] using hi
      · intro h r
        simpa [A_row, Matrix.mulVec, dotProduct] using h (em.symm r)
    have hE_proj : E.proj = packingPolytope A ∩ E_R.proj := by
      rw [LinearExtendedFormulation.inter_proj, hEA_proj]
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_packingPolytope_iff]
      exact ⟨fun ⟨hAx, hxR⟩ ↦ ⟨⟨hR_nonneg hxR, hAx⟩, hxR⟩,
        fun ⟨⟨_, hAx⟩, hxR⟩ ↦ ⟨hAx, hxR⟩⟩
    have hE_size : (E.size : ℝ) ≤ (Fintype.card m : ℝ) +
        (Fintype.card n : ℝ) ^ ((2 / ε) * Real.logb 2 (Fintype.card n : ℝ)) := by
      rw [LinearExtendedFormulation.inter_size, LinearExtendedFormulation.ofHalfspaces_size,
        Nat.cast_add]
      have hR_bound : (E_R.size : ℝ) ≤
          (Fintype.card n : ℝ) ^ ((2 / ε) * Real.logb 2 (Fintype.card n : ℝ)) := by
        refine hR_size.trans ?_
        by_cases hN0 : Fintype.card n = 0
        · simp [hN0]
        · have hN2 : 2 ≤ Fintype.card n := by omega
          have hN_ge1 : (1 : ℝ) ≤ (Fintype.card n : ℝ) := by
            exact_mod_cast (by omega : 1 ≤ Fintype.card n)
          have hlog0 : 0 ≤ Real.logb 2 (Fintype.card n : ℝ) := Real.logb_nonneg (by norm_num) hN_ge1
          have hexp : 2 * (δ_max : ℝ) * Real.logb 2 (Fintype.card n : ℝ) ≤
              (2 / ε) * Real.logb 2 (Fintype.card n : ℝ) := by
            have h2d : 2 * (δ_max : ℝ) ≤ 2 / ε := by
              calc
                2 * (δ_max : ℝ) ≤ 2 * (1 / ε) := by gcongr
                _ = 2 / ε := by ring
            exact mul_le_mul_of_nonneg_right h2d hlog0
          exact Real.rpow_le_rpow_of_exponent_le hN_ge1 hexp
      linarith
    have hhull_sub : integerHull (packingPolytope A) ⊆ E.proj := by
      rw [hE_proj]
      exact Set.subset_inter (integerHull_subset_of_convex (convex_packingPolytope A)) hR_hull
    refine ⟨E, hE_size, E.convex_proj, hE_proj ▸ Set.inter_subset_left, hhull_sub, fun t ↦ ?_⟩
    induction t with
    | zero =>
      rw [pow_zero, one_smul, iteratedCGClosure_zero, hE_proj]
      exact Set.inter_subset_left
    | succ t ih =>
      refine subset_smul_iteratedCGClosure_of_small_rhs hA hε (by omega : 1 ≤ t + 1)
        (by simpa using ih) fun c δ _ hvalid hsmall x hx ↦ ?_
      have h0_mem : (0 : n → ℝ) ∈ iteratedCGClosure (t + 1) (packingPolytope A) :=
        integerHull_subset_iteratedCGClosure (t + 1) (convex_packingPolytope A)
          (inter_intPoints_subset_integerHull _ ⟨zero_mem_packingPolytope A, zero_mem_intPoints⟩)
      have hfl0_real : (0 : ℝ) ≤ (⌊δ⌋ : ℝ) := by simpa using hvalid 0 h0_mem
      have hfl0 : (0 : ℤ) ≤ ⌊δ⌋ := by exact_mod_cast hfl0_real
      let k : ℕ := ⌊δ⌋.toNat
      have hk_cast : (k : ℝ) = (⌊δ⌋ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hfl0
      have hk_le_δmax : k ≤ δ_max :=
        (Nat.le_floor_iff (by positivity)).mpr (hk_cast.symm ▸ hsmall.le)
      have hfl_le_δmax : (⌊δ⌋ : ℝ) ≤ (δ_max : ℝ) := by
        rw [← hk_cast]; exact_mod_cast hk_le_δmax
      have hvalid_hull : ∀ y ∈ integerHull (packingPolytope A),
          (fun j ↦ (c j : ℝ)) ⬝ᵥ y ≤ (⌊δ⌋ : ℝ) := fun y hy ↦
        hvalid y (integerHull_subset_iteratedCGClosure (t + 1) (convex_packingPolytope A) hy)
      have hxR : x ∈ E_R.proj := (hE_proj ▸ hx).2
      have hcut_x := hR_cuts c (⌊δ⌋ : ℝ) hfl_le_δmax hvalid_hull x hxR
      have hpow_ge1 : 1 ≤ (1 + ε) ^ (t + 1) := one_le_pow₀ (by linarith)
      calc
        (fun j ↦ (c j : ℝ)) ⬝ᵥ x ≤ (⌊δ⌋ : ℝ) := hcut_x
        _ = 1 * (⌊δ⌋ : ℝ) := (one_mul _).symm
        _ ≤ (1 + ε) ^ (t + 1) * (⌊δ⌋ : ℝ) := mul_le_mul_of_nonneg_right hpow_ge1 hfl0_real

end MainTheorem2

end Papers.arxiv_2607_09222
