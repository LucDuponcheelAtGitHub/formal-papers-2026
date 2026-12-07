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

public import Papers.arxiv_2607_09222.Defs

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Downward and Upward Monotone Chvátal–Gomory Closures and Row Neighborhoods

Downward and upward monotonicity of packing and covering closures, row-neighborhood exactness
predicates, and explicit binomial prefix-sum bounds in finite-dimensional coordinate spaces
`n → ℝ`:

- **Downward and upward monotonicity and Chvátal–Gomory closures**:
  `IsDownwardMonotone` and `IsUpwardMonotone`, Fulkerson's hereditary binary convex-hull lemma
  (`isDownwardMonotone_convexHull_of_hereditary_binary`), positive-part normal reduction
  (`valid_posPart_of_isDownwardMonotone`), nonnegative normal characterization and preservation of
  downward monotonicity across `elemCGClosure` and `iteratedCGClosure`, and nonpositive normal
  restriction, covering ceiling characterization (`mem_elemCGClosure_iff_covering`), and
  preservation of upward monotonicity across `elemCGClosure` and `iteratedCGClosure`.
- **Row neighborhoods, `r`-neighborhood exactness, and binomial prefix-sum bounds**:
  `rowNeighborhood`, `tupleNeighborhood`, `IsNeighborhoodExact`, neighborhood support-sum bounds on
  packing polytopes, and explicit exponential-series bounds `sum_choose_le_three_mul_pow` and
  `sum_choose_mul_two_pow_le_seven_mul_pow`.

## Main declarations

- `Papers.«arxiv-2607.09222».IsDownwardMonotone`, `Papers.«arxiv-2607.09222».IsUpwardMonotone`,
  `Papers.«arxiv-2607.09222».isDownwardMonotone_convexHull_of_hereditary_binary`,
  `Papers.«arxiv-2607.09222».isDownwardMonotone_integerHull_packingPolyhedron`,
  `Papers.«arxiv-2607.09222».valid_posPart_of_isDownwardMonotone`,
  `Papers.«arxiv-2607.09222».mem_elemCGClosure_iff_nonneg_int`,
  `Papers.«arxiv-2607.09222».isDownwardMonotone_elemCGClosure`,
  `Papers.«arxiv-2607.09222».isDownwardMonotone_iteratedCGClosure`,
  `Papers.«arxiv-2607.09222».nonpos_of_valid_of_isUpwardMonotone`,
  `Papers.«arxiv-2607.09222».isUpwardMonotone_elemCGClosure`,
  `Papers.«arxiv-2607.09222».isUpwardMonotone_iteratedCGClosure`,
  `Papers.«arxiv-2607.09222».mem_elemCGClosure_iff_covering`
- `Papers.«arxiv-2607.09222».rowNeighborhood`, `Papers.«arxiv-2607.09222».tupleNeighborhood`,
  `Papers.«arxiv-2607.09222».mul_sum_indicator_tupleNeighborhood_le`,
  `Papers.«arxiv-2607.09222».IsNeighborhoodExact`,
  `Papers.«arxiv-2607.09222».isNeighborhoodExact_integerHull_packingPolytope`,
  `Papers.«arxiv-2607.09222».sum_choose_le_three_mul_pow`,
  `Papers.«arxiv-2607.09222».sum_choose_mul_two_pow_le_seven_mul_pow`

## Source correspondence

Formalizes monotonicity and row-neighborhood infrastructure from
`main/` (`arXiv:2607.09222v1`):

- Downward and upward monotonicity of integer hulls and Chvátal–Gomory closures
  (`main/overview.tex`, lines 101–104; `main/averaging_lemma.tex`, lines 5–22,
  Lemma 6; `main/appendix.tex`, lines 14–30, Lemma 12):
  `IsDownwardMonotone`, `isDownwardMonotone_convexHull_of_hereditary_binary`,
  `isDownwardMonotone_integerHull_packingPolyhedron`, `valid_posPart_of_isDownwardMonotone`,
  `mem_elemCGClosure_iff_nonneg_int`, `isDownwardMonotone_elemCGClosure`,
  `isDownwardMonotone_iteratedCGClosure`, `IsUpwardMonotone`, `isUpwardMonotone_elemCGClosure`,
  `isUpwardMonotone_iteratedCGClosure`, `mem_elemCGClosure_iff_covering`.
- Row neighborhoods, `r`-neighborhood exactness, and binomial prefix-sum counting bounds
  (`main/r_neighborhood_exact_relaxations.tex`, lines 62–135,
  Lemma 4 and Lemma 5;
  `main/extended_formulations_small_rhs.tex`, lines 12–63, Lemma 11):
  `rowNeighborhood`, `tupleNeighborhood`, `mul_sum_indicator_tupleNeighborhood_le`,
  `IsNeighborhoodExact`, `sum_choose_le_three_mul_pow`,
  `sum_choose_mul_two_pow_le_seven_mul_pow`.
-/

public section

namespace Papers.arxiv_2607_09222

open scoped Matrix Pointwise

/-! ### Downward and upward monotonicity and Chvátal–Gomory closures -/

section Monotonicity

/-- A subset `S : Set (n → ℝ)` is **downward monotone** (of anti-blocking type on the nonnegative
orthant) if `x ∈ S` and `0 ≤ y ≤ x` imply `y ∈ S`. -/
@[expose]
def IsDownwardMonotone {n : Type*} (S : Set (n → ℝ)) : Prop :=
  ∀ ⦃x y : n → ℝ⦄, x ∈ S → 0 ≤ y → y ≤ x → y ∈ S

/-- Definitional equality for `IsDownwardMonotone`. -/
lemma isDownwardMonotone_def {n : Type*} (S : Set (n → ℝ)) :
    IsDownwardMonotone S ↔ ∀ ⦃x y : n → ℝ⦄, x ∈ S → 0 ≤ y → y ≤ x → y ∈ S := Iff.rfl

/-- Characterization of `IsDownwardMonotone S` by closure under `0 ≤ y ≤ x`. -/
@[grind =]
lemma isDownwardMonotone_iff {n : Type*} {S : Set (n → ℝ)} :
    IsDownwardMonotone S ↔ ∀ ⦃x y : n → ℝ⦄, x ∈ S → 0 ≤ y → y ≤ x → y ∈ S := Iff.rfl

/-- Any downward-monotone set containing a nonnegative point contains the origin. -/
lemma IsDownwardMonotone.zero_mem {n : Type*} {S : Set (n → ℝ)} (hS : IsDownwardMonotone S)
    {x : n → ℝ} (hx : x ∈ S) (hx0 : 0 ≤ x) : (0 : n → ℝ) ∈ S :=
  hS hx le_rfl hx0

/-- Binary intersection preserves `IsDownwardMonotone`. -/
lemma IsDownwardMonotone.inter {n : Type*} {S T : Set (n → ℝ)}
    (hS : IsDownwardMonotone S) (hT : IsDownwardMonotone T) : IsDownwardMonotone (S ∩ T) :=
  fun _ _ hx hy0 hyx ↦ ⟨hS hx.1 hy0 hyx, hT hx.2 hy0 hyx⟩

/-- Nonnegative scalar dilation preserves `IsDownwardMonotone`. -/
lemma IsDownwardMonotone.smul {n : Type*} {S : Set (n → ℝ)} (hS : IsDownwardMonotone S)
    {c : ℝ} (hc : 0 ≤ c) : IsDownwardMonotone (c • S) := by
  rintro _ y ⟨x, hx, rfl⟩ hy0 hyx
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp only [zero_smul] at hyx
    have hy_eq : y = 0 := le_antisymm hyx hy0
    refine ⟨x, hx, ?_⟩
    dsimp only
    rw [zero_smul, hy_eq]
  · refine ⟨c⁻¹ • y, hS hx (fun j ↦ mul_nonneg (inv_nonneg.mpr hc) (hy0 j)) fun j ↦ ?_,
      smul_inv_smul₀ hc_pos.ne' y⟩
    calc
      c⁻¹ * y j ≤ c⁻¹ * (c * x j) := mul_le_mul_of_nonneg_left (hyx j) (inv_nonneg.mpr hc)
      _ = x j := inv_mul_cancel_left₀ hc_pos.ne' (x j)

/-- For a matrix `A` with nonnegative entries, `packingPolyhedron A b` is downward monotone. -/
theorem isDownwardMonotone_packingPolyhedron {m n : Type*} [Fintype n] {A : Matrix m n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (b : m → ℝ) : IsDownwardMonotone (packingPolyhedron A b) :=
  fun _ _ hx hy0 hyx ↦ ⟨hy0, fun i ↦
    (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hyx j) (hA i j)).trans (hx.2 i)⟩

/-- For a matrix `A` with nonnegative entries, `packingPolytope A` is downward monotone. -/
theorem isDownwardMonotone_packingPolytope {m n : Type*} [Fintype n] {A : Matrix m n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) : IsDownwardMonotone (packingPolytope A) :=
  isDownwardMonotone_packingPolyhedron hA 1

/-- Single-vertex coordinatewise interpolation step for Fulkerson's anti-blocking convex-hull
lemma: if `V₀ ⊆ binaryPoints n` is hereditary under `≤` on binary points, then `[0, v]` is
contained in `convexHull ℝ V₀` for every `v ∈ V₀`. -/
private lemma mem_convexHull_of_le_hereditary_binary {n : Type*} [Finite n] {V₀ : Set (n → ℝ)}
    (hV₀ : V₀ ⊆ binaryPoints n)
    (hhered : ∀ ⦃v w : n → ℝ⦄, v ∈ V₀ → w ∈ binaryPoints n → w ≤ v → w ∈ V₀)
    {v y : n → ℝ} (hv : v ∈ V₀) (hy0 : 0 ≤ y) (hyv : y ≤ v) :
    y ∈ convexHull ℝ V₀ := by
  classical
  let _ := Fintype.ofFinite n
  suffices hind : ∀ (s : Finset n) (z : n → ℝ), 0 ≤ z → z ≤ v →
      (∀ j, j ∉ s → z j = 0 ∨ z j = 1) → z ∈ convexHull ℝ V₀ from
    hind Finset.univ y hy0 hyv fun j hj ↦ False.elim (hj (Finset.mem_univ j))
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro z _ hzv hz_bin
    exact subset_convexHull ℝ V₀ (hhered hv (fun j ↦ hz_bin j (Finset.notMem_empty j)) hzv)
  | insert j₀ s _ ih =>
    intro z hz0 hzv hz_bin
    rcases hV₀ hv j₀ with hvj0 | hvj1
    · have hzj0 : z j₀ = 0 := le_antisymm ((hzv j₀).trans_eq hvj0) (hz0 j₀)
      refine ih z hz0 hzv fun j hj ↦ ?_
      by_cases hjj₀ : j = j₀
      · exact Or.inl (hjj₀ ▸ hzj0)
      · exact hz_bin j fun hm ↦ (Finset.mem_insert.mp hm).elim hjj₀ hj
    · have hupd (b : ℝ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hbbin : b = 0 ∨ b = 1) :
          Function.update z j₀ b ∈ convexHull ℝ V₀ := by
        refine ih (Function.update z j₀ b) (fun j ↦ ?_) (fun j ↦ ?_) (fun j hj ↦ ?_)
        · by_cases h : j = j₀
          · subst h; simpa using hb0
          · rw [Function.update_of_ne h]; exact hz0 j
        · by_cases h : j = j₀
          · subst h; simpa [hvj1] using hb1
          · rw [Function.update_of_ne h]; exact hzv j
        · by_cases h : j = j₀
          · subst h; simpa using hbbin
          · rw [Function.update_of_ne h]
            exact hz_bin j fun hm ↦ (Finset.mem_insert.mp hm).elim h hj
      have hcomb : (1 - z j₀) • Function.update z j₀ 0 + z j₀ • Function.update z j₀ 1 = z := by
        ext j
        by_cases h : j = j₀
        · subst h; simp
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.update_of_ne h]; ring
      rw [← hcomb]
      exact (convex_convexHull ℝ V₀)
        (hupd 0 le_rfl zero_le_one (Or.inl rfl))
        (hupd 1 zero_le_one le_rfl (Or.inr rfl))
        (sub_nonneg.mpr ((hzv j₀).trans_eq hvj1)) (hz0 j₀) (sub_add_cancel 1 (z j₀))

/-- **Fulkerson anti-blocking convex-hull lemma.** For a finite index type `n`, if a set of binary
vectors `V₀ ⊆ binaryPoints n` is downward hereditary among binary points (`v ∈ V₀`, `w ∈ {0, 1}^n`,
and `w ≤ v` imply `w ∈ V₀`), then `convexHull ℝ V₀` is downward monotone. -/
theorem isDownwardMonotone_convexHull_of_hereditary_binary {n : Type*} [Finite n]
    {V₀ : Set (n → ℝ)} (hV₀ : V₀ ⊆ binaryPoints n)
    (hhered : ∀ ⦃v w : n → ℝ⦄, v ∈ V₀ → w ∈ binaryPoints n → w ≤ v → w ∈ V₀) :
    IsDownwardMonotone (convexHull ℝ V₀) := by
  classical
  intro x y hx hy0 hyx
  obtain ⟨ι, _, w, z, hw0, hw_sum, hzV, hcomb⟩ := mem_convexHull_iff_exists_fintype.mp hx
  let y_part : ι → n → ℝ := fun k j ↦ if x j = 0 then 0 else (y j / x j) * z k j
  have hy_part_mem (k : ι) : y_part k ∈ convexHull ℝ V₀ := by
    have hzk0 : 0 ≤ z k := (binaryPoints_subset_Icc_zero_one (hV₀ (hzV k))).1
    refine mem_convexHull_of_le_hereditary_binary hV₀ hhered (hzV k) (fun j ↦ ?_) (fun j ↦ ?_)
    · dsimp [y_part]
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (div_nonneg (hy0 j) ((hy0 j).trans (hyx j))) (hzk0 j)
    · dsimp [y_part]
      split_ifs with hxj
      · exact hzk0 j
      · have hxj_pos : 0 < x j := lt_of_le_of_ne ((hy0 j).trans (hyx j)) (Ne.symm hxj)
        exact (mul_le_mul_of_nonneg_right ((div_le_one hxj_pos).mpr (hyx j)) (hzk0 j)).trans_eq
          (one_mul _)
  have hsum_eq : ∑ k : ι, w k • y_part k = y := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, y_part]
    by_cases hxj : x j = 0
    · have hyj : y j = 0 := le_antisymm ((hyx j).trans_eq hxj) (hy0 j)
      simp [hxj, hyj]
    · have hite (k : ι) : (if x j = 0 then 0 else y j / x j * z k j) = y j / x j * z k j := by
        split_ifs; rfl
      simp only [hite]
      have hxj_sum : ∑ k : ι, w k * z k j = x j := by
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hcomb j
      have hfactor : ∑ k : ι, w k * (y j / x j * z k j) =
          (y j / x j) * ∑ k : ι, w k * z k j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hfactor, hxj_sum, div_mul_cancel₀ _ hxj]
  rw [← hsum_eq]
  exact (convex_convexHull ℝ V₀).sum_mem (fun k _ ↦ hw0 k) hw_sum (fun k _ ↦ hy_part_mem k)

/-- For any downward-monotone set `S` in finite dimension, `convexHull ℝ (S ∩ binaryPoints n)` is
downward monotone. -/
theorem isDownwardMonotone_convexHull_inter_binaryPoints {n : Type*} [Finite n] {S : Set (n → ℝ)}
    (hS : IsDownwardMonotone S) :
    IsDownwardMonotone (convexHull ℝ (S ∩ binaryPoints n)) :=
  isDownwardMonotone_convexHull_of_hereditary_binary Set.inter_subset_right
    fun _ _ hv hw hwv ↦ ⟨hS hv.1 (binaryPoints_subset_Icc_zero_one hw).1 hwv, hw⟩

/-- For any downward-monotone subset `S ⊆ [0, 1]^n` in finite dimension, `integerHull S` is
downward monotone. -/
theorem isDownwardMonotone_integerHull_of_subset_Icc {n : Type*} [Finite n] {S : Set (n → ℝ)}
    (hS : IsDownwardMonotone S) (hIcc : S ⊆ Set.Icc 0 1) : IsDownwardMonotone (integerHull S) := by
  rw [integerHull_eq_convexHull_inter_binaryPoints_of_subset_Icc hIcc]
  exact isDownwardMonotone_convexHull_inter_binaryPoints hS

/-- If `A` has nonnegative entries and `packingPolyhedron A b ⊆ [0, 1]^n`, then
`integerHull (packingPolyhedron A b)` is downward monotone. -/
theorem isDownwardMonotone_integerHull_packingPolyhedron {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hb : packingPolyhedron A b ⊆ Set.Icc 0 1) :
    IsDownwardMonotone (integerHull (packingPolyhedron A b)) :=
  isDownwardMonotone_integerHull_of_subset_Icc (isDownwardMonotone_packingPolyhedron hA b) hb

/-- If `A` has nonnegative entries and `packingPolytope A ⊆ [0, 1]^n`, then
`integerHull (packingPolytope A)` is downward monotone. -/
theorem isDownwardMonotone_integerHull_packingPolytope {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} (hA : ∀ i j, 0 ≤ A i j) (hP : packingPolytope A ⊆ Set.Icc 0 1) :
    IsDownwardMonotone (integerHull (packingPolytope A)) :=
  isDownwardMonotone_integerHull_packingPolyhedron hA hP

/-- On a downward-monotone subset `S ⊆ {x | 0 ≤ x}`, replacing an integer normal `c : n → ℤ` of a
valid linear inequality `c_ℝ ⬝ᵥ y ≤ β` by its coordinatewise positive part `c⁺ j = max (c j) 0`
yields a nonnegative integer normal whose inequality with right-hand side `β` remains valid. -/
theorem valid_posPart_of_isDownwardMonotone {n : Type*} [Fintype n] {S : Set (n → ℝ)}
    (hS_nonneg : S ⊆ {x | 0 ≤ x}) (hS : IsDownwardMonotone S) {c : n → ℤ} {β : ℝ}
    (hvalid : ∀ y ∈ S, (fun j ↦ (c j : ℝ)) ⬝ᵥ y ≤ β) :
    (0 ≤ fun j ↦ max (c j) 0) ∧
      ∀ y ∈ S, (fun j ↦ ((max (c j) 0 : ℤ) : ℝ)) ⬝ᵥ y ≤ β := by
  refine ⟨fun j ↦ le_max_right (c j) 0, fun y hy ↦ ?_⟩
  have hy0 : 0 ≤ y := hS_nonneg hy
  let y' : n → ℝ := fun j ↦ if 0 ≤ c j then y j else 0
  have hy'_mem : y' ∈ S := hS hy
    (fun j ↦ by dsimp [y']; split_ifs; exacts [hy0 j, le_rfl])
    (fun j ↦ by dsimp [y']; split_ifs; exacts [le_rfl, hy0 j])
  have hdot_eq : (fun j ↦ ((max (c j) 0 : ℤ) : ℝ)) ⬝ᵥ y = (fun j ↦ (c j : ℝ)) ⬝ᵥ y' := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [y']; split_ifs with hcj
    · rw [max_eq_left hcj]
    · rw [max_eq_right (le_of_not_ge hcj)]; simp
  exact hdot_eq ▸ hvalid y' hy'_mem

/-- On a downward-monotone subset `S ⊆ {x | 0 ≤ x}`, membership in `elemCGClosure S` is completely
determined by nonnegative integer normals `0 ≤ c`. -/
theorem mem_elemCGClosure_iff_nonneg_int {n : Type*} [Fintype n] {S : Set (n → ℝ)}
    (hS_nonneg : S ⊆ {x | 0 ≤ x}) (hS : IsDownwardMonotone S) {x : n → ℝ} :
    x ∈ elemCGClosure S ↔
      x ∈ S ∧ ∀ (c : n → ℤ) (β : ℝ), 0 ≤ c →
        (∀ y ∈ S, (fun j ↦ (c j : ℝ)) ⬝ᵥ y ≤ β) →
        (fun j ↦ (c j : ℝ)) ⬝ᵥ x ≤ (⌊β⌋ : ℝ) := by
  rw [mem_elemCGClosure_iff]
  refine and_congr_right fun hxS ↦ ⟨fun h c β _ hvalid ↦ h c β hvalid, fun h c β hvalid ↦ ?_⟩
  obtain ⟨hc_pos_nonneg, hc_pos_valid⟩ := valid_posPart_of_isDownwardMonotone hS_nonneg hS hvalid
  have hx0 : 0 ≤ x := hS_nonneg hxS
  have hle_pos : (fun j ↦ (c j : ℝ)) ⬝ᵥ x ≤ (fun j ↦ ((max (c j) 0 : ℤ) : ℝ)) ⬝ᵥ x :=
    Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_right (Int.cast_le.mpr (le_max_left (c j) 0)) (hx0 j)
  exact hle_pos.trans (h (fun j ↦ max (c j) 0) β hc_pos_nonneg hc_pos_valid)

/-- If `S ⊆ {x | 0 ≤ x}` is downward monotone, then `elemCGClosure S` is downward monotone. -/
theorem isDownwardMonotone_elemCGClosure {n : Type*} [Fintype n] {S : Set (n → ℝ)}
    (hS_nonneg : S ⊆ {x | 0 ≤ x}) (hS : IsDownwardMonotone S) :
    IsDownwardMonotone (elemCGClosure S) := by
  intro x y hx hy0 hyx
  rcases (mem_elemCGClosure_iff_nonneg_int hS_nonneg hS).mp hx with ⟨hxS, hcuts⟩
  refine (mem_elemCGClosure_iff_nonneg_int hS_nonneg hS).mpr
    ⟨hS hxS hy0 hyx, fun c β hc0 hvalid ↦ ?_⟩
  have hle : (fun j ↦ (c j : ℝ)) ⬝ᵥ y ≤ (fun j ↦ (c j : ℝ)) ⬝ᵥ x :=
    Finset.sum_le_sum fun j _ ↦ by
      have hcj : (0 : ℝ) ≤ (c j : ℝ) := by exact_mod_cast (hc0 j : (0 : ℤ) ≤ c j)
      exact mul_le_mul_of_nonneg_left (hyx j) hcj
  exact hle.trans (hcuts c β hc0 hvalid)

/-- If `S ⊆ {x | 0 ≤ x}` is downward monotone, then every iterated Chvátal–Gomory closure
`iteratedCGClosure t S` (`t : ℕ`) is downward monotone. -/
theorem isDownwardMonotone_iteratedCGClosure {n : Type*} [Fintype n] {S : Set (n → ℝ)}
    (hS_nonneg : S ⊆ {x | 0 ≤ x}) (hS : IsDownwardMonotone S) (t : ℕ) :
    IsDownwardMonotone (iteratedCGClosure t S) := by
  induction t with
  | zero => rw [iteratedCGClosure_zero]; exact hS
  | succ t ih =>
    rw [iteratedCGClosure_succ']
    exact isDownwardMonotone_elemCGClosure (iteratedCGClosure_subset.trans hS_nonneg) ih

/-- A subset `S : Set (n → ℝ)` is **upward monotone** (of blocking type) if `x ∈ S` and `x ≤ y`
imply `y ∈ S`. -/
@[expose]
def IsUpwardMonotone {n : Type*} (S : Set (n → ℝ)) : Prop :=
  ∀ ⦃x y : n → ℝ⦄, x ∈ S → x ≤ y → y ∈ S

/-- Definitional equality for `IsUpwardMonotone`. -/
lemma isUpwardMonotone_def {n : Type*} (S : Set (n → ℝ)) :
    IsUpwardMonotone S ↔ ∀ ⦃x y : n → ℝ⦄, x ∈ S → x ≤ y → y ∈ S := Iff.rfl

/-- Characterization of `IsUpwardMonotone S` by closure under `x ≤ y`. -/
@[grind =]
lemma isUpwardMonotone_iff {n : Type*} {S : Set (n → ℝ)} :
    IsUpwardMonotone S ↔ ∀ ⦃x y : n → ℝ⦄, x ∈ S → x ≤ y → y ∈ S := Iff.rfl

/-- Binary intersection preserves `IsUpwardMonotone`. -/
lemma IsUpwardMonotone.inter {n : Type*} {S T : Set (n → ℝ)}
    (hS : IsUpwardMonotone S) (hT : IsUpwardMonotone T) : IsUpwardMonotone (S ∩ T) :=
  fun _ _ hx hxy ↦ ⟨hS hx.1 hxy, hT hx.2 hxy⟩

/-- Strictly positive scalar dilation preserves `IsUpwardMonotone`. -/
lemma IsUpwardMonotone.smul {n : Type*} {S : Set (n → ℝ)} (hS : IsUpwardMonotone S)
    {c : ℝ} (hc : 0 < c) : IsUpwardMonotone (c • S) := by
  rintro _ y ⟨x, hx, rfl⟩ hxy
  refine ⟨c⁻¹ • y, hS hx fun j ↦ ?_, smul_inv_smul₀ hc.ne' y⟩
  calc
    x j = c⁻¹ * (c * x j) := (inv_mul_cancel_left₀ hc.ne' (x j)).symm
    _ ≤ c⁻¹ * y j := mul_le_mul_of_nonneg_left (hxy j) (inv_nonneg.mpr hc.le)

/-- For a matrix `A` with nonnegative entries, `coveringPolyhedron A b` is upward monotone. -/
theorem isUpwardMonotone_coveringPolyhedron {m n : Type*} [Fintype n] {A : Matrix m n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (b : m → ℝ) : IsUpwardMonotone (coveringPolyhedron A b) :=
  fun _ _ hx hxy ↦ ⟨hx.1.trans hxy, fun i ↦ (hx.2 i).trans
    (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hxy j) (hA i j))⟩

/-- Every integer normal `d : n → ℤ` bounded above on a nonempty upward-monotone set `S` is
coordinatewise nonpositive (`d ≤ 0`). -/
theorem nonpos_of_valid_of_isUpwardMonotone {n : Type*} [Fintype n] {S : Set (n → ℝ)}
    (hS : IsUpwardMonotone S) (hne : S.Nonempty) {d : n → ℤ} {β : ℝ}
    (hvalid : ∀ y ∈ S, (fun j ↦ (d j : ℝ)) ⬝ᵥ y ≤ β) : d ≤ 0 := by
  classical
  obtain ⟨y₀, hy₀⟩ := hne
  intro j
  by_contra hpos; push Not at hpos
  have hdj_ge : (1 : ℝ) ≤ (d j : ℝ) := by exact_mod_cast hpos
  let M : ℝ := max (β - (fun k ↦ (d k : ℝ)) ⬝ᵥ y₀ + 1) 0
  have hM0 : 0 ≤ M := le_max_right _ 0
  let y : n → ℝ := fun k ↦ if k = j then y₀ k + M else y₀ k
  have hy_mem : y ∈ S := hS hy₀ fun k ↦ by dsimp [y]; split_ifs <;> linarith
  have hdot : (fun k ↦ (d k : ℝ)) ⬝ᵥ y = (fun k ↦ (d k : ℝ)) ⬝ᵥ y₀ + (d j : ℝ) * M := by
    simp only [dotProduct, y]
    have hsplit (k : n) : (d k : ℝ) * (if k = j then y₀ k + M else y₀ k) =
        (d k : ℝ) * y₀ k + if k = j then (d k : ℝ) * M else 0 := by split_ifs <;> ring
    simp [hsplit, Finset.sum_add_distrib]
  have hM_lb : β - (fun k ↦ (d k : ℝ)) ⬝ᵥ y₀ + 1 ≤ M := le_max_left _ 0
  have hprod_lb : M ≤ (d j : ℝ) * M := by nlinarith
  linarith [hvalid y hy_mem]

/-- If `S` is upward monotone, then `elemCGClosure S` is upward monotone. -/
theorem isUpwardMonotone_elemCGClosure {n : Type*} [Fintype n] {S : Set (n → ℝ)}
    (hS : IsUpwardMonotone S) : IsUpwardMonotone (elemCGClosure S) := by
  intro x y hx hxy
  rcases mem_elemCGClosure_iff.mp hx with ⟨hxS, hcuts⟩
  refine mem_elemCGClosure_iff.mpr ⟨hS hxS hxy, fun d β hvalid ↦ ?_⟩
  have hd_nonpos : d ≤ 0 := nonpos_of_valid_of_isUpwardMonotone hS ⟨x, hxS⟩ hvalid
  have hle : (fun j ↦ (d j : ℝ)) ⬝ᵥ y ≤ (fun j ↦ (d j : ℝ)) ⬝ᵥ x :=
    Finset.sum_le_sum fun j _ ↦ by
      have hdj : d j ≤ 0 := hd_nonpos j
      exact mul_le_mul_of_nonpos_left (hxy j) (Int.cast_nonpos.mpr hdj)
  exact hle.trans (hcuts d β hvalid)

/-- If `S` is upward monotone, then every iterated Chvátal–Gomory closure `iteratedCGClosure t S`
(`t : ℕ`) is upward monotone. -/
theorem isUpwardMonotone_iteratedCGClosure {n : Type*} [Fintype n] {S : Set (n → ℝ)}
    (hS : IsUpwardMonotone S) (t : ℕ) : IsUpwardMonotone (iteratedCGClosure t S) := by
  induction t with
  | zero => rw [iteratedCGClosure_zero]; exact hS
  | succ t ih => rw [iteratedCGClosure_succ']; exact isUpwardMonotone_elemCGClosure ih

/-- **Covering ceiling characterization of `elemCGClosure`.** On an upward-monotone set `S`,
`x ∈ elemCGClosure S` holds if and only if `x ∈ S` and every valid nonnegative integer covering
inequality `δ ≤ c_ℝ ⬝ᵥ y` (`0 ≤ c`) rounds up to `⌈δ⌉ ≤ c_ℝ ⬝ᵥ x`. -/
theorem mem_elemCGClosure_iff_covering {n : Type*} [Fintype n] {S : Set (n → ℝ)}
    (hS : IsUpwardMonotone S) {x : n → ℝ} :
    x ∈ elemCGClosure S ↔
      x ∈ S ∧ ∀ (c : n → ℤ) (δ : ℝ), 0 ≤ c →
        (∀ y ∈ S, δ ≤ (fun j ↦ (c j : ℝ)) ⬝ᵥ y) →
        (⌈δ⌉ : ℝ) ≤ (fun j ↦ (c j : ℝ)) ⬝ᵥ x := by
  rw [mem_elemCGClosure_iff]
  refine and_congr_right fun hxS ↦ ⟨fun hcg c δ _ hvalid ↦ ?_, fun hcov d β hvalid ↦ ?_⟩
  · have hneg_dot (z : n → ℝ) :
        (fun j ↦ ((-c) j : ℝ)) ⬝ᵥ z = -((fun j ↦ (c j : ℝ)) ⬝ᵥ z) := by
      have hcast : (fun j ↦ ((-c) j : ℝ)) = -(fun j ↦ (c j : ℝ)) := by ext j; simp
      rw [hcast, neg_dotProduct]
    have hcut := hcg (-c) (-δ) fun y hy ↦ (hneg_dot y).trans_le (neg_le_neg (hvalid y hy))
    rw [hneg_dot x, Int.floor_neg, Int.cast_neg] at hcut
    exact neg_le_neg_iff.mp hcut
  · have hd_nonpos : d ≤ 0 := nonpos_of_valid_of_isUpwardMonotone hS ⟨x, hxS⟩ hvalid
    let c : n → ℤ := -d
    have hc_nonneg : 0 ≤ c := fun j ↦ neg_nonneg.mpr (hd_nonpos j)
    have hc_dot (z : n → ℝ) :
        (fun j ↦ (c j : ℝ)) ⬝ᵥ z = -((fun j ↦ (d j : ℝ)) ⬝ᵥ z) := by
      have hcast : (fun j ↦ (c j : ℝ)) = -(fun j ↦ (d j : ℝ)) := by ext j; simp [c]
      rw [hcast, neg_dotProduct]
    have hcut := hcov c (-β) hc_nonneg fun y hy ↦
      (neg_le_neg (hvalid y hy)).trans_eq (hc_dot y).symm
    rw [hc_dot x, Int.ceil_neg, Int.cast_neg] at hcut
    exact neg_le_neg_iff.mp hcut

end Monotonicity

/-! ### Row neighborhoods, `r`-neighborhood exactness, and binomial prefix-sum bounds -/

section NeighborhoodsAndBinomialBounds

/-- The threshold `τ` **row neighborhood** $N(i) = \{j \in n \mid A_{i j} \ge \tau\}$ of row
`i : m` in `A : Matrix m n ℝ`. -/
@[expose]
def rowNeighborhood {m n : Type*} (A : Matrix m n ℝ) (τ : ℝ) (i : m) : Set n :=
  {j | τ ≤ A i j}

/-- Definitional equality for `rowNeighborhood`. -/
lemma rowNeighborhood_def {m n : Type*} (A : Matrix m n ℝ) (τ : ℝ) (i : m) :
    rowNeighborhood A τ i = {j | τ ≤ A i j} := rfl

/-- Column `j` belongs to `rowNeighborhood A τ i` if and only if `τ ≤ A i j`. -/
@[simp, grind =]
lemma mem_rowNeighborhood_iff {m n : Type*} {A : Matrix m n ℝ} {τ : ℝ} {i : m} {j : n} :
    j ∈ rowNeighborhood A τ i ↔ τ ≤ A i j := Iff.rfl

/-- The **tuple neighborhood** $N(T) = \bigcup_{k=1}^r N(T_k)$ of an `r`-tuple of row indices
`T : Fin r → m`. -/
@[expose]
def tupleNeighborhood {m n : Type*} (A : Matrix m n ℝ) (τ : ℝ) {r : ℕ} (T : Fin r → m) : Set n :=
  ⋃ k : Fin r, rowNeighborhood A τ (T k)

/-- Definitional equality for `tupleNeighborhood`. -/
lemma tupleNeighborhood_def {m n : Type*} (A : Matrix m n ℝ) (τ : ℝ) {r : ℕ} (T : Fin r → m) :
    tupleNeighborhood A τ T = ⋃ k : Fin r, rowNeighborhood A τ (T k) := rfl

/-- Column `j` belongs to `tupleNeighborhood A τ T` if and only if `τ ≤ A (T k) j` for some
`k : Fin r`. -/
@[simp, grind =]
lemma mem_tupleNeighborhood_iff {m n : Type*} {A : Matrix m n ℝ} {τ : ℝ} {r : ℕ} {T : Fin r → m}
    {j : n} :
    j ∈ tupleNeighborhood A τ T ↔ ∃ k : Fin r, τ ≤ A (T k) j := by
  simp [tupleNeighborhood]

/-- For any matrix `A` with nonnegative entries, any `r`-tuple `T : Fin r → m`, and any feasible
point `y ∈ packingPolytope A`, the coordinate sum of `y` over `tupleNeighborhood A τ T` scaled by
`τ` is at most `r`. -/
theorem mul_sum_indicator_tupleNeighborhood_le {m n : Type*} [Fintype n] {A : Matrix m n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {τ : ℝ} {r : ℕ} (T : Fin r → m) {y : n → ℝ}
    (hy : y ∈ packingPolytope A) :
    τ * (∑ j : n, Set.indicator (tupleNeighborhood A τ T) y j) ≤ (r : ℝ) := by
  rcases hy with ⟨hy0, hAy⟩
  rw [Finset.mul_sum]
  have hpointwise (j : n) :
      τ * Set.indicator (tupleNeighborhood A τ T) y j ≤ ∑ k : Fin r, A (T k) j * y j := by
    by_cases hj : j ∈ tupleNeighborhood A τ T
    · rw [Set.indicator_of_mem hj]
      obtain ⟨k₀, hk₀⟩ := mem_tupleNeighborhood_iff.mp hj
      exact (mul_le_mul_of_nonneg_right hk₀ (hy0 j)).trans
        (Finset.single_le_sum (fun k _ ↦ mul_nonneg (hA (T k) j) (hy0 j)) (Finset.mem_univ k₀))
    · rw [Set.indicator_of_notMem hj, mul_zero]
      exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hA (T k) j) (hy0 j)
  calc
    ∑ j : n, τ * Set.indicator (tupleNeighborhood A τ T) y j
      ≤ ∑ j : n, ∑ k : Fin r, A (T k) j * y j := Finset.sum_le_sum fun j _ ↦ hpointwise j
    _ = ∑ k : Fin r, (A *ᵥ y) (T k) := by rw [Finset.sum_comm]; rfl
    _ ≤ ∑ _ : Fin r, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ hAy (T k)
    _ = (r : ℝ) := by simp

/-- A set `Q : Set (n → ℝ)` is **`r`-neighborhood-exact** for `(A, τ)` if for every nonnegative
objective `0 ≤ c` and bound `0 ≤ δ` valid on `integerHull (packingPolytope A)` and every `r`-tuple
`T : Fin r → m`, the weakened inequality $\sum_{j \in N(T)} c_j x_j \le \delta$ is valid on `Q`. -/
@[expose]
def IsNeighborhoodExact {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (τ : ℝ) (r : ℕ)
    (Q : Set (n → ℝ)) : Prop :=
  ∀ (c : n → ℝ) (δ : ℝ), 0 ≤ c → 0 ≤ δ →
    (∀ y ∈ integerHull (packingPolytope A), c ⬝ᵥ y ≤ δ) →
    ∀ T : Fin r → m, ∀ x ∈ Q,
      (∑ j : n, Set.indicator (tupleNeighborhood A τ T) (fun j ↦ c j * x j) j) ≤ δ

/-- Definitional equality for `IsNeighborhoodExact`. -/
lemma isNeighborhoodExact_def {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (τ : ℝ) (r : ℕ)
    (Q : Set (n → ℝ)) :
    IsNeighborhoodExact A τ r Q ↔
      ∀ (c : n → ℝ) (δ : ℝ), 0 ≤ c → 0 ≤ δ →
        (∀ y ∈ integerHull (packingPolytope A), c ⬝ᵥ y ≤ δ) →
        ∀ T : Fin r → m, ∀ x ∈ Q,
          (∑ j : n, Set.indicator (tupleNeighborhood A τ T) (fun j ↦ c j * x j) j) ≤ δ := Iff.rfl

/-- Characterization of `IsNeighborhoodExact A τ r Q`. -/
@[grind =]
lemma isNeighborhoodExact_iff {m n : Type*} [Fintype n] {A : Matrix m n ℝ} {τ : ℝ} {r : ℕ}
    {Q : Set (n → ℝ)} :
    IsNeighborhoodExact A τ r Q ↔
      ∀ (c : n → ℝ) (δ : ℝ), 0 ≤ c → 0 ≤ δ →
        (∀ y ∈ integerHull (packingPolytope A), c ⬝ᵥ y ≤ δ) →
        ∀ T : Fin r → m, ∀ x ∈ Q,
          (∑ j : n, Set.indicator (tupleNeighborhood A τ T) (fun j ↦ c j * x j) j) ≤ δ := Iff.rfl

/-- Any subset of an `r`-neighborhood-exact set is `r`-neighborhood-exact. -/
lemma IsNeighborhoodExact.subset {m n : Type*} [Fintype n] {A : Matrix m n ℝ} {τ : ℝ} {r : ℕ}
    {Q₁ Q₂ : Set (n → ℝ)} (hQ₂ : IsNeighborhoodExact A τ r Q₂) (hsub : Q₁ ⊆ Q₂) :
    IsNeighborhoodExact A τ r Q₁ :=
  fun c δ hc hδ hvalid T x hx ↦ hQ₂ c δ hc hδ hvalid T x (hsub hx)

/-- `integerHull (packingPolytope A)` is unconditionally `r`-neighborhood-exact for every threshold
`τ : ℝ` and tuple length `r : ℕ`. -/
theorem isNeighborhoodExact_integerHull_packingPolytope {m n : Type*} [Fintype n]
    (A : Matrix m n ℝ) (τ : ℝ) (r : ℕ) :
    IsNeighborhoodExact A τ r (integerHull (packingPolytope A)) := by
  intro c δ hc _ hvalid T x hx
  have hx0 : 0 ≤ x := (integerHull_subset_of_convex (convex_packingPolytope A) hx).1
  have hle : (∑ j : n, Set.indicator (tupleNeighborhood A τ T) (fun j ↦ c j * x j) j) ≤ c ⬝ᵥ x := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hj : j ∈ tupleNeighborhood A τ T
    · simp [hj]
    · simp only [Set.indicator_of_notMem hj]; exact mul_nonneg (hc j) (hx0 j)
  exact hle.trans (hvalid x hx)

/-- Upper bound `n.choose s ≤ n ^ s / s!` cast to `ℝ`. -/
private lemma cast_choose_le_pow_div_factorial (n s : ℕ) :
    (n.choose s : ℝ) ≤ (n : ℝ) ^ s / (s.factorial : ℝ) := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos s))]
  have hnat : n.choose s * s.factorial ≤ n ^ s := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow n s
  exact_mod_cast hnat

/-- **Binomial prefix-sum bound.** For every `n ≥ 1` and `k : ℕ`, the number of subsets of an
`n`-element set of size at most `k` satisfies $\sum_{s=0}^k \binom{n}{s} \le 3 n^k$. -/
theorem sum_choose_le_three_mul_pow {n k : ℕ} (hn : 1 ≤ n) :
    (∑ s ∈ Finset.range (k + 1), n.choose s) ≤ 3 * n ^ k := by
  suffices hreal : ((∑ s ∈ Finset.range (k + 1), n.choose s : ℕ) : ℝ) ≤ ((3 * n ^ k : ℕ) : ℝ) from
    Nat.cast_le.mp hreal
  push_cast
  have hn_pos : (0 : ℝ) ≤ (n : ℝ) ^ k := pow_nonneg (Nat.cast_nonneg n) k
  have hterm (s : ℕ) (hs : s ∈ Finset.range (k + 1)) :
      (n.choose s : ℝ) ≤ (n : ℝ) ^ k * ((1 : ℝ) ^ s / (s.factorial : ℝ)) := by
    have hpow : (n : ℝ) ^ s ≤ (n : ℝ) ^ k := by
      exact_mod_cast Nat.pow_le_pow_right hn (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))
    calc
      (n.choose s : ℝ) ≤ (n : ℝ) ^ s / (s.factorial : ℝ) := cast_choose_le_pow_div_factorial n s
      _ ≤ (n : ℝ) ^ k / (s.factorial : ℝ) :=
          div_le_div_of_nonneg_right hpow (Nat.cast_nonneg _)
      _ = (n : ℝ) ^ k * ((1 : ℝ) ^ s / (s.factorial : ℝ)) := by simp [div_eq_mul_inv]
  have hexp_sum : ∑ s ∈ Finset.range (k + 1), (1 : ℝ) ^ s / (s.factorial : ℝ) ≤ Real.exp 1 :=
    Real.sum_le_exp_of_nonneg zero_le_one (k + 1)
  have hexp_lt : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  calc
    ∑ s ∈ Finset.range (k + 1), (n.choose s : ℝ)
      ≤ ∑ s ∈ Finset.range (k + 1), (n : ℝ) ^ k * ((1 : ℝ) ^ s / (s.factorial : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = (n : ℝ) ^ k * ∑ s ∈ Finset.range (k + 1), (1 : ℝ) ^ s / (s.factorial : ℝ) := by
        rw [← Finset.mul_sum]
    _ ≤ (n : ℝ) ^ k * Real.exp 1 := mul_le_mul_of_nonneg_left hexp_sum hn_pos
    _ ≤ (n : ℝ) ^ k * 3 := mul_le_mul_of_nonneg_left hexp_lt hn_pos
    _ = 3 * (n : ℝ) ^ k := mul_comm _ _

/-- **Weighted binomial prefix-sum bound.** For every `n ≥ 1` and `d : ℕ`,
$\sum_{s=1}^d \binom{n}{s} 2^s \le 7 n^d$. -/
theorem sum_choose_mul_two_pow_le_seven_mul_pow {n d : ℕ} (hn : 1 ≤ n) :
    (∑ s ∈ Finset.Icc 1 d, n.choose s * 2 ^ s) ≤ 7 * n ^ d := by
  suffices hreal :
      ((∑ s ∈ Finset.Icc 1 d, n.choose s * 2 ^ s : ℕ) : ℝ) ≤ ((7 * n ^ d : ℕ) : ℝ) from
    Nat.cast_le.mp hreal
  push_cast
  have hn_pos : (0 : ℝ) ≤ (n : ℝ) ^ d := pow_nonneg (Nat.cast_nonneg n) d
  have hterm (s : ℕ) (hs : s ∈ Finset.Icc 1 d) :
      (n.choose s : ℝ) * (2 : ℝ) ^ s ≤ (n : ℝ) ^ d * ((2 : ℝ) ^ s / (s.factorial : ℝ)) := by
    have hpow : (n : ℝ) ^ s ≤ (n : ℝ) ^ d := by
      exact_mod_cast Nat.pow_le_pow_right hn (Finset.mem_Icc.mp hs).2
    calc
      (n.choose s : ℝ) * (2 : ℝ) ^ s
        ≤ ((n : ℝ) ^ s / (s.factorial : ℝ)) * (2 : ℝ) ^ s :=
          mul_le_mul_of_nonneg_right (cast_choose_le_pow_div_factorial n s) (by positivity)
      _ ≤ ((n : ℝ) ^ d / (s.factorial : ℝ)) * (2 : ℝ) ^ s :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hpow (Nat.cast_nonneg _))
            (by positivity)
      _ = (n : ℝ) ^ d * ((2 : ℝ) ^ s / (s.factorial : ℝ)) := by ring
  have hrange : Finset.range (d + 1) = insert 0 (Finset.Icc 1 d) := by
    ext s; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have hexp2_full : ∑ s ∈ Finset.range (d + 1), (2 : ℝ) ^ s / (s.factorial : ℝ) ≤ Real.exp 2 :=
    Real.sum_le_exp_of_nonneg (by norm_num) (d + 1)
  rw [hrange, Finset.sum_insert (by simp : (0 : ℕ) ∉ Finset.Icc 1 d)] at hexp2_full
  have hzero_term : (2 : ℝ) ^ 0 / ((0 : ℕ).factorial : ℝ) = 1 := by norm_num
  rw [hzero_term] at hexp2_full
  have hexp2_lt : Real.exp 2 - 1 ≤ 7 := by
    have hadd : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have he0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
    have he1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    nlinarith
  have hexp_tail : ∑ s ∈ Finset.Icc 1 d, (2 : ℝ) ^ s / (s.factorial : ℝ) ≤ 7 := by linarith
  calc
    ∑ s ∈ Finset.Icc 1 d, (n.choose s : ℝ) * (2 : ℝ) ^ s
      ≤ ∑ s ∈ Finset.Icc 1 d, (n : ℝ) ^ d * ((2 : ℝ) ^ s / (s.factorial : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = (n : ℝ) ^ d * ∑ s ∈ Finset.Icc 1 d, (2 : ℝ) ^ s / (s.factorial : ℝ) := by
        rw [← Finset.mul_sum]
    _ ≤ (n : ℝ) ^ d * 7 := mul_le_mul_of_nonneg_left hexp_tail hn_pos
    _ = 7 * (n : ℝ) ^ d := mul_comm _ _

end NeighborhoodsAndBinomialBounds

end Papers.arxiv_2607_09222
