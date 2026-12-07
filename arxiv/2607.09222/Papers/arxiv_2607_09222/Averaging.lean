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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2607_09222.MonotoneClosures

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Data.ZMod.Basic

/-!
# Neighborhood-Exact Equivalence, Inductive Approximation, and Probabilistic Row Averaging

This module formalizes the geometric characterizations of `r`-neighborhood-exact relaxations, the
inductive small-right-hand-side reduction for iterated Chvátal–Gomory closures of packing and
covering polyhedra, the probabilistic row-averaging lemma, the rank-`1` binary packing closure
approximation, and the multiplicative approximation-factor reparameterization:

- **Equivalent characterizations of `r`-neighborhood-exact relaxations**:
  downward monotonicity of the local binary convex hull on `tupleNeighborhood A τ T`
  (`isDownwardMonotone_convexHull_tupleNeighborhood`), equivalence between `IsNeighborhoodExact`,
  validity of nonnegative inequalities supported in `tupleNeighborhood A τ T`
  (`isNeighborhoodExact_iff_forall_support_subset`), and membership of the zero-extended or
  subtype-restricted coordinate projection in the local binary convex hull
  (`isNeighborhoodExact_iff_indicator_mem_convexHull`,
  `isNeighborhoodExact_iff_restrict_mem_convexHull`, `isNeighborhoodExact_tfae`).
- **Inductive small-RHS framework for packing closures**:
  `subset_smul_iteratedCGClosure_of_isDownwardMonotone_of_small_rhs` and
  `subset_smul_iteratedCGClosure_of_small_rhs`, reducing `(1 + ε)^t`-approximation of
  `iteratedCGClosure t (packingPolytope A)` to cuts with `⌊δ⌋ < 1 / ε`.
- **Probabilistic row-averaging lemma**:
  `valid_approx_cut_of_row_distribution` and `valid_pow_approx_cut_of_row_distribution`, showing
  that independent `r`-tuple sampling from a simplex row distribution covering `supp(c)` with
  probability at least `γ > 0` yields `(1 + ε)`- and `(1 + ε)^t`-approximate validity on any
  `r`-neighborhood-exact relaxation.
- **Rank-`1` binary packing Chvátal–Gomory approximation**:
  `subset_one_add_smul_elemCGClosure_of_binary`, proving from affine Farkas duality and row
  averaging that for any binary matrix `A`, tuple length `r = ⌈(1 + ε) / ε * Real.log (1 + 1 / ε)⌉₊`
  yields `Q ⊆ (1 + ε) • elemCGClosure (packingPolytope A)`, together with a sharpness witness on a
  `13 × 13` circulant binary matrix (`not_forall_subset_one_add_smul_elemCGClosure_of_unshifted_r`).
- **Approximation-factor reparameterization and covering closure induction**:
  `one_add_rpow_inv_sub_one_pow_eq`, `approx_factor_reparam`, `approx_factor_reparam_of_lt_half`,
  `smul_subset_iteratedCGClosure_covering_of_small_rhs`,
  `smul_subset_iteratedCGClosure_coveringPolyhedron_of_small_rhs`, and the sharpness witness
  `not_exists_covering_relaxation_with_pos_exp_small_rhs`.

## Main declarations

- `Papers.«arxiv-2607.09222».isDownwardMonotone_convexHull_tupleNeighborhood`,
  `Papers.«arxiv-2607.09222».isNeighborhoodExact_iff_forall_support_subset`,
  `Papers.«arxiv-2607.09222».isNeighborhoodExact_of_indicator_mem_convexHull`,
  `Papers.«arxiv-2607.09222».forall_support_subset_iff_indicator_mem_convexHull`,
  `Papers.«arxiv-2607.09222».isNeighborhoodExact_iff_indicator_mem_convexHull`,
  `Papers.«arxiv-2607.09222».indicator_mem_convexHull_tupleNeighborhood_iff_restrict`,
  `Papers.«arxiv-2607.09222».isNeighborhoodExact_iff_restrict_mem_convexHull`,
  `Papers.«arxiv-2607.09222».isNeighborhoodExact_tfae`
- `Papers.«arxiv-2607.09222».subset_smul_iteratedCGClosure_of_isDownwardMonotone_of_small_rhs`,
  `Papers.«arxiv-2607.09222».subset_smul_iteratedCGClosure_of_small_rhs`
- `Papers.«arxiv-2607.09222».valid_approx_cut_of_row_distribution`,
  `Papers.«arxiv-2607.09222».valid_pow_approx_cut_of_row_distribution`
- `Papers.«arxiv-2607.09222».subset_packingPolytope_of_isNeighborhoodExact_of_binary`,
  `Papers.«arxiv-2607.09222».subset_one_add_smul_elemCGClosure_of_binary`,
  `Papers.«arxiv-2607.09222».not_forall_subset_one_add_smul_elemCGClosure_of_unshifted_r`
- `Papers.«arxiv-2607.09222».one_add_rpow_inv_sub_one_pow_eq`,
  `Papers.«arxiv-2607.09222».approx_factor_reparam`,
  `Papers.«arxiv-2607.09222».approx_factor_reparam_of_lt_half`
- `Papers.«arxiv-2607.09222».smul_subset_iteratedCGClosure_covering_of_small_rhs`,
  `Papers.«arxiv-2607.09222».smul_subset_iteratedCGClosure_coveringPolyhedron_of_small_rhs`,
  `Papers.«arxiv-2607.09222».not_exists_covering_relaxation_with_pos_exp_small_rhs`

## Source correspondence

Formalizes results from `main/`:

- Equivalent characterizations of `r`-neighborhood-exact relaxations
  (`main/r_neighborhood_exact_relaxations.tex`, lines 69–104, Lemma 4):
  `isNeighborhoodExact_iff_forall_support_subset`,
  `forall_support_subset_iff_indicator_mem_convexHull`,
  `isNeighborhoodExact_iff_indicator_mem_convexHull`,
  `isNeighborhoodExact_iff_restrict_mem_convexHull`, `isNeighborhoodExact_tfae`.
- Inductive small-RHS reduction for packing closures
  (`main/averaging_lemma.tex`, lines 5–22, Lemma 6):
  `subset_smul_iteratedCGClosure_of_isDownwardMonotone_of_small_rhs`,
  `subset_smul_iteratedCGClosure_of_small_rhs`.
- Probabilistic row-averaging lemma and `(1 + ε)^t` remark
  (`main/averaging_lemma.tex`, lines 34–84, Lemma 7):
  `valid_approx_cut_of_row_distribution`, `valid_pow_approx_cut_of_row_distribution`.
- Rank-`1` binary matrix Chvátal–Gomory approximation
  (`main/overview.tex`, lines 90–152):
  `subset_packingPolytope_of_isNeighborhoodExact_of_binary`,
  `subset_one_add_smul_elemCGClosure_of_binary`,
  `not_forall_subset_one_add_smul_elemCGClosure_of_unshifted_r`.
- Multiplicative approximation-factor reparameterization
  (`main/appendix.tex`, lines 3–10, Appendix A):
  `one_add_rpow_inv_sub_one_pow_eq`, `approx_factor_reparam`, `approx_factor_reparam_of_lt_half`.
- Inductive small-RHS reduction for covering closures
  (`main/appendix.tex`, lines 14–30, Lemma 12):
  `smul_subset_iteratedCGClosure_covering_of_small_rhs`,
  `smul_subset_iteratedCGClosure_coveringPolyhedron_of_small_rhs`,
  `not_exists_covering_relaxation_with_pos_exp_small_rhs`.
-/

public section

open scoped Matrix Pointwise

namespace Papers.arxiv_2607_09222

/-! ### Characterizations of `r`-neighborhood-exact relaxations -/

section NeighborhoodExactEquivalence

private lemma support_indicator_subset {α β : Type*} [Zero β] (s : Set α) (f : α → β) :
    Function.support (Set.indicator s f) ⊆ s := fun x hx ↦ by
  by_contra hxs
  exact Function.mem_support.mp hx (Set.indicator_of_notMem hxs f)

private lemma continuousLinearMap_eq_dotProduct {n : Type*} [Fintype n]
    (f : (n → ℝ) →L[ℝ] ℝ) :
    ∃ a : n → ℝ, ∀ z : n → ℝ, f z = a ⬝ᵥ z := by
  classical
  refine ⟨fun j ↦ f (Pi.single j 1), fun z ↦ ?_⟩
  conv_lhs => rw [pi_eq_sum_univ' z]
  rw [map_sum]
  simp only [dotProduct, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- For a nonnegative constraint matrix `A : Matrix m n ℝ`, the convex hull of binary solutions in
`packingPolytope A` supported in `tupleNeighborhood A τ T` is downward monotone. -/
theorem isDownwardMonotone_convexHull_tupleNeighborhood {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} (hA : ∀ i j, 0 ≤ A i j) (τ : ℝ) {r : ℕ} (T : Fin r → m) :
    IsDownwardMonotone
      (convexHull ℝ {y ∈ packingPolytope A ∩ binaryPoints n |
        Function.support y ⊆ tupleNeighborhood A τ T}) := by
  refine isDownwardMonotone_convexHull_of_hereditary_binary
    (fun y hy ↦ hy.1.2) fun v w hv hw hwv ↦ ?_
  have hw0 : 0 ≤ w := (binaryPoints_subset_Icc_zero_one hw).1
  refine ⟨⟨isDownwardMonotone_packingPolytope hA hv.1.1 hw0 hwv, hw⟩, fun j hj ↦ ?_⟩
  have hwj_pos : 0 < w j := lt_of_le_of_ne (hw0 j) (Ne.symm (Function.mem_support.mp hj))
  have hvj_ne : v j ≠ 0 := (hwj_pos.trans_le (hwv j)).ne'
  exact hv.2 (Function.mem_support.mpr hvj_ne)

/-- `IsNeighborhoodExact A τ r Q` holds if and only if for every `r`-tuple `T : Fin r → m`, every
nonnegative valid inequality `c ⬝ᵥ y ≤ δ` (`0 ≤ c`, `0 ≤ δ`) of `integerHull (packingPolytope A)`
whose normal support is contained in `tupleNeighborhood A τ T` is valid on `Q`. -/
theorem isNeighborhoodExact_iff_forall_support_subset {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} {τ : ℝ} {r : ℕ} {Q : Set (n → ℝ)} :
    IsNeighborhoodExact A τ r Q ↔
      ∀ (T : Fin r → m) (c : n → ℝ) (δ : ℝ), 0 ≤ c → 0 ≤ δ →
        Function.support c ⊆ tupleNeighborhood A τ T →
        (∀ y ∈ integerHull (packingPolytope A), c ⬝ᵥ y ≤ δ) →
        ∀ x ∈ Q, c ⬝ᵥ x ≤ δ := by
  rw [isNeighborhoodExact_iff]
  constructor
  · intro h T c δ hc hδ hsupp hvalid x hx
    have hsum_eq : c ⬝ᵥ x =
        ∑ j : n, Set.indicator (tupleNeighborhood A τ T) (fun j ↦ c j * x j) j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j ∈ tupleNeighborhood A τ T
      · simp [hj]
      · have hcj : c j = 0 := Function.notMem_support.mp fun hm ↦ hj (hsupp hm)
        simp [hj, hcj]
    exact hsum_eq ▸ h c δ hc hδ hvalid T x hx
  · intro h c δ hc hδ hvalid T x hx
    let cT : n → ℝ := Set.indicator (tupleNeighborhood A τ T) c
    have hcT_nonneg : 0 ≤ cT := fun j ↦ Set.indicator_nonneg (fun k _ ↦ hc k) j
    have hcT_supp : Function.support cT ⊆ tupleNeighborhood A τ T :=
      support_indicator_subset _ _
    have hcT_valid : ∀ y ∈ integerHull (packingPolytope A), cT ⬝ᵥ y ≤ δ := by
      intro y hy
      have hy0 : 0 ≤ y :=
        (mem_packingPolytope_iff.mp (integerHull_subset_of_convex (convex_packingPolytope A) hy)).1
      have hle : cT ⬝ᵥ y ≤ c ⬝ᵥ y := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        by_cases hj : j ∈ tupleNeighborhood A τ T
        · simp [cT, hj]
        · simp only [cT, Set.indicator_of_notMem hj, zero_mul]
          exact mul_nonneg (hc j) (hy0 j)
      exact hle.trans (hvalid y hy)
    have hdot_eq :
        (∑ j : n, Set.indicator (tupleNeighborhood A τ T) (fun j ↦ c j * x j) j) = cT ⬝ᵥ x := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j ∈ tupleNeighborhood A τ T <;> simp [cT, hj]
    exact hdot_eq ▸ h T cT δ hcT_nonneg hδ hcT_supp hcT_valid x hx

/-- If for every `r`-tuple `T : Fin r → m` and every `x ∈ Q`, the zero-extended restriction
`Set.indicator (tupleNeighborhood A τ T) x` belongs to the convex hull of binary points in
`packingPolytope A` supported in `tupleNeighborhood A τ T`, then `Q` is `r`-neighborhood-exact. -/
theorem isNeighborhoodExact_of_indicator_mem_convexHull {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} {τ : ℝ} {r : ℕ} {Q : Set (n → ℝ)}
    (h : ∀ (T : Fin r → m), ∀ x ∈ Q,
      Set.indicator (tupleNeighborhood A τ T) x ∈
        convexHull ℝ {y ∈ packingPolytope A ∩ binaryPoints n |
          Function.support y ⊆ tupleNeighborhood A τ T}) :
    IsNeighborhoodExact A τ r Q := by
  rw [isNeighborhoodExact_iff]
  intro c δ _ _ hvalid T x hx
  have hconv_half : Convex ℝ {z : n → ℝ | c ⬝ᵥ z ≤ δ} := fun u hu v hv a b ha hb hab ↦ by
    simp only [Set.mem_ofPred_eq, dotProduct_add, dotProduct_smul, smul_eq_mul] at hu hv ⊢
    calc
      a * (c ⬝ᵥ u) + b * (c ⬝ᵥ v) ≤ a * δ + b * δ :=
        add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)
      _ = (a + b) * δ := by ring
      _ = δ := by rw [hab, one_mul]
  have hgen_sub :
      {y ∈ packingPolytope A ∩ binaryPoints n | Function.support y ⊆ tupleNeighborhood A τ T} ⊆
        {z : n → ℝ | c ⬝ᵥ z ≤ δ} := by
    intro y hy
    exact hvalid y (inter_intPoints_subset_integerHull _
      ⟨hy.1.1, binaryPoints_subset_intPoints hy.1.2⟩)
  have hdot_le : c ⬝ᵥ Set.indicator (tupleNeighborhood A τ T) x ≤ δ :=
    convexHull_min hgen_sub hconv_half (h T x hx)
  have hsum_eq :
      (∑ j : n, Set.indicator (tupleNeighborhood A τ T) (fun j ↦ c j * x j) j) =
        c ⬝ᵥ Set.indicator (tupleNeighborhood A τ T) x := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j ∈ tupleNeighborhood A τ T <;> simp [hj]
  exact hsum_eq ▸ hdot_le

/-- For a nonnegative matrix `A` with `packingPolytope A ⊆ [0, 1]^n` and a nonnegative set
`Q ⊆ {x | 0 ≤ x}`, every nonnegative valid inequality of `integerHull (packingPolytope A)`
supported in `tupleNeighborhood A τ T` is valid on `Q` if and only if for every `T : Fin r → m` and
`x ∈ Q`, `Set.indicator (tupleNeighborhood A τ T) x` lies in the convex hull of binary points of
`packingPolytope A` supported in `tupleNeighborhood A τ T`. -/
theorem forall_support_subset_iff_indicator_mem_convexHull {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} (hA : ∀ i j, 0 ≤ A i j) (hP : packingPolytope A ⊆ Set.Icc 0 1)
    {τ : ℝ} {r : ℕ} {Q : Set (n → ℝ)} (hQ_nonneg : Q ⊆ {x | 0 ≤ x}) :
    (∀ (T : Fin r → m) (c : n → ℝ) (δ : ℝ), 0 ≤ c → 0 ≤ δ →
      Function.support c ⊆ tupleNeighborhood A τ T →
      (∀ y ∈ integerHull (packingPolytope A), c ⬝ᵥ y ≤ δ) →
      ∀ x ∈ Q, c ⬝ᵥ x ≤ δ) ↔
    (∀ (T : Fin r → m), ∀ x ∈ Q,
      Set.indicator (tupleNeighborhood A τ T) x ∈
        convexHull ℝ {y ∈ packingPolytope A ∩ binaryPoints n |
          Function.support y ⊆ tupleNeighborhood A τ T}) := by
  refine ⟨fun h T x hx ↦ ?_,
    fun h ↦ isNeighborhoodExact_iff_forall_support_subset.mp
      (isNeighborhoodExact_of_indicator_mem_convexHull h)⟩
  classical
  let VT : Set (n → ℝ) :=
    {y ∈ packingPolytope A ∩ binaryPoints n | Function.support y ⊆ tupleNeighborhood A τ T}
  let KT : Set (n → ℝ) := convexHull ℝ VT
  let xT : n → ℝ := Set.indicator (tupleNeighborhood A τ T) x
  by_contra hx_notMem
  have hVT_fin : VT.Finite :=
    finite_binaryPoints.subset fun y hy ↦ hy.1.2
  have hKT_compact : IsCompact KT := hVT_fin.isCompact_convexHull ℝ
  have hKT_convex : Convex ℝ KT := convex_convexHull ℝ VT
  obtain ⟨f, u, hfu_KT, huxT⟩ :=
    geometric_hahn_banach_closed_point hKT_convex hKT_compact.isClosed hx_notMem
  obtain ⟨a, ha⟩ := continuousLinearMap_eq_dotProduct f
  have hzero_VT : (0 : n → ℝ) ∈ VT :=
    ⟨⟨zero_mem_packingPolytope A, zero_mem_binaryPoints⟩, by simp⟩
  have hu_pos : 0 < u := by
    have h0 := hfu_KT 0 (subset_convexHull ℝ VT hzero_VT)
    rwa [map_zero] at h0
  let c : n → ℝ := Set.indicator (tupleNeighborhood A τ T) fun j ↦ max (a j) 0
  have hc_nonneg : 0 ≤ c :=
    fun j ↦ Set.indicator_nonneg (fun k _ ↦ le_max_right (a k) 0) j
  have hc_supp : Function.support c ⊆ tupleNeighborhood A τ T :=
    support_indicator_subset _ _
  have hc_bin : ∀ y ∈ packingPolytope A ∩ binaryPoints n, c ⬝ᵥ y ≤ u := by
    intro y hy
    let y' : n → ℝ := fun j ↦ if j ∈ tupleNeighborhood A τ T ∧ 0 ≤ a j then y j else 0
    have hy0 : 0 ≤ y := (binaryPoints_subset_Icc_zero_one hy.2).1
    have hy'_bin : y' ∈ binaryPoints n := fun j ↦ by
      dsimp only [y']
      split_ifs
      · exact hy.2 j
      · exact Or.inl rfl
    have hy'_P : y' ∈ packingPolytope A :=
      isDownwardMonotone_packingPolytope hA hy.1
        (fun j ↦ by dsimp only [y']; split_ifs; exacts [hy0 j, le_rfl])
        (fun j ↦ by dsimp only [y']; split_ifs; exacts [le_rfl, hy0 j])
    have hy'_VT : y' ∈ VT := by
      refine ⟨⟨hy'_P, hy'_bin⟩, fun j hj ↦ ?_⟩
      by_contra hj_not
      apply Function.mem_support.mp hj
      dsimp only [y']
      split_ifs with h_and
      · exact False.elim (hj_not h_and.1)
      · rfl
    have hdot_eq : c ⬝ᵥ y = a ⬝ᵥ y' := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [y']
      split_ifs with h_and
      · rw [show c j = max (a j) 0 from Set.indicator_of_mem h_and.1 _, max_eq_left h_and.2]
      · by_cases hj : j ∈ tupleNeighborhood A τ T
        · have haj : a j ≤ 0 := le_of_not_ge fun ha0 ↦ h_and ⟨hj, ha0⟩
          rw [show c j = max (a j) 0 from Set.indicator_of_mem hj _, max_eq_right haj,
            zero_mul, mul_zero]
        · rw [show c j = 0 from Set.indicator_of_notMem hj _, zero_mul, mul_zero]
    rw [hdot_eq, ← ha y']
    exact (hfu_KT y' (subset_convexHull ℝ VT hy'_VT)).le
  have hconv_half : Convex ℝ {y : n → ℝ | c ⬝ᵥ y ≤ u} := fun z₁ hz₁ z₂ hz₂ w₁ w₂ hw₁ hw₂ hw ↦ by
    simp only [Set.mem_ofPred_eq, dotProduct_add, dotProduct_smul, smul_eq_mul] at hz₁ hz₂ ⊢
    calc
      w₁ * (c ⬝ᵥ z₁) + w₂ * (c ⬝ᵥ z₂) ≤ w₁ * u + w₂ * u :=
        add_le_add (mul_le_mul_of_nonneg_left hz₁ hw₁) (mul_le_mul_of_nonneg_left hz₂ hw₂)
      _ = (w₁ + w₂) * u := by ring
      _ = u := by rw [hw, one_mul]
  have hc_valid : ∀ y ∈ integerHull (packingPolytope A), c ⬝ᵥ y ≤ u := by
    rw [integerHull_eq_convexHull_inter_binaryPoints_of_subset_Icc hP]
    exact convexHull_min (fun y hy ↦ hc_bin y hy) hconv_half
  have hcx_le : c ⬝ᵥ x ≤ u := h T c u hc_nonneg hu_pos.le hc_supp hc_valid x hx
  have hx0 : 0 ≤ x := hQ_nonneg hx
  have hfxT_le : f xT ≤ c ⬝ᵥ x := by
    rw [ha xT]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hj : j ∈ tupleNeighborhood A τ T
    · simp only [xT, c, Set.indicator_of_mem hj]
      exact mul_le_mul_of_nonneg_right (le_max_left (a j) 0) (hx0 j)
    · simp [xT, c, hj]
  exact not_lt_of_ge (hfxT_le.trans hcx_le) huxT

/-- For a nonnegative matrix `A` with `packingPolytope A ⊆ [0, 1]^n` and `Q ⊆ {x | 0 ≤ x}`,
`IsNeighborhoodExact A τ r Q` is equivalent to membership of every zero-extended neighborhood
restriction `Set.indicator (tupleNeighborhood A τ T) x` (`x ∈ Q`) in the convex hull of binary
points in `packingPolytope A` supported in `tupleNeighborhood A τ T`. -/
theorem isNeighborhoodExact_iff_indicator_mem_convexHull {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} (hA : ∀ i j, 0 ≤ A i j) (hP : packingPolytope A ⊆ Set.Icc 0 1)
    {τ : ℝ} {r : ℕ} {Q : Set (n → ℝ)} (hQ_nonneg : Q ⊆ {x | 0 ≤ x}) :
    IsNeighborhoodExact A τ r Q ↔
      ∀ (T : Fin r → m), ∀ x ∈ Q,
        Set.indicator (tupleNeighborhood A τ T) x ∈
          convexHull ℝ {y ∈ packingPolytope A ∩ binaryPoints n |
            Function.support y ⊆ tupleNeighborhood A τ T} :=
  isNeighborhoodExact_iff_forall_support_subset.trans
    (forall_support_subset_iff_indicator_mem_convexHull hA hP hQ_nonneg)

/-- Pointwise equivalence between zero-extended indicator membership and subtype-restricted
projection membership in the local binary convex hull on `tupleNeighborhood A τ T`. -/
theorem indicator_mem_convexHull_tupleNeighborhood_iff_restrict {m n : Type*} [Fintype n]
    (A : Matrix m n ℝ) (τ : ℝ) {r : ℕ} (T : Fin r → m) (x : n → ℝ) :
    Set.indicator (tupleNeighborhood A τ T) x ∈
      convexHull ℝ {y ∈ packingPolytope A ∩ binaryPoints n |
        Function.support y ⊆ tupleNeighborhood A τ T} ↔
      (fun j : tupleNeighborhood A τ T ↦ x j.1) ∈
        convexHull ℝ ((fun (y : n → ℝ) (j : tupleNeighborhood A τ T) ↦ y j.1) ''
          {y ∈ packingPolytope A ∩ binaryPoints n |
            Function.support y ⊆ tupleNeighborhood A τ T}) := by
  classical
  let S : Set n := tupleNeighborhood A τ T
  let VT : Set (n → ℝ) := {y ∈ packingPolytope A ∩ binaryPoints n | Function.support y ⊆ S}
  let resLin : (n → ℝ) →ₗ[ℝ] (S → ℝ) :=
    { toFun := fun y j ↦ y j.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let extLin : (S → ℝ) →ₗ[ℝ] (n → ℝ) :=
    { toFun := fun z j ↦ if hj : j ∈ S then z ⟨j, hj⟩ else 0
      map_add' := fun z₁ z₂ ↦ by ext j; dsimp; split_ifs <;> simp
      map_smul' := fun c z ↦ by ext j; dsimp; split_ifs <;> simp }
  constructor
  · intro hmem
    have hres_eq : resLin (Set.indicator S x) = fun j : S ↦ x j.1 := by
      ext j
      exact Set.indicator_of_mem j.2 x
    have himg : resLin (Set.indicator S x) ∈ resLin '' convexHull ℝ VT :=
      Set.mem_image_of_mem resLin hmem
    rw [resLin.image_convexHull VT, hres_eq] at himg
    exact himg
  · intro hmem
    have hext_eq : extLin (fun j : S ↦ x j.1) = Set.indicator S x := by
      ext j
      by_cases hj : j ∈ S <;> simp [extLin, hj]
    have himg_sub : extLin '' (resLin '' VT) ⊆ VT := by
      rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      have hy_eq : extLin (resLin y) = y := by
        ext j
        by_cases hj : j ∈ S
        · simp [extLin, resLin, hj]
        · have hyj : y j = 0 := Function.notMem_support.mp fun hm ↦ hj (hy.2 hm)
          simp [extLin, hj, hyj]
      rw [hy_eq]
      exact hy
    rw [← hext_eq]
    have himg_mem : extLin (fun j : S ↦ x j.1) ∈ convexHull ℝ (extLin '' (resLin '' VT)) := by
      rw [← extLin.image_convexHull]
      exact Set.mem_image_of_mem extLin hmem
    exact convexHull_mono himg_sub himg_mem

/-- Subtype-restriction characterization of `IsNeighborhoodExact A τ r Q` on `Q ⊆ {x | 0 ≤ x}` when
`A` is nonnegative and `packingPolytope A ⊆ [0, 1]^n`. -/
theorem isNeighborhoodExact_iff_restrict_mem_convexHull {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} (hA : ∀ i j, 0 ≤ A i j) (hP : packingPolytope A ⊆ Set.Icc 0 1)
    {τ : ℝ} {r : ℕ} {Q : Set (n → ℝ)} (hQ_nonneg : Q ⊆ {x | 0 ≤ x}) :
    IsNeighborhoodExact A τ r Q ↔
      ∀ (T : Fin r → m), ∀ x ∈ Q,
        (fun j : tupleNeighborhood A τ T ↦ x j.1) ∈
          convexHull ℝ ((fun (y : n → ℝ) (j : tupleNeighborhood A τ T) ↦ y j.1) ''
            {y ∈ packingPolytope A ∩ binaryPoints n |
              Function.support y ⊆ tupleNeighborhood A τ T}) := by
  rw [isNeighborhoodExact_iff_indicator_mem_convexHull hA hP hQ_nonneg]
  exact forall_congr' fun T ↦ forall₂_congr fun x _ ↦
    indicator_mem_convexHull_tupleNeighborhood_iff_restrict A τ T x

/-- Three-way `List.TFAE` equivalence of `r`-neighborhood exactness, support-restricted inequality
validity, and local binary convex-hull representation on `Q ⊆ {x | 0 ≤ x}`. -/
theorem isNeighborhoodExact_tfae {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} (hA : ∀ i j, 0 ≤ A i j) (hP : packingPolytope A ⊆ Set.Icc 0 1)
    (τ : ℝ) (r : ℕ) {Q : Set (n → ℝ)} (hQ_nonneg : Q ⊆ {x | 0 ≤ x}) :
    [IsNeighborhoodExact A τ r Q,
      ∀ (T : Fin r → m) (c : n → ℝ) (δ : ℝ), 0 ≤ c → 0 ≤ δ →
        Function.support c ⊆ tupleNeighborhood A τ T →
        (∀ y ∈ integerHull (packingPolytope A), c ⬝ᵥ y ≤ δ) →
        ∀ x ∈ Q, c ⬝ᵥ x ≤ δ,
      ∀ (T : Fin r → m), ∀ x ∈ Q,
        Set.indicator (tupleNeighborhood A τ T) x ∈
          convexHull ℝ {y ∈ packingPolytope A ∩ binaryPoints n |
            Function.support y ⊆ tupleNeighborhood A τ T}].TFAE := by
  tfae_have 1 ↔ 2 := isNeighborhoodExact_iff_forall_support_subset
  tfae_have 2 ↔ 3 := forall_support_subset_iff_indicator_mem_convexHull hA hP hQ_nonneg
  tfae_finish

end NeighborhoodExactEquivalence

/-! ### Inductive small-RHS reduction for packing Chvátal–Gomory closures -/

section PackingInduction

/-- **Inductive small-right-hand-side reduction for downward-monotone closures.** Let
`P ⊆ {x | 0 ≤ x}` be downward monotone, let `0 < ε`, and let `1 ≤ t`. If
`Q ⊆ (1 + ε) ^ (t - 1) • iteratedCGClosure (t - 1) P` and every valid nonnegative integer-normal
cut `c_ℝ ⬝ᵥ y ≤ ⌊δ⌋` of `iteratedCGClosure t P` with `⌊δ⌋ < 1 / ε` satisfies
`c_ℝ ⬝ᵥ x ≤ (1 + ε) ^ t * ⌊δ⌋` on `Q`, then `Q ⊆ (1 + ε) ^ t • iteratedCGClosure t P`. -/
theorem subset_smul_iteratedCGClosure_of_isDownwardMonotone_of_small_rhs {n : Type*} [Fintype n]
    {P : Set (n → ℝ)} (hP_nonneg : P ⊆ {x | 0 ≤ x})
    (hP_down : IsDownwardMonotone P) {ε : ℝ} (hε : 0 < ε) {t : ℕ} (ht : 1 ≤ t)
    {Q : Set (n → ℝ)}
    (hi : Q ⊆ (1 + ε) ^ (t - 1) • iteratedCGClosure (t - 1) P)
    (hii : ∀ (c : n → ℤ) (δ : ℝ), 0 ≤ c →
      (∀ y ∈ iteratedCGClosure t P, (fun j ↦ (c j : ℝ)) ⬝ᵥ y ≤ (⌊δ⌋ : ℝ)) →
      (⌊δ⌋ : ℝ) < 1 / ε →
      ∀ x ∈ Q, (fun j ↦ (c j : ℝ)) ⬝ᵥ x ≤ (1 + ε) ^ t * (⌊δ⌋ : ℝ)) :
    Q ⊆ (1 + ε) ^ t • iteratedCGClosure t P := by
  intro x hx
  have h1e_pos : 0 < 1 + ε := by linarith
  have ha_pos : 0 < (1 + ε) ^ t := pow_pos h1e_pos t
  refine ⟨((1 + ε) ^ t)⁻¹ • x, ?_, smul_inv_smul₀ ha_pos.ne' x⟩
  let S : Set (n → ℝ) := iteratedCGClosure (t - 1) P
  have ht_eq : t = (t - 1) + 1 := (Nat.sub_add_cancel ht).symm
  have hSt_eq : iteratedCGClosure t P = elemCGClosure S := by
    conv_lhs => rw [ht_eq, iteratedCGClosure_succ']
  rw [hSt_eq]
  have hS_nonneg : S ⊆ {y | 0 ≤ y} := iteratedCGClosure_subset.trans hP_nonneg
  have hS_down : IsDownwardMonotone S :=
    isDownwardMonotone_iteratedCGClosure hP_nonneg hP_down (t - 1)
  obtain ⟨z, hzS, rfl⟩ := hi hx
  have hz0 : 0 ≤ z := hS_nonneg hzS
  have hpow_split : (1 + ε) ^ t = (1 + ε) ^ (t - 1) * (1 + ε) := by
    conv_lhs => rw [ht_eq, pow_succ]
  have hscale_eq : ((1 + ε) ^ t)⁻¹ • ((1 + ε) ^ (t - 1) • z) = (1 + ε)⁻¹ • z := by
    ext j
    simp only [Pi.smul_apply, smul_eq_mul, hpow_split, mul_inv]
    have hprev_ne : (1 + ε) ^ (t - 1) ≠ 0 := (pow_pos h1e_pos (t - 1)).ne'
    field_simp [hprev_ne, h1e_pos.ne']
  have hmem_S : ((1 + ε) ^ t)⁻¹ • ((1 + ε) ^ (t - 1) • z) ∈ S := by
    rw [hscale_eq]
    have hinv_le_one : (1 + ε)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    exact hS_down hzS (fun j ↦ mul_nonneg (inv_nonneg.mpr h1e_pos.le) (hz0 j))
      fun j ↦ (mul_le_mul_of_nonneg_right hinv_le_one (hz0 j)).trans_eq (one_mul _)
  refine (mem_elemCGClosure_iff_nonneg_int hS_nonneg hS_down).mpr
    ⟨hmem_S, fun c δ hc hvalid ↦ ?_⟩
  have hvalid_t : ∀ y ∈ iteratedCGClosure t P, (fun j ↦ (c j : ℝ)) ⬝ᵥ y ≤ (⌊δ⌋ : ℝ) := by
    rw [hSt_eq]
    exact fun y hy ↦ (mem_elemCGClosure_iff.mp hy).2 c δ hvalid
  have hdot_bound :
      (fun j ↦ (c j : ℝ)) ⬝ᵥ ((1 + ε) ^ (t - 1) • z) ≤ (1 + ε) ^ t * (⌊δ⌋ : ℝ) := by
    by_cases hsmall : (⌊δ⌋ : ℝ) < 1 / ε
    · exact hii c δ hc hvalid_t hsmall _ hx
    · push Not at hsmall
      have h1_le : 1 ≤ ε * (⌊δ⌋ : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hsmall hε.le
        rwa [mul_one_div_cancel hε.ne'] at hmul
      have hδ_le : δ ≤ (1 + ε) * (⌊δ⌋ : ℝ) := by
        linarith [Int.lt_floor_add_one δ]
      have hcz : (fun j ↦ (c j : ℝ)) ⬝ᵥ z ≤ δ := hvalid z hzS
      rw [dotProduct_smul, smul_eq_mul, hpow_split, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hcz.trans hδ_le) (pow_nonneg h1e_pos.le (t - 1))
  rw [dotProduct_smul, smul_eq_mul]
  calc
    ((1 + ε) ^ t)⁻¹ * ((fun j ↦ (c j : ℝ)) ⬝ᵥ ((1 + ε) ^ (t - 1) • z))
      ≤ ((1 + ε) ^ t)⁻¹ * ((1 + ε) ^ t * (⌊δ⌋ : ℝ)) :=
        mul_le_mul_of_nonneg_left hdot_bound (inv_nonneg.mpr ha_pos.le)
    _ = (⌊δ⌋ : ℝ) := inv_mul_cancel_left₀ ha_pos.ne' _

/-- **Inductive small-right-hand-side reduction for packing polytopes.** For a nonnegative matrix
`A : Matrix m n ℝ`, `0 < ε`, and `1 ≤ t`, if
`Q ⊆ (1 + ε) ^ (t - 1) • iteratedCGClosure (t - 1) (packingPolytope A)` and every valid nonnegative
integer-normal inequality `c_ℝ ⬝ᵥ y ≤ ⌊δ⌋` of `iteratedCGClosure t (packingPolytope A)` with
`⌊δ⌋ < 1 / ε` satisfies `c_ℝ ⬝ᵥ x ≤ (1 + ε) ^ t * ⌊δ⌋` on `Q`, then
`Q ⊆ (1 + ε) ^ t • iteratedCGClosure t (packingPolytope A)`. -/
theorem subset_smul_iteratedCGClosure_of_small_rhs {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} (hA : ∀ i j, 0 ≤ A i j) {ε : ℝ} (hε : 0 < ε) {t : ℕ} (ht : 1 ≤ t)
    {Q : Set (n → ℝ)}
    (hi : Q ⊆ (1 + ε) ^ (t - 1) • iteratedCGClosure (t - 1) (packingPolytope A))
    (hii : ∀ (c : n → ℤ) (δ : ℝ), 0 ≤ c →
      (∀ y ∈ iteratedCGClosure t (packingPolytope A), (fun j ↦ (c j : ℝ)) ⬝ᵥ y ≤ (⌊δ⌋ : ℝ)) →
      (⌊δ⌋ : ℝ) < 1 / ε →
      ∀ x ∈ Q, (fun j ↦ (c j : ℝ)) ⬝ᵥ x ≤ (1 + ε) ^ t * (⌊δ⌋ : ℝ)) :
    Q ⊆ (1 + ε) ^ t • iteratedCGClosure t (packingPolytope A) :=
  subset_smul_iteratedCGClosure_of_isDownwardMonotone_of_small_rhs
    (fun _ hy ↦ (mem_packingPolytope_iff.mp hy).1)
    (isDownwardMonotone_packingPolytope hA)
    hε ht hi hii

end PackingInduction

/-! ### Probabilistic row-averaging lemma -/

section RowAveraging

private lemma sum_indicator_compl_tupleNeighborhood_eq_pow {m n : Type*} [Fintype m]
    (A : Matrix m n ℝ) (τ : ℝ) (p : Convexity.StdSimplex ℝ m) (r : ℕ) (j : n) :
    (∑ T : Fin r → m,
      Set.indicator {T : Fin r → m | j ∉ tupleNeighborhood A τ T}
        (fun T ↦ ∏ k : Fin r, p.weights (T k)) T) =
      (1 - ∑ i : m, Set.indicator {i : m | j ∈ rowNeighborhood A τ i} p.weights i) ^ r := by
  classical
  let Sj : Set m := {i : m | j ∈ rowNeighborhood A τ i}
  have hprod_ind (T : Fin r → m) :
      Set.indicator {T : Fin r → m | j ∉ tupleNeighborhood A τ T}
        (fun T ↦ ∏ k : Fin r, p.weights (T k)) T =
        ∏ k : Fin r, Set.indicator Sjᶜ p.weights (T k) := by
    by_cases hj : j ∈ tupleNeighborhood A τ T
    · have hnotMem : T ∉ {T' : Fin r → m | j ∉ tupleNeighborhood A τ T'} := fun hm ↦ hm hj
      rw [Set.indicator_of_notMem hnotMem]
      obtain ⟨k₀, hk₀⟩ := mem_tupleNeighborhood_iff.mp hj
      have hk₀_not : T k₀ ∉ Sjᶜ := fun hc ↦ hc (mem_rowNeighborhood_iff.mpr hk₀)
      exact (Finset.prod_eq_zero (Finset.mem_univ k₀)
        (Set.indicator_of_notMem hk₀_not p.weights)).symm
    · rw [Set.indicator_of_mem hj]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      have hk_not : T k ∉ Sj := fun hm ↦
        hj (mem_tupleNeighborhood_iff.mpr ⟨k, mem_rowNeighborhood_iff.mp hm⟩)
      exact (Set.indicator_of_mem hk_not p.weights).symm
  have hsum_compl :
      ∑ i : m, Set.indicator Sjᶜ p.weights i = 1 - ∑ i : m, Set.indicator Sj p.weights i := by
    have hpart :
        ∑ i : m, Set.indicator Sj p.weights i + ∑ i : m, Set.indicator Sjᶜ p.weights i = 1 := by
      rw [← Finset.sum_add_distrib]
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans p.total_of_fintype
      by_cases hi : i ∈ Sj <;> simp [hi]
    linarith
  simp_rw [hprod_ind,
    ← Fintype.prod_sum (fun (_ : Fin r) (i : m) ↦ Set.indicator Sjᶜ p.weights i),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, hsum_compl]
  rfl

/-- **Probabilistic row-averaging lemma.** Let `Q ⊆ {x | 0 ≤ x}`, let `c : n → ℤ` (`0 ≤ c`) and
`δ : ℤ` define a valid inequality `c_ℝ ⬝ᵥ y ≤ δ` on `integerHull (packingPolytope A)`, and let
`p : Convexity.StdSimplex ℝ m` be a simplex probability distribution covering every column `j` with
`c j ≠ 0` with probability at least `γ > 0` (`γ ≤ ∑_{i : j ∈ N(i)} p.weights i`). For `0 < ε`
and `r = ⌈1 / γ * Real.log (1 + 1 / ε)⌉₊`, if `IsNeighborhoodExact A τ r Q`, then every `x ∈ Q`
satisfies `c_ℝ ⬝ᵥ x ≤ (1 + ε) * δ`. -/
theorem valid_approx_cut_of_row_distribution {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {τ γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε)
    {Q : Set (n → ℝ)} (hQ_nonneg : Q ⊆ {x | 0 ≤ x})
    {c : n → ℤ} (hc : 0 ≤ c) {δ : ℤ}
    (hvalid : ∀ y ∈ integerHull (packingPolytope A), (fun j ↦ (c j : ℝ)) ⬝ᵥ y ≤ (δ : ℝ))
    (p : Convexity.StdSimplex ℝ m)
    (hp_cov : ∀ j : n, c j ≠ 0 →
      γ ≤ ∑ i : m, Set.indicator {i : m | j ∈ rowNeighborhood A τ i} p.weights i)
    (hQ_nbh : IsNeighborhoodExact A τ ⌈1 / γ * Real.log (1 + 1 / ε)⌉₊ Q) :
    ∀ x ∈ Q, (fun j ↦ (c j : ℝ)) ⬝ᵥ x ≤ (1 + ε) * (δ : ℝ) := by
  classical
  intro x hx
  let r : ℕ := ⌈1 / γ * Real.log (1 + 1 / ε)⌉₊
  let P_tup : (Fin r → m) → ℝ := fun T ↦ ∏ k : Fin r, p.weights (T k)
  have hP_nonneg : ∀ T, 0 ≤ P_tup T := fun T ↦
    Finset.prod_nonneg fun k _ ↦ p.weights_nonneg (T k)
  have hP_sum : ∑ T : Fin r → m, P_tup T = 1 := by
    simpa only [P_tup, prodTupleStdSimplex_weights] using
      (prodTupleStdSimplex p r).total_of_fintype
  have h0_hull : (0 : n → ℝ) ∈ integerHull (packingPolytope A) :=
    inter_intPoints_subset_integerHull _ ⟨zero_mem_packingPolytope A, zero_mem_intPoints⟩
  have hδ0 : (0 : ℝ) ≤ (δ : ℝ) := by simpa using hvalid 0 h0_hull
  have hc0 : 0 ≤ fun j ↦ (c j : ℝ) := fun j ↦ by
    have hcj0 : (0 : ℤ) ≤ c j := hc j
    change (0 : ℝ) ≤ (c j : ℝ)
    exact_mod_cast hcj0
  have hT_ineq (T : Fin r → m) :
      P_tup T *
        (∑ j : n, Set.indicator (tupleNeighborhood A τ T) (fun j ↦ (c j : ℝ) * x j) j) ≤
        P_tup T * (δ : ℝ) :=
    mul_le_mul_of_nonneg_left
      (isNeighborhoodExact_iff.mp hQ_nbh (fun j ↦ (c j : ℝ)) (δ : ℝ) hc0 hδ0 hvalid T x hx)
      (hP_nonneg T)
  have havg_le :
      (∑ j : n, (c j : ℝ) * x j *
        ∑ T : Fin r → m, Set.indicator {T : Fin r → m | j ∈ tupleNeighborhood A τ T} P_tup T) ≤
        (δ : ℝ) := by
    have hswap :
        (∑ j : n, (c j : ℝ) * x j *
          ∑ T : Fin r → m, Set.indicator {T : Fin r → m | j ∈ tupleNeighborhood A τ T} P_tup T) =
        ∑ T : Fin r → m, P_tup T *
          ∑ j : n, Set.indicator (tupleNeighborhood A τ T) (fun j ↦ (c j : ℝ) * x j) j := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun T _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j ∈ tupleNeighborhood A τ T
      · have h1 : T ∈ {T' : Fin r → m | j ∈ tupleNeighborhood A τ T'} := hj
        rw [Set.indicator_of_mem h1, Set.indicator_of_mem hj]
        ring
      · have h1 : T ∉ {T' : Fin r → m | j ∈ tupleNeighborhood A τ T'} := hj
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem hj]
        ring
    rw [hswap]
    calc
      ∑ T : Fin r → m, P_tup T *
          ∑ j : n, Set.indicator (tupleNeighborhood A τ T) (fun j ↦ (c j : ℝ) * x j) j
        ≤ ∑ T : Fin r → m, P_tup T * (δ : ℝ) := Finset.sum_le_sum fun T _ ↦ hT_ineq T
      _ = (∑ T : Fin r → m, P_tup T) * (δ : ℝ) := (Finset.sum_mul _ _ _).symm
      _ = (δ : ℝ) := by rw [hP_sum, one_mul]
  have hcov_tup (j : n) (hcj : c j ≠ 0) :
      1 / (1 + ε) ≤
        ∑ T : Fin r → m, Set.indicator {T : Fin r → m | j ∈ tupleNeighborhood A τ T} P_tup T := by
    let qj : ℝ := ∑ i : m, Set.indicator {i : m | j ∈ rowNeighborhood A τ i} p.weights i
    have hqj_le_one : qj ≤ 1 := by
      have hp0 := p.weights_nonneg
      have hpsum := p.total_of_fintype
      refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq hpsum
      by_cases hi : j ∈ rowNeighborhood A τ i
      · have hi' : i ∈ {i' : m | j ∈ rowNeighborhood A τ i'} := hi
        rw [Set.indicator_of_mem hi']
      · have hi' : i ∉ {i' : m | j ∈ rowNeighborhood A τ i'} := hi
        rw [Set.indicator_of_notMem hi']
        exact hp0 i
    have hpart_tup :
        (∑ T : Fin r → m, Set.indicator {T : Fin r → m | j ∈ tupleNeighborhood A τ T} P_tup T) +
        (∑ T : Fin r → m, Set.indicator {T : Fin r → m | j ∉ tupleNeighborhood A τ T} P_tup T) =
        1 := by
      rw [← Finset.sum_add_distrib]
      refine (Finset.sum_congr rfl fun T _ ↦ ?_).trans hP_sum
      by_cases hj : j ∈ tupleNeighborhood A τ T
      · have h1 : T ∈ {T' : Fin r → m | j ∈ tupleNeighborhood A τ T'} := hj
        have h2 : T ∉ {T' : Fin r → m | j ∉ tupleNeighborhood A τ T'} := fun hm ↦ hm hj
        rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2, add_zero]
      · have h1 : T ∉ {T' : Fin r → m | j ∈ tupleNeighborhood A τ T'} := hj
        have h2 : T ∈ {T' : Fin r → m | j ∉ tupleNeighborhood A τ T'} := hj
        rw [Set.indicator_of_notMem h1, Set.indicator_of_mem h2, zero_add]
    have hcompl_eq :
        (∑ T : Fin r → m, Set.indicator {T : Fin r → m | j ∉ tupleNeighborhood A τ T} P_tup T) =
          (1 - qj) ^ r :=
      sum_indicator_compl_tupleNeighborhood_eq_pow A τ p r j
    have h1_sub_qj_nonneg : 0 ≤ 1 - qj := sub_nonneg.mpr hqj_le_one
    have hqj_ge : γ ≤ qj := hp_cov j hcj
    have h1_sub_γ_nonneg : 0 ≤ 1 - γ := h1_sub_qj_nonneg.trans (sub_le_sub_left hqj_ge 1)
    have hpow_le_exp : (1 - qj) ^ r ≤ Real.exp (-(γ * (r : ℝ))) := by
      calc
        (1 - qj) ^ r ≤ (1 - γ) ^ r :=
          pow_le_pow_left₀ h1_sub_qj_nonneg (sub_le_sub_left hqj_ge 1) r
        _ ≤ (Real.exp (-γ)) ^ r := by
          refine pow_le_pow_left₀ h1_sub_γ_nonneg ?_ r
          linarith [Real.add_one_le_exp (-γ)]
        _ = Real.exp (-(γ * (r : ℝ))) := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
    have hr_ge : 1 / γ * Real.log (1 + 1 / ε) ≤ (r : ℝ) := Nat.le_ceil _
    have hγr_ge : Real.log (1 + 1 / ε) ≤ γ * (r : ℝ) := by
      calc
        Real.log (1 + 1 / ε) = γ * (1 / γ * Real.log (1 + 1 / ε)) := by field_simp [hγ.ne']
        _ ≤ γ * (r : ℝ) := mul_le_mul_of_nonneg_left hr_ge hγ.le
    have h1_inv_pos : 0 < 1 + 1 / ε := by positivity
    have hexp_le : Real.exp (-(γ * (r : ℝ))) ≤ ε / (1 + ε) := by
      calc
        Real.exp (-(γ * (r : ℝ))) ≤ Real.exp (-Real.log (1 + 1 / ε)) :=
          Real.exp_le_exp.mpr (neg_le_neg hγr_ge)
        _ = (Real.exp (Real.log (1 + 1 / ε)))⁻¹ := Real.exp_neg _
        _ = (1 + 1 / ε)⁻¹ := by rw [Real.exp_log h1_inv_pos]
        _ = ε / (1 + ε) := by
          have h1e_pos : 0 < 1 + ε := by linarith
          field_simp [hε.ne', h1e_pos.ne']
          ring
    have hcompl_le : (1 - qj) ^ r ≤ ε / (1 + ε) := hpow_le_exp.trans hexp_le
    have hsum_Id : 1 - ε / (1 + ε) = 1 / (1 + ε) := by
      have h1e_pos : 0 < 1 + ε := by linarith
      field_simp [h1e_pos.ne']
      ring
    linarith [hpart_tup, hcompl_eq, hcompl_le, hsum_Id]
  have hx0 : 0 ≤ x := hQ_nonneg hx
  have h1e_pos : 0 < 1 + ε := by linarith
  have hscaled_dot :
      1 / (1 + ε) * ((fun j ↦ (c j : ℝ)) ⬝ᵥ x) ≤ (δ : ℝ) := by
    rw [dotProduct, Finset.mul_sum]
    refine (Finset.sum_le_sum fun j _ ↦ ?_).trans havg_le
    by_cases hcj : c j = 0
    · simp [hcj]
    · have hcx_nonneg : 0 ≤ (c j : ℝ) * x j := mul_nonneg (hc0 j) (hx0 j)
      calc
        1 / (1 + ε) * ((c j : ℝ) * x j)
          = (c j : ℝ) * x j * (1 / (1 + ε)) := mul_comm _ _
        _ ≤ (c j : ℝ) * x j *
            ∑ T : Fin r → m, Set.indicator {T : Fin r → m | j ∈ tupleNeighborhood A τ T} P_tup T :=
            mul_le_mul_of_nonneg_left (hcov_tup j hcj) hcx_nonneg
  calc
    (fun j ↦ (c j : ℝ)) ⬝ᵥ x
      = (1 + ε) * (1 / (1 + ε) * ((fun j ↦ (c j : ℝ)) ⬝ᵥ x)) := by field_simp [h1e_pos.ne']
    _ ≤ (1 + ε) * (δ : ℝ) := mul_le_mul_of_nonneg_left hscaled_dot h1e_pos.le

/-- **`(1 + ε)^t` variant of the probabilistic row-averaging lemma.** Replacing `1 + ε` by
`(1 + ε) ^ t` (`1 ≤ t`) reduces the required tuple length to
`r = ⌈1 / γ * Real.log ((1 + ε) ^ t / ((1 + ε) ^ t - 1))⌉₊` and establishes
`c_ℝ ⬝ᵥ x ≤ (1 + ε) ^ t * δ` on `Q`. -/
theorem valid_pow_approx_cut_of_row_distribution {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {τ γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε) {t : ℕ} (ht : 1 ≤ t)
    {Q : Set (n → ℝ)} (hQ_nonneg : Q ⊆ {x | 0 ≤ x})
    {c : n → ℤ} (hc : 0 ≤ c) {δ : ℤ}
    (hvalid : ∀ y ∈ integerHull (packingPolytope A), (fun j ↦ (c j : ℝ)) ⬝ᵥ y ≤ (δ : ℝ))
    (p : Convexity.StdSimplex ℝ m)
    (hp_cov : ∀ j : n, c j ≠ 0 →
      γ ≤ ∑ i : m, Set.indicator {i : m | j ∈ rowNeighborhood A τ i} p.weights i)
    (hQ_nbh : IsNeighborhoodExact A τ
      ⌈1 / γ * Real.log ((1 + ε) ^ t / ((1 + ε) ^ t - 1))⌉₊ Q) :
    ∀ x ∈ Q, (fun j ↦ (c j : ℝ)) ⬝ᵥ x ≤ (1 + ε) ^ t * (δ : ℝ) := by
  let ε' : ℝ := (1 + ε) ^ t - 1
  have hpow_gt_one : 1 < (1 + ε) ^ t := one_lt_pow₀ (by linarith) (Nat.one_le_iff_ne_zero.mp ht)
  have hε'_pos : 0 < ε' := sub_pos.mpr hpow_gt_one
  have h1_add_ε' : 1 + ε' = (1 + ε) ^ t := add_sub_cancel 1 _
  have hratio : 1 + 1 / ε' = (1 + ε) ^ t / ((1 + ε) ^ t - 1) := by
    dsimp only [ε']
    field_simp [hε'_pos.ne']
    ring
  rw [← h1_add_ε']
  refine valid_approx_cut_of_row_distribution hγ hε'_pos hQ_nonneg hc hvalid p hp_cov ?_
  rwa [hratio]

end RowAveraging

/-! ### Rank-`1` Chvátal–Gomory approximation for binary packing matrices -/

section BinaryRankOne

/-- For a binary matrix `A : Matrix m n ℝ`, `1 ≤ r`, and a nonnegative set `Q ⊆ {x | 0 ≤ x}`,
`IsNeighborhoodExact A 1 r Q` implies `Q ⊆ packingPolytope A`. -/
theorem subset_packingPolytope_of_isNeighborhoodExact_of_binary {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} (hA_bin : ∀ i j, A i j = 0 ∨ A i j = 1) {r : ℕ} (hr : 1 ≤ r)
    {Q : Set (n → ℝ)} (hQ_nonneg : Q ⊆ {x | 0 ≤ x})
    (hQ_nbh : IsNeighborhoodExact A 1 r Q) :
    Q ⊆ packingPolytope A := by
  intro x hx
  refine mem_packingPolytope_iff.mpr ⟨hQ_nonneg hx, fun i₀ ↦ ?_⟩
  have hAi₀_nonneg : 0 ≤ A i₀ := fun j ↦ by
    rcases hA_bin i₀ j with h0 | h1
    · simp [h0]
    · simp [h1]
  have hAi₀_valid : ∀ y ∈ integerHull (packingPolytope A), A i₀ ⬝ᵥ y ≤ 1 := fun y hy ↦
    (mem_packingPolytope_iff.mp (integerHull_subset_of_convex (convex_packingPolytope A) hy)).2 i₀
  let T : Fin r → m := fun _ ↦ i₀
  have hnbh := isNeighborhoodExact_iff.mp hQ_nbh (A i₀) 1 hAi₀_nonneg zero_le_one hAi₀_valid T x hx
  have hsum_eq :
      (∑ j : n, Set.indicator (tupleNeighborhood A 1 T) (fun j ↦ A i₀ j * x j) j) =
        (A *ᵥ x) i₀ := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases hA_bin i₀ j with h0 | h1
    · simp [h0]
    · have hj_mem : j ∈ tupleNeighborhood A 1 T :=
        mem_tupleNeighborhood_iff.mpr ⟨⟨0, hr⟩, by simp [T, h1]⟩
      simp [hj_mem, h1]
  exact hsum_eq ▸ hnbh

private lemma exists_dual_packingPolytope {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {d : n → ℝ} {β : ℝ}
    (hvalid : ∀ y ∈ packingPolytope A, d ⬝ᵥ y ≤ β) :
    ∃ lam : m → ℝ, 0 ≤ lam ∧ d ≤ Aᵀ *ᵥ lam ∧ ∑ i : m, lam i ≤ β := by
  classical
  let B : Matrix (m ⊕ n) n ℝ :=
    Matrix.of fun row col ↦
      match row with
      | Sum.inl i => A i col
      | Sum.inr k => if col = k then -1 else 0
  let b : m ⊕ n → ℝ := Sum.elim 1 0
  have hB_feas : ∃ y : n → ℝ, B *ᵥ y ≤ b :=
    ⟨0, fun row ↦ by cases row <;> simp [B, b, Matrix.mulVec]⟩
  have hB_valid : ∀ y : n → ℝ, B *ᵥ y ≤ b → d ⬝ᵥ y ≤ β := by
    intro y hy
    refine hvalid y (mem_packingPolytope_iff.mpr ⟨fun j ↦ ?_, fun i ↦ hy (Sum.inl i)⟩)
    have hy_inr := hy (Sum.inr j)
    simp only [B, b, Matrix.mulVec, dotProduct, Matrix.of_apply, Sum.elim_inr] at hy_inr
    rw [Finset.sum_eq_single j] at hy_inr
    · simp only [↓reduceIte, neg_mul, one_mul, Pi.zero_apply] at hy_inr
      change 0 ≤ y j
      linarith
    · intro k _ hkj
      simp [hkj]
    · intro hj
      exact False.elim (hj (Finset.mem_univ j))
  obtain ⟨w, hw_nonneg, hBw, hwb⟩ := (B.farkas_affine hB_feas d β).mp hB_valid
  refine ⟨fun i ↦ w (Sum.inl i), fun i ↦ hw_nonneg (Sum.inl i), fun j ↦ ?_, ?_⟩
  · have hj := congrFun hBw j
    simp only [B, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
      Fintype.sum_sum_type] at hj
    have hinr :
        (∑ k : n, (if j = k then (-1 : ℝ) else 0) * w (Sum.inr k)) = -w (Sum.inr j) := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj
        simp [Ne.symm hkj]
      · intro hj_mem
        exact False.elim (hj_mem (Finset.mem_univ j))
    have hwinr : 0 ≤ w (Sum.inr j) := hw_nonneg (Sum.inr j)
    change d j ≤ ∑ x : m, A x j * w (Sum.inl x)
    linarith [hj, hinr, hwinr]
  · simpa [b, dotProduct, Fintype.sum_sum_type] using hwb

/-- **Rank-`1` Chvátal–Gomory approximation for binary packing matrices.** Let `A : Matrix m n ℝ`
have entries in `{0, 1}`, let `0 < ε`, and let `r = ⌈(1 + ε) / ε * Real.log (1 + 1 / ε)⌉₊`. Every
nonnegative `r`-neighborhood-exact set `Q ⊆ {x | 0 ≤ x}` satisfies
`Q ⊆ (1 + ε) • elemCGClosure (packingPolytope A)`. -/
theorem subset_one_add_smul_elemCGClosure_of_binary {m n : Type*} [Finite m] [Fintype n]
    {A : Matrix m n ℝ} (hA_bin : ∀ i j, A i j = 0 ∨ A i j = 1) {ε : ℝ} (hε : 0 < ε)
    {Q : Set (n → ℝ)} (hQ_nonneg : Q ⊆ {x | 0 ≤ x})
    (hQ_nbh : IsNeighborhoodExact A 1 ⌈(1 + ε) / ε * Real.log (1 + 1 / ε)⌉₊ Q) :
    Q ⊆ (1 + ε) • elemCGClosure (packingPolytope A) := by
  classical
  let _ := Fintype.ofFinite m
  have hA_nonneg : ∀ i j, 0 ≤ A i j := fun i j ↦ by
    rcases hA_bin i j with h0 | h1
    · simp [h0]
    · simp [h1]
  have hA_le_one : ∀ i j, A i j ≤ 1 := fun i j ↦ by
    rcases hA_bin i j with h0 | h1
    · simp [h0]
    · simp [h1]
  let r : ℕ := ⌈(1 + ε) / ε * Real.log (1 + 1 / ε)⌉₊
  have hr_pos : 1 ≤ r := by
    have hinv_pos : 0 < 1 / ε := div_pos one_pos hε
    have hlog_pos : 0 < Real.log (1 + 1 / ε) := Real.log_pos (by linarith)
    have hprod_pos : 0 < (1 + ε) / ε * Real.log (1 + 1 / ε) := by positivity
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hprod_pos).ne'
  have hQ_sub_P : Q ⊆ packingPolytope A :=
    subset_packingPolytope_of_isNeighborhoodExact_of_binary hA_bin hr_pos hQ_nonneg hQ_nbh
  intro x hx
  have h1e_pos : 0 < 1 + ε := by linarith
  refine ⟨(1 + ε)⁻¹ • x, ?_, smul_inv_smul₀ h1e_pos.ne' x⟩
  have hxP : x ∈ packingPolytope A := hQ_sub_P hx
  have hx0 : 0 ≤ x := hQ_nonneg hx
  have hP_nonneg : packingPolytope A ⊆ {y | 0 ≤ y} := fun _ hy ↦ (mem_packingPolytope_iff.mp hy).1
  have hP_down : IsDownwardMonotone (packingPolytope A) :=
    isDownwardMonotone_packingPolytope hA_nonneg
  have hscaled_mem_P : (1 + ε)⁻¹ • x ∈ packingPolytope A :=
    hP_down hxP (fun j ↦ mul_nonneg (inv_nonneg.mpr h1e_pos.le) (hx0 j)) fun j ↦
      (mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ (by linarith)) (hx0 j)).trans_eq
        (one_mul _)
  refine (mem_elemCGClosure_iff_nonneg_int hP_nonneg hP_down).mpr
    ⟨hscaled_mem_P, fun c β hc hvalid_P ↦ ?_⟩
  suffices hcx_le : (fun j ↦ (c j : ℝ)) ⬝ᵥ x ≤ (1 + ε) * (⌊β⌋ : ℝ) by
    rw [dotProduct_smul, smul_eq_mul]
    calc
      (1 + ε)⁻¹ * ((fun j ↦ (c j : ℝ)) ⬝ᵥ x)
        ≤ (1 + ε)⁻¹ * ((1 + ε) * (⌊β⌋ : ℝ)) :=
          mul_le_mul_of_nonneg_left hcx_le (inv_nonneg.mpr h1e_pos.le)
      _ = (⌊β⌋ : ℝ) := inv_mul_cancel_left₀ h1e_pos.ne' _
  by_cases hc_zero : ∀ j : n, c j = 0
  · have hβ0 : 0 ≤ β := by simpa using hvalid_P 0 (zero_mem_packingPolytope A)
    have hfl0 : (0 : ℝ) ≤ (⌊β⌋ : ℝ) := by exact_mod_cast Int.floor_nonneg.mpr hβ0
    have hdot0 : (fun j ↦ (c j : ℝ)) ⬝ᵥ x = 0 := by simp [dotProduct, hc_zero]
    rw [hdot0]
    exact mul_nonneg h1e_pos.le hfl0
  · push Not at hc_zero
    obtain ⟨j₀, hj₀_ne⟩ := hc_zero
    have hj₀_ge_one : 1 ≤ c j₀ := by have h0j₀ : 0 ≤ c j₀ := hc j₀; omega
    by_cases hlarge : 1 / ε ≤ (⌊β⌋ : ℝ)
    · have h1_le : 1 ≤ ε * (⌊β⌋ : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hlarge hε.le
        rwa [mul_one_div_cancel hε.ne'] at hmul
      have hβ_le : β ≤ (1 + ε) * (⌊β⌋ : ℝ) := by linarith [Int.lt_floor_add_one β]
      exact (hvalid_P x hxP).trans hβ_le
    · push Not at hlarge
      obtain ⟨lam, hlam_nonneg, hAlam_ge, hsum_lam_le_β⟩ :=
        exists_dual_packingPolytope hvalid_P
      have hsum_lam_lt : ∑ i : m, lam i < (1 + ε) / ε := by
        have h1_div : 1 / ε + 1 = (1 + ε) / ε := by field_simp [hε.ne']
        linarith [hsum_lam_le_β, Int.lt_floor_add_one β, hlarge, h1_div]
      have hsum_lam_ge_one : 1 ≤ ∑ i : m, lam i := by
        have hcj₀_cast : (1 : ℝ) ≤ (c j₀ : ℝ) := by exact_mod_cast hj₀_ge_one
        calc
          (1 : ℝ) ≤ (c j₀ : ℝ) := hcj₀_cast
          _ ≤ (Aᵀ *ᵥ lam) j₀ := hAlam_ge j₀
          _ = ∑ i : m, A i j₀ * lam i := rfl
          _ ≤ ∑ i : m, 1 * lam i :=
              Finset.sum_le_sum fun i _ ↦
                mul_le_mul_of_nonneg_right (hA_le_one i j₀) (hlam_nonneg i)
          _ = ∑ i : m, lam i := by simp
      have hsum_lam_pos : 0 < ∑ i : m, lam i := zero_lt_one.trans_le hsum_lam_ge_one
      let pFun : m → ℝ := fun i ↦ lam i / ∑ k : m, lam k
      let p : Convexity.StdSimplex ℝ m := stdSimplexMk pFun
        (fun i ↦ div_nonneg (hlam_nonneg i) hsum_lam_pos.le)
        (by dsimp [pFun]; rw [← Finset.sum_div, div_self hsum_lam_pos.ne'])
      let γ : ℝ := ε / (1 + ε)
      have hγ_pos : 0 < γ := by positivity
      have hp_cov (j : n) (hcj : c j ≠ 0) :
          γ ≤ ∑ i : m, Set.indicator {i : m | j ∈ rowNeighborhood A 1 i} p.weights i := by
        have hcj_ge : (1 : ℝ) ≤ (c j : ℝ) := by
          have h1cj : 1 ≤ c j := by have h0j : 0 ≤ c j := hc j; omega
          exact_mod_cast h1cj
        have hsum_ind :
            (∑ i : m, Set.indicator {i : m | j ∈ rowNeighborhood A 1 i} p.weights i) =
              (∑ i : m, A i j * lam i) / ∑ k : m, lam k := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rcases hA_bin i j with h0 | h1
          · have hnot : i ∉ {i' : m | j ∈ rowNeighborhood A 1 i'} := by
              change ¬ (1 ≤ A i j)
              rw [h0]
              norm_num
            rw [Set.indicator_of_notMem hnot, h0, zero_mul, zero_div]
          · have hmem : i ∈ {i' : m | j ∈ rowNeighborhood A 1 i'} := by
              change 1 ≤ A i j
              rw [h1]
            rw [Set.indicator_of_mem hmem, stdSimplexMk_weights, h1, one_mul]
        rw [hsum_ind]
        calc
          γ = 1 / ((1 + ε) / ε) := by dsimp [γ]; field_simp [hε.ne', h1e_pos.ne']
          _ ≤ 1 / ∑ k : m, lam k :=
              one_div_le_one_div_of_le hsum_lam_pos hsum_lam_lt.le
          _ ≤ (∑ i : m, A i j * lam i) / ∑ k : m, lam k :=
              div_le_div_of_nonneg_right (hcj_ge.trans (hAlam_ge j)) hsum_lam_pos.le
      have hvalid_hull :
          ∀ y ∈ integerHull (packingPolytope A), (fun j ↦ (c j : ℝ)) ⬝ᵥ y ≤ (⌊β⌋ : ℝ) := by
        intro y hy
        have hy_cg : y ∈ elemCGClosure (packingPolytope A) :=
          integerHull_subset_elemCGClosure (convex_packingPolytope A) hy
        exact (mem_elemCGClosure_iff.mp hy_cg).2 c β hvalid_P
      have hr_eq : ⌈1 / γ * Real.log (1 + 1 / ε)⌉₊ = r := by
        have hinv : 1 / γ = (1 + ε) / ε := by dsimp [γ]; field_simp [hε.ne', h1e_pos.ne']
        rw [hinv]
      exact valid_approx_cut_of_row_distribution hγ_pos hε hQ_nonneg hc hvalid_hull p hp_cov
        (hr_eq.symm ▸ hQ_nbh) x hx

private lemma fin7_cast_zmod13_injective :
    Function.Injective (fun k : Fin 7 ↦ (k.1 : ZMod 13)) := by
  intro k₁ k₂ h
  have hval := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at hval
  exact Fin.ext hval

private lemma natCeil_log_five_sixths :
    ⌈Real.log (1 + 1 / (5 / 6 : ℝ)) / (5 / 6 : ℝ)⌉₊ = 1 := by
  have harg : (1 : ℝ) + 1 / (5 / 6 : ℝ) = 11 / 5 := by norm_num
  rw [harg]
  have hexp_lb : (11 / 5 : ℝ) < Real.exp (5 / 6) := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 6) 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
    norm_num at hsum
    linarith
  have hlog_pos : 0 < Real.log (11 / 5) := Real.log_pos (by norm_num)
  have hlog_lt : Real.log (11 / 5) < 5 / 6 := by
    calc
      Real.log (11 / 5) < Real.log (Real.exp (5 / 6)) := Real.log_lt_log (by norm_num) hexp_lb
      _ = 5 / 6 := Real.log_exp (5 / 6)
  have hε_pos : (0 : ℝ) < 5 / 6 := by norm_num
  have hdiv_pos : 0 < Real.log (11 / 5) / (5 / 6) := div_pos hlog_pos hε_pos
  have hdiv_lt_one : Real.log (11 / 5) / (5 / 6) < 1 := (div_lt_one hε_pos).mpr hlog_lt
  exact le_antisymm (Nat.ceil_le.mpr (by simpa using hdiv_lt_one.le))
    (Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hdiv_pos).ne')

private lemma circulant13_col_sum (j : ZMod 13) :
    (∑ i : ZMod 13,
      if j ∈ (Finset.univ.image fun k : Fin 7 ↦ i + (k.1 : ZMod 13)) then (1 : ℝ) else 0) = 7 := by
  classical
  let colSet : Finset (ZMod 13) := Finset.univ.image fun k : Fin 7 ↦ j - (k.1 : ZMod 13)
  have hmem_col (i : ZMod 13) :
      j ∈ (Finset.univ.image fun k : Fin 7 ↦ i + (k.1 : ZMod 13)) ↔ i ∈ colSet := by
    simp only [colSet, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by rw [← hk]; ring⟩, fun ⟨k, hk⟩ ↦ ⟨k, by rw [← hk]; ring⟩⟩
  have hinj_col : Function.Injective (fun k : Fin 7 ↦ j - (k.1 : ZMod 13)) := by
    intro k₁ k₂ h
    have h' : j + -(k₁.1 : ZMod 13) = j + -(k₂.1 : ZMod 13) := by
      simpa [sub_eq_add_neg] using h
    exact fin7_cast_zmod13_injective (neg_inj.mp (add_left_cancel h'))
  have hcard_col : colSet.card = 7 := by
    rw [Finset.card_image_of_injective _ hinj_col, Finset.card_univ, Fintype.card_fin]
  simp_rw [hmem_col]
  rw [Finset.sum_boole, Finset.filter_univ_mem, hcard_col]
  norm_num

/-- Sharpness witness for the `(1 + ε)` factor in `subset_one_add_smul_elemCGClosure_of_binary`:
on `ZMod 13 → ℝ` at `ε = 5 / 6 > 0`, `⌈Real.log (1 + 1 / ε) / ε⌉₊ = 1` and the `13 × 13` circulant
`7`-uniform binary matrix `A` satisfies `packingPolytope A ⊆ [0, 1]^{ZMod 13}` and admits a convex
downward-monotone `1`-neighborhood-exact relaxation `Q` (`integerHull (packingPolytope A) ⊆ Q`,
`Q ⊆ {x | 0 ≤ x}`) for which `¬ (Q ⊆ (1 + ε) • elemCGClosure (packingPolytope A))`. -/
theorem not_forall_subset_one_add_smul_elemCGClosure_of_unshifted_r :
    ∃ (A : Matrix (ZMod 13) (ZMod 13) ℝ) (ε : ℝ) (Q : Set (ZMod 13 → ℝ)),
      (∀ i j, A i j = 0 ∨ A i j = 1) ∧
      packingPolytope A ⊆ Set.Icc 0 1 ∧
      0 < ε ∧
      Convex ℝ Q ∧
      IsDownwardMonotone Q ∧
      integerHull (packingPolytope A) ⊆ Q ∧
      Q ⊆ {x | 0 ≤ x} ∧
      IsNeighborhoodExact A 1 ⌈Real.log (1 + 1 / ε) / ε⌉₊ Q ∧
      ¬ (Q ⊆ (1 + ε) • elemCGClosure (packingPolytope A)) := by
  classical
  let rowSet (i : ZMod 13) : Finset (ZMod 13) :=
    Finset.univ.image fun k : Fin 7 ↦ i + (k.1 : ZMod 13)
  let A : Matrix (ZMod 13) (ZMod 13) ℝ :=
    Matrix.of fun i j ↦ if j ∈ rowSet i then 1 else 0
  have hA_bin : ∀ i j, A i j = 0 ∨ A i j = 1 := fun i j ↦ by
    dsimp only [A, Matrix.of_apply]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hA_nonneg : ∀ i j, 0 ≤ A i j := fun i j ↦ by
    rcases hA_bin i j with h0 | h1
    · simp [h0]
    · simp [h1]
  have hA_le_one : ∀ i j, A i j ≤ 1 := fun i j ↦ by
    rcases hA_bin i j with h0 | h1
    · simp [h0]
    · simp [h1]
  have hdiag_mem (j : ZMod 13) : j ∈ rowSet j :=
    Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, by simp⟩
  have hP_Icc : packingPolytope A ⊆ Set.Icc 0 1 := by
    intro x hx
    rcases mem_packingPolytope_iff.mp hx with ⟨hx0, hAx⟩
    refine ⟨hx0, fun j ↦ ?_⟩
    have h1 : A j j * x j ≤ (A *ᵥ x) j :=
      Finset.single_le_sum (fun k _ ↦ mul_nonneg (hA_nonneg j k) (hx0 k)) (Finset.mem_univ j)
    have hAjj : A j j = 1 := by simp [A, hdiag_mem j]
    rw [hAjj, one_mul] at h1
    exact h1.trans (hAx j)
  let ε : ℝ := 5 / 6
  have hε_pos : 0 < ε := by norm_num [ε]
  have hr_eq_one : ⌈Real.log (1 + 1 / ε) / ε⌉₊ = 1 := natCeil_log_five_sixths
  let Q : Set (ZMod 13 → ℝ) :=
    {x | 0 ≤ x ∧ ∀ T : Fin 1 → ZMod 13,
      Set.indicator (tupleNeighborhood A 1 T) x ∈
        convexHull ℝ {y ∈ packingPolytope A ∩ binaryPoints (ZMod 13) |
          Function.support y ⊆ tupleNeighborhood A 1 T}}
  have hQ_nonneg : Q ⊆ {x | 0 ≤ x} := fun _ hx ↦ hx.1
  have hQ_conv : Convex ℝ Q := by
    intro x hx y hy a b ha hb hab
    refine ⟨add_nonneg (smul_nonneg ha hx.1) (smul_nonneg hb hy.1), fun T ↦ ?_⟩
    have hind : Set.indicator (tupleNeighborhood A 1 T) (a • x + b • y) =
        a • Set.indicator (tupleNeighborhood A 1 T) x +
          b • Set.indicator (tupleNeighborhood A 1 T) y := by
      ext j
      by_cases hj : j ∈ tupleNeighborhood A 1 T <;> simp [hj]
    rw [hind]
    exact (convex_convexHull ℝ _) (hx.2 T) (hy.2 T) ha hb hab
  have hQ_down : IsDownwardMonotone Q := by
    intro x y hx hy0 hyx
    refine ⟨hy0, fun T ↦ ?_⟩
    exact isDownwardMonotone_convexHull_tupleNeighborhood hA_nonneg 1 T (hx.2 T)
      (fun j ↦ Set.indicator_nonneg (fun k _ ↦ hy0 k) j)
      (fun j ↦ by
        by_cases hj : j ∈ tupleNeighborhood A 1 T
        · simp [hj, hyx j]
        · simp [hj])
  have hhull_sub_Q : integerHull (packingPolytope A) ⊆ Q := by
    have hhull_nonneg : integerHull (packingPolytope A) ⊆ {x | 0 ≤ x} := fun x hx ↦
      (mem_packingPolytope_iff.mp (integerHull_subset_of_convex (convex_packingPolytope A) hx)).1
    have hhull_ind := (isNeighborhoodExact_iff_indicator_mem_convexHull hA_nonneg hP_Icc
      hhull_nonneg).mp (isNeighborhoodExact_integerHull_packingPolytope A 1 1)
    exact fun x hx ↦ ⟨hhull_nonneg hx, fun T ↦ hhull_ind T x hx⟩
  have hQ_nbh : IsNeighborhoodExact A 1 ⌈Real.log (1 + 1 / ε) / ε⌉₊ Q := by
    rw [hr_eq_one]
    exact isNeighborhoodExact_of_indicator_mem_convexHull fun T x hx ↦ hx.2 T
  refine ⟨A, ε, Q, hA_bin, hP_Icc, hε_pos, hQ_conv, hQ_down, hhull_sub_Q, hQ_nonneg, hQ_nbh, ?_⟩
  let x₀ : ZMod 13 → ℝ := fun _ ↦ 1 / 7
  have hx₀_mem_Q : x₀ ∈ Q := by
    refine ⟨fun _ ↦ by norm_num [x₀], fun T ↦ ?_⟩
    let i := T 0
    have hN_eq : tupleNeighborhood A 1 T = (rowSet i : Set (ZMod 13)) := by
      ext j
      simp only [mem_tupleNeighborhood_iff, Fin.exists_fin_one, Finset.mem_coe, A, Matrix.of_apply]
      by_cases hj : j ∈ rowSet (T 0) <;> simp [i, hj]
    rw [hN_eq]
    have hinj_shift : Function.Injective (fun k : Fin 7 ↦ i + (k.1 : ZMod 13)) :=
      fun k₁ k₂ h ↦ fin7_cast_zmod13_injective (add_left_cancel h)
    have hcomb :
        (∑ k : Fin 7, (1 / 7 : ℝ) •
          Set.indicator ({i + (k.1 : ZMod 13)} : Set (ZMod 13)) (1 : ZMod 13 → ℝ)) =
        Set.indicator (rowSet i : Set (ZMod 13)) x₀ := by
      ext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hj : j ∈ rowSet i
      · rw [Set.indicator_of_mem (Finset.mem_coe.mpr hj)]
        obtain ⟨k₀, _, hk₀⟩ := Finset.mem_image.mp hj
        rw [Finset.sum_eq_single k₀]
        · simp [x₀, ← hk₀]
        · intro k _ hkk₀
          have hne : j ≠ i + (k.1 : ZMod 13) := by
            rw [← hk₀]
            exact fun heq ↦ hkk₀ (hinj_shift heq.symm)
          simp [hne]
        · intro hk₀_mem
          exact False.elim (hk₀_mem (Finset.mem_univ k₀))
      · rw [Set.indicator_of_notMem (by simpa using hj)]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hne : j ≠ i + (k.1 : ZMod 13) := fun heq ↦
          hj (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, heq.symm⟩)
        simp [hne]
    rw [← hcomb]
    refine (convex_convexHull ℝ _).sum_mem (fun _ _ ↦ by norm_num) (by simp) fun k _ ↦ ?_
    refine subset_convexHull ℝ _ ⟨indicator_singleton_mem_packingPolytope_of_le_one
      (fun r ↦ hA_le_one r _), ?_⟩
    refine (support_indicator_subset _ _).trans ?_
    rw [Set.singleton_subset_iff, Finset.mem_coe]
    exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩
  have hP_sum_ub (y : ZMod 13 → ℝ) (hy : y ∈ packingPolytope A) :
      (fun _ : ZMod 13 ↦ ((1 : ℤ) : ℝ)) ⬝ᵥ y ≤ 13 / 7 := by
    rcases mem_packingPolytope_iff.mp hy with ⟨_, hAy⟩
    have h7 : 7 * (∑ j : ZMod 13, y j) ≤ 13 := by
      calc
        7 * (∑ j : ZMod 13, y j)
          = ∑ j : ZMod 13, (∑ i : ZMod 13, A i j) * y j := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              have hcol : ∑ i : ZMod 13, A i j = 7 := by
                convert circulant13_col_sum j using 2
                simp [A, rowSet]
              rw [hcol]
        _ = ∑ i : ZMod 13, (A *ᵥ y) i := by
              simp_rw [Finset.sum_mul]
              rw [Finset.sum_comm]
              rfl
        _ ≤ ∑ _ : ZMod 13, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hAy i
        _ = 13 := by simp
    have hdot_eq : (fun _ : ZMod 13 ↦ ((1 : ℤ) : ℝ)) ⬝ᵥ y = ∑ j : ZMod 13, y j := by
      simp [dotProduct]
    rw [hdot_eq]
    linarith
  intro hsub
  obtain ⟨z, hz_cg, hzx₀⟩ := hsub hx₀_mem_Q
  have hz_le_one : (fun _ : ZMod 13 ↦ ((1 : ℤ) : ℝ)) ⬝ᵥ z ≤ (⌊(13 / 7 : ℝ)⌋ : ℝ) :=
    (mem_elemCGClosure_iff.mp hz_cg).2 (fun _ ↦ 1) (13 / 7) hP_sum_ub
  have hfl_one : ⌊(13 / 7 : ℝ)⌋ = 1 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  rw [hfl_one, Int.cast_one] at hz_le_one
  have hx₀_sum : (fun _ : ZMod 13 ↦ ((1 : ℤ) : ℝ)) ⬝ᵥ x₀ = 13 / 7 := by
    simp [dotProduct, x₀]
    norm_num
  have hx₀_le : (fun _ : ZMod 13 ↦ ((1 : ℤ) : ℝ)) ⬝ᵥ x₀ ≤ 11 / 6 := by
    rw [← hzx₀, dotProduct_smul, smul_eq_mul]
    have h1e : 1 + ε = 11 / 6 := by norm_num [ε]
    linarith [mul_le_mul_of_nonneg_left hz_le_one (by positivity : 0 ≤ 1 + ε)]
  linarith [hx₀_sum, hx₀_le]

end BinaryRankOne

/-! ### Multiplicative approximation-factor reparameterization -/

section ApproxFactorReparam

/-- For `0 ≤ 1 + ε_tilde` and `1 ≤ t`, setting `ε = (1 + ε_tilde) ^ ((t : ℝ)⁻¹) - 1` yields
`(1 + ε) ^ t = 1 + ε_tilde`. -/
theorem one_add_rpow_inv_sub_one_pow_eq {ε_tilde : ℝ} (hε : 0 ≤ 1 + ε_tilde) {t : ℕ}
    (ht : 1 ≤ t) :
    (1 + ((1 + ε_tilde) ^ ((t : ℝ)⁻¹) - 1)) ^ t = 1 + ε_tilde := by
  have ht_ne : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp ht)
  rw [add_sub_cancel, ← Real.rpow_natCast, ← Real.rpow_mul hε, inv_mul_cancel₀ ht_ne,
    Real.rpow_one]

/-- Reparameterizing `(1 + ε) ^ t = 1 + ε_tilde` via `ε = (1 + ε_tilde) ^ ((t : ℝ)⁻¹) - 1` for
`0 < ε_tilde < (3 / 2) ^ t - 1` and `1 ≤ t` satisfies `0 < ε < 1 / 2` and `t * ε ≤ ε_tilde`. -/
theorem approx_factor_reparam {ε_tilde : ℝ} {t : ℕ} (hε_pos : 0 < ε_tilde)
    (hε_ub : ε_tilde < (3 / 2 : ℝ) ^ t - 1) (ht : 1 ≤ t) :
    let ε := (1 + ε_tilde) ^ ((t : ℝ)⁻¹) - 1
    0 < ε ∧ ε < 1 / 2 ∧ (1 + ε) ^ t = 1 + ε_tilde ∧ (t : ℝ) * ε ≤ ε_tilde := by
  dsimp only
  let ε : ℝ := (1 + ε_tilde) ^ ((t : ℝ)⁻¹) - 1
  have ht_pos : 0 < (t : ℝ) := Nat.cast_pos.mpr ht
  have hinv_pos : 0 < (t : ℝ)⁻¹ := inv_pos.mpr ht_pos
  have h1_lt : 1 < (1 + ε_tilde) ^ ((t : ℝ)⁻¹) :=
    Real.one_lt_rpow (by linarith) hinv_pos
  have hε_gt0 : 0 < ε := sub_pos.mpr h1_lt
  have hpow_eq : (1 + ε) ^ t = 1 + ε_tilde :=
    one_add_rpow_inv_sub_one_pow_eq (by linarith) ht
  have hε_lt_half : ε < 1 / 2 := by
    have hlt_pow : 1 + ε_tilde < (3 / 2 : ℝ) ^ t := by linarith
    have hrpow_lt :
        (1 + ε_tilde) ^ ((t : ℝ)⁻¹) < ((3 / 2 : ℝ) ^ t) ^ ((t : ℝ)⁻¹) :=
      Real.rpow_lt_rpow (by linarith) hlt_pow hinv_pos
    have h32_eq : ((3 / 2 : ℝ) ^ t) ^ ((t : ℝ)⁻¹) = 3 / 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_inv_cancel₀ ht_pos.ne',
        Real.rpow_one]
    linarith [hrpow_lt, h32_eq]
  have hmul_le : (t : ℝ) * ε ≤ ε_tilde := by
    have hbern : ∀ k : ℕ, 1 + (k : ℝ) * ε ≤ (1 + ε) ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        push_cast
        rw [pow_succ]
        have h1e0 : 0 ≤ 1 + ε := by linarith [hε_gt0]
        calc
          1 + ((k : ℝ) + 1) * ε
            = (1 + (k : ℝ) * ε) * (1 + ε) - (k : ℝ) * ε ^ 2 := by ring
          _ ≤ (1 + (k : ℝ) * ε) * (1 + ε) := sub_le_self _ (by positivity)
          _ ≤ (1 + ε) ^ k * (1 + ε) := mul_le_mul_of_nonneg_right ih h1e0
    linarith [hbern t, hpow_eq]
  exact ⟨hε_gt0, hε_lt_half, hpow_eq, hmul_le⟩

/-- Specialization of `approx_factor_reparam` when `0 < ε_tilde < 1 / 2` and `1 ≤ t`. -/
theorem approx_factor_reparam_of_lt_half {ε_tilde : ℝ} {t : ℕ} (hε_pos : 0 < ε_tilde)
    (hε_lt : ε_tilde < 1 / 2) (ht : 1 ≤ t) :
    let ε := (1 + ε_tilde) ^ ((t : ℝ)⁻¹) - 1
    0 < ε ∧ ε < 1 / 2 ∧ (1 + ε) ^ t = 1 + ε_tilde ∧ (t : ℝ) * ε ≤ ε_tilde := by
  refine approx_factor_reparam hε_pos ?_ ht
  have h32_mono : (3 / 2 : ℝ) ^ 1 ≤ (3 / 2 : ℝ) ^ t :=
    pow_le_pow_right₀ (by norm_num) ht
  linarith

end ApproxFactorReparam

/-! ### Inductive small-RHS reduction for covering Chvátal–Gomory closures -/

section CoveringInduction

/-- **Inductive small-right-hand-side reduction for upward-monotone covering closures.** Let `P` be
upward monotone, let `0 < ε`, let `1 ≤ t`, and let `Q ⊆ {x | 0 ≤ x}`. If
`(1 + ε) ^ (t - 1) • Q ⊆ iteratedCGClosure (t - 1) P` and every valid nonnegative integer-normal
covering inequality `⌈δ⌉ ≤ c_ℝ ⬝ᵥ y` of `iteratedCGClosure t P` with `⌈δ⌉ < (1 + ε) / ε` satisfies
`((1 + ε) ^ t)⁻¹ * ⌈δ⌉ ≤ c_ℝ ⬝ᵥ x` on `Q`, then `(1 + ε) ^ t • Q ⊆ iteratedCGClosure t P`. -/
theorem smul_subset_iteratedCGClosure_covering_of_small_rhs {n : Type*} [Fintype n]
    {P : Set (n → ℝ)} (hP_up : IsUpwardMonotone P) {ε : ℝ} (hε : 0 < ε) {t : ℕ} (ht : 1 ≤ t)
    {Q : Set (n → ℝ)} (hQ_nonneg : Q ⊆ {x | 0 ≤ x})
    (hi : (1 + ε) ^ (t - 1) • Q ⊆ iteratedCGClosure (t - 1) P)
    (hii : ∀ (c : n → ℤ) (δ : ℝ), 0 ≤ c →
      (∀ y ∈ iteratedCGClosure t P, (⌈δ⌉ : ℝ) ≤ (fun j ↦ (c j : ℝ)) ⬝ᵥ y) →
      (⌈δ⌉ : ℝ) < (1 + ε) / ε →
      ∀ x ∈ Q, ((1 + ε) ^ t)⁻¹ * (⌈δ⌉ : ℝ) ≤ (fun j ↦ (c j : ℝ)) ⬝ᵥ x) :
    (1 + ε) ^ t • Q ⊆ iteratedCGClosure t P := by
  rintro _ ⟨x, hx, rfl⟩
  let S : Set (n → ℝ) := iteratedCGClosure (t - 1) P
  have ht_eq : t = (t - 1) + 1 := (Nat.sub_add_cancel ht).symm
  have hSt_eq : iteratedCGClosure t P = elemCGClosure S := by
    conv_lhs => rw [ht_eq, iteratedCGClosure_succ']
  rw [hSt_eq]
  have hS_up : IsUpwardMonotone S := isUpwardMonotone_iteratedCGClosure hP_up (t - 1)
  have h1e_pos : 0 < 1 + ε := by linarith
  have ha_pos : 0 < (1 + ε) ^ t := pow_pos h1e_pos t
  have hpow_split : (1 + ε) ^ t = (1 + ε) * (1 + ε) ^ (t - 1) := by
    conv_lhs => rw [ht_eq, pow_succ']
  let z : n → ℝ := (1 + ε) ^ (t - 1) • x
  have hz_mem_S : z ∈ S := hi ⟨x, hx, rfl⟩
  have hx0 : 0 ≤ x := hQ_nonneg hx
  have hz0 : 0 ≤ z := fun j ↦ mul_nonneg (pow_nonneg h1e_pos.le (t - 1)) (hx0 j)
  have hsmul_eq : (1 + ε) ^ t • x = (1 + ε) • z := by
    ext j
    simp [z, hpow_split, mul_assoc]
  have hmem_S : (1 + ε) ^ t • x ∈ S := by
    rw [hsmul_eq]
    exact hS_up hz_mem_S fun j ↦ by
      have : 0 ≤ ε * z j := mul_nonneg hε.le (hz0 j)
      dsimp only [Pi.smul_apply, smul_eq_mul]
      linarith
  refine (mem_elemCGClosure_iff_covering hS_up).mpr ⟨hmem_S, fun c δ hc hvalid ↦ ?_⟩
  have hvalid_t : ∀ y ∈ iteratedCGClosure t P, (⌈δ⌉ : ℝ) ≤ (fun j ↦ (c j : ℝ)) ⬝ᵥ y := by
    rw [hSt_eq]
    exact fun y hy ↦ ((mem_elemCGClosure_iff_covering hS_up).mp hy).2 c δ hc hvalid
  rw [dotProduct_smul, smul_eq_mul]
  by_cases hsmall : (⌈δ⌉ : ℝ) < (1 + ε) / ε
  · have hcx := hii c δ hc hvalid_t hsmall x hx
    calc
      (⌈δ⌉ : ℝ) = (1 + ε) ^ t * (((1 + ε) ^ t)⁻¹ * (⌈δ⌉ : ℝ)) :=
        (mul_inv_cancel_left₀ ha_pos.ne' _).symm
      _ ≤ (1 + ε) ^ t * ((fun j ↦ (c j : ℝ)) ⬝ᵥ x) :=
        mul_le_mul_of_nonneg_left hcx ha_pos.le
  · push Not at hsmall
    have h1e_le : 1 + ε ≤ ε * (⌈δ⌉ : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hsmall hε.le
      rwa [mul_div_cancel₀ _ hε.ne'] at hmul
    have hceil_le : (⌈δ⌉ : ℝ) ≤ (1 + ε) * ((⌈δ⌉ : ℝ) - 1) := by linarith
    have hsub_le_δ : (⌈δ⌉ : ℝ) - 1 ≤ δ := by linarith [Int.ceil_lt_add_one δ]
    have hceil_le_δ : (⌈δ⌉ : ℝ) ≤ (1 + ε) * δ :=
      hceil_le.trans (mul_le_mul_of_nonneg_left hsub_le_δ h1e_pos.le)
    have hcz : δ ≤ (1 + ε) ^ (t - 1) * ((fun j ↦ (c j : ℝ)) ⬝ᵥ x) := by
      simpa [z, dotProduct_smul, smul_eq_mul] using hvalid z hz_mem_S
    calc
      (⌈δ⌉ : ℝ) ≤ (1 + ε) * δ := hceil_le_δ
      _ ≤ (1 + ε) * ((1 + ε) ^ (t - 1) * ((fun j ↦ (c j : ℝ)) ⬝ᵥ x)) :=
          mul_le_mul_of_nonneg_left hcz h1e_pos.le
      _ = (1 + ε) ^ t * ((fun j ↦ (c j : ℝ)) ⬝ᵥ x) := by rw [← mul_assoc, ← hpow_split]

/-- Specialization of `smul_subset_iteratedCGClosure_covering_of_small_rhs` to
`coveringPolyhedron A b` for a nonnegative constraint matrix `A : Matrix m n ℝ`. -/
theorem smul_subset_iteratedCGClosure_coveringPolyhedron_of_small_rhs {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} (hA : ∀ i j, 0 ≤ A i j) (b : m → ℝ) {ε : ℝ} (hε : 0 < ε)
    {t : ℕ} (ht : 1 ≤ t) {Q : Set (n → ℝ)}
    (hi : (1 + ε) ^ (t - 1) • Q ⊆ iteratedCGClosure (t - 1) (coveringPolyhedron A b))
    (hii : ∀ (c : n → ℤ) (δ : ℝ), 0 ≤ c →
      (∀ y ∈ iteratedCGClosure t (coveringPolyhedron A b),
        (⌈δ⌉ : ℝ) ≤ (fun j ↦ (c j : ℝ)) ⬝ᵥ y) →
      (⌈δ⌉ : ℝ) < (1 + ε) / ε →
      ∀ x ∈ Q, ((1 + ε) ^ t)⁻¹ * (⌈δ⌉ : ℝ) ≤ (fun j ↦ (c j : ℝ)) ⬝ᵥ x) :
    (1 + ε) ^ t • Q ⊆ iteratedCGClosure t (coveringPolyhedron A b) := by
  have hQ_nonneg : Q ⊆ {x | 0 ≤ x} := by
    intro x hx
    have hpos : 0 < (1 + ε) ^ (t - 1) := pow_pos (by linarith) (t - 1)
    have hmem : (1 + ε) ^ (t - 1) • x ∈ coveringPolyhedron A b :=
      iteratedCGClosure_subset (hi ⟨x, hx, rfl⟩)
    have hsmul0 : 0 ≤ (1 + ε) ^ (t - 1) • x := (mem_coveringPolyhedron_iff.mp hmem).1
    intro j
    have hj : 0 ≤ (1 + ε) ^ (t - 1) * x j := hsmul0 j
    exact nonneg_of_mul_nonneg_right hj hpos
  exact smul_subset_iteratedCGClosure_covering_of_small_rhs
    (isUpwardMonotone_coveringPolyhedron hA b) hε ht hQ_nonneg hi hii

/-- Sharpness witness for the `-t` exponent in
`smul_subset_iteratedCGClosure_covering_of_small_rhs`: on `Fin 1 → ℝ`, the covering polyhedron
`P = coveringPolyhedron 1 1 = {x | 1 ≤ x 0}` is nonempty, convex, upward monotone, and satisfies
`integerHull P = P` and `iteratedCGClosure t P = P` for every `t ≥ 1`, yet for every `ε > 0` no
relaxation `Q` containing `integerHull P` satisfies the positive-exponent inequality
`(1 + ε) ^ t * ⌈δ⌉ ≤ c_ℝ ⬝ᵥ x` on small-RHS cuts `⌈δ⌉ < (1 + ε) / ε`. -/
theorem not_exists_covering_relaxation_with_pos_exp_small_rhs {ε : ℝ} (hε : 0 < ε)
    {t : ℕ} (ht : 1 ≤ t) :
    let P : Set (Fin 1 → ℝ) := coveringPolyhedron (1 : Matrix (Fin 1) (Fin 1) ℝ) 1
    P.Nonempty ∧
      Convex ℝ P ∧
      IsUpwardMonotone P ∧
      integerHull P = P ∧
      iteratedCGClosure t P = P ∧
      ¬ ∃ Q : Set (Fin 1 → ℝ),
        integerHull P ⊆ Q ∧
        ∀ (c : Fin 1 → ℤ) (δ : ℝ), 0 ≤ c →
          (∀ y ∈ iteratedCGClosure t P, (⌈δ⌉ : ℝ) ≤ (fun j ↦ (c j : ℝ)) ⬝ᵥ y) →
          (⌈δ⌉ : ℝ) < (1 + ε) / ε →
          ∀ x ∈ Q, (1 + ε) ^ t * (⌈δ⌉ : ℝ) ≤ (fun j ↦ (c j : ℝ)) ⬝ᵥ x := by
  dsimp only
  let P : Set (Fin 1 → ℝ) := coveringPolyhedron (1 : Matrix (Fin 1) (Fin 1) ℝ) 1
  have hmem_P (x : Fin 1 → ℝ) : x ∈ P ↔ 1 ≤ x 0 := by
    rw [mem_coveringPolyhedron_iff, Matrix.one_mulVec]
    refine ⟨fun h ↦ h.2 0, fun h1 ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩⟩
    · rw [Subsingleton.elim i 0]; change 0 ≤ x 0; linarith
    · rw [Subsingleton.elim i 0]; exact h1
  have h1_mem_P : (1 : Fin 1 → ℝ) ∈ P := (hmem_P 1).mpr le_rfl
  have hP_conv : Convex ℝ P := convex_coveringPolyhedron 1 1
  have hP_up : IsUpwardMonotone P := by
    refine isUpwardMonotone_coveringPolyhedron (fun i j ↦ ?_) 1
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    exact zero_le_one
  have hhull_eq : integerHull P = P := by
    refine Set.Subset.antisymm (integerHull_subset_of_convex hP_conv) fun x hx ↦ ?_
    have hx1 : 1 ≤ x 0 := (hmem_P x).mp hx
    let m : ℤ := ⌊x 0⌋
    have hm_ge : 1 ≤ m := Int.le_floor.mpr (by simpa using hx1)
    let u : Fin 1 → ℝ := fun _ ↦ (m : ℝ)
    let v : Fin 1 → ℝ := fun _ ↦ ((m + 1 : ℤ) : ℝ)
    have hu1 : (1 : ℝ) ≤ u 0 := by dsimp [u]; exact_mod_cast hm_ge
    have hv1 : (1 : ℝ) ≤ v 0 := by dsimp [v]; exact_mod_cast (by omega : (1 : ℤ) ≤ m + 1)
    have hu_hull : u ∈ integerHull P :=
      inter_intPoints_subset_integerHull P ⟨(hmem_P u).mpr hu1, intCast_mem_intPoints _⟩
    have hv_hull : v ∈ integerHull P :=
      inter_intPoints_subset_integerHull P ⟨(hmem_P v).mpr hv1, intCast_mem_intPoints _⟩
    let f : ℝ := x 0 - (m : ℝ)
    have hf0 : 0 ≤ f := sub_nonneg.mpr (Int.floor_le (x 0))
    have h1f0 : 0 ≤ 1 - f := by
      dsimp only [f, m]
      linarith [Int.lt_floor_add_one (x 0)]
    have hcomb : (1 - f) • u + f • v = x := by
      ext i
      rw [Subsingleton.elim i 0]
      simp only [u, v, f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_one]
      ring
    rw [← hcomb]
    exact (convex_integerHull P) hu_hull hv_hull h1f0 hf0 (sub_add_cancel 1 f)
  have hcg_eq : iteratedCGClosure t P = P :=
    Set.Subset.antisymm iteratedCGClosure_subset
      (hhull_eq.symm.subset.trans (integerHull_subset_iteratedCGClosure t hP_conv))
  refine ⟨⟨1, h1_mem_P⟩, hP_conv, hP_up, hhull_eq, hcg_eq, ?_⟩
  rintro ⟨Q, hQ_hull, hQ_pos⟩
  have h1_mem_Q : (1 : Fin 1 → ℝ) ∈ Q := hQ_hull (hhull_eq.symm ▸ h1_mem_P)
  have hceil1 : (⌈(1 : ℝ)⌉ : ℝ) = 1 := by simp
  have hvalid1 :
      ∀ y ∈ iteratedCGClosure t P, (⌈(1 : ℝ)⌉ : ℝ) ≤ (fun _ : Fin 1 ↦ ((1 : ℤ) : ℝ)) ⬝ᵥ y := by
    intro y hy
    rw [hcg_eq] at hy
    simpa [dotProduct] using (hmem_P y).mp hy
  have hsmall1 : (⌈(1 : ℝ)⌉ : ℝ) < (1 + ε) / ε := by
    rw [hceil1]
    have hdiv : (1 + ε) / ε = 1 / ε + 1 := by field_simp [hε.ne']
    rw [hdiv]
    have : 0 < 1 / ε := by positivity
    linarith
  have hineq := hQ_pos (fun _ ↦ 1) 1 (fun _ ↦ zero_le_one) hvalid1 hsmall1 1 h1_mem_Q
  simp only [hceil1, mul_one, dotProduct, Finset.univ_unique, Fin.default_eq_zero, Int.cast_one,
    Pi.one_apply, Finset.sum_singleton] at hineq
  have hpow_gt : 1 < (1 + ε) ^ t := one_lt_pow₀ (by linarith) (Nat.one_le_iff_ne_zero.mp ht)
  linarith

end CoveringInduction

end Papers.arxiv_2607_09222
