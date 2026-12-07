module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Mousavi, Morteza Kimiaei, Saman
   Babaie-Kafaki, Vyacheslav Kungurtsev, "An efficient penalty decomposition algorithm for
   minimization over sparse symmetric sets", arXiv:2601.12383v1, https://arxiv.org/abs/2601.12383v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_12383.Defs

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Preliminary Theory: Sparsity Geometry, Stationarity, Normal Cones, and PD-QN Subproblems

Foundational lemmas and characterizations for Section 2 (`PDQN.tex` lines 454-784) and
Section 3.1 (`PDQN.tex` lines 840-877, 990-993) of `arXiv:2601.12383v1` using standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Support, symmetry, and restriction helpers**: `isClosed_supportSubspace`,
  `cardinalitySet_isClosed`, `permuteVec_comp`, `permuteVec_symm`, `permuteVec_norm`,
  `signFlipVec_norm`, `signFlipVec_self`, `restrictSet_isClosed`, `restrictSet_convex`,
  `restrictSet_nonempty_of_subset`, `exists_superSupport_of_mem_cardinalitySet`,
  `exists_isSortingPerm`.
- **Convex stationarity**: `isConvexStationary_iff_metricProj`,
  `isConvexStationary_iff_metricProj_one`.
- **Sparsity stationarity hierarchy**: `isBasicFeasible_iff_metricProj`,
  `isBasicFeasible_of_isLStationary`, `isBasicFeasible_of_isLocalMinOn`,
  `isLuZhangStationary_of_isBasicFeasible_univ`,
  `isBasicFeasible_univ_iff_isLuZhangStationary_of_l0Norm_eq`,
  `exists_isLuZhangStationary_not_isBasicFeasible_univ`,
  `exists_isBasicFeasible_not_isLuZhangStationary`.
- **Normal cones of `C_s` and convex `C`**: `mem_innerFrechetNormalCone_cardinalitySet_iff`,
  `innerFrechetNormalCone_cardinalitySet_eq_zero_of_lt`,
  `mem_innerLimitingNormalCone_cardinalitySet_iff`,
  `innerLimitingNormalCone_cardinalitySet_eq_frechet_of_eq`,
  `not_innerLimitingNormalCone_cardinalitySet_eq_frechet`,
  `innerFrechetNormalCone_eq_convexNormalCone`,
  `innerLimitingNormalCone_eq_innerFrechetNormalCone_of_convex`.
- **Cone continuity and `CC-S`/`CC-M`**: `hasConeContinuityProperty_of_isClosed_convex`,
  `lem_CCP_symmetric`, `lem_CCP_type2Symmetric`, `isCCMStationary_of_isCCSStationary`.
- **Section 3.1 `(P_x)` and `(P_y)` subproblems**: `pdqnModel_x_expansion`,
  `hasGradientAt_pdqnModel_x`, `strongConvexOn_pdqnModel_x`, `isMinOn_pdqnModel_x_iff`,
  `pdqnModel_x_sub_min_le_grad_sq`, `existsUnique_isMinOn_pdqnModel_x`,
  `pdqnModel_x_min_linear_eq`, `norm_xMin_le_of_isMinOn_pdqnModel`,
  `isMinOn_pdqnModel_y_iff_norm_sq`, `isMinOn_pdqnModel_y_iff_metricProj`,
  `exists_isPDQNInnerStep`.
-/

public section

open Filter Set
open scoped Topology InnerProductSpace

namespace Papers.arxiv_2601_12383

/-! ### Support, Symmetry, and Coordinate Restriction Helpers -/

section SupportSymmetryRestriction

variable {n : ℕ}

/-- Any support subspace `S_L` is closed in `EuclideanSpace ℝ (Fin n)`. -/
theorem isClosed_supportSubspace (L : Finset (Fin n)) :
    IsClosed (supportSubspace L : Set (EuclideanSpace ℝ (Fin n))) := by
  have heq :
      (supportSubspace L : Set (EuclideanSpace ℝ (Fin n))) =
        ⋂ i : {i : Fin n // i ∉ L}, {v | v i.1 = 0} := by
    ext v
    simp only [SetLike.mem_coe, mem_supportSubspace_iff, Set.mem_iInter, Subtype.forall,
      Set.mem_ofPred_eq]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_eq (EuclideanSpace.proj i.1).continuous continuous_const

/-- `supportSet` is monotone in small metric balls around `x`. -/
theorem supportSet_subset_of_norm_sub_lt {x y : EuclideanSpace ℝ (Fin n)}
    (hne : (supportSet x).Nonempty)
    (hy : ‖y - x‖ < (supportSet x).inf' hne fun i ↦ |x i|) :
    supportSet x ⊆ supportSet y := by
  intro i hi
  rw [mem_supportSet_iff]
  have h1 : |y i - x i| ≤ ‖y - x‖ := PiLp.norm_apply_le (y - x) i
  have h2 : (supportSet x).inf' hne (fun j ↦ |x j|) ≤ |x i| :=
    Finset.inf'_le (fun j ↦ |x j|) hi
  intro hy0
  have hlt : |x i| < |x i| := by
    calc |x i| = |y i - x i| := by rw [hy0, zero_sub, abs_neg]
      _ ≤ ‖y - x‖ := h1
      _ < (supportSet x).inf' hne (fun j ↦ |x j|) := hy
      _ ≤ |x i| := h2
  exact lt_irrefl _ hlt

/-- The sparsity set `C_s = {x ∈ ℝ^n | ‖x‖_0 ≤ s}` is closed. -/
theorem cardinalitySet_isClosed (n s : ℕ) : IsClosed (cardinalitySet n s) := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro x hx
  rw [Set.mem_compl_iff, mem_cardinalitySet_iff, not_le] at hx
  have hne : (supportSet x).Nonempty := by
    rw [← Finset.card_pos, card_supportSet_eq_l0Norm]; omega
  refine ⟨(supportSet x).inf' hne fun i ↦ |x i|,
    (Finset.lt_inf'_iff _).2 fun i hi ↦ abs_pos.mpr (mem_supportSet_iff.1 hi), fun y hy ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hy
  rw [Set.mem_compl_iff, mem_cardinalitySet_iff, not_le, ← card_supportSet_eq_l0Norm]
  rw [← card_supportSet_eq_l0Norm] at hx
  exact lt_of_lt_of_le hx (Finset.card_le_card (supportSet_subset_of_norm_sub_lt hne hy))

/-- Every vector embedded via `coordEmbed L` has support contained in `L`. -/
theorem supportSet_coordEmbed_subset (L : Finset (Fin n))
    (w : EuclideanSpace ℝ {i : Fin n // i ∈ L}) :
    supportSet (coordEmbed L w) ⊆ L := by
  intro i hi
  rw [mem_supportSet_iff, coordEmbed_apply] at hi
  by_contra hiL
  exact hi (dite_eq_right hiL)

/-- Every vector embedded via `coordEmbed L` with `L.card ≤ s` lies in `C_s`. -/
theorem coordEmbed_mem_cardinalitySet {s : ℕ} (L : Finset (Fin n)) (hL : L.card ≤ s)
    (w : EuclideanSpace ℝ {i : Fin n // i ∈ L}) :
    coordEmbed L w ∈ cardinalitySet n s := by
  rw [mem_cardinalitySet_iff, ← card_supportSet_eq_l0Norm]
  exact (Finset.card_le_card (supportSet_coordEmbed_subset L w)).trans hL

/-- Identity permutation acts trivially under `permuteVec`. -/
@[simp]
theorem permuteVec_one (x : EuclideanSpace ℝ (Fin n)) : permuteVec 1 x = x := by
  ext i; simp [permuteVec_apply]

/-- Composition rule `permuteVec σ (permuteVec π x) = permuteVec (π * σ) x`. -/
theorem permuteVec_comp (σ π : Equiv.Perm (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    permuteVec σ (permuteVec π x) = permuteVec (π * σ) x := by
  ext i; simp [permuteVec_apply, Equiv.Perm.mul_apply]

/-- Left-inverse permutation cancels `permuteVec`. -/
@[simp]
theorem permuteVec_symm (π : Equiv.Perm (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    permuteVec π⁻¹ (permuteVec π x) = x := by
  rw [permuteVec_comp, mul_inv_cancel, permuteVec_one]

/-- Right-inverse permutation cancels `permuteVec`. -/
@[simp]
theorem permuteVec_apply_symm (π : Equiv.Perm (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    permuteVec π (permuteVec π⁻¹ x) = x := by
  rw [permuteVec_comp, inv_mul_cancel, permuteVec_one]

/-- `permuteVec π` preserves Euclidean norms. -/
@[simp]
theorem permuteVec_norm (π : Equiv.Perm (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    ‖permuteVec π x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp only [permuteVec_apply]
  exact Equiv.sum_comp π fun i ↦ ‖x i‖ ^ 2

/-- `permuteVec π` preserves inner products. -/
theorem permuteVec_inner (π : Equiv.Perm (Fin n)) (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪permuteVec π x, permuteVec π y⟫_ℝ = ⟪x, y⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, permuteVec_apply]
  exact Equiv.sum_comp π fun i ↦ y i * x i

/-- Sign-flipping by `σ : Fin n → {-1, 1}` preserves Euclidean norms. -/
theorem signFlipVec_norm {σ : Fin n → ℝ} (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖signFlipVec σ x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [signFlipVec_apply]
  rcases hσ i with hi | hi <;> simp [hi]

/-- Sign-flipping by `σ : Fin n → {-1, 1}` is an involution. -/
theorem signFlipVec_self {σ : Fin n → ℝ} (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (x : EuclideanSpace ℝ (Fin n)) :
    signFlipVec σ (signFlipVec σ x) = x := by
  ext i; rw [signFlipVec_apply, signFlipVec_apply]
  rcases hσ i with hi | hi <;> simp [hi]

/-- Componentwise absolute value preserves Euclidean norms. -/
@[simp]
theorem absVec_norm (x : EuclideanSpace ℝ (Fin n)) : ‖absVec x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [absVec_apply]

/-- Restriction `restrictSet C L` of a closed set `C` is closed. -/
theorem restrictSet_isClosed {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsClosed C)
    (L : Finset (Fin n)) :
    IsClosed (restrictSet C L) := by
  have heq : restrictSet C L = (coordEmbed L) ⁻¹' C := by
    ext w; rw [mem_restrictSet_iff, Set.mem_preimage]
  rw [heq]; exact hC.preimage (coordEmbed L).continuous

/-- Restriction `restrictSet C L` of a convex set `C` is convex. -/
theorem restrictSet_convex {C : Set (EuclideanSpace ℝ (Fin n))} (hC : Convex ℝ C)
    (L : Finset (Fin n)) :
    Convex ℝ (restrictSet C L) := by
  have heq : restrictSet C L = (coordEmbed L).toLinearMap ⁻¹' C := by
    ext w; rw [mem_restrictSet_iff, Set.mem_preimage]; rfl
  rw [heq]; exact hC.linear_preimage (coordEmbed L).toLinearMap

/-- If `y ∈ C` and `supportSet y ⊆ L`, then `coordRestrict L y ∈ restrictSet C L`. -/
theorem coordRestrict_mem_restrictSet {C : Set (EuclideanSpace ℝ (Fin n))}
    {L : Finset (Fin n)} {y : EuclideanSpace ℝ (Fin n)} (hyC : y ∈ C)
    (hyL : supportSet y ⊆ L) :
    coordRestrict L y ∈ restrictSet C L := by
  rw [mem_restrictSet_iff, coordEmbed_coordRestrict_of_subset hyL]; exact hyC

/-- If `y ∈ C` and `supportSet y ⊆ L`, then `restrictSet C L` is nonempty. -/
theorem restrictSet_nonempty_of_subset {C : Set (EuclideanSpace ℝ (Fin n))}
    {L : Finset (Fin n)} {y : EuclideanSpace ℝ (Fin n)} (hyC : y ∈ C)
    (hyL : supportSet y ⊆ L) :
    (restrictSet C L).Nonempty :=
  ⟨coordRestrict L y, coordRestrict_mem_restrictSet hyC hyL⟩

/-- Every `y ∈ C_s` with `s ≤ n` admits a super support `L` of cardinality `s`. -/
theorem exists_superSupport_of_mem_cardinalitySet {s : ℕ} (hs : s ≤ n)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ cardinalitySet n s) :
    ∃ L : Finset (Fin n), IsSuperSupport s y L := by
  rw [mem_cardinalitySet_iff, ← card_supportSet_eq_l0Norm] at hy
  have hcard : s - (supportSet y).card ≤ (Finset.univ \ supportSet y).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨K, hKsub, hKcard⟩ := Finset.exists_subset_card_eq hcard
  have hdisj : Disjoint (supportSet y) K :=
    Finset.disjoint_left.2 fun i hi hiK ↦ (Finset.mem_sdiff.1 (hKsub hiK)).2 hi
  refine ⟨supportSet y ∪ K, ?_⟩
  rw [isSuperSupport_def]
  exact ⟨Finset.subset_union_left, by rw [Finset.card_union_of_disjoint hdisj, hKcard]; omega⟩

/-- Every vector `x : EuclideanSpace ℝ (Fin n)` admits a sorting permutation. -/
theorem exists_isSortingPerm (x : EuclideanSpace ℝ (Fin n)) :
    ∃ π : Equiv.Perm (Fin n), IsSortingPerm x π := by
  refine ⟨Tuple.sortDesc x, ?_⟩
  rw [isSortingPerm_def]
  exact Tuple.antitone_sortDesc x

end SupportSymmetryRestriction

/-! ### Smooth Convex-Constrained Stationarity -/

section ConvexStationarity

variable {n : ℕ}

private lemma forall_inner_nonneg_iff_metricProj {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {C : Set E} (hne : C.Nonempty)
    (hclosed : IsClosed C) (hconv : Convex ℝ C) (v x : E) :
    (x ∈ C ∧ ∀ y ∈ C, 0 ≤ ⟪v, y - x⟫_ℝ) ↔
      ∀ Lstep : ℝ, 0 < Lstep → Optimization.metricProj C (x - (1 / Lstep) • v) = x := by
  constructor
  · rintro ⟨hx, hvi⟩ Lstep hL
    have hpos : 0 < 1 / Lstep := div_pos zero_lt_one hL
    refine ((Optimization.eq_metricProj_iff hne hclosed hconv).2 ⟨hx, fun y hy ↦ ?_⟩).symm
    have hsub : x - (1 / Lstep) • v - x = -(1 / Lstep) • v := by module
    rw [hsub, neg_smul, inner_neg_left, real_inner_smul_left, neg_nonpos]
    exact mul_nonneg hpos.le (hvi y hy)
  · intro hproj
    have h1 := (hproj 1 zero_lt_one).symm
    rw [Optimization.eq_metricProj_iff hne hclosed hconv] at h1
    refine ⟨h1.1, fun y hy ↦ ?_⟩
    have hle := h1.2 y hy
    simp only [div_one, one_smul, sub_sub_cancel_left, inner_neg_left, neg_nonpos] at hle
    exact hle

/-- Convex stationarity `IsConvexStationary C g x` holds iff `x` is a fixed point of
`P_C(x - (1 / Lstep) g(x))` for every `Lstep > 0`. -/
theorem isConvexStationary_iff_metricProj {C : Set (EuclideanSpace ℝ (Fin n))}
    (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    IsConvexStationary C g x ↔
      ∀ Lstep : ℝ, 0 < Lstep → Optimization.metricProj C (x - (1 / Lstep) • g x) = x := by
  rw [isConvexStationary_def]
  exact forall_inner_nonneg_iff_metricProj hne hclosed hconv (g x) x

/-- Convex stationarity `IsConvexStationary C g x` holds iff `x` is a projected-gradient fixed
point for some step size `Lstep > 0`. -/
theorem isConvexStationary_iff_exists_metricProj {C : Set (EuclideanSpace ℝ (Fin n))}
    (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    IsConvexStationary C g x ↔
      ∃ Lstep : ℝ, 0 < Lstep ∧ Optimization.metricProj C (x - (1 / Lstep) • g x) = x := by
  refine ⟨fun h ↦ ⟨1, zero_lt_one,
    (isConvexStationary_iff_metricProj hne hclosed hconv g x).1 h 1 zero_lt_one⟩, ?_⟩
  rintro ⟨Lstep, hL, hproj⟩
  have hpos : 0 < 1 / Lstep := div_pos zero_lt_one hL
  have h' := hproj.symm
  rw [Optimization.eq_metricProj_iff hne hclosed hconv] at h'
  rw [isConvexStationary_def]
  refine ⟨h'.1, fun y hy ↦ ?_⟩
  have hle := h'.2 y hy
  have hsub : x - (1 / Lstep) • g x - x = -(1 / Lstep) • g x := by module
  rw [hsub, neg_smul, inner_neg_left, real_inner_smul_left, neg_nonpos] at hle
  exact nonneg_of_mul_nonneg_right hle hpos

/-- Convex stationarity `IsConvexStationary C g x` in unit-step `metricProj` form. -/
theorem isConvexStationary_iff_metricProj_one {C : Set (EuclideanSpace ℝ (Fin n))}
    (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    IsConvexStationary C g x ↔ x ∈ C ∧ Optimization.metricProj C (x - g x) = x := by
  rw [isConvexStationary_iff_metricProj hne hclosed hconv]
  refine ⟨fun h ↦ ?_, fun ⟨hx, h1⟩ ↦ ?_⟩
  · have h1 := h 1 zero_lt_one
    rw [div_one, one_smul] at h1
    exact ⟨h1 ▸ Optimization.metricProj_mem hne hclosed hconv (x - g x), h1⟩
  · have h' := h1.symm
    rw [Optimization.eq_metricProj_iff hne hclosed hconv] at h'
    refine (forall_inner_nonneg_iff_metricProj hne hclosed hconv (g x) x).1 ⟨hx, fun y hy ↦ ?_⟩
    have hle := h'.2 y hy
    simp only [sub_sub_cancel_left, inner_neg_left, neg_nonpos] at hle
    exact hle

end ConvexStationarity

/-! ### Sparsity Stationarity Hierarchy -/

section SparsityStationarity

variable {n : ℕ}

private lemma inner_restrictGrad_eq {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {L : Finset (Fin n)} {x y : EuclideanSpace ℝ (Fin n)}
    (hx : supportSet x ⊆ L) (hy : supportSet y ⊆ L) :
    ⟪restrictGrad g L x, coordRestrict L y - coordRestrict L x⟫_ℝ = ⟪g x, y - x⟫_ℝ := by
  rw [restrictGrad_def, ← map_sub, inner_coordRestrict_eq_inner_coordEmbed]
  have hsub : supportSet (y - x) ⊆ L := by
    rw [supportSet_subset_iff_mem_supportSubspace]
    exact (supportSubspace L).sub_mem
      (supportSet_subset_iff_mem_supportSubspace.1 hy)
      (supportSet_subset_iff_mem_supportSubspace.1 hx)
  rw [coordEmbed_coordRestrict_of_subset hsub]

/-- Characterization of `IsBasicFeasible` via coordinate-restricted `Optimization.metricProj`. -/
theorem isBasicFeasible_iff_metricProj {C : Set (EuclideanSpace ℝ (Fin n))}
    (hclosed : IsClosed C) (hconv : Convex ℝ C) (s : ℕ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    IsBasicFeasible C s g x ↔
      x ∈ C ∩ cardinalitySet n s ∧
        ∀ L : Finset (Fin n), IsSuperSupport s x L → ∀ Lstep : ℝ, 0 < Lstep →
          coordRestrict L x =
            Optimization.metricProj (restrictSet C L)
              (coordRestrict L x - (1 / Lstep) • restrictGrad g L x) := by
  rw [isBasicFeasible_def]
  refine and_congr_right fun hx ↦ forall₂_congr fun L hL ↦ ?_
  rw [isSuperSupport_def] at hL
  have hneL := restrictSet_nonempty_of_subset hx.1 hL.1
  have hclL := restrictSet_isClosed hclosed L
  have hcvL := restrictSet_convex hconv L
  have hxL := coordRestrict_mem_restrictSet hx.1 hL.1
  have heqv := forall_inner_nonneg_iff_metricProj hneL hclL hcvL
    (restrictGrad g L x) (coordRestrict L x)
  constructor
  · intro h Lstep hLstep
    refine (heqv.1 ⟨hxL, fun w hw ↦ ?_⟩ Lstep hLstep).symm
    simpa [coordRestrict_coordEmbed] using
      h (coordEmbed L w) (mem_restrictSet_iff.1 hw) (supportSet_coordEmbed_subset L w)
  · intro h y hyC hyL
    exact (heqv.2 fun Lstep hLstep ↦ (h Lstep hLstep).symm).2
      (coordRestrict L y) (coordRestrict_mem_restrictSet hyC hyL)

/-- Beck (2016), Lemma 5.2 (`PDQN.tex:587`): every `L`-stationary point of a convex-constrained
cardinality problem is basic feasible (`BF`). -/
theorem isBasicFeasible_of_isLStationary {C : Set (EuclideanSpace ℝ (Fin n))}
    (hconv : Convex ℝ C) {s : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {Lstep : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hstat : IsLStationary C s g Lstep x) :
    IsBasicFeasible C s g x := by
  rw [isLStationary_def] at hstat
  rcases hstat with ⟨hx, hLpos, hmin⟩
  rw [isBasicFeasible_def]
  refine ⟨hx, fun L hL y hyC hyL ↦ ?_⟩
  rw [isSuperSupport_def] at hL
  rw [inner_restrictGrad_eq hL.1 hyL]
  suffices hinner : 0 ≤ (2 * (1 / Lstep)) * ⟪g x, y - x⟫_ℝ from
    nonneg_of_mul_nonneg_right hinner (by positivity)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let t : ℝ := min 1 (ε / (‖y - x‖ ^ 2 + 1))
  have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hε (by positivity))
  have hzC : (1 - t) • x + t • y ∈ C :=
    hconv hx.1 hyC (sub_nonneg.2 (min_le_left _ _)) ht_pos.le (sub_add_cancel _ _)
  have hz_supp : supportSet ((1 - t) • x + t • y) ⊆ L := by
    rw [supportSet_subset_iff_mem_supportSubspace]
    exact (supportSubspace L).add_mem
      ((supportSubspace L).smul_mem _ (supportSet_subset_iff_mem_supportSubspace.1 hL.1))
      ((supportSubspace L).smul_mem _ (supportSet_subset_iff_mem_supportSubspace.1 hyL))
  have hzCs : (1 - t) • x + t • y ∈ cardinalitySet n s := by
    rw [mem_cardinalitySet_iff, ← card_supportSet_eq_l0Norm, ← hL.2]
    exact Finset.card_le_card hz_supp
  have hnorm :
      ‖(-(1 / Lstep) • g x)‖ ^ 2 ≤ ‖-(1 / Lstep) • g x - t • (y - x)‖ ^ 2 := by
    have h1 : (x - (1 / Lstep) • g x) - x = -(1 / Lstep) • g x := by module
    have h2 : (x - (1 / Lstep) • g x) - ((1 - t) • x + t • y) =
        -(1 / Lstep) • g x - t • (y - x) := by
      module
    have h0 : ‖x - (1 / Lstep) • g x - x‖ ^ 2 ≤
        ‖x - (1 / Lstep) • g x - ((1 - t) • x + t • y)‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hmin _ ⟨hzC, hzCs⟩) 2
    rwa [h1, h2] at h0
  rw [norm_sub_sq_real (-(1 / Lstep) • g x) (t • (y - x)),
    norm_smul t (y - x), Real.norm_of_nonneg ht_pos.le, mul_pow] at hnorm
  have hcross :
      ⟪-(1 / Lstep) • g x, t • (y - x)⟫_ℝ = -(t * (1 / Lstep) * ⟪g x, y - x⟫_ℝ) := by
    rw [neg_smul, inner_neg_left, real_inner_smul_left, real_inner_smul_right]; ring
  rw [hcross] at hnorm
  have hdiv : 0 ≤ (2 * (1 / Lstep)) * ⟪g x, y - x⟫_ℝ + t * ‖y - x‖ ^ 2 :=
    nonneg_of_mul_nonneg_right (by linarith) ht_pos
  have ht_bound : t * ‖y - x‖ ^ 2 ≤ ε := by
    calc t * ‖y - x‖ ^ 2 ≤ (ε / (‖y - x‖ ^ 2 + 1)) * ‖y - x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
      _ ≤ (ε / (‖y - x‖ ^ 2 + 1)) * (‖y - x‖ ^ 2 + 1) := by gcongr; linarith
      _ = ε := div_mul_cancel₀ ε (by positivity)
  linarith

/-- Every local minimizer of a differentiable objective over `C ∩ C_s` (`C` convex) is basic
feasible (`BF`). -/
theorem isBasicFeasible_of_isLocalMinOn {C : Set (EuclideanSpace ℝ (Fin n))}
    (hconv : Convex ℝ C) {s : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ C ∩ cardinalitySet n s)
    (hf : HasGradientAt f (g x) x)
    (hmin : IsLocalMinOn f (C ∩ cardinalitySet n s) x) :
    IsBasicFeasible C s g x := by
  have hcone :=
    VariationalAnalysis.neg_mem_frechetNormalCone_of_isLocalMinOn_hasFDerivAt hx hmin
      hf.hasFDerivAt
  rw [isBasicFeasible_def]
  refine ⟨hx, fun L hL y hyC hyL ↦ ?_⟩
  rw [isSuperSupport_def] at hL
  rw [inner_restrictGrad_eq hL.1 hyL]
  let S₁ : Set (EuclideanSpace ℝ (Fin n)) := C ∩ (supportSubspace L : Set _)
  have hS₁_sub : S₁ ⊆ C ∩ cardinalitySet n s := by
    rintro z ⟨hzC, hzL⟩
    refine ⟨hzC, ?_⟩
    rw [mem_cardinalitySet_iff, ← card_supportSet_eq_l0Norm, ← hL.2]
    exact Finset.card_le_card (supportSet_subset_iff_mem_supportSubspace.2 hzL)
  have hxS₁ : x ∈ S₁ := ⟨hx.1, supportSet_subset_iff_mem_supportSubspace.1 hL.1⟩
  have hyS₁ : y ∈ S₁ := ⟨hyC, supportSet_subset_iff_mem_supportSubspace.1 hyL⟩
  have hconeS₁ : -innerSL ℝ (g x) ∈ VariationalAnalysis.frechetNormalCone S₁ x := by
    rw [VariationalAnalysis.mem_frechetNormalCone_iff] at hcone ⊢
    exact ⟨hxS₁, fun ε hε ↦ (hcone.2 ε hε).filter_mono (nhdsWithin_mono x hS₁_sub)⟩
  simpa using (VariationalAnalysis.mem_frechetNormalCone_iff_of_convex
    (hconv.inter (supportSubspace L).convex) hxS₁).1 hconeS₁ y hyS₁

/-- Over `C = ℝ^n` (`Set.univ`), every `BF` point with `s ≤ n` is Lu-Zhang stationary
(`PDQN.tex:602`). -/
theorem isLuZhangStationary_of_isBasicFeasible_univ {s : ℕ} (hs : s ≤ n)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hbf : IsBasicFeasible Set.univ s g x) :
    IsLuZhangStationary s g x := by
  rw [isBasicFeasible_def] at hbf
  rcases hbf with ⟨⟨_, hxCs⟩, hcond⟩
  obtain ⟨L, hL⟩ := exists_superSupport_of_mem_cardinalitySet hs hxCs
  have hLdef := hL
  rw [isSuperSupport_def] at hLdef
  rw [isLuZhangStationary_def]
  refine ⟨L, hLdef.2, fun i hiL ↦ ?_, fun i hiL ↦ ?_⟩
  · let y : EuclideanSpace ℝ (Fin n) := x - EuclideanSpace.single i (g x i)
    have hyL : supportSet y ⊆ L := by
      intro j hj
      rw [mem_supportSet_iff] at hj
      by_contra hjL
      have hji : j ≠ i := fun h ↦ hjL (h ▸ hiL)
      have hxj :=
        mem_supportSubspace_iff.1 (supportSet_subset_iff_mem_supportSubspace.1 hLdef.1) j hjL
      exact hj (by simp [y, hxj, hji])
    have hineq := hcond L hL y (Set.mem_univ y) hyL
    rw [inner_restrictGrad_eq hLdef.1 hyL, show y - x = -EuclideanSpace.single i (g x i) by
      dsimp [y]; abel, inner_neg_right, EuclideanSpace.inner_single_right] at hineq
    dsimp only at hineq
    rw [conj_trivial, neg_nonneg] at hineq
    nlinarith
  · exact mem_supportSubspace_iff.1 (supportSet_subset_iff_mem_supportSubspace.1 hLdef.1) i hiL

/-- At full support `‖x‖_0 = s`, `BF` over `ℝ^n` and Lu-Zhang stationarity coincide. -/
theorem isBasicFeasible_univ_iff_isLuZhangStationary_of_l0Norm_eq {s : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hfull : EuclideanSpace.l0Norm x = s) :
    IsBasicFeasible Set.univ s g x ↔ IsLuZhangStationary s g x := by
  have hle : s ≤ n := hfull ▸ (EuclideanSpace.l0Norm_le_card x).trans_eq (Fintype.card_fin n)
  refine ⟨isLuZhangStationary_of_isBasicFeasible_univ hle, fun hlz ↦ ?_⟩
  rw [isLuZhangStationary_def] at hlz
  rcases hlz with ⟨L₀, hL₀card, hL₀g, hL₀x⟩
  have hL₀eq : supportSet x = L₀ :=
    Finset.eq_of_subset_of_card_le
      (supportSet_subset_iff_mem_supportSubspace.2 (mem_supportSubspace_iff.2 hL₀x))
      (by rw [card_supportSet_eq_l0Norm, hfull, hL₀card])
  rw [isBasicFeasible_def]
  refine ⟨⟨Set.mem_univ x, by rw [mem_cardinalitySet_iff, hfull]⟩, fun L hL y _ hyL ↦ ?_⟩
  rw [isSuperSupport_def] at hL
  have hLeq : L₀ = L :=
    hL₀eq ▸ Finset.eq_of_subset_of_card_le hL.1 (by rw [card_supportSet_eq_l0Norm, hfull, hL.2])
  rw [inner_restrictGrad_eq hL.1 hyL]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  by_cases hi : i ∈ L
  · rw [← hLeq] at hi; simp [hL₀g i hi]
  · simp [mem_supportSubspace_iff.1 (supportSet_subset_iff_mem_supportSubspace.1 hyL) i hi,
      mem_supportSubspace_iff.1 (supportSet_subset_iff_mem_supportSubspace.1 hL.1) i hi]

/-- At `s = n`, `BF` over `ℝ^n` and Lu-Zhang stationarity coincide. -/
theorem isBasicFeasible_univ_iff_isLuZhangStationary_of_eq_dim
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} :
    IsBasicFeasible Set.univ n g x ↔ IsLuZhangStationary n g x := by
  refine ⟨isLuZhangStationary_of_isBasicFeasible_univ le_rfl, fun hlz ↦ ?_⟩
  rw [isLuZhangStationary_def] at hlz
  rcases hlz with ⟨L₀, hL₀card, hL₀g, _⟩
  have hL₀univ : L₀ = Finset.univ :=
    Finset.eq_univ_of_card L₀ (hL₀card.trans (Fintype.card_fin n).symm)
  rw [isBasicFeasible_def]
  refine ⟨⟨Set.mem_univ x,
      mem_cardinalitySet_iff.2 ((EuclideanSpace.l0Norm_le_card x).trans_eq (Fintype.card_fin n))⟩,
    fun L hL y _ hyL ↦ ?_⟩
  rw [isSuperSupport_def] at hL; rw [inner_restrictGrad_eq hL.1 hyL]
  have hg0 : g x = 0 := by ext i; exact hL₀g i (hL₀univ ▸ Finset.mem_univ i)
  simp [hg0]

/-- When `‖x‖_0 < s < n`, Lu-Zhang stationarity over `ℝ^n` does not imply basic feasibility. -/
theorem exists_isLuZhangStationary_not_isBasicFeasible_univ :
    ∃ (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x : EuclideanSpace ℝ (Fin 2)),
      IsLuZhangStationary 1 g x ∧ ¬ IsBasicFeasible Set.univ 1 g x := by
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun _ ↦ EuclideanSpace.single 1 1
  let x : EuclideanSpace ℝ (Fin 2) := 0
  refine ⟨g, x, ?_, ?_⟩
  · rw [isLuZhangStationary_def]
    refine ⟨{0}, by simp, fun i hi ↦ ?_, fun i _ ↦ rfl⟩
    simp [g, Finset.mem_singleton.1 hi]
  · rw [isBasicFeasible_def]
    rintro ⟨_, hbf⟩
    let L : Finset (Fin 2) := {1}
    have hL : IsSuperSupport 1 x L := by rw [isSuperSupport_def]; exact ⟨by simp [x], by simp [L]⟩
    let y : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (-1)
    have hyL : supportSet y ⊆ L := by
      intro i hi; rw [mem_supportSet_iff] at hi
      fin_cases i
      · simp [y] at hi
      · exact Finset.mem_singleton.2 rfl
    have hineq := hbf L hL y (Set.mem_univ y) hyL
    rw [isSuperSupport_def] at hL
    rw [inner_restrictGrad_eq hL.1 hyL, sub_zero, EuclideanSpace.inner_single_right] at hineq
    simp [g] at hineq
    linarith

/-- Lapucci et al. (2020), Example 2.1 (`PDQN.tex:602`): for a convex symmetric box `C`, a `BF`
point need not be Lu-Zhang stationary. -/
theorem exists_isBasicFeasible_not_isLuZhangStationary :
    ∃ (C : Set (EuclideanSpace ℝ (Fin 2)))
      (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x : EuclideanSpace ℝ (Fin 2)),
      IsType2Symmetric C ∧ IsBasicFeasible C 1 g x ∧ ¬ IsLuZhangStationary 1 g x := by
  let C : Set (EuclideanSpace ℝ (Fin 2)) := {y | ∀ i : Fin 2, y i ∈ Set.Icc (-1 : ℝ) 1}
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun _ ↦ EuclideanSpace.single 0 (-1)
  let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hC1 : IsType1Symmetric C := by
    rw [isType1Symmetric_def]
    refine ⟨?_, fun u hu v hv a b ha hb hab i ↦ convex_Icc (-1 : ℝ) 1 (hu i) (hv i) ha hb hab,
      fun y π hy i ↦ hy (π i)⟩
    have heq : C = ⋂ i : Fin 2, (EuclideanSpace.proj i) ⁻¹' Set.Icc (-1 : ℝ) 1 := by
      ext y; simp [C]
    rw [heq]
    exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (EuclideanSpace.proj i).continuous
  have hC2 : IsType2Symmetric C := by
    rw [isType2Symmetric_def]
    refine ⟨hC1, fun y σ hσ hy i ↦ ?_⟩
    rcases hy i with ⟨hlo, hhi⟩
    rcases hσ i with hi | hi <;> simp only [signFlipVec_apply, hi, mul_one, mul_neg_one]
    · exact ⟨hlo, hhi⟩
    · exact ⟨by linarith, by linarith⟩
  have hxsupp : supportSet x = {0} := by
    ext i; rw [mem_supportSet_iff, Finset.mem_singleton]
    fin_cases i <;> simp [x]
  refine ⟨C, g, x, hC2, ?_, ?_⟩
  · rw [isBasicFeasible_def]
    refine ⟨⟨fun i ↦ by fin_cases i <;> simp [x], ?_⟩,
      fun L hL y hyC hyL ↦ ?_⟩
    · rw [mem_cardinalitySet_iff, ← card_supportSet_eq_l0Norm, hxsupp]; simp
    · rw [isSuperSupport_def] at hL
      rw [inner_restrictGrad_eq hL.1 hyL, EuclideanSpace.inner_single_left]
      have h0y : y 0 ≤ 1 := (hyC 0).2
      have hx0 : x 0 = 1 := by simp [x]
      simp only [PiLp.sub_apply, hx0, conj_trivial]
      linarith
  · rw [isLuZhangStationary_def]
    rintro ⟨L, _, hLg, hLx⟩
    have h0L : (0 : Fin 2) ∈ L := by
      by_contra h0nL
      have hx0 := hLx 0 h0nL
      simp [x] at hx0
    have hg0 := hLg 0 h0L
    simp [g] at hg0

end SparsityStationarity

/-! ### Normal Cones of `C_s` and Convex `C` -/

section NormalCones

variable {n : ℕ}

private lemma coord_zero_of_mem_innerFrechet_step {s : ℕ}
    {x v : EuclideanSpace ℝ (Fin n)} {i : Fin n}
    (hv : v ∈ VariationalAnalysis.innerFrechetNormalCone (cardinalitySet n s) x)
    (hstep : ∀ t : ℝ, x + t • EuclideanSpace.single i 1 ∈ cardinalitySet n s) :
    v i = 0 := by
  rw [VariationalAnalysis.mem_innerFrechetNormalCone_iff_exists_pos] at hv
  have hsingle : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).1 i
  have hbound : ∀ ε > (0 : ℝ), |v i| ≤ ε := by
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ := hv.2 ε hε
    have hstep_norm : ∀ t : ℝ, |t| < δ → t * v i ≤ ε * |t| := fun t ht ↦ by
      have h := hball (x + t • EuclideanSpace.single i 1) (hstep t) (by
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hsingle, mul_one]; exact ht)
      rw [add_sub_cancel_left, real_inner_smul_right, norm_smul, Real.norm_eq_abs, hsingle,
        mul_one, EuclideanSpace.inner_single_right] at h
      dsimp only at h
      rw [conj_trivial, one_mul] at h
      exact h
    have hp := hstep_norm (δ / 2) (by rw [abs_of_pos (half_pos hδ)]; exact half_lt_self hδ)
    have hm := hstep_norm (-(δ / 2))
      (by rw [abs_neg, abs_of_pos (half_pos hδ)]; exact half_lt_self hδ)
    rw [abs_of_pos (half_pos hδ)] at hp
    rw [abs_neg, abs_of_pos (half_pos hδ)] at hm
    have hp1 : (δ / 2) * v i ≤ (δ / 2) * ε := by linarith
    have hm1 : (δ / 2) * (-v i) ≤ (δ / 2) * ε := by linarith
    have hv1 := le_of_mul_le_mul_left hp1 (half_pos hδ)
    have hv2 := le_of_mul_le_mul_left hm1 (half_pos hδ)
    exact abs_le.2 ⟨by linarith, hv1⟩
  by_contra hvi
  linarith [hbound (|v i| / 2) (half_pos (abs_pos.2 hvi)), abs_pos.2 hvi]

/-- Explicit characterization of the primal Fréchet normal cone to `C_s`. -/
theorem mem_innerFrechetNormalCone_cardinalitySet_iff {s : ℕ}
    {x v : EuclideanSpace ℝ (Fin n)} :
    v ∈ VariationalAnalysis.innerFrechetNormalCone (cardinalitySet n s) x ↔
      x ∈ cardinalitySet n s ∧ (EuclideanSpace.l0Norm x < s → v = 0) ∧
        ∀ i ∈ supportSet x, v i = 0 := by
  constructor
  · intro hv
    have hx : x ∈ cardinalitySet n s :=
      (VariationalAnalysis.mem_innerFrechetNormalCone_iff_exists_pos.1 hv).1
    have hsupp : ∀ i ∈ supportSet x, v i = 0 := fun i hi ↦
      coord_zero_of_mem_innerFrechet_step hv fun t ↦ by
        rw [mem_cardinalitySet_iff, ← card_supportSet_eq_l0Norm]
        have hsub : supportSet (x + t • EuclideanSpace.single i 1) ⊆ supportSet x := by
          intro j hj; rw [mem_supportSet_iff] at hj ⊢
          by_cases hji : j = i
          · exact hji ▸ mem_supportSet_iff.1 hi
          · simpa [PiLp.single_apply, hji] using hj
        exact (Finset.card_le_card hsub).trans
          ((card_supportSet_eq_l0Norm x).trans_le (mem_cardinalitySet_iff.1 hx))
    refine ⟨hx, fun hlt ↦ ?_, hsupp⟩
    ext i
    by_cases hi : i ∈ supportSet x
    · exact hsupp i hi
    · refine coord_zero_of_mem_innerFrechet_step hv fun t ↦ ?_
      rw [mem_cardinalitySet_iff, ← card_supportSet_eq_l0Norm]
      rw [← card_supportSet_eq_l0Norm] at hlt
      have hsub : supportSet (x + t • EuclideanSpace.single i 1) ⊆ insert i (supportSet x) := by
        intro j hj; rw [mem_supportSet_iff] at hj; rw [Finset.mem_insert, mem_supportSet_iff]
        by_cases hji : j = i
        · exact Or.inl hji
        · exact Or.inr (by simpa [PiLp.single_apply, hji] using hj)
      have hcard := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      omega
  · rintro ⟨hx, hlt, hsupp⟩
    by_cases hstrict : EuclideanSpace.l0Norm x < s
    · rw [hlt hstrict, VariationalAnalysis.zero_mem_innerFrechetNormalCone_iff]; exact hx
    · rw [VariationalAnalysis.mem_innerFrechetNormalCone_iff_exists_pos]
      refine ⟨hx, fun ε hε ↦ ?_⟩
      by_cases hne : (supportSet x).Nonempty
      · refine ⟨(supportSet x).inf' hne fun i ↦ |x i|,
          (Finset.lt_inf'_iff _).2 fun i hi ↦ abs_pos.2 (mem_supportSet_iff.1 hi),
          fun y hyCs hyδ ↦ ?_⟩
        have hsub := supportSet_subset_of_norm_sub_lt hne hyδ
        have hcard : (supportSet y).card ≤ (supportSet x).card := by
          rw [card_supportSet_eq_l0Norm, card_supportSet_eq_l0Norm]
          have := mem_cardinalitySet_iff.1 hx; have := mem_cardinalitySet_iff.1 hyCs; omega
        have heq := Finset.eq_of_subset_of_card_le hsub hcard
        have hinner : ⟪v, y - x⟫_ℝ = 0 := by
          simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          by_cases hi : i ∈ supportSet x
          · simp [hsupp i hi]
          · have hi' : i ∉ supportSet y := heq ▸ hi
            rw [mem_supportSet_iff, not_not] at hi hi'; simp [hi, hi']
        rw [hinner]; positivity
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        have hl0 : EuclideanSpace.l0Norm x = 0 := by
          rw [← card_supportSet_eq_l0Norm, hne, Finset.card_empty]
        refine ⟨1, zero_lt_one, fun y hyCs _ ↦ ?_⟩
        have hy0 : supportSet y = ∅ := by
          rw [← Finset.card_eq_zero, card_supportSet_eq_l0Norm]
          have := mem_cardinalitySet_iff.1 hyCs; omega
        have hinner : ⟪v, y - x⟫_ℝ = 0 := by
          simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hxi : x i = 0 := by rw [← not_ne_iff, ← mem_supportSet_iff, hne]; simp
          have hyi : y i = 0 := by rw [← not_ne_iff, ← mem_supportSet_iff, hy0]; simp
          simp [hxi, hyi]
        rw [hinner]; positivity

/-- At incomplete support `‖x‖_0 < s`, the Fréchet normal cone to `C_s` is `{0}`. -/
theorem innerFrechetNormalCone_cardinalitySet_eq_zero_of_lt {s : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} (hlt : EuclideanSpace.l0Norm x < s) :
    VariationalAnalysis.innerFrechetNormalCone (cardinalitySet n s) x = {0} := by
  ext v; rw [mem_innerFrechetNormalCone_cardinalitySet_iff, Set.mem_singleton_iff]
  refine ⟨fun h ↦ h.2.1 hlt, fun hv ↦ ?_⟩
  subst hv; exact ⟨by rw [mem_cardinalitySet_iff]; exact hlt.le, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Explicit characterization of the primal limiting (Mordukhovich) normal cone to `C_s`. -/
theorem mem_innerLimitingNormalCone_cardinalitySet_iff {s : ℕ}
    {x v : EuclideanSpace ℝ (Fin n)} :
    v ∈ VariationalAnalysis.innerLimitingNormalCone (cardinalitySet n s) x ↔
      x ∈ cardinalitySet n s ∧
        ∃ L : Finset (Fin n), supportSet x ⊆ L ∧ L.card = min s n ∧ ∀ i ∈ L, v i = 0 := by
  constructor
  · intro hv
    rw [VariationalAnalysis.mem_innerLimitingNormalCone_iff_exists_seq] at hv
    rcases hv with ⟨u, w, huCs, hu, hw, hwF⟩
    have hxCs : x ∈ cardinalitySet n s :=
      (cardinalitySet_isClosed n s).mem_of_tendsto hu (Eventually.of_forall huCs)
    by_cases hv0 : v = 0
    · refine ⟨hxCs, ?_⟩
      by_cases hsn : s ≤ n
      · obtain ⟨L, hL⟩ := exists_superSupport_of_mem_cardinalitySet hsn hxCs
        rw [isSuperSupport_def] at hL
        exact ⟨L, hL.1, by rw [hL.2, min_eq_left hsn], fun i _ ↦ by simp [hv0]⟩
      · have hns : n ≤ s := by omega
        exact ⟨Finset.univ, Finset.subset_univ _, by rw [Finset.card_univ, Fintype.card_fin,
          min_eq_right hns], fun i _ ↦ by simp [hv0]⟩
    · have hw_ne : ∀ᶠ k in atTop, w k ≠ 0 :=
        hw.eventually (isClosed_singleton.isOpen_compl.mem_nhds hv0)
      have hsupp_ev : ∀ᶠ k in atTop, supportSet x ⊆ supportSet (u k) := by
        simp only [Finset.subset_iff]
        rw [Finset.eventually_all]
        intro i hi
        have htend := ((EuclideanSpace.proj i).continuous.tendsto x).comp hu
        exact (htend.eventually
          (isClosed_singleton.isOpen_compl.mem_nhds (mem_supportSet_iff.1 hi))).mono fun k hk ↦
          mem_supportSet_iff.2 hk
      have hfreq : ∃ᶠ k in atTop,
          ∃ L ∈ (Finset.univ : Finset (Finset (Fin n))),
            supportSet (u k) = L ∧ w k ≠ 0 ∧ supportSet x ⊆ supportSet (u k) :=
        (hw_ne.and hsupp_ev).frequently.mono fun k hk ↦
          ⟨supportSet (u k), Finset.mem_univ _, rfl, hk.1, hk.2⟩
      rw [Finset.frequently_exists] at hfreq
      obtain ⟨L, _, hLfreq⟩ := hfreq
      obtain ⟨k₀, hL₀, hwk₀, _⟩ := hLfreq.exists
      have hk₀F := mem_innerFrechetNormalCone_cardinalitySet_iff.1 (hwF k₀)
      have hnotlt : ¬ (EuclideanSpace.l0Norm (u k₀) < s) := fun hlt ↦ hwk₀ (hk₀F.2.1 hlt)
      have hsn : s ≤ n := by
        have := (EuclideanSpace.l0Norm_le_card (u k₀)).trans_eq (Fintype.card_fin n)
        omega
      have hLcard : L.card = min s n := by
        have hle := mem_cardinalitySet_iff.1 (huCs k₀)
        rw [← hL₀, card_supportSet_eq_l0Norm, min_eq_left hsn]; omega
      obtain ⟨k₁, hL₁, _, hk₁sub⟩ := hLfreq.exists
      refine ⟨hxCs, L, hL₁ ▸ hk₁sub, hLcard, fun i hiL ↦ ?_⟩
      have htend_i := ((EuclideanSpace.proj i).continuous.tendsto v).comp hw
      have hfreq_i : ∃ᶠ k in atTop, w k i = 0 := hLfreq.mono fun k hk ↦
        (mem_innerFrechetNormalCone_cardinalitySet_iff.1 (hwF k)).2.2 i (hk.1.symm ▸ hiL)
      exact isClosed_singleton.mem_of_frequently_of_tendsto hfreq_i htend_i
  · rintro ⟨hxCs, L, hsub, hcard, hvL⟩
    by_cases hsn : s ≤ n
    · have hLcard : L.card = s := by rwa [min_eq_left hsn] at hcard
      let dir : EuclideanSpace ℝ (Fin n) :=
        ∑ i ∈ L \ supportSet x, EuclideanSpace.single i (1 : ℝ)
      let u : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ x + (1 / ((k : ℝ) + 1)) • dir
      have hsupp_eq : ∀ k : ℕ, supportSet (u k) = L := by
        intro k
        have hinv : (1 / ((k : ℝ) + 1)) ≠ 0 := div_ne_zero one_ne_zero (by positivity)
        ext i; rw [mem_supportSet_iff]
        have hcoord : u k i = x i + (1 / ((k : ℝ) + 1)) *
            (if i ∈ L \ supportSet x then (1 : ℝ) else 0) := by
          simp [u, dir, PiLp.add_apply, PiLp.smul_apply, Finset.sum_apply]
        rw [hcoord]
        by_cases hiL : i ∈ L
        · by_cases hix : i ∈ supportSet x
          · have hi_not : i ∉ L \ supportSet x := fun h ↦ (Finset.mem_sdiff.1 h).2 hix
            simp [hiL, hi_not, mem_supportSet_iff.1 hix]
          · have hi_in : i ∈ L \ supportSet x := Finset.mem_sdiff.2 ⟨hiL, hix⟩
            rw [mem_supportSet_iff, not_not] at hix
            simpa [hiL, hi_in, hix] using hinv
        · have hi_not_x : i ∉ supportSet x := fun h ↦ hiL (hsub h)
          have hi_not_d : i ∉ L \ supportSet x := fun h ↦ hiL (Finset.mem_sdiff.1 h).1
          rw [mem_supportSet_iff, not_not] at hi_not_x
          simp [hiL, hi_not_x, hi_not_d]
      rw [VariationalAnalysis.mem_innerLimitingNormalCone_iff_exists_seq]
      refine ⟨u, fun _ ↦ v, fun k ↦ ?_, ?_, tendsto_const_nhds, fun k ↦ ?_⟩
      · rw [mem_cardinalitySet_iff, ← card_supportSet_eq_l0Norm, hsupp_eq k, hLcard]
      · have hzero : Tendsto (fun k : ℕ ↦ (1 / ((k : ℝ) + 1)) • dir) atTop (𝓝 0) := by
          simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const dir
        simpa [u] using tendsto_const_nhds.add hzero
      · rw [mem_innerFrechetNormalCone_cardinalitySet_iff, hsupp_eq k]
        refine ⟨by rw [mem_cardinalitySet_iff, ← card_supportSet_eq_l0Norm, hsupp_eq k, hLcard],
          fun hlt ↦ False.elim ?_, hvL⟩
        rw [← card_supportSet_eq_l0Norm, hsupp_eq k, hLcard] at hlt; exact lt_irrefl _ hlt
    · have hns : n ≤ s := by omega
      have hLcard : L.card = n := by rwa [min_eq_right hns] at hcard
      have hLuniv : L = Finset.univ :=
        Finset.eq_univ_of_card L (hLcard.trans (Fintype.card_fin n).symm)
      have hv0 : v = 0 := by ext i; exact hvL i (hLuniv ▸ Finset.mem_univ i)
      subst hv0
      exact VariationalAnalysis.innerFrechetNormalCone_subset_innerLimitingNormalCone _ _
        (VariationalAnalysis.zero_mem_innerFrechetNormalCone_iff.2 hxCs)

/-- At full support `‖x‖_0 = s`, the limiting and Fréchet normal cones to `C_s` coincide. -/
theorem innerLimitingNormalCone_cardinalitySet_eq_frechet_of_eq {s : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} (heq : EuclideanSpace.l0Norm x = s) :
    VariationalAnalysis.innerLimitingNormalCone (cardinalitySet n s) x =
      VariationalAnalysis.innerFrechetNormalCone (cardinalitySet n s) x := by
  have hs : s ≤ n := heq ▸ (EuclideanSpace.l0Norm_le_card x).trans_eq (Fintype.card_fin n)
  ext v
  rw [mem_innerLimitingNormalCone_cardinalitySet_iff,
    mem_innerFrechetNormalCone_cardinalitySet_iff]
  refine ⟨fun ⟨hx, L, hsub, hcard, hvL⟩ ↦ ?_, fun ⟨hx, _, hvx⟩ ↦ ?_⟩
  · have hLeq := Finset.eq_of_subset_of_card_le hsub
      (by rw [card_supportSet_eq_l0Norm, heq, hcard, min_eq_left hs])
    exact ⟨hx, fun hlt ↦ False.elim (by omega), fun i hi ↦ hvL i (hLeq ▸ hi)⟩
  · exact ⟨hx, supportSet x, Subset.rfl, by rw [card_supportSet_eq_l0Norm, heq, min_eq_left hs],
      hvx⟩

/-- Counterexample refuting `PDQN.tex:626-640` when `‖x‖_0 < s < n`: in `ℝ^2` with `s = 1`,
`e_0 ∈ N_{C_1}(0)` while `e_0 ∉ N^F_{C_1}(0)`. -/
theorem not_innerLimitingNormalCone_cardinalitySet_eq_frechet :
    EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈
        VariationalAnalysis.innerLimitingNormalCone (cardinalitySet 2 1) 0 ∧
      EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∉
        VariationalAnalysis.innerFrechetNormalCone (cardinalitySet 2 1) 0 := by
  refine ⟨?_, ?_⟩
  · rw [mem_innerLimitingNormalCone_cardinalitySet_iff]
    refine ⟨zero_mem_cardinalitySet 2 1, {1}, by simp, by simp, fun i hi ↦ ?_⟩
    simp [Finset.mem_singleton.1 hi]
  · rw [innerFrechetNormalCone_cardinalitySet_eq_zero_of_lt (by simp), Set.mem_singleton_iff]
    intro h0
    have h := congr_fun (congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z : Fin 2 → ℝ)) h0) 0
    simp at h

/-- Whenever `‖x‖_0 < s < n`, the limiting and Fréchet normal cones to `C_s` at `x` differ. -/
theorem innerLimitingNormalCone_cardinalitySet_ne_frechet_of_lt {s : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} (hlt : EuclideanSpace.l0Norm x < s) (hsn : s < n) :
    VariationalAnalysis.innerLimitingNormalCone (cardinalitySet n s) x ≠
      VariationalAnalysis.innerFrechetNormalCone (cardinalitySet n s) x := by
  obtain ⟨L, hL⟩ := exists_superSupport_of_mem_cardinalitySet hsn.le
    (mem_cardinalitySet_iff.2 hlt.le)
  rw [isSuperSupport_def] at hL
  have hne : (Finset.univ \ L).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
      Fintype.card_fin, hL.2]
    omega
  obtain ⟨i₀, hi₀⟩ := hne
  have hi₀L : i₀ ∉ L := (Finset.mem_sdiff.1 hi₀).2
  have hmem :
      EuclideanSpace.single i₀ (1 : ℝ) ∈
        VariationalAnalysis.innerLimitingNormalCone (cardinalitySet n s) x := by
    rw [mem_innerLimitingNormalCone_cardinalitySet_iff]
    refine ⟨mem_cardinalitySet_iff.2 hlt.le, L, hL.1, by rw [hL.2, min_eq_left hsn.le],
      fun i hi ↦ ?_⟩
    have hne_i : i ≠ i₀ := fun h ↦ hi₀L (h ▸ hi)
    simp [hne_i]
  have hnot :
      EuclideanSpace.single i₀ (1 : ℝ) ∉
        VariationalAnalysis.innerFrechetNormalCone (cardinalitySet n s) x := by
    rw [innerFrechetNormalCone_cardinalitySet_eq_zero_of_lt hlt, Set.mem_singleton_iff]
    intro h0
    have h := congr_fun (congr_arg (fun z : EuclideanSpace ℝ (Fin n) ↦ (z : Fin n → ℝ)) h0) i₀
    simp at h
  intro heq
  exact hnot (heq ▸ hmem)

/-- For any convex set `C` and `x ∈ C`, `innerFrechetNormalCone C x = convexNormalCone C x`. -/
theorem innerFrechetNormalCone_eq_convexNormalCone {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {C : Set E} (hC : Convex ℝ C) {x : E} (hx : x ∈ C) :
    VariationalAnalysis.innerFrechetNormalCone C x =
      VariationalAnalysis.convexNormalCone C x := by
  ext v
  rw [VariationalAnalysis.mem_innerFrechetNormalCone_iff,
    VariationalAnalysis.mem_frechetNormalCone_iff_of_convex hC hx,
    VariationalAnalysis.mem_convexNormalCone_iff]
  simp [hx]

/-- For convex `C` and `x ∈ C`, `innerLimitingNormalCone C x = innerFrechetNormalCone C x`. -/
theorem innerLimitingNormalCone_eq_innerFrechetNormalCone_of_convex {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {C : Set E} (hC : Convex ℝ C)
    {x : E} (hx : x ∈ C) :
    VariationalAnalysis.innerLimitingNormalCone C x =
      VariationalAnalysis.innerFrechetNormalCone C x := by
  ext v
  rw [VariationalAnalysis.mem_innerLimitingNormalCone_iff,
    VariationalAnalysis.limitingNormalCone_eq_frechetNormalCone_of_convex hC hx,
    VariationalAnalysis.mem_innerFrechetNormalCone_iff]

/-- For any convex set `C` and `x ∈ C`, `innerLimitingNormalCone C x = convexNormalCone C x`. -/
theorem innerLimitingNormalCone_eq_convexNormalCone {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {C : Set E} (hC : Convex ℝ C) {x : E} (hx : x ∈ C) :
    VariationalAnalysis.innerLimitingNormalCone C x = VariationalAnalysis.convexNormalCone C x :=
  (innerLimitingNormalCone_eq_innerFrechetNormalCone_of_convex hC hx).trans
    (innerFrechetNormalCone_eq_convexNormalCone hC hx)

end NormalCones

/-! ### Cone Continuity Property (`lem:CCP-symmetric`) and `CC-S`/`CC-M` -/

section ConeContinuityAndStationarity

variable {n : ℕ}

/-- Every closed convex subset `C ⊆ ℝ^n` satisfies the cone-continuity property (`CCP`). -/
theorem hasConeContinuityProperty_of_isClosed_convex {C : Set (EuclideanSpace ℝ (Fin n))}
    (hclosed : IsClosed C) (hconv : Convex ℝ C) :
    HasConeContinuityProperty C := by
  rw [hasConeContinuityProperty_def]; intro I
  rw [Dynamics.isOuterSemicontinuousOn_iff]; intro x hx
  rw [Dynamics.isOuterSemicontinuousWithinAt_iff]; intro xk vk v hxk hx_lim hvk hv_lim
  rw [innerFrechetNormalCone_eq_convexNormalCone hconv hx.1]
  refine VariationalAnalysis.convexNormalCone_closed_graph hclosed hx_lim hv_lim
    (Eventually.of_forall fun k ↦ ?_)
  rw [← innerFrechetNormalCone_eq_convexNormalCone hconv (hxk k).1]
  exact hvk k

/-- Lemma `lem:CCP-symmetric` (`PDQN.tex:705-711`): every type-1 symmetric closed convex set
satisfies `HasConeContinuityProperty`. -/
theorem lem_CCP_symmetric {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : IsType1Symmetric C) :
    HasConeContinuityProperty C := by
  rw [isType1Symmetric_def] at hC
  exact hasConeContinuityProperty_of_isClosed_convex hC.1 hC.2.1

/-- Type-2 symmetric closed convex sets satisfy `HasConeContinuityProperty`. -/
theorem lem_CCP_type2Symmetric {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : IsType2Symmetric C) :
    HasConeContinuityProperty C := by
  rw [isType2Symmetric_def] at hC
  exact lem_CCP_symmetric hC.1

/-- Every `CC-S` stationary point is `CC-M` stationary (`PDQN.tex:730-738`). -/
theorem isCCMStationary_of_isCCSStationary {C : Set (EuclideanSpace ℝ (Fin n))} {s : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hccs : IsCCSStationary C s g x) :
    IsCCMStationary C s g x := by
  rw [isCCSStationary_def] at hccs
  rw [isCCMStationary_def]
  rcases hccs with ⟨hx, u, hu, γ, hγ, hsum, _⟩
  exact ⟨hx, u, hu, γ, hγ, hsum⟩

/-- At full support `‖x‖_0 = s`, `CC-S` and `CC-M` stationarity are equivalent. -/
theorem isCCSStationary_iff_isCCMStationary_of_l0Norm_eq
    {C : Set (EuclideanSpace ℝ (Fin n))} {s : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hfull : EuclideanSpace.l0Norm x = s) :
    IsCCSStationary C s g x ↔ IsCCMStationary C s g x := by
  refine ⟨isCCMStationary_of_isCCSStationary, fun hccm ↦ ?_⟩
  rw [isCCMStationary_def] at hccm
  rcases hccm with ⟨hx, u, hu, γ, hγ, hsum⟩
  rw [isCCSStationary_def]
  refine ⟨hx, u, hu, γ, hγ, hsum, fun hlt ↦ False.elim (by omega), fun i hi ↦ ?_⟩
  rw [innerLimitingNormalCone_cardinalitySet_eq_frechet_of_eq hfull,
    mem_innerFrechetNormalCone_cardinalitySet_iff] at hγ
  exact hγ.2.2 i hi

end ConeContinuityAndStationarity

/-! ### Section 3.1: `(P_x)` & `(P_y)` Subproblems and Algorithm 1 Well-Definedness -/

section SubproblemsAndWellDefinedness

variable {n : ℕ}

private lemma innerSL_eq_zero_iff' {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : E} : innerSL ℝ v = (0 : E →L[ℝ] ℝ) ↔ v = 0 := by
  simpa [map_zero] using (innerSL_inj (𝕜 := ℝ) (x := v) (y := (0 : E)))

/-- Exact second-order Taylor identity for `x ↦ pdqnModel g H ρ z x y` when `H` is
self-adjoint. -/
theorem pdqnModel_x_expansion
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hH : IsSelfAdjoint H) (ρ : ℝ) (z u x y : EuclideanSpace ℝ (Fin n)) :
    pdqnModel g H ρ z u y - pdqnModel g H ρ z x y =
      ⟪gradXpdqnModel g H ρ z x y, u - x⟫_ℝ +
        (1 / 2 : ℝ) * ⟪u - x, H (u - x)⟫_ℝ + (ρ / 2) * ‖u - x‖ ^ 2 := by
  rw [pdqnModel_def, pdqnModel_def, gradXpdqnModel_def]
  have hsym : ∀ a b : EuclideanSpace ℝ (Fin n), ⟪a, H b⟫_ℝ = ⟪H a, b⟫_ℝ := fun a b ↦
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hH a b).symm
  have huz : u - z = (x - z) + (u - x) := by abel
  have huy : u - y = (x - y) + (u - x) := by abel
  rw [huz, huy, map_add H (x - z) (u - x)]
  simp only [inner_add_left, inner_add_right, norm_add_sq_real, hsym (x - z) (u - x),
    real_inner_smul_left, real_inner_comm (u - x) (g z), real_inner_comm (u - x) (H (x - z))]
  ring

/-- Gradient of the `(P_x)` subproblem objective `x ↦ pdqnModel g H ρ z x y`. -/
theorem hasGradientAt_pdqnModel_x
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hH : IsSelfAdjoint H) (ρ : ℝ) (z x y : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun u ↦ pdqnModel g H ρ z u y) (gradXpdqnModel g H ρ z x y) x := by
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero,
    Asymptotics.isLittleO_iff]
  intro c hc
  let M : ℝ := (1 / 2 : ℝ) * ‖H‖ + |ρ| / 2 + 1
  have hM : 0 < M := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) (div_pos hc hM)]
    with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hexp := pdqnModel_x_expansion g hH ρ z (x + h) x y
  rw [add_sub_cancel_left] at hexp
  have hinner :
      (innerSL ℝ (gradXpdqnModel g H ρ z x y)) h =
        ⟪gradXpdqnModel g H ρ z x y, h⟫_ℝ := rfl
  have hdiff :
      pdqnModel g H ρ z (x + h) y - pdqnModel g H ρ z x y -
          (innerSL ℝ (gradXpdqnModel g H ρ z x y)) h =
        (1 / 2 : ℝ) * ⟪h, H h⟫_ℝ + (ρ / 2) * ‖h‖ ^ 2 := by
    rw [hinner]; linarith
  change ‖pdqnModel g H ρ z (x + h) y - pdqnModel g H ρ z x y -
      (innerSL ℝ (gradXpdqnModel g H ρ z x y)) h‖ ≤ c * ‖h‖
  rw [hdiff, Real.norm_eq_abs]
  have h1 : |(1 / 2 : ℝ) * ⟪h, H h⟫_ℝ| ≤ ((1 / 2 : ℝ) * ‖H‖) * ‖h‖ ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc (1 / 2 : ℝ) * |⟪h, H h⟫_ℝ|
        ≤ (1 / 2 : ℝ) * (‖h‖ * (‖H‖ * ‖h‖)) := by
          gcongr; exact (abs_real_inner_le_norm h (H h)).trans
            (mul_le_mul_of_nonneg_left (H.le_opNorm h) (norm_nonneg h))
      _ = ((1 / 2 : ℝ) * ‖H‖) * ‖h‖ ^ 2 := by ring
  have h2 : |(ρ / 2) * ‖h‖ ^ 2| ≤ (|ρ| / 2) * ‖h‖ ^ 2 := by
    rw [abs_mul, abs_div, show |(2 : ℝ)| = 2 from abs_of_pos zero_lt_two,
      show |‖h‖ ^ 2| = ‖h‖ ^ 2 from abs_of_nonneg (sq_nonneg _)]
  have htri : |(1 / 2 : ℝ) * ⟪h, H h⟫_ℝ + (ρ / 2) * ‖h‖ ^ 2| ≤ M * ‖h‖ ^ 2 := by
    have := (abs_add_le _ _).trans (add_le_add h1 h2)
    dsimp [M]; nlinarith [sq_nonneg ‖h‖]
  calc |(1 / 2 : ℝ) * ⟪h, H h⟫_ℝ + (ρ / 2) * ‖h‖ ^ 2|
      ≤ (M * ‖h‖) * ‖h‖ := by linarith [show M * ‖h‖ ^ 2 = (M * ‖h‖) * ‖h‖ by ring]
    _ ≤ (M * (c / M)) * ‖h‖ := by gcongr
    _ = c * ‖h‖ := by rw [mul_div_cancel₀ c hM.ne']

/-- Strong convexity of `x ↦ pdqnModel g H ρ z x y` with parameter `lamMin + ρ`. -/
theorem strongConvexOn_pdqnModel_x
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hH : IsSelfAdjoint H) {ρ lamMin : ℝ}
    (hbound : ∀ v : EuclideanSpace ℝ (Fin n), lamMin * ‖v‖ ^ 2 ≤ ⟪v, H v⟫_ℝ)
    (z y : EuclideanSpace ℝ (Fin n)) :
    StrongConvexOn Set.univ (lamMin + ρ) (fun x ↦ pdqnModel g H ρ z x y) := by
  refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
  set w : EuclideanSpace ℝ (Fin n) := a • x₁ + b • x₂
  have hw1 := pdqnModel_x_expansion g hH ρ z x₁ w y
  have hw2 := pdqnModel_x_expansion g hH ρ z x₂ w y
  have hhv1 := mul_le_mul_of_nonneg_left (hbound (x₁ - w)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hhv2 := mul_le_mul_of_nonneg_left (hbound (x₂ - w)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hlin : a • (x₁ - w) + b • (x₂ - w) = 0 := by
    have h1 : a • (x₁ - w) + b • (x₂ - w) = (a • x₁ + b • x₂) - (a + b) • w := by
      rw [smul_sub, smul_sub, add_smul]; abel
    rw [h1, hab, one_smul]; simp [w]
  have hd1 : x₁ - w = b • (x₁ - x₂) := by
    have ha1 : a = 1 - b := eq_sub_of_add_eq hab
    dsimp [w]; rw [ha1]; module
  have hd2 : x₂ - w = (-a) • (x₁ - x₂) := by
    have hb1 : b = 1 - a := eq_sub_of_add_eq' hab
    dsimp [w]; rw [hb1]; module
  have hnorm_sum : a * ‖x₁ - w‖ ^ 2 + b * ‖x₂ - w‖ ^ 2 = a * b * ‖x₁ - x₂‖ ^ 2 := by
    rw [hd1, hd2, norm_smul, norm_smul, Real.norm_of_nonneg hb, norm_neg,
      Real.norm_of_nonneg ha, mul_pow, mul_pow]
    calc a * (b ^ 2 * ‖x₁ - x₂‖ ^ 2) + b * (a ^ 2 * ‖x₁ - x₂‖ ^ 2)
        = a * b * (a + b) * ‖x₁ - x₂‖ ^ 2 := by ring
      _ = a * b * ‖x₁ - x₂‖ ^ 2 := by rw [hab, mul_one]
  have hcomb :
      a * ⟪gradXpdqnModel g H ρ z w y, x₁ - w⟫_ℝ +
          b * ⟪gradXpdqnModel g H ρ z w y, x₂ - w⟫_ℝ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hlin,
      inner_zero_right]
  have h1 :
      ⟪gradXpdqnModel g H ρ z w y, x₁ - w⟫_ℝ + (lamMin + ρ) / 2 * ‖x₁ - w‖ ^ 2 ≤
        pdqnModel g H ρ z x₁ y - pdqnModel g H ρ z w y := by
    have hring : (lamMin + ρ) / 2 * ‖x₁ - w‖ ^ 2 =
        1 / 2 * (lamMin * ‖x₁ - w‖ ^ 2) + ρ / 2 * ‖x₁ - w‖ ^ 2 := by ring
    linarith
  have h2 :
      ⟪gradXpdqnModel g H ρ z w y, x₂ - w⟫_ℝ + (lamMin + ρ) / 2 * ‖x₂ - w‖ ^ 2 ≤
        pdqnModel g H ρ z x₂ y - pdqnModel g H ρ z w y := by
    have hring : (lamMin + ρ) / 2 * ‖x₂ - w‖ ^ 2 =
        1 / 2 * (lamMin * ‖x₂ - w‖ ^ 2) + ρ / 2 * ‖x₂ - w‖ ^ 2 := by ring
    linarith
  have hineq1 := mul_le_mul_of_nonneg_left h1 ha
  have hineq2 := mul_le_mul_of_nonneg_left h2 hb
  have htot :
      (lamMin + ρ) / 2 * (a * ‖x₁ - w‖ ^ 2 + b * ‖x₂ - w‖ ^ 2) ≤
        a * pdqnModel g H ρ z x₁ y + b * pdqnModel g H ρ z x₂ y -
          (a + b) * pdqnModel g H ρ z w y := by
    linarith
  rw [hab, one_mul, hnorm_sum] at htot
  simp only [smul_eq_mul]
  linarith

/-- First-order optimality characterization for the `(P_x)` subproblem. -/
theorem isMinOn_pdqnModel_x_iff
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hH : IsSelfAdjoint H) {ρ lamMin : ℝ} (hpos : 0 < lamMin + ρ)
    (hbound : ∀ v : EuclideanSpace ℝ (Fin n), lamMin * ‖v‖ ^ 2 ≤ ⟪v, H v⟫_ℝ)
    (z x y : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (fun u ↦ pdqnModel g H ρ z u y) Set.univ x ↔
      gradXpdqnModel g H ρ z x y = 0 := by
  constructor
  · intro hmin
    have hloc : IsLocalMin (fun u ↦ pdqnModel g H ρ z u y) x :=
      Eventually.of_forall fun u ↦ hmin (Set.mem_univ u)
    exact innerSL_eq_zero_iff'.1
      (IsLocalMin.hasFDerivAt_eq_zero hloc
        (hasGradientAt_pdqnModel_x g hH ρ z x y).hasFDerivAt)
  · intro hgrad u _
    have hexp := pdqnModel_x_expansion g hH ρ z u x y
    rw [hgrad, inner_zero_left, zero_add] at hexp
    have hhv := mul_le_mul_of_nonneg_left (hbound (u - x)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hring : (lamMin + ρ) / 2 * ‖u - x‖ ^ 2 =
        1 / 2 * (lamMin * ‖u - x‖ ^ 2) + ρ / 2 * ‖u - x‖ ^ 2 := by ring
    have hlb : 0 ≤ (lamMin + ρ) / 2 * ‖u - x‖ ^ 2 := by positivity
    change pdqnModel g H ρ z x y ≤ pdqnModel g H ρ z u y
    calc pdqnModel g H ρ z x y
        ≤ pdqnModel g H ρ z x y + (lamMin + ρ) / 2 * ‖u - x‖ ^ 2 := le_add_of_nonneg_right hlb
      _ = pdqnModel g H ρ z x y +
            (1 / 2 * (lamMin * ‖u - x‖ ^ 2) + ρ / 2 * ‖u - x‖ ^ 2) := by rw [hring]
      _ ≤ pdqnModel g H ρ z x y +
            (1 / 2 * ⟪u - x, H (u - x)⟫_ℝ + ρ / 2 * ‖u - x‖ ^ 2) := by gcongr
      _ = pdqnModel g H ρ z u y := by rw [← hexp]; ring

/-- Quadratic lower and upper gradient bounds around the unique `(P_x)` minimizer. -/
theorem pdqnModel_x_sub_min_le_grad_sq
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hH : IsSelfAdjoint H) {ρ lamMin : ℝ} (hpos : 0 < lamMin + ρ)
    (hbound : ∀ v : EuclideanSpace ℝ (Fin n), lamMin * ‖v‖ ^ 2 ≤ ⟪v, H v⟫_ℝ)
    {z x xStar y : EuclideanSpace ℝ (Fin n)}
    (hmin : IsMinOn (fun u ↦ pdqnModel g H ρ z u y) Set.univ xStar) :
    (lamMin + ρ) / 2 * ‖x - xStar‖ ^ 2 ≤
        pdqnModel g H ρ z x y - pdqnModel g H ρ z xStar y ∧
      pdqnModel g H ρ z x y - pdqnModel g H ρ z xStar y ≤
        ‖gradXpdqnModel g H ρ z x y‖ ^ 2 / (2 * (lamMin + ρ)) := by
  have hgrad0 := (isMinOn_pdqnModel_x_iff g hH hpos hbound z xStar y).1 hmin
  refine ⟨?_, ?_⟩
  · have hexp := pdqnModel_x_expansion g hH ρ z x xStar y
    rw [hgrad0, inner_zero_left, zero_add] at hexp
    have hhv := mul_le_mul_of_nonneg_left (hbound (x - xStar)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hring : (lamMin + ρ) / 2 * ‖x - xStar‖ ^ 2 =
        1 / 2 * (lamMin * ‖x - xStar‖ ^ 2) + ρ / 2 * ‖x - xStar‖ ^ 2 := by ring
    linarith
  · have hexp := pdqnModel_x_expansion g hH ρ z xStar x y
    have hhv := mul_le_mul_of_nonneg_left (hbound (xStar - x)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hring : (lamMin + ρ) / 2 * ‖xStar - x‖ ^ 2 =
        1 / 2 * (lamMin * ‖xStar - x‖ ^ 2) + ρ / 2 * ‖xStar - x‖ ^ 2 := by ring
    have hcs : -⟪gradXpdqnModel g H ρ z x y, xStar - x⟫_ℝ ≤
        ‖gradXpdqnModel g H ρ z x y‖ * ‖xStar - x‖ := by
      rw [← inner_neg_right, neg_sub, ← norm_sub_rev x xStar]
      exact real_inner_le_norm _ _
    have hsq :
        ‖gradXpdqnModel g H ρ z x y‖ * ‖xStar - x‖ - (lamMin + ρ) / 2 * ‖xStar - x‖ ^ 2 ≤
          ‖gradXpdqnModel g H ρ z x y‖ ^ 2 / (2 * (lamMin + ρ)) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg ((lamMin + ρ) * ‖xStar - x‖ - ‖gradXpdqnModel g H ρ z x y‖)]
    linarith

/-- Existence and uniqueness of the exact `(P_x)` minimizer. -/
theorem existsUnique_isMinOn_pdqnModel_x
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hH : IsSelfAdjoint H) {ρ lamMin : ℝ} (hpos : 0 < lamMin + ρ)
    (hbound : ∀ v : EuclideanSpace ℝ (Fin n), lamMin * ‖v‖ ^ 2 ≤ ⟪v, H v⟫_ℝ)
    (z y : EuclideanSpace ℝ (Fin n)) :
    ∃! xStar : EuclideanSpace ℝ (Fin n),
      IsMinOn (fun u ↦ pdqnModel g H ρ z u y) Set.univ xStar := by
  let T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    H.toLinearMap + ρ • LinearMap.id
  have hT_inj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hv' : H v + ρ • v = 0 := hv
    have hinner : ⟪v, H v⟫_ℝ + ρ * ‖v‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_smul_right, ← inner_add_right, hv',
        inner_zero_right]
    have hhv := hbound v
    have hsum : (lamMin + ρ) * ‖v‖ ^ 2 ≤ 0 := by
      calc (lamMin + ρ) * ‖v‖ ^ 2 = lamMin * ‖v‖ ^ 2 + ρ * ‖v‖ ^ 2 := by ring
        _ ≤ 0 := by linarith
    have hsq : ‖v‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hsum hpos
    have hv0 : ‖v‖ = 0 := by nlinarith [norm_nonneg v]
    exact norm_eq_zero.1 hv0
  obtain ⟨xStar, hxStar⟩ := (LinearMap.injective_iff_surjective.1 hT_inj) (H z + ρ • y - g z)
  have hgrad : gradXpdqnModel g H ρ z xStar y = 0 := by
    rw [gradXpdqnModel_def, map_sub, smul_sub]
    have hxStar' : H xStar + ρ • xStar = H z + ρ • y - g z := hxStar
    calc g z + (H xStar - H z) + (ρ • xStar - ρ • y)
        = (H xStar + ρ • xStar) - (H z + ρ • y - g z) := by abel
      _ = 0 := sub_eq_zero.2 hxStar'
  have hxStar_min := (isMinOn_pdqnModel_x_iff g hH hpos hbound z xStar y).2 hgrad
  refine ⟨xStar, hxStar_min, fun x' hx' ↦ ?_⟩
  have h1 := (pdqnModel_x_sub_min_le_grad_sq g hH hpos hbound (x := x') hxStar_min).1
  have hle : pdqnModel g H ρ z x' y ≤ pdqnModel g H ρ z xStar y := hx' (Set.mem_univ xStar)
  have hmul : (lamMin + ρ) / 2 * ‖x' - xStar‖ ^ 2 ≤ 0 := by linarith
  have hsq : ‖x' - xStar‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hmul (by positivity)
  have h0 : ‖x' - xStar‖ = 0 := by nlinarith [norm_nonneg (x' - xStar)]
  exact sub_eq_zero.1 (norm_eq_zero.1 h0)

/-- Explicit linear equation `H x^* + ρ x^* = H z + ρ y - g(z)` for any `(P_x)` minimizer. -/
theorem pdqnModel_x_min_linear_eq
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hH : IsSelfAdjoint H) {ρ : ℝ} {z xStar y : EuclideanSpace ℝ (Fin n)}
    (hmin : IsMinOn (fun u ↦ pdqnModel g H ρ z u y) Set.univ xStar) :
    H xStar + ρ • xStar = H z + ρ • y - g z := by
  have hloc : IsLocalMin (fun u ↦ pdqnModel g H ρ z u y) xStar :=
    Eventually.of_forall fun u ↦ hmin (Set.mem_univ u)
  have hgrad : gradXpdqnModel g H ρ z xStar y = 0 := innerSL_eq_zero_iff'.1
    (IsLocalMin.hasFDerivAt_eq_zero hloc
      (hasGradientAt_pdqnModel_x g hH ρ z xStar y).hasFDerivAt)
  rw [gradXpdqnModel_def, map_sub, smul_sub] at hgrad
  calc H xStar + ρ • xStar
      = (g z + (H xStar - H z) + (ρ • xStar - ρ • y)) + (H z + ρ • y - g z) := by abel
    _ = H z + ρ • y - g z := by rw [hgrad, zero_add]

/-- Operator norm bound `‖H z‖ ≤ lamMax * ‖z‖` for a positive semidefinite self-adjoint operator
`H` satisfying `⟪v, H v⟫ ≤ lamMax * ‖v‖ ^ 2`. -/
theorem norm_apply_le_of_isSelfAdjoint
    {H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hH : IsSelfAdjoint H) {lamMax : ℝ}
    (hnonneg : ∀ v : EuclideanSpace ℝ (Fin n), 0 ≤ ⟪v, H v⟫_ℝ)
    (hupper : ∀ v : EuclideanSpace ℝ (Fin n), ⟪v, H v⟫_ℝ ≤ lamMax * ‖v‖ ^ 2)
    (z : EuclideanSpace ℝ (Fin n)) :
    ‖H z‖ ≤ lamMax * ‖z‖ := by
  by_cases hz : z = 0
  · subst hz; simp
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hlamMax : 0 ≤ lamMax := by
    nlinarith [hnonneg z, hupper z, sq_pos_of_pos hz_pos]
  by_cases hHz : H z = 0
  · rw [hHz, norm_zero]; exact mul_nonneg hlamMax hz_pos.le
  have hHz_pos : 0 < ‖H z‖ := norm_pos_iff.2 hHz
  let w : EuclideanSpace ℝ (Fin n) := (‖z‖ / ‖H z‖) • H z
  have hw_norm : ‖w‖ = ‖z‖ := by
    dsimp [w]; rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hHz_pos.ne']
  have hw_inner : ⟪w, H z⟫_ℝ = ‖z‖ * ‖H z‖ := by
    dsimp [w]; rw [real_inner_smul_left, real_inner_self_eq_norm_sq]; field_simp [hHz_pos.ne']
  have hsym : ⟪z, H w⟫_ℝ = ⟪w, H z⟫_ℝ := by
    have hsym' : ⟪H z, w⟫_ℝ = ⟪z, H w⟫_ℝ :=
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hH z w
    rw [← hsym', real_inner_comm]
  have hpol : 4 * ⟪w, H z⟫_ℝ = ⟪z + w, H (z + w)⟫_ℝ - ⟪z - w, H (z - w)⟫_ℝ := by
    rw [map_add, map_sub]; simp only [inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, hsym]; ring
  have hzw_norm : ‖z + w‖ ≤ 2 * ‖z‖ := by
    calc ‖z + w‖ ≤ ‖z‖ + ‖w‖ := norm_add_le z w
      _ = 2 * ‖z‖ := by rw [hw_norm]; ring
  have h4 : 4 * (‖z‖ * ‖H z‖) ≤ lamMax * (4 * ‖z‖ ^ 2) := by
    calc 4 * (‖z‖ * ‖H z‖)
        = ⟪z + w, H (z + w)⟫_ℝ - ⟪z - w, H (z - w)⟫_ℝ := by rw [← hw_inner, hpol]
      _ ≤ ⟪z + w, H (z + w)⟫_ℝ := sub_le_self _ (hnonneg (z - w))
      _ ≤ lamMax * ‖z + w‖ ^ 2 := hupper (z + w)
      _ ≤ lamMax * (2 * ‖z‖) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hzw_norm 2) hlamMax
      _ = lamMax * (4 * ‖z‖ ^ 2) := by ring
  exact le_of_mul_le_mul_left (by linarith) hz_pos

/-- Explicit norm bound `(lamMin + ρ) * ‖x^*‖ ≤ lamMax * ‖z‖ + ρ * ‖y‖ + ‖g z‖` for any
`(P_x)` minimizer. -/
theorem norm_xMin_le_of_isMinOn_pdqnModel
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hH : IsSelfAdjoint H) {ρ lamMin lamMax : ℝ} (hlam : 0 ≤ lamMin) (hρ : 0 ≤ ρ)
    (hbound : ∀ v : EuclideanSpace ℝ (Fin n),
      lamMin * ‖v‖ ^ 2 ≤ ⟪v, H v⟫_ℝ ∧ ⟪v, H v⟫_ℝ ≤ lamMax * ‖v‖ ^ 2)
    {z xStar y : EuclideanSpace ℝ (Fin n)}
    (hmin : IsMinOn (fun u ↦ pdqnModel g H ρ z u y) Set.univ xStar) :
    (lamMin + ρ) * ‖xStar‖ ≤ lamMax * ‖z‖ + ρ * ‖y‖ + ‖g z‖ := by
  have hHz := norm_apply_le_of_isSelfAdjoint hH
    (fun v ↦ (mul_nonneg hlam (sq_nonneg ‖v‖)).trans (hbound v).1) (fun v ↦ (hbound v).2) z
  have hlamz : 0 ≤ lamMax * ‖z‖ := (norm_nonneg (H z)).trans hHz
  by_cases hx : xStar = 0
  · subst hx; simp only [norm_zero, mul_zero]; positivity
  have hx_pos : 0 < ‖xStar‖ := norm_pos_iff.2 hx
  have heq := pdqnModel_x_min_linear_eq g hH hmin
  have hlower : (lamMin + ρ) * ‖xStar‖ ^ 2 ≤ ⟪xStar, H xStar + ρ • xStar⟫_ℝ := by
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    linarith [(hbound xStar).1]
  have htri : ‖H z + ρ • y - g z‖ ≤ lamMax * ‖z‖ + ρ * ‖y‖ + ‖g z‖ := by
    have hsm : ‖ρ • y‖ = ρ * ‖y‖ := by rw [norm_smul, Real.norm_of_nonneg hρ]
    linarith [norm_sub_le (H z + ρ • y) (g z), norm_add_le (H z) (ρ • y)]
  have hrhs : ⟪xStar, H z + ρ • y - g z⟫_ℝ ≤ ‖xStar‖ * (lamMax * ‖z‖ + ρ * ‖y‖ + ‖g z‖) :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left htri hx_pos.le)
  rw [heq] at hlower
  exact le_of_mul_le_mul_left (by nlinarith) hx_pos

/-- Equivalence between `p = Optimization.metricProj S x` and distance minimization on a
nonempty closed convex set `S` in a Hilbert space. -/
theorem eq_metricProj_iff_norm_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {S : Set E} (hne : S.Nonempty) (hclosed : IsClosed S)
    (hconv : Convex ℝ S) {x p : E} :
    p = Optimization.metricProj S x ↔ p ∈ S ∧ ∀ y ∈ S, ‖x - p‖ ≤ ‖x - y‖ := by
  constructor
  · rintro rfl
    refine ⟨Optimization.metricProj_mem hne hclosed hconv x, fun y hy ↦ ?_⟩
    set q := Optimization.metricProj S x
    have hvi := Optimization.inner_sub_metricProj_le_zero hne hclosed hconv x hy
    have hsq : ‖x - q‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
      have hid : x - y = (x - q) - (y - q) := by abel
      rw [hid, norm_sub_sq_real (x - q) (y - q)]
      nlinarith [sq_nonneg ‖y - q‖]
    exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq
  · rintro ⟨hp, hmin⟩
    set q := Optimization.metricProj S x
    have hq := Optimization.metricProj_mem hne hclosed hconv x
    have hvi := Optimization.inner_sub_metricProj_le_zero hne hclosed hconv x hp
    have hle : ‖x - p‖ ^ 2 ≤ ‖x - q‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hmin q hq) 2
    have hge : ‖x - q‖ ^ 2 + ‖p - q‖ ^ 2 ≤ ‖x - p‖ ^ 2 := by
      have hid : x - p = (x - q) - (p - q) := by abel
      rw [hid, norm_sub_sq_real (x - q) (p - q)]
      linarith
    have hpq0 : ‖p - q‖ = 0 := by nlinarith [norm_nonneg (p - q)]
    exact sub_eq_zero.1 (norm_eq_zero.1 hpq0)

/-- Equivalence between `(P_y)` minimization and minimizing `‖xNext - y‖` over
`C ∩ supportSubspace Lnext` when `0 < ρ` and `Lnext.card ≤ s`. -/
theorem isMinOn_pdqnModel_y_iff_norm_sq
    {C : Set (EuclideanSpace ℝ (Fin n))} {s : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    {ρ : ℝ} (hρ : 0 < ρ) (z xNext yNext : EuclideanSpace ℝ (Fin n))
    {Lnext : Finset (Fin n)} (hLcard : Lnext.card ≤ s) :
    (yNext ∈ C ∩ cardinalitySet n s ∧ supportSet yNext ⊆ Lnext ∧
        ∀ y ∈ C ∩ cardinalitySet n s, supportSet y ⊆ Lnext →
          pdqnModel g H ρ z xNext yNext ≤ pdqnModel g H ρ z xNext y) ↔
      yNext ∈ C ∩ (supportSubspace Lnext : Set (EuclideanSpace ℝ (Fin n))) ∧
        ∀ y ∈ C ∩ (supportSubspace Lnext : Set (EuclideanSpace ℝ (Fin n))),
          ‖xNext - yNext‖ ≤ ‖xNext - y‖ := by
  have hmem : ∀ y : EuclideanSpace ℝ (Fin n),
      (y ∈ C ∩ cardinalitySet n s ∧ supportSet y ⊆ Lnext) ↔
        y ∈ C ∩ (supportSubspace Lnext : Set (EuclideanSpace ℝ (Fin n))) := fun y ↦
    ⟨fun ⟨⟨hyC, _⟩, hyL⟩ ↦ ⟨hyC, supportSet_subset_iff_mem_supportSubspace.1 hyL⟩,
     fun ⟨hyC, hyS⟩ ↦
       ⟨⟨hyC, by
         rw [mem_cardinalitySet_iff, ← card_supportSet_eq_l0Norm]
         exact (Finset.card_le_card
           (supportSet_subset_iff_mem_supportSubspace.2 hyS)).trans hLcard⟩,
        supportSet_subset_iff_mem_supportSubspace.2 hyS⟩⟩
  have hobj : ∀ y₁ y₂ : EuclideanSpace ℝ (Fin n),
      pdqnModel g H ρ z xNext y₁ ≤ pdqnModel g H ρ z xNext y₂ ↔
        ‖xNext - y₁‖ ≤ ‖xNext - y₂‖ := fun y₁ y₂ ↦ by
    rw [pdqnModel_def, pdqnModel_def]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hmul :
          (1 / 2 : ℝ) * ρ * ‖xNext - y₁‖ ^ 2 ≤ (1 / 2 : ℝ) * ρ * ‖xNext - y₂‖ ^ 2 := by
        linarith
      exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
        (le_of_mul_le_mul_left hmul (by positivity))
    · have hsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2)
        (by positivity : 0 ≤ (1 / 2 : ℝ) * ρ)
      linarith
  refine ⟨fun ⟨hyN1, hyN2, hmin⟩ ↦ ⟨(hmem yNext).1 ⟨hyN1, hyN2⟩, fun y hyS ↦ ?_⟩,
    fun ⟨hyS, hmin⟩ ↦ ?_⟩
  · have hy' := (hmem y).2 hyS
    exact (hobj yNext y).1 (hmin y hy'.1 hy'.2)
  · have hy' := (hmem yNext).2 hyS
    exact ⟨hy'.1, hy'.2, fun y hyC hyL ↦ (hobj yNext y).2 (hmin y ((hmem y).1 ⟨hyC, hyL⟩))⟩

/-- Characterization of the `(P_y)` subproblem solution via `Optimization.metricProj`. -/
theorem isMinOn_pdqnModel_y_iff_metricProj
    {C : Set (EuclideanSpace ℝ (Fin n))} (hclosed : IsClosed C) (hconv : Convex ℝ C)
    {s : ℕ} (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    {ρ : ℝ} (hρ : 0 < ρ) (z xNext yNext : EuclideanSpace ℝ (Fin n))
    {Lnext : Finset (Fin n)} (hLcard : Lnext.card ≤ s)
    (hne : (C ∩ (supportSubspace Lnext : Set (EuclideanSpace ℝ (Fin n)))).Nonempty) :
    (yNext ∈ C ∩ cardinalitySet n s ∧ supportSet yNext ⊆ Lnext ∧
        ∀ y ∈ C ∩ cardinalitySet n s, supportSet y ⊆ Lnext →
          pdqnModel g H ρ z xNext yNext ≤ pdqnModel g H ρ z xNext y) ↔
      yNext =
        Optimization.metricProj
          (C ∩ (supportSubspace Lnext : Set (EuclideanSpace ℝ (Fin n)))) xNext := by
  rw [isMinOn_pdqnModel_y_iff_norm_sq g H hρ z xNext yNext hLcard]
  exact (eq_metricProj_iff_norm_le hne (hclosed.inter (isClosed_supportSubspace Lnext))
    (hconv.inter (supportSubspace Lnext).convex)).symm

private lemma exists_eq_of_step_le {f : ℕ → ℕ} {a b s : ℕ}
    (hab : a ≤ b) (hb : f b ≤ s) (ha : s ≤ f a)
    (hstep : ∀ k, a ≤ k → k < b → f k ≤ f (k + 1) + 1) :
    ∃ i, a ≤ i ∧ i ≤ b ∧ f i = s := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hab
  subst hm
  induction m with
  | zero =>
    simp only [add_zero] at hb
    exact ⟨a, le_rfl, le_rfl, by omega⟩
  | succ m ih =>
    by_cases hfb : f (a + (m + 1)) = s
    · exact ⟨a + (m + 1), by omega, le_rfl, hfb⟩
    · have hprev : f (a + m) ≤ f (a + (m + 1)) + 1 := by
        rw [← add_assoc]
        exact hstep (a + m) (by omega) (by omega)
      have hprev_le : f (a + m) ≤ s := by omega
      obtain ⟨i, hi1, hi2, hi3⟩ := ih (Nat.le_add_right a m) hprev_le
        fun k hk1 hk2 ↦ hstep k hk1 (by omega)
      exact ⟨i, hi1, by omega, hi3⟩

/-- Existence of an index `i ∈ [1, n + 1]` satisfying `|I₁(y) ∪ S^π_{[i, n]}| = s`. -/
theorem exists_permSegment_card_eq {s : ℕ} (hs : s ≤ n) (π : Equiv.Perm (Fin n))
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ cardinalitySet n s) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ n + 1 ∧ (supportSet y ∪ permSegment π i n).card = s := by
  let f : ℕ → ℕ := fun i ↦ (supportSet y ∪ permSegment π i n).card
  have htop : f (n + 1) ≤ s := by
    have hperm : permSegment π (n + 1) n = ∅ := by rw [permSegment_def, ite_eq_right (by omega)]
    rw [mem_cardinalitySet_iff, ← card_supportSet_eq_l0Norm] at hy
    simpa [f, hperm] using hy
  have hbot : s ≤ f 1 := by
    by_cases hn : n = 0
    · omega
    · have hperm : permSegment π 1 n = Finset.univ := by
        rw [permSegment_def, ite_eq_left (by omega)]
        ext j
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact ⟨π.symm j, by omega, by simp⟩
      have huniv : supportSet y ∪ permSegment π 1 n = Finset.univ := by
        rw [hperm]; exact Finset.union_eq_right.2 (Finset.subset_univ _)
      dsimp [f]; rw [huniv, Finset.card_univ, Fintype.card_fin]; exact hs
  have hstep : ∀ k, 1 ≤ k → k < n + 1 → f k ≤ f (k + 1) + 1 := by
    intro k hk1 hk2
    let k₀ : Fin n := ⟨k - 1, by omega⟩
    have hsub : permSegment π k n ⊆ insert (π k₀) (permSegment π (k + 1) n) := by
      intro j hj
      rw [permSegment_def, ite_eq_left (by omega), Finset.mem_image] at hj
      rcases hj with ⟨m, hm, rfl⟩
      rw [Finset.mem_filter] at hm
      simp only [Finset.mem_univ, true_and] at hm
      rw [Finset.mem_insert]
      by_cases hmk : m.1 + 1 = k
      · left; congr 1; exact Fin.ext (by dsimp [k₀]; omega)
      · right; rw [permSegment_def, ite_eq_left (by omega), Finset.mem_image]
        exact ⟨m, Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩, rfl⟩
    have hsub' :
        supportSet y ∪ permSegment π k n ⊆
          insert (π k₀) (supportSet y ∪ permSegment π (k + 1) n) := fun j hj ↦ by
      rcases Finset.mem_union.1 hj with hjy | hjp
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hjy)
      · exact Finset.insert_subset_insert (π k₀) Finset.subset_union_right (hsub hjp)
    exact (Finset.card_le_card hsub').trans (Finset.card_insert_le _ _)
  exact exists_eq_of_step_le (by omega) htop hbot hstep

/-- Well-definedness of one inner-loop iteration (`Algorithm 1`, lines 8-11) of `PD-QN`. -/
theorem exists_isPDQNInnerStep {C : Set (EuclideanSpace ℝ (Fin n))}
    (hclosed : IsClosed C) (hconv : Convex ℝ C) {s : ℕ} (hs : s ≤ n)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hH : IsSelfAdjoint H) {ρ lamMin : ℝ} (hρ : 0 < ρ) (hpos : 0 < lamMin + ρ)
    (hbound : ∀ v : EuclideanSpace ℝ (Fin n), lamMin * ‖v‖ ^ 2 ≤ ⟪v, H v⟫_ℝ)
    {z yPrev : EuclideanSpace ℝ (Fin n)} (hyPrev : yPrev ∈ C ∩ cardinalitySet n s) :
    ∃ xNext yNext : EuclideanSpace ℝ (Fin n), ∃ Lnext : Finset (Fin n),
      IsPDQNInnerStep C s g H ρ z yPrev xNext yNext Lnext := by
  obtain ⟨xNext, hxNext_min, _⟩ :=
    existsUnique_isMinOn_pdqnModel_x g hH hpos hbound z yPrev
  obtain ⟨π, hπ⟩ :=
    exists_isSortingPerm (-symTransform C (-gradXpdqnModel g H ρ z xNext yPrev))
  obtain ⟨i, hi1, hi2, hcard⟩ := exists_permSegment_card_eq hs π hyPrev.2
  let Lnext : Finset (Fin n) := supportSet yPrev ∪ permSegment π i n
  have hneL : (C ∩ (supportSubspace Lnext : Set (EuclideanSpace ℝ (Fin n)))).Nonempty :=
    ⟨yPrev, hyPrev.1, supportSet_subset_iff_mem_supportSubspace.1 Finset.subset_union_left⟩
  let yNext : EuclideanSpace ℝ (Fin n) :=
    Optimization.metricProj (C ∩ (supportSubspace Lnext : Set (EuclideanSpace ℝ (Fin n)))) xNext
  have hyNext :=
    (isMinOn_pdqnModel_y_iff_metricProj hclosed hconv g H hρ z xNext yNext hcard.le hneL).2 rfl
  refine ⟨xNext, yNext, Lnext, ?_⟩
  rw [isPDQNInnerStep_def]
  exact ⟨fun x ↦ hxNext_min (Set.mem_univ x),
    ⟨π, hπ, i, hi1, hi2, rfl, hcard⟩, hyNext.1, hyNext.2.1, hyNext.2.2⟩

end SubproblemsAndWellDefinedness

end Papers.arxiv_2601_12383
