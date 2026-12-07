module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Wang, "Local Stability and
   Quantitative Bounds for the Betke-Henk-Wills Conjecture", arXiv:2603.00007,
   https://arxiv.org/abs/2603.00007v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_00007.Defs
public import TauCeti.Analysis.InnerProductSpace.SpecialOrthogonal

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Card
import Papers.arxiv_2603_00007.SuccessiveMinimaPerturbation

/-!
# Orthogonal Parallelotopes and Local Rotational Stability

This module formalizes Sections 3 and 4 of Chao Wang's preprint *Quantitative Stability of
the Betke-Henk-Wills Conjecture* (`arXiv:2603.00007v2`, March 2026) under standard Lean axioms:

## Main declarations

* `Papers.arxiv_2603_00007.latticePointCount_axisBox`: exact lattice point count
  `G(K, ℤ^d) = ∏_{i=1}^d (2 ⌊α_i⌋ + 1)` for an axis-aligned box `K = ∏ [-α_i, α_i]`.
* `Papers.arxiv_2603_00007.successiveMin_axisBox`: exact successive minima
  `λ_i(K, ℤ^d) = 1 / α_i` when `α_1 ≥ … ≥ α_d > 0`.
* `Papers.arxiv_2603_00007.betkeHenkWills_axisBox`: proof of the Betke-Henk-Wills
  inequality for all axis-aligned boxes (Section 3, Theorem 3).
* `Papers.arxiv_2603_00007.rotatedBox`: rotated box `K_R = R K_0` for `R ∈ SO(d)`.
* `Papers.arxiv_2603_00007.strict_betkeHenkWills_rotated_intBox`: strict inequality
  `G(K_R, ℤ^d) < ∏_{i=1}^d ⌊2 / λ_i(K_R, ℤ^d) + 1⌋` for small non-trivial rotations
  `R ∈ SO(d)` of any integer box `K_0` (Section 4, Theorem 4).
* `Papers.arxiv_2603_00007.exists_small_nontrivial_rotation_fin_two`: existence of
  arbitrarily small non-trivial planar rotations in `SO(2)`.
* `Papers.arxiv_2603_00007.strict_betkeHenkWills_rotated_intBox_nonvacuous`:
  two-dimensional non-vacuity witness on `[-2, 2] × [-1, 1]`.

## Source correspondence

* Section 3, Theorem 3: `latticePointCount_axisBox`,
  `successiveMin_axisBox`, `bhwProduct_axisBox`, `betkeHenkWills_axisBox`.
* Section 4, Theorem 4: `latticePointCount_rotated_intBox_lt`,
  `successiveMin_rotatedBox_le_of_le_ratio`, `strict_betkeHenkWills_rotated_intBox`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_00007

open Module Set
open scoped Pointwise Topology

/-! ### Exact Invariants and Betke-Henk-Wills Inequality for Axis-Aligned Boxes -/

/-- Exact lattice point count `G(K, ℤ^d) = ∏_{i=1}^d (2 ⌊α_i⌋ + 1)` for an axis-aligned box
`K = ∏_{i=1}^d [-α_i, α_i]` with positive semi-axes `α_i > 0`. -/
theorem latticePointCount_axisBox {d : ℕ} (α : Fin d → ℝ) (hα : ∀ i, 0 < α i) :
    latticePointCount (stdLattice d) (axisBox α hα) =
      ∏ i : Fin d, (2 * Int.toNat ⌊α i⌋ + 1) := by
  classical
  let boxFinset : Finset (Fin d → ℤ) :=
    Fintype.piFinset fun i : Fin d ↦ Finset.Icc (-⌊α i⌋) ⌊α i⌋
  have hncard : Set.ncard ((axisBox α hα : Set (EuclideanSpace ℝ (Fin d))) ∩
      (stdLattice d : Set (EuclideanSpace ℝ (Fin d)))) =
      Set.ncard (boxFinset : Set (Fin d → ℤ)) := by
    refine (Set.ncard_congr
      (fun (z : Fin d → ℤ) (_ : z ∈ (boxFinset : Set (Fin d → ℤ))) ↦
        (WithLp.toLp 2 (fun i ↦ (z i : ℝ)) : EuclideanSpace ℝ (Fin d)))
      ?_ ?_ ?_).symm
    · intro z hz
      rw [Finset.mem_coe, Fintype.mem_piFinset] at hz
      refine ⟨?_, ?_⟩
      · rw [SetLike.mem_coe, mem_axisBox_iff]
        intro i
        have hzi := Finset.mem_Icc.1 (hz i)
        rw [abs_le]
        constructor
        · have h1 : (-⌊α i⌋ : ℝ) ≤ (z i : ℝ) := by exact_mod_cast hzi.1
          have h2 : (⌊α i⌋ : ℝ) ≤ α i := Int.floor_le (α i)
          linarith
        · exact Int.le_floor.1 hzi.2
      · rw [SetLike.mem_coe, mem_stdLattice_iff]
        intro i
        exact ⟨z i, rfl⟩
    · intro z₁ z₂ _ _ heq
      ext i
      have hcoord : (z₁ i : ℝ) = (z₂ i : ℝ) := congr_arg (fun w ↦ w i) heq
      exact Int.cast_injective hcoord
    · intro x hx
      obtain ⟨hxBox, hxLat⟩ := hx
      rw [SetLike.mem_coe, mem_stdLattice_iff] at hxLat
      choose z hz using hxLat
      refine ⟨z, ?_, ?_⟩
      · rw [Finset.mem_coe, Fintype.mem_piFinset]
        intro i
        rw [Finset.mem_Icc]
        have hxi := (mem_axisBox_iff.1 hxBox) i
        rw [hz i, abs_le] at hxi
        refine ⟨?_, Int.le_floor.2 hxi.2⟩
        have hneg : ((-z i : ℤ) : ℝ) ≤ α i := by
          push_cast
          linarith
        have hneg_fl : -z i ≤ ⌊α i⌋ := Int.le_floor.2 hneg
        omega
      · ext i
        exact (hz i).symm
  rw [latticePointCount_def, hncard, Set.ncard_coe_finset, Fintype.card_piFinset]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Int.card_Icc]
  have hfl_nonneg : 0 ≤ ⌊α i⌋ := Int.floor_nonneg.2 (hα i).le
  omega

/-- The successive minima of `ℤ^d` with respect to an axis-aligned box `∏ [-α_i, α_i]` with
ordered semi-axes `α_0 ≥ … ≥ α_{d-1} > 0` are `λ_k(K, ℤ^d) = 1 / α_k`. -/
theorem successiveMin_axisBox {d : ℕ} (α : Fin d → ℝ) (hα : ∀ i, 0 < α i)
    (hanti : Antitone α) (k : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))) :
    ZLattice.successiveMin (stdLattice d) (axisBox α hα) k =
      1 / α (k.cast (finrank_euclideanSpace_fin (𝕜 := ℝ))) := by
  classical
  let k' : Fin d := k.cast (finrank_euclideanSpace_fin (𝕜 := ℝ))
  let idx : Fin (k.1 + 1) → Fin d := fun j ↦
    ⟨j.1, Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt k'.isLt)⟩
  have hidx_inj : Function.Injective idx :=
    fun _ _ h ↦ Fin.ext (congr_arg (fun m : Fin d ↦ m.1) h)
  have hli : LinearIndependent ℝ (fun j ↦ EuclideanSpace.basisFun (Fin d) ℝ (idx j)) :=
    (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.linearIndependent.comp idx hidx_inj
  have hmem_lat : ∀ j, EuclideanSpace.basisFun (Fin d) ℝ (idx j) ∈ stdLattice d := fun j ↦
    basisFun_mem_stdLattice (idx j)
  have hmem_dil : ∀ j, EuclideanSpace.basisFun (Fin d) ℝ (idx j) ∈
      (1 / α k') • (axisBox α hα : Set (EuclideanSpace ℝ (Fin d))) := by
    intro j
    rw [← ConvexBody.gauge_le_iff_mem_smul (zero_mem_interior_axisBox α hα)
      (div_pos zero_lt_one (hα k')), gauge_axisBox_le_iff α hα (div_pos zero_lt_one (hα k'))]
    intro m
    by_cases hm : m = idx j
    · subst hm
      have hle : α k' ≤ α (idx j) := hanti (Nat.lt_succ_iff.1 j.isLt)
      have hcoord : |(EuclideanSpace.basisFun (Fin d) ℝ (idx j)) (idx j)| = 1 := by
        simp [EuclideanSpace.basisFun_apply]
      rw [hcoord]
      exact one_div_le_one_div_of_le (hα k') hle
    · have hcoord : (EuclideanSpace.basisFun (Fin d) ℝ (idx j)) m = 0 := by
        simp [EuclideanSpace.basisFun_apply, Ne.symm hm]
      rw [hcoord, abs_zero, zero_div]
      exact (div_pos zero_lt_one (hα k')).le
  refine le_antisymm ?_ ?_
  · exact ZLattice.successiveMin_le (t := 1 / α k') (div_pos zero_lt_one (hα k')).le
      hli hmem_lat hmem_dil
  · rw [ZLattice.successiveMin_def]
    refine le_csInf ⟨1 / α k', (div_pos zero_lt_one (hα k')).le,
      fun j ↦ EuclideanSpace.basisFun (Fin d) ℝ (idx j), hli,
      fun j ↦ ⟨hmem_lat j, hmem_dil j⟩⟩ ?_
    rintro t ⟨ht, v, hv_li, hvLK⟩
    by_contra hlt
    push Not at hlt
    let subBasis : Fin k'.1 → EuclideanSpace ℝ (Fin d) := fun m ↦
      EuclideanSpace.basisFun (Fin d) ℝ ⟨m.1, lt_trans m.isLt k'.isLt⟩
    let V : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
      Submodule.span ℝ (Set.range subBasis)
    have hv_mem_V : ∀ j : Fin (k.1 + 1), v j ∈ V := by
      intro j
      have hv_coord_zero : ∀ m : Fin d, k' ≤ m → (v j) m = 0 := by
        intro m hm
        obtain ⟨y, hyK, hy⟩ := (Set.mem_smul_set).1 (hvLK j).2
        have hym : |y m| ≤ α m := (mem_axisBox_iff.1 hyK) m
        have hvm_le : |(v j) m| < 1 := by
          have h1 : (v j) m = t * y m := by
            have := congr_arg (fun w : EuclideanSpace ℝ (Fin d) ↦ w m) hy
            simpa using this.symm
          rw [h1, abs_mul, abs_of_nonneg ht]
          calc
            t * |y m| ≤ t * α m := mul_le_mul_of_nonneg_left hym ht
            _ ≤ t * α k' := mul_le_mul_of_nonneg_left (hanti hm) ht
            _ < (1 / α k') * α k' := mul_lt_mul_of_pos_right hlt (hα k')
            _ = 1 := one_div_mul_cancel (hα k').ne'
        obtain ⟨z, hz⟩ := mem_stdLattice_iff.1 (hvLK j).1 m
        rw [hz] at hvm_le
        have hz_abs : |(z : ℝ)| < 1 := hvm_le
        have hz_int : |z| < 1 := by exact_mod_cast hz_abs
        obtain ⟨hgt, hlt1⟩ := abs_lt.1 hz_int
        have hz0 : z = 0 := by omega
        simp [hz, hz0]
      have hdecomp : v j =
          ∑ m : Fin k'.1, (v j ⟨m.1, lt_trans m.isLt k'.isLt⟩) • subBasis m := by
        conv_lhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (v j)]
        have hsum_filt :
            ∑ i : Fin d, ((EuclideanSpace.basisFun (Fin d) ℝ).repr (v j) i) •
              EuclideanSpace.basisFun (Fin d) ℝ i =
            ∑ i ∈ Finset.univ.filter (fun m : Fin d ↦ m < k'),
              ((EuclideanSpace.basisFun (Fin d) ℝ).repr (v j) i) •
                EuclideanSpace.basisFun (Fin d) ℝ i := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun m _ hm_not ↦ ?_
          rw [Finset.mem_filter, not_and, not_lt] at hm_not
          simp [hv_coord_zero m (hm_not (Finset.mem_univ m))]
        rw [hsum_filt]
        refine Finset.sum_bij
          (fun m (hm : m ∈ Finset.univ.filter (fun m : Fin d ↦ m < k')) ↦
            (⟨m.1, (Finset.mem_filter.1 hm).2⟩ : Fin k'.1))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Fin.ext (congr_arg (fun a : Fin k'.1 ↦ a.1) h))
          (fun m _ ↦ ⟨⟨m.1, lt_trans m.isLt k'.isLt⟩,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, m.isLt⟩, by ext; rfl⟩)
          fun _ _ ↦ rfl
      rw [hdecomp]
      refine Submodule.sum_mem V fun m _ ↦ ?_
      exact Submodule.smul_mem V _ (Submodule.subset_span (Set.mem_range_self m))
    have hspan_le : Submodule.span ℝ (Set.range v) ≤ V :=
      Submodule.span_le.2 (Set.range_subset_iff.2 hv_mem_V)
    have hfinrank_le : Module.finrank ℝ (Submodule.span ℝ (Set.range v)) ≤ Module.finrank ℝ V :=
      Submodule.finrank_mono hspan_le
    rw [finrank_span_eq_card hv_li, Fintype.card_fin] at hfinrank_le
    have hV_le : Module.finrank ℝ V ≤ k'.1 := by
      have hcard := finrank_range_le_card (R := ℝ) subBasis
      rw [Set.finrank, Fintype.card_fin] at hcard
      exact hcard
    have hk_eq : k'.1 = k.1 := rfl
    omega

/-- Exact Betke-Henk-Wills bound `∏_{i=1}^d ⌊2 α_i + 1⌋` for an axis-aligned box with
ordered positive semi-axes `α_0 ≥ … ≥ α_{d-1} > 0`. -/
theorem bhwProduct_axisBox {d : ℕ} (α : Fin d → ℝ) (hα : ∀ i, 0 < α i)
    (hanti : Antitone α) :
    bhwProduct (stdLattice d) (axisBox α hα) =
      ∏ i : Fin d, Int.toNat ⌊2 * α i + 1⌋ := by
  rw [bhwProduct_def]
  refine Finset.prod_bij
    (fun (k : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))) _ ↦
      k.cast (finrank_euclideanSpace_fin (𝕜 := ℝ)))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (congr_arg (fun m : Fin d ↦ m.1) h))
    (fun i _ ↦ ⟨i.cast (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm, Finset.mem_univ _,
      by ext; rfl⟩)
    fun k _ ↦ ?_
  rw [successiveMin_axisBox α hα hanti k]
  have hdiv : 2 / (1 / α (k.cast (finrank_euclideanSpace_fin (𝕜 := ℝ)))) =
      2 * α (k.cast (finrank_euclideanSpace_fin (𝕜 := ℝ))) := by
    rw [one_div, div_inv_eq_mul, mul_comm]
  rw [hdiv]

/-- **Betke-Henk-Wills Inequality for Orthogonal Parallelotopes**: every axis-aligned box
`K = ∏_{i=1}^d [-α_i, α_i]` with `α_1 ≥ … ≥ α_d > 0` satisfies
`G(K, ℤ^d) ≤ ∏_{i=1}^d ⌊2 / λ_i(K, ℤ^d) + 1⌋`. -/
theorem betkeHenkWills_axisBox {d : ℕ} (α : Fin d → ℝ) (hα : ∀ i, 0 < α i)
    (hanti : Antitone α) :
    BetkeHenkWillsHolds (stdLattice d) (axisBox α hα) := by
  rw [betkeHenkWillsHolds_iff, latticePointCount_axisBox α hα, bhwProduct_axisBox α hα hanti]
  refine Finset.prod_le_prod fun i _ ↦ ?_
  have hfl_nonneg : 0 ≤ ⌊α i⌋ := Int.floor_nonneg.2 (hα i).le
  have hle_int : (2 * ⌊α i⌋ + 1 : ℤ) ≤ ⌊2 * α i + 1⌋ := by
    rw [Int.le_floor]
    push_cast
    linarith [Int.floor_le (α i)]
  have hnat : Int.toNat (2 * ⌊α i⌋ + 1) ≤ Int.toNat ⌊2 * α i + 1⌋ :=
    Int.toNat_le_toNat hle_int
  have hcast : Int.toNat (2 * ⌊α i⌋ + 1) = 2 * Int.toNat ⌊α i⌋ + 1 := by omega
  omega

/-! ### Rotated Boxes and Local Stability in Critical Configurations -/

/-- The rotated box `K_R = R K_0` obtained by applying `R ∈ SO(d)` to `axisBox α hα`. -/
noncomputable def rotatedBox {d : ℕ} (α : Fin d → ℝ) (hα : ∀ i, 0 < α i)
    (R : TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin d))) :
    ConvexBody (EuclideanSpace ℝ (Fin d)) :=
  (axisBox α hα).map (R : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))

section OrthogonalHelpers

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Every element of `TauCeti.specialOrthogonalGroup V` preserves Euclidean norms. -/
theorem norm_so_apply (R : TauCeti.specialOrthogonalGroup V) (x : V) :
    ‖(R : V →L[ℝ] V) x‖ = ‖x‖ :=
  (Unitary.linearIsometryEquiv (R : unitary (V →L[ℝ] V))).norm_map x

/-- Left-inverse property `R (R⁻¹ x) = x` for `R ∈ TauCeti.specialOrthogonalGroup V`. -/
theorem so_apply_inv_apply (R : TauCeti.specialOrthogonalGroup V) (x : V) :
    (R : V →L[ℝ] V) (((R⁻¹ : TauCeti.specialOrthogonalGroup V) : V →L[ℝ] V) x) = x := by
  have hmul : ((R : unitary (V →L[ℝ] V)) * (R : unitary (V →L[ℝ] V))⁻¹ : unitary (V →L[ℝ] V)) = 1 :=
    mul_inv_cancel _
  exact DFunLike.congr_fun (congr_arg Subtype.val hmul) x

/-- Right-inverse property `R⁻¹ (R x) = x` for `R ∈ TauCeti.specialOrthogonalGroup V`. -/
theorem so_inv_apply_apply (R : TauCeti.specialOrthogonalGroup V) (x : V) :
    ((R⁻¹ : TauCeti.specialOrthogonalGroup V) : V →L[ℝ] V) ((R : V →L[ℝ] V) x) = x := by
  have hmul : ((R : unitary (V →L[ℝ] V))⁻¹ * (R : unitary (V →L[ℝ] V)) : unitary (V →L[ℝ] V)) = 1 :=
    inv_mul_cancel _
  exact DFunLike.congr_fun (congr_arg Subtype.val hmul) x

/-- The inverse of `R ∈ TauCeti.specialOrthogonalGroup V` has the same operator distance to the
identity as `R`: `‖R⁻¹ - I‖ = ‖R - I‖`. -/
theorem norm_so_inv_sub_id_eq (R : TauCeti.specialOrthogonalGroup V) :
    ‖((R⁻¹ : TauCeti.specialOrthogonalGroup V) : V →L[ℝ] V) - ContinuousLinearMap.id ℝ V‖ =
      ‖(R : V →L[ℝ] V) - ContinuousLinearMap.id ℝ V‖ := by
  have hvec : ∀ x : V,
      ‖(((R⁻¹ : TauCeti.specialOrthogonalGroup V) : V →L[ℝ] V) - ContinuousLinearMap.id ℝ V) x‖ =
        ‖((R : V →L[ℝ] V) - ContinuousLinearMap.id ℝ V) x‖ := by
    intro x
    have h1 : (R : V →L[ℝ] V)
        ((((R⁻¹ : TauCeti.specialOrthogonalGroup V) : V →L[ℝ] V) -
          ContinuousLinearMap.id ℝ V) x) = x - (R : V →L[ℝ] V) x := by
      rw [sub_apply, map_sub, so_apply_inv_apply, ContinuousLinearMap.id_apply]
    calc
      ‖(((R⁻¹ : TauCeti.specialOrthogonalGroup V) : V →L[ℝ] V) -
            ContinuousLinearMap.id ℝ V) x‖
          = ‖(R : V →L[ℝ] V) ((((R⁻¹ : TauCeti.specialOrthogonalGroup V) : V →L[ℝ] V) -
              ContinuousLinearMap.id ℝ V) x)‖ := (norm_so_apply R _).symm
      _ = ‖x - (R : V →L[ℝ] V) x‖ := by rw [h1]
      _ = ‖((R : V →L[ℝ] V) - ContinuousLinearMap.id ℝ V) x‖ := by
          rw [norm_sub_rev]
          rfl
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    rw [hvec x]
    exact ((R : V →L[ℝ] V) - ContinuousLinearMap.id ℝ V).le_opNorm x
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    rw [← hvec x]
    exact (((R⁻¹ : TauCeti.specialOrthogonalGroup V) : V →L[ℝ] V) -
      ContinuousLinearMap.id ℝ V).le_opNorm x

end OrthogonalHelpers

/-- Membership in `rotatedBox α hα R` is equivalent to membership of `R⁻¹ y` in `axisBox α hα`. -/
theorem mem_rotatedBox_iff {d : ℕ} {α : Fin d → ℝ} {hα : ∀ i, 0 < α i}
    {R : TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin d))}
    {y : EuclideanSpace ℝ (Fin d)} :
    y ∈ rotatedBox α hα R ↔
      ((R⁻¹ : TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin d))) :
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) y ∈ axisBox α hα := by
  rw [rotatedBox, ConvexBody.mem_map]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx, rfl⟩
    rw [so_inv_apply_apply]
    exact hx
  · intro hy
    refine ⟨((R⁻¹ : TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin d))) :
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) y, hy, so_apply_inv_apply R y⟩

private theorem zero_mem_interior_rotatedBox {d : ℕ} (α : Fin d → ℝ) (hα : ∀ i, 0 < α i)
    (R : TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin d))) :
    0 ∈ interior ((rotatedBox α hα R : ConvexBody (EuclideanSpace ℝ (Fin d))) :
      Set (EuclideanSpace ℝ (Fin d))) := by
  let eR : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (Unitary.linearIsometryEquiv (R : unitary _)).toContinuousLinearEquiv
  have heq : rotatedBox α hα R = (axisBox α hα).map (eR : _ →L[ℝ] _) := rfl
  rw [heq]
  exact zero_mem_interior_map_of_equiv (zero_mem_interior_axisBox α hα) eR

private theorem gauge_rotatedBox_basis_le {d : ℕ} (α : Fin d → ℝ) (hα : ∀ i, 0 < α i)
    (R : TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin d)))
    (hsmall : ∀ i j : Fin d,
      ‖(R : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) -
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ ≤ α j / α i)
    (i : Fin d) :
    gauge ((rotatedBox α hα R : ConvexBody (EuclideanSpace ℝ (Fin d))) :
      Set (EuclideanSpace ℝ (Fin d))) (EuclideanSpace.basisFun (Fin d) ℝ i) ≤ 1 / α i := by
  have hR0 := zero_mem_interior_rotatedBox α hα R
  let Rinv : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ((R⁻¹ : TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin d))) :
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
  rw [ConvexBody.gauge_le_iff_mem_smul hR0 (div_pos zero_lt_one (hα i)),
    Set.mem_smul_set_iff_inv_smul_mem₀ (div_pos zero_lt_one (hα i)).ne',
    SetLike.mem_coe, mem_rotatedBox_iff, map_smul, ← SetLike.mem_coe,
    ← Set.mem_smul_set_iff_inv_smul_mem₀ (div_pos zero_lt_one (hα i)).ne',
    ← ConvexBody.gauge_le_iff_mem_smul (zero_mem_interior_axisBox α hα)
      (div_pos zero_lt_one (hα i)),
    gauge_axisBox_le_iff α hα (div_pos zero_lt_one (hα i))]
  intro j
  by_cases hji : j = i
  · subst hji
    have hcoord_le : |Rinv (EuclideanSpace.basisFun (Fin d) ℝ j) j| ≤ 1 := by
      rw [← Real.norm_eq_abs]
      calc
        ‖Rinv (EuclideanSpace.basisFun (Fin d) ℝ j) j‖
            ≤ ‖Rinv (EuclideanSpace.basisFun (Fin d) ℝ j)‖ := PiLp.norm_apply_le _ j
        _ = ‖EuclideanSpace.basisFun (Fin d) ℝ j‖ := norm_so_apply R⁻¹ _
        _ = 1 := (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 j
    exact div_le_div_of_nonneg_right hcoord_le (hα j).le
  · have hcoord_le : |Rinv (EuclideanSpace.basisFun (Fin d) ℝ i) j| ≤
        ‖(R : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) -
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ := by
      have hdiff : Rinv (EuclideanSpace.basisFun (Fin d) ℝ i) j =
          ((Rinv - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))
            (EuclideanSpace.basisFun (Fin d) ℝ i)) j := by
        simp [sub_apply, EuclideanSpace.basisFun_apply, hji]
      rw [hdiff, ← Real.norm_eq_abs]
      calc
        ‖((Rinv - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))
            (EuclideanSpace.basisFun (Fin d) ℝ i)) j‖
            ≤ ‖(Rinv - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))
                (EuclideanSpace.basisFun (Fin d) ℝ i)‖ := PiLp.norm_apply_le _ j
        _ ≤ ‖Rinv - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ *
              ‖EuclideanSpace.basisFun (Fin d) ℝ i‖ :=
            (Rinv - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).le_opNorm _
        _ = ‖Rinv - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ * 1 := by
            rw [(EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 i]
        _ = ‖(R : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) -
              ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ := by
            rw [mul_one]
            exact norm_so_inv_sub_id_eq R
    rw [div_le_div_iff₀ (hα j) (hα i), one_mul]
    calc
      |Rinv (EuclideanSpace.basisFun (Fin d) ℝ i) j| * α i
          ≤ (α j / α i) * α i :=
          mul_le_mul_of_nonneg_right (hcoord_le.trans (hsmall i j)) (hα i).le
      _ = α j := div_mul_cancel₀ _ (hα i).ne'

/-- **Continuous Stability of Successive Minima**: if `‖R - I‖ ≤ α_{d-1} / α_0` (vacuously true
when `d = 0`), then `λ_k(K_R, ℤ^d) ≤ λ_k(K_0, ℤ^d)` and
`bhwProduct (stdLattice d) K_0 ≤ bhwProduct (stdLattice d) K_R`. -/
theorem successiveMin_rotatedBox_le_of_le_ratio {d : ℕ} (α : Fin d → ℝ) (hα : ∀ i, 0 < α i)
    (hanti : Antitone α) (R : TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin d)))
    (hsmall : ∀ hd : 0 < d,
      ‖(R : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) -
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ ≤
        α ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ / α ⟨0, hd⟩) :
    (∀ k : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))),
      ZLattice.successiveMin (stdLattice d) (rotatedBox α hα R) k ≤
        ZLattice.successiveMin (stdLattice d) (axisBox α hα) k) ∧
    bhwProduct (stdLattice d) (axisBox α hα) ≤
      bhwProduct (stdLattice d) (rotatedBox α hα R) := by
  classical
  have hR0 := zero_mem_interior_rotatedBox α hα R
  have hgauge_basis : ∀ i : Fin d,
      gauge ((rotatedBox α hα R : ConvexBody (EuclideanSpace ℝ (Fin d))) :
        Set (EuclideanSpace ℝ (Fin d))) (EuclideanSpace.basisFun (Fin d) ℝ i) ≤ 1 / α i :=
    gauge_rotatedBox_basis_le α hα R fun i j ↦ by
      have hd : 0 < d := Fin.pos i
      calc
        ‖(R : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) -
            ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖
            ≤ α ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ / α ⟨0, hd⟩ := hsmall hd
        _ ≤ α j / α i :=
            div_le_div₀ (hα _).le (hanti (Nat.le_sub_one_of_lt j.isLt))
              (hα i) (hanti (Nat.zero_le i.1))
  have hmin_le : ∀ k : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))),
      ZLattice.successiveMin (stdLattice d) (rotatedBox α hα R) k ≤
        ZLattice.successiveMin (stdLattice d) (axisBox α hα) k := by
    intro k
    let k' : Fin d := k.cast (finrank_euclideanSpace_fin (𝕜 := ℝ))
    rw [successiveMin_axisBox α hα hanti k]
    let idx : Fin (k.1 + 1) → Fin d := fun j ↦
      ⟨j.1, Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt k'.isLt)⟩
    have hv_inj : Function.Injective idx :=
      fun _ _ h ↦ Fin.ext (congr_arg (fun m : Fin d ↦ m.1) h)
    refine ZLattice.successiveMin_le (t := 1 / α k') (div_pos zero_lt_one (hα k')).le
      ((EuclideanSpace.basisFun (Fin d) ℝ).toBasis.linearIndependent.comp idx hv_inj)
      (fun j ↦ basisFun_mem_stdLattice (idx j)) fun j ↦ ?_
    rw [← ConvexBody.gauge_le_iff_mem_smul hR0 (div_pos zero_lt_one (hα k'))]
    calc
      gauge ((rotatedBox α hα R : ConvexBody _) : Set _)
          (EuclideanSpace.basisFun (Fin d) ℝ (idx j))
          ≤ 1 / α (idx j) := hgauge_basis (idx j)
      _ ≤ 1 / α k' :=
          one_div_le_one_div_of_le (hα k') (hanti (Nat.lt_succ_iff.1 j.isLt))
  refine ⟨hmin_le, bhwProduct_le_of_successiveMin_le ?_ hmin_le⟩
  intro k
  exact ZLattice.successiveMin_pos (stdLattice d) hR0 k

/-- **Discrete Jumps via Corner Exclusion**: for an integer box `K_0` with positive integer
semi-axes `a_i ≥ 1`, any sufficiently small non-trivial rotation `R ∈ SO(d)`
(`0 < ‖R - I‖ < (√(∑_{i=1}^d a_i^2) + 1)⁻¹`) strictly decreases the lattice point enumerator:
`G(K_R, ℤ^d) < G(K_0, ℤ^d)`. -/
theorem latticePointCount_rotated_intBox_lt {d : ℕ} (a : Fin d → ℤ) (ha : ∀ i, 0 < a i)
    (R : TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin d)))
    (hR_ne : 0 < ‖(R : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) -
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖)
    (hR_small : ‖(R : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) -
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ <
      1 / (Real.sqrt (∑ i : Fin d, ((a i : ℝ) ^ 2)) + 1)) :
    latticePointCount (stdLattice d)
        (rotatedBox (fun i ↦ (a i : ℝ)) (fun i ↦ Int.cast_pos.2 (ha i)) R) <
      latticePointCount (stdLattice d)
        (axisBox (fun i ↦ (a i : ℝ)) (fun i ↦ Int.cast_pos.2 (ha i))) := by
  classical
  set α : Fin d → ℝ := fun i ↦ (a i : ℝ)
  have hα : ∀ i, 0 < α i := fun i ↦ Int.cast_pos.2 (ha i)
  change latticePointCount (stdLattice d) (rotatedBox α hα R) <
    latticePointCount (stdLattice d) (axisBox α hα)
  let Rinv : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ((R⁻¹ : TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin d))) :
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
  have hRinv_small : ‖Rinv - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ <
      1 / (Real.sqrt (∑ i : Fin d, α i ^ 2) + 1) := by
    rw [norm_so_inv_sub_id_eq R]
    exact hR_small
  have hnorm_box : ∀ z ∈ axisBox α hα, ‖z‖ ≤ Real.sqrt (∑ i : Fin d, α i ^ 2) := by
    intro z hz
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [Real.norm_eq_abs, sq_abs]
    exact sq_le_sq.2 (by
      rw [abs_of_pos (hα i)]
      exact (mem_axisBox_iff.1 hz) i)
  have hsub : ((rotatedBox α hα R : ConvexBody (EuclideanSpace ℝ (Fin d))) :
        Set (EuclideanSpace ℝ (Fin d))) ∩
      (stdLattice d : Set (EuclideanSpace ℝ (Fin d))) ⊆
      ((axisBox α hα : ConvexBody (EuclideanSpace ℝ (Fin d))) :
        Set (EuclideanSpace ℝ (Fin d))) ∩
      (stdLattice d : Set (EuclideanSpace ℝ (Fin d))) := by
    rintro y ⟨hyKR, hyLat⟩
    refine ⟨?_, hyLat⟩
    rw [SetLike.mem_coe, mem_rotatedBox_iff] at hyKR
    rw [SetLike.mem_coe, mem_axisBox_iff]
    intro i
    obtain ⟨m, hm⟩ := mem_stdLattice_iff.1 (SetLike.mem_coe.1 hyLat) i
    have hdiff_lt : |y i - (Rinv y) i| < 1 := by
      have hcoord_le : |y i - (Rinv y) i| ≤ ‖y - Rinv y‖ := by
        rw [← Real.norm_eq_abs]
        exact PiLp.norm_apply_le (y - Rinv y) i
      have hnorm_diff : ‖y - Rinv y‖ =
          ‖(Rinv - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) (Rinv y)‖ := by
        have h1 : ‖y - Rinv y‖ = ‖Rinv (y - Rinv y)‖ := (norm_so_apply R⁻¹ _).symm
        rw [h1, map_sub, norm_sub_rev]
        simp [Rinv]
      have hle_prod : ‖(Rinv - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) (Rinv y)‖ ≤
          ‖Rinv - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ *
            Real.sqrt (∑ j : Fin d, α j ^ 2) :=
        ((Rinv - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (hnorm_box (Rinv y) hyKR) (norm_nonneg _))
      have hlt_one : ‖Rinv - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ *
          Real.sqrt (∑ j : Fin d, α j ^ 2) < 1 := by
        have hpos_den : 0 < Real.sqrt (∑ j : Fin d, α j ^ 2) + 1 := by positivity
        calc
          ‖Rinv - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ *
              Real.sqrt (∑ j : Fin d, α j ^ 2)
              < (1 / (Real.sqrt (∑ j : Fin d, α j ^ 2) + 1)) *
                  (Real.sqrt (∑ j : Fin d, α j ^ 2) + 1) := by
                by_cases hsq : Real.sqrt (∑ j : Fin d, α j ^ 2) = 0
                · simp [hsq]
                · have hsq_pos : 0 < Real.sqrt (∑ j : Fin d, α j ^ 2) :=
                    lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hsq)
                  nlinarith
          _ = 1 := one_div_mul_cancel hpos_den.ne'
      linarith
    have hRinv_i : |(Rinv y) i| ≤ α i := (mem_axisBox_iff.1 hyKR) i
    have habs_lt : |(m : ℝ)| < (a i : ℝ) + 1 := by
      have htri : |y i| ≤ |y i - (Rinv y) i| + |(Rinv y) i| := by
        simpa using abs_add_le (y i - (Rinv y) i) ((Rinv y) i)
      rw [hm] at htri hdiff_lt
      linarith
    have hint_lt : |m| < a i + 1 := by exact_mod_cast habs_lt
    have hint_le : |m| ≤ a i := by omega
    rw [hm]
    change |(m : ℝ)| ≤ (a i : ℝ)
    exact_mod_cast hint_le
  refine latticePointCount_lt_of_inter_ssubset ⟨hsub, ?_⟩
  intro hsup
  let corner : (Fin d → Bool) → EuclideanSpace ℝ (Fin d) := fun s ↦
    WithLp.toLp 2 (fun i ↦ if s i then α i else -α i)
  have hcorner_mem : ∀ s : Fin d → Bool,
      corner s ∈ ((axisBox α hα : ConvexBody (EuclideanSpace ℝ (Fin d))) :
        Set (EuclideanSpace ℝ (Fin d))) ∩
        (stdLattice d : Set (EuclideanSpace ℝ (Fin d))) := by
    intro s
    refine ⟨?_, ?_⟩
    · rw [SetLike.mem_coe, mem_axisBox_iff]
      intro i
      by_cases hsi : s i <;> simp [corner, hsi, abs_of_pos (hα i)]
    · rw [SetLike.mem_coe, mem_stdLattice_iff]
      intro i
      by_cases hsi : s i
      · exact ⟨a i, by simp [corner, hsi, α]⟩
      · exact ⟨-a i, by simp [corner, hsi, α]⟩
  have hcorner_fix : ∀ s : Fin d → Bool,
      (R : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (corner s) = corner s := by
    intro s
    have hsKR : corner s ∈ rotatedBox α hα R := (hsup (hcorner_mem s)).1
    have hz_box : Rinv (corner s) ∈ axisBox α hα := mem_rotatedBox_iff.1 hsKR
    have hz_norm_sq : ∑ i : Fin d, ((Rinv (corner s)) i) ^ 2 = ∑ i : Fin d, α i ^ 2 := by
      have h1 : ‖Rinv (corner s)‖ ^ 2 = ‖corner s‖ ^ 2 := by
        rw [norm_so_apply R⁻¹ (corner s)]
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h1
      convert h1 using 2 with i _ i _
      · rw [Real.norm_eq_abs, sq_abs]
      · by_cases hsi : s i <;> simp [corner, hsi, abs_of_pos (hα i)]
    have hz_abs_eq : ∀ i : Fin d, |(Rinv (corner s)) i| = α i := by
      intro i
      have hle : |(Rinv (corner s)) i| ≤ α i := (mem_axisBox_iff.1 hz_box) i
      by_contra hne
      have hlt : |(Rinv (corner s)) i| < α i := lt_of_le_of_ne hle hne
      have hsq_lt : ((Rinv (corner s)) i) ^ 2 < α i ^ 2 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg ((Rinv (corner s)) i), hα i]
      have hsum_lt : ∑ j : Fin d, ((Rinv (corner s)) j) ^ 2 < ∑ j : Fin d, α j ^ 2 := by
        refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨i, Finset.mem_univ i, hsq_lt⟩
        have hj := (mem_axisBox_iff.1 hz_box) j
        rw [← sq_abs]
        nlinarith [abs_nonneg ((Rinv (corner s)) j), hα j]
      linarith
    have hdiff_lt_one : ‖Rinv (corner s) - corner s‖ < 1 := by
      have h1 : ‖Rinv (corner s) - corner s‖ =
          ‖(Rinv - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) (corner s)‖ := by
        simp [sub_apply]
      rw [h1]
      have hcnorm : ‖corner s‖ = Real.sqrt (∑ i : Fin d, α i ^ 2) := by
        rw [EuclideanSpace.norm_eq]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hsi : s i <;> simp [corner, hsi, abs_of_pos (hα i)]
      have hpos_den : 0 < Real.sqrt (∑ j : Fin d, α j ^ 2) + 1 := by positivity
      calc
        ‖(Rinv - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) (corner s)‖
            ≤ ‖Rinv - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ * ‖corner s‖ :=
            (Rinv - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).le_opNorm _
        _ = ‖Rinv - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ *
              Real.sqrt (∑ j : Fin d, α j ^ 2) := by
            rw [hcnorm]
        _ < (1 / (Real.sqrt (∑ j : Fin d, α j ^ 2) + 1)) *
              (Real.sqrt (∑ j : Fin d, α j ^ 2) + 1) := by
            by_cases hsq : Real.sqrt (∑ j : Fin d, α j ^ 2) = 0
            · simp [hsq]
            · have hsq_pos : 0 < Real.sqrt (∑ j : Fin d, α j ^ 2) :=
                lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hsq)
              nlinarith
        _ = 1 := one_div_mul_cancel hpos_den.ne'
    have hRinv_eq : Rinv (corner s) = corner s := by
      ext i
      have hcoord_lt : |(Rinv (corner s)) i - (corner s) i| < 1 := by
        rw [← Real.norm_eq_abs]
        exact (PiLp.norm_apply_le _ i).trans_lt hdiff_lt_one
      have hai1 : (1 : ℤ) ≤ a i := ha i
      have hai_ge : (1 : ℝ) ≤ α i := by
        change (1 : ℝ) ≤ (a i : ℝ)
        exact_mod_cast hai1
      rcases abs_eq (hα i).le |>.1 (hz_abs_eq i) with hpos_i | hneg_i
      · by_cases hsi : s i
        · simp [corner, hsi, hpos_i]
        · exfalso
          have hcorner_eq : (corner s) i = -α i := by simp [corner, hsi]
          have : |(Rinv (corner s)) i - (corner s) i| = 2 * α i := by
            rw [hpos_i, hcorner_eq, sub_neg_eq_add, ← two_mul, abs_of_pos (by linarith [hα i])]
          linarith
      · by_cases hsi : s i
        · exfalso
          have hcorner_eq : (corner s) i = α i := by simp [corner, hsi]
          have : |(Rinv (corner s)) i - (corner s) i| = 2 * α i := by
            have hneg2 : -(α i * 2) < 0 := by linarith [hα i]
            rw [hneg_i, hcorner_eq, show -α i - α i = -(α i * 2) by ring, abs_of_neg hneg2]
            ring
          linarith
        · simp [corner, hsi, hneg_i]
    calc
      (R : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (corner s)
          = (R : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (Rinv (corner s)) := by
            rw [hRinv_eq]
      _ = corner s := so_apply_inv_apply R (corner s)
  have hR_eq_id : (R : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
    refine ContinuousLinearMap.coe_inj.1
      ((EuclideanSpace.basisFun (Fin d) ℝ).toBasis.ext fun j ↦ ?_)
    let sPlus : Fin d → Bool := fun _ ↦ true
    let sMinus : Fin d → Bool := fun i ↦ decide (i ≠ j)
    have hdiff_corner : corner sPlus - corner sMinus =
        (2 * α j) • EuclideanSpace.basisFun (Fin d) ℝ j := by
      ext i
      by_cases hij : i = j
      · subst hij
        simp [corner, sPlus, sMinus, EuclideanSpace.basisFun_apply]
        ring
      · simp [corner, sPlus, sMinus, hij, EuclideanSpace.basisFun_apply]
    have hfix_diff : (R : _ →L[ℝ] _) ((2 * α j) • EuclideanSpace.basisFun (Fin d) ℝ j) =
        (2 * α j) • EuclideanSpace.basisFun (Fin d) ℝ j := by
      rw [← hdiff_corner, map_sub, hcorner_fix sPlus, hcorner_fix sMinus]
    rw [map_smul] at hfix_diff
    have h2a : 2 * α j ≠ 0 := by linarith [hα j]
    exact smul_right_injective (EuclideanSpace ℝ (Fin d)) h2a hfix_diff
  rw [hR_eq_id, sub_self, norm_zero] at hR_ne
  exact lt_irrefl 0 hR_ne

/-- **Local Rotational Stability in Critical Configurations**: for any integer box
`K_0 = ∏_{i=1}^d [-a_i, a_i]` with positive integer semi-axes `a_i ≥ 1`, there exists
`δ > 0` such that every non-trivial rotation `R ∈ SO(d)` with `0 < ‖R - I‖ < δ` satisfies
the strict Betke-Henk-Wills inequality
`G(K_R, ℤ^d) < ∏_{i=1}^d ⌊2 / λ_i(K_R, ℤ^d) + 1⌋`. -/
theorem strict_betkeHenkWills_rotated_intBox {d : ℕ} (a : Fin d → ℤ) (ha : ∀ i, 0 < a i) :
    ∃ δ > 0, ∀ R : TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin d)),
      0 < ‖(R : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) -
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ →
      ‖(R : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) -
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ < δ →
      latticePointCount (stdLattice d)
          (rotatedBox (fun i ↦ (a i : ℝ)) (fun i ↦ Int.cast_pos.2 (ha i)) R) <
        bhwProduct (stdLattice d)
          (rotatedBox (fun i ↦ (a i : ℝ)) (fun i ↦ Int.cast_pos.2 (ha i)) R) := by
  classical
  set α : Fin d → ℝ := fun i ↦ (a i : ℝ)
  have hα : ∀ i, 0 < α i := fun i ↦ Int.cast_pos.2 (ha i)
  let δ₁ : ℝ := 1 / (Real.sqrt (∑ i : Fin d, α i ^ 2) + 1)
  have hδ₁ : 0 < δ₁ := by positivity
  by_cases hd : 0 < d
  · let σ : Equiv.Perm (Fin d) := Tuple.sortDesc a
    have hα_anti : Antitone (α ∘ σ) :=
      fun i j hij ↦ Int.cast_le.2 (Tuple.antitone_sortDesc a hij)
    let δ₂ : ℝ := α (σ ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩) / α (σ ⟨0, hd⟩)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ (div_pos (hα _) (hα _)), fun R hR_pos hR_lt ↦ ?_⟩
    change latticePointCount (stdLattice d) (rotatedBox α hα R) <
      bhwProduct (stdLattice d) (rotatedBox α hα R)
    have hcount_lt := latticePointCount_rotated_intBox_lt a ha R hR_pos
      (hR_lt.trans_le (min_le_left δ₁ δ₂))
    have hR0 := zero_mem_interior_rotatedBox α hα R
    have hgauge_basis := gauge_rotatedBox_basis_le α hα R fun i j ↦ by
      have hnum : α (σ ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩) ≤ α j := by
        simpa using hα_anti (show σ.symm j ≤ ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ from
          Nat.le_sub_one_of_lt (σ.symm j).isLt)
      have hden : α i ≤ α (σ ⟨0, hd⟩) := by
        simpa using hα_anti (show ⟨0, hd⟩ ≤ σ.symm i from Nat.zero_le _)
      exact (hR_lt.trans_le (min_le_right δ₁ δ₂)).le.trans
        (div_le_div₀ (hα _).le hnum (hα i) hden)
    have hmin_le : ∀ k : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))),
        ZLattice.successiveMin (stdLattice d) (rotatedBox α hα R) k ≤
          1 / α (σ (k.cast (finrank_euclideanSpace_fin (𝕜 := ℝ)))) := by
      intro k
      let k' : Fin d := k.cast (finrank_euclideanSpace_fin (𝕜 := ℝ))
      let idx : Fin (k.1 + 1) → Fin d := fun j ↦
        σ ⟨j.1, Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt k'.isLt)⟩
      have hv_inj : Function.Injective idx := fun _ _ h ↦
        Fin.ext (congr_arg (fun m : Fin d ↦ m.1) (σ.injective h))
      refine ZLattice.successiveMin_le (t := 1 / α (σ k')) (div_pos zero_lt_one (hα (σ k'))).le
        ((EuclideanSpace.basisFun (Fin d) ℝ).toBasis.linearIndependent.comp idx hv_inj)
        (fun j ↦ basisFun_mem_stdLattice (idx j)) fun j ↦ ?_
      rw [← ConvexBody.gauge_le_iff_mem_smul hR0 (div_pos zero_lt_one (hα (σ k')))]
      exact (hgauge_basis (idx j)).trans
        (one_div_le_one_div_of_le (hα (σ k')) (hα_anti (Nat.lt_succ_iff.1 j.isLt)))
    have hbhw_ge : latticePointCount (stdLattice d) (axisBox α hα) ≤
        bhwProduct (stdLattice d) (rotatedBox α hα R) := by
      rw [latticePointCount_axisBox α hα, bhwProduct_def]
      have hperm : ∏ i : Fin d, (2 * Int.toNat ⌊α i⌋ + 1) =
          ∏ k : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))),
            (2 * Int.toNat ⌊α (σ (k.cast (finrank_euclideanSpace_fin (𝕜 := ℝ))))⌋ + 1) := by
        symm
        exact Finset.prod_bij (fun k _ ↦ σ (k.cast (finrank_euclideanSpace_fin (𝕜 := ℝ))))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Fin.ext (congr_arg (fun m : Fin d ↦ m.1) (σ.injective h)))
          (fun i _ ↦ ⟨(σ.symm i).cast (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm,
            Finset.mem_univ _, by simp⟩)
          fun _ _ ↦ rfl
      rw [hperm]
      refine Finset.prod_le_prod fun k _ ↦ ?_
      let i : Fin d := σ (k.cast (finrank_euclideanSpace_fin (𝕜 := ℝ)))
      have hlam_pos := ZLattice.successiveMin_pos (stdLattice d) hR0 k
      have hdiv_le : 2 * α i + 1 ≤
          2 / ZLattice.successiveMin (stdLattice d) (rotatedBox α hα R) k + 1 := by
        have h1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) hlam_pos (hmin_le k)
        have h2 : 2 / (1 / α i) = 2 * α i := by rw [one_div, div_inv_eq_mul, mul_comm]
        linarith
      have hnat_le : Int.toNat (2 * a i + 1) ≤
          Int.toNat ⌊2 / ZLattice.successiveMin (stdLattice d) (rotatedBox α hα R) k + 1⌋ :=
        Int.toNat_le_toNat (Int.le_floor.2 (by push_cast; exact hdiv_le))
      have hcast : 2 * Int.toNat ⌊α i⌋ + 1 = Int.toNat (2 * a i + 1) := by
        have hfl : ⌊α i⌋ = a i := Int.floor_intCast (a i)
        have hai : 0 ≤ a i := (ha i).le
        rw [hfl]
        omega
      exact hcast.trans_le hnat_le
    exact hcount_lt.trans_le hbhw_ge
  · refine ⟨δ₁, hδ₁, fun R hR_pos _ ↦ ?_⟩
    have hR_eq : (R : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
      ext x i; exact absurd i.pos hd
    rw [hR_eq, sub_self, norm_zero] at hR_pos
    exact absurd hR_pos (lt_irrefl 0)

/-- Existence of arbitrarily small non-trivial planar rotations in `SO(2)`. -/
theorem exists_small_nontrivial_rotation_fin_two {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin 2)),
      0 < ‖(R : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) -
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))‖ ∧
      ‖(R : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) -
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))‖ < δ := by
  let s : ℝ := min (δ / 4) (1 / 2)
  have hs_pos : 0 < s := lt_min (by linarith) (by norm_num)
  have hs_le_half : s ≤ 1 / 2 := min_le_right _ _
  have hs_le_δ : s ≤ δ / 4 := min_le_left _ _
  let c : ℝ := Real.sqrt (1 - s ^ 2)
  have h1s : 0 < 1 - s ^ 2 := by nlinarith
  have hc_pos : 0 < c := Real.sqrt_pos.2 h1s
  have hcs : c ^ 2 + s ^ 2 = 1 := by linarith [Real.sq_sqrt h1s.le]
  let e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x ↦ WithLp.toLp 2 ![c * x 0 - s * x 1, s * x 0 + c * x 1]
      invFun := fun x ↦ WithLp.toLp 2 ![c * x 0 + s * x 1, -s * x 0 + c * x 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp <;> ring
      left_inv := fun x ↦ by
        ext i; fin_cases i
        · simp; linear_combination x 0 * hcs
        · simp; linear_combination x 1 * hcs
      right_inv := fun x ↦ by
        ext i; fin_cases i
        · simp; linear_combination x 0 * hcs
        · simp; linear_combination x 1 * hcs
      norm_map' := fun x ↦ by
        have hsq : ‖WithLp.toLp 2 ![c * x 0 - s * x 1, s * x 0 + c * x 1]‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
            Fin.sum_univ_two]
          simp only [Fin.isValue, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
            Matrix.cons_val_one]
          linear_combination (x 0 ^ 2 + x 1 ^ 2) * hcs
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq }
  let u : unitary (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    Unitary.linearIsometryEquiv.symm e
  have hu_mem : u ∈ TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin 2)) := by
    rw [TauCeti.mem_specialOrthogonalGroup_iff, ContinuousLinearMap.det]
    let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    let f : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (u : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)).toLinearMap
    change LinearMap.det f = 1
    rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
    have h00 : LinearMap.toMatrix b b f 0 0 = c := by
      rw [LinearMap.toMatrix_apply]; change (e (EuclideanSpace.basisFun (Fin 2) ℝ 0)) 0 = c
      simp [e, EuclideanSpace.basisFun_apply]
    have h11 : LinearMap.toMatrix b b f 1 1 = c := by
      rw [LinearMap.toMatrix_apply]; change (e (EuclideanSpace.basisFun (Fin 2) ℝ 1)) 1 = c
      simp [e, EuclideanSpace.basisFun_apply]
    have h01 : LinearMap.toMatrix b b f 0 1 = -s := by
      rw [LinearMap.toMatrix_apply]; change (e (EuclideanSpace.basisFun (Fin 2) ℝ 1)) 0 = -s
      simp [e, EuclideanSpace.basisFun_apply]
    have h10 : LinearMap.toMatrix b b f 1 0 = s := by
      rw [LinearMap.toMatrix_apply]; change (e (EuclideanSpace.basisFun (Fin 2) ℝ 0)) 1 = s
      simp [e, EuclideanSpace.basisFun_apply]
    rw [h00, h11, h01, h10]; linarith
  let R : TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin 2)) := ⟨u, hu_mem⟩
  let T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (R : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) -
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  refine ⟨R, ?_, ?_⟩
  · have hcoord : (T (EuclideanSpace.basisFun (Fin 2) ℝ 0)) 1 = s := by
      change (e (EuclideanSpace.basisFun (Fin 2) ℝ 0)) 1 -
          (EuclideanSpace.basisFun (Fin 2) ℝ 0) 1 = s
      simp [e, EuclideanSpace.basisFun_apply]
    have h1 : s ≤ ‖T (EuclideanSpace.basisFun (Fin 2) ℝ 0)‖ := by
      calc s = ‖(T (EuclideanSpace.basisFun (Fin 2) ℝ 0)) 1‖ := by
                rw [hcoord, Real.norm_eq_abs, abs_of_pos hs_pos]
        _ ≤ ‖T (EuclideanSpace.basisFun (Fin 2) ℝ 0)‖ := PiLp.norm_apply_le _ 1
    have h2 : ‖T (EuclideanSpace.basisFun (Fin 2) ℝ 0)‖ ≤ ‖T‖ := by
      simpa [(EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 0] using
        T.le_opNorm (EuclideanSpace.basisFun (Fin 2) ℝ 0)
    exact lt_of_lt_of_le hs_pos (h1.trans h2)
  · have hbound : ‖T‖ ≤ 2 * s := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
      have hsq : ‖T x‖ ^ 2 = 2 * (1 - c) * ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
          Fin.sum_univ_two]
        change |c * x 0 - s * x 1 - x 0| ^ 2 + |s * x 0 + c * x 1 - x 1| ^ 2 =
          2 * (1 - c) * (|x 0| ^ 2 + |x 1| ^ 2)
        simp only [sq_abs]
        linear_combination (x 0 ^ 2 + x 1 ^ 2) * hcs
      have hc_le : c ≤ 1 := by nlinarith
      have h2c : 2 * (1 - c) ≤ (2 * s) ^ 2 := by nlinarith
      have hle_sq : ‖T x‖ ^ 2 ≤ (2 * s * ‖x‖) ^ 2 := by
        rw [hsq, mul_pow]
        exact mul_le_mul_of_nonneg_right h2c (sq_nonneg ‖x‖)
      exact le_of_sq_le_sq hle_sq (by positivity)
    linarith

/-- Non-degenerate two-dimensional witness for `strict_betkeHenkWills_rotated_intBox` on the
integer box `[-2, 2] × [-1, 1]`. -/
theorem strict_betkeHenkWills_rotated_intBox_nonvacuous :
    ∃ R : TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin 2)),
      0 < ‖(R : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) -
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))‖ ∧
      latticePointCount (stdLattice 2)
          (rotatedBox (fun i : Fin 2 ↦ ((![(2 : ℤ), 1] i) : ℝ))
            (fun i ↦ Int.cast_pos.2 (by fin_cases i <;> decide)) R) <
        bhwProduct (stdLattice 2)
          (rotatedBox (fun i : Fin 2 ↦ ((![(2 : ℤ), 1] i) : ℝ))
            (fun i ↦ Int.cast_pos.2 (by fin_cases i <;> decide)) R) := by
  have ha : ∀ i : Fin 2, 0 < ![(2 : ℤ), 1] i := fun i ↦ by fin_cases i <;> decide
  obtain ⟨δ, hδ, hstrict⟩ := strict_betkeHenkWills_rotated_intBox ![(2 : ℤ), 1] ha
  obtain ⟨R, hR_pos, hR_lt⟩ := exists_small_nontrivial_rotation_fin_two hδ
  exact ⟨R, hR_pos, hstrict R hR_pos hR_lt⟩

end Papers.arxiv_2603_00007
