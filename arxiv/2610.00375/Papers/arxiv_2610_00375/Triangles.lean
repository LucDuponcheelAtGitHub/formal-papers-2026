module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Smirnov, "Optimal discrepancy for
   triangles", arXiv:2610.00375, https://arxiv.org/abs/2610.00375. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_00375.Chaining
public import Papers.arxiv_2610_00375.PrefixHalfplanes
public import Papers.arxiv_2610_00375.VerticalTriangles

/-!
# Optimal Combinatorial Discrepancy for Planar Triangles

This module completes Section 5 and Section 1 of Gleb Smirnov, *Optimal discrepancy for triangles*
(`arXiv:2610.00375`, `arXiv:2610.00375v2`), proved under standard Lean axioms:

1. **Splitting arbitrary planar triangles** (`exists_hasVerticalSide_union`): sorting the three
   vertices of any planar triangle `T` by their first coordinate and slicing along the vertical line
   through the middle vertex decomposes `T = T₁ ∪ T₂` into two triangles with vertical sides, and
   yields the disjoint partition `T = T_L ∪ (T_R ∩ {z | b 0 < z 0})`.
2. **Main `O(n^{1/4})` triangle discrepancy theorems** (`triangleDiscrepancyConst`,
   `exists_coloring_triangles`, `thm_triangles`, `thm_triangles_sec5`,
   `thm_triangles_affineTriangle`): every planar point family `p : Fin n → ℝ²` admits a coloring
   `χ ∈ {-1, 1}ⁿ` such that `|setColoringSum p χ T| ≤ C n^{1/4}` for all planar triangles `T`.
3. **Combinatorial discrepancy API and sharpness reduction** (`triangleColoringDiscrepancy`,
   `exists_coloring_triangleColoringDiscrepancy_le`, `indexTriangleTraces`,
   `setDiscrepancy_indexTriangleTraces_le`, `thm_triangles_finset`,
   `exists_isTriangle_inter_eq_of_isHalfplane`): supremum formulation `sup_T |χ(X ∩ T)|`,
   canonical `Discrepancy.setDiscrepancy` bounds on both indexed families and finite planar point
   sets, the halfplane-to-triangle trace reduction on finite sets, and intended-domain non-vacuity
   benchmarks (`benchmarkQuad`, `isTriangle_benchmark_sanity`, `benchmarkQuad_joint_nonvacuity`).

## Main declarations

* `Papers.arxiv_2610_00375.exists_hasVerticalSide_union`
* `Papers.arxiv_2610_00375.triangleDiscrepancyConst`,
  `Papers.arxiv_2610_00375.exists_coloring_triangles`,
  `Papers.arxiv_2610_00375.thm_triangles`,
  `Papers.arxiv_2610_00375.thm_triangles_sec5`,
  `Papers.arxiv_2610_00375.thm_triangles_affineTriangle`
* `Papers.arxiv_2610_00375.triangleColoringDiscrepancy`,
  `Papers.arxiv_2610_00375.exists_coloring_triangleColoringDiscrepancy_le`
* `Papers.arxiv_2610_00375.indexTriangleTraces`,
  `Papers.arxiv_2610_00375.setDiscrepancy_indexTriangleTraces_le`,
  `Papers.arxiv_2610_00375.thm_triangles_finset`
* `Papers.arxiv_2610_00375.exists_isTriangle_inter_eq_of_isHalfplane`,
  `Papers.arxiv_2610_00375.benchmarkQuad`,
  `Papers.arxiv_2610_00375.isTriangle_benchmark_sanity`,
  `Papers.arxiv_2610_00375.benchmarkQuad_joint_nonvacuity`

## Source correspondence

Corresponds to §1 (`main.tex:114-126`, ,
combinatorial discrepancy definition, and halfplane-to-triangle trace reduction) and §5
(`main.tex:662-667, 768-771`, ) of
`arXiv:2610.00375v2`.

## Formalization Notes

None.
-/

public section

open scoped ContDiff RealInnerProductSpace
open MeasureTheory Set

namespace Papers.arxiv_2610_00375

noncomputable section

/-! ### 1. Splitting Planar Triangles into Vertical-Side Pieces -/

private lemma exists_sorted_triple (v₀ v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    ∃ a b c : EuclideanSpace ℝ (Fin 2),
      a 0 ≤ b 0 ∧ b 0 ≤ c 0 ∧ ({v₀, v₁, v₂} : Set (EuclideanSpace ℝ (Fin 2))) = {a, b, c} := by
  let f : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![v₀, v₁, v₂]
  let g : Fin 3 → ℝ := fun i ↦ f i 0
  let σ : Equiv.Perm (Fin 3) := Tuple.sort g
  have hmono : Monotone (g ∘ σ) := Tuple.monotone_sort g
  have h01 : f (σ 0) 0 ≤ f (σ 1) 0 := hmono (by decide : (0 : Fin 3) ≤ 1)
  have h12 : f (σ 1) 0 ≤ f (σ 2) 0 := hmono (by decide : (1 : Fin 3) ≤ 2)
  refine ⟨f (σ 0), f (σ 1), f (σ 2), h01, h12, ?_⟩
  ext x
  have hrange : (∃ i : Fin 3, f i = x) ↔ (∃ j : Fin 3, f (σ j) = x) :=
    ⟨fun ⟨i, hi⟩ ↦ ⟨σ.symm i, by simp [hi]⟩, fun ⟨j, hj⟩ ↦ ⟨σ j, hj⟩⟩
  have hlhs : x ∈ ({v₀, v₁, v₂} : Set (EuclideanSpace ℝ (Fin 2))) ↔ ∃ i : Fin 3, f i = x := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Fin.exists_fin_succ, IsEmpty.exists_iff,
      or_false, f, Matrix.cons_val_zero]
    tauto
  have hrhs : x ∈ ({f (σ 0), f (σ 1), f (σ 2)} : Set (EuclideanSpace ℝ (Fin 2))) ↔
      ∃ j : Fin 3, f (σ j) = x := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Fin.exists_fin_succ, IsEmpty.exists_iff,
      or_false]
    tauto
  rw [hlhs, hrhs, hrange]

private lemma triangle_split_at_middle {a b c : EuclideanSpace ℝ (Fin 2)}
    (hab : a 0 ≤ b 0) (hbc : b 0 ≤ c 0) (hac : a 0 < c 0) :
    let t : ℝ := (b 0 - a 0) / (c 0 - a 0)
    let m : EuclideanSpace ℝ (Fin 2) := (1 - t) • a + t • c
    m 0 = b 0 ∧
      convexHull ℝ {a, b, c} = convexHull ℝ {b, m, a} ∪ convexHull ℝ {b, m, c} ∧
      (∀ z ∈ convexHull ℝ {b, m, a}, z 0 ≤ b 0) ∧
      (∀ z ∈ convexHull ℝ {a, b, c}, z 0 ≤ b 0 → z ∈ convexHull ℝ {b, m, a}) ∧
      (∀ z ∈ convexHull ℝ {a, b, c}, b 0 < z 0 → z ∈ convexHull ℝ {b, m, c}) := by
  intro t m
  have hca_pos : 0 < c 0 - a 0 := sub_pos.mpr hac
  have hca_ne : c 0 - a 0 ≠ 0 := hca_pos.ne'
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hab) hca_pos.le
  have ht1 : 0 ≤ 1 - t := by
    have hle : t ≤ 1 := (div_le_one hca_pos).mpr (sub_le_sub_right hbc _)
    linarith
  have hm0 : m 0 = b 0 := by
    simp only [m, t, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hca_ne]
    ring
  have hm_mem : m ∈ convexHull ℝ {a, b, c} :=
    (convex_convexHull ℝ {a, b, c})
      (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) ht1 ht0 (by ring)
  have hsub_L : convexHull ℝ {b, m, a} ⊆ convexHull ℝ {a, b, c} :=
    convexHull_min (by
      rintro z (rfl | rfl | rfl)
      · exact subset_convexHull ℝ _ (by simp)
      · exact hm_mem
      · exact subset_convexHull ℝ _ (by simp)) (convex_convexHull ℝ _)
  have hsub_R : convexHull ℝ {b, m, c} ⊆ convexHull ℝ {a, b, c} :=
    convexHull_min (by
      rintro z (rfl | rfl | rfl)
      · exact subset_convexHull ℝ _ (by simp)
      · exact hm_mem
      · exact subset_convexHull ℝ _ (by simp)) (convex_convexHull ℝ _)
  have hL_le : ∀ z ∈ convexHull ℝ {b, m, a}, z 0 ≤ b 0 := by
    intro z hz
    rcases mem_convexHull_triple_iff.mp hz with ⟨w₁, w₂, w₃, hw₁, hw₂, hw₃, hsum, rfl⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hm0]
    calc w₁ * b 0 + w₂ * b 0 + w₃ * a 0
        ≤ w₁ * b 0 + w₂ * b 0 + w₃ * b 0 :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hab hw₃)
      _ = (w₁ + w₂ + w₃) * b 0 := by ring
      _ = b 0 := by rw [hsum, one_mul]
  have h_left : ∀ z ∈ convexHull ℝ {a, b, c}, z 0 ≤ b 0 → z ∈ convexHull ℝ {b, m, a} := by
    intro z hz hzb
    rcases mem_convexHull_triple_iff.mp hz with ⟨wA, wB, wC, hwA, hwB, hwC, hsum, rfl⟩
    have hz0 : (wA • a + wB • b + wC • c) 0 = wA * a 0 + wB * b 0 + wC * c 0 := by
      simp [smul_eq_mul]
    rw [hz0] at hzb
    rcases eq_or_lt_of_le hab with hab_eq | hab_lt
    · have hwAB : wA + wB = 1 - wC := by linarith
      have hineq : wC * (c 0 - b 0) ≤ 0 := by
        calc wC * (c 0 - b 0)
            = (wA * a 0 + wB * b 0 + wC * c 0) - ((wA + wB) + wC) * b 0 := by rw [hab_eq]; ring
          _ = (wA * a 0 + wB * b 0 + wC * c 0) - b 0 := by rw [hwAB]; ring
          _ ≤ 0 := sub_nonpos.mpr hzb
      have hwC_le : wC ≤ 0 := nonpos_of_mul_nonpos_left hineq (sub_pos.mpr (hab_eq ▸ hac))
      have hwC0 : wC = 0 := le_antisymm hwC_le hwC
      refine mem_convexHull_triple_iff.mpr ⟨wB, 0, wA, hwB, le_rfl, hwA, by linarith, ?_⟩
      rw [hwC0]; module
    · have ht_pos : 0 < t := div_pos (sub_pos.mpr hab_lt) hca_pos
      set γ : ℝ := wC / t
      set α : ℝ := wA - γ * (1 - t)
      have hγ : 0 ≤ γ := div_nonneg hwC ht_pos.le
      have hwB_eq : wB = 1 - wA - wC := by linarith
      have hα_mul : α * (b 0 - a 0) = b 0 - (wA * a 0 + wB * b 0 + wC * c 0) := by
        dsimp [α, γ, t]
        have hba_ne : b 0 - a 0 ≠ 0 := (sub_pos.mpr hab_lt).ne'
        rw [hwB_eq]
        field_simp [hba_ne, hca_ne]
        ring
      have hα : 0 ≤ α := nonneg_of_mul_nonneg_left (by linarith) (sub_pos.mpr hab_lt)
      refine mem_convexHull_triple_iff.mpr ⟨wB, γ, α, hwB, hγ, hα, ?_, ?_⟩
      · dsimp [α, γ]
        have hgt : wC / t * t = wC := div_mul_cancel₀ wC ht_pos.ne'
        linarith
      · dsimp [m, α]
        have hgt : γ * t = wC := div_mul_cancel₀ wC ht_pos.ne'
        ext k
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        calc wB * b k + γ * ((1 - t) * a k + t * c k) + (wA - γ * (1 - t)) * a k
            = wA * a k + wB * b k + (γ * t) * c k := by ring
          _ = wA * a k + wB * b k + wC * c k := by rw [hgt]
  have h_right : ∀ z ∈ convexHull ℝ {a, b, c}, b 0 < z 0 → z ∈ convexHull ℝ {b, m, c} := by
    intro z hz hbz
    rcases mem_convexHull_triple_iff.mp hz with ⟨wA, wB, wC, hwA, hwB, hwC, hsum, rfl⟩
    have hz0 : (wA • a + wB • b + wC • c) 0 = wA * a 0 + wB * b 0 + wC * c 0 := by
      simp [smul_eq_mul]
    rw [hz0] at hbz
    rcases eq_or_lt_of_le hbc with hbc_eq | hbc_lt
    · exfalso
      have hle_b : wA * a 0 + wB * b 0 + wC * c 0 ≤ b 0 := by
        calc wA * a 0 + wB * b 0 + wC * c 0
            ≤ wA * b 0 + wB * b 0 + wC * b 0 := add_le_add
              (add_le_add (mul_le_mul_of_nonneg_left hab hwA) le_rfl) (by rw [hbc_eq])
          _ = (wA + wB + wC) * b 0 := by ring
          _ = b 0 := by rw [hsum, one_mul]
      linarith
    · have h1t_eq : 1 - t = (c 0 - b 0) / (c 0 - a 0) := by
        dsimp [t]; field_simp [hca_ne]; ring
      have h1t_pos : 0 < 1 - t := h1t_eq ▸ div_pos (sub_pos.mpr hbc_lt) hca_pos
      set γ : ℝ := wA / (1 - t)
      set β : ℝ := wC - γ * t
      have hγ : 0 ≤ γ := div_nonneg hwA h1t_pos.le
      have hwB_eq : wB = 1 - wA - wC := by linarith
      have hβ_mul : β * (c 0 - b 0) = (wA * a 0 + wB * b 0 + wC * c 0) - b 0 := by
        dsimp [β, γ]
        rw [h1t_eq]
        dsimp [t]
        have hcb_ne : c 0 - b 0 ≠ 0 := (sub_pos.mpr hbc_lt).ne'
        rw [hwB_eq]
        field_simp [hcb_ne, hca_ne]
        ring
      have hβ : 0 ≤ β := nonneg_of_mul_nonneg_left (by linarith) (sub_pos.mpr hbc_lt)
      refine mem_convexHull_triple_iff.mpr ⟨wB, γ, β, hwB, hγ, hβ, ?_, ?_⟩
      · dsimp [β, γ]
        have hgt : wA / (1 - t) * (1 - t) = wA := div_mul_cancel₀ wA h1t_pos.ne'
        linarith
      · dsimp [m, β]
        have hgt : γ * (1 - t) = wA := div_mul_cancel₀ wA h1t_pos.ne'
        ext k
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        calc wB * b k + γ * ((1 - t) * a k + t * c k) + (wC - γ * t) * c k
            = (γ * (1 - t)) * a k + wB * b k + wC * c k := by ring
          _ = wA * a k + wB * b k + wC * c k := by rw [hgt]
  refine ⟨hm0, Set.Subset.antisymm ?_ (Set.union_subset hsub_L hsub_R), hL_le, h_left, h_right⟩
  intro z hz
  rcases le_or_gt (z 0) (b 0) with hle | hgt
  · exact Or.inl (h_left z hz hle)
  · exact Or.inr (h_right z hz hgt)

/-- Every planar triangle `T` is the union of two triangles with vertical sides. -/
theorem exists_hasVerticalSide_union {T : Set (EuclideanSpace ℝ (Fin 2))} (hT : IsTriangle T) :
    ∃ T₁ T₂ : Set (EuclideanSpace ℝ (Fin 2)),
      HasVerticalSide T₁ ∧ HasVerticalSide T₂ ∧ T = T₁ ∪ T₂ := by
  rcases isTriangle_iff.mp hT with ⟨v₀, v₁, v₂, rfl⟩
  obtain ⟨a, b, c, hab, hbc, hset⟩ := exists_sorted_triple v₀ v₁ v₂
  rw [hset]
  rcases eq_or_lt_of_le (hab.trans hbc) with hac_eq | hac_lt
  · have hab_eq : a 0 = b 0 := le_antisymm hab (hac_eq ▸ hbc)
    exact ⟨convexHull ℝ {a, b, c}, convexHull ℝ {a, b, c},
      hasVerticalSide_iff.mpr ⟨a, b, c, hab_eq, rfl⟩,
      hasVerticalSide_iff.mpr ⟨a, b, c, hab_eq, rfl⟩, (Set.union_self _).symm⟩
  · obtain ⟨hm0, hunion, _, _, _⟩ := triangle_split_at_middle hab hbc hac_lt
    exact ⟨convexHull ℝ {b, _, a}, convexHull ℝ {b, _, c},
      hasVerticalSide_iff.mpr ⟨b, _, a, hm0.symm, rfl⟩,
      hasVerticalSide_iff.mpr ⟨b, _, c, hm0.symm, rfl⟩, hunion⟩

private lemma abs_setColoringSum_isTriangle_ordered_le {n : ℕ}
    {q : Fin n → EuclideanSpace ℝ (Fin 2)} (hq : IsFirstCoordOrdered q)
    {χ : Fin n → ℝ} {B : ℝ}
    (hχ : ∀ F ∈ halfplaneTraces (pointSet q), ∀ k : ℕ, |prefixColoringSum q χ F k| ≤ B)
    {T : Set (EuclideanSpace ℝ (Fin 2))} (hT : IsTriangle T) :
    |setColoringSum q χ T| ≤ 8 * B := by
  have hB : 0 ≤ B := nonneg_of_prefix_bound hχ
  rcases isTriangle_iff.mp hT with ⟨v₀, v₁, v₂, rfl⟩
  obtain ⟨a, b, c, hab, hbc, hset⟩ := exists_sorted_triple v₀ v₁ v₂
  rw [hset]
  rcases eq_or_lt_of_le (hab.trans hbc) with hac_eq | hac_lt
  · have hab_eq : a 0 = b 0 := le_antisymm hab (hac_eq ▸ hbc)
    have h4 := abs_setColoringSum_of_hasVerticalSide hq hχ
      (hasVerticalSide_iff.mpr ⟨a, b, c, hab_eq, rfl⟩)
    linarith
  · obtain ⟨hm0, hunion, hL_le, h_left, h_right⟩ := triangle_split_at_middle hab hbc hac_lt
    let t : ℝ := (b 0 - a 0) / (c 0 - a 0)
    let m : EuclideanSpace ℝ (Fin 2) := (1 - t) • a + t • c
    let T_L : Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ {b, m, a}
    let T_R : Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ {b, m, c} ∩ {z | b 0 < z 0}
    have hdisj : Disjoint T_L T_R := by
      rw [Set.disjoint_left]
      exact fun z hzL hzR ↦ not_lt.mpr (hL_le z hzL) hzR.2
    have hpart : convexHull ℝ {a, b, c} = T_L ∪ T_R := by
      ext z
      constructor
      · intro hz
        rcases le_or_gt (z 0) (b 0) with hle | hgt
        · exact Or.inl (h_left z hz hle)
        · exact Or.inr ⟨h_right z hz hgt, hgt⟩
      · rintro (hzL | ⟨hzR, _⟩)
        · rw [hunion]; exact Set.subset_union_left hzL
        · rw [hunion]; exact Set.subset_union_right hzR
    rw [hpart, setColoringSum_union_of_disjoint q χ hdisj]
    have hL := abs_setColoringSum_of_hasVerticalSide hq hχ
      (hasVerticalSide_iff.mpr ⟨b, m, a, hm0.symm, rfl⟩)
    have hR := abs_setColoringSum_leftVertical_strict_le hq hχ hm0.symm hbc
    calc |setColoringSum q χ T_L + setColoringSum q χ T_R|
        ≤ |setColoringSum q χ T_L| + |setColoringSum q χ T_R| := abs_add_le _ _
      _ ≤ 4 * B + 4 * B := add_le_add hL hR
      _ = 8 * B := by ring

/-! ### 2. Main Planar Triangle Discrepancy Theorems -/

/-- Explicit absolute constant `C = 8 * prefixHalfplaneConst > 0` in the planar triangle
discrepancy bound. -/
def triangleDiscrepancyConst : ℝ :=
  8 * prefixHalfplaneConst

lemma triangleDiscrepancyConst_def :
    triangleDiscrepancyConst = 8 * prefixHalfplaneConst := by rfl

lemma one_le_triangleDiscrepancyConst : 1 ≤ triangleDiscrepancyConst := by
  rw [triangleDiscrepancyConst_def]
  linarith [one_le_prefixHalfplaneConst]

lemma triangleDiscrepancyConst_pos : 0 < triangleDiscrepancyConst :=
  lt_of_lt_of_le zero_lt_one one_le_triangleDiscrepancyConst

/-- Explicit-constant planar triangle discrepancy theorem: every planar point family
`p : Fin n → ℝ²` admits a coloring `χ ∈ {-1, 1}ⁿ` such that
`|setColoringSum p χ T| ≤ triangleDiscrepancyConst * n^{1/4}` for every planar triangle `T`. -/
theorem exists_coloring_triangles {n : ℕ} (p : Fin n → EuclideanSpace ℝ (Fin 2)) :
    ∃ χ : Fin n → ℝ,
      Discrepancy.IsSignVector χ ∧
      ∀ T : Set (EuclideanSpace ℝ (Fin 2)), IsTriangle T →
        |setColoringSum p χ T| ≤ triangleDiscrepancyConst * (n : ℝ) ^ (1 / 4 : ℝ) := by
  classical
  let σ : Equiv.Perm (Fin n) := Tuple.sort (fun i : Fin n ↦ p i 0)
  let q : Fin n → EuclideanSpace ℝ (Fin 2) := p ∘ σ
  have hq : IsFirstCoordOrdered q := isFirstCoordOrdered_comp_sort p
  obtain ⟨χ', hχ'_sign, hχ'_disc⟩ := exists_coloring_prefix_halfplanes q
  let χ : Fin n → ℝ := χ' ∘ σ.symm
  refine ⟨χ, hχ'_sign.comp σ.symm, fun T hT ↦ ?_⟩
  have hreindex : setColoringSum p χ T = setColoringSum q χ' T := by
    rw [setColoringSum_eq_sum_filter, setColoringSum_eq_sum_filter]
    refine Finset.sum_equiv σ.symm ?_ ?_
    · intro i
      simp [q]
    · intro i _
      simp [χ]
  rw [hreindex, triangleDiscrepancyConst_def, mul_assoc]
  exact abs_setColoringSum_isTriangle_ordered_le hq hχ'_disc hT

/-- Optimal planar triangle discrepancy theorem: there exists an absolute constant `C > 0` such
that every planar point family `p : Fin n → ℝ²` admits a coloring `χ ∈ {-1, 1}ⁿ` satisfying
`|setColoringSum p χ T| ≤ C * n^{1/4}` for all planar triangles `T`. -/
theorem thm_triangles :
    ∃ C > 0, ∀ (n : ℕ) (p : Fin n → EuclideanSpace ℝ (Fin 2)),
      ∃ χ : Fin n → ℝ,
        Discrepancy.IsSignVector χ ∧
        ∀ T : Set (EuclideanSpace ℝ (Fin 2)), IsTriangle T →
          |setColoringSum p χ T| ≤ C * (n : ℝ) ^ (1 / 4 : ℝ) :=
  ⟨triangleDiscrepancyConst, triangleDiscrepancyConst_pos, fun _ p ↦ exists_coloring_triangles p⟩

/-- Planar triangle discrepancy theorem from the corners-and-interfixes reduction: there exists an
absolute constant `C > 0` such that every `p : Fin n → ℝ²` has a coloring `χ ∈ {-1, 1}ⁿ` with
`|setColoringSum p χ T| ≤ C * n^{1/4}` for all planar triangles `T`. -/
theorem thm_triangles_sec5 :
    ∃ C > 0, ∀ (n : ℕ) (p : Fin n → EuclideanSpace ℝ (Fin 2)),
      ∃ χ : Fin n → ℝ,
        Discrepancy.IsSignVector χ ∧
        ∀ T : Set (EuclideanSpace ℝ (Fin 2)), IsTriangle T →
          |setColoringSum p χ T| ≤ C * (n : ℝ) ^ (1 / 4 : ℝ) :=
  thm_triangles

/-- Specialization of `exists_coloring_triangles` to non-degenerate `Affine.Triangle` simplices via
`Affine.Triangle.closedInterior`. -/
theorem thm_triangles_affineTriangle {n : ℕ} (p : Fin n → EuclideanSpace ℝ (Fin 2)) :
    ∃ χ : Fin n → ℝ,
      Discrepancy.IsSignVector χ ∧
      ∀ t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)),
        |setColoringSum p χ t.closedInterior| ≤
          triangleDiscrepancyConst * (n : ℝ) ^ (1 / 4 : ℝ) := by
  obtain ⟨χ, hsign, hdisc⟩ := exists_coloring_triangles p
  exact ⟨χ, hsign, fun t ↦ hdisc t.closedInterior (isTriangle_closedInterior t)⟩

/-! ### 3. Combinatorial Discrepancy API, Sharpness Reduction, and Non-Vacuity -/

/-- The combinatorial discrepancy `sup_T |χ(X ∩ T)|` of a coloring `χ : Fin n → ℝ` on `p` over all
planar triangles `T`. -/
def triangleColoringDiscrepancy {n : ℕ} (p : Fin n → EuclideanSpace ℝ (Fin 2))
    (χ : Fin n → ℝ) : ℝ :=
  sSup {v : ℝ | ∃ T, IsTriangle T ∧ v = |setColoringSum p χ T|}

lemma triangleColoringDiscrepancy_def {n : ℕ} (p : Fin n → EuclideanSpace ℝ (Fin 2))
    (χ : Fin n → ℝ) :
    triangleColoringDiscrepancy p χ =
      sSup {v : ℝ | ∃ T, IsTriangle T ∧ v = |setColoringSum p χ T|} := by rfl

private lemma nonempty_triangleDiscrepancy_range {n : ℕ} (p : Fin n → EuclideanSpace ℝ (Fin 2))
    (χ : Fin n → ℝ) :
    ({v : ℝ | ∃ T, IsTriangle T ∧ v = |setColoringSum p χ T|}).Nonempty :=
  ⟨|setColoringSum p χ (convexHull ℝ {(0 : EuclideanSpace ℝ (Fin 2)), 0, 0})|,
    convexHull ℝ {0, 0, 0}, isTriangle_convexHull 0 0 0, rfl⟩

private lemma bddAbove_triangleDiscrepancy_range {n : ℕ} (p : Fin n → EuclideanSpace ℝ (Fin 2))
    (χ : Fin n → ℝ) :
    BddAbove {v : ℝ | ∃ T, IsTriangle T ∧ v = |setColoringSum p χ T|} := by
  refine ⟨∑ i : Fin n, |χ i|, ?_⟩
  rintro _ ⟨T, _, rfl⟩
  classical
  rw [setColoringSum_eq_sum_filter]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ abs_nonneg _)

/-- Every planar triangle `T` satisfies
`|setColoringSum p χ T| ≤ triangleColoringDiscrepancy p χ`. -/
lemma abs_setColoringSum_le_triangleColoringDiscrepancy {n : ℕ}
    (p : Fin n → EuclideanSpace ℝ (Fin 2)) (χ : Fin n → ℝ)
    {T : Set (EuclideanSpace ℝ (Fin 2))} (hT : IsTriangle T) :
    |setColoringSum p χ T| ≤ triangleColoringDiscrepancy p χ :=
  le_csSup (bddAbove_triangleDiscrepancy_range p χ) ⟨T, hT, rfl⟩

/-- Exact characterization `triangleColoringDiscrepancy p χ ≤ M ↔ ∀ T, IsTriangle T → ...`. -/
@[simp]
lemma triangleColoringDiscrepancy_le_iff {n : ℕ} {p : Fin n → EuclideanSpace ℝ (Fin 2)}
    {χ : Fin n → ℝ} {M : ℝ} :
    triangleColoringDiscrepancy p χ ≤ M ↔
      ∀ T : Set (EuclideanSpace ℝ (Fin 2)), IsTriangle T → |setColoringSum p χ T| ≤ M :=
  ⟨fun h _ hT ↦ (abs_setColoringSum_le_triangleColoringDiscrepancy p χ hT).trans h,
    fun h ↦ csSup_le (nonempty_triangleDiscrepancy_range p χ)
      (by rintro _ ⟨T, hT, rfl⟩; exact h T hT)⟩

/-- Bound on `triangleColoringDiscrepancy` from `exists_coloring_triangles`. -/
theorem exists_coloring_triangleColoringDiscrepancy_le {n : ℕ}
    (p : Fin n → EuclideanSpace ℝ (Fin 2)) :
    ∃ χ : Fin n → ℝ,
      Discrepancy.IsSignVector χ ∧
      triangleColoringDiscrepancy p χ ≤ triangleDiscrepancyConst * (n : ℝ) ^ (1 / 4 : ℝ) := by
  obtain ⟨χ, hsign, hdisc⟩ := exists_coloring_triangles p
  exact ⟨χ, hsign, triangleColoringDiscrepancy_le_iff.mpr hdisc⟩

/-- The family `{A : Finset (Fin n) | ∃ T, IsTriangle T ∧ ∀ i, i ∈ A ↔ p i ∈ T}` of index-level
triangle traces induced by `p : Fin n → ℝ²`. -/
def indexTriangleTraces {n : ℕ} (p : Fin n → EuclideanSpace ℝ (Fin 2)) : Set (Finset (Fin n)) :=
  {A : Finset (Fin n) | ∃ T, IsTriangle T ∧ ∀ i : Fin n, i ∈ A ↔ p i ∈ T}

lemma indexTriangleTraces_def {n : ℕ} (p : Fin n → EuclideanSpace ℝ (Fin 2)) :
    indexTriangleTraces p =
      {A : Finset (Fin n) | ∃ T, IsTriangle T ∧ ∀ i : Fin n, i ∈ A ↔ p i ∈ T} := by rfl

@[simp]
lemma mem_indexTriangleTraces_iff {n : ℕ} {p : Fin n → EuclideanSpace ℝ (Fin 2)}
    {A : Finset (Fin n)} :
    A ∈ indexTriangleTraces p ↔ ∃ T, IsTriangle T ∧ ∀ i : Fin n, i ∈ A ↔ p i ∈ T := by rfl

/-- Canonical `Discrepancy.setDiscrepancy` bound for the triangle trace set system on `Fin n`. -/
theorem setDiscrepancy_indexTriangleTraces_le {n : ℕ} (p : Fin n → EuclideanSpace ℝ (Fin 2)) :
    Discrepancy.setDiscrepancy (indexTriangleTraces p) ≤
      triangleDiscrepancyConst * (n : ℝ) ^ (1 / 4 : ℝ) := by
  refine Discrepancy.setDiscrepancy_le_of_hasSetDiscrepancyAtMost
    (mul_nonneg triangleDiscrepancyConst_pos.le (Real.rpow_nonneg (Nat.cast_nonneg n) _)) ?_
  rw [Discrepancy.hasSetDiscrepancyAtMost_iff]
  obtain ⟨χ, hsign, hdisc⟩ := exists_coloring_triangles p
  refine ⟨χ, hsign, ?_⟩
  rintro A ⟨T, hT, hAT⟩
  have hsum : ∑ i ∈ A, χ i = setColoringSum p χ T := by
    classical
    rw [setColoringSum_eq_sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext i
    simp [hAT i]
  rw [hsum]
  exact hdisc T hT

/-- Planar `Finset` form of the optimal triangle discrepancy theorem via
`Discrepancy.setDiscrepancy`. -/
theorem thm_triangles_finset :
    ∃ C > 0, ∀ X : Finset (EuclideanSpace ℝ (Fin 2)),
      Discrepancy.setDiscrepancy
        {F : Finset (EuclideanSpace ℝ (Fin 2)) |
          ∃ T, IsTriangle T ∧ ∀ x, x ∈ F ↔ x ∈ X ∧ x ∈ T} ≤
        C * (X.card : ℝ) ^ (1 / 4 : ℝ) := by
  refine ⟨triangleDiscrepancyConst, triangleDiscrepancyConst_pos, fun X ↦ ?_⟩
  let n := X.card
  let e : Fin n ≃ X := X.equivFin.symm
  let p : Fin n → EuclideanSpace ℝ (Fin 2) := fun i ↦ (e i).1
  obtain ⟨χ₀, hsign₀, hdisc₀⟩ := exists_coloring_triangles p
  let χ : EuclideanSpace ℝ (Fin 2) → ℝ :=
    Discrepancy.extendFromSet (X : Set (EuclideanSpace ℝ (Fin 2))) (fun x ↦ χ₀ (e.symm x)) 1
  have hsign : Discrepancy.IsSignVector χ :=
    Discrepancy.isSignVector_extendFromSet_one (hsign₀.comp e.symm)
  refine Discrepancy.setDiscrepancy_le_of_hasSetDiscrepancyAtMost
    (mul_nonneg triangleDiscrepancyConst_pos.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)) ?_
  rw [Discrepancy.hasSetDiscrepancyAtMost_iff]
  refine ⟨χ, hsign, ?_⟩
  rintro F ⟨T, hT, hFT⟩
  have hsum : ∑ x ∈ F, χ x = setColoringSum p χ₀ T := by
    classical
    rw [setColoringSum_eq_sum_filter]
    refine Finset.sum_bij (fun x hx ↦ e.symm ⟨x, ((hFT x).mp hx).1⟩) ?_ ?_ ?_ ?_
    · intro x hx
      simp [p, ((hFT x).mp hx).2]
    · intro x₁ _ x₂ _ heq
      exact congrArg Subtype.val (e.symm.injective heq)
    · intro i hi
      rw [Finset.mem_filter] at hi
      refine ⟨(e i).1, (hFT (e i).1).mpr ⟨(e i).2, hi.2⟩, ?_⟩
      simp
    · intro x hx
      have hxX : x ∈ (X : Set (EuclideanSpace ℝ (Fin 2))) := ((hFT x).mp hx).1
      simpa [χ] using Discrepancy.extendFromSet_of_mem (fun y ↦ χ₀ (e.symm y)) 1 hxX
  rw [hsum]
  exact hdisc₀ T hT

/-- Sharpness reduction from halfplanes to triangles: on any finite planar point set `X ⊂ ℝ²`,
every affine halfplane `P` cuts out the exact same points of `X` as some planar triangle `T`. -/
theorem exists_isTriangle_inter_eq_of_isHalfplane
    (X : Finset (EuclideanSpace ℝ (Fin 2))) {P : Set (EuclideanSpace ℝ (Fin 2))}
    (hP : IsHalfplane P) :
    ∃ T : Set (EuclideanSpace ℝ (Fin 2)), IsTriangle T ∧ ∀ x ∈ X, x ∈ T ↔ x ∈ P := by
  classical
  let F : Finset (EuclideanSpace ℝ (Fin 2)) := X.filter (· ∈ P)
  have hF_mem : F ∈ halfplaneTraces X :=
    mem_halfplaneTraces_iff.mpr (isHalfplaneTrace_iff.mpr ⟨P, hP, fun x ↦ Finset.mem_filter⟩)
  obtain ⟨v, c, hv, hFP⟩ := mem_halfplaneTraces_iff_exists_closed.mp hF_mem
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u : EuclideanSpace ℝ (Fin 2) := ‖v‖⁻¹ • v
  let c' : ℝ := ‖v‖⁻¹ * c
  have hu_norm_eq : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnv), inv_mul_cancel₀ hnv.ne']
  have hu_norm : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have hn1 : ‖u‖ ^ 2 = 1 := by rw [hu_norm_eq, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hn1
    simpa [Real.norm_eq_abs, sq_abs] using hn1
  have hu_ne : u ≠ 0 := by
    intro hu0
    rw [hu0, norm_zero] at hu_norm_eq
    norm_num at hu_norm_eq
  have hF_iff : ∀ x ∈ X, x ∈ P ↔ ⟪u, x⟫ ≤ c' := by
    intro x hxX
    have h1 : x ∈ F ↔ x ∈ P := by simp [F, hxX]
    rw [← h1, hFP x]
    simp only [hxX, true_and, u, c', inner_smul_left, RCLike.conj_to_real]
    exact ⟨fun h ↦ mul_le_mul_of_nonneg_left h (inv_pos.mpr hnv).le,
      fun h ↦ le_of_mul_le_mul_left h (inv_pos.mpr hnv)⟩
  by_cases hF_ne : F.Nonempty
  · let uPerp : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-u 1, u 0]
    let boundFn : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ |c' - ⟪u, x⟫| + |⟪uPerp, x⟫|
    let R : ℝ := 1 + F.sup' hF_ne boundFn
    have hR_pos : 0 < R := by
      have hx0 := Finset.le_sup' boundFn hF_ne.choose_spec
      have hnn : 0 ≤ boundFn hF_ne.choose := by positivity
      dsimp [R]; linarith
    let A : EuclideanSpace ℝ (Fin 2) := c' • u + (2 * R) • uPerp
    let B : EuclideanSpace ℝ (Fin 2) := c' • u - (2 * R) • uPerp
    let C : EuclideanSpace ℝ (Fin 2) := (c' - 2 * R) • u
    have huPerp : ⟪u, uPerp⟫ = 0 := by
      simp only [PiLp.inner_apply, Fin.sum_univ_two, Fin.isValue, uPerp, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, RCLike.inner_apply, conj_trivial]
      ring
    refine ⟨convexHull ℝ {A, B, C}, isTriangle_convexHull A B C, fun x hxX ↦ ?_⟩
    rw [hF_iff x hxX]
    constructor
    · intro hxT
      have hsub : convexHull ℝ {A, B, C} ⊆ {z | ⟪u, z⟫ ≤ c'} := by
        refine convexHull_min ?_ (isHalfplane_closed hu_ne c').convex
        rintro z (rfl | rfl | rfl)
        · simp [A, inner_add_right, inner_smul_right, hu_norm_eq, huPerp]
        · simp [B, inner_sub_right, inner_smul_right, hu_norm_eq, huPerp]
        · simp only [Set.mem_ofPred_eq, C, inner_smul_right, real_inner_self_eq_norm_sq,
            hu_norm_eq, one_pow, mul_one]
          linarith
      exact hsub hxT
    · intro hle
      have hxF : x ∈ F := Finset.mem_filter.mpr ⟨hxX, (hF_iff x hxX).mpr hle⟩
      have hb_le : boundFn x ≤ R := by
        have hs := Finset.le_sup' boundFn hxF
        dsimp [R]; linarith
      have hc_diff_nn : 0 ≤ c' - ⟪u, x⟫ := sub_nonneg.mpr hle
      have hc_diff_le : c' - ⟪u, x⟫ ≤ R := by
        have h1 : c' - ⟪u, x⟫ ≤ |c' - ⟪u, x⟫| := le_abs_self _
        have h2 : 0 ≤ |⟪uPerp, x⟫| := abs_nonneg _
        dsimp [boundFn] at hb_le; linarith
      have hp_abs_le : |⟪uPerp, x⟫| ≤ R := by
        have h1 : 0 ≤ |c' - ⟪u, x⟫| := abs_nonneg _
        dsimp [boundFn] at hb_le; linarith
      set α : ℝ := (c' - ⟪u, x⟫) / (2 * R)
      set β : ℝ := ⟪uPerp, x⟫ / (4 * R)
      have hα0 : 0 ≤ α := div_nonneg hc_diff_nn (by positivity)
      have hα_half : α ≤ 1 / 2 := by
        dsimp [α]
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      have hβ_abs : |β| ≤ 1 / 4 := by
        dsimp [β]
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * R),
          div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      have hβ_lo : -(1 / 4) ≤ β := (abs_le.mp hβ_abs).1
      have hβ_hi : β ≤ 1 / 4 := (abs_le.mp hβ_abs).2
      refine mem_convexHull_triple_iff.mpr
        ⟨(1 - α) / 2 + β, (1 - α) / 2 - β, α, by linarith, by linarith, hα0, by ring, ?_⟩
      have hdecomp : ⟪u, x⟫ • u + ⟪uPerp, x⟫ • uPerp = x := by
        ext k
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply,
          Fin.sum_univ_two, Fin.isValue, uPerp, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, RCLike.inner_apply, conj_trivial]
        fin_cases k
        · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
          calc (x 0 * u 0 + x 1 * u 1) * u 0 + (x 0 * -u 1 + x 1 * u 0) * -u 1
              = x 0 * (u 0 ^ 2 + u 1 ^ 2) := by ring
            _ = x 0 := by rw [hu_norm, mul_one]
        · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          calc (x 0 * u 0 + x 1 * u 1) * u 1 + (x 0 * -u 1 + x 1 * u 0) * u 0
              = x 1 * (u 0 ^ 2 + u 1 ^ 2) := by ring
            _ = x 1 := by rw [hu_norm, mul_one]
      have hcomb : ((1 - α) / 2 + β) • A + ((1 - α) / 2 - β) • B + α • C =
          ⟪u, x⟫ • u + ⟪uPerp, x⟫ • uPerp := by
        have h2R : 2 * R ≠ 0 := by positivity
        have h4R : 4 * R ≠ 0 := by positivity
        dsimp [A, B, C, α, β]
        ext k
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [h2R, h4R]
        ring
      rw [hcomb, hdecomp]
  · rw [Finset.not_nonempty_iff_eq_empty] at hF_ne
    let q₀ : EuclideanSpace ℝ (Fin 2) := (c' - 1) • u
    have hq₀_val : ⟪u, q₀⟫ = c' - 1 := by
      simp [q₀, inner_smul_right, hu_norm_eq]
    refine ⟨convexHull ℝ {q₀, q₀, q₀}, isTriangle_convexHull q₀ q₀ q₀, fun x hxX ↦ ?_⟩
    have hx_notP : x ∉ P := fun hxP ↦ by
      have hxF : x ∈ F := Finset.mem_filter.mpr ⟨hxX, hxP⟩
      rw [hF_ne] at hxF; exact Finset.notMem_empty x hxF
    have hx_gt : c' < ⟪u, x⟫ := not_le.mp fun hle ↦ hx_notP ((hF_iff x hxX).mpr hle)
    have hset_q₀ : ({q₀, q₀, q₀} : Set (EuclideanSpace ℝ (Fin 2))) = {q₀} := by
      ext z; simp
    rw [hset_q₀, convexHull_singleton]
    simp only [Set.mem_singleton_iff, hx_notP, iff_false]
    rintro rfl
    linarith

/-- Non-degenerate four-point planar configuration `{(0, 0), (2, 0), (0, 2), (1, 1)}` used for
intended-domain joint non-vacuity and definition sanity checks. -/
def benchmarkQuad : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![2, 0], WithLp.toLp 2 ![0, 2], WithLp.toLp 2 ![1, 1]]

/-- Positive and negative sanity check for `IsTriangle`: the convex hull of the first three points
of `benchmarkQuad` is a triangle containing the interior point `(1, 1)`, whereas the discrete
two-point pair `{(0, 0), (2, 0)}` is not a triangle. -/
theorem isTriangle_benchmark_sanity :
    IsTriangle (convexHull ℝ {benchmarkQuad 0, benchmarkQuad 1, benchmarkQuad 2}) ∧
    benchmarkQuad 3 ∈ convexHull ℝ {benchmarkQuad 0, benchmarkQuad 1, benchmarkQuad 2} ∧
    ¬ IsTriangle ({benchmarkQuad 0, benchmarkQuad 1} : Set (EuclideanSpace ℝ (Fin 2))) := by
  refine ⟨isTriangle_convexHull _ _ _, ?_, ?_⟩
  · refine mem_convexHull_triple_iff.mpr ⟨0, 1 / 2, 1 / 2, le_rfl, by norm_num, by norm_num,
      by norm_num, ?_⟩
    ext k
    fin_cases k <;> simp [benchmarkQuad]
  · intro hT
    have hcvx := hT.convex
    have hmid := hcvx (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    rcases hmid with h0 | h1
    · have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
      simp [benchmarkQuad] at hc
    · have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h1
      simp [benchmarkQuad] at hc

/-- Joint intended-domain non-vacuity check on `benchmarkQuad`: `benchmarkQuad` is injective with
`4` distinct planar points, `halfplaneBody benchmarkQuad 1` is bounded, and all main existence
conclusions (`exists_smooth_compactSupport_halfplaneBody_le`, `exists_coloring_prefix_halfplanes`,
and `exists_coloring_triangles`) are simultaneously inhabited on `benchmarkQuad`. -/
theorem benchmarkQuad_joint_nonvacuity :
    Function.Injective benchmarkQuad ∧
    Bornology.IsBounded (halfplaneBody benchmarkQuad 1) ∧
    (∃ ψ : EuclideanSpace ℝ (Fin 4) → ℝ,
      ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ (∫ z, ψ z ^ 2 = 1) ∧
      tsupport ψ ⊆ halfplaneBody benchmarkQuad 1 ∧
      gradEnergy ψ ≤ halfplaneEnergyConst * (4 : ℝ) ^ (3 / 2 : ℝ)) ∧
    (∃ χ : Fin 4 → ℝ,
      Discrepancy.IsSignVector χ ∧
      ∀ T : Set (EuclideanSpace ℝ (Fin 2)), IsTriangle T →
        |setColoringSum benchmarkQuad χ T| ≤
          triangleDiscrepancyConst * (4 : ℝ) ^ (1 / 4 : ℝ)) := by
  have hinj : Function.Injective benchmarkQuad := by
    intro i j hij
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hij
    fin_cases i <;> fin_cases j <;> simp_all [benchmarkQuad]
  obtain ⟨ψ, hψ1, hψ2, hψ3, hψ4, hψ5⟩ :=
    exists_smooth_compactSupport_halfplaneBody_le benchmarkQuad zero_lt_one
  refine ⟨hinj, isBounded_halfplaneBody_of_injective hinj 1,
    ⟨ψ, hψ1, hψ2, hψ3, hψ4, by simpa using hψ5⟩,
    exists_coloring_triangles benchmarkQuad⟩

end

end Papers.arxiv_2610_00375
