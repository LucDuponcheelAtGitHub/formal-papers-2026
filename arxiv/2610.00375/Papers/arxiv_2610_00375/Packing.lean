module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Smirnov, "Optimal discrepancy for
   triangles", arXiv:2610.00375, https://arxiv.org/abs/2610.00375. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.HausslerPacking
public import Papers.arxiv_2610_00375.Defs

import PaperLib.Combinatorics.SetFamily.ShallowPacking
import Mathlib.Analysis.Convex.Radon

/-!
# Halfplane Trace Packing Theorem

This module proves under standard Lean axioms the halfplane trace packing theorem in Gleb Smirnov,
*Optimal discrepancy for triangles* (`arXiv:2610.00375`, `arXiv:2610.00375v2`):

1. **Planar Radon obstruction and VC-dimension `≤ 3`** (`vcDim_halfplaneTraces_le_three`,
   `vcDim_indexHalfplaneTraces_le_three`): any planar set `S ⊆ ℝ²` of cardinality at least `4` is
   affinely dependent over `ℝ`, so Radon's theorem (`Convex.radon_partition`) together with
   convexity of halfplanes and their complements rules out shattering `S` by `halfplaneTraces X`;
   hence both `halfplaneTraces X` and `indexHalfplaneTraces p` have VC-dimension at most `3`.
2. **Quadratic primal-shatter bound** (`card_halfplaneTraces_le`, `card_trace_halfplaneTraces_le`,
   `card_trace_indexHalfplaneTraces_le`): rotating any strictly separating normal of a proper
   nonempty trace `∅ ⊂ S ⊂ U` anchored at a maximizing point `p_* ∈ S` until it meets a second
   point `u_* ∈ U \ {p_*}` embeds `halfplaneTraces U` into at most `8 * (#U) ^ 2 + 2` canonical
   two-point templates, yielding uniform quadratic trace growth on both planar and index families.
3. **Halfplane trace packing** (`halfplanePackingConst`, `card_le_halfplanePackingConst_index`,
   `card_le_halfplanePackingConst`, `thm_packing`, `thm_packing_finset`, `thm_packing_index`):
   combining VC-dimension `≤ 3` and quadratic trace growth with the primal-shatter packing lemma
   (`Finset.IsHammingSeparated.card_le_max_one_of_vcDim_le_of_card_trace_le_pow`) gives
   `#ℱ ≤ C₁ * (n / δ) ^ 2` for every `δ`-separated family `ℱ ⊆ ℋ(X)` and `0 < δ ≤ n`.

## Main declarations

* `Papers.arxiv_2610_00375.vcDim_halfplaneTraces_le_three`,
  `Papers.arxiv_2610_00375.vcDim_indexHalfplaneTraces_le_three`
* `Papers.arxiv_2610_00375.card_halfplaneTraces_le`,
  `Papers.arxiv_2610_00375.card_trace_halfplaneTraces_le`,
  `Papers.arxiv_2610_00375.card_trace_indexHalfplaneTraces_le`
* `Papers.arxiv_2610_00375.halfplanePackingConst`,
  `Papers.arxiv_2610_00375.card_le_halfplanePackingConst_index`,
  `Papers.arxiv_2610_00375.card_le_halfplanePackingConst`,
  `Papers.arxiv_2610_00375.thm_packing`,
  `Papers.arxiv_2610_00375.thm_packing_finset`,
  `Papers.arxiv_2610_00375.thm_packing_index`

## Source correspondence

Corresponds to Section 3 Part 1 of `main.tex`
(`arXiv:2610.00375v2`):
* §3 (`main.tex:409-417`, Theorem 3.1 ): `O((n / δ) ^ 2)` packing bound for
  `δ`-separated subfamilies of halfplane traces `ℋ(X)`.

## Formalization Notes

None.
-/

public section

open scoped Finset RealInnerProductSpace FinsetFamily

namespace Papers.arxiv_2610_00375

noncomputable section

/-! ### 1. Planar Radon Obstruction and VC-Dimension `≤ 3` -/

/-- No planar point set `S` of cardinality at least `4` can be shattered by `halfplaneTraces X`:
by Radon's partition theorem (`Convex.radon_partition`), `S` splits into two disjoint subsets
whose convex hulls intersect, whereas any separating halfplane `P` and its complement `Pᶜ` are
disjoint convex sets. -/
lemma not_shatters_halfplaneTraces_of_four_le_card [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    {X S : Finset (EuclideanSpace ℝ (Fin 2))} (hcard : 4 ≤ #S) :
    ¬ (halfplaneTraces X).Shatters S := by
  classical
  intro hshat
  obtain ⟨F_all, hF_all, hSF_all⟩ := hshat.exists_superset
  have hSX : S ⊆ X := hSF_all.trans (mem_halfplaneTraces_iff.mp hF_all).subset
  let f : S → EuclideanSpace ℝ (Fin 2) := Subtype.val
  have hnot_aff : ¬ AffineIndependent ℝ f := fun haff ↦ by
    have h1 := haff.card_le_finrank_succ
    have h2 := Submodule.finrank_le (vectorSpan ℝ (Set.range f))
    rw [Fintype.card_coe] at h1
    rw [finrank_euclideanSpace_fin] at h2
    omega
  obtain ⟨I, z, hz₁, hz₂⟩ := Convex.radon_partition (𝕜 := ℝ) hnot_aff
  let T : Finset (EuclideanSpace ℝ (Fin 2)) :=
    S.filter fun x ↦ ∃ hx : x ∈ S, (⟨x, hx⟩ : S) ∈ I
  have hTS : T ⊆ S := Finset.filter_subset _ S
  obtain ⟨F, hF, hSF⟩ := hshat hTS
  rcases isHalfplaneTrace_iff.mp (mem_halfplaneTraces_iff.mp hF) with ⟨P, hP, hFP⟩
  have hsub₁ : f '' I ⊆ P := by
    rintro _ ⟨⟨x, hxS⟩, hxI, rfl⟩
    have hxT : x ∈ T := Finset.mem_filter.mpr ⟨hxS, hxS, hxI⟩
    exact ((hFP x).mp (Finset.mem_inter.mp (hSF ▸ hxT)).2).2
  have hsub₂ : f '' Iᶜ ⊆ Pᶜ := by
    rintro _ ⟨⟨x, hxS⟩, hxIc, rfl⟩ hxP
    have hxF : x ∈ F := (hFP x).mpr ⟨hSX hxS, hxP⟩
    rcases (Finset.mem_filter.mp (hSF ▸ Finset.mem_inter.mpr ⟨hxS, hxF⟩)).2 with ⟨_, hxI⟩
    exact hxIc hxI
  exact convexHull_min hsub₂ hP.compl.convex hz₂ (convexHull_min hsub₁ hP.convex hz₁)

/-- The family `halfplaneTraces X` of planar halfplane traces on any finite set `X ⊂ ℝ²` has
VC-dimension at most `3`. -/
theorem vcDim_halfplaneTraces_le_three [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    (X : Finset (EuclideanSpace ℝ (Fin 2))) :
    (halfplaneTraces X).vcDim ≤ 3 := by
  obtain ⟨S, hScard, hS⟩ :=
    Finset.exists_shatters_card_eq_vcDim ⟨∅, empty_mem_halfplaneTraces X⟩
  by_contra hgt
  exact not_shatters_halfplaneTraces_of_four_le_card (by omega) hS

/-- The index-level halfplane trace family `indexHalfplaneTraces p` on `Fin n` has VC-dimension at
most `3` for every point configuration `p : Fin n → ℝ²`. -/
theorem vcDim_indexHalfplaneTraces_le_three {n : ℕ} (p : Fin n → EuclideanSpace ℝ (Fin 2)) :
    (indexHalfplaneTraces p).vcDim ≤ 3 := by
  classical
  obtain ⟨S, hScard, hS⟩ :=
    Finset.exists_shatters_card_eq_vcDim ⟨∅, empty_mem_indexHalfplaneTraces p⟩
  have hinj : Set.InjOn p (S : Set (Fin n)) := fun i hi j hj hpij ↦ by
    by_contra hij
    obtain ⟨A, hA, hSA⟩ := hS.exists_inter_eq_singleton hi
    rcases mem_indexHalfplaneTraces_iff.mp hA with ⟨P, _, hAP⟩
    have hiA : i ∈ A := (Finset.mem_inter.mp (hSA.symm ▸ Finset.mem_singleton_self i)).2
    have hj_mem : j ∈ ({i} : Finset (Fin n)) :=
      hSA ▸ Finset.mem_inter.mpr ⟨hj, (hAP j).mpr (hpij ▸ (hAP i).mp hiA)⟩
    exact hij (Finset.mem_singleton.mp hj_mem).symm
  have hshat_img : (halfplaneTraces (S.image p)).Shatters (S.image p) := fun T hTS ↦ by
    let U : Finset (Fin n) := S.filter fun i ↦ p i ∈ T
    have hUS : U ⊆ S := Finset.filter_subset _ S
    obtain ⟨A, hA, hSA⟩ := hS hUS
    rcases mem_indexHalfplaneTraces_iff.mp hA with ⟨P, hP, hAP⟩
    let F : Finset (EuclideanSpace ℝ (Fin 2)) := (S.image p).filter fun x ↦ x ∈ P
    have hFS : F ⊆ S.image p := Finset.filter_subset _ _
    refine ⟨F, mem_halfplaneTraces_iff.mpr (isHalfplaneTrace_iff.mpr ⟨P, hP, by simp [F]⟩), ?_⟩
    rw [Finset.inter_eq_right.mpr hFS]
    ext x; simp only [F, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨i, hiS, rfl⟩, hiP⟩
      have hiU : i ∈ U := hSA ▸ Finset.mem_inter.mpr ⟨hiS, (hAP i).mpr hiP⟩
      exact (Finset.mem_filter.mp hiU).2
    · intro hxT
      obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.mp (hTS hxT)
      have hiU : i ∈ U := Finset.mem_filter.mpr ⟨hiS, hxT⟩
      exact ⟨⟨i, hiS, rfl⟩, (hAP i).mp (Finset.mem_inter.mp (hSA.symm ▸ hiU)).2⟩
  have hcard_img : #(S.image p) = #S := Finset.card_image_of_injOn hinj
  have hle := hshat_img.card_le_vcDim.trans (vcDim_halfplaneTraces_le_three (S.image p))
  omega

/-! ### 2. Quadratic Primal-Shatter Bound for Halfplane Traces -/

/-- Counterclockwise `90°` rotation `(w₀, w₁) ↦ (-w₁, w₀)` in `EuclideanSpace ℝ (Fin 2)`. -/
private def perpVec (w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-w 1, w 0]

private lemma inner_self_perpVec (w : EuclideanSpace ℝ (Fin 2)) : ⟪w, perpVec w⟫ = 0 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, Fin.isValue, perpVec, Matrix.cons_val_zero,
    Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
  ring

/-- Orthogonal basis expansion of inner products in `ℝ²` along `(d, perpVec d)`. -/
private lemma norm_sq_mul_inner_eq (d w y : EuclideanSpace ℝ (Fin 2)) :
    ‖d‖ ^ 2 * ⟪w, y⟫ = ⟪d, w⟫ * ⟪d, y⟫ + ⟪perpVec d, w⟫ * ⟪perpVec d, y⟫ := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [PiLp.inner_apply, Fin.sum_univ_two, Fin.isValue, perpVec, Matrix.cons_val_zero,
    Matrix.cons_val_one, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
  ring

private lemma perpVec_inner_ne_zero_of_inner_eq_zero {d w : EuclideanSpace ℝ (Fin 2)}
    (hd : d ≠ 0) (hw : w ≠ 0) (hdw : ⟪w, d⟫ = 0) : ⟪perpVec d, w⟫ ≠ 0 := fun h0 ↦ by
  have hid := norm_sq_mul_inner_eq d w w
  have hdw' : ⟪d, w⟫ = 0 := by rwa [real_inner_comm]
  rw [hdw', h0, zero_mul, add_zero, real_inner_self_eq_norm_sq] at hid
  nlinarith [pow_pos (norm_pos_iff.mpr hd) 2, pow_pos (norm_pos_iff.mpr hw) 2]

private def signBool (b : Bool) : ℝ := if b then 1 else -1

private lemma signBool_mul_self (b : Bool) : signBool b * signBool b = 1 := by
  cases b <;> norm_num [signBool]

private lemma exists_signBool_mul_pos {x : ℝ} (hx : x ≠ 0) : ∃ b : Bool, 0 < signBool b * x := by
  rcases lt_or_gt_of_ne hx with h | h
  · exact ⟨false, by simp [signBool]; linarith⟩
  · exact ⟨true, by simp [signBool, h]⟩

private lemma mul_eq_signBool_mul_mul (b : Bool) (x y : ℝ) :
    x * y = (signBool b * x) * (signBool b * y) := by
  calc x * y = (signBool b * signBool b) * (x * y) := by rw [signBool_mul_self, one_mul]
    _ = (signBool b * x) * (signBool b * y) := by ring

/-- Canonical 8-slot family of two-point planar trace templates indexed by
`((p_*, u_*), (b₀, b₁, b₂)) ∈ (U ×ˢ U) × (Bool × Bool × Bool)`. -/
private def traceTemplate (U : Finset (EuclideanSpace ℝ (Fin 2)))
    (param : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) × (Bool × Bool × Bool)) :
    Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical
  let p₀ := param.1.1; let d := param.1.2 - p₀
  exact match param.2 with
  | (false, false, _) => U.filter fun u ↦ ⟪d, u - p₀⟫ ≤ 0
  | (false, true, b₁) => U.filter fun u ↦ signBool b₁ * ⟪perpVec d, u - p₀⟫ ≤ 0
  | (true, b₁, b₂) =>
      U.filter fun u ↦ signBool b₁ * ⟪perpVec d, u - p₀⟫ < 0 ∨
        (⟪perpVec d, u - p₀⟫ = 0 ∧ 0 ≤ signBool b₂ * ⟪d, u - p₀⟫)

/-- Every proper nonempty halfplane trace `∅ ⊂ S ⊂ U` equals `traceTemplate U param` for some pair
of points in `U ×ˢ U` and three Boolean flags. -/
private lemma exists_traceTemplate_of_proper_nonempty
    [DecidableEq (EuclideanSpace ℝ (Fin 2))] {U S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hS : S ∈ halfplaneTraces U) (hS_ne : S.Nonempty) (hUS_ne : (U \ S).Nonempty) :
    ∃ param ∈ (U ×ˢ U) ×ˢ (Finset.univ : Finset (Bool × Bool × Bool)),
      traceTemplate U param = S := by
  classical
  rcases mem_halfplaneTraces_iff_exists_closed.mp hS with ⟨v, c, hv, hvS⟩
  have hSU : S ⊆ U := fun x hx ↦ ((hvS x).mp hx).1
  let vals := S.image fun x ↦ ⟪v, x⟫
  obtain ⟨p₀, hp₀S, hp₀_max⟩ := Finset.mem_image.mp (Finset.max'_mem vals (hS_ne.image _))
  have hp₀U : p₀ ∈ U := hSU hp₀S
  have hp₀c : ⟪v, p₀⟫ ≤ c := ((hvS p₀).mp hp₀S).2
  have hS_le : ∀ p ∈ S, ⟪v, p - p₀⟫ ≤ 0 := fun p hp ↦ by
    rw [inner_sub_right]
    linarith [hp₀_max.symm ▸ Finset.le_max' vals _ (Finset.mem_image_of_mem _ hp)]
  have hUS_pos : ∀ q ∈ U \ S, 0 < ⟪v, q - p₀⟫ := fun q hq ↦ by
    rcases Finset.mem_sdiff.mp hq with ⟨hqU, hqnotS⟩
    rw [inner_sub_right]
    linarith [not_le.mp fun hle ↦ hqnotS ((hvS q).mpr ⟨hqU, hle⟩)]
  have hv_sq_pos : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.mpr hv) 2
  by_cases hcol : ∀ u ∈ U, ⟪perpVec v, u - p₀⟫ = 0
  · obtain ⟨u₀, hu₀US⟩ := hUS_ne
    have hu₀U : u₀ ∈ U := (Finset.mem_sdiff.mp hu₀US).1
    have hvd_pos : 0 < ⟪v, u₀ - p₀⟫ := hUS_pos u₀ hu₀US
    refine ⟨((p₀, u₀), (false, false, false)),
      Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hp₀U, hu₀U⟩, Finset.mem_univ _⟩, ?_⟩
    ext u; simp only [traceTemplate, Finset.mem_filter]
    have hid : ‖v‖ ^ 2 * ⟪u₀ - p₀, u - p₀⟫ = ⟪v, u₀ - p₀⟫ * ⟪v, u - p₀⟫ := by
      simpa [hcol u₀ hu₀U] using norm_sq_mul_inner_eq v (u₀ - p₀) (u - p₀)
    exact ⟨fun ⟨huU, _⟩ ↦ by_contra fun hunotS ↦
      by nlinarith [hUS_pos u (Finset.mem_sdiff.mpr ⟨huU, hunotS⟩)],
      fun huS ↦ ⟨hSU huS, by nlinarith [hS_le u huS]⟩⟩
  · push Not at hcol; rcases hcol with ⟨u_nc, hu_ncU, hu_nc_ne⟩
    let badSet (σ : ℝ) : Finset (EuclideanSpace ℝ (Fin 2)) :=
      (S.filter fun p ↦ 0 < σ * ⟪perpVec v, p - p₀⟫) ∪
        ((U \ S).filter fun q ↦ σ * ⟪perpVec v, q - p₀⟫ < 0)
    have hex_σ : ∃ σ : ℝ, (badSet σ).Nonempty := by
      by_cases huS : u_nc ∈ S <;> rcases lt_or_gt_of_ne hu_nc_ne with hlt | hgt
      · exact ⟨-1, u_nc, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨huS, by linarith⟩)⟩
      · exact ⟨1, u_nc, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨huS, by linarith⟩)⟩
      · exact ⟨1, u_nc, Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hu_ncU, huS⟩, by linarith⟩)⟩
      · exact ⟨-1, u_nc, Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hu_ncU, huS⟩, by linarith⟩)⟩
    rcases hex_σ with ⟨σ, hbad_ne⟩
    let slopeFn : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun u ↦ -⟪v, u - p₀⟫ / (σ * ⟪perpVec v, u - p₀⟫)
    let slopeVals := (badSet σ).image slopeFn
    obtain ⟨u₁, hu₁_bad, hu₁_min⟩ :=
      Finset.mem_image.mp (Finset.min'_mem slopeVals (hbad_ne.image _))
    let t₁ : ℝ := slopeFn u₁
    have ht₁_le : ∀ u ∈ badSet σ, t₁ ≤ slopeFn u := fun u hu ↦ by
      dsimp only [t₁]; rw [hu₁_min]
      exact Finset.min'_le slopeVals _ (Finset.mem_image_of_mem _ hu)
    have hu₁_props : u₁ ∈ U ∧ σ * ⟪perpVec v, u₁ - p₀⟫ ≠ 0 ∧ 0 ≤ t₁ := by
      rcases Finset.mem_union.mp hu₁_bad with hmemS | hmemUS
      · rcases Finset.mem_filter.mp hmemS with ⟨hu₁S, hpos⟩
        exact ⟨hSU hu₁S, ne_of_gt hpos, div_nonneg (neg_nonneg.mpr (hS_le u₁ hu₁S)) hpos.le⟩
      · rcases Finset.mem_filter.mp hmemUS with ⟨hu₁US, hneg⟩
        exact ⟨(Finset.mem_sdiff.mp hu₁US).1, ne_of_lt hneg,
          div_nonneg_of_nonpos (neg_nonpos.mpr (hUS_pos u₁ hu₁US).le) hneg.le⟩
    rcases hu₁_props with ⟨hu₁U, hdenom_ne, ht₁_nonneg⟩
    let d := u₁ - p₀
    have hd_ne : d ≠ 0 := fun hd0 ↦ hdenom_ne (by simp [d, hd0])
    have hd_sq_pos : 0 < ‖d‖ ^ 2 := pow_pos (norm_pos_iff.mpr hd_ne) 2
    let w₁ : EuclideanSpace ℝ (Fin 2) := v + (t₁ * σ) • perpVec v
    have hw₁_apply : ∀ y, ⟪w₁, y⟫ = ⟪v, y⟫ + t₁ * (σ * ⟪perpVec v, y⟫) := fun y ↦ by
      simp only [w₁, inner_add_left, inner_smul_left, RCLike.conj_to_real]; ring
    have hw₁_ne : w₁ ≠ 0 := fun hw0 ↦ by
      have h0 : ⟪v, w₁⟫ = 0 := by simp [hw0]
      simp only [w₁, inner_add_right, inner_smul_right, inner_self_perpVec,
        real_inner_self_eq_norm_sq, mul_zero, add_zero] at h0; linarith
    have hw₁_d : ⟪w₁, d⟫ = 0 := by
      rw [hw₁_apply]; dsimp only [t₁, slopeFn, d]; rw [div_mul_cancel₀ _ hdenom_ne]; ring
    obtain ⟨b₁, hs₁β_pos⟩ :=
      exists_signBool_mul_pos (perpVec_inner_ne_zero_of_inner_eq_zero hd_ne hw₁_ne hw₁_d)
    have hw₁_rel : ∀ y,
        ‖d‖ ^ 2 * ⟪w₁, y⟫ = (signBool b₁ * ⟪perpVec d, w₁⟫) * (signBool b₁ * ⟪perpVec d, y⟫) := by
      intro y
      have hdw₁ : ⟪d, w₁⟫ = 0 := by rwa [real_inner_comm]
      rw [norm_sq_mul_inner_eq d w₁ y, hdw₁, zero_mul, zero_add, mul_eq_signBool_mul_mul b₁]
    have hS_w₁_le : ∀ p ∈ S, ⟪w₁, p - p₀⟫ ≤ 0 := fun p hp ↦ by
      rw [hw₁_apply]
      by_cases hpos : 0 < σ * ⟪perpVec v, p - p₀⟫
      · linarith [(le_div_iff₀ hpos).mp
          (ht₁_le p (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hpos⟩)))]
      · linarith [hS_le p hp, mul_nonpos_of_nonneg_of_nonpos ht₁_nonneg (not_lt.mp hpos)]
    have hUS_w₁_nonneg : ∀ q ∈ U \ S, 0 ≤ ⟪w₁, q - p₀⟫ := fun q hq ↦ by
      rw [hw₁_apply]
      by_cases hneg : σ * ⟪perpVec v, q - p₀⟫ < 0
      · have hle : t₁ ≤ ⟪v, q - p₀⟫ / (-(σ * ⟪perpVec v, q - p₀⟫)) := by
          simpa only [slopeFn, div_neg, neg_div] using
            ht₁_le q (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, hneg⟩))
        linarith [(le_div_iff₀ (neg_pos.mpr hneg)).mp hle]
      · linarith [hUS_pos q hq, mul_nonneg ht₁_nonneg (not_lt.mp hneg)]
    rcases eq_or_lt_of_le ht₁_nonneg with ht₁_zero | ht₁_pos
    · have hw₁_eq_v : w₁ = v := by simp [w₁, ← ht₁_zero]
      refine ⟨((p₀, u₁), (false, true, b₁)),
        Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hp₀U, hu₁U⟩, Finset.mem_univ _⟩, ?_⟩
      ext u; simp only [traceTemplate, Finset.mem_filter]
      exact ⟨fun ⟨huU, _⟩ ↦ by_contra fun hunotS ↦ by
        nlinarith [hw₁_eq_v ▸ hUS_pos u (Finset.mem_sdiff.mpr ⟨huU, hunotS⟩), hw₁_rel (u - p₀)],
        fun huS ↦ ⟨hSU huS, by nlinarith [hS_w₁_le u huS, hw₁_rel (u - p₀)]⟩⟩
    · let α : ℝ := σ * ⟪perpVec v, d⟫
      obtain ⟨b₂, hs₂α_pos⟩ := exists_signBool_mul_pos (hdenom_ne : α ≠ 0)
      have hray_rel : ∀ y, ⟪perpVec d, y⟫ = 0 →
          ‖d‖ ^ 2 * (σ * ⟪perpVec v, y⟫) = (signBool b₂ * α) * (signBool b₂ * ⟪d, y⟫) := by
        intro y hy0
        have hid := norm_sq_mul_inner_eq d (σ • perpVec v) y
        rw [hy0, mul_zero, add_zero, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
          real_inner_comm (perpVec v) d] at hid
        rwa [mul_eq_signBool_mul_mul b₂ α] at hid
      refine ⟨((p₀, u₁), (true, b₁, b₂)),
        Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hp₀U, hu₁U⟩, Finset.mem_univ _⟩, ?_⟩
      ext u; simp only [traceTemplate, Finset.mem_filter]
      refine ⟨?_, fun huS ↦ ⟨hSU huS, ?_⟩⟩
      · rintro ⟨huU, hlt | ⟨heq, hray⟩⟩
        · exact by_contra fun hunotS ↦
            by nlinarith [hUS_w₁_nonneg u (Finset.mem_sdiff.mpr ⟨huU, hunotS⟩), hw₁_rel (u - p₀)]
        · by_contra hunotS
          have hrel := hw₁_rel (u - p₀); rw [heq, mul_zero, mul_zero] at hrel
          have hw₁_u0 : ⟪w₁, u - p₀⟫ = 0 := by nlinarith
          rw [hw₁_apply] at hw₁_u0
          have hσ_neg : σ * ⟪perpVec v, u - p₀⟫ < 0 :=
            by nlinarith [hUS_pos u (Finset.mem_sdiff.mpr ⟨huU, hunotS⟩)]
          nlinarith [hray_rel (u - p₀) heq]
      · rcases lt_or_eq_of_le (hS_w₁_le u huS) with hw₁_lt | hw₁_eq0
        · exact Or.inl (by nlinarith [hw₁_rel (u - p₀)])
        · have hrel := hw₁_rel (u - p₀); rw [hw₁_eq0, mul_zero] at hrel
          have hs₁_eq0 : signBool b₁ * ⟪perpVec d, u - p₀⟫ = 0 := by nlinarith
          have hperp_eq0 : ⟪perpVec d, u - p₀⟫ = 0 := by
            simpa [← mul_assoc, signBool_mul_self] using
              congrArg (fun z ↦ signBool b₁ * z) hs₁_eq0
          rw [hw₁_apply] at hw₁_eq0
          have hσ_nonneg : 0 ≤ σ * ⟪perpVec v, u - p₀⟫ := by nlinarith [hS_le u huS]
          exact Or.inr ⟨hperp_eq0, by nlinarith [hray_rel (u - p₀) hperp_eq0]⟩

/-- Natural-number quadratic upper bound `#(halfplaneTraces U) ≤ 8 * (#U) ^ 2 + 2` on the number
of planar halfplane traces cut out on any finite set `U ⊂ ℝ²`. -/
theorem card_halfplaneTraces_le_nat (U : Finset (EuclideanSpace ℝ (Fin 2))) :
    #(halfplaneTraces U) ≤ 8 * #U ^ 2 + 2 := by
  classical
  let params := (U ×ˢ U) ×ˢ (Finset.univ : Finset (Bool × Bool × Bool))
  let cover : Finset (Finset (EuclideanSpace ℝ (Fin 2))) :=
    insert ∅ (insert U (params.image (traceTemplate U)))
  have hsub : halfplaneTraces U ⊆ cover := fun S hS ↦ by
    have hSU : S ⊆ U := Finset.mem_powerset.mp (subset_powerset_halfplaneTraces U hS)
    by_cases hS0 : S = ∅
    · exact hS0 ▸ Finset.mem_insert_self _ _
    · by_cases hSU_eq : S = U
      · exact hSU_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · have hS_ne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS0
        have hUS_ne : (U \ S).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hempty ↦
          hSU_eq (Finset.Subset.antisymm hSU (Finset.sdiff_eq_empty_iff_subset.mp hempty))
        obtain ⟨param, hparam, htmpl⟩ := exists_traceTemplate_of_proper_nonempty hS hS_ne hUS_ne
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨param, hparam, htmpl⟩))
  have hparams_card : #params = 8 * #U ^ 2 := by
    have hbool : #(Finset.univ : Finset (Bool × Bool × Bool)) = 8 := by decide
    simp only [params, Finset.card_product, hbool]; ring
  calc #(halfplaneTraces U)
      ≤ #cover := Finset.card_le_card hsub
    _ ≤ #(insert U (params.image (traceTemplate U))) + 1 := Finset.card_insert_le _ _
    _ ≤ #(params.image (traceTemplate U)) + 1 + 1 :=
        Nat.add_le_add_right (Finset.card_insert_le _ _) 1
    _ ≤ #params + 2 := by
        have himg := Finset.card_image_le (f := traceTemplate U) (s := params)
        omega
    _ = 8 * #U ^ 2 + 2 := by rw [hparams_card]

/-- Real-valued quadratic primal-shatter bound `(#(halfplaneTraces U) : ℝ) ≤ 8 * (#U) ^ 2 + 2` for
planar halfplane traces on any finite set `U ⊂ ℝ²`. -/
theorem card_halfplaneTraces_le (U : Finset (EuclideanSpace ℝ (Fin 2))) :
    (#(halfplaneTraces U) : ℝ) ≤ 8 * (#U : ℝ) ^ 2 + 2 := by
  exact_mod_cast card_halfplaneTraces_le_nat U

/-- Every trace of `halfplaneTraces X` on a subset `U ⊆ X` is itself a halfplane trace on `U`. -/
lemma trace_halfplaneTraces_subset [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    {X U : Finset (EuclideanSpace ℝ (Fin 2))} (hUX : U ⊆ X) :
    (halfplaneTraces X).trace U ⊆ halfplaneTraces U := by
  intro T hT
  obtain ⟨F, hF, rfl⟩ := Finset.mem_trace.mp hT
  rw [Finset.inter_comm]
  exact inter_mem_halfplaneTraces hF hUX

/-- Natural-number quadratic trace bound `#((halfplaneTraces X).trace U) ≤ 8 * (#U) ^ 2 + 2` for
every subset `U ⊆ X`. -/
theorem card_trace_halfplaneTraces_le_nat [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    {X U : Finset (EuclideanSpace ℝ (Fin 2))} (hUX : U ⊆ X) :
    #((halfplaneTraces X).trace U) ≤ 8 * #U ^ 2 + 2 :=
  (Finset.card_le_card (trace_halfplaneTraces_subset hUX)).trans (card_halfplaneTraces_le_nat U)

/-- Real-valued quadratic trace bound `(#((halfplaneTraces X).trace U) : ℝ) ≤ 8 * (#U) ^ 2 + 2`
for every subset `U ⊆ X`. -/
theorem card_trace_halfplaneTraces_le [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    {X U : Finset (EuclideanSpace ℝ (Fin 2))} (hUX : U ⊆ X) :
    (#((halfplaneTraces X).trace U) : ℝ) ≤ 8 * (#U : ℝ) ^ 2 + 2 := by
  exact_mod_cast card_trace_halfplaneTraces_le_nat hUX

/-- Natural-number quadratic trace bound `#((indexHalfplaneTraces p).trace U) ≤ 8 * (#U) ^ 2 + 2`
for every index subset `U ⊆ Fin n` and arbitrary (not necessarily injective) `p : Fin n → ℝ²`. -/
theorem card_trace_indexHalfplaneTraces_le_nat {n : ℕ}
    (p : Fin n → EuclideanSpace ℝ (Fin 2)) (U : Finset (Fin n)) :
    #((indexHalfplaneTraces p).trace U) ≤ 8 * #U ^ 2 + 2 := by
  classical
  have hmaps : Set.MapsTo (fun T : Finset (Fin n) ↦ T.image p)
      ((indexHalfplaneTraces p).trace U : Set (Finset (Fin n)))
      (halfplaneTraces (U.image p) : Set (Finset (EuclideanSpace ℝ (Fin 2)))) := fun T hT ↦ by
    obtain ⟨A, hA, rfl⟩ := Finset.mem_trace.mp hT
    rcases mem_indexHalfplaneTraces_iff.mp hA with ⟨P, hP, hAP⟩
    refine mem_halfplaneTraces_iff.mpr (isHalfplaneTrace_iff.mpr ⟨P, hP, fun x ↦ ?_⟩)
    simp only [Finset.mem_image, Finset.mem_inter]
    constructor
    · rintro ⟨i, ⟨hiU, hiA⟩, rfl⟩
      exact ⟨⟨i, hiU, rfl⟩, (hAP i).mp hiA⟩
    · rintro ⟨⟨i, hiU, rfl⟩, hiP⟩
      exact ⟨i, ⟨hiU, (hAP i).mpr hiP⟩, rfl⟩
  have hinj : Set.InjOn (fun T : Finset (Fin n) ↦ T.image p)
      ((indexHalfplaneTraces p).trace U : Set (Finset (Fin n))) := by
    intro T₁ hT₁ T₂ hT₂ himg
    have hrec : ∀ T ∈ (indexHalfplaneTraces p).trace U,
        T = U.filter fun i ↦ p i ∈ T.image p := fun T hT ↦ by
      obtain ⟨A, hA, rfl⟩ := Finset.mem_trace.mp hT
      rcases mem_indexHalfplaneTraces_iff.mp hA with ⟨P, _, hAP⟩
      ext i; simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_image]
      exact ⟨fun ⟨hiU, hiA⟩ ↦ ⟨hiU, i, ⟨hiU, hiA⟩, rfl⟩,
        fun ⟨hiU, j, ⟨_, hjA⟩, hji⟩ ↦ ⟨hiU, (hAP i).mpr (hji ▸ (hAP j).mp hjA)⟩⟩
    dsimp only at himg
    rw [hrec T₁ hT₁, hrec T₂ hT₂, himg]
  have hcard_le := Finset.card_le_card_of_injOn _ hmaps hinj
  have hpow_le : #(U.image p) ^ 2 ≤ #U ^ 2 := Nat.pow_le_pow_left Finset.card_image_le 2
  calc #((indexHalfplaneTraces p).trace U)
      ≤ #(halfplaneTraces (U.image p)) := hcard_le
    _ ≤ 8 * #(U.image p) ^ 2 + 2 := card_halfplaneTraces_le_nat (U.image p)
    _ ≤ 8 * #U ^ 2 + 2 := by omega

/-- Real-valued quadratic trace bound
`(#((indexHalfplaneTraces p).trace U) : ℝ) ≤ 8 * (#U) ^ 2 + 2` for every `U : Finset (Fin n)`. -/
theorem card_trace_indexHalfplaneTraces_le {n : ℕ}
    (p : Fin n → EuclideanSpace ℝ (Fin 2)) (U : Finset (Fin n)) :
    (#((indexHalfplaneTraces p).trace U) : ℝ) ≤ 8 * (#U : ℝ) ^ 2 + 2 := by
  exact_mod_cast card_trace_indexHalfplaneTraces_le_nat p U

/-! ### 3. Halfplane Trace Packing Theorem -/

/-- Explicit absolute constant `C₁ = 15680` in the halfplane trace packing theorem. -/
def halfplanePackingConst : ℝ :=
  Finset.shallowPackingConst 3 2 8 2

/-- Numerical evaluation `halfplanePackingConst = 15680`. -/
lemma halfplanePackingConst_eq : halfplanePackingConst = 15680 := by
  rw [halfplanePackingConst, Finset.shallowPackingConst_def]
  norm_num

/-- Strict positivity of `halfplanePackingConst`. -/
lemma halfplanePackingConst_pos : 0 < halfplanePackingConst := by
  rw [halfplanePackingConst]
  exact Finset.shallowPackingConst_pos (by norm_num) (by norm_num)

/-- Unit lower bound `1 ≤ halfplanePackingConst`. -/
lemma one_le_halfplanePackingConst : 1 ≤ halfplanePackingConst := by
  rw [halfplanePackingConst]
  exact Finset.one_le_shallowPackingConst (by norm_num) (by norm_num)

/-- General `max 1` halfplane packing bound on any finite planar set `X ⊂ ℝ²` for all `0 < δ`. -/
theorem card_le_max_one_halfplanePackingConst_finset [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    {X : Finset (EuclideanSpace ℝ (Fin 2))} {δ : ℝ}
    {ℱ : Finset (Finset (EuclideanSpace ℝ (Fin 2)))}
    (hℱ : ℱ ⊆ halfplaneTraces X) (hδ : 0 < δ) (hsep : Finset.IsHammingSeparated δ ℱ) :
    (#ℱ : ℝ) ≤ max 1 (halfplanePackingConst * ((#X : ℝ) / δ) ^ 2) := by
  have hsub : ℱ ⊆ X.powerset := hℱ.trans (subset_powerset_halfplaneTraces X)
  have hvc : ℱ.vcDim ≤ 3 :=
    (Finset.vcDim_mono hℱ).trans (vcDim_halfplaneTraces_le_three X)
  have htrace : ∀ U ⊆ X, (#(ℱ.trace U) : ℝ) ≤ 8 * (#U : ℝ) ^ 2 + 2 := fun U hUX ↦
    (Nat.cast_le.mpr (Finset.card_le_card (Finset.trace_mono_left hℱ U))).trans
      (card_trace_halfplaneTraces_le hUX)
  rw [halfplanePackingConst]
  exact hsep.card_le_max_one_of_vcDim_le_of_card_trace_le_pow hsub hvc (by norm_num)
    (by norm_num) htrace hδ

/-- Halfplane packing bound on any finite planar set `X ⊂ ℝ²` under `0 < δ ≤ #X`. -/
theorem card_le_halfplanePackingConst_finset [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    {X : Finset (EuclideanSpace ℝ (Fin 2))} {δ : ℝ}
    {ℱ : Finset (Finset (EuclideanSpace ℝ (Fin 2)))}
    (hℱ : ℱ ⊆ halfplaneTraces X) (hδ : 0 < δ) (hδX : δ ≤ #X)
    (hsep : Finset.IsHammingSeparated δ ℱ) :
    (#ℱ : ℝ) ≤ halfplanePackingConst * ((#X : ℝ) / δ) ^ 2 := by
  have h1 : (1 : ℝ) ≤ halfplanePackingConst * ((#X : ℝ) / δ) ^ 2 := by
    have hpow : (1 : ℝ) ≤ ((#X : ℝ) / δ) ^ 2 := one_le_pow₀ ((one_le_div hδ).mpr hδX)
    nlinarith [one_le_halfplanePackingConst]
  exact (card_le_max_one_halfplanePackingConst_finset hℱ hδ hsep).trans (max_le h1 le_rfl)

/-- Index-level halfplane packing bound on `Fin n`: for every `p : Fin n → ℝ²`, `0 < δ ≤ n`, and
`δ`-separated `ℱ ⊆ indexHalfplaneTraces p`, `#ℱ ≤ halfplanePackingConst * (n / δ) ^ 2`. -/
theorem card_le_halfplanePackingConst_index {n : ℕ}
    (p : Fin n → EuclideanSpace ℝ (Fin 2)) {δ : ℝ} {ℱ : Finset (Finset (Fin n))}
    (hℱ : ℱ ⊆ indexHalfplaneTraces p) (hδ : 0 < δ) (hδn : δ ≤ n)
    (hsep : Finset.IsHammingSeparated δ ℱ) :
    (#ℱ : ℝ) ≤ halfplanePackingConst * ((n : ℝ) / δ) ^ 2 := by
  let X : Finset (Fin n) := Finset.univ
  have hsub : ℱ ⊆ X.powerset := fun A _ ↦ Finset.mem_powerset.mpr (Finset.subset_univ A)
  have hvc : ℱ.vcDim ≤ 3 :=
    (Finset.vcDim_mono hℱ).trans (vcDim_indexHalfplaneTraces_le_three p)
  have htrace : ∀ U ⊆ X, (#(ℱ.trace U) : ℝ) ≤ 8 * (#U : ℝ) ^ 2 + 2 := fun U _ ↦
    (Nat.cast_le.mpr (Finset.card_le_card (Finset.trace_mono_left hℱ U))).trans
      (card_trace_indexHalfplaneTraces_le p U)
  have hcardX : (#X : ℝ) = (n : ℝ) := by simp [X]
  rw [halfplanePackingConst, ← hcardX]
  exact hsep.card_le_of_vcDim_le_of_card_trace_le_pow hsub hvc (by norm_num) (by norm_num)
    htrace hδ (hcardX.symm ▸ hδn)

/-- Point-set halfplane packing bound with explicit constant: for every `p : Fin n → ℝ²`,
`0 < δ ≤ n`, and `δ`-separated `ℱ ⊆ halfplaneTraces (pointSet p)`,
`#ℱ ≤ halfplanePackingConst * (n / δ) ^ 2`. -/
theorem card_le_halfplanePackingConst [DecidableEq (EuclideanSpace ℝ (Fin 2))] {n : ℕ}
    (p : Fin n → EuclideanSpace ℝ (Fin 2)) {δ : ℝ}
    {ℱ : Finset (Finset (EuclideanSpace ℝ (Fin 2)))}
    (hℱ : ℱ ⊆ halfplaneTraces (pointSet p)) (hδ : 0 < δ) (hδn : δ ≤ n)
    (hsep : Finset.IsHammingSeparated δ ℱ) :
    (#ℱ : ℝ) ≤ halfplanePackingConst * ((n : ℝ) / δ) ^ 2 := by
  have hmax := card_le_max_one_halfplanePackingConst_finset hℱ hδ hsep
  have hp_le : (#(pointSet p) : ℝ) ≤ (n : ℝ) := by exact_mod_cast card_pointSet_le p
  have hpow_le : ((#(pointSet p) : ℝ) / δ) ^ 2 ≤ ((n : ℝ) / δ) ^ 2 :=
    pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) hδ.le)
      (div_le_div_of_nonneg_right hp_le hδ.le) 2
  have h1 : (1 : ℝ) ≤ halfplanePackingConst * ((n : ℝ) / δ) ^ 2 := by
    have hpow1 : (1 : ℝ) ≤ ((n : ℝ) / δ) ^ 2 := one_le_pow₀ ((one_le_div hδ).mpr hδn)
    nlinarith [one_le_halfplanePackingConst]
  have h2 := mul_le_mul_of_nonneg_left hpow_le halfplanePackingConst_pos.le
  exact hmax.trans (max_le h1 h2)

/-- **Halfplane trace packing theorem**: there exists an absolute constant `C₁ > 0` such that for
every `n`, every planar point family `p : Fin n → ℝ²`, every `0 < δ ≤ n`, and every `δ`-separated
family `ℱ ⊆ halfplaneTraces (pointSet p)`, `#ℱ ≤ C₁ * (n / δ) ^ 2`. -/
theorem thm_packing [DecidableEq (EuclideanSpace ℝ (Fin 2))] :
    ∃ C₁ > 0, ∀ (n : ℕ) (p : Fin n → EuclideanSpace ℝ (Fin 2)) (δ : ℝ)
      (ℱ : Finset (Finset (EuclideanSpace ℝ (Fin 2)))),
      0 < δ → δ ≤ n → ℱ ⊆ halfplaneTraces (pointSet p) →
      Finset.IsHammingSeparated δ ℱ →
      (#ℱ : ℝ) ≤ C₁ * ((n : ℝ) / δ) ^ 2 :=
  ⟨halfplanePackingConst, halfplanePackingConst_pos,
    fun _ p _ _ hδ hδn hℱ hsep ↦ card_le_halfplanePackingConst p hℱ hδ hδn hsep⟩

/-- Planar `Finset` form of the halfplane trace packing theorem: there exists an absolute constant
`C₁ > 0` such that for every finite planar point set `X ⊂ ℝ²`, every `0 < δ ≤ #X`, and every
`δ`-separated family `ℱ ⊆ halfplaneTraces X`, `#ℱ ≤ C₁ * (#X / δ) ^ 2`. -/
theorem thm_packing_finset [DecidableEq (EuclideanSpace ℝ (Fin 2))] :
    ∃ C₁ > 0, ∀ (X : Finset (EuclideanSpace ℝ (Fin 2))) (δ : ℝ)
      (ℱ : Finset (Finset (EuclideanSpace ℝ (Fin 2)))),
      0 < δ → δ ≤ #X → ℱ ⊆ halfplaneTraces X →
      Finset.IsHammingSeparated δ ℱ →
      (#ℱ : ℝ) ≤ C₁ * ((#X : ℝ) / δ) ^ 2 :=
  ⟨halfplanePackingConst, halfplanePackingConst_pos,
    fun _ _ _ hδ hδX hℱ hsep ↦ card_le_halfplanePackingConst_finset hℱ hδ hδX hsep⟩

/-- Indexed `Fin n` form of the halfplane trace packing theorem: there exists an absolute constant
`C₁ > 0` such that for every `n`, every `p : Fin n → ℝ²`, every `0 < δ ≤ n`, and every
`δ`-separated family `ℱ ⊆ indexHalfplaneTraces p`, `#ℱ ≤ C₁ * (n / δ) ^ 2`. -/
theorem thm_packing_index :
    ∃ C₁ > 0, ∀ (n : ℕ) (p : Fin n → EuclideanSpace ℝ (Fin 2)) (δ : ℝ)
      (ℱ : Finset (Finset (Fin n))),
      0 < δ → δ ≤ n → ℱ ⊆ indexHalfplaneTraces p →
      Finset.IsHammingSeparated δ ℱ →
      (#ℱ : ℝ) ≤ C₁ * ((n : ℝ) / δ) ^ 2 :=
  ⟨halfplanePackingConst, halfplanePackingConst_pos,
    fun _ p _ _ hδ hδn hℱ hsep ↦ card_le_halfplanePackingConst_index p hℱ hδ hδn hsep⟩

end

end Papers.arxiv_2610_00375
