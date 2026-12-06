module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "On two conjectures on
   triangulations of 2-manifolds", arXiv:2608.06863, https://arxiv.org/abs/2608.06863. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_06863.KleinBottleSquare

/-!
# Square-Quotient Realization of Cervone's 8-Vertex Klein Bottle Triangulation

Formalization of the topological realization step in Section 4 of John M. Campbell, *On two
conjectures on triangulations of 2-manifolds* (`arXiv:2608.06863`, `TriangulationsV274.tex`
lines 412–450): identifying the unit square $[0, 1]^2$ modulo the Klein bottle side pairings
$(x, 0) \sim (x, 1)$ and $(0, y) \sim (1, 1 - y)$ with the polyhedron $|T|$ of `kleinBottle8`.

## Main declarations

- `Papers.arxiv_2608_06863.kleinBottle8RealizationHomeomorph`: explicit homeomorphism
  `KleinBottleQuotient ≃ₜ AbstractSimplicialComplex.Realization kleinBottle8`.
- `Papers.arxiv_2608_06863.isKleinBottleTriangulation_kleinBottle8`: proof that `kleinBottle8`
  is a topological triangulation of `KleinBottleQuotient`.

## Source correspondence

- Section 4 (`TriangulationsV274.tex` lines 427–450):
  `kleinBottle8RealizationHomeomorph` and `isKleinBottleTriangulation_kleinBottle8`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_06863

open AbstractSimplicialComplex PreAbstractSimplicialComplex unitInterval

section TopologicalRealization

private instance instCompactSpaceKleinBottleQuotient : CompactSpace KleinBottleQuotient :=
  ⟨by
    rw [← Set.range_eq_univ.mpr Quot.exists_rep]
    exact isCompact_range continuous_quot_mk⟩

private noncomputable def kbSquareToRealizationAux (q : I × I) : Realization kleinBottle8 :=
  kbTriVecRealization (kbTriSet_cover q).choose_spec

private lemma kbSquareToRealizationAux_eq_of_mem {k : Fin 16} {q : I × I} (hq : q ∈ kbTriSet k) :
    kbSquareToRealizationAux q = kbTriVecRealization hq :=
  Subtype.ext (kbTriVec_agree (kbTriSet_cover q).choose_spec hq)

private lemma continuous_kbSquareToRealizationAux : Continuous kbSquareToRealizationAux := by
  refine continuous_iff_isClosed.mpr fun C hC ↦ ?_
  have hunion : kbSquareToRealizationAux ⁻¹' C =
      ⋃ k : Fin 16, kbTriSet k ∩
        ((fun q : I × I ↦ (kbTriVec k (q.1, q.2) : Fin 8 → ℝ)) ⁻¹'
          ((fun z : Realization kleinBottle8 ↦ (z.1 : Fin 8 → ℝ)) '' C)) := by
    ext q
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_image]
    refine ⟨fun hqC ↦ ?_, fun ⟨k, hqk, z, hzC, hzeq⟩ ↦ ?_⟩
    · obtain ⟨k, hqk⟩ := kbTriSet_cover q
      refine ⟨k, hqk, kbSquareToRealizationAux q, hqC, ?_⟩
      simp [kbSquareToRealizationAux_eq_of_mem hqk]
    · have hz : z = kbSquareToRealizationAux q := by
        apply injective_realization_coe kleinBottle8
        simp [hzeq, kbSquareToRealizationAux_eq_of_mem hqk]
      rwa [← hz]
  rw [hunion]
  refine isClosed_iUnion_of_finite fun k ↦ (isClosed_kbTriSet k).inter ?_
  have hc_vec : Continuous fun q : I × I ↦ (kbTriVec k (q.1, q.2) : Fin 8 → ℝ) := by
    refine continuous_pi fun v ↦ ?_
    fin_cases k <;>
      (simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        kbTriVec_def, Finsupp.coe_add, Finsupp.coe_smul,
        Pi.add_apply, Pi.smul_apply, Finsupp.single_apply, smul_eq_mul,
        kbBary0_0, kbBary0_1, kbBary0_2, kbBary0_3, kbBary0_4, kbBary0_5,
        kbBary0_6, kbBary0_7, kbBary0_8, kbBary0_9, kbBary0_10, kbBary0_11,
        kbBary0_12, kbBary0_13, kbBary0_14, kbBary0_15,
        kbBary1_0, kbBary1_1, kbBary1_2, kbBary1_3, kbBary1_4, kbBary1_5,
        kbBary1_6, kbBary1_7, kbBary1_8, kbBary1_9, kbBary1_10, kbBary1_11,
        kbBary1_12, kbBary1_13, kbBary1_14, kbBary1_15,
        kbBary2_0, kbBary2_1, kbBary2_2, kbBary2_3, kbBary2_4, kbBary2_5,
        kbBary2_6, kbBary2_7, kbBary2_8, kbBary2_9, kbBary2_10, kbBary2_11,
        kbBary2_12, kbBary2_13, kbBary2_14, kbBary2_15]
       fun_prop)
  have hcomp_real : CompactSpace (Realization kleinBottle8) := by
    refine ⟨?_⟩
    have hcov : (Set.univ : Set (Realization kleinBottle8)) =
        ⋃ s : {s : Finset (Fin 8) // s ∈ kleinBottle8},
          Set.range (faceInclusion kleinBottle8 s) := by
      refine Set.ext fun z ↦ ?_
      simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_range, true_iff]
      obtain ⟨s, hs, hz⟩ := mem_realization_iff.mp z.2
      exact ⟨⟨s, hs⟩, ⟨⟨z.1, hz⟩, Subtype.ext (faceInclusion_val kleinBottle8 ⟨s, hs⟩ _)⟩⟩
    rw [hcov]
    exact isCompact_iUnion fun s ↦ isCompact_range (continuous_faceInclusion kleinBottle8 s)
  exact (hC.isCompact.image (continuous_realization_coe kleinBottle8)).isClosed.preimage hc_vec

private lemma kbSquareToRealizationAux_rel {q₁ q₂ : I × I} (hrel : kleinSquareRel q₁ q₂) :
    kbSquareToRealizationAux q₁ = kbSquareToRealizationAux q₂ := by
  cases hrel with
  | topBot x =>
    have hx0 : (0 : ℝ) ≤ x := x.2.1
    have hx1 : (x : ℝ) ≤ 1 := x.2.2
    by_cases hx13 : (x : ℝ) ≤ 1 / 3
    · have h1 : (x, (0 : I)) ∈ kbTriSet 9 := by
        simp only [mem_kbTriSet_iff, kbBary0_9, kbBary1_9, kbBary2_9, Set.Icc.coe_zero]
        exact ⟨by linarith, by linarith, by linarith⟩
      have h2 : (x, (1 : I)) ∈ kbTriSet 13 := by
        simp only [mem_kbTriSet_iff, kbBary0_13, kbBary1_13, kbBary2_13, Set.Icc.coe_one]
        exact ⟨by linarith, by linarith, by linarith⟩
      rw [kbSquareToRealizationAux_eq_of_mem h1, kbSquareToRealizationAux_eq_of_mem h2]
      ext v
      fin_cases v <;>
        (simp only [kbTriVecRealization_val, kbTriVec_def, kbTriVert_9, kbTriVert_13,
          kbBary0_9, kbBary1_9, kbBary2_9, kbBary0_13, kbBary1_13, kbBary2_13,
          Set.Icc.coe_zero, Set.Icc.coe_one, Finsupp.add_apply,
          Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
         norm_num)
    · by_cases hx23 : (x : ℝ) ≤ 2 / 3
      · have h1 : (x, (0 : I)) ∈ kbTriSet 15 := by
          simp only [mem_kbTriSet_iff, kbBary0_15, kbBary1_15, kbBary2_15, Set.Icc.coe_zero]
          exact ⟨by linarith, by linarith, by linarith⟩
        have h2 : (x, (1 : I)) ∈ kbTriSet 12 := by
          simp only [mem_kbTriSet_iff, kbBary0_12, kbBary1_12, kbBary2_12, Set.Icc.coe_one]
          exact ⟨by linarith, by linarith, by linarith⟩
        rw [kbSquareToRealizationAux_eq_of_mem h1, kbSquareToRealizationAux_eq_of_mem h2]
        ext v
        fin_cases v <;>
          (simp only [kbTriVecRealization_val, kbTriVec_def, kbTriVert_15, kbTriVert_12,
            kbBary0_15, kbBary1_15, kbBary2_15, kbBary0_12, kbBary1_12, kbBary2_12,
            Set.Icc.coe_zero, Set.Icc.coe_one, Finsupp.add_apply,
            Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
           norm_num)
        ring
      · have h1 : (x, (0 : I)) ∈ kbTriSet 14 := by
          simp only [mem_kbTriSet_iff, kbBary0_14, kbBary1_14, kbBary2_14, Set.Icc.coe_zero]
          exact ⟨by linarith, by linarith, by linarith⟩
        have h2 : (x, (1 : I)) ∈ kbTriSet 8 := by
          simp only [mem_kbTriSet_iff, kbBary0_8, kbBary1_8, kbBary2_8, Set.Icc.coe_one]
          exact ⟨by linarith, by linarith, by linarith⟩
        rw [kbSquareToRealizationAux_eq_of_mem h1, kbSquareToRealizationAux_eq_of_mem h2]
        ext v
        fin_cases v <;>
          (simp only [kbTriVecRealization_val, kbTriVec_def, kbTriVert_14, kbTriVert_8,
            kbBary0_14, kbBary1_14, kbBary2_14, kbBary0_8, kbBary1_8, kbBary2_8,
            Set.Icc.coe_zero, Set.Icc.coe_one, Finsupp.add_apply,
            Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
           norm_num)
        ring
  | leftRight y =>
    have hy0 : (0 : ℝ) ≤ y := y.2.1
    have hy1 : (y : ℝ) ≤ 1 := y.2.2
    by_cases hy13 : (y : ℝ) ≤ 1 / 3
    · have h1 : ((0 : I), y) ∈ kbTriSet 9 := by
        simp only [mem_kbTriSet_iff, kbBary0_9, kbBary1_9, kbBary2_9, Set.Icc.coe_zero]
        exact ⟨by linarith, by linarith, by linarith⟩
      have h2 : ((1 : I), unitInterval.symm y) ∈ kbTriSet 8 := by
        simp only [mem_kbTriSet_iff, kbBary0_8, kbBary1_8, kbBary2_8,
          Set.Icc.coe_one, coe_symm_eq]
        exact ⟨by linarith, by linarith, by linarith⟩
      rw [kbSquareToRealizationAux_eq_of_mem h1, kbSquareToRealizationAux_eq_of_mem h2]
      ext v
      fin_cases v <;>
        (simp only [kbTriVecRealization_val, kbTriVec_def, kbTriVert_9, kbTriVert_8,
          kbBary0_9, kbBary1_9, kbBary2_9, kbBary0_8, kbBary1_8, kbBary2_8,
          Set.Icc.coe_zero, Set.Icc.coe_one, coe_symm_eq, Finsupp.add_apply,
          Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
         norm_num)
      all_goals ring
    · by_cases hy23 : (y : ℝ) ≤ 2 / 3
      · have h1 : ((0 : I), y) ∈ kbTriSet 6 := by
          simp only [mem_kbTriSet_iff, kbBary0_6, kbBary1_6, kbBary2_6, Set.Icc.coe_zero]
          exact ⟨by linarith, by linarith, by linarith⟩
        have h2 : ((1 : I), unitInterval.symm y) ∈ kbTriSet 1 := by
          simp only [mem_kbTriSet_iff, kbBary0_1, kbBary1_1, kbBary2_1,
            Set.Icc.coe_one, coe_symm_eq]
          exact ⟨by linarith, by linarith, by linarith⟩
        rw [kbSquareToRealizationAux_eq_of_mem h1, kbSquareToRealizationAux_eq_of_mem h2]
        ext v
        fin_cases v <;>
          (simp only [kbTriVecRealization_val, kbTriVec_def, kbTriVert_6, kbTriVert_1,
            kbBary0_6, kbBary1_6, kbBary2_6, kbBary0_1, kbBary1_1, kbBary2_1,
            Set.Icc.coe_zero, Set.Icc.coe_one, coe_symm_eq, Finsupp.add_apply,
            Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
           norm_num)
        all_goals ring
      · have h1 : ((0 : I), y) ∈ kbTriSet 11 := by
          simp only [mem_kbTriSet_iff, kbBary0_11, kbBary1_11, kbBary2_11, Set.Icc.coe_zero]
          exact ⟨by linarith, by linarith, by linarith⟩
        have h2 : ((1 : I), unitInterval.symm y) ∈ kbTriSet 14 := by
          simp only [mem_kbTriSet_iff, kbBary0_14, kbBary1_14, kbBary2_14,
            Set.Icc.coe_one, coe_symm_eq]
          exact ⟨by linarith, by linarith, by linarith⟩
        rw [kbSquareToRealizationAux_eq_of_mem h1, kbSquareToRealizationAux_eq_of_mem h2]
        ext v
        fin_cases v <;>
          (simp only [kbTriVecRealization_val, kbTriVec_def, kbTriVert_11, kbTriVert_14,
            kbBary0_11, kbBary1_11, kbBary2_11, kbBary0_14, kbBary1_14, kbBary2_14,
            Set.Icc.coe_zero, Set.Icc.coe_one, coe_symm_eq, Finsupp.add_apply,
            Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
           norm_num)
        all_goals ring

private noncomputable def kbQuotToRealization :
    KleinBottleQuotient → Realization kleinBottle8 :=
  Quot.lift kbSquareToRealizationAux fun _ _ h ↦ kbSquareToRealizationAux_rel h

private lemma continuous_kbQuotToRealization : Continuous kbQuotToRealization :=
  continuous_quot_lift _ continuous_kbSquareToRealizationAux

private lemma kbRealization_support_covered (z : Realization kleinBottle8) :
    ∃ k : Fin 16, ∀ v : Fin 8, v ∉ kbTriSupport k → z.1 v = 0 := by
  obtain ⟨s, hs, hz⟩ := mem_realization_iff.mp z.2
  change s ∈ kleinBottle8.faces at hs
  rw [kleinBottle8_def] at hs
  obtain ⟨_, t, ht, hsub⟩ := hs
  simp only [kleinBottle8Faces_def, Finset.mem_insert, Finset.mem_singleton] at ht
  have hexk : ∃ k : Fin 16, t = kbTriSupport k := by
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl
    · exact ⟨0, by simp [kbTriSupport_def, kbTriVert_0]⟩
    · exact ⟨1, by simp [kbTriSupport_def, kbTriVert_1]⟩
    · exact ⟨2, by simp [kbTriSupport_def, kbTriVert_2]⟩
    · exact ⟨3, by simp [kbTriSupport_def, kbTriVert_3]⟩
    · exact ⟨4, by simp [kbTriSupport_def, kbTriVert_4]⟩
    · exact ⟨5, by simp [kbTriSupport_def, kbTriVert_5]⟩
    · exact ⟨6, by simp [kbTriSupport_def, kbTriVert_6]⟩
    · exact ⟨7, by simp [kbTriSupport_def, kbTriVert_7]⟩
    · exact ⟨8, by simp [kbTriSupport_def, kbTriVert_8]⟩
    · exact ⟨9, by simp [kbTriSupport_def, kbTriVert_9]⟩
    · exact ⟨10, by simp [kbTriSupport_def, kbTriVert_10]⟩
    · exact ⟨11, by simp [kbTriSupport_def, kbTriVert_11]⟩
    · exact ⟨12, by simp [kbTriSupport_def, kbTriVert_12]⟩
    · exact ⟨13, by simp [kbTriSupport_def, kbTriVert_13]⟩
    · exact ⟨14, by simp [kbTriSupport_def, kbTriVert_14]⟩
    · exact ⟨15, by simp [kbTriSupport_def, kbTriVert_15]⟩
  obtain ⟨k, rfl⟩ := hexk
  refine ⟨k, fun v hv ↦ ?_⟩
  have hz_img :
      z.1 ∈ convexHull ℝ ((fun w : Fin 8 ↦ Finsupp.single w (1 : ℝ)) '' (s : Set (Fin 8))) := by
    simpa only [Finset.coe_image] using hz
  have hsub' :
      ((fun w : Fin 8 ↦ Finsupp.single w (1 : ℝ)) '' (s : Set (Fin 8))) ⊆
      ((fun w : Fin 8 ↦ Finsupp.single w (1 : ℝ)) '' (kbTriSupport k : Set (Fin 8))) :=
    Set.image_mono (Finset.coe_subset.mpr hsub)
  have hz' : z.1 ∈ convexHull ℝ
      ((fun w : Fin 8 ↦ Finsupp.single w (1 : ℝ)) '' (kbTriSupport k : Set (Fin 8))) :=
    convexHull_mono hsub' hz_img
  exact convexHull_min (t := {y : Fin 8 →₀ ℝ | y v = 0}) (by
      rintro x ⟨w, hw, rfl⟩
      have hwv : w ≠ v := fun hweq ↦ hv (hweq ▸ hw)
      dsimp only [Set.mem_ofPred_eq]
      exact Finsupp.single_eq_of_ne hwv.symm)
    (by
      intro y hy z' hz' a b _ _ _
      dsimp only [Set.mem_ofPred_eq] at hy hz' ⊢
      simp only [Finsupp.add_apply, Finsupp.smul_apply, hy, hz', smul_zero, add_zero])
    hz'

private lemma kbRealization_nonneg_and_sum (z : Realization kleinBottle8) (v : Fin 8) :
    0 ≤ z.1 v ∧ ∑ w : Fin 8, z.1 w = 1 := by
  obtain ⟨s, _, hz⟩ := mem_realization_iff.mp z.2
  let x : StandardSimplex s := ⟨z.1, hz⟩
  refine ⟨StandardSimplex.nonneg x v, ?_⟩
  have hsum := StandardSimplex.sum_eq_one x
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hsum
  exact hsum

private noncomputable def kbPtOfWeights (k : Fin 16) (z : Fin 8 →₀ ℝ) : ℝ × ℝ :=
  (z (kbTriVert k 0) * (kbVertCoord k 0).1 + z (kbTriVert k 1) * (kbVertCoord k 1).1 +
     z (kbTriVert k 2) * (kbVertCoord k 2).1,
   z (kbTriVert k 0) * (kbVertCoord k 0).2 + z (kbTriVert k 1) * (kbVertCoord k 1).2 +
     z (kbTriVert k 2) * (kbVertCoord k 2).2)

private lemma kbPtOfWeights_mem_unit (k : Fin 16) (z : Realization kleinBottle8)
    (hsupp : ∀ v : Fin 8, v ∉ kbTriSupport k → z.1 v = 0) :
    (kbPtOfWeights k z.1).1 ∈ I ∧ (kbPtOfWeights k z.1).2 ∈ I := by
  have hnonneg : ∀ i : Fin 3, 0 ≤ z.1 (kbTriVert k i) := fun i ↦
    (kbRealization_nonneg_and_sum z _).1
  have hsum_all := (kbRealization_nonneg_and_sum z 0).2
  have hinj : Function.Injective (kbTriVert k) := kbTriVert_inj k
  have hsum3 : z.1 (kbTriVert k 0) + z.1 (kbTriVert k 1) + z.1 (kbTriVert k 2) = 1 := by
    have h01 : kbTriVert k 0 ≠ kbTriVert k 1 := hinj.ne (by decide)
    have h02 : kbTriVert k 0 ≠ kbTriVert k 2 := hinj.ne (by decide)
    have h12 : kbTriVert k 1 ≠ kbTriVert k 2 := hinj.ne (by decide)
    have hsupp_sum : ∑ v ∈ kbTriSupport k, (z.1 v : ℝ) =
        z.1 (kbTriVert k 0) + z.1 (kbTriVert k 1) + z.1 (kbTriVert k 2) := by
      simp only [kbTriSupport_def]
      rw [Finset.sum_insert
            (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h01, h02⟩),
        Finset.sum_insert (by simp only [Finset.mem_singleton]; exact h12),
        Finset.sum_singleton, add_assoc]
    rw [← hsupp_sum, Finset.sum_subset (Finset.subset_univ _) (fun v _ hv ↦ hsupp v hv), hsum_all]
  have hcoord0 : ∀ i : Fin 3, 0 ≤ (kbVertCoord k i).1 ∧ (kbVertCoord k i).1 ≤ 1 ∧
      0 ≤ (kbVertCoord k i).2 ∧ (kbVertCoord k i).2 ≤ 1 := fun i ↦ by
    fin_cases k <;> fin_cases i <;>
      (dsimp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue]
       first
       | rw [kbVertCoord_0] | rw [kbVertCoord_1] | rw [kbVertCoord_2] | rw [kbVertCoord_3]
       | rw [kbVertCoord_4] | rw [kbVertCoord_5] | rw [kbVertCoord_6] | rw [kbVertCoord_7]
       | rw [kbVertCoord_8] | rw [kbVertCoord_9] | rw [kbVertCoord_10] | rw [kbVertCoord_11]
       | rw [kbVertCoord_12] | rw [kbVertCoord_13] | rw [kbVertCoord_14] | rw [kbVertCoord_15]
       norm_num)
  have h0 := hnonneg 0; have h1 := hnonneg 1; have h2 := hnonneg 2
  obtain ⟨hx0a, hx0b, hy0a, hy0b⟩ := hcoord0 0
  obtain ⟨hx1a, hx1b, hy1a, hy1b⟩ := hcoord0 1
  obtain ⟨hx2a, hx2b, hy2a, hy2b⟩ := hcoord0 2
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> dsimp only [kbPtOfWeights] <;> nlinarith

private noncomputable def kbPtI (k : Fin 16) (z : Realization kleinBottle8)
    (hsupp : ∀ v : Fin 8, v ∉ kbTriSupport k → z.1 v = 0) : I × I :=
  let hp := kbPtOfWeights_mem_unit k z hsupp
  (⟨(kbPtOfWeights k z.1).1, hp.1⟩, ⟨(kbPtOfWeights k z.1).2, hp.2⟩)

private noncomputable def kbVertexPt : Fin 8 → I × I
  | 0 => (⟨(2 / 3 : ℝ), by norm_num⟩, ⟨(1 / 3 : ℝ), by norm_num⟩)
  | 1 => (⟨(0 : ℝ), by norm_num⟩, ⟨(1 / 3 : ℝ), by norm_num⟩)
  | 2 => (⟨(1 / 3 : ℝ), by norm_num⟩, ⟨(2 / 3 : ℝ), by norm_num⟩)
  | 3 => (⟨(0 : ℝ), by norm_num⟩, ⟨(2 / 3 : ℝ), by norm_num⟩)
  | 4 => (⟨(1 / 3 : ℝ), by norm_num⟩, ⟨(1 / 3 : ℝ), by norm_num⟩)
  | 5 => (⟨(2 / 3 : ℝ), by norm_num⟩, ⟨(0 : ℝ), by norm_num⟩)
  | 6 => (⟨(1 / 3 : ℝ), by norm_num⟩, ⟨(0 : ℝ), by norm_num⟩)
  | 7 => (⟨(0 : ℝ), by norm_num⟩, ⟨(0 : ℝ), by norm_num⟩)

private lemma kbPtI_quot_of_unit (k : Fin 16) (z : Realization kleinBottle8)
    (hsupp : ∀ v : Fin 8, v ∉ kbTriSupport k → z.1 v = 0)
    (u : Fin 8) (hu1 : z.1 u = 1) (hu0 : ∀ v : Fin 8, v ≠ u → z.1 v = 0) :
    Quot.mk kleinSquareRel (kbPtI k z hsupp) = Quot.mk kleinSquareRel (kbVertexPt u) := by
  have huS : u ∈ kbTriSupport k := by
    by_contra hnot
    have := hsupp u hnot
    linarith
  rcases kbUnitSupport_part k u huS with h5 | h6 | h1 | h2 | h3 | h4 | h7 | h0
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h5
    rcases h5 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals
      have h1' : kbPtI _ z hsupp = (1, ⟨(2 / 3 : ℝ), by norm_num⟩) := by
        ext <;> (simp [kbPtI, kbPtOfWeights, kbTriVert_0, kbTriVert_1, kbTriVert_5, kbTriVert_8,
          kbVertCoord_0, kbVertCoord_1, kbVertCoord_5, kbVertCoord_8, hu1, hu0])
      have h2' : kbVertexPt 1 = (0, ⟨(1 / 3 : ℝ), by norm_num⟩) := by
        ext <;> simp only [kbVertexPt, Set.Icc.coe_zero]
      rw [h1', h2']
      refine (Quot.sound ?_).symm
      convert kleinSquareRel.leftRight ⟨(1 / 3 : ℝ), by norm_num⟩ using 2
      ext; simp only [coe_symm_eq]; norm_num
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h6
    rcases h6 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals
      have h1' : kbPtI _ z hsupp = (1, ⟨(1 / 3 : ℝ), by norm_num⟩) := by
        ext <;> (simp [kbPtI, kbPtOfWeights, kbTriVert_1, kbTriVert_3, kbTriVert_14,
          kbVertCoord_1, kbVertCoord_3, kbVertCoord_14, hu1, hu0])
      have h2' : kbVertexPt 3 = (0, ⟨(2 / 3 : ℝ), by norm_num⟩) := by
        ext <;> simp only [kbVertexPt, Set.Icc.coe_zero]
      rw [h1', h2']
      refine (Quot.sound ?_).symm
      convert kleinSquareRel.leftRight ⟨(2 / 3 : ℝ), by norm_num⟩ using 2
      ext; simp only [coe_symm_eq]; norm_num
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals
      have h1' : kbPtI _ z hsupp = (⟨(2 / 3 : ℝ), by norm_num⟩, 1) := by
        ext <;> (simp [kbPtI, kbPtOfWeights, kbTriVert_5, kbTriVert_8, kbTriVert_12,
          kbVertCoord_5, kbVertCoord_8, kbVertCoord_12, hu1, hu0])
      have h2' : kbVertexPt 5 = (⟨(2 / 3 : ℝ), by norm_num⟩, 0) := by
        ext <;> simp only [kbVertexPt, Set.Icc.coe_zero]
      rw [h1', h2']; exact (Quot.sound (kleinSquareRel.topBot _)).symm
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h2
    rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals
      have h1' : kbPtI _ z hsupp = (⟨(1 / 3 : ℝ), by norm_num⟩, 1) := by
        ext <;> (simp [kbPtI, kbPtOfWeights, kbTriVert_12, kbTriVert_13,
          kbVertCoord_12, kbVertCoord_13, hu1, hu0])
      have h2' : kbVertexPt 6 = (⟨(1 / 3 : ℝ), by norm_num⟩, 0) := by
        ext <;> simp only [kbVertexPt, Set.Icc.coe_zero]
      rw [h1', h2']; exact (Quot.sound (kleinSquareRel.topBot _)).symm
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h3
    rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals
      have h1' : kbPtI _ z hsupp = (0, 1) := by
        ext <;> (simp [kbPtI, kbPtOfWeights, kbTriVert_11, kbTriVert_13,
          kbVertCoord_11, kbVertCoord_13, hu1, hu0])
      have h2' : kbVertexPt 7 = (0, 0) := by
        ext <;> simp only [kbVertexPt, Set.Icc.coe_zero]
      rw [h1', h2']; exact (Quot.sound (kleinSquareRel.topBot _)).symm
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h4
    have h1' : kbPtI 8 z hsupp = (1, 1) := by
      ext <;> (simp [kbPtI, kbPtOfWeights, kbTriVert_8, kbVertCoord_8, hu1, hu0])
    have h2' : kbVertexPt 7 = (0, 0) := by ext <;> simp only [kbVertexPt, Set.Icc.coe_zero]
    rw [h1', h2']
    exact (Quot.sound (by simpa using kleinSquareRel.leftRight 0)).symm
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h7
    have h1' : kbPtI 14 z hsupp = (1, 0) := by
      ext <;> (simp [kbPtI, kbPtOfWeights, kbTriVert_14, kbVertCoord_14, hu1, hu0])
    have h2' : kbVertexPt 7 = (0, 0) := by ext <;> simp only [kbVertexPt, Set.Icc.coe_zero]
    rw [h1', h2']
    exact (Quot.sound (kleinSquareRel.topBot 1)).trans
      (Quot.sound (by simpa using kleinSquareRel.leftRight 0)).symm
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h0
    rcases h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals
      congr 1
      ext <;>
        (simp only [kbPtI, kbPtOfWeights, kbVertexPt,
           kbTriVert_0, kbTriVert_1, kbTriVert_2, kbTriVert_3, kbTriVert_4, kbTriVert_5,
           kbTriVert_6, kbTriVert_7, kbTriVert_9, kbTriVert_10, kbTriVert_11,
           kbTriVert_12, kbTriVert_13, kbTriVert_14, kbTriVert_15,
           kbVertCoord_0, kbVertCoord_1, kbVertCoord_2, kbVertCoord_3, kbVertCoord_4, kbVertCoord_5,
           kbVertCoord_6, kbVertCoord_7, kbVertCoord_9, kbVertCoord_10,
           kbVertCoord_11, kbVertCoord_12, kbVertCoord_13, kbVertCoord_14, kbVertCoord_15,
           Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Fin.isValue]
         simp [hu1, hu0])

private lemma kbBoundaryEdge_quot_agree {e : Fin 8 × Fin 8 × Fin 16 × Fin 16}
    (he : e ∈ ([(5, 6, 12, 15), (5, 7, 8, 14), (6, 7, 9, 13),
      (1, 3, 1, 6), (1, 7, 8, 9), (3, 7, 11, 14)] : List (Fin 8 × Fin 8 × Fin 16 × Fin 16)))
    (z : Realization kleinBottle8)
    (h1 : ∀ v : Fin 8, v ∉ kbTriSupport e.2.2.1 → z.1 v = 0)
    (h2 : ∀ v : Fin 8, v ∉ kbTriSupport e.2.2.2 → z.1 v = 0)
    (hzw : ∀ v : Fin 8, v ≠ e.1 → v ≠ e.2.1 → z.1 v = 0) :
    Quot.mk kleinSquareRel (kbPtI e.2.2.1 z h1) =
    Quot.mk kleinSquareRel (kbPtI e.2.2.2 z h2) := by
  have hsum_all := (kbRealization_nonneg_and_sum z 0).2
  rw [Fin.sum_univ_eight] at hsum_all
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · dsimp at *
    have hz0 : z.1 0 = 0 := hzw 0 (by decide) (by decide)
    have hz1 : z.1 1 = 0 := hzw 1 (by decide) (by decide)
    have hz2 : z.1 2 = 0 := hzw 2 (by decide) (by decide)
    have hz3 : z.1 3 = 0 := hzw 3 (by decide) (by decide)
    have hz4 : z.1 4 = 0 := hzw 4 (by decide) (by decide)
    have hz7 : z.1 7 = 0 := hzw 7 (by decide) (by decide)
    simp only [hz0, hz1, hz2, hz3, hz4, hz7, zero_add, add_zero] at hsum_all
    have hy1 : (kbPtI _ z h1).2 = 1 := by
      ext
      simp only [kbPtI, kbPtOfWeights, kbTriVert_12, kbVertCoord_12, Fin.isValue]; norm_num
      rw [hz2]; linarith [hsum_all]
    have hy2 : (kbPtI _ z h2).2 = 0 := by
      ext
      simp only [kbPtI, kbPtOfWeights, kbTriVert_15, kbVertCoord_15, Fin.isValue]; norm_num
      exact hz4
    have hx : (kbPtI _ z h1).1 = (kbPtI _ z h2).1 := by
      ext
      simp only [kbPtI, kbPtOfWeights, kbTriVert_12, kbTriVert_15, kbVertCoord_12, kbVertCoord_15,
        Fin.isValue]; norm_num
      rw [hz2, hz4]
    have hpair1 : kbPtI _ z h1 = ((kbPtI _ z h1).1, 1) := Prod.ext rfl hy1
    have hpair2 : kbPtI _ z h2 = ((kbPtI _ z h1).1, 0) := Prod.ext hx.symm hy2
    rw [hpair1, hpair2]; exact (Quot.sound (kleinSquareRel.topBot _)).symm
  · dsimp at *
    have hz0 : z.1 0 = 0 := hzw 0 (by decide) (by decide)
    have hz1 : z.1 1 = 0 := hzw 1 (by decide) (by decide)
    have hz2 : z.1 2 = 0 := hzw 2 (by decide) (by decide)
    have hz3 : z.1 3 = 0 := hzw 3 (by decide) (by decide)
    have hz4 : z.1 4 = 0 := hzw 4 (by decide) (by decide)
    have hz6 : z.1 6 = 0 := hzw 6 (by decide) (by decide)
    simp only [hz0, hz1, hz2, hz3, hz4, hz6, zero_add, add_zero] at hsum_all
    have hy1 : (kbPtI _ z h1).2 = 1 := by
      ext
      simp only [kbPtI, kbPtOfWeights, kbTriVert_8, kbVertCoord_8, Fin.isValue]; norm_num
      rw [hz1]; linarith [hsum_all]
    have hy2 : (kbPtI _ z h2).2 = 0 := by
      ext
      simp only [kbPtI, kbPtOfWeights, kbTriVert_14, kbVertCoord_14, Fin.isValue]; norm_num
      exact hz3
    have hx : (kbPtI _ z h1).1 = (kbPtI _ z h2).1 := by
      ext
      simp only [kbPtI, kbPtOfWeights, kbTriVert_8, kbTriVert_14, kbVertCoord_8, kbVertCoord_14,
        Fin.isValue]; norm_num
      rw [hz1, hz3]
    have hpair1 : kbPtI _ z h1 = ((kbPtI _ z h1).1, 1) := Prod.ext rfl hy1
    have hpair2 : kbPtI _ z h2 = ((kbPtI _ z h1).1, 0) := Prod.ext hx.symm hy2
    rw [hpair1, hpair2]; exact (Quot.sound (kleinSquareRel.topBot _)).symm
  · dsimp at *
    have hz0 : z.1 0 = 0 := hzw 0 (by decide) (by decide)
    have hz1 : z.1 1 = 0 := hzw 1 (by decide) (by decide)
    have hz2 : z.1 2 = 0 := hzw 2 (by decide) (by decide)
    have hz3 : z.1 3 = 0 := hzw 3 (by decide) (by decide)
    have hz4 : z.1 4 = 0 := hzw 4 (by decide) (by decide)
    have hz5 : z.1 5 = 0 := hzw 5 (by decide) (by decide)
    simp only [hz0, hz1, hz2, hz3, hz4, hz5, zero_add] at hsum_all
    have hy1 : (kbPtI _ z h1).2 = 0 := by
      ext
      simp only [kbPtI, kbPtOfWeights, kbTriVert_9, kbVertCoord_9, Fin.isValue]; norm_num
      exact hz1
    have hy2 : (kbPtI _ z h2).2 = 1 := by
      ext
      simp only [kbPtI, kbPtOfWeights, kbTriVert_13, kbVertCoord_13, Fin.isValue]; norm_num
      rw [hz2]; linarith [hsum_all]
    have hx : (kbPtI _ z h1).1 = (kbPtI _ z h2).1 := by
      ext
      simp only [kbPtI, kbPtOfWeights, kbTriVert_9, kbTriVert_13, kbVertCoord_9, kbVertCoord_13,
        Fin.isValue]; norm_num
      exact hz2
    have hpair1 : kbPtI _ z h1 = ((kbPtI _ z h1).1, 0) := Prod.ext rfl hy1
    have hpair2 : kbPtI _ z h2 = ((kbPtI _ z h1).1, 1) := Prod.ext hx.symm hy2
    rw [hpair1, hpair2]; exact Quot.sound (kleinSquareRel.topBot _)
  · dsimp at *
    have hz0 : z.1 0 = 0 := hzw 0 (by decide) (by decide)
    have hz2 : z.1 2 = 0 := hzw 2 (by decide) (by decide)
    have hz4 : z.1 4 = 0 := hzw 4 (by decide) (by decide)
    have hz5 : z.1 5 = 0 := hzw 5 (by decide) (by decide)
    have hz6 : z.1 6 = 0 := hzw 6 (by decide) (by decide)
    have hz7 : z.1 7 = 0 := hzw 7 (by decide) (by decide)
    simp only [hz0, hz2, hz4, hz5, hz6, hz7, zero_add, add_zero] at hsum_all
    have hx1 : (kbPtI _ z h1).1 = 1 := by
      ext
      simp only [kbPtI, kbPtOfWeights, kbTriVert_1, kbVertCoord_1, Fin.isValue]; norm_num
      rw [hz0]; linarith [hsum_all]
    have hx2 : (kbPtI _ z h2).1 = 0 := by
      ext
      simp only [kbPtI, kbPtOfWeights, kbTriVert_6, kbVertCoord_6, Fin.isValue]; norm_num
      exact hz4
    have hy_sum : ((kbPtI _ z h1).2 : ℝ) + ((kbPtI _ z h2).2 : ℝ) = 1 := by
      simp only [kbPtI, kbPtOfWeights, kbTriVert_1, kbTriVert_6, kbVertCoord_1, kbVertCoord_6,
        Fin.isValue]; norm_num
      rw [hz0, hz4]; linarith [hsum_all]
    have hy : (kbPtI _ z h1).2 = unitInterval.symm (kbPtI _ z h2).2 := by
      ext; simp only [coe_symm_eq]; linarith [hy_sum]
    have hpair1 : kbPtI _ z h1 = (1, unitInterval.symm (kbPtI _ z h2).2) := Prod.ext hx1 hy
    have hpair2 : kbPtI _ z h2 = (0, (kbPtI _ z h2).2) := Prod.ext hx2 rfl
    rw [hpair1, hpair2]; exact (Quot.sound (kleinSquareRel.leftRight _)).symm
  · dsimp at *
    have hz0 : z.1 0 = 0 := hzw 0 (by decide) (by decide)
    have hz2 : z.1 2 = 0 := hzw 2 (by decide) (by decide)
    have hz3 : z.1 3 = 0 := hzw 3 (by decide) (by decide)
    have hz4 : z.1 4 = 0 := hzw 4 (by decide) (by decide)
    have hz5 : z.1 5 = 0 := hzw 5 (by decide) (by decide)
    have hz6 : z.1 6 = 0 := hzw 6 (by decide) (by decide)
    simp only [hz0, hz2, hz3, hz4, hz5, hz6, zero_add, add_zero] at hsum_all
    have hx1 : (kbPtI _ z h1).1 = 1 := by
      ext
      simp only [kbPtI, kbPtOfWeights, kbTriVert_8, kbVertCoord_8, Fin.isValue]; norm_num
      rw [hz5]; linarith [hsum_all]
    have hx2 : (kbPtI _ z h2).1 = 0 := by
      ext
      simp only [kbPtI, kbPtOfWeights, kbTriVert_9, kbVertCoord_9, Fin.isValue]; norm_num
      exact hz6
    have hy_sum : ((kbPtI _ z h1).2 : ℝ) + ((kbPtI _ z h2).2 : ℝ) = 1 := by
      simp only [kbPtI, kbPtOfWeights, kbTriVert_8, kbTriVert_9, kbVertCoord_8, kbVertCoord_9,
        Fin.isValue]; norm_num
      rw [hz5]; linarith [hsum_all]
    have hy : (kbPtI _ z h1).2 = unitInterval.symm (kbPtI _ z h2).2 := by
      ext; simp only [coe_symm_eq]; linarith [hy_sum]
    have hpair1 : kbPtI _ z h1 = (1, unitInterval.symm (kbPtI _ z h2).2) := Prod.ext hx1 hy
    have hpair2 : kbPtI _ z h2 = (0, (kbPtI _ z h2).2) := Prod.ext hx2 rfl
    rw [hpair1, hpair2]; exact (Quot.sound (kleinSquareRel.leftRight _)).symm
  · dsimp at *
    have hz0 : z.1 0 = 0 := hzw 0 (by decide) (by decide)
    have hz1 : z.1 1 = 0 := hzw 1 (by decide) (by decide)
    have hz2 : z.1 2 = 0 := hzw 2 (by decide) (by decide)
    have hz4 : z.1 4 = 0 := hzw 4 (by decide) (by decide)
    have hz5 : z.1 5 = 0 := hzw 5 (by decide) (by decide)
    have hz6 : z.1 6 = 0 := hzw 6 (by decide) (by decide)
    simp only [hz0, hz1, hz2, hz4, hz5, hz6, zero_add, add_zero] at hsum_all
    have hx1 : (kbPtI _ z h1).1 = 0 := by
      ext
      simp only [kbPtI, kbPtOfWeights, kbTriVert_11, kbVertCoord_11, Fin.isValue]; norm_num
      exact hz2
    have hx2 : (kbPtI _ z h2).1 = 1 := by
      ext
      simp only [kbPtI, kbPtOfWeights, kbTriVert_14, kbVertCoord_14, Fin.isValue]; norm_num
      rw [hz5]; linarith [hsum_all]
    have hy_sum : ((kbPtI _ z h1).2 : ℝ) + ((kbPtI _ z h2).2 : ℝ) = 1 := by
      simp only [kbPtI, kbPtOfWeights, kbTriVert_11, kbTriVert_14, kbVertCoord_11, kbVertCoord_14,
        Fin.isValue]; norm_num
      rw [hz2]; linarith [hsum_all]
    have hy : (kbPtI _ z h2).2 = unitInterval.symm (kbPtI _ z h1).2 := by
      ext; simp only [coe_symm_eq]; linarith [hy_sum]
    have hpair1 : kbPtI _ z h1 = (0, (kbPtI _ z h1).2) := Prod.ext hx1 rfl
    have hpair2 : kbPtI _ z h2 = (1, unitInterval.symm (kbPtI _ z h1).2) := Prod.ext hx2 hy
    rw [hpair1, hpair2]; exact Quot.sound (kleinSquareRel.leftRight _)

private lemma kbInteriorEdge_quot_agree {e : Fin 8 × Fin 8 × Fin 16 × Fin 16}
    (he : e ∈ ([(0, 1, 0, 1), (0, 2, 0, 2), (0, 3, 1, 3), (0, 4, 2, 4), (0, 5, 3, 4),
      (1, 2, 0, 5), (1, 4, 6, 7), (1, 5, 5, 8), (1, 6, 7, 9),
      (2, 3, 10, 11), (2, 4, 2, 10), (2, 5, 5, 12), (2, 6, 12, 13),
      (2, 7, 11, 13), (3, 4, 6, 10), (3, 5, 3, 14), (4, 5, 4, 15),
      (4, 6, 7, 15)] : List (Fin 8 × Fin 8 × Fin 16 × Fin 16)))
    (z : Realization kleinBottle8)
    (h1 : ∀ v : Fin 8, v ∉ kbTriSupport e.2.2.1 → z.1 v = 0)
    (h2 : ∀ v : Fin 8, v ∉ kbTriSupport e.2.2.2 → z.1 v = 0)
    (hzw : ∀ v : Fin 8, v ≠ e.1 → v ≠ e.2.1 → z.1 v = 0) :
    kbPtI e.2.2.1 z h1 = kbPtI e.2.2.2 z h2 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    dsimp at *
    ext <;>
      (simp only [kbPtI, kbPtOfWeights,
        kbTriVert_0, kbTriVert_1, kbTriVert_2, kbTriVert_3, kbTriVert_4, kbTriVert_5,
        kbTriVert_6, kbTriVert_7, kbTriVert_8, kbTriVert_9, kbTriVert_10, kbTriVert_11,
        kbTriVert_12, kbTriVert_13, kbTriVert_14, kbTriVert_15,
        kbVertCoord_0, kbVertCoord_1, kbVertCoord_2, kbVertCoord_3, kbVertCoord_4, kbVertCoord_5,
        kbVertCoord_6, kbVertCoord_7, kbVertCoord_8, kbVertCoord_9, kbVertCoord_10, kbVertCoord_11,
        kbVertCoord_12, kbVertCoord_13, kbVertCoord_14, kbVertCoord_15,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Fin.isValue]
       norm_num)
  all_goals
    (try rw [hzw 0 (by decide) (by decide)]
     try rw [hzw 1 (by decide) (by decide)]
     try rw [hzw 2 (by decide) (by decide)]
     try rw [hzw 3 (by decide) (by decide)]
     try rw [hzw 4 (by decide) (by decide)]
     try rw [hzw 5 (by decide) (by decide)]
     try rw [hzw 6 (by decide) (by decide)]
     try rw [hzw 7 (by decide) (by decide)])
  all_goals ring

private lemma kbEdge_quot_agree {e : Fin 8 × Fin 8 × Fin 16 × Fin 16} (he : e ∈ kbEdges)
    (z : Realization kleinBottle8)
    (h1 : ∀ v : Fin 8, v ∉ kbTriSupport e.2.2.1 → z.1 v = 0)
    (h2 : ∀ v : Fin 8, v ∉ kbTriSupport e.2.2.2 → z.1 v = 0)
    (hzw : ∀ v : Fin 8, v ≠ e.1 → v ≠ e.2.1 → z.1 v = 0) :
    Quot.mk kleinSquareRel (kbPtI e.2.2.1 z h1) =
    Quot.mk kleinSquareRel (kbPtI e.2.2.2 z h2) := by
  have hpart :
      e ∈ ([(5, 6, 12, 15), (5, 7, 8, 14), (6, 7, 9, 13),
        (1, 3, 1, 6), (1, 7, 8, 9), (3, 7, 11, 14)] : List (Fin 8 × Fin 8 × Fin 16 × Fin 16)) ∨
      e ∈ ([(0, 1, 0, 1), (0, 2, 0, 2), (0, 3, 1, 3), (0, 4, 2, 4), (0, 5, 3, 4),
        (1, 2, 0, 5), (1, 4, 6, 7), (1, 5, 5, 8), (1, 6, 7, 9),
        (2, 3, 10, 11), (2, 4, 2, 10), (2, 5, 5, 12), (2, 6, 12, 13),
        (2, 7, 11, 13), (3, 4, 6, 10), (3, 5, 3, 14), (4, 5, 4, 15),
        (4, 6, 7, 15)] : List (Fin 8 × Fin 8 × Fin 16 × Fin 16)) := by
    simp only [kbEdges_def, List.mem_cons, List.not_mem_nil, or_false] at he ⊢
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  rcases hpart with hbnd | hint
  · exact kbBoundaryEdge_quot_agree hbnd z h1 h2 hzw
  · exact congrArg (Quot.mk kleinSquareRel) (kbInteriorEdge_quot_agree hint z h1 h2 hzw)

private lemma kbQuot_rel_of_common_weights {k₁ k₂ : Fin 16} (z : Realization kleinBottle8)
    (h1 : ∀ v : Fin 8, v ∉ kbTriSupport k₁ → z.1 v = 0)
    (h2 : ∀ v : Fin 8, v ∉ kbTriSupport k₂ → z.1 v = 0) :
    Quot.mk kleinSquareRel (kbPtI k₁ z h1) = Quot.mk kleinSquareRel (kbPtI k₂ z h2) := by
  by_cases heq : k₁ = k₂
  · subst heq; rfl
  · by_cases hunit : ∃ u : Fin 8, z.1 u = 1
    · obtain ⟨u, hu1⟩ := hunit
      have hu0 : ∀ v : Fin 8, v ≠ u → z.1 v = 0 := by
        intro v hvu
        have hnonneg := fun w ↦ (kbRealization_nonneg_and_sum z w).1
        have hsum_all := (kbRealization_nonneg_and_sum z 0).2
        have hle : z.1 u + z.1 v ≤ ∑ w : Fin 8, z.1 w := by
          have hsub : ({u, v} : Finset (Fin 8)) ⊆ Finset.univ := Finset.subset_univ _
          calc
            z.1 u + z.1 v = ∑ w ∈ ({u, v} : Finset (Fin 8)), z.1 w := by
              rw [Finset.sum_pair hvu.symm]
            _ ≤ ∑ w : Fin 8, z.1 w :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun w _ _ ↦ hnonneg w
        linarith [hnonneg v]
      rw [kbPtI_quot_of_unit k₁ z h1 u hu1 hu0, kbPtI_quot_of_unit k₂ z h2 u hu1 hu0]
    · push Not at hunit
      have hnonneg := fun w ↦ (kbRealization_nonneg_and_sum z w).1
      have hsum_all := (kbRealization_nonneg_and_sum z 0).2
      have htwo : ∃ u w : Fin 8, u < w ∧ z.1 u ≠ 0 ∧ z.1 w ≠ 0 := by
        by_contra hnot
        push Not at hnot
        have huniq : ∀ u w : Fin 8, z.1 u ≠ 0 → z.1 w ≠ 0 → u = w := by
          intro u w hu hw
          rcases lt_trichotomy u w with hlt | rfl | hgt
          · exact (hw (hnot u w hlt hu)).elim
          · rfl
          · exact (hu (hnot w u hgt hw)).elim
        obtain ⟨u, _, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [hsum_all]; norm_num)
        have hsum_u : ∑ w : Fin 8, z.1 w = z.1 u :=
          Finset.sum_eq_single u (fun w _ hwu ↦ by_contra fun hnz ↦ hwu (huniq w u hnz hu))
            (fun h ↦ (h (Finset.mem_univ u)).elim)
        exact hunit u (hsum_u.symm.trans hsum_all)
      obtain ⟨u, w, huw, hu, hw⟩ := htwo
      have hu1 : u ∈ kbTriSupport k₁ := by_contra fun hn ↦ hu (h1 u hn)
      have hw1 : w ∈ kbTriSupport k₁ := by_contra fun hn ↦ hw (h1 w hn)
      have hu2 : u ∈ kbTriSupport k₂ := by_contra fun hn ↦ hu (h2 u hn)
      have hw2 : w ∈ kbTriSupport k₂ := by_contra fun hn ↦ hw (h2 w hn)
      obtain ⟨e, he, rfl, rfl, hk1⟩ := kbEdge_pair_mem huw hu1 hw1
      obtain ⟨e', he', heu, hew, hk2⟩ := kbEdge_pair_mem huw hu2 hw2
      have hee' : e' = e := by
        have huniq_e : ∀ a ∈ kbEdges, ∀ b ∈ kbEdges, a.1 = b.1 → a.2.1 = b.2.1 → a = b := by
          decide
        exact huniq_e e' he' e he heu hew
      rw [hee'] at hk2
      have hzw : ∀ v : Fin 8, v ≠ e.1 → v ≠ e.2.1 → z.1 v = 0 := by
        intro v hvu hvw
        by_contra hnv
        have hv1 : v ∈ kbTriSupport k₁ := by_contra fun hn ↦ hnv (h1 v hn)
        have hv2 : v ∈ kbTriSupport k₂ := by_contra fun hn ↦ hnv (h2 v hn)
        have hsub1 : ({e.1, e.2.1, v} : Finset (Fin 8)) ⊆ kbTriSupport k₁ := by
          simp [Finset.insert_subset_iff, hu1, hw1, hv1]
        have hsub2 : ({e.1, e.2.1, v} : Finset (Fin 8)) ⊆ kbTriSupport k₂ := by
          simp [Finset.insert_subset_iff, hu2, hw2, hv2]
        have hcard3 : ({e.1, e.2.1, v} : Finset (Fin 8)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [huw.ne, hvu.symm]),
            Finset.card_insert_of_notMem (by simp [hvw.symm]), Finset.card_singleton]
        have hs1 := Finset.eq_of_subset_of_card_le hsub1 (by rw [hcard3, kbTriSupport_card])
        have hs2 := Finset.eq_of_subset_of_card_le hsub2 (by rw [hcard3, kbTriSupport_card])
        exact heq (kbTriSupport_inj k₁ k₂ (hs1.symm.trans hs2))
      rcases hk1 with hk1a | hk1b <;> rcases hk2 with hk2a | hk2b
      · exact (heq (hk1a.symm.trans hk2a)).elim
      · subst hk1a hk2b
        exact kbEdge_quot_agree he z h1 h2 hzw
      · subst hk1b hk2a
        exact (kbEdge_quot_agree he z h2 h1 hzw).symm
      · exact (heq (hk1b.symm.trans hk2b)).elim

private noncomputable def kbRealizationToQuotAux (z : Realization kleinBottle8) :
    KleinBottleQuotient :=
  Quot.mk kleinSquareRel
    (kbPtI (kbRealization_support_covered z).choose z (kbRealization_support_covered z).choose_spec)

private lemma kbQuotToRealization_leftInverse :
    Function.LeftInverse kbRealizationToQuotAux kbQuotToRealization := by
  intro c
  refine Quot.inductionOn c fun q ↦ ?_
  obtain ⟨k, hqk⟩ := kbTriSet_cover q
  let z : Realization kleinBottle8 := kbTriVecRealization hqk
  have hsupp : ∀ v : Fin 8, v ∉ kbTriSupport k → z.1 v = 0 := by
    intro v hv
    simp only [kbTriSupport_def, Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    simp [z, kbTriVec_def, hv.1, hv.2.1, hv.2.2]
  have hpt : kbPtI k z hsupp = q := by
    have hinj : Function.Injective (kbTriVert k) := kbTriVert_inj k
    have hw0 : z.1 (kbTriVert k 0) = kbBary k (q.1, q.2) 0 := by
      simp [z, kbTriVec_def, kbBary_zero, hinj.eq_iff]
    have hw1 : z.1 (kbTriVert k 1) = kbBary k (q.1, q.2) 1 := by
      simp [z, kbTriVec_def, kbBary_one, hinj.eq_iff]
    have hw2 : z.1 (kbTriVert k 2) = kbBary k (q.1, q.2) 2 := by
      simp [z, kbTriVec_def, kbBary_two, hinj.eq_iff]
    ext
    · simpa [kbPtI, kbPtOfWeights, hw0, hw1, hw2] using (kbBary_reconstruct k (q.1, q.2)).1
    · simpa [kbPtI, kbPtOfWeights, hw0, hw1, hw2] using (kbBary_reconstruct k (q.1, q.2)).2
  have hqz : kbQuotToRealization (Quot.mk kleinSquareRel q) = z :=
    kbSquareToRealizationAux_eq_of_mem hqk
  rw [hqz]
  dsimp only [kbRealizationToQuotAux]
  rw [kbQuot_rel_of_common_weights z (kbRealization_support_covered z).choose_spec hsupp, hpt]

private lemma kbQuotToRealization_rightInverse_of (z : Realization kleinBottle8) (k : Fin 16)
    (hk : ∀ v : Fin 8, v ∉ kbTriSupport k → z.1 v = 0) :
    kbQuotToRealization (Quot.mk kleinSquareRel (kbPtI k z hk)) = z := by
  suffices h : kbSquareToRealizationAux (kbPtI k z hk) = z from h
  let q := kbPtI k z hk
  have hinj : Function.Injective (kbTriVert k) := kbTriVert_inj k
  have hsum_all := (kbRealization_nonneg_and_sum z 0).2
  have hsum3 : z.1 (kbTriVert k 0) + z.1 (kbTriVert k 1) + z.1 (kbTriVert k 2) = 1 := by
    have h01 : kbTriVert k 0 ≠ kbTriVert k 1 := hinj.ne (by decide)
    have h02 : kbTriVert k 0 ≠ kbTriVert k 2 := hinj.ne (by decide)
    have h12 : kbTriVert k 1 ≠ kbTriVert k 2 := hinj.ne (by decide)
    have hsupp_sum : ∑ v ∈ kbTriSupport k, (z.1 v : ℝ) =
        z.1 (kbTriVert k 0) + z.1 (kbTriVert k 1) + z.1 (kbTriVert k 2) := by
      simp only [kbTriSupport_def]
      rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
        Finset.sum_singleton, add_assoc]
    rw [← hsupp_sum, Finset.sum_subset (Finset.subset_univ _) (fun v _ hv ↦ hk v hv), hsum_all]
  have hw_eq := kbBary_unique k (q.1, q.2) (z.1 (kbTriVert k 0)) (z.1 (kbTriVert k 1))
    (z.1 (kbTriVert k 2)) hsum3 rfl rfl
  have hqk : q ∈ kbTriSet k := (mem_kbTriSet_iff k q).mpr
    ⟨by rw [← kbBary_zero, ← hw_eq.1]; exact (kbRealization_nonneg_and_sum z _).1,
     by rw [← kbBary_one, ← hw_eq.2.1]; exact (kbRealization_nonneg_and_sum z _).1,
     by rw [← kbBary_two, ← hw_eq.2.2]; exact (kbRealization_nonneg_and_sum z _).1⟩
  rw [kbSquareToRealizationAux_eq_of_mem hqk]
  ext v
  simp only [kbTriVecRealization_val, kbTriVec_def, ← kbBary_zero, ← kbBary_one, ← kbBary_two,
    ← hw_eq.1, ← hw_eq.2.1, ← hw_eq.2.2,
    Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
  by_cases hv0 : kbTriVert k 0 = v
  · subst hv0
    have h01 : kbTriVert k 1 ≠ kbTriVert k 0 := hinj.ne (by decide)
    have h02 : kbTriVert k 2 ≠ kbTriVert k 0 := hinj.ne (by decide)
    simp [h01, h02]
  · by_cases hv1 : kbTriVert k 1 = v
    · subst hv1
      have h12 : kbTriVert k 2 ≠ kbTriVert k 1 := hinj.ne (by decide)
      simp [hv0, h12]
    · by_cases hv2 : kbTriVert k 2 = v
      · subst hv2
        simp [hv0, hv1]
      · simp only [hv0, hv1, hv2, ↓reduceIte, mul_zero, add_zero]
        symm
        refine hk v ?_
        simp only [kbTriSupport_def, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨Ne.symm hv0, Ne.symm hv1, Ne.symm hv2⟩

private lemma kbQuotToRealization_rightInverse :
    Function.RightInverse kbRealizationToQuotAux kbQuotToRealization := fun z ↦
  kbQuotToRealization_rightInverse_of z (kbRealization_support_covered z).choose
    (kbRealization_support_covered z).choose_spec

end TopologicalRealization

end Papers.arxiv_2608_06863

end

public section

namespace Papers.arxiv_2608_06863

/-- Explicit homeomorphism $[0, 1]^2 / {\sim} \simeq |T|$ between the topological Klein bottle
quotient and the geometric realization of `kleinBottle8` (`TriangulationsV274.tex` line 446). -/
@[nolint defsWithUnderscore]
noncomputable def kleinBottle8RealizationHomeomorph :
    KleinBottleQuotient ≃ₜ AbstractSimplicialComplex.Realization kleinBottle8 :=
  Continuous.homeoOfEquivCompactToT2
    (f := ⟨kbQuotToRealization, kbRealizationToQuotAux,
      kbQuotToRealization_leftInverse, kbQuotToRealization_rightInverse⟩)
    continuous_kbQuotToRealization

/-- `kleinBottle8` is a topological Klein bottle triangulation (`Realization kleinBottle8 ≃ₜ
KleinBottleQuotient`). -/
theorem isKleinBottleTriangulation_kleinBottle8 :
    IsKleinBottleTriangulation kleinBottle8 :=
  isKleinBottleTriangulation_iff.mpr ⟨inferInstance, ⟨kleinBottle8RealizationHomeomorph.symm⟩⟩

end Papers.arxiv_2608_06863

end
