module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfredo Alegría, "Non-Stationary
   Covariance Functions for Spatial Data on Linear Networks", arXiv:2602.15328,
   https://arxiv.org/abs/2602.15328v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_15328.AuxiliaryGRF
public import Papers.arxiv_2602_15328.SubdivisionGraph

/-!
# Barycentric Interpolation and Brownian-Bridge Variogram under Subdivision

Relates the barycentric interpolation weights `interpWeight` and Brownian-bridge edge variogram sum
`∑ e, edgeBridgeVar` of a one-point edge subdivision `LinearNetwork.subdivide` to those of the
original `LinearNetwork`.

## Main declarations

* `LinearNetwork.subdivPoint`, `LinearNetwork.subdivLiftVertex`, `LinearNetwork.subdivNewVertex`:
  canonical point and vertex embeddings into `L.subdivide p hp`.
* `LinearNetwork.subdivided_interpWeight_formulas`: transformation of `interpWeight` under one-point
  edge subdivision at parameter `θ ∈ (0, 1)`.
* `LinearNetwork.subdivided_edgeBridgeVar_sum`: exact Brownian-bridge variogram identity splitting
  an edge of length `l` at parameter `θ` into sub-edges of lengths `θ l` and `(1 - θ) l` plus the
  interior-vertex variance `θ (1 - θ) l (w'(s, p) - w'(t, p))²`.

## Source correspondence

Section 2 (`\label{sec:preliminaries}`, line 285: edge subdivision of the auxiliary Gaussian random
field `A` on a linear network) of Alfredo Alegría,
*Non-Stationary Covariance Functions for Spatial Data on Linear Networks*
(`arXiv:2602.15328v2`, `main.tex`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2602_15328

open scoped LinearNetwork

namespace LinearNetwork

/-- Cast a point `s : L.Point` into `(L.subdivide p hp).Point`. -/
def subdivPoint (L : LinearNetwork) (p : L.Point)
    (hp : p.1 ∉ (L.vertices : Set (EuclideanSpace ℝ (Fin 2)))) (s : L.Point) :
    (L.subdivide p hp).Point :=
  ⟨s.1, (L.subdivide_carrier p hp).symm ▸ s.2⟩

/-- Lift an original vertex `x : L.vertices` into `(L.subdivide p hp).vertices`. -/
def subdivLiftVertex (L : LinearNetwork) (p : L.Point)
    (hp : p.1 ∉ (L.vertices : Set (EuclideanSpace ℝ (Fin 2)))) (x : L.vertices) :
    (L.subdivide p hp).vertices :=
  ⟨x.1, Finset.mem_insert_of_mem x.2⟩

/-- The newly inserted subdivision vertex `p` in `(L.subdivide p hp).vertices`. -/
def subdivNewVertex (L : LinearNetwork) (p : L.Point)
    (hp : p.1 ∉ (L.vertices : Set (EuclideanSpace ℝ (Fin 2)))) :
    (L.subdivide p hp).vertices :=
  ⟨p.1, Finset.mem_insert_self _ _⟩

@[simp, grind =]
theorem subdivPoint_coe (L : LinearNetwork) (p : L.Point)
    (hp : p.1 ∉ (L.vertices : Set (EuclideanSpace ℝ (Fin 2)))) (s : L.Point) :
    (subdivPoint L p hp s).1 = s.1 := rfl

@[simp, grind =]
theorem subdivLiftVertex_coe (L : LinearNetwork) (p : L.Point)
    (hp : p.1 ∉ (L.vertices : Set (EuclideanSpace ℝ (Fin 2)))) (x : L.vertices) :
    (subdivLiftVertex L p hp x).1 = x.1 := rfl

@[simp, grind =]
theorem subdivNewVertex_coe (L : LinearNetwork) (p : L.Point)
    (hp : p.1 ∉ (L.vertices : Set (EuclideanSpace ℝ (Fin 2)))) :
    (subdivNewVertex L p hp).1 = p.1 := rfl

theorem subdivLiftVertex_injective (L : LinearNetwork) (p : L.Point)
    (hp : p.1 ∉ (L.vertices : Set (EuclideanSpace ℝ (Fin 2)))) :
    Function.Injective (subdivLiftVertex L p hp) :=
  fun _ _ h ↦ Subtype.ext (congrArg (fun z : (L.subdivide p hp).vertices ↦ z.1) h)

@[simp, grind =]
theorem subdivLiftVertex_inj (L : LinearNetwork) (p : L.Point)
    (hp : p.1 ∉ (L.vertices : Set (EuclideanSpace ℝ (Fin 2)))) (a b : L.vertices) :
    subdivLiftVertex L p hp a = subdivLiftVertex L p hp b ↔ a = b :=
  (subdivLiftVertex_injective L p hp).eq_iff

theorem subdivLiftVertex_ne_subdivNewVertex (L : LinearNetwork) (p : L.Point)
    (hp : p.1 ∉ (L.vertices : Set (EuclideanSpace ℝ (Fin 2)))) (x : L.vertices) :
    subdivLiftVertex L p hp x ≠ subdivNewVertex L p hp :=
  fun h ↦ hp (congrArg (fun z : (L.subdivide p hp).vertices ↦ z.1) h ▸ x.2)

private lemma edgeSrc_mk_of_lexLT (M : LinearNetwork) {a b : M.vertices}
    (he : s(a, b) ∈ M.graph.edgeFinset) (h : lexLT a.1 b.1) :
    M.edgeSrc ⟨s(a, b), he⟩ = a := by
  classical
  rw [edgeSrc_def]
  exact ite_eq_left h

private lemma edgeTgt_mk_of_lexLT (M : LinearNetwork) {a b : M.vertices}
    (he : s(a, b) ∈ M.graph.edgeFinset) (h : lexLT a.1 b.1) :
    M.edgeTgt ⟨s(a, b), he⟩ = b := by
  classical
  rw [edgeTgt_def]
  exact ite_eq_left h

/-- Transformation of barycentric `interpWeight` under one-point edge subdivision at `p`. -/
theorem subdivided_interpWeight_formulas (L : LinearNetwork) (p : L.Point)
    (hp : p.1 ∉ (L.vertices : Set (EuclideanSpace ℝ (Fin 2)))) (s : L.Point) :
    (∀ x : L.vertices, x ≠ L.edgeSrc (subdivEdge L p hp) → x ≠ L.edgeTgt (subdivEdge L p hp) →
      (L.subdivide p hp).interpWeight (subdivPoint L p hp s) (subdivLiftVertex L p hp x) =
        L.interpWeight s x) ∧
    (L.subdivide p hp).interpWeight (subdivPoint L p hp s)
        (subdivLiftVertex L p hp (L.edgeSrc (subdivEdge L p hp))) =
      L.interpWeight s (L.edgeSrc (subdivEdge L p hp)) -
        (1 - L.segParam (subdivEdge L p hp) p) *
          (L.subdivide p hp).interpWeight (subdivPoint L p hp s) (subdivNewVertex L p hp) ∧
    (L.subdivide p hp).interpWeight (subdivPoint L p hp s)
        (subdivLiftVertex L p hp (L.edgeTgt (subdivEdge L p hp))) =
      L.interpWeight s (L.edgeTgt (subdivEdge L p hp)) -
        L.segParam (subdivEdge L p hp) p *
          (L.subdivide p hp).interpWeight (subdivPoint L p hp s) (subdivNewVertex L p hp) := by
  classical
  have hθ := subdivEdge_param_mem_Ioo L p hp
  have hθ0 : 0 < L.segParam (subdivEdge L p hp) p := hθ.1
  have hθ1 : L.segParam (subdivEdge L p hp) p < 1 := hθ.2
  have h1θ : 0 < 1 - L.segParam (subdivEdge L p hp) p := sub_pos.mpr hθ1
  have hline : AffineMap.lineMap (L.edgeSrc (subdivEdge L p hp)).1
      (L.edgeTgt (subdivEdge L p hp)).1 (L.segParam (subdivEdge L p hp) p) = p.1 :=
    lineMap_of_segParam L (subdivEdge L p hp)
      (openSegment_subset_segment ℝ _ _ (subdivEdge_spec L p hp).1)
  have hadj_up : (L.subdivide p hp).graph.Adj
      (subdivLiftVertex L p hp (L.edgeSrc (subdivEdge L p hp))) (subdivNewVertex L p hp) :=
    Or.inl (Or.inl rfl)
  have hadj_pv : (L.subdivide p hp).graph.Adj
      (subdivNewVertex L p hp) (subdivLiftVertex L p hp (L.edgeTgt (subdivEdge L p hp))) :=
    Or.inl (Or.inr rfl)
  let e_up : (L.subdivide p hp).graph.edgeFinset :=
    ⟨s(subdivLiftVertex L p hp (L.edgeSrc (subdivEdge L p hp)), subdivNewVertex L p hp),
      SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_edgeSet _).mpr hadj_up)⟩
  let e_pv : (L.subdivide p hp).graph.edgeFinset :=
    ⟨s(subdivNewVertex L p hp, subdivLiftVertex L p hp (L.edgeTgt (subdivEdge L p hp))),
      SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_edgeSet _).mpr hadj_pv)⟩
  have hlex_up : lexLT (subdivLiftVertex L p hp (L.edgeSrc (subdivEdge L p hp))).1
      (subdivNewVertex L p hp).1 := by
    rw [subdivLiftVertex_coe, subdivNewVertex_coe, ← hline]
    exact lexLT_lineMap_left (L.edgeSrc_lexLT_edgeTgt _) hθ0
  have hlex_pv : lexLT (subdivNewVertex L p hp).1
      (subdivLiftVertex L p hp (L.edgeTgt (subdivEdge L p hp))).1 := by
    rw [subdivNewVertex_coe, subdivLiftVertex_coe, ← hline]
    exact lexLT_lineMap_right (L.edgeSrc_lexLT_edgeTgt _) hθ1
  have he_up_src : (L.subdivide p hp).edgeSrc e_up =
      subdivLiftVertex L p hp (L.edgeSrc (subdivEdge L p hp)) :=
    edgeSrc_mk_of_lexLT (L.subdivide p hp) _ hlex_up
  have he_up_tgt : (L.subdivide p hp).edgeTgt e_up = subdivNewVertex L p hp :=
    edgeTgt_mk_of_lexLT (L.subdivide p hp) _ hlex_up
  have he_pv_src : (L.subdivide p hp).edgeSrc e_pv = subdivNewVertex L p hp :=
    edgeSrc_mk_of_lexLT (L.subdivide p hp) _ hlex_pv
  have he_pv_tgt : (L.subdivide p hp).edgeTgt e_pv =
      subdivLiftVertex L p hp (L.edgeTgt (subdivEdge L p hp)) :=
    edgeTgt_mk_of_lexLT (L.subdivide p hp) _ hlex_pv
  have he_up_len : (L.subdivide p hp).edgeLen e_up =
      L.segParam (subdivEdge L p hp) p * L.edgeLen (subdivEdge L p hp) := by
    rw [edgeLen_def, he_up_src, he_up_tgt, subdivLiftVertex_coe, subdivNewVertex_coe, edgeLen_def,
      ← hline, AffineMap.lineMap_apply_module, dist_eq_norm,
      show (L.edgeSrc (subdivEdge L p hp)).1 -
          ((1 - L.segParam (subdivEdge L p hp) p) • (L.edgeSrc (subdivEdge L p hp)).1 +
            L.segParam (subdivEdge L p hp) p • (L.edgeTgt (subdivEdge L p hp)).1) =
        L.segParam (subdivEdge L p hp) p •
          ((L.edgeSrc (subdivEdge L p hp)).1 - (L.edgeTgt (subdivEdge L p hp)).1) by
        simp only [sub_smul, one_smul, smul_sub]; abel,
      norm_smul, Real.norm_of_nonneg hθ0.le, ← dist_eq_norm]
  have he_pv_len : (L.subdivide p hp).edgeLen e_pv =
      (1 - L.segParam (subdivEdge L p hp) p) * L.edgeLen (subdivEdge L p hp) := by
    rw [edgeLen_def, he_pv_src, he_pv_tgt, subdivNewVertex_coe, subdivLiftVertex_coe, edgeLen_def,
      ← hline, AffineMap.lineMap_apply_module, dist_eq_norm,
      show ((1 - L.segParam (subdivEdge L p hp) p) • (L.edgeSrc (subdivEdge L p hp)).1 +
          L.segParam (subdivEdge L p hp) p • (L.edgeTgt (subdivEdge L p hp)).1) -
          (L.edgeTgt (subdivEdge L p hp)).1 =
        (1 - L.segParam (subdivEdge L p hp) p) •
          ((L.edgeSrc (subdivEdge L p hp)).1 - (L.edgeTgt (subdivEdge L p hp)).1) by
        simp only [sub_smul, one_smul, smul_sub]; abel,
      norm_smul, Real.norm_of_nonneg h1θ.le, ← dist_eq_norm]
  have huv_n : L.edgeSrc (subdivEdge L p hp) ≠ L.edgeTgt (subdivEdge L p hp) :=
    L.edgeSrc_ne_edgeTgt _
  by_cases hsp : s.1 = p.1
  · have hsp_pt : s = p := Subtype.ext hsp
    have hs'_pt : subdivPoint L p hp s = (L.subdivide p hp).vertex (subdivNewVertex L p hp) :=
      Subtype.ext hsp
    rw [hs'_pt, hsp_pt, (L.subdivide p hp).interpWeight_vertex,
      L.interpWeight_of_mem_segment (subdivEdge L p hp)
        (openSegment_subset_segment ℝ _ _ (subdivEdge_spec L p hp).1)]
    refine ⟨fun x hxu hxv ↦ ?_, ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
        subdivLiftVertex_ne_subdivNewVertex L p hp x, hxu, hxv, ↓reduceIte, mul_zero, add_zero]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
        subdivLiftVertex_ne_subdivNewVertex L p hp _, huv_n, ↓reduceIte, mul_one, mul_zero]
      ring
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
        subdivLiftVertex_ne_subdivNewVertex L p hp _, huv_n.symm, ↓reduceIte, mul_one, mul_zero]
      ring
  · rcases L.exists_vertex_or_unique_openSegment s with ⟨w, hw⟩ | ⟨e, he, _⟩
    · have hs'_pt : subdivPoint L p hp s =
          (L.subdivide p hp).vertex (subdivLiftVertex L p hp w) :=
        Subtype.ext (congrArg (fun z : L.Point ↦ z.1) hw)
      rw [hs'_pt, hw, (L.subdivide p hp).interpWeight_vertex, L.interpWeight_vertex w]
      refine ⟨fun x _ _ ↦ by simp only [Pi.single_apply, subdivLiftVertex_inj], ?_, ?_⟩
      · simp only [Pi.single_apply, subdivLiftVertex_inj,
          (subdivLiftVertex_ne_subdivNewVertex L p hp w).symm, ↓reduceIte, mul_zero, sub_zero]
      · simp only [Pi.single_apply, subdivLiftVertex_inj,
          (subdivLiftVertex_ne_subdivNewVertex L p hp w).symm, ↓reduceIte, mul_zero, sub_zero]
    · by_cases hee₀ : e = subdivEdge L p hp
      · rw [hee₀] at he
        have hs_seg := openSegment_subset_segment ℝ _ _ he
        have hs_eq := lineMap_of_segParam L (subdivEdge L p hp) hs_seg
        have hα := L.segParam_mem_Ioo_of_mem_openSegment (subdivEdge L p hp) he
        have hαθ : L.segParam (subdivEdge L p hp) s ≠ L.segParam (subdivEdge L p hp) p :=
          fun h ↦ hsp (by rw [← hs_eq, h, hline])
        rw [L.interpWeight_of_mem_segment (subdivEdge L p hp) hs_seg]
        have hup := subdivLiftVertex_ne_subdivNewVertex L p hp (L.edgeSrc (subdivEdge L p hp))
        have hvp := subdivLiftVertex_ne_subdivNewVertex L p hp (L.edgeTgt (subdivEdge L p hp))
        rcases lt_or_gt_of_ne hαθ with hlt | hgt
        · have hs_up : (subdivPoint L p hp s).1 ∈
              segment ℝ ((L.subdivide p hp).edgeSrc e_up).1
                ((L.subdivide p hp).edgeTgt e_up).1 := by
            rw [he_up_src, he_up_tgt, subdivPoint_coe, subdivLiftVertex_coe, subdivNewVertex_coe,
              ← hline, segment_left_iff hθ0]
            exact ⟨L.segParam (subdivEdge L p hp) s, ⟨hα.1.le, hlt.le⟩, hs_eq⟩
          rw [(L.subdivide p hp).interpWeight_of_mem_segment e_up hs_up]
          have hparam : (L.subdivide p hp).segParam e_up (subdivPoint L p hp s) =
              L.segParam (subdivEdge L p hp) s / L.segParam (subdivEdge L p hp) p := by
            rw [(L.subdivide p hp).segParam_def, ite_eq_left hs_up, he_up_src, subdivLiftVertex_coe,
              subdivPoint_coe, he_up_len]
            have hds : dist (L.edgeSrc (subdivEdge L p hp)).1 s.1 =
                L.segParam (subdivEdge L p hp) s * L.edgeLen (subdivEdge L p hp) := by
              rw [← hs_eq, AffineMap.lineMap_apply_module, dist_eq_norm,
                show (L.edgeSrc (subdivEdge L p hp)).1 -
                    ((1 - L.segParam (subdivEdge L p hp) s) • (L.edgeSrc (subdivEdge L p hp)).1 +
                      L.segParam (subdivEdge L p hp) s • (L.edgeTgt (subdivEdge L p hp)).1) =
                  L.segParam (subdivEdge L p hp) s •
                    ((L.edgeSrc (subdivEdge L p hp)).1 - (L.edgeTgt (subdivEdge L p hp)).1) by
                  simp only [sub_smul, one_smul, smul_sub]; abel,
                norm_smul, Real.norm_of_nonneg hα.1.le, ← dist_eq_norm,
                ← L.edgeLen_def (subdivEdge L p hp)]
            rw [hds]; field_simp [hθ0.ne', (L.edgeLen_pos (subdivEdge L p hp)).ne']
          rw [he_up_src, he_up_tgt, hparam]
          refine ⟨fun x hxu hxv ↦ ?_, ?_, ?_⟩
          · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
              subdivLiftVertex_inj, subdivLiftVertex_ne_subdivNewVertex L p hp x, hxu, hxv,
              ↓reduceIte, mul_zero, add_zero]
          · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, ↓reduceIte,
              hup, hup.symm, huv_n]
            field_simp [hθ0.ne']; ring
          · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
              subdivLiftVertex_inj, ↓reduceIte, hvp, hup.symm, huv_n.symm]
            field_simp [hθ0.ne']; ring
        · have hs_pv : (subdivPoint L p hp s).1 ∈
              segment ℝ ((L.subdivide p hp).edgeSrc e_pv).1
                ((L.subdivide p hp).edgeTgt e_pv).1 := by
            rw [he_pv_src, he_pv_tgt, subdivPoint_coe, subdivNewVertex_coe, subdivLiftVertex_coe,
              ← hline, segment_right_iff hθ1]
            exact ⟨L.segParam (subdivEdge L p hp) s, ⟨hgt.le, hα.2.le⟩, hs_eq⟩
          rw [(L.subdivide p hp).interpWeight_of_mem_segment e_pv hs_pv]
          have hparam : (L.subdivide p hp).segParam e_pv (subdivPoint L p hp s) =
              (L.segParam (subdivEdge L p hp) s - L.segParam (subdivEdge L p hp) p) /
                (1 - L.segParam (subdivEdge L p hp) p) := by
            rw [(L.subdivide p hp).segParam_def, ite_eq_left hs_pv, he_pv_src, subdivNewVertex_coe,
              subdivPoint_coe, he_pv_len]
            have hds : dist p.1 s.1 =
                (L.segParam (subdivEdge L p hp) s - L.segParam (subdivEdge L p hp) p) *
                  L.edgeLen (subdivEdge L p hp) := by
              rw [← hline, ← hs_eq, AffineMap.lineMap_apply_module,
                AffineMap.lineMap_apply_module, dist_eq_norm,
                show ((1 - L.segParam (subdivEdge L p hp) p) • (L.edgeSrc (subdivEdge L p hp)).1 +
                    L.segParam (subdivEdge L p hp) p • (L.edgeTgt (subdivEdge L p hp)).1) -
                    ((1 - L.segParam (subdivEdge L p hp) s) • (L.edgeSrc (subdivEdge L p hp)).1 +
                      L.segParam (subdivEdge L p hp) s • (L.edgeTgt (subdivEdge L p hp)).1) =
                  (L.segParam (subdivEdge L p hp) s - L.segParam (subdivEdge L p hp) p) •
                    ((L.edgeSrc (subdivEdge L p hp)).1 - (L.edgeTgt (subdivEdge L p hp)).1) by
                  simp only [sub_smul, one_smul, smul_sub]; abel,
                norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hgt.le), ← dist_eq_norm,
                ← L.edgeLen_def (subdivEdge L p hp)]
            rw [hds]; field_simp [h1θ.ne', (L.edgeLen_pos (subdivEdge L p hp)).ne']
          rw [he_pv_src, he_pv_tgt, hparam]
          refine ⟨fun x hxu hxv ↦ ?_, ?_, ?_⟩
          · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
              subdivLiftVertex_inj, subdivLiftVertex_ne_subdivNewVertex L p hp x, hxu, hxv,
              ↓reduceIte, mul_zero, add_zero]
          · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
              subdivLiftVertex_inj, ↓reduceIte, hup, hvp.symm, huv_n]
            field_simp [h1θ.ne']; ring
          · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, ↓reduceIte,
              hvp, hvp.symm, huv_n.symm]
            field_simp [h1θ.ne']; ring
      · have hadj' : (L.subdivide p hp).graph.Adj
            (subdivLiftVertex L p hp (L.edgeSrc e)) (subdivLiftVertex L p hp (L.edgeTgt e)) :=
          Or.inr ⟨(L.edgeSrc e).2, (L.edgeTgt e).2, L.edge_adj e, fun h ↦
            hee₀ (Subtype.ext ((L.sym2_edgeSrc_edgeTgt e).symm.trans h))⟩
        let e' : (L.subdivide p hp).graph.edgeFinset :=
          ⟨s(subdivLiftVertex L p hp (L.edgeSrc e), subdivLiftVertex L p hp (L.edgeTgt e)),
            SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_edgeSet _).mpr hadj')⟩
        have ha'b' : lexLT (subdivLiftVertex L p hp (L.edgeSrc e)).1
            (subdivLiftVertex L p hp (L.edgeTgt e)).1 := L.edgeSrc_lexLT_edgeTgt e
        have he'_src : (L.subdivide p hp).edgeSrc e' = subdivLiftVertex L p hp (L.edgeSrc e) :=
          edgeSrc_mk_of_lexLT (L.subdivide p hp) _ ha'b'
        have he'_tgt : (L.subdivide p hp).edgeTgt e' = subdivLiftVertex L p hp (L.edgeTgt e) :=
          edgeTgt_mk_of_lexLT (L.subdivide p hp) _ ha'b'
        have he'_len : (L.subdivide p hp).edgeLen e' = L.edgeLen e := by
          rw [edgeLen_def, he'_src, he'_tgt, subdivLiftVertex_coe, subdivLiftVertex_coe,
            edgeLen_def]
        have hs_seg : s.1 ∈ segment ℝ (L.edgeSrc e).1 (L.edgeTgt e).1 :=
          openSegment_subset_segment ℝ _ _ he
        have hs_seg' : (subdivPoint L p hp s).1 ∈
            segment ℝ ((L.subdivide p hp).edgeSrc e').1 ((L.subdivide p hp).edgeTgt e').1 := by
          rw [he'_src, he'_tgt, subdivPoint_coe, subdivLiftVertex_coe, subdivLiftVertex_coe]
          exact hs_seg
        have hparam : (L.subdivide p hp).segParam e' (subdivPoint L p hp s) = L.segParam e s := by
          rw [(L.subdivide p hp).segParam_def, ite_eq_left hs_seg', L.segParam_def,
            ite_eq_left hs_seg, he'_src, subdivLiftVertex_coe, subdivPoint_coe, he'_len]
        rw [(L.subdivide p hp).interpWeight_of_mem_segment e' hs_seg',
          L.interpWeight_of_mem_segment e hs_seg, he'_src, he'_tgt, hparam]
        refine ⟨fun x _ _ ↦ by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
            subdivLiftVertex_inj], ?_, ?_⟩
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
            subdivLiftVertex_inj, (subdivLiftVertex_ne_subdivNewVertex L p hp _).symm, ↓reduceIte,
            mul_zero, add_zero, sub_zero]
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
            subdivLiftVertex_inj, (subdivLiftVertex_ne_subdivNewVertex L p hp _).symm, ↓reduceIte,
            mul_zero, add_zero, sub_zero]

/-- Exact Brownian-bridge variogram identity under one-point edge subdivision at `p`. -/
theorem subdivided_edgeBridgeVar_sum (L : LinearNetwork) (p : L.Point)
    (hp : p.1 ∉ (L.vertices : Set (EuclideanSpace ℝ (Fin 2)))) (s t : L.Point) :
    ∑ e' : (L.subdivide p hp).graph.edgeFinset,
        edgeBridgeVar (L.subdivide p hp) e' (subdivPoint L p hp s) (subdivPoint L p hp t) +
      L.segParam (subdivEdge L p hp) p * (1 - L.segParam (subdivEdge L p hp) p) *
        L.edgeLen (subdivEdge L p hp) *
        ((L.subdivide p hp).interpWeight (subdivPoint L p hp s) (subdivNewVertex L p hp) -
          (L.subdivide p hp).interpWeight (subdivPoint L p hp t) (subdivNewVertex L p hp)) ^ 2 =
      ∑ e : L.graph.edgeFinset, edgeBridgeVar L e s t := by
  classical
  have hθ := subdivEdge_param_mem_Ioo L p hp
  have hθ0 : 0 < L.segParam (subdivEdge L p hp) p := hθ.1
  have hθ1 : L.segParam (subdivEdge L p hp) p < 1 := hθ.2
  have h1θ : 0 < 1 - L.segParam (subdivEdge L p hp) p := sub_pos.mpr hθ1
  have hline : AffineMap.lineMap (L.edgeSrc (subdivEdge L p hp)).1
      (L.edgeTgt (subdivEdge L p hp)).1 (L.segParam (subdivEdge L p hp) p) = p.1 :=
    lineMap_of_segParam L (subdivEdge L p hp)
      (openSegment_subset_segment ℝ _ _ (subdivEdge_spec L p hp).1)
  have huv : (L.edgeSrc (subdivEdge L p hp)).1 ≠ (L.edgeTgt (subdivEdge L p hp)).1 :=
    fun h ↦ L.edgeSrc_ne_edgeTgt _ (Subtype.ext h)
  have hadj_up : (L.subdivide p hp).graph.Adj
      (subdivLiftVertex L p hp (L.edgeSrc (subdivEdge L p hp))) (subdivNewVertex L p hp) :=
    Or.inl (Or.inl rfl)
  have hadj_pv : (L.subdivide p hp).graph.Adj
      (subdivNewVertex L p hp) (subdivLiftVertex L p hp (L.edgeTgt (subdivEdge L p hp))) :=
    Or.inl (Or.inr rfl)
  let e_up : (L.subdivide p hp).graph.edgeFinset :=
    ⟨s(subdivLiftVertex L p hp (L.edgeSrc (subdivEdge L p hp)), subdivNewVertex L p hp),
      SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_edgeSet _).mpr hadj_up)⟩
  let e_pv : (L.subdivide p hp).graph.edgeFinset :=
    ⟨s(subdivNewVertex L p hp, subdivLiftVertex L p hp (L.edgeTgt (subdivEdge L p hp))),
      SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_edgeSet _).mpr hadj_pv)⟩
  have hlex_up : lexLT (subdivLiftVertex L p hp (L.edgeSrc (subdivEdge L p hp))).1
      (subdivNewVertex L p hp).1 := by
    rw [subdivLiftVertex_coe, subdivNewVertex_coe, ← hline]
    exact lexLT_lineMap_left (L.edgeSrc_lexLT_edgeTgt _) hθ0
  have hlex_pv : lexLT (subdivNewVertex L p hp).1
      (subdivLiftVertex L p hp (L.edgeTgt (subdivEdge L p hp))).1 := by
    rw [subdivNewVertex_coe, subdivLiftVertex_coe, ← hline]
    exact lexLT_lineMap_right (L.edgeSrc_lexLT_edgeTgt _) hθ1
  have he_up_src : (L.subdivide p hp).edgeSrc e_up =
      subdivLiftVertex L p hp (L.edgeSrc (subdivEdge L p hp)) :=
    edgeSrc_mk_of_lexLT (L.subdivide p hp) _ hlex_up
  have he_up_tgt : (L.subdivide p hp).edgeTgt e_up = subdivNewVertex L p hp :=
    edgeTgt_mk_of_lexLT (L.subdivide p hp) _ hlex_up
  have he_pv_src : (L.subdivide p hp).edgeSrc e_pv = subdivNewVertex L p hp :=
    edgeSrc_mk_of_lexLT (L.subdivide p hp) _ hlex_pv
  have he_pv_tgt : (L.subdivide p hp).edgeTgt e_pv =
      subdivLiftVertex L p hp (L.edgeTgt (subdivEdge L p hp)) :=
    edgeTgt_mk_of_lexLT (L.subdivide p hp) _ hlex_pv
  have he_up_len : (L.subdivide p hp).edgeLen e_up =
      L.segParam (subdivEdge L p hp) p * L.edgeLen (subdivEdge L p hp) := by
    rw [edgeLen_def, he_up_src, he_up_tgt, subdivLiftVertex_coe, subdivNewVertex_coe, edgeLen_def,
      ← hline, AffineMap.lineMap_apply_module, dist_eq_norm,
      show (L.edgeSrc (subdivEdge L p hp)).1 -
          ((1 - L.segParam (subdivEdge L p hp) p) • (L.edgeSrc (subdivEdge L p hp)).1 +
            L.segParam (subdivEdge L p hp) p • (L.edgeTgt (subdivEdge L p hp)).1) =
        L.segParam (subdivEdge L p hp) p •
          ((L.edgeSrc (subdivEdge L p hp)).1 - (L.edgeTgt (subdivEdge L p hp)).1) by
        simp only [sub_smul, one_smul, smul_sub]; abel,
      norm_smul, Real.norm_of_nonneg hθ0.le, ← dist_eq_norm]
  have he_pv_len : (L.subdivide p hp).edgeLen e_pv =
      (1 - L.segParam (subdivEdge L p hp) p) * L.edgeLen (subdivEdge L p hp) := by
    rw [edgeLen_def, he_pv_src, he_pv_tgt, subdivNewVertex_coe, subdivLiftVertex_coe, edgeLen_def,
      ← hline, AffineMap.lineMap_apply_module, dist_eq_norm,
      show ((1 - L.segParam (subdivEdge L p hp) p) • (L.edgeSrc (subdivEdge L p hp)).1 +
          L.segParam (subdivEdge L p hp) p • (L.edgeTgt (subdivEdge L p hp)).1) -
          (L.edgeTgt (subdivEdge L p hp)).1 =
        (1 - L.segParam (subdivEdge L p hp) p) •
          ((L.edgeSrc (subdivEdge L p hp)).1 - (L.edgeTgt (subdivEdge L p hp)).1) by
        simp only [sub_smul, one_smul, smul_sub]; abel,
      norm_smul, Real.norm_of_nonneg h1θ.le, ← dist_eq_norm]
  have heq_other : ∀ e : { e : L.graph.edgeFinset // e ≠ subdivEdge L p hp },
      edgeBridgeVar (L.subdivide p hp) (subdivEdgeEquiv L p hp (Sum.inl e))
        (subdivPoint L p hp s) (subdivPoint L p hp t) = edgeBridgeVar L e.1 s t := by
    rintro ⟨e, hne⟩
    have hsub_eq : subdivEdgeEquiv L p hp (Sum.inl ⟨e, hne⟩) =
        ⟨s(subdivLiftVertex L p hp (L.edgeSrc e), subdivLiftVertex L p hp (L.edgeTgt e)),
          (subdivEdgeEquiv L p hp (Sum.inl ⟨e, hne⟩)).2⟩ := Subtype.ext rfl
    have hsl : (L.subdivide p hp).edgeSrc (subdivEdgeEquiv L p hp (Sum.inl ⟨e, hne⟩)) =
        subdivLiftVertex L p hp (L.edgeSrc e) := by
      rw [hsub_eq]
      exact edgeSrc_mk_of_lexLT (L.subdivide p hp) _ (L.edgeSrc_lexLT_edgeTgt e)
    have htl : (L.subdivide p hp).edgeTgt (subdivEdgeEquiv L p hp (Sum.inl ⟨e, hne⟩)) =
        subdivLiftVertex L p hp (L.edgeTgt e) := by
      rw [hsub_eq]
      exact edgeTgt_mk_of_lexLT (L.subdivide p hp) _ (L.edgeSrc_lexLT_edgeTgt e)
    have hlen : (L.subdivide p hp).edgeLen (subdivEdgeEquiv L p hp (Sum.inl ⟨e, hne⟩)) =
        L.edgeLen e := by
      rw [edgeLen_def, hsl, htl, subdivLiftVertex_coe, subdivLiftVertex_coe, edgeLen_def]
    have hscale : ∀ q : L.Point,
        edgeBridgeScale (L.subdivide p hp) (subdivEdgeEquiv L p hp (Sum.inl ⟨e, hne⟩))
          (subdivPoint L p hp q) = edgeBridgeScale L e q := fun q ↦ by
      rw [edgeBridgeScale_def, edgeBridgeScale_def, hsl, htl, subdivPoint_coe,
        subdivLiftVertex_coe, subdivLiftVertex_coe, hlen]
    have hpar : ∀ q : L.Point,
        (L.subdivide p hp).segParam (subdivEdgeEquiv L p hp (Sum.inl ⟨e, hne⟩))
          (subdivPoint L p hp q) = L.segParam e q := fun q ↦ by
      rw [segParam_def, segParam_def, hsl, htl, subdivPoint_coe, subdivLiftVertex_coe,
        subdivLiftVertex_coe, hlen]
    rw [edgeBridgeVar_def, edgeBridgeVar_def]
    simp only [edgeBridgeCov_def, hscale, hpar]
  have hsum_split : ∑ e' : (L.subdivide p hp).graph.edgeFinset,
        edgeBridgeVar (L.subdivide p hp) e' (subdivPoint L p hp s) (subdivPoint L p hp t) =
      (∑ e : { e : L.graph.edgeFinset // e ≠ subdivEdge L p hp }, edgeBridgeVar L e.1 s t) +
        (edgeBridgeVar (L.subdivide p hp) e_up (subdivPoint L p hp s) (subdivPoint L p hp t) +
          edgeBridgeVar (L.subdivide p hp) e_pv (subdivPoint L p hp s) (subdivPoint L p hp t)) := by
    rw [← Equiv.sum_comp (subdivEdgeEquiv L p hp)
      (fun e' ↦ edgeBridgeVar (L.subdivide p hp) e' (subdivPoint L p hp s) (subdivPoint L p hp t))]
    rw [Fintype.sum_sum_type, Fin.sum_univ_two]
    have hinr0 : subdivEdgeEquiv L p hp (Sum.inr 0) = e_up := Subtype.ext rfl
    have hinr1 : subdivEdgeEquiv L p hp (Sum.inr 1) = e_pv := Subtype.ext rfl
    rw [hinr0, hinr1]
    congr 1; exact Finset.sum_congr rfl fun e _ ↦ heq_other e
  have hsum_orig : ∑ e : L.graph.edgeFinset, edgeBridgeVar L e s t =
      (∑ e : { e : L.graph.edgeFinset // e ≠ subdivEdge L p hp }, edgeBridgeVar L e.1 s t) +
        edgeBridgeVar L (subdivEdge L p hp) s t := by
    rw [← Finset.sum_erase_add Finset.univ (fun e ↦ edgeBridgeVar L e s t)
      (Finset.mem_univ (subdivEdge L p hp))]
    congr 1
    refine Finset.sum_bij (fun e he ↦ ⟨e, (Finset.mem_erase.mp he).1⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun b _ ↦ ⟨b.1, Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hsum_split, hsum_orig, add_assoc]; congr 1
  set e₀ := subdivEdge L p hp
  set θ := L.segParam e₀ p
  set u := L.edgeSrc e₀
  set v := L.edgeTgt e₀
  have hlen_pos : 0 < L.edgeLen e₀ := L.edgeLen_pos e₀
  have hseg_left_iff : ∀ q : L.Point, (q.1 ∈ segment ℝ u.1 p.1) ↔
      (q.1 ∈ segment ℝ u.1 v.1 ∧ L.segParam e₀ q ≤ θ) := fun q ↦ by
    rw [← hline, segment_left_iff hθ0]
    constructor
    · rintro ⟨α, ⟨hα0, hαθ⟩, hqa⟩
      have hqseg : q.1 ∈ segment ℝ u.1 v.1 := by
        rw [segment_eq_image_lineMap]; exact ⟨α, ⟨hα0, hαθ.trans hθ1.le⟩, hqa⟩
      have hα_eq : L.segParam e₀ q = α :=
        lineMap_inj huv ((lineMap_of_segParam L e₀ hqseg).trans hqa.symm)
      exact ⟨hqseg, hα_eq ▸ hαθ⟩
    · rintro ⟨hqseg, hqθ⟩
      exact ⟨L.segParam e₀ q, ⟨(L.segParam_mem_Icc e₀ q).1, hqθ⟩, lineMap_of_segParam L e₀ hqseg⟩
  have hseg_right_iff : ∀ q : L.Point, (q.1 ∈ segment ℝ p.1 v.1) ↔
      (q.1 ∈ segment ℝ u.1 v.1 ∧ θ ≤ L.segParam e₀ q) := fun q ↦ by
    rw [← hline, segment_right_iff hθ1]
    constructor
    · rintro ⟨α, ⟨hθα, hα1⟩, hqa⟩
      have hqseg : q.1 ∈ segment ℝ u.1 v.1 := by
        rw [segment_eq_image_lineMap]; exact ⟨α, ⟨hθ0.le.trans hθα, hα1⟩, hqa⟩
      have hα_eq : L.segParam e₀ q = α :=
        lineMap_inj huv ((lineMap_of_segParam L e₀ hqseg).trans hqa.symm)
      exact ⟨hqseg, hα_eq ▸ hθα⟩
    · rintro ⟨hqseg, hθq⟩
      exact ⟨L.segParam e₀ q, ⟨hθq, (L.segParam_mem_Icc e₀ q).2⟩, lineMap_of_segParam L e₀ hqseg⟩
  have hmem_up : ∀ q : L.Point,
      (subdivPoint L p hp q).1 ∈
        segment ℝ ((L.subdivide p hp).edgeSrc e_up).1 ((L.subdivide p hp).edgeTgt e_up).1 ↔
      q.1 ∈ segment ℝ u.1 p.1 := fun q ↦ by
    rw [he_up_src, he_up_tgt, subdivPoint_coe, subdivLiftVertex_coe, subdivNewVertex_coe]
  have hmem_pv : ∀ q : L.Point,
      (subdivPoint L p hp q).1 ∈
        segment ℝ ((L.subdivide p hp).edgeSrc e_pv).1 ((L.subdivide p hp).edgeTgt e_pv).1 ↔
      q.1 ∈ segment ℝ p.1 v.1 := fun q ↦ by
    rw [he_pv_src, he_pv_tgt, subdivPoint_coe, subdivNewVertex_coe, subdivLiftVertex_coe]
  have hpar_left : ∀ q : L.Point, q.1 ∈ segment ℝ u.1 p.1 →
      (L.subdivide p hp).segParam e_up (subdivPoint L p hp q) = L.segParam e₀ q / θ := by
    intro q hq
    have hq_uv := (hseg_left_iff q).mp hq
    rw [(L.subdivide p hp).segParam_def, ite_eq_left ((hmem_up q).mpr hq), he_up_src,
      subdivLiftVertex_coe, subdivPoint_coe, he_up_len]
    have hds : dist u.1 q.1 = L.segParam e₀ q * L.edgeLen e₀ := by
      have hline_q := lineMap_of_segParam L e₀ hq_uv.1
      rw [← hline_q, AffineMap.lineMap_apply_module, dist_eq_norm,
        show u.1 - ((1 - L.segParam e₀ q) • u.1 + L.segParam e₀ q • v.1) =
          L.segParam e₀ q • (u.1 - v.1) by simp only [sub_smul, one_smul, smul_sub]; abel,
        norm_smul, Real.norm_of_nonneg (L.segParam_mem_Icc e₀ q).1, ← dist_eq_norm,
        ← L.edgeLen_def e₀]
    rw [hds]; field_simp [hθ0.ne', hlen_pos.ne']
  have hpar_right : ∀ q : L.Point, q.1 ∈ segment ℝ p.1 v.1 →
      (L.subdivide p hp).segParam e_pv (subdivPoint L p hp q) =
        (L.segParam e₀ q - θ) / (1 - θ) := by
    intro q hq
    have hq_uv := (hseg_right_iff q).mp hq
    rw [(L.subdivide p hp).segParam_def, ite_eq_left ((hmem_pv q).mpr hq), he_pv_src,
      subdivNewVertex_coe, subdivPoint_coe, he_pv_len]
    have hds : dist p.1 q.1 = (L.segParam e₀ q - θ) * L.edgeLen e₀ := by
      have hline_q := lineMap_of_segParam L e₀ hq_uv.1
      rw [← hline, ← hline_q, AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module,
        dist_eq_norm,
        show ((1 - θ) • u.1 + θ • v.1) - ((1 - L.segParam e₀ q) • u.1 +
          L.segParam e₀ q • v.1) = (L.segParam e₀ q - θ) • (u.1 - v.1) by
          simp only [sub_smul, one_smul, smul_sub]; abel,
        norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hq_uv.2), ← dist_eq_norm,
        ← L.edgeLen_def e₀]
    rw [hds]; field_simp [h1θ.ne', hlen_pos.ne']
  have hw_pv : ∀ q : L.Point,
      (L.subdivide p hp).interpWeight (subdivPoint L p hp q) (subdivNewVertex L p hp) =
      if q.1 ∈ segment ℝ u.1 p.1 then L.segParam e₀ q / θ
      else if q.1 ∈ segment ℝ p.1 v.1 then (1 - L.segParam e₀ q) / (1 - θ) else 0 := by
    intro q
    by_cases hql : q.1 ∈ segment ℝ u.1 p.1
    · rw [ite_eq_left hql,
        (L.subdivide p hp).interpWeight_of_mem_segment e_up ((hmem_up q).mpr hql),
        he_up_src, he_up_tgt, hpar_left q hql]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
        (subdivLiftVertex_ne_subdivNewVertex L p hp u).symm, ↓reduceIte, mul_zero, zero_add,
        mul_one]
    · rw [ite_eq_right hql]; by_cases hqr : q.1 ∈ segment ℝ p.1 v.1
      · rw [ite_eq_left hqr,
          (L.subdivide p hp).interpWeight_of_mem_segment e_pv ((hmem_pv q).mpr hqr),
          he_pv_src, he_pv_tgt, hpar_right q hqr]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, ↓reduceIte,
          (subdivLiftVertex_ne_subdivNewVertex L p hp v).symm, mul_one, mul_zero, add_zero]
        field_simp [h1θ.ne']; ring
      · rw [ite_eq_right hqr]
        have hq_not_uv : q.1 ∉ segment ℝ u.1 v.1 := by
          intro hq_uv
          rcases le_total (L.segParam e₀ q) θ with hle | hle
          · exact hql ((hseg_left_iff q).mpr ⟨hq_uv, hle⟩)
          · exact hqr ((hseg_right_iff q).mpr ⟨hq_uv, hle⟩)
        rcases L.exists_vertex_or_unique_openSegment q with ⟨w, hw⟩ | ⟨e, he, _⟩
        · have hq'_v : subdivPoint L p hp q =
              (L.subdivide p hp).vertex (subdivLiftVertex L p hp w) :=
            Subtype.ext (congrArg (fun z : L.Point ↦ z.1) hw)
          rw [hq'_v, (L.subdivide p hp).interpWeight_vertex]
          simp only [Pi.single_apply, (subdivLiftVertex_ne_subdivNewVertex L p hp w).symm,
            ↓reduceIte]
        · have hee₀ : e ≠ e₀ := fun h ↦ hq_not_uv (by
            have hseg := openSegment_subset_segment ℝ _ _ he
            rwa [h] at hseg)
          have hadj' : (L.subdivide p hp).graph.Adj
              (subdivLiftVertex L p hp (L.edgeSrc e)) (subdivLiftVertex L p hp (L.edgeTgt e)) :=
            Or.inr ⟨(L.edgeSrc e).2, (L.edgeTgt e).2, L.edge_adj e, fun h ↦
              hee₀ (Subtype.ext ((L.sym2_edgeSrc_edgeTgt e).symm.trans h))⟩
          let e' : (L.subdivide p hp).graph.edgeFinset :=
            ⟨s(subdivLiftVertex L p hp (L.edgeSrc e), subdivLiftVertex L p hp (L.edgeTgt e)),
              SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_edgeSet _).mpr hadj')⟩
          have ha'b' : lexLT (subdivLiftVertex L p hp (L.edgeSrc e)).1
              (subdivLiftVertex L p hp (L.edgeTgt e)).1 := L.edgeSrc_lexLT_edgeTgt e
          have he'_src : (L.subdivide p hp).edgeSrc e' = subdivLiftVertex L p hp (L.edgeSrc e) :=
            edgeSrc_mk_of_lexLT (L.subdivide p hp) _ ha'b'
          have he'_tgt : (L.subdivide p hp).edgeTgt e' = subdivLiftVertex L p hp (L.edgeTgt e) :=
            edgeTgt_mk_of_lexLT (L.subdivide p hp) _ ha'b'
          rw [(L.subdivide p hp).interpWeight_of_mem_segment e' (by
              rw [he'_src, he'_tgt, subdivPoint_coe, subdivLiftVertex_coe, subdivLiftVertex_coe]
              exact openSegment_subset_segment ℝ _ _ he), he'_src, he'_tgt]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
            (subdivLiftVertex_ne_subdivNewVertex L p hp _).symm, ↓reduceIte, mul_zero, add_zero]
  have hcov_up_off : ∀ a b : L.Point, a.1 ∉ segment ℝ u.1 p.1 →
      edgeBridgeVar (L.subdivide p hp) e_up (subdivPoint L p hp a) (subdivPoint L p hp b) =
        if b.1 ∈ segment ℝ u.1 p.1 then (L.subdivide p hp).edgeLen e_up *
          ((L.subdivide p hp).segParam e_up (subdivPoint L p hp b) *
            (1 - (L.subdivide p hp).segParam e_up (subdivPoint L p hp b))) else 0 := fun a b ha ↦ by
    split_ifs with hb
    · rw [edgeBridgeVar_symm, edgeBridgeVar_of_mem_not_mem (L.subdivide p hp) e_up
        ((hmem_up b).mpr hb) ((hmem_up a).not.mpr ha)]
    · have ha' : edgeBridgeScale (L.subdivide p hp) e_up (subdivPoint L p hp a) = 0 := by
        rw [edgeBridgeScale_def, ite_eq_right ((hmem_up a).not.mpr ha)]
      have hb' : edgeBridgeScale (L.subdivide p hp) e_up (subdivPoint L p hp b) = 0 := by
        rw [edgeBridgeScale_def, ite_eq_right ((hmem_up b).not.mpr hb)]
      simp [edgeBridgeVar_def, edgeBridgeCov_def, ha', hb']
  have hcov_pv_off : ∀ a b : L.Point, a.1 ∉ segment ℝ p.1 v.1 →
      edgeBridgeVar (L.subdivide p hp) e_pv (subdivPoint L p hp a) (subdivPoint L p hp b) =
        if b.1 ∈ segment ℝ p.1 v.1 then (L.subdivide p hp).edgeLen e_pv *
          ((L.subdivide p hp).segParam e_pv (subdivPoint L p hp b) *
            (1 - (L.subdivide p hp).segParam e_pv (subdivPoint L p hp b))) else 0 := fun a b ha ↦ by
    split_ifs with hb
    · rw [edgeBridgeVar_symm, edgeBridgeVar_of_mem_not_mem (L.subdivide p hp) e_pv
        ((hmem_pv b).mpr hb) ((hmem_pv a).not.mpr ha)]
    · have ha' : edgeBridgeScale (L.subdivide p hp) e_pv (subdivPoint L p hp a) = 0 := by
        rw [edgeBridgeScale_def, ite_eq_right ((hmem_pv a).not.mpr ha)]
      have hb' : edgeBridgeScale (L.subdivide p hp) e_pv (subdivPoint L p hp b) = 0 := by
        rw [edgeBridgeScale_def, ite_eq_right ((hmem_pv b).not.mpr hb)]
      simp [edgeBridgeVar_def, edgeBridgeCov_def, ha', hb']
  have hcov_orig_off : ∀ a b : L.Point, a.1 ∉ segment ℝ u.1 v.1 →
      edgeBridgeVar L e₀ a b =
        if b.1 ∈ segment ℝ u.1 v.1 then L.edgeLen e₀ * (L.segParam e₀ b * (1 - L.segParam e₀ b))
        else 0 := fun a b ha ↦ by
    split_ifs with hb
    · exact (edgeBridgeVar_symm L e₀ a b).trans (edgeBridgeVar_of_mem_not_mem L e₀ hb ha)
    · have ha' : edgeBridgeScale L e₀ a = 0 := by rw [edgeBridgeScale_def, ite_eq_right ha]
      have hb' : edgeBridgeScale L e₀ b = 0 := by rw [edgeBridgeScale_def, ite_eq_right hb]
      simp [edgeBridgeVar_def, edgeBridgeCov_def, ha', hb']
  have hsub_seg : ∀ a b : L.Point,
      edgeBridgeVar (L.subdivide p hp) e_up (subdivPoint L p hp a) (subdivPoint L p hp b) +
      edgeBridgeVar (L.subdivide p hp) e_pv (subdivPoint L p hp a) (subdivPoint L p hp b) +
      θ * (1 - θ) * L.edgeLen e₀ *
        ((L.subdivide p hp).interpWeight (subdivPoint L p hp a) (subdivNewVertex L p hp) -
         (L.subdivide p hp).interpWeight (subdivPoint L p hp b) (subdivNewVertex L p hp)) ^ 2 =
      edgeBridgeVar L e₀ a b := by
    intro a b
    wlog hwa : a.1 ∉ segment ℝ u.1 v.1 generalizing a b
    · push Not at hwa
      by_cases hwb : b.1 ∈ segment ℝ u.1 v.1
      · wlog hab : L.segParam e₀ a ≤ L.segParam e₀ b generalizing a b
        · rw [edgeBridgeVar_symm (L.subdivide p hp) e_up,
            edgeBridgeVar_symm (L.subdivide p hp) e_pv, edgeBridgeVar_symm L e₀, sub_sq_comm]
          exact this b a hwb hwa (le_of_not_ge hab)
        rcases le_total (L.segParam e₀ b) θ with hbθ | hθb
        · have haθ : L.segParam e₀ a ≤ θ := hab.trans hbθ
          have hal := (hseg_left_iff a).mpr ⟨hwa, haθ⟩
          have hbl := (hseg_left_iff b).mpr ⟨hwb, hbθ⟩
          have har_pv : edgeBridgeVar (L.subdivide p hp) e_pv
              (subdivPoint L p hp a) (subdivPoint L p hp b) = 0 := by
            by_cases hap : a.1 = p.1
            · have ha_pv : subdivPoint L p hp a =
                  (L.subdivide p hp).vertex (subdivNewVertex L p hp) := Subtype.ext hap
              have ha_eq :=
                lineMap_inj huv ((lineMap_of_segParam L e₀ hwa).trans (hap.trans hline.symm))
              have hb_eq : L.segParam e₀ b = θ := le_antisymm hbθ (ha_eq ▸ hab)
              have hb_pv : subdivPoint L p hp b =
                  (L.subdivide p hp).vertex (subdivNewVertex L p hp) :=
                Subtype.ext (by
                  rw [subdivPoint_coe, ← lineMap_of_segParam L e₀ hwb, hb_eq, hline]; rfl)
              rw [ha_pv, hb_pv, edgeBridgeVar_vertex]
            · have har : a.1 ∉ segment ℝ p.1 v.1 := fun h ↦ hap <| by
                have ha_eq := le_antisymm haθ ((hseg_right_iff a).mp h).2
                rw [← lineMap_of_segParam L e₀ hwa, ha_eq, hline]
              rw [hcov_pv_off a b har]; split_ifs with hbr
              · rw [hpar_right b hbr, le_antisymm hbθ ((hseg_right_iff b).mp hbr).2,
                  sub_self, zero_div, zero_mul, mul_zero]
              · rfl
          rw [edgeBridgeVar_same_segment (L.subdivide p hp) e_up ((hmem_up a).mpr hal)
              ((hmem_up b).mpr hbl), har_pv, edgeBridgeVar_same_segment L e₀ hwa hwb,
            hpar_left a hal, hpar_left b hbl, he_up_len, hw_pv a, hw_pv b,
            ite_eq_left hal, ite_eq_left hbl, ← sub_div,
            abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hab) hθ0.le),
            abs_of_nonpos (sub_nonpos.mpr hab)]
          field_simp [hθ0.ne']; ring
        · rcases le_total (L.segParam e₀ a) θ with haθ | hθa
          · have hal := (hseg_left_iff a).mpr ⟨hwa, haθ⟩
            have hbr := (hseg_right_iff b).mpr ⟨hwb, hθb⟩
            have hup_val : edgeBridgeVar (L.subdivide p hp) e_up
                (subdivPoint L p hp a) (subdivPoint L p hp b) =
                θ * L.edgeLen e₀ * ((L.segParam e₀ a / θ) * (1 - L.segParam e₀ a / θ)) := by
              by_cases hbl : b.1 ∈ segment ℝ u.1 p.1
              · rw [edgeBridgeVar_same_segment (L.subdivide p hp) e_up ((hmem_up a).mpr hal)
                    ((hmem_up b).mpr hbl), hpar_left a hal, hpar_left b hbl,
                  le_antisymm ((hseg_left_iff b).mp hbl).2 hθb, div_self hθ0.ne', he_up_len,
                  abs_of_nonpos (sub_nonpos.mpr ((div_le_one hθ0).mpr haθ))]; ring
              · rw [edgeBridgeVar_of_mem_not_mem (L.subdivide p hp) e_up ((hmem_up a).mpr hal)
                    ((hmem_up b).not.mpr hbl), hpar_left a hal, he_up_len]
            have hpv_val : edgeBridgeVar (L.subdivide p hp) e_pv
                (subdivPoint L p hp a) (subdivPoint L p hp b) =
                (1 - θ) * L.edgeLen e₀ * (((L.segParam e₀ b - θ) / (1 - θ)) *
                  (1 - (L.segParam e₀ b - θ) / (1 - θ))) := by
              by_cases har : a.1 ∈ segment ℝ p.1 v.1
              · rw [edgeBridgeVar_same_segment (L.subdivide p hp) e_pv ((hmem_pv a).mpr har)
                    ((hmem_pv b).mpr hbr), hpar_right a har, hpar_right b hbr,
                  le_antisymm haθ ((hseg_right_iff a).mp har).2, sub_self, zero_div, zero_sub,
                  abs_neg, he_pv_len, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hθb) h1θ.le)]
              · rw [edgeBridgeVar_symm,
                  edgeBridgeVar_of_mem_not_mem (L.subdivide p hp) e_pv ((hmem_pv b).mpr hbr)
                    ((hmem_pv a).not.mpr har), hpar_right b hbr, he_pv_len]
            have hw_b : (L.subdivide p hp).interpWeight (subdivPoint L p hp b)
                (subdivNewVertex L p hp) = (1 - L.segParam e₀ b) / (1 - θ) := by
              rw [hw_pv b]; split_ifs with hbl
              · rw [le_antisymm ((hseg_left_iff b).mp hbl).2 hθb,
                  div_self hθ0.ne', div_self h1θ.ne']
              · rfl
            rw [hup_val, hpv_val, edgeBridgeVar_same_segment L e₀ hwa hwb, hw_pv a,
              ite_eq_left hal, hw_b, abs_of_nonpos (sub_nonpos.mpr hab)]
            field_simp [hθ0.ne', h1θ.ne']; ring
          · have har := (hseg_right_iff a).mpr ⟨hwa, hθa⟩
            have hbr := (hseg_right_iff b).mpr ⟨hwb, hθb⟩
            have hup_val : edgeBridgeVar (L.subdivide p hp) e_up
                (subdivPoint L p hp a) (subdivPoint L p hp b) = 0 := by
              by_cases hal : a.1 ∈ segment ℝ u.1 p.1
              · have ha_eq := le_antisymm ((hseg_left_iff a).mp hal).2 hθa
                have ha_pv : subdivPoint L p hp a =
                    (L.subdivide p hp).vertex (subdivNewVertex L p hp) :=
                  Subtype.ext (by
                    rw [subdivPoint_coe, ← lineMap_of_segParam L e₀ hwa, ha_eq, hline]; rfl)
                rw [ha_pv, edgeBridgeVar_def, edgeBridgeCov_vertex_left, edgeBridgeCov_vertex_left]
                by_cases hbl : b.1 ∈ segment ℝ u.1 p.1
                · have hb_eq := le_antisymm ((hseg_left_iff b).mp hbl).2 hθb
                  have hb_pv : subdivPoint L p hp b =
                      (L.subdivide p hp).vertex (subdivNewVertex L p hp) :=
                    Subtype.ext (by
                      rw [subdivPoint_coe, ← lineMap_of_segParam L e₀ hwb, hb_eq, hline]; rfl)
                  rw [hb_pv, edgeBridgeCov_vertex_left]; ring
                · have hb_sc :
                      edgeBridgeScale (L.subdivide p hp) e_up (subdivPoint L p hp b) = 0 := by
                    rw [edgeBridgeScale_def, ite_eq_right ((hmem_up b).not.mpr hbl)]
                  simp [edgeBridgeCov_def, hb_sc]
              · rw [hcov_up_off a b hal]; split_ifs with hbl
                · have hb_eq := le_antisymm ((hseg_left_iff b).mp hbl).2 hθb
                  have hb_pv : subdivPoint L p hp b =
                      (L.subdivide p hp).vertex (subdivNewVertex L p hp) :=
                    Subtype.ext (by
                      rw [subdivPoint_coe, ← lineMap_of_segParam L e₀ hwb, hb_eq, hline]; rfl)
                  rw [hb_pv, ← he_up_tgt, (L.subdivide p hp).segParam_vertex_tgt,
                    sub_self, mul_zero, mul_zero]
                · rfl
            have hw_a : (L.subdivide p hp).interpWeight (subdivPoint L p hp a)
                (subdivNewVertex L p hp) = (1 - L.segParam e₀ a) / (1 - θ) := by
              rw [hw_pv a]; split_ifs with hal
              · rw [le_antisymm ((hseg_left_iff a).mp hal).2 hθa,
                  div_self hθ0.ne', div_self h1θ.ne']
              · rfl
            have hw_b : (L.subdivide p hp).interpWeight (subdivPoint L p hp b)
                (subdivNewVertex L p hp) = (1 - L.segParam e₀ b) / (1 - θ) := by
              rw [hw_pv b]; split_ifs with hbl
              · rw [le_antisymm ((hseg_left_iff b).mp hbl).2 hθb,
                  div_self hθ0.ne', div_self h1θ.ne']
              · rfl
            rw [hup_val, edgeBridgeVar_same_segment (L.subdivide p hp) e_pv ((hmem_pv a).mpr har)
                ((hmem_pv b).mpr hbr), edgeBridgeVar_same_segment L e₀ hwa hwb,
              hpar_right a har, hpar_right b hbr, hw_a, hw_b, he_pv_len,
              show (L.segParam e₀ a - θ) / (1 - θ) - (L.segParam e₀ b - θ) / (1 - θ) =
                (L.segParam e₀ a - L.segParam e₀ b) / (1 - θ) by ring,
              abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hab) h1θ.le),
              abs_of_nonpos (sub_nonpos.mpr hab)]
            field_simp [h1θ.ne']; ring
      · rw [edgeBridgeVar_symm (L.subdivide p hp) e_up,
          edgeBridgeVar_symm (L.subdivide p hp) e_pv, edgeBridgeVar_symm L e₀, sub_sq_comm]
        exact this b a hwb
    · have hal : a.1 ∉ segment ℝ u.1 p.1 := fun h ↦ hwa ((hseg_left_iff a).mp h).1
      have har : a.1 ∉ segment ℝ p.1 v.1 := fun h ↦ hwa ((hseg_right_iff a).mp h).1
      rw [hcov_up_off a b hal, hcov_pv_off a b har, hcov_orig_off a b hwa, hw_pv a, hw_pv b,
        ite_eq_right hal, ite_eq_right har]
      by_cases hwb : b.1 ∈ segment ℝ u.1 v.1
      · rw [ite_eq_left hwb]
        rcases le_total (L.segParam e₀ b) θ with hbθ | hθb
        · have hbl := (hseg_left_iff b).mpr ⟨hwb, hbθ⟩
          by_cases hbp : b.1 = p.1
          · have hpar_b :=
              lineMap_inj huv ((lineMap_of_segParam L e₀ hwb).trans (hbp.trans hline.symm))
            have hbr := (hseg_right_iff b).mpr ⟨hwb, hpar_b.ge⟩
            simp only [hbl, hbr, ↓reduceIte, hpar_left b hbl, hpar_right b hbr, hpar_b,
              he_up_len, he_pv_len]
            field_simp [hθ0.ne', h1θ.ne']; ring
          · have hbr : b.1 ∉ segment ℝ p.1 v.1 := fun h ↦ hbp <| by
              rw [← lineMap_of_segParam L e₀ hwb,
                le_antisymm hbθ ((hseg_right_iff b).mp h).2, hline]
            simp only [hbl, hbr, ↓reduceIte, hpar_left b hbl, he_up_len]
            field_simp [hθ0.ne']; ring
        · have hbr := (hseg_right_iff b).mpr ⟨hwb, hθb⟩
          by_cases hbp : b.1 = p.1
          · have hpar_b :=
              lineMap_inj huv ((lineMap_of_segParam L e₀ hwb).trans (hbp.trans hline.symm))
            have hbl := (hseg_left_iff b).mpr ⟨hwb, hpar_b.le⟩
            simp only [hbl, hbr, ↓reduceIte, hpar_left b hbl, hpar_right b hbr, hpar_b,
              he_up_len, he_pv_len]
            field_simp [hθ0.ne', h1θ.ne']; ring
          · have hbl : b.1 ∉ segment ℝ u.1 p.1 := fun h ↦ hbp <| by
              rw [← lineMap_of_segParam L e₀ hwb,
                le_antisymm ((hseg_left_iff b).mp h).2 hθb, hline]
            simp only [hbl, hbr, ↓reduceIte, hpar_right b hbr, he_pv_len]
            field_simp [h1θ.ne']; ring
      · have hbl : b.1 ∉ segment ℝ u.1 p.1 := fun h ↦ hwb ((hseg_left_iff b).mp h).1
        have hbr : b.1 ∉ segment ℝ p.1 v.1 := fun h ↦ hwb ((hseg_right_iff b).mp h).1
        simp only [hwb, hbl, hbr, ↓reduceIte]; ring
  exact hsub_seg s t

end LinearNetwork

end Papers.arxiv_2602_15328

end
