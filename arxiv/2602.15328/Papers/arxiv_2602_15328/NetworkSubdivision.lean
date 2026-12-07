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

public import Papers.arxiv_2602_15328.SubdivisionVariogram

/-!
# Resistance Metric Invariance under Edge Subdivision

Proves that one-point edge subdivision `LinearNetwork.subdivide` preserves
`LinearNetwork.resistanceMetric` identically across all pairs of points, and deduces by finite
induction that on any finite subset `S : Finset L.Point`, `L.resistanceMetric` agrees with the
discrete electrical `effectiveResistance` of a subdivided linear network containing `S` in its
vertex set.

## Main declarations

* `LinearNetwork.subdivide_resistanceMetric`: invariance of `LinearNetwork.resistanceMetric` under
  one-point edge subdivision.
* `LinearNetwork.exists_subdivision_finset`: finite-point subdivision network preserving `carrier`,
  the tree property, and `resistanceMetric`.
* `LinearNetwork.resistanceMetric_eq_subdivision_effectiveResistance`: explicit agreement with
  discrete electrical `effectiveResistance` on arbitrary pairs of network points.

## Source correspondence

Section 2 (`\label{sec:preliminaries}`, line 285: finite-point edge subdivision coincidence with
discrete electrical resistance) of Alfredo Alegría,
*Non-Stationary Covariance Functions for Spatial Data on Linear Networks*
(`arXiv:2602.15328v2`, `main.tex`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2602_15328

open ElectricalNetwork
open scoped Matrix LinearNetwork

namespace LinearNetwork

private lemma mp_quadratic_eq_dotProduct {V : Type*} [Fintype V] [DecidableEq V]
    (N : ResistorNetwork V) {d φ : V → ℝ} (hφ : N.laplacianMatrix.mulVec φ = d) :
    d ⬝ᵥ N.laplacianMatrix.hermitianPseudoInverse.mulVec d = d ⬝ᵥ φ := by
  set LN := N.laplacianMatrix
  calc d ⬝ᵥ LN.hermitianPseudoInverse.mulVec d
      = LN.mulVec φ ⬝ᵥ LN.hermitianPseudoInverse.mulVec (LN.mulVec φ) := by rw [hφ]
    _ = φ ⬝ᵥ LN.mulVec (LN.hermitianPseudoInverse.mulVec (LN.mulVec φ)) := by
          have hvec : LN.mulVec φ = φ ᵥ* LN := by
            rw [← Matrix.vecMul_transpose, N.laplacianMatrix_transpose]
          nth_rw 1 [hvec]
          exact (Matrix.dotProduct_mulVec φ LN _).symm
    _ = φ ⬝ᵥ (LN * LN.hermitianPseudoInverse * LN).mulVec φ := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = φ ⬝ᵥ LN.mulVec φ := by
          rw [Matrix.mul_hermitianPseudoInverse_mul N.isHermitian_laplacianMatrix]
    _ = d ⬝ᵥ φ := by rw [hφ, dotProduct_comm]

/-- **One-point edge subdivision invariance of `resistanceMetric`.** -/
theorem subdivide_resistanceMetric (L : LinearNetwork) (p : L.Point)
    (hp : p.1 ∉ (L.vertices : Set (EuclideanSpace ℝ (Fin 2)))) (s t : L.Point) :
    (L.subdivide p hp).resistanceMetric (subdivPoint L p hp s) (subdivPoint L p hp t) =
      L.resistanceMetric s t := by
  set e₀ := subdivEdge L p hp
  set u := L.edgeSrc e₀
  set v := L.edgeTgt e₀
  set θ := L.segParam e₀ p
  have hθ := subdivEdge_param_mem_Ioo L p hp
  have hθ0 : 0 < θ := hθ.1
  have hθ1 : θ < 1 := hθ.2
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hline : AffineMap.lineMap u.1 v.1 θ = p.1 :=
    lineMap_of_segParam L e₀ (openSegment_subset_segment ℝ _ _ (subdivEdge_spec L p hp).1)
  let d : L.vertices → ℝ := L.interpWeight s - L.interpWeight t
  let d' : (L.subdivide p hp).vertices → ℝ :=
    (L.subdivide p hp).interpWeight (subdivPoint L p hp s) -
      (L.subdivide p hp).interpWeight (subdivPoint L p hp t)
  have hd_sum : ∑ x : L.vertices, d x = 0 := by
    simp_rw [d, Pi.sub_apply]
    rw [Finset.sum_sub_distrib, L.sum_interpWeight, L.sum_interpWeight, sub_self]
  obtain ⟨φ, hφ⟩ := (L.resistorNetwork.exists_netCurrent_eq_iff d).mpr fun ψ hψ ↦ by
    obtain ⟨c, hc⟩ := (L.resistorNetwork.netCurrent_eq_zero_iff_const_of_connected
      L.resistorNetwork_connected ψ).mp hψ
    simp_rw [hc, ← Finset.mul_sum, hd_sum, mul_zero]
  have hLφ : L.resistorNetwork.laplacianMatrix.mulVec φ = d := by
    rw [L.resistorNetwork.laplacianMatrix_mulVec_eq_netCurrent]; exact funext hφ
  let φ' : (L.subdivide p hp).vertices → ℝ := fun z ↦
    if hz : z.1 = p.1 then
      (1 - θ) * φ u + θ * φ v + θ * (1 - θ) * L.edgeLen e₀ * d' (subdivNewVertex L p hp)
    else φ ⟨z.1, (Finset.mem_insert.mp z.2).resolve_left hz⟩
  have hφ'_pv : φ' (subdivNewVertex L p hp) =
      (1 - θ) * φ u + θ * φ v + θ * (1 - θ) * L.edgeLen e₀ * d' (subdivNewVertex L p hp) :=
    dite_eq_left rfl
  have hφ'_lift : ∀ x : L.vertices, φ' (subdivLiftVertex L p hp x) = φ x := fun x ↦ by
    have hxp : x.1 ≠ p.1 := fun h ↦ hp (h ▸ x.2)
    change (if hz : x.1 = p.1 then _ else φ ⟨x.1, _⟩) = φ x
    exact dite_eq_right hxp
  have hws := subdivided_interpWeight_formulas L p hp s
  have hwt := subdivided_interpWeight_formulas L p hp t
  have hd'_other : ∀ x : L.vertices, x ≠ u → x ≠ v → d' (subdivLiftVertex L p hp x) = d x :=
    fun x hxu hxv ↦ by
      dsimp only [d', d, Pi.sub_apply]; rw [hws.1 x hxu hxv, hwt.1 x hxu hxv]
  have hd'_u : d' (subdivLiftVertex L p hp u) = d u - (1 - θ) * d' (subdivNewVertex L p hp) := by
    dsimp only [d', d, u, θ, e₀, Pi.sub_apply]; rw [hws.2.1, hwt.2.1]; ring
  have hd'_v : d' (subdivLiftVertex L p hp v) = d v - θ * d' (subdivNewVertex L p hp) := by
    dsimp only [d', d, v, θ, e₀, Pi.sub_apply]; rw [hws.2.2, hwt.2.2]; ring
  have hdist_up : dist (subdivLiftVertex L p hp u).1 (subdivNewVertex L p hp).1 =
      θ * L.edgeLen e₀ := by
    rw [subdivLiftVertex_coe, subdivNewVertex_coe, ← hline, AffineMap.lineMap_apply_module,
      dist_eq_norm,
      show u.1 - ((1 - θ) • u.1 + θ • v.1) = θ • (u.1 - v.1) by
        simp only [sub_smul, one_smul, smul_sub]; abel,
      norm_smul, Real.norm_of_nonneg hθ0.le, ← dist_eq_norm, ← L.edgeLen_def e₀]
  have hdist_pv : dist (subdivNewVertex L p hp).1 (subdivLiftVertex L p hp v).1 =
      (1 - θ) * L.edgeLen e₀ := by
    rw [subdivNewVertex_coe, subdivLiftVertex_coe, ← hline, AffineMap.lineMap_apply_module,
      dist_eq_norm,
      show ((1 - θ) • u.1 + θ • v.1) - v.1 = (1 - θ) • (u.1 - v.1) by
        simp only [sub_smul, one_smul, smul_sub]; abel,
      norm_smul, Real.norm_of_nonneg h1θ.le, ← dist_eq_norm, ← L.edgeLen_def e₀]
  have hcon_pv : ∀ z : (L.subdivide p hp).vertices,
      (L.subdivide p hp).conductance (subdivNewVertex L p hp) z =
      if z = subdivLiftVertex L p hp u then (θ * L.edgeLen e₀)⁻¹
      else if z = subdivLiftVertex L p hp v then ((1 - θ) * L.edgeLen e₀)⁻¹ else 0 := by
    intro z
    by_cases hzu : z = subdivLiftVertex L p hp u
    · subst hzu
      have hadj : (L.subdivide p hp).graph.Adj
          (subdivNewVertex L p hp) (subdivLiftVertex L p hp u) :=
        Or.inl (Or.inl (Sym2.eq_swap (a := p.1) (b := u.1)))
      rw [ite_eq_left rfl, (L.subdivide p hp).conductance_of_adj hadj, dist_comm, hdist_up]
    · rw [ite_eq_right hzu]; by_cases hzv : z = subdivLiftVertex L p hp v
      · subst hzv
        have hadj : (L.subdivide p hp).graph.Adj
            (subdivNewVertex L p hp) (subdivLiftVertex L p hp v) := Or.inl (Or.inr rfl)
        rw [ite_eq_left rfl, (L.subdivide p hp).conductance_of_adj hadj, hdist_pv]
      · rw [ite_eq_right hzv, (L.subdivide p hp).conductance_of_not_adj]
        intro h
        rcases (subdivideGraph_adj L p hp (subdivNewVertex L p hp) z).mp h with (h | h) | ⟨hpv, _⟩
        · rcases Sym2.eq_iff.mp h with ⟨ha, _⟩ | ⟨_, hb⟩
          · exact hp ((subdivNewVertex_coe L p hp ▸ ha) ▸ u.2)
          · exact hzu (Subtype.ext hb)
        · rcases Sym2.eq_iff.mp h with ⟨_, hb⟩ | ⟨ha, _⟩
          · exact hzv (Subtype.ext hb)
          · exact hp ((subdivNewVertex_coe L p hp ▸ ha) ▸ v.2)
        · exact hp hpv
  have hcon_other : ∀ x y : L.vertices,
      (L.subdivide p hp).conductance (subdivLiftVertex L p hp x) (subdivLiftVertex L p hp y) =
        if s(x, y) = e₀.1 then 0 else L.conductance x y := fun x y ↦ by
    by_cases hxy : s(x, y) = e₀.1
    · rw [ite_eq_left hxy, (L.subdivide p hp).conductance_of_not_adj]
      intro h
      rcases (subdivideGraph_adj L p hp (subdivLiftVertex L p hp x)
          (subdivLiftVertex L p hp y)).mp h with (h | h) | ⟨_, _, _, hne⟩
      · rcases Sym2.eq_iff.mp h with ⟨_, hb⟩ | ⟨ha, _⟩
        · exact hp (hb.symm ▸ y.2)
        · exact hp (ha.symm ▸ x.2)
      · rcases Sym2.eq_iff.mp h with ⟨ha, _⟩ | ⟨_, hb⟩
        · exact hp (ha.symm ▸ x.2)
        · exact hp (hb.symm ▸ y.2)
      · exact hne hxy
    · rw [ite_eq_right hxy]
      by_cases hadj : L.graph.Adj x y
      · have hadj' : (L.subdivide p hp).graph.Adj
            (subdivLiftVertex L p hp x) (subdivLiftVertex L p hp y) :=
          Or.inr ⟨x.2, y.2, hadj, hxy⟩
        rw [(L.subdivide p hp).conductance_of_adj hadj', L.conductance_of_adj hadj]; rfl
      · rw [(L.subdivide p hp).conductance_of_not_adj, L.conductance_of_not_adj hadj]
        intro h
        rcases (subdivideGraph_adj L p hp (subdivLiftVertex L p hp x)
            (subdivLiftVertex L p hp y)).mp h with (h | h) | ⟨_, _, hadj', _⟩
        · rcases Sym2.eq_iff.mp h with ⟨_, hb⟩ | ⟨ha, _⟩
          · exact hp (hb.symm ▸ y.2)
          · exact hp (ha.symm ▸ x.2)
        · rcases Sym2.eq_iff.mp h with ⟨ha, _⟩ | ⟨_, hb⟩
          · exact hp (ha.symm ▸ x.2)
          · exact hp (hb.symm ▸ y.2)
        · exact hadj hadj'
  have hnet_split : ∀ g : (L.subdivide p hp).vertices → ℝ,
      ∑ z : (L.subdivide p hp).vertices, g z =
        g (subdivNewVertex L p hp) + ∑ y : L.vertices, g (subdivLiftVertex L p hp y) := fun g ↦ by
    have hsplit : (Finset.univ : Finset (L.subdivide p hp).vertices) =
        insert (subdivNewVertex L p hp) (Finset.univ.image (subdivLiftVertex L p hp)) := by
      ext z; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
      rcases Finset.mem_insert.mp z.2 with hz | hz
      · exact Or.inl (Subtype.ext hz)
      · exact Or.inr ⟨⟨z.1, hz⟩, Subtype.ext rfl⟩
    rw [hsplit, Finset.sum_insert (fun h ↦ by
        rcases Finset.mem_image.mp h with ⟨y, _, hy⟩
        exact subdivLiftVertex_ne_subdivNewVertex L p hp y hy),
      Finset.sum_image (fun a _ b _ h ↦ subdivLiftVertex_injective L p hp h)]
  have hnet_pv :
      (L.subdivide p hp).resistorNetwork.netCurrent φ' (subdivNewVertex L p hp) =
        d' (subdivNewVertex L p hp) := by
    rw [ResistorNetwork.netCurrent_apply, hnet_split,
      (L.subdivide p hp).resistorNetwork_conductance, (L.subdivide p hp).conductance_self,
      zero_mul, zero_add]
    have hterm : ∀ y : L.vertices,
        (L.subdivide p hp).resistorNetwork.conductance (subdivNewVertex L p hp)
          (subdivLiftVertex L p hp y) * (φ' (subdivNewVertex L p hp) -
            φ' (subdivLiftVertex L p hp y)) =
        (if y = u then (θ * L.edgeLen e₀)⁻¹ * (φ' (subdivNewVertex L p hp) - φ u) else 0) +
        (if y = v then ((1 - θ) * L.edgeLen e₀)⁻¹ *
          (φ' (subdivNewVertex L p hp) - φ v) else 0) := fun y ↦ by
      rw [(L.subdivide p hp).resistorNetwork_conductance, hcon_pv, hφ'_lift]
      simp only [subdivLiftVertex_inj]
      by_cases hyu : y = u
      · subst hyu
        rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (L.edgeSrc_ne_edgeTgt e₀), add_zero]
      · by_cases hyv : y = v
        · subst hyv
          rw [ite_eq_right hyu, ite_eq_right hyu, ite_eq_left rfl, ite_eq_left rfl, zero_add]
        · rw [ite_eq_right hyu, ite_eq_right hyu, ite_eq_right hyv, ite_eq_right hyv,
            zero_mul, zero_add]
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hφ'_pv]; field_simp [hθ0.ne', h1θ.ne', (L.edgeLen_pos e₀).ne']; ring
  have hnet_lift : ∀ x : L.vertices,
      (L.subdivide p hp).resistorNetwork.netCurrent φ' (subdivLiftVertex L p hp x) =
        d' (subdivLiftVertex L p hp x) := by
    intro x
    rw [ResistorNetwork.netCurrent_apply, hnet_split]
    simp_rw [(L.subdivide p hp).resistorNetwork_conductance,
      (L.subdivide p hp).conductance_symm _ (subdivNewVertex L p hp), hcon_pv, hcon_other,
      hφ'_lift]
    have hbase : ∑ y : L.vertices, (if s(x, y) = e₀.1 then 0 else L.conductance x y) *
        (φ x - φ y) = d x - ∑ y : L.vertices,
          (if s(x, y) = e₀.1 then L.conductance x y * (φ x - φ y) else 0) := by
      rw [← hφ x, ResistorNetwork.netCurrent_apply, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [L.resistorNetwork_conductance]
      split_ifs <;> simp
    rw [hbase]
    by_cases hxu : x = u
    · subst hxu
      have hv_ne : u ≠ v := L.edgeSrc_ne_edgeTgt e₀
      have hsub_u : ∑ y : L.vertices,
          (if s(u, y) = e₀.1 then L.conductance u y * (φ u - φ y) else 0) =
          (L.edgeLen e₀)⁻¹ * (φ u - φ v) := by
        rw [Finset.sum_eq_single v]
        · rw [ite_eq_left (L.sym2_edgeSrc_edgeTgt e₀), L.conductance_of_adj (L.edge_adj e₀),
            ← L.edgeLen_def e₀]
        · intro y _ hy
          refine ite_eq_right fun h ↦ ?_
          have he' : s(u, y) = s(u, v) := by rw [h, L.sym2_edgeSrc_edgeTgt e₀]
          rcases Sym2.eq_iff.mp he' with ⟨_, hy'⟩ | ⟨huv', _⟩
          · exact hy hy'
          · exact hv_ne huv'
        · intro h; exact absurd (Finset.mem_univ v) h
      rw [hsub_u, ite_eq_left rfl, hφ'_pv, hd'_u]
      field_simp [hθ0.ne', (L.edgeLen_pos e₀).ne']; ring
    · by_cases hxv : x = v
      · subst hxv
        have hu_ne : v ≠ u := (L.edgeSrc_ne_edgeTgt e₀).symm
        have hsub_v : ∑ y : L.vertices,
            (if s(v, y) = e₀.1 then L.conductance v y * (φ v - φ y) else 0) =
            (L.edgeLen e₀)⁻¹ * (φ v - φ u) := by
          rw [Finset.sum_eq_single u]
          · rw [ite_eq_left (by rw [Sym2.eq_swap, L.sym2_edgeSrc_edgeTgt e₀]),
              L.conductance_of_adj (L.edge_adj e₀).symm, dist_comm, ← L.edgeLen_def e₀]
          · intro y _ hy
            refine ite_eq_right fun h ↦ ?_
            have he' : s(v, y) = s(u, v) := by rw [h, L.sym2_edgeSrc_edgeTgt e₀]
            rcases Sym2.eq_iff.mp he' with ⟨hvu, _⟩ | ⟨_, hyu⟩
            · exact hu_ne hvu
            · exact hy hyu
          · intro h; exact absurd (Finset.mem_univ u) h
        rw [hsub_v, ite_eq_right ((subdivLiftVertex_inj L p hp v u).not.mpr hxu),
          ite_eq_left rfl, hφ'_pv, hd'_v]
        field_simp [h1θ.ne', (L.edgeLen_pos e₀).ne']; ring
      · have hsub_o : ∑ y : L.vertices,
            (if s(x, y) = e₀.1 then L.conductance x y * (φ x - φ y) else 0) = 0 := by
          refine Finset.sum_eq_zero fun y _ ↦ ite_eq_right fun h ↦ ?_
          have he' : s(x, y) = s(u, v) := by rw [h, L.sym2_edgeSrc_edgeTgt e₀]
          rcases Sym2.eq_iff.mp he' with ⟨hx, _⟩ | ⟨hx, _⟩ <;> [exact hxu hx; exact hxv hx]
        rw [hsub_o, ite_eq_right ((subdivLiftVertex_inj L p hp x u).not.mpr hxu),
          ite_eq_right ((subdivLiftVertex_inj L p hp x v).not.mpr hxv), zero_mul, zero_add,
          sub_zero, hd'_other x hxu hxv]
  have hL'φ' : (L.subdivide p hp).resistorNetwork.laplacianMatrix.mulVec φ' = d' := by
    rw [(L.subdivide p hp).resistorNetwork.laplacianMatrix_mulVec_eq_netCurrent]
    ext z
    rcases Finset.mem_insert.mp z.2 with hzp | hzv
    · rw [show z = subdivNewVertex L p hp from Subtype.ext hzp, hnet_pv]
    · rw [show z = subdivLiftVertex L p hp ⟨z.1, hzv⟩ from rfl, hnet_lift ⟨z.1, hzv⟩]
  have hmp' : d' ⬝ᵥ (L.subdivide p hp).resistorNetwork.laplacianMatrix.hermitianPseudoInverse.mulVec
        d' =
      d ⬝ᵥ L.resistorNetwork.laplacianMatrix.hermitianPseudoInverse.mulVec d +
        θ * (1 - θ) * L.edgeLen e₀ * (d' (subdivNewVertex L p hp)) ^ 2 := by
    rw [mp_quadratic_eq_dotProduct (L.subdivide p hp).resistorNetwork hL'φ',
      mp_quadratic_eq_dotProduct L.resistorNetwork hLφ]
    simp only [dotProduct]
    rw [hnet_split, hφ'_pv]
    have hsum_d' : ∑ x : L.vertices,
        d' (subdivLiftVertex L p hp x) * φ' (subdivLiftVertex L p hp x) =
        (∑ x : L.vertices, d x * φ x) - (1 - θ) * d' (subdivNewVertex L p hp) * φ u -
          θ * d' (subdivNewVertex L p hp) * φ v := by
      have hterm : ∀ x : L.vertices,
          d' (subdivLiftVertex L p hp x) * φ' (subdivLiftVertex L p hp x) = d x * φ x -
          (if x = u then (1 - θ) * d' (subdivNewVertex L p hp) * φ u else 0) -
          (if x = v then θ * d' (subdivNewVertex L p hp) * φ v else 0) := fun x ↦ by
        rw [hφ'_lift]
        by_cases hxu : x = u
        · subst hxu
          rw [hd'_u, ite_eq_left rfl, ite_eq_right (L.edgeSrc_ne_edgeTgt e₀)]; ring
        · by_cases hxv : x = v
          · subst hxv
            rw [hd'_v, ite_eq_right hxu, ite_eq_left rfl]; ring
          · rw [hd'_other x hxu hxv, ite_eq_right hxu, ite_eq_right hxv]; ring
      simp only [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsum_d']; ring
  rw [(L.subdivide p hp).resistanceMetric_eq, L.resistanceMetric_eq]
  change d' ⬝ᵥ _ + _ = d ⬝ᵥ _ + _
  rw [hmp', add_assoc, ← subdivided_edgeBridgeVar_sum L p hp s t]
  dsimp only [d', θ, e₀, Pi.sub_apply]
  ring

/-- **Finite-point subdivision theorem (Section 2, line 285):** for any finite subset
`S : Finset L.Point`, there exists a subdivided `LinearNetwork` `L'` with the same carrier `ℝ²`
set whose vertex set contains `L.vertices ∪ S`, preserving trees and agreeing with
`L.resistanceMetric` everywhere — in particular coinciding with discrete electrical
`effectiveResistance` on all points of `S`. -/
theorem exists_subdivision_finset (L : LinearNetwork) (S : Finset L.Point) :
    ∃ (L' : LinearNetwork) (hcar : L'.carrier = L.carrier),
      ((L.vertices : Set (EuclideanSpace ℝ (Fin 2))) ⊆ L'.vertices) ∧
      (∀ s ∈ S, s.1 ∈ L'.vertices) ∧
      (L.graph.IsTree → L'.graph.IsTree) ∧
      (∀ s t : L.Point, L'.resistanceMetric ⟨s.1, hcar.symm ▸ s.2⟩ ⟨t.1, hcar.symm ▸ t.2⟩ =
        L.resistanceMetric s t) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨L, rfl, Set.Subset.rfl, fun _ h ↦ absurd h (Finset.notMem_empty _), id, fun _ _ ↦ rfl⟩
  | @insert a S _ ih =>
    obtain ⟨L₁, hcar₁, hv₁, hS₁, htree₁, hres₁⟩ := ih
    by_cases ha : a.1 ∈ L₁.vertices
    · refine ⟨L₁, hcar₁, hv₁, fun s hs ↦ ?_, htree₁, hres₁⟩
      rcases Finset.mem_insert.mp hs with rfl | hs'
      · exact ha
      · exact hS₁ s hs'
    · let a₁ : L₁.Point := ⟨a.1, hcar₁.symm ▸ a.2⟩
      let L₂ := L₁.subdivide a₁ ha
      have hcar₂ : L₂.carrier = L.carrier := (L₁.subdivide_carrier a₁ ha).trans hcar₁
      refine ⟨L₂, hcar₂, hv₁.trans fun x hx ↦ Finset.mem_insert_of_mem hx, fun s hs ↦ ?_,
        fun ht ↦ L₁.subdivide_isTree a₁ ha (htree₁ ht), fun s t ↦ ?_⟩
      · rcases Finset.mem_insert.mp hs with rfl | hs'
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (hS₁ s hs')
      · have hstep := L₁.subdivide_resistanceMetric a₁ ha
          ⟨s.1, hcar₁.symm ▸ s.2⟩ ⟨t.1, hcar₁.symm ▸ t.2⟩
        exact hstep.trans (hres₁ s t)

/-- On any pair of points `s, t`, `L.resistanceMetric s t` equals the discrete electrical
`effectiveResistance` of a subdivided `LinearNetwork` containing `{s, t}` in its vertex set. -/
theorem resistanceMetric_eq_subdivision_effectiveResistance (L : LinearNetwork) (s t : L.Point) :
    ∃ (L' : LinearNetwork) (u v : L'.vertices),
      u.1 = s.1 ∧ v.1 = t.1 ∧ L'.carrier = L.carrier ∧
      (L.graph.IsTree → L'.graph.IsTree) ∧
      L.resistanceMetric s t = L'.resistorNetwork.effectiveResistance u v := by
  obtain ⟨L', hcar, _, hS, htree, hres⟩ := L.exists_subdivision_finset {s, t}
  let u : L'.vertices := ⟨s.1, hS s (by simp)⟩
  let v : L'.vertices := ⟨t.1, hS t (by simp)⟩
  refine ⟨L', u, v, rfl, rfl, hcar, htree, ?_⟩
  rw [← hres s t]
  exact L'.resistanceMetric_vertex u v

end LinearNetwork

end Papers.arxiv_2602_15328

end
