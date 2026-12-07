module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philippe Mullhaupt, "An A-B-C Coordinate
   Encoding for Exact Boundary-Cycle Extraction on Hexagonal Lattices", arXiv:2610.25451,
   https://arxiv.org/abs/2610.25451. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_25451.HoleFilling
import TauCeti.Topology.ConnectedComponents

/-!
# Bounded Holes and the Euler-Type Boundary Cycle Count Formula

Formalization of bounded complementary connected components (`holes`), planar topological
connectedness of the bounded and unbounded regions of `ℂ \ voronoiUnion D`, pairwise disjointness
of the embedded `TauCeti.IsJordanCurve` boundary cycles, and Corollary
equating the number of extracted boundary cycles $m$ to the number $c$ of connected components of
the selected hexagonal region plus the number $h$ of bounded holes in its complement:
$$m = c + h.$$

## Main declarations

- `holeCells`, `holes`, `holeCount`, `mem_holes_iff`: bounded complementary connected components
  inside `boundingBox D` and total hole count $h$.
- `boundaryCycleCount_eq_components_add_holes`: exact partition of all boundary cycle orbits into
  outer component boundary cycles and reversed hole-boundary cycles, proving $m = c + h$ for
  every finite cell set $R \subset \mathbb{Z}^2$.
- `holeVoronoiRegion`, `unboundedComplVoronoiRegion`,
  `natCard_bounded_connectedComponents_compl_voronoiUnion_eq`,
  `boundaryCycleCount_eq_voronoi_components_add_bounded_holes`: topological identification of
  $c$ and $h$ with the connected components of `voronoiUnion D` and the bounded connected
  components of `ℂ \ voronoiUnion D`.
- `isJordanCurve_hexCycleCurve_of_mem_bdryOrbitReps`,
  `pairwiseDisjoint_hexCycleCurve_bdryOrbitReps`: pairwise-disjoint Jordan-curve embedding of all
  extracted boundary cycles in $\mathbb{C}$.

## Source correspondence

- `hexagones_boundary.tex` (`arXiv:2610.25451`), Section "Boundary
  cancellation and cycle decomposition", Corollary: `holeCells`, `holes`,
  `holeCount`, `boundaryCycleCount_eq_components_add_holes`,
  `boundaryCycleCount_eq_voronoi_components_add_bounded_holes`,
  `isJordanCurve_hexCycleCurve_of_mem_bdryOrbitReps`,
  `pairwiseDisjoint_hexCycleCurve_bdryOrbitReps`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_25451

section HolesAndCycleCountFormula

/-- Complementary lattice sites inside `boundingBox D` that cannot reach the unbounded exterior. -/
noncomputable def holeCells (D : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  (boundingBox D \ D) \ outerCompl D D

/-- The finite set of bounded complementary connected components (holes) of `D`. -/
noncomputable def holes (D : Finset (ℤ × ℤ)) : Finset (Finset (ℤ × ℤ)) :=
  (holeCells D).image (ProbabilityTheory.primalComp (boundingBox D \ D))

/-- The number $h$ of bounded holes in the complement of the selected cell set $R$. -/
noncomputable def holeCount (R : Finset (ℤ × ℤ)) : ℕ :=
  (holes (R.image staggeredToTri)).card

theorem mem_holes_iff {D H : Finset (ℤ × ℤ)} :
    H ∈ holes D ↔ ∃ v ∈ holeCells D, ProbabilityTheory.primalComp (boundingBox D \ D) v = H := by
  simp [holes]

private lemma holes_subset_holeCells {D H : Finset (ℤ × ℤ)} (hH : H ∈ holes D) :
    H ⊆ holeCells D := by
  obtain ⟨v, hv, rfl⟩ := mem_holes_iff.mp hH
  intro u hu
  rw [holeCells, Finset.mem_sdiff] at hv ⊢
  refine ⟨primalComp_subset v hu, fun hu_out ↦ hv.2 ?_⟩
  have heq : ProbabilityTheory.primalComp (boundingBox D \ D) v =
      ProbabilityTheory.primalComp (boundingBox D \ D) u := (primalComp_eq_of_mem hu).symm
  have hv_mem : v ∈ ProbabilityTheory.primalComp (boundingBox D \ D) u := by
    rw [← heq]; exact mem_primalComp_self hv.1
  obtain ⟨_, w, hw⟩ := ProbabilityTheory.mem_primalComp_iff.mp hv_mem
  rw [outerCompl_def] at hu_out
  obtain ⟨_, w₀, hw₀⟩ := ProbabilityTheory.mem_primalComp_iff.mp hu_out
  rw [outerCompl_def]
  refine ProbabilityTheory.mem_primalComp_iff.mpr ⟨hv.1, w₀.append w, fun q hq ↦ ?_⟩
  rw [SimpleGraph.Walk.support_append] at hq
  rcases List.mem_append.mp hq with h1 | h2
  · exact hw₀ q h1
  · exact hw q (List.mem_of_mem_tail h2)

private lemma holes_strictlyInsideBox {D H : Finset (ℤ × ℤ)} (hH : H ∈ holes D) :
    ∀ v ∈ H, max v.1.natAbs v.2.natAbs ≤ boundRadius D - 1 := by
  intro v hv
  have hv_hc := holes_subset_holeCells hH hv
  rw [holeCells, Finset.mem_sdiff, Finset.mem_sdiff, mem_boundingBox_iff] at hv_hc
  by_contra hnot
  have hper : max v.1.natAbs v.2.natAbs = boundRadius D := by omega
  exact hv_hc.2 (perimeter_mem_outerCompl
    (fun u hu ↦ by have := strictlyInsideBox_of_mem_D hu; omega) hper)

private lemma holes_nonempty {D H : Finset (ℤ × ℤ)} (hH : H ∈ holes D) : H.Nonempty := by
  obtain ⟨v, hv, rfl⟩ := mem_holes_iff.mp hH
  exact ⟨v, mem_primalComp_self (Finset.mem_sdiff.mp hv).1⟩

private lemma holes_connected {D H : Finset (ℤ × ℤ)} (hH : H ∈ holes D) :
    ProbabilityTheory.IsPrimalConnected (H : Set (ℤ × ℤ)) := by
  obtain ⟨v, _, rfl⟩ := mem_holes_iff.mp hH
  exact primalComp_connected v

private lemma holes_pairwise_disjoint {D H₁ H₂ : Finset (ℤ × ℤ)}
    (hH₁ : H₁ ∈ holes D) (hH₂ : H₂ ∈ holes D) (hne : H₁ ≠ H₂) :
    Disjoint H₁ H₂ := by
  obtain ⟨v₁, _, rfl⟩ := mem_holes_iff.mp hH₁
  obtain ⟨v₂, _, rfl⟩ := mem_holes_iff.mp hH₂
  rw [Finset.disjoint_left]
  intro u hu₁ hu₂
  exact hne ((primalComp_eq_of_mem hu₁).symm.trans (primalComp_eq_of_mem hu₂))

private lemma isHexJordanDomain_component {D C : Finset (ℤ × ℤ)} (hC : C ∈ selectedComponents D) :
    ProbabilityTheory.IsHexJordanDomain (fillHoles D C) :=
  isHexJordanDomain_fillHoles (selectedComponents_nonempty hC) (selectedComponents_connected hC)
    (fun v hv ↦ by have := strictlyInsideBox_of_mem_D (selectedComponents_subset hC hv); omega)

private lemma isHexJordanDomain_hole {D H : Finset (ℤ × ℤ)} (hH : H ∈ holes D) :
    ProbabilityTheory.IsHexJordanDomain (fillHoles D H) :=
  isHexJordanDomain_fillHoles (holes_nonempty hH) (holes_connected hH) (holes_strictlyInsideBox hH)

private lemma bdryEdges_fillHoles_spec_of_strict {D S : Finset (ℤ × ℤ)}
    (hS : ∀ v ∈ S, max v.1.natAbs v.2.natAbs ≤ boundRadius D - 1)
    (hclosed : ∀ u ∈ S, ∀ v, SimpleGraph.triangularLatticeGraph.Adj u v →
      (u ∈ boundingBox D → v ∈ boundingBox D))
    {e : ProbabilityTheory.HexDirEdge} :
    e ∈ ProbabilityTheory.bdryEdges (fillHoles D S) ↔
      ProbabilityTheory.hexLeft e ∈ S ∧ ProbabilityTheory.hexRight e ∈ outerCompl D S := by
  rw [ProbabilityTheory.mem_bdryEdges_iff, fillHoles_def, Finset.mem_sdiff, Finset.mem_sdiff]
  constructor
  · rintro ⟨⟨hL_box, hL_nout⟩, hR_nfill⟩
    have hL_S : ProbabilityTheory.hexLeft e ∈ S := by
      by_contra hL_nS
      have hL_bs : ProbabilityTheory.hexLeft e ∈ boundingBox D \ S :=
        Finset.mem_sdiff.mpr ⟨hL_box, hL_nS⟩
      by_cases hR_box : ProbabilityTheory.hexRight e ∈ boundingBox D
      · have hR_out : ProbabilityTheory.hexRight e ∈ outerCompl D S := by
          by_contra hR_nout; exact hR_nfill ⟨hR_box, hR_nout⟩
        rw [outerCompl_def] at hL_nout hR_out
        exact hL_nout ((primalComp_adj_iff hR_out
          (ProbabilityTheory.hexLeft_adj_hexRight e).symm).mpr hL_bs)
      · exact hL_nout (perimeter_mem_outerCompl hS (adj_perimeter_of_mem_not_mem_box
          hL_box hR_box (ProbabilityTheory.hexLeft_adj_hexRight e)))
    refine ⟨hL_S, ?_⟩
    have hR_box : ProbabilityTheory.hexRight e ∈ boundingBox D :=
      hclosed _ hL_S _ (ProbabilityTheory.hexLeft_adj_hexRight e)
        (mem_boundingBox_of_strict (hS _ hL_S))
    by_contra hR_nout
    exact hR_nfill ⟨hR_box, hR_nout⟩
  · rintro ⟨hL_S, hR_out⟩
    have hL_fill := subset_fillHoles hS hL_S
    rw [fillHoles_def, Finset.mem_sdiff] at hL_fill
    exact ⟨hL_fill, fun ⟨_, hR_nout⟩ ↦ hR_nout hR_out⟩

private lemma bdryEdges_fillHoles_component_spec {D C : Finset (ℤ × ℤ)}
    (hC : C ∈ selectedComponents D) {e : ProbabilityTheory.HexDirEdge} :
    e ∈ ProbabilityTheory.bdryEdges (fillHoles D C) ↔
      ProbabilityTheory.hexLeft e ∈ C ∧ ProbabilityTheory.hexRight e ∈ outerCompl D C :=
  bdryEdges_fillHoles_spec_of_strict
    (fun v hv ↦ by have := strictlyInsideBox_of_mem_D (selectedComponents_subset hC hv); omega)
    (fun _ hu _ hadj _ ↦ mem_boundingBox_of_strict
      (neighbor_strictlyInsideBox_of_mem_D (selectedComponents_subset hC hu) hadj))

private lemma bdryEdges_fillHoles_hole_spec {D H : Finset (ℤ × ℤ)}
    (hH : H ∈ holes D) {e : ProbabilityTheory.HexDirEdge} :
    e ∈ ProbabilityTheory.bdryEdges (fillHoles D H) ↔
      ProbabilityTheory.hexLeft e ∈ H ∧ ProbabilityTheory.hexRight e ∈ outerCompl D H :=
  bdryEdges_fillHoles_spec_of_strict (holes_strictlyInsideBox hH)
    (fun _ hu _ hadj _ ↦ by
      have h1 := holes_strictlyInsideBox hH _ hu
      have h2 := natAbs_max_adj_le hadj
      have h3 := boundRadius_ge_two D
      exact mem_boundingBox_iff.mpr (by omega))

private lemma bdryEdges_fillHoles_component_subset {D C : Finset (ℤ × ℤ)}
    (hC : C ∈ selectedComponents D) :
    ProbabilityTheory.bdryEdges (fillHoles D C) ⊆ ProbabilityTheory.bdryEdges D := by
  intro e he
  obtain ⟨hL_C, _⟩ := (bdryEdges_fillHoles_component_spec hC).mp he
  rw [ProbabilityTheory.mem_bdryEdges_iff]
  refine ⟨selectedComponents_subset hC hL_C, fun hR_D ↦ ?_⟩
  have hR_C := (selectedComponents_adj_iff hC hL_C (ProbabilityTheory.hexLeft_adj_hexRight e)).mpr
    hR_D
  have hC_strict : ∀ v ∈ C, max v.1.natAbs v.2.natAbs ≤ boundRadius D - 1 := fun v hv ↦ by
    have := strictlyInsideBox_of_mem_D (selectedComponents_subset hC hv); omega
  exact (ProbabilityTheory.mem_bdryEdges_iff.mp he).2 (subset_fillHoles hC_strict hR_C)

private lemma bdryEdges_fillHoles_hole_rev_subset {D H : Finset (ℤ × ℤ)}
    (hH : H ∈ holes D) :
    (ProbabilityTheory.bdryEdges (fillHoles D H)).image ProbabilityTheory.hexRev ⊆
      ProbabilityTheory.bdryEdges D := by
  intro e he
  rw [Finset.mem_image] at he
  obtain ⟨e', he', rfl⟩ := he
  obtain ⟨hL_H, _⟩ := (bdryEdges_fillHoles_hole_spec hH).mp he'
  rw [ProbabilityTheory.mem_bdryEdges_iff, ProbabilityTheory.hexLeft_hexRev,
    ProbabilityTheory.hexRight_hexRev]
  have hL_nD : ProbabilityTheory.hexLeft e' ∉ D :=
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (holes_subset_holeCells hH hL_H)).1).2
  refine ⟨?_, hL_nD⟩
  by_contra hR_nD
  have hR_box : ProbabilityTheory.hexRight e' ∈ boundingBox D \ D := by
    have h1 := holes_strictlyInsideBox hH _ hL_H
    have h2 := natAbs_max_adj_le (ProbabilityTheory.hexLeft_adj_hexRight e')
    have h3 := boundRadius_ge_two D
    exact Finset.mem_sdiff.mpr ⟨mem_boundingBox_iff.mpr (by omega), hR_nD⟩
  obtain ⟨v₀, _, rfl⟩ := mem_holes_iff.mp hH
  have hR_H := (primalComp_adj_iff hL_H (ProbabilityTheory.hexLeft_adj_hexRight e')).mpr hR_box
  exact (ProbabilityTheory.mem_bdryEdges_iff.mp he').2
    (subset_fillHoles (holes_strictlyInsideBox hH) hR_H)

private lemma outerCompl_anti {D S₁ S₂ : Finset (ℤ × ℤ)} (hsub : S₁ ⊆ S₂) :
    outerCompl D S₂ ⊆ outerCompl D S₁ := by
  intro v hv
  rw [outerCompl_def] at hv
  obtain ⟨hv_bs, w, hw⟩ := ProbabilityTheory.mem_primalComp_iff.mp hv
  rw [outerCompl_def, ProbabilityTheory.mem_primalComp_iff]
  refine ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hv_bs).1,
    fun hm ↦ (Finset.mem_sdiff.mp hv_bs).2 (hsub hm)⟩, w, fun q hq ↦ ?_⟩
  have hq' := hw q hq
  exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hq').1,
    fun hm ↦ (Finset.mem_sdiff.mp hq').2 (hsub hm)⟩

private lemma bdryNext_hexRight_eq_or_adj {S : Finset (ℤ × ℤ)} {e : ProbabilityTheory.HexDirEdge} :
    ProbabilityTheory.hexRight (ProbabilityTheory.bdryNext S e) = ProbabilityTheory.hexRight e ∨
      SimpleGraph.triangularLatticeGraph.Adj
        (ProbabilityTheory.hexRight e)
        (ProbabilityTheory.hexRight (ProbabilityTheory.bdryNext S e)) := by
  have hlr := ProbabilityTheory.hexFace_rev_left_right e.1 e.2
  rw [ProbabilityTheory.bdryNext_def]
  have hr_eq : ProbabilityTheory.hexFace (ProbabilityTheory.hexTarget e)
      (ProbabilityTheory.hexRevIdx e.1 e.2) = ProbabilityTheory.hexRight e := by
    rw [ProbabilityTheory.hexTarget_def, hlr.1, ProbabilityTheory.hexRight_def]
  split_ifs with h
  · left
    rw [ProbabilityTheory.hexRight_def]
    have hidx : ProbabilityTheory.hexRevIdx e.1 e.2 + 1 + 2 =
        ProbabilityTheory.hexRevIdx e.1 e.2 := by
      generalize ProbabilityTheory.hexRevIdx e.1 e.2 = r; fin_cases r <;> decide
    rw [hidx, hr_eq]
  · right
    have hadj := ProbabilityTheory.hexLeft_adj_hexRight
      (ProbabilityTheory.hexTarget e, ProbabilityTheory.hexRevIdx e.1 e.2 + 1)
    have hR : ProbabilityTheory.hexRight
        (ProbabilityTheory.hexTarget e, ProbabilityTheory.hexRevIdx e.1 e.2 + 1) =
        ProbabilityTheory.hexRight e := by
      rw [ProbabilityTheory.hexRight_def]
      have hidx : ProbabilityTheory.hexRevIdx e.1 e.2 + 1 + 2 =
          ProbabilityTheory.hexRevIdx e.1 e.2 := by
        generalize ProbabilityTheory.hexRevIdx e.1 e.2 = r; fin_cases r <;> decide
      rw [hidx, hr_eq]
    have hL : ProbabilityTheory.hexLeft
        (ProbabilityTheory.hexTarget e, ProbabilityTheory.hexRevIdx e.1 e.2 + 1) =
        ProbabilityTheory.hexRight (ProbabilityTheory.hexTarget e,
          ProbabilityTheory.hexRevIdx e.1 e.2 + 2) := by
      rw [ProbabilityTheory.hexLeft_def, ProbabilityTheory.hexRight_def]
      have hidx : ProbabilityTheory.hexRevIdx e.1 e.2 + 2 + 2 =
          ProbabilityTheory.hexRevIdx e.1 e.2 + 1 := by
        generalize ProbabilityTheory.hexRevIdx e.1 e.2 = r; fin_cases r <;> decide
      rw [hidx]
    rw [hL, hR] at hadj
    exact hadj.symm

private lemma exists_exit_edge_of_walk {A : Finset (ℤ × ℤ)} {a b : ℤ × ℤ}
    (p : SimpleGraph.triangularLatticeGraph.Walk a b) (ha : a ∈ A) (hb : b ∉ A) :
    ∃ x y, x ∈ p.support ∧ y ∈ p.support ∧
      SimpleGraph.triangularLatticeGraph.Adj x y ∧ x ∈ A ∧ y ∉ A := by
  induction p with
  | @nil u => exact absurd ha hb
  | @cons a₁ a₂ b₁ hadj p' ih =>
    by_cases ha₂ : a₂ ∈ A
    · obtain ⟨x, y, hx, hy, hxy, hxA, hyA⟩ := ih ha₂ hb
      exact ⟨x, y, by simp [hx], by simp [hy], hxy, hxA, hyA⟩
    · exact ⟨a₁, a₂, by simp, by simp [SimpleGraph.Walk.start_mem_support], hadj, ha, ha₂⟩

private lemma hole_outer_component_right {D H : Finset (ℤ × ℤ)} (hH : H ∈ holes D) :
    ∃ C ∈ selectedComponents D,
      ∀ e ∈ ProbabilityTheory.bdryEdges (fillHoles D H), ProbabilityTheory.hexRight e ∈ C := by
  have hne : (ProbabilityTheory.bdryEdges (fillHoles D H)).Nonempty :=
    ProbabilityTheory.bdryEdges_nonempty (isHexJordanDomain_hole hH).nonempty
  set e₀ := hne.choose
  have he₀ : e₀ ∈ ProbabilityTheory.bdryEdges (fillHoles D H) := hne.choose_spec
  have he₀_rev : ProbabilityTheory.hexRev e₀ ∈ ProbabilityTheory.bdryEdges D :=
    bdryEdges_fillHoles_hole_rev_subset hH (Finset.mem_image_of_mem _ he₀)
  have hR₀_D : ProbabilityTheory.hexRight e₀ ∈ D := by
    have h := (ProbabilityTheory.mem_bdryEdges_iff.mp he₀_rev).1
    rwa [ProbabilityTheory.hexLeft_hexRev] at h
  let C := ProbabilityTheory.primalComp D (ProbabilityTheory.hexRight e₀)
  refine ⟨C, mem_selectedComponents_iff.mpr ⟨ProbabilityTheory.hexRight e₀, hR₀_D, rfl⟩, ?_⟩
  have hiter : ∀ k : ℕ,
      ProbabilityTheory.hexRight ((ProbabilityTheory.bdryNext (fillHoles D H))^[k] e₀) ∈ C := by
    intro k
    induction k with
    | zero => exact mem_primalComp_self hR₀_D
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      set ek := (ProbabilityTheory.bdryNext (fillHoles D H))^[k] e₀
      have hnext := ProbabilityTheory.bdryNext_mem (ProbabilityTheory.bdryNext_iterate_mem he₀ k)
      have hnext_rev : ProbabilityTheory.hexRev (ProbabilityTheory.bdryNext (fillHoles D H) ek) ∈
          ProbabilityTheory.bdryEdges D :=
        bdryEdges_fillHoles_hole_rev_subset hH (Finset.mem_image_of_mem _ hnext)
      have hR_D : ProbabilityTheory.hexRight (ProbabilityTheory.bdryNext (fillHoles D H) ek) ∈
          D := by
        have h := (ProbabilityTheory.mem_bdryEdges_iff.mp hnext_rev).1
        rwa [ProbabilityTheory.hexLeft_hexRev] at h
      rcases bdryNext_hexRight_eq_or_adj (S := fillHoles D H) (e := ek) with heq | hadj
      · rwa [heq]
      · exact (primalComp_adj_iff ih hadj).mpr hR_D
  intro e he
  obtain ⟨k, _, rfl⟩ :=
    (ProbabilityTheory.bdryEdges_single_cycle (isHexJordanDomain_hole hH) he₀).1 e he
  exact hiter k

private lemma hole_outer_component {D H : Finset (ℤ × ℤ)} (hH : H ∈ holes D) :
    ∃ C ∈ selectedComponents D,
      (∀ e ∈ ProbabilityTheory.bdryEdges (fillHoles D H), ProbabilityTheory.hexRight e ∈ C) ∧
      H ⊆ fillHoles D C := by
  obtain ⟨C, hC, hall_C⟩ := hole_outer_component_right hH
  refine ⟨C, hC, hall_C, fun v hvH ↦ ?_⟩
  have hv_box : v ∈ boundingBox D :=
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (holes_subset_holeCells hH hvH)).1).1
  rw [fillHoles_def, Finset.mem_sdiff]
  refine ⟨hv_box, fun hv_outC ↦ ?_⟩
  rw [outerCompl_def] at hv_outC
  obtain ⟨_, w, hw⟩ := ProbabilityTheory.mem_primalComp_iff.mp hv_outC
  have hv_fillH : v ∈ fillHoles D H := subset_fillHoles (holes_strictlyInsideBox hH) hvH
  have hanc_nfillH : farAnchor D ∉ fillHoles D H := by
    rw [fillHoles_def, Finset.mem_sdiff, not_and_or, not_not]
    exact Or.inr (farAnchor_mem_outerCompl (holes_strictlyInsideBox hH))
  obtain ⟨x, y, _, hy, hxy, hxf, hyf⟩ :=
    exists_exit_edge_of_walk (A := fillHoles D H) w.reverse hv_fillH hanc_nfillH
  have hy' : y ∈ w.support :=
    List.mem_reverse.mp (SimpleGraph.Walk.support_reverse w ▸ hy)
  obtain ⟨e', he'L, he'R⟩ := exists_hexDirEdge_of_adj hxy
  have he'_bdry : e' ∈ ProbabilityTheory.bdryEdges (fillHoles D H) :=
    ProbabilityTheory.mem_bdryEdges_iff.mpr ⟨he'L ▸ hxf, he'R ▸ hyf⟩
  have hyC := he'R ▸ hall_C e' he'_bdry
  exact (Finset.mem_sdiff.mp (hw y hy')).2 hyC

private lemma bdryEdges_partition_hole_outer_C_eq {D : Finset (ℤ × ℤ)}
    {e : ProbabilityTheory.HexDirEdge} (he : e ∈ ProbabilityTheory.bdryEdges D)
    {H₀ : Finset (ℤ × ℤ)} (hH₀ : H₀ ∈ holes D)
    {C_out : Finset (ℤ × ℤ)} (hC_out : C_out ∈ selectedComponents D)
    (hall_out : ∀ e' ∈ ProbabilityTheory.bdryEdges (fillHoles D H₀),
      ProbabilityTheory.hexRight e' ∈ C_out)
    (hC_eq : ProbabilityTheory.primalComp D (ProbabilityTheory.hexLeft e) = C_out) :
    ProbabilityTheory.hexLeft e ∉ fillHoles D H₀ := by
  intro hL_in
  rw [fillHoles_def, Finset.mem_sdiff] at hL_in
  have he' := ProbabilityTheory.mem_bdryEdges_iff.mp he
  have hL_Cout : ProbabilityTheory.hexLeft e ∈ C_out :=
    hC_eq ▸ mem_primalComp_self he'.1
  obtain ⟨e₀, he₀⟩ :=
    ProbabilityTheory.bdryEdges_nonempty (isHexJordanDomain_hole hH₀).nonempty
  obtain ⟨_, hR₀_outH₀⟩ := (bdryEdges_fillHoles_hole_spec hH₀).mp he₀
  obtain ⟨w, hw⟩ := selectedComponents_connected hC_out _ (hall_out e₀ he₀) _ hL_Cout
  rw [outerCompl_def] at hR₀_outH₀
  obtain ⟨_, wOut, hwOut⟩ := ProbabilityTheory.mem_primalComp_iff.mp hR₀_outH₀
  have hD_not_H₀ : ∀ q ∈ D, q ∉ H₀ := fun q hqD hqH ↦
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (holes_subset_holeCells hH₀ hqH)).1).2 hqD
  have hL_outH₀ : ProbabilityTheory.hexLeft e ∈ outerCompl D H₀ := by
    rw [outerCompl_def, ProbabilityTheory.mem_primalComp_iff]
    refine ⟨Finset.mem_sdiff.mpr ⟨hL_in.1, hD_not_H₀ _ he'.1⟩,
      wOut.append w, fun q hq ↦ ?_⟩
    rw [SimpleGraph.Walk.support_append] at hq
    rcases List.mem_append.mp hq with h1 | h2'
    · exact hwOut q h1
    · have hqD := selectedComponents_subset hC_out (hw q (List.mem_of_mem_tail h2'))
      exact Finset.mem_sdiff.mpr ⟨mem_boundingBox_of_strict (by
        have := strictlyInsideBox_of_mem_D hqD; omega), hD_not_H₀ q hqD⟩
  exact hL_in.2 hL_outH₀

private lemma bdryEdges_partition_hole_outer_C_ne_mem {D H₀ C₀ : Finset (ℤ × ℤ)}
    (hH₀ : H₀ ∈ holes D) (hC₀ : C₀ ∈ selectedComponents D)
    (hC₀_sub_fill : C₀ ⊆ fillHoles D H₀) (q : ℤ × ℤ) :
    (q ∈ outerCompl D H₀ ∨ q ∈ H₀) → q ∈ boundingBox D \ C₀ := by
  rintro (hq_out | hq_H₀)
  · rw [fillHoles_def] at hC₀_sub_fill
    exact Finset.mem_sdiff.mpr
      ⟨(Finset.mem_sdiff.mp (primalComp_subset _ (outerCompl_def D H₀ ▸ hq_out))).1,
      fun hqC₀ ↦ (Finset.mem_sdiff.mp (hC₀_sub_fill hqC₀)).2 hq_out⟩
  · have hq_bs := (Finset.mem_sdiff.mp (holes_subset_holeCells hH₀ hq_H₀)).1
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hq_bs).1,
      fun hqC₀ ↦ (Finset.mem_sdiff.mp hq_bs).2 (selectedComponents_subset hC₀ hqC₀)⟩

private lemma bdryEdges_partition_hole_outer_C_ne {D : Finset (ℤ × ℤ)}
    {e : ProbabilityTheory.HexDirEdge} (he : e ∈ ProbabilityTheory.bdryEdges D)
    {H₀ : Finset (ℤ × ℤ)} (hH₀ : H₀ ∈ holes D) (hR_H₀ : ProbabilityTheory.hexRight e ∈ H₀)
    (hR_noutC₀ : ProbabilityTheory.hexRight e ∉
      outerCompl D (ProbabilityTheory.primalComp D (ProbabilityTheory.hexLeft e)))
    {C_out : Finset (ℤ × ℤ)} (hC_out : C_out ∈ selectedComponents D)
    (hall_out : ∀ e' ∈ ProbabilityTheory.bdryEdges (fillHoles D H₀),
      ProbabilityTheory.hexRight e' ∈ C_out)
    (hC_eq : ProbabilityTheory.primalComp D (ProbabilityTheory.hexLeft e) ≠ C_out) :
    ProbabilityTheory.hexLeft e ∉ fillHoles D H₀ := by
  intro hL_in
  let C₀ := ProbabilityTheory.primalComp D (ProbabilityTheory.hexLeft e)
  have he' := ProbabilityTheory.mem_bdryEdges_iff.mp he
  have hC₀ : C₀ ∈ selectedComponents D :=
    mem_selectedComponents_iff.mpr ⟨ProbabilityTheory.hexLeft e, he'.1, rfl⟩
  have hL_C₀ : ProbabilityTheory.hexLeft e ∈ C₀ := mem_primalComp_self he'.1
  have hdisjC := selectedComponents_pairwise_disjoint hC₀ hC_out hC_eq
  have hC₀_sub_fill : C₀ ⊆ fillHoles D H₀ := by
    intro u hu
    by_contra hu_nfill
    obtain ⟨w, hw⟩ := selectedComponents_connected hC₀ _ hL_C₀ _ hu
    obtain ⟨x, y, _, hy, hxy, hxf, hyf⟩ := exists_exit_edge_of_walk w hL_in hu_nfill
    obtain ⟨e', he'L, he'R⟩ := exists_hexDirEdge_of_adj hxy
    have he'_bdry : e' ∈ ProbabilityTheory.bdryEdges (fillHoles D H₀) :=
      ProbabilityTheory.mem_bdryEdges_iff.mpr ⟨he'L ▸ hxf, he'R ▸ hyf⟩
    exact Finset.disjoint_left.mp hdisjC (hw y hy) (he'R ▸ hall_out e' he'_bdry)
  obtain ⟨e₀, he₀⟩ :=
    ProbabilityTheory.bdryEdges_nonempty (isHexJordanDomain_hole hH₀).nonempty
  obtain ⟨hL₀_H₀, hR₀_outH₀⟩ := (bdryEdges_fillHoles_hole_spec hH₀).mp he₀
  obtain ⟨wH₀, hwH₀⟩ := holes_connected hH₀ _ hR_H₀ _ hL₀_H₀
  obtain ⟨_, wOut, hwOut⟩ :=
    ProbabilityTheory.mem_primalComp_iff.mp (outerCompl_def D H₀ ▸ hR₀_outH₀)
  have hmem := bdryEdges_partition_hole_outer_C_ne_mem hH₀ hC₀ hC₀_sub_fill
  have hadj₀ := ProbabilityTheory.hexLeft_adj_hexRight e₀
  have hR_outC₀ : ProbabilityTheory.hexRight e ∈ outerCompl D C₀ := by
    rw [outerCompl_def, ProbabilityTheory.mem_primalComp_iff]
    refine ⟨hmem _ (Or.inr hR_H₀),
      wOut.append ((SimpleGraph.Walk.cons hadj₀.symm .nil).append wH₀.reverse),
      fun q hq ↦ ?_⟩
    rw [SimpleGraph.Walk.support_append] at hq
    rcases List.mem_append.mp hq with h1 | h2'
    · have hq_out : q ∈ outerCompl D H₀ := by
        rw [outerCompl_def, ProbabilityTheory.mem_primalComp_iff]
        exact ⟨hwOut q h1, wOut.takeUntil q h1,
          fun z hz ↦ hwOut z (SimpleGraph.Walk.support_takeUntil_subset_support wOut h1 hz)⟩
      exact hmem q (Or.inl hq_out)
    · rw [SimpleGraph.Walk.support_append] at h2'
      rcases List.mem_append.mp (List.mem_of_mem_tail h2') with h2a | h2b
      · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
          List.mem_cons] at h2a
        rcases h2a with rfl | h2a'
        · exact hmem _ (Or.inl hR₀_outH₀)
        · have hq_eq : q = ProbabilityTheory.hexLeft e₀ := by simpa using h2a'
          exact hmem q (Or.inr (hq_eq ▸ hL₀_H₀))
      · have hqH₀ := hwH₀ q (List.mem_reverse.mp
          (SimpleGraph.Walk.support_reverse wH₀ ▸ List.mem_of_mem_tail h2b))
        exact hmem q (Or.inr hqH₀)
  exact hR_noutC₀ hR_outC₀

private lemma bdryEdges_partition_components_holes {D : Finset (ℤ × ℤ)}
    {e : ProbabilityTheory.HexDirEdge} (he : e ∈ ProbabilityTheory.bdryEdges D) :
    (∃! C ∈ selectedComponents D, e ∈ ProbabilityTheory.bdryEdges (fillHoles D C)) ↔
    ¬∃ H ∈ holes D, e ∈ (ProbabilityTheory.bdryEdges (fillHoles D H)).image
      ProbabilityTheory.hexRev := by
  have he' := ProbabilityTheory.mem_bdryEdges_iff.mp he
  set C₀ := ProbabilityTheory.primalComp D (ProbabilityTheory.hexLeft e)
  have hC₀ : C₀ ∈ selectedComponents D :=
    mem_selectedComponents_iff.mpr ⟨ProbabilityTheory.hexLeft e, he'.1, rfl⟩
  have hL_C₀ : ProbabilityTheory.hexLeft e ∈ C₀ := mem_primalComp_self he'.1
  have hR_box : ProbabilityTheory.hexRight e ∈ boundingBox D \ D :=
    Finset.mem_sdiff.mpr ⟨mem_boundingBox_of_strict
      (neighbor_strictlyInsideBox_of_mem_D he'.1 (ProbabilityTheory.hexLeft_adj_hexRight e)), he'.2⟩
  constructor
  · rintro ⟨C, ⟨hC, heC⟩, _⟩ ⟨H, hH, heH⟩
    obtain ⟨hL_C, _⟩ := (bdryEdges_fillHoles_component_spec hC).mp heC
    rw [Finset.mem_image] at heH
    obtain ⟨e', he', heq⟩ := heH
    have he'_eq : e' = ProbabilityTheory.hexRev e := by
      rw [← heq, ProbabilityTheory.hexRev_hexRev]
    subst he'_eq
    obtain ⟨C_out, hC_out, hall_out, hH_sub_out⟩ := hole_outer_component hH
    have hL_Cout : ProbabilityTheory.hexLeft e ∈ C_out := by
      have h := hall_out (ProbabilityTheory.hexRev e) he'
      rwa [ProbabilityTheory.hexRight_hexRev] at h
    have hCCout : C = C_out := by
      by_contra hne
      exact Finset.disjoint_left.mp (selectedComponents_pairwise_disjoint hC hC_out hne)
        hL_C hL_Cout
    subst hCCout
    obtain ⟨hR_H, _⟩ := (bdryEdges_fillHoles_hole_spec hH).mp he'
    rw [ProbabilityTheory.hexLeft_hexRev] at hR_H
    exact (ProbabilityTheory.mem_bdryEdges_iff.mp heC).2 (hH_sub_out hR_H)
  · intro hnotH
    refine ⟨C₀, ⟨hC₀, ?_⟩, ?_⟩
    · rw [bdryEdges_fillHoles_component_spec hC₀]
      refine ⟨hL_C₀, ?_⟩
      by_contra hR_noutC₀
      have hR_noutD : ProbabilityTheory.hexRight e ∉ outerCompl D D :=
        fun hm ↦ hR_noutC₀ (outerCompl_anti (selectedComponents_subset hC₀) hm)
      have hR_hc : ProbabilityTheory.hexRight e ∈ holeCells D :=
        Finset.mem_sdiff.mpr ⟨hR_box, hR_noutD⟩
      set H₀ := ProbabilityTheory.primalComp (boundingBox D \ D) (ProbabilityTheory.hexRight e)
      have hH₀ : H₀ ∈ holes D := mem_holes_iff.mpr ⟨ProbabilityTheory.hexRight e, hR_hc, rfl⟩
      have hR_H₀ : ProbabilityTheory.hexRight e ∈ H₀ := mem_primalComp_self hR_box
      have hL_nfillH₀ : ProbabilityTheory.hexLeft e ∉ fillHoles D H₀ := by
        obtain ⟨C_out, hC_out, hall_out, _⟩ := hole_outer_component hH₀
        by_cases hC_eq : C₀ = C_out
        · exact bdryEdges_partition_hole_outer_C_eq he hH₀ hC_out hall_out hC_eq
        · exact bdryEdges_partition_hole_outer_C_ne he hH₀ hR_H₀ hR_noutC₀ hC_out hall_out hC_eq
      have hrev_bdry :
          ProbabilityTheory.hexRev e ∈ ProbabilityTheory.bdryEdges (fillHoles D H₀) := by
        rw [ProbabilityTheory.mem_bdryEdges_iff, ProbabilityTheory.hexLeft_hexRev,
          ProbabilityTheory.hexRight_hexRev]
        exact ⟨subset_fillHoles (holes_strictlyInsideBox hH₀) hR_H₀, hL_nfillH₀⟩
      exact hnotH ⟨H₀, hH₀, Finset.mem_image.mpr ⟨ProbabilityTheory.hexRev e, hrev_bdry,
        ProbabilityTheory.hexRev_hexRev e⟩⟩
    · rintro C ⟨hC, heC⟩
      obtain ⟨hL_C, _⟩ := (bdryEdges_fillHoles_component_spec hC).mp heC
      exact (existsUnique_selectedComponent_mem he'.1).unique ⟨hC, hL_C⟩ ⟨hC₀, hL_C₀⟩

private lemma bdryNext_fillHoles_component_eq {D C : Finset (ℤ × ℤ)}
    (hC : C ∈ selectedComponents D) {e : ProbabilityTheory.HexDirEdge}
    (he : e ∈ ProbabilityTheory.bdryEdges (fillHoles D C)) :
    ProbabilityTheory.bdryNext (fillHoles D C) e = ProbabilityTheory.bdryNext D e := by
  obtain ⟨hL_C, hR_outC⟩ := (bdryEdges_fillHoles_component_spec hC).mp he
  have hC_strict : ∀ v ∈ C, max v.1.natAbs v.2.natAbs ≤ boundRadius D - 1 := fun v hv ↦ by
    have := strictlyInsideBox_of_mem_D (selectedComponents_subset hC hv); omega
  rw [ProbabilityTheory.bdryNext_def, ProbabilityTheory.bdryNext_def]
  set z := ProbabilityTheory.hexFace (ProbabilityTheory.hexTarget e)
    (ProbabilityTheory.hexRevIdx e.1 e.2 + 1)
  have hL_eq : ProbabilityTheory.hexLeft e =
      ProbabilityTheory.hexFace (ProbabilityTheory.hexTarget e)
        (ProbabilityTheory.hexRevIdx e.1 e.2 + 2) := by
    rw [ProbabilityTheory.hexTarget_def]
    exact (ProbabilityTheory.hexFace_rev_left_right e.1 e.2).2.symm
  have hR_eq : ProbabilityTheory.hexRight e =
      ProbabilityTheory.hexFace (ProbabilityTheory.hexTarget e)
        (ProbabilityTheory.hexRevIdx e.1 e.2) := by
    rw [ProbabilityTheory.hexTarget_def]
    exact (ProbabilityTheory.hexFace_rev_left_right e.1 e.2).1.symm
  have hadjL : SimpleGraph.triangularLatticeGraph.Adj (ProbabilityTheory.hexLeft e) z := by
    rw [hL_eq]
    have h := ProbabilityTheory.hexLeft_adj_hexRight
      (ProbabilityTheory.hexTarget e, ProbabilityTheory.hexRevIdx e.1 e.2 + 2)
    have h1 : ProbabilityTheory.hexLeft
        (ProbabilityTheory.hexTarget e, ProbabilityTheory.hexRevIdx e.1 e.2 + 2) =
        ProbabilityTheory.hexFace (ProbabilityTheory.hexTarget e)
          (ProbabilityTheory.hexRevIdx e.1 e.2 + 2) := rfl
    have h2 : ProbabilityTheory.hexRight
        (ProbabilityTheory.hexTarget e, ProbabilityTheory.hexRevIdx e.1 e.2 + 2) = z := by
      rw [ProbabilityTheory.hexRight_def]
      have hidx : ProbabilityTheory.hexRevIdx e.1 e.2 + 2 + 2 =
          ProbabilityTheory.hexRevIdx e.1 e.2 + 1 := by
        generalize ProbabilityTheory.hexRevIdx e.1 e.2 = r; fin_cases r <;> decide
      rw [hidx]
    rwa [h1, h2] at h
  have hadjR : SimpleGraph.triangularLatticeGraph.Adj (ProbabilityTheory.hexRight e) z := by
    rw [hR_eq]
    have h := ProbabilityTheory.hexLeft_adj_hexRight
      (ProbabilityTheory.hexTarget e, ProbabilityTheory.hexRevIdx e.1 e.2 + 1)
    have h1 : ProbabilityTheory.hexLeft
        (ProbabilityTheory.hexTarget e, ProbabilityTheory.hexRevIdx e.1 e.2 + 1) = z := rfl
    have h2 : ProbabilityTheory.hexRight
        (ProbabilityTheory.hexTarget e, ProbabilityTheory.hexRevIdx e.1 e.2 + 1) =
        ProbabilityTheory.hexFace (ProbabilityTheory.hexTarget e)
          (ProbabilityTheory.hexRevIdx e.1 e.2) := by
      rw [ProbabilityTheory.hexRight_def]
      have hidx : ProbabilityTheory.hexRevIdx e.1 e.2 + 1 + 2 =
          ProbabilityTheory.hexRevIdx e.1 e.2 := by
        generalize ProbabilityTheory.hexRevIdx e.1 e.2 = r; fin_cases r <;> decide
      rw [hidx]
    rw [h1, h2] at h
    exact h.symm
  have hz_iff : z ∈ fillHoles D C ↔ z ∈ D := by
    constructor
    · intro hz_fill
      rw [fillHoles_def, Finset.mem_sdiff] at hz_fill
      by_contra hz_nD
      have hz_nC : z ∉ C := fun hm ↦ hz_nD (selectedComponents_subset hC hm)
      have hz_bs : z ∈ boundingBox D \ C := Finset.mem_sdiff.mpr ⟨hz_fill.1, hz_nC⟩
      have hz_out := (primalComp_adj_iff (outerCompl_def D C ▸ hR_outC) hadjR).mpr hz_bs
      exact hz_fill.2 (outerCompl_def D C ▸ hz_out)
    · intro hz_D
      exact subset_fillHoles hC_strict ((selectedComponents_adj_iff hC hL_C hadjL).mpr hz_D)
  by_cases hz : z ∈ D
  · simp [hz, hz_iff.mpr hz]
  · have hz' : z ∉ fillHoles D C := fun hm ↦ hz (hz_iff.mp hm)
    simp [hz, hz']

private lemma bdryNext_hexRev_hole_eq {D H : Finset (ℤ × ℤ)} (hH : H ∈ holes D)
    {e : ProbabilityTheory.HexDirEdge}
    (he : e ∈ ProbabilityTheory.bdryEdges (fillHoles D H)) :
    ProbabilityTheory.bdryNext D (ProbabilityTheory.hexRev e) =
      ProbabilityTheory.hexRev (ProbabilityTheory.bdryPrev (fillHoles D H) e) := by
  obtain ⟨hL_H, hR_outH⟩ := (bdryEdges_fillHoles_hole_spec hH).mp he
  have hrev_bdry : ProbabilityTheory.hexRev e ∈ ProbabilityTheory.bdryEdges D :=
    bdryEdges_fillHoles_hole_rev_subset hH (Finset.mem_image_of_mem _ he)
  have ht : ProbabilityTheory.hexTarget (ProbabilityTheory.hexRev e) = e.1 :=
    ProbabilityTheory.hexTarget_hexRev e
  have hr : ProbabilityTheory.hexRevIdx (ProbabilityTheory.hexRev e).1
      (ProbabilityTheory.hexRev e).2 = e.2 :=
    congrArg Prod.snd (ProbabilityTheory.hexRev_hexRev e)
  rw [ProbabilityTheory.bdryNext_def, ProbabilityTheory.bdryPrev_def, ht, hr]
  set z := ProbabilityTheory.hexFace e.1 (e.2 + 1)
  have hadjL : SimpleGraph.triangularLatticeGraph.Adj (ProbabilityTheory.hexLeft e) z := by
    have h := ProbabilityTheory.hexLeft_adj_hexRight (e.1, e.2 + 1)
    have h1 : ProbabilityTheory.hexLeft (e.1, e.2 + 1) = z := rfl
    have h2 : ProbabilityTheory.hexRight (e.1, e.2 + 1) = ProbabilityTheory.hexLeft e := by
      rw [ProbabilityTheory.hexRight_def, ProbabilityTheory.hexLeft_def]
      have hidx : e.2 + 1 + 2 = e.2 := by generalize e.2 = j; fin_cases j <;> decide
      rw [hidx]
    rw [h1, h2] at h
    exact h.symm
  have hadjR : SimpleGraph.triangularLatticeGraph.Adj (ProbabilityTheory.hexRight e) z := by
    have h := ProbabilityTheory.hexLeft_adj_hexRight (e.1, e.2 + 2)
    have h1 : ProbabilityTheory.hexLeft (e.1, e.2 + 2) = ProbabilityTheory.hexRight e := rfl
    have h2 : ProbabilityTheory.hexRight (e.1, e.2 + 2) = z := by
      rw [ProbabilityTheory.hexRight_def]
      have hidx : e.2 + 2 + 2 = e.2 + 1 := by generalize e.2 = j; fin_cases j <;> decide
      rw [hidx]
    rwa [h1, h2] at h
  have hz_iff : z ∈ fillHoles D H ↔ z ∉ D := by
    constructor
    · intro hz_fill hz_D
      rw [fillHoles_def, Finset.mem_sdiff] at hz_fill
      have hz_nH : z ∉ H := fun hm ↦
        (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (holes_subset_holeCells hH hm)).1).2 hz_D
      have hz_bs : z ∈ boundingBox D \ H := Finset.mem_sdiff.mpr ⟨hz_fill.1, hz_nH⟩
      have hz_out := (primalComp_adj_iff (outerCompl_def D H ▸ hR_outH) hadjR).mpr hz_bs
      exact hz_fill.2 (outerCompl_def D H ▸ hz_out)
    · intro hz_nD
      have hz_box : z ∈ boundingBox D \ D := by
        have h1 := holes_strictlyInsideBox hH _ hL_H
        have h2 := natAbs_max_adj_le hadjL
        have h3 := boundRadius_ge_two D
        exact Finset.mem_sdiff.mpr ⟨mem_boundingBox_iff.mpr (by omega), hz_nD⟩
      obtain ⟨v₀, _, rfl⟩ := mem_holes_iff.mp hH
      have hz_H := (primalComp_adj_iff hL_H hadjL).mpr hz_box
      exact subset_fillHoles (holes_strictlyInsideBox hH) hz_H
  by_cases hzD : z ∈ D
  · have hz_nfill : z ∉ fillHoles D H := fun hm ↦ hz_iff.mp hm hzD
    simp [hzD, hz_nfill]
  · have hz_fill : z ∈ fillHoles D H := hz_iff.mpr hzD
    simp [hzD, hz_fill]

private lemma bdryEdges_fillHoles_component_eq_orbit {D C : Finset (ℤ × ℤ)}
    (hC : C ∈ selectedComponents D) {e₀ : ProbabilityTheory.HexDirEdge}
    (he₀ : e₀ ∈ ProbabilityTheory.bdryEdges (fillHoles D C)) :
    bdryOrbitFinset D e₀ = ProbabilityTheory.bdryEdges (fillHoles D C) := by
  have he₀D : e₀ ∈ ProbabilityTheory.bdryEdges D := bdryEdges_fillHoles_component_subset hC he₀
  have hiter : ∀ k : ℕ,
      (ProbabilityTheory.bdryNext D)^[k] e₀ =
        (ProbabilityTheory.bdryNext (fillHoles D C))^[k] e₀ := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact (bdryNext_fillHoles_component_eq hC
        (ProbabilityTheory.bdryNext_iterate_mem he₀ k)).symm
  ext e
  rw [mem_bdryOrbitFinset_iff]
  constructor
  · rintro ⟨k, _, rfl⟩
    rw [hiter k]
    exact ProbabilityTheory.bdryNext_iterate_mem he₀ k
  · intro he
    obtain ⟨k, _, hkeq⟩ :=
      (ProbabilityTheory.bdryEdges_single_cycle (isHexJordanDomain_component hC) he₀).1 e he
    refine ⟨k % ProbabilityTheory.bdryOrbitLen D e₀,
      Nat.mod_lt _ (ProbabilityTheory.bdryOrbitLen_spec he₀D).1, ?_⟩
    rw [ProbabilityTheory.bdryNext_iterate_mod he₀D k, hiter k, hkeq]

private lemma bdryEdges_fillHoles_hole_eq_orbit {D H : Finset (ℤ × ℤ)}
    (hH : H ∈ holes D) {e₀ : ProbabilityTheory.HexDirEdge}
    (he₀ : e₀ ∈ ProbabilityTheory.bdryEdges (fillHoles D H)) :
    bdryOrbitFinset D (ProbabilityTheory.hexRev e₀) =
      (ProbabilityTheory.bdryEdges (fillHoles D H)).image ProbabilityTheory.hexRev := by
  have hr₀D : ProbabilityTheory.hexRev e₀ ∈ ProbabilityTheory.bdryEdges D :=
    bdryEdges_fillHoles_hole_rev_subset hH (Finset.mem_image_of_mem _ he₀)
  have hprev_iter_mem : ∀ k : ℕ,
      (ProbabilityTheory.bdryPrev (fillHoles D H))^[k] e₀ ∈
        ProbabilityTheory.bdryEdges (fillHoles D H) := by
    intro k
    induction k with
    | zero => exact he₀
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ProbabilityTheory.bdryPrev_mem ih
  have hiter : ∀ k : ℕ,
      (ProbabilityTheory.bdryNext D)^[k] (ProbabilityTheory.hexRev e₀) =
        ProbabilityTheory.hexRev ((ProbabilityTheory.bdryPrev (fillHoles D H))^[k] e₀) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact bdryNext_hexRev_hole_eq hH (hprev_iter_mem k)
  ext d
  rw [mem_bdryOrbitFinset_iff, Finset.mem_image]
  constructor
  · rintro ⟨k, _, rfl⟩
    rw [hiter k]
    exact ⟨_, hprev_iter_mem k, rfl⟩
  · rintro ⟨e, he, rfl⟩
    obtain ⟨k, hk, hkeq⟩ :=
      (ProbabilityTheory.bdryEdges_single_cycle (isHexJordanDomain_hole hH) he₀).1 e he
    set N := ProbabilityTheory.bdryOrbitLen (fillHoles D H) e₀
    have hN : (ProbabilityTheory.bdryNext (fillHoles D H))^[N] e₀ = e₀ :=
      (ProbabilityTheory.bdryOrbitLen_spec he₀).2.1
    have hprev_eq : (ProbabilityTheory.bdryPrev (fillHoles D H))^[N - k] e₀ = e := by
      calc (ProbabilityTheory.bdryPrev (fillHoles D H))^[N - k] e₀
          = (ProbabilityTheory.bdryPrev (fillHoles D H))^[N - k]
              ((ProbabilityTheory.bdryNext (fillHoles D H))^[N] e₀) := by rw [hN]
        _ = (ProbabilityTheory.bdryPrev (fillHoles D H))^[N - k]
              ((ProbabilityTheory.bdryNext (fillHoles D H))^[N - k + k] e₀) := by
              rw [Nat.sub_add_cancel (le_of_lt hk)]
        _ = (ProbabilityTheory.bdryPrev (fillHoles D H))^[N - k]
              ((ProbabilityTheory.bdryNext (fillHoles D H))^[N - k]
                ((ProbabilityTheory.bdryNext (fillHoles D H))^[k] e₀)) := by
              rw [Function.iterate_add_apply]
        _ = (ProbabilityTheory.bdryNext (fillHoles D H))^[k] e₀ := by
              rw [hkeq]
              clear hkeq
              generalize N - k = m
              induction m with
              | zero => rfl
              | succ m ihm =>
                rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
                  ProbabilityTheory.bdryPrev_bdryNext (ProbabilityTheory.bdryNext_iterate_mem he m)]
                exact ihm
        _ = e := hkeq
    have hd_eq : (ProbabilityTheory.bdryNext D)^[N - k] (ProbabilityTheory.hexRev e₀) =
        ProbabilityTheory.hexRev e := by
      rw [hiter (N - k), hprev_eq]
    refine ⟨(N - k) % ProbabilityTheory.bdryOrbitLen D (ProbabilityTheory.hexRev e₀),
      Nat.mod_lt _ (ProbabilityTheory.bdryOrbitLen_spec hr₀D).1, ?_⟩
    rw [ProbabilityTheory.bdryNext_iterate_mod hr₀D (N - k), hd_eq]

private lemma bdryOrbitReps_nodup (D : Finset (ℤ × ℤ)) : (bdryOrbitReps D).Nodup := by
  refine (bdryOrbitReps_pairwise_disjoint D).imp_of_mem fun hd₁ _ hdisj heq ↦ ?_
  have hd₁_bdry := bdryOrbitReps_mem_bdryEdges D hd₁
  rw [← heq] at hdisj
  exact Finset.disjoint_left.mp hdisj
    (mem_bdryOrbitFinset_self hd₁_bdry) (mem_bdryOrbitFinset_self hd₁_bdry)

private lemma existsUnique_bdryOrbitRep_component {D C : Finset (ℤ × ℤ)}
    (hC : C ∈ selectedComponents D) :
    ∃! d ∈ bdryOrbitReps D,
      bdryOrbitFinset D d = ProbabilityTheory.bdryEdges (fillHoles D C) := by
  obtain ⟨e₀, he₀⟩ :=
    ProbabilityTheory.bdryEdges_nonempty (isHexJordanDomain_component hC).nonempty
  obtain ⟨d₀, ⟨hd₀_rep, he₀_d₀⟩, hd₀_uniq⟩ :=
    existsUnique_bdryOrbitRep_mem D (bdryEdges_fillHoles_component_subset hC he₀)
  refine ⟨d₀, ⟨hd₀_rep, ?_⟩, fun d ⟨hd_rep, horb⟩ ↦ hd₀_uniq d ⟨hd_rep, horb ▸ he₀⟩⟩
  rw [← bdryOrbitFinset_eq_of_mem (bdryOrbitReps_mem_bdryEdges D hd₀_rep) he₀_d₀]
  exact bdryEdges_fillHoles_component_eq_orbit hC he₀

private lemma existsUnique_bdryOrbitRep_hole {D H : Finset (ℤ × ℤ)} (hH : H ∈ holes D) :
    ∃! d ∈ bdryOrbitReps D,
      bdryOrbitFinset D d =
        (ProbabilityTheory.bdryEdges (fillHoles D H)).image ProbabilityTheory.hexRev := by
  obtain ⟨e₀, he₀⟩ :=
    ProbabilityTheory.bdryEdges_nonempty (isHexJordanDomain_hole hH).nonempty
  have hrev_mem := Finset.mem_image_of_mem ProbabilityTheory.hexRev he₀
  obtain ⟨d₀, ⟨hd₀_rep, hr₀_d₀⟩, hd₀_uniq⟩ :=
    existsUnique_bdryOrbitRep_mem D (bdryEdges_fillHoles_hole_rev_subset hH hrev_mem)
  have horb := (bdryOrbitFinset_eq_of_mem (bdryOrbitReps_mem_bdryEdges D hd₀_rep) hr₀_d₀).symm.trans
    (bdryEdges_fillHoles_hole_eq_orbit hH he₀)
  exact ⟨d₀, ⟨hd₀_rep, horb⟩, fun d ⟨hd_rep, h⟩ ↦ hd₀_uniq d ⟨hd_rep, h ▸ hrev_mem⟩⟩

private lemma bdryOrbit_comp_unique_rep {D C : Finset (ℤ × ℤ)} (hC : C ∈ selectedComponents D)
    {d : ProbabilityTheory.HexDirEdge} (hd : d ∈ bdryOrbitReps D)
    (hdC : d ∈ ProbabilityTheory.bdryEdges (fillHoles D C)) :
    d = (existsUnique_bdryOrbitRep_component hC).choose := by
  refine (existsUnique_bdryOrbitRep_component hC).unique ⟨hd, ?_⟩
    (existsUnique_bdryOrbitRep_component hC).choose_spec.1
  have horb := bdryEdges_fillHoles_component_eq_orbit hC hdC
  have he_self : d ∈ ProbabilityTheory.bdryEdges (fillHoles D C) := hdC
  rw [← horb] at he_self
  rw [← bdryOrbitFinset_eq_of_mem (bdryOrbitReps_mem_bdryEdges D hd) he_self]
  exact horb

private lemma bdryOrbit_hole_unique_rep {D H : Finset (ℤ × ℤ)} (hH : H ∈ holes D)
    {d : ProbabilityTheory.HexDirEdge} (hd : d ∈ bdryOrbitReps D)
    (hdH : d ∈ (ProbabilityTheory.bdryEdges (fillHoles D H)).image ProbabilityTheory.hexRev) :
    d = (existsUnique_bdryOrbitRep_hole hH).choose := by
  rw [Finset.mem_image] at hdH
  obtain ⟨e₀, he₀, rfl⟩ := hdH
  exact (existsUnique_bdryOrbitRep_hole hH).unique ⟨hd, bdryEdges_fillHoles_hole_eq_orbit hH he₀⟩
    (existsUnique_bdryOrbitRep_hole hH).choose_spec.1

private lemma existsUnique_bdryOrbitRep_component_choose_eq {D C₁ C₂ : Finset (ℤ × ℤ)}
    (hC₁ : C₁ ∈ selectedComponents D) (hC₂ : C₂ ∈ selectedComponents D) (heq : C₁ = C₂) :
    (existsUnique_bdryOrbitRep_component hC₁).choose =
      (existsUnique_bdryOrbitRep_component hC₂).choose := by
  subst heq; rfl

private lemma existsUnique_bdryOrbitRep_hole_choose_eq {D H₁ H₂ : Finset (ℤ × ℤ)}
    (hH₁ : H₁ ∈ holes D) (hH₂ : H₂ ∈ holes D) (heq : H₁ = H₂) :
    (existsUnique_bdryOrbitRep_hole hH₁).choose =
      (existsUnique_bdryOrbitRep_hole hH₂).choose := by
  subst heq; rfl

private lemma compReps_card_eq (D : Finset (ℤ × ℤ)) :
    ((bdryOrbitReps D).toFinset.filter fun d ↦
      ∃ C ∈ selectedComponents D, d ∈ ProbabilityTheory.bdryEdges (fillHoles D C)).card =
      (selectedComponents D).card := by
  classical
  let compReps : Finset ProbabilityTheory.HexDirEdge :=
    (bdryOrbitReps D).toFinset.filter fun d ↦
      ∃ C ∈ selectedComponents D, d ∈ ProbabilityTheory.bdryEdges (fillHoles D C)
  refine Finset.card_bij
    (fun d hd ↦ (Finset.mem_filter.mp hd).2.choose)
    (fun d hd ↦ (Finset.mem_filter.mp hd).2.choose_spec.1) ?_ ?_
  · intro d₁ hd₁ d₂ hd₂ heq
    have h1 := (Finset.mem_filter.mp hd₁).2
    have h2 := (Finset.mem_filter.mp hd₂).2
    have hd₁_rep := List.mem_toFinset.mp (Finset.mem_filter.mp hd₁).1
    have hd₂_rep := List.mem_toFinset.mp (Finset.mem_filter.mp hd₂).1
    have hC₁ : h1.choose ∈ selectedComponents D := h1.choose_spec.1
    have hC₂ : h2.choose ∈ selectedComponents D := h2.choose_spec.1
    have hd₁C : d₁ ∈ ProbabilityTheory.bdryEdges (fillHoles D h1.choose) := h1.choose_spec.2
    have hd₂C : d₂ ∈ ProbabilityTheory.bdryEdges (fillHoles D h2.choose) := h2.choose_spec.2
    exact (bdryOrbit_comp_unique_rep hC₁ hd₁_rep hd₁C).trans
      ((existsUnique_bdryOrbitRep_component_choose_eq hC₁ hC₂ heq).trans
        (bdryOrbit_comp_unique_rep hC₂ hd₂_rep hd₂C).symm)
  · intro C hC
    have hs := (existsUnique_bdryOrbitRep_component hC).choose_spec.1
    have hd_bdry := bdryOrbitReps_mem_bdryEdges D hs.1
    have hdC : (existsUnique_bdryOrbitRep_component hC).choose ∈
        ProbabilityTheory.bdryEdges (fillHoles D C) :=
      (Finset.ext_iff.mp hs.2 _).mp (mem_bdryOrbitFinset_self hd_bdry)
    have hd_mem : (existsUnique_bdryOrbitRep_component hC).choose ∈ compReps :=
      Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hs.1, C, hC, hdC⟩
    refine ⟨_, hd_mem, ?_⟩
    have h1 := (Finset.mem_filter.mp hd_mem).2
    have hL_D := (ProbabilityTheory.mem_bdryEdges_iff.mp hd_bdry).1
    exact (existsUnique_selectedComponent_mem hL_D).unique
      ⟨h1.choose_spec.1, ((bdryEdges_fillHoles_component_spec h1.choose_spec.1).mp
        h1.choose_spec.2).1⟩
      ⟨hC, ((bdryEdges_fillHoles_component_spec hC).mp hdC).1⟩

private lemma holeReps_card_eq (D : Finset (ℤ × ℤ)) :
    ((bdryOrbitReps D).toFinset.filter fun d ↦
      ¬∃ C ∈ selectedComponents D, d ∈ ProbabilityTheory.bdryEdges (fillHoles D C)).card =
      (holes D).card := by
  classical
  let holeReps : Finset ProbabilityTheory.HexDirEdge :=
    (bdryOrbitReps D).toFinset.filter fun d ↦
      ¬∃ C ∈ selectedComponents D, d ∈ ProbabilityTheory.bdryEdges (fillHoles D C)
  have hhole_ex : ∀ d ∈ holeReps, ∃ H ∈ holes D,
      d ∈ (ProbabilityTheory.bdryEdges (fillHoles D H)).image ProbabilityTheory.hexRev := by
    intro d hd
    rw [Finset.mem_filter, List.mem_toFinset] at hd
    by_contra hnot
    obtain ⟨C, ⟨hC, hdC⟩, _⟩ :=
      (bdryEdges_partition_components_holes (bdryOrbitReps_mem_bdryEdges D hd.1)).mpr hnot
    exact hd.2 ⟨C, hC, hdC⟩
  refine Finset.card_bij
    (fun d hd ↦ (hhole_ex d hd).choose)
    (fun d hd ↦ (hhole_ex d hd).choose_spec.1) ?_ ?_
  · intro d₁ hd₁ d₂ hd₂ heq
    have h1 := (hhole_ex d₁ hd₁).choose_spec
    have h2 := (hhole_ex d₂ hd₂).choose_spec
    have hd₁_rep := List.mem_toFinset.mp (Finset.mem_filter.mp hd₁).1
    have hd₂_rep := List.mem_toFinset.mp (Finset.mem_filter.mp hd₂).1
    exact (bdryOrbit_hole_unique_rep h1.1 hd₁_rep h1.2).trans
      ((existsUnique_bdryOrbitRep_hole_choose_eq h1.1 h2.1 heq).trans
        (bdryOrbit_hole_unique_rep h2.1 hd₂_rep h2.2).symm)
  · intro H hH
    have hs := (existsUnique_bdryOrbitRep_hole hH).choose_spec.1
    have hd_bdry := bdryOrbitReps_mem_bdryEdges D hs.1
    have hdH : (existsUnique_bdryOrbitRep_hole hH).choose ∈
        (ProbabilityTheory.bdryEdges (fillHoles D H)).image ProbabilityTheory.hexRev :=
      (Finset.ext_iff.mp hs.2 _).mp (mem_bdryOrbitFinset_self hd_bdry)
    have hnotC : ¬∃ C ∈ selectedComponents D,
        (existsUnique_bdryOrbitRep_hole hH).choose ∈
          ProbabilityTheory.bdryEdges (fillHoles D C) := by
      rintro ⟨C, hC, hdC⟩
      have hL_D := (ProbabilityTheory.mem_bdryEdges_iff.mp hd_bdry).1
      exact ((bdryEdges_partition_components_holes hd_bdry).mp ⟨C, ⟨hC, hdC⟩,
        fun C' ⟨hC', hdC'⟩ ↦ (existsUnique_selectedComponent_mem hL_D).unique
          ⟨hC', ((bdryEdges_fillHoles_component_spec hC').mp hdC').1⟩
          ⟨hC, ((bdryEdges_fillHoles_component_spec hC).mp hdC).1⟩⟩) ⟨H, hH, hdH⟩
    have hd_mem : (existsUnique_bdryOrbitRep_hole hH).choose ∈ holeReps :=
      Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hs.1, hnotC⟩
    refine ⟨_, hd_mem, ?_⟩
    have h1 := (hhole_ex _ hd_mem).choose_spec
    have h1_mem := h1.2
    rw [Finset.mem_image] at h1_mem hdH
    obtain ⟨e₁, he₁, heq₁⟩ := h1_mem
    obtain ⟨e₂, he₂, heq₂⟩ := hdH
    have he12 : e₁ = e₂ := by
      simpa [ProbabilityTheory.hexRev_hexRev] using
        congrArg ProbabilityTheory.hexRev (heq₁.trans heq₂.symm)
    subst he12
    by_contra hne
    exact Finset.disjoint_left.mp (holes_pairwise_disjoint h1.1 hH hne)
      ((bdryEdges_fillHoles_hole_spec h1.1).mp he₁).1
      ((bdryEdges_fillHoles_hole_spec hH).mp he₂).1

private lemma bdryOrbitReps_card_eq_components_add_holes (D : Finset (ℤ × ℤ)) :
    (bdryOrbitReps D).toFinset.card = (selectedComponents D).card + (holes D).card := by
  classical
  rw [← Finset.card_filter_add_card_filter_not (s := (bdryOrbitReps D).toFinset)
    (p := fun d ↦ ∃ C ∈ selectedComponents D, d ∈ ProbabilityTheory.bdryEdges (fillHoles D C))]
  rw [compReps_card_eq D, holeReps_card_eq D]

/-- **Euler-type boundary cycle count formula**: for every finite set of
selected staggered hexagonal cells $R \subset \mathbb{Z}^2$, the number of extracted boundary
cycles $m$ equals the number of primal connected components $c$ of $R$ plus the number of bounded
holes $h$ in its complement:
$$m = c + h.$$ -/
theorem boundaryCycleCount_eq_components_add_holes (R : Finset (ℤ × ℤ)) :
    (boundaryCycleDecomposition R).length = selectedComponentCount R + holeCount R := by
  have hlen : (boundaryCycleDecomposition R).length =
      (bdryOrbitReps (R.image staggeredToTri)).toFinset.card := by
    rw [boundaryCycleDecomposition_def, List.length_map, List.length_attach,
      List.toFinset_card_of_nodup (bdryOrbitReps_nodup (R.image staggeredToTri))]
  rw [hlen, bdryOrbitReps_card_eq_components_add_holes, selectedComponentCount_def]
  rfl

end HolesAndCycleCountFormula

section PlanarVoronoiAndJordanTopology

private lemma triangularEmbed_mem_voronoiUnion_iff {S : Finset (ℤ × ℤ)} {v : ℤ × ℤ} :
    ProbabilityTheory.triangularEmbed v ∈ voronoiUnion S ↔ v ∈ S := by
  constructor
  · intro hz
    rw [voronoiUnion_def, Set.mem_iUnion₂] at hz
    obtain ⟨u, huS, hvu⟩ := hz
    have hle := ProbabilityTheory.mem_triangularVoronoiCell.mp hvu v
    simp only [Complex.ofReal_one, one_mul, dist_self] at hle
    have hdist0 : dist (ProbabilityTheory.triangularEmbed v)
        (ProbabilityTheory.triangularEmbed u) = 0 := le_antisymm hle dist_nonneg
    rwa [ProbabilityTheory.triangularEmbed_injective (dist_eq_zero.mp hdist0)]
  · intro hv
    rw [voronoiUnion_def, Set.mem_iUnion₂]
    exact ⟨v, hv, ProbabilityTheory.mem_triangularVoronoiCell.mpr fun _ ↦ by simp [dist_nonneg]⟩

private lemma segment_to_center_disjoint_voronoiUnion {A : Finset (ℤ × ℤ)} {u : ℤ × ℤ}
    (huA : u ∉ A) {p : ℂ} (hp : p ∈ ProbabilityTheory.triangularVoronoiCell 1 u)
    (hp_nA : p ∉ voronoiUnion A) :
    segment ℝ p (ProbabilityTheory.triangularEmbed u) ⊆ (voronoiUnion A)ᶜ := by
  rintro q ⟨a, b, ha, hb, hab, rfl⟩ hqA
  rcases hb.eq_or_lt with rfl | hb_pos
  · rw [show a = 1 by linarith, one_smul, zero_smul, add_zero] at hqA
    exact hp_nA hqA
  · rw [voronoiUnion_def, Set.mem_iUnion₂] at hqA
    obtain ⟨w, hwA, hqw⟩ := hqA
    have huw : u ≠ w := fun heq ↦ huA (heq ▸ hwA)
    have ha_eq : a = 1 - b := by linarith
    have hb_ioc : b ∈ Set.Ioc 0 1 := ⟨hb_pos, by linarith⟩
    have hlt := ProbabilityTheory.norm_sub_lt_of_mem_voronoi_convex huw hp hb_ioc
    rw [ha_eq] at hqw
    have hge : ‖((1 - b) • p + b • ProbabilityTheory.triangularEmbed u) -
          ProbabilityTheory.triangularEmbed w‖ ≤
        ‖((1 - b) • p + b • ProbabilityTheory.triangularEmbed u) -
          ProbabilityTheory.triangularEmbed u‖ := by
      simpa [Complex.dist_eq] using ProbabilityTheory.mem_triangularVoronoiCell.mp hqw u
    linarith

/-- The open planar Voronoi region corresponding to a bounded hole `H ∈ holes D` inside
`ℂ \ voronoiUnion D`. -/
def holeVoronoiRegion (D H : Finset (ℤ × ℤ)) : Set ℂ :=
  voronoiUnion H \ voronoiUnion D

theorem holeVoronoiRegion_def (D H : Finset (ℤ × ℤ)) :
    holeVoronoiRegion D H = voronoiUnion H \ voronoiUnion D := by rfl

theorem holeVoronoiRegion_subset_compl (D H : Finset (ℤ × ℤ)) :
    holeVoronoiRegion D H ⊆ (voronoiUnion D)ᶜ :=
  fun _ h ↦ h.2

theorem holeVoronoiRegion_nonempty {D H : Finset (ℤ × ℤ)} (hH : H ∈ holes D) :
    (holeVoronoiRegion D H).Nonempty := by
  obtain ⟨v, hvH⟩ := holes_nonempty hH
  have hv_nD : v ∉ D :=
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (holes_subset_holeCells hH hvH)).1).2
  exact ⟨ProbabilityTheory.triangularEmbed v,
    triangularEmbed_mem_voronoiUnion_iff.mpr hvH,
    mt triangularEmbed_mem_voronoiUnion_iff.mp hv_nD⟩

theorem isBounded_holeVoronoiRegion (D H : Finset (ℤ × ℤ)) :
    Bornology.IsBounded (holeVoronoiRegion D H) :=
  (isCompact_voronoiUnion H).isBounded.subset Set.sdiff_subset

theorem isOpen_holeVoronoiRegion {D H : Finset (ℤ × ℤ)} (hH : H ∈ holes D) :
    IsOpen (holeVoronoiRegion D H) := by
  classical
  rw [isOpen_iff_forall_mem_open]
  intro z hz
  obtain ⟨hzH, hz_nD⟩ := hz
  rw [voronoiUnion_def, Set.mem_iUnion₂] at hzH
  obtain ⟨v, hvH, hzv⟩ := hzH
  have hfin := ProbabilityTheory.finite_triangularVoronoiCell_inter_of_isBounded
    (δ := 1) zero_lt_one (isCompact_closedBall z 1).isBounded
  let bad : Finset (ℤ × ℤ) := hfin.toFinset.filter (· ∉ H)
  let K : Set ℂ := ⋃ w ∈ bad, ProbabilityTheory.triangularVoronoiCell 1 w
  have hK_closed : IsClosed K :=
    bad.finite_toSet.isClosed_biUnion fun w _ ↦
      ProbabilityTheory.isClosed_triangularVoronoiCell 1 w
  have hz_nK : z ∉ K := by
    intro hzK
    rw [Set.mem_iUnion₂] at hzK
    obtain ⟨w, hw_bad, hzw⟩ := hzK
    have hw_nH : w ∉ H := (Finset.mem_filter.mp hw_bad).2
    have hinter : (ProbabilityTheory.triangularVoronoiCell 1 v ∩
        ProbabilityTheory.triangularVoronoiCell 1 w).Nonempty := ⟨z, hzv, hzw⟩
    rcases (ProbabilityTheory.voronoiCell_inter_nonempty_iff zero_lt_one v w).mp hinter with
      rfl | hadj
    · exact hw_nH hvH
    · have hv_box := holes_strictlyInsideBox hH v hvH
      have hadj_le := natAbs_max_adj_le hadj
      have h2 := boundRadius_ge_two D
      have hw_box : w ∈ boundingBox D := mem_boundingBox_iff.mpr (by omega)
      have hwD : w ∈ D := by
        by_contra hw_nD
        obtain ⟨v₀, _, rfl⟩ := mem_holes_iff.mp hH
        exact hw_nH ((primalComp_adj_iff hvH hadj).mpr (Finset.mem_sdiff.mpr ⟨hw_box, hw_nD⟩))
      exact hz_nD (voronoiUnion_def D ▸ Set.mem_biUnion hwD hzw)
  refine ⟨Kᶜ ∩ (voronoiUnion D)ᶜ ∩ Metric.ball z 1, ?_,
    (hK_closed.isOpen_compl.inter (isClosed_voronoiUnion D).isOpen_compl).inter
      Metric.isOpen_ball, ⟨⟨hz_nK, hz_nD⟩, Metric.mem_ball_self zero_lt_one⟩⟩
  rintro y ⟨⟨hy_nK, hy_nD⟩, hy_ball⟩
  obtain ⟨w, hyw⟩ := ProbabilityTheory.exists_mem_triangularVoronoiCell y
  have hw_fin : w ∈ hfin.toFinset :=
    hfin.mem_toFinset.mpr ⟨y, hyw, Metric.ball_subset_closedBall hy_ball⟩
  have hwH : w ∈ H := by
    by_contra hw_nH
    exact hy_nK (Set.mem_biUnion (Finset.mem_filter.mpr ⟨hw_fin, hw_nH⟩) hyw)
  exact ⟨voronoiUnion_def H ▸ Set.mem_biUnion hwH hyw, hy_nD⟩

theorem isConnected_holeVoronoiRegion {D H : Finset (ℤ × ℤ)} (hH : H ∈ holes D) :
    IsConnected (holeVoronoiRegion D H) := by
  have hself : ∀ v : ℤ × ℤ,
      ProbabilityTheory.triangularEmbed v ∈ ProbabilityTheory.triangularVoronoiCell 1 v :=
    fun v ↦ ProbabilityTheory.mem_triangularVoronoiCell.mpr fun _ ↦ by simp [dist_nonneg]
  have hjoin_cell : ∀ {v : ℤ × ℤ} (hv : v ∈ H) {p : ℂ}
      (hpV : p ∈ ProbabilityTheory.triangularVoronoiCell 1 v) (hp_nD : p ∉ voronoiUnion D),
      JoinedIn (holeVoronoiRegion D H) p (ProbabilityTheory.triangularEmbed v) := by
    intro v hv p hpV hp_nD
    have hv_nD : v ∉ D :=
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (holes_subset_holeCells hH hv)).1).2
    have hsub : segment ℝ p (ProbabilityTheory.triangularEmbed v) ⊆ holeVoronoiRegion D H := by
      intro q hq
      refine ⟨voronoiUnion_def H ▸ Set.mem_biUnion hv ?_,
        segment_to_center_disjoint_voronoiUnion hv_nD hpV hp_nD hq⟩
      exact (ProbabilityTheory.convex_triangularVoronoiCell 1 v).segment_subset hpV (hself v) hq
    exact (((convex_segment p (ProbabilityTheory.triangularEmbed v)).isPathConnected
      ⟨p, left_mem_segment ℝ _ _⟩).joinedIn _ (left_mem_segment ℝ _ _) _
      (right_mem_segment ℝ _ _)).mono hsub
  have hjoin_adj : ∀ {u v : ℤ × ℤ} (hu : u ∈ H) (hv : v ∈ H)
      (hadj : SimpleGraph.triangularLatticeGraph.Adj u v),
      JoinedIn (holeVoronoiRegion D H)
        (ProbabilityTheory.triangularEmbed u) (ProbabilityTheory.triangularEmbed v) := by
    intro u v hu hv hadj
    let m : ℂ := ((1 : ℝ) / 2) •
      (ProbabilityTheory.triangularEmbed u + ProbabilityTheory.triangularEmbed v)
    have hm_uv : m ∈ ProbabilityTheory.triangularVoronoiCell 1 u ∩
        ProbabilityTheory.triangularVoronoiCell 1 v := by
      simpa [m, Complex.real_smul, ← mul_add] using
        ProbabilityTheory.midpoint_mem_triangularVoronoiCell_of_adj zero_lt_one hadj
    have hm_seg : m ∈ ProbabilityTheory.primalSeg u v := by
      change m ∈ segment ℝ (ProbabilityTheory.triangularEmbed u)
        (ProbabilityTheory.triangularEmbed v)
      exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num,
        by simp [m, smul_add]⟩
    have hm_nD : m ∉ voronoiUnion D := by
      intro hmD
      rw [voronoiUnion_def, Set.mem_iUnion₂] at hmD
      obtain ⟨d, hdD, hmd⟩ := hmD
      rcases ProbabilityTheory.primalSeg_mem_voronoi_subset hadj hm_seg hmd with rfl | rfl
      · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (holes_subset_holeCells hH hu)).1).2 hdD
      · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (holes_subset_holeCells hH hv)).1).2 hdD
    exact (hjoin_cell hu hm_uv.1 hm_nD).symm.trans (hjoin_cell hv hm_uv.2 hm_nD)
  obtain ⟨v₀, hv₀⟩ := holes_nonempty hH
  have hv₀_reg : ProbabilityTheory.triangularEmbed v₀ ∈ holeVoronoiRegion D H :=
    ⟨triangularEmbed_mem_voronoiUnion_iff.mpr hv₀,
      mt triangularEmbed_mem_voronoiUnion_iff.mp
        (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (holes_subset_holeCells hH hv₀)).1).2⟩
  refine IsPathConnected.isConnected ⟨ProbabilityTheory.triangularEmbed v₀, hv₀_reg, ?_⟩
  intro y hy
  obtain ⟨hyH, hy_nD⟩ := hy
  rw [voronoiUnion_def, Set.mem_iUnion₂] at hyH
  obtain ⟨v, hvH, hyv⟩ := hyH
  obtain ⟨w, hw⟩ := holes_connected hH v₀ hv₀ v hvH
  have hwalk : ∀ {a b : ℤ × ℤ} (p : SimpleGraph.triangularLatticeGraph.Walk a b),
      (∀ q ∈ p.support, q ∈ H) →
      JoinedIn (holeVoronoiRegion D H)
        (ProbabilityTheory.triangularEmbed a) (ProbabilityTheory.triangularEmbed b) := by
    intro a b p hp
    induction p with
    | @nil a =>
      have haH := hp a (SimpleGraph.Walk.start_mem_support _)
      have ha_nD : a ∉ D :=
        (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (holes_subset_holeCells hH haH)).1).2
      exact JoinedIn.refl ⟨triangularEmbed_mem_voronoiUnion_iff.mpr haH,
        mt triangularEmbed_mem_voronoiUnion_iff.mp ha_nD⟩
    | @cons a b c hadj p' ih =>
      have haH : a ∈ H := hp a (SimpleGraph.Walk.start_mem_support _)
      have hbH : b ∈ H := hp b (SimpleGraph.Walk.support_cons hadj p' ▸
        List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _))
      exact (hjoin_adj haH hbH hadj).trans (ih fun q hq ↦
        hp q (SimpleGraph.Walk.support_cons hadj p' ▸ List.mem_cons_of_mem _ hq))
  exact (hwalk w hw).trans (hjoin_cell hvH hyv hy_nD).symm

theorem holeVoronoiRegion_disjoint {D H₁ H₂ : Finset (ℤ × ℤ)}
    (hH₁ : H₁ ∈ holes D) (hH₂ : H₂ ∈ holes D) (hne : H₁ ≠ H₂) :
    Disjoint (holeVoronoiRegion D H₁) (holeVoronoiRegion D H₂) := by
  rw [Set.disjoint_left]
  intro z hz₁ hz₂
  obtain ⟨u, hu₁, hzu⟩ := Set.mem_iUnion₂.mp (voronoiUnion_def H₁ ▸ hz₁.1)
  obtain ⟨v, hv₂, hzv⟩ := Set.mem_iUnion₂.mp (voronoiUnion_def H₂ ▸ hz₂.1)
  rcases (ProbabilityTheory.voronoiCell_inter_nonempty_iff zero_lt_one u v).mp ⟨z, hzu, hzv⟩ with
    rfl | hadj
  · exact Finset.disjoint_left.mp (holes_pairwise_disjoint hH₁ hH₂ hne) hu₁ hv₂
  · have hv_bs := (Finset.mem_sdiff.mp (holes_subset_holeCells hH₂ hv₂)).1
    obtain ⟨w₀, _, rfl⟩ := mem_holes_iff.mp hH₁
    have hv₁ := (primalComp_adj_iff hu₁ hadj).mpr hv_bs
    exact Finset.disjoint_left.mp (holes_pairwise_disjoint hH₁ hH₂ hne) hv₁ hv₂

/-- The unique unbounded complementary region `ℂ \ (voronoiUnion D ∪ ⋃ H ∈ holes D, ...)`
of the selected Voronoi hexagon union. -/
def unboundedComplVoronoiRegion (D : Finset (ℤ × ℤ)) : Set ℂ :=
  (voronoiUnion D)ᶜ \ ⋃ H ∈ holes D, holeVoronoiRegion D H

private lemma D_strictInsideBox (D : Finset (ℤ × ℤ)) :
    ∀ v ∈ D, max v.1.natAbs v.2.natAbs ≤ boundRadius D - 1 := fun v hv ↦ by
  have := strictlyInsideBox_of_mem_D hv; omega

private lemma fillHoles_contains_D_and_holes {D : Finset (ℤ × ℤ)} :
    D ⊆ fillHoles D D ∧ ∀ H ∈ holes D, H ⊆ fillHoles D D := by
  refine ⟨subset_fillHoles (D_strictInsideBox D), fun H hH v hvH ↦ ?_⟩
  have hhc := holes_subset_holeCells hH hvH
  rw [holeCells, Finset.mem_sdiff, Finset.mem_sdiff] at hhc
  rw [fillHoles_def]
  exact Finset.mem_sdiff.mpr ⟨hhc.1.1, hhc.2⟩

private lemma not_mem_voronoiUnion_fillHoles_imp {D : Finset (ℤ × ℤ)} {q : ℂ}
    (hq : q ∉ voronoiUnion (fillHoles D D)) : q ∈ unboundedComplVoronoiRegion D := by
  obtain ⟨hD_sub, hH_sub⟩ := fillHoles_contains_D_and_holes (D := D)
  refine ⟨fun hm ↦ hq (voronoiUnion_mono hD_sub hm), ?_⟩
  rw [Set.mem_iUnion₂]
  rintro ⟨H, hH, hqH⟩
  exact hq (voronoiUnion_mono (hH_sub H hH) hqH.1)

theorem not_isBounded_unboundedComplVoronoiRegion (D : Finset (ℤ × ℤ)) :
    ¬ Bornology.IsBounded (unboundedComplVoronoiRegion D) := by
  intro hbdd
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall 0 |>.mp hbdd
  obtain ⟨n, hn⟩ := exists_nat_gt R
  let u : ℤ × ℤ := ((boundRadius D + 1 + n : ℤ), 0)
  have hu_nfill : u ∉ fillHoles D D := by
    intro hfill
    rw [fillHoles_def, Finset.mem_sdiff, mem_boundingBox_iff] at hfill
    have hle := hfill.1
    dsimp only [u] at hle
    omega
  have hu_mem : ProbabilityTheory.triangularEmbed u ∈ unboundedComplVoronoiRegion D :=
    not_mem_voronoiUnion_fillHoles_imp (mt triangularEmbed_mem_voronoiUnion_iff.mp hu_nfill)
  have hle := Metric.mem_closedBall.mp (hR hu_mem)
  have hnorm : (boundRadius D + 1 + n : ℝ) ≤ dist (ProbabilityTheory.triangularEmbed u) 0 := by
    rw [dist_zero_right]
    have hre : (ProbabilityTheory.triangularEmbed u).re = (boundRadius D + 1 + n : ℝ) := by
      simp [u, ProbabilityTheory.re_triangularEmbed]
    calc (boundRadius D + 1 + n : ℝ) = |(ProbabilityTheory.triangularEmbed u).re| := by
          rw [hre, abs_of_nonneg (by positivity)]
      _ ≤ ‖ProbabilityTheory.triangularEmbed u‖ := Complex.abs_re_le_norm _
  have h1 : (n : ℝ) ≤ (boundRadius D + 1 + n : ℝ) :=
    le_add_of_nonneg_left (by positivity)
  linarith

theorem isConnected_unboundedComplVoronoiRegion (D : Finset (ℤ × ℤ)) :
    IsConnected (unboundedComplVoronoiRegion D) := by
  have hanc_nfill : farAnchor D ∈ ((fillHoles D D : Set (ℤ × ℤ))ᶜ) := by
    simp only [Set.mem_compl_iff, Finset.mem_coe, fillHoles_def, Finset.mem_sdiff,
      not_and_or, not_not]
    exact Or.inr (farAnchor_mem_outerCompl (D_strictInsideBox D))
  have hanc_mem : ProbabilityTheory.triangularEmbed (farAnchor D) ∈
      unboundedComplVoronoiRegion D :=
    not_mem_voronoiUnion_fillHoles_imp (mt triangularEmbed_mem_voronoiUnion_iff.mp hanc_nfill)
  have hadj_join : ∀ {a b : ℤ × ℤ}, a ∈ ((fillHoles D D : Set (ℤ × ℤ))ᶜ) →
      b ∈ ((fillHoles D D : Set (ℤ × ℤ))ᶜ) →
      SimpleGraph.triangularLatticeGraph.Adj a b →
      JoinedIn (unboundedComplVoronoiRegion D)
        (ProbabilityTheory.triangularEmbed a) (ProbabilityTheory.triangularEmbed b) := by
    intro a b ha hb hadj
    have hsub : ProbabilityTheory.primalSeg a b ⊆ unboundedComplVoronoiRegion D := by
      intro q hq
      refine not_mem_voronoiUnion_fillHoles_imp ?_
      intro hq_fill
      rw [voronoiUnion_def, Set.mem_iUnion₂] at hq_fill
      obtain ⟨w, hw, hqw⟩ := hq_fill
      rcases ProbabilityTheory.primalSeg_mem_voronoi_subset hadj hq hqw with rfl | rfl
      · exact ha hw
      · exact hb hw
    exact (((convex_segment _ _).isPathConnected
      ⟨_, left_mem_segment ℝ _ _⟩).joinedIn _ (left_mem_segment ℝ _ _) _
      (right_mem_segment ℝ _ _)).mono hsub
  refine IsPathConnected.isConnected ⟨ProbabilityTheory.triangularEmbed (farAnchor D), hanc_mem, ?_⟩
  intro z hz
  obtain ⟨u, hzu⟩ := ProbabilityTheory.exists_mem_triangularVoronoiCell z
  have hu_nfill : u ∈ ((fillHoles D D : Set (ℤ × ℤ))ᶜ) := by
    intro hu_fill
    rw [Finset.mem_coe] at hu_fill
    by_cases huD : u ∈ D
    · exact hz.1 (voronoiUnion_def D ▸ Set.mem_biUnion huD hzu)
    · have hu_hc : u ∈ holeCells D := by
        rw [fillHoles_def, Finset.mem_sdiff] at hu_fill
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hu_fill.1, huD⟩, hu_fill.2⟩
      set H := ProbabilityTheory.primalComp (boundingBox D \ D) u
      have hH : H ∈ holes D := mem_holes_iff.mpr ⟨u, hu_hc, rfl⟩
      have huH : u ∈ H := mem_primalComp_self (Finset.mem_sdiff.mp hu_hc).1
      exact hz.2 (Set.mem_biUnion hH ⟨voronoiUnion_def H ▸ Set.mem_biUnion huH hzu, hz.1⟩)
  have hseg_z : segment ℝ z (ProbabilityTheory.triangularEmbed u) ⊆
      unboundedComplVoronoiRegion D := by
    rintro q ⟨a, b, ha, hb, hab, rfl⟩
    rcases hb.eq_or_lt with rfl | hb_pos
    · rwa [show a = 1 by linarith, one_smul, zero_smul, add_zero]
    · refine not_mem_voronoiUnion_fillHoles_imp ?_
      intro hq_fill
      rw [voronoiUnion_def, Set.mem_iUnion₂] at hq_fill
      obtain ⟨w, hw, hqw⟩ := hq_fill
      have huw : u ≠ w := fun heq ↦ hu_nfill (heq ▸ hw)
      have ha_eq : a = 1 - b := by linarith
      have hlt := ProbabilityTheory.norm_sub_lt_of_mem_voronoi_convex huw hzu ⟨hb_pos, by linarith⟩
      rw [ha_eq] at hqw
      have hge : ‖((1 - b) • z + b • ProbabilityTheory.triangularEmbed u) -
            ProbabilityTheory.triangularEmbed w‖ ≤
          ‖((1 - b) • z + b • ProbabilityTheory.triangularEmbed u) -
            ProbabilityTheory.triangularEmbed u‖ := by
        simpa [Complex.dist_eq] using ProbabilityTheory.mem_triangularVoronoiCell.mp hqw u
      linarith
  have hz_to_u : JoinedIn (unboundedComplVoronoiRegion D) z (ProbabilityTheory.triangularEmbed u) :=
    (((convex_segment z _).isPathConnected ⟨z, left_mem_segment ℝ _ _⟩).joinedIn _
      (left_mem_segment ℝ _ _) _ (right_mem_segment ℝ _ _)).mono hseg_z
  obtain ⟨w, hw⟩ := compl_fillHoles_walk_to_farAnchor (D_strictInsideBox D) hu_nfill
  have hwalk : ∀ {a b : ℤ × ℤ} (p : SimpleGraph.triangularLatticeGraph.Walk a b),
      (∀ q ∈ p.support, q ∈ ((fillHoles D D : Set (ℤ × ℤ))ᶜ)) →
      JoinedIn (unboundedComplVoronoiRegion D)
        (ProbabilityTheory.triangularEmbed a) (ProbabilityTheory.triangularEmbed b) := by
    intro a b p hp
    induction p with
    | @nil a =>
      exact JoinedIn.refl (not_mem_voronoiUnion_fillHoles_imp
        (mt triangularEmbed_mem_voronoiUnion_iff.mp (hp a (SimpleGraph.Walk.start_mem_support _))))
    | @cons a b c hadj p' ih =>
      have ha' := hp a (SimpleGraph.Walk.start_mem_support _)
      have hb' := hp b (SimpleGraph.Walk.support_cons hadj p' ▸
        List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _))
      exact (hadj_join ha' hb' hadj).trans (ih fun q hq ↦
        hp q (SimpleGraph.Walk.support_cons hadj p' ▸ List.mem_cons_of_mem _ hq))
  exact (hz_to_u.trans (hwalk w hw)).symm

/-- The number of bounded planar connected components of `ℂ \ voronoiUnion D` equals
`(holes D).card`. -/
theorem natCard_bounded_connectedComponents_compl_voronoiUnion_eq (D : Finset (ℤ × ℤ)) :
    Nat.card {K : ConnectedComponents ↥((voronoiUnion D)ᶜ) //
      Bornology.IsBounded (Subtype.val '' (ConnectedComponents.mk ⁻¹' {K}))} = (holes D).card := by
  classical
  let X := ↥((voronoiUnion D)ᶜ)
  let ι := Option {H : Finset (ℤ × ℤ) // H ∈ holes D}
  let U : ι → Set X := fun
    | none => Subtype.val ⁻¹' unboundedComplVoronoiRegion D
    | some H => Subtype.val ⁻¹' holeVoronoiRegion D H.1
  have hU_closed : ∀ i : ι, IsClosed (U i) := by
    rintro (_ | H)
    · have hpre : U none = (⋃ H : {H : Finset (ℤ × ℤ) // H ∈ holes D},
          Subtype.val ⁻¹' holeVoronoiRegion D H.1)ᶜ := by
        ext ⟨z, hz⟩
        have hz' : z ∉ voronoiUnion D := hz
        simp [U, unboundedComplVoronoiRegion, hz']
      rw [hpre, isClosed_compl_iff]
      exact isOpen_iUnion fun H ↦ (isOpen_holeVoronoiRegion H.2).preimage continuous_subtype_val
    · have hpre : U (some H) = Subtype.val ⁻¹' voronoiUnion H.1 := by
        ext ⟨z, hz⟩
        have hz' : z ∉ voronoiUnion D := hz
        simp [U, holeVoronoiRegion, hz']
      rw [hpre]
      exact (isClosed_voronoiUnion H.1).preimage continuous_subtype_val
  have hU_disj : Pairwise (Function.onFun Disjoint U) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    rintro ⟨z, hz⟩ hx₁ hx₂
    rcases i with _ | H₁ <;> rcases j with _ | H₂
    · exact hij rfl
    · exact hx₁.2 (Set.mem_biUnion H₂.2 hx₂)
    · exact hx₂.2 (Set.mem_biUnion H₁.2 hx₁)
    · exact Set.disjoint_left.mp
        (holeVoronoiRegion_disjoint H₁.2 H₂.2 (fun h ↦ hij (congrArg some (Subtype.ext h))))
        hx₁ hx₂
  have hU_union : ⋃ i : ι, U i = Set.univ := by
    ext ⟨z, hz⟩
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hex : ∃ H ∈ holes D, z ∈ holeVoronoiRegion D H
    · obtain ⟨H, hH, hzH⟩ := hex
      exact ⟨some ⟨H, hH⟩, hzH⟩
    · exact ⟨none, hz, by simpa [Set.mem_iUnion₂] using hex⟩
  have hU_conn : ∀ i : ι, IsConnected (U i) := by
    intro i
    have himg : Subtype.val '' U i = match i with
        | none => unboundedComplVoronoiRegion D
        | some H => holeVoronoiRegion D H.1 := by
      rcases i with _ | H <;> rw [Set.image_preimage_eq_iff, Subtype.range_coe]
      · exact Set.sdiff_subset
      · exact holeVoronoiRegion_subset_compl D H.1
    have hci : IsConnected (Subtype.val '' U i) := by
      rw [himg]
      rcases i with _ | H
      · exact isConnected_unboundedComplVoronoiRegion D
      · exact isConnected_holeVoronoiRegion H.2
    obtain ⟨w, hw⟩ := hci.nonempty
    have hw_sub : w ∈ (voronoiUnion D)ᶜ := by
      rw [himg] at hw
      rcases i with _ | H
      · exact hw.1
      · exact holeVoronoiRegion_subset_compl D H.1 hw
    have hw_U : ⟨w, hw_sub⟩ ∈ U i := by
      rw [himg] at hw
      rcases i with _ | H <;> exact hw
    refine ⟨⟨⟨w, hw_sub⟩, hw_U⟩, ?_⟩
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
    exact hci.isPreconnected
  have hU_clopen : ∀ i : ι, IsClopen (U i) :=
    TauCeti.isClopen_of_finite_pairwiseDisjoint_closed_cover hU_closed hU_disj hU_union
  have hU_fiber : ∀ (i : ι) {x : X}, x ∈ U i →
      (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x} : Set X) = U i := by
    intro i x hx
    rw [connectedComponents_preimage_singleton]
    exact Set.Subset.antisymm ((hU_clopen i).connectedComponent_subset hx)
      ((hU_conn i).isPreconnected.subset_connectedComponent hx)
  let rep : ι → X := fun i ↦ (hU_conn i).nonempty.some
  have hrep_mem : ∀ i, rep i ∈ U i := fun i ↦ (hU_conn i).nonempty.some_mem
  let f : {H : Finset (ℤ × ℤ) // H ∈ holes D} →
      {K : ConnectedComponents X //
        Bornology.IsBounded (Subtype.val '' (ConnectedComponents.mk ⁻¹' {K}))} :=
    fun H ↦ ⟨ConnectedComponents.mk (rep (some H)), by
      rw [hU_fiber (some H) (hrep_mem (some H)),
        show Subtype.val '' U (some H) = holeVoronoiRegion D H.1 by
          rw [Set.image_preimage_eq_iff, Subtype.range_coe]
          exact holeVoronoiRegion_subset_compl D H.1]
      exact isBounded_holeVoronoiRegion D H.1⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨fun H₁ H₂ heq ↦ ?_, fun ⟨K, hKbdd⟩ ↦ ?_⟩
    · have hmk : ConnectedComponents.mk (rep (some H₁)) = ConnectedComponents.mk (rep (some H₂)) :=
        congrArg Subtype.val heq
      have hU_eq : U (some H₁) = U (some H₂) := by
        rw [← hU_fiber (some H₁) (hrep_mem (some H₁)),
          ← hU_fiber (some H₂) (hrep_mem (some H₂)), hmk]
      by_contra hne
      have hne' : (some H₁ : ι) ≠ some H₂ := fun h ↦ hne (Option.some.inj h)
      exact Set.disjoint_left.mp (hU_disj hne') (hrep_mem (some H₁)) (hU_eq ▸ hrep_mem (some H₁))
    · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe K
      have hx_univ : x ∈ ⋃ i : ι, U i := hU_union ▸ Set.mem_univ x
      rw [Set.mem_iUnion] at hx_univ
      obtain ⟨i, hxi⟩ := hx_univ
      rcases i with _ | H
      · exfalso
        rw [hU_fiber none hxi, show Subtype.val '' U none = unboundedComplVoronoiRegion D by
          rw [Set.image_preimage_eq_iff, Subtype.range_coe]; exact Set.sdiff_subset] at hKbdd
        exact not_isBounded_unboundedComplVoronoiRegion D hKbdd
      · refine ⟨H, Subtype.ext ?_⟩
        have hfib : (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x} : Set X) =
            ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk (rep (some H))} :=
          (hU_fiber (some H) hxi).trans (hU_fiber (some H) (hrep_mem (some H))).symm
        have hx_mem : x ∈ ConnectedComponents.mk ⁻¹'
            {ConnectedComponents.mk (rep (some H))} := hfib ▸ rfl
        exact hx_mem.symm
  rw [← Nat.card_congr (Equiv.ofBijective f hf_bij), Nat.card_eq_fintype_card, Fintype.card_coe]

/-- **Planar Voronoi and Jordan-hole formulation of Corollary**: for every
finite set of selected cells $R \subset \mathbb{Z}^2$ with triangular-lattice image
$D = \Phi_{\mathrm{tri}}(R)$, the number of extracted boundary cycles equals the number of
topological connected components of `voronoiUnion D` in $\mathbb{C}$ plus the number of bounded
topological connected components of `ℂ \ voronoiUnion D`. -/
theorem boundaryCycleCount_eq_voronoi_components_add_bounded_holes (R : Finset (ℤ × ℤ)) :
    (boundaryCycleDecomposition R).length =
      Nat.card (ConnectedComponents ↥(voronoiUnion (R.image staggeredToTri))) +
      Nat.card {K : ConnectedComponents ↥((voronoiUnion (R.image staggeredToTri))ᶜ) //
        Bornology.IsBounded (Subtype.val '' (ConnectedComponents.mk ⁻¹' {K}))} := by
  rw [boundaryCycleCount_eq_components_add_holes, selectedComponentCount_def, holeCount,
    natCard_connectedComponents_voronoiUnion_eq,
    natCard_bounded_connectedComponents_compl_voronoiUnion_eq]

/-- Every boundary cycle orbit embeds as a geometric Jordan curve (`TauCeti.IsJordanCurve`). -/
theorem isJordanCurve_hexCycleCurve_of_mem_bdryOrbitReps {R : Finset (ℤ × ℤ)}
    {d : ProbabilityTheory.HexDirEdge}
    (hd : d ∈ bdryOrbitReps (R.image staggeredToTri)) :
    TauCeti.IsJordanCurve (ProbabilityTheory.hexCycleCurve (R.image staggeredToTri) d) :=
  ProbabilityTheory.isJordanCurve_hexCycleCurve (bdryOrbitReps_mem_bdryEdges _ hd)

/-- Distinct extracted boundary cycles embed as pairwise disjoint Jordan curves in $\mathbb{C}$. -/
theorem pairwiseDisjoint_hexCycleCurve_bdryOrbitReps (R : Finset (ℤ × ℤ)) :
    (bdryOrbitReps (R.image staggeredToTri)).Pairwise
      (Function.onFun Disjoint (ProbabilityTheory.hexCycleCurve (R.image staggeredToTri))) := by
  set D := R.image staggeredToTri
  refine (bdryOrbitReps_pairwise_disjoint D).imp_of_mem fun {d₁ d₂} hd₁ hd₂ hdisj ↦ ?_
  rw [Function.onFun, Set.disjoint_left]
  intro z hz₁ hz₂
  have h1_bdry := bdryOrbitReps_mem_bdryEdges D hd₁
  have h2_bdry := bdryOrbitReps_mem_bdryEdges D hd₂
  rw [ProbabilityTheory.hexCycleCurve_eq_biUnion h1_bdry, Set.mem_iUnion] at hz₁
  rw [ProbabilityTheory.hexCycleCurve_eq_biUnion h2_bdry, Set.mem_iUnion] at hz₂
  obtain ⟨⟨k₁, hk₁⟩, hz₁'⟩ := hz₁
  obtain ⟨⟨k₂, hk₂⟩, hz₂'⟩ := hz₂
  set e₁ := (ProbabilityTheory.bdryNext D)^[k₁] d₁
  set e₂ := (ProbabilityTheory.bdryNext D)^[k₂] d₂
  have he₁_orb : e₁ ∈ bdryOrbitFinset D d₁ :=
    mem_bdryOrbitFinset_iff.mpr ⟨k₁, hk₁, rfl⟩
  have he₂_orb : e₂ ∈ bdryOrbitFinset D d₂ :=
    mem_bdryOrbitFinset_iff.mpr ⟨k₂, hk₂, rfl⟩
  have hne : e₁ ≠ e₂ := fun heq ↦ Finset.disjoint_left.mp hdisj he₁_orb (heq ▸ he₂_orb)
  have hrev : e₁ ≠ ProbabilityTheory.hexRev e₂ := by
    intro heq
    have h1m := ProbabilityTheory.mem_bdryEdges_iff.mp
      (bdryOrbitFinset_subset_bdryEdges h1_bdry he₁_orb)
    have h2m := ProbabilityTheory.mem_bdryEdges_iff.mp
      (bdryOrbitFinset_subset_bdryEdges h2_bdry he₂_orb)
    rw [heq, ProbabilityTheory.hexLeft_hexRev] at h1m
    exact h2m.2 h1m.1
  obtain ⟨hz₁_end, hz₂_end⟩ := ProbabilityTheory.dualSeg_inter_subset_endpoints hne hrev hz₁' hz₂'
  have hex₁ : ∃ e₁' ∈ bdryOrbitFinset D d₁, z = ProbabilityTheory.hexEmbed e₁'.1 := by
    rcases hz₁_end with hz₁_end | hz₁_end
    · exact ⟨e₁, he₁_orb, hz₁_end⟩
    · refine ⟨ProbabilityTheory.bdryNext D e₁, bdryNext_mem_bdryOrbitFinset h1_bdry he₁_orb, ?_⟩
      rwa [ProbabilityTheory.bdryNext_source]
  have hex₂ : ∃ e₂' ∈ bdryOrbitFinset D d₂, z = ProbabilityTheory.hexEmbed e₂'.1 := by
    rcases hz₂_end with hz₂_end | hz₂_end
    · exact ⟨e₂, he₂_orb, hz₂_end⟩
    · refine ⟨ProbabilityTheory.bdryNext D e₂, bdryNext_mem_bdryOrbitFinset h2_bdry he₂_orb, ?_⟩
      rwa [ProbabilityTheory.bdryNext_source]
  obtain ⟨e₁', he₁'_orb, hz₁_eq⟩ := hex₁
  obtain ⟨e₂', he₂'_orb, hz₂_eq⟩ := hex₂
  have hsrc : e₁'.1 = e₂'.1 := ProbabilityTheory.hexEmbed_injective (hz₁_eq.symm.trans hz₂_eq)
  have he'_eq : e₁' = e₂' := ProbabilityTheory.bdryEdges_source_inj
    (bdryOrbitFinset_subset_bdryEdges h1_bdry he₁'_orb)
    (bdryOrbitFinset_subset_bdryEdges h2_bdry he₂'_orb) hsrc
  exact Finset.disjoint_left.mp hdisj he₁'_orb (he'_eq ▸ he₂'_orb)

end PlanarVoronoiAndJordanTopology

end Papers.arxiv_2610_25451
