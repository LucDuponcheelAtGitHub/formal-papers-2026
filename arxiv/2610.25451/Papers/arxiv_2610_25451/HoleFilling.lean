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

public import Papers.arxiv_2610_25451.BoundaryCycles
import TauCeti.Topology.ConnectedComponents

/-!
# Primal Components, Voronoi Unions, and Hole-Filling Jordan Domains

Formalization of primal connected components of a finite selected cell set on the triangular
lattice, connectedness of the closed Voronoi hexagon union of each primal component, and the
bounding-box hole-filling construction turning each component or bounded hole into a hexagonal
Jordan domain (`ProbabilityTheory.IsHexJordanDomain`).

## Main declarations

- `mem_primalComp_self`, `selectedComponents`, `selectedComponentCount`, `voronoiUnion`,
  `isConnected_voronoiUnion_of_mem_selectedComponents`,
  `voronoiUnion_disjoint_of_mem_selectedComponents`,
  `natCard_connectedComponents_voronoiUnion_eq`: primal connected components $c$ of the selected
  cell set $D = \Phi_{\mathrm{tri}}(R)$, connectedness and pairwise disjointness of their closed
  Voronoi hexagon unions in $\mathbb{C}$, and exact equality with
  `Nat.card (ConnectedComponents ↥(voronoiUnion D))`.
- `boundRadius`, `boundingBox`, `farAnchor`, `outerCompl`, `fillHoles`,
  `isHexJordanDomain_fillHoles`: hole-filling construction producing a hexagonal Jordan domain
  `ProbabilityTheory.IsHexJordanDomain` for any nonempty primal-connected lattice region strictly
  inside `boundingBox D`.

## Source correspondence

- `hexagones_boundary.tex` (`arXiv:2610.25451`), Section "Boundary
  cancellation and cycle decomposition", Corollary: component decomposition,
  Voronoi hexagon connectedness and topological component count in $\mathbb{C}$, and hole-filling
  Jordan domain lemma.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_25451

section PrimalComponentsAndVoronoi

theorem mem_primalComp_self {S : Finset (ℤ × ℤ)} {w₀ : ℤ × ℤ} (hw₀ : w₀ ∈ S) :
    w₀ ∈ ProbabilityTheory.primalComp S w₀ :=
  ProbabilityTheory.mem_primalComp_iff.mpr ⟨hw₀, .nil, fun p hp ↦ by
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hp; rwa [hp]⟩

theorem primalComp_subset {S : Finset (ℤ × ℤ)} (w₀ : ℤ × ℤ) :
    ProbabilityTheory.primalComp S w₀ ⊆ S :=
  fun _ hv ↦ (ProbabilityTheory.mem_primalComp_iff.mp hv).1

theorem primalComp_connected {S : Finset (ℤ × ℤ)} (w₀ : ℤ × ℤ) :
    ProbabilityTheory.IsPrimalConnected (ProbabilityTheory.primalComp S w₀ : Set (ℤ × ℤ)) := by
  intro u hu v hv
  simp only [Finset.mem_coe, ProbabilityTheory.mem_primalComp_iff] at hu hv
  obtain ⟨_, wu, hwu⟩ := hu
  obtain ⟨_, wv, hwv⟩ := hv
  refine ⟨wu.reverse.append wv, fun p hp ↦ ?_⟩
  simp only [Finset.mem_coe, ProbabilityTheory.mem_primalComp_iff]
  rw [SimpleGraph.Walk.support_append] at hp
  rcases List.mem_append.mp hp with h1 | h2
  · have hmem := List.mem_reverse.mp (SimpleGraph.Walk.support_reverse wu ▸ h1)
    exact ⟨hwu p hmem, wu.takeUntil p hmem,
      fun q hq ↦ hwu q (SimpleGraph.Walk.support_takeUntil_subset_support wu hmem hq)⟩
  · have hmem := List.mem_of_mem_tail h2
    exact ⟨hwv p hmem, wv.takeUntil p hmem,
      fun q hq ↦ hwv q (SimpleGraph.Walk.support_takeUntil_subset_support wv hmem hq)⟩

theorem primalComp_eq_of_mem {S : Finset (ℤ × ℤ)} {w₀ v : ℤ × ℤ}
    (hv : v ∈ ProbabilityTheory.primalComp S w₀) :
    ProbabilityTheory.primalComp S v = ProbabilityTheory.primalComp S w₀ := by
  obtain ⟨_, w, hw⟩ := ProbabilityTheory.mem_primalComp_iff.mp hv
  ext u
  rw [ProbabilityTheory.mem_primalComp_iff, ProbabilityTheory.mem_primalComp_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨wu, hwu⟩ ↦ ?_, fun ⟨wu, hwu⟩ ↦ ?_⟩
  · refine ⟨w.append wu, fun p hp ↦ ?_⟩
    rw [SimpleGraph.Walk.support_append] at hp
    rcases List.mem_append.mp hp with h1 | h2
    · exact hw p h1
    · exact hwu p (List.mem_of_mem_tail h2)
  · refine ⟨w.reverse.append wu, fun p hp ↦ ?_⟩
    rw [SimpleGraph.Walk.support_append] at hp
    rcases List.mem_append.mp hp with h1 | h2
    · exact hw p (List.mem_reverse.mp (SimpleGraph.Walk.support_reverse w ▸ h1))
    · exact hwu p (List.mem_of_mem_tail h2)

theorem primalComp_adj_iff {S : Finset (ℤ × ℤ)} {w₀ u v : ℤ × ℤ}
    (hu : u ∈ ProbabilityTheory.primalComp S w₀)
    (hadj : SimpleGraph.triangularLatticeGraph.Adj u v) :
    v ∈ ProbabilityTheory.primalComp S w₀ ↔ v ∈ S := by
  refine ⟨fun hv ↦ primalComp_subset w₀ hv, fun hvS ↦ ?_⟩
  obtain ⟨_, wu, hwu⟩ := ProbabilityTheory.mem_primalComp_iff.mp hu
  refine ProbabilityTheory.mem_primalComp_iff.mpr ⟨hvS, wu.append (.cons hadj .nil), fun p hp ↦ ?_⟩
  rw [SimpleGraph.Walk.support_append] at hp
  rcases List.mem_append.mp hp with h1 | h2
  · exact hwu p h1
  · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
      List.tail_cons, List.mem_singleton] at h2
    rwa [h2]

/-- The finite set of primal connected components of `D` in `SimpleGraph.triangularLatticeGraph`. -/
noncomputable def selectedComponents (D : Finset (ℤ × ℤ)) : Finset (Finset (ℤ × ℤ)) :=
  D.image (ProbabilityTheory.primalComp D)

/-- The number $c$ of connected components of the selected cell set $R$. -/
noncomputable def selectedComponentCount (R : Finset (ℤ × ℤ)) : ℕ :=
  (selectedComponents (R.image staggeredToTri)).card

theorem selectedComponentCount_def (R : Finset (ℤ × ℤ)) :
    selectedComponentCount R = (selectedComponents (R.image staggeredToTri)).card := by rfl

theorem mem_selectedComponents_iff {D C : Finset (ℤ × ℤ)} :
    C ∈ selectedComponents D ↔ ∃ v ∈ D, ProbabilityTheory.primalComp D v = C := by
  simp [selectedComponents]

theorem selectedComponents_subset {D C : Finset (ℤ × ℤ)} (hC : C ∈ selectedComponents D) :
    C ⊆ D := by
  obtain ⟨v, _, rfl⟩ := mem_selectedComponents_iff.mp hC
  exact primalComp_subset v

theorem selectedComponents_nonempty {D C : Finset (ℤ × ℤ)} (hC : C ∈ selectedComponents D) :
    C.Nonempty := by
  obtain ⟨v, hv, rfl⟩ := mem_selectedComponents_iff.mp hC
  exact ⟨v, mem_primalComp_self hv⟩

theorem selectedComponents_connected {D C : Finset (ℤ × ℤ)} (hC : C ∈ selectedComponents D) :
    ProbabilityTheory.IsPrimalConnected (C : Set (ℤ × ℤ)) := by
  obtain ⟨v, _, rfl⟩ := mem_selectedComponents_iff.mp hC
  exact primalComp_connected v

theorem selectedComponents_adj_iff {D C : Finset (ℤ × ℤ)} (hC : C ∈ selectedComponents D)
    {u v : ℤ × ℤ} (hu : u ∈ C) (hadj : SimpleGraph.triangularLatticeGraph.Adj u v) :
    v ∈ C ↔ v ∈ D := by
  obtain ⟨w₀, _, rfl⟩ := mem_selectedComponents_iff.mp hC
  exact primalComp_adj_iff hu hadj

theorem selectedComponents_pairwise_disjoint {D C₁ C₂ : Finset (ℤ × ℤ)}
    (hC₁ : C₁ ∈ selectedComponents D) (hC₂ : C₂ ∈ selectedComponents D) (hne : C₁ ≠ C₂) :
    Disjoint C₁ C₂ := by
  obtain ⟨v₁, _, rfl⟩ := mem_selectedComponents_iff.mp hC₁
  obtain ⟨v₂, _, rfl⟩ := mem_selectedComponents_iff.mp hC₂
  rw [Finset.disjoint_left]
  intro u hu₁ hu₂
  exact hne ((primalComp_eq_of_mem hu₁).symm.trans (primalComp_eq_of_mem hu₂))

theorem existsUnique_selectedComponent_mem {D : Finset (ℤ × ℤ)} {v : ℤ × ℤ} (hv : v ∈ D) :
    ∃! C ∈ selectedComponents D, v ∈ C := by
  refine ⟨ProbabilityTheory.primalComp D v,
    ⟨mem_selectedComponents_iff.mpr ⟨v, hv, rfl⟩, mem_primalComp_self hv⟩, ?_⟩
  rintro C ⟨hC, hvC⟩
  obtain ⟨w, _, rfl⟩ := mem_selectedComponents_iff.mp hC
  exact (primalComp_eq_of_mem hvC).symm

/-- The closed planar union of unit Voronoi hexagons selected by `D`. -/
def voronoiUnion (D : Finset (ℤ × ℤ)) : Set ℂ :=
  ⋃ v ∈ D, ProbabilityTheory.triangularVoronoiCell 1 v

theorem voronoiUnion_def (D : Finset (ℤ × ℤ)) :
    voronoiUnion D = ⋃ v ∈ D, ProbabilityTheory.triangularVoronoiCell 1 v := by rfl

theorem voronoiUnion_mono {A B : Finset (ℤ × ℤ)} (hAB : A ⊆ B) :
    voronoiUnion A ⊆ voronoiUnion B := by
  intro z hz
  rw [voronoiUnion_def, Set.mem_iUnion₂] at hz ⊢
  obtain ⟨v, hvA, hzv⟩ := hz
  exact ⟨v, hAB hvA, hzv⟩

theorem isClosed_voronoiUnion (D : Finset (ℤ × ℤ)) : IsClosed (voronoiUnion D) :=
  D.finite_toSet.isClosed_biUnion fun v _ ↦ ProbabilityTheory.isClosed_triangularVoronoiCell 1 v

theorem isCompact_voronoiUnion (D : Finset (ℤ × ℤ)) : IsCompact (voronoiUnion D) :=
  D.finite_toSet.isCompact_biUnion fun v _ ↦
    ProbabilityTheory.isCompact_triangularVoronoiCell zero_lt_one v

theorem voronoiUnion_eq_biUnion_selectedComponents (D : Finset (ℤ × ℤ)) :
    voronoiUnion D = ⋃ C ∈ selectedComponents D, voronoiUnion C := by
  ext z
  simp only [voronoiUnion_def, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨v, hvD, hzv⟩
    obtain ⟨C, ⟨hC, hvC⟩, _⟩ := existsUnique_selectedComponent_mem hvD
    exact ⟨C, hC, v, hvC, hzv⟩
  · rintro ⟨C, hC, v, hvC, hzv⟩
    exact ⟨v, selectedComponents_subset hC hvC, hzv⟩

theorem exists_hexDirEdge_of_adj {u v : ℤ × ℤ}
    (h : SimpleGraph.triangularLatticeGraph.Adj u v) :
    ∃ e : ProbabilityTheory.HexDirEdge,
      ProbabilityTheory.hexLeft e = u ∧ ProbabilityTheory.hexRight e = v := by
  rcases ProbabilityTheory.adj_sub_mem u v h with
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨ProbabilityTheory.hexEdge1 u, ProbabilityTheory.hexLeft_hexEdge1 u, ?_⟩
    rw [ProbabilityTheory.hexRight_hexEdge1]; exact Prod.ext (by omega) (by omega)
  · refine ⟨ProbabilityTheory.hexEdge4 u, ProbabilityTheory.hexLeft_hexEdge4 u, ?_⟩
    rw [ProbabilityTheory.hexRight_hexEdge4]; exact Prod.ext (by omega) (by omega)
  · refine ⟨ProbabilityTheory.hexEdge3 u, ProbabilityTheory.hexLeft_hexEdge3 u, ?_⟩
    rw [ProbabilityTheory.hexRight_hexEdge3]; exact Prod.ext (by omega) (by omega)
  · refine ⟨ProbabilityTheory.hexEdge0 u, ProbabilityTheory.hexLeft_hexEdge0 u, ?_⟩
    rw [ProbabilityTheory.hexRight_hexEdge0]; exact Prod.ext (by omega) (by omega)
  · refine ⟨ProbabilityTheory.hexEdge2 u, ProbabilityTheory.hexLeft_hexEdge2 u, ?_⟩
    rw [ProbabilityTheory.hexRight_hexEdge2]; exact Prod.ext (by omega) (by omega)
  · refine ⟨ProbabilityTheory.hexEdge5 u, ProbabilityTheory.hexLeft_hexEdge5 u, ?_⟩
    rw [ProbabilityTheory.hexRight_hexEdge5]; exact Prod.ext (by omega) (by omega)

/-- Each primal connected component `C ∈ selectedComponents D` yields a connected closed union
of Voronoi hexagons in `ℂ`. -/
theorem isConnected_voronoiUnion_of_mem_selectedComponents {D C : Finset (ℤ × ℤ)}
    (hC : C ∈ selectedComponents D) : IsConnected (voronoiUnion C) := by
  have hself : ∀ v : ℤ × ℤ,
      ProbabilityTheory.triangularEmbed v ∈ ProbabilityTheory.triangularVoronoiCell 1 v :=
    fun v ↦ ProbabilityTheory.mem_triangularVoronoiCell.mpr fun _ ↦ by simp [dist_nonneg]
  obtain ⟨v₀, hv₀⟩ := selectedComponents_nonempty hC
  refine IsPathConnected.isConnected ⟨ProbabilityTheory.triangularEmbed v₀,
    Set.mem_biUnion hv₀ (hself v₀), fun {y} hy ↦ ?_⟩
  rw [voronoiUnion_def] at hy
  simp only [Set.mem_iUnion, exists_prop] at hy
  obtain ⟨v, hvC, hyv⟩ := hy
  obtain ⟨w, hw⟩ := selectedComponents_connected hC v₀ hv₀ v hvC
  have hcell_join : ∀ (u : ℤ × ℤ) {p q : ℂ},
      p ∈ ProbabilityTheory.triangularVoronoiCell 1 u →
      q ∈ ProbabilityTheory.triangularVoronoiCell 1 u →
      JoinedIn (ProbabilityTheory.triangularVoronoiCell 1 u) p q := fun u {_ _} hp hq ↦
    ((ProbabilityTheory.convex_triangularVoronoiCell 1 u).isPathConnected
      ⟨_, hp⟩).joinedIn _ hp _ hq
  have hwalk : ∀ {a b : ℤ × ℤ} (p : SimpleGraph.triangularLatticeGraph.Walk a b),
      (∀ q ∈ p.support, q ∈ C) →
      JoinedIn (voronoiUnion C) (ProbabilityTheory.triangularEmbed a)
        (ProbabilityTheory.triangularEmbed b) := by
    intro a b p hp
    induction p with
    | @nil a =>
      exact JoinedIn.refl (Set.mem_biUnion (hp a (SimpleGraph.Walk.start_mem_support _)) (hself a))
    | @cons a b c hadj p' ih =>
      have haC : a ∈ C := hp a (SimpleGraph.Walk.start_mem_support _)
      have hbC : b ∈ C := hp b (SimpleGraph.Walk.support_cons hadj p' ▸
        List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _))
      obtain ⟨e, heL, heR⟩ := exists_hexDirEdge_of_adj hadj
      have hm_seg : ProbabilityTheory.hexEmbed e.1 ∈ ProbabilityTheory.dualSeg e := by
        rw [ProbabilityTheory.dualSeg_def]
        exact left_mem_segment ℝ _ _
      have hm_a : ProbabilityTheory.hexEmbed e.1 ∈ ProbabilityTheory.triangularVoronoiCell 1 a :=
        heL ▸ ProbabilityTheory.dualSeg_subset_voronoi_left e hm_seg
      have hm_b : ProbabilityTheory.hexEmbed e.1 ∈ ProbabilityTheory.triangularVoronoiCell 1 b :=
        heR ▸ ProbabilityTheory.dualSeg_subset_voronoi_right e hm_seg
      have hja : JoinedIn (voronoiUnion C) (ProbabilityTheory.triangularEmbed a)
          (ProbabilityTheory.hexEmbed e.1) :=
        (hcell_join a (hself a) hm_a).mono (Set.subset_biUnion_of_mem haC)
      have hjb : JoinedIn (voronoiUnion C) (ProbabilityTheory.hexEmbed e.1)
          (ProbabilityTheory.triangularEmbed b) :=
        (hcell_join b hm_b (hself b)).mono (Set.subset_biUnion_of_mem hbC)
      exact (hja.trans hjb).trans (ih fun q hq ↦ hp q (SimpleGraph.Walk.support_cons hadj p' ▸
        List.mem_cons_of_mem _ hq))
  have hyv' : JoinedIn (voronoiUnion C) (ProbabilityTheory.triangularEmbed v) y :=
    (hcell_join v (hself v) hyv).mono (Set.subset_biUnion_of_mem hvC)
  exact (hwalk w hw).trans hyv'

/-- Distinct primal connected components have disjoint closed Voronoi unions in `ℂ`. -/
theorem voronoiUnion_disjoint_of_mem_selectedComponents {D C₁ C₂ : Finset (ℤ × ℤ)}
    (hC₁ : C₁ ∈ selectedComponents D) (hC₂ : C₂ ∈ selectedComponents D) (hne : C₁ ≠ C₂) :
    Disjoint (voronoiUnion C₁) (voronoiUnion C₂) := by
  rw [Set.disjoint_left]
  intro z hz₁ hz₂
  rw [voronoiUnion_def, Set.mem_iUnion₂] at hz₁ hz₂
  obtain ⟨u, huC₁, hzu⟩ := hz₁
  obtain ⟨v, hvC₂, hzv⟩ := hz₂
  have hinter : (ProbabilityTheory.triangularVoronoiCell 1 u ∩
      ProbabilityTheory.triangularVoronoiCell 1 v).Nonempty := ⟨z, hzu, hzv⟩
  rcases (ProbabilityTheory.voronoiCell_inter_nonempty_iff zero_lt_one u v).mp hinter with
    rfl | hadj
  · exact Finset.disjoint_left.mp (selectedComponents_pairwise_disjoint hC₁ hC₂ hne) huC₁ hvC₂
  · have hvC₁ : v ∈ C₁ :=
      (selectedComponents_adj_iff hC₁ huC₁ hadj).mpr (selectedComponents_subset hC₂ hvC₂)
    exact Finset.disjoint_left.mp (selectedComponents_pairwise_disjoint hC₁ hC₂ hne) hvC₁ hvC₂

/-- The number of topological connected components of `voronoiUnion D` in `ℂ` equals the primal
component count `(selectedComponents D).card`. -/
theorem natCard_connectedComponents_voronoiUnion_eq (D : Finset (ℤ × ℤ)) :
    Nat.card (ConnectedComponents ↥(voronoiUnion D)) = (selectedComponents D).card := by
  let ι := {C : Finset (ℤ × ℤ) // C ∈ selectedComponents D}
  let U : ι → Set ↥(voronoiUnion D) := fun C ↦ Subtype.val ⁻¹' voronoiUnion C.1
  have hclosed : ∀ i : ι, IsClosed (U i) := fun i ↦
    (isClosed_voronoiUnion i.1).preimage continuous_subtype_val
  have hdisj : Pairwise (Function.onFun Disjoint U) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    exact Set.disjoint_left.mp
      (voronoiUnion_disjoint_of_mem_selectedComponents i.2 j.2 (mt Subtype.ext hij)) hx₁ hx₂
  have hunion : ⋃ i : ι, U i = Set.univ := by
    ext ⟨z, hz⟩
    simp only [U, Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
    rw [voronoiUnion_eq_biUnion_selectedComponents, Set.mem_iUnion₂] at hz
    obtain ⟨C, hC, hzC⟩ := hz
    exact ⟨⟨C, hC⟩, hzC⟩
  have hconn : ∀ i : ι, IsConnected (U i) := by
    intro i
    have hsub : voronoiUnion i.1 ⊆ voronoiUnion D :=
      voronoiUnion_mono (selectedComponents_subset i.2)
    have hci := isConnected_voronoiUnion_of_mem_selectedComponents i.2
    obtain ⟨z, hz⟩ := hci.nonempty
    refine ⟨⟨⟨z, hsub hz⟩, hz⟩, ?_⟩
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
    have himg : Subtype.val '' (U i) = voronoiUnion i.1 := by
      rw [Set.image_preimage_eq_iff, Subtype.range_coe]
      exact hsub
    rw [himg]
    exact hci.isPreconnected
  rw [TauCeti.natCard_connectedComponents_eq_of_iUnion_eq_univ hclosed hdisj hunion hconn,
    Nat.card_eq_fintype_card, Fintype.card_coe]

theorem natCard_connectedComponents_voronoiUnion_eq_selectedComponentCount (R : Finset (ℤ × ℤ)) :
    Nat.card (ConnectedComponents ↥(voronoiUnion (R.image staggeredToTri))) =
      selectedComponentCount R :=
  natCard_connectedComponents_voronoiUnion_eq (R.image staggeredToTri)

end PrimalComponentsAndVoronoi

section BoundingBoxAndHoleFilling

/-- Padding radius enclosing `D` and all neighbors of `D` in its strict interior. -/
def boundRadius (D : Finset (ℤ × ℤ)) : ℕ :=
  D.sup (fun p ↦ max p.1.natAbs p.2.natAbs) + 2

/-- Square bounding box `[-boundRadius D, boundRadius D]^2` on the triangular lattice. -/
def boundingBox (D : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(boundRadius D : ℤ)) (boundRadius D)) ×ˢ
    (Finset.Icc (-(boundRadius D : ℤ)) (boundRadius D))

theorem boundingBox_def (D : Finset (ℤ × ℤ)) :
    boundingBox D =
      (Finset.Icc (-(boundRadius D : ℤ)) (boundRadius D)) ×ˢ
        (Finset.Icc (-(boundRadius D : ℤ)) (boundRadius D)) := by rfl

/-- Outer corner anchor of `boundingBox D`. -/
def farAnchor (D : Finset (ℤ × ℤ)) : ℤ × ℤ :=
  ((boundRadius D : ℤ), (boundRadius D : ℤ))

theorem mem_boundingBox_iff {D : Finset (ℤ × ℤ)} {p : ℤ × ℤ} :
    p ∈ boundingBox D ↔ max p.1.natAbs p.2.natAbs ≤ boundRadius D := by
  simp only [boundingBox, Finset.mem_product, Finset.mem_Icc]
  omega

theorem boundRadius_ge_two (D : Finset (ℤ × ℤ)) : 2 ≤ boundRadius D := by
  simp [boundRadius]

theorem strictlyInsideBox_of_mem_D {D : Finset (ℤ × ℤ)} {v : ℤ × ℤ} (hv : v ∈ D) :
    max v.1.natAbs v.2.natAbs ≤ boundRadius D - 2 := by
  have hle := Finset.le_sup (f := fun p : ℤ × ℤ ↦ max p.1.natAbs p.2.natAbs) hv
  dsimp only [boundRadius]
  omega

theorem natAbs_max_adj_le {v u : ℤ × ℤ}
    (hadj : SimpleGraph.triangularLatticeGraph.Adj v u) :
    max u.1.natAbs u.2.natAbs ≤ max v.1.natAbs v.2.natAbs + 1 := by
  rcases ProbabilityTheory.adj_sub_mem v u hadj with
    ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
  · have h1 : u.1.natAbs ≤ v.1.natAbs + 1 := by omega
    have h2 : u.2.natAbs ≤ v.2.natAbs + 1 := by omega
    omega

theorem neighbor_strictlyInsideBox_of_mem_D {D : Finset (ℤ × ℤ)} {v u : ℤ × ℤ}
    (hv : v ∈ D) (hadj : SimpleGraph.triangularLatticeGraph.Adj v u) :
    max u.1.natAbs u.2.natAbs ≤ boundRadius D - 1 := by
  have h1 := strictlyInsideBox_of_mem_D hv
  have h2 := natAbs_max_adj_le hadj
  have h3 := boundRadius_ge_two D
  omega

theorem adj_perimeter_of_mem_not_mem_box {D : Finset (ℤ × ℤ)} {a b : ℤ × ℤ}
    (ha : a ∈ boundingBox D) (hb : b ∉ boundingBox D)
    (hadj : SimpleGraph.triangularLatticeGraph.Adj a b) :
    max a.1.natAbs a.2.natAbs = boundRadius D := by
  rw [mem_boundingBox_iff] at ha hb
  have hstep := natAbs_max_adj_le hadj
  omega

theorem mem_boundingBox_of_strict {D : Finset (ℤ × ℤ)} {v : ℤ × ℤ}
    (hv : max v.1.natAbs v.2.natAbs ≤ boundRadius D - 1) :
    v ∈ boundingBox D :=
  mem_boundingBox_iff.mpr (by omega)

theorem farAnchor_mem_boundingBox (D : Finset (ℤ × ℤ)) :
    farAnchor D ∈ boundingBox D := by
  rw [mem_boundingBox_iff, farAnchor]; omega

theorem farAnchor_notMem_of_strict {D S : Finset (ℤ × ℤ)}
    (hS : ∀ v ∈ S, max v.1.natAbs v.2.natAbs ≤ boundRadius D - 1) :
    farAnchor D ∉ S := by
  intro hm
  have h1 := hS _ hm
  have h2 := boundRadius_ge_two D
  simp only [farAnchor, Int.natAbs_natCast] at h1
  omega

/-- The outer complementary component of `S` inside `boundingBox D` containing `farAnchor D`. -/
noncomputable def outerCompl (D S : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  ProbabilityTheory.primalComp (boundingBox D \ S) (farAnchor D)

theorem outerCompl_def (D S : Finset (ℤ × ℤ)) :
    outerCompl D S = ProbabilityTheory.primalComp (boundingBox D \ S) (farAnchor D) := by rfl

/-- Hole-filled closure of `S` inside `boundingBox D`, obtained by adjoining all bounded
complementary components of `S`. -/
noncomputable def fillHoles (D S : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  boundingBox D \ outerCompl D S

theorem fillHoles_def (D S : Finset (ℤ × ℤ)) :
    fillHoles D S = boundingBox D \ outerCompl D S := by rfl

private lemma triAdj_right_h (a b : ℤ) :
    SimpleGraph.triangularLatticeGraph.Adj (a, b) (a + 1, b) := by
  rw [ProbabilityTheory.triangularLatticeGraph_adj_iff_dist_triangularEmbed_eq_one,
    Complex.dist_eq]
  have h : ProbabilityTheory.triangularEmbed (a, b) -
      ProbabilityTheory.triangularEmbed (a + 1, b) = (-1 : ℂ) := by
    apply Complex.ext <;> simp [ProbabilityTheory.triangularEmbed_def]
  rw [h, norm_neg, norm_one]

private lemma triAdj_up_h (a b : ℤ) :
    SimpleGraph.triangularLatticeGraph.Adj (a, b) (a, b + 1) := by
  rw [ProbabilityTheory.triangularLatticeGraph_adj_iff_dist_triangularEmbed_eq_one,
    Complex.dist_eq]
  have h : ‖ProbabilityTheory.triangularEmbed (a, b) -
      ProbabilityTheory.triangularEmbed (a, b + 1)‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, ProbabilityTheory.triangularEmbed_def,
      Int.cast_add, Int.cast_one]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  nlinarith [norm_nonneg (ProbabilityTheory.triangularEmbed (a, b) -
    ProbabilityTheory.triangularEmbed (a, b + 1))]

private lemma exists_horiz_walk_right_h (a b : ℤ) (d : ℕ) :
    ∃ w : SimpleGraph.triangularLatticeGraph.Walk (a, b) (a + d, b),
      ∀ p ∈ w.support, p.2 = b ∧ a ≤ p.1 ∧ p.1 ≤ a + d := by
  induction d generalizing a with
  | zero =>
    refine ⟨SimpleGraph.Walk.nil.copy rfl (by simp), fun p hp ↦ ?_⟩
    simp only [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_nil,
      List.mem_singleton] at hp
    subst hp; omega
  | succ k ih =>
    obtain ⟨w, hw⟩ := ih (a + 1)
    refine ⟨(SimpleGraph.Walk.cons (triAdj_right_h a b) w).copy rfl
      (Prod.ext (by push_cast; ring) rfl), fun p hp ↦ ?_⟩
    rw [SimpleGraph.Walk.support_copy] at hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · omega
    · obtain ⟨h1, h2, h3⟩ := hw p hp'; omega

private lemma exists_horiz_walk_h (a₁ a₂ b : ℤ) :
    ∃ w : SimpleGraph.triangularLatticeGraph.Walk (a₁, b) (a₂, b),
      ∀ p ∈ w.support, p.2 = b ∧ min a₁ a₂ ≤ p.1 ∧ p.1 ≤ max a₁ a₂ := by
  rcases le_or_gt a₁ a₂ with hle | _
  · obtain ⟨w, hw⟩ := exists_horiz_walk_right_h a₁ b (a₂ - a₁).toNat
    refine ⟨w.copy rfl (Prod.ext (by omega) rfl), fun p hp ↦ ?_⟩
    rw [SimpleGraph.Walk.support_copy] at hp
    obtain ⟨h1, h2, h3⟩ := hw p hp; omega
  · obtain ⟨w, hw⟩ := exists_horiz_walk_right_h a₂ b (a₁ - a₂).toNat
    refine ⟨w.reverse.copy (Prod.ext (by omega) rfl) rfl, fun p hp ↦ ?_⟩
    rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse, List.mem_reverse] at hp
    obtain ⟨h1, h2, h3⟩ := hw p hp; omega

private lemma exists_vert_walk_up_h (a b : ℤ) (d : ℕ) :
    ∃ w : SimpleGraph.triangularLatticeGraph.Walk (a, b) (a, b + d),
      ∀ p ∈ w.support, p.1 = a ∧ b ≤ p.2 ∧ p.2 ≤ b + d := by
  induction d generalizing b with
  | zero =>
    refine ⟨SimpleGraph.Walk.nil.copy rfl (by simp), fun p hp ↦ ?_⟩
    simp only [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_nil,
      List.mem_singleton] at hp
    subst hp; omega
  | succ k ih =>
    obtain ⟨w, hw⟩ := ih (b + 1)
    refine ⟨(SimpleGraph.Walk.cons (triAdj_up_h a b) w).copy rfl
      (Prod.ext rfl (by push_cast; ring)), fun p hp ↦ ?_⟩
    rw [SimpleGraph.Walk.support_copy] at hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · omega
    · obtain ⟨h1, h2, h3⟩ := hw p hp'; omega

private lemma exists_vert_walk_h (a b₁ b₂ : ℤ) :
    ∃ w : SimpleGraph.triangularLatticeGraph.Walk (a, b₁) (a, b₂),
      ∀ p ∈ w.support, p.1 = a ∧ min b₁ b₂ ≤ p.2 ∧ p.2 ≤ max b₁ b₂ := by
  rcases le_or_gt b₁ b₂ with hle | _
  · obtain ⟨w, hw⟩ := exists_vert_walk_up_h a b₁ (b₂ - b₁).toNat
    refine ⟨w.copy rfl (Prod.ext rfl (by omega)), fun p hp ↦ ?_⟩
    rw [SimpleGraph.Walk.support_copy] at hp
    obtain ⟨h1, h2, h3⟩ := hw p hp; omega
  · obtain ⟨w, hw⟩ := exists_vert_walk_up_h a b₂ (b₁ - b₂).toNat
    refine ⟨w.reverse.copy (Prod.ext rfl (by omega)) rfl, fun p hp ↦ ?_⟩
    rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse, List.mem_reverse] at hp
    obtain ⟨h1, h2, h3⟩ := hw p hp; omega

private lemma top_row_mem_outerCompl {D S : Finset (ℤ × ℤ)}
    (hS : ∀ v ∈ S, max v.1.natAbs v.2.natAbs ≤ boundRadius D - 1)
    {x : ℤ} (hx : x.natAbs ≤ boundRadius D) :
    (x, (boundRadius D : ℤ)) ∈ outerCompl D S := by
  have h2 := boundRadius_ge_two D
  obtain ⟨w, hw⟩ := exists_horiz_walk_h x (boundRadius D) (boundRadius D)
  rw [outerCompl_def, ProbabilityTheory.mem_primalComp_iff]
  refine ⟨Finset.mem_sdiff.mpr ⟨mem_boundingBox_iff.mpr (by omega), fun hm ↦ by
    have := hS _ hm; omega⟩, w.reverse, fun q hq ↦ ?_⟩
  have hq' := List.mem_reverse.mp (SimpleGraph.Walk.support_reverse w ▸ hq)
  obtain ⟨hq2, hlo, hhi⟩ := hw q hq'
  have hq1_le : q.1.natAbs ≤ boundRadius D := by
    rcases le_or_gt x (boundRadius D : ℤ) with h | h
    · rw [min_eq_left h] at hlo; rw [max_eq_right h] at hhi; omega
    · rw [min_eq_right (le_of_lt h)] at hlo; rw [max_eq_left (le_of_lt h)] at hhi; omega
  refine Finset.mem_sdiff.mpr ⟨mem_boundingBox_iff.mpr (by omega), fun hm ↦ ?_⟩
  have := hS q hm; omega

theorem perimeter_mem_outerCompl {D S : Finset (ℤ × ℤ)}
    (hS : ∀ v ∈ S, max v.1.natAbs v.2.natAbs ≤ boundRadius D - 1)
    {p : ℤ × ℤ} (hp : max p.1.natAbs p.2.natAbs = boundRadius D) :
    p ∈ outerCompl D S := by
  have h2 := boundRadius_ge_two D
  have hmem_bs : ∀ q : ℤ × ℤ, q.1.natAbs ≤ boundRadius D → q.2.natAbs ≤ boundRadius D →
      (q.1.natAbs = boundRadius D ∨ q.2.natAbs = boundRadius D) → q ∈ boundingBox D \ S := by
    intro q h1 h2' hper
    refine Finset.mem_sdiff.mpr ⟨mem_boundingBox_iff.mpr (max_le h1 h2'), fun hm ↦ ?_⟩
    have := hS q hm
    omega
  by_cases hp1 : p.1.natAbs = boundRadius D
  · obtain ⟨w, hw⟩ := exists_vert_walk_h p.1 p.2 (boundRadius D)
    have htop := top_row_mem_outerCompl hS (le_of_eq hp1)
    obtain ⟨_, wtop, hwtop⟩ := ProbabilityTheory.mem_primalComp_iff.mp htop
    rw [outerCompl_def, ProbabilityTheory.mem_primalComp_iff]
    refine ⟨hmem_bs p (le_of_eq hp1) (by omega) (Or.inl hp1), wtop.append w.reverse,
      fun q hq ↦ ?_⟩
    rw [SimpleGraph.Walk.support_append] at hq
    rcases List.mem_append.mp hq with h1 | h2'
    · exact hwtop q h1
    · have hq' := List.mem_reverse.mp
        (SimpleGraph.Walk.support_reverse w ▸ List.mem_of_mem_tail h2')
      obtain ⟨hq1, hlo, hhi⟩ := hw q hq'
      have hq2_le : q.2.natAbs ≤ boundRadius D := by
        rcases le_or_gt p.2 (boundRadius D : ℤ) with h | h
        · rw [min_eq_left h] at hlo; rw [max_eq_right h] at hhi; omega
        · rw [min_eq_right (le_of_lt h)] at hlo; rw [max_eq_left (le_of_lt h)] at hhi; omega
      exact hmem_bs q (by rw [hq1]; omega) hq2_le (Or.inl (by rw [hq1]; exact hp1))
  · have hp2 : p.2.natAbs = boundRadius D := by omega
    by_cases hp2_pos : p.2 = (boundRadius D : ℤ)
    · have hp_eq : p = (p.1, (boundRadius D : ℤ)) := Prod.ext rfl hp2_pos
      rw [hp_eq]; exact top_row_mem_outerCompl hS (by omega)
    · have hp2_neg : p.2 = -(boundRadius D : ℤ) := by omega
      obtain ⟨w, hw⟩ := exists_horiz_walk_h p.1 (boundRadius D) (-(boundRadius D : ℤ))
      have hright : ((boundRadius D : ℤ), -(boundRadius D : ℤ)) ∈ outerCompl D S := by
        obtain ⟨wr, hwr⟩ :=
          exists_vert_walk_h (boundRadius D) (-(boundRadius D : ℤ)) (boundRadius D)
        obtain ⟨_, wtop, hwtop⟩ := ProbabilityTheory.mem_primalComp_iff.mp
          (top_row_mem_outerCompl hS (by simp : (boundRadius D : ℤ).natAbs ≤ boundRadius D))
        rw [outerCompl_def, ProbabilityTheory.mem_primalComp_iff]
        refine ⟨hmem_bs _ (by simp) (by simp) (Or.inl (by simp)), wtop.append wr.reverse,
          fun q hq ↦ ?_⟩
        rw [SimpleGraph.Walk.support_append] at hq
        rcases List.mem_append.mp hq with h1 | h2'
        · exact hwtop q h1
        · have hq' := List.mem_reverse.mp
            (SimpleGraph.Walk.support_reverse wr ▸ List.mem_of_mem_tail h2')
          obtain ⟨hq1, hlo, hhi⟩ := hwr q hq'
          have hlo' : -(boundRadius D : ℤ) ≤ q.2 := by
            rwa [min_eq_left (by omega)] at hlo
          have hhi' : q.2 ≤ (boundRadius D : ℤ) := by
            rwa [max_eq_right (by omega)] at hhi
          exact hmem_bs q (by rw [hq1]; simp) (by omega) (Or.inl (by rw [hq1]; simp))
      obtain ⟨_, wr_anc, hwr_anc⟩ := ProbabilityTheory.mem_primalComp_iff.mp hright
      rw [outerCompl_def, ProbabilityTheory.mem_primalComp_iff]
      refine ⟨hmem_bs p (by omega) (by omega) (Or.inr hp2),
        wr_anc.append (w.reverse.copy rfl (Prod.ext rfl hp2_neg.symm)), fun q hq ↦ ?_⟩
      rw [SimpleGraph.Walk.support_append] at hq
      rcases List.mem_append.mp hq with h1 | h2'
      · exact hwr_anc q h1
      · have hq'' := List.mem_of_mem_tail h2'
        rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse,
          List.mem_reverse] at hq''
        obtain ⟨hq2, hlo, hhi⟩ := hw q hq''
        have hq1_le : q.1.natAbs ≤ boundRadius D := by
          rcases le_or_gt p.1 (boundRadius D : ℤ) with h | h
          · rw [min_eq_left h] at hlo; rw [max_eq_right h] at hhi; omega
          · rw [min_eq_right (le_of_lt h)] at hlo; rw [max_eq_left (le_of_lt h)] at hhi; omega
        exact hmem_bs q hq1_le (by rw [hq2]; simp) (Or.inr (by rw [hq2]; simp))

theorem subset_fillHoles {D S : Finset (ℤ × ℤ)}
    (hS : ∀ v ∈ S, max v.1.natAbs v.2.natAbs ≤ boundRadius D - 1) :
    S ⊆ fillHoles D S := by
  intro v hv
  rw [fillHoles_def, Finset.mem_sdiff]
  exact ⟨mem_boundingBox_of_strict (hS v hv),
    fun hm ↦ (Finset.mem_sdiff.mp (primalComp_subset _ hm)).2 hv⟩

theorem farAnchor_mem_outerCompl {D S : Finset (ℤ × ℤ)}
    (hS : ∀ v ∈ S, max v.1.natAbs v.2.natAbs ≤ boundRadius D - 1) :
    farAnchor D ∈ outerCompl D S :=
  mem_primalComp_self (Finset.mem_sdiff.mpr
    ⟨farAnchor_mem_boundingBox D, farAnchor_notMem_of_strict hS⟩)

private lemma walk_to_outerCompl_hits_S {D S : Finset (ℤ × ℤ)}
    (hS : ∀ v ∈ S, max v.1.natAbs v.2.natAbs ≤ boundRadius D - 1)
    {a b : ℤ × ℤ} (p : SimpleGraph.triangularLatticeGraph.Walk a b)
    (hp : ∀ q ∈ p.support, q ∈ boundingBox D) (hb : b ∈ outerCompl D S) :
    a ∉ outerCompl D S →
    ∃ y ∈ S, ∃ p' : SimpleGraph.triangularLatticeGraph.Walk a y,
      ∀ q ∈ p'.support, q ∈ fillHoles D S := by
  have hS_sub := subset_fillHoles hS
  induction p with
  | @nil x =>
    intro hx
    exact absurd hb hx
  | @cons a₁ a₂ b₁ hadj p' ih =>
    intro ha₁_nout
    by_cases ha₁S : a₁ ∈ S
    · exact ⟨a₁, ha₁S, .nil, fun q hq ↦ by
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hq
        exact hq ▸ hS_sub ha₁S⟩
    · by_cases ha₂S : a₂ ∈ S
      · refine ⟨a₂, ha₂S, .cons hadj .nil, fun q hq ↦ ?_⟩
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
          List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact Finset.mem_sdiff.mpr ⟨hp q (SimpleGraph.Walk.start_mem_support _), ha₁_nout⟩
        · have : q = a₂ := by simpa using hq
          subst this; exact hS_sub ha₂S
      · have ha₂_nout : a₂ ∉ outerCompl D S := by
          intro ha₂_out
          have ha₁_bs : a₁ ∈ boundingBox D \ S :=
            Finset.mem_sdiff.mpr ⟨hp a₁ (SimpleGraph.Walk.start_mem_support _), ha₁S⟩
          exact ha₁_nout ((primalComp_adj_iff ha₂_out hadj.symm).mpr ha₁_bs)
        obtain ⟨y, hyS, q', hq'⟩ :=
          ih (fun q hq ↦ hp q (SimpleGraph.Walk.support_cons hadj p' ▸ List.mem_cons_of_mem _ hq))
            hb ha₂_nout
        refine ⟨y, hyS, .cons hadj q', fun q hq ↦ ?_⟩
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact Finset.mem_sdiff.mpr ⟨hp q (SimpleGraph.Walk.start_mem_support _), ha₁_nout⟩
        · exact hq' q hq

private lemma fillHoles_walk_to_S {D S : Finset (ℤ × ℤ)}
    (hS : ∀ v ∈ S, max v.1.natAbs v.2.natAbs ≤ boundRadius D - 1)
    {u : ℤ × ℤ} (hu : u ∈ fillHoles D S) :
    ∃ y ∈ S, ∃ w : SimpleGraph.triangularLatticeGraph.Walk u y,
      ∀ q ∈ w.support, q ∈ fillHoles D S := by
  have hS_sub := subset_fillHoles hS
  by_cases huS : u ∈ S
  · exact ⟨u, huS, .nil, fun q hq ↦ by
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hq
      exact hq ▸ hS_sub huS⟩
  · have hu_box : u ∈ boundingBox D := (Finset.mem_sdiff.mp hu).1
    have hu_nout : u ∉ outerCompl D S := (Finset.mem_sdiff.mp hu).2
    rw [mem_boundingBox_iff] at hu_box
    obtain ⟨w1, hw1⟩ := exists_horiz_walk_h u.1 (boundRadius D) u.2
    obtain ⟨w2, hw2⟩ := exists_vert_walk_h (boundRadius D) u.2 (boundRadius D)
    have hwalk_box : ∀ q ∈ (w1.append w2).support, q ∈ boundingBox D := by
      intro q hq
      rw [SimpleGraph.Walk.support_append] at hq
      rw [mem_boundingBox_iff]
      rcases List.mem_append.mp hq with h1 | h2'
      · obtain ⟨hq2, hlo, hhi⟩ := hw1 q h1
        have hq1_le : q.1.natAbs ≤ boundRadius D := by
          rcases le_or_gt u.1 (boundRadius D : ℤ) with h | h
          · rw [min_eq_left h] at hlo; rw [max_eq_right h] at hhi; omega
          · rw [min_eq_right (le_of_lt h)] at hlo; rw [max_eq_left (le_of_lt h)] at hhi; omega
        omega
      · obtain ⟨hq1, hlo, hhi⟩ := hw2 q (List.mem_of_mem_tail h2')
        have hq2_le : q.2.natAbs ≤ boundRadius D := by
          rcases le_or_gt u.2 (boundRadius D : ℤ) with h | h
          · rw [min_eq_left h] at hlo; rw [max_eq_right h] at hhi; omega
          · rw [min_eq_right (le_of_lt h)] at hlo; rw [max_eq_left (le_of_lt h)] at hhi; omega
        omega
    exact walk_to_outerCompl_hits_S hS (w1.append w2) hwalk_box
      (farAnchor_mem_outerCompl hS) hu_nout

theorem compl_fillHoles_walk_to_farAnchor {D S : Finset (ℤ × ℤ)}
    (hS : ∀ v ∈ S, max v.1.natAbs v.2.natAbs ≤ boundRadius D - 1)
    {u : ℤ × ℤ} (hu : u ∈ ((fillHoles D S : Set (ℤ × ℤ))ᶜ)) :
    ∃ w : SimpleGraph.triangularLatticeGraph.Walk u (farAnchor D),
      ∀ q ∈ w.support, q ∈ ((fillHoles D S : Set (ℤ × ℤ))ᶜ) := by
  have hanc_compl : farAnchor D ∈ ((fillHoles D S : Set (ℤ × ℤ))ᶜ) := by
    simp only [Set.mem_compl_iff, Finset.mem_coe, fillHoles_def, Finset.mem_sdiff,
      not_and_or, not_not]
    exact Or.inr (farAnchor_mem_outerCompl hS)
  by_cases hu_box : u ∈ boundingBox D
  · have hu_out : u ∈ outerCompl D S := by
      simp only [Set.mem_compl_iff, Finset.mem_coe, fillHoles_def, Finset.mem_sdiff,
        not_and_or, not_not] at hu
      exact hu.resolve_left fun h ↦ h hu_box
    dsimp only [outerCompl] at hu_out
    obtain ⟨_, w, hw⟩ := ProbabilityTheory.mem_primalComp_iff.mp hu_out
    refine ⟨w.reverse, fun q hq ↦ ?_⟩
    have hq' := List.mem_reverse.mp (SimpleGraph.Walk.support_reverse w ▸ hq)
    have hq_out : q ∈ outerCompl D S :=
      ProbabilityTheory.mem_primalComp_iff.mpr ⟨hw q hq', w.takeUntil q hq',
        fun x hx ↦ hw x (SimpleGraph.Walk.support_takeUntil_subset_support w hq' hx)⟩
    simp only [Set.mem_compl_iff, Finset.mem_coe, fillHoles_def, Finset.mem_sdiff,
      not_and_or, not_not]
    exact Or.inr hq_out
  · have hnot_box : ∀ q : ℤ × ℤ, boundRadius D < max q.1.natAbs q.2.natAbs →
        q ∈ ((fillHoles D S : Set (ℤ × ℤ))ᶜ) := by
      intro q hq
      simp only [Set.mem_compl_iff, Finset.mem_coe, fillHoles_def, Finset.mem_sdiff,
        mem_boundingBox_iff]
      omega
    rw [mem_boundingBox_iff] at hu_box
    set R : ℤ := (boundRadius D : ℤ)
    have hstep : SimpleGraph.triangularLatticeGraph.Adj (R + 1, R) (farAnchor D) := by
      simpa [farAnchor, R] using (triAdj_right_h R R).symm
    have hstep2 : SimpleGraph.triangularLatticeGraph.Adj (R + 1, R + 1) (R + 1, R) :=
      (triAdj_up_h (R + 1) R).symm
    by_cases hy_out : boundRadius D < u.2.natAbs
    · obtain ⟨w1, hw1⟩ := exists_horiz_walk_h u.1 (R + 1) u.2
      obtain ⟨w2, hw2⟩ := exists_vert_walk_h (R + 1) u.2 R
      refine ⟨(w1.append w2).append (.cons hstep .nil), fun q hq ↦ ?_⟩
      rw [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_append] at hq
      rcases List.mem_append.mp hq with h1 | h2'
      · rcases List.mem_append.mp h1 with h1a | h1b
        · obtain ⟨hq2, _, _⟩ := hw1 q h1a
          exact hnot_box q (by omega)
        · obtain ⟨hq1, _, _⟩ := hw2 q (List.mem_of_mem_tail h1b)
          exact hnot_box q (by dsimp only [R] at hq1; omega)
      · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
          List.tail_cons, List.mem_singleton] at h2'
        exact h2' ▸ hanc_compl
    · have hx_out : boundRadius D < u.1.natAbs := by omega
      obtain ⟨w1, hw1⟩ := exists_vert_walk_h u.1 u.2 (R + 1)
      obtain ⟨w2, hw2⟩ := exists_horiz_walk_h u.1 (R + 1) (R + 1)
      refine ⟨(w1.append w2).append (.cons hstep2 (.cons hstep .nil)), fun q hq ↦ ?_⟩
      rw [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_append] at hq
      rcases List.mem_append.mp hq with h1 | h2'
      · rcases List.mem_append.mp h1 with h1a | h1b
        · obtain ⟨hq1, _, _⟩ := hw1 q h1a
          exact hnot_box q (by omega)
        · obtain ⟨hq2, _, _⟩ := hw2 q (List.mem_of_mem_tail h1b)
          exact hnot_box q (by dsimp only [R] at hq2; omega)
      · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
          List.tail_cons, List.mem_cons, List.not_mem_nil, or_false] at h2'
        rcases h2' with rfl | rfl
        · exact hnot_box _ (by dsimp only [R]; omega)
        · exact hanc_compl

/-- For every nonempty primal-connected set `S` strictly inside `boundingBox D`, `fillHoles D S`
is a hexagonal Jordan domain (`ProbabilityTheory.IsHexJordanDomain`). -/
theorem isHexJordanDomain_fillHoles {D S : Finset (ℤ × ℤ)} (hne : S.Nonempty)
    (hconn : ProbabilityTheory.IsPrimalConnected (S : Set (ℤ × ℤ)))
    (hS : ∀ v ∈ S, max v.1.natAbs v.2.natAbs ≤ boundRadius D - 1) :
    ProbabilityTheory.IsHexJordanDomain (fillHoles D S) := by
  obtain ⟨s₀, hs₀⟩ := hne
  have hS_sub := subset_fillHoles hS
  refine ⟨⟨s₀, hS_sub hs₀⟩, ?_, ?_⟩
  · have hto_s₀ : ∀ u ∈ fillHoles D S,
        ∃ w : SimpleGraph.triangularLatticeGraph.Walk u s₀,
          ∀ q ∈ w.support, q ∈ fillHoles D S := by
      intro u hu
      obtain ⟨y, hyS, wy, hwy⟩ := fillHoles_walk_to_S hS hu
      obtain ⟨wys, hwys⟩ := hconn y hyS s₀ hs₀
      refine ⟨wy.append wys, fun q hq ↦ ?_⟩
      rw [SimpleGraph.Walk.support_append] at hq
      rcases List.mem_append.mp hq with h1 | h2'
      · exact hwy q h1
      · exact hS_sub (hwys q (List.mem_of_mem_tail h2'))
    intro u hu v hv
    obtain ⟨wu, hwu⟩ := hto_s₀ u hu
    obtain ⟨wv, hwv⟩ := hto_s₀ v hv
    refine ⟨wu.append wv.reverse, fun q hq ↦ ?_⟩
    rw [SimpleGraph.Walk.support_append] at hq
    rcases List.mem_append.mp hq with h1 | h2'
    · exact hwu q h1
    · exact hwv q (List.mem_reverse.mp (SimpleGraph.Walk.support_reverse wv ▸
        List.mem_of_mem_tail h2'))
  · intro u hu v hv
    obtain ⟨wu, hwu⟩ := compl_fillHoles_walk_to_farAnchor hS hu
    obtain ⟨wv, hwv⟩ := compl_fillHoles_walk_to_farAnchor hS hv
    refine ⟨wu.append wv.reverse, fun q hq ↦ ?_⟩
    rw [SimpleGraph.Walk.support_append] at hq
    rcases List.mem_append.mp hq with h1 | h2'
    · exact hwu q h1
    · exact hwv q (List.mem_reverse.mp (SimpleGraph.Walk.support_reverse wv ▸
        List.mem_of_mem_tail h2'))

end BoundingBoxAndHoleFilling

end Papers.arxiv_2610_25451
