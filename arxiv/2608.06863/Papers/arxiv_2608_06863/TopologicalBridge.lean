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

public import Papers.arxiv_2608_06863.Defs
public import PaperLib.Topology.Surface.Basic
public import PaperLib.Topology.Surface.KleinBottle.Basic
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import PaperLib.AlgebraicTopology.SimplicialComplex.Connectedness
import PaperLib.AlgebraicTopology.SimplicialComplex.TriangulatedManifold.LinkHomology
import PaperLib.LowDimTopology.ThreeManifold.MappingTorus
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.EulerCharacteristic
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.OrderedChainComplex
import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Stellar.Homeomorph

/-!
# Topological-to-Combinatorial Surface Triangulation Bridge and Stellar Subdivision

Connects the topological definition of a finite simplicial triangulation of a connected, closed
$2$-manifold (`Realization K ≃ₜ M`) from Section 2.3 of John M. Campbell, *On two conjectures on
triangulations of 2-manifolds* (`arXiv:2608.06863`, `TriangulationsV274.tex` lines 180–185) with
the combinatorial surface triangulation theory (`IsClosedSurfaceTriangulation`) and topological
Euler characteristics (`topEulerChar` and `TauCeti.eulerChar`).

Also provides:
- an explicit homeomorphism `KleinBottleQuotient ≃ₜ TauCeti.KleinBottle` identifying
  $[0, 1]^2 / {\sim}$ with the canonical Klein bottle model and equipping `KleinBottleQuotient`
  with surface charts, compactness, and connectedness;
- iterated stellar edge subdivision preserving geometric realization homeomorphism type while
  increasing a vertex's face-degree linearly, used for the Section 5 asymptotic ratio
  $\limsup_{|V(T)| \to \infty} \xi(T) / |V(T)| = 1$.

## Main declarations

- `Papers.arxiv_2608_06863.topEulerChar`
- `Papers.arxiv_2608_06863.isClosedSurfaceTriangulation_of_homeomorph_chartedSpace`
- `Papers.arxiv_2608_06863.isClosedSurfaceTriangulation_of_isTopologicalSurface`
- `Papers.arxiv_2608_06863.eulerChar_eq_topEulerChar_of_homeomorph`
- `Papers.arxiv_2608_06863.eulerChar_eq_tauCetiEulerChar_of_homeomorph`
- `Papers.arxiv_2608_06863.kleinBottleQuotientHomeomorph`
- `Papers.arxiv_2608_06863.exists_stellarEdgeSubdivide_iter`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_06863

open AbstractSimplicialComplex PreAbstractSimplicialComplex CategoryTheory Topology

universe u w

/-! ### 1. Topological surface triangulations are closed combinatorial surface triangulations -/

section TopologicalToCombinatorial

private def relabelComplex {α β : Type*} (K : AbstractSimplicialComplex α) (eqv : α ≃ β) :
    AbstractSimplicialComplex β where
  faces := Finset.map eqv.toEmbedding '' K.faces
  isRelLowerSet_faces := by
    rintro _ ⟨σ, hσ, rfl⟩
    refine ⟨Finset.map_nonempty.mpr (K.isRelLowerSet_faces hσ).1, fun {τ} hτσ hτ ↦ ?_⟩
    refine ⟨τ.map eqv.symm.toEmbedding,
      (K.isRelLowerSet_faces hσ).2 (fun x hx ↦ ?_) (Finset.map_nonempty.mpr hτ), ?_⟩
    · obtain ⟨y, hyτ, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨z, hzσ, hzy⟩ := Finset.mem_map.mp (hτσ hyτ)
      have hzx : eqv z = y := hzy
      have hxeq : z = eqv.symm y := by rw [← hzx, eqv.symm_apply_apply]
      simpa using hxeq ▸ hzσ
    · ext y; simp
  singleton_mem i := ⟨{eqv.symm i}, K.singleton_mem _, by simp⟩

private def relabelComplexEquiv {α β : Type*} (K : AbstractSimplicialComplex α) (eqv : α ≃ β) :
    K.toPreAbstractSimplicialComplex.SimplicialEquiv
      (relabelComplex K eqv).toPreAbstractSimplicialComplex where
  toEquiv := eqv
  map_mem_iff' σ := by
    change σ.map eqv.toEmbedding ∈ Finset.map eqv.toEmbedding '' K.faces ↔ σ ∈ K.faces
    exact ⟨fun ⟨τ, hτ, heq⟩ ↦ (Finset.map_injective eqv.toEmbedding heq) ▸ hτ,
      fun hσ ↦ ⟨σ, hσ, rfl⟩⟩

private lemma oneSkeleton_connected_of_isConnected {ι : Type*} [DecidableEq ι]
    {K : AbstractSimplicialComplex ι} (hne : Nonempty ι)
    (hconn : K.toPreAbstractSimplicialComplex.IsConnected) : K.oneSkeleton.Connected :=
  oneSkeleton_connected_iff_isConnected.mpr ⟨hne, hconn⟩

/-- Every finite simplicial complex `K` whose geometric realization is homeomorphic to a connected
topological $2$-manifold without boundary `M` is a combinatorial closed surface triangulation. -/
theorem isClosedSurfaceTriangulation_of_homeomorph_chartedSpace
    {ι : Type w} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [ConnectedSpace M]
    {K : AbstractSimplicialComplex ι} [Finite ι] (e : Realization K ≃ₜ M) :
    K.IsClosedSurfaceTriangulation := by
  classical
  have hfin : K.faces.Finite := Set.toFinite _
  have hpure : K.toPreAbstractSimplicialComplex.IsPure 2 :=
    PaperLib.AbstractSimplicialComplex.isPure_of_homeomorph_chartedSpace (d := 2) hfin e
  have hconnR : ConnectedSpace (Realization K) :=
    e.symm.surjective.connectedSpace e.symm.continuous
  have hneR : Nonempty (Realization K) := inferInstance
  have hneι : Nonempty ι := by
    obtain ⟨x⟩ := hneR
    obtain ⟨v, _⟩ := x.1.support_nonempty_iff.mpr fun h0 ↦ by
      have := x.2
      simp [h0] at this
    exact ⟨v⟩
  have hconnK : K.toPreAbstractSimplicialComplex.IsConnected :=
    (PreAbstractSimplicialComplex.connectedSpace_realization_iff_isConnected (K := K)).mp hconnR
  have hskel : K.oneSkeleton.Connected := oneSkeleton_connected_of_isConnected hneι hconnK
  have hv_cycle : ∀ v : ι, (K.vertexLink v).IsLinkCycle := fun v ↦ by
    let L := K.vertexLink v
    have hLfin : L.IsFinite := Set.toFinite _
    have hL_pure : L.IsPure 1 := by
      rw [PreAbstractSimplicialComplex.isPure_iff]
      intro ρ hρ
      obtain ⟨_, hvρ, hmem⟩ := mem_vertexLink_iff.mp hρ
      obtain ⟨σ, hσK, hsub, hcard⟩ := hpure.exists_coface hmem
      have hvσ : v ∈ σ := hsub (Finset.mem_insert_self v ρ)
      refine ⟨σ.erase v, mem_vertexLink_iff.mpr ⟨?_, Finset.notMem_erase v σ, ?_⟩, ?_, ?_⟩
      · exact Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hvσ, hcard]; omega)
      · rwa [Finset.insert_erase hvσ]
      · exact fun x hx ↦ Finset.mem_erase.mpr
          ⟨fun hxv ↦ hvρ (hxv ▸ hx), hsub (Finset.mem_insert_of_mem hx)⟩
      · rw [Finset.card_erase_of_mem hvσ, hcard]
    have hL_ne : L ≠ ⊥ := by
      obtain ⟨σ, hσK, hsub, hcard⟩ := hpure.exists_coface (K.singleton_mem v)
      have hvσ : v ∈ σ := hsub (Finset.mem_singleton_self v)
      have hmem : σ.erase v ∈ L := mem_vertexLink_iff.mpr
        ⟨Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hvσ, hcard]; omega),
         Finset.notMem_erase v σ, by rwa [Finset.insert_erase hvσ]⟩
      intro hbot
      have hmem_bot : σ.erase v ∈ (⊥ : PreAbstractSimplicialComplex ι).faces := hbot ▸ hmem
      exact Set.notMem_empty _ hmem_bot
    have hL_reach : ∀ u ∈ L.vertices, ∀ w ∈ L.vertices, L.oneSkeleton.Reachable u w := by
      let A := PaperLib.PreAbstractSimplicialComplex.activeComplex L
      have hneA : Nonempty (Realization A) := by
        obtain ⟨σ₀, _, hsub₀, hcard₀⟩ := hpure.exists_coface (K.singleton_mem v)
        have hvσ₀ : v ∈ σ₀ := hsub₀ (Finset.mem_singleton_self v)
        have hpos₀ : (σ₀.erase v).Nonempty :=
          Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hvσ₀, hcard₀]; omega)
        obtain ⟨w₀, hw₀⟩ := hpos₀
        have hw₀L : ({w₀} : Finset ι) ∈ L :=
          mem_vertexLink_iff.mpr ⟨Finset.singleton_nonempty w₀,
            fun hvw ↦ (Finset.mem_erase.mp hw₀).1 (Finset.mem_singleton.mp hvw).symm,
            (K.isRelLowerSet_faces ‹_›).2 (by
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact hvσ₀
              · exact (Finset.mem_erase.mp hw₀).2)
              (Finset.insert_nonempty v {w₀})⟩
        exact ⟨vertex A ⟨w₀, hw₀L⟩⟩
      let Rℤ : ModuleCat.{w} (ULift.{w} ℤ) := ModuleCat.of (ULift.{w} ℤ) (ULift.{w} ℤ)
      have hiso :=
        PaperLib.AbstractSimplicialComplex.reducedSingularHomologyLinkIsoSphereOfChartedSpace
          Rℤ (d := 2) (n := 0) hfin e (K.singleton_mem v) rfl (by omega : 0 < 2) 0
      have hzeroS : Limits.IsZero ((TauCeti.reducedSingularHomologyFunctor Rℤ 0).obj
          (TopCat.sphere.{w} 1)) :=
        TauCeti.isZero_reducedSingularHomologyFunctor_topCatSphere_of_ne Rℤ (by omega : (0 : ℕ) ≠ 1)
      have hzeroL : Limits.IsZero ((TauCeti.reducedSingularHomologyFunctor Rℤ 0).obj
          (TopCat.of (Realization (PaperLib.PreAbstractSimplicialComplex.activeComplex
            (PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex {v}))))) :=
        hzeroS.of_iso hiso
      rw [← K.vertexLink_eq_link v] at hzeroL
      have := hneA
      have hpcA : PathConnectedSpace (Realization A) :=
        TauCeti.pathConnectedSpace_of_isZero_reducedSingularHomologyFunctor_zero hzeroL
      have hconnA : A.toPreAbstractSimplicialComplex.IsConnected :=
        (PreAbstractSimplicialComplex.connectedSpace_realization_iff_isConnected (K := A)).mp
          hpcA.connectedSpace
      intro u hu w hw
      have hreachA : A.oneSkeleton.Reachable ⟨u, hu⟩ ⟨w, hw⟩ :=
        (PreAbstractSimplicialComplex.isConnected_iff_oneSkeleton_reachable.mp hconnA).2
          ⟨u, hu⟩ (by simpa [A]) ⟨w, hw⟩ (by simpa [A])
      let hom : A.oneSkeleton →g L.oneSkeleton :=
        { toFun := Subtype.val
          map_rel' := fun {x y} hxy ↦ by
            obtain ⟨hne, hpair⟩ := AbstractSimplicialComplex.oneSkeleton_adj.mp hxy
            refine PreAbstractSimplicialComplex.oneSkeleton_adj.mpr
              ⟨fun heq ↦ hne (Subtype.ext heq), ?_⟩
            simpa [A] using hpair }
      exact hreachA.map hom
    have hL_deg : ∀ u ∈ L.vertices, ({w : ι | L.oneSkeleton.Adj u w}).ncard = 2 := by
      intro u hu
      have huv_adj : K.oneSkeleton.Adj v u := mem_vertices_vertexLink_iff.mp hu
      obtain ⟨hvu, hedge⟩ := AbstractSimplicialComplex.oneSkeleton_adj.mp huv_adj
      have hcard_vu : ({v, u} : Finset ι).card = 1 + 1 := Finset.card_pair hvu
      have hchi2 : (PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex
          {v, u}).eulerChar = 2 := by
        have h := PaperLib.AbstractSimplicialComplex.eulerChar_link_of_homeomorph_chartedSpace
          (d := 2) (n := 1) hfin e hedge hcard_vu
        simpa using h
      let L2 := PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex {v, u}
      have hL2_card1 : ∀ τ ∈ L2, τ.card = 1 := fun τ hτ ↦ by
        obtain ⟨hτne, hdisj, hmem⟩ := PreAbstractSimplicialComplex.mem_link_nonempty.mp hτ
        have hle3 : (τ ∪ {v, u}).card ≤ 3 := hpure.card_le hmem
        have hdisj' : Disjoint τ {v, u} := hdisj
        rw [Finset.card_union_of_disjoint hdisj', hcard_vu] at hle3
        have hpos : 1 ≤ τ.card := Finset.card_pos.mpr hτne
        omega
      have hL2_fin : L2.faces.Finite := Set.toFinite _
      have hL2_euler : L2.eulerChar = (L2.vertices.ncard : ℤ) := by
        rw [PreAbstractSimplicialComplex.eulerChar_eq_sum_toFinset hL2_fin]
        have hterm : ∀ τ ∈ hL2_fin.toFinset, (-1 : ℤ) ^ (τ.card + 1) = 1 := fun τ hτ ↦ by
          rw [hL2_card1 τ (hL2_fin.mem_toFinset.mp hτ)]
          norm_num
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 1
        have hbij : Set.BijOn (fun w : ι ↦ ({w} : Finset ι)) L2.vertices L2.faces := by
          refine ⟨fun w hw ↦ hw, fun w₁ _ w₂ _ heq ↦ Finset.singleton_injective heq,
            fun τ hτ ↦ ?_⟩
          obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (hL2_card1 τ hτ)
          exact ⟨w, PreAbstractSimplicialComplex.mem_vertices.mpr (hw ▸ hτ), hw.symm⟩
        rw [hbij.ncard_eq, ← Set.ncard_coe_finset]
        congr 1
        ext τ
        exact hL2_fin.mem_toFinset
      have hset_eq : {w : ι | L.oneSkeleton.Adj u w} = L2.vertices := by
        ext w
        simp only [Set.mem_ofPred_eq, L, oneSkeleton_vertexLink_adj_iff, mem_vertices, L2]
        rw [PreAbstractSimplicialComplex.mem_link_nonempty]
        simp only [Finset.singleton_nonempty, Finset.disjoint_singleton_left, Finset.mem_insert,
          Finset.mem_singleton, not_or, true_and]
        constructor
        · rintro ⟨huw, hvu', hvw, hmem⟩
          refine ⟨⟨fun h ↦ hvw h.symm, fun h ↦ huw h.symm⟩, ?_⟩
          have heq : ({w} : Finset ι) ∪ {v, u} = {v, u, w} := by
            ext x; simp [or_comm]
          rwa [heq]
        · rintro ⟨⟨hwv, hwu⟩, hmem⟩
          have heq : ({w} : Finset ι) ∪ {v, u} = {v, u, w} := by
            ext x; simp [or_comm]
          rw [heq] at hmem
          exact ⟨fun h ↦ hwu h.symm, hvu, fun h ↦ hwv h.symm, hmem⟩
      rw [hset_eq]
      have : (L2.vertices.ncard : ℤ) = 2 := hL2_euler.symm.trans hchi2
      omega
    rw [PreAbstractSimplicialComplex.isLinkCycle_iff]
    exact ⟨hLfin, hL_pure, hL_ne, hL_reach, hL_deg⟩
  exact isClosedSurfaceTriangulation_iff.mpr
    ⟨isSurfaceTriangulation_iff.mpr ⟨‹_›, hskel, fun v ↦ Or.inl (hv_cycle v)⟩,
      fun v ↦ isInteriorVertex_iff.mpr (hv_cycle v)⟩

/-- Every finite simplicial complex whose geometric realization is homeomorphic to a connected,
closed topological surface `M` (`IsTopologicalSurface M`) is a closed combinatorial surface
triangulation. -/
theorem isClosedSurfaceTriangulation_of_isTopologicalSurface
    {ι : Type*} {M : Type*} [TopologicalSpace M] [ConnectedSpace M] [IsTopologicalSurface M]
    {K : AbstractSimplicialComplex ι} [Finite ι] (e : Realization K ≃ₜ M) :
    K.IsClosedSurfaceTriangulation := by
  have h := (isTopologicalSurface_iff_euclideanSpace M).mp inferInstance
  let : ChartedSpace (EuclideanSpace ℝ (Fin 2)) M :=
    { atlas := Set.range fun x : M ↦ (h.2.2 x).choose
      chartAt := fun x ↦ (h.2.2 x).choose
      mem_chart_source := fun x ↦ (h.2.2 x).choose_spec
      chart_mem_atlas := fun x ↦ ⟨x, rfl⟩ }
  exact isClosedSurfaceTriangulation_of_homeomorph_chartedSpace e

/-- The rational topological Euler characteristic of a space `M : Type u`, defined as the
alternating sum of its singular Betti numbers with coefficients in `ULift.{u} ℚ`. -/
@[nolint defsWithUnderscore]
noncomputable def topEulerChar (M : Type u) [TopologicalSpace M] : ℤ :=
  ∑ᶠ i : ℕ, (-1 : ℤ) ^ i * Module.finrank (ULift.{u} ℚ)
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} (ULift.{u} ℚ)) i).obj
      (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ))).obj (TopCat.of M))

private lemma eulerChar_eq_tauCetiEulerChar_realization
    {ι : Type*} {K : AbstractSimplicialComplex ι} [Finite ι] :
    K.eulerChar = TauCeti.eulerChar (Realization K) := by
  classical
  have hfin : K.faces.Finite := Set.toFinite _
  have : Finite (TauCeti.SetLike.Face K) := Set.toFinite _
  let := Fintype.ofFinite (TauCeti.SetLike.Face K)
  rw [AbstractSimplicialComplex.eulerChar_def,
    PreAbstractSimplicialComplex.eulerChar_eq_sum_toFinset hfin,
    AbstractSimplicialComplex.eulerChar_realization (K := K), finsum_eq_sum_of_fintype]
  let eqv : TauCeti.SetLike.Face K ≃ {σ : Finset ι // σ ∈ hfin.toFinset} :=
    { toFun := fun σ ↦ ⟨σ.1, hfin.mem_toFinset.mpr σ.2⟩
      invFun := fun σ ↦ ⟨σ.1, hfin.mem_toFinset.mp σ.2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  symm
  calc
    ∑ σ : TauCeti.SetLike.Face K, (-1 : ℤ) ^ (σ.1.card + 1)
        = ∑ σ : {σ : Finset ι // σ ∈ hfin.toFinset}, (-1 : ℤ) ^ (σ.1.card + 1) :=
      Fintype.sum_equiv eqv _ _ fun _ ↦ rfl
    _ = ∑ σ ∈ hfin.toFinset, (-1 : ℤ) ^ (σ.card + 1) :=
      Finset.sum_coe_sort hfin.toFinset fun σ ↦ (-1 : ℤ) ^ (σ.card + 1)

/-- For any finite simplicial complex `K` with `Realization K ≃ₜ M`, the combinatorial Euler
characteristic `K.eulerChar` equals `topEulerChar M`. -/
theorem eulerChar_eq_topEulerChar_of_homeomorph
    {ι : Type*} {M : Type u} [TopologicalSpace M]
    {K : AbstractSimplicialComplex ι} [Finite ι] (e : Realization K ≃ₜ M) :
    K.eulerChar = topEulerChar M := by
  classical
  let := Fintype.ofFinite ι
  let eqv : ι ≃ ULift.{u} (Fin (Fintype.card ι)) := (Fintype.equivFin ι).trans Equiv.ulift.symm
  let Kfin : AbstractSimplicialComplex (ULift.{u} (Fin (Fintype.card ι))) :=
    relabelComplex K eqv
  let seqv := relabelComplexEquiv K eqv
  have hchi_eq : K.eulerChar = Kfin.eulerChar := (eulerChar_eq_of_simplicialEquiv seqv).symm
  let e_fin : Realization Kfin ≃ₜ M := (realizationHomeomorphOfSimplicialEquiv seqv).symm.trans e
  have : Finite (TauCeti.SetLike.Face Kfin) := Set.toFinite _
  have hcw : Kfin.eulerChar = TauCeti.eulerChar (Realization Kfin) :=
    eulerChar_eq_tauCetiEulerChar_realization
  have htau : TauCeti.eulerChar (Realization Kfin) =
      ∑ᶠ i : ℕ, (-1 : ℤ) ^ i * Module.finrank (ULift.{u} ℚ)
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} (ULift.{u} ℚ)) i).obj
          (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ))).obj (TopCat.of (Realization Kfin))) :=
    TauCeti.eulerChar_eq_finsum_finrank_singularHomology (Realization Kfin) (ULift.{u} ℚ)
  have hbetti : ∀ i : ℕ,
      Module.finrank (ULift.{u} ℚ)
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} (ULift.{u} ℚ)) i).obj
          (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ))).obj (TopCat.of (Realization Kfin))) =
      Module.finrank (ULift.{u} ℚ)
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} (ULift.{u} ℚ)) i).obj
          (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ))).obj (TopCat.of M)) := fun i ↦ by
    have hiso := (e_fin.toHomotopyEquiv.singularHomologyIso
      (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) i).toLinearEquiv
    exact hiso.finrank_eq
  rw [hchi_eq, hcw, htau]
  simp_rw [hbetti]
  rfl

/-- For any finite simplicial complex `K` with `Realization K ≃ₜ M` where `M` has
`[TauCeti.FiniteCWType M]` in the same universe as `ι`, the combinatorial Euler characteristic
`K.eulerChar` equals `TauCeti.eulerChar M`. -/
theorem eulerChar_eq_tauCetiEulerChar_of_homeomorph
    {ι M : Type u} [TopologicalSpace M] [TauCeti.FiniteCWType M]
    {K : AbstractSimplicialComplex ι} [Finite ι] (e : Realization K ≃ₜ M) :
    K.eulerChar = TauCeti.eulerChar M := by
  have : Finite (TauCeti.SetLike.Face K) := Set.toFinite _
  rw [eulerChar_eq_tauCetiEulerChar_realization, e.symm.eulerChar_eq]

end TopologicalToCombinatorial

/-! ### 2. Identification of `[0, 1]^2 / ~` with `TauCeti.KleinBottle` -/

section KleinBottleModel

open unitInterval

private noncomputable def circleAngleMap (y : I) : Circle :=
  AddCircle.homeomorphCircle one_ne_zero (y : UnitAddCircle)

private lemma continuous_circleAngleMap : Continuous circleAngleMap :=
  (AddCircle.homeomorphCircle one_ne_zero).continuous.comp
    (continuous_quotient_mk'.comp continuous_subtype_val)

private lemma circleAngleMap_apply_toCircle (y : I) :
    circleAngleMap y = AddCircle.toCircle (y : UnitAddCircle) :=
  AddCircle.homeomorphCircle_apply one_ne_zero _

private lemma circleAngleMap_symm (y : I) :
    circleAngleMap (unitInterval.symm y) = TauCeti.circleInvHomeomorph (circleAngleMap y) := by
  rw [TauCeti.circleInvHomeomorph_apply, circleAngleMap_apply_toCircle,
    circleAngleMap_apply_toCircle]
  have hsub : ((unitInterval.symm y : ℝ) : UnitAddCircle) = -((y : ℝ) : UnitAddCircle) := by
    change ((1 - (y : ℝ) : ℝ) : UnitAddCircle) = -((y : ℝ) : UnitAddCircle)
    rw [sub_eq_add_neg, QuotientAddGroup.mk_add, QuotientAddGroup.mk_neg]
    have h10 : ((1 : ℝ) : UnitAddCircle) = 0 := AddCircle.coe_period 1
    rw [h10, zero_add]
  rw [hsub, AddCircle.toCircle_neg]

private lemma circleAngleMap_eq_iff (y₁ y₂ : I) :
    circleAngleMap y₁ = circleAngleMap y₂ ↔
      y₁ = y₂ ∨ (y₁ = 0 ∧ y₂ = 1) ∨ (y₁ = 1 ∧ y₂ = 0) := by
  rw [circleAngleMap, circleAngleMap, (AddCircle.homeomorphCircle one_ne_zero).injective.eq_iff]
  have h10 : ((1 : ℝ) : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) := AddCircle.coe_period 1
  constructor
  · intro h
    rcases eq_or_lt_of_le y₁.2.2 with h1 | h1lt <;> rcases eq_or_lt_of_le y₂.2.2 with h2 | h2lt
    · exact Or.inl (Subtype.ext (h1.trans h2.symm))
    · have hy1 : y₁ = 1 := Subtype.ext h1
      subst hy1
      have h0 : ((0 : ℝ) : UnitAddCircle) = ((y₂ : ℝ) : UnitAddCircle) := by
        have h' : ((1 : ℝ) : UnitAddCircle) = ((y₂ : ℝ) : UnitAddCircle) := h
        rw [h10] at h'
        exact h'
      rw [AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0) (by norm_num) ⟨y₂.2.1, by linarith⟩] at h0
      exact Or.inr (Or.inr ⟨rfl, Subtype.ext h0.symm⟩)
    · have hy2 : y₂ = 1 := Subtype.ext h2
      subst hy2
      have h0 : ((y₁ : ℝ) : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) := by
        have h' : ((y₁ : ℝ) : UnitAddCircle) = ((1 : ℝ) : UnitAddCircle) := h
        rw [h10] at h'
        exact h'
      rw [AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0) ⟨y₁.2.1, by linarith⟩ (by norm_num)] at h0
      exact Or.inr (Or.inl ⟨Subtype.ext h0, rfl⟩)
    · rw [AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0)
        ⟨y₁.2.1, by linarith⟩ ⟨y₂.2.1, by linarith⟩] at h
      exact Or.inl (Subtype.ext h)
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact h10.symm
    · exact h10

private noncomputable def squareToKleinBottle (p : I × I) : TauCeti.KleinBottle :=
  TauCeti.MappingTorus.mk TauCeti.circleInvHomeomorph (circleAngleMap p.2) (p.1 : ℝ)

private lemma squareToKleinBottle_rel {p q : I × I} (h : kleinSquareRel p q) :
    squareToKleinBottle p = squareToKleinBottle q := by
  cases h with
  | topBot x =>
    have h1eq : circleAngleMap 1 = circleAngleMap 0 :=
      (circleAngleMap_eq_iff 1 0).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))
    simp [squareToKleinBottle, h1eq]
  | leftRight y =>
    dsimp [squareToKleinBottle]
    rw [circleAngleMap_symm, ← zero_add (1 : ℝ), TauCeti.MappingTorus.mk_apply_add_one]

private noncomputable def kleinQuotToTauCeti : KleinBottleQuotient → TauCeti.KleinBottle :=
  Quot.lift squareToKleinBottle fun _ _ h ↦ squareToKleinBottle_rel h

private lemma continuous_kleinQuotToTauCeti : Continuous kleinQuotToTauCeti := by
  refine continuous_quot_lift _ ?_
  exact (TauCeti.MappingTorus.continuous_mk _).comp
    ((continuous_circleAngleMap.comp continuous_snd).prodMk
      (continuous_subtype_val.comp continuous_fst))

private lemma kleinQuotToTauCeti_surjective : Function.Surjective kleinQuotToTauCeti := by
  intro w
  obtain ⟨⟨z, t⟩, rfl⟩ := TauCeti.MappingTorus.mk_surjective TauCeti.circleInvHomeomorph w
  let k : ℤ := ⌊t⌋
  let x : I := ⟨Int.fract t, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  let z' : Circle := (TauCeti.circleInvHomeomorph ^ (-k)) z
  obtain ⟨θ, hθ⟩ := (AddCircle.homeomorphCircle one_ne_zero).surjective z'
  have hy_mem : ∃ y : I, (y : UnitAddCircle) = θ := by
    obtain ⟨r, rfl⟩ := Quotient.exists_rep θ
    refine ⟨⟨Int.fract r, Int.fract_nonneg r, (Int.fract_lt_one r).le⟩, ?_⟩
    rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff]
    refine ⟨-⌊r⌋, ?_⟩
    rw [zsmul_eq_mul, mul_one, Int.cast_neg]
    change -(⌊r⌋ : ℝ) = Int.fract r - r
    rw [Int.fract]
    ring
  obtain ⟨y, hy⟩ := hy_mem
  refine ⟨Quot.mk kleinSquareRel (x, y), ?_⟩
  change squareToKleinBottle (x, y) = _
  dsimp [squareToKleinBottle]
  have hcy : circleAngleMap y = z' := by
    change AddCircle.homeomorphCircle one_ne_zero (y : UnitAddCircle) = z'
    rw [hy, hθ]
  rw [hcy]
  have htx : t = (x : ℝ) + (k : ℝ) := by
    change t = Int.fract t + (⌊t⌋ : ℝ)
    rw [Int.fract]
    ring
  conv_rhs => rw [htx]
  rw [← TauCeti.MappingTorus.mk_vadd TauCeti.circleInvHomeomorph k
    ((TauCeti.circleInvHomeomorph ^ (-k)) z) (x : ℝ)]
  congr 1
  rw [← Homeomorph.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, Homeomorph.one_apply]

private lemma kleinQuot_topBot_eq (x : I) :
    Quot.mk kleinSquareRel (x, (0 : I)) = Quot.mk kleinSquareRel (x, (1 : I)) :=
  Quot.sound (kleinSquareRel.topBot x)

private lemma kleinQuot_leftRight_eq (y : I) :
    Quot.mk kleinSquareRel ((0 : I), y) =
      Quot.mk kleinSquareRel ((1 : I), unitInterval.symm y) :=
  Quot.sound (kleinSquareRel.leftRight y)

private lemma circleInvHomeomorph_zpow_neg_one (z : Circle) :
    (TauCeti.circleInvHomeomorph ^ (-1 : ℤ)) z = TauCeti.circleInvHomeomorph z := by
  rw [zpow_neg_one]
  change TauCeti.circleInvHomeomorph.symm z = TauCeti.circleInvHomeomorph z
  rw [Homeomorph.symm_apply_eq, TauCeti.circleInvHomeomorph_apply,
    TauCeti.circleInvHomeomorph_apply, inv_inv]

private lemma kleinQuotToTauCeti_injective : Function.Injective kleinQuotToTauCeti := by
  intro q₁ q₂ h
  obtain ⟨⟨x₁, y₁⟩, rfl⟩ := Quot.exists_rep q₁
  obtain ⟨⟨x₂, y₂⟩, rfl⟩ := Quot.exists_rep q₂
  change squareToKleinBottle (x₁, y₁) = squareToKleinBottle (x₂, y₂) at h
  dsimp [squareToKleinBottle] at h
  obtain ⟨n, hz, ht⟩ := (TauCeti.MappingTorus.mk_eq_iff TauCeti.circleInvHomeomorph).mp h
  obtain ⟨hx1_0, hx1_1⟩ := x₁.2
  obtain ⟨hx2_0, hx2_1⟩ := x₂.2
  have hn1 : (-1 : ℤ) ≤ n := by exact_mod_cast (by linarith : (-1 : ℝ) ≤ n)
  have hn2 : n ≤ 1 := by exact_mod_cast (by linarith : (n : ℝ) ≤ 1)
  interval_cases n
  · norm_num at ht
    have hx1_val : (x₁ : ℝ) = 0 := by linarith
    have hx2_val : (x₂ : ℝ) = 1 := by linarith
    have hx1_eq : x₁ = 0 := Subtype.ext hx1_val
    have hx2_eq : x₂ = 1 := Subtype.ext hx2_val
    subst hx1_eq; subst hx2_eq
    have hinv : circleAngleMap (unitInterval.symm y₂) = circleAngleMap y₁ := by
      rw [circleAngleMap_symm, ← hz, circleInvHomeomorph_zpow_neg_one]
    rcases (circleAngleMap_eq_iff (unitInterval.symm y₂) y₁).mp hinv with
      heq | ⟨h0, h1⟩ | ⟨h1, h0⟩
    · have hy₂ : y₂ = unitInterval.symm y₁ := by rw [← heq, unitInterval.symm_symm]
      rw [hy₂, kleinQuot_leftRight_eq y₁]
    · have hval : (1 : ℝ) - (y₂ : ℝ) = 0 := congrArg Subtype.val h0
      have hy₂ : y₂ = 1 := Subtype.ext (by linarith)
      subst hy₂; subst h1
      rw [kleinQuot_leftRight_eq 1, unitInterval.symm_one, kleinQuot_topBot_eq 1]
    · have hval : (1 : ℝ) - (y₂ : ℝ) = 1 := congrArg Subtype.val h1
      have hy₂ : y₂ = 0 := Subtype.ext (by linarith)
      subst hy₂; subst h0
      rw [kleinQuot_leftRight_eq 0, unitInterval.symm_zero, kleinQuot_topBot_eq 1]
  · norm_num at ht
    have hxeq : x₁ = x₂ := Subtype.ext (by linarith)
    subst hxeq
    have hzeq : circleAngleMap y₂ = circleAngleMap y₁ := by simpa using hz
    rcases (circleAngleMap_eq_iff y₂ y₁).mp hzeq with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact (kleinQuot_topBot_eq x₁).symm
    · exact kleinQuot_topBot_eq x₁
  · norm_num at ht
    have hx1_val : (x₁ : ℝ) = 1 := by linarith
    have hx2_val : (x₂ : ℝ) = 0 := by linarith
    have hx1_eq : x₁ = 1 := Subtype.ext hx1_val
    have hx2_eq : x₂ = 0 := Subtype.ext hx2_val
    subst hx1_eq; subst hx2_eq
    have hinv : circleAngleMap (unitInterval.symm y₁) = circleAngleMap y₂ := by
      rw [circleAngleMap_symm]
      rw [zpow_one] at hz
      have hz' := congrArg TauCeti.circleInvHomeomorph hz
      simpa [TauCeti.circleInvHomeomorph_apply] using hz'.symm
    rcases (circleAngleMap_eq_iff (unitInterval.symm y₁) y₂).mp hinv with
      heq | ⟨h0, h1⟩ | ⟨h1, h0⟩
    · have hy₁ : y₁ = unitInterval.symm y₂ := by rw [← heq, unitInterval.symm_symm]
      rw [hy₁, ← kleinQuot_leftRight_eq y₂]
    · have hval : (1 : ℝ) - (y₁ : ℝ) = 0 := congrArg Subtype.val h0
      have hy₁ : y₁ = 1 := Subtype.ext (by linarith)
      subst hy₁; subst h1
      calc
        Quot.mk kleinSquareRel ((1 : I), (1 : I))
            = Quot.mk kleinSquareRel ((1 : I), (0 : I)) := (kleinQuot_topBot_eq 1).symm
        _ = Quot.mk kleinSquareRel ((1 : I), unitInterval.symm 1) := by rw [unitInterval.symm_one]
        _ = Quot.mk kleinSquareRel ((0 : I), (1 : I)) := (kleinQuot_leftRight_eq 1).symm
    · have hval : (1 : ℝ) - (y₁ : ℝ) = 1 := congrArg Subtype.val h1
      have hy₁ : y₁ = 0 := Subtype.ext (by linarith)
      subst hy₁; subst h0
      calc
        Quot.mk kleinSquareRel ((1 : I), (0 : I))
            = Quot.mk kleinSquareRel ((1 : I), (1 : I)) := kleinQuot_topBot_eq 1
        _ = Quot.mk kleinSquareRel ((1 : I), unitInterval.symm 0) := by rw [unitInterval.symm_zero]
        _ = Quot.mk kleinSquareRel ((0 : I), (0 : I)) := (kleinQuot_leftRight_eq 0).symm

private instance instCompactSpaceKleinBottleQuotient' : CompactSpace KleinBottleQuotient :=
  ⟨by
    rw [← Set.range_eq_univ.mpr Quot.exists_rep]
    exact isCompact_range continuous_quot_mk⟩

/-- Explicit homeomorphism $[0, 1]^2 / {\sim} \simeq \text{TauCeti.KleinBottle}$ identifying the
fundamental-square Klein bottle quotient with `TauCeti.KleinBottle`. -/
@[nolint defsWithUnderscore]
noncomputable def kleinBottleQuotientHomeomorph : KleinBottleQuotient ≃ₜ TauCeti.KleinBottle :=
  let : T2Space TauCeti.KleinBottle :=
    PaperLib.MappingTorus.instT2Space TauCeti.circleInvHomeomorph
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective kleinQuotToTauCeti
      ⟨kleinQuotToTauCeti_injective, kleinQuotToTauCeti_surjective⟩)
    continuous_kleinQuotToTauCeti

instance instCompactSpaceKleinBottleQuotient : CompactSpace KleinBottleQuotient :=
  instCompactSpaceKleinBottleQuotient'

instance instConnectedSpaceKleinBottleQuotient : ConnectedSpace KleinBottleQuotient :=
  let : ConnectedSpace TauCeti.KleinBottle :=
    PaperLib.MappingTorus.instConnectedSpace TauCeti.circleInvHomeomorph
  kleinBottleQuotientHomeomorph.symm.surjective.connectedSpace
    kleinBottleQuotientHomeomorph.symm.continuous

instance instIsTopologicalSurfaceKleinBottleQuotient :
    IsTopologicalSurface KleinBottleQuotient :=
  kleinBottleQuotientHomeomorph.symm.isTopologicalSurface

/-- Every finite simplicial complex whose realization is homeomorphic to `KleinBottleQuotient`
is a closed combinatorial surface triangulation. -/
theorem isClosedSurfaceTriangulation_of_isKleinBottleTriangulation
    {ι : Type*} {K : AbstractSimplicialComplex ι} (hK : IsKleinBottleTriangulation K) :
    K.IsClosedSurfaceTriangulation := by
  obtain ⟨_, ⟨e⟩⟩ := isKleinBottleTriangulation_iff.mp hK
  exact isClosedSurfaceTriangulation_of_isTopologicalSurface e

end KleinBottleModel

/-! ### 3. Iterated stellar edge subdivision for asymptotic degree growth -/

section StellarEdgeSubdivision

private noncomputable def stellarEdgeSubdivideStep {ι : Type*} [DecidableEq ι]
    (K : AbstractSimplicialComplex ι) {b c : ι} (hbc_ne : b ≠ c)
    (hbc : ({b, c} : Finset ι) ∈ K) :
    AbstractSimplicialComplex (Option ι) :=
  let Kmap : PreAbstractSimplicialComplex (Option ι) :=
    K.toPreAbstractSimplicialComplex.map Option.some
  let S : PreAbstractSimplicialComplex (Option ι) :=
    PreAbstractSimplicialComplex.stellarSubdivision Kmap {some b, some c} none
  { faces := S.faces
    isRelLowerSet_faces := S.isRelLowerSet_faces
    singleton_mem := fun x ↦ by
      cases x with
      | none =>
        change ({none} : Finset (Option ι)) ∈ S
        rw [PreAbstractSimplicialComplex.singleton_mem_stellarSubdivision_iff]
        refine ⟨{b, c}, hbc, ?_⟩
        ext y; simp
      | some v =>
        change ({some v} : Finset (Option ι)) ∈ S
        rw [PreAbstractSimplicialComplex.mem_stellarSubdivision_iff_of_notMem (by simp)]
        refine ⟨⟨{v}, K.singleton_mem v, by simp⟩, fun hsub ↦ ?_⟩
        have hb : some b ∈ ({some v} : Finset (Option ι)) := hsub (by simp)
        have hc : some c ∈ ({some v} : Finset (Option ι)) := hsub (by simp)
        simp only [Finset.mem_singleton, Option.some.injEq] at hb hc
        exact hbc_ne (hb.trans hc.symm) }

private lemma stellarEdgeSubdivideStep_mem_triangle {ι : Type*} [DecidableEq ι]
    {K : AbstractSimplicialComplex ι} {a b c : ι} (_hab : a ≠ b) (hac : a ≠ c) (hbc_ne : b ≠ c)
    (habc : ({a, b, c} : Finset ι) ∈ K)
    (hbc : ({b, c} : Finset ι) ∈ K) :
    ({some a, some b, none} : Finset (Option ι)) ∈ stellarEdgeSubdivideStep K hbc_ne hbc := by
  have heq : ({some a, some b, none} : Finset (Option ι)) =
      insert (none : Option ι) {some a, some b} := by
    ext x; simp [or_comm, or_left_comm]
  rw [heq]
  change insert (none : Option ι) {some a, some b} ∈
    PreAbstractSimplicialComplex.stellarSubdivision
      (K.toPreAbstractSimplicialComplex.map Option.some) {some b, some c} none
  have hnot : (none : Option ι) ∉ ({some a, some b} : Finset (Option ι)) := by simp
  rw [PreAbstractSimplicialComplex.insert_mem_stellarSubdivision_iff hnot]
  refine ⟨fun hsub ↦ ?_, ?_⟩
  · have hc : some c ∈ ({some a, some b} : Finset (Option ι)) := hsub (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton, Option.some.injEq] at hc
    exact hc.elim (fun h ↦ hac h.symm) (fun h ↦ hbc_ne h.symm)
  · refine ⟨{a, b, c}, habc, ?_⟩
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
    aesop

private lemma stellarEdgeSubdivideStep_mem_triangle' {ι : Type*} [DecidableEq ι]
    {K : AbstractSimplicialComplex ι} {a b c : ι} (hab : a ≠ b) (_hac : a ≠ c) (hbc_ne : b ≠ c)
    (habc : ({a, b, c} : Finset ι) ∈ K)
    (hbc : ({b, c} : Finset ι) ∈ K) :
    ({some a, none, some c} : Finset (Option ι)) ∈ stellarEdgeSubdivideStep K hbc_ne hbc := by
  have heq : ({some a, none, some c} : Finset (Option ι)) =
      insert (none : Option ι) {some a, some c} := by
    ext x; simp [or_left_comm]
  rw [heq]
  change insert (none : Option ι) {some a, some c} ∈
    PreAbstractSimplicialComplex.stellarSubdivision
      (K.toPreAbstractSimplicialComplex.map Option.some) {some b, some c} none
  have hnot : (none : Option ι) ∉ ({some a, some c} : Finset (Option ι)) := by simp
  rw [PreAbstractSimplicialComplex.insert_mem_stellarSubdivision_iff hnot]
  refine ⟨fun hsub ↦ ?_, ?_⟩
  · have hb : some b ∈ ({some a, some c} : Finset (Option ι)) := hsub (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton, Option.some.injEq] at hb
    exact hb.elim (fun h ↦ hab h.symm) (fun h ↦ hbc_ne h)
  · refine ⟨{a, b, c}, habc, ?_⟩
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
    aesop

private lemma realizationHomeomorph_stellarEdgeSubdivideStep {ι : Type*} [DecidableEq ι]
    (K : AbstractSimplicialComplex ι) {b c : ι} (hbc_ne : b ≠ c)
    (hbc : ({b, c} : Finset ι) ∈ K) :
    Nonempty (Realization (stellarEdgeSubdivideStep K hbc_ne hbc) ≃ₜ Realization K) := by
  let Kmap : PreAbstractSimplicialComplex (Option ι) :=
    K.toPreAbstractSimplicialComplex.map Option.some
  let S := stellarEdgeSubdivideStep K hbc_ne hbc
  have hbc_map : ({some b, some c} : Finset (Option ι)) ∈ Kmap := by
    refine ⟨{b, c}, hbc, ?_⟩
    ext y; simp
  have hnone : ({none} : Finset (Option ι)) ∉ Kmap := by
    rintro ⟨τ, _, hτ⟩
    have hmem : (none : Option ι) ∈ Finset.image Option.some τ := by
      change (none : Option ι) ∈ (fun s ↦ Finset.image Option.some s) τ
      rw [hτ]
      simp
    obtain ⟨_, _, hcon⟩ := Finset.mem_image.mp hmem
    exact Option.some_ne_none _ hcon
  let A : AbstractSimplicialComplex (Option ι) := ⊤
  have hK_le : Kmap ≤ A.toPreAbstractSimplicialComplex := PreAbstractSimplicialComplex.le_top Kmap
  have hS_le : S.toPreAbstractSimplicialComplex ≤ A.toPreAbstractSimplicialComplex :=
    PreAbstractSimplicialComplex.le_top S.toPreAbstractSimplicialComplex
  obtain ⟨e_sub, _⟩ := PreAbstractSimplicialComplex.exists_homeomorph_stellarSubdivision
    (A := A) (K := Kmap) (σ := {some b, some c}) (v := none) hbc_map hnone hK_le hS_le
  let e_S : Realization S ≃ₜ
      {x : Realization A // x.1.support ∈ S.toPreAbstractSimplicialComplex} :=
    S.toPreAbstractSimplicialComplex.realizationRelabelingHomeomorph
      (Function.Embedding.refl (Option ι)) PreAbstractSimplicialComplex.map_id rfl hS_le
  let someEmb : ι ↪ Option ι := ⟨Option.some, Option.some_injective ι⟩
  have hmap_eq : K.toPreAbstractSimplicialComplex.map someEmb = Kmap := by
    ext τ
    simp [Kmap, someEmb]
  let e_K : Realization K ≃ₜ {x : Realization A // x.1.support ∈ Kmap} :=
    K.toPreAbstractSimplicialComplex.realizationRelabelingHomeomorph someEmb hmap_eq rfl hK_le
  exact ⟨e_S.trans (e_sub.trans e_K.symm)⟩

private lemma faceDegree_stellarEdgeSubdivideStep {ι : Type*} [DecidableEq ι] [Finite ι]
    (K : AbstractSimplicialComplex ι) {a b c : ι} (hab : a ≠ b) (hac : a ≠ c) (hbc_ne : b ≠ c)
    (habc : ({a, b, c} : Finset ι) ∈ K) (hbc : ({b, c} : Finset ι) ∈ K) :
    faceDegree K a + 1 ≤ faceDegree (stellarEdgeSubdivideStep K hbc_ne hbc) (some a) := by
  classical
  let := Fintype.ofFinite ι
  let S := stellarEdgeSubdivideStep K hbc_ne hbc
  let : Fintype (Face2 K) := Fintype.ofFinite (Face2 K)
  let : Fintype (Face2 S) := Fintype.ofFinite (Face2 S)
  have hcard_abc : ({a, b, c} : Finset ι).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
      Finset.card_insert_of_notMem (by simp [hbc_ne]), Finset.card_singleton]
  let f₀ : Face2 K := ⟨{a, b, c}, habc, hcard_abc⟩
  let A_old : Finset (Face2 K) := (Finset.univ.filter fun σ : Face2 K ↦ a ∈ σ.1).erase f₀
  have hf₀_mem : f₀ ∈ Finset.univ.filter fun σ : Face2 K ↦ a ∈ σ.1 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [f₀]⟩
  have hA_old_card : A_old.card + 1 = faceDegree K a := by
    rw [Finset.card_erase_of_mem hf₀_mem, faceDegree_eq_natCard_face2,
      Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hpos : 0 < (Finset.univ.filter fun σ : Face2 K ↦ a ∈ σ.1).card :=
      Finset.card_pos.mpr ⟨f₀, hf₀_mem⟩
    omega
  let oldImg : Finset (Face2 S) := Finset.univ.filter fun τ : Face2 S ↦
    some a ∈ τ.1 ∧ none ∉ τ.1 ∧ ∃ σ ∈ A_old, τ.1 = σ.1.map Function.Embedding.some
  have hA_le_oldImg : A_old.card ≤ oldImg.card := by
    rw [← Finset.card_attach (s := A_old)]
    refine Finset.card_le_card_of_injOn
      (fun σ ↦ ⟨σ.1.1.map Function.Embedding.some, ?_, by simp [σ.1.2.2]⟩)
      (fun σ _ ↦ ?_) (fun σ₁ _ σ₂ _ heq ↦ ?_)
    · change σ.1.1.map Function.Embedding.some ∈
        PreAbstractSimplicialComplex.stellarSubdivision
          (K.toPreAbstractSimplicialComplex.map Option.some) {some b, some c} none
      rw [PreAbstractSimplicialComplex.mem_stellarSubdivision_iff_of_notMem (by simp)]
      refine ⟨⟨σ.1.1, σ.1.2.1, by ext x; simp⟩, fun hsub ↦ ?_⟩
      have hbσ : b ∈ σ.1.1 := by
        have hmem : some b ∈ σ.1.1.map Function.Embedding.some := hsub (by simp)
        simpa using hmem
      have hcσ : c ∈ σ.1.1 := by
        have hmem : some c ∈ σ.1.1.map Function.Embedding.some := hsub (by simp)
        simpa using hmem
      have hσ_mem := Finset.mem_erase.mp σ.2
      have haσ : a ∈ σ.1.1 := (Finset.mem_filter.mp hσ_mem.2).2
      have hsub_abc : {a, b, c} ⊆ σ.1.1 := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have heq_abc : σ.1.1 = {a, b, c} :=
        (Finset.eq_of_subset_of_card_le hsub_abc (by rw [σ.1.2.2, hcard_abc])).symm
      exact hσ_mem.1 (Subtype.ext heq_abc)
    · simp only [oldImg, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      have haσ : a ∈ σ.1.1 := (Finset.mem_filter.mp (Finset.mem_erase.mp σ.2).2).2
      exact ⟨by simpa using haσ, by simp, ⟨σ.1, σ.2, rfl⟩⟩
    · exact Subtype.ext (Subtype.ext (Finset.map_injective Function.Embedding.some
        (congrArg Subtype.val heq)))
  let t₁ : Face2 S := ⟨{some a, some b, none},
    stellarEdgeSubdivideStep_mem_triangle hab hac hbc_ne habc hbc, by
      rw [Finset.card_insert_of_notMem (by simp [hab]),
        Finset.card_insert_of_notMem (by simp), Finset.card_singleton]⟩
  let t₂ : Face2 S := ⟨{some a, none, some c},
    stellarEdgeSubdivideStep_mem_triangle' hab hac hbc_ne habc hbc, by
      rw [Finset.card_insert_of_notMem (by simp [hac]),
        Finset.card_insert_of_notMem (by simp), Finset.card_singleton]⟩
  have ht1_ne_t2 : t₁ ≠ t₂ := by
    intro heq
    have hmem : (some b : Option ι) ∈ t₂.1 := (congrArg Subtype.val heq) ▸ (by simp [t₁])
    simp only [t₂, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with hba | hnone | hbc'
    · exact hab (Option.some.inj hba).symm
    · exact Option.some_ne_none b hnone
    · exact hbc_ne (Option.some.inj hbc')
  have ht1_not : t₁ ∉ oldImg := fun h ↦ (Finset.mem_filter.mp h).2.2.1 (by simp [t₁])
  have ht2_not : t₂ ∉ oldImg := fun h ↦ (Finset.mem_filter.mp h).2.2.1 (by simp [t₂])
  let newSet : Finset (Face2 S) := insert t₁ (insert t₂ oldImg)
  have hnew_card : newSet.card = oldImg.card + 2 := by
    rw [Finset.card_insert_of_notMem (by simp [ht1_ne_t2, ht1_not]),
      Finset.card_insert_of_notMem ht2_not]
  have hnew_sub : newSet ⊆ Finset.univ.filter fun τ : Face2 S ↦ some a ∈ τ.1 := by
    intro τ hτ
    simp only [newSet, Finset.mem_insert] at hτ
    rcases hτ with rfl | rfl | hold
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [t₁]⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [t₂]⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hold).2.1⟩
  have hdegS : (Finset.univ.filter fun τ : Face2 S ↦ some a ∈ τ.1).card =
      faceDegree S (some a) := by
    rw [faceDegree_eq_natCard_face2, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hcard_le := Finset.card_le_card hnew_sub
  rw [hnew_card, hdegS] at hcard_le
  change _ ≤ faceDegree S (some a)
  omega

/-- Iterated stellar edge subdivision starting from any finite simplicial complex `K₀` possessing a
triangular face `{a₀, b₀, c₀}`: for every `n : ℕ`, there exists a complex `K_n` on
`Fin (Nat.card ι₀ + n)` with `Realization K_n ≃ₜ Realization K₀` and
`faceDegree K₀ a₀ + n ≤ cyclicChromaticNumber K_n`. -/
theorem exists_stellarEdgeSubdivide_iter {ι₀ : Type*} [DecidableEq ι₀] [Finite ι₀]
    (K₀ : AbstractSimplicialComplex ι₀) {a₀ b₀ c₀ : ι₀}
    (hab : a₀ ≠ b₀) (hac : a₀ ≠ c₀) (hbc_ne : b₀ ≠ c₀)
    (habc : ({a₀, b₀, c₀} : Finset ι₀) ∈ K₀) :
    ∀ n : ℕ, ∃ (K : AbstractSimplicialComplex (Fin (Nat.card ι₀ + n))),
      Nonempty (Realization K ≃ₜ Realization K₀) ∧
      faceDegree K₀ a₀ + n ≤ cyclicChromaticNumber K := by
  classical
  have step_all : ∀ n : ℕ, ∃ (ι : Type) (_ : DecidableEq ι) (_ : Finite ι)
      (K : AbstractSimplicialComplex ι) (a b c : ι),
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ({a, b, c} : Finset ι) ∈ K ∧
      Nat.card ι = Nat.card ι₀ + n ∧
      Nonempty (Realization K ≃ₜ Realization K₀) ∧
      faceDegree K₀ a₀ + n ≤ faceDegree K a := by
    intro n
    induction n with
    | zero =>
      let := Fintype.ofFinite ι₀
      let eqv : ι₀ ≃ Fin (Nat.card ι₀) :=
        (Fintype.equivFin ι₀).trans (finCongr Nat.card_eq_fintype_card.symm)
      let K_base : AbstractSimplicialComplex (Fin (Nat.card ι₀)) := relabelComplex K₀ eqv
      let seqv := relabelComplexEquiv K₀ eqv
      have hdeg_eq : faceDegree K_base (eqv a₀) = faceDegree K₀ a₀ := by
        have hbij : Set.BijOn (fun σ : Finset ι₀ ↦ σ.map eqv.toEmbedding)
            {σ | σ ∈ K₀ ∧ σ.card = 3 ∧ a₀ ∈ σ}
            {τ | τ ∈ K_base ∧ τ.card = 3 ∧ eqv a₀ ∈ τ} := by
          refine ⟨fun σ hσ ↦ ⟨(seqv.map_mem_iff σ).mpr hσ.1, by simp [hσ.2.1],
            Finset.mem_map_of_mem _ hσ.2.2⟩,
            fun _ _ _ _ heq ↦ Finset.map_injective eqv.toEmbedding heq, fun τ hτ ↦ ?_⟩
          refine ⟨τ.map eqv.symm.toEmbedding,
            ⟨(seqv.symm.map_mem_iff τ).mpr hτ.1, by simp [hτ.2.1],
              Finset.mem_map.mpr ⟨eqv a₀, hτ.2.2, eqv.symm_apply_apply a₀⟩⟩, ?_⟩
          ext y; simp
        rw [faceDegree_def, faceDegree_def, hbij.ncard_eq]
      refine ⟨Fin (Nat.card ι₀), inferInstance, inferInstance, K_base,
        eqv a₀, eqv b₀, eqv c₀, eqv.injective.ne hab, eqv.injective.ne hac,
        eqv.injective.ne hbc_ne, ⟨{a₀, b₀, c₀}, habc, by ext y; simp⟩,
        by simp, ⟨(realizationHomeomorphOfSimplicialEquiv seqv).symm⟩, by simp [hdeg_eq]⟩
    | succ n ih =>
      obtain ⟨ι, hdec, hfin, K, a, b, c, hab', hac', hbc', habc', hcard_ι, ⟨eh⟩, hdeg⟩ := ih
      let := hdec
      have := hfin
      have hbc_edge : ({b, c} : Finset ι) ∈ K :=
        (K.isRelLowerSet_faces habc').2 (by intro x hx; simp_all) ⟨b, by simp⟩
      let K' := stellarEdgeSubdivideStep K hbc' hbc_edge
      obtain ⟨eh_step⟩ := realizationHomeomorph_stellarEdgeSubdivideStep K hbc' hbc_edge
      have hdeg' : faceDegree K a + 1 ≤ faceDegree K' (some a) :=
        faceDegree_stellarEdgeSubdivideStep K hab' hac' hbc' habc' hbc_edge
      have htri' : ({some a, some b, none} : Finset (Option ι)) ∈ K' :=
        stellarEdgeSubdivideStep_mem_triangle hab' hac' hbc' habc' hbc_edge
      have hcard' : Nat.card (Option ι) = Nat.card ι₀ + (n + 1) := by
        let := Fintype.ofFinite ι
        rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card, hcard_ι]
        ring
      refine ⟨Option ι, inferInstance, inferInstance, K', some a, some b, none,
        by simp [hab'], by simp, by simp, htri', hcard', ⟨eh_step.trans eh⟩, by omega⟩
  intro n
  obtain ⟨ι, _, hfin, K, a, _, _, _, _, _, _, hcard_ι, ⟨eh⟩, hdeg⟩ := step_all n
  have := hfin
  let := Fintype.ofFinite ι
  let eqv : ι ≃ Fin (Nat.card ι₀ + n) :=
    (Fintype.equivFin ι).trans (finCongr (by rw [← Nat.card_eq_fintype_card, hcard_ι]))
  let K_fin : AbstractSimplicialComplex (Fin (Nat.card ι₀ + n)) := relabelComplex K eqv
  let seqv := relabelComplexEquiv K eqv
  have hchi_eq : cyclicChromaticNumber K_fin = cyclicChromaticNumber K :=
    cyclicChromaticNumber_eq_of_simplicialEquiv seqv.symm
  refine ⟨K_fin, ⟨(realizationHomeomorphOfSimplicialEquiv seqv).symm.trans eh⟩, ?_⟩
  rw [hchi_eq]
  exact hdeg.trans (faceDegree_le_cyclicChromaticNumber K a)

end StellarEdgeSubdivision

end Papers.arxiv_2608_06863
