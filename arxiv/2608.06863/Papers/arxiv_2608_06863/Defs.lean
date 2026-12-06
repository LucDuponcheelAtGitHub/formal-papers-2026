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

public import PaperLib.AlgebraicTopology.SimplicialComplex.SurfaceTriangulation.Orientability
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Map
public import Mathlib.Topology.UnitInterval

/-!
# Definitions and Basic Properties for Cyclic Colorations of Surface Triangulations

Core definitions and elementary properties from Sections 2–4 of John M. Campbell,
*On two conjectures on triangulations of 2-manifolds* (`arXiv:2608.06863`):
triangular faces, cyclic face colorations, the cyclic chromatic number $\xi(T)$, vertex
face-degrees $d(v)$, the high-degree vertex set $H(T)$, the Euler-characteristic bound constants
$K_M$ and $C(M)$, topological triangulations of closed $2$-manifolds, the Klein bottle quotient
$[0, 1]^2 / {\sim}$, and the minimal vertex count $V_{\min}(K)$.

## Main declarations

- `Papers.arxiv_2608_06863.Face2`: subtype of $2$-simplices (triangular faces) of an abstract
  simplicial complex.
- `Papers.arxiv_2608_06863.IsCyclicColoration`: predicate that faces incident to each vertex
  receive pairwise distinct colors.
- `Papers.arxiv_2608_06863.cyclicChromaticNumber`: minimum number of colors $\xi(T)$ in a cyclic
  coloration of $T$.
- `Papers.arxiv_2608_06863.faceDegree`: number $d(v)$ of triangular faces incident to $v$.
- `Papers.arxiv_2608_06863.highDegreeVertices`: set $H(T)$ of vertices with $3 d(v) > |V(T)|$.
- `Papers.arxiv_2608_06863.campbellKappa`, `Papers.arxiv_2608_06863.campbellConstant`:
  constants $K_M = 18(1 + |\chi|)$ and $C(M) = K_M^2 + 3 K_M$.
- `Papers.arxiv_2608_06863.IsTriangulationOf`: finite simplicial complex whose geometric
  realization is homeomorphic to a target topological space $M$.
- `Papers.arxiv_2608_06863.kleinSquareRel`, `Papers.arxiv_2608_06863.KleinBottleQuotient`,
  `Papers.arxiv_2608_06863.IsKleinBottleTriangulation`,
  `Papers.arxiv_2608_06863.kleinBottleMinVertices`: the Klein bottle square-quotient model
  $[0, 1]^2 / {\sim}$, topological Klein bottle triangulations, and their minimum vertex count
  $V_{\min}(K)$, together with the combinatorial counterpart
  `Papers.arxiv_2608_06863.IsCombinatorialKleinBottleTriangulation`.

## Source correspondence

- Section 2 (`TriangulationsV274.tex` lines 114–190): `Face2`, `faceDegree`,
  `IsTriangulationOf`, and simplicial surface triangulation primitives.
- Section 3 (`TriangulationsV274.tex` lines 196–255): `IsCyclicColoration`,
  `cyclicChromaticNumber`, `faceDegree_le_natCard_sub_one` (`crudedv`),
  `sum_faceDegree_eq_three_mul_faceCount_two` (`fromhandshake`), `highDegreeVertices`
  (`defineHT`), `campbellKappa` (`defineKM`), `campbellConstant` (`defineCM`).
- Section 4 (`TriangulationsV274.tex` lines 386–450):
  `kleinSquareRel`, `KleinBottleQuotient`, `IsKleinBottleTriangulation`,
  `kleinBottleMinVertices`, and `IsCombinatorialKleinBottleTriangulation`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_06863

open AbstractSimplicialComplex PreAbstractSimplicialComplex

/-! ### 1. Triangular faces, cyclic colorations, and cyclic chromatic number -/

section CyclicColoring

variable {ι κ : Type*}

/-- The subtype of triangular faces ($2$-simplices) of an abstract simplicial complex `K`. -/
@[nolint defsWithUnderscore]
abbrev Face2 (K : AbstractSimplicialComplex ι) : Type _ :=
  {σ : Finset ι // σ ∈ K ∧ σ.card = 3}

/-- The cardinality of `Face2 K` equals `K.faceCount 2`. -/
theorem natCard_face2_eq_faceCount (K : AbstractSimplicialComplex ι) :
    Nat.card (Face2 K) = K.faceCount 2 := by
  rw [AbstractSimplicialComplex.faceCount_def, PreAbstractSimplicialComplex.faceCount_def,
    Set.ncard_ofPred]
  rfl

/-- A face coloring `c : Face2 K → α` is a *cyclic coloration* if for every vertex `v`, the
triangular faces incident to `v` have pairwise distinct colors. -/
@[nolint defsWithUnderscore]
def IsCyclicColoration (K : AbstractSimplicialComplex ι) {α : Type*} (c : Face2 K → α) : Prop :=
  ∀ (v : ι) (σ₁ σ₂ : Face2 K), v ∈ σ₁.1 → v ∈ σ₂.1 → c σ₁ = c σ₂ → σ₁ = σ₂

/-- Definitional unfolding of `IsCyclicColoration`. -/
theorem isCyclicColoration_def (K : AbstractSimplicialComplex ι) {α : Type*} (c : Face2 K → α) :
    IsCyclicColoration K c ↔
      ∀ (v : ι) (σ₁ σ₂ : Face2 K), v ∈ σ₁.1 → v ∈ σ₂.1 → c σ₁ = c σ₂ → σ₁ = σ₂ :=
  Iff.rfl

/-- Characterization of `IsCyclicColoration`. -/
theorem isCyclicColoration_iff (K : AbstractSimplicialComplex ι) {α : Type*} (c : Face2 K → α) :
    IsCyclicColoration K c ↔
      ∀ (v : ι) (σ₁ σ₂ : Face2 K), v ∈ σ₁.1 → v ∈ σ₂.1 → c σ₁ = c σ₂ → σ₁ = σ₂ :=
  Iff.rfl

/-- A face coloring is cyclic if and only if distinct faces with the same color are
vertex-disjoint. -/
theorem isCyclicColoration_iff_disjoint (K : AbstractSimplicialComplex ι) {α : Type*}
    (c : Face2 K → α) :
    IsCyclicColoration K c ↔
      ∀ (σ₁ σ₂ : Face2 K), σ₁ ≠ σ₂ → c σ₁ = c σ₂ → Disjoint σ₁.1 σ₂.1 := by
  refine ⟨fun hc σ₁ σ₂ hne hcol ↦ Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦
    hne (hc v σ₁ σ₂ hv₁ hv₂ hcol), fun hd v σ₁ σ₂ hv₁ hv₂ hcol ↦ by
    by_contra hne
    exact Finset.disjoint_left.mp (hd σ₁ σ₂ hne hcol) hv₁ hv₂⟩

/-- Post-composing a cyclic coloration with an injective map yields a cyclic coloration. -/
theorem IsCyclicColoration.comp_injective {K : AbstractSimplicialComplex ι} {α β : Type*}
    {c : Face2 K → α} (hc : IsCyclicColoration K c) {f : α → β} (hf : Function.Injective f) :
    IsCyclicColoration K (f ∘ c) :=
  fun v σ₁ σ₂ hv₁ hv₂ hcol ↦ hc v σ₁ σ₂ hv₁ hv₂ (hf hcol)

/-- Transporting a cyclic coloration backward along a simplicial equivalence. -/
theorem IsCyclicColoration.of_simplicialEquiv {K : AbstractSimplicialComplex ι}
    {L : AbstractSimplicialComplex κ}
    (e : K.toPreAbstractSimplicialComplex.SimplicialEquiv L.toPreAbstractSimplicialComplex)
    {α : Type*} {c : Face2 L → α} (hc : IsCyclicColoration L c) :
    IsCyclicColoration K (fun σ : Face2 K ↦
      c ⟨σ.1.map e.toEquiv.toEmbedding,
        ⟨(e.map_mem_iff σ.1).mpr σ.2.1, by simp [σ.2.2]⟩⟩) := by
  intro v σ₁ σ₂ hv₁ hv₂ hcol
  have hv₁' : e v ∈ σ₁.1.map e.toEquiv.toEmbedding := Finset.mem_map_of_mem _ hv₁
  have hv₂' : e v ∈ σ₂.1.map e.toEquiv.toEmbedding := Finset.mem_map_of_mem _ hv₂
  have heq := congrArg Subtype.val (hc (e v) _ _ hv₁' hv₂' hcol)
  exact Subtype.ext (Finset.map_injective e.toEquiv.toEmbedding heq)

/-- The cyclic chromatic number $\xi(T)$ of an abstract simplicial complex `K`: the minimum number
of colors sufficient for `K` to admit a cyclic coloration. -/
@[expose, nolint defsWithUnderscore]
noncomputable def cyclicChromaticNumber (K : AbstractSimplicialComplex ι) : ℕ :=
  sInf {k : ℕ | ∃ c : Face2 K → Fin k, IsCyclicColoration K c}

/-- Definitional unfolding of `cyclicChromaticNumber`. -/
theorem cyclicChromaticNumber_def (K : AbstractSimplicialComplex ι) :
    cyclicChromaticNumber K = sInf {k : ℕ | ∃ c : Face2 K → Fin k, IsCyclicColoration K c} :=
  rfl

/-- Every finite complex admits a cyclic coloration with `Nat.card (Face2 K)` colors. -/
theorem exists_isCyclicColoration_fin_natCard [Finite ι] (K : AbstractSimplicialComplex ι) :
    ∃ c : Face2 K → Fin (Nat.card (Face2 K)), IsCyclicColoration K c := by
  classical
  let _ := Fintype.ofFinite (Face2 K)
  let e : Face2 K ≃ Fin (Nat.card (Face2 K)) :=
    (Fintype.equivFin (Face2 K)).trans (finCongr (Nat.card_eq_fintype_card.symm))
  exact ⟨e, fun _ _ _ _ _ hcol ↦ e.injective hcol⟩

/-- For a complex on a finite vertex type, `cyclicChromaticNumber K ≤ k` if and only if `K` admits
a cyclic coloration with `k` colors. -/
theorem cyclicChromaticNumber_le_iff [Finite ι] (K : AbstractSimplicialComplex ι) (k : ℕ) :
    cyclicChromaticNumber K ≤ k ↔ ∃ c : Face2 K → Fin k, IsCyclicColoration K c := by
  refine ⟨fun hle ↦ ?_, fun hex ↦ Nat.sInf_le hex⟩
  obtain ⟨c₀, hc₀⟩ := exists_isCyclicColoration_fin_natCard K
  have hne : {m : ℕ | ∃ c : Face2 K → Fin m, IsCyclicColoration K c}.Nonempty :=
    ⟨Nat.card (Face2 K), c₀, hc₀⟩
  obtain ⟨c, hc⟩ := Nat.sInf_mem hne
  exact ⟨Fin.castLE hle ∘ c, hc.comp_injective (Fin.castLE_injective hle)⟩

/-- For a complex on a finite vertex type, `k ≤ cyclicChromaticNumber K` if and only if no cyclic
coloration uses strictly fewer than `k` colors. -/
theorem le_cyclicChromaticNumber_iff [Finite ι] (K : AbstractSimplicialComplex ι) (k : ℕ) :
    k ≤ cyclicChromaticNumber K ↔ ∀ m < k, ¬ ∃ c : Face2 K → Fin m, IsCyclicColoration K c := by
  refine ⟨fun hk m hm hex ↦ ?_, fun hno ↦ ?_⟩
  · have := (cyclicChromaticNumber_le_iff K m).mpr hex
    omega
  · by_contra hlt
    push Not at hlt
    exact hno (cyclicChromaticNumber K) hlt ((cyclicChromaticNumber_le_iff K _).mp le_rfl)

/-- A cyclic coloration with an arbitrary finite color type `α` bounds `cyclicChromaticNumber K` by
`Nat.card α`. -/
theorem cyclicChromaticNumber_le_natCard_of_isCyclicColoration [Finite ι]
    {K : AbstractSimplicialComplex ι} {α : Type*} [Finite α] {c : Face2 K → α}
    (hc : IsCyclicColoration K c) :
    cyclicChromaticNumber K ≤ Nat.card α := by
  classical
  let _ := Fintype.ofFinite α
  let e : α ≃ Fin (Nat.card α) :=
    (Fintype.equivFin α).trans (finCongr Nat.card_eq_fintype_card.symm)
  exact (cyclicChromaticNumber_le_iff K (Nat.card α)).mpr ⟨e ∘ c, hc.comp_injective e.injective⟩

/-- Simplicially equivalent finite complexes have equal cyclic chromatic numbers. -/
theorem cyclicChromaticNumber_eq_of_simplicialEquiv [Finite ι] [Finite κ]
    {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}
    (e : K.toPreAbstractSimplicialComplex.SimplicialEquiv L.toPreAbstractSimplicialComplex) :
    cyclicChromaticNumber K = cyclicChromaticNumber L := by
  apply le_antisymm
  · obtain ⟨c, hc⟩ := (cyclicChromaticNumber_le_iff L _).mp le_rfl
    exact (cyclicChromaticNumber_le_iff K _).mpr ⟨_, hc.of_simplicialEquiv e⟩
  · obtain ⟨c, hc⟩ := (cyclicChromaticNumber_le_iff K _).mp le_rfl
    exact (cyclicChromaticNumber_le_iff L _).mpr ⟨_, hc.of_simplicialEquiv e.symm⟩

end CyclicColoring

/-! ### 2. Vertex face-degrees, link cycles, and Euler-characteristic constants -/

section FaceDegree

variable {ι : Type*}

/-- The number $d(v)$ of triangular faces of `K` incident with vertex `v`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def faceDegree (K : AbstractSimplicialComplex ι) (v : ι) : ℕ :=
  Set.ncard {σ : Finset ι | σ ∈ K ∧ σ.card = 3 ∧ v ∈ σ}

/-- Definitional unfolding of `faceDegree`. -/
theorem faceDegree_def (K : AbstractSimplicialComplex ι) (v : ι) :
    faceDegree K v = Set.ncard {σ : Finset ι | σ ∈ K ∧ σ.card = 3 ∧ v ∈ σ} :=
  rfl

/-- On a finite vertex type, `faceDegree K v` equals the cardinality of the subtype of triangular
faces containing `v`. -/
theorem faceDegree_eq_natCard_face2 [Finite ι] (K : AbstractSimplicialComplex ι) (v : ι) :
    faceDegree K v = Nat.card {σ : Face2 K // v ∈ σ.1} := by
  classical
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite (Face2 K)
  have heq : {σ : Finset ι | σ ∈ K ∧ σ.card = 3 ∧ v ∈ σ} =
      ↑((Finset.univ.filter fun σ : Face2 K ↦ v ∈ σ.1).image Subtype.val) := by
    ext σ
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨σ, h1, h2⟩, h3, rfl⟩,
      fun ⟨⟨τ, h1, h2⟩, h3, h4⟩ ↦ h4 ▸ ⟨h1, h2, h3⟩⟩
  rw [faceDegree_def, heq, Set.ncard_coe_finset,
    Finset.card_image_of_injective _ Subtype.val_injective, Nat.card_eq_fintype_card,
    Fintype.card_subtype]

/-- Every cyclic coloration uses at least `faceDegree K v` colors for each vertex `v`. -/
theorem faceDegree_le_cyclicChromaticNumber [Finite ι] (K : AbstractSimplicialComplex ι) (v : ι) :
    faceDegree K v ≤ cyclicChromaticNumber K := by
  classical
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite (Face2 K)
  obtain ⟨c, hc⟩ := (cyclicChromaticNumber_le_iff K (cyclicChromaticNumber K)).mp le_rfl
  rw [faceDegree_eq_natCard_face2, Nat.card_eq_fintype_card,
    ← Fintype.card_fin (cyclicChromaticNumber K)]
  exact Fintype.card_le_of_injective (fun σ : {σ : Face2 K // v ∈ σ.1} ↦ c σ.1)
    fun σ₁ σ₂ hcol ↦ Subtype.ext (hc v σ₁.1 σ₂.1 σ₁.2 σ₂.2 hcol)

/-- Vertex-face incidence double counting: $\sum_{v} d(v) = 3 f_2(K)$. -/
theorem sum_faceDegree_eq_three_mul_faceCount_two [Fintype ι] (K : AbstractSimplicialComplex ι) :
    ∑ v : ι, faceDegree K v = 3 * K.faceCount 2 := by
  classical
  let _ := Fintype.ofFinite (Face2 K)
  have hdeg : ∀ v : ι, faceDegree K v =
      ∑ σ : Face2 K, if v ∈ σ.1 then 1 else 0 := fun v ↦ by
    rw [faceDegree_eq_natCard_face2, Nat.card_eq_fintype_card, Fintype.card_subtype,
      Finset.card_filter]
  simp_rw [hdeg]
  rw [Finset.sum_comm]
  have hface : ∀ σ : Face2 K, (∑ v : ι, if v ∈ σ.1 then (1 : ℕ) else 0) = 3 := fun σ ↦ by
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, σ.2.2]
  simp_rw [hface, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← Nat.card_eq_fintype_card, natCard_face2_eq_faceCount, Nat.mul_comm]

/-- On a closed surface triangulation, the number of faces incident to `v` equals the number of
edges of `K.vertexLink v`. -/
theorem faceDegree_eq_vertexLink_faceCount_one {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) (v : ι) :
    faceDegree K v = (K.vertexLink v).faceCount 1 := by
  classical
  have _ : Finite ι := hK.isSurfaceTriangulation.finite
  have hbij : Set.BijOn (fun e : Finset ι ↦ insert v e)
      {e : Finset ι | e ∈ K.vertexLink v ∧ e.card = 2}
      {σ : Finset ι | σ ∈ K ∧ σ.card = 3 ∧ v ∈ σ} := by
    refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ heq ↦ ?_, fun σ hσ ↦ ?_⟩
    · obtain ⟨hmem, hcard⟩ := he
      obtain ⟨_, hv, hins⟩ := mem_vertexLink_iff.mp hmem
      exact ⟨hins, by rw [Finset.card_insert_of_notMem hv, hcard], Finset.mem_insert_self v e⟩
    · obtain ⟨_, hv₁, _⟩ := mem_vertexLink_iff.mp he₁.1
      obtain ⟨_, hv₂, _⟩ := mem_vertexLink_iff.mp he₂.1
      dsimp only at heq
      calc
        e₁ = (insert v e₁).erase v := (Finset.erase_insert hv₁).symm
        _ = (insert v e₂).erase v := by rw [heq]
        _ = e₂ := Finset.erase_insert hv₂
    · obtain ⟨hσK, hσcard, hvσ⟩ := hσ
      refine ⟨σ.erase v, ⟨mem_vertexLink_iff.mpr ⟨?_, Finset.notMem_erase v σ, ?_⟩, ?_⟩,
        Finset.insert_erase hvσ⟩
      · exact Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hvσ, hσcard]; omega)
      · rwa [Finset.insert_erase hvσ]
      · rw [Finset.card_erase_of_mem hvσ, hσcard]
  rw [faceDegree_def, PreAbstractSimplicialComplex.faceCount_def, ← hbij.ncard_eq]

/-- On a closed surface triangulation, `faceDegree K v` equals the number of vertices of
`K.vertexLink v`. -/
theorem faceDegree_eq_ncard_vertexLink_vertices {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) (v : ι) :
    faceDegree K v = (K.vertexLink v).vertices.ncard := by
  classical
  have _ : Finite ι := hK.isSurfaceTriangulation.finite
  let _ := Fintype.ofFinite ι
  let L := K.vertexLink v
  have hcyc : L.IsLinkCycle :=
    isInteriorVertex_iff.mp ((isClosedSurfaceTriangulation_iff.mp hK).2 v)
  let Vfin : Finset ι := Finset.univ.filter (· ∈ L.vertices)
  let Efin : Finset (Finset ι) := Finset.univ.filter fun e ↦ e ∈ L ∧ e.card = 2
  have hdouble : 2 * Efin.card = ∑ u ∈ Vfin, (Vfin.filter fun w ↦ L.oneSkeleton.Adj u w).card := by
    have hlhs : 2 * Efin.card = ∑ e ∈ Efin, (Vfin.filter fun u ↦ u ∈ e).card := by
      have hterm : ∀ e ∈ Efin, (Vfin.filter fun u ↦ u ∈ e).card = 2 := fun e he ↦ by
        obtain ⟨heL, hecard⟩ := (Finset.mem_filter.mp he).2
        have hsub : Vfin.filter (fun u ↦ u ∈ e) = e := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Vfin]
          exact ⟨And.right, fun hue ↦ ⟨mem_vertices_of_mem heL hue, hue⟩⟩
        rw [hsub, hecard]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
    have hrhs : (∑ e ∈ Efin, (Vfin.filter fun u ↦ u ∈ e).card) =
        ∑ u ∈ Vfin, (Vfin.filter fun w ↦ L.oneSkeleton.Adj u w).card := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [← Finset.card_filter, ← Finset.card_filter]
      refine (Finset.card_bij (fun w _ ↦ ({u, w} : Finset ι)) (fun w hw ↦ ?_)
        (fun w₁ hw₁ w₂ hw₂ heq ↦ ?_) (fun e he ↦ ?_)).symm
      · obtain ⟨_, hadj⟩ := Finset.mem_filter.mp hw
        obtain ⟨huw, hpair⟩ := oneSkeleton_adj.mp hadj
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpair, Finset.card_pair huw⟩, by simp⟩
      · obtain ⟨_, hadj₁⟩ := Finset.mem_filter.mp hw₁
        obtain ⟨_, hadj₂⟩ := Finset.mem_filter.mp hw₂
        have hw₁_mem : w₁ ∈ ({u, w₂} : Finset ι) := heq ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw₁_mem
        exact hw₁_mem.resolve_left (oneSkeleton_adj.mp hadj₁).1.symm
      · obtain ⟨heE, hue⟩ := Finset.mem_filter.mp he
        obtain ⟨heL, hecard⟩ := (Finset.mem_filter.mp heE).2
        obtain ⟨w, hw_mem⟩ := Finset.card_eq_one.mp
          (by rw [Finset.card_erase_of_mem hue, hecard] : (e.erase u).card = 1)
        have hwu : w ≠ u := Finset.ne_of_mem_erase (hw_mem ▸ Finset.mem_singleton_self w)
        have he_pair : e = {u, w} := by
          rw [← Finset.insert_erase hue, hw_mem, Finset.insert_eq]
        have hadj : L.oneSkeleton.Adj u w := oneSkeleton_adj.mpr ⟨hwu.symm, he_pair ▸ heL⟩
        have hwV : w ∈ Vfin := Finset.mem_filter.mpr
          ⟨Finset.mem_univ w, mem_vertices_of_oneSkeleton_adj hadj⟩
        exact ⟨w, Finset.mem_filter.mpr ⟨hwV, hadj⟩, he_pair.symm⟩
    exact hlhs.trans hrhs
  have hdeg2 : ∀ u ∈ Vfin, (Vfin.filter fun w ↦ L.oneSkeleton.Adj u w).card = 2 := fun u hu ↦ by
    have huV : u ∈ L.vertices := (Finset.mem_filter.mp hu).2
    have hset : ↑(Vfin.filter fun w ↦ L.oneSkeleton.Adj u w) =
        {w : ι | L.oneSkeleton.Adj u w} := by
      ext w
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
        Vfin]
      exact ⟨And.right, fun hadj ↦ ⟨mem_vertices_of_oneSkeleton_adj hadj, hadj⟩⟩
    rw [← Set.ncard_coe_finset, hset]
    exact (PreAbstractSimplicialComplex.isLinkCycle_iff.mp hcyc).2.2.2.2 u huV
  rw [Finset.sum_congr rfl hdeg2, Finset.sum_const, smul_eq_mul, mul_comm] at hdouble
  have hE_eq_V : Efin.card = Vfin.card := by omega
  have hL1 : L.faceCount 1 = Efin.card := by
    rw [PreAbstractSimplicialComplex.faceCount_def, ← Set.ncard_coe_finset]
    congr 1
    ext e
    simp [Efin]
  have hV_eq : L.vertices.ncard = Vfin.card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext u
    simp [Vfin]
  rw [faceDegree_eq_vertexLink_faceCount_one hK v, hL1, hV_eq, hE_eq_V]

/-- In a closed surface triangulation, every vertex is incident to at least $3$ faces. -/
theorem three_le_faceDegree {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) (v : ι) :
    3 ≤ faceDegree K v := by
  rw [faceDegree_eq_ncard_vertexLink_vertices hK v]
  exact (isInteriorVertex_iff.mp
    ((isClosedSurfaceTriangulation_iff.mp hK).2 v)).three_le_ncard_vertices

/-- Crude upper bound (Eq. (7)): in a closed surface triangulation,
$d(v) \le |V(T)| - 1$ for every vertex $v$. -/
theorem faceDegree_le_natCard_sub_one {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) (v : ι) :
    faceDegree K v ≤ Nat.card ι - 1 := by
  have _ : Finite ι := hK.isSurfaceTriangulation.finite
  rw [faceDegree_eq_ncard_vertexLink_vertices hK v]
  have hsub : (K.vertexLink v).vertices ⊆ Set.univ \ {v} := fun u hu ↦
    ⟨Set.mem_univ u, fun hvu ↦ by
      have hadj := mem_vertices_vertexLink_iff.mp hu
      rw [hvu] at hadj
      exact K.oneSkeleton.loopless.irrefl v hadj⟩
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rwa [Set.ncard_sdiff_singleton_of_mem (Set.mem_univ v), Set.ncard_univ] at hle

/-- Every edge `{u, v}` in a closed surface triangulation is contained in precisely $2$
triangular faces. -/
theorem ncard_faces_containing_pair_of_mem [DecidableEq ι] {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) {u v : ι} (huv : u ≠ v)
    (hedge : ({u, v} : Finset ι) ∈ K) :
    {σ : Face2 K | ({u, v} : Finset ι) ⊆ σ.1}.ncard = 2 := by
  have hbij : Set.BijOn Subtype.val {σ : Face2 K | ({u, v} : Finset ι) ⊆ σ.1}
      (K.toPreAbstractSimplicialComplex.incidentFacets 2 {u, v}) := by
    refine ⟨fun σ hsub ↦ PreAbstractSimplicialComplex.mem_incidentFacets_iff.mpr
      ⟨σ.2.1, hsub, σ.2.2⟩, fun _ _ _ _ h ↦ Subtype.ext h, fun σ hσ ↦ ?_⟩
    obtain ⟨hσK, hsub, hcard⟩ := PreAbstractSimplicialComplex.mem_incidentFacets_iff.mp hσ
    exact ⟨⟨σ, hσK, hcard⟩, hsub, rfl⟩
  rw [hbij.ncard_eq]
  have hinc2 : (K.toPreAbstractSimplicialComplex.incidentFacets 2 {u, v}).encard = 2 := by
    rw [← encard_neighbors_vertexLink_eq_incidentFacets huv]
    exact (isInteriorVertex_iff.mp
      ((isClosedSurfaceTriangulation_iff.mp hK).2 u)).encard_neighbors_eq_two
      (mem_vertices_vertexLink_iff.mpr
        (AbstractSimplicialComplex.oneSkeleton_adj.mpr ⟨huv, hedge⟩))
  simpa [Set.ncard_def] using congrArg ENat.toNat hinc2

/-- A non-edge `{u, v}` in a closed surface triangulation is contained in $0$ triangular faces. -/
theorem ncard_faces_containing_pair_of_notMem [DecidableEq ι] {K : AbstractSimplicialComplex ι}
    {u v : ι} (hedge : ({u, v} : Finset ι) ∉ K) :
    {σ : Face2 K | ({u, v} : Finset ι) ⊆ σ.1}.ncard = 0 := by
  have hemp : {σ : Face2 K | ({u, v} : Finset ι) ⊆ σ.1} = ∅ :=
    Set.eq_empty_of_forall_notMem fun σ hsub ↦
      hedge ((K.isRelLowerSet_faces σ.2.1).2 hsub (Finset.insert_nonempty u {v}))
  rw [hemp, Set.ncard_empty]

/-- Any pair of distinct vertices in a closed surface triangulation is contained in at most $2$
triangular faces. -/
theorem ncard_faces_containing_pair_le_two [DecidableEq ι] {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) {u v : ι} (huv : u ≠ v) :
    {σ : Face2 K | ({u, v} : Finset ι) ⊆ σ.1}.ncard ≤ 2 := by
  by_cases hedge : ({u, v} : Finset ι) ∈ K
  · rw [ncard_faces_containing_pair_of_mem hK huv hedge]
  · rw [ncard_faces_containing_pair_of_notMem hedge]
    exact Nat.zero_le 2

/-- The set $H(T) := \{v \in V(T) : d(v) > |V(T)| / 3\}$ (Eq. (11)) of high-degree
vertices of `K`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def highDegreeVertices (K : AbstractSimplicialComplex ι) : Set ι :=
  {v : ι | Nat.card ι < 3 * faceDegree K v}

/-- Definitional unfolding of `highDegreeVertices`. -/
theorem highDegreeVertices_def (K : AbstractSimplicialComplex ι) :
    highDegreeVertices K = {v : ι | Nat.card ι < 3 * faceDegree K v} :=
  rfl

/-- Membership characterization for `highDegreeVertices`. -/
@[simp, grind =]
theorem mem_highDegreeVertices_iff {K : AbstractSimplicialComplex ι} {v : ι} :
    v ∈ highDegreeVertices K ↔ Nat.card ι < 3 * faceDegree K v :=
  Iff.rfl

/-- The Euler-characteristic parameter $K_M := 18(1 + |\chi|)$ (Eq. (5)). -/
@[expose, nolint defsWithUnderscore] def campbellKappa (chi : ℤ) : ℕ :=
  18 * (1 + chi.natAbs)

/-- Definitional unfolding of `campbellKappa`. -/
theorem campbellKappa_def (chi : ℤ) :
    campbellKappa chi = 18 * (1 + chi.natAbs) :=
  rfl

/-- The explicit additive constant $C(M) := K_M^2 + 3 K_M$ (Eq. (6)) in Campbell's
proof of Chen and Lawrencenko's second conjecture. -/
@[expose, nolint defsWithUnderscore] def campbellConstant (chi : ℤ) : ℕ :=
  (campbellKappa chi) ^ 2 + 3 * campbellKappa chi

/-- Definitional unfolding of `campbellConstant`. -/
theorem campbellConstant_def (chi : ℤ) :
    campbellConstant chi = (campbellKappa chi) ^ 2 + 3 * campbellKappa chi :=
  rfl

end FaceDegree

/-! ### 3. Topological triangulations, Klein bottle quotient, and minimal vertex count -/

section KleinBottle

variable {ι κ : Type*}

/-- A finite simplicial complex `K` is a *triangulation* of a topological space `M` if `ι` is
finite and the geometric realization `|K|` is homeomorphic to `M` (`TriangulationsV274.tex`
lines 180–185). -/
@[nolint defsWithUnderscore]
def IsTriangulationOf (M : Type*) [TopologicalSpace M] (K : AbstractSimplicialComplex ι) : Prop :=
  Finite ι ∧ Nonempty (AbstractSimplicialComplex.Realization K ≃ₜ M)

/-- Definitional unfolding of `IsTriangulationOf`. -/
theorem isTriangulationOf_def (M : Type*) [TopologicalSpace M]
    (K : AbstractSimplicialComplex ι) :
    IsTriangulationOf M K ↔ Finite ι ∧ Nonempty (AbstractSimplicialComplex.Realization K ≃ₜ M) :=
  Iff.rfl

/-- Characterization of `IsTriangulationOf`. -/
theorem isTriangulationOf_iff {M : Type*} [TopologicalSpace M]
    {K : AbstractSimplicialComplex ι} :
    IsTriangulationOf M K ↔ Finite ι ∧ Nonempty (AbstractSimplicialComplex.Realization K ≃ₜ M) :=
  Iff.rfl

/-- Simplicially equivalent complexes have homeomorphic geometric realizations. -/
@[nolint defsWithUnderscore]
noncomputable def realizationHomeomorphOfSimplicialEquiv
    {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}
    (e : K.toPreAbstractSimplicialComplex.SimplicialEquiv L.toPreAbstractSimplicialComplex) :
    AbstractSimplicialComplex.Realization K ≃ₜ AbstractSimplicialComplex.Realization L := by
  classical
  let f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex :=
    { toFun := e.toEquiv
      map_face' := by intro σ hσ; exact (e.image_mem_iff σ).mpr hσ }
  let g : PreAbstractSimplicialComplex.SimplicialMap
      L.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex :=
    { toFun := e.toEquiv.symm
      map_face' := by intro σ hσ; exact (e.symm.image_mem_iff σ).mpr hσ }
  exact f.realizationHomeomorph g
    (DFunLike.ext _ _ fun v ↦ by
      rw [PreAbstractSimplicialComplex.SimplicialMap.comp_apply,
        PreAbstractSimplicialComplex.SimplicialMap.id_apply]
      exact e.toEquiv.symm_apply_apply v)
    (DFunLike.ext _ _ fun v ↦ by
      rw [PreAbstractSimplicialComplex.SimplicialMap.comp_apply,
        PreAbstractSimplicialComplex.SimplicialMap.id_apply]
      exact e.toEquiv.apply_symm_apply v)

/-- `IsTriangulationOf M` is invariant under simplicial equivalence. -/
theorem isTriangulationOf_iff_of_simplicialEquiv {M : Type*} [TopologicalSpace M]
    {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}
    (e : K.toPreAbstractSimplicialComplex.SimplicialEquiv L.toPreAbstractSimplicialComplex) :
    IsTriangulationOf M L ↔ IsTriangulationOf M K := by
  rw [isTriangulationOf_iff, isTriangulationOf_iff]
  have hfin : Finite κ ↔ Finite ι := ⟨fun _ ↦ Finite.of_equiv κ e.toEquiv.symm,
    fun _ ↦ Finite.of_equiv ι e.toEquiv⟩
  have hreal : Nonempty (AbstractSimplicialComplex.Realization L ≃ₜ M) ↔
      Nonempty (AbstractSimplicialComplex.Realization K ≃ₜ M) := by
    let he := realizationHomeomorphOfSimplicialEquiv e
    exact ⟨fun ⟨h⟩ ↦ ⟨he.trans h⟩, fun ⟨h⟩ ↦ ⟨he.symm.trans h⟩⟩
  exact and_congr hfin hreal

open unitInterval

/-- The Klein bottle side-pairing relation on $[0, 1]^2$ (`TriangulationsV274.tex` line 428):
$(x, 0) \sim (x, 1)$ and $(0, y) \sim (1, 1 - y)$. -/
inductive kleinSquareRel : (I × I) → (I × I) → Prop
  | topBot (x : I) : kleinSquareRel (x, 0) (x, 1)
  | leftRight (y : I) : kleinSquareRel (0, y) (1, unitInterval.symm y)

/-- The topological Klein bottle $[0, 1]^2 / {\sim}$ endowed with the quotient topology. -/
@[nolint defsWithUnderscore]
abbrev KleinBottleQuotient : Type :=
  Quot kleinSquareRel

/-- A combinatorial Klein bottle triangulation: a closed, non-orientable surface triangulation
with Euler characteristic $\chi(K) = 0$. -/
@[nolint defsWithUnderscore]
def IsCombinatorialKleinBottleTriangulation (K : AbstractSimplicialComplex ι) : Prop :=
  K.IsClosedSurfaceTriangulation ∧ ¬ K.IsCombinatoriallyOrientable ∧ K.eulerChar = 0

/-- Definitional unfolding of `IsCombinatorialKleinBottleTriangulation`. -/
theorem isCombinatorialKleinBottleTriangulation_def (K : AbstractSimplicialComplex ι) :
    IsCombinatorialKleinBottleTriangulation K ↔
      K.IsClosedSurfaceTriangulation ∧ ¬ K.IsCombinatoriallyOrientable ∧ K.eulerChar = 0 :=
  Iff.rfl

/-- Characterization of `IsCombinatorialKleinBottleTriangulation`. -/
theorem isCombinatorialKleinBottleTriangulation_iff {K : AbstractSimplicialComplex ι} :
    IsCombinatorialKleinBottleTriangulation K ↔
      K.IsClosedSurfaceTriangulation ∧ ¬ K.IsCombinatoriallyOrientable ∧ K.eulerChar = 0 :=
  Iff.rfl

/-- `IsCombinatorialKleinBottleTriangulation` is invariant under simplicial equivalence. -/
theorem isCombinatorialKleinBottleTriangulation_iff_of_simplicialEquiv
    {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}
    (e : K.toPreAbstractSimplicialComplex.SimplicialEquiv L.toPreAbstractSimplicialComplex) :
    IsCombinatorialKleinBottleTriangulation L ↔ IsCombinatorialKleinBottleTriangulation K := by
  rw [isCombinatorialKleinBottleTriangulation_iff, isCombinatorialKleinBottleTriangulation_iff,
    isClosedSurfaceTriangulation_iff_of_simplicialEquiv e,
    isCombinatoriallyOrientable_iff_of_simplicialEquiv e, eulerChar_eq_of_simplicialEquiv e]

/-- A finite simplicial triangulation of the Klein bottle: a finite simplicial complex whose
geometric realization is homeomorphic to $[0, 1]^2 / {\sim}$ (`TriangulationsV274.tex`
lines 180–185, 446–450). -/
@[nolint defsWithUnderscore]
def IsKleinBottleTriangulation (K : AbstractSimplicialComplex ι) : Prop :=
  IsTriangulationOf KleinBottleQuotient K

/-- Definitional unfolding of `IsKleinBottleTriangulation`. -/
theorem isKleinBottleTriangulation_def (K : AbstractSimplicialComplex ι) :
    IsKleinBottleTriangulation K ↔
      Finite ι ∧ Nonempty (AbstractSimplicialComplex.Realization K ≃ₜ KleinBottleQuotient) :=
  Iff.rfl

/-- Characterization of `IsKleinBottleTriangulation`. -/
theorem isKleinBottleTriangulation_iff {K : AbstractSimplicialComplex ι} :
    IsKleinBottleTriangulation K ↔
      Finite ι ∧ Nonempty (AbstractSimplicialComplex.Realization K ≃ₜ KleinBottleQuotient) :=
  Iff.rfl

/-- `IsKleinBottleTriangulation` is invariant under simplicial equivalence. -/
theorem isKleinBottleTriangulation_iff_of_simplicialEquiv {K : AbstractSimplicialComplex ι}
    {L : AbstractSimplicialComplex κ}
    (e : K.toPreAbstractSimplicialComplex.SimplicialEquiv L.toPreAbstractSimplicialComplex) :
    IsKleinBottleTriangulation L ↔ IsKleinBottleTriangulation K :=
  isTriangulationOf_iff_of_simplicialEquiv e

/-- The minimum number of vertices among all combinatorial Klein bottle triangulations. -/
@[expose, nolint defsWithUnderscore] noncomputable def combinatorialKleinBottleMinVertices : ℕ :=
  sInf {n : ℕ | ∃ (ι : Type) (K : AbstractSimplicialComplex ι),
    IsCombinatorialKleinBottleTriangulation K ∧ Nat.card ι = n}

/-- Definitional unfolding of `combinatorialKleinBottleMinVertices`. -/
theorem combinatorialKleinBottleMinVertices_def :
    combinatorialKleinBottleMinVertices =
      sInf {n : ℕ | ∃ (ι : Type) (K : AbstractSimplicialComplex ι),
        IsCombinatorialKleinBottleTriangulation K ∧ Nat.card ι = n} :=
  rfl

/-- The minimum number of vertices $V_{\min}(K)$ among all finite simplicial triangulations of
the Klein bottle (`TriangulationsV274.tex` lines 96–98, 450, 483). -/
@[expose, nolint defsWithUnderscore] noncomputable def kleinBottleMinVertices : ℕ :=
  sInf {n : ℕ | ∃ (ι : Type) (K : AbstractSimplicialComplex ι),
    IsKleinBottleTriangulation K ∧ Nat.card ι = n}

/-- Definitional unfolding of `kleinBottleMinVertices`. -/
theorem kleinBottleMinVertices_def :
    kleinBottleMinVertices =
      sInf {n : ℕ | ∃ (ι : Type) (K : AbstractSimplicialComplex ι),
        IsKleinBottleTriangulation K ∧ Nat.card ι = n} :=
  rfl

end KleinBottle

end Papers.arxiv_2608_06863
