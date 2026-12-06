module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Axenovich, Patrick Schmitteckert,
   "Non-isomorphic graphs have distinct vertex-Ramsey classes", arXiv:2610.03704,
   https://arxiv.org/abs/2610.03704v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GirthRamseyTheory.InducedVertexRamsey

/-!
# Vertex-Ramsey Classes, Forbidden Induced Classes, and Structural Preliminaries

This module formalizes the basic definitions and shared structural lemmas from
`Vertex-Ramsey-ArXiv-v1.tex` (`arXiv:2610.03704v1`): the `k`-color
vertex-Ramsey class `ℛ^k(H)`, the `k`-color induced vertex-Ramsey class `ℛ_{ind}^k(H)`, the
forbidden induced subgraph class `Forb(H)`, and the Ramsey repetition property, together with finite
graph isomorphism criteria from mutual containment, complement connectivity of disconnected graphs,
and basic separation transfer lemmas.

## Main declarations

- `Papers.arxiv_2610_03704.vertexRamseyClass`,
  `Papers.arxiv_2610_03704.inducedVertexRamseyClass`,
  `Papers.arxiv_2610_03704.finiteVertexRamseyClass`,
  `Papers.arxiv_2610_03704.finiteInducedVertexRamseyClass`,
  `Papers.arxiv_2610_03704.forbClass`: `k`-color vertex-Ramsey, induced vertex-Ramsey, and
  forbidden induced subgraph classes on nonempty (and finite nonempty) simple graphs.
- `Papers.arxiv_2610_03704.HasRamseyRepetitionProperty`: the Ramsey repetition property for
  induced vertex-Ramsey classes under disjoint unions of copies.
- `Papers.arxiv_2610_03704.iso_of_isContained_of_isContained`,
  `Papers.arxiv_2610_03704.iso_of_isIndContained_of_isIndContained`: antisymmetry of subgraph
  and induced-subgraph containment up to isomorphism on finite simple graphs.
- `Papers.arxiv_2610_03704.connected_compl_of_not_connected`: the complement of any disconnected
  nonempty simple graph is connected.

## Source correspondence

- `Vertex-Ramsey-ArXiv-v1.tex` (`arXiv:2610.03704v1`):
  - Section 1 (`Introduction`): `vertexRamseyClass`, `inducedVertexRamseyClass`,
    `finiteVertexRamseyClass`, `finiteInducedVertexRamseyClass`.
  - Section 2: `forbClass`, `HasRamseyRepetitionProperty`.
  - Section 3: `k = 1` reductions, complement connectivity, and finite
    mutual-containment antisymmetry.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_03704

open SimpleGraph

universe u w

section Classes

/-- The `k`-color vertex-Ramsey class `ℛ^k(H)` of nonempty simple graphs in universe `u` for a
target graph `H`: graphs `G` on nonempty vertex sets such that every `k`-coloring of `V(G)` yields
a monochromatic copy of `H`. -/
@[expose, nolint defsWithUnderscore]
def vertexRamseyClass (k : ℕ) {W : Type w} (H : SimpleGraph W) :
    Set (Σ V : Type u, SimpleGraph V) :=
  { G | Nonempty G.1 ∧ G.2.IsVertexRamsey (fun _ : Fin k ↦ H) }

/-- Definitional unfolding of `vertexRamseyClass`. -/
lemma vertexRamseyClass_def (k : ℕ) {W : Type w} (H : SimpleGraph W) :
    vertexRamseyClass.{u, w} k H =
      { G : Σ V : Type u, SimpleGraph V |
        Nonempty G.1 ∧ G.2.IsVertexRamsey (fun _ : Fin k ↦ H) } := rfl

/-- Membership characterization for `vertexRamseyClass`. -/
@[simp]
theorem mem_vertexRamseyClass_iff {k : ℕ} {W : Type w} {H : SimpleGraph W}
    {G : Σ V : Type u, SimpleGraph V} :
    G ∈ vertexRamseyClass.{u, w} k H ↔
      Nonempty G.1 ∧ G.2.IsVertexRamsey (fun _ : Fin k ↦ H) := Iff.rfl

/-- The `k`-color induced vertex-Ramsey class `ℛ_{ind}^k(H)` of nonempty simple graphs in universe
`u` for a target graph `H`: graphs `G` on nonempty vertex sets such that every `k`-coloring of
`V(G)` yields a monochromatic induced copy of `H`. -/
@[expose, nolint defsWithUnderscore]
def inducedVertexRamseyClass (k : ℕ) {W : Type w} (H : SimpleGraph W) :
    Set (Σ V : Type u, SimpleGraph V) :=
  { G | Nonempty G.1 ∧ G.2.IsInducedVertexRamsey (fun _ : Fin k ↦ H) }

/-- Definitional unfolding of `inducedVertexRamseyClass`. -/
lemma inducedVertexRamseyClass_def (k : ℕ) {W : Type w} (H : SimpleGraph W) :
    inducedVertexRamseyClass.{u, w} k H =
      { G : Σ V : Type u, SimpleGraph V |
        Nonempty G.1 ∧ G.2.IsInducedVertexRamsey (fun _ : Fin k ↦ H) } := rfl

/-- Membership characterization for `inducedVertexRamseyClass`. -/
@[simp]
theorem mem_inducedVertexRamseyClass_iff {k : ℕ} {W : Type w} {H : SimpleGraph W}
    {G : Σ V : Type u, SimpleGraph V} :
    G ∈ inducedVertexRamseyClass.{u, w} k H ↔
      Nonempty G.1 ∧ G.2.IsInducedVertexRamsey (fun _ : Fin k ↦ H) := Iff.rfl

/-- The finite `k`-color vertex-Ramsey class of finite nonempty simple graphs in universe `u`. -/
@[expose, nolint defsWithUnderscore]
def finiteVertexRamseyClass (k : ℕ) {W : Type w} (H : SimpleGraph W) :
    Set (Σ V : Type u, SimpleGraph V) :=
  { G | Finite G.1 ∧ Nonempty G.1 ∧ G.2.IsVertexRamsey (fun _ : Fin k ↦ H) }

/-- Definitional unfolding of `finiteVertexRamseyClass`. -/
lemma finiteVertexRamseyClass_def (k : ℕ) {W : Type w} (H : SimpleGraph W) :
    finiteVertexRamseyClass.{u, w} k H =
      { G : Σ V : Type u, SimpleGraph V |
        Finite G.1 ∧ Nonempty G.1 ∧ G.2.IsVertexRamsey (fun _ : Fin k ↦ H) } := rfl

/-- Membership characterization for `finiteVertexRamseyClass`. -/
@[simp]
theorem mem_finiteVertexRamseyClass_iff {k : ℕ} {W : Type w} {H : SimpleGraph W}
    {G : Σ V : Type u, SimpleGraph V} :
    G ∈ finiteVertexRamseyClass.{u, w} k H ↔
      Finite G.1 ∧ Nonempty G.1 ∧ G.2.IsVertexRamsey (fun _ : Fin k ↦ H) := Iff.rfl

/-- The finite `k`-color induced vertex-Ramsey class of finite nonempty simple graphs in universe
`u`. -/
@[expose, nolint defsWithUnderscore]
def finiteInducedVertexRamseyClass (k : ℕ) {W : Type w} (H : SimpleGraph W) :
    Set (Σ V : Type u, SimpleGraph V) :=
  { G | Finite G.1 ∧ Nonempty G.1 ∧ G.2.IsInducedVertexRamsey (fun _ : Fin k ↦ H) }

/-- Definitional unfolding of `finiteInducedVertexRamseyClass`. -/
lemma finiteInducedVertexRamseyClass_def (k : ℕ) {W : Type w} (H : SimpleGraph W) :
    finiteInducedVertexRamseyClass.{u, w} k H =
      { G : Σ V : Type u, SimpleGraph V |
        Finite G.1 ∧ Nonempty G.1 ∧ G.2.IsInducedVertexRamsey (fun _ : Fin k ↦ H) } := rfl

/-- Membership characterization for `finiteInducedVertexRamseyClass`. -/
@[simp]
theorem mem_finiteInducedVertexRamseyClass_iff {k : ℕ} {W : Type w} {H : SimpleGraph W}
    {G : Σ V : Type u, SimpleGraph V} :
    G ∈ finiteInducedVertexRamseyClass.{u, w} k H ↔
      Finite G.1 ∧ Nonempty G.1 ∧ G.2.IsInducedVertexRamsey (fun _ : Fin k ↦ H) := Iff.rfl

/-- The class `Forb(H)` of nonempty simple graphs in universe `u` containing no induced copy of
`H`. -/
@[expose, nolint defsWithUnderscore]
def forbClass {W : Type w} (H : SimpleGraph W) : Set (Σ V : Type u, SimpleGraph V) :=
  { G | Nonempty G.1 ∧ ¬ H ⊴ G.2 }

/-- Definitional unfolding of `forbClass`. -/
lemma forbClass_def {W : Type w} (H : SimpleGraph W) :
    forbClass.{u, w} H = { G : Σ V : Type u, SimpleGraph V | Nonempty G.1 ∧ ¬ H ⊴ G.2 } := rfl

/-- Membership characterization for `forbClass`. -/
@[simp]
theorem mem_forbClass_iff {W : Type w} {H : SimpleGraph W}
    {G : Σ V : Type u, SimpleGraph V} :
    G ∈ forbClass.{u, w} H ↔ Nonempty G.1 ∧ ¬ H ⊴ G.2 := Iff.rfl

/-- A graph `H` has the *`k`-color Ramsey repetition property* in universe `u` if for every
positive integer `q ≥ 1` and every nonempty graph `A` on `V : Type u`, the `q`-fold disjoint
union `qA` belongs to `ℛ_{ind}^k(H)` if and only if `A` belongs to `ℛ_{ind}^k(H)`. -/
@[expose, nolint defsWithUnderscore]
def HasRamseyRepetitionProperty (k : ℕ) {W : Type w} (H : SimpleGraph W) : Prop :=
  ∀ (q : ℕ), 1 ≤ q → ∀ (V : Type u) [Nonempty V] (A : SimpleGraph V),
    (disjointUnion (fun _ : Fin q ↦ A)).IsInducedVertexRamsey (fun _ : Fin k ↦ H) ↔
      A.IsInducedVertexRamsey (fun _ : Fin k ↦ H)

/-- Definitional unfolding of `HasRamseyRepetitionProperty`. -/
lemma hasRamseyRepetitionProperty_def (k : ℕ) {W : Type w} (H : SimpleGraph W) :
    HasRamseyRepetitionProperty.{u, w} k H ↔
      ∀ (q : ℕ), 1 ≤ q → ∀ (V : Type u) [Nonempty V] (A : SimpleGraph V),
        (disjointUnion (fun _ : Fin q ↦ A)).IsInducedVertexRamsey (fun _ : Fin k ↦ H) ↔
          A.IsInducedVertexRamsey (fun _ : Fin k ↦ H) := Iff.rfl

end Classes

section UniverseLift

/-- Universe-lifting isomorphism between a simple graph `G` on `V : Type 0` and its `ULift`
pullback `G.comap ULift.down` on `ULift.{u} V`. -/
@[expose, nolint defsWithUnderscore]
def uliftIso {V : Type} (G : SimpleGraph V) : G.comap ULift.down ≃g G where
  toEquiv := Equiv.ulift
  map_rel_iff' := Iff.rfl

@[simp]
theorem uliftIso_apply {V : Type} (G : SimpleGraph V) (x : ULift.{u} V) :
    uliftIso G x = x.down := rfl

/-- Extracting a separating witness in `vertexRamseyClass` and `finiteVertexRamseyClass` from a
finite nonempty separating graph `G : SimpleGraph (Fin m)`. -/
theorem vertexRamseyClass_ne_of_fin_witness {k m : ℕ} (hm : 0 < m)
    {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (G : SimpleGraph (Fin m))
    (hsep : ¬ (G.IsVertexRamsey (fun _ : Fin k ↦ H₁) ↔ G.IsVertexRamsey (fun _ : Fin k ↦ H₂))) :
    vertexRamseyClass.{u} k H₁ ≠ vertexRamseyClass.{u} k H₂ ∧
      finiteVertexRamseyClass.{u} k H₁ ≠ finiteVertexRamseyClass.{u} k H₂ := by
  let Gu : Σ V : Type u, SimpleGraph V := ⟨ULift.{u} (Fin m), G.comap ULift.down⟩
  have hne : Nonempty Gu.1 := ⟨ULift.up ⟨0, hm⟩⟩
  have hfin : Finite Gu.1 := Equiv.ulift.finite_iff.mpr inferInstance
  have hiso : Gu.2 ≃g G := uliftIso G
  have h1 : Gu.2.IsVertexRamsey (fun _ : Fin k ↦ H₁) ↔
      G.IsVertexRamsey (fun _ : Fin k ↦ H₁) := hiso.isVertexRamsey_iff
  have h2 : Gu.2.IsVertexRamsey (fun _ : Fin k ↦ H₂) ↔
      G.IsVertexRamsey (fun _ : Fin k ↦ H₂) := hiso.isVertexRamsey_iff
  refine ⟨fun heq ↦ hsep ?_, fun heq ↦ hsep ?_⟩
  · have hmem := Set.ext_iff.mp heq Gu
    simp only [mem_vertexRamseyClass_iff, hne, true_and, h1, h2] at hmem
    exact hmem
  · have hmem := Set.ext_iff.mp heq Gu
    simp only [mem_finiteVertexRamseyClass_iff, hfin, hne, true_and, h1, h2] at hmem
    exact hmem

/-- Extracting a separating witness in `inducedVertexRamseyClass` and
`finiteInducedVertexRamseyClass` from a finite nonempty separating graph `G : SimpleGraph (Fin m)`.
-/
theorem inducedVertexRamseyClass_ne_of_fin_witness {k m : ℕ} (hm : 0 < m)
    {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (G : SimpleGraph (Fin m))
    (hsep : ¬ (G.IsInducedVertexRamsey (fun _ : Fin k ↦ H₁) ↔
      G.IsInducedVertexRamsey (fun _ : Fin k ↦ H₂))) :
    inducedVertexRamseyClass.{u} k H₁ ≠ inducedVertexRamseyClass.{u} k H₂ ∧
      finiteInducedVertexRamseyClass.{u} k H₁ ≠ finiteInducedVertexRamseyClass.{u} k H₂ := by
  let Gu : Σ V : Type u, SimpleGraph V := ⟨ULift.{u} (Fin m), G.comap ULift.down⟩
  have hne : Nonempty Gu.1 := ⟨ULift.up ⟨0, hm⟩⟩
  have hfin : Finite Gu.1 := Equiv.ulift.finite_iff.mpr inferInstance
  have hiso : Gu.2 ≃g G := uliftIso G
  have h1 : Gu.2.IsInducedVertexRamsey (fun _ : Fin k ↦ H₁) ↔
      G.IsInducedVertexRamsey (fun _ : Fin k ↦ H₁) := hiso.isInducedVertexRamsey_iff
  have h2 : Gu.2.IsInducedVertexRamsey (fun _ : Fin k ↦ H₂) ↔
      G.IsInducedVertexRamsey (fun _ : Fin k ↦ H₂) := hiso.isInducedVertexRamsey_iff
  refine ⟨fun heq ↦ hsep ?_, fun heq ↦ hsep ?_⟩
  · have hmem := Set.ext_iff.mp heq Gu
    simp only [mem_inducedVertexRamseyClass_iff, hne, true_and, h1, h2] at hmem
    exact hmem
  · have hmem := Set.ext_iff.mp heq Gu
    simp only [mem_finiteInducedVertexRamseyClass_iff, hfin, hne, true_and, h1, h2] at hmem
    exact hmem

end UniverseLift

section FiniteGraphLemmas

variable {V W W₁ W₂ : Type*}

/-- On finite vertex types, mutual induced-subgraph containment implies graph isomorphism. -/
theorem iso_of_isIndContained_of_isIndContained [Finite W₁] [Finite W₂]
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (h₁₂ : H₁ ⊴ H₂) (h₂₁ : H₂ ⊴ H₁) :
    Nonempty (H₁ ≃g H₂) := by
  classical
  cases nonempty_fintype W₁
  cases nonempty_fintype W₂
  obtain ⟨f⟩ := h₁₂
  obtain ⟨g⟩ := h₂₁
  have hle₁ : Fintype.card W₁ ≤ Fintype.card W₂ := Fintype.card_le_of_injective f f.injective
  have hle₂ : Fintype.card W₂ ≤ Fintype.card W₁ := Fintype.card_le_of_injective g g.injective
  have hcard : Fintype.card W₁ = Fintype.card W₂ := le_antisymm hle₁ hle₂
  have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨f.injective, hcard⟩
  exact ⟨⟨Equiv.ofBijective f hbij, fun {u v} ↦ f.map_adj_iff⟩⟩

/-- On finite vertex types, mutual subgraph containment implies graph isomorphism. -/
theorem iso_of_isContained_of_isContained [Finite W₁] [Finite W₂]
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (h₁₂ : H₁ ⊑ H₂) (h₂₁ : H₂ ⊑ H₁) :
    Nonempty (H₁ ≃g H₂) := by
  classical
  cases nonempty_fintype W₁
  cases nonempty_fintype W₂
  obtain ⟨f⟩ := h₁₂
  obtain ⟨g⟩ := h₂₁
  have hleV₁ : Fintype.card W₁ ≤ Fintype.card W₂ := Fintype.card_le_of_injective f f.injective
  have hleV₂ : Fintype.card W₂ ≤ Fintype.card W₁ := Fintype.card_le_of_injective g g.injective
  have hcardV : Fintype.card W₁ = Fintype.card W₂ := le_antisymm hleV₁ hleV₂
  have hbijV : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨f.injective, hcardV⟩
  have hleE₁ : Fintype.card H₁.edgeSet ≤ Fintype.card H₂.edgeSet :=
    Fintype.card_le_of_injective f.mapEdgeSet f.mapEdgeSet.injective
  have hleE₂ : Fintype.card H₂.edgeSet ≤ Fintype.card H₁.edgeSet :=
    Fintype.card_le_of_injective g.mapEdgeSet g.mapEdgeSet.injective
  have hcardE : Fintype.card H₁.edgeSet = Fintype.card H₂.edgeSet := le_antisymm hleE₁ hleE₂
  have hsurjE : Function.Surjective f.mapEdgeSet :=
    ((Fintype.bijective_iff_injective_and_card f.mapEdgeSet).mpr
      ⟨f.mapEdgeSet.injective, hcardE⟩).2
  refine ⟨⟨Equiv.ofBijective f hbijV, fun {u v} ↦ ⟨fun hadj ↦ ?_, fun hadj ↦ f.toHom.map_adj hadj⟩⟩⟩
  obtain ⟨⟨e, he⟩, heq⟩ := hsurjE ⟨s(f u, f v), H₂.mem_edgeSet.mpr hadj⟩
  induction e using Sym2.inductionOn with | hf x y =>
  have hsym : Sym2.map f s(x, y) = s(f u, f v) := congrArg Subtype.val heq
  change s(f x, f y) = s(f u, f v) at hsym
  rw [Sym2.eq_iff] at hsym
  have hadjxy : H₁.Adj x y := H₁.mem_edgeSet.mp he
  rcases hsym with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · rw [← f.injective hx, ← f.injective hy]
    exact hadjxy
  · rw [← f.injective hx, ← f.injective hy]
    exact hadjxy.symm

/-- Every graph is `1`-color vertex-Ramsey for itself. -/
theorem isVertexRamsey_one_self (H : SimpleGraph W) :
    H.IsVertexRamsey (fun _ : Fin 1 ↦ H) := by
  rw [isVertexRamsey_iff]
  intro c
  exact ⟨0, Copy.id H, fun w ↦ Fin.eq_zero (c w)⟩

/-- Every graph is `1`-color induced vertex-Ramsey for itself. -/
theorem isInducedVertexRamsey_one_self (H : SimpleGraph W) :
    H.IsInducedVertexRamsey (fun _ : Fin 1 ↦ H) := by
  rw [isInducedVertexRamsey_iff]
  intro c
  exact ⟨0, Embedding.refl, fun w ↦ Fin.eq_zero (c w)⟩

/-- A graph `G` is `1`-color vertex-Ramsey for `H` if and only if `H ⊑ G`. -/
theorem isVertexRamsey_one_iff_isContained (G : SimpleGraph V) (H : SimpleGraph W) :
    G.IsVertexRamsey (fun _ : Fin 1 ↦ H) ↔ H ⊑ G := by
  rw [isVertexRamsey_iff]
  refine ⟨fun h ↦ ?_, fun ⟨f⟩ c ↦ ⟨0, f, fun w ↦ Fin.eq_zero (c (f w))⟩⟩
  obtain ⟨_, f, -⟩ := h (fun _ ↦ 0)
  exact ⟨f⟩

/-- A graph `G` is `1`-color induced vertex-Ramsey for `H` if and only if `H ⊴ G`. -/
theorem isInducedVertexRamsey_one_iff_isIndContained (G : SimpleGraph V) (H : SimpleGraph W) :
    G.IsInducedVertexRamsey (fun _ : Fin 1 ↦ H) ↔ H ⊴ G := by
  rw [isInducedVertexRamsey_iff]
  refine ⟨fun h ↦ ?_, fun ⟨f⟩ c ↦ ⟨0, f, fun w ↦ Fin.eq_zero (c (f w))⟩⟩
  obtain ⟨_, f, -⟩ := h (fun _ ↦ 0)
  exact ⟨f⟩

/-- If `1 ≤ k` and `G` contains no induced copy of `H`, then `G` is not `k`-color induced
vertex-Ramsey for `H`. -/
theorem not_isInducedVertexRamsey_of_not_isIndContained {k : ℕ} (hk : 1 ≤ k)
    (G : SimpleGraph V) (H : SimpleGraph W) (hnot : ¬ H ⊴ G) :
    ¬ G.IsInducedVertexRamsey (fun _ : Fin k ↦ H) := by
  intro hR
  obtain ⟨_, f, -⟩ := isInducedVertexRamsey_iff.mp hR (fun _ ↦ ⟨0, hk⟩)
  exact hnot ⟨f⟩

/-- Monotonicity of induced vertex-Ramsey arrows under reducing the number of colors `r ≤ k`
when the target graph has at least one vertex. -/
theorem isInducedVertexRamsey_of_le {r k : ℕ} (hrk : r ≤ k)
    {G : SimpleGraph V} {H : SimpleGraph W} [Nonempty W]
    (hR : G.IsInducedVertexRamsey (fun _ : Fin k ↦ H)) :
    G.IsInducedVertexRamsey (fun _ : Fin r ↦ H) := by
  rw [isInducedVertexRamsey_iff] at hR ⊢
  intro c
  obtain ⟨i, f, hf⟩ := hR (fun v ↦ Fin.castLE hrk (c v))
  obtain ⟨w₀⟩ := ‹Nonempty W›
  have hlt : i.1 < r := by
    have h0 := congrArg Fin.val (hf w₀)
    dsimp only [Fin.val_castLE] at h0
    rw [← h0]
    exact (c (f w₀)).2
  refine ⟨⟨i.1, hlt⟩, f, fun w ↦ Fin.ext ?_⟩
  simpa using congrArg Fin.val (hf w)

/-- The complement of any disconnected nonempty simple graph is connected. -/
theorem connected_compl_of_not_connected [Nonempty V] {G : SimpleGraph V}
    (hnot : ¬ G.Connected) : Gᶜ.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  by_cases huv : u = v
  · subst huv; exact Reachable.refl u
  · by_cases hadj : G.Adj u v
    · have hnot_pre : ¬ G.Preconnected := fun hp ↦ hnot ⟨hp⟩
      simp only [Preconnected, not_forall] at hnot_pre
      obtain ⟨x, y, hxy⟩ := hnot_pre
      have hw : ∃ w : V, ¬ G.Reachable u w := by
        by_cases hux : G.Reachable u x
        · exact ⟨y, fun huy ↦ hxy (hux.symm.trans huy)⟩
        · exact ⟨x, hux⟩
      obtain ⟨w, huw⟩ := hw
      have hvw : ¬ G.Reachable v w := fun hvw' ↦ huw ((Adj.reachable hadj).trans hvw')
      have hne_uw : u ≠ w := fun h ↦ huw (h ▸ Reachable.refl u)
      have hne_vw : v ≠ w := fun h ↦ hvw (h ▸ Reachable.refl v)
      have hadj_uw : Gᶜ.Adj u w := (G.compl_adj u w).mpr ⟨hne_uw, fun h ↦ huw (Adj.reachable h)⟩
      have hadj_vw : Gᶜ.Adj v w := (G.compl_adj v w).mpr ⟨hne_vw, fun h ↦ hvw (Adj.reachable h)⟩
      exact (Adj.reachable hadj_uw).trans (Adj.reachable hadj_vw.symm)
    · exact Adj.reachable ((G.compl_adj u v).mpr ⟨huv, hadj⟩)

/-- A `1`-vertex graph is `k`-color induced vertex-Ramsey for `K₁` (any `1`-vertex graph `H`)
for every `k`. -/
theorem isInducedVertexRamsey_top_fin_one_of_card_eq_one {k : ℕ}
    {W : Type*} [Finite W] (H : SimpleGraph W) (hcard : Nat.card W = 1) :
    (⊤ : SimpleGraph (Fin 1)).IsInducedVertexRamsey (fun _ : Fin k ↦ H) := by
  have := Fintype.ofFinite W
  rw [Nat.card_eq_fintype_card] at hcard
  have hsub : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp hcard.le
  rw [isInducedVertexRamsey_iff]
  intro c
  refine ⟨c 0, ⟨⟨fun _ ↦ 0, fun _ _ _ ↦ Subsingleton.elim _ _⟩, fun {u v} ↦ ?_⟩, fun _ ↦ rfl⟩
  have huv : u = v := Subsingleton.elim u v
  subst huv
  simp

/-- `K₁` is not `k`-color induced vertex-Ramsey for any graph `H` on at least two vertices when
`1 ≤ k`. -/
theorem not_isInducedVertexRamsey_top_fin_one_of_one_lt_card {k : ℕ} (hk : 1 ≤ k)
    {W : Type*} [Finite W] (H : SimpleGraph W) (hcard : 1 < Nat.card W) :
    ¬ (⊤ : SimpleGraph (Fin 1)).IsInducedVertexRamsey (fun _ : Fin k ↦ H) := by
  refine not_isInducedVertexRamsey_of_not_isIndContained hk _ _ fun ⟨f⟩ ↦ ?_
  have hle : Nat.card W ≤ Nat.card (Fin 1) := by
    have := Fintype.ofFinite W
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective f f.injective
  simp only [Nat.card_fin] at hle
  omega

end FiniteGraphLemmas

end Papers.arxiv_2610_03704
