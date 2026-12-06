module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ervin Győri, Hilal Hama Karim, "Induced
   planar Turán numbers", arXiv:2604.25829, https://arxiv.org/abs/2604.25829. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_25829.P5Cuts

import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring
import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor
import PaperLib.Topology.JordanCurve.PlanarGraph.Kuratowski

/-!
# Separating Triangles in $P_5^{\mathrm{ind}}$-Free Planar Graphs

Formalizes Lemma `\ref{3connseptriangle}` (`main.tex:1032-1049`) of `arXiv:2604.25829` under
standard Lean axioms: given a finite $3$-connected $P_5^{\mathrm{ind}}$-free topologically planar
graph `G` and a $3$-vertex cut-set `X`, `addCliqueOn G X` preserves topological planarity and
$P_5^{\mathrm{ind}}$-freeness.

## Main declarations
* `addCliqueOn`, `addCliqueOn_def`, `addCliqueOn_adj`, `le_addCliqueOn`,
  `addCliqueOn_isVertexConnected`: clique completion on a vertex set `X`.
* `addCliqueOn_cut_isTopologicallyPlanar`, `addCliqueOn_cut_isInducedSubgraphFree_pathFive`,
  `addCliqueOn_cut_isTopologicallyPlanar_and_pathFiveFree`: Lemma `\ref{3connseptriangle}`.

## Source correspondence
`main.tex` (arXiv:2604.25829, Section 4, lines 1032–1049).

## Formalization notes
None.
-/

public section

namespace Papers.arxiv_2604_25829
open SimpleGraph

/-! ### 1. Adding a Clique on a Vertex Set (`addCliqueOn`) -/

section AddCliqueOn
variable {V : Type*}

/-- Graph obtained from `G` by adding all missing edges among vertices of `X`. -/
def addCliqueOn (G : SimpleGraph V) (X : Set V) : SimpleGraph V where
  Adj u v := G.Adj u v ∨ (u ≠ v ∧ u ∈ X ∧ v ∈ X)
  symm := ⟨fun _ _ h ↦ h.elim (fun a ↦ Or.inl a.symm) fun ⟨n, u, v⟩ ↦ Or.inr ⟨n.symm, v, u⟩⟩
  loopless := ⟨fun _ h ↦ h.elim (G.loopless.irrefl _) fun ⟨n, _⟩ ↦ n rfl⟩

/-- Definitional expansion of `addCliqueOn`. -/
theorem addCliqueOn_def (G : SimpleGraph V) (X : Set V) :
    addCliqueOn G X = SimpleGraph.mk (fun u v ↦ G.Adj u v ∨ (u ≠ v ∧ u ∈ X ∧ v ∈ X))
      ⟨fun _ _ h ↦ h.elim (fun a ↦ Or.inl a.symm) fun ⟨n, u, v⟩ ↦ Or.inr ⟨n.symm, v, u⟩⟩
      ⟨fun _ h ↦ h.elim (G.loopless.irrefl _) fun ⟨n, _⟩ ↦ n rfl⟩ := by ext u v; rfl

@[simp] theorem addCliqueOn_adj {G : SimpleGraph V} {X : Set V} {u v : V} :
    (addCliqueOn G X).Adj u v ↔ G.Adj u v ∨ (u ≠ v ∧ u ∈ X ∧ v ∈ X) := Iff.rfl

/-- `G` is a subgraph of `addCliqueOn G X`. -/
theorem le_addCliqueOn (G : SimpleGraph V) (X : Set V) : G ≤ addCliqueOn G X := fun _ _ h ↦ Or.inl h

/-- Adding edges inside `X` preserves `k`-vertex-connectivity. -/
theorem addCliqueOn_isVertexConnected {G : SimpleGraph V} {k : ℕ}
    (hconn : G.IsVertexConnected k) (X : Set V) : (addCliqueOn G X).IsVertexConnected k :=
  hconn.mono (le_addCliqueOn G X)

end AddCliqueOn

/-! ### 2. Planarity Preservation (`addCliqueOn_cut_isTopologicallyPlanar`) -/

section CutPlanarity
variable {V : Type*}

private def compVerts (G : SimpleGraph V) (X : Set V)
    (H : (G.induce Xᶜ).ConnectedComponent) : Set V :=
  {v : V | ∃ hv : v ∈ Xᶜ, (G.induce Xᶜ).connectedComponentMk ⟨v, hv⟩ = H}

private lemma mem_compVerts_of_not_mem {G : SimpleGraph V} {X : Set V}
    {H₁ H₂ : (G.induce Xᶜ).ConnectedComponent}
    (hpart : ∀ v : V, v ∈ X ∨ v ∈ compVerts G X H₁ ∨ v ∈ compVerts G X H₂)
    {v : V} (hv : v ∉ X ∪ compVerts G X H₁) : v ∈ compVerts G X H₂ :=
  (hpart v).elim (fun h ↦ (hv (Or.inl h)).elim) fun h ↦ h.elim (fun h1 ↦ (hv (Or.inr h1)).elim) id

private def liftInduceWalk {G : SimpleGraph V} {T : Set V} {u v : T}
    (p : (G.induce T).Walk u v) : G.Walk u.1 v.1 :=
  p.map (Embedding.induce T).toHom

private lemma liftInduceWalk_mem {G : SimpleGraph V} {T : Set V} {u v : T}
    (p : (G.induce T).Walk u v) {x : V} (hx : x ∈ (liftInduceWalk p).support) : x ∈ T := by
  have hsup : (liftInduceWalk p).support = p.support.map Subtype.val := Walk.support_map _ p
  rw [hsup, List.mem_map] at hx
  obtain ⟨y, _, rfl⟩ := hx
  exact y.2

private lemma liftInduceWalk_comp {G : SimpleGraph V} {T : Set V} {u v : T}
    (p : (G.induce T).Walk u v) {x : V} (hx : x ∈ (liftInduceWalk p).support) :
    (G.induce T).connectedComponentMk ⟨x, liftInduceWalk_mem p hx⟩ =
      (G.induce T).connectedComponentMk u := by
  classical
  have hsup : (liftInduceWalk p).support = p.support.map Subtype.val := Walk.support_map _ p
  rw [hsup, List.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact ConnectedComponent.sound (p.takeUntil y hy).reachable.symm

private lemma compVerts_connected (G : SimpleGraph V) (X : Set V)
    (H : (G.induce Xᶜ).ConnectedComponent) : (G.induce (compVerts G X H)).Connected := by
  rw [connected_iff]; obtain ⟨⟨w₀, hw₀⟩, hrep⟩ := H.exists_rep
  refine ⟨fun ⟨_, _, hcu⟩ ⟨_, _, hcv⟩ ↦ ?_, ⟨⟨w₀, hw₀, hrep⟩⟩⟩
  obtain ⟨p⟩ := ConnectedComponent.exact (hcu.trans hcv.symm)
  exact ⟨(liftInduceWalk p).induce (compVerts G X H) fun z hz ↦
    ⟨liftInduceWalk_mem p hz, (liftInduceWalk_comp p hz).trans hcu⟩⟩

private lemma disjoint_compVerts {G : SimpleGraph V} {X : Set V}
    {H₁ H₂ : (G.induce Xᶜ).ConnectedComponent} (hH : H₁ ≠ H₂) :
    Disjoint (compVerts G X H₁) (compVerts G X H₂) :=
  Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ hH (h1.symm.trans h2)

private lemma not_adj_compVerts {G : SimpleGraph V} {X : Set V}
    {H₁ H₂ : (G.induce Xᶜ).ConnectedComponent} (hH : H₁ ≠ H₂)
    {u v : V} (hu : u ∈ compVerts G X H₁) (hv : v ∈ compVerts G X H₂) :
    ¬ (addCliqueOn G X).Adj u v := fun h ↦ h.elim
  (fun hG ↦ hH (hu.2.symm.trans ((ConnectedComponent.sound
    (show (G.induce Xᶜ).Adj ⟨u, hu.1⟩ ⟨v, hv.1⟩ from hG).reachable).trans hv.2)))
  fun ⟨_, huX, _⟩ ↦ hu.1 huX

private def collapseSide (G : SimpleGraph V) (X : Set V) (H : (G.induce Xᶜ).ConnectedComponent) :
    SimpleGraph (Option ↥(X ∪ compVerts G X H)) where
  Adj
    | none, none => False | none, some b => b.1 ∈ X
    | some a, none => a.1 ∈ X | some a, some b => G.Adj a.1 b.1
  symm := ⟨fun a b h ↦ by cases a <;> cases b <;> first | exact h | exact h.symm⟩
  loopless := ⟨fun a h ↦ by cases a <;> [exact h; exact G.loopless.irrefl _ h]⟩

private lemma isWagnerPlanar_collapseSide {G : SimpleGraph V}
    (hpl : G.IsWagnerPlanar) (hconn : G.IsVertexConnected 3) {X : Set V} (hX : X.ncard = 3)
    (hnc : ¬ (G.induce Xᶜ).Connected) {H₁ H₂ : (G.induce Xᶜ).ConnectedComponent}
    (hH : H₁ ≠ H₂) : (collapseSide G X H₁).IsWagnerPlanar := by
  refine hpl.of_isMinor ?_
  let B : Option ↥(X ∪ compVerts G X H₁) → Set V | none => compVerts G X H₂ | some a => {a.1}
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · rintro (_ | a)
    · obtain ⟨⟨w, hw⟩, hrep⟩ := H₂.exists_rep; exact ⟨w, hw, hrep⟩
    · exact ⟨a.1, rfl⟩
  · rintro (_ | a)
    · exact compVerts_connected G X H₂
    · rw [connected_iff]; exact ⟨fun ⟨_, ha⟩ ⟨_, hb⟩ ↦ by subst ha; subst hb; rfl, ⟨⟨a.1, rfl⟩⟩⟩
  · rintro (_ | a) (_ | b) hne
    · exact (hne rfl).elim
    · rw [Set.disjoint_left]; rintro _ ⟨hwc, hwH⟩ rfl
      exact b.2.elim (fun h ↦ hwc h) fun ⟨_, h⟩ ↦ hH (h.symm.trans hwH)
    · rw [Set.disjoint_left]; rintro _ rfl ⟨hwc, hwH⟩
      exact a.2.elim (fun h ↦ hwc h) fun ⟨_, h⟩ ↦ hH (h.symm.trans hwH)
    · exact Set.disjoint_singleton.mpr fun heq ↦ hne (congrArg some (Subtype.ext heq))
  · rintro (_ | a) (_ | b) hadj
    · exact hadj.elim
    · obtain ⟨w, hwH, hbw⟩ := obs1_cut_mem_exists_adj_component hconn (by decide) hX hnc H₂ hadj
      exact ⟨w.1, ⟨w.2, hwH⟩, b.1, rfl, hbw.symm⟩
    · obtain ⟨w, hwH, haw⟩ := obs1_cut_mem_exists_adj_component hconn (by decide) hX hnc H₂ hadj
      exact ⟨a.1, rfl, w.1, ⟨w.2, hwH⟩, haw⟩
    · exact ⟨a.1, rfl, b.1, rfl, hadj⟩

private lemma exists_first_exit_walk {G : SimpleGraph V} {X : Set V}
    {H₁ H₂ : (G.induce Xᶜ).ConnectedComponent} (hH : H₁ ≠ H₂)
    (hpart : ∀ v : V, v ∈ X ∨ v ∈ compVerts G X H₁ ∨ v ∈ compVerts G X H₂) {A : Set V} :
    ∀ {z y : A} (p : ((addCliqueOn G X).induce A).Walk z y),
      z.1 ∉ X ∪ compVerts G X H₁ → y.1 ∈ X ∪ compVerts G X H₁ →
      ∃ (w : A) (_ : w.1 ∈ X) (q : ((addCliqueOn G X).induce A).Walk w y), q.length ≤ p.length
  | _, _, .nil, hz, hy => (hz hy).elim
  | _, _, .cons hzw q, hz, hy => by
    rename_i w; have hz2 := mem_compVerts_of_not_mem hpart hz
    by_cases hw : w.1 ∈ X ∪ compVerts G X H₁
    · exact hw.elim (fun hwX ↦ ⟨w, hwX, q, Nat.le_succ _⟩)
        fun hw1 ↦ (not_adj_compVerts hH.symm hz2 hw1 hzw).elim
    · obtain ⟨w', hw'X, q', hlen⟩ := exists_first_exit_walk hH hpart q hw hy
      exact ⟨w', hw'X, q', Nat.le_succ_of_le hlen⟩

private lemma reachable_inter_side {G : SimpleGraph V} {X : Set V}
    {H₁ H₂ : (G.induce Xᶜ).ConnectedComponent} (hH : H₁ ≠ H₂)
    (hpart : ∀ v : V, v ∈ X ∨ v ∈ compVerts G X H₁ ∨ v ∈ compVerts G X H₂) {A : Set V} :
    ∀ (n : ℕ) {x y : A} (p : ((addCliqueOn G X).induce A).Walk x y), p.length ≤ n →
      ∀ (hx : x.1 ∈ X ∪ compVerts G X H₁) (hy : y.1 ∈ X ∪ compVerts G X H₁),
      ((addCliqueOn G X).induce (A ∩ (X ∪ compVerts G X H₁))).Reachable
        ⟨x.1, x.2, hx⟩ ⟨y.1, y.2, hy⟩
  | 0, _, _, _, hlen, _, _ => by
    obtain rfl := Walk.eq_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen); exact Reachable.refl _
  | _ + 1, _, _, .nil, _, _, _ => Reachable.refl _
  | n + 1, x, _, .cons hxz q, hlen, hx, hy => by
    rename_i z; have hqlen : q.length ≤ n := Nat.le_of_succ_le_succ hlen
    by_cases hz : z.1 ∈ X ∪ compVerts G X H₁
    · refine Reachable.trans (Adj.reachable ?_) (reachable_inter_side hH hpart n q hqlen hz hy)
      exact hxz
    · have hxX : x.1 ∈ X :=
        hx.elim id fun h ↦ (not_adj_compVerts hH h (mem_compVerts_of_not_mem hpart hz) hxz).elim
      obtain ⟨w, hwX, q', hq'len⟩ := exists_first_exit_walk hH hpart q hz hy
      have hreach := reachable_inter_side hH hpart n q' (hq'len.trans hqlen) (Or.inl hwX) hy
      by_cases hxw : x.1 = w.1
      · rw [show (⟨x.1, x.2, hx⟩ : ↥(A ∩ (X ∪ compVerts G X H₁))) = ⟨w.1, w.2, Or.inl hwX⟩ from
          Subtype.ext hxw]; exact hreach
      · refine Reachable.trans (Adj.reachable ?_) hreach; exact Or.inr ⟨hxw, hxX, hwX⟩

private lemma minorModel_restrict_side {W : Type*} {G : SimpleGraph V} {X : Set V}
    {H₁ H₂ : (G.induce Xᶜ).ConnectedComponent} (hH : H₁ ≠ H₂)
    (hpart : ∀ v : V, v ∈ X ∨ v ∈ compVerts G X H₁ ∨ v ∈ compVerts G X H₂)
    {H : SimpleGraph W} {B : W → Set V} (hB : IsMinorModel H (addCliqueOn G X) B)
    (hall : ∀ u : W, (B u ∩ (X ∪ compVerts G X H₁)).Nonempty) :
    IsMinorModel H (addCliqueOn G X) (fun u ↦ B u ∩ (X ∪ compVerts G X H₁)) := by
  let S := X ∪ compVerts G X H₁
  refine ⟨hall, fun u ↦ ?_, fun _ _ hne ↦ (hB.disjoint hne).mono Set.inter_subset_left
      Set.inter_subset_left, fun {u v} hadjH ↦ ?_⟩
  · rw [connected_iff]; obtain ⟨x₀, hx₀B, hx₀S⟩ := hall u
    refine ⟨fun ⟨x, _, hxS⟩ ⟨y, _, hyS⟩ ↦ ?_, ⟨⟨x₀, hx₀B, hx₀S⟩⟩⟩
    obtain ⟨p⟩ := (hB.connected u).preconnected ⟨x, ‹_›⟩ ⟨y, ‹_›⟩
    exact reachable_inter_side hH hpart p.length p (le_refl _) hxS hyS
  · obtain ⟨x, hxB, y, hyB, hadjG⟩ := hB.exists_adj hadjH
    have hex_X : ∀ (w : W) {a : V}, a ∈ B w → a ∉ S → ∃ a' ∈ B w, a' ∈ X := fun w {a} haB haS ↦ by
      obtain ⟨b, hbB, hbS⟩ := hall w; obtain ⟨p⟩ := (hB.connected w).preconnected ⟨a, haB⟩ ⟨b, hbB⟩
      obtain ⟨a', ha'X, _⟩ := exists_first_exit_walk hH hpart p haS hbS; exact ⟨a'.1, a'.2, ha'X⟩
    have hdisj : ∀ {a b}, a ∈ B u → b ∈ B v → a ≠ b := fun ha hb heq ↦
      Set.disjoint_left.mp (hB.disjoint (H.ne_of_adj hadjH)) ha (heq ▸ hb)
    have hX_adj : ∀ {a b}, a ∈ S → b ∉ S → (addCliqueOn G X).Adj a b → a ∈ X := fun ha hb h ↦
      ha.elim id fun h1 ↦ (not_adj_compVerts hH h1 (mem_compVerts_of_not_mem hpart hb) h).elim
    by_cases hxS : x ∈ S <;> by_cases hyS : y ∈ S
    · exact ⟨x, ⟨hxB, hxS⟩, y, ⟨hyB, hyS⟩, hadjG⟩
    · obtain ⟨y', hy'B, hy'X⟩ := hex_X v hyB hyS
      exact ⟨x, ⟨hxB, hxS⟩, y', ⟨hy'B, Or.inl hy'X⟩,
        Or.inr ⟨hdisj hxB hy'B, hX_adj hxS hyS hadjG, hy'X⟩⟩
    · obtain ⟨x', hx'B, hx'X⟩ := hex_X u hxB hxS
      exact ⟨x', ⟨hx'B, Or.inl hx'X⟩, y, ⟨hyB, hyS⟩,
        Or.inr ⟨hdisj hx'B hyB, hx'X, hX_adj hyS hxS hadjG.symm⟩⟩
    · obtain ⟨x', hx'B, hx'X⟩ := hex_X u hxB hxS; obtain ⟨y', hy'B, hy'X⟩ := hex_X v hyB hyS
      exact ⟨x', ⟨hx'B, Or.inl hx'X⟩, y', ⟨hy'B, Or.inl hy'X⟩, Or.inr ⟨hdisj hx'B hy'B, hx'X, hy'X⟩⟩

private def Bopt {W : Type*} (S : Set V) (B : W → Set V) (u : W) : Set (Option S) :=
  {a | ∃ x : S, x.1 ∈ B u ∧ a = some x}

private lemma collapseSide_induce_subsingleton {W : Type*} {G : SimpleGraph V} {X : Set V}
    {H₁ : (G.induce Xᶜ).ConnectedComponent} (B : W → Set V) (u : W)
    (hsub : B u ⊆ X ∪ compVerts G X H₁) (hBne : (B u).Nonempty)
    (hBconn : ((addCliqueOn G X).induce (B u)).Connected) (hss : (B u ∩ X).Subsingleton) :
    ((collapseSide G X H₁).induce (Bopt (X ∪ compVerts G X H₁) B u)).Connected := by
  let S := X ∪ compVerts G X H₁; rw [connected_iff]; obtain ⟨x₀, hx₀⟩ := hBne
  refine ⟨?_, ⟨⟨some ⟨x₀, hsub hx₀⟩, ⟨x₀, hsub hx₀⟩, hx₀, rfl⟩⟩⟩
  rintro ⟨_, a, haB, rfl⟩ ⟨_, b, hbB, rfl⟩
  obtain ⟨p⟩ := hBconn.preconnected ⟨a.1, haB⟩ ⟨b.1, hbB⟩
  have hwalk : ∀ {y z : B u} (q : ((addCliqueOn G X).induce (B u)).Walk y z),
      ((collapseSide G X H₁).induce (Bopt S B u)).Reachable
        ⟨some ⟨y.1, hsub y.2⟩, ⟨_, y.2, rfl⟩⟩ ⟨some ⟨z.1, hsub z.2⟩, ⟨_, z.2, rfl⟩⟩ := by
    intro y z q; induction q with
    | nil => exact Reachable.refl _
    | @cons p q _ hpq _ ih =>
      rcases hpq with hG | ⟨hne, hpX, hqX⟩
      · refine Reachable.trans (Adj.reachable ?_) ih; exact hG
      · exact (hne (hss ⟨p.2, hpX⟩ ⟨q.2, hqX⟩)).elim
  exact hwalk p

private lemma collapseSide_induce_insert_none {W : Type*} {G : SimpleGraph V} {X : Set V}
    {H₁ : (G.induce Xᶜ).ConnectedComponent} (B : W → Set V) (u : W)
    (hsub : B u ⊆ X ∪ compVerts G X H₁) (hBconn : ((addCliqueOn G X).induce (B u)).Connected)
    (hXne : (B u ∩ X).Nonempty) :
    ((collapseSide G X H₁).induce (insert none (Bopt (X ∪ compVerts G X H₁) B u))).Connected := by
  let S := X ∪ compVerts G X H₁; let M : Set (Option S) := insert none (Bopt S B u)
  rw [connected_iff]; refine ⟨?_, ⟨⟨none, Set.mem_insert _ _⟩⟩⟩
  obtain ⟨x₀, hx₀B, hx₀X⟩ := hXne
  have hto_none : ∀ (x : M), ((collapseSide G X H₁).induce M).Reachable x
      ⟨none, Set.mem_insert _ _⟩ := by
    rintro ⟨_ | a, hp⟩
    · exact Reachable.refl _
    · rcases hp with h | ⟨_, haB, ha⟩
      · cases h
      obtain rfl := Option.some.inj ha; obtain ⟨p⟩ := hBconn.preconnected ⟨a.1, haB⟩ ⟨x₀, hx₀B⟩
      have hwalk : ∀ {y z : B u} (q : ((addCliqueOn G X).induce (B u)).Walk y z), z.1 ∈ X →
          ((collapseSide G X H₁).induce M).Reachable
            ⟨some ⟨y.1, hsub y.2⟩, Set.mem_insert_of_mem _ ⟨_, y.2, rfl⟩⟩
            ⟨none, Set.mem_insert _ _⟩ := by
        intro y z q hzX; induction q with
        | nil => refine Adj.reachable ?_; exact hzX
        | @cons y v _ hpq _ ih =>
          rcases hpq with hG | ⟨_, hpX, _⟩
          · refine Reachable.trans (Adj.reachable ?_) (ih hzX); exact hG
          · refine Adj.reachable ?_; exact hpX
      exact hwalk p hx₀X
  exact fun p q ↦ (hto_none p).trans (hto_none q).symm

private lemma minorModel_collapseSide_attachNone {W : Type} [DecidableEq W]
    {G : SimpleGraph V} {X : Set V} {H₁ : (G.induce Xᶜ).ConnectedComponent}
    {H : SimpleGraph W} {B : W → Set V} (hB : IsMinorModel H (addCliqueOn G X) B)
    (hsub : ∀ u, B u ⊆ X ∪ compVerts G X H₁) (u₀ : W) (hu₀ : (B u₀ ∩ X).Nonempty)
    (hss : ∀ u ≠ u₀, (B u ∩ X).Subsingleton)
    (hedge : ∀ ⦃u v : W⦄, H.Adj u v → u = u₀ ∨ v = u₀ ∨
      ∀ x ∈ B u, ∀ y ∈ B v, (addCliqueOn G X).Adj x y → G.Adj x y) :
    IsMinorModel H (collapseSide G X H₁)
      (fun u ↦ if u = u₀ then insert none (Bopt (X ∪ compVerts G X H₁) B u)
        else Bopt (X ∪ compVerts G X H₁) B u) := by
  let S := X ∪ compVerts G X H₁
  let B' : W → Set (Option S) := fun u ↦ if u = u₀ then insert none (Bopt S B u) else Bopt S B u
  have hmem_some : ∀ {w x} (hx : x ∈ B w), some ⟨x, hsub w hx⟩ ∈ B' w := fun hx ↦ by
    dsimp only [B']; split_ifs <;> [exact Set.mem_insert_of_mem _ ⟨_, hx, rfl⟩; exact ⟨_, hx, rfl⟩]
  have hmem_none : none ∈ B' u₀ := by
    dsimp only [B']; rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]; exact Set.mem_insert _ _
  refine ⟨fun u ↦ ?_, fun u ↦ ?_, fun u v hne ↦ ?_, fun {u v} hadjH ↦ ?_⟩
  · obtain ⟨x, hx⟩ := hB.nonempty u; exact ⟨_, hmem_some hx⟩
  · dsimp only; by_cases hu : u = u₀
    · subst hu; rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
      exact collapseSide_induce_insert_none B u (hsub u) (hB.connected u) hu₀
    · rw [ite_eq_right_iff.mpr fun h ↦ (hu h).elim]
      exact collapseSide_induce_subsingleton B u (hsub u) (hB.nonempty u)
        (hB.connected u) (hss u hu)
  · dsimp only; rw [Set.disjoint_left]; intro a ha hb
    have hmem : ∀ {w z}, z ∈ B' w → (z = none ∧ w = u₀) ∨ ∃ x : S, x.1 ∈ B w ∧ z = some x := by
      intro w z hz; dsimp only [B'] at hz
      split_ifs at hz with hw <;> [exact hz.elim (fun h ↦ Or.inl ⟨h, hw⟩) Or.inr; exact Or.inr hz]
    rcases hmem ha with ⟨rfl, rfl⟩ | ⟨_, haB, rfl⟩ <;>
      rcases hmem hb with ⟨h, rfl⟩ | ⟨_, hbB, hs⟩
    · exact hne rfl
    · cases hs
    · cases h
    · obtain rfl := Option.some.inj hs; exact Set.disjoint_left.mp (hB.disjoint hne) haB hbB
  · obtain ⟨x, hxB, y, hyB, hG'⟩ := hB.exists_adj hadjH
    rcases hedge hadjH with rfl | rfl | hG
    · exact hG'.elim (fun hG ↦ ⟨_, hmem_some hxB, _, hmem_some hyB, hG⟩)
        fun ⟨_, _, hyX⟩ ↦ ⟨none, hmem_none, _, hmem_some hyB, hyX⟩
    · exact hG'.elim (fun hG ↦ ⟨_, hmem_some hxB, _, hmem_some hyB, hG⟩)
        fun ⟨_, hxX, _⟩ ↦ ⟨_, hmem_some hxB, none, hmem_none, hxX⟩
    · exact ⟨_, hmem_some hxB, _, hmem_some hyB, hG x hxB y hyB hG'⟩

private lemma branch_meet_X_card_le_three {W : Type} [Fintype W] {X : Set V}
    (hX : X.ncard = 3) {B : W → Set V} (hdisj : Pairwise fun u v ↦ Disjoint (B u) (B v))
    [DecidablePred fun u : W ↦ (B u ∩ X).Nonempty] :
    (Finset.univ.filter fun u : W ↦ (B u ∩ X).Nonempty).card ≤ 3 := by
  classical
  let _ : Fintype X := (Set.finite_of_ncard_ne_zero (by omega)).fintype
  let f : Finset.univ.filter (fun u : W ↦ (B u ∩ X).Nonempty) → X := fun u ↦
    ⟨(Finset.mem_filter.mp u.2).2.some, (Finset.mem_filter.mp u.2).2.some_mem.2⟩
  have hle := Fintype.card_le_of_injective f fun u v huv ↦ Subtype.ext <| by_contra fun hne ↦ by
    have heq : (Finset.mem_filter.mp u.2).2.some = (Finset.mem_filter.mp v.2).2.some :=
      congrArg Subtype.val huv
    exact Set.disjoint_left.mp (hdisj hne) (Finset.mem_filter.mp u.2).2.some_mem.1
      (heq ▸ (Finset.mem_filter.mp v.2).2.some_mem.1)
  rwa [Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hX] at hle

private lemma branch_subsingleton_of_two_compl {X : Set V} (hX : X.ncard = 3)
    {Bu : Set V} {c d : V} (hcd : c ≠ d) (hcX : c ∈ X) (hdX : d ∈ X)
    (hc : c ∉ Bu) (hd : d ∉ Bu) : (Bu ∩ X).Subsingleton := by
  classical
  by_contra hnot; rw [Set.not_subsingleton_iff] at hnot
  obtain ⟨a, ⟨haB, haX⟩, b, ⟨hbB, hbX⟩, hab⟩ := hnot
  have ha_cd : a ∉ ({b, c, d} : Finset V) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hab, fun h ↦ hc (h ▸ haB), fun h ↦ hd (h ▸ haB)⟩
  have hb_cd : b ∉ ({c, d} : Finset V) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h ↦ hc (h ▸ hbB), fun h ↦ hd (h ▸ hbB)⟩
  have hle := Set.ncard_le_ncard (show (({a, b, c, d} : Finset V) : Set V) ⊆ X from fun x hx ↦ by
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption) (Set.finite_of_ncard_ne_zero (by omega))
  rw [Set.ncard_coe_finset, Finset.card_insert_of_notMem ha_cd, Finset.card_insert_of_notMem hb_cd,
    Finset.card_pair hcd, hX] at hle; omega

private lemma branch_subsingleton_of_T3 {W : Type} [Fintype W] {X : Set V}
    (hX : X.ncard = 3) {B : W → Set V} (hdisj : Pairwise fun u v ↦ Disjoint (B u) (B v))
    [DecidablePred fun u : W ↦ (B u ∩ X).Nonempty]
    (hT3 : (Finset.univ.filter fun u : W ↦ (B u ∩ X).Nonempty).card = 3)
    (u : W) : (B u ∩ X).Subsingleton := by
  classical
  let T := Finset.univ.filter fun w : W ↦ (B w ∩ X).Nonempty
  have h2le : 2 ≤ (T.erase u).card := by
    by_cases hu : u ∈ T <;> [rw [Finset.card_erase_of_mem hu, hT3];
      (rw [Finset.erase_eq_of_notMem hu, hT3]; decide)]
  obtain ⟨u₁, hu₁, u₂, hu₂, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < (T.erase u).card)
  obtain ⟨c, hcB, hcX⟩ := (Finset.mem_filter.mp (Finset.erase_subset _ _ hu₁)).2
  obtain ⟨d, hdB, hdX⟩ := (Finset.mem_filter.mp (Finset.erase_subset _ _ hu₂)).2
  exact branch_subsingleton_of_two_compl hX
    (fun h ↦ Set.disjoint_left.mp (hdisj h12) hcB (by rw [h]; exact hdB)) hcX hdX
    (fun h ↦ Set.disjoint_left.mp (hdisj (Finset.mem_erase.mp hu₁).1.symm) h hcB)
    (fun h ↦ Set.disjoint_left.mp (hdisj (Finset.mem_erase.mp hu₂).1.symm) h hdB)

private lemma isMinor_of_addCliqueOn_subsingleton {W : Type} {G : SimpleGraph V} {X : Set V}
    {H : SimpleGraph W} {B : W → Set V} (hB : IsMinorModel H (addCliqueOn G X) B)
    (hss : ∀ w, (B w ∩ X).Subsingleton)
    (hedge : ∀ ⦃u v⦄, H.Adj u v → ∀ x ∈ B u, ∀ y ∈ B v, (addCliqueOn G X).Adj x y → G.Adj x y) :
    IsMinor H G := by
  refine ⟨B, hB.nonempty, fun w ↦ ?_, fun _ _ hne ↦ hB.disjoint hne, fun {u v} hadj ↦ ?_⟩
  · rw [connected_iff]; obtain ⟨x₀, hx₀⟩ := hB.nonempty w
    refine ⟨fun ⟨a, haB⟩ ⟨b, hbB⟩ ↦ ?_, ⟨⟨x₀, hx₀⟩⟩⟩
    obtain ⟨r⟩ := (hB.connected w).preconnected ⟨a, haB⟩ ⟨b, hbB⟩
    have hwalk : ∀ {x y : B w}, ((addCliqueOn G X).induce (B w)).Walk x y →
        (G.induce (B w)).Reachable x y := fun {x y} p ↦ by
      induction p with | nil => exact Reachable.refl _ | @cons x y z hxy _ ih =>
        exact hxy.elim (fun hG ↦ (show (G.induce (B w)).Adj x y from hG).reachable.trans ih)
          fun ⟨hne, hxX, hyX⟩ ↦ (hne (hss w ⟨x.2, hxX⟩ ⟨y.2, hyX⟩)).elim
    exact hwalk r
  · obtain ⟨x, hxB, y, hyB, hG'⟩ := hB.exists_adj hadj
    exact ⟨x, hxB, y, hyB, hedge hadj x hxB y hyB hG'⟩

private lemma collapseSide_isMinor_of_card_le_two {W : Type} [Fintype W]
    {G : SimpleGraph V} {X : Set V} (hX : X.ncard = 3)
    {H₁ : (G.induce Xᶜ).ConnectedComponent} {H : SimpleGraph W} {B : W → Set V}
    (hB : IsMinorModel H (addCliqueOn G X) B) (hsub : ∀ u, B u ⊆ X ∪ compVerts G X H₁)
    [DecidablePred fun u : W ↦ (B u ∩ X).Nonempty]
    (hT2 : (Finset.univ.filter fun u : W ↦ (B u ∩ X).Nonempty).card ≤ 2)
    (hnotG : ¬ IsMinor H G) : IsMinor H (collapseSide G X H₁) := by
  classical
  let T := Finset.univ.filter fun u : W ↦ (B u ∩ X).Nonempty; have hT_le2 : T.card ≤ 2 := hT2
  have hnot_T : ∀ {u}, u ∉ T → B u ∩ X = ∅ := fun hu ↦
    Set.not_nonempty_iff_eq_empty.mp fun h ↦ hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have hedge_miss : ∀ {u v}, (u ∉ T ∨ v ∉ T) →
      ∀ x ∈ B u, ∀ y ∈ B v, (addCliqueOn G X).Adj x y → G.Adj x y := fun huv x hx y hy h ↦
    h.elim id fun ⟨_, hxX, hyX⟩ ↦ huv.elim
      (fun hu ↦ (Set.eq_empty_iff_forall_notMem.mp (hnot_T hu) x ⟨hx, hxX⟩).elim)
      (fun hv ↦ (Set.eq_empty_iff_forall_notMem.mp (hnot_T hv) y ⟨hy, hyX⟩).elim)
  by_cases hT0 : T.card = 0
  · rw [Finset.card_eq_zero] at hT0
    exact (hnotG (isMinor_of_addCliqueOn_subsingleton hB
      (fun w ↦ by rw [hnot_T (by rw [hT0]; exact Finset.notMem_empty w)]; simp)
      fun {u _} _ ↦ hedge_miss (Or.inl (by rw [hT0]; exact Finset.notMem_empty u)))).elim
  · have hex : ∃ u₀ ∈ T, ∀ u ≠ u₀, (B u ∩ X).Subsingleton := by
      by_cases hns : ∃ u₀ ∈ T, ¬ (B u₀ ∩ X).Subsingleton
      · obtain ⟨u₀, hu₀T, hu₀⟩ := hns; rw [Set.not_subsingleton_iff] at hu₀
        obtain ⟨c, ⟨hcB, hcX⟩, d, ⟨hdB, hdX⟩, hcd⟩ := hu₀
        exact ⟨u₀, hu₀T, fun u hne ↦ branch_subsingleton_of_two_compl hX hcd hcX hdX
          (fun h ↦ Set.disjoint_left.mp (hB.disjoint hne) h hcB)
          (fun h ↦ Set.disjoint_left.mp (hB.disjoint hne) h hdB)⟩
      · push Not at hns; obtain ⟨u₀, hu₀T⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
        exact ⟨u₀, hu₀T, fun u _ ↦
          if hu : u ∈ T then hns u hu else by rw [hnot_T hu]; exact Set.subsingleton_empty⟩
    obtain ⟨u₀, hu₀T, hss_rest⟩ := hex
    refine ⟨_, minorModel_collapseSide_attachNone hB hsub u₀ (Finset.mem_filter.mp hu₀T).2
      hss_rest fun u v hadjH ↦ ?_⟩
    by_cases hu : u = u₀; · exact Or.inl hu
    by_cases hv : v = u₀; · exact Or.inr (Or.inl hv)
    right; right
    by_cases huT : u ∈ T; swap; · exact hedge_miss (Or.inl huT)
    by_cases hvT : v ∈ T; swap; · exact hedge_miss (Or.inr hvT)
    have hcard3 : ({u₀, u, v} : Finset W).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [Ne.symm hu, Ne.symm hv]),
        Finset.card_pair (H.ne_of_adj hadjH)]
    have hle := Finset.card_le_card (show {u₀, u, v} ⊆ T from fun w hw ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> assumption)
    omega

private lemma collapseSide_not_isMinor_K5 {G : SimpleGraph V} {X : Set V} (hX : X.ncard = 3)
    (hwpG : G.IsWagnerPlanar) {H₁ : (G.induce Xᶜ).ConnectedComponent}
    (hwp : (collapseSide G X H₁).IsWagnerPlanar) {B : Fin 5 → Set V}
    (hB : IsMinorModel (completeGraph (Fin 5)) (addCliqueOn G X) B)
    (hsub : ∀ u, B u ⊆ X ∪ compVerts G X H₁) : False := by
  classical
  let T := Finset.univ.filter fun u : Fin 5 ↦ (B u ∩ X).Nonempty
  have hT_le : T.card ≤ 3 := branch_meet_X_card_le_three hX (fun _ _ hne ↦ hB.disjoint hne)
  by_cases hT3 : T.card = 3
  · have hss_all := branch_subsingleton_of_T3 hX (fun _ _ hne ↦ hB.disjoint hne) hT3
    let eT : Fin 3 ≃ T := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hT3])).symm
    let eC : Fin 2 ≃ ↥(Finset.univ \ T) := (Fintype.equivFinOfCardEq (by
      rw [Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ,
        Fintype.card_fin, hT3])).symm
    let idx : Fin 3 ⊕ Fin 3 → Option (Fin 5)
      | .inl i => some (eT i).1 | .inr 0 => some (eC 0).1
      | .inr 1 => some (eC 1).1 | .inr 2 => none
    let S := X ∪ compVerts G X H₁
    let M : Fin 3 ⊕ Fin 3 → Set (Option S) := fun w ↦
      match idx w with | none => {none} | some u => Bopt S B u
    have hTC_ne : ∀ (i : Fin 3) (j : Fin 2), (eT i).1 ≠ (eC j).1 := fun i j h ↦
      (Finset.mem_sdiff.mp (eC j).2).2 (h ▸ (eT i).2)
    have hC01_ne : (eC 0).1 ≠ (eC 1).1 := fun h ↦ absurd (eC.injective (Subtype.ext h)) (by decide)
    have hidx_inj : Function.Injective idx := by
      rintro (i | j) (i' | j') h <;> dsimp only [idx] at h
      · exact congrArg Sum.inl (eT.injective (Subtype.ext (Option.some.inj h)))
      · fin_cases j' <;> first | cases h | exact (hTC_ne i _ (Option.some.inj h)).elim
      · fin_cases j <;> first | cases h | exact (hTC_ne i' _ (Option.some.inj h).symm).elim
      · fin_cases j <;> fin_cases j' <;> first | rfl | cases h |
          exact (hC01_ne (Option.some.inj h)).elim | exact (hC01_ne (Option.some.inj h).symm).elim
    apply hwp.not_isMinor_completeBipartiteGraph_fin3
    refine ⟨M, fun w ↦ ?_, fun w ↦ ?_, fun w₁ w₂ hne ↦ ?_, fun {w₁ w₂} hadj ↦ ?_⟩
    · dsimp only [M]; cases idx w
      · exact ⟨none, rfl⟩
      · rename_i u; obtain ⟨x, hx⟩ := hB.nonempty u; exact ⟨some ⟨x, hsub u hx⟩, ⟨_, hx, rfl⟩⟩
    · dsimp only [M]; cases idx w
      · rw [connected_iff]; exact ⟨fun ⟨_, ha⟩ ⟨_, hb⟩ ↦ by subst ha; subst hb; rfl, ⟨⟨none, rfl⟩⟩⟩
      · exact collapseSide_induce_subsingleton B _ (hsub _) (hB.nonempty _) (hB.connected _)
          (hss_all _)
    · dsimp only [M]; rw [Set.disjoint_left]; intro z hz1 hz2
      cases h1 : idx w₁ <;> cases h2 : idx w₂ <;> rw [h1] at hz1 <;> rw [h2] at hz2
      · exact hne (hidx_inj (h1.trans h2.symm))
      · rcases hz1 with rfl; rcases hz2 with ⟨_, _, hs⟩; cases hs
      · rcases hz2 with rfl; rcases hz1 with ⟨_, _, hs⟩; cases hs
      · rename_i u₁ u₂; rcases hz1 with ⟨a, ha, rfl⟩; rcases hz2 with ⟨b, hb, hs⟩
        obtain rfl := Option.some.inj hs; exact Set.disjoint_left.mp
          (hB.disjoint fun h ↦ hne (hidx_inj (h1.trans ((congrArg some h).trans h2.symm)))) ha hb
    · have hedge_TC : ∀ (i : Fin 3) (j : Fin 2), ∃ x ∈ Bopt S B (eT i).1,
          ∃ y ∈ Bopt S B (eC j).1, (collapseSide G X H₁).Adj x y := fun i j ↦ by
        have hC_miss : B (eC j).1 ∩ X = ∅ := Set.not_nonempty_iff_eq_empty.mp fun h ↦
          (Finset.mem_sdiff.mp (eC j).2).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        obtain ⟨x, hx, y, hy, hG'⟩ := hB.exists_adj (hTC_ne i j)
        exact ⟨some ⟨x, hsub _ hx⟩, ⟨_, hx, rfl⟩, some ⟨y, hsub _ hy⟩, ⟨_, hy, rfl⟩,
          hG'.elim id fun ⟨_, _, hyX⟩ ↦
            (Set.eq_empty_iff_forall_notMem.mp hC_miss y ⟨hy, hyX⟩).elim⟩
      rcases w₁ with i | j <;> rcases w₂ with j' | i' <;> dsimp only [M, idx]
      · simp at hadj
      · fin_cases i'
        · exact hedge_TC i 0
        · exact hedge_TC i 1
        · obtain ⟨x, hxB, hxX⟩ := (Finset.mem_filter.mp (eT i).2).2
          exact ⟨some ⟨x, hsub _ hxB⟩, ⟨_, hxB, rfl⟩, none, rfl, hxX⟩
      · fin_cases j
        · obtain ⟨x, hx, y, hy, hA⟩ := hedge_TC j' 0; exact ⟨y, hy, x, hx, hA.symm⟩
        · obtain ⟨x, hx, y, hy, hA⟩ := hedge_TC j' 1; exact ⟨y, hy, x, hx, hA.symm⟩
        · obtain ⟨y, hyB, hyX⟩ := (Finset.mem_filter.mp (eT j').2).2
          exact ⟨none, rfl, some ⟨y, hsub _ hyB⟩, ⟨_, hyB, rfl⟩, hyX⟩
      · simp at hadj
  · exact hwp.not_isMinor_completeGraph_fin5 (collapseSide_isMinor_of_card_le_two hX hB hsub
      (show T.card ≤ 2 by omega) hwpG.not_isMinor_completeGraph_fin5)

private lemma collapseSide_not_isMinor_K33 {G : SimpleGraph V} {X : Set V} (hX : X.ncard = 3)
    (hwpG : G.IsWagnerPlanar) {H₁ : (G.induce Xᶜ).ConnectedComponent}
    (hwp : (collapseSide G X H₁).IsWagnerPlanar) {B : Fin 3 ⊕ Fin 3 → Set V}
    (hB : IsMinorModel (completeBipartiteGraph (Fin 3) (Fin 3)) (addCliqueOn G X) B)
    (hsub : ∀ u, B u ⊆ X ∪ compVerts G X H₁) : False := by
  classical
  let T := Finset.univ.filter fun u : Fin 3 ⊕ Fin 3 ↦ (B u ∩ X).Nonempty
  have hT_le : T.card ≤ 3 := branch_meet_X_card_le_three hX (fun _ _ hne ↦ hB.disjoint hne)
  by_cases hT3 : T.card = 3
  · have hss_all := branch_subsingleton_of_T3 hX (fun _ _ hne ↦ hB.disjoint hne) hT3
    have hsplit : (T.filter (·.isLeft)).card + (T.filter (·.isRight)).card = 3 := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun u _ h1 h2 ↦ by
        cases u <;> simp_all), show T.filter (·.isLeft) ∪ T.filter (·.isRight) = T from by
        ext u; simp only [Finset.mem_union, Finset.mem_filter]; cases u <;> simp, hT3]
    have hnot_T : ∀ {u}, u ∉ T → B u ∩ X = ∅ := fun hu ↦
      Set.not_nonempty_iff_eq_empty.mp fun h ↦ hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hpick : ∀ (p : Fin 3 ⊕ Fin 3 → Bool), (T.filter fun w ↦ p w = true).card ≤ 1 →
        (∀ u v, (completeBipartiteGraph (Fin 3) (Fin 3)).Adj u v → p u = true ∨ p v = true) →
        ∃ u₀ ∈ T, ∀ ⦃u v⦄, (completeBipartiteGraph (Fin 3) (Fin 3)).Adj u v →
          u = u₀ ∨ v = u₀ ∨ u ∉ T ∨ v ∉ T := fun p hp hadjp ↦ by
      have huniq : ∃ u₀ ∈ T, ∀ w ∈ T, p w = true → w = u₀ := by
        by_cases hS : (T.filter fun w ↦ p w = true).Nonempty
        · obtain ⟨u₀, hu₀⟩ := hS
          exact ⟨u₀, (Finset.mem_filter.mp hu₀).1, fun w hw hpw ↦
            Finset.card_le_one.mp hp w (Finset.mem_filter.mpr ⟨hw, hpw⟩) u₀ hu₀⟩
        · obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
          exact ⟨u₀, hu₀, fun w hw hpw ↦ False.elim (hS ⟨w, Finset.mem_filter.mpr ⟨hw, hpw⟩⟩)⟩
      obtain ⟨u₀, hu₀T, hu₀p⟩ := huniq; refine ⟨u₀, hu₀T, fun u v hadj ↦ ?_⟩
      by_cases hu : u = u₀; · exact Or.inl hu
      by_cases hv : v = u₀; · exact Or.inr (Or.inl hv)
      exact Or.inr (Or.inr ((hadjp u v hadj).elim (fun h ↦ Or.inl fun hT ↦ hu (hu₀p u hT h))
        fun h ↦ Or.inr fun hT ↦ hv (hu₀p v hT h)))
    obtain ⟨u₀, hu₀T, hcond⟩ := (by omega :
        (T.filter (·.isLeft)).card ≤ 1 ∨ (T.filter (·.isRight)).card ≤ 1).elim
      (fun hL ↦ hpick Sum.isLeft hL fun u v _ ↦ by cases u <;> cases v <;> simp_all)
      fun hR ↦ hpick Sum.isRight hR fun u v _ ↦ by cases u <;> cases v <;> simp_all
    exact hwp.not_isMinor_completeBipartiteGraph_fin3
      ⟨_, minorModel_collapseSide_attachNone hB hsub u₀ (Finset.mem_filter.mp hu₀T).2
        (fun u _ ↦ hss_all u) fun u v hadj ↦ by
          rcases hcond hadj with rfl | rfl | hu | hv
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr fun x hx y hy h ↦ h.elim id fun ⟨_, hxX, _⟩ ↦
              (Set.eq_empty_iff_forall_notMem.mp (hnot_T hu) x ⟨hx, hxX⟩).elim)
          · exact Or.inr (Or.inr fun x hx y hy h ↦ h.elim id fun ⟨_, _, hyX⟩ ↦
              (Set.eq_empty_iff_forall_notMem.mp (hnot_T hv) y ⟨hy, hyX⟩).elim)⟩
  · exact hwp.not_isMinor_completeBipartiteGraph_fin3 (collapseSide_isMinor_of_card_le_two hX hB
      hsub (show T.card ≤ 2 by omega) hwpG.not_isMinor_completeBipartiteGraph_fin3)

private lemma minorModel_K33_inr_X_absurd {G : SimpleGraph V} {X : Set V}
    (hX : X.ncard = 3) (hwp : G.IsWagnerPlanar) {B : Fin 3 ⊕ Fin 3 → Set V}
    (hB : IsMinorModel (completeBipartiteGraph (Fin 3) (Fin 3)) (addCliqueOn G X) B)
    (hinr : ∀ j : Fin 3, (B (.inr j) ∩ X).Nonempty) : False := by
  classical
  let q : Fin 3 → V := fun j ↦ (hinr j).some
  have hqB : ∀ j, q j ∈ B (.inr j) := fun j ↦ (hinr j).some_mem.1
  have hq_inj : Function.Injective q := fun i j h ↦ by_contra fun hne ↦
    Set.disjoint_left.mp (hB.disjoint (Sum.inr_injective.ne hne)) (hqB i) (h ▸ hqB j)
  have hrange_eq : Set.range q = X := Set.eq_of_subset_of_ncard_le
    (fun _ ⟨j, hj⟩ ↦ hj ▸ (hinr j).some_mem.2)
    (by rw [Set.ncard_range_of_injective hq_inj, Nat.card_fin, hX])
    (Set.finite_of_ncard_ne_zero (by omega))
  have hmiss_inl : ∀ i : Fin 3, B (.inl i) ∩ X = ∅ := fun i ↦
    Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hxB, hxX⟩ ↦ by
      rw [← hrange_eq] at hxX; obtain ⟨j, rfl⟩ := hxX
      exact Set.disjoint_left.mp (hB.disjoint (by simp)) hxB (hqB j)
  have hss_all : ∀ w, (B w ∩ X).Subsingleton := by
    rintro (i | j)
    · rw [hmiss_inl i]; exact Set.subsingleton_empty
    · intro x ⟨hxB, hxX⟩ y ⟨hyB, hyX⟩; rw [← hrange_eq] at hxX hyX
      obtain ⟨jx, rfl⟩ := hxX; obtain ⟨jy, rfl⟩ := hyX
      have hj : ∀ {k}, q k ∈ B (.inr j) → k = j := fun hk ↦ by_contra fun hne ↦
        Set.disjoint_left.mp (hB.disjoint (Sum.inr_injective.ne hne)) (hqB _) hk
      rw [hj hxB, hj hyB]
  apply hwp.not_isMinor_completeBipartiteGraph_fin3
  refine isMinor_of_addCliqueOn_subsingleton hB hss_all fun {u v} hadj x hxB y hyB hG' ↦ ?_
  refine hG'.elim id fun ⟨_, hxX, hyX⟩ ↦ ?_
  rcases u with i | j <;> rcases v with i' | j' <;> simp at hadj
  · exact (Set.eq_empty_iff_forall_notMem.mp (hmiss_inl i) x ⟨hxB, hxX⟩).elim
  · exact (Set.eq_empty_iff_forall_notMem.mp (hmiss_inl i') y ⟨hyB, hyX⟩).elim

private lemma split_sides_or_witness {W : Type} {G : SimpleGraph V} {X : Set V}
    {H₁ H₂ : (G.induce Xᶜ).ConnectedComponent}
    (hpart : ∀ v : V, v ∈ X ∨ v ∈ compVerts G X H₁ ∨ v ∈ compVerts G X H₂) {B : W → Set V}
    (hn1 : ¬ ∀ u, (B u ∩ (X ∪ compVerts G X H₁)).Nonempty)
    (hn2 : ¬ ∀ u, (B u ∩ (X ∪ compVerts G X H₂)).Nonempty) :
    ∃ u₀ v₀, B u₀ ⊆ compVerts G X H₂ ∧ B v₀ ⊆ compVerts G X H₁ := by
  push Not at hn1 hn2; obtain ⟨u₀, hu₀⟩ := hn1; obtain ⟨v₀, hv₀⟩ := hn2
  refine ⟨u₀, v₀, fun x hx ↦ mem_compVerts_of_not_mem hpart
      fun hxS ↦ (Set.eq_empty_iff_forall_notMem.mp hu₀ x ⟨hx, hxS⟩).elim,
    fun y hy ↦ (hpart y).elim
      (fun h ↦ (Set.eq_empty_iff_forall_notMem.mp hv₀ y ⟨hy, Or.inl h⟩).elim)
      fun h ↦ h.elim id fun h2 ↦
        (Set.eq_empty_iff_forall_notMem.mp hv₀ y ⟨hy, Or.inr h2⟩).elim⟩

private lemma split_minor_K33_absurd {G : SimpleGraph V} {X : Set V}
    (hX : X.ncard = 3) (hwp : G.IsWagnerPlanar)
    {H₁ H₂ : (G.induce Xᶜ).ConnectedComponent} (hH : H₁ ≠ H₂)
    (hpart : ∀ v : V, v ∈ X ∨ v ∈ compVerts G X H₁ ∨ v ∈ compVerts G X H₂)
    {B : Fin 3 ⊕ Fin 3 → Set V}
    (hB : IsMinorModel (completeBipartiteGraph (Fin 3) (Fin 3)) (addCliqueOn G X) B)
    {u₀ v₀ : Fin 3 ⊕ Fin 3} (hu₀2 : B u₀ ⊆ compVerts G X H₂) (hv₀1 : B v₀ ⊆ compVerts G X H₁) :
    False := by
  have hno_edge : ∀ {u v}, B u ⊆ compVerts G X H₂ → B v ⊆ compVerts G X H₁ →
      ¬ (completeBipartiteGraph (Fin 3) (Fin 3)).Adj u v := fun hu2 hv1 hadjH ↦ by
    obtain ⟨x, hx, y, hy, hadj⟩ := hB.exists_adj hadjH
    exact not_adj_compVerts hH.symm (hu2 hx) (hv1 hy) hadj
  have hmeet_X : ∀ {w : Fin 3 ⊕ Fin 3}, (completeBipartiteGraph (Fin 3) (Fin 3)).Adj u₀ w →
      (completeBipartiteGraph (Fin 3) (Fin 3)).Adj v₀ w → (B w ∩ X).Nonempty := fun hw1 hw2 ↦ by
    obtain ⟨a, ha, x₂, hx₂, hadj2⟩ := hB.exists_adj hw1
    obtain ⟨b, hb, x₁, hx₁, hadj1⟩ := hB.exists_adj hw2
    by_cases hx₂X : x₂ ∈ X; · exact ⟨x₂, hx₂, hx₂X⟩
    by_cases hx₁X : x₁ ∈ X; · exact ⟨x₁, hx₁, hx₁X⟩
    have hx₁S : x₁ ∈ X ∪ compVerts G X H₁ := Or.inr <|
      (hpart x₁).elim (fun h ↦ (hx₁X h).elim) fun h ↦ h.elim id fun h2 ↦
        (not_adj_compVerts hH (hv₀1 hb) h2 hadj1).elim
    have hx₂S : x₂ ∉ X ∪ compVerts G X H₁ := fun h ↦ h.elim hx₂X
      fun h1 ↦ not_adj_compVerts hH.symm (hu₀2 ha) h1 hadj2
    obtain ⟨p⟩ := (hB.connected _).preconnected ⟨x₂, hx₂⟩ ⟨x₁, hx₁⟩
    obtain ⟨z, hzX, _⟩ := exists_first_exit_walk hH hpart p hx₂S hx₁S; exact ⟨z.1, z.2, hzX⟩
  rcases u₀ with i₀ | j₀ <;> rcases v₀ with i₁ | j₁
  · exact minorModel_K33_inr_X_absurd hX hwp hB fun j ↦ hmeet_X (by simp) (by simp)
  · exact hno_edge hu₀2 hv₀1 (by simp)
  · exact hno_edge hu₀2 hv₀1 (by simp)
  · have hswap_inj : Function.Injective (Sum.swap : Fin 3 ⊕ Fin 3 → Fin 3 ⊕ Fin 3) :=
      fun a b h ↦ by cases a <;> cases b <;> simp_all
    exact minorModel_K33_inr_X_absurd hX hwp
      ⟨fun w ↦ hB.nonempty _, fun w ↦ hB.connected _, fun _ _ hne ↦ hB.disjoint (hswap_inj.ne hne),
        fun {u v} _ ↦ hB.exists_adj (by cases u <;> cases v <;> simp_all)⟩
      fun i ↦ hmeet_X (by simp) (by simp)

/-- **Lemma `\ref{3connseptriangle}` (planarity part, `main.tex:1032-1040`)**: if `G` is finite,
topologically planar, and `3`-vertex-connected, and `X` is a separating `3`-set, then
`addCliqueOn G X` is topologically planar. -/
theorem addCliqueOn_cut_isTopologicallyPlanar [Finite V] {G : SimpleGraph V}
    (hpl : G.IsTopologicallyPlanar) (hconn : G.IsVertexConnected 3) {X : Set V}
    (hX : X.ncard = 3) (hnc : ¬ (G.induce Xᶜ).Connected) :
    (addCliqueOn G X).IsTopologicallyPlanar := by
  classical
  rw [isTopologicallyPlanar_iff_isWagnerPlanar] at hpl ⊢
  have h2 := obs2_ncard_components_eq_two_of_planar_cut
    ((isTopologicallyPlanar_iff_isWagnerPlanar G).mpr hpl) hconn (le_refl 3) hX hnc
  let _ : Fintype (G.induce Xᶜ).ConnectedComponent := Fintype.ofFinite _
  let e : Fin 2 ≃ (G.induce Xᶜ).ConnectedComponent :=
    (Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card, h2])).symm
  let H₁ := e 0; let H₂ := e 1
  have hH : H₁ ≠ H₂ := e.injective.ne (by decide)
  have hpart : ∀ v : V, v ∈ X ∨ v ∈ compVerts G X H₁ ∨ v ∈ compVerts G X H₂ := fun v ↦ by
    by_cases hv : v ∈ X; · exact Or.inl hv
    · rcases e.surjective ((G.induce Xᶜ).connectedComponentMk ⟨v, hv⟩) with ⟨i, hi⟩
      fin_cases i
      · exact Or.inr (Or.inl ⟨hv, hi.symm⟩)
      · exact Or.inr (Or.inr ⟨hv, hi.symm⟩)
  have hpart_swap : ∀ v : V, v ∈ X ∨ v ∈ compVerts G X H₂ ∨ v ∈ compVerts G X H₁ := fun v ↦ by
    rcases hpart v with h | h | h <;> tauto
  have hwp1 := isWagnerPlanar_collapseSide hpl hconn hX hnc hH
  have hwp2 := isWagnerPlanar_collapseSide hpl hconn hX hnc hH.symm
  rw [isWagnerPlanar_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨B, hB⟩
    by_cases h1 : ∀ u, (B u ∩ (X ∪ compVerts G X H₁)).Nonempty
    · exact collapseSide_not_isMinor_K5 hX hpl hwp1 (minorModel_restrict_side hH hpart hB h1)
        fun _ ↦ Set.inter_subset_right
    · by_cases h2' : ∀ u, (B u ∩ (X ∪ compVerts G X H₂)).Nonempty
      · exact collapseSide_not_isMinor_K5 hX hpl hwp2
          (minorModel_restrict_side hH.symm hpart_swap hB h2') fun _ ↦ Set.inter_subset_right
      · obtain ⟨u₀, v₀, hu₀2, hv₀1⟩ := split_sides_or_witness hpart h1 h2'
        have hne : u₀ ≠ v₀ := fun h ↦ by
          subst h; obtain ⟨x, hx⟩ := hB.nonempty u₀
          exact Set.disjoint_left.mp (disjoint_compVerts hH) (hv₀1 hx) (hu₀2 hx)
        obtain ⟨x, hx, y, hy, hadj⟩ := hB.exists_adj hne
        exact not_adj_compVerts hH.symm (hu₀2 hx) (hv₀1 hy) hadj
  · rintro ⟨B, hB⟩
    by_cases h1 : ∀ u, (B u ∩ (X ∪ compVerts G X H₁)).Nonempty
    · exact collapseSide_not_isMinor_K33 hX hpl hwp1 (minorModel_restrict_side hH hpart hB h1)
        fun _ ↦ Set.inter_subset_right
    · by_cases h2' : ∀ u, (B u ∩ (X ∪ compVerts G X H₂)).Nonempty
      · exact collapseSide_not_isMinor_K33 hX hpl hwp2
          (minorModel_restrict_side hH.symm hpart_swap hB h2') fun _ ↦ Set.inter_subset_right
      · obtain ⟨u₀, v₀, hu₀2, hv₀1⟩ := split_sides_or_witness hpart h1 h2'
        exact split_minor_K33_absurd hX hpl hH hpart hB hu₀2 hv₀1

end CutPlanarity

/-! ### 3. $P_5^{\mathrm{ind}}$-Freeness Preservation (`main.tex:1042-1049`) -/

section CutPathFiveFree
variable {V : Type*}

private def pathGraphFiveRev : pathGraph 5 ≃g pathGraph 5 where
  toFun := Fin.rev; invFun := Fin.rev; left_inv := Fin.rev_rev; right_inv := Fin.rev_rev
  map_rel_iff' := by
    intro i j; have hi := i.isLt; have hj := j.isLt
    change (pathGraph 5).Adj (Fin.rev i) (Fin.rev j) ↔ (pathGraph 5).Adj i j
    simp only [pathGraph_adj, Fin.val_rev]; omega

private def mkPathGraph {G : SimpleGraph V} {n : ℕ} (v : Fin n → V)
    (hne_lt : ∀ i j : Fin n, i.1 < j.1 → v i ≠ v j)
    (hadj : ∀ i j : Fin n, i.1 + 1 = j.1 → G.Adj (v i) (v j))
    (hnadj : ∀ i j : Fin n, i.1 + 1 < j.1 → ¬ G.Adj (v i) (v j)) : pathGraph n ↪g G where
  toFun := v
  inj' := fun a b hab ↦ by_contra fun hne ↦ (lt_or_gt_of_ne (Fin.val_ne_of_ne hne)).elim
    (fun h ↦ hne_lt a b h hab) fun h ↦ hne_lt b a h hab.symm
  map_rel_iff' := by
    intro a b; change G.Adj (v a) (v b) ↔ (pathGraph n).Adj a b
    rcases lt_trichotomy a.1 b.1 with hab | hab | hab
    · exact if h1 : a.1 + 1 = b.1 then iff_of_true (hadj a b h1) (pathGraph_adj.mpr (Or.inl h1))
        else iff_of_false (hnadj a b (by omega)) (by rw [pathGraph_adj]; omega)
    · rw [Fin.ext hab]; exact iff_of_false (G.loopless.irrefl _) (by rw [pathGraph_adj]; omega)
    · exact if h1 : b.1 + 1 = a.1 then
          iff_of_true (hadj b a h1).symm (pathGraph_adj.mpr (Or.inr h1))
        else iff_of_false (fun h ↦ hnadj b a (by omega) h.symm) (by rw [pathGraph_adj]; omega)

private def mkPathFive {G : SimpleGraph V} (v₀ v₁ v₂ v₃ v₄ : V)
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h04 : v₀ ≠ v₄) (h12 : v₁ ≠ v₂)
    (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄) (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h34 : v₃ ≠ v₄)
    (e01 : G.Adj v₀ v₁) (e12 : G.Adj v₁ v₂) (e23 : G.Adj v₂ v₃) (e34 : G.Adj v₃ v₄)
    (n02 : ¬ G.Adj v₀ v₂) (n03 : ¬ G.Adj v₀ v₃) (n04 : ¬ G.Adj v₀ v₄)
    (n13 : ¬ G.Adj v₁ v₃) (n14 : ¬ G.Adj v₁ v₄) (n24 : ¬ G.Adj v₂ v₄) : pathGraph 5 ↪g G :=
  let v : Fin 5 → V := fun i ↦ match i.1 with | 0 => v₀ | 1 => v₁ | 2 => v₂ | 3 => v₃ | _ => v₄
  mkPathGraph v
    (fun ⟨i, hi⟩ ⟨j, hj⟩ hij ↦ by
      change i < j at hij
      rcases i with _ | _ | _ | _ | i
      · rcases (by omega : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl <;>
          [exact h01; exact h02; exact h03; exact h04]
      · rcases (by omega : j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl <;>
          [exact h12; exact h13; exact h14]
      · rcases (by omega : j = 3 ∨ j = 4) with rfl | rfl <;> [exact h23; exact h24]
      · obtain rfl : j = 4 := by omega
        exact h34
      · omega)
    (fun ⟨i, hi⟩ ⟨j, hj⟩ hij ↦ by
      obtain rfl : j = i + 1 := hij.symm
      rcases i with _ | _ | _ | _ | i <;> [exact e01; exact e12; exact e23; exact e34; omega])
    (fun ⟨i, hi⟩ ⟨j, hj⟩ hij ↦ by
      change i + 1 < j at hij
      rcases i with _ | _ | _ | i
      · rcases (by omega : j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl <;>
          [exact n02; exact n03; exact n04]
      · rcases (by omega : j = 3 ∨ j = 4) with rfl | rfl <;> [exact n13; exact n14]
      · obtain rfl : j = 4 := by omega
        exact n24
      · omega)

private def mkPathFour {G : SimpleGraph V} (v₀ v₁ v₂ v₃ : V)
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃)
    (h23 : v₂ ≠ v₃) (e01 : G.Adj v₀ v₁) (e12 : G.Adj v₁ v₂) (e23 : G.Adj v₂ v₃)
    (n02 : ¬ G.Adj v₀ v₂) (n03 : ¬ G.Adj v₀ v₃) (n13 : ¬ G.Adj v₁ v₃) : pathGraph 4 ↪g G :=
  let v : Fin 4 → V := fun i ↦ match i.1 with | 0 => v₀ | 1 => v₁ | 2 => v₂ | _ => v₃
  mkPathGraph v
    (fun ⟨i, hi⟩ ⟨j, hj⟩ hij ↦ by
      change i < j at hij
      rcases i with _ | _ | _ | i
      · rcases (by omega : j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl <;>
          [exact h01; exact h02; exact h03]
      · rcases (by omega : j = 2 ∨ j = 3) with rfl | rfl <;> [exact h12; exact h13]
      · obtain rfl : j = 3 := by omega
        exact h23
      · omega)
    (fun ⟨i, hi⟩ ⟨j, hj⟩ hij ↦ by
      obtain rfl : j = i + 1 := hij.symm
      rcases i with _ | _ | _ | i <;> [exact e01; exact e12; exact e23; omega])
    (fun ⟨i, hi⟩ ⟨j, hj⟩ hij ↦ by
      change i + 1 < j at hij
      rcases i with _ | _ | i
      · rcases (by omega : j = 2 ∨ j = 3) with rfl | rfl <;> [exact n02; exact n03]
      · obtain rfl : j = 3 := by omega
        exact n13
      · omega)

private lemma hasInducedPathInto_of_shift {G : SimpleGraph V} {X : Set V}
    (f : pathGraph 5 ↪g addCliqueOn G X) (s l : ℕ) (hl : 2 ≤ l) (hsl : s + l ≤ 5)
    (hc : ∀ i : Fin l, 0 < i.1 → f ⟨s + i.1, by omega⟩ ∈ Xᶜ) :
    HasInducedPathInto G X (f ⟨s, by omega⟩)
      ((G.induce Xᶜ).connectedComponentMk
        ⟨f ⟨s + 1, by omega⟩, hc ⟨1, by omega⟩ Nat.zero_lt_one⟩) l := by
  let v : Fin l → V := fun i ↦ f ⟨s + i.1, by omega⟩
  let p := mkPathGraph v
    (fun i j hij heq ↦
      hij.ne (by have := congrArg Fin.val (f.injective heq); dsimp only at this; omega))
    (fun i j hij ↦ by
      have hadj : (pathGraph 5).Adj ⟨s + i.1, by omega⟩ ⟨s + j.1, by omega⟩ :=
        pathGraph_adj.mpr (Or.inl (by dsimp; omega))
      exact (f.map_rel_iff.mpr hadj).elim id fun ⟨_, _, hjX⟩ ↦ (hc j (by omega) hjX).elim)
    (fun i j hij hG ↦ by
      have hadj := f.map_rel_iff.mp (le_addCliqueOn G X hG)
      rw [pathGraph_adj] at hadj; dsimp only at hadj; omega)
  have hcomp : ∀ k (hk : 1 ≤ k) (hkl : k < l),
      (G.induce Xᶜ).connectedComponentMk ⟨v ⟨k, hkl⟩, hc ⟨k, hkl⟩ hk⟩ =
      (G.induce Xᶜ).connectedComponentMk
        ⟨f ⟨s + 1, by omega⟩, hc ⟨1, by omega⟩ Nat.zero_lt_one⟩ := by
    intro k hk hkl; induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le hk with h1 | hgt
      · obtain rfl : k = 0 := by omega
        rfl
      · have hk1 : 1 ≤ k := by omega
        have hadj : (G.induce Xᶜ).Adj ⟨v ⟨k, by omega⟩, hc ⟨k, by omega⟩ hk1⟩
            ⟨v ⟨k + 1, hkl⟩, hc ⟨k + 1, hkl⟩ hk⟩ :=
          p.map_rel_iff.mpr (pathGraph_adj.mpr (Or.inl rfl))
        exact (ConnectedComponent.sound hadj.reachable.symm).trans (ih hk1 (by omega))
  rw [hasInducedPathInto_iff]
  exact ⟨by omega, p, rfl, fun i hi ↦ ⟨hc i hi, hcomp i.1 hi i.isLt⟩⟩

private lemma exists_other_comp {G : SimpleGraph V} {X : Set V}
    (hnc : ¬ (G.induce Xᶜ).Connected) (H : (G.induce Xᶜ).ConnectedComponent) :
    ∃ H' : (G.induce Xᶜ).ConnectedComponent, H' ≠ H := by
  classical
  obtain ⟨a₀, _⟩ := H.exists_rep; let _ : Nonempty (Xᶜ : Set V) := ⟨a₀⟩
  have hnp : ¬ (G.induce Xᶜ).Preconnected := fun hp ↦ hnc ⟨hp⟩
  simp only [Preconnected, not_forall] at hnp; obtain ⟨a, b, hnr⟩ := hnp
  by_cases ha : (G.induce Xᶜ).connectedComponentMk a = H
  · exact ⟨(G.induce Xᶜ).connectedComponentMk b,
      fun hb ↦ hnr (ConnectedComponent.exact (ha.trans hb.symm))⟩
  · exact ⟨(G.induce Xᶜ).connectedComponentMk a, ha⟩

/-- **Lemma `\ref{3connseptriangle}` (`P_5^ind`-freeness part, `main.tex:1042-1049`)**: if `G` is
`3`-vertex-connected and `P_5^ind`-free, and `X` is a separating `3`-set, then `addCliqueOn G X`
is also `P_5^ind`-free. -/
theorem addCliqueOn_cut_isInducedSubgraphFree_pathFive {G : SimpleGraph V}
    (hconn : G.IsVertexConnected 3) (hfree : G.IsInducedSubgraphFree (pathGraph 5))
    {X : Set V} (hX : X.ncard = 3) (hnc : ¬ (G.induce Xᶜ).Connected) :
    (addCliqueOn G X).IsInducedSubgraphFree (pathGraph 5) := by
  classical
  rintro ⟨f₀⟩
  have hbad : ∃ a b : Fin 5, a.1 + 1 = b.1 ∧ ¬ G.Adj (f₀ a) (f₀ b) := by
    by_contra hnone; push Not at hnone
    apply hfree; refine ⟨⟨f₀.toEmbedding, fun {a b} ↦ ?_⟩⟩
    change G.Adj (f₀ a) (f₀ b) ↔ (pathGraph 5).Adj a b
    refine ⟨fun h ↦ f₀.map_rel_iff.mp (le_addCliqueOn G X h), fun h ↦ ?_⟩
    rw [pathGraph_adj] at h; exact h.elim (fun h1 ↦ hnone a b h1) fun h1 ↦ (hnone b a h1).symm
  obtain ⟨a', b', ha'b', hnadj'⟩ := hbad
  have hex_norm : ∃ (f : pathGraph 5 ↪g addCliqueOn G X) (i₀ j₀ : Fin 5),
      i₀.1 + 1 = j₀.1 ∧ (i₀ = 0 ∨ i₀ = 1) ∧ ¬ G.Adj (f i₀) (f j₀) := by
    by_cases ha2 : a'.1 ≤ 1
    · exact ⟨f₀, a', b', ha'b', by omega, hnadj'⟩
    · refine ⟨pathGraphFiveRev.toRelEmbedding.trans f₀, pathGraphFiveRev b',
        pathGraphFiveRev a', ?_, ?_, ?_⟩
      · change b'.rev.1 + 1 = a'.rev.1; simp only [Fin.val_rev]; omega
      · change b'.rev = 0 ∨ b'.rev = 1; simp only [Fin.ext_iff, Fin.val_rev]; omega
      · intro h; simp only [RelEmbedding.coe_trans, Function.comp_apply,
          RelIso.coe_toRelEmbedding] at h
        change G.Adj (f₀ b'.rev.rev) (f₀ a'.rev.rev) at h
        rw [Fin.rev_rev, Fin.rev_rev] at h; exact hnadj' h.symm
  obtain ⟨f, i₀, j₀, hij₀, hi₀_le, hnadj⟩ := hex_norm
  have hf_adj_G' : (addCliqueOn G X).Adj (f i₀) (f j₀) :=
    f.map_rel_iff.mpr (pathGraph_adj.mpr (Or.inl hij₀))
  have hi₀_X : f i₀ ∈ X := hf_adj_G'.elim (fun hG ↦ (hnadj hG).elim) fun ⟨_, h, _⟩ ↦ h
  have hj₀_X : f j₀ ∈ X := hf_adj_G'.elim (fun hG ↦ (hnadj hG).elim) fun ⟨_, _, h⟩ ↦ h
  have hcompl : ∀ k : Fin 5, k ≠ i₀ → k ≠ j₀ → f k ∈ Xᶜ := fun k hki hkj hkX ↦ by
    have ha1 := f.map_rel_iff.mp (Or.inr ⟨fun h ↦ hki (f.injective h), hkX, hi₀_X⟩)
    have ha2 := f.map_rel_iff.mp (Or.inr ⟨fun h ↦ hkj (f.injective h), hkX, hj₀_X⟩)
    rw [pathGraph_adj] at ha1 ha2; omega
  have hG_edge : ∀ a b : Fin 5, (pathGraph 5).Adj a b →
      (a ≠ i₀ ∧ a ≠ j₀) ∨ (b ≠ i₀ ∧ b ≠ j₀) → G.Adj (f a) (f b) := fun a b hab hside ↦
    (f.map_rel_iff.mpr hab).elim id fun ⟨_, haX, hbX⟩ ↦ hside.elim
      (fun ⟨h1, h2⟩ ↦ (hcompl a h1 h2 haX).elim) fun ⟨h1, h2⟩ ↦ (hcompl b h1 h2 hbX).elim
  have hG_nadj : ∀ a b : Fin 5, ¬ (pathGraph 5).Adj a b → ¬ G.Adj (f a) (f b) := fun a b hn hG ↦
    hn (f.map_rel_iff.mp (le_addCliqueOn G X hG))
  rcases hi₀_le with rfl | rfl
  · have hj0 : j₀ = 1 := Fin.ext hij₀.symm; subst hj0
    exact obs4_no_indPathFour_from_cut hfree hconn (by decide) hX hnc _ hj₀_X
      (hasInducedPathInto_of_shift f 1 4 (by decide) (by decide) fun i hi ↦
        hcompl ⟨1 + i.1, by omega⟩ (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
          (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega))
  · have hj0 : j₀ = 2 := Fin.ext hij₀.symm; subst hj0
    have hc0 : f 0 ∈ Xᶜ := hcompl 0 (by decide) (by decide)
    have hc3 : f 3 ∈ Xᶜ := hcompl 3 (by decide) (by decide)
    have e01 : G.Adj (f 0) (f 1) := hG_edge 0 1 (by decide) (Or.inl ⟨by decide, by decide⟩)
    have e23 : G.Adj (f 2) (f 3) := hG_edge 2 3 (by decide) (Or.inr ⟨by decide, by decide⟩)
    let H₀ := (G.induce Xᶜ).connectedComponentMk ⟨f 0, hc0⟩
    let H := (G.induce Xᶜ).connectedComponentMk ⟨f 3, hc3⟩
    by_cases hH0 : H₀ = H
    · obtain ⟨H', hH'⟩ := exists_other_comp hnc H
      let Q : ℕ → Prop := fun n ↦
        ∃ (w₁ w₂ : (Xᶜ : Set V)), (G.induce Xᶜ).connectedComponentMk w₁ = H' ∧
          (G.induce Xᶜ).connectedComponentMk w₂ = H' ∧ G.Adj (f 1) w₁.1 ∧ G.Adj (f 2) w₂.1 ∧
          ∃ q : (G.induce Xᶜ).Walk w₁ w₂, q.length = n
      have hexQ : ∃ n, Q n := by
        obtain ⟨a₀, ha₀H, ha₀⟩ :=
          obs1_cut_mem_exists_adj_component hconn (by decide) hX hnc H' hi₀_X
        obtain ⟨b₀, hb₀H, hb₀⟩ :=
          obs1_cut_mem_exists_adj_component hconn (by decide) hX hnc H' hj₀_X
        obtain ⟨q⟩ := ConnectedComponent.exact (ha₀H.trans hb₀H.symm)
        exact ⟨q.length, a₀, b₀, ha₀H, hb₀H, ha₀, hb₀, q, rfl⟩
      let n := Nat.find hexQ
      obtain ⟨w₁, w₂, hw₁H, hw₂H, hw₁, hw₂, q, hqlen⟩ := Nat.find_spec hexQ
      have hmin : ∀ {u₁ u₂ : (Xᶜ : Set V)} (q' : (G.induce Xᶜ).Walk u₁ u₂),
          (G.induce Xᶜ).connectedComponentMk u₁ = H' →
          (G.induce Xᶜ).connectedComponentMk u₂ = H' →
          G.Adj (f 1) u₁.1 → G.Adj (f 2) u₂.1 → n ≤ q'.length :=
        fun q' hu₁ hu₂ ha₁ ha₂ ↦ Nat.find_min' hexQ ⟨_, _, hu₁, hu₂, ha₁, ha₂, q', rfl⟩
      have hcomp_out : ∀ {z : (Xᶜ : Set V)}, (G.induce Xᶜ).connectedComponentMk z = H' →
          z.1 ≠ f 0 ∧ z.1 ≠ f 1 ∧ z.1 ≠ f 2 ∧ z.1 ≠ f 3 ∧
            ¬ G.Adj (f 0) z.1 ∧ ¬ G.Adj z.1 (f 3) := fun {z} hzH ↦
        ⟨fun h ↦ hH' (hzH.symm.trans ((congrArg _ (Subtype.ext h)).trans hH0)),
         fun h ↦ z.2 (h ▸ hi₀_X), fun h ↦ z.2 (h ▸ hj₀_X),
         fun h ↦ hH' (hzH.symm.trans (congrArg _ (Subtype.ext h))),
         fun h ↦ hH' (hzH.symm.trans ((ConnectedComponent.sound
           (show (G.induce Xᶜ).Adj ⟨f 0, hc0⟩ z from h).reachable).symm.trans hH0)),
         fun h ↦ hH' (hzH.symm.trans (ConnectedComponent.sound
           (show (G.induce Xᶜ).Adj z ⟨f 3, hc3⟩ from h).reachable))⟩
      have hfine : ∀ {a b : Fin 5}, a ≠ b → f a ≠ f b := fun h heq ↦ h (f.injective heq)
      cases q with
      | nil =>
        have ho := hcomp_out hw₁H
        exact hfree ⟨mkPathFive (f 0) (f 1) w₁.1 (f 2) (f 3) (hfine (by decide)) ho.1.symm
          (hfine (by decide)) (hfine (by decide)) ho.2.1.symm (hfine (by decide))
          (hfine (by decide)) ho.2.2.1 ho.2.2.2.1 (hfine (by decide)) e01 hw₁ hw₂.symm e23
          ho.2.2.2.2.1 (hG_nadj 0 2 (by decide)) (hG_nadj 0 3 (by decide)) hnadj
          (hG_nadj 1 3 (by decide)) ho.2.2.2.2.2⟩
      | @cons _ z _ hwz q' =>
        have hzH : (G.induce Xᶜ).connectedComponentMk z = H' :=
          (ConnectedComponent.sound hwz.reachable.symm).trans hw₁H
        cases q' with
        | nil =>
          change 1 = n at hqlen
          have ho1 := hcomp_out hw₁H; have ho2 := hcomp_out hzH
          have hn1w : ¬ G.Adj (f 1) w₂.1 := fun h ↦ by
            have := hmin (.nil : (G.induce Xᶜ).Walk w₂ w₂) hw₂H hw₂H h hw₂
            change _ ≤ 0 at this; omega
          have hn2w : ¬ G.Adj (f 2) w₁.1 := fun h ↦ by
            have := hmin (.nil : (G.induce Xᶜ).Walk w₁ w₁) hw₁H hw₁H hw₁ h
            change _ ≤ 0 at this; omega
          exact hfree ⟨mkPathFive (f 0) (f 1) w₁.1 w₂.1 (f 2) (hfine (by decide)) ho1.1.symm
            ho2.1.symm (hfine (by decide)) ho1.2.1.symm ho2.2.1.symm (hfine (by decide))
            (fun h ↦ hwz.ne (Subtype.ext h)) ho1.2.2.1 ho2.2.2.1 e01 hw₁ hwz hw₂.symm
            ho1.2.2.2.2.1 ho2.2.2.2.2.1 (hG_nadj 0 2 (by decide)) hn1w hnadj
            (fun h ↦ hn2w h.symm)⟩
        | @cons _ x₂ _ hzx₂ q2 =>
          have hx₂H : (G.induce Xᶜ).connectedComponentMk x₂ = H' :=
            (ConnectedComponent.sound hzx₂.reachable.symm).trans hzH
          have hn1z : ¬ G.Adj (f 1) z.1 := fun h ↦ by
            have := hmin (.cons hzx₂ q2) hzH hw₂H h hw₂
            simp only [Walk.length_cons] at hqlen this; omega
          have hn1x₂ : ¬ G.Adj (f 1) x₂.1 := fun h ↦ by
            have := hmin q2 hx₂H hw₂H h hw₂; simp only [Walk.length_cons] at hqlen; omega
          have hnw₁x₂ : ¬ G.Adj w₁.1 x₂.1 := fun h ↦ by
            have := hmin (.cons (show (G.induce Xᶜ).Adj w₁ x₂ from h) q2) hw₁H hw₂H hw₁ hw₂
            simp only [Walk.length_cons] at hqlen this; omega
          have hne_wx : w₁ ≠ x₂ := fun heq ↦ by
            have := hmin q2 hx₂H hw₂H (heq ▸ hw₁) hw₂; simp only [Walk.length_cons] at hqlen; omega
          let p4 := mkPathFour (f 1) w₁.1 z.1 x₂.1 (fun h ↦ w₁.2 (h ▸ hi₀_X))
            (fun h ↦ z.2 (h ▸ hi₀_X)) (fun h ↦ x₂.2 (h ▸ hi₀_X)) (fun h ↦ hwz.ne (Subtype.ext h))
            (fun h ↦ hne_wx (Subtype.ext h)) (fun h ↦ hzx₂.ne (Subtype.ext h))
            hw₁ hwz hzx₂ hn1z hn1x₂ hnw₁x₂
          have h4 : HasInducedPathInto G X (f 1) H' 4 := by
            rw [hasInducedPathInto_iff]; refine ⟨by decide, p4, rfl, fun i hi ↦ ?_⟩
            fin_cases i <;> [exact ((by decide : ¬ (0 < (0 : Fin 4).1)) hi).elim;
              exact ⟨w₁.2, hw₁H⟩; exact ⟨z.2, hzH⟩; exact ⟨x₂.2, hx₂H⟩]
          exact obs4_no_indPathFour_from_cut hfree hconn (by decide) hX hnc H' hi₀_X h4
    · have h3H := hasInducedPathInto_of_shift f 2 3 (by decide) (by decide) fun i hi ↦
        hcompl ⟨2 + i.1, by omega⟩ (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
          (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
      have h3H0 := obs6_exists_indPathThree_of_nonadj_component hfree hconn (by decide) hX hnc H₀
        hj₀_X (u := ⟨f 0, hc0⟩) rfl (fun h ↦ hG_nadj 0 2 (by decide) h.symm)
      exact obs5_not_indPathThree_both_components hfree hH0 hj₀_X ⟨h3H0, h3H⟩

/-- **Lemma `\ref{3connseptriangle}` (`main.tex:1032-1049`)**: if `G` is finite, topologically
planar, `3`-vertex-connected, and `P_5^ind`-free, and `X` is a separating `3`-set, then adding
all missing edges inside `X` preserves topological planarity and `P_5^ind`-freeness. -/
theorem addCliqueOn_cut_isTopologicallyPlanar_and_pathFiveFree [Finite V] {G : SimpleGraph V}
    (hpl : G.IsTopologicallyPlanar) (hconn : G.IsVertexConnected 3)
    (hfree : G.IsInducedSubgraphFree (pathGraph 5))
    {X : Set V} (hX : X.ncard = 3) (hnc : ¬ (G.induce Xᶜ).Connected) :
    (addCliqueOn G X).IsTopologicallyPlanar ∧
      (addCliqueOn G X).IsInducedSubgraphFree (pathGraph 5) :=
  ⟨addCliqueOn_cut_isTopologicallyPlanar hpl hconn hX hnc,
   addCliqueOn_cut_isInducedSubgraphFree_pathFive hconn hfree hX hnc⟩

end CutPathFiveFree

end Papers.arxiv_2604_25829
