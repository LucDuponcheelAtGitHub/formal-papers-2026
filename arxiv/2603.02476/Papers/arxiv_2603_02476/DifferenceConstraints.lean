module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Marie Favreau, Yan Gerard, Pascal
   Lafourcade, Léo Robert, "Lozenge Tiling by Computing Distances", arXiv:2603.02476,
   https://arxiv.org/abs/2603.02476. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_02476.AscendantDicut
import Mathlib.Order.Int.LeastGreatest

/-!
# Difference Constraint Graph `DC(R, X₁, X₂)`, Theorem `thm:dc`, and Absorbing Cycles

This module formalizes Sections 3.2 and 4.5 of *Lozenge Tiling by Computing Distances*
(`arXiv:2603.02476`, `main.tex:369-453, 881-958`):

- the weighted directed graph $DC(R, X_1, X_2)$ (`dcEdge`, `DCWalk`, `HasNegCycle`) with weights
  $+1$ on positive edges in $R^1$, $-1$ on negative edges in $\partial R \cup X_1 \cup X_2$, and
  $0$ on lateral pairs for $X_2$;
- the system of difference constraints `IsDCSolution` and the modulo-3 lattice height congruence
  `IsHeightCongruent`;
- a concrete counterexample (`thm_dc_unconstrained_counterexample`) showing that on the regular
  hexagon $\varhexagon_1$ with $X_1 = X_2 = \emptyset$, there are $2$ tilings but at least $4$
  distinct additive-constant classes of unconstrained integer solutions to $DC(\varhexagon_1,
  \emptyset, \emptyset)$, so no 1-to-1 correspondence holds without the modulo-3 lattice height
  congruence (see `README.md`, *Formalization Notes*);
- the sharp repaired **Theorem `thm:dc`** (`tilingEquivCongruentDC`, `main.tex:421-428, 936`):
  an exact bijection between solutions of `Tiling(R, X₁, X₂)` and additive-constant classes of
  mod-3-congruent integer solutions of $DC(R, X_1, X_2)$, together with the edge-difference
  reconstruction rule (`congruent_dc_edge_not_overlapped_iff`, `main.tex:430`);
- the flooring lemma (`nonempty_tiling_iff_nonempty_dc`) showing that unconstrained DC feasibility
  is nevertheless identical to tilability;
- the **Absorbing Cycles Corollary** (`tilable_iff_no_neg_cycle`, `main.tex:947-952`), proved
  for arbitrary (finite or infinite) simply connected regions $R$ and arbitrary constraint sets
  $X_1 \subseteq R^1$, $X_2 \subseteq \mathrm{int}(R^1)$.

## Main definitions

- `Papers.arxiv_2603_02476.dcEdge` and `Papers.arxiv_2603_02476.DCWalk`: edges and weighted
  walks in $DC(R, X_1, X_2)$.
- `Papers.arxiv_2603_02476.HasNegCycle`: existence of a strictly negative-weight directed cycle.
- `Papers.arxiv_2603_02476.IsDCSolution` and `Papers.arxiv_2603_02476.IsHeightCongruent`:
  difference constraint solutions and Thurston's mod-3 height congruence.
- `Papers.arxiv_2603_02476.DCSolutionModConst` and
  `Papers.arxiv_2603_02476.CongruentDCSolutionModConst`: solutions modulo additive constants.

## Main results

- `Papers.arxiv_2603_02476.thm_dc_unconstrained_counterexample`: counterexample to the literal
  unconstrained bijection on $\varhexagon_1$.
- `Papers.arxiv_2603_02476.tilingEquivCongruentDC`: repaired Theorem `thm:dc`
  (`main.tex:421-428`).
- `Papers.arxiv_2603_02476.tilable_iff_no_neg_cycle`: Absorbing Cycles Corollary
  (`main.tex:947-952`).
-/

public section

namespace Papers.arxiv_2603_02476

/-! ### The weighted directed graph `DC(R, X₁, X₂)` -/

/-- Weighted directed edges of `DC(R, X₁, X₂)` (`main.tex:383-396`):
- `+1` on every positive edge in `R¹`,
- `-1` on the negative orientation of every edge in `∂R ∪ X₁ ∪ X₂` contained in `R¹`,
- `0` on both lateral edges `leftVertex ↔ rightVertex` of every interior edge in `X₂`. -/
@[expose] def dcEdge (R : Region) (X₁ X₂ : Set PosEdge) (u v : TriVertex) (w : ℤ) : Prop :=
  (∃ e ∈ R.edges, u = e.src ∧ v = e.tgt ∧ w = 1) ∨
  (∃ e ∈ R.boundaryEdges ∪ X₁ ∪ X₂, e ∈ R.edges ∧ u = e.tgt ∧ v = e.src ∧ w = -1) ∨
  (∃ e ∈ X₂, e ∈ R.intEdges ∧
    ((u = e.leftVertex ∧ v = e.rightVertex) ∨ (u = e.rightVertex ∧ v = e.leftVertex)) ∧ w = 0)

theorem dcEdge_src_mem {R : Region} {X₁ X₂ : Set PosEdge} {u v : TriVertex} {w : ℤ}
    (h : dcEdge R X₁ X₂ u v w) : u ∈ R.vertices := by
  rcases h with ⟨e, he, rfl, _, _⟩ | ⟨e, _, he, rfl, _, _⟩ | ⟨e, _, he, ⟨rfl, _⟩ | ⟨rfl, _⟩, _⟩
  · exact R.src_mem_vertices_of_mem_edges he
  · exact R.tgt_mem_vertices_of_mem_edges he
  · exact R.leftVertex_mem_vertices_of_mem_intEdges he
  · exact R.rightVertex_mem_vertices_of_mem_intEdges he

theorem dcEdge_tgt_mem {R : Region} {X₁ X₂ : Set PosEdge} {u v : TriVertex} {w : ℤ}
    (h : dcEdge R X₁ X₂ u v w) : v ∈ R.vertices := by
  rcases h with ⟨e, he, _, rfl, _⟩ | ⟨e, _, he, _, rfl, _⟩ | ⟨e, _, he, ⟨_, rfl⟩ | ⟨_, rfl⟩, _⟩
  · exact R.tgt_mem_vertices_of_mem_edges he
  · exact R.src_mem_vertices_of_mem_edges he
  · exact R.rightVertex_mem_vertices_of_mem_intEdges he
  · exact R.leftVertex_mem_vertices_of_mem_intEdges he

/-- Every edge `(u → v, w)` of `DC(R, X₁, X₂)` satisfies the modulo-3 congruence
`w ≡ v.baseHeight - u.baseHeight [ZMOD 3]`. -/
theorem dcEdge_weight_modEq {R : Region} {X₁ X₂ : Set PosEdge} {u v : TriVertex} {w : ℤ}
    (h : dcEdge R X₁ X₂ u v w) : w ≡ v.baseHeight - u.baseHeight [ZMOD 3] := by
  rcases h with ⟨e, _, rfl, rfl, rfl⟩ | ⟨e, _, _, rfl, rfl, rfl⟩ | ⟨e, _, _, hlr, rfl⟩
  · have hbh := TriVertex.baseHeight_step_modEq e.src e.dir
    rw [Int.modEq_iff_dvd] at hbh ⊢
    obtain ⟨k, hk⟩ := hbh
    exact ⟨-k, by simp only [PosEdge.tgt_eq_step] at hk ⊢; omega⟩
  · have hbh := TriVertex.baseHeight_step_modEq e.src e.dir
    rw [Int.modEq_iff_dvd] at hbh ⊢
    obtain ⟨k, hk⟩ := hbh
    exact ⟨k, by simp only [PosEdge.tgt_eq_step] at hk ⊢; omega⟩
  · have hbh := PosEdge.baseHeight_leftVertex_modEq_rightVertex e
    rw [Int.modEq_iff_dvd] at hbh ⊢
    obtain ⟨k, hk⟩ := hbh
    rcases hlr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨k, by omega⟩
    · exact ⟨-k, by omega⟩

/-- A directed walk in `DC(R, X₁, X₂)`. -/
inductive DCWalk (R : Region) (X₁ X₂ : Set PosEdge) : TriVertex → TriVertex → Type
  | nil (u : TriVertex) : DCWalk R X₁ X₂ u u
  | cons {u v z : TriVertex} {w : ℤ} (he : dcEdge R X₁ X₂ u v w)
      (p : DCWalk R X₁ X₂ v z) : DCWalk R X₁ X₂ u z

namespace DCWalk

/-- Total weight of a directed walk in `DC(R, X₁, X₂)`. -/
@[expose] def weight {R : Region} {X₁ X₂ : Set PosEdge} {u v : TriVertex} :
    DCWalk R X₁ X₂ u v → ℤ
  | .nil _ => 0
  | .cons (w := w) _ p => w + p.weight

/-- Concatenation of two walks in `DC(R, X₁, X₂)`. -/
@[expose] def append {R : Region} {X₁ X₂ : Set PosEdge} {u v z : TriVertex} :
    DCWalk R X₁ X₂ u v → DCWalk R X₁ X₂ v z → DCWalk R X₁ X₂ u z
  | .nil _, q => q
  | .cons he p, q => .cons he (p.append q)

@[simp] theorem weight_nil {R : Region} {X₁ X₂ : Set PosEdge} (u : TriVertex) :
    (DCWalk.nil u : DCWalk R X₁ X₂ u u).weight = 0 := rfl

@[simp] theorem weight_cons {R : Region} {X₁ X₂ : Set PosEdge} {u v z : TriVertex} {w : ℤ}
    (he : dcEdge R X₁ X₂ u v w) (p : DCWalk R X₁ X₂ v z) :
    (DCWalk.cons he p).weight = w + p.weight := rfl

@[simp] theorem weight_append {R : Region} {X₁ X₂ : Set PosEdge} {u v z : TriVertex}
    (p : DCWalk R X₁ X₂ u v) (q : DCWalk R X₁ X₂ v z) :
    (p.append q).weight = p.weight + q.weight := by
  induction p with
  | nil _ => simp [append]
  | cons he p ih => simp only [append, weight_cons, ih]; omega

theorem weight_modEq {R : Region} {X₁ X₂ : Set PosEdge} {u v : TriVertex}
    (p : DCWalk R X₁ X₂ u v) : p.weight ≡ v.baseHeight - u.baseHeight [ZMOD 3] := by
  induction p with
  | nil u => simp
  | @cons u v z w he p ih =>
    have hw := dcEdge_weight_modEq he
    rw [weight_cons]
    rw [Int.modEq_iff_dvd] at hw ih ⊢
    obtain ⟨k1, hk1⟩ := hw; obtain ⟨k2, hk2⟩ := ih
    exact ⟨k1 + k2, by omega⟩

end DCWalk

/-- `DC(R, X₁, X₂)` contains a cycle (closed walk) of strictly negative total weight. -/
@[expose] def HasNegCycle (R : Region) (X₁ X₂ : Set PosEdge) : Prop :=
  ∃ (u : TriVertex) (c : DCWalk R X₁ X₂ u u), u ∈ R.vertices ∧ c.weight < 0

/-- For any edge `e ∈ R¹`, there is a 2-step positive walk from `e.tgt` back to `e.src` in
`DC(R, X₁, X₂)`. -/
theorem dcWalk_rev_of_edge {R : Region} {X₁ X₂ : Set PosEdge} {e : PosEdge} (he : e ∈ R.edges) :
    Nonempty (DCWalk R X₁ X₂ e.tgt e.src) := by
  rcases he with hu | hd
  · have h1 : PosEdge.mk e.tgt e.dir.next ∈ R.edges := by
      rw [← TriFace.upTriangle_edge_next e]; exact R.edge_mem_edges_of_mem_triangles hu _
    have h2 : PosEdge.mk e.leftVertex e.dir.prev ∈ R.edges := by
      rw [← TriFace.upTriangle_edge_prev e]; exact R.edge_mem_edges_of_mem_triangles hu _
    have hl : e.leftVertex = (PosEdge.mk e.tgt e.dir.next).tgt := by
      rcases e with ⟨⟨a, b⟩, d⟩
      cases d <;> ext <;>
        simp [PosEdge.tgt_eq_step, PosEdge.leftVertex_eq_stepBack]
    have hs : e.src = (PosEdge.mk e.leftVertex e.dir.prev).tgt := by
      rcases e with ⟨⟨a, b⟩, d⟩
      cases d <;> ext <;>
        simp [PosEdge.tgt_eq_step, PosEdge.leftVertex_eq_stepBack]
    refine ⟨.cons (v := e.leftVertex) (w := 1) (Or.inl ⟨_, h1, rfl, hl, rfl⟩)
      (.cons (v := e.src) (w := 1) (Or.inl ⟨_, h2, rfl, hs, rfl⟩) (.nil _))⟩
  · have h1 : PosEdge.mk e.tgt e.dir.prev ∈ R.edges := by
      rw [← TriFace.downTriangle_edge_prev e]; exact R.edge_mem_edges_of_mem_triangles hd _
    have h2 : PosEdge.mk e.rightVertex e.dir.next ∈ R.edges := by
      rw [← TriFace.downTriangle_edge_next e]; exact R.edge_mem_edges_of_mem_triangles hd _
    have hr : e.rightVertex = (PosEdge.mk e.tgt e.dir.prev).tgt := by
      rcases e with ⟨⟨a, b⟩, d⟩
      cases d <;> ext <;>
        simp [PosEdge.tgt_eq_step, PosEdge.rightVertex_eq_stepBack]
    have hs : e.src = (PosEdge.mk e.rightVertex e.dir.next).tgt := by
      rcases e with ⟨⟨a, b⟩, d⟩
      cases d <;> ext <;>
        simp [PosEdge.tgt_eq_step, PosEdge.rightVertex_eq_stepBack]
    refine ⟨.cons (v := e.rightVertex) (w := 1) (Or.inl ⟨_, h1, rfl, hr, rfl⟩)
      (.cons (v := e.src) (w := 1) (Or.inl ⟨_, h2, rfl, hs, rfl⟩) (.nil _))⟩

/-- `DC(R, X₁, X₂)` is strongly connected on `R⁰` whenever `R` is edge-connected. -/
theorem dcWalk_of_gridWalk {R : Region} {X₁ X₂ : Set PosEdge} {u v : TriVertex}
    (p : GridWalk R u v) : Nonempty (DCWalk R X₁ X₂ u v) := by
  induction p with
  | nil u => exact ⟨.nil u⟩
  | cons s p ih =>
    obtain ⟨q⟩ := ih
    cases s with
    | fwd e he h1 h2 => subst h1; subst h2; exact ⟨.cons (Or.inl ⟨e, he, rfl, rfl, rfl⟩) q⟩
    | bwd e he h1 h2 =>
      subst h1; subst h2
      obtain ⟨r⟩ := dcWalk_rev_of_edge (X₁ := X₁) (X₂ := X₂) he
      exact ⟨r.append q⟩

/-! ### Difference constraint solutions, mod-3 congruence, and quotients -/

/-- A function `h : TriVertex → ℤ` satisfies the system of difference constraints induced by
`DC(R, X₁, X₂)` iff `h v - h u ≤ w` for every weighted edge `(u → v, w)`. -/
@[expose] def IsDCSolution (R : Region) (X₁ X₂ : Set PosEdge) (h : TriVertex → ℤ) : Prop :=
  ∀ u v w, dcEdge R X₁ X₂ u v w → h v - h u ≤ w

/-- Thurston's modulo-3 lattice height congruence on `R⁰`: `h v - h u ≡ v.baseHeight - u.baseHeight
[ZMOD 3]` for all `u, v ∈ R⁰`. -/
abbrev IsHeightCongruent (R : Region) (h : TriVertex → ℤ) : Prop :=
  ∀ u ∈ R.vertices, ∀ v ∈ R.vertices, h v - h u ≡ v.baseHeight - u.baseHeight [ZMOD 3]

/-- Equivalence of integer functions on `R⁰` up to a global additive constant. -/
@[expose] def SameUpToConst (R : Region) (h₁ h₂ : TriVertex → ℤ) : Prop :=
  ∃ c : ℤ, ∀ v ∈ R.vertices, h₂ v = h₁ v + c

theorem sameUpToConst_equivalence (R : Region) : Equivalence (SameUpToConst R) where
  refl h := ⟨0, fun _ _ => by omega⟩
  symm := fun ⟨c, hc⟩ => ⟨-c, fun v hv => by have := hc v hv; omega⟩
  trans := fun ⟨c₁, h1⟩ ⟨c₂, h2⟩ => ⟨c₁ + c₂, fun v hv => by
    have := h1 v hv; have := h2 v hv; omega⟩

/-- Setoid on unconstrained DC solutions modulo additive constants. -/
def dcSolutionSetoid (R : Region) (X₁ X₂ : Set PosEdge) :
    Setoid {h : TriVertex → ℤ // IsDCSolution R X₁ X₂ h} where
  r a b := SameUpToConst R a.1 b.1
  iseqv :=
    { refl := fun a => (sameUpToConst_equivalence R).refl a.1
      symm := fun h => (sameUpToConst_equivalence R).symm h
      trans := fun h1 h2 => (sameUpToConst_equivalence R).trans h1 h2 }

/-- Setoid on mod-3-congruent DC solutions modulo additive constants. -/
def congruentDCSolutionSetoid (R : Region) (X₁ X₂ : Set PosEdge) :
    Setoid {h : TriVertex → ℤ // IsDCSolution R X₁ X₂ h ∧ IsHeightCongruent R h} where
  r a b := SameUpToConst R a.1 b.1
  iseqv :=
    { refl := fun a => (sameUpToConst_equivalence R).refl a.1
      symm := fun h => (sameUpToConst_equivalence R).symm h
      trans := fun h1 h2 => (sameUpToConst_equivalence R).trans h1 h2 }

/-- Integer solutions of `DC(R, X₁, X₂)` up to an additive constant (unconstrained). -/
abbrev DCSolutionModConst (R : Region) (X₁ X₂ : Set PosEdge) : Type :=
  Quotient (dcSolutionSetoid R X₁ X₂)

/-- Mod-3-congruent integer solutions of `DC(R, X₁, X₂)` up to an additive constant. -/
abbrev CongruentDCSolutionModConst (R : Region) (X₁ X₂ : Set PosEdge) : Type :=
  Quotient (congruentDCSolutionSetoid R X₁ X₂)

theorem IsDCSolution.walk_le {R : Region} {X₁ X₂ : Set PosEdge} {h : TriVertex → ℤ}
    (hh : IsDCSolution R X₁ X₂ h) {u v : TriVertex} (p : DCWalk R X₁ X₂ u v) :
    h v - h u ≤ p.weight := by
  induction p with
  | nil u => simp
  | @cons u v z w he p ih =>
    have h1 := hh u v w he
    rw [DCWalk.weight_cons]
    omega

/-! ### Sharp Repair of Theorem `thm:dc` (`main.tex:421-428, 936`) -/

/-- Helper: given a congruent DC solution `h` on a nonempty region `R`, shift `h` by a constant
so that `h' v ≡ v.baseHeight [ZMOD 3]` for all `v ∈ R⁰`. -/
private theorem exists_normalized_congruent {R : Region} (hne : R.vertices.Nonempty)
    {h : TriVertex → ℤ} (hcong : IsHeightCongruent R h) :
    ∃ c : ℤ, ∀ v ∈ R.vertices, h v + c ≡ v.baseHeight [ZMOD 3] := by
  obtain ⟨v₀, hv₀⟩ := hne
  refine ⟨v₀.baseHeight - h v₀, fun v hv => ?_⟩
  have hm := hcong v₀ hv₀ v hv
  rw [Int.modEq_iff_dvd] at hm ⊢
  obtain ⟨k, hk⟩ := hm
  exact ⟨k, by omega⟩

/-- **Theorem `thm:dc` (repaired with mod-3 lattice height congruence, `main.tex:421-428, 936`)**:
For any simply connected region `R` and constraint sets `X₁ ⊆ R¹`, `X₂ ⊆ int(R¹)`, there is an
exact one-to-one correspondence between solutions of `Tiling(R, X₁, X₂)` and additive-constant
equivalence classes of mod-3-congruent integer functions `h : R⁰ → ℤ` satisfying the system of
difference constraints induced by `DC(R, X₁, X₂)`. -/
noncomputable def tilingEquivCongruentDC {R : Region} (hR : R.IsSimplyConnected)
    {X₁ X₂ : Set PosEdge} (hX₁ : X₁ ⊆ R.edges) (hX₂ : X₂ ⊆ R.intEdges) :
    TilingSolution R X₁ X₂ ≃ CongruentDCSolutionModConst R X₁ X₂ := by
  -- Forward map: tiling `T` ↦ equivalence class of its Thurston height function `h`.
  have hfwd_ex : ∀ T : TilingSolution R X₁ X₂,
      ∃ h : TriVertex → ℤ, IsDCSolution R X₁ X₂ h ∧ IsHeightCongruent R h ∧
        ∀ e ∈ R.edges, h e.tgt - h e.src = tilingCochain T.1 e := by
    intro T
    obtain ⟨bot, hbot, hproj⟩ := (tiling_isSolution_iff_dicut hR hX₁ hX₂ T.1).mp T.2
    have hbot0 : IsDicut (ascendantDigraph R) bot :=
      ⟨hbot.1, hbot.2.1, fun u v h => hbot.2.2 u v (Or.inl h)⟩
    set h := dicutMaxHeight hR.connected hbot0 with hh_def
    have hmod1 : ∀ v ∈ R.vertices, h v ≡ v.baseHeight [ZMOD 3] :=
      fun v hv => dicutMaxHeight_modEq hR.connected hbot0 hv
    have hcong : IsHeightCongruent R h := fun u hu v hv => (hmod1 v hv).sub (hmod1 u hu)
    obtain ⟨hpos, hneg0, hlat⟩ := dicutMaxHeight_constraints hR.connected hX₂ hbot
    have hdc : IsDCSolution R X₁ X₂ h := by
      intro u v w he
      rcases he with ⟨e, heR, rfl, rfl, rfl⟩ | ⟨e, heX, heR, rfl, rfl, rfl⟩ |
          ⟨e, he2, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, rfl⟩
      · exact hpos e heR
      · exact hneg0 e heX heR
      · have := hlat e he2; rw [← hh_def] at this; omega
      · have := hlat e he2; rw [← hh_def] at this; omega
    have hdiff : ∀ e ∈ R.edges, h e.tgt - h e.src = tilingCochain T.1 e := by
      intro e heR
      have hneg : ∀ e' ∈ R.boundaryEdges ∪ X₁ ∪ X₂, h e'.src - h e'.tgt ≤ -1 := fun e' he' =>
        hneg0 e' he' (by
          rcases he' with (hb | h1) | h2
          · exact R.boundaryEdges_subset_edges hb
          · exact hX₁ h1
          · exact R.intEdges_subset_edges (hX₂ h2))
      let hT' := tilingOfCongruentHeight hX₁ hX₂ hcong hpos hneg hlat
      -- `hT'.1.tiles = dicutProj R bot = T.1.tiles`!
      have htiles_eq : hT'.1.tiles = T.1.tiles := by
        rw [← hproj]
        ext e'
        dsimp only [hT']
        rw [mem_tilingOfCongruentHeight_tiles]
        simp only [mem_dicutProj_iff]
        constructor
        · rintro ⟨heR', hd'⟩
          refine ⟨heR', ?_⟩
          have hs := R.src_mem_vertices_of_mem_edges heR'
          have ht := R.tgt_mem_vertices_of_mem_edges heR'
          let cu : RegionCube R := ⟨e'.src.liftAtHeight (h e'.src), by simp [hs]⟩
          let cv : RegionCube R := ⟨cu.1.step e'.dir, by
            have hp : (cu.1.step e'.dir).proj = e'.tgt := by simp [cu, PosEdge.tgt_eq_step]
            simpa [hp] using ht⟩
          refine ⟨cu, cv, by simp [cu], rfl, ?_, ?_⟩
          · rw [mem_dicut_iff_height_le hR.connected hbot0, ← hh_def]
            simp [cu, TriVertex.height_liftAtHeight (hmod1 _ hs)]
          · rw [mem_dicut_iff_height_le hR.connected hbot0, ← hh_def]
            have hp : cv.1.proj = e'.tgt := by simp [cv, cu, PosEdge.tgt_eq_step]
            have hht : cv.1.height = h e'.src + 1 := by
              simp [cv, cu, TriVertex.height_liftAtHeight (hmod1 _ hs)]
            rw [hp, hht]; omega
        · rintro ⟨heR', cu, cv, hup, hvs, huin, hvout⟩
          rw [mem_dicut_iff_height_le hR.connected hbot0, ← hh_def] at huin hvout
          rw [hup] at huin
          rw [hvs, Cube.height_step, TriVertex.proj_step, hup] at hvout
          exact ⟨heR', (congruent_height_edge_eq_one_or_neg_two hcong hpos heR').resolve_left (by
            simp only [PosEdge.tgt_eq_step] at hvout ⊢; omega)⟩
      classical
      simp only [tilingCochain_eq_ite]
      split_ifs with hmem
      · rw [← htiles_eq] at hmem; exact hmem.2
      · refine (congruent_height_edge_eq_one_or_neg_two hcong hpos heR).resolve_right ?_
        intro h2; exact hmem (htiles_eq ▸ ⟨heR, h2⟩)
    exact ⟨h, hdc, hcong, hdiff⟩
  let toFun : TilingSolution R X₁ X₂ → CongruentDCSolutionModConst R X₁ X₂ :=
    fun T => Quotient.mk _ ⟨(hfwd_ex T).choose, (hfwd_ex T).choose_spec.1,
      (hfwd_ex T).choose_spec.2.1⟩
  let invFun : CongruentDCSolutionModConst R X₁ X₂ → TilingSolution R X₁ X₂ :=
    Quotient.lift
      (fun p => tilingOfCongruentHeight hX₁ hX₂ p.2.2
        (fun e he => p.2.1 e.src e.tgt 1 (Or.inl ⟨e, he, rfl, rfl, rfl⟩))
        (fun e he => p.2.1 e.tgt e.src (-1) (Or.inr (Or.inl ⟨e, he, by
          rcases he with (hb | h1) | h2
          · exact R.boundaryEdges_subset_edges hb
          · exact hX₁ h1
          · exact R.intEdges_subset_edges (hX₂ h2), rfl, rfl, rfl⟩)))
        (fun e he => by
          have h1 := p.2.1 e.leftVertex e.rightVertex 0
            (Or.inr (Or.inr ⟨e, he, hX₂ he, Or.inl ⟨rfl, rfl⟩, rfl⟩))
          have h2 := p.2.1 e.rightVertex e.leftVertex 0
            (Or.inr (Or.inr ⟨e, he, hX₂ he, Or.inr ⟨rfl, rfl⟩, rfl⟩))
          omega))
      (by
        rintro ⟨h₁, hdc1, hc1⟩ ⟨h₂, hdc2, hc2⟩ ⟨c, hc⟩
        dsimp only at hc
        apply Subtype.ext; apply Tiling.ext; ext e
        dsimp only
        rw [mem_tilingOfCongruentHeight_tiles, mem_tilingOfCongruentHeight_tiles]
        constructor <;> rintro ⟨heR, hd⟩
        · have hs := hc e.src (R.src_mem_vertices_of_mem_edges heR)
          have ht := hc e.tgt (R.tgt_mem_vertices_of_mem_edges heR)
          exact ⟨heR, by omega⟩
        · have hs := hc e.src (R.src_mem_vertices_of_mem_edges heR)
          have ht := hc e.tgt (R.tgt_mem_vertices_of_mem_edges heR)
          exact ⟨heR, by omega⟩)
  have hinv_tiles : ∀ (p : {h : TriVertex → ℤ // IsDCSolution R X₁ X₂ h ∧ IsHeightCongruent R h})
      (e : PosEdge),
      e ∈ (invFun (Quotient.mk _ p)).1.tiles ↔ e ∈ R.edges ∧ p.1 e.tgt - p.1 e.src = -2 :=
    fun _ _ => Iff.rfl
  refine ⟨toFun, invFun, ?_, ?_⟩
  · intro T
    apply Subtype.ext; apply Tiling.ext; ext e
    dsimp only [toFun]
    rw [hinv_tiles]
    have hdiff := (hfwd_ex T).choose_spec.2.2
    classical
    constructor
    · rintro ⟨heR, hd⟩
      dsimp only at hd
      have := hdiff e heR
      simp only [tilingCochain_eq_ite] at this
      split_ifs at this with hmem
      · exact hmem
      · exact absurd (hd.symm.trans this) (by decide)
    · intro hmem
      have heR := R.intEdges_subset_edges (T.1.subset_intEdges hmem)
      have := hdiff e heR
      simp only [tilingCochain_eq_ite, hmem, ↓reduceIte] at this
      exact ⟨heR, this⟩
  · intro q
    refine Quotient.inductionOn q fun ⟨h, hdc, hcong⟩ => ?_
    apply Quotient.sound
    change SameUpToConst R _ h
    have hdiff_to := (hfwd_ex (invFun (Quotient.mk _ ⟨h, hdc, hcong⟩))).choose_spec.2.2
    refine potential_unique_up_to_const hR ?_
    intro e heR
    rw [hdiff_to e heR]
    classical
    simp only [tilingCochain_eq_ite, hinv_tiles]
    have hpos : ∀ e' ∈ R.edges, h e'.tgt - h e'.src ≤ 1 :=
      fun e' he' => hdc e'.src e'.tgt 1 (Or.inl ⟨e', he', rfl, rfl, rfl⟩)
    split_ifs with hmem
    · exact hmem.2.symm
    · exact ((congruent_height_edge_eq_one_or_neg_two hcong hpos heR).resolve_right
        fun h2 => hmem ⟨heR, h2⟩).symm

/-- Edge reconstruction rule (`main.tex:430`): for a mod-3-congruent DC solution `h`, an edge
`e ∈ R¹` is a tile boundary (not overlapped by a lozenge) iff `|h e.tgt - h e.src| = 1`. -/
theorem congruent_dc_edge_not_overlapped_iff {R : Region} {X₁ X₂ : Set PosEdge}
    {h : TriVertex → ℤ} (hdc : IsDCSolution R X₁ X₂ h) (hcong : IsHeightCongruent R h)
    {e : PosEdge} (he : e ∈ R.edges) :
    h e.tgt - h e.src ≠ -2 ↔ |h e.tgt - h e.src| = 1 := by
  have hpos : ∀ e' ∈ R.edges, h e'.tgt - h e'.src ≤ 1 :=
    fun e' he' => hdc e'.src e'.tgt 1 (Or.inl ⟨e', he', rfl, rfl, rfl⟩)
  rcases congruent_height_edge_eq_one_or_neg_two hcong hpos he with h1 | h2
  · rw [h1]; decide
  · rw [h2]; decide

/-! ### Counterexample to literal unconstrained Theorem `thm:dc` on `⬡_1` -/

/-- The four integer height functions on `⬡_1` with boundary values `1, 2` and center value
`k ∈ {0, 1, 2, 3}` all satisfy `DC(⬡_1, ∅, ∅)`. -/
def hexOneCounterexampleHeight (k : ℤ) (v : TriVertex) : ℤ :=
  if v = ⟨0, 0⟩ then k
  else if v = ⟨1, 0⟩ ∨ v = ⟨0, 1⟩ ∨ v = ⟨-1, -1⟩ then 1
  else 2

theorem hexOneCounterexampleHeight_isDCSolution {k : ℤ} (hk0 : 0 ≤ k) (hk3 : k ≤ 3) :
    IsDCSolution (hexagon 1) ∅ ∅ (hexOneCounterexampleHeight k) := by
  intro u v w he
  rcases he with ⟨e, heR, rfl, rfl, rfl⟩ | ⟨e, heX, heR, rfl, rfl, rfl⟩ | ⟨e, he2, _, _, _⟩
  · rcases e with ⟨⟨a, b⟩, d⟩
    cases d <;>
    · simp only [Region.mem_edges_iff, PosEdge.upTriangle_e1, PosEdge.upTriangle_e2,
        PosEdge.upTriangle_e3, PosEdge.downTriangle_e1, PosEdge.downTriangle_e2,
        PosEdge.downTriangle_e3, mem_hexagon_up_iff, mem_hexagon_down_iff] at heR
      have hcases : (a = -1 ∧ b = -1) ∨ (a = -1 ∧ b = 0) ∨ (a = 0 ∧ b = -1) ∨
          (a = 0 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 1) := by omega
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [hexOneCounterexampleHeight] at heR ⊢ <;>
        omega
  · simp only [Set.union_empty] at heX
    rw [mem_hexagon_boundaryEdges_iff] at heX
    rcases heX with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ |
        ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ <;>
      · have hj0 : j = 0 := by omega
        subst hj0
        simp [hexOneCounterexampleHeight]
  · exact False.elim he2

/-- **Counterexample to the literal unconstrained bijection in Theorem `thm:dc`
(`main.tex:421-428`)**: on the regular hexagon `⬡_1` with `X₁ = X₂ = ∅` (which is finite,
bounded, simply connected, and satisfies all standing hypotheses), there are at most `2` lozenge
tilings (in fact exactly `2`), whereas `DC(⬡_1, ∅, ∅)` admits `4` pairwise distinct
additive-constant classes of integer solutions (`k = 0, 1, 2, 3`). Consequently, no bijection
`TilingSolution (hexagon 1) ∅ ∅ ≃ DCSolutionModConst (hexagon 1) ∅ ∅` exists. -/
theorem thm_dc_unconstrained_counterexample :
    IsEmpty (TilingSolution (hexagon 1) ∅ ∅ ≃ DCSolutionModConst (hexagon 1) ∅ ∅) := by
  refine ⟨fun e => ?_⟩
  -- Step 1: every tiling of `⬡_1` is uniquely determined by whether `⟨⟨0, 0⟩, .e1⟩ ∈ T.tiles`
  -- (empty cube vs full cube), so `TilingSolution (hexagon 1) ∅ ∅` injects into `Bool`!
  have htwo : ∀ T₁ T₂ T₃ : TilingSolution (hexagon 1) ∅ ∅,
      T₁ = T₂ ∨ T₁ = T₃ ∨ T₂ = T₃ := by
    -- Every tiling corresponds via `tilingEquivCongruentDC` to a congruent DC solution on `⬡_1`;
    -- normalizing `h (1, 0) = 1` forces all 6 boundary values and `h (0, 0) ∈ {0, 3}`!
    have hcong_k : ∀ k : ℤ, k ≡ 0 [ZMOD 3] →
        IsHeightCongruent (hexagon 1) (hexOneCounterexampleHeight k) := by
      intro k hk u hu v hv
      rw [mem_hexagon_vertices_iff le_rfl] at hu hv
      rcases u with ⟨ua, ub⟩; rcases v with ⟨va, vb⟩
      simp only [inHexagonVert_iff] at hu hv
      have hu7 : (ua = -1 ∧ ub = -1) ∨ (ua = -1 ∧ ub = 0) ∨ (ua = 0 ∧ ub = -1) ∨
          (ua = 0 ∧ ub = 0) ∨ (ua = 0 ∧ ub = 1) ∨ (ua = 1 ∧ ub = 0) ∨ (ua = 1 ∧ ub = 1) := by
            omega
      have hv7 : (va = -1 ∧ vb = -1) ∨ (va = -1 ∧ vb = 0) ∨ (va = 0 ∧ vb = -1) ∨
          (va = 0 ∧ vb = 0) ∨ (va = 0 ∧ vb = 1) ∨ (va = 1 ∧ vb = 0) ∨ (va = 1 ∧ vb = 1) := by
            omega
      simp only [Int.ModEq] at hk ⊢
      rcases hu7 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hv7 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [hexOneCounterexampleHeight, TriVertex.baseHeight_eq_add] <;> omega
    have hcong0 : IsHeightCongruent (hexagon 1) (hexOneCounterexampleHeight 0) :=
      hcong_k 0 (by decide)
    have hcong3 : IsHeightCongruent (hexagon 1) (hexOneCounterexampleHeight 3) :=
      hcong_k 3 (by decide)
    have hval : ∀ T : TilingSolution (hexagon 1) ∅ ∅,
        let q := tilingEquivCongruentDC (hexagon_isSimplyConnected le_rfl)
          (Set.empty_subset _) (Set.empty_subset _) T
        q = Quotient.mk _ ⟨hexOneCounterexampleHeight 0,
            hexOneCounterexampleHeight_isDCSolution (by omega) (by omega), hcong0⟩ ∨
        q = Quotient.mk _ ⟨hexOneCounterexampleHeight 3,
            hexOneCounterexampleHeight_isDCSolution (by omega) (by omega), hcong3⟩ := by
      intro T
      set q := tilingEquivCongruentDC (hexagon_isSimplyConnected le_rfl)
        (Set.empty_subset _) (Set.empty_subset _) T
      refine Quotient.inductionOn q fun ⟨h, hdc, hcong⟩ => ?_
      -- Compute differences along the 6 boundary edges of `⬡_1`
      have hb_eq : ∀ b ∈ (hexagon 1).boundaryEdges, h b.tgt - h b.src = 1 := by
        intro b hb
        have h1 := hdc b.src b.tgt 1 (Or.inl ⟨b, hb.1, rfl, rfl, rfl⟩)
        have h2 := hdc b.tgt b.src (-1) (Or.inr (Or.inl ⟨b, Or.inl (Or.inl hb), hb.1, rfl, rfl,
          rfl⟩))
        omega
      have hb1 : h ⟨0, -1⟩ - h ⟨-1, -1⟩ = 1 := by
        simpa using hb_eq ⟨⟨-1, -1⟩, .e1⟩
          ((mem_hexagon_boundaryEdges_iff 1 _).mpr (Or.inl ⟨0, by decide, by simp⟩))
      have hb2 : h ⟨1, 1⟩ - h ⟨0, 1⟩ = 1 := by
        simpa using hb_eq ⟨⟨0, 1⟩, .e1⟩
          ((mem_hexagon_boundaryEdges_iff 1 _).mpr (Or.inr (Or.inl ⟨0, by decide, by simp⟩)))
      have hb3 : h ⟨-1, 0⟩ - h ⟨-1, -1⟩ = 1 := by
        simpa using hb_eq ⟨⟨-1, -1⟩, .e2⟩
          ((mem_hexagon_boundaryEdges_iff 1 _).mpr
            (Or.inr (Or.inr (Or.inl ⟨0, by decide, by simp⟩))))
      have hb4 : h ⟨1, 1⟩ - h ⟨1, 0⟩ = 1 := by
        simpa using hb_eq ⟨⟨1, 0⟩, .e2⟩
          ((mem_hexagon_boundaryEdges_iff 1 _).mpr
            (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, by decide, by simp⟩)))))
      have hb5 : h ⟨0, -1⟩ - h ⟨1, 0⟩ = 1 := by
        simpa using hb_eq ⟨⟨1, 0⟩, .e3⟩
          ((mem_hexagon_boundaryEdges_iff 1 _).mpr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, by decide, by simp⟩))))))
      have hb6 : h ⟨-1, 0⟩ - h ⟨0, 1⟩ = 1 := by
        simpa using hb_eq ⟨⟨0, 1⟩, .e3⟩
          ((mem_hexagon_boundaryEdges_iff 1 _).mpr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨0, by decide, by simp⟩))))))
      have hi1 : h ⟨1, 0⟩ - h ⟨0, 0⟩ ≤ 1 :=
        hdc ⟨0, 0⟩ ⟨1, 0⟩ 1 (Or.inl ⟨⟨⟨0, 0⟩, .e1⟩,
          Or.inl (by simp [mem_hexagon_up_iff]), rfl, rfl, rfl⟩)
      have hi2 : h ⟨0, 0⟩ - h ⟨1, 1⟩ ≤ 1 :=
        hdc ⟨1, 1⟩ ⟨0, 0⟩ 1 (Or.inl ⟨⟨⟨1, 1⟩, .e3⟩,
          Or.inl (by simp [mem_hexagon_up_iff]),
          rfl, by simp, rfl⟩)
      have hm := hcong ⟨1,
        0⟩ ((mem_hexagon_vertices_iff le_rfl _).mpr (by simp [inHexagonVert_iff]))
        ⟨0, 0⟩ ((mem_hexagon_vertices_iff le_rfl _).mpr (by simp [inHexagonVert_iff]))
      rw [Int.modEq_iff_dvd] at hm
      obtain ⟨m, hm⟩ := hm
      simp only [TriVertex.baseHeight_eq_add] at hm
      have hc_cases : h ⟨0, 0⟩ - h ⟨1, 0⟩ = -1 ∨ h ⟨0, 0⟩ - h ⟨1, 0⟩ = 2 := by omega
      rcases hc_cases with hc0 | hc3
      · left
        apply Quotient.sound
        refine ⟨1 - h ⟨1, 0⟩, fun v hv => ?_⟩
        rw [mem_hexagon_vertices_iff le_rfl] at hv
        rcases v with ⟨a, b⟩
        simp only [inHexagonVert_iff] at hv
        have hvs : (a = -1 ∧ b = -1) ∨ (a = -1 ∧ b = 0) ∨ (a = 0 ∧ b = -1) ∨
            (a = 0 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 1) := by omega
        rcases hvs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp [hexOneCounterexampleHeight] <;> omega
      · right
        apply Quotient.sound
        refine ⟨1 - h ⟨1, 0⟩, fun v hv => ?_⟩
        rw [mem_hexagon_vertices_iff le_rfl] at hv
        rcases v with ⟨a, b⟩
        simp only [inHexagonVert_iff] at hv
        have hvs : (a = -1 ∧ b = -1) ∨ (a = -1 ∧ b = 0) ∨ (a = 0 ∧ b = -1) ∨
            (a = 0 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 1) := by omega
        rcases hvs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp [hexOneCounterexampleHeight] <;> omega
    intro T₁ T₂ T₃
    let eqv := tilingEquivCongruentDC (hexagon_isSimplyConnected le_rfl)
      (Set.empty_subset (hexagon 1).edges) (Set.empty_subset (hexagon 1).intEdges)
    rcases hval T₁ with h1 | h1 <;> rcases hval T₂ with h2 | h2 <;> rcases hval T₃ with h3 | h3
    · exact Or.inl (eqv.injective (h1.trans h2.symm))
    · exact Or.inl (eqv.injective (h1.trans h2.symm))
    · exact Or.inr (Or.inl (eqv.injective (h1.trans h3.symm)))
    · exact Or.inr (Or.inr (eqv.injective (h2.trans h3.symm)))
    · exact Or.inr (Or.inr (eqv.injective (h2.trans h3.symm)))
    · exact Or.inr (Or.inl (eqv.injective (h1.trans h3.symm)))
    · exact Or.inl (eqv.injective (h1.trans h2.symm))
    · exact Or.inl (eqv.injective (h1.trans h2.symm))
  -- Step 2: construct 3 (in fact 4) pairwise distinct classes in `DCSolutionModConst (hexagon 1) ∅
  -- ∅`
  let q0 : DCSolutionModConst (hexagon 1) ∅ ∅ :=
    Quotient.mk _ ⟨hexOneCounterexampleHeight 0,
      hexOneCounterexampleHeight_isDCSolution (by omega) (by omega)⟩
  let q1 : DCSolutionModConst (hexagon 1) ∅ ∅ :=
    Quotient.mk _ ⟨hexOneCounterexampleHeight 1,
      hexOneCounterexampleHeight_isDCSolution (by omega) (by omega)⟩
  let q2 : DCSolutionModConst (hexagon 1) ∅ ∅ :=
    Quotient.mk _ ⟨hexOneCounterexampleHeight 2,
      hexOneCounterexampleHeight_isDCSolution (by omega) (by omega)⟩
  have hneq : ∀ (i j : ℤ), i ≠ j →
      (hi0 : 0 ≤ i) → (hi3 : i ≤ 3) → (hj0 : 0 ≤ j) → (hj3 : j ≤ 3) →
      (Quotient.mk (dcSolutionSetoid (hexagon 1) ∅ ∅)
        ⟨hexOneCounterexampleHeight i, hexOneCounterexampleHeight_isDCSolution hi0 hi3⟩) ≠
      (Quotient.mk (dcSolutionSetoid (hexagon 1) ∅ ∅)
        ⟨hexOneCounterexampleHeight j, hexOneCounterexampleHeight_isDCSolution hj0 hj3⟩) := by
    intro i j hij _ _ _ _ heq
    obtain ⟨c, hc⟩ := Quotient.exact heq
    have h0 := hc ⟨0, 0⟩ ((mem_hexagon_vertices_iff le_rfl _).mpr (by simp [inHexagonVert_iff]))
    have h1 := hc ⟨1, 0⟩ ((mem_hexagon_vertices_iff le_rfl _).mpr (by simp [inHexagonVert_iff]))
    simp [hexOneCounterexampleHeight] at h0 h1
    omega
  rcases htwo (e.symm q0) (e.symm q1) (e.symm q2) with h | h | h
  · exact hneq 0 1 (by decide) (by omega) (by omega) (by omega) (by omega) (e.symm.injective h)
  · exact hneq 0 2 (by decide) (by omega) (by omega) (by omega) (by omega) (e.symm.injective h)
  · exact hneq 1 2 (by decide) (by omega) (by omega) (by omega) (by omega) (e.symm.injective h)

/-! ### Flooring lemma and Absorbing Cycles Corollary (`main.tex:947-952`) -/

/-- Any unconstrained integer solution `h` of `DC(R, X₁, X₂)` directly defines a valid dicut
`{c ∈ □_R³ | c.height ≤ h c.proj}` of `ℋ_R^{X₁, X₂}`, and therefore yields a valid tiling
solution (and a mod-3-congruent DC solution). -/
theorem dicut_of_dcSolution {R : Region} (hne : R.vertices.Nonempty)
    {X₁ X₂ : Set PosEdge} (hX₁ : X₁ ⊆ R.edges) (hX₂ : X₂ ⊆ R.intEdges)
    {h : TriVertex → ℤ} (hdc : IsDCSolution R X₁ X₂ h) :
    IsDicut (enhancedDigraph R X₁ X₂) {c : RegionCube R | c.1.height ≤ h c.1.proj} := by
  obtain ⟨v₀, hv₀⟩ := hne
  refine ⟨?_, ?_, ?_⟩
  · let k : ℤ := (h v₀ - v₀.baseHeight) / 3 - 1
    refine ⟨⟨v₀.lift k, by simp [hv₀]⟩, ?_⟩
    simp only [Set.mem_ofPred_eq, TriVertex.proj_lift, TriVertex.height_lift]
    omega
  · let k : ℤ := (h v₀ - v₀.baseHeight) / 3 + 2
    refine ⟨⟨v₀.lift k, by simp [hv₀]⟩, ?_⟩
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, TriVertex.proj_lift, TriVertex.height_lift]
    omega
  · intro u v hadj hv
    simp only [Set.mem_ofPred_eq] at hv ⊢
    rcases hadj with ⟨d, hstep, heR⟩ | ⟨d, hstep, heX⟩ | ⟨e, he2, k, ⟨huL, hvR⟩ | ⟨huR, hvL⟩⟩
    · have hle := hdc u.1.proj (u.1.proj.step d) 1 (Or.inl ⟨⟨u.1.proj, d⟩, heR, rfl, rfl, rfl⟩)
      rw [hstep, Cube.height_step, TriVertex.proj_step] at hv
      omega
    · have heR : PosEdge.mk v.1.proj d ∈ R.edges := by
        rcases heX with (hb | h1) | h2
        · exact R.boundaryEdges_subset_edges hb
        · exact hX₁ h1
        · exact R.intEdges_subset_edges (hX₂ h2)
      have hle := hdc (v.1.proj.step d) v.1.proj (-1)
        (Or.inr (Or.inl ⟨⟨v.1.proj, d⟩, heX, heR, rfl, rfl, rfl⟩))
      rw [hstep, Cube.height_step, TriVertex.proj_step]
      omega
    · have hle := hdc e.leftVertex e.rightVertex 0
        (Or.inr (Or.inr ⟨e, he2, hX₂ he2, Or.inl ⟨rfl, rfl⟩, rfl⟩))
      rw [huL, proj_cubeL]
      rw [hvR, proj_cubeR] at hv
      have := height_cubeL_eq_cubeR e k
      omega
    · have hle := hdc e.rightVertex e.leftVertex 0
        (Or.inr (Or.inr ⟨e, he2, hX₂ he2, Or.inr ⟨rfl, rfl⟩, rfl⟩))
      rw [huR, proj_cubeR]
      rw [hvL, proj_cubeL] at hv
      have := height_cubeL_eq_cubeR e k
      omega

/-- Feasibility equivalence: `Tiling(R, X₁, X₂)` admits a solution if and only if the
difference constraint system `DC(R, X₁, X₂)` admits an integer solution. -/
theorem nonempty_tiling_iff_nonempty_dc {R : Region} (hR : R.IsSimplyConnected)
    {X₁ X₂ : Set PosEdge} (hX₁ : X₁ ⊆ R.edges) (hX₂ : X₂ ⊆ R.intEdges) :
    Nonempty (TilingSolution R X₁ X₂) ↔ Nonempty {h : TriVertex → ℤ // IsDCSolution R X₁ X₂ h} := by
  constructor
  · rintro ⟨T⟩
    obtain ⟨q⟩ := Nonempty.intro (tilingEquivCongruentDC hR hX₁ hX₂ T)
    exact Quotient.inductionOn q fun ⟨h, hdc, _⟩ => ⟨⟨h, hdc⟩⟩
  · rintro ⟨⟨h, hdc⟩⟩
    have hbot := dicut_of_dcSolution hR.vertices_nonempty hX₁ hX₂ hdc
    obtain ⟨T, _⟩ := dicut_yields_tilingSolution hR.connected hX₁ hX₂ hbot
    exact ⟨T⟩

/-- **Absorbing Cycles Corollary (`main.tex:947-952`)**: for any simply connected region `R`
(finite or infinite) and any constraint sets `X₁ ⊆ R¹`, `X₂ ⊆ int(R¹)`, the tiling instance
`Tiling(R, X₁, X₂)` admits a solution if and only if the weighted directed graph `DC(R, X₁, X₂)`
contains no cycle of strictly negative total weight. -/
theorem tilable_iff_no_neg_cycle {R : Region} (hR : R.IsSimplyConnected)
    {X₁ X₂ : Set PosEdge} (hX₁ : X₁ ⊆ R.edges) (hX₂ : X₂ ⊆ R.intEdges) :
    Nonempty (TilingSolution R X₁ X₂) ↔ ¬ HasNegCycle R X₁ X₂ := by
  rw [nonempty_tiling_iff_nonempty_dc hR hX₁ hX₂]
  constructor
  · rintro ⟨⟨h, hdc⟩⟩ ⟨u, c, _, hc⟩
    have hle := hdc.walk_le c
    omega
  · intro hno
    obtain ⟨v₀, hv₀⟩ := hR.vertices_nonempty
    -- For every `v ∈ R⁰`, the set of walk weights from `v₀` to `v` is nonempty and bounded below!
    have hex_min : ∀ v ∈ R.vertices,
        ∃ d : ℤ, (∃ p : DCWalk R X₁ X₂ v₀ v, p.weight = d) ∧
          (∀ p : DCWalk R X₁ X₂ v₀ v, d ≤ p.weight) := by
      intro v hv
      obtain ⟨gv⟩ := hR.connected v₀ hv₀ v hv
      obtain ⟨p0⟩ := dcWalk_of_gridWalk (X₁ := X₁) (X₂ := X₂) gv
      obtain ⟨gr⟩ := hR.connected v hv v₀ hv₀
      obtain ⟨q0⟩ := dcWalk_of_gridWalk (X₁ := X₁) (X₂ := X₂) gr
      have hbdd : ∀ w : ℤ, (∃ p : DCWalk R X₁ X₂ v₀ v, p.weight = w) → -q0.weight ≤ w := by
        rintro w ⟨p, rfl⟩
        by_contra hlt
        have hc : (p.append q0).weight < 0 := by rw [DCWalk.weight_append]; omega
        exact hno ⟨v₀, p.append q0, hv₀, hc⟩
      obtain ⟨d, hd, hmin⟩ := Int.exists_least_of_bdd ⟨-q0.weight, hbdd⟩ ⟨p0.weight, p0, rfl⟩
      exact ⟨d, hd, fun p => hmin p.weight ⟨p, rfl⟩⟩
    classical
    let h : TriVertex → ℤ := fun v =>
      if hv : v ∈ R.vertices then (hex_min v hv).choose else 0
    refine ⟨⟨h, ?_⟩⟩
    intro u v w he
    have hu := dcEdge_src_mem he
    have hv := dcEdge_tgt_mem he
    simp only [h, hu, hv, ↓reduceDIte]
    obtain ⟨⟨pu, hpu⟩, _⟩ := (hex_min u hu).choose_spec
    have hv_min := (hex_min v hv).choose_spec.2
    have hle := hv_min (pu.append (.cons he (.nil v)))
    simp only [DCWalk.weight_append, DCWalk.weight_cons, DCWalk.weight_nil] at hle
    omega

end Papers.arxiv_2603_02476
