module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Clow, "MAD Phase Transitions in
   the Oriented Chromatic Number", arXiv:2607.22915, https://arxiv.org/abs/2607.22915. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_22915.SmallestCounterexample

/-!
# Extended Digraphs $\mathrm{ex}_d(G, \sigma)$ and Homomorphism Equivalence

This module formalizes the extended digraph construction $\mathrm{ex}_d(G, \sigma)$ from
Section 2 (`paper.tex:287-302`) and its structural and homomorphism properties from Section 3.1
(`Lemma: extendedEquiv`, `paper.tex:456-527`, and `paper.tex:662-675`) of Alexander Clow,
*MAD Phase Transitions in the Oriented Chromatic Number* (`arXiv:2607.22915`):

1. **Canonical order-independent extended digraph `exDigraph D d`**: replaces each vertex `u` with
   `3 ≤ D.totalDegree u ≤ 3 * d - 1` by subdividing degree-`2` vertices `(u, v, w)` for
   all `v ∈ N⁻(u)` and `w ∈ N⁺(u)`.
2. **Iterative elimination process `exDigraphSeq D d ord` and ordering invariance**: defines the
   step-by-step elimination sequence along a vertex ordering `ord` (`paper.tex:287-296`) and
   proves `exDigraphSeq_iso_exDigraph` and `exDigraphSeq_iso_of_indep` (`paper.tex:299-300`).
3. **Vertex bound and `d`-degeneracy**: `exDigraph_card_le` proves
   `|V(ex_d(D))| ≤ (1 + 9 * d^2 / 4) * |V|` (`paper.tex:662-672`), and
   `exDigraph_isSubgraphDegenerate` proves `d`-degeneracy of `ex_d(D)` (`paper.tex:673`).
4. **Homomorphism equivalence (`Lemma: extendedEquiv`)**: `extendedEquiv` and
   `extendedEquiv_seq` prove `D → T` iff `ex_d(D) → T` for `(3 * d - 1, 1)`-comprehensive
   targets `T` when vertices of degree `≤ 3 * d - 1` form an independent set without sources/sinks.

## Main declarations

- `IsLowElimVertex`, `ExKeep`, `ExSubdiv`, `ExVertex`, `exDigraph`
- `exDigraph_isOriented`, `exDigraph_totalDegree_inr`, `exDigraph_totalDegree_inl_ge`
- `ExSeqVertex`, `ExSeqState`, `exSeqInit`, `exDigraphStep`, `exDigraphSeq`,
  `exDigraphSeq_iso_exDigraph`, `exDigraphSeq_iso_of_indep`
- `exDigraph_card_le`, `exDigraph_isSubgraphDegenerate`
- `extendedEquiv`, `extendedEquiv_seq`

## Source correspondence

- `paper.tex` (`arXiv:2607.22915`):
  - Section 2 (`paper.tex:287-302`): `exDigraphSeq`, `exDigraph`, `exDigraphSeq_iso_exDigraph`,
    `exDigraphSeq_iso_of_indep`.
  - `Lemma: extendedEquiv` (`paper.tex:456-527`): `extendedEquiv`, `extendedEquiv_seq`.
  - Section 3.1 (`paper.tex:662-675`): `exDigraph_card_le`, `exDigraph_isSubgraphDegenerate`.

## Formalization Notes

None.
-/

public section

open Finset Function

namespace Papers.arxiv_2607_22915

/-! ### 1. Canonical Extended Digraph `exDigraph D d` -/

section CanonicalExtendedDigraph

variable {V : Type*}

/-- Predicate identifying vertices whose total degree lies in `[3, 3 * d - 1]`, which are
eliminated and replaced by subdividing degree-`2` vertices in `ex_d(D)`. -/
@[expose] def IsLowElimVertex [Fintype V] (D : Digraph V) (d : ℕ) (v : V) : Prop :=
  3 ≤ D.totalDegree v ∧ D.totalDegree v ≤ 3 * d - 1

/-- Definitional unfolding of `IsLowElimVertex`. -/
lemma isLowElimVertex_def [Fintype V] (D : Digraph V) (d : ℕ) (v : V) :
    IsLowElimVertex D d v =
      (3 ≤ D.totalDegree v ∧ D.totalDegree v ≤ 3 * d - 1) := rfl

/-- Original vertices retained in the canonical extended digraph `exDigraph D d`. -/
abbrev ExKeep [Fintype V] (D : Digraph V) (d : ℕ) : Type _ :=
  {v : V // ¬ IsLowElimVertex D d v}

/-- Subdividing degree-`2` vertices `(u, v, w)` replacing an eliminated vertex `u` for each
in-neighbor `v` and out-neighbor `w` of `u`. -/
abbrev ExSubdiv [Fintype V] (D : Digraph V) (d : ℕ) : Type _ :=
  {p : V × V × V // IsLowElimVertex D d p.1 ∧ D.Adj p.2.1 p.1 ∧ D.Adj p.1 p.2.2}

/-- Vertex type of the canonical extended digraph `exDigraph D d`. -/
abbrev ExVertex [Fintype V] (D : Digraph V) (d : ℕ) : Type _ :=
  ExKeep D d ⊕ ExSubdiv D d

/-- Scoped noncomputable `Fintype` instance on `ExKeep D d` derived from `[Fintype V]`. -/
noncomputable scoped instance instFintypeExKeep [Fintype V] (D : Digraph V) (d : ℕ) :
    Fintype (ExKeep D d) :=
  Fintype.ofFinite _

/-- Scoped noncomputable `Fintype` instance on `ExSubdiv D d` derived from `[Fintype V]`. -/
noncomputable scoped instance instFintypeExSubdiv [Fintype V] (D : Digraph V) (d : ℕ) :
    Fintype (ExSubdiv D d) :=
  Fintype.ofFinite _

/-- Canonical order-independent extended digraph `exDigraph D d` (`paper.tex:287-302`). -/
@[expose] def exDigraph [Fintype V] (D : Digraph V) (d : ℕ) : Digraph (ExVertex D d) where
  Adj x y := match x, y with
    | Sum.inl a, Sum.inl b => D.Adj a.1 b.1
    | Sum.inl v, Sum.inr p => v.1 = p.1.2.1
    | Sum.inr p, Sum.inl w => w.1 = p.1.2.2
    | Sum.inr _, Sum.inr _ => False

@[simp]
lemma exDigraph_adj_inl_inl [Fintype V] (D : Digraph V) (d : ℕ)
    (a b : ExKeep D d) :
    (exDigraph D d).Adj (Sum.inl a) (Sum.inl b) ↔ D.Adj a.1 b.1 := Iff.rfl

@[simp]
lemma exDigraph_adj_inl_inr [Fintype V] (D : Digraph V) (d : ℕ)
    (v : ExKeep D d) (p : ExSubdiv D d) :
    (exDigraph D d).Adj (Sum.inl v) (Sum.inr p) ↔ v.1 = p.1.2.1 := Iff.rfl

@[simp]
lemma exDigraph_adj_inr_inl [Fintype V] (D : Digraph V) (d : ℕ)
    (p : ExSubdiv D d) (w : ExKeep D d) :
    (exDigraph D d).Adj (Sum.inr p) (Sum.inl w) ↔ w.1 = p.1.2.2 := Iff.rfl

@[simp]
lemma exDigraph_adj_inr_inr [Fintype V] (D : Digraph V) (d : ℕ)
    (p q : ExSubdiv D d) :
    ¬ (exDigraph D d).Adj (Sum.inr p) (Sum.inr q) := not_false

/-- `exDigraph D d` is oriented whenever `D` is oriented. -/
theorem exDigraph_isOriented [Fintype V] {D : Digraph V} (hDor : D.IsOriented) (d : ℕ) :
    (exDigraph D d).IsOriented := by
  intro x y hxy hyx
  cases x with
  | inl a =>
    cases y with
    | inl b => exact hDor.not_adj_symm hxy hyx
    | inr p =>
      dsimp [exDigraph] at hxy hyx
      have h1 : D.Adj a.1 p.1.1 := hxy ▸ p.2.2.1
      have h2 : D.Adj p.1.1 a.1 := hyx ▸ p.2.2.2
      exact hDor.not_adj_symm h1 h2
  | inr p =>
    cases y with
    | inl b =>
      dsimp [exDigraph] at hxy hyx
      have h1 : D.Adj p.1.1 b.1 := hxy ▸ p.2.2.2
      have h2 : D.Adj b.1 p.1.1 := hyx ▸ p.2.2.1
      exact hDor.not_adj_symm h1 h2
    | inr _ => exact hxy

/-- `exDigraph D d` is an orientation of its underlying simple graph. -/
theorem exDigraph_isOrientationOf [Fintype V] {D : Digraph V} (hDor : D.IsOriented) (d : ℕ) :
    (exDigraph D d).IsOrientationOf (exDigraph D d).toSimpleGraphInclusive := by
  rw [Digraph.isOrientationOf_iff]
  exact ⟨exDigraph_isOriented hDor d, rfl⟩

/-- When no neighbor of an eliminated vertex is eliminated, every subdividing vertex `Sum.inr p`
has out-degree `1` in `exDigraph D d`. -/
theorem exDigraph_outDegree_inr [Fintype V] {D : Digraph V} {d : ℕ}
    (hsep : ∀ u v, IsLowElimVertex D d u → (D.Adj u v ∨ D.Adj v u) → ¬ IsLowElimVertex D d v)
    (p : ExSubdiv D d) :
    (exDigraph D d).outDegree (Sum.inr p) = 1 := by
  classical
  have hw_keep : ¬ IsLowElimVertex D d p.1.2.2 := hsep p.1.1 p.1.2.2 p.2.1 (Or.inl p.2.2.2)
  let w₀ : ExKeep D d := ⟨p.1.2.2, hw_keep⟩
  rw [Digraph.outDegree_eq_card_filter]
  have heq : (Finset.univ.filter fun y : ExVertex D d ↦ (exDigraph D d).Adj (Sum.inr p) y) =
      {Sum.inl w₀} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    cases y with
    | inl b =>
      dsimp [exDigraph]
      exact ⟨fun h ↦ congrArg Sum.inl (Subtype.ext h), fun h ↦ congrArg Subtype.val (Sum.inl.inj h)⟩
    | inr _ => simp [exDigraph]
  rw [heq, Finset.card_singleton]

/-- When no neighbor of an eliminated vertex is eliminated, every subdividing vertex `Sum.inr p`
has in-degree `1` in `exDigraph D d`. -/
theorem exDigraph_inDegree_inr [Fintype V] {D : Digraph V} {d : ℕ}
    (hsep : ∀ u v, IsLowElimVertex D d u → (D.Adj u v ∨ D.Adj v u) → ¬ IsLowElimVertex D d v)
    (p : ExSubdiv D d) :
    (exDigraph D d).inDegree (Sum.inr p) = 1 := by
  classical
  have hv_keep : ¬ IsLowElimVertex D d p.1.2.1 := hsep p.1.1 p.1.2.1 p.2.1 (Or.inr p.2.2.1)
  let v₀ : ExKeep D d := ⟨p.1.2.1, hv_keep⟩
  rw [Digraph.inDegree_eq_card_filter]
  have heq : (Finset.univ.filter fun x : ExVertex D d ↦ (exDigraph D d).Adj x (Sum.inr p)) =
      {Sum.inl v₀} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    cases x with
    | inl a =>
      dsimp [exDigraph]
      exact ⟨fun h ↦ congrArg Sum.inl (Subtype.ext h), fun h ↦ congrArg Subtype.val (Sum.inl.inj h)⟩
    | inr _ => simp [exDigraph]
  rw [heq, Finset.card_singleton]

/-- Every subdividing vertex `Sum.inr p` has total degree `2` in `exDigraph D d`. -/
theorem exDigraph_totalDegree_inr [Fintype V] {D : Digraph V} {d : ℕ}
    (hsep : ∀ u v, IsLowElimVertex D d u → (D.Adj u v ∨ D.Adj v u) → ¬ IsLowElimVertex D d v)
    (p : ExSubdiv D d) :
    Digraph.totalDegree (exDigraph D d) (Sum.inr p) = 2 := by
  rw [Digraph.totalDegree_def, exDigraph_outDegree_inr hsep p, exDigraph_inDegree_inr hsep p]

/-- Lower bound on `Digraph.totalDegree (exDigraph D d) (Sum.inl a)` when eliminated vertices have
both an in-neighbor and an out-neighbor in `D`. -/
theorem exDigraph_totalDegree_inl_ge [Fintype V] {D : Digraph V} {d : ℕ}
    (hno_oneway : ∀ u, IsLowElimVertex D d u → 1 ≤ D.outDegree u ∧ 1 ≤ D.inDegree u)
    (a : ExKeep D d) :
    Digraph.totalDegree D a.1 ≤ Digraph.totalDegree (exDigraph D d) (Sum.inl a) := by
  classical
  have hout_le : D.outDegree a.1 ≤ (exDigraph D d).outDegree (Sum.inl a) := by
    rw [Digraph.outDegree_eq_card_filter, Digraph.outDegree_eq_card_filter]
    have hex_w : ∀ u : V, IsLowElimVertex D d u → ∃ w : V, D.Adj u w := by
      intro u hu
      have hpos : 0 < D.outDegree u := by have := (hno_oneway u hu).1; omega
      rw [Digraph.outDegree_eq_card_filter, Finset.card_pos] at hpos
      obtain ⟨w, hw⟩ := hpos
      exact ⟨w, (Finset.mem_filter.mp hw).2⟩
    let f : V → ExVertex D d := fun u ↦
      if hu : IsLowElimVertex D d u then
        if hau : D.Adj a.1 u then
          Sum.inr ⟨(u, a.1, (hex_w u hu).choose), hu, hau, (hex_w u hu).choose_spec⟩
        else
          Sum.inl a
      else
        Sum.inl ⟨u, hu⟩
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro u hu
      have hau : D.Adj a.1 u := (Finset.mem_filter.mp hu).2
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      dsimp only [f]
      by_cases hlu : IsLowElimVertex D d u
      · simp only [hlu, hau, ↓reduceDIte]; rfl
      · simp only [hlu, ↓reduceDIte]; exact hau
    · intro u₁ hu₁ u₂ hu₂ heq
      have hau₁ : D.Adj a.1 u₁ := (Finset.mem_filter.mp hu₁).2
      have hau₂ : D.Adj a.1 u₂ := (Finset.mem_filter.mp hu₂).2
      by_cases hlu₁ : IsLowElimVertex D d u₁ <;> by_cases hlu₂ : IsLowElimVertex D d u₂
      · simp only [f, hlu₁, hau₁, hlu₂, hau₂, ↓reduceDIte, Sum.inr.injEq, Subtype.mk.injEq,
          Prod.mk.injEq] at heq
        exact heq.1
      · simp [f, hlu₁, hau₁, hlu₂] at heq
      · simp [f, hlu₁, hau₂, hlu₂] at heq
      · simp only [f, hlu₁, hlu₂, ↓reduceDIte, Sum.inl.injEq, Subtype.mk.injEq] at heq
        exact heq
  have hin_le : D.inDegree a.1 ≤ (exDigraph D d).inDegree (Sum.inl a) := by
    rw [Digraph.inDegree_eq_card_filter, Digraph.inDegree_eq_card_filter]
    have hex_v : ∀ u : V, IsLowElimVertex D d u → ∃ v : V, D.Adj v u := by
      intro u hu
      have hpos : 0 < D.inDegree u := by have := (hno_oneway u hu).2; omega
      rw [Digraph.inDegree_eq_card_filter, Finset.card_pos] at hpos
      obtain ⟨v, hv⟩ := hpos
      exact ⟨v, (Finset.mem_filter.mp hv).2⟩
    let f : V → ExVertex D d := fun u ↦
      if hu : IsLowElimVertex D d u then
        if hua : D.Adj u a.1 then
          Sum.inr ⟨(u, (hex_v u hu).choose, a.1), hu, (hex_v u hu).choose_spec, hua⟩
        else
          Sum.inl a
      else
        Sum.inl ⟨u, hu⟩
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro u hu
      have hua : D.Adj u a.1 := (Finset.mem_filter.mp hu).2
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      dsimp only [f]
      by_cases hlu : IsLowElimVertex D d u
      · simp only [hlu, hua, ↓reduceDIte]; rfl
      · simp only [hlu, ↓reduceDIte]; exact hua
    · intro u₁ hu₁ u₂ hu₂ heq
      have hua₁ : D.Adj u₁ a.1 := (Finset.mem_filter.mp hu₁).2
      have hua₂ : D.Adj u₂ a.1 := (Finset.mem_filter.mp hu₂).2
      by_cases hlu₁ : IsLowElimVertex D d u₁ <;> by_cases hlu₂ : IsLowElimVertex D d u₂
      · simp only [f, hlu₁, hua₁, hlu₂, hua₂, ↓reduceDIte, Sum.inr.injEq, Subtype.mk.injEq,
          Prod.mk.injEq] at heq
        exact heq.1
      · simp [f, hlu₁, hua₁, hlu₂] at heq
      · simp [f, hlu₁, hua₂, hlu₂] at heq
      · simp only [f, hlu₁, hlu₂, ↓reduceDIte, Sum.inl.injEq, Subtype.mk.injEq] at heq
        exact heq
  rw [Digraph.totalDegree_def, Digraph.totalDegree_def]
  omega

/-- If a retained vertex `a : ExKeep D d` has no neighbor `u` with `IsLowElimVertex D d u`, then
its total degree in `exDigraph D d` equals its total degree in `D`. -/
theorem exDigraph_totalDegree_inl_eq_of_no_low_nb [Fintype V] {D : Digraph V} {d : ℕ}
    (a : ExKeep D d)
    (hno_low : ∀ u, (D.Adj a.1 u ∨ D.Adj u a.1) → ¬ IsLowElimVertex D d u) :
    Digraph.totalDegree (exDigraph D d) (Sum.inl a) = Digraph.totalDegree D a.1 := by
  classical
  have hout_eq : (exDigraph D d).outDegree (Sum.inl a) = D.outDegree a.1 := by
    rw [Digraph.outDegree_eq_card_filter, Digraph.outDegree_eq_card_filter]
    refine Finset.card_bij (fun y _ ↦ match y with | Sum.inl b => b.1 | Sum.inr _ => a.1)
      ?_ ?_ ?_
    · intro y hy
      have hadj := (Finset.mem_filter.mp hy).2
      cases y with
      | inl b => exact Finset.mem_filter.mpr ⟨Finset.mem_univ b.1, hadj⟩
      | inr p =>
        dsimp [exDigraph] at hadj
        exact False.elim (hno_low p.1.1 (Or.inl (hadj ▸ p.2.2.1)) p.2.1)
    · intro y₁ hy₁ y₂ hy₂ heq
      have h1 := (Finset.mem_filter.mp hy₁).2
      have h2 := (Finset.mem_filter.mp hy₂).2
      cases y₁ with
      | inl b₁ =>
        cases y₂ with
        | inl b₂ => exact congrArg Sum.inl (Subtype.ext heq)
        | inr p₂ =>
          dsimp [exDigraph] at h2
          exact False.elim (hno_low p₂.1.1 (Or.inl (h2 ▸ p₂.2.2.1)) p₂.2.1)
      | inr p₁ =>
        dsimp [exDigraph] at h1
        exact False.elim (hno_low p₁.1.1 (Or.inl (h1 ▸ p₁.2.2.1)) p₁.2.1)
    · intro u hu
      have hau : D.Adj a.1 u := (Finset.mem_filter.mp hu).2
      refine ⟨Sum.inl ⟨u, hno_low u (Or.inl hau)⟩, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hau⟩
  have hin_eq : (exDigraph D d).inDegree (Sum.inl a) = D.inDegree a.1 := by
    rw [Digraph.inDegree_eq_card_filter, Digraph.inDegree_eq_card_filter]
    refine Finset.card_bij (fun x _ ↦ match x with | Sum.inl b => b.1 | Sum.inr _ => a.1)
      ?_ ?_ ?_
    · intro x hx
      have hadj := (Finset.mem_filter.mp hx).2
      cases x with
      | inl b => exact Finset.mem_filter.mpr ⟨Finset.mem_univ b.1, hadj⟩
      | inr p =>
        dsimp [exDigraph] at hadj
        exact False.elim (hno_low p.1.1 (Or.inr (hadj ▸ p.2.2.2)) p.2.1)
    · intro x₁ hx₁ x₂ hx₂ heq
      have h1 := (Finset.mem_filter.mp hx₁).2
      have h2 := (Finset.mem_filter.mp hx₂).2
      cases x₁ with
      | inl b₁ =>
        cases x₂ with
        | inl b₂ => exact congrArg Sum.inl (Subtype.ext heq)
        | inr p₂ =>
          dsimp [exDigraph] at h2
          exact False.elim (hno_low p₂.1.1 (Or.inr (h2 ▸ p₂.2.2.2)) p₂.2.1)
      | inr p₁ =>
        dsimp [exDigraph] at h1
        exact False.elim (hno_low p₁.1.1 (Or.inr (h1 ▸ p₁.2.2.2)) p₁.2.1)
    · intro u hu
      have hua : D.Adj u a.1 := (Finset.mem_filter.mp hu).2
      refine ⟨Sum.inl ⟨u, hno_low u (Or.inr hua)⟩, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hua⟩
  rw [Digraph.totalDegree_def, Digraph.totalDegree_def, hout_eq, hin_eq]

end CanonicalExtendedDigraph

/-! ### 2. Iterative Elimination Sequence and Ordering Invariance (`paper.tex:287-302`) -/

section EliminationSequence

variable {V : Type*}

/-- Vertex of an intermediate or final digraph in the iterative elimination process `ex_d(D, σ)`
(`paper.tex:287-296`): either an original vertex `orig v` or a subdividing vertex `subdiv u v w`
created when eliminating original vertex `u` with active in-neighbor `v` and out-neighbor `w`. -/
inductive ExSeqVertex (V : Type*) where
  /-- Retained original vertex `v : V`. -/
  | orig : V → ExSeqVertex V
  /-- Subdividing degree-`2` vertex created when eliminating `u` along `v → u → w`. -/
  | subdiv : V → ExSeqVertex V → ExSeqVertex V → ExSeqVertex V
  deriving DecidableEq

/-- State of the iterative vertex-elimination process defining `ex_d(G, σ)` (`paper.tex:287-296`):
`keep` is the set of remaining original vertices, `verts` is the set of all active vertices
(retained original vertices and added subdividing vertices), and `arcs` is the set of active
directed edges between vertices in `verts`. -/
structure ExSeqState (V : Type*) where
  /-- Remaining original vertices. -/
  keep : Finset V
  /-- All active vertices in the current digraph `G_i`. -/
  verts : Finset (ExSeqVertex V)
  /-- All active directed arcs in the current digraph `G_i`. -/
  arcs : Finset (ExSeqVertex V × ExSeqVertex V)

/-- Initial state `G_0 = D` of the iterative vertex-elimination process (`paper.tex:288`). -/
@[expose] noncomputable def exSeqInit [Fintype V] (D : Digraph V) : ExSeqState V := by
  classical
  exact
    { keep := Finset.univ
      verts := Finset.univ.image ExSeqVertex.orig
      arcs := ((Finset.univ ×ˢ Finset.univ).filter fun e : V × V ↦ D.Adj e.1 e.2).image
        fun e ↦ (ExSeqVertex.orig e.1, ExSeqVertex.orig e.2) }

/-- Active digraph on `ExSeqVertex V` determined by an `ExSeqState`. -/
@[expose] def exSeqDigraph (s : ExSeqState V) : Digraph (ExSeqVertex V) where
  Adj x y := (x, y) ∈ s.arcs

/-- Active total degree of a vertex `x : ExSeqVertex V` in state `s`. -/
@[expose] noncomputable def exSeqActiveDeg (s : ExSeqState V) (x : ExSeqVertex V) : ℕ := by
  classical
  exact #(s.arcs.filter fun e ↦ e.1 = x) + #(s.arcs.filter fun e ↦ e.2 = x)

/-- One elimination step along vertex ordering `ord : Fin n ≃ V` (`paper.tex:289-296`): if some
remaining original vertex `u ∈ s.keep` has active degree in `[3, 3 * d - 1]`, delete the
`ord`-first such vertex `u` and, for every active pair `v ∈ N⁻(u)` and `w ∈ N⁺(u)` (whether
original or previously added), insert a new degree-`2` subdividing vertex `subdiv u v w` with
arcs `v → subdiv u v w → w`. -/
@[expose] noncomputable def exDigraphStep [Fintype V] (d : ℕ)
    (ord : Fin (Fintype.card V) ≃ V) (s : ExSeqState V) : ExSeqState V := by
  classical
  let pred : Fin (Fintype.card V) → Prop := fun i ↦
    ord i ∈ s.keep ∧
      3 ≤ exSeqActiveDeg s (ExSeqVertex.orig (ord i)) ∧
      exSeqActiveDeg s (ExSeqVertex.orig (ord i)) ≤ 3 * d - 1
  if hex : ∃ i, pred i then
    let i₀ := Fin.find pred hex
    let u := ord i₀
    let u₀ := ExSeqVertex.orig u
    let keep' := s.keep.erase u
    let inNb := (s.arcs.filter fun e ↦ e.2 = u₀ ∧ e.1 ≠ u₀).image Prod.fst
    let outNb := (s.arcs.filter fun e ↦ e.1 = u₀ ∧ e.2 ≠ u₀).image Prod.snd
    let pairs := inNb ×ˢ outNb
    let newVerts := pairs.image fun vw ↦ ExSeqVertex.subdiv u vw.1 vw.2
    let newInArcs := pairs.image fun vw ↦ (vw.1, ExSeqVertex.subdiv u vw.1 vw.2)
    let newOutArcs := pairs.image fun vw ↦ (ExSeqVertex.subdiv u vw.1 vw.2, vw.2)
    exact
      { keep := keep'
        verts := s.verts.erase u₀ ∪ newVerts
        arcs := (s.arcs.filter fun e ↦ e.1 ≠ u₀ ∧ e.2 ≠ u₀) ∪ newInArcs ∪ newOutArcs }
  else
    exact s

/-- State obtained after `k` elimination steps from `exSeqInit D`. -/
@[expose] noncomputable def exDigraphSeqState [Fintype V] (D : Digraph V) (d : ℕ)
    (ord : Fin (Fintype.card V) ≃ V) (k : ℕ) : ExSeqState V :=
  (exDigraphStep d ord)^[k] (exSeqInit D)

/-- Active vertex type of the final state `exDigraphSeqState D d ord (Fintype.card V)`. -/
abbrev ExSeqFinalVertex [Fintype V] (D : Digraph V) (d : ℕ)
    (ord : Fin (Fintype.card V) ≃ V) : Type _ :=
  {x : ExSeqVertex V // x ∈ (exDigraphSeqState D d ord (Fintype.card V)).verts}

/-- The iteratively constructed extended digraph `ex_d(D, ord)` (`paper.tex:287-296`). -/
@[expose] noncomputable def exDigraphSeq [Fintype V] (D : Digraph V) (d : ℕ)
    (ord : Fin (Fintype.card V) ≃ V) : Digraph (ExSeqFinalVertex D d ord) where
  Adj x y := (exSeqDigraph (exDigraphSeqState D d ord (Fintype.card V))).Adj x.1 y.1

private def IsValidSeqState [Fintype V] (D : Digraph V) (d : ℕ) (s : ExSeqState V) : Prop :=
  (∀ v, ¬ IsLowElimVertex D d v → v ∈ s.keep) ∧
  (∀ v, ExSeqVertex.orig v ∈ s.verts ↔ v ∈ s.keep) ∧
  (∀ u x y, ExSeqVertex.subdiv u x y ∈ s.verts ↔
    ∃ v w, x = ExSeqVertex.orig v ∧ y = ExSeqVertex.orig w ∧
      IsLowElimVertex D d u ∧ u ∉ s.keep ∧ D.Adj v u ∧ D.Adj u w) ∧
  (∀ a b, (ExSeqVertex.orig a, ExSeqVertex.orig b) ∈ s.arcs ↔
    a ∈ s.keep ∧ b ∈ s.keep ∧ D.Adj a b) ∧
  (∀ a u x y, (ExSeqVertex.orig a, ExSeqVertex.subdiv u x y) ∈ s.arcs ↔
    ExSeqVertex.subdiv u x y ∈ s.verts ∧ x = ExSeqVertex.orig a) ∧
  (∀ u x y b, (ExSeqVertex.subdiv u x y, ExSeqVertex.orig b) ∈ s.arcs ↔
    ExSeqVertex.subdiv u x y ∈ s.verts ∧ y = ExSeqVertex.orig b) ∧
  (∀ u₁ x₁ y₁ u₂ x₂ y₂,
    (ExSeqVertex.subdiv u₁ x₁ y₁, ExSeqVertex.subdiv u₂ x₂ y₂) ∉ s.arcs)

private lemma three_mul_d_le_of_orig_subdiv [Fintype V] {D : Digraph V} {d : ℕ}
    {s : ExSeqState V} (hs : IsValidSeqState D d s)
    (hsep : ∀ u v, IsLowElimVertex D d u → (D.Adj u v ∨ D.Adj v u) →
      3 * d ≤ Digraph.totalDegree D v)
    {a u' : V} {x y : ExSeqVertex V}
    (hadj : (ExSeqVertex.orig a, ExSeqVertex.subdiv u' x y) ∈ s.arcs) :
    1 ≤ d ∧ 3 * d ≤ Digraph.totalDegree D a := by
  obtain ⟨hvert, hx⟩ := (hs.2.2.2.2.1 a u' x y).mp hadj
  obtain ⟨v, _, hxv, _, hu', _, hvu', _⟩ := (hs.2.2.1 u' x y).mp hvert
  have huv : v = a := ExSeqVertex.orig.inj (hxv.symm.trans hx)
  have hd1 : 1 ≤ d := by have := hu'.1; have := hu'.2; omega
  exact ⟨hd1, hsep u' a hu' (Or.inr (huv ▸ hvu'))⟩

private lemma three_mul_d_le_of_subdiv_orig [Fintype V] {D : Digraph V} {d : ℕ}
    {s : ExSeqState V} (hs : IsValidSeqState D d s)
    (hsep : ∀ u v, IsLowElimVertex D d u → (D.Adj u v ∨ D.Adj v u) →
      3 * d ≤ Digraph.totalDegree D v)
    {u' b : V} {x y : ExSeqVertex V}
    (hadj : (ExSeqVertex.subdiv u' x y, ExSeqVertex.orig b) ∈ s.arcs) :
    1 ≤ d ∧ 3 * d ≤ Digraph.totalDegree D b := by
  obtain ⟨hvert, hy⟩ := (hs.2.2.2.2.2.1 u' x y b).mp hadj
  obtain ⟨_, w, _, hyw, hu', _, _, hu'w⟩ := (hs.2.2.1 u' x y).mp hvert
  have hwb : w = b := ExSeqVertex.orig.inj (hyw.symm.trans hy)
  have hd1 : 1 ≤ d := by have := hu'.1; have := hu'.2; omega
  exact ⟨hd1, hsep u' b hu' (Or.inl (hwb ▸ hu'w))⟩

private lemma arcs_fst_le_outDegree_of_lt [Fintype V] {D : Digraph V} {d : ℕ}
    {s : ExSeqState V} (hs : IsValidSeqState D d s)
    (hsep : ∀ u v, IsLowElimVertex D d u → (D.Adj u v ∨ D.Adj v u) →
      3 * d ≤ Digraph.totalDegree D v)
    {u : V} [DecidablePred fun e : ExSeqVertex V × ExSeqVertex V ↦ e.1 = ExSeqVertex.orig u]
    (hlt : Digraph.totalDegree D u < 3 * d ∨ d = 0) :
    #(s.arcs.filter fun e ↦ e.1 = ExSeqVertex.orig u) ≤ D.outDegree u := by
  classical
  rw [Digraph.outDegree_eq_card_filter]
  refine Finset.card_le_card_of_injOn
    (fun e ↦ match e.2 with | ExSeqVertex.orig w => w | _ => u) ?_ ?_
  · intro e he
    obtain ⟨he_mem, he1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp he)
    cases he2 : e.2 with
    | orig w =>
      have hadj : (ExSeqVertex.orig u, ExSeqVertex.orig w) ∈ s.arcs := by
        rw [← he1, ← he2]; exact he_mem
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, he2]
      exact (hs.2.2.2.1 u w).mp hadj |>.2.2
    | subdiv u' x y =>
      have hadj : (ExSeqVertex.orig u, ExSeqVertex.subdiv u' x y) ∈ s.arcs := by
        rw [← he1, ← he2]; exact he_mem
      have ⟨_, _⟩ := three_mul_d_le_of_orig_subdiv hs hsep hadj; omega
  · intro e₁ he₁ e₂ he₂ heq
    obtain ⟨h1_mem, h1_eq⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp he₁)
    obtain ⟨h2_mem, h2_eq⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp he₂)
    cases he1_2 : e₁.2 with
    | orig w₁ =>
      cases he2_2 : e₂.2 with
      | orig w₂ =>
        simp only [he1_2, he2_2] at heq
        exact Prod.ext (h1_eq.trans h2_eq.symm)
          (he1_2.trans (congrArg ExSeqVertex.orig heq) |>.trans he2_2.symm)
      | subdiv u' x y =>
        have hadj : (ExSeqVertex.orig u, ExSeqVertex.subdiv u' x y) ∈ s.arcs := by
          rw [← h2_eq, ← he2_2]; exact h2_mem
        have ⟨_, _⟩ := three_mul_d_le_of_orig_subdiv hs hsep hadj; omega
    | subdiv u' x y =>
      have hadj : (ExSeqVertex.orig u, ExSeqVertex.subdiv u' x y) ∈ s.arcs := by
        rw [← h1_eq, ← he1_2]; exact h1_mem
      have ⟨_, _⟩ := three_mul_d_le_of_orig_subdiv hs hsep hadj; omega

private lemma arcs_snd_le_inDegree_of_lt [Fintype V] {D : Digraph V} {d : ℕ}
    {s : ExSeqState V} (hs : IsValidSeqState D d s)
    (hsep : ∀ u v, IsLowElimVertex D d u → (D.Adj u v ∨ D.Adj v u) →
      3 * d ≤ Digraph.totalDegree D v)
    {u : V} [DecidablePred fun e : ExSeqVertex V × ExSeqVertex V ↦ e.2 = ExSeqVertex.orig u]
    (hlt : Digraph.totalDegree D u < 3 * d ∨ d = 0) :
    #(s.arcs.filter fun e ↦ e.2 = ExSeqVertex.orig u) ≤ D.inDegree u := by
  classical
  rw [Digraph.inDegree_eq_card_filter]
  refine Finset.card_le_card_of_injOn
    (fun e ↦ match e.1 with | ExSeqVertex.orig v => v | _ => u) ?_ ?_
  · intro e he
    obtain ⟨he_mem, he2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp he)
    cases he1 : e.1 with
    | orig v =>
      have hadj : (ExSeqVertex.orig v, ExSeqVertex.orig u) ∈ s.arcs := by
        rw [← he1, ← he2]; exact he_mem
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, he1]
      exact (hs.2.2.2.1 v u).mp hadj |>.2.2
    | subdiv u' x y =>
      have hadj : (ExSeqVertex.subdiv u' x y, ExSeqVertex.orig u) ∈ s.arcs := by
        rw [← he1, ← he2]; exact he_mem
      have ⟨_, _⟩ := three_mul_d_le_of_subdiv_orig hs hsep hadj; omega
  · intro e₁ he₁ e₂ he₂ heq
    obtain ⟨h1_mem, h1_eq⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp he₁)
    obtain ⟨h2_mem, h2_eq⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp he₂)
    cases he1_1 : e₁.1 with
    | orig v₁ =>
      cases he2_1 : e₂.1 with
      | orig v₂ =>
        simp only [he1_1, he2_1] at heq
        exact Prod.ext (he1_1.trans (congrArg ExSeqVertex.orig heq) |>.trans he2_1.symm)
          (h1_eq.trans h2_eq.symm)
      | subdiv u' x y =>
        have hadj : (ExSeqVertex.subdiv u' x y, ExSeqVertex.orig u) ∈ s.arcs := by
          rw [← h2_eq, ← he2_1]; exact h2_mem
        have ⟨_, _⟩ := three_mul_d_le_of_subdiv_orig hs hsep hadj; omega
    | subdiv u' x y =>
      have hadj : (ExSeqVertex.subdiv u' x y, ExSeqVertex.orig u) ∈ s.arcs := by
        rw [← h1_eq, ← he1_1]; exact h1_mem
      have ⟨_, _⟩ := three_mul_d_le_of_subdiv_orig hs hsep hadj; omega

private lemma exSeqActiveDeg_eq_of_isLowElim [Fintype V] {D : Digraph V}
    {d : ℕ} {s : ExSeqState V} (hs : IsValidSeqState D d s)
    (hsep : ∀ u v, IsLowElimVertex D d u → (D.Adj u v ∨ D.Adj v u) →
      3 * d ≤ Digraph.totalDegree D v)
    {u : V} (hu_keep : u ∈ s.keep) (hu_low : IsLowElimVertex D d u) :
    exSeqActiveDeg s (ExSeqVertex.orig u) = Digraph.totalDegree D u := by
  classical
  have hd1 : 1 ≤ d := by have := hu_low.1; have := hu_low.2; omega
  have hlt : Digraph.totalDegree D u < 3 * d ∨ d = 0 := Or.inl (by have := hu_low.2; omega)
  have hout_le := arcs_fst_le_outDegree_of_lt hs hsep hlt
  have hin_le := arcs_snd_le_inDegree_of_lt hs hsep hlt
  have hout_ge : D.outDegree u ≤ #(s.arcs.filter fun e ↦ e.1 = ExSeqVertex.orig u) := by
    rw [Digraph.outDegree_eq_card_filter]
    refine Finset.card_le_card_of_injOn (fun w ↦ (ExSeqVertex.orig u, ExSeqVertex.orig w)) ?_ ?_
    · intro w hw
      have huw : D.Adj u w := (Finset.mem_filter.mp (Finset.mem_coe.mp hw)).2
      have hwk : w ∈ s.keep := hs.1 w (by
        have := hsep u w hu_low (Or.inl huw); simp only [IsLowElimVertex]; omega)
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨(hs.2.2.2.1 u w).mpr ⟨hu_keep, hwk, huw⟩, rfl⟩)
    · intro w₁ _ w₂ _ heq; exact ExSeqVertex.orig.inj (Prod.ext_iff.mp heq).2
  have hin_ge : D.inDegree u ≤ #(s.arcs.filter fun e ↦ e.2 = ExSeqVertex.orig u) := by
    rw [Digraph.inDegree_eq_card_filter]
    refine Finset.card_le_card_of_injOn (fun v ↦ (ExSeqVertex.orig v, ExSeqVertex.orig u)) ?_ ?_
    · intro v hv
      have hvu : D.Adj v u := (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2
      have hvk : v ∈ s.keep := hs.1 v (by
        have := hsep u v hu_low (Or.inr hvu); simp only [IsLowElimVertex]; omega)
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨(hs.2.2.2.1 v u).mpr ⟨hvk, hu_keep, hvu⟩, rfl⟩)
    · intro v₁ _ v₂ _ heq; exact ExSeqVertex.orig.inj (Prod.ext_iff.mp heq).1
  rw [exSeqActiveDeg, Digraph.totalDegree_def]; omega

private lemma exSeqActiveDeg_le_two_of_le_two [Fintype V] {D : Digraph V} {d : ℕ}
    {s : ExSeqState V} (hs : IsValidSeqState D d s)
    (hsep : ∀ u v, IsLowElimVertex D d u → (D.Adj u v ∨ D.Adj v u) →
      3 * d ≤ Digraph.totalDegree D v)
    {u : V} (hu_le : Digraph.totalDegree D u ≤ 2) :
    exSeqActiveDeg s (ExSeqVertex.orig u) ≤ 2 := by
  classical
  have hlt : Digraph.totalDegree D u < 3 * d ∨ d = 0 := by
    by_cases hd0 : d = 0
    · exact Or.inr hd0
    · exact Or.inl (by omega)
  have hout_le := arcs_fst_le_outDegree_of_lt hs hsep hlt
  have hin_le := arcs_snd_le_inDegree_of_lt hs hsep hlt
  rw [exSeqActiveDeg]; rw [Digraph.totalDegree_def] at hu_le; omega

private lemma three_mul_le_exSeqActiveDeg_of_three_mul_le [Fintype V] {D : Digraph V}
    {d : ℕ} {s : ExSeqState V} (hs : IsValidSeqState D d s)
    (hno_oneway : ∀ u, IsLowElimVertex D d u → 1 ≤ D.outDegree u ∧ 1 ≤ D.inDegree u)
    {u : V} (hu_ge : 3 * d ≤ Digraph.totalDegree D u) :
    3 * d ≤ exSeqActiveDeg s (ExSeqVertex.orig u) := by
  classical
  have hu_keep : u ∈ s.keep := hs.1 u (by simp only [IsLowElimVertex]; omega)
  have hex_w : ∀ z : V, IsLowElimVertex D d z → ∃ w : V, D.Adj z w := fun z hz ↦ by
    have hpos : 0 < D.outDegree z := by have := (hno_oneway z hz).1; omega
    rw [Digraph.outDegree_eq_card_filter, Finset.card_pos] at hpos
    exact ⟨hpos.choose, (Finset.mem_filter.mp hpos.choose_spec).2⟩
  have hex_v : ∀ z : V, IsLowElimVertex D d z → ∃ v : V, D.Adj v z := fun z hz ↦ by
    have hpos : 0 < D.inDegree z := by have := (hno_oneway z hz).2; omega
    rw [Digraph.inDegree_eq_card_filter, Finset.card_pos] at hpos
    exact ⟨hpos.choose, (Finset.mem_filter.mp hpos.choose_spec).2⟩
  have hout_le : D.outDegree u ≤ #(s.arcs.filter fun e ↦ e.1 = ExSeqVertex.orig u) := by
    rw [Digraph.outDegree_eq_card_filter]
    let f : V → ExSeqVertex V × ExSeqVertex V := fun z ↦
      if hz : z ∈ s.keep then (ExSeqVertex.orig u, ExSeqVertex.orig z)
      else if hlow : IsLowElimVertex D d z then
        (ExSeqVertex.orig u,
          ExSeqVertex.subdiv z (ExSeqVertex.orig u) (ExSeqVertex.orig (hex_w z hlow).choose))
      else (ExSeqVertex.orig u, ExSeqVertex.orig z)
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro z hz
      have huz : D.Adj u z := (Finset.mem_filter.mp (Finset.mem_coe.mp hz)).2
      rw [Finset.mem_coe, Finset.mem_filter]
      by_cases hzk : z ∈ s.keep
      · refine ⟨?_, by simp [f, hzk]⟩
        simp only [f, hzk, ↓reduceDIte]
        exact (hs.2.2.2.1 u z).mpr ⟨hu_keep, hzk, huz⟩
      · have hlow : IsLowElimVertex D d z := by by_contra h; exact hzk (hs.1 z h)
        refine ⟨?_, by simp [f, hzk, hlow]⟩
        simp only [f, hzk, hlow, ↓reduceDIte]
        refine (hs.2.2.2.2.1 u z (ExSeqVertex.orig u)
          (ExSeqVertex.orig (hex_w z hlow).choose)).mpr ⟨?_, rfl⟩
        exact (hs.2.2.1 z _ _).mpr
          ⟨u, (hex_w z hlow).choose, rfl, rfl, hlow, hzk, huz, (hex_w z hlow).choose_spec⟩
    · intro z₁ _ z₂ _ heq
      by_cases hk₁ : z₁ ∈ s.keep <;> by_cases hk₂ : z₂ ∈ s.keep
      · simp only [f, hk₁, hk₂, ↓reduceDIte, Prod.mk.injEq, ExSeqVertex.orig.injEq,
          true_and] at heq
        exact heq
      · have hlow₂ : IsLowElimVertex D d z₂ := by by_contra h; exact hk₂ (hs.1 z₂ h)
        simp [f, hk₁, hk₂, hlow₂] at heq
      · have hlow₁ : IsLowElimVertex D d z₁ := by by_contra h; exact hk₁ (hs.1 z₁ h)
        simp [f, hk₁, hk₂, hlow₁] at heq
      · have hlow₁ : IsLowElimVertex D d z₁ := by by_contra h; exact hk₁ (hs.1 z₁ h)
        have hlow₂ : IsLowElimVertex D d z₂ := by by_contra h; exact hk₂ (hs.1 z₂ h)
        simp only [f, hk₁, hk₂, hlow₁, hlow₂, ↓reduceDIte, Prod.mk.injEq,
          ExSeqVertex.subdiv.injEq, true_and] at heq
        exact heq.1
  have hin_le : D.inDegree u ≤ #(s.arcs.filter fun e ↦ e.2 = ExSeqVertex.orig u) := by
    rw [Digraph.inDegree_eq_card_filter]
    let f : V → ExSeqVertex V × ExSeqVertex V := fun z ↦
      if hz : z ∈ s.keep then (ExSeqVertex.orig z, ExSeqVertex.orig u)
      else if hlow : IsLowElimVertex D d z then
        (ExSeqVertex.subdiv z (ExSeqVertex.orig (hex_v z hlow).choose) (ExSeqVertex.orig u),
          ExSeqVertex.orig u)
      else (ExSeqVertex.orig z, ExSeqVertex.orig u)
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro z hz
      have hzu : D.Adj z u := (Finset.mem_filter.mp (Finset.mem_coe.mp hz)).2
      rw [Finset.mem_coe, Finset.mem_filter]
      by_cases hzk : z ∈ s.keep
      · refine ⟨?_, by simp [f, hzk]⟩
        simp only [f, hzk, ↓reduceDIte]
        exact (hs.2.2.2.1 z u).mpr ⟨hzk, hu_keep, hzu⟩
      · have hlow : IsLowElimVertex D d z := by by_contra h; exact hzk (hs.1 z h)
        refine ⟨?_, by simp [f, hzk, hlow]⟩
        simp only [f, hzk, hlow, ↓reduceDIte]
        refine (hs.2.2.2.2.2.1 z (ExSeqVertex.orig (hex_v z hlow).choose)
          (ExSeqVertex.orig u) u).mpr ⟨?_, rfl⟩
        exact (hs.2.2.1 z _ _).mpr
          ⟨(hex_v z hlow).choose, u, rfl, rfl, hlow, hzk, (hex_v z hlow).choose_spec, hzu⟩
    · intro z₁ _ z₂ _ heq
      by_cases hk₁ : z₁ ∈ s.keep <;> by_cases hk₂ : z₂ ∈ s.keep
      · simp only [f, hk₁, hk₂, ↓reduceDIte, Prod.mk.injEq, ExSeqVertex.orig.injEq,
          and_true] at heq
        exact heq
      · have hlow₂ : IsLowElimVertex D d z₂ := by by_contra h; exact hk₂ (hs.1 z₂ h)
        simp [f, hk₁, hk₂, hlow₂] at heq
      · have hlow₁ : IsLowElimVertex D d z₁ := by by_contra h; exact hk₁ (hs.1 z₁ h)
        simp [f, hk₁, hk₂, hlow₁] at heq
      · have hlow₁ : IsLowElimVertex D d z₁ := by by_contra h; exact hk₁ (hs.1 z₁ h)
        have hlow₂ : IsLowElimVertex D d z₂ := by by_contra h; exact hk₂ (hs.1 z₂ h)
        simp only [f, hk₁, hk₂, hlow₁, hlow₂, ↓reduceDIte, Prod.mk.injEq,
          ExSeqVertex.subdiv.injEq, and_true] at heq
        exact heq.1
  rw [exSeqActiveDeg]; rw [Digraph.totalDegree_def] at hu_ge; omega

private lemma exDigraphStep_preserves [Fintype V] {D : Digraph V} (hDor : D.IsOriented) {d : ℕ}
    [DecidablePred (IsLowElimVertex D d)] (ord : Fin (Fintype.card V) ≃ V)
    (hsep : ∀ u v, IsLowElimVertex D d u → (D.Adj u v ∨ D.Adj v u) →
      3 * d ≤ Digraph.totalDegree D v)
    (hno_oneway : ∀ u, IsLowElimVertex D d u → 1 ≤ D.outDegree u ∧ 1 ≤ D.inDegree u)
    {s : ExSeqState V} (hs : IsValidSeqState D d s) :
    IsValidSeqState D d (exDigraphStep d ord s) ∧
      ((∃ u ∈ s.keep, IsLowElimVertex D d u) →
        #(s.keep.filter (IsLowElimVertex D d)) =
          #((exDigraphStep d ord s).keep.filter (IsLowElimVertex D d)) + 1) := by
  classical
  have hpred_iff : ∀ i : Fin (Fintype.card V),
      (ord i ∈ s.keep ∧
        3 ≤ exSeqActiveDeg s (ExSeqVertex.orig (ord i)) ∧
        exSeqActiveDeg s (ExSeqVertex.orig (ord i)) ≤ 3 * d - 1) ↔
        (ord i ∈ s.keep ∧ IsLowElimVertex D d (ord i)) := by
    intro i
    refine and_congr_right fun hkeep ↦ ⟨fun hdeg ↦ ?_, fun hlow ↦ ?_⟩
    · have hd1 : 1 ≤ d := by
        by_cases hd0 : d = 0 <;> [subst hd0; skip] <;> omega
      by_contra hnlow
      simp only [IsLowElimVertex, not_and_or, not_le] at hnlow
      rcases hnlow with hlt3 | hgt
      · have hle2 := exSeqActiveDeg_le_two_of_le_two hs hsep (Nat.le_of_lt_succ hlt3); omega
      · have hge := three_mul_le_exSeqActiveDeg_of_three_mul_le hs hno_oneway
          (u := ord i) (by omega)
        omega
    · rw [exSeqActiveDeg_eq_of_isLowElim hs hsep hkeep hlow]; exact hlow
  dsimp only [exDigraphStep]
  split_ifs with hex
  · set pred : Fin (Fintype.card V) → Prop := fun i ↦
      ord i ∈ s.keep ∧
        3 ≤ exSeqActiveDeg s (ExSeqVertex.orig (ord i)) ∧
        exSeqActiveDeg s (ExSeqVertex.orig (ord i)) ≤ 3 * d - 1
    set i₀ := Fin.find pred hex
    set u := ord i₀
    set u₀ := ExSeqVertex.orig u
    have hi₀ : u ∈ s.keep ∧ IsLowElimVertex D d u := (hpred_iff i₀).mp (Fin.find_spec hex)
    set inNb := (s.arcs.filter fun e ↦ e.2 = u₀ ∧ e.1 ≠ u₀).image Prod.fst
    set outNb := (s.arcs.filter fun e ↦ e.1 = u₀ ∧ e.2 ≠ u₀).image Prod.snd
    have hinNb_iff : ∀ z : ExSeqVertex V,
        z ∈ inNb ↔ ∃ v : V, z = ExSeqVertex.orig v ∧ D.Adj v u := by
      intro z; constructor
      · intro hz
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨he_mem, hb, _⟩ := Finset.mem_filter.mp he
        cases ha : e.1 with
        | orig v =>
          have hadj : (ExSeqVertex.orig v, ExSeqVertex.orig u) ∈ s.arcs := by
            change e.2 = ExSeqVertex.orig u at hb; rw [← ha, ← hb]; exact he_mem
          exact ⟨v, rfl, (hs.2.2.2.1 v u).mp hadj |>.2.2⟩
        | subdiv u' x y =>
          have hadj : (ExSeqVertex.subdiv u' x y, ExSeqVertex.orig u) ∈ s.arcs := by
            change e.2 = ExSeqVertex.orig u at hb; rw [← ha, ← hb]; exact he_mem
          have ⟨_, _⟩ := three_mul_d_le_of_subdiv_orig hs hsep hadj; have := hi₀.2.2; omega
      · rintro ⟨v, rfl, hvu⟩
        have hvk : v ∈ s.keep := hs.1 v (by
          have := hsep u v hi₀.2 (Or.inr hvu); simp only [IsLowElimVertex]; omega)
        have hne : ExSeqVertex.orig v ≠ u₀ := fun h ↦
          hDor.isLoopless.not_adj_self u (ExSeqVertex.orig.inj h ▸ hvu)
        exact Finset.mem_image.mpr ⟨(ExSeqVertex.orig v, u₀),
          Finset.mem_filter.mpr ⟨(hs.2.2.2.1 v u).mpr ⟨hvk, hi₀.1, hvu⟩, rfl, hne⟩, rfl⟩
    have houtNb_iff : ∀ z : ExSeqVertex V,
        z ∈ outNb ↔ ∃ w : V, z = ExSeqVertex.orig w ∧ D.Adj u w := by
      intro z; constructor
      · intro hz
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨he_mem, ha, _⟩ := Finset.mem_filter.mp he
        cases hb : e.2 with
        | orig w =>
          have hadj : (ExSeqVertex.orig u, ExSeqVertex.orig w) ∈ s.arcs := by
            change e.1 = ExSeqVertex.orig u at ha; rw [← ha, ← hb]; exact he_mem
          exact ⟨w, rfl, (hs.2.2.2.1 u w).mp hadj |>.2.2⟩
        | subdiv u' x y =>
          have hadj : (ExSeqVertex.orig u, ExSeqVertex.subdiv u' x y) ∈ s.arcs := by
            change e.1 = ExSeqVertex.orig u at ha; rw [← ha, ← hb]; exact he_mem
          have ⟨_, _⟩ := three_mul_d_le_of_orig_subdiv hs hsep hadj; have := hi₀.2.2; omega
      · rintro ⟨w, rfl, huw⟩
        have hwk : w ∈ s.keep := hs.1 w (by
          have := hsep u w hi₀.2 (Or.inl huw); simp only [IsLowElimVertex]; omega)
        have hne : ExSeqVertex.orig w ≠ u₀ := fun h ↦
          hDor.isLoopless.not_adj_self u (ExSeqVertex.orig.inj h ▸ huw)
        exact Finset.mem_image.mpr ⟨(u₀, ExSeqVertex.orig w),
          Finset.mem_filter.mpr ⟨(hs.2.2.2.1 u w).mpr ⟨hi₀.1, hwk, huw⟩, rfl, hne⟩, rfl⟩
    let pairs := inNb ×ˢ outNb
    let newVerts := pairs.image fun vw ↦ ExSeqVertex.subdiv u vw.1 vw.2
    let newInArcs := pairs.image fun vw ↦ (vw.1, ExSeqVertex.subdiv u vw.1 vw.2)
    let newOutArcs := pairs.image fun vw ↦ (ExSeqVertex.subdiv u vw.1 vw.2, vw.2)
    let s' : ExSeqState V :=
      { keep := s.keep.erase u
        verts := s.verts.erase u₀ ∪ newVerts
        arcs := (s.arcs.filter fun e ↦ e.1 ≠ u₀ ∧ e.2 ≠ u₀) ∪ newInArcs ∪ newOutArcs }
    have hverts_subdiv : ∀ u' x y, ExSeqVertex.subdiv u' x y ∈ s'.verts ↔
        ∃ v w, x = ExSeqVertex.orig v ∧ y = ExSeqVertex.orig w ∧
          IsLowElimVertex D d u' ∧ u' ∉ s'.keep ∧ D.Adj v u' ∧ D.Adj u' w := by
      intro u' x y; constructor
      · intro h
        rcases Finset.mem_union.mp h with h_old | h_new
        · obtain ⟨v, w, hxv, hyw, hu', hu'k, hvu', hu'w⟩ :=
            (hs.2.2.1 u' x y).mp (Finset.mem_erase.mp h_old).2
          exact ⟨v, w, hxv, hyw, hu', fun hm ↦ hu'k (Finset.mem_erase.mp hm).2, hvu', hu'w⟩
        · obtain ⟨vw, hvw, heq⟩ := Finset.mem_image.mp h_new
          obtain ⟨h1, h2⟩ := Finset.mem_product.mp hvw
          obtain ⟨v, hv⟩ := (hinNb_iff vw.1).mp h1
          obtain ⟨w, hw⟩ := (houtNb_iff vw.2).mp h2
          obtain ⟨rfl, rfl, rfl⟩ := ExSeqVertex.subdiv.inj heq
          exact ⟨v, w, hv.1, hw.1, hi₀.2, fun hm ↦ (Finset.mem_erase.mp hm).1 rfl, hv.2, hw.2⟩
      · rintro ⟨v, w, hxv, hyw, hu', hu'k, hvu', hu'w⟩
        by_cases hu'u : u' = u
        · subst hu'u
          refine Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨(ExSeqVertex.orig v, ExSeqVertex.orig w),
              Finset.mem_product.mpr ⟨(hinNb_iff _).mpr ⟨v, rfl, hvu'⟩,
                (houtNb_iff _).mpr ⟨w, rfl, hu'w⟩⟩, by rw [hxv, hyw]⟩)
        · have hu'k' : u' ∉ s.keep := fun hm ↦ hu'k (Finset.mem_erase.mpr ⟨hu'u, hm⟩)
          exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨by simp,
            (hs.2.2.1 u' x y).mpr ⟨v, w, hxv, hyw, hu', hu'k', hvu', hu'w⟩⟩)
    have hvalid' : IsValidSeqState D d s' := by
      refine ⟨?_, ?_, hverts_subdiv, ?_, ?_, ?_, ?_⟩
      · intro v hv; exact Finset.mem_erase.mpr ⟨fun h ↦ hv (h ▸ hi₀.2), hs.1 v hv⟩
      · intro v; constructor
        · intro h
          rcases Finset.mem_union.mp h with h_old | h_new
          · obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp h_old
            exact Finset.mem_erase.mpr ⟨fun hv ↦ hne (congrArg ExSeqVertex.orig hv),
              (hs.2.1 v).mp hmem⟩
          · obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h_new
            exact absurd heq (by simp)
        · intro hv
          obtain ⟨hne, hvk⟩ := Finset.mem_erase.mp hv
          exact Finset.mem_union_left _ (Finset.mem_erase.mpr
            ⟨fun h ↦ hne (ExSeqVertex.orig.inj h), (hs.2.1 v).mpr hvk⟩)
      · intro a b; constructor
        · intro h
          rcases Finset.mem_union.mp h with h1 | h_out
          · rcases Finset.mem_union.mp h1 with h_old | h_in
            · obtain ⟨hmem, h1ne, h2ne⟩ := Finset.mem_filter.mp h_old
              obtain ⟨ha, hb, hadj⟩ := (hs.2.2.2.1 a b).mp hmem
              exact ⟨Finset.mem_erase.mpr ⟨fun h ↦ h1ne (congrArg ExSeqVertex.orig h), ha⟩,
                Finset.mem_erase.mpr ⟨fun h ↦ h2ne (congrArg ExSeqVertex.orig h), hb⟩, hadj⟩
            · obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h_in
              exact absurd (Prod.ext_iff.mp heq).2 (by simp)
          · obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h_out
            exact absurd (Prod.ext_iff.mp heq).1 (by simp)
        · rintro ⟨ha, hb, hadj⟩
          obtain ⟨hane, hak⟩ := Finset.mem_erase.mp ha
          obtain ⟨hbne, hbk⟩ := Finset.mem_erase.mp hb
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr
            ⟨(hs.2.2.2.1 a b).mpr ⟨hak, hbk, hadj⟩,
              fun h ↦ hane (ExSeqVertex.orig.inj h), fun h ↦ hbne (ExSeqVertex.orig.inj h)⟩))
      · intro a u' x y; constructor
        · intro h
          rcases Finset.mem_union.mp h with h1 | h_out
          · rcases Finset.mem_union.mp h1 with h_old | h_in
            · obtain ⟨hvert, hx⟩ := (hs.2.2.2.2.1 a u' x y).mp (Finset.mem_filter.mp h_old).1
              exact ⟨Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨by simp, hvert⟩), hx⟩
            · obtain ⟨vw, hvw, heq⟩ := Finset.mem_image.mp h_in
              obtain ⟨h1, h2⟩ := Finset.mem_product.mp hvw
              obtain ⟨v, hv⟩ := (hinNb_iff vw.1).mp h1
              obtain ⟨w, hw⟩ := (houtNb_iff vw.2).mp h2
              have ha_eq : vw.1 = ExSeqVertex.orig a := (Prod.ext_iff.mp heq).1
              obtain ⟨rfl, rfl, rfl⟩ := ExSeqVertex.subdiv.inj (Prod.ext_iff.mp heq).2
              exact ⟨(hverts_subdiv u vw.1 vw.2).mpr
                ⟨v, w, hv.1, hw.1, hi₀.2, fun hm ↦ (Finset.mem_erase.mp hm).1 rfl, hv.2, hw.2⟩,
                ha_eq⟩
          · obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h_out
            exact absurd (Prod.ext_iff.mp heq).1 (by simp)
        · rintro ⟨hvert, hx⟩
          obtain ⟨v, w, hxv, hyw, hu', hu'k, hvu', hu'w⟩ := (hverts_subdiv u' x y).mp hvert
          have hva : v = a := ExSeqVertex.orig.inj (hxv.symm.trans hx); subst hva
          by_cases hu'u : u' = u
          · subst hu'u
            exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr
              ⟨(ExSeqVertex.orig v, ExSeqVertex.orig w), Finset.mem_product.mpr
                ⟨(hinNb_iff _).mpr ⟨v, rfl, hvu'⟩, (houtNb_iff _).mpr ⟨w, rfl, hu'w⟩⟩,
                by simp [hxv, hyw]⟩))
          · have hu'k' : u' ∉ s.keep := fun hm ↦ hu'k (Finset.mem_erase.mpr ⟨hu'u, hm⟩)
            have hadj_s : (ExSeqVertex.orig v, ExSeqVertex.subdiv u' x y) ∈ s.arcs :=
              (hs.2.2.2.2.1 v u' x y).mpr
                ⟨(hs.2.2.1 u' x y).mpr ⟨v, w, hxv, hyw, hu', hu'k', hvu', hu'w⟩, hx⟩
            have ha_ne_u : ExSeqVertex.orig v ≠ u₀ := fun heq ↦ by
              have hvu : v = u := ExSeqVertex.orig.inj heq
              have := hsep u' u hu' (Or.inr (hvu ▸ hvu')); have := hi₀.2.2; omega
            exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨hadj_s, ha_ne_u, by simp [u₀]⟩))
      · intro u' x y b; constructor
        · intro h
          rcases Finset.mem_union.mp h with h1 | h_out
          · rcases Finset.mem_union.mp h1 with h_old | h_in
            · obtain ⟨hvert, hy⟩ := (hs.2.2.2.2.2.1 u' x y b).mp (Finset.mem_filter.mp h_old).1
              exact ⟨Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨by simp, hvert⟩), hy⟩
            · obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h_in
              exact absurd (Prod.ext_iff.mp heq).2 (by simp)
          · obtain ⟨vw, hvw, heq⟩ := Finset.mem_image.mp h_out
            obtain ⟨h1, h2⟩ := Finset.mem_product.mp hvw
            obtain ⟨v, hv⟩ := (hinNb_iff vw.1).mp h1
            obtain ⟨w, hw⟩ := (houtNb_iff vw.2).mp h2
            obtain ⟨rfl, rfl, rfl⟩ := ExSeqVertex.subdiv.inj (Prod.ext_iff.mp heq).1
            have hb_eq : vw.2 = ExSeqVertex.orig b := (Prod.ext_iff.mp heq).2
            exact ⟨(hverts_subdiv u vw.1 vw.2).mpr
              ⟨v, w, hv.1, hw.1, hi₀.2, fun hm ↦ (Finset.mem_erase.mp hm).1 rfl, hv.2, hw.2⟩,
              hb_eq⟩
        · rintro ⟨hvert, hy⟩
          obtain ⟨v, w, hxv, hyw, hu', hu'k, hvu', hu'w⟩ := (hverts_subdiv u' x y).mp hvert
          have hwb : w = b := ExSeqVertex.orig.inj (hyw.symm.trans hy); subst hwb
          by_cases hu'u : u' = u
          · subst hu'u
            exact Finset.mem_union_right _ (Finset.mem_image.mpr
              ⟨(ExSeqVertex.orig v, ExSeqVertex.orig w), Finset.mem_product.mpr
                ⟨(hinNb_iff _).mpr ⟨v, rfl, hvu'⟩, (houtNb_iff _).mpr ⟨w, rfl, hu'w⟩⟩,
                by simp [hxv, hyw]⟩)
          · have hu'k' : u' ∉ s.keep := fun hm ↦ hu'k (Finset.mem_erase.mpr ⟨hu'u, hm⟩)
            have hadj_s : (ExSeqVertex.subdiv u' x y, ExSeqVertex.orig w) ∈ s.arcs :=
              (hs.2.2.2.2.2.1 u' x y w).mpr
                ⟨(hs.2.2.1 u' x y).mpr ⟨v, w, hxv, hyw, hu', hu'k', hvu', hu'w⟩, hy⟩
            have hb_ne_u : ExSeqVertex.orig w ≠ u₀ := fun heq ↦ by
              have hwu : w = u := ExSeqVertex.orig.inj heq
              have := hsep u' u hu' (Or.inl (hwu ▸ hu'w)); have := hi₀.2.2; omega
            exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨hadj_s, by simp [u₀], hb_ne_u⟩))
      · intro u₁ x₁ y₁ u₂ x₂ y₂ hmem
        rcases Finset.mem_union.mp hmem with h1 | h_out
        · rcases Finset.mem_union.mp h1 with h_old | h_in
          · exact hs.2.2.2.2.2.2 u₁ x₁ y₁ u₂ x₂ y₂ (Finset.mem_filter.mp h_old).1
          · obtain ⟨vw, hvw, heq⟩ := Finset.mem_image.mp h_in
            obtain ⟨_, hv⟩ := (hinNb_iff vw.1).mp (Finset.mem_product.mp hvw).1
            exact absurd (hv.1 ▸ (Prod.ext_iff.mp heq).1) (by simp)
        · obtain ⟨vw, hvw, heq⟩ := Finset.mem_image.mp h_out
          obtain ⟨_, hw⟩ := (houtNb_iff vw.2).mp (Finset.mem_product.mp hvw).2
          exact absurd (hw.1 ▸ (Prod.ext_iff.mp heq).2) (by simp)
    refine ⟨hvalid', fun _ ↦ ?_⟩
    have hfilt : (s'.keep).filter (IsLowElimVertex D d) =
        (s.keep.filter (IsLowElimVertex D d)).erase u := by
      ext x; simp only [s', Finset.mem_filter, Finset.mem_erase]; tauto
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_filter.mpr hi₀)]
    have hpos : 0 < #(s.keep.filter (IsLowElimVertex D d)) :=
      Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr hi₀⟩
    omega
  · refine ⟨hs, fun ⟨u, huk, hulow⟩ ↦ False.elim (hex ⟨ord.symm u, (hpred_iff _).mpr ?_⟩)⟩
    simpa using ⟨huk, hulow⟩

/-- **Ordering invariance (`paper.tex:299-300`)**: when no neighbor of an eliminated vertex has
degree `≤ 3 * d - 1` and no eliminated vertex is a source or sink, `exDigraphSeq D d ord` is
isomorphic to the canonical order-independent digraph `exDigraph D d`. -/
theorem exDigraphSeq_iso_exDigraph [Fintype V] {D : Digraph V} (hDor : D.IsOriented) {d : ℕ}
    (hsep : ∀ u v, IsLowElimVertex D d u → (D.Adj u v ∨ D.Adj v u) →
      3 * d ≤ Digraph.totalDegree D v)
    (hno_oneway : ∀ u, IsLowElimVertex D d u → 1 ≤ D.outDegree u ∧ 1 ≤ D.inDegree u)
    (ord : Fin (Fintype.card V) ≃ V) :
    Nonempty ((exDigraphSeq D d ord).Iso (exDigraph D d)) := by
  classical
  have hinv : ∀ k : ℕ, IsValidSeqState D d (exDigraphSeqState D d ord k) ∧
      #((exDigraphSeqState D d ord k).keep.filter (IsLowElimVertex D d)) + k ≤
        Fintype.card V ∨
      IsValidSeqState D d (exDigraphSeqState D d ord k) ∧
        ∀ u ∈ (exDigraphSeqState D d ord k).keep, ¬ IsLowElimVertex D d u := by
    intro k
    induction k with
    | zero =>
      left
      refine ⟨⟨fun _ _ ↦ Finset.mem_univ _, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · intro v; simp [exDigraphSeqState, exSeqInit]
      · intro u x y; simp [exDigraphSeqState, exSeqInit]
      · intro a b; simp [exDigraphSeqState, exSeqInit]
      · intro a u x y; simp [exDigraphSeqState, exSeqInit]
      · intro u x y b; simp [exDigraphSeqState, exSeqInit]
      · intro u₁ x₁ y₁ u₂ x₂ y₂; simp [exDigraphSeqState, exSeqInit]
      · simp only [exDigraphSeqState, Function.iterate_zero, id_eq, exSeqInit, add_zero]
        exact Finset.card_filter_le _ _
    | succ k ih =>
      have hk_valid : IsValidSeqState D d (exDigraphSeqState D d ord k) := by
        rcases ih with ⟨hv, _⟩ | ⟨hv, _⟩ <;> exact hv
      obtain ⟨hk1_valid, hdec⟩ := exDigraphStep_preserves hDor ord hsep hno_oneway hk_valid
      by_cases hex : ∃ u ∈ (exDigraphSeqState D d ord k).keep, IsLowElimVertex D d u
      · left
        have hstep := hdec hex
        rw [exDigraphSeqState, Function.iterate_succ_apply']
        refine ⟨hk1_valid, ?_⟩
        rcases ih with ⟨_, hle⟩ | ⟨_, hnone⟩
        · change #((exDigraphStep d ord (exDigraphSeqState D d ord k)).keep.filter
            (IsLowElimVertex D d)) + (k + 1) ≤ Fintype.card V; omega
        · obtain ⟨u, huk, hulow⟩ := hex; exact False.elim (hnone u huk hulow)
      · right; push Not at hex
        have hfix : exDigraphStep d ord (exDigraphSeqState D d ord k) =
            exDigraphSeqState D d ord k := by
          dsimp only [exDigraphStep]
          split_ifs with hpred
          · obtain ⟨i, hi_keep, hi_deg1, hi_deg2⟩ := hpred
            have hd1 : 1 ≤ d := by by_cases hd0 : d = 0 <;> [subst hd0; skip] <;> omega
            have hnot_low := hex (ord i) hi_keep
            simp only [IsLowElimVertex, not_and_or, not_le] at hnot_low
            rcases hnot_low with hlt3 | hgt
            · have := exSeqActiveDeg_le_two_of_le_two hk_valid hsep (Nat.le_of_lt_succ hlt3); omega
            · have := three_mul_le_exSeqActiveDeg_of_three_mul_le hk_valid hno_oneway
                (u := ord i) (by omega); omega
          · rfl
        rw [exDigraphSeqState, Function.iterate_succ_apply']
        change IsValidSeqState D d (exDigraphStep d ord (exDigraphSeqState D d ord k)) ∧
          ∀ u ∈ (exDigraphStep d ord (exDigraphSeqState D d ord k)).keep,
            ¬ IsLowElimVertex D d u
        rw [hfix]; exact ⟨hk_valid, hex⟩
  set sF := exDigraphSeqState D d ord (Fintype.card V)
  have hsF_valid : IsValidSeqState D d sF := by
    rcases hinv (Fintype.card V) with ⟨hv, _⟩ | ⟨hv, _⟩ <;> exact hv
  have hsF_none : ∀ u ∈ sF.keep, ¬ IsLowElimVertex D d u := by
    rcases hinv (Fintype.card V) with ⟨_, hle⟩ | ⟨_, hnone⟩
    · intro u huk hulow
      have hpos : 0 < #(sF.keep.filter (IsLowElimVertex D d)) :=
        Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨huk, hulow⟩⟩
      have hle' : #(sF.keep.filter (IsLowElimVertex D d)) + Fintype.card V ≤ Fintype.card V := hle
      omega
    · exact hnone
  have hkeep_iff : ∀ v : V, v ∈ sF.keep ↔ ¬ IsLowElimVertex D d v := fun v ↦
    ⟨hsF_none v, hsF_valid.1 v⟩
  have hsub_iff : ∀ u x y, ExSeqVertex.subdiv u x y ∈ sF.verts ↔
      ∃ v w, x = ExSeqVertex.orig v ∧ y = ExSeqVertex.orig w ∧
        IsLowElimVertex D d u ∧ D.Adj v u ∧ D.Adj u w := by
    intro u x y; rw [hsF_valid.2.2.1 u x y]; simp only [hkeep_iff, not_not]
    exact ⟨fun ⟨v, w, hxv, hyw, hu, _, hvu, huw⟩ ↦ ⟨v, w, hxv, hyw, hu, hvu, huw⟩,
      fun ⟨v, w, hxv, hyw, hu, hvu, huw⟩ ↦ ⟨v, w, hxv, hyw, hu, hu, hvu, huw⟩⟩
  let toFun : ExSeqFinalVertex D d ord → ExVertex D d
    | ⟨ExSeqVertex.orig v, hv⟩ => Sum.inl ⟨v, (hkeep_iff v).mp ((hsF_valid.2.1 v).mp hv)⟩
    | ⟨ExSeqVertex.subdiv u x y, hp⟩ =>
      let h := (hsub_iff u x y).mp hp
      Sum.inr ⟨(u, h.choose, h.choose_spec.choose), h.choose_spec.choose_spec.2.2⟩
  let invFun : ExVertex D d → ExSeqFinalVertex D d ord
    | Sum.inl a => ⟨ExSeqVertex.orig a.1, (hsF_valid.2.1 a.1).mpr ((hkeep_iff a.1).mpr a.2)⟩
    | Sum.inr p =>
      ⟨ExSeqVertex.subdiv p.1.1 (ExSeqVertex.orig p.1.2.1) (ExSeqVertex.orig p.1.2.2),
        (hsub_iff p.1.1 _ _).mpr ⟨p.1.2.1, p.1.2.2, rfl, rfl, p.2.1, p.2.2.1, p.2.2.2⟩⟩
  let e : ExSeqFinalVertex D d ord ≃ ExVertex D d :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun z ↦ by
        rcases z with ⟨val, hz⟩
        cases val with
        | orig v => rfl
        | subdiv u x y =>
          obtain ⟨hx, hy, _⟩ := ((hsub_iff u x y).mp hz).choose_spec.choose_spec
          exact Subtype.ext (congrArg₂ (ExSeqVertex.subdiv u) hx.symm hy.symm)
      right_inv := fun y ↦ by
        cases y with
        | inl a => rfl
        | inr p =>
          dsimp only [invFun, toFun]
          have h := (hsub_iff p.1.1 (ExSeqVertex.orig p.1.2.1) (ExSeqVertex.orig p.1.2.2)).mp
            ((hsub_iff p.1.1 _ _).mpr ⟨p.1.2.1, p.1.2.2, rfl, rfl, p.2.1, p.2.2.1, p.2.2.2⟩)
          obtain ⟨hx, hy, _⟩ := h.choose_spec.choose_spec
          exact congrArg Sum.inr (Subtype.ext (Prod.ext rfl
            (Prod.ext (ExSeqVertex.orig.inj hx.symm) (ExSeqVertex.orig.inj hy.symm)))) }
  refine ⟨RelIso.mk e ?_⟩
  intro ⟨x_val, hx⟩ ⟨y_val, hy⟩
  have he_orig : ∀ v (hv : ExSeqVertex.orig v ∈ sF.verts),
      e ⟨ExSeqVertex.orig v, hv⟩ = Sum.inl ⟨v, (hkeep_iff v).mp ((hsF_valid.2.1 v).mp hv)⟩ :=
    fun _ _ ↦ rfl
  have he_subdiv : ∀ u v w (hp : ExSeqVertex.subdiv u (ExSeqVertex.orig v) (ExSeqVertex.orig w) ∈
      sF.verts) (hp' : IsLowElimVertex D d u ∧ D.Adj v u ∧ D.Adj u w),
      e ⟨ExSeqVertex.subdiv u (ExSeqVertex.orig v) (ExSeqVertex.orig w), hp⟩ =
        Sum.inr ⟨(u, v, w), hp'⟩ := by
    intro u v w hp hp'
    change toFun ⟨ExSeqVertex.subdiv u (ExSeqVertex.orig v) (ExSeqVertex.orig w), hp⟩ = _
    dsimp only [toFun]
    obtain ⟨hx', hy', _⟩ :=
      ((hsub_iff u (ExSeqVertex.orig v) (ExSeqVertex.orig w)).mp hp).choose_spec.choose_spec
    exact congrArg Sum.inr (Subtype.ext (Prod.ext rfl
      (Prod.ext (ExSeqVertex.orig.inj hx'.symm) (ExSeqVertex.orig.inj hy'.symm))))
  cases x_val with
  | orig a =>
    cases y_val with
    | orig b =>
      have ha : a ∈ sF.keep := (hsF_valid.2.1 a).mp hx
      have hb : b ∈ sF.keep := (hsF_valid.2.1 b).mp hy
      rw [he_orig a hx, he_orig b hy]
      simp only [exDigraph_adj_inl_inl, exDigraphSeq, exSeqDigraph]
      rw [hsF_valid.2.2.2.1 a b]; simp [ha, hb]
    | subdiv u x' y' =>
      obtain ⟨v, w, hxv, hyw, hu, hvu, huw⟩ := (hsub_iff u x' y').mp hy
      subst hxv hyw
      rw [he_orig a hx, he_subdiv u v w hy ⟨hu, hvu, huw⟩]
      simp only [exDigraph_adj_inl_inr, exDigraphSeq, exSeqDigraph]
      rw [hsF_valid.2.2.2.2.1]
      simp [show ExSeqVertex.subdiv u (ExSeqVertex.orig v) (ExSeqVertex.orig w) ∈ sF.verts from hy,
        eq_comm]
  | subdiv u x' y' =>
    obtain ⟨v, w, hxv, hyw, hu, hvu, huw⟩ := (hsub_iff u x' y').mp hx
    subst hxv hyw
    cases y_val with
    | orig b =>
      rw [he_subdiv u v w hx ⟨hu, hvu, huw⟩, he_orig b hy]
      simp only [exDigraph_adj_inr_inl, exDigraphSeq, exSeqDigraph]
      rw [hsF_valid.2.2.2.2.2.1]
      simp [show ExSeqVertex.subdiv u (ExSeqVertex.orig v) (ExSeqVertex.orig w) ∈ sF.verts from hx,
        eq_comm]
    | subdiv u₂ x₂ y₂ =>
      obtain ⟨v₂, w₂, hx₂, hy₂, hu₂, hvu₂, huw₂⟩ := (hsub_iff u₂ x₂ y₂).mp hy
      subst hx₂ hy₂
      rw [he_subdiv u v w hx ⟨hu, hvu, huw⟩, he_subdiv u₂ v₂ w₂ hy ⟨hu₂, hvu₂, huw₂⟩]
      simp only [exDigraph_adj_inr_inr, exDigraphSeq, exSeqDigraph, false_iff]
      exact hsF_valid.2.2.2.2.2.2 u _ _ u₂ _ _

/-- Any two vertex orderings `σ` and `τ` produce isomorphic extended digraphs
`exDigraphSeq D d σ ≃ exDigraphSeq D d τ` (`paper.tex:299-300`). -/
theorem exDigraphSeq_iso_of_indep [Fintype V] {D : Digraph V} (hDor : D.IsOriented) {d : ℕ}
    (hsep : ∀ u v, IsLowElimVertex D d u → (D.Adj u v ∨ D.Adj v u) →
      3 * d ≤ Digraph.totalDegree D v)
    (hno_oneway : ∀ u, IsLowElimVertex D d u → 1 ≤ D.outDegree u ∧ 1 ≤ D.inDegree u)
    (σ τ : Fin (Fintype.card V) ≃ V) :
    Nonempty ((exDigraphSeq D d σ).Iso (exDigraphSeq D d τ)) := by
  obtain ⟨φ₁⟩ := exDigraphSeq_iso_exDigraph hDor hsep hno_oneway σ
  obtain ⟨φ₂⟩ := exDigraphSeq_iso_exDigraph hDor hsep hno_oneway τ
  exact ⟨φ₁.trans φ₂.symm⟩

end EliminationSequence

/-! ### 3. Vertex Bound and Degeneracy of `exDigraph D d` (`paper.tex:662-675`) -/

section BoundsAndDegeneracy

variable {V : Type*}

/-- **Vertex count bound (`paper.tex:662-672`)**:
`|V(exDigraph D d)| ≤ (1 + 9 * d ^ 2 / 4) * |V|`. -/
theorem exDigraph_card_le [Fintype V] (D : Digraph V) (d : ℕ) :
    (Fintype.card (ExVertex D d) : ℝ) ≤ (1 + 9 * (d : ℝ) ^ 2 / 4) * (Fintype.card V : ℝ) := by
  classical
  have hkeep_le : Fintype.card (ExKeep D d) ≤ Fintype.card V :=
    Fintype.card_subtype_le _
  let fib (u : V) : Finset (V × V) :=
    (Finset.univ.filter fun v ↦ D.Adj v u) ×ˢ (Finset.univ.filter fun w ↦ D.Adj u w)
  have hfib_card : ∀ u : V, #(fib u) = D.inDegree u * D.outDegree u := by
    intro u
    rw [Finset.card_product, Digraph.inDegree_eq_card_filter, Digraph.outDegree_eq_card_filter]
  have hsubdiv_le : Fintype.card (ExSubdiv D d) ≤
      ∑ u ∈ Finset.univ.filter (IsLowElimVertex D d), #(fib u) := by
    have hcard_eq : Fintype.card (ExSubdiv D d) =
        #((Finset.univ.filter (IsLowElimVertex D d)).sigma fib) := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr ⟨fun p ↦ ⟨⟨p.1.1, (p.1.2.1, p.1.2.2)⟩, ?_⟩,
        fun q ↦ ⟨(q.1.1, q.1.2.1, q.1.2.2), ?_⟩, fun p ↦ Subtype.ext rfl, fun q ↦ Subtype.ext rfl⟩
      · rw [Finset.mem_sigma, Finset.mem_filter]
        refine ⟨⟨Finset.mem_univ _, p.2.1⟩, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2.2.1⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2.2.2⟩
      · have hq := Finset.mem_sigma.mp q.2
        have hlow := (Finset.mem_filter.mp hq.1).2
        have hprod := Finset.mem_product.mp hq.2
        exact ⟨hlow, (Finset.mem_filter.mp hprod.1).2, (Finset.mem_filter.mp hprod.2).2⟩
    rw [hcard_eq, Finset.card_sigma]
  have hfour_subdiv : 4 * Fintype.card (ExSubdiv D d) ≤ 9 * d ^ 2 * Fintype.card V := by
    calc 4 * Fintype.card (ExSubdiv D d)
        ≤ ∑ u ∈ Finset.univ.filter (IsLowElimVertex D d), 4 * #(fib u) := by
          rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left 4 hsubdiv_le
      _ ≤ ∑ _ ∈ Finset.univ.filter (IsLowElimVertex D d), 9 * d ^ 2 := by
          refine Finset.sum_le_sum fun u hu ↦ ?_
          have hlow : IsLowElimVertex D d u := (Finset.mem_filter.mp hu).2
          rw [hfib_card u]
          have hamgm : 4 * (D.inDegree u * D.outDegree u) ≤ (Digraph.totalDegree D u) ^ 2 := by
            rw [Digraph.totalDegree_def]
            have hint :
                (4 : ℤ) * ((D.inDegree u : ℤ) * (D.outDegree u : ℤ)) ≤
                  ((D.outDegree u : ℤ) + (D.inDegree u : ℤ)) ^ 2 := by
              nlinarith [sq_nonneg ((D.outDegree u : ℤ) - (D.inDegree u : ℤ))]
            exact_mod_cast hint
          have hdeg_le : Digraph.totalDegree D u ≤ 3 * d :=
            hlow.2.trans (Nat.sub_le (3 * d) 1)
          calc 4 * (D.inDegree u * D.outDegree u)
              ≤ (Digraph.totalDegree D u) ^ 2 := hamgm
            _ ≤ (3 * d) ^ 2 := Nat.pow_le_pow_left hdeg_le 2
            _ = 9 * d ^ 2 := by ring
      _ = #(Finset.univ.filter (IsLowElimVertex D d)) * (9 * d ^ 2) := by
          simp [Finset.sum_const, smul_eq_mul]
      _ ≤ Fintype.card V * (9 * d ^ 2) :=
          Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
      _ = 9 * d ^ 2 * Fintype.card V := by ring
  have htot_nat : 4 * Fintype.card (ExVertex D d) ≤ (4 + 9 * d ^ 2) * Fintype.card V := by
    rw [Fintype.card_sum]
    calc 4 * (Fintype.card (ExKeep D d) + Fintype.card (ExSubdiv D d))
        = 4 * Fintype.card (ExKeep D d) + 4 * Fintype.card (ExSubdiv D d) := by ring
      _ ≤ 4 * Fintype.card V + 9 * d ^ 2 * Fintype.card V := by omega
      _ = (4 + 9 * d ^ 2) * Fintype.card V := by ring
  have htot_real : (4 : ℝ) * (Fintype.card (ExVertex D d) : ℝ) ≤
      (4 + 9 * (d : ℝ) ^ 2) * (Fintype.card V : ℝ) := by
    exact_mod_cast htot_nat
  linarith

/-- **Degeneracy preservation (`paper.tex:673`)**: if `1 ≤ d` and `D` is an orientation of a
`d`-degenerate simple graph `G`, then the underlying simple graph of `exDigraph D d` is
`d`-degenerate. -/
theorem exDigraph_isSubgraphDegenerate [Fintype V] {D : Digraph V} {G : SimpleGraph V}
    (hDG : D.IsOrientationOf G) {d : ℕ} (hd : 1 ≤ d) (hdeg : G.IsSubgraphDegenerate d) :
    (exDigraph D d).toSimpleGraphInclusive.IsSubgraphDegenerate d := by
  classical
  rw [SimpleGraph.isSubgraphDegenerate_iff_forall_induce]
  intro S hS
  by_cases hex_inr : ∃ p : ExSubdiv D d, Sum.inr p ∈ S
  · obtain ⟨p, hpS⟩ := hex_inr
    have hd2 : 2 ≤ d := by
      by_contra hlt
      have hd1 : d = 1 := by omega
      have hlow := p.2.1
      simp only [IsLowElimVertex, hd1] at hlow
      omega
    refine ⟨⟨Sum.inr p, hpS⟩, ?_⟩
    have hdeg_le2 : ((exDigraph D d).toSimpleGraphInclusive.induce (S : Set (ExVertex D d))).degree
        ⟨Sum.inr p, hpS⟩ ≤ 2 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Fintype.card_coe]
      let f : (((exDigraph D d).toSimpleGraphInclusive.induce
          (S : Set (ExVertex D d))).neighborFinset ⟨Sum.inr p, hpS⟩) → Bool := fun y ↦
        match y.1.1 with
        | Sum.inl b => decide (b.1 = p.1.2.1)
        | Sum.inr _ => false
      have hinj : Function.Injective f := by
        intro y₁ y₂ heq
        have hadj₁ := (SimpleGraph.mem_neighborFinset _ _ _).mp y₁.2
        have hadj₂ := (SimpleGraph.mem_neighborFinset _ _ _).mp y₂.2
        simp only [SimpleGraph.comap_adj, Function.Embedding.coe_subtype,
          Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, ne_eq] at hadj₁ hadj₂
        cases hy₁ : y₁.1.1 with
        | inr q₁ =>
          rw [hy₁] at hadj₁
          simp [exDigraph] at hadj₁
        | inl b₁ =>
          cases hy₂ : y₂.1.1 with
          | inr q₂ =>
            rw [hy₂] at hadj₂
            simp [exDigraph] at hadj₂
          | inl b₂ =>
            rw [hy₁] at hadj₁; rw [hy₂] at hadj₂
            simp only [exDigraph] at hadj₁ hadj₂
            simp only [f, hy₁, hy₂] at heq
            have hb_eq : b₁.1 = b₂.1 := by
              by_cases hb1 : b₁.1 = p.1.2.1
              · have htrue : decide (b₁.1 = p.1.2.1) = true := decide_eq_true hb1
                rw [htrue] at heq
                exact hb1.trans (of_decide_eq_true heq.symm).symm
              · have hfalse : decide (b₁.1 = p.1.2.1) = false := decide_eq_false hb1
                rw [hfalse] at heq
                have hb2 : b₂.1 ≠ p.1.2.1 := of_decide_eq_false heq.symm
                exact (hadj₁.2.resolve_right hb1).trans (hadj₂.2.resolve_right hb2).symm
            apply Subtype.ext; apply Subtype.ext
            rw [hy₁, hy₂]
            exact congrArg Sum.inl (Subtype.ext hb_eq)
      exact (Fintype.card_le_of_injective f hinj).trans (by simp)
    exact hdeg_le2.trans hd2
  · push Not at hex_inr
    have hmap_v : ∀ x : (S : Set (ExVertex D d)), ∃ a : ExKeep D d, x.1 = Sum.inl a := by
      intro x
      cases hx : x.1 with
      | inl a => exact ⟨a, rfl⟩
      | inr p => exact False.elim (hex_inr p (hx ▸ x.2))
    let emb : ((exDigraph D d).toSimpleGraphInclusive.induce (S : Set (ExVertex D d))) ↪g G :=
      { toFun := fun x ↦ (hmap_v x).choose.1
        inj' := fun x₁ x₂ heq ↦ by
          apply Subtype.ext
          rw [(hmap_v x₁).choose_spec, (hmap_v x₂).choose_spec]
          exact congrArg Sum.inl (Subtype.ext heq)
        map_rel_iff' := by
          intro x₁ x₂
          change G.Adj (hmap_v x₁).choose.1 (hmap_v x₂).choose.1 ↔
            ((exDigraph D d).toSimpleGraphInclusive.induce (S : Set (ExVertex D d))).Adj x₁ x₂
          simp only [SimpleGraph.comap_adj, Function.Embedding.coe_subtype,
            Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, ne_eq]
          have hs1 := (hmap_v x₁).choose_spec
          have hs2 := (hmap_v x₂).choose_spec
          generalize (hmap_v x₁).choose = a₁ at hs1 ⊢
          generalize (hmap_v x₂).choose = a₂ at hs2 ⊢
          rw [hs1, hs2]
          dsimp [exDigraph]
          have hxy := congrFun (congrFun (SimpleGraph.ext_iff.mp hDG.toSimpleGraphInclusive_eq)
            a₁.1) a₂.1
          simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, ne_eq] at hxy
          rw [← hxy]
          simp only [Sum.inl.injEq, Subtype.val_injective.ne_iff] }
    have hdegS := hdeg.of_embedding emb
    rw [SimpleGraph.isSubgraphDegenerate_iff_forall_induce] at hdegS
    have huniv : (Finset.univ : Finset (S : Set (ExVertex D d))).Nonempty := by
      obtain ⟨x, hx⟩ := hS
      exact ⟨⟨x, hx⟩, Finset.mem_univ _⟩
    obtain ⟨v, hvdeg⟩ := hdegS Finset.univ huniv
    have hdeg_eq :
        ((exDigraph D d).toSimpleGraphInclusive.induce (S : Set (ExVertex D d))).degree v.1 =
          (((exDigraph D d).toSimpleGraphInclusive.induce (S : Set (ExVertex D d))).induce
            ((Finset.univ : Finset (S : Set (ExVertex D d))) :
              Set (S : Set (ExVertex D d)))).degree v := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree,
        ← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun x _ ↦ ⟨x, Finset.mem_univ x⟩) (fun x hx ↦ ?_)
        (fun _ _ _ _ h ↦ Subtype.ext_iff.mp h) (fun y hy ↦ ⟨y.1, ?_, by ext; rfl⟩)
      · simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.comap_adj,
          Function.Embedding.coe_subtype] at hx ⊢
        exact hx
      · simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.comap_adj,
          Function.Embedding.coe_subtype] at hy ⊢
        exact hy
    exact ⟨v.1, hdeg_eq.le.trans hvdeg⟩

end BoundsAndDegeneracy

/-! ### 4. Homomorphism Equivalence (`Lemma: extendedEquiv`, `paper.tex:456-527`) -/

section ExtendedEquivalence

variable {V W : Type*}

/-- **Lemma (`Lemma: extendedEquiv`, `paper.tex:456-527`)**: let `2 ≤ d`, let `T` be an oriented
`(3 * d - 1, 1)`-comprehensive digraph, and let `D` be an oriented digraph whose vertices of
degree `≤ 3 * d - 1` form an independent set and include no sources or sinks. Then `D` admits a
homomorphism to `T` if and only if `exDigraph D d` admits a homomorphism to `T`. -/
theorem extendedEquiv [Fintype V] [Finite W] {d : ℕ} (hd : 2 ≤ d) {D : Digraph V}
    (hDor : D.IsOriented) {T : Digraph W} (hTor : T.IsOriented)
    (hT : IsComprehensive T (3 * d - 1) 1)
    (hindep : ∀ u v : V, Digraph.totalDegree D u ≤ 3 * d - 1 →
      Digraph.totalDegree D v ≤ 3 * d - 1 → ¬ D.Adj u v) :
    Nonempty (D.Hom T) ↔ Nonempty ((exDigraph D d).Hom T) := by
  classical
  cases nonempty_fintype W
  have hT2 : IsComprehensive T 2 1 := by
    have hk : 2 ≤ 3 * d - 1 := by omega
    have hit := comp_step_iterate hTor (by decide : 1 ≤ 2) hk hT
    exact hit.mono (Nat.le_mul_of_pos_right 1 (Nat.two_pow_pos _))
  constructor
  · rintro ⟨φ⟩
    have hex_sub : ∀ p : ExSubdiv D d, ∃ q : W,
        T.Adj (φ p.1.2.1) q ∧ T.Adj q (φ p.1.2.2) := by
      intro p
      let S : Finset V := {p.1.2.1, p.1.2.2}
      have hsep : ∀ u₁ u₂ : S, D.Adj u₁.1 p.1.1 → D.Adj p.1.1 u₂.1 → φ u₁.1 ≠ φ u₂.1 := by
        intro u₁ u₂ hu₁ hu₂ heq
        have ht1 : T.Adj (φ u₁.1) (φ p.1.1) := φ.map_rel hu₁
        have ht2 : T.Adj (φ p.1.1) (φ u₂.1) := φ.map_rel hu₂
        rw [heq] at ht1
        exact hTor.not_adj_symm ht1 ht2
      have hdeg_le : ∀ [DecidablePred fun u ↦ D.Adj u p.1.1 ∨ D.Adj p.1.1 u],
          #(S.filter fun u ↦ D.Adj u p.1.1 ∨ D.Adj p.1.1 u) ≤ 2 := by
        intro _
        exact (Finset.card_filter_le _ _).trans Finset.card_le_two
      obtain ⟨q, hq_out, hq_in⟩ := extend_hom_of_comprehensive hTor (by decide : 1 ≤ 2) hT2
        S p.1.1 (fun u : S ↦ φ u.1) hsep hdeg_le
      refine ⟨q, ?_, ?_⟩
      · exact hq_in ⟨p.1.2.1, Finset.mem_insert_self _ _⟩ p.2.2.1
      · exact hq_out ⟨p.1.2.2, Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _))⟩
          p.2.2.2
    refine ⟨⟨fun x ↦ match x with
      | Sum.inl a => φ a.1
      | Sum.inr p => (hex_sub p).choose, ?_⟩⟩
    intro x y hxy
    cases x with
    | inl a =>
      cases y with
      | inl b => exact φ.map_rel hxy
      | inr p =>
        dsimp [exDigraph] at hxy
        dsimp only
        rw [hxy]
        exact (hex_sub p).choose_spec.1
    | inr p =>
      cases y with
      | inl b =>
        dsimp [exDigraph] at hxy
        dsimp only
        rw [hxy]
        exact (hex_sub p).choose_spec.2
      | inr _ => exact False.elim hxy
  · rintro ⟨ψ⟩
    let Skeep : Finset V := Finset.univ.filter fun v ↦ ¬ IsLowElimVertex D d v
    have hsep_low : ∀ u v, IsLowElimVertex D d u → (D.Adj u v ∨ D.Adj v u) → v ∈ Skeep := by
      intro u v hu hadj
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ v, fun hv ↦ ?_⟩
      rcases hadj with huv | hvu
      · exact hindep u v hu.2 hv.2 huv
      · exact hindep v u hv.2 hu.2 hvu
    have hex_u : ∀ u : V, ∀ hu : IsLowElimVertex D d u, ∃ q : W,
        (∀ w (huw : D.Adj u w),
          T.Adj q (ψ (Sum.inl ⟨w, (Finset.mem_filter.mp (hsep_low u w hu (Or.inl huw))).2⟩))) ∧
        (∀ v (hvu : D.Adj v u),
          T.Adj (ψ (Sum.inl ⟨v, (Finset.mem_filter.mp (hsep_low u v hu (Or.inr hvu))).2⟩)) q) := by
      intro u hu
      let φS : Skeep → W := fun x ↦ ψ (Sum.inl ⟨x.1, (Finset.mem_filter.mp x.2).2⟩)
      have hsep_u : ∀ v w : Skeep, D.Adj v.1 u → D.Adj u w.1 → φS v ≠ φS w := by
        intro v w hvu huw heq
        let p : ExSubdiv D d := ⟨(u, v.1, w.1), hu, hvu, huw⟩
        have h1 : (exDigraph D d).Adj (Sum.inl ⟨v.1, (Finset.mem_filter.mp v.2).2⟩) (Sum.inr p) :=
          rfl
        have h2 : (exDigraph D d).Adj (Sum.inr p) (Sum.inl ⟨w.1, (Finset.mem_filter.mp w.2).2⟩) :=
          rfl
        have ht1 : T.Adj (φS v) (ψ (Sum.inr p)) := ψ.map_rel h1
        have ht2 : T.Adj (ψ (Sum.inr p)) (φS w) := ψ.map_rel h2
        rw [heq] at ht1
        exact hTor.not_adj_symm ht1 ht2
      have hdeg_le : ∀ [DecidablePred fun z ↦ D.Adj z u ∨ D.Adj u z],
          #(Skeep.filter fun z ↦ D.Adj z u ∨ D.Adj u z) ≤ 3 * d - 1 := by
        intro _
        let G : SimpleGraph V := D.toSimpleGraphInclusive
        have hDG : D.IsOrientationOf G := by
          rw [Digraph.isOrientationOf_iff]; exact ⟨hDor, rfl⟩
        have hsub : Skeep.filter (fun z ↦ D.Adj z u ∨ D.Adj u z) ⊆ G.neighborFinset u := by
          intro z hz
          rw [SimpleGraph.mem_neighborFinset]
          rcases (Finset.mem_filter.mp hz).2 with hzu | huz
          · exact (hDG.adj_of_adj hzu).symm
          · exact hDG.adj_of_adj huz
        have hcard_nb : #(G.neighborFinset u) = Digraph.totalDegree D u := by
          rw [G.card_neighborFinset_eq_degree, ← digraphTotalDegree_eq_degree hDG u]; rfl
        exact (Finset.card_le_card hsub).trans (hcard_nb ▸ hu.2)
      obtain ⟨q, hq_out, hq_in⟩ := extend_hom_of_comprehensive hTor (by omega : 1 ≤ 3 * d - 1)
        hT Skeep u φS hsep_u hdeg_le
      refine ⟨q, fun w huw ↦ ?_, fun v hvu ↦ ?_⟩
      · exact hq_out ⟨w, hsep_low u w hu (Or.inl huw)⟩ huw
      · exact hq_in ⟨v, hsep_low u v hu (Or.inr hvu)⟩ hvu
    refine ⟨⟨fun v ↦ if hv : IsLowElimVertex D d v then (hex_u v hv).choose
      else ψ (Sum.inl ⟨v, hv⟩), ?_⟩⟩
    intro x y hxy
    by_cases hx : IsLowElimVertex D d x <;> by_cases hy : IsLowElimVertex D d y
    · exact False.elim (hindep x y hx.2 hy.2 hxy)
    · simp only [hx, hy, ↓reduceDIte]
      exact (hex_u x hx).choose_spec.1 y hxy
    · simp only [hx, hy, ↓reduceDIte]
      exact (hex_u y hy).choose_spec.2 x hxy
    · simp only [hx, hy, ↓reduceDIte]
      exact ψ.map_rel (a := Sum.inl ⟨x, hx⟩) (b := Sum.inl ⟨y, hy⟩) hxy

/-- **Iterative form of `Lemma: extendedEquiv` (`paper.tex:456-463`)**: `D` admits a homomorphism
to `T` if and only if `exDigraphSeq D d ord` admits a homomorphism to `T`. -/
theorem extendedEquiv_seq [Fintype V] [Finite W] {d : ℕ} (hd : 2 ≤ d) {D : Digraph V}
    (hDor : D.IsOriented) {T : Digraph W} (hTor : T.IsOriented)
    (hT : IsComprehensive T (3 * d - 1) 1)
    (hindep : ∀ u v : V, Digraph.totalDegree D u ≤ 3 * d - 1 →
      Digraph.totalDegree D v ≤ 3 * d - 1 → ¬ D.Adj u v)
    (hno_oneway : ∀ v : V, Digraph.totalDegree D v ≤ 3 * d - 1 →
      1 ≤ D.outDegree v ∧ 1 ≤ D.inDegree v)
    (ord : Fin (Fintype.card V) ≃ V) :
    Nonempty (D.Hom T) ↔ Nonempty ((exDigraphSeq D d ord).Hom T) := by
  have hsep : ∀ u v, IsLowElimVertex D d u → (D.Adj u v ∨ D.Adj v u) →
      3 * d ≤ Digraph.totalDegree D v := by
    intro u v hu hadj
    by_contra hlt
    have hv_le : Digraph.totalDegree D v ≤ 3 * d - 1 := by omega
    rcases hadj with huv | hvu
    · exact hindep u v hu.2 hv_le huv
    · exact hindep v u hv_le hu.2 hvu
  obtain ⟨φ⟩ := exDigraphSeq_iso_exDigraph hDor hsep
    (fun u hu ↦ hno_oneway u hu.2) ord
  rw [extendedEquiv hd hDor hTor hT hindep]
  exact ⟨fun ⟨ψ⟩ ↦ ⟨⟨fun x ↦ ψ (φ x), fun huv ↦ ψ.map_rel (φ.map_rel_iff.mpr huv)⟩⟩,
    fun ⟨ψ⟩ ↦ ⟨⟨fun y ↦ ψ (φ.symm y), fun huv ↦ ψ.map_rel (φ.symm.map_rel_iff.mpr huv)⟩⟩⟩

end ExtendedEquivalence

end Papers.arxiv_2607_22915
