module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Lauerbach, Konstanty
   Junosza-Szaniawski, Marie Diana Sieper, Alexander Wolff, "The Parameterized Complexity of
   Coloring Mixed Graphs", arXiv:2604.15274, https://arxiv.org/abs/2604.15274. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_15274.ParametersCliqueWidth

import Mathlib.Computability.Primrec.Basic
import TauCeti.Computability.Primrec.Bitwise

/-!
# Directed vs. Mixed Clique-Width and Canonical Expressions (`arXiv:2604.15274`)

This module formalizes Appendix Claims 1 and 2 (`paper.tex:1155–1165`) and Proposition 2
(`\label{prop:cwm-tw}`, `paper.tex:519–525, 1144–1176`) of *"The Parameterized Complexity of
Coloring Mixed Graphs"* (`arXiv:2604.15274`) under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2604_15274

open Function PaperLib PaperLib.Digraph

/-! ### 1. Canonical, Irredundant, and Separated Directed Expressions -/

/-- Whether a directed `k`-expression constructs a digraph `D` up to isomorphism. -/
@[expose] def DirCwConstructs {k : ℕ} {V : Type*} (e : DirCwExpr k) (D : Digraph V) : Prop :=
  Nonempty (DigraphIso e.digraph D)

/-- Irredundancy of a directed `k`-expression (`paper.tex:1153`): every `.arc s d` operation adds
arcs only between label classes that currently have no arc from `s` to `d`. -/
def DirCwIsIrredundant {k : ℕ} : DirCwExpr k → Prop
  | .empty => True
  | .vertex _ => True
  | .union e₁ e₂ => DirCwIsIrredundant e₁ ∧ DirCwIsIrredundant e₂
  | .arc s d _ e =>
      DirCwIsIrredundant e ∧ ∀ x y : e.Vertex, e.label x = s → e.label y = d → ¬ e.digraph.Adj x y
  | .relabel _ _ e => DirCwIsIrredundant e

/-- Whether a directed `k`-expression contains no `.relabel` at its top level before any `.union`
(i.e. consists only of `.arc` layers above a non-relabel core). -/
def DirCwNoTopRelabel {k : ℕ} : DirCwExpr k → Prop
  | .empty => True
  | .vertex _ => True
  | .union _ _ => True
  | .arc _ _ _ e => DirCwNoTopRelabel e
  | .relabel _ _ _ => False

/-- Canonicality of a directed `k`-expression (`paper.tex:1154`): between any two union operations,
all `.arc` operations appear before all `.relabel` operations (i.e. no `.arc` immediately wraps a
`.relabel`). -/
def DirCwIsCanonical {k : ℕ} : DirCwExpr k → Prop
  | .empty => True
  | .vertex _ => True
  | .union e₁ e₂ => DirCwIsCanonical e₁ ∧ DirCwIsCanonical e₂
  | .arc _ _ _ e => DirCwIsCanonical e ∧ DirCwNoTopRelabel e
  | .relabel _ _ e => DirCwIsCanonical e

/-- Separability of a directed `k`-expression (`paper.tex:1162`): at every `.union e₁ e₂`, the
label sets of `e₁` and `e₂` are disjoint. -/
def DirCwIsSeparated {k : ℕ} : DirCwExpr k → Prop
  | .empty => True
  | .vertex _ => True
  | .union e₁ e₂ =>
      DirCwIsSeparated e₁ ∧ DirCwIsSeparated e₂ ∧
        ∀ (x : e₁.Vertex) (y : e₂.Vertex), e₁.label x ≠ e₂.label y
  | .arc _ _ _ e => DirCwIsSeparated e
  | .relabel _ _ e => DirCwIsSeparated e

/-- Helper applying a list of arcs to a `DirCwExpr k`. -/
private def addDirArcs {k : ℕ} : List {p : Fin k × Fin k // p.1 ≠ p.2} →
    DirCwExpr k → DirCwExpr k
  | [], e => e
  | ⟨(s, d), hne⟩ :: rest, e => addDirArcs rest (.arc s d hne e)

private def addDirArcsEquiv {k : ℕ} :
    (L : List {p : Fin k × Fin k // p.1 ≠ p.2}) → (e : DirCwExpr k) →
      (addDirArcs L e).Vertex ≃ e.Vertex
  | [], _ => Equiv.refl _
  | ⟨(s, d), hne⟩ :: rest, e => addDirArcsEquiv rest (.arc s d hne e)

private theorem addDirArcs_spec {k : ℕ} :
    ∀ (L : List {p : Fin k × Fin k // p.1 ≠ p.2}) (e : DirCwExpr k),
      (∀ x, (addDirArcs L e).label x = e.label (addDirArcsEquiv L e x)) ∧
      (∀ x y, (addDirArcs L e).digraph.Adj x y ↔
        e.digraph.Adj (addDirArcsEquiv L e x) (addDirArcsEquiv L e y) ∨
          ∃ p ∈ L, e.label (addDirArcsEquiv L e x) = p.1.1 ∧
            e.label (addDirArcsEquiv L e y) = p.1.2) ∧
      (DirCwIsSeparated e → DirCwIsSeparated (addDirArcs L e)) ∧
      (DirCwNoTopRelabel e → DirCwNoTopRelabel (addDirArcs L e)) ∧
      (DirCwIsCanonical e → DirCwNoTopRelabel e → DirCwIsCanonical (addDirArcs L e))
  | [], _ => ⟨fun _ ↦ rfl, fun _ _ ↦ by
      simp only [addDirArcs, addDirArcsEquiv, List.not_mem_nil, false_and, exists_false, or_false]
      rfl,
      id, id, fun h _ ↦ h⟩
  | ⟨(s, d), hne⟩ :: rest, e => by
      obtain ⟨hl, ha, hs, hn, hc⟩ := addDirArcs_spec rest (.arc s d hne e)
      refine ⟨fun x ↦ ?_, fun x y ↦ ?_,
        hs, hn, fun hcan hntr ↦ hc ⟨hcan, hntr⟩ hntr⟩
      · change (addDirArcs rest (.arc s d hne e)).label x = _
        rw [hl x, DirCwExpr.label_arc]; rfl
      · change (addDirArcs rest (.arc s d hne e)).digraph.Adj x y ↔ _
        rw [ha x y]
        dsimp only [addDirArcsEquiv]
        rw [DirCwExpr.digraph_arc_adj, DirCwExpr.label_arc, DirCwExpr.label_arc]
        simp only [List.mem_cons, exists_eq_or_imp]
        exact or_assoc

/-- Pushes any list of arc pairs `L` below top-level `.relabel` operations (`paper.tex:1160`),
preserving canonicality. -/
private theorem exists_pushArcList {k : ℕ} :
    ∀ (e : DirCwExpr k) (L : List {p : Fin k × Fin k // p.1 ≠ p.2}),
      ∃ (e' : DirCwExpr k) (eqv : e'.Vertex ≃ e.Vertex),
        (∀ x, e'.label x = e.label (eqv x)) ∧
        (∀ x y, e'.digraph.Adj x y ↔
          e.digraph.Adj (eqv x) (eqv y) ∨
            ∃ p ∈ L, e.label (eqv x) = p.1.1 ∧ e.label (eqv y) = p.1.2) ∧
        (DirCwIsCanonical e → DirCwIsCanonical e')
  | .empty, L => by
      obtain ⟨hl, ha, _, _, hc⟩ := addDirArcs_spec L .empty
      exact ⟨addDirArcs L .empty, addDirArcsEquiv L .empty, hl, ha, fun h ↦ hc h trivial⟩
  | .vertex l, L => by
      obtain ⟨hl, ha, _, _, hc⟩ := addDirArcs_spec L (.vertex l)
      exact ⟨addDirArcs L (.vertex l), addDirArcsEquiv L (.vertex l), hl, ha, fun h ↦ hc h trivial⟩
  | .union e₁ e₂, L => by
      obtain ⟨hl, ha, _, _, hc⟩ := addDirArcs_spec L (.union e₁ e₂)
      exact ⟨addDirArcs L (.union e₁ e₂), addDirArcsEquiv L (.union e₁ e₂), hl, ha,
        fun h ↦ hc h trivial⟩
  | .arc s d hne e, L => by
      obtain ⟨hl, ha, _, _, hc⟩ := addDirArcs_spec L (.arc s d hne e)
      exact ⟨addDirArcs L (.arc s d hne e), addDirArcsEquiv L (.arc s d hne e), hl, ha,
        fun h ↦ hc h h.2⟩
  | .relabel a b e, L => by
      classical
      let r : Fin k → Fin k := fun z ↦ if z = a then b else z
      let L' : List {p : Fin k × Fin k // p.1 ≠ p.2} :=
        (List.finRange k).flatMap fun u ↦
          (List.finRange k).filterMap fun v ↦
            if h : u ≠ v ∧ ∃ p ∈ L, r u = p.1.1 ∧ r v = p.1.2 then some ⟨(u, v), h.1⟩
            else none
      obtain ⟨e', eqv, hl, ha, hc⟩ := exists_pushArcList e L'
      refine ⟨.relabel a b e', eqv, fun x ↦ by
        simp only [DirCwExpr.label_relabel, hl x], fun x y ↦ ?_, hc⟩
      simp only [DirCwExpr.digraph_relabel, DirCwExpr.label_relabel]
      rw [ha x y]
      apply or_congr_right
      constructor
      · rintro ⟨q, hq, hx, hy⟩
        simp only [L', List.mem_flatMap, List.mem_finRange, List.mem_filterMap, true_and] at hq
        obtain ⟨u, v, huv⟩ := hq
        split_ifs at huv with hcond
        simp only [Option.some.injEq] at huv; subst huv
        rw [hx, hy]; exact hcond.2
      · rintro ⟨p, hp, hx, hy⟩
        have hne_uv : e.label (eqv x) ≠ e.label (eqv y) := fun heq ↦
          p.2 (hx.symm.trans ((congrArg r heq).trans hy))
        refine ⟨⟨(e.label (eqv x), e.label (eqv y)), hne_uv⟩, ?_, rfl, rfl⟩
        simp only [L', List.mem_flatMap, List.mem_finRange, List.mem_filterMap, true_and]
        exact ⟨e.label (eqv x), e.label (eqv y), by
          have hcond : e.label (eqv x) ≠ e.label (eqv y) ∧
              ∃ q ∈ L, r (e.label (eqv x)) = q.1.1 ∧ r (e.label (eqv y)) = q.1.2 :=
            ⟨hne_uv, p, hp, hx, hy⟩
          simp [hcond]⟩

/-- Recursively canonicalizes a directed `k`-expression by pushing all `.arc` operations below
`.relabel` operations. -/
private theorem exists_canonicalize {k : ℕ} :
    ∀ (e : DirCwExpr k),
      ∃ (e' : DirCwExpr k) (eqv : e'.Vertex ≃ e.Vertex),
        (∀ x, e'.label x = e.label (eqv x)) ∧
        (∀ x y, e'.digraph.Adj x y ↔ e.digraph.Adj (eqv x) (eqv y)) ∧
        DirCwIsCanonical e'
  | .empty => ⟨.empty, Equiv.refl _, fun x ↦ x.elim, fun x _ ↦ x.elim, trivial⟩
  | .vertex l => ⟨.vertex l, Equiv.refl _, fun _ ↦ rfl, fun _ _ ↦ Iff.rfl, trivial⟩
  | .union e₁ e₂ => by
      obtain ⟨t₁, eqv₁, hl1, ha1, hc1⟩ := exists_canonicalize e₁
      obtain ⟨t₂, eqv₂, hl2, ha2, hc2⟩ := exists_canonicalize e₂
      refine ⟨.union t₁ t₂, eqv₁.sumCongr eqv₂,
        (fun | .inl x => by simp [hl1 x] | .inr y => by simp [hl2 y]),
        (fun | .inl x, .inl y => by simp [sumDigraph_adj_inl_inl, ha1 x y]
             | .inl x, .inr y => by simp [sumDigraph_adj_inl_inr]
             | .inr x, .inl y => by simp [sumDigraph_adj_inr_inl]
             | .inr x, .inr y => by simp [sumDigraph_adj_inr_inr, ha2 x y]),
        ⟨hc1, hc2⟩⟩
  | .arc s d hne e => by
      obtain ⟨e1, eqv1, hl1, ha1, hc1⟩ := exists_canonicalize e
      obtain ⟨e2, eqv2, hl2, ha2, hc2⟩ := exists_pushArcList e1 [⟨(s, d), hne⟩]
      refine ⟨e2, eqv2.trans eqv1, fun x ↦ (hl2 x).trans (by simp [hl1]), fun x y ↦ ?_, hc2 hc1⟩
      rw [ha2 x y, ha1, hl1, hl1]
      simp [DirCwExpr.digraph_arc_adj]
  | .relabel a b e => by
      obtain ⟨e1, eqv1, hl1, ha1, hc1⟩ := exists_canonicalize e
      refine ⟨.relabel a b e1, eqv1, fun x ↦ by simp [hl1 x],
        fun x y ↦ by simp [ha1 x y], hc1⟩

/-- Top-down redundancy removal preserving canonicality and separability (`paper.tex:1159–1168`). -/
private theorem exists_stripRedundant {k : ℕ} :
    ∀ (e : DirCwExpr k) (F : Fin k → Fin k → Prop),
      ∃ (e' : DirCwExpr k) (eqv : e'.Vertex ≃ e.Vertex),
        (∀ x, e'.label x = e.label (eqv x)) ∧
        (∀ x y, e'.digraph.Adj x y ↔
          e.digraph.Adj (eqv x) (eqv y) ∧ ¬ F (e.label (eqv x)) (e.label (eqv y))) ∧
        DirCwIsIrredundant e' ∧
        (DirCwNoTopRelabel e → DirCwNoTopRelabel e') ∧
        (DirCwIsCanonical e → DirCwIsCanonical e') ∧
        (DirCwIsSeparated e → DirCwIsSeparated e')
  | .empty, _ =>
      ⟨.empty, Equiv.refl _, fun x ↦ x.elim, fun x _ ↦ x.elim, trivial, id, id, id⟩
  | .vertex l, _ =>
      ⟨.vertex l, Equiv.refl _, fun _ ↦ rfl, fun _ _ ↦ by simp, trivial, id, id, id⟩
  | .union e₁ e₂, F => by
      obtain ⟨t₁, eqv₁, hl1, ha1, hi1, _, hc1, hs1⟩ := exists_stripRedundant e₁ F
      obtain ⟨t₂, eqv₂, hl2, ha2, hi2, _, hc2, hs2⟩ := exists_stripRedundant e₂ F
      refine ⟨.union t₁ t₂, eqv₁.sumCongr eqv₂,
        (fun | .inl x => by simp [hl1 x] | .inr y => by simp [hl2 y]),
        (fun | .inl x, .inl y => by simp [sumDigraph_adj_inl_inl, ha1 x y]
             | .inl x, .inr y => by simp [sumDigraph_adj_inl_inr]
             | .inr x, .inl y => by simp [sumDigraph_adj_inr_inl]
             | .inr x, .inr y => by simp [sumDigraph_adj_inr_inr, ha2 x y]),
        ⟨hi1, hi2⟩, fun _ ↦ trivial, fun ⟨h1, h2⟩ ↦ ⟨hc1 h1, hc2 h2⟩,
        fun ⟨h1, h2, hdisj⟩ ↦ ⟨hs1 h1, hs2 h2, fun x y hxy ↦ by
          rw [hl1 x, hl2 y] at hxy; exact hdisj _ _ hxy⟩⟩
  | .relabel a b e, F => by
      let F' : Fin k → Fin k → Prop := fun x y ↦ F (if x = a then b else x) (if y = a then b else y)
      obtain ⟨e', eqv, hl, ha, hi, _, hc, hs⟩ := exists_stripRedundant e F'
      refine ⟨.relabel a b e', eqv, fun x ↦ by simp [hl x],
        fun x y ↦ by simpa [F'] using ha x y, hi, fun h ↦ h.elim, hc, hs⟩
  | .arc s d hne e, F => by
      by_cases hF : F s d
      · obtain ⟨e', eqv, hl, ha, hi, hntr, hc, hs⟩ := exists_stripRedundant e F
        refine ⟨e', eqv, fun x ↦ by simp [hl x], fun x y ↦ ?_, hi, hntr, fun h ↦ hc h.1, hs⟩
        rw [ha x y]
        simp only [DirCwExpr.digraph_arc_adj, DirCwExpr.label_arc]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨Or.inl h1, h2⟩
        · rintro ⟨h1 | ⟨hx, hy⟩, h2⟩
          · exact ⟨h1, h2⟩
          · rw [hx, hy] at h2; exact (h2 hF).elim
      · let F' : Fin k → Fin k → Prop := fun x y ↦ F x y ∨ (x = s ∧ y = d)
        obtain ⟨e', eqv, hl, ha, hi, hntr, hc, hs⟩ := exists_stripRedundant e F'
        refine ⟨.arc s d hne e', eqv, fun x ↦ by simp [hl x], fun x y ↦ ?_,
          ⟨hi, fun x y hx hy hadj ↦ ((ha x y).mp hadj).2 (Or.inr ⟨(hl x).symm.trans hx,
            (hl y).symm.trans hy⟩)⟩,
          hntr, fun ⟨hcan, hnt⟩ ↦ ⟨hc hcan, hntr hnt⟩, hs⟩
        simp only [DirCwExpr.digraph_arc_adj, DirCwExpr.label_arc]
        rw [ha x y, hl x, hl y]
        simp only [F', not_or, not_and]
        constructor
        · rintro (⟨h1, h2, _⟩ | ⟨hx, hy⟩)
          · exact ⟨Or.inl h1, h2⟩
          · exact ⟨Or.inr ⟨hx, hy⟩, by rwa [hx, hy]⟩
        · rintro ⟨h1 | ⟨hx, hy⟩, h2⟩
          · by_cases hsd : e.label (eqv x) = s ∧ e.label (eqv y) = d
            · exact Or.inr hsd
            · exact Or.inl ⟨h1, h2, fun hx hy ↦ hsd ⟨hx, hy⟩⟩
          · exact Or.inr ⟨hx, hy⟩

/-- **Appendix Claim 1 (`paper.tex:1155–1161`)**: every directed `k`-expression constructing a
digraph `D` can be transformed into an equivalent canonical irredundant directed `k`-expression
constructing `D`. -/
theorem claim_dirCwExpr_canonical_irredundant {k : ℕ} {V : Type*} {D : Digraph V}
    (e : DirCwExpr k) (h : DirCwConstructs e D) :
    ∃ e' : DirCwExpr k, DirCwIsCanonical e' ∧ DirCwIsIrredundant e' ∧ DirCwConstructs e' D := by
  obtain ⟨iso⟩ := h
  obtain ⟨e1, eqv1, _, ha1, hc1⟩ := exists_canonicalize e
  obtain ⟨e2, eqv2, _, ha2, hi2, _, hc2, _⟩ := exists_stripRedundant e1 (fun _ _ ↦ False)
  refine ⟨e2, hc2 hc1, hi2, ⟨{
    toEquiv := eqv2.trans (eqv1.trans iso.toEquiv)
    map_adj_iff := fun {x y} ↦ by
      simp only [Equiv.trans_apply, iso.map_adj_iff]
      rw [ha2 x y]
      simp only [not_false_eq_true, and_true]
      exact (ha1 _ _).symm }⟩⟩

/-- Helper applying a list of relabels `Fin k → Fin (2 * k)` mapping upper half `k + a ↦ a`. -/
private def relabelUpperToLowerDir {k : ℕ} : List (Fin k) → DirCwExpr (2 * k) → DirCwExpr (2 * k)
  | [], e => e
  | a :: rest, e =>
      .relabel ⟨k + a.1, by omega⟩ ⟨a.1, by omega⟩ (relabelUpperToLowerDir rest e)

private def relabelUpperToLowerDirEquiv {k : ℕ} :
    (L : List (Fin k)) → (e : DirCwExpr (2 * k)) → (relabelUpperToLowerDir L e).Vertex ≃ e.Vertex
  | [], _ => Equiv.refl _
  | _ :: rest, e => relabelUpperToLowerDirEquiv rest e

private theorem relabelUpperToLowerDir_spec {k : ℕ} :
    ∀ (L : List (Fin k)) (e : DirCwExpr (2 * k)),
      (∀ x, (relabelUpperToLowerDir L e).label x =
        if h : ∃ a ∈ L, (e.label (relabelUpperToLowerDirEquiv L e x)).1 = k + a.1
        then ⟨(e.label (relabelUpperToLowerDirEquiv L e x)).1 - k, by
          obtain ⟨a, _, ha⟩ := h; omega⟩
        else e.label (relabelUpperToLowerDirEquiv L e x)) ∧
      (∀ x y, (relabelUpperToLowerDir L e).digraph.Adj x y ↔
        e.digraph.Adj (relabelUpperToLowerDirEquiv L e x) (relabelUpperToLowerDirEquiv L e y)) ∧
      (DirCwIsSeparated e → DirCwIsSeparated (relabelUpperToLowerDir L e)) ∧
      (DirCwIsCanonical e → DirCwIsCanonical (relabelUpperToLowerDir L e))
  | [], _ => ⟨fun _ ↦ by
      simp only [relabelUpperToLowerDir, relabelUpperToLowerDirEquiv, List.not_mem_nil,
        false_and, exists_false, ↓reduceDIte]
      rfl,
      fun _ _ ↦ Iff.rfl, id, id⟩
  | a :: rest, e => by
      obtain ⟨hl, ha, hs, hc⟩ := relabelUpperToLowerDir_spec rest e
      refine ⟨fun x ↦ ?_, fun x y ↦ by
        change (DirCwExpr.relabel _ _ (relabelUpperToLowerDir rest e)).digraph.Adj x y ↔ _
        rw [DirCwExpr.digraph_relabel]
        exact ha x y, hs, hc⟩
      change (relabelUpperToLowerDir rest e).Vertex at x
      change (DirCwExpr.relabel ⟨k + a.1, by omega⟩ ⟨a.1, by omega⟩
        (relabelUpperToLowerDir rest e)).label x =
        if h : ∃ b ∈ a :: rest, (e.label (relabelUpperToLowerDirEquiv rest e x)).1 = k + b.1
        then ⟨(e.label (relabelUpperToLowerDirEquiv rest e x)).1 - k, by
          obtain ⟨b, _, hb⟩ := h; omega⟩
        else e.label (relabelUpperToLowerDirEquiv rest e x)
      rw [DirCwExpr.label_relabel, hl x]
      by_cases hrest : ∃ b ∈ rest, (e.label (relabelUpperToLowerDirEquiv rest e x)).1 = k + b.1
      · have hne : (⟨(e.label (relabelUpperToLowerDirEquiv rest e x)).1 - k,
            by obtain ⟨b, _, hb⟩ := hrest; omega⟩ : Fin (2 * k)) ≠
            ⟨k + a.1, by omega⟩ := fun h ↦ by
          obtain ⟨b, _, hb⟩ := hrest
          have := congrArg Fin.val h; dsimp at this; omega
        have hall : ∃ b ∈ a :: rest,
            (e.label (relabelUpperToLowerDirEquiv rest e x)).1 = k + b.1 :=
          let ⟨b, hb1, hb2⟩ := hrest; ⟨b, List.mem_cons_of_mem _ hb1, hb2⟩
        simp only [hrest, ↓reduceDIte, hne, ↓reduceIte, hall]
      · simp only [hrest, ↓reduceDIte]
        by_cases ha_eq : e.label (relabelUpperToLowerDirEquiv rest e x) = ⟨k + a.1, by omega⟩
        · simp only [ha_eq, ↓reduceIte]
          have hmem : ∃ b ∈ a :: rest, k + a.1 = k + b.1 := ⟨a, List.mem_cons_self, rfl⟩
          simp only [hmem, ↓reduceDIte]
          ext; dsimp; omega
        · have hall : ¬ ∃ b ∈ a :: rest,
              (e.label (relabelUpperToLowerDirEquiv rest e x)).1 = k + b.1 := by
            rintro ⟨b, hb, hlb⟩
            rcases List.mem_cons.mp hb with rfl | hb'
            · exact ha_eq (Fin.ext hlb)
            · exact hrest ⟨b, hb', hlb⟩
          simp only [ha_eq, ↓reduceIte, hall, ↓reduceDIte]

private theorem mapLabels_isSeparated {n₁ n₂ : ℕ} (f : Fin n₁ → Fin n₂) (hf : Injective f) :
    ∀ (d : DirCwExpr n₁), DirCwIsSeparated d → DirCwIsSeparated (d.mapLabels f hf)
  | .empty, _ => trivial
  | .vertex _, _ => trivial
  | .union d₁ d₂, ⟨h1, h2, hdisj⟩ =>
      ⟨mapLabels_isSeparated f hf d₁ h1, mapLabels_isSeparated f hf d₂ h2, fun x y hxy ↦ by
        rw [DirCwExpr.mapLabels_label, DirCwExpr.mapLabels_label] at hxy
        exact hdisj _ _ (hf hxy)⟩
  | .arc _ _ _ d, h => mapLabels_isSeparated f hf d h
  | .relabel _ _ d, h => mapLabels_isSeparated f hf d h

private theorem mapLabels_noTopRelabel {n₁ n₂ : ℕ} (f : Fin n₁ → Fin n₂) (hf : Injective f) :
    ∀ (d : DirCwExpr n₁), DirCwNoTopRelabel d → DirCwNoTopRelabel (d.mapLabels f hf)
  | .empty, _ => trivial
  | .vertex _, _ => trivial
  | .union _ _, _ => trivial
  | .arc _ _ _ d, h => mapLabels_noTopRelabel f hf d h
  | .relabel _ _ _, h => h.elim

private theorem mapLabels_isCanonical {n₁ n₂ : ℕ} (f : Fin n₁ → Fin n₂) (hf : Injective f) :
    ∀ (d : DirCwExpr n₁), DirCwIsCanonical d → DirCwIsCanonical (d.mapLabels f hf)
  | .empty, _ => trivial
  | .vertex _, _ => trivial
  | .union d₁ d₂, ⟨h1, h2⟩ => ⟨mapLabels_isCanonical f hf d₁ h1, mapLabels_isCanonical f hf d₂ h2⟩
  | .arc _ _ _ d, ⟨h1, h2⟩ => ⟨mapLabels_isCanonical f hf d h1, mapLabels_noTopRelabel f hf d h2⟩
  | .relabel _ _ d, h => mapLabels_isCanonical f hf d h

/-- Top-down conversion into a canonical separated `(2 * k)`-expression (`paper.tex:1166–1168`). -/
private theorem exists_toSeparatedDir {k : ℕ} :
    ∀ (e : DirCwExpr k) (F : Fin k → Fin k → Prop),
      ∃ (e' : DirCwExpr (2 * k)) (eqv : e'.Vertex ≃ e.Vertex),
        (∀ x : e'.Vertex, e'.label x = ⟨(e.label (⇑eqv x)).1, by omega⟩) ∧
        (∀ x y, e'.digraph.Adj x y ↔
          e.digraph.Adj (eqv x) (eqv y) ∨ (x ≠ y ∧ F (e.label (eqv x)) (e.label (eqv y)))) ∧
        DirCwIsSeparated e' ∧
        DirCwIsCanonical e'
  | .empty, _ => ⟨.empty, Equiv.refl _, fun x ↦ x.elim, fun x _ ↦ x.elim, trivial, trivial⟩
  | .vertex l, _ =>
      ⟨.vertex ⟨l.1, by omega⟩, Equiv.refl _, fun _ ↦ by simp,
        fun () () ↦ by simp, trivial, trivial⟩
  | .relabel a b e, F => by
      let F' : Fin k → Fin k → Prop :=
        fun x y ↦ F (if x = a then b else x) (if y = a then b else y)
      obtain ⟨e', eqv, hl, ha, hs, hc⟩ := exists_toSeparatedDir e F'
      refine ⟨.relabel ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ e', eqv, fun x ↦ ?_,
        fun x y ↦ by simpa [F'] using ha x y, hs, hc⟩
      simp only [DirCwExpr.label_relabel, hl x]
      by_cases hax : e.label (eqv x) = a
      · simp [hax]
      · have hne : (⟨(e.label (eqv x)).1, by omega⟩ : Fin (2 * k)) ≠ ⟨a.1, by omega⟩ :=
          fun h ↦ hax (Fin.ext (Fin.mk.inj h))
        simp [hax, hne]
  | .arc s d hne e, F => by
      let F' : Fin k → Fin k → Prop := fun x y ↦ F x y ∨ (x = s ∧ y = d)
      obtain ⟨e', eqv, hl, ha, hs, hc⟩ := exists_toSeparatedDir e F'
      refine ⟨e', eqv, fun x ↦ by simp [hl x], fun x y ↦ ?_, hs, hc⟩
      rw [ha x y]
      simp only [DirCwExpr.digraph_arc_adj, DirCwExpr.label_arc, F']
      constructor
      · rintro (h | ⟨hxy, hF | ⟨h1, h2⟩⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inr ⟨hxy, hF⟩
        · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · rintro ((h | ⟨h1, h2⟩) | ⟨hxy, hF⟩)
        · exact Or.inl h
        · exact Or.inr ⟨fun heq ↦ hne ((heq ▸ h1).symm.trans h2), Or.inr ⟨h1, h2⟩⟩
        · exact Or.inr ⟨hxy, Or.inl hF⟩
  | .union e₁ e₂, F => by
      classical
      obtain ⟨t₁, eqv₁, hl1, ha1, hs1, hc1⟩ := exists_toSeparatedDir e₁ F
      obtain ⟨t₂₀, eqv₂, hl2, ha2, hs2, hc2⟩ := exists_toSeparatedDir e₂ F
      let t₂ := t₂₀.mapLabels (swapHalves k) (swapHalves_injective k)
      let eqvM : t₂.Vertex ≃ t₂₀.Vertex :=
        DirCwExpr.mapLabelsEquiv (swapHalves k) (swapHalves_injective k) t₂₀
      have ht₂_lbl : ∀ y : t₂.Vertex,
          t₂.label y = ⟨k + (e₂.label (eqv₂ (eqvM y))).1, by omega⟩ :=
        fun y ↦ by rw [DirCwExpr.mapLabels_label, hl2, swapHalves_of_lt]
      have hunion_sep : DirCwIsSeparated (.union t₁ t₂) := by
        refine ⟨hs1, mapLabels_isSeparated _ _ _ hs2, fun x y hxy ↦ ?_⟩
        rw [hl1 x, ht₂_lbl y] at hxy
        have hval := congrArg Fin.val hxy
        have hlt := (e₁.label (eqv₁ x)).2
        dsimp at hval; omega
      have hunion_can : DirCwIsCanonical (.union t₁ t₂) := ⟨hc1, mapLabels_isCanonical _ _ _ hc2⟩
      let fwd : List {p : Fin (2 * k) × Fin (2 * k) // p.1 ≠ p.2} :=
        (List.finRange k).flatMap fun a ↦
          (List.finRange k).filterMap fun b ↦
            if F a b then
              some ⟨(⟨a.1, by omega⟩, ⟨k + b.1, by omega⟩), fun h ↦ by
                have := congrArg Fin.val h; dsimp at this; omega⟩
            else none
      let bwd : List {p : Fin (2 * k) × Fin (2 * k) // p.1 ≠ p.2} :=
        (List.finRange k).flatMap fun a ↦
          (List.finRange k).filterMap fun b ↦
            if F b a then
              some ⟨(⟨k + b.1, by omega⟩, ⟨a.1, by omega⟩), fun h ↦ by
                have := congrArg Fin.val h; dsimp at this; omega⟩
            else none
      let e_out := relabelUpperToLowerDir (List.finRange k) (addDirArcs (fwd ++ bwd) (.union t₁ t₂))
      let eqv_step : e_out.Vertex ≃ (t₁.Vertex ⊕ t₂.Vertex) :=
        (relabelUpperToLowerDirEquiv _ _).trans (addDirArcsEquiv _ _)
      let eqv_out : e_out.Vertex ≃ (e₁.Vertex ⊕ e₂.Vertex) :=
        eqv_step.trans (eqv₁.sumCongr (eqvM.trans eqv₂))
      have hstep : ∀ z : e_out.Vertex,
          addDirArcsEquiv (fwd ++ bwd) (.union t₁ t₂)
            (relabelUpperToLowerDirEquiv (List.finRange k)
              (addDirArcs (fwd ++ bwd) (.union t₁ t₂)) z) = eqv_step z := fun _ ↦ rfl
      obtain ⟨hrel_l, hrel_a, hrel_s, hrel_c⟩ :=
        relabelUpperToLowerDir_spec (List.finRange k) (addDirArcs (fwd ++ bwd) (.union t₁ t₂))
      obtain ⟨hadd_l, hadd_a, hadd_s, _, hadd_c⟩ := addDirArcs_spec (fwd ++ bwd) (.union t₁ t₂)
      refine ⟨e_out, eqv_out, fun x ↦ ?_, fun x y ↦ ?_, hrel_s (hadd_s hunion_sep),
        hrel_c (hadd_c hunion_can trivial)⟩
      · have hstep_l : (addDirArcs (fwd ++ bwd) (.union t₁ t₂)).label
            (relabelUpperToLowerDirEquiv (List.finRange k)
              (addDirArcs (fwd ++ bwd) (.union t₁ t₂)) x) =
            (DirCwExpr.union t₁ t₂).label (eqv_step x) := by rw [hadd_l _, hstep x]
        dsimp only [e_out]; rw [hrel_l x]; simp only [hstep_l]
        have hres : ∀ w : t₁.Vertex ⊕ t₂.Vertex,
            (if h : ∃ a ∈ List.finRange k, ((DirCwExpr.union t₁ t₂).label w).1 = k + a.1
             then ⟨((DirCwExpr.union t₁ t₂).label w).1 - k, by obtain ⟨a, _, ha⟩ := h; omega⟩
             else (DirCwExpr.union t₁ t₂).label w) =
            ⟨((e₁.union e₂).label ((eqv₁.sumCongr (eqvM.trans eqv₂)) w)).1, by omega⟩ := by
          rintro (u | v)
          · have hlu := hl1 u
            split_ifs with h
            · obtain ⟨a, _, ha⟩ := h
              rw [DirCwExpr.label_union_inl, hlu] at ha
              have := (e₁.label (eqv₁ u)).2; dsimp at ha; omega
            · simp only [Equiv.sumCongr_apply, Sum.map_inl, DirCwExpr.label_union_inl]
              exact hlu
          · have hlv := ht₂_lbl v
            split_ifs with h
            · apply Fin.ext
              simp only [Equiv.sumCongr_apply, Sum.map_inr, Equiv.trans_apply,
                DirCwExpr.label_union_inr]
              rw [hlv]; dsimp only; omega
            · exact (h ⟨e₂.label (eqv₂ (eqvM v)), List.mem_finRange _,
                by rw [DirCwExpr.label_union_inr, hlv]⟩).elim
        exact hres (eqv_step x)
      · dsimp only [e_out]; rw [hrel_a x y, hadd_a _ _, hstep x, hstep y]
        have hxy_iff : x ≠ y ↔ eqv_step x ≠ eqv_step y := eqv_step.injective.ne_iff.symm
        have hmem_cross : ∀ (l₁ l₂ : Fin (2 * k)),
            (∃ p ∈ fwd ++ bwd, l₁ = p.1.1 ∧ l₂ = p.1.2) ↔
            (∃ a b : Fin k, F a b ∧ l₁ = ⟨a.1, by omega⟩ ∧ l₂ = ⟨k + b.1, by omega⟩) ∨
            (∃ a b : Fin k, F b a ∧ l₁ = ⟨k + b.1, by omega⟩ ∧ l₂ = ⟨a.1, by omega⟩) := by
          intro l₁ l₂
          simp only [List.mem_append, or_and_right, exists_or, fwd, bwd, List.mem_flatMap,
            List.mem_finRange, List.mem_filterMap, true_and]
          constructor
          · rintro (⟨p, ⟨a, b, hab⟩, h1, h2⟩ | ⟨p, ⟨a, b, hab⟩, h1, h2⟩)
            · left; split_ifs at hab with hF
              simp only [Option.some.injEq] at hab; subst hab; exact ⟨a, b, hF, h1, h2⟩
            · right; split_ifs at hab with hF
              simp only [Option.some.injEq] at hab; subst hab; exact ⟨a, b, hF, h1, h2⟩
          · rintro (⟨a, b, hF, rfl, rfl⟩ | ⟨a, b, hF, rfl, rfl⟩)
            · left; refine ⟨⟨(⟨a.1, by omega⟩, ⟨k + b.1, by omega⟩), fun h ↦ by
                have := congrArg Fin.val h; dsimp at this; omega⟩, ?_, rfl, rfl⟩
              exact ⟨a, b, by simp [hF]⟩
            · right; refine ⟨⟨(⟨k + b.1, by omega⟩, ⟨a.1, by omega⟩), fun h ↦ by
                have := congrArg Fin.val h; dsimp at this; omega⟩, ?_, rfl, rfl⟩
              exact ⟨a, b, by simp [hF]⟩
        rw [hmem_cross]
        rcases hpx : eqv_step x with u₁ | u₂ <;> rcases hpy : eqv_step y with v₁ | v₂
        · have hne_uv : x ≠ y ↔ u₁ ≠ v₁ := by rw [hxy_iff, hpx, hpy]; simp
          simp only [eqv_out, Equiv.trans_apply, hpx, hpy, Equiv.sumCongr_apply, Sum.map_inl,
            DirCwExpr.digraph_union, sumDigraph_adj_inl_inl, DirCwExpr.label_union_inl,
            hl1, hne_uv]
          rw [ha1 u₁ v₁]
          refine or_iff_left ?_
          rintro (⟨_, b, _, _, h2⟩ | ⟨_, b, _, h1, _⟩)
          · have := Fin.mk.inj h2; have := (e₁.label (eqv₁ v₁)).2; omega
          · have := Fin.mk.inj h1; have := (e₁.label (eqv₁ u₁)).2; omega
        · have hne_xy : x ≠ y := hxy_iff.mpr (by rw [hpx, hpy]; simp)
          simp only [eqv_out, Equiv.trans_apply, hpx, hpy, Equiv.sumCongr_apply, Sum.map_inl,
            Sum.map_inr, DirCwExpr.digraph_union, sumDigraph_adj_inl_inr, DirCwExpr.label_union_inl,
            DirCwExpr.label_union_inr, hl1, ht₂_lbl, eq_true hne_xy, true_and, false_or]
          have hno2 : ¬ ∃ a b : Fin k, F b a ∧
              (⟨(e₁.label (eqv₁ u₁)).1, by omega⟩ : Fin (2 * k)) = ⟨k + b.1, by omega⟩ ∧
              (⟨k + (e₂.label (eqv₂ (eqvM v₂))).1, by omega⟩ : Fin (2 * k)) =
                ⟨a.1, by omega⟩ := by
            rintro ⟨_, b, _, h1, _⟩; have := Fin.mk.inj h1
            have := (e₁.label (eqv₁ u₁)).2; omega
          simp only [hno2, or_false]
          constructor
          · rintro ⟨a, b, hF, h1, h2⟩
            have ha' : e₁.label (eqv₁ u₁) = a := Fin.ext (Fin.mk.inj h1)
            have hb' : e₂.label (eqv₂ (eqvM v₂)) = b :=
              Fin.ext (by have := Fin.mk.inj h2; omega)
            rw [ha', hb']; exact hF
          · intro hF; exact ⟨_, _, hF, rfl, rfl⟩
        · have hne_xy : x ≠ y := hxy_iff.mpr (by rw [hpx, hpy]; simp)
          simp only [eqv_out, Equiv.trans_apply, hpx, hpy, Equiv.sumCongr_apply, Sum.map_inl,
            Sum.map_inr, DirCwExpr.digraph_union, sumDigraph_adj_inr_inl, DirCwExpr.label_union_inl,
            DirCwExpr.label_union_inr, hl1, ht₂_lbl, eq_true hne_xy, true_and, false_or]
          have hno1 : ¬ ∃ a b : Fin k, F a b ∧
              (⟨k + (e₂.label (eqv₂ (eqvM u₂))).1, by omega⟩ : Fin (2 * k)) = ⟨a.1, by omega⟩ ∧
              (⟨(e₁.label (eqv₁ v₁)).1, by omega⟩ : Fin (2 * k)) = ⟨k + b.1, by omega⟩ := by
            rintro ⟨a, _, _, h1, _⟩; have := Fin.mk.inj h1; have := a.2; omega
          simp only [hno1, false_or]
          constructor
          · rintro ⟨a, b, hF, h1, h2⟩
            have ha' : e₁.label (eqv₁ v₁) = a := Fin.ext (Fin.mk.inj h2)
            have hb' : e₂.label (eqv₂ (eqvM u₂)) = b :=
              Fin.ext (by have := Fin.mk.inj h1; omega)
            rw [ha', hb']; exact hF
          · intro hF; exact ⟨_, _, hF, rfl, rfl⟩
        · have hne_eqv : x ≠ y ↔ eqvM u₂ ≠ eqvM v₂ := by
            rw [hxy_iff, hpx, hpy]
            exact ⟨fun h heq ↦ h (congrArg Sum.inr (eqvM.injective heq)),
              fun h heq ↦ h (congrArg eqvM (Sum.inr.inj heq))⟩
          simp only [eqv_out, Equiv.trans_apply, hpx, hpy, Equiv.sumCongr_apply, Sum.map_inr,
            DirCwExpr.digraph_union, sumDigraph_adj_inr_inr, DirCwExpr.label_union_inr,
            ht₂_lbl, hne_eqv]
          rw [show t₂.digraph.Adj u₂ v₂ ↔ t₂₀.digraph.Adj (eqvM u₂) (eqvM v₂) from
            DirCwExpr.mapLabels_adj _ _ _ u₂ v₂, ha2]
          refine or_iff_left ?_
          rintro (⟨a, _, _, h1, _⟩ | ⟨a, _, _, _, h2⟩)
          · have := Fin.mk.inj h1; have := a.2; omega
          · have := Fin.mk.inj h2; have := a.2; omega

/-- **Appendix Claim 2 (`paper.tex:1163–1168`)**: every directed `k`-expression constructing a
digraph `D` can be transformed into a canonical, separated, irredundant directed
`(2 * k)`-expression constructing `D`. -/
theorem claim_dirCwExpr_canonical_separated_irredundant {k : ℕ} {V : Type*} {D : Digraph V}
    (e : DirCwExpr k) (h : DirCwConstructs e D) :
    ∃ e' : DirCwExpr (2 * k),
      DirCwIsCanonical e' ∧ DirCwIsSeparated e' ∧ DirCwIsIrredundant e' ∧ DirCwConstructs e' D := by
  obtain ⟨iso⟩ := h
  obtain ⟨e1, eqv1, _, ha1, hs1, hc1⟩ := exists_toSeparatedDir e (fun _ _ ↦ False)
  obtain ⟨e2, eqv2, _, ha2, hi2, _, hc2, hs2⟩ := exists_stripRedundant e1 (fun _ _ ↦ False)
  refine ⟨e2, hc2 hc1, hs2 hs1, hi2, ⟨{
    toEquiv := eqv2.trans (eqv1.trans iso.toEquiv)
    map_adj_iff := fun {x y} ↦ by
      simp only [Equiv.trans_apply, iso.map_adj_iff]
      rw [ha2 x y]
      simp only [not_false_eq_true, and_true]
      rw [ha1]
      simp only [and_false, or_false] }⟩⟩

/-! ### 2. `dcw(G) ≤ mcw(G) ≤ 2 * dcw(G)` and Proposition 2 (`prop:cwm-tw`) -/

/-- Converts a mixed `k`-expression for `G` into a directed `k`-expression for `G.toDigraph`
(`paper.tex:1149`). -/
private theorem exists_toDirCwExpr {k : ℕ} :
    ∀ (e : MixedCwExpr k),
      ∃ (e' : DirCwExpr k) (eqv : e'.Vertex ≃ e.Vertex),
        (∀ x, e'.label x = e.label (eqv x)) ∧
        (∀ x y, e'.digraph.Adj x y ↔ e.edgeRel (eqv x) (eqv y) ∨ e.arcRel (eqv x) (eqv y))
  | .empty => ⟨.empty, Equiv.refl _, fun x ↦ x.elim, fun x _ ↦ x.elim⟩
  | .vertex l =>
      ⟨.vertex l, Equiv.refl _, fun _ ↦ by simp,
        fun _ _ ↦ by simp⟩
  | .union e₁ e₂ => by
      obtain ⟨t₁, eqv₁, hl1, ha1⟩ := exists_toDirCwExpr e₁
      obtain ⟨t₂, eqv₂, hl2, ha2⟩ := exists_toDirCwExpr e₂
      refine ⟨.union t₁ t₂, eqv₁.sumCongr eqv₂,
        (fun | .inl x => by simp [hl1 x]
             | .inr y => by simp [hl2 y]),
        (fun | .inl x, .inl y => by simp [sumDigraph_adj_inl_inl, ha1 x y]
             | .inl x, .inr y => by simp [sumDigraph_adj_inl_inr]
             | .inr x, .inl y => by simp [sumDigraph_adj_inr_inl]
             | .inr x, .inr y => by simp [sumDigraph_adj_inr_inr, ha2 x y])⟩
  | .edge s d hne e => by
      obtain ⟨e', eqv, hl, ha⟩ := exists_toDirCwExpr e
      refine ⟨.arc s d hne (.arc d s hne.symm e'), eqv, fun x ↦ by simp [hl x],
        fun x y ↦ ?_⟩
      simp only [DirCwExpr.digraph_arc_adj, DirCwExpr.label_arc, hl x, hl y, ha x y,
        MixedCwExpr.edgeRel_edge, MixedCwExpr.arcRel_edge]
      tauto
  | .arc s d hne e => by
      obtain ⟨e', eqv, hl, ha⟩ := exists_toDirCwExpr e
      refine ⟨.arc s d hne e', eqv, fun x ↦ by simp [hl x], fun x y ↦ ?_⟩
      simp only [DirCwExpr.digraph_arc_adj, hl x, hl y, ha x y,
        MixedCwExpr.edgeRel_arc, MixedCwExpr.arcRel_arc]
      tauto
  | .relabel s d e => by
      obtain ⟨e', eqv, hl, ha⟩ := exists_toDirCwExpr e
      refine ⟨.relabel s d e', eqv, fun x ↦ by simp [hl x],
        fun x y ↦ by simp [ha x y]⟩

/-- `dcw(G) ≤ mcw(G)` for every finite mixed graph `G` (`paper.tex:522, 1149`). -/
theorem directedCliqueWidth_le_mixedCliqueWidth {V : Type*} [Finite V] (G : MixedGraph V) :
    G.directedCliqueWidth ≤ G.mixedCliqueWidth := by
  obtain ⟨e, eqv, he, ha⟩ := G.hasMixedCliqueWidth_mixedCliqueWidth
  obtain ⟨e', eqv', _, hadj⟩ := exists_toDirCwExpr e
  refine G.isLoopless_toDigraph.directedCliqueWidth_le_iff.mpr
    (PaperLib.Digraph.hasDirectedCliqueWidth_iff.mpr ⟨e', ⟨{
      toEquiv := eqv'.trans eqv
      map_adj_iff := fun {x y} ↦ by
        simp only [Equiv.trans_apply, MixedGraph.toDigraph_adj]
        rw [hadj x y, he, ha] }⟩⟩)

/-- Top-down conversion of a directed `k`-expression into a mixed `(2 * k)`-expression whose edges
are the symmetric pairs and arcs are the asymmetric pairs (`paper.tex:1151–1170`). -/
private theorem exists_toMixedFromDir {k : ℕ} :
    ∀ (e : DirCwExpr k) (F : Fin k → Fin k → Prop),
      ∃ (e' : MixedCwExpr (2 * k)) (eqv : e'.Vertex ≃ e.Vertex),
        (∀ x : e'.Vertex, e'.label x = ⟨(e.label (⇑eqv x)).1, by omega⟩) ∧
        (∀ x y, e'.edgeRel x y ↔
          (e.digraph.Adj (eqv x) (eqv y) ∨ (x ≠ y ∧ F (e.label (eqv x)) (e.label (eqv y)))) ∧
          (e.digraph.Adj (eqv y) (eqv x) ∨ (y ≠ x ∧ F (e.label (eqv y)) (e.label (eqv x))))) ∧
        (∀ x y, e'.arcRel x y ↔
          (e.digraph.Adj (eqv x) (eqv y) ∨ (x ≠ y ∧ F (e.label (eqv x)) (e.label (eqv y)))) ∧
          ¬ (e.digraph.Adj (eqv y) (eqv x) ∨ (y ≠ x ∧ F (e.label (eqv y)) (e.label (eqv x)))))
  | .empty, _ => ⟨.empty, Equiv.refl _, fun x ↦ x.elim, fun x _ ↦ x.elim, fun x _ ↦ x.elim⟩
  | .vertex l, _ =>
      ⟨.vertex ⟨l.1, by omega⟩, Equiv.refl _, fun _ ↦ by simp,
        fun () () ↦ by simp,
        fun () () ↦ by simp⟩
  | .relabel a b e, F => by
      let F' : Fin k → Fin k → Prop :=
        fun x y ↦ F (if x = a then b else x) (if y = a then b else y)
      obtain ⟨e', eqv, hl, he, ha⟩ := exists_toMixedFromDir e F'
      refine ⟨.relabel ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ e', eqv, fun x ↦ ?_,
        fun x y ↦ by simpa [F'] using he x y,
        fun x y ↦ by simpa [F'] using ha x y⟩
      apply Fin.ext
      change (if e'.label x = ⟨a.1, by omega⟩ then ⟨b.1, by omega⟩ else e'.label x).1 =
        ((DirCwExpr.relabel a b e).label (eqv x)).1
      rw [DirCwExpr.label_relabel, hl x]
      by_cases hax : e.label (eqv x) = a
      · simp [hax]
      · have hne : (⟨(e.label (eqv x)).1, by omega⟩ : Fin (2 * k)) ≠ ⟨a.1, by omega⟩ :=
          fun h ↦ hax (Fin.ext (Fin.mk.inj h))
        simp [hax, hne]
  | .arc s d hne e, F => by
      let F' : Fin k → Fin k → Prop := fun x y ↦ F x y ∨ (x = s ∧ y = d)
      obtain ⟨e', eqv, hl, he, ha⟩ := exists_toMixedFromDir e F'
      have hR : ∀ x y,
          (e.digraph.Adj (eqv x) (eqv y) ∨ (x ≠ y ∧ F' (e.label (eqv x)) (e.label (eqv y)))) ↔
          ((DirCwExpr.arc s d hne e).digraph.Adj (eqv x) (eqv y) ∨
            (x ≠ y ∧ F ((DirCwExpr.arc s d hne e).label (eqv x))
              ((DirCwExpr.arc s d hne e).label (eqv y)))) := fun x y ↦ by
        simp only [DirCwExpr.digraph_arc_adj, DirCwExpr.label_arc, F']
        constructor
        · rintro (h | ⟨hxy, hF | ⟨h1, h2⟩⟩)
          · exact Or.inl (Or.inl h)
          · exact Or.inr ⟨hxy, hF⟩
          · exact Or.inl (Or.inr ⟨h1, h2⟩)
        · rintro ((h | ⟨h1, h2⟩) | ⟨hxy, hF⟩)
          · exact Or.inl h
          · exact Or.inr ⟨fun heq ↦ hne ((heq ▸ h1).symm.trans h2), Or.inr ⟨h1, h2⟩⟩
          · exact Or.inr ⟨hxy, Or.inl hF⟩
      exact ⟨e', eqv, fun x ↦ by simp [hl x],
        fun x y ↦ (he x y).trans (and_congr (hR x y) (hR y x)),
        fun x y ↦ (ha x y).trans (and_congr (hR x y) (not_congr (hR y x)))⟩
  | .union e₁ e₂, F => by
      classical
      obtain ⟨t₁, eqv₁, hl1, he1, ha1⟩ := exists_toMixedFromDir e₁ F
      obtain ⟨t₂₀, eqv₂, hl2, he2, ha2⟩ := exists_toMixedFromDir e₂ F
      let t₂ := t₂₀.mapLabels (swapHalves k) (swapHalves_injective k)
      let eqvM : t₂.Vertex ≃ t₂₀.Vertex :=
        MixedCwExpr.mapLabelsEquiv (swapHalves k) (swapHalves_injective k) t₂₀
      have ht₂_lbl : ∀ y : t₂.Vertex,
          t₂.label y = ⟨k + (e₂.label (eqv₂ (eqvM y))).1, by omega⟩ :=
        fun y ↦ by rw [MixedCwExpr.mapLabels_label, hl2, swapHalves_of_lt]
      let cEdges : List {p : Fin (2 * k) × Fin (2 * k) // p.1 ≠ p.2} :=
        (List.finRange k).flatMap fun a ↦
          (List.finRange k).filterMap fun b ↦
            if F a b ∧ F b a then
              some ⟨(⟨a.1, by omega⟩, ⟨k + b.1, by omega⟩), fun h ↦ by
                have := congrArg Fin.val h; dsimp at this; omega⟩
            else none
      let cArcsFwd : List {p : Fin (2 * k) × Fin (2 * k) // p.1 ≠ p.2} :=
        (List.finRange k).flatMap fun a ↦
          (List.finRange k).filterMap fun b ↦
            if F a b ∧ ¬ F b a then
              some ⟨(⟨a.1, by omega⟩, ⟨k + b.1, by omega⟩), fun h ↦ by
                have := congrArg Fin.val h; dsimp at this; omega⟩
            else none
      let cArcsBwd : List {p : Fin (2 * k) × Fin (2 * k) // p.1 ≠ p.2} :=
        (List.finRange k).flatMap fun a ↦
          (List.finRange k).filterMap fun b ↦
            if F b a ∧ ¬ F a b then
              some ⟨(⟨k + b.1, by omega⟩, ⟨a.1, by omega⟩), fun h ↦ by
                have := congrArg Fin.val h; dsimp at this; omega⟩
            else none
      let e_out := relabelUpperToLowerMixed (List.finRange k)
        (addMixedArcsCw (cArcsFwd ++ cArcsBwd) (addMixedEdgesCw cEdges (.union t₁ t₂)))
      let eqv_step : e_out.Vertex ≃ (t₁.Vertex ⊕ t₂.Vertex) :=
        (relabelUpperToLowerMixedEquiv _ _).trans
          ((addMixedArcsCwEquiv _ _).trans (addMixedEdgesCwEquiv _ _))
      let eqv_out : e_out.Vertex ≃ (e₁.Vertex ⊕ e₂.Vertex) :=
        eqv_step.trans (eqv₁.sumCongr (eqvM.trans eqv₂))
      have hstep : ∀ z : e_out.Vertex,
          addMixedEdgesCwEquiv cEdges (.union t₁ t₂)
            (addMixedArcsCwEquiv (cArcsFwd ++ cArcsBwd) (addMixedEdgesCw cEdges (.union t₁ t₂))
              (relabelUpperToLowerMixedEquiv (List.finRange k)
                (addMixedArcsCw (cArcsFwd ++ cArcsBwd)
                  (addMixedEdgesCw cEdges (.union t₁ t₂))) z)) =
            eqv_step z := fun _ ↦ rfl
      obtain ⟨hrel_l, hrel_e, hrel_a⟩ := relabelUpperToLowerMixed_spec (List.finRange k)
        (addMixedArcsCw (cArcsFwd ++ cArcsBwd) (addMixedEdgesCw cEdges (.union t₁ t₂)))
      obtain ⟨harc_l, harc_e, harc_a⟩ :=
        addMixedArcsCw_spec (cArcsFwd ++ cArcsBwd) (addMixedEdgesCw cEdges (.union t₁ t₂))
      obtain ⟨hedg_l, hedg_e, hedg_a⟩ := addMixedEdgesCw_spec cEdges (.union t₁ t₂)
      have hmem_e : ∀ (l₁ l₂ : Fin (2 * k)),
          (∃ p ∈ cEdges, (l₁ = p.1.1 ∧ l₂ = p.1.2) ∨ (l₁ = p.1.2 ∧ l₂ = p.1.1)) ↔
          (∃ a b : Fin k, F a b ∧ F b a ∧
            ((l₁ = ⟨a.1, by omega⟩ ∧ l₂ = ⟨k + b.1, by omega⟩) ∨
             (l₁ = ⟨k + b.1, by omega⟩ ∧ l₂ = ⟨a.1, by omega⟩))) := by
        intro l₁ l₂
        simp only [cEdges, List.mem_flatMap, List.mem_finRange, List.mem_filterMap, true_and]
        constructor
        · rintro ⟨p, ⟨a, b, hab⟩, hlr⟩
          split_ifs at hab with hF
          simp only [Option.some.injEq] at hab; subst hab
          exact ⟨a, b, hF.1, hF.2, hlr⟩
        · rintro ⟨a, b, h1, h2, hlr⟩
          exact ⟨⟨(⟨a.1, by omega⟩, ⟨k + b.1, by omega⟩), fun h ↦ by
              have := congrArg Fin.val h; dsimp at this; omega⟩,
            ⟨a, b, by simp [h1, h2]⟩, hlr⟩
      have hmem_a : ∀ (l₁ l₂ : Fin (2 * k)),
          (∃ p ∈ cArcsFwd ++ cArcsBwd, l₁ = p.1.1 ∧ l₂ = p.1.2) ↔
          (∃ a b : Fin k, F a b ∧ ¬ F b a ∧ l₁ = ⟨a.1, by omega⟩ ∧ l₂ = ⟨k + b.1, by omega⟩) ∨
          (∃ a b : Fin k, F b a ∧ ¬ F a b ∧ l₁ = ⟨k + b.1, by omega⟩ ∧ l₂ = ⟨a.1, by omega⟩) := by
        intro l₁ l₂
        simp only [List.mem_append, or_and_right, exists_or, cArcsFwd, cArcsBwd, List.mem_flatMap,
          List.mem_finRange, List.mem_filterMap, true_and]
        constructor
        · rintro (⟨p, ⟨a, b, hab⟩, h1, h2⟩ | ⟨p, ⟨a, b, hab⟩, h1, h2⟩)
          · left; split_ifs at hab with hF
            simp only [Option.some.injEq] at hab; subst hab; exact ⟨a, b, hF.1, hF.2, h1, h2⟩
          · right; split_ifs at hab with hF
            simp only [Option.some.injEq] at hab; subst hab; exact ⟨a, b, hF.1, hF.2, h1, h2⟩
        · rintro (⟨a, b, h1, h2, rfl, rfl⟩ | ⟨a, b, h1, h2, rfl, rfl⟩)
          · left; exact ⟨⟨(⟨a.1, by omega⟩, ⟨k + b.1, by omega⟩), fun h ↦ by
                have := congrArg Fin.val h; dsimp at this; omega⟩,
              ⟨a, b, by simp [h1, h2]⟩, rfl, rfl⟩
          · right; exact ⟨⟨(⟨k + b.1, by omega⟩, ⟨a.1, by omega⟩), fun h ↦ by
                have := congrArg Fin.val h; dsimp at this; omega⟩,
              ⟨a, b, by simp [h1, h2]⟩, rfl, rfl⟩
      refine ⟨e_out, eqv_out, fun x ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
      · have hstep_l : (addMixedArcsCw (cArcsFwd ++ cArcsBwd)
            (addMixedEdgesCw cEdges (.union t₁ t₂))).label
            (relabelUpperToLowerMixedEquiv (List.finRange k)
              (addMixedArcsCw (cArcsFwd ++ cArcsBwd)
                (addMixedEdgesCw cEdges (.union t₁ t₂))) x) =
            (MixedCwExpr.union t₁ t₂).label (eqv_step x) := by rw [harc_l _, hedg_l _, hstep x]
        dsimp only [e_out]; rw [hrel_l x]; simp only [hstep_l]
        have hres : ∀ w : t₁.Vertex ⊕ t₂.Vertex,
            (if h : ∃ a ∈ List.finRange k, ((MixedCwExpr.union t₁ t₂).label w).1 = k + a.1
             then ⟨((MixedCwExpr.union t₁ t₂).label w).1 - k, by obtain ⟨a, _, ha⟩ := h; omega⟩
             else (MixedCwExpr.union t₁ t₂).label w) =
            ⟨((e₁.union e₂).label ((eqv₁.sumCongr (eqvM.trans eqv₂)) w)).1, by omega⟩ := by
          rintro (u | v)
          · have hlu := hl1 u
            split_ifs with h
            · obtain ⟨a, _, ha⟩ := h
              change (t₁.label u).1 = k + a.1 at ha
              have := (e₁.label (eqv₁ u)).2; rw [hlu] at ha; dsimp at ha; omega
            · simp only [Equiv.sumCongr_apply, Sum.map_inl, DirCwExpr.label_union_inl]
              exact hlu
          · have hlv := ht₂_lbl v
            split_ifs with h
            · simp only [Equiv.sumCongr_apply, Sum.map_inr, DirCwExpr.label_union_inr]
              ext; change (t₂.label v).1 - k = _; rw [hlv]; dsimp; omega
            · exact (h ⟨e₂.label (eqv₂ (eqvM v)), List.mem_finRange _,
                by change (t₂.label v).1 = _; rw [hlv]⟩).elim
        exact hres (eqv_step x)
      · dsimp only [e_out]; rw [hrel_e x y, harc_e _ _, hedg_e _ _, hstep x, hstep y, hmem_e]
        have hxy_iff : x ≠ y ↔ eqv_step x ≠ eqv_step y := eqv_step.injective.ne_iff.symm
        rcases hpx : eqv_step x with u₁ | u₂ <;> rcases hpy : eqv_step y with v₁ | v₂
        · have hne1 : x ≠ y ↔ u₁ ≠ v₁ := by rw [hxy_iff, hpx, hpy]; simp
          have hne2 : y ≠ x ↔ v₁ ≠ u₁ := ⟨fun h heq ↦ hne1.mp h.symm heq.symm,
            fun h heq ↦ hne1.mpr h.symm heq.symm⟩
          simp only [eqv_out, Equiv.trans_apply, hpx, hpy, Equiv.sumCongr_apply, Sum.map_inl,
            MixedCwExpr.edgeRel_union_inl_inl, MixedCwExpr.label_union_inl, DirCwExpr.digraph_union,
            sumDigraph_adj_inl_inl, DirCwExpr.label_union_inl, hl1, hne1, hne2]
          rw [he1 u₁ v₁]
          refine or_iff_left ?_
          rintro ⟨_, b, _, _, ⟨_, h2⟩ | ⟨h1, _⟩⟩
          · have := Fin.mk.inj h2; have := (e₁.label (eqv₁ v₁)).2; omega
          · have := Fin.mk.inj h1; have := (e₁.label (eqv₁ u₁)).2; omega
        · have hne1 : x ≠ y := hxy_iff.mpr (by rw [hpx, hpy]; simp)
          have hne2 : y ≠ x := hne1.symm
          simp only [eqv_out, Equiv.trans_apply, hpx, hpy, Equiv.sumCongr_apply, Sum.map_inl,
            Sum.map_inr, MixedCwExpr.edgeRel_union_inl_inr, MixedCwExpr.label_union_inl,
            MixedCwExpr.label_union_inr, DirCwExpr.digraph_union,
            sumDigraph_adj_inl_inr, sumDigraph_adj_inr_inl, DirCwExpr.label_union_inl,
            DirCwExpr.label_union_inr, hl1, ht₂_lbl, eq_true hne1, eq_true hne2, true_and,
            false_or]
          constructor
          · rintro ⟨a, b, h1, h2, ⟨ha', hb'⟩ | ⟨ha', _⟩⟩
            · have hA : e₁.label (eqv₁ u₁) = a := Fin.ext (Fin.mk.inj ha')
              have hB : e₂.label (eqv₂ (eqvM v₂)) = b :=
                Fin.ext (by have := Fin.mk.inj hb'; omega)
              rw [hA, hB]; exact ⟨h1, h2⟩
            · have := Fin.mk.inj ha'; have := (e₁.label (eqv₁ u₁)).2; omega
          · rintro ⟨h1, h2⟩; exact ⟨_, _, h1, h2, Or.inl ⟨rfl, rfl⟩⟩
        · have hne1 : x ≠ y := hxy_iff.mpr (by rw [hpx, hpy]; simp)
          have hne2 : y ≠ x := hne1.symm
          simp only [eqv_out, Equiv.trans_apply, hpx, hpy, Equiv.sumCongr_apply, Sum.map_inl,
            Sum.map_inr, MixedCwExpr.edgeRel_union_inr_inl, MixedCwExpr.label_union_inl,
            MixedCwExpr.label_union_inr, DirCwExpr.digraph_union,
            sumDigraph_adj_inl_inr, sumDigraph_adj_inr_inl, DirCwExpr.label_union_inl,
            DirCwExpr.label_union_inr, hl1, ht₂_lbl, eq_true hne1, eq_true hne2, true_and,
            false_or]
          constructor
          · rintro ⟨a, b, h1, h2, ⟨ha', _⟩ | ⟨hb', ha'⟩⟩
            · have := Fin.mk.inj ha'; have := a.2; omega
            · have hA : e₁.label (eqv₁ v₁) = a := Fin.ext (Fin.mk.inj ha')
              have hB : e₂.label (eqv₂ (eqvM u₂)) = b :=
                Fin.ext (by have := Fin.mk.inj hb'; omega)
              rw [hA, hB]; exact ⟨h2, h1⟩
          · rintro ⟨h1, h2⟩; exact ⟨_, _, h2, h1, Or.inr ⟨rfl, rfl⟩⟩
        · have hne1 : x ≠ y ↔ eqvM u₂ ≠ eqvM v₂ := by
            rw [hxy_iff, hpx, hpy]
            exact ⟨fun h heq ↦ h (congrArg Sum.inr (eqvM.injective heq)),
              fun h heq ↦ h (congrArg eqvM (Sum.inr.inj heq))⟩
          have hne2 : y ≠ x ↔ eqvM v₂ ≠ eqvM u₂ :=
            ⟨fun h heq ↦ hne1.mp h.symm heq.symm, fun h heq ↦ hne1.mpr h.symm heq.symm⟩
          simp only [eqv_out, Equiv.trans_apply, hpx, hpy, Equiv.sumCongr_apply, Sum.map_inr,
            MixedCwExpr.edgeRel_union_inr_inr, MixedCwExpr.label_union_inr, DirCwExpr.digraph_union,
            sumDigraph_adj_inr_inr, DirCwExpr.label_union_inr, ht₂_lbl, hne1, hne2]
          change t₂.edgeRel u₂ v₂ ∨ _ ↔ _
          rw [MixedCwExpr.mapLabels_edgeRel, he2]
          refine or_iff_left ?_
          rintro ⟨a, _, _, _, ⟨h1, _⟩ | ⟨_, h2⟩⟩
          · have := Fin.mk.inj h1; have := a.2; omega
          · have := Fin.mk.inj h2; have := a.2; omega
      · dsimp only [e_out]
        rw [hrel_a x y, harc_a _ _, hedg_a _ _, hedg_l _, hedg_l _, hstep x, hstep y, hmem_a]
        have hxy_iff : x ≠ y ↔ eqv_step x ≠ eqv_step y := eqv_step.injective.ne_iff.symm
        rcases hpx : eqv_step x with u₁ | u₂ <;> rcases hpy : eqv_step y with v₁ | v₂
        · have hne1 : x ≠ y ↔ u₁ ≠ v₁ := by rw [hxy_iff, hpx, hpy]; simp
          have hne2 : y ≠ x ↔ v₁ ≠ u₁ := ⟨fun h heq ↦ hne1.mp h.symm heq.symm,
            fun h heq ↦ hne1.mpr h.symm heq.symm⟩
          simp only [eqv_out, Equiv.trans_apply, hpx, hpy, Equiv.sumCongr_apply, Sum.map_inl,
            MixedCwExpr.arcRel_union_inl_inl, MixedCwExpr.label_union_inl, DirCwExpr.digraph_union,
            sumDigraph_adj_inl_inl, DirCwExpr.label_union_inl, hl1, hne1, hne2]
          rw [ha1 u₁ v₁]
          refine or_iff_left ?_
          rintro (⟨_, b, _, _, _, h2⟩ | ⟨_, b, _, _, h1, _⟩)
          · have := Fin.mk.inj h2; have := (e₁.label (eqv₁ v₁)).2; omega
          · have := Fin.mk.inj h1; have := (e₁.label (eqv₁ u₁)).2; omega
        · have hne1 : x ≠ y := hxy_iff.mpr (by rw [hpx, hpy]; simp)
          have hne2 : y ≠ x := hne1.symm
          simp only [eqv_out, Equiv.trans_apply, hpx, hpy, Equiv.sumCongr_apply, Sum.map_inl,
            Sum.map_inr, MixedCwExpr.arcRel_union_inl_inr, MixedCwExpr.label_union_inl,
            MixedCwExpr.label_union_inr, DirCwExpr.digraph_union,
            sumDigraph_adj_inl_inr, sumDigraph_adj_inr_inl, DirCwExpr.label_union_inl,
            DirCwExpr.label_union_inr, hl1, ht₂_lbl, eq_true hne1, eq_true hne2, true_and,
            false_or]
          constructor
          · rintro (⟨a, b, h1, h2, ha', hb'⟩ | ⟨_, b, _, _, h1, _⟩)
            · have hA : e₁.label (eqv₁ u₁) = a := Fin.ext (Fin.mk.inj ha')
              have hB : e₂.label (eqv₂ (eqvM v₂)) = b :=
                Fin.ext (by have := Fin.mk.inj hb'; omega)
              rw [hA, hB]; exact ⟨h1, h2⟩
            · have := Fin.mk.inj h1; have := (e₁.label (eqv₁ u₁)).2; omega
          · rintro ⟨h1, h2⟩; exact Or.inl ⟨_, _, h1, h2, rfl, rfl⟩
        · have hne1 : x ≠ y := hxy_iff.mpr (by rw [hpx, hpy]; simp)
          have hne2 : y ≠ x := hne1.symm
          simp only [eqv_out, Equiv.trans_apply, hpx, hpy, Equiv.sumCongr_apply, Sum.map_inl,
            Sum.map_inr, MixedCwExpr.arcRel_union_inr_inl, MixedCwExpr.label_union_inl,
            MixedCwExpr.label_union_inr, DirCwExpr.digraph_union,
            sumDigraph_adj_inl_inr, sumDigraph_adj_inr_inl, DirCwExpr.label_union_inl,
            DirCwExpr.label_union_inr, hl1, ht₂_lbl, eq_true hne1, eq_true hne2, true_and,
            false_or]
          constructor
          · rintro (⟨a, _, _, _, h1, _⟩ | ⟨a, b, h1, h2, hb', ha'⟩)
            · have := Fin.mk.inj h1; have := a.2; omega
            · have hA : e₁.label (eqv₁ v₁) = a := Fin.ext (Fin.mk.inj ha')
              have hB : e₂.label (eqv₂ (eqvM u₂)) = b :=
                Fin.ext (by have := Fin.mk.inj hb'; omega)
              rw [hA, hB]; exact ⟨h1, h2⟩
          · rintro ⟨h1, h2⟩; exact Or.inr ⟨_, _, h1, h2, rfl, rfl⟩
        · have hne1 : x ≠ y ↔ eqvM u₂ ≠ eqvM v₂ := by
            rw [hxy_iff, hpx, hpy]
            exact ⟨fun h heq ↦ h (congrArg Sum.inr (eqvM.injective heq)),
              fun h heq ↦ h (congrArg eqvM (Sum.inr.inj heq))⟩
          have hne2 : y ≠ x ↔ eqvM v₂ ≠ eqvM u₂ :=
            ⟨fun h heq ↦ hne1.mp h.symm heq.symm, fun h heq ↦ hne1.mpr h.symm heq.symm⟩
          simp only [eqv_out, Equiv.trans_apply, hpx, hpy, Equiv.sumCongr_apply, Sum.map_inr,
            MixedCwExpr.arcRel_union_inr_inr, MixedCwExpr.label_union_inr, DirCwExpr.digraph_union,
            sumDigraph_adj_inr_inr, DirCwExpr.label_union_inr, ht₂_lbl, hne1, hne2]
          change t₂.arcRel u₂ v₂ ∨ _ ↔ _
          rw [MixedCwExpr.mapLabels_arcRel, ha2]
          refine or_iff_left ?_
          rintro (⟨a, _, _, _, h1, _⟩ | ⟨a, _, _, _, _, h2⟩)
          · have := Fin.mk.inj h1; have := a.2; omega
          · have := Fin.mk.inj h2; have := a.2; omega

/-- `mcw(G) ≤ 2 * dcw(G)` for every finite acyclic mixed graph `G` (`paper.tex:522, 1151`). -/
theorem mixedCliqueWidth_le_two_mul_directedCliqueWidth {V : Type*} [Finite V]
    (G : MixedGraph V) (hG : G.IsAcyclic) :
    G.mixedCliqueWidth ≤ 2 * G.directedCliqueWidth := by
  rw [MixedGraph.directedCliqueWidth_eq_toDigraph]
  obtain ⟨e, ⟨iso⟩⟩ := PaperLib.Digraph.hasDirectedCliqueWidth_iff.mp
    G.isLoopless_toDigraph.hasDirectedCliqueWidth_directedCliqueWidth
  obtain ⟨e', eqv', _, he, ha⟩ := exists_toMixedFromDir e (fun _ _ ↦ False)
  refine MixedGraph.mixedCliqueWidth_le_iff.mpr
    ⟨e', eqv'.trans iso.toEquiv, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · rw [he x y]
    simp only [and_false, or_false, Equiv.trans_apply, ← iso.map_adj_iff, hG.edge_iff_toDigraph]
  · rw [ha x y]
    simp only [and_false, or_false, Equiv.trans_apply, ← iso.map_adj_iff, hG.arc_iff_toDigraph]

/-- Separation witness `K_{1,2}` from `paper.tex:532, 1172–1176`: vertex `0` is connected to `2`
by an undirected edge and to `1` by an outgoing arc `0 → 1`. -/
def k12MixedWitness : MixedGraph (Fin 3) where
  edgeGraph := SimpleGraph.fromRel fun u v ↦ u = 0 ∧ v = 2
  arcGraph := { Adj := fun u v ↦ u = 0 ∧ v = 1 }
  arc_loopless := isLoopless_iff.mpr fun v ⟨h0, h1⟩ ↦ by rw [h0] at h1; exact absurd h1 (by decide)
  disjoint_edge_arc := fun {u v} he ⟨h0, h1⟩ ↦ by
    subst h0; subst h1
    rcases (SimpleGraph.fromRel_adj _ 0 1).mp he with ⟨_, ⟨_, h⟩ | ⟨h, _⟩⟩ <;>
      exact absurd h (by decide)

theorem isAcyclic_k12MixedWitness : k12MixedWitness.IsAcyclic := by
  rw [MixedGraph.isAcyclic_iff_irrefl_transGen]
  have h01 : ∀ {u v : Fin 3}, Relation.TransGen k12MixedWitness.Arc u v → u = 0 ∧ v = 1 := by
    intro u v h
    induction h with
    | single hab => exact hab
    | tail _ hbc ih => exact absurd (ih.2.symm.trans hbc.1) (by decide)
  exact fun v hv ↦ absurd ((h01 hv).1.symm.trans (h01 hv).2) (by decide)

theorem directedCliqueWidth_k12MixedWitness : k12MixedWitness.directedCliqueWidth = 2 := by
  apply le_antisymm
  · -- Explicit 2-expression from `paper.tex:1174–1176`:
    let e0 : DirCwExpr 2 := .union (.vertex 0) (.vertex 1)
    let e1 : DirCwExpr 2 := .arc 1 0 (by decide) e0
    let e2 : DirCwExpr 2 := .union e1 (.vertex 1)
    let e : DirCwExpr 2 := .arc 0 1 (by decide) e2
    have hl_e0_l : e0.label (.inl ()) = 0 := by
      dsimp only [e0]; rw [DirCwExpr.label_union_inl, DirCwExpr.label_vertex]
    have hl_e0_r : e0.label (.inr ()) = 1 := by
      dsimp only [e0]; rw [DirCwExpr.label_union_inr, DirCwExpr.label_vertex]
    have hl_e2_ll : e2.label (.inl (.inl ())) = 0 := by
      dsimp only [e2, e1]; rw [DirCwExpr.label_union_inl, DirCwExpr.label_arc, hl_e0_l]
    have hl_e2_lr : e2.label (.inl (.inr ())) = 1 := by
      dsimp only [e2, e1]; rw [DirCwExpr.label_union_inl, DirCwExpr.label_arc, hl_e0_r]
    have hl_e2_r : e2.label (.inr ()) = 1 := by
      dsimp only [e2]; rw [DirCwExpr.label_union_inr, DirCwExpr.label_vertex]
    let eqv : e.Vertex ≃ Fin 3 :=
      { toFun := fun
          | .inl (.inl ()) => 0
          | .inl (.inr ()) => 2
          | .inr () => 1
        invFun := fun
          | 0 => .inl (.inl ())
          | 1 => .inr ()
          | 2 => .inl (.inr ())
        left_inv := fun
          | .inl (.inl ()) => rfl
          | .inl (.inr ()) => rfl
          | .inr () => rfl
        right_inv := fun i ↦ by fin_cases i <;> rfl }
    refine k12MixedWitness.isLoopless_toDigraph.directedCliqueWidth_le_iff.mpr
      (PaperLib.Digraph.hasDirectedCliqueWidth_iff.mpr ⟨e, ⟨{
        toEquiv := eqv
        map_adj_iff := fun {x y} ↦ by
          rcases x with (u | u) | u <;> rcases y with (v | v) | v <;>
            cases u <;> cases v <;>
            simp [e, e2, e1, e0, eqv, hl_e0_l, hl_e0_r, hl_e2_ll, hl_e2_lr, hl_e2_r,
              MixedGraph.toDigraph_adj, k12MixedWitness, MixedGraph.edge_iff_edgeGraph_adj,
              MixedGraph.arc_iff_arcGraph_adj] }⟩⟩)
  · -- `dcw ≥ 2` since `k12MixedWitness.toDigraph` has an arc `0 → 1`:
    by_contra hlt
    have hle1 : k12MixedWitness.directedCliqueWidth ≤ 1 := by omega
    obtain ⟨e, ⟨iso⟩⟩ := PaperLib.Digraph.hasDirectedCliqueWidth_iff.mp
      (k12MixedWitness.isLoopless_toDigraph.directedCliqueWidth_le_iff.mp hle1)
    have hno_arc : ∀ (d : DirCwExpr 1) (x y : d.Vertex), ¬ d.digraph.Adj x y := by
      intro d
      induction d with
      | empty => intro x _; exact x.elim
      | vertex _ => intro _ _; simp
      | union _ _ ih1 ih2 =>
          intro x y
          rcases x with x | x <;> rcases y with y | y
          · simpa [sumDigraph_adj_inl_inl] using ih1 x y
          · simp [sumDigraph_adj_inl_inr]
          · simp [sumDigraph_adj_inr_inl]
          · simpa [sumDigraph_adj_inr_inr] using ih2 x y
      | arc s d hne _ => exact (hne (Subsingleton.elim s d)).elim
      | relabel _ _ _ ih => intro x y; simpa using ih x y
    have h01 : k12MixedWitness.toDigraph.Adj 0 1 := Or.inr ⟨rfl, rfl⟩
    exact hno_arc e (iso.toEquiv.symm 0) (iso.toEquiv.symm 1)
      ((iso.map_adj_iff (x := iso.toEquiv.symm 0) (y :=
        iso.toEquiv.symm 1)).mp (by simpa using h01))

private theorem no_k12_in_mixedCwExpr2 :
    ∀ (e : MixedCwExpr 2) (x y z : e.Vertex),
      e.arcRel x y → e.edgeRel x z →
      ¬ e.edgeRel x y → ¬ e.arcRel x z →
      ¬ e.edgeRel y z → ¬ e.arcRel y z → ¬ e.arcRel z y → False
  | .empty, x, _, _, _, _, _, _, _, _, _ => x.elim
  | .vertex _, _, _, _, ha, _, _, _, _, _, _ => ha
  | .union e₁ e₂, x, y, z, ha, he, hne_xy, hna_xz, hne_yz, hna_yz, hna_zy => by
      rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z
      · exact no_k12_in_mixedCwExpr2 e₁ x y z ha he hne_xy hna_xz hne_yz hna_yz hna_zy
      · exact False.elim he
      · exact False.elim ha
      · exact False.elim ha
      · exact False.elim ha
      · exact False.elim ha
      · exact False.elim he
      · exact no_k12_in_mixedCwExpr2 e₂ x y z ha he hne_xy hna_xz hne_yz hna_yz hna_zy
  | .relabel _ _ e, x, y, z, ha, he, hne_xy, hna_xz, hne_yz, hna_yz, hna_zy =>
      no_k12_in_mixedCwExpr2 e x y z ha he hne_xy hna_xz hne_yz hna_yz hna_zy
  | .edge s d hne e, x, y, z, ha, he, hne_xy, hna_xz, hne_yz, hna_yz, hna_zy => by
      change e.edgeRel x z ∨ (e.label x = s ∧ e.label z = d) ∨
        (e.label x = d ∧ e.label z = s) at he
      rcases he with he_old | ⟨hx, hz⟩ | ⟨hx, hz⟩
      · exact no_k12_in_mixedCwExpr2 e x y z ha he_old
          (fun h ↦ hne_xy (Or.inl h)) hna_xz (fun h ↦ hne_yz (Or.inl h)) hna_yz hna_zy
      · have hy_cases : e.label y = s ∨ e.label y = d := by
          fin_cases s <;> fin_cases d <;> try exact (hne rfl).elim
          · generalize e.label y = ly; fin_cases ly <;> simp
          · generalize e.label y = ly; fin_cases ly <;> simp
        rcases hy_cases with hy | hy
        · exact hne_yz (Or.inr (Or.inl ⟨hy, hz⟩))
        · exact hne_xy (Or.inr (Or.inl ⟨hx, hy⟩))
      · have hy_cases : e.label y = s ∨ e.label y = d := by
          fin_cases s <;> fin_cases d <;> try exact (hne rfl).elim
          · generalize e.label y = ly; fin_cases ly <;> simp
          · generalize e.label y = ly; fin_cases ly <;> simp
        rcases hy_cases with hy | hy
        · exact hne_xy (Or.inr (Or.inr ⟨hx, hy⟩))
        · exact hne_yz (Or.inr (Or.inr ⟨hy, hz⟩))
  | .arc s d hne e, x, y, z, ha, he, hne_xy, hna_xz, hne_yz, hna_yz, hna_zy => by
      change e.arcRel x y ∨ (e.label x = s ∧ e.label y = d) at ha
      rcases ha with ha_old | ⟨hx, hy⟩
      · exact no_k12_in_mixedCwExpr2 e x y z ha_old he hne_xy
          (fun h ↦ hna_xz (Or.inl h)) hne_yz
          (fun h ↦ hna_yz (Or.inl h)) (fun h ↦ hna_zy (Or.inl h))
      · have hz_cases : e.label z = s ∨ e.label z = d := by
          fin_cases s <;> fin_cases d <;> try exact (hne rfl).elim
          · generalize e.label z = lz; fin_cases lz <;> simp
          · generalize e.label z = lz; fin_cases lz <;> simp
        rcases hz_cases with hz | hz
        · exact hna_zy (Or.inr ⟨hz, hy⟩)
        · exact hna_xz (Or.inr ⟨hx, hz⟩)

theorem mixedCliqueWidth_k12MixedWitness : k12MixedWitness.mixedCliqueWidth = 3 := by
  apply le_antisymm
  · simpa [Nat.card_eq_fintype_card] using
      MixedGraph.mixedCliqueWidth_le_iff.mpr k12MixedWitness.hasMixedCliqueWidth_card
  · by_contra hlt
    have hle2 : k12MixedWitness.mixedCliqueWidth ≤ 2 := by omega
    obtain ⟨e, eqv, he, ha⟩ := MixedGraph.mixedCliqueWidth_le_iff.mp hle2
    have hne : ∀ {a b : Fin 3}, ¬ k12MixedWitness.Edge a b →
      ¬ e.edgeRel (eqv.symm a) (eqv.symm b) :=
      fun h hrel ↦ h (by simpa using (he _ _).mp hrel)
    have hna : ∀ {a b : Fin 3}, ¬ k12MixedWitness.Arc a b → ¬ e.arcRel (eqv.symm a) (eqv.symm b) :=
      fun h hrel ↦ h (by simpa using (ha _ _).mp hrel)
    have ha01 : e.arcRel (eqv.symm 0) (eqv.symm 1) :=
      (ha _ _).mpr (by simpa using (show k12MixedWitness.Arc 0 1 from ⟨rfl, rfl⟩))
    have he02 : e.edgeRel (eqv.symm 0) (eqv.symm 2) :=
      (he _ _).mpr (by simpa using (show k12MixedWitness.Edge 0 2 from
        (SimpleGraph.fromRel_adj _ 0 2).mpr ⟨by decide, Or.inl ⟨rfl, rfl⟩⟩))
    exact no_k12_in_mixedCwExpr2 e (eqv.symm 0) (eqv.symm 1) (eqv.symm 2) ha01 he02
      (hne (by simp [k12MixedWitness, MixedGraph.edge_iff_edgeGraph_adj]))
      (hna (by simp [k12MixedWitness, MixedGraph.arc_iff_arcGraph_adj]))
      (hne (by simp [k12MixedWitness, MixedGraph.edge_iff_edgeGraph_adj]))
      (hna (by simp [k12MixedWitness, MixedGraph.arc_iff_arcGraph_adj]))
      (hna (by simp [k12MixedWitness, MixedGraph.arc_iff_arcGraph_adj]))

private theorem two_mul_directedCliqueWidth_le_tw {V : Type*} [Finite V] (G : MixedGraph V) :
    2 * G.directedCliqueWidth ≤ 2 * (4 ^ (G.treewidth + 1) + 1) := by
  have htw := G.isLoopless_toDigraph.directedCliqueWidth_le_four_pow_treewidth_add_one
  rw [MixedGraph.underlyingSimpleGraph_toDigraph] at htw
  change 2 * PaperLib.Digraph.directedCliqueWidth G.toDigraph ≤
    2 * (4 ^ (G.underlyingGraph.treewidth + 1) + 1)
  omega

/-- **Proposition 2 (`\label{prop:cwm-tw}`, `paper.tex:519–525, 1144–1176`)**: for every finite
acyclic mixed graph `G`,
`dcw(G) ≤ mcw(G) ≤ 2 * dcw(G) ≤ 2 * (4 ^ (tw(G) + 1) + 1)`, so `mcw` and `dcw` are equivalent
parameters (`ParamEquiv mcwParam dcwParam`), `tw` bounds `mcw` (`ParamBounds twParam mcwParam`),
and `k12MixedWitness` witnesses `dcw(G̃) = 2 ≠ 3 = mcw(G̃)`. -/
theorem prop_cwm_tw :
    (∀ {V : Type*} [Finite V] (G : MixedGraph V), G.IsAcyclic →
      G.directedCliqueWidth ≤ G.mixedCliqueWidth ∧
      G.mixedCliqueWidth ≤ 2 * G.directedCliqueWidth ∧
      2 * G.directedCliqueWidth ≤ 2 * (4 ^ (G.treewidth + 1) + 1)) ∧
    ParamEquiv mcwParam dcwParam ∧
    ParamBounds twParam mcwParam ∧
    ∃ (V : Type) (_ : Fintype V) (G : MixedGraph V),
      G.IsAcyclic ∧ G.directedCliqueWidth = 2 ∧ G.mixedCliqueWidth = 3 :=
  ⟨fun G hG ↦ ⟨directedCliqueWidth_le_mixedCliqueWidth G,
      mixedCliqueWidth_le_two_mul_directedCliqueWidth G hG, two_mul_directedCliqueWidth_le_tw G⟩,
    ⟨⟨id, Computable.id, fun G _ ↦ directedCliqueWidth_le_mixedCliqueWidth G⟩,
     ⟨fun k ↦ 2 * k, (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id).to_comp,
       fun G hG ↦ mixedCliqueWidth_le_two_mul_directedCliqueWidth G hG⟩⟩,
    ⟨fun k ↦ 2 * (4 ^ (k + 1) + 1),
      (Primrec.nat_mul.comp (Primrec.const 2)
        (Primrec.succ.comp (Primrec.nat_pow.comp (Primrec.const 4)
          (Primrec.succ.comp Primrec.id)))).to_comp,
      fun G hG ↦ (mixedCliqueWidth_le_two_mul_directedCliqueWidth G hG).trans
        (two_mul_directedCliqueWidth_le_tw G)⟩,
    Fin 3, inferInstance, k12MixedWitness, isAcyclic_k12MixedWitness,
      directedCliqueWidth_k12MixedWitness, mixedCliqueWidth_k12MixedWitness⟩

end Papers.arxiv_2604_15274
