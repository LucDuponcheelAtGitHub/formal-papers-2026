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

public import Papers.arxiv_2604_15274.Defs

import Mathlib.Computability.Primrec.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import TauCeti.Computability.Primrec.Bitwise

/-!
# Mixed Clique-Width, Grid Lower Bounds, Tournaments, and Diversity Bounds (`arXiv:2604.15274`)

This module formalizes induced-subgraph monotonicity and the linear grid clique-width lower bound,
Proposition 1 (`\label{prop:cwm-cwu}`), Claim 10 (`\label{claim:cwm-dir-comp-graph}`), and
Proposition 6 (`\label{prop:ndm-cwm}`) of *"The Parameterized Complexity of Coloring Mixed Graphs"*
(`arXiv:2604.15274`) under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2604_15274

open Function PaperLib PaperLib.Digraph

/-! ### 1. Induced-Subgraph Monotonicity and Grid Clique-Width Lower Bound -/

/-- Restricting a `SimpleGraph.CwExpr k` to vertices satisfying `P : e.Vertex → Bool`. -/
private theorem exists_restrictCwExpr {k : ℕ} :
    ∀ (e : SimpleGraph.CwExpr k) (P : e.Vertex → Bool),
      ∃ (e' : SimpleGraph.CwExpr k) (eqv : e'.Vertex ≃ {x : e.Vertex // P x = true}),
        (∀ x, e'.label x = e.label (eqv x).1) ∧
        (∀ x y, e'.graph.Adj x y ↔ e.graph.Adj (eqv x).1 (eqv y).1)
  | .empty, _ =>
      ⟨.empty,
        { toFun := fun x : Empty ↦ x.elim
          invFun := fun x ↦ x.1.elim
          left_inv := fun x : Empty ↦ x.elim
          right_inv := fun x ↦ x.1.elim },
        fun x : Empty ↦ x.elim, fun x : Empty ↦ x.elim⟩
  | .vertex l, P => by
      cases hP : P () with
      | true =>
        refine ⟨.vertex l,
          { toFun := fun _ ↦ ⟨(), hP⟩
            invFun := fun _ ↦ ()
            left_inv := fun () ↦ rfl
            right_inv := fun ⟨(), _⟩ ↦ rfl },
          fun _ ↦ rfl, fun _ _ ↦ by simp [SimpleGraph.CwExpr.graph, SimpleGraph.CwExpr.adjRel]⟩
      | false =>
        refine ⟨.empty,
          { toFun := fun x : Empty ↦ x.elim
            invFun := fun x ↦ by have hx := x.2; rw [hP] at hx; exact Bool.noConfusion hx
            left_inv := fun x : Empty ↦ x.elim
            right_inv := fun x ↦ by have hx := x.2; rw [hP] at hx; exact Bool.noConfusion hx },
          fun x : Empty ↦ x.elim, fun x : Empty ↦ x.elim⟩
  | .union e₁ e₂, P => by
      obtain ⟨e₁', eqv₁, hl₁, ha₁⟩ := exists_restrictCwExpr e₁ (fun x ↦ P (.inl x))
      obtain ⟨e₂', eqv₂, hl₂, ha₂⟩ := exists_restrictCwExpr e₂ (fun y ↦ P (.inr y))
      let eqv : (e₁'.Vertex ⊕ e₂'.Vertex) ≃ {x : e₁.Vertex ⊕ e₂.Vertex // P x = true} :=
        (eqv₁.sumCongr eqv₂).trans
          { toFun := fun
              | .inl ⟨x, hx⟩ => ⟨.inl x, hx⟩
              | .inr ⟨y, hy⟩ => ⟨.inr y, hy⟩
            invFun := fun
              | ⟨.inl x, hx⟩ => .inl ⟨x, hx⟩
              | ⟨.inr y, hy⟩ => .inr ⟨y, hy⟩
            left_inv := fun | .inl ⟨_, _⟩ => rfl | .inr ⟨_, _⟩ => rfl
            right_inv := fun | ⟨.inl _, _⟩ => rfl | ⟨.inr _, _⟩ => rfl }
      refine ⟨.union e₁' e₂', eqv, fun x ↦ ?_, fun x y ↦ ?_⟩
      · rcases x with x | y
        · exact hl₁ x
        · exact hl₂ y
      · rcases x with x | x <;> rcases y with y | y
        · exact ha₁ x y
        · exact Iff.rfl
        · exact Iff.rfl
        · exact ha₂ x y
  | .join s d hne e, P => by
      obtain ⟨e', eqv, hl, ha⟩ := exists_restrictCwExpr e P
      refine ⟨.join s d hne e', eqv, hl, fun x y ↦ ?_⟩
      simp only [SimpleGraph.CwExpr.graph_join_adj, ha x y, hl x, hl y]
  | .relabel s d hne e, P => by
      obtain ⟨e', eqv, hl, ha⟩ := exists_restrictCwExpr e P
      refine ⟨.relabel s d hne e', eqv, fun x ↦ ?_, ha⟩
      simp only [SimpleGraph.CwExpr.label_relabel, hl x]

/-- Induced-subgraph monotonicity for undirected clique-width (`paper.tex:676`). -/
theorem hasCliqueWidth_of_embedding {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (emb : G ↪g H) {k : ℕ} (hH : H.HasCliqueWidth k) : G.HasCliqueWidth k := by
  classical
  obtain ⟨e, ⟨iso⟩⟩ := hH
  let P : e.Vertex → Bool := fun x ↦ decide (iso x ∈ Set.range emb)
  obtain ⟨e', eqvR, _, haR⟩ := exists_restrictCwExpr e P
  refine ⟨e', ⟨?_⟩⟩
  let eqv1 : e'.Vertex ≃ {x : e.Vertex // iso x ∈ Set.range emb} :=
    eqvR.trans (Equiv.subtypeEquivRight fun x ↦ by simp [P])
  let eqv2 : {x : e.Vertex // iso x ∈ Set.range emb} ≃ V :=
    { toFun := fun x ↦ Classical.choose x.2
      invFun := fun v ↦ ⟨iso.symm (emb v), ⟨v, by simp⟩⟩
      left_inv := fun x ↦ by
        ext
        have hch := Classical.choose_spec x.2
        simp [hch]
      right_inv := fun v ↦ emb.injective (Classical.choose_spec (⟨v, by simp⟩ :
        iso (iso.symm (emb v)) ∈ Set.range emb) |>.trans (by simp)) }
  refine { toEquiv := eqv1.trans eqv2, map_rel_iff' := fun {x y} ↦ ?_ }
  have hx : emb (eqv2 (eqv1 x)) = iso (eqvR x).1 := Classical.choose_spec (eqv1 x).2
  have hy : emb (eqv2 (eqv1 y)) = iso (eqvR y).1 := Classical.choose_spec (eqv1 y).2
  change G.Adj (eqv2 (eqv1 x)) (eqv2 (eqv1 y)) ↔ e'.graph.Adj x y
  rw [← emb.map_rel_iff, hx, hy, iso.map_rel_iff]
  exact (haR x y).symm

/-- Induced-subgraph monotonicity for `SimpleGraph.cliqueWidth`. -/
theorem cliqueWidth_le_of_embedding {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (emb : G ↪g H) :
    G.cliqueWidth ≤ H.cliqueWidth := by
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype W := Fintype.ofFinite W
  exact SimpleGraph.cliqueWidth_le_iff.mpr
    (hasCliqueWidth_of_embedding emb H.hasCliqueWidth_cliqueWidth)

/-- The `(n × n)` grid graph on `Fin n × Fin n`. -/
@[expose]
def gridGraph (n : ℕ) : SimpleGraph (Fin n × Fin n) where
  Adj u v :=
    (u.1 = v.1 ∧ (u.2.1 + 1 = v.2.1 ∨ v.2.1 + 1 = u.2.1)) ∨
    (u.2 = v.2 ∧ (u.1.1 + 1 = v.1.1 ∨ v.1.1 + 1 = u.1.1))
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
    · exact Or.inl ⟨h1.symm, Or.inr h2⟩
    · exact Or.inl ⟨h1.symm, Or.inl h2⟩
    · exact Or.inr ⟨h1.symm, Or.inr h2⟩
    · exact Or.inr ⟨h1.symm, Or.inl h2⟩⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨_, h | h⟩ | ⟨_, h | h⟩ <;> omega⟩

/-- Balanced subexpression cut lemma for `SimpleGraph.CwExpr k`: every `k`-expression on more than
`2 * M` vertices contains a subexpression `e₀` on `(M, 2 * M]` vertices whose labels refine both
the outer labeling and the external-neighborhood equivalence. -/
private theorem cwExpr_subexpr_cut {k : ℕ} (M : ℕ) (hM : 1 ≤ M) :
    ∀ (e : SimpleGraph.CwExpr k), 2 * M < Fintype.card e.Vertex →
      ∃ (e₀ : SimpleGraph.CwExpr k) (ι : e₀.Vertex ↪ e.Vertex),
        M < Fintype.card e₀.Vertex ∧ Fintype.card e₀.Vertex ≤ 2 * M ∧
        (∀ x y : e₀.Vertex, e₀.label x = e₀.label y → e.label (ι x) = e.label (ι y)) ∧
        (∀ x y : e₀.Vertex, e₀.label x = e₀.label y →
          ∀ z : e.Vertex, z ∉ Set.range ι → (e.graph.Adj (ι x) z ↔ e.graph.Adj (ι y) z))
  | .empty, hcard => by simp at hcard
  | .vertex _, hcard => by simp at hcard; omega
  | .join s d hne e, hcard => by
      obtain ⟨e₀, ι, h1, h2, hlbl, hadj⟩ := cwExpr_subexpr_cut M hM e hcard
      refine ⟨e₀, ι, h1, h2, hlbl, fun x y hxy z hz ↦ ?_⟩
      simp only [SimpleGraph.CwExpr.graph_join_adj, hadj x y hxy z hz, hlbl x y hxy]
  | .relabel s d hne e, hcard => by
      obtain ⟨e₀, ι, h1, h2, hlbl, hadj⟩ := cwExpr_subexpr_cut M hM e hcard
      refine ⟨e₀, ι, h1, h2, fun x y hxy ↦ ?_, hadj⟩
      simp only [SimpleGraph.CwExpr.label_relabel, hlbl x y hxy]
  | .union e₁ e₂, hcard => by
      have hsum : Fintype.card (e₁.Vertex ⊕ e₂.Vertex) =
          Fintype.card e₁.Vertex + Fintype.card e₂.Vertex := Fintype.card_sum
      change 2 * M < Fintype.card (e₁.Vertex ⊕ e₂.Vertex) at hcard
      rw [hsum] at hcard
      by_cases h1 : 2 * M < Fintype.card e₁.Vertex
      · obtain ⟨e₀, ι₁, ha, hb, hlbl, hadj⟩ := cwExpr_subexpr_cut M hM e₁ h1
        refine ⟨e₀, ι₁.trans Function.Embedding.inl, ha, hb, hlbl, fun x y hxy z hz ↦ ?_⟩
        rcases z with z₁ | z₂
        · have hz₁ : z₁ ∉ Set.range ι₁ := fun ⟨w, hw⟩ ↦ hz ⟨w, congrArg Sum.inl hw⟩
          exact hadj x y hxy z₁ hz₁
        · simp [SimpleGraph.CwExpr.graph_union, SimpleGraph.sum_adj]
      · by_cases h2 : 2 * M < Fintype.card e₂.Vertex
        · obtain ⟨e₀, ι₂, ha, hb, hlbl, hadj⟩ := cwExpr_subexpr_cut M hM e₂ h2
          refine ⟨e₀, ι₂.trans Function.Embedding.inr, ha, hb, hlbl, fun x y hxy z hz ↦ ?_⟩
          rcases z with z₁ | z₂
          · simp [SimpleGraph.CwExpr.graph_union, SimpleGraph.sum_adj]
          · have hz₂ : z₂ ∉ Set.range ι₂ := fun ⟨w, hw⟩ ↦ hz ⟨w, congrArg Sum.inr hw⟩
            exact hadj x y hxy z₂ hz₂
        · by_cases hm1 : M < Fintype.card e₁.Vertex
          · refine ⟨e₁, Function.Embedding.inl, hm1, Nat.le_of_not_lt h1, fun _ _ h ↦ h,
              fun x y _ z hz ↦ ?_⟩
            rcases z with z₁ | z₂
            · exact (hz ⟨z₁, rfl⟩).elim
            · simp [SimpleGraph.CwExpr.graph_union, SimpleGraph.sum_adj]
          · refine ⟨e₂, Function.Embedding.inr, by omega, Nat.le_of_not_lt h2, fun _ _ h ↦ h,
              fun x y _ z hz ↦ ?_⟩
            rcases z with z₁ | z₂
            · simp [SimpleGraph.CwExpr.graph_union, SimpleGraph.sum_adj]
            · exact (hz ⟨z₂, rfl⟩).elim

private theorem exists_fin_step_boundary {n : ℕ} (P : Fin n → Prop)
    (a b : Fin n) (ha : P a) (hb : ¬ P b) :
    ∃ (c c' : Fin n), P c ∧ ¬ P c' ∧ (c.1 + 1 = c'.1 ∨ c'.1 + 1 = c.1) := by
  classical
  suffices ∀ (d : ℕ) (x y : Fin n), (x.1 + d = y.1 ∨ y.1 + d = x.1) → P x → ¬ P y →
      ∃ c c' : Fin n, P c ∧ ¬ P c' ∧ (c.1 + 1 = c'.1 ∨ c'.1 + 1 = c.1) by
    rcases le_total a.1 b.1 with hle | hle
    · exact this (b.1 - a.1) a b (Or.inl (by omega)) ha hb
    · exact this (a.1 - b.1) a b (Or.inr (by omega)) ha hb
  intro d
  induction d with
  | zero =>
    intro x y hxy hx hy
    have heq : x = y := Fin.ext (by omega)
    exact (hy (heq ▸ hx)).elim
  | succ d ih =>
    intro x y hxy hx hy
    rcases hxy with hxy | hxy
    · let z : Fin n := ⟨x.1 + 1, by have := y.2; omega⟩
      by_cases hz : P z
      · exact ih z y (Or.inl (by dsimp [z]; omega)) hz hy
      · exact ⟨x, z, hx, hz, Or.inl rfl⟩
    · let z : Fin n := ⟨y.1 + 1, by have := x.2; omega⟩
      by_cases hz : P z
      · exact ⟨z, y, hz, hy, Or.inr rfl⟩
      · exact ih x z (Or.inr (by dsimp [z]; omega)) hx hz

/-- Linear grid clique-width lower bound (`m ≤ cw(gridGraph (6 * m))`) under standard Lean
axioms, proving that `(n × n)` grids have unbounded undirected clique-width. -/
theorem le_cliqueWidth_gridGraph (m : ℕ) (hm : 1 ≤ m) :
    m ≤ (gridGraph (6 * m)).cliqueWidth := by
  classical
  let n := 6 * m
  have hn : 6 * m = n := rfl
  let k := (gridGraph n).cliqueWidth
  obtain ⟨e, ⟨iso⟩⟩ := (gridGraph n).hasCliqueWidth_cliqueWidth
  let M := 12 * m ^ 2
  have hM : 1 ≤ M := by dsimp [M]; nlinarith
  have hcard_e : Fintype.card e.Vertex = n * n := by
    rw [Fintype.card_congr iso.toEquiv, Fintype.card_prod, Fintype.card_fin]
  have h2M : 2 * M < Fintype.card e.Vertex := by
    rw [hcard_e]; dsimp [M, n]; nlinarith
  obtain ⟨e₀, ι, hlo, hhi, _, hadj⟩ := cwExpr_subexpr_cut M hM e h2M
  let emb : e₀.Vertex ↪ Fin n × Fin n := ι.trans iso.toEquiv.toEmbedding
  let S : Finset (Fin n × Fin n) := Finset.univ.map emb
  have hScard : S.card = Fintype.card e₀.Vertex := by simp [S]
  have hS_iff : ∀ p : Fin n × Fin n, p ∈ S ↔ iso.symm p ∈ Set.range ι := by
    intro p
    simp only [S, Finset.mem_map, Finset.mem_univ, true_and, emb, Function.Embedding.trans_apply,
      Equiv.coe_toEmbedding, Set.mem_range]
    constructor
    · rintro ⟨x, hx⟩; exact ⟨x, by rw [← hx]; exact (iso.symm_apply_apply (ι x)).symm⟩
    · rintro ⟨x, hx⟩; exact ⟨x, by change iso (ι x) = p; rw [hx]; exact iso.apply_symm_apply p⟩
  have hlabel_sep : ∀ x y : e₀.Vertex,
      (∃ w : Fin n × Fin n, w ∉ S ∧
        (gridGraph n).Adj (emb x) w ∧ ¬ (gridGraph n).Adj (emb y) w) →
      e₀.label x ≠ e₀.label y := by
    intro x y ⟨w, hwS, hxw, hyw⟩ hlbl
    have hw_not : iso.symm w ∉ Set.range ι := by rwa [← hS_iff]
    have hiff := hadj x y hlbl (iso.symm w) hw_not
    have h1 : e.graph.Adj (ι x) (iso.symm w) := by
      have hxw' : (gridGraph n).Adj (iso (ι x)) (iso (iso.symm w)) := by
        simpa [emb] using hxw
      exact (iso.map_rel_iff (a := ι x) (b := iso.symm w)).mp hxw'
    have h2 : e.graph.Adj (ι y) (iso.symm w) := hiff.mp h1
    have h3 : (gridGraph n).Adj (emb y) w := by
      have hyw' := (iso.map_rel_iff (a := ι y) (b := iso.symm w)).mpr h2
      simpa [emb] using hyw'
    exact hyw h3
  let isMixedRow (r : Fin n) : Prop :=
    (∃ c : Fin n, (r, c) ∈ S) ∧ (∃ c : Fin n, (r, c) ∉ S)
  let mixedRows : Finset (Fin n) := Finset.univ.filter isMixedRow
  by_cases hmix : 2 * m ≤ mixedRows.card
  · -- Pigeonhole on even vs. odd row indices gives `≥ m` same-parity mixed rows:
    let evenR := mixedRows.filter fun r : Fin n ↦ r.1 % 2 = 0
    let oddR := mixedRows.filter fun r : Fin n ↦ r.1 % 2 = 1
    have hpart : evenR.card + oddR.card = mixedRows.card := by
      have hdisj : Disjoint evenR oddR := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
      have hunion : evenR ∪ oddR = mixedRows := by
        ext r; simp only [evenR, oddR, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; rcases Nat.mod_two_eq_zero_or_one r.1 with h0 | h1
          · exact Or.inl ⟨h, h0⟩
          · exact Or.inr ⟨h, h1⟩
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hex_R : ∃ R : Finset (Fin n), m ≤ R.card ∧
        (∀ r ∈ R, isMixedRow r) ∧ (∀ r₁ ∈ R, ∀ r₂ ∈ R, r₁ ≠ r₂ → r₁.1 + 1 ≠ r₂.1 ∧ r₂.1 + 1 ≠ r₁.1)
        := by
      rcases le_total evenR.card oddR.card with hle | hle
      · refine ⟨oddR, by omega, fun r hr ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2,
          fun r₁ h1 r₂ h2 _ ↦ ?_⟩
        have p1 := (Finset.mem_filter.mp h1).2; have p2 := (Finset.mem_filter.mp h2).2
        omega
      · refine ⟨evenR, by omega, fun r hr ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2,
          fun r₁ h1 r₂ h2 _ ↦ ?_⟩
        have p1 := (Finset.mem_filter.mp h1).2; have p2 := (Finset.mem_filter.mp h2).2
        omega
    obtain ⟨R, hRcard, hRmix, hRsep⟩ := hex_R
    have hpick : ∀ r : R, ∃ (x : e₀.Vertex) (w : Fin n × Fin n),
        (emb x).1 = r.1 ∧ w.1 = r.1 ∧ w ∉ S ∧ (gridGraph n).Adj (emb x) w := by
      intro ⟨r, hr⟩
      obtain ⟨⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩⟩ := hRmix r hr
      obtain ⟨c, c', hcS, hc'S, hstep⟩ :=
        exists_fin_step_boundary (fun c : Fin n ↦ (r, c) ∈ S) c₁ c₂ hc₁ hc₂
      obtain ⟨x, _, hx⟩ := Finset.mem_map.mp hcS
      exact ⟨x, (r, c'), by simp [hx], rfl, hc'S, Or.inl ⟨by simp [hx], by simpa [hx] using hstep⟩⟩
    choose fx fw hfx_r hfw_r hfw_not hfw_adj using hpick
    have hinj : Injective (fun r : R ↦ e₀.label (fx r)) := by
      intro r₁ r₂ hlbl
      by_contra hne
      have hne_val : r₁.1 ≠ r₂.1 := fun h ↦ hne (Subtype.ext h)
      have hsep := hRsep r₁.1 r₁.2 r₂.1 r₂.2 hne_val
      have hnot_adj : ¬ (gridGraph n).Adj (emb (fx r₂)) (fw r₁) := by
        intro hadj2
        rcases hadj2 with ⟨h1, _⟩ | ⟨_, h2 | h2⟩
        · rw [hfx_r r₂, hfw_r r₁] at h1; exact hne_val h1.symm
        · rw [hfx_r r₂, hfw_r r₁] at h2; exact hsep.2 h2
        · rw [hfx_r r₂, hfw_r r₁] at h2; exact hsep.1 h2
      exact hlabel_sep (fx r₁) (fx r₂) ⟨fw r₁, hfw_not r₁, hfw_adj r₁, hnot_adj⟩ hlbl
    have hle := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_coe, Fintype.card_fin] at hle
    exact hRcard.trans hle
  · -- `< 2 * m` mixed rows forces a full and an empty row, so all `3 * m` even columns are mixed:
    let fullRows : Finset (Fin n) := Finset.univ.filter fun r ↦ ∀ c : Fin n, (r, c) ∈ S
    let emptyRows : Finset (Fin n) := Finset.univ.filter fun r ↦ ∀ c : Fin n, (r, c) ∉ S
    have hS_le_rows : S.card ≤ (fullRows.card + mixedRows.card) * n := by
      have hsub : S ⊆ (fullRows ∪ mixedRows) ×ˢ (Finset.univ : Finset (Fin n)) := by
        intro ⟨r, c⟩ hrc
        simp only [Finset.mem_product, Finset.mem_union, Finset.mem_univ, and_true]
        by_cases hall : ∀ c' : Fin n, (r, c') ∈ S
        · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hall⟩)
        · push Not at hall
          exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ r, ⟨c, hrc⟩, hall⟩)
      have hdisj : Disjoint fullRows mixedRows :=
        Finset.disjoint_filter.mpr fun r _ hfull ⟨_, ⟨c, hc⟩⟩ ↦ hc (hfull c)
      calc S.card ≤ ((fullRows ∪ mixedRows) ×ˢ (Finset.univ : Finset (Fin n))).card :=
            Finset.card_le_card hsub
        _ = (fullRows ∪ mixedRows).card * n := by
            rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
        _ = (fullRows.card + mixedRows.card) * n := by rw [Finset.card_union_of_disjoint hdisj]
    have hfull_le : fullRows.card * n ≤ S.card := by
      have hsub : fullRows ×ˢ (Finset.univ : Finset (Fin n)) ⊆ S := by
        intro ⟨r, c⟩ hrc
        have hr := (Finset.mem_filter.mp (Finset.mem_product.mp hrc).1).2
        exact hr c
      calc fullRows.card * n = (fullRows ×ˢ (Finset.univ : Finset (Fin n))).card := by
            rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
        _ ≤ S.card := Finset.card_le_card hsub
    have hfull_pos : 0 < fullRows.card := by
      by_contra h0
      have hf0 : fullRows.card = 0 := Nat.eq_zero_of_not_pos h0
      rw [hf0, zero_add] at hS_le_rows
      have h1 : 12 * m ^ 2 < mixedRows.card * (6 * m) := by
        dsimp [M, n] at hlo hScard hS_le_rows; omega
      have h2 : mixedRows.card * (6 * m) < (2 * m) * (6 * m) :=
        Nat.mul_lt_mul_of_pos_right (Nat.lt_of_not_ge hmix) (by omega)
      nlinarith
    have hfull_bound : fullRows.card ≤ 4 * m := by
      have h1 : fullRows.card * (6 * m) ≤ 2 * (12 * m ^ 2) := by
        dsimp [M, n] at hhi hScard hfull_le; omega
      nlinarith
    have hfull_ne : fullRows.Nonempty := Finset.card_pos.mp hfull_pos
    obtain ⟨rFull, hrFull⟩ := hfull_ne
    have hFull_mem : ∀ c : Fin n, (rFull, c) ∈ S := (Finset.mem_filter.mp hrFull).2
    have hempty_exists : ∃ rEmpty : Fin n, ∀ c : Fin n, (rEmpty, c) ∉ S := by
      have hlt_n : (fullRows ∪ mixedRows).card < (Finset.univ : Finset (Fin n)).card := by
        have hle_u : (fullRows ∪ mixedRows).card ≤ fullRows.card + mixedRows.card :=
          Finset.card_union_le _ _
        simp only [Finset.card_univ, Fintype.card_fin]
        dsimp [n]; omega
      obtain ⟨r, _, hr_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_n
      refine ⟨r, fun c hrc ↦ ?_⟩
      by_cases hall : ∀ c' : Fin n, (r, c') ∈ S
      · exact hr_not (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hall⟩))
      · push Not at hall
        exact hr_not (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ r, ⟨c, hrc⟩,
        hall⟩))
    obtain ⟨rEmpty, hEmpty_not⟩ := hempty_exists
    -- Every even column `2 * t` (`t : Fin (3 * m)`) has a vertical boundary edge:
    have hpick : ∀ t : Fin (3 * m), ∃ (x : e₀.Vertex) (w : Fin n × Fin n),
        (emb x).2 = ⟨2 * t.1, by dsimp [n]; omega⟩ ∧
        w.2 = ⟨2 * t.1, by dsimp [n]; omega⟩ ∧ w ∉ S ∧ (gridGraph n).Adj (emb x) w := by
      intro t
      let c : Fin n := ⟨2 * t.1, by dsimp [n]; omega⟩
      obtain ⟨r, r', hrS, hr'S, hstep⟩ :=
        exists_fin_step_boundary (fun r : Fin n ↦ (r, c) ∈ S) rFull rEmpty (hFull_mem c) (hEmpty_not
        c)
      obtain ⟨x, _, hx⟩ := Finset.mem_map.mp hrS
      exact ⟨x, (r', c), by simp [hx, c], rfl, hr'S, Or.inr ⟨by simp [hx], by simpa [hx] using
      hstep⟩⟩
    choose fx fw hfx_c hfw_c hfw_not hfw_adj using hpick
    have hinj : Injective (fun t : Fin (3 * m) ↦ e₀.label (fx t)) := by
      intro t₁ t₂ hlbl
      by_contra hne
      have hne_val : t₁.1 ≠ t₂.1 := fun h ↦ hne (Fin.ext h)
      have hnot_adj : ¬ (gridGraph n).Adj (emb (fx t₂)) (fw t₁) := by
        intro hadj2
        rcases hadj2 with ⟨_, h2 | h2⟩ | ⟨h1, _⟩
        · rw [hfx_c t₂, hfw_c t₁] at h2; dsimp at h2; omega
        · rw [hfx_c t₂, hfw_c t₁] at h2; dsimp at h2; omega
        · rw [hfx_c t₂, hfw_c t₁] at h1
          have := congrArg Fin.val h1; dsimp at this; omega
      exact hlabel_sep (fx t₁) (fx t₂) ⟨fw t₁, hfw_not t₁, hfw_adj t₁, hnot_adj⟩ hlbl
    have hle := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin] at hle
    dsimp only [n] at hle
    omega

/-! ### 2. Proposition 1 (`prop:cwm-cwu`, `paper.tex:506–509`) -/

/-- Converts a mixed `k`-expression into an undirected `k`-expression for `U(G)` by replacing
both `.edge` and `.arc` with `.join` (`paper.tex:511`). -/
private theorem MixedCwExpr.exists_toUndirCwExpr {k : ℕ} :
    ∀ (e : MixedCwExpr k),
      ∃ (e' : SimpleGraph.CwExpr k) (eqv : e'.Vertex ≃ e.Vertex),
        (∀ x, e'.label x = e.label (eqv x)) ∧
        (∀ x y, e'.graph.Adj x y ↔
          e.edgeRel (eqv x) (eqv y) ∨ e.arcRel (eqv x) (eqv y) ∨ e.arcRel (eqv y) (eqv x))
  | .empty =>
      ⟨.empty, Equiv.refl _, fun x ↦ x.elim, fun x _ ↦ x.elim⟩
  | .vertex l =>
      ⟨.vertex l, Equiv.refl _, fun _ ↦ rfl,
        fun x y ↦ ⟨fun h ↦ False.elim (h.ne (Subsingleton.elim x y)), by simp⟩⟩
  | .union e₁ e₂ => by
      obtain ⟨e₁', eqv₁, hl₁, ha₁⟩ := e₁.exists_toUndirCwExpr
      obtain ⟨e₂', eqv₂, hl₂, ha₂⟩ := e₂.exists_toUndirCwExpr
      refine ⟨.union e₁' e₂', eqv₁.sumCongr eqv₂, fun x ↦ ?_, fun x y ↦ ?_⟩
      · rcases x with x | y
        · exact hl₁ x
        · exact hl₂ y
      · rcases x with x | x <;> rcases y with y | y
        · exact ha₁ x y
        · simp [SimpleGraph.CwExpr.graph_union, SimpleGraph.sum_adj]
        · simp [SimpleGraph.CwExpr.graph_union, SimpleGraph.sum_adj]
        · exact ha₂ x y
  | .edge s d hne e => by
      obtain ⟨e', eqv, hl, ha⟩ := e.exists_toUndirCwExpr
      refine ⟨.join s d hne e', eqv, hl, fun x y ↦ ?_⟩
      simp only [SimpleGraph.CwExpr.graph_join_adj, ha x y, hl x, hl y, edgeRel_edge, arcRel_edge]
      tauto
  | .arc s d hne e => by
      obtain ⟨e', eqv, hl, ha⟩ := e.exists_toUndirCwExpr
      refine ⟨.join s d hne e', eqv, hl, fun x y ↦ ?_⟩
      simp only [SimpleGraph.CwExpr.graph_join_adj, ha x y, hl x, hl y, edgeRel_arc, arcRel_arc]
      tauto
  | .relabel s d e => by
      obtain ⟨e', eqv, hl, ha⟩ := e.exists_toUndirCwExpr
      by_cases hsd : s = d
      · subst hsd
        refine ⟨e', eqv, fun x ↦ ?_, ha⟩
        change e'.label x = if e.label (eqv x) = s then s else e.label (eqv x)
        split_ifs with h
        · rw [hl x, h]
        · exact hl x
      · refine ⟨.relabel s d hsd e', eqv, fun x ↦ ?_, ha⟩
        simp only [SimpleGraph.CwExpr.label_relabel, MixedCwExpr.label_relabel, hl x]

/-- `cw(G) ≤ mcw(G)` for every finite mixed graph `G` (`paper.tex:507, 511`). -/
theorem cliqueWidth_le_mixedCliqueWidth {V : Type*} [Finite V] (G : MixedGraph V) :
    G.cliqueWidth ≤ G.mixedCliqueWidth := by
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨e, eqv, he, ha⟩ := G.hasMixedCliqueWidth_mixedCliqueWidth
  obtain ⟨e', eqv', _, ha'⟩ := e.exists_toUndirCwExpr
  refine SimpleGraph.cliqueWidth_le_iff.mpr ⟨e', ⟨{
    toEquiv := eqv'.trans eqv
    map_rel_iff' := fun {x y} ↦ by
      change G.underlyingGraph.Adj (eqv (eqv' x)) (eqv (eqv' y)) ↔ e'.graph.Adj x y
      rw [MixedGraph.underlyingGraph_adj, ← he, ← ha, ← ha]
      exact (ha' x y).symm }⟩⟩

/-- Dropping all `.edge` operations from a mixed `k`-expression yields a mixed `k`-expression for
`G.arcSubgraph` (`paper.tex:513`). -/
private def MixedCwExpr.dropEdges {k : ℕ} : MixedCwExpr k → MixedCwExpr k
  | .empty => .empty
  | .vertex l => .vertex l
  | .union e₁ e₂ => .union e₁.dropEdges e₂.dropEdges
  | .edge _ _ _ e => e.dropEdges
  | .arc s d hne e => .arc s d hne e.dropEdges
  | .relabel s d e => .relabel s d e.dropEdges

private def MixedCwExpr.dropEdgesEquiv {k : ℕ} :
    (e : MixedCwExpr k) → e.dropEdges.Vertex ≃ e.Vertex
  | .empty => Equiv.refl _
  | .vertex _ => Equiv.refl _
  | .union e₁ e₂ => e₁.dropEdgesEquiv.sumCongr e₂.dropEdgesEquiv
  | .edge _ _ _ e => e.dropEdgesEquiv
  | .arc _ _ _ e => e.dropEdgesEquiv
  | .relabel _ _ e => e.dropEdgesEquiv

private theorem MixedCwExpr.dropEdges_spec {k : ℕ} :
    ∀ (e : MixedCwExpr k),
      (∀ x, e.dropEdges.label x = e.label (e.dropEdgesEquiv x)) ∧
      (∀ x y, ¬ e.dropEdges.edgeRel x y) ∧
      (∀ x y, e.dropEdges.arcRel x y ↔ e.arcRel (e.dropEdgesEquiv x) (e.dropEdgesEquiv y))
  | .empty => ⟨fun x ↦ x.elim, fun x _ ↦ x.elim, fun x _ ↦ x.elim⟩
  | .vertex _ => ⟨fun _ ↦ rfl, fun _ _ h ↦ h, fun _ _ ↦ Iff.rfl⟩
  | .union e₁ e₂ => by
      obtain ⟨hl1, he1, ha1⟩ := e₁.dropEdges_spec
      obtain ⟨hl2, he2, ha2⟩ := e₂.dropEdges_spec
      refine ⟨fun | .inl x => hl1 x | .inr y => hl2 y,
        fun | .inl x, .inl y => he1 x y | .inl _, .inr _ => id | .inr _, .inl _ => id
            | .inr x, .inr y => he2 x y,
        fun | .inl x, .inl y => ha1 x y | .inl _, .inr _ => Iff.rfl | .inr _, .inl _ => Iff.rfl
            | .inr x, .inr y => ha2 x y⟩
  | .edge _ _ _ e => e.dropEdges_spec
  | .arc s d hne e => by
      obtain ⟨hl, he, ha⟩ := e.dropEdges_spec
      exact ⟨hl, he, fun x y ↦ by
        simp only [dropEdges, arcRel, ha x y, hl x, hl y, dropEdgesEquiv]
        rfl⟩
  | .relabel s d e => by
      obtain ⟨hl, he, ha⟩ := e.dropEdges_spec
      refine ⟨fun x ↦ by
        simp only [dropEdges, label, hl x, dropEdgesEquiv]
        rfl, he, ha⟩

/-- `mcw(AG(G)) ≤ mcw(G)` (`paper.tex:513`). -/
theorem mixedCliqueWidth_arcSubgraph_le {V : Type*} [Finite V] (G : MixedGraph V) :
    G.arcSubgraph.mixedCliqueWidth ≤ G.mixedCliqueWidth := by
  obtain ⟨e, eqv, _, ha⟩ := G.hasMixedCliqueWidth_mixedCliqueWidth
  obtain ⟨_, hde, hda⟩ := e.dropEdges_spec
  refine MixedGraph.mixedCliqueWidth_le_iff.mpr ⟨e.dropEdges, e.dropEdgesEquiv.trans eqv,
    fun x y ↦ ⟨fun h ↦ (hde x y h).elim, fun h ↦ (MixedGraph.arcSubgraph_edge G _ _ h).elim⟩,
    fun x y ↦ (hda x y).trans ((ha _ _).trans (MixedGraph.arcSubgraph_arc G _ _).symm)⟩

/-- Mixed graph `G_n` from `paper.tex:515`: lex-increasing arcs on `gridGraph n` and undirected
edges on all remaining distinct vertex pairs, so `U(G_n) = K_{n²}` (`cw = 2`, `nd = 1`) while
`AG(G_n)` has underlying graph `gridGraph n`. -/
def gridCliqueMixedGraph (n : ℕ) : MixedGraph (Fin n × Fin n) where
  edgeGraph := SimpleGraph.fromRel fun u v ↦ u ≠ v ∧ ¬ (gridGraph n).Adj u v
  arcGraph := { Adj := fun u v ↦ (gridGraph n).Adj u v ∧ u.1.1 + u.2.1 < v.1.1 + v.2.1 }
  arc_loopless := isLoopless_iff.mpr fun _ ⟨_, h⟩ ↦ Nat.lt_irrefl _ h
  disjoint_edge_arc {u v} he ha := by
    obtain ⟨_, ⟨_, hnot⟩ | ⟨_, hnot⟩⟩ := (SimpleGraph.fromRel_adj _ u v).mp he
    · exact hnot ha.1
    · exact hnot ((gridGraph n).adj_symm ha.1)

theorem isAcyclic_gridCliqueMixedGraph (n : ℕ) : (gridCliqueMixedGraph n).IsAcyclic := by
  rw [MixedGraph.isAcyclic_iff_irrefl_transGen]
  have hlt : ∀ {u v : Fin n × Fin n},
      Relation.TransGen (gridCliqueMixedGraph n).Arc u v → u.1.1 + u.2.1 < v.1.1 + v.2.1 := by
    intro u v h
    induction h with
    | single hab => exact hab.2
    | tail _ hbc ih => exact ih.trans hbc.2
  exact fun u hu ↦ Nat.lt_irrefl _ (hlt hu)

theorem underlyingGraph_gridCliqueMixedGraph (n : ℕ) :
    (gridCliqueMixedGraph n).underlyingGraph = ⊤ := by
  ext u v
  simp only [MixedGraph.underlyingGraph_adj, SimpleGraph.top_adj]
  constructor
  · rintro (he | ha | har)
    · exact he.ne
    · exact ha.ne
    · exact har.ne.symm
  · intro hne
    by_cases hg : (gridGraph n).Adj u v
    · rcases hg with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
      · exact Or.inr (Or.inl ⟨Or.inl ⟨h1, Or.inl h2⟩, by rw [h1]; omega⟩)
      · exact Or.inr (Or.inr ⟨Or.inl ⟨h1.symm, Or.inl h2⟩, by rw [h1]; omega⟩)
      · exact Or.inr (Or.inl ⟨Or.inr ⟨h1, Or.inl h2⟩, by rw [h1]; omega⟩)
      · exact Or.inr (Or.inr ⟨Or.inr ⟨h1.symm, Or.inl h2⟩, by rw [h1]; omega⟩)
    · left
      change (SimpleGraph.fromRel _).Adj u v
      rw [SimpleGraph.fromRel_adj]
      exact ⟨hne, Or.inl ⟨hne, hg⟩⟩

theorem arcSubgraph_underlying_gridCliqueMixedGraph (n : ℕ) :
    (gridCliqueMixedGraph n).arcSubgraph.underlyingGraph = gridGraph n := by
  ext u v
  simp only [MixedGraph.underlyingGraph_adj, MixedGraph.arcSubgraph_edge,
  MixedGraph.arcSubgraph_arc,
    false_or]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩)
    · exact h
    · exact (gridGraph n).adj_symm h
  · intro hg
    rcases hg with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
    · exact Or.inl ⟨Or.inl ⟨h1, Or.inl h2⟩, by rw [h1]; omega⟩
    · exact Or.inr ⟨Or.inl ⟨h1.symm, Or.inl h2⟩, by rw [h1]; omega⟩
    · exact Or.inl ⟨Or.inr ⟨h1, Or.inl h2⟩, by rw [h1]; omega⟩
    · exact Or.inr ⟨Or.inr ⟨h1.symm, Or.inl h2⟩, by rw [h1]; omega⟩

/-- Complete graphs have undirected clique-width at most `2`. -/
theorem cliqueWidth_top_le_two {V : Type*} [Finite V] :
    (⊤ : SimpleGraph V).cliqueWidth ≤ 2 := by
  let _ : Fintype V := Fintype.ofFinite V
  let n := Fintype.card V
  suffices ∀ m : ℕ, ∃ (e : SimpleGraph.CwExpr 2),
      Nonempty (e.graph ≃g (⊤ : SimpleGraph (Fin m))) ∧ ∀ x, e.label x = 0 by
    obtain ⟨e, ⟨iso⟩, _⟩ := this n
    let isoV : (⊤ : SimpleGraph (Fin n)) ≃g (⊤ : SimpleGraph V) :=
      { toEquiv := (Fintype.equivFin V).symm
        map_rel_iff' := by simp }
    exact SimpleGraph.cliqueWidth_le_iff.mpr ⟨e, ⟨iso.trans isoV⟩⟩
  intro m
  induction m with
  | zero =>
    refine ⟨.empty, ⟨{
      toEquiv :=
        { toFun := fun x : Empty ↦ x.elim
          invFun := fun i : Fin 0 ↦ Fin.elim0 i
          left_inv := fun x : Empty ↦ x.elim
          right_inv := fun i : Fin 0 ↦ Fin.elim0 i }
      map_rel_iff' := fun {x} ↦ x.elim }⟩, fun x : Empty ↦ x.elim⟩
  | succ m ih =>
    obtain ⟨e, ⟨iso⟩, hlbl⟩ := ih
    let e' : SimpleGraph.CwExpr 2 :=
      .relabel 1 0 (by decide) (.join 0 1 (by decide) (.union e (.vertex 1)))
    refine ⟨e', ⟨{
      toEquiv := (iso.toEquiv.sumCongr (Equiv.refl Unit)).trans
        { toFun := fun | .inl i => i.castSucc | .inr () => Fin.last m
          invFun := Fin.lastCases (.inr ()) (fun i ↦ .inl i)
          left_inv := fun | .inl _ => by simp | .inr () => by simp
          right_inv := fun i ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) i }
      map_rel_iff' := fun {x y} ↦ by
        have hlu_l : ∀ z, (e.union (.vertex 1)).label (.inl z) = 0 := fun z ↦ hlbl z
        have hlu_r : (e.union (.vertex 1)).label (.inr ()) = 1 := rfl
        have h01 : (0 : Fin 2) ≠ 1 := by decide
        rcases x with x | ⟨⟩ <;> rcases y with y | ⟨⟩
        · dsimp only [e']
          rw [SimpleGraph.CwExpr.graph_relabel, SimpleGraph.CwExpr.graph_join_adj,
            SimpleGraph.CwExpr.graph_union, SimpleGraph.sum_adj, hlu_l x, hlu_l y]
          simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Equiv.coe_fn_mk,
            SimpleGraph.top_adj, ne_eq, Fin.castSucc_inj, RelIso.coe_fn_toEquiv, h01, and_false,
            false_and, or_false]
          exact iso.map_rel_iff (a := x) (b := y)
        · dsimp only [e']
          rw [SimpleGraph.CwExpr.graph_relabel, SimpleGraph.CwExpr.graph_join_adj,
            SimpleGraph.CwExpr.graph_union, SimpleGraph.sum_adj, hlu_l x, hlu_r]
          simp [Fin.castSucc_ne_last]
        · dsimp only [e']
          rw [SimpleGraph.CwExpr.graph_relabel, SimpleGraph.CwExpr.graph_join_adj,
            SimpleGraph.CwExpr.graph_union, SimpleGraph.sum_adj, hlu_l y, hlu_r]
          simp [(Fin.castSucc_ne_last _).symm]
        · simp [e', SimpleGraph.CwExpr.graph_relabel] }⟩, fun x ↦ by
        have hlu_l : ∀ z, (e.union (.vertex 1)).label (.inl z) = 0 := fun z ↦ hlbl z
        have hlu_r : (e.union (.vertex 1)).label (.inr ()) = 1 := rfl
        rcases x with x | ⟨⟩
        · dsimp only [e']
          rw [SimpleGraph.CwExpr.label_relabel, SimpleGraph.CwExpr.label_join, hlu_l x]
          decide
        · dsimp only [e']
          rw [SimpleGraph.CwExpr.label_relabel, SimpleGraph.CwExpr.label_join, hlu_r]
          decide⟩

/-- **Proposition 1 (`\label{prop:cwm-cwu}`, `paper.tex:506–509`)**: for any finite mixed graph `G`,
`cw(G) ≤ mcw(G)`, and `mcw` strictly bounds `cw` (`cw` does not bound `mcw`). -/
theorem prop_cwm_cwu :
    (∀ {V : Type*} [Finite V] (G : MixedGraph V), G.cliqueWidth ≤ G.mixedCliqueWidth) ∧
      ParamStrictBounds mcwParam cwParam := by
  refine ⟨fun G ↦ cliqueWidth_le_mixedCliqueWidth G,
    ⟨id, Computable.id, fun G _ ↦ cliqueWidth_le_mixedCliqueWidth G⟩, ?_⟩
  refine not_paramBounds_of_family (B := 2) fun ℓ ↦ ?_
  let m := max ℓ 1
  refine ⟨Fin (6 * m) × Fin (6 * m), inferInstance, gridCliqueMixedGraph (6 * m),
    isAcyclic_gridCliqueMixedGraph (6 * m), ?_, ?_⟩
  · change (gridCliqueMixedGraph (6 * m)).underlyingGraph.cliqueWidth ≤ 2
    rw [underlyingGraph_gridCliqueMixedGraph]
    exact cliqueWidth_top_le_two
  · change ℓ ≤ (gridCliqueMixedGraph (6 * m)).mixedCliqueWidth
    calc ℓ ≤ m := le_max_left ℓ 1
      _ ≤ (gridGraph (6 * m)).cliqueWidth := le_cliqueWidth_gridGraph m (le_max_right ℓ 1)
      _ = (gridCliqueMixedGraph (6 * m)).arcSubgraph.cliqueWidth := by
          rw [MixedGraph.cliqueWidth_eq_underlying, arcSubgraph_underlying_gridCliqueMixedGraph]
      _ ≤ (gridCliqueMixedGraph (6 * m)).arcSubgraph.mixedCliqueWidth :=
          cliqueWidth_le_mixedCliqueWidth _
      _ ≤ (gridCliqueMixedGraph (6 * m)).mixedCliqueWidth :=
          mixedCliqueWidth_arcSubgraph_le _


/-- Involution swapping the lower and upper halves of `Fin (2 * k)`. -/
@[expose] def swapHalves (k : ℕ) (i : Fin (2 * k)) : Fin (2 * k) :=
  if h : i.1 < k then ⟨k + i.1, by omega⟩ else ⟨i.1 - k, by omega⟩

theorem swapHalves_involutive (k : ℕ) : Involutive (swapHalves k) := by
  intro i
  unfold swapHalves
  by_cases h : i.1 < k
  · have h2 : ¬ k + i.1 < k := by omega
    simp only [h, ↓reduceDIte, h2]
    ext; dsimp; omega
  · have h2 : i.1 - k < k := by omega
    simp only [h, ↓reduceDIte, h2]
    ext; dsimp; omega

theorem swapHalves_injective (k : ℕ) : Injective (swapHalves k) :=
  (swapHalves_involutive k).injective

theorem swapHalves_of_lt {k : ℕ} (a : Fin k) :
    swapHalves k ⟨a.1, by omega⟩ = ⟨k + a.1, by omega⟩ := by
  simp only [swapHalves, a.2, ↓reduceDIte]

/-- Iteratively adds undirected edges between each distinct label pair in `L`. -/
@[expose] def addMixedEdgesCw {k : ℕ} : List {p : Fin k × Fin k // p.1 ≠ p.2} →
    MixedCwExpr k → MixedCwExpr k
  | [], e => e
  | ⟨(s, d), hne⟩ :: rest, e => addMixedEdgesCw rest (.edge s d hne e)

/-- Canonical vertex equivalence between `addMixedEdgesCw L e` and `e`. -/
@[expose] def addMixedEdgesCwEquiv {k : ℕ} :
    (L : List {p : Fin k × Fin k // p.1 ≠ p.2}) → (e : MixedCwExpr k) →
      (addMixedEdgesCw L e).Vertex ≃ e.Vertex
  | [], _ => Equiv.refl _
  | ⟨(s, d), hne⟩ :: rest, e => addMixedEdgesCwEquiv rest (.edge s d hne e)

theorem addMixedEdgesCw_spec {k : ℕ} :
    ∀ (L : List {p : Fin k × Fin k // p.1 ≠ p.2}) (e : MixedCwExpr k),
      (∀ x, (addMixedEdgesCw L e).label x = e.label (addMixedEdgesCwEquiv L e x)) ∧
      (∀ x y, (addMixedEdgesCw L e).edgeRel x y ↔
        e.edgeRel (addMixedEdgesCwEquiv L e x) (addMixedEdgesCwEquiv L e y) ∨
          ∃ p ∈ L,
            (e.label (addMixedEdgesCwEquiv L e x) = p.1.1 ∧
              e.label (addMixedEdgesCwEquiv L e y) = p.1.2) ∨
            (e.label (addMixedEdgesCwEquiv L e x) = p.1.2 ∧
              e.label (addMixedEdgesCwEquiv L e y) = p.1.1)) ∧
      (∀ x y, (addMixedEdgesCw L e).arcRel x y ↔
        e.arcRel (addMixedEdgesCwEquiv L e x) (addMixedEdgesCwEquiv L e y))
  | [], _ => ⟨fun _ ↦ rfl, fun _ _ ↦ by simp [addMixedEdgesCw]; rfl, fun _ _ ↦ Iff.rfl⟩
  | ⟨(s, d), hne⟩ :: rest, e => by
      obtain ⟨hl, he, ha⟩ := addMixedEdgesCw_spec rest (.edge s d hne e)
      refine ⟨hl, fun x y ↦ ?_, ha⟩
      change (addMixedEdgesCw rest (.edge s d hne e)).edgeRel x y ↔ _
      rw [he x y]
      dsimp only [addMixedEdgesCwEquiv]
      simp only [MixedCwExpr.edgeRel_edge, MixedCwExpr.label_edge, List.mem_cons, exists_eq_or_imp]
      exact or_assoc

/-- Iteratively adds directed arcs between each distinct label pair in `L`. -/
@[expose] def addMixedArcsCw {k : ℕ} : List {p : Fin k × Fin k // p.1 ≠ p.2} →
    MixedCwExpr k → MixedCwExpr k
  | [], e => e
  | ⟨(s, d), hne⟩ :: rest, e => addMixedArcsCw rest (.arc s d hne e)

/-- Canonical vertex equivalence between `addMixedArcsCw L e` and `e`. -/
@[expose] def addMixedArcsCwEquiv {k : ℕ} :
    (L : List {p : Fin k × Fin k // p.1 ≠ p.2}) → (e : MixedCwExpr k) →
      (addMixedArcsCw L e).Vertex ≃ e.Vertex
  | [], _ => Equiv.refl _
  | ⟨(s, d), hne⟩ :: rest, e => addMixedArcsCwEquiv rest (.arc s d hne e)

theorem addMixedArcsCw_spec {k : ℕ} :
    ∀ (L : List {p : Fin k × Fin k // p.1 ≠ p.2}) (e : MixedCwExpr k),
      (∀ x, (addMixedArcsCw L e).label x = e.label (addMixedArcsCwEquiv L e x)) ∧
      (∀ x y, (addMixedArcsCw L e).edgeRel x y ↔
        e.edgeRel (addMixedArcsCwEquiv L e x) (addMixedArcsCwEquiv L e y)) ∧
      (∀ x y, (addMixedArcsCw L e).arcRel x y ↔
        e.arcRel (addMixedArcsCwEquiv L e x) (addMixedArcsCwEquiv L e y) ∨
          ∃ p ∈ L, e.label (addMixedArcsCwEquiv L e x) = p.1.1 ∧
            e.label (addMixedArcsCwEquiv L e y) = p.1.2)
  | [], _ => ⟨fun _ ↦ rfl, fun _ _ ↦ Iff.rfl, fun _ _ ↦ by simp [addMixedArcsCw]; rfl⟩
  | ⟨(s, d), hne⟩ :: rest, e => by
      obtain ⟨hl, he, ha⟩ := addMixedArcsCw_spec rest (.arc s d hne e)
      refine ⟨hl, he, fun x y ↦ ?_⟩
      change (addMixedArcsCw rest (.arc s d hne e)).arcRel x y ↔ _
      rw [ha x y]
      dsimp only [addMixedArcsCwEquiv]
      simp only [MixedCwExpr.arcRel_arc, MixedCwExpr.label_arc, List.mem_cons, exists_eq_or_imp]
      exact or_assoc

/-- Relabels upper-half labels `k + a` back to `a` for every `a ∈ L`. -/
@[expose] def relabelUpperToLowerMixed {k : ℕ} :
    List (Fin k) → MixedCwExpr (2 * k) → MixedCwExpr (2 * k)
  | [], e => e
  | a :: rest, e =>
      .relabel ⟨k + a.1, by omega⟩ ⟨a.1, by omega⟩ (relabelUpperToLowerMixed rest e)

/-- Canonical vertex equivalence between `relabelUpperToLowerMixed L e` and `e`. -/
@[expose] def relabelUpperToLowerMixedEquiv {k : ℕ} :
    (L : List (Fin k)) → (e : MixedCwExpr (2 * k)) → (relabelUpperToLowerMixed L e).Vertex ≃
    e.Vertex
  | [], _ => Equiv.refl _
  | _ :: rest, e => relabelUpperToLowerMixedEquiv rest e

theorem relabelUpperToLowerMixed_spec {k : ℕ} :
    ∀ (L : List (Fin k)) (e : MixedCwExpr (2 * k)),
      (∀ x, (relabelUpperToLowerMixed L e).label x =
        if h : ∃ a ∈ L, (e.label (relabelUpperToLowerMixedEquiv L e x)).1 = k + a.1
        then ⟨(e.label (relabelUpperToLowerMixedEquiv L e x)).1 - k, by
          obtain ⟨a, _, ha⟩ := h; omega⟩
        else e.label (relabelUpperToLowerMixedEquiv L e x)) ∧
      (∀ x y, (relabelUpperToLowerMixed L e).edgeRel x y ↔
        e.edgeRel (relabelUpperToLowerMixedEquiv L e x) (relabelUpperToLowerMixedEquiv L e y)) ∧
      (∀ x y, (relabelUpperToLowerMixed L e).arcRel x y ↔
        e.arcRel (relabelUpperToLowerMixedEquiv L e x) (relabelUpperToLowerMixedEquiv L e y))
  | [], _ => ⟨fun _ ↦ by
      simp only [relabelUpperToLowerMixed, relabelUpperToLowerMixedEquiv, List.not_mem_nil,
        false_and, exists_false, ↓reduceDIte]
      rfl,
      fun _ _ ↦ Iff.rfl, fun _ _ ↦ Iff.rfl⟩
  | a :: rest, e => by
      obtain ⟨hl, he, ha⟩ := relabelUpperToLowerMixed_spec rest e
      refine ⟨fun x ↦ ?_, he, ha⟩
      change (relabelUpperToLowerMixed rest e).Vertex at x
      change (if (relabelUpperToLowerMixed rest e).label x = ⟨k + a.1, _⟩ then _ else _) =
        if h : ∃ b ∈ a :: rest, (e.label (relabelUpperToLowerMixedEquiv rest e x)).1 = k + b.1
        then ⟨(e.label (relabelUpperToLowerMixedEquiv rest e x)).1 - k, by
          obtain ⟨b, _, hb⟩ := h; omega⟩
        else e.label (relabelUpperToLowerMixedEquiv rest e x)
      rw [hl x]
      by_cases hrest : ∃ b ∈ rest, (e.label (relabelUpperToLowerMixedEquiv rest e x)).1 = k + b.1
      · have hne : (⟨(e.label (relabelUpperToLowerMixedEquiv rest e x)).1 - k,
            by obtain ⟨b, _, hb⟩ := hrest; omega⟩ : Fin (2 * k)) ≠
            ⟨k + a.1, by omega⟩ := fun h ↦ by
          obtain ⟨b, _, hb⟩ := hrest
          have := congrArg Fin.val h; dsimp at this; omega
        have hall : ∃ b ∈ a :: rest,
            (e.label (relabelUpperToLowerMixedEquiv rest e x)).1 = k + b.1 :=
          let ⟨b, hb1, hb2⟩ := hrest; ⟨b, List.mem_cons_of_mem _ hb1, hb2⟩
        simp only [hrest, ↓reduceDIte, hne, ↓reduceIte, hall]
      · simp only [hrest, ↓reduceDIte]
        by_cases ha_eq : e.label (relabelUpperToLowerMixedEquiv rest e x) = ⟨k + a.1, by omega⟩
        · simp only [ha_eq, ↓reduceIte]
          have hmem : ∃ b ∈ a :: rest, k + a.1 = k + b.1 := ⟨a, List.mem_cons_self, rfl⟩
          simp only [hmem, ↓reduceDIte]
          ext; dsimp; omega
        · have hall : ¬ ∃ b ∈ a :: rest,
              (e.label (relabelUpperToLowerMixedEquiv rest e x)).1 = k + b.1 := by
            rintro ⟨b, hb, hlb⟩
            rcases List.mem_cons.mp hb with rfl | hb'
            · exact ha_eq (Fin.ext hlb)
            · exact hrest ⟨b, hb', hlb⟩
          simp only [ha_eq, ↓reduceIte, hall, ↓reduceDIte]

/-! ### 4. Claim 10 (`claim:cwm-dir-comp-graph`) and Proposition 6 (`prop:ndm-cwm`) -/

/-- An *acyclic tournament* mixed graph has no undirected edges, is acyclic, and has an arc
between every pair of distinct vertices (`paper.tex:636–642`). -/
@[expose]
def IsAcyclicTournament {V : Type*} (G : MixedGraph V) : Prop :=
  G.IsAcyclic ∧ (∀ u v, ¬ G.Edge u v) ∧ (∀ u v, u ≠ v → G.Arc u v ∨ G.Arc v u)

universe u

/-- **Claim 10 (`\label{claim:cwm-dir-comp-graph}`, `paper.tex:639–642, 1210–1217`)**: every finite
acyclic tournament has mixed clique-width at most `2`. -/
theorem claim_cwm_dir_comp_graph {V : Type u} [Finite V] {G : MixedGraph V}
    (hT : IsAcyclicTournament G) : G.mixedCliqueWidth ≤ 2 := by
  classical
  suffices ∀ (n : ℕ) (W : Type u) [Finite W] (H : MixedGraph W),
      Nat.card W = n → IsAcyclicTournament H →
      ∃ (e : MixedCwExpr 2) (eqv : e.Vertex ≃ W),
        (∀ x, e.label x = 0) ∧
        (∀ x y, ¬ e.edgeRel x y) ∧
        (∀ x y, e.arcRel x y ↔ H.Arc (eqv x) (eqv y)) by
    obtain ⟨e, eqv, _, he, ha⟩ := this (Nat.card V) V G rfl hT
    exact MixedGraph.mixedCliqueWidth_le_iff.mpr
      ⟨e, eqv, fun x y ↦ ⟨fun h ↦ (he x y h).elim, fun h ↦ (hT.2.1 _ _ h).elim⟩, ha⟩
  intro n
  induction n with
  | zero =>
    intro W _ H hcard _
    have _ : IsEmpty W := Nat.card_eq_zero.mp hcard |>.resolve_right (not_infinite_iff_finite.mpr
    ‹_›)
    exact ⟨.empty,
      { toFun := fun x : Empty ↦ x.elim
        invFun := isEmptyElim
        left_inv := fun x : Empty ↦ x.elim
        right_inv := isEmptyElim },
      fun x : Empty ↦ x.elim, fun x : Empty ↦ x.elim, fun x : Empty ↦ x.elim⟩
  | succ n ih =>
    intro W _ H hcard hHT
    let _ : Fintype W := Fintype.ofFinite W
    have hne : (Finset.univ : Finset W).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have h0 : Nat.card W = 0 := by rw [Nat.card_eq_fintype_card, ← Finset.card_univ, hempty]; rfl
      omega
    -- Pick a sink `s` maximizing `H.inrank`:
    obtain ⟨s, _, hs_max⟩ := Finset.univ.exists_max_image H.inrank hne
    have hs_sink : ∀ u : W, ¬ H.Arc s u := fun u harc ↦ by
      have hlt := hHT.1.inrank_lt_of_arc harc
      have hle := hs_max u (Finset.mem_univ u)
      omega
    have hin_s : ∀ u : W, u ≠ s → H.Arc u s := fun u hne_u ↦
      (hHT.2.2 u s hne_u).resolve_right (hs_sink u)
    let S : Set W := {s}ᶜ
    have hcardS : Nat.card S = n := by
      have h1 : Nat.card S + 1 = Nat.card W := by
        let _ : Fintype S := Fintype.ofFinite S
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        have hS : Fintype.card S = (Finset.univ.erase s).card := by
          rw [Fintype.card_subtype]
          congr 1
          ext x
          simp [S]
        rw [hS, Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ]
        have hpos : 0 < Fintype.card W := by rw [← Nat.card_eq_fintype_card]; omega
        omega
      omega
    have hTS : IsAcyclicTournament (H.induce S) :=
      ⟨hHT.1.induce S, fun u v ↦ hHT.2.1 u.1 v.1,
        fun u v hne_uv ↦ hHT.2.2 u.1 v.1 (Subtype.coe_ne_coe.mpr hne_uv)⟩
    obtain ⟨e₀, eqv₀, hl₀, he₀, ha₀⟩ := ih S (H.induce S) hcardS hTS
    let e' : MixedCwExpr 2 := .relabel 1 0 (.arc 0 1 (by decide) (.union e₀ (.vertex 1)))
    let eqv' : (e₀.Vertex ⊕ Unit) ≃ W :=
      { toFun := fun | .inl x => (eqv₀ x).1 | .inr () => s
        invFun := fun w ↦ if hw : w = s then .inr () else .inl (eqv₀.symm ⟨w, hw⟩)
        left_inv := fun
          | .inl x => by
              have hne_s : (eqv₀ x).1 ≠ s := (eqv₀ x).2
              have hsub : (⟨(eqv₀ x).1, hne_s⟩ : S) = eqv₀ x := Subtype.ext rfl
              simp only [hne_s, ↓reduceDIte, hsub, Equiv.symm_apply_apply]
          | .inr () => by simp
        right_inv := fun w ↦ by
          by_cases hw : w = s
          · simp [hw]
          · simp [hw] }
    have hlu_l : ∀ z : e₀.Vertex, (e₀.union (.vertex 1)).label (.inl z) = 0 := hl₀
    have hlu_r : (e₀.union (.vertex 1)).label (.inr ()) = 1 := rfl
    have heu_lr : ∀ z : e₀.Vertex, ¬ (e₀.union (.vertex 1)).edgeRel (.inl z) (.inr ()) :=
      fun _ ↦ id
    have heu_rl : ∀ z : e₀.Vertex, ¬ (e₀.union (.vertex 1)).edgeRel (.inr ()) (.inl z) :=
      fun _ ↦ id
    have heu_rr : ¬ (e₀.union (.vertex 1)).edgeRel (.inr ()) (.inr ()) := id
    have hau_ll : ∀ x y : e₀.Vertex,
        (e₀.union (.vertex 1)).arcRel (.inl x) (.inl y) ↔ (H.induce S).Arc (eqv₀ x) (eqv₀ y) := ha₀
    have hau_lr : ∀ z : e₀.Vertex, ¬ (e₀.union (.vertex 1)).arcRel (.inl z) (.inr ()) :=
      fun _ ↦ id
    have hau_rl : ∀ z : e₀.Vertex, ¬ (e₀.union (.vertex 1)).arcRel (.inr ()) (.inl z) :=
      fun _ ↦ id
    have hau_rr : ¬ (e₀.union (.vertex 1)).arcRel (.inr ()) (.inr ()) := id
    refine ⟨e', eqv', fun x ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
    · rcases x with x | ⟨⟩
      · simp [e', hlu_l x]
      · simp [e', hlu_r]
    · rcases x with x | ⟨⟩ <;> rcases y with y | ⟨⟩
      · exact he₀ x y
      · simp [e', heu_lr x]
      · simp [e', heu_rl y]
      · simp [e', heu_rr]
    · rcases x with x | ⟨⟩ <;> rcases y with y | ⟨⟩
      · simp [e', eqv', MixedCwExpr.arcRel_arc, hlu_l x, hlu_l y, hau_ll x y]
      · simp [e', eqv', MixedCwExpr.arcRel_arc, hlu_l x, hlu_r, hau_lr x, hin_s _ (eqv₀ x).2]
      · simp [e', eqv', MixedCwExpr.arcRel_arc, hlu_l y, hlu_r, hau_rl y, hs_sink _]
      · simp [e', eqv', MixedCwExpr.arcRel_arc, hlu_r, hau_rr]

/-- Builds a mixed `(w + 1)`-expression for a clique or independent set of size `m`, with all
final labels equal to `i.castSucc` (`paper.tex:1190–1192`). -/
private def buildClassExpr (w : ℕ) (i : Fin w) (isClique : Bool) : ℕ → MixedCwExpr (w + 1)
  | 0 => .empty
  | m + 1 =>
      match isClique with
      | true =>
        .relabel (Fin.last w) i.castSucc
          (.edge i.castSucc (Fin.last w) (Fin.castSucc_ne_last i)
            (.union (buildClassExpr w i true m) (.vertex (Fin.last w))))
      | false =>
        .union (buildClassExpr w i false m) (.vertex i.castSucc)

private def buildClassExprEquiv (w : ℕ) (i : Fin w) (isClique : Bool) :
    (m : ℕ) → (buildClassExpr w i isClique m).Vertex ≃ Fin m
  | 0 =>
      { toFun := fun x : Empty ↦ x.elim
        invFun := fun j : Fin 0 ↦ Fin.elim0 j
        left_inv := fun x : Empty ↦ x.elim
        right_inv := fun j : Fin 0 ↦ Fin.elim0 j }
  | m + 1 =>
      match isClique with
      | true =>
          ((buildClassExprEquiv w i true m).sumCongr (Equiv.refl Unit)).trans
            { toFun := fun | .inl j => j.castSucc | .inr () => Fin.last m
              invFun := Fin.lastCases (.inr ()) (fun j ↦ .inl j)
              left_inv := fun | .inl _ => by simp | .inr () => by simp
              right_inv := fun j ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) j }
      | false =>
          ((buildClassExprEquiv w i false m).sumCongr (Equiv.refl Unit)).trans
            { toFun := fun | .inl j => j.castSucc | .inr () => Fin.last m
              invFun := Fin.lastCases (.inr ()) (fun j ↦ .inl j)
              left_inv := fun | .inl _ => by simp | .inr () => by simp
              right_inv := fun j ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) j }

private theorem buildClassExpr_spec (w : ℕ) (i : Fin w) (isClique : Bool) :
    ∀ (m : ℕ),
      (∀ x, (buildClassExpr w i isClique m).label x = i.castSucc) ∧
      (∀ x y, (buildClassExpr w i isClique m).edgeRel x y ↔ (isClique = true ∧ x ≠ y)) ∧
      (∀ x y, ¬ (buildClassExpr w i isClique m).arcRel x y)
  | 0 => ⟨fun x ↦ x.elim, fun x _ ↦ x.elim, fun x _ ↦ x.elim⟩
  | m + 1 => by
      cases isClique with
      | false =>
          obtain ⟨hl, he, ha⟩ := buildClassExpr_spec w i false m
          refine ⟨fun | .inl x => hl x | .inr () => rfl,
            fun | .inl x, .inl y => (he x y).trans (by simp)
                | .inl _, .inr _ => by change False ↔ _; simp
                | .inr _, .inl _ => by change False ↔ _; simp
                | .inr _, .inr _ => by change False ↔ _; simp,
            fun | .inl x, .inl y => ha x y
                | .inl _, .inr _ => id | .inr _, .inl _ => id | .inr _, .inr _ => id⟩
      | true =>
          obtain ⟨hl, he, ha⟩ := buildClassExpr_spec w i true m
          have hlu_l : ∀ z,
              ((buildClassExpr w i true m).union (.vertex (Fin.last w))).label (.inl z) =
                i.castSucc := hl
          have hlu_r :
              ((buildClassExpr w i true m).union (.vertex (Fin.last w))).label (.inr ()) =
                Fin.last w := rfl
          have heu_ll : ∀ x y,
              ((buildClassExpr w i true m).union (.vertex (Fin.last w))).edgeRel (.inl x) (.inl y) ↔
                true = true ∧ x ≠ y := he
          have heu_lr : ∀ x,
              ¬ ((buildClassExpr w i true m).union (.vertex (Fin.last w))).edgeRel
                  (.inl x) (.inr ()) := fun _ ↦ id
          have heu_rl : ∀ y,
              ¬ ((buildClassExpr w i true m).union (.vertex (Fin.last w))).edgeRel
                  (.inr ()) (.inl y) := fun _ ↦ id
          have heu_rr :
              ¬ ((buildClassExpr w i true m).union (.vertex (Fin.last w))).edgeRel
                  (.inr ()) (.inr ()) := id
          refine ⟨(fun
              | .inl x => by simp [buildClassExpr, hlu_l x, Fin.castSucc_ne_last]
              | .inr () => by simp [buildClassExpr, hlu_r]),
            (fun
              | .inl x, .inl y => by
                  simp [buildClassExpr, MixedCwExpr.edgeRel_edge, heu_ll x y, hlu_l x, hlu_l y,
                    Fin.castSucc_ne_last]
              | .inl x, .inr () => by
                  simp [buildClassExpr, MixedCwExpr.edgeRel_edge, heu_lr x, hlu_l x, hlu_r]
              | .inr (), .inl y => by
                  simp [buildClassExpr, MixedCwExpr.edgeRel_edge, heu_rl y, hlu_l y, hlu_r]
              | .inr (), .inr () => by
                  simp [buildClassExpr, MixedCwExpr.edgeRel_edge, heu_rr, hlu_r,
                    (Fin.castSucc_ne_last i).symm]),
            (fun
              | .inl x, .inl y => ha x y
              | .inl _, .inr _ => id
              | .inr _, .inl _ => id
              | .inr _, .inr _ => id)⟩

/-- `mcw(G) ≤ mnd(G) + 1` for every finite mixed graph `G` (`paper.tex:599, 1189–1193`). -/
theorem mixedCliqueWidth_le_mixedNeighborhoodDiversity_add_one {V : Type*} [Finite V]
    (G : MixedGraph V) : G.mixedCliqueWidth ≤ G.mixedNeighborhoodDiversity + 1 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let w := G.mixedNeighborhoodDiversity
  have _ : Fintype (Quotient G.mixedTypeSetoid) := Fintype.ofFinite _
  let eqQ : Quotient G.mixedTypeSetoid ≃ Fin w := Finite.equivFin _
  let cls (v : V) : Fin w := eqQ (Quotient.mk G.mixedTypeSetoid v)
  have hcls_same : ∀ {u v : V}, cls u = cls v ↔ G.SameMixedType u v := fun {u v} ↦ by
    simp only [cls, eqQ.apply_eq_iff_eq, Quotient.eq]
    rfl
  let fiber (i : Fin w) : Set V := {v : V | cls v = i}
  have hfiber_same : ∀ (i : Fin w) {u v : V}, u ∈ fiber i → v ∈ fiber i → G.SameMixedType u v :=
    fun i {_ _} hu hv ↦ hcls_same.mp (hu.trans hv.symm)
  let isCliqueClass (i : Fin w) : Bool := decide (G.edgeGraph.IsClique (fiber i))
  have hfiber_edge : ∀ (i : Fin w) {u v : V}, u ∈ fiber i → v ∈ fiber i →
      (G.Edge u v ↔ isCliqueClass i = true ∧ u ≠ v) := by
    intro i u v hu hv
    have hcl_or_ind := (G.lem_ndm_equiv_relation.2 (fiber i) fun {a b} ha hb ↦
      hfiber_same i ha hb).2
    have hno_arc := (G.lem_ndm_equiv_relation.2 (fiber i) fun {a b} ha hb ↦
      hfiber_same i ha hb).1
    by_cases hcl : G.edgeGraph.IsClique (fiber i)
    · simp only [isCliqueClass, hcl, decide_true, true_and]
      exact ⟨fun h ↦ h.ne, fun hne ↦ hcl hu hv hne⟩
    · simp only [isCliqueClass, hcl, decide_false, Bool.false_eq_true, false_and, iff_false]
      rcases hcl_or_ind with hUcl | hUind
      · exfalso; apply hcl; intro a ha b hb hne
        rcases hUcl ha hb hne with he | ha1 | ha2
        · exact he
        · exact (hno_arc ha hb ha1).elim
        · exact (hno_arc hb ha ha2).elim
      · intro he
        exact hUind hu hv he.ne (Or.inl he)
  -- Assemble the disjoint union of class expressions for `i < m` (`m ≤ w`):
  have hbuild : ∀ (m : ℕ) (hm : m ≤ w),
      ∃ (e : MixedCwExpr (w + 1)) (eqv : e.Vertex ≃ {v : V // (cls v).1 < m}),
        (∀ x, e.label x = (cls (eqv x).1).castSucc) ∧
        (∀ x y, e.edgeRel x y ↔ cls (eqv x).1 = cls (eqv y).1 ∧ G.Edge (eqv x).1 (eqv y).1) ∧
        (∀ x y, ¬ e.arcRel x y) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨.empty,
        { toFun := fun x : Empty ↦ x.elim
          invFun := fun v ↦ (Nat.not_lt_zero _ v.2).elim
          left_inv := fun x : Empty ↦ x.elim
          right_inv := fun v ↦ (Nat.not_lt_zero _ v.2).elim },
        fun x : Empty ↦ x.elim, fun x : Empty ↦ x.elim, fun x : Empty ↦ x.elim⟩
    | succ m ihm =>
      intro hm
      obtain ⟨e₀, eqv₀, hl₀, he₀, ha₀⟩ := ihm (Nat.le_of_succ_le hm)
      let i : Fin w := ⟨m, hm⟩
      let _ : Fintype (fiber i) := Fintype.ofFinite _
      let k_i := Fintype.card (fiber i)
      let e_i := buildClassExpr w i (isCliqueClass i) k_i
      let eqv_i : e_i.Vertex ≃ fiber i :=
        (buildClassExprEquiv w i (isCliqueClass i) k_i).trans (Fintype.equivFin (fiber i)).symm
      obtain ⟨hl_i, he_i, ha_i⟩ := buildClassExpr_spec w i (isCliqueClass i) k_i
      let eqv : (e₀.Vertex ⊕ e_i.Vertex) ≃ {v : V // (cls v).1 < m + 1} :=
        { toFun := fun
            | .inl x => ⟨(eqv₀ x).1, Nat.lt_succ_of_lt (eqv₀ x).2⟩
            | .inr y => ⟨(eqv_i y).1, by
                have hmem : cls (eqv_i y).1 = i := (eqv_i y).2
                rw [hmem]; exact Nat.lt_succ_self m⟩
          invFun := fun ⟨v, hv⟩ ↦
            if hlt : (cls v).1 < m then .inl (eqv₀.symm ⟨v, hlt⟩)
            else .inr (eqv_i.symm ⟨v, Fin.ext (by have := hv; dsimp [i]; omega)⟩)
          left_inv := fun
            | .inl x => by simp [(eqv₀ x).2]
            | .inr y => by
                have hmem : cls (eqv_i y).1 = i := (eqv_i y).2
                have hnot : ¬ (cls (eqv_i y).1).1 < m := by rw [hmem]; exact Nat.lt_irrefl m
                simp [hnot]
          right_inv := fun ⟨v, hv⟩ ↦ by
            by_cases hlt : (cls v).1 < m
            · simp [hlt]
            · simp [hlt] }
      refine ⟨.union e₀ e_i, eqv, fun x ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
      · rcases x with x | y
        · exact hl₀ x
        · have hmem : cls (eqv_i y).1 = i := (eqv_i y).2
          simpa [eqv, hmem] using hl_i y
      · rcases x with x | x <;> rcases y with y | y
        · exact he₀ x y
        · have hx : (cls (eqv₀ x).1).1 < m := (eqv₀ x).2
          have hy : cls (eqv_i y).1 = i := (eqv_i y).2
          have hne : cls (eqv₀ x).1 ≠ cls (eqv_i y).1 := fun h ↦ by
            have := congrArg Fin.val (h.trans hy); dsimp [i] at this; omega
          simp [eqv, hne]
        · have hx : cls (eqv_i x).1 = i := (eqv_i x).2
          have hy : (cls (eqv₀ y).1).1 < m := (eqv₀ y).2
          have hne : cls (eqv_i x).1 ≠ cls (eqv₀ y).1 := fun h ↦ by
            have := congrArg Fin.val (hx.symm.trans h); dsimp [i] at this; omega
          simp [eqv, hne]
        · have hx : cls (eqv_i x).1 = i := (eqv_i x).2
          have hy : cls (eqv_i y).1 = i := (eqv_i y).2
          simp only [MixedCwExpr.edgeRel_union_inr_inr, eqv, Equiv.coe_fn_mk, hx, hy, true_and]
          rw [he_i x y, hfiber_edge i hx hy]
          exact and_congr_right fun _ ↦
            ⟨fun h heq ↦ h (eqv_i.injective (Subtype.ext heq)),
             fun h heq ↦ h (congrArg (fun z : e_i.Vertex ↦ (eqv_i z).1) heq)⟩
      · rcases x with x | x <;> rcases y with y | y
        · exact ha₀ x y
        · exact id
        · exact id
        · exact ha_i x y
  obtain ⟨e₀, eqv₀, hl₀, he₀, ha₀⟩ := hbuild w le_rfl
  let eqvV : e₀.Vertex ≃ V := eqv₀.trans
    { toFun := Subtype.val
      invFun := fun v ↦ ⟨v, (cls v).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  -- Add cross-class edges and arcs between distinct classes `i ≠ j`:
  let crossEdges : List {p : Fin (w + 1) × Fin (w + 1) // p.1 ≠ p.2} :=
    (List.finRange w).flatMap fun i ↦
      (List.finRange w).filterMap fun j ↦
        if h : i ≠ j ∧ ∃ u ∈ fiber i, ∃ v ∈ fiber j, G.Edge u v then
          some ⟨(i.castSucc, j.castSucc), fun heq ↦ h.1 (Fin.castSucc_inj.mp heq)⟩
        else none
  let crossArcs : List {p : Fin (w + 1) × Fin (w + 1) // p.1 ≠ p.2} :=
    (List.finRange w).flatMap fun i ↦
      (List.finRange w).filterMap fun j ↦
        if h : i ≠ j ∧ ∃ u ∈ fiber i, ∃ v ∈ fiber j, G.Arc u v then
          some ⟨(i.castSucc, j.castSucc), fun heq ↦ h.1 (Fin.castSucc_inj.mp heq)⟩
        else none
  have hcross_edge_uniform : ∀ {i j : Fin w}, i ≠ j → ∀ {u u' v v' : V},
      u ∈ fiber i → u' ∈ fiber i → v ∈ fiber j → v' ∈ fiber j →
      (G.Edge u v ↔ G.Edge u' v') := by
    intro i j hij u u' v v' hu hu' hv hv'
    have huv : u ≠ v := fun h ↦ hij (hu.symm.trans (h ▸ hv))
    have hu'v : u' ≠ v := fun h ↦ hij (hu'.symm.trans (h ▸ hv))
    have hu'v' : u' ≠ v' := fun h ↦ hij (hu'.symm.trans (h ▸ hv'))
    have h1 : G.Edge u v ↔ G.Edge u' v := by
      have hsame := Set.ext_iff.mp (hfiber_same i hu hu').1 v
      simpa [Set.mem_sdiff, Set.mem_singleton_iff, MixedGraph.mem_undirNeigh_iff,
        huv.symm, hu'v.symm] using hsame
    have h2 : G.Edge u' v ↔ G.Edge u' v' := by
      have hsame := Set.ext_iff.mp (hfiber_same j hv hv').1 u'
      have hsym1 : G.Edge u' v ↔ G.Edge v u' := ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
      have hsym2 : G.Edge u' v' ↔ G.Edge v' u' := ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
      rw [hsym1, hsym2]
      simpa [Set.mem_sdiff, Set.mem_singleton_iff, MixedGraph.mem_undirNeigh_iff,
        hu'v, hu'v'] using hsame
    exact h1.trans h2
  have hcross_arc_uniform : ∀ {i j : Fin w}, ∀ {u u' v v' : V},
      u ∈ fiber i → u' ∈ fiber i → v ∈ fiber j → v' ∈ fiber j →
      (G.Arc u v ↔ G.Arc u' v') := by
    intro i j u u' v v' hu hu' hv hv'
    have h1 : G.Arc u v ↔ G.Arc u' v := by
      simpa [MixedGraph.mem_outNeigh_iff] using Set.ext_iff.mp (hfiber_same i hu hu').2.2 v
    have h2 : G.Arc u' v ↔ G.Arc u' v' := by
      simpa [MixedGraph.mem_inNeigh_iff] using Set.ext_iff.mp (hfiber_same j hv hv').2.1 u'
    exact h1.trans h2
  let e1 := addMixedEdgesCw crossEdges e₀
  let e2 := addMixedArcsCw crossArcs e1
  obtain ⟨hl1, he1, ha1⟩ := addMixedEdgesCw_spec crossEdges e₀
  obtain ⟨_, he2, ha2⟩ := addMixedArcsCw_spec crossArcs e1
  refine MixedGraph.mixedCliqueWidth_le_iff.mpr
    ⟨e2, (addMixedArcsCwEquiv crossArcs e1).trans ((addMixedEdgesCwEquiv crossEdges e₀).trans eqvV),
      fun x y ↦ ?_, fun x y ↦ ?_⟩
  · rw [he2 x y, he1 _ _]
    set x₀ := addMixedEdgesCwEquiv crossEdges e₀ (addMixedArcsCwEquiv crossArcs e1 x)
    set y₀ := addMixedEdgesCwEquiv crossEdges e₀ (addMixedArcsCwEquiv crossArcs e1 y)
    rw [he₀ x₀ y₀, hl₀ x₀, hl₀ y₀]
    change (cls (eqv₀ x₀).1 = cls (eqv₀ y₀).1 ∧ G.Edge (eqv₀ x₀).1 (eqv₀ y₀).1) ∨ _ ↔
      G.Edge (eqv₀ x₀).1 (eqv₀ y₀).1
    constructor
    · rintro (⟨_, hedge⟩ | ⟨p, hp, hlr⟩)
      · exact hedge
      · simp only [crossEdges, List.mem_flatMap, List.mem_finRange, List.mem_filterMap,
          true_and] at hp
        obtain ⟨i, j, hij⟩ := hp
        split_ifs at hij with hc
        simp only [Option.some.injEq] at hij; subst hij
        obtain ⟨hne, u, hu, v, hv, huv⟩ := hc
        rcases hlr with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · exact (hcross_edge_uniform hne hu (Fin.castSucc_inj.mp hx) hv
            (Fin.castSucc_inj.mp hy)).mp huv
        · exact ((hcross_edge_uniform hne hu (Fin.castSucc_inj.mp hy) hv
            (Fin.castSucc_inj.mp hx)).mp huv).symm
    · intro hedge
      by_cases hsame : cls (eqv₀ x₀).1 = cls (eqv₀ y₀).1
      · exact Or.inl ⟨hsame, hedge⟩
      · right
        refine ⟨⟨((cls (eqv₀ x₀).1).castSucc, (cls (eqv₀ y₀).1).castSucc),
            fun h ↦ hsame (Fin.castSucc_inj.mp h)⟩, ?_, Or.inl ⟨rfl, rfl⟩⟩
        simp only [crossEdges, List.mem_flatMap, List.mem_finRange, List.mem_filterMap, true_and]
        exact ⟨cls (eqv₀ x₀).1, cls (eqv₀ y₀).1, by
          have hc : cls (eqv₀ x₀).1 ≠ cls (eqv₀ y₀).1 ∧
              ∃ u ∈ fiber (cls (eqv₀ x₀).1), ∃ v ∈ fiber (cls (eqv₀ y₀).1), G.Edge u v :=
            ⟨hsame, (eqv₀ x₀).1, rfl, (eqv₀ y₀).1, rfl, hedge⟩
          simp [hc]⟩
  · rw [ha2 x y, ha1 _ _]
    set x₀ := addMixedEdgesCwEquiv crossEdges e₀ (addMixedArcsCwEquiv crossArcs e1 x)
    set y₀ := addMixedEdgesCwEquiv crossEdges e₀ (addMixedArcsCwEquiv crossArcs e1 y)
    simp only [ha₀ x₀ y₀, false_or, e1, hl1, hl₀]
    change _ ↔ G.Arc (eqv₀ x₀).1 (eqv₀ y₀).1
    constructor
    · rintro ⟨p, hp, hx, hy⟩
      simp only [crossArcs, List.mem_flatMap, List.mem_finRange, List.mem_filterMap, true_and] at hp
      obtain ⟨i, j, hij⟩ := hp
      split_ifs at hij with hc
      simp only [Option.some.injEq] at hij; subst hij
      obtain ⟨_, u, hu, v, hv, huv⟩ := hc
      exact (hcross_arc_uniform hu (Fin.castSucc_inj.mp hx) hv (Fin.castSucc_inj.mp hy)).mp huv
    · intro harc
      have hne : cls (eqv₀ x₀).1 ≠ cls (eqv₀ y₀).1 := fun h ↦
        (hcls_same.mp h).not_arc harc
      refine ⟨⟨((cls (eqv₀ x₀).1).castSucc, (cls (eqv₀ y₀).1).castSucc),
          fun h ↦ hne (Fin.castSucc_inj.mp h)⟩, ?_, rfl, rfl⟩
      simp only [crossArcs, List.mem_flatMap, List.mem_finRange, List.mem_filterMap, true_and]
      exact ⟨cls (eqv₀ x₀).1, cls (eqv₀ y₀).1, by
        have hc : cls (eqv₀ x₀).1 ≠ cls (eqv₀ y₀).1 ∧
            ∃ u ∈ fiber (cls (eqv₀ x₀).1), ∃ v ∈ fiber (cls (eqv₀ y₀).1), G.Arc u v :=
          ⟨hne, (eqv₀ x₀).1, rfl, (eqv₀ y₀).1, rfl, harc⟩
        simp [hc]⟩

/-- Canonical acyclic tournament `T_n` on `Fin n` with arcs `i → j` for `i < j`. -/
def acyclicTournament (n : ℕ) : MixedGraph (Fin n) where
  edgeGraph := ⊥
  arcGraph := { Adj := fun i j ↦ i.1 < j.1 }
  arc_loopless := isLoopless_iff.mpr fun _ h ↦ Nat.lt_irrefl _ h
  disjoint_edge_arc h := False.elim h

theorem isAcyclicTournament_acyclicTournament (n : ℕ) :
    IsAcyclicTournament (acyclicTournament n) := by
  refine ⟨?_, fun _ _ h ↦ h, fun i j hne ↦ ?_⟩
  · rw [MixedGraph.isAcyclic_iff_irrefl_transGen]
    have hlt : ∀ {a b : Fin n}, Relation.TransGen (acyclicTournament n).Arc a b → a.1 < b.1 := by
      intro a b h; induction h with
      | single hab => exact hab
      | tail _ hbc ih => exact ih.trans hbc
    exact fun i hi ↦ Nat.lt_irrefl _ (hlt hi)
  · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact Or.inl h
    · exact Or.inr h

/-- **Proposition 6 (`\label{prop:ndm-cwm}`, `paper.tex:597–601, 1187–1193`)**: for every finite
mixed graph `G`, `mcw(G) ≤ mnd(G) + 1`, and `mnd` strictly bounds `mcw` (`mcw` does not bound
`mnd`). -/
theorem prop_ndm_cwm :
    (∀ {V : Type*} [Finite V] (G : MixedGraph V),
      G.mixedCliqueWidth ≤ G.mixedNeighborhoodDiversity + 1) ∧
    ParamStrictBounds mndParam mcwParam := by
  refine ⟨fun G ↦ mixedCliqueWidth_le_mixedNeighborhoodDiversity_add_one G,
    ⟨fun k ↦ k + 1, Primrec.succ.to_comp,
      fun G _ ↦ mixedCliqueWidth_le_mixedNeighborhoodDiversity_add_one G⟩, ?_⟩
  refine not_paramBounds_of_family (B := 2) fun ℓ ↦ ?_
  refine ⟨Fin ℓ, inferInstance, acyclicTournament ℓ,
    (isAcyclicTournament_acyclicTournament ℓ).1,
    claim_cwm_dir_comp_graph (isAcyclicTournament_acyclicTournament ℓ), ?_⟩
  -- Every two distinct vertices `i ≠ j` in `acyclicTournament ℓ` have distinct mixed types:
  change ℓ ≤ (acyclicTournament ℓ).mixedNeighborhoodDiversity
  have hinj : Injective (Quotient.mk (acyclicTournament ℓ).mixedTypeSetoid) := by
    intro i j hq
    by_contra hne
    have hsame : (acyclicTournament ℓ).SameMixedType i j := Quotient.exact hq
    rcases (isAcyclicTournament_acyclicTournament ℓ).2.2 i j hne with h | h
    · exact hsame.not_arc h
    · exact hsame.symm.not_arc h
  have _ : Fintype (Quotient (acyclicTournament ℓ).mixedTypeSetoid) := Fintype.ofFinite _
  simpa [MixedGraph.mixedNeighborhoodDiversity_eq_card_quotient, Nat.card_eq_fintype_card] using
    Fintype.card_le_of_injective _ hinj


end Papers.arxiv_2604_15274
