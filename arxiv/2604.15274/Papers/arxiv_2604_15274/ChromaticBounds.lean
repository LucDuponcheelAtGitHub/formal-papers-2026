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
import Mathlib.Data.Finset.Max
import TauCeti.Computability.Primrec.Bitwise

/-!
# Chromatic Number and Maxrank Bounds for Mixed Graphs (`arXiv:2604.15274`)

This module formalizes Section 2 ("Chromatic Number", `paper.tex:687–724`), Lemma 4
(`\label{lem:ndm-dir-path}`, `paper.tex:563–566`), and Appendix A.2 (`paper.tex:1250–1284`) of
*"The Parameterized Complexity of Coloring Mixed Graphs"* (`arXiv:2604.15274`) under standard Lean
axioms:

## Main results

* `Papers.«arxiv-2604.15274».lem_ndm_dir_path`: **Lemma 4** (`\label{lem:ndm-dir-path}`) — any
  finite acyclic mixed graph containing a directed path of length `ℓ` satisfies
  `ℓ + 1 ≤ G.mixedNeighborhoodDiversity`.
* `Papers.«arxiv-2604.15274».prop_chi_lower_bounds`: **Proposition 12**
  (`\label{prop:chi-lower-bounds}`) — `χ_u(G) ≤ χ(G)` and `maxrank(G) ≤ χ(G)` (plus
  `maxrank(G) + 1 ≤ χ(G)` when `V` is nonempty).
* `Papers.«arxiv-2604.15274».thm_chi_upper_bound`, `thm_chi_upper_bound_tight`: **Theorem 13**
  (`\label{thm:chi-upper-bound}`) — `χ(G) ≤ ∑_{i = 0}^{maxrank(G)} χ_u(G[L_i])` and tightness on
  the `(ℓ + 1)`-layer complete-graph family `tightLayerGraph ℓ k` (`paper.tex:1251`).
* `Papers.«arxiv-2604.15274».prop_rank_bounds`: **Proposition 14** (`\label{prop:rank-bounds}`) —
  `maxrank(G) + 1 ≤ mnd⁺(G)` (for nonempty `G`), `maxrank(G) ≤ tw⁺(G)`,
  `maxrank(G) ≤ 2 ^ td(G) - 2`, and `maxrank(G) ≤ 2 * vc(G)`.
* `Papers.«arxiv-2604.15274».cor_chi_bounds`, `cor_chi_bounds_vc_tight`: **Corollary 15**
  (`\label{cor:chi-bounds}`) — `χ` is bounded by `tw⁺`, `td`, and `vc`, with exact bound
  `χ(G) ≤ 2 * vc(G) + 1` and tightness on `dirPathMixedGraph (2 * ℓ)` (`paper.tex:1268–1282`).
-/

public section

namespace Papers.arxiv_2604_15274

open Function PaperLib

/-! ### 1. Directed Path Family `P_ℓ` and Lemma 4 (`lem:ndm-dir-path`) -/

/-- Canonical directed path `P_ℓ` of length `ℓ` on `Fin (ℓ + 1)` with arcs `i → i + 1` and no
undirected edges (`paper.tex:489, 564`). -/
def dirPathMixedGraph (ℓ : ℕ) : MixedGraph (Fin (ℓ + 1)) where
  edgeGraph := ⊥
  arcGraph := { Adj := fun i j ↦ i.1 + 1 = j.1 }
  arc_loopless := PaperLib.Digraph.isLoopless_iff.mpr fun _ h ↦ by omega
  disjoint_edge_arc h := False.elim h

@[simp]
theorem dirPathMixedGraph_edge (ℓ : ℕ) (i j : Fin (ℓ + 1)) :
    ¬ (dirPathMixedGraph ℓ).Edge i j := by
  intro h; exact h

@[simp]
theorem dirPathMixedGraph_arc (ℓ : ℕ) (i j : Fin (ℓ + 1)) :
    (dirPathMixedGraph ℓ).Arc i j ↔ i.1 + 1 = j.1 := by
  rfl

theorem isAcyclic_dirPathMixedGraph (ℓ : ℕ) : (dirPathMixedGraph ℓ).IsAcyclic := by
  rw [MixedGraph.isAcyclic_iff_irrefl_transGen]
  have hlt : ∀ {i j : Fin (ℓ + 1)},
      Relation.TransGen (dirPathMixedGraph ℓ).Arc i j → i.1 < j.1 := by
    intro i j h
    induction h with
    | single hab => change _ + 1 = _ at hab; omega
    | tail _ hbc ih => change _ + 1 = _ at hbc; omega
  exact fun i hi ↦ Nat.lt_irrefl i.1 (hlt hi)

private def dirPathMapSucc {ℓ : ℕ} :
    {a b : Fin (ℓ + 1)} → (dirPathMixedGraph ℓ).DirWalk a b →
      (dirPathMixedGraph (ℓ + 1)).DirWalk a.succ b.succ
  | _, _, .nil => .nil
  | _, _, .cons h p =>
    .cons (by change (_ : Fin (ℓ + 2)).1 + 1 = _; change _ + 1 = _ at h; simp [h])
      (dirPathMapSucc p)

private theorem length_dirPathMapSucc {ℓ : ℕ} {a b : Fin (ℓ + 1)}
    (p : (dirPathMixedGraph ℓ).DirWalk a b) : (dirPathMapSucc p).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [dirPathMapSucc, ih]

/-- Explicit spanning directed path from `0` to `ℓ` of length `ℓ` in `dirPathMixedGraph ℓ`. -/
def dirPathCanonicalWalk : (ℓ : ℕ) → (dirPathMixedGraph ℓ).DirWalk 0 (Fin.last ℓ)
  | 0 => .nil
  | ℓ + 1 =>
    .cons (v := (0 : Fin (ℓ + 1)).succ)
      (by change (0 : Fin (ℓ + 2)).1 + 1 = (0 : Fin (ℓ + 1)).succ.1; simp)
      (dirPathMapSucc (dirPathCanonicalWalk ℓ))

@[simp]
theorem length_dirPathCanonicalWalk : ∀ ℓ : ℕ, (dirPathCanonicalWalk ℓ).length = ℓ
  | 0 => rfl
  | ℓ + 1 => by
    simp only [dirPathCanonicalWalk, MixedGraph.DirWalk.length_cons, length_dirPathMapSucc,
      length_dirPathCanonicalWalk ℓ]

/-- **Lemma 4 (`\label{lem:ndm-dir-path}`, `paper.tex:563–566`)**: for any finite mixed graph `G`
without directed cycles containing a directed path of length `ℓ`, `ℓ + 1 ≤ mnd(G)`. -/
theorem lem_ndm_dir_path {V : Type*} [Finite V] {G : MixedGraph V} (hG : G.IsAcyclic)
    {u v : V} (p : G.DirWalk u v) (hp : p.IsDirPath) :
    p.length + 1 ≤ G.mixedNeighborhoodDiversity := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have _ : Fintype (Quotient G.mixedTypeSetoid) := Fintype.ofFinite _
  -- Show that distinct vertices along `p` cannot have the same mixed type:
  have hdistinct : ∀ {a b : V} (q : G.DirWalk a b),
      ∀ {x y : V}, x ∈ q.support → y ∈ q.support → x ≠ y → ¬ G.SameMixedType x y := by
    intro a b q
    induction q with
    | nil =>
      intro x y hx hy hne
      simp only [MixedGraph.DirWalk.support_nil, List.mem_singleton] at hx hy
      exact (hne (hx.trans hy.symm)).elim
    | @cons a m_v b ham rest ih =>
      intro x y hx hy hne hsame
      simp only [MixedGraph.DirWalk.support_cons, List.mem_cons] at hx hy
      have hhead_ne : ∀ {z : V}, z ∈ rest.support → z ≠ a → ¬ G.SameMixedType a z := by
        intro z hz _ hsz
        -- `m_v ∈ G.outNeigh a = G.outNeigh z`, so `G.Arc z m_v`!
        have hm_out : m_v ∈ G.outNeigh a := ham
        rw [hsz.2.2] at hm_out
        have hzm : G.Arc z m_v := hm_out
        obtain ⟨q₁, _, _⟩ := MixedGraph.DirWalk.mem_support_split rest hz
        exact absurd (hG z (.cons hzm q₁)) (by simp)
      rcases hx with rfl | hx_r
      · rcases hy with rfl | hy_r
        · exact hne rfl
        · exact hhead_ne hy_r hne.symm hsame
      · rcases hy with rfl | hy_r
        · exact hhead_ne hx_r hne hsame.symm
        · exact ih hx_r hy_r hne hsame
  -- Therefore `(p.support.map (Quotient.mk G.mixedTypeSetoid)).Nodup`!
  have hnd_map : (p.support.map (Quotient.mk G.mixedTypeSetoid)).Nodup := by
    rw [List.nodup_map_iff_inj_on hp]
    intro x hx y hy hq
    by_contra hne
    exact hdistinct p hx hy hne (Quotient.exact hq)
  have hle := hnd_map.length_le_card
  rw [List.length_map, p.length_support, ← Nat.card_eq_fintype_card] at hle
  exact hle

/-! ### 2. Proposition 12 (`prop:chi-lower-bounds`, `paper.tex:694–696`) -/

/-- **Proposition 12 (`\label{prop:chi-lower-bounds}`, `paper.tex:694–696`)**: for any finite
mixed graph `G` without directed cycles, `χ_u(G) ≤ χ(G)` and `maxrank(G) ≤ χ(G)` (and when `V` is
nonempty, `maxrank(G) + 1 ≤ χ(G)`). -/
theorem prop_chi_lower_bounds {V : Type*} [Finite V] (G : MixedGraph V) (hG : G.IsAcyclic) :
    G.underlyingChromaticNumber ≤ G.chromaticNumber ∧
      G.maxrank ≤ G.chromaticNumber ∧
      (Nonempty V → G.maxrank + 1 ≤ G.chromaticNumber) := by
  obtain ⟨c⟩ := hG.colorable_chromaticNumber
  have hchi_u : G.underlyingChromaticNumber ≤ G.chromaticNumber := by
    have hcol : G.underlyingGraph.Colorable G.chromaticNumber := ⟨c.toUnderlyingColoring⟩
    have hle : G.underlyingGraph.chromaticNumber ≤ (G.chromaticNumber : ℕ∞) :=
      SimpleGraph.chromaticNumber_le_iff_colorable.mpr hcol
    exact ENat.toNat_le_of_le_natCast hle
  have hrank_ne : Nonempty V → G.maxrank + 1 ≤ G.chromaticNumber := by
    intro hne
    obtain ⟨u, v, p, _, hlen⟩ := G.exists_isDirPath_maxrank
    have hstep := c.color_add_length_le p
    have hv_lt : (c.color v).1 < G.chromaticNumber := (c.color v).2
    omega
  have hrank : G.maxrank ≤ G.chromaticNumber := by
    by_cases hne : Nonempty V
    · exact Nat.le_of_succ_le (hrank_ne hne)
    · have _ : IsEmpty V := not_nonempty_iff.mp hne
      have h0 : G.maxrank = 0 := by
        rw [MixedGraph.maxrank_eq_sSup]
        have hempty : {ℓ : ℕ | ∃ (u v : V) (p : G.DirWalk u v), p.IsDirPath ∧
          p.length = ℓ} = ∅ := by
          ext ℓ; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨u, _⟩; exact isEmptyElim u
        rw [hempty, csSup_empty]; rfl
      omega
  exact ⟨hchi_u, hrank, hrank_ne⟩

/-! ### 3. Theorem 13 (`thm:chi-upper-bound`, `paper.tex:702–705, 1251`) -/

/-- **Theorem 13 (`\label{thm:chi-upper-bound}`, `paper.tex:702–705`)**: for any finite mixed graph
`G` without directed cycles and its canonical inrank layering `⟨L_0, …, L_{maxrank(G)}⟩`,
`χ(G) ≤ ∑_{i = 0}^{maxrank(G)} χ_u(G[L_i])`. -/
theorem thm_chi_upper_bound {V : Type*} [Finite V] (G : MixedGraph V) (hG : G.IsAcyclic) :
    G.chromaticNumber ≤
      ∑ i ∈ Finset.range (G.maxrank + 1), (G.induce (G.layer i)).underlyingChromaticNumber := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let kLayer (i : ℕ) : ℕ := (G.induce (G.layer i)).underlyingChromaticNumber
  let offset (r : ℕ) : ℕ := ∑ i ∈ Finset.range r, kLayer i
  let K : ℕ := offset (G.maxrank + 1)
  rw [hG.chromaticNumber_le_iff]
  have hcol_layer : ∀ i : ℕ,
      Nonempty ((G.induce (G.layer i)).underlyingGraph.Coloring (Fin (kLayer i))) := by
    intro i
    let _ : Fintype (G.layer i) := Fintype.ofFinite _
    let H := (G.induce (G.layer i)).underlyingGraph
    have hfin : H.chromaticNumber ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top _)
        (SimpleGraph.chromaticNumber_le_iff_colorable.mpr H.colorable_of_fintype)
    have hle : H.chromaticNumber ≤ (H.chromaticNumber.toNat : ℕ∞) := by
      rw [ENat.natCast_toNat hfin]
    exact SimpleGraph.chromaticNumber_le_iff_colorable.mp hle
  let cLayer (i : ℕ) := Classical.choice (hcol_layer i)
  have hoffset_mono : ∀ {a b : ℕ}, a ≤ b → offset a ≤ offset b := fun hab ↦
    Finset.sum_le_sum_of_subset (Finset.range_mono hab)
  have hoffset_succ : ∀ r : ℕ, offset (r + 1) = offset r + kLayer r := fun r ↦
    Finset.sum_range_succ kLayer r
  let colVal (v : V) : ℕ :=
    offset (G.inrank v) + (cLayer (G.inrank v) ⟨v, rfl⟩).1
  have hcol_lt : ∀ v : V, colVal v < K := by
    intro v
    have hlt1 : colVal v < offset (G.inrank v + 1) := by
      rw [hoffset_succ]
      have h2 := (cLayer (G.inrank v) ⟨v, rfl⟩).2
      dsimp only [colVal]
      omega
    exact hlt1.trans_le (hoffset_mono (Nat.succ_le_succ (G.inrank_le_maxrank v)))
  refine ⟨{
    color := fun v ↦ ⟨colVal v, hcol_lt v⟩
    valid_edge := fun {u v} he heq ↦ ?_
    valid_arc := fun {u v} ha ↦ ?_ }⟩
  · have hval : colVal u = colVal v := congrArg Fin.val heq
    rcases lt_trichotomy (G.inrank u) (G.inrank v) with hlt | hr_eq | hgt
    · have h1 : colVal u < offset (G.inrank u + 1) := by
        rw [hoffset_succ]; have := (cLayer (G.inrank u) ⟨u, rfl⟩).2; dsimp [colVal]; omega
      have h2 : offset (G.inrank u + 1) ≤ offset (G.inrank v) := hoffset_mono hlt
      have h3 : offset (G.inrank v) ≤ colVal v := Nat.le_add_right _ _
      omega
    · dsimp only [colVal] at hval
      -- Same layer `r = G.inrank u = G.inrank v`:
      let r := G.inrank u
      have hv_layer : v ∈ G.layer r := hr_eq.symm
      have hadj_r : (G.induce (G.layer r)).underlyingGraph.Adj ⟨u, rfl⟩ ⟨v, hv_layer⟩ :=
        Or.inl he
      have hne_c : cLayer r ⟨u, rfl⟩ ≠ cLayer r ⟨v, hv_layer⟩ := (cLayer r).valid hadj_r
      have hval_r : offset r + (cLayer r ⟨u, rfl⟩).1 = offset r + (cLayer r ⟨v, hv_layer⟩).1 := by
        have hr_sub : ∀ (r' : ℕ) (h : G.inrank v = r'),
            offset r' + (cLayer r' ⟨v, h⟩).1 =
              offset (G.inrank v) + (cLayer (G.inrank v) ⟨v, rfl⟩).1 :=
          fun r' h ↦ by subst h; rfl
        rw [hr_sub r hr_eq.symm]
        exact hval
      exact hne_c (Fin.ext (Nat.add_left_cancel hval_r))
    · have h1 : colVal v < offset (G.inrank v + 1) := by
        rw [hoffset_succ]; have := (cLayer (G.inrank v) ⟨v, rfl⟩).2; dsimp [colVal]; omega
      have h2 : offset (G.inrank v + 1) ≤ offset (G.inrank u) := hoffset_mono hgt
      have h3 : offset (G.inrank u) ≤ colVal u := Nat.le_add_right _ _
      omega
  · change colVal u < colVal v
    have hlt := hG.inrank_lt_of_arc ha
    have h1 : colVal u < offset (G.inrank u + 1) := by
      rw [hoffset_succ]; have := (cLayer (G.inrank u) ⟨u, rfl⟩).2; dsimp [colVal]; omega
    have h2 : offset (G.inrank u + 1) ≤ offset (G.inrank v) := hoffset_mono hlt
    have h3 : offset (G.inrank v) ≤ colVal v := Nat.le_add_right _ _
    omega

/-- Tightness benchmark `G_{ℓ, k}` for Theorem 13 (`paper.tex:1251`): `ℓ + 1` copies of `K_k`
with all forward arcs from layer `i` to layer `i + 1`. -/
def tightLayerGraph (ℓ k : ℕ) : MixedGraph (Fin (ℓ + 1) × Fin k) where
  edgeGraph := SimpleGraph.fromRel fun u v ↦ u.1 = v.1 ∧ u.2 ≠ v.2
  arcGraph := { Adj := fun u v ↦ u.1.1 + 1 = v.1.1 }
  arc_loopless := PaperLib.Digraph.isLoopless_iff.mpr fun _ h ↦ by omega
  disjoint_edge_arc {u v} he ha := by
    obtain ⟨_, h1 | h1⟩ := (SimpleGraph.fromRel_adj _ u v).mp he <;>
      (have := congrArg Fin.val h1.1; omega)

private theorem chromaticNumber_le_of_hom {A B : Type*} {G₁ : SimpleGraph A} {G₂ : SimpleGraph B}
    (f : G₁ →g G₂) : G₁.chromaticNumber ≤ G₂.chromaticNumber := by
  by_cases htop : G₂.chromaticNumber = ⊤
  · rw [htop]; exact le_top
  · have hcol2 : G₂.Colorable G₂.chromaticNumber.toNat :=
      SimpleGraph.chromaticNumber_le_iff_colorable.mp (by rw [ENat.natCast_toNat htop])
    obtain ⟨c₂⟩ := hcol2
    calc G₁.chromaticNumber ≤ (G₂.chromaticNumber.toNat : ℕ∞) :=
          SimpleGraph.chromaticNumber_le_iff_colorable.mpr ⟨c₂.comp f⟩
      _ = G₂.chromaticNumber := ENat.natCast_toNat htop

/-- **Tightness of Theorem 13 (`\label{thm:chi-upper-bound}`, `paper.tex:1251`)**: for all `ℓ ≥ 1`
and `k ≥ 1`, `tightLayerGraph ℓ k` is acyclic with `maxrank = ℓ`, every layer `L_i` (`i ≤ ℓ`) has
`χ_u(G_{ℓ, k}[L_i]) = k`, and `χ(G_{ℓ, k}) = (ℓ + 1) * k = ∑_{i = 0}^ℓ χ_u(G_{ℓ, k}[L_i])`. -/
theorem thm_chi_upper_bound_tight (ℓ k : ℕ) (hk : 1 ≤ k) :
    let G := tightLayerGraph ℓ k
    G.IsAcyclic ∧
      G.maxrank = ℓ ∧
      (∀ i ≤ ℓ, (G.induce (G.layer i)).underlyingChromaticNumber = k) ∧
      G.chromaticNumber = (ℓ + 1) * k := by
  intro G
  have hAcyc : G.IsAcyclic := by
    rw [MixedGraph.isAcyclic_iff_irrefl_transGen]
    have hlt : ∀ {a b : Fin (ℓ + 1) × Fin k}, Relation.TransGen G.Arc a b → a.1.1 < b.1.1 := by
      intro a b h
      induction h with
      | single hab => change _ + 1 = _ at hab; omega
      | tail _ hbc ih => change _ + 1 = _ at hbc; omega
    exact fun u hu ↦ Nat.lt_irrefl u.1.1 (hlt hu)
  have hwalk_le : ∀ {a b : Fin (ℓ + 1) × Fin k} (p : G.DirWalk a b),
      p.length ≤ b.1.1 := by
    intro a b p
    suffices ∀ {x y : Fin (ℓ + 1) × Fin k} (q : G.DirWalk x y), x.1.1 + q.length = y.1.1 by
      have heq := this p
      omega
    intro x y q
    induction q with
    | nil => simp
    | cons h _ ihq =>
      have hstep : _ + 1 = _ := h
      simp only [MixedGraph.DirWalk.length_cons]
      omega
  let z₀ : Fin k := ⟨0, hk⟩
  have hex_path : ∀ (r : ℕ) (hr : r ≤ ℓ) (a : Fin k),
      ∃ (u : Fin (ℓ + 1) × Fin k) (p : G.DirWalk u (⟨r, Nat.lt_succ_of_le hr⟩, a)),
        p.IsDirPath ∧ p.length = r := by
    intro r
    induction r with
    | zero =>
      intro hr a
      exact ⟨(⟨0, Nat.lt_succ_of_le hr⟩, a), .nil, List.nodup_singleton _, rfl⟩
    | succ r ih =>
      intro hr a
      obtain ⟨u, p, _, hlen⟩ := ih (Nat.le_of_succ_le hr) a
      have harc : G.Arc (⟨r, Nat.lt_succ_of_le (Nat.le_of_succ_le hr)⟩, a)
          (⟨r + 1, Nat.lt_succ_of_le hr⟩, a) := rfl
      let q := p.append (.cons harc .nil)
      exact ⟨u, q, hAcyc.isDirPath q, by simp [q, hlen]⟩
  have hinrank : ∀ v : Fin (ℓ + 1) × Fin k, G.inrank v = v.1.1 := by
    intro ⟨⟨r, hr⟩, a⟩
    apply le_antisymm
    · obtain ⟨u, p, _, hlen⟩ := G.exists_isDirPath_inrank (⟨r, hr⟩, a)
      rw [← hlen]; exact hwalk_le p
    · obtain ⟨u, p, hp, hlen⟩ := hex_path r (Nat.le_of_lt_succ hr) a
      have hle := hp.length_le_inrank
      dsimp only
      omega
  have hmaxrank : G.maxrank = ℓ := by
    apply le_antisymm
    · have _ : Nonempty (Fin (ℓ + 1) × Fin k) := ⟨(0, z₀)⟩
      obtain ⟨u, v, p, _, hlen⟩ := G.exists_isDirPath_maxrank
      have h1 := hwalk_le p
      have h2 := v.1.2
      omega
    · obtain ⟨u, p, hp, hlen⟩ := hex_path ℓ le_rfl z₀
      have hle := hp.length_le_inrank.trans (G.inrank_le_maxrank _)
      omega
  have hlayer_chi : ∀ i ≤ ℓ, (G.induce (G.layer i)).underlyingChromaticNumber = k := by
    intro i hi
    -- `G.layer i` is `{v | v.1.1 = i}`, isomorphic to `⊤ : SimpleGraph (Fin k)`!
    have hiso : Nonempty ((G.induce (G.layer i)).underlyingGraph ≃g (⊤ : SimpleGraph (Fin k))) :=
      ⟨{ toEquiv :=
          { toFun := fun v ↦ v.1.2
            invFun := fun a ↦ ⟨(⟨i, Nat.lt_succ_of_le hi⟩, a), by
              change G.inrank _ = i; rw [hinrank]⟩
            left_inv := fun ⟨⟨⟨r, hr⟩, a⟩, hmem⟩ ↦ by
              have hri : r = i := by change G.inrank _ = i at hmem; rwa [hinrank] at hmem
              subst hri; rfl
            right_inv := fun _ ↦ rfl }
         map_rel_iff' := fun {x y} ↦ by
          have hx : x.1.1.1 = i := by have h := x.2; change G.inrank _ = i at h; rwa [hinrank] at h
          have hy : y.1.1.1 = i := by have h := y.2; change G.inrank _ = i at h; rwa [hinrank] at h
          have h1eq : x.1.1 = y.1.1 := Fin.ext (hx.trans hy.symm)
          simp only [Equiv.coe_fn_mk, SimpleGraph.top_adj, ne_eq, MixedGraph.induce_underlyingGraph,
            SimpleGraph.induce_adj, MixedGraph.underlyingGraph_adj]
          constructor
          · intro hne
            left
            change (SimpleGraph.fromRel _).Adj x.1 y.1
            rw [SimpleGraph.fromRel_adj]
            exact ⟨fun hxy ↦ hne (congrArg Prod.snd hxy), Or.inl ⟨h1eq, hne⟩⟩
          · rintro (he | ha | har)
            · change (SimpleGraph.fromRel _).Adj x.1 y.1 at he
              rw [SimpleGraph.fromRel_adj] at he
              rcases he.2 with ⟨_, hne⟩ | ⟨_, hne⟩
              · exact hne
              · exact hne.symm
            · change x.1.1.1 + 1 = y.1.1.1 at ha; omega
            · change y.1.1.1 + 1 = x.1.1.1 at har; omega }⟩
    obtain ⟨iso⟩ := hiso
    rw [MixedGraph.underlyingChromaticNumber_eq]
    have hchi_eq : (G.induce (G.layer i)).underlyingGraph.chromaticNumber =
        (⊤ : SimpleGraph (Fin k)).chromaticNumber :=
      le_antisymm (chromaticNumber_le_of_hom iso.toHom) (chromaticNumber_le_of_hom iso.symm.toHom)
    rw [hchi_eq, SimpleGraph.chromaticNumber_top, Fintype.card_fin]
    exact ENat.toNat_natCast k
  have hchi : G.chromaticNumber = (ℓ + 1) * k := by
    apply le_antisymm
    · have hup := thm_chi_upper_bound G hAcyc
      rw [hmaxrank] at hup
      have hsum : ∑ i ∈ Finset.range (ℓ + 1),
          (G.induce (G.layer i)).underlyingChromaticNumber = (ℓ + 1) * k := by
        trans ∑ _i ∈ Finset.range (ℓ + 1), k
        · refine Finset.sum_congr rfl fun i hi ↦
            hlayer_chi i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
        · simp
      omega
    · -- Any proper coloring of `G` is injective on `Fin (ℓ + 1) × Fin k`!
      obtain ⟨c⟩ := hAcyc.colorable_chromaticNumber
      have hinj : Injective c.color := by
        intro u v hc_eq
        by_contra hne
        rcases lt_trichotomy u.1.1 v.1.1 with hlt | heq1 | hgt
        · -- Walk along layers from `u` to `v`:
          have hreach : ∀ (d : ℕ) (x y : Fin (ℓ + 1) × Fin k),
              x.1.1 + (d + 1) = y.1.1 → Relation.TransGen G.Arc x y := by
            intro d
            induction d with
            | zero =>
              intro x y hxy
              exact .single (show x.1.1 + 1 = y.1.1 by omega)
            | succ d ih =>
              intro x y hxy
              let mid : Fin (ℓ + 1) × Fin k := (⟨x.1.1 + 1, by have := y.1.2; omega⟩, z₀)
              have hxm : G.Arc x mid := rfl
              exact Relation.TransGen.head hxm (ih mid y (by dsimp [mid]; omega))
          have htr := hreach (v.1.1 - u.1.1 - 1) u v (by omega)
          have hcol_lt : ∀ {a b}, Relation.TransGen G.Arc a b → c.color a < c.color b := by
            intro a b h; induction h with
            | single hab => exact c.valid_arc hab
            | tail _ hbc ih => exact ih.trans (c.valid_arc hbc)
          exact (Fin.ne_of_lt (hcol_lt htr)) hc_eq
        · have heq_fst : u.1 = v.1 := Fin.ext heq1
          have hne_snd : u.2 ≠ v.2 := fun hs ↦ hne (Prod.ext heq_fst hs)
          have hedge : G.Edge u v := by
            change (SimpleGraph.fromRel _).Adj u v
            rw [SimpleGraph.fromRel_adj]
            exact ⟨hne, Or.inl ⟨heq_fst, hne_snd⟩⟩
          exact c.valid_edge hedge hc_eq
        · have hreach : ∀ (d : ℕ) (x y : Fin (ℓ + 1) × Fin k),
              x.1.1 + (d + 1) = y.1.1 → Relation.TransGen G.Arc x y := by
            intro d
            induction d with
            | zero => intro x y hxy; exact .single (show x.1.1 + 1 = y.1.1 by omega)
            | succ d ih =>
              intro x y hxy
              let mid : Fin (ℓ + 1) × Fin k := (⟨x.1.1 + 1, by have := y.1.2; omega⟩, z₀)
              have hxm : G.Arc x mid := rfl
              exact Relation.TransGen.head hxm (ih mid y (by dsimp [mid]; omega))
          have htr := hreach (u.1.1 - v.1.1 - 1) v u (by omega)
          have hcol_lt : ∀ {a b}, Relation.TransGen G.Arc a b → c.color a < c.color b := by
            intro a b h; induction h with
            | single hab => exact c.valid_arc hab
            | tail _ hbc ih => exact ih.trans (c.valid_arc hbc)
          exact (Fin.ne_of_lt (hcol_lt htr)) hc_eq.symm
      have hcard := Fintype.card_le_of_injective c.color hinj
      simpa [Fintype.card_prod, Fintype.card_fin] using hcard
  exact ⟨hAcyc, hmaxrank, hlayer_chi, hchi⟩

/-! ### 4. Treedepth Forest Properties & Proposition 14 (`prop:rank-bounds`, `paper.tex:710–713`) -/

private def ancAt {V : Type*} (parent : V → Option V) (i : ℕ) (v : V) : Option V :=
  ((fun o : Option V ↦ o.bind parent)^[i]) (some v)

private theorem ancAt_add {V : Type*} (parent : V → Option V) (i j : ℕ) (v : V) :
    ancAt parent (i + j) v = (ancAt parent j v).bind (ancAt parent i) := by
  unfold ancAt
  rw [Function.iterate_add_apply]
  cases h : ((fun o : Option V ↦ o.bind parent)^[j]) (some v) with
  | none =>
    simp only [Option.bind_none]
    clear h
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', ih]; rfl
  | some u => rfl

private theorem ancAt_eq_none_of_ge {V : Type*} {parent : V → Option V} {d : ℕ}
    (hf : MixedGraph.IsRootedForestOfHeightLe parent d) {k : ℕ} (hk : d ≤ k) (v : V) :
    ancAt parent k v = none := by
  have heq : k = (k - d) + d := by omega
  rw [heq, ancAt_add, show ancAt parent d v = none from hf v]
  rfl

private noncomputable def ancFinset {V : Type*} [DecidableEq V] (parent : V → Option V)
    (d : ℕ) (v : V) : Finset V :=
  (Finset.range d).biUnion fun i ↦ (ancAt parent i v).toFinset

private theorem ancFinset_card_le {V : Type*} [DecidableEq V] (parent : V → Option V)
    (d : ℕ) (v : V) : (ancFinset parent d v).card ≤ d := by
  calc (ancFinset parent d v).card
      ≤ ∑ i ∈ Finset.range d, (ancAt parent i v).toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ Finset.range d, 1 := Finset.sum_le_sum fun i _ ↦ by
        cases ancAt parent i v <;> simp
    _ = d := by simp

private theorem self_mem_ancFinset {V : Type*} [DecidableEq V] {parent : V → Option V} {d : ℕ}
    (hf : MixedGraph.IsRootedForestOfHeightLe parent d) (v : V) :
    1 ≤ d ∧ v ∈ ancFinset parent d v := by
  have hd : 1 ≤ d := by
    rcases Nat.eq_zero_or_pos d with rfl | hpos
    · have h0 := hf v; simp at h0
    · exact hpos
  refine ⟨hd, Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr hd, ?_⟩⟩
  simp [ancAt]

private theorem ancFinset_ssubset_of_isParentAncestor {V : Type*} [DecidableEq V]
    {parent : V → Option V} {d : ℕ} (hf : MixedGraph.IsRootedForestOfHeightLe parent d)
    {u v : V} (hanc : MixedGraph.IsParentAncestor parent u v) (hne : u ≠ v) :
    ancFinset parent d u ⊂ ancFinset parent d v := by
  obtain ⟨k, hk⟩ := hanc
  have hkd : k < d := by
    by_contra hge
    have hnone := ancAt_eq_none_of_ge hf (Nat.le_of_not_lt hge) v
    unfold ancAt at hnone
    rw [hk] at hnone; cases hnone
  have hk_pos : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp at hk; exact (hne hk.symm).elim
    · exact hpos
  refine Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨v, (self_mem_ancFinset hf v).2, ?_⟩
  · intro z hz
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hz
    have hjk : ancAt parent (j + k) v = some z := by
      rw [ancAt_add, show ancAt parent k v = some u from hk]
      simpa using hj
    have hjk_lt : j + k < d := by
      by_contra hge
      have hnone := ancAt_eq_none_of_ge hf (Nat.le_of_not_lt hge) v
      rw [hjk] at hnone; cases hnone
    exact Finset.mem_biUnion.mpr ⟨j + k, Finset.mem_range.mpr hjk_lt, by simp [hjk]⟩
  · intro hv_in
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hv_in
    have hj_eq : ancAt parent j u = some v := by simpa using hj
    have hcycle : ancAt parent (j + k) v = some v := by
      rw [ancAt_add, show ancAt parent k v = some u from hk, Option.bind_some, hj_eq]
    have hiter : ∀ m : ℕ, ancAt parent (m * (j + k)) v = some v := by
      intro m; induction m with
      | zero => simp [ancAt]
      | succ m ihm =>
        rw [Nat.succ_mul, Nat.add_comm, ancAt_add, ihm, Option.bind_some, hcycle]
    have hge : d ≤ d * (j + k) := Nat.le_mul_of_pos_right d (by omega)
    have hnone := ancAt_eq_none_of_ge hf hge v
    rw [hiter d] at hnone; cases hnone

/-- Every finite simple graph `H` admits the trivial rooted-forest treedepth bound
`IsTreedepthForestLe H ... (Nat.card V)`. -/
theorem exists_isTreedepthForestLe_card {V : Type*} [Finite V] (H : SimpleGraph V) :
    ∃ parent : V → Option V, MixedGraph.IsTreedepthForestLe H parent (Nat.card V) := by
  classical
  let n := Nat.card V
  let eqV : V ≃ Fin n := Finite.equivFin V
  let parent (v : V) : Option V :=
    if h : 0 < (eqV v).1 then some (eqV.symm ⟨(eqV v).1 - 1, by omega⟩) else none
  have hanc_step : ∀ (i : ℕ) (v : V),
      ancAt parent i v =
        if i ≤ (eqV v).1 then some (eqV.symm ⟨(eqV v).1 - i, by omega⟩) else none := by
    intro i; induction i with
    | zero => intro v; simp [ancAt]
    | succ i ih =>
      intro v
      have h1 : ancAt parent (i + 1) v = (ancAt parent 1 v).bind (ancAt parent i) :=
        ancAt_add parent i 1 v
      rw [h1]
      have hp1 : ancAt parent 1 v = parent v := rfl
      rw [hp1]
      by_cases hpos : 0 < (eqV v).1
      · have hpar : parent v = some (eqV.symm ⟨(eqV v).1 - 1, by omega⟩) := by
          simp only [parent, hpos, ↓reduceDIte]
        rw [hpar, Option.bind_some, ih]
        simp only [Equiv.apply_symm_apply]
        by_cases hi : i + 1 ≤ (eqV v).1
        · have hi' : i ≤ (eqV v).1 - 1 := by omega
          simp only [hi, hi', ↓reduceIte]
          congr 2; ext; dsimp; omega
        · have hi' : ¬ i ≤ (eqV v).1 - 1 := by omega
          simp only [hi, hi', ↓reduceIte]
      · have hpar : parent v = none := by simp only [parent, hpos, ↓reduceDIte]
        have hi : ¬ i + 1 ≤ (eqV v).1 := by omega
        rw [hpar, Option.bind_none]
        simp only [hi, ↓reduceIte]
  refine ⟨parent, fun v ↦ ?_, fun u v hadj ↦ ?_⟩
  · rw [show ((fun o : Option V ↦ o.bind parent)^[n] (some v)) = ancAt parent n v from rfl,
      hanc_step]
    have hlt := (eqV v).2
    have hnot : ¬ n ≤ (eqV v).1 := by omega
    simp only [hnot, ↓reduceIte]
  · rcases le_total (eqV u).1 (eqV v).1 with hle | hle
    · left
      refine ⟨(eqV v).1 - (eqV u).1, ?_⟩
      change ancAt parent _ v = some u
      have hle' : (eqV v).1 - (eqV u).1 ≤ (eqV v).1 := by omega
      rw [hanc_step]
      simp only [hle', ↓reduceIte]
      congr 1
      have hsub : (eqV v).1 - ((eqV v).1 - (eqV u).1) = (eqV u).1 := by omega
      exact (congrArg eqV.symm (Fin.ext hsub)).trans (eqV.symm_apply_apply u)
    · right
      refine ⟨(eqV u).1 - (eqV v).1, ?_⟩
      change ancAt parent _ u = some v
      have hle' : (eqV u).1 - (eqV v).1 ≤ (eqV u).1 := by omega
      rw [hanc_step]
      simp only [hle', ↓reduceIte]
      congr 1
      have hsub : (eqV u).1 - ((eqV u).1 - (eqV v).1) = (eqV v).1 := by omega
      exact (congrArg eqV.symm (Fin.ext hsub)).trans (eqV.symm_apply_apply v)

theorem exists_isTreedepthForestLe_simpleGraphTreedepth {V : Type*} [Finite V] (H : SimpleGraph V) :
    ∃ parent : V → Option V,
      MixedGraph.IsTreedepthForestLe H parent (MixedGraph.simpleGraphTreedepth H) :=
  Nat.sInf_mem (s := {d : ℕ | ∃ parent, MixedGraph.IsTreedepthForestLe H parent d})
    ⟨Nat.card V, exists_isTreedepthForestLe_card H⟩

theorem simpleGraphTreedepth_le_iff {V : Type*} [Finite V] {H : SimpleGraph V} {d : ℕ} :
    MixedGraph.simpleGraphTreedepth H ≤ d ↔
      ∃ parent : V → Option V, MixedGraph.IsTreedepthForestLe H parent d := by
  refine ⟨fun hle ↦ ?_, fun h ↦ Nat.sInf_le h⟩
  obtain ⟨parent, hf, hadj⟩ := exists_isTreedepthForestLe_simpleGraphTreedepth H
  exact ⟨parent, fun v ↦ ancAt_eq_none_of_ge hf hle v, hadj⟩

/-- Every finite simple graph `H` is properly colorable with `simpleGraphTreedepth H` colors by
assigning each vertex its ancestor-chain depth `(ancFinset parent d v).card - 1`. -/
theorem colorable_simpleGraphTreedepth {V : Type*} [Finite V] (H : SimpleGraph V) :
    H.Colorable (MixedGraph.simpleGraphTreedepth H) := by
  classical
  let d := MixedGraph.simpleGraphTreedepth H
  obtain ⟨parent, hf, hadj⟩ := exists_isTreedepthForestLe_simpleGraphTreedepth H
  refine ⟨SimpleGraph.Coloring.mk
    (fun v ↦ ⟨(ancFinset parent d v).card - 1, by
      have ⟨hd1, hmem⟩ := self_mem_ancFinset hf v
      have hpos : 1 ≤ (ancFinset parent d v).card := Finset.card_pos.mpr ⟨v, hmem⟩
      have hle := ancFinset_card_le parent d v
      omega⟩)
    fun {u v} huv heq ↦ ?_⟩
  have hval : (ancFinset parent d u).card - 1 = (ancFinset parent d v).card - 1 :=
    congrArg Fin.val heq
  have hu_pos : 1 ≤ (ancFinset parent d u).card :=
    Finset.card_pos.mpr ⟨u, (self_mem_ancFinset hf u).2⟩
  have hv_pos : 1 ≤ (ancFinset parent d v).card :=
    Finset.card_pos.mpr ⟨v, (self_mem_ancFinset hf v).2⟩
  rcases hadj huv with h1 | h2
  · have hlt := Finset.card_lt_card (ancFinset_ssubset_of_isParentAncestor hf h1 (H.ne_of_adj huv))
    dsimp only [d] at *; omega
  · have hlt := Finset.card_lt_card
      (ancFinset_ssubset_of_isParentAncestor hf h2 (H.ne_of_adj huv).symm)
    dsimp only [d] at *; omega

private theorem isChain_reverse_of_symm {α : Type*} {R : α → α → Prop}
    (hsym : ∀ {a b}, R a b → R b a) :
    ∀ {L : List α}, L.IsChain R → L.reverse.IsChain R
  | [], _ => by simp
  | [x], _ => by simp
  | x :: y :: rest, h => by
    rw [List.isChain_cons_cons] at h
    have ih := isChain_reverse_of_symm hsym h.2
    rw [List.reverse_cons, List.isChain_append]
    refine ⟨ih, by simp, fun a ha b hb ↦ ?_⟩
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
    subst hb
    have ha' : a = y := by
      have : (y :: rest).reverse.getLast? = some y := by
        rw [List.reverse_cons, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
        rfl
      rw [this] at ha; exact Option.some.inj ha.symm
    subst ha'
    exact hsym h.1

/-- Any simple path in `H` with `IsTreedepthForestLe H parent d` has vertex count at most
`2 ^ d - 1`. -/
private theorem path_support_length_le_two_pow_treedepth {V : Type*} [Finite V] {H : SimpleGraph V}
    {parent : V → Option V} {d : ℕ} (hTF : MixedGraph.IsTreedepthForestLe H parent d)
    {u v : V} (w : H.Walk u v) (hw : w.IsPath) :
    w.support.length + 1 ≤ 2 ^ d := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  -- Generalize to any nodup `H.Adj`-chain `L : List V`:
  suffices ∀ (B : ℕ) (L : List V), L.Nodup → L.IsChain H.Adj →
      (∀ x ∈ L, d + 1 - (ancFinset parent d x).card ≤ B) →
      L.length + 1 ≤ 2 ^ B by
    refine this d w.support hw.support_nodup (SimpleGraph.Walk.isChain_adj_support w) fun x _ ↦ ?_
    have hpos : 1 ≤ (ancFinset parent d x).card :=
      Finset.card_pos.mpr ⟨x, (self_mem_ancFinset hTF.1 x).2⟩
    omega
  intro B
  induction B with
  | zero =>
    intro L _ _ hB
    rcases L with _ | ⟨x, _⟩
    · simp
    · have h0 := hB x List.mem_cons_self
      have hle := ancFinset_card_le parent d x
      omega
  | succ B ih =>
    intro L hnd hchain hB
    rcases L with _ | ⟨hd, tl⟩
    · simpa using Nat.one_le_two_pow
    · let S : Finset V := (hd :: tl).toFinset
      have hSne : S.Nonempty := ⟨hd, List.mem_toFinset.mpr List.mem_cons_self⟩
      obtain ⟨u₀, hu₀S, hmin⟩ := S.exists_min_image (fun x ↦ (ancFinset parent d x).card) hSne
      have hu₀L : u₀ ∈ hd :: tl := List.mem_toFinset.mp hu₀S
      -- Every vertex in the chain `hd :: tl` contains `u₀` in its `ancFinset`!
      have hprop_adj : ∀ {a b : V}, a ∈ hd :: tl → b ∈ hd :: tl → H.Adj a b →
          u₀ ∈ ancFinset parent d a → u₀ ∈ ancFinset parent d b := by
        intro a b _ hbL hab hua
        rcases hTF.2 hab with hab_anc | hba_anc
        · exact (ancFinset_ssubset_of_isParentAncestor hTF.1 hab_anc (H.ne_of_adj hab)).1 hua
        · -- Both `u₀` and `b` are in `ancFinset parent d a`, so `u₀` and `b` are comparable!
          obtain ⟨i₁, _, hi₁⟩ := Finset.mem_biUnion.mp hua
          have hi₁_eq : ancAt parent i₁ a = some u₀ := by simpa using hi₁
          obtain ⟨i₂, hi₂⟩ := hba_anc
          change ancAt parent i₂ a = some b at hi₂
          rcases le_total i₂ i₁ with hle | hle
          · -- `ancAt (i₁ - i₂) b = some u₀`, so `u₀ ∈ ancFinset parent d b`!
            have hbu : ancAt parent (i₁ - i₂) b = some u₀ := by
              have hsum : (i₁ - i₂) + i₂ = i₁ := by omega
              have hadd := ancAt_add parent (i₁ - i₂) i₂ a
              rw [hsum, hi₁_eq, hi₂, Option.bind_some] at hadd
              exact hadd.symm
            have hlt : i₁ - i₂ < d := by
              by_contra hge
              have hnone := ancAt_eq_none_of_ge hTF.1 (Nat.le_of_not_lt hge) b
              rw [hbu] at hnone; cases hnone
            exact Finset.mem_biUnion.mpr ⟨i₁ - i₂, Finset.mem_range.mpr hlt, by simp [hbu]⟩
          · -- `ancAt (i₂ - i₁) u₀ = some b`, so `b = u₀` by minimality of `u₀`!
            have hub : MixedGraph.IsParentAncestor parent b u₀ := by
              refine ⟨i₂ - i₁, ?_⟩
              change ancAt parent (i₂ - i₁) u₀ = some b
              have hsum : (i₂ - i₁) + i₁ = i₂ := by omega
              have hadd := ancAt_add parent (i₂ - i₁) i₁ a
              rw [hsum, hi₂, hi₁_eq, Option.bind_some] at hadd
              exact hadd.symm
            by_cases hbu_eq : b = u₀
            · subst hbu_eq; exact (self_mem_ancFinset hTF.1 b).2
            · have hlt := Finset.card_lt_card
                (ancFinset_ssubset_of_isParentAncestor hTF.1 hub hbu_eq)
              have hge := hmin b (List.mem_toFinset.mpr hbL)
              omega
      -- Propagate `u₀ ∈ ancFinset parent d x` across the chain `hd :: tl`:
      obtain ⟨L₁, L₂, hsplit⟩ := List.append_of_mem hu₀L
      have hchain' : (L₁ ++ u₀ :: L₂).IsChain H.Adj := hsplit ▸ hchain
      have hnd' : (L₁ ++ u₀ :: L₂).Nodup := hsplit ▸ hnd
      have hinL : ∀ z ∈ L₁ ++ u₀ :: L₂, z ∈ hd :: tl := fun z hz ↦ hsplit ▸ hz
      have hall_anc_right : ∀ (R : List V) (x : V),
          (x :: R).IsChain H.Adj → (∀ z ∈ x :: R, z ∈ hd :: tl) →
          u₀ ∈ ancFinset parent d x → ∀ z ∈ R, u₀ ∈ ancFinset parent d z := by
        intro R; induction R with
        | nil => intro _ _ _ _ z hz; exact (List.not_mem_nil hz).elim
        | cons y rest ihr =>
          intro x hc hsub hx z hz
          rw [List.isChain_cons_cons] at hc
          have hy : u₀ ∈ ancFinset parent d y :=
            hprop_adj (hsub x List.mem_cons_self)
              (hsub y (List.mem_cons_of_mem _ List.mem_cons_self)) hc.1 hx
          rcases List.mem_cons.mp hz with rfl | hzr
          · exact hy
          · exact ihr y hc.2 (fun w hw ↦ hsub w (List.mem_cons_of_mem _ hw)) hy z hzr
      have hchain_uL2 : (u₀ :: L₂).IsChain H.Adj :=
        (List.isChain_append.mp hchain').2.1
      have hR : ∀ z ∈ L₂, u₀ ∈ ancFinset parent d z :=
        hall_anc_right L₂ u₀ hchain_uL2
          (fun w hw ↦ hinL w (List.mem_append_right _ hw)) (self_mem_ancFinset hTF.1 u₀).2
      have hchain_rev : (u₀ :: L₁.reverse).IsChain H.Adj := by
        have h1 : (L₁ ++ [u₀]).IsChain H.Adj := by
          have htmp : ((L₁ ++ [u₀]) ++ L₂).IsChain H.Adj := by simpa using hchain'
          exact (List.isChain_append.mp htmp).1
        have hrev := isChain_reverse_of_symm (fun hab ↦ H.adj_symm hab) h1
        simpa using hrev
      have hL1 : ∀ z ∈ L₁, u₀ ∈ ancFinset parent d z := by
        intro z hz
        exact hall_anc_right L₁.reverse u₀ hchain_rev
          (fun w hw ↦ hinL w (by
            rcases List.mem_cons.mp hw with rfl | hwr
            · exact List.mem_append_right _ List.mem_cons_self
            · exact List.mem_append_left _ (List.mem_reverse.mp hwr)))
          (self_mem_ancFinset hTF.1 u₀).2 z (List.mem_reverse.mpr hz)
      -- Every `z ∈ L₁` and `z ∈ L₂` has `z ≠ u₀` and `u₀ ∈ ancFinset parent d z`, so strictly
      -- larger `ancFinset` than `u₀`!
      rw [List.nodup_append] at hnd'
      rcases List.nodup_cons.mp hnd'.2.1 with ⟨hu₀_not_L₂, hnd_L₂⟩
      have hu₀_not_L₁ : u₀ ∉ L₁ := fun hm ↦ hnd'.2.2 u₀ hm u₀ List.mem_cons_self rfl
      have hcard_gt : ∀ z, z ≠ u₀ → u₀ ∈ ancFinset parent d z →
          (ancFinset parent d u₀).card < (ancFinset parent d z).card := by
        intro z hne hmem
        obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hmem
        have hanc : MixedGraph.IsParentAncestor parent u₀ z := ⟨k, by simpa [ancAt] using hk⟩
        exact Finset.card_lt_card (ancFinset_ssubset_of_isParentAncestor hTF.1 hanc hne.symm)
      have hu₀_B : d + 1 - (ancFinset parent d u₀).card ≤ B + 1 := hB u₀ hu₀L
      have hle_u₀ : (ancFinset parent d u₀).card ≤ d := ancFinset_card_le parent d u₀
      have hih1 : L₁.length + 1 ≤ 2 ^ B := ih L₁ hnd'.1 (List.isChain_append.mp hchain').1
        fun z hz ↦ by
          have hgt := hcard_gt z (fun heq ↦ hu₀_not_L₁ (heq ▸ hz)) (hL1 z hz)
          omega
      have hih2 : L₂.length + 1 ≤ 2 ^ B := ih L₂ hnd_L₂
        (by
          cases L₂ with
          | nil => simp
          | cons _ _ => exact (List.isChain_cons_cons.mp hchain_uL2).2)
        fun z hz ↦ by
          have hgt := hcard_gt z (fun heq ↦ hu₀_not_L₂ (heq ▸ hz)) (hR z hz)
          omega
      have hlen_eq : (hd :: tl).length = L₁.length + 1 + L₂.length := by
        have hlen := congrArg List.length hsplit
        simp only [List.length_cons, List.length_append] at hlen ⊢
        omega
      rw [hlen_eq, pow_succ]
      omega

/-- **Proposition 14 (`\label{prop:rank-bounds}`, `paper.tex:710–713, 1254–1261`)**: for any
finite mixed graph `G` without directed cycles:
1. `maxrank(G) + 1 ≤ mnd⁺(G)` whenever `V` is nonempty (and `maxrank(G) ≤ mnd⁺(G)` unconditionally),
2. `maxrank(G) ≤ tw⁺(G)`,
3. `maxrank(G) ≤ 2 ^ td(G) - 2`,
4. `maxrank(G) ≤ 2 * vc(G)`. -/
theorem prop_rank_bounds {V : Type*} [Finite V] (G : MixedGraph V) (hG : G.IsAcyclic) :
    (Nonempty V → G.maxrank + 1 ≤ G.transitiveClosure.mixedNeighborhoodDiversity) ∧
      G.maxrank ≤ G.transitiveClosure.treewidth ∧
      G.maxrank ≤ 2 ^ G.treedepth - 2 ∧
      G.maxrank ≤ 2 * G.vertexCoverNum := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  -- Case split on `Nonempty V`:
  by_cases hne : Nonempty V
  · have _ : Nonempty V := hne
    obtain ⟨u, v, p, hp, hlen⟩ := G.exists_isDirPath_maxrank
    -- Lift `p` to a directed path `p⁺` in `G.transitiveClosure` with the exact same support:
    have hp_tc : ∃ q : G.transitiveClosure.DirWalk u v,
        q.support = p.support ∧ q.length = p.length := by
      clear hlen hp
      induction p with
      | nil => exact ⟨.nil, rfl, rfl⟩
      | cons ha rest ih =>
        obtain ⟨q, hsupp, hqlen⟩ := ih
        have ha' : G.transitiveClosure.Arc _ _ := ⟨ha.ne, .single ha⟩
        exact ⟨.cons ha' q, by simp [hsupp],
          congrArg Nat.succ hqlen⟩
    obtain ⟨q_tc, hq_supp, hq_len⟩ := hp_tc
    have hq_path : q_tc.IsDirPath := by
      rw [MixedGraph.DirWalk.isDirPath_iff_nodup, hq_supp]; exact hp
    -- (1) `maxrank(G) + 1 ≤ mnd⁺(G)`:
    have h1 : G.maxrank + 1 ≤ G.transitiveClosure.mixedNeighborhoodDiversity := by
      rw [← hlen, ← hq_len]
      exact lem_ndm_dir_path hG.transitiveClosure q_tc hq_path
    -- (2) `maxrank(G) ≤ tw⁺(G)` (`p.support` is a clique of size `maxrank + 1` in `U(G⁺)`):
    have h2 : G.maxrank ≤ G.transitiveClosure.treewidth := by
      let S : Set V := {x : V | x ∈ p.support}
      have hcl : G.transitiveClosure.underlyingGraph.IsClique S := by
        have hwalk_clique : ∀ {a b : V} (w : G.DirWalk a b),
            ∀ ⦃x y : V⦄, x ∈ w.support → y ∈ w.support → x ≠ y →
              G.transitiveClosure.underlyingGraph.Adj x y := by
          intro a b w
          induction w with
          | nil =>
            intro x y hx hy hxy
            simp only [MixedGraph.DirWalk.support_nil, List.mem_singleton] at hx hy
            exact (hxy (hx.trans hy.symm)).elim
          | @cons a m_v b ham rest ih =>
            intro x y hx hy hxy
            simp only [MixedGraph.DirWalk.support_cons, List.mem_cons] at hx hy
            have hhead_reach : ∀ {z : V}, z ∈ rest.support → Relation.TransGen G.Arc a z := by
              intro z hz
              obtain ⟨r₁, _, _⟩ := MixedGraph.DirWalk.mem_support_split rest hz
              rcases r₁ with _ | ⟨hstep, r₁'⟩
              · exact .single ham
              · exact Relation.TransGen.head ham
                  (MixedGraph.DirWalk.transGen_of_pos_length (.cons hstep r₁') (Nat.succ_pos _))
            rcases hx with rfl | hxr
            · rcases hy with rfl | hyr
              · exact (hxy rfl).elim
              · exact Or.inr (Or.inl ⟨hxy, hhead_reach hyr⟩)
            · rcases hy with rfl | hyr
              · exact Or.inr (Or.inr ⟨hxy.symm, hhead_reach hxr⟩)
              · exact ih hxr hyr hxy
        intro x hx y hy hxy
        exact hwalk_clique p hx hy hxy
      have hcl_fin : G.transitiveClosure.underlyingGraph.IsClique (p.support.toFinset : Set V) := by
        intro x hx y hy hxy
        exact hcl (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy) hxy
      have hcard_le :=
        G.transitiveClosure.underlyingGraph.hasTreewidthLe_treewidth.card_le_of_isClique hcl_fin
      have hScard : p.support.toFinset.card = p.length + 1 := by
        rw [List.card_toFinset, hp.dedup, p.length_support]
      rw [MixedGraph.treewidth_eq_underlying]
      omega
    -- (3) `maxrank(G) ≤ 2 ^ td(G) - 2`:
    have h3 : G.maxrank ≤ 2 ^ G.treedepth - 2 := by
      obtain ⟨parent, hTF⟩ := exists_isTreedepthForestLe_simpleGraphTreedepth G.underlyingGraph
      have hlen_bound := path_support_length_le_two_pow_treedepth hTF p.toUnderlyingWalk
        hp.toUnderlyingIsPath
      rw [MixedGraph.DirWalk.support_toUnderlyingWalk, p.length_support, hlen] at hlen_bound
      change _ ≤ 2 ^ G.treedepth at hlen_bound
      omega
    -- (4) `maxrank(G) ≤ 2 * vc(G)`:
    have h4 : G.maxrank ≤ 2 * G.vertexCoverNum := by
      obtain ⟨C, hC_card, hC_cov⟩ := G.underlyingGraph.vertexCoverNum_exists
      have hvc_eq : G.vertexCoverNum = C.ncard := by
        rw [MixedGraph.vertexCoverNum_eq_underlying]
        rw [← hC_card, Set.ncard_def]
      -- By two-step induction along `p.toUnderlyingWalk`, `p.length ≤ 2 * (C ∩ supp).ncard`:
      suffices ∀ {a b : V} (w : G.underlyingGraph.Walk a b), w.support.Nodup →
          w.length ≤ 2 * (C ∩ {x | x ∈ w.support}).ncard by
        have hw := this p.toUnderlyingWalk (by
          rw [MixedGraph.DirWalk.support_toUnderlyingWalk]; exact hp)
        have hlen_w : p.toUnderlyingWalk.length = p.length := by
          have hs := congrArg List.length (MixedGraph.DirWalk.support_toUnderlyingWalk p)
          rw [SimpleGraph.Walk.length_support, p.length_support] at hs
          omega
        have hsub : (C ∩ {x | x ∈ p.toUnderlyingWalk.support}).ncard ≤ C.ncard :=
          Set.ncard_le_ncard Set.inter_subset_left C.toFinite
        omega
      intro a b w
      suffices ∀ (n : ℕ) {x y : V} (q : G.underlyingGraph.Walk x y),
          q.length = n → q.support.Nodup →
          q.length ≤ 2 * (C ∩ {z | z ∈ q.support}).ncard from
        fun hnd ↦ this w.length w rfl hnd
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ihn =>
        intro x y q hqn hqnd
        cases q with
        | nil => simp
        | @cons x m1 y hxm1 q1 =>
          cases q1 with
          | nil =>
            rcases hC_cov hxm1 with hxC | hmC
            · have hp1 : 1 ≤ (C ∩ {z | z ∈ [x, y]}).ncard :=
                Set.ncard_pos (C.toFinite.inter_of_left _) |>.mpr ⟨x, hxC, by simp⟩
              simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil,
                SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil]
              omega
            · have hp1 : 1 ≤ (C ∩ {z | z ∈ [x, y]}).ncard :=
                Set.ncard_pos (C.toFinite.inter_of_left _) |>.mpr ⟨y, hmC, by simp⟩
              simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil,
                SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil]
              omega
          | @cons _ m2 _ hm12 q2 =>
            simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons,
              not_or] at hqnd
            have hq2 := ihn q2.length (by subst hqn; simp) q2 rfl hqnd.2.2
            obtain ⟨w₀, hw₀C, hw₀_ab⟩ : ∃ w₀ ∈ C, w₀ = x ∨ w₀ = m1 := by
              rcases hC_cov hxm1 with hxC | hmC
              · exact ⟨x, hxC, Or.inl rfl⟩
              · exact ⟨m1, hmC, Or.inr rfl⟩
            have hw₀_not : w₀ ∉ C ∩ {z | z ∈ q2.support} := by
              rintro ⟨_, hmem⟩
              rcases hw₀_ab with rfl | rfl
              · exact hqnd.1.2 hmem
              · exact hqnd.2.1 hmem
            have hsub : insert w₀ (C ∩ {z | z ∈ q2.support}) ⊆
                C ∩ {z | z ∈ x :: m1 :: q2.support} := by
              intro z hz
              rcases Set.mem_insert_iff.mp hz with rfl | ⟨hzC, hzq2⟩
              · exact ⟨hw₀C, by rcases hw₀_ab with rfl | rfl <;> simp⟩
              · exact ⟨hzC, List.mem_cons_of_mem x (List.mem_cons_of_mem m1 hzq2)⟩
            have hnc := Set.ncard_le_ncard hsub (C.toFinite.inter_of_left _)
            rw [Set.ncard_insert_of_notMem hw₀_not (C.toFinite.inter_of_left _)] at hnc
            simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.support_cons]
            omega
    exact ⟨fun _ ↦ h1, h2, h3, h4⟩
  · have _ : IsEmpty V := not_nonempty_iff.mp hne
    exact ⟨fun h ↦ (hne h).elim, by simp, by simp, by simp⟩

/-! ### 5. Corollary 15 (`cor:chi-bounds`, `paper.tex:717–721, 1263–1282`) -/

/-- Exact vertex-cover chromatic bound (`paper.tex:720, 1268–1272`): for every finite acyclic
mixed graph `G`, `G.chromaticNumber ≤ 2 * G.vertexCoverNum + 1`. -/
theorem chromaticNumber_le_two_mul_vertexCoverNum_add_one {V : Type*} [Finite V]
    (G : MixedGraph V) (hG : G.IsAcyclic) :
    G.chromaticNumber ≤ 2 * G.vertexCoverNum + 1 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [hG.chromaticNumber_le_iff]
  obtain ⟨C, hC_card, hC_cov⟩ := G.underlyingGraph.vertexCoverNum_exists
  let m := G.vertexCoverNum
  have hm_eq : Nat.card C = m := by
    have h1 : C.ncard = m := by
      unfold m; rw [MixedGraph.vertexCoverNum_eq_underlying]
      rw [← hC_card, Set.ncard_def]
    rwa [← Nat.card_coe_set_eq] at h1
  -- Color `G⁺[C]` properly with `m` colors `{0, …, m - 1}`:
  have hcolC : (G.transitiveClosure.induce C).Colorable m := by
    rw [← hm_eq]
    exact hG.transitiveClosure.induce C |>.colorable_card
  obtain ⟨cC⟩ := hcolC
  let _ : Fintype C := Fintype.ofFinite C
  let inMax (v : V) : ℕ :=
    Finset.sup (Finset.univ.filter fun u : C ↦ G.Arc u.1 v) (fun u ↦ (cC.color u).1 + 1)
  have hinMax_le : ∀ v : V, inMax v ≤ m := fun v ↦
    Finset.sup_le fun u _ ↦ (cC.color u).2
  let colVal (v : V) : ℕ :=
    if hv : v ∈ C then 2 * (cC.color ⟨v, hv⟩).1 + 1 else 2 * inMax v
  have hcol_lt : ∀ v : V, colVal v < 2 * m + 1 := by
    intro v
    dsimp only [colVal]
    split_ifs with hv
    · have := (cC.color ⟨v, hv⟩).2; omega
    · have := hinMax_le v; omega
  refine ⟨{
    color := fun v ↦ ⟨colVal v, hcol_lt v⟩
    valid_edge := fun {u v} he heq ↦ ?_
    valid_arc := fun {u v} ha ↦ ?_ }⟩
  · have hval : colVal u = colVal v := congrArg Fin.val heq
    have hadjU : G.underlyingGraph.Adj u v := Or.inl he
    by_cases hu : u ∈ C
    · by_cases hv : v ∈ C
      · simp only [colVal, hu, hv, ↓reduceDIte] at hval
        have hc_eq : cC.color ⟨u, hu⟩ = cC.color ⟨v, hv⟩ := Fin.ext (by omega)
        -- In `G⁺[C]`, `u` and `v` are joined by an edge or an arc!
        have hu_ne_v : (⟨u, hu⟩ : C) ≠ ⟨v, hv⟩ := fun h ↦ he.ne (congrArg Subtype.val h)
        by_cases h1 : Relation.TransGen G.Arc u v
        · exact (Fin.ne_of_lt (cC.valid_arc (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) ⟨he.ne, h1⟩)) hc_eq
        · by_cases h2 : Relation.TransGen G.Arc v u
          · exact (Fin.ne_of_lt
              (cC.valid_arc (u := ⟨v, hv⟩) (v := ⟨u, hu⟩) ⟨he.ne.symm, h2⟩)) hc_eq.symm
          · exact cC.valid_edge (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) ⟨he, h1, h2⟩ hc_eq
      · simp only [colVal, hu, hv, ↓reduceDIte] at hval
        omega
    · have hv : v ∈ C := (hC_cov hadjU).resolve_left hu
      simp only [colVal, hu, hv, ↓reduceDIte] at hval
      omega
  · change colVal u < colVal v
    have hadjU : G.underlyingGraph.Adj u v := Or.inr (Or.inl ha)
    by_cases hu : u ∈ C
    · by_cases hv : v ∈ C
      · simp only [colVal, hu, hv, ↓reduceDIte]
        have hlt : (cC.color ⟨u, hu⟩).1 < (cC.color ⟨v, hv⟩).1 :=
          cC.valid_arc (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) ⟨ha.ne, .single ha⟩
        omega
      · simp only [colVal, hu, hv, ↓reduceDIte]
        have hmem_u : (⟨u, hu⟩ : C) ∈ Finset.univ.filter (fun w : C ↦ G.Arc w.1 v) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
        have hle : (cC.color ⟨u, hu⟩).1 + 1 ≤ inMax v :=
          Finset.le_sup (f := fun w : C ↦ (cC.color w).1 + 1) hmem_u
        omega
    · have hv : v ∈ C := (hC_cov hadjU).resolve_left hu
      simp only [colVal, hu, hv, ↓reduceDIte]
      have hsup_le : inMax u ≤ (cC.color ⟨v, hv⟩).1 := by
        refine Finset.sup_le fun w hw ↦ ?_
        have hwu : G.Arc w.1 u := (Finset.mem_filter.mp hw).2
        have htr : Relation.TransGen G.Arc w.1 v :=
          Relation.TransGen.head hwu (.single ha)
        have hne_wv : w.1 ≠ v := fun heq ↦
          MixedGraph.isAcyclic_iff_irrefl_transGen.mp hG v (heq ▸ htr)
        have hlt : (cC.color w).1 < (cC.color ⟨v, hv⟩).1 :=
          cC.valid_arc (u := w) (v := ⟨v, hv⟩) ⟨hne_wv, htr⟩
        omega
      omega

/-- **Corollary 15 (`\label{cor:chi-bounds}`, `paper.tex:717–721`)**: `χ` is upper-bounded by
`tw⁺`, `td`, and `vc`, and every finite acyclic mixed graph `G` satisfies
`χ(G) ≤ 2 * vc(G) + 1`. -/
theorem cor_chi_bounds :
    ParamBounds (tcParam twParam) chiParam ∧
      ParamBounds tdParam chiParam ∧
      ParamBounds vcParam chiParam ∧
      (∀ {V : Type} [Finite V] (G : MixedGraph V),
        G.IsAcyclic → G.chromaticNumber ≤ 2 * G.vertexCoverNum + 1) := by
  refine ⟨?_, ?_, ?_, fun G hG ↦ chromaticNumber_le_two_mul_vertexCoverNum_add_one G hG⟩
  · -- `ParamBounds (tcParam twParam) chiParam` with `f w = (w + 1) * (w + 1)`:
    have hcomp : Computable (fun w : ℕ ↦ (w + 1) * (w + 1)) := by
      have hp : Primrec (fun w : ℕ ↦ (w + 1) * (w + 1)) :=
        Primrec.nat_mul.comp (Primrec.succ.comp Primrec.id) (Primrec.succ.comp Primrec.id)
      exact hp.to_comp
    refine ⟨fun w ↦ (w + 1) * (w + 1), hcomp, fun {V} _ G hG ↦ ?_⟩
    let w := G.transitiveClosure.treewidth
    have hrank_le : G.maxrank ≤ w := (prop_rank_bounds G hG).2.1
    have hlayer_le : ∀ i : ℕ, (G.induce (G.layer i)).underlyingChromaticNumber ≤ w + 1 := by
      intro i
      let _ : Fintype (G.layer i) := Fintype.ofFinite _
      let _ : Fintype V := Fintype.ofFinite V
      -- `U(G[L_i]) = U(G)[L_i] ≤ U(G⁺)[L_i]`, so `tw(U(G[L_i])) ≤ tw(U(G⁺)) = w`!
      have htw_sub : (G.induce (G.layer i)).underlyingGraph.treewidth ≤ w := by
        have hsub : (G.induce (G.layer i)).underlyingGraph ≤
            G.transitiveClosure.underlyingGraph.induce (G.layer i) := by
          intro a b hab
          exact G.underlyingGraph_le_transitiveClosure hab
        have h1 : (G.induce (G.layer i)).underlyingGraph.HasTreewidthLe w := by
          obtain ⟨m, T, X, ⟨hT, hcov, hedge, hfib⟩, hbags⟩ :=
            G.transitiveClosure.underlyingGraph.hasTreewidthLe_treewidth
          refine ⟨m, T, fun t ↦ Subtype.val ⁻¹' X t, ⟨hT, ?_, ?_, ?_⟩, fun t ↦ ?_⟩
          · ext ⟨v, hv⟩
            simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
            have hmem : v ∈ ⋃ t, X t := by rw [hcov]; trivial
            exact Set.mem_iUnion.mp hmem
          · intro u v hadj
            obtain ⟨t, hut, hvt⟩ := hedge (hsub hadj)
            exact ⟨t, hut, hvt⟩
          · intro u
            exact hfib u.1
          · refine ⟨(hbags t).1.preimage Subtype.val_injective.injOn, ?_⟩
            have hle_nc : (Subtype.val ⁻¹' X t : Set (G.layer i)).ncard ≤ (X t).ncard := by
              calc (Subtype.val ⁻¹' X t : Set (G.layer i)).ncard
                  = (Subtype.val '' (Subtype.val ⁻¹' X t : Set (G.layer i))).ncard :=
                    (Set.ncard_image_of_injective _ Subtype.val_injective).symm
                _ ≤ (X t).ncard := Set.ncard_le_ncard (Set.image_preimage_subset _ _) (hbags t).1
            exact hle_nc.trans (hbags t).2
        exact SimpleGraph.treewidth_le_iff.mpr h1
      have hcol : (G.induce (G.layer i)).underlyingGraph.Colorable (w + 1) :=
        (G.induce (G.layer i)).underlyingGraph.colorable_treewidth_add_one.mono (by omega)
      exact ENat.toNat_le_of_le_natCast (SimpleGraph.chromaticNumber_le_iff_colorable.mpr hcol)
    calc G.chromaticNumber
        ≤ ∑ i ∈ Finset.range (G.maxrank + 1),
            (G.induce (G.layer i)).underlyingChromaticNumber := thm_chi_upper_bound G hG
      _ ≤ ∑ _i ∈ Finset.range (G.maxrank + 1), (w + 1) :=
          Finset.sum_le_sum fun i _ ↦ hlayer_le i
      _ = (G.maxrank + 1) * (w + 1) := by simp
      _ ≤ (w + 1) * (w + 1) := Nat.mul_le_mul_right (w + 1) (Nat.add_le_add_right hrank_le 1)
  · -- `ParamBounds tdParam chiParam` with `f d = 2 ^ d * d`:
    have hcomp : Computable (fun d : ℕ ↦ (2 ^ d) * d) := by
      have hp2 : Primrec (fun d : ℕ ↦ 2 ^ d) :=
        Primrec.nat_pow.comp (Primrec.const 2) Primrec.id
      exact (Primrec.nat_mul.comp hp2 Primrec.id).to_comp
    refine ⟨fun d ↦ (2 ^ d) * d, hcomp, fun {V} _ G hG ↦ ?_⟩
    classical
    by_cases hne : Nonempty V
    · have _ : Nonempty V := hne
      let d := G.treedepth
      have hd_pos : 1 ≤ d := by
        obtain ⟨parent, hTF⟩ := exists_isTreedepthForestLe_simpleGraphTreedepth G.underlyingGraph
        exact (self_mem_ancFinset hTF.1 (Classical.arbitrary V)).1
      have hcolG : G.underlyingGraph.Colorable d :=
        colorable_simpleGraphTreedepth G.underlyingGraph
      have hlayer_le : ∀ i : ℕ, (G.induce (G.layer i)).underlyingChromaticNumber ≤ d := by
        intro i
        obtain ⟨c⟩ := hcolG
        have hc_i : (G.induce (G.layer i)).underlyingGraph.Colorable d :=
          ⟨SimpleGraph.Coloring.mk (fun x ↦ c x.1) fun hadj ↦ c.valid hadj⟩
        exact ENat.toNat_le_of_le_natCast (SimpleGraph.chromaticNumber_le_iff_colorable.mpr hc_i)
      have hrank_td : G.maxrank + 1 ≤ 2 ^ d := by
        obtain ⟨u, v, p, hp, hlen⟩ := G.exists_isDirPath_maxrank
        obtain ⟨parent, hTF⟩ := exists_isTreedepthForestLe_simpleGraphTreedepth G.underlyingGraph
        have hb := path_support_length_le_two_pow_treedepth hTF p.toUnderlyingWalk
          hp.toUnderlyingIsPath
        rw [MixedGraph.DirWalk.support_toUnderlyingWalk, p.length_support, hlen] at hb
        change G.maxrank + 1 + 1 ≤ 2 ^ d at hb
        omega
      calc G.chromaticNumber
          ≤ ∑ i ∈ Finset.range (G.maxrank + 1),
              (G.induce (G.layer i)).underlyingChromaticNumber := thm_chi_upper_bound G hG
        _ ≤ ∑ _i ∈ Finset.range (G.maxrank + 1), d := Finset.sum_le_sum fun i _ ↦ hlayer_le i
        _ = (G.maxrank + 1) * d := by simp
        _ ≤ (2 ^ d) * d := Nat.mul_le_mul_right d hrank_td
    · have _ : IsEmpty V := not_nonempty_iff.mp hne
      have hchi0 : G.chromaticNumber = 0 := by
        rw [Nat.eq_zero_of_le_zero ((hG.chromaticNumber_le_iff).mpr ⟨{
          color := isEmptyElim
          valid_edge := fun {u} ↦ isEmptyElim u
          valid_arc := fun {u} ↦ isEmptyElim u }⟩)]
      change G.chromaticNumber ≤ 2 ^ G.treedepth * G.treedepth
      rw [hchi0]
      exact Nat.zero_le _
  · -- `ParamBounds vcParam chiParam` with `f k = 2 * k + 1`:
    have hcomp : Computable (fun k : ℕ ↦ 2 * k + 1) :=
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)).to_comp
    exact ⟨fun k ↦ 2 * k + 1, hcomp,
      fun G hG ↦ chromaticNumber_le_two_mul_vertexCoverNum_add_one G hG⟩

/-- **Tightness of `χ(G) ≤ 2 * vc(G) + 1` (`\label{cor:chi-bounds}`, `paper.tex:1281–1282`)**:
for every `ℓ : ℕ`, the directed path `P_{2ℓ}` (`dirPathMixedGraph (2 * ℓ)`) is acyclic with
`vc(P_{2ℓ}) = ℓ` and `χ(P_{2ℓ}) = 2 * ℓ + 1`. -/
theorem cor_chi_bounds_vc_tight (ℓ : ℕ) :
    let G := dirPathMixedGraph (2 * ℓ)
    G.IsAcyclic ∧ G.vertexCoverNum = ℓ ∧ G.chromaticNumber = 2 * ℓ + 1 := by
  intro G
  have hAcyc : G.IsAcyclic := isAcyclic_dirPathMixedGraph (2 * ℓ)
  have hvc : G.vertexCoverNum = ℓ := by
    -- Odd-index vertices `{i : Fin (2 * ℓ + 1) | i.1 % 2 = 1}` form a vertex cover of size `ℓ`,
    -- and the `ℓ` disjoint edges `{2j, 2j + 1}` lower-bound any vertex cover by `ℓ`!
    let C₀ : Set (Fin (2 * ℓ + 1)) := {i | i.1 % 2 = 1}
    have hcov₀ : G.underlyingGraph.IsVertexCover C₀ := by
      intro u v hadj
      simp only [G, MixedGraph.underlyingGraph_adj, dirPathMixedGraph_edge, dirPathMixedGraph_arc,
        false_or] at hadj
      change u.1 % 2 = 1 ∨ v.1 % 2 = 1
      rcases hadj with h | h <;> omega
    have hcard₀ : C₀.ncard = ℓ := by
      let eqC : Fin ℓ ≃ C₀ :=
        { toFun := fun j ↦ ⟨⟨2 * j.1 + 1, by omega⟩, by change (2 * j.1 + 1) % 2 = 1; omega⟩
          invFun := fun x ↦ ⟨x.1.1 / 2, by have := x.1.2; have hx : x.1.1 % 2 = 1 := x.2; omega⟩
          left_inv := fun j ↦ by ext; dsimp; omega
          right_inv := fun x ↦ by ext; dsimp; have hx : x.1.1 % 2 = 1 := x.2; omega }
      rw [← Nat.card_coe_set_eq, Nat.card_congr eqC.symm, Nat.card_fin]
    obtain ⟨C, hC_enc, hC_cov⟩ := G.underlyingGraph.vertexCoverNum_exists
    have hvc_eq : G.vertexCoverNum = C.ncard := by
      rw [MixedGraph.vertexCoverNum_eq_underlying]
      rw [← hC_enc, Set.ncard_def]
    rw [hvc_eq]
    apply le_antisymm
    · have hle_enc : C.encard ≤ C₀.encard :=
        hC_enc.trans_le hcov₀.vertexCoverNum_le
      have h1 : (C.ncard : ℕ∞) = C.encard := C.toFinite.cast_ncard_eq
      have h2 : (C₀.ncard : ℕ∞) = C₀.encard := C₀.toFinite.cast_ncard_eq
      rw [← h1, ← h2, Nat.cast_le] at hle_enc
      omega
    · -- Inject `Fin ℓ` into `C` by picking whichever of `2j` or `2j + 1` lies in `C`:
      have hex_j : ∀ j : Fin ℓ, ∃ x : C, x.1.1 / 2 = j.1 := by
        intro j
        let a : Fin (2 * ℓ + 1) := ⟨2 * j.1, by omega⟩
        let b : Fin (2 * ℓ + 1) := ⟨2 * j.1 + 1, by omega⟩
        have hadj : G.underlyingGraph.Adj a b :=
          Or.inr (Or.inl (by simp [G, a, b]))
        rcases hC_cov hadj with ha | hb
        · exact ⟨⟨a, ha⟩, by dsimp [a]; omega⟩
        · exact ⟨⟨b, hb⟩, by dsimp [b]; omega⟩
      choose f hf using hex_j
      have hfinj : Injective f := fun j₁ j₂ heq ↦ Fin.ext (by
        have hval := congrArg (fun x : C ↦ x.1.1 / 2) heq
        rw [hf j₁, hf j₂] at hval
        exact hval)
      let _ : Fintype C := Fintype.ofFinite C
      have hle := Fintype.card_le_of_injective f hfinj
      rwa [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at hle
  have hchi : G.chromaticNumber = 2 * ℓ + 1 := by
    apply le_antisymm
    · have hup := chromaticNumber_le_two_mul_vertexCoverNum_add_one G hAcyc
      omega
    · have hp : (dirPathCanonicalWalk (2 * ℓ)).IsDirPath :=
        hAcyc.isDirPath (dirPathCanonicalWalk (2 * ℓ))
      have hrank : 2 * ℓ ≤ G.maxrank := by
        have hle := hp.length_le_inrank.trans (G.inrank_le_maxrank _)
        rwa [length_dirPathCanonicalWalk] at hle
      have hlow := (prop_chi_lower_bounds G hAcyc).2.2 ⟨0⟩
      omega
  exact ⟨hAcyc, hvc, hchi⟩

end Papers.arxiv_2604_15274
