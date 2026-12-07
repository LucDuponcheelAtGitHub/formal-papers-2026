module


/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amitayu Banerjee, Jayabalan Geetha,
   Kanagasabapathi Somasundaram, "Adjacent vertex distinguishing total chromatic number of graph
   products", arXiv:2609.03411v1, https://arxiv.org/abs/2609.03411v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import PaperLib.Combinatorics.EdgeColoring.AvdTotalColoring
public import PaperLib.Combinatorics.EdgeColoring.KernelListColoring
public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import PaperLib.Combinatorics.LatinSquare.Basic
public import Mathlib.Combinatorics.SimpleGraph.VertexCover

/-!
# Preliminaries: Anti-Circulant Latin Squares and Product Graphs (`arXiv:2609.03411`)

Combinatorial and graph-theoretic preliminaries for adjacent-vertex-distinguishing total colorings
of graph products: anti-circulant commutative Latin squares and submatrix row/column distinctness,
König bipartite edge-coloring helpers, and product graph constructions (`skewProd`, `coverProd`,
`combProd`, `induBalaProd`) with vertex-degree and maximum-degree formulas.

## Main declarations

- **Anti-circulant Latin squares**: `antiCirculantEntry`, `isLatinSquare_antiCirculantEntry`,
  `antiCirculantLatinSquare`, `antiCirculantEntry_comm`, `antiCirculantEntry_succ_row`,
  `antiCirculantLatinSquare_transpose`, `antiCirculantIsotopismAddZMod`,
  `antiCirculantLatinSquare_isotopic_add_zmod`, `submatrixRowSet`, `submatrixColSet`,
  `card_submatrixRowSet`, `card_submatrixColSet`, `submatrixRowSet_ne_of_ne`,
  `submatrixColSet_ne_of_ne`, `submatrixRowSet_castLE_ne_of_ne`,
  `submatrixColSet_castLE_ne_of_ne`.
- **König & product graphs**: `IsBipartite.exists_isProperEdgeColoring_maxDegree`,
  `IsBipartite.exists_isProperEdgeColoring_of_maxDegree_le`,
  `IsBipartiteWith.exists_isProperEdgeColoring_of_degree_le`,
  `maxDegree_completeBipartiteGraph_le`, `exists_isProperEdgeColoring_completeBipartite`,
  `exists_isProperEdgeColoring_of_bipartite_edges`, `skewProd`, `degree_skewProd`,
  `maxDegree_skewProd`, `coverProd`, `degree_coverProd_inl`, `degree_coverProd_inr`,
  `degree_coverProd_inl_of_finset`, `degree_coverProd_inr_of_finset`, `maxDegree_coverProd_le`,
  `combProd`, `degree_combProd_of_eq`, `degree_combProd_of_ne`, `degree_combProd`,
  `maxDegree_combProd`, `induBalaProd`, `degree_induBalaProd_inl_inl`,
  `degree_induBalaProd_inl_inr`, `degree_induBalaProd_inr_inl`, `degree_induBalaProd_inr_inr`,
  `maxDegree_induBalaProd`, `maxDegree_induBalaProd_eq`, `maxDegree_boxProd`, `degree_lexProd`,
  `maxDegree_lexProd`.

## Source correspondence

`AVD_total_coloring_of_Product.tex` (`arXiv:2609.03411v1`):
- Section 1.1 Product Graphs (`AVD_total_coloring_of_Product.tex:114-200`): `skewProd`,
  `coverProd`, `combProd`, `induBalaProd`, `maxDegree_boxProd`, `maxDegree_lexProd`.
- Lemma 2.1 (`AVD_total_coloring_of_Product.tex:236-238`): `antiCirculantEntry`,
  `antiCirculantLatinSquare`, `antiCirculantEntry_comm`, `antiCirculantEntry_succ_row`,
  `antiCirculantLatinSquare_transpose`, `antiCirculantLatinSquare_isotopic_add_zmod`.
- Lemma 2.2 (`AVD_total_coloring_of_Product.tex:240-278`): `submatrixRowSet`,
  `submatrixColSet`, `submatrixRowSet_ne_of_ne`, `submatrixColSet_ne_of_ne`,
  `submatrixRowSet_castLE_ne_of_ne`, `submatrixColSet_castLE_ne_of_ne`.
- Theorem 2.3 (`AVD_total_coloring_of_Product.tex:281-283`):
  `IsBipartite.exists_isProperEdgeColoring_maxDegree`,
  `IsBipartite.exists_isProperEdgeColoring_of_maxDegree_le`,
  `IsBipartiteWith.exists_isProperEdgeColoring_of_degree_le`,
  `exists_isProperEdgeColoring_completeBipartite`,
  `exists_isProperEdgeColoring_of_bipartite_edges`.

-/

public section

namespace Papers.arxiv_2609_03411

open LatinSquare SimpleGraph

/-! ### 1. Anti-Circulant Commutative Latin Squares and Submatrix Distinctness -/

section AntiCirculant

/-- The `(i, j)`-entry `(i + j) mod n` of the order-`n` anti-circulant Latin square on `Fin n`. -/
@[expose] def antiCirculantEntry (n : ℕ) (i j : Fin n) : Fin n :=
  ⟨(i.val + j.val) % n, Nat.mod_lt _ i.pos⟩

/-- Definitional unfolding of `LatinSquare.antiCirculantEntry`. -/
lemma antiCirculantEntry_def (n : ℕ) (i j : Fin n) :
    antiCirculantEntry n i j = ⟨(i.val + j.val) % n, Nat.mod_lt _ i.pos⟩ := rfl

@[simp, grind =] lemma antiCirculantEntry_val (n : ℕ) (i j : Fin n) :
    (antiCirculantEntry n i j).val = (i.val + j.val) % n := rfl

/-- Symmetry (commutativity) of `antiCirculantEntry`. -/
theorem antiCirculantEntry_comm (n : ℕ) (i j : Fin n) :
    antiCirculantEntry n i j = antiCirculantEntry n j i := Fin.ext (by simp [Nat.add_comm])

/-- Cyclic-shift property of `antiCirculantEntry`: shifting the row by `1` modulo `n` equals
shifting the column by `1` modulo `n`. -/
theorem antiCirculantEntry_succ_row (n : ℕ) (i j : Fin n) :
    antiCirculantEntry n ⟨(i.val + 1) % n, Nat.mod_lt _ i.pos⟩ j =
      antiCirculantEntry n i ⟨(j.val + 1) % n, Nat.mod_lt _ j.pos⟩ := by
  ext; simp only [antiCirculantEntry_val]
  rw [Nat.add_mod ((i.val + 1) % n), Nat.mod_mod, ← Nat.add_mod,
    Nat.add_mod i.val ((j.val + 1) % n), Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc,
    Nat.add_comm 1 j.val]

/-- `antiCirculantEntry n i j` coincides with `i + j` on `Fin n`. -/
theorem antiCirculantEntry_eq_add {n : ℕ} (i j : Fin n) :
    antiCirculantEntry n i j = i + j := Fin.ext (Fin.val_add i j).symm

/-- The modular addition table `antiCirculantEntry n` is a Latin square on `Fin n`. -/
theorem isLatinSquare_antiCirculantEntry (n : ℕ) : IsLatinSquare (antiCirculantEntry n) := by
  cases n with
  | zero => exact ⟨fun i ↦ i.elim0, fun j ↦ j.elim0⟩
  | succ m =>
    have heq : antiCirculantEntry (m + 1) = (LatinSquare.add (Fin (m + 1)) :
        Fin (m + 1) → Fin (m + 1) → Fin (m + 1)) := by ext i j; exact (Fin.val_add i j).symm
    exact heq ▸ (LatinSquare.add (Fin (m + 1))).isLatinSquare

/-- The bundled anti-circulant commutative Latin square of order `n` on `Fin n`. -/
@[expose] def antiCirculantLatinSquare (n : ℕ) : LatinSquare (Fin n) :=
  ⟨antiCirculantEntry n, (isLatinSquare_antiCirculantEntry n).1,
    (isLatinSquare_antiCirculantEntry n).2⟩

/-- Definitional unfolding of `LatinSquare.antiCirculantLatinSquare`. -/
lemma antiCirculantLatinSquare_def (n : ℕ) :
    antiCirculantLatinSquare n = ⟨antiCirculantEntry n,
      (isLatinSquare_antiCirculantEntry n).1, (isLatinSquare_antiCirculantEntry n).2⟩ := rfl
@[simp, grind =] lemma antiCirculantLatinSquare_apply (n : ℕ) (i j : Fin n) :
    antiCirculantLatinSquare n i j = antiCirculantEntry n i j := rfl

/-- The anti-circulant Latin square equals its own transpose. -/
@[simp] theorem antiCirculantLatinSquare_transpose (n : ℕ) :
    (antiCirculantLatinSquare n).transpose = antiCirculantLatinSquare n := by
  ext i j; exact congrArg Fin.val (antiCirculantEntry_comm n j i)

/-- Explicit isotopism from `antiCirculantLatinSquare n` to `LatinSquare.add (ZMod n)` via
`ZMod.finEquiv n`. -/
@[expose] def antiCirculantIsotopismAddZMod (n : ℕ) [NeZero n] :
    Isotopism (antiCirculantLatinSquare n) (LatinSquare.add (ZMod n)) where
  rowEquiv := (ZMod.finEquiv n).toEquiv; colEquiv := (ZMod.finEquiv n).toEquiv
  symEquiv := (ZMod.finEquiv n).toEquiv
  map_apply i j := by
    simp only [RingEquiv.toEquiv_eq_coe, antiCirculantLatinSquare_apply,
      antiCirculantEntry_eq_add, LatinSquare.add_apply]
    exact map_add (ZMod.finEquiv n) i j

/-- Definitional unfolding of `LatinSquare.antiCirculantIsotopismAddZMod`. -/
lemma antiCirculantIsotopismAddZMod_def (n : ℕ) [NeZero n] :
    antiCirculantIsotopismAddZMod n = ⟨(ZMod.finEquiv n).toEquiv, (ZMod.finEquiv n).toEquiv,
      (ZMod.finEquiv n).toEquiv, (antiCirculantIsotopismAddZMod n).map_apply⟩ := rfl

/-- For nonzero `n`, `antiCirculantLatinSquare n` is isotopic to `LatinSquare.add (ZMod n)`. -/
theorem antiCirculantLatinSquare_isotopic_add_zmod (n : ℕ) [NeZero n] :
    (antiCirculantLatinSquare n).Isotopic (LatinSquare.add (ZMod n)) :=
  ⟨antiCirculantIsotopismAddZMod n⟩

/-- Entries in row `i` across `l` consecutive cyclic columns starting at offset `s₀`. -/
@[expose] def submatrixRowSet (n l s₀ : ℕ) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.image fun j : Fin l ↦ antiCirculantEntry n i ⟨(s₀ + j.val) % n, Nat.mod_lt _ i.pos⟩

/-- Definitional unfolding of `LatinSquare.submatrixRowSet`. -/
lemma submatrixRowSet_def (n l s₀ : ℕ) (i : Fin n) :
    submatrixRowSet n l s₀ i = Finset.univ.image
      fun j : Fin l ↦ antiCirculantEntry n i ⟨(s₀ + j.val) % n, Nat.mod_lt _ i.pos⟩ := rfl
@[simp, grind =] lemma mem_submatrixRowSet_iff {n l s₀ : ℕ} {i x : Fin n} :
    x ∈ submatrixRowSet n l s₀ i ↔
      ∃ j : Fin l, antiCirculantEntry n i ⟨(s₀ + j.val) % n, Nat.mod_lt _ i.pos⟩ = x := by
  simp [submatrixRowSet]

/-- Entries in column `j` across `k` consecutive cyclic rows starting at offset `s₀`. -/
@[expose] def submatrixColSet (n k s₀ : ℕ) (j : Fin n) : Finset (Fin n) :=
  Finset.univ.image fun i : Fin k ↦ antiCirculantEntry n ⟨(s₀ + i.val) % n, Nat.mod_lt _ j.pos⟩ j

/-- Definitional unfolding of `LatinSquare.submatrixColSet`. -/
lemma submatrixColSet_def (n k s₀ : ℕ) (j : Fin n) :
    submatrixColSet n k s₀ j = Finset.univ.image
      fun i : Fin k ↦ antiCirculantEntry n ⟨(s₀ + i.val) % n, Nat.mod_lt _ j.pos⟩ j := rfl
@[simp, grind =] lemma mem_submatrixColSet_iff {n k s₀ : ℕ} {j x : Fin n} :
    x ∈ submatrixColSet n k s₀ j ↔
      ∃ i : Fin k, antiCirculantEntry n ⟨(s₀ + i.val) % n, Nat.mod_lt _ j.pos⟩ j = x := by
  simp [submatrixColSet]

/-- By commutativity of `antiCirculantEntry`, `submatrixColSet` equals `submatrixRowSet`. -/
theorem submatrixColSet_eq_submatrixRowSet (n k s₀ : ℕ) (j : Fin n) :
    submatrixColSet n k s₀ j = submatrixRowSet n k s₀ j := by
  ext x; simp only [mem_submatrixColSet_iff, mem_submatrixRowSet_iff]
  constructor <;> rintro ⟨i, rfl⟩ <;> exact ⟨i, antiCirculantEntry_comm _ _ _⟩

private lemma modEq_fin_imp_eq {n l : ℕ} (hl : l ≤ n) (s₀ : ℕ) {a b : Fin l}
    (h : (s₀ + a.val) % n = (s₀ + b.val) % n) : a = b := by
  have hmod := Nat.ModEq.add_left_cancel' s₀ (show s₀ + a.val ≡ s₀ + b.val [MOD n] from h)
  rw [Nat.ModEq, Nat.mod_eq_of_lt (lt_of_lt_of_le a.isLt hl),
    Nat.mod_eq_of_lt (lt_of_lt_of_le b.isLt hl)] at hmod
  exact Fin.ext hmod

/-- For `l ≤ n`, each row of `l` consecutive cyclic columns has `l` distinct entries. -/
theorem card_submatrixRowSet {n l : ℕ} (hl : l ≤ n) (s₀ : ℕ) (i : Fin n) :
    (submatrixRowSet n l s₀ i).card = l := by
  rw [submatrixRowSet_def, Finset.card_image_of_injective _ (fun j₁ j₂ heq ↦ ?_),
    Finset.card_univ, Fintype.card_fin]
  exact modEq_fin_imp_eq hl s₀ (congrArg Fin.val ((antiCirculantLatinSquare n).row_injective i heq))

/-- For `k ≤ n`, each column of `k` consecutive cyclic rows has `k` distinct entries. -/
theorem card_submatrixColSet {n k : ℕ} (hk : k ≤ n) (s₀ : ℕ) (j : Fin n) :
    (submatrixColSet n k s₀ j).card = k := by
  rw [submatrixColSet_eq_submatrixRowSet, card_submatrixRowSet hk s₀ j]

/-- Distinct rows of any contiguous `l`-column cyclic submatrix (`0 < l < n`) contain distinct
entry sets. -/
theorem submatrixRowSet_ne_of_ne {n l : ℕ} (hl0 : 0 < l) (hln : l < n) (s₀ : ℕ)
    {p q : Fin n} (hpq : p ≠ q) : submatrixRowSet n l s₀ p ≠ submatrixRowSet n l s₀ q := by
  intro heq
  obtain ⟨j, hj⟩ := mem_submatrixRowSet_iff.mp (heq ▸ mem_submatrixRowSet_iff.mpr ⟨⟨0, hl0⟩, rfl⟩)
  have hmod : q.val + (s₀ + j.val) ≡ p.val + s₀ [MOD n] := by
    have hval := congrArg Fin.val hj; simp only [antiCirculantEntry_val, add_zero] at hval
    change (q.val + (s₀ + j.val)) % n = (p.val + s₀) % n
    rwa [Nat.add_mod q.val, Nat.mod_mod, ← Nat.add_mod,
      Nat.add_mod p.val, Nat.mod_mod, ← Nat.add_mod] at hval
  have hj_pos : 0 < j.val := by
    by_contra hj0
    rw [show j.val = 0 by omega, add_zero] at hmod
    have hpq_mod := Nat.ModEq.add_right_cancel' s₀ hmod
    rw [Nat.ModEq, Nat.mod_eq_of_lt q.isLt, Nat.mod_eq_of_lt p.isLt] at hpq_mod
    exact hpq (Fin.ext hpq_mod.symm)
  let x₁ : Fin n := antiCirculantEntry n q ⟨(s₀ + l) % n, Nat.mod_lt _ q.pos⟩
  have hx₁_p : x₁ ∈ submatrixRowSet n l s₀ p := by
    refine mem_submatrixRowSet_iff.mpr ⟨⟨l - j.val, by omega⟩, Fin.ext ?_⟩
    simp only [x₁, antiCirculantEntry_val]
    have h1 : p.val + (s₀ + (l - j.val)) % n ≡ q.val + (s₀ + l) [MOD n] :=
      ((Nat.mod_modEq _ _).add_left _).trans (by
        rw [show p.val + (s₀ + (l - j.val)) = (p.val + s₀) + (l - j.val) by omega]
        exact (hmod.symm.add_right _).trans (by
          rw [show q.val + (s₀ + j.val) + (l - j.val) = q.val + (s₀ + l) by omega]))
    exact h1.trans ((Nat.mod_modEq _ _).symm.add_left _)
  have hx₁_q : x₁ ∉ submatrixRowSet n l s₀ q := fun hmem ↦ by
    obtain ⟨j₁, hj₁⟩ := mem_submatrixRowSet_iff.mp hmem
    have hmeq : (⟨j₁.val, lt_trans j₁.isLt hln⟩ : Fin n) = ⟨l, hln⟩ := modEq_fin_imp_eq le_rfl
      s₀ (congrArg Fin.val ((antiCirculantLatinSquare n).row_injective q hj₁))
    have : j₁.val = l := congrArg Fin.val hmeq; omega
  exact hx₁_q (heq ▸ hx₁_p)

/-- Distinct rows among the first `k` rows of a contiguous `l`-column cyclic submatrix
(`0 < l < n`, `k ≤ n`) contain distinct entry sets. -/
theorem submatrixRowSet_castLE_ne_of_ne {n k l : ℕ} (hkn : k ≤ n) (hl0 : 0 < l) (hln : l < n)
    (s₀ : ℕ) {p q : Fin k} (hpq : p ≠ q) :
    submatrixRowSet n l s₀ (Fin.castLE hkn p) ≠ submatrixRowSet n l s₀ (Fin.castLE hkn q) :=
  submatrixRowSet_ne_of_ne hl0 hln s₀ ((Fin.castLE_injective hkn).ne hpq)

/-- Distinct columns of any contiguous `k`-row cyclic submatrix (`0 < k < n`) contain distinct
entry sets. -/
theorem submatrixColSet_ne_of_ne {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) (s₀ : ℕ)
    {p q : Fin n} (hpq : p ≠ q) : submatrixColSet n k s₀ p ≠ submatrixColSet n k s₀ q := by
  rw [submatrixColSet_eq_submatrixRowSet, submatrixColSet_eq_submatrixRowSet]
  exact submatrixRowSet_ne_of_ne hk0 hkn s₀ hpq

/-- Distinct columns among the first `l` columns of a contiguous `k`-row cyclic submatrix
(`0 < k < n`, `l ≤ n`) contain distinct entry sets. -/
theorem submatrixColSet_castLE_ne_of_ne {n k l : ℕ} (hln : l ≤ n) (hk0 : 0 < k) (hkn : k < n)
    (s₀ : ℕ) {p q : Fin l} (hpq : p ≠ q) :
    submatrixColSet n k s₀ (Fin.castLE hln p) ≠ submatrixColSet n k s₀ (Fin.castLE hln q) :=
  submatrixColSet_ne_of_ne hk0 hkn s₀ ((Fin.castLE_injective hln).ne hpq)

end AntiCirculant

/-! ### 2. König's Edge-Coloring Theorem Helpers -/

section KonigHelpers

/-- Exact equality form of Kőnig's Theorem (`χ'(G) = Δ(G)`, i.e. `G.IsClassOne`): every finite
bipartite simple graph `G` is Class 1. -/
theorem IsBipartite.isClassOne {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h : G.IsBipartite) : G.IsClassOne :=
  isClassOne_iff_colorable.mpr h.colorable_lineGraph_maxDegree

/-- Every finite bipartite simple graph `G` admits a proper `G.maxDegree`-edge coloring. -/
theorem IsBipartite.exists_isProperEdgeColoring_maxDegree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h : G.IsBipartite) :
    ∃ c : G.EdgeLabeling (Fin G.maxDegree), G.IsProperEdgeColoring c :=
  colorable_lineGraph_iff_exists_isProperEdgeColoring.mp h.colorable_lineGraph_maxDegree

/-- Every finite bipartite simple graph `G` with `G.maxDegree ≤ M` admits a proper `M`-edge
coloring. -/
theorem IsBipartite.exists_isProperEdgeColoring_of_maxDegree_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h : G.IsBipartite) {M : ℕ}
    (hM : G.maxDegree ≤ M) : ∃ c : G.EdgeLabeling (Fin M), G.IsProperEdgeColoring c := by
  obtain ⟨c, hc⟩ := IsBipartite.exists_isProperEdgeColoring_maxDegree h
  exact ⟨c.compRight (Fin.castLE hM), hc.compRight_of_injective (Fin.castLE_injective hM)⟩

/-- Any finite graph with bipartition `(A, B)` and all degrees at most `M` admits a proper `M`-edge
coloring. -/
theorem IsBipartiteWith.exists_isProperEdgeColoring_of_degree_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Set V} (h : G.IsBipartiteWith A B)
    {M : ℕ} (hdeg : ∀ v, G.degree v ≤ M) : ∃ c : G.EdgeLabeling (Fin M), G.IsProperEdgeColoring c :=
  IsBipartite.exists_isProperEdgeColoring_of_maxDegree_le h.isBipartite
    (G.maxDegree_le_of_forall_degree_le M hdeg)

/-- The maximum degree of `completeBipartiteGraph A B` is at most
`max (Fintype.card A) (Fintype.card B)`. -/
theorem maxDegree_completeBipartiteGraph_le (A B : Type*) [Fintype A] [Fintype B]
    [DecidableRel (completeBipartiteGraph A B).Adj] :
    (completeBipartiteGraph A B).maxDegree ≤ max (Fintype.card A) (Fintype.card B) := by
  classical
  refine maxDegree_le_of_forall_degree_le _ _ fun v ↦ ?_
  cases v with
  | inl a =>
    have heq : (completeBipartiteGraph A B).neighborFinset (.inl a) =
        Finset.univ.map Function.Embedding.inr := by ext (x | y) <;> simp
    rw [← card_neighborFinset_eq_degree, heq]; simp
  | inr b =>
    have heq : (completeBipartiteGraph A B).neighborFinset (.inr b) =
        Finset.univ.map Function.Embedding.inl := by ext (x | y) <;> simp
    rw [← card_neighborFinset_eq_degree, heq]; simp

/-- Any finite complete bipartite graph admits a proper edge coloring with
`max (Fintype.card A) (Fintype.card B)` colors. -/
theorem exists_isProperEdgeColoring_completeBipartite (A B : Type*) [Fintype A] [Fintype B] :
    ∃ c : (completeBipartiteGraph A B).EdgeLabeling (Fin (max (Fintype.card A) (Fintype.card B))),
      (completeBipartiteGraph A B).IsProperEdgeColoring c := by
  classical
  exact IsBipartite.exists_isProperEdgeColoring_of_maxDegree_le
    (SimpleGraph.IsBipartite.completeBipartiteGraph A B)
    (maxDegree_completeBipartiteGraph_le A B)

/-- Any simple graph on `A ⊕ B` having edges only between `Sum.inl` and `Sum.inr` and degrees at
most `M` admits a proper `M`-edge coloring. -/
theorem exists_isProperEdgeColoring_of_bipartite_edges {A B : Type*} [Fintype A] [Fintype B]
    {G : SimpleGraph (A ⊕ B)} [DecidableRel G.Adj]
    (h_inl : ∀ a₁ a₂ : A, ¬ G.Adj (.inl a₁) (.inl a₂))
    (h_inr : ∀ b₁ b₂ : B, ¬ G.Adj (.inr b₁) (.inr b₂))
    {M : ℕ} (hdeg : ∀ v, G.degree v ≤ M) :
    ∃ c : G.EdgeLabeling (Fin M), G.IsProperEdgeColoring c := by
  have hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) := by
    refine ⟨Set.disjoint_left.mpr fun _ ⟨_, ha⟩ ⟨_, hb⟩ ↦ Sum.inl_ne_inr (ha.trans hb.symm), ?_⟩
    rintro (a₁ | b₁) (a₂ | b₂) hadj
    · exact (h_inl a₁ a₂ hadj).elim
    · exact Or.inl ⟨⟨a₁, rfl⟩, ⟨b₂, rfl⟩⟩
    · exact Or.inr ⟨⟨b₁, rfl⟩, ⟨a₂, rfl⟩⟩
    · exact (h_inr b₁ b₂ hadj).elim
  exact IsBipartiteWith.exists_isProperEdgeColoring_of_degree_le hbip hdeg

end KonigHelpers

/-! ### 3. Product Graphs: Skew, Cover, Comb, and Indu--Bala Products -/

section SkewProd

variable {V W : Type*}

/-- The *skew product* `G.skewProd H` ($G \Delta H$) on `V × W`: `(g, h)` and `(g', h')` are
adjacent iff `(g = g' ∨ G.Adj g g') ∧ H.Adj h h'`. -/
@[expose] def skewProd (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V × W) where
  Adj x y := (x.1 = y.1 ∨ G.Adj x.1 y.1) ∧ H.Adj x.2 y.2
  symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.imp Eq.symm G.adj_symm, H.adj_symm h2⟩⟩
  loopless := ⟨fun x ⟨_, h2⟩ ↦ H.loopless.irrefl x.2 h2⟩

/-- Definitional unfolding of adjacency in `skewProd`. -/
lemma skewProd_def (G : SimpleGraph V) (H : SimpleGraph W) (x y : V × W) :
    (skewProd G H).Adj x y = ((x.1 = y.1 ∨ G.Adj x.1 y.1) ∧ H.Adj x.2 y.2) := rfl
@[simp, grind =] lemma skewProd_adj {G : SimpleGraph V} {H : SimpleGraph W} {x y : V × W} :
    (skewProd G H).Adj x y ↔ (x.1 = y.1 ∨ G.Adj x.1 y.1) ∧ H.Adj x.2 y.2 := Iff.rfl

/-- Decidability of adjacency in `skewProd G H`. -/
instance instDecidableRelSkewProdAdj (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableEq V] [DecidableRel G.Adj] [DecidableRel H.Adj] :
    DecidableRel (skewProd G H).Adj :=
  fun x y ↦ inferInstanceAs <| Decidable ((x.1 = y.1 ∨ G.Adj x.1 y.1) ∧ H.Adj x.2 y.2)

/-- Open neighborhood of `p` in `skewProd G H`. -/
theorem neighborSet_skewProd (G : SimpleGraph V) (H : SimpleGraph W) (p : V × W) :
    (skewProd G H).neighborSet p = insert p.1 (G.neighborSet p.1) ×ˢ H.neighborSet p.2 := by
  ext ⟨g', h'⟩; simp [mem_neighborSet, eq_comm]

/-- Exact vertex degree formula in `skewProd G H`. -/
theorem degree_skewProd (G : SimpleGraph V) (H : SimpleGraph W) (g : V) (h : W)
    [Fintype (G.neighborSet g)] [Fintype (H.neighborSet h)]
    [Fintype ((skewProd G H).neighborSet (g, h))] :
    (skewProd G H).degree (g, h) = (1 + G.degree g) * H.degree h := by
  classical
  have heq : (skewProd G H).neighborFinset (g, h) =
      insert g (G.neighborFinset g) ×ˢ H.neighborFinset h := by ext ⟨g', h'⟩; simp [eq_comm]
  rw [← card_neighborFinset_eq_degree, heq, Finset.card_product,
    Finset.card_insert_of_notMem (G.notMem_neighborFinset_self g),
    card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, Nat.add_comm 1]

/-- Exact maximum degree formula for `skewProd G H` on nonempty finite vertex types. -/
theorem maxDegree_skewProd [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (skewProd G H).Adj] :
    (skewProd G H).maxDegree = H.maxDegree + G.maxDegree * H.maxDegree := by
  refine le_antisymm (maxDegree_le_of_forall_degree_le _ _ fun ⟨g, h⟩ ↦ ?_) ?_
  · rw [degree_skewProd, Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add (H.degree_le_maxDegree h)
      (Nat.mul_le_mul (G.degree_le_maxDegree g) (H.degree_le_maxDegree h))
  · obtain ⟨g₀, hg₀⟩ := G.exists_maximal_degree_vertex
    obtain ⟨h₀, hh₀⟩ := H.exists_maximal_degree_vertex
    have hle := (skewProd G H).degree_le_maxDegree (g₀, h₀)
    rwa [degree_skewProd, ← hg₀, ← hh₀, Nat.add_mul, Nat.one_mul] at hle

end SkewProd

section CoverProd

variable {V W : Type*}

/-- The *cover product* `G.coverProd H vcG vcH` ($G \circledast H$) on `V ⊕ W` with vertex covers
`vcG : Set V` and `vcH : Set W`: preserves edges inside `G` and `H` and joins `vcG` to `vcH`. -/
@[expose] def coverProd (G : SimpleGraph V) (H : SimpleGraph W) (vcG : Set V) (vcH : Set W) :
    SimpleGraph (V ⊕ W) where
  Adj x y := match x, y with
    | .inl u, .inl v => G.Adj u v | .inr u, .inr v => H.Adj u v
    | .inl u, .inr v => u ∈ vcG ∧ v ∈ vcH | .inr v, .inl u => v ∈ vcH ∧ u ∈ vcG
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> simp_all [G.adj_comm, H.adj_comm]⟩
  loopless := ⟨fun x h ↦ by cases x with
    | inl u => exact G.loopless.irrefl u h | inr v => exact H.loopless.irrefl v h⟩

/-- Definitional unfolding of adjacency in `coverProd`. -/
lemma coverProd_def (G : SimpleGraph V) (H : SimpleGraph W) (vcG : Set V) (vcH : Set W) :
    (coverProd G H vcG vcH).Adj = fun x y ↦ match x, y with
      | .inl u, .inl v => G.Adj u v | .inr u, .inr v => H.Adj u v
      | .inl u, .inr v => u ∈ vcG ∧ v ∈ vcH | .inr v, .inl u => v ∈ vcH ∧ u ∈ vcG := rfl
@[simp, grind =] lemma coverProd_adj_inl_inl {G : SimpleGraph V} {H : SimpleGraph W}
    {vcG : Set V} {vcH : Set W} {u v : V} :
    (coverProd G H vcG vcH).Adj (.inl u) (.inl v) ↔ G.Adj u v := Iff.rfl
@[simp, grind =] lemma coverProd_adj_inr_inr {G : SimpleGraph V} {H : SimpleGraph W}
    {vcG : Set V} {vcH : Set W} {u v : W} :
    (coverProd G H vcG vcH).Adj (.inr u) (.inr v) ↔ H.Adj u v := Iff.rfl
@[simp, grind =] lemma coverProd_adj_inl_inr {G : SimpleGraph V} {H : SimpleGraph W}
    {vcG : Set V} {vcH : Set W} {u : V} {v : W} :
    (coverProd G H vcG vcH).Adj (.inl u) (.inr v) ↔ u ∈ vcG ∧ v ∈ vcH := Iff.rfl
@[simp, grind =] lemma coverProd_adj_inr_inl {G : SimpleGraph V} {H : SimpleGraph W}
    {vcG : Set V} {vcH : Set W} {v : W} {u : V} :
    (coverProd G H vcG vcH).Adj (.inr v) (.inl u) ↔ v ∈ vcH ∧ u ∈ vcG := Iff.rfl

/-- Decidability of adjacency in `coverProd G H vcG vcH`. -/
instance instDecidableRelCoverProdAdj (G : SimpleGraph V) (H : SimpleGraph W)
    (vcG : Set V) (vcH : Set W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidablePred (· ∈ vcG)] [DecidablePred (· ∈ vcH)] :
    DecidableRel (coverProd G H vcG vcH).Adj
  | .inl u, .inl v => decidable_of_iff' (G.Adj u v) coverProd_adj_inl_inl
  | .inr u, .inr v => decidable_of_iff' (H.Adj u v) coverProd_adj_inr_inr
  | .inl u, .inr v => decidable_of_iff' (u ∈ vcG ∧ v ∈ vcH) coverProd_adj_inl_inr
  | .inr v, .inl u => decidable_of_iff' (v ∈ vcH ∧ u ∈ vcG) coverProd_adj_inr_inl

private def coverProdSwapEquiv (G : SimpleGraph V) (H : SimpleGraph W)
    (vcG : Set V) (vcH : Set W) (w : W) :
    (coverProd G H vcG vcH).neighborSet (.inr w) ≃
      (coverProd H G vcH vcG).neighborSet (.inl w) where
  toFun := fun ⟨x, hx⟩ ↦ ⟨Equiv.sumComm V W x, by cases x <;> simp_all [and_comm]⟩
  invFun := fun ⟨x, hx⟩ ↦ ⟨Equiv.sumComm W V x, by cases x <;> simp_all [and_comm]⟩
  left_inv := fun ⟨x, _⟩ ↦ by cases x <;> rfl
  right_inv := fun ⟨x, _⟩ ↦ by cases x <;> rfl

/-- Degree of a left-summand vertex `Sum.inl u` in `coverProd G H vcG vcH`. -/
theorem degree_coverProd_inl (G : SimpleGraph V) (H : SimpleGraph W)
    (vcG : Set V) (vcH : Set W) (u : V) [DecidablePred (· ∈ vcG)]
    [Fintype (G.neighborSet u)] [Fintype vcH]
    [Fintype ((coverProd G H vcG vcH).neighborSet (.inl u))] :
    (coverProd G H vcG vcH).degree (.inl u) =
      G.degree u + if u ∈ vcG then vcH.toFinset.card else 0 := by
  classical
  let L : Finset (V ⊕ W) := (G.neighborFinset u).map Function.Embedding.inl
  by_cases hu : u ∈ vcG
  · let R : Finset (V ⊕ W) := vcH.toFinset.map Function.Embedding.inr
    have hdisj : Disjoint L R := Finset.disjoint_left.mpr fun _ hL hR ↦ by
      obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hL; obtain ⟨_, _, hw⟩ := Finset.mem_map.mp hR
      exact Sum.inl_ne_inr hw.symm
    have heq : (coverProd G H vcG vcH).neighborFinset (.inl u) = L.disjUnion R hdisj := by
      ext (v | w) <;> simp [L, R, hu, mem_neighborFinset]
    rw [← card_neighborFinset_eq_degree, heq, Finset.card_disjUnion]
    simp [L, R, card_neighborFinset_eq_degree, hu]
  · have heq : (coverProd G H vcG vcH).neighborFinset (.inl u) = L := by
      ext (v | w) <;> simp [L, hu, mem_neighborFinset]
    rw [← card_neighborFinset_eq_degree, heq]; simp [L, hu, card_neighborFinset_eq_degree]

/-- Degree of a right-summand vertex `Sum.inr w` in `coverProd G H vcG vcH`. -/
theorem degree_coverProd_inr (G : SimpleGraph V) (H : SimpleGraph W)
    (vcG : Set V) (vcH : Set W) (w : W) [DecidablePred (· ∈ vcH)]
    [Fintype (H.neighborSet w)] [Fintype vcG]
    [Fintype ((coverProd G H vcG vcH).neighborSet (.inr w))] :
    (coverProd G H vcG vcH).degree (.inr w) =
      H.degree w + if w ∈ vcH then vcG.toFinset.card else 0 := by
  let e := coverProdSwapEquiv G H vcG vcH w
  let _ : Fintype ((coverProd H G vcH vcG).neighborSet (.inl w)) := Fintype.ofEquiv _ e
  rw [← card_neighborSet_eq_degree, Fintype.card_congr e, card_neighborSet_eq_degree,
    degree_coverProd_inl]

/-- `Finset`-card form of `degree_coverProd_inl` when `vcH` is backed by `vcHFin : Finset W`. -/
theorem degree_coverProd_inl_of_finset (G : SimpleGraph V) (H : SimpleGraph W)
    (vcG : Set V) {vcH : Set W} (vcHFin : Finset W) (hvcH : (vcHFin : Set W) = vcH)
    (u : V) [DecidablePred (· ∈ vcG)] [Fintype (G.neighborSet u)]
    [Fintype ((coverProd G H vcG vcH).neighborSet (.inl u))] :
    (coverProd G H vcG vcH).degree (.inl u) = G.degree u + if u ∈ vcG then vcHFin.card else 0 := by
  classical
  have : Fintype vcH := hvcH ▸ inferInstanceAs (Fintype vcHFin)
  rw [degree_coverProd_inl G H vcG vcH u]; subst hvcH; simp

/-- `Finset`-card form of `degree_coverProd_inr` when `vcG` is backed by `vcGFin : Finset V`. -/
theorem degree_coverProd_inr_of_finset (G : SimpleGraph V) (H : SimpleGraph W)
    {vcG : Set V} (vcGFin : Finset V) (hvcG : (vcGFin : Set V) = vcG) (vcH : Set W)
    (w : W) [DecidablePred (· ∈ vcH)] [Fintype (H.neighborSet w)]
    [Fintype ((coverProd G H vcG vcH).neighborSet (.inr w))] :
    (coverProd G H vcG vcH).degree (.inr w) = H.degree w + if w ∈ vcH then vcGFin.card else 0 := by
  classical
  have : Fintype vcG := hvcG ▸ inferInstanceAs (Fintype vcGFin)
  rw [degree_coverProd_inr G H vcG vcH w]; subst hvcG; simp

/-- Maximum-degree upper bound for `coverProd G H vcG vcH` when `vcG`, `vcH` are vertex covers. -/
theorem maxDegree_coverProd_le [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (vcG : Set V) (vcH : Set W)
    (hvcG : G.IsVertexCover vcG) (hvcH : H.IsVertexCover vcH)
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidablePred (· ∈ vcG)] [DecidablePred (· ∈ vcH)]
    [DecidableRel (coverProd G H vcG vcH).Adj] :
    (coverProd G H vcG vcH).maxDegree ≤
      max (G.maxDegree + vcH.toFinset.card) (H.maxDegree + vcG.toFinset.card) := by
  refine maxDegree_le_of_forall_degree_le _ _ fun x ↦ ?_
  rcases x with u | w
  · rw [degree_coverProd_inl]; by_cases hu : u ∈ vcG
    · simp only [hu, ↓reduceIte]; have := G.degree_le_maxDegree u; omega
    · simp only [hu, ↓reduceIte, add_zero]
      have hsub : G.neighborFinset u ⊆ vcG.toFinset := fun v hv ↦
        Set.mem_toFinset.mpr ((hvcG ((mem_neighborFinset G u v).mp hv)).resolve_left hu)
      have hle := (card_neighborFinset_eq_degree G u).symm ▸ Finset.card_le_card hsub; omega
  · rw [degree_coverProd_inr]; by_cases hw : w ∈ vcH
    · simp only [hw, ↓reduceIte]; have := H.degree_le_maxDegree w; omega
    · simp only [hw, ↓reduceIte, add_zero]
      have hsub : H.neighborFinset w ⊆ vcH.toFinset := fun z hz ↦
        Set.mem_toFinset.mpr ((hvcH ((mem_neighborFinset H w z).mp hz)).resolve_left hw)
      have hle := (card_neighborFinset_eq_degree H w).symm ▸ Finset.card_le_card hsub; omega

end CoverProd

section CombProd

variable {V W : Type*}

/-- The *comb product* `G.combProd H o` ($G \triangleright_o H$) on `V × W` with distinguished
vertex `o : W`: grafts a copy of `H` onto each vertex of `G` at coordinate `o`. -/
@[expose] def combProd (G : SimpleGraph V) (H : SimpleGraph W) (o : W) : SimpleGraph (V × W) where
  Adj x y := (G.Adj x.1 y.1 ∧ x.2 = o ∧ y.2 = o) ∨ (x.1 = y.1 ∧ H.Adj x.2 y.2)
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2, h3⟩ ↦ Or.inl ⟨h1.symm, h3, h2⟩)
    (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h1.symm, H.adj_symm h2⟩)⟩
  loopless := ⟨fun x h ↦ h.elim (fun ⟨h1, _⟩ ↦ G.loopless.irrefl x.1 h1)
    (fun ⟨_, h2⟩ ↦ H.loopless.irrefl x.2 h2)⟩

/-- Definitional unfolding of adjacency in `combProd`. -/
lemma combProd_def (G : SimpleGraph V) (H : SimpleGraph W) (o : W) (x y : V × W) :
    (combProd G H o).Adj x y =
      ((G.Adj x.1 y.1 ∧ x.2 = o ∧ y.2 = o) ∨ (x.1 = y.1 ∧ H.Adj x.2 y.2)) := rfl
@[simp, grind =] lemma combProd_adj {G : SimpleGraph V} {H : SimpleGraph W} {o : W} {x y : V × W} :
    (combProd G H o).Adj x y ↔
      (G.Adj x.1 y.1 ∧ x.2 = o ∧ y.2 = o) ∨ (x.1 = y.1 ∧ H.Adj x.2 y.2) := Iff.rfl

/-- Decidability of adjacency in `combProd G H o`. -/
instance instDecidableRelCombProdAdj (G : SimpleGraph V) (H : SimpleGraph W) (o : W)
    [DecidableEq V] [DecidableEq W] [DecidableRel G.Adj] [DecidableRel H.Adj] :
    DecidableRel (combProd G H o).Adj :=
  fun x y ↦ inferInstanceAs <|
    Decidable ((G.Adj x.1 y.1 ∧ x.2 = o ∧ y.2 = o) ∨ (x.1 = y.1 ∧ H.Adj x.2 y.2))

/-- Exact degree of a spine vertex `(g, o)` in `combProd G H o`. -/
theorem degree_combProd_of_eq (G : SimpleGraph V) (H : SimpleGraph W) (o : W) (g : V)
    [Fintype (G.neighborSet g)] [Fintype (H.neighborSet o)]
    [Fintype ((combProd G H o).neighborSet (g, o))] :
    (combProd G H o).degree (g, o) = G.degree g + H.degree o := by
  classical
  have hdisj : Disjoint (G.neighborFinset g ×ˢ {o}) ({g} ×ˢ H.neighborFinset o) :=
    Finset.disjoint_product.mpr (Or.inl (G.neighborFinset_disjoint_singleton g))
  have heq : (combProd G H o).neighborFinset (g, o) =
      (G.neighborFinset g ×ˢ {o}).disjUnion ({g} ×ˢ H.neighborFinset o) hdisj := by
    ext ⟨g', h'⟩; simp [mem_neighborFinset, eq_comm, and_comm]
  rw [← card_neighborFinset_eq_degree, heq, Finset.card_disjUnion]
  simp [card_neighborFinset_eq_degree]

/-- Exact degree of an off-spine vertex `(g, h)` (`h ≠ o`) in `combProd G H o`. -/
theorem degree_combProd_of_ne (G : SimpleGraph V) (H : SimpleGraph W) {o : W} (g : V)
    {h : W} (hne : h ≠ o) [Fintype (H.neighborSet h)]
    [Fintype ((combProd G H o).neighborSet (g, h))] :
    (combProd G H o).degree (g, h) = H.degree h := by
  classical
  have heq : (combProd G H o).neighborFinset (g, h) = {g} ×ˢ H.neighborFinset h := by
    ext ⟨g', h'⟩; simp [mem_neighborFinset, hne, eq_comm, and_comm]
  rw [← card_neighborFinset_eq_degree, heq]; simp [card_neighborFinset_eq_degree]

/-- Exact vertex degree formula in `combProd G H o`. -/
theorem degree_combProd (G : SimpleGraph V) (H : SimpleGraph W) (o : W) (g : V) (h : W)
    [DecidableEq W] [Fintype (G.neighborSet g)] [Fintype (H.neighborSet h)]
    [Fintype (H.neighborSet o)] [Fintype ((combProd G H o).neighborSet (g, h))] :
    (combProd G H o).degree (g, h) = if h = o then G.degree g + H.degree o else H.degree h := by
  split_ifs with heq
  · subst heq; exact degree_combProd_of_eq G H h g
  · exact degree_combProd_of_ne G H g heq

/-- Exact maximum degree formula for `combProd G H o` on nonempty finite vertex types. -/
theorem maxDegree_combProd [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) (o : W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (combProd G H o).Adj] :
    (combProd G H o).maxDegree = max (G.maxDegree + H.degree o) H.maxDegree := by
  classical
  refine le_antisymm (maxDegree_le_of_forall_degree_le _ _ fun ⟨g, h⟩ ↦ ?_) (max_le ?_ ?_)
  · rw [degree_combProd]; split_ifs
    · have := G.degree_le_maxDegree g; omega
    · have := H.degree_le_maxDegree h; omega
  · obtain ⟨g₀, hg₀⟩ := G.exists_maximal_degree_vertex
    have hle := (combProd G H o).degree_le_maxDegree (g₀, o)
    rw [degree_combProd_of_eq, ← hg₀] at hle; exact hle
  · obtain ⟨g₀⟩ := ‹Nonempty V›; obtain ⟨h₀, hh₀⟩ := H.exists_maximal_degree_vertex
    have hle := (combProd G H o).degree_le_maxDegree (g₀, h₀)
    rw [degree_combProd] at hle; rw [hh₀]
    split_ifs at hle with heq
    · subst heq; omega
    · omega

end CombProd

section InduBalaProd

variable {V W : Type*}

/-- The *Indu--Bala product* `G₁.induBalaProd G₂` ($G_1 \blacktriangledown G_2$) on
`(V ⊕ W) ⊕ (V ⊕ W)`: two disjoint copies of `G₁.join G₂` with corresponding `G₂`-vertices
joined across copies. -/
@[expose] def induBalaProd (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) :
    SimpleGraph ((V ⊕ W) ⊕ (V ⊕ W)) where
  Adj x y := match x, y with
    | .inl a, .inl b => (G₁.join G₂).Adj a b | .inr a, .inr b => (G₁.join G₂).Adj a b
    | .inl (.inr w₁), .inr (.inr w₂) => w₁ = w₂ | .inr (.inr w₁), .inl (.inr w₂) => w₁ = w₂
    | _, _ => False
  symm := ⟨fun x y h ↦ by
    rcases x with (u | w) | (u | w) <;> rcases y with (u' | w') | (u' | w') <;>
      simp_all [G₁.adj_comm, G₂.adj_comm]⟩
  loopless := ⟨fun x h ↦ by rcases x with (u | w) | (u | w) <;> simp_all⟩

/-- Definitional unfolding of adjacency in `induBalaProd`. -/
lemma induBalaProd_def (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) :
    (induBalaProd G₁ G₂).Adj = fun x y ↦ match x, y with
      | .inl a, .inl b => (G₁.join G₂).Adj a b | .inr a, .inr b => (G₁.join G₂).Adj a b
      | .inl (.inr w₁), .inr (.inr w₂) => w₁ = w₂ | .inr (.inr w₁), .inl (.inr w₂) => w₁ = w₂
      | _, _ => False := rfl

@[simp, grind =] lemma induBalaProd_adj_inl_inl {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    {x y : V ⊕ W} : (induBalaProd G₁ G₂).Adj (.inl x) (.inl y) ↔ (G₁.join G₂).Adj x y := Iff.rfl
@[simp, grind =] lemma induBalaProd_adj_inr_inr {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    {x y : V ⊕ W} : (induBalaProd G₁ G₂).Adj (.inr x) (.inr y) ↔ (G₁.join G₂).Adj x y := Iff.rfl
@[simp, grind =] lemma induBalaProd_adj_inl_inr {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    {x y : V ⊕ W} :
    (induBalaProd G₁ G₂).Adj (.inl x) (.inr y) ↔ ∃ w : W, x = .inr w ∧ y = .inr w := by
  rcases x with v₁ | w₁ <;> rcases y with v₂ | w₂ <;> simp [induBalaProd_def, eq_comm]
@[simp, grind =] lemma induBalaProd_adj_inr_inl {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    {x y : V ⊕ W} :
    (induBalaProd G₁ G₂).Adj (.inr x) (.inl y) ↔ ∃ w : W, x = .inr w ∧ y = .inr w := by
  rcases x with v₁ | w₁ <;> rcases y with v₂ | w₂ <;> simp [induBalaProd_def, eq_comm]

/-- Decidability of adjacency in `induBalaProd G₁ G₂`. -/
instance instDecidableRelInduBalaProdAdj (G₁ : SimpleGraph V) (G₂ : SimpleGraph W)
    [DecidableEq W] [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    DecidableRel (induBalaProd G₁ G₂).Adj := fun x y ↦ match x, y with
  | .inl a, .inl b => decidable_of_iff' ((G₁.join G₂).Adj a b) induBalaProd_adj_inl_inl
  | .inr a, .inr b => decidable_of_iff' ((G₁.join G₂).Adj a b) induBalaProd_adj_inr_inr
  | .inl (.inl _), .inr _ => isFalse (by simp)
  | .inl (.inr _), .inr (.inl _) => isFalse (by simp)
  | .inl (.inr w₁), .inr (.inr w₂) => decidable_of_iff (w₁ = w₂) (by simp [eq_comm])
  | .inr (.inl _), .inl _ => isFalse (by simp)
  | .inr (.inr _), .inl (.inl _) => isFalse (by simp)
  | .inr (.inr w₁), .inl (.inr w₂) => decidable_of_iff (w₁ = w₂) (by simp [eq_comm])

private def induBalaSwapNeighborEquiv (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) (x : V ⊕ W) :
    (induBalaProd G₁ G₂).neighborSet (.inr x) ≃ (induBalaProd G₁ G₂).neighborSet (.inl x) where
  toFun := fun ⟨y, hy⟩ ↦ ⟨Equiv.sumComm _ _ y, by cases y <;> simp_all⟩
  invFun := fun ⟨y, hy⟩ ↦ ⟨Equiv.sumComm _ _ y, by cases y <;> simp_all⟩
  left_inv := fun ⟨y, _⟩ ↦ Subtype.ext (by cases y <;> rfl)
  right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (by cases y <;> rfl)

/-- Exact degree of `.inl (.inl v)` in `induBalaProd G₁ G₂`. -/
theorem degree_induBalaProd_inl_inl [Fintype W] (G₁ : SimpleGraph V) (G₂ : SimpleGraph W)
    (v : V) [Fintype (G₁.neighborSet v)]
    [Fintype ((induBalaProd G₁ G₂).neighborSet (.inl (.inl v)))] :
    (induBalaProd G₁ G₂).degree (.inl (.inl v)) = G₁.degree v + Fintype.card W := by
  classical
  let eL : Finset ((V ⊕ W) ⊕ (V ⊕ W)) :=
    (G₁.neighborFinset v).map (Function.Embedding.inl.trans Function.Embedding.inl)
  let eR : Finset ((V ⊕ W) ⊕ (V ⊕ W)) :=
    (Finset.univ : Finset W).map (Function.Embedding.inr.trans Function.Embedding.inl)
  have hdisj : Disjoint eL eR := Finset.disjoint_left.mpr fun _ hL hR ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hL; obtain ⟨_, _, hw⟩ := Finset.mem_map.mp hR
    exact Sum.inl_ne_inr (Sum.inl.inj hw).symm
  have heq : (induBalaProd G₁ G₂).neighborFinset (.inl (.inl v)) = eL.disjUnion eR hdisj := by
    ext ((u | w) | (u | w)) <;> simp [eL, eR, mem_neighborFinset]
  rw [← card_neighborFinset_eq_degree, heq, Finset.card_disjUnion]
  simp [eL, eR, card_neighborFinset_eq_degree]

/-- Exact degree of `.inr (.inl v)` in `induBalaProd G₁ G₂`. -/
theorem degree_induBalaProd_inr_inl [Fintype W] (G₁ : SimpleGraph V) (G₂ : SimpleGraph W)
    (v : V) [Fintype (G₁.neighborSet v)]
    [Fintype ((induBalaProd G₁ G₂).neighborSet (.inr (.inl v)))] :
    (induBalaProd G₁ G₂).degree (.inr (.inl v)) = G₁.degree v + Fintype.card W := by
  let e := induBalaSwapNeighborEquiv G₁ G₂ (.inl v)
  let _ : Fintype ((induBalaProd G₁ G₂).neighborSet (.inl (.inl v))) := Fintype.ofEquiv _ e
  rw [← card_neighborSet_eq_degree, Fintype.card_congr e, card_neighborSet_eq_degree,
    degree_induBalaProd_inl_inl]

/-- Exact degree of `.inl (.inr w)` in `induBalaProd G₁ G₂`. -/
theorem degree_induBalaProd_inl_inr [Fintype V] (G₁ : SimpleGraph V) (G₂ : SimpleGraph W)
    (w : W) [Fintype (G₂.neighborSet w)]
    [Fintype ((induBalaProd G₁ G₂).neighborSet (.inl (.inr w)))] :
    (induBalaProd G₁ G₂).degree (.inl (.inr w)) = G₂.degree w + Fintype.card V + 1 := by
  classical
  let eW : Finset ((V ⊕ W) ⊕ (V ⊕ W)) :=
    (G₂.neighborFinset w).map (Function.Embedding.inr.trans Function.Embedding.inl)
  let eV : Finset ((V ⊕ W) ⊕ (V ⊕ W)) :=
    (Finset.univ : Finset V).map (Function.Embedding.inl.trans Function.Embedding.inl)
  have hdisj : Disjoint eW eV := Finset.disjoint_left.mpr fun _ hW hV ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hW; obtain ⟨_, _, hv⟩ := Finset.mem_map.mp hV
    exact Sum.inl_ne_inr (Sum.inl.inj hv)
  have heq : (induBalaProd G₁ G₂).neighborFinset (.inl (.inr w)) =
      insert (.inr (.inr w)) (eW.disjUnion eV hdisj) := by
    ext ((v | w') | (v | w')) <;> simp [eW, eV, mem_neighborFinset, eq_comm]
  rw [← card_neighborFinset_eq_degree, heq, Finset.card_insert_of_notMem (by simp [eW, eV]),
    Finset.card_disjUnion]; simp [eW, eV, card_neighborFinset_eq_degree]

/-- Exact degree of `.inr (.inr w)` in `induBalaProd G₁ G₂`. -/
theorem degree_induBalaProd_inr_inr [Fintype V] (G₁ : SimpleGraph V) (G₂ : SimpleGraph W)
    (w : W) [Fintype (G₂.neighborSet w)]
    [Fintype ((induBalaProd G₁ G₂).neighborSet (.inr (.inr w)))] :
    (induBalaProd G₁ G₂).degree (.inr (.inr w)) = G₂.degree w + Fintype.card V + 1 := by
  let e := induBalaSwapNeighborEquiv G₁ G₂ (.inr w)
  let _ : Fintype ((induBalaProd G₁ G₂).neighborSet (.inl (.inr w))) := Fintype.ofEquiv _ e
  rw [← card_neighborSet_eq_degree, Fintype.card_congr e, card_neighborSet_eq_degree,
    degree_induBalaProd_inl_inr]

/-- Exact maximum degree formula for `induBalaProd G₁ G₂` on nonempty finite vertex types. -/
theorem maxDegree_induBalaProd [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    (G₁ : SimpleGraph V) (G₂ : SimpleGraph W)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel (induBalaProd G₁ G₂).Adj] :
    (induBalaProd G₁ G₂).maxDegree =
      max (G₁.maxDegree + Fintype.card W) (G₂.maxDegree + Fintype.card V + 1) := by
  refine le_antisymm (maxDegree_le_of_forall_degree_le _ _ fun x ↦ ?_) (max_le ?_ ?_)
  · rcases x with (v | w) | (v | w)
    · have := G₁.degree_le_maxDegree v; rw [degree_induBalaProd_inl_inl]; omega
    · have := G₂.degree_le_maxDegree w; rw [degree_induBalaProd_inl_inr]; omega
    · have := G₁.degree_le_maxDegree v; rw [degree_induBalaProd_inr_inl]; omega
    · have := G₂.degree_le_maxDegree w; rw [degree_induBalaProd_inr_inr]; omega
  · obtain ⟨v₀, hv₀⟩ := G₁.exists_maximal_degree_vertex
    have hle := (induBalaProd G₁ G₂).degree_le_maxDegree (.inl (.inl v₀))
    rw [degree_induBalaProd_inl_inl, ← hv₀] at hle; exact hle
  · obtain ⟨w₀, hw₀⟩ := G₂.exists_maximal_degree_vertex
    have hle := (induBalaProd G₁ G₂).degree_le_maxDegree (.inl (.inr w₀))
    rw [degree_induBalaProd_inl_inr, ← hw₀] at hle; exact hle

/-- Simplified maximum degree formula for `induBalaProd G₁ G₂` when `G₁.maxDegree ≤ G₂.maxDegree`
and `Fintype.card W + 1 < Fintype.card V`. -/
theorem maxDegree_induBalaProd_eq [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    (G₁ : SimpleGraph V) (G₂ : SimpleGraph W)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel (induBalaProd G₁ G₂).Adj]
    (hdeg : G₁.maxDegree ≤ G₂.maxDegree) (hcard : Fintype.card W + 1 < Fintype.card V) :
    (induBalaProd G₁ G₂).maxDegree = G₂.maxDegree + Fintype.card V + 1 := by
  rw [maxDegree_induBalaProd]; exact max_eq_right (by omega)

end InduBalaProd

section BoxAndLexMaxDegree

variable {V W : Type*}

/-- Exact maximum degree formula for `G □ H` on nonempty finite vertex types. -/
theorem maxDegree_boxProd [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj] :
    (G □ H).maxDegree = G.maxDegree + H.maxDegree := by
  refine le_antisymm (maxDegree_le_of_forall_degree_le _ _ fun ⟨g, h⟩ ↦ ?_) ?_
  · rw [degree_boxProd]; exact Nat.add_le_add (G.degree_le_maxDegree g) (H.degree_le_maxDegree h)
  · obtain ⟨g₀, hg₀⟩ := G.exists_maximal_degree_vertex
    obtain ⟨h₀, hh₀⟩ := H.exists_maximal_degree_vertex
    have hdeg : (G □ H).degree (g₀, h₀) = G.maxDegree + H.maxDegree := by
      rw [degree_boxProd, ← hg₀, ← hh₀]
    exact hdeg ▸ by convert (G □ H).degree_le_maxDegree (g₀, h₀)

/-- Exact vertex degree formula in `G.lexProd H`. -/
theorem degree_lexProd [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) (g : V) (h : W)
    [Fintype (G.neighborSet g)] [Fintype (H.neighborSet h)]
    [Fintype ((G.lexProd H).neighborSet (g, h))] :
    (G.lexProd H).degree (g, h) = H.degree h + Fintype.card W * G.degree g := by
  classical
  have hdisj : Disjoint (G.neighborFinset g ×ˢ Finset.univ) ({g} ×ˢ H.neighborFinset h) :=
    Finset.disjoint_product.mpr (Or.inl (G.neighborFinset_disjoint_singleton g))
  have heq : (G.lexProd H).neighborFinset (g, h) =
      (G.neighborFinset g ×ˢ Finset.univ).disjUnion ({g} ×ˢ H.neighborFinset h) hdisj := by
    ext ⟨g', h'⟩; simp [mem_neighborFinset, eq_comm, and_comm]
  rw [← card_neighborFinset_eq_degree, heq, Finset.card_disjUnion]
  simp [card_neighborFinset_eq_degree, add_comm, mul_comm (G.degree g)]

/-- Exact maximum degree formula for `G.lexProd H` on nonempty finite vertex types. -/
theorem maxDegree_lexProd [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G.lexProd H).Adj] :
    (G.lexProd H).maxDegree = H.maxDegree + Fintype.card W * G.maxDegree := by
  refine le_antisymm (maxDegree_le_of_forall_degree_le _ _ fun ⟨g, h⟩ ↦ ?_) ?_
  · rw [degree_lexProd]
    exact Nat.add_le_add (H.degree_le_maxDegree h) (Nat.mul_le_mul_left _ (G.degree_le_maxDegree g))
  · obtain ⟨g₀, hg₀⟩ := G.exists_maximal_degree_vertex
    obtain ⟨h₀, hh₀⟩ := H.exists_maximal_degree_vertex
    have hle := (G.lexProd H).degree_le_maxDegree (g₀, h₀)
    rwa [degree_lexProd, ← hg₀, ← hh₀] at hle

end BoxAndLexMaxDegree

end Papers.arxiv_2609_03411
