module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishesh Jain, Duan Tu, "On graphically
   local versions of metric embeddings", arXiv:2608.15779 (v1),
   https://arxiv.org/abs/2608.15779v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Metric.AspectRatio
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2608_15779.Defs

/-!
# Binary-Tree and Kirkman Matching Reduction Graph

This module constructs the combinatorial degree-`3` reduction graph and proves the metric
distortion transfer lemma from Section 3 of Vishesh Jain and Duan Tu,
*"On graphically local versions of metric embeddings"* (`arXiv:2608.15779v1`), under standard
Lean axioms:

1. **Binary-tree vertex extension (`ReductionVertex`)**:
   for a finite type `X` on `n` points, `ReductionVertex X` pairs each `x : X` with a node in a
   `(2n - 1)`-vertex complete binary tree of height at most `treeHeight X = ⌊log₂ n⌋ + 1`.
2. **Kirkman `q`-matching decomposition of `K_n` and maximum degree `3`**:
   for `n ≥ 2`, `matchingCount n` equals `n - 1` when `n` is even and `n` when `n` is odd (in
   particular `matchingCount 4 = 3`), and `kirkmanColor` decomposes `K_n` into `q = matchingCount n`
   edge-disjoint matchings (`iSup_kirkmanMatching_eq_top`), yielding `reductionGraph X` of maximum
   degree at most `3` (`degree_reductionGraph_le_three`).
3. **Root-to-leaf walk bound and distortion transfer**:
   at step scale `reductionStep X D δ = δ * minPairDist X / (8 * D ^ 2 * treeHeight X)`, any
   `G`-local `D'`-embedding (`D' ≤ D - δ`) induces a global embedding on `X` of distortion `< D`,
   forcing `D - δ ≤ D'` and `ENNReal.ofReal (D - δ) ≤ localEDistortion (reductionGraph X) h`.

## Main declarations

- `Papers.arxiv_2608_15779.ReductionVertex`, `Papers.arxiv_2608_15779.card_reductionVertex`,
  `Papers.arxiv_2608_15779.rootVertex`, `Papers.arxiv_2608_15779.leafVertex`.
- `Papers.arxiv_2608_15779.matchingCount`, `Papers.arxiv_2608_15779.matchingCount_four`,
  `Papers.arxiv_2608_15779.kirkmanColor`, `Papers.arxiv_2608_15779.kirkmanMatching`,
  `Papers.arxiv_2608_15779.iSup_kirkmanMatching_eq_top`,
  `Papers.arxiv_2608_15779.pairLeafIndex`.
- `Papers.arxiv_2608_15779.reductionGraph`,
  `Papers.arxiv_2608_15779.degree_reductionGraph_le_three`,
  `Papers.arxiv_2608_15779.degree_reductionGraph_le_two_of_card_eq_two`,
  `Papers.arxiv_2608_15779.exists_degree_reductionGraph_eq_three`.
- `Papers.arxiv_2608_15779.reductionStep`, `Papers.arxiv_2608_15779.dist_node_le_of_edge_bound`,
  `Papers.arxiv_2608_15779.dist_leaf_le_of_isLocalEmbedding`,
  `Papers.arxiv_2608_15779.isBiLipschitzDistortion_root_of_isLocalEmbedding`,
  `Papers.arxiv_2608_15779.sub_le_of_isLocalEmbedding_reductionGraph`,
  `Papers.arxiv_2608_15779.sub_le_localDistortion_reductionGraph`,
  `Papers.arxiv_2608_15779.ofReal_sub_le_localEDistortion_reductionGraph`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2608.15779v1`):
- Construction of $Z$, $E_1$, $E_2$, and $G = (Z, E_1 \cup E_2)$ in Theorem 3.2
  (lines 545–719), Figure 1 (lines 556–625), and Figure 2 (lines 626–716).
- Claim 3.3 (lines 721–735) and distortion transfer (lines 736–759).

## Formalization Notes

See `README.md#formalization-notes`: `reductionGraph X` has maximum degree at most `3`
(`degree_reductionGraph_le_three`); when `|X| = 2`, its maximum degree is `2`
(`degree_reductionGraph_le_two_of_card_eq_two`), and for `|X| ≥ 3`, degree `3` is attained
(`exists_degree_reductionGraph_eq_three`).
-/

public section

open scoped ENNReal

namespace Papers.arxiv_2608_15779

/-! ### 1. Binary-Tree Vertex Carrier (`ReductionVertex`, `rootVertex`, `leafVertex`) -/

section Vertices

/-- The vertex carrier `X × Fin (2 * Fintype.card X - 1)` of the degree-`3` reduction, pairing each
base point `base : X` with a binary-tree node `node : Fin (2 * Fintype.card X - 1)`. -/
@[ext]
structure ReductionVertex (X : Type*) [Fintype X] where
  /-- The underlying base point in `X`. -/
  base : X
  /-- The node index in the `(2 * Fintype.card X - 1)`-vertex complete binary tree at `base`. -/
  node : Fin (2 * Fintype.card X - 1)
  deriving DecidableEq

/-- Canonical equivalence between `ReductionVertex X` and `X × Fin (2 * Fintype.card X - 1)`. -/
def ReductionVertex.equivProd (X : Type*) [Fintype X] :
    ReductionVertex X ≃ X × Fin (2 * Fintype.card X - 1) :=
  ⟨fun u ↦ (u.base, u.node), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

instance instFintypeReductionVertex (X : Type*) [Fintype X] : Fintype (ReductionVertex X) :=
  Fintype.ofEquiv (X × Fin (2 * Fintype.card X - 1)) (ReductionVertex.equivProd X).symm

/-- Exact cardinality of `ReductionVertex X`: `n * (2 * n - 1)` where `n = Fintype.card X`. -/
theorem card_reductionVertex (X : Type*) [Fintype X] :
    Fintype.card (ReductionVertex X) = Fintype.card X * (2 * Fintype.card X - 1) := by
  rw [Fintype.card_congr (ReductionVertex.equivProd X), Fintype.card_prod, Fintype.card_fin]

/-- Quadratic upper bound `Fintype.card (ReductionVertex X) ≤ 2 * (Fintype.card X) ^ 2`. -/
theorem card_reductionVertex_le (X : Type*) [Fintype X] :
    Fintype.card (ReductionVertex X) ≤ 2 * Fintype.card X ^ 2 := by
  rw [card_reductionVertex]; have := Nat.sub_le (2 * Fintype.card X) 1; nlinarith

/-- The root node index `0` in `Fin (2 * Fintype.card X - 1)` for a nontrivial finite type `X`. -/
def rootNode (X : Type*) [Fintype X] [Nontrivial X] : Fin (2 * Fintype.card X - 1) :=
  ⟨0, by have := Fintype.one_lt_card (α := X); omega⟩

/-- Binary-tree height upper bound `⌊log₂ |X|⌋ + 1` for `ReductionVertex X`. -/
def treeHeight (X : Type*) [Fintype X] : ℕ := Nat.log 2 (Fintype.card X) + 1
theorem treeHeight_def (X : Type*) [Fintype X] :
    treeHeight X = Nat.log 2 (Fintype.card X) + 1 := by rfl

variable {X : Type*} [Fintype X]

@[simp] theorem val_rootNode [Nontrivial X] : (rootNode X).val = 0 := by rfl

/-- The `j`-th leaf node index `Fintype.card X - 1 + j` in `Fin (2 * Fintype.card X - 1)`. -/
def leafNode (j : Fin (Fintype.card X)) : Fin (2 * Fintype.card X - 1) :=
  ⟨Fintype.card X - 1 + j.val, by have := j.isLt; omega⟩
@[simp] theorem val_leafNode (j : Fin (Fintype.card X)) :
    (leafNode j).val = Fintype.card X - 1 + j.val := by rfl

theorem leafNode_injective : Function.Injective (leafNode (X := X)) := fun _ _ h ↦ by
  have hval := congrArg Fin.val h; rw [val_leafNode, val_leafNode] at hval; exact Fin.ext (by omega)
theorem card_sub_one_le_leafNode (j : Fin (Fintype.card X)) :
    Fintype.card X - 1 ≤ (leafNode j).val := by rw [val_leafNode]; exact Nat.le_add_right _ _
theorem leafNode_ne_rootNode [Nontrivial X] (j : Fin (Fintype.card X)) :
    leafNode j ≠ rootNode X := fun h ↦ by
  have hval := congrArg Fin.val h; rw [val_leafNode, val_rootNode] at hval
  have := Fintype.one_lt_card (α := X); omega

/-- The root vertex `⟨x, rootNode X⟩` in `ReductionVertex X` associated to `x : X`. -/
def rootVertex [Nontrivial X] (x : X) : ReductionVertex X := ⟨x, rootNode X⟩
theorem rootVertex_def [Nontrivial X] (x : X) : rootVertex x = ⟨x, rootNode X⟩ := by rfl
@[simp] theorem base_rootVertex [Nontrivial X] (x : X) : (rootVertex x).base = x := by rfl
@[simp] theorem node_rootVertex [Nontrivial X] (x : X) :
    (rootVertex x).node = rootNode X := by rfl
theorem rootVertex_injective [Nontrivial X] : Function.Injective (rootVertex (X := X)) :=
  fun _ _ h ↦ by simpa using congrArg ReductionVertex.base h

/-- The `j`-th leaf vertex `⟨x, leafNode j⟩` in the binary tree rooted at `x : X`. -/
def leafVertex (x : X) (j : Fin (Fintype.card X)) : ReductionVertex X := ⟨x, leafNode j⟩
theorem leafVertex_def (x : X) (j : Fin (Fintype.card X)) :
    leafVertex x j = ⟨x, leafNode j⟩ := by rfl
@[simp] theorem base_leafVertex (x : X) (j : Fin (Fintype.card X)) :
    (leafVertex x j).base = x := by rfl
@[simp] theorem node_leafVertex (x : X) (j : Fin (Fintype.card X)) :
    (leafVertex x j).node = leafNode j := by rfl

instance instNontrivialReductionVertex [Nontrivial X] : Nontrivial (ReductionVertex X) := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  exact ⟨⟨rootVertex x, rootVertex y, fun h ↦ hxy (rootVertex_injective h)⟩⟩

/-- Directed parent-child relation in the binary tree on `Fin (2 * Fintype.card X - 1)`. -/
def isTreeChild (parent child : Fin (2 * Fintype.card X - 1)) : Prop :=
  0 < child.val ∧ (child.val - 1) / 2 = parent.val
@[grind =] theorem isTreeChild_iff {parent child : Fin (2 * Fintype.card X - 1)} :
    isTreeChild parent child ↔ 0 < child.val ∧ (child.val - 1) / 2 = parent.val := by rfl
instance instDecidableRelIsTreeChild : DecidableRel (isTreeChild (X := X)) :=
  fun _ _ ↦ decidable_of_iff' _ isTreeChild_iff
theorem isTreeChild_irrefl (a : Fin (2 * Fintype.card X - 1)) : ¬ isTreeChild a a := by
  rw [isTreeChild_iff]; rintro ⟨_, _⟩; omega
theorem parent_lt_card_sub_one_of_isTreeChild {parent child : Fin (2 * Fintype.card X - 1)}
    (h : isTreeChild parent child) : parent.val < Fintype.card X - 1 := by
  obtain ⟨_, _⟩ := isTreeChild_iff.mp h; have := child.isLt; omega

/-- Undirected binary-tree adjacency relation on `ReductionVertex X`. -/
def treeAdj (u v : ReductionVertex X) : Prop :=
  u.base = v.base ∧ (isTreeChild u.node v.node ∨ isTreeChild v.node u.node)
@[grind =] theorem treeAdj_iff {u v : ReductionVertex X} :
    treeAdj u v ↔ u.base = v.base ∧ (isTreeChild u.node v.node ∨ isTreeChild v.node u.node) := by
  rfl
instance instDecidableRelTreeAdj [DecidableEq X] : DecidableRel (treeAdj (X := X)) :=
  fun _ _ ↦ decidable_of_iff' _ treeAdj_iff
theorem treeAdj.base_eq {u v : ReductionVertex X} (h : treeAdj u v) : u.base = v.base :=
  (treeAdj_iff.mp h).1
theorem treeAdj.node_ne {u v : ReductionVertex X} (h : treeAdj u v) : u.node ≠ v.node :=
  fun hnode ↦ by
    rcases (treeAdj_iff.mp h).2 with hc | hp <;> rw [hnode] at * <;> exact isTreeChild_irrefl _ ‹_›
theorem treeAdj_symm {u v : ReductionVertex X} (h : treeAdj u v) : treeAdj v u :=
  let ⟨hb, hc⟩ := treeAdj_iff.mp h; treeAdj_iff.mpr ⟨hb.symm, hc.symm⟩
theorem treeAdj_irrefl (u : ReductionVertex X) : ¬ treeAdj u u := fun h ↦ h.node_ne rfl

end Vertices

/-! ### 2. Kirkman `q`-Matching Factorization of `K_n` (Figure 1) -/

section KirkmanFactorization

/-- Number of matchings `q` in the optimal `1`-factorization of `K_n`: `n - 1` when `n` is even
(perfect matchings) and `n` when `n` is odd (near-perfect matchings). -/
def matchingCount (n : ℕ) : ℕ := if Even n then n - 1 else n
theorem matchingCount_def (n : ℕ) : matchingCount n = if Even n then n - 1 else n := by rfl

/-- Concrete verification that `K_4` decomposes into `3` matchings (`matchingCount 4 = 3`). -/
@[simp] theorem matchingCount_four : matchingCount 4 = 3 := by decide
theorem matchingCount_le (n : ℕ) : matchingCount n ≤ n := by
  rw [matchingCount_def]; split_ifs <;> omega
theorem matchingCount_pos {n : ℕ} (hn : 2 ≤ n) : 0 < matchingCount n := by
  rw [matchingCount_def]; split_ifs <;> omega
theorem odd_matchingCount {n : ℕ} (hn : 2 ≤ n) : Odd (matchingCount n) := by
  rw [matchingCount_def]; split_ifs with he
  · obtain ⟨k, rfl⟩ := he; exact ⟨k - 1, by omega⟩
  · exact Nat.not_even_iff_odd.mp he

private lemma val_lt_or_eq_matchingCount {n : ℕ} (a : Fin n) :
    a.val < matchingCount n ∨ a.val = matchingCount n := by
  have := a.isLt; rw [matchingCount_def]; split_ifs <;> omega

private lemma eq_of_add_mod_eq {a b₁ b₂ m : ℕ} (hb₁ : b₁ < m) (hb₂ : b₂ < m)
    (h : (a + b₁) % m = (a + b₂) % m) : b₁ = b₂ := by
  rw [Nat.add_mod, Nat.mod_eq_of_lt hb₁, Nat.add_mod a b₂, Nat.mod_eq_of_lt hb₂] at h
  have ha : a % m < m := Nat.mod_lt a (by omega)
  have hd1 := Nat.div_add_mod (a % m + b₁) m; have hd2 := Nat.div_add_mod (a % m + b₂) m
  have hq1 : (a % m + b₁) / m ≤ 1 :=
    Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega))
  have hq2 : (a % m + b₂) / m ≤ 1 :=
    Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega))
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hq1 with h0 | h1 <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hq2 with h0' | h1'
  · rw [h0, Nat.mul_zero, Nat.zero_add] at hd1; rw [h0', Nat.mul_zero, Nat.zero_add] at hd2; omega
  · rw [h0, Nat.mul_zero, Nat.zero_add] at hd1; rw [h1', Nat.mul_one] at hd2; omega
  · rw [h1, Nat.mul_one] at hd1; rw [h0', Nat.mul_zero, Nat.zero_add] at hd2; omega
  · rw [h1, Nat.mul_one] at hd1; rw [h1', Nat.mul_one] at hd2; omega

private lemma eq_of_two_mul_mod_eq_of_odd {b₁ b₂ m : ℕ} (hm : Odd m)
    (hb₁ : b₁ < m) (hb₂ : b₂ < m) (h : (2 * b₁) % m = (2 * b₂) % m) : b₁ = b₂ := by
  obtain ⟨k, rfl⟩ := hm
  have hd1 := Nat.div_add_mod (2 * b₁) (2 * k + 1)
  have hd2 := Nat.div_add_mod (2 * b₂) (2 * k + 1)
  have hq1 : (2 * b₁) / (2 * k + 1) ≤ 1 :=
    Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega))
  have hq2 : (2 * b₂) / (2 * k + 1) ≤ 1 :=
    Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega))
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hq1 with h0 | h1 <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hq2 with h0' | h1'
  · rw [h0, Nat.mul_zero, Nat.zero_add] at hd1; rw [h0', Nat.mul_zero, Nat.zero_add] at hd2; omega
  · rw [h0, Nat.mul_zero, Nat.zero_add] at hd1; rw [h1', Nat.mul_one] at hd2; omega
  · rw [h1, Nat.mul_one] at hd1; rw [h0', Nat.mul_zero, Nat.zero_add] at hd2; omega
  · rw [h1, Nat.mul_one] at hd1; rw [h1', Nat.mul_one] at hd2; omega

/-- Kirkman's explicit `1`-factorization edge coloring of `K_n` (`2 ≤ n`) with
`q = matchingCount n` colors: `(a + b) % q` for `a, b < q`, and `(2 * b) % q` when one endpoint is
the apex vertex `q = n - 1` (`n` even). -/
def kirkmanColor {n : ℕ} (hn : 2 ≤ n) (a b : Fin n) : Fin (matchingCount n) :=
  let m := matchingCount n
  have hm : 0 < m := matchingCount_pos hn
  if a.val < m ∧ b.val < m then ⟨(a.val + b.val) % m, Nat.mod_lt _ hm⟩
  else if a.val = m ∧ b.val < m then ⟨(2 * b.val) % m, Nat.mod_lt _ hm⟩
  else if a.val < m ∧ b.val = m then ⟨(2 * a.val) % m, Nat.mod_lt _ hm⟩
  else ⟨0, hm⟩

theorem val_kirkmanColor {n : ℕ} (hn : 2 ≤ n) (a b : Fin n) :
    (kirkmanColor hn a b).val =
      if a.val < matchingCount n ∧ b.val < matchingCount n then
        (a.val + b.val) % matchingCount n
      else if a.val = matchingCount n ∧ b.val < matchingCount n then
        (2 * b.val) % matchingCount n
      else if a.val < matchingCount n ∧ b.val = matchingCount n then
        (2 * a.val) % matchingCount n
      else 0 := by
  dsimp [kirkmanColor]; split_ifs <;> rfl

/-- Symmetry of `kirkmanColor`: `kirkmanColor hn a b = kirkmanColor hn b a`. -/
theorem kirkmanColor_symm {n : ℕ} (hn : 2 ≤ n) (a b : Fin n) :
    kirkmanColor hn a b = kirkmanColor hn b a := by
  ext; rw [val_kirkmanColor, val_kirkmanColor]
  rcases val_lt_or_eq_matchingCount a with ha | ha <;>
    rcases val_lt_or_eq_matchingCount b with hb | hb <;>
    split_ifs <;> first | omega | rw [Nat.add_comm a.val b.val]

/-- Matching property of `kirkmanColor`: at any fixed vertex `a : Fin n`, distinct incident edges
`{a, b₁}` and `{a, b₂}` receive distinct colors unless `b₁ = b₂`. -/
theorem kirkmanColor_injective_right {n : ℕ} (hn : 2 ≤ n) {a b₁ b₂ : Fin n}
    (hb₁ : a ≠ b₁) (hb₂ : a ≠ b₂) (h : kirkmanColor hn a b₁ = kirkmanColor hn a b₂) :
    b₁ = b₂ := by
  have hval : (kirkmanColor hn a b₁).val = (kirkmanColor hn a b₂).val := congrArg Fin.val h
  rw [val_kirkmanColor, val_kirkmanColor] at hval
  have hodd : Odd (matchingCount n) := odd_matchingCount hn
  rcases val_lt_or_eq_matchingCount a with ha | ha
  · rcases val_lt_or_eq_matchingCount b₁ with h1 | h1 <;>
      rcases val_lt_or_eq_matchingCount b₂ with h2 | h2
    · split_ifs at hval <;> try omega
      exact Fin.ext (eq_of_add_mod_eq h1 h2 hval)
    · split_ifs at hval <;> try omega
      rw [Nat.two_mul] at hval; exact False.elim (hb₁ (Fin.ext (eq_of_add_mod_eq h1 ha hval).symm))
    · split_ifs at hval <;> try omega
      rw [Nat.two_mul] at hval; exact False.elim (hb₂ (Fin.ext (eq_of_add_mod_eq ha h2 hval)))
    · exact Fin.ext (h1.trans h2.symm)
  · have h1 : b₁.val < matchingCount n := (val_lt_or_eq_matchingCount b₁).resolve_right
      fun hb₁m ↦ hb₁ (Fin.ext (ha.trans hb₁m.symm))
    have h2 : b₂.val < matchingCount n := (val_lt_or_eq_matchingCount b₂).resolve_right
      fun hb₂m ↦ hb₂ (Fin.ext (ha.trans hb₂m.symm))
    split_ifs at hval <;> try omega
    exact Fin.ext (eq_of_two_mul_mod_eq_of_odd hodd h1 h2 hval)

/-- The `c`-th matching subgraph `M_c` (`c : Fin (matchingCount n)`) of `K_n` induced by
`kirkmanColor hn`. -/
def kirkmanMatching {n : ℕ} (hn : 2 ≤ n) (c : Fin (matchingCount n)) : SimpleGraph (Fin n) where
  Adj a b := a ≠ b ∧ kirkmanColor hn a b = c
  symm := ⟨fun _ _ ⟨hne, hc⟩ ↦ ⟨hne.symm, (kirkmanColor_symm hn _ _).trans hc⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

@[simp, grind =] theorem kirkmanMatching_adj {n : ℕ} (hn : 2 ≤ n)
    (c : Fin (matchingCount n)) {a b : Fin n} :
    (kirkmanMatching hn c).Adj a b ↔ a ≠ b ∧ kirkmanColor hn a b = c := by rfl

theorem kirkmanMatching_subsingleton {n : ℕ} (hn : 2 ≤ n) (c : Fin (matchingCount n))
    {a b₁ b₂ : Fin n} (h₁ : (kirkmanMatching hn c).Adj a b₁)
    (h₂ : (kirkmanMatching hn c).Adj a b₂) : b₁ = b₂ := by
  rw [kirkmanMatching_adj] at h₁ h₂
  exact kirkmanColor_injective_right hn h₁.1 h₂.1 (h₁.2.trans h₂.2.symm)

theorem disjoint_kirkmanMatching {n : ℕ} (hn : 2 ≤ n) {c₁ c₂ : Fin (matchingCount n)}
    (hc : c₁ ≠ c₂) : Disjoint (kirkmanMatching hn c₁) (kirkmanMatching hn c₂) := by
  intro H h₁ h₂ a b hab
  exact hc (((kirkmanMatching_adj hn c₁).mp (h₁ hab)).2.symm.trans
    ((kirkmanMatching_adj hn c₂).mp (h₂ hab)).2)

/-- The complete graph `⊤` on `Fin n` (`2 ≤ n`) is the supremum of the `matchingCount n`
edge-disjoint matchings `kirkmanMatching hn c`. -/
theorem iSup_kirkmanMatching_eq_top {n : ℕ} (hn : 2 ≤ n) :
    (⨆ c : Fin (matchingCount n), kirkmanMatching hn c) = ⊤ := by
  ext a b; simp only [SimpleGraph.iSup_adj, kirkmanMatching_adj, SimpleGraph.top_adj]
  exact ⟨fun ⟨_, hne, _⟩ ↦ hne, fun hne ↦ ⟨kirkmanColor hn a b, hne, rfl⟩⟩

end KirkmanFactorization

/-! ### 3. Cross-Tree Leaf Matching and Degree-`3` Reduction Graph (`reductionGraph`) -/

section ReductionGraph

variable {X : Type*} [Fintype X]

/-- Given two base points `x, y : X`, the leaf index in `Fin (Fintype.card X)` assigning `{x, y}`
to its Kirkman matching class (`0 ≤ j < matchingCount (Fintype.card X)` when `x ≠ y`). -/
noncomputable def pairLeafIndex (x y : X) : Fin (Fintype.card X) :=
  if h2 : 2 ≤ Fintype.card X then
    let eX := Fintype.equivFin X
    Fin.castLE (matchingCount_le (Fintype.card X)) (kirkmanColor h2 (eX x) (eX y))
  else ⟨0, Fintype.card_pos_iff.mpr ⟨x⟩⟩

theorem pairLeafIndex_comm (x y : X) : pairLeafIndex x y = pairLeafIndex y x := by
  dsimp [pairLeafIndex]; split_ifs with h2
  · congr 1; exact kirkmanColor_symm h2 _ _
  · rfl

/-- For every distinct pair `x ≠ y` in `X`, `(pairLeafIndex x y).val < matchingCount |X|`. -/
theorem val_pairLeafIndex_lt_matchingCount {x y : X} (hxy : x ≠ y) :
    (pairLeafIndex x y).val < matchingCount (Fintype.card X) := by
  have _ : Nontrivial X := ⟨⟨x, y, hxy⟩⟩
  have h2 : 2 ≤ Fintype.card X := Fintype.one_lt_card
  simp only [pairLeafIndex, h2, ↓reduceDIte, Fin.val_castLE]
  exact (kirkmanColor h2 (Fintype.equivFin X x) (Fintype.equivFin X y)).isLt

theorem pairLeafIndex_injective_right {x y₁ y₂ : X} (hy₁ : x ≠ y₁) (hy₂ : x ≠ y₂)
    (h : pairLeafIndex x y₁ = pairLeafIndex x y₂) : y₁ = y₂ := by
  have _ : Nontrivial X := ⟨⟨x, y₁, hy₁⟩⟩
  have h2 : 2 ≤ Fintype.card X := Fintype.one_lt_card
  let eX := Fintype.equivFin X
  have hval : (pairLeafIndex x y₁).val = (pairLeafIndex x y₂).val := congrArg Fin.val h
  simp only [pairLeafIndex, h2, ↓reduceDIte, Fin.val_castLE] at hval
  exact eX.injective (kirkmanColor_injective_right h2
    (eX.injective.ne hy₁) (eX.injective.ne hy₂) (Fin.ext hval))

/-- Cross-tree matching adjacency relation on `ReductionVertex X`. -/
def matchingAdj (u v : ReductionVertex X) : Prop :=
  u.base ≠ v.base ∧ u.node = leafNode (pairLeafIndex u.base v.base) ∧
    v.node = leafNode (pairLeafIndex u.base v.base)

@[grind =] theorem matchingAdj_iff {u v : ReductionVertex X} :
    matchingAdj u v ↔ u.base ≠ v.base ∧ u.node = leafNode (pairLeafIndex u.base v.base) ∧
      v.node = leafNode (pairLeafIndex u.base v.base) := by rfl

noncomputable instance instDecidableRelMatchingAdj : DecidableRel (matchingAdj (X := X)) :=
  fun _ _ ↦ Classical.propDecidable _

theorem matchingAdj_symm {u v : ReductionVertex X} (h : matchingAdj u v) : matchingAdj v u := by
  obtain ⟨hne, hu, hv⟩ := matchingAdj_iff.mp h
  rw [pairLeafIndex_comm] at hu hv; exact matchingAdj_iff.mpr ⟨hne.symm, hv, hu⟩

theorem matchingAdj_irrefl (u : ReductionVertex X) : ¬ matchingAdj u u :=
  fun h ↦ (matchingAdj_iff.mp h).1 (rfl : u.base = u.base)

theorem matchingAdj_leafVertex {x y : X} (hxy : x ≠ y) :
    matchingAdj (leafVertex x (pairLeafIndex x y)) (leafVertex y (pairLeafIndex x y)) :=
  matchingAdj_iff.mpr ⟨hxy, rfl, rfl⟩

end ReductionGraph

/-- The degree-`3` reduction graph on `ReductionVertex X` whose edges are the union of `treeAdj`
and the cross-tree Kirkman leaf matching `matchingAdj`. -/
def reductionGraph (X : Type*) [Fintype X] : SimpleGraph (ReductionVertex X) where
  Adj u v := treeAdj u v ∨ matchingAdj u v
  symm := ⟨fun _ _ h ↦ h.elim (Or.inl ∘ treeAdj_symm) (Or.inr ∘ matchingAdj_symm)⟩
  loopless := ⟨fun u h ↦ h.elim (treeAdj_irrefl u) (matchingAdj_irrefl u)⟩

section ReductionGraphProps

variable {X : Type*} [Fintype X]

noncomputable instance instDecidableRelReductionGraphAdj :
    DecidableRel (reductionGraph X).Adj := fun _ _ ↦ Classical.propDecidable _

@[simp, grind =] theorem reductionGraph_adj {u v : ReductionVertex X} :
    (reductionGraph X).Adj u v ↔ treeAdj u v ∨ matchingAdj u v := by rfl

theorem reductionGraph_adj_leafVertex {x y : X} (hxy : x ≠ y) :
    (reductionGraph X).Adj
      (leafVertex x (pairLeafIndex x y)) (leafVertex y (pairLeafIndex x y)) :=
  reductionGraph_adj.mpr (Or.inr (matchingAdj_leafVertex hxy))

theorem treeHeight_pos : 0 < treeHeight X := by rw [treeHeight_def]; exact Nat.succ_pos _

theorem one_le_treeHeight_cast : (1 : ℝ) ≤ (treeHeight X : ℝ) := by
  exact_mod_cast Nat.succ_le_of_lt treeHeight_pos

private lemma one_half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
  have h2 : Real.exp (1 / 2) ≤ 2 := by
    rw [show (1 / 2 : ℝ) = -(-1 / 2) by ring, Real.exp_neg]
    exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  rw [← Real.log_exp (1 / 2 : ℝ)]; exact Real.log_le_log (Real.exp_pos _) h2

private lemma one_half_le_log_card [Nontrivial X] : (1 / 2 : ℝ) ≤ Real.log (Fintype.card X) := by
  have h2 : (2 : ℝ) ≤ (Fintype.card X : ℝ) := by
    exact_mod_cast (Fintype.one_lt_card (α := X) : 2 ≤ Fintype.card X)
  exact one_half_le_log_two.trans (Real.log_le_log (by norm_num) h2)

private lemma log_card_add_one_le_three_mul_log_card [Nontrivial X] :
    Real.log (Fintype.card X) + 1 ≤ 3 * Real.log (Fintype.card X) := by
  linarith [one_half_le_log_card (X := X)]

/-- Upper bound `(treeHeight X : ℝ) ≤ 2 * (Real.log (Fintype.card X) + 1)`. -/
theorem treeHeight_cast_le [Nontrivial X] :
    (treeHeight X : ℝ) ≤ 2 * (Real.log (Fintype.card X) + 1) := by
  have hcard_pos : 0 < Fintype.card X := Fintype.card_pos
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := one_half_le_log_two
  have hpow : (2 : ℝ) ^ Nat.log 2 (Fintype.card X) ≤ (Fintype.card X : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hlog_pow :
      (Nat.log 2 (Fintype.card X) : ℝ) * Real.log 2 ≤ Real.log (Fintype.card X) := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hpow
  have : (0 : ℝ) ≤ (Nat.log 2 (Fintype.card X) : ℝ) := Nat.cast_nonneg _
  rw [treeHeight_def, Nat.cast_add, Nat.cast_one]; nlinarith

/-- Pure-logarithmic upper bound `(treeHeight X : ℝ) ≤ 6 * Real.log (Fintype.card X)`. -/
theorem treeHeight_cast_le_six_mul_log [Nontrivial X] :
    (treeHeight X : ℝ) ≤ 6 * Real.log (Fintype.card X) := by
  linarith [treeHeight_cast_le (X := X), log_card_add_one_le_three_mul_log_card (X := X)]

private lemma exists_tree_walk_aux [Nontrivial X] (x : X) :
    ∀ (s : ℕ) (k : Fin (2 * Fintype.card X - 1)),
      k.val + 1 < 2 ^ (s + 1) →
      ∃ p : (reductionGraph X).Walk (rootVertex x) ⟨x, k⟩,
        p.length ≤ s ∧ ∀ d ∈ p.darts, treeAdj d.toProd.1 d.toProd.2
  | 0, k, hk => by
    have hk0 : k = rootNode X := by ext; simp only [val_rootNode]; omega
    subst hk0; exact ⟨SimpleGraph.Walk.nil, le_rfl, fun _ hd ↦ False.elim (List.not_mem_nil hd)⟩
  | s + 1, k, hk => by
    by_cases hk0 : k.val = 0
    · have hkeq : k = rootNode X := Fin.ext hk0
      subst hkeq
      exact ⟨SimpleGraph.Walk.nil, Nat.zero_le _, fun _ hd ↦ False.elim (List.not_mem_nil hd)⟩
    · have hkpos : 0 < k.val := Nat.pos_of_ne_zero hk0
      let par : Fin (2 * Fintype.card X - 1) := ⟨(k.val - 1) / 2, by have := k.isLt; omega⟩
      have hpar_bound : par.val + 1 < 2 ^ (s + 1) := by
        have hdiv : par.val + 1 = (k.val + 1) / 2 := by dsimp [par]; omega
        rw [hdiv, Nat.div_lt_iff_lt_mul zero_lt_two, ← Nat.pow_succ]; exact hk
      obtain ⟨q, hq_len, hq_darts⟩ := exists_tree_walk_aux x s par hpar_bound
      have htree : treeAdj ⟨x, par⟩ ⟨x, k⟩ := treeAdj_iff.mpr ⟨rfl, Or.inl ⟨hkpos, rfl⟩⟩
      have hadj : (reductionGraph X).Adj ⟨x, par⟩ ⟨x, k⟩ := reductionGraph_adj.mpr (Or.inl htree)
      refine ⟨q.concat hadj, ?_, ?_⟩
      · rw [SimpleGraph.Walk.length_concat]; exact Nat.add_le_add_right hq_len 1
      · intro d hd
        rw [SimpleGraph.Walk.darts_concat, List.concat_eq_append, List.mem_append,
          List.mem_singleton] at hd
        exact hd.elim (hq_darts d) fun h ↦ h ▸ htree

/-- Every node `⟨x, k⟩` in the binary tree rooted at `x` is reachable from `rootVertex x` by a
walk in `reductionGraph X` of length at most `treeHeight X` consisting purely of `treeAdj` edges. -/
theorem exists_tree_walk_from_rootVertex [Nontrivial X] (x : X)
    (k : Fin (2 * Fintype.card X - 1)) :
    ∃ p : (reductionGraph X).Walk (rootVertex x) ⟨x, k⟩,
      p.length ≤ treeHeight X ∧ ∀ d ∈ p.darts, treeAdj d.toProd.1 d.toProd.2 := by
  refine exists_tree_walk_aux x (treeHeight X) k ?_
  have hlt := Nat.lt_pow_succ_log_self one_lt_two (Fintype.card X)
  have hk := k.isLt; rw [treeHeight_def, Nat.pow_succ]; omega

private lemma matchingAdj_subsingleton {u v₁ v₂ : ReductionVertex X}
    (h₁ : matchingAdj u v₁) (h₂ : matchingAdj u v₂) : v₁ = v₂ := by
  obtain ⟨hne₁, hu₁, hv₁⟩ := matchingAdj_iff.mp h₁
  obtain ⟨hne₂, hu₂, hv₂⟩ := matchingAdj_iff.mp h₂
  have hnode : v₁.node = v₂.node := hv₁.trans ((hu₁.symm.trans hu₂).trans hv₂.symm)
  have hj : pairLeafIndex u.base v₁.base = pairLeafIndex u.base v₂.base :=
    leafNode_injective (hu₁.symm.trans hu₂)
  exact ReductionVertex.ext (pairLeafIndex_injective_right hne₁ hne₂ hj) hnode

private lemma treeAdj_subsingleton_of_leaf {u v₁ v₂ : ReductionVertex X}
    (hu : Fintype.card X - 1 ≤ u.node.val) (h₁ : treeAdj u v₁) (h₂ : treeAdj u v₂) :
    v₁ = v₂ := by
  obtain ⟨hb₁, hc₁ | hp₁⟩ := treeAdj_iff.mp h₁
  · exact False.elim (Nat.not_lt.mpr hu (parent_lt_card_sub_one_of_isTreeChild hc₁))
  obtain ⟨hb₂, hc₂ | hp₂⟩ := treeAdj_iff.mp h₂
  · exact False.elim (Nat.not_lt.mpr hu (parent_lt_card_sub_one_of_isTreeChild hc₂))
  refine ReductionVertex.ext (hb₁.symm.trans hb₂) (Fin.ext ?_)
  rw [← (isTreeChild_iff.mp hp₁).2, ← (isTreeChild_iff.mp hp₂).2]

/-- Every vertex of `reductionGraph X` has degree at most `3`. -/
theorem degree_reductionGraph_le_three (u : ReductionVertex X) :
    (reductionGraph X).degree u ≤ 3 := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  by_cases hu : u.node.val < Fintype.card X - 1
  · let p : ReductionVertex X := ⟨u.base, ⟨(u.node.val - 1) / 2, by have := u.node.isLt; omega⟩⟩
    let c₁ : ReductionVertex X := ⟨u.base, ⟨2 * u.node.val + 1, by omega⟩⟩
    let c₂ : ReductionVertex X := ⟨u.base, ⟨2 * u.node.val + 2, by omega⟩⟩
    have hsub : (reductionGraph X).neighborFinset u ⊆ {p, c₁, c₂} := by
      intro v hv
      rw [SimpleGraph.mem_neighborFinset, reductionGraph_adj, treeAdj_iff, matchingAdj_iff] at hv
      rcases hv with ⟨hbase, hc | hp⟩ | ⟨_, hu_leaf, _⟩
      · obtain ⟨_, hdiv⟩ := isTreeChild_iff.mp hc
        rcases (by omega : v.node.val = 2 * u.node.val + 1 ∨ v.node.val = 2 * u.node.val + 2)
          with h1 | h2
        · have hv1 : v = c₁ := ReductionVertex.ext hbase.symm (Fin.ext h1); simp [hv1]
        · have hv2 : v = c₂ := ReductionVertex.ext hbase.symm (Fin.ext h2); simp [hv2]
      · obtain ⟨_, hdiv⟩ := isTreeChild_iff.mp hp
        have hvp : v = p := ReductionVertex.ext hbase.symm (Fin.ext hdiv.symm); simp [hvp]
      · exfalso
        have := card_sub_one_le_leafNode (pairLeafIndex u.base v.base)
        rw [← hu_leaf] at this; omega
    calc ((reductionGraph X).neighborFinset u).card
        ≤ ({p, c₁, c₂} : Finset (ReductionVertex X)).card := Finset.card_le_card hsub
      _ ≤ ({c₁, c₂} : Finset (ReductionVertex X)).card + 1 := Finset.card_insert_le _ _
      _ ≤ ({c₂} : Finset (ReductionVertex X)).card + 1 + 1 :=
          Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ = 3 := by simp
  · push Not at hu
    let S₁ : Finset (ReductionVertex X) := Finset.univ.filter (treeAdj u)
    let S₂ : Finset (ReductionVertex X) := Finset.univ.filter (matchingAdj u)
    have hsub : (reductionGraph X).neighborFinset u ⊆ S₁ ∪ S₂ := fun v hv ↦ by
      rw [SimpleGraph.mem_neighborFinset, reductionGraph_adj] at hv
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      exact hv.elim (fun h1 ↦ Or.inl ⟨Finset.mem_univ v, h1⟩)
        (fun h2 ↦ Or.inr ⟨Finset.mem_univ v, h2⟩)
    have hcard₁ : S₁.card ≤ 1 := Finset.card_le_one.mpr fun v₁ hv₁ v₂ hv₂ ↦
      treeAdj_subsingleton_of_leaf hu (Finset.mem_filter.mp hv₁).2 (Finset.mem_filter.mp hv₂).2
    have hcard₂ : S₂.card ≤ 1 := Finset.card_le_one.mpr fun v₁ hv₁ v₂ hv₂ ↦
      matchingAdj_subsingleton (Finset.mem_filter.mp hv₁).2 (Finset.mem_filter.mp hv₂).2
    calc ((reductionGraph X).neighborFinset u).card
        ≤ (S₁ ∪ S₂).card := Finset.card_le_card hsub
      _ ≤ S₁.card + S₂.card := Finset.card_union_le S₁ S₂
      _ ≤ 1 + 1 := Nat.add_le_add hcard₁ hcard₂
      _ ≤ 3 := by omega

/-- When `|X| = 2`, every vertex of `reductionGraph X` has degree at most `2`. -/
theorem degree_reductionGraph_le_two_of_card_eq_two (hcard : Fintype.card X = 2)
    (u : ReductionVertex X) : (reductionGraph X).degree u ≤ 2 := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  by_cases hu : u.node.val < Fintype.card X - 1
  · have hu0 : u.node.val = 0 := by omega
    let c₁ : ReductionVertex X := ⟨u.base, ⟨1, by omega⟩⟩
    let c₂ : ReductionVertex X := ⟨u.base, ⟨2, by omega⟩⟩
    have hsub : (reductionGraph X).neighborFinset u ⊆ {c₁, c₂} := by
      intro v hv
      rw [SimpleGraph.mem_neighborFinset, reductionGraph_adj, treeAdj_iff, matchingAdj_iff] at hv
      rcases hv with ⟨hbase, hc | hp⟩ | ⟨_, hu_leaf, _⟩
      · obtain ⟨_, hdiv⟩ := isTreeChild_iff.mp hc
        rcases (by omega : v.node.val = 1 ∨ v.node.val = 2) with h1 | h2
        · have hv1 : v = c₁ := ReductionVertex.ext hbase.symm (Fin.ext h1); simp [hv1]
        · have hv2 : v = c₂ := ReductionVertex.ext hbase.symm (Fin.ext h2); simp [hv2]
      · obtain ⟨hpos, _⟩ := isTreeChild_iff.mp hp
        omega
      · exfalso
        have := card_sub_one_le_leafNode (pairLeafIndex u.base v.base)
        rw [← hu_leaf] at this; omega
    calc ((reductionGraph X).neighborFinset u).card
        ≤ ({c₁, c₂} : Finset (ReductionVertex X)).card := Finset.card_le_card hsub
      _ ≤ ({c₂} : Finset (ReductionVertex X)).card + 1 := Finset.card_insert_le _ _
      _ = 2 := by simp
  · push Not at hu
    let S₁ : Finset (ReductionVertex X) := Finset.univ.filter (treeAdj u)
    let S₂ : Finset (ReductionVertex X) := Finset.univ.filter (matchingAdj u)
    have hsub : (reductionGraph X).neighborFinset u ⊆ S₁ ∪ S₂ := fun v hv ↦ by
      rw [SimpleGraph.mem_neighborFinset, reductionGraph_adj] at hv
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      exact hv.elim (fun h1 ↦ Or.inl ⟨Finset.mem_univ v, h1⟩)
        (fun h2 ↦ Or.inr ⟨Finset.mem_univ v, h2⟩)
    have hcard₁ : S₁.card ≤ 1 := Finset.card_le_one.mpr fun v₁ hv₁ v₂ hv₂ ↦
      treeAdj_subsingleton_of_leaf hu (Finset.mem_filter.mp hv₁).2 (Finset.mem_filter.mp hv₂).2
    have hcard₂ : S₂.card ≤ 1 := Finset.card_le_one.mpr fun v₁ hv₁ v₂ hv₂ ↦
      matchingAdj_subsingleton (Finset.mem_filter.mp hv₁).2 (Finset.mem_filter.mp hv₂).2
    calc ((reductionGraph X).neighborFinset u).card
        ≤ (S₁ ∪ S₂).card := Finset.card_le_card hsub
      _ ≤ S₁.card + S₂.card := Finset.card_union_le S₁ S₂
      _ ≤ 1 + 1 := Nat.add_le_add hcard₁ hcard₂

/-- When `3 ≤ |X|`, `reductionGraph X` attains degree `3` at node `1` of any base point. -/
theorem exists_degree_reductionGraph_eq_three (hcard : 3 ≤ Fintype.card X) :
    ∃ u : ReductionVertex X, (reductionGraph X).degree u = 3 := by
  classical
  have hne : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨x⟩ := hne
  let u : ReductionVertex X := ⟨x, ⟨1, by omega⟩⟩
  let p : ReductionVertex X := ⟨x, ⟨0, by omega⟩⟩
  let c₁ : ReductionVertex X := ⟨x, ⟨3, by omega⟩⟩
  let c₂ : ReductionVertex X := ⟨x, ⟨4, by omega⟩⟩
  have hp : p ∈ (reductionGraph X).neighborFinset u := by
    rw [SimpleGraph.mem_neighborFinset, reductionGraph_adj]
    exact Or.inl (treeAdj_iff.mpr ⟨rfl, Or.inr (isTreeChild_iff.mpr
      ⟨by dsimp [u]; omega, by dsimp [u, p]⟩)⟩)
  have hc₁ : c₁ ∈ (reductionGraph X).neighborFinset u := by
    rw [SimpleGraph.mem_neighborFinset, reductionGraph_adj]
    exact Or.inl (treeAdj_iff.mpr ⟨rfl, Or.inl (isTreeChild_iff.mpr
      ⟨by dsimp [c₁]; omega, by dsimp [u, c₁]⟩)⟩)
  have hc₂ : c₂ ∈ (reductionGraph X).neighborFinset u := by
    rw [SimpleGraph.mem_neighborFinset, reductionGraph_adj]
    exact Or.inl (treeAdj_iff.mpr ⟨rfl, Or.inl (isTreeChild_iff.mpr
      ⟨by dsimp [c₂]; omega, by dsimp [u, c₂]⟩)⟩)
  have hsub : ({p, c₁, c₂} : Finset (ReductionVertex X)) ⊆ (reductionGraph X).neighborFinset u := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> assumption
  have h3 : 3 ≤ (reductionGraph X).degree u := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hcard3 : ({p, c₁, c₂} : Finset (ReductionVertex X)).card = 3 := by
      have hpc₁ : p ≠ c₁ := fun h ↦ by have := congrArg (fun w ↦ w.node.val) h; simp [p, c₁] at this
      have hpc₂ : p ≠ c₂ := fun h ↦ by have := congrArg (fun w ↦ w.node.val) h; simp [p, c₂] at this
      have hc₁₂ : c₁ ≠ c₂ := fun h ↦ by
        have := congrArg (fun w ↦ w.node.val) h; simp [c₁, c₂] at this
      rw [Finset.card_insert_of_notMem (by simp [hpc₁, hpc₂]),
        Finset.card_insert_of_notMem (by simp [hc₁₂]), Finset.card_singleton]
    exact hcard3 ▸ Finset.card_le_card hsub
  exact ⟨u, Nat.le_antisymm (degree_reductionGraph_le_three u) h3⟩

end ReductionGraphProps

/-! ### 4. Walk Bound (Claim 3.3) and Distortion Transfer -/

section ClaimAndTransfer

/-- Step-length scale `δ * Metric.minPairDist X / (8 * D ^ 2 * treeHeight X)` separating adjacent
nodes along each binary tree on `ReductionVertex X`. -/
noncomputable def reductionStep (X : Type*) [MetricSpace X] [Fintype X] (D δ : ℝ) : ℝ :=
  δ * Metric.minPairDist X / (8 * D ^ 2 * (treeHeight X : ℝ))

theorem reductionStep_def (X : Type*) [MetricSpace X] [Fintype X] (D δ : ℝ) :
    reductionStep X D δ = δ * Metric.minPairDist X / (8 * D ^ 2 * (treeHeight X : ℝ)) := by rfl

variable {X Y : Type*} [MetricSpace X] [Fintype X] [PseudoMetricSpace Y]

/-- Positivity of `reductionStep X D δ` on nontrivial `X` when `0 < D` and `0 < δ`. -/
theorem reductionStep_pos [Nontrivial X] {D δ : ℝ} (hD : 0 < D) (hδ : 0 < δ) :
    0 < reductionStep X D δ := by
  rw [reductionStep_def]
  have hmin : 0 < Metric.minPairDist X := Metric.minPairDist_pos
  have hL : (0 : ℝ) < (treeHeight X : ℝ) := by exact_mod_cast treeHeight_pos (X := X)
  positivity

/-- When `1 ≤ D` and `δ ≤ 1`, twice `reductionStep X D δ` is at most `Metric.minPairDist X`. -/
theorem two_mul_reductionStep_le_minPairDist {D δ : ℝ} (hD : 1 ≤ D) (hδ₁ : δ ≤ 1) :
    2 * reductionStep X D δ ≤ Metric.minPairDist X := by
  rw [reductionStep_def]
  have hmin : 0 ≤ Metric.minPairDist X := Metric.minPairDist_nonneg
  have hL : (1 : ℝ) ≤ (treeHeight X : ℝ) := one_le_treeHeight_cast
  have hD2 : (1 : ℝ) ≤ D ^ 2 := by nlinarith
  have hdenom : (8 : ℝ) ≤ 8 * D ^ 2 * (treeHeight X : ℝ) := by nlinarith
  rw [← mul_div_assoc, div_le_iff₀ (by linarith)]; nlinarith

/-- Root-to-node distance bound: if a pseudometric on `ReductionVertex X` bounds all `treeAdj`
edges by `reductionStep X D δ` (`0 < D`, `0 ≤ δ`) and `h : ReductionVertex X → Y` expands every
edge of `reductionGraph X` by at most `D' * r` with `0 ≤ r` and `0 ≤ D' ≤ D`, then
`dist (h (rootVertex x)) (h ⟨x, k⟩) ≤ r * (δ / (8 * D)) * Metric.minPairDist X`. -/
theorem dist_node_le_of_edge_bound [Nontrivial X] {instZ : PseudoMetricSpace (ReductionVertex X)}
    {D D' δ r : ℝ} {h : ReductionVertex X → Y} (hD : 0 < D) (hD'_nonneg : 0 ≤ D') (hD' : D' ≤ D)
    (hδ : 0 ≤ δ) (hr : 0 ≤ r)
    (htree_dist : ∀ ⦃u v : ReductionVertex X⦄, treeAdj u v →
      @dist _ instZ.toDist u v ≤ reductionStep X D δ)
    (hedge : ∀ ⦃u v : ReductionVertex X⦄, (reductionGraph X).Adj u v →
      dist (h u) (h v) ≤ D' * r * @dist _ instZ.toDist u v)
    (x : X) (k : Fin (2 * Fintype.card X - 1)) :
    dist (h (rootVertex x)) (h ⟨x, k⟩) ≤ r * (δ / (8 * D)) * Metric.minPairDist X := by
  let _ : PseudoMetricSpace (ReductionVertex X) := instZ
  obtain ⟨p, hp_len, hp_darts⟩ := exists_tree_walk_from_rootVertex x k
  have hwalk := walk_dist_le_of_edge_bound hr hD'_nonneg hedge p
    (fun s hs ↦ htree_dist (hp_darts s hs))
  have hL_pos : (0 : ℝ) < (treeHeight X : ℝ) := by exact_mod_cast treeHeight_pos (X := X)
  have hα_nonneg : 0 ≤ reductionStep X D δ := by
    rw [reductionStep_def]; have := Metric.minPairDist_nonneg (X := X); positivity
  have hlen_cast : (p.length : ℝ) ≤ (treeHeight X : ℝ) := by exact_mod_cast hp_len
  calc dist (h (rootVertex x)) (h ⟨x, k⟩)
      ≤ r * D' * (p.length : ℝ) * reductionStep X D δ := hwalk
    _ ≤ r * D * (treeHeight X : ℝ) * reductionStep X D δ := by
        have h1 : D' * (p.length : ℝ) ≤ D * (treeHeight X : ℝ) :=
          mul_le_mul hD' hlen_cast (Nat.cast_nonneg _) hD.le
        have h2 : r * D' * (p.length : ℝ) ≤ r * D * (treeHeight X : ℝ) := by
          rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_left h1 hr
        exact mul_le_mul_of_nonneg_right h2 hα_nonneg
    _ = r * (δ / (8 * D)) * Metric.minPairDist X := by
        rw [reductionStep_def]; have := hD.ne'; have := hL_pos.ne'; field_simp

/-- Root-to-leaf distance bound: under the hypotheses of `dist_node_le_of_edge_bound`,
`dist (h (rootVertex x)) (h (leafVertex x j)) ≤ r * (δ / (8 * D)) * Metric.minPairDist X`. -/
theorem dist_leaf_le_of_isLocalEmbedding [Nontrivial X]
    {instZ : PseudoMetricSpace (ReductionVertex X)} {D D' δ r : ℝ} {h : ReductionVertex X → Y}
    (hD : 0 < D) (hD'_nonneg : 0 ≤ D') (hD' : D' ≤ D) (hδ : 0 ≤ δ) (hr : 0 ≤ r)
    (htree_dist : ∀ ⦃u v : ReductionVertex X⦄, treeAdj u v →
      @dist _ instZ.toDist u v ≤ reductionStep X D δ)
    (hedge : ∀ ⦃u v : ReductionVertex X⦄, (reductionGraph X).Adj u v →
      dist (h u) (h v) ≤ D' * r * @dist _ instZ.toDist u v)
    (x : X) (j : Fin (Fintype.card X)) :
    dist (h (rootVertex x)) (h (leafVertex x j)) ≤ r * (δ / (8 * D)) * Metric.minPairDist X := by
  rw [leafVertex_def]
  exact dist_node_le_of_edge_bound hD hD'_nonneg hD' hδ hr htree_dist hedge x (leafNode j)

private lemma distortion_transfer_lt {D δ : ℝ} (hD : 1 ≤ D) (hδ : 0 < δ) (hδD : δ < 4 * D) :
    (D - δ + δ / (4 * D)) / (1 - δ / (4 * D)) < D := by
  have hD_pos : 0 < D := zero_lt_one.trans_le hD
  have hdenom_pos : 0 < 1 - δ / (4 * D) := by rw [sub_pos, div_lt_one (by linarith)]; exact hδD
  rw [div_lt_iff₀ hdenom_pos]
  have h1 : δ / (4 * D) ≤ δ / 4 := div_le_div_of_nonneg_left hδ.le (by norm_num) (by linarith)
  have h2 : D * (1 - δ / (4 * D)) = D - δ / 4 := by have := hD_pos.ne'; field_simp
  linarith

/-- Core distortion transfer from `reductionGraph X` to `X`: if `1 ≤ D`, `0 < δ < 4 * D`, and
`h : ReductionVertex X → Y` is a `(reductionGraph X)`-local `D'`-embedding with `D' ≤ D - δ` on a
pseudometric realization of `ReductionVertex X` where `treeAdj` edges have length at most
`reductionStep X D δ` and corresponding leaves preserve `dist x y`, then the root restriction
`fun x ↦ h (rootVertex x)` has global bi-Lipschitz distortion at most
`(D - δ + δ / (4 * D)) / (1 - δ / (4 * D))`. -/
theorem isBiLipschitzDistortion_root_of_isLocalEmbedding [Nontrivial X]
    {instZ : PseudoMetricSpace (ReductionVertex X)} {D D' δ : ℝ} {h : ReductionVertex X → Y}
    (hD : 1 ≤ D) (hδ : 0 < δ) (hδD : δ < 4 * D) (hD' : D' ≤ D - δ)
    (htree_dist : ∀ ⦃u v : ReductionVertex X⦄, treeAdj u v →
      @dist _ instZ.toDist u v ≤ reductionStep X D δ)
    (hleaf_dist : ∀ (x y : X) (j : Fin (Fintype.card X)),
      @dist _ instZ.toDist (leafVertex x j) (leafVertex y j) = dist x y)
    (hloc : @IsLocalEmbedding _ _ instZ _ (reductionGraph X) D' h) :
    Metric.IsBiLipschitzDistortion
      ((D - δ + δ / (4 * D)) / (1 - δ / (4 * D))) (fun x ↦ h (rootVertex x)) := by
  let _ : PseudoMetricSpace (ReductionVertex X) := instZ
  obtain ⟨hD'_one, r, hr, hedge⟩ := isLocalEmbedding_iff.mp hloc
  have hD_pos : 0 < D := zero_lt_one.trans_le hD
  have hD'_le_D : D' ≤ D := hD'.trans (by linarith)
  have hD'_nonneg : 0 ≤ D' := zero_le_one.trans hD'_one
  have hdenom_pos : 0 < 1 - δ / (4 * D) := by rw [sub_pos, div_lt_one (by linarith)]; exact hδD
  refine Metric.IsBiLipschitzDistortion.of_dist_bounds
    (a := (1 - δ / (4 * D)) * r) (b := (D - δ + δ / (4 * D)) * r)
    (mul_pos hdenom_pos hr) (mul_div_mul_right _ _ hr.ne').le fun x y ↦ ?_
  by_cases hxy : x = y
  · subst hxy; simp
  · let j := pairLeafIndex x y
    obtain ⟨hlo_leaf, hhi_leaf⟩ := hedge (reductionGraph_adj_leafVertex hxy)
    rw [hleaf_dist x y j] at hlo_leaf hhi_leaf
    have hmin_le : Metric.minPairDist X ≤ dist x y := Metric.minPairDist_le_dist hxy
    have herr_nonneg : 0 ≤ r * (δ / (8 * D)) := by positivity
    have hclaim_x' :
        dist (h (rootVertex x)) (h (leafVertex x j)) ≤ r * (δ / (8 * D)) * dist x y :=
      (dist_leaf_le_of_isLocalEmbedding hD_pos hD'_nonneg hD'_le_D hδ.le hr.le htree_dist
        (fun _ _ hadj ↦ (hedge hadj).2) x j).trans (mul_le_mul_of_nonneg_left hmin_le herr_nonneg)
    have hclaim_y' :
        dist (h (rootVertex y)) (h (leafVertex y j)) ≤ r * (δ / (8 * D)) * dist x y :=
      (dist_leaf_le_of_isLocalEmbedding hD_pos hD'_nonneg hD'_le_D hδ.le hr.le htree_dist
        (fun _ _ hadj ↦ (hedge hadj).2) y j).trans (mul_le_mul_of_nonneg_left hmin_le herr_nonneg)
    have hhi_leaf' :
        dist (h (leafVertex x j)) (h (leafVertex y j)) ≤ (D - δ) * r * dist x y := by
      refine hhi_leaf.trans ?_
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right hD' (mul_nonneg hr.le dist_nonneg)
    have hhalf : r * (δ / (8 * D)) * dist x y + r * (δ / (8 * D)) * dist x y =
        (δ / (4 * D)) * r * dist x y := by ring
    constructor
    · have h1 := dist_triangle (h (leafVertex x j)) (h (rootVertex x)) (h (leafVertex y j))
      have h2 := dist_triangle (h (rootVertex x)) (h (rootVertex y)) (h (leafVertex y j))
      rw [dist_comm (h (leafVertex x j)) (h (rootVertex x))] at h1; linarith
    · have h1 := dist_triangle (h (rootVertex x)) (h (leafVertex x j)) (h (rootVertex y))
      have h2 := dist_triangle (h (leafVertex x j)) (h (leafVertex y j)) (h (rootVertex y))
      rw [dist_comm (h (leafVertex y j)) (h (rootVertex y))] at h2; linarith

/-- If every global embedding `f : X → Y` with `Metric.IsBiLipschitzDistortion D₀ f` satisfies
`D ≤ D₀` (`1 ≤ D`), then for any `0 < δ < 4 * D`, every `(reductionGraph X)`-local `D'`-embedding
`h : ReductionVertex X → Y` satisfies `D - δ ≤ D'`. -/
theorem sub_le_of_isLocalEmbedding_reductionGraph [Nontrivial X]
    {instZ : PseudoMetricSpace (ReductionVertex X)} {D D' δ : ℝ} {h : ReductionVertex X → Y}
    (hD : 1 ≤ D) (hδ : 0 < δ) (hδD : δ < 4 * D)
    (htree_dist : ∀ ⦃u v : ReductionVertex X⦄, treeAdj u v →
      @dist _ instZ.toDist u v ≤ reductionStep X D δ)
    (hleaf_dist : ∀ (x y : X) (j : Fin (Fintype.card X)),
      @dist _ instZ.toDist (leafVertex x j) (leafVertex y j) = dist x y)
    (hX_lb : ∀ (f : X → Y) (D₀ : ℝ), Metric.IsBiLipschitzDistortion D₀ f → D ≤ D₀)
    (hloc : @IsLocalEmbedding _ _ instZ _ (reductionGraph X) D' h) :
    D - δ ≤ D' := by
  by_contra hlt; push Not at hlt
  have hroot := isBiLipschitzDistortion_root_of_isLocalEmbedding hD hδ hδD hlt.le
    htree_dist hleaf_dist hloc
  exact not_lt_of_ge (hX_lb (fun x ↦ h (rootVertex x)) _ hroot) (distortion_transfer_lt hD hδ hδD)

/-- Real-infimum local distortion lower bound `D - δ ≤ localDistortion (reductionGraph X) h`
whenever `h : ReductionVertex X → Y` admits at least one `(reductionGraph X)`-local embedding. -/
theorem sub_le_localDistortion_reductionGraph [Nontrivial X]
    {instZ : PseudoMetricSpace (ReductionVertex X)} {D δ : ℝ} {h : ReductionVertex X → Y}
    (hD : 1 ≤ D) (hδ : 0 < δ) (hδD : δ < 4 * D)
    (htree_dist : ∀ ⦃u v : ReductionVertex X⦄, treeAdj u v →
      @dist _ instZ.toDist u v ≤ reductionStep X D δ)
    (hleaf_dist : ∀ (x y : X) (j : Fin (Fintype.card X)),
      @dist _ instZ.toDist (leafVertex x j) (leafVertex y j) = dist x y)
    (hX_lb : ∀ (f : X → Y) (D₀ : ℝ), Metric.IsBiLipschitzDistortion D₀ f → D ≤ D₀)
    (hne : ∃ D', @IsLocalEmbedding _ _ instZ _ (reductionGraph X) D' h) :
    D - δ ≤ @localDistortion _ _ instZ _ (reductionGraph X) h := by
  let _ : PseudoMetricSpace (ReductionVertex X) := instZ
  exact le_localDistortion_of_forall_isLocalEmbedding hne fun _ hloc ↦
    sub_le_of_isLocalEmbedding_reductionGraph hD hδ hδD htree_dist hleaf_dist hX_lb hloc

/-- Unconditional `ℝ≥0∞` local distortion lower bound
`ENNReal.ofReal (D - δ) ≤ localEDistortion (reductionGraph X) h` for every map
`h : ReductionVertex X → Y`. -/
theorem ofReal_sub_le_localEDistortion_reductionGraph [Nontrivial X]
    {instZ : PseudoMetricSpace (ReductionVertex X)} {D δ : ℝ}
    (hD : 1 ≤ D) (hδ : 0 < δ) (hδD : δ < 4 * D)
    (htree_dist : ∀ ⦃u v : ReductionVertex X⦄, treeAdj u v →
      @dist _ instZ.toDist u v ≤ reductionStep X D δ)
    (hleaf_dist : ∀ (x y : X) (j : Fin (Fintype.card X)),
      @dist _ instZ.toDist (leafVertex x j) (leafVertex y j) = dist x y)
    (hX_lb : ∀ (f : X → Y) (D₀ : ℝ), Metric.IsBiLipschitzDistortion D₀ f → D ≤ D₀)
    (h : ReductionVertex X → Y) :
    ENNReal.ofReal (D - δ) ≤ @localEDistortion _ _ instZ _ (reductionGraph X) h := by
  let _ : PseudoMetricSpace (ReductionVertex X) := instZ
  exact ofReal_le_localEDistortion_of_forall (f := h) fun _ hloc ↦
    sub_le_of_isLocalEmbedding_reductionGraph hD hδ hδD htree_dist hleaf_dist hX_lb hloc

end ClaimAndTransfer

end Papers.arxiv_2608_15779

end
