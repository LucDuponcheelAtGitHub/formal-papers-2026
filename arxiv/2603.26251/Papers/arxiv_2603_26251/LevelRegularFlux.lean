module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Yizhe Ji, Xiaopan Lian, Kun
   Yang, "Effect of edge-stretching on Steklov eigenvalues and sharp Steklov eigenvalue bounds
   on leaf--boundary trees", arXiv:2603.26251v1, https://arxiv.org/abs/2603.26251. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.BalancedTree
public import Papers.arxiv_2603_26251.DirichletToNeumann

/-!
# Level-Regular Tree Boundaries, Symmetric Branch Flux, and Eigenfunction Construction

This module formalizes the level-regular tree carrier and boundary API (Definition 1.5), the
symmetric branch harmonic potential and normal-derivative flux formula (Lemma 2.7, Eq. (13)), and
the individual zero-sum subtree Steklov eigenfunctions (Eq. (7)) in Section 2.3
(`final2.tex:253-322, 483-527`) of `arXiv:2603.26251v1`.

## Main declarations

- `Papers.arxiv_2603_26251.levelSpanProd`, `levelRegularBoundary`, `depthBoundary`,
  `levelCard_eq_prod`, `card_levelRegularBoundary`, `isBalancedTree_depthBoundary_eq_leafFinset`,
  `levelRegularBoundary_eq_leafFinset` (Definition 1.5).
- `Papers.arxiv_2603_26251.fluxDenom`, `fluxRho`, `fluxRho_def`, `radialFluxSeq`, `branchTree`,
  `branchBoundary`, `branchPotential`, `branch_flux_normalDerivative`: symmetric branch potential
  and flux (Lemma 2.7, Eq. (13)).
- `Papers.arxiv_2603_26251.branchSubVec`, `levelEigenvalue`, `levelEigenvalue_of_mem`,
  `levelEigenvalue_strictAnti`, `levelEigenfunction`, `levelEigenfunction_def`,
  `isSteklovEigenfunction_levelEigenfunction`: eigenvalue formula (Eq. (7)) and Steklov
  eigenfunctions supported below depth-`d` vertices (Theorem 1.6, Steps 1–2).

## Source correspondence

- Definition 1.5 (`final2.tex:255-261, 321`): `levelSpanProd`, `levelCard_eq_prod`,
  `levelRegularBoundary`, `card_levelRegularBoundary`, `depthBoundary`,
  `isBalancedTree_depthBoundary_eq_leafFinset`, `levelRegularBoundary_eq_leafFinset`.
- Lemma 2.7, Eq. (13) (`final2.tex:487-508`): `fluxDenom`, `fluxRho`,
  `radialFluxSeq`, `branchTree`, `branchBoundary`, `branchPotential`,
  `branch_flux_normalDerivative`.
- Eq. (7), Theorem 1.6 Steps 1–2 (`final2.tex:317-320, 511-527`):
  `levelEigenvalue`, `levelEigenvalue_one`, `levelEigenvalue_strictAnti`, `levelEigenfunction`,
  `isSteklovEigenfunction_levelEigenfunction`.

## Formalization Notes

- For `1 ≤ h`, `(balancedTree h c).leafFinset = levelRegularBoundary h c` holds under
  `2 ≤ (c ⟨0, hh⟩ : ℕ)`; when `(c ⟨0, hh⟩ : ℕ) = 1`, the root at depth `0` also has degree `1`
  (see `README.md#formalization-notes` and `NumericalMismatch.lean`).
-/

public section

namespace Papers.arxiv_2603_26251

open Finset Matrix SimpleGraph

section LevelRegularTrees

/-- Product of branching factors `∏_{t = d}^{k - 1} c_t` across levels `[d, k)` (`1` above `h`). -/
@[expose, nolint defsWithUnderscore]
def levelSpanProd {h : ℕ} (c : Fin h → ℕ+) (d k : ℕ) : ℕ :=
  ∏ t ∈ Finset.Ico d k, if ht : t < h then (c ⟨t, ht⟩ : ℕ) else 1

theorem levelSpanProd_def {h : ℕ} (c : Fin h → ℕ+) (d k : ℕ) :
    levelSpanProd c d k = ∏ t ∈ Finset.Ico d k, if ht : t < h then (c ⟨t, ht⟩ : ℕ) else 1 := rfl

@[simp]
theorem levelSpanProd_self {h : ℕ} (c : Fin h → ℕ+) (d : ℕ) : levelSpanProd c d d = 1 := by
  simp [levelSpanProd_def]

theorem levelSpanProd_pos {h : ℕ} (c : Fin h → ℕ+) (d k : ℕ) : 0 < levelSpanProd c d k :=
  Finset.prod_pos fun t _ ↦ by split_ifs with ht <;> [exact (c ⟨t, ht⟩).pos; exact one_pos]

theorem levelSpanProd_succ_of_lt {h : ℕ} (c : Fin h → ℕ+) {d k : ℕ} (hdk : d ≤ k) (hkh : k < h) :
    levelSpanProd c d (k + 1) = levelSpanProd c d k * (c ⟨k, hkh⟩ : ℕ) := by
  rw [levelSpanProd_def, Finset.prod_Ico_succ_top hdk, dite_eq_left hkh, levelSpanProd_def]

theorem levelSpanProd_eq_mul_succ {h : ℕ} (c : Fin h → ℕ+) {d k : ℕ} (hdk : d < k) (hdh : d < h) :
    levelSpanProd c d k = (c ⟨d, hdh⟩ : ℕ) * levelSpanProd c (d + 1) k := by
  rw [levelSpanProd_def, Finset.prod_eq_prod_Ico_succ_bot hdk, dite_eq_left hdh, levelSpanProd_def]

theorem levelSpanProd_mul_levelSpanProd {h : ℕ} (c : Fin h → ℕ+) {a b k : ℕ}
    (hab : a ≤ b) (hbk : b ≤ k) :
    levelSpanProd c a b * levelSpanProd c b k = levelSpanProd c a k := by
  rw [levelSpanProd_def, levelSpanProd_def, levelSpanProd_def,
    Finset.prod_Ico_consecutive _ hab hbk]

theorem levelSpanProd_zero_eq_levelCard {h : ℕ} (c : Fin h → ℕ+) :
    ∀ k ≤ h, levelSpanProd c 0 k = levelCard h c k
  | 0, _ => by simp
  | k + 1, hk => by
    have hkh : k < h := Nat.lt_of_succ_le hk
    rw [levelSpanProd_succ_of_lt c (Nat.zero_le k) hkh,
      levelSpanProd_zero_eq_levelCard c k (Nat.le_of_succ_le hk), levelCard_succ_of_lt hkh]

theorem levelCard_mul_levelSpanProd {h : ℕ} (c : Fin h → ℕ+) {d k : ℕ}
    (hdk : d ≤ k) (hkh : k ≤ h) : levelCard h c d * levelSpanProd c d k = levelCard h c k := by
  rw [← levelSpanProd_zero_eq_levelCard c d (hdk.trans hkh),
    ← levelSpanProd_zero_eq_levelCard c k hkh,
    levelSpanProd_mul_levelSpanProd c (Nat.zero_le d) hdk]

/-- Product formula `N_d = ∏_{t = 0}^{d - 1} c_t` for the vertex count at depth `d ≤ h`. -/
theorem levelCard_eq_prod {h : ℕ} (c : Fin h → ℕ+) {d : ℕ} (hd : d ≤ h) :
    levelCard h c d = ∏ t : Fin d, (c ⟨t.1, lt_of_lt_of_le t.2 hd⟩ : ℕ) := by
  rw [← levelSpanProd_zero_eq_levelCard c d hd, levelSpanProd_def, Nat.Ico_zero_eq_range,
    Finset.prod_range]
  exact Finset.prod_congr rfl fun t _ ↦ dite_eq_left (lt_of_lt_of_le t.2 hd)

/-- Boundary of `SimpleGraph.balancedTree h c` consisting of all vertices at depth `h`. -/
@[expose, nolint defsWithUnderscore]
def levelRegularBoundary (h : ℕ) (c : Fin h → ℕ+) : Finset (BalancedTreeVertex h c) :=
  Finset.univ.filter fun v ↦ v.level.val = h

theorem levelRegularBoundary_def (h : ℕ) (c : Fin h → ℕ+) :
    levelRegularBoundary h c = Finset.univ.filter fun v ↦ v.level.val = h := rfl

@[simp]
theorem mem_levelRegularBoundary {h : ℕ} {c : Fin h → ℕ+} {v : BalancedTreeVertex h c} :
    v ∈ levelRegularBoundary h c ↔ v.level.val = h := by simp [levelRegularBoundary_def]

theorem levelRegularBoundary_nonempty (h : ℕ) (c : Fin h → ℕ+) :
    (levelRegularBoundary h c).Nonempty :=
  ⟨⟨⟨h, Nat.lt_succ_self h⟩, ⟨0, levelCard_pos le_rfl⟩⟩, by simp⟩

/-- Number of vertices at depth `d` in `SimpleGraph.balancedTree h c`. -/
theorem card_level_eq_levelCard (h : ℕ) (c : Fin h → ℕ+) (d : ℕ) :
    (Finset.univ.filter fun v : BalancedTreeVertex h c ↦ v.level.val = d).card =
      if d ≤ h then levelCard h c d else 0 := by
  split_ifs with hd
  · rw [← Finset.card_fin (levelCard h c d)]; symm
    refine Finset.card_bij (fun i _ ↦ ⟨⟨d, Nat.lt_succ_of_le hd⟩, i⟩)
      (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
      (fun _ _ _ _ hEq ↦ Fin.ext (by simpa using (BalancedTreeVertex.ext_iff_val.mp hEq).2))
      (fun v hv ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    exact ⟨Fin.cast (congrArg (levelCard h c) hv) v.idx, Finset.mem_univ _,
      BalancedTreeVertex.ext_iff_val.mpr ⟨Fin.ext hv.symm, rfl⟩⟩
  · refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun v _ hv ↦ ?_)
    have hvlt := v.level.isLt; omega

/-- Number of boundary vertices at depth `h`: `|δΩ| = N_h`. -/
@[simp]
theorem card_levelRegularBoundary (h : ℕ) (c : Fin h → ℕ+) :
    (levelRegularBoundary h c).card = levelCard h c h := by
  rw [levelRegularBoundary_def, card_level_eq_levelCard, ite_eq_left le_rfl]

/-- Depth-`h` vertex set of an arbitrary finite rooted graph `(G, o)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def depthBoundary {V : Type*} [Fintype V] (G : SimpleGraph V) (o : V) (h : ℕ) :
    Finset V := by classical exact Finset.univ.filter fun v ↦ G.vertexLength o v = h

theorem mem_depthBoundary {V : Type*} [Fintype V] (G : SimpleGraph V) (o : V) (h : ℕ) (v : V) :
    v ∈ depthBoundary G o h ↔ G.vertexLength o v = h := by classical simp [depthBoundary]

/-- For any finite balanced tree `(G, hG, o)` of height `1 ≤ h` with `2 ≤ c 0`, the unrooted
leaf set `G.leafFinset` coincides with the depth-`h` boundary `depthBoundary G o h`. -/
theorem isBalancedTree_depthBoundary_eq_leafFinset {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.IsTree) {o : V} {h : ℕ} (hh : 1 ≤ h)
    {c : Fin h → ℕ+} (hbal : hG.IsBalancedTree o h c) (hc0 : 2 ≤ (c ⟨0, hh⟩ : ℕ)) :
    depthBoundary G o h = G.leafFinset := by
  classical
  obtain ⟨h0, hj, hl⟩ := (hG.isBalancedTree_iff_degree hh c).mp hbal
  ext v; rw [mem_depthBoundary, G.mem_leafFinset, G.isLeaf_iff_degree_eq_one]
  refine ⟨hl v, fun hdeg ↦ ?_⟩
  have hle := ((hG.isBalancedTree_def o h c).mp hbal).1 v
  rcases Nat.eq_zero_or_pos (G.vertexLength o v) with hv0 | hvpos
  · rw [hG.vertexLength_eq_zero_iff.mp hv0, h0] at hdeg; omega
  · by_contra hvne
    have hvlt : G.vertexLength o v < h := lt_of_le_of_ne hle hvne
    have hdv := hj ⟨G.vertexLength o v, hvlt⟩ v hvpos rfl
    have hcpos := (c ⟨G.vertexLength o v, hvlt⟩).pos; omega

/-- For `1 ≤ h` and `2 ≤ c 0`, `levelRegularBoundary h c` equals `(balancedTree h c).leafFinset`. -/
theorem levelRegularBoundary_eq_leafFinset {h : ℕ} (hh : 1 ≤ h) {c : Fin h → ℕ+}
    (hc0 : 2 ≤ (c ⟨0, hh⟩ : ℕ)) :
    levelRegularBoundary h c = (balancedTree h c).leafFinset := by
  have hEq : levelRegularBoundary h c =
      depthBoundary (balancedTree h c) (balancedTreeRoot h c) h := by
    ext v; rw [mem_levelRegularBoundary, mem_depthBoundary, vertexLength_balancedTreeRoot]
  exact hEq.trans (isBalancedTree_depthBoundary_eq_leafFinset (balancedTree_isTree h c) hh
    (IsTree.isBalancedTree_balancedTree h c) hc0)

end LevelRegularTrees

section SymmetricBranchFlux

/-- Denominator `1 + b_{r-1} + ⋯ + b_0 b_1 ⋯ b_{r-1}` in `eq:rho`. -/
@[expose, nolint defsWithUnderscore]
def fluxDenom {r : ℕ} (b : Fin r → ℕ+) : ℝ :=
  ∑ t : Fin (r + 1), (levelSpanProd b t.1 r : ℝ)

theorem one_le_fluxDenom {r : ℕ} (b : Fin r → ℕ+) : 1 ≤ fluxDenom b := by
  have hsingle := Finset.single_le_sum (f := fun t : Fin (r + 1) ↦ (levelSpanProd b t.1 r : ℝ))
    (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ (Fin.last r))
  simpa [fluxDenom] using hsingle

theorem fluxDenom_pos {r : ℕ} (b : Fin r → ℕ+) : 0 < fluxDenom b :=
  lt_of_lt_of_le zero_lt_one (one_le_fluxDenom b)

/-- Branch flux `ρ(b) = 1 / (1 + b_{r-1} + ⋯ + b_0 ⋯ b_{r-1})` (`eq:rho`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def fluxRho {r : ℕ} (b : Fin r → ℕ+) : ℝ := 1 / fluxDenom b

theorem fluxRho_def {r : ℕ} (b : Fin r → ℕ+) : fluxRho b = 1 / fluxDenom b := rfl

theorem fluxRho_pos {r : ℕ} (b : Fin r → ℕ+) : 0 < fluxRho b :=
  div_pos zero_lt_one (fluxDenom_pos b)

theorem fluxRho_le_one {r : ℕ} (b : Fin r → ℕ+) : fluxRho b ≤ 1 :=
  (div_le_one (fluxDenom_pos b)).mpr (one_le_fluxDenom b)

@[simp]
theorem fluxRho_zero (b : Fin 0 → ℕ+) : fluxRho b = 1 := by simp [fluxRho, fluxDenom]

/-- Radial harmonic sequence `a_t` (`0 ≤ t ≤ r + 1`) on an attached branch tree, with `a_0 = 0`,
`a_{r+1} = 1`, and `a_{t+1} - a_t = ρ(b) ∏_{s = t}^{r - 1} b_s`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def radialFluxSeq {r : ℕ} (b : Fin r → ℕ+) (t : ℕ) : ℝ :=
  fluxRho b * ∑ s ∈ Finset.range t, (levelSpanProd b s r : ℝ)

@[simp]
theorem radialFluxSeq_zero {r : ℕ} (b : Fin r → ℕ+) : radialFluxSeq b 0 = 0 := by
  simp [radialFluxSeq]

@[simp]
theorem radialFluxSeq_succ_self {r : ℕ} (b : Fin r → ℕ+) : radialFluxSeq b (r + 1) = 1 := by
  rw [radialFluxSeq, fluxRho, fluxDenom, ← Fin.sum_univ_eq_sum_range]
  exact one_div_mul_cancel (fluxDenom_pos b).ne'

theorem radialFluxSeq_succ_sub {r : ℕ} (b : Fin r → ℕ+) (t : ℕ) :
    radialFluxSeq b (t + 1) - radialFluxSeq b t = fluxRho b * (levelSpanProd b t r : ℝ) := by
  rw [radialFluxSeq, radialFluxSeq, Finset.sum_range_succ, mul_add]; ring

theorem radialFluxSeq_harmonic {r : ℕ} (b : Fin r → ℕ+) {t : ℕ} (ht : t < r) :
    (radialFluxSeq b (t + 1) - radialFluxSeq b t) +
      (b ⟨t, ht⟩ : ℝ) * (radialFluxSeq b (t + 1) - radialFluxSeq b (t + 2)) = 0 := by
  rw [radialFluxSeq_succ_sub, show radialFluxSeq b (t + 1) - radialFluxSeq b (t + 2) =
    -(radialFluxSeq b (t + 2) - radialFluxSeq b (t + 1)) by ring, radialFluxSeq_succ_sub,
    levelSpanProd_eq_mul_succ b ht ht]
  push_cast; ring

/-- Attached-root branch tree of height `r` (`j - 1`) with an extra vertex `none` joined to the
root `some (balancedTreeRoot r b)` (`lem:flux`). -/
@[expose, nolint defsWithUnderscore]
def branchTree (r : ℕ) (b : Fin r → ℕ+) : SimpleGraph (Option (BalancedTreeVertex r b)) where
  Adj x y := match x, y with
    | .some u, .some v => (balancedTree r b).Adj u v
    | .none, .some v => v = balancedTreeRoot r b
    | .some u, .none => u = balancedTreeRoot r b
    | .none, .none => False
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> simp_all only [adj_comm]⟩
  loopless := ⟨fun x h ↦ by
    cases x with | none => exact h | some u => exact (balancedTree r b).loopless.irrefl u h⟩

@[nolint defsWithUnderscore]
instance instDecidableRelBranchTreeAdj (r : ℕ) (b : Fin r → ℕ+) :
    DecidableRel (branchTree r b).Adj := fun x y ↦ by
  cases x <;> cases y <;> simp only [branchTree] <;> infer_instance

@[simp] theorem branchTree_adj_some_some {r : ℕ} {b : Fin r → ℕ+}
    {u v : BalancedTreeVertex r b} :
    (branchTree r b).Adj (.some u) (.some v) ↔ (balancedTree r b).Adj u v := Iff.rfl

@[simp] theorem branchTree_adj_none_some {r : ℕ} {b : Fin r → ℕ+}
    {v : BalancedTreeVertex r b} :
    (branchTree r b).Adj .none (.some v) ↔ v = balancedTreeRoot r b := Iff.rfl

@[simp] theorem branchTree_adj_some_none {r : ℕ} {b : Fin r → ℕ+}
    {u : BalancedTreeVertex r b} :
    (branchTree r b).Adj (.some u) .none ↔ u = balancedTreeRoot r b := Iff.rfl

theorem not_branchTree_adj_none_none {r : ℕ} {b : Fin r → ℕ+} :
    ¬ (branchTree r b).Adj .none .none := id

/-- Boundary of `branchTree r b` consisting of `none` and all depth-`r` leaves `some x`. -/
@[expose, nolint defsWithUnderscore]
def branchBoundary (r : ℕ) (b : Fin r → ℕ+) : Finset (Option (BalancedTreeVertex r b)) :=
  insert .none ((levelRegularBoundary r b).map ⟨Option.some, Option.some_injective _⟩)

@[simp] theorem none_mem_branchBoundary (r : ℕ) (b : Fin r → ℕ+) :
    (.none : Option (BalancedTreeVertex r b)) ∈ branchBoundary r b := Finset.mem_insert_self _ _

@[simp] theorem some_mem_branchBoundary {r : ℕ} {b : Fin r → ℕ+} {x : BalancedTreeVertex r b} :
    .some x ∈ branchBoundary r b ↔ x ∈ levelRegularBoundary r b := by simp [branchBoundary]

theorem connected_branchTree (r : ℕ) (b : Fin r → ℕ+) : (branchTree r b).Connected := by
  refine Connected.mk fun x y ↦ ?_
  have hreach_none : ∀ z : Option (BalancedTreeVertex r b), (branchTree r b).Reachable z .none
    | .none => Reachable.refl _
    | .some u => by
      obtain ⟨w⟩ := (balancedTree_isTree r b).connected u (balancedTreeRoot r b)
      have hw : (branchTree r b).Reachable (.some u) (.some (balancedTreeRoot r b)) :=
        ⟨w.map (f := ⟨Option.some, fun h ↦ h⟩)⟩
      exact hw.trans (Adj.reachable (by simp))
  exact (hreach_none x).trans (hreach_none y).symm

/-- Explicit harmonic potential on `branchTree r b` taking `0` at `none` and `radialFluxSeq b
(v.level.val + 1)` at `some v`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def branchPotential (r : ℕ) (b : Fin r → ℕ+) :
    Option (BalancedTreeVertex r b) → ℝ :=
  fun z ↦ Option.elim z 0 (fun v ↦ radialFluxSeq b (v.level.val + 1))

private lemma balancedTree_neighborFinset_root (h : ℕ) (c : Fin h → ℕ+) :
    (balancedTree h c).neighborFinset (balancedTreeRoot h c) =
      (balancedTree_isTree h c).childrenFinset (balancedTreeRoot h c) (balancedTreeRoot h c) := by
  ext w; rw [mem_neighborFinset, IsTree.mem_childrenFinset_iff,
    (balancedTree_isTree h c).adj_iff_isChild_or_isChild]
  exact ⟨fun hw ↦ hw.elim id fun hwr ↦ False.elim (hwr.ne_root rfl), Or.inl⟩

private lemma balancedTree_neighborFinset_ne_root {h : ℕ} (c : Fin h → ℕ+)
    {u : BalancedTreeVertex h c} (hu : u ≠ balancedTreeRoot h c) :
    (balancedTree h c).neighborFinset u =
      insert ((balancedTree_isTree h c).treeParent (balancedTreeRoot h c) u)
        ((balancedTree_isTree h c).childrenFinset (balancedTreeRoot h c) u) := by
  ext w; rw [mem_neighborFinset, Finset.mem_insert, IsTree.mem_childrenFinset_iff,
    (balancedTree_isTree h c).adj_iff_isChild_or_isChild,
    ← (balancedTree_isTree h c).treeParent_eq_iff hu, eq_comm, or_comm]

private lemma balancedTree_treeParent_notMem_children {h : ℕ} (c : Fin h → ℕ+)
    {u : BalancedTreeVertex h c} (hu : u ≠ balancedTreeRoot h c) :
    (balancedTree_isTree h c).treeParent (balancedTreeRoot h c) u ∉
      (balancedTree_isTree h c).childrenFinset (balancedTreeRoot h c) u := by
  intro hmem; rw [IsTree.mem_childrenFinset_iff] at hmem
  have h1 := hmem.vertexLength_eq
  have h2 := (balancedTree_isTree h c).vertexLength_treeParent_add_one hu; omega

private lemma balancedTree_level_treeParent {h : ℕ} (c : Fin h → ℕ+)
    {u : BalancedTreeVertex h c} (hu : u ≠ balancedTreeRoot h c) :
    ((balancedTree_isTree h c).treeParent (balancedTreeRoot h c) u).level.val + 1 =
      u.level.val := by
  simpa only [vertexLength_balancedTreeRoot] using
    (balancedTree_isTree h c).vertexLength_treeParent_add_one hu

private lemma balancedTree_discreteLaplacian_radial {h : ℕ} (c : Fin h → ℕ+) (ψ : ℕ → ℝ)
    (u : BalancedTreeVertex h c) :
    (balancedTree h c).discreteLaplacian (fun v ↦ ψ v.level.val) u =
      (if _hu0 : u.level.val = 0 then 0 else ψ u.level.val - ψ (u.level.val - 1)) +
        (if huh : u.level.val < h then
          (c ⟨u.level.val, huh⟩ : ℝ) * (ψ u.level.val - ψ (u.level.val + 1)) else 0) := by
  rw [discreteLaplacian_apply_eq_sum, ← Finset.sum_filter,
    show Finset.univ.filter (fun y ↦ (balancedTree h c).Adj u y) =
      (balancedTree h c).neighborFinset u by ext y; simp]
  have hch_sum : ∑ w ∈ (balancedTree_isTree h c).childrenFinset (balancedTreeRoot h c) u,
        (ψ u.level.val - ψ w.level.val) = if huh : u.level.val < h then
        (c ⟨u.level.val, huh⟩ : ℝ) * (ψ u.level.val - ψ (u.level.val + 1)) else 0 := by
    split_ifs with huh
    · rw [Finset.sum_congr rfl fun w hw ↦ by
        rw [(mem_childrenFinset_balancedTreeRoot_iff.mp hw).1], Finset.sum_const,
        card_childrenFinset_balancedTreeRoot_of_lt huh, nsmul_eq_mul]
    · rw [childrenFinset_balancedTreeRoot_of_ge (Nat.le_of_not_lt huh), Finset.sum_empty]
  by_cases hu : u = balancedTreeRoot h c
  · subst hu; rw [balancedTree_neighborFinset_root, hch_sum]; simp
  · have hu0 : u.level.val ≠ 0 := fun h0 ↦ hu
      ((balancedTree_isTree h c).vertexLength_eq_zero_iff.mp
        (by rw [vertexLength_balancedTreeRoot]; exact h0))
    have hpar := balancedTree_level_treeParent c hu
    have hpar_val : ((balancedTree_isTree h c).treeParent (balancedTreeRoot h c) u).level.val =
        u.level.val - 1 := by omega
    rw [balancedTree_neighborFinset_ne_root c hu,
      Finset.sum_insert (balancedTree_treeParent_notMem_children c hu),
      hpar_val, hch_sum, dite_eq_right hu0]

private lemma branchTree_discreteLaplacian_some (r : ℕ) (b : Fin r → ℕ+)
    (ψ : ℕ → ℝ) (v : BalancedTreeVertex r b) :
    (branchTree r b).discreteLaplacian
      (fun z ↦ Option.elim z (ψ 0) (fun u ↦ ψ (u.level.val + 1))) (.some v) =
      (balancedTree r b).discreteLaplacian (fun u ↦ ψ (u.level.val + 1)) v +
        (if v = balancedTreeRoot r b then ψ 1 - ψ 0 else 0) := by
  rw [discreteLaplacian_apply_eq_sum, discreteLaplacian_apply_eq_sum, Fintype.sum_option]
  by_cases hv : v = balancedTreeRoot r b
  · subst hv; simp [add_comm]
  · simp [hv, add_comm]

/-- **Symmetric branch flux (`lem:flux`, `eq:rho`)**: in the attached-root branch tree
`branchTree (j - 1) b` (`b : Fin (j - 1) → ℕ+`), the harmonic extension of `g` equal to `0` at
`none` and `1` at every leaf `some x` has outward normal derivative `fluxRho b` at every leaf
`x`. -/
theorem branch_flux_normalDerivative {j : ℕ} (b : Fin (j - 1) → ℕ+)
    (g : Option (BalancedTreeVertex (j - 1) b) → ℝ) (hg0 : g .none = 0)
    (hg1 : ∀ x ∈ levelRegularBoundary (j - 1) b, g (.some x) = 1)
    {x : BalancedTreeVertex (j - 1) b} (hx : x ∈ levelRegularBoundary (j - 1) b) :
    (branchTree (j - 1) b).normalDerivative
      (harmonicExt (branchTree (j - 1) b) (branchBoundary (j - 1) b)
        (fun y : {z // z ∈ branchBoundary (j - 1) b} ↦ g y.1)) (.some x) = fluxRho b := by
  have hf_match : branchPotential (j - 1) b =
      fun z ↦ Option.elim z (radialFluxSeq b 0) (fun u ↦ radialFluxSeq b (u.level.val + 1)) := by
    ext z; cases z <;> simp [branchPotential]
  have hf_bnd : ∀ z ∈ branchBoundary (j - 1) b, branchPotential (j - 1) b z = g z := by
    rintro (_ | u) hz
    · simp [branchPotential, hg0]
    · have hu := some_mem_branchBoundary.mp hz
      rw [hg1 u hu, branchPotential, Option.elim_some, mem_levelRegularBoundary.mp hu,
        radialFluxSeq_succ_self]
  have hf_harm : ∀ z, z ∉ branchBoundary (j - 1) b →
      (branchTree (j - 1) b).discreteLaplacian (branchPotential (j - 1) b) z = 0 := by
    rintro (_ | u) hz
    · exact False.elim (hz (none_mem_branchBoundary (j - 1) b))
    · have hur : u.level.val < j - 1 := by
        have hle := Nat.lt_succ_iff.mp u.level.isLt
        have hne : u.level.val ≠ j - 1 := fun heq ↦
          hz (some_mem_branchBoundary.mpr (mem_levelRegularBoundary.mpr heq))
        omega
      rw [hf_match, branchTree_discreteLaplacian_some (j - 1) b (radialFluxSeq b) u,
        balancedTree_discreteLaplacian_radial b (fun k ↦ radialFluxSeq b (k + 1)) u]
      by_cases hu : u = balancedTreeRoot (j - 1) b
      · subst hu
        have hur0 : (0 : ℕ) < j - 1 := by simpa using hur
        simp only [balancedTreeRoot_level, Fin.val_zero, dite_eq_left, hur0, ite_eq_left, zero_add]
        rw [add_comm]; simpa using radialFluxSeq_harmonic b hur0
      · have hu0 : u.level.val ≠ 0 := fun h0 ↦ hu
          ((balancedTree_isTree (j - 1) b).vertexLength_eq_zero_iff.mp
            (by rw [vertexLength_balancedTreeRoot]; exact h0))
        rw [dite_eq_right hu0, dite_eq_left hur, ite_eq_right hu, add_zero,
          show u.level.val - 1 + 1 = u.level.val by omega]
        exact radialFluxSeq_harmonic b hur
  have hext : branchPotential (j - 1) b = harmonicExt (branchTree (j - 1) b)
      (branchBoundary (j - 1) b) (fun y : {z // z ∈ branchBoundary (j - 1) b} ↦ g y.1) := by
    refine (harmonicExt_unique (connected_branchTree (j - 1) b)
      ⟨.none, none_mem_branchBoundary (j - 1) b⟩ (branchPotential (j - 1) b) hf_harm).trans ?_
    congr 1; ext ⟨y, hy⟩; exact hf_bnd y hy
  rw [← hext, normalDerivative_apply, hf_match,
    branchTree_discreteLaplacian_some (j - 1) b (radialFluxSeq b) x,
    balancedTree_discreteLaplacian_radial b (fun k ↦ radialFluxSeq b (k + 1)) x]
  have hxr : x.level.val = j - 1 := mem_levelRegularBoundary.mp hx
  rw [dite_eq_right (by omega : ¬ x.level.val < j - 1), add_zero]
  rcases Nat.eq_zero_or_pos (j - 1) with hr0 | hrpos
  · have hx0 : x.level.val = 0 := by omega
    have hxroot := (balancedTree_isTree (j - 1) b).vertexLength_eq_zero_iff.mp
      (by rw [vertexLength_balancedTreeRoot]; exact hx0)
    rw [dite_eq_left hx0, ite_eq_left hxroot, zero_add]
    simpa [hr0] using radialFluxSeq_succ_sub b 0
  · have hxne : x ≠ balancedTreeRoot (j - 1) b := fun h ↦ by
      rw [h, balancedTreeRoot_level, Fin.val_zero] at hxr; omega
    rw [dite_eq_right (by omega : x.level.val ≠ 0), ite_eq_right hxne, add_zero, hxr,
      show j - 1 - 1 + 1 = j - 1 by omega]
    simpa using radialFluxSeq_succ_sub b (j - 1)

end SymmetricBranchFlux

section EigenvaluesAndEigenfunctions

/-- Suffix branching vector `(c_{d+1}, …, c_{h-1})` of length `h - 1 - d` below depth `d`. -/
@[expose, nolint defsWithUnderscore]
def branchSubVec {h : ℕ} (c : Fin h → ℕ+) (d : Fin h) : Fin (h - 1 - d.1) → ℕ+ :=
  fun t ↦ c ⟨d.1 + 1 + t.1, by omega⟩

theorem levelSpanProd_branchSubVec {h : ℕ} (c : Fin h → ℕ+) (d : Fin h) (s : ℕ) :
    levelSpanProd (branchSubVec c d) s (h - 1 - d.1) = levelSpanProd c (d.1 + 1 + s) h := by
  rw [levelSpanProd_def, levelSpanProd_def]
  refine Finset.prod_bij (fun t _ ↦ d.1 + 1 + t)
    (fun t ht ↦ by simp only [Finset.mem_Ico] at ht ⊢; omega)
    (fun _ _ _ _ hEq ↦ by omega)
    (fun u hu ↦ by simp only [Finset.mem_Ico] at hu; exact ⟨u - (d.1 + 1),
      Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
    (fun t ht ↦ by
      simp only [Finset.mem_Ico] at ht
      rw [dite_eq_left ht.2, dite_eq_left (by omega : d.1 + 1 + t < h)]; rfl)

theorem fluxDenom_branchSubVec {h : ℕ} (c : Fin h → ℕ+) (d : Fin h) :
    fluxDenom (branchSubVec c d) = ∑ k ∈ Finset.Icc (d.1 + 1) h, (levelSpanProd c k h : ℝ) := by
  rw [fluxDenom]
  refine Finset.sum_bij (fun (t : Fin (h - 1 - d.1 + 1)) _ ↦ d.1 + 1 + t.1)
    (fun t _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun _ _ _ _ hEq ↦ Fin.ext (by omega))
    (fun k hk ↦ by simp only [Finset.mem_Icc] at hk; exact ⟨⟨k - (d.1 + 1), by omega⟩,
      Finset.mem_univ _, by dsimp only; omega⟩)
    (fun t _ ↦ by rw [levelSpanProd_branchSubVec c d t.1])

/-- Explicit Steklov eigenvalue `μ_j(c)` (`eq:muj`) for `1 ≤ j ≤ h`:
`μ_j(c) = 1 / (1 + c_{h-1} + ⋯ + ∏_{t = h - j + 1}^{h - 1} c_t)`, with `μ_1(c) = 1`
(returning `0` outside `1 ≤ j ≤ h`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def levelEigenvalue {h : ℕ} (c : Fin h → ℕ+) (j : ℕ) : ℝ :=
  if _hj : 1 ≤ j ∧ j ≤ h then fluxRho (branchSubVec c ⟨h - j, by omega⟩) else 0

theorem levelEigenvalue_of_mem {h : ℕ} (c : Fin h → ℕ+) {j : ℕ} (hj1 : 1 ≤ j) (hjh : j ≤ h) :
    levelEigenvalue c j = fluxRho (branchSubVec c ⟨h - j, by omega⟩) :=
  dite_eq_left ⟨hj1, hjh⟩

theorem levelEigenvalue_eq_fluxRho {h : ℕ} (c : Fin h → ℕ+) (d : Fin h) :
    levelEigenvalue c (h - d.1) = fluxRho (branchSubVec c d) := by
  have hd : 1 ≤ h - d.1 ∧ h - d.1 ≤ h := ⟨by omega, Nat.sub_le h d.1⟩
  have hd_eq : (⟨h - (h - d.1), by omega⟩ : Fin h) = d := Fin.ext (by dsimp only; omega)
  rw [levelEigenvalue, dite_eq_left hd, hd_eq]

theorem levelEigenvalue_pos {h : ℕ} (c : Fin h → ℕ+) {j : ℕ} (hj1 : 1 ≤ j) (hjh : j ≤ h) :
    0 < levelEigenvalue c j := by
  rw [levelEigenvalue, dite_eq_left ⟨hj1, hjh⟩]; exact fluxRho_pos _

theorem levelEigenvalue_le_one {h : ℕ} (c : Fin h → ℕ+) {j : ℕ} (hj1 : 1 ≤ j) (hjh : j ≤ h) :
    levelEigenvalue c j ≤ 1 := by
  rw [levelEigenvalue, dite_eq_left ⟨hj1, hjh⟩]; exact fluxRho_le_one _

@[simp]
theorem levelEigenvalue_one {h : ℕ} (hh : 1 ≤ h) (c : Fin h → ℕ+) : levelEigenvalue c 1 = 1 := by
  have h1 := levelEigenvalue_eq_fluxRho c ⟨h - 1, by omega⟩
  rw [show h - (h - 1) = 1 by omega] at h1
  rw [h1, fluxRho, fluxDenom_branchSubVec, show h - 1 + 1 = h by omega,
    Finset.Icc_self, Finset.sum_singleton, levelSpanProd_self, Nat.cast_one, div_one]

/-- `levelEigenvalue c j` is strictly decreasing in `j` on `1 ≤ j ≤ h`. -/
theorem levelEigenvalue_strictAnti {h : ℕ} (c : Fin h → ℕ+) {j₁ j₂ : ℕ}
    (hj₁ : 1 ≤ j₁) (hj₁₂ : j₁ < j₂) (hj₂ : j₂ ≤ h) :
    levelEigenvalue c j₂ < levelEigenvalue c j₁ := by
  let d₁ : Fin h := ⟨h - j₁, by omega⟩
  let d₂ : Fin h := ⟨h - j₂, by omega⟩
  have h1 : levelEigenvalue c j₁ = fluxRho (branchSubVec c d₁) := by
    simpa [d₁, show h - (h - j₁) = j₁ by omega] using levelEigenvalue_eq_fluxRho c d₁
  have h2 : levelEigenvalue c j₂ = fluxRho (branchSubVec c d₂) := by
    simpa [d₂, show h - (h - j₂) = j₂ by omega] using levelEigenvalue_eq_fluxRho c d₂
  rw [h1, h2, fluxRho, fluxRho, one_div_lt_one_div (fluxDenom_pos _) (fluxDenom_pos _),
    fluxDenom_branchSubVec, fluxDenom_branchSubVec]
  refine Finset.sum_lt_sum_of_subset
    (fun k hk ↦ by
      simp only [Finset.mem_Icc] at hk ⊢; dsimp only [d₁, d₂] at hk ⊢; exact ⟨by omega, hk.2⟩)
    (Finset.mem_Icc.mpr ⟨le_rfl, by dsimp only [d₂]; omega⟩)
    (by simp only [Finset.mem_Icc]; dsimp only [d₁, d₂]; omega)
    (Nat.cast_pos.mpr (levelSpanProd_pos _ _ _)) (fun _ _ _ ↦ Nat.cast_nonneg _)

/-- Explicit Steklov eigenfunction (`thm:levelspec`) supported strictly below the depth-`d` vertex
`vIdx` with zero-sum child weights `α : Fin (c d) → ℝ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def levelEigenfunction {h : ℕ} (c : Fin h → ℕ+) (d : Fin h)
    (vIdx : Fin (levelCard h c d.1)) (α : Fin (c d) → ℝ) (w : BalancedTreeVertex h c) : ℝ :=
  if _hlt : d.1 < w.level.val ∧ w.idx.val / levelSpanProd c d.1 w.level.val = vIdx.1 then
    α ⟨(w.idx.val / levelSpanProd c (d.1 + 1) w.level.val) % (c d : ℕ), Nat.mod_lt _ (c d).pos⟩ *
      radialFluxSeq (branchSubVec c d) (w.level.val - d.1)
  else 0

theorem levelEigenfunction_def {h : ℕ} (c : Fin h → ℕ+) (d : Fin h)
    (vIdx : Fin (levelCard h c d.1)) (α : Fin (c d) → ℝ) (w : BalancedTreeVertex h c) :
    levelEigenfunction c d vIdx α w =
      if _hlt : d.1 < w.level.val ∧ w.idx.val / levelSpanProd c d.1 w.level.val = vIdx.1 then
        α ⟨(w.idx.val / levelSpanProd c (d.1 + 1) w.level.val) % (c d : ℕ),
          Nat.mod_lt _ (c d).pos⟩ * radialFluxSeq (branchSubVec c d) (w.level.val - d.1)
      else 0 := rfl

private lemma balancedTree_div_levelSpanProd_of_adj_succ {h : ℕ} {c : Fin h → ℕ+}
    {u w : BalancedTreeVertex h c} (hl : w.level.val = u.level.val + 1)
    (hadj : (balancedTree h c).Adj u w) {k : ℕ} (hk : k ≤ u.level.val) :
    w.idx.val / levelSpanProd c k w.level.val = u.idx.val / levelSpanProd c k u.level.val := by
  have hul : u.level.val < h := by have hwl := w.level.isLt; omega
  have hsp : levelSpanProd c k w.level.val =
      (c ⟨u.level.val, hul⟩ : ℕ) * levelSpanProd c k u.level.val := by
    rw [hl, levelSpanProd_succ_of_lt c hk hul, mul_comm]
  rw [hsp, ← Nat.div_div_eq_div_mul, (balancedTree_adj_of_succ hl).mp hadj]

private lemma levelEigenfunction_mem_children_of_lt {h : ℕ} {c : Fin h → ℕ+} {d : Fin h}
    {vIdx : Fin (levelCard h c d.1)} {α : Fin (c d) → ℝ} {u w : BalancedTreeVertex h c}
    (hu : d.1 < u.level.val)
    (hw : w ∈ (balancedTree_isTree h c).childrenFinset (balancedTreeRoot h c) u) :
    levelEigenfunction c d vIdx α w =
      if _hanc : u.idx.val / levelSpanProd c d.1 u.level.val = vIdx.1 then
        α ⟨(u.idx.val / levelSpanProd c (d.1 + 1) u.level.val) % (c d : ℕ),
          Nat.mod_lt _ (c d).pos⟩ * radialFluxSeq (branchSubVec c d) (u.level.val + 1 - d.1)
      else 0 := by
  have hl := (mem_childrenFinset_balancedTreeRoot_iff.mp hw).1
  rw [IsTree.mem_childrenFinset_iff] at hw
  have h1 := balancedTree_div_levelSpanProd_of_adj_succ hl hw.adj hu.le
  have h2 := balancedTree_div_levelSpanProd_of_adj_succ hl hw.adj hu
  have hsub : w.level.val - d.1 = u.level.val + 1 - d.1 := by rw [hl]
  rw [levelEigenfunction]
  by_cases hanc : u.idx.val / levelSpanProd c d.1 u.level.val = vIdx.1
  · rw [dite_eq_left ⟨by omega, h1.trans hanc⟩, dite_eq_left hanc, hsub]
    exact congrArg₂ (· * ·) (congrArg α (Fin.ext (by dsimp only; rw [h2]))) rfl
  · rw [dite_eq_right (fun hlt ↦ hanc (h1.symm.trans hlt.2)), dite_eq_right hanc]

private lemma levelEigenfunction_treeParent_of_lt {h : ℕ} {c : Fin h → ℕ+} {d : Fin h}
    {vIdx : Fin (levelCard h c d.1)} {α : Fin (c d) → ℝ} {u : BalancedTreeVertex h c}
    (hu : d.1 < u.level.val) :
    let pu := (balancedTree_isTree h c).treeParent (balancedTreeRoot h c) u
    levelEigenfunction c d vIdx α pu =
      if _hanc : u.idx.val / levelSpanProd c d.1 u.level.val = vIdx.1 then
        α ⟨(u.idx.val / levelSpanProd c (d.1 + 1) u.level.val) % (c d : ℕ),
          Nat.mod_lt _ (c d).pos⟩ * radialFluxSeq (branchSubVec c d) (u.level.val - d.1 - 1)
      else 0 := by
  intro pu
  have hune : u ≠ balancedTreeRoot h c := fun hr ↦ by
    rw [hr, balancedTreeRoot_level, Fin.val_zero] at hu; omega
  have hl : u.level.val = pu.level.val + 1 := (balancedTree_level_treeParent c hune).symm
  have hadj := ((balancedTree_isTree h c).isChild_treeParent hune).adj
  rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hu) with hdu | hdu
  · rw [levelEigenfunction, dite_eq_right (fun hlt ↦ by omega)]
    split_ifs <;> [rw [show u.level.val - d.1 - 1 = 0 by omega, radialFluxSeq_zero, mul_zero]; rfl]
  · have hpu_gt : d.1 < pu.level.val := by omega
    have h1 := balancedTree_div_levelSpanProd_of_adj_succ hl hadj hpu_gt.le
    have h2 := balancedTree_div_levelSpanProd_of_adj_succ hl hadj hpu_gt
    rw [levelEigenfunction]
    by_cases hanc : u.idx.val / levelSpanProd c d.1 u.level.val = vIdx.1
    · rw [dite_eq_left ⟨hpu_gt, h1.symm.trans hanc⟩, dite_eq_left hanc]
      exact congrArg₂ (· * ·) (congrArg α (Fin.ext (by dsimp only; rw [h2])))
        (congrArg _ (by omega))
    · rw [dite_eq_right (fun hlt ↦ hanc (h1.trans hlt.2)), dite_eq_right hanc]

private lemma discreteLaplacian_levelEigenfunction {h : ℕ} (c : Fin h → ℕ+) (d : Fin h)
    (vIdx : Fin (levelCard h c d.1)) {α : Fin (c d) → ℝ} (hα : ∑ p, α p = 0)
    (u : BalancedTreeVertex h c) :
    (balancedTree h c).discreteLaplacian (levelEigenfunction c d vIdx α) u =
      if u.level.val = h then levelEigenvalue c (h - d.1) * levelEigenfunction c d vIdx α u
      else 0 := by
  rw [discreteLaplacian_apply_eq_sum, ← Finset.sum_filter,
    show Finset.univ.filter (fun y ↦ (balancedTree h c).Adj u y) =
      (balancedTree h c).neighborFinset u by ext y; simp]
  rcases lt_trichotomy u.level.val d.1 with hlt | heq | hgt
  · have huf : levelEigenfunction c d vIdx α u = 0 := by
      rw [levelEigenfunction, dite_eq_right (fun hlt' ↦ by omega)]
    have hwf : ∀ w ∈ (balancedTree h c).neighborFinset u,
        levelEigenfunction c d vIdx α w = 0 := fun w hw ↦ by
      have hadj := (mem_neighborFinset _ _ _).mp hw
      rw [balancedTree_adj_iff] at hadj
      rw [levelEigenfunction, dite_eq_right (fun hlt' ↦ by
        rcases hadj with ⟨hl, _⟩ | ⟨hl, _⟩ <;> omega)]
    rw [Finset.sum_eq_zero fun w hw ↦ by rw [huf, hwf w hw, sub_self], ite_eq_right (by omega)]
  · rw [ite_eq_right (by omega : u.level.val ≠ h)]
    have huf : levelEigenfunction c d vIdx α u = 0 := by
      rw [levelEigenfunction, dite_eq_right (fun hlt' ↦ by omega)]
    have hfin_eq : (⟨u.level.val, by omega⟩ : Fin h) = d := Fin.ext heq
    have hch_sum : ∑ w ∈ (balancedTree_isTree h c).childrenFinset (balancedTreeRoot h c) u,
        (levelEigenfunction c d vIdx α u - levelEigenfunction c d vIdx α w) = 0 := by
      rw [huf]
      by_cases huv : u.idx.val = vIdx.1
      · have hbij : ∑ w ∈ (balancedTree_isTree h c).childrenFinset (balancedTreeRoot h c) u,
              (0 - levelEigenfunction c d vIdx α w) =
            ∑ p : Fin (c d), -(α p * radialFluxSeq (branchSubVec c d) 1) := by
          refine Finset.sum_bij'
            (fun w _ ↦ ⟨w.idx.val % (c d : ℕ), Nat.mod_lt _ (c d).pos⟩)
            (fun p _ ↦ ⟨⟨d.1 + 1, by omega⟩, ⟨u.idx.val * (c d : ℕ) + p.1, by
              have hu_lt : u.idx.val < levelCard h c d.1 :=
                u.idx.isLt.trans_eq (congrArg (levelCard h c) heq)
              rw [levelCard_succ_of_lt d.isLt]; nlinarith [p.isLt]⟩⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun p _ ↦ mem_childrenFinset_balancedTreeRoot_iff.mpr ⟨by dsimp only; omega, by
              have hc := congrArg (fun x : Fin h ↦ (c x : ℕ)) hfin_eq; dsimp only
              rw [hc, mul_comm, Nat.mul_add_div (c d).pos, Nat.div_eq_of_lt p.isLt, add_zero]⟩)
            (fun w hw ↦ by
              obtain ⟨_, hdiv'⟩ := mem_childrenFinset_balancedTreeRoot_iff.mp hw
              have hdiv : w.idx.val / (c d : ℕ) = u.idx.val :=
                (congrArg (fun x : Fin h ↦ (c x : ℕ)) hfin_eq) ▸ hdiv'
              refine BalancedTreeVertex.ext_iff_val.mpr ⟨Fin.ext (by dsimp only; omega), ?_⟩
              dsimp only; rw [← hdiv, mul_comm, Nat.div_add_mod])
            (fun p _ ↦ Fin.ext (by
              dsimp only; rw [add_comm _ p.1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.isLt]))
            (fun w hw ↦ by
              obtain ⟨hl, hdiv'⟩ := mem_childrenFinset_balancedTreeRoot_iff.mp hw
              have hdiv : w.idx.val / (c d : ℕ) = u.idx.val :=
                (congrArg (fun x : Fin h ↦ (c x : ℕ)) hfin_eq) ▸ hdiv'
              have hsp : levelSpanProd c d.1 w.level.val = (c d : ℕ) := by
                rw [hl, heq, levelSpanProd_eq_mul_succ c (by omega) d.isLt,
                  levelSpanProd_self, mul_one]
              have hsp1 : levelSpanProd c (d.1 + 1) w.level.val = 1 := by
                rw [hl, heq, levelSpanProd_self]
              rw [levelEigenfunction, dite_eq_left ⟨by omega, by rw [hsp, hdiv, huv]⟩,
                show (⟨(w.idx.val / levelSpanProd c (d.1 + 1) w.level.val) % (c d : ℕ),
                  Nat.mod_lt _ (c d).pos⟩ : Fin (c d)) = ⟨w.idx.val % (c d : ℕ),
                  Nat.mod_lt _ (c d).pos⟩ from Fin.ext (by dsimp only; rw [hsp1, Nat.div_one]),
                show w.level.val - d.1 = 1 by omega]; ring)
        rw [hbij, Finset.sum_neg_distrib, ← Finset.sum_mul, hα, zero_mul, neg_zero]
      · refine Finset.sum_eq_zero fun w hw ↦ ?_
        obtain ⟨hl, hdiv'⟩ := mem_childrenFinset_balancedTreeRoot_iff.mp hw
        have hdiv : w.idx.val / (c d : ℕ) = u.idx.val :=
          (congrArg (fun x : Fin h ↦ (c x : ℕ)) hfin_eq) ▸ hdiv'
        have hsp : levelSpanProd c d.1 w.level.val = (c d : ℕ) := by
          rw [hl, heq, levelSpanProd_eq_mul_succ c (by omega) d.isLt, levelSpanProd_self, mul_one]
        rw [levelEigenfunction, dite_eq_right (fun hlt' ↦ huv (by
          have h2 := hlt'.2; rw [hsp, hdiv] at h2; exact h2)), sub_self]
    by_cases hur : u = balancedTreeRoot h c
    · subst hur; rw [balancedTree_neighborFinset_root, hch_sum]
    · have hpar0 : levelEigenfunction c d vIdx α
          ((balancedTree_isTree h c).treeParent (balancedTreeRoot h c) u) = 0 := by
        have hp := balancedTree_level_treeParent c hur
        rw [levelEigenfunction, dite_eq_right (fun _ ↦ by omega)]
      rw [balancedTree_neighborFinset_ne_root c hur,
        Finset.sum_insert (balancedTree_treeParent_notMem_children c hur),
        hch_sum, huf, hpar0, sub_self, add_zero]
  · have hune : u ≠ balancedTreeRoot h c := fun hr ↦ by
      rw [hr, balancedTreeRoot_level, Fin.val_zero] at hgt; omega
    rw [balancedTree_neighborFinset_ne_root c hune,
      Finset.sum_insert (balancedTree_treeParent_notMem_children c hune)]
    have hpar := levelEigenfunction_treeParent_of_lt (vIdx := vIdx) (α := α) hgt
    dsimp only at hpar
    by_cases huv : u.idx.val / levelSpanProd c d.1 u.level.val = vIdx.1
    · set p : Fin (c d) :=
        ⟨(u.idx.val / levelSpanProd c (d.1 + 1) u.level.val) % (c d : ℕ), Nat.mod_lt _ (c d).pos⟩
      have huf : levelEigenfunction c d vIdx α u =
          α p * radialFluxSeq (branchSubVec c d) (u.level.val - d.1) := by
        rw [levelEigenfunction, dite_eq_left ⟨hgt, huv⟩]
      rw [dite_eq_left huv] at hpar
      by_cases huh : u.level.val = h
      · rw [ite_eq_left huh, childrenFinset_balancedTreeRoot_of_ge (by omega), Finset.sum_empty,
          add_zero, huf, hpar, huh, show h - d.1 - 1 = h - 1 - d.1 by omega,
          levelEigenvalue_eq_fluxRho]
        have hsub := radialFluxSeq_succ_sub (branchSubVec c d) (h - 1 - d.1)
        rw [show h - 1 - d.1 + 1 = h - d.1 by omega, levelSpanProd_self, Nat.cast_one,
          mul_one] at hsub
        have hr1 : radialFluxSeq (branchSubVec c d) (h - d.1) = 1 := by
          rw [show h - d.1 = (h - 1 - d.1) + 1 by omega, radialFluxSeq_succ_self]
        linear_combination α p * hsub - fluxRho (branchSubVec c d) * α p * hr1
      · have hult : u.level.val < h := by have hule := Nat.lt_succ_iff.mp u.level.isLt; omega
        have hch_sum : ∑ w ∈ (balancedTree_isTree h c).childrenFinset (balancedTreeRoot h c) u,
              (levelEigenfunction c d vIdx α u - levelEigenfunction c d vIdx α w) =
            (c ⟨u.level.val, hult⟩ : ℝ) *
              (α p * radialFluxSeq (branchSubVec c d) (u.level.val - d.1) -
                α p * radialFluxSeq (branchSubVec c d) (u.level.val + 1 - d.1)) := by
          have hterm : ∀ w ∈ (balancedTree_isTree h c).childrenFinset (balancedTreeRoot h c) u,
              levelEigenfunction c d vIdx α u - levelEigenfunction c d vIdx α w =
              α p * radialFluxSeq (branchSubVec c d) (u.level.val - d.1) -
                α p * radialFluxSeq (branchSubVec c d) (u.level.val + 1 - d.1) := fun w hw ↦ by
            have hmw := levelEigenfunction_mem_children_of_lt (vIdx := vIdx) (α := α) hgt hw
            rw [dite_eq_left huv] at hmw; rw [huf, hmw]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const,
            card_childrenFinset_balancedTreeRoot_of_lt hult, nsmul_eq_mul]
        rw [ite_eq_right huh, hch_sum, huf, hpar]
        have hharm := radialFluxSeq_harmonic (branchSubVec c d) (t := u.level.val - d.1 - 1)
          (by omega)
        have hbt : (branchSubVec c d ⟨u.level.val - d.1 - 1, by omega⟩ : ℝ) =
            (c ⟨u.level.val, hult⟩ : ℝ) := by
          simp only [branchSubVec, show (⟨d.1 + 1 + (u.level.val - d.1 - 1), by omega⟩ : Fin h) =
            ⟨u.level.val, hult⟩ from Fin.ext (by dsimp only; omega)]
        rw [hbt, show u.level.val - d.1 - 1 + 1 = u.level.val - d.1 by omega,
          show u.level.val - d.1 - 1 + 2 = u.level.val + 1 - d.1 by omega] at hharm
        linear_combination α p * hharm
    · have huf : levelEigenfunction c d vIdx α u = 0 := by
        rw [levelEigenfunction, dite_eq_right (fun hlt' ↦ huv hlt'.2)]
      rw [dite_eq_right huv] at hpar
      have hch0 : ∑ w ∈ (balancedTree_isTree h c).childrenFinset (balancedTreeRoot h c) u,
          (levelEigenfunction c d vIdx α u - levelEigenfunction c d vIdx α w) = 0 :=
        Finset.sum_eq_zero fun w hw ↦ by
          have hmw := levelEigenfunction_mem_children_of_lt (vIdx := vIdx) (α := α) hgt hw
          rw [dite_eq_right huv] at hmw; rw [huf, hmw, sub_self]
      rw [hch0, huf, hpar, sub_self, add_zero, mul_zero, ite_self]

/-- Any nonzero zero-sum child weight vector `α` supported below `vIdx` at depth `d` produces
a Steklov eigenfunction of `(balancedTree h c, levelRegularBoundary h c)` with eigenvalue
`levelEigenvalue c (h - d.1)` (`thm:levelspec`). -/
theorem isSteklovEigenfunction_levelEigenfunction {h : ℕ} (c : Fin h → ℕ+) (d : Fin h)
    (vIdx : Fin (levelCard h c d.1)) {α : Fin (c d) → ℝ} (hne : α ≠ 0) (hα : ∑ p, α p = 0) :
    (balancedTree h c).IsSteklovEigenfunction (levelRegularBoundary h c)
      (levelEigenvalue c (h - d.1)) (levelEigenfunction c d vIdx α) := by
  rw [isSteklovEigenfunction_iff]
  refine ⟨?_, fun u hu ↦ ?_, fun x hx ↦ ?_⟩
  · have hp : ∃ p : Fin (c d), α p ≠ 0 := by by_contra h0; push Not at h0; exact hne (funext h0)
    obtain ⟨p, hp0⟩ := hp
    let S := levelSpanProd c (d.1 + 1) h
    let x : BalancedTreeVertex h c :=
      ⟨⟨h, Nat.lt_succ_self h⟩, ⟨(vIdx.1 * (c d : ℕ) + p.1) * S, by
        rw [← levelCard_mul_levelSpanProd c (Nat.succ_le_of_lt d.isLt) le_rfl]
        exact Nat.mul_lt_mul_of_pos_right
          (by rw [levelCard_succ_of_lt d.isLt]; nlinarith [vIdx.isLt, p.isLt])
          (levelSpanProd_pos c (d.1 + 1) h)⟩⟩
    have hx_divS : x.idx.val / S = vIdx.1 * (c d : ℕ) + p.1 :=
      Nat.mul_div_cancel _ (levelSpanProd_pos c (d.1 + 1) h)
    have hx_divd : x.idx.val / levelSpanProd c d.1 h = vIdx.1 := by
      rw [levelSpanProd_eq_mul_succ c d.isLt d.isLt, mul_comm, ← Nat.div_div_eq_div_mul]
      change (x.idx.val / S) / (c d : ℕ) = vIdx.1
      rw [hx_divS, mul_comm, Nat.mul_add_div (c d).pos, Nat.div_eq_of_lt p.isLt, add_zero]
    refine ⟨x, mem_levelRegularBoundary.mpr rfl, ?_⟩
    rw [levelEigenfunction, dite_eq_left ⟨d.isLt, hx_divd⟩,
      show (⟨(x.idx.val / levelSpanProd c (d.1 + 1) x.level.val) % (c d : ℕ),
        Nat.mod_lt _ (c d).pos⟩ : Fin (c d)) = p from Fin.ext (by
          change (x.idx.val / S) % (c d : ℕ) = p.1
          rw [hx_divS, add_comm _ p.1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.isLt]),
      show radialFluxSeq (branchSubVec c d) (x.level.val - d.1) = 1 by
        simp [show x.level.val - d.1 = (h - 1 - d.1) + 1 by change h - d.1 = _; omega], mul_one]
    exact hp0
  · rw [discreteLaplacian_levelEigenfunction c d vIdx hα u,
      ite_eq_right (fun hEq ↦ hu (mem_levelRegularBoundary.mpr hEq))]
  · rw [discreteLaplacian_levelEigenfunction c d vIdx hα x,
      ite_eq_left (mem_levelRegularBoundary.mp hx)]

end EigenvaluesAndEigenfunctions

end Papers.arxiv_2603_26251
