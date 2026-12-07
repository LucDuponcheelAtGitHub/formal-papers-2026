module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Rosenke, Mark Scheibner,
   "Fanciful Figurines flip Free Flood-It -- Polynomial-Time Miniature Painting on Co-gem-free
   Graphs", arXiv:2602.00690 (v1), https://arxiv.org/abs/2602.00690. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import PaperLib.Combinatorics.StructuralDecomposition.Split
public import Papers.arxiv_2602_00690.NPMembership

/-!
# Shared Graph Classes and Shell Flooding Lemmas (`arXiv:2602.00690v1`)

This module supplies shared infrastructure for Corollary 7 (`cor:painting_hardness`) of Rosenke and
Scheibner (`arXiv:2602.00690v1`):

1. Canonical graph-class predicates for co-comparability graphs, AT-free graphs, grid graphs
   (induced subgraphs of the two-dimensional integer lattice `gridLatticeGraph` on `ℤ × ℤ`),
   rectangular grids (`gridGraph m n = pathGraph m □ pathGraph n`), and templates with at most
   `3` colors (reusing Mathlib's `SimpleGraph.IsTree` and PaperLib's `SimpleGraph.IsSplit`),
   together with `isATFree_of_isCoComparability`.
2. A unified **Shell Flooding Lemma** (`shell_subseq_of_flooding` and
   `flooding_of_common_superseq`) shared by the 3-color tree and 3-color grid reductions.

## Main definitions

* `IsComparabilityGraph`, `IsCoComparabilityGraph`, `HasNeighborAvoidingWalk`,
  `IsAsteroidalTriple`, `IsATFree`, `gridGraph`, `gridLatticeGraph`, `IsGridGraph`,
  `AtMostThreeColors`.
* `rootFloodColors`: subsequence of flood colors played on the component of an anchor vertex.

## Main results

* `isATFree_of_isCoComparability`: every co-comparability graph is AT-free.
* `isGridGraph_gridGraph`, `isGridGraph_of_iso_gridGraph`: rectangular grids are grid graphs.
* `atMostThreeColors_iff_usedColorsSorted`: computable characterization of `AtMostThreeColors`.
* `shell_subseq_of_flooding`, `flooding_of_common_superseq`: bidirectional shell-flooding bridge.
-/

public section

namespace Papers.arxiv_2602_00690

open SimpleGraph Cslib.Complexity

/-! ### Graph class predicates -/

/-- A simple graph is a **comparability graph** if its adjacency relation is the comparability
relation of some partial order on its vertex set. -/
def IsComparabilityGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ r : PartialOrder V, ∀ u v : V, G.Adj u v ↔ r.lt u v ∨ r.lt v u

theorem isComparabilityGraph_iff {V : Type*} {G : SimpleGraph V} :
    IsComparabilityGraph G ↔ ∃ r : PartialOrder V, ∀ u v : V, G.Adj u v ↔ r.lt u v ∨ r.lt v u :=
  Iff.rfl

/-- A simple graph is a **co-comparability graph** if its complement is a comparability graph. -/
def IsCoComparabilityGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  IsComparabilityGraph Gᶜ

theorem isCoComparabilityGraph_iff {V : Type*} {G : SimpleGraph V} :
    IsCoComparabilityGraph G ↔
      ∃ r : PartialOrder V, ∀ u v : V, Gᶜ.Adj u v ↔ r.lt u v ∨ r.lt v u :=
  Iff.rfl

/-- There is a walk in `G` between `u` and `v` avoiding `w` and all neighbors of `w`. -/
def HasNeighborAvoidingWalk {V : Type*} (G : SimpleGraph V) (u v w : V) : Prop :=
  ∃ p : G.Walk u v, ∀ z ∈ p.support, z ≠ w ∧ ¬ G.Adj w z

theorem hasNeighborAvoidingWalk_iff {V : Type*} {G : SimpleGraph V} {u v w : V} :
    HasNeighborAvoidingWalk G u v w ↔
      ∃ p : G.Walk u v, ∀ z ∈ p.support, z ≠ w ∧ ¬ G.Adj w z :=
  Iff.rfl

/-- Three vertices form an **asteroidal triple** if every pair is joined by a walk avoiding the
closed neighborhood of the third. -/
def IsAsteroidalTriple {V : Type*} (G : SimpleGraph V) (x y z : V) : Prop :=
  HasNeighborAvoidingWalk G x y z ∧
    HasNeighborAvoidingWalk G y z x ∧
    HasNeighborAvoidingWalk G z x y

theorem isAsteroidalTriple_iff {V : Type*} {G : SimpleGraph V} {x y z : V} :
    IsAsteroidalTriple G x y z ↔
      HasNeighborAvoidingWalk G x y z ∧
        HasNeighborAvoidingWalk G y z x ∧
        HasNeighborAvoidingWalk G z x y :=
  Iff.rfl

/-- A graph is **AT-free** if it contains no asteroidal triple. -/
def IsATFree {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ x y z : V, ¬ IsAsteroidalTriple G x y z

theorem isATFree_iff {V : Type*} {G : SimpleGraph V} :
    IsATFree G ↔ ∀ x y z : V, ¬ IsAsteroidalTriple G x y z :=
  Iff.rfl

/-- The `m × n` rectangular grid graph `P_m □ P_n` on `Fin m × Fin n`. -/
def gridGraph (m n : ℕ) : SimpleGraph (Fin m × Fin n) :=
  SimpleGraph.pathGraph m □ SimpleGraph.pathGraph n

theorem gridGraph_adj {m n : ℕ} {p q : Fin m × Fin n} :
    (gridGraph m n).Adj p q ↔
      ((p.1.1 + 1 = q.1.1 ∨ q.1.1 + 1 = p.1.1) ∧ p.2 = q.2) ∨
        ((p.2.1 + 1 = q.2.1 ∨ q.2.1 + 1 = p.2.1) ∧ p.1 = q.1) := by
  simp only [gridGraph, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj]

/-- The two-dimensional integer lattice graph on `ℤ × ℤ`, with edges connecting horizontally or
vertically adjacent lattice points (`main.tex`, line 247). -/
@[expose]
def gridLatticeGraph : SimpleGraph (ℤ × ℤ) where
  Adj p q :=
    ((p.1 + 1 = q.1 ∨ q.1 + 1 = p.1) ∧ p.2 = q.2) ∨
      ((p.2 + 1 = q.2 ∨ q.2 + 1 = p.2) ∧ p.1 = q.1)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨h1 | h1, h2⟩ | ⟨h1 | h1, h2⟩
    · exact Or.inl ⟨Or.inr h1, h2.symm⟩
    · exact Or.inl ⟨Or.inl h1, h2.symm⟩
    · exact Or.inr ⟨Or.inr h1, h2.symm⟩
    · exact Or.inr ⟨Or.inl h1, h2.symm⟩⟩
  loopless := ⟨fun p h ↦ by
    rcases h with ⟨h1 | h1, _⟩ | ⟨h1 | h1, _⟩ <;> omega⟩

theorem gridLatticeGraph_adj {p q : ℤ × ℤ} :
    gridLatticeGraph.Adj p q ↔
      ((p.1 + 1 = q.1 ∨ q.1 + 1 = p.1) ∧ p.2 = q.2) ∨
        ((p.2 + 1 = q.2 ∨ q.2 + 1 = p.2) ∧ p.1 = q.1) :=
  Iff.rfl

/-- A graph is a **grid graph** if its vertices can be placed on the two-dimensional integer
lattice `ℤ × ℤ` with edges connecting precisely the horizontally or vertically adjacent vertices
(`main.tex`, line 247), i.e. if it admits an induced embedding into `gridLatticeGraph`. -/
def IsGridGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  Nonempty (G ↪g gridLatticeGraph)

theorem isGridGraph_iff {V : Type*} {G : SimpleGraph V} :
    IsGridGraph G ↔ Nonempty (G ↪g gridLatticeGraph) :=
  Iff.rfl

/-- Every rectangular grid graph `gridGraph m n` is a grid graph. -/
theorem isGridGraph_gridGraph (m n : ℕ) : IsGridGraph (gridGraph m n) := by
  let f : Fin m × Fin n ↪ ℤ × ℤ :=
    ⟨fun p ↦ ((p.1.1 : ℤ), (p.2.1 : ℤ)), fun p q h ↦ by
      have h1 : p.1.1 = q.1.1 := Int.ofNat.inj (congrArg Prod.fst h)
      have h2 : p.2.1 = q.2.1 := Int.ofNat.inj (congrArg Prod.snd h)
      exact Prod.ext (Fin.ext h1) (Fin.ext h2)⟩
  refine ⟨⟨f, fun {p q} ↦ ?_⟩⟩
  change gridLatticeGraph.Adj ((p.1.1 : ℤ), (p.2.1 : ℤ)) ((q.1.1 : ℤ), (q.2.1 : ℤ)) ↔
    (gridGraph m n).Adj p q
  rw [gridLatticeGraph_adj, gridGraph_adj]
  constructor
  · rintro (⟨h1 | h1, h2⟩ | ⟨h1 | h1, h2⟩)
    · exact Or.inl ⟨Or.inl (by omega), Fin.ext (Int.ofNat.inj h2)⟩
    · exact Or.inl ⟨Or.inr (by omega), Fin.ext (Int.ofNat.inj h2)⟩
    · exact Or.inr ⟨Or.inl (by omega), Fin.ext (Int.ofNat.inj h2)⟩
    · exact Or.inr ⟨Or.inr (by omega), Fin.ext (Int.ofNat.inj h2)⟩
  · rintro (⟨h1 | h1, h2⟩ | ⟨h1 | h1, h2⟩)
    · exact Or.inl ⟨Or.inl (by omega), congrArg (fun x : Fin n ↦ (x.1 : ℤ)) h2⟩
    · exact Or.inl ⟨Or.inr (by omega), congrArg (fun x : Fin n ↦ (x.1 : ℤ)) h2⟩
    · exact Or.inr ⟨Or.inl (by omega), congrArg (fun x : Fin m ↦ (x.1 : ℤ)) h2⟩
    · exact Or.inr ⟨Or.inr (by omega), congrArg (fun x : Fin m ↦ (x.1 : ℤ)) h2⟩

/-- Any graph isomorphic to a rectangular grid graph `gridGraph m n` is a grid graph. -/
theorem isGridGraph_of_iso_gridGraph {V : Type*} {G : SimpleGraph V} {m n : ℕ}
    (e : G ≃g gridGraph m n) : IsGridGraph G := by
  obtain ⟨f⟩ := isGridGraph_gridGraph m n
  exact ⟨e.toEmbedding.trans f⟩

/-- A painting instance uses at most three template colors. -/
def AtMostThreeColors (inst : PaintingInstance) : Prop :=
  (Finset.univ.image inst.template).card ≤ 3

/-- Characterization of `AtMostThreeColors`. -/
theorem atMostThreeColors_iff (inst : PaintingInstance) :
    AtMostThreeColors inst ↔ (Finset.univ.image inst.template).card ≤ 3 := by rfl

/-- Every co-comparability graph is AT-free. -/
theorem isATFree_of_isCoComparability {V : Type*} {G : SimpleGraph V}
    (h : IsCoComparabilityGraph G) : IsATFree G := by
  obtain ⟨r, hr⟩ := h
  let _ : PartialOrder V := r
  have hno_cross : ∀ {a b c : V}, a < b → b < c → ¬ HasNeighborAvoidingWalk G a c b := by
    intro a b c hab hbc ⟨p, hp⟩
    have hstep : ∀ {u v : V} (q : G.Walk u v),
        (∀ z ∈ q.support, z ≠ b ∧ ¬ G.Adj b z) → u < b → v < b := by
      intro u v q
      induction q with
      | nil => intro _ hu; exact hu
      | @cons u w v hadj q ih =>
        intro hq hu
        have hw := hq w (List.mem_cons_of_mem u q.start_mem_support)
        have hcomp : Gᶜ.Adj b w := ⟨hw.1.symm, hw.2⟩
        rcases (hr b w).mp hcomp with hbw | hwb
        · have huv : u < w := lt_trans hu hbw
          have hne : Gᶜ.Adj u w := (hr u w).mpr (Or.inl huv)
          exact (hne.2 hadj).elim
        · exact ih (fun z hz ↦ hq z (List.mem_cons_of_mem u hz)) hwb
    have hcb : c < b := hstep p hp hab
    exact lt_irrefl b (lt_trans hbc hcb)
  intro x y z ⟨hxy, hyz, hzx⟩
  have hcomp_xy : x < y ∨ y < x := by
    obtain ⟨p, hp⟩ := hyz
    have hx := hp y p.start_mem_support
    exact (hr x y).mp ⟨hx.1.symm, hx.2⟩
  have hcomp_yz : y < z ∨ z < y := by
    obtain ⟨p, hp⟩ := hzx
    have hy := hp z p.start_mem_support
    exact (hr y z).mp ⟨hy.1.symm, hy.2⟩
  have hcomp_zx : z < x ∨ x < z := by
    obtain ⟨p, hp⟩ := hxy
    have hz := hp x p.start_mem_support
    exact (hr z x).mp ⟨hz.1.symm, hz.2⟩
  have hwalk_symm : ∀ {a b c : V}, HasNeighborAvoidingWalk G a b c →
      HasNeighborAvoidingWalk G b a c := fun ⟨p, hp⟩ ↦
    ⟨p.reverse, fun w hw ↦ hp w (by simpa [SimpleGraph.Walk.support_reverse] using hw)⟩
  rcases hcomp_xy with hxy_lt | hyx_lt
  · rcases hcomp_yz with hyz_lt | hzy_lt
    · exact hno_cross hxy_lt hyz_lt (hwalk_symm hzx)
    · rcases hcomp_zx with hzx_lt | hxz_lt
      · exact hno_cross hzx_lt hxy_lt (hwalk_symm hyz)
      · exact hno_cross hxz_lt hzy_lt hxy
  · rcases hcomp_yz with hyz_lt | hzy_lt
    · rcases hcomp_zx with hzx_lt | hxz_lt
      · exact hno_cross hyz_lt hzx_lt (hwalk_symm hxy)
      · exact hno_cross hyx_lt hxz_lt hyz
    · exact hno_cross hzy_lt hyx_lt hzx

/-- `AtMostThreeColors inst` is equivalent to `(usedColorsSorted inst).length ≤ 3`. -/
theorem atMostThreeColors_iff_usedColorsSorted (inst : PaintingInstance) :
    AtMostThreeColors inst ↔ (usedColorsSorted inst).length ≤ 3 := by
  have hset : (usedColorsSorted inst).toFinset = Finset.univ.image inst.template := by
    ext c
    simp [List.mem_toFinset, mem_usedColorsSorted_iff]
  rw [AtMostThreeColors, ← hset, List.toFinset_card_of_nodup (nodup_usedColorsSorted inst)]

/-! ### Unified Shell Flooding Lemma (shared by 3-color trees and 3-color grids) -/

section ShellFlooding

/-- The subsequence of move colors played by moves in `F` whose pivot belongs to the current color
component of `anchor`. -/
noncomputable def rootFloodColors {V C : Type*} (G : SimpleGraph V) (p : V → C)
    (F : List (FloodMove V C)) (anchor : V) : List C := by
  classical
  exact match F with
    | [] => []
    | m :: F' =>
      let rest := rootFloodColors G (applyFlood G p m) F' anchor
      if anchor ∈ colorComponent G (totalPainting p) m.pivot then m.color :: rest else rest

@[simp]
theorem rootFloodColors_nil {V C : Type*} (G : SimpleGraph V) (p : V → C) (anchor : V) :
    rootFloodColors G p [] anchor = [] := by
  rfl

/-- Recursive equation for `rootFloodColors` when `anchor` lies in the pivot's component. -/
theorem rootFloodColors_cons_of_mem {V C : Type*} (G : SimpleGraph V) (p : V → C)
    (m : FloodMove V C) (F : List (FloodMove V C)) (anchor : V)
    (h : anchor ∈ colorComponent G (totalPainting p) m.pivot) :
    rootFloodColors G p (m :: F) anchor =
      m.color :: rootFloodColors G (applyFlood G p m) F anchor := by
  classical
  cases m
  simp [rootFloodColors, h]

/-- Recursive equation for `rootFloodColors` when `anchor` is outside the pivot's component. -/
theorem rootFloodColors_cons_of_notMem {V C : Type*} (G : SimpleGraph V) (p : V → C)
    (m : FloodMove V C) (F : List (FloodMove V C)) (anchor : V)
    (h : anchor ∉ colorComponent G (totalPainting p) m.pivot) :
    rootFloodColors G p (m :: F) anchor =
      rootFloodColors G (applyFlood G p m) F anchor := by
  classical
  cases m
  simp [rootFloodColors, h]

/-- `rootFloodColors` never exceeds the length of the flooding sequence. -/
theorem length_rootFloodColors_le {V C : Type*} (G : SimpleGraph V) (p : V → C)
    (F : List (FloodMove V C)) (anchor : V) :
    (rootFloodColors G p F anchor).length ≤ F.length := by
  induction F generalizing p with
  | nil => simp
  | cons m F ih =>
    rw [List.length_cons]
    by_cases h : anchor ∈ colorComponent G (totalPainting p) m.pivot
    · rw [rootFloodColors_cons_of_mem _ _ _ _ _ h, List.length_cons]
      exact Nat.succ_le_succ (ih _)
    · rw [rootFloodColors_cons_of_notMem _ _ _ _ _ h]
      exact Nat.le_succ_of_le (ih _)

/-- Helper: if `S 0` is preconnected and every `S (r + 1)` attaches to `S r`, and all vertices in
`⋃ r ≤ k, S r` share color `p anchor`, then they all lie in `colorComponent` of `anchor`. -/
private theorem mem_colorComponent_of_shell_prefix {V C : Type*} (G : SimpleGraph V) (p : V → C)
    (anchor : V) (S : ℕ → Set V) (L : ℕ)
    (hS0_anchor : anchor ∈ S 0)
    (hS0_conn : (G.induce (S 0)).Preconnected)
    (hSr_conn : ∀ r, r < L → ∀ v ∈ S (r + 1), ∃ u ∈ S r, G.Adj u v)
    {k : ℕ} (hk : k ≤ L) (hcol : ∀ r ≤ k, ∀ v ∈ S r, p v = p anchor) :
    ∀ r ≤ k, ∀ v ∈ S r, v ∈ colorComponent G (totalPainting p) anchor := by
  intro r
  induction r with
  | zero =>
    intro _ v hv
    obtain ⟨w⟩ := hS0_conn ⟨anchor, hS0_anchor⟩ ⟨v, hv⟩
    rw [mem_colorComponent_iff]
    refine ⟨w.map ⟨Subtype.val, ?_⟩⟩
    intro a b hab
    exact ⟨hab, by simp only [totalPainting_apply, hcol 0 (Nat.zero_le k) a.1 a.2,
      hcol 0 (Nat.zero_le k) b.1 b.2]⟩
  | succ r ih =>
    intro hr v hv
    obtain ⟨u, hu, huv⟩ := hSr_conn r (by omega) v hv
    have hu_cc : (sameColorGraph G (totalPainting p)).Reachable anchor u :=
      mem_colorComponent_iff.mp (ih (by omega) u hu)
    have hadj : (sameColorGraph G (totalPainting p)).Adj u v :=
      ⟨huv, by simp only [totalPainting_apply, hcol r (by omega) u hu, hcol (r + 1) hr v hv]⟩
    exact mem_colorComponent_iff.mpr (hu_cc.trans hadj.reachable)

/-- **Shell Flooding Lemma (backward direction)**: if a concentric shell family `S 0, ..., S |w|`
carries a no-repeat word `w` starting with a color different from `t anchor`, and a flooding
sequence `F` renders the graph constant without placing any pivot in `⋃_{r < |w|} S (r + 1)`,
then `w` is a subsequence (`List.Sublist`) of `rootFloodColors G t F anchor`. -/
theorem shell_subseq_of_flooding {V C : Type*} (G : SimpleGraph V) (t : V → C) (anchor : V)
    (w : List C) (S : ℕ → Set V)
    (hS0_anchor : anchor ∈ S 0)
    (hS0_conn : (G.induce (S 0)).Preconnected)
    (hS0_col : ∀ v ∈ S 0, t v = t anchor)
    (hSr_col : ∀ r (hr : r < w.length), ∀ v ∈ S (r + 1), t v = w[r])
    (hSr_ne : ∀ r, r < w.length → (S (r + 1)).Nonempty)
    (hSr_conn : ∀ r, r < w.length → ∀ v ∈ S (r + 1), ∃ u ∈ S r, G.Adj u v)
    (hSr_adj : ∀ r (hr : r < w.length), ∀ v ∈ S (r + 1), ∀ u, G.Adj v u →
      u ∈ S r ∨ u ∈ S (r + 1) ∨ (r + 1 < w.length ∧ u ∈ S (r + 2)))
    (hw_head : ∀ h : 0 < w.length, w[0] ≠ t anchor)
    (hw_norep : ∀ r (hr : r + 1 < w.length), w[r] ≠ w[r + 1])
    (F : List (FloodMove V C))
    (hF_const : IsConstantPainting (applyFloodSeq G t F))
    (hF_nopivot : ∀ m ∈ F, ∀ r, r < w.length → m.pivot ∉ S (r + 1)) :
    w.Sublist (rootFloodColors G t F anchor) := by
  have hgen : ∀ (F' : List (FloodMove V C)) (p : V → C) (k : ℕ),
      k ≤ w.length →
      (∀ r ≤ k, ∀ v ∈ S r, p v = p anchor) →
      (∀ r (hr : r < w.length), k ≤ r → ∀ v ∈ S (r + 1), p v = w[r]) →
      (∀ hk : k < w.length, w[k] ≠ p anchor) →
      IsConstantPainting (applyFloodSeq G p F') →
      (∀ m ∈ F', ∀ r, r < w.length → m.pivot ∉ S (r + 1)) →
      (w.drop k).Sublist (rootFloodColors G p F' anchor) := by
    intro F'
    induction F' with
    | nil =>
      intro p k hk _ hgt hneq hconst _
      by_cases hlt : k < w.length
      · obtain ⟨v, hv⟩ := hSr_ne k hlt
        have h1 : p v = w[k] := hgt k hlt le_rfl v hv
        have h2 : p v = p anchor :=
          by simpa [applyFloodSeq_nil] using isConstantPainting_iff.mp hconst v anchor
        exact (hneq hlt (h1.symm.trans h2)).elim
      · have hEq : k = w.length := by omega
        subst hEq
        simp
    | cons m F' ih =>
      intro p k hk hle hgt hneq hconst hnopiv
      have hcc_le : ∀ r ≤ k, ∀ v ∈ S r, v ∈ colorComponent G (totalPainting p) anchor :=
        mem_colorComponent_of_shell_prefix G p anchor S w.length hS0_anchor hS0_conn hSr_conn hk
          hle
      have hno_cross : ∀ x : V, (∀ r, r < w.length → k ≤ r → x ∉ S (r + 1)) →
          ∀ r, r < w.length → k ≤ r → ∀ v ∈ S (r + 1),
            v ∉ colorComponent G (totalPainting p) x := by
        intro x hx r hr hkr v hv hreach
        obtain ⟨q⟩ := mem_colorComponent_iff.mp hreach
        have hwalk : ∀ {a b : V} (q : (sameColorGraph G (totalPainting p)).Walk a b),
            (∀ r', r' < w.length → k ≤ r' → a ∉ S (r' + 1)) →
            (∀ r', r' < w.length → k ≤ r' → b ∉ S (r' + 1)) := by
          intro a b q
          induction q with
          | nil => intro ha; exact ha
          | @cons a c b hadj q' ihq =>
            intro ha
            refine ihq ?_
            intro r' hr' hkr' hc
            rcases hSr_adj r' hr' c hc a hadj.1.symm with ha_prev | ha_same | ⟨hr'1, ha_next⟩
            · by_cases heq : r' = k
              · subst r'
                have hpa : p a = p anchor := hle k le_rfl a ha_prev
                have hpc : p c = w[k] := hgt k hr' le_rfl c hc
                have hEq : p a = p c := Option.some.inj hadj.2
                exact hneq hr' (hpc.symm.trans (hEq.symm.trans hpa))
              · have hr'sub : r' - 1 < w.length := by omega
                have hsub_ge : k ≤ r' - 1 := by omega
                have ha' : a ∈ S (r' - 1 + 1) := by rwa [Nat.sub_add_cancel (by omega)]
                exact ha (r' - 1) hr'sub hsub_ge ha'
            · exact ha r' hr' hkr' ha_same
            · exact ha (r' + 1) hr'1 (by omega) ha_next
        exact hwalk q hx r hr hkr hv
      have hgt_not_cc : ∀ r, r < w.length → k ≤ r → ∀ v ∈ S (r + 1),
          v ∉ colorComponent G (totalPainting p) m.pivot :=
        hno_cross m.pivot (fun r hr _ ↦ hnopiv m List.mem_cons_self r hr)
      set p' := applyFlood G p m
      have hp'_gt : ∀ r (hr : r < w.length), k ≤ r → ∀ v ∈ S (r + 1), p' v = w[r] := by
        intro r hr hkr v hv
        change applyFlood G p m v = w[r]
        rw [applyFlood_of_notMem (hgt_not_cc r hr hkr v hv)]
        exact hgt r hr hkr v hv
      have hnopiv' : ∀ m' ∈ F', ∀ r, r < w.length → m'.pivot ∉ S (r + 1) :=
        fun m' hm' ↦ hnopiv m' (List.mem_cons_of_mem m hm')
      have hconst' : IsConstantPainting (applyFloodSeq G p' F') := by
        simpa [p', applyFloodSeq_cons] using hconst
      by_cases hanc : anchor ∈ colorComponent G (totalPainting p) m.pivot
      · rw [rootFloodColors_cons_of_mem _ _ _ _ _ hanc]
        have hp'_anc : p' anchor = m.color := applyFlood_of_mem hanc
        have hp'_le : ∀ r ≤ k, ∀ v ∈ S r, p' v = p' anchor := by
          intro r hr v hv
          have hv_cc : v ∈ colorComponent G (totalPainting p) m.pivot :=
            mem_colorComponent_iff.mpr
              ((mem_colorComponent_iff.mp hanc).trans
                (mem_colorComponent_iff.mp (hcc_le r hr v hv)))
          change applyFlood G p m v = p' anchor
          rw [applyFlood_of_mem hv_cc, hp'_anc]
        by_cases hstep : ∃ hk' : k < w.length, w[k] = m.color
        · obtain ⟨hk', hwk⟩ := hstep
          have hp'_le' : ∀ r ≤ k + 1, ∀ v ∈ S r, p' v = p' anchor := by
            intro r hr v hv
            by_cases hrk : r ≤ k
            · exact hp'_le r hrk v hv
            · have hrEq : r = k + 1 := by omega
              subst hrEq
              rw [hp'_gt k hk' le_rfl v hv, hwk, hp'_anc]
          have hneq' : ∀ hk1 : k + 1 < w.length, w[k + 1] ≠ p' anchor := by
            intro hk1
            rw [hp'_anc, ← hwk]
            exact (hw_norep k hk1).symm
          have hsub := ih p' (k + 1) hk' hp'_le'
            (fun r hr hkr ↦ hp'_gt r hr (by omega)) hneq' hconst' hnopiv'
          rw [← List.cons_getElem_drop_succ (h := hk'), hwk]
          exact List.Sublist.cons_cons m.color hsub
        · have hneq' : ∀ hk' : k < w.length, w[k] ≠ p' anchor := by
            intro hk' hEq
            rw [hp'_anc] at hEq
            exact hstep ⟨hk', hEq⟩
          exact List.Sublist.cons m.color
            (ih p' k hk hp'_le hp'_gt hneq' hconst' hnopiv')
      · rw [rootFloodColors_cons_of_notMem _ _ _ _ _ hanc]
        have hp'_anc : p' anchor = p anchor := applyFlood_of_notMem hanc
        have hp'_le : ∀ r ≤ k, ∀ v ∈ S r, p' v = p' anchor := by
          intro r hr v hv
          have hv_not : v ∉ colorComponent G (totalPainting p) m.pivot := fun hvm ↦
            hanc (mem_colorComponent_iff.mpr
              ((mem_colorComponent_iff.mp hvm).trans
                (mem_colorComponent_iff.mp (hcc_le r hr v hv)).symm))
          change applyFlood G p m v = p' anchor
          rw [applyFlood_of_notMem hv_not, hp'_anc]
          exact hle r hr v hv
        have hneq' : ∀ hk' : k < w.length, w[k] ≠ p' anchor := by
          intro hk'
          rw [hp'_anc]
          exact hneq hk'
        exact ih p' k hk hp'_le hp'_gt hneq' hconst' hnopiv'
  have hres := hgen F t 0 (Nat.zero_le _)
    (fun r hr v hv ↦ by rw [Nat.eq_zero_of_le_zero hr] at hv; exact hS0_col v hv)
    (fun r hr _ v hv ↦ hSr_col r hr v hv) hw_head hF_const hF_nopivot
  simpa using hres

/-- **Shell Flooding Lemma (forward direction)**: playing a sequence `seq` of flood colors at
`anchor` merges every shell `S 0, ..., S w.length` into `anchor`'s color component whenever
`w.Sublist seq`. -/
theorem flooding_of_common_superseq {V C : Type*} (G : SimpleGraph V) (t : V → C) (anchor : V)
    (w seq : List C) (S : ℕ → Set V)
    (hS0_anchor : anchor ∈ S 0)
    (hS0_conn : (G.induce (S 0)).Preconnected)
    (hS0_col : ∀ v ∈ S 0, t v = t anchor)
    (hSr_col : ∀ r (hr : r < w.length), ∀ v ∈ S (r + 1), t v = w[r])
    (hSr_conn : ∀ r, r < w.length → ∀ v ∈ S (r + 1), ∃ u ∈ S r, G.Adj u v)
    (hsub : w.Sublist seq) :
    ∀ r ≤ w.length, ∀ v ∈ S r,
      v ∈ colorComponent G (totalPainting (applyFloodSeq G t (seq.map (FloodMove.mk anchor))))
        anchor := by
  have hgen : ∀ (seq' : List C) (p : V → C) (k : ℕ),
      k ≤ w.length →
      (∀ r ≤ k, ∀ v ∈ S r, v ∈ colorComponent G (totalPainting p) anchor) →
      (∀ r (hr : r < w.length), k ≤ r → ∀ v ∈ S (r + 1),
        v ∈ colorComponent G (totalPainting p) anchor ∨ p v = w[r]) →
      (w.drop k).Sublist seq' →
      ∀ r ≤ w.length, ∀ v ∈ S r,
        v ∈ colorComponent G (totalPainting (applyFloodSeq G p (seq'.map (FloodMove.mk anchor))))
          anchor := by
    intro seq'
    induction seq' with
    | nil =>
      intro p k hk hle _ hsub'
      have hnil : w.drop k = [] := List.eq_nil_of_sublist_nil hsub'
      have hk_eq : k = w.length := by
        have := congrArg List.length hnil
        simp at this
        omega
      subst hk_eq
      simpa using hle
    | cons c cs ih =>
      intro p k hk hle hgt hsub'
      set p' := applyFlood G p ⟨anchor, c⟩
      have hcc_mono : ∀ v ∈ colorComponent G (totalPainting p) anchor,
          v ∈ colorComponent G (totalPainting p') anchor := by
        intro v hv
        obtain ⟨q⟩ := mem_colorComponent_iff.mp hv
        rw [mem_colorComponent_iff]
        have hq_mem : ∀ u ∈ q.support, u ∈ colorComponent G (totalPainting p) anchor := by
          have hwalk : ∀ {a b : V} (q : (sameColorGraph G (totalPainting p)).Walk a b),
              a ∈ colorComponent G (totalPainting p) anchor →
              ∀ u ∈ q.support, u ∈ colorComponent G (totalPainting p) anchor := by
            intro a b q
            induction q with
            | nil =>
              intro ha u hu
              simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hu
              subst hu
              exact ha
            | @cons a d b hadj q' ihq =>
              intro ha u hu
              rcases List.mem_cons.mp hu with rfl | hu'
              · exact ha
              · exact ihq (mem_colorComponent_iff.mpr
                  ((mem_colorComponent_iff.mp ha).trans hadj.reachable)) u hu'
          exact hwalk q (self_mem_colorComponent G (totalPainting p) anchor)
        have hbuild : ∀ {a b : V} (q : (sameColorGraph G (totalPainting p)).Walk a b),
            (∀ u ∈ q.support, u ∈ colorComponent G (totalPainting p) anchor) →
            (sameColorGraph G (totalPainting p')).Reachable a b := by
          intro a b q
          induction q with
          | nil => intro _; exact SimpleGraph.Reachable.refl _
          | @cons a d b hadj q' ihq =>
            intro hq
            have ha := hq a List.mem_cons_self
            have hd := hq d (List.mem_cons_of_mem a q'.start_mem_support)
            have hstep : (sameColorGraph G (totalPainting p')).Adj a d :=
              ⟨hadj.1, by simp only [totalPainting_apply, p',
                applyFlood_of_mem (m := ⟨anchor, c⟩) ha,
                applyFlood_of_mem (m := ⟨anchor, c⟩) hd]⟩
            exact hstep.reachable.trans (ihq (fun u hu ↦ hq u (List.mem_cons_of_mem a hu)))
        exact hbuild q hq_mem
      have hgt' : ∀ r (hr : r < w.length), k ≤ r → ∀ v ∈ S (r + 1),
          v ∈ colorComponent G (totalPainting p') anchor ∨ p' v = w[r] := by
        intro r hr hkr v hv
        by_cases hvc : v ∈ colorComponent G (totalPainting p) anchor
        · exact Or.inl (hcc_mono v hvc)
        · right
          change applyFlood G p ⟨anchor, c⟩ v = w[r]
          rw [applyFlood_of_notMem hvc]
          rcases hgt r hr hkr v hv with hvc' | hcol
          · exact (hvc hvc').elim
          · exact hcol
      simp only [List.map_cons, applyFloodSeq_cons]
      by_cases hlt : k < w.length
      · rw [← List.cons_getElem_drop_succ (h := hlt)] at hsub'
        cases hsub' with
        | cons _ hrest =>
          exact ih p' k hk (fun r hr v hv ↦ hcc_mono v (hle r hr v hv)) hgt'
            (by rw [← List.cons_getElem_drop_succ (h := hlt)]; exact hrest)
        | cons_cons _ hrest =>
          have hle' : ∀ r ≤ k + 1, ∀ v ∈ S r,
              v ∈ colorComponent G (totalPainting p') anchor := by
            intro r hr v hv
            by_cases hrk : r ≤ k
            · exact hcc_mono v (hle r hrk v hv)
            · have hrEq : r = k + 1 := by omega
              subst hrEq
              rcases hgt' k hlt le_rfl v hv with hvc | hcol
              · exact hvc
              · obtain ⟨u, hu, huv⟩ := hSr_conn k hlt v hv
                have hu_p : u ∈ colorComponent G (totalPainting p) anchor := hle k le_rfl u hu
                have hu_p' : u ∈ colorComponent G (totalPainting p') anchor := hcc_mono u hu_p
                have hpu' : p' u = w[k] := applyFlood_of_mem hu_p
                have hadj : (sameColorGraph G (totalPainting p')).Adj u v :=
                  ⟨huv, by simp only [totalPainting_apply, hpu', hcol]⟩
                exact mem_colorComponent_iff.mpr
                  ((mem_colorComponent_iff.mp hu_p').trans hadj.reachable)
          exact ih p' (k + 1) hlt hle' (fun r hr hkr ↦ hgt' r hr (by omega)) hrest
      · have hk_eq : k = w.length := by omega
        subst hk_eq
        exact ih p' w.length le_rfl (fun r hr v hv ↦ hcc_mono v (hle r hr v hv))
          (fun r hr hkr ↦ by omega) (by simp)
  exact hgen seq t 0 (Nat.zero_le _)
    (mem_colorComponent_of_shell_prefix G t anchor S w.length hS0_anchor hS0_conn hSr_conn
      (Nat.zero_le _)
      (fun r hr v hv ↦ by rw [Nat.eq_zero_of_le_zero hr] at hv; exact hS0_col v hv))
    (fun r hr _ v hv ↦ Or.inr (hSr_col r hr v hv)) (by simpa using hsub)

end ShellFlooding

/-- If a graph's vertex list is already duplicate-free, then `G.distinctVertices = G.vertices`. -/
theorem distinctVertices_eq_of_nodup (G : Cslib.Complexity.Graph) (hnd : G.vertices.Nodup) :
    G.distinctVertices = G.vertices := by
  change (G.vertices.zipIdx.filter fun e ↦
    (List.replicate G.vertices.length true).getD e.2 false &&
      decide (G.vertices.idxOf e.1 = e.2)).map Prod.fst = G.vertices
  have hfilt : (G.vertices.zipIdx.filter fun e ↦
      (List.replicate G.vertices.length true).getD e.2 false &&
        decide (G.vertices.idxOf e.1 = e.2)) = G.vertices.zipIdx := by
    refine List.filter_eq_self.mpr ?_
    rintro ⟨a, i⟩ hmem
    have hget := List.mem_zipIdx_iff_getElem?.mp hmem
    have hi : i < G.vertices.length := by
      rcases List.getElem?_eq_some_iff.mp hget with ⟨hlt, _⟩
      omega
    have ha : G.vertices[i]'hi = a := by
      rcases List.getElem?_eq_some_iff.mp hget with ⟨_, hEq⟩
      simpa using hEq
    have hidx : G.vertices.idxOf a = i := by
      rw [← ha]
      exact List.Nodup.idxOf_getElem hnd i hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate_of_lt hi, Option.getD_some, hidx]
    simp
  rw [hfilt]
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  simp

end Papers.arxiv_2602_00690
