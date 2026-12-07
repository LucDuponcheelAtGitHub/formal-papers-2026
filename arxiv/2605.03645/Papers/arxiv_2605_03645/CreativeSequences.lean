module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James L. Borg, Irene Sciriha, Zoia Sherman,
   "A Note on the Laplacian Eigenvectors of Threshold Graphs", arXiv:2605.03645,
   https://arxiv.org/abs/2605.03645. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.ThresholdDecomposition
public import PaperLib.LinearAlgebra.Matrix.EquitablePartition
public import Mathlib.Algebra.BigOperators.Fin

import Mathlib.Tactic.FinCases

/-!
# Binary and Compact Creative Sequences

Formalization of binary creative sequences (BCS), compact creative sequences (CCS), and equitable
cell partitions of threshold bag graphs from Borg, Sciriha, and Sherman (`arXiv:2605.03645v2`).

## Main declarations

* `Papers.arxiv_2605_03645.IsBinaryCreativeSeq`,
  `Papers.arxiv_2605_03645.thresholdSeqGraph_eq_iff_of_bcs`,
  `Papers.arxiv_2605_03645.connected_thresholdSeqGraph_iff`,
  `Papers.arxiv_2605_03645.IsThresholdGraph.exists_iso_bcs`
* `Papers.arxiv_2605_03645.CompactCreativeSeq`,
  `Papers.arxiv_2605_03645.CompactCreativeSeq.toGraphWith`,
  `Papers.arxiv_2605_03645.CompactCreativeSeq.toGraph`,
  `Papers.arxiv_2605_03645.CompactCreativeSeq.toBCS`,
  `Papers.arxiv_2605_03645.CompactCreativeSeq.cellDegree`,
  `Papers.arxiv_2605_03645.CompactCreativeSeq.cellDegree_injective`,
  `Papers.arxiv_2605_03645.CompactCreativeSeq.isEquitablePartition_toGraphWith`

## Source correspondence

* Section 2.1, Definition 2.1 (BCS, `SpectralTechnqsNSGVertxLab.tex`, lines 143–148):
  `IsBinaryCreativeSeq`, `thresholdSeqGraph_eq_iff_of_bcs`, `connected_thresholdSeqGraph_iff`,
  `IsThresholdGraph.exists_iso_bcs`
* Section 2.1, Definition 2.2 (CCS, `SpectralTechnqsNSGVertxLab.tex`, lines 150–164, 191–201):
  `CompactCreativeSeq`, `CompactCreativeSeq.toGraphWith`, `CompactCreativeSeq.toGraph`,
  `CompactCreativeSeq.toBCS`, `CompactCreativeSeq.cellDegree`,
  `CompactCreativeSeq.isEquitablePartition_toGraphWith`, `ccs234567`, `ccs2115131`

## Formalization Notes

* None.
-/

public section

namespace Papers.arxiv_2605_03645

open SimpleGraph

/-! ### Binary Creative Sequences (BCS) -/

section BinaryCreativeSeq

/-- A binary sequence `b : Fin n → Bool` is a *binary creative sequence* (BCS) if `b 0 = b 1`
whenever `1 < n`. -/
@[expose, nolint defsWithUnderscore]
def IsBinaryCreativeSeq {n : ℕ} (b : Fin n → Bool) : Prop :=
  ∀ (h0 : 0 < n) (h1 : 1 < n), b ⟨0, h0⟩ = b ⟨1, h1⟩

/-- Definitional expansion of `IsBinaryCreativeSeq`. -/
lemma isBinaryCreativeSeq_def {n : ℕ} (b : Fin n → Bool) :
    IsBinaryCreativeSeq b = ∀ (h0 : 0 < n) (h1 : 1 < n), b ⟨0, h0⟩ = b ⟨1, h1⟩ := rfl

/-- Logical characterization of `IsBinaryCreativeSeq`. -/
@[simp, grind =]
theorem isBinaryCreativeSeq_iff {n : ℕ} {b : Fin n → Bool} :
    IsBinaryCreativeSeq b ↔ ∀ (h0 : 0 < n) (h1 : 1 < n), b ⟨0, h0⟩ = b ⟨1, h1⟩ := Iff.rfl

/-- For `2 ≤ n` and a binary creative sequence `b : Fin n → Bool`, vertices `0` and `1` are
adjacent in `SimpleGraph.thresholdSeqGraph b` iff `b ⟨0, _⟩ = true`. -/
theorem thresholdSeqGraph_adj_zero_one_of_bcs {n : ℕ} (hn : 2 ≤ n)
    {b : Fin n → Bool} (hb : IsBinaryCreativeSeq b) :
    (SimpleGraph.thresholdSeqGraph b).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ ↔
      b ⟨0, by omega⟩ = true := by
  have hlt : (⟨0, by omega⟩ : Fin n) < ⟨1, by omega⟩ := Fin.mk_lt_mk.mpr Nat.zero_lt_one
  rw [SimpleGraph.thresholdSeqGraph_adj_of_lt hlt, hb (by omega) (by omega)]

/-- Two binary creative sequences on `Fin n` (`n ≠ 1`) define the same creation-sequence graph
`SimpleGraph.thresholdSeqGraph` if and only if they are equal. -/
theorem thresholdSeqGraph_eq_iff_of_bcs {n : ℕ} (hn : n ≠ 1) {b₁ b₂ : Fin n → Bool}
    (hb₁ : IsBinaryCreativeSeq b₁) (hb₂ : IsBinaryCreativeSeq b₂) :
    SimpleGraph.thresholdSeqGraph b₁ = SimpleGraph.thresholdSeqGraph b₂ ↔ b₁ = b₂ := by
  refine ⟨fun heq ↦ funext fun i ↦ ?_, fun h ↦ by subst h; rfl⟩
  rcases Nat.eq_zero_or_pos n with rfl | h0
  · exact Fin.elim0 i
  · have h1 : 1 < n := by omega
    by_cases hi0 : i.val = 0
    · have hadj : (SimpleGraph.thresholdSeqGraph b₁).Adj ⟨0, h0⟩ ⟨1, h1⟩ ↔
          (SimpleGraph.thresholdSeqGraph b₂).Adj ⟨0, h0⟩ ⟨1, h1⟩ := by rw [heq]
      rw [thresholdSeqGraph_adj_zero_one_of_bcs h1 hb₁,
        thresholdSeqGraph_adj_zero_one_of_bcs h1 hb₂] at hadj
      have hieq : i = ⟨0, h0⟩ := Fin.ext hi0
      rw [hieq]
      cases h₁ : b₁ ⟨0, h0⟩ <;> cases h₂ : b₂ ⟨0, h0⟩ <;> simp_all
    · have hlt : (⟨0, h0⟩ : Fin n) < i := Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero hi0)
      have hadj : (SimpleGraph.thresholdSeqGraph b₁).Adj ⟨0, h0⟩ i ↔
          (SimpleGraph.thresholdSeqGraph b₂).Adj ⟨0, h0⟩ i := by rw [heq]
      rw [SimpleGraph.thresholdSeqGraph_adj_of_lt hlt,
        SimpleGraph.thresholdSeqGraph_adj_of_lt hlt] at hadj
      cases h₁ : b₁ i <;> cases h₂ : b₂ i <;> simp_all

/-- Any subset of vertices whose entries in `b` are all `true` forms a clique in
`SimpleGraph.thresholdSeqGraph b`. -/
theorem isClique_thresholdSeqGraph_of_forall_true {n : ℕ} {b : Fin n → Bool}
    {S : Set (Fin n)} (hS : ∀ i ∈ S, b i = true) :
    (SimpleGraph.thresholdSeqGraph b).IsClique S := fun u hu v hv hne ↦ by
  rw [SimpleGraph.thresholdSeqGraph_adj]
  rcases le_total u v with huv | hvu
  · exact ⟨hne, by rw [max_eq_right huv]; exact hS v hv⟩
  · exact ⟨hne, by rw [max_eq_left hvu]; exact hS u hu⟩

/-- Any subset of vertices whose entries in `b` are all `false` forms an independent set in
`SimpleGraph.thresholdSeqGraph b`. -/
theorem isIndepSet_thresholdSeqGraph_of_forall_false {n : ℕ} {b : Fin n → Bool}
    {S : Set (Fin n)} (hS : ∀ i ∈ S, b i = false) :
    (SimpleGraph.thresholdSeqGraph b).IsIndepSet S := fun u hu v hv _ hadj ↦ by
  rw [SimpleGraph.thresholdSeqGraph_adj] at hadj
  rcases le_total u v with huv | hvu
  · rw [max_eq_right huv, hS v hv] at hadj; exact Bool.false_ne_true hadj.2
  · rw [max_eq_left hvu, hS u hu] at hadj; exact Bool.false_ne_true hadj.2

/-- Any subset `S` whose elements satisfy `i.val = 0 ∨ b i = false` is an independent set in
`SimpleGraph.thresholdSeqGraph b`. -/
theorem isIndepSet_thresholdSeqGraph_of_zero_or_false {n : ℕ} {b : Fin n → Bool}
    {S : Set (Fin n)} (hS : ∀ i ∈ S, i.val = 0 ∨ b i = false) :
    (SimpleGraph.thresholdSeqGraph b).IsIndepSet S := fun u hu v hv hne hadj ↦ by
  rw [SimpleGraph.thresholdSeqGraph_adj] at hadj
  rcases lt_trichotomy u.val v.val with huv | heq | hvu
  · have hv0 : v.val ≠ 0 := by omega
    have hvf : b v = false := (hS v hv).resolve_left hv0
    rw [max_eq_right (Fin.le_def.mpr huv.le), hvf] at hadj
    exact Bool.false_ne_true hadj.2
  · exact hne (Fin.ext heq)
  · have hu0 : u.val ≠ 0 := by omega
    have huf : b u = false := (hS u hu).resolve_left hu0
    rw [max_eq_left (Fin.le_def.mpr hvu.le), huf] at hadj
    exact Bool.false_ne_true hadj.2

/-- Any monotone subsequence of `Fin n` on which `b` takes only `true` values induces a clique
in `SimpleGraph.thresholdSeqGraph b`. -/
theorem isClique_range_of_subseq_true {n k : ℕ} {b : Fin n → Bool} (f : Fin k ↪o Fin n)
    (hf : ∀ j : Fin k, b (f j) = true) :
    (SimpleGraph.thresholdSeqGraph b).IsClique (Set.range f) :=
  isClique_thresholdSeqGraph_of_forall_true fun _ ⟨j, hj⟩ ↦ hj ▸ hf j

/-- Any monotone subsequence of `Fin n` on which `b` takes only `false` values induces an
independent set in `SimpleGraph.thresholdSeqGraph b`. -/
theorem isIndepSet_range_of_subseq_false {n k : ℕ} {b : Fin n → Bool} (f : Fin k ↪o Fin n)
    (hf : ∀ j : Fin k, b (f j) = false) :
    (SimpleGraph.thresholdSeqGraph b).IsIndepSet (Set.range f) :=
  isIndepSet_thresholdSeqGraph_of_forall_false fun _ ⟨j, hj⟩ ↦ hj ▸ hf j

/-- For `2 ≤ n` and any sequence `b : Fin n → Bool`, `SimpleGraph.thresholdSeqGraph b` is
connected if and only if its last entry `b ⟨n - 1, _⟩` is `true`. -/
theorem connected_thresholdSeqGraph_iff {n : ℕ} (hn : 2 ≤ n) (b : Fin n → Bool) :
    (SimpleGraph.thresholdSeqGraph b).Connected ↔ b ⟨n - 1, by omega⟩ = true := by
  let last : Fin n := ⟨n - 1, by omega⟩
  let _ : Nonempty (Fin n) := ⟨last⟩
  refine ⟨fun hconn ↦ ?_, fun hlast ↦ ⟨fun u v ↦ ?_⟩⟩
  · by_contra hnlast
    have hfalse : b last = false := Bool.eq_false_iff.mpr hnlast
    have hiso : ∀ w : Fin n, ¬ (SimpleGraph.thresholdSeqGraph b).Adj last w := fun w hadj ↦ by
      rw [SimpleGraph.thresholdSeqGraph_adj] at hadj
      rw [max_eq_left (Fin.le_def.mpr (by dsimp [last]; omega)), hfalse] at hadj
      exact Bool.false_ne_true hadj.2
    obtain ⟨p⟩ := hconn.preconnected last ⟨0, by omega⟩
    generalize hsrc : last = src at p
    generalize hdst : (⟨0, by omega⟩ : Fin n) = dst at p
    cases p with
    | nil => exact absurd (hsrc.trans hdst.symm) (Fin.ne_of_gt (Fin.mk_lt_mk.mpr (by omega)))
    | cons hadj _ => subst hsrc; exact hiso _ hadj
  · have hreach (x : Fin n) : (SimpleGraph.thresholdSeqGraph b).Reachable x last := by
      by_cases hx : x = last
      · subst hx; exact Reachable.rfl
      · refine Adj.reachable ((SimpleGraph.thresholdSeqGraph_adj).mpr ⟨hx, ?_⟩)
        rwa [max_eq_right (Fin.le_def.mpr (by dsimp [last]; omega))]
    exact (hreach u).trans (hreach v).symm

/-- Every finite threshold graph `G` is isomorphic to `SimpleGraph.thresholdSeqGraph b` for some
binary creative sequence `b : Fin (Fintype.card V) → Bool`. -/
theorem IsThresholdGraph.exists_iso_bcs {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsThresholdGraph) :
    ∃ b : Fin (Fintype.card V) → Bool,
      IsBinaryCreativeSeq b ∧ Nonempty (G ≃g SimpleGraph.thresholdSeqGraph b) := by
  obtain ⟨b, -, ⟨e⟩⟩ := hG.exists_iso_thresholdSeqGraph
  by_cases h1 : 1 < Fintype.card V
  · have h0 : 0 < Fintype.card V := by omega
    refine ⟨Function.update b ⟨0, h0⟩ (b ⟨1, h1⟩), fun h0' h1' ↦ ?_, ⟨e.trans
      { toEquiv := Equiv.refl _,
        map_rel_iff' := by
          rw [SimpleGraph.thresholdSeqGraph_update_zero h0 b (b ⟨1, h1⟩)]; exact Iff.rfl }⟩⟩
    have hz : (⟨0, h0'⟩ : Fin (Fintype.card V)) = ⟨0, h0⟩ := Fin.ext rfl
    have ho : (⟨1, h1'⟩ : Fin (Fintype.card V)) = ⟨1, h1⟩ := Fin.ext rfl
    rw [hz, ho, Function.update_self, Function.update_of_ne (Fin.ne_of_gt (Fin.mk_lt_mk.mpr
      Nat.zero_lt_one))]
  · exact ⟨b, fun _ h1' ↦ absurd h1' h1, ⟨e⟩⟩

end BinaryCreativeSeq

/-! ### Compact Creative Sequences (CCS) -/

section CompactCreativeSeqSection

/-- A compact creative sequence (CCS) of `r` positive cell sizes `a₁, ..., aᵣ` with `0 < r` and
`2 ≤ a₁`. -/
@[ext]
structure CompactCreativeSeq (r : ℕ) where
  /-- Cell sizes `a₁, ..., aᵣ` indexed by `Fin r`. -/
  sizes : Fin r → ℕ
  /-- Positivity of the number of cells `r`. -/
  pos_r : 0 < r
  /-- The first cell has size at least `2`. -/
  two_le_head : 2 ≤ sizes ⟨0, pos_r⟩
  /-- Every cell is nonempty (`1 ≤ sizes i`). -/
  pos_sizes : ∀ i : Fin r, 1 ≤ sizes i

attribute [nolint defsWithUnderscore] CompactCreativeSeq.sizes

namespace CompactCreativeSeq

variable {r : ℕ}

/-- Total number of vertices `∑ i : Fin r, c.sizes i` of a compact creative sequence `c`. -/
@[expose, nolint defsWithUnderscore]
def order (c : CompactCreativeSeq r) : ℕ := ∑ i : Fin r, c.sizes i

/-- Definitional expansion of `CompactCreativeSeq.order`. -/
lemma order_def (c : CompactCreativeSeq r) : c.order = ∑ i : Fin r, c.sizes i := rfl

/-- Every compact creative sequence has order at least `2`. -/
theorem two_le_order (c : CompactCreativeSeq r) : 2 ≤ c.order :=
  c.two_le_head.trans (Finset.single_le_sum (fun i _ ↦ Nat.zero_le (c.sizes i))
    (Finset.mem_univ (⟨0, c.pos_r⟩ : Fin r)))

/-- Every compact creative sequence has positive order. -/
theorem pos_order (c : CompactCreativeSeq r) : 0 < c.order :=
  lt_of_lt_of_le Nat.zero_lt_two c.two_le_order

/-- Threshold graph realized by a compact creative sequence `c` with initial cell flag `initBit`.
-/
@[expose, nolint defsWithUnderscore]
def toGraphWith (c : CompactCreativeSeq r) (initBit : Bool) :
    SimpleGraph (Σ i : Fin r, Fin (c.sizes i)) :=
  SimpleGraph.thresholdBagGraph initBit c.sizes

/-- Decidable adjacency instance for `CompactCreativeSeq.toGraphWith`. -/
@[nolint defsWithUnderscore]
instance instDecidableRelToGraphWithAdj (c : CompactCreativeSeq r) (initBit : Bool) :
    DecidableRel (c.toGraphWith initBit).Adj := fun u v ↦
  inferInstanceAs
    (Decidable (u ≠ v ∧ SimpleGraph.thresholdBagType initBit (max u.1 v.1).val = true))

/-- Definitional expansion of `CompactCreativeSeq.toGraphWith`. -/
lemma toGraphWith_def (c : CompactCreativeSeq r) (initBit : Bool) :
    c.toGraphWith initBit = SimpleGraph.thresholdBagGraph initBit c.sizes := rfl

/-- Adjacency characterization of `CompactCreativeSeq.toGraphWith`. -/
@[simp, grind =]
theorem toGraphWith_adj (c : CompactCreativeSeq r) (initBit : Bool)
    {u v : Σ i : Fin r, Fin (c.sizes i)} :
    (c.toGraphWith initBit).Adj u v ↔
      u ≠ v ∧ SimpleGraph.thresholdBagType initBit (max u.1 v.1).val = true := by
  rw [toGraphWith_def c initBit, SimpleGraph.thresholdBagGraph_adj]

/-- Canonical connected threshold graph `C(a₁, ..., aᵣ)` associated to a compact creative
sequence `c`, choosing `initBit = decide (Odd r)` so that the final cell is always a join cell.
-/
@[expose, nolint defsWithUnderscore]
def toGraph (c : CompactCreativeSeq r) :
    SimpleGraph (Σ i : Fin r, Fin (c.sizes i)) :=
  c.toGraphWith (decide (Odd r))

/-- Decidable adjacency instance for `CompactCreativeSeq.toGraph`. -/
@[nolint defsWithUnderscore]
instance instDecidableRelToGraphAdj (c : CompactCreativeSeq r) : DecidableRel c.toGraph.Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable (u ≠ v ∧ SimpleGraph.thresholdBagType (decide (Odd r)) (max u.1 v.1).val = true))

/-- Definitional expansion of `CompactCreativeSeq.toGraph`. -/
lemma toGraph_def (c : CompactCreativeSeq r) : c.toGraph = c.toGraphWith (decide (Odd r)) := rfl

/-- Adjacency characterization of `CompactCreativeSeq.toGraph`. -/
@[simp, grind =]
theorem toGraph_adj (c : CompactCreativeSeq r) {u v : Σ i : Fin r, Fin (c.sizes i)} :
    c.toGraph.Adj u v ↔
      u ≠ v ∧ SimpleGraph.thresholdBagType (decide (Odd r)) (max u.1 v.1).val = true := by
  rw [toGraph_def c, toGraphWith_adj c]

/-- Canonical bijection `(Σ i : Fin r, Fin (c.sizes i)) ≃ Fin c.order`. -/
@[expose, nolint defsWithUnderscore]
def cellEquiv (c : CompactCreativeSeq r) :
    (Σ i : Fin r, Fin (c.sizes i)) ≃ Fin c.order :=
  finSigmaFinEquiv.trans (finCongr c.order_def.symm)

/-- Definitional expansion of `CompactCreativeSeq.cellEquiv`. -/
lemma cellEquiv_def (c : CompactCreativeSeq r) :
    c.cellEquiv = finSigmaFinEquiv.trans (finCongr c.order_def.symm) := rfl

@[simp, grind =]
theorem cellEquiv_apply_val (c : CompactCreativeSeq r) (u : Σ i : Fin r, Fin (c.sizes i)) :
    (c.cellEquiv u : ℕ) = (finSigmaFinEquiv u : ℕ) := rfl

/-- Binary creative sequence on `Fin c.order` obtained by repeating `thresholdBagType initBit i`
for `c.sizes i` entries in cell `i`. -/
@[expose, nolint defsWithUnderscore]
def toBCS (c : CompactCreativeSeq r) (initBit : Bool) : Fin c.order → Bool :=
  fun k ↦ SimpleGraph.thresholdBagType initBit (c.cellEquiv.symm k).1.val

/-- Definitional expansion of `CompactCreativeSeq.toBCS`. -/
lemma toBCS_def (c : CompactCreativeSeq r) (initBit : Bool) :
    c.toBCS initBit =
      fun k ↦ SimpleGraph.thresholdBagType initBit (c.cellEquiv.symm k).1.val := rfl

/-- Pointwise evaluation of `CompactCreativeSeq.toBCS`. -/
@[simp, grind =]
theorem toBCS_apply (c : CompactCreativeSeq r) (initBit : Bool) (k : Fin c.order) :
    c.toBCS initBit k = SimpleGraph.thresholdBagType initBit (c.cellEquiv.symm k).1.val := rfl

/-- Evaluation of `CompactCreativeSeq.toBCS` at sigma-indexed coordinate `c.cellEquiv u`. -/
theorem toBCS_cellEquiv (c : CompactCreativeSeq r) (initBit : Bool)
    (u : Σ i : Fin r, Fin (c.sizes i)) :
    c.toBCS initBit (c.cellEquiv u) = SimpleGraph.thresholdBagType initBit u.1.val := by
  rw [toBCS_apply c initBit, Equiv.symm_apply_apply]

private lemma prefixSum_mono {m : ℕ} (a : Fin m → ℕ) {p q : ℕ} (hpq : p ≤ q) (hq : q ≤ m) :
    (∑ i : Fin p, a ⟨i.val, by omega⟩) ≤ ∑ i : Fin q, a ⟨i.val, by omega⟩ := by
  induction hpq with
  | refl => exact le_rfl
  | step _ ih =>
    rename_i k _; rw [Fin.sum_univ_castSucc]; exact (ih (by omega)).trans (Nat.le_add_right _ _)

private lemma finSigmaFinEquiv_lt_of_fst_lt {m : ℕ} {a : Fin m → ℕ}
    {u v : Σ i : Fin m, Fin (a i)} (huv : u.1 < v.1) :
    finSigmaFinEquiv u < finSigmaFinEquiv v := by
  rcases u with ⟨i, x⟩; rcases v with ⟨j, y⟩
  change (finSigmaFinEquiv ⟨i, x⟩ : ℕ) < (finSigmaFinEquiv ⟨j, y⟩ : ℕ)
  rw [finSigmaFinEquiv_apply, finSigmaFinEquiv_apply]
  have h1 : (∑ k : Fin i, a (Fin.castLE i.2.le k)) + x.val <
      (∑ k : Fin (i.val + 1), a ⟨k.val, by have := j.isLt; omega⟩) := by
    rw [Fin.sum_univ_castSucc]; exact Nat.add_lt_add_left x.isLt _
  exact lt_of_lt_of_le h1 ((prefixSum_mono a (show i.val + 1 ≤ j.val from huv) j.isLt.le).trans
    (Nat.le_add_right _ _))

private lemma cellEquiv_symm_fst_max (c : CompactCreativeSeq r)
    (u v : Σ i : Fin r, Fin (c.sizes i)) :
    (c.cellEquiv.symm (max (c.cellEquiv u) (c.cellEquiv v))).1 = max u.1 v.1 := by
  have hlt_iff : ∀ a b : Σ i : Fin r, Fin (c.sizes i),
      a.1 < b.1 → c.cellEquiv a < c.cellEquiv b := fun a b hab ↦
    Fin.mk_lt_mk.mpr (finSigmaFinEquiv_lt_of_fst_lt hab)
  rcases lt_trichotomy u.1 v.1 with hlt | heq | hgt
  · rw [max_eq_right (hlt_iff u v hlt).le, max_eq_right hlt.le, Equiv.symm_apply_apply]
  · rw [max_eq_left heq.symm.le]
    rcases le_total (c.cellEquiv u) (c.cellEquiv v) with hle | hle
    · rw [max_eq_right hle, Equiv.symm_apply_apply, heq]
    · rw [max_eq_left hle, Equiv.symm_apply_apply]
  · rw [max_eq_left (hlt_iff v u hgt).le, max_eq_left hgt.le, Equiv.symm_apply_apply]

/-- Expanding a compact creative sequence `c` always produces a valid binary creative sequence
`c.toBCS initBit`. -/
theorem isBinaryCreativeSeq_toBCS (c : CompactCreativeSeq r) (initBit : Bool) :
    IsBinaryCreativeSeq (c.toBCS initBit) := fun h0 h1 ↦ by
  have h2 := c.two_le_head
  let u₀ : Σ i : Fin r, Fin (c.sizes i) := ⟨⟨0, c.pos_r⟩, ⟨0, by omega⟩⟩
  let u₁ : Σ i : Fin r, Fin (c.sizes i) := ⟨⟨0, c.pos_r⟩, ⟨1, by omega⟩⟩
  have heq0 : (⟨0, h0⟩ : Fin c.order) = c.cellEquiv u₀ :=
    Fin.ext (by rw [cellEquiv_apply_val, finSigmaFinEquiv_apply]; simp [u₀])
  have heq1 : (⟨1, h1⟩ : Fin c.order) = c.cellEquiv u₁ :=
    Fin.ext (by rw [cellEquiv_apply_val, finSigmaFinEquiv_apply]; simp [u₁])
  rw [heq0, heq1, toBCS_cellEquiv, toBCS_cellEquiv]

/-- Explicit graph isomorphism between `c.toGraphWith initBit` and
`SimpleGraph.thresholdSeqGraph (c.toBCS initBit)`. -/
@[expose, nolint defsWithUnderscore]
def toGraphWithIsoSeq (c : CompactCreativeSeq r) (initBit : Bool) :
    c.toGraphWith initBit ≃g SimpleGraph.thresholdSeqGraph (c.toBCS initBit) where
  toEquiv := c.cellEquiv
  map_rel_iff' {u v} := by
    rw [SimpleGraph.thresholdSeqGraph_adj, toGraphWith_adj, c.cellEquiv.injective.ne_iff,
      toBCS_apply, cellEquiv_symm_fst_max]

@[simp, grind =]
theorem toGraphWithIsoSeq_apply (c : CompactCreativeSeq r) (initBit : Bool)
    (u : Σ i : Fin r, Fin (c.sizes i)) : c.toGraphWithIsoSeq initBit u = c.cellEquiv u := rfl

@[simp, grind =]
theorem toGraphWithIsoSeq_symm_apply (c : CompactCreativeSeq r) (initBit : Bool)
    (k : Fin c.order) : (c.toGraphWithIsoSeq initBit).symm k = c.cellEquiv.symm k := rfl

/-- Explicit graph isomorphism between `c.toGraph` and
`SimpleGraph.thresholdSeqGraph (c.toBCS (decide (Odd r)))`. -/
@[expose, nolint defsWithUnderscore]
def toGraphIsoSeq (c : CompactCreativeSeq r) :
    c.toGraph ≃g SimpleGraph.thresholdSeqGraph (c.toBCS (decide (Odd r))) :=
  c.toGraphWithIsoSeq (decide (Odd r))

@[simp, grind =]
theorem toGraphIsoSeq_apply (c : CompactCreativeSeq r) (u : Σ i : Fin r, Fin (c.sizes i)) :
    c.toGraphIsoSeq u = c.cellEquiv u := rfl

@[simp, grind =]
theorem toGraphIsoSeq_symm_apply (c : CompactCreativeSeq r) (k : Fin c.order) :
    c.toGraphIsoSeq.symm k = c.cellEquiv.symm k := rfl

/-- Every graph `c.toGraphWith initBit` is a threshold graph. -/
theorem isThresholdGraph_toGraphWith (c : CompactCreativeSeq r) (initBit : Bool) :
    (c.toGraphWith initBit).IsThresholdGraph :=
  SimpleGraph.isThresholdGraph_thresholdBagGraph initBit c.sizes

/-- Every graph `c.toGraph` is a threshold graph. -/
theorem isThresholdGraph_toGraph (c : CompactCreativeSeq r) : c.toGraph.IsThresholdGraph :=
  c.isThresholdGraph_toGraphWith (decide (Odd r))

/-- `c.toGraphWith initBit` is connected if and only if the last cell `r - 1` is a join cell. -/
theorem connected_toGraphWith_iff (c : CompactCreativeSeq r) (initBit : Bool) :
    (c.toGraphWith initBit).Connected ↔ SimpleGraph.thresholdBagType initBit (r - 1) = true := by
  rw [toGraphWith_def, SimpleGraph.connected_thresholdBagGraph_iff c.pos_r initBit c.pos_sizes]
  refine or_iff_left fun ⟨_, ha0⟩ ↦ ?_; have h2 := c.two_le_head; omega

/-- Every canonical compact creative sequence graph `c.toGraph` is connected. -/
theorem connected_toGraph (c : CompactCreativeSeq r) : c.toGraph.Connected := by
  rw [toGraph_def, c.connected_toGraphWith_iff, SimpleGraph.thresholdBagType_def]
  have hr := c.pos_r
  rcases Nat.mod_two_eq_zero_or_one r with hmod | hmod
  · simp [Nat.not_odd_iff_even.mpr (Nat.even_iff.mpr hmod), show (r - 1) % 2 = 1 by omega]
  · simp [Nat.odd_iff.mpr hmod, show (r - 1) % 2 = 0 by omega]

private def bagTerm (initBit : Bool) (a : Fin r → ℕ) (i j : Fin r) : ℕ :=
  if j < i then (if SimpleGraph.thresholdBagType initBit i.val then a j else 0)
  else if j = i then (if SimpleGraph.thresholdBagType initBit i.val then a i - 1 else 0)
  else (if SimpleGraph.thresholdBagType initBit j.val then a j else 0)

/-- Common vertex degree in cell `i` of `c.toGraphWith initBit`. -/
@[expose, nolint defsWithUnderscore]
def cellDegree (c : CompactCreativeSeq r) (initBit : Bool) (i : Fin r) : ℕ :=
  ∑ j : Fin r,
    if j < i then (if SimpleGraph.thresholdBagType initBit i.val then c.sizes j else 0)
    else if j = i then (if SimpleGraph.thresholdBagType initBit i.val then c.sizes i - 1 else 0)
    else (if SimpleGraph.thresholdBagType initBit j.val then c.sizes j else 0)

/-- Definitional expansion of `CompactCreativeSeq.cellDegree`. -/
lemma cellDegree_def (c : CompactCreativeSeq r) (initBit : Bool) (i : Fin r) :
    c.cellDegree initBit i =
      ∑ j : Fin r,
        if j < i then (if SimpleGraph.thresholdBagType initBit i.val then c.sizes j else 0)
        else if j = i then (if SimpleGraph.thresholdBagType initBit i.val then c.sizes i - 1 else 0)
        else (if SimpleGraph.thresholdBagType initBit j.val then c.sizes j else 0) := rfl

/-- Evaluation of `CompactCreativeSeq.cellDegree`. -/
@[simp, grind =]
theorem cellDegree_apply (c : CompactCreativeSeq r) (initBit : Bool) (i : Fin r) :
    c.cellDegree initBit i =
      ∑ j : Fin r,
        if j < i then (if SimpleGraph.thresholdBagType initBit i.val then c.sizes j else 0)
        else if j = i then (if SimpleGraph.thresholdBagType initBit i.val then c.sizes i - 1 else 0)
        else (if SimpleGraph.thresholdBagType initBit j.val then c.sizes j else 0) := rfl

private lemma card_filter_ne_univ {n : ℕ} (x : Fin n) :
    (Finset.univ.filter (fun y : Fin n ↦ y ≠ x)).card = n - 1 := by
  have heq : Finset.univ.filter (fun y : Fin n ↦ y ≠ x) = Finset.univ.erase x := by
    ext y; simp [ne_comm]
  rw [heq, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]

private lemma sum_adj_cell_eq (c : CompactCreativeSeq r) (initBit : Bool)
    (i : Fin r) (x : Fin (c.sizes i)) (j : Fin r) :
    (Finset.univ.filter (fun y : Fin (c.sizes j) ↦
        (c.toGraphWith initBit).Adj ⟨i, x⟩ ⟨j, y⟩)).card =
      bagTerm initBit c.sizes i j := by
  dsimp only [bagTerm]
  rcases lt_trichotomy j i with hlt | rfl | hgt
  · have hne : ∀ y : Fin (c.sizes j), (⟨i, x⟩ : Σ k, Fin (c.sizes k)) ≠ ⟨j, y⟩ := fun y h ↦
      hlt.ne' (congrArg Sigma.fst h)
    simp only [hlt, ↓reduceIte, toGraphWith_adj, max_eq_left hlt.le]
    cases SimpleGraph.thresholdBagType initBit i.val <;> simp [hne]
  · have hne : ∀ y : Fin (c.sizes j),
        ((⟨j, x⟩ : Σ k, Fin (c.sizes k)) ≠ ⟨j, y⟩) ↔ y ≠ x := fun y ↦
      ⟨fun h hyx ↦ h (by subst hyx; rfl), fun h heq ↦ h (eq_of_heq (Sigma.mk.inj heq).2).symm⟩
    simp only [lt_irrefl, ↓reduceIte, toGraphWith_adj, max_self, hne]
    cases SimpleGraph.thresholdBagType initBit j.val
    · simp
    · simp only [and_true, ne_eq]; exact card_filter_ne_univ x
  · have hne : ∀ y : Fin (c.sizes j), (⟨i, x⟩ : Σ k, Fin (c.sizes k)) ≠ ⟨j, y⟩ := fun y h ↦
      hgt.ne (congrArg Sigma.fst h)
    simp only [not_lt_of_gt hgt, hgt.ne', ↓reduceIte, toGraphWith_adj, max_eq_right hgt.le]
    cases SimpleGraph.thresholdBagType initBit j.val <;> simp [hne]

/-- Every vertex `⟨i, x⟩` in cell `i` of `c.toGraphWith initBit` has degree
`c.cellDegree initBit i`. -/
theorem degree_toGraphWith_eq_cellDegree (c : CompactCreativeSeq r) (initBit : Bool)
    (i : Fin r) (x : Fin (c.sizes i)) :
    (c.toGraphWith initBit).degree ⟨i, x⟩ = c.cellDegree initBit i := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hmem : ∀ v : Σ j : Fin r, Fin (c.sizes j),
      v ∈ (c.toGraphWith initBit).neighborFinset ⟨i, x⟩ ↔
        (c.toGraphWith initBit).Adj ⟨i, x⟩ v := fun v ↦ SimpleGraph.mem_neighborFinset _ _ _
  have hcard : ((c.toGraphWith initBit).neighborFinset ⟨i, x⟩).card =
      ∑ j : Fin r, (Finset.univ.filter (fun y : Fin (c.sizes j) ↦
        (c.toGraphWith initBit).Adj ⟨i, x⟩ ⟨j, y⟩)).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun v _ ↦ ⟨v.1, v.2⟩)
      (fun v hv ↦ Finset.mem_sigma.mpr ⟨Finset.mem_univ v.1,
        Finset.mem_filter.mpr ⟨Finset.mem_univ v.2, (hmem v).mp hv⟩⟩)
      (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ h)
      (fun ⟨j, y⟩ h ↦ ⟨⟨j, y⟩, (hmem ⟨j, y⟩).mpr (Finset.mem_filter.mp (Finset.mem_sigma.mp h).2).2,
        rfl⟩)
  rw [hcard, cellDegree_apply]
  exact Finset.sum_congr rfl fun j _ ↦ sum_adj_cell_eq c initBit i x j

private lemma cellDegree_add_compl (c : CompactCreativeSeq r) (initBit : Bool) (i : Fin r) :
    c.cellDegree initBit i + c.cellDegree (!initBit) i = c.order - 1 := by
  have hterm : ∀ j : Fin r,
      bagTerm initBit c.sizes i j + bagTerm (!initBit) c.sizes i j =
        if j = i then c.sizes i - 1 else c.sizes j := fun j ↦ by
    dsimp only [bagTerm]; simp_rw [← SimpleGraph.not_thresholdBagType]
    rcases lt_trichotomy j i with hlt | rfl | hgt
    · simp only [hlt, ↓reduceIte, hlt.ne]; cases SimpleGraph.thresholdBagType initBit i.val <;> simp
    · simp only [lt_irrefl, ↓reduceIte]; cases SimpleGraph.thresholdBagType initBit j.val <;> simp
    · simp only [not_lt_of_gt hgt, hgt.ne', ↓reduceIte]
      cases SimpleGraph.thresholdBagType initBit j.val <;> simp
  change (∑ j : Fin r, bagTerm initBit c.sizes i j) +
      (∑ j : Fin r, bagTerm (!initBit) c.sizes i j) = c.order - 1
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun j _ ↦ hterm j,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [↓reduceIte]
  have hrest : ∑ j ∈ Finset.univ.erase i, (if j = i then c.sizes i - 1 else c.sizes j) =
      ∑ j ∈ Finset.univ.erase i, c.sizes j :=
    Finset.sum_congr rfl fun j hj ↦ ite_eq_right fun h ↦ absurd h (Finset.mem_erase.mp hj).1
  rw [hrest]
  have hord : c.sizes i + ∑ j ∈ Finset.univ.erase i, c.sizes j = c.order :=
    (Finset.add_sum_erase Finset.univ c.sizes (Finset.mem_univ i)).trans c.order_def.symm
  have hpos : 1 ≤ c.sizes i := c.pos_sizes i
  omega

private lemma cellDegree_lt_of_lt_of_false (c : CompactCreativeSeq r) (initBit : Bool)
    {i₁ i₂ : Fin r} (hij : i₁ < i₂) (hfalse : SimpleGraph.thresholdBagType initBit i₂.val = false) :
    c.cellDegree initBit i₂ < c.cellDegree initBit i₁ := by
  have hle : ∀ j ∈ (Finset.univ : Finset (Fin r)),
      bagTerm initBit c.sizes i₂ j ≤ bagTerm initBit c.sizes i₁ j := fun j _ ↦ by
    dsimp only [bagTerm]
    rcases le_or_gt j i₂ with hj₂ | hj₂
    · have hzero : (if j < i₂ then
          (if SimpleGraph.thresholdBagType initBit i₂.val then c.sizes j else 0)
          else if j = i₂ then
            (if SimpleGraph.thresholdBagType initBit i₂.val then c.sizes i₂ - 1 else 0)
          else (if SimpleGraph.thresholdBagType initBit j.val then c.sizes j else 0)) = 0 := by
        rcases lt_or_eq_of_le hj₂ with hlt | rfl <;> simp [*]
      omega
    · have hj₁ : i₁ < j := hij.trans hj₂
      simp [not_lt_of_gt hj₂, hj₂.ne', not_lt_of_gt hj₁, hj₁.ne']
  obtain ⟨j₀, hj₀1, hj₀2⟩ : ∃ j₀ : Fin r,
      0 < bagTerm initBit c.sizes i₁ j₀ ∧ bagTerm initBit c.sizes i₂ j₀ = 0 := by
    cases hbit1 : SimpleGraph.thresholdBagType initBit i₁.val
    · have hne_succ : i₂.val ≠ i₁.val + 1 := fun heq ↦ by
        have hsucc := SimpleGraph.thresholdBagType_succ initBit i₁.val
        rw [← heq, hfalse, hbit1] at hsucc; exact Bool.false_ne_true hsucc
      have hlt_succ : i₁.val + 1 < i₂.val := by have : i₁.val < i₂.val := hij; omega
      let j₀ : Fin r := ⟨i₁.val + 1, by omega⟩
      have hbit_j₀ : SimpleGraph.thresholdBagType initBit j₀.val = true := by
        dsimp [j₀]; rw [SimpleGraph.thresholdBagType_succ, hbit1]; rfl
      have hj₁ : i₁ < j₀ := Fin.mk_lt_mk.mpr (by omega)
      have hj₂ : j₀ < i₂ := Fin.mk_lt_mk.mpr hlt_succ
      have hpos : 0 < c.sizes j₀ := c.pos_sizes j₀
      exact ⟨j₀, by simpa [bagTerm, not_lt_of_gt hj₁, hj₁.ne', hbit_j₀] using hpos,
        by simp [bagTerm, hj₂, hfalse]⟩
    · let j₀ : Fin r := ⟨0, c.pos_r⟩
      have hj₀_le1 : j₀ ≤ i₁ := Fin.le_def.mpr (Nat.zero_le _)
      have hj₀_lt2 : j₀ < i₂ := lt_of_le_of_lt hj₀_le1 hij
      have hhead : 2 ≤ c.sizes j₀ := c.two_le_head
      refine ⟨j₀, ?_, by simp [bagTerm, hj₀_lt2, hfalse]⟩
      dsimp only [bagTerm]
      rcases lt_or_eq_of_le hj₀_le1 with hlt | rfl
      · simp only [hlt, ↓reduceIte, hbit1]; omega
      · simp only [lt_irrefl, ↓reduceIte, hbit1]; omega
  exact Finset.sum_lt_sum hle ⟨j₀, Finset.mem_univ j₀, hj₀2.trans_lt hj₀1⟩

private lemma cellDegree_lt_of_lt (c : CompactCreativeSeq r) (initBit : Bool)
    {i₁ i₂ : Fin r} (hij : i₁ < i₂) :
    c.cellDegree initBit i₂ ≠ c.cellDegree initBit i₁ := by
  cases hbit2 : SimpleGraph.thresholdBagType initBit i₂.val
  · exact (cellDegree_lt_of_lt_of_false c initBit hij hbit2).ne
  · have hbit2' : SimpleGraph.thresholdBagType (!initBit) i₂.val = false := by
      rw [← SimpleGraph.not_thresholdBagType, hbit2]; rfl
    have hlt' := cellDegree_lt_of_lt_of_false c (!initBit) hij hbit2'
    have hs1 := c.cellDegree_add_compl initBit i₁
    have hs2 := c.cellDegree_add_compl initBit i₂
    omega

/-- The `r` cell degrees of `c.toGraphWith initBit` are pairwise distinct. -/
theorem cellDegree_injective (c : CompactCreativeSeq r) (initBit : Bool) :
    Function.Injective (c.cellDegree initBit) := fun i₁ i₂ heq ↦ by
  rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
  · exact absurd heq.symm (cellDegree_lt_of_lt c initBit hlt)
  · rfl
  · exact absurd heq (cellDegree_lt_of_lt c initBit hgt)

/-- The graph `c.toGraphWith initBit` has exactly `r` distinct vertex degrees. -/
theorem card_range_degree_toGraphWith (c : CompactCreativeSeq r) (initBit : Bool) :
    Fintype.card (Set.range fun v ↦ (c.toGraphWith initBit).degree v) = r := by
  let f : Fin r → Set.range (fun v ↦ (c.toGraphWith initBit).degree v) := fun i ↦
    ⟨c.cellDegree initBit i, ⟨⟨i, ⟨0, c.pos_sizes i⟩⟩,
      degree_toGraphWith_eq_cellDegree c initBit i _⟩⟩
  have hf : Function.Bijective f :=
    ⟨fun _ _ h ↦ c.cellDegree_injective initBit (congrArg Subtype.val h),
     fun ⟨_, ⟨i, x⟩, rfl⟩ ↦ ⟨i, Subtype.ext (degree_toGraphWith_eq_cellDegree c initBit i x).symm⟩⟩
  exact (Fintype.card_of_bijective hf).symm.trans (Fintype.card_fin r)

/-- Equitable quotient matrix of `c.toGraphWith initBit` with respect to the cell projection
`Sigma.fst`. -/
@[expose, nolint defsWithUnderscore]
def quotientMatrix (c : CompactCreativeSeq r) (initBit : Bool) :
    Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j ↦
    if i = j then
      if SimpleGraph.thresholdBagType initBit i.val then ((c.sizes i - 1 : ℕ) : ℝ) else 0
    else
      if SimpleGraph.thresholdBagType initBit (max i j).val then (c.sizes j : ℝ) else 0

/-- Definitional expansion of `CompactCreativeSeq.quotientMatrix`. -/
lemma quotientMatrix_def (c : CompactCreativeSeq r) (initBit : Bool) :
    c.quotientMatrix initBit =
      Matrix.of fun i j ↦
        if i = j then
          if SimpleGraph.thresholdBagType initBit i.val then ((c.sizes i - 1 : ℕ) : ℝ) else 0
        else
          if SimpleGraph.thresholdBagType initBit (max i j).val then (c.sizes j : ℝ) else 0 := rfl

/-- Entrywise evaluation of `CompactCreativeSeq.quotientMatrix`. -/
@[simp, grind =]
theorem quotientMatrix_apply (c : CompactCreativeSeq r) (initBit : Bool) (i j : Fin r) :
    c.quotientMatrix initBit i j =
      if i = j then
        if SimpleGraph.thresholdBagType initBit i.val then ((c.sizes i - 1 : ℕ) : ℝ) else 0
      else
        if SimpleGraph.thresholdBagType initBit (max i j).val then (c.sizes j : ℝ) else 0 := rfl
/-- The cell partition `Sigma.fst` is an equitable partition of
`SimpleGraph.thresholdBagGraph initBit a`. -/
theorem isEquitablePartition_thresholdBagGraph (initBit : Bool) (a : Fin r → ℕ) :
    Matrix.IsEquitablePartition Sigma.fst
      (Matrix.of fun i j : Fin r ↦
        if i = j then
          (if SimpleGraph.thresholdBagType initBit i.val then ((a i - 1 : ℕ) : ℝ) else 0)
        else (if SimpleGraph.thresholdBagType initBit (max i j).val then (a j : ℝ) else 0))
      ((SimpleGraph.thresholdBagGraph initBit a).adjMatrix ℝ) := by
  let B : ∀ i j : Fin r, Matrix (Fin (a i)) (Fin (a j)) ℝ := fun i j ↦
    Matrix.of fun x y ↦
      if (⟨i, x⟩ : Σ k, Fin (a k)) ≠ ⟨j, y⟩ ∧
          SimpleGraph.thresholdBagType initBit (max i j).val = true then 1 else 0
  have hadj : (SimpleGraph.thresholdBagGraph initBit a).adjMatrix ℝ = Matrix.fromSigmaBlocks B := by
    ext ⟨i, x⟩ ⟨j, y⟩
    rw [SimpleGraph.adjMatrix_apply, Matrix.fromSigmaBlocks_apply]
    simp only [B, Matrix.of_apply, SimpleGraph.thresholdBagGraph_adj, ne_eq]
  rw [hadj]
  refine Matrix.isEquitablePartition_fromSigmaBlocks fun i x j ↦ ?_
  dsimp only [B]; simp only [Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    have hne : ∀ y : Fin (a i), ((⟨i, x⟩ : Σ k, Fin (a k)) ≠ ⟨i, y⟩) ↔ y ≠ x := fun y ↦
      ⟨fun h hyx ↦ h (by subst hyx; rfl), fun h heq ↦ h (eq_of_heq (Sigma.mk.inj heq).2).symm⟩
    simp only [max_self, ↓reduceIte, hne]
    cases SimpleGraph.thresholdBagType initBit i.val
    · simp
    · simp only [and_true, ne_eq, ↓reduceIte]
      have hcard : (∑ y : Fin (a i), if y ≠ x then (1 : ℝ) else 0) =
          ((Finset.univ.filter (fun y : Fin (a i) ↦ y ≠ x)).card : ℝ) := by
        rw [Finset.card_filter, Nat.cast_sum]; simp
      rw [hcard, card_filter_ne_univ x]
  · have hne : ∀ y : Fin (a j), ¬ ((⟨i, x⟩ : Σ k, Fin (a k)) = ⟨j, y⟩) :=
      fun y h ↦ hij (congrArg Sigma.fst h)
    simp only [hij, ↓reduceIte, ne_eq, hne, not_false_eq_true, true_and]
    cases SimpleGraph.thresholdBagType initBit (max i j).val <;> simp

/-- The cell partition `Sigma.fst` is an equitable partition of `c.toGraphWith initBit` with
quotient matrix `c.quotientMatrix initBit`. -/
theorem isEquitablePartition_toGraphWith (c : CompactCreativeSeq r) (initBit : Bool) :
    Matrix.IsEquitablePartition Sigma.fst (c.quotientMatrix initBit)
      ((c.toGraphWith initBit).adjMatrix ℝ) :=
  isEquitablePartition_thresholdBagGraph initBit c.sizes

end CompactCreativeSeq

/-- Benchmark compact creative sequence `C(2, 3, 4, 5, 6, 7)` on `27` vertices. -/
@[nolint defsWithUnderscore]
def ccs234567 : CompactCreativeSeq 6 :=
  ⟨![2, 3, 4, 5, 6, 7], by decide, by decide, fun i ↦ by fin_cases i <;> decide⟩

/-- `ccs234567` has order `27`. -/
theorem ccs234567_order : ccs234567.order = 27 := by rw [CompactCreativeSeq.order_def]; decide

/-- Benchmark compact creative sequence `C(2, 1, 1, 5, 1, 3, 1)` on `14` vertices. -/
@[nolint defsWithUnderscore]
def ccs2115131 : CompactCreativeSeq 7 :=
  ⟨![2, 1, 1, 5, 1, 3, 1], by decide, by decide, fun i ↦ by fin_cases i <;> decide⟩

/-- `ccs2115131` has order `14`. -/
theorem ccs2115131_order : ccs2115131.order = 14 := by rw [CompactCreativeSeq.order_def]; decide

/-- Benchmark compact creative sequence `C(2, 3, 4, 5)` on `14` vertices. -/
@[nolint defsWithUnderscore]
def ccs2345 : CompactCreativeSeq 4 :=
  ⟨![2, 3, 4, 5], by decide, by decide, fun i ↦ by fin_cases i <;> decide⟩

/-- `ccs2345` has order `14`. -/
theorem ccs2345_order : ccs2345.order = 14 := by rw [CompactCreativeSeq.order_def]; decide

end CompactCreativeSeqSection

end Papers.arxiv_2605_03645
