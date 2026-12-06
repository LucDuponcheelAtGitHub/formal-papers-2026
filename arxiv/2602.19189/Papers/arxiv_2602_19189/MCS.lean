module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pei Heng, Yi Sun, Jianhua Guo, "An
   efficient recursive decomposition algorithm for undirected graphs", arXiv:2602.19189 (v1),
   https://arxiv.org/abs/2602.19189. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Finset.Defs

import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases

/-!
# Maximum Cardinality Search (Algorithm 1), Time-Stamped Weights, and Example 2.1

This module formalizes node orderings, suffix sets, time-stamped vertex and set weights, the
Maximum Cardinality Search (MCS) algorithm (Algorithm 1), constructive existence
of an MCS ordering on every finite simple graph, and the five-vertex worked example (Example 2.1,
Figure 1) from Section 2 of Pei Heng, Yi Sun, and Jianhua Guo,
*An efficient recursive decomposition algorithm for undirected graphs* (`arXiv:2602.19189v1`).

## Main declarations

- `Papers.arxiv_2602_19189.IsNodeOrdering`, `Papers.arxiv_2602_19189.isNodeOrdering_iff_bijOn`,
  `Papers.arxiv_2602_19189.mcsSuffix`, `Papers.arxiv_2602_19189.mcsSuffix_card_add_one`,
  `Papers.arxiv_2602_19189.mcsSuffix_eq_insert_of_apply_eq`,
  `Papers.arxiv_2602_19189.mcsBefore`, `Papers.arxiv_2602_19189.mcsAfter`,
  `Papers.arxiv_2602_19189.mcsWeightBefore`, `Papers.arxiv_2602_19189.mcsWeightAfter`,
  `Papers.arxiv_2602_19189.mcsStepWeightUpdate`,
  `Papers.arxiv_2602_19189.mcs_init_weight_invariant`,
  `Papers.arxiv_2602_19189.mcs_step_weight_invariant`,
  `Papers.arxiv_2602_19189.mcs_step_weight_invariant_at_vertex`,
  `Papers.arxiv_2602_19189.mcsSetWeightBefore`, `Papers.arxiv_2602_19189.mcsSetWeightAfter`,
  `Papers.arxiv_2602_19189.IsMCSOrdering`, `Papers.arxiv_2602_19189.exists_isMCSOrdering`
- `Papers.arxiv_2602_19189.fig3Graph`, `Papers.arxiv_2602_19189.fig3Alpha`,
  `Papers.arxiv_2602_19189.connected_fig3Graph`, `Papers.arxiv_2602_19189.isMCSOrdering_fig3`,
  `Papers.arxiv_2602_19189.fig3_mcsWeightBefore_self`,
  `Papers.arxiv_2602_19189.fig3_mcsWeightBefore_c_b`,
  `Papers.arxiv_2602_19189.fig3_mcsWeightAfter_c_b`,
  `Papers.arxiv_2602_19189.fig3_mcsSetWeightBefore_c_ab`,
  `Papers.arxiv_2602_19189.fig3_mcsSetWeightAfter_c_ab`

## Source correspondence

- `main.tex`, Section 2 (lines 197–253):
  node orderings $\alpha$, suffix sets $\mathcal{L}_i$, weights $w_{u^-}$ and $w_{u^+}$,
  Algorithm 1, Example 2.1, and Figure 1.
-/

public section

namespace Papers.arxiv_2602_19189

open SimpleGraph

/-! ### 1. Node Orderings, Suffix Sets, Time-Stamped Weights, and MCS Orderings -/

section MCSOrderings

variable {V : Type*} {G : SimpleGraph V}

/-- A function `α : V → ℕ` on a finite vertex type `V` is a **node ordering** if `α` is a bijection
from `V` onto `{1, …, |V|}` (equivalently, `α` is injective and takes values in
`[1, Fintype.card V]`). -/
@[nolint defsWithUnderscore]
def IsNodeOrdering (V : Type*) [Fintype V] (α : V → ℕ) : Prop :=
  Function.Injective α ∧ ∀ v : V, 1 ≤ α v ∧ α v ≤ Fintype.card V

lemma isNodeOrdering_def (V : Type*) [Fintype V] (α : V → ℕ) :
    IsNodeOrdering V α =
      (Function.Injective α ∧ ∀ v : V, 1 ≤ α v ∧ α v ≤ Fintype.card V) := by rfl

@[simp, grind =]
theorem isNodeOrdering_iff [Fintype V] {α : V → ℕ} :
    IsNodeOrdering V α ↔
      Function.Injective α ∧ ∀ v : V, 1 ≤ α v ∧ α v ≤ Fintype.card V := Iff.rfl

theorem IsNodeOrdering.injective [Fintype V] {α : V → ℕ} (h : IsNodeOrdering V α) :
    Function.Injective α := h.1
theorem IsNodeOrdering.one_le [Fintype V] {α : V → ℕ} (h : IsNodeOrdering V α) (v : V) :
    1 ≤ α v := (h.2 v).1
theorem IsNodeOrdering.le_card [Fintype V] {α : V → ℕ} (h : IsNodeOrdering V α) (v : V) :
    α v ≤ Fintype.card V := (h.2 v).2

/-- A node ordering `α` maps `Finset.univ` bijectively onto `Finset.Icc 1 (Fintype.card V)`. -/
theorem IsNodeOrdering.image_univ_eq_Icc [Fintype V] {α : V → ℕ} (h : IsNodeOrdering V α) :
    Finset.image α Finset.univ = Finset.Icc 1 (Fintype.card V) := by
  refine Finset.eq_of_subset_of_card_le (fun k hk ↦ ?_) ?_
  · obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_Icc.mpr (h.2 v)
  · rw [Finset.card_image_of_injective _ h.1, Finset.card_univ, Nat.card_Icc]; omega

/-- Surjectivity of a node ordering onto `{1, …, |V|}`. -/
theorem IsNodeOrdering.exists_apply_eq [Fintype V] {α : V → ℕ} (h : IsNodeOrdering V α)
    {i : ℕ} (hi₁ : 1 ≤ i) (hi₂ : i ≤ Fintype.card V) :
    ∃ v : V, α v = i := by
  have hi : i ∈ Finset.image α Finset.univ := by
    rw [h.image_univ_eq_Icc]; exact Finset.mem_Icc.mpr ⟨hi₁, hi₂⟩
  obtain ⟨v, -, hv⟩ := Finset.mem_image.mp hi
  exact ⟨v, hv⟩

/-- Literal equivalence with Section 2: `α` is a node ordering on `V` iff `α` is
a bijection from `Set.univ` onto `{1, …, |V|}`. -/
theorem isNodeOrdering_iff_bijOn [Fintype V] {α : V → ℕ} :
    IsNodeOrdering V α ↔ Set.BijOn α Set.univ (Finset.Icc 1 (Fintype.card V)) := by
  refine ⟨fun (h : IsNodeOrdering V α) ↦
      ⟨fun v _ ↦ Finset.mem_coe.mpr (Finset.mem_Icc.mpr (h.2 v)), h.1.injOn, ?_⟩,
    fun hb ↦ ⟨Set.injOn_univ.mp hb.2.1,
      fun v ↦ Finset.mem_Icc.mp (Finset.mem_coe.mp (hb.1 (Set.mem_univ v)))⟩⟩
  intro k hk
  obtain ⟨hi₁, hi₂⟩ := Finset.mem_Icc.mp (Finset.mem_coe.mp hk)
  obtain ⟨v, hv⟩ := IsNodeOrdering.exists_apply_eq h hi₁ hi₂
  exact ⟨v, Set.mem_univ v, hv⟩

/-- On a nonempty finite vertex type, a node ordering attains the minimum label `1`. -/
theorem IsNodeOrdering.exists_apply_eq_one [Fintype V] [Nonempty V] {α : V → ℕ}
    (h : IsNodeOrdering V α) :
    ∃ v : V, α v = 1 ∧ ∀ w : V, α v ≤ α w := by
  obtain ⟨v, hv⟩ := h.exists_apply_eq le_rfl Fintype.card_pos
  exact ⟨v, hv, fun w ↦ hv ▸ h.one_le w⟩

/-- On a nonempty finite vertex type, a node ordering attains the maximum label `Fintype.card V`. -/
theorem IsNodeOrdering.exists_apply_eq_card [Fintype V] [Nonempty V] {α : V → ℕ}
    (h : IsNodeOrdering V α) :
    ∃ v : V, α v = Fintype.card V ∧ ∀ w : V, α w ≤ α v := by
  obtain ⟨v, hv⟩ := h.exists_apply_eq Fintype.card_pos le_rfl
  exact ⟨v, hv, fun w ↦ hv ▸ h.le_card w⟩

/-- The suffix set $\mathcal{L}_i = \{w \in V \mid i \le \alpha(w)\}$ of vertices with label at
least `i`. -/
@[nolint defsWithUnderscore]
def mcsSuffix (α : V → ℕ) (i : ℕ) : Set V := {w : V | i ≤ α w}

lemma mcsSuffix_def (α : V → ℕ) (i : ℕ) : mcsSuffix α i = {w : V | i ≤ α w} := by rfl

@[simp, grind =]
theorem mem_mcsSuffix_iff {α : V → ℕ} {i : ℕ} {w : V} :
    w ∈ mcsSuffix α i ↔ i ≤ α w := Iff.rfl

/-- Initialization in Algorithm 1: $\mathcal{L}_{n+1} = \emptyset$. -/
theorem mcsSuffix_card_add_one [Fintype V] {α : V → ℕ} (hα : IsNodeOrdering V α) :
    mcsSuffix α (Fintype.card V + 1) = ∅ := by
  ext w
  simp only [mem_mcsSuffix_iff, Set.mem_empty_iff_false, iff_false, not_le]
  exact Nat.lt_succ_of_le (hα.le_card w)

/-- Suffix recurrence in Algorithm 1: when vertex `v` receives label `i`
(`α v = i`) under an injective ordering `α`, $\mathcal{L}_i = \mathcal{L}_{i+1} \cup \{v\}$. -/
theorem mcsSuffix_eq_insert_of_apply_eq {α : V → ℕ} (hα : Function.Injective α)
    {v : V} {i : ℕ} (hv : α v = i) :
    mcsSuffix α i = insert v (mcsSuffix α (i + 1)) := by
  ext w
  simp only [mem_mcsSuffix_iff, Set.mem_insert_iff]
  exact ⟨fun h ↦ (eq_or_lt_of_le h).imp (fun heq ↦ hα (heq.symm.trans hv.symm)) id,
    fun h ↦ h.elim (fun h ↦ h ▸ hv.ge) Nat.le_of_lt⟩

/-- The set $\mathcal{L}_{\alpha(u)+1} = \{w \in V \mid \alpha(u) < \alpha(w)\}$ of vertices already
numbered at time $u^-$ (before `u` receives its number). -/
@[nolint defsWithUnderscore]
def mcsBefore (α : V → ℕ) (u : V) : Set V := {w : V | α u < α w}

lemma mcsBefore_def (α : V → ℕ) (u : V) : mcsBefore α u = {w : V | α u < α w} := by rfl

@[simp, grind =]
theorem mem_mcsBefore_iff {α : V → ℕ} {u w : V} : w ∈ mcsBefore α u ↔ α u < α w := Iff.rfl

theorem mcsBefore_eq_mcsSuffix (α : V → ℕ) (u : V) :
    mcsBefore α u = mcsSuffix α (α u + 1) := by rfl

/-- The set $\mathcal{L}_{\alpha(u)} = \{w \in V \mid \alpha(u) \le \alpha(w)\}$ of vertices
numbered at time $u^+$ (when `u` completes its numbering). -/
@[nolint defsWithUnderscore]
def mcsAfter (α : V → ℕ) (u : V) : Set V := {w : V | α u ≤ α w}

lemma mcsAfter_def (α : V → ℕ) (u : V) : mcsAfter α u = {w : V | α u ≤ α w} := by rfl

@[simp, grind =]
theorem mem_mcsAfter_iff {α : V → ℕ} {u w : V} : w ∈ mcsAfter α u ↔ α u ≤ α w := Iff.rfl

theorem mcsAfter_eq_mcsSuffix (α : V → ℕ) (u : V) : mcsAfter α u = mcsSuffix α (α u) := by rfl

theorem mcsBefore_subset_mcsAfter (α : V → ℕ) (u : V) :
    mcsBefore α u ⊆ mcsAfter α u := fun _ hw ↦ Nat.le_of_lt hw

theorem mcsAfter_eq_insert_mcsBefore {α : V → ℕ} (hα : Function.Injective α) (u : V) :
    mcsAfter α u = insert u (mcsBefore α u) := by
  ext w; simp only [mem_mcsAfter_iff, Set.mem_insert_iff, mem_mcsBefore_iff]
  exact ⟨fun h ↦ (eq_or_lt_of_le h).imp (fun heq ↦ hα heq.symm) id,
    fun h ↦ h.elim (fun h ↦ h ▸ le_rfl) Nat.le_of_lt⟩

/-- The weight $w_{u^-}(v) = |N_G(v) \cap \mathcal{L}_{\alpha(u)+1}|$ of vertex `v` at time
$u^-$. -/
@[nolint defsWithUnderscore]
noncomputable def mcsWeightBefore (G : SimpleGraph V) (α : V → ℕ) (u v : V) : ℕ :=
  Set.ncard (G.neighborSet v ∩ mcsBefore α u)

lemma mcsWeightBefore_def (G : SimpleGraph V) (α : V → ℕ) (u v : V) :
    mcsWeightBefore G α u v = Set.ncard (G.neighborSet v ∩ mcsBefore α u) := by rfl

/-- The weight $w_{u^+}(v) = |N_G(v) \cap \mathcal{L}_{\alpha(u)}|$ of vertex `v` at time $u^+$.
For every unnumbered vertex `v` (`α v < α u`), `mcsWeightAfter G α u v` equals the algorithm's
maintained weight `w(v)` at time $u^+$. -/
@[nolint defsWithUnderscore]
noncomputable def mcsWeightAfter (G : SimpleGraph V) (α : V → ℕ) (u v : V) : ℕ :=
  Set.ncard (G.neighborSet v ∩ mcsAfter α u)

lemma mcsWeightAfter_def (G : SimpleGraph V) (α : V → ℕ) (u v : V) :
    mcsWeightAfter G α u v = Set.ncard (G.neighborSet v ∩ mcsAfter α u) := by rfl

/-- The set weight $w_{u^-}(A) = \max \{w_{u^-}(v) \mid v \in A,\ \alpha(v) \le \alpha(u)\}$, the
highest weight among unnumbered vertices in `A` at time $u^-$. -/
@[nolint defsWithUnderscore]
noncomputable def mcsSetWeightBefore (G : SimpleGraph V) (α : V → ℕ) (u : V) (A : Set V) : ℕ :=
  sSup (mcsWeightBefore G α u '' {v ∈ A | α v ≤ α u})

lemma mcsSetWeightBefore_def (G : SimpleGraph V) (α : V → ℕ) (u : V) (A : Set V) :
    mcsSetWeightBefore G α u A = sSup (mcsWeightBefore G α u '' {v ∈ A | α v ≤ α u}) := by rfl

/-- The set weight $w_{u^+}(A) = \max \{w_{u^+}(v) \mid v \in A,\ \alpha(v) < \alpha(u)\}$, the
highest weight among unnumbered vertices in `A` at time $u^+$. -/
@[nolint defsWithUnderscore]
noncomputable def mcsSetWeightAfter (G : SimpleGraph V) (α : V → ℕ) (u : V) (A : Set V) : ℕ :=
  sSup (mcsWeightAfter G α u '' {v ∈ A | α v < α u})

lemma mcsSetWeightAfter_def (G : SimpleGraph V) (α : V → ℕ) (u : V) (A : Set V) :
    mcsSetWeightAfter G α u A = sSup (mcsWeightAfter G α u '' {v ∈ A | α v < α u}) := by rfl

theorem mcsWeightBefore_le_mcsWeightAfter [Finite V] (G : SimpleGraph V) (α : V → ℕ) (u v : V) :
    mcsWeightBefore G α u v ≤ mcsWeightAfter G α u v :=
  Set.ncard_le_ncard (Set.inter_subset_inter_right _ (mcsBefore_subset_mcsAfter α u))
    (Set.toFinite _)

/-- As numbering proceeds from larger to smaller labels, `mcsWeightBefore G α u v` increases:
if `α u₁ ≤ α u₂`, then `mcsWeightBefore G α u₂ v ≤ mcsWeightBefore G α u₁ v`. -/
theorem mcsWeightBefore_anti_of_le [Finite V] {α : V → ℕ} {u₁ u₂ : V} (h : α u₁ ≤ α u₂) (v : V) :
    mcsWeightBefore G α u₂ v ≤ mcsWeightBefore G α u₁ v :=
  Set.ncard_le_ncard
    (Set.inter_subset_inter_right _ fun _ hw ↦ lt_of_le_of_lt h hw) (Set.toFinite _)

/-- If `u` and `v` are adjacent and `α` is injective, numbering `u` increments `v`'s weight by `1`:
$w_{u^+}(v) = w_{u^-}(v) + 1$. -/
theorem mcsWeightAfter_eq_add_one_of_adj [Finite V] {α : V → ℕ} (hα : Function.Injective α)
    {u v : V} (hadj : G.Adj u v) :
    mcsWeightAfter G α u v = mcsWeightBefore G α u v + 1 := by
  rw [mcsWeightAfter_def, mcsWeightBefore_def, mcsAfter_eq_insert_mcsBefore hα u]
  have hEq : G.neighborSet v ∩ insert u (mcsBefore α u) =
      insert u (G.neighborSet v ∩ mcsBefore α u) := by
    ext w; simp only [Set.mem_inter_iff, mem_neighborSet, Set.mem_insert_iff]
    exact ⟨fun ⟨hvw, hwu⟩ ↦ hwu.imp id fun hw ↦ ⟨hvw, hw⟩,
      fun h ↦ h.elim (fun h ↦ ⟨h ▸ hadj.symm, Or.inl h⟩) fun ⟨hvw, hw⟩ ↦ ⟨hvw, Or.inr hw⟩⟩
  have hu_notMem : u ∉ G.neighborSet v ∩ mcsBefore α u := fun h ↦ lt_irrefl (α u) h.2
  rw [hEq, Set.ncard_insert_of_notMem hu_notMem (Set.toFinite _)]

/-- If `u` and `v` are not adjacent and `α` is injective, numbering `u` leaves `v`'s weight
unchanged: $w_{u^+}(v) = w_{u^-}(v)$. -/
theorem mcsWeightAfter_eq_of_not_adj {α : V → ℕ} (hα : Function.Injective α)
    {u v : V} (hnadj : ¬ G.Adj u v) : mcsWeightAfter G α u v = mcsWeightBefore G α u v := by
  rw [mcsWeightAfter_def, mcsWeightBefore_def, mcsAfter_eq_insert_mcsBefore hα u]
  congr 1; ext w; simp only [Set.mem_inter_iff, mem_neighborSet, Set.mem_insert_iff]
  exact ⟨fun ⟨hvw, hwu⟩ ↦ ⟨hvw, hwu.resolve_left fun h ↦ hnadj (h ▸ hvw.symm)⟩,
    fun ⟨hvw, hw⟩ ↦ ⟨hvw, Or.inr hw⟩⟩

/-- One step of the weight update in Algorithm 1 (lines 218–220): when vertex `v`
receives label `i`, every unnumbered neighbor `x ∈ N_G(v) \cap (V \setminus \mathcal{L}_i)` has
its weight incremented by `1`, while all other vertices retain their weight. -/
@[nolint defsWithUnderscore]
noncomputable def mcsStepWeightUpdate (G : SimpleGraph V) (α : V → ℕ) (v : V) (i : ℕ)
    (w : V → ℕ) (x : V) : ℕ := by
  classical
  exact if x ∈ G.neighborSet v ∩ (Set.univ \ mcsSuffix α i) then w x + 1 else w x

theorem mcsStepWeightUpdate_of_mem {G : SimpleGraph V} {α : V → ℕ} {v : V} {i : ℕ}
    {w : V → ℕ} {x : V} (hx : x ∈ G.neighborSet v ∩ (Set.univ \ mcsSuffix α i)) :
    mcsStepWeightUpdate G α v i w x = w x + 1 := by
  unfold mcsStepWeightUpdate; split_ifs; rfl

theorem mcsStepWeightUpdate_of_notMem {G : SimpleGraph V} {α : V → ℕ} {v : V} {i : ℕ}
    {w : V → ℕ} {x : V} (hx : x ∉ G.neighborSet v ∩ (Set.univ \ mcsSuffix α i)) :
    mcsStepWeightUpdate G α v i w x = w x := by
  unfold mcsStepWeightUpdate; split_ifs; rfl

/-- Initialization invariant of Algorithm 1 (line 214): starting from `w₀ _ = 0`
at `i = n` matches `|N_G(x) \cap \mathcal{L}_{n+1}|` for every vertex `x : V`. -/
theorem mcs_init_weight_invariant [Fintype V] (G : SimpleGraph V) {α : V → ℕ}
    (hα : IsNodeOrdering V α) (x : V) :
    (0 : ℕ) = Set.ncard (G.neighborSet x ∩ mcsSuffix α (Fintype.card V + 1)) := by
  rw [mcsSuffix_card_add_one hα, Set.inter_empty, Set.ncard_empty]

/-- Loop invariant of Algorithm 1 (lines 214–221): if `w(x)` equals
`|N_G(x) \cap \mathcal{L}_{i+1}|` for all unnumbered vertices `x ∉ \mathcal{L}_{i+1}` and vertex
`v` receives label `i` (`α v = i` under injective `α`), then updating `w` via
`mcsStepWeightUpdate G α v i w` preserves the invariant `w'(x) = |N_G(x) \cap \mathcal{L}_i|` on
every remaining unnumbered vertex `x ∉ \mathcal{L}_i`. -/
theorem mcs_step_weight_invariant [Finite V] (G : SimpleGraph V) {α : V → ℕ}
    (hα : Function.Injective α) {v : V} {i : ℕ} (hv : α v = i) {w : V → ℕ}
    (hw : ∀ x ∉ mcsSuffix α (i + 1), w x = Set.ncard (G.neighborSet x ∩ mcsSuffix α (i + 1)))
    {x : V} (hx : x ∉ mcsSuffix α i) :
    mcsStepWeightUpdate G α v i w x = Set.ncard (G.neighborSet x ∩ mcsSuffix α i) := by
  have hx_i1 : x ∉ mcsSuffix α (i + 1) := fun h ↦ hx (Nat.le_of_lt h)
  have hv_notMem : v ∉ G.neighborSet x ∩ mcsSuffix α (i + 1) := by
    intro h; have : i + 1 ≤ α v := h.2; omega
  rw [mcsSuffix_eq_insert_of_apply_eq hα hv]
  by_cases hadj : G.Adj v x
  · have hmem : x ∈ G.neighborSet v ∩ (Set.univ \ mcsSuffix α i) :=
      ⟨hadj, Set.mem_univ x, hx⟩
    rw [mcsStepWeightUpdate_of_mem hmem, hw x hx_i1]
    have hEq : G.neighborSet x ∩ insert v (mcsSuffix α (i + 1)) =
        insert v (G.neighborSet x ∩ mcsSuffix α (i + 1)) := by
      ext y; simp only [Set.mem_inter_iff, mem_neighborSet, Set.mem_insert_iff]
      exact ⟨fun ⟨hxy, hyv⟩ ↦ hyv.imp id fun hy ↦ ⟨hxy, hy⟩,
        fun h ↦ h.elim (fun h ↦ ⟨h ▸ hadj.symm, Or.inl h⟩) fun ⟨hxy, hy⟩ ↦ ⟨hxy, Or.inr hy⟩⟩
    rw [hEq, Set.ncard_insert_of_notMem hv_notMem (Set.toFinite _)]
  · have hnmem : x ∉ G.neighborSet v ∩ (Set.univ \ mcsSuffix α i) := fun h ↦ hadj h.1
    rw [mcsStepWeightUpdate_of_notMem hnmem, hw x hx_i1]
    congr 1; ext y
    simp only [Set.mem_inter_iff, mem_neighborSet, Set.mem_insert_iff]
    exact ⟨fun ⟨hxy, hy⟩ ↦ ⟨hxy, Or.inr hy⟩,
      fun ⟨hxy, hyv⟩ ↦ ⟨hxy, hyv.resolve_left fun h ↦ hadj (h ▸ hxy.symm)⟩⟩

/-- Specialization of `mcs_step_weight_invariant` at step `i = α u`: if `w(x) = w_{u^-}(x)` for
every vertex `x` unnumbered at time $u^-$ (`α x ≤ α u`), then after updating `w` for `u`, the
new weight `mcsStepWeightUpdate G α u (α u) w x` equals `w_{u^+}(x)` for every vertex `x`
remaining unnumbered at time $u^+$ (`α x < α u`). -/
theorem mcs_step_weight_invariant_at_vertex [Finite V] (G : SimpleGraph V) {α : V → ℕ}
    (hα : Function.Injective α) (u : V) {w : V → ℕ}
    (hw : ∀ x, α x ≤ α u → w x = mcsWeightBefore G α u x)
    {x : V} (hx : α x < α u) :
    mcsStepWeightUpdate G α u (α u) w x = mcsWeightAfter G α u x := by
  rw [mcsWeightAfter_def, mcsAfter_eq_mcsSuffix]
  refine mcs_step_weight_invariant G hα rfl (fun y hy ↦ ?_) (by simpa [mem_mcsSuffix_iff] using hx)
  rw [hw y (by simpa [mem_mcsSuffix_iff] using hy), mcsWeightBefore_def, mcsBefore_eq_mcsSuffix]

theorem le_mcsSetWeightBefore [Finite V] {α : V → ℕ} {u v : V} {A : Set V}
    (hvA : v ∈ A) (hvu : α v ≤ α u) : mcsWeightBefore G α u v ≤ mcsSetWeightBefore G α u A :=
  le_csSup (Set.toFinite _).bddAbove ⟨v, ⟨hvA, hvu⟩, rfl⟩

theorem le_mcsSetWeightAfter [Finite V] {α : V → ℕ} {u v : V} {A : Set V}
    (hvA : v ∈ A) (hvu : α v < α u) : mcsWeightAfter G α u v ≤ mcsSetWeightAfter G α u A :=
  le_csSup (Set.toFinite _).bddAbove ⟨v, ⟨hvA, hvu⟩, rfl⟩

theorem mcsSetWeightBefore_le_iff [Finite V] {α : V → ℕ} {u : V} {A : Set V} {k : ℕ} :
    mcsSetWeightBefore G α u A ≤ k ↔ ∀ v ∈ A, α v ≤ α u → mcsWeightBefore G α u v ≤ k := by
  refine ⟨fun h v hvA hvu ↦ (le_mcsSetWeightBefore hvA hvu).trans h, fun h ↦ ?_⟩
  rw [mcsSetWeightBefore_def]
  rcases Set.eq_empty_or_nonempty (mcsWeightBefore G α u '' {v ∈ A | α v ≤ α u}) with hemp | hne
  · rw [hemp, csSup_empty]; exact Nat.zero_le k
  · exact csSup_le hne (by rintro _ ⟨v, ⟨hvA, hvu⟩, rfl⟩; exact h v hvA hvu)

theorem mcsSetWeightAfter_le_iff [Finite V] {α : V → ℕ} {u : V} {A : Set V} {k : ℕ} :
    mcsSetWeightAfter G α u A ≤ k ↔ ∀ v ∈ A, α v < α u → mcsWeightAfter G α u v ≤ k := by
  refine ⟨fun h v hvA hvu ↦ (le_mcsSetWeightAfter hvA hvu).trans h, fun h ↦ ?_⟩
  rw [mcsSetWeightAfter_def]
  rcases Set.eq_empty_or_nonempty (mcsWeightAfter G α u '' {v ∈ A | α v < α u}) with hemp | hne
  · rw [hemp, csSup_empty]; exact Nat.zero_le k
  · exact csSup_le hne (by rintro _ ⟨v, ⟨hvA, hvu⟩, rfl⟩; exact h v hvA hvu)

/-- A node ordering `α : V → ℕ` is a **Maximum Cardinality Search (MCS) ordering** of `G`
(Algorithm 1) if `α` is a node ordering of `V` and at each selection time $u^-$, the chosen vertex
`u` has maximum weight $w_{u^-}(u) \ge w_{u^-}(v)$ among all unnumbered vertices `v`
($\alpha(v) \le \alpha(u)$). -/
@[nolint defsWithUnderscore]
def IsMCSOrdering (G : SimpleGraph V) [Fintype V] (α : V → ℕ) : Prop :=
  IsNodeOrdering V α ∧ ∀ u v : V, α v ≤ α u → mcsWeightBefore G α u v ≤ mcsWeightBefore G α u u

lemma isMCSOrdering_def (G : SimpleGraph V) [Fintype V] (α : V → ℕ) :
    IsMCSOrdering G α =
      (IsNodeOrdering V α ∧
        ∀ u v : V, α v ≤ α u → mcsWeightBefore G α u v ≤ mcsWeightBefore G α u u) := by rfl

@[simp, grind =]
theorem isMCSOrdering_iff [Fintype V] {α : V → ℕ} :
    IsMCSOrdering G α ↔
      IsNodeOrdering V α ∧
        ∀ u v : V, α v ≤ α u → mcsWeightBefore G α u v ≤ mcsWeightBefore G α u u := Iff.rfl

theorem IsMCSOrdering.isNodeOrdering [Fintype V] {α : V → ℕ} (h : IsMCSOrdering G α) :
    IsNodeOrdering V α := h.1
theorem IsMCSOrdering.mcsWeightBefore_le [Fintype V] {α : V → ℕ} (h : IsMCSOrdering G α)
    {u v : V} (hvu : α v ≤ α u) :
    mcsWeightBefore G α u v ≤ mcsWeightBefore G α u u := h.2 u v hvu
theorem IsMCSOrdering.mcsSetWeightBefore_le [Fintype V] {α : V → ℕ} (h : IsMCSOrdering G α)
    (u : V) (A : Set V) :
    mcsSetWeightBefore G α u A ≤ mcsWeightBefore G α u u :=
  mcsSetWeightBefore_le_iff.mpr fun _ _ hvu ↦ h.mcsWeightBefore_le hvu

/-- Every finite simple graph `G` admits an MCS node ordering (Algorithm 1). -/
theorem exists_isMCSOrdering (G : SimpleGraph V) [Fintype V] :
    ∃ α : V → ℕ, IsMCSOrdering G α := by
  classical
  let n := Fintype.card V
  have step : ∀ k ≤ n, ∃ (S : Finset V) (α : V → ℕ),
      S.card = k ∧
      (∀ v, v ∈ S ↔ n - k < α v) ∧
      (∀ v ∈ S, α v ≤ n) ∧
      (∀ v ∉ S, α v = 0) ∧
      Set.InjOn α S ∧
      ∀ u ∈ S, ∀ v : V, α v ≤ α u → mcsWeightBefore G α u v ≤ mcsWeightBefore G α u u := by
    intro k
    induction k with
    | zero =>
      intro _; refine ⟨∅, fun _ ↦ 0, rfl, by simp, by simp, by simp, by simp, by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨S, α, hcard, hmem, hle_n, hzero, hinj, hmcs⟩ := ih (Nat.le_of_succ_le hk)
      have hcompl_ne : (Finset.univ \ S).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
        rw [Finset.card_univ, hcard] at this; omega
      let wFn (v : V) : ℕ := Set.ncard (G.neighborSet v ∩ (S : Set V))
      obtain ⟨u₀, hu₀_mem, hu₀_max⟩ := Finset.exists_max_image (Finset.univ \ S) wFn hcompl_ne
      have hu₀S : u₀ ∉ S := (Finset.mem_sdiff.mp hu₀_mem).2
      let S' : Finset V := insert u₀ S
      let α' : V → ℕ := Function.update α u₀ (n - k)
      have hα'_ne {v : V} (hv : v ≠ u₀) : α' v = α v := Function.update_of_ne hv _ _
      have hα'_of_mem {x : V} (hx : x ∈ S) : α' x = α x :=
        hα'_ne fun h ↦ hu₀S (by rwa [← h])
      have hα'_u₀ : α' u₀ = n - k := Function.update_self u₀ (n - k) α
      have hcard' : S'.card = k + 1 := by rw [Finset.card_insert_of_notMem hu₀S, hcard]
      have hmem' (v : V) : v ∈ S' ↔ n - (k + 1) < α' v := by
        by_cases hvu : v = u₀
        · rw [hvu]; simp only [S', Finset.mem_insert_self, hα'_u₀, true_iff]; omega
        · simp only [S', Finset.mem_insert, hvu, false_or, hα'_ne hvu]
          by_cases hvS : v ∈ S
          · have hlt := (hmem v).mp hvS
            exact ⟨fun _ ↦ by omega, fun _ ↦ hvS⟩
          · rw [hzero v hvS]
            exact ⟨fun h ↦ (hvS h).elim, fun h ↦ by omega⟩
      have hle_n' (v : V) (hv : v ∈ S') : α' v ≤ n := by
        rcases Finset.mem_insert.mp hv with hvu | hvS
        · rw [hvu, hα'_u₀]; omega
        · rw [hα'_of_mem hvS]; exact hle_n v hvS
      have hzero' (v : V) (hv : v ∉ S') : α' v = 0 := by
        have hvu : v ≠ u₀ := fun h ↦ hv (h ▸ Finset.mem_insert_self u₀ S)
        have hvS : v ∉ S := fun h ↦ hv (Finset.mem_insert_of_mem h)
        rw [hα'_ne hvu, hzero v hvS]
      have hinj' : Set.InjOn α' S' := by
        intro x hx y hy hxy
        rcases Finset.mem_insert.mp hx with hxu | hxS <;>
          rcases Finset.mem_insert.mp hy with hyu | hyS
        · rw [hxu, hyu]
        · rw [hxu, hα'_u₀, hα'_of_mem hyS] at hxy; have := (hmem y).mp hyS; omega
        · rw [hyu, hα'_of_mem hxS, hα'_u₀] at hxy; have := (hmem x).mp hxS; omega
        · rw [hα'_of_mem hxS, hα'_of_mem hyS] at hxy; exact hinj hxS hyS hxy
      have hbefore_old {u : V} (hu : u ∈ S) : mcsBefore α' u = mcsBefore α u := by
        ext w
        simp only [mem_mcsBefore_iff, hα'_of_mem hu]
        have hu_gt : n - k < α u := (hmem u).mp hu
        by_cases hwu : w = u₀
        · rw [hwu, hα'_u₀, hzero u₀ hu₀S]; omega
        · rw [hα'_ne hwu]
      have hbefore_u₀ : mcsBefore α' u₀ = (S : Set V) := by
        ext w
        simp only [mem_mcsBefore_iff, hα'_u₀, Finset.mem_coe]
        by_cases hwu : w = u₀
        · rw [hwu, hα'_u₀]; exact ⟨fun h ↦ (lt_irrefl _ h).elim, fun h ↦ (hu₀S h).elim⟩
        · rw [hα'_ne hwu, hmem w]
      refine ⟨S', α', hcard', hmem', hle_n', hzero', hinj', fun u hu v hvu ↦ ?_⟩
      rcases Finset.mem_insert.mp hu with hu_eq | huS
      · rw [hu_eq] at hvu ⊢
        simp only [mcsWeightBefore_def, hbefore_u₀]
        by_cases hvu₀ : v = u₀
        · rw [hvu₀]
        · have hv_not_S : v ∉ S := by
            intro hvS; rw [hα'_of_mem hvS, hα'_u₀] at hvu; have := (hmem v).mp hvS; omega
          exact hu₀_max v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv_not_S⟩)
      · simp only [mcsWeightBefore_def, hbefore_old huS]
        have hvu_old : α v ≤ α u := by
          rw [hα'_of_mem huS] at hvu
          by_cases hvu₀ : v = u₀
          · rw [hvu₀, hzero u₀ hu₀S]; exact Nat.zero_le _
          · rwa [hα'_ne hvu₀] at hvu
        exact hmcs u huS v hvu_old
  obtain ⟨S, α, hcard, hmem, hle_n, -, hinj, hmcs⟩ := step n le_rfl
  have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S hcard
  refine ⟨α, ⟨⟨fun x y hxy ↦ hinj (hSuniv ▸ Finset.mem_univ x) (hSuniv ▸ Finset.mem_univ y) hxy,
    fun v ↦ ?_⟩, fun u v hvu ↦ hmcs u (hSuniv ▸ Finset.mem_univ u) v hvu⟩⟩
  have hvS : v ∈ S := hSuniv ▸ Finset.mem_univ v
  have h1 : n - n < α v := (hmem v).mp hvS
  exact ⟨by omega, hle_n v hvS⟩

end MCSOrderings

/-! ### 2. Worked Example 2.1 and Figure 1 -/

section Fig3Example

/-- The five-vertex graph `G` from Example 2.1 / Figure 1, with vertices
`a = 0, b = 1, c = 2, d = 3, e = 4` and edges `(a, b), (d, e), (b, d), (a, e), (b, c), (c, e)`. -/
@[expose, nolint defsWithUnderscore] def fig3Graph : SimpleGraph (Fin 5) :=
  SimpleGraph.fromRel fun u v ↦
    (u = 0 ∧ v = 1) ∨ (u = 3 ∧ v = 4) ∨ (u = 1 ∧ v = 3) ∨
      (u = 0 ∧ v = 4) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 4)

/-- The MCS node ordering `α` on `fig3Graph` from Figure 1, assigning
`α(a) = 1, α(b) = 2, α(c) = 3, α(d) = 4, α(e) = 5`. -/
@[expose, nolint defsWithUnderscore] def fig3Alpha : Fin 5 → ℕ := ![1, 2, 3, 4, 5]

@[nolint defsWithUnderscore]
instance : DecidableRel fig3Graph.Adj := fun u v ↦ by
  unfold fig3Graph SimpleGraph.fromRel; infer_instance

/-- The five-vertex graph `fig3Graph` is connected. -/
theorem connected_fig3Graph : fig3Graph.Connected := by
  rw [connected_iff]
  refine ⟨fun u v ↦ ?_, ⟨4⟩⟩
  have h4 (w : Fin 5) : fig3Graph.Reachable 4 w := by
    fin_cases w
    · exact Adj.reachable (by decide)
    · exact (Adj.reachable (v := 0) (by decide)).trans (Adj.reachable (by decide))
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact .refl 4
  exact (h4 u).symm.trans (h4 v)

private lemma fig3_mcsWeightBefore_val (u v : Fin 5) :
    mcsWeightBefore fig3Graph fig3Alpha u v =
      (Finset.univ.filter fun w : Fin 5 ↦ fig3Graph.Adj v w ∧ fig3Alpha u < fig3Alpha w).card := by
  rw [mcsWeightBefore_def, ← Set.ncard_coe_finset]; congr 1; ext w; simp [mcsBefore]

private lemma fig3_mcsWeightAfter_val (u v : Fin 5) :
    mcsWeightAfter fig3Graph fig3Alpha u v =
      (Finset.univ.filter fun w : Fin 5 ↦ fig3Graph.Adj v w ∧ fig3Alpha u ≤ fig3Alpha w).card := by
  rw [mcsWeightAfter_def, ← Set.ncard_coe_finset]; congr 1; ext w; simp [mcsAfter]

/-- The ordering `fig3Alpha` on `fig3Graph` is a valid MCS ordering (Example 2.1 / Figure 1). -/
theorem isMCSOrdering_fig3 : IsMCSOrdering fig3Graph fig3Alpha := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro u v; fin_cases u <;> fin_cases v <;> decide
  · intro v; fin_cases v <;> decide
  · intro u v
    rw [fig3_mcsWeightBefore_val u v, fig3_mcsWeightBefore_val u u]
    fin_cases u <;> fin_cases v <;> decide

/-- The five final selection weights shown in Figure 1:
`w(a) = 2, w(b) = 2, w(c) = 1, w(d) = 1, w(e) = 0`. -/
theorem fig3_mcsWeightBefore_self (v : Fin 5) :
    mcsWeightBefore fig3Graph fig3Alpha v v = ![2, 2, 1, 1, 0] v := by
  rw [fig3_mcsWeightBefore_val]; fin_cases v <;> decide

/-- In Example 2.1 (Figure 1), $w_{c^-}(b) = 1$ (`c = 2`, `b = 1`). -/
theorem fig3_mcsWeightBefore_c_b :
    mcsWeightBefore fig3Graph fig3Alpha 2 1 = 1 := by
  rw [fig3_mcsWeightBefore_val]; decide

/-- In Example 2.1 (Figure 1), $w_{c^+}(b) = 2$ (`c = 2`, `b = 1`). -/
theorem fig3_mcsWeightAfter_c_b :
    mcsWeightAfter fig3Graph fig3Alpha 2 1 = 2 := by
  rw [fig3_mcsWeightAfter_val]; decide

private lemma fig3_mcsWeightBefore_c_a :
    mcsWeightBefore fig3Graph fig3Alpha 2 0 = 1 := by
  rw [fig3_mcsWeightBefore_val]; decide

private lemma fig3_mcsWeightAfter_c_a :
    mcsWeightAfter fig3Graph fig3Alpha 2 0 = 1 := by
  rw [fig3_mcsWeightAfter_val]; decide

/-- In Example 2.1 (Figure 1), $w_{c^-}(\{a, b\}) = 1$ (`c = 2`, `a = 0`, `b = 1`). -/
theorem fig3_mcsSetWeightBefore_c_ab :
    mcsSetWeightBefore fig3Graph fig3Alpha 2 ({0, 1} : Set (Fin 5)) = 1 := by
  apply le_antisymm
  · rw [mcsSetWeightBefore_le_iff]
    rintro v (rfl | rfl) _
    · exact fig3_mcsWeightBefore_c_a.le
    · exact fig3_mcsWeightBefore_c_b.le
  · rw [← fig3_mcsWeightBefore_c_b]
    exact le_mcsSetWeightBefore (by simp) (by decide)

/-- In Example 2.1 (Figure 1), $w_{c^+}(\{a, b\}) = 2$ (`c = 2`, `a = 0`, `b = 1`). -/
theorem fig3_mcsSetWeightAfter_c_ab :
    mcsSetWeightAfter fig3Graph fig3Alpha 2 ({0, 1} : Set (Fin 5)) = 2 := by
  apply le_antisymm
  · rw [mcsSetWeightAfter_le_iff]
    rintro v (rfl | rfl) _
    · rw [fig3_mcsWeightAfter_c_a]; decide
    · exact fig3_mcsWeightAfter_c_b.le
  · rw [← fig3_mcsWeightAfter_c_b]
    exact le_mcsSetWeightAfter (by simp) (by decide)

end Fig3Example

end Papers.arxiv_2602_19189
