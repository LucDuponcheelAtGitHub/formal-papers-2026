module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason P. Smith, Celia Hacker, Jānis
   Lazovskis, Florian Unger, Keith M. Smith, Daniela Egas Santander, "Higher-order rich clubs
   and configuration models on general directed hypergraphs", arXiv:2609.01624 (v2),
   https://arxiv.org/abs/2609.01624v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2609_01624.TOHypergraph

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Densities of Totally Ordered Hypergraphs and Graphs

This module formalizes edge-count normalizations, subedge counts, hypergraph and graph density
metrics, the ordered Lubell–Yamamoto–Meshalkin (LYM) inequality for reduced TO-hypergraphs,
and density bounds for simple, reduced, and regular TO-hypergraphs.

## Main declarations

- `Papers.arxiv_2609_01624.maxKEdgesCard`, `Papers.arxiv_2609_01624.maxKEdges`,
  `Papers.arxiv_2609_01624.subedgeCount`: maximum possible `k`-edge counts `P^k(V)` and
  subedge counts `β^k = 2^k - k - 1`, with `card_kEdges_le_maxKEdges` and
  `card_kEdges_eq_maxKEdges_iff`.
- `Papers.arxiv_2609_01624.iDensity`, `Papers.arxiv_2609_01624.combinedDensity`,
  `Papers.arxiv_2609_01624.reducedKDensity`, `Papers.arxiv_2609_01624.simpleKDensity`:
  tiered and combined density metrics `δ^I(H)`, `δ(H)`, `δ_r^k(H)`, and `δ_s^k(H)`.
- `Papers.arxiv_2609_01624.simpleGraphDensity`, `Papers.arxiv_2609_01624.digraphDensity`:
  graph and digraph edge densities and bridges with `TOHypergraph.ofSimpleGraph` and
  `TOHypergraph.ofDigraph` at `k = 2`.
- `Papers.arxiv_2609_01624.ordered_lym_inequality`,
  `Papers.arxiv_2609_01624.simpleKDensity_mem_Icc_of_isSimple`,
  `Papers.arxiv_2609_01624.reducedKDensity_mem_Icc_of_isReduced`,
  `Papers.arxiv_2609_01624.reducedKDensity_eq_one_iff_of_isReduced`,
  `Papers.arxiv_2609_01624.reducedKDensity_le_of_isReduced_isKRegular`,
  `Papers.arxiv_2609_01624.reducedKDensity_literal_bound_counterexample`: ordered LYM
  inequality, unit-interval bounds, equality characterizations, sharp regular reduced bound,
  and counterexample to the literal numerator/denominator typo in Proposition 4.5.

## Source correspondence

- `arXiv:2609.01624v2`, Section 3.1 (`preliminaries.tex`):
  `simpleGraphDensity`, `digraphDensity`, and `k = 2` TO-hypergraph density bridges.
- `arXiv:2609.01624v2`, Section 4.2 (`to_richclub.tex`): `maxKEdgesCard`, `maxKEdges`,
  `subedgeCount`, `iDensity`,
  `combinedDensity`, `reducedKDensity`, and `simpleKDensity`.
- `arXiv:2609.01624v2`, Section 4.2 (`to_richclub.tex`):
  `simpleKDensity_mem_Icc_of_isSimple`, `simpleKDensity_eq_one_iff_of_isSimple`,
  `ordered_lym_inequality`, `reducedKDensity_mem_Icc_of_isReduced`,
  `reducedKDensity_eq_one_iff_of_isReduced`, `reducedKDensity_le_of_isReduced_isKRegular`, and
  `reducedKDensity_literal_bound_counterexample`.

## Formalization Notes

1. In Section 4.2 (`to_richclub.tex`), Proposition 4.5 states that for a reduced `i`-regular
   TO-hypergraph `H` (`2 ≤ i ≤ k`),
   `δ_r^k(H) ≤ ((2^i - 2 - 1) / (2^k - 2 - 1)) * ((n - k)! / (n - i)!) ≤ 1`,
   writing `- 2 - 1` instead of `- i - 1` and `- k - 1` from `β^m = 2^m - m - 1`. On `V = Fin 3`
   with `i = 2`, `k = 3`, and the complete `2`-regular simple TO-hypergraph (`6` directed
   `2`-edges and `0` `3`-edges), `δ_r^3(H) = 1 / 4` whereas the literal expression gives
   `1 / 5` (`reducedKDensity_literal_bound_counterexample`). Replacing `2^m - 2 - 1` with
   `2^m - m - 1` restores the sharp bound (`reducedKDensity_le_of_isReduced_isKRegular`).
2. In Section 4.2 (`to_richclub.tex`), the remark after Definition 4.4 states that if `H` is
   `k`-regular, both `δ_r^k(H)` and `δ_s^k(H)` reduce to `|E^k| / P^k(V)`. While this holds for
   `δ_r^k(H)` (and for `δ_s^2(H)`), for `k ≥ 3` and `E^k ≠ 0` the denominator of `δ_s^k(H)`
   retains the positive lower-tier terms `∑_{i=2}^{k-1} β^i P^i(V)`, so `δ_s^k(H)` reduces to
   `(β^k |E^k|) / (∑_{i=2}^k β^i P^i(V))` (`simpleKDensity_eq_of_isKRegular`) rather than
   `|E^k| / P^k(V)` (`exists_isKRegular_simpleKDensity_ne`).
-/

@[expose] public section

namespace Papers.arxiv_2609_01624

open scoped BigOperators

/-! ### Combinatorial edge-count bounds and subedge counts -/

section CombinatorialCounts

/-- Maximum possible number of distinct `k`-edges on `n` vertices: `k! * n.choose k` when
`k ≤ n`, and `n!` when `n < k`. -/
def maxKEdgesCard (n k : ℕ) : ℕ :=
  if k ≤ n then k.factorial * n.choose k else n.factorial

/-- Definitional unfolding of `maxKEdgesCard`. -/
lemma maxKEdgesCard_def (n k : ℕ) :
    maxKEdgesCard n k = if k ≤ n then k.factorial * n.choose k else n.factorial := rfl

@[simp]
lemma maxKEdgesCard_of_le {n k : ℕ} (hk : k ≤ n) :
    maxKEdgesCard n k = k.factorial * n.choose k := ite_eq_left hk

@[simp]
lemma maxKEdgesCard_of_lt {n k : ℕ} (hk : n < k) :
    maxKEdgesCard n k = n.factorial := ite_eq_right (Nat.not_le_of_gt hk)

/-- For `k ≤ n`, `maxKEdgesCard n k` equals the descending factorial `n.descFactorial k`. -/
lemma maxKEdgesCard_eq_descFactorial {n k : ℕ} (hk : k ≤ n) :
    maxKEdgesCard n k = n.descFactorial k := by
  rw [maxKEdgesCard_of_le hk, Nat.descFactorial_eq_factorial_mul_choose]

lemma descFactorial_le_maxKEdgesCard (n k : ℕ) :
    n.descFactorial k ≤ maxKEdgesCard n k := by
  by_cases hk : k ≤ n
  · rw [maxKEdgesCard_eq_descFactorial hk]
  · rw [maxKEdgesCard_of_lt (Nat.lt_of_not_ge hk), Nat.descFactorial_of_lt (Nat.lt_of_not_ge hk)]
    exact Nat.zero_le _

/-- `maxKEdgesCard n k` is strictly positive for all `n` and `k`. -/
lemma maxKEdgesCard_pos (n k : ℕ) : 0 < maxKEdgesCard n k := by
  by_cases hk : k ≤ n
  · rw [maxKEdgesCard_of_le hk]; exact Nat.mul_pos (Nat.factorial_pos k) (Nat.choose_pos hk)
  · rw [maxKEdgesCard_of_lt (Nat.lt_of_not_ge hk)]; exact Nat.factorial_pos n

lemma maxKEdgesCard_mul_factorial_sub {n k : ℕ} (hk : k ≤ n) :
    maxKEdgesCard n k * (n - k).factorial = n.factorial := by
  rw [maxKEdgesCard_of_le hk, mul_comm k.factorial]
  exact Nat.choose_mul_factorial_mul_factorial hk

/-- Maximum possible number of distinct `k`-edges on a finite vertex set `verts`. -/
def maxKEdges (V : Type*) (verts : Finset V) (k : ℕ) : ℕ :=
  maxKEdgesCard verts.card k

/-- Definitional unfolding of `maxKEdges`. -/
lemma maxKEdges_def (V : Type*) (verts : Finset V) (k : ℕ) :
    maxKEdges V verts k = maxKEdgesCard verts.card k := rfl

lemma maxKEdges_pos (V : Type*) (verts : Finset V) (k : ℕ) : 0 < maxKEdges V verts k :=
  maxKEdgesCard_pos verts.card k

lemma maxKEdges_eq_descFactorial {V : Type*} (verts : Finset V) {k : ℕ}
    (hk : k ≤ verts.card) : maxKEdges V verts k = verts.card.descFactorial k :=
  maxKEdgesCard_eq_descFactorial hk

lemma maxKEdges_two {V : Type*} (verts : Finset V) (hv : 2 ≤ verts.card) :
    maxKEdges V verts 2 = 2 * verts.card.choose 2 := by
  rw [maxKEdges_def, maxKEdgesCard_of_le hv]; rfl

private def embedToList {V : Type*} (verts : Finset V) (k : ℕ) (f : Fin k ↪ verts) : List V :=
  ((TOHypergraph.listNodupEquivEmbedding V k).symm
    (f.trans (Function.Embedding.subtype (· ∈ verts)))).1

private lemma embedToList_injective {V : Type*} (verts : Finset V) (k : ℕ) :
    Function.Injective (embedToList verts k) := by
  intro f₁ f₂ h
  have h2 := (TOHypergraph.listNodupEquivEmbedding V k).symm.injective (Subtype.ext h)
  ext i; exact DFunLike.congr_fun h2 i

private lemma mem_image_embedToList_iff {V : Type*} [DecidableEq V]
    (verts : Finset V) (k : ℕ) (e : List V) :
    e ∈ (Finset.univ : Finset (Fin k ↪ verts)).image (embedToList verts k) ↔
      e.Nodup ∧ e.length = k ∧ ∀ v ∈ e, v ∈ verts := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨f, _, rfl⟩
    refine ⟨((TOHypergraph.listNodupEquivEmbedding V k).symm
        (f.trans (Function.Embedding.subtype (· ∈ verts)))).2.1,
      ((TOHypergraph.listNodupEquivEmbedding V k).symm
        (f.trans (Function.Embedding.subtype (· ∈ verts)))).2.2, fun v hv ↦ ?_⟩
    change v ∈ List.ofFn (f.trans (Function.Embedding.subtype (· ∈ verts))) at hv
    rw [List.mem_ofFn] at hv; rcases hv with ⟨i, rfl⟩; exact (f i).2
  · rintro ⟨hnod, hlen, hsub⟩
    let f : Fin k ↪ verts :=
      { toFun := fun i ↦ ⟨e[i.1]'(by omega), hsub _ (List.getElem_mem _)⟩
        inj' := fun i j hij ↦ by
          ext; exact (List.Nodup.getElem_inj_iff hnod).mp (Subtype.ext_iff.mp hij) }
    refine ⟨f, Finset.mem_univ f, ?_⟩
    have htrans :
        f.trans (Function.Embedding.subtype (· ∈ verts)) =
          TOHypergraph.listNodupEquivEmbedding V k ⟨e, hnod, hlen⟩ := by ext i; rfl
    rw [embedToList, htrans, Equiv.symm_apply_apply]

private lemma toFinset_kEdges_subset_embedToList {V : Type*} [DecidableEq V]
    (H : TOHypergraph V) (k : ℕ) :
    (H.kEdges k).toFinset ⊆
      (Finset.univ : Finset (Fin k ↪ H.verts)).image (embedToList H.verts k) := by
  intro e he; rw [Multiset.mem_toFinset, TOHypergraph.mem_kEdges] at he
  rw [mem_image_embedToList_iff]
  exact ⟨H.nodup e he.1, he.2, H.subset_verts e he.1⟩

private lemma card_image_embedToList {V : Type*} [DecidableEq V] (verts : Finset V) (k : ℕ) :
    ((Finset.univ : Finset (Fin k ↪ verts)).image (embedToList verts k)).card =
      verts.card.descFactorial k := by
  rw [Finset.card_image_of_injective _ (embedToList_injective verts k), Finset.card_univ,
    Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin]

/-- In any simple TO-hypergraph `H`, the number of `k`-edges is at most `maxKEdges V H.verts k`.
-/
theorem card_kEdges_le_maxKEdges {V : Type*} {H : TOHypergraph V} (hs : H.IsSimple)
    (k : ℕ) : (H.kEdges k).card ≤ maxKEdges V H.verts k := by
  classical
  have hnod : (H.kEdges k).Nodup := hs.filter _
  rw [← Multiset.toFinset_card_of_nodup hnod]
  exact (Finset.card_le_card (toFinset_kEdges_subset_embedToList H k)).trans
    ((card_image_embedToList H.verts k) ▸ descFactorial_le_maxKEdgesCard H.verts.card k)

/-- For `k ≤ H.verts.card`, a simple TO-hypergraph `H` attains `(H.kEdges k).card =
maxKEdges V H.verts k` if and only if `H` contains every duplicate-free `k`-tuple of vertices in
`H.verts` (both sides are false for `k < 2` since hyperedges of `H` have length at least `2`). -/
theorem card_kEdges_eq_maxKEdges_iff {V : Type*} {H : TOHypergraph V} (hs : H.IsSimple)
    {k : ℕ} (hkn : k ≤ H.verts.card) :
    (H.kEdges k).card = maxKEdges V H.verts k ↔
      ∀ e : List V, e.Nodup → e.length = k → (∀ v ∈ e, v ∈ H.verts) → e ∈ H.edges := by
  classical
  have hnod : (H.kEdges k).Nodup := hs.filter _
  rw [← Multiset.toFinset_card_of_nodup hnod]
  let allK : Finset (List V) :=
    (Finset.univ : Finset (Fin k ↪ H.verts)).image (embedToList H.verts k)
  have hsub := toFinset_kEdges_subset_embedToList H k
  have hcard : allK.card = maxKEdges V H.verts k :=
    (card_image_embedToList H.verts k).trans (maxKEdges_eq_descFactorial H.verts hkn).symm
  rw [← hcard]
  constructor
  · intro heq e hnod_e hlen_e hsub_e
    have hset : (H.kEdges k).toFinset = allK :=
      Finset.eq_of_subset_of_card_le hsub (le_of_eq heq.symm)
    have hmem : e ∈ (H.kEdges k).toFinset := by
      rw [hset, mem_image_embedToList_iff]; exact ⟨hnod_e, hlen_e, hsub_e⟩
    exact (TOHypergraph.mem_kEdges.mp (Multiset.mem_toFinset.mp hmem)).1
  · intro hall
    have hsup : allK ⊆ (H.kEdges k).toFinset := by
      intro e he; rw [mem_image_embedToList_iff] at he
      rw [Multiset.mem_toFinset, TOHypergraph.mem_kEdges]
      exact ⟨hall e he.1 he.2.1 he.2.2, he.2.1⟩
    rw [Finset.Subset.antisymm hsub hsup]

/-- Number of non-trivial ordered subedges of a `k`-edge: `β^k = 2^k - k - 1`. -/
def subedgeCount (k : ℕ) : ℕ := 2 ^ k - k - 1

/-- Definitional unfolding of `subedgeCount`. -/
lemma subedgeCount_def (k : ℕ) : subedgeCount k = 2 ^ k - k - 1 := rfl

@[simp] lemma subedgeCount_zero : subedgeCount 0 = 0 := rfl
@[simp] lemma subedgeCount_one : subedgeCount 1 = 0 := rfl
@[simp] lemma subedgeCount_two : subedgeCount 2 = 1 := rfl
@[simp] lemma subedgeCount_three : subedgeCount 3 = 4 := rfl

/-- Combinatorial identity `subedgeCount k = ∑ j ∈ Finset.Icc 2 k, k.choose j`. -/
theorem subedgeCount_eq_sum_choose (k : ℕ) :
    subedgeCount k = ∑ j ∈ Finset.Icc 2 k, k.choose j := by
  rw [subedgeCount_def]
  rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk2
  · obtain rfl : k = 0 := by omega
    simp
  · simp
  · have hrange : Finset.range (k + 1) = insert 0 (insert 1 (Finset.Icc 2 k)) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    have h0 : (0 : ℕ) ∉ insert 1 (Finset.Icc 2 k) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have h1 : (1 : ℕ) ∉ Finset.Icc 2 k := by simp only [Finset.mem_Icc]; omega
    have hsum := Nat.sum_range_choose k
    rw [hrange, Finset.sum_insert h0, Finset.sum_insert h1, Nat.choose_zero_right,
      Nat.choose_one_right] at hsum
    omega

/-- For `2 ≤ k`, `subedgeCount k` is strictly positive. -/
lemma subedgeCount_pos {k : ℕ} (hk : 2 ≤ k) : 0 < subedgeCount k := by
  rw [subedgeCount_eq_sum_choose]
  exact lt_of_lt_of_le (Nat.choose_pos hk)
    (Finset.single_le_sum (f := fun j ↦ k.choose j) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_Icc.mpr ⟨le_rfl, hk⟩))

/-- `subedgeCount` is monotone on `ℕ`. -/
theorem subedgeCount_mono : Monotone subedgeCount := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rw [subedgeCount_def, subedgeCount_def]
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
  omega

/-- On `{k | 1 ≤ k}`, `subedgeCount` is strictly monotone. -/
lemma subedgeCount_lt_subedgeCount {i k : ℕ} (hi : 1 ≤ i) (hik : i < k) :
    subedgeCount i < subedgeCount k := by
  have hstep : subedgeCount i < subedgeCount (i + 1) := by
    rw [subedgeCount_def, subedgeCount_def]
    have hlt : i < 2 ^ i := Nat.lt_two_pow_self
    have h2 : 2 ^ (i + 1) = 2 ^ i + 2 ^ i := by ring
    omega
  exact lt_of_lt_of_le hstep (subedgeCount_mono hik)

end CombinatorialCounts

/-! ### Tiered and combined hypergraph densities -/

section HypergraphDensities

variable {V : Type*}

/-- The *`I`-density* `δ^I(H)` of a TO-hypergraph `H` for a finite set of edge sizes `I`. -/
noncomputable def iDensity (H : TOHypergraph V) (I : Finset ℕ) : ℝ :=
  (∑ i ∈ I, ((H.kEdges i).card : ℝ)) / (∑ i ∈ I, (maxKEdges V H.verts i : ℝ))

/-- Definitional unfolding of `iDensity`. -/
lemma iDensity_def (H : TOHypergraph V) (I : Finset ℕ) :
    iDensity H I =
      (∑ i ∈ I, ((H.kEdges i).card : ℝ)) / (∑ i ∈ I, (maxKEdges V H.verts i : ℝ)) := rfl

/-- The *combined density* `δ(H)` of a TO-hypergraph `H`, equal to `δ^I(H)` for
`I = Finset.Icc 2 H.smax`. -/
noncomputable def combinedDensity (H : TOHypergraph V) : ℝ :=
  iDensity H (Finset.Icc 2 H.smax)

/-- Definitional unfolding of `combinedDensity`. -/
lemma combinedDensity_def (H : TOHypergraph V) :
    combinedDensity H = iDensity H (Finset.Icc 2 H.smax) := rfl

/-- The *reduced `k`-density* `δ_r^k(H)` of a TO-hypergraph `H`. -/
noncomputable def reducedKDensity (H : TOHypergraph V) (k : ℕ) : ℝ :=
  (∑ i ∈ Finset.Icc 2 k, (subedgeCount i : ℝ) * ((H.kEdges i).card : ℝ)) /
    ((subedgeCount k : ℝ) * (maxKEdges V H.verts k : ℝ))

/-- Definitional unfolding of `reducedKDensity`. -/
lemma reducedKDensity_def (H : TOHypergraph V) (k : ℕ) :
    reducedKDensity H k =
      (∑ i ∈ Finset.Icc 2 k, (subedgeCount i : ℝ) * ((H.kEdges i).card : ℝ)) /
        ((subedgeCount k : ℝ) * (maxKEdges V H.verts k : ℝ)) := rfl

/-- The *simple `k`-density* `δ_s^k(H)` of a TO-hypergraph `H`. -/
noncomputable def simpleKDensity (H : TOHypergraph V) (k : ℕ) : ℝ :=
  (∑ i ∈ Finset.Icc 2 k, (subedgeCount i : ℝ) * ((H.kEdges i).card : ℝ)) /
    (∑ i ∈ Finset.Icc 2 k, (subedgeCount i : ℝ) * (maxKEdges V H.verts i : ℝ))

/-- Definitional unfolding of `simpleKDensity`. -/
lemma simpleKDensity_def (H : TOHypergraph V) (k : ℕ) :
    simpleKDensity H k =
      (∑ i ∈ Finset.Icc 2 k, (subedgeCount i : ℝ) * ((H.kEdges i).card : ℝ)) /
        (∑ i ∈ Finset.Icc 2 k, (subedgeCount i : ℝ) * (maxKEdges V H.verts i : ℝ)) := rfl

/-- `iDensity H I` is always non-negative. -/
theorem iDensity_nonneg (H : TOHypergraph V) (I : Finset ℕ) : 0 ≤ iDensity H I :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)

/-- For a simple TO-hypergraph `H`, `iDensity H I ≤ 1` for every finite set `I`. -/
theorem iDensity_le_one_of_isSimple {H : TOHypergraph V} (hs : H.IsSimple) (I : Finset ℕ) :
    iDensity H I ≤ 1 := by
  rw [iDensity_def]
  refine div_le_one_of_le₀ ?_ (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
  exact Finset.sum_le_sum fun i _ ↦ Nat.cast_le.mpr (card_kEdges_le_maxKEdges hs i)

/-- `combinedDensity H` is always non-negative. -/
theorem combinedDensity_nonneg (H : TOHypergraph V) : 0 ≤ combinedDensity H :=
  iDensity_nonneg H (Finset.Icc 2 H.smax)

/-- For a simple TO-hypergraph `H`, `combinedDensity H ≤ 1`. -/
theorem combinedDensity_le_one_of_isSimple {H : TOHypergraph V} (hs : H.IsSimple) :
    combinedDensity H ≤ 1 :=
  iDensity_le_one_of_isSimple hs (Finset.Icc 2 H.smax)

/-- Witness of a non-simple TO-hypergraph whose `I`-density strictly exceeds `1`. -/
theorem exists_not_isSimple_iDensity_gt_one :
    ∃ (H : TOHypergraph (Fin 2)) (I : Finset ℕ), ¬ H.IsSimple ∧ 1 < iDensity H I := by
  let e : List (Fin 2) := [0, 1]
  let H : TOHypergraph (Fin 2) :=
    { verts := Finset.univ
      edges := Multiset.replicate 3 e
      nodup := fun x hx ↦ by rw [(Multiset.mem_replicate.mp hx).2]; decide
      two_le_length := fun x hx ↦ by rw [(Multiset.mem_replicate.mp hx).2]; decide
      subset_verts := fun _ _ v _ ↦ Finset.mem_univ v }
  refine ⟨H, {2}, ?_, ?_⟩
  · rw [TOHypergraph.isSimple_def, Multiset.nodup_iff_count_le_one]
    intro h; have hle : (Multiset.replicate 3 e).count e ≤ 1 := h e
    rw [Multiset.count_replicate_self] at hle; omega
  · rw [iDensity_def, Finset.sum_singleton, Finset.sum_singleton]
    have hk2 : (H.kEdges 2).card = 3 := by
      have hf : H.kEdges 2 = Multiset.replicate 3 e := by
        rw [TOHypergraph.kEdges_def, Multiset.filter_eq_self]
        intro x hx; rw [(Multiset.mem_replicate.mp hx).2]; rfl
      rw [hf, Multiset.card_replicate]
    have hmax : maxKEdges (Fin 2) H.verts 2 = 2 := by
      rw [maxKEdges_def, Finset.card_fin 2, maxKEdgesCard_of_le le_rfl]; decide
    rw [hk2, hmax]; norm_num

/-- `reducedKDensity H k` is always non-negative. -/
theorem reducedKDensity_nonneg (H : TOHypergraph V) (k : ℕ) : 0 ≤ reducedKDensity H k :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- `simpleKDensity H k` is always non-negative. -/
theorem simpleKDensity_nonneg (H : TOHypergraph V) (k : ℕ) : 0 ≤ simpleKDensity H k :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

private lemma kEdges_eq_zero_of_isKRegular_ne {H : TOHypergraph V} {k i : ℕ}
    (hreg : H.IsKRegular k) (hik : i ≠ k) : H.kEdges i = 0 := by
  rw [Multiset.eq_zero_iff_forall_notMem]
  intro e he; rw [TOHypergraph.mem_kEdges] at he
  exact hik (he.2.symm.trans (hreg e he.1))

private lemma sum_subedgeCount_mul_card_kEdges_of_isKRegular {H : TOHypergraph V}
    {i k : ℕ} (hreg : H.IsKRegular i) (hi2 : 2 ≤ i) (hik : i ≤ k) :
    (∑ j ∈ Finset.Icc 2 k, (subedgeCount j : ℝ) * ((H.kEdges j).card : ℝ)) =
      (subedgeCount i : ℝ) * ((H.kEdges i).card : ℝ) := by
  refine Finset.sum_eq_single i ?_ ?_
  · intro j _ hji
    rw [kEdges_eq_zero_of_isKRegular_ne hreg hji, Multiset.card_zero, Nat.cast_zero, mul_zero]
  · intro hi_not; exact False.elim (hi_not (Finset.mem_Icc.mpr ⟨hi2, hik⟩))

/-- If `H` is `k`-regular, its reduced `k`-density equals `|(H.kEdges k)| / maxKEdges V H.verts k`.
-/
theorem reducedKDensity_eq_of_isKRegular {H : TOHypergraph V} {k : ℕ} (hreg : H.IsKRegular k) :
    reducedKDensity H k = ((H.kEdges k).card : ℝ) / (maxKEdges V H.verts k : ℝ) := by
  rw [reducedKDensity_def]
  by_cases hk2 : 2 ≤ k
  · rw [sum_subedgeCount_mul_card_kEdges_of_isKRegular hreg hk2 le_rfl]
    exact mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (subedgeCount_pos hk2)))
  · have hIcc : Finset.Icc 2 k = ∅ := Finset.Icc_eq_empty (by omega)
    have hzero : (H.kEdges k).card = 0 := by
      rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk1
      · obtain rfl : k = 0 := by omega
        rw [H.kEdges_zero, Multiset.card_zero]
      · rw [H.kEdges_one, Multiset.card_zero]
      · omega
    simp [hIcc, hzero]

/-- If `H` is `k`-regular, the numerator of `simpleKDensity H k` collapses to its `k`-th term. -/
theorem simpleKDensity_eq_of_isKRegular {H : TOHypergraph V} {k : ℕ} (hreg : H.IsKRegular k) :
    simpleKDensity H k =
      ((subedgeCount k : ℝ) * ((H.kEdges k).card : ℝ)) /
        (∑ i ∈ Finset.Icc 2 k, (subedgeCount i : ℝ) * (maxKEdges V H.verts i : ℝ)) := by
  rw [simpleKDensity_def]
  by_cases hk2 : 2 ≤ k
  · rw [sum_subedgeCount_mul_card_kEdges_of_isKRegular hreg hk2 le_rfl]
  · have hIcc : Finset.Icc 2 k = ∅ := Finset.Icc_eq_empty (by omega)
    simp [hIcc]

/-- At `k = 2`, the simple `2`-density of a `2`-regular TO-hypergraph equals
`|(H.kEdges 2)| / maxKEdges V H.verts 2`. -/
theorem simpleKDensity_two_eq_of_isKRegular {H : TOHypergraph V} (hreg : H.IsKRegular 2) :
    simpleKDensity H 2 = ((H.kEdges 2).card : ℝ) / (maxKEdges V H.verts 2 : ℝ) := by
  rw [simpleKDensity_eq_of_isKRegular hreg]
  have hIcc : Finset.Icc 2 2 = {2} := by decide
  rw [hIcc, Finset.sum_singleton, subedgeCount_two, Nat.cast_one, one_mul, one_mul]

/-- Witness of a `3`-regular simple TO-hypergraph whose simple `3`-density differs from
`|(H.kEdges 3)| / maxKEdges V H.verts 3` (since lower-tier denominators remain in `δ_s^3`). -/
theorem exists_isKRegular_simpleKDensity_ne :
    ∃ H : TOHypergraph (Fin 3), H.IsSimple ∧ H.IsKRegular 3 ∧
      simpleKDensity H 3 ≠ ((H.kEdges 3).card : ℝ) / (maxKEdges (Fin 3) H.verts 3 : ℝ) := by
  let e : List (Fin 3) := [0, 1, 2]
  let H : TOHypergraph (Fin 3) :=
    { verts := Finset.univ, edges := {e}
      nodup := fun x hx ↦ by rw [Multiset.mem_singleton.mp hx]; decide
      two_le_length := fun x hx ↦ by rw [Multiset.mem_singleton.mp hx]; decide
      subset_verts := fun _ _ v _ ↦ Finset.mem_univ v }
  have hreg : H.IsKRegular 3 := fun x hx ↦ by rw [Multiset.mem_singleton.mp hx]; rfl
  refine ⟨H, Multiset.nodup_singleton e, hreg, ?_⟩
  have hk3 : (H.kEdges 3).card = 1 := by
    have hf : H.kEdges 3 = {e} := by
      rw [TOHypergraph.kEdges_def, Multiset.filter_eq_self]
      intro x hx; rw [Multiset.mem_singleton.mp hx]; rfl
    rw [hf, Multiset.card_singleton]
  have hmax2 : maxKEdges (Fin 3) H.verts 2 = 6 := by
    rw [maxKEdges_def, Finset.card_fin 3, maxKEdgesCard_of_le (by omega)]; decide
  have hmax3 : maxKEdges (Fin 3) H.verts 3 = 6 := by
    rw [maxKEdges_def, Finset.card_fin 3, maxKEdgesCard_of_le le_rfl]; decide
  rw [simpleKDensity_eq_of_isKRegular hreg]
  have hIcc : Finset.Icc 2 3 = {2, 3} := by decide
  rw [hIcc, Finset.sum_pair (by decide), subedgeCount_two, subedgeCount_three, hk3, hmax2, hmax3]
  norm_num

end HypergraphDensities

/-! ### Graph and digraph densities and `k = 2` TO-hypergraph bridges -/

section GraphDensities

/-- Edge density of a finite simple graph `G`: `|E(G)| / choose(|V|, 2)`. -/
noncomputable def simpleGraphDensity (V : Type*) [Fintype V] (G : SimpleGraph V) : ℝ := by
  classical exact (G.edgeFinset.card : ℝ) / ((Fintype.card V).choose 2 : ℝ)

/-- Definitional unfolding of `simpleGraphDensity` given `[DecidableRel G.Adj]`. -/
lemma simpleGraphDensity_def (V : Type*) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    simpleGraphDensity V G = (G.edgeFinset.card : ℝ) / ((Fintype.card V).choose 2 : ℝ) := by
  classical
  obtain rfl := Subsingleton.elim (Classical.decRel G.Adj) ‹DecidableRel G.Adj›
  rfl

/-- Arc density of a finite directed graph `D`: `|E(D)| / (2 * choose(|V|, 2))`. -/
noncomputable def digraphDensity (V : Type*) [Fintype V] (D : Digraph V) : ℝ :=
  (D.arcCount : ℝ) / (2 * ((Fintype.card V).choose 2 : ℝ))

/-- Definitional unfolding of `digraphDensity`. -/
lemma digraphDensity_def (V : Type*) [Fintype V] (D : Digraph V) :
    digraphDensity V D = (D.arcCount : ℝ) / (2 * ((Fintype.card V).choose 2 : ℝ)) := rfl

lemma simpleGraphDensity_nonneg (V : Type*) [Fintype V] (G : SimpleGraph V) :
    0 ≤ simpleGraphDensity V G := by
  classical
  rw [simpleGraphDensity_def]
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

lemma digraphDensity_nonneg (V : Type*) [Fintype V] (D : Digraph V) :
    0 ≤ digraphDensity V D :=
  div_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (Nat.cast_nonneg _))

/-- For any loopless digraph `D`, the number of `2`-edges of `TOHypergraph.ofDigraph Finset.univ D`
equals `D.arcCount`. -/
theorem card_kEdges_two_ofDigraph {V : Type*} [Fintype V] (D : Digraph V)
    (hloop : D.IsLoopless) :
    ((TOHypergraph.ofDigraph Finset.univ D).kEdges 2).card = D.arcCount := by
  classical
  have hk2 : (TOHypergraph.ofDigraph Finset.univ D).kEdges 2 =
      (TOHypergraph.ofDigraph Finset.univ D).edges := by
    rw [TOHypergraph.kEdges_def, Multiset.filter_eq_self]
    exact TOHypergraph.isKRegular_ofDigraph Finset.univ D
  rw [hk2]
  change ((Finset.univ.offDiag.filter fun p : V × V ↦ D.Adj p.1 p.2).val.map
    fun p ↦ [p.1, p.2]).card = D.arcCount
  rw [Multiset.card_map, ← Finset.card_def, Digraph.arcCount_eq_card_filter]
  congr 1; ext ⟨u, v⟩
  simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_offDiag, true_and,
    and_iff_right_iff_imp]
  exact hloop.ne_of_adj

/-- The number of `2`-edges of `TOHypergraph.ofSimpleGraph Finset.univ G` equals
`2 * G.edgeFinset.card`. -/
theorem card_kEdges_two_ofSimpleGraph {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ((TOHypergraph.ofSimpleGraph Finset.univ G).kEdges 2).card = 2 * G.edgeFinset.card := by
  classical
  change ((TOHypergraph.ofDigraph Finset.univ G.toDigraph).kEdges 2).card =
    2 * G.edgeFinset.card
  rw [card_kEdges_two_ofDigraph G.toDigraph G.isLoopless_toDigraph,
    ← Digraph.sum_outDegree_eq_arcCount]
  have hdeg : ∀ v : V, G.toDigraph.outDegree v = G.degree v := by
    intro v; rw [Digraph.outDegree_eq_card_filter, ← G.card_neighborFinset_eq_degree]
    congr 1; ext w; simp [SimpleGraph.mem_neighborFinset]
  simp_rw [hdeg]; exact G.sum_degrees_eq_twice_card_edges

/-- When `2 ≤ Fintype.card V`, the reduced `2`-density of `TOHypergraph.ofDigraph Finset.univ D`
for a loopless digraph `D` recovers `digraphDensity V D`. -/
theorem reducedKDensity_two_ofDigraph {V : Type*} [Fintype V] (D : Digraph V)
    (hloop : D.IsLoopless) (hcard : 2 ≤ Fintype.card V) :
    reducedKDensity (TOHypergraph.ofDigraph Finset.univ D) 2 = digraphDensity V D := by
  rw [reducedKDensity_eq_of_isKRegular (TOHypergraph.isKRegular_ofDigraph Finset.univ D),
    card_kEdges_two_ofDigraph D hloop, TOHypergraph.ofDigraph_verts,
    maxKEdges_two Finset.univ (by simpa using hcard), Finset.card_univ, digraphDensity_def]
  push_cast; rfl

/-- When `2 ≤ Fintype.card V`, the reduced `2`-density of `TOHypergraph.ofSimpleGraph Finset.univ
G` recovers `simpleGraphDensity V G`. -/
theorem reducedKDensity_two_ofSimpleGraph {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hcard : 2 ≤ Fintype.card V) :
    reducedKDensity (TOHypergraph.ofSimpleGraph Finset.univ G) 2 = simpleGraphDensity V G := by
  classical
  rw [reducedKDensity_eq_of_isKRegular (TOHypergraph.isKRegular_ofSimpleGraph Finset.univ G),
    card_kEdges_two_ofSimpleGraph]
  change ((2 * G.edgeFinset.card : ℕ) : ℝ) /
      (maxKEdges V (TOHypergraph.ofDigraph Finset.univ G.toDigraph).verts 2 : ℝ) =
    simpleGraphDensity V G
  rw [TOHypergraph.ofDigraph_verts, maxKEdges_two Finset.univ (by simpa using hcard),
    Finset.card_univ, simpleGraphDensity_def]
  push_cast; exact mul_div_mul_left _ _ two_ne_zero

end GraphDensities

/-! ### Density bounds, ordered LYM inequality, and regular reduced bounds -/

section DensityBounds

variable {V : Type*}

/-- For any simple TO-hypergraph `H` and `2 ≤ k`, `simpleKDensity H k` lies in `[0, 1]` with a
strictly positive normalizing denominator. -/
theorem simpleKDensity_mem_Icc_of_isSimple {H : TOHypergraph V} (hs : H.IsSimple)
    {k : ℕ} (hk : 2 ≤ k) : 0 ≤ simpleKDensity H k ∧ simpleKDensity H k ≤ 1 := by
  refine ⟨simpleKDensity_nonneg H k, ?_⟩
  rw [simpleKDensity_def]
  have hden_pos :
      0 < ∑ i ∈ Finset.Icc 2 k, (subedgeCount i : ℝ) * (maxKEdges V H.verts i : ℝ) :=
    Finset.sum_pos (fun i hi ↦ mul_pos (Nat.cast_pos.mpr (subedgeCount_pos
      (Finset.mem_Icc.mp hi).1)) (Nat.cast_pos.mpr (maxKEdges_pos V H.verts i)))
      ⟨k, Finset.mem_Icc.mpr ⟨hk, le_rfl⟩⟩
  exact (div_le_one hden_pos).mpr (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (card_kEdges_le_maxKEdges hs i)) (Nat.cast_nonneg _))

/-- For a simple TO-hypergraph `H` and `2 ≤ k`, `simpleKDensity H k = 1` if and only if
`(H.kEdges i).card = maxKEdges V H.verts i` for every `i ∈ Finset.Icc 2 k`. -/
theorem simpleKDensity_eq_one_iff_of_isSimple {H : TOHypergraph V} (hs : H.IsSimple)
    {k : ℕ} (hk2 : 2 ≤ k) :
    simpleKDensity H k = 1 ↔
      ∀ i ∈ Finset.Icc 2 k, (H.kEdges i).card = maxKEdges V H.verts i := by
  rw [simpleKDensity_def]
  have hden_pos :
      0 < ∑ i ∈ Finset.Icc 2 k, (subedgeCount i : ℝ) * (maxKEdges V H.verts i : ℝ) :=
    Finset.sum_pos (fun i hi ↦ mul_pos (Nat.cast_pos.mpr (subedgeCount_pos
      (Finset.mem_Icc.mp hi).1)) (Nat.cast_pos.mpr (maxKEdges_pos V H.verts i)))
      ⟨k, Finset.mem_Icc.mpr ⟨hk2, le_rfl⟩⟩
  rw [div_eq_one_iff_eq (ne_of_gt hden_pos), Finset.sum_eq_sum_iff_of_le fun i _ ↦
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_kEdges_le_maxKEdges hs i))
      (Nat.cast_nonneg _)]
  constructor
  · intro h i hi
    have hsub_ne : (subedgeCount i : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (subedgeCount_pos (Finset.mem_Icc.mp hi).1))
    exact Nat.cast_injective (mul_left_cancel₀ hsub_ne (h i hi))
  · intro h i hi; rw [h i hi]

/-- **Ordered LYM inequality**: for any reduced TO-hypergraph `H` and `k ≤ H.verts.card`,
`∑ i ∈ Finset.Icc 2 k, |(H.kEdges i)| / maxKEdges V H.verts i ≤ 1`. -/
theorem ordered_lym_inequality {H : TOHypergraph V} (hred : H.IsReduced)
    {k : ℕ} (hkn : k ≤ H.verts.card) :
    ∑ i ∈ Finset.Icc 2 k, ((H.kEdges i).card : ℝ) / (maxKEdges V H.verts i : ℝ) ≤ 1 := by
  classical
  let ExtType :=
    Σ i : Finset.Icc 2 k, Σ e : (H.kEdges i.1).toFinset, (Fin (k - i.1) ↪ ↥(H.verts \ e.1.toFinset))
  let extList : ExtType → List V := fun ⟨_, e, g⟩ ↦ e.1 ++ (List.ofFn g).map Subtype.val
  have hext_nodup : ∀ x : ExtType, (extList x).Nodup := by
    rintro ⟨i, e, g⟩
    have he_mem := TOHypergraph.mem_kEdges.mp (Multiset.mem_toFinset.mp e.2)
    refine List.nodup_append.mpr ⟨H.nodup e.1 he_mem.1,
      (List.nodup_ofFn.mpr g.injective).map Subtype.coe_injective, fun v hve w hwg hvw ↦ ?_⟩
    rw [List.mem_map] at hwg; rcases hwg with ⟨y, _, rfl⟩
    exact (Finset.mem_sdiff.mp y.2).2 (List.mem_toFinset.mpr (hvw ▸ hve))
  have hext_len : ∀ x : ExtType, (extList x).length = k := by
    rintro ⟨i, e, g⟩
    have he_mem := TOHypergraph.mem_kEdges.mp (Multiset.mem_toFinset.mp e.2)
    have hik : i.1 ≤ k := (Finset.mem_Icc.mp i.2).2
    simp only [extList, List.length_append, List.length_map, List.length_ofFn, he_mem.2]; omega
  have hext_sub : ∀ x : ExtType, ∀ v ∈ extList x, v ∈ H.verts := by
    rintro ⟨i, e, g⟩ v hv
    have he_mem := TOHypergraph.mem_kEdges.mp (Multiset.mem_toFinset.mp e.2)
    change v ∈ e.1 ++ (List.ofFn g).map Subtype.val at hv
    rw [List.mem_append] at hv
    rcases hv with hve | hvg
    · exact H.subset_verts e.1 he_mem.1 v hve
    · rw [List.mem_map] at hvg; rcases hvg with ⟨y, _, rfl⟩; exact (Finset.mem_sdiff.mp y.2).1
  let phi : ExtType → (Fin k ↪ H.verts) := fun x ↦
    { toFun := fun idx ↦ ⟨(extList x)[idx.1]'(by rw [hext_len x]; exact idx.2),
        hext_sub x _ (List.getElem_mem _)⟩
      inj' := fun idx₁ idx₂ h ↦ by
        ext; exact (List.Nodup.getElem_inj_iff (hext_nodup x)).mp (Subtype.ext_iff.mp h) }
  have hphi_inj : Function.Injective phi := by
    rintro ⟨i₁, e₁, g₁⟩ ⟨i₂, e₂, g₂⟩ hphi
    have he₁_mem := TOHypergraph.mem_kEdges.mp (Multiset.mem_toFinset.mp e₁.2)
    have he₂_mem := TOHypergraph.mem_kEdges.mp (Multiset.mem_toFinset.mp e₂.2)
    have hlist : extList ⟨i₁, e₁, g₁⟩ = extList ⟨i₂, e₂, g₂⟩ :=
      List.ext_getElem ((hext_len ⟨i₁, e₁, g₁⟩).trans (hext_len ⟨i₂, e₂, g₂⟩).symm)
        fun m hm₁ _ ↦ congrArg (fun f : Fin k ↪ H.verts ↦
          (f ⟨m, lt_of_lt_of_eq hm₁ (hext_len ⟨i₁, e₁, g₁⟩)⟩).1) hphi
    have hsub_of_le :
        ∀ {ia ib : Finset.Icc 2 k} {ea : (H.kEdges ia.1).toFinset} {eb : (H.kEdges ib.1).toFinset}
          {ga : Fin (k - ia.1) ↪ ↥(H.verts \ ea.1.toFinset)}
          {gb : Fin (k - ib.1) ↪ ↥(H.verts \ eb.1.toFinset)},
          ia.1 ≤ ib.1 → extList ⟨ia, ea, ga⟩ = extList ⟨ib, eb, gb⟩ → ea.1 = eb.1 := by
      intro ia ib ea eb ga gb hab hlab
      have ha_mem := TOHypergraph.mem_kEdges.mp (Multiset.mem_toFinset.mp ea.2)
      have hb_mem := TOHypergraph.mem_kEdges.mp (Multiset.mem_toFinset.mp eb.2)
      have hle : ia.1 ≤ eb.1.length := by rw [hb_mem.2]; exact hab
      have htake : ea.1 = eb.1.take ia.1 := by
        have h1 : (extList ⟨ia, ea, ga⟩).take ia.1 = ea.1 := by
          dsimp only [extList]; rw [List.take_left' ha_mem.2]
        have h2 : (extList ⟨ib, eb, gb⟩).take ia.1 = eb.1.take ia.1 := by
          dsimp only [extList]; rw [List.take_append_of_le_length hle]
        rw [← h1, hlab, h2]
      exact hred.2 ha_mem.1 hb_mem.1 (htake ▸ List.take_sublist ia.1 eb.1)
    have he_eq_val : e₁.1 = e₂.1 := by
      rcases le_total i₁.1 i₂.1 with hi | hi
      · exact hsub_of_le hi hlist
      · exact (hsub_of_le hi hlist.symm).symm
    have hi_eq : i₁ = i₂ := Subtype.ext (he₁_mem.2.symm.trans (he_eq_val ▸ he₂_mem.2))
    subst hi_eq
    have he_eq : e₁ = e₂ := Subtype.ext he_eq_val
    subst he_eq
    have hg_ofFn : List.ofFn g₁ = List.ofFn g₂ :=
      (List.map_injective_iff.mpr Subtype.coe_injective) (List.append_cancel_left hlist)
    have hg_eq : g₁ = g₂ := by
      ext idx
      exact Option.some.inj
        (by simpa using congrArg (fun l : List ↥(H.verts \ e₁.1.toFinset) ↦ l[idx.1]?) hg_ofFn)
    subst hg_eq; rfl
  have hcard_nat :
      ∑ i ∈ Finset.Icc 2 k, (H.kEdges i).card * (H.verts.card - i).descFactorial (k - i) ≤
        maxKEdges V H.verts k := by
    have hlhs :
        Fintype.card ExtType =
          ∑ i ∈ Finset.Icc 2 k, (H.kEdges i).card * (H.verts.card - i).descFactorial (k - i) := by
      rw [Fintype.card_sigma, ← Finset.sum_coe_sort (Finset.Icc 2 k)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hterm :
          ∀ e : (H.kEdges i).toFinset,
            Fintype.card (Fin (k - i) ↪ ↥(H.verts \ e.1.toFinset)) =
              (H.verts.card - i).descFactorial (k - i) := by
        intro e
        have he_mem := TOHypergraph.mem_kEdges.mp (Multiset.mem_toFinset.mp e.2)
        have hsub_e : e.1.toFinset ⊆ H.verts := fun v hv ↦
          H.subset_verts e.1 he_mem.1 v (List.mem_toFinset.mp hv)
        have hcard_e : e.1.toFinset.card = i :=
          (List.toFinset_card_of_nodup (H.nodup e.1 he_mem.1)).trans he_mem.2
        rw [Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin,
          Finset.card_sdiff_of_subset hsub_e, hcard_e]
      have hnod_i : (H.kEdges i).Nodup := hred.isSimple.filter _
      have hsum_e :
          (∑ e : (H.kEdges i).toFinset,
            Fintype.card (Fin (k - i) ↪ ↥(H.verts \ e.1.toFinset))) =
            ∑ _e : (H.kEdges i).toFinset, (H.verts.card - i).descFactorial (k - i) :=
        Finset.sum_congr rfl fun e _ ↦ hterm e
      rw [Fintype.card_sigma, hsum_e, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
        smul_eq_mul, Multiset.toFinset_card_of_nodup hnod_i]
    calc
      ∑ i ∈ Finset.Icc 2 k, (H.kEdges i).card * (H.verts.card - i).descFactorial (k - i)
          = Fintype.card ExtType := hlhs.symm
      _ ≤ Fintype.card (Fin k ↪ H.verts) := Fintype.card_le_of_injective phi hphi_inj
      _ = maxKEdges V H.verts k := by
            rw [Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin,
              maxKEdges_eq_descFactorial H.verts hkn]
  have hmaxk_pos : (0 : ℝ) < maxKEdges V H.verts k := Nat.cast_pos.mpr (maxKEdges_pos V H.verts k)
  have hsum_real :
      ∑ i ∈ Finset.Icc 2 k,
        ((H.kEdges i).card : ℝ) * (((H.verts.card - i).descFactorial (k - i) : ℕ) : ℝ) /
          (maxKEdges V H.verts k : ℝ) ≤ 1 := by
    rw [← Finset.sum_div, div_le_one hmaxk_pos]; exact_mod_cast hcard_nat
  refine le_trans (le_of_eq ?_) hsum_real
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := (Finset.mem_Icc.mp hi).2
  have hin : i ≤ H.verts.card := le_trans hik hkn
  have hmaxi_pos : (0 : ℝ) < maxKEdges V H.verts i := Nat.cast_pos.mpr (maxKEdges_pos V H.verts i)
  have hfac_nat :
      maxKEdges V H.verts i * (H.verts.card - i).descFactorial (k - i) =
        maxKEdges V H.verts k := by
    refine Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (H.verts.card - k)) ?_
    have hsub_eq : (H.verts.card - i) - (k - i) = H.verts.card - k := by omega
    rw [mul_assoc, ← hsub_eq, Nat.descFactorial_eq_factorial_mul_choose, mul_comm (k - i).factorial,
      Nat.choose_mul_factorial_mul_factorial (by omega), hsub_eq, maxKEdges_def, maxKEdges_def,
      maxKEdgesCard_mul_factorial_sub hin, maxKEdgesCard_mul_factorial_sub hkn]
  have hfac_real :
      (maxKEdges V H.verts i : ℝ) * (((H.verts.card - i).descFactorial (k - i) : ℕ) : ℝ) =
        (maxKEdges V H.verts k : ℝ) := by exact_mod_cast hfac_nat
  rw [div_eq_div_iff (ne_of_gt hmaxi_pos) (ne_of_gt hmaxk_pos), ← hfac_real]; ring

private lemma subedgeCount_mul_maxKEdgesCard_le {n i k : ℕ}
    (hik : i ≤ k) (hkn : k ≤ n) :
    subedgeCount i * maxKEdgesCard n i ≤ subedgeCount k * maxKEdgesCard n k := by
  refine Nat.le_of_mul_le_mul_right ?_
    (Nat.mul_pos (Nat.factorial_pos (n - k)) (Nat.factorial_pos (n - i)))
  have hmi := maxKEdgesCard_mul_factorial_sub (le_trans hik hkn)
  have hmk := maxKEdgesCard_mul_factorial_sub hkn
  calc
    (subedgeCount i * maxKEdgesCard n i) * ((n - k).factorial * (n - i).factorial)
        = (maxKEdgesCard n i * (n - i).factorial) * (subedgeCount i * (n - k).factorial) := by ring
    _ = n.factorial * (subedgeCount i * (n - k).factorial) := by rw [hmi]
    _ ≤ n.factorial * (subedgeCount k * (n - i).factorial) := Nat.mul_le_mul_left _
          (Nat.mul_le_mul (subedgeCount_mono hik) (Nat.factorial_le (by omega)))
    _ = (subedgeCount k * maxKEdgesCard n k) * ((n - k).factorial * (n - i).factorial) := by
          rw [← hmk]; ring

private lemma card_kEdges_eq_zero_of_verts_card_lt {H : TOHypergraph V} {i : ℕ}
    (hi : H.verts.card < i) : (H.kEdges i).card = 0 := by
  classical
  rw [Multiset.card_eq_zero, Multiset.eq_zero_iff_forall_notMem]
  intro e he; rw [TOHypergraph.mem_kEdges] at he
  have hsub : e.toFinset ⊆ H.verts := fun v hv ↦
    H.subset_verts e he.1 v (List.mem_toFinset.mp hv)
  have hle : i ≤ H.verts.card := he.2 ▸
    (List.toFinset_card_of_nodup (H.nodup e he.1)) ▸ Finset.card_le_card hsub
  omega

private lemma reducedKDensity_le_one_of_isReduced_of_le {H : TOHypergraph V}
    (hred : H.IsReduced) {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ H.verts.card) :
    reducedKDensity H k ≤ 1 := by
  rw [reducedKDensity_def, Finset.sum_div]
  refine le_trans (Finset.sum_le_sum fun i hi ↦ ?_) (ordered_lym_inequality hred hkn)
  rw [Finset.mem_Icc] at hi
  have hden_pos : (0 : ℝ) < (subedgeCount k : ℝ) * (maxKEdges V H.verts k : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (subedgeCount_pos hk2)) (Nat.cast_pos.mpr (maxKEdges_pos V H.verts k))
  have hmaxi_pos : (0 : ℝ) < maxKEdges V H.verts i := Nat.cast_pos.mpr (maxKEdges_pos V H.verts i)
  rw [div_le_div_iff₀ hden_pos hmaxi_pos]
  have hreal : (subedgeCount i : ℝ) * (maxKEdges V H.verts i : ℝ) ≤
      (subedgeCount k : ℝ) * (maxKEdges V H.verts k : ℝ) := by
    exact_mod_cast subedgeCount_mul_maxKEdgesCard_le hi.2 hkn
  calc
    (subedgeCount i : ℝ) * ((H.kEdges i).card : ℝ) * (maxKEdges V H.verts i : ℝ)
        = ((H.kEdges i).card : ℝ) * ((subedgeCount i : ℝ) * (maxKEdges V H.verts i : ℝ)) := by ring
    _ ≤ ((H.kEdges i).card : ℝ) * ((subedgeCount k : ℝ) * (maxKEdges V H.verts k : ℝ)) :=
          mul_le_mul_of_nonneg_left hreal (Nat.cast_nonneg _)

/-- For any reduced TO-hypergraph `H` and `2 ≤ k`, `reducedKDensity H k` lies in `[0, 1]`. -/
theorem reducedKDensity_mem_Icc_of_isReduced {H : TOHypergraph V} (hred : H.IsReduced)
    {k : ℕ} (hk2 : 2 ≤ k) :
    0 ≤ reducedKDensity H k ∧ reducedKDensity H k ≤ 1 := by
  refine ⟨reducedKDensity_nonneg H k, ?_⟩
  by_cases hkn : k ≤ H.verts.card
  · exact reducedKDensity_le_one_of_isReduced_of_le hred hk2 hkn
  · have hnk : H.verts.card < k := Nat.lt_of_not_ge hkn
    by_cases hn2 : H.verts.card < 2
    · rw [reducedKDensity_def]
      have hnum : (∑ i ∈ Finset.Icc 2 k, (subedgeCount i : ℝ) * ((H.kEdges i).card : ℝ)) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
        rw [card_kEdges_eq_zero_of_verts_card_lt (by omega), Nat.cast_zero, mul_zero]
      rw [hnum, zero_div]; norm_num
    · have hn2' : 2 ≤ H.verts.card := Nat.le_of_not_lt hn2
      refine le_trans ?_ (reducedKDensity_le_one_of_isReduced_of_le hred hn2' le_rfl)
      rw [reducedKDensity_def, reducedKDensity_def]
      have hnum_eq :
          (∑ i ∈ Finset.Icc 2 k, (subedgeCount i : ℝ) * ((H.kEdges i).card : ℝ)) =
            ∑ i ∈ Finset.Icc 2 H.verts.card, (subedgeCount i : ℝ) * ((H.kEdges i).card : ℝ) := by
        symm
        refine Finset.sum_subset (Finset.Icc_subset_Icc_right (le_of_lt hnk)) fun i hi hi_not ↦ ?_
        rw [Finset.mem_Icc] at hi hi_not
        rw [card_kEdges_eq_zero_of_verts_card_lt (by omega), Nat.cast_zero, mul_zero]
      rw [hnum_eq]
      have hden_pos :
          (0 : ℝ) < (subedgeCount H.verts.card : ℝ) * (maxKEdges V H.verts H.verts.card : ℝ) :=
        mul_pos (Nat.cast_pos.mpr (subedgeCount_pos hn2'))
          (Nat.cast_pos.mpr (maxKEdges_pos V H.verts H.verts.card))
      refine div_le_div_of_nonneg_left
        (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hden_pos ?_
      have hmax_eq : maxKEdges V H.verts k = maxKEdges V H.verts H.verts.card := by
        rw [maxKEdges_def, maxKEdges_def, maxKEdgesCard_of_lt hnk, maxKEdgesCard_of_le le_rfl,
          Nat.choose_self, mul_one]
      rw [hmax_eq]
      exact mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (subedgeCount_mono (le_of_lt hnk))) (Nat.cast_nonneg _)

private lemma subedgeCount_mul_maxKEdgesCard_lt {n i k : ℕ}
    (hi2 : 2 ≤ i) (hik : i < k) (hkn : k ≤ n) :
    subedgeCount i * maxKEdgesCard n i < subedgeCount k * maxKEdgesCard n k := by
  have hlt1 : subedgeCount i * maxKEdgesCard n i < subedgeCount k * maxKEdgesCard n i :=
    Nat.mul_lt_mul_of_pos_right (subedgeCount_lt_subedgeCount (by omega) hik)
      (maxKEdgesCard_pos n i)
  have hle2 : subedgeCount k * maxKEdgesCard n i ≤ subedgeCount k * maxKEdgesCard n k := by
    refine Nat.mul_le_mul_left _ ?_
    refine Nat.le_of_mul_le_mul_right ?_
      (Nat.mul_pos (Nat.factorial_pos (n - k)) (Nat.factorial_pos (n - i)))
    have hmi := maxKEdgesCard_mul_factorial_sub (le_trans (le_of_lt hik) hkn)
    have hmk := maxKEdgesCard_mul_factorial_sub hkn
    calc
      maxKEdgesCard n i * ((n - k).factorial * (n - i).factorial)
          = (maxKEdgesCard n i * (n - i).factorial) * (n - k).factorial := by ring
      _ = n.factorial * (n - k).factorial := by rw [hmi]
      _ ≤ n.factorial * (n - i).factorial :=
            Nat.mul_le_mul_left _ (Nat.factorial_le (by omega))
      _ = maxKEdgesCard n k * ((n - k).factorial * (n - i).factorial) := by
            rw [← hmk]; ring
  exact lt_of_lt_of_le hlt1 hle2

/-- For a reduced TO-hypergraph `H` and `2 ≤ k ≤ H.verts.card`, `reducedKDensity H k = 1` if and
only if `H` contains all `maxKEdges V H.verts k` possible `k`-edges (and hence no smaller edges). -/
theorem reducedKDensity_eq_one_iff_of_isReduced {H : TOHypergraph V} (hred : H.IsReduced)
    {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ H.verts.card) :
    reducedKDensity H k = 1 ↔ (H.kEdges k).card = maxKEdges V H.verts k := by
  have hsubk_pos : (0 : ℝ) < subedgeCount k := Nat.cast_pos.mpr (subedgeCount_pos hk2)
  have hmaxk_pos : (0 : ℝ) < maxKEdges V H.verts k := Nat.cast_pos.mpr (maxKEdges_pos V H.verts k)
  have hden_pos : (0 : ℝ) < (subedgeCount k : ℝ) * (maxKEdges V H.verts k : ℝ) :=
    mul_pos hsubk_pos hmaxk_pos
  have hlym := ordered_lym_inequality hred hkn
  have hterm_le : ∀ i ∈ Finset.Icc 2 k,
      ((subedgeCount i : ℝ) * ((H.kEdges i).card : ℝ)) /
          ((subedgeCount k : ℝ) * (maxKEdges V H.verts k : ℝ)) ≤
        ((H.kEdges i).card : ℝ) / (maxKEdges V H.verts i : ℝ) := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    have hmaxi_pos : (0 : ℝ) < maxKEdges V H.verts i := Nat.cast_pos.mpr (maxKEdges_pos V H.verts i)
    rw [div_le_div_iff₀ hden_pos hmaxi_pos]
    have hreal : (subedgeCount i : ℝ) * (maxKEdges V H.verts i : ℝ) ≤
        (subedgeCount k : ℝ) * (maxKEdges V H.verts k : ℝ) := by
      exact_mod_cast subedgeCount_mul_maxKEdgesCard_le hi.2 hkn
    calc
      (subedgeCount i : ℝ) * ((H.kEdges i).card : ℝ) * (maxKEdges V H.verts i : ℝ)
          = ((H.kEdges i).card : ℝ) * ((subedgeCount i : ℝ) * (maxKEdges V H.verts i : ℝ)) := by
              ring
      _ ≤ ((H.kEdges i).card : ℝ) * ((subedgeCount k : ℝ) * (maxKEdges V H.verts k : ℝ)) :=
            mul_le_mul_of_nonneg_left hreal (Nat.cast_nonneg _)
  constructor
  · intro heq
    rw [reducedKDensity_def, Finset.sum_div] at heq
    have hsum_eq :
        (∑ i ∈ Finset.Icc 2 k,
          ((subedgeCount i : ℝ) * ((H.kEdges i).card : ℝ)) /
            ((subedgeCount k : ℝ) * (maxKEdges V H.verts k : ℝ))) =
          ∑ i ∈ Finset.Icc 2 k, ((H.kEdges i).card : ℝ) / (maxKEdges V H.verts i : ℝ) :=
      le_antisymm (Finset.sum_le_sum hterm_le) (by linarith)
    have hall := (Finset.sum_eq_sum_iff_of_le hterm_le).mp hsum_eq
    have hzero : ∀ i ∈ Finset.Icc 2 k, i ≠ k → (H.kEdges i).card = 0 := by
      intro i hi hne
      rw [Finset.mem_Icc] at hi
      have hilt : i < k := lt_of_le_of_ne hi.2 hne
      have hmaxi_pos : (0 : ℝ) < maxKEdges V H.verts i :=
        Nat.cast_pos.mpr (maxKEdges_pos V H.verts i)
      have heqi := (div_eq_div_iff (ne_of_gt hden_pos) (ne_of_gt hmaxi_pos)).mp (hall i
        (Finset.mem_Icc.mpr hi))
      have hlt_prod : (subedgeCount i : ℝ) * (maxKEdges V H.verts i : ℝ) <
          (subedgeCount k : ℝ) * (maxKEdges V H.verts k : ℝ) := by
        exact_mod_cast subedgeCount_mul_maxKEdgesCard_lt hi.1 hilt hkn
      by_contra hc_ne
      have hc_pos : (0 : ℝ) < (H.kEdges i).card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc_ne)
      have hstrict : (subedgeCount i : ℝ) * ((H.kEdges i).card : ℝ) * (maxKEdges V H.verts i : ℝ) <
          ((H.kEdges i).card : ℝ) * ((subedgeCount k : ℝ) * (maxKEdges V H.verts k : ℝ)) := by
        calc
          (subedgeCount i : ℝ) * ((H.kEdges i).card : ℝ) * (maxKEdges V H.verts i : ℝ)
              = ((H.kEdges i).card : ℝ) *
                  ((subedgeCount i : ℝ) * (maxKEdges V H.verts i : ℝ)) := by ring
          _ < ((H.kEdges i).card : ℝ) * ((subedgeCount k : ℝ) * (maxKEdges V H.verts k : ℝ)) :=
                mul_lt_mul_of_pos_left hlt_prod hc_pos
      linarith
    have hsum1 : (∑ i ∈ Finset.Icc 2 k, ((H.kEdges i).card : ℝ) / (maxKEdges V H.verts i : ℝ)) =
        ((H.kEdges k).card : ℝ) / (maxKEdges V H.verts k : ℝ) := by
      refine Finset.sum_eq_single k (fun i hi hne ↦ ?_)
        (fun hk_not ↦ False.elim (hk_not (Finset.mem_Icc.mpr ⟨hk2, le_rfl⟩)))
      rw [hzero i hi hne, Nat.cast_zero, zero_div]
    have hk_div : ((H.kEdges k).card : ℝ) / (maxKEdges V H.verts k : ℝ) = 1 := by linarith
    exact Nat.cast_injective ((div_eq_one_iff_eq (ne_of_gt hmaxk_pos)).mp hk_div)
  · intro hcard
    have hk_mem : k ∈ Finset.Icc 2 k := Finset.mem_Icc.mpr ⟨hk2, le_rfl⟩
    rw [← Finset.add_sum_erase _ _ hk_mem, hcard, div_self (ne_of_gt hmaxk_pos)] at hlym
    have herase_zero :
        (∑ i ∈ (Finset.Icc 2 k).erase k,
          ((H.kEdges i).card : ℝ) / (maxKEdges V H.verts i : ℝ)) = 0 :=
      le_antisymm (by linarith)
        (Finset.sum_nonneg fun _ _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mp herase_zero
    rw [reducedKDensity_def]
    have hnum : (∑ i ∈ Finset.Icc 2 k, (subedgeCount i : ℝ) * ((H.kEdges i).card : ℝ)) =
        (subedgeCount k : ℝ) * (maxKEdges V H.verts k : ℝ) := by
      rw [← Finset.add_sum_erase _ _ hk_mem, hcard]
      have hrest : (∑ i ∈ (Finset.Icc 2 k).erase k,
          (subedgeCount i : ℝ) * ((H.kEdges i).card : ℝ)) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hmaxi_pos : (0 : ℝ) < maxKEdges V H.verts i :=
          Nat.cast_pos.mpr (maxKEdges_pos V H.verts i)
        have hci : ((H.kEdges i).card : ℝ) = 0 :=
          (div_eq_zero_iff.mp (hall_zero i hi)).resolve_right (ne_of_gt hmaxi_pos)
        rw [hci, mul_zero]
      rw [hrest, add_zero]
    rw [hnum, div_self (ne_of_gt hden_pos)]

/-- Explicit counterexample on `V = Fin 3`, `i = 2`, `k = 3`, `n = 3` showing that the unindexed
ratio `((2^i - 2 - 1) / (2^k - 2 - 1)) * ((n - k)! / (n - i)!)` does not upper-bound
`reducedKDensity H k` on reduced `i`-regular TO-hypergraphs. -/
theorem reducedKDensity_literal_bound_counterexample :
    ∃ H : TOHypergraph (Fin 3),
      H.verts.card = 3 ∧ H.IsReduced ∧ H.IsKRegular 2 ∧
      (H.kEdges 2).card = 6 ∧ (H.kEdges 3).card = 0 ∧ reducedKDensity H 3 = 1 / 4 ∧
      ((2 ^ 2 - 2 - 1 : ℕ) : ℝ) / ((2 ^ 3 - 2 - 1 : ℕ) : ℝ) *
        (((3 - 3).factorial : ℕ) : ℝ) / (((3 - 2).factorial : ℕ) : ℝ) = 1 / 5 ∧
      ¬ (reducedKDensity H 3 ≤
        ((2 ^ 2 - 2 - 1 : ℕ) : ℝ) / ((2 ^ 3 - 2 - 1 : ℕ) : ℝ) *
          (((3 - 3).factorial : ℕ) : ℝ) / (((3 - 2).factorial : ℕ) : ℝ)) := by
  let H : TOHypergraph (Fin 3) := TOHypergraph.ofSimpleGraph Finset.univ (⊤ : SimpleGraph (Fin 3))
  have hv : H.verts.card = 3 := Finset.card_fin 3
  have hred : H.IsReduced :=
    TOHypergraph.isReduced_ofSimpleGraph Finset.univ (⊤ : SimpleGraph (Fin 3))
  have hreg : H.IsKRegular 2 :=
    TOHypergraph.isKRegular_ofSimpleGraph Finset.univ (⊤ : SimpleGraph (Fin 3))
  have hk2_card : (H.kEdges 2).card = 6 := by
    rw [card_kEdges_two_ofSimpleGraph, SimpleGraph.card_edgeFinset_top_eq_card_choose_two,
      Fintype.card_fin]; decide
  have hk3_card : (H.kEdges 3).card = 0 := by
    rw [kEdges_eq_zero_of_isKRegular_ne hreg (by decide), Multiset.card_zero]
  have hdens : reducedKDensity H 3 = 1 / 4 := by
    rw [reducedKDensity_def]
    have hIcc : Finset.Icc 2 3 = {2, 3} := by decide
    have hmax3 : maxKEdges (Fin 3) H.verts 3 = 6 := by
      rw [maxKEdges_def, hv, maxKEdgesCard_of_le le_rfl]; decide
    rw [hIcc, Finset.sum_pair (by decide), subedgeCount_two, subedgeCount_three, hk2_card,
      hk3_card, hmax3]; norm_num
  have hlit :
      ((2 ^ 2 - 2 - 1 : ℕ) : ℝ) / ((2 ^ 3 - 2 - 1 : ℕ) : ℝ) *
        (((3 - 3).factorial : ℕ) : ℝ) / (((3 - 2).factorial : ℕ) : ℝ) = 1 / 5 := by norm_num
  refine ⟨H, hv, hred, hreg, hk2_card, hk3_card, hdens, hlit, ?_⟩
  rw [hdens, hlit]; norm_num

/-- Sharp upper bound for reduced `i`-regular TO-hypergraphs: for `2 ≤ i ≤ k ≤ |V|`,
`δ_r^k(H) ≤ ((2^i - i - 1) / (2^k - k - 1)) * ((|V| - k)! / (|V| - i)!) ≤ 1`, with
`δ_r^k(H) = 1` if and only if `i = k` and `H` contains all possible `k`-edges. -/
theorem reducedKDensity_le_of_isReduced_isKRegular {H : TOHypergraph V}
    (hred : H.IsReduced) {i k : ℕ} (hreg : H.IsKRegular i)
    (hi2 : 2 ≤ i) (hik : i ≤ k) (hkn : k ≤ H.verts.card) :
    reducedKDensity H k ≤
      ((2 ^ i - i - 1 : ℕ) : ℝ) / ((2 ^ k - k - 1 : ℕ) : ℝ) *
        (((H.verts.card - k).factorial : ℕ) : ℝ) /
          (((H.verts.card - i).factorial : ℕ) : ℝ) ∧
    ((2 ^ i - i - 1 : ℕ) : ℝ) / ((2 ^ k - k - 1 : ℕ) : ℝ) *
      (((H.verts.card - k).factorial : ℕ) : ℝ) /
        (((H.verts.card - i).factorial : ℕ) : ℝ) ≤ 1 ∧
    (reducedKDensity H k = 1 ↔ i = k ∧ (H.kEdges k).card = maxKEdges V H.verts k) := by
  have hk2 : 2 ≤ k := le_trans hi2 hik
  have hin : i ≤ H.verts.card := le_trans hik hkn
  have hsubi_pos : (0 : ℝ) < subedgeCount i := Nat.cast_pos.mpr (subedgeCount_pos hi2)
  have hsubk_pos : (0 : ℝ) < subedgeCount k := Nat.cast_pos.mpr (subedgeCount_pos hk2)
  have hmaxk_pos : (0 : ℝ) < maxKEdges V H.verts k := Nat.cast_pos.mpr (maxKEdges_pos V H.verts k)
  have hfnk_pos : (0 : ℝ) < ((H.verts.card - k).factorial : ℕ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hfni_pos : (0 : ℝ) < ((H.verts.card - i).factorial : ℕ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  let subRatio : ℝ := (subedgeCount i : ℝ) / (subedgeCount k : ℝ)
  let facRatio : ℝ :=
    (((H.verts.card - k).factorial : ℕ) : ℝ) / (((H.verts.card - i).factorial : ℕ) : ℝ)
  have hrhs_eq :
      ((2 ^ i - i - 1 : ℕ) : ℝ) / ((2 ^ k - k - 1 : ℕ) : ℝ) *
        (((H.verts.card - k).factorial : ℕ) : ℝ) /
          (((H.verts.card - i).factorial : ℕ) : ℝ) = subRatio * facRatio := by
    simp only [subRatio, facRatio, subedgeCount_def, mul_div_assoc]
  rw [hrhs_eq]
  have hmax_ratio : (maxKEdges V H.verts i : ℝ) / (maxKEdges V H.verts k : ℝ) = facRatio := by
    rw [div_eq_div_iff (ne_of_gt hmaxk_pos) (ne_of_gt hfni_pos),
      mul_comm (((H.verts.card - k).factorial : ℕ) : ℝ)]
    exact_mod_cast (maxKEdgesCard_mul_factorial_sub hin).trans
      (maxKEdgesCard_mul_factorial_sub hkn).symm
  have hbound : reducedKDensity H k ≤ subRatio * facRatio := by
    rw [reducedKDensity_def, sum_subedgeCount_mul_card_kEdges_of_isKRegular hreg hi2 hik]
    have hle_card :
        ((subedgeCount i : ℝ) * ((H.kEdges i).card : ℝ)) /
            ((subedgeCount k : ℝ) * (maxKEdges V H.verts k : ℝ)) ≤
          ((subedgeCount i : ℝ) * (maxKEdges V H.verts i : ℝ)) /
            ((subedgeCount k : ℝ) * (maxKEdges V H.verts k : ℝ)) := by
      refine div_le_div_of_nonneg_right ?_ (mul_nonneg (le_of_lt hsubk_pos) (le_of_lt hmaxk_pos))
      exact mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (card_kEdges_le_maxKEdges hred.isSimple i)) (le_of_lt hsubi_pos)
    refine le_trans hle_card (le_of_eq ?_)
    rw [mul_div_mul_comm, hmax_ratio]
  have hfac_le : facRatio ≤ 1 := by
    rw [div_le_one hfni_pos]; exact Nat.cast_le.mpr (Nat.factorial_le (by omega))
  have hsub_le : subRatio ≤ 1 := by
    rw [div_le_one hsubk_pos]; exact Nat.cast_le.mpr (subedgeCount_mono hik)
  have hrhs_le : subRatio * facRatio ≤ 1 := by
    calc
      subRatio * facRatio ≤ 1 * facRatio :=
        mul_le_mul_of_nonneg_right hsub_le (div_nonneg (le_of_lt hfnk_pos) (le_of_lt hfni_pos))
      _ = facRatio := one_mul _
      _ ≤ 1 := hfac_le
  refine ⟨hbound, hrhs_le, ?_⟩
  constructor
  · intro heq
    have hik_eq : i = k := by
      by_contra hne
      have hilt : i < k := lt_of_le_of_ne hik hne
      have hsub_lt : subRatio < 1 := by
        rw [div_lt_one hsubk_pos]
        exact Nat.cast_lt.mpr (subedgeCount_lt_subedgeCount (by omega) hilt)
      have hrhs_lt : subRatio * facRatio < 1 := by
        calc
          subRatio * facRatio ≤ subRatio * 1 :=
            mul_le_mul_of_nonneg_left hfac_le (div_nonneg (le_of_lt hsubi_pos) (le_of_lt hsubk_pos))
          _ = subRatio := mul_one _
          _ < 1 := hsub_lt
      linarith
    subst hik_eq
    refine ⟨rfl, ?_⟩
    rw [reducedKDensity_eq_of_isKRegular hreg, div_eq_one_iff_eq (ne_of_gt hmaxk_pos)] at heq
    exact Nat.cast_injective heq
  · rintro ⟨rfl, hcard⟩
    rw [reducedKDensity_eq_of_isKRegular hreg, hcard, div_self (ne_of_gt hmaxk_pos)]

end DensityBounds

end Papers.arxiv_2609_01624
