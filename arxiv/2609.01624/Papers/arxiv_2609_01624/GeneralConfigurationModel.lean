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

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2609_01624.GeneralHypergraph
public import Papers.arxiv_2609_01624.SimplicialBridge
public import Papers.arxiv_2609_01624.TOHypergraph

import Mathlib.Data.List.FinRange
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# The General Configuration Model on General Directed Hypergraphs

Formalizes the general configuration model `H^{GCM}` on finite general directed hypergraphs:
positional part tuples, part-size vectors, aggregated positional vertex multisets, flat-pool
permutations and sequential list slicing, degenerate candidate detection (within-part vertex
repetition, across-part vertex repetition, and duplicate edges), multi-round rerolling, simple
hypergraph assembly across all breadths, exact preservation of edge counts, part-size vectors,
and positional/breadth degrees when no degenerate rows remain, and the finite uniform shuffle
probability space and expectation operator.

## Main declarations

- `Papers.arxiv_2609_01624.genPartTuple`, `genPartSizes`, `genPartPool`, `genPartFlatList`,
  `genSplitSlices`, `genRawPartColumn`, `genAssembleRawRows`, `genShuffleRawRows`.
- `Papers.arxiv_2609_01624.isDegenerateGenRow`, `nonDegenerateGenRows`,
  `mem_nonDegenerateGenRows_iff`, `isDegenerateGenRow_heterogeneous_no_false_collision`,
  `IsValidRawTier`, `genRerollStep`, `genAlgorithmLoop`, `genShuffleTierRaw`, `genShuffleTier`,
  `toGeneralConfigurationModel`, `genCMSample`.
- `Papers.arxiv_2609_01624.isSimple_toGeneralConfigurationModel`,
  `card_kEdges_toGeneralConfigurationModel_of_no_degenerates`,
  `partSizes_toGeneralConfigurationModel_of_no_degenerates`,
  `posDegree_toGeneralConfigurationModel_of_no_degenerates`,
  `kDegree_toGeneralConfigurationModel_of_no_degenerates`.
- `Papers.arxiv_2609_01624.GenCMShuffleSpace`, `genCMShuffleMeasure`, `genCMExpectation`.

## Source correspondence

- `arXiv:2609.01624v2`, Section 5.1 (`generalized_richclub.tex:102-118`). Breadth indexing `1 ≤
  k ≤ H.bmax` covers all valid
  general hyperedges and fixes the `2 ≤ k` typo in `generalized_richclub.tex:106`.
-/

public section
namespace Papers.arxiv_2609_01624
open scoped BigOperators

/-! ### Section 1: Part tuples, part-size vectors, vertex multisets, and random partitioning -/

section PartPoolsAndSlicing
variable {V : Type*}

/-- Positional part tuple `A^k_i = (e_i)_{e ∈ rows}` for breadth-`k` hyperedges at `i : Fin k`. -/
def genPartTuple (rows : List (List (Finset V))) (k : ℕ) (hreg : ∀ e ∈ rows, e.length = k)
    (i : Fin k) : List (Finset V) := rows.attach.map fun ⟨e, he⟩ ↦ e[i.1]'((hreg e he) ▸ i.2)
/-- Definitional unfolding of `genPartTuple`. -/
lemma genPartTuple_def (rows : List (List (Finset V))) (k : ℕ) (hreg : ∀ e ∈ rows, e.length = k)
    (i : Fin k) : genPartTuple rows k hreg i =
      rows.attach.map fun ⟨e, he⟩ ↦ e[i.1]'((hreg e he) ▸ i.2) := by rfl
/-- `genPartTuple` on the empty edge list is empty. -/
@[simp, grind =] lemma genPartTuple_nil (k : ℕ)
    (hreg : ∀ e ∈ ([] : List (List (Finset V))), e.length = k) (i : Fin k) :
    genPartTuple [] k hreg i = [] := by rfl
/-- Stepwise recursion for `genPartTuple` on `e :: rs`. -/
lemma genPartTuple_cons (e : List (Finset V)) (rs : List (List (Finset V))) (k : ℕ)
    (hreg : ∀ r ∈ e :: rs, r.length = k) (i : Fin k) :
    genPartTuple (e :: rs) k hreg i = e[i.1]'((hreg e List.mem_cons_self) ▸ i.2) ::
      genPartTuple rs k (fun r hr ↦ hreg r (List.mem_cons_of_mem e hr)) i := by
  simp [genPartTuple_def]
/-- Length of `genPartTuple rows k hreg i` equals `rows.length`. -/
@[simp, grind =] lemma length_genPartTuple (rows : List (List (Finset V))) (k : ℕ)
    (hreg : ∀ e ∈ rows, e.length = k) (i : Fin k) :
    (genPartTuple rows k hreg i).length = rows.length := by simp [genPartTuple_def]
/-- Entrywise lookup in `genPartTuple rows k hreg i`. -/
@[simp] lemma getElem_genPartTuple (rows : List (List (Finset V))) (k : ℕ)
    (hreg : ∀ e ∈ rows, e.length = k) (i : Fin k) (j : ℕ)
    (hj : j < (genPartTuple rows k hreg i).length) :
    (genPartTuple rows k hreg i)[j]'hj = (rows[j]'(by simpa using hj))[i.1]'
      (by rw [hreg (rows[j]'(by simpa using hj)) (List.getElem_mem _)]; exact i.2) := by
  simp [genPartTuple_def]

/-- Positional part-size vector `p^k_i = (|e_i|)_{e ∈ rows}` at position `i : Fin k`. -/
def genPartSizes (rows : List (List (Finset V))) (k : ℕ) (hreg : ∀ e ∈ rows, e.length = k)
    (i : Fin k) : List ℕ := (genPartTuple rows k hreg i).map Finset.card
/-- Definitional unfolding of `genPartSizes`. -/
lemma genPartSizes_def (rows : List (List (Finset V))) (k : ℕ) (hreg : ∀ e ∈ rows, e.length = k)
    (i : Fin k) :
    genPartSizes rows k hreg i = (genPartTuple rows k hreg i).map Finset.card := by rfl
/-- Length of `genPartSizes rows k hreg i` equals `rows.length`. -/
@[simp, grind =] lemma length_genPartSizes (rows : List (List (Finset V))) (k : ℕ)
    (hreg : ∀ e ∈ rows, e.length = k) (i : Fin k) :
    (genPartSizes rows k hreg i).length = rows.length := by simp [genPartSizes_def]
/-- Entrywise lookup in `genPartSizes rows k hreg i`. -/
@[simp] lemma getElem_genPartSizes (rows : List (List (Finset V))) (k : ℕ)
    (hreg : ∀ e ∈ rows, e.length = k) (i : Fin k) (j : ℕ)
    (hj : j < (genPartSizes rows k hreg i).length) :
    (genPartSizes rows k hreg i)[j]'hj = ((rows[j]'(by simpa using hj))[i.1]'
      (by rw [hreg (rows[j]'(by simpa using hj)) (List.getElem_mem _)]; exact i.2)).card := by
  simp [genPartSizes_def]
/-- When all parts in `rows` are singletons, `genPartSizes rows k hreg i` is all ones. -/
theorem genPartSizes_eq_replicate_one_of_card_eq_one {rows : List (List (Finset V))} {k : ℕ}
    (hreg : ∀ e ∈ rows, e.length = k) (hcard : ∀ e ∈ rows, ∀ p ∈ e, p.card = 1) (i : Fin k) :
    genPartSizes rows k hreg i = List.replicate rows.length 1 :=
  List.ext_getElem (by simp) fun _ _ _ ↦ by
    simp only [getElem_genPartSizes, List.getElem_replicate]
    exact hcard _ (List.getElem_mem _) _ (List.getElem_mem _)

/-- Aggregated positional vertex multiset `S^k_i`, summing `p.val` over `genPartTuple`. -/
def genPartPool (rows : List (List (Finset V))) (k : ℕ) (hreg : ∀ e ∈ rows, e.length = k)
    (i : Fin k) : Multiset V := ((genPartTuple rows k hreg i).map Finset.val).sum
/-- Definitional unfolding of `genPartPool`. -/
lemma genPartPool_def (rows : List (List (Finset V))) (k : ℕ) (hreg : ∀ e ∈ rows, e.length = k)
    (i : Fin k) :
    genPartPool rows k hreg i = ((genPartTuple rows k hreg i).map Finset.val).sum := by rfl
private lemma card_sum_map_val (ps : List (Finset V)) :
    (ps.map Finset.val).sum.card = (ps.map Finset.card).sum := by
  induction ps with | nil => simp | cons _ _ ih => simp [ih]
/-- Cardinality of `genPartPool rows k hreg i` equals the sum of `genPartSizes rows k hreg i`. -/
@[simp, grind =] theorem card_genPartPool (rows : List (List (Finset V))) (k : ℕ)
    (hreg : ∀ e ∈ rows, e.length = k) (i : Fin k) :
    (genPartPool rows k hreg i).card = (genPartSizes rows k hreg i).sum :=
  card_sum_map_val (genPartTuple rows k hreg i)

private lemma count_sum_map_val [DecidableEq V] (ps : List (Finset V)) (v : V) :
    (ps.map Finset.val).sum.count v = (ps.filter (v ∈ ·)).length := by
  induction ps with
  | nil => simp
  | cons p _ ih =>
    by_cases hv : v ∈ p <;> simp [hv, ih, Nat.add_comm, Multiset.count_eq_one_of_mem p.nodup,
      Multiset.count_eq_zero_of_notMem]
/-- Multiplicity of `v` in `genPartPool rows k hreg i` counts rows containing `v` at `i`. -/
theorem count_genPartPool [DecidableEq V] (rows : List (List (Finset V))) (k : ℕ)
    (hreg : ∀ e ∈ rows, e.length = k) (i : Fin k) (v : V) :
    (genPartPool rows k hreg i).count v =
      (rows.filter fun e ↦ ∃ hlt : i.1 < e.length, v ∈ e[i.1]'hlt).length := by
  rw [genPartPool_def, count_sum_map_val]
  induction rows with
  | nil => simp
  | cons e rs ih =>
    have hlt : i.1 < e.length := (hreg e List.mem_cons_self) ▸ i.2
    rw [genPartTuple_cons, List.filter_cons, List.filter_cons]
    by_cases hv : v ∈ e[i.1]'hlt <;>
      simp [hlt, hv, ih fun r hr ↦ hreg r (List.mem_cons_of_mem e hr)]
/-- When `(rows : Multiset _) = H.kEdges k`, multiplicity in `genPartPool` equals
`H.posDegree k (i.1 + 1) v`. -/
theorem count_genPartPool_eq_posDegree [DecidableEq V] {H : GeneralDirectedHypergraph V}
    {rows : List (List (Finset V))} {k : ℕ} (hrows : (rows : Multiset _) = H.kEdges k)
    (hreg : ∀ e ∈ rows, e.length = k) (i : Fin k) (v : V) :
    (genPartPool rows k hreg i).count v = H.posDegree k (i.1 + 1) v := by
  rw [count_genPartPool, GeneralDirectedHypergraph.posDegree_def,
    ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨Nat.le_add_left 1 i.1, i.2⟩),
    ← Multiset.coe_card, ← Multiset.filter_coe, hrows]; simp

/-- Canonical flat vertex list representing `genPartPool rows k hreg i`. -/
noncomputable def genPartFlatList (rows : List (List (Finset V))) (k : ℕ)
    (hreg : ∀ e ∈ rows, e.length = k) (i : Fin k) : List V :=
  (genPartTuple rows k hreg i).flatMap Finset.toList
/-- Definitional unfolding of `genPartFlatList`. -/
lemma genPartFlatList_def (rows : List (List (Finset V))) (k : ℕ)
    (hreg : ∀ e ∈ rows, e.length = k) (i : Fin k) :
    genPartFlatList rows k hreg i = (genPartTuple rows k hreg i).flatMap Finset.toList := by rfl
private lemma coe_flatMap_toList (ps : List (Finset V)) :
    ((ps.flatMap Finset.toList : List V) : Multiset V) = (ps.map Finset.val).sum := by
  induction ps with | nil => simp | cons _ _ ih => simp [← Multiset.coe_add, ih]
/-- As a multiset, `genPartFlatList rows k hreg i` equals `genPartPool rows k hreg i`. -/
@[simp] theorem coe_genPartFlatList (rows : List (List (Finset V))) (k : ℕ)
    (hreg : ∀ e ∈ rows, e.length = k) (i : Fin k) :
    ((genPartFlatList rows k hreg i : List V) : Multiset V) = genPartPool rows k hreg i :=
  coe_flatMap_toList (genPartTuple rows k hreg i)
/-- Length of `genPartFlatList rows k hreg i` equals `(genPartPool rows k hreg i).card`. -/
@[simp, grind =] theorem length_genPartFlatList (rows : List (List (Finset V))) (k : ℕ)
    (hreg : ∀ e ∈ rows, e.length = k) (i : Fin k) :
    (genPartFlatList rows k hreg i).length = (genPartPool rows k hreg i).card := by
  rw [← Multiset.coe_card, coe_genPartFlatList]

/-- Sequentially slices `xs : List V` into blocks with target lengths `sizes : List ℕ`. -/
def genSplitSlices : List ℕ → List V → List (List V)
  | [], _ => [] | s :: ss, xs => xs.take s :: genSplitSlices ss (xs.drop s)
/-- `genSplitSlices` on an empty size list is empty. -/
@[simp, grind =] lemma genSplitSlices_nil (xs : List V) : genSplitSlices [] xs = [] := by rfl
/-- Stepwise recursion for `genSplitSlices` on `s :: ss`. -/
@[simp, grind =] lemma genSplitSlices_cons (s : ℕ) (ss : List ℕ) (xs : List V) :
    genSplitSlices (s :: ss) xs = xs.take s :: genSplitSlices ss (xs.drop s) := by rfl
/-- Number of slices produced by `genSplitSlices sizes xs` equals `sizes.length`. -/
@[simp, grind =] lemma length_genSplitSlices (sizes : List ℕ) (xs : List V) :
    (genSplitSlices sizes xs).length = sizes.length := by
  induction sizes generalizing xs with | nil => simp | cons _ _ ih => simp [ih]
/-- When `sizes.sum ≤ xs.length`, the slice lengths of `genSplitSlices sizes xs` equal `sizes`. -/
theorem map_length_genSplitSlices {sizes : List ℕ} {xs : List V} (hlen : sizes.sum ≤ xs.length) :
    (genSplitSlices sizes xs).map List.length = sizes := by
  induction sizes generalizing xs with
  | nil => simp
  | cons _ _ ih =>
    simp only [List.sum_cons] at hlen
    simp only [genSplitSlices_cons, List.map_cons, List.length_take]
    rw [Nat.min_eq_left (by omega), ih (by simp; omega)]
/-- Flattening `genSplitSlices sizes xs` recovers `xs` whenever `xs.length ≤ sizes.sum`. -/
theorem flatten_genSplitSlices {sizes : List ℕ} {xs : List V} (hlen : xs.length ≤ sizes.sum) :
    (genSplitSlices sizes xs).flatten = xs := by
  induction sizes generalizing xs with
  | nil => simp only [List.sum_nil, Nat.le_zero] at hlen; simp [List.length_eq_zero_iff.mp hlen]
  | cons _ _ ih =>
    simp only [List.sum_cons] at hlen; simp only [genSplitSlices_cons, List.flatten_cons]
    rw [ih (by simp; omega), List.take_append_drop]
/-- Slicing `ls.flatten` by `ls.map List.length` recovers `ls` identically. -/
@[simp] theorem genSplitSlices_map_length_flatten (ls : List (List V)) :
    genSplitSlices (ls.map List.length) ls.flatten = ls := by
  induction ls with | nil => simp | cons _ _ ih => simp [ih]

/-- Permutes `xs : List V` of length `n` (`hn : xs.length = n`) by `π : Equiv.Perm (Fin n)`. -/
def permuteListOfLength (xs : List V) {n : ℕ} (hn : xs.length = n) (π : Equiv.Perm (Fin n)) :
    List V := List.ofFn fun idx : Fin n ↦ xs[(π idx).1]'(hn ▸ (π idx).2)
/-- Definitional unfolding of `permuteListOfLength`. -/
lemma permuteListOfLength_def (xs : List V) {n : ℕ} (hn : xs.length = n)
    (π : Equiv.Perm (Fin n)) : permuteListOfLength xs hn π =
      List.ofFn fun idx : Fin n ↦ xs[(π idx).1]'(hn ▸ (π idx).2) := by rfl
/-- Length of `permuteListOfLength xs hn π` equals `n`. -/
@[simp, grind =] lemma length_permuteListOfLength (xs : List V) {n : ℕ} (hn : xs.length = n)
    (π : Equiv.Perm (Fin n)) : (permuteListOfLength xs hn π).length = n := by
  rw [permuteListOfLength_def]; exact List.length_ofFn
private lemma coe_finRange_map_perm {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (((List.finRange n).map π : List (Fin n)) : Multiset (Fin n)) =
      ((List.finRange n : List (Fin n)) : Multiset (Fin n)) := by
  rw [Multiset.Nodup.ext (Multiset.coe_nodup.mpr ((List.nodup_finRange n).map π.injective))
    (Multiset.coe_nodup.mpr (List.nodup_finRange n))]
  intro y; simp only [Multiset.mem_coe, List.mem_map, List.mem_finRange, true_and]
  exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨π.symm y, π.apply_symm_apply y⟩⟩
/-- Permuting `xs` by `π : Equiv.Perm (Fin n)` preserves its underlying vertex multiset. -/
@[simp] theorem coe_permuteListOfLength (xs : List V) {n : ℕ} (hn : xs.length = n)
    (π : Equiv.Perm (Fin n)) :
    ((permuteListOfLength xs hn π : List V) : Multiset V) = (xs : Multiset V) := by
  subst hn
  have hid : ((List.finRange xs.length).map fun idx : Fin xs.length ↦ xs[idx.1]'idx.2) = xs := by
    rw [← List.ofFn_eq_map]; exact List.ofFn_getElem
  conv_rhs =>
    rw [← hid, ← Multiset.map_coe, ← coe_finRange_map_perm π, Multiset.map_coe, List.map_map]
  rw [permuteListOfLength_def, List.ofFn_eq_map]; rfl

/-- Shuffled raw part list at position `i : Fin k` obtained by permuting `genPartFlatList` by `π`
and slicing into blocks of sizes `genPartSizes rows k hreg i`. -/
noncomputable def genRawPartColumn (rows : List (List (Finset V))) (k : ℕ)
    (hreg : ∀ e ∈ rows, e.length = k) (i : Fin k)
    (π : Equiv.Perm (Fin (genPartPool rows k hreg i).card)) : List (List V) :=
  genSplitSlices (genPartSizes rows k hreg i)
    (permuteListOfLength (genPartFlatList rows k hreg i) (length_genPartFlatList rows k hreg i) π)
/-- Definitional unfolding of `genRawPartColumn`. -/
lemma genRawPartColumn_def (rows : List (List (Finset V))) (k : ℕ)
    (hreg : ∀ e ∈ rows, e.length = k) (i : Fin k)
    (π : Equiv.Perm (Fin (genPartPool rows k hreg i).card)) :
    genRawPartColumn rows k hreg i π = genSplitSlices (genPartSizes rows k hreg i)
      (permuteListOfLength (genPartFlatList rows k hreg i)
        (length_genPartFlatList rows k hreg i) π) := by rfl
/-- Number of raw parts in `genRawPartColumn rows k hreg i π` equals `rows.length`. -/
@[simp, grind =] lemma length_genRawPartColumn (rows : List (List (Finset V))) (k : ℕ)
    (hreg : ∀ e ∈ rows, e.length = k) (i : Fin k)
    (π : Equiv.Perm (Fin (genPartPool rows k hreg i).card)) :
    (genRawPartColumn rows k hreg i π).length = rows.length := by simp [genRawPartColumn_def]
/-- Part lengths in `genRawPartColumn rows k hreg i π` equal `genPartSizes rows k hreg i`. -/
@[simp] theorem map_length_genRawPartColumn (rows : List (List (Finset V))) (k : ℕ)
    (hreg : ∀ e ∈ rows, e.length = k) (i : Fin k)
    (π : Equiv.Perm (Fin (genPartPool rows k hreg i).card)) :
    (genRawPartColumn rows k hreg i π).map List.length = genPartSizes rows k hreg i := by
  rw [genRawPartColumn_def]
  exact map_length_genSplitSlices (by rw [length_permuteListOfLength, card_genPartPool])
/-- Flattening `genRawPartColumn rows k hreg i π` preserves `genPartPool rows k hreg i`. -/
@[simp] theorem coe_flatten_genRawPartColumn (rows : List (List (Finset V))) (k : ℕ)
    (hreg : ∀ e ∈ rows, e.length = k) (i : Fin k)
    (π : Equiv.Perm (Fin (genPartPool rows k hreg i).card)) :
    (((genRawPartColumn rows k hreg i π).flatten : List V) : Multiset V) =
      genPartPool rows k hreg i := by
  rw [genRawPartColumn_def, flatten_genSplitSlices (by
    rw [length_permuteListOfLength, card_genPartPool]),
    coe_permuteListOfLength, coe_genPartFlatList]

/-- Computable raw candidate table assembled from `m` target part-size vectors `sizes i`, explicit
flat vertex pools `pools i`, and permutations `perms i : Equiv.Perm (Fin (pools i).length)`. -/
def genAssembleRawRows (m k : ℕ) (sizes : Fin k → List ℕ)
    (hsizes : ∀ i : Fin k, (sizes i).length = m) (pools : Fin k → List V)
    (perms : ∀ i : Fin k, Equiv.Perm (Fin (pools i).length)) : List (List (List V)) :=
  List.ofFn fun j : Fin m ↦ List.ofFn fun i : Fin k ↦
    (genSplitSlices (sizes i) (permuteListOfLength (pools i) rfl (perms i)))[j.1]'
      (by simp [hsizes i])
/-- Definitional unfolding of `genAssembleRawRows`. -/
lemma genAssembleRawRows_def (m k : ℕ) (sizes : Fin k → List ℕ)
    (hsizes : ∀ i : Fin k, (sizes i).length = m) (pools : Fin k → List V)
    (perms : ∀ i : Fin k, Equiv.Perm (Fin (pools i).length)) :
    genAssembleRawRows m k sizes hsizes pools perms = List.ofFn fun j : Fin m ↦
      List.ofFn fun i : Fin k ↦ (genSplitSlices (sizes i)
        (permuteListOfLength (pools i) rfl (perms i)))[j.1]'(by simp [hsizes i]) := by rfl

/-- Assembles `rows.length` raw breadth-`k` hyperedge candidates `(e_{1, j}, ..., e_{k, j})` from
positional pool permutations `perms`. -/
noncomputable def genShuffleRawRows (rows : List (List (Finset V))) (k : ℕ)
    (hreg : ∀ e ∈ rows, e.length = k)
    (perms : ∀ i : Fin k, Equiv.Perm (Fin (genPartPool rows k hreg i).card)) :
    List (List (List V)) :=
  List.ofFn fun j : Fin rows.length ↦
    List.ofFn fun i : Fin k ↦ (genRawPartColumn rows k hreg i (perms i))[j.1]'(by simp)
/-- Definitional unfolding of `genShuffleRawRows`. -/
lemma genShuffleRawRows_def (rows : List (List (Finset V))) (k : ℕ)
    (hreg : ∀ e ∈ rows, e.length = k)
    (perms : ∀ i : Fin k, Equiv.Perm (Fin (genPartPool rows k hreg i).card)) :
    genShuffleRawRows rows k hreg perms = List.ofFn fun j : Fin rows.length ↦
      List.ofFn fun i : Fin k ↦ (genRawPartColumn rows k hreg i (perms i))[j.1]'(by simp) := by rfl
/-- Length of `genShuffleRawRows rows k hreg perms` equals `rows.length`. -/
@[simp, grind =] lemma length_genShuffleRawRows (rows : List (List (Finset V))) (k : ℕ)
    (hreg : ∀ e ∈ rows, e.length = k)
    (perms : ∀ i : Fin k, Equiv.Perm (Fin (genPartPool rows k hreg i).card)) :
    (genShuffleRawRows rows k hreg perms).length = rows.length := by
  rw [genShuffleRawRows_def]; exact List.length_ofFn

end PartPoolsAndSlicing

/-! ### Section 2: Degenerate candidate rows, reroll loop, simple output, and probability space -/

section DegeneratesAndRerolls

/-- Tests whether the raw hyperedge candidate at index `idx` in `rawRows` is degenerate: either
some raw part has a repeated vertex (`¬ rawPart.Nodup`), its converted parts fail `IsPartDisjoint`
(repeated vertex across parts), or its converted hyperedge duplicates an earlier row `j < idx`
whose raw parts are all duplicate-free (`Nodup`). -/
def isDegenerateGenRow {V : Type*} [DecidableEq V] (rawRows : List (List (List V)))
    (idx : Fin rawRows.length) : Bool :=
  decide ((∃ rawPart ∈ rawRows[idx.1], ¬ rawPart.Nodup) ∨
    ¬ (rawRows[idx.1].map List.toFinset).Pairwise Disjoint ∨
    ∃ j : Fin rawRows.length, j < idx ∧
      (∀ rawPart ∈ rawRows[j.1], rawPart.Nodup) ∧
      rawRows[j.1].map List.toFinset = rawRows[idx.1].map List.toFinset)

/-- Characterization of `isDegenerateGenRow rawRows idx = true`. -/
@[simp] theorem isDegenerateGenRow_eq_true_iff {V : Type*} [DecidableEq V]
    (rawRows : List (List (List V))) (idx : Fin rawRows.length) :
    isDegenerateGenRow rawRows idx = true ↔
      (∃ rawPart ∈ rawRows[idx.1], ¬ rawPart.Nodup) ∨
        ¬ IsPartDisjoint (rawRows[idx.1].map List.toFinset) ∨
        ∃ j : Fin rawRows.length, j < idx ∧
          (∀ rawPart ∈ rawRows[j.1], rawPart.Nodup) ∧
          rawRows[j.1].map List.toFinset = rawRows[idx.1].map List.toFinset := by
  rw [isDegenerateGenRow, decide_eq_true_eq, isPartDisjoint_def]

/-- Characterization of `isDegenerateGenRow rawRows idx = false`. -/
@[simp] theorem isDegenerateGenRow_eq_false_iff {V : Type*} [DecidableEq V]
    (rawRows : List (List (List V))) (idx : Fin rawRows.length) :
    isDegenerateGenRow rawRows idx = false ↔
      (∀ rawPart ∈ rawRows[idx.1], rawPart.Nodup) ∧
        IsPartDisjoint (rawRows[idx.1].map List.toFinset) ∧
        ∀ j : Fin rawRows.length, j < idx →
          (∀ rawPart ∈ rawRows[j.1], rawPart.Nodup) →
          rawRows[j.1].map List.toFinset ≠ rawRows[idx.1].map List.toFinset := by
  rw [← Bool.not_eq_true, isDegenerateGenRow_eq_true_iff]; push Not; rfl

/-- Extracts the list of valid simple general hyperedges from `rawRows` by retaining all
non-degenerate candidate rows in order and converting each raw part via `List.toFinset`. -/
def nonDegenerateGenRows {V : Type*} [DecidableEq V]
    (rawRows : List (List (List V))) : List (List (Finset V)) :=
  ((List.finRange rawRows.length).filter fun idx ↦ !isDegenerateGenRow rawRows idx).map
    fun idx ↦ rawRows[idx.1].map List.toFinset
/-- Definitional unfolding of `nonDegenerateGenRows`. -/
lemma nonDegenerateGenRows_def {V : Type*} [DecidableEq V] (rawRows : List (List (List V))) :
    nonDegenerateGenRows rawRows =
      ((List.finRange rawRows.length).filter fun idx ↦ !isDegenerateGenRow rawRows idx).map
        fun idx ↦ rawRows[idx.1].map List.toFinset := by rfl
private lemma pairwise_lt_finRange (n : ℕ) : (List.finRange n).Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]; intro i j _ _ hlt; simpa using hlt
/-- Removing degenerate candidate rows produces a duplicate-free list of hyperedges. -/
theorem nodup_nonDegenerateGenRows {V : Type*} [DecidableEq V] (rawRows : List (List (List V))) :
    (nonDegenerateGenRows rawRows).Nodup := by
  rw [nonDegenerateGenRows_def, List.Nodup, List.pairwise_map]
  refine List.Pairwise.imp_of_mem ?_ ((pairwise_lt_finRange rawRows.length).filter _)
  intro idx₁ idx₂ h₁ h₂ h12
  rw [List.mem_filter, Bool.not_eq_true', isDegenerateGenRow_eq_false_iff] at h₁ h₂
  exact h₂.2.2.2 idx₁ h12 h₁.2.1
/-- Every hyperedge in `nonDegenerateGenRows rawRows` is part-disjoint. -/
theorem isPartDisjoint_of_mem_nonDegenerateGenRows {V : Type*} [DecidableEq V]
    {rawRows : List (List (List V))} {e : List (Finset V)}
    (he : e ∈ nonDegenerateGenRows rawRows) : IsPartDisjoint e := by
  rw [nonDegenerateGenRows_def, List.mem_map] at he; rcases he with ⟨idx, hidx, rfl⟩
  rw [List.mem_filter, Bool.not_eq_true', isDegenerateGenRow_eq_false_iff] at hidx; exact hidx.2.2.1
/-- When no candidate row in `rawRows` is degenerate, `nonDegenerateGenRows rawRows` converts
every row of `rawRows` without dropping any row. -/
theorem nonDegenerateGenRows_eq_map_of_forall_false {V : Type*} [DecidableEq V]
    {rawRows : List (List (List V))}
    (hno : ∀ idx : Fin rawRows.length, isDegenerateGenRow rawRows idx = false) :
    nonDegenerateGenRows rawRows = rawRows.map (·.map List.toFinset) := by
  rw [nonDegenerateGenRows_def, List.filter_eq_self.mpr fun idx _ ↦ by simp [hno idx]]
  exact List.ext_getElem (by simp) fun _ _ _ ↦ by simp

/-- Exact membership characterization of `nonDegenerateGenRows rawRows`: a hyperedge `e` belongs
to `nonDegenerateGenRows rawRows` if and only if some raw row in `rawRows` has duplicate-free parts,
converts to a part-disjoint hyperedge, and maps to `e` via `List.toFinset`. -/
theorem mem_nonDegenerateGenRows_iff {V : Type*} [DecidableEq V]
    {rawRows : List (List (List V))} {e : List (Finset V)} :
    e ∈ nonDegenerateGenRows rawRows ↔
      ∃ rawEdge ∈ rawRows, (∀ rawPart ∈ rawEdge, rawPart.Nodup) ∧
        IsPartDisjoint (rawEdge.map List.toFinset) ∧ rawEdge.map List.toFinset = e := by
  constructor
  · intro he
    rw [nonDegenerateGenRows_def, List.mem_map] at he
    rcases he with ⟨idx, hidx, rfl⟩
    rw [List.mem_filter, Bool.not_eq_true', isDegenerateGenRow_eq_false_iff] at hidx
    exact ⟨rawRows[idx.1], List.getElem_mem idx.2, hidx.2.1, hidx.2.2.1, rfl⟩
  · rintro ⟨rawEdge, hmem, hnod, hdisj, rfl⟩
    rcases List.mem_iff_getElem.mp hmem with ⟨i, hi, rfl⟩
    classical
    have hex : ∃ n : ℕ, ∃ hn : n < rawRows.length,
        (∀ rawPart ∈ rawRows[n], rawPart.Nodup) ∧
        IsPartDisjoint (rawRows[n].map List.toFinset) ∧
        rawRows[n].map List.toFinset = rawRows[i].map List.toFinset :=
      ⟨i, hi, hnod, hdisj, rfl⟩
    let m := Nat.find hex
    obtain ⟨hm_lt, hm_nod, hm_disj, hm_eq⟩ := Nat.find_spec hex
    rw [nonDegenerateGenRows_def, List.mem_map]
    refine ⟨⟨m, hm_lt⟩, ?_, hm_eq⟩
    rw [List.mem_filter, Bool.not_eq_true', isDegenerateGenRow_eq_false_iff]
    refine ⟨List.mem_finRange _, hm_nod, hm_disj, fun j hj hjn heq ↦ ?_⟩
    exact Nat.find_min hex hj ⟨j.2, hjn, by rw [heq]; exact hm_disj, heq.trans hm_eq⟩

/-- Concrete heterogeneous-part-size regression witness: an earlier degenerate row
`[[0, 0], [2]]` with a repeated vertex in its first part collapses under `List.toFinset` to
`[{0}, {2}]`, yet does not falsely mark the distinct valid later row `[[0], [2]]` as a duplicate. -/
theorem isDegenerateGenRow_heterogeneous_no_false_collision :
    let rawRows : List (List (List (Fin 4))) := [[[0, 0], [2]], [[0], [2]], [[1], [3]]]
    isDegenerateGenRow rawRows ⟨0, by decide⟩ = true ∧
      isDegenerateGenRow rawRows ⟨1, by decide⟩ = false ∧
      nonDegenerateGenRows rawRows = [[{0}, {2}], [{1}, {3}]] := by
  decide

/-- Structural invariant relating a raw breadth-`k` candidate table `rawRows` to original
breadth-`k` hyperedges `rows`: row count, breadth `k`, exact positional part lengths, and exact
positional vertex multisets `genPartPool rows k hreg i`. -/
structure IsValidRawTier {V : Type*} (rows : List (List (Finset V))) (k : ℕ)
    (hreg : ∀ e ∈ rows, e.length = k) (rawRows : List (List (List V))) : Prop where
  /-- Number of candidate rows equals `rows.length`. -/
  length_eq : rawRows.length = rows.length
  /-- Every candidate row has breadth `k`. -/
  row_length : ∀ rawEdge ∈ rawRows, rawEdge.length = k
  /-- Each candidate part `(j, i)` has exact length `(rows[j][i]).card`. -/
  part_length : ∀ (j : Fin rawRows.length) (i : Fin k),
    ((rawRows[j.1]'j.2)[i.1]'(by rw [row_length _ (List.getElem_mem j.2)]; exact i.2)).length =
      ((rows[j.1]'(length_eq ▸ j.2))[i.1]'
        (by rw [hreg _ (List.getElem_mem (length_eq ▸ j.2))]; exact i.2)).card
  /-- Flattening column `i` across all candidate rows recovers `genPartPool rows k hreg i`. -/
  col_pool : ∀ i : Fin k,
    (((List.ofFn fun j : Fin rawRows.length ↦
      (rawRows[j.1]'j.2)[i.1]'
        (by rw [row_length _ (List.getElem_mem j.2)]; exact i.2)).flatten :
        List V) : Multiset V) = genPartPool rows k hreg i

private lemma getElem_of_eq_list {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂) {j : ℕ}
    (hj₁ : j < l₁.length) (hj₂ : j < l₂.length) : l₁[j]'hj₁ = l₂[j]'hj₂ := by subst h; rfl

/-- `genShuffleRawRows rows k hreg perms` satisfies `IsValidRawTier rows k hreg`. -/
theorem isValidRawTier_genShuffleRawRows {V : Type*} (rows : List (List (Finset V))) (k : ℕ)
    (hreg : ∀ e ∈ rows, e.length = k)
    (perms : ∀ i : Fin k, Equiv.Perm (Fin (genPartPool rows k hreg i).card)) :
    IsValidRawTier rows k hreg (genShuffleRawRows rows k hreg perms) where
  length_eq := by rw [genShuffleRawRows_def]; exact List.length_ofFn
  row_length _ hmem := by
    rw [genShuffleRawRows_def] at hmem; rcases List.mem_ofFn.mp hmem with ⟨_, rfl⟩
    exact List.length_ofFn
  part_length j i := by
    have hj : j.1 < rows.length := by simpa [genShuffleRawRows_def] using j.2
    simp only [genShuffleRawRows_def, List.getElem_ofFn]
    have heq := getElem_of_eq_list (map_length_genRawPartColumn rows k hreg i (perms i))
      (j := j.1) (by simpa using hj) (by simpa using hj)
    simp only [List.getElem_map, getElem_genPartSizes] at heq; exact heq
  col_pool i := by
    have hcol : (List.ofFn fun j : Fin (genShuffleRawRows rows k hreg perms).length ↦
        ((genShuffleRawRows rows k hreg perms)[j.1]'j.2)[i.1]'(by simp [genShuffleRawRows_def])) =
        genRawPartColumn rows k hreg i (perms i) :=
      List.ext_getElem (by simp [genShuffleRawRows_def]) fun _ _ _ ↦ by simp [genShuffleRawRows_def]
    rw [hcol, coe_flatten_genRawPartColumn]

/-- For any non-degenerate candidate index `idx`, converting `rawRows[idx]` via `List.toFinset`
produces a part-disjoint hyperedge of breadth `k` whose `i`-th part has exact cardinality
`(rows[idx][i]).card`. -/
theorem nonDegenerate_row_properties {V : Type*} [DecidableEq V]
    {rows : List (List (Finset V))} {k : ℕ} {hreg : ∀ e ∈ rows, e.length = k}
    {rawRows : List (List (List V))} (htier : IsValidRawTier rows k hreg rawRows)
    {idx : Fin rawRows.length} (hnd : isDegenerateGenRow rawRows idx = false) :
    (rawRows[idx.1].map List.toFinset).length = k ∧
      IsPartDisjoint (rawRows[idx.1].map List.toFinset) ∧
      (rawRows[idx.1].map List.toFinset).map Finset.card =
        (rows[idx.1]'(htier.length_eq ▸ idx.2)).map Finset.card := by
  rw [isDegenerateGenRow_eq_false_iff] at hnd
  have hlen_raw : rawRows[idx.1].length = k := htier.row_length _ (List.getElem_mem idx.2)
  have hlen_orig : (rows[idx.1]'(htier.length_eq ▸ idx.2)).length = k :=
    hreg _ (List.getElem_mem (htier.length_eq ▸ idx.2))
  refine ⟨by simp [hlen_raw], hnd.2.1, List.ext_getElem (by simp [hlen_raw, hlen_orig])
    fun i hi₁ _ ↦ ?_⟩
  have hnod : (rawRows[idx.1][i]'(by simp only [List.length_map] at hi₁; omega)).Nodup :=
    hnd.1 _ (List.getElem_mem (by simp only [List.length_map] at hi₁; omega))
  simp only [List.getElem_map, List.toFinset_card_of_nodup hnod]
  exact htier.part_length idx ⟨i, by simpa [hlen_raw] using hi₁⟩

private def restrictFinList {N : ℕ} (L : ℕ) (l : List (Fin N)) : List (Fin L) :=
  l.filterMap fun x ↦ if h : x.1 < L then some ⟨x.1, h⟩ else none

private lemma coe_restrictFinList_perm {N L : ℕ} (hL : L ≤ N) (π : Equiv.Perm (Fin N)) :
    ((restrictFinList L ((List.finRange N).map π) : List (Fin L)) : Multiset (Fin L)) =
      ((List.finRange L : List (Fin L)) : Multiset (Fin L)) := by
  have hnod : (restrictFinList L ((List.finRange N).map π)).Nodup :=
    ((List.nodup_finRange N).map π.injective).filterMap fun a b _ ha hb ↦ by
      by_cases h₁ : a.1 < L <;> by_cases h₂ : b.1 < L <;> simp [h₁, h₂, Fin.ext_iff] at ha hb
      exact Fin.ext (ha.trans hb.symm)
  rw [Multiset.Nodup.ext (Multiset.coe_nodup.mpr hnod)
    (Multiset.coe_nodup.mpr (List.nodup_finRange L))]
  intro y; simp only [Multiset.mem_coe, restrictFinList, List.mem_filterMap, List.mem_map,
    List.mem_finRange, true_and]
  exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨⟨y.1, lt_of_lt_of_le y.2 hL⟩,
    ⟨π.symm ⟨y.1, lt_of_lt_of_le y.2 hL⟩, π.apply_symm_apply _⟩, by simp [y.2]⟩⟩

private def permuteSubList {V : Type*} (xs : List V) {N : ℕ} (π : Equiv.Perm (Fin N)) : List V :=
  (restrictFinList xs.length ((List.finRange N).map π)).map fun idx ↦ xs[idx.1]'idx.2

private lemma length_permuteSubList {V : Type*} {xs : List V} {N : ℕ} (hL : xs.length ≤ N)
    (π : Equiv.Perm (Fin N)) : (permuteSubList xs π).length = xs.length := by
  simpa [permuteSubList] using congrArg Multiset.card (coe_restrictFinList_perm hL π)

private lemma coe_permuteSubList {V : Type*} {xs : List V} {N : ℕ} (hL : xs.length ≤ N)
    (π : Equiv.Perm (Fin N)) :
    ((permuteSubList xs π : List V) : Multiset V) = (xs : Multiset V) := by
  have hid : ((List.finRange xs.length).map fun idx : Fin xs.length ↦ xs[idx.1]'idx.2) = xs := by
    rw [← List.ofFn_eq_map]; exact List.ofFn_getElem
  conv_rhs => rw [← hid]
  rw [permuteSubList, ← Multiset.map_coe, ← Multiset.map_coe, coe_restrictFinList_perm hL π]

private lemma coe_flatten_eq_sum_map {V : Type*} (ls : List (List V)) :
    ((ls.flatten : List V) : Multiset V) = (ls.map fun l : List V ↦ (l : Multiset V)).sum := by
  induction ls with | nil => simp | cons _ _ ih => simp [← ih, ← Multiset.coe_add]

private lemma coe_eq_filter_add_filter_not {α : Type*} (l : List α) (p : α → Bool) :
    (l : Multiset α) = (l.filter p : Multiset α) + (l.filter (fun x ↦ !p x) : Multiset α) := by
  induction l with
  | nil => simp | cons x _ ih => cases hx : p x <;> simp [hx, ← Multiset.cons_coe, ih]

private def rerollRawColumn {V : Type*} (col : List (List V)) (degIndices : List (Fin col.length))
    {N : ℕ} (π : Equiv.Perm (Fin N)) : List (List V) :=
  let degParts := degIndices.map fun idx ↦ col[idx.1]'idx.2
  let newDeg := genSplitSlices (degParts.map List.length) (permuteSubList degParts.flatten π)
  List.ofFn fun idx : Fin col.length ↦ if hmem : idx ∈ degIndices then
    newDeg[degIndices.idxOf idx]'(by
      simpa [newDeg, degParts] using List.idxOf_lt_length_iff.mpr hmem)
  else col[idx.1]'idx.2

private lemma getElem_length_rerollRawColumn {V : Type*} (col : List (List V))
    (degIndices : List (Fin col.length)) {N : ℕ}
    (hle : (degIndices.map fun idx ↦ col[idx.1]'idx.2).flatten.length ≤ N)
    (π : Equiv.Perm (Fin N)) (j : Fin col.length) :
    ((rerollRawColumn col degIndices π)[j.1]'(by simp [rerollRawColumn])).length =
      (col[j.1]'j.2).length := by
  simp only [rerollRawColumn, List.getElem_ofFn]; split_ifs with hmem
  · set degParts := degIndices.map fun idx ↦ col[idx.1]'idx.2
    have hmap : (genSplitSlices (degParts.map List.length)
        (permuteSubList degParts.flatten π)).map List.length = degParts.map List.length :=
      map_length_genSplitSlices (by rw [length_permuteSubList hle, List.length_flatten])
    have hd : degIndices.idxOf j < degIndices.length := List.idxOf_lt_length_iff.mpr hmem
    have heq := getElem_of_eq_list hmap (by simpa [degParts] using hd)
      (by simpa [degParts] using hd)
    simp only [List.getElem_map, degParts, List.getElem_idxOf hd] at heq; exact heq
  · rfl

private lemma coe_flatten_rerollRawColumn {V : Type*} (col : List (List V))
    (p : Fin col.length → Bool) {N : ℕ}
    (hle : (((List.finRange col.length).filter (fun idx ↦ p idx)).map
      fun idx ↦ col[idx.1]'idx.2).flatten.length ≤ N) (π : Equiv.Perm (Fin N)) :
    (((rerollRawColumn col ((List.finRange col.length).filter (fun idx ↦ p idx)) π).flatten :
      List V) : Multiset V) = ((col.flatten : List V) : Multiset V) := by
  set degIdx := (List.finRange col.length).filter fun idx ↦ p idx
  set keepIdx := (List.finRange col.length).filter fun idx ↦ !p idx
  have hnod : degIdx.Nodup := (List.nodup_finRange col.length).filter _
  let gNew : Fin col.length → Multiset V := fun idx ↦
    (((rerollRawColumn col degIdx π)[idx.1]'(by simp [rerollRawColumn]) : List V) : Multiset V)
  let gOld : Fin col.length → Multiset V := fun idx ↦ ((col[idx.1]'idx.2 : List V) : Multiset V)
  have hid : List.ofFn (fun idx : Fin col.length ↦ (rerollRawColumn col degIdx π)[idx.1]'
      (by simp [rerollRawColumn])) = rerollRawColumn col degIdx π :=
    List.ext_getElem (by simp [rerollRawColumn]) fun _ _ _ ↦ by simp
  have hnew : (((rerollRawColumn col degIdx π).flatten : List V) : Multiset V) =
      ((List.finRange col.length).map gNew).sum := by
    conv_lhs => rw [← hid, coe_flatten_eq_sum_map, List.ofFn_eq_map, List.map_map]
    rfl
  have hold : ((col.flatten : List V) : Multiset V) =
      ((List.finRange col.length).map gOld).sum := by
    conv_lhs => rw [← List.ofFn_getElem (xs := col), coe_flatten_eq_sum_map, List.ofFn_eq_map,
      List.map_map]
    rfl
  have hsplit : ∀ g : Fin col.length → Multiset V, ((List.finRange col.length).map g).sum =
      (degIdx.map g).sum + (keepIdx.map g).sum := fun g ↦ by
    rw [← Multiset.sum_coe, ← Multiset.map_coe, coe_eq_filter_add_filter_not _ p,
      Multiset.map_add, Multiset.sum_add, Multiset.map_coe, Multiset.map_coe,
      Multiset.sum_coe, Multiset.sum_coe]
  rw [hnew, hold, hsplit gNew, hsplit gOld]; congr 1
  · set degParts := degIdx.map fun idx ↦ col[idx.1]'idx.2
    set newDeg := genSplitSlices (degParts.map List.length) (permuteSubList degParts.flatten π)
    have hmap : degIdx.map gNew = newDeg.map (fun l : List V ↦ (l : Multiset V)) :=
      List.ext_getElem (by simp [newDeg, degParts]) fun d hd₁ _ ↦ by
        have hd : d < degIdx.length := by simpa using hd₁
        simp only [List.getElem_map, gNew, rerollRawColumn, List.getElem_ofFn, Fin.eta]
        rw [dite_eq_left (List.getElem_mem hd)]
        simp [newDeg, degParts, List.Nodup.idxOf_getElem hnod d hd]
    rw [hmap, ← coe_flatten_eq_sum_map,
      flatten_genSplitSlices (by rw [length_permuteSubList hle, List.length_flatten]),
      coe_permuteSubList hle, coe_flatten_eq_sum_map]; simp only [degParts, List.map_map]; rfl
  · congr 1; refine List.map_congr_left fun idx hm ↦ ?_
    have hnot : idx ∉ degIdx := fun hin ↦ by
      have := (List.mem_filter.mp hin).2; have := (List.mem_filter.mp hm).2; simp_all
    simp only [gNew, gOld, rerollRawColumn, List.getElem_ofFn, Fin.eta]; rw [dite_eq_right hnot]

/-- Performs one degenerate-row reroll step on a breadth-`k` candidate table `rawRows`: extracts
the degenerate candidate rows `D^k`, reshuffles each positional pool of `D^k` independently using
`stepPerms`, and splices the reshuffled rows back into the degenerate positions of `rawRows`. -/
def genRerollStep {V : Type*} [DecidableEq V] (rawRows : List (List (List V))) (k : ℕ)
    (N : Fin k → ℕ) (stepPerms : ∀ i : Fin k, Equiv.Perm (Fin (N i))) : List (List (List V)) :=
  let colOld : Fin k → List (List V) := fun i ↦
    List.ofFn fun idx : Fin rawRows.length ↦ (rawRows[idx.1]'idx.2).getD i.1 []
  let colNew : Fin k → List (List V) := fun i ↦
    rerollRawColumn (colOld i) ((List.finRange (colOld i).length).filter fun idx ↦
      isDegenerateGenRow rawRows ⟨idx.1, by simpa [colOld] using idx.2⟩) (stepPerms i)
  List.ofFn fun j : Fin rawRows.length ↦
    List.ofFn fun i : Fin k ↦ (colNew i)[j.1]'(by simp [colNew, colOld, rerollRawColumn])

private lemma getD_eq_getElem {α : Type*} (l : List α) (i : ℕ) (d : α) (hi : i < l.length) :
    l.getD i d = l[i]'hi := by simp [List.getD, hi]

/-- If every row in `rawRows` has length `k` and no row is degenerate, `genRerollStep` leaves
`rawRows` unchanged. -/
theorem genRerollStep_eq_self_of_forall_false {V : Type*} [DecidableEq V]
    {rawRows : List (List (List V))} {k : ℕ} (hrow : ∀ r ∈ rawRows, r.length = k)
    {N : Fin k → ℕ} (stepPerms : ∀ i : Fin k, Equiv.Perm (Fin (N i)))
    (hno : ∀ idx : Fin rawRows.length, isDegenerateGenRow rawRows idx = false) :
    genRerollStep rawRows k N stepPerms = rawRows := by
  refine List.ext_getElem (by simp [genRerollStep]) fun j _ hj₂ ↦
    List.ext_getElem (by simp [genRerollStep, hrow _ (List.getElem_mem hj₂)]) fun i _ hi₂ ↦ ?_
  simp only [genRerollStep, List.getElem_ofFn, rerollRawColumn]; split_ifs with hmem
  · have := (List.mem_filter.mp hmem).2; simp [hno ⟨j, hj₂⟩] at this
  · simp [hi₂]

/-- `genRerollStep` preserves `IsValidRawTier rows k hreg` whenever `N i` equals
`(genPartPool rows k hreg i).card`. -/
theorem isValidRawTier_genRerollStep {V : Type*} [DecidableEq V]
    {rows : List (List (Finset V))} {k : ℕ} {hreg : ∀ e ∈ rows, e.length = k}
    {rawRows : List (List (List V))} (htier : IsValidRawTier rows k hreg rawRows)
    (stepPerms : ∀ i : Fin k, Equiv.Perm (Fin (genPartPool rows k hreg i).card)) :
    IsValidRawTier rows k hreg
      (genRerollStep rawRows k (fun i ↦ (genPartPool rows k hreg i).card) stepPerms) := by
  let colOld : Fin k → List (List V) := fun i ↦
    List.ofFn fun idx : Fin rawRows.length ↦ (rawRows[idx.1]'idx.2).getD i.1 []
  have hcolOld : ∀ i : Fin k, colOld i = List.ofFn fun idx : Fin rawRows.length ↦
      (rawRows[idx.1]'idx.2)[i.1]'
        (by rw [htier.row_length _ (List.getElem_mem idx.2)]; exact i.2) :=
    fun i ↦ List.ext_getElem (by simp [colOld]) fun _ _ _ ↦ by
      simp only [colOld, List.getElem_ofFn]
      exact getD_eq_getElem _ _ _ (by rw [htier.row_length _ (List.getElem_mem _)]; exact i.2)
  have hdeg_le : ∀ i : Fin k, ((((List.finRange (colOld i).length).filter fun idx ↦
      isDegenerateGenRow rawRows ⟨idx.1, by simpa [colOld] using idx.2⟩).map
        fun idx ↦ (colOld i)[idx.1]'idx.2)).flatten.length ≤
      (genPartPool rows k hreg i).card := fun i ↦ by
    rw [show (genPartPool rows k hreg i).card = (colOld i).flatten.length by
      rw [hcolOld i, ← Multiset.coe_card, htier.col_pool i]]
    have hid : ((List.finRange (colOld i).length).map fun idx ↦ (colOld i)[idx.1]'idx.2) =
        colOld i := by rw [← List.ofFn_eq_map]; exact List.ofFn_getElem
    have hsub : ((((List.finRange (colOld i).length).filter fun idx ↦
        isDegenerateGenRow rawRows ⟨idx.1, by simpa [colOld] using idx.2⟩).map
        fun idx ↦ (colOld i)[idx.1]'idx.2)).Sublist (colOld i) := by
      (conv_rhs => rw [← hid]); exact List.filter_sublist.map _
    exact hsub.flatten.length_le
  refine
    { length_eq := List.length_ofFn.trans htier.length_eq
      row_length := fun _ hmem ↦ by
        rcases List.mem_ofFn.mp hmem with ⟨_, rfl⟩; exact List.length_ofFn
      part_length := fun j i ↦ ?_, col_pool := fun i ↦ ?_ }
  · have hj_raw : j.1 < rawRows.length := by simpa [genRerollStep] using j.2
    simp only [genRerollStep, List.getElem_ofFn]
    refine (getElem_length_rerollRawColumn (colOld i) _ (hdeg_le i) (stepPerms i)
      ⟨j.1, by simp [colOld, hj_raw]⟩).trans ?_
    simp only [colOld, List.getElem_ofFn]
    rw [getD_eq_getElem _ _ _ (by rw [htier.row_length _ (List.getElem_mem hj_raw)]; exact i.2)]
    exact htier.part_length ⟨j.1, hj_raw⟩ i
  · have hcol_new : (List.ofFn fun j : Fin (genRerollStep rawRows k
        (fun i ↦ (genPartPool rows k hreg i).card) stepPerms).length ↦
        ((genRerollStep rawRows k (fun i ↦ (genPartPool rows k hreg i).card)
          stepPerms)[j.1]'j.2)[i.1]'(by simp [genRerollStep])) =
        rerollRawColumn (colOld i) ((List.finRange (colOld i).length).filter fun idx ↦
          isDegenerateGenRow rawRows ⟨idx.1, by simpa [colOld] using idx.2⟩) (stepPerms i) :=
      List.ext_getElem (by simp [genRerollStep, rerollRawColumn, colOld]) fun _ _ _ ↦ by
        simp [genRerollStep, colOld]
    rw [hcol_new, coe_flatten_rerollRawColumn (colOld i) _ (hdeg_le i) (stepPerms i),
      hcolOld i, htier.col_pool i]

/-- Runs `r` rounds of `genRerollStep` starting from an initial raw candidate table `rawRows`. -/
def genAlgorithmLoop {V : Type*} [DecidableEq V] {rows : List (List (Finset V))} {k : ℕ}
    {hreg : ∀ e ∈ rows, e.length = k} :
    ∀ (r : ℕ) (rawRows : List (List (List V))), IsValidRawTier rows k hreg rawRows →
      (Fin r → ∀ i : Fin k, Equiv.Perm (Fin (genPartPool rows k hreg i).card)) →
      {out : List (List (List V)) // IsValidRawTier rows k hreg out}
  | 0, rawRows, htier, _ => ⟨rawRows, htier⟩
  | r + 1, rawRows, htier, rerollPerms => genAlgorithmLoop r
      (genRerollStep rawRows k (fun i ↦ (genPartPool rows k hreg i).card) (rerollPerms 0))
      (isValidRawTier_genRerollStep htier (rerollPerms 0)) (fun t ↦ rerollPerms t.succ)

/-- With `r = 0` rerolls, `genAlgorithmLoop` returns the initial candidate table unchanged. -/
@[simp] lemma genAlgorithmLoop_zero {V : Type*} [DecidableEq V] {rows : List (List (Finset V))}
    {k : ℕ} {hreg : ∀ e ∈ rows, e.length = k} (rawRows : List (List (List V)))
    (htier : IsValidRawTier rows k hreg rawRows)
    (rerollPerms : Fin 0 → ∀ i : Fin k, Equiv.Perm (Fin (genPartPool rows k hreg i).card)) :
    (genAlgorithmLoop 0 rawRows htier rerollPerms).1 = rawRows := by rfl

/-- Executes the breadth-`k` tier procedure (`1` shuffle + `r` rerolls) before deleting
remaining degenerate rows. -/
noncomputable def genShuffleTierRaw {V : Type*} [DecidableEq V] (rows : List (List (Finset V)))
    (k : ℕ) (hreg : ∀ e ∈ rows, e.length = k) (r : ℕ)
    (roundPerms : Fin (r + 1) → ∀ i : Fin k, Equiv.Perm (Fin (genPartPool rows k hreg i).card)) :
    List (List (List V)) :=
  (genAlgorithmLoop r (genShuffleRawRows rows k hreg (roundPerms 0))
    (isValidRawTier_genShuffleRawRows rows k hreg (roundPerms 0)) (fun t ↦ roundPerms t.succ)).1
/-- Definitional unfolding of `genShuffleTierRaw`. -/
lemma genShuffleTierRaw_def {V : Type*} [DecidableEq V] (rows : List (List (Finset V)))
    (k : ℕ) (hreg : ∀ e ∈ rows, e.length = k) (r : ℕ)
    (roundPerms : Fin (r + 1) → ∀ i : Fin k, Equiv.Perm (Fin (genPartPool rows k hreg i).card)) :
    genShuffleTierRaw rows k hreg r roundPerms = (genAlgorithmLoop r
      (genShuffleRawRows rows k hreg (roundPerms 0)) (isValidRawTier_genShuffleRawRows rows k hreg
        (roundPerms 0)) (fun t ↦ roundPerms t.succ)).1 := by rfl

/-- With `r = 0` rerolls, `genShuffleTierRaw` equals `genShuffleRawRows rows k hreg (roundPerms 0)`.
-/
@[simp] lemma genShuffleTierRaw_zero {V : Type*} [DecidableEq V] (rows : List (List (Finset V)))
    (k : ℕ) (hreg : ∀ e ∈ rows, e.length = k)
    (roundPerms : Fin 1 → ∀ i : Fin k, Equiv.Perm (Fin (genPartPool rows k hreg i).card)) :
    genShuffleTierRaw rows k hreg 0 roundPerms =
      genShuffleRawRows rows k hreg (roundPerms 0) := by
  rw [genShuffleTierRaw_def, genAlgorithmLoop_zero]

/-- `genShuffleTierRaw` satisfies `IsValidRawTier rows k hreg` for all reroll counts `r`. -/
theorem isValidRawTier_genShuffleTierRaw {V : Type*} [DecidableEq V]
    (rows : List (List (Finset V))) (k : ℕ) (hreg : ∀ e ∈ rows, e.length = k) (r : ℕ)
    (roundPerms : Fin (r + 1) → ∀ i : Fin k, Equiv.Perm (Fin (genPartPool rows k hreg i).card)) :
    IsValidRawTier rows k hreg (genShuffleTierRaw rows k hreg r roundPerms) := by
  rw [genShuffleTierRaw_def]
  exact (genAlgorithmLoop r (genShuffleRawRows rows k hreg (roundPerms 0))
    (isValidRawTier_genShuffleRawRows rows k hreg (roundPerms 0)) (fun t ↦ roundPerms t.succ)).2

/-- Executes the breadth-`k` general configuration model tier procedure (`1` initial shuffle,
`r` rerolls, and deletion of remaining degenerate rows). -/
noncomputable def genShuffleTier {V : Type*} [DecidableEq V] (rows : List (List (Finset V)))
    (k : ℕ) (hreg : ∀ e ∈ rows, e.length = k) (r : ℕ)
    (roundPerms : Fin (r + 1) → ∀ i : Fin k, Equiv.Perm (Fin (genPartPool rows k hreg i).card)) :
    List (List (Finset V)) :=
  nonDegenerateGenRows (genShuffleTierRaw rows k hreg r roundPerms)
/-- Definitional unfolding of `genShuffleTier`. -/
lemma genShuffleTier_def {V : Type*} [DecidableEq V] (rows : List (List (Finset V))) (k : ℕ)
    (hreg : ∀ e ∈ rows, e.length = k) (r : ℕ)
    (roundPerms : Fin (r + 1) → ∀ i : Fin k, Equiv.Perm (Fin (genPartPool rows k hreg i).card)) :
    genShuffleTier rows k hreg r roundPerms =
      nonDegenerateGenRows (genShuffleTierRaw rows k hreg r roundPerms) := by rfl

/-- Canonical list ordering of `H.kEdges k`. -/
noncomputable def genKEdgeRows {V : Type*} (H : GeneralDirectedHypergraph V) (k : ℕ) :
    List (List (Finset V)) := (H.kEdges k).toList
/-- Definitional unfolding of `genKEdgeRows`. -/
lemma genKEdgeRows_def {V : Type*} (H : GeneralDirectedHypergraph V) (k : ℕ) :
    genKEdgeRows H k = (H.kEdges k).toList := by rfl
/-- Multiset coercion of `genKEdgeRows H k` equals `H.kEdges k`. -/
@[simp] lemma coe_genKEdgeRows {V : Type*} (H : GeneralDirectedHypergraph V) (k : ℕ) :
    ((genKEdgeRows H k : List (List (Finset V))) : Multiset (List (Finset V))) = H.kEdges k := by
  rw [genKEdgeRows_def]; exact Multiset.coe_toList _
/-- Length of `genKEdgeRows H k` equals `(H.kEdges k).card`. -/
@[simp, grind =] lemma length_genKEdgeRows {V : Type*} (H : GeneralDirectedHypergraph V) (k : ℕ) :
    (genKEdgeRows H k).length = (H.kEdges k).card := by
  rw [genKEdgeRows_def]; exact Multiset.length_toList _
/-- Every hyperedge in `genKEdgeRows H k` has breadth `k`. -/
lemma genKEdgeRows_length {V : Type*} (H : GeneralDirectedHypergraph V) (k : ℕ) :
    ∀ e ∈ genKEdgeRows H k, e.length = k := fun _ he ↦
  (GeneralDirectedHypergraph.mem_kEdges.mp (Multiset.mem_toList.mp (genKEdgeRows_def H k ▸ he))).2

/-- Sample space of `(r + 1)`-round breadth-tiered part-pool permutations for the general
configuration model on `H` across all breadths `1 ≤ k ≤ H.bmax` and positions `i : Fin k`. -/
abbrev GenCMShuffleSpace {V : Type*} (H : GeneralDirectedHypergraph V) (r : ℕ) : Type :=
  Fin (r + 1) → ∀ b : Fin H.bmax, ∀ i : Fin (b.1 + 1),
    Equiv.Perm (Fin (genPartPool (genKEdgeRows H (b.1 + 1)) (b.1 + 1)
      (genKEdgeRows_length H (b.1 + 1)) i).card)
/-- Identity-permutation basepoint inhabiting `GenCMShuffleSpace H r`. -/
instance instInhabitedGenCMShuffleSpace {V : Type*} (H : GeneralDirectedHypergraph V) (r : ℕ) :
    Inhabited (GenCMShuffleSpace H r) := ⟨fun _ _ _ ↦ Equiv.refl _⟩
/-- Discrete measurable space on `GenCMShuffleSpace H r`. -/
instance instMeasurableSpaceGenCMShuffleSpace {V : Type*} (H : GeneralDirectedHypergraph V)
    (r : ℕ) : MeasurableSpace (GenCMShuffleSpace H r) := ⊤
/-- Discrete measurable singletons on `GenCMShuffleSpace H r`. -/
instance instDiscreteMeasurableSpaceGenCMShuffleSpace {V : Type*}
    (H : GeneralDirectedHypergraph V) (r : ℕ) :
    DiscreteMeasurableSpace (GenCMShuffleSpace H r) := ⟨fun _ ↦ trivial⟩

private lemma mem_list_sum_multiset {V : Type*} {ms : List (Multiset V)} {v : V} :
    v ∈ ms.sum ↔ ∃ m ∈ ms, v ∈ m := by
  induction ms with | nil => simp | cons _ _ ih => simp [ih]

private lemma valid_shuffled_edge {V : Type*} [DecidableEq V] {H : GeneralDirectedHypergraph V}
    {k : ℕ} {rawRows : List (List (List V))}
    (htier : IsValidRawTier (genKEdgeRows H k) k (genKEdgeRows_length H k) rawRows)
    {e : List (Finset V)} (he : e ∈ nonDegenerateGenRows rawRows) :
    e.length = k ∧ 1 ≤ e.length ∧ (∀ p ∈ e, p.Nonempty) ∧ (∀ p ∈ e, p ⊆ H.verts) ∧
      2 ≤ edgeSize e ∧ IsPartDisjoint e := by
  rw [nonDegenerateGenRows_def, List.mem_map] at he; rcases he with ⟨idx, hidx, rfl⟩
  rw [List.mem_filter, Bool.not_eq_true'] at hidx
  have hprops := nonDegenerate_row_properties htier hidx.2
  have hidx_orig : idx.1 < (genKEdgeRows H k).length := htier.length_eq ▸ idx.2
  set eOrig := (genKEdgeRows H k)[idx.1]'hidx_orig
  have horig_mem : eOrig ∈ H.edges := (GeneralDirectedHypergraph.mem_kEdges.mp
    (Multiset.mem_toList.mp (by rw [← genKEdgeRows_def H k]; exact List.getElem_mem hidx_orig))).1
  have h1 : 1 ≤ k := by
    rw [← genKEdgeRows_length H k eOrig (List.getElem_mem hidx_orig)]
    exact H.one_le_breadth eOrig horig_mem
  have hsize_eq : edgeSize (rawRows[idx.1].map List.toFinset) = edgeSize eOrig := by
    rw [edgeSize_def, edgeSize_def, hprops.2.2]
  refine ⟨hprops.1, hprops.1 ▸ h1, fun _ hp ↦ ?_, fun _ hp v hvp ↦ ?_,
    hsize_eq ▸ H.two_le_size eOrig horig_mem, hprops.2.1⟩
  · rcases List.mem_iff_getElem.mp hp with ⟨i, hi, rfl⟩
    have hi_orig : i < eOrig.length := by
      have := hprops.1; have := genKEdgeRows_length H k eOrig (List.getElem_mem hidx_orig); omega
    have hc := getElem_of_eq_list hprops.2.2 (j := i) (by simpa using hi) (by simp [hi_orig])
    simp only [List.getElem_map] at hc; rw [← Finset.card_pos, List.getElem_map, hc]
    exact (H.parts_nonempty eOrig horig_mem _ (List.getElem_mem hi_orig)).card_pos
  · rcases List.mem_iff_getElem.mp hp with ⟨i, hi, rfl⟩
    simp only [List.getElem_map, List.mem_toFinset] at hvp
    have hik : i < k := by simpa [hprops.1] using hi
    have hv_pool : v ∈ genPartPool (genKEdgeRows H k) k (genKEdgeRows_length H k) ⟨i, hik⟩ := by
      rw [← htier.col_pool ⟨i, hik⟩]
      exact Multiset.mem_coe.mpr (List.mem_flatten.mpr ⟨(rawRows[idx.1]'idx.2)[i]'
        (by rw [htier.row_length _ (List.getElem_mem idx.2)]; exact hik),
        List.mem_ofFn.mpr ⟨idx, rfl⟩, hvp⟩)
    rw [genPartPool_def, mem_list_sum_multiset] at hv_pool; rcases hv_pool with ⟨_, hm, hvm⟩
    rcases List.mem_map.mp hm with ⟨_, hq, rfl⟩
    rw [genPartTuple_def, List.mem_map] at hq; rcases hq with ⟨⟨e₂, he₂⟩, _, rfl⟩
    exact H.parts_subset_verts e₂ (GeneralDirectedHypergraph.mem_kEdges.mp
      (Multiset.mem_toList.mp (genKEdgeRows_def H k ▸ he₂))).1 _ (List.getElem_mem _) hvm

/-- Raw candidate table at breadth index `b : Fin H.bmax` (`k = b.1 + 1`) produced by sample `ω`.
-/
noncomputable def genCMRawTier {V : Type*} [DecidableEq V] (H : GeneralDirectedHypergraph V)
    (r : ℕ) (ω : GenCMShuffleSpace H r) (b : Fin H.bmax) : List (List (List V)) :=
  genShuffleTierRaw (genKEdgeRows H (b.1 + 1)) (b.1 + 1) (genKEdgeRows_length H (b.1 + 1)) r
    (fun t ↦ ω t b)
/-- Definitional unfolding of `genCMRawTier`. -/
lemma genCMRawTier_def {V : Type*} [DecidableEq V] (H : GeneralDirectedHypergraph V)
    (r : ℕ) (ω : GenCMShuffleSpace H r) (b : Fin H.bmax) :
    genCMRawTier H r ω b = genShuffleTierRaw (genKEdgeRows H (b.1 + 1)) (b.1 + 1)
      (genKEdgeRows_length H (b.1 + 1)) r (fun t ↦ ω t b) := by rfl

/-- `genCMRawTier` satisfies the structural tier invariant `IsValidRawTier`. -/
theorem isValidRawTier_genCMRawTier {V : Type*} [DecidableEq V]
    (H : GeneralDirectedHypergraph V) (r : ℕ) (ω : GenCMShuffleSpace H r) (b : Fin H.bmax) :
    IsValidRawTier (genKEdgeRows H (b.1 + 1)) (b.1 + 1) (genKEdgeRows_length H (b.1 + 1))
      (genCMRawTier H r ω b) := by
  rw [genCMRawTier_def]; exact isValidRawTier_genShuffleTierRaw _ _ _ _ _

private lemma valid_shuffled_edge_props {V : Type*} [DecidableEq V]
    {H : GeneralDirectedHypergraph V} {r : ℕ} {ω : GenCMShuffleSpace H r} {e : List (Finset V)}
    {b : Fin H.bmax} (heb : e ∈ nonDegenerateGenRows (genCMRawTier H r ω b)) :
    e.length = b.1 + 1 ∧ 1 ≤ e.length ∧ (∀ p ∈ e, p.Nonempty) ∧ (∀ p ∈ e, p ⊆ H.verts) ∧
      2 ≤ edgeSize e ∧ IsPartDisjoint e :=
  valid_shuffled_edge (isValidRawTier_genCMRawTier H r ω b) heb

/-- Assembles the simple general configuration model hypergraph `H^{GCM}` across all breadths
`1 ≤ k ≤ H.bmax` from permutation sample `ω : GenCMShuffleSpace H r`. -/
noncomputable def toGeneralConfigurationModel {V : Type*} [DecidableEq V]
    (H : GeneralDirectedHypergraph V) (r : ℕ) (ω : GenCMShuffleSpace H r) :
    GeneralDirectedHypergraph V where
  verts := H.verts
  edges := ∑ b : Fin H.bmax,
    (nonDegenerateGenRows (genCMRawTier H r ω b) : Multiset (List (Finset V)))
  one_le_breadth _ he :=
    let ⟨_, _, heb⟩ := Multiset.mem_sum.mp he
    (valid_shuffled_edge_props (Multiset.mem_coe.mp heb)).2.1
  parts_nonempty _ he :=
    let ⟨_, _, heb⟩ := Multiset.mem_sum.mp he
    (valid_shuffled_edge_props (Multiset.mem_coe.mp heb)).2.2.1
  parts_subset_verts _ he :=
    let ⟨_, _, heb⟩ := Multiset.mem_sum.mp he
    (valid_shuffled_edge_props (Multiset.mem_coe.mp heb)).2.2.2.1
  two_le_size _ he :=
    let ⟨_, _, heb⟩ := Multiset.mem_sum.mp he
    (valid_shuffled_edge_props (Multiset.mem_coe.mp heb)).2.2.2.2.1

/-- Alias `genCMSample` for `toGeneralConfigurationModel`. -/
noncomputable abbrev genCMSample {V : Type*} [DecidableEq V] (H : GeneralDirectedHypergraph V)
    (r : ℕ) (ω : GenCMShuffleSpace H r) : GeneralDirectedHypergraph V :=
  toGeneralConfigurationModel H r ω
/-- Vertex set of `toGeneralConfigurationModel H r ω` equals `H.verts`. -/
@[simp, grind =] lemma toGeneralConfigurationModel_verts {V : Type*} [DecidableEq V]
    (H : GeneralDirectedHypergraph V) (r : ℕ) (ω : GenCMShuffleSpace H r) :
    (toGeneralConfigurationModel H r ω).verts = H.verts := by rfl
/-- Hyperedge multiset of `toGeneralConfigurationModel H r ω`. -/
@[simp, grind =] lemma toGeneralConfigurationModel_edges {V : Type*} [DecidableEq V]
    (H : GeneralDirectedHypergraph V) (r : ℕ) (ω : GenCMShuffleSpace H r) :
    (toGeneralConfigurationModel H r ω).edges = ∑ b : Fin H.bmax,
      (nonDegenerateGenRows (genCMRawTier H r ω b) : Multiset (List (Finset V))) := by rfl

private lemma nodup_sum_finset {α ι : Type*} {s : Finset ι} {f : ι → Multiset α}
    (hnod : ∀ i ∈ s, (f i).Nodup)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (f i) (f j)) : (∑ i ∈ s, f i).Nodup := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Multiset.nodup_add]
    refine ⟨hnod a (Finset.mem_insert_self a s),
      ih (fun _ hi ↦ hnod _ (Finset.mem_insert_of_mem hi))
        (fun _ hi _ hj ↦ hdisj _ (Finset.mem_insert_of_mem hi) _ (Finset.mem_insert_of_mem hj)), ?_⟩
    rw [Multiset.disjoint_left]; intro _ hxa hxs
    rcases Multiset.mem_sum.mp hxs with ⟨b, hb, hxb⟩
    exact Multiset.disjoint_left.mp (hdisj a (Finset.mem_insert_self a s) b
      (Finset.mem_insert_of_mem hb) fun h ↦ ha (h ▸ hb)) hxa hxb

private lemma multiset_filter_sum {α ι : Type*} (s : Finset ι) (f : ι → Multiset α)
    (p : α → Prop) [DecidablePred p] : (∑ i ∈ s, f i).filter p = ∑ i ∈ s, (f i).filter p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.filter_add, ih]

/-- Every hypergraph produced by `toGeneralConfigurationModel` is simple. -/
theorem isSimple_toGeneralConfigurationModel {V : Type*} [DecidableEq V]
    (H : GeneralDirectedHypergraph V) (r : ℕ) (ω : GenCMShuffleSpace H r) :
    (toGeneralConfigurationModel H r ω).IsSimple := by
  rw [GeneralDirectedHypergraph.isSimple_def, toGeneralConfigurationModel_edges]
  refine ⟨nodup_sum_finset (fun _ _ ↦ Multiset.coe_nodup.mpr (nodup_nonDegenerateGenRows _))
    fun b₁ _ b₂ _ hne ↦ Multiset.disjoint_left.mpr fun {_} he₁ he₂ ↦ hne (Fin.ext (by
      have := (valid_shuffled_edge_props (Multiset.mem_coe.mp he₁)).1
      have := (valid_shuffled_edge_props (Multiset.mem_coe.mp he₂)).1; omega)),
    fun _ he ↦ let ⟨_, _, heb⟩ := Multiset.mem_sum.mp he
      isPartDisjoint_of_mem_nonDegenerateGenRows (Multiset.mem_coe.mp heb)⟩

/-- For `b : Fin H.bmax` (`k = b.1 + 1`), `(toGeneralConfigurationModel H r ω).kEdges (b.1 + 1)`
is the multiset of non-degenerate rows of `genCMRawTier H r ω b`. -/
@[simp] theorem kEdges_toGeneralConfigurationModel_tier {V : Type*} [DecidableEq V]
    (H : GeneralDirectedHypergraph V) (r : ℕ) (ω : GenCMShuffleSpace H r) (b : Fin H.bmax) :
    (toGeneralConfigurationModel H r ω).kEdges (b.1 + 1) =
      (nonDegenerateGenRows (genCMRawTier H r ω b) : Multiset (List (Finset V))) := by
  rw [GeneralDirectedHypergraph.kEdges_def, toGeneralConfigurationModel_edges, multiset_filter_sum]
  refine (Finset.sum_eq_single b (fun b' _ hb' ↦ Multiset.eq_zero_iff_forall_notMem.mpr fun e he ↦
    hb' (Fin.ext (by
      have := (valid_shuffled_edge_props (Multiset.mem_coe.mp (Multiset.mem_filter.mp he).1)).1
      have := (Multiset.mem_filter.mp he).2; omega)))
    fun hb ↦ False.elim (hb (Finset.mem_univ b))).trans (Multiset.filter_eq_self.mpr fun _ he ↦
      (valid_shuffled_edge_props (Multiset.mem_coe.mp he)).1)

private lemma kEdges_eq_zero_of_not_mem_range {V : Type*} (H : GeneralDirectedHypergraph V)
    {k : ℕ} (hk : ¬ (1 ≤ k ∧ k ≤ H.bmax)) : H.kEdges k = 0 :=
  if hk0 : k = 0 then hk0 ▸ H.kEdges_zero else H.kEdges_eq_zero_of_bmax_lt (by omega)

private lemma kEdges_toGeneralConfigurationModel_eq_zero_of_not_mem_range {V : Type*}
    [DecidableEq V] (H : GeneralDirectedHypergraph V) (r : ℕ) (ω : GenCMShuffleSpace H r)
    {k : ℕ} (hk : ¬ (1 ≤ k ∧ k ≤ H.bmax)) :
    (toGeneralConfigurationModel H r ω).kEdges k = 0 := by
  by_cases hk0 : k = 0
  · exact hk0 ▸ (toGeneralConfigurationModel H r ω).kEdges_zero
  · rw [Multiset.eq_zero_iff_forall_notMem]; intro e he
    rcases GeneralDirectedHypergraph.mem_kEdges.mp he with ⟨heE, _⟩
    rw [toGeneralConfigurationModel_edges] at heE
    rcases Multiset.mem_sum.mp heE with ⟨b, _, heb⟩
    have := (valid_shuffled_edge_props (Multiset.mem_coe.mp heb)).1; have := b.2; omega

/-- Predicate stating that breadth `k` has no remaining degenerate candidate rows after `r`
rerolls under sample `ω` (vacuously true when `k = 0` or `H.bmax < k`, where `H.kEdges k = 0`). -/
def NoDegenerateGenTier {V : Type*} [DecidableEq V] (H : GeneralDirectedHypergraph V) (r : ℕ)
    (ω : GenCMShuffleSpace H r) (k : ℕ) : Prop :=
  ∀ (hk1 : 1 ≤ k) (hkb : k ≤ H.bmax),
    let b : Fin H.bmax := ⟨k - 1, by omega⟩
    ∀ idx : Fin (genCMRawTier H r ω b).length,
      isDegenerateGenRow (genCMRawTier H r ω b) idx = false
/-- Characterization of `NoDegenerateGenTier H r ω k`. -/
@[simp] lemma noDegenerateGenTier_iff {V : Type*} [DecidableEq V]
    (H : GeneralDirectedHypergraph V) (r : ℕ) (ω : GenCMShuffleSpace H r) (k : ℕ) :
    NoDegenerateGenTier H r ω k ↔ ∀ (hk1 : 1 ≤ k) (hkb : k ≤ H.bmax),
      let b : Fin H.bmax := ⟨k - 1, by omega⟩
      ∀ idx : Fin (genCMRawTier H r ω b).length,
        isDegenerateGenRow (genCMRawTier H r ω b) idx = false := Iff.rfl

/-- When no degenerate rows remain in breadth `k`, `(toGeneralConfigurationModel H r ω).kEdges k`
has the exact same cardinality as `H.kEdges k`. -/
theorem card_kEdges_toGeneralConfigurationModel_of_no_degenerates {V : Type*} [DecidableEq V]
    {H : GeneralDirectedHypergraph V} {r : ℕ} {ω : GenCMShuffleSpace H r} {k : ℕ}
    (hno : NoDegenerateGenTier H r ω k) :
    ((toGeneralConfigurationModel H r ω).kEdges k).card = (H.kEdges k).card := by
  by_cases hk : 1 ≤ k ∧ k ≤ H.bmax
  · let b : Fin H.bmax := ⟨k - 1, by omega⟩
    rw [show k = b.1 + 1 by dsimp [b]; omega, kEdges_toGeneralConfigurationModel_tier,
      nonDegenerateGenRows_eq_map_of_forall_false (hno hk.1 hk.2),
      Multiset.coe_card, List.length_map]
    exact (isValidRawTier_genCMRawTier H r ω b).length_eq.trans (length_genKEdgeRows H _)
  · simp [kEdges_eq_zero_of_not_mem_range H hk,
      kEdges_toGeneralConfigurationModel_eq_zero_of_not_mem_range H r ω hk]

/-- When no degenerate rows remain in breadth `k`, the multiset of part-size vectors
`e.map Finset.card` across `(toGeneralConfigurationModel H r ω).kEdges k` equals that of
`H.kEdges k`. -/
theorem partSizes_toGeneralConfigurationModel_of_no_degenerates {V : Type*} [DecidableEq V]
    {H : GeneralDirectedHypergraph V} {r : ℕ} {ω : GenCMShuffleSpace H r} {k : ℕ}
    (hno : NoDegenerateGenTier H r ω k) :
    ((toGeneralConfigurationModel H r ω).kEdges k).map (·.map Finset.card) =
      (H.kEdges k).map (·.map Finset.card) := by
  by_cases hk : 1 ≤ k ∧ k ≤ H.bmax
  · let b : Fin H.bmax := ⟨k - 1, by omega⟩
    have htier := isValidRawTier_genCMRawTier H r ω b
    rw [show k = b.1 + 1 by dsimp [b]; omega, kEdges_toGeneralConfigurationModel_tier,
      nonDegenerateGenRows_eq_map_of_forall_false (hno hk.1 hk.2),
      ← coe_genKEdgeRows H (b.1 + 1), Multiset.map_coe, Multiset.map_coe]
    congr 1; rw [List.map_map]
    refine List.ext_getElem (by simpa [b] using htier.length_eq) fun j hj₁ _ ↦ ?_
    simpa [b] using (nonDegenerate_row_properties htier
      (hno hk.1 hk.2 ⟨j, by simpa [b] using hj₁⟩)).2.2
  · simp [kEdges_eq_zero_of_not_mem_range H hk,
      kEdges_toGeneralConfigurationModel_eq_zero_of_not_mem_range H r ω hk]

/-- When no degenerate rows remain in breadth `k`, every positional degree `posDegree k i v` is
preserved exactly by `toGeneralConfigurationModel`. -/
theorem posDegree_toGeneralConfigurationModel_of_no_degenerates {V : Type*} [DecidableEq V]
    {H : GeneralDirectedHypergraph V} {r : ℕ} {ω : GenCMShuffleSpace H r} {k : ℕ}
    (hno : NoDegenerateGenTier H r ω k) (i : ℕ) (v : V) :
    (toGeneralConfigurationModel H r ω).posDegree k i v = H.posDegree k i v := by
  by_cases hi : 1 ≤ i ∧ i ≤ k
  · by_cases hk : 1 ≤ k ∧ k ≤ H.bmax
    · let b : Fin H.bmax := ⟨k - 1, by omega⟩
      let iFin : Fin (b.1 + 1) := ⟨i - 1, by dsimp [b]; omega⟩
      have htier := isValidRawTier_genCMRawTier H r ω b
      set outRows := (genCMRawTier H r ω b).map (·.map List.toFinset)
      have hout_k : (outRows : Multiset (List (Finset V))) =
          (toGeneralConfigurationModel H r ω).kEdges (b.1 + 1) := by
        rw [kEdges_toGeneralConfigurationModel_tier,
          nonDegenerateGenRows_eq_map_of_forall_false (hno hk.1 hk.2)]
      have hout_reg : ∀ e ∈ outRows, e.length = b.1 + 1 := fun _ he ↦ by
        rcases List.mem_map.mp he with ⟨_, hrawE, rfl⟩; simp [htier.row_length _ hrawE]
      rw [show k = b.1 + 1 by dsimp [b]; omega, show i = iFin.1 + 1 by dsimp [iFin]; omega,
        ← count_genPartPool_eq_posDegree hout_k hout_reg iFin v,
        ← count_genPartPool_eq_posDegree (coe_genKEdgeRows H (b.1 + 1))
          (genKEdgeRows_length H (b.1 + 1)) iFin v]
      congr 1; rw [genPartPool_def, ← htier.col_pool iFin, coe_flatten_eq_sum_map]; congr 1
      refine List.ext_getElem (by simp [outRows]) fun j hj₁ _ ↦ ?_
      have hj_raw : j < (genCMRawTier H r ω b).length := by simpa [outRows] using hj₁
      have hnod : ((genCMRawTier H r ω b)[j][iFin.1]'
          (by rw [htier.row_length _ (List.getElem_mem hj_raw)]; exact iFin.2)).Nodup :=
        ((isDegenerateGenRow_eq_false_iff _ _).mp
          (hno hk.1 hk.2 ⟨j, hj_raw⟩)).1 _ (List.getElem_mem _)
      simp only [List.getElem_map, getElem_genPartTuple, List.getElem_ofFn, outRows]
      rw [List.toFinset_val, hnod.dedup]
    · simp [GeneralDirectedHypergraph.posDegree_def, kEdges_eq_zero_of_not_mem_range H hk,
        kEdges_toGeneralConfigurationModel_eq_zero_of_not_mem_range H r ω hk]
  · simp [GeneralDirectedHypergraph.posDegree_def, hi]

/-- When no degenerate rows remain in breadth `k` and `H`'s breadth-`k` hyperedges are
part-disjoint (in particular whenever `H.IsSimple`), every breadth-`k` degree `kDegree k v` is
preserved exactly by `toGeneralConfigurationModel`. -/
theorem kDegree_toGeneralConfigurationModel_of_no_degenerates {V : Type*} [DecidableEq V]
    {H : GeneralDirectedHypergraph V} {r : ℕ} {ω : GenCMShuffleSpace H r} {k : ℕ}
    (hdisj : ∀ e ∈ H.kEdges k, IsPartDisjoint e) (hno : NoDegenerateGenTier H r ω k) (v : V) :
    (toGeneralConfigurationModel H r ω).kDegree k v = H.kDegree k v := by
  rw [(isSimple_toGeneralConfigurationModel H r ω).kDegree_eq_sum_posDegree k v,
    H.kDegree_eq_sum_posDegree_of_partDisjoint hdisj v]
  exact Finset.sum_congr rfl fun i _ ↦
    posDegree_toGeneralConfigurationModel_of_no_degenerates hno i v

/-- Uniform probability measure on `GenCMShuffleSpace H r`. -/
noncomputable def genCMShuffleMeasure {V : Type*} (H : GeneralDirectedHypergraph V) (r : ℕ) :
    MeasureTheory.Measure (GenCMShuffleSpace H r) := ProbabilityTheory.uniformOn Set.univ
/-- Definitional unfolding of `genCMShuffleMeasure`. -/
lemma genCMShuffleMeasure_def {V : Type*} (H : GeneralDirectedHypergraph V) (r : ℕ) :
    genCMShuffleMeasure H r = ProbabilityTheory.uniformOn Set.univ := by rfl
/-- `genCMShuffleMeasure H r` is a probability measure for every `H` and `r`. -/
instance instIsProbabilityMeasureGenCMShuffleMeasure {V : Type*}
    (H : GeneralDirectedHypergraph V) (r : ℕ) :
    MeasureTheory.IsProbabilityMeasure (genCMShuffleMeasure H r) := by
  rw [genCMShuffleMeasure_def]
  exact ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty

/-- Expectation of a real-valued hypergraph statistic `f` under the `r`-reroll general
configuration model on `H`. -/
noncomputable def genCMExpectation {V : Type*} [DecidableEq V] (H : GeneralDirectedHypergraph V)
    (r : ℕ) (f : GeneralDirectedHypergraph V → ℝ) : ℝ :=
  ∫ ω, f (genCMSample H r ω) ∂(genCMShuffleMeasure H r)
/-- Definitional unfolding of `genCMExpectation`. -/
lemma genCMExpectation_def {V : Type*} [DecidableEq V] (H : GeneralDirectedHypergraph V) (r : ℕ)
    (f : GeneralDirectedHypergraph V → ℝ) :
    genCMExpectation H r f = ∫ ω, f (genCMSample H r ω) ∂(genCMShuffleMeasure H r) := by rfl
/-- Explicit finite-average formula for `genCMExpectation H r f` over `GenCMShuffleSpace H r`. -/
theorem genCMExpectation_eq_sum {V : Type*} [DecidableEq V] (H : GeneralDirectedHypergraph V)
    (r : ℕ) (f : GeneralDirectedHypergraph V → ℝ) :
    genCMExpectation H r f = (Fintype.card (GenCMShuffleSpace H r) : ℝ)⁻¹ *
      ∑ ω : GenCMShuffleSpace H r, f (genCMSample H r ω) := by
  rw [genCMExpectation_def, genCMShuffleMeasure_def, TauCeti.Probability.integral_uniformOn_univ,
    smul_eq_mul]
/-- Expectation of a constant function under `genCMExpectation` equals that constant. -/
@[simp] theorem genCMExpectation_const {V : Type*} [DecidableEq V]
    (H : GeneralDirectedHypergraph V) (r : ℕ) (c : ℝ) :
    genCMExpectation H r (fun _ ↦ c) = c := by
  rw [genCMExpectation_eq_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
/-- Non-negative observables have non-negative expectation under `genCMExpectation`. -/
theorem genCMExpectation_nonneg {V : Type*} [DecidableEq V] {H : GeneralDirectedHypergraph V}
    {r : ℕ} {f : GeneralDirectedHypergraph V → ℝ}
    (hf : ∀ ω : GenCMShuffleSpace H r, 0 ≤ f (genCMSample H r ω)) :
    0 ≤ genCMExpectation H r f := by
  rw [genCMExpectation_eq_sum]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun ω _ ↦ hf ω)
/-- Monotonicity of `genCMExpectation` with respect to pointwise order on `GenCMShuffleSpace H r`.
-/
theorem genCMExpectation_mono {V : Type*} [DecidableEq V] {H : GeneralDirectedHypergraph V}
    {r : ℕ} {f g : GeneralDirectedHypergraph V → ℝ}
    (hfg : ∀ ω : GenCMShuffleSpace H r, f (genCMSample H r ω) ≤ g (genCMSample H r ω)) :
    genCMExpectation H r f ≤ genCMExpectation H r g := by
  rw [genCMExpectation_eq_sum, genCMExpectation_eq_sum]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ ↦ hfg ω)
    (inv_nonneg.mpr (Nat.cast_nonneg _))

end DegeneratesAndRerolls

end Papers.arxiv_2609_01624
