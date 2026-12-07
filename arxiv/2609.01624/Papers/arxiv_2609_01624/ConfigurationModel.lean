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
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2609_01624.TOHypergraph
public import TauCeti.Probability.UniformSampling

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.OfFn
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Directed Graph, Totally Ordered, and Combined Configuration Models

Formalization of the directed graph configuration model $G^{CM}$, the totally ordered hypergraph
configuration model $H^{CM}$ via independent column shuffling, stub-pairing bijections, and
degenerate-row rerolling, non-uniformity of stub matchings, finite uniform shuffle probability
spaces and expectations, an `8`-vertex worked example, and the $I$-combined configuration model
$H^{ICM}$.

## Main declarations

- `Papers.arxiv_2609_01624.toSimpleTOHypergraph`, `Papers.arxiv_2609_01624.shuffleColumns`,
  `Papers.arxiv_2609_01624.rerollStep`, `Papers.arxiv_2609_01624.algorithm1Tier`,
  `Papers.arxiv_2609_01624.toConfigurationModel`, `Papers.arxiv_2609_01624.exampleCM_H`,
  `Papers.arxiv_2609_01624.workedExample_toConfigurationModel`.
- `Papers.arxiv_2609_01624.stubPairingEquivColumnPerms`,
  `Papers.arxiv_2609_01624.shuffleColumns_stubPairing_multiset_eq`,
  `Papers.arxiv_2609_01624.nonuniform_stubPairing_fin4`.
- `Papers.arxiv_2609_01624.TOCMShuffleSpace`, `Papers.arxiv_2609_01624.toCMExpectation`,
  `Papers.arxiv_2609_01624.digraphCMSample`, `Papers.arxiv_2609_01624.digraphCMExpectation`,
  `Papers.arxiv_2609_01624.ofDigraph_digraphCMSample_eq_toCMSample`.
- `Papers.arxiv_2609_01624.iCombinedPool`, `Papers.arxiv_2609_01624.ICMShuffleSpace`,
  `Papers.arxiv_2609_01624.toICombinedConfigurationModel`,
  `Papers.arxiv_2609_01624.iCMExpectation`,
  `Papers.arxiv_2609_01624.exists_singleton_iCombined_not_preserving_posDegree`.

## Source correspondence

- `arXiv:2609.01624v2`, Section 3.1 (`preliminaries.tex`).
- `arXiv:2609.01624v2`, Section 4.3 (`to_richclub.tex`).
- `arXiv:2609.01624v2`, Section 4.6 (`to_richclub.tex`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_01624

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory TauCeti.Probability

/-- Bochner expectation under `uniformOn Set.univ` on a finite nonempty discrete measurable space
evaluates to the arithmetic average over `Ω`. -/
lemma integral_uniformOn_univ_eq_sum {Ω : Type*} [Fintype Ω] [Nonempty Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (g : Ω → ℝ) :
    (∫ ω, g ω ∂(uniformOn (Set.univ : Set Ω))) = (∑ ω : Ω, g ω) / (Fintype.card Ω : ℝ) := by
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set Ω)) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  rw [integral_fintype Integrable.of_finite]
  have hpt : ∀ ω : Ω, (uniformOn (Set.univ : Set Ω)).real {ω} = 1 / (Fintype.card Ω : ℝ) := by
    intro ω; rw [Measure.real_def, uniformOn_toReal]
    have : Unique {x : Ω // x ∈ (Set.univ : Set Ω) ∩ {ω}} :=
      ⟨⟨ω, ⟨trivial, rfl⟩⟩, fun ⟨_, _, hx⟩ ↦ Subtype.ext hx⟩
    rw [Nat.card_unique, Nat.card_congr (Equiv.Set.univ Ω), Nat.card_eq_fintype_card]; simp
  simp_rw [hpt, smul_eq_mul, one_div_mul_eq_div, ← Finset.sum_div]

/-! ### TO-configuration model and independent column shuffling -/

section ConfigurationModel

/-- Cast a permutation across an equality `hab : a = b` of `Fin` cardinalities. -/
def castPerm {a b : ℕ} (hab : a = b) (π : Equiv.Perm (Fin a)) : Equiv.Perm (Fin b) :=
  (Fin.castOrderIso hab.symm).toEquiv.trans (π.trans (Fin.castOrderIso hab).toEquiv)
/-- Family of `r`-round reroll column permutations on a tier of length `len` and width `k`. -/
abbrev TierRerollPerms (r len k : ℕ) : Type :=
  Fin r → (m : Fin (len + 1)) → Fin k → Equiv.Perm (Fin m)
/-- Lift reroll permutations across an equality `hab : a = b` of tier row counts. -/
def liftRerollPerms {r a b k : ℕ} (hab : a = b) (rerollPerms : TierRerollPerms r a k) :
    TierRerollPerms r b k := fun t m j ↦ rerollPerms t ⟨m.1, hab ▸ m.isLt⟩ j
/-- A row `idx` of `rows` is *degenerate* if it repeats a vertex or equals an earlier row. -/
def isDegenerateRow {V : Type*} (rows : List (List V)) (idx : Fin rows.length) :
    Prop := ¬ (rows[idx]).Nodup ∨ ∃ j : Fin rows.length, j < idx ∧ rows[j] = rows[idx]
/-- Decidability of `isDegenerateRow` on finite vertex lists with decidable equality. -/
instance decidablePred_isDegenerateRow {V : Type*} [DecidableEq V] (rows : List (List V)) :
    DecidablePred (isDegenerateRow rows) := fun idx ↦ inferInstanceAs
  (Decidable (¬ (rows[idx]).Nodup ∨ ∃ j : Fin rows.length, j < idx ∧ rows[j] = rows[idx]))
private lemma isDegenerateRow_congr {V : Type*} {r₁ r₂ : List (List V)}
    (h : r₁ = r₂) (idx : Fin r₁.length) :
    isDegenerateRow r₁ idx ↔ isDegenerateRow r₂ (Fin.cast (congrArg List.length h) idx) := by
  subst h; rfl

private lemma exists_first_getElem_eq {α : Type*} : ∀ (l : List α) {x : α}, x ∈ l →
    ∃ idx : Fin l.length, l[idx.1] = x ∧ ∀ j : Fin l.length, j < idx → l[j.1] ≠ x
  | [], _, hx => absurd hx List.not_mem_nil
  | a :: l, x, hx => by
    classical
    by_cases hxa : a = x
    · exact ⟨⟨0, Nat.succ_pos _⟩, hxa, fun ⟨j, _⟩ hj ↦ absurd hj (Nat.not_lt_zero _)⟩
    · obtain ⟨idx, hidx, hmin⟩ :=
        exists_first_getElem_eq l ((List.mem_cons.mp hx).resolve_left (Ne.symm hxa))
      refine ⟨idx.succ, hidx, fun ⟨j, hjlt⟩ hj hjeq ↦ ?_⟩
      cases j with
      | zero => exact hxa hjeq
      | succ j => exact hmin ⟨j, Nat.succ_lt_succ_iff.mp hjlt⟩ (Nat.succ_lt_succ_iff.mp hj) hjeq

/-- Delete degenerate rows from `rows`, keeping the first occurrence of each nodup row. -/
def nonDegenerateRows {V : Type*} [DecidableEq V] (rows : List (List V)) : List (List V) :=
  ((List.finRange rows.length).filter fun idx ↦ decide (¬ isDegenerateRow rows idx)).map
    fun idx ↦ rows[idx]
/-- Membership in `nonDegenerateRows rows` characterizes duplicate-free rows occurring in `rows`. -/
lemma mem_nonDegenerateRows_iff {V : Type*} [DecidableEq V] {rows : List (List V)} {r : List V} :
    r ∈ nonDegenerateRows rows ↔ r ∈ rows ∧ r.Nodup := by
  rw [nonDegenerateRows, List.mem_map]; constructor
  · rintro ⟨idx, hidx, rfl⟩
    rw [List.mem_filter, decide_eq_true_iff, isDegenerateRow, not_or] at hidx
    exact ⟨List.getElem_mem idx.isLt, not_not.mp hidx.2.1⟩
  · rintro ⟨hr, hnod⟩; obtain ⟨idx, rfl, hmin⟩ := exists_first_getElem_eq rows hr
    refine ⟨idx, List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true ?_⟩, rfl⟩
    rw [isDegenerateRow, not_or]; exact ⟨not_not.mpr hnod, fun ⟨j, hjlt, hjeq⟩ ↦ hmin j hjlt hjeq⟩
/-- `nonDegenerateRows rows` contains no duplicate rows. -/
theorem nodup_nonDegenerateRows {V : Type*} [DecidableEq V] (rows : List (List V)) :
    (nonDegenerateRows rows).Nodup := by
  rw [nonDegenerateRows, List.nodup_map_iff_inj_on (List.Nodup.filter _ (List.nodup_finRange _))]
  intro i hi j hj hij; rw [List.mem_filter, decide_eq_true_iff, isDegenerateRow, not_or] at hi hj
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact False.elim (hj.2.2 ⟨i, hlt, hij⟩)
  · rfl
  · exact False.elim (hi.2.2 ⟨j, hgt, hij.symm⟩)
/-- If no row of `rows` is degenerate, `nonDegenerateRows rows` equals `rows`. -/
lemma nonDegenerateRows_eq_self {V : Type*} [DecidableEq V] {rows : List (List V)}
    (h : ∀ idx : Fin rows.length, ¬ isDegenerateRow rows idx) : nonDegenerateRows rows = rows := by
  rw [nonDegenerateRows, List.filter_eq_self.mpr (fun idx _ ↦ decide_eq_true (h idx))]
  exact List.ext_getElem (by simp) fun _ _ _ ↦ by simp

/-- Build a simple TO-hypergraph by deleting degenerate rows and filtering rows of size `≥ 2`. -/
def toSimpleTOHypergraph {V : Type*} [DecidableEq V] (verts : Finset V) (rows : List (List V)) :
    TOHypergraph V where
  verts := verts
  edges := ((nonDegenerateRows rows).filter fun e ↦
    decide (2 ≤ e.length ∧ ∀ v ∈ e, v ∈ verts) : List (List V))
  nodup _ he := (mem_nonDegenerateRows_iff.mp (List.mem_filter.mp (Multiset.mem_coe.mp he)).1).2
  two_le_length _ he := (of_decide_eq_true (List.mem_filter.mp (Multiset.mem_coe.mp he)).2).1
  subset_verts _ he v hv :=
    (of_decide_eq_true (List.mem_filter.mp (Multiset.mem_coe.mp he)).2).2 v hv
/-- Deleting degenerate rows always produces a simple TO-hypergraph. -/
theorem isSimple_toSimpleTOHypergraph {V : Type*} [DecidableEq V]
    (verts : Finset V) (rows : List (List V)) : (toSimpleTOHypergraph verts rows).IsSimple :=
  (TOHypergraph.isSimple_def _).mpr
    (Multiset.coe_nodup.mpr ((nodup_nonDegenerateRows rows).filter _))
/-- `toSimpleTOHypergraph` depends on `rows` only through its underlying multiset of rows. -/
theorem toSimpleTOHypergraph_congr_multiset {V : Type*} [DecidableEq V] (verts : Finset V)
    {rows₁ rows₂ : List (List V)} (h : (rows₁ : Multiset (List V)) = (rows₂ : Multiset (List V))) :
    toSimpleTOHypergraph verts rows₁ = toSimpleTOHypergraph verts rows₂ := by
  have hs1 := (TOHypergraph.isSimple_def _).mp (isSimple_toSimpleTOHypergraph verts rows₁)
  have hs2 := (TOHypergraph.isSimple_def _).mp (isSimple_toSimpleTOHypergraph verts rows₂)
  ext1; · rfl
  rw [Multiset.Nodup.ext hs1 hs2]; intro e
  have hmem : e ∈ rows₁ ↔ e ∈ rows₂ := by
    simpa only [Multiset.mem_coe] using eq_iff_iff.mp (congrArg (fun s ↦ e ∈ s) h)
  simp [toSimpleTOHypergraph, mem_nonDegenerateRows_iff, hmem]

/-- Independently permute each column `j : Fin k` of `rows` via `perms j`. -/
def shuffleColumns {V : Type*} (rows : List (List V)) (k : ℕ) (hreg : ∀ r ∈ rows, r.length = k)
    (perms : Fin k → Equiv.Perm (Fin rows.length)) : List (List V) :=
  List.ofFn fun i : Fin rows.length ↦ List.ofFn fun j : Fin k ↦
    rows[(perms j i).1][j.1]'(by have := hreg _ (List.getElem_mem (perms j i).isLt); omega)
/-- Column shuffling preserves the number of rows. -/
@[simp] lemma shuffleColumns_length {V : Type*} (rows : List (List V)) (k : ℕ)
    (hreg : ∀ r ∈ rows, r.length = k) (perms : Fin k → Equiv.Perm (Fin rows.length)) :
    (shuffleColumns rows k hreg perms).length = rows.length := by simp [shuffleColumns]
/-- Column shuffling preserves uniform row width `k`. -/
lemma shuffleColumns_regular {V : Type*} (rows : List (List V)) (k : ℕ)
    (hreg : ∀ r ∈ rows, r.length = k) (perms : Fin k → Equiv.Perm (Fin rows.length)) :
    ∀ r ∈ shuffleColumns rows k hreg perms, r.length = k := by
  intro r hr; rcases List.mem_ofFn.mp hr with ⟨i, rfl⟩; simp
/-- The `j`-th column of a `rows.length × k` matrix `rows`. -/
def columnList {V : Type*} (rows : List (List V)) (k : ℕ) (hreg : ∀ r ∈ rows, r.length = k)
    (j : Fin k) : List V :=
  List.ofFn fun i : Fin rows.length ↦
    rows[i.1][j.1]'(by have := hreg _ (List.getElem_mem i.isLt); omega)
/-- Number of occurrences of vertex `v` in column `j` of `rows`. -/
def countInCol {V : Type*} [DecidableEq V] (rows : List (List V)) (k : ℕ)
    (hreg : ∀ r ∈ rows, r.length = k) (j : Fin k) (v : V) : ℕ :=
  (columnList rows k hreg j).count v
private lemma multiset_ofFn_perm {m : ℕ} {α β : Type*} (e : Fin m ≃ α)
    (f : α → β) (π : Equiv.Perm α) :
    ((List.ofFn fun i ↦ f (π (e i)) : List β) : Multiset β) =
      ((List.ofFn fun i ↦ f (e i) : List β) : Multiset β) := by
  let σ : Equiv.Perm (Fin m) := (e.trans π).trans e.symm
  have huniv :
      ((List.finRange m : Multiset (Fin m)).map σ) = (List.finRange m : Multiset (Fin m)) := by
    have hnd := (Multiset.coe_nodup.mpr (List.nodup_finRange m)).map σ.injective
    rw [Multiset.Nodup.ext hnd (Multiset.coe_nodup.mpr (List.nodup_finRange m))]
    intro a; simp only [Multiset.mem_map, Multiset.mem_coe, List.mem_finRange, true_and, iff_true]
    exact ⟨σ.symm a, by simp⟩
  rw [show (fun i : Fin m ↦ f (π (e i))) = fun i : Fin m ↦ f (e (σ i)) from by funext i; simp [σ]]
  simp only [List.ofFn_eq_map, ← Multiset.map_coe]
  rw [show (fun i : Fin m ↦ f (e (σ i))) = (fun i : Fin m ↦ f (e i)) ∘ σ from rfl,
    ← Multiset.map_map (fun i ↦ f (e i)) σ, huniv]

/-- Column shuffling preserves the multiset of entries in every column `j`. -/
theorem columnList_shuffleColumns_multiset {V : Type*} (rows : List (List V)) (k : ℕ)
    (hreg : ∀ r ∈ rows, r.length = k) (perms : Fin k → Equiv.Perm (Fin rows.length)) (j : Fin k) :
    (columnList (shuffleColumns rows k hreg perms)
      k (shuffleColumns_regular rows k hreg perms) j : Multiset V) =
      (columnList rows k hreg j : Multiset V) := by
  have hlen := shuffleColumns_length rows k hreg perms
  let f : Fin rows.length → V :=
    fun i ↦ rows[i.1][j.1]'(by have := hreg _ (List.getElem_mem i.isLt); omega)
  let e := (Fin.castOrderIso hlen).toEquiv
  have h1 : columnList (shuffleColumns rows k hreg perms)
      k (shuffleColumns_regular rows k hreg perms) j = List.ofFn fun i ↦ f (perms j (e i)) :=
    List.ext_getElem (by simp [columnList, hlen]) fun _ _ _ ↦ by
      simp only [columnList, shuffleColumns, List.getElem_ofFn, f, e]; rfl
  have h2 : columnList rows k hreg j = List.ofFn fun i ↦ f (e i) :=
    List.ext_getElem (by simp [columnList, hlen]) fun _ _ _ ↦ by
      simp only [columnList, List.getElem_ofFn, f, e]; rfl
  rw [h1, h2]; exact multiset_ofFn_perm e f (perms j)

/-- Column shuffling preserves the multiplicity of every vertex in every column `j`. -/
theorem countInCol_shuffleColumns_eq {V : Type*} [DecidableEq V] (rows : List (List V)) (k : ℕ)
    (hreg : ∀ r ∈ rows, r.length = k) (perms : Fin k → Equiv.Perm (Fin rows.length))
    (j : Fin k) (v : V) :
    countInCol (shuffleColumns rows k hreg perms)
      k (shuffleColumns_regular rows k hreg perms) j v = countInCol rows k hreg j v := by
  simp only [countInCol, ← Multiset.coe_count]; rw [columnList_shuffleColumns_multiset]

private lemma mem_shuffleColumns_mem {V : Type*} {rows : List (List V)} {k : ℕ}
    {hreg : ∀ r ∈ rows, r.length = k} {perms : Fin k → Equiv.Perm (Fin rows.length)}
    {r : List V} {v : V} (hr : r ∈ shuffleColumns rows k hreg perms) (hv : v ∈ r) :
    ∃ r₀ ∈ rows, v ∈ r₀ := by
  rcases List.mem_ofFn.mp hr with ⟨i, rfl⟩; rcases List.mem_ofFn.mp hv with ⟨j, rfl⟩
  exact ⟨rows[(perms j i).1], List.getElem_mem _, List.getElem_mem _⟩

/-! #### Stub-pairing equivalence and non-uniformity of matchings -/

/-- Cumulative column permutation at position `t < k` obtained by composing an initial stub ordering
`π₀` with consecutive stub pairings `pairings`. -/
def stubChainPerm {m k : ℕ} (π₀ : Equiv.Perm (Fin m))
    (pairings : Fin (k - 1) → Equiv.Perm (Fin m)) : (t : ℕ) → t < k → Equiv.Perm (Fin m)
  | 0, _ => π₀
  | t + 1, ht => (stubChainPerm π₀ pairings t (by omega)).trans (pairings ⟨t, by omega⟩)

/-- Bijection between an initial row ordering `π₀` together with `k - 1` consecutive stub pairings
and `k`-tuples of independent column permutations `Fin k → Equiv.Perm (Fin m)`. -/
def stubPairingEquivColumnPerms (m k : ℕ) (hk : 1 ≤ k) :
    (Equiv.Perm (Fin m) × (Fin (k - 1) → Equiv.Perm (Fin m))) ≃
      (Fin k → Equiv.Perm (Fin m)) where
  toFun p j := stubChainPerm p.1 p.2 j.1 j.2
  invFun perms :=
    (perms ⟨0, hk⟩, fun t ↦ (perms ⟨t.1, by omega⟩).symm.trans (perms ⟨t.1 + 1, by omega⟩))
  left_inv := fun ⟨π₀, pairings⟩ ↦ by
    refine Prod.ext rfl (funext fun ⟨t, ht⟩ ↦ ?_); ext x; simp [stubChainPerm]
  right_inv perms := by
    funext ⟨j, hj⟩; induction j with
    | zero => rfl
    | succ t ih =>
      apply Equiv.ext; intro x
      simpa [stubChainPerm] using congrArg (fun e : Equiv.Perm (Fin m) ↦
        (perms ⟨t + 1, hj⟩) ((perms ⟨t, by omega⟩).symm (e x))) (ih (by omega))

/-- Directed `k`-paths formed by chaining `k - 1` consecutive stub pairings across `rows`. -/
def stubPairedRows {V : Type*} (rows : List (List V)) (k : ℕ) (hk : 1 ≤ k)
    (hreg : ∀ r ∈ rows, r.length = k)
    (pairings : Fin (k - 1) → Equiv.Perm (Fin rows.length)) : List (List V) :=
  shuffleColumns rows k hreg (stubPairingEquivColumnPerms rows.length k hk (Equiv.refl _, pairings))

private lemma stubChainPerm_eq_trans {m k : ℕ} (π₀ : Equiv.Perm (Fin m))
    (pairings : Fin (k - 1) → Equiv.Perm (Fin m)) : ∀ (t : ℕ) (ht : t < k),
      stubChainPerm π₀ pairings t ht = π₀.trans (stubChainPerm (Equiv.refl _) pairings t ht)
  | 0, _ => by ext x; rfl
  | t + 1, _ => by ext x; simp [stubChainPerm, stubChainPerm_eq_trans π₀ pairings t (by omega)]

/-- Independent column shuffling under `stubPairingEquivColumnPerms (π₀, pairings)` generates the
exact same multiset of `k`-edges as stub-pairing `pairings` for every initial row ordering `π₀`. -/
theorem shuffleColumns_stubPairing_multiset_eq {V : Type*} (rows : List (List V)) (k : ℕ)
    (hk : 1 ≤ k) (hreg : ∀ r ∈ rows, r.length = k) (π₀ : Equiv.Perm (Fin rows.length))
    (pairings : Fin (k - 1) → Equiv.Perm (Fin rows.length)) :
    (shuffleColumns rows k hreg
      (stubPairingEquivColumnPerms rows.length k hk (π₀, pairings)) : Multiset (List V)) =
      (stubPairedRows rows k hk hreg pairings : Multiset (List V)) := by
  let valAt : Fin rows.length → Fin k → V := fun s j ↦
    rows[s.1][j.1]'(by have := hreg _ (List.getElem_mem s.isLt); omega)
  let rowOf : Fin rows.length → List V := fun i ↦
    List.ofFn fun j : Fin k ↦ valAt (stubChainPerm (Equiv.refl _) pairings j.1 j.2 i) j
  have h1 : shuffleColumns rows k hreg
      (stubPairingEquivColumnPerms rows.length k hk (π₀, pairings)) =
      List.ofFn fun i : Fin rows.length ↦ rowOf (π₀ i) :=
    List.ext_getElem (by simp [shuffleColumns]) fun i h1' _ ↦ by
      simp only [shuffleColumns, List.getElem_ofFn, rowOf]
      refine List.ext_getElem (by simp) fun j hj1 _ ↦ ?_
      simp only [List.getElem_ofFn]
      have hidx :
          (stubPairingEquivColumnPerms rows.length k hk (π₀, pairings) ⟨j, by simpa using hj1⟩)
            ⟨i, by simpa using h1'⟩ =
            stubChainPerm (Equiv.refl _) pairings j (by simpa using hj1)
              (π₀ ⟨i, by simpa using h1'⟩) := by
        change stubChainPerm π₀ pairings j _ _ = _; rw [stubChainPerm_eq_trans]; rfl
      exact congrArg (fun s : Fin rows.length ↦ valAt s ⟨j, by simpa using hj1⟩) hidx
  have h2 : stubPairedRows rows k hk hreg pairings = List.ofFn rowOf :=
    List.ext_getElem (by simp [stubPairedRows, shuffleColumns]) fun _ _ _ ↦ by
      simp only [stubPairedRows, shuffleColumns, List.getElem_ofFn, rowOf]
      exact List.ext_getElem (by simp) fun _ _ _ ↦ by simp only [List.getElem_ofFn]; rfl
  rw [h1, h2]; exact multiset_ofFn_perm (Equiv.refl _) rowOf π₀

/-- Simplifying after independent column shuffling agrees identically with simplifying after
consecutive stub-pairing. -/
theorem toSimpleTOHypergraph_shuffleColumns_stubPairing_eq {V : Type*} [DecidableEq V]
    (verts : Finset V) (rows : List (List V)) (k : ℕ) (hk : 1 ≤ k)
    (hreg : ∀ r ∈ rows, r.length = k) (π₀ : Equiv.Perm (Fin rows.length))
    (pairings : Fin (k - 1) → Equiv.Perm (Fin rows.length)) :
    toSimpleTOHypergraph verts
      (shuffleColumns rows k hreg (stubPairingEquivColumnPerms rows.length k hk (π₀, pairings))) =
      toSimpleTOHypergraph verts (stubPairedRows rows k hk hreg pairings) :=
  toSimpleTOHypergraph_congr_multiset verts
    (shuffleColumns_stubPairing_multiset_eq rows k hk hreg π₀ pairings)

/-- Reference `4`-arc table on `Fin 4` with out-degrees `(2, 2, 0, 0)` and in-degrees
`(0, 0, 2, 2)` exhibiting non-uniform stub-pairing multiplicities. -/
def nonuniformStubRows : List (List (Fin 4)) := [[0, 2], [0, 3], [1, 2], [1, 3]]

private def stubArcFin4 (f : Fin 4 → Fin 4) (i : Fin 4) : List (Fin 4) :=
  [if i.1 < 2 then 0 else 1, if (f i).1 % 2 = 0 then 2 else 3]

private lemma card_perm_fin4_filter_eq (P : (Fin 4 → List (Fin 4)) → Prop) [DecidablePred P] :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) ↦ P (stubArcFin4 σ)).card =
    (Finset.univ.filter fun f : Fin 4 → Fin 4 ↦ Function.Injective f ∧ P (stubArcFin4 f)).card := by
  refine Finset.card_bij (fun σ _ ↦ ⇑σ)
    (fun σ hσ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.injective, (Finset.mem_filter.mp hσ).2⟩)
    (fun _ _ _ _ h ↦ DFunLike.coe_injective h) fun f hf ↦ ?_
  rcases Finset.mem_filter.mp hf with ⟨_, hinj, hP⟩
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj),
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩, rfl⟩

/-- Concrete non-uniformity of configuration-model stub matchings on `Fin 4`: among the `24`
bijections pairing outgoing stubs `[0, 0, 1, 1]` with incoming stubs `[2, 3, 2, 3]`, all produce
loop-free arcs, yet `{[0, 2], [0, 3], [1, 2], [1, 3]}` arises from `16` matchings whereas
`{[0, 2], [0, 2], [1, 3], [1, 3]}` arises from only `4`. -/
theorem nonuniform_stubPairing_fin4 :
    (∀ σ : Equiv.Perm (Fin 4), ∀ e ∈ stubPairedRows nonuniformStubRows 2 (by decide) (by decide)
      (fun _ ↦ σ), e.Nodup) ∧
    (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) ↦
      (stubPairedRows nonuniformStubRows 2 (by decide) (by decide) (fun _ ↦ σ) :
        Multiset (List (Fin 4))) =
        ({[0, 2], [0, 3], [1, 2], [1, 3]} : Multiset (List (Fin 4)))).card = 16 ∧
    (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) ↦
      (stubPairedRows nonuniformStubRows 2 (by decide) (by decide) (fun _ ↦ σ) :
        Multiset (List (Fin 4))) =
        ({[0, 2], [0, 2], [1, 3], [1, 3]} : Multiset (List (Fin 4)))).card = 4 := by
  have hrow : ∀ σ : Equiv.Perm (Fin 4),
      stubPairedRows nonuniformStubRows 2 (by decide) (by decide) (fun _ ↦ σ) =
        List.ofFn (stubArcFin4 σ) := fun σ ↦
    congrArg List.ofFn (funext fun idx : Fin 4 ↦ by
      change [(nonuniformStubRows[idx.1]'idx.2)[0]'(by clear σ; revert idx; decide),
        (nonuniformStubRows[(σ idx).1]'(σ idx).2)[1]'(by
          generalize σ idx = s; clear σ idx; revert s; decide)] =
        [if idx.1 < 2 then (0 : Fin 4) else 1, if (σ idx).1 % 2 = 0 then 2 else 3]
      generalize σ idx = s; clear σ; revert idx s; decide)
  refine ⟨fun σ e he ↦ ?_, ?_, ?_⟩
  · rw [hrow σ] at he; rcases List.mem_ofFn.mp he with ⟨i, rfl⟩
    change [if i.1 < 2 then (0 : Fin 4) else 1, if (σ i).1 % 2 = 0 then 2 else 3].Nodup
    generalize σ i = s; fin_cases i <;> fin_cases s <;> decide
  · simp_rw [hrow]
    rw [card_perm_fin4_filter_eq (fun g ↦ (List.ofFn g : Multiset (List (Fin 4))) =
      ({[0, 2], [0, 3], [1, 2], [1, 3]} : Multiset (List (Fin 4))))]; decide
  · simp_rw [hrow]
    rw [card_perm_fin4_filter_eq (fun g ↦ (List.ofFn g : Multiset (List (Fin 4))) =
      ({[0, 2], [0, 2], [1, 3], [1, 3]} : Multiset (List (Fin 4))))]; decide

/-! #### Degenerate-row rerolling and $H^{CM}$ -/

/-- List of row indices in `rows` that are degenerate. -/
def degRowIndices {V : Type*} [DecidableEq V] (rows : List (List V)) : List (Fin rows.length) :=
  (List.finRange rows.length).filter fun idx ↦ decide (isDegenerateRow rows idx)
/-- Number of degenerate rows in `rows`. -/
def degRowCount {V : Type*} [DecidableEq V] (rows : List (List V)) : ℕ :=
  (degRowIndices rows).length
/-- The number of degenerate rows never exceeds `rows.length`. -/
lemma degRowCount_le {V : Type*} [DecidableEq V] (rows : List (List V)) :
    degRowCount rows ≤ rows.length := by
  simpa [degRowCount, degRowIndices] using
    List.length_filter_le (fun idx : Fin rows.length ↦ decide (isDegenerateRow rows idx))
      (List.finRange rows.length)
/-- Submatrix of `rows` consisting of its degenerate rows. -/
def degSubmatrix {V : Type*} [DecidableEq V] (rows : List (List V)) : List (List V) :=
  (degRowIndices rows).map fun idx ↦ rows[idx.1]
/-- Length of `degSubmatrix rows` equals `degRowCount rows`. -/
lemma degSubmatrix_length {V : Type*} [DecidableEq V] (rows : List (List V)) :
    (degSubmatrix rows).length = degRowCount rows := by simp [degSubmatrix, degRowCount]
/-- Uniform row width `k` is inherited by `degSubmatrix rows`. -/
lemma degSubmatrix_regular {V : Type*} [DecidableEq V] {rows : List (List V)} {k : ℕ}
    (hreg : ∀ r ∈ rows, r.length = k) : ∀ r ∈ degSubmatrix rows, r.length = k := by
  intro r hr; rcases List.mem_map.mp hr with ⟨idx, _, rfl⟩; exact hreg _ (List.getElem_mem idx.isLt)

/-- One reroll step on `rows`: shuffle columns of degenerate rows via `perms` and reinsert. -/
def rerollStep {V : Type*} [DecidableEq V] (rows : List (List V)) (k : ℕ)
    (hreg : ∀ r ∈ rows, r.length = k)
    (perms : Fin k → Equiv.Perm (Fin (degRowCount rows))) : List (List V) :=
  let perms' := fun j ↦ castPerm (degSubmatrix_length rows).symm (perms j)
  let shuffled := shuffleColumns (degSubmatrix rows) k (degSubmatrix_regular hreg) perms'
  List.ofFn fun idx : Fin rows.length ↦
    if h : isDegenerateRow rows idx then
      shuffled[(degRowIndices rows).idxOf idx]'(by
        rw [shuffleColumns_length, degSubmatrix_length]
        exact List.idxOf_lt_length_iff.mpr (by simp [degRowIndices, h]))
    else rows[idx.1]
/-- One reroll step preserves the total number of rows. -/
@[simp] lemma rerollStep_length {V : Type*} [DecidableEq V] (rows : List (List V)) (k : ℕ)
    (hreg : ∀ r ∈ rows, r.length = k) (perms : Fin k → Equiv.Perm (Fin (degRowCount rows))) :
    (rerollStep rows k hreg perms).length = rows.length := by simp [rerollStep]
/-- One reroll step preserves uniform row width `k`. -/
lemma rerollStep_regular {V : Type*} [DecidableEq V] (rows : List (List V)) (k : ℕ)
    (hreg : ∀ r ∈ rows, r.length = k) (perms : Fin k → Equiv.Perm (Fin (degRowCount rows))) :
    ∀ r ∈ rerollStep rows k hreg perms, r.length = k := by
  intro r hr; rcases List.mem_ofFn.mp hr with ⟨idx, rfl⟩; split_ifs with h
  · exact shuffleColumns_regular (degSubmatrix rows) k (degSubmatrix_regular hreg) _ _
      (List.getElem_mem _)
  · exact hreg _ (List.getElem_mem idx.isLt)
private lemma mem_rerollStep_mem {V : Type*} [DecidableEq V] {rows : List (List V)} {k : ℕ}
    {hreg : ∀ r ∈ rows, r.length = k} {perms : Fin k → Equiv.Perm (Fin (degRowCount rows))}
    {r : List V} {v : V} (hr : r ∈ rerollStep rows k hreg perms) (hv : v ∈ r) :
    ∃ r₀ ∈ rows, v ∈ r₀ := by
  rcases List.mem_ofFn.mp hr with ⟨idx, rfl⟩; split_ifs at hv with h
  · obtain ⟨r₁, hr₁, hv₁⟩ := mem_shuffleColumns_mem (List.getElem_mem _) hv
    rcases List.mem_map.mp hr₁ with ⟨idx₁, _, rfl⟩
    exact ⟨rows[idx₁.1], List.getElem_mem idx₁.isLt, hv₁⟩
  · exact ⟨rows[idx.1], List.getElem_mem idx.isLt, hv⟩

private lemma multiset_map_filter_add_not {α β : Type*} (p : α → Bool) (f : α → β) (l : List α) :
    ((l.map f : List β) : Multiset β) = (((l.filter p).map f : List β) : Multiset β) +
      (((l.filter fun x ↦ !p x).map f : List β) : Multiset β) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases hp : p a <;> simp only [List.map_cons, List.filter_cons, hp, Bool.not_false,
      Bool.not_true, Bool.false_eq_true, ite_true, ite_false, ← Multiset.cons_coe,
      ← Multiset.singleton_add, ih] <;> ac_rfl

private lemma columnList_rerollStep_multiset {V : Type*} [DecidableEq V]
    (rows : List (List V)) (k : ℕ) (hreg : ∀ r ∈ rows, r.length = k)
    (perms : Fin k → Equiv.Perm (Fin (degRowCount rows))) (j : Fin k) :
    (columnList (rerollStep rows k hreg perms)
      k (rerollStep_regular rows k hreg perms) j : Multiset V) =
      (columnList rows k hreg j : Multiset V) := by classical
  let perms' := fun c ↦ castPerm (degSubmatrix_length rows).symm (perms c)
  let shuffled := shuffleColumns (degSubmatrix rows) k (degSubmatrix_regular hreg) perms'
  let colAt : Fin rows.length → V :=
    fun idx ↦ rows[idx.1][j.1]'(by have := hreg _ (List.getElem_mem idx.isLt); omega)
  let newColAt : Fin rows.length → V := fun idx ↦
    have hidx : idx.1 < (rerollStep rows k hreg perms).length := by
      rw [rerollStep_length]; exact idx.isLt
    ((rerollStep rows k hreg perms)[idx.1]'hidx)[j.1]'(by
      have := rerollStep_regular rows k hreg perms _ (List.getElem_mem hidx); omega)
  let p : Fin rows.length → Bool := fun idx ↦ decide (isDegenerateRow rows idx)
  rw [show (columnList (rerollStep rows k hreg perms) k (rerollStep_regular rows k hreg perms) j :
      Multiset V) = ((List.finRange rows.length).map newColAt : Multiset V) from
      congrArg (fun l : List V ↦ (l : Multiset V))
        (List.ext_getElem (by simp [columnList]) fun _ _ _ ↦ by simp [columnList, newColAt]),
    show (columnList rows k hreg j : Multiset V) =
      ((List.finRange rows.length).map colAt : Multiset V) from
      congrArg (fun l : List V ↦ (l : Multiset V))
        (List.ext_getElem (by simp [columnList]) fun _ _ _ ↦ by simp [columnList, colAt]),
    multiset_map_filter_add_not p newColAt, multiset_map_filter_add_not p colAt]
  have hnondeg : ((List.finRange rows.length).filter (fun idx ↦ !p idx)).map newColAt =
      ((List.finRange rows.length).filter (fun idx ↦ !p idx)).map colAt :=
    List.map_congr_left fun idx hidx ↦ by
      have hnot : ¬ isDegenerateRow rows idx := by simpa [p] using (List.mem_filter.mp hidx).2
      simp [newColAt, colAt, rerollStep, hnot]
  have hdeg_lhs : (((List.finRange rows.length).filter p).map newColAt : Multiset V) =
      (columnList shuffled k (shuffleColumns_regular (degSubmatrix rows) k
        (degSubmatrix_regular hreg) perms') j : Multiset V) := by
    have hnod : (degRowIndices rows).Nodup := (List.nodup_finRange _).filter _
    have hlen_s : shuffled.length = (degRowIndices rows).length := by
      simp [shuffled, degSubmatrix_length, degRowCount]
    congr 1; change (degRowIndices rows).map newColAt = _
    refine List.ext_getElem (by simp [columnList, hlen_s]) fun pos h1 _ ↦ ?_
    have h1' : pos < (degRowIndices rows).length := by simpa using h1
    have hidx_deg : isDegenerateRow rows (degRowIndices rows)[pos] :=
      of_decide_eq_true (List.mem_filter.mp (List.getElem_mem h1')).2
    simp [newColAt, rerollStep, columnList, hidx_deg, hnod.idxOf_getElem pos h1', shuffled, perms']
  have hdeg_rhs : (((List.finRange rows.length).filter p).map colAt : Multiset V) =
      (columnList (degSubmatrix rows) k (degSubmatrix_regular hreg) j : Multiset V) := by
    congr 1; change (degRowIndices rows).map colAt = _
    exact List.ext_getElem (by simp [columnList, degSubmatrix]) fun _ _ _ ↦ by
      simp [colAt, columnList, degSubmatrix]
  rw [hnondeg, hdeg_lhs, hdeg_rhs, columnList_shuffleColumns_multiset]

/-- Each reroll step preserves the multiplicity of every vertex in every column `j`. -/
theorem countInCol_rerollStep_eq {V : Type*} [DecidableEq V] (rows : List (List V)) (k : ℕ)
    (hreg : ∀ r ∈ rows, r.length = k) (perms : Fin k → Equiv.Perm (Fin (degRowCount rows)))
    (j : Fin k) (v : V) :
    countInCol (rerollStep rows k hreg perms)
      k (rerollStep_regular rows k hreg perms) j v = countInCol rows k hreg j v := by
  simp only [countInCol, ← Multiset.coe_count]; rw [columnList_rerollStep_multiset]

/-- Iterated reroll loop performing `r` consecutive rerolls on degenerate rows. -/
def algorithm1Loop {V : Type*} [DecidableEq V] (rows : List (List V)) (k : ℕ)
    (hreg : ∀ r ∈ rows, r.length = k) : (r : ℕ) → TierRerollPerms r rows.length k → List (List V)
  | 0, _ => rows
  | r + 1, rerollPerms =>
    let m : Fin (rows.length + 1) := ⟨degRowCount rows, Nat.lt_succ_of_le (degRowCount_le rows)⟩
    algorithm1Loop (rerollStep rows k hreg (rerollPerms 0 m)) k
      (rerollStep_regular rows k hreg (rerollPerms 0 m)) r
      (liftRerollPerms (rerollStep_length rows k hreg (rerollPerms 0 m)).symm
        fun t ↦ rerollPerms t.succ)

/-- The iterated reroll loop preserves uniform row width `k`. -/
lemma algorithm1Loop_regular {V : Type*} [DecidableEq V] (rows : List (List V)) (k : ℕ)
    (hreg : ∀ r ∈ rows, r.length = k) (r : ℕ) (rerollPerms : TierRerollPerms r rows.length k) :
    ∀ row ∈ algorithm1Loop rows k hreg r rerollPerms, row.length = k := by
  induction r generalizing rows with
  | zero => exact hreg
  | succ _ ih => simp only [algorithm1Loop]; exact ih _ (rerollStep_regular rows k hreg _) _

private lemma mem_algorithm1Loop_mem {V : Type*} [DecidableEq V] {rows : List (List V)} {k : ℕ}
    {hreg : ∀ r ∈ rows, r.length = k} {r : ℕ} {rerollPerms : TierRerollPerms r rows.length k}
    {row : List V} {v : V}
    (hrow : row ∈ algorithm1Loop rows k hreg r rerollPerms) (hv : v ∈ row) :
    ∃ r₀ ∈ rows, v ∈ r₀ := by
  induction r generalizing rows with
  | zero => exact ⟨row, hrow, hv⟩
  | succ _ ih => obtain ⟨r₁, hr₁, hv₁⟩ := ih hrow; exact mem_rerollStep_mem hr₁ hv₁

/-- The iterated reroll loop preserves vertex multiplicity in every column `j`. -/
theorem countInCol_algorithm1Loop_eq {V : Type*} [DecidableEq V] (rows : List (List V)) (k : ℕ)
    (hreg : ∀ r ∈ rows, r.length = k) (r : ℕ) (rerollPerms : TierRerollPerms r rows.length k)
    (j : Fin k) (v : V) :
    countInCol (algorithm1Loop rows k hreg r rerollPerms)
      k (algorithm1Loop_regular rows k hreg r rerollPerms) j v = countInCol rows k hreg j v := by
  induction r generalizing rows with
  | zero => rfl
  | succ _ ih => simp only [algorithm1Loop]; rw [ih, countInCol_rerollStep_eq]

/-- Execute one tier of the TO-configuration model algorithm: shuffle columns, run `r` rerolls,
and delete any remaining degenerate rows. -/
def algorithm1Tier {V : Type*} [DecidableEq V] (rows : List (List V)) (k : ℕ)
    (hreg : ∀ r ∈ rows, r.length = k) (r : ℕ) (initPerms : Fin k → Equiv.Perm (Fin rows.length))
    (rerollPerms : TierRerollPerms r rows.length k) : List (List V) :=
  nonDegenerateRows (algorithm1Loop (shuffleColumns rows k hreg initPerms) k
    (shuffleColumns_regular rows k hreg initPerms) r
    (liftRerollPerms (shuffleColumns_length rows k hreg initPerms).symm rerollPerms))

/-- Every output row of `algorithm1Tier` has length `k`. -/
lemma algorithm1Tier_regular {V : Type*} [DecidableEq V] (rows : List (List V)) (k : ℕ)
    (hreg : ∀ r ∈ rows, r.length = k) (r : ℕ) (initPerms : Fin k → Equiv.Perm (Fin rows.length))
    (rerollPerms : TierRerollPerms r rows.length k) :
    ∀ row ∈ algorithm1Tier rows k hreg r initPerms rerollPerms, row.length = k :=
  fun row hrow ↦ algorithm1Loop_regular _ k _ r _ row (mem_nonDegenerateRows_iff.mp hrow).1

/-- Any list `table` representing `H.kEdges k` consists of rows of length `k`. -/
lemma tierTable_regular {V : Type*} (H : TOHypergraph V) (k : ℕ) (table : List (List V))
    (htable : (table : Multiset (List V)) = H.kEdges k) : ∀ r ∈ table, r.length = k :=
  fun _ hr ↦ (TOHypergraph.mem_kEdges.mp (htable ▸ (Multiset.mem_coe.mpr hr))).2

/-- Build the TO-configuration model $H^{CM}$ from explicit per-tier edge tables `tables`. -/
def toConfigurationModelOfTables {V : Type*} [DecidableEq V] (H : TOHypergraph V)
    (tables : (k : ℕ) → List (List V)) (htables : ∀ k, (tables k : Multiset (List V)) = H.kEdges k)
    (r : ℕ) (initPerms : (k : ℕ) → Fin k → Equiv.Perm (Fin (tables k).length))
    (rerollPerms : (k : ℕ) → TierRerollPerms r (tables k).length k) : TOHypergraph V where
  verts := H.verts
  edges := (Finset.Icc 2 H.smax).val.bind fun k ↦
    (algorithm1Tier (tables k) k (tierTable_regular H k (tables k) (htables k))
      r (initPerms k) (rerollPerms k) : Multiset (List V))
  nodup _ he := by
    rcases Multiset.mem_bind.mp he with ⟨k, _, hk⟩
    exact (mem_nonDegenerateRows_iff.mp (Multiset.mem_coe.mp hk)).2
  two_le_length e he := by
    rcases Multiset.mem_bind.mp he with ⟨k, hkIcc, hk⟩
    have hk1 := (Finset.mem_Icc.mp (Finset.mem_val.mp hkIcc)).1
    have hlen := algorithm1Tier_regular (tables k) k
      (tierTable_regular H k (tables k) (htables k)) r (initPerms k) (rerollPerms k)
      e (Multiset.mem_coe.mp hk)
    omega
  subset_verts _ he v hv := by
    rcases Multiset.mem_bind.mp he with ⟨k, _, hk⟩
    obtain ⟨r₁, hr₁, hv₁⟩ :=
      mem_algorithm1Loop_mem (mem_nonDegenerateRows_iff.mp (Multiset.mem_coe.mp hk)).1 hv
    obtain ⟨r₀, hr₀, hv₀⟩ := mem_shuffleColumns_mem hr₁ hv₁
    exact H.subset_verts r₀ (TOHypergraph.mem_kEdges.mp
      ((htables k) ▸ (Multiset.mem_coe.mpr hr₀))).1 v hv₀

/-- The TO-configuration model $H^{CM}$ of a TO-hypergraph `H` with `r` reroll rounds. -/
noncomputable def toConfigurationModel {V : Type*} [DecidableEq V] (H : TOHypergraph V) (r : ℕ)
    (initPerms : (k : ℕ) → Fin k → Equiv.Perm (Fin (H.kEdges k).toList.length))
    (rerollPerms : (k : ℕ) → TierRerollPerms r (H.kEdges k).toList.length k) : TOHypergraph V :=
  toConfigurationModelOfTables H (fun k ↦ (H.kEdges k).toList)
    (fun k ↦ Multiset.coe_toList (H.kEdges k)) r initPerms rerollPerms

/-- Every TO-configuration model $H^{CM}$ constructed from tables is a simple TO-hypergraph. -/
theorem isSimple_toConfigurationModelOfTables {V : Type*} [DecidableEq V] (H : TOHypergraph V)
    (tables : (k : ℕ) → List (List V)) (htables : ∀ k, (tables k : Multiset (List V)) = H.kEdges k)
    (r : ℕ) (initPerms : (k : ℕ) → Fin k → Equiv.Perm (Fin (tables k).length))
    (rerollPerms : (k : ℕ) → TierRerollPerms r (tables k).length k) :
    (toConfigurationModelOfTables H tables htables r initPerms rerollPerms).IsSimple := by
  rw [TOHypergraph.isSimple_def]
  change ((Finset.Icc 2 H.smax).val.bind fun k ↦
    (algorithm1Tier (tables k) k (tierTable_regular H k (tables k) (htables k))
      r (initPerms k) (rerollPerms k) : Multiset (List V))).Nodup
  rw [Multiset.nodup_bind]
  refine ⟨fun _ _ ↦ Multiset.coe_nodup.mpr (nodup_nonDegenerateRows _),
    Multiset.Nodup.pairwise (fun k₁ _ k₂ _ hne ↦ ?_) (Finset.nodup _)⟩
  dsimp only [Function.onFun]; rw [Multiset.disjoint_left]; intro e he₁ he₂
  exact hne ((algorithm1Tier_regular (tables k₁) k₁
    (tierTable_regular H k₁ (tables k₁) (htables k₁)) r (initPerms k₁) (rerollPerms k₁)
    e (Multiset.mem_coe.mp he₁)).symm.trans (algorithm1Tier_regular (tables k₂) k₂
    (tierTable_regular H k₂ (tables k₂) (htables k₂)) r (initPerms k₂) (rerollPerms k₂)
    e (Multiset.mem_coe.mp he₂)))

/-- Every TO-configuration model $H^{CM}$ is a simple TO-hypergraph. -/
theorem isSimple_toConfigurationModel {V : Type*} [DecidableEq V] (H : TOHypergraph V) (r : ℕ)
    (initPerms : (k : ℕ) → Fin k → Equiv.Perm (Fin (H.kEdges k).toList.length))
    (rerollPerms : (k : ℕ) → TierRerollPerms r (H.kEdges k).toList.length k) :
    (toConfigurationModel H r initPerms rerollPerms).IsSimple :=
  isSimple_toConfigurationModelOfTables H _ _ r initPerms rerollPerms

private lemma kEdges_toConfigurationModelOfTables_eq {V : Type*} [DecidableEq V]
    (H : TOHypergraph V) (tables : (k : ℕ) → List (List V))
    (htables : ∀ k, (tables k : Multiset (List V)) = H.kEdges k) (r : ℕ)
    (initPerms : (k : ℕ) → Fin k → Equiv.Perm (Fin (tables k).length))
    (rerollPerms : (k : ℕ) → TierRerollPerms r (tables k).length k)
    {k : ℕ} (hk2 : 2 ≤ k) (hksmax : k ≤ H.smax) :
    (toConfigurationModelOfTables H tables htables r initPerms rerollPerms).kEdges k =
      (algorithm1Tier (tables k) k (tierTable_regular H k (tables k) (htables k))
        r (initPerms k) (rerollPerms k) : Multiset (List V)) := by
  have hs1 := (isSimple_toConfigurationModelOfTables H tables htables r initPerms
    rerollPerms).filter (fun e : List V ↦ e.length = k)
  have hs2 : (algorithm1Tier (tables k) k (tierTable_regular H k (tables k) (htables k))
      r (initPerms k) (rerollPerms k) : Multiset (List V)).Nodup :=
    Multiset.coe_nodup.mpr (nodup_nonDegenerateRows _)
  rw [TOHypergraph.kEdges_def, Multiset.Nodup.ext hs1 hs2]; intro e; rw [Multiset.mem_filter]
  change (e ∈ (Finset.Icc 2 H.smax).val.bind (fun k' ↦
    (algorithm1Tier (tables k') k' (tierTable_regular H k' (tables k') (htables k'))
      r (initPerms k') (rerollPerms k') : Multiset (List V))) ∧ e.length = k) ↔ _
  rw [Multiset.mem_bind]; constructor
  · rintro ⟨⟨k', _, hk'⟩, hlen⟩
    have hkk' : k' = k := (algorithm1Tier_regular (tables k') k'
      (tierTable_regular H k' (tables k') (htables k')) r (initPerms k') (rerollPerms k')
      e (Multiset.mem_coe.mp hk')).symm.trans hlen
    subst hkk'; exact Multiset.mem_coe.mp hk'
  · exact fun he ↦ ⟨⟨k, Finset.mem_val.mpr (Finset.mem_Icc.mpr ⟨hk2, hksmax⟩),
      Multiset.mem_coe.mpr he⟩, algorithm1Tier_regular (tables k) k
        (tierTable_regular H k (tables k) (htables k)) r (initPerms k) (rerollPerms k) e he⟩

private lemma posDegree_eq_countInCol {V : Type*} [DecidableEq V] (H : TOHypergraph V) (k : ℕ)
    (rows : List (List V)) (hreg : ∀ r ∈ rows, r.length = k)
    (hrows : (rows : Multiset (List V)) = H.kEdges k)
    (i : ℕ) (hi1 : 1 ≤ i) (hik : i ≤ k) (v : V) :
    H.posDegree k i v = countInCol rows k hreg ⟨i - 1, by omega⟩ v := by
  rw [TOHypergraph.posDegree_def, ite_eq_left ⟨hi1, hik⟩, ← hrows, countInCol, columnList,
    ← Multiset.coe_count]
  have hcol : ((List.ofFn fun idx : Fin rows.length ↦
      rows[idx.1][i - 1]'(by have := hreg _ (List.getElem_mem idx.isLt); omega) : List V) :
        Multiset V) = ((rows : Multiset (List V)).map fun e : List V ↦
          if hlt : i - 1 < e.length then e[i - 1]'hlt else v) :=
    congrArg (fun l : List V ↦ (l : Multiset V)) (List.ext_getElem (by simp) fun idx h1 _ ↦ by
      have hidx : idx < rows.length := by simpa using h1
      have hlt : i - 1 < rows[idx].length := by have := hreg _ (List.getElem_mem hidx); omega
      simp only [List.getElem_ofFn, List.getElem_map]; rw [dite_eq_left hlt])
  rw [hcol]
  have hcount_sum : ∀ (s : Multiset (List V)), (∀ e ∈ s, e.length = k) →
      ((s.map fun e : List V ↦ if hlt : i - 1 < e.length then e[i - 1]'hlt else v).count v) =
        (s.filter fun e : List V ↦
          ∃ hlt : i - 1 < e.length, e.length = k ∧ e[i - 1]'hlt = v).card := fun s hs ↦ by
    induction s using Multiset.induction_on with
    | empty => simp
    | @cons e s ih =>
      have he : e.length = k := hs e (Multiset.mem_cons_self _ _)
      have hlt : i - 1 < e.length := by omega
      simp only [Multiset.map_cons, Multiset.count_cons, Multiset.filter_cons,
        ih fun e' he' ↦ hs e' (Multiset.mem_cons_of_mem he')]
      by_cases hev : v = e[i - 1]'hlt
      · rw [dite_eq_left hlt, ite_eq_left hev, ite_eq_left ⟨hlt, he, hev.symm⟩]; simp [add_comm]
      · rw [dite_eq_left hlt, ite_eq_right hev,
          ite_eq_right (fun ⟨_, _, h⟩ ↦ hev h.symm)]; simp
  exact (hcount_sum rows (fun r hr ↦ hreg r (Multiset.mem_coe.mp hr))).symm

/-- Predicate asserting that no degenerate rows remain in tier `k` after `r` reroll rounds. -/
def TierNoDegenerates {V : Type*} [DecidableEq V] (table : List (List V)) (k r : ℕ)
    (hreg : ∀ row ∈ table, row.length = k) (initPerms : Fin k → Equiv.Perm (Fin table.length))
    (rerollPerms : TierRerollPerms r table.length k) : Prop :=
  ∀ idx : Fin (algorithm1Loop (shuffleColumns table k hreg initPerms) k
    (shuffleColumns_regular table k hreg initPerms) r
    (liftRerollPerms (shuffleColumns_length table k hreg initPerms).symm rerollPerms)).length,
    ¬ isDegenerateRow _ idx
/-- Whenever no degenerate rows remain before deletion in tier `k` (`2 ≤ k ≤ H.smax`), every
vertex has the exact same positional `k`-degree `d_i^k(v)` in $H^{CM}$ as in `H`. -/
theorem posDegree_preserved_when_no_degenerates_ofTables {V : Type*} [DecidableEq V]
    (H : TOHypergraph V) (tables : (k : ℕ) → List (List V))
    (htables : ∀ k, (tables k : Multiset (List V)) = H.kEdges k) (r : ℕ)
    (initPerms : (k : ℕ) → Fin k → Equiv.Perm (Fin (tables k).length))
    (rerollPerms : (k : ℕ) → TierRerollPerms r (tables k).length k)
    {k : ℕ} (hk2 : 2 ≤ k) (hksmax : k ≤ H.smax)
    (hnodeg : TierNoDegenerates (tables k) k r
      (tierTable_regular H k (tables k) (htables k)) (initPerms k) (rerollPerms k))
    (i : ℕ) (v : V) :
    (toConfigurationModelOfTables H tables htables r initPerms rerollPerms).posDegree k i v =
      H.posDegree k i v := by
  by_cases hi : 1 ≤ i ∧ i ≤ k
  · let hreg := tierTable_regular H k (tables k) (htables k)
    let shuffled := shuffleColumns (tables k) k hreg (initPerms k)
    let rerollPerms' := liftRerollPerms
      (shuffleColumns_length (tables k) k hreg (initPerms k)).symm (rerollPerms k)
    let finalRows := algorithm1Loop shuffled k (shuffleColumns_regular (tables k) k hreg
      (initPerms k)) r rerollPerms'
    have hkEdges : (toConfigurationModelOfTables H tables htables r initPerms
        rerollPerms).kEdges k = (finalRows : Multiset (List V)) := by
      rw [kEdges_toConfigurationModelOfTables_eq H tables htables r initPerms rerollPerms hk2
        hksmax, show algorithm1Tier (tables k) k hreg r (initPerms k) (rerollPerms k) = finalRows
          from nonDegenerateRows_eq_self hnodeg]
    rw [posDegree_eq_countInCol _ k finalRows (algorithm1Loop_regular shuffled k _ r rerollPerms')
      hkEdges.symm i hi.1 hi.2 v,
      posDegree_eq_countInCol H k (tables k) hreg (htables k) i hi.1 hi.2 v,
      countInCol_algorithm1Loop_eq, countInCol_shuffleColumns_eq]
  · simp [TOHypergraph.posDegree_def, hi]
/-- Positional `k`-degree preservation for `toConfigurationModel` when no degenerate rows remain. -/
theorem posDegree_preserved_when_no_degenerates {V : Type*} [DecidableEq V] (H : TOHypergraph V)
    (r : ℕ) (initPerms : (k : ℕ) → Fin k → Equiv.Perm (Fin (H.kEdges k).toList.length))
    (rerollPerms : (k : ℕ) → TierRerollPerms r (H.kEdges k).toList.length k)
    {k : ℕ} (hk2 : 2 ≤ k) (hksmax : k ≤ H.smax)
    (hnodeg : TierNoDegenerates (H.kEdges k).toList k r
      (tierTable_regular H k (H.kEdges k).toList (Multiset.coe_toList (H.kEdges k)))
      (initPerms k) (rerollPerms k))
    (i : ℕ) (v : V) :
    (toConfigurationModel H r initPerms rerollPerms).posDegree k i v = H.posDegree k i v :=
  posDegree_preserved_when_no_degenerates_ofTables H (fun k ↦ (H.kEdges k).toList)
    (fun k ↦ Multiset.coe_toList (H.kEdges k)) r initPerms rerollPerms hk2 hksmax hnodeg i v

/-! #### Finite probability space and expectation for $H^{CM}$ -/

/-- Finite sample space of initial column permutations and `r`-round reroll permutations across
active tiers `k ∈ [2, H.smax]` for the TO-configuration model of `H`. -/
@[ext]
structure TOCMShuffleSpace {V : Type*} (H : TOHypergraph V) (r : ℕ) where
  /-- Initial column permutations for each active tier `k ∈ Finset.Icc 2 H.smax`. -/
  initPerms : (k : Finset.Icc 2 H.smax) → Fin k.1 → Equiv.Perm (Fin (H.kEdges k.1).toList.length)
  /-- Reroll column permutations for each active tier, reroll step, and degenerate row count. -/
  rerollPerms : (k : Finset.Icc 2 H.smax) → TierRerollPerms r (H.kEdges k.1).toList.length k.1
/-- Equivalence between `TOCMShuffleSpace H r` and the product of its component Pi-types. -/
def TOCMShuffleSpace.equivProd {V : Type*} (H : TOHypergraph V) (r : ℕ) :
    TOCMShuffleSpace H r ≃
      ((k : Finset.Icc 2 H.smax) → Fin k.1 → Equiv.Perm (Fin (H.kEdges k.1).toList.length)) ×
      ((k : Finset.Icc 2 H.smax) → TierRerollPerms r (H.kEdges k.1).toList.length k.1) :=
  ⟨fun ω ↦ (ω.initPerms, ω.rerollPerms), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- `TOCMShuffleSpace H r` is finite. -/
noncomputable instance instFintypeTOCMShuffleSpace {V : Type*} (H : TOHypergraph V) (r : ℕ) :
    Fintype (TOCMShuffleSpace H r) := by
  classical exact Fintype.ofEquiv _ (TOCMShuffleSpace.equivProd H r).symm
/-- `TOCMShuffleSpace H r` is inhabited by identity permutations. -/
instance instInhabitedTOCMShuffleSpace {V : Type*} (H : TOHypergraph V) (r : ℕ) :
    Inhabited (TOCMShuffleSpace H r) := ⟨⟨fun _ _ ↦ Equiv.refl _, fun _ _ _ _ ↦ Equiv.refl _⟩⟩
/-- Discrete measurable space on `TOCMShuffleSpace H r`. -/
instance instMeasurableSpaceTOCMShuffleSpace {V : Type*} (H : TOHypergraph V) (r : ℕ) :
    MeasurableSpace (TOCMShuffleSpace H r) := ⊤
/-- Singletons in `TOCMShuffleSpace H r` are measurable. -/
instance instMeasurableSingletonClassTOCMShuffleSpace {V : Type*} (H : TOHypergraph V) (r : ℕ) :
    MeasurableSingletonClass (TOCMShuffleSpace H r) := ⟨fun _ ↦ trivial⟩
/-- Uniform probability measure on `TOCMShuffleSpace H r`. -/
noncomputable def toCMShuffleMeasure {V : Type*} (H : TOHypergraph V) (r : ℕ) :
    Measure (TOCMShuffleSpace H r) := uniformOn Set.univ
/-- `toCMShuffleMeasure H r` is a probability measure. -/
instance isProbabilityMeasure_toCMShuffleMeasure {V : Type*} (H : TOHypergraph V) (r : ℕ) :
    IsProbabilityMeasure (toCMShuffleMeasure H r) :=
  isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty

/-- Configuration model sample $H^{CM}$ generated from `H` and `ω : TOCMShuffleSpace H r`. -/
noncomputable def toCMSample {V : Type*} [DecidableEq V] (H : TOHypergraph V) (r : ℕ)
    (ω : TOCMShuffleSpace H r) : TOHypergraph V :=
  toConfigurationModel H r
    (fun k ↦ if hk : k ∈ Finset.Icc 2 H.smax then ω.initPerms ⟨k, hk⟩ else fun _ ↦ Equiv.refl _)
    (fun k ↦ if hk : k ∈ Finset.Icc 2 H.smax then ω.rerollPerms ⟨k, hk⟩
      else fun _ _ _ ↦ Equiv.refl _)
/-- Every `toCMSample H r ω` is a simple TO-hypergraph. -/
theorem isSimple_toCMSample {V : Type*} [DecidableEq V] (H : TOHypergraph V) (r : ℕ)
    (ω : TOCMShuffleSpace H r) : (toCMSample H r ω).IsSimple :=
  isSimple_toConfigurationModel H r _ _
/-- `toCMSample H r ω` preserves the vertex set `H.verts`. -/
@[simp] lemma verts_toCMSample {V : Type*} [DecidableEq V] (H : TOHypergraph V) (r : ℕ)
    (ω : TOCMShuffleSpace H r) : (toCMSample H r ω).verts = H.verts := rfl

/-- Expected value of `f : TOHypergraph V → ℝ` under $H^{CM}$ with `r` reroll rounds. -/
noncomputable def toCMExpectation {V : Type*} [DecidableEq V] (H : TOHypergraph V) (r : ℕ)
    (f : TOHypergraph V → ℝ) : ℝ := ∫ ω, f (toCMSample H r ω) ∂(toCMShuffleMeasure H r)
/-- Definitional unfolding of `toCMExpectation`. -/
lemma toCMExpectation_def {V : Type*} [DecidableEq V] (H : TOHypergraph V) (r : ℕ)
    (f : TOHypergraph V → ℝ) :
    toCMExpectation H r f = ∫ ω, f (toCMSample H r ω) ∂(toCMShuffleMeasure H r) := rfl
/-- Evaluation of `toCMExpectation` as the finite uniform average over `TOCMShuffleSpace`. -/
theorem toCMExpectation_eq_sum {V : Type*} [DecidableEq V] (H : TOHypergraph V) (r : ℕ)
    (f : TOHypergraph V → ℝ) :
    toCMExpectation H r f = (∑ ω : TOCMShuffleSpace H r, f (toCMSample H r ω)) /
      (Fintype.card (TOCMShuffleSpace H r) : ℝ) := integral_uniformOn_univ_eq_sum _
/-- Expectation of a constant observable under `toCMExpectation` equals the constant. -/
@[simp] theorem toCMExpectation_const {V : Type*} [DecidableEq V] (H : TOHypergraph V) (r : ℕ)
    (c : ℝ) : toCMExpectation H r (fun _ ↦ c) = c := by simp [toCMExpectation, toCMShuffleMeasure]
/-- Nonnegativity of `toCMExpectation` for observables nonnegative on all samples. -/
theorem toCMExpectation_nonneg {V : Type*} [DecidableEq V] (H : TOHypergraph V) (r : ℕ)
    {f : TOHypergraph V → ℝ} (hf : ∀ ω, 0 ≤ f (toCMSample H r ω)) :
    0 ≤ toCMExpectation H r f := integral_nonneg hf

/-! #### Directed graph configuration model $G^{CM}$ -/

/-- Canonical list of directed `2`-edges `[u, v]` (`u ≠ v`, `D.Adj u v`) of a finite digraph `D`. -/
noncomputable abbrev digraphArcList {V : Type*} [Fintype V] (D : Digraph V) : List (List V) :=
  ((TOHypergraph.ofDigraph Finset.univ D).kEdges 2).toList
/-- Every row of `digraphArcList D` has length `2`. -/
lemma digraphArcList_regular {V : Type*} [Fintype V] (D : Digraph V) :
    ∀ e ∈ digraphArcList D, e.length = 2 :=
  tierTable_regular (TOHypergraph.ofDigraph Finset.univ D) 2 (digraphArcList D)
    (Multiset.coe_toList _)

/-- Finite sample space of source- and target-column permutations for $G^{CM}$. -/
def DigraphCMShuffleSpace {V : Type*} [Fintype V] (D : Digraph V) : Type :=
  Fin 2 → Equiv.Perm (Fin (digraphArcList D).length)
/-- `DigraphCMShuffleSpace D` is finite. -/
noncomputable instance instFintypeDigraphCMShuffleSpace {V : Type*} [Fintype V] (D : Digraph V) :
    Fintype (DigraphCMShuffleSpace D) :=
  inferInstanceAs (Fintype (Fin 2 → Equiv.Perm (Fin (digraphArcList D).length)))
/-- `DigraphCMShuffleSpace D` is inhabited by identity permutations. -/
instance instInhabitedDigraphCMShuffleSpace {V : Type*} [Fintype V] (D : Digraph V) :
    Inhabited (DigraphCMShuffleSpace D) := ⟨fun _ ↦ Equiv.refl _⟩
/-- Discrete measurable space on `DigraphCMShuffleSpace D`. -/
instance instMeasurableSpaceDigraphCMShuffleSpace {V : Type*} [Fintype V] (D : Digraph V) :
    MeasurableSpace (DigraphCMShuffleSpace D) := ⊤
/-- Singletons in `DigraphCMShuffleSpace D` are measurable. -/
instance instMeasurableSingletonClassDigraphCMShuffleSpace {V : Type*} [Fintype V]
    (D : Digraph V) : MeasurableSingletonClass (DigraphCMShuffleSpace D) := ⟨fun _ ↦ trivial⟩
/-- Uniform probability measure on `DigraphCMShuffleSpace D`. -/
noncomputable def digraphCMShuffleMeasure {V : Type*} [Fintype V] (D : Digraph V) :
    Measure (DigraphCMShuffleSpace D) := uniformOn Set.univ
/-- `digraphCMShuffleMeasure D` is a probability measure. -/
instance isProbabilityMeasure_digraphCMShuffleMeasure {V : Type*} [Fintype V] (D : Digraph V) :
    IsProbabilityMeasure (digraphCMShuffleMeasure D) :=
  isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty

/-- Directed configuration model sample $G^{CM}$ obtained from `D` by shuffling source and target
columns via `ω` and discarding loops and duplicate arcs. -/
def digraphCMSample {V : Type*} [Fintype V] (D : Digraph V) (ω : DigraphCMShuffleSpace D) :
    Digraph V where
  Adj u v := u ≠ v ∧ [u, v] ∈ shuffleColumns (digraphArcList D) 2 (digraphArcList_regular D) ω
/-- Adjacency characterization for `digraphCMSample D ω`. -/
@[simp] lemma digraphCMSample_adj {V : Type*} [Fintype V] (D : Digraph V)
    (ω : DigraphCMShuffleSpace D) (u v : V) : (digraphCMSample D ω).Adj u v ↔
      u ≠ v ∧ [u, v] ∈ shuffleColumns (digraphArcList D) 2 (digraphArcList_regular D) ω := Iff.rfl
/-- Every directed configuration model sample `digraphCMSample D ω` is loopless. -/
theorem isLoopless_digraphCMSample {V : Type*} [Fintype V] (D : Digraph V)
    (ω : DigraphCMShuffleSpace D) : (digraphCMSample D ω).IsLoopless :=
  Digraph.isLoopless_iff.mpr fun _ h ↦ h.1 rfl

/-- The maximum hyperedge size of `TOHypergraph.ofDigraph verts D` is at most `2`. -/
lemma smax_ofDigraph_le_two {V : Type*} (verts : Finset V) (D : Digraph V) :
    (TOHypergraph.ofDigraph verts D).smax ≤ 2 := by
  rw [TOHypergraph.smax_def]; refine Multiset.sup_le.mpr fun m hm ↦ ?_
  rcases Multiset.mem_map.mp hm with ⟨e, he, rfl⟩
  exact (TOHypergraph.isKRegular_ofDigraph verts D e he).le

/-- Canonical bijection between `DigraphCMShuffleSpace D` and `TOCMShuffleSpace` of
`TOHypergraph.ofDigraph Finset.univ D` at `r = 0` rerolls. -/
noncomputable def digraphCMShuffleEquiv {V : Type*} [Fintype V] (D : Digraph V) :
    DigraphCMShuffleSpace D ≃ TOCMShuffleSpace (TOHypergraph.ofDigraph Finset.univ D) 0 where
  toFun ω :=
    { initPerms := fun ⟨k, hk⟩ j ↦ by
        have hk2 : k = 2 := le_antisymm
          ((Finset.mem_Icc.mp hk).2.trans (smax_ofDigraph_le_two Finset.univ D))
          (Finset.mem_Icc.mp hk).1
        exact castPerm (congrArg (fun n ↦
          ((TOHypergraph.ofDigraph Finset.univ D).kEdges n).toList.length) hk2.symm)
          (ω (Fin.cast hk2 j))
      rerollPerms := fun _ t ↦ Fin.elim0 t }
  invFun η j := if h2 : 2 ∈ Finset.Icc 2 (TOHypergraph.ofDigraph Finset.univ D).smax then
      η.initPerms ⟨2, h2⟩ j else Equiv.refl _
  left_inv ω := by
    by_cases h2 : 2 ∈ Finset.Icc 2 (TOHypergraph.ofDigraph Finset.univ D).smax
    · funext j; refine (dite_eq_left h2).trans ?_; ext x; simp [castPerm]
    · have hsmax : (TOHypergraph.ofDigraph Finset.univ D).smax < 2 := by
        rw [Finset.mem_Icc, not_and] at h2; have := h2 le_rfl; omega
      have h0 : (digraphArcList D).length = 0 := by
        rw [digraphArcList, TOHypergraph.kEdges_eq_zero_of_smax_lt hsmax]; simp
      funext j; ext ⟨x, hx⟩; omega
  right_inv η := by
    refine TOCMShuffleSpace.ext (funext fun ⟨k, hk⟩ ↦ funext fun j ↦ ?_)
      (funext fun _ ↦ funext fun t ↦ Fin.elim0 t)
    have hk2 : k = 2 := le_antisymm
      ((Finset.mem_Icc.mp hk).2.trans (smax_ofDigraph_le_two Finset.univ D))
      (Finset.mem_Icc.mp hk).1
    subst hk2
    have hinv : (if h2 : 2 ∈ Finset.Icc 2 (TOHypergraph.ofDigraph Finset.univ D).smax then
        η.initPerms ⟨2, h2⟩ (Fin.cast rfl j) else Equiv.refl _) =
        η.initPerms ⟨2, hk⟩ j := dite_eq_left hk
    change castPerm rfl (if h2 : 2 ∈ Finset.Icc 2 (TOHypergraph.ofDigraph Finset.univ D).smax then
      η.initPerms ⟨2, h2⟩ (Fin.cast rfl j) else Equiv.refl _) = η.initPerms ⟨2, hk⟩ j
    rw [hinv]; ext x; simp [castPerm]

/-- Embedding `digraphCMSample D ω` via `TOHypergraph.ofDigraph Finset.univ` equals the `r = 0`
TO-configuration model sample of `TOHypergraph.ofDigraph Finset.univ D`. -/
theorem ofDigraph_digraphCMSample_eq_toCMSample {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (ω : DigraphCMShuffleSpace D) :
    TOHypergraph.ofDigraph Finset.univ (digraphCMSample D ω) =
      toCMSample (TOHypergraph.ofDigraph Finset.univ D) 0 (digraphCMShuffleEquiv D ω) := by
  let H_D := TOHypergraph.ofDigraph Finset.univ D
  have hs1 := (TOHypergraph.isSimple_def _).mp
    (TOHypergraph.isSimple_ofDigraph Finset.univ (digraphCMSample D ω))
  have hs2 := (TOHypergraph.isSimple_def _).mp
    (isSimple_toCMSample H_D 0 (digraphCMShuffleEquiv D ω))
  ext1; · rfl
  rw [Multiset.Nodup.ext hs1 hs2]; intro e
  by_cases h2 : 2 ∈ Finset.Icc 2 H_D.smax
  · have hk2_edges : (toCMSample H_D 0 (digraphCMShuffleEquiv D ω)).edges =
        (toCMSample H_D 0 (digraphCMShuffleEquiv D ω)).kEdges 2 := by
      rw [TOHypergraph.kEdges_def]; symm; rw [Multiset.filter_eq_self]; intro r hr
      change r ∈ (Finset.Icc 2 H_D.smax).val.bind _ at hr
      rcases Multiset.mem_bind.mp hr with ⟨k, hk, hkr⟩
      have hk_eq : k = 2 := le_antisymm
        ((Finset.mem_Icc.mp (Finset.mem_val.mp hk)).2.trans (smax_ofDigraph_le_two Finset.univ D))
        (Finset.mem_Icc.mp (Finset.mem_val.mp hk)).1
      subst hk_eq; exact algorithm1Tier_regular _ 2 _ 0 _ _ r (Multiset.mem_coe.mp hkr)
    have hk2 : (toCMSample H_D 0 (digraphCMShuffleEquiv D ω)).kEdges 2 = _ :=
      kEdges_toConfigurationModelOfTables_eq H_D (fun k ↦ (H_D.kEdges k).toList)
        (fun k ↦ Multiset.coe_toList _) 0
        (fun k ↦ if hk : k ∈ Finset.Icc 2 H_D.smax then
          (digraphCMShuffleEquiv D ω).initPerms ⟨k, hk⟩ else fun _ ↦ Equiv.refl _)
        (fun k ↦ if hk : k ∈ Finset.Icc 2 H_D.smax then
          (digraphCMShuffleEquiv D ω).rerollPerms ⟨k, hk⟩ else fun _ _ _ ↦ Equiv.refl _)
        le_rfl (Finset.mem_Icc.mp h2).2
    rw [hk2_edges, hk2, Multiset.mem_coe]
    have hperm : (if hk : 2 ∈ Finset.Icc 2 H_D.smax then
        (digraphCMShuffleEquiv D ω).initPerms ⟨2, hk⟩
        else fun _ ↦ Equiv.refl (Fin (H_D.kEdges 2).toList.length)) = ω := by
      rw [dite_eq_left h2]; funext j; ext x; rfl
    have htier : algorithm1Tier (H_D.kEdges 2).toList 2
        (tierTable_regular H_D 2 (H_D.kEdges 2).toList (Multiset.coe_toList _)) 0
        (if hk : 2 ∈ Finset.Icc 2 H_D.smax then
          (digraphCMShuffleEquiv D ω).initPerms ⟨2, hk⟩ else fun _ ↦ Equiv.refl _)
        (if hk : 2 ∈ Finset.Icc 2 H_D.smax then
          (digraphCMShuffleEquiv D ω).rerollPerms ⟨2, hk⟩ else fun _ _ _ ↦ Equiv.refl _) =
        nonDegenerateRows (shuffleColumns (digraphArcList D) 2 (digraphArcList_regular D) ω) := by
      change nonDegenerateRows (shuffleColumns (H_D.kEdges 2).toList 2 _ _) = _; rw [hperm]
    rw [htier, mem_nonDegenerateRows_iff, TOHypergraph.mem_ofDigraph_edges]; constructor
    · rintro ⟨u, _, v, _, huv, ⟨_, hshuf⟩, rfl⟩; exact ⟨hshuf, by simp [huv]⟩
    · rintro ⟨hshuf, hnod⟩
      have hlen := shuffleColumns_regular (digraphArcList D) 2 (digraphArcList_regular D) ω e hshuf
      rcases e with _ | ⟨u, _ | ⟨v, _ | _⟩⟩ <;> simp at hlen
      have huv : u ≠ v := by simpa using hnod
      exact ⟨u, Finset.mem_univ _, v, Finset.mem_univ _, huv, ⟨huv, hshuf⟩, rfl⟩
  · have hsmax_lt : H_D.smax < 2 := by
      rw [Finset.mem_Icc, not_and] at h2; have := h2 le_rfl; omega
    have hempty_len : (digraphArcList D).length = 0 := by
      rw [digraphArcList, TOHypergraph.kEdges_eq_zero_of_smax_lt hsmax_lt]; simp
    have h1 : e ∉ (TOHypergraph.ofDigraph Finset.univ (digraphCMSample D ω)).edges := by
      rw [TOHypergraph.mem_ofDigraph_edges]; rintro ⟨u, _, v, _, _, ⟨_, hmem⟩, _⟩
      rcases List.mem_ofFn.mp hmem with ⟨⟨i, hi⟩, _⟩; omega
    have h2' : e ∉ (toCMSample H_D 0 (digraphCMShuffleEquiv D ω)).edges := by
      intro hmem; change e ∈ (Finset.Icc 2 H_D.smax).val.bind _ at hmem
      rcases Multiset.mem_bind.mp hmem with ⟨k, hk, _⟩
      have := Finset.mem_Icc.mp (Finset.mem_val.mp hk); omega
    exact iff_of_false h1 h2'

/-- Expected value of an observable `g : Digraph V → ℝ` under $G^{CM}$. -/
noncomputable def digraphCMExpectation {V : Type*} [Fintype V] (D : Digraph V)
    (g : Digraph V → ℝ) : ℝ := ∫ ω, g (digraphCMSample D ω) ∂(digraphCMShuffleMeasure D)
/-- Definitional unfolding of `digraphCMExpectation`. -/
lemma digraphCMExpectation_def {V : Type*} [Fintype V] (D : Digraph V) (g : Digraph V → ℝ) :
    digraphCMExpectation D g = ∫ ω, g (digraphCMSample D ω) ∂(digraphCMShuffleMeasure D) := rfl
/-- Evaluation of `digraphCMExpectation` as the uniform average over `DigraphCMShuffleSpace`. -/
theorem digraphCMExpectation_eq_sum {V : Type*} [Fintype V] (D : Digraph V) (g : Digraph V → ℝ) :
    digraphCMExpectation D g = (∑ ω : DigraphCMShuffleSpace D, g (digraphCMSample D ω)) /
      (Fintype.card (DigraphCMShuffleSpace D) : ℝ) := integral_uniformOn_univ_eq_sum _
/-- Expectation of `f ∘ ofDigraph` under `digraphCMExpectation` agrees identically with
`toCMExpectation` of `TOHypergraph.ofDigraph Finset.univ D` at `r = 0` rerolls. -/
theorem digraphCMExpectation_ofDigraph_eq_toCMExpectation {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (f : TOHypergraph V → ℝ) :
    digraphCMExpectation D (fun D' ↦ f (TOHypergraph.ofDigraph Finset.univ D')) =
      toCMExpectation (TOHypergraph.ofDigraph Finset.univ D) 0 f := by
  rw [digraphCMExpectation_eq_sum, toCMExpectation_eq_sum,
    Fintype.card_congr (digraphCMShuffleEquiv D)]
  exact congrArg (· / _) (Fintype.sum_bijective (digraphCMShuffleEquiv D)
    (digraphCMShuffleEquiv D).bijective _ _
    fun ω ↦ congrArg f (ofDigraph_digraphCMSample_eq_toCMSample D ω))

/-! #### Worked example on 8 vertices -/

/-- The `2`-edge matrix $A^2$ of the `8`-vertex worked example (zero-based on `Fin 8`). -/
def exampleCM_A2 : List (List (Fin 8)) :=
  [[1, 4], [2, 3], [3, 5], [5, 1], [5, 7], [6, 1], [7, 0], [7, 1]]
/-- The `3`-edge matrix $A^3$ of the `8`-vertex worked example (zero-based on `Fin 8`). -/
def exampleCM_A3 : List (List (Fin 8)) :=
  [[0, 1, 2], [0, 1, 5], [1, 2, 3], [4, 2, 6], [5, 4, 3], [5, 6, 0], [5, 6, 7], [6, 4, 1]]
/-- The shuffled `2`-edge matrix $B^2$, whose `5`-th row `[5, 5]` is degenerate. -/
def exampleCM_B2 : List (List (Fin 8)) :=
  [[1, 0], [2, 1], [3, 1], [5, 1], [5, 5], [6, 7], [7, 3], [7, 4]]
/-- The shuffled `3`-edge matrix $B^3$, which contains no degenerate rows. -/
def exampleCM_B3 : List (List (Fin 8)) :=
  [[5, 2, 6], [0, 1, 3], [5, 4, 2], [4, 6, 5], [6, 4, 1], [5, 6, 0], [0, 1, 7], [1, 2, 3]]

/-- The original `8`-vertex TO-hypergraph `H` from the configuration model worked example. -/
def exampleCM_H : TOHypergraph (Fin 8) where
  verts := Finset.univ
  edges := ((exampleCM_A2 ++ exampleCM_A3 : List (List (Fin 8))) : Multiset (List (Fin 8)))
  nodup := by decide
  two_le_length := by decide
  subset_verts _ _ v _ := Finset.mem_univ v
/-- Construct a permutation on `Fin 8` from explicit forward and inverse maps. -/
abbrev mkPerm8 (f g : Fin 8 → Fin 8)
    (h1 : ∀ x, g (f x) = x := by decide) (h2 : ∀ x, f (g x) = x := by decide) :
    Equiv.Perm (Fin 8) := ⟨f, g, h1, h2⟩
/-- Column permutations transforming `exampleCM_A2` into `exampleCM_B2`. -/
def exampleCM_Perms2 : Fin 2 → Equiv.Perm (Fin 8)
  | ⟨0, _⟩ => Equiv.refl (Fin 8)
  | ⟨1, _⟩ => mkPerm8
    (fun i ↦ match i.1 with | 0 => 6 | 1 => 3 | 2 => 5 | 3 => 7 | 4 => 2 | 5 => 4 | 6 => 1 | _ => 0)
    (fun i ↦ match i.1 with | 0 => 7 | 1 => 6 | 2 => 4 | 3 => 1 | 4 => 5 | 5 => 2 | 6 => 0 | _ => 3)
/-- Column permutations transforming `exampleCM_A3` into `exampleCM_B3`. -/
def exampleCM_Perms3 : Fin 3 → Equiv.Perm (Fin 8)
  | ⟨0, _⟩ => mkPerm8
    (fun i ↦ match i.1 with | 0 => 4 | 1 => 0 | 2 => 5 | 3 => 3 | 4 => 7 | 5 => 6 | 6 => 1 | _ => 2)
    (fun i ↦ match i.1 with | 0 => 1 | 1 => 6 | 2 => 7 | 3 => 3 | 4 => 0 | 5 => 2 | 6 => 5 | _ => 4)
  | ⟨1, _⟩ => mkPerm8
    (fun i ↦ match i.1 with | 0 => 2 | 1 => 0 | 2 => 4 | 3 => 5 | 4 => 7 | 5 => 6 | 6 => 1 | _ => 3)
    (fun i ↦ match i.1 with | 0 => 1 | 1 => 6 | 2 => 0 | 3 => 7 | 4 => 2 | 5 => 3 | 6 => 5 | _ => 4)
  | ⟨2, _⟩ => mkPerm8
    (fun i ↦ match i.1 with | 0 => 3 | 1 => 2 | 2 => 0 | 3 => 1 | 4 => 7 | 5 => 5 | 6 => 6 | _ => 4)
    (fun i ↦ match i.1 with | 0 => 2 | 1 => 3 | 2 => 1 | 3 => 0 | 4 => 7 | 5 => 5 | 6 => 6 | _ => 4)
/-- Per-tier edge tables for `exampleCM_H`. -/
def exampleCM_Tables : (k : ℕ) → List (List (Fin 8))
  | 2 => exampleCM_A2 | 3 => exampleCM_A3 | _ => []
/-- `exampleCM_Tables k` represents `exampleCM_H.kEdges k` for every `k : ℕ`. -/
lemma exampleCM_Tables_spec (k : ℕ) :
    (exampleCM_Tables k : Multiset (List (Fin 8))) = exampleCM_H.kEdges k := by
  rcases k with _ | _ | _ | _ | k <;> try decide
  have h3 : exampleCM_H.smax = 3 := by decide
  rw [TOHypergraph.kEdges_eq_zero_of_smax_lt (by omega : exampleCM_H.smax < k + 4)]; rfl
/-- Initial column permutations for `exampleCM_H`. -/
def exampleCM_InitPerms : (k : ℕ) → Fin k → Equiv.Perm (Fin (exampleCM_Tables k).length)
  | 2 => exampleCM_Perms2 | 3 => exampleCM_Perms3 | _ => fun _ ↦ Equiv.refl _
/-- The configuration model instance $H^{CM}$ of the `8`-vertex worked example (`r = 0`). -/
def exampleCM_HCM : TOHypergraph (Fin 8) :=
  toConfigurationModelOfTables exampleCM_H exampleCM_Tables exampleCM_Tables_spec 0
    exampleCM_InitPerms (fun _ t ↦ Fin.elim0 t)

/-- Verification of all properties of the `8`-vertex TO-configuration model worked example. -/
theorem workedExample_toConfigurationModel :
    shuffleColumns exampleCM_A2 2 (by decide) exampleCM_Perms2 = exampleCM_B2 ∧
      shuffleColumns exampleCM_A3 3 (by decide) exampleCM_Perms3 = exampleCM_B3 ∧
      (isDegenerateRow exampleCM_B2 ⟨4, by decide⟩ ∧ exampleCM_B2[4] = [5, 5]) ∧
      (nonDegenerateRows exampleCM_B2).length = 7 ∧
      (∀ idx : Fin exampleCM_B3.length, ¬ isDegenerateRow exampleCM_B3 idx) ∧
      exampleCM_HCM.IsSimple ∧ (exampleCM_HCM.kEdges 2).card = 7 ∧
      (∀ i : ℕ, ∀ v : Fin 8, exampleCM_HCM.posDegree 3 i v = exampleCM_H.posDegree 3 i v) ∧
      (∀ v : Fin 8, exampleCM_HCM.kDegree 3 v = exampleCM_H.kDegree 3 v) := by
  have hs2 : shuffleColumns exampleCM_A2 2 (by decide) exampleCM_Perms2 = exampleCM_B2 := by decide
  have hs3 : shuffleColumns exampleCM_A3 3 (by decide) exampleCM_Perms3 = exampleCM_B3 := by decide
  have hlen7 : (nonDegenerateRows exampleCM_B2).length = 7 := by decide
  have hnodeg3 : ∀ idx : Fin exampleCM_B3.length, ¬ isDegenerateRow exampleCM_B3 idx := by decide
  have hsmax : exampleCM_H.smax = 3 := by decide
  have hk2 : (exampleCM_HCM.kEdges 2).card = 7 := by
    rw [exampleCM_HCM, kEdges_toConfigurationModelOfTables_eq exampleCM_H exampleCM_Tables
      exampleCM_Tables_spec 0 exampleCM_InitPerms (fun _ t ↦ Fin.elim0 t) (by omega) (by omega)]
    have halg : algorithm1Tier (exampleCM_Tables 2) 2
        (tierTable_regular exampleCM_H 2 (exampleCM_Tables 2) (exampleCM_Tables_spec 2))
        0 (exampleCM_InitPerms 2) (fun t ↦ Fin.elim0 t) = nonDegenerateRows exampleCM_B2 := by
      change nonDegenerateRows (shuffleColumns exampleCM_A2 2 _ exampleCM_Perms2) = _; rw [hs2]
    rw [halg, Multiset.coe_card, hlen7]
  have hpos3 : ∀ i : ℕ, ∀ v : Fin 8, exampleCM_HCM.posDegree 3 i v = exampleCM_H.posDegree 3 i v :=
    fun i v ↦ posDegree_preserved_when_no_degenerates_ofTables exampleCM_H exampleCM_Tables
      exampleCM_Tables_spec 0 exampleCM_InitPerms (fun _ t ↦ Fin.elim0 t) (by omega)
      (by rw [hsmax]) (by
        let hreg3 := tierTable_regular exampleCM_H 3 (exampleCM_Tables 3) (exampleCM_Tables_spec 3)
        have hloop : algorithm1Loop (shuffleColumns (exampleCM_Tables 3) 3 hreg3
            (exampleCM_InitPerms 3)) 3 (shuffleColumns_regular _ 3 hreg3 _) 0
            (liftRerollPerms (shuffleColumns_length _ 3 hreg3 _).symm (fun t ↦ Fin.elim0 t)) =
            exampleCM_B3 := hs3
        exact fun idx h ↦ hnodeg3 _ ((isDegenerateRow_congr hloop idx).mp h)) i v
  exact ⟨hs2, hs3, by decide, hlen7, hnodeg3, isSimple_toConfigurationModelOfTables exampleCM_H
    exampleCM_Tables exampleCM_Tables_spec 0 exampleCM_InitPerms (fun _ t ↦ Fin.elim0 t),
    hk2, hpos3, fun v ↦ by
      simp_rw [TOHypergraph.kDegree_eq_sum_posDegree]
      exact Finset.sum_congr rfl fun i _ ↦ hpos3 i v⟩

end ConfigurationModel

/-! ### $I$-combined configuration model $H^{ICM}$ -/

section ICombined

/-- The multiset pool $A = \biguplus_{i \in I} \biguplus_{e \in E^i} e$ of vertex occurrences. -/
def iCombinedPool {V : Type*} (H : TOHypergraph V) (I : Finset ℕ) : Multiset V :=
  ∑ i ∈ I, ((H.kEdges i).map fun e : List V ↦ (e : Multiset V)).sum

private lemma count_sum_list_coe_of_nodup {V : Type*} [DecidableEq V]
    (s : Multiset (List V)) (hnod : ∀ e ∈ s, e.Nodup) (v : V) :
    ((s.map fun e : List V ↦ (e : Multiset V)).sum).count v =
      (s.filter fun e : List V ↦ v ∈ e).card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons e s ih =>
    have he : e.Nodup := hnod e (Multiset.mem_cons_self _ _)
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.count_add, Multiset.coe_count,
      Multiset.filter_cons, ih (fun e' he' ↦ hnod e' (Multiset.mem_cons_of_mem he'))]
    by_cases hv : v ∈ e
    · rw [List.count_eq_one_of_mem he hv, ite_eq_left hv]; simp [add_comm]
    · rw [List.count_eq_zero.mpr hv, ite_eq_right hv]; simp

/-- The multiplicity of every vertex `v` in `iCombinedPool H I` equals `H.iDegree I v`. -/
theorem count_iCombinedPool_eq_iDegree {V : Type*} [DecidableEq V]
    (H : TOHypergraph V) (I : Finset ℕ) (v : V) :
    (iCombinedPool H I).count v = H.iDegree I v := by
  rw [iCombinedPool, TOHypergraph.iDegree_def]
  have hsum : ∀ (J : Finset ℕ) (f : ℕ → Multiset V),
      (∑ i ∈ J, f i).count v = ∑ i ∈ J, (f i).count v := fun J f ↦ by
    induction J using Finset.induction_on with
    | empty => simp
    | @insert a J ha ih => rw [Finset.sum_insert ha, Multiset.count_add, ih, Finset.sum_insert ha]
  rw [hsum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [TOHypergraph.kDegree_def]
  exact count_sum_list_coe_of_nodup (H.kEdges i)
    (fun e he ↦ H.nodup e (TOHypergraph.mem_kEdges.mp he).1) v

private lemma mem_sum_map_coe {V : Type*} {s : Multiset (List V)} {v : V} :
    v ∈ (s.map fun e : List V ↦ (e : Multiset V)).sum → ∃ e ∈ s, v ∈ e := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons e s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.mem_add, Multiset.mem_cons]
    rintro (hv | hv)
    · exact ⟨e, Or.inl rfl, Multiset.mem_coe.mp hv⟩
    · obtain ⟨e', he', hv'⟩ := ih hv; exact ⟨e', Or.inr he', hv'⟩

private lemma mem_iCombinedPool {V : Type*} {H : TOHypergraph V} {I : Finset ℕ} {v : V} :
    v ∈ iCombinedPool H I → v ∈ H.verts := by
  classical intro hv; rw [iCombinedPool, Multiset.mem_sum] at hv
  obtain ⟨i, _, hiv⟩ := hv; obtain ⟨e, he, hve⟩ := mem_sum_map_coe hiv
  exact H.subset_verts e (TOHypergraph.mem_kEdges.mp he).1 v hve

/-- The cardinality of `iCombinedPool H I` equals `∑ v ∈ H.verts, H.iDegree I v` and
`∑ i ∈ I, i * (H.kEdges i).card`. -/
theorem card_iCombinedPool_eq_sum_iDegree {V : Type*} [DecidableEq V]
    (H : TOHypergraph V) (I : Finset ℕ) :
    (iCombinedPool H I).card = ∑ v ∈ H.verts, H.iDegree I v ∧
      (iCombinedPool H I).card = ∑ i ∈ I, i * (H.kEdges i).card := by
  have h1 : (iCombinedPool H I).card = ∑ v ∈ H.verts, H.iDegree I v := by
    have hsum : ∀ (s : Multiset V), (∀ v ∈ s, v ∈ H.verts) →
        ∑ v ∈ H.verts, s.count v = s.card := fun s hs ↦ by
      induction s using Multiset.induction_on with
      | empty => simp
      | @cons a s ih =>
        have ha : a ∈ H.verts := hs a (Multiset.mem_cons_self _ _)
        simp only [Multiset.count_cons, Finset.sum_add_distrib,
          ih (fun v hv ↦ hs v (Multiset.mem_cons_of_mem hv)), Multiset.card_cons]
        rw [show (∑ x ∈ H.verts, if x = a then (1 : ℕ) else 0) = 1 by
          simp [Finset.sum_ite_eq', ha], add_comm]
    rw [← hsum (iCombinedPool H I) (fun _ ↦ mem_iCombinedPool)]
    exact Finset.sum_congr rfl fun v _ ↦ count_iCombinedPool_eq_iDegree H I v
  exact ⟨h1, h1.trans (TOHypergraph.sum_iDegree_eq H I)⟩

/-- Split a flat vertex list `xs` sequentially into consecutive slices of lengths `sizes`. -/
def splitIntoSlots {V : Type*} : List ℕ → List V → List (List V)
  | [], _ => []
  | s :: ss, xs => xs.take s :: splitIntoSlots ss (xs.drop s)
/-- Number of slices produced by `splitIntoSlots sizes xs` equals `sizes.length`. -/
lemma splitIntoSlots_length {V : Type*} (sizes : List ℕ) (xs : List V) :
    (splitIntoSlots sizes xs).length = sizes.length := by
  induction sizes generalizing xs with | nil => rfl | cons _ _ ih => simp [splitIntoSlots, ih]
/-- Length of the `idx`-th slice of `splitIntoSlots sizes xs` when `sizes.sum = xs.length`. -/
lemma splitIntoSlots_row_length {V : Type*} (sizes : List ℕ) (xs : List V)
    (hsum : sizes.sum = xs.length) (idx : Fin sizes.length) :
    ((splitIntoSlots sizes xs)[idx.1]'(by simp [splitIntoSlots_length])).length = sizes[idx.1] := by
  induction sizes generalizing xs with
  | nil => exact Fin.elim0 idx
  | cons s ss ih =>
    rcases idx with ⟨_ | idx, hlt⟩
    · simp only [splitIntoSlots, List.getElem_cons_zero, List.length_take]
      simp only [List.sum_cons] at hsum; omega
    · simp only [splitIntoSlots, List.getElem_cons_succ]; simp only [List.sum_cons] at hsum
      exact ih (xs.drop s) (by simp; omega) ⟨idx, Nat.succ_lt_succ_iff.mp hlt⟩
/-- Flattening `splitIntoSlots sizes xs` recovers `xs` when `sizes.sum = xs.length`. -/
lemma splitIntoSlots_flatten {V : Type*} (sizes : List ℕ) (xs : List V)
    (hsum : sizes.sum = xs.length) : (splitIntoSlots sizes xs).flatten = xs := by
  induction sizes generalizing xs with
  | nil =>
    simp only [List.sum_nil] at hsum; rw [splitIntoSlots, List.flatten_nil]
    exact (List.eq_nil_of_length_eq_zero hsum.symm).symm
  | cons s ss ih =>
    simp only [List.sum_cons] at hsum; simp only [splitIntoSlots, List.flatten_cons]
    rw [ih (xs.drop s) (by simp; omega), List.take_append_drop]

private lemma coe_flatten_eq_sum_map {V : Type*} (L : List (List V)) :
    (L.flatten : Multiset V) =
      ((L : Multiset (List V)).map fun e : List V ↦ (e : Multiset V)).sum := by
  induction L with | nil => simp | cons _ _ ih => simp [List.flatten_cons, ← Multiset.coe_add, ih]

private lemma iCombinedPool_eq_filter_flatten_multiset {V : Type*}
    (H : TOHypergraph V) (I : Finset ℕ) (edgesI : List (List V))
    (hedges : (edgesI : Multiset (List V)) = H.edges.filter fun e ↦ e.length ∈ I) :
    (edgesI.flatten : Multiset V) = iCombinedPool H I := by
  classical
  ext v; rw [coe_flatten_eq_sum_map, count_iCombinedPool_eq_iDegree]
  have hnod : ∀ e ∈ (edgesI : Multiset (List V)), e.Nodup := fun e he ↦
    H.nodup e (Multiset.mem_filter.mp (hedges ▸ he)).1
  rw [count_sum_list_coe_of_nodup _ hnod v, hedges, Multiset.filter_filter,
    TOHypergraph.iDegree_eq_card_filter]
  congr 1; exact Multiset.filter_congr fun _ _ ↦ and_comm

/-- Redistribute `iCombinedPool H I` into slots of sizes `(|e|)_{e ∈ E^I}` via `π`. -/
def iCombinedRedistribution {V : Type*} (H : TOHypergraph V) (I : Finset ℕ) (edgesI : List (List V))
    (hedges : (edgesI : Multiset (List V)) = H.edges.filter fun e ↦ e.length ∈ I)
    (π : Equiv.Perm (Fin (iCombinedPool H I).card)) : List (List V) :=
  have hlen : edgesI.flatten.length = (iCombinedPool H I).card := by
    rw [← Multiset.coe_card, iCombinedPool_eq_filter_flatten_multiset H I edgesI hedges]
  splitIntoSlots (edgesI.map List.length) (List.ofFn fun idx : Fin (iCombinedPool H I).card ↦
    edgesI.flatten[(π idx).1]'(by rw [hlen]; exact (π idx).isLt))
/-- Total stub multiplicity of vertex `v` across all rows of `rows` whose length belongs to `I`. -/
def stubIDegree {V : Type*} [DecidableEq V] (rows : List (List V)) (I : Finset ℕ) (v : V) : ℕ :=
  (rows.map fun r ↦ if r.length ∈ I then r.count v else 0).sum
private lemma count_flatten_eq_sum_count {V : Type*} [DecidableEq V]
    (L : List (List V)) (v : V) : L.flatten.count v = (L.map fun r ↦ r.count v).sum := by
  induction L with | nil => simp | cons _ _ ih => simp [List.flatten_cons, List.count_append, ih]

private lemma iCombinedRedistribution_spec {V : Type*}
    (H : TOHypergraph V) (I : Finset ℕ) (edgesI : List (List V))
    (hedges : (edgesI : Multiset (List V)) = H.edges.filter fun e ↦ e.length ∈ I)
    (π : Equiv.Perm (Fin (iCombinedPool H I).card)) :
    ∃ permuted : List V, (edgesI.map List.length).sum = permuted.length ∧
      (permuted : Multiset V) = iCombinedPool H I ∧
      iCombinedRedistribution H I edgesI hedges π =
        splitIntoSlots (edgesI.map List.length) permuted := by
  have hlen : edgesI.flatten.length = (iCombinedPool H I).card := by
    rw [← Multiset.coe_card, iCombinedPool_eq_filter_flatten_multiset H I edgesI hedges]
  let permuted : List V := List.ofFn fun idx : Fin (iCombinedPool H I).card ↦
    edgesI.flatten[(π idx).1]'(by rw [hlen]; exact (π idx).isLt)
  refine ⟨permuted, by rw [List.length_ofFn, ← hlen, List.length_flatten], ?_, rfl⟩
  let L0 := edgesI.flatten
  let e := (Fin.castOrderIso hlen.symm).toEquiv
  have h1 : permuted = List.ofFn fun idx ↦ L0[((castPerm hlen.symm π) (e idx)).1] :=
    List.ext_getElem (by simp [permuted]) fun _ _ _ ↦ by simp [permuted, e, castPerm, L0]
  have h2 : L0 = List.ofFn fun idx ↦ L0[(e idx).1] :=
    List.ext_getElem (by simp [hlen, L0]) fun _ _ _ ↦ by simp [e]
  have hperm : (permuted : Multiset V) = (L0 : Multiset V) := by
    rw [h1]; conv_rhs => rw [h2]
    exact multiset_ofFn_perm e (fun j : Fin L0.length ↦ L0[j.1]) (castPerm hlen.symm π)
  exact hperm.trans (iCombinedPool_eq_filter_flatten_multiset H I edgesI hedges)
private lemma mem_iCombinedRedistribution_length_mem {V : Type*}
    (H : TOHypergraph V) (I : Finset ℕ) (edgesI : List (List V))
    (hedges : (edgesI : Multiset (List V)) = H.edges.filter fun e ↦ e.length ∈ I)
    (π : Equiv.Perm (Fin (iCombinedPool H I).card))
    {r : List V} (hr : r ∈ iCombinedRedistribution H I edgesI hedges π) : r.length ∈ I := by
  obtain ⟨permuted, hsum, _, hreq⟩ := iCombinedRedistribution_spec H I edgesI hedges π
  rw [hreq] at hr; obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr
  have hk' : k < (edgesI.map List.length).length := by simpa [splitIntoSlots_length] using hk
  rw [splitIntoSlots_row_length (edgesI.map List.length) permuted hsum ⟨k, hk'⟩, List.getElem_map]
  have he : edgesI[k]'(by simpa using hk') ∈ (edgesI : Multiset (List V)) :=
    Multiset.mem_coe.mpr (List.getElem_mem _)
  rw [hedges, Multiset.mem_filter] at he; exact he.2
private lemma flatten_iCombinedRedistribution_multiset {V : Type*}
    (H : TOHypergraph V) (I : Finset ℕ) (edgesI : List (List V))
    (hedges : (edgesI : Multiset (List V)) = H.edges.filter fun e ↦ e.length ∈ I)
    (π : Equiv.Perm (Fin (iCombinedPool H I).card)) :
    ((iCombinedRedistribution H I edgesI hedges π).flatten : Multiset V) = iCombinedPool H I := by
  obtain ⟨permuted, hsum, hp, hreq⟩ := iCombinedRedistribution_spec H I edgesI hedges π
  rw [hreq, splitIntoSlots_flatten (edgesI.map List.length) permuted hsum, hp]

/-- Before degenerate removal, `iCombinedRedistribution` preserves `H.iDegree I v`. -/
theorem stubIDegree_iCombinedRedistribution_eq {V : Type*} [DecidableEq V]
    (H : TOHypergraph V) (I : Finset ℕ) (edgesI : List (List V))
    (hedges : (edgesI : Multiset (List V)) = H.edges.filter fun e ↦ e.length ∈ I)
    (π : Equiv.Perm (Fin (iCombinedPool H I).card)) (v : V) :
    stubIDegree (iCombinedRedistribution H I edgesI hedges π) I v = H.iDegree I v := by
  rw [stubIDegree, List.map_congr_left fun r hr ↦
    ite_eq_left (mem_iCombinedRedistribution_length_mem H I edgesI hedges π hr),
    ← count_flatten_eq_sum_count, ← Multiset.coe_count, flatten_iCombinedRedistribution_multiset,
    count_iCombinedPool_eq_iDegree]
/-- Construct a pre-simplification TO-hypergraph from duplicate-free rows. -/
def toPreSimpleTOHypergraph {V : Type*} (verts : Finset V) (rows : List (List V))
    (hnod : ∀ r ∈ rows, r.Nodup) (hlen : ∀ r ∈ rows, 2 ≤ r.length)
    (hsub : ∀ r ∈ rows, ∀ v ∈ r, v ∈ verts) : TOHypergraph V where
  verts := verts
  edges := (rows : Multiset (List V))
  nodup r hr := hnod r (Multiset.mem_coe.mp hr)
  two_le_length r hr := hlen r (Multiset.mem_coe.mp hr)
  subset_verts r hr v hv := hsub r (Multiset.mem_coe.mp hr) v hv

/-- When all redistributed slots of `iCombinedRedistribution` have distinct vertices, the resulting
pre-simplification TO-hypergraph has exact `I`-degree `H.iDegree I v` at every vertex `v`. -/
theorem iDegree_toPreSimpleTOHypergraph_iCombinedRedistribution {V : Type*} [DecidableEq V]
    (H : TOHypergraph V) (I : Finset ℕ) (edgesI : List (List V))
    (hedges : (edgesI : Multiset (List V)) = H.edges.filter fun e ↦ e.length ∈ I)
    (π : Equiv.Perm (Fin (iCombinedPool H I).card))
    (hnod : ∀ r ∈ iCombinedRedistribution H I edgesI hedges π, r.Nodup)
    (hlen : ∀ r ∈ iCombinedRedistribution H I edgesI hedges π, 2 ≤ r.length)
    (hsub : ∀ r ∈ iCombinedRedistribution H I edgesI hedges π, ∀ v ∈ r, v ∈ H.verts) (v : V) :
    (toPreSimpleTOHypergraph H.verts (iCombinedRedistribution H I edgesI hedges π)
      hnod hlen hsub).iDegree I v = H.iDegree I v := by
  let rows := iCombinedRedistribution H I edgesI hedges π
  rw [TOHypergraph.iDegree_eq_card_filter]
  change ((rows : Multiset (List V)).filter fun e ↦ e.length ∈ I ∧ v ∈ e).card = H.iDegree I v
  have hfilt : ((rows : Multiset (List V)).filter fun e ↦ e.length ∈ I ∧ v ∈ e) =
      ((rows : Multiset (List V)).filter fun e ↦ v ∈ e) :=
    Multiset.filter_congr fun e he ↦ by
      simp [mem_iCombinedRedistribution_length_mem H I edgesI hedges π (Multiset.mem_coe.mp he)]
  rw [hfilt, ← count_sum_list_coe_of_nodup (rows : Multiset (List V))
    (fun e he ↦ hnod e (Multiset.mem_coe.mp he)) v, ← coe_flatten_eq_sum_map,
    flatten_iCombinedRedistribution_multiset, count_iCombinedPool_eq_iDegree]

/-- Construct the simple $I$-combined configuration model $H^{ICM}$ from an explicit list `edgesI`
of the `I`-tier hyperedges of `H` and a pool permutation `π`. -/
def toICombinedConfigurationModelOfEdges {V : Type*} [DecidableEq V]
    (H : TOHypergraph V) (I : Finset ℕ) (edgesI : List (List V))
    (hedges : (edgesI : Multiset (List V)) = H.edges.filter fun e ↦ e.length ∈ I)
    (π : Equiv.Perm (Fin (iCombinedPool H I).card)) : TOHypergraph V :=
  toSimpleTOHypergraph H.verts (iCombinedRedistribution H I edgesI hedges π)
/-- The simple $I$-combined configuration model $H^{ICM}$ obtained by permuting `iCombinedPool H I`
via `π`, partitioning into `I`-tier slots, and discarding degenerate rows. -/
noncomputable def toICombinedConfigurationModel {V : Type*} [DecidableEq V] (H : TOHypergraph V)
    (I : Finset ℕ) (π : Equiv.Perm (Fin (iCombinedPool H I).card)) : TOHypergraph V :=
  toICombinedConfigurationModelOfEdges H I (H.edges.filter fun e ↦ e.length ∈ I).toList
    (Multiset.coe_toList _) π
/-- Every `toICombinedConfigurationModelOfEdges` instance is a simple TO-hypergraph. -/
theorem isSimple_toICombinedConfigurationModelOfEdges {V : Type*} [DecidableEq V]
    (H : TOHypergraph V) (I : Finset ℕ) (edgesI : List (List V))
    (hedges : (edgesI : Multiset (List V)) = H.edges.filter fun e ↦ e.length ∈ I)
    (π : Equiv.Perm (Fin (iCombinedPool H I).card)) :
    (toICombinedConfigurationModelOfEdges H I edgesI hedges π).IsSimple :=
  isSimple_toSimpleTOHypergraph H.verts _
/-- Every `toICombinedConfigurationModel` instance is a simple TO-hypergraph. -/
theorem isSimple_toICombinedConfigurationModel {V : Type*} [DecidableEq V] (H : TOHypergraph V)
    (I : Finset ℕ) (π : Equiv.Perm (Fin (iCombinedPool H I).card)) :
    (toICombinedConfigurationModel H I π).IsSimple :=
  isSimple_toICombinedConfigurationModelOfEdges H I _ _ π
/-- Every hyperedge of `toICombinedConfigurationModelOfEdges` has size in `I`. -/
theorem length_mem_I_of_mem_toICombinedConfigurationModelOfEdges {V : Type*} [DecidableEq V]
    (H : TOHypergraph V) (I : Finset ℕ) (edgesI : List (List V))
    (hedges : (edgesI : Multiset (List V)) = H.edges.filter fun e ↦ e.length ∈ I)
    (π : Equiv.Perm (Fin (iCombinedPool H I).card))
    {e : List V} (he : e ∈ (toICombinedConfigurationModelOfEdges H I edgesI hedges π).edges) :
    e.length ∈ I :=
  mem_iCombinedRedistribution_length_mem H I edgesI hedges π
    (mem_nonDegenerateRows_iff.mp (List.mem_filter.mp (Multiset.mem_coe.mp he)).1).1

/-- Finite sample space of pool permutations for the `I`-combined configuration model of `H`. -/
def ICMShuffleSpace {V : Type*} (H : TOHypergraph V) (I : Finset ℕ) : Type :=
  Equiv.Perm (Fin (iCombinedPool H I).card)
/-- `ICMShuffleSpace H I` is finite. -/
instance instFintypeICMShuffleSpace {V : Type*} (H : TOHypergraph V) (I : Finset ℕ) :
    Fintype (ICMShuffleSpace H I) :=
  inferInstanceAs (Fintype (Equiv.Perm (Fin (iCombinedPool H I).card)))
/-- `ICMShuffleSpace H I` is inhabited by the identity permutation. -/
instance instInhabitedICMShuffleSpace {V : Type*} (H : TOHypergraph V) (I : Finset ℕ) :
    Inhabited (ICMShuffleSpace H I) := ⟨Equiv.refl _⟩
/-- Discrete measurable space on `ICMShuffleSpace H I`. -/
instance instMeasurableSpaceICMShuffleSpace {V : Type*} (H : TOHypergraph V) (I : Finset ℕ) :
    MeasurableSpace (ICMShuffleSpace H I) := ⊤
/-- Singletons in `ICMShuffleSpace H I` are measurable. -/
instance instMeasurableSingletonClassICMShuffleSpace {V : Type*} (H : TOHypergraph V)
    (I : Finset ℕ) : MeasurableSingletonClass (ICMShuffleSpace H I) := ⟨fun _ ↦ trivial⟩
/-- Uniform probability measure on `ICMShuffleSpace H I`. -/
noncomputable def iCMShuffleMeasure {V : Type*} (H : TOHypergraph V) (I : Finset ℕ) :
    Measure (ICMShuffleSpace H I) := uniformOn Set.univ
/-- `iCMShuffleMeasure H I` is a probability measure. -/
instance isProbabilityMeasure_iCMShuffleMeasure {V : Type*} (H : TOHypergraph V) (I : Finset ℕ) :
    IsProbabilityMeasure (iCMShuffleMeasure H I) :=
  isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty

/-- Sample $H^{ICM}$ generated from `H` and `ω : ICMShuffleSpace H I`. -/
noncomputable def iCMSample {V : Type*} [DecidableEq V] (H : TOHypergraph V) (I : Finset ℕ)
    (ω : ICMShuffleSpace H I) : TOHypergraph V := toICombinedConfigurationModel H I ω
/-- Every `iCMSample H I ω` is a simple TO-hypergraph. -/
theorem isSimple_iCMSample {V : Type*} [DecidableEq V] (H : TOHypergraph V) (I : Finset ℕ)
    (ω : ICMShuffleSpace H I) : (iCMSample H I ω).IsSimple :=
  isSimple_toICombinedConfigurationModel H I ω
/-- `iCMSample H I ω` preserves the vertex set `H.verts`. -/
@[simp] lemma verts_iCMSample {V : Type*} [DecidableEq V] (H : TOHypergraph V) (I : Finset ℕ)
    (ω : ICMShuffleSpace H I) : (iCMSample H I ω).verts = H.verts := rfl

/-- Expected value of an observable `f : TOHypergraph V → ℝ` under $H^{ICM}$. -/
noncomputable def iCMExpectation {V : Type*} [DecidableEq V] (H : TOHypergraph V) (I : Finset ℕ)
    (f : TOHypergraph V → ℝ) : ℝ := ∫ ω, f (iCMSample H I ω) ∂(iCMShuffleMeasure H I)
/-- Definitional unfolding of `iCMExpectation`. -/
lemma iCMExpectation_def {V : Type*} [DecidableEq V] (H : TOHypergraph V) (I : Finset ℕ)
    (f : TOHypergraph V → ℝ) :
    iCMExpectation H I f = ∫ ω, f (iCMSample H I ω) ∂(iCMShuffleMeasure H I) := rfl
/-- Evaluation of `iCMExpectation` as the finite uniform average over `ICMShuffleSpace`. -/
theorem iCMExpectation_eq_sum {V : Type*} [DecidableEq V] (H : TOHypergraph V) (I : Finset ℕ)
    (f : TOHypergraph V → ℝ) :
    iCMExpectation H I f = (∑ ω : ICMShuffleSpace H I, f (iCMSample H I ω)) /
      (Fintype.card (ICMShuffleSpace H I) : ℝ) := integral_uniformOn_univ_eq_sum _
/-- Expectation of a constant observable under `iCMExpectation` equals the constant. -/
@[simp] theorem iCMExpectation_const {V : Type*} [DecidableEq V] (H : TOHypergraph V) (I : Finset ℕ)
    (c : ℝ) : iCMExpectation H I (fun _ ↦ c) = c := by simp [iCMExpectation, iCMShuffleMeasure]
/-- Nonnegativity of `iCMExpectation` for observables nonnegative on all samples. -/
theorem iCMExpectation_nonneg {V : Type*} [DecidableEq V] (H : TOHypergraph V) (I : Finset ℕ)
    {f : TOHypergraph V → ℝ} (hf : ∀ ω, 0 ≤ f (iCMSample H I ω)) :
    0 ≤ iCMExpectation H I f := integral_nonneg hf

/-- Reference `2`-edge hypergraph on `Fin 3` separating singleton $H^{ICM}$ (`I = {2}`) from
$H^{CM}$. -/
def singletonWitnessH : TOHypergraph (Fin 3) where
  verts := Finset.univ
  edges := ([[0, 1], [1, 2]] : List (List (Fin 3)))
  nodup := by decide
  two_le_length := by decide
  subset_verts _ _ v _ := Finset.mem_univ v

/-- Explicit witness for `I = {2}` showing that an actual redistributed instance
`H_icm = toSimpleTOHypergraph H.verts (iCombinedRedistribution H {2} edgesI hedges π)` of $H^{ICM}$
preserves `kDegree 2` and `iDegree {2}` for every vertex while altering `posDegree 2 1`. -/
theorem exists_singleton_iCombined_not_preserving_posDegree :
    ∃ (H H_icm : TOHypergraph (Fin 3)) (edgesI : List (List (Fin 3)))
      (hedges : (edgesI : Multiset (List (Fin 3))) =
        H.edges.filter fun e ↦ e.length ∈ ({2} : Finset ℕ))
      (π : Equiv.Perm (Fin (iCombinedPool H {2}).card)),
      H_icm = toSimpleTOHypergraph H.verts (iCombinedRedistribution H {2} edgesI hedges π) ∧
        H.IsSimple ∧ H_icm.IsSimple ∧ (∀ v : Fin 3, H_icm.kDegree 2 v = H.kDegree 2 v) ∧
        (∀ v : Fin 3, H_icm.iDegree {2} v = H.iDegree {2} v) ∧
        H_icm.posDegree 2 1 0 ≠ H.posDegree 2 1 0 := by
  let edgesI : List (List (Fin 3)) := [[0, 1], [1, 2]]
  have hedges : (edgesI : Multiset (List (Fin 3))) =
      singletonWitnessH.edges.filter fun e ↦ e.length ∈ ({2} : Finset ℕ) := by decide
  have hcard : (iCombinedPool singletonWitnessH {2}).card = 4 := by decide
  let π : Equiv.Perm (Fin (iCombinedPool singletonWitnessH {2}).card) :=
    castPerm hcard.symm (Equiv.swap (0 : Fin 4) (1 : Fin 4))
  have hred : iCombinedRedistribution singletonWitnessH {2} edgesI hedges π = [[1, 0], [1, 2]] := by
    decide +revert
  let H_icm := toSimpleTOHypergraph singletonWitnessH.verts
    (iCombinedRedistribution singletonWitnessH {2} edgesI hedges π)
  have hicm_eq : H_icm = {
      verts := Finset.univ, edges := ([[1, 0], [1, 2]] : List (List (Fin 3))),
      nodup := by decide, two_le_length := by decide,
      subset_verts := fun _ _ v _ ↦ Finset.mem_univ v } := by
    ext1; · rfl
    change (((nonDegenerateRows (iCombinedRedistribution singletonWitnessH {2}
      edgesI hedges π)).filter _) : Multiset (List (Fin 3))) = _
    rw [hred]; decide
  refine ⟨singletonWitnessH, H_icm, edgesI, hedges, π, rfl, ?_, isSimple_toSimpleTOHypergraph _ _,
    fun v ↦ by rw [hicm_eq]; fin_cases v <;> decide,
    fun v ↦ by rw [hicm_eq]; fin_cases v <;> decide, by rw [hicm_eq]; decide⟩
  rw [TOHypergraph.isSimple_def]; change (edgesI : Multiset (List (Fin 3))).Nodup; decide

end ICombined

end Papers.arxiv_2609_01624
