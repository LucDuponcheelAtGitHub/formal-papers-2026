module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angshul Majumdar, "Universal NP-Hardness of
   Clustering under General Utilities", arXiv:2603.00210 (v1), https://arxiv.org/abs/2603.00210.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.FacilityLocationHardness
public import Papers.arxiv_2603_00210.CaseStudiesPrototypeGMM

import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListBinaryLookup
import CslibFrontier.Foundations.Data.List.GetD
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Case Studies in Clustering Paradigms: Mean Shift and Affinity Propagation

This module formalizes Sections 4.9 and 4.10 of Angshul Majumdar, *"Universal NP-Hardness of
Clustering under General Utilities"* (`arXiv:2603.00210`), under standard Lean axioms:

- **Section 4.9 — Mean Shift (`k`-Mode / Exemplar Selection)** (`gaussianKDE`, `meanShiftStep`,
  `uMSNeg`, `polyTimeVerifiable_uMSNeg`, counterexample
  `meanShift_exemplar_gt_ucp_counterexample` + sharp self-maximality repair
  `meanShift_ucp_equivalence` for `prop:ms:ucp` at `main.tex:1438`, `self_max_neg_of_metric`,
  `self_max_neg_sq_of_metric`, and `ucpDecision_uMSNeg_npComplete` for `thm:ms:nphard` at
  `main.tex:1455`).
- **Section 4.10 — Affinity Propagation (`IsAPFeasible`, `apPartition`)**
  (`ap_binary_facility_doubleCount_counterexample`,
  `ap_binary_facility_missingSelfAssign_counterexample`, and repaired
  `ap_binary_facility_equivalence` for `eq:ap:facility` at `main.tex:1519`,
  `ap_ucp_specialization` for `prop:ap:ucp` at `main.tex:1545`, `UFLProblem` for `def:ufl` at
  `main.tex:1562`, `APDecision`, `polyTimeReducible_UFL_APDecision`, `apDecision_npComplete`, and
  `ucpDecision_uAPNeg_npComplete` for `thm:ap:nphard` at `main.tex:1572`).
-/

public section

namespace Papers.arxiv_2603_00210

open Finset PaperLib PaperLib.Statistics.Clustering PaperLib.Computability.Complexity
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private lemma sum_map_range_rat_ea (n : ℕ) (f : ℕ → ℚ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ, List.map_singleton, List.sum_singleton]

private lemma eval_dite_pos {α : Sort*} {P : Prop} {_ : Decidable P} (h : P)
    {t : P → α} {e : ¬P → α} : dite P t e = t h := by split_ifs; rfl

private lemma eval_dite_neg {α : Sort*} {P : Prop} {_ : Decidable P} (h : ¬P)
    {t : P → α} {e : ¬P → α} : dite P t e = e h := by split_ifs; rfl

private lemma eval_ite_pos {α : Sort*} {P : Prop} {_ : Decidable P} (h : P) {t e : α} :
    ite P t e = t := by split_ifs; rfl

private lemma eval_ite_neg {α : Sort*} {P : Prop} {_ : Decidable P} (h : ¬P) {t e : α} :
    ite P t e = e := by split_ifs; rfl

/-! ### 1. Section 4.9: Mean Shift (`k`-Mode / Exemplar Selection) (`main.tex:1390–1467`) -/

/-- Gaussian kernel density estimator `f̂_h(x) = n⁻¹ ∑_{i=1}^n φ_h(x - x_i)` (`eq:ms:kde`,
`main.tex:1397`). -/
@[expose]
noncomputable def gaussianKDE {n p : ℕ} (pts : Fin n → Fin p → ℝ) (h : ℝ) (x : Fin p → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, sphericalGaussianDensity (pts i) h x

/-- Gaussian mean-shift fixed-point update map (`eq:ms:update`, `main.tex:1406`). -/
@[expose]
noncomputable def meanShiftStep {n p : ℕ} (pts : Fin n → Fin p → ℝ) (h : ℝ)
    (x : Fin p → ℝ) (r : Fin p) : ℝ :=
  (∑ i : Fin n, pts i r * sphericalGaussianDensity (pts i) h x) /
    ∑ i : Fin n, sphericalGaussianDensity (pts i) h x

/-- Canonical negated-distance mean-shift exemplar utility
`U_MS(Π; d) = ∑_{C ∈ Π} max_{e ∈ C} ∑_{i ∈ C} (- d(i, e))` (`eq:ms:U_ms`, `main.tex:1417, 1432`).
-/
@[expose]
def uMSNeg : PartitionUtilityFamily :=
  fun P d ↦ exemplarUtility (fun i j ↦ - d i j) P

/-- Squared-distance mean-shift exemplar utility
`U_MS^{(2)}(Π; d) = ∑_{C ∈ Π} max_{e ∈ C} ∑_{i ∈ C} (- d(i, e)²)` (`main.tex:1417`). -/
@[expose]
def uMSSq : PartitionUtilityFamily :=
  fun P d ↦ exemplarUtility (fun i j ↦ - (d i j) ^ 2) P

/-- Pointwise identity `uMSNeg = uMed` (`exemplarUtility (-d) = - kMedianCost d`). -/
theorem uMSNeg_eq_uMed {n : ℕ} (P : Finpartition (univ : Finset (Fin n)))
    (d : Fin n → Fin n → ℚ) :
    uMSNeg P d = uMed P d := by
  unfold uMSNeg
  rw [uMed_eq_neg_kMedianCost]
  exact exemplarUtility_neg_eq_neg_kMedianCost d P

/-- `uMSNeg` satisfies Assumption 3.2 (`PolyTimeVerifiable`, `main.tex:1436`). -/
theorem polyTimeVerifiable_uMSNeg : PolyTimeVerifiable uMSNeg := by
  obtain ⟨evalCode, hpoly, hspec⟩ := polyTimeVerifiable_uMed
  exact ⟨evalCode, hpoly, fun x assign h ↦
    (hspec x assign h).trans (uMSNeg_eq_uMed (partitionOfAssign h) (ucpDist x)).symm⟩

/-- Every metric instance `d` satisfies self-similarity maximality `∀ j e, - d j e ≤ - d j j`
for `s(i, j) = - d(i, j)` (`main.tex:1417`). -/
theorem self_max_neg_of_metric {V : Type*} {d : V → V → ℚ} (hd : IsMetricInstanceOn d)
    (j e : V) : - d j e ≤ - d j j := by
  rw [(hd.2.1 j j).mpr rfl, neg_zero, neg_nonpos]
  exact hd.1 j e

/-- Every metric instance `d` satisfies self-similarity maximality
`∀ j e, - (d j e)² ≤ - (d j j)²` for `s(i, j) = - d(i, j)²` (`main.tex:1417`). -/
theorem self_max_neg_sq_of_metric {V : Type*} {d : V → V → ℚ} (hd : IsMetricInstanceOn d)
    (j e : V) : - (d j e) ^ 2 ≤ - (d j j) ^ 2 := by
  rw [(hd.2.1 j j).mpr rfl]
  have hnn : (0 : ℚ) ≤ (d j e) ^ 2 := sq_nonneg _
  linarith

/-- **Counterexample to Unconstrained Similarity Equality in Proposition 4.24 (`prop:ms:ucp`,
`main.tex:1438`)**: on the `2`-point metric space `V = Fin 2` with `d = graphDist ⊤` (`d(0, 1) = 1`,
`d(0, 0) = d(1, 1) = 0`), the metric-computable similarity `s(i, j) := d(i, j)` violates
`s(j, e) ≤ s(j, j)`: for `k = 2`, the swap exemplar assignment `E = {0, 1}`, `a(0) = 1, a(1) = 0`
achieves `Sim(E, a) = 2`, whereas every `2`-partition of `Fin 2` has singleton blocks and achieves
`exemplarUtility s Π = 0 < 2`. -/
theorem meanShift_exemplar_gt_ucp_counterexample :
    let d : Fin 2 → Fin 2 → ℚ := graphDist (R := ℚ) (⊤ : SimpleGraph (Fin 2))
    let s : Fin 2 → Fin 2 → ℚ := d
    let E : Finset (Fin 2) := univ
    let a : Fin 2 → E := fun i ↦ if i = 0 then ⟨1, mem_univ 1⟩ else ⟨0, mem_univ 0⟩
    IsMetricInstanceOn d ∧
    E.card = 2 ∧
    exemplarSim s a = 2 ∧
    optUCP d 2 (fun P _ ↦ exemplarUtility s P) (by decide) (by decide) = 0 ∧
    optUCP d 2 (fun P _ ↦ exemplarUtility s P) (by decide) (by decide) < exemplarSim s a := by
  intro d s E a
  have hmet : IsMetricInstanceOn d := graphDist_isMetricInstanceOn (⊤ : SimpleGraph (Fin 2))
  have hEcard : E.card = 2 := by simp [E]
  have hsim : exemplarSim s a = 2 := by
    rw [exemplarSim_eq_sum, Fin.sum_univ_two]
    simp [a, s, d, graphDist_eq_ite]
    norm_num
  have hopt0 : optUCP d 2 (fun P _ ↦ exemplarUtility s P) (by decide) (by decide) = 0 := by
    apply le_antisymm
    · rw [optUCP_eq_sup', sup'_le_iff]
      intro P hPk
      have hcard2 : P.parts.card = 2 := mem_kPartitions_iff.mp hPk
      have hall1 : ∀ C ∈ P.parts, C.card = 1 := by
        obtain ⟨A, B, hAB, hparts⟩ := card_eq_two.mp hcard2
        have hsum := sum_card_parts P
        rw [Fintype.card_fin, hparts, sum_pair hAB] at hsum
        have hApos :=
          (P.nonempty_of_mem_parts (by rw [hparts]; exact mem_insert_self A {B})).card_pos
        have hBpos := (P.nonempty_of_mem_parts
          (by rw [hparts]; exact mem_insert_of_mem (mem_singleton_self B))).card_pos
        intro C hC
        rw [hparts] at hC
        rcases mem_insert.mp hC with rfl | hCB
        · omega
        · rw [mem_singleton.mp hCB]; omega
      rw [exemplarUtility_eq_sum_attach]
      refine sum_nonpos fun C _ ↦ ?_
      obtain ⟨x₀, hx₀⟩ := card_eq_one.mp (hall1 C.1 C.2)
      rw [sup'_le_iff]
      intro e heC
      rw [hx₀] at heC ⊢
      rw [mem_singleton.mp heC, sum_singleton]
      simp [s, d]
    · obtain ⟨P, hPk⟩ := (nonempty_kPartitions_iff (V := Fin 2) (k := 2)).mpr
        (Or.inr ⟨by decide, by decide⟩)
      refine le_trans ?_ (le_optUCP d (fun Q _ ↦ exemplarUtility s Q) (by decide) (by decide) hPk)
      rw [exemplarUtility_eq_sum_attach]
      refine sum_nonneg fun C _ ↦ ?_
      obtain ⟨e₀, he₀⟩ := P.nonempty_of_mem_parts C.2
      exact le_trans (sum_nonneg fun i _ ↦ hmet.1 i e₀)
        (le_sup' (fun e ↦ ∑ i ∈ C.1, s i e) he₀)
  refine ⟨hmet, hEcard, hsim, hopt0, ?_⟩
  rw [hopt0, hsim]
  norm_num

/-- **Proposition 4.24 (`prop:ms:ucp`, `main.tex:1438` — Repaired UCP Equivalence for Mean-Shift
`k`-Mode / Exemplar Selection)**: under self-similarity maximality `∀ j e, s j e ≤ s j j` (satisfied
by `- d i j` and `- d(i, j)²` on every metric space), maximizing `exemplarUtility s` over
`kPartitions V k` (`optUCP`) has the exact same global optimum as `k`-exemplar selection
`max_{|E| = k} max_{a : V → E} Sim(E, a)`. -/
theorem meanShift_ucp_equivalence {V : Type*} [Fintype V] [DecidableEq V]
    (d : V → V → ℚ) {s : V → V → ℚ} (hself : ∀ j e : V, s j e ≤ s j j)
    {k : ℕ} (hk1 : 1 ≤ k) (hkle : k ≤ Fintype.card V) (T : ℚ) :
    (T ≤ optUCP d k (fun P _ ↦ exemplarUtility s P) hk1 hkle ↔
      ∃ (E : Finset V), E.card = k ∧ ∃ a : V → E, T ≤ exemplarSim s a) := by
  rw [le_optUCP_iff]
  constructor
  · rintro ⟨P, hPk, hTP⟩
    obtain ⟨E, hEcard, a, heq⟩ := exists_exemplar_eq_exemplarUtility s hPk
    exact ⟨E, hEcard, a, heq.symm ▸ hTP⟩
  · rintro ⟨E, hEcard, a, hTa⟩
    obtain ⟨P, hPk, hle⟩ := exists_kPartition_le_exemplarUtility_of_self_max hself hEcard a
    exact ⟨P, hPk, hTa.trans hle⟩

/-- **Theorem 4.25 (`thm:ms:nphard`, `main.tex:1455`) — NP-Hardness and NP-Completeness of Optimal
Mean-Shift Exemplar Selection**: `UCPDecision uMSNeg` is `NP`-hard and `NP`-complete. -/
theorem ucpDecision_uMSNeg_npHard : NPHard encUCPInput (UCPDecision uMSNeg) := by
  have hEq : UCPDecision uMSNeg = UCPDecision uMed := by
    ext x
    simp only [mem_ucpDecision_iff, uMSNeg_eq_uMed]
  rw [hEq]
  exact ucpDecision_uMed_npHard

theorem ucpDecision_uMSNeg_npComplete : NPComplete encUCPInput (UCPDecision uMSNeg) :=
  ⟨ucpDecision_mem_NP polyTimeVerifiable_uMSNeg, ucpDecision_uMSNeg_npHard⟩

/-! ### 2. Section 4.10: Affinity Propagation (`main.tex:1469–1613`) -/

/-- **Counterexample to Literal Objective Double-Counting in Equation (33)**
(`eq:ap:facility`, `main.tex:1518–1527`): on `V = Fin 2` with `s(i, j) = if i = j then 1 else 0`,
every AP-feasible assignment `a : Fin 2 → Fin 2` attains `∑ i, s i (a i) ≤ 2`, whereas setting
`x_{ij} = δ_{ij}` and `y_j = 1` satisfies all binary facility-location constraints (including
`x_{jj} = y_j`), yet the literal un-erased objective `∑_{i, j} s(i, j) x_{ij} + ∑_j s(j, j) y_j`
double-counts `s(j, j)` and evaluates to `4 > 2`. -/
theorem ap_binary_facility_doubleCount_counterexample :
    let s : Fin 2 → Fin 2 → ℚ := fun i j ↦ if i = j then 1 else 0
    let x : Fin 2 → Fin 2 → ℕ := fun i j ↦ if i = j then 1 else 0
    let y : Fin 2 → ℕ := fun _ ↦ 1
    (∀ a : Fin 2 → Fin 2, IsAPFeasible a → ∑ i : Fin 2, s i (a i) ≤ 2) ∧
    (∀ i j : Fin 2, x i j = 0 ∨ x i j = 1) ∧
    (∀ j : Fin 2, y j = 0 ∨ y j = 1) ∧
    (∀ i : Fin 2, ∑ j : Fin 2, x i j = 1) ∧
    (∀ i j : Fin 2, x i j ≤ y j) ∧
    (∀ j : Fin 2, x j j = y j) ∧
    (∑ i : Fin 2, ∑ j : Fin 2, s i j * (x i j : ℚ)) + ∑ j : Fin 2, s j j * (y j : ℚ) = 4 ∧
    (∀ a : Fin 2 → Fin 2, IsAPFeasible a →
      ∑ i : Fin 2, s i (a i) <
        (∑ i : Fin 2, ∑ j : Fin 2, s i j * (x i j : ℚ)) + ∑ j : Fin 2, s j j * (y j : ℚ)) := by
  intro s x y
  have hbound : ∀ a : Fin 2 → Fin 2, IsAPFeasible a → ∑ i : Fin 2, s i (a i) ≤ 2 := by
    intro a _
    rw [Fin.sum_univ_two]
    have h0 : s 0 (a 0) ≤ 1 := by dsimp [s]; split_ifs <;> norm_num
    have h1 : s 1 (a 1) ≤ 1 := by dsimp [s]; split_ifs <;> norm_num
    linarith
  have heval :
      (∑ i : Fin 2, ∑ j : Fin 2, s i j * (x i j : ℚ)) + ∑ j : Fin 2, s j j * (y j : ℚ) = 4 := by
    simp only [Fin.sum_univ_two, s, x, y]
    norm_num
  refine ⟨hbound, fun i j ↦ ?_, fun j ↦ Or.inr rfl, fun i ↦ ?_, fun i j ↦ ?_, fun j ↦ ?_,
      heval, fun a ha ↦ ?_⟩
  · dsimp [x]; split_ifs <;> simp
  · fin_cases i <;> simp [x]
  · dsimp [x, y]; split_ifs <;> omega
  · simp [x, y]
  · linarith [hbound a ha]

/-- **Counterexample to Missing `x_{jj} = y_j` Self-Assignment Constraint in Equation (33)**
(`eq:ap:facility`, `main.tex:1518–1527`): even after restricting the assignment sum to `i ≠ j`,
omitting `x_{jj} = y_j` fails on `V = Fin 2` with `s(i, j) = if i = j then 0 else 1`: every
AP-feasible assignment achieves `∑ i, s i (a i) ≤ 1`, whereas `y_0 = y_1 = 1` and
`x_{01} = x_{10} = 1, x_{00} = x_{11} = 0` satisfy `∑_j x_{ij} = 1`, `x_{ij} ≤ y_j`, and
`x_{ij}, y_j ∈ {0, 1}` with objective `2 > 1`. -/
theorem ap_binary_facility_missingSelfAssign_counterexample :
    let s : Fin 2 → Fin 2 → ℚ := fun i j ↦ if i = j then 0 else 1
    let x : Fin 2 → Fin 2 → ℕ := fun i j ↦ if i = j then 0 else 1
    let y : Fin 2 → ℕ := fun _ ↦ 1
    (∀ a : Fin 2 → Fin 2, IsAPFeasible a → ∑ i : Fin 2, s i (a i) ≤ 1) ∧
    (∀ i j : Fin 2, x i j = 0 ∨ x i j = 1) ∧
    (∀ j : Fin 2, y j = 0 ∨ y j = 1) ∧
    (∀ i : Fin 2, ∑ j : Fin 2, x i j = 1) ∧
    (∀ i j : Fin 2, x i j ≤ y j) ∧
    (∑ i : Fin 2, ∑ j ∈ univ.erase i, s i j * (x i j : ℚ)) + ∑ j : Fin 2, s j j * (y j : ℚ) = 2 ∧
    (∑ i : Fin 2, ∑ j : Fin 2, s i j * (x i j : ℚ)) + ∑ j : Fin 2, s j j * (y j : ℚ) = 2 ∧
    (∀ a : Fin 2 → Fin 2, IsAPFeasible a →
      ∑ i : Fin 2, s i (a i) <
        (∑ i : Fin 2, ∑ j ∈ univ.erase i, s i j * (x i j : ℚ)) +
          ∑ j : Fin 2, s j j * (y j : ℚ)) := by
  intro s x y
  have hbound : ∀ a : Fin 2 → Fin 2, IsAPFeasible a → ∑ i : Fin 2, s i (a i) ≤ 1 := by
    intro a ha
    have h0 := ha 0
    rw [Fin.sum_univ_two]
    have h₀ : a 0 = 0 ∨ a 0 = 1 := by
      by_cases hz : (a 0).1 = 0
      · exact Or.inl (Fin.ext hz)
      · exact Or.inr (Fin.ext (by have := (a 0).2; omega))
    have h₁ : a 1 = 0 ∨ a 1 = 1 := by
      by_cases hz : (a 1).1 = 0
      · exact Or.inl (Fin.ext hz)
      · exact Or.inr (Fin.ext (by have := (a 1).2; omega))
    rcases h₀ with h₀ | h₀ <;> rcases h₁ with h₁ | h₁
    · simp [s, h₀, h₁]
    · simp [s, h₀, h₁]
    · rw [h₀, h₁] at h0
      exact absurd h0 (by decide)
    · simp [s, h₀, h₁]
  have heval_erased :
      (∑ i : Fin 2, ∑ j ∈ univ.erase i, s i j * (x i j : ℚ)) +
        ∑ j : Fin 2, s j j * (y j : ℚ) = 2 := by
    have her0 : (univ.erase (0 : Fin 2)) = {1} := by decide
    have her1 : (univ.erase (1 : Fin 2)) = {0} := by decide
    simp only [Fin.sum_univ_two, her0, her1, sum_singleton, s, x, y]
    norm_num
  have heval_lit :
      (∑ i : Fin 2, ∑ j : Fin 2, s i j * (x i j : ℚ)) + ∑ j : Fin 2, s j j * (y j : ℚ) = 2 := by
    simp only [Fin.sum_univ_two, s, x, y]
    norm_num
  refine ⟨hbound, fun i j ↦ ?_, fun j ↦ Or.inr rfl, fun i ↦ ?_, fun i j ↦ ?_,
      heval_erased, heval_lit, fun a ha ↦ ?_⟩
  · dsimp [x]; split_ifs <;> simp
  · fin_cases i <;> simp [x]
  · dsimp [x, y]; split_ifs <;> omega
  · linarith [hbound a ha]

/-- **Repaired binary facility-location equivalence (Equation (33), `eq:ap:facility`,
`main.tex:1518–1527`)**:
AP-feasible assignments `a : V → V` correspond 1-to-1 with `{0, 1}` variables
`(x : V → V → ℕ, y : V → ℕ)` satisfying `∑_j x_{ij} = 1`, `x_{ij} ≤ y_j`, `x_{jj} = y_j`, and
`x_{ij}, y_j ∈ {0, 1}`, with objective
`∑_{i} s(i, a(i)) = ∑_{i ≠ j} s(i, j) x_{ij} + ∑_j s(j, j) y_j` (restricting the first sum to
`i ≠ j` to avoid double-counting `s(j, j)` and adding `x_{jj} = y_j`). -/
theorem ap_binary_facility_equivalence {V : Type*} [Fintype V] [DecidableEq V]
    (s : V → V → ℚ) (T : ℚ) :
    (∃ a : V → V, IsAPFeasible a ∧ T ≤ ∑ i : V, s i (a i)) ↔
      ∃ (x : V → V → ℕ) (y : V → ℕ),
        (∀ i j : V, x i j = 0 ∨ x i j = 1) ∧
        (∀ j : V, y j = 0 ∨ y j = 1) ∧
        (∀ i : V, ∑ j : V, x i j = 1) ∧
        (∀ i j : V, x i j ≤ y j) ∧
        (∀ j : V, x j j = y j) ∧
        T ≤ (∑ i : V, ∑ j ∈ univ.erase i, s i j * (x i j : ℚ)) +
              ∑ j : V, s j j * (y j : ℚ) := by
  constructor
  · rintro ⟨a, ha, hT⟩
    let y (j : V) : ℕ := if a j = j then 1 else 0
    let x (i j : V) : ℕ := if a i = j then 1 else 0
    refine ⟨x, y, fun i j ↦ ?_, fun j ↦ ?_, fun i ↦ ?_, fun i j ↦ ?_, fun j ↦ rfl, ?_⟩
    · dsimp [x]; split_ifs <;> simp
    · dsimp [y]; split_ifs <;> simp
    · dsimp [x]; simp
    · dsimp [x, y]
      by_cases hij : a i = j
      · subst hij
        simp [ha i]
      · simp [hij]
    · refine hT.trans_eq ?_
      have hrow : ∀ i : V,
          (∑ j ∈ univ.erase i, s i j * (x i j : ℚ)) + s i i * (y i : ℚ) = s i (a i) := by
        intro i
        dsimp [x, y]
        by_cases hai : a i = i
        · have herase0 : ∑ j ∈ univ.erase i, s i j * ((if a i = j then 1 else 0 : ℕ) : ℚ) = 0 :=
            sum_eq_zero fun j hj ↦ by
              have hji : j ≠ i := (mem_erase.mp hj).1
              have hne : a i ≠ j := fun h ↦ hji (hai.symm.trans h).symm
              simp [hne]
          rw [herase0, zero_add, eval_ite_pos hai, Nat.cast_one, mul_one, hai]
        · rw [eval_ite_neg hai, Nat.cast_zero, mul_zero, add_zero]
          have hmem : a i ∈ univ.erase i := mem_erase.mpr ⟨hai, mem_univ _⟩
          rw [← add_sum_erase _ _ hmem, eval_ite_pos rfl, Nat.cast_one, mul_one]
          have hrest0 : ∑ j ∈ (univ.erase i).erase (a i),
              s i j * ((if a i = j then 1 else 0 : ℕ) : ℚ) = 0 :=
            sum_eq_zero fun j hj ↦ by
              have hne : a i ≠ j := (Ne.symm (mem_erase.mp hj).1)
              simp [hne]
          rw [hrest0, add_zero]
      rw [← sum_add_distrib, sum_congr rfl fun i _ ↦ hrow i]
  · rintro ⟨x, y, hx01, _, hx_sum, hxy_le, hxj_eq, hT⟩
    have hex_unique : ∀ i : V, ∃ j : V, x i j = 1 ∧ ∀ j' : V, j' ≠ j → x i j' = 0 := by
      intro i
      have hex1 : ∃ j : V, x i j = 1 := by
        by_contra hall0
        push Not at hall0
        have h0 : ∀ j : V, x i j = 0 := fun j ↦ (hx01 i j).resolve_right (hall0 j)
        have hs := hx_sum i
        rw [sum_congr rfl fun j _ ↦ h0 j, sum_const_zero] at hs
        exact zero_ne_one hs
      obtain ⟨j, hj1⟩ := hex1
      refine ⟨j, hj1, fun j' hj' ↦ ?_⟩
      by_contra hne0
      have hj'1 : x i j' = 1 := (hx01 i j').resolve_left hne0
      have hs := hx_sum i
      rw [← add_sum_erase _ _ (mem_univ j), ← add_sum_erase _ _ (mem_erase.mpr ⟨hj', mem_univ _⟩),
        hj1, hj'1] at hs
      omega
    let a (i : V) : V := (hex_unique i).choose
    have ha_one : ∀ i : V, x i (a i) = 1 := fun i ↦ (hex_unique i).choose_spec.1
    have ha_zero : ∀ (i j : V), j ≠ a i → x i j = 0 := fun i j h ↦ (hex_unique i).choose_spec.2 j h
    have ha_feas : IsAPFeasible a := by
      intro i
      have h1 : 1 ≤ y (a i) := by rw [← ha_one i]; exact hxy_le i (a i)
      have h2 : 1 ≤ x (a i) (a i) := by rwa [hxj_eq (a i)]
      by_contra hne
      have h0 := ha_zero (a i) (a i) (Ne.symm hne)
      omega
    refine ⟨a, ha_feas, hT.trans_eq ?_⟩
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← hxj_eq i]
    by_cases hai : a i = i
    · have herase0 : ∑ j ∈ univ.erase i, s i j * (x i j : ℚ) = 0 :=
        sum_eq_zero fun j hj ↦ by
          have hne : j ≠ a i := by rw [hai]; exact (mem_erase.mp hj).1
          rw [ha_zero i j hne, Nat.cast_zero, mul_zero]
      have hx1 : x i i = 1 := by
        have h := ha_one i
        rwa [hai] at h
      rw [herase0, zero_add, hx1, Nat.cast_one, mul_one, hai]
    · have h0 : x i i = 0 := ha_zero i i (Ne.symm hai)
      rw [h0, Nat.cast_zero, mul_zero, add_zero]
      have hmem : a i ∈ univ.erase i := mem_erase.mpr ⟨hai, mem_univ _⟩
      rw [← add_sum_erase _ _ hmem, ha_one i, Nat.cast_one, mul_one]
      have hrest0 : ∑ j ∈ (univ.erase i).erase (a i), s i j * (x i j : ℚ) = 0 :=
        sum_eq_zero fun j hj ↦ by
          rw [ha_zero i j (mem_erase.mp hj).1, Nat.cast_zero, mul_zero]
      rw [hrest0, add_zero]

/-- Fixed negated-distance Affinity Propagation UCP utility `uAPNeg` (`eq:ap:U_ap`,
`main.tex:1538`). -/
@[expose]
def uAPNeg : PartitionUtilityFamily := uMSNeg

/-- **Proposition 4.26 (`prop:ap:ucp`, `main.tex:1545`) — UCP Specialization for Affinity
Propagation**: `uAPNeg` satisfies Assumption 3.2 (`UCPDecision uAPNeg ∈ NP`), every AP-feasible
assignment `a` satisfies `∑_i s(i, a(i)) ≤ exemplarUtility s (apPartition a ha)`, and conversely
every partition `P` is realized by an AP-feasible assignment attaining `exemplarUtility s P`. -/
theorem ap_ucp_specialization {V : Type*} [Fintype V] [DecidableEq V]
    (s : V → V → ℚ) :
    PolyTimeVerifiable uAPNeg ∧
    UCPDecision uAPNeg ∈ NP encUCPInput ∧
    (∀ (a : V → V) (ha : IsAPFeasible a),
      ∑ i : V, s i (a i) ≤ exemplarUtility s (apPartition a ha)) ∧
    (∀ P : Finpartition (univ : Finset V),
      ∃ a : V → V, IsAPFeasible a ∧ ∑ i : V, s i (a i) = exemplarUtility s P) :=
  ⟨polyTimeVerifiable_uMSNeg,
   ucpDecision_mem_NP polyTimeVerifiable_uMSNeg,
   fun _ ha ↦ apObjective_le_exemplarUtility s ha,
   exists_isAPFeasible_eq_exemplarUtility s⟩

/-- **Definition 4.27 (`def:ufl`, `main.tex:1562`) — Uncapacitated Facility Location (UFL)**:
recalled directly from `PaperLib.Computability.Complexity.UncapacitatedFacilityLocation`. -/
abbrev UFLProblem : Set UFLInstance :=
  PaperLib.Computability.Complexity.UncapacitatedFacilityLocation

/-- Explicit-similarity Affinity Propagation decision instance `(n, sim, threshold)`
(`main.tex:1474, 1486, 1575`). -/
@[ext]
structure APDecisionInstance where
  /-- Ground set cardinality `n = |V|`, encoded in unary. -/
  n : ℕ
  /-- Explicit `n × n` rational similarity matrix `s(i, j)`. -/
  sim : List (List ℚ)
  /-- Target total similarity threshold `T ∈ ℚ`. -/
  threshold : ℚ
  deriving DecidableEq, Repr

/-- Encoding of `APDecisionInstance`. -/
enc_structure encAPDecision : APDecisionInstance where
  n : encUnary,
  sim : (encList (encList encRat)),
  threshold : encRat

attribute [local fun_prop] encAPDecision_n_polyTime encAPDecision_sim_polyTime
  encAPDecision_threshold_polyTime encAPDecision_mk_polyTime

/-- **Affinity Propagation Decision (`APDecision`, `main.tex:1486, 1575`)**:
decide whether there exists an AP-feasible assignment `a : Fin n → Fin n` (`a(a(i)) = a(i)`)
attaining total similarity `∑_{i} s(i, a(i)) ≥ threshold`. -/
@[expose]
def APDecision : Set APDecisionInstance :=
  {x | ∃ a : Fin x.n → Fin x.n,
    IsAPFeasible a ∧ x.threshold ≤ ∑ i : Fin x.n, distEntry x.sim i.1 (a i).1}

/-- Equivalence between `APDecision` and partition-based UCP optimization of `exemplarUtility`
(`prop:ap:ucp` + `thm:ap:nphard`, `main.tex:1545, 1574`). -/
theorem mem_apDecision_iff_exists_finpartition (x : APDecisionInstance) :
    x ∈ APDecision ↔
      ∃ P : Finpartition (univ : Finset (Fin x.n)),
        x.threshold ≤ exemplarUtility (fun i j : Fin x.n ↦ distEntry x.sim i.1 j.1) P := by
  let s : Fin x.n → Fin x.n → ℚ := fun i j ↦ distEntry x.sim i.1 j.1
  constructor
  · rintro ⟨a, ha, hge⟩
    exact ⟨apPartition a ha, hge.trans (apObjective_le_exemplarUtility s ha)⟩
  · rintro ⟨P, hge⟩
    obtain ⟨a, ha, heq⟩ := exists_isAPFeasible_eq_exemplarUtility s P
    exact ⟨a, ha, heq.symm ▸ hge⟩

private noncomputable def apWitnessPoly : Polynomial ℕ :=
  Polynomial.X * (2 * Polynomial.X + 1) + 5

/-- `APDecision` belongs to `NP`. -/
theorem apDecision_mem_NP : APDecision ∈ NP encAPDecision := by
  let E := encPair encAPDecision (encList encNat)
  let check (p : APDecisionInstance × List ℕ) : Bool :=
    decide (p.2.length = p.1.n) &&
    ((List.range p.1.n).all fun i ↦ decide (p.2.getD i 0 < p.1.n)) &&
    ((List.range p.1.n).all fun i ↦ decide (p.2.getD (p.2.getD i 0) 0 = p.2.getD i 0)) &&
    decide (p.1.threshold ≤
      ((List.range p.1.n).map fun i ↦ distEntry p.1.sim i (p.2.getD i 0)).sum)
  have hx : ComputableInPolyTime (fun p : APDecisionInstance × List ℕ ↦ p.1) E encAPDecision :=
    fst _ _
  have hn := encAPDecision_n_polyTime hx
  have hn_bin := unary_to_binary.comp hn
  have hsim := encAPDecision_sim_polyTime hx
  have hT := encAPDecision_threshold_polyTime hx
  have hasg : ComputableInPolyTime (fun p : APDecisionInstance × List ℕ ↦ p.2) E (encList encNat) :=
    snd _ _
  have hlen := decide_eq' ((length_list encNat).comp hasg) hn
  have hlt : ComputableInPolyTime
      (fun p : APDecisionInstance × List ℕ ↦
        (List.range p.1.n).all fun i ↦ decide (p.2.getD i 0 < p.1.n))
      E encBool :=
    allWithInput (ComputableInPolyTime.range.comp hn)
      (binary_lt' (listGetDWithInput (hasg.comp (fst _ _)) (snd _ _) 0) (hn_bin.comp (fst _ _)))
  have hfeas : ComputableInPolyTime
      (fun p : APDecisionInstance × List ℕ ↦
        (List.range p.1.n).all fun i ↦ decide (p.2.getD (p.2.getD i 0) 0 = p.2.getD i 0))
      E encBool := by
    refine allWithInput (ComputableInPolyTime.range.comp hn) ?_
    have hai := listGetDWithInput (hasg.comp (fst _ _)) (snd _ _) 0
    have haai := listGetD_binary (encA := encNat) 0 (hasg.comp (fst _ _)) hai
    exact decide_eq' haai hai
  have hsum : ComputableInPolyTime
      (fun p : APDecisionInstance × List ℕ ↦
        ((List.range p.1.n).map fun i ↦ distEntry p.1.sim i (p.2.getD i 0)).sum)
      E encRat := by
    refine computableInPolyTime_rat_listSum' (mapWithInput (ComputableInPolyTime.range.comp hn) ?_)
    have hrow := listGetDWithInput (hsim.comp (fst _ _)) (snd _ _) ([] : List ℚ)
    have hai := listGetDWithInput (hasg.comp (fst _ _)) (snd _ _) 0
    exact listGetD_binary (encA := encRat) (0 : ℚ) hrow hai
  have hcheck : ComputableInPolyTime check E encBool :=
    bool_and' (bool_and' (bool_and' hlen hlt) hfeas) (rat_le' hT hsum)
  refine mem_NP_of_check (p := apWitnessPoly) (.list .nat) hcheck ?_ ?_
  · intro x w hchk
    dsimp only [check] at hchk
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨_, hlt_w⟩, hfeas_w⟩, hge⟩
    let a (i : Fin x.n) : Fin x.n := ⟨w.getD i.1 0, hlt_w i.1 i.2⟩
    refine ⟨a, fun i ↦ Fin.ext (hfeas_w i.1 i.2), ?_⟩
    rw [sum_map_range_rat_ea, ← Fin.sum_univ_eq_sum_range] at hge
    exact hge
  · rintro x ⟨a, ha, hge⟩
    let w : List ℕ := List.ofFn fun i : Fin x.n ↦ (a i).1
    have hget : ∀ i : Fin x.n, w.getD i.1 0 = (a i).1 := fun i ↦ by
      simp [w, List.getD_eq_getElem?_getD, i.2]
    refine ⟨w, ?_, ?_⟩
    · dsimp only [check]
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq]
      refine ⟨⟨⟨List.length_ofFn, fun i hi ↦ ?_⟩, fun i hi ↦ ?_⟩, ?_⟩
      · rw [hget ⟨i, hi⟩]; exact (a ⟨i, hi⟩).2
      · rw [hget ⟨i, hi⟩, hget (a ⟨i, hi⟩), ha ⟨i, hi⟩]
      · rw [sum_map_range_rat_ea, ← Fin.sum_univ_eq_sum_range]
        refine hge.trans_eq (sum_congr rfl fun i _ ↦ ?_)
        rw [hget i]
    · set L := (encAPDecision x).length
      have hnL : x.n ≤ L := by
        simpa only [encUnary_apply, List.length_replicate] using encAPDecision_n_length_le x
      have hpoly : apWitnessPoly.eval L = L * (2 * L + 1) + 5 := by simp [apWitnessPoly]
      rw [hpoly]
      have h1 : (encList encNat w).length ≤ w.length * (2 * L + 1) := by
        refine length_encList_le encNat w (b := L) fun v hv ↦ ?_
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hv
        have hlt_n : idx < x.n := by simpa [w] using hidx
        have hv_lt : w[idx] < x.n := by
          rw [← List.getD_eq_getElem w 0 hidx, hget ⟨idx, hlt_n⟩]
          exact (a ⟨idx, hlt_n⟩).2
        rw [encNat_apply, Nat.size_eq_bits_len]
        exact Nat.size_le.mpr (hv_lt.trans_le (hnL.trans Nat.lt_two_pow_self.le))
      rw [List.length_ofFn] at h1
      nlinarith

private def noAP : APDecisionInstance :=
  ⟨1, [[0]], 1⟩

private lemma noAP_notMem : noAP ∉ APDecision := by
  unfold APDecision noAP
  dsimp only [Set.mem_ofPred_eq]
  rintro ⟨a, _, hge⟩
  rw [Fin.sum_univ_one] at hge
  have ha0 : a 0 = 0 := Subsingleton.elim _ _
  rw [ha0] at hge
  simp at hge
  norm_num at hge

/-- Polynomial-time reduction `(F, D, f, c, B) ↦ (V = F ⊔ D, s, T = -B)` from
`UncapacitatedFacilityLocation` to `APDecision` (`main.tex:1579–1608`). -/
def fromUFLToAP (x : UFLInstance) : APDecisionInstance :=
  let F := x.numFacilities
  let D := x.numClients
  let N := F + D
  let validGuard :=
    decide (1 ≤ F) && decide (0 ≤ x.budget) &&
    ((List.range F).all fun j ↦ decide (0 ≤ x.openingCosts.getD j 0)) &&
    ((List.range D).all fun i ↦ (List.range F).all fun j ↦
      decide (0 ≤ uflServiceEntry x.serviceCosts i j))
  if validGuard then
    let M : ℚ := x.budget + 1
    let sim : List (List ℚ) :=
      (List.range N).map fun u ↦
        (List.range N).map fun v ↦
          if decide (v < F) then
            if decide (u < F) then
              if decide (u = v) then - x.openingCosts.getD v 0 else 0
            else
              - uflServiceEntry x.serviceCosts (u - F) v
          else
            - M
    ⟨N, sim, - x.budget⟩
  else noAP

theorem computableInPolyTime_fromUFLToAP :
    ComputableInPolyTime fromUFLToAP encUFL encAPDecision := by
  have hF : ComputableInPolyTime UFLInstance.numFacilities encUFL encUnary := by fun_prop
  have hF_bin := unary_to_binary.comp hF
  have hD : ComputableInPolyTime UFLInstance.numClients encUFL encUnary := by fun_prop
  have hN := unary_add' hF hD
  have hOC : ComputableInPolyTime UFLInstance.openingCosts encUFL (encList encRat) := by fun_prop
  have hSC : ComputableInPolyTime UFLInstance.serviceCosts
      encUFL (encList (encList encRat)) := by fun_prop
  have hB : ComputableInPolyTime UFLInstance.budget encUFL encRat := by fun_prop
  have hnn1 : ComputableInPolyTime
      (fun x : UFLInstance ↦ (List.range x.numFacilities).all fun j ↦
        decide (0 ≤ x.openingCosts.getD j 0))
      encUFL encBool :=
    allWithInput (ComputableInPolyTime.range.comp hF)
      (rat_le' (const 0) (listGetDWithInput (hOC.comp (fst _ _)) (snd _ _) (0 : ℚ)))
  have hnn2 : ComputableInPolyTime
      (fun x : UFLInstance ↦ (List.range x.numClients).all fun i ↦
        (List.range x.numFacilities).all fun j ↦
          decide (0 ≤ uflServiceEntry x.serviceCosts i j))
      encUFL encBool :=
    allWithInput (ComputableInPolyTime.range.comp hD)
      (allWithInput (ComputableInPolyTime.range.comp (hF.comp (fst _ _)))
        (rat_le' (const 0)
          (listGetDWithInput
            (listGetDWithInput (hSC.comp ((fst _ _).comp (fst _ _)))
              ((snd _ _).comp (fst _ _)) ([] : List ℚ))
            (snd _ _) (0 : ℚ))))
  have hguard := bool_and'
    (bool_and' (bool_and' (binary_le' (const 1) hF_bin) (rat_le' (const 0) hB)) hnn1) hnn2
  have hsim : ComputableInPolyTime
      (fun x : UFLInstance ↦
        (List.range (x.numFacilities + x.numClients)).map fun u ↦
          (List.range (x.numFacilities + x.numClients)).map fun v ↦
            if decide (v < x.numFacilities) then
              if decide (u < x.numFacilities) then
                if decide (u = v) then - x.openingCosts.getD v 0 else 0
              else
                - uflServiceEntry x.serviceCosts (u - x.numFacilities) v
            else
              - (x.budget + 1))
      encUFL (encList (encList encRat)) := by
    refine mapWithInput (ComputableInPolyTime.range.comp hN) ?_
    refine mapWithInput (ComputableInPolyTime.range.comp (hN.comp (fst _ _))) ?_
    let E₂ := encPair (encPair encUFL encUnary) encUnary
    have hx₀ : ComputableInPolyTime (fun q : (UFLInstance × ℕ) × ℕ ↦ q.1.1) E₂ encUFL :=
      (fst _ _).comp (fst _ _)
    have hu : ComputableInPolyTime (fun q : (UFLInstance × ℕ) × ℕ ↦ q.1.2) E₂ encUnary :=
      (snd _ _).comp (fst _ _)
    have hv : ComputableInPolyTime (fun q : (UFLInstance × ℕ) × ℕ ↦ q.2) E₂ encUnary := snd _ _
    have hu_bin := unary_to_binary.comp hu
    have hv_bin := unary_to_binary.comp hv
    have hF₀_un := hF.comp hx₀
    have hF₀_bin := hF_bin.comp hx₀
    have hopen_v := rat_neg' (listGetDWithInput (hOC.comp hx₀) hv (0 : ℚ))
    have hsvc := rat_neg'
      (listGetDWithInput
        (listGetDWithInput (hSC.comp hx₀) (unary_sub' hu hF₀_un) ([] : List ℚ))
        hv (0 : ℚ))
    exact ite' (binary_lt' hv_bin hF₀_bin)
      (ite' (binary_lt' hu_bin hF₀_bin)
        (ite' (decide_eq' hu hv) hopen_v (const 0))
        hsvc)
      (rat_neg' (rat_add' (hB.comp hx₀) (const 1)))
  unfold fromUFLToAP
  dsimp only
  exact ite' hguard
    (encAPDecision_mk_polyTime hN hsim (rat_neg' hB))
    (const noAP)

/-- `UncapacitatedFacilityLocation` reduces in polynomial time to `APDecision`. -/
theorem polyTimeReducible_UFL_APDecision :
    PolyTimeReducible encUFL encAPDecision UncapacitatedFacilityLocation APDecision := by
  refine ⟨fromUFLToAP, computableInPolyTime_fromUFLToAP, fun x ↦ ?_⟩
  unfold fromUFLToAP
  dsimp only
  set F := x.numFacilities
  set D := x.numClients
  set N := F + D
  by_cases hvalid : 1 ≤ F ∧ 0 ≤ x.budget ∧
      (∀ j < F, 0 ≤ x.openingCosts.getD j 0) ∧
      (∀ i < D, ∀ j < F, 0 ≤ uflServiceEntry x.serviceCosts i j)
  · rcases hvalid with ⟨hF1, hB0, hnnF, hnnC⟩
    have hguard_t : (decide (1 ≤ F) && decide (0 ≤ x.budget) &&
        ((List.range F).all fun j ↦ decide (0 ≤ x.openingCosts.getD j 0)) &&
        ((List.range D).all fun i ↦ (List.range F).all fun j ↦
          decide (0 ≤ uflServiceEntry x.serviceCosts i j))) = true := by
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq]
      exact ⟨⟨⟨hF1, hB0⟩, hnnF⟩, hnnC⟩
    rw [hguard_t, eval_ite_pos rfl]
    set sim : List (List ℚ) :=
      (List.range N).map fun u ↦
        (List.range N).map fun v ↦
          if decide (v < F) then
            if decide (u < F) then
              if decide (u = v) then - x.openingCosts.getD v 0 else 0
            else
              - uflServiceEntry x.serviceCosts (u - F) v
          else
            - (x.budget + 1)
    have hsim_entry : ∀ u v : Fin N,
        distEntry sim u.1 v.1 =
          if v.1 < F then
            if u.1 < F then
              if u.1 = v.1 then - x.openingCosts.getD v.1 0 else 0
            else
              - uflServiceEntry x.serviceCosts (u.1 - F) v.1
          else
            - (x.budget + 1) := by
      intro u v
      rw [distEntry_eq_getD]
      simp only [sim, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range u.2, Option.map_some, Option.getD_some,
        List.getElem?_range v.2]
      by_cases hv : v.1 < F
      · simp only [hv, decide_true, ↓reduceIte]
        by_cases hu : u.1 < F
        · simp only [hu, decide_true, ↓reduceIte]
          by_cases huv : u.1 = v.1 <;> simp [huv]
        · simp [hu]
      · simp [hv]
    have hsim_nonpos : ∀ u v : Fin N, distEntry sim u.1 v.1 ≤ 0 := by
      intro u v
      rw [hsim_entry]
      split_ifs with hv hu huv
      · exact neg_nonpos.mpr (hnnF v.1 hv)
      · exact le_rfl
      · have hi_lt : u.1 - F < D := by have := u.2; dsimp [N] at this; omega
        exact neg_nonpos.mpr (hnnC (u.1 - F) hi_lt v.1 hv)
      · linarith
    constructor
    · rintro ⟨_, _, F', ⟨j₀, hj₀⟩, assign, hcost⟩
      let a (u : Fin N) : Fin N :=
        if hu : u.1 < F then
          if (⟨u.1, hu⟩ : Fin F) ∈ F' then u else ⟨j₀.1, by dsimp [N]; omega⟩
        else
          ⟨(assign ⟨u.1 - F, by have := u.2; dsimp [N] at this; omega⟩).1.1,
            by have := (assign ⟨u.1 - F, by have := u.2; dsimp [N] at this; omega⟩).1.2;
               dsimp [N]; omega⟩
      have ha_in_F' : ∀ u : Fin N, ∃ hlt : (a u).1 < F, (⟨(a u).1, hlt⟩ : Fin F) ∈ F' := by
        intro u
        dsimp [a]
        by_cases hu : u.1 < F
        · rw [eval_dite_pos hu]
          by_cases hm : (⟨u.1, hu⟩ : Fin F) ∈ F'
          · rw [eval_ite_pos hm]; exact ⟨hu, hm⟩
          · rw [eval_ite_neg hm]; exact ⟨j₀.2, hj₀⟩
        · rw [eval_dite_neg hu]
          let c := assign ⟨u.1 - F, by have := u.2; dsimp [N] at this; omega⟩
          exact ⟨c.1.2, c.2⟩
      have ha_feas : IsAPFeasible a := by
        intro u
        obtain ⟨hlt, hmem⟩ := ha_in_F' u
        dsimp only [a]
        rw [eval_dite_pos hlt, eval_ite_pos hmem]
      refine ⟨a, ha_feas, ?_⟩
      change - x.budget ≤ ∑ u : Fin N, distEntry sim u.1 (a u).1
      rw [Fin.sum_univ_add]
      have hsum_F : ∑ j : Fin F, distEntry sim (Fin.castAdd D j).1 (a (Fin.castAdd D j)).1 =
          - ∑ j ∈ F', x.openingCosts.getD j.1 0 := by
        have hterm : ∀ j : Fin F,
            distEntry sim (Fin.castAdd D j).1 (a (Fin.castAdd D j)).1 =
              if j ∈ F' then - x.openingCosts.getD j.1 0 else 0 := by
          intro j
          rw [hsim_entry]
          obtain ⟨hlt, _⟩ := ha_in_F' (Fin.castAdd D j)
          have hj_lt : (Fin.castAdd D j).1 < F := j.2
          rw [eval_ite_pos hlt, eval_ite_pos hj_lt]
          have ha_val : (a (Fin.castAdd D j)).1 = if j ∈ F' then j.1 else j₀.1 := by
            dsimp only [a]
            rw [eval_dite_pos hj_lt]
            have hjeq : (⟨(Fin.castAdd D j).1, hj_lt⟩ : Fin F) = j := Fin.ext rfl
            rw [hjeq]
            split_ifs <;> rfl
          rw [ha_val, Fin.val_castAdd]
          by_cases hjF : j ∈ F'
          · rw [eval_ite_pos hjF, eval_ite_pos rfl, eval_ite_pos hjF]
          · have hne : j.1 ≠ j₀.1 := fun hEq ↦ hjF (Fin.ext hEq ▸ hj₀)
            rw [eval_ite_neg hjF, eval_ite_neg hne, eval_ite_neg hjF]
        rw [sum_congr rfl fun j _ ↦ hterm j, ← sum_filter, filter_univ_mem, sum_neg_distrib]
      have hsum_D : ∑ i : Fin D, distEntry sim (Fin.natAdd F i).1 (a (Fin.natAdd F i)).1 =
          - ∑ i : Fin D, uflServiceEntry x.serviceCosts i.1 (assign i).1.1 := by
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun i _ ↦ ?_
        rw [hsim_entry]
        have hu_nlt : ¬ ((Fin.natAdd F i).1 < F) := by simp
        have hv_eq : (a (Fin.natAdd F i)).1 = (assign i).1.1 := by
          dsimp only [a]
          rw [eval_dite_neg hu_nlt]
          dsimp only
          congr 2
          ext
          simp
        have hv_lt : (a (Fin.natAdd F i)).1 < F := by rw [hv_eq]; exact (assign i).1.2
        rw [eval_ite_pos hv_lt, eval_ite_neg hu_nlt, hv_eq]
        simp
      rw [hsum_F, hsum_D]
      linarith
    · rintro ⟨a, ha, hge⟩
      change - x.budget ≤ ∑ u : Fin N, distEntry sim u.1 (a u).1 at hge
      have hall_lt_F : ∀ u : Fin N, (a u).1 < F := by
        intro u
        by_contra hnot
        have hterm_u : distEntry sim u.1 (a u).1 = - (x.budget + 1) := by
          rw [hsim_entry, eval_ite_neg hnot]
        have hle_single : ∑ w : Fin N, distEntry sim w.1 (a w).1 ≤ distEntry sim u.1 (a u).1 := by
          rw [← add_sum_erase _ _ (mem_univ u)]
          have hrest : ∑ w ∈ univ.erase u, distEntry sim w.1 (a w).1 ≤ 0 :=
            sum_nonpos fun w _ ↦ hsim_nonpos w (a w)
          linarith
        linarith
      let F' : Finset (Fin F) := univ.filter fun j : Fin F ↦ (a (Fin.castAdd D j)).1 = j.1
      have hF'_ne : F'.Nonempty := by
        let u₀ : Fin N := Fin.castAdd D ⟨0, hF1⟩
        let j_star : Fin F := ⟨(a u₀).1, hall_lt_F u₀⟩
        refine ⟨j_star, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
        have hcast : Fin.castAdd D j_star = a u₀ := Fin.ext rfl
        rw [hcast, ha u₀]
      let assign (i : Fin D) : F' :=
        let u_i : Fin N := Fin.natAdd F i
        let j_i : Fin F := ⟨(a u_i).1, hall_lt_F u_i⟩
        ⟨j_i, mem_filter.mpr ⟨mem_univ _, by
          have hcast : Fin.castAdd D j_i = a u_i := Fin.ext rfl
          rw [hcast, ha u_i]⟩⟩
      refine ⟨fun j ↦ hnnF j.1 j.2, fun i j ↦ hnnC i.1 i.2 j.1 j.2, F', hF'_ne, assign, ?_⟩
      rw [Fin.sum_univ_add] at hge
      have hsum_F : ∑ j : Fin F, distEntry sim (Fin.castAdd D j).1 (a (Fin.castAdd D j)).1 =
          - ∑ j ∈ F', x.openingCosts.getD j.1 0 := by
        have hterm : ∀ j : Fin F,
            distEntry sim (Fin.castAdd D j).1 (a (Fin.castAdd D j)).1 =
              if j ∈ F' then - x.openingCosts.getD j.1 0 else 0 := by
          intro j
          have hj_lt : (Fin.castAdd D j).1 < F := j.2
          rw [hsim_entry, eval_ite_pos (hall_lt_F (Fin.castAdd D j)), eval_ite_pos hj_lt]
          by_cases hjF : j ∈ F'
          · have heq : (Fin.castAdd D j).1 = (a (Fin.castAdd D j)).1 :=
              ((mem_filter.mp hjF).2).symm
            rw [eval_ite_pos heq, eval_ite_pos hjF, ← heq]
            rfl
          · have hne : (Fin.castAdd D j).1 ≠ (a (Fin.castAdd D j)).1 := fun hEq ↦
              hjF (mem_filter.mpr ⟨mem_univ _, hEq.symm⟩)
            rw [eval_ite_neg hne, eval_ite_neg hjF]
        rw [sum_congr rfl fun j _ ↦ hterm j, ← sum_filter, filter_univ_mem, sum_neg_distrib]
      have hsum_D : ∑ i : Fin D, distEntry sim (Fin.natAdd F i).1 (a (Fin.natAdd F i)).1 =
          - ∑ i : Fin D, uflServiceEntry x.serviceCosts i.1 (assign i).1.1 := by
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun i _ ↦ ?_
        have hu_nlt : ¬ ((Fin.natAdd F i).1 < F) := by simp
        rw [hsim_entry, eval_ite_pos (hall_lt_F (Fin.natAdd F i)), eval_ite_neg hu_nlt]
        simp [assign]
      rw [hsum_F, hsum_D] at hge
      linarith
  · have hguard_f : (decide (1 ≤ F) && decide (0 ≤ x.budget) &&
        ((List.range F).all fun j ↦ decide (0 ≤ x.openingCosts.getD j 0)) &&
        ((List.range D).all fun i ↦ (List.range F).all fun j ↦
          decide (0 ≤ uflServiceEntry x.serviceCosts i j))) = false := by
      rw [Bool.eq_false_iff]; intro ht
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at ht
      exact hvalid ⟨ht.1.1.1, ht.1.1.2, ht.1.2, ht.2⟩
    rw [hguard_f, eval_ite_neg Bool.false_ne_true]
    refine ⟨fun ⟨hnn1, hnn2, F', ⟨j₀, _⟩, assign, hcost⟩ ↦ ?_, fun h ↦ (noAP_notMem h).elim⟩
    have hF1 : 1 ≤ F := Nat.pos_of_ne_zero fun h0 ↦ Fin.elim0 (h0 ▸ j₀)
    have hB0 : 0 ≤ x.budget := by
      have hs1 : 0 ≤ ∑ j ∈ F', x.openingCosts.getD j.1 0 := sum_nonneg fun j _ ↦ hnn1 j
      have hs2 : 0 ≤ ∑ i : Fin D, uflServiceEntry x.serviceCosts i.1 (assign i).1.1 :=
        sum_nonneg fun i _ ↦ hnn2 i (assign i).1
      linarith
    exact (hvalid ⟨hF1, hB0, fun j hj ↦ hnn1 ⟨j, hj⟩, fun i hi j hj ↦ hnn2 ⟨i, hi⟩ ⟨j, hj⟩⟩).elim

/-- **Theorem 4.28 (`thm:ap:nphard`, `main.tex:1572`) — NP-Hardness and NP-Completeness of Optimal
Affinity Propagation**: both explicit-similarity `APDecision` and metric UCP-Decision
`UCPDecision uAPNeg` are `NP`-hard and `NP`-complete. -/
theorem apDecision_npHard : NPHard encAPDecision APDecision :=
  UncapacitatedFacilityLocation_npHard.trans polyTimeReducible_UFL_APDecision

theorem apDecision_npComplete : NPComplete encAPDecision APDecision :=
  ⟨apDecision_mem_NP, apDecision_npHard⟩

theorem ucpDecision_uAPNeg_npComplete : NPComplete encUCPInput (UCPDecision uAPNeg) :=
  ucpDecision_uMSNeg_npComplete

end Papers.arxiv_2603_00210
