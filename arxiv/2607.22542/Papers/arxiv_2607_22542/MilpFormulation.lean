module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thieu Khang Nguyen, Thu Huong Dang,
   Truong-Son Hy, "A Hybrid Matheuristic Framework for the Chinese Postman Problem with
   Load-Dependent Costs", arXiv:2607.22542v1, https://arxiv.org/abs/2607.22542. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_22542.Defs
public import Papers.arxiv_2607_22542.TourDecomposition
public import Papers.arxiv_2607_22542.Witnesses

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Powerset

/-!
# Chinese Postman Problem with Load-Dependent Costs: MILP Formulation

Formalization of the arc-routing MILP formulation (Section 2.2, Eqs. (1)–(16), `main.tex:206-228`)
and route-to-MILP conversion (Algorithm 4, `main.tex:513-545`) in
Thieu Khang Nguyen, Thu Huong Dang, and Truong-Son Hy, *"A Hybrid Matheuristic Framework for the
Chinese Postman Problem with Load-Dependent Costs"* (`arXiv:2607.22542v1`,
`main.tex`). Exact MILP-to-tour equivalence, reduced-window MILP
intensification, and Section 2.2 formula-discrepancy counterexamples live in
`Papers.arxiv_2607_22542.MilpEquivalence`.

## Main declarations

- **MILP variables, flow operators, load bounds, and objective**:
  - `Papers.arxiv_2607_22542.MilpVars`,
    `Papers.arxiv_2607_22542.edgeSymSum`, `Papers.arxiv_2607_22542.edgeSymSum_dart_edge`,
    `Papers.arxiv_2607_22542.inFlow`, `Papers.arxiv_2607_22542.outFlow`,
    `Papers.arxiv_2607_22542.minSubsetDemand`, `Papers.arxiv_2607_22542.maxSubsetDemand`,
    `Papers.arxiv_2607_22542.loadLowerBound`, `Papers.arxiv_2607_22542.loadUpperBound`,
    `Papers.arxiv_2607_22542.milpObjective`, `Papers.arxiv_2607_22542.IsMilpFeasible`.
- **Route-to-MILP conversion (Algorithm 4)**:
  - `Papers.arxiv_2607_22542.SegmentedTour.toMilpVars`,
    `Papers.arxiv_2607_22542.isMilpFeasible_toMilpVars`,
    `Papers.arxiv_2607_22542.milpObjective_toMilpVars_eq`,
    `Papers.arxiv_2607_22542.exists_milpVars_le_walkCost`.

## Source correspondence

Anchored to `main.tex`:
- Section 2.2 (`main.tex:188-232`, Eqs. (1)–(16)): `MilpVars`, `milpObjective`, `IsMilpFeasible`,
  `milpOptVal`.
- Section 3.5 (Algorithm 4, `main.tex:513-545`; Eqs. (17)–(19), `main.tex:497-511`):
  `SegmentedTour.toMilpVars`, `IsReducedMilpFeasible`.

## Formalization Notes

In Section 2.2 (`main.tex:206-232`), three compiled MILP expressions
differ from the intended model:
1. Eq. (8) (`main.tex:219`) writes `y^m(\delta^-(i)) + x^m(\delta^-(i)) = x^1(\delta^+(i))`
   for `i ∈ V \ {depot}` (using `x^1` instead of `x^m`), preventing any return deadheading path
   in the final segment `m` while tying its terminal flow to the first segment's outgoing flow.
2. Eq. (10) (`main.tex:221`) sums `y_{ij}^l + y_{ji}^l` over `l = 1, ..., m - 1` instead of
   `l = 1, ..., k - 1`, failing to prevent deadheading an edge before its service segment.
3. `main.tex:231` defines `L_k, U_k` over subsets `S ⊆ E` with `|S| = k` (matching 0-indexed
   `k.val + 1`) instead of `|S| = k - 1` (0-indexed `k.val`), making `f_1 = Q` incompatible with
   `U_1 < Q` (when all demands are positive) and forcing `L_m = U_m = 0`
   (incompatible with `f_m = q_{e_m}`).
-/

public section

namespace Papers.arxiv_2607_22542

section VariablesAndFlow

variable {V : Type*} (G : SimpleGraph V) (m : ℕ)

/-- Arc-routing MILP variables `(y, x, f, l, r)` for an `m`-segment CPP-LC model on `G`, using
0-indexed segments `k : Fin m` (corresponding to `1 ≤ k + 1 ≤ m`) and load steps `Fin (m + 1)`. -/
@[ext]
structure MilpVars where
  /-- Binary service indicators `y_{ij}^k` on oriented darts `G.Dart`. -/
  y : Fin m → G.Dart → ℝ
  /-- Binary deadheading indicators `x_{ij}^k` on oriented darts `G.Dart`. -/
  x : Fin m → G.Dart → ℝ
  /-- Remaining vehicle payload `f_k` at the beginning of segment `k` (`f_m` is terminal load). -/
  f : Fin (m + 1) → ℝ
  /-- Linearization variables `l_e^k` representing `f_k (y_{ij}^k + y_{ji}^k)`. -/
  l : Fin m → Sym2 V → ℝ
  /-- Linearization variables `r_e^k` representing `f_{k+1} (x_{ij}^k + x_{ji}^k)`. -/
  r : Fin m → Sym2 V → ℝ

variable {G} {m}

/-- Symmetric edge indicator `z_{ij} + z_{ji}` obtained by summing `z` over the two oriented darts
lying over undirected edge `e`. -/
@[expose]
noncomputable def edgeSymSum [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (z : G.Dart → ℝ) (e : Sym2 V) : ℝ :=
  ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.edge = e), z d

lemma edgeSymSum_def [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (z : G.Dart → ℝ) (e : Sym2 V) :
    edgeSymSum z e = ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.edge = e), z d := rfl

/-- Evaluation of `edgeSymSum z d.edge` as `z d + z d.symm`. -/
@[simp, grind =]
theorem edgeSymSum_dart_edge [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (z : G.Dart → ℝ) (d : G.Dart) :
    edgeSymSum z d.edge = z d + z d.symm := by
  rw [edgeSymSum_def]
  have hfilt : Finset.univ.filter (fun d' : G.Dart ↦ d'.edge = d.edge) = {d, d.symm} := by
    ext d'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, SimpleGraph.dart_edge_eq_iff]
  rw [hfilt, Finset.sum_pair d.symm_ne.symm]

lemma edgeSymSum_eq_zero_of_notMem [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (z : G.Dart → ℝ) {e : Sym2 V} (he : e ∉ G.edgeSet) : edgeSymSum z e = 0 := by
  rw [edgeSymSum_def]
  have hfilt : Finset.univ.filter (fun d : G.Dart ↦ d.edge = e) = ∅ := by
    ext d; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false]; rintro rfl; exact he d.edge_mem
  rw [hfilt, Finset.sum_empty]

lemma edgeSymSum_ite_dart [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (p : G.Dart → Prop) [DecidablePred p] (hp : ∀ d, p d → ¬p d.symm) (d : G.Dart) :
    edgeSymSum (fun d' ↦ if p d' then (1 : ℝ) else 0) d.edge = if p d ∨ p d.symm then 1 else 0 := by
  rw [edgeSymSum_dart_edge]
  by_cases h1 : p d <;> by_cases h2 : p d.symm <;> simp_all [hp d]

/-- Incoming flow `z(δ⁻(v)) = ∑_{d.snd = v} z d` at vertex `v`. -/
@[expose]
noncomputable def inFlow [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (z : G.Dart → ℝ) (v : V) : ℝ :=
  ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.snd = v), z d

lemma inFlow_def [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (z : G.Dart → ℝ) (v : V) :
    inFlow z v = ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.snd = v), z d := rfl

/-- Outgoing flow `z(δ⁺(v)) = ∑_{d.fst = v} z d` at vertex `v`. -/
@[expose]
noncomputable def outFlow [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (z : G.Dart → ℝ) (v : V) : ℝ :=
  ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = v), z d

lemma outFlow_def [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (z : G.Dart → ℝ) (v : V) :
    outFlow z v = ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = v), z d := rfl

lemma inFlow_eq_single [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (d₀ : G.Dart) (v : V) :
    inFlow (fun d ↦ if d = d₀ then (1 : ℝ) else 0) v = if d₀.snd = v then 1 else 0 := by
  rw [inFlow_def]
  split_ifs with hv
  · rw [Finset.sum_eq_single d₀]
    · simp
    · intro d _ hd; simp [hd]
    · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ d₀, hv⟩) hnot
  · refine Finset.sum_eq_zero fun d hd ↦ ?_
    rw [ite_eq_right]; rintro rfl; exact absurd (Finset.mem_filter.mp hd).2 hv

lemma outFlow_eq_single [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (d₀ : G.Dart) (v : V) :
    outFlow (fun d ↦ if d = d₀ then (1 : ℝ) else 0) v = if d₀.fst = v then 1 else 0 := by
  rw [outFlow_def]
  split_ifs with hv
  · rw [Finset.sum_eq_single d₀]
    · simp
    · intro d _ hd; simp [hd]
    · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ d₀, hv⟩) hnot
  · refine Finset.sum_eq_zero fun d hd ↦ ?_
    rw [ite_eq_right]; rintro rfl; exact absurd (Finset.mem_filter.mp hd).2 hv

lemma inFlow_sub_outFlow_sum [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (z : G.Dart → ℝ) (S : Finset V) :
    ∑ v ∈ S, (inFlow z v - outFlow z v) =
      ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.snd ∈ S ∧ d.fst ∉ S), z d -
        ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst ∈ S ∧ d.snd ∉ S), z d := by
  have hIn : ∑ v ∈ S, inFlow z v =
      ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.snd ∈ S), z d := by
    simp_rw [inFlow_def]
    rw [Finset.sum_fiberwise_eq_sum_filter]
  have hOut : ∑ v ∈ S, outFlow z v =
      ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst ∈ S), z d := by
    simp_rw [outFlow_def]
    rw [Finset.sum_fiberwise_eq_sum_filter]
  rw [Finset.sum_sub_distrib, hIn, hOut]
  have h1 := Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter (fun d : G.Dart ↦ d.snd ∈ S)) (fun d : G.Dart ↦ d.fst ∈ S) z
  have h2 := Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter (fun d : G.Dart ↦ d.fst ∈ S)) (fun d : G.Dart ↦ d.snd ∈ S) z
  simp only [Finset.filter_filter] at h1 h2
  have hsame : Finset.univ.filter (fun d : G.Dart ↦ d.snd ∈ S ∧ d.fst ∈ S) =
      Finset.univ.filter (fun d : G.Dart ↦ d.fst ∈ S ∧ d.snd ∈ S) := by
    ext d; simp [and_comm]
  rw [hsame] at h1
  linarith

end VariablesAndFlow

section LoadBoundsAndObjective

variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]

/-- Minimum total demand among `r`-edge subsets of `G.edgeFinset` (or `0` if `r > m`). -/
@[expose]
noncomputable def minSubsetDemand (I : CppLcInstance G) (r : ℕ) : ℝ :=
  if h : (G.edgeFinset.powersetCard r).Nonempty then
    (G.edgeFinset.powersetCard r).inf' h fun S ↦ ∑ e ∈ S, I.demand e
  else 0

lemma minSubsetDemand_def (I : CppLcInstance G) (r : ℕ) :
    minSubsetDemand I r = if h : (G.edgeFinset.powersetCard r).Nonempty then
      (G.edgeFinset.powersetCard r).inf' h fun S ↦ ∑ e ∈ S, I.demand e else 0 := rfl

/-- Maximum total demand among `r`-edge subsets of `G.edgeFinset` (or `0` if `r > m`). -/
@[expose]
noncomputable def maxSubsetDemand (I : CppLcInstance G) (r : ℕ) : ℝ :=
  if h : (G.edgeFinset.powersetCard r).Nonempty then
    (G.edgeFinset.powersetCard r).sup' h fun S ↦ ∑ e ∈ S, I.demand e
  else 0

lemma maxSubsetDemand_def (I : CppLcInstance G) (r : ℕ) :
    maxSubsetDemand I r = if h : (G.edgeFinset.powersetCard r).Nonempty then
      (G.edgeFinset.powersetCard r).sup' h fun S ↦ ∑ e ∈ S, I.demand e else 0 := rfl

/-- Repaired lower bound `L = Q - max_{|S| = r} ∑_{e ∈ S} q_e` for remaining load after
servicing `r` edges. -/
@[expose]
noncomputable def loadLowerBound (I : CppLcInstance G) (r : ℕ) : ℝ :=
  I.totalDemand - maxSubsetDemand I r

lemma loadLowerBound_def (I : CppLcInstance G) (r : ℕ) :
    loadLowerBound I r = I.totalDemand - maxSubsetDemand I r := rfl

/-- Repaired upper bound `U = Q - min_{|S| = r} ∑_{e ∈ S} q_e` for remaining load after
servicing `r` edges. -/
@[expose]
noncomputable def loadUpperBound (I : CppLcInstance G) (r : ℕ) : ℝ :=
  I.totalDemand - minSubsetDemand I r

lemma loadUpperBound_def (I : CppLcInstance G) (r : ℕ) :
    loadUpperBound I r = I.totalDemand - minSubsetDemand I r := rfl

/-- Literal Section 2.2 lower bound formula (line 231 of `main.tex`), indexing `|S| = k` in
1-based segment indices (`r = k + 1` in 0-based `Fin m`). -/
@[expose]
noncomputable def literalLoadLowerBound (I : CppLcInstance G) (k : ℕ) : ℝ :=
  loadLowerBound I (k + 1)

lemma literalLoadLowerBound_def (I : CppLcInstance G) (k : ℕ) :
    literalLoadLowerBound I k = loadLowerBound I (k + 1) := rfl

/-- Literal Section 2.2 upper bound formula (line 231 of `main.tex`), indexing `|S| = k` in
1-based segment indices (`r = k + 1` in 0-based `Fin m`). -/
@[expose]
noncomputable def literalLoadUpperBound (I : CppLcInstance G) (k : ℕ) : ℝ :=
  loadUpperBound I (k + 1)

lemma literalLoadUpperBound_def (I : CppLcInstance G) (k : ℕ) :
    literalLoadUpperBound I k = loadUpperBound I (k + 1) := rfl

lemma sum_demand_mem_bounds (I : CppLcInstance G) {S : Finset (Sym2 V)}
    (hS : S ⊆ G.edgeFinset) :
    loadLowerBound I S.card ≤ I.totalDemand - ∑ e ∈ S, I.demand e ∧
      I.totalDemand - ∑ e ∈ S, I.demand e ≤ loadUpperBound I S.card := by
  have hmem : S ∈ G.edgeFinset.powersetCard S.card := Finset.mem_powersetCard.mpr ⟨hS, rfl⟩
  have hne : (G.edgeFinset.powersetCard S.card).Nonempty := ⟨S, hmem⟩
  have hle_max : ∑ e ∈ S, I.demand e ≤ maxSubsetDemand I S.card := by
    rw [maxSubsetDemand_def]; split_ifs
    exact Finset.le_sup' (fun S' ↦ ∑ e ∈ S', I.demand e) hmem
  have hmin_le : minSubsetDemand I S.card ≤ ∑ e ∈ S, I.demand e := by
    rw [minSubsetDemand_def]; split_ifs
    exact Finset.inf'_le (fun S' ↦ ∑ e ∈ S', I.demand e) hmem
  rw [loadLowerBound_def, loadUpperBound_def]
  exact ⟨by linarith, by linarith⟩

lemma loadLowerBound_nonneg (I : CppLcInstance G) {r : ℕ} : 0 ≤ loadLowerBound I r := by
  rw [loadLowerBound_def, maxSubsetDemand_def]
  split_ifs with hne
  · obtain ⟨S, hS_mem, hS_eq⟩ := Finset.exists_mem_eq_sup' hne (fun S ↦ ∑ e ∈ S, I.demand e)
    have hsub : S ⊆ G.edgeFinset := (Finset.mem_powersetCard.mp hS_mem).1
    rw [hS_eq, I.totalDemand_def]
    linarith [Finset.sum_le_sum_of_subset_of_nonneg hsub fun e he _ ↦
      I.demand_nonneg e (SimpleGraph.mem_edgeFinset.mp he)]
  · rw [sub_zero]; exact I.totalDemand_nonneg

lemma loadUpperBound_le_totalDemand (I : CppLcInstance G) {r : ℕ} :
    loadUpperBound I r ≤ I.totalDemand := by
  rw [loadUpperBound_def, minSubsetDemand_def]
  split_ifs with hne
  · obtain ⟨S, hS_mem, hS_eq⟩ := Finset.exists_mem_eq_inf' hne (fun S ↦ ∑ e ∈ S, I.demand e)
    have hsub : S ⊆ G.edgeFinset := (Finset.mem_powersetCard.mp hS_mem).1
    have hnonneg : 0 ≤ ∑ e ∈ S, I.demand e := Finset.sum_nonneg fun e he ↦
      I.demand_nonneg e (SimpleGraph.mem_edgeFinset.mp (hsub he))
    linarith [hS_eq]
  · rw [sub_zero]

/-- Objective function Eq. (1) (`main.tex:207-211`) of the arc-routing MILP formulation on `G`. -/
@[expose]
noncomputable def milpObjective [DecidableEq V] (I : CppLcInstance G) {m : ℕ}
    (M : MilpVars G m) : ℝ :=
  ∑ k : Fin m, ∑ e ∈ G.edgeFinset,
      I.len e * ((I.curbWeight - I.demand e / 2) * edgeSymSum (M.y k) e +
        I.curbWeight * edgeSymSum (M.x k) e) +
    ∑ k : Fin m, ∑ e ∈ G.edgeFinset, I.len e * M.l k e +
    ∑ k : Fin m, if k.val + 1 < m then ∑ e ∈ G.edgeFinset, I.len e * M.r k e else 0

lemma milpObjective_def [DecidableEq V] (I : CppLcInstance G) {m : ℕ} (M : MilpVars G m) :
    milpObjective I M =
      ∑ k : Fin m, ∑ e ∈ G.edgeFinset,
          I.len e * ((I.curbWeight - I.demand e / 2) * edgeSymSum (M.y k) e +
            I.curbWeight * edgeSymSum (M.x k) e) +
        ∑ k : Fin m, ∑ e ∈ G.edgeFinset, I.len e * M.l k e +
        ∑ k : Fin m, if k.val + 1 < m then ∑ e ∈ G.edgeFinset, I.len e * M.r k e else 0 := rfl

/-- Repaired feasibility predicate `IsMilpFeasible` encoding constraints Eqs. (2)–(16)
(`main.tex:213-227`) of Section 2.2 (with `outFlow (M.x last) v` in Eq. (8),
prefix sum `l < k` in Eq. (10), and cardinality-`k.val` / `k.val + 1` load bounds
`loadLowerBound`, `loadUpperBound`). -/
@[expose]
def IsMilpFeasible [DecidableEq V] (I : CppLcInstance G) (hm : 0 < G.edgeFinset.card)
    (M : MilpVars G G.edgeFinset.card) : Prop :=
  let m := G.edgeFinset.card
  (∀ e ∈ G.edgeFinset, ∑ k : Fin m, edgeSymSum (M.y k) e = 1) ∧
  (∀ k : Fin m, ∑ e ∈ G.edgeFinset, edgeSymSum (M.y k) e = 1) ∧
  (∀ k : Fin m, M.f k.succ =
    M.f k.castSucc - ∑ e ∈ G.edgeFinset, I.demand e * edgeSymSum (M.y k) e) ∧
  (M.f 0 = I.totalDemand ∧ M.f ⟨m, Nat.lt_succ_self m⟩ = 0) ∧
  (∀ v : V, v ≠ I.depot → ∀ k : Fin m,
    (if hk : k.val + 1 < m then
      inFlow (M.y k) v + inFlow (M.x k) v =
        outFlow (M.y ⟨k.val + 1, hk⟩) v + outFlow (M.x k) v
    else
      inFlow (M.y k) v + inFlow (M.x k) v = outFlow (M.x k) v)) ∧
  (inFlow (M.y ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩) I.depot +
      inFlow (M.x ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩) I.depot = 1 ∧
    outFlow (M.y ⟨0, hm⟩) I.depot = 1 ∧
    (∀ k : Fin m, 0 < k.val → ∀ hk : k.val + 1 < m,
      inFlow (M.y k) I.depot + inFlow (M.x k) I.depot =
        outFlow (M.y ⟨k.val + 1, hk⟩) I.depot + outFlow (M.x k) I.depot)) ∧
  (∀ k : Fin m, ∀ d : G.Dart,
    M.x k d ≤ (∑ l ∈ Finset.univ.filter (· < k), edgeSymSum (M.y l) d.edge) +
      M.y k d.symm) ∧
  (∀ k : Fin m, ∀ e ∈ G.edgeFinset,
    loadLowerBound I k.val * edgeSymSum (M.y k) e ≤ M.l k e ∧
    M.l k e ≤ M.f k.castSucc + loadLowerBound I k.val * (edgeSymSum (M.y k) e - 1) ∧
    M.f k.castSucc + loadUpperBound I k.val * (edgeSymSum (M.y k) e - 1) ≤ M.l k e ∧
    M.l k e ≤ loadUpperBound I k.val * edgeSymSum (M.y k) e) ∧
  (∀ k : Fin m, k.val + 1 < m → ∀ e ∈ G.edgeFinset,
    loadLowerBound I (k.val + 1) * edgeSymSum (M.x k) e ≤ M.r k e ∧
    M.r k e ≤ M.f k.succ + loadLowerBound I (k.val + 1) * (edgeSymSum (M.x k) e - 1) ∧
    M.f k.succ + loadUpperBound I (k.val + 1) * (edgeSymSum (M.x k) e - 1) ≤ M.r k e ∧
    M.r k e ≤ loadUpperBound I (k.val + 1) * edgeSymSum (M.x k) e) ∧
  (∀ k : Fin m, 0 < k.val → loadLowerBound I k.val ≤ M.f k.castSucc ∧
    M.f k.castSucc ≤ loadUpperBound I k.val) ∧
  (∀ k : Fin m, ∀ d : G.Dart, (M.x k d = 0 ∨ M.x k d = 1) ∧ (M.y k d = 0 ∨ M.y k d = 1))

lemma isMilpFeasible_def [DecidableEq V] (I : CppLcInstance G) (hm : 0 < G.edgeFinset.card)
    (M : MilpVars G G.edgeFinset.card) :
    IsMilpFeasible I hm M =
      let m := G.edgeFinset.card
      (∀ e ∈ G.edgeFinset, ∑ k : Fin m, edgeSymSum (M.y k) e = 1) ∧
      (∀ k : Fin m, ∑ e ∈ G.edgeFinset, edgeSymSum (M.y k) e = 1) ∧
      (∀ k : Fin m, M.f k.succ =
        M.f k.castSucc - ∑ e ∈ G.edgeFinset, I.demand e * edgeSymSum (M.y k) e) ∧
      (M.f 0 = I.totalDemand ∧ M.f ⟨m, Nat.lt_succ_self m⟩ = 0) ∧
      (∀ v : V, v ≠ I.depot → ∀ k : Fin m,
        (if hk : k.val + 1 < m then
          inFlow (M.y k) v + inFlow (M.x k) v =
            outFlow (M.y ⟨k.val + 1, hk⟩) v + outFlow (M.x k) v
        else
          inFlow (M.y k) v + inFlow (M.x k) v = outFlow (M.x k) v)) ∧
      (inFlow (M.y ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩) I.depot +
          inFlow (M.x ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩) I.depot = 1 ∧
        outFlow (M.y ⟨0, hm⟩) I.depot = 1 ∧
        (∀ k : Fin m, 0 < k.val → ∀ hk : k.val + 1 < m,
          inFlow (M.y k) I.depot + inFlow (M.x k) I.depot =
            outFlow (M.y ⟨k.val + 1, hk⟩) I.depot + outFlow (M.x k) I.depot)) ∧
      (∀ k : Fin m, ∀ d : G.Dart,
        M.x k d ≤ (∑ l ∈ Finset.univ.filter (· < k), edgeSymSum (M.y l) d.edge) +
          M.y k d.symm) ∧
      (∀ k : Fin m, ∀ e ∈ G.edgeFinset,
        loadLowerBound I k.val * edgeSymSum (M.y k) e ≤ M.l k e ∧
        M.l k e ≤ M.f k.castSucc + loadLowerBound I k.val * (edgeSymSum (M.y k) e - 1) ∧
        M.f k.castSucc + loadUpperBound I k.val * (edgeSymSum (M.y k) e - 1) ≤ M.l k e ∧
        M.l k e ≤ loadUpperBound I k.val * edgeSymSum (M.y k) e) ∧
      (∀ k : Fin m, k.val + 1 < m → ∀ e ∈ G.edgeFinset,
        loadLowerBound I (k.val + 1) * edgeSymSum (M.x k) e ≤ M.r k e ∧
        M.r k e ≤ M.f k.succ + loadLowerBound I (k.val + 1) * (edgeSymSum (M.x k) e - 1) ∧
        M.f k.succ + loadUpperBound I (k.val + 1) * (edgeSymSum (M.x k) e - 1) ≤ M.r k e ∧
        M.r k e ≤ loadUpperBound I (k.val + 1) * edgeSymSum (M.x k) e) ∧
      (∀ k : Fin m, 0 < k.val → loadLowerBound I k.val ≤ M.f k.castSucc ∧
        M.f k.castSucc ≤ loadUpperBound I k.val) ∧
      (∀ k : Fin m, ∀ d : G.Dart,
        (M.x k d = 0 ∨ M.x k d = 1) ∧ (M.y k d = 0 ∨ M.y k d = 1)) := rfl

end LoadBoundsAndObjective

section RouteToMilp

variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
variable {I : CppLcInstance G} {hm : 0 < G.edgeFinset.card}

/-- Convert a `SegmentedTour` into a `MilpVars` solution following Algorithm 4 (`main.tex:513-545`)
(`y_d^k = 1` on `S.serviceDart k`, `x_d^k = 1` for `d ∈ (S.deadheadWalk k).darts`, and exact
loads `f_k`, `l_e^k`, `r_e^k`). -/
@[expose]
noncomputable def SegmentedTour.toMilpVars (S : SegmentedTour I hm) :
    MilpVars G G.edgeFinset.card where
  y k d := if d = S.serviceDart k then 1 else 0
  x k d := if d ∈ (S.deadheadWalk k).darts then 1 else 0
  f j := if h : j.val < G.edgeFinset.card then S.loadBefore ⟨j.val, h⟩ else 0
  l k e := if e = (S.serviceDart k).edge then S.loadBefore k else 0
  r k e := if e ∈ (S.deadheadWalk k).edges then S.loadAfter k else 0

lemma SegmentedTour.toMilpVars_y (S : SegmentedTour I hm) (k : Fin G.edgeFinset.card)
    (d : G.Dart) : S.toMilpVars.y k d = if d = S.serviceDart k then 1 else 0 := rfl

lemma SegmentedTour.toMilpVars_x (S : SegmentedTour I hm) (k : Fin G.edgeFinset.card)
    (d : G.Dart) : S.toMilpVars.x k d = if d ∈ (S.deadheadWalk k).darts then 1 else 0 := rfl

lemma SegmentedTour.toMilpVars_f_castSucc (S : SegmentedTour I hm) (k : Fin G.edgeFinset.card) :
    S.toMilpVars.f k.castSucc = S.loadBefore k := by
  change (if h : k.val < G.edgeFinset.card then S.loadBefore ⟨k.val, h⟩ else 0) = _
  simp [k.isLt]

lemma SegmentedTour.toMilpVars_f_succ (S : SegmentedTour I hm) (k : Fin G.edgeFinset.card) :
    S.toMilpVars.f k.succ = S.loadAfter k := by
  change (if h : k.val + 1 < G.edgeFinset.card then S.loadBefore ⟨k.val + 1, h⟩ else 0) = _
  split_ifs with hk
  · exact S.loadBefore_succ hk
  · have hlast : k.val + 1 = G.edgeFinset.card := by omega
    rw [S.loadAfter_def]
    have hall : Finset.univ.filter (· ≤ k) = Finset.univ := by
      ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.le_def]
      omega
    rw [hall, S.sum_demand_serviceDart, sub_self]

lemma SegmentedTour.toMilpVars_l (S : SegmentedTour I hm) (k : Fin G.edgeFinset.card)
    (e : Sym2 V) : S.toMilpVars.l k e = if e = (S.serviceDart k).edge then S.loadBefore k else 0 :=
  rfl

lemma SegmentedTour.toMilpVars_r (S : SegmentedTour I hm) (k : Fin G.edgeFinset.card)
    (e : Sym2 V) : S.toMilpVars.r k e = if e ∈ (S.deadheadWalk k).edges then S.loadAfter k else 0 :=
  rfl

private lemma edgeSymSum_toMilpVars_y (S : SegmentedTour I hm) (k : Fin G.edgeFinset.card)
    (e : Sym2 V) :
    edgeSymSum (S.toMilpVars.y k) e = if e = (S.serviceDart k).edge then 1 else 0 := by
  by_cases he : e = (S.serviceDart k).edge
  · subst he; rw [edgeSymSum_dart_edge, S.toMilpVars_y, S.toMilpVars_y]
    simp [(S.serviceDart k).symm_ne]
  · rw [edgeSymSum_def, ite_eq_right_iff.mpr (fun h ↦ absurd h he), Finset.sum_eq_zero]
    intro d hd
    have hde : d.edge = e := (Finset.mem_filter.mp hd).2
    rw [S.toMilpVars_y, ite_eq_right]; rintro rfl; exact he hde.symm

private lemma walk_isTrail_symm_not_mem_darts {V : Type*} {G : SimpleGraph V}
    {u v : V} {p : G.Walk u v} (hp : p.IsTrail) {d : G.Dart} (hd : d ∈ p.darts) :
    d.symm ∉ p.darts := by
  induction p with
  | nil => simp at hd
  | @cons a b c hadj q ih =>
    rw [SimpleGraph.Walk.darts_cons, List.mem_cons] at hd
    rw [SimpleGraph.Walk.isTrail_cons] at hp
    rw [SimpleGraph.Walk.darts_cons, List.mem_cons]
    rcases hd with rfl | hq
    · rintro (hs | hmem)
      · exact (SimpleGraph.Dart.symm_ne _).symm hs
      · have he : (SimpleGraph.Dart.mk (a, b) hadj).edge ∈ q.edges := by
          rw [← SimpleGraph.Dart.edge_symm]
          exact SimpleGraph.Walk.edge_mem_edges_of_mem_darts hmem
        exact hp.2 he
    · rintro (hs | hmem)
      · have he : s(a, b) ∈ q.edges := by
          have : d.symm.edge = s(a, b) := by rw [hs]; rfl
          rw [SimpleGraph.Dart.edge_symm] at this
          rw [← this]
          exact SimpleGraph.Walk.edge_mem_edges_of_mem_darts hq
        exact hp.2 he
      · exact ih hp.1 hq hmem

private lemma edgeSymSum_toMilpVars_x_of_isTrail (S : SegmentedTour I hm)
    {k : Fin G.edgeFinset.card} (ht : (S.deadheadWalk k).IsTrail) (e : Sym2 V) :
    edgeSymSum (S.toMilpVars.x k) e = if e ∈ (S.deadheadWalk k).edges then 1 else 0 := by
  by_cases he : e ∈ (S.deadheadWalk k).edges
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd he h)]
    rw [SimpleGraph.Walk.edges_eq_map_darts, List.mem_map] at he
    obtain ⟨d, hd_mem, hd_edge⟩ := he
    rw [← hd_edge, edgeSymSum_dart_edge, S.toMilpVars_x, S.toMilpVars_x]
    have hnot : d.symm ∉ (S.deadheadWalk k).darts := walk_isTrail_symm_not_mem_darts ht hd_mem
    simp [hd_mem, hnot]
  · rw [edgeSymSum_def, ite_eq_right_iff.mpr (fun h ↦ absurd h he), Finset.sum_eq_zero]
    intro d hd; rw [S.toMilpVars_x, ite_eq_right]; intro hd_mem
    exact he ((Finset.mem_filter.mp hd).2 ▸
      SimpleGraph.Walk.edge_mem_edges_of_mem_darts hd_mem)

private lemma walk_isTrail_in_out_diff {u v : V} {p : G.Walk u v} (hp : p.IsTrail) (w : V) :
    inFlow (fun d ↦ if d ∈ p.darts then (1 : ℝ) else 0) w -
      outFlow (fun d ↦ if d ∈ p.darts then (1 : ℝ) else 0) w =
      (if v = w then 1 else 0) - (if u = w then 1 else 0) := by
  induction p with
  | nil =>
    simp only [inFlow_def, outFlow_def, SimpleGraph.Walk.darts_nil, List.not_mem_nil,
      ↓reduceIte, Finset.sum_const_zero, sub_self]
  | @cons a b c hadj q ih =>
    rw [SimpleGraph.Walk.isTrail_cons] at hp
    let d₀ : G.Dart := ⟨(a, b), hadj⟩
    have hd₀_not : d₀ ∉ q.darts := fun hmem ↦
      hp.2 (by simpa [d₀] using SimpleGraph.Walk.edge_mem_edges_of_mem_darts hmem)
    have hsplit : ∀ d : G.Dart,
        (if d ∈ (SimpleGraph.Walk.cons hadj q).darts then (1 : ℝ) else 0) =
          (if d = d₀ then 1 else 0) + (if d ∈ q.darts then 1 else 0) := by
      intro d
      by_cases h1 : d = d₀
      · subst h1; simp [d₀, hd₀_not]
      · simp [d₀, h1]
    have hIn : inFlow (fun d ↦ if d ∈ (SimpleGraph.Walk.cons hadj q).darts then (1 : ℝ) else 0) w =
        (if b = w then 1 else 0) + inFlow (fun d ↦ if d ∈ q.darts then (1 : ℝ) else 0) w := by
      simp_rw [inFlow_def, hsplit, Finset.sum_add_distrib]
      rw [← inFlow_def, inFlow_eq_single d₀ w]
    have hOut : outFlow (fun d ↦ if d ∈ (SimpleGraph.Walk.cons hadj q).darts then (1 : ℝ) else 0)
        w = (if a = w then 1 else 0) +
          outFlow (fun d ↦ if d ∈ q.darts then (1 : ℝ) else 0) w := by
      simp_rw [outFlow_def, hsplit, Finset.sum_add_distrib]
      rw [← outFlow_def, outFlow_eq_single d₀ w]
    rw [hIn, hOut]
    linarith [ih hp.1]

private lemma walk_isPath_in_start_eq_zero_aux {V : Type*} {G : SimpleGraph V}
    {u v : V} {p : G.Walk u v} (hp : p.IsPath)
    {d : G.Dart} (hd : d ∈ p.darts) : d.snd ≠ u := by
  intro heq
  cases p with
  | nil => simp at hd
  | cons hadj q =>
    have hnd := hp.support_nodup
    rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
    rw [SimpleGraph.Walk.darts_cons, List.mem_cons] at hd
    rcases hd with rfl | hq
    · exact hnd.1 (heq ▸ SimpleGraph.Walk.start_mem_support q)
    · exact hnd.1 (heq ▸ q.dart_snd_mem_support_of_mem_darts hq)

private lemma walk_isPath_out_end_eq_zero {u v : V} {p : G.Walk u v} (hp : p.IsPath) :
    outFlow (fun d ↦ if d ∈ p.darts then (1 : ℝ) else 0) v = 0 := by
  rw [outFlow_def, Finset.sum_eq_zero]
  intro d hd
  rw [ite_eq_right]; intro hmem
  have hrev : d.symm ∈ p.reverse.darts := by simpa using hmem
  exact walk_isPath_in_start_eq_zero_aux hp.reverse hrev (Finset.mem_filter.mp hd).2

private lemma walk_weight_eq_sum_edges {u v : V} {p : G.Walk u v} (hp : p.IsTrail)
    (w : Sym2 V → ℝ) :
    p.weight (fun x y ↦ w s(x, y)) = ∑ e ∈ G.edgeFinset, if e ∈ p.edges then w e else 0 := by
  induction p with
  | nil => simp
  | @cons a b c hadj q ih =>
    rw [SimpleGraph.Walk.isTrail_cons] at hp
    rw [SimpleGraph.Walk.weight_cons, ih hp.1]
    have hsplit : ∀ e : Sym2 V, (if e ∈ (SimpleGraph.Walk.cons hadj q).edges then w e else 0) =
        (if e = s(a, b) then w e else 0) + (if e ∈ q.edges then w e else 0) := by
      intro e
      by_cases he : e = s(a, b)
      · subst he; simp [hp.2]
      · simp [he]
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single s(a, b)]
    · simp
    · intro e _ he; simp [he]
    · intro hnot; exact absurd (SimpleGraph.mem_edgeFinset.mpr hadj) hnot

omit [Fintype V] [DecidableEq V] in
private lemma walk_weight_adjLen_mul {u v : V} (I : CppLcInstance G) (p : G.Walk u v) (c : ℝ) :
    p.weight I.adjLen * c = p.weight (fun x y ↦ I.len s(x, y) * c) := by
  induction p with
  | nil => simp
  | cons hadj q ih =>
    rw [SimpleGraph.Walk.weight_cons, SimpleGraph.Walk.weight_cons, I.adjLen_of_adj hadj,
      add_mul, ih]

omit [DecidableEq V] in
private lemma segmentedTour_prefix_bounds_aux (S : SegmentedTour I hm)
    (P : Fin G.edgeFinset.card → Prop) [DecidablePred P] :
    loadLowerBound I (Finset.univ.filter P).card ≤
        I.totalDemand - ∑ l ∈ Finset.univ.filter P, I.demand (S.serviceDart l).edge ∧
      I.totalDemand - ∑ l ∈ Finset.univ.filter P, I.demand (S.serviceDart l).edge ≤
        loadUpperBound I (Finset.univ.filter P).card := by
  classical
  let pref : Finset (Sym2 V) := (Finset.univ.filter P).image (fun l ↦ (S.serviceDart l).edge)
  have hpref_sub : pref ⊆ G.edgeFinset := by
    intro e' he'; rcases Finset.mem_image.mp he' with ⟨l, _, rfl⟩
    exact SimpleGraph.mem_edgeFinset.mpr (S.serviceDart l).edge_mem
  have hpref_card : pref.card = (Finset.univ.filter P).card :=
    Finset.card_image_of_injective _ S.edge_injective
  have hsum_pref : ∑ e' ∈ pref, I.demand e' =
      ∑ l ∈ Finset.univ.filter P, I.demand (S.serviceDart l).edge :=
    Finset.sum_image fun a _ b _ hab ↦ S.edge_injective hab
  have hbounds := sum_demand_mem_bounds I hpref_sub
  rwa [hpref_card, hsum_pref] at hbounds

private lemma card_filter_lt {m : ℕ} (k : Fin m) :
    (Finset.univ.filter (· < k)).card = k.val := by
  have hbi : Finset.univ.filter (· < k) =
      (Finset.range k.val).attach.image
        (fun j ↦ ⟨j.1, (Finset.mem_range.mp j.2).trans k.isLt⟩) := by
    ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_attach, Subtype.exists, Finset.mem_range, Fin.ext_iff, Fin.lt_def]
    exact ⟨fun hl ↦ ⟨l.val, hl, rfl⟩, fun ⟨j, hj, hjl⟩ ↦ hjl ▸ hj⟩
  rw [hbi, Finset.card_image_of_injective _ (fun a b hab ↦
    Subtype.ext (congrArg Fin.val hab)), Finset.card_attach, Finset.card_range]

private lemma card_filter_le {m : ℕ} (k : Fin m) :
    (Finset.univ.filter (· ≤ k)).card = k.val + 1 := by
  have hbi : Finset.univ.filter (· ≤ k) =
      (Finset.range (k.val + 1)).attach.image
        (fun j ↦ ⟨j.1, (Finset.mem_range.mp j.2).trans_le k.isLt⟩) := by
    ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_attach, Subtype.exists, Finset.mem_range, Fin.ext_iff, Fin.le_def]
    exact ⟨fun hl ↦ ⟨l.val, Nat.lt_succ_of_le hl, rfl⟩,
      fun ⟨j, hj, hjl⟩ ↦ Nat.lt_succ_iff.mp (hjl ▸ hj)⟩
  rw [hbi, Finset.card_image_of_injective _ (fun a b hab ↦
    Subtype.ext (congrArg Fin.val hab)), Finset.card_attach, Finset.card_range]

omit [DecidableEq V] in
private lemma segmentedTour_prefix_lt_bounds (S : SegmentedTour I hm) (k : Fin G.edgeFinset.card) :
    loadLowerBound I k.val ≤ S.loadBefore k ∧ S.loadBefore k ≤ loadUpperBound I k.val := by
  have h := segmentedTour_prefix_bounds_aux S (· < k)
  rwa [card_filter_lt k, ← S.loadBefore_def] at h

omit [DecidableEq V] in
private lemma segmentedTour_prefix_le_bounds (S : SegmentedTour I hm) (k : Fin G.edgeFinset.card) :
    loadLowerBound I (k.val + 1) ≤ S.loadAfter k ∧
      S.loadAfter k ≤ loadUpperBound I (k.val + 1) := by
  have h := segmentedTour_prefix_bounds_aux S (· ≤ k)
  rwa [card_filter_le k, ← S.loadAfter_def] at h

/-- Any `SegmentedTour` whose deadheading walks are simple paths (`Walk.IsPath`, e.g. from
`exists_simple_segmentedTour_of_isCoveringTour`) converts via `SegmentedTour.toMilpVars` into a
feasible solution of `IsMilpFeasible`. -/
theorem isMilpFeasible_toMilpVars (S : SegmentedTour I hm)
    (hpath : ∀ k : Fin G.edgeFinset.card, (S.deadheadWalk k).IsPath) :
    IsMilpFeasible I hm S.toMilpVars := by
  let m := G.edgeFinset.card
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨k₀, hk₀⟩ := S.mem_image_serviceDart_edge (SimpleGraph.mem_edgeFinset.mp he)
    simp_rw [edgeSymSum_toMilpVars_y]
    rw [Finset.sum_eq_single k₀]
    · simp [hk₀]
    · intro k _ hk; rw [ite_eq_right]; intro heq
      exact absurd (S.edge_injective (heq.symm.trans hk₀.symm)) hk
    · simp
  · intro k; simp_rw [edgeSymSum_toMilpVars_y]
    rw [Finset.sum_eq_single (S.serviceDart k).edge]
    · simp
    · intro e _ he; simp [he]
    · intro hnot; exact absurd (SimpleGraph.mem_edgeFinset.mpr (S.serviceDart k).edge_mem) hnot
  · intro k
    rw [S.toMilpVars_f_succ, S.toMilpVars_f_castSucc, S.loadAfter_eq_loadBefore_sub]
    simp_rw [edgeSymSum_toMilpVars_y]
    rw [Finset.sum_eq_single (S.serviceDart k).edge]
    · simp
    · intro e _ he; simp [he]
    · intro hnot; exact absurd (SimpleGraph.mem_edgeFinset.mpr (S.serviceDart k).edge_mem) hnot
  · refine ⟨?_, ?_⟩
    · change S.toMilpVars.f (⟨0, hm⟩ : Fin m).castSucc = I.totalDemand
      rw [S.toMilpVars_f_castSucc, S.loadBefore_zero]
    · have heq : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) =
          (⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ : Fin m).succ := by ext; dsimp [Fin.succ]; omega
      rw [heq, S.toMilpVars_f_succ, S.loadAfter_def]
      have hall : Finset.univ.filter (· ≤ (⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ : Fin m)) =
          Finset.univ := by
        ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.le_def]
        omega
      rw [hall, S.sum_demand_serviceDart, sub_self]
  · intro v hv k
    have hdiff := walk_isTrail_in_out_diff (hpath k).isTrail v
    change inFlow (S.toMilpVars.x k) v - outFlow (S.toMilpVars.x k) v = _ at hdiff
    have hin_y : inFlow (S.toMilpVars.y k) v = if (S.serviceDart k).snd = v then 1 else 0 :=
      inFlow_eq_single (S.serviceDart k) v
    split_ifs with hk
    · have hout_y : outFlow (S.toMilpVars.y ⟨k.val + 1, hk⟩) v =
          if (S.serviceDart ⟨k.val + 1, hk⟩).fst = v then 1 else 0 :=
        outFlow_eq_single (S.serviceDart ⟨k.val + 1, hk⟩) v
      have hiff : (if h : k.val + 1 < G.edgeFinset.card then
          (S.serviceDart ⟨k.val + 1, h⟩).fst else I.depot) =
          (S.serviceDart ⟨k.val + 1, hk⟩).fst := by simp [hk]
      rw [hiff] at hdiff; linarith
    · have hiff : (if h : k.val + 1 < G.edgeFinset.card then
          (S.serviceDart ⟨k.val + 1, h⟩).fst else I.depot) = I.depot := by simp [hk]
      rw [hiff, ite_eq_right_iff.mpr (fun h ↦ absurd h hv.symm)] at hdiff; linarith
  · refine ⟨?_, ?_, ?_⟩
    · let last : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
      have hdiff := walk_isTrail_in_out_diff (hpath last).isTrail I.depot
      change inFlow (S.toMilpVars.x last) I.depot -
        outFlow (S.toMilpVars.x last) I.depot = _ at hdiff
      have hnot : ¬last.val + 1 < G.edgeFinset.card := by dsimp [last]; omega
      have hiff : (if h : last.val + 1 < G.edgeFinset.card then
          (S.serviceDart ⟨last.val + 1, h⟩).fst else I.depot) = I.depot := by simp [hnot]
      rw [hiff, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at hdiff
      have hin_y : inFlow (S.toMilpVars.y last) I.depot =
          if (S.serviceDart last).snd = I.depot then 1 else 0 :=
        inFlow_eq_single (S.serviceDart last) I.depot
      have hout_x : outFlow (S.toMilpVars.x last) I.depot = 0 := by
        have hEnd := walk_isPath_out_end_eq_zero (hpath last)
        simpa [outFlow_def, S.toMilpVars_x, hiff] using hEnd
      linarith
    · have hys := outFlow_eq_single (S.serviceDart ⟨0, hm⟩) I.depot
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd S.fst_zero h)] at hys; exact hys
    · intro k _ hk1
      have hdiff := walk_isTrail_in_out_diff (hpath k).isTrail I.depot
      change inFlow (S.toMilpVars.x k) I.depot - outFlow (S.toMilpVars.x k) I.depot = _ at hdiff
      have hin_y : inFlow (S.toMilpVars.y k) I.depot =
          if (S.serviceDart k).snd = I.depot then 1 else 0 := inFlow_eq_single _ _
      have hout_y : outFlow (S.toMilpVars.y ⟨k.val + 1, hk1⟩) I.depot =
          if (S.serviceDart ⟨k.val + 1, hk1⟩).fst = I.depot then 1 else 0 := outFlow_eq_single _ _
      have hiff : (if h : k.val + 1 < G.edgeFinset.card then
          (S.serviceDart ⟨k.val + 1, h⟩).fst else I.depot) =
          (S.serviceDart ⟨k.val + 1, hk1⟩).fst := by simp [hk1]
      rw [hiff] at hdiff; linarith
  · intro k d
    have hy_nonneg : ∀ l, 0 ≤ edgeSymSum (S.toMilpVars.y l) d.edge := fun l ↦ by
      rw [edgeSymSum_toMilpVars_y]; split_ifs <;> norm_num
    have hsum_nonneg : 0 ≤ ∑ l ∈ Finset.univ.filter (· < k), edgeSymSum (S.toMilpVars.y l) d.edge :=
      Finset.sum_nonneg fun l _ ↦ hy_nonneg l
    have hy_symm_nonneg : 0 ≤ S.toMilpVars.y k d.symm := by
      rw [S.toMilpVars_y]; split_ifs <;> norm_num
    rw [S.toMilpVars_x]
    by_cases hd : d ∈ (S.deadheadWalk k).darts
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hd h)]
      obtain ⟨l, hl_le, hl_eq⟩ :=
        S.deadhead_mem_prefix k (SimpleGraph.Walk.edge_mem_edges_of_mem_darts hd)
      rcases lt_or_eq_of_le hl_le with hlt | rfl
      · have h1 : edgeSymSum (S.toMilpVars.y l) d.edge = 1 := by
          rw [edgeSymSum_toMilpVars_y, ite_eq_left_iff.mpr (fun h ↦ absurd hl_eq h)]
        have hle : (1 : ℝ) ≤ ∑ l' ∈ Finset.univ.filter (· < k),
            edgeSymSum (S.toMilpVars.y l') d.edge := by
          rw [← h1]
          exact Finset.single_le_sum (fun l' _ ↦ hy_nonneg l')
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
        linarith
      · have hy_symm_one : S.toMilpVars.y l d.symm = 1 := by
          rcases (SimpleGraph.dart_edge_eq_iff _ _).mp hl_eq with h | h
          · exfalso
            exact walk_isPath_in_start_eq_zero_aux (hpath l) hd
              (congrArg (fun x : G.Dart ↦ x.snd) h)
          · rw [S.toMilpVars_y, ite_eq_left_iff]; intro hne
            exact absurd (by rw [h, SimpleGraph.Dart.symm_symm]) hne
        linarith
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hd)]; linarith
  · intro k e _
    obtain ⟨hLb, hUb⟩ := segmentedTour_prefix_lt_bounds S k
    rw [edgeSymSum_toMilpVars_y, S.toMilpVars_l, S.toMilpVars_f_castSucc]
    split_ifs <;> refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · intro k _ e _
    obtain ⟨hLb, hUb⟩ := segmentedTour_prefix_le_bounds S k
    rw [edgeSymSum_toMilpVars_x_of_isTrail S (hpath k).isTrail, S.toMilpVars_r,
      S.toMilpVars_f_succ]
    by_cases he_mem : e ∈ (S.deadheadWalk k).edges
    · simp only [he_mem, ↓reduceIte, mul_one, sub_self, mul_zero, add_zero]
      exact ⟨hLb, le_rfl, le_rfl, hUb⟩
    · simp only [he_mem, ↓reduceIte, mul_zero, zero_sub, mul_neg, mul_one]
      exact ⟨le_rfl, by linarith, by linarith, le_rfl⟩
  · intro k _; rw [S.toMilpVars_f_castSucc]; exact segmentedTour_prefix_lt_bounds S k
  · intro k d; rw [S.toMilpVars_x, S.toMilpVars_y]
    exact ⟨by by_cases hx : d ∈ (S.deadheadWalk k).darts <;> simp [hx],
      by by_cases hy : d = S.serviceDart k <;> simp [hy]⟩

/-- For any `SegmentedTour S` with simple-path deadheading walks, the MILP objective of
`S.toMilpVars` equals `S.segmentedTourCost`. -/
theorem milpObjective_toMilpVars_eq (S : SegmentedTour I hm)
    (hpath : ∀ k : Fin G.edgeFinset.card, (S.deadheadWalk k).IsPath) :
    milpObjective I S.toMilpVars = S.segmentedTourCost := by
  rw [milpObjective_def, S.segmentedTourCost_def]
  have hterm1 : ∀ k : Fin G.edgeFinset.card,
      (∑ e ∈ G.edgeFinset,
        I.len e * ((I.curbWeight - I.demand e / 2) * edgeSymSum (S.toMilpVars.y k) e +
          I.curbWeight * edgeSymSum (S.toMilpVars.x k) e)) =
      I.len (S.serviceDart k).edge * (I.curbWeight - I.demand (S.serviceDart k).edge / 2) +
        (S.deadheadWalk k).weight I.adjLen * I.curbWeight := by
    intro k
    simp_rw [edgeSymSum_toMilpVars_y, edgeSymSum_toMilpVars_x_of_isTrail S (hpath k).isTrail]
    have hsplit : ∀ e ∈ G.edgeFinset,
        I.len e * ((I.curbWeight - I.demand e / 2) *
            (if e = (S.serviceDart k).edge then 1 else 0) +
          I.curbWeight * (if e ∈ (S.deadheadWalk k).edges then 1 else 0)) =
        (if e = (S.serviceDart k).edge then I.len e * (I.curbWeight - I.demand e / 2) else 0) +
          (if e ∈ (S.deadheadWalk k).edges then I.len e * I.curbWeight else 0) := by
      intro e _
      by_cases hy : e = (S.serviceDart k).edge
      · subst hy
        by_cases hx : (S.serviceDart k).edge ∈ (S.deadheadWalk k).edges
        · simp [hx]; ring
        · simp [hx]
      · by_cases hx : e ∈ (S.deadheadWalk k).edges <;> simp [hy, hx]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single (S.serviceDart k).edge]
      · simp
      · intro e _ he; simp [he]
      · intro hnot; exact absurd (SimpleGraph.mem_edgeFinset.mpr (S.serviceDart k).edge_mem) hnot
    · rw [walk_weight_adjLen_mul,
        walk_weight_eq_sum_edges (hpath k).isTrail (fun e ↦ I.len e * I.curbWeight)]
  have hterm2 : ∀ k : Fin G.edgeFinset.card,
      (∑ e ∈ G.edgeFinset, I.len e * S.toMilpVars.l k e) =
        I.len (S.serviceDart k).edge * S.loadBefore k := by
    intro k; simp_rw [S.toMilpVars_l]
    rw [Finset.sum_eq_single (S.serviceDart k).edge]
    · simp
    · intro e _ he; simp [he]
    · intro hnot; exact absurd (SimpleGraph.mem_edgeFinset.mpr (S.serviceDart k).edge_mem) hnot
  have hterm3 : ∀ k : Fin G.edgeFinset.card,
      (if k.val + 1 < G.edgeFinset.card then
        ∑ e ∈ G.edgeFinset, I.len e * S.toMilpVars.r k e else 0) =
        (S.deadheadWalk k).weight I.adjLen * S.loadAfter k := by
    intro k; split_ifs with hk
    · simp_rw [S.toMilpVars_r]
      rw [walk_weight_adjLen_mul,
        walk_weight_eq_sum_edges (hpath k).isTrail (fun e ↦ I.len e * S.loadAfter k)]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      by_cases hx : e ∈ (S.deadheadWalk k).edges <;> simp [hx]
    · have hlast : k.val + 1 = G.edgeFinset.card := by omega
      have hload0 : S.loadAfter k = 0 := by
        rw [S.loadAfter_def]
        have hall : Finset.univ.filter (· ≤ k) = Finset.univ := by
          ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.le_def]
          omega
        rw [hall, S.sum_demand_serviceDart, sub_self]
      rw [hload0, mul_zero]
  simp_rw [hterm1, hterm2, hterm3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [I.serviceCost_def]; ring

/-- Any covering closed walk at `I.depot` yields a feasible MILP solution whose objective is at most
`I.walkCost w`. -/
theorem exists_milpVars_le_walkCost (hm : 0 < G.edgeFinset.card)
    {w : G.Walk I.depot I.depot} (hw : IsCoveringTour G I.depot w) :
    ∃ M : MilpVars G G.edgeFinset.card,
      IsMilpFeasible I hm M ∧ milpObjective I M ≤ I.walkCost w := by
  obtain ⟨S, hpath, hle⟩ := exists_simple_segmentedTour_of_isCoveringTour I hm hw
  exact ⟨S.toMilpVars, isMilpFeasible_toMilpVars S hpath,
    (milpObjective_toMilpVars_eq S hpath).trans_le hle⟩

end RouteToMilp

attribute [nolint defsWithUnderscore]
  MilpVars.x MilpVars.y MilpVars.l MilpVars.r MilpVars.f edgeSymSum inFlow outFlow
  minSubsetDemand maxSubsetDemand loadLowerBound loadUpperBound literalLoadLowerBound
  literalLoadUpperBound milpObjective IsMilpFeasible SegmentedTour.toMilpVars

end Papers.arxiv_2607_22542
