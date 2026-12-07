module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Bülte, Philip Mayer, Lars Müller,
   Petra Mutzel, "A Separator-based Algorithm for the Graph Edit Distance Problem",
   arXiv:2608.04583, https://arxiv.org/abs/2608.04583. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import Papers.arxiv_2608_04583.Algorithm
public import Papers.arxiv_2608_04583.Complexity
public import Papers.arxiv_2608_04583.Defs
public import Papers.arxiv_2608_04583.MinorSeparator
public import Papers.arxiv_2608_04583.PlanarSeparator
public import Papers.arxiv_2608_04583.PlanarTopology
public import Papers.arxiv_2608_04583.Separator
public import Papers.arxiv_2608_04583.TreewidthSeparator

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Applications: SR-GED Corollaries, TSP, and QAP

This module formalizes the algorithmic corollaries and combinatorial optimization applications in
Section 5 and Appendix B of Bülte–Mayer–Müller–Mutzel (`arXiv:2608.04583`) unconditionally under
standard Lean axioms:

1. **Exponential-Time / Polynomial-Space Corollaries** (`main.tex:672-675`):
   - `srGed_expTime_minorFree` ($K_h$-minor-free graphs), `srGed_expTime_wagnerPlanar` /
     `srGed_expTime_topologicallyPlanar` (planar graphs), and `srGed_expTime_treewidth`
     (hereditary classes with strictly sublinear treewidth bound).
2. **Traveling Salesperson Problem (TSP)** (`main.tex:156, 679-683`):
   - Exact reduction `tspToGedEdgeCost` from symmetric TSP on `n ≥ 3` vertices to `GED(C_n, K_n)`,
     `(2/3, 2)`-balanced-separability of `cycleGraph n`, and `tsp_expTime_polySpace`
     (`O*((4 + ε)^n)` time and polynomial space).
3. **Quadratic Assignment Problem (QAP)** (`main.tex:690-692, 726-763`):
   - Exact reductions `ged_qapToCompleteGed_eq_qapOpt` (`GED(K_n, K_n)`) and
     `ged_qapToSparseGed_eq_qapOpt` (`GED(G_flow, K_n)` on `qapFlowGraph`), and
     `qap_expTime_polySpace` (`O*((4 + ε)^n)` time and polynomial space whenever `qapFlowGraph` is
     `(α, O(n^(1-δ)))`-balanced-separable).
4. **Non-degenerate joint non-vacuity witnesses** for planar/minor-free/treewidth, TSP, and QAP.

## Main definitions

* `Papers.arxiv_2608_04583.TspInstance`, `tspTourWeight`, `tspOpt`, `tspToGedEdgeCost`.
* `Papers.arxiv_2608_04583.QapInstance`, `qapObjective`, `qapOpt`, `qapFlowGraph`,
  `qapNodeCost`, `qapEdgeCost`.

## Main results

* `Papers.arxiv_2608_04583.srGed_expTime_minorFree`,
  `Papers.arxiv_2608_04583.srGed_expTime_wagnerPlanar`,
  `Papers.arxiv_2608_04583.srGed_expTime_topologicallyPlanar`,
  `Papers.arxiv_2608_04583.srGed_expTime_treewidth` (`main.tex:672-675`).
* `Papers.arxiv_2608_04583.ged_tspToGed_eq_tspOpt`,
  `Papers.arxiv_2608_04583.cycleGraph_isAlphaBalancedSeparable`,
  `Papers.arxiv_2608_04583.tsp_expTime_polySpace` (`main.tex:679-683`).
* `Papers.arxiv_2608_04583.ged_qapToCompleteGed_eq_qapOpt`,
  `Papers.arxiv_2608_04583.ged_qapToSparseGed_eq_qapOpt`,
  `Papers.arxiv_2608_04583.qap_expTime_polySpace` (`main.tex:690-692, 726-763`).
-/

public section

namespace Papers.arxiv_2608_04583

open scoped NNReal BigOperators
open SimpleGraph Asymptotics Filter

/-! ### 2. Exponential-Time and Polynomial-Space SR-GED Corollaries (`main.tex:672-675`) -/

section SrGedCorollaries

/-- `minorFreeSepBound h n = O(n^(1/2))`. -/
private lemma minorFreeSepBound_isBigO (h : ℕ) :
    (fun n : ℕ ↦ (minorFreeSepBound h n : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (1 - (1 / 2 : ℝ))) := by
  refine IsBigO.of_bound (2 * (h : ℝ) * Real.sqrt (h : ℝ)) ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  have h1 := minorFreeSepBound_le h n
  have h2 : Real.sqrt (n : ℝ) = (n : ℝ) ^ (1 - (1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow]; congr 1; norm_num
  rwa [← h2]

/-- `planarSepBound n = O(n^(1/2))`. -/
private lemma planarSepBound_isBigO :
    (fun n : ℕ ↦ (planarSepBound n : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (1 - (1 / 2 : ℝ))) := by
  refine IsBigO.of_bound (2 * Real.sqrt 2) ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  have h1 := planarSepBound_le n
  have h2 : Real.sqrt (n : ℝ) = (n : ℝ) ^ (1 - (1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow]; congr 1; norm_num
  rwa [← h2]

/-- **Corollary — $K_h$-minor-free graphs** (`main.tex:672-675`): for any fixed `h : ℕ` and
`ε > 0`, `SR-GED` computes `GED(G, H)` in `O*((4 + ε)^n)` time and polynomial space on every
family of `K_h`-minor-free graphs. -/
theorem srGed_expTime_minorFree {h : ℕ} {ε : ℝ} {threshold : ℕ}
    (params : SrGedCostParams) (hε : 0 < ε) :
    ∃ (α : ℝ) (s' : ℕ → ℕ),
      1 / 2 < α ∧ α < 1 ∧ Monotone s' ∧
      (∀ (G H : ∀ n : ℕ, SimpleGraph (Fin n)),
        (∀ n, ¬ IsMinor (completeGraph (Fin h)) (G n)) →
        IsBigOStar
          (fun n ↦ (srGedTime (balancedSeparatorStrategy α s' threshold) params s' n (G n) (H n) :
            ℝ))
          (fun n ↦ (4 + ε) ^ n) ∧
        IsPolyBounded
          (fun n ↦ (srGedSpace (balancedSeparatorStrategy α s' threshold) params n (G n) (H n) :
            ℝ))) := by
  obtain ⟨α, s', hlo, hhi, hs', -, hres⟩ :=
    srGedTime_expTime_of_sublinear (threshold := threshold) params hε
      (by norm_num : (0 : ℝ) < 2 / 3) (by norm_num : (2 / 3 : ℝ) < 1)
      (by norm_num : (0 : ℝ) < 1 / 2) (minorFreeSepBound_isBigO h)
  exact ⟨α, s', hlo, hhi, hs', fun G H hG ↦
    hres G H (fun n ↦ isAlphaBalancedSeparable_of_not_isMinor_completeGraph (hG n))⟩

/-- **Corollary — Wagner-planar graphs** (`main.tex:672-675`): for any `ε > 0`, `SR-GED` computes
`GED(G, H)` in `O*((4 + ε)^n)` time and polynomial space on every family of Wagner-planar graphs. -/
theorem srGed_expTime_wagnerPlanar {ε : ℝ} {threshold : ℕ}
    (params : SrGedCostParams) (hε : 0 < ε) :
    ∃ (α : ℝ) (s' : ℕ → ℕ),
      1 / 2 < α ∧ α < 1 ∧ Monotone s' ∧
      (∀ (G H : ∀ n : ℕ, SimpleGraph (Fin n)),
        (∀ n, (G n).IsWagnerPlanar) →
        IsBigOStar
          (fun n ↦ (srGedTime (balancedSeparatorStrategy α s' threshold) params s' n (G n) (H n) :
            ℝ))
          (fun n ↦ (4 + ε) ^ n) ∧
        IsPolyBounded
          (fun n ↦ (srGedSpace (balancedSeparatorStrategy α s' threshold) params n (G n) (H n) :
            ℝ))) := by
  obtain ⟨α, s', hlo, hhi, hs', -, hres⟩ :=
    srGedTime_expTime_of_sublinear (threshold := threshold) params hε
      (by norm_num : (0 : ℝ) < 2 / 3) (by norm_num : (2 / 3 : ℝ) < 1)
      (by norm_num : (0 : ℝ) < 1 / 2) planarSepBound_isBigO
  exact ⟨α, s', hlo, hhi, hs', fun G H hG ↦
    hres G H (fun n ↦ isAlphaBalancedSeparable_of_isWagnerPlanar (hG n))⟩

/-- **Corollary — Topologically planar graphs** (`main.tex:672-675`): for any `ε > 0`, `SR-GED`
computes `GED(G, H)` in `O*((4 + ε)^n)` time and polynomial space on every family of topologically
planar graphs. -/
theorem srGed_expTime_topologicallyPlanar {ε : ℝ} {threshold : ℕ}
    (params : SrGedCostParams) (hε : 0 < ε) :
    ∃ (α : ℝ) (s' : ℕ → ℕ),
      1 / 2 < α ∧ α < 1 ∧ Monotone s' ∧
      (∀ (G H : ∀ n : ℕ, SimpleGraph (Fin n)),
        (∀ n, (G n).IsTopologicallyPlanar) →
        IsBigOStar
          (fun n ↦ (srGedTime (balancedSeparatorStrategy α s' threshold) params s' n (G n) (H n) :
            ℝ))
          (fun n ↦ (4 + ε) ^ n) ∧
        IsPolyBounded
          (fun n ↦ (srGedSpace (balancedSeparatorStrategy α s' threshold) params n (G n) (H n) :
            ℝ))) := by
  obtain ⟨α, s', hlo, hhi, hs', hres⟩ :=
    srGed_expTime_wagnerPlanar (threshold := threshold) params hε
  exact ⟨α, s', hlo, hhi, hs', fun G H hG ↦
    hres G H (fun n ↦ isWagnerPlanar_of_isTopologicallyPlanar (hG n))⟩

/-- **Corollary — Hereditary classes of strictly sublinear treewidth** (`main.tex:672-675`): if `𝒞`
is a hereditary graph class whose treewidth is bounded by a strictly sublinear function `s`, then
for any `ε > 0`, `SR-GED` computes `GED(G, H)` in `O*((4 + ε)^n)` time and polynomial space on
`𝒞`. -/
theorem srGed_expTime_treewidth {𝒞 : ∀ {X : Type}, SimpleGraph X → Prop}
    {s : ℕ → ℕ} {ε : ℝ} {threshold : ℕ}
    (params : SrGedCostParams) (hε : 0 < ε) (hher : IsHereditaryClass 𝒞)
    (hsub : IsStrictlySublinear (fun n : ℕ ↦ (s n : ℝ)))
    (htw : ∀ (X : Type) [Finite X] (G : SimpleGraph X), 𝒞 G → G.treewidth ≤ s (Nat.card X)) :
    ∃ (α : ℝ) (s' : ℕ → ℕ),
      1 / 2 < α ∧ α < 1 ∧ Monotone s' ∧
      (∀ (G H : ∀ n : ℕ, SimpleGraph (Fin n)),
        (∀ n, 𝒞 (G n)) →
        IsBigOStar
          (fun n ↦ (srGedTime (balancedSeparatorStrategy α s' threshold) params s' n (G n) (H n) :
            ℝ))
          (fun n ↦ (4 + ε) ^ n) ∧
        IsPolyBounded
          (fun n ↦ (srGedSpace (balancedSeparatorStrategy α s' threshold) params n (G n) (H n) :
            ℝ))) := by
  obtain ⟨δ, hδ0, hδ1, hsO⟩ := hsub.exists_isBigO
  have h1O : (fun _ : ℕ ↦ (1 : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 - δ)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact Real.one_le_rpow hn1 (by linarith)
  have hs1O : (fun n : ℕ ↦ ((s n + 1 : ℕ) : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 - δ)) := by
    have hadd := hsO.add h1O
    refine hadd.congr' ?_ EventuallyEq.rfl
    filter_upwards with n; push_cast; rfl
  have hsub1 : IsStrictlySublinear (fun n : ℕ ↦ ((s n + 1 : ℕ) : ℝ)) :=
    isStrictlySublinear_of_isBigO hδ0 hδ1 hs1O
  have hher' : IsHereditaryClass (fun {X : Type} (G : SimpleGraph X) ↦ Finite X ∧ 𝒞 G) :=
    isHereditaryClass_of_forall fun G ⟨_, hG⟩ U ↦ ⟨inferInstance, hher.induce G hG U⟩
  obtain ⟨α, s', hlo, hhi, hs', hres⟩ :=
    srGedTime_expTime_hereditary (threshold := threshold) params hε
      (by norm_num : (0 : ℝ) < 2 / 3) (by norm_num : (2 / 3 : ℝ) < 1) hher' hsub1
      (fun G ⟨_, hG⟩ ↦
        exists_alphaSeparator_of_hasTreewidthLe (SimpleGraph.treewidth_le_iff.mp (htw _ G hG)))
  exact ⟨α, s', hlo, hhi, hs', fun G H hG ↦ hres G H fun n ↦ ⟨inferInstance, hG n⟩⟩

end SrGedCorollaries

/-! ### 3. Traveling Salesperson Problem (`main.tex:156, 679-683`) -/

section TSP

/-- A symmetric Traveling Salesperson Problem (TSP) instance on an arbitrary undirected graph
`graph : SimpleGraph V` with nonnegative edge weights `weight` (`main.tex:156, 679-683`). -/
@[ext]
structure GraphTspInstance (V : Type*) where
  /-- Underlying undirected graph `G` in which Hamiltonian cycles are sought. -/
  graph : SimpleGraph V
  /-- Edge weight function `w(u, v)` on vertex pairs. -/
  weight : V → V → ℝ≥0
  /-- Symmetry of edge weights. -/
  weight_symm : ∀ u v, weight u v = weight v u

/-- Predicate asserting that a vertex ordering `φ : Fin n ≃ V` forms a Hamiltonian cycle in `G`. -/
def IsHamiltonianTour {V : Type*} {n : ℕ} (G : SimpleGraph V) (φ : Fin n ≃ V) : Prop :=
  ∀ i : Fin n,
    G.Adj (φ i) (φ ⟨(i.1 + 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)⟩)

/-- Weight of a cyclic ordering `φ : Fin n ≃ V` in a `GraphTspInstance`. -/
def graphTspTourWeight {V : Type*} {n : ℕ} (inst : GraphTspInstance V) (φ : Fin n ≃ V) : ℝ≥0 :=
  ∑ i : Fin n,
    inst.weight (φ i) (φ ⟨(i.1 + 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)⟩)

/-- Prohibitive deletion penalty strictly exceeding the total weight of all potential edges
(`main.tex:156`). -/
noncomputable def graphTspPenalty {V : Type*} [Fintype V] (inst : GraphTspInstance V) : ℝ≥0 := by
  classical
  exact 1 + ∑ e ∈ potEdges V, Sym2.lift ⟨inst.weight, inst.weight_symm⟩ e

/-- Optimal TSP tour weight over all Hamiltonian cycles in `inst.graph` (`⊤` when `inst.graph`
has no Hamiltonian cycle). -/
noncomputable def graphTspOpt {V : Type*} (n : ℕ) (inst : GraphTspInstance V) : WithTop ℝ≥0 :=
  ⨅ φ : {φ : Fin n ≃ V // IsHamiltonianTour inst.graph φ},
    (graphTspTourWeight inst φ.1 : WithTop ℝ≥0)

/-- Semantic characterization of `IsHamiltonianTour`. -/
theorem isHamiltonianTour_iff {V : Type*} {n : ℕ} (G : SimpleGraph V) (φ : Fin n ≃ V) :
    IsHamiltonianTour G φ ↔
      ∀ i : Fin n,
        G.Adj (φ i) (φ ⟨(i.1 + 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)⟩) :=
  Iff.rfl

/-- Semantic sum formula for `graphTspTourWeight`. -/
theorem graphTspTourWeight_eq_sum {V : Type*} {n : ℕ} (inst : GraphTspInstance V)
    (φ : Fin n ≃ V) :
    graphTspTourWeight inst φ =
      ∑ i : Fin n,
        inst.weight (φ i)
          (φ ⟨(i.1 + 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)⟩) := by
  unfold graphTspTourWeight
  rfl

/-- Semantic infimum formula for `graphTspOpt`. -/
theorem graphTspOpt_eq_iInf {V : Type*} (n : ℕ) (inst : GraphTspInstance V) :
    graphTspOpt n inst =
      ⨅ φ : {φ : Fin n ≃ V // IsHamiltonianTour inst.graph φ},
        (graphTspTourWeight inst φ.1 : WithTop ℝ≥0) := by
  unfold graphTspOpt
  rfl

/-- Edge edit cost model encoding an arbitrary-graph TSP instance `(G, w)` as a GED instance
between `cycleGraph n` and `G` (`main.tex:156, 679-683`): substituting a cycle edge by an edge
`e ∈ E(G)` costs `w(e)`, deleting a cycle edge costs `graphTspPenalty inst`, and inserting any
other edge costs `0`. -/
noncomputable def graphTspToGedEdgeCost {V : Type*} [Fintype V] {n : ℕ}
    (inst : GraphTspInstance V) : EdgeEditCost (cycleGraph n) inst.graph where
  sub _ e' := Sym2.lift ⟨inst.weight, inst.weight_symm⟩ e'
  del _ := graphTspPenalty inst
  ins _ := 0

private lemma cycleEdgeMap_injective {n : ℕ} (hn : 3 ≤ n) :
    Function.Injective (fun i : Fin n ↦
      s(i, (⟨(i.1 + 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)⟩ : Fin n))) := by
  intro i j hEq
  rw [Sym2.eq_iff] at hEq
  rcases hEq with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact h1
  · exfalso
    have hv1 : i.1 = (j.1 + 1) % n := congrArg Fin.val h1
    have hv2 : (i.1 + 1) % n = j.1 := congrArg Fin.val h2
    by_cases hi : i.1 + 1 < n <;> by_cases hj : j.1 + 1 < n
    · rw [Nat.mod_eq_of_lt hi] at hv2; rw [Nat.mod_eq_of_lt hj] at hv1; omega
    · have hjeq : j.1 + 1 = n := by omega
      rw [Nat.mod_eq_of_lt hi] at hv2; rw [hjeq, Nat.mod_self] at hv1; omega
    · have hieq : i.1 + 1 = n := by omega
      rw [hieq, Nat.mod_self] at hv2; rw [Nat.mod_eq_of_lt hj] at hv1; omega
    · have hieq : i.1 + 1 = n := by omega
      have hjeq : j.1 + 1 = n := by omega
      rw [hieq, Nat.mod_self] at hv2; rw [hjeq, Nat.mod_self] at hv1; omega

private lemma filter_potEdges_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (potEdges (Fin n)).filter (fun e ↦ e ∈ (cycleGraph n).edgeFinset) =
      Finset.univ.image (fun i : Fin n ↦
        s(i, (⟨(i.1 + 1) % n,
          Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)⟩ : Fin n))) := by
  classical
  have _ : NeZero n := ⟨by omega⟩
  have hadd1 : ∀ x : Fin n, (x + 1).1 = (x.1 + 1) % n := fun x ↦ by
    have h1n : (1 : Fin n).1 = 1 := by change 1 % n = 1; exact Nat.mod_eq_of_lt (by omega)
    rw [Fin.val_add, h1n]
  ext e
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, mem_potEdges_iff,
    SimpleGraph.mem_edgeFinset]
  constructor
  · rintro ⟨_, he⟩
    refine Sym2.ind (fun u v huv ↦ ?_) e he
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj huv with h | h
    · dsimp only at h; refine ⟨u, ?_⟩
      have hsucc : u + 1 = ⟨(u.1 + 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) u.2)⟩ :=
        Fin.ext (hadd1 u)
      rw [← hsucc, h]
    · dsimp only at h; refine ⟨v, ?_⟩
      have hsucc : v + 1 = ⟨(v.1 + 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) v.2)⟩ :=
        Fin.ext (hadd1 v)
      rw [← hsucc, h, Sym2.eq_swap]
  · rintro ⟨i, rfl⟩
    have hsucc : i + 1 = ⟨(i.1 + 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)⟩ :=
      Fin.ext (hadd1 i)
    have hadj : (cycleGraph n).Adj i (i + 1) := TauCeti.cycleGraph_adj_add_one hn i
    rw [← hsucc]
    exact ⟨by simp [hadj.ne], hadj⟩

/-- Any bijection `φ : Fin n ≃ V` (`n ≥ 3`) has tour weight strictly below
`graphTspPenalty inst`. -/
theorem graphTspTourWeight_lt_penalty {V : Type*} [Fintype V] {n : ℕ} (hn : 3 ≤ n)
    (inst : GraphTspInstance V) (φ : Fin n ≃ V) :
    graphTspTourWeight inst φ < graphTspPenalty inst := by
  classical
  let f : Fin n → Sym2 V := fun i ↦
    s(φ i, φ ⟨(i.1 + 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)⟩)
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    have hij' : Sym2.map φ s(i, ⟨(i.1 + 1) % n, _⟩) = Sym2.map φ s(j, ⟨(j.1 + 1) % n, _⟩) := hij
    exact cycleEdgeMap_injective hn (Sym2.map.injective φ.injective hij')
  have hf_mem : ∀ i : Fin n, f i ∈ potEdges V := fun i ↦ by
    rw [mem_potEdges_iff]
    change φ i ≠ φ ⟨(i.1 + 1) % n, _⟩
    intro hEq
    have hfin := φ.injective hEq
    have hval := congrArg Fin.val hfin
    dsimp only at hval
    by_cases hi : i.1 + 1 < n
    · rw [Nat.mod_eq_of_lt hi] at hval; omega
    · have hieq : i.1 + 1 = n := by omega
      rw [hieq, Nat.mod_self] at hval; omega
  have hsum_le :
      graphTspTourWeight inst φ ≤
        ∑ e ∈ potEdges V, Sym2.lift ⟨inst.weight, inst.weight_symm⟩ e := by
    calc
      graphTspTourWeight inst φ
        = ∑ i : Fin n, Sym2.lift ⟨inst.weight, inst.weight_symm⟩ (f i) := rfl
      _ = ∑ e ∈ Finset.univ.image f, Sym2.lift ⟨inst.weight, inst.weight_symm⟩ e := by
          rw [Finset.sum_image (fun a _ b _ h ↦ hf_inj h)]
      _ ≤ ∑ e ∈ potEdges V, Sym2.lift ⟨inst.weight, inst.weight_symm⟩ e := by
          refine Finset.sum_le_sum_of_subset ?_
          intro e he
          rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
          exact hf_mem i
  rw [graphTspPenalty]
  exact lt_of_le_of_lt hsum_le (lt_add_of_pos_left _ zero_lt_one)

/-- For `n ≥ 3` and any Hamiltonian tour `φ : Fin n ≃ V` in `inst.graph`, the induced edit cost of
`φ` under `graphTspToGedEdgeCost inst` equals `graphTspTourWeight inst φ`. -/
theorem inducedEditCost_graphTspToGed_of_tour {V : Type*} [Fintype V] {n : ℕ} (hn : 3 ≤ n)
    (inst : GraphTspInstance V) {φ : Fin n ≃ V} (htour : IsHamiltonianTour inst.graph φ) :
    inducedEditCost (G := cycleGraph n) (H := inst.graph)
      (fun _ _ ↦ 0) (graphTspToGedEdgeCost inst) φ = graphTspTourWeight inst φ := by
  classical
  have _ : NeZero n := ⟨by omega⟩
  rw [inducedEditCost_eq_add, nodeEditCost_eq_sum, edgeEditCost_eq_sum]
  simp only [Finset.sum_const_zero, zero_add]
  have hadd1 : ∀ x : Fin n, (x + 1).1 = (x.1 + 1) % n := fun x ↦ by
    have h1n : (1 : Fin n).1 = 1 := by change 1 % n = 1; exact Nat.mod_eq_of_lt (by omega)
    rw [Fin.val_add, h1n]
  have hedge_eval : ∀ e ∈ potEdges (Fin n),
      (graphTspToGedEdgeCost inst).eval e (Sym2.map φ e) =
        if e ∈ (cycleGraph n).edgeFinset then
          Sym2.lift ⟨inst.weight, inst.weight_symm⟩ (Sym2.map φ e)
        else 0 := by
    intro e _
    by_cases hmem : e ∈ (cycleGraph n).edgeSet
    · have hmem' : e ∈ (cycleGraph n).edgeFinset := SimpleGraph.mem_edgeFinset.mpr hmem
      simp only [hmem', ↓reduceIte]
      have he_H : Sym2.map φ e ∈ inst.graph.edgeSet := by
        refine Sym2.ind (fun u v huv ↦ ?_) e hmem
        rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj huv with h | h
        · dsimp only at h; subst h
          have hsucc : u + 1 =
              ⟨(u.1 + 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) u.2)⟩ :=
            Fin.ext (hadd1 u)
          rw [hsucc]; exact htour u
        · dsimp only at h; subst h
          have hsucc : v + 1 =
              ⟨(v.1 + 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) v.2)⟩ :=
            Fin.ext (hadd1 v)
          rw [hsucc]; exact (htour v).symm
      exact (graphTspToGedEdgeCost inst).eval_of_mem_of_mem hmem he_H
    · have hmem' : e ∉ (cycleGraph n).edgeFinset := by rwa [SimpleGraph.mem_edgeFinset]
      simp only [hmem', ↓reduceIte]
      by_cases he_H : Sym2.map φ e ∈ inst.graph.edgeSet
      · rw [(graphTspToGedEdgeCost inst).eval_of_notMem_of_mem hmem he_H]; rfl
      · exact (graphTspToGedEdgeCost inst).eval_of_notMem_of_notMem hmem he_H
  rw [Finset.sum_congr rfl hedge_eval, ← Finset.sum_filter, filter_potEdges_cycleGraph hn]
  rw [Finset.sum_image (fun a _ b _ h ↦ cycleEdgeMap_injective hn h)]
  rfl

/-- For `n ≥ 3` and any bijection `φ : Fin n ≃ V` that is NOT a Hamiltonian tour in `inst.graph`,
its induced edit cost under `graphTspToGedEdgeCost inst` is at least `graphTspPenalty inst`. -/
theorem penalty_le_inducedEditCost_graphTspToGed_of_not_tour {V : Type*} [Fintype V] {n : ℕ}
    (hn : 3 ≤ n) (inst : GraphTspInstance V) {φ : Fin n ≃ V}
    (hnot : ¬ IsHamiltonianTour inst.graph φ) :
    graphTspPenalty inst ≤
      inducedEditCost (G := cycleGraph n) (H := inst.graph)
        (fun _ _ ↦ 0) (graphTspToGedEdgeCost inst) φ := by
  classical
  have _ : NeZero n := ⟨by omega⟩
  rw [IsHamiltonianTour] at hnot
  push Not at hnot
  obtain ⟨i, hi⟩ := hnot
  let j : Fin n := ⟨(i.1 + 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)⟩
  let e₀ : Sym2 (Fin n) := s(i, j)
  have he₀_pot : e₀ ∈ potEdges (Fin n) := by
    rw [mem_potEdges_iff]
    change i ≠ j
    intro hEq
    have hval := congrArg Fin.val hEq
    change i.1 = (i.1 + 1) % n at hval
    by_cases hlt : i.1 + 1 < n
    · rw [Nat.mod_eq_of_lt hlt] at hval; omega
    · have hieq : i.1 + 1 = n := by omega
      rw [hieq, Nat.mod_self] at hval; omega
  have he₀_cycle : e₀ ∈ (cycleGraph n).edgeSet := by
    have hadd1 : (i + 1).1 = (i.1 + 1) % n := by
      have h1n : (1 : Fin n).1 = 1 := by change 1 % n = 1; exact Nat.mod_eq_of_lt (by omega)
      rw [Fin.val_add, h1n]
    have hsucc : i + 1 = j := Fin.ext hadd1
    dsimp only [e₀]
    rw [← hsucc]
    exact TauCeti.cycleGraph_adj_add_one hn i
  have he₀_notH : Sym2.map φ e₀ ∉ inst.graph.edgeSet := hi
  have heval : (graphTspToGedEdgeCost inst).eval e₀ (Sym2.map φ e₀) = graphTspPenalty inst :=
    (graphTspToGedEdgeCost inst).eval_of_mem_of_notMem he₀_cycle he₀_notH
  rw [inducedEditCost_eq_add, nodeEditCost_eq_sum, edgeEditCost_eq_sum]
  calc
    graphTspPenalty inst
      = (graphTspToGedEdgeCost inst).eval e₀ (Sym2.map φ e₀) := heval.symm
    _ ≤ ∑ e ∈ potEdges (Fin n), (graphTspToGedEdgeCost inst).eval e (Sym2.map φ e) :=
        Finset.single_le_sum
          (f := fun e ↦ (graphTspToGedEdgeCost inst).eval e (Sym2.map φ e))
          (fun _ _ ↦ bot_le) he₀_pot
    _ ≤ (∑ v : Fin n, (0 : ℝ≥0)) +
          ∑ e ∈ potEdges (Fin n), (graphTspToGedEdgeCost inst).eval e (Sym2.map φ e) :=
        le_add_self

/-- **Arbitrary-Graph TSP Hamiltonicity Characterization (`main.tex:156, 679-683`)**:
for `n ≥ 3` and `|V| = n`, `GED(C_n, G) < graphTspPenalty inst` if and only if `G` admits a
Hamiltonian tour. -/
theorem ged_graphTspToGed_lt_penalty_iff {V : Type*} [Fintype V] {n : ℕ} (hn : 3 ≤ n)
    (hcard : Fintype.card V = n) (inst : GraphTspInstance V) :
    ged (cycleGraph n) inst.graph (fun _ _ ↦ 0) (graphTspToGedEdgeCost inst) <
        graphTspPenalty inst ↔
      ∃ φ : Fin n ≃ V, IsHamiltonianTour inst.graph φ := by
  constructor
  · intro hlt
    obtain ⟨φ, hφ⟩ := exists_optimal_nodeMap (G := cycleGraph n) (H := inst.graph)
      (fun _ _ ↦ 0) (graphTspToGedEdgeCost inst) (by rw [Fintype.card_fin, hcard])
    by_contra hnone
    have hnot : ¬ IsHamiltonianTour inst.graph φ := fun ht ↦ hnone ⟨φ, ht⟩
    have hge := penalty_le_inducedEditCost_graphTspToGed_of_not_tour hn inst hnot
    rw [hφ] at hge
    exact not_le_of_gt hlt hge
  · rintro ⟨φ, hφ⟩
    calc
      ged (cycleGraph n) inst.graph (fun _ _ ↦ 0) (graphTspToGedEdgeCost inst)
        ≤ inducedEditCost (G := cycleGraph n) (H := inst.graph)
            (fun _ _ ↦ 0) (graphTspToGedEdgeCost inst) φ := ged_le_inducedEditCost _ _ φ
      _ = graphTspTourWeight inst φ := inducedEditCost_graphTspToGed_of_tour hn inst hφ
      _ < graphTspPenalty inst := graphTspTourWeight_lt_penalty hn inst φ

/-- **Arbitrary-Graph TSP-to-GED Exact Equivalence (`main.tex:156, 679-683`)**:
for `n ≥ 3` and `|V| = n`, whenever `inst.graph` has a Hamiltonian cycle,
`GED(C_n, G)` under `graphTspToGedEdgeCost` equals the optimal Hamiltonian tour weight
(and in `WithTop ℝ≥0`, `(ged ... : WithTop ℝ≥0) = graphTspOpt n inst`). -/
theorem ged_graphTspToGed_eq_opt {V : Type*} [Fintype V] {n : ℕ} (hn : 3 ≤ n)
    (hcard : Fintype.card V = n) (inst : GraphTspInstance V)
    (hham : ∃ φ : Fin n ≃ V, IsHamiltonianTour inst.graph φ) :
    (ged (cycleGraph n) inst.graph (fun _ _ ↦ 0) (graphTspToGedEdgeCost inst) : WithTop ℝ≥0) =
      graphTspOpt n inst := by
  obtain ⟨φ₀, hφ₀⟩ := hham
  let _ : Nonempty {φ : Fin n ≃ V // IsHamiltonianTour inst.graph φ} := ⟨⟨φ₀, hφ₀⟩⟩
  have hged_lt :
      ged (cycleGraph n) inst.graph (fun _ _ ↦ 0) (graphTspToGedEdgeCost inst) <
        graphTspPenalty inst :=
    (ged_graphTspToGed_lt_penalty_iff hn hcard inst).mpr ⟨φ₀, hφ₀⟩
  have hle_opt :
      (ged (cycleGraph n) inst.graph (fun _ _ ↦ 0) (graphTspToGedEdgeCost inst) : WithTop ℝ≥0) ≤
        graphTspOpt n inst := by
    rw [graphTspOpt]
    refine le_iInf fun φ ↦ ?_
    rw [WithTop.coe_le_coe, ← inducedEditCost_graphTspToGed_of_tour hn inst φ.2]
    exact ged_le_inducedEditCost _ _ φ.1
  have hopt_le :
      graphTspOpt n inst ≤
        (ged (cycleGraph n) inst.graph (fun _ _ ↦ 0)
          (graphTspToGedEdgeCost inst) : WithTop ℝ≥0) := by
    obtain ⟨φ, hφ⟩ := exists_optimal_nodeMap (G := cycleGraph n) (H := inst.graph)
      (fun _ _ ↦ 0) (graphTspToGedEdgeCost inst) (by rw [Fintype.card_fin, hcard])
    have htour : IsHamiltonianTour inst.graph φ := by
      by_contra hnot
      have hge := penalty_le_inducedEditCost_graphTspToGed_of_not_tour hn inst hnot
      rw [hφ] at hge
      exact not_le_of_gt hged_lt hge
    rw [← hφ, inducedEditCost_graphTspToGed_of_tour hn inst htour]
    exact iInf_le (fun ψ : {ψ : Fin n ≃ V // IsHamiltonianTour inst.graph ψ} ↦
      (graphTspTourWeight inst ψ.1 : WithTop ℝ≥0)) ⟨φ, htour⟩
  exact le_antisymm hle_opt hopt_le

/-- A symmetric Traveling Salesperson Problem (TSP) instance on vertex set `V` with nonnegative
edge weights `dist` (complete-graph specialization of `GraphTspInstance`). -/
@[ext]
structure TspInstance (V : Type*) where
  /-- Distance / edge weight between two cities. -/
  dist : V → V → ℝ≥0
  /-- Symmetry of distances. -/
  symm : ∀ u v, dist u v = dist v u

/-- Embed a complete-graph `TspInstance` as a `GraphTspInstance` on `⊤ : SimpleGraph V`. -/
def TspInstance.toGraphTsp {V : Type*} (inst : TspInstance V) : GraphTspInstance V where
  graph := ⊤
  weight := inst.dist
  weight_symm := inst.symm

/-- Weight of a cyclic Hamiltonian tour `φ : Fin n ≃ V`. -/
def tspTourWeight {V : Type*} {n : ℕ} (inst : TspInstance V) (φ : Fin n ≃ V) : ℝ≥0 :=
  graphTspTourWeight inst.toGraphTsp φ

/-- Optimal symmetric TSP tour length over all cyclic orderings `φ : Fin n ≃ V`. -/
noncomputable def tspOpt {V : Type*} (n : ℕ) (inst : TspInstance V) : ℝ≥0 :=
  ⨅ φ : Fin n ≃ V, tspTourWeight inst φ

/-- Edge edit cost model encoding a symmetric TSP instance as a GED instance between `cycleGraph n`
and the complete graph `⊤ : SimpleGraph V` (`main.tex:679-683`). -/
noncomputable def tspToGedEdgeCost {V : Type*} {n : ℕ} (inst : TspInstance V) :
    EdgeEditCost (cycleGraph n) (⊤ : SimpleGraph V) where
  sub _ e' := Sym2.lift ⟨inst.dist, inst.symm⟩ e'
  del _ := 0
  ins _ := 0

/-- For `n ≥ 3`, the induced edit cost of any bijection `φ : Fin n ≃ V` under the TSP-to-GED
reduction equals the tour weight `tspTourWeight inst φ`. -/
theorem inducedEditCost_tspToGed {V : Type*} {n : ℕ} (hn : 3 ≤ n) (inst : TspInstance V)
    (φ : Fin n ≃ V) :
    inducedEditCost (G := cycleGraph n) (H := (⊤ : SimpleGraph V))
      (fun _ _ ↦ 0) (tspToGedEdgeCost inst) φ = tspTourWeight inst φ := by
  classical
  have _ : NeZero n := ⟨by omega⟩
  rw [inducedEditCost_eq_add, nodeEditCost_eq_sum, edgeEditCost_eq_sum]
  simp only [Finset.sum_const_zero, zero_add]
  have hedge_eval : ∀ e ∈ potEdges (Fin n),
      (tspToGedEdgeCost inst).eval e (Sym2.map φ e) =
        if e ∈ (cycleGraph n).edgeFinset then Sym2.lift ⟨inst.dist, inst.symm⟩ (Sym2.map φ e)
        else 0 := by
    intro e he
    have he_top : Sym2.map φ e ∈ (⊤ : SimpleGraph V).edgeSet := by
      rw [mem_potEdges_iff] at he
      refine Sym2.ind (fun a b hnd ↦ ?_) e he
      change φ a ≠ φ b
      exact φ.injective.ne (by simpa using hnd)
    by_cases hmem : e ∈ (cycleGraph n).edgeSet
    · have hmem' : e ∈ (cycleGraph n).edgeFinset := SimpleGraph.mem_edgeFinset.mpr hmem
      simp only [hmem', ↓reduceIte]
      exact (tspToGedEdgeCost inst).eval_of_mem_of_mem hmem he_top
    · have hmem' : e ∉ (cycleGraph n).edgeFinset := by
        rwa [SimpleGraph.mem_edgeFinset]
      simp only [hmem', ↓reduceIte]
      rw [(tspToGedEdgeCost inst).eval_of_notMem_of_mem hmem he_top]
      rfl
  rw [Finset.sum_congr rfl hedge_eval, ← Finset.sum_filter, filter_potEdges_cycleGraph hn]
  rw [Finset.sum_image (fun a _ b _ h ↦ cycleEdgeMap_injective hn h)]
  rfl

/-- **TSP-to-GED Exact Equivalence (`main.tex:679-683`)**: for `n ≥ 3`, `GED(C_n, K_n)` under the
TSP edge-cost reduction equals `tspOpt n inst` (and hence `srGed` computes `tspOpt n inst`
exactly). -/
theorem ged_tspToGed_eq_tspOpt {V : Type*} {n : ℕ} (hn : 3 ≤ n)
    (inst : TspInstance V) :
    ged (cycleGraph n) (⊤ : SimpleGraph V) (fun _ _ ↦ 0) (tspToGedEdgeCost inst) =
      tspOpt n inst := by
  rw [ged_eq_iInf, tspOpt]
  exact iInf_congr (inducedEditCost_tspToGed hn inst)

/-- Every cycle graph `cycleGraph n` is `(2/3, fun _ ↦ 2)`-balanced-separable. -/
theorem cycleGraph_isAlphaBalancedSeparable (n : ℕ) :
    IsAlphaBalancedSeparable (cycleGraph n) (2 / 3) (fun _ ↦ 2) := by
  classical
  refine isAlphaBalancedSeparable_of_forall fun X ↦ ?_
  let k : ℕ := X.ncard
  have hk_card : Nat.card X = k := Nat.card_coe_set_eq X
  by_cases hk2 : k ≤ 2
  · refine ⟨Set.univ, isAlphaSeparator_of_partition (V₁ := ∅) (V₂ := ∅)
      ⟨Set.disjoint_empty _, by simp, fun _ _ h _ ↦ h.elim⟩ (by simp) (by simp), ?_⟩
    rw [Set.ncard_univ, hk_card]; exact hk2
  · have hk3 : 3 ≤ k := by omega
    have hn3 : 3 ≤ n := by
      have hle : k ≤ n := by
        simpa [k, Set.ncard_univ, Nat.card_fin] using
          Set.ncard_le_ncard (Set.subset_univ X) (Set.toFinite _)
      omega
    have hX_fin : X.toFinset.card = k := (Set.ncard_eq_toFinset_card' X).symm
    let e : Fin k ≃o X.toFinset := X.toFinset.orderIsoOfFin hX_fin
    let emb : Fin k → X := fun j ↦ ⟨(e j).1, Set.mem_toFinset.mp (e j).2⟩
    have hemb_inj : Function.Injective emb := fun a b h ↦
      e.injective (Subtype.ext (congrArg (fun x : X ↦ x.1) h))
    have hemb_mono : StrictMono (fun j : Fin k ↦ (emb j).1) := fun a b hab ↦ e.strictMono hab
    have hemb_surj : Function.Surjective emb := fun ⟨v, hv⟩ ↦
      ⟨e.symm ⟨v, Set.mem_toFinset.mpr hv⟩,
        Subtype.ext (congrArg (fun t : X.toFinset ↦ t.1)
          (e.apply_symm_apply ⟨v, Set.mem_toFinset.mpr hv⟩))⟩
    let j₀ : Fin k := ⟨0, by omega⟩
    let j₁ : Fin k := ⟨k / 2, by omega⟩
    let S : Set X := {emb j₀, emb j₁}
    let V₁ : Set X := emb '' {j : Fin k | 0 < j.1 ∧ j.1 < k / 2}
    let V₂ : Set X := emb '' {j : Fin k | k / 2 < j.1}
    have hScard : S.ncard ≤ 2 := by
      refine (Set.ncard_insert_le _ _).trans ?_
      rw [Set.ncard_singleton]
    have hV1_card : (V₁.ncard : ℝ) ≤ (2 / 3 : ℝ) * (Nat.card X : ℝ) := by
      rw [Set.ncard_image_of_injective _ hemb_inj, hk_card]
      have hsub : ({j : Fin k | 0 < j.1 ∧ j.1 < k / 2} : Set (Fin k)) ⊆
          (Finset.univ.filter (fun j : Fin k ↦ j.1 < k / 2) : Set (Fin k)) := by
        intro j hj; simp [hj.2]
      have hle : ({j : Fin k | 0 < j.1 ∧ j.1 < k / 2} : Set (Fin k)).ncard ≤ k / 2 := by
        refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ?_
        rw [Set.ncard_coe_finset]
        have himg : Finset.univ.filter (fun j : Fin k ↦ j.1 < k / 2) ⊆
            (Finset.range (k / 2)).attach.image
              (fun r ↦ ⟨r.1, by have := Finset.mem_range.mp r.2; omega⟩) := by
          intro j hj
          rw [Finset.mem_image]
          exact ⟨⟨j.1, Finset.mem_range.mpr (Finset.mem_filter.mp hj).2⟩,
            Finset.mem_attach _ _, rfl⟩
        exact (Finset.card_le_card himg).trans ((Finset.card_image_le).trans (by simp))
      have hler :
          (({j : Fin k | 0 < j.1 ∧ j.1 < k / 2} : Set (Fin k)).ncard : ℝ) ≤ (k / 2 : ℕ) := by
        exact_mod_cast hle
      have hhalf : ((k / 2 : ℕ) : ℝ) * 2 ≤ (k : ℝ) := by exact_mod_cast Nat.div_mul_le_self k 2
      linarith
    have hV2_card : (V₂.ncard : ℝ) ≤ (2 / 3 : ℝ) * (Nat.card X : ℝ) := by
      rw [Set.ncard_image_of_injective _ hemb_inj, hk_card]
      have hle : ({j : Fin k | k / 2 < j.1} : Set (Fin k)).ncard ≤ k - (k / 2 + 1) := by
        have hcompl : ({j : Fin k | k / 2 < j.1} : Set (Fin k))ᶜ =
            {j : Fin k | j.1 ≤ k / 2} := by ext j; simp
        have hadd := Set.ncard_add_ncard_compl ({j : Fin k | k / 2 < j.1} : Set (Fin k))
        rw [Nat.card_fin, hcompl] at hadd
        have hge : k / 2 + 1 ≤ ({j : Fin k | j.1 ≤ k / 2} : Set (Fin k)).ncard := by
          let f : Fin (k / 2 + 1) → Fin k := fun r ↦ ⟨r.1, by omega⟩
          have hf_inj : Function.Injective f := fun a b h ↦
            Fin.ext (congrArg (fun x : Fin k ↦ x.1) h)
          have hsub : Set.range f ⊆ {j : Fin k | j.1 ≤ k / 2} := by
            rintro _ ⟨r, rfl⟩; exact Nat.lt_succ_iff.mp r.2
          have := Set.ncard_le_ncard hsub (Set.toFinite _)
          rwa [Set.ncard_range_of_injective hf_inj, Nat.card_fin] at this
        omega
      have hler :
          (({j : Fin k | k / 2 < j.1} : Set (Fin k)).ncard : ℝ) ≤
            ((k - (k / 2 + 1) : ℕ) : ℝ) := by
        exact_mod_cast hle
      have hnat : 3 * (k - (k / 2 + 1)) ≤ 2 * k := by omega
      have hr : (3 : ℝ) * ((k - (k / 2 + 1) : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hnat
      linarith
    refine ⟨S, isAlphaSeparator_of_partition (V₁ := V₁) (V₂ := V₂) ⟨?_, ?_, ?_⟩ hV1_card hV2_card,
      hScard⟩
    · rw [Set.disjoint_left]
      rintro _ ⟨i, hi, rfl⟩ ⟨j, hj, hEq⟩
      have hij : i = j := hemb_inj hEq.symm
      subst hij
      change 0 < i.1 ∧ i.1 < k / 2 at hi
      change k / 2 < i.1 at hj
      omega
    · ext x
      obtain ⟨j, rfl⟩ := hemb_surj x
      simp only [Set.mem_union, Set.mem_compl_iff, S, V₁, V₂, Set.mem_insert_iff,
        Set.mem_singleton_iff, Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro (⟨i, hi, hEq⟩ | ⟨i, hi, hEq⟩)
        · have hij := hemb_inj hEq; subst hij
          rintro (h0 | h1)
          · have := congrArg Fin.val (hemb_inj h0); dsimp [j₀] at this; omega
          · have := congrArg Fin.val (hemb_inj h1); dsimp [j₁] at this; omega
        · have hij := hemb_inj hEq; subst hij
          rintro (h0 | h1)
          · have := congrArg Fin.val (hemb_inj h0); dsimp [j₀] at this; omega
          · have := congrArg Fin.val (hemb_inj h1); dsimp [j₁] at this; omega
      · intro hnotS
        push Not at hnotS
        have hj0 : j.1 ≠ 0 := fun h ↦ hnotS.1 (congrArg emb (Fin.ext h))
        have hj1 : j.1 ≠ k / 2 := fun h ↦ hnotS.2 (congrArg emb (Fin.ext h))
        rcases lt_or_gt_of_ne hj1 with hlt | hgt
        · exact Or.inl ⟨j, ⟨by omega, hlt⟩, rfl⟩
        · exact Or.inr ⟨j, hgt, rfl⟩
    · rintro _ _ ⟨i, hi, rfl⟩ ⟨j, hj, rfl⟩ hadj
      change (cycleGraph n).Adj (emb i).1 (emb j).1 at hadj
      have hj₀i : j₀ < i := hi.1
      have hij₁ : i < j₁ := hi.2
      have hj₁j : j₁ < j := hj
      have h0i : (emb j₀).1 < (emb i).1 := hemb_mono hj₀i
      have hi1 : (emb i).1 < (emb j₁).1 := hemb_mono hij₁
      have h1j : (emb j₁).1 < (emb j).1 := hemb_mono hj₁j
      have hgap : (emb i).1.1 + 2 ≤ (emb j).1.1 := by
        change (emb i).1.1 < (emb j₁).1.1 at hi1
        change (emb j₁).1.1 < (emb j).1.1 at h1j
        omega
      have hi_pos : 1 ≤ (emb i).1.1 := by
        change (emb j₀).1.1 < (emb i).1.1 at h0i; omega
      have _ : NeZero n := ⟨by omega⟩
      have hadd1 : ∀ x : Fin n, (x + 1).1 = (x.1 + 1) % n := fun x ↦ by
        have h1n : (1 : Fin n).1 = 1 := by change 1 % n = 1; exact Nat.mod_eq_of_lt (by omega)
        rw [Fin.val_add, h1n]
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with h1 | h2
      · have hval : (emb j).1.1 = ((emb i).1.1 + 1) % n := by
          rw [← hadd1 (emb i).1]; exact congrArg Fin.val h1
        have hlt : (emb i).1.1 + 1 < n := by have := (emb j).1.2; omega
        rw [Nat.mod_eq_of_lt hlt] at hval; omega
      · have hval : (emb i).1.1 = ((emb j).1.1 + 1) % n := by
          rw [← hadd1 (emb j).1]; exact congrArg Fin.val h2
        by_cases hjlt : (emb j).1.1 + 1 < n
        · rw [Nat.mod_eq_of_lt hjlt] at hval; omega
        · have hjeq : (emb j).1.1 + 1 = n := by have := (emb j).1.2; omega
          rw [hjeq, Nat.mod_self] at hval; omega

/-- **Theorem — Exponential-Time / Polynomial-Space Arbitrary-Graph TSP (`main.tex:156, 681-683`)**:
for every `ε > 0`, `SR-GED` solves TSP on arbitrary symmetric weighted graphs `(G, w)` of size
`n ≥ 3` (deciding Hamiltonicity via `< graphTspPenalty inst` and computing `graphTspOpt` exactly
whenever feasible) in `O*((4 + ε)^n)` time and polynomial space. -/
theorem graphTsp_expTime_polySpace {ε : ℝ} {threshold : ℕ}
    (params : SrGedCostParams) (hε : 0 < ε) :
    ∃ (α : ℝ) (s' : ℕ → ℕ),
      1 / 2 < α ∧ α < 1 ∧ Monotone s' ∧
      (∀ (n : ℕ), 3 ≤ n → ∀ (inst : GraphTspInstance (Fin n)),
        (srGedFin (balancedSeparatorStrategy α s' threshold) n
            (cycleGraph n) inst.graph (fun _ _ ↦ 0) (graphTspToGedEdgeCost inst) <
            graphTspPenalty inst ↔
          ∃ φ : Fin n ≃ Fin n, IsHamiltonianTour inst.graph φ) ∧
        ((∃ φ : Fin n ≃ Fin n, IsHamiltonianTour inst.graph φ) →
          (srGedFin (balancedSeparatorStrategy α s' threshold) n
            (cycleGraph n) inst.graph (fun _ _ ↦ 0) (graphTspToGedEdgeCost inst) : WithTop ℝ≥0) =
            graphTspOpt n inst)) ∧
      (∀ (H : ∀ n : ℕ, SimpleGraph (Fin n)),
        IsBigOStar
          (fun n ↦ (srGedTime (balancedSeparatorStrategy α s' threshold) params s' n
            (cycleGraph n) (H n) : ℝ))
          (fun n ↦ (4 + ε) ^ n) ∧
        IsPolyBounded
          (fun n ↦ (srGedSpace (balancedSeparatorStrategy α s' threshold) params n
            (cycleGraph n) (H n) : ℝ))) := by
  have h2O : (fun _ : ℕ ↦ ((2 : ℕ) : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 - (1 / 2 : ℝ))) := by
    refine IsBigO.of_bound 2 ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 - (1 / 2 : ℝ)) := Real.one_le_rpow hn1 (by norm_num)
    linarith
  obtain ⟨α, s', hlo, hhi, hs', -, hres⟩ :=
    srGedTime_expTime_of_sublinear (threshold := threshold) params hε
      (by norm_num : (0 : ℝ) < 2 / 3) (by norm_num : (2 / 3 : ℝ) < 1)
      (by norm_num : (0 : ℝ) < 1 / 2) h2O
  refine ⟨α, s', hlo, hhi, hs', fun n hn inst ↦ ?_, fun H ↦ ?_⟩
  · rw [srGedFin_eq_ged]
    exact ⟨ged_graphTspToGed_lt_penalty_iff hn (Fintype.card_fin n) inst,
      ged_graphTspToGed_eq_opt hn (Fintype.card_fin n) inst⟩
  · exact hres (fun n ↦ cycleGraph n) H (fun n ↦ cycleGraph_isAlphaBalancedSeparable n)

/-- **Theorem — Exponential-Time / Polynomial-Space TSP (`main.tex:681-683`)**: for every `ε > 0`,
`SR-GED` solves arbitrary symmetric TSP instances (computing `tspOpt` exactly for `n ≥ 3` via
`cycleGraph n` and `⊤`) in `O*((4 + ε)^n)` time and polynomial space. -/
theorem tsp_expTime_polySpace {ε : ℝ} {threshold : ℕ}
    (params : SrGedCostParams) (hε : 0 < ε) :
    ∃ (α : ℝ) (s' : ℕ → ℕ),
      1 / 2 < α ∧ α < 1 ∧ Monotone s' ∧
      (∀ (n : ℕ), 3 ≤ n → ∀ (inst : TspInstance (Fin n)),
        srGedFin (balancedSeparatorStrategy α s' threshold) n
          (cycleGraph n) (⊤ : SimpleGraph (Fin n)) (fun _ _ ↦ 0) (tspToGedEdgeCost inst) =
          tspOpt n inst) ∧
      IsBigOStar
        (fun n ↦ (srGedTime (balancedSeparatorStrategy α s' threshold) params s' n
          (cycleGraph n) (⊤ : SimpleGraph (Fin n)) : ℝ))
        (fun n ↦ (4 + ε) ^ n) ∧
      IsPolyBounded
        (fun n ↦ (srGedSpace (balancedSeparatorStrategy α s' threshold) params n
          (cycleGraph n) (⊤ : SimpleGraph (Fin n)) : ℝ)) := by
  have h2O : (fun _ : ℕ ↦ ((2 : ℕ) : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 - (1 / 2 : ℝ))) := by
    refine IsBigO.of_bound 2 ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 - (1 / 2 : ℝ)) := Real.one_le_rpow hn1 (by norm_num)
    linarith
  obtain ⟨α, s', hlo, hhi, hs', -, hres⟩ :=
    srGedTime_expTime_of_sublinear (threshold := threshold) params hε
      (by norm_num : (0 : ℝ) < 2 / 3) (by norm_num : (2 / 3 : ℝ) < 1)
      (by norm_num : (0 : ℝ) < 1 / 2) h2O
  have hrun := hres (fun n ↦ cycleGraph n) (fun n ↦ (⊤ : SimpleGraph (Fin n)))
    (fun n ↦ cycleGraph_isAlphaBalancedSeparable n)
  refine ⟨α, s', hlo, hhi, hs', fun n hn inst ↦ ?_, hrun.1, hrun.2⟩
  rw [srGedFin_eq_ged, ged_tspToGed_eq_tspOpt hn inst]

end TSP

/-! ### 4. Quadratic Assignment Problem (`main.tex:690-692, 726-763`) -/

section QAP

/-- A Koopmans–Beckmann Quadratic Assignment Problem (QAP) instance with symmetric distances on
finite facility/location set `V` (`main.tex:731-736`). -/
@[ext]
structure QapInstance (V : Type*) where
  /-- Linear placement cost `b_{i,k}` of assigning facility `i` to location `k`. -/
  cost : V → V → ℝ≥0
  /-- Flow `f_{i,j}` between facilities `i` and `j`. -/
  flow : V → V → ℝ≥0
  /-- Distance `d_{k,l}` between locations `k` and `l`. -/
  dist : V → V → ℝ≥0
  /-- Symmetry of the distance matrix (`main.tex:739`). -/
  dist_symm : ∀ k l, dist k l = dist l k

/-- Objective value `∑_i b_{i, φ(i)} + ∑_i ∑_j f_{i,j} d_{φ(i), φ(j)}` of a permutation
`φ : V ≃ V` (`main.tex:735`). -/
def qapObjective {V : Type*} [Fintype V] (q : QapInstance V) (φ : V ≃ V) : ℝ≥0 :=
  ∑ i : V, q.cost i (φ i) + ∑ i : V, ∑ j : V, q.flow i j * q.dist (φ i) (φ j)

/-- Optimal Koopmans–Beckmann QAP value over all bijections `φ : V ≃ V` (`main.tex:735`). -/
noncomputable def qapOpt {V : Type*} [Fintype V] (q : QapInstance V) : ℝ≥0 :=
  ⨅ φ : V ≃ V, qapObjective q φ

/-- Interaction network of nonzero flows `G_flow(q)`: two distinct facilities `i ≠ j` are adjacent
iff `f_{i,j} ≠ 0 ∨ f_{j,i} ≠ 0` (`main.tex:691, 762`). -/
def qapFlowGraph {V : Type*} (q : QapInstance V) : SimpleGraph V where
  Adj i j := i ≠ j ∧ (q.flow i j ≠ 0 ∨ q.flow j i ≠ 0)
  symm := ⟨fun _ _ ⟨hne, hor⟩ ↦ ⟨hne.symm, hor.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Adapted node edit cost `b_{i,k} + f_{i,i} * d_{k,k}` absorbing diagonal self-flow terms into
node costs. -/
def qapNodeCost {V : Type*} (q : QapInstance V) (i k : V) : ℝ≥0 :=
  q.cost i k + q.flow i i * q.dist k k

/-- Edge edit cost model encoding a symmetric QAP instance on a facility graph `G` against the
complete location graph `⊤ : SimpleGraph V` (`main.tex:747-763`). -/
noncomputable def qapEdgeCost {V : Type*} (G : SimpleGraph V) (q : QapInstance V) :
    EdgeEditCost G (⊤ : SimpleGraph V) where
  sub e e' :=
    Sym2.lift ⟨fun i j ↦ q.flow i j + q.flow j i, fun _ _ ↦ add_comm _ _⟩ e *
      Sym2.lift ⟨q.dist, q.dist_symm⟩ e'
  del _ := 0
  ins _ := 0

/-- Semantic characterization of adjacency in `qapFlowGraph`. -/
theorem qapFlowGraph_adj {V : Type*} (q : QapInstance V) (i j : V) :
    (qapFlowGraph q).Adj i j ↔ i ≠ j ∧ (q.flow i j ≠ 0 ∨ q.flow j i ≠ 0) := by
  exact (Iff.rfl : (i ≠ j ∧ (q.flow i j ≠ 0 ∨ q.flow j i ≠ 0)) ↔ _)

/-- Semantic formula for `qapNodeCost`. -/
theorem qapNodeCost_eq {V : Type*} (q : QapInstance V) (i k : V) :
    qapNodeCost q i k = q.cost i k + q.flow i i * q.dist k k := by rfl

/-- Semantic formula for `(qapEdgeCost G q).sub` on unordered pairs. -/
theorem qapEdgeCost_sub {V : Type*} (G : SimpleGraph V) (q : QapInstance V) (i j k l : V) :
    (qapEdgeCost G q).sub s(i, j) s(k, l) = (q.flow i j + q.flow j i) * q.dist k l := by rfl

/-- Semantic formula for `(qapEdgeCost G q).del`. -/
theorem qapEdgeCost_del {V : Type*} (G : SimpleGraph V) (q : QapInstance V) (e : Sym2 V) :
    (qapEdgeCost G q).del e = 0 := by rfl

/-- Semantic formula for `(qapEdgeCost G q).ins`. -/
theorem qapEdgeCost_ins {V : Type*} (G : SimpleGraph V) (q : QapInstance V) (f : Sym2 V) :
    (qapEdgeCost G q).ins f = 0 := by rfl

/-- Off-diagonal double-sum identity: summing `g i j + g j i` over unordered pairs `e ∈ potEdges V`
equals summing `g i j` over all ordered pairs `i ≠ j`. -/
private lemma sum_potEdges_add_eq_offDiag {V : Type*} [Fintype V] [DecidableEq V]
    (g : V → V → ℝ≥0) :
    ∑ e ∈ potEdges V, Sym2.lift ⟨fun i j ↦ g i j + g j i, fun _ _ ↦ add_comm _ _⟩ e =
      ∑ i : V, ∑ j ∈ Finset.univ.erase i, g i j := by
  classical
  have hmaps : ∀ p ∈ (Finset.univ : Finset V).offDiag, s(p.1, p.2) ∈ potEdges V := by
    intro p hp
    rw [Finset.mem_offDiag] at hp
    rw [mem_potEdges_iff]
    simpa using hp.2.2
  have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset V).offDiag)
    (t := potEdges V) (g := fun p : V × V ↦ s(p.1, p.2)) (f := fun p : V × V ↦ g p.1 p.2) hmaps
  have hterm : ∀ e ∈ potEdges V,
      ∑ p ∈ (Finset.univ : Finset V).offDiag.filter (fun p ↦ s(p.1, p.2) = e), g p.1 p.2 =
        Sym2.lift ⟨fun i j ↦ g i j + g j i, fun _ _ ↦ add_comm _ _⟩ e := by
    intro e he
    rw [mem_potEdges_iff] at he
    refine Sym2.ind (fun a b hab ↦ ?_) e he
    have hab' : a ≠ b := by simpa using hab
    have hfilt : (Finset.univ : Finset V).offDiag.filter (fun p ↦ s(p.1, p.2) = s(a, b)) =
        {(a, b), (b, a)} := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
      constructor
      · rintro ⟨_, h⟩; exact h
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨hab', Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨hab'.symm, Or.inr ⟨rfl, rfl⟩⟩
    rw [hfilt, Finset.sum_pair (by intro h; injection h with h1 _; exact hab' h1)]
    rfl
  have hoff : ∑ p ∈ (Finset.univ : Finset V).offDiag, g p.1 p.2 =
      ∑ i : V, ∑ j ∈ Finset.univ.erase i, g i j := by
    have hoff_eq : (Finset.univ : Finset V).offDiag =
        Finset.univ.biUnion (fun i : V ↦ (Finset.univ.erase i).image (Prod.mk i)) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_offDiag, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_image, Finset.mem_erase, Prod.mk.injEq]
      constructor
      · intro hab; exact ⟨a, b, ⟨hab.symm, trivial⟩, rfl, rfl⟩
      · rintro ⟨_, _, ⟨hba, _⟩, rfl, rfl⟩; exact hba.symm
    rw [hoff_eq, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl (fun i _ ↦ ?_)
      rw [Finset.sum_image (fun a _ b _ h ↦ by injection h)]
    · intro i _ j _ hij
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p h1 h2
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, hEq⟩
      injection hEq with hji _
      exact hij hji.symm
  rw [← Finset.sum_congr rfl hterm, hfib, hoff]

/-- Shared exactness lemma: for ANY facility graph `G` containing `qapFlowGraph q`, the induced
edit cost of every permutation `φ : V ≃ V` equals `qapObjective q φ`. -/
theorem inducedEditCost_qap_of_flowGraph_le {V : Type*} [Fintype V] (q : QapInstance V)
    {G : SimpleGraph V} (hG : qapFlowGraph q ≤ G) (φ : V ≃ V) :
    inducedEditCost (G := G) (H := (⊤ : SimpleGraph V))
      (qapNodeCost q) (qapEdgeCost G q) φ = qapObjective q φ := by
  classical
  rw [inducedEditCost_eq_add, nodeEditCost_eq_sum, edgeEditCost_eq_sum]
  have hedge : ∀ e ∈ potEdges V,
      (qapEdgeCost G q).eval e (Sym2.map φ e) =
        Sym2.lift ⟨fun i j ↦ q.flow i j * q.dist (φ i) (φ j) + q.flow j i * q.dist (φ j) (φ i),
          fun _ _ ↦ add_comm _ _⟩ e := by
    intro e he
    rw [mem_potEdges_iff] at he
    refine Sym2.ind (fun a b hab ↦ ?_) e he
    have hab' : a ≠ b := by simpa using hab
    have htop : s(φ a, φ b) ∈ (⊤ : SimpleGraph V).edgeSet := φ.injective.ne hab'
    change (qapEdgeCost G q).eval s(a, b) s(φ a, φ b) = _
    by_cases hmem : s(a, b) ∈ G.edgeSet
    · rw [(qapEdgeCost G q).eval_of_mem_of_mem hmem htop]
      change (q.flow a b + q.flow b a) * q.dist (φ a) (φ b) =
        q.flow a b * q.dist (φ a) (φ b) + q.flow b a * q.dist (φ b) (φ a)
      rw [q.dist_symm (φ b) (φ a), add_mul]
    · rw [(qapEdgeCost G q).eval_of_notMem_of_mem hmem htop]
      have hnot_flow : ¬ (qapFlowGraph q).Adj a b := fun h ↦ hmem (hG h)
      have h0a : q.flow a b = 0 := by
        by_contra hnz; exact hnot_flow ⟨hab', Or.inl hnz⟩
      have h0b : q.flow b a = 0 := by
        by_contra hnz; exact hnot_flow ⟨hab', Or.inr hnz⟩
      change (0 : ℝ≥0) = q.flow a b * q.dist (φ a) (φ b) + q.flow b a * q.dist (φ b) (φ a)
      simp [h0a, h0b]
  rw [Finset.sum_congr rfl hedge, sum_potEdges_add_eq_offDiag]
  dsimp only [qapNodeCost, qapObjective]
  rw [Finset.sum_add_distrib, add_assoc]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  exact (Finset.add_sum_erase Finset.univ (fun j ↦ q.flow i j * q.dist (φ i) (φ j))
    (Finset.mem_univ i))

/-- **Theorem — Complete-Graph QAP-to-GED Reduction (`main.tex:738-740`)**: any symmetric QAP
instance on `V` reduces exactly to `GED(⊤, ⊤)` on the same vertex set. -/
theorem ged_qapToCompleteGed_eq_qapOpt {V : Type*} [Fintype V] (q : QapInstance V) :
    ged (⊤ : SimpleGraph V) (⊤ : SimpleGraph V) (qapNodeCost q) (qapEdgeCost ⊤ q) = qapOpt q := by
  rw [ged_eq_iInf, qapOpt]
  exact iInf_congr (inducedEditCost_qap_of_flowGraph_le q le_top)

/-- **Sparse Flow-Graph QAP-to-GED Reduction (`main.tex:760-763`)**: any symmetric QAP instance on
`V` reduces exactly to `GED(qapFlowGraph q, ⊤)` on the nonzero-flow interaction graph. -/
theorem ged_qapToSparseGed_eq_qapOpt {V : Type*} [Fintype V] (q : QapInstance V) :
    ged (qapFlowGraph q) (⊤ : SimpleGraph V) (qapNodeCost q) (qapEdgeCost (qapFlowGraph q) q) =
      qapOpt q := by
  rw [ged_eq_iInf, qapOpt]
  exact iInf_congr (inducedEditCost_qap_of_flowGraph_le q le_rfl)

/-- **Theorem — Exponential-Time / Polynomial-Space QAP (`main.tex:690-692, 756-758`)**: for any
`ε > 0`, `α ∈ [1/2, 1)`, `δ > 0`, and `s(n) = O(n^(1 - δ))`, `SR-GED` computes `qapOpt` exactly
in `O*((4 + ε)^n)` time and polynomial space on every family of symmetric QAP instances whose
nonzero-flow interaction graphs are `(α, s)`-balanced-separable. -/
theorem qap_expTime_polySpace {ε α₀ δ : ℝ} {s : ℕ → ℕ} {threshold : ℕ}
    (params : SrGedCostParams) (hε : 0 < ε) (hα₀_lo : 1 / 2 ≤ α₀) (hα₀_hi : α₀ < 1)
    (hδ : 0 < δ) (hs : (fun n : ℕ ↦ (s n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 - δ))) :
    ∃ (α : ℝ) (s' : ℕ → ℕ),
      1 / 2 < α ∧ α < 1 ∧ Monotone s' ∧
      (∀ (n : ℕ) (q : QapInstance (Fin n)),
        srGedFin (balancedSeparatorStrategy α s' threshold) n
          (qapFlowGraph q) (⊤ : SimpleGraph (Fin n))
          (qapNodeCost q) (qapEdgeCost (qapFlowGraph q) q) = qapOpt q) ∧
      (∀ (q : ∀ n : ℕ, QapInstance (Fin n)),
        (∀ n, IsAlphaBalancedSeparable (qapFlowGraph (q n)) α₀ s) →
        IsBigOStar
          (fun n ↦ (srGedTime (balancedSeparatorStrategy α s' threshold) params s' n
            (qapFlowGraph (q n)) (⊤ : SimpleGraph (Fin n)) : ℝ))
          (fun n ↦ (4 + ε) ^ n) ∧
        IsPolyBounded
          (fun n ↦ (srGedSpace (balancedSeparatorStrategy α s' threshold) params n
            (qapFlowGraph (q n)) (⊤ : SimpleGraph (Fin n)) : ℝ))) := by
  obtain ⟨α, s', hlo, hhi, hs', -, hres⟩ :=
    srGedTime_expTime_of_sublinear (threshold := threshold) params hε
      (by linarith : (0 : ℝ) < α₀) hα₀_hi hδ hs
  refine ⟨α, s', hlo, hhi, hs', fun n q ↦ ?_, fun q hq ↦
    hres (fun n ↦ qapFlowGraph (q n)) (fun n ↦ (⊤ : SimpleGraph (Fin n))) hq⟩
  rw [srGedFin_eq_ged, ged_qapToSparseGed_eq_qapOpt q]

end QAP

/-! ### 5. Non-Degenerate Joint Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete `3`-city symmetric TSP instance with distinct edge weights `1, 2, 3`. -/
private def tspTriangleInstance : TspInstance (Fin 3) where
  dist i j :=
    if i = j then 0
    else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1
    else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 2
    else 3
  symm := fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl

/-- Non-degenerate TSP witness: there exists a `3`-city symmetric TSP instance with distinct edge
weights `1, 2, 3` where `GED(C_3, K_3) = tspOpt = 6`. -/
theorem tsp_triangle_witness :
    ∃ inst : TspInstance (Fin 3),
      inst.dist 0 1 = 1 ∧ inst.dist 1 2 = 2 ∧ inst.dist 2 0 = 3 ∧
      ged (cycleGraph 3) (⊤ : SimpleGraph (Fin 3)) (fun _ _ ↦ 0) (tspToGedEdgeCost inst) = 6 ∧
      tspOpt 3 inst = 6 := by
  refine ⟨tspTriangleInstance, by norm_num [tspTriangleInstance],
    by norm_num [tspTriangleInstance], by norm_num [tspTriangleInstance], ?_⟩
  have heq : ged (cycleGraph 3) (⊤ : SimpleGraph (Fin 3)) (fun _ _ ↦ 0)
      (tspToGedEdgeCost tspTriangleInstance) = tspOpt 3 tspTriangleInstance :=
    ged_tspToGed_eq_tspOpt (by decide) tspTriangleInstance
  have hopt : tspOpt 3 tspTriangleInstance = 6 := by
    rw [tspOpt]
    refine le_antisymm ?_ ?_
    · refine (ciInf_le (OrderBot.bddBelow _) (Equiv.refl (Fin 3))).trans ?_
      change tspTourWeight tspTriangleInstance (Equiv.refl (Fin 3)) ≤ 6
      simp only [tspTourWeight, graphTspTourWeight, TspInstance.toGraphTsp,
        Equiv.refl_apply, Fin.sum_univ_three]
      norm_num [tspTriangleInstance]
    · refine le_ciInf fun φ ↦ ?_
      change 6 ≤ tspTourWeight tspTriangleInstance φ
      simp only [tspTourWeight, graphTspTourWeight, TspInstance.toGraphTsp, Fin.sum_univ_three]
      change 6 ≤ tspTriangleInstance.dist (φ 0) (φ 1) +
        tspTriangleInstance.dist (φ 1) (φ 2) + tspTriangleInstance.dist (φ 2) (φ 0)
      have h01 : φ 0 ≠ φ 1 := φ.injective.ne (by decide)
      have h12 : φ 1 ≠ φ 2 := φ.injective.ne (by decide)
      have h20 : φ 2 ≠ φ 0 := φ.injective.ne (by decide)
      generalize h0 : φ 0 = a at h01 h20
      generalize h1 : φ 1 = b at h01 h12
      generalize h2 : φ 2 = c at h12 h20
      fin_cases a <;> fin_cases b <;> fin_cases c <;>
        first | exact (h01 rfl).elim | exact (h12 rfl).elim | exact (h20 rfl).elim
              | norm_num [tspTriangleInstance]
  exact ⟨heq.trans hopt, hopt⟩

/-- Concrete `3`-facility symmetric QAP instance whose nonzero-flow network is a `2`-edge path. -/
private def qapPath3Instance : QapInstance (Fin 3) where
  cost i k := if i = k then 0 else 1
  flow i j := if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) then 1 else 0
  dist k l := if k = l then 0 else if (k = 0 ∧ l = 1) ∨ (k = 1 ∧ l = 0) then 2 else 3
  dist_symm := fun k l ↦ by fin_cases k <;> fin_cases l <;> rfl

/-- Non-degenerate QAP witness: there exists a `3`-facility path-flow symmetric QAP instance where
`GED(G_flow, K_3) = qapOpt = 5`. -/
theorem qap_path3_witness :
    ∃ q : QapInstance (Fin 3),
      q.flow 0 1 = 1 ∧ q.flow 1 2 = 1 ∧
      ged (qapFlowGraph q) (⊤ : SimpleGraph (Fin 3))
        (qapNodeCost q) (qapEdgeCost (qapFlowGraph q) q) = 5 ∧
      qapOpt q = 5 := by
  refine ⟨qapPath3Instance, by norm_num [qapPath3Instance],
    by norm_num [qapPath3Instance], ?_⟩
  have heq := ged_qapToSparseGed_eq_qapOpt qapPath3Instance
  have hopt : qapOpt qapPath3Instance = 5 := by
    rw [qapOpt]
    refine le_antisymm ?_ ?_
    · refine (ciInf_le (OrderBot.bddBelow _) (Equiv.refl (Fin 3))).trans ?_
      change qapObjective qapPath3Instance (Equiv.refl (Fin 3)) ≤ 5
      simp only [qapObjective, Equiv.refl_apply, Fin.sum_univ_three]
      norm_num [qapPath3Instance]
    · refine le_ciInf fun φ ↦ ?_
      change 5 ≤ qapObjective qapPath3Instance φ
      simp only [qapObjective, Fin.sum_univ_three]
      have h01 : φ 0 ≠ φ 1 := φ.injective.ne (by decide)
      have h12 : φ 1 ≠ φ 2 := φ.injective.ne (by decide)
      have h20 : φ 2 ≠ φ 0 := φ.injective.ne (by decide)
      generalize h0 : φ 0 = a at h01 h20
      generalize h1 : φ 1 = b at h01 h12
      generalize h2 : φ 2 = c at h12 h20
      fin_cases a <;> fin_cases b <;> fin_cases c <;>
        first | exact (h01 rfl).elim | exact (h12 rfl).elim | exact (h20 rfl).elim
              | norm_num [qapPath3Instance]
  exact ⟨heq.trans hopt, hopt⟩

/-- Non-degenerate graph-class witness: `cycleGraph 4` has treewidth `2`, excludes `K_5` as a
minor, is Wagner-planar, and admits balanced separators under all three landmark theorems. -/
theorem cycleGraph4_separator_witness :
    (cycleGraph 4).treewidth = 2 ∧
      (cycleGraph 4).IsWagnerPlanar ∧
      ¬ IsMinor (completeGraph (Fin 5)) (cycleGraph 4) ∧
      IsAlphaBalancedSeparable (cycleGraph 4) (2 / 3) (fun _ ↦ 2) := by
  have htw : (cycleGraph 4).treewidth = 2 := SimpleGraph.treewidth_cycleGraph_four
  have hno5 : ¬ IsMinor (completeGraph (Fin 5)) (cycleGraph 4) := fun h ↦ by
    have hle := h.treewidth_le
    rw [SimpleGraph.treewidth_completeGraph_fin, htw] at hle
    omega
  have hno33 : ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) (cycleGraph 4) := fun h ↦ by
    obtain ⟨B, hBne, _, hBdisj, _⟩ := (SimpleGraph.isMinor_iff _ _).mp h
    have hcard : Fintype.card (Fin 3 ⊕ Fin 3) ≤ Fintype.card (Fin 4) := by
      refine Fintype.card_le_of_injective (fun u ↦ (hBne u).some) fun u v hEq ↦ ?_
      dsimp only at hEq
      by_contra hne
      exact Set.disjoint_left.mp (hBdisj hne) (hBne u).some_mem (hEq ▸ (hBne v).some_mem)
    simp at hcard
  exact ⟨htw, ⟨hno5, hno33⟩, hno5, cycleGraph_isAlphaBalancedSeparable 4⟩

/-- Concrete non-complete `4`-vertex arbitrary-graph TSP instance on `cycleGraph 4`. -/
private def graphTspCycle4Instance : GraphTspInstance (Fin 4) where
  graph := cycleGraph 4
  weight i j := if (i.1 + j.1) % 2 = 1 then (i.1 + j.1 + 1 : ℕ) else 0
  weight_symm i j := by simp only [add_comm]

/-- Non-degenerate arbitrary-graph TSP witness on an incomplete graph (`cycleGraph 4`):
there exists `inst : GraphTspInstance (Fin 4)` with `¬ inst.graph.Adj 0 2`, yet
`GED(C_4, inst.graph) < graphTspPenalty inst` and `GED(C_4, inst.graph) = graphTspOpt 4 inst`. -/
theorem graphTsp_cycle4_witness :
    ∃ inst : GraphTspInstance (Fin 4),
      ¬ inst.graph.Adj 0 2 ∧
        ged (cycleGraph 4) inst.graph (fun _ _ ↦ 0) (graphTspToGedEdgeCost inst) <
          graphTspPenalty inst ∧
        (ged (cycleGraph 4) inst.graph (fun _ _ ↦ 0)
          (graphTspToGedEdgeCost inst) : WithTop ℝ≥0) =
          graphTspOpt 4 inst := by
  have hnon_adj : ¬ graphTspCycle4Instance.graph.Adj 0 2 := by
    change ¬ (cycleGraph 4).Adj 0 2
    decide
  have hham : ∃ φ : Fin 4 ≃ Fin 4, IsHamiltonianTour graphTspCycle4Instance.graph φ := by
    refine ⟨Equiv.refl (Fin 4), fun i ↦ ?_⟩
    change (cycleGraph 4).Adj _ _
    fin_cases i <;> decide
  exact ⟨graphTspCycle4Instance, hnon_adj,
    (ged_graphTspToGed_lt_penalty_iff (by decide) (Fintype.card_fin 4)
      graphTspCycle4Instance).mpr hham,
    ged_graphTspToGed_eq_opt (by decide) (Fintype.card_fin 4)
      graphTspCycle4Instance hham⟩

/-- Non-Hamiltonian arbitrary-graph TSP witness: on a `4`-vertex graph with no edges (`⊥`),
`graphTspPenalty ≤ GED(C_4, ⊥)`. -/
theorem graphTsp_empty4_non_hamiltonian_witness :
    let inst : GraphTspInstance (Fin 4) := ⟨⊥, fun _ _ ↦ 1, fun _ _ ↦ rfl⟩
    graphTspPenalty inst ≤
      ged (cycleGraph 4) inst.graph (fun _ _ ↦ 0) (graphTspToGedEdgeCost inst) := by
  intro inst
  by_contra hlt
  push Not at hlt
  obtain ⟨φ, hφ⟩ :=
    (ged_graphTspToGed_lt_penalty_iff (by decide) (Fintype.card_fin 4) inst).mp hlt
  exact (hφ 0 : (⊥ : SimpleGraph (Fin 4)).Adj _ _).elim

end Witnesses

end Papers.arxiv_2608_04583
