module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yaping Mao, "The Erdős-Faudree Problems and the Isolate-Free Core", arXiv:2604.16012v1
(2026-04-20; submitted 2026-04-17), https://arxiv.org/abs/2604.16012. Original paper copyright
(c) 2026 Yaping Mao, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2604_16012.ConnectedClassification
public import Papers.arxiv_2604_16012.CoreGrowth
public import Papers.arxiv_2604_16012.Defs

/-!
# The Erdős–Faudree Problems and the Isolate-Free Core (`arXiv:2604.16012`)

Umbrella formalization of Yaping Mao, *The Erdős–Faudree Problems and the Isolate-Free Core*
(`arXiv:2604.16012v1`, dated `2026-04-20`; submitted `2026-04-17`).

## Axiom and Scope Summary

All formalizable results across Sections 1–4 (`Defs`, `ConnectedClassification`, `CoreGrowth`, and
`Umbrella`) are proved strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with no custom or external axioms:

* **Sections 1–3 (`Defs`, `ConnectedClassification`) and the `1 < c ≤ 2` case of Section 4**:
  proved directly in this paper's modules under standard Lean axioms.
* **Section 4 (`CoreGrowth`, for `2 < c`)**: uses the Kohayakawa–Rödl–Schacht–Szemerédi (2011,
  Theorem 1) sparse partition-universal graph theorem
  (`SimpleGraph.exists_isPartitionUniversal_maxDegree_le`), which is proved in
  `PaperLib.Combinatorics.Ramsey.PartitionUniversal` under standard Lean axioms (not assumed as an
  external axiom).

## Module Structure

* `Papers.arxiv_2604_16012.Defs`: matching size Ramsey ratio $\hat{r}_{\infty}(G)$, Fekete
  subadditivity reduction, isolated-vertex padding invariance, isolate-free core reduction
  $G.\mathrm{induce}\; G.\mathrm{support}$, literal resolution of Erdős–Faudree Problems 1 and 2,
  and finiteness of realized ratios under bounded core order.
* `Papers.arxiv_2604_16012.ConnectedClassification`: vertex-deletion lemma (with isolate-free
  repair and counterexample), maximum-degree lower bound, bundled bipartite family
  $B(\ell_1, \dots, \ell_k)$ with two-sided matching size Ramsey estimates via König's theorem, full
  connected bipartite limit classification over $\alpha \in [0, 1]$, and the asymptotic connected
  answer $\Delta(G_N) = N - 2 < N - 1$ with $\hat{r}_{\infty}(G_N) \to 1$.
* `Papers.arxiv_2604_16012.CoreGrowth`: self-Ramsey reduction, bounded-degree size Ramsey bound
  from Kohayakawa–Rödl–Schacht–Szemerédi (2011), core-growth convergence and quantitative estimates
  for bounded-degree families and connected families, and the counterexample for `c = 3/2` under
  the literal `1 / (c - 1)` exponent.

## Main declarations

* `Papers.arxiv_2604_16012.thm_summary`: unified summary theorem (Theorem 1.3).
* `Papers.arxiv_2604_16012.cor_final`: final resolution of the two Erdős–Faudree problems
  (Corollary 4.5).

## Source correspondence

Corresponds to `Erdos_faudree_minimal_problem.tex`:
* Theorem 1.3: `Papers.arxiv_2604_16012.thm_summary`.
* Corollary 4.5: `Papers.arxiv_2604_16012.cor_final`.

See `README.md#formalization-notes` for details of the isolate-free condition in Lemma 3.1 and
the real-parameter exponent in Theorem 1.3(c) and Theorem 4.3 (with compiling Lean counterexamples
in `ConnectedClassification.lean` and `CoreGrowth.lean`).
-/

@[expose] public section

open Filter SimpleGraph
open scoped Topology

namespace Papers.arxiv_2604_16012

universe u

/-- **Summary theorem (`thm:summary`)**:
1. For every finite graph `G` and `t : ℕ`, `sizeRamseyNumber₂ (t K₂) G` equals that of its
   isolate-free core `G.induce G.support`, yielding a positive literal answer to Erdős–Faudree
   Problem 1 and a negative literal answer to Erdős–Faudree Problem 2 for every `c > 1`.
2. Every `α ∈ [0, 1]` is the limit of `matchingSizeRamseyRatio` along a family of connected
   bipartite `N`-vertex graphs, and in particular some connected bipartite family achieves
   `maxDegree = N - 2 < N - 1` and `matchingSizeRamseyRatio → 1`.
3. For every fixed real `c > 1` and every family of nonempty bounded-degree graphs (`maxDegree < c`)
   whose isolate-free core order tends to infinity, `matchingSizeRamseyRatio → 0` at rate
   `O_c((log M_N / M_N) ^ (1 / (⌈c⌉ - 1)))` (with exact exponent `1 / (c - 1)` when `c ≥ 2` is an
   integer); in particular every connected bounded-degree family satisfies
   `matchingSizeRamseyRatio → 0`. -/
theorem thm_summary :
    ((∀ {V : Type u} [Finite V] (G : SimpleGraph V) (t : ℕ),
        sizeRamseyNumber₂ (cliqueUnion (fun _ : Fin t ↦ 2)) G =
          sizeRamseyNumber₂ (cliqueUnion (fun _ : Fin t ↦ 2)) (G.induce G.support)) ∧
      ErdosFaudreeProblem1 ∧ ∀ c : ℝ, 1 < c → ¬ ErdosFaudreeProblem2 c) ∧
    ((∀ α ∈ Set.Icc (0 : ℝ) 1,
        ∃ (N₀ : ℕ) (G : ∀ N : ℕ, SimpleGraph (Fin N)),
          (∀ N, N₀ ≤ N → (G N).Connected ∧ (G N).IsBipartite ∧ (G N).edgeSet.Nonempty) ∧
          Filter.Tendsto (fun N ↦ matchingSizeRamseyRatio (G N)) Filter.atTop (𝓝 α)) ∧
      (∃ G : ∀ N : ℕ, SimpleGraph (Fin N),
        (∀ N, 4 ≤ N →
          (G N).Connected ∧ (G N).IsBipartite ∧ (G N).edgeSet.Nonempty ∧
          (G N).edgeSet.ncard = N ∧
          (∀ [DecidableRel (G N).Adj], (G N).maxDegree = N - 2 ∧ (G N).maxDegree < N - 1)) ∧
        Filter.Tendsto (fun N ↦ matchingSizeRamseyRatio (G N)) Filter.atTop (𝓝 1))) ∧
    ((∀ {c : ℝ}, 1 < c → ∀ {N₀ : ℕ} {V : ℕ → Type u} [∀ N, Fintype (V N)]
        (G : ∀ N, SimpleGraph (V N)) [∀ N, DecidableRel (G N).Adj],
        (∀ N, N₀ ≤ N → (G N).edgeSet.Nonempty) →
        (∀ N, N₀ ≤ N → ((G N).maxDegree : ℝ) < c) →
        (∃ K : ℝ, 0 < K ∧ ∀ N, N₀ ≤ N →
          matchingSizeRamseyRatio (G N) ≤
            K * (Real.log (Nat.card (G N).support : ℝ) / (Nat.card (G N).support : ℝ)) ^
              (1 / ((Nat.ceil c : ℝ) - 1))) ∧
        (Filter.Tendsto (fun N ↦ (Nat.card (G N).support : ℝ)) Filter.atTop Filter.atTop →
          Filter.Tendsto (fun N ↦ matchingSizeRamseyRatio (G N)) Filter.atTop (𝓝 0))) ∧
      (∀ {c : ℕ}, 2 ≤ c → ∀ {N₀ : ℕ} {V : ℕ → Type u} [∀ N, Fintype (V N)]
        (G : ∀ N, SimpleGraph (V N)) [∀ N, DecidableRel (G N).Adj],
        (∀ N, N₀ ≤ N → (G N).edgeSet.Nonempty) →
        (∀ N, N₀ ≤ N → ((G N).maxDegree : ℝ) < (c : ℝ)) →
        (∃ K : ℝ, 0 < K ∧ ∀ N, N₀ ≤ N →
          matchingSizeRamseyRatio (G N) ≤
            K * (Real.log (Nat.card (G N).support : ℝ) / (Nat.card (G N).support : ℝ)) ^
              (1 / ((c : ℝ) - 1))) ∧
        (Filter.Tendsto (fun N ↦ (Nat.card (G N).support : ℝ)) Filter.atTop Filter.atTop →
          Filter.Tendsto (fun N ↦ matchingSizeRamseyRatio (G N)) Filter.atTop (𝓝 0))) ∧
      (∀ {c : ℝ}, 1 < c → ∀ {N₀ : ℕ} {V : ℕ → Type u} [∀ N, Fintype (V N)]
        (G : ∀ N, SimpleGraph (V N)) [∀ N, DecidableRel (G N).Adj],
        (∀ N, N₀ ≤ N → Fintype.card (V N) = N) →
        (∀ N, N₀ ≤ N → (G N).Connected) →
        (∀ N, N₀ ≤ N → ((G N).maxDegree : ℝ) < c) →
        Filter.Tendsto (fun N ↦ matchingSizeRamseyRatio (G N)) Filter.atTop (𝓝 0))) := by
  refine ⟨⟨fun G t ↦ sizeRamseyNumber₂_cliqueUnion_two_induce_support G t,
    erdosFaudreeProblem1, fun _ hc ↦ not_erdosFaudreeProblem2 hc⟩,
    ⟨fun _ hα ↦ thm_connected_classification hα, cor_connected_one⟩,
    ⟨by intro _ hc _ _ _ G _ hG hdeg; exact thm_core_growth hc G hG hdeg,
      by intro _ hc _ _ _ G _ hG hdeg; exact thm_core_growth_nat hc G hG hdeg,
      by intro _ hc _ _ _ G _ hcard hconn hdeg
         exact (cor_connected_two hc G hcard hconn hdeg).1⟩⟩

/-- **Final resolution of the two Erdős–Faudree problems (`cor:final`)**:
1. Literally, Problem 1 has a positive answer and Problem 2 has a negative answer (`c > 1`).
2. In the connected setting, every limit `α ∈ [0, 1]` is attained by connected bipartite
   `N`-vertex families, and some connected bipartite family has `maxDegree = N - 2` and ratio `→ 1`.
3. Under fixed maximum degree `Δ < c` (`c > 1`) together with `|V(core(G_N))| → ∞`, the ratio
   tends to `0` (and likewise for all connected bounded-degree families). -/
theorem cor_final :
    (ErdosFaudreeProblem1 ∧ ∀ c : ℝ, 1 < c → ¬ ErdosFaudreeProblem2 c) ∧
    ((∀ α ∈ Set.Icc (0 : ℝ) 1,
        ∃ (N₀ : ℕ) (G : ∀ N : ℕ, SimpleGraph (Fin N)),
          (∀ N, N₀ ≤ N → (G N).Connected ∧ (G N).IsBipartite ∧ (G N).edgeSet.Nonempty) ∧
          Filter.Tendsto (fun N ↦ matchingSizeRamseyRatio (G N)) Filter.atTop (𝓝 α)) ∧
      (∃ G : ∀ N : ℕ, SimpleGraph (Fin N),
        (∀ N, 4 ≤ N →
          (G N).Connected ∧ (G N).IsBipartite ∧ (G N).edgeSet.Nonempty ∧
          (G N).edgeSet.ncard = N ∧
          (∀ [DecidableRel (G N).Adj], (G N).maxDegree = N - 2 ∧ (G N).maxDegree < N - 1)) ∧
        Filter.Tendsto (fun N ↦ matchingSizeRamseyRatio (G N)) Filter.atTop (𝓝 1))) ∧
    ((∀ {c : ℝ}, 1 < c → ∀ {N₀ : ℕ} {V : ℕ → Type u} [∀ N, Fintype (V N)]
        (G : ∀ N, SimpleGraph (V N)) [∀ N, DecidableRel (G N).Adj],
        (∀ N, N₀ ≤ N → (G N).edgeSet.Nonempty) →
        (∀ N, N₀ ≤ N → ((G N).maxDegree : ℝ) < c) →
        Filter.Tendsto (fun N ↦ (Nat.card (G N).support : ℝ)) Filter.atTop Filter.atTop →
        Filter.Tendsto (fun N ↦ matchingSizeRamseyRatio (G N)) Filter.atTop (𝓝 0)) ∧
      (∀ {c : ℝ}, 1 < c → ∀ {N₀ : ℕ} {V : ℕ → Type u} [∀ N, Fintype (V N)]
        (G : ∀ N, SimpleGraph (V N)) [∀ N, DecidableRel (G N).Adj],
        (∀ N, N₀ ≤ N → Fintype.card (V N) = N) →
        (∀ N, N₀ ≤ N → (G N).Connected) →
        (∀ N, N₀ ≤ N → ((G N).maxDegree : ℝ) < c) →
        Filter.Tendsto (fun N ↦ matchingSizeRamseyRatio (G N)) Filter.atTop (𝓝 0))) :=
  ⟨⟨erdosFaudreeProblem1, fun _ hc ↦ not_erdosFaudreeProblem2 hc⟩,
    ⟨fun _ hα ↦ thm_connected_classification hα, cor_connected_one⟩,
    ⟨by intro _ hc _ _ _ G _ hG hdeg hM
        exact (thm_core_growth hc G hG hdeg).2 hM,
      by intro _ hc _ _ _ G _ hcard hconn hdeg
         exact (cor_connected_two hc G hcard hconn hdeg).1⟩⟩

end Papers.arxiv_2604_16012
