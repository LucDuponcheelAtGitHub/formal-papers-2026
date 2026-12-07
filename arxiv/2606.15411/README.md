# Distributed Dominating Set With Optimal Rounds and Message Size in Bounded Arboricity Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sharareh Alipour and Ermiya Farokhnejad, *Distributed Dominating Set With Optimal Rounds and Message Size in Bounded Arboricity Graphs* (`arXiv:2606.15411`). Every definition, intermediate claim, lemma, corollary, and both main theorems (Theorem 1.1 and Theorem 1.2) are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Distributed Dominating Set With Optimal Rounds and Message Size in Bounded Arboricity Graphs*
- **Author(s)**: Sharareh Alipour, Ermiya Farokhnejad
- **Copyright**: Copyright © 2026 Sharareh Alipour, Ermiya Farokhnejad (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.15411 (`arXiv:2606.15411v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper gives a deterministic synchronous distributed algorithm for the minimum dominating set (MDS) problem on graphs of maximum degree at most $\Delta$ and arboricity at most $\alpha$ that requires no prior knowledge of $\alpha$, knows $\Delta$, sends only $1$ bit per incident edge per round, and for any $\beta > 1$ runs in $4\lceil\log_\beta(\Delta + 1)\rceil$ rounds while achieving a $10\alpha(\beta + \log_\beta(\Delta + 1))$-approximation (Theorem 1.2). Setting $\beta = \log \Delta / \log\log \Delta$ yields a deterministic $O(\alpha \cdot \log \Delta / \log\log \Delta)$-approximation in $O(\log \Delta / \log\log \Delta)$ rounds with $1$-bit messages (Theorem 1.1, with explicit universal constants $50$ and $20$ for all $\Delta \ge 3$).

The distributed algorithm is modeled directly as a `Cslib.Distributed.LocalGraph.PortProtocol Unit NodeState Bool Bool` over arbitrary finite port-numbered networks (`PortNumbering G`), making the $1$-bit message bound (`M = Bool`), determinism, anonymity (`I = Unit`), and independence of $\alpha$ structural properties of the Lean type signature.

### Upstream Carriers Reused

- `SimpleGraph`, `SimpleGraph.IsAcyclic`, `Real.log`, `Real.logb` (`Mathlib`)
- `SimpleGraph.IsAcyclic.exists_degree_le_one`, `SimpleGraph.isAcyclic_of_forall_adj_le_eq` (`TauCeti.Combinatorics.SimpleGraph.Acyclic`)
- `SimpleGraph.IsDominatingSet` (`CslibFrontier.Foundations.Combinatorics.SimpleGraph.DominatingSet`)
- `Cslib.Distributed.LocalGraph.PortNumbering`, `Cslib.Distributed.LocalGraph.PortProtocol` (`CslibFrontier.Computability.Distributed.LocalGraph.Basic`)

## Module Structure

- [`Papers/arxiv_2606_15411.lean`](Papers/arxiv_2606_15411/): top-level package export.
- [`Papers/arxiv_2606_15411/Defs.lean`](Papers/arxiv_2606_15411/Defs.lean): closed neighborhoods (`N^+(v)`, `N^+(U)`, `N^+(U, C)`), induced edge sets `E[U]`, forest-partition arboricity (`HasArboricityLe`, `arboricity`), the easy direction of Nash–Williams' formula (`card_inducedEdgeFinset_le_mul_sub_one`), minimum dominating set size (`dominationNumber`), the 1-bit protocol (`NodeState`, `mdsProtocol`, `mdsOutput`), and the iteration/optimum-solution partition definitions (`S_i`, `C_i`, `D_i`, `D_i'`, `D_i''`).
- [`Papers/arxiv_2606_15411/Protocol.lean`](Papers/arxiv_2606_15411/Protocol.lean): 4-round lockstep simulation theorem (`mdsProtocol_state_four_mul`, `mdsOutput_eq_iterSet`), correctness (`mdsOutput_isDominatingSet`), and disjointness/partition lemmas for `S_i`, `C_i`, `D_i`, `D_i'`, and `D_i''`.
- [`Papers/arxiv_2606_15411/Analysis.lean`](Papers/arxiv_2606_15411/Analysis.lean): Claim 2.2, Corollary 2.3, Lemmas 2.4–2.6, Corollary 2.7, Theorem 1.2 (`mdsProtocol_main1`, `thm_main1`), and Theorem 1.1 (`optMdsProtocol_mainn`, `thm_mainn`).
- [`Papers/arxiv_2606_15411/Witnesses.lean`](Papers/arxiv_2606_15411/Witnesses.lean): concrete non-vacuity and sharpness witnesses on $K_4$ ($\Delta = 3$, $\alpha = 2$, $\gamma = 1$) and $C_4$ ($\gamma = 2$).

## Correspondence with Source (`arXiv:2606.15411`)

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2606_15411.*`) | Notes |
| :--- | :--- | :--- |
| Preliminaries, Eq. (1) (`eq:arboricity-formula`, L271–282) | `HasArboricityLe`, `arboricity`, `card_inducedEdgeFinset_le_mul_sub_one`, `dominationNumber` | Forest-partition definition and induced edge bound `|E[U]| ≤ α(|U| - 1)` |
| Section 2.1 Algorithm (L290–316) | `NodeState`, `numIters`, `numRounds`, `mdsProtocol`, `mdsOutput` | Deterministic `PortProtocol Unit NodeState Bool Bool` (1-bit messages, independent of `α`) |
| Section 2.2 Correctness & Rounds (L332–353) | `mdsProtocol_state_four_mul`, `mdsOutput_eq_iterSet`, `mdsOutput_isDominatingSet` | Exact 4-round lockstep simulation and dominating-set correctness for `1 ≤ Δ`, `1 < β` |
| Claim 2.2 (`claim:S-C`, L371–384) | `claim_S_C` | `((k / (2α)) - 1) · |S| ≤ |C|` for real `k` and `1 ≤ α` |
| Corollary 2.3 (`cor:Si-compare-to-Ci`, L387–408) | `cor_Si_compare_to_Ci` | `((Δ + 1) / (5αβ^i)) · |S_i| ≤ |C_i|` |
| Lemma 2.4 (`lem:Ci-compare-to-Di`, L479–501) | `lem_Ci_compare_to_Di` | `|C_j| ≤ ((Δ + 1) / β^(j-1)) · |D_j'| + ∑_{i=1}^j |N^+(D_i'', C_j)|` |
| Lemma 2.5 (`lem:upper-bound-for-S`, L504–518) | `lem_upper_bound_for_S` | Upper bound on `|S|` in terms of `|D'|` and `|N^+(D_i'', C_j)|` |
| Lemma 2.6 (`lem:v-star`, L521–555) | `lem_v_star` | `∑_{j=i}^ℓ β^j |N^+(v⋆, C_j)| ≤ (log_β(Δ + 1) + β)(Δ + 1)` |
| Corollary 2.7 (`cor:sum-neighbors-bound`, L558–576) | `cor_sum_neighbors_bound` | Double-sum bound over `D''` |
| Theorem 1.2 (`thm:main1`, L196–199) | `mdsOutput_card_le_five_mul`, `mdsProtocol_main1`, `thm_main1` | `10α(β + log_β(Δ + 1))`-approx. in `4⌈log_β(Δ + 1)⌉` 1-bit rounds (`1 ≤ α`, `1 ≤ Δ`, `1 < β`) |
| Theorem 1.1 (`thm:mainn`, L185–188) | `optBeta`, `optMdsProtocol`, `optRounds`, `optMdsProtocol_mainn`, `thm_mainn` | `O(α · log Δ / log log Δ)`-approx. in `O(log Δ / log log Δ)` 1-bit rounds (constants `50`, `20` for `Δ ≥ 3`) |
| Non-vacuity & sharpness witnesses | `arboricity_completeGraph_fin_four`, `dominationNumber_cycleGraph_four`, `thm_main1_nonvacuous`, `thm_mainn_nonvacuous` | Concrete verification on `K_4` (`Δ = 3`, `α = 2`, `γ = 1`) and `C_4` (`γ = 2`) |
