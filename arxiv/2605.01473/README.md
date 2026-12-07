# A Unified Approach to Minimizing Symmetric Submodular Functions (`arXiv:2605.01473`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A Unified Approach to Minimizing Symmetric Submodular Functions*
- **Author(s)**: Satoru Iwata, Haruto Konno
- **Copyright**: Copyright © 2026 Satoru Iwata, Haruto Konno (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.01473 (`arXiv:2605.01473v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all definitions, ordering theorems, the contraction algorithm `OptSet` with its $O(n^3)$ value-oracle query complexity, and all parameter-range sharpness propositions from Satoru Iwata and Haruto Konno, *A Unified Approach to Minimizing Symmetric Submodular Functions* (`arXiv:2605.01473`). Every result is proved unconditionally under standard Lean axioms.

The formalization builds directly on canonical upstream definitions:

- `TauCeti.IsSubmodular` and `TauCeti.IsSymmSubmodular` (`TauCeti.Order.Lattice.Submodular`) for submodular and symmetric submodular set functions on `Finset V`.
- `TauCeti.pairCutCapacity` and `TauCeti.isSymmSubmodular_pairCutCapacity` (`TauCeti.Combinatorics.SimpleGraph.Connectivity.PairCutCapacity`) for undirected weighted graph cut functions.
- `Cslib.WeightedCut.IsNonTrivialCut` (`CslibFrontier.Foundations.Combinatorics.WeightedCut`) for proper nonempty cuts.
- `Cslib.FreeM`, `Cslib.Query.ValueQuery`, and `Cslib.Query.UpperBound` (`Cslib.Algorithms.Lean.Query.{FreeM,Bounds}`, `CslibFrontier.Algorithms.Lean.Query.Submodular.ValueQuery`) for the value-oracle query complexity model.

## Module Structure

- `Papers.arxiv_2605_01473`: root umbrella re-exporting all submodules.
- `Papers.arxiv_2605_01473.Defs`: prefix sets `prefixSet`, MA-/MD-/MC-/`α`-orderings, pendent/flat/contractible pairs, nontrivial minimizers, the modular shift `alphaShift`, ordering existence, and graph cut adjacency/degree formulas (Sections 1–5).
- `Papers.arxiv_2605_01473.Orderings`: Lemma 1, Theorem 4, Lemma 2, Theorem 5, Theorem 1 (Queyranne), Theorem 2 (Nagamochi), and Corollary 1 (Sections 2, 4, 5).
- `Papers.arxiv_2605_01473.Contraction`: explicit one-step contraction (`contractFun`, `isSymmSubmodular_contractFun`, `isNontrivialMinimizer_of_contractFun`, Section 3).
- `Papers.arxiv_2605_01473.OptSet`: Algorithm 1 (`optSetWithFinderM`, `optSetM`, `optSet`, `optSetQuery`, `optSetMCQuery`) and optimality (`optSetWithFinder_spec`, `optSet_spec`, Theorem 3).
- `Papers.arxiv_2605_01473.OptSetQuery`: exact $O(n^3)$ value-oracle query complexity bounds (`countQueries_alphaSearchM_eq`, `countQueries_optSetQuery_eq`, `optSetQuery_upperBound`, `eval_optSetQuery_spec`, Theorem 3).
- `Papers.arxiv_2605_01473.Sharpness`: Propositions 1–3 establishing necessity of $\alpha \in [-1, 1]$, $\alpha = -1$, and $\alpha = 1$ via explicit weighted graph cut constructions, plus non-degenerate joint witnesses (Section 6).

## Main Results Correspondence

All declarations live in `namespace Papers.arxiv_2605_01473`.

| Source Item (`main.tex`) | Lean Declaration |
| :--- | :--- |
| Definition (MA-Ordering, §2) | `IsMAOrdering` |
| Definition (Pendent Pair, §2) | `IsPendentPair` |
| Theorem 1 (Queyranne, §2) | `isPendentPair_of_isMAOrdering` |
| Definition (MD-Ordering, §2) | `IsMDOrdering` |
| Definition (Flat Pair, §2) | `IsFlatPair` |
| Theorem 2 (Nagamochi, §2) | `isFlatPair_of_isMDOrdering` |
| Graph cut adjacency & degree formulas (§2) | `pairAdj_eq_pairCutCapacity`, `pairDegOff_eq_pairCutCapacity` |
| Definition (Contractible Pair, §3) | `IsContractiblePair` |
| Contraction $f'$ on $V' = (V \setminus \{u, v\}) \cup \{w\}$ (§3) | `contractFun`, `isSymmSubmodular_contractFun`, `isNontrivialMinimizer_of_contractFun` |
| Algorithm 1 (`\OptSet(V, f)`, §3) | `optSetWithFinderM`, `optSetM`, `optSet`, `optSetQuery`, `optSetMCQuery` |
| Theorem 3 (§3) | `optSetWithFinder_spec`, `optSet_spec`, `eval_optSetQuery_spec`, `countQueries_optSetQuery_eq`, `optSetQuery_upperBound` |
| Definition (MC-Ordering, §4) | `IsMCOrdering` |
| Lemma 1 (§4) | `mcOrdering_cut_ineq` |
| Theorem 4 (§4) | `isContractiblePair_of_isMCOrdering` |
| Definition ($\alpha$-Ordering, §5) | `IsAlphaOrdering`, `isAlphaOrdering_neg_one_iff`, `isAlphaOrdering_zero_iff`, `isAlphaOrdering_one_iff` |
| Shifted function $g(S)$ (§5) | `alphaShift`, `isSubmodular_alphaShift` |
| Lemma 2 (§5) | `isMCOrdering_alphaShift_of_isAlphaOrdering` |
| Theorem 5 (§5) | `alphaOrdering_cut_ineq` |
| Corollary 1 (§5) | `isContractiblePair_of_isAlphaOrdering` |
| Proposition 1 (§6) | `exists_not_isContractiblePair_of_not_mem_Icc` |
| Proposition 2 (§6) | `exists_not_isPendentPair_of_ne_neg_one` |
| Proposition 3 (§6) | `exists_not_isFlatPair_of_ne_one` |

## Conventions

- Orderings $(v_1, \dots, v_n)$ of a finite ground set $V$ are represented as bijections `v : Fin n ≃ V` (0-indexed), with `prefixSet v i` matching $V_i = \{v_1, \dots, v_i\}$ and `prefixSet v 0 = ∅`. Results referencing the last two elements $(v_{n-1}, v_n)$ include the standing cardinality hypothesis `2 ≤ n`.
- Finite minima $\min_{x \in X} \cdots$ are expressed via `Finset.inf'` with explicit nonemptiness witnesses so no totalized defaults enter any statement.
- In Proposition 1 (`exists_not_isContractiblePair_of_not_mem_Icc`), the Case 3 graph on `Fin 5` is verified for all $\alpha \le -2$, covering the boundary value $\alpha = -2$ between the Case 2 ($-2 < \alpha < -1$) and Case 3 ($\alpha < -2$) headings in `main.tex`.
