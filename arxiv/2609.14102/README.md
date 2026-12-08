# On the Number of Distinct Topological Bases of a Finite Set of Size $N$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On the Number of Distinct Topological Bases of a Finite Set of Size $N$*
- **Author(s)**: Lars Warren Ericson
- **Copyright**: Copyright © 2026 Lars Warren Ericson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.14102 (`arXiv:2609.14102v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete Lean 4 formalization of Lars Warren Ericson's paper *On the Number of Distinct Topological Bases of a Finite Set of Size $N$* (`arXiv:2609.14102`, compiled source `CARDB.tex`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero `native_decide` usage.

All declarations live inside `namespace Papers.arxiv_2609_14102` and use Mathlib's canonical `TopologicalSpace`, `IsTopologicalBasis`, `AlexandrovDiscrete`, `nhdsKer`, `Specializes`, `specializationPreorder`, `Topology.upperSet`, `Preorder`, `Fintype`, and `Asymptotics.IsEquivalent`.

## Module Structure

- [Papers/arxiv_2609_14102.lean](Papers/arxiv_2609_14102/) — Top-level entry module re-exporting all formalization modules.
- [Basic.lean](Papers/arxiv_2609_14102/Basic.lean) — Basis predicate `IsBasis`, `ValidBasis`, `opensOf`, Alexandrov minimal open neighborhoods (`minimalOpen`, `minimalBasis`, `generateFrom_minimalBasis`), fiber characterization (`isBasis_and_generates_iff`: $\mathcal{M}_{\mathcal{T}} \subseteq \mathcal{B} \subseteq \mathcal{T}$), exact fiber bijection `fiberEquiv` and identity `card_valid_bases`, empty-set exclusion halving `two_mul_card_validBasisWithoutEmpty`, and the finite topology–preorder bijection `topologicalSpaceEquivPreorder`.
- [SmallN.lean](Papers/arxiv_2609_14102/SmallN.lean) — Kernel-reducible off-diagonal preorder bitmask encoding (`preorderEquivMask`) and exact `decide`-verified evaluation for $N \in \{0, 1, 2, 3\}$: topology counts `(1, 1, 4, 29)`, valid-basis counts `card_valid_bases_small` `(2, 2, 10, 142)`, empty-excluding counts `card_validBasisWithoutEmpty_small` `(1, 1, 5, 71)`, and fiber breakdowns (`card_valid_bases_fin_two_fiber_breakdown`, `card_valid_bases_fin_three_fiber_breakdown`).
- [Asymptotics.lean](Papers/arxiv_2609_14102/Asymptotics.lean) — Discrete fiber calculation (`card_fiber_bot`: $2^{2^N - N}$), Sharp–Stephen non-discrete bound (`stephen_bound`: $|\mathcal{T}| \le 3 \cdot 2^{N-2}$ for $N \ge 2$), preorder topology bound (`card_topologicalSpace_le`: $|\operatorname{Top}(S)| \le 2^{N(N-1)}$), doubly exponential sandwich (`card_valid_bases_bounds`), explicit relative-error bound (`card_valid_bases_relError_le`: at most $2^{N^2 - 2^{N-2}}$), quantitative dominance for $N \ge 10$ (`card_valid_bases_dominated`: $\#(N) \le 2 \cdot 2^{2^N - N}$), and asymptotic equivalence (`card_valid_bases_asymptotic`: $\#(N) \sim 2^{2^N - N}$).
- `## Formalization Notes` — Statement discrepancies and formalization notes (`None.`).

## Related formalizations

- **catskillsresearch/cardb (Lean 4 formalization by Lars Warren Ericson)** ([https://github.com/catskillsresearch/cardb](https://github.com/catskillsresearch/cardb)) — Author's original Lean 4 / Mathlib formalization accompanying arXiv:2609.14102 (2026); this Lean 4 package is an independent AI-generated formalization from the paper.
