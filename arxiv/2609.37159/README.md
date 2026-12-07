# An Equivalent Form of Hindman's Theorem (`arXiv:2609.37159`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Lorenzo Carlucci and Andrea D'Amico, *An equivalent form of Hindman's Theorem* (`arXiv:2609.37159`, staged source `ht_eq_noap.tex`, dated `2026-09-29`).

## Source & Attribution

- **Title**: *An equivalent form of Hindman's Theorem*
- **Author(s)**: Lorenzo Carlucci, Andrea D'Amico
- **Copyright**: Copyright © 2026 Lorenzo Carlucci, Andrea D'Amico (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.37159 (`arXiv:2609.37159v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Summary

All mathematical definitions, statements, proofs, counterexamples, and remarks in Sections 1–4 of the compiled LaTeX source (`ht_eq_noap.tex`, stopping at `\end{document}` and excluding commented-out draft remarks) are formalized in `namespace Papers.arxiv_2609_37159` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

For a finite non-empty set $Y = \{y_1 < y_2 < \dots < y_{2n}\} \in \mathcal{E}(\mathbb{N})$ of even cardinality, its alternating sum of consecutive differences is

$$A(Y) := \sum_{i=1}^n (y_{2i} - y_{2i-1}).$$

A finite coloring $f : \mathcal{E}(\mathbb{N}) \to k$ is *invariant* if $A(Y) = A(Z)$ implies $f(Y) = f(Z)$ for all $Y, Z \in \mathcal{E}(\mathbb{N})$. **Theorem A** asserts that every invariant finite coloring of $\mathcal{E}(\mathbb{N})$ admits an infinite strictly increasing sequence $S = (s_j)_{j \in \mathbb{N}}$ of positive integers that is monochromatic on $\mathcal{E}(S)$.

In addition to proving the full equivalence (`hindman_iff_theoremA`), the formalization establishes both `HindmanFiniteSums` (`hindmanFiniteSums_holds`) and `TheoremA` (`theoremA_holds`) unconditionally under standard Lean axioms from Mathlib's Hindman finite sums theorem.

## Section-to-Module Mapping

| Source Section | Mathematical Content | Lean Module & Key Declarations |
|:--- |:--- |:--- |
| Umbrella export | Re-exports all paper modules | [`Papers/arxiv_2609_37159.lean`](Papers/arxiv_2609_37159/) |
| Section 1 (`Introduction`) | Definitions of $\mathrm{FS}(X)$, $\mathcal{E}(X)$, $A(Y)$, invariance, Hindman's finite sums theorem, Theorem A, and the modulo-3 cardinality 2-coloring counterexample without invariance | [`Defs.lean`](Papers/arxiv_2609_37159/Defs.lean): `finiteSums`, `finiteSumsPNat`, `evenFiniteSubsets`, `altDiffSum`, `IsAltSumInvariant`, `HindmanFiniteSums`, `TheoremA`, `TheoremASubtype`, `theoremA_iff_subtype`, `modThreeCardColoring`, `not_isAltSumInvariant_modThreeCardColoring`, `not_monochromatic_modThreeCardColoring`, `theoremA_false_without_invariance` |
| Section 2 | Prefix-sum construction showing Hindman's finite sums theorem implies Theorem A | [`Equivalence.lean`](Papers/arxiv_2609_37159/Equivalence.lean): `hindman_implies_theoremA` |
| Section 3 | Maximal contiguous interval decomposition, strictly increasing consecutive-difference subsequence, and Theorem A $\implies$ Hindman's finite sums theorem | [`Equivalence.lean`](Papers/arxiv_2609_37159/Equivalence.lean): `exists_intervalBlocks_of_nonempty`, `theoremA_implies_hindman` |
| Section 1 & unconditional proofs | Equivalence of Hindman's finite sums theorem and Theorem A, plus unconditional proofs under standard Lean axioms | [`Equivalence.lean`](Papers/arxiv_2609_37159/Equivalence.lean): `hindman_iff_theoremA`, `hindmanFiniteSums_holds`, `theoremA_holds` |
| Section 4 (`Conclusion`) | Restriction of Theorem A to cardinalities $2$ and $4$ implies Hindman's theorem for sums of at most two elements | [`Equivalence.lean`](Papers/arxiv_2609_37159/Equivalence.lean): `IsAltSumInvariantOn24`, `TheoremARestricted24`, `HindmanAtMostTwo`, `hindmanAtMostTwo_iff_single_and_pair`, `theoremARestricted24_implies_hindmanAtMostTwo` |
