# Formalization of `arXiv:2609.39246`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

None.

All numbered definitions, lemmas, and theorems in the compiled source (`The_product_of_wo_Scott_sober_complete_lattices_is_not_always_Scott_sober_.tex`) hold as stated and are formalized without modification.

## Source & Attribution

- **Title**: *The product of two Scott sober complete lattices is not always Scott sober*
- **Author(s)**: Zhengmao He
- **Copyright**: Copyright © 2026 Zhengmao He (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.39246 (`arXiv:2609.39246v2`); arXiv math.GN (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete Lean 4 formalization, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), of Zhengmao He's paper *"The product of two Scott sober complete lattices is not always Scott sober"* (`arXiv:2609.39246`).

The paper resolves the complete-lattice analogue of the Xu–Zhao product sobriety question in the negative: taking the Miao–Xi–Jia–Li–Zhao dcpos $P_1$ and $P_2$ (`Construction.lean`), their lattices of Scott-closed subsets $A = \Gamma P_1$ and $B = \Gamma P_2$ are complete lattices (in fact, co-frames) whose Scott topologies $\Sigma \Gamma P_1$ and $\Sigma \Gamma P_2$ are both sober, whereas the Scott topology $\Sigma(\Gamma P_1 \times \Gamma P_2)$ on their binary order product is not sober.

## Scope

- Every definition, lemma, and theorem in the compiled source (`The_product_of_wo_Scott_sober_complete_lattices_is_not_always_Scott_sober_.tex`) is formalized faithfully inside `namespace Papers.arxiv_2609_39246`.
- All proofs are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), including the cited literature prerequisites (Lemmas 4.4, 4.5, 4.6, and 4.12) which are proved directly from first principles.

## Correspondence with Source Results

| Source Result | Lean Declaration(s) | Module |
|:--- |:--- |:--- |
| Section 3: Poset $B$ and dcpos $P_1, P_2$ | `BaseB`, `DcpoP1`, `DcpoP2`, `maxB_iff`, `instIsDirectedCompleteDcpoP1`, `instIsDirectedCompleteDcpoP2` | `Papers/arxiv_2609_39246/Construction.lean` |
| Lemma 4.1: Scott-closed sets of Scott-open subspaces | `scottClosed_subtype_iff_exists_inter` | `Papers/arxiv_2609_39246/ScottSobrietyTransfer.lean` |
| Lemma 4.2: Sobriety transfer via non-principal suprema | `quasiSober_gamma_iff_of_nonPrincipalSups_subset` | `Papers/arxiv_2609_39246/ScottSobrietyTransfer.lean` |
| Lemma 4.3: Sobriety of $\Sigma\Gamma(U \cap V)$ for locally closed $U \cap V$ | `quasiSober_gamma_inter` | `Papers/arxiv_2609_39246/ScottSobrietyTransfer.lean` |
| Lemma 4.4: $\Sigma(P \times Q) = \Sigma P \times \Sigma Q$ for countably many non-principal ideals | `scott_prod_eq_prod_of_countable_nonPrincipalIdeals` | `Papers/arxiv_2609_39246/CountableIdealProduct.lean` |
| Lemma 4.5: $\sigma(\Gamma P) = \upsilon(\Gamma P)$ from finite power Scott-product compatibility | `scott_gamma_eq_upper_gamma` | `Papers/arxiv_2609_39246/CountableIdealProduct.lean` |
| Lemma 4.6: Sobriety of $(P, \upsilon(P))$ via suprema of irreducible sets | `quasiSober_withUpper_iff_forall_isIrreducible_exists_isLUB`, `quasiSober_gamma_of_countable_nonPrincipalIdeals` | `Papers/arxiv_2609_39246/CountableIdealProduct.lean` |
| Lemma 4.7: Non-principal directed suprema in $C_0$ above $P_{r_s}$ | `coreSet_isLUB_eq_coreTop_of_coreSlice_le` | `Papers/arxiv_2609_39246/CoreTreeSetup.lean` |
| Lemma 4.8: Sobriety of $\Sigma\Gamma C_0$ | `quasiSober_gamma_coreSet` | `Papers/arxiv_2609_39246/CoreTreeSobriety.lean` |
| Theorem 4.9: Sobriety of $\Sigma\Gamma P_1$ | `quasiSober_gamma_dcpoP1` | `Papers/arxiv_2609_39246/FactorP1Sobriety.lean` |
| Lemma 4.10: Downward closure in $P_1$ and sobriety of $\Sigma\Gamma W$ for $W \in \Gamma B_{\le n}$ | `isClosed_withScott_downwardClosureP1`, `isOpen_scott_baseImg_downwardClosureP1`, `quasiSober_gamma_subtype_leLevel` | `Papers/arxiv_2609_39246/FactorP2Sobriety.lean`, `Papers/arxiv_2609_39246/FactorP1Sobriety.lean` |
| Theorem 4.11: Sobriety of $\Sigma\Gamma P_2$ | `quasiSober_gamma_dcpoP2` | `Papers/arxiv_2609_39246/FactorP1Sobriety.lean` |
| Lemma 4.12: Irreducibility of diagonal downward closure $\Phi \subseteq P_1 \times P_2$ | `isIrreducible_diagClosed_and_isClosed` | `Papers/arxiv_2609_39246/DiagonalIrreducibleProduct.lean` |
| Theorem 4.13: Non-sobriety of $\Sigma(\Gamma P_1 \times \Gamma P_2)$ | `not_quasiSober_withScott_prod_gamma` | `Papers/arxiv_2609_39246/DiagonalIrreducibleProduct.lean` |
| Introduction: Co-frames $A, B$ with $\Sigma A, \Sigma B$ sober and $\Sigma(A \times B)$ non-sober | `exists_coframe_quasiSober_not_prod_quasiSober` | `Papers/arxiv_2609_39246/FactorP1Sobriety.lean` |

## Module Map

- `Papers/arxiv_2609_39246.lean`: Root umbrella module re-exporting the entire formalization.
- `Papers/arxiv_2609_39246/Construction.lean`: Construction of $M$, $\Delta$, $L$, $B$, $P_1$, and $P_2$, order characterizations, directed completeness (`Order.IsDirectedComplete`), and maximal element characterizations.
- `Papers/arxiv_2609_39246/ScottSobrietyTransfer.lean`: General Scott-topology lemmas on $\Gamma P = \mathrm{Closeds}(\Sigma P)$, Lemmas 4.1–4.3, and order-isomorphism transport of sobriety.
- `Papers/arxiv_2609_39246/CountableIdealProduct.lean`: Non-principal ideals and Lemmas 4.4–4.6 connecting countable ideal spaces to sobriety of $\Sigma\Gamma P$.
- `Papers/arxiv_2609_39246/CoreTreeSetup.lean`: The tree subdcpo $C_0 \subseteq P_1$, slice partitions, countability, and Lemma 4.7.
- `Papers/arxiv_2609_39246/GammaSupportReduction.lean`: Union-support reduction and open/closed retractions on $\Gamma P$ supporting Lemma 4.8 and Subclaim 4.5.
- `Papers/arxiv_2609_39246/CoreTreeSobriety.lean`: Claims 1–13 establishing Lemma 4.8 ($\Sigma\Gamma C_0$ is sober).
- `Papers/arxiv_2609_39246/FactorP2Claims.lean`: Level-truncation infrastructure and Claims 1–4 and 6–8 for $\Sigma\Gamma P_2$.
- `Papers/arxiv_2609_39246/FactorP2Sobriety.lean`: Lemma 4.10 and conditional proof of Theorem 4.11 from Theorem 4.9.
- `Papers/arxiv_2609_39246/FactorP1Decomposition.lean`: Subclaims 4.1–4.3 in the proof of Theorem 4.9 (openness, pairwise incomparability, and density of $\bigcup_{k=0}^{n_0} O_k$).
- `Papers/arxiv_2609_39246/FactorP1CoreEmbedding.lean`: Subclaim 4.4 (Facts 1–5) embedding $\bigcup_{k=0}^{n_0} O_k$ order-isomorphically as a locally closed subset of $C_0$.
- `Papers/arxiv_2609_39246/DiagonalIrreducibleProduct.lean`: Lemma 4.12 and Theorem 4.13 showing $\Sigma(\Gamma P_1 \times \Gamma P_2)$ is not sober.
- `Papers/arxiv_2609_39246/FactorP1Sobriety.lean`: Subclaim 4.5, Theorem 4.9, unconditional Lemma 4.10 and Theorem 4.11, and the main co-frame counterexample theorem.
