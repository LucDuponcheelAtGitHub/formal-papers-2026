# Formalization of *On the problem of large gcd for disjoint residue classes*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On the problem of large gcd for disjoint residue classes*
- **Author(s)**: Jan Fornal, Yu-Chen Sun
- **Copyright**: Copyright © 2026 Jan Fornal, Yu-Chen Sun (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.24655 (`arXiv:2607.24655v1`); arXiv math.CO (2026), staged 2026-07-27 source
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization verifies all main theorems, propositions, lemmas, and corollaries of `arXiv:2607.24655` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no custom axioms:

- **Unconditional results (standard Lean axioms)**:
  - **Theorem 1.1** (`gcd_lower_bound`, `gcd_lower_bound_rpow`): for any family of $k \ge 2$ pairwise disjoint integer congruence classes $a_i \pmod{m_i}$ ($m_i > 0$), $\max_{i < j} \gcd(m_i, m_j) \gg k \exp(-(2 + o(1))\sqrt{\log k / \log \log k}) \ge k^{1 - o(1)}$.
  - **Section 1 Corollary (general case)** (`disjoint_moduli_gcd_corollary`): for any family $\mathcal{Q}_x \subseteq [1, x] \cap \mathbb{N}$ of disjoint moduli with $|\mathcal{Q}_x| = x L(x)^{-1 + o(1)}$, there exist distinct $q = gu, q' = gv \in \mathcal{Q}_x$ with $\gcd(u, v) = 1$, $g \ge x L(x)^{-1 + o(1)}$, and $\max\{u, v\} \le L(x)^{1 + o(1)}$.
  - **Proposition 2.1** (`sieve_theoretic_partition`): existence of a multiscale partition $[1, d] = \bigsqcup_i C_i$ with $|\mathcal{I}| < \exp(o(\sqrt{\log d / \log \log d}))$ and $T_i \le \exp((2 + o(1))\sqrt{\log d / \log \log d})$.
  - **Proposition 2.2** (`weighted_partition_bound`, `weighted_partition_bound_explicit`): $k_i \ll d T_i \log d$ for every partition of $[1, d]$.
  - **Section 3 class-count and multi-moment lemmas** (`card_sievePartition_le`, `exists_tendsto_card_sievePartition_lt`, `card_sievePartition_le_one_add`, `multi_moment_bound`).
  - **Lemma 4.1** (`relative_structural_decomposition`, `relative_structural_decomposition_div`): dichotomy between exceptional sets $S_m, S_n$ of size at most $\omega(n) + 1, \omega(m) + 1$ and the vertex-weight bound $w(v) \ll \min(1, \log d / r)$.
  - **Lemma 5.1** (`mobius_am_qm`): Möbius AM-QM quadratic form nonnegativity via discrete Fourier analysis on `ZMod s`.
- **Conditional extremal-family corollary (standard Lean axioms)**:
  - `disjoint_moduli_extremal_corollary` specializes `disjoint_moduli_gcd_corollary` to extremal disjoint moduli families attaining $|\mathcal{Q}_x| = f(x)$ (`exists_extremal_disjoint_moduli_family`), taking `Int.CongruenceClass.ErdosSteinAsymptoticConjecture` ($f(x) = x L(x)^{-1 + o(1)}$, conjectured by de la Bretèche–Ford–Vandehey [2013] and addressed in Ho's preprint [2026]) as an explicit `Prop` hypothesis.
- **Informal remark**: Section 3 Remark 1 (heuristic comparison with an alternative Hardy–Ramanujan divisor-count partition) is informal commentary and is not formalized as a Lean theorem.

Shared definitions for congruence classes, disjoint moduli sets, the Erdős–Stein scale $L(x)$, the extremal count $f(x)$, `ErdosSteinAsymptoticConjecture`, and `SunDisjointCongruenceConjecture` live in `PaperLib.Data.Int.CoveringSystem` and `PaperLib.Data.Int.DisjointCongruence`.

## Module Overview

| Source section | Lean module | Main declarations |
|:--- |:--- |:--- |
| Shared foundations | `PaperLib/Data/Int/DisjointCongruence.lean` | `erdosSteinScale`, `IsDisjointModuliSet`, `erdosSteinMaxCount`, `ErdosSteinAsymptoticConjecture`, `SunDisjointCongruenceConjecture` |
| Section 2 (setup & double counting) | `Papers/arxiv_2607_24655/Defs.lean` | `maxPairwiseGcd`, `divisibleVertices`, `maximalDivisorVertices`, `vertexWeight`, `vertexWeightAt`, `partitionTi`, `partitionKi`, `exampleFamily` |
| Section 3 (multiscale boxes & Rankin trick) | `Papers/arxiv_2607_24655/SieveMultiMoment.lean` | `sievePartition`, `card_sievePartition_le`, `exists_tendsto_card_sievePartition_lt`, `multi_moment_bound`, `sum_prime_inv_mul_log_tail_le` |
| Section 4 (key structural lemma) | `Papers/arxiv_2607_24655/StructuralLemma.lean` | `exceptionalSetFor`, `card_exceptionalSetFor_le`, `coprime_edgeQuot_of_ne`, `relative_structural_decomposition` |
| Section 3 (Proposition 2.1) | `Papers/arxiv_2607_24655/SievePartition.lean` | `optZ`, `sum_divisors_sieveClass_le`, `sievePartition_partitionTi_le`, `sieve_theoretic_partition` |
| Section 5 (Lemma 5.1 & Proposition 2.2) | `Papers/arxiv_2607_24655/WeightedEstimate.lean` | `mobius_am_qm`, `weightedGcdSum`, `partitionKi_sq_le_weightedGcdSum`, `weightedGcdSum_le`, `weighted_partition_bound` |
| Section 1 & Section 2 (Theorem 1.1 & Corollary) | `Papers/arxiv_2607_24655/MainTheorem.lean` | `card_sievePartition_le_one_add`, `gcd_lower_bound`, `gcd_lower_bound_rpow`, `disjoint_moduli_gcd_corollary`, `exists_extremal_disjoint_moduli_family`, `disjoint_moduli_extremal_corollary` |
| Umbrella export | `Papers/arxiv_2607_24655.lean` | Re-exports all paper modules |
