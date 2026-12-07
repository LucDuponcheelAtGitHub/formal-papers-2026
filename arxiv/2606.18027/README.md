# Restricted Partition Functions and Additive Complements

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yuchen Ding, *Restricted partition functions and additive complements*
(`arXiv:2606.18027`).

## Source & Attribution

- **Title**: *Restricted partition functions and additive complements*
- **Author(s)**: Yuchen Ding
- **Copyright**: Copyright © 2026 Yuchen Ding (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.18027 (`arXiv:2606.18027v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, propositions, theorems, and corollaries in the preprint (`arXiv:2606.18027`),
including the cited 1972 additive-complement result of Ruzsa, are proved in Lean with standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero additional axioms:

1. **Canfield–Wilf restricted partition functions and polynomial growth**: for subsets
   $\mathcal{A}, \mathcal{M} \subseteq \mathbb{N}_{\ge 1}$ and $n \ge 1$, the restricted partition
   function $p(n, \mathcal{A}, \mathcal{M})$ counts finitely supported multiplicity representations
   $n = \sum_{a \in \mathcal{A}} m_a a$ with $m_a \in \mathcal{M} \cup \{0\}$, and has polynomial
   growth when $p(n, \mathcal{A}, \mathcal{M}) \le n^c$ for some $c > 0$ and all sufficiently large
   $n$.
2. **Complete additive complements and dyadic partition functions (Theorem 1)**: if
   $\mathscr{B}, \mathscr{S} \subseteq \mathbb{N}_0$ satisfy $\mathscr{B} + \mathscr{S} =
   \mathbb{N}_0$ and $\mathscr{B}(x)\mathscr{S}(x) \ll x$, then for
   $\mathcal{A} = \{2^b : b \in \mathscr{B}\}$ and $\mathcal{M} = \{\sum_{d \in \mathcal{D}} 2^d:
   \mathcal{D} \subseteq \mathscr{S},\; 0 < |\mathcal{D}| < \infty\}$, one has
   $p(n, \mathcal{A}, \mathcal{M}) > 0$ for every $n \ge 1$ and $p(\cdot, \mathcal{A}, \mathcal{M})$
   has polynomial growth.
3. **Ruzsa's additive complement of powers of two (Proposition 1)**: using the primitive-root
   property of $2$ modulo $3^r$ for all $r \ge 1$, there exists a subset
   $\mathcal{S} \subseteq \mathbb{N}_{\ge 1}$ with $\mathcal{S}(x) \ll x / \log x$ such that every
   sufficiently large integer has the form $2^k + s$ ($k \ge 1$, $s \in \mathcal{S}$).
4. **Affirmative resolution of the Dai–Chen question (Question 1 and Corollary 1)**: adjoining
   finitely many small integers to Ruzsa's set produces an infinite complete additive complement to
   $\mathcal{B} = \{0\} \cup \{2^k : k \ge 0\}$ satisfying $\mathcal{B}(x)\mathcal{S}(x) \ll x$, so
   the doubly exponential sequence $\mathcal{A} = \{2^b : b \in \mathcal{B}\} = \{a_n\}_{n=1}^\infty$
   ($a_1 = 1$, $a_n = 2^{2^{n-2}}$ for $n \ge 2$) satisfies
   $(\log a_{n+1} - \log a_n) / \log n \to +\infty$, $p(n, \mathcal{A}, \mathcal{M}) > 0$ for all
   $n \ge 1$, and polynomial growth of $p(\cdot, \mathcal{A}, \mathcal{M})$.

## Module Overview

| Source section / result | Module | Key declarations |
|:--- |:--- |:--- |
| Introduction and Question 1 | `Papers/arxiv_2606_18027/PartitionComplement.lean` | `restrictedPartitionSet`, `restrictedPartitionCount`, `HasPolynomialGrowth`, `DaiChenQuestion` |
| Theorem 1 | `Papers/arxiv_2606_18027/PartitionComplement.lean` | `IsCompleteAdditiveComplement`, `twoPowSet`, `dyadicSubsetSumSet`, `restrictedPartitionCount_pos_and_hasPolynomialGrowth_of_completeAdditiveComplement` |
| Proposition 1 (Ruzsa 1972) and base-set completion | `Papers/arxiv_2606_18027/RuzsaComplement.lean` | `ruzsaTwoPowComplement`, `exists_two_pow_add_mem_ruzsaTwoPowComplement`, `isBigO_realCount_ruzsaTwoPowComplement`, `ruzsa_two_pow_additive_complement`, `zeroUnionTwoPow`, `exists_complete_complement_zeroUnionTwoPow` |
| Abstract and Corollary 1 | `Papers/arxiv_2606_18027/DaiChenQuestion.lean` | `dingPartSet`, `nth_dingPartSet_zero`, `nth_dingPartSet_sub_one`, `tendsto_log_nth_dingPartSet_one_indexed`, `exists_lacunary_restrictedPartitionCount_pos_all_and_polynomialGrowth`, `daiChenQuestion_affirmative` |
| Umbrella export | `Papers/arxiv_2606_18027.lean` | Re-exports all paper modules under `Papers.arxiv_2606_18027` |
