# The 2-Domination Number and the Upper Median Degree: A Proof of Graffiti.pc Conjecture 387

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2607.27246v1` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *The 2-Domination Number and the Upper Median Degree: A Proof of Graffiti.pc Conjecture 387*
- **Author**: Jun Qing (Independent Researcher)
- **Copyright**: Copyright © 2026 Jun Qing, retained under the license below.
- **Source**: [https://arxiv.org/abs/2607.27246](https://arxiv.org/abs/2607.27246) (formalized version: `arXiv:2607.27246v1`, July 2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — canonical deed: [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/); full legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work is provided "as-is" without warranties or representations of any kind, as set forth in Section 5 of the Creative Commons Attribution 4.0 International Public License ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2607_27246.lean` and `Papers/arxiv_2607_27246/*.lean`), together with `README.md`, constitute an AI-generated formalization adapted from `arXiv:2607.27246v1` by translating and proving its mathematical definitions, lemmas, theorems, and remarks in Lean 4 on top of Mathlib. No endorsement by, or affiliation with, the original author is implied.

## Mathematical Scope

This formalization covers all definitions, lemmas, theorems, and remarks of `arXiv:2607.27246v1`
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with
zero unformalized sections, zero open-conjecture assumptions, and zero external axiom pillars:

- **2-Domination and the Upper Median Degree**: For a finite simple graph $G = (V, E)$ of order
  $n = |V|$, $\gamma_2(G)$ (`G.multiDominationNumber 2`) is the minimum cardinality of a subset
  $D \subseteq V$ in which every vertex $u \in V \setminus D$ has at least two neighbors in $D$, and
  $m(G)$ (`G.upperMedianDegree`) is the upper median $d_{\lfloor n/2 \rfloor}$ of the nondecreasing
  degree sequence $d_0 \le d_1 \le \cdots \le d_{n-1}$ (1-indexed $d_{\lfloor n/2 \rfloor + 1}$).
- **Polynomial Lemma (Section 2, Lemma 2)**: Given a finite set $B$, pairwise distinct real numbers
  $(a_z)_{z \in B}$, and $t$-element subsets $A_1, \dots, A_r \subseteq B$ whose monic nodal
  polynomials $p_i(X) = \prod_{z \in A_i} (X - a_z)$ form a minimally linearly dependent indexed
  family over $\mathbb{R}$, the intersection $P = \bigcap_{i=1}^r A_i$ of size $s = |P|$ satisfies
  $2 \le r \le t + 2$, every element of $B \setminus P$ belongs to at most $r - 2$ of the sets
  $A_1, \dots, A_r$, and $s \le t + 2 - r$.
- **Main Theorem (Section 1, Theorem 1; Section 3)**: Every nonempty finite simple graph $G$ of
  order $n$ satisfies
  $$\gamma_2(G) \le n - m(G) + 1,$$
  resolving Graffiti.pc Conjecture 387 without assuming connectedness.
- **Sharpness and Disconnectedness Remarks (Section 3, Remarks 3–4)**: Equality holds for every
  complete graph $K_n$ with $n \ge 2$ ($m(K_n) = n - 1$, $\gamma_2(K_n) = 2$), for the disconnected
  graphs $K_2 \oplus K_n$ ($n \ge 2$), and for the connected non-complete 6-vertex 3-sun graph
  (which lies in the nodal-polynomial regime $|B| \ge n - m(G) + 1$).

## Section-to-Module Mapping

| Paper Section (`arXiv:2607.27246v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 — Definitions ($k$-domination, relative degree, sorted degree sequence, $m(G)$) | `PaperLib/Combinatorics/Domination/MultiDomination.lean` | `SimpleGraph.IsMultiDominatingSet`, `SimpleGraph.multiDominationNumber`, `SimpleGraph.relDegree`, `SimpleGraph.sortedDegreeSeq`, `SimpleGraph.upperMedianDegree` |
| Section 2 — A polynomial lemma (Lemma 2, minimal linear dependence) | `Papers/arxiv_2607_27246/PolynomialLemma.lean` | `Papers.arxiv_2607_27246.IsMinimalLinearDep`, `Papers.arxiv_2607_27246.nodalPoly`, `Papers.arxiv_2607_27246.nodalPoly_minimalLinearDep_bounds`, `Papers.arxiv_2607_27246.nodalPoly_minimalLinearDep_bounds_field`, `Papers.arxiv_2607_27246.nodalPoly_minimalLinearDep_finset_bounds` |
| Sections 1 & 3 — Main theorem (Theorem 1, Graffiti.pc Conjecture 387) & Remarks 3–4 | `Papers/arxiv_2607_27246/MainTheorem.lean` | `Papers.arxiv_2607_27246.multiDominationNumber_two_le_card_sub_upperMedianDegree_add_one`, `Papers.arxiv_2607_27246.exists_isMultiDominatingSet_two_card_eq`, `Papers.arxiv_2607_27246.Connected.multiDominationNumber_two_le_card_sub_upperMedianDegree_add_one`, `Papers.arxiv_2607_27246.multiDominationNumber_two_top_eq_card_sub_upperMedianDegree_add_one`, `Papers.arxiv_2607_27246.multiDominationNumber_two_sum_top_fin_two_top_eq`, `Papers.arxiv_2607_27246.multiDominationNumber_two_threeSunGraph_eq` |
| Paper Umbrella | `Papers/arxiv_2607_27246.lean` | Re-exports `MainTheorem` and `PolynomialLemma` |

## Formalization Notes

There are no mathematical divergences between `arXiv:2607.27246v1` and this formalization. All
theorems, lemmas, and sharpness remarks are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with all paper-specific declarations scoped inside
`namespace Papers.arxiv_2607_27246` and reusable graph domination definitions factored into
`PaperLib/Combinatorics/Domination/MultiDomination.lean`.

## Related formalizations

- **qscqesze/graffiti-pc-conjecture-387 (Lean 4 formalization by Jun Qing)** ([https://github.com/qscqesze/graffiti-pc-conjecture-387](https://github.com/qscqesze/graffiti-pc-conjecture-387)) — Author's original Lean 4 (Mathlib) formalization accompanying arXiv:2607.27246 (2026; also archived at https://zenodo.org/records/21621226, doi:10.5281/zenodo.21621226); this Lean 4 package is an independent AI-generated formalization from the paper.
