# Arithmetical Structure of Sumset Intersections (`arXiv:2603.14510`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
Diego Marques and Melvyn B. Nathanson, *Arithmetical structure of sumset intersections*.

## Formalization Notes

Source: Diego Marques and Melvyn B. Nathanson, *Arithmetical structure of sumset intersections*,
`arXiv:2603.14510` (`Sumset_intersection_problems-Marques.tex`).

None.

## Source & Attribution

- **Title**: *Arithmetical structure of sumset intersections*
- **Author(s)**: Diego Marques, Melvyn B. Nathanson
- **Copyright**: Copyright © 2026 Diego Marques, Melvyn B. Nathanson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.14510 (`arXiv:2603.14510v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, elementary observations, theorems, and corollaries of the preprint
(`arXiv:2603.14510`, compiled from
`Sumset_intersection_problems-Marques.tex`) are formalized under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s.

## Module Structure

- `Papers/arxiv_2603_14510.lean`: top-level umbrella module re-exporting all paper modules.
- `Papers/arxiv_2603_14510/Defs.lean`: sumset intersection set `sumsetInterSet` ($\mathcal{H}(A_q)$),
  strictly decreasing / asymptotically strictly decreasing / eventually constant sequence
  equivalences, `1 ∈ sumsetInterSet A_q`, eventual constancy criterion, infinite representations
  in $\mathbb{Z}$ for $h \ge 2$, `IsUniformlyBoundedBelow` (and equivalence
  `isUniformlyBoundedBelow_iff_exists_isLeast` with the $\min A_q \ge m_0$ formulation), and
  congruence intervals `congClass`, `congInterval`.
- `Papers/arxiv_2603_14510/FiniteReps.lean`: Section 1 theorems and non-vacuity witnesses:
  - Theorem 1 (`theorem_finiteReps`, `theorem_finiteReps_all`, witness
    `theorem_finiteReps_all_witness`): finite ambient representation counts imply
    $h \in \mathcal{H}(A_q)$.
  - Theorem 2 (`theorem_nonnegative`, `theorem_nonnegative_int`): strictly decreasing sequences of
    nonnegative integers satisfy $\mathcal{H}(A_q) = \mathbb{N}_+$.
  - Theorem 3 (`theorem_boundedBelow`, witness `theorem_boundedBelow_witness`): strictly decreasing
    uniformly bounded-below sequences of integers satisfy $\mathcal{H}(A_q) = \mathbb{N}_+$.
- `Papers/arxiv_2603_14510/ArithmeticalStructure.lean`: Section 2 constructions and theorems:
  - Theorem 4 (`theorem_1`): realization of $\{1\} \cup [h_0, \infty)$ for all $h_0 \ge 3$.
  - Theorem 5 (`theorem_2`, sharper $\{0\}/\emptyset$ piecewise dichotomy `theorem_2_dichotomy`):
    strictly decreasing sequence with empty intersection such that
    $\bigcap_{q=1}^\infty hA_q = \emptyset \iff d \nmid h$ (and equals $\{0\}$ when $d \mid h$) for
    all $d \ge 2$.
  - Corollary 1 (`corollary_1`): realization of $\{h \in \mathbb{N}_+ : d \nmid h\}$ for $d \ge 2$.
  - Corollary 2 (`corollary_2`): for every $h_0 \ge 2$, realization of $\{1, \dots, h_0 - 1\}
    \subseteq \mathcal{H}(A_q)$ with $h_0 \notin \mathcal{H}(A_q)$, and of $\{1, h_0\} \subseteq
    \mathcal{H}(A_q)$ disjoint from $\{2, \dots, h_0 - 1\}$.
