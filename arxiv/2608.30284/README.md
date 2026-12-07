# Formalization of *A Note on the Converse Sendov Problem* (`arXiv:2608.30284`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All main results of the preprint—Theorem 1 (sharp even and odd converse Sendov bounds, monotonicity and comparison properties, the converse Sendov radius formula $R_n(r)$, and complete equality characterizations on $(0, 1)$, at $r = 0$, and at $r = 1$) and Proposition 2 (the geometric-median upper bound, exact equality characterization into equidistant centered or two-cluster configurations, and containment of degenerate two-cluster cases)—are formalized directly in `namespace Papers.arxiv_2608_30284` without material divergences from the source paper.

A few routine Lean 4 formalization conventions are used throughout:

- The zero set $Z(p)$ is represented by Mathlib's `Polynomial.rootSet ℂ` (with multiplicities tracked by `Polynomial.roots` and `Polynomial.rootMultiplicity`), and $\mathrm{dist}(w, Z(p))$ is represented by `Metric.infDist w (p.rootSet ℂ)`.
- The supremum defining $R_n(r)$ is stated over monic polynomials in `converseSendovRadiusSet`, with equivalence to the paper's root-tuple formulation $p(z) = c \prod_{j=1}^n (z - z_j)$ ($c \neq 0$) proved in `converseSendovRadiusSet_eq_tuple`.
- In Theorem 1, the equality characterizations for $r \in (0, 1)$ are stated at $w = r$ as in the paper, with the rotational reduction from an arbitrary critical point $w$ of modulus $r$ formalized via `rotatePoly`.

## Source & Attribution

- **Title**: *A Note on the Converse Sendov Problem*
- **Authors**: Dragomir Grozev, Nikolai Nikolov
- **Copyright**: Copyright © 2026 Dragomir Grozev and Nikolai Nikolov (retained by the authors under CC BY 4.0)
- **Source**: [https://arxiv.org/abs/2608.30284](https://arxiv.org/abs/2608.30284) (`arXiv:2608.30284v1` v1, `math.CV`, dated 2026-08-31; LaTeX source in `Sendov_converse_problem.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work and this formalization are provided as-is, without warranties of any kind (see Section 5 of CC BY 4.0, [https://creativecommons.org/licenses/by/4.0/legalcode#s5](https://creativecommons.org/licenses/by/4.0/legalcode#s5)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2608_30284.lean` and `Papers/arxiv_2608_30284/*.lean`) together with `README.md` is an AI-generated formalization adapted from the source preprint, translating and formalizing its mathematical definitions, theorems, and proofs in Lean 4.
- **Non-Endorsement**: No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete formalization of *A Note on the Converse Sendov Problem* (`arXiv:2608.30284` v1, 2026-08-31 submission) in Lean 4 using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Every definition, inequality, extremal configuration, equality characterization, and geometric proposition from the compiled paper is formalized over Mathlib's `Polynomial ℂ`, `Polynomial.rootSet`, `Metric.closedBall`, and `Metric.infDist`:

- **Converse Sendov radius** $R_n(r)$: defined via supremum over degree-$n$ polynomials with zeros in the closed unit disk and a critical point $w$ with $|w| = r$, proved equal to $E(r) = \sqrt{1 - r^2}$ for even $n \ge 2$ and to $O_n(r) = (1 + r)\sqrt{\frac{(n - 1)(1 - r)}{(n - 1) + (n + 1)r}}$ for odd $n \ge 3$.
- **Theorem 1**: sharp upper bounds $\mathrm{dist}(w, Z(p)) \le E(r)$ (even $n$) and $\mathrm{dist}(w, Z(p)) \le O_n(r)$ (odd $n$), strict monotonicity and comparison $O_n < E$ on $(0, 1)$, and complete equality characterizations for $r \in (0, 1)$ (at $w = r$), $r = 0$, and $r = 1$.
- **Proposition 2**: the geometric-median bound $\mathrm{dist}(w, Z(p)) \le \frac{1}{n} \min_{a \in \mathbb{C}} \sum_{j=1}^n |z_j - a|$ for arbitrary degree-$n$ complex polynomials ($n \ge 2$), complete characterization of equality into equidistant centered zeros or two-cluster polynomials, and the inclusion of degenerate two-cluster cases.

## Module Structure & Source Correspondence

| Module | Contents & Source Correspondence |
|:--- |:--- |
| [`Papers/arxiv_2608_30284.lean`](Papers/arxiv_2608_30284/) | Umbrella module re-exporting all submodules |
| [`Defs.lean`](Papers/arxiv_2608_30284/Defs.lean) | $E(r)$, $O_n(r)$, monotonicity and comparison properties, $R_n(r)$ (`converseSendovRadius`), extremal polynomials, Gauss–Lucas and rotation lemmas, and geometric-median functionals `sumDist` / `minSumDist` |
| [`GeometricMedian.lean`](Papers/arxiv_2608_30284/GeometricMedian.lean) | Section 2 and Proposition 2 (equations (3) and (4)), Case (i)/(ii) equivalence, containment remark, and non-vacuity witnesses |
| [`EvenAndBoundary.lean`](Papers/arxiv_2608_30284/EvenAndBoundary.lean) | Section 3 ($r = 0$, $r = 1$), Sofi–Shah inequality, fractional inversion (equations (5)–(6)), even-degree bound (equation (1)), equality characterization, and $R_n(r) = E(r)$ |
| [`OddDegree.lean`](Papers/arxiv_2608_30284/OddDegree.lean) | Section 3 (odd $n = 2m + 1$): chord-circle envelope $F(y)$, slope bound (equation (7)), extremal sum bound (equation (8)), odd-degree bound (equation (2)), equality characterization, and $R_n(r) = O_n(r)$ |
| [`Theorem.lean`](Papers/arxiv_2608_30284/Theorem.lean) | Unified statements `converseSendov_theorem1`, `converseSendov_proposition2`, `converseSendovRadius_eq`, `converseSendov_bounds_properties`, and concrete witnesses for $n = 2, 3$, $r = 0$, and $r = 1$ |
