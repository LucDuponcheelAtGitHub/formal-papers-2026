# A Very Ample Lattice Polytope with a Non-Unimodal $h^*$-Vector (`arXiv:2608.21507`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A very ample lattice polytope with a non-unimodal $h^*$-vector*
- **Author(s)**: Johannes Hofscheier, Vadym Kurylenko, Benjamin Nill
- **Copyright**: Copyright © 2026 Johannes Hofscheier, Vadym Kurylenko, Benjamin Nill (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.21507 (`arXiv:2608.21507v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This repository directory formalizes the mathematical definitions, propositions, theorems, remarks, and open problems of `arXiv:2608.21507` in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- Every proved mathematical result in `arXiv:2608.21507` (Proposition 1.2, Theorem 1.3, the negative answers to Ferroni–Higashitani Question 3.9 and Balletti Question 5.1(b), and the remark on the parameter family $a \in \{332, \dots, 338\}$) is proved unconditionally under standard Lean axioms, including the cited Lasoń–Michałek properties of the segmental fibration $Q_a = \mathcal{P}_{15, a}$ (very ampleness for $a \ge 1$ and failure of the integer decomposition property for $a \ge 17$).
- Conjecture 1.1 (the open IDP unimodality conjecture, `LatticePolytope.IDPUnimodalityConjecture`) and Question 1.4 (existence of a $d$-dimensional very ample lattice polytope whose $h^*$-vector violates unimodality at an index $i > d / 2$, `Papers.arxiv_2608_21507.VeryAmpleUpperHalfNonUnimodalQuestion`) are formalized as explicit `Prop` definitions.
- Figure 1 (`fig:example`) is a plot of the $h^*$-vector whose exact entries $h^*_{25}, h^*_{26}, h^*_{27}$ are verified in Theorem 1.3.

## Module Structure

- `Papers/arxiv_2608_21507.lean`: root export module importing all paper modules.
- `Papers/arxiv_2608_21507/CycleEdgePolytope.lean`: the $29$-dimensional edge polytope $B = P_{C_{30}} \subset \mathbb{R}^{30}$ of the $30$-cycle, alternating prefix coordinates, canonical tuple uniqueness, and exact Ehrhart polynomial $\mathrm{ehr}_B(k) = \binom{k+29}{29} - \binom{k+14}{29}$.
- `Papers/arxiv_2608_21507/SegFibrationQ.lean`: the segmental fibration $Q_a = \mathcal{P}_{15, a} \subset \mathbb{R}^{31}$ ($Q = \mathcal{P}_{15, 332}$), affine dimension $29$, $60$ extreme points, very ampleness for $a \ge 1$, and failure of IDP for $a \ge 17$.
- `Papers/arxiv_2608_21507/HStarPolyQ.lean`: exact Ehrhart polynomial $\mathrm{ehr}_{Q_a}(k) = (k + 1)\bigl(\binom{k+29}{29} - \binom{k+14}{29}\bigr) + a \binom{k+14}{29}$, rational Ehrhart series, $h^*$-polynomial $1 + 30 \sum_{j=1}^{14} t^j + (14 + a) t^{15}$, and Proposition 1.2.
- `Papers/arxiv_2608_21507/MainTheorem.lean`: extreme points of Cartesian products, exact $h^*$-coefficients of $Q_a \times Q_a$, Theorem 1.3 for $Q \times Q$, non-unimodality across $a \in \{332, \dots, 338\}$, unimodality of $h^*(Q)$, negative answers to Ferroni–Higashitani Question 3.9 and Balletti Question 5.1(b), and Question 1.4.

## Correspondence with Source Paper (`main.tex`)

| Paper item (`main.tex`) | Lean declaration (`namespace Papers.arxiv_2608_21507`) |
|:--- |:--- |
| Conjecture 1.1 (`\label{unimodality}`, lines 145–147) | `LatticePolytope.IDPUnimodalityConjecture` |
| Ferroni–Higashitani Question 3.9 (lines 150–151) | `not_forall_isVeryAmple_hasUnimodalHStar` |
| Polytope $Q = \mathcal{P}_{15, 332}$ (lines 159–171) | `cycleEdgePolytope`, `segFibration`, `polytopeQ` |
| Proposition 1.2 (`\label{prop}`, lines 172–188) | `proposition_1_2` (`affineDim_segFibration`, `card_extremePoints_segFibration`, `isVeryAmple_segFibration`, `not_hasIDP_segFibration`, `hStarPoly_segFibration`) |
| Theorem 1.3 (`\label{thm:main}`, lines 192–208) | `theorem_1_3` (`hStar_prod_polytopeQ_coeff_25`, `hStar_prod_polytopeQ_coeff_26`, `hStar_prod_polytopeQ_coeff_27`, `not_hasUnimodalHStar_prod_polytopeQ`) |
| Remark on $a \in \{332, \dots, 338\}$ (line 210) | `not_hasUnimodalHStar_prod_segFibration_Icc` |
| Balletti Question 5.1(b) (lines 107, 212) | `hasUnimodalHStar_polytopeQ`, `not_forall_prodPolytope_isVeryAmple_hasUnimodalHStar` |
| Question 1.4 (lines 214–216) | `VeryAmpleUpperHalfNonUnimodalQuestion` |
