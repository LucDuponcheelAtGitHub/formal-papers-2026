# Finite-codimensional subspaces of Daugavet spaces: projection constants and minimal projections

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tomasz Kania and Grzegorz Lewicki, *Finite-codimensional subspaces of Daugavet spaces: projection constants and minimal projections* (`arXiv:2604.10771`, v1), verified unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Finite-codimensional subspaces of Daugavet spaces: projection constants and minimal projections*
- **Author(s)**: Tomasz Kania, Grzegorz Lewicki
- **Copyright**: Copyright © 2026 Tomasz Kania, Grzegorz Lewicki (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.10771 (`arXiv:2604.10771v1`, v1); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, propositions, lemmas, theorems, examples, and corollaries of `arXiv:2604.10771` (v1) unconditionally under standard Lean axioms:

- **Daugavet duality and codimension/hyperplane characterizations (Sections 1–3)**: Over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, for any Banach space $X$ with the Daugavet property and any finite-dimensional subspace $W = \operatorname{span}\{f_1, \dots, f_n\} \subset X^*$, the pre-annihilator $Y = \bigcap_{j=1}^n \ker f_j$ satisfies $\lambda(Y, X) = 1 + \lambda(W, X^*)$, with minimal projections $X \to Y$ in bijection via $Q = (\mathrm{Id}_X - P)^*$ with weak$^*$-continuous minimal projections $X^* \to W$ (`Theorem 1.1`, `Theorem 3.1`). Consequently, $2 \le \lambda(Y, X) \le 1 + \sqrt{n}$ when $\operatorname{codim} Y = n \ge 1$ (`Corollary 3.2`), every hyperplane $\ker f$ ($f \ne 0$) has $\lambda(\ker f, X) = 2$ and admits a minimal projection iff $f$ attains its norm (`Corollary 3.3`), with concrete non-attaining hyperplanes in $C([0, 1], \mathbb{K})$ and $L^1([0, 1], \mathbb{K})$ (`Example 3.4`) and annihilator transfer in $C([0, 1], \mathbb{K})$ (`Corollary 3.5`).
- **Piecewise-constant transfer principle (Section 4)**: Over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, for any duplication-stable subspace $V \subset \ell_1^N(\mathbb{K})$ of dimension $n \ge 2$, its piecewise-constant copy $\mathscr{V} \subset L^1([0, 1]) \subset M([0, 1]) = C([0, 1], \mathbb{K})^*$ satisfies $\lambda(\mathscr{V}, L^1([0, 1])) = \lambda(\mathscr{V}, M([0, 1])) = \lambda(V, \ell_1^N)$, admits a unique minimal projection in $L^1([0, 1])$, and admits no weak$^*$-continuous minimal projection in $M([0, 1])$ (`Lemma 4.3`, `Theorem 4.4`).
- **Explicit non-attaining families in real $C([0, 1])$ (Section 5 and Theorem 1.2)**: Over $\mathbb{R}$, explicit constructions and Chalmers–Lewicki / Lewicki–Prophet extremality and uniqueness proofs establish duplication stability of the two-dimensional regular symmetric spaces $V_{a,b} \subset \ell_1^8(\mathbb{R})$ ($a > b > 0$) and the even-dimensional regular symmetric spaces $V_{n,a} \subset \ell_1^{2n!2^n}(\mathbb{R})$ (even $n \ge 4$, $a \ge 0$) (`Proposition 5.1`), yielding non-attaining codimension-$2$ subspaces for every $\Lambda \in (2, (3 + \sqrt{2})/2]$ (`Theorem 5.2`), Rademacher expectation formulas and Stirling asymptotics $\beta_n \sim \sqrt{2n/\pi}$ (`Lemma 5.3`), non-attaining codimension-$n$ subspaces for every even $n \ge 4$ and $\Lambda \in (2, 1 + \beta_n]$ (`Theorem 5.4`), and non-attaining finite-codimensional subspaces for every $\Lambda \in [2, \infty)$ (`Corollaries 5.5–5.6`, `Theorem 1.2`).

## Section-to-Module Map

| Source section / item | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 2 (Proposition 2.1) | `Papers/arxiv_2604_10771/Preliminaries.lean` | `isMinimalProjection`, `isWeakStarContinuous`, `weakStarProjectionConstant`, `weakStarProjectionConstant_eq_relativeProjectionConstant` |
| Section 4 (Definition 4.2) | `Papers/arxiv_2604_10771/Duplication.lean` | `duplicationIsometry`, `duplicationRetraction`, `duplicationBlockAverage`, `duplicatedSubspace`, `isDuplicationStable` |
| Sections 1–3 (Lemma 2.2, Theorem 3.1, Corollary 3.2, Corollary 3.3, Example 3.4, Corollary 3.5) | `Papers/arxiv_2604_10771/DaugavetDuality.lean` | `isWeakStarContinuous_regularSubmodule_iff_basis`, `relativeProjectionConstant_commonKer`, `exists_isMinimalProjection_commonKer_iff`, `relativeProjectionConstant_bounds_of_finrank_quotient`, `relativeProjectionConstant_ker_eq_two`, `exists_isMinimalProjection_ker_iff`, `diracSeriesFunctional`, `linearWeightFunctional` |
| Section 4 (Definition 4.1, Lemma 4.3) | `Papers/arxiv_2604_10771/PiecewiseCopy.lean` | `partitionInterval`, `piecewiseEmbedLp`, `avgProjLp`, `measProjLp`, `piecewiseCopyLp`, `piecewiseCopyMeas`, `piecewiseCopyDual`, `dense_iUnion_piecewiseSubspaceLp` |
| Section 4 (Theorem 4.4) | `Papers/arxiv_2604_10771/PiecewiseTransfer.lean` | `relativeProjectionConstant_piecewiseCopyLp`, `relativeProjectionConstant_piecewiseCopyDual`, `existsUnique_isMinimalProjection_piecewiseCopyLp`, `not_exists_isWeakStarMinimalProjection_piecewiseCopyDual` |
| Section 5 (Proposition 5.1) | `Papers/arxiv_2604_10771/RegularSymmetricCombinatorics.lean`, `Papers/arxiv_2604_10771/RegularSymmetricTwoDim.lean`, `Papers/arxiv_2604_10771/RegularSymmetricRaw.lean`, `Papers/arxiv_2604_10771/RegularSymmetric.lean` | `evenCombConst`, `rhoN`, `regSymmTwoDim`, `exists_regSymmTwoDim`, `regSymmEvenDim`, `exists_regSymmEvenDim`, `proposition_5_1` |
| Sections 1 & 5 (Theorem 1.1, Theorem 1.2, Theorem 5.2, Lemma 5.3, Theorem 5.4, Corollary 5.5, Corollary 5.6) | `Papers/arxiv_2604_10771/NonAttainingFamilies.lean` | `exists_codim_two_nonAttaining_continuousMap_unitInterval`, `rademacherAbsSumExpectation`, `tendsto_rademacherAbsSumExpectation_div_sqrt`, `exists_even_codim_nonAttaining_continuousMap_unitInterval`, `exists_finiteCodim_nonAttaining_of_two_lt`, `exists_finiteCodim_nonAttaining`, `intro_daugavet_duality` |
| Umbrella export | `Papers/arxiv_2604_10771.lean` | Re-exports all paper modules |
