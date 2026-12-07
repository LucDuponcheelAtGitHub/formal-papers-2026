# A Mean Value Property in Powers of the Natural Square

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Paul Jolissaint and Kenichi Takemura, *A Mean Value Property in Powers of the Natural Square* (`arXiv:2609.05551v1`).

## Source & Attribution

- **Title**: *A Mean Value Property in Powers of the Natural Square*
- **Author(s)**: Paul Jolissaint, Kenichi Takemura
- **Copyright**: Copyright © 2026 Paul Jolissaint, Kenichi Takemura (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.05551 (`arXiv:2609.05551v1`); arXiv math.HO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All definitions, intermediate lemmas, propositions, theorems, corollaries, remarks, and concrete matrix computations of `arXiv:2609.05551v1` (`MeanPropertySquaresPJ_v3.tex`) are formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, isolated inside `namespace Papers.arxiv_2609_05551`.

Specifically, the formalization establishes:
1. **Natural square and harmonic matrices** (`HarmonicMatrix.lean`): the $n \times n$ natural square matrix $(\mathbf{A}_n)_{i,j} = n i + j + 1$ (`naturalSquare`), the class of harmonic matrices $M_{i,j} = \alpha i j + \beta i + \gamma j + \delta$ (`IsHarmonic`), closure of harmonic matrices under matrix multiplication (`isHarmonic_mul`) and positive integer powers (`isHarmonic_pow`), and uniqueness and evaluation of the bilinear continuous extension $\widetilde{M}(x, y)$ (`continuousExtension`).
2. **Rotation-orbit sums and concentric square rings** (`RotationOrbit.lean`): the quarter-turn clockwise grid rotation $\rho(i, j) = (j, n - 1 - i)$ (`rotCW`), uniqueness of the center fixed point $(m, m)$ and four-element off-center orbits for odd $n$ (`rotCW_eq_self_iff`, `rotCW_orbit_pairwise_ne`), the rotation-orbit sum identity $M_{i,j} + M_{j, n-1-i} + M_{n-1-i, n-1-j} + M_{n-1-j, i} = 4 M_{m,m}$ (`IsHarmonic.orbitSum_eq`), propagation to all positive integer powers of harmonic matrices (`IsHarmonic.pow_and_orbitSum`) and of $\mathbf{A}_n$ (`naturalSquare_pow_orbitSum`), and the disjoint four-side decomposition of the concentric square ring $C_k$ of cardinality $8k$ (`card_squareRing`) together with the mean-value identity $\frac{1}{8k}\sum_{(i,j)\in C_k} M_{i,j} = M_{m,m}$ (`IsHarmonic.mean_squareRing`).
3. **Continuous extension, rotated squares, and analytic remarks** (`ContinuousExtension.lean`): the mean-value property of $\widetilde{M}$ at the four vertices $(m + p, m + q), (m - q, m + p), (m - p, m - q), (m + q, m - p)$ of an arbitrarily oriented square of side length $\sqrt{2(p^2 + q^2)}$ centered at $(m, m)$ (`continuousExtension_rot_mean`, `rotatedSquare_sideLength`), the virtual-center orbit-sum identity for even $n$ (`continuousExtension_grid_orbitSum`), classical harmonicity $\Delta \widetilde{M} = 0$ (`bilinPoly_laplacian_eq_zero`), polar-coordinate quarter-turn cancellation (`bilinPoly_polar_four_sum`), the classical harmonic counterexample $f(x, y) = x^4 - 6 x^2 y^2 + y^4$ (`harmonicCounterexample_laplacian`, `harmonicCounterexample_four_vertex_mean_ne`), and explicit verifications for $\mathbf{A}_3$, $\mathbf{A}_3^2$, and $\mathbf{A}_5$.

## Module Map

| Source section (`MeanPropertySquaresPJ_v3.tex`) | Lean module | Main formalized content |
|:--- |:--- |:--- |
| Section 2 (entry formula), Section 3, Section 4 | [`HarmonicMatrix.lean`](Papers/arxiv_2609_05551/HarmonicMatrix.lean) | `naturalSquare`, `bilinPoly`, `IsHarmonic`, `isHarmonic_naturalSquare`, `isHarmonic_mul`, `isHarmonic_pow`, `harmonicExtension`, `continuousExtension` |
| Section 2 ($\rho$), Section 3 ($C_k$), Section 4 (`\label{lem:orbit}`, Remark 8), Section 5 (Proposition 9) | [`RotationOrbit.lean`](Papers/arxiv_2609_05551/RotationOrbit.lean) | `rotCW`, `gridCenter`, `rotCW_eq_self_iff`, `rotCW_orbit_pairwise_ne`, `orbitSum`, `IsHarmonic.orbitSum_eq`, `IsHarmonic.pow_and_orbitSum`, `naturalSquare_pow_orbitSum`, `squareRing`, `card_squareRing`, `IsHarmonic.sum_squareRing`, `IsHarmonic.mean_squareRing` |
| Section 1 ($\mathbf{A}_3, \mathbf{A}_3^2$), Section 2 ($\mathbf{A}_5$), Section 3 (Remark 3), Section 4, Section 5 | [`ContinuousExtension.lean`](Papers/arxiv_2609_05551/ContinuousExtension.lean) | `bilinPoly_rot_mean`, `continuousExtension_rot_mean`, `rotatedSquare_sideLength`, `continuousExtension_grid_orbitSum`, `bilinPoly_laplacian_eq_zero`, `bilinPoly_polar_four_sum`, `harmonicCounterexample`, concrete $\mathbf{A}_3, \mathbf{A}_3^2, \mathbf{A}_5$ theorems |
| Umbrella export | [`Papers/arxiv_2609_05551.lean`](Papers/arxiv_2609_05551/) | Publicly re-exports all modules of the formalization |
