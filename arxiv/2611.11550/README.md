# Linear Bound for Commuting Matrix Algebra II

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Caihua Luo, Xu Song, Yilin Zeng
- **Source**: `arXiv:2611.11550v1` (`math.RA`, [https://arxiv.org/abs/2611.11550](https://arxiv.org/abs/2611.11550))
- **Target Module**: `Papers.arxiv_2611_11550`

## Source & Attribution

- **Title**: *Linear bound for commuting matrix algebra II*
- **Author(s)**: Caihua Luo and Xu Song and Yilin Zeng
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2611.11550 (`arXiv:2611.11550v1`)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Verification Scope

All declarations in `Papers.arxiv_2611_11550` and the supporting `PaperLib` modules are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, including the explicit Segre-shift commuting matrix construction establishing the lower bound $L_m = \binom{m-2}{\lfloor (m-2)/2 \rfloor} \le c_m(\mathbb{F})$ ($m \ge 4$) in `cor:growth` (`commutingGeneratorConst_two_sided`), the upper bound `c_m(F) ≤ C_m` (`commutingGeneratorConst_le_gammaBoundConst`), and the asymptotics `gammaBoundConst_isEquivalent` and `tendsto_gammaBoundConst_div_binomLowerBound`.

## Module Map

### Supporting `PaperLib` Modules
- `PaperLib/RingTheory/MvPolynomial/IdealColength.lean` — Finite-colength ideals, standard-monomial bases, initial-ideal colength preservation, and the product-colength inequality (`lem:colength`).
- `PaperLib/LinearAlgebra/Matrix/CommutingAlgebraBounds.lean` — Definition and supremum API for `Matrix.commutingGeneratorConst`, base cases `m = 0, 1`, and `Matrix.CommutingAlgebraLowerBoundHyp` (discharged unconditionally in `MainBounds.lean`).

### Paper Modules (`Papers.arxiv_2611_11550`)
- `Papers/arxiv-2611.11550.lean` — Root entry module importing the full formalization.
- `Papers/arxiv-2611.11550/Defs.lean` — Constants $C_m, L_m, F_m, h_m$, multiplication pairings, maximum and regularized pairing rank, ratio-balanced and symmetric matrix spaces, and tensor powers.
- `Papers/arxiv-2611.11550/Constants.lean` — Recurrence and exact values of $C_m$ (§9.1) and the asymptotics $C_m \sim 2^m / \sqrt{2\pi m}$ and $C_m / L_m \to 2$ (§9.2).
- `Papers/arxiv-2611.11550/FaithfulPairings.lean` — Flanders–Atkinson pencil lemma (`lem:pencil`), maximal cyclic subspaces (`lem:cyclic`), preliminary $2n$ bound (`prop:preliminary`), faithful tensor products (`lem:faithfultensor`), and $g_{\mathbb{F}}(R) \le \widetilde{g}_{\mathbb{F}}(R) \le n$ (`prop:faithfulregg`).
- `Papers/arxiv-2611.11550/TensorExpansion.lean` — Expansion stability for tensor products of ratio-balanced matrix spaces (`lem:amplification`, `prop:tensorexpansion`).
- `Papers/arxiv-2611.11550/SlopeFiltrationCore.lean` & `Papers/arxiv-2611.11550/SlopeFiltration.lean` — Existence and uniqueness of the canonical slope filtration (`prop:filtration`), duality (`lem:dualbalanced`), and block-dimension reversal symmetry (`prop:symmetry`).
- `Papers/arxiv-2611.11550/ExactRank.lean` & `Papers/arxiv-2611.11550/ExactRankLower.lean` — Half-rank lemma (`lem:halfrank`), block-upper-triangular cover bound (`prop:cover`), exact regularized rank (`thm:exactspace`, `cor:algebraexact`).
- `Papers/arxiv-2611.11550/PolygonComparison.lean` — Annihilating-ideal colength inequality (`lem:annihilating`), filtration polygon comparison, convex comparison lemma (`lem:convexcomparison`), Beta evaluation (`eq:beta`), and endpoint affine lower bound (`prop:endpoint`).
- `Papers/arxiv-2611.11550/LowerBoundPoly.lean` & `Papers/arxiv-2611.11550/LowerBound.lean` — Algebraic independence of elementary symmetric polynomials, Vieta linear-independence theorem, and Segre-shift commuting matrix construction proving $L_m \le c_m(\mathbb{F})$ unconditionally (`cor:growth`).
- `Papers/arxiv-2611.11550/MainBounds.lean` — Homogeneous bound (`eq:homogeneous`), affine regularized rank bound (`thm:rank`), main commuting-matrix bounds (`thm:main`: `eq:mainstrict`, `eq:mainceil`, $m=3,5$), quantitative 3-generator bound (`cor:quanttriple`), and unconditional generator constant bounds (`cor:growth`).
- `Papers/arxiv-2611.11550/TruncatedAlgebra.lean` — Truncated polynomial algebras $R_d$, block degree-filtration bound (`lem:truncated`), Riemann-sum convergence (`eq:riemann`), and single-pairing remark (`rem:singlepairing`).
- `Papers/arxiv-2611.11550/Optimality.lean` — Optimality of $C_m$ (`thm:optimal`).
