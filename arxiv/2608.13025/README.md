# A Counterexample to the Foregger–Sinkhorn Tie-Point Conjecture

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yair Lavi, *A counterexample to the Foregger–Sinkhorn tie-point conjecture*, `arXiv:2608.13025v1` (13 August 2026).

## Source & Attribution

- **Title:** A counterexample to the Foregger–Sinkhorn tie-point conjecture
- **Author:** Yair Lavi
- **Copyright:** Copyright © 2026 Yair Lavi, retained under the license below.
- **Source:** https://arxiv.org/abs/2608.13025 (formalized version: `arXiv:2608.13025v1`, dated 13 August 2026)
- **Source Paper License:** Creative Commons Attribution 4.0 International (`CC BY 4.0`), https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties:** The original paper is licensed and provided without warranties of any kind, as set forth in Section 5 of the CC BY 4.0 license (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice:** The Lean 4 modules in `Papers/arxiv_2608_13025/`, the umbrella module `Papers/arxiv_2608_13025.lean`, and the accompanying documentation (`README.md`, including `README.md#formalization-notes`) are an AI-generated formalization adapted from the source preprint `arXiv:2608.13025v1`, translating its definitions, mathematical statements, and proofs into Lean 4. No endorsement by or affiliation with the original author is implied.

## Mathematical Scope

This directory provides a complete formalization of Sections 1–5 of `arXiv:2608.13025v1` under standard Lean axioms (`propext`, `Classical.choice`, and `Quot.sound`). No external axiomatized pillars (`megatheorem`s) or conditional hypotheses are used, and no sections, algebraic reductions, or finite combinatorial checks are omitted.

In Lean, $n \times n$ matrices are indexed on `Fin n` (`0`-based indexing `{0, …, n - 1}`), so `1`-based row/column positions `(i, j) ∈ {1, …, 8}²` correspond to `(i - 1, j - 1) : Fin 8 × Fin 8` (in particular, the prescribed zero `g = (1, 5)` is `(0, 4)` and the deleted support edge `(4, 5)` is `(3, 4)`).

## Mathematical Summary

Foregger and Sinkhorn (Conjecture 41 in Minc's 1987 permanent survey and in Cheon and Wanless's 2005 catalogue) conjectured that if a nearly decomposable doubly stochastic matrix $A$ minimizes the permanent on a prescribed-zero face $\Omega_n(Z)$ of the Birkhoff polytope and satisfies $\mathrm{per}\,A(i \mid j) > \mathrm{per}\,A$ at a prescribed zero $(i, j) \in Z$, then $(i, j)$ must be a Hartfiel tie point of $A$ (meaning that augmenting the support of $A$ at $(i, j)$ and deleting any single original support entry always produces a partly decomposable matrix).

The paper refutes this conjecture in dimension $n = 8$:

1. **Cubic parameter $\beta$**: The cubic $g(x) = 7x^3 - 13x^2 + 12x - 4$ is strictly increasing on $\mathbb{R}$ and has a unique real root $\beta \in (59 / 100, 3 / 5)$.
2. **Near decomposability of $D_8$ (Section 2)**: The $19$-entry $8 \times 8$ zero-one matrix $D_8$ has exactly six perfect matchings covering all $19$ edges and an explicit $15$-edge spanning tree in its $16$-vertex bipartite support graph, so $D_8$ is fully indecomposable by Hartfiel's criterion. Deleting any one of its $19$ edges leaves an explicit witness edge in no perfect matching, destroying total support and making the resulting matrix partly decomposable; hence $D_8$ is nearly decomposable (and has four bipartite vertices of degree $> 2$, placing it outside Foregger's family of complexes).
3. **Closed-face parameterization and multiaffine corner reduction (Section 3)**: Every matrix in the closed face $\Omega(D_8) = \Omega_8(Z_8)$ has a unique six-parameter representation $A(a, b, c, d, z, h)$ with $a + b = c + d = t \in [0, 1]$ and $z + h = 1 - t$, whose permanent reduces to a four-variable polynomial $P_8(t, ab, cd, zh)$ expressible in normalized box coordinates $(U, V, W) \in [0, 1]^3$ as a convex combination of eight univariate corner polynomials $C_{ijk}(t)$.
4. **Unique global face minimizer $A_\beta$ (Section 4)**: Seven corner polynomials satisfy $C_{ijk}(t) > 1 / 50$ across $[0, 1]$ (Lemma 2), whereas the symmetric corner $q_8(t) = C_{111}(t)$ achieves its unique minimum on $[0, 1]$ at $t = \beta$ with value
   $$m_8 = \mathrm{per}\,A_\beta = \frac{13233\beta^2 - 10268\beta + 2536}{67228} < \frac{1}{50}.$$
   Consequently $A_\beta$ (at $a = b = c = d = \beta / 2$ and $z = h = (1 - \beta) / 2$) has support equal to $D_8$ and is the unique global minimizer of the permanent on the entire closed face $\Omega_8(Z_8)$.
5. **Cofactor excess and failure of the tie-point property (Section 5)**: At the prescribed zero $g = (0, 4) \in Z_8$ ($1$-based $(1, 5)$), the $7 \times 7$ permanental cofactor satisfies
   $$\mathrm{per}\,A_\beta(1 \mid 5) - \mathrm{per}\,A_\beta = \frac{286 + 1599\beta - 3232\beta^2}{9604} > \frac{2047}{240100} > 0,$$
   yet augmenting $D_8$ at $(0, 4)$ and erasing the original support entry $(3, 4)$ ($1$-based $(4, 5)$) yields a $19$-entry support covered by five perfect matchings and connected by a $15$-edge spanning tree. Thus the augmented-erased matrix remains fully indecomposable, $(0, 4)$ is not a tie point of $A_\beta$, and the Foregger–Sinkhorn tie-point conjecture is false.

## Section-to-Module Mapping

| Paper section | Lean module | Contents |
| :--- | :--- | :--- |
| General matrix & permanent prerequisites (Sections 1, 2, 5) | `PaperLib.LinearAlgebra.Permanent.Indecomposable` | Partly decomposable, fully indecomposable, and nearly decomposable square matrices; Hartfiel's bipartite connectivity and total-support theorem; forced-edge erasure lemma; Hartfiel tie points; Birkhoff zero-pattern faces `doublyStochasticFace` and `zeroComplement`; row-column minor deletions `submatrixSuccAbove` and Laplace-type permanent expansion. |
| Sections 1.1, 2, 3, 5 (eqs. `(2.1)`, `(3.1)`–`(3.2)`, `(3.5)`, `(4.5)`, `(5.1)`) | `Papers.arxiv_2608_13025.FacePermanent` | Support matrix `supportD8` (`supportD8Set`), exhaustive six perfect matchings `matchingsD8`, six-parameter closed-face family `faceMatrix8`, bundle-invariant permanent identity `permanent_faceMatrix8`, and $7 \times 7$ minor permanent `permanent_submatrix_zero_four_faceMatrix8_symm`. |
| Section 2 (eq. `(2.2)`, essential-edge witness table, vertex degrees) | `Papers.arxiv_2608_13025.SupportIndecomposable` | Total support `hasTotalSupport_supportD8`, $15$-edge spanning tree `spanningTreeD8Graph` (`isTree_spanningTreeD8Graph`), connectivity `connected_supportGraph_supportD8`, full indecomposability `isFullyIndecomposable_supportD8`, $19$-row witness map `essentialWitnessD8`, near decomposability `isNearlyDecomposable_supportD8`, and the four bipartite vertices of degree $> 2$. |
| Sections 3, 4, 5 (eqs. `(3.3)`–`(3.8)`, Lemma 2, eqs. `(4.1)`–`(4.8)`, `(4.10)`, `(5.2)`–`(5.3)`) | `Papers.arxiv_2608_13025.CornerPolynomials` | Bundle polynomials `bundleG` and `bundleF`, invariant `permInvariant8`, eight-corner multiaffine identity `permInvariant8_eq_sum_cornerPoly8`, seven-corner bound `one_div_fifty_lt_cornerPoly8`, unique cubic root `betaRoot ∈ (59/100, 3/5)` of `cubicG`, feasible-box global minimum and uniqueness, and cofactor difference polynomial `cofactorDiffPoly`. |
| Sections 1.1, 3, 4, 5 ($A_\beta$, eqs. `(4.9)`–`(4.10)`, `(5.1)`–`(5.3)`) | `Papers.arxiv_2608_13025.CounterexampleMatrix` | Prescribed zero set `prescribedZeros8`, counterexample matrix `counterexampleMatrix8`, exact support equality `entrySupport_counterexampleMatrix8`, unique global minimization on `doublyStochasticFace ℝ (Fin 8) prescribedZeros8`, quadratic permanent formula `permanent_counterexampleMatrix8`, and strict cofactor excess bound `two_thousand_forty_seven_lt_permanent_diff_counterexampleMatrix8`. |
| Section 5 (eqs. `(5.4)`–`(5.5)`, non-tie-point proof) | `Papers.arxiv_2608_13025.AugmentedSupport` | Augmented-erased matrix `augmentedSupportD8 = supportD8.augmentEraseEntry (0, 4) (3, 4)`, exhaustive five perfect matchings `matchingsAugD8`, $15$-edge spanning tree `spanningTreeAugD8Graph`, full indecomposability `isFullyIndecomposable_augmentEraseEntry_supportD8`, and `not_isTiePoint_supportD8_zero_four`. |
| Sections 1, 1.1, 5 (Tie-point conjecture & Theorem 1) | `Papers.arxiv_2608_13025.TiePointCounterexample` | Support transfers to `counterexampleMatrix8`, formal statement of the Foregger–Sinkhorn conjecture (`ForeggerSinkhornConjectureAt`, `ForeggerSinkhornConjecture`), refutation (`not_foreggerSinkhornConjectureAt_seven`, `not_foreggerSinkhornConjecture`, `exists_strict_minimizer_counterexample_foreggerSinkhorn`), and complete Theorem 1 synthesis `foreggerSinkhorn_counterexample_fin8`. |
| Paper umbrella | `Papers.arxiv_2608_13025` | Re-exports all six paper modules. |

## Main Declarations

- **`Papers.arxiv_2608_13025.ForeggerSinkhornConjectureAt` / `Papers.arxiv_2608_13025.ForeggerSinkhornConjecture`**: formal statements of the Foregger–Sinkhorn tie-point conjecture in fixed order `n + 1` and across all positive orders.
- **`Papers.arxiv_2608_13025.not_foreggerSinkhornConjectureAt_seven` / `Papers.arxiv_2608_13025.not_foreggerSinkhornConjecture`**: formal refutation of the Foregger–Sinkhorn tie-point conjecture in dimension $8$ (`Fin 8`) and unconditionally.
- **`Papers.arxiv_2608_13025.foreggerSinkhorn_counterexample_fin8`**: self-contained conjunction of every assertion of Theorem 1 (uniqueness and isolating bounds of $\beta$, near decomposability of $D_8$ and $A_\beta$, exact support equality, unique global minimization on $\Omega_8(Z_8)$, exact quadratic formula for $\mathrm{per}\,A_\beta$, exact quadratic formula and rational lower bound $> 2047 / 240100$ for $\mathrm{per}\,A_\beta(1 \mid 5) - \mathrm{per}\,A_\beta$, failure of the tie-point condition at $(0, 4)$, and falsity of `ForeggerSinkhornConjecture`).
- **`Papers.arxiv_2608_13025.one_div_fifty_lt_cornerPoly8`**: Lemma 2 ($C_{ijk}(t) > 1 / 50$ for all $t \in [0, 1]$ and $(i, j, k) \ne (1, 1, 1)$).

## Formalization Notes

**Paper:** Yair Lavi, *A counterexample to the Foregger–Sinkhorn tie-point conjecture*, `arXiv:2608.13025v1` (13 August 2026), https://arxiv.org/abs/2608.13025.

## Related formalizations

- [https://github.com/77ig/foregger-sinkhorn-tie-point-disproof](https://github.com/77ig/foregger-sinkhorn-tie-point-disproof) — Independent Lean 4 formalization (Disproof of the Foregger-Sinkhorn Tie-Point Conjecture in Dimension Eight) of arXiv:2608.13025.
