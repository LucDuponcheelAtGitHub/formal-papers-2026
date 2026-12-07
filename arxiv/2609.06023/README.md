# A Note on Additive Diameter (`arXiv:2609.06023v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Overview

This directory contains a complete, sorry-free Lean 4 formalization of Ernesto Ingrosso,
*"A Note on Additive Diameter"* (`arXiv:2609.06023v1`, `math.RT`).

Given a finite-dimensional complex representation $\rho : G \to \mathrm{GL}(V)$ and a subspace
$U \le V$, the $G$-additive diameter $\operatorname{diam}^G_+(V, U)$ is the least integer $m \ge 1$
such that $V = U^{g_1} + \cdots + U^{g_m}$ for some $g_1, \ldots, g_m \in G$ (or $\infty$ when no
such decomposition exists). When $G$ is a complex algebraic group with Lie algebra
$\mathfrak{g} = \operatorname{Lie}(G)$ and differentiated representation
$d\rho : \mathfrak{g} \to \mathfrak{gl}(V)$, the elementary Lie-additive diameter
$\operatorname{diam}^{\mathfrak{g}}_+(V, U)$ is the least $d + 1$ such that
$V = U + d\rho(x_1) U + \cdots + d\rho(x_d) U$ for some $x_1, \ldots, x_d \in \mathfrak{g}$.

The note establishes two main results answering and repairing results of Jezernik and Špenko:

1. **Large subspaces of $\mathfrak{sl}_n(\mathbb{C})$** (Proposition 3.2 and Corollary 3.3): for
   $0 < \varepsilon < 1/3$ and $n > 9 / \varepsilon^2$, every subspace
   $U \le \mathfrak{sl}_n(\mathbb{C})$ with $\dim U > \varepsilon n^2$ satisfies
   $\operatorname{diam}^{\mathrm{SL}_n(\mathbb{C})}_+(\mathfrak{sl}_n(\mathbb{C}), U) \le
   8\lceil 4 / \varepsilon \rceil \le \frac{32}{\varepsilon} + 8$.
2. **Comparison of group-additive and elementary Lie-additive diameters** (Theorem 4.1): for every
   finite-dimensional complex representation $\rho : G \to \mathrm{GL}(V)$ of a complex algebraic
   group $G$ (without assuming irreducibility) and every subspace $U \le V$,
   $\operatorname{diam}^G_+(V, U) \le \operatorname{diam}^{\mathfrak{g}}_+(V, U)$.

## Key Results

| Paper Item | Lean Declaration | Module |
| --- | --- | --- |
| Section 2.1: $G$-additive diameter, finiteness iff $\langle U^G \rangle = V$, and lower bound $\lceil \dim V / \dim U \rceil$ | `Papers.arxiv_2609_06023.groupAddDiam`, `Papers.arxiv_2609_06023.groupAddDiam_ne_top_iff_orbitSpan_eq_top`, `Papers.arxiv_2609_06023.ceil_finrank_div_le_groupAddDiam` | `Basic.lean` |
| Section 2.1: equality of $\mathrm{GL}_n(\mathbb{C})$ and $\mathrm{SL}_n(\mathbb{C})$ conjugation orbits and diameters on $\mathfrak{sl}_n(\mathbb{C})$ | `Papers.arxiv_2609_06023.sl_conj_orbit_eq_gl_conj_orbit`, `Papers.arxiv_2609_06023.glConjAddDiam_eq_slConjAddDiam` | `Basic.lean` |
| Section 2.2: elementary vs. monomial Lie-additive diameters and exponential remainder | `Papers.arxiv_2609_06023.lieAddDiam`, `Papers.arxiv_2609_06023.monomialLieAddDiam_le_lieAddDiam`, `Papers.arxiv_2609_06023.exists_monomialLieAddDiam_lt_lieAddDiam`, `Papers.arxiv_2609_06023.rho_exp_sub_id_apply_eq` | `Basic.lean`, `LieDiameter.lean` |
| Section 2.3: Borel-stable subspaces of $\mathfrak{sl}_n(\mathbb{C})$ are upper right block closed | `Papers.arxiv_2609_06023.IsUpperRightBlockClosed`, `Papers.arxiv_2609_06023.isUpperRightBlockClosed_of_borelStable` | `UpperRightBlock.lean` |
| Proposition 2.1: reduction of diameter bounds on $\operatorname{Gr}(V, d)$ to Borel-stable subspaces | `Papers.arxiv_2609_06023.borel_additive_diameter_reduction`, `Papers.arxiv_2609_06023.borel_additive_diameter_reduction_slConj` | `BorelReduction.lean` |
| Section 2.5: auxiliary middle-block bounds $\operatorname{diam}^{\mathrm{SL}_n(\mathbb{C})}_+(\mathfrak{sl}_n(\mathbb{C}), \mathcal{B}) \le 8$ and $\dim U > \frac{3n^2}{4} + \frac{n}{2} \implies \operatorname{diam} \le 8$ | `Papers.arxiv_2609_06023.slConjAddDiam_middleUpperRightBlock_le_eight`, `Papers.arxiv_2609_06023.slConjAddDiam_le_eight_of_isUpperRightBlockClosed_of_finrank_gt` | `LargeSubspaces.lean` |
| Lemma 3.1: off-diagonal permutation averaging $|R \cap \sigma S| \ge |R||S|/M$ | `Papers.arxiv_2609_06023.exists_mul_card_inter_permMapOffDiagPairs_ge`, `Papers.arxiv_2609_06023.exists_card_inter_permMapOffDiagPairs_ge_div` | `Averaging.lean` |
| Proposition 3.2: diameter bound $\le \frac{32}{\varepsilon} + 8$ for upper-right-block-closed subspaces with $\dim U > \varepsilon n^2$ | `Papers.arxiv_2609_06023.slConjAddDiam_le_eight_mul_ceil_of_isUpperRightBlockClosed`, `Papers.arxiv_2609_06023.exists_slConjAddDiam_le_of_isUpperRightBlockClosed` | `LargeSubspaces.lean` |
| Corollary 3.3: diameter bound $\le \frac{32}{\varepsilon} + 8$ for arbitrary subspaces with $\dim U > \varepsilon n^2$ | `Papers.arxiv_2609_06023.slConjAddDiam_le_eight_mul_ceil_of_finrank_gt`, `Papers.arxiv_2609_06023.exists_slConjAddDiam_le_of_finrank_gt` | `LargeSubspaces.lean` |
| Theorem 4.1 & Remark 4.2: $\operatorname{diam}^G_+(V, U) \le \operatorname{diam}^{\mathfrak{g}}_+(V, U)$ without irreducibility | `Papers.arxiv_2609_06023.groupAddDiam_le_lieAddDiam`, `Papers.arxiv_2609_06023.gl_groupAddDiam_le_lieAddDiam`, `Papers.arxiv_2609_06023.reducible_torus_groupAddDiam_le_lieAddDiam` | `LieDiameter.lean` |

## Module Map

* [Basic.lean](Papers/arxiv_2609_06023/Basic.lean): group-additive diameters, orbit generation,
  dimension lower bound, $\mathrm{GL}_n(\mathbb{C})$ and $\mathrm{SL}_n(\mathbb{C})$ conjugation
  actions on $\mathfrak{sl}_n(\mathbb{C})$, and elementary/monomial Lie-additive diameters.
* [Averaging.lean](Papers/arxiv_2609_06023/Averaging.lean): double-counting proof of Lemma 3.1 on
  off-diagonal index pairs $\Omega$ and greedy permutation covering after
  $r = \lceil 4 / \varepsilon \rceil$ steps.
* [UpperRightBlock.lean](Papers/arxiv_2609_06023/UpperRightBlock.lean): standard upper-triangular
  Borel subgroup `upperBorelSL n` and Borel subalgebra `upperBorelLieSubalgebra n`, upper-right
  blocks $B_{ij}$, proof that Borel-stable subspaces are upper right block closed, off-diagonal
  support decomposition $U = \langle E_{ij} : (i,j) \in S \rangle_{\mathbb{C}} \oplus (U \cap D)$,
  and permutation conjugation in $\mathrm{SL}_n(\mathbb{C})$.
* [PolyFrame.lean](Papers/arxiv_2609_06023/PolyFrame.lean): polynomial vector/endomorphism curves,
  homogenized rational substitutions, cofinite span-invariance, Gaussian `divX` column reduction,
  and Zariski-openness of spanning along polynomial frames.
* [BorelReduction.lean](Papers/arxiv_2609_06023/BorelReduction.lean): Grassmannian bad locus
  $X_{d,k}$, Borel fixed-point theorem along normal towers of polynomial additive and Laurent
  multiplicative one-parameter subgroups, Proposition 2.1 (`borel_additive_diameter_reduction`),
  and unconditional instantiation to `upperBorelSL n`.
* [LargeSubspaces.lean](Papers/arxiv_2609_06023/LargeSubspaces.lean): middle upper-right block
  $\mathcal{B}$, auxiliary diameter bounds $\le 8$, Proposition 3.2, and Corollary 3.3.
* [LieDiameter.lean](Papers/arxiv_2609_06023/LieDiameter.lean): Banach-algebra operator exponential
  remainder, shifted power-series continuity, Theorem 4.1 (`groupAddDiam_le_lieAddDiam`), concrete
  $\mathrm{GL}(V)$ instantiation, and Remark 4.2 reducible witness.
* [arxiv-2609.06023.lean](Papers/arxiv_2609_06023/): top-level umbrella module re-exporting all
  submodules.

## Formalization Notes

### Right-Action Conjugation Convention

Section 2.1 of the paper writes $A^g = g^{-1} A g$, which is a right group action satisfying
$A^{gh} = (A^g)^h$ (`slConjSubspace_mul`). Because Mathlib's `Representation K G V` models left
homomorphisms $G \to \mathrm{End}_K(V)$, `glConjRep n` and `slConjRep n` are defined on the
multiplicative opposite groups `(GL (Fin n) ℂ)ᵐᵒᵖ` and `(SL (Fin n) ℂ)ᵐᵒᵖ`, while `slConjSubspace`,
`glConjSubspace`, `slConjAddDiam`, and `glConjAddDiam` expose the paper's unreversed matrix types
directly.

### Zero-Indexed Matrix Coordinates

Matrix rows and columns in `sl (Fin n) ℂ` are indexed by `0`-based `Fin n` rather than `1`-based
`{1, ..., n}`. In `middleUpperRightBlock n` (`Section 2.5`), the `1`-based midpoint
$m = \lfloor (n + 1) / 2 \rfloor$ corresponds to `0`-based `m₀ = (n - 1) / 2` (and $m + 1$ for even
$n \ge 2$ corresponds to `n / 2`).

### Constructive Algebraic Proof of Auxiliary Citations

Rather than assuming external algebraic-geometry or literature lemmas (`[JezernikSpenko,
Proposition 2.3, Lemma 5.1, Proposition 5.2]`) as axioms or hypotheses, `PolyFrame.lean`,
`BorelReduction.lean`, and `LargeSubspaces.lean` prove them from first principles over Mathlib via
Gaussian `divX` column reduction on polynomial frames and explicit nilpotent block transvections in
$\mathrm{GL}_n(\mathbb{C})$.

## Source & Attribution

Adapted (AI-generated Lean 4 formalization) from:

* **Author**: Ernesto Ingrosso
* **Title**: *A Note on Additive Diameter*
* **Source**: arXiv:2609.06023v1 (v1), <https://arxiv.org/abs/2609.06023>
* **Original Copyright & License**: Copyright (c) 2026 Ernesto Ingrosso. Licensed under the
  Creative Commons Attribution 4.0 International License (CC BY 4.0,
  <https://creativecommons.org/licenses/by/4.0/>; full legal code at
  <https://creativecommons.org/licenses/by/4.0/legalcode>), provided without warranties of any
  kind.
* **Modifications**: Mathematical definitions, lemmas, propositions, theorems, corollaries, and
  proofs from the LaTeX source have been translated, adapted, and machine-checked in Lean 4; no
  endorsement by the original author is implied.
* **Formalization License**: Apache License 2.0 (`Apache-2.0`).
