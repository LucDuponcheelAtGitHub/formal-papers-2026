# When Is a Bogolyubov Automorphism Inner? (`arXiv:2602.03993v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *When Is a Bogolyubov Automorphism Inner?*
- **Author(s)**: Nikita Arskyi, Oksana Bezushchak
- **Copyright**: Copyright © 2026 Nikita Arskyi, Oksana Bezushchak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.03993 (`arXiv:2602.03993v1`); arXiv math.RA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete Lean 4 formalization of Nikita Arskyi and Oksana Bezushchak, *"When Is a Bogolyubov Automorphism Inner?"* (`arXiv:2602.03993v1`, source `V3__1_.tex`).

Let $\mathbb{F}$ be a field of characteristic different from $2$, let $V$ be an infinite-dimensional vector space over $\mathbb{F}$ equipped with a nondegenerate quadratic form $f$, and let $\varphi \colon V \to V$ be an orthogonal linear transformation ($f(\varphi(v)) = f(v)$ for all $v \in V$). The unique algebra automorphism $[\varphi]$ of the Clifford algebra $\mathrm{Cl}(V, f)$ extending $\varphi$ (`CliffordAlgebra.equivOfIsometry φ`) is called a **Bogolyubov automorphism**. The main theorem characterizes when $[\varphi]$ is an inner automorphism of $\mathrm{Cl}(V, f)$:

1. $\varphi$ is finitary ($\dim_{\mathbb{F}}(V / V(1)) < \infty$) and either $\varphi = \mathrm{Id}$ or $\det(\varphi|_{V / V(1)}) = 1$; or
2. $-\varphi$ is finitary ($\dim_{\mathbb{F}}(V / V(-1)) < \infty$), $\varphi \neq -\mathrm{Id}$, $k = \dim_{\mathbb{F}}(V / V(-1)) \ge 1$, and $(-1)^k \det(\varphi|_{V / V(-1)}) = -1$.

All declarations live inside `namespace Papers.arxiv_2602_03993` and are proved exclusively under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

None.

## Module Structure

* `Papers/arxiv_2602_03993.lean`: Root export module re-exporting all submodules below.
* `Papers/arxiv_2602_03993/Defs.lean`: Core definitions and basic API—negation of self-isometries (`negSelf`), restriction of self-isometries to invariant finite-dimensional subspaces (`restrictInvariant`), inner algebra automorphisms (`IsInner`), uniqueness and existence-uniqueness of Bogolyubov automorphisms (`bogolyubov_unique`, `bogolyubov_existsUnique`), finitary operators (`IsFinitary`), and eigenspace invariance (`eigenspace_invariant`, `eigenspace_neg_one_eq_neg_eigenspace_one`).
* `Papers/arxiv_2602_03993/PBW.lean`: 1-to-1 recalls inside `namespace Papers.arxiv_2602_03993` of the subspace Clifford inclusion (`subspaceIsometry`, `subspaceMap`, `subspaceAlgebra`), injectivity (`subspaceMap_injective`), parity compatibility (`subspaceMap_mem_evenOdd_iff`), Poincaré–Birkhoff–Witt ordered monomial basis (`orderedProd`, `pbwBasis`), finite-dimensional support subspaces (`exists_finiteDimensional_subspace_mem`, `exists_finiteDimensional_subspace_mem_pair`), volume element transformation (`equivOfIsometry_prod_map_ι_eq_det_smul`), and functoriality (`equivOfIsometry_subspaceMap`) from `PaperLib.LinearAlgebra.CliffordAlgebra.OrderedBasis`.
* `Papers/arxiv_2602_03993/QuotientDet.lean`: Quotient determinant identities (`det_eq_pow_mul_det_mapQ`, `det_mapQ_restrict_eq`, `neg_one_pow_finrank_comap_eq_of_even`), uniform scalar action on subspaces (`exists_eq_smul_of_forall_mem_span`), complementary quotient equivalences (`quotientRestrictEquivOfIsCompl`, `finite_quotient_of_isCompl`), and 1-to-1 recalls of nondegenerate subspace enlargement (`nondegenerate_iff_forall_polar_eq_zero`, `exists_nondegenerate_supmodule`, `exists_nondegenerate_even_supmodule`) from `PaperLib.LinearAlgebra.QuadraticForm.NondegenerateSubspace`.
* `Papers/arxiv_2602_03993/Lemmas.lean`:
  * **Lemma 1**: `exists_even_nondegenerate_invariant_orthogonal_le_eigenspace_one` and `exists_even_nondegenerate_invariant_orthogonal_le_eigenspace_neg_one`.
  * **Lemma 2**: `mem_centralizer_subspaceAlgebra_iff` and `centralizer_subspaceAlgebra_eq` recalled 1-to-1 from `PaperLib.LinearAlgebra.CliffordAlgebra.SubspaceCentralizer`, describing $Z_{\mathrm{Cl}(V)}(\mathrm{Cl}(U)) = \mathrm{Cl}(U^\perp)_{\overline{0}} + v_1 \cdots v_n \mathrm{Cl}(U^\perp)_{\overline{1}}$ for any even-dimensional nondegenerate subspace $U$ and orthogonal basis $v_1, \dots, v_n$ (generalizing the orthonormal basis hypothesis in the paper's statement without altering the proof).
  * **Lemma 3**: `span_pair_invariant_of_equivOfIsometry_mul_eq` showing $\mathbb{F}v_1 + \mathbb{F}v_2$ is $\varphi$-invariant whenever $[\varphi](v_1 v_2) = v_1 v_2$ for linearly independent $v_1, v_2 \in V$.
* `Papers/arxiv_2602_03993/Theorem1Necessity.lean`: Clifford volume element and grading helpers (`ι_ne_zero_of_ne_zero`, `isUnit_prod_map_ι_of_ortho`, `prod_map_ι_mul_eq_involute_mul`, `mem_evenOdd_zero_of_commute_volume`, `mem_evenOdd_one_of_anticommute_volume`, `invariant_of_orthogonal_le_eigenspace`, `det_restrictInvariant_eq_pow_mul_det_mapQ`) and the necessity direction (`bogolyubov_isInner_mp`) of **Theorem 1**.
* `Papers/arxiv_2602_03993/Theorem1.lean`: The sufficiency direction (`bogolyubov_isInner_mpr`) and full **Theorem 1**: `bogolyubov_isInner_iff` (general field $\mathbb{F}$ with $\mathrm{char}(\mathbb{F}) \neq 2$) and `bogolyubov_isInner_iff_of_isAlgClosed` (algebraically closed field $\mathbb{F}$ with $\mathrm{char}(\mathbb{F}) \neq 2$, matching Theorem 1 of `V3__1_.tex` verbatim).
* `Papers/arxiv_2602_03993/Example.lean`:
  * **Example** (Section 1, `V3__1_.tex` lines 209–219): countable-dimensional space `ℕ →₀ F` with standard orthonormal quadratic form (`stdOrthonormalForm`), explicit orthonormal basis (`exampleBasis`, `exampleBasis_orthonormal`), and reflection $\varphi(v_1) = v_1$, $\varphi(v_i) = -v_i$ ($i \ge 2$) (`exampleIsometry`), verifying $\dim_{\mathbb{F}}(V/V(-1)) = 1$ (`exampleIsometry_finrank_quotient_eigenspace_neg_one`), $\det(\varphi|_{V/V(-1)}) = 1$ (`exampleIsometry_det_mapQ_eigenspace_neg_one`), $[\varphi](a) = v_1^{-1} a v_1$ (`exampleIsometry_equivOfIsometry_eq_conj`, `exampleIsometry_isInner`), and an unconditional joint-hypothesis non-vacuity witness over `AlgebraicClosure ℚ` (`exampleIsometry_satisfies_theorem1_hypotheses`).
