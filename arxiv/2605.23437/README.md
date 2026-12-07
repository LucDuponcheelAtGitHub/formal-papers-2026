# Formalization of *A superlinear improvement on line-free sets in $\mathbb{F}_p^3$* (`arXiv:2605.23437v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

- **Title**: *A superlinear improvement on line-free sets in $\mathbb{F}_p^3$*
- **Author**: Benedek Kovács
- **Source**: `arXiv:2605.23437v2` (`https://arxiv.org/abs/2605.23437`)

None.

## Source & Attribution

- **Title**: *A superlinear improvement on line-free sets in $\mathbb{F}_p^3$*
- **Author(s)**: Benedek Kovács
- **Copyright**: Copyright © 2026 Benedek Kovács (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.23437 (`arXiv:2605.23437v2`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint `arXiv:2605.23437v2`. Mathematical statements and proofs have been translated and formalized in Lean 4; no endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

Every definition, construction, observation, lemma, theorem, and corollary in `arXiv:2605.23437v2`—together with the cited earlier three-dimensional lower and upper bounds of Elsholtz, Führer, Füredi, Kovács, Pach, Simon, and Velich and the planar sharpness theorem of Jamison and Brouwer–Schrijver—is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero external `megatheorem`s, and zero additional assumptions.

All paper-specific declarations reside inside `namespace Papers.arxiv_2605_23437` and are stated on shared finite-geometry and progression-avoidance carriers in `PaperLib.Combinatorics.AffineBlocking`.

## Module Structure

### Paper Modules (`Papers/arxiv_2605_23437/`)

- `Papers/arxiv_2605_23437.lean`: Top-level umbrella exporting all paper modules.
- `Papers/arxiv_2605_23437/PlanarBlocking.lean`: Residue intervals (`zmodInterval`), arithmetic step sets (`zmodStepSet`), planar Cartesian grids (`planarProd`), the standard square `[0, p - 2]^2` (`standardSquare`), Observation 2.1 (`isBlockingSet_one_zmod_two_of_parallel`), and Lemma 2.2 (`diagonalGridBlockingFinset`, `isBlockingSet_diagonalGridBlockingFinset`, `isBlockingSet_diagonalGrid_realFloor`).
- `Papers/arxiv_2605_23437/Construction.lean`: Three-dimensional layer decomposition (`layerPoint`, `layerSet`, `setLayer`), parameter definitions `blockR`, `blockS`, `blockL` with floor characterizations, the special planar blocking layers `A_i` (`specialBlockingLayer`), the initial three-dimensional construction `S*` (`initialSetFinset`), the collinearity formula `badThirdCoord` and deletion set `D` (`tripleVaryDeletion`), the final set `S = S* \ D` (`improvedLineFreeSet`), and the cardinality bounds (`card_specialBlockingLayer`, `card_initialSetFinset`, `card_tripleVaryDeletion_le`, `card_improvedLineFreeSet_ge`).
- `Papers/arxiv_2605_23437/EarlierBounds.lean`: Standard hypercube `[0, p - 2]^n` (`standardHypercube`) and sharpness in dimensions `1` and `2`, characteristic-`3` collinearity (`capSet_collinear_iff_sum_eq_zero`), `d`-blocking number characterizations (Definition 1.3), and the single-special-layer construction and proof of the lower and upper bounds of Theorem 1.1 (`earlierLineFreeSet`, `earlier_lower_bound`, `earlier_lower_bound_expanded`, `earlier_upper_bound`).
- `Papers/arxiv_2605_23437/MainTheorem.lean`: Five-case line-freeness proof for `S = S* \ D` (`isLineFree_improvedLineFreeSet`, `isAPFree_improvedLineFreeSet`), per-layer deletion bound (`card_layerSet_tripleVaryDeletion_le`), real parameter and cardinality estimates (`card_improvedLineFreeSet_real_ge`, `small_prime_hypercube_bound`), Theorem 1.2 (`maxAPFreeCard_three_ge`, `maxAPFreeCard_three_asymptotic`), and Corollary 1.4 (`affineBlockingNumberPrimePow_two_three_le`, `affineBlockingNumberPrimePow_two_three_asymptotic`).

### Shared Background Modules (`PaperLib/Combinatorics/AffineBlocking/`)

- `PaperLib/Combinatorics/AffineBlocking/Defs.lean`: Affine lines (`AffineBlocking.IsAffineLine`), codimension-`d` affine subspaces (`AffineBlocking.IsCodimAffineSubspace`), affine hyperplanes (`AffineBlocking.affineHyperplane`), `d`-blocking sets (`AffineBlocking.IsBlockingSet`), and minimum blocking numbers (`AffineBlocking.affineBlockingNumber`, `AffineBlocking.affineBlockingNumberPrimePow`).
- `PaperLib/Combinatorics/AffineBlocking/LineFree.lean`: Line-free sets (`AffineBlocking.IsLineFree`, `AffineBlocking.maxLineFreeCard`), `k`-AP-free sets (`AffineBlocking.IsAPFree`, `AffineBlocking.maxAPFreeCard`) and equivalence for `k = p` over `ZMod p`, complement duality, coordinate-avoiding hypercubes (`AffineBlocking.coordAvoidCube`), and the planar parallel-line blocking criterion.
- `PaperLib/Combinatorics/AffineBlocking/Jamison.lean`: Proof of the Jamison–Brouwer–Schrijver theorem (`AffineBlocking.affineBlockingNumber_one`) via the Combinatorial Nullstellensatz.
- `PaperLib/Combinatorics/AffineBlocking/PlaneBound.lean`: Planar line-free sharpness (`AffineBlocking.maxLineFreeCard_two`) and the plane-incidence variance lower bound on `2`-blocking sets in `Fin 3 → F` (`AffineBlocking.affineBlockingNumber_two_three_ge`, `AffineBlocking.maxAPFreeCard_prime_three_le`).

## Source-to-Lean Correspondence (`arXiv:2605.23437v2`)

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2605_23437` |
|:--- |:--- |
| Section 1 hypercube & `n = 1, 2` sharpness | `standardHypercube`, `standardHypercube_card_le_maxAPFreeCard`, `maxAPFreeCard_one_eq`, `maxAPFreeCard_two_eq`, `affineBlockingNumberPrimePow_one_two_eq` |
| Theorem 1.1 (lower and upper bounds) | `earlier_lower_bound`, `earlier_lower_bound_expanded`, `earlier_upper_bound` |
| Theorem 1.2 | `maxAPFreeCard_three_ge`, `maxLineFreeCard_three_zmod_ge`, `maxAPFreeCard_three_asymptotic` |
| Definition 1.3 | `AffineBlocking.affineBlockingNumberPrimePow`, `affineBlockingNumberPrimePow_eq_sInf_of_card_eq`, `exists_isBlockingSet_card_eq_affineBlockingNumberPrimePow` |
| Corollary 1.4 | `affineBlockingNumberPrimePow_two_three_le`, `affineBlockingNumberPrimePow_two_three_asymptotic`, `affineBlockingNumberPrimePow_two_three_asymptotic_primeSubtype` |
| Observation 2.1 | `isBlockingSet_one_zmod_two_of_parallel`, `card_eq_two_mul_sub_one_of_unique_parallel_inter` |
| Lemma 2.2 | `diagonalGridBlockingFinset`, `isBlockingSet_diagonalGridBlockingFinset`, `isBlockingSet_diagonalGrid_realFloor` |
| Section 2 layered construction & Theorem 1.2 proof (Figure 1) | `initialSetFinset`, `tripleVaryDeletion`, `improvedLineFreeSet`, `card_layerSet_tripleVaryDeletion_le`, `isLineFree_improvedLineFreeSet`, `card_improvedLineFreeSet_ge`, `card_improvedLineFreeSet_real_ge` |
