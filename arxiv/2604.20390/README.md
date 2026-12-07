# Multivariable Vandermonde Determinants, Amalgams of Matrices and Specht Modules

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical discrepancies found in the compiled LaTeX source (`MultiVariableVdM.tex`, `arXiv:2604.20390v1`) of Francis Brown, *Multivariable Vandermonde determinants, amalgams of matrices and Specht modules*, together with compiling Lean 4 counterexamples and adjusted formulations.

### 1. Monomial column ordering in Section 2.1 vs. Lemma 4.1 Kronecker/amalgam splitting

- **Location**: `MultiVariableVdM.tex`, Section 2.1 (lines 120–124) and Section 4, Lemma 4.1 and proof (lines 874–884), together with Example 4.2 (lines 892–904).
- **Note**: Section 2.1 defines the columns $E_{\underline{N}}$ of $V_{\underline{N}}(\underline{z}_1, \dots, \underline{z}_m)$ as the monomials of multidegree $\le (N_1 - 1, \dots, N_r - 1)$ ordered *degree-lexicographically* ("first with respect to the total degree, and then within each degree by the lexicographic order"). Section 4 then states and uses Lemma 4.1,
  $$V_{(N_1, \dots, N_r)}(\underline{z}_1, \dots, \underline{z}_{mn}) = V_{(N_1, \dots, N_k)}(\underline{z}'_1, \dots, \underline{z}'_{mn}) \star V_{(N_{k+1}, \dots, N_r)}(\underline{z}''_1, \dots, \underline{z}''_{mn}),$$
  asserting in the proof that the degree-lexicographically ordered row vector of monomials equals the Kronecker tensor product of the two smaller row vectors. However, the Kronecker product produces the *colexicographic* column ordering (matching Example 4.2, lines 892–904, which explicitly writes the columns of $V_{(3,2)}(x, y)$ as $(1, x, x^2, y, xy, x^2 y)$, where $x^2$ of total degree $2$ precedes $y$ of total degree $1$), whereas literal degree-lexicographic ordering places $(1, x, y, x^2, xy, x^2 y)$.
  Consequently, already for $\underline{N} = (3, 2)$ (with all standing assumptions $r = 2 \ge 1$ and $N_1 = 3 \ge 2$, $N_2 = 2 \ge 2$ satisfied), the literal degree-lexicographic matrix $V^{\mathrm{deglex}}_{(3, 2)}$ differs from the Kronecker/amalgam matrix $V_{(3, 2)}$ by a single column transposition ($x^2 \leftrightarrow y$), flipping the determinant sign by $-1$. Thus Lemma 4.1, Theorems 2.3 and 2.5, and Example 4.2 do not hold literally with degree-lexicographic ordering (they hold up to the explicit permutation sign between the two orderings, and hold verbatim with Kronecker/colexicographic ordering).
- **Compiling Counterexample**:
  - `Papers.arxiv_2604_20390.degLexEquiv_three_two`, `sign_colex_to_degLex_three_two`, and `det_mvVandermondeDegLex_three_two` (`Papers/arxiv_2604_20390/Vandermonde.lean`) prove that `degLexEquiv ![3, 2]` swaps columns `2` and `3` relative to `colexEquiv ![3, 2]` with permutation sign `-1`, giving `(mvVandermondeDegLex ![3, 2] z).det = -(mvVandermonde ![3, 2] z).det` identically over any commutative ring.
  - `Papers.arxiv_2604_20390.degLex_ne_colex_three_two` (`Papers/arxiv_2604_20390/Vandermonde.lean`) proves `∃ z : Fin (∏ k, (![3, 2] k)) → Fin 2 → ℚ, (mvVandermonde ![3, 2] z).det ≠ 0 ∧ (mvVandermondeDegLex ![3, 2] z).det = -(mvVandermonde ![3, 2] z).det ∧ (mvVandermondeDegLex ![3, 2] z).det ≠ (mvVandermonde ![3, 2] z).det`.
  - `Papers.arxiv_2604_20390.errata_degLex_amalgam_counterexample` (`Papers/arxiv_2604_20390/Examples.lean`) exhibits the explicit rational configuration $z = ((0, 0), (1, 0), (2, 0), (0, 1), (1, 1), (2, 1)) \in (\mathbb{Q}^2)^6$ for which $\det V_{(3,2)}(z) = 4$ while $\det V^{\mathrm{deglex}}_{(3,2)}(z) = -4$.
- **Formalization**: Order the monomial columns $E_{\underline{N}}$ colexicographically (`colexEquiv`, equivalently recursively by Kronecker product of one-variable monomial vectors $(1, z^{(i)}, \dots, (z^{(i)})^{N_i - 1})$), matching Example 4.2 and making Lemma 4.1, Theorems 2.3 and 2.5, and Theorem 6.1 hold verbatim without sign adjustments. For literal graded-lexicographic order (`mvVandermondeDegLex`), `det_mvVandermondeDegLex_eq_sign_mul` records the exact permutation sign relating the two determinants.

## Source & Attribution

- **Title**: *Multivariable Vandermonde determinants, amalgams of matrices and Specht modules*
- **Author(s)**: Francis Brown
- **Copyright**: Copyright © 2025 Francis Brown (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.20390 (`arXiv:2604.20390v1`); DOI: https://doi.org/10.1016/j.jalgebra.2025.03.040; *Journal of Algebra*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of every compiled definition, lemma, theorem, remark, and concrete example in Francis Brown's paper *Multivariable Vandermonde determinants, amalgams of matrices and Specht modules* (`arXiv:2604.20390v1`). Every theorem is proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms or conjectures.

Reusable representation-theoretic background on Fayers numbers and the Fayers inverse matrix $\Phi_\mu$ for arbitrary Young diagrams is formalized in `PaperLib.RepresentationTheory.Symmetric.Fayers`. All paper-specific definitions and results live strictly in `namespace Papers.arxiv_2604_20390` and are exported via `Papers/arxiv_2604_20390.lean`.

A minor column-ordering discrepancy between the prose description in Section 2.1 (graded-lexicographic order) and the Kronecker/colexicographic amalgam factorization in Lemma 4.1 (which differ by a sign $-1$ already at $\underline{N} = (3, 2)$) is documented with a compiling counterexample and adjusted formulation in `## Formalization Notes`.

## Module Map

| Module | Paper Sections | Key Declarations |
| --- | --- | --- |
| `PaperLib/RepresentationTheory/Symmetric/Fayers.lean` | §3.4, §3.6 (background) | `fayersNumber`, `fayersMatrix`, `fayersSignedMatrix`, `fayersPhi`, `fayersPhi_unique_right`, `fayersPhi_two_two`, `fayersPhi_three_two` |
| `Papers/arxiv_2604_20390/Amalgam.lean` | §2.3, §3.1–§3.3, Notation 3.5 | `amalgam` (`⋆`), `det_amalgam_kronecker`, `rectColMinor`, `rectConjColMinor`, `brownHookProd`, `brownHookProd_eq_hookProd`, `brownHookProd_comm` |
| `Papers/arxiv_2604_20390/FayersPairing.lean` | §3.7–§3.8 | `fayersTabloidPairing`, `detTensor`, `phiTensor`, `rhoTensor`, `detTensor_eq_phiTensor`, `rhoTensor_eq_smul_detTensor` |
| `Papers/arxiv_2604_20390/AmalgamDet.lean` | §3.5–§3.6 (Thms 3.6, 3.8; Rem 3.7) | `det_amalgam_eq_sum_fayersPhi`, `det_amalgam_eq_dotProduct_fayersPhi`, `symDetKappa_mul_det_amalgam`, `brownHookProd_mul_det_amalgam`, `det_amalgam_two_two`, `det_amalgam_three_two` |
| `Papers/arxiv_2604_20390/Vandermonde.lean` | §2.1–§2.3, §4 (Ex 2.1; Thms 2.3, 2.5; Rem 2.7; Lem 4.1) | `mvVandermonde`, `det_mvVandermonde_one`, `mvVandermonde_eq_amalgam`, `first_mvVandermonde_formula`, `second_mvVandermonde_formula`, `second_mvVandermonde_formula_div`, `det_mvVandermonde_eq_sum_separated_factors`, `mvVandermondeDegree`, `det_mvVandermonde_product_config`, `mvVandermondeDegLex`, `det_mvVandermondeDegLex_eq_sign_mul` |
| `Papers/arxiv_2604_20390/Homogeneous.lean` | §2.4, §5 (Ex 2.8, Thm 2.9, Exs 5.1–5.2) | `homVandermonde`, `pascalConicMatrix`, `det_pascalConicMatrix_eq_zero_iff`, `amalgamSubmatrix`, `iteratedAmalgamPDeriv`, `amalgamEvalHom_iteratedAmalgamPDeriv_det`, `det_homVandermonde_eq_sum_fayersPhi`, `brownHookProd_mul_det_homVandermonde`, `pderiv_amalgam_three_three_separate`, `pderiv_amalgam_three_three_collinear` |
| `Papers/arxiv_2604_20390/Examples.lean` | §2.1–§2.4, §3.4, §4, §5 (Exs 2.2, 2.4, 2.6, 2.10, 2.11, 4.2, 5.2; Rem 3.4) | `det_mvVandermonde_two_two`, `det_mvVandermonde_two_two_symmetric`, `det_mvVandermonde_three_two_symmetric`, `det_mvVandermonde_three_three_symmetric`, `det_mvVandermonde_three_two`, `det_mvVandermonde_three_two_factorizes`, `pascal_separate_det`, `pascal_conic_origin_det`, `pascal_collinear_det`, `strictMono_rectRowSum`, `rectRowSum_lex_lt_of_fayersNumber_ne_zero`, `errata_degLex_amalgam_counterexample` |
| `Papers/arxiv_2604_20390/TransfiniteDiameter.lean` | §6 (Thm 6.1) | `mvVandermondeSup`, `mvVandermondeRoot`, `divisibleFilter`, `HasWeightedTransfiniteDiameter`, `HasTransfiniteDiameter`, `hasWeightedTransfiniteDiameter_ones_iff`, `hasWeightedTransfiniteDiameter_productSet`, `hasTransfiniteDiameter_productSet`, `hasTransfiniteDiameter_unitDisc1`, `hasTransfiniteDiameter_unitBidisc` |
| `Papers/arxiv_2604_20390.lean` | Umbrella | Re-exports all seven paper modules |

## Verification

Build and check under standard Lean axioms from the repository root:

```bash
lake build PaperLib.RepresentationTheory.Symmetric.Fayers
lake exe runLinter --no-build PaperLib.RepresentationTheory.Symmetric.Fayers
lake exe axioms --module 'Papers.arxiv_2604_20390'
lake exe axioms --module PaperLib.RepresentationTheory.Symmetric.Fayers
```
