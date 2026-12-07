# Sharp $L^4$ Restriction Estimates for Surfaces of Codimension Two in $\mathbb{R}^5$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jennifer Duncan and Ana Vargas, *Sharp $L^4$ restriction estimates for surfaces of codimension two in $\mathbb{R}^5$* (`arXiv:2607.16113v1`).

## Formalization Scope

All definitions, intermediate lemmas, propositions, theorems, corollaries, and counterexample witnesses in `Papers/arxiv-2607.16113/` are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

- **Section 1 (Introduction & Curvature Conditions)**: quadratic surfaces $S = \{(\xi, Q_A(\xi), Q_B(\xi)) : \xi \in K\} \subset \mathbb{R}^5$, Fourier extension operator $E_S$, adjoint restriction predicate $R_S^*(p \to q)$, irreducibility of quadratic pairs, $GL_3(\mathbb{R}) \times GL_2(\mathbb{R})$ equivalence, the Christ–Mockenhaupt `(CM)` condition, and conditions `(D)` and `(R_{d'})` (`Defs.lean`).
- **Section 2 (Classification of `(CM)` Surfaces, Theorem 1.1)**: proof that every symmetric irreducible `(CM)` pair `(A, B)` is equivalent either to one of the four diagonal normal forms $(\xi_2^2 \pm \xi_3^2, \xi_1^2 \pm \xi_2^2)$ or to the cross normal form $(\xi_2 \xi_3, \xi_1^2 + \xi_2^2 - \xi_3^2)$ (`Classification.lean`), together with $GL_3(\mathbb{R}) \times GL_2(\mathbb{R})$ invariance of $R_S^*(p \to q)$ (`Invariance.lean`).
- **Section 3 (Bilinear and Linear `(CM)` Estimates, Proposition 3.2 & Theorem 1.2)**: 3D dyadic Whitney decomposition (`Whitney.lean`), slice-frozen Plancherel change-of-variables inequality (`PlancherelChangeOfVars.lean`), bilinear $L^2(\mathbb{R}^5)$ extension estimates with exponent $(j + k + \ell)/6$ across all five `(CM)` normal forms (`BilinearCM.lean`), and the bilinear-to-linear reduction + Marcinkiewicz interpolation yielding $R_S^*(p \to 4)$ for every `p > 12/5` (`LinearRestriction.lean`).
- **Section 4 (`(D) + (R_1)` Estimates, Proposition 4.1 & Theorem 1.3)**: bilinear $L^2(\mathbb{R}^5)$ extension estimates with exponents $(j + k + \ell)/4$ for $(\xi_1 \xi_2, \xi_1^2 \pm \xi_3^2)$ and $(j + k + \ell)/3$ for $(\xi_1 \xi_2, \xi_1 \xi_3 + \xi_2^2)$ (`BilinearDR1.lean`), and the resulting sharp linear $L^4$ estimates for `p > 3` and `p > 8/3` (`LinearRestriction.lean`). The background classification of `(D) + (R_1)` surfaces into these two equivalence classes is cited in the paper from Guo–Oh (`[GO22]`) outside Theorem 1.3 and is preserved directly as the explicit equivalence-class hypotheses of `linearDR1_part1`, `linearDR1_part2`, and `linearDR1`.
- **Necessary Conditions, Sharpness & Non-Vacuity**: stationary-phase Knapp-type box counterexamples establishing $3/p + 7/q \le 3$ (`p ≥ 12/5` at `q = 4`), $4/q + 3/(2p) \le 3/2$ (`p ≥ 3` at `q = 4`), and $5/q + 2/p \le 2$ (`p ≥ 8/3` at `q = 4`), together with joint non-vacuity witnesses for all `(CM)` and `(D) + (R_1)` normal forms (`Sharpness.lean`).

## Module Map

| Module | Contents |
| --- | --- |
| [`Papers/arxiv-2607.16113.lean`](Papers/arxiv_2607_16113/) | Root export module importing all formalization components. |
| [`Defs.lean`](Papers/arxiv_2607_16113/Defs.lean) | Quadratic forms, `quadSurfaceMap`, `quadExtensionOp`, `HoldsQuadRestriction`, `IsIrreducibleQuadPair`, `AreEquivQuadPairs`, `SatisfiesCM`, `SatisfiesD`, `SatisfiesR`, and the eight normal-form matrix pairs. |
| [`Whitney.lean`](Papers/arxiv_2607_16113/Whitney.lean) | 3D dyadic boxes, separated Whitney pairs `WhitneyPair3D`, covering of off-diagonal `[0, 1]³ × [0, 1]³`, and finite overlap of sumsets. |
| [`PlancherelChangeOfVars.lean`](Papers/arxiv_2607_16113/PlancherelChangeOfVars.lean) | Slice-frozen oscillatory extension operator `oscExtOp` and the Plancherel change-of-variables inequality (Section 3, eq. (3.2)). |
| [`Invariance.lean`](Papers/arxiv_2607_16113/Invariance.lean) | Affine change-of-variables and frequency shear/linear mixing invariance of `HoldsQuadRestriction` under `AreEquivQuadPairs`. |
| [`Classification.lean`](Papers/arxiv_2607_16113/Classification.lean) | Determinant criterion for `(CM)`, irreducibility of `(CM)` pairs, rank-2 reduction, and full classification (`classification`, Theorem 1.1). |
| [`BilinearCM.lean`](Papers/arxiv_2607_16113/BilinearCM.lean) | Bilinear $L^2$ extension bounds (`bilinearCM_diag`, `bilinearCM_cross`, `bilinearCM`, Proposition 3.2). |
| [`BilinearDR1.lean`](Papers/arxiv_2607_16113/BilinearDR1.lean) | Bilinear $L^2$ extension bounds (`bilinearDR1_part1`, `bilinearDR1_part2`, Proposition 4.1). |
| [`LinearRestriction.lean`](Papers/arxiv_2607_16113/LinearRestriction.lean) | Bilinear-to-linear reduction on indicators, dyadic Marcinkiewicz interpolation, `linearCM` (Theorem 1.2), and `linearDR1` (Theorem 1.3). |
| [`Sharpness.lean`](Papers/arxiv_2607_16113/Sharpness.lean) | Box lower bounds, necessary conditions (`necessary_condition_CM`, `necessary_condition_DR1_cubic`, `necessary_condition_DR1_diag`), sharpness at `q = 4`, non-vacuity witnesses, and formalization notes counterexamples. |

## Formalization Notes

The following mathematical discrepancies were identified in `L4-estimates_archiv_submission.tex` (`arXiv:2607.16113v1`) during formalization, together with compiling counterexamples and sharp amended formulations in `Papers/arxiv-2607.16113/`:

1. **Section 1 (Introduction, line 235): Equivalent characterization of irreducibility omits linear independence.**
   - *Source claim*: A pair $(A, B)$ of symmetric $3 \times 3$ real matrices is defined to be irreducible when $A$ and $B$ are linearly independent and $\ker(A) \cap \ker(B) = \{0\}$, and the text states that this is equivalent to the nonexistence of a linear change of coordinates in $\xi$ after which both $Q_A(\xi)$ and $Q_B(\xi)$ omit a common variable.
   - *Mathematical issue*: Without assuming linear independence of $A$ and $B$, the condition $\ker(A) \cap \ker(B) = \{0\}$ alone is equivalent to no linear coordinate change making both $Q_A$ and $Q_B$ omit a common variable. For example, $(A, B) = (I_3, I_3)$ has $\ker(I_3) \cap \ker(I_3) = \{0\}$ (so $Q_{M^\top I_3 M}$ omits no variable for any $M \in GL_3(\mathbb{R})$), yet $A$ and $B$ are linearly dependent and hence $(I_3, I_3)$ is not irreducible.
   - *Formalized counterexample & repair*: [`Papers.arxiv_2607_16113.not_isIrreducibleQuadPair_one_one_and_not_exists_omits`](Papers/arxiv_2607_16113/Defs.lean) exhibits $(I_3, I_3)$ as a symmetric counterexample, and [`Papers.arxiv_2607_16113.isIrreducibleQuadPair_iff_not_exists_omits`](Papers/arxiv_2607_16113/Defs.lean) proves the repaired equivalence incorporating `LinearIndependent ℝ ![A, B]`.

2. **Section 2 (Classification of `(CM)` surfaces), Remark 2.1(b) (lines 355–362): Right scalar multiplication $(A, B) \equiv (A, \lambda B)$ requires $\lambda \neq 0$.**
   - *Source claim*: Remark 2.1(b) states that $(A, B) \equiv (A, \lambda B)$ for any $\lambda \in \mathbb{R}$, taking $M_2 = \mathrm{diag}(1, \lambda)$.
   - *Mathematical issue*: At $\lambda = 0$, the matrix $M_2 = \mathrm{diag}(1, 0)$ is singular ($\det M_2 = 0$), violating the invertibility requirement $M_2 \in GL_2(\mathbb{R})$ in Section 1 (eq. (1.4), line 239). Furthermore, for any irreducible pair $(A, B)$, the pair $(A, 0)$ is linearly dependent and cannot be equivalent to $(A, B)$.
   - *Formalized counterexample & repair*: [`Papers.arxiv_2607_16113.not_areEquivQuadPairs_zero_right_witness`](Papers/arxiv_2607_16113/Sharpness.lean) verifies that the symmetric irreducible pair $(\mathrm{diag}(0, 1, 1), \mathrm{diag}(1, 1, 0))$ is not equivalent to $(\mathrm{diag}(0, 1, 1), 0)$, and [`Papers.arxiv_2607_16113.areEquivQuadPairs_smul_right`](Papers/arxiv_2607_16113/Defs.lean) proves $(A, B) \equiv (A, \lambda B)$ under the hypothesis $\lambda \neq 0$.

3. **Section 2 (Classification of `(CM)` surfaces), Claim 2 (lines 373–380): Existence of an equivalent rank-2 matrix requires the `(CM)` hypothesis.**
   - *Source claim*: Claim 2 states that every irreducible pair $(A, B)$ is equivalent to another irreducible pair in which one of the matrices has rank $2$, and its proof invokes Claim 1 (which assumes the `(CM)` condition).
   - *Mathematical issue*: For general irreducible pairs without `(CM)`, every nontrivial real linear combination $\lambda_1 A + \lambda_2 B$ can have rank in $\{1, 3\}$. Specifically, for $A = \mathrm{diag}(1, 1, -1)$ and $B = \begin{pmatrix} 0 & 0 & 0 \\ 0 & 1 & 1 \\ 0 & 1 & 1 \end{pmatrix}$, the pair $(A, B)$ is symmetric and irreducible, while $\det(\lambda_1 A + \lambda_2 B) = -\lambda_1^3$ and every nontrivial linear combination has rank $3$ or $1$.
   - *Formalized counterexample & repair*: [`Papers.arxiv_2607_16113.exists_irreducible_not_equiv_rank_two`](Papers/arxiv_2607_16113/Classification.lean) constructs this symmetric irreducible pair and proves it is not equivalent to any pair containing a rank-$2$ matrix; [`Papers.arxiv_2607_16113.exists_equiv_rank_two_of_satisfiesCM`](Papers/arxiv_2607_16113/Classification.lean) proves the amended claim under `SatisfiesCM A B`.

## Source & Attribution

- **Title**: *Sharp $L^4$ restriction estimates for surfaces of codimension two in $\mathbb{R}^5$*
- **Authors**: Jennifer Duncan, Ana Vargas
- **Source**: `arXiv:2607.16113v1` (<https://arxiv.org/abs/2607.16113>)
- **Copyright**: Copyright © 2026 Jennifer Duncan, Ana Vargas (retained by the original authors under CC BY 4.0).
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — human-readable summary at <https://creativecommons.org/licenses/by/4.0/> and full legal code at <https://creativecommons.org/licenses/by/4.0/legalcode>.
- **Warranty Disclaimer**: Provided without warranties of any kind (see Section 5 of the CC BY 4.0 legal code at <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Adaptation Notice**: This directory contains an AI-generated Lean 4 formalization adapted from `arXiv:2607.16113v1` (`L4-estimates_archiv_submission.tex`), translating the mathematical definitions, theorem statements, and proofs into Lean 4.
- **Non-Endorsement**: Neither Jennifer Duncan, Ana Vargas, nor arXiv endorses this formalization or any modifications made herein.
