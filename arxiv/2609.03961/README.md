# Lean 4 Formalization: *On the exponential sum over squarefree integers* (`arXiv:2609.03961`)

This directory contains a complete Lean 4 formalization of Nicolas Robles, Alexandru Zaharescu,
and Dirk Zeindler, *On the exponential sum over squarefree integers* (`arXiv:2609.03961`,
`squarefree_rzz_arxiv.tex`), inside
`namespace Papers.arxiv_2609_03961`. Sections 1–5 and `cor:Xi` are proved unconditionally,
alongside explicit `(hGRH : GeneralizedRiemannHypothesis)` conditional versions (including
`exists_sqfreeRepCount_three_sub_mainTerm_le_of_grh`); the headline ternary asymptotic `cor:r3`
(`exists_sqfreeRepCount_three_sub_mainTerm_le`) is conditional on the Generalized Riemann
Hypothesis for Dirichlet `L`-functions (see `## Axioms`).

## Scope & Conditional Assumptions

- **Unconditional results (Sections 1–5 and Corollary 6.1)**: All Section 1 identities and
  sharpness/coprimality remarks (`rem:coprime`, `rem:sharp`), all eight Section 2 auxiliary lemmas
  (`lem:geometric` through `lem:completion`), the Section 3 square-sieve estimate (`prop:sieve`),
  the Section 4 minor-arc estimates (`prop:minor`, `thm:minor`), the Section 5 rational
  approximation theorem (`thm:main`), and the Section 6 minor-arc discrepancy supremum bound
  (`cor:Xi`) are proved unconditionally under standard Lean axioms.
- **Conditional ternary representation asymptotic (Corollary 6.2, `cor:r3`)**:
  `exists_sqfreeRepCount_three_sub_mainTerm_le_of_grh` proves the `cor:r3` asymptotic under
  standard Lean axioms with an explicit `(hGRH : GeneralizedRiemannHypothesis)` hypothesis from
  `PaperLib.NumberTheory.RiemannHypothesis.Generalized`, and the headline theorem
  `exists_sqfreeRepCount_three_sub_mainTerm_le` discharges `hGRH` via the registered Dirichlet
  `GRH` megatheorem (`PaperLib.NumberTheory.LSeries.GeneralizedRiemannHypothesis`). The
  Brüdern–Perelli mean-square estimates (`[BP, Lemma 3]` and `[BP, Lemma 4]`) and the error
  estimates `E_4` (`[BP, (42)]`) and `E_5` are proved under standard Lean axioms explicitly
  parameterized by `(hGRH : GeneralizedRiemannHypothesis)`.

## Axioms

All unconditional modules and all `*_of_grh` / explicit-GRH-hypothesis theorems use only the
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### Conditional Axiom Dependencies (RH / GRH)

- `Papers.arxiv_2609_03961.exists_sqfreeRepCount_three_sub_mainTerm_le` (unconditionalized from `Papers.arxiv_2609_03961.exists_sqfreeRepCount_three_sub_mainTerm_le_of_grh` via `PaperLib.DirichletCharacter.re_eq_half_of_LFunction_eq_zero`, the registered Dirichlet `GRH` megatheorem in `PaperLib.NumberTheory.LSeries.GeneralizedRiemannHypothesis`) — `cor:r3` (`squarefree_rzz_arxiv.tex:1093`): `"Let $N$ be a positive integer, and assume the generalized Riemann hypothesis for Dirichlet $L$-functions."`

## Source & Attribution

- **Title**: *On the exponential sum over squarefree integers*
- **Author(s)**: Nicolas Robles, Alexandru Zaharescu, Dirk Zeindler
- **Copyright**: Copyright © 2026 Nicolas Robles, Alexandru Zaharescu, Dirk Zeindler (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.03961 (`arXiv:2609.03961`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

| Module | Contents & Source Mapping |
| :--- | :--- |
| `Papers/arxiv_2609_03961/Defs.lean` | Core definitions (`logScale`, `halfDistCap`, `sqfreeExpSum`, `sqfreeRepCount`, `majorArcs`, `minorArcs`), Section 1 identities (`eq:mu2`, `eq:zeta2`, `eq:orthogonality`, `eq:squarefree-count`), and quadratic product characters (`quadProdChar`, `quadProdDirichletChar`). |
| `Papers/arxiv_2609_03961/SharpnessRemarks.lean` | Section 1 Remarks 1.1 (`rem:coprime`) and 1.2 (`rem:sharp`), establishing necessity of $(a, q) = 1$ and sharpness of both $N / q$ and $q$. |
| `Papers/arxiv_2609_03961/AuxiliaryLemmas.lean` | Section 2 auxiliary lemmas (`lem:geometric`, `lem:spacing`, `lem:majorant`, `lem:Dirichlet`, `lem:primes`, `lem:Gauss`, `lem:PV`, `lem:completion`). |
| `Papers/arxiv_2609_03961/SquareSieve.lean` | Section 3 square-sieve bound (`prop:sieve`, `eq:sieve-bound`) via finite Fejér majorization, Pólya–Vinogradov, character completion, and the triple-representation bound $R(\ell) \le (\log \ell / \log P)^2$. |
| `Papers/arxiv_2609_03961/MainTheorems.lean` | Sections 4–5 (`prop:minor`, `thm:minor`, `thm:main` and joint non-vacuity witnesses). |
| `Papers/arxiv_2609_03961/BruedernPerelliDefs.lean` | Section 6 definitions and unconditional bounds: `abelSqfreeExpSum`, Laplace representation, `bpMultG` (`eq:G-bound`), `singularSeriesThree` (`eq:singular-series`), `fareyCenter`, `majorArcApprox` (`eq:S-star`, `eq:S-star-bound`), `majorArcDiscrepancy`, and the cubic Fourier smoothing kernel integral. |
| `Papers/arxiv_2609_03961/MinorArcDiscrepancy.lean` | Section 6 Corollary `cor:Xi` (`eq:Xi-sup`) bounding $\tilde S(\alpha; N)$ and $\Xi(\alpha; N)$ on $\mathfrak{m}(Q)$ for $1 \le Q \le \frac{1}{2} N^{1/2}$. |
| `Papers/arxiv_2609_03961/BruedernPerelliMainTerm.lean` | Section 6 cubic reduction (`[BP, (38)]`) and unconditional major-arc main-term asymptotic (`[BP, (45), p. 610]`). |
| `Papers/arxiv_2609_03961/BruedernPerelliMeanSquare.lean` | Conditional Lindelöf vertical-strip bounds from `GeneralizedRiemannHypothesis`, squarefree Dirichlet $L$-series identity, pole residue at $s = 1$, and `bpMultG` divisor identity. |
| `Papers/arxiv_2609_03961/BruedernPerelliCahenMellin.lean` | Complex Cahen–Mellin identity on $\mathrm{Re}(s) = 2$ and horizontal/vertical integrand bounds under `GeneralizedRiemannHypothesis`. |
| `Papers/arxiv_2609_03961/BruedernPerelliContour.lean` | Shifted Cahen–Mellin contour formula on $\mathrm{Re}(s) = \frac{1}{4} + \delta$ and Farey-center character decomposition. |
| `Papers/arxiv_2609_03961/BruedernPerelliGaussianPlancherel.lean` | Truncated Gaussian Bessel–Plancherel inequality and logarithmic-phase moment estimates. |
| `Papers/arxiv_2609_03961/BruedernPerelliFourierKernel.lean` | Dyadic arctan-phase kernel estimates on $[0, U]$. |
| `Papers/arxiv_2609_03961/BruedernPerelliPlancherel.lean` | General $\sqrt{d}$ Gauss sum bound, reduced-residue orthogonality, and `[BP, Lemma 3]` dyadic mean-square discrepancy bound under `GeneralizedRiemannHypothesis`. |
| `Papers/arxiv_2609_03961/BruedernPerelliFourthMoment.lean` | Measurability of `majorArcs`/`minorArcs` and unconditional fourth-moment bounds for $\tilde S^*$ on $[0, 1]$ and $\mathfrak{m}(Q)$. |
| `Papers/arxiv_2609_03961/BruedernPerelliLemma4.lean` | Conditional mean-square discrepancy bounds (`[BP, Lemma 4]`, `eq:BP-lemma4`) on $\mathfrak{M}(Q)$ and $[0, 1]$. |
| `Papers/arxiv_2609_03961/ThreeSquarefree.lean` | Positivity $\mathfrak{S}_3(N) > 0$, error bounds $E_4$ (`[BP, (42)]`) and $E_5$, Corollary `cor:r3` (`eq:r3`) via `exists_sqfreeRepCount_three_sub_mainTerm_le_of_grh` and Dirichlet-`GRH`-discharged `exists_sqfreeRepCount_three_sub_mainTerm_le`, and non-vacuity checks. |

## Main Source-to-Lean Correspondence

| Paper Item | Lean Declaration (`Papers.arxiv_2609_03961.*`) |
| :--- | :--- |
| `thm:main` (`eq:main-bound`) | `exists_sqfreeExpSum_rat_approx_bound` |
| `thm:minor` (`eq:minor-bound`) | `exists_sqfreeExpSum_minorArcs_pointwise_bound`, `exists_sqfreeExpSum_minorArcs_bound` |
| `rem:coprime` | `exists_norm_sqfreeExpSum_half_sub_le`, `not_sqfreeExpSum_bound_without_coprime` |
| `rem:sharp` | `exists_sqfreeExpSum_inv_even_lower`, `norm_sqfreeExpSum_inv_prime_sq_sub_le`, `exists_sqfreeExpSum_inv_prime_sq_lower` |
| `lem:geometric`–`lem:completion` | `norm_sum_Icc_stdExp_le_min_inv_two_distInt`, `exists_sum_min_inv_two_distInt_le`, `exists_trigPoly_majorant`, `exists_coprime_rat_approx`, `exists_primeCounting_two_mul_sub_ge`, `norm_gaussSum_legendre_prod_le`, `exists_norm_sum_legendre_prod_le`, `exists_norm_sum_legendre_prod_mul_stdExp_le` |
| `prop:sieve` (`eq:sieve-bound`) | `exists_squareSieve_bound` |
| `prop:minor` (`eq:minor-prop`) | `exists_sqfreeExpSum_minor_approx_bound` |
| `cor:Xi` (`eq:Xi-sup`) | `exists_abelSqfreeExpSum_minorArcs_bound`, `exists_majorArcDiscrepancy_minorArcs_bound` |
| `cor:r3` (`eq:r3`) | `exists_sqfreeRepCount_three_sub_mainTerm_le`, `exists_sqfreeRepCount_three_sub_mainTerm_le_of_grh` |

## Verification

- `lake build`
- `lake exe runLinter --no-build`
- `lake exe axioms --root Papers`

## Formalization Notes

Source checked: `squarefree_rzz_arxiv.tex` (`arXiv:2609.03961`,
Nicolas Robles, Alexandru Zaharescu, Dirk Zeindler, *On the exponential sum over squarefree
integers*).
