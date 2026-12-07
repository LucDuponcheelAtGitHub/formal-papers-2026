# Lean 4 Formalization: *On the exponential sum over squarefree integers* (`arXiv:2609.03961v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Nicolas Robles, Alexandru Zaharescu,
and Dirk Zeindler, *On the exponential sum over squarefree integers* (`arXiv:2609.03961v1`,
`squarefree_rzz_arxiv.tex`), inside
`namespace Papers.arxiv_2609_03961`. Sections 1–5 and Corollary 6.1 are proved unconditionally,
alongside explicit `(hGRH : GeneralizedRiemannHypothesis)` conditional versions (including
`exists_sqfreeRepCount_three_sub_mainTerm_le_of_grh`); the headline ternary asymptotic Corollary 6.2
(`exists_sqfreeRepCount_three_sub_mainTerm_le`) is conditional on the Generalized Riemann
Hypothesis for Dirichlet `L`-functions (see `## Axioms`).

## Scope & Conditional Assumptions

- **Unconditional results (Sections 1–5 and Corollary 6.1)**: All Section 1 identities and
  sharpness/coprimality remarks (Remarks 1.1–1.2), all eight Section 2 auxiliary lemmas
  (Lemmas 2.1–2.8), the Section 3 square-sieve estimate (Proposition 3.1),
  the Section 4 minor-arc estimates (Proposition 4.1 and Theorem 1.2), the Section 5 rational
  approximation theorem (Theorem 1.1), and the Section 6 minor-arc discrepancy supremum bound
  (Corollary 6.1) are proved unconditionally under standard Lean axioms.
- **Conditional ternary representation asymptotic (Corollary 6.2)**:
  `exists_sqfreeRepCount_three_sub_mainTerm_le_of_grh` proves the Corollary 6.2 asymptotic under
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

- `Papers.arxiv_2609_03961.exists_sqfreeRepCount_three_sub_mainTerm_le` (unconditionalized from `Papers.arxiv_2609_03961.exists_sqfreeRepCount_three_sub_mainTerm_le_of_grh` via `PaperLib.DirichletCharacter.re_eq_half_of_LFunction_eq_zero`, the registered Dirichlet `GRH` megatheorem in `PaperLib.NumberTheory.LSeries.GeneralizedRiemannHypothesis`) — Corollary 6.2 (`squarefree_rzz_arxiv.tex:1093`): `"Let $N$ be a positive integer, and assume the generalized Riemann hypothesis for Dirichlet $L$-functions."`

## Source & Attribution

- **Title**: *On the exponential sum over squarefree integers*
- **Author(s)**: Nicolas Robles, Alexandru Zaharescu, Dirk Zeindler
- **Copyright**: Copyright © 2026 Nicolas Robles, Alexandru Zaharescu, Dirk Zeindler (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.03961 (`arXiv:2609.03961v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

| Module | Contents & Source Mapping |
| :--- | :--- |
| `Papers/arxiv_2609_03961/Defs.lean` | Core definitions (`logScale`, `halfDistCap`, `sqfreeExpSum`, `sqfreeRepCount`, `majorArcs`, `minorArcs`), Section 1 identities (Equations (1.3), (1.11), (1.12), (1.13)), and quadratic product characters (`quadProdChar`, `quadProdDirichletChar`). |
| `Papers/arxiv_2609_03961/SharpnessRemarks.lean` | Section 1 Remarks 1.1 and 1.2, establishing necessity of $(a, q) = 1$ and sharpness of both $N / q$ and $q$. |
| `Papers/arxiv_2609_03961/AuxiliaryLemmas.lean` | Section 2 auxiliary lemmas (Lemmas 2.1–2.8). |
| `Papers/arxiv_2609_03961/SquareSieve.lean` | Section 3 square-sieve bound (Proposition 3.1, Equation (3.6)) via finite Fejér majorization, Pólya–Vinogradov, character completion, and the triple-representation bound $R(\ell) \le (\log \ell / \log P)^2$. |
| `Papers/arxiv_2609_03961/MainTheorems.lean` | Sections 4–5 (Proposition 4.1, Theorem 1.2, Theorem 1.1, and joint non-vacuity witnesses). |
| `Papers/arxiv_2609_03961/BruedernPerelliDefs.lean` | Section 6 definitions and unconditional bounds: `abelSqfreeExpSum` (Equation (6.1)), Laplace representation, `bpMultG` (Equation (6.2)), `singularSeriesThree` (Equation (6.6)), `fareyCenter`, `majorArcApprox` (Equations (6.3)–(6.4)), `majorArcDiscrepancy`, and the cubic Fourier smoothing kernel integral. |
| `Papers/arxiv_2609_03961/MinorArcDiscrepancy.lean` | Section 6 Corollary 6.1 (Equation (6.5)) bounding $\tilde S(\alpha; N)$ and $\Xi(\alpha; N)$ on $\mathfrak{m}(Q)$ for $1 \le Q \le \frac{1}{2} N^{1/2}$. |
| `Papers/arxiv_2609_03961/BruedernPerelliMainTerm.lean` | Section 6 cubic reduction (`[BP, (38)]`) and unconditional major-arc main-term asymptotic (`[BP, (45), p. 610]`). |
| `Papers/arxiv_2609_03961/BruedernPerelliMeanSquare.lean` | Conditional Lindelöf vertical-strip bounds from `GeneralizedRiemannHypothesis`, squarefree Dirichlet $L$-series identity, pole residue at $s = 1$, and `bpMultG` divisor identity. |
| `Papers/arxiv_2609_03961/BruedernPerelliCahenMellin.lean` | Complex Cahen–Mellin identity on $\mathrm{Re}(s) = 2$ and horizontal/vertical integrand bounds under `GeneralizedRiemannHypothesis`. |
| `Papers/arxiv_2609_03961/BruedernPerelliContour.lean` | Shifted Cahen–Mellin contour formula on $\mathrm{Re}(s) = \frac{1}{4} + \delta$ and Farey-center character decomposition. |
| `Papers/arxiv_2609_03961/BruedernPerelliGaussianPlancherel.lean` | Truncated Gaussian Bessel–Plancherel inequality and logarithmic-phase moment estimates. |
| `Papers/arxiv_2609_03961/BruedernPerelliFourierKernel.lean` | Dyadic arctan-phase kernel estimates on $[0, U]$. |
| `Papers/arxiv_2609_03961/BruedernPerelliPlancherel.lean` | General $\sqrt{d}$ Gauss sum bound, reduced-residue orthogonality, and `[BP, Lemma 3]` dyadic mean-square discrepancy bound under `GeneralizedRiemannHypothesis`. |
| `Papers/arxiv_2609_03961/BruedernPerelliFourthMoment.lean` | Measurability of `majorArcs`/`minorArcs` and unconditional fourth-moment bounds for $\tilde S^*$ on $[0, 1]$ and $\mathfrak{m}(Q)$. |
| `Papers/arxiv_2609_03961/BruedernPerelliLemma4.lean` | Conditional mean-square discrepancy bounds (`[BP, Lemma 4]`, Equation (6.8)) on $\mathfrak{M}(Q)$ and $[0, 1]$. |
| `Papers/arxiv_2609_03961/ThreeSquarefree.lean` | Positivity $\mathfrak{S}_3(N) > 0$, error bounds $E_4$ (`[BP, (42)]`) and $E_5$, Corollary 6.2 (Equation (6.7)) via `exists_sqfreeRepCount_three_sub_mainTerm_le_of_grh` and Dirichlet-`GRH`-discharged `exists_sqfreeRepCount_three_sub_mainTerm_le`, and non-vacuity checks. |

## Main Source-to-Lean Correspondence

| Paper Item | Lean Declaration (`Papers.arxiv_2609_03961.*`) |
| :--- | :--- |
| Theorem 1.1 (Equation (1.8)) | `exists_sqfreeExpSum_rat_approx_bound` |
| Theorem 1.2 (Equation (1.9)) | `exists_sqfreeExpSum_minorArcs_pointwise_bound`, `exists_sqfreeExpSum_minorArcs_bound` |
| Remark 1.1 | `exists_norm_sqfreeExpSum_half_sub_le`, `not_sqfreeExpSum_bound_without_coprime` |
| Remark 1.2 | `exists_sqfreeExpSum_inv_even_lower`, `norm_sqfreeExpSum_inv_prime_sq_sub_le`, `exists_sqfreeExpSum_inv_prime_sq_lower` |
| Lemmas 2.1–2.8 | `norm_sum_Icc_stdExp_le_min_inv_two_distInt`, `exists_sum_min_inv_two_distInt_le`, `exists_trigPoly_majorant`, `exists_coprime_rat_approx`, `exists_primeCounting_two_mul_sub_ge`, `norm_gaussSum_legendre_prod_le`, `exists_norm_sum_legendre_prod_le`, `exists_norm_sum_legendre_prod_mul_stdExp_le` |
| Proposition 3.1 (Equation (3.6)) | `exists_squareSieve_bound` |
| Proposition 4.1 (Equation (4.1)) | `exists_sqfreeExpSum_minor_approx_bound` |
| Corollary 6.1 (Equation (6.5)) | `exists_abelSqfreeExpSum_minorArcs_bound`, `exists_majorArcDiscrepancy_minorArcs_bound` |
| Corollary 6.2 (Equation (6.7)) | `exists_sqfreeRepCount_three_sub_mainTerm_le`, `exists_sqfreeRepCount_three_sub_mainTerm_le_of_grh` |

## Verification

- `lake build`
- `lake exe runLinter --no-build`
- `lake exe axioms --root Papers`

## Formalization Notes

Source checked: `squarefree_rzz_arxiv.tex` (`arXiv:2609.03961v1`,
Nicolas Robles, Alexandru Zaharescu, Dirk Zeindler, *On the exponential sum over squarefree
integers*).
