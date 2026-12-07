# Weighted error-sum identities for periodic continued fractions and their generalizations (`arXiv:2601.07862v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Kevin Calderon and Nikita Kalinin, *Weighted error-sum identities for periodic continued fractions and their generalizations* (`FQtemplate25g.tex`, `arXiv:2601.07862v2`, updated `2026-08-03`), built over `Mathlib`, `TauCeti`, and `PaperLib`.

## Source & Attribution

- **Title**: *Weighted error-sum identities for periodic continued fractions and their generalizations*
- **Authors**: Kevin Calderon, Nikita Kalinin
- **Source**: [https://arxiv.org/abs/2601.07862](https://arxiv.org/abs/2601.07862), `arXiv:2601.07862v2` (submitted `2026-07-31`, updated `2026-08-03`; `arXiv math.NT (2026)`)
- **Copyright**: Copyright © 2026 Kevin Calderon and Nikita Kalinin, retained by the original authors under the source license.
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), canonical URL [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/), legal code [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: As provided in Section 5 of CC BY 4.0 ([https://creativecommons.org/licenses/by/4.0/legalcode#s5](https://creativecommons.org/licenses/by/4.0/legalcode#s5)), the source work and this adapted formalization are provided on an "as-is" basis without warranties or representations of any kind.
- **Modifications & Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2601_07862/`, `Papers/arxiv_2601_07862.lean`, and this `README.md` are an AI-generated formalization adapted from the source preprint. Mathematical definitions, statements, and proofs were translated and machine-checked in Lean 4 under `namespace Papers.arxiv_2601_07862`.
- **Non-Endorsement Notice**: No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Scope & Verification Status

- **Compiled-source coverage**: Every theorem, lemma, definition, corollary, remark, and displayed equation in the compiled body of `FQtemplate25g.tex` (`arXiv:2601.07862v2`, lines 1–1642, including Subsection 4.3 "A faster identity for $\log 2$") is formalized in Lean 4.
- **Axioms**: All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only, with zero `sorry`s, zero extra axioms, and zero conditional open-conjecture hypotheses.

## Module Structure

| Source Section (`FQtemplate25g.tex`) | Module | Contents |
|:--- |:--- |:--- |
| Reusable CF & Order Theory | `PaperLib.Algebra.ContinuedFractions.PurePeriodic` | Quadratic conjugates, purely periodic continued fractions, primitive periods, Galois's theorem (`1828`) |
| Reusable Multiplier Units | `PaperLib.Algebra.ContinuedFractions.MultiplierUnits` | Multiplier order $\mathcal{O}_\xi \subseteq \mathcal{O}_{\mathbb{Q}(\xi)}$, period unit $u = k_{N-1}\xi + k_{N-2} = \prod_{i=0}^{N-1} \xi_i$, fundamental unit theorem |
| Reusable Jacobi–Perron | `PaperLib.Algebra.ContinuedFractions.JacobiPerron.Convergence` | Multidimensional Jacobi–Perron algorithm, cumulative matrices, convergence criteria |
| Section 1 (`lines 106–247`, `929–935`, `1396–1399`) | `Papers.arxiv_2601_07862.ContinuedFractions` | Integer-indexed sequences (`cfCoeff`, `cfNumZ`, `cfDenZ`, `cfErr`), Lagrange's theorem (Theorem 1.1), Galois's theorem (Theorem 1.2), quadratic identity (Eq. (1.1)), linear identity, $\sqrt{2}$ and $\varphi$ witnesses |
| Section 2 (`lines 254–778`) | `Papers.arxiv_2601_07862.WeightedErrorSums` | Theorem 2.1 (`theorem3_cfErr_geom_decomposition`) with all three proofs (cyclic period matrices `M_r` and convergent matrix `R`, Vieta + Lemma 2.4 `lemma1_periodUnit_conj`, complete quotients + Corollary 2.5 `cfErr_geom_ratio_eq_conj`), `weightedErrorSum` $f_\xi(s)$, `subErrorSum` / `subErrorSumZ` $\beta_r(s)$, Theorem 2.3 (`theorem4_subErrorSumZ_eq`, `subErrorSum_eq_of_lt`, `subErrorSum_last_eq`), Corollary 2.6 ($\mathbb{Q}(\xi)$-rationality), supplementary converse criteria |
| Section 3a (`lines 780–884`) | `Papers.arxiv_2601_07862.AlgebraicUnits` | Multiplier-order fundamental unit theorem (Theorem 3.1), non-primitive powers, closed-form weighted error sums (`hasSum_weighted_cfErr_rpow_eq_periodUnit`, `hasSum_weighted_cfErr_rpow_eq_periodUnit_Icc`, `hasSum_weighted_cfErr_rpow_eq_periodUnit_pow`), all 5 table examples |
| Section 3b (`lines 885–921`) | `Papers.arxiv_2601_07862.PellUnitCriterion` | Rational and integral Pell equation recovery (`pell_eq_of_periodUnit`, `pell_int_pow_of_periodUnit`, `table_pell_int_pow_solutions`) and supplementary unit criteria (`isPurelyPeriodicWith_implies_periodUnit_isUnit`, `isPurelyPeriodic_of_periodCandidate_isUnit_two_le`, `isPurelyPeriodic_of_periodCandidate_abs_norm_eq_one`) |
| Section 4.1–4.2 (`lines 927–1274`) | `Papers.arxiv_2601_07862.EulerContinuedFractions` | Euler GCF quadratic error identity (Theorem 4.1), $b_n = 1$ & general-field telescoping (Remark 4.2, `lines 1044–1050`), Lemma 4.4 and $\pi - \pi^2/4$ Leibniz & digamma identities (Remark 4.5), $\ln 2$ alternating harmonic & digamma identities |
| Section 4.3 (`lines 1275–1386`) | `Papers.arxiv_2601_07862.EulerLogTwoIdentity` | Faster Euler-transformation continued fraction for $\log 2$ with negative partial numerators ($b_2 = -1/8$, $b_n = -1/(n(n-2)2^{2n-2})$) and series identities (`hasSum_log_two_faster_remainder`, `log_two_eq_faster_remainder_tsum`, `hasSum_log_two_faster_tail`, `log_two_eq_faster_tail_tsum`) |
| Section 5 (`lines 1388–1490`) | `Papers.arxiv_2601_07862.JacobiPerronExt` | Jacobi–Perron left-eigenvector geometric error decomposition & zero limit (Theorem 5.1), concrete `d = 3` cubic witness for constant digits `![5, 5]` |
| Umbrella Re-export | `Papers.arxiv_2601_07862` | Public re-export of all seven section modules |

## Formalization Notes

- **Compiled counter correspondence**: In `Papers.arxiv_2601_07862.WeightedErrorSums`, the Lean declaration names `theorem3_cfErr_geom_decomposition`, `theorem4_subErrorSumZ_eq`, and `lemma1_periodUnit_conj` reflect the source TeX labels and correspond to compiled **Theorem 2.1**, **Theorem 2.3**, and **Lemma 2.4**, respectively, in `arXiv:2601.07862v2`.
