# Monogenity of the Irreducible Factors of $(k,t)$-Fibonacci and $(k,t)$-Lucas Polynomials

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Michail Karatarakis and Sumandeep Kaur, *"Monogenity of the irreducible factors of $(k,t)$-Fibonacci and $(k,t)$-Lucas polynomials"*, `arXiv:2609.38844`.

## Source & Attribution

- **Title**: *Monogenity of the irreducible factors of $(k,t)$-Fibonacci and $(k,t)$-Lucas polynomials*
- **Author(s)**: Michail Karatarakis, Sumandeep Kaur
- **Copyright**: Copyright © 2026 Michail Karatarakis, Sumandeep Kaur (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.38844 (`arXiv:2609.38844v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

- `PaperLib/NumberTheory/Cyclotomic/SubfieldMonogenity.lean`: General characteristic-zero formalization of monogenity for proper subfields $\mathbb{Q}(\zeta + c \zeta^{-1}) < \mathbb{Q}(\zeta)$ of cyclotomic fields, together with the specializations to $\mathbb{Q}(\zeta + \zeta^{-1})$, $\mathbb{Q}(\zeta - \zeta^{-1})$, and root-of-unity criteria.
- `Papers/arxiv_2609_38844/Defs.lean`: Monogenic polynomials (`IsMonogenicPoly`), $(k,t)$-Fibonacci and $(k,t)$-Lucas polynomials (`genFibonacciPoly`, `genLucasPoly`), Dickson polynomials (`dicksonFirst`, `dicksonSecond`), Chebyshev polynomials (`chebyshevT`, `chebyshevU`, `chebyshevC`, `chebyshevS`), $\zeta_n = e^{2\pi i / n}$ (`zeta`), and characteristic polynomials $\chi_{x,a}$ (`charPoly`).
- `Papers/arxiv_2609_38844/CyclotomicEngine.lean`: Specializations of the Section 2 cyclotomic monogenity engine to $\mathbb{C}$ (`prop_main`, `lem_shift`, `lem_degree`, `lem_proper`, `prop_critA`, `cor_washington`, `prop_critB`, `cor_nakahara`) and the Remark 2.9 analysis (`remark_2_9_counterexample_five`, `remark_2_9_repaired_alpha`, `remark_2_9_repaired_neg_I_zeta`).
- `Papers/arxiv_2609_38844/Dickson.lean`: Section 3 Dickson polynomial degrees, monicity, $(k,t)$-identities, Binet formulas, rescaling lemmas, characteristic-root distinctness and power identities, and Section 4 Chebyshev identities.
- `Papers/arxiv_2609_38844/MainResults.lean`: Theorem 1.2 (all four parameter regimes and unified statement), Theorem 1.1 / Corollary 1.3 (classical Fibonacci and Lucas polynomials), Corollary 4.2 (Chebyshev polynomials), and unconditional non-degenerate joint-hypothesis witness theorems.
- `Papers/arxiv_2609_38844.lean`: Root export module.

## Paper-to-Lean Declaration Map

| Paper item | Lean declaration(s) |
| --- | --- |
| Monogenic polynomial (Section 1) | `Papers.arxiv_2609_38844.IsMonogenicPoly`, `isMonogenicPoly_def` |
| Theorem 1.1 (`thm:CGH`) | `Papers.arxiv_2609_38844.cor_CGH`, `cor_CGH_fibonacci`, `cor_CGH_lucas` |
| Eq. (1) (`eq:ktdef`) | `Papers.arxiv_2609_38844.genFibonacciPoly`, `genLucasPoly`, `genFibonacciPoly_one_one`, `genLucasPoly_one_one` |
| Notations ($\zeta_n$, Section 1) | `Papers.arxiv_2609_38844.zeta`, `zeta_def` |
| Theorem 1.2 (`thm:main`) | `Papers.arxiv_2609_38844.thm_main`, `thm_main_pos_fibonacci`, `thm_main_pos_lucas`, `thm_main_neg_fibonacci`, `thm_main_neg_lucas` |
| Corollary 1.3 (`cor:CGH`) | `Papers.arxiv_2609_38844.cor_CGH`, `cor_CGH_fibonacci`, `cor_CGH_lucas` |
| Proposition 2.1 (`prop:main`) | `Papers.arxiv_2609_38844.prop_main` |
| Lemma 2.2 (`lem:shift`) | `Papers.arxiv_2609_38844.lem_shift` |
| Lemma 2.3 (`lem:degree`) | `Papers.arxiv_2609_38844.lem_degree` |
| Lemma 2.4 (`lem:proper`) | `Papers.arxiv_2609_38844.lem_proper` |
| Proposition 2.5 (`prop:critA`) | `Papers.arxiv_2609_38844.prop_critA` |
| Corollary 2.6 (`cor:washington`) | `Papers.arxiv_2609_38844.cor_washington` |
| Proposition 2.7 (`prop:critB`) | `Papers.arxiv_2609_38844.prop_critB` |
| Corollary 2.8 (`cor:nakahara`) | `Papers.arxiv_2609_38844.cor_nakahara` |
| Remark 2.9 (Section 2) | `Papers.arxiv_2609_38844.remark_2_9_counterexample_five`, `remark_2_9_repaired_alpha`, `remark_2_9_repaired_neg_I_zeta` |
| Definition 3.1 (`def:dickson`) | `Papers.arxiv_2609_38844.dicksonFirst`, `dicksonSecond`, `dicksonFirst_monic`, `dicksonSecond_monic`, `dicksonFirst_natDegree`, `dicksonSecond_natDegree` |
| Lemma 3.2 (`lem:kt-is-dickson`) | `Papers.arxiv_2609_38844.lem_kt_is_dickson_fibonacci`, `lem_kt_is_dickson_lucas` |
| Lemma 3.3 (`lem:binet`) | `Papers.arxiv_2609_38844.lem_binet_first`, `lem_binet_second`, `lem_binet_eq_first`, `lem_binet_eq_second` |
| Lemma 3.4 (`lem:rescale`) | `Papers.arxiv_2609_38844.lem_rescale`, `lem_rescale_root` |
| Remark on $\chi_{x,a}$ (Section 3) | `Papers.arxiv_2609_38844.charPoly`, `exists_roots_charPoly` |
| Lemma 3.5 (`lem:nondeg`) | `Papers.arxiv_2609_38844.lem_nondeg` |
| Lemma 3.6 (`lem:alpha`) | `Papers.arxiv_2609_38844.lem_alpha_first`, `lem_alpha_second` |
| Definition 4.1 (`def:cheb`) | `Papers.arxiv_2609_38844.chebyshevT`, `chebyshevU`, `chebyshevC`, `chebyshevS`, `chebyshevC_eq_dicksonFirst`, `chebyshevS_eq_dicksonSecond`, `chebyshevU_eq_chebyshevS_comp`, `two_mul_chebyshevT_eq_chebyshevC_comp` |
| Corollary 4.2 (`cor:cheb`) | `Papers.arxiv_2609_38844.cor_cheb_part1`, `cor_cheb_part2` |
| Non-vacuity witnesses | `Papers.arxiv_2609_38844.witness_thm_main_pos_fibonacci`, `witness_thm_main_pos_lucas`, `witness_thm_main_neg_fibonacci`, `witness_thm_main_neg_lucas`, `witness_cor_cheb_part2`, `witness_prop_main` |

## Formalization Notes

- **Remark 2.9 (`monogenity_of_generalized_k_t_fibonaccis_seq.tex:298-306`, `arXiv:2609.38844`):** Under the paper's standing notation $\zeta_m := e^{2\pi i / m}$ (Section 1, line 94), Remark 2.9 states that for odd $n > 1$ and $\alpha = i \zeta_n$, one has $\alpha - \alpha^{-1} = -i(\zeta_{2n} + \zeta_{2n}^{-1})$. With the fixed choice $\zeta_m = e^{2\pi i / m}$, this literal equality does not hold in general because $-\zeta_n = e^{2\pi i (n+2)/(2n)}$ is a primitive $2n$-th root of unity (a Galois conjugate of $\zeta_{2n}$), rather than $\zeta_{2n} = e^{2\pi i / (2n)}$ itself; for example at $n = 5$, $\mathrm{Im}(\alpha - \alpha^{-1}) = 2\cos(2\pi/5) > 0$ whereas $\mathrm{Im}(-i(\zeta_{10} + \zeta_{10}^{-1})) = -2\cos(\pi/5) < 0$. This is formalized in `Papers.arxiv_2609_38844.remark_2_9_counterexample_five`. Both repaired versions of the remark hold and yield the intended application of Corollary 2.8:
  1. Keeping $\alpha = i \zeta_n$, we have $\alpha - \alpha^{-1} = -i((-\zeta_n) + (-\zeta_n)^{-1})$ with $-\zeta_n$ a primitive $2n$-th root of unity and $\mathcal{O}_{\mathbb{Q}(\alpha - \alpha^{-1})} = \mathbb{Z}[\alpha - \alpha^{-1}]$ (`Papers.arxiv_2609_38844.remark_2_9_repaired_alpha`).
  2. Taking $\alpha' = -i \zeta_{2n}$ instead gives a primitive $4n$-th root of unity with $\alpha' - \alpha'^{-1} = -i(\zeta_{2n} + \zeta_{2n}^{-1})$ and $\mathcal{O}_{\mathbb{Q}(-i(\zeta_{2n} + \zeta_{2n}^{-1}))} = \mathbb{Z}[-i(\zeta_{2n} + \zeta_{2n}^{-1})]$ (`Papers.arxiv_2609_38844.remark_2_9_repaired_neg_I_zeta`).
