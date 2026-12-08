# The Odlyzko--Poonen Conjecture on Irreducibility of Random Polynomials (`arXiv:2609.26771v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Constantin Kogler's proof of the Odlyzko--Poonen conjecture, the sharp reducibility rate, the autocorrelation modulo-$4$ rigidity theorem, and irreducibility of the noncyclotomic factor for random monic $0,1$-polynomials.

## Source & Attribution

- **Title**: *The Odlyzko-Poonen Conjecture on Irreducibility of Random Polynomials*
- **Author(s)**: Constantin Kogler
- **Copyright**: Copyright © 2026 Constantin Kogler (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.26771 (`arXiv:2609.26771v2`, updated 2026-10-15); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: Formalizes all theorems, propositions, lemmas, corollaries, and definitions of `arXiv:2609.26771v2` inside `namespace Papers.arxiv_2609_26771` unconditionally, without assuming RH or GRH.
- **Boundary and note details**: See [Formalization Notes](#formalization-notes) below for the $n = 1$ boundary clarification in Proposition 3.2 and Theorem 1.2, and for Remark 3.4.

## Axioms

All results are proved using only the standard Lean foundational axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external/megatheorem axioms (Voutier's effective Mahler measure bound is proved unconditionally in `PaperLib.NumberTheory.Height.Voutier`).

## Module Map

- `Papers/arxiv_2609_26771/Defs.lean` — Polynomial families `polyFinset`/`polySet` ($\mathcal{P}_n$) and `binPolyFinset`/`binPolySet` ($\mathcal{B}_n$), lifts/reductions (`modTwoLift`, `modTwoReduce`, `modFourReduce`), uniform probability formulas (`uniformOn_polySet_real`, `uniformOn_binPolySet_prod_real`), and `not_irreducible_map_rat_iff`.
- `Papers/arxiv_2609_26771/Rigidity.lean` — Modulo-$4$ autocorrelation rigidity (`prop_pairs` for Proposition 2.1, `thm_rigidity` for Theorem 1.3) and the Filaseta--Kalogirou difference-multiset estimate (`diffMultiset`, `diffMultisetCount`, `diffMultisetCount_bounds`, `cor_difference_multiset_count` for Corollary 2.2).
- `Papers/arxiv_2609_26771/FlipAndReciprocalTail.lean` — Twin factorization flip (`lem_flip` for Lemma 3.1) and reciprocal divisor tail bounds (`lem_reciprocal_degree_gcd`, `lem_reciprocal_degree` for Lemma 3.5).
- `Papers/arxiv_2609_26771/Separation.lean` — Uniform Mahler measure lower bound (`exists_mahler_lower_bound`), prime power root separation (`exists_prime_injOn_pow_roots`), $V(X^q)$ Mahler measure bound (`mahlerMeasure_pow_le_of_dvd_comp_X_pow`), and Breuillard--Varjú separation (`lem_BV_separation`, `lem_BV_separation_of_not_cyclotomic_dvd` for Lemma 3.3).
- `Papers/arxiv_2609_26771/ReciprocalFactor.lean` — Cyclotomic products (`IsCyclotomicProduct`), conditioning on $P_n + P_n^*$, and the noncyclotomic reciprocal-factor estimate (`prop_reciprocal_one`, `prop_reciprocal` for Proposition 3.2).
- `Papers/arxiv_2609_26771/CyclotomicDivisors.lean` — Cyclotomic divisor bound (`prob_cyclotomic_totient_ge_two_isBigO` for Equation (3.2)), exact binomial formulas for $P_n(-1) = 0$ (`prob_eval_neg_one_odd`, `prob_eval_neg_one_even`), and the Stirling asymptotic (`prob_eval_neg_one_sub_sqrt_isBigO`, `prob_eval_neg_one_sub_sqrt_isBigO_inv`).
- `Papers/arxiv_2609_26771/MainTheorems.lean` — Super-polynomial noncyclotomic decay (`eq_noncyclotomic` for Equation (3.1)), sharp reducibility expansion (`eq_asymptoticexpansion` for Equation (1.1)), Odlyzko--Poonen conjecture (`thm_main` for Theorem 1.1), and irreducibility of the noncyclotomic part (`thm_irred_fac_one`, `thm_irred_fac_unbounded`, `thm_irred_fac_deg_bound`, `thm_irred_fac` for Theorem 1.2).

## Source Correspondence

| Source item (`arXiv:2609.26771v2`) | Lean declaration(s) in `Papers.arxiv_2609_26771` |
| :--- | :--- |
| Theorem 1.1 (`sections/introduction.tex:17-20`) | `thm_main` |
| Equation (1.1) (`sections/introduction.tex:22-25`) | `eq_asymptoticexpansion` |
| Theorem 1.2 (`sections/introduction.tex:32-37`) | `thm_irred_fac`, `thm_irred_fac_one`, `thm_irred_fac_unbounded`, `thm_irred_fac_deg_bound` |
| Theorem 1.3 / Equation (1.2) (`sections/introduction.tex:48-54`) | `thm_rigidity` |
| Proposition 2.1 (`sections/autocorrelations-modulo-four.tex:10-17`) | `prop_pairs` |
| Corollary 2.2 (`sections/autocorrelations-modulo-four.tex:197-199`) | `diffMultisetCount_bounds`, `cor_difference_multiset_count` |
| Lemma 3.1 (`sections/reciprocal-factors-and-sharp-rate.tex:5-9`) | `lem_flip` |
| Proposition 3.2 (`sections/reciprocal-factors-and-sharp-rate.tex:52-63`) | `prop_reciprocal`, `prop_reciprocal_one` |
| Lemma 3.3 (`sections/reciprocal-factors-and-sharp-rate.tex:70-82`) | `lem_BV_separation`, `lem_BV_separation_of_not_cyclotomic_dvd` |
| Equation (3.1) (`sections/reciprocal-factors-and-sharp-rate.tex:200-203`) | `eq_noncyclotomic` |
| Equation (3.2) (`sections/reciprocal-factors-and-sharp-rate.tex:207-210`) | `prob_cyclotomic_totient_ge_two_isBigO` |
| Binomial & Stirling identities (`sections/reciprocal-factors-and-sharp-rate.tex:217-219`) | `prob_eval_neg_one_odd`, `prob_eval_neg_one_even`, `prob_eval_neg_one_sub_sqrt_isBigO`, `prob_eval_neg_one_sub_sqrt_isBigO_inv` |
| Lemma 3.5 / Equation (3.3) (`sections/reciprocal-factors-and-sharp-rate.tex:238-249`) | `lem_reciprocal_degree_gcd`, `lem_reciprocal_degree` |

## Formalization Notes

Source: Constantin Kogler, *"The Odlyzko--Poonen conjecture on irreducibility of random polynomials"*, `arXiv:2609.26771v2` (updated 2026-10-15). All results are proved using standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Boundary at $n = 1$ for $(\log n)^4$ (Proposition 3.2 and Theorem 1.2)**: In `arXiv:2609.26771v2`, Proposition 3.2 and the first part of Theorem 1.2 state bounds involving $C \exp(-c n / (\log n)^4)$ for all $n \ge 1$. At $n = 1$, $\log 1 = 0$, so $(\log n)^4$ vanishes in the denominator; moreover $\mathcal{P}_1 = \{X + 1\} = \{\Phi_2\}$ consists of a single cyclotomic polynomial, so no $P_1 \in \mathcal{P}_1$ admits an irreducible noncyclotomic factor $I$ (the event in Theorem 1.2 has probability $0$ at $n = 1$, and the event in Proposition 3.2 likewise has probability $0$). In Lean, the bounds dividing by $(\log n)^4$ are stated for $2 \le n$ (`prop_reciprocal`, `thm_irred_fac_unbounded`, and the first conjunct of `thm_irred_fac`), paired with exact $n = 1$ boundary lemmas `prop_reciprocal_one` and `thm_irred_fac_one` showing probability $0$. Part 2 of Theorem 1.2 ($\deg \Phi \le n^{\alpha}$ for $0 < \alpha < 1$) holds as stated for all $1 \le n$ (`thm_irred_fac_deg_bound`).
- **Lemma 3.3 (`lem_BV_separation`)**: Formalized directly with the threshold $T = (\log n)^4$ ($K = 1$) as stated in Lemma 3.3 of `arXiv:2609.26771v2`, combining Voutier's effective Mahler measure lower bound for large degrees with Northcott finiteness (`Polynomial.finite_mahlerMeasure_le`) for bounded degrees.
- **Illustrative Remark 3.4 (`sections/reciprocal-factors-and-sharp-rate.tex:223-233`)**: Section 3 includes an illustrative remark observing that inclusion--exclusion over finitely many cyclotomic factors yields higher-order expansions of $\mathbb{P}(P_n \text{ reducible})$. The formalization proves the paper's $O(n^{-3/2})$ Stirling asymptotic for $\mathbb{P}(P_n(-1) = 0)$ (`prob_eval_neg_one_sub_sqrt_isBigO`) and the $O(n^{-1})$ expansion of $\mathbb{P}(P_n \text{ reducible})$ (`eq_asymptoticexpansion`), without formalizing the explicit constants $B$ and $\delta_n$ in the $O(n^{-2})$ illustration of Remark 3.4.

## Related formalizations

- **Companion Lean formalization (Constantin Kogler)** ([https://github.com/ckkogler/odlyzko-poonen-lean](https://github.com/ckkogler/odlyzko-poonen-lean)) — Original Lean formalization referenced in arXiv:2609.26771; this Lean 4 package is an independent AI-generated formalization from the paper.
