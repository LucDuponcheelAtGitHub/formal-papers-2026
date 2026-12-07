# Chain Covers in the Boolean Lattice (`arXiv:2606.29385`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *"Chain Covers in the Boolean Lattice"* by Zoltán Lóránt Nagy and
Balázs Patkós (`arXiv:2606.29385`), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

See `## Formalization Notes` (`None.`).

Source: Zoltán Lóránt Nagy and Balázs Patkós, *"Chain Covers in the Boolean Lattice"*,
`arXiv:2606.29385` (`chain_covers.tex`).

## Source & Attribution

- **Title**: *Chain Covers in the Boolean Lattice*
- **Author(s)**: Zoltán Lóránt Nagy, Balázs Patkós
- **Copyright**: Copyright © 2026 Zoltán Lóránt Nagy, Balázs Patkós (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.29385 (`arXiv:2606.29385v2`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, lemma, proposition, theorem, conjecture, and open question of
`chain_covers.tex` is formalized under standard Lean axioms:

- **Section 1**: Definition 1.1 ($N(n, r)$), maximal chains and the permutation model, gap vectors,
  multinomial chain enumeration $|\mathcal{P}_{\mathbf{a}}| = \binom{n}{a_0, \ldots, a_r}$,
  layered maximum $M(n, r)$, Proposition 1.2 ($N(n, r) \ge M(n, r)$), Conjecture 1.3, total
  $r$-chain count bounds $(r + 1)^n - (r + 1) r^n \le T(n, r) \le (r + 1)^n$, Theorem 1.4,
  Theorem 1.5, and Proposition 1.6.
- **Section 2**: Theorem 2.1 (Lovász–Stein fractional set-cover rounding, also exported as a
  general library result in `PaperLib.Combinatorics.SetFamily.LovaszStein`), Lemma 2.2
  ($O_r((n \log n)^{r/2})$ dense gap types), the uniform fractional cover on maximal chains,
  the rounding/discarding proof of Theorem 1.4, the uniform and variable-$r$ rounding bounds
  (Section 2.5), and Section 2.6 small-value computations: exact balanced formulas for all
  $M(n, 2)$ ($1 \le n \le 9$) and $M(6, 3) = 180$, exact values $N(n, 2)$ for $1 \le n \le 5$
  including the first failure of equality $M(5, 2) = 30 < 31 = N(5, 2)$. (The larger
  exhaustive-search table entries $N(6, 2) = 90$, $N(7, 2) = 210$, $N(8, 2) = 560$,
  $N(9, 2) = 1680$, and $N(6, 3) > 180$ in Section 2.6 are reported in the paper as computational
  observations unused in any proof and are not reproduced by exhaustive search here.)
- **Section 3**: Theorem 3.1 ($N(n, n - t) \le n! / t$ for $n > t \ge 1$), the near-maximal
  layered formula $M(n, n - t) = n! / 2^{t - 1}$, Proposition 1.6 ($N(n, n - 2) = n! / 2$ for
  $n \ge 3$), subcube hitting numbers $g(m, d)$, density $\gamma_d(m)$ and existence of the limit
  $\gamma_d$, the adjacent-pair swap orbit lower bound (Equation (1)), inverse Lehmer codes and
  parity vectors, total variation convergence $d_{\mathrm{TV}}(W_n, \mathrm{Bin}(n - 1, 1/2)) \to 0$,
  and Theorem 1.5 ($N(n, n - d - 1) = (\gamma_d + o(1)) n!$).
- **Section 4**: Open Question 4.1 (`TwoTermChainCoverQuestion`).

## Module Map

| File | Contents |
| --- | --- |
| `Papers/arxiv_2606_29385.lean` | Top-level export module |
| `Papers/arxiv_2606_29385/Defs.lean` | Chains in $B_n = 2^{[n]}$, $N(n, r)$, maximal chains, permutations, gap vectors, $M(n, r)$, Conjecture 1.3, Question 4.1 |
| `Papers/arxiv_2606_29385/LayeredBound.lean` | Multinomial count $|\mathcal{P}_{\mathbf{a}}| = \binom{n}{a_0, \ldots, a_r}$, extension fiber counts, Proposition 1.2 |
| `Papers/arxiv_2606_29385/FixedLength.lean` | Theorem 2.1, Lemma 2.2, uniform fractional cover, Section 2.5 uniform/variable-$r$ bounds, Theorem 1.4, balanced $M(n, 2)$ and $M(6, 3)$ |
| `Papers/arxiv_2606_29385/InversionCover.lean` | Modular inversion classes, Theorem 3.1 ($N(n, n - t) \le n! / t$), $M(n, n - t) = n! / 2^{t - 1}$, Proposition 1.6 |
| `Papers/arxiv_2606_29385/LehmerParityTV.lean` | Inverse Lehmer code bijection, parity vectors, coordinate-permutation averaging, TV distance convergence |
| `Papers/arxiv_2606_29385/NearMaximal.lean` | Subcube hitting $g(m, d)$, $\gamma_d$, Equation (1) lower bound, Lehmer subcube cover, Theorem 1.5 |
| `Papers/arxiv_2606_29385/SmallValues.lean` | Total $r$-chain bounds on $T(n, r)$, $N(n, 2)$ for $1 \le n \le 4$, and $N(5, 2) \le 31$ |
| `Papers/arxiv_2606_29385/SmallValuesLower.lean` | Exact lower bound $N(5, 2) > 30$, $N(5, 2) = 31$, and strict inequality $M(5, 2) < N(5, 2)$ |
| `PaperLib/Combinatorics/SetFamily/LovaszStein.lean` | Reusable Lovász–Stein fractional set-cover rounding theorem |

## Main Results Correspondence

| Paper Reference | Lean Declaration (in `Papers.arxiv_2606_29385`) |
| --- | --- |
| Definition 1.1 (`chain_covers.tex:83-85`) | `ChainCovers`, `IsChainCover`, `chainCoverNumber` |
| Proposition 1.2 | `layeredMax_le_chainCoverNumber` |
| Conjecture 1.3 | `FixedLengthChainCoverConjecture` |
| Theorem 1.4 | `chainCoverNumber_fixed_length_upper_bound`, `eventually_chainCoverNumber_le_fixed_length` |
| Theorem 1.5 | `near_maximal_chainCover_tendsto_of_tendsto`, `near_maximal_chainCover_asymptotic_of_tendsto`, `near_maximal_chainCover_tendsto`, `near_maximal_chainCover_tendsto_sub_t` |
| Proposition 1.6 | `chainCoverNumber_sub_two`, `chainCoverNumber_sub_two_real` |
| Theorem 2.1 | `lovasz_stein_fractional_cover`, `lovasz_stein_fractional_cover_of_inter_le`, `lovasz_stein_fractional_cover_log` |
| Lemma 2.2 | `card_denseGapTypes_le`, `card_denseGapTypes_isBigO` |
| Section 2.5 uniform & variable-$r$ bounds (`chain_covers.tex:422-439`) | `chainCoverNumber_le_layeredMax_mul_harmonic_choose`, `chainCoverNumber_le_layeredMax_mul_one_add_log_choose`, `chainCoverNumber_le_layeredMax_mul_one_add_mul_log`, `chainCoverNumber_le_harmonic_dense_add_sparse` |
| Section 2.6 small values (`chain_covers.tex:443-466`) | `layeredMax_eq_balanced`, `layeredMax_1_2`–`layeredMax_9_2`, `layeredMax_6_3`, `chainCoverNumber_1_2`–`chainCoverNumber_5_2`, `exists_layeredMax_lt_chainCoverNumber` |
| Theorem 3.1 | `mul_chainCoverNumber_sub_le_factorial`, `chainCoverNumber_sub_le_factorial_div` |
| Equation (1) (`chain_covers.tex:596-601`) | `chainCoverNumber_near_maximal_lower_bound` |
| Question 4.1 (`chain_covers.tex:814-824`) | `TwoTermChainCoverQuestion` |
