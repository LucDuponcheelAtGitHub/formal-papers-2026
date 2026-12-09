# Lean 4 Formalization of `arXiv:2604.27362`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Shisheng Li's note *"A note on the parameter $\ell$ in Buchbinder--Feldman's deterministic submodular matroid algorithm"* (`arXiv:2604.27362v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A note on the parameter $\ell$ in Buchbinder--Feldman's deterministic submodular matroid algorithm*
- **Author(s)**: Shisheng Li
- **Copyright**: Copyright © 2026 Shisheng Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.27362v1 (`arXiv:2604.27362v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Formalized Results

All declarations live in `namespace Papers.arxiv_2604_27362` and are re-exported by `Papers/arxiv_2604_27362.lean`, built on canonical `Mathlib`, `TauCeti`, `CslibFrontier`, and `PaperLib` carriers (`Matroid`, `Cslib.Algorithms.Lean.Submodular.IsSubmodular`, `TauCeti.IsSubmodular`, and `Matroid.IsBase.exists_exchange_equiv`).

In addition to all elementary inequalities of Sections 3--6 (including the paper's Hermite--Hadamard integral proof of Lemma 1, the full $O(\ell^{-4})$ asymptotic agreement of Theorem 4, and the sharp threshold asymptotics of Proposition 5), this formalization proves Buchbinder--Feldman's idealized non-oblivious local search guarantee (`[BF24, Proposition 1.1]`, Equation (1)) directly under standard Lean axioms so that Propositions 2 and 5 are established end-to-end on genuine finite matroids and monotone submodular set functions.

| Source Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2604_27362.*`) |
| :--- | :--- |
| Eq. (1) (`eq:bf-guarantee`, L91--95) & [BF24, Prop. 1.1] | `BasePartition`, `bfWeight`, `bfPotential`, `IsBFLocalOpt`, `exists_bfLocalOpt`, `bf_localOpt_guarantee` |
| Eq. (2) (`eq:bf-loose`, L99--110) | `ellBF`, `bf_loose_bound`, `phi_ellBF_le` |
| Lemma 1 (`lem:poly-szego`, Eq. (4), L223--282) | `hermite_hadamard_concave_integral`, `one_sub_mul_log_eq_integral`, `integral_div_add_le_midpoint`, `one_sub_mul_log_le_log_one_add_inv_two_mul`, `polya_szego_bound`, `bf24_lemma1pp_inv`, `bf24_lemma1pp`, `bf24_lemma1` |
| Remark on $e < (1 + 1/n)^{n + 1/2}$ (L232--246) | `exp_one_lt_one_add_inv_rpow_add_half` |
| Proposition 2 (`prop:ps`, L288--312) | `ellPS`, `phi_ellPS_le`, `prop_ps`, `exists_prop_ps` |
| Lemma 3 (`lem:tail4`, Eq. (8), L327--346) & Remark (L470--472) | `logAltSum`, `log_one_add_ge_logAltSum_even`, `log_tail4` |
| Theorem 4 (`thm:sharp`, Eq. (9), L348--392) | `sharpExpArg`, `sharpBound`, `sharp_bound`, `bf24_sharp_inv`, `bf24_sharp`, `sharpBound_asymptotic`, `phi_asymptotic`, `sharpBound_sub_phi_isBigO`, `exp_sharpExpArg_sub_phi_div_exp_inv_isBigO` |
| Proposition 5 (`prop:sharp`, L394--457) | `strictAntiOn_phi`, `tendsto_phi_atTop`, `bijOn_phi`, `ellStar`, `ellTilde`, `ellStar_eq_ceil_ellTilde`, `ellStar_eq_one_of_le`, `ellStar_le_ellPS`, `ellPS_sub_one_le_ellStar`, `ellTilde_asymptotic`, `prop_sharp_integer_not_isBigO`, `prop_sharp_integer_asymptotic`, `ellStar_sub_asymptotic_isBigO_one`, `sharp_certificate`, `prop_sharp_guarantee`, `exists_prop_sharp`, `ellStar_le_iff_bf_guarantee` |
| Section 5 query contraction & Table 1 (L496--545) | `query_contraction_ps`, `table1_eps_one_tenth`, `table1_eps_one_twentieth`, `table1_eps_one_hundredth`, `table1_eps_one_thousandth`, `table1_eps_one_ten_thousandth` |
| Section 6 elementary log lemmas (L564--593) | `log_weak`, `log_pade`, `log_tail4`, `bf24_lemma1`, `bf24_lemma1pp`, `bf24_lemma1pp_inv`, `bf24_sharp`, `bf24_sharp_inv` |
| Joint non-vacuity witness | `nonvacuity_submodular_matroid_witness` |

## Formalization Notes

- **Real-valued vs. integer-rounded asymptotic in Proposition 5 (`prop:sharp`, `main.tex:394-412`, `arXiv:2604.27362v1`):**
  In the statement of Proposition 5 (`main.tex:398-411`), $\ell_\star(\varepsilon)$ is defined as the smallest *integer* $\ell \ge 1$ satisfying $(1 + 1/\ell)^{-\ell} \le e^{-1} + \varepsilon$, and the display equation asserts $\ell_\star(\varepsilon) = \frac{1}{2e\varepsilon} - \frac{5}{12} + O(\varepsilon)$ as $\varepsilon \to 0^+$. As the Introduction (`main.tex:146-150`) and the proof of Proposition 5 (`main.tex:424-451`) explain, the $O(\varepsilon)$ asymptotic holds for the unique real solution $\tilde{\ell}(\varepsilon) \ge 1$ of $(1 + 1/\tilde{\ell})^{-\tilde{\ell}} = e^{-1} + \varepsilon$, while the integer threshold satisfies $\ell_\star(\varepsilon) = \lceil \tilde{\ell}(\varepsilon) \rceil$. Because $\lceil \tilde{\ell}(\varepsilon) \rceil - \tilde{\ell}(\varepsilon)$ takes the value $1/2$ along the sequence $\varepsilon_m = \phi(m + 3/2) - e^{-1} \to 0^+$, the integer quantity $\ell_\star(\varepsilon) - (\frac{1}{2e\varepsilon} - \frac{5}{12})$ does not tend to $0$ and is not $O(\varepsilon)$ as $\varepsilon \to 0^+$.
  - Disproof of the unrounded integer $O(\varepsilon)$ statement under standard Lean axioms: `Papers.arxiv_2604_27362.prop_sharp_integer_not_isBigO`.
  - Sharp real-valued asymptotic: `Papers.arxiv_2604_27362.ellTilde_asymptotic`.
  - Repaired integer-valued asymptotic ($\ell_\star(\varepsilon) = \lceil \frac{1}{2e\varepsilon} - \frac{5}{12} + r(\varepsilon) \rceil$ with $r(\varepsilon) = O(\varepsilon)$ and $\ell_\star(\varepsilon) - (\frac{1}{2e\varepsilon} - \frac{5}{12}) = O(1)$): `Papers.arxiv_2604_27362.prop_sharp_integer_asymptotic` and `Papers.arxiv_2604_27362.ellStar_sub_asymptotic_isBigO_one`.
- **Buchbinder--Feldman Algorithm 2 discretization slack (`main.tex:81-88, 193-216`):**
  Following Section 2 of the note, the formalization models the idealized non-oblivious local search (Algorithm 1 / Proposition 1.1 of [BF24]) and isolates the $(1 + 1/\ell)^{-\ell}$ approximation gap $\varepsilon$; Algorithm 2's separate discretization slack ($2\varepsilon \cdot f(\mathrm{OPT})$) is not analyzed in the note and is noted here for scope clarity.

## Module Structure

- `Papers/arxiv_2604_27362.lean`: root re-export module.
- `Papers/arxiv_2604_27362/Defs.lean`: analytic definitions (`phi`, `bfRatio`, `ellBF`, `ellPS`, `sharpExpArg`, `sharpBound`) and local search definitions (`BasePartition`, `bfWeight`, `bfPotential`, `IsBFLocalOpt`).
- `Papers/arxiv_2604_27362/PolyaSzego.lean`: Lemma 1 (Hermite--Hadamard proof), classical $e < (1 + 1/n)^{n + 1/2}$ bound, Buchbinder--Feldman's loose bound, analytic Proposition 2, and Section 5 query contraction.
- `Papers/arxiv_2604_27362/SharpBound.lean`: Lemma 3, Theorem 4 (upper bound and $O(\ell^{-4})$ asymptotic agreement), strict bijectivity of $\phi$, `ellStar`/`ellTilde`, Proposition 5 asymptotics and rounding note, constructive certificate, and Table 1 verifications.
- `Papers/arxiv_2604_27362/SubmodularMatroid.lean`: Buchbinder--Feldman [BF24, Proposition 1.1], Propositions 2 and 5 on finite matroids and monotone submodular functions, and the non-degenerate joint-hypothesis witness.

## Related formalizations

- [https://github.com/daizisheng/bf24-note](https://github.com/daizisheng/bf24-note) — Independent Lean 4 formalization referencing arXiv:2604.27362.
