# Length Bounds for MDS Algebraic Geometry Codes of Arbitrary Positive Genus (`arXiv:2610.39434v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Haojie Chen, Chuangqiang Hu, and Guorui Ma, *Length Bounds for MDS
Algebraic Geometry Codes of Arbitrary Positive Genus* (`arXiv:2610.39434v1`).

## Source & Attribution

- **Title**: *Length Bounds for MDS Algebraic Geometry Codes of Arbitrary Positive Genus*
- **Author(s)**: Haojie Chen, Chuangqiang Hu, and Guorui Ma
- **Copyright**: Copyright © 2026 Haojie Chen, Chuangqiang Hu, and Guorui Ma (retained under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/2610.39434> (`arXiv:2610.39434v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (<https://creativecommons.org/licenses/by/4.0/>, legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all compiled mathematical definitions, propositions, lemmas, theorems,
and corollaries in Sections 1–3 of `arXiv:2610.39434v1` (Section 4 poses open questions for future
work rather than formal theorem statements), carried out inside
`namespace Papers.arxiv_2610_39434`:

## Section-to-Module Mapping

| Source section & labels (`arXiv:2610.39434v1`) | Lean module | Main declarations |
|:--- |:--- |:--- |
| Sec. 1.1 (`\eqref{eq:small-degree}`) | `Papers/arxiv_2610_39434/GoppaDivisors.lean` | `dim_le_genus_of_degree_le` |
| Sec. 1.2 (`\label{prop:code-divisors}`, `\eqref{eq:degree-dimension}`, `\eqref{eq:mds-vanishing}`) | `Papers/arxiv_2610_39434/GoppaDivisors.lean` | `degree_and_dim_of_code_cutoffs`, `isMDS_goppaEvalCode_iff_forall_finset`, `isMDS_goppaEvalCode_iff_forall_divisor` |
| Sec. 1.3 (`\eqref{eq:J-h-N}`, `\eqref{eq:Abel-Jacobi}`, `\eqref{eq:Weil}`) | `Papers/arxiv_2610_39434/JacobianWeil.lean` | `PicZero`, `rationalPlaceFinset`, `abelJacobiMap`, `abelJacobiMap_injOn`, `abs_card_rationalPlaceFinset_sub_le`, `card_picZero_le` |
| Sec. 1.3 (`\label{thm:character-Weil}`, `\eqref{eq:Phi}`) | `Papers/arxiv_2610_39434/CharacterSums.lean` | `norm_sum_char_abelJacobi_le`, `charSumMax`, `norm_sum_char_le_charSumMax`, `charSumMax_le_of_forall`, `charSumMax_abelJacobi_le` |
| Sec. 2.1 (`\eqref{eq:elementary-symmetric}`) | `Papers/arxiv_2610_39434/CoefficientEstimate.lean` | `elemSymm`, `prod_one_add_mul_eq_sum_elemSymm`, `norm_elemSymm_div_choose_le`, `norm_elemSymm_le` |
| Sec. 2.2 (`\eqref{eq:subset-count}`, `\eqref{eq:Fourier-inversion}`, `\eqref{eq:subset-bound}`, `\eqref{eq:subset-positivity}`) | `Papers/arxiv_2610_39434/SubsetSums.lean`, `Papers/arxiv_2610_39434/NecessaryBounds.lean` | `subsetSumCount`, `card_mul_subsetSumCount_eq_sum_char`, `abs_card_mul_subsetSumCount_div_choose_sub_one_le_of_forall`, `subsetSumCount_pos_of_forall_of_lt`, `abs_card_mul_subsetSumCount_div_choose_sub_one_le`, `subsetSumCount_pos_of_lt` |
| Sec. 1 & Sec. 2.3 (`\eqref{eq:kappa}`, `\eqref{eq:Lambda}`, `\eqref{eq:intrinsic-necessary}`, `\eqref{eq:uniform-necessary}`) | `Papers/arxiv_2610_39434/NecessaryBounds.lean` | `codeCutoff`, `mdsLogBound`, `intrinsic_mds_length_ineq`, `uniform_mds_length_ineq` |
| Sec. 3 | `Papers/arxiv_2610_39434/LengthBounds.lean` | `mds_length_le_of_lt_codeCutoff`, `epsilonThreshold`, `mds_length_le_of_epsilonThreshold`, `abs_epsilonThreshold_sub_le`, `isBigO_epsilonThreshold_sub`, `mds_length_le_of_rate_cutoff`, `fixedGenusLogConst`, `isBigO_fixedGenus_remainder`, `mds_length_le_of_fixed_genus`, `exists_const_mds_length_le_of_fixed_genus`, `limsup_length_div_card_le_half` |
| Intended-domain non-vacuity witnesses | `Papers/arxiv_2610_39434/Witnesses.lean` | `witnessCurve`, `witnessPlaces`, `witnessDivisor`, `exists_positiveGenus_mdsCode_satisfying_main_bounds`, `exists_genusTwo_nontrivial_char_sum_bound` |

## Intended-Domain Non-Vacuity Witnesses

`Papers/arxiv_2610_39434/Witnesses.lean` constructs explicit positive-genus curves and codes over
finite fields:

1. **Genus-$1$ MDS functional Goppa code**: over $\mathbb{F}_{2039}$ on the nonsingular Weierstrass
   elliptic curve $Y^2 = X^3 + 8X + 20$, the rational point $Q = (1, 1800)$ has exact order
   $2^{11} = 2048$. Evaluating $\mathcal{L}(32 \cdot \mathcal{O})$ at the $n = 64$ distinct rational
   places $P_i = [(i + 1)Q]$ ($0 \le i < 64$) produces a $[64, 32, 33]_{2039}$ MDS code with
   $\kappa = 32 \ge g + 1 = 2$ and $\kappa = 32 > K_{1, 12/25}(2039) > \Lambda_1(2039)$.
   `exists_positiveGenus_mdsCode_satisfying_main_bounds` verifies that this code simultaneously
   inhabits all hypotheses of `intrinsic_mds_length_ineq`, `uniform_mds_length_ineq`,
   `mds_length_le_of_lt_codeCutoff`, `mds_length_le_of_epsilonThreshold`,
   `mds_length_le_of_rate_cutoff`, and `mds_length_le_of_fixed_genus`.
2. **Genus-$2$ nontrivial Jacobian character**: over $\mathbb{F}_{11}$, the hyperelliptic function
   field $y^2 = x^5 - 1$ has genus $2$, exact constant field $\mathbb{F}_{11}$, and nontrivial
   $\mathrm{Pic}^0$. `exists_genusTwo_nontrivial_char_sum_bound` exhibits a rational base point
   $P_0$ and a nontrivial character $\chi$ of $\mathrm{Pic}^0(F/k)$ satisfying the genus-$2$
   character Weil bound `norm_sum_char_abelJacobi_le`.
