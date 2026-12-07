# The Second Type of Power Mean Bounds for the Hypergeometric Mean

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zhen-Hang Yang and Jing-Feng Tian, *"The second type of power mean bounds
for the hypergeometric mean"* (`arXiv:2610.13699v1`).

## Source & Attribution

- **Title**: *The second type of power mean bounds for the hypergeometric mean*
- **Author(s)**: Zhen-Hang Yang, Jing-Feng Tian
- **Copyright**: Copyright © 2026 Zhen-Hang Yang, Jing-Feng Tian (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.13699v1 (`arXiv:2610.13699v1`); arXiv math.CA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, propositions, lemmas, theorems, corollaries, and
mathematical remarks in `arXiv:2610.13699v1`, proved entirely under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms.

General, paper-independent definitions and properties of the binary weighted power mean
`Real.binPowerMean`, the Gaussian hypergeometric mean `Real.hypergeomMean`, the first- and
second-type optimal orders `Real.hypergeomFirstOrder` and `Real.hypergeomSecondOrder`, and the
statement of Conjecture 1 (`Real.BarnardRichardsTiedemanConjecture`) live in the shared library
module `PaperLib.Analysis.SpecialFunctions.HypergeometricMean`, reusing the identric mean
`Real.identricMean` from `PaperLib.Analysis.StolarskyMean.Basic`.

All paper-specific definitions, proofs, applications, and boundary analyses live inside
`namespace Papers.arxiv_2610_13699` under `Papers/arxiv_2610_13699/` and are re-exported by
`Papers/arxiv_2610_13699.lean`. Three minor boundary/domain conditions clarified during
formalization are documented with verified Lean counterexamples and sharp statements under
[Formalization Notes](#formalization-notes) below.

## Section-to-Module Mapping

| Paper Section / Result | Module | Key Declarations |
| --- | --- | --- |
| §1, `Hm_a(b,c;x)`, `M_p(1-x, w)`, `p₀`, `p₀*`, Conjecture 1 | `PaperLib.Analysis.SpecialFunctions.HypergeometricMean` | `Real.binPowerMean`, `Real.hypergeomMean`, `Real.hypergeomFirstOrder`, `Real.hypergeomSecondOrder`, `Real.BarnardRichardsTiedemanConjecture` (`Real.identricMean` via `PaperLib.Analysis.StolarskyMean.Basic`) |
| §1, Theorem 1.1 & Theorem 1.2; §2.1, Remark 3 | `Papers.arxiv_2610_13699.FirstTypeBounds` | `richards_hm_ge_pm`, `richards_hm_le_pm`, `richards_hm_ge_pm_iff`, `richards_hm_le_pm_iff`, `richards_eq_of_eq_params`, `first_hm_ge_pm_iff_of_ge`, `first_hm_ge_pm_iff_of_lt`, `first_hm_le_pm_iff_of_le`, `first_hm_le_pm_iff_of_gt`, `hypergeomFirstOrder_lt_secondOrder_of_ge`, `hypergeomSecondOrder_lt_firstOrder_of_le` |
| §1, Theorem 1.3; §2.2, Corollaries 2.1–2.4 & Remarks 4–7 | `Papers.arxiv_2610_13699.Applications` | `theorem_1_3_gt_iff`, `theorem_1_3_lt_iff`, `corollary_2_1_gt`, `corollary_2_1_lt`, `remark_4_identricMean_bounds`, `lemma2_part1`, `lemma2_part3`, `corollary_2_2`, `corollary_2_2_iff`, `remark_5_pElliptic_bounds`, `remark_6_elliptic_half`, `remark_6_elliptic_complete`, `corollary_2_3`, `corollary_2_4`, `remark_7_beyond_conjecture_BRT` |
| §2.1, `δ(p)`, `Δγ₁(p)`, `γ₁(p)`, regions `E_{...}`, `f_p`, `g_p`, sequences | `Papers.arxiv_2610_13699.Defs` | `deltaParam`, `deltaGammaOne`, `gammaOne`, `secondUpperRegion`, `secondLowerRegion`, `ratioFunc`, `auxFunc`, `coeffU`, `coeffV`, `coeffXi`, `coeffAlpha`, `coeffBeta`, `coeffGamma`, `coeffTau`, `coeffTheta`, `coeffLambda`, `coeffEta` |
| §2.1 & §§4–5, Theorem 2.1, Theorem 2.2, sharpness | `Papers.arxiv_2610_13699.SecondTypeBounds` | `isNPTypeSeq_coeffXi_hypergeomSecondOrder`, `second_hm_lt_pm`, `second_hm_lt_pm_sharp`, `second_hm_lt_pm_iff`, `isPNTypeSeq_coeffXi_hypergeomSecondOrder`, `second_hm_gt_pm`, `second_hm_gt_pm_sharp`, `second_hm_gt_pm_iff`, `exists_secondUpperRegion_witness`, `exists_secondLowerRegion_witness` |
| §2.2, Lemma 1, Lemma 2, Cor. 2.3–2.4 bounds | `Papers.arxiv_2610_13699.ApplicationLemmas` | `lemma1_part1_gt`, `lemma1_part1_lt`, `lemma1_part2_gt`, `lemma1_part2_lt`, `lemma1_part3`, `lemma1_part4`, `lemma2_part2`, `sin_div_lt_exp_neg_sq_div_six`, `hypergeomSecondOrder_self_one_lt_upperRoot`, `lemma2_part3_of_gt`, `mem_secondUpperRegion_cor3`, `mem_secondLowerRegion_cor4` |
| §3.1, Proposition 1 & Remark 8 | `Papers.arxiv_2610_13699.PowerSeriesSign` | `IsPosSeq`, `IsNegSeq`, `IsNPTypeSeq`, `IsPNTypeSeq`, `npType_powerSeries_dichotomy`, `pnType_powerSeries_dichotomy`, `npType_powerSeries_neg_on_Ioo_of_neg`, `pnType_powerSeries_pos_on_Ioo_of_pos` |
| §3.1–3.2, Proposition 2, Eqs. (3.3), (3.5), (3.8), Lemmas 3–4 | `Papers.arxiv_2610_13699.RecurrenceRelations` | `prodHypergeomCoeff_succ_succ`, `gauss_contiguous_auxFunc`, `hasDerivAt_ratioFunc`, `deriv_ratioFunc_pos_iff`, `hasSum_auxFunc`, `coeffU_recurrence`, `coeffXi_recurrence`, `coeffXi_shifted_recurrence`, `coeffLambda_pos` |
| §3.2, Lemma 5 | `Papers.arxiv_2610_13699.DigammaLambdaBound` | `digammaDivDiff`, `strictAntiOn_mul_digammaDivDiff`, `coeffLambda_one_hypergeomSecondOrder_pos` |
| §3.3, Lemma 6 | `Papers.arxiv_2610_13699.GammaSeqSign` | `coeffGamma_eq_taylor_one`, `coeffGamma_nonneg_of_signs`, `coeffGamma_nonpos_of_signs`, `exists_cutoff_coeffGamma_nonpos_pos`, `exists_cutoff_coeffGamma_nonneg_neg`, `coeffGamma_hypergeomFirstOrder` |

## Formalization Notes

Three minor boundary/domain hypotheses are omitted in stated formulations in `arXiv:2610.13699v1`
(`The_second_type_of_power_mean_bounds_for_the_hypergeometric_mean.tex`). None affect the main
theorems (Theorems 2.1 and 2.2) or their applications (Corollaries 2.1–2.4), where the intended
parameter conditions hold automatically.

1. **Theorem 1.1 (`The_second_type_of_power_mean_bounds_for_the_hypergeometric_mean.tex:124–143`, `arXiv:2610.13699v1`) — degenerate weight boundary $c = b$**:
   The stated inequality $c \ge \max\{-a, b\}$ permits $c = b$ in the $c \le \min\{1 - 2a, 2b\}$
   branch, where weight $b/c = 1$ collapses both $\mathrm{Hm}_a(b, b; x)$ and $M_p(1 - x, 1)$ to
   $1 - x$ for all $p \in \mathbb{R}$, so the "only if" implication $p \ge p_0$ fails at $c = b$.
   Verified by `Papers.arxiv_2610_13699.counterexample_richards_only_if_eq_weight` at
   $(a, b, c, p) = (1/4, 1/2, 1/2, 1/4)$. Both forward implications are proved on the full stated
   domain (`Papers.arxiv_2610_13699.richards_hm_ge_pm`, `Papers.arxiv_2610_13699.richards_hm_le_pm`),
   and the exact biconditionals hold under $b < c$ (`Papers.arxiv_2610_13699.richards_hm_ge_pm_iff`,
   `Papers.arxiv_2610_13699.richards_hm_le_pm_iff`).

2. **Lemma 4 (`The_second_type_of_power_mean_bounds_for_the_hypergeometric_mean.tex:945–966`, `arXiv:2610.13699v1`) — upper bound on $p$ for $\lambda_n(p) > 0$**:
   The statement asserts $\lambda_n(p) > 0$ for all $n \ge 2$ without constraining $p$ (the proof on
   lines 993–996 implicitly uses $p \in (0, 1)$ so $1 - p > 0$). For $p > 1$, $\lambda_2(p)$ can be
   negative; verified by `Papers.arxiv_2610_13699.not_forall_coeffLambda_pos_without_p_le_one` (via
   `Papers.arxiv_2610_13699.coeffLambda_counterexample_eval`) at $(a, b, c, p, n) = (0, 1, 2, 3, 2)$
   where $\lambda_2(3) = -3/5 < 0$. Sharp positivity under $p \le 1$ is proved in
   `Papers.arxiv_2610_13699.coeffLambda_pos` and `Papers.arxiv_2610_13699.coeffLambda_pos_of_max_lt`
   (specialized to $p \in (0, 1)$ in `Papers.arxiv_2610_13699.coeffLambda_pos_of_mem_Ioo`), covering
   all downstream uses in Sections 4 and 5.

3. **Lemma 6(ii) (`The_second_type_of_power_mean_bounds_for_the_hypergeometric_mean.tex:1084–1090`, `arXiv:2610.13699v1`) — strict vs. non-strict sign at $\gamma_1(p) = 0$**:
   At the boundary $\gamma_1(p) = 0$ with $\Delta\gamma_1(p) = 0$ and $\delta(p) > 0$, one has
   $\gamma_1(p) = \gamma_2(p) = 0$ and $\gamma_n(p) > 0$ for $n \ge 3$, so no integer $n_1 \ge 1$
   can simultaneously satisfy $\gamma_n(p) < 0$ for $1 \le n \le n_1 - 1$ and $\gamma_n(p) > 0$ for
   $n \ge n_1 + 1$. Verified by `Papers.arxiv_2610_13699.counterexample_lemma6_part2_boundary` at
   $(a, b, c, p) = (1/4, 2/7, 4/5, 3/4)$. The sharp non-strict prefix form
   (`Papers.arxiv_2610_13699.exists_cutoff_coeffGamma_nonpos_pos` and dual
   `Papers.arxiv_2610_13699.exists_cutoff_coeffGamma_nonneg_neg`) matches all downstream invocations
   in Sections 4 and 5, while `Papers.arxiv_2610_13699.exists_cutoff_coeffGamma_neg_pos_of_gammaOne_neg`
   (and dual) recover the strict-prefix conclusion whenever $\gamma_1(p) < 0$ (respectively $> 0$).

## Verification

```bash
lake build PaperLib.Analysis.SpecialFunctions.HypergeometricMean
lake exe runLinter --no-build PaperLib.Analysis.SpecialFunctions.HypergeometricMean
lake exe axioms --module Papers.arxiv_2610_13699
lake exe axioms --module PaperLib.Analysis.SpecialFunctions.HypergeometricMean
```
