# When Majority Fails: Tight Bounds for Correlation Distillation Conjectures

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Pritish Kamath, Ravi Kumar, and Pasin Manurangsi,
*When Majority Fails: Tight Bounds for Correlation Distillation Conjectures* (`arXiv:2604.06590`).

## Source & Attribution

- **Title**: *When Majority Fails: Tight Bounds for Correlation Distillation Conjectures*
- **Author(s)**: Pritish Kamath, Ravi Kumar, Pasin Manurangsi
- **Copyright**: Copyright © 2026 Pritish Kamath, Ravi Kumar, Pasin Manurangsi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.06590 (`arXiv:2604.06590v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live in `namespace Papers.arxiv_2604_06590` and build directly on canonical `Mathlib`, `Cslib`, and `CslibFrontier` Boolean analysis carriers (`Cslib.BooleanFunction`, `Cslib.majority`, `Cslib.BitString.signVal`, `Cslib.BitString.noiseStability`, `Cslib.BitString.IsUnate`, `Cslib.BitString.IsPTF`, `Cslib.BitString.bernoulliAverage`, `Cslib.BitString.projectionAverage`, `Cslib.BitString.fourierCoeff`).

- `Papers/arxiv_2604_06590.lean`: package entry point re-exporting all six modules.
- `Papers/arxiv_2604_06590/Defs.lean`: unbiased Boolean functions (`IsUnbiased`), erasure correlation `Φ_p` (`erasureCorrelation`) and its equivalence (`erasureCorrelation_eq_sbes`) with the explicit `ι → Option Bool` `SBES_p` conditional-expectation definition, variational characterization of optimal decoders (`IsOptimalDecoder`, `isOptimalDecoder_iff_eq_erasureCorrelation`), Gopi's counterexample `g_n` (`gopiCounterexample`), threshold functions (`epsThreshold`, `gammaThreshold`, `gammaPrimeThreshold`), and the four conjectures (`MLSConjecture`, `RefinedMLSConjecture`, `NICDEConjecture`, `RefinedNICDEConjecture`).
- `Papers/arxiv_2604_06590/Binomial.lean`: binomial collision probabilities (`binomProb`, `binomEqProb`), binomial comparison identities (`binom_comp_bernoulliAverage`, `binom_comp_sum`), collision gap positivity (`binomEqProb_gap_pos`), and binomial tail union bounds (`sum_choose_tail_le`).
- `Papers/arxiv_2604_06590/GapLemma.lean`: unate-to-monotone coordinate sign-flip reduction (`exists_monotone_comp_add_of_isUnate`), nonnegative degree-one Fourier alignment (`exists_comp_add_fourierCoeff_singleton_nonneg`), majority disagreement bound (`sum_expect_mul_majority_sub_ge`), quadratic parameter positivity (`qvalue_pos`), universal gap lemmas (`gap_pos_of_bounds`, `expect_majority_sub_mul_decoder_ge`).
- `Papers/arxiv_2604_06590/Counterexample.lean`: proof that `g_n` is an unbiased LTF for odd `n ≥ 5` (`gopiCounterexample_isUnbiased`, `gopiCounterexample_isPTF_one`), exact closed-form gap (`counterexample_gap_formula`), sharp and stated counterexample regimes (`main_counterexample_sharp`, `main_counterexample`), background negative theorems (`gopi_negative`, `ivanisvili_xie_negative`), and formal refutations of MLS and NICD-E (`not_mlsConjecture`, `not_nicdeConjecture`).
- `Papers/arxiv_2604_06590/PositiveBounds.lean`: positive optimality regimes for odd `n ≥ 5` across noise stability of unate functions (`main_example_stab`), erasure correlation of unate unbiased functions (`main_example_erasure_unate`), and erasure correlation of general unbiased functions (`main_example_erasure_general`, combined in `main_example`), together with the strict-inequality note on `γ'_n < 2 / n^2` (`gammaPrimeThreshold_lt_two_div_sq`).
- `Papers/arxiv_2604_06590/CaseThree.lean`: complete resolution of `n = 3` for noise stability of unate/LTF functions (`noiseStability_majority_three_le_of_isUnate`, `noiseStability_majority_three_le_of_isPTF`) and erasure correlation of all unbiased functions (`erasureCorrelation_le_majority_three`, combined in `theorem_n3`), disproof and sharp repair of the three-variable decoder reduction (`three_case_reduction_counterexample`, `three_case_reduction_repaired`), background positive theorems (`gopi_positive`, `ivanisvili_xie_positive`), and concrete joint non-vacuity witnesses (`witness_main_counterexample_five`, `witness_main_example_dictator_five`, `witness_n3_twoXor`).

## Formalized Results

| Paper Reference (`arXiv:2604.06590`) | Lean Declaration (`Papers.arxiv_2604_06590.*`) |
| --- | --- |
| Conjecture `conj:mls` (`main.tex:217-220`) | `MLSConjecture`, `mlsConjecture_iff`, `not_mlsConjecture` |
| Conjecture `conj:mls-refined` (`main.tex:222-227`) | `RefinedMLSConjecture`, `refinedMLSConjecture_iff` |
| Conjecture `conj:nicd-e` (`main.tex:233-236`) | `NICDEConjecture`, `nicdeConjecture_iff`, `not_nicdeConjecture` |
| Conjecture `conj:nicd-e-refined` (`main.tex:238-242`) | `RefinedNICDEConjecture`, `refinedNICDEConjecture_iff` |
| Definition `def:counter-exp` (`main.tex:246-252`) | `boundaryPoint`, `gopiCounterexample`, `gopiCounterexample_isUnbiased`, `gopiCounterexample_isPTF_one` |
| Theorem `thm:gopi-negative` (`main.tex:259-263`) | `gopi_negative` |
| Theorem `thm:gopi-positive` (`main.tex:265-267`) | `gopi_positive` |
| Theorem `thm:ix-negative` (`main.tex:280-283`) | `ivanisvili_xie_negative` |
| Theorem `thm:ix-positive` (`main.tex:285-287`) | `ivanisvili_xie_positive` |
| Theorem `thm:main-counterexample` (`main.tex:291-297`) | `main_counterexample`, `main_counterexample_sharp` |
| Theorem `thm:main-example` (`main.tex:304-317`) | `main_example`, `main_example_stab`, `main_example_erasure_unate`, `main_example_erasure_general` |
| Theorem `thm:n3` (`main.tex:320-328`) | `theorem_n3`, `noiseStability_majority_three_le_of_isPTF`, `noiseStability_majority_three_le_of_isUnate`, `erasureCorrelation_le_majority_three` |
| Lemma `prop:binom-comp` (`main.tex:345-353`) | `binom_comp_bernoulliAverage`, `binom_comp_sum` |
| Lemma `prop:binom-eq-lb` (`main.tex:367-370`) | `binomEqProb_gap_pos` |
| Theorem `thm:counterexample-formula` (`main.tex:394-401`) | `counterexample_gap_formula` |
| Lemma `lem:maj-diff` (`main.tex:496-500`) | `sum_expect_mul_majority_sub_ge` |
| Lemma `lem:qvalue` (`main.tex:514-522`) | `qvalue_pos` |
| Lemma `lem:gap` (`main.tex:538-555`) | `gap_pos_of_bounds` |
| Lemma `lem:small` (`main.tex:691-696`) | `expect_majority_sub_mul_decoder_ge` |
| Lemma `lem:three-case-reduction` (`main.tex:749-755`) | `three_case_reduction_counterexample` (literal disproof), `three_case_reduction_repaired` (sharp repair) |
| Joint non-vacuity witnesses | `witness_main_counterexample_five`, `witness_main_example_dictator_five`, `witness_n3_twoXor` |

## Formalization Notes

During formalization of `arXiv:2604.06590`, we noticed two minor discrepancies in the compiled source statements; both are cleanly repaired without affecting any main theorem of the paper:

1. **Inline comparison for `γ'_n` in Theorem `thm:main-example` (iii) (`main.tex:315`, `arXiv:2604.06590`)**:
   The statement defines `γ'_n := 2 / ((n + 2)(n - 1))` and writes inline `γ'_n ≥ 2 / n^2`. Since `(n + 2)(n - 1) = n^2 + n - 2 > n^2` for all `n ≥ 3`, the inequality goes in the opposite direction: `γ'_n < 2 / n^2` (matching the introduction at `main.tex:190`, which writes `(2 - o(1)) / n^2`). The correlation bound `Φ_p[f] ≤ Φ_p[Maj_n]` for all `p ∈ (0, γ'_n)` holds unconditionally as stated and is proved in `Papers.arxiv_2604_06590.main_example_erasure_general`. The strict inequality `γ'_n < 2 / n^2` for all `n ≥ 3` and the concrete counterexample at `n = 5` (`1 / 14 < 2 / 25`) are recorded in `Papers.arxiv_2604_06590.gammaPrimeThreshold_lt_two_div_sq` and `Papers.arxiv_2604_06590.not_gammaPrimeThreshold_ge_two_div_sq_five`.

2. **Two-XOR edge case in Lemma `lem:three-case-reduction` (`main.tex:749-755`, `arXiv:2604.06590`)**:
   The literal lemma states that for *every* unbiased `f : {-1, 1}^3 → {-1, 1}`, there exists an unbiased `f'` with `Φ_p[f'] = Φ_p[f]` admitting an optimal decoder `g⋆` satisfying both (i) `g⋆(x_i) = x_i` and (ii) `g⋆(x_i, x_j) = (x_i + x_j) / 2` whenever `x_i = x_j`. At `main.tex:773`, when `f'(x) = -x_1 x_2`, the proof proposes switching to `+x_1 x_2`; however, `+x_1 x_2` still violates (ii) at `x_1 = x_2 = -1`, where `𝔼[x_1 x_2 | x_1 = x_2 = -1] = +1 > 0` forces `g⋆ = +1 ≠ -1`. In fact, for the 2-XOR function `f₀(x) = x_0 ⊕ x_1` and *every* `p ∈ (0, 1)`, no unbiased `f'` with `Φ_p[f'] = Φ_p[f₀] = p^2` admits an optimal decoder satisfying (ii) (proved in `Papers.arxiv_2604_06590.three_case_reduction_counterexample`): any unbiased function with a nonzero degree-one Fourier coefficient satisfies `Φ_p[f'] ≥ (1/2) p (1 - p)^2 + p^2 (1 - p) + p^3 > p^2`, while all functions with vanishing degree-one Fourier coefficients are either 3-XOR (`Φ_p = p^3 < p^2`) or one of the six 2-XOR functions `± x_i x_j` (each violating (ii)). The sharp repair (`Papers.arxiv_2604_06590.three_case_reduction_repaired`) splits off the six 2-XOR functions—for which `Φ_p[f] = p^2 < (3/2) p(1 - p) + p^3 = Φ_p[Maj_3]` holds directly on `(0, 1/2)`—and establishes both (i) and (ii) for all remaining unbiased functions, completing the proof of Theorem `thm:n3` (2) (`Papers.arxiv_2604_06590.erasureCorrelation_le_majority_three`) in full generality.
