# Enumerating Separable Derangements (`arXiv:2608.27583`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Robert Dougherty-Bliss, Alejandro B. Galván, Michaela A. Polley, and
David Shuster, *Enumerating separable derangements* (`arXiv:2608.27583`, source file
`paper_draft_2.tex`), built on canonical `PatternPerm`,
`derangements`, `Nat.largeSchroder`, `PowerSeries`, `LaurentPolynomial`, and multi-stack
polynomial-time Turing machine (`Computability.ComputableInPolyTime`) carriers.

## Source & Attribution

- **Title**: *Enumerating separable derangements*
- **Author(s)**: Robert Dougherty-Bliss, Alejandro B. Galván, Michaela A. Polley (written as Michaela Polley in `paper_draft_2.tex`), David Shuster
- **Copyright**: Copyright © 2026 Robert Dougherty-Bliss, Alejandro B. Galván, Michaela A. Polley, David Shuster (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.27583 (`arXiv:2608.27583v1`); arXiv math.CO; staged source `paper_draft_2.tex` (toplevel in `00README.json`, dated `2026-08-27` in `SOURCE_LICENSE.txt`; no `arxiv_metadata.json` or `vN` version suffix is recorded in `SOURCE_LICENSE.txt`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled mathematical definition, proposition, lemma, and theorem in `arXiv:2608.27583` is
formalized and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`),
with zero `sorry`s and zero external megatheorems:

- **Unconditional results**: Structural decompositions, 1D and bivariate generating function systems,
  explicit occupied- and empty-diagonal recurrences, $O(n^3 M(n))$ DP bit-operation complexity
  (for any monotone integer-multiplier cost $M$ with $b \le M(b)$), multi-stack polynomial-time
  computability `Computability.ComputableInPolyTime Computability.unaryEncodeNat
  Computability.encodeNat sepDerCount`, exact small values $b_0, \dots, b_6$, lower/upper
  combinatorial bounds, proportion bounds $\beta n^{-3/2} \le b_n / s_n \le 0.69$, and the
  exponential growth limit $\lim_{n \to \infty} b_n^{1/n} = \lim_{n \to \infty} s_n^{1/n} = 3 + 2\sqrt{2}$.
- **Open conjectures (explicit `Prop` hypotheses)**: Both open conjectures from Sections 6 and 7
  are represented as canonical `Prop` predicates (`PatternPerm.SeparableDerangementAsympConjecture`
  and `PatternPerm.SeparableDerangementRatioZeroConjecture` in
  `PaperLib.Combinatorics.PermutationPattern.SeparableDerangement`) and assumed explicitly as
  hypotheses where used (yielding $b_n / s_n = \Theta(n^{3/2 - \alpha})$, $b_n / s_n \to 0$,
  doubling ratio asymptotics, and convergence of the logarithmic estimator for $\alpha$).
- **Out of formal proof scope**: Empirical C runtime benchmarks (Table 1) and large floating-point
  data plots up to $n = 3000$ (Figure 6 and $b_{100}$) are empirical observations rather than
  formal theorems and are not formalized.

## Module Overview

All paper-specific declarations live inside `namespace Papers.arxiv_2608_27583`:

| Paper Section | Module(s) | Key Declarations |
|:--- |:--- |:--- |
| Reusable derangement theory | `PaperLib.Combinatorics.PermutationPattern.SeparableDerangement` | `PatternPerm.IsDerangement`, `PatternPerm.separableDerangementsOfSize`, `PatternPerm.SeparableDerangementAsympConjecture`, `PatternPerm.SeparableDerangementRatioZeroConjecture` |
| Reusable Schröder asymptotics | `PaperLib.Combinatorics.Analytic.LargeSchroder` | `Nat.largeSchroderGrowthRate`, `Nat.largeSchroderAsympConst`, `Nat.largeSchroder_le_six_pow`, `Nat.isEquivalent_largeSchroder_pred`, `Nat.tendsto_largeSchroder_ratio`, `Nat.tendsto_rpow_largeSchroder` |
| Sections 1, 3, 4 (Definitions) | `Papers.arxiv_2608_27583.Defs` | `HasOccupiedDiag`, `sepCount`, `sepDerCount`, `diagGenFun`, `dgfT`, `dgfTPlus`, `dgfTMinus`, `hadamardQ`, `allPerms_diagGenFun_small`, `no_real_eval_allPerms_dgf_eq_card` |
| Sections 2, 4, 5 (Systems & Recurrences) | `Papers.arxiv_2608_27583.DecompositionAndSystem` | `existsUnique_sum_decomp`, `existsUnique_skew_decomp`, `ogf_system`, `dgf_system`, `sumSepDiagCount_rec`, `skewSepDiagCount_rec`, `emptySepDiagCount_rec`, `emptySumSepDiagCount_rec`, `emptySkewSepDiagCount_rec` |
| Intro Theorem & Section 5.1 | `Papers.arxiv_2608_27583.PolyTimeDP`, `BitComplexityAndPolyTime` (using internal `PolyTimeBitOps`) | `sepCount_lt_two_pow_three_mul`, `mul3LimbSplit`, `dpTableBitOps_isBigO`, `dpTableBitOps_schoolbook_isBigO`, `sepDerCount_values_small`, `sepDerCount_computableInPolyTime` |
| Sections 6–7 (Asymptotics) | `Papers.arxiv_2608_27583.Asymptotics` | `sepCount_sq_le_sepDerCount_two_mul`, `sepCount_mul_sub_le_sepDerCount_two_mul_add_one`, `sepDerCount_le_second_diff`, `sepDerCount_div_sepCount_bounds`, `tendsto_rpow_sepDerCount_and_sepCount`, `tendsto_alpha_estimator_of_conjecture` |
| Umbrella entrypoint | `Papers.arxiv_2608_27583` | Re-exports `Defs`, `DecompositionAndSystem`, `PolyTimeDP`, `BitComplexityAndPolyTime`, and `Asymptotics` (`PolyTimeBitOps` remains internal) |
