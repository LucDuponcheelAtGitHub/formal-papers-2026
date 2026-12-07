# The Waldschmidt Constant of Square-free Principal Borel Ideals (`arXiv:2609.32524v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of every compiled definition, construction, remark, lemma, theorem, corollary, and example in `sfBorel.tex` (`arXiv:2609.32524v1`), verified entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external axioms or conjecture hypotheses. A scope clarification and ambient-ring counterexample for the Section 4 reduction remark (`i_1 = 1`) are proved in [`UpperBound.lean`](Papers/arxiv_2609_32524/UpperBound.lean) and documented under [`## Formalization Notes`](#formalization-notes) below, alongside the sharp shifted-subring theorem.

## Source & Attribution

- **Title**: *The Waldschmidt constant of square-free principal Borel ideals*
- **Author(s)**: Ajay Kumar, Rajiv Kumar, Paramhans Kushwaha
- **Copyright**: Copyright © 2026 Ajay Kumar, Rajiv Kumar, Paramhans Kushwaha (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.32524 (`arXiv:2609.32524v1`); arXiv math.AC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (including `## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All paper-specific declarations live inside `namespace Papers.arxiv_2609_32524`, built on top of the reusable `PaperLib` commutative-algebra modules for Waldschmidt constants and square-free Borel/lex ideals:

- [`PaperLib/RingTheory/MvPolynomial/WaldschmidtConstant.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/RingTheory/MvPolynomial/WaldschmidtConstant.lean) — `MvPolynomial.initialDegree`, `MvPolynomial.waldschmidtConstant`, finite-subset symbolic power membership (`mem_coordVarIdeal_finset_pow_iff`) and decomposition (`minimalSymbolicPow_eq_iInf`, building on `PaperLib.RingTheory.MvPolynomial.VNumber`), BCGHJNSTV linear-programming duality (`waldschmidtConstant_eq_sInf_primal`, `waldschmidtConstant_eq_sSup_dual`, `waldschmidtConstant_le_of_primal`, `le_waldschmidtConstant_of_dual`), and antitonicity.
- [`PaperLib/RingTheory/MvPolynomial/SquarefreeBorel.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/RingTheory/MvPolynomial/SquarefreeBorel.lean) — Square-free Borel moves (`MvPolynomial.IsSquarefreeBorelMove`), `sfBorelIdeal`, `sfPrincipalBorelIdeal`, Francisco–Mermin–Schweig minimal/associated prime characterization, CKSV submatrix reduction (`forall_le_sum_of_monotone_submatrix`), and `sfLexIdeal` with `initSegmentFinset`/`tailSegmentFinset` inclusions.
- [`Papers/arxiv-2609.32524.lean`](Papers/arxiv_2609_32524/) — Umbrella module importing the five paper modules below.
- [`Defs.lean`](Papers/arxiv_2609_32524/Defs.lean) — 1-based index bridge (`oneIdx`), gap tuples `T(m)` and `IT(m)` (`gapIndices`, `gapList`, `minGap`, `maxGap`), CKSV Lemma 2.4 (`gapIndex_tailCard_strictMono`), Theorem `thm: description of primes`, CKSV Lemma 3.1 (`mem_minimalPrimeFinsets_sfPrincipalBorelIdeal_subset_Iic`), CKSV Lemma 3.3 (`waldschmidtConstant_le_of_submatrix_primal`), Construction `T'(m)` (`tPrimeList`, `tPrimeLast`), Remark `t_l` (`cutoffGapIndex`), minimal-prime verification criteria, and Borel-move binomial counting formulas.
- [`LowerBound.lean`](Papers/arxiv_2609_32524/LowerBound.lean) — Theorem `thm: lower-bound in general` (`lowerBoundExpr`, `lowerBound_waldschmidtConstant`) and the concrete examples of Sections 2–3.
- [`UpperBound.lean`](Papers/arxiv_2609_32524/UpperBound.lean) — Section 4 `i_1 = 1` shifted-subring reduction (`waldschmidtConstant_sfPrincipalBorelIdeal_zero_mem`) and ambient-ring counterexample (`sfBorel_div_x1_ambient_counterexample`), Theorem `thm: Upper bound on Waldschmidt constant with conditions` (`upperBound_waldschmidtConstant`, `waldschmidtConstant_eq_upperBound`), and the infinite equality family (`example_upperBound_equality_family`).
- [`ExactValues.lean`](Papers/arxiv_2609_32524/ExactValues.lean) — Theorem `thm: equality of waldschmidt constant` (`waldschmidtConstant_eq_lowerBound`), Corollary `cor: Waldschmidt constant` (`waldschmidtConstant_eq_of_truncation`), Section 5 examples, sequences `seqA` and `seqB`, and rational realization for all `q ≥ k ≥ 1` (`exists_sfPrincipalBorel_waldschmidtConstant_eq`).
- [`BorelAndLex.lean`](Papers/arxiv_2609_32524/BorelAndLex.lean) — Componentwise join/meet (`sfFinsetSup`, `sfFinsetInf`), Theorem `thm: upper and lower bound of Borel ideals` (`waldschmidtConstant_sfBorelIdeal_sandwich`), and Theorem `thm: the Waldschmidt constant of lex ideals` (`sfLexIdeal_waldschmidtConstant_*`).

## Correspondence with the Source Paper

| Source item (`sfBorel.tex`) | Lean declaration(s) in `Papers.arxiv_2609_32524` | Module |
| :--- | :--- | :--- |
| Def. `def: Borel ideals` (`sfBorel.tex:144`) | `MvPolynomial.sfBorelIdeal`, `MvPolynomial.sfPrincipalBorelIdeal` | `SquarefreeBorel` |
| Def. `T(m)`, `IT(m)` (`sfBorel.tex:150`) | `oneIdx`, `gapIndices`, `gapList`, `minGap`, `maxGap` | `Defs.lean` |
| CKSV Lemma 2.4 (`sfBorel.tex:154`) | `gapIndex_tailCard_strictMono`, `gapIndex_oneIdx_sub_lt` | `Defs.lean` |
| Thm. `thm: description of primes` (`sfBorel.tex:157`) | `mem_associatedPrimes_sfPrincipalBorelIdeal_paper`, `coordVarIdeal_tailInterval_mem_associatedPrimes` | `Defs.lean` |
| Example in `Fin 15` (`sfBorel.tex:163`) | `example_gapTuple_fin15` | `LowerBound.lean` |
| Thm. `thm: Waldschmidt constant is optimal solution of an LPP` (`sfBorel.tex:173`) | `MvPolynomial.waldschmidtConstant_eq_sInf_primal`, `MvPolynomial.waldschmidtConstant_eq_sSup_dual` | `WaldschmidtConstant` |
| Example `m = x_2 x_{n-1} x_n` (`sfBorel.tex:180`) | `example_deg3_minimalPrimes` | `LowerBound.lean` |
| Lemma `lemma: solving submatrix is enough` & CKSV 3.1 (`sfBorel.tex:184`, `192`) | `waldschmidtConstant_le_of_submatrix_primal`, `forall_tailInterval_ge_one_of_gap`, `mem_minimalPrimeFinsets_sfPrincipalBorelIdeal_subset_Iic` | `Defs.lean` |
| Construction `cons: definition of T'(m)` (`sfBorel.tex:196`) | `tPrimeList`, `tPrimeList_head`, `tPrimeList_chain`, `tPrimeLast`, `tPrimeLast_maximal` | `Defs.lean` |
| Remark `remk: existence of l ...` (`sfBorel.tex:206`) | `cutoffGapIndex`, `cutoffGapIndex_spec` | `Defs.lean` |
| Example of `T'(m)` and `l` (`sfBorel.tex:211`) | `example_tPrime_fin15` | `LowerBound.lean` |
| Thm. `thm: lower-bound in general` (`sfBorel.tex:215`) | `lowerBoundExpr`, `lowerBoundExpr_eq_oneIdx`, `lowerBound_waldschmidtConstant` | `LowerBound.lean` |
| Example `exm: Lower bound is attained for infinitely` (`sfBorel.tex:258`) | `example_lowerBound_attained_family` | `LowerBound.lean` |
| Section 4 `i_1 = 1` reduction note (`sfBorel.tex:271`) | `waldschmidtConstant_sfPrincipalBorelIdeal_zero_mem`, `sfBorel_div_x1_ambient_counterexample` | `UpperBound.lean` |
| Thm. `thm: Upper bound on Waldschmidt constant with conditions` (`sfBorel.tex:273`) | `upperBound_waldschmidtConstant`, `waldschmidtConstant_eq_upperBound` | `UpperBound.lean` |
| Section 4 equality family example (`sfBorel.tex:312`) | `example_upperBound_equality_family` | `UpperBound.lean` |
| Thm. `thm: equality of waldschmidt constant` (`sfBorel.tex:317`) | `waldschmidtConstant_eq_lowerBound` | `ExactValues.lean` |
| Section 5 `13 / 5` example (`sfBorel.tex:355`) | `example_eq_lowerBound_family` | `ExactValues.lean` |
| Cor. `cor: Waldschmidt constant` (`sfBorel.tex:363`) | `tPrimeList_isPrefix_gapList_iff`, `waldschmidtConstant_eq_of_truncation` | `ExactValues.lean` |
| Section 5 `Fin 20` example (`sfBorel.tex:369`) | `example_cor_fin20` | `ExactValues.lean` |
| Sequences `a_j, b_j` (`sfBorel.tex:373`) | `seqA`, `seqB`, `seqB_sub_seqA_int`, `seqB_sub_seqA`, `seqA_eq_seqB_pred_add_one` | `ExactValues.lean` |
| Section 5 rational realization theorem (`sfBorel.tex:379`) | `exists_sfPrincipalBorel_waldschmidtConstant_eq` | `ExactValues.lean` |
| Thm. `thm: upper and lower bound of Borel ideals` (`sfBorel.tex:410`) | `sfFinsetSup`, `sfFinsetInf`, `waldschmidtConstant_sfBorelIdeal_sandwich` | `BorelAndLex.lean` |
| Def. `def: square-free lex ideal` (`sfBorel.tex:418`) | `MvPolynomial.sfLexIdeal` | `SquarefreeBorel` |
| Thm. `thm: the Waldschmidt constant of lex ideals` (`sfBorel.tex:421`) | `sfLexIdeal_waldschmidtConstant_upper`, `sfLexIdeal_waldschmidtConstant_lower_of_ge`, `sfLexIdeal_waldschmidtConstant_lower_of_lt`, `sfLexIdeal_waldschmidtConstant_eq_of_ge_pred` | `BorelAndLex.lean` |

## Formalization Notes

- **Subscripts and typographical conventions**: Variables `x_1, ..., x_n` in the paper correspond to 0-based `Fin n` coordinates in `MvPolynomial (Fin n) K`, bridged to 1-based positions via `oneIdx`. In Corollary `cor: Waldschmidt constant` (`sfBorel.tex:124, 364`, `arXiv:2609.32524v1`), `i_{t_{k_1}+1} \le t_l` is a brace typo for `i_{t_{k_1}} + 1 \le t_l` matching Remark `remk: existence of l ...` (`sfBorel.tex:207`); in the proof of Theorem `thm: lower-bound in general` (`sfBorel.tex:245`), `i_{t_{k_p}} - t_{k_{p+1}} - 1` is a display typo for `i_{t_{k_p}} - i_{t_{k_{p+1}}} - 1`. In the Section 5 rational realization theorem (`sfBorel.tex:379`), `\mathbb{N}` denotes the positive integers (`1 ≤ k`), as reflected in `k - 1` and `2 ≤ j ≤ k` in its proof.
- **Ambient ring vs. shifted subring in the Section 4 `i_1 = 1` reduction (`sfBorel.tex:271`, `arXiv:2609.32524v1`)**: Under the standing ring convention $S = \mathbb{K}[x_1, \dots, x_n]$ (`sfBorel.tex:142`), Section 4 states that for a square-free monomial $m = x_{i_1} x_{i_2} \cdots x_{i_s}$ with $i_1 = 1$, $\widehat{\alpha}(\mathrm{sfBorel}(m)) = 1 + \widehat{\alpha}(\mathrm{sfBorel}(m / x_1))$. If $\mathrm{sfBorel}(m / x_1)$ is formed inside the full ambient ring $S = \mathbb{K}[x_1, \dots, x_n]$, Borel moves of variables in $m / x_1$ can replace indices by $x_1$, reducing the Waldschmidt constant strictly below $\widehat{\alpha}(\mathrm{sfBorel}_S(m)) - 1$. Specifically, `Papers.arxiv_2609_32524.sfBorel_div_x1_ambient_counterexample` (in [`UpperBound.lean`](Papers/arxiv_2609_32524/UpperBound.lean)) proves over $\mathbb{Q}[x_1, x_2, x_3, x_4]$ (`MvPolynomial (Fin 4) ℚ`) that $m = x_1 x_2 x_4$ satisfies $\widehat{\alpha}(\mathrm{sfBorel}_S(x_1 x_2 x_4)) = 3 \ne 1 + 3/2 = 1 + \widehat{\alpha}(\mathrm{sfBorel}_S(x_2 x_4))$. The identity holds once $\mathrm{sfBorel}(m / x_1)$ is formed inside the shifted subring $\mathbb{K}[x_2, \dots, x_n] \cong \mathbb{K}[y_1, \dots, y_{n-1}]$ via `shiftPredFinset`, proved as `Papers.arxiv_2609_32524.waldschmidtConstant_sfPrincipalBorelIdeal_zero_mem` in [`UpperBound.lean`](Papers/arxiv_2609_32524/UpperBound.lean). The subsequent Section 4 results (`upperBound_waldschmidtConstant` and `waldschmidtConstant_eq_upperBound`) directly assume $2 \le i_1 \le s - 1$ and are proved unconditionally as stated.

## Verification

Verified on a clean build under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

```bash
lake build \
  PaperLib.RingTheory.MvPolynomial.WaldschmidtConstant \
  PaperLib.RingTheory.MvPolynomial.SquarefreeBorel
lake exe runLinter --no-build \
  PaperLib.RingTheory.MvPolynomial.WaldschmidtConstant \
  PaperLib.RingTheory.MvPolynomial.SquarefreeBorel
lake env .lake/build/bin/module-system 'Papers.arxiv_2609_32524' \
  PaperLib.RingTheory.MvPolynomial.WaldschmidtConstant \
  PaperLib.RingTheory.MvPolynomial.SquarefreeBorel
```
