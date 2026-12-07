# Log-concavity of subsequence counts of words

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Log-concavity of subsequence counts of words*
- **Author(s)**: Vincent Vatter
- **Source**: https://arxiv.org/abs/2608.22147
- **Source Paper License**: CC0-1.0 (https://creativecommons.org/publicdomain/zero/1.0/)
- **Copyright**: Dedicated to the public domain under CC0-1.0.
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source work. No endorsement by or affiliation with the original authors or copyright holders is implied.

- **Author**: Vincent Vatter (University of Florida)
- **arXiv**: [`arXiv:2608.22147v1`](https://arxiv.org/abs/2608.22147v1) (August 2026)
- **Umbrella module**: `Papers/arxiv_2608_22147.lean` (`Papers.arxiv_2608_22147`)

## Scope

This directory formalizes the entirety of Vincent Vatter's short note *Log-concavity of subsequence
counts of words* (`arXiv:2608.22147v1`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external `megatheorem` axioms, and zero
open-conjecture or conditional hypotheses.

For a word $w$ over an arbitrary alphabet $\alpha$ (requiring neither decidable equality nor
finiteness on $\alpha$), $\binom{w}{k}$ (`List.subseqCount w k`) counts the distinct length-$k$
scattered subsequences (`List.Sublist`) of $w$. Vatter gives a self-contained proof of P. J.
Chase's 1976 theorem that $\binom{w}{0}, \binom{w}{1}, \dots$ is log-concave by decomposing
nonempty subsequences according to their first letter and expressing consecutive count ratios as
weighted averages over first-occurrence letter tails.

## Module Structure and Source Mapping

| Source (`word_unimodal_arxiv.tex`, `arXiv:2608.22147v1`) | Module | Key Lean declarations |
|:--- |:--- |:--- |
| Line 24: $\binom{w}{k}$ (distinct length-$k$ subsequences of $w$) | `Papers/arxiv_2608_22147/TailDecomposition.lean` | `List.subseqSet`, `List.subseqCount`, `List.subseqFinset`, `List.subseqCount_pos_iff`, `List.Nodup.subseqCount_eq_choose` |
| Lines 30–34: $\ell$-tail $w_\ell$ and $\binom{w}{k + 1} = \sum_\ell \binom{w_\ell}{k}$ | `Papers/arxiv_2608_22147/TailDecomposition.lean` | `List.alphabetFinset`, `List.letterTail`, `List.existsUnique_prefix_letterTail`, `List.cons_sublist_iff_mem_and_sublist_letterTail`, `List.subseqCount_succ_eq_sum_letterTail` |
| Lines 35–42: ratio $\rho_k(w)$, log-concavity equivalence, and weighted average $(\dagger)$ | `Papers/arxiv_2608_22147/LogConcavity.lean` | `List.subseqRatio`, `List.subseqRatio_denom_pos`, `List.subseqCount_mul_le_sq_iff_subseqRatio_le`, `List.subseqRatio_succ_eq_sum_div_sum`, `List.subseqRatio_succ_eq_weighted_avg` |
| Lines 44–50: Claim 2 ($w = uv \implies \rho_k(v) \le \rho_k(w)$) | `Papers/arxiv_2608_22147/LogConcavity.lean` | `List.subseqRatio_le_of_eq_append`, `List.subseqRatio_le_append_left`, `List.subseqRatio_le_cons`, `List.IsSuffix.subseqRatio_le` |
| Lines 26–28, 53–54: Theorem 1 ($\binom{w}{k - 1}\binom{w}{k + 1} \le \binom{w}{k}^2$ for $k \ge 1$) and unimodality | `Papers/arxiv_2608_22147/LogConcavity.lean` | `List.subseqRatio_succ_le`, `List.mul_subseqCount_le_sq`, `List.isLogConcaveAt_subseqCount`, `List.isLogConcaveSeq_subseqCount`, `List.hasNoInternalZerosFin_subseqCount`, `List.isUnimodalFin_subseqCount` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2608_22147'
```
