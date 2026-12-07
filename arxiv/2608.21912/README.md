# The Parameterized Periodicity Lemma (`arXiv:2608.21912`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Rikuya Hamai, Yuto Nakashima, and Shunsuke Inenaga,
*The Parameterized Periodicity Lemma* (`arXiv:2608.21912`), proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *The Parameterized Periodicity Lemma*
- **Author(s)**: Rikuya Hamai, Yuto Nakashima, Shunsuke Inenaga
- **Copyright**: Copyright © 2026 Rikuya Hamai, Yuto Nakashima, Shunsuke Inenaga (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.21912 (`arXiv:2608.21912v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

For a string `s : List α` over an alphabet `α`, let $\Sigma_s$ (`stringAlphabet s`) denote the
finite set of distinct letters occurring in `s`, and let $\sigma = |\Sigma_s|$
(`(stringAlphabet s).ncard`). A positive integer $p \le |s|$ is a *parameterized period*
(p-period, `IsParamPeriod s p`) if there exists a bijection `f : Equiv.Perm α` such that
$f(s[i]) = s[i + p]$ for all $0 \le i < |s| - p$.

The main theorem establishes the optimal Fine--Wilf type bound for parameterized periods:
if $p$ and $q$ are parameterized periods of $s$, $d = \gcd(p, q)$, and
$|s| \ge p + q + d(\sigma - 3) + 1$, then $d$ is also a parameterized period of $s$.
Matching lower-bound instances of length $p + q + d(\sigma - 3)$ are constructed for every
$\sigma \ge 2$ and every $d = n \ge 1$ (with $p = 2n$, $q = 3n$), showing that the bound is tight.

Ordinary periods (`IsPeriod`) and the classical Fine--Wilf theorem (`lemma_periodicity`) are built
directly on Mathlib's `List.HasPeriod` and `List.HasPeriod.gcd` (`Mathlib.Data.List.PeriodicityLemma`).

## Main Results

Every definition, fact, lemma, and theorem compiled in `main.tex` is
formalized under `namespace Papers.arxiv_2608_21912`:

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2608_21912.*`) | Summary |
| :--- | :--- | :--- |
| Section 2.1 (`\Sigma_w`) | `stringAlphabet` | Set of distinct letters occurring in a string |
| Section 2.2 (Period) | `IsPeriod` | Ordinary period $1 \le p \le \|s\|$ via `List.HasPeriod` |
| Lemma 1 (`lem:periodicity`, Fine--Wilf 1965) | `lemma_periodicity` | Classical periodicity lemma via `List.HasPeriod.gcd` |
| Section 2.3 (`\approx`) | `ParamEquivWith`, `ParamEquiv`, `example_paramEquiv_section2` | Parameterized equivalence and Section 2.3 example |
| Section 2.4 (`\parallel_f`, `\parallel`, `\mathrm{p}`) | `IsParamPeriodWith`, `IsParamPeriod`, `minParamPeriod` | Parameterized periods and minimum p-period |
| Fact 1 (`fact:restrict-alphabet`) | `fact_restrict_alphabet`, `fact_restrict_alphabet_arbitrary_compl` | Restricting associated bijections to $\Sigma_s$ with arbitrary values on $\Sigma \setminus \Sigma_s$ |
| Fact 2 (`main.tex:151`) | `fact_paramPeriod_getElem` | Pointwise character shift $f(s[i]) = s[i + p]$ |
| Lemma 2 (`lem:prev-p-perlem1`, Apostolico--Giancarlo 2008) | `lemma_prev_p_perlem1` | Parameterized periodicity for commuting bijections when $p + q \le \|s\|$ |
| Lemma 3 (`lem:permutation`, Hamai et al. 2024) | `lemma_permutation` | Permutations agreeing on $\|\Sigma\| - 2$ elements commute |
| Lemma 4 (`lem:prev-p-perlem2`, Ideguchi et al. 2023) | `lemma_prev_p_perlem2` | Parameterized periodicity under $p + q + \min(p, q)(\sigma - 1) \le \|s\|$ |
| Lemma 5 (`lem:prev-p-perlem3`, Hamai et al. 2024) | `lemma_prev_p_perlem3` | Parameterized periodicity under $p + q + \min(p, q)(\sigma - 2) \le \|s\|$ |
| Lemma 6 (`lem:substr-character-occ`, Hamai et al. 2024) | `lemma_substr_character_occ` | Alphabet size lower bound for substrings of length $\ge p(k - 1) + 1$ |
| Section 3.1 ($\sigma = 2$) | `theorem_periodicity_binary` | Binary parameterized periodicity lemma ($p + q - d + 1 \le \|s\|$) |
| Lemma 7 (`lem:period-d`) | `lemma_period_d` | String-independent local $d$-step transition permutation $h_i$ (generalized without requiring $p \le q$) |
| Section 3.2 ($\sigma \ge 3$) | `theorem_periodicity_ge_three` | General parameterized periodicity lemma for $\sigma \ge 3$ |
| **Theorem 1** (`thm:periodicity`) | `theorem_periodicity` | Optimal Parameterized Periodicity Lemma for all $\sigma$ |
| **Theorem 2** (Section 4) | `theorem_tightness_parametric`, `theorem_tightness` | Matching lower-bound instances of length $p + q + d(\sigma - 3)$ for all $\sigma \ge 2$ |
| Non-vacuity witnesses | `witness_theorem_periodicity_nonvacuous`, `witness_theorem_periodicity_binary_nonvacuous` | Concrete non-degenerate instances of Theorem 1 for $\sigma = 4$ and $\sigma = 2$ |

## Module Structure

- `Papers/arxiv_2608_21912.lean`: Root export module re-exporting all submodules.
- `Papers/arxiv_2608_21912/Defs.lean`: Alphabet, ordinary/parameterized periods, Fact 1, Fact 2,
  and Lemma 1 (`List.HasPeriod.gcd`).
- `Papers/arxiv_2608_21912/Preliminaries.lean`: Unconditional proofs of Lemma 2, Lemma 3 (via
  permutation parity `Equiv.Perm.sign`), and Lemma 6.
- `Papers/arxiv_2608_21912/Periodicity.lean`: Binary case ($\sigma = 2$), Lemma 7, general case
  ($\sigma \ge 3$), Theorem 1, and Lemmas 4 and 5.
- `Papers/arxiv_2608_21912/Tightness.lean`: Block-string constructions, Theorem 2 (both on `Fin σ`
  and over arbitrary alphabets with an embedding `Fin σ ↪ α`), and non-vacuity witnesses.

## Formalization Notes

- **Integer arithmetic in length bounds:** The length bounds in Theorem 1
  (`|s| ≥ p + q + d(σ - 3) + 1`), Lemma 5 (`|s| ≥ p + q + min(p, q)(σ - 2)`), and Theorem 2
  (`|s| = p + q + d(σ - 3)`) are stated in `ℤ` so that `σ - 3` (respectively `σ - 2`) evaluates
  without natural-number subtraction truncation when `σ = 2` (or `σ = 1`).
- **Self-contained proofs of cited preliminaries:** All preliminary results cited in Section 2.4
  (Fine--Wilf 1965 via Mathlib, Apostolico--Giancarlo 2008, Ideguchi et al. 2023, and Hamai et al.
  2024) are proved unconditionally under standard Lean axioms.
- **Slight generalization of Lemma 7 (`lem:period-d`):** The proof of Lemma 7 only uses `1 ≤ p`
  and `i < p - gcd p q`, so `lemma_period_d` omits the unused `p ≤ q` assumption and strictly
  generalizes the source statement.
