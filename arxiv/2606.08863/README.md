# Monotone Convergence Theorems Equivalent to Markov's Principle

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the constructive definitions, propositions, lemmas, corollaries, and separating counterexamples in **Douglas S. Bridges**, *Monotone convergence theorems equivalent to Markov's principle* (`arXiv:2606.08863`, submitted 2026-06-07).

## Formalization Notes

Every numbered proposition, lemma, and corollary in Douglas S. Bridges, *Monotone convergence theorems equivalent to Markov's principle* (`arXiv:2606.08863`, `MP_and_provisional_convergence_080626.tex`, submitted 2026-06-07) holds verbatim and is formalized without modification.

The only discrepancy noted occurs in an unnumbered prose remark illustrating Specker sequences:

### 1. Provisional Non-Convergence of `(x - s_n)` at the Midpoint `x = 1/2`

- **Source location**: `arXiv:2606.08863`, `MP_and_provisional_convergence_080626.tex`, lines 183–189 (unnumbered remark immediately preceding Lemma 1).
- **Note**: The prose states that for a Specker sequence $\mathbf{s} = (s_n)_{n \ge 1}$ in $[0, 1]$ and *each* $x \in [0, 1]$, the sequence $(x - s_n)_{n \ge 1}$ is neither convergent to $0$ nor provisionally convergent to $0$, arguing that choosing $\varepsilon > 0$ with $|x - s_n| > \varepsilon$ eventually ensures $|t| \ge |x - s_n| - \varepsilon / 2 > \varepsilon / 2$ whenever $|x - s_n - t| < \varepsilon / 2$ eventually.
  1. The lower bound $|t| > \varepsilon / 2$ holds pointwise and implies that $(x - s_n)$ does not converge to $0$ for every $x \in [0, 1]$, because it is eventually bounded away from $0$.
  2. However, the lower bound $|t| > \varepsilon / 2$ is strictly weaker than the inequality $|t| > \varepsilon$ (with radius $\delta$ paired against the same $|t| > \delta$) needed to refute provisional convergence to $0$. At the endpoints $x = 1$ and $x = 0$ (and more generally when one side of $x$ contains a uniform neighborhood avoiding $(x - s_n)$), provisional convergence to $0$ indeed fails because $(1 - s_n) \in (\varepsilon, 1]$ eventually, allowing $t = (1 + \varepsilon)/2$ and $\delta = 1/2 < t$.
  3. At the midpoint $x = 1/2$, symmetric oscillation between values near $0$ and $1$ can satisfy $|1/2 - s_n| > 1/4$ everywhere while still forcing $|1/2 - s_n - t| < \delta$ to imply $|t| \le \delta$: specifically, if $s$ alternates symmetrically around $1/2$ via $s_{2k} = w_k$, $s_{2k+1} = 1 - w_k$ for any Specker sequence $w$ in $[0, 1]$, then $s$ remains a Specker sequence in $[0, 1]$ while $1/2 - s_{2k+1} = -(1/2 - s_{2k})$, so eventual $\delta$-closeness to $t$ forces $|2t| \le |(t - (1/2 - s_{2N})) + ((1/2 - s_{2N}) + t)| < 2\delta$ and hence $|t| \le \delta$. Even unconditionally without invoking a Specker sequence, the $[0, 1]$-valued sequence $0, 1, 0, 1, \dots$ is eventually bounded away from $1/2$ yet satisfies both properties for $(1/2 - s_n)$.
- **Lean witnesses and amended statements** (`Papers/arxiv_2606_08863/ProvisionalConvergence.lean`, `namespace Papers.arxiv_2606_08863`):
  - True non-convergence on all of `[0, 1]` and the lower bound: `not_convergesTo_sub_zero_of_isSpeckerSeq` and `abs_gt_half_of_sub_abs_lt_half`.
  - Validated endpoint non-provisional-convergence: `not_isProvisionallyConvergentZero_one_sub_of_isSpeckerSeq` (`x = 1`) and `not_isProvisionallyConvergentZero_zero_sub_of_isSpeckerSeq` (`x = 0`).
  - Midpoint counterexamples at `x = 1/2`: `zeroOneAltSeq` (`eventuallyBoundedAway_zeroOneAltSeq_half`, `not_convergesTo_half_sub_zeroOneAltSeq_zero`, `isProvisionallyConvergentZero_half_sub_zeroOneAltSeq`) and `interleaveSymmSeq` (`IsSpeckerSeq.interleaveSymmSeq`, `not_convergesTo_half_sub_interleaveSymmSeq_zero`, `isProvisionallyConvergentZero_half_sub_interleaveSymmSeq`).

## Source & Attribution

- **Title**: *Monotone convergence theorems equivalent to Markov's principle*
- **Author(s)**: Douglas S. Bridges (Department of Mathematics & Statistics, University of Canterbury, Christchurch, New Zealand)
- **Copyright**: Copyright © 2026 Douglas S. Bridges (retained under CC BY 4.0).
- **Source**: [https://arxiv.org/abs/2606.08863](https://arxiv.org/abs/2606.08863) (`arXiv:2606.08863v1`, submitted 2026-06-07; arXiv math.LO)
- **Source Paper License**: Creative Commons Attribution 4.0 International ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2606_08863.lean` and `Papers/arxiv_2606_08863/*.lean`) and companion `README.md` is an AI-generated mathematical formalization adapted from `arXiv:2606.08863`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations in `Papers/arxiv-2606.08863` are proved in **Lean under standard Lean axioms**—in fact strictly constructively using only `[propext, Quot.sound]`, without `Classical.choice`, external megatheorems, or unproven conjecture axioms.

- **Constructive Bishop-real foundation (`PaperLib.Analysis.BishopReal.*`)**:
  - Constructive rational fractions (`BishopRat`), regular dyadic Cauchy sequences (`BishopReal`) with constructive equality (`≈`), affirmative strict order (`<`), weak order (`≤` as `¬ (y < x)`), tight apartness (`Apart`), rational density, Archimedean bounds, decidable bounded-search splitting (`cotransSplit`), constructive ordered-ring operations, positive/apart reciprocals (`invOfPos`, `invOfApart`), natural powers, and dyadic binary series (`binarySeries`).
  - Constructive sequence convergence (`ConvergesTo`, `IsConvergent`, `IsDecreasing`), eventual and uniform separation (`EventuallyBoundedAway`, `UniformlyEventuallyBoundedAwayIcc`, `IsSpeckerSeq`), and canonical `Prop` formulations of `LimitedPrincipleOfOmniscience` (`LPO`), `MarkovPrinciple` (`MP`), and `AntiSpeckerProperty` (`AS_[0,1]`).
  - Classical bridge (`PaperLib.Analysis.BishopReal.Classical`): proves under standard Lean axioms (using `Classical.choice`) that `Quotient instSetoidBishopReal` is order- and ring-isomorphic to Mathlib's `ℝ`, and that `LPO`, `MP`, and `AS_[0,1]` hold classically (via Bolzano–Weierstrass sequential compactness on `[0, 1]`).
- **Paper results (`Papers.arxiv_2606_08863`)**:
  - Provisional convergence to `0`, congruence/shift/negation invariance, and Proposition 1 (`convergesTo_zero_iff_isConvergent_and_provisional`).
  - Specker-sequence non-convergence across `[0, 1]`, failure of provisional convergence at the endpoints `x = 1` and `x = 0`, and midpoint (`x = 1/2`) counterexamples (`zeroOneAltSeq`, `interleaveSymmSeq`) refining the prose remark at lines 183–189.
  - Lemma 1 (`pow_succ_isProvisionallyConvergentZero_and_lt_one`) and Proposition 2 (`markovPrinciple_iff_provisional_monotone_convergence`).
  - Negative convergence to `0`, its constructive cofinal characterization via bounded triangular pairing (`exists_strictMono_abs_gt_iff_forall_exists_ge`), Proposition 3 (`IsNegativelyConvergentZero.isProvisionallyConvergentZero`), the alternating unit counterexample `(-1)^{n-1}` (`alternatingSignSeq`), Proposition 4 (`convergesTo_zero_iff_isConvergent_and_negative`), and Proposition 5 (`markovPrinciple_iff_negative_monotone_convergence`).
  - Apparent convergence to `0` (`IsApparentlyConvergentZero`), Proposition 6 (`isNegativelyConvergentZero_of_apparently_of_antiSpecker`), decreasing Specker-sequence separation (`isApparentlyConvergentZero_of_isDecreasing_of_isSpeckerSeq`, `not_convergesTo_zero_of_isSpeckerSeq`, `not_isConvergent_of_isSpeckerSeq`), Corollary 1 (`convergesTo_zero_iff_apparently_of_mp_and_antiSpecker`), and concrete non-degenerate sequence witnesses (`dyadicGeometricSeq`).

## Section-to-Module Mapping

| Source Location (`arXiv:2606.08863`) | Lean Module | Key Declarations (`Papers.arxiv_2606_08863`) |
|:--- |:--- |:--- |
| Root export | `Papers/arxiv_2606_08863.lean` | Re-exports both paper modules |
| Lines 138–266 (Def. of provisional convergence, Prop. 1 `\label{1}`, lines 178–189, Lemma 1 `\label{130511a3}`, Prop. 2 `\label{2}`) | `Papers/arxiv_2606_08863/ProvisionalConvergence.lean` | `IsProvisionallyConvergentZero`, `convergesTo_zero_iff_isConvergent_and_provisional`, `not_convergesTo_sub_zero_of_isSpeckerSeq`, `not_isProvisionallyConvergentZero_one_sub_of_isSpeckerSeq`, `interleaveSymmSeq`, `pow_succ_isProvisionallyConvergentZero_and_lt_one`, `markovPrinciple_iff_provisional_monotone_convergence` |
| Lines 274–428 (Def. of negative convergence, Prop. 3 `\label{3005a3}`, lines 302–312, Prop. 4 `\label{3005a1}`, Prop. 5 `\label{3005a2}`, Def. of apparent convergence, Prop. 6 `\label{1207a1}`, lines 407–410, Cor. 1 `\label{1207a1a}`) | `Papers/arxiv_2606_08863/NegativeApparentConvergence.lean` | `IsNegativelyConvergentZero`, `exists_strictMono_abs_gt_iff_forall_exists_ge`, `IsNegativelyConvergentZero.isProvisionallyConvergentZero`, `alternatingSignSeq`, `convergesTo_zero_iff_isConvergent_and_negative`, `markovPrinciple_iff_negative_monotone_convergence`, `IsApparentlyConvergentZero`, `isNegativelyConvergentZero_of_apparently_of_antiSpecker`, `convergesTo_zero_iff_apparently_of_mp_and_antiSpecker`, `dyadicGeometricSeq` |

See `## Formalization Notes` for a note on the prose remark at lines 183–189 of `MP_and_provisional_convergence_080626.tex`.
