# Moments for Generalizations of a Coin Flip Game (`arXiv:2605.19904`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jia Huang, *Moments for generalizations of a coin flip game* (`arXiv:2605.19904`, compiled source `CoinMoment.tex`).

## Formalization Notes

Reference source: Jia Huang, *Moments for generalizations of a coin flip game* (`arXiv:2605.19904`, `CoinMoment.tex`).

### 1. Boundary value $c_{n,n}$ for Fubini partial-sum coefficients (Section 2, line 251)

- **Compiled source statement**: In the Remark at lines 242–258 of `CoinMoment.tex` (Section `\label{sec:sum}`), after defining the ordered Bell (Fubini) numbers
  $$b_n := \sum_{i=0}^\infty \frac{i^n}{2^{i+1}} = \sum_{i=0}^n e_{n,i} 2^{n-i}$$
  (Eq. `\label{eq:Fubini}`, line 245) and the triangular array
  $$c_{n,\ell} := \binom{n}{\ell} \sum_{i=0}^n \sum_{j=0}^i (-1)^j \binom{n+1}{j} (i+1-j)^\ell 2^{n-i}$$
  (line 250), line 251 states that $b_n$ is a special case `"since $c_{n,n} = b_n$"`.
- **Note**: At $n = 0$ one indeed has $c_{0,0} = 1 = b_0$, whereas for every $n \ge 1$, Euler's alternating-sum identity for $e_{n,i+1}$ shifts the power of $2$ by one relative to $b_n$, giving $c_{n,n} = 2 b_n$. Indeed, in the immediately following partial-sum identity (line 257),
  $$\sum_{d=0}^k \frac{d^n}{2^d} = 2 b_n - \sum_{\ell=0}^n \frac{c_{n,\ell} k^{n-\ell}}{2^k},$$
  evaluating at $k = 0$ requires $c_{n,n} = 2 b_n$ for all $n \ge 1$ (matching the paper's own explicit examples for $n = 1, \dots, 5$ in lines 263–267, whose numerators have constant terms $2, 6, 26, 150, 1082 = 2 b_n$).
- **Lean 4 counterexample and formalization**:
  - `CoinMoment.fubiniCoeff_one_one_ne_orderedBell_one` in [`EulerianSums.lean`](Papers/arxiv_2605_19904/EulerianSums.lean) proves `fubiniCoeff 1 1 ≠ (Nat.orderedBell 1 : ℤ)` (evaluating to $2 \ne 1$).
  - `CoinMoment.fubiniCoeff_self_ne_orderedBell` proves `fubiniCoeff n n ≠ (Nat.orderedBell n : ℤ)` for every `1 ≤ n`.
- **Amended statements**:
  - `CoinMoment.fubiniCoeff_zero_zero`: `fubiniCoeff 0 0 = (Nat.orderedBell 0 : ℤ)`.
  - `CoinMoment.fubiniCoeff_self_eq_two_mul_orderedBell`: for all `1 ≤ n`, `fubiniCoeff n n = 2 * (Nat.orderedBell n : ℤ)`.
  - `CoinMoment.sum_range_pow_div_two_eq_fubiniCoeff`: proves the full partial-sum formula in line 257 unconditionally for all `n, k : ℕ`.

## Source & Attribution

- **Title**: *Moments for generalizations of a coin flip game*
- **Author(s)**: Jia Huang
- **Copyright**: Copyright © 2026 Jia Huang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.19904 (`arXiv:2605.19904v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable definitions, propositions, theorems, corollaries, examples, and remark computations across Sections 1–4 of the compiled LaTeX source (strictly preceding `\end{document}` and excluding commented draft passages; Section 5 poses open questions for future research) are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`, no custom axioms, and no external conjectural hypotheses.

One statement discrepancy in Section 2 (`c_{n,n} = b_n` vs. `c_{n,n} = 2 b_n` for `n ≥ 1`) is documented with an explicit Lean disproof and adjusted formulation in `## Formalization Notes`. Standard nondegeneracy and positivity hypotheses (`0 < p < 1`, `0 < p_a` for letters in the target word `S`, `1 ≤ k`, `1 ≤ l`) are stated explicitly on the corresponding theorems, and `CoinMoment.wordProd` multiplies over the full length $\ell$ of a finite word $w = w_1 \cdots w_\ell$ (matching the intended monomial rather than the final subscript $m$ printed in line 520).

## Probability Carrier and Definitions

- **Sample space and waiting time**: Infinite i.i.d. sequences `ω : ℕ → α` equipped with `CoinMoment.iidMeasure μ₀ = Measure.infinitePi (fun _ ↦ μ₀)`, specialized to `CoinMoment.coinMeasure p` on `Bool` and `CoinMoment.dieMeasure p` on `Fin m`. The waiting time `CoinMoment.wordWaitTime S ω` is the first index `d` at which `S` appears as a suffix of `List.infPrefix ω d`.
- **Word combinatorics**: Contiguous avoidance `CoinMoment.WordAvoids`, first-occurrence words `CoinMoment.WordFirstEnds` (equivalently `avoidingOfLength α S d` and `firstEndsOfLength α S d`), overlaps `CoinMoment.wordOverlaps` (`IsOverlap`), and explicit word-splitting equivalences (`firstEndsSumAvoidingEquiv`, `avoidingWordEquivFirstEnds`) underpinning the Goulden–Jackson cluster relations.

## Section-to-Module Mapping

| Paper Section | Module | Main Contents & Declarations |
|:--- |:--- |:--- |
| Section 2 | [`EulerianSums.lean`](Papers/arxiv_2605_19904/EulerianSums.lean) | 1-indexed Eulerian numbers `eulerianNum` (bridged to `Nat.eulerianNumber`), extended Eulerian polynomials/numbers `extEulerianPoly` and `extEulerian`, Tables 1–2, Carlitz–Worpitzky identities (`sum_range_pow_mul_eq`, `hasSum_pow_mul_carlitz`, `hasSum_pow_mul_Ici_succ`, `extEulerian_eq_sum_choose`, `sum_extEulerian_mul_choose`), ordered Bell series `hasSum_pow_div_two_succ_eq_orderedBell`, Fubini partial sums `sum_range_pow_div_two_eq_fubiniCoeff`, and `c_{n,n}` discrepancy/repair |
| Shared foundation | [`StoppingGame.lean`](Papers/arxiv_2605_19904/StoppingGame.lean) | `iidMeasure`, `coinMeasure`, `dieMeasure`, `wordWeight`, `wordProb`, `WordAvoids`, `WordFirstEnds`, `wordOverlaps`, `wordWaitTime`, exponential integrability `exists_pos_integrable_exp_mul_wordWaitTime`, PGF/moment series `hasSum_pgf_wordWaitTime` / `hasSum_moment_wordWaitTime`, prefix-renewal `setIntegral_pow_wordWaitTime_of_prefix_renewal`, and splitting bijections |
| Section 3 intro & Section 3.1 | [`CoinFlipHeads.lean`](Papers/arxiv_2605_19904/CoinFlipHeads.lean) | `Z(S)` and fair-coin `\label{eq:E}` moment series (`hasSum_firstEnds_wordProb`, `hasSum_fairCoin_wordWaitTime_moment`), recursive and Eulerian formulas `\label{thm:Hk}` (`integral_pow_wordWaitTime_replicate_true_rec`, `integral_pow_wordWaitTime_replicate_true_eulerian`), closed forms `\label{cor:Hk}` (`n = 1..4`) and `p = 1/2` cases, `orderFib` (with `orderFib_two_eq_fib`) and `\label{eq:H1}`, `p = 1/m` integrality, OEIS A000629, A302922, A201339, A352971, A201354, A201365 tables |
| Section 3.2 | [`CoinFlipHeadsTail.lean`](Papers/arxiv_2605_19904/CoinFlipHeadsTail.lean) | `zpow`-guarded tail series and `\label{thm:HkT}` recurrences (`integral_pow_wordWaitTime_replicate_true_append_false_rec`, `integral_pow_wordWaitTime_replicate_true_append_false_eulerian`), closed forms `\label{cor:HkT}` (`n = 1..5`), fair-coin `Nat.orderedBell` recurrence, OEIS A162509 table, `orderFibPartialSum` ($\overline{F}_i^k$), two-term recurrence, partial-sum identity (`1 ≤ k`), `1^k 0`-removal bijection `firstEndsReplicateAppendFalseEquivAvoiding`, and Bates et al. swap-equivalence characterization (`swapSetoid`) with `a = HTH` counterexample |
| Section 4.1 & Section 1 (`ABRACADABRA`) | [`DieExpectation.lean`](Papers/arxiv_2605_19904/DieExpectation.lean) | Formal generating functions `avoidingGF` / `firstEndsGF` and `\label{eq:Z}` in `PowerSeries`/`LaurentSeries` (`gouldenJackson_avoidingGF_mul_eq_one`, `laurent_firstEndsGF_eq`), formal-variable specialization `formalDieWeights`, rational PGF `\label{eq:h}` (`diePgfRat`, `exists_gt_one_pgf_wordWaitTime_eq_diePgfRat`), `\label{thm:die}` (`integral_wordWaitTime_eq_sum_wordOverlaps`, `integral_wordWaitTime_dieMeasure_eq`), unbiased die, MATHCounts `HTT` (`27/2`), `ABRACADABRA` (`26^11 + 26^4 + 26`), reversal invariance, `\label{cor:extrema}` (i)–(ii), and 3-face biased counterexample |
| Section 4.2 & Eq. (1) | [`HigherMoments.lean`](Papers/arxiv_2605_19904/HigherMoments.lean) | Euler operator `iteratedOmega`, partition insertion bijection `finpartitionInsertEquiv`, `\label{lem:Omega}` (`iteratedOmega_comp`), exponential substitution `iteratedDeriv_comp_exp_zero`, `\label{thm:moment}` (`integral_pow_wordWaitTime_eq_sum_finpartition`), `n = 1..4` expansions (`integral_pow_one_wordWaitTime_eq`–`integral_pow_four_wordWaitTime_eq`), reversal invariance `integral_pow_wordWaitTime_reverse`, variance `variance_wordWaitTime_eq`, and coin-flip corollaries for `H^k` and `H^k T^\ell` (`1 ≤ k`, `1 ≤ l`) |

## Build and Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2605_19904'
```
