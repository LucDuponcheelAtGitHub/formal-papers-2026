# Estimating Many Constants With a Coin (`arXiv:2608.20579`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Estimating Many Constants With a Coin* by Shalosh B. Ekhad and
Doron Zeilberger (`arXiv:2608.20579`, `arXiv:2608.20579v1`, dated Aug. 20, 2026).

## Formalization Notes

Source: Shalosh B. Ekhad and Doron Zeilberger, *Estimating Many Constants With a Coin*,
`arXiv:2608.20579` (`arXiv:2608.20579v1`, dated Aug. 20, 2026; compiled Plain TeX file
`propp.tex`).

Below we record three minor formula and index-shift discrepancies in the compiled text of
`propp.tex` (`arXiv:2608.20579v1`), together with the corresponding Lean 4 evaluations and
amended theorems on the canonical coin-tossing Markov-chain law `coinWalkLaw p`.

---

### 1. Fair-Coin Numerator in the Displayed Catalan Sum (`propp.tex`, lines 88–92; `arXiv:2608.20579v1`)

- **Source location**: Section *Jim Propp's original sum*, `propp.tex` lines 81–96.
- **Note**: On the stopping fiber where the number of Heads first exceeds the number of
  Tails by $1$ after $k + 1$ Heads and $k$ Tails (`propp.tex` line 81), the total number of
  tosses is $2k + 1$ and the recorded Heads-to-tosses fraction is $(k + 1) / (2k + 1)$ (consistent
  with lines 66–67, which record $1 / 1 = 1$ at $k = 0$ and $2 / 3$ at $k = 1$, and with the
  Maple command on line 94 since $C_k \cdot (k + 1) / (2k + 1) = (2k)! / (k!^2 (2k + 1))$). On
  lines 88 and 90, however, the prose writes $k / (2k + 1)$:
  $$\sum_{k=0}^{\infty} C_k \left(\frac{1}{2}\right)^{2k+1} \cdot \frac{k}{2k+1},$$
  and states on line 92 that this sum equals $\pi / 4$. Because $k / (2k + 1)$ is the
  complementary Tails-to-tosses fraction and $\sum_{k=0}^{\infty} C_k (1/2)^{2k+1} = 1$, the
  literal displayed series on line 90 converges to $1 - \pi / 4 \neq \pi / 4$.
- **Lean evaluation of the literal displayed series and non-equality**:
  - `Papers.arxiv_2608_20579.tsum_proppLiteralTerm` (`Papers/arxiv_2608_20579/ProppPi.lean`):
    proves $\sum_{k=0}^{\infty} C_k (1/2)^{2k+1} \frac{k}{2k+1} = 1 - \frac{\pi}{4}$ (matching
    the stopped Tails-to-tosses expectation `integral_fairCoin_stoppedTailsRate_eq_tsum_proppLiteralTerm`).
  - `Papers.arxiv_2608_20579.tsum_proppLiteralTerm_ne_pi_div_four` and
    `Papers.arxiv_2608_20579.tsum_proppLiteralTerm_ne_integral_fairCoin`
    (`Papers/arxiv_2608_20579/ProppPi.lean`): prove that the literal displayed series does not
    equal $\pi / 4$ or the fair-coin expected win rate under `coinWalkLaw fairCoin`.
- **Amended Lean theorems**:
  - `Papers.arxiv_2608_20579.tsum_catalan_fair_heads_ratio`
    (`Papers/arxiv_2608_20579/FirstPassage.lean`),
    `Papers.arxiv_2608_20579.proppMapleTerm_eq_catalan_heads_ratio`,
    `Papers.arxiv_2608_20579.tsum_proppMapleTerm`, and
    `Papers.arxiv_2608_20579.integral_fairCoin_stoppedWinRate`
    (`Papers/arxiv_2608_20579/ProppPi.lean`): prove that the Heads-to-tosses Catalan series
    $\sum_{k=0}^{\infty} C_k (1/2)^{2k+1} \frac{k+1}{2k+1}$, the Maple series on line 94, and
    the Bochner expectation of `stoppedWinRate 0` under `coinWalkLaw fairCoin` all equal $\pi / 4$.

---

### 2. Index Shift in the Fair-Coin Example for $A_r$ (`propp.tex`, lines 118–120; `arXiv:2608.20579v1`)

- **Source location**: Section *Generalizing*, `propp.tex` lines 113–120.
- **Note**: For the rising-factorial expectation series
  $$A_r(p) = \sum_{k=0}^{\infty} \frac{(2k)!^2 (k + r)!}{k!^2 (k + 1)! (2k + r)!} p^{k+1}(1 - p)^k$$
  defined on line 115, lines 118–120 remark that in the case $p = 1 / 2$ and $r = 2$ the exact
  value is $\frac{33\pi}{64} - 1$. Direct evaluation shows that $\frac{33\pi}{64} - 1$ is the
  exact value at $r = 3$ ($A_3(1 / 2) = \frac{33\pi}{64} - 1$), whereas at $r = 2$ one has
  $A_2(1 / 2) = \frac{3\pi}{8} - \frac{1}{2} \neq \frac{33\pi}{64} - 1$.
- **Lean disproof at $r = 2$ and exact evaluations**:
  - `Papers.arxiv_2608_20579.risingRatioSeries_two_half` and
    `Papers.arxiv_2608_20579.risingRatioSeries_two_half_ne`
    (`Papers/arxiv_2608_20579/RisingRatio.lean`): prove $A_2(1 / 2) = \frac{3\pi}{8} - \frac{1}{2}$
    and $A_2(1 / 2) \neq \frac{33\pi}{64} - 1$.
  - `Papers.arxiv_2608_20579.risingRatioSeries_three_half`
    (`Papers/arxiv_2608_20579/RisingRatio.lean`): proves $A_3(1 / 2) = \frac{33\pi}{64} - 1$.

---

### 3. Numerator of the Win-Rate Ratio in the Displayed Series for $B_d$ (`propp.tex`, lines 141–145; `arXiv:2608.20579v1`)

- **Source location**: Section *The Bruss-Paindaveiene generalization*, `propp.tex`
  lines 141–149.
- **Note**: When stopping at the first time the cumulative number of Heads exceeds the
  cumulative number of Tails by $d + 1$ with $k$ Tails tossed, the cumulative number of Heads is
  $k + d + 1$ (matching the factor $p^{k+d+1}$ in line 144) and the total number of tosses is
  $2k + d + 1$, so the recorded ratio $\#H / (\#H + \#T)$ specified on line 141 is
  $(k + d + 1) / (2k + d + 1)$. Line 144 displays the factor $(k + 1) / (2k + d + 1)$:
  $$B_d^{\mathrm{lit}}(p) = \sum_{k=0}^{\infty} C(k, d)(1 - p)^k p^{k+d+1} \frac{k + 1}{2k + d + 1}.$$
  For $d = 0$ the two expressions coincide, whereas for every $d \ge 1$ and every $p \in (0, 1]$
  (including the entire standing regime $p \in [1 / 2, 1]$), $B_d^{\mathrm{lit}}(p)$ is strictly
  smaller than the actual expected win rate. In particular, at $d = 1$ and any $p \in [1 / 2, 1]$,
  $(k + 1) / (2k + 2) = 1 / 2$ identically so $B_1^{\mathrm{lit}}(p) = 1 / 2$, whereas at $p = 1 / 2$
  the expected win rate at first passage to $+2$ is $\ln 2 > 1 / 2$.
- **Lean disproof for $d \ge 1$ and amended theorems**:
  - `Papers.arxiv_2608_20579.brussPaindaveineLiteralSeries_lt_of_pos`,
    `Papers.arxiv_2608_20579.brussPaindaveineLiteralSeries_ne_integral`, and
    `Papers.arxiv_2608_20579.brussPaindaveineLiteralSeries_one_of_ge_half`
    (`Papers/arxiv_2608_20579/BrussPaindaveine.lean`): prove strict inequality across all $d \ge 1$
    and $p \in (0, 1]$ (including $B_1^{\mathrm{lit}}(p) = 1 / 2 < \ln 2 = B_1(1 / 2)$ at
    $p = 1 / 2$ via `brussPaindaveineSeries_one_half`), giving a counterexample to equality with the expected win
    rate `∫ ω, stoppedWinRate d ω ∂ coinWalkLaw p`.
  - `Papers.arxiv_2608_20579.integral_stoppedWinRate_eq_brussPaindaveineSeries`,
    `Papers.arxiv_2608_20579.brussPaindaveineSeries_eq_integral`, and
    `Papers.arxiv_2608_20579.brussPaindaveineSeries_fourth_order_recurrence`
    (`Papers/arxiv_2608_20579/BrussPaindaveine.lean`): establish the exact series, rational
    integral representation on $[1 / 2, 1]$, and fourth-order homogeneous linear recurrence for
    the repaired expectation $B_d(p)$, alongside the exact affine bridge
    `brussPaindaveine_affine_rel` relating $B_d^{\mathrm{lit}}(p)$ and $B_d(p)$.

## Source & Attribution

- **Title**: *Estimating Many Constants With a Coin*
- **Author(s)**: Shalosh B. Ekhad, Doron Zeilberger
- **Copyright**: Copyright © 2026 Shalosh B. Ekhad, Doron Zeilberger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.20579 (`arXiv:2608.20579`, `arXiv:2608.20579v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, expectation series, closed-form evaluations, integral
representations, and linear recurrences in the compiled Plain TeX paper `propp.tex` (up to `\end`
on line 194) are formalized unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero imported megatheorems or conditional hypotheses.
The concluding two-sentence note *Rolling a Die* (`propp.tex` lines 161–169, mentioning the
preliminary companion Maple package `MultiPropp.txt`) contains no formal mathematical definitions
or theorem statements.

All paper-specific declarations reside in `namespace Papers.arxiv_2608_20579` and connect the
hypergeometric and ballot-number series directly to the canonical infinite-horizon coin-tossing
Markov chain `coinWalkLaw p = Measure.markovChainLaw (Measure.dirac 0) (integerWalk p)` on
`ℕ → ℤ` and its first-passage stopping time `firstPassageTime d` to net lead `d + 1`:

1. **Stochastic First-Passage Model and Generalized Catalan Numbers** (`FirstPassage.lean`):
   - Generalized Catalan (ballot) numbers $C(k, d) = \frac{(d + 1)(2k + d)!}{k!(k + d + 1)!}$
     (`ballotCatalan`), exact factorial divisibility, combinatorial identification with strictly
     positive ballot words (`card_strictBallotWords_eq_ballotCatalan`), specialization to ordinary
     Catalan numbers at $d = 0$, and Pascal-step recurrence (`ballotCatalan_succ_succ`).
   - Exact Otter–Kemperman hitting-time distribution `coinWalkLaw_real_firstPassageTime_eq`, total
     hitting probability `totalHittingProb` ($= 1$ for $p \in [1 / 2, 1]$ and
     $(p / (1 - p))^{d+1}$ for $p \in [0, 1 / 2)$), almost-sure termination
     `ae_firstPassageTime_ne_top` for $1 / 2 \le p$, and Bochner expectation bridges for the
     stopped rising-factorial ratio `stoppedRisingRatio` and stopped win rate `stoppedWinRate`.
2. **Jim Propp's Fair-Coin $\pi / 4$ Experiment and Strong Law** (`ProppPi.lean`):
   - Fair-coin early-exit probabilities and almost-sure recorded fractions ($1 / 2$ recording $1$
     after $1$ toss; $1 / 8$ recording $2 / 3$ after $3$ tosses; $1 / 16$ recording $3 / 5$ after
     $5$ tosses).
   - Equivalence of the Maple central-binomial series (`proppMapleTerm`) with the Catalan
     Heads-to-tosses series, exact summation to $\pi / 4$ (`tsum_proppMapleTerm`,
     `integral_fairCoin_stoppedWinRate`), and Strong Law of Large Numbers convergence of the
     $N$-round empirical estimator both abstractly (`tendsto_empirical_stoppedWinRate_fairCoin_ae`)
     and on the canonical infinite-round product probability space `coinRoundsLaw`
     (`tendsto_infiniteRounds_fairCoin_ae`).
3. **Rising-Factorial Generalization $A_r(p)$ and Third-Order Recurrence** (`RisingRatio.lean`):
   - Loaded-coin expectation series $A_r(p)$ (`risingRatioSeries`), equivalence with the Bochner
     integral of $(\#H)_r / (\#H + \#T)_r$ at first passage (`integral_stoppedRisingRatio_eq_risingRatioSeries`),
     explicit rational WZ certificate (`risingRatioWZCert`), summand creative-telescoping identity
     (`risingRatioTerm_creative_telescoping`), and Zeilberger's non-degenerate third-order linear
     recurrence (`risingRatioSeries_recurrence`, `risingRecCoeff3_pos`).
   - Closed-form fair-coin constants $A_0(1/2) = 1$, $A_1(1/2) = \pi / 4$,
     $A_2(1/2) = 3\pi / 8 - 1 / 2$, $A_3(1/2) = 33\pi / 64 - 1$, $A_4(1/2) = 85\pi / 128 - 3 / 2$,
     and $\mathbb{Q}$-linear structure $A_r(q) \in \mathbb{Q} \cdot A_1(q) + \mathbb{Q}$ for
     rational $q \in [1 / 2, 1)$ (`exists_rat_risingRatioSeries_of_rat`,
     `exists_rat_risingRatioSeries_half`).
4. **The Bruss–Paindaveine Generalization $B_d(p)$, Integral Formula, and Fourth-Order Recurrence**
   (`BrussPaindaveine.lean`):
   - Expected win-rate series $B_d(p)$ (`brussPaindaveineSeries`) at first passage to net lead
     $d + 1$, Bochner expectation identity `integral_stoppedWinRate_eq_brussPaindaveineSeries`,
     Bruss and Paindaveine's integral formula
     $$B_d(p) = (d + 1) p \int_0^1 \frac{v^d}{p + (1 - p) v^2} \, dv \qquad (p \in [1 / 2, 1])$$
     (`brussPaindaveineSeries_eq_integral`), closed-form evaluations
     $B_1(p) = -p \ln p / (1 - p)$ for $p \in [1 / 2, 1)$ and $B_1(1 / 2) = \ln 2$, and
     Zeilberger's fourth-order homogeneous linear recurrence
     (`brussPaindaveineSeries_fourth_order_recurrence`).

## Module Map

| Source Section (`propp.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Foundational walk law, ballot numbers, stopping expectations | `Papers/arxiv_2608_20579/FirstPassage.lean` | `ballotCatalan`, `coinWalkLaw`, `firstPassageTime`, `stoppedRisingRatio`, `stoppedWinRate`, `totalHittingProb_eq_one`, `ae_firstPassageTime_ne_top` |
| *Jim Propp's Way of Estimating Pi* & *Jim Propp's original sum* (lines 59–97) | `Papers/arxiv_2608_20579/ProppPi.lean` | `fairCoin`, `proppMapleTerm`, `tsum_proppMapleTerm`, `integral_fairCoin_stoppedWinRate`, `tendsto_infiniteRounds_fairCoin_ae`, `tsum_proppLiteralTerm` |
| *Generalizing* (lines 99–138) | `Papers/arxiv_2608_20579/RisingRatio.lean` | `risingRatioSeries`, `integral_stoppedRisingRatio_eq_risingRatioSeries`, `risingRatioWZCert`, `risingRatioTerm_creative_telescoping`, `risingRatioSeries_recurrence`, `risingRatioSeries_two_half`, `risingRatioSeries_three_half`, `exists_rat_risingRatioSeries_half` |
| *The Bruss-Paindaveiene generalization* (lines 139–159) | `Papers/arxiv_2608_20579/BrussPaindaveine.lean` | `brussPaindaveineSeries`, `integral_stoppedWinRate_eq_brussPaindaveineSeries`, `brussPaindaveineSeries_eq_integral`, `brussPaindaveineSeries_fourth_order_recurrence`, `brussPaindaveine_affine_rel` |
| Paper umbrella | `Papers/arxiv_2608_20579.lean` | Public re-export of all paper modules |
