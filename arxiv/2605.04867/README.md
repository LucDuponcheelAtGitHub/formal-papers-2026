# Formalization of "First server's effect on the expected number of games in Tennis" (`arXiv:2605.04867`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Author**: Ali Mohammadi
- **Identifier**: `arXiv:2605.04867`
- **Compiled TeX Source**: `main_2.tex` (lines 1–698; CC BY 4.0 per `SOURCE_LICENSE.txt`; `arxiv_metadata.json` is absent in the staged source, so no explicit `vN` revision pin is present)
- **Umbrella Module**: [`Papers/arxiv-2605.04867.lean`](Papers/arxiv_2605_04867/)

## Formalization Notes

Source audited: `main_2.tex` (lines 1–698, compiled document strictly prior to `\end{document}`; `arxiv_metadata.json` is absent in the staged source directory).

Every theorem, proposition, lemma, and corollary in the compiled source holds mathematically under its stated assumptions. Two intermediate proof formulas in Section 2 contain algebraic transcription discrepancies relative to the symmetric polynomial `marginFactorL`; both discrepancies are proved false at valid point-level parameters and repaired directly in [`SetLevel.lean`](Papers/arxiv_2605_04867/SetLevel.lean).

### Proof-Formula Discrepancies in Proposition 2.2

In Proposition 2.2 (`main_2.tex`, lines 203–270), the expansion

$$H_A^{\mathrm{set}} - H_B^{\mathrm{set}} = -(\mathcal{G}_A + \mathcal{G}_B - 1)(1 - \mathcal{G}_A - \mathcal{G}_B + 2\mathcal{G}_A\mathcal{G}_B)\, L(\mathcal{G}_A, \mathcal{G}_B)$$

with

$$L(\mathcal{G}_A, \mathcal{G}_B) = -4\mathcal{G}_A + 5\mathcal{G}_A^2 - 4\mathcal{G}_A^3 - 4\mathcal{G}_B + 24\mathcal{G}_A\mathcal{G}_B - 50\mathcal{G}_A^2\mathcal{G}_B + 36\mathcal{G}_A^3\mathcal{G}_B + 5\mathcal{G}_B^2 - 50\mathcal{G}_A\mathcal{G}_B^2 + 122\mathcal{G}_A^2\mathcal{G}_B^2 - 84\mathcal{G}_A^3\mathcal{G}_B^2 - 4\mathcal{G}_B^3 + 36\mathcal{G}_A\mathcal{G}_B^3 - 84\mathcal{G}_A^2\mathcal{G}_B^3 + 56\mathcal{G}_A^3\mathcal{G}_B^3$$

(lines 234–240) is exact (`expectedSetMarginOfProbs_sub_eq_factor` in [`SetLevel.lean`](Papers/arxiv_2605_04867/SetLevel.lean)). However, the two subsequent rewritten forms of $L(\mathcal{G}_A, \mathcal{G}_B)$ in the proof do not agree with this polynomial:

#### 1. Symmetric $(s, p)$ expansion (`main_2.tex`, lines 245–248)

- **Printed formula (`paperMarginFactorSp`)**: Setting $s = \mathcal{G}_A + \mathcal{G}_B$ and $p = \mathcal{G}_A\mathcal{G}_B$, lines 245–248 print

  $$L = -4s - 38ps - 84p^2 s + 5s^2 + 36ps^2 - 4s^3 - 10p + 12ps,$$

  which replaces $+14p$ by $-10p + 12ps$ and omits $+50p^2 + 56p^3$.
- **Exact identity (`marginFactorL_eq_sp` in [`SetLevel.lean`](Papers/arxiv_2605_04867/SetLevel.lean))**:

  $$L = -4s + 5s^2 - 4s^3 + 14p - 38ps + 36ps^2 + 50p^2 - 84p^2 s + 56p^3.$$
- **Lean counterexample**: `exists_marginFactorL_ne_paper_sp` in [`SetLevel.lean`](Papers/arxiv_2605_04867/SetLevel.lean) witnesses the inequality

  $$\mathrm{marginFactorL}(\mathcal{G}_A, \mathcal{G}_B) \neq \mathrm{paperMarginFactorSp}(\mathcal{G}_A + \mathcal{G}_B, \mathcal{G}_A\mathcal{G}_B)$$

  at point-level parameters $(\mathcal{P}_A, \mathcal{P}_B) = (3/5, 3/5) \in (0, 1)^2$ satisfying $1 < \mathcal{P}_A + \mathcal{P}_B$ and $1 < \mathcal{G}_A + \mathcal{G}_B$ (where $\mathcal{G}_A = \mathcal{G}_B = 29889/40625$).

#### 2. Reparameterized $(u, q)$ expansion and sign argument (`main_2.tex`, lines 259–269)

- **Printed formula (`paperMarginFactorUq`)**: Setting $u = s - 1 = \mathcal{G}_A + \mathcal{G}_B - 1$ and $q = 1 - s + 2p = 1 - \mathcal{G}_A - \mathcal{G}_B + 2\mathcal{G}_A\mathcal{G}_B$, lines 259–261 print

  $$L = -(1 + u)(3 + q + 21q^2 + 4u + 24qu + 7u^2),$$

  and lines 263–269 deduce $L < 0$ from positivity of each term in $3 + q + 21q^2 + 4u + 24qu + 7u^2$.
- **Exact identity (`marginFactorL_eq_uq` in [`SetLevel.lean`](Papers/arxiv_2605_04867/SetLevel.lean))**:

  $$L = -3 + 6q - \frac{17}{2}q^2 + 7q^3 + \frac{3}{2}u^2(1 - 2q).$$
- **Lean counterexample**: `exists_marginFactorL_ne_paper_uq` in [`SetLevel.lean`](Papers/arxiv_2605_04867/SetLevel.lean) witnesses

  $$\mathrm{marginFactorL}(\mathcal{G}_A, \mathcal{G}_B) \neq \mathrm{paperMarginFactorUq}(u, q)$$

  at the same valid point-level witness $(\mathcal{P}_A, \mathcal{P}_B) = (3/5, 3/5) \in (0, 1)^2$ with $1 < \mathcal{G}_A + \mathcal{G}_B$.
- **Amended sign proof (`marginFactorL_neg` and `expectedSetMarginOfProbs_B_lt_A` in [`SetLevel.lean`](Papers/arxiv_2605_04867/SetLevel.lean))**: For all $\mathcal{G}_A, \mathcal{G}_B \in (0, 1)$ with $1 < \mathcal{G}_A + \mathcal{G}_B$, one has $0 < q < 1$, $u^2 < q^2$ (since $q - u = 2(1 - \mathcal{G}_A)(1 - \mathcal{G}_B) > 0$), and $u^2 \geq 2q - 1$ (since $u^2 - (2q - 1) = (\mathcal{G}_A - \mathcal{G}_B)^2 \geq 0$). Bounding $\frac{3}{2}u^2(1 - 2q)$ by replacing $u^2$ with $q^2$ when $1 - 2q \geq 0$ yields $L < -(1 - q)(3 - 3q + 4q^2) < 0$, and replacing $u^2$ with $2q - 1$ when $1 - 2q < 0$ yields $L \leq -\frac{1}{2}(1 - q)(9 - 15q + 14q^2) < 0$. Hence Proposition 2.2's conclusion $H_A^{\mathrm{set}} > H_B^{\mathrm{set}}$ holds strictly under all stated hypotheses.

## Source & Attribution

- **Title**: *First server's effect on the expected number of games in tennis*
- **Author(s)**: Ali Mohammadi
- **Copyright**: Copyright © 2026 Ali Mohammadi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.04867 (`arXiv:2605.04867v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions and theorems are proved in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms:

- **Formalized in full**:
  - **Section 1** (`Background`, lines 83–135): point-to-game Markov dynamic program, deuce nearest-neighbor random walk bridge via `TauCeti.Probability.integerWalk`, closed-form Newton–Keller game-win probability $\mathcal{G}_\sigma = G(\mathcal{P}_\sigma)$ (Equation (1)), strict monotonicity Lemma 1.1, Corollary 1.2 ($\mathcal{P}_A + \mathcal{P}_B > 1 \implies \mathcal{G}_A + \mathcal{G}_B > 1$), and Newton–Keller identities (Equations (2)–(3)).
  - **Appendix** (lines 622–656): alternating-serve 12-point tiebreak dynamic program and server-order invariance $\mathcal{T}_A^A = \mathcal{T}_A^B$, set-score polynomials $S_{60}$–$S_{75}$, equivalence with the 12-game set Markov chain dynamic program, induced `PMF SetScore` distribution, and set-win probability invariance.
  - **Section 2** (`Order of serve effect at set level`, lines 136–270): Proposition 2.1 ($T^\mathrm{set}_A < T^\mathrm{set}_B$ when $\mathcal{G}_A + \mathcal{G}_B > 1$ and $\mathcal{G}_A > \mathcal{G}_B$) and Proposition 2.2 ($H^\mathrm{set}_A > H^\mathrm{set}_B$ when $\mathcal{G}_A + \mathcal{G}_B > 1$), together with Equation (4), compiling point-level counterexamples to the two misprinted intermediate polynomial expressions for $L(\mathcal{G}_A, \mathcal{G}_B)$ in the Proposition 2.2 proof, and sharp repaired proofs (see `## Formalization Notes`).
  - **Section 3** (`Order of serve effect at match level`, lines 271–413): best-of-three sets Markov chain `PMF MatchOutcome` and joint `(S_1, \omega)` law conditioned via `ProbabilityTheory.cond`, additive Markov expectation decomposition, Claim 3.1, set-count invariance $\mathbb{E}(N \mid S_1 = A) = \mathbb{E}(N \mid S_1 = B)$, strict positivity $M_A - M_B > 0$, Proposition 3.2 ($T^\mathrm{match}_A < T^\mathrm{match}_B$), and Proposition 3.3 ($H^\mathrm{match}_A > H^\mathrm{match}_B$).
  - **Section 4 — Formalized mathematical parts**: Remark 4.1 (`M(\mathcal{P}_A, \mathcal{P}_B) = p^2(3 - 2p)`, Section 4.6 lines 611–620), the alternating service-game counts $\lceil n/2 \rceil$ and $\lfloor n/2 \rfloor$ and parity propagation rule across sets with first-server identifiability (Section 4.4 lines 509–516), exact set-level quantitative bounds `< 0.4` at $(\mathcal{P}_A, \mathcal{P}_B) = (0.7, 0.6)$ (Section 4.1), and a joint intended-domain non-vacuity witness at $(\mathcal{P}_A, \mathcal{P}_B, \pi_0) = (3/5, 11/20, 1/2)$.
- **Outside formalization scope (empirical / numerical plots and tables)**:
  - Parameter-grid heatmaps and probability-line exceedance sweeps over $0.50 \leq \mathcal{P}_B \leq \mathcal{P}_A \leq 0.70$ (Sections 4.1–4.2, Figures 1–3).
  - Empirical ATP/WTA Tour match dataset analysis (Sackmann data 2010–2024), residual heatmaps, conditional residual tables, and logistic regression fits (Sections 4.3–4.6, Figure 4, Tables 1–4), as well as the numerical perturbation heuristic in Remark 4.1.

## Module Architecture

| Source section | Module | Main formalized content |
|:--- |:--- |:--- |
| Section 1 (Equations (2)–(3)), Section 3, Section 4.4, Appendix | [`Defs.lean`](Papers/arxiv_2605_04867/Defs.lean) | `Server`, `Parity`, `SetScore`, `setScoreEquivFin`, `sum_setScore`, score accessors & swap identities |
| Section 1 (lines 83–135) | [`GameModel.lean`](Papers/arxiv_2605_04867/GameModel.lean) | Deuce walk bridge (`TauCeti.Probability.integerWalk`), `gamePointDP`, `gameWinProb` (Equation (1)), strict monotonicity (Lemma 1.1), Corollary 1.2 |
| Section 1 (Equations (2)–(3)), Section 4.4, Appendix | [`SetModel.lean`](Papers/arxiv_2605_04867/SetModel.lean) | `tiebreakWinProb` & invariance, `polyS60`–`polyS75`, `setReachDP`, `setScorePMFOfProbs`, `setWinProbOfProbs_A_eq_B`, `serveAt`, `card_serveAt_fst`/`snd` |
| Section 2 (Propositions 2.1, 2.2) | [`SetLevel.lean`](Papers/arxiv_2605_04867/SetLevel.lean) | `piSetOfProbs`, `expectedSetGames*` (`T_A < T_B`), `expectedSetMargin*` (`H_B < H_A`), Equation (4), Prop 2.2 intermediate polynomial formalization notes disproofs & repairs |
| Section 3 (Claim 3.1) | [`MatchTransition.lean`](Papers/arxiv_2605_04867/MatchTransition.lean) | `MatchOutcome`, `matchPMFOfProbs`, `matchJointPMFOfProbs`, `ProbabilityTheory.cond` bridges, `integral_matchPMFOfProbs_matchSum`, `alphaOfProbs`–`deltaOfProbs`, `transQOfProbs`, `transRhoOfProbs`, `expectedNumSets*`, `0 < M_A - M_B`, `matchWinProbOfProbs_eq` |
| Section 3 (Propositions 3.2, 3.3), Section 4.1/4.4/4.6 | [`MatchModel.lean`](Papers/arxiv_2605_04867/MatchModel.lean) | `expectedMatchGames*`, `expectedMatchMargin*`, `matchWinProb` (`p^2(3 - 2p)`), `MatchOutcome.serviceGamesOf` & first-server identifiability, `intendedDomain_nonvacuity_witness`, exact `(0.7, 0.6)` set-level bounds |

## Mathematical Conventions

- **Server-relative set score indexing**: Following Section 1 (line 92), $\mathcal{S}_{nm}^\sigma$ is indexed with $n$ = games won by the initial server $\sigma$ and $m$ = games won by the initial receiver $\sigma.\mathrm{other}$ (`firstGames` and `secondGames` on `SetScore`). This aligns consistently with Equations (2)–(3) and all set-level identities.
- **Tiebreak game count**: As noted in Section 4.4 (line 509), a tiebreak is counted as a single total game (`7-6` and `6-7` have `totalGames = 13`), determining odd parity (`nextServer` alternation) across consecutive sets.
