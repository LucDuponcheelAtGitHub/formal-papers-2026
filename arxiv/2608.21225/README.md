# Domination Game and Total Domination Game Played on Sierpiński Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Tanja Dravec, Daniel P. Johnston, and Sandi Klavžar**, *Domination game and total domination game played on Sierpiński graphs* (`arXiv:2608.21225`, 2026).

## Source & Attribution

- **Title**: *Domination game and total domination game played on Sierpiński graphs*
- **Author(s)**: Tanja Dravec, Daniel P. Johnston, Sandi Klavžar
- **Copyright**: Copyright © 2026 Tanja Dravec, Daniel P. Johnston, Sandi Klavžar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.21225 (`arXiv:2608.21225v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, recalled preliminary theorem, auxiliary construction, lemma, main theorem, and scale comparison in `main.tex` is formally proved with zero `sorry`s solely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms or megatheorems. All results are stated on the canonical generalized Sierpiński graph carrier `SimpleGraph.sierpinskiGraph` (`PaperLib.Combinatorics.SimpleGraph.SierpinskiGraph`) specialized to `(⊤ : SimpleGraph (Fin p)).sierpinskiGraph n`, and all paper-specific declarations live inside `namespace Papers.arxiv_2608_21225`.

Minor domain omissions in two recalled Section 4 statements (Eq. (4) and the deduced upper bound at `main.tex:735-741` at `n = 1` for even `p`, as well as the prose equality `γ_t(S_p^n) = p^{n-1}` at `main.tex:769` for odd `p`) are documented with formal counterexamples and repaired statements in [Formalization Notes](#formalization-notes).

## Module Map

### Paper Modules (`Papers/arxiv_2608_21225/`)

| Module | Contents |
| --- | --- |
| `Papers.arxiv_2608_21225` (`Papers/arxiv_2608_21225.lean`) | Top-level umbrella exporting all paper modules. |
| `Papers.arxiv_2608_21225.PendantGames` | Auxiliary graphs $\Gamma_p$, $\Gamma_p^-$ (`sierpinskiGamma`, `sierpinskiGammaMinus`), pre-dominated pendant sets $X_p$, $X_p^-$, and Lemma 3.1: exact values $2p - 2$ and Staller-pass upper bounds. |
| `Papers.arxiv_2608_21225.ExtremeGames` | Cluster-tracking Dominator-pass engine on $S_p^2$, Lemma 3.2 ($\ge 2p - 3$ for domination game + Dominator-pass), and Lemma 4.1 ($\ge 2p - 2$ for total domination game + Dominator-pass). |
| `Papers.arxiv_2608_21225.CutDecomposition` | Inter-$2$-block edge set $E_2$ (`sierpinskiInterTwoBlockEdges`), cut graph $G_{n,p}$ (`sierpinskiCutGraph`), isomorphism `sierpinskiCutGraphIsoSigma` decomposing $G_{n,p}$ into $p$ copies of $\Gamma_p^-$ and $p^{n-2} - p$ copies of $\Gamma_p$, and the $S_3^4$ edge count $|E_2| = 12$ (Figure 2). |
| `Papers.arxiv_2608_21225.MainBounds` | Classical $2\gamma - 1$ bound (Eq. (3)), traceability and $1/2$-bounds, Theorem 3.3, Theorem 4.2, Section 4 parity upper bounds, $n = 1$ boundary evaluations, errata counterexample witnesses, and rational scale comparisons. |

### Shared `PaperLib` Modules

| Module | Contents |
| --- | --- |
| `PaperLib.Combinatorics.SimpleGraph.DominationGame.Basic` | Partially dominated domination and total domination games ($\gamma_{\mathrm{g}}$, $\gamma_{\mathrm{g}}'$, $\gamma_{\mathrm{tg}}$, $\gamma_{\mathrm{tg}}'$), Staller-pass and Dominator-pass variants, Continuation Principle (Lemma 2.2), start-player $\pm 1$ bound (Theorem 2.3), $\gamma_{\mathrm{g}}(G) \le 2\gamma(G) - 1$ (Theorem 2.1), $\gamma_{\mathrm{tg}}(G) \le 2\gamma_{\mathrm{t}}(G) - 1$, Grundy sandwich bounds, and canonical open $1/2$-conjectures (`RallTraceableDominationGameConjecture`, `HalfMinDegreeDominationGameConjecture`). |
| `PaperLib.Combinatorics.SimpleGraph.DominationGame.Cutting` | Single-edge cutting (`cutEdge`), simultaneous multi-edge cutting (`pendantCutEdgeSet`), and the Dorbec–Henning–Klavžar–Košmrlj Cutting Lemma (Theorem 2.4). |
| `PaperLib.Combinatorics.SimpleGraph.DominationGame.UnionPartition` | Disjoint-union Staller-pass upper bounds (Union Lemma for `⊕g` and `sigmaGraph`) and boundary-separated partition Dominator-pass lower bounds (ordinary and total). |
| `PaperLib.Combinatorics.SimpleGraph.SierpinskiGraph.Complete` | Complete-base specialization `(⊤ : SimpleGraph (Fin p)).sierpinskiGraph n`: extreme vertices, prefix-suffix block decomposition, inter-block edges, exact vertex degrees, extreme-to-extreme Hamiltonian paths, and Hamiltonicity. |
| `PaperLib.Combinatorics.SimpleGraph.SierpinskiGraph.Domination` | Exact formulas for $\gamma(S_p^n)$ (Eq. (1)) and $\gamma_{\mathrm{t}}(S_p^n)$ (Eq. (4)). |
| `PaperLib.Combinatorics.SimpleGraph.SierpinskiGraph.GrundyDomination` | Exact formula for $\gamma_{\mathrm{gr}}(S_p^n)$ (Eq. (2)) and lower bound for $\gamma_{\mathrm{gr}}^{\mathrm{t}}(S_p^n)$ (Eq. (5)). |

## Paper-to-Lean Correspondence

| Source item (`main.tex`) | Formal declaration(s) |
| --- | --- |
| Eq. (1) (L82–85) | `SimpleGraph.dominationNumber_sierpinskiGraph_top` |
| Eq. (2) (L89–92) | `SimpleGraph.grundyDominationNumber_sierpinskiGraph_top` |
| Theorem 2.1 (L112–115) | `SimpleGraph.gameDominationNumber_le_two_mul_dominationNumber_sub_one` |
| Lemma 2.2 (L117–122) | `SimpleGraph.gameDominationNumberFrom_anti`, `SimpleGraph.stallerGameDominationNumberFrom_anti` |
| Theorem 2.3 (L126–129) | `SimpleGraph.abs_gameDominationNumber_sub_stallerGameDominationNumber_le_one` |
| Theorem 2.4 (L133–138) | `SimpleGraph.gameDominationNumberFrom_le_cutEdge`, `SimpleGraph.stallerGameDominationNumberFrom_le_cutEdge`, `SimpleGraph.gameDominationNumberFrom_le_pendantCutEdgeSet`, `SimpleGraph.stallerGameDominationNumberFrom_le_pendantCutEdgeSet` |
| Section 2 $\Gamma_p, X_p, \Gamma_p^-, X_p^-$ (L144–145, Fig. 1) | `Papers.arxiv_2608_21225.sierpinskiGamma`, `sierpinskiGammaPendants`, `sierpinskiGammaMinus`, `sierpinskiGammaMinusPendants` |
| Eq. (3) & $1/2$-bounds (L363–369) | `Papers.arxiv_2608_21225.gameDominationNumber_sierpinskiGraph_le_two_mul_div_sub_one`, `isTraceable_sierpinskiGraph`, `gameDominationNumber_sierpinskiGraph_le_half_card` |
| Lemma 3.1 (L373–381) | `Papers.arxiv_2608_21225.gameDominationNumberFrom_sierpinskiGamma`, `stallerGameDominationNumberFrom_sierpinskiGamma`, `gameDominationNumberFrom_sierpinskiGammaMinus`, `stallerGameDominationNumberFrom_sierpinskiGammaMinus`, `stallerPassGameDominationNumberFrom_sierpinskiGamma_le`, `stallerPassStallerGameDominationNumberFrom_sierpinskiGamma_le`, `stallerPassGameDominationNumberFrom_sierpinskiGammaMinus_le`, `stallerPassStallerGameDominationNumberFrom_sierpinskiGammaMinus_le` |
| Lemma 3.2 (L396–400) | `Papers.arxiv_2608_21225.gameDominationNumberFrom_sierpinskiExtremeSet`, `stallerGameDominationNumberFrom_sierpinskiExtremeSet`, `dominatorPassGameDominationNumberFrom_sierpinskiExtremeSet`, `dominatorPassStallerGameDominationNumberFrom_sierpinskiExtremeSet` |
| Figure 2 & $G_{n,p}$ (L413–691, L701–705) | `Papers.arxiv_2608_21225.sierpinskiInterTwoBlockEdges`, `sierpinskiCutGraph`, `sierpinskiCutGraphIsoSigma`, `ncard_sierpinskiInterTwoBlockEdges_three_four`, `gameDominationNumber_sierpinskiGraph_three_four_bounds` |
| Theorem 3.3 (L694–698) | `Papers.arxiv_2608_21225.gameDominationNumber_sierpinskiGraph_bounds`, `gameDominationNumber_sierpinskiGraph_ge`, `stallerGameDominationNumber_sierpinskiGraph_ge`, `gameDominationNumber_sierpinskiGraph_le`, `stallerGameDominationNumber_sierpinskiGraph_le`, `gameDominationNumber_sierpinskiGraph_rat_bounds` |
| Total Continuation Principle (L712) | `SimpleGraph.gameTotalDominationNumberFrom_anti`, `SimpleGraph.stallerGameTotalDominationNumberFrom_anti` |
| Eq. (4) (L718–725) | `SimpleGraph.totalDominationNumber_sierpinskiGraph_top` ($n \ge 2$); boundary witness `Papers.arxiv_2608_21225.totalDominationNumber_sierpinskiGraph_four_one_ne` |
| Eq. (5) (L727–731) | `SimpleGraph.totalGrundyDominationNumber_sierpinskiGraph_top_ge` |
| Deduced $\gamma_{\mathrm{tg}}(S_p^n)$ upper bound (L734–741) | `Papers.arxiv_2608_21225.gameTotalDominationNumber_sierpinskiGraph_le` ($n \ge 2$), `gameTotalDominationNumber_sierpinskiGraph_le_of_odd` ($n \ge 1$); boundary witness `not_gameTotalDominationNumber_sierpinskiGraph_four_one_le` |
| Lemma 4.1 (L745–749) | `Papers.arxiv_2608_21225.gameTotalDominationNumberFrom_sierpinskiExtremeSet`, `stallerGameTotalDominationNumberFrom_sierpinskiExtremeSet`, `dominatorPassGameTotalDominationNumberFrom_sierpinskiExtremeSet`, `dominatorPassStallerGameTotalDominationNumberFrom_sierpinskiExtremeSet` |
| Theorem 4.2 (L760–762) | `Papers.arxiv_2608_21225.gameTotalDominationNumber_sierpinskiGraph_bounds`, `gameTotalDominationNumber_sierpinskiGraph_ge`, `stallerGameTotalDominationNumber_sierpinskiGraph_ge` |
| Rational scale comparisons (L769–785) | `Papers.arxiv_2608_21225.two_sub_two_div_mul_pow_le_gameTotalDominationNumber_sierpinskiGraph`, `one_add_half_mul_pow_sub_half_le_totalGrundyDominationNumber_sierpinskiGraph`; odd-$p$ prose witness `totalDominationNumber_sierpinskiGraph_three_two_ne` |

## Formalization Notes

Source: Tanja Dravec, Daniel P. Johnston, and Sandi Klavžar, *Domination game and total domination game played on Sierpiński graphs* (`arXiv:2608.21225`, `main.tex`).

All main results of the paper (Lemma 3.1, Lemma 3.2, Theorem 3.3, Lemma 4.1, and Theorem 4.2) are mathematically sound as stated and are proved in full. The following minor domain omissions occur in recalled Section 4 statements and closing prose:

1. **Omitted $n \ge 2$ hypothesis for even $p$ in Eq. (4) (`main.tex:718-725`) and the deduced upper bound (`main.tex:735-741`)**
   - **Standing assumptions**: Section 2 (`main.tex:140`) defines $S_p^n$ for $p \ge 3$ and $n \ge 1$.
   - **Discrepancy**: Equation (4) (`main.tex:718-725`, citing Gravier–Kovše–Mollard–Moncel–Parreau) states $\gamma_{\mathrm{t}}(S_p^n) = p^{n-1}$ when $p$ is even and $p^{n-1} + 1$ when $p$ is odd, without restricting to $n \ge 2$; the deduced upper bound (`main.tex:735-741`) then states $\gamma_{\mathrm{tg}}(S_p^n) \le 2p^{n-1} - 1$ for even $p$. For $n = 1$ and every $p \ge 2$, $S_p^1 \cong K_p$, so $\gamma_{\mathrm{t}}(S_p^1) = \gamma_{\mathrm{tg}}(S_p^1) = 2$. At $(p, n) = (4, 1)$ (within $p \ge 3, n \ge 1$, with $p$ even), $\gamma_{\mathrm{t}}(S_4^1) = 2 \ne 4^{1-1} = 1$ and $\gamma_{\mathrm{tg}}(S_4^1) = 2 \not\le 2 \cdot 4^{1-1} - 1 = 1$.
   - **Formal counterexamples (standard Lean axioms)**:
     - `Papers.arxiv_2608_21225.totalDominationNumber_sierpinskiGraph_four_one_ne`
     - `Papers.arxiv_2608_21225.not_gameTotalDominationNumber_sierpinskiGraph_four_one_le`
   - **Sharp repair**: Add $n \ge 2$ for the even-$p$ formula and deduced upper bound (`SimpleGraph.totalDominationNumber_sierpinskiGraph_top`, `Papers.arxiv_2608_21225.gameTotalDominationNumber_sierpinskiGraph_le`, `gameTotalDominationNumber_sierpinskiGraph_le_of_even`), retain $n \ge 1$ for odd $p \ge 3$ (`gameTotalDominationNumber_sierpinskiGraph_le_of_odd`), and record the exact $n = 1$ values $\gamma_{\mathrm{t}}(S_p^1) = \gamma_{\mathrm{tg}}(S_p^1) = 2$ for $p \ge 2$ (`totalDominationNumber_sierpinskiGraph_one`, `gameTotalDominationNumber_sierpinskiGraph_one`).

2. **Even-$p$ specialization stated without parity guard in the Section 4 closing summary (`main.tex:769-776`)**
   - **Discrepancy**: In the closing scale comparison (`main.tex:769`), the text states *"The total domination number is equal to $p^{n-1}$"* (and displays the even-$p$ upper bound $2p^{n-1} - 1$ at `main.tex:770-776`), omitting the $+1$ term for odd $p$. For $(p, n) = (3, 2)$, $\gamma_{\mathrm{t}}(S_3^2) = 3^{2-1} + 1 = 4 \ne 3^{2-1}$.
   - **Formal counterexample (standard Lean axioms)**:
     - `Papers.arxiv_2608_21225.totalDominationNumber_sierpinskiGraph_three_two_ne`
   - **Sharp repair**: Retain the parity-aware formula $\gamma_{\mathrm{t}}(S_p^n) = p^{n-1}$ (even $p$) vs. $p^{n-1} + 1$ (odd $p$) for $n \ge 2$ (`SimpleGraph.totalDominationNumber_sierpinskiGraph_top`), and keep the uniform lower bound $(2 - 2/p)p^{n-1} \le \gamma_{\mathrm{tg}}(S_p^n)$ for all $p \ge 3, n \ge 2$ (`Papers.arxiv_2608_21225.two_sub_two_div_mul_pow_le_gameTotalDominationNumber_sierpinskiGraph`).
