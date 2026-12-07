# Improved Asymptotic Upper Bound on the $n$-Queens Completion Threshold

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hugo Møller Nielsen's preprint *Improved asymptotic upper bound on the $n$-queens completion threshold* (`arXiv:2606.24400v1`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms or megatheorems.

## Formalization Notes

The notes below record a minor statement discrepancy noticed while formalizing Hugo Møller Nielsen, *Improved asymptotic upper bound on the $n$-queens completion threshold* (`arXiv:2606.24400v1`, `qc_ub.tex`). It does not affect the main result.

### 1. Codomain bound $w(R_i), w(C_j) \le 1$ in `eq:wRi`–`eq:wCj` (`qc_ub.tex:3637–3662`)

- **Source text (`arXiv:2606.24400v1`, `qc_ub.tex:3637–3662`)**: States that for any constant $\alpha \in \mathbb{R}^+$ with $\frac{1}{\alpha} > t$, equations `(\ref{eq:wRi})`–`(\ref{eq:wDp})` define a weighting function $w : \mathcal{L}_n \to [0, 1]$.
- **Note**: On the outer endpoints $i = 1$ and $i = n$, equation `(\ref{eq:wRi})` evaluates to $\alpha \frac{1 - t}{4}$, which exceeds $1$ whenever $\alpha > \frac{4}{1 - t}$ (compatible with $\frac{1}{\alpha} > t$ whenever $t < \frac{1}{5}$).
- **Lean witness**: `Papers.arxiv_2606_24400.not_nielsenWeight_le_one_witness` (`Papers/arxiv_2606_24400/Weighting.lean`) verifies on genuine carriers satisfying all standing Section 3.1 assumptions ($n = 31$ odd, $m = 1 \le n$, $m \equiv 1 \pmod 6$, $t = \frac{1}{31}$, and $\alpha = 10 > 0$ with $\frac{1}{\alpha} = \frac{1}{10} > \frac{1}{31} = t$) that `nielsenWeight 31 1 10 (.row 1 _) = 75 / 31 > 1`.
- **Resolution**: `nielsenWeight_nonneg` proves $0 \le w(L)$ for all $\alpha > 0$, and `nielsenWeight_mem_Icc` adds the explicit peak condition $\alpha \frac{1 - m / n}{4} \le 1$, which holds at the paper's target parameter $\alpha = 3.29$ for every $0 \le t \le 1$ (since $3.29 / 4 = 0.8225 \le 1$).

## Source & Attribution

- **Title**: *Improved asymptotic upper bound on the $n$-queens completion threshold*
- **Author(s)**: Hugo Møller Nielsen
- **Copyright**: Copyright © 2026 Hugo Møller Nielsen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.24400 (`arXiv:2606.24400v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Canonical Carriers

All definitions and theorems are stated on the shared chessboard and $n$-queens completion carriers in `PaperLib.Combinatorics.Chessboard` (`Basic`, `QueenLines`, `QueensCompletion`, and `LineWeighting`):

- `Combinatorics.Chessboard.squareBoard n`: the $n \times n$ grid $\{1, \ldots, n\}^2 \subseteq \mathbb{Z} \times \mathbb{Z}$ carrying `queenGraph (squareBoard n)`.
- `Combinatorics.Chessboard.IsPartialNQueens`, `IsNQueensConfig`, `IsCompletableNQueens`, `unattackedSquares`, and `completionThreshold`: partial and full $n$-queens configurations, completability, unattacked squares, and the $n$-queens completion threshold $qc(n)$.
- `Combinatorics.Chessboard.QueenLine`, `lineWeightSum`, `CoversSquare`, and `CoversSet`: the $6n - 2$ tagged chessboard lines ($\mathcal{R}_n \sqcup \mathcal{C}_n \sqcup \mathcal{D}_n^- \sqcup \mathcal{D}_n^+$), total line weight, and fractional covering predicates.

Every compiled mathematical result in `qc_ub.tex` is formalized under standard Lean axioms inside `namespace Papers.arxiv_2606_24400`:

| Paper Item | Lean Declaration(s) | Module |
|:--- |:--- |:--- |
| Proposition 1 | `proposition_weighting_method`, `weighting_method_threshold_lt` | `PartialConfig.lean` |
| Centered partial configuration $Q'$ | `nielsenPartialConfig`, `isPartialNQueens_nielsenPartialConfig`, `ncard_nielsenPartialConfig` | `PartialConfig.lean` |
| Figure 1 ($n = 31$, $m = 7$) | `nielsenPartialConfig_31_7_eq`, `isPartialNQueens_nielsenPartialConfig_31_7`, `ncard_nielsenPartialConfig_31_7` | `PartialConfig.lean` |
| Threatened antidiagonal set $A$ | `nielsenAntidiagSet`, `mem_nielsenAntidiagSet_iff_exists_queen`, `ncard_nielsenAntidiagSet` | `PartialConfig.lean` |
| Explicit line weighting $w$ (`\label{eq:wRi}`–`\label{eq:wDp}`) | `rowWeightFn`, `diagWeightFn`, `antidiagHatFn`, `nielsenWeight`, `nielsenWeight_mem_Icc` | `Weighting.lean` |
| Section 3.2 covering proof | `covering_case_i`–`covering_case_iv`, `coversSet_nielsenWeight` | `Weighting.lean` |
| Section 3.3 integrals & $f(t \mid \alpha)$ | `integral_row_piece`, `integral_diag_piece`, `integral_antidiag_hat_piece`, `integral_antidiag_A_shift_add`, `nielsenWeightFn`, `nielsenWeightFn_eval_target` | `RiemannApprox.lean` |
| Section 3.3 total weight bound | `sum_rowWeight_le`, `sum_colWeight_le`, `sum_diagWeight_le`, `sum_antidiagWeight_le`, `lineWeightSum_nielsenWeight_le` | `Asymptotics.lean` |
| Odd-to-even $(n + 1) \times (n + 1)$ embedding | `evenBoardConfig`, `evenBoardWeight`, `coversSet_evenBoardWeight`, `lineWeightSum_evenBoardWeight` | `UpperBound.lean` |
| Theorem 2 | `improved_upperbound_qc` | `UpperBound.lean` |

In `Weighting.lean`, `diagWeightFn` assigns $0$ uniformly for $d \ge 1 / \alpha$ (including the corner diagonal $d = 1$) and `antidiagHatFn` uses the continuous closed form $\max(0, 1 - \alpha |u - 1|)$ from Section 3.3; in `UpperBound.lean`, `targetQueensCount n` selects $m \equiv 1 \pmod 6$ inside $(0.216 n - 6, 0.216 n)$ so that $m < 0.216 n < 0.216 (n + 1)$ certifies $qc(N) < 0.216 N$ directly for both odd $N = n$ and even $N = n + 1$. See `## Formalization Notes` for the codomain upper-bound condition $\alpha (1 - m / n) / 4 \le 1$ on $w : \mathcal{L}_n \to [0, 1]$ and its counterexample `not_nielsenWeight_le_one_witness`.
