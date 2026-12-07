# Near-Optimal Replacement Path Coverings

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Near-Optimal Replacement Path Coverings*
- **Author(s)**: Davide Bilò, Keerti Choudhary, Sarel Cohen, Martin Schirneck
- **Copyright**: Copyright © 2026 Davide Bilò, Keerti Choudhary, Sarel Cohen, Martin Schirneck (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.07124 (`arXiv:2608.07124v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all definitions, lemmas, and theorems of *Near-Optimal Replacement Path Coverings* (`arXiv:2608.07124`) in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external megatheorems.

For positive integers $L$ and $f$ and a weighted graph $G = (V, E)$, an $(L, f)$-*replacement path covering* (RPC) is a finite family $\mathcal{G}$ of spanning subgraphs of $G$ such that for every set $F \subseteq E$ of at most $f$ failing edges, there is a subfamily $\mathcal{G}_F \subseteq \mathcal{G}$ whose subgraphs avoid $F$ and cover at least one shortest $s$-$t$ path of at most $L$ edges in $G - F$ for every vertex pair $(s, t)$ admitting such a path. The paper establishes near-tight upper and lower bounds on the covering value $|\mathcal{G}|$:

- **Upper bound (Theorem 2):** Independently deleting each edge with optimal probability $p = f / (f + L)$ and sampling $k = \lceil (c + 2f + 3) \ln(n) \cdot \frac{(L + f)^{L + f}}{f^f L^L} \rceil$ spanning subgraphs yields an $(L, f)$-RPC with probability at least $1 - n^{-c}$ (for any $c > 0$ and $n \ge 2$), with covering value at most $(c + 6) f \ln(n) \cdot \frac{(L + f)^{L + f}}{f^f L^L}$. Formalized for both weighted directed graphs and undirected weighted simple graphs.
- **Lower bound (Theorem 3):** For $L \ge 2$ and $f \le C \cdot L$ ($C > 0$), an explicit $(L + 1)$-layer weighted directed graph with nonnegative edge weights forces every $(L, f)$-RPC to have covering value at least $\binom{L + f - 1}{f} \ge \frac{\sqrt{2\pi}}{e^2 \sqrt{1 + C}} \cdot \frac{1}{\sqrt{f}} \cdot \frac{(L + f)^{L + f}}{L^L f^f}$.
- **Comparison with prior lower bounds (Subsection 3.2):** For all positive integers $f, L$, $\frac{(L + f)^{L + f}}{L^L f^f} \ge e^f \cdot (L / f)^f$, yielding an exponential-in-$f$ gain over prior lower bounds for $f = O(L)$.

## Main Results

| Source item (`main.tex`) | Lean declaration(s) | Summary |
| :--- | :--- | :--- |
| Definition 1 (`\label{def:RPC}`, L226–240) | `Papers.arxiv_2608_07124.IsRPC`, `Papers.arxiv_2608_07124.IsSimpleRPC` | $(L, f)$-replacement path covering for weighted directed and undirected graphs |
| Theorem 2 (`\label{thm:upper}`, L312–318, L420–443) | `Papers.arxiv_2608_07124.upper_bound`, `Papers.arxiv_2608_07124.upper_bound_undirected`, `Papers.arxiv_2608_07124.exists_rpc_upper_bound`, `Papers.arxiv_2608_07124.optimalRemovalProb_maximizes` | Randomized algorithm achieving covering value $\le (c + 6) f \ln(n) \frac{(L+f)^{L+f}}{f^f L^L}$ with probability $\ge 1 - n^{-c}$ |
| Theorem 3 (`\label{thm:lower}`, L327–332) | `Papers.arxiv_2608_07124.lower_bound`, `Papers.arxiv_2608_07124.lower_bound_explicit` | Weighted layered directed graph forcing covering value $\Omega\!\left(\frac{1}{\sqrt{f}} \frac{(L+f)^{L+f}}{L^L f^f}\right)$ for $L \ge 2$, $f = O(L)$ |
| Lemma 4 (`\label{lemma:weight-order}`, L496–525) | `Papers.arxiv_2608_07124.weight_strictMono_lex`, `Papers.arxiv_2608_07124.levelSeqWeight_add_one_le_of_lexLt` | Path weight strictly increases in lexicographic order of non-decreasing level sequences |
| Lemma 5 (`\label{lemma:unique}`, L546–568) | `Papers.arxiv_2608_07124.unique_shortest_path_in_deleteEdges` | Each $s$-$t$ path $P$ is the unique shortest $s$-$t$ path in $G - F_P$ |
| Lemma 6 (`\label{lemma:count}`, L570–607) | `Papers.arxiv_2608_07124.rpc_distinct_paths_distinct_subgraphs`, `Papers.arxiv_2608_07124.card_stPaths`, `Papers.arxiv_2608_07124.rpc_card_ge_choose` | Distinct $s$-$t$ paths require distinct covering subgraphs, giving $|\mathcal{G}| \ge |\mathcal{P}| = \binom{L+f-1}{f}$ |
| Lemma 7 (`\label{lemma:lower_directed}`, L611–633) | `Papers.arxiv_2608_07124.choose_add_sub_one_lower_bound`, `Papers.arxiv_2608_07124.choose_add_sub_one_ge_explicit` | Stirling lower bound $\binom{L+f-1}{f} = \Omega\!\left(\frac{1}{\sqrt{f}} \frac{(L+f)^{L+f}}{f^f L^L}\right)$ for $f = O(L)$ |
| Subsection 3.2 Lemma (L645–665) | `Papers.arxiv_2608_07124.lower_bound_comparison`, `Papers.arxiv_2608_07124.lower_bound_exp_form`, `Papers.arxiv_2608_07124.lower_bound_gain_ratio` | Comparison $\frac{(L+f)^{L+f}}{L^L f^f} \ge e^f (L/f)^f$ and gain over prior bounds |

## Module Structure

- `Papers/arxiv_2608_07124.lean` — Root entry point re-exporting all submodules.
- `Papers/arxiv_2608_07124/Defs.lean` — Weighted directed and undirected graphs (`WeightedDigraph`, `WeightedSimpleGraph`), directed paths (`DigraphPath`), loop erasure under nonnegative weights, shortest paths, distance preservation, and Definition 1 (`IsRPC`, `IsSimpleRPC`).
- `Papers/arxiv_2608_07124/UpperBound.lean` — Optimality of $p = f / (f + L)$, independent product Bernoulli sampling (`Cslib.Probability.PMF.pi` and `Cslib.Probability.PMF.iid`), union-bound analysis, and Theorem 2 for directed and undirected weighted graphs.
- `Papers/arxiv_2608_07124/LowerBound.lean` — Layered graph construction on `Cslib.LayeredDigraph`, bijection between $s$-$t$ paths and monotone level sequences `Fin (L - 1) →o Fin (f + 1)`, stars-and-bars enumeration, failure sets $F_P$, and Lemmas 4–6.
- `Papers/arxiv_2608_07124/Asymptotics.lean` — Non-asymptotic two-sided Stirling bounds via `Mathlib.Analysis.SpecialFunctions.Stirling`, Lemma 7, Theorem 3, Subsection 3.2 comparison results, and concrete non-vacuity witnesses (`L = 4, f = 2` Figure 1 instance and `L = 2, f = 1` upper-bound instance).
