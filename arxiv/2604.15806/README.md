# On the Turán Number of Double Stars (`arXiv:2604.15806`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ping Hu and Ting Lan, *On the Turán number of double stars*
(`arXiv:2604.15806`, `main0417.tex`).

## Formalization Notes

All references below are to the compiled preprint
`main0417.tex` (`arXiv:2604.15806`, dated `2026-04-17`).

1. **Nonempty-part hypothesis in Lemma 2.2 (`\label{lem:n1n2}`, `main0417.tex:219–224`)**:
   The statement writes "Let $n, n_1, n_2 \in \mathbb{N}$ with $n_1, n_2 < n - 1$. Then
   $\binom{n_1}{2} + \binom{n_2}{2} < \min\{\binom{n_1+n_2}{2}, \binom{n-1}{2} +
   \binom{n_1+n_2-n+1}{2}\}$" without requiring $n_1, n_2 \ge 1$. When $n_1 = 0$ (for instance
   $n = 5, n_1 = 0, n_2 = 2$), $\binom{n_1}{2} + \binom{n_2}{2} = \binom{n_1+n_2}{2} = 1$,
   violating the strict inequality. A counterexample on $(n, n_1, n_2) = (5, 0, 2)$ is verified in
   `Defs.lean` (`lem_n1n2_counterexample_zero`), and the lemma is formalized under the nonempty
   hypothesis $1 \le n_1, n_2$ as `lem_n1n2_sum`, `lem_n1n2_split`, and the full two-branch
   conjunction `lem_n1n2` (note that in $\mathbb{N}$, the case $n_1 + n_2 < n - 1$ holds
   automatically from superadditivity and binomial monotonicity).

2. **Minimum order $n \ge b + 1$ in Lemma 2.3 part (i) (`\label{lem:maxdegree}`,
   `main0417.tex:228–233`)**:
   The statement gives $b \le \Delta(G) \le a + b$ for any $G \in \mathrm{Ex}(n, S_{a,b})$ where
   $n = p(a+b+1) + q$ ($p, q \in \mathbb{N}$, $0 \le q \le a+b$), without excluding $p = 0$ and
   $q \le b$. When $n \le b$ (so $n \le a + b + 1$), the complete graph $K_n$ is $S_{a,b}$-free and
   extremal with $\Delta(K_n) = n - 1 < b$ (the lower bound `\label{eq:lowerbound}`
   $\mathrm{ex}(n, K_{1,b+1}) = \lfloor bn / 2 \rfloor$ invokes Lemma `\label{lem:K1b}`, which
   itself assumes $n \ge b + 1$). A counterexample on $K_3$ for $S_{1,3}$ ($b = 3, n = 3$) is
   formalized in `Defs.lean` (`lem_maxdegree_lower_counterexample`), and `lem_maxdegree_lower` /
   `lem_maxdegree` explicitly carry `b + 1 ≤ Fintype.card V`.

3. **Nonzero-arm condition $a \ge 1$ in Lemma 2.3 part (ii) and Theorem 5.1
   (`\label{lem:maxdegree}`, `main0417.tex:228–234`; `\label{thm:general}`,
   `main0417.tex:1050–1070`)**:
   Lemma `\label{lem:maxdegree}` part (ii) states that if $a < b$ and $d_G(u) = a + b$ in
   $G \in \mathrm{Ex}(n, S_{a,b})$, then the connected component $H$ containing $u$ equals
   $K_{a+b+1}$. When $a = 0$, $S_{0,b} \cong K_{1,b+1}$, so $S_{0,b}$-freeness only requires
   $\Delta(G) \le b$: for $a = 0, b = 2, n = 4$ ($p = 1, q = 1$), the $4$-cycle $C_4$ is connected
   and extremal $S_{0,2}$-free with every vertex of degree $a + b = 2$, yet $C_4 \not\cong K_3$
   (and $\mathrm{ex}(4, S_{0,2}) = 4 > \binom{3}{2} + \binom{1}{2} = 3$). Consequently,
   Theorem `\label{thm:general}` (whose proof applies Lemma `\label{lem:maxdegree}` part (ii) at
   lines 1058–1060) also requires $a \ge 1$. Counterexamples on $C_4$ are formalized in
   `lem_maxdegree_part_ii_counterexample_a_zero` (`Defs.lean`) and
   `thm_general_counterexample_a_zero` (`ConcludingRemarks.lean`), while `lem_maxdegree_component`,
   `maxDegree_le_of_connected_of_isExtremal_doubleStar`, `thm_general_extremalNumber`,
   `thm_general_unique`, and `thm_general` incorporate `1 ≤ a`.

## Source & Attribution

- **Title**: *On the Turán number of double stars*
- **Author(s)**: Ping Hu, Ting Lan
- **Copyright**: Copyright © 2026 Ping Hu, Ting Lan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.15806 (`arXiv:2604.15806v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers/arxiv_2604_15806/` live inside `namespace Papers.arxiv_2604_15806`
and build on canonical `SimpleGraph`, `SimpleGraph.extremalNumber`, `SimpleGraph.doubleStar`,
`SimpleGraph.hararyGraph`, `SimpleGraph.IsNearlyRegular`, `SimpleGraph.cliqueUnion`, and
`SimpleGraph.generalizedExtremalNumber` carriers.

- **External generalized Turán theorem (`thm_generalized`)**: Theorem 1.1 (`thm_generalized`,
  determining $\mathrm{ex}(n, K_k, S_{a,b})$ for $k \ge 3$) cites Gerbner (2023, Theorem 1.4)
  and is instantiated from the registered `PaperLib` external theorem
  `SimpleGraph.gerbner_generalizedExtremalNumber_clique_doubleStar` in
  `PaperLib/Combinatorics/ExtremalGraphTheory/DoubleStarTuran.lean`.

## Module Map

- `Papers/arxiv_2604_15806.lean` — Root module importing the paper library.
- `Papers/arxiv_2604_15806/Defs.lean` — Subset degrees, cross-edge partitions, near-regular
  parity characterization, candidate extremal families $p K_m \cup K_q$ (`cliquePlusClique`) and
  $p K_m \cup \hat{G}$ (`cliquePlusHarary`), and Section 2 lemmas (`lem:K1b`, `lem:n1n2`,
  `lem:maxdegree`) with boundary counterexamples.
- `Papers/arxiv_2604_15806/SmallDoubleStars.lean` — Theorem 1.1 (`thm_generalized`),
  Theorem 1.2 (`thm_a_eq_one`), Theorem 1.3 (`thm_a_eq_two`), and Remark 5.2(i)
  (`rem_connected_a_one_or_two`).
- `Papers/arxiv_2604_15806/ConnectedDegreeBounds.lean` — Section 3 neighborhood analysis around a
  maximum-degree vertex: Claim 3.1 (`clm_dvi`), $\Delta(G) \le b + 1$ when $n < 2(b + 4)$, exterior
  degree bounds, and Claim 3.2 (`clm_nneq`).
- `Papers/arxiv_2604_15806/SpecialConstructions.lean` — Explicit connected $S_{3,b}$-free graphs
  `graphH2` (`fig:H2`, order $2b + 1$) and `graphH3` (`fig:H3`, order $2b + 2$), their Harary and
  clique induced subgraphs, degree distributions, and Turán lower bounds.
- `Papers/arxiv_2604_15806/MainTheorem.lean` — Claims 3.3–3.5, Lemma 1.4 (`lem_connected`),
  Claims 4.1–4.2, Theorem 1.5 (`thm_main`), Remark 5.2(ii) (`rem_connected_a_three`), and
  concrete extremal witnesses for all three connected branches.
- `Papers/arxiv_2604_15806/ConcludingRemarks.lean` — Section 5 Theorem 5.1 (`thm_general`, with
  $a = 0$ counterexample `thm_general_counterexample_a_zero`) and the general connected $S_{a,b}$-free
  construction `generalGraphH` (`fig:H general`) exceeding both near $b$-regular graphs and
  $K_{a+b+1} \cup K_q$ for $b \ge 2a^3$ and $b - 2a + 3 \le q \le b - a + 1$.
- `PaperLib/Combinatorics/ExtremalGraphTheory/DoubleStarTuran.lean` — Reusable library module
  providing `SimpleGraph.gerbner_generalizedExtremalNumber_clique_doubleStar`, division-remainder
  corollaries, lower bounds, unconditional regimes, and $k = 2$ sharpness counterexample.
- `## Formalization Notes` — Statement discrepancies and boundary counterexamples for the
  source preprint.
