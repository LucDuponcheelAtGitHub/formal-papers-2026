# Average Steps Until Absorption on Random Walks on Sea Dragon Trees (`arXiv:2604.23379v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Lillian Ates, Zachary Chapman, John Estes, and Tyler Jackson,
*Average Steps Until Absorption on Random Walks on Sea Dragon Trees* (`arXiv:2604.23379v1`,
submitted 2026-04-25, updated 2026-04-28; compiled LaTeX source in `main.tex`). All
declarations reside inside `namespace Papers.arxiv_2604_23379` and depend only on standard Lean
axioms.

## Formalization Notes

All source citations below refer to the compiled LaTeX source reachable from `main.tex` before
`\end{document}` (`arXiv:2604.23379v1`, submitted 2026-04-25, updated 2026-04-28). Uncompiled
commented files were excluded.

### 1. Limit of Transient Transition Matrix Powers vs. Neumann Series

- **Source location**: `chapters/introduction.tex:25` (`arXiv:2604.23379v1`).
- **Note**: The text states that for the transient sub-matrix $Q$ of an absorbing Markov
  chain, "we seek to find $\lim_{k \rightarrow \infty} Q^k$. It can be shown this limit converges
  to $N = (I - Q)^{-1}$." In fact, for a random walk on any finite connected graph with an
  absorbing vertex $u$, $\lim_{k \to \infty} Q^k = 0$
  (`Papers.arxiv_2604_23379.tendsto_transientMatrix_pow_zero`), whereas the geometric series of
  powers (Neumann series) $\sum_{k=0}^\infty Q^k$ converges to the fundamental matrix
  $N = (I - Q)^{-1}$
  (`Papers.arxiv_2604_23379.hasSum_transientMatrix_pow_eq_fundamentalMatrix`,
  `Papers.arxiv_2604_23379.tsum_transientMatrix_pow_eq_fundamentalMatrix`).
- **Counterexample (`Papers/arxiv_2604_23379/ErrataCounterexamples.lean`)**:
  `Papers.arxiv_2604_23379.pathGraph2_not_tendsto_fundamentalMatrix` evaluates `pathGraph 2`
  with absorbing vertex `1`: here $Q = [0]$, so $Q^k \to 0$ as $k \to \infty$, while
  $N = (I - Q)^{-1} = [1] \ne 0$.

### 2. Introductory Example Matrices and Tabulated ASUA Values

- **Source location**: `chapters/introduction.tex:29–97`, Figures 2–4 (`images/introexample.jpg`,
  `arXiv:2604.23379v1`).
- **Note**: In Figure 3 (`chapters/introduction.tex:40–72`), row $v_3$ (0-indexed row `2`) of the
  printed matrix $A$ is $[1, 1, 0, 0, 1]$, placing a `1` in column $v_2$ (`1`) and a `0` in
  column $v_4$ (`3`), whereas row $v_2$ has `0` in column $v_3$. Thus $A$ is not symmetric
  (`Aᵀ ≠ A`), while the printed matrix $T$ has row $v_3$ equal to $[1/3, 0, 0, 1/3, 1/3]$, so
  $D \cdot A \neq T$ at entry $(v_3, v_2)$. Consequently, Figure 4
  (`chapters/introduction.tex:75–97`) tabulates $N = (I - Q_{D \cdot A})^{-1}$ and
  $[t] = [13, 14, 10, 13]^{\mathsf{T}}$ (sum `50`), matching $Q_{D \cdot A}$ from the printed
  asymmetric $A$ rather than the undirected $5$-vertex graph in Figure 2
  (`chapters/introduction.tex:31–37`, `images/introexample.jpg`) with transition matrix $T$
  (edges $\{v_1, v_2\}, \{v_1, v_3\}, \{v_2, v_4\}, \{v_3, v_4\}, \{v_3, v_5\}$ absorbed at $v_5$).
- **Amended values and verification (`Papers/arxiv_2604_23379/ErrataCounterexamples.lean`)**:
  - `Papers.arxiv_2604_23379.introExampleGraph` realizes the undirected $5$-vertex graph whose
    absorbing transition matrix matches `figC4TMatrix` identically
    (`Papers.arxiv_2604_23379.absorbingTransitionMatrix_introExampleGraph`).
  - `Papers.arxiv_2604_23379.figC4AMatrix_not_symmetric` proves $A^{\mathsf{T}} \ne A$,
    `Papers.arxiv_2604_23379.figC4D_mul_figC4A_ne_figC4T` proves $D \cdot A \ne T$,
    `Papers.arxiv_2604_23379.figC4_I_sub_QDA_mul_N` and
    `Papers.arxiv_2604_23379.figC4_N_mul_I_sub_QDA` verify that `figC4NMatrix` is the exact
    inverse of $I - Q_{D \cdot A}$, and
    `Papers.arxiv_2604_23379.figC4_I_sub_QT_mul_N_ne_one` verifies $(I - Q_T) \cdot N \ne I$.
  - `Papers.arxiv_2604_23379.asua_introExampleGraph` and
    `Papers.arxiv_2604_23379.totalASUA_introExampleGraph` prove that the true ASUAs of
    `introExampleGraph` absorbed at $v_5$ are $[12, 13, 9, 12, 0]$ (total ASUA `46`), and
    `Papers.arxiv_2604_23379.asua_introExampleGraph_ne_figC4` shows each transient vertex value
    and the total ASUA disagree with Figure 4.

### 3. Left-of-Hub Formula in the SD2 and SD3 Theorems (Theorems 5.1 and 5.2)

- **Source location**: `chapters/sd4_sd2sd3.tex:6–30`, Theorems 5.1 and 5.2 (`arXiv:2604.23379v1`).
- **Note**: For $1 \le i \le k - 1$ (in 1-indexed spine coordinates), Theorems 5.1 and 5.2 both print
  $$n^2 - k^2 + 2(d - 1)(n - k) + (k + 1)^2 - (i - 1)^2$$
  (with $d = b$ in Theorem 5.1 and $d = c$ in Theorem 5.2), using $+(k + 1)^2$ instead of
  $+(k - 1)^2$. Comparing against Theorem 5.3 (`chapters/sd4_sd2sd3.tex:36–47`, formula at
  `:43`), which states the correct $+(k - 1)^2 - (i - 1)^2$ term, the printed SD2/SD3 formula
  exceeds the true ASUA by exactly $4k$.
- **Counterexamples and amended theorems (`ErrataCounterexamples.lean`, `SeaDragonASUA.lean`)**:
  - `Papers.arxiv_2604_23379.printedSD23Formula_sub_repairedSD23Formula` proves the identity
    `printedSD23Formula n k d i - repairedSD23Formula n k d i = 4 * k`.
  - `Papers.arxiv_2604_23379.sd2Counterexample_spec` (on $T(3, (2, 2)) = \mathrm{sd2Graph}\;3\;1\;2$)
    and `Papers.arxiv_2604_23379.sd3Counterexample_spec` (on
    $T(3, 2^{(2)}) = \mathrm{sd3Graph}\;3\;1\;2$) prove that both graphs are genuine trees and
    sea dragons with true ASUA `8` at $v_1$ absorbed at $v_3$, whereas
    `printedSD23Formula 3 2 2 1 = 16`.
  - The amended theorems `Papers.arxiv_2604_23379.asua_sd2Graph_spine_lt` and
    `Papers.arxiv_2604_23379.asua_sd3Graph_spine_lt` prove the true left-of-hub formula (in
    0-indexed spine coordinates `i, k : Fin n`, where $+(k - 1)^2 - (i - 1)^2$ becomes
    `+(k : ℝ)^2 - (i : ℝ)^2`).

### 4. Existential Spine Path in the Definition of Sea Dragons

- **Source location**: `chapters/abstract.tex:1` and `chapters/trees.tex:3` (`arXiv:2604.23379v1`).
- **Note**: Both statements describe a sea dragon as a tree with a "unique path $P$" containing
  every vertex of degree at least `3`. Literally, uniqueness of $P$ fails in any tree with
  pendant leaves or with at most one vertex of degree at least `3`, since any spine path
  containing all vertices of degree at least `3` can be extended into adjacent leaves or
  shortened. Accordingly, `Papers.arxiv_2604_23379.IsSeaDragon` (`SeaDragons.lean`) formalizes
  the intended class via `∃ (s t : V) (P : G.Path s t), IsSeaDragonSpine G P` (existence of a
  spine path containing every vertex of degree at least `3`), verified on
  `Papers.arxiv_2604_23379.isSeaDragon_pathGraph`,
  `Papers.arxiv_2604_23379.not_isSeaDragon_yBranchTree`, and
  `Papers.arxiv_2604_23379.isSeaDragon_sd1Graph` / `isSeaDragon_sd2Graph` /
  `isSeaDragon_sd3Graph` / `isSeaDragon_sd4Graph`.

### 5. Conventions, Minor Source Typos, and Proof-Display Slips

- **Routine non-degeneracy hypotheses**: Standard standing assumptions on absorbing random walks
  (connectedness, `0 < n` so the spine is nonempty, and non-absorbing start vertices $v \ne u$
  in Theorem 2.1 at `chapters/general_results.tex:11–14`, Corollary 2.2 at
  `chapters/general_results.tex:24–27`, and Corollary 2.3 at `chapters/general_results.tex:31–34`)
  are made explicit in the theorem signatures.
- **Definition and convention clarifications**:
  - In Definitions 4.2 and 4.3 (`chapters/trees.tex:13–25`), the vertex-set displays print
    $u_{k_1}, \ldots, u_{k_b}$ and $u_{k_1}, \ldots, u_{k_a}$, respectively, while the prose and
    Figures 6–7 (`tikz/sd2_tikz.tex`, `tikz/sd3_tikz.tex`) label the branch vertices
    $u_1, \ldots, u_b$ and $u_1, \ldots, u_c$; `sd2Graph` and `sd3Graph` follow the intended
    labeling.
  - Theorem 4.4 (`theorems/thm_sd1_revise.tex:1–12`) implicitly orders the attachment indices
    $k_1 \le \dots \le k_a$ for its section intervals; `asua_sd1Graph_spine` proves the unified
    formula for arbitrary `k : Fin a → Fin n`, and `asua_sd1Graph_spine_section` proves the
    section formula under `Monotone k`.
  - Section 5 (`chapters/sd4_sd2sd3.tex:34`) identifies an SD4 tree $T(n, k, (c_1, \ldots, c_r))$
    with SD2 when $r = d = \sum_{i=1}^r c_i$, which implicitly requires positive stem lengths
    $c_i \ge 1$ (so each $c_i = 1$); this is stated explicitly in `sd4GraphIsoSd2Graph`.
- **Intermediate proof-display typos**: Minor typographical slips inside proof blocks that do not
  affect the stated theorems—for instance, sign/index slips in intermediate display lines of
  `theorems/thm_sd1_revise.tex` and `t(v_{n-1}) = \frac{1}{2} t(v_{n-1})`, $n \ne k$ in the
  proof setup of `chapters/sd4_sd2sd3.tex:63–64`—are bypassed by the direct inductive and
  Poisson-equation proofs in `GeneralEquations.lean` and `SeaDragonASUA.lean`.

## Source & Attribution

- **Title**: *Average Steps until Absorption on Random Walks on Sea Dragon Trees*
- **Author(s)**: Lillian Ates, Zachary Chapman, John Estes, Tyler Jackson
- **Copyright**: Copyright © 2026 Lillian Ates, Zachary Chapman, John Estes, Tyler Jackson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.23379 (`arXiv:2604.23379v1`, submitted 2026-04-25, updated 2026-04-28)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage (Sections 1–5)**: Complete formalization of the Markov-chain ASUA framework
  ($t(G, v, u)$, $T = D \cdot A$, $N = (I - Q)^{-1}$, $N \cdot [1] = [t]$, Poisson uniqueness),
  general ASUA equations ($t_\mu$, degree-$1$ vertices, stems, paths, cycles), sea dragon tree
  classes SD1–SD4, closed-form ASUA formulas Theorem 4.4 (`theorems/thm_sd1_revise.tex:1–12`)
  and Theorem 5.3 (`chapters/sd4_sd2sd3.tex:36–47`), and amended versions of Theorems 5.1 and 5.2
  (`chapters/sd4_sd2sd3.tex:6–30`), together with concrete counterexamples in
  `ErrataCounterexamples.lean`.
- **Coverage (Section 6)**: Formalizes the total ASUA $t_\sigma(G, u)$
  (`Papers.arxiv_2604_23379.totalASUA`) and commute ASUA $t'(G, v, u)$
  (`Papers.arxiv_2604_23379.commuteASUA`) together with the Chandra–Raghavan–Ruzzo–Smolensky
  effective-resistance identity on finite connected graphs. Informal discussion remarks in
  Section 6 on weighted edges via parallel edges, multiple absorbing vertices via edge
  contraction, and the open extremal tree conjectures ($t_\sigma(S_n) \le T \le t_\sigma(P_n)$
  and $t'(S_n) \le T \le t'(P_n)$) remain outside the formalized theorem set.

## Module Overview

- `Papers/arxiv_2604_23379/MarkovASUA.lean`: Absorbing random-walk Markov chains via
  `SimpleGraph.randomWalkKernel.meanHittingTime`, Poisson uniqueness, isomorphism invariance,
  `totalASUA` / `commuteASUA` and effective resistance, and matrix theory (`T = D * A`,
  $I - Q$ invertibility, $N \cdot [1] = [t]$, $\lim_{k \to \infty} Q^k = 0$, Neumann series
  $\sum_{k=0}^\infty Q^k = N$).
- `Papers/arxiv_2604_23379/GeneralEquations.lean`: Subset mean $t_\mu(S)$, local ASUA
  equations (Theorem 2.1, Corollary 2.2, Corollary 2.3), attached stems (`IsStem`, Theorem 2.4,
  Corollary 2.5), path graphs (Corollary 3.1), and cycle graphs (Theorem 3.2).
- `Papers/arxiv_2604_23379/SeaDragons.lean`: `IsSeaDragonSpine`, `IsSeaDragon`, benchmark
  verification on paths and `yBranchTree` (`¬ IsSeaDragon`), concrete constructions `sd1Graph`,
  `sd2Graph`, `sd3Graph`, `sd4Graph` (Definitions 4.1–4.3, Figures 5–7, and Section 5),
  connectedness/tree/sea-dragon proofs, and family isomorphisms (`sd2GraphIsoSd1Graph`,
  `sd2GraphIsoSd4Graph`, `sd4GraphIsoSd2Graph`, `sd3GraphIsoSd4Graph`).
- `Papers/arxiv_2604_23379/SeaDragonASUA.lean`: Exact ASUA formulas for SD1 (Theorem 4.4), SD4
  (Theorem 5.3), repaired SD2 (Theorem 5.1), and repaired SD3 (Theorem 5.2), including
  section/tail cases, stem/leaf formulas, isomorphism-transfer lemmas, and concrete numerical
  checks on $T(4, \{1, 1, 2\})$ and $T(4, 2, (1, 2))$.
- `Papers/arxiv_2604_23379/ErrataCounterexamples.lean`: Kernel-verified counterexamples for the
  three compiled source discrepancies.
