# Graph-Theoretic Determination of Massless Modes in Latticized Theory-Space Models

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ketan M. Patel, *Graph-theoretic determination of massless modes in
latticized theory-space models* (`arXiv:2604.20138v2`).

## Formalization Notes

The notes below record two mathematical discrepancies identified in the compiled LaTeX source
`matching_v2.tex` of Ketan M. Patel, *Graph-theoretic
determination of massless modes in latticized theory-space models* (`arXiv:2604.20138v2`),
together with the corresponding counterexample and repair theorems proved in
`Papers/arxiv-2604.20138/RadiativeNeutrinoModel.lean`.

### 1. Matching Number for Three Massless Modes at $n = 8$ (Section 6, Fig. 3)

- **Source location**: `matching_v2.tex`, Section 6 (preceding Fig. 3).
- **Source statement**: For $n = 8$ chiral pairs, the text states that finding lattice
  configurations with three massless modes independent of coupling strengths *"can be addressed by
  systematically generating candidate graphs and identifying those with $\nu(G)=3$. Using this
  procedure, we find an explicit example shown in Fig. 3."*
- **Note**: By Eq. (9) (Section 3), the generic number of
  massless modes is $n - \nu(G)$. For $n = 8$, obtaining three massless modes requires
  $\nu(G) = 8 - 3 = 5$ (as correctly stated in the caption of Fig. 3:
  *"$n=8$ configuration with $\nu(G)=5$ leading to three massless modes at
  the leading order"*), whereas a graph with $\nu(G) = 3$ would produce $8 - 3 = 5$ massless
  modes.
- **Formalized counterexample and resolution**: In `Papers.arxiv_2604_20138`
  (`Papers/arxiv-2604.20138/RadiativeNeutrinoModel.lean`), `neutrinoGraph` formalizes the Fig. 3
  bipartite graph on `Fin 8 ⊕ Fin 8` (`isBalancedBipartite_neutrinoGraph`). Theorem
  `neutrinoGraph_matchingNumber` proves `neutrinoGraph.matchingNumber = 5`, theorem
  `neutrinoGraph_matchingNumber_ne_three` proves `neutrinoGraph.matchingNumber ≠ 3` and
  `8 - neutrinoGraph.matchingNumber = 3`, and `neutrinoTreeMassMatrix_rank_and_masslessModeCount`
  verifies that the tree-level mass matrix has `rank = 5` and `masslessModeCount = 3`.

### 2. Two-Zero-Mode Degeneracy of the One-Loop Neutrino Mass Matrix (Appendix A, Eqs. (22)–(29))

- **Source location**: `matching_v2.tex`, Appendix A, Eqs. (22)–(29).
- **Source statement**: Eq. (22) specifies the bare vectorlike fermion
  mass matrix
  $$M_N^{(0)} = W_N \begin{pmatrix}
  1 & t_N & 0 & 0 & 0 \\
  0 & 1 & 0 & 0 & 0 \\
  0 & 0 & 1 & 0 & 0 \\
  0 & 0 & 0 & 1 & 0 \\
  t_N & 0 & 0 & 0 & 1
  \end{pmatrix},$$
  Eq. (27) chooses unitary matrices $U_{NL}, U_{NR}$ such that
  $U_{NL}^\dagger M_N^{(0)} U_{NR} = \mathrm{Diag}(m_{N1}, \dots, m_{N5})$, Eq. (26)
  defines the one-loop correction
  $$\left(\delta M_N^{(0)}\right)_{ij} = \frac{g_X^2 q^2}{4\pi^2} \sum_{k=1}^5
  (U_{NL})_{ik} (U_{NR})^*_{jk} m_{Nk} B_0[M_X^2, m_{Nk}^2],$$
  and for the benchmark $W_N = 7.4\text{ TeV}$, $t_N = 0.98$, $M_X = 5\text{ TeV}$,
  $g_X q = 10^{-4}$ with the Eq. (28) Yukawa blocks, Eq. (29)
  reports a single massless neutrino ($m_{\nu 1} = 0\text{ eV}$,
  $m_{\nu 2} = 0.0865\text{ eV}$, $m_{\nu 3} = 0.05\text{ eV}$, i.e. $\dim \ker \mathcal{M}_\nu = 1$
  and $\mathrm{rank}(\mathcal{M}_\nu) = 7$).
- **Note**: In Eq. (22), the heavy states $N_3$ and $N_4$ appear only on the diagonal with
  the same bare mass $W_N$, while the $(1..3) \times (4..5)$ block of $M_N^{(0)}$ is identically
  zero. On the $\{1, 2, 5\}$ block $B_3$, $\det(B_3 B_3^T - I_3) = \det(B_3^T B_3 - I_3) = -t_N^4 \neq 0$
  for $t_N \neq 0$, so the $W_N^2$-eigenspace of $M_N^{(0)\dagger} M_N^{(0)}$ and
  $M_N^{(0)} M_N^{(0)\dagger}$ is spanned exactly by $\{e_3, e_4\}$, on which $M_N^{(0)}$ acts as
  $W_N I_2$. Therefore, for **any** unitary $U_{NL}, U_{NR}$ satisfying Eq. (27) with $m_{Nk} \ge 0$
  (or any $B_0[M_X^2, m_{Nk}^2]$ constant on $\{k \mid m_{Nk}^2 = W_N^2\}$) and **any** loop
  function $B_0 : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$, the one-loop entries
  $(\delta M_N^{(0)})_{i, 4}$ vanish for all $i \in \{1, 2, 3, 5\}$ (by eigenspace orthogonality
  for $i \in \{1, 2, 5\}$, and by unitarity
  $\sum_{k : m_{Nk}^2 = W_N^2} (U_{NR})_{3k} (U_{NR})^*_{4k} = (U_{NR} U_{NR}^\dagger)_{34} = 0$
  for $i = 3$). In the full $8 \times 8$ mass matrix $\mathcal{M}_\nu$ of Eq. (23), column 7
  ($N_{R4}$) vanishes outside row 7 ($N_{L4}$), and the four columns
  $\{\nu_{R1}, \nu_{R2}, \nu_{R3}, N_{R4}\}$ are supported entirely on the two rows
  $\{N_{L4}, N_{L5}\}$. Consequently, $\mathrm{rank}(\mathcal{M}_\nu) \le 6$ and
  $\dim \ker \mathcal{M}_\nu \ge 2$ (at least two massless neutrino states) for all choices of
  couplings, unitary SVD bases, and loop functions $B_0$.
- **Formalized counterexample and adjusted formulation**: In `Papers.arxiv_2604_20138`
  (`Papers/arxiv-2604.20138/RadiativeNeutrinoModel.lean`):
  - `exists_unitary_diag_neutrinoBareHeavyMass` constructs explicit unitary $5 \times 5$ matrices
    $U_{NL}, U_{NR}$ and nonnegative singular values $m_N$ satisfying Eq. (27) for all real
    $W_N, t_N$, confirming non-vacuity of the hypotheses.
  - `neutrinoOneLoopDelta_col_three_eq_zero`,
    `blockNeutrinoMassMatrix_oneLoop_rank_le_six_and_two_le_masslessModeCount`,
    `neutrinoOneLoopMassMatrix_B0_rank_le_six_and_two_le_masslessModeCount`, and
    `neutrinoBenchmark_rank_le_six_and_two_le_masslessModeCount` prove `M1.rank ≤ 6`,
    `2 ≤ masslessModeCount M1`, and `masslessModeCount M1 ≠ 1` both symbolically and at the
    Eq. (28) benchmark ($W_N = 7400$, $t_N = 0.98$, $M_X = 5000$, $g_X q = 10^{-4}$) for every
    unitary SVD pair $(U_{NL}, U_{NR})$ and every loop function $B_0 : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$.
  - `blockNeutrinoMassMatrix_rank_eq_seven_of_subblock_minor_ne_zero`,
    `blockNeutrinoMassMatrix_rank_le_six_of_subblock_minors_eq_zero`, and
    `neutrinoBenchmark_repaired_rank_seven_and_one_masslessMode` establish the exact algebraic
    condition separating `rank = 6` (`≥ 2` massless modes) from `rank = 7` (`1` massless mode):
    $\mathrm{rank}(\mathcal{M}_\nu) = 7$ and $\dim \ker \mathcal{M}_\nu = 1$ hold if and only if
    the $(1..3) \times (4..5)$ subblock of $M_N$ has a nonvanishing $2 \times 2$ minor (for
    instance, when $N_4$ mixes into $\{N_1, N_2\}$ via nonzero $(2,4)$ and $(1,5)$ entries in
    1-based indexing).

## Source & Attribution

- **Title**: *Graph-theoretic determination of massless modes in latticized theory-space models*
- **Author(s)**: Ketan M. Patel
- **Copyright**: Copyright © 2026 Ketan M. Patel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.20138 (`arXiv:2604.20138v2`); DOI: https://doi.org/10.1007/JHEP10(2026)201; JHEP 10 (2026) 201
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source analyzed**: `matching_v2.tex` (Sections 1–4, Section 6 including Figs. 2a–2f and
  Fig. 3, Appendix A Eqs. (21)–(29), and ancillary notebook `DM_decomposition.nb`). Section 5
  (Extension to Majorana mass terms, Eqs. (19)–(20)) is out of scope for this formalization.
- **Namespace**: All declarations live inside `namespace Papers.arxiv_2604_20138`.
- **Source discrepancies**: Two statement discrepancies in `arXiv:2604.20138v2` (a $\nu(G) = 3$
  vs. $\nu(G) = 5$ typo in Section 6 prose and a persistent two-zero-mode degeneracy in the
  one-loop neutrino mass matrix of Appendix A Eqs. (22)–(29)) are documented with compiling
  counterexamples and adjusted formulations in `## Formalization Notes`.

## Formalized Modules

- [`Papers/arxiv-2604.20138.lean`](Papers/arxiv_2604_20138/) — Root umbrella module exporting the
  entire formalization.
- [`BipartiteMatching.lean`](Papers/arxiv_2604_20138/BipartiteMatching.lean) (Section 2 and Section 3, Eq. (3)) — Balanced
  bipartite graphs `IsBalancedBipartite` on `ι ⊕ ι`, isolated-vertex padding `padBipartiteGraph`
  preserving `SimpleGraph.matchingNumber`, equivalence between `SimpleGraph.Subgraph.IsMatching`
  and `SimpleGraph.IsMatchOn`, König's theorem (`ν(G) = τ(G)`, Theorem 1), and minimum
  vertex-cover decomposition `τ(G) = |C_L| + |C_R| ≤ n(G)`.
- [`AlternatingPaths.lean`](Papers/arxiv_2604_20138/AlternatingPaths.lean) (Section 2) — Alternating and augmenting walks
  (`IsAltWalk`, `IsAugmentingWalk`, `IsSubgraphAugmentingWalk`) and symmetric-difference
  augmentation `augmentAlongWalk`.
- [`BergeAugmentingPath.lean`](Papers/arxiv_2604_20138/BergeAugmentingPath.lean) (Section 2, Theorem 2) — Berge's
  theorem characterizing maximum matchings by the absence of augmenting paths, together with the
  alternating-path characterization of `SimpleGraph.gallaiEdmondsD`.
- [`MasslessModeCount.lean`](Papers/arxiv_2604_20138/MasslessModeCount.lean) (Section 3, Eqs. (1)–(9)) —
  Weighted and unit biadjacency matrices (`weightedBiadjMatrix`, `biadjMatrix`), right/left/adjoint
  zero-mode spaces (`ker A`, `ker Aᵀ`, `ker Aᴴ`), vertex-cover block-matrix rank upper bound
  `rank(A) ≤ p + min(n - p, q) ≤ τ(G) = ν(G)`, and exact massless-mode count
  `dim ker(A) = n - ν(G)` both over a nonempty Zariski-open locus of couplings and symbolically over
  `FractionRing (MvPolynomial (ι × ι) K)`.
- [`DulmageMendelsohn.lean`](Papers/arxiv_2604_20138/DulmageMendelsohn.lean) (Section 4, Lemmas 3–5)
  — Dulmage–Mendelsohn partition `ℰ, 𝒪, 𝒰` (`dmEven`, `dmOdd`, `dmUnreachable`) via alternating-path
  reachability from exposed vertices, equivalence with the Gallai–Edmonds decomposition on
  bipartite graphs, Lemmas 3–5, and `2 * ν(G) = 2 * |𝒪| + |𝒰|`.
- [`DulmageMendelsohnProfile.lean`](Papers/arxiv_2604_20138/DulmageMendelsohnProfile.lean) (Section 4, Eqs. (10)–(17)) —
  Bipartite DM cardinality identities
  (`|𝒪_R| ≤ |ℰ_L|`, `|𝒪_L| ≤ |ℰ_R|`, `|𝒰_L| = |𝒰_R|`, `|ℰ_L| + |𝒪_L| = |ℰ_R| + |𝒪_R|`),
  block-zero equations `A_{ℰℰ} = 0`, `A_{ℰ𝒰} = 0`, `A_{𝒰ℰ} = 0`, and deterministic,
  Zariski-generic, and symbolic wave-function localization of right and left massless modes in
  `ℰ_R` and `ℰ_L`.
- [`TheorySpaceExamples.lean`](Papers/arxiv_2604_20138/TheorySpaceExamples.lean) (Section 6, Figs. 2a–2f,
  and `DM_decomposition.nb`) — Exact matching numbers, generic/symbolic massless-mode counts,
  Dulmage–Mendelsohn partitions, and wave-function support for:
  1. Minimal seesaw model (`seesawGraph`, `n = 5`, `ν = 4`, `1` massless mode);
  2. Clockwork model (`clockworkGraph n`, `n ≥ 1`, `ν = n - 1`, `1` massless mode, plus `n = 9`);
  3. Anderson chain (`andersonGraph n`, `ν = n`, `0` massless modes, plus `n = 8`);
  4. Anderson chain with external legs (`andersonExtGraph N Nf`, `2 N_f - 1 ≤ N`, `ν = N + 1`,
     `N_f - 1` massless modes, plus `N = 5, N_f = 3`);
  5. Fractal model (`fractalGraph`, `n = 15`, `ν = 15`, `0` massless modes);
  6. Leptonic chain model (`leptonicChainGraph`, `n = 12`, `ν = 12`, `0` massless modes).
- [`RadiativeNeutrinoModel.lean`](Papers/arxiv_2604_20138/RadiativeNeutrinoModel.lean) (Section 6, Fig. 3, and
  Appendix A, Eqs. (21)–(29)) — Formalization
  of the $n = 8$ neutrino graph (`ν = 5`, `3` massless modes, DM partition), tree-level and
  one-loop $8 \times 8$ neutrino mass matrices, universal one-loop vanishing of $m_{\nu 1}$,
  analysis of the two-zero-mode degeneracy of Eqs. (22)–(27) at the Eq. (28) benchmark, and the
  sharp rank-7 condition yielding a unique massless neutrino.

## Verification

Build and verify the formalization with:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2604_20138'
lake exe axioms --module 'Papers.arxiv_2604_20138'
```
