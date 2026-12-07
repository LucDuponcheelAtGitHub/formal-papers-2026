# Aleshin graphs are expanders (`arXiv:2610.30662`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Olga Kharlampovich and Alina Vdovina, *Aleshin graphs are expanders*
(`arXiv:2610.30662`, submitted 22 October 2026), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Aleshin graphs are expanders*
- **Author(s)**: Olga Kharlampovich, Alina Vdovina
- **Copyright**: Copyright © 2026 Olga Kharlampovich, Alina Vdovina (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.30662 (`arXiv:2610.30662v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

All definitions, lemmas, propositions, theorems, and corollaries from Sections 1–5 of
*Aleshin graphs are expanders* (`arXiv:2610.30662`) are formalized and verified under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Unconditional results (under standard Lean axioms)**:
  - Rooted binary tree realizations and wreath recursions of the Aleshin and Bellaterra Mealy
    automata, involution property $\beta_s^2 = 1$, state comparison $s = \delta \beta_s$
    (Lemma 2.1), product identities $\beta_s \beta_t = s^{-1} t$, singular-value correspondence
    $Q_n^* Q_n = R_n^2$, and operator norm equalities
    $\|Q_n|_{H_n}\| = \|Q_n^*|_{H_n}\| = \|R_n|_{H_n}\|$ (Proposition 2.2).
  - General two-sided spectral gap transfer $\|P_n|_{H_n}\| \le \|R_n|_{H_n}\|$ and
    $\varepsilon_n^{\mathrm{A}} \ge \varepsilon_n^{\mathrm{B}}$, plus connectedness and
    non-bipartiteness of $A_n$ whenever $\|R_n|_{H_n}\| < 1$ (Proposition 2.3).
  - Chebyshev polynomial spectral diameter criterion (Lemma 4.1).
  - Eigenvalue persistence $K_n L_{n,m} = L_{n,m} K_m$ across levels $n \ge m$ (Lemma 5.1) and
    the exact level-$10$ Rayleigh-quotient certificate proving that $A_n$ has a nonconstant
    eigenvalue $\lambda \ge \frac{572\,251\,333\,403\,184}{127\,833\,554\,901\,040} >
    \frac{179}{40} > 2\sqrt{5}$ and is not Ramanujan for any $n \ge 10$ (Theorem 5.2).
- **Results conditioned on the external Bellaterra Ramanujan bound**:
  - The external Bellaterra Ramanujan spectral bound cited from O. Kharlampovich and A. Vdovina,
    *The Bellaterra graphs are Ramanujan* (`arXiv:2610.25324`, Theorem 2.3) is represented as an
    explicit named `Prop` hypothesis `BellaterraRamanujanBound`
    (`∀ n : ℕ, 1 ≤ n → ‖bellPaperAdjH n‖ ≤ 2 * Real.sqrt 2`) and passed as a binder
    `(hBell : BellaterraRamanujanBound)` in Theorem 2.4 (`bellaterra_spectral_bound`),
    Theorem 2.5 (`aleshin_spectral_expansion`), Corollary 3.1 (`aleshin_edge_expansion`,
    `aleshin_cheeger_bound`), directed walk contraction (`norm_aleshinDirWalkH_le_of_bellaterra`,
    `norm_aleshinDirWalkH_pow_le`, `aleshinDirWalk_pow_dist_to_uniform_le`), Theorem 4.2
    (`bellaterraGraph_diam_le`, `aleshinGraph_diam_le`), Proposition 4.3 (`aleshinDirDiam_le`),
    Corollary 4.4 (`bellaterraGraph_diam_lower_bound`, `aleshinGraph_diam_lower_bound`,
    `aleshinDirDiam_lower_bound`, `diameters_theta_n`), and the conditional form of Theorem 5.2
    (`aleshin_not_ramanujan_of_bellaterra`).

## Module Map

| Source section / label | Lean module | Main declarations |
|:--- |:--- |:--- |
| §1 (`\eqref{eq:aleshin}`, `\eqref{eq:bellaterra}`), §2.1 (`\ref{lem:comparison}`, `\eqref{cmp:products}`) | `Papers/arxiv_2610_30662/Automata.lean` | `aleshinAutomaton`, `bellaterraAutomaton`, `aleshinAut`, `bellaterraAut`, `bitComplement`, `bellaterraAut_sq`, `aleshinAut_eq_bitComplement_mul_bellaterraAut`, `bellaterraAut_mul_bellaterraAut`, `bellPaperAut_eq_conj` |
| §1.3 (`\eqref{eq:adjacency}`, `\eqref{eq:M}`), §2.1–2.2 (`\ref{lem:comparison}`, `\ref{cmp:singular}`) | `Papers/arxiv_2610_30662/Operators.lean` | `aleshinDirAdj`, `aleshinAdj`, `aleshinWalk`, `aleshinDirWalk`, `bellaterraAdj`, `bellaterraWalk`, `meanZeroSubspaceComplex`, `aleshinAdj_eq`, `aleshinDirWalk_transpose_mul_self`, `norm_aleshinDirWalkH_eq`, `norm_aleshinDirWalkAdjH_eq` |
| §2.2–2.3 (`\ref{cmp:transfer}`, `\ref{thm:bellaterra}`, `\ref{thm:expansion}`) | `Papers/arxiv_2610_30662/SpectralExpansion.lean` | `norm_aleshinWalkH_le`, `bellaterraSpectralGap_le_aleshinSpectralGap`, `aleshinGraph_connected_of_norm_lt_one`, `not_isBipartiteMultigraph_aleshin_of_norm_lt_one`, `BellaterraRamanujanBound`, `bellaterra_spectral_bound`, `aleshin_spectral_expansion` |
| §3 (`\ref{cor:edge}`, `\eqref{eq:directed}`) | `Papers/arxiv_2610_30662/EdgeExpansion.lean` | `edgeBoundaryCount`, `aleshinLaplacian`, `edgeBoundaryCount_eq_laplacian_quad`, `aleshin_edge_expansion`, `aleshin_cheeger_bound`, `norm_aleshinDirWalkH_pow_le`, `aleshinDirWalk_pow_dist_to_uniform_le` |
| §4 (`\ref{lem:polydiameter}`, `\ref{thm:diameter}`, `\ref{prop:directeddiameter}`, `\ref{cor:diameterorder}`) | `Papers/arxiv_2610_30662/Diameters.lean` | `diam_le_of_chebyshev_bound`, `bellaterraGraph_diam_le`, `aleshinGraph_diam_le`, `aleshinDirDiam_le`, `bellaterraGraph_diam_lower_bound`, `aleshinGraph_diam_lower_bound`, `aleshinDirDiam_lower_bound`, `diameters_theta_n` |
| §5 (`\ref{lem:level-eigenvalues}`) | `Papers/arxiv_2610_30662/LevelPersistence.lean` | `IsRamanujanRegularMultigraph`, `levelPullback`, `aleshinAdj_mulVec_levelPullback`, `aleshinAdj_eigenvalue_persistence`, `aleshinAdjH_eigenvalue_persistence` |
| §5 (`\eqref{eq:level10-vector-recursion}`–`\eqref{eq:level10-moments}`) | `Papers/arxiv_2610_30662/LevelTenKernel.lean`, `LevelTenCheckpoints.lean`, `LevelTenSummary.lean` | `BinTree`, `binStep_0_4`, `binStep_4_8`, `binIter_12`, `binIter_4_pair8_fst`, `binLevelTenSummary_eq` |
| §5 (`\ref{thm:aleshin-nonramanujan}`) | `Papers/arxiv_2610_30662/NonRamanujan.lean` | `levelTenMoment`, `levelTenCertVec`, `levelTen_rayleigh_gt_two_sqrt_five`, `aleshin_level_ten_eigenvalue`, `aleshin_not_ramanujan_of_bellaterra`, `aleshin_not_ramanujan` |
