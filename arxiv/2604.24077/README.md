# An Exponentially Small Gap of the Perron Vector on Independent Sets (`arXiv:2604.24077`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the preprint *"An exponentially small gap of the Perron vector on independent sets"* by Hongzhang Chen, Jianxi Li, Yongtao Li, Lele Liu, and Bo Ning (`arXiv:2604.24077`, `main-4-27.tex`).

## Source & Attribution

- **Title**: *An exponentially small gap of the Perron vector on independent sets*
- **Author(s)**: Hongzhang Chen, Jianxi Li, Yongtao Li, Lele Liu, Bo Ning
- **Copyright**: Copyright © 2026 Hongzhang Chen, Jianxi Li, Yongtao Li, Lele Liu, Bo Ning (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.24077 (`arXiv:2604.24077v1`, `main-4-27.tex`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

Every definition, conjecture statement, graph construction, exact identity, intermediate lemma, proposition, claim, theorem, corollary, and concrete example in `arXiv:2604.24077` (`main-4-27.tex`) is formalized inside `namespace Papers.arxiv_2604_24077` on canonical `SimpleGraph` and `Matrix` carriers, and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms, zero allowlisted megatheorems, and zero conditional conjecture assumptions.

In Theorem 5.1, connectedness of the non-bipartite graph $G$ is made explicit alongside the standing convention of the paper that the unit Perron vector $\bm{x}$ is defined on connected graphs.

## Section-to-Module Mapping

| Paper Section | Module | Main Formalized Results |
| :--- | :--- | :--- |
| §1 Introduction (Conjectures 1.1–1.3 & split graph $S_{k-1,n}$) | `Papers/arxiv_2604_24077/ConjecturesAndSplit.lean` | `splitExtremalGraph`, `splitExtremalGraph_indepPerronMass`, `gregoryConjectureSigma`, `gregoryConjectureNumeric`, `gregoryConjectureSigma_iff_numeric`, `liuNingConjecture` |
| §1.1 Main asymptotic results (Theorem 1.4, Corollary 1.5, Theorem 1.6) | `Papers/arxiv_2604_24077/MainAsymptotics.lean`, `Papers/arxiv_2604_24077/PerronEstimates.lean` | `theorem_main_const`, `theorem_main`, `corollary_no_polynomial_lower_bound`, `corollary_no_polynomial_lower_bound_all_k`, `not_liuNingConjecture`, `theorem_main_2`, `theorem_main_2_exists` |
| §1.2 Construction of $G(m, \ell, k)$ (Definition 1.7 & spectral bounds) | `Papers/arxiv_2604_24077/Construction.lean` | `BarbellVert`, `barbellPathGraph`, `barbellGraph`, `barbellIndepSet`, `barbellPathGraph_connected`, `barbellPathGraph_chromaticNumber_eq`, `barbellIndepSet_isIndepSet`, `barbellPathGraph_adjSpectralRadius_bounds` |
| §2 Odd-cycle counterexample to Gregory's conjecture (Example 2.1) | `Papers/arxiv_2604_24077/ConjecturesAndSplit.lean` | `oddCycleMaxIndepSet`, `perronMass_cycleGraph_of_isMaximumIndepSet`, `oddCycle_gap_lt_gregory_bound`, `perronMass_cycleGraph_gt_gregory_bound`, `not_gregoryConjectureNumeric`, `not_gregoryConjectureSigma` |
| §3 Two exact identities for the gap (Theorem 3.1, Corollary 3.2, Theorem 3.3) | `Papers/arxiv_2604_24077/GapIdentities.lean` | `perronRestrictLeft`, `perronRestrictCompl`, `incidenceBlock`, `adjSpectralRadius_smul_perronRestrictLeft`, `adjSpectralRadius_smul_perronRestrictCompl`, `theorem_identity`, `corollary_minEigenvalue_gap`, `theorem_sum_uv` |
| §4 Spectral analysis & proof of Theorems 1.4 and 1.6 (Lemma 4.1, Proposition 4.2, Claim 4.1) | `Papers/arxiv_2604_24077/PerronEstimates.lean`, `Papers/arxiv_2604_24077/MainAsymptotics.lean` | `lemma_2_i`, `lemma_2_ii`, `lemma_2_iii`, `lemma_2_iv`, `proposition_weak`, `proposition_weak_refutes_gregory`, `claim_shang` |
| §5 Tightness and lower bounds (Theorem 5.1, $K_{n/k,\dots,n/k}$, Theorem 5.2, Corollaries 5.3–5.4) | `Papers/arxiv_2604_24077/LowerBounds.lean` | `theorem_lower_explicit`, `theorem_lower`, `completeEquipartiteGraph_perronMass_part`, `completeEquipartiteGraph_complRayleigh_lower`, `theorem_local`, `corollary_radius`, `corollary_coarse` |
| Concrete intended-domain witnesses ($C_7$, $S_{2,4}$, $G(6,2,3)$, $K_{3,3,3}$) | `Papers/arxiv_2604_24077/Witnesses.lean` | `witness_cycleGraph_seven`, `witness_splitExtremalGraph_three_four`, `witness_barbellGraph_six_two_three`, `witness_completeEquipartiteGraph_three_three` |
