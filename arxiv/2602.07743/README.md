# Note on unique representation bases (`arXiv:2602.07743`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

None.

All compiled definitions, lemmas, propositions, and Theorem 1 in `Ding-Wang-unique-basis.tex` formalized without mathematical discrepancies.

## Source & Attribution

- **Title**: *Note on unique representation bases*
- **Author(s)**: Yuchen Ding, Jie Wang
- **Copyright**: Copyright © 2026 Yuchen Ding, Jie Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.07743 (`arXiv:2602.07743v1`); DOI: https://doi.org/10.1016/j.disc.2026.115243; Discrete Mathematics (Rank #107)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

- **Staged Source**: `Ding-Wang-unique-basis.tex` (no `arxiv_metadata.json` version manifest is staged alongside the source)
- **Axioms**: standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only; zero extra axioms or `sorry`

## Scope and Coverage

This formalization covers all definitions, propositions, lemmas, and theorems proved in the compiled text of `Ding-Wang-unique-basis.tex`:

- **Section 1 (Introduction)**: definitions of ordered representation count $r_A(n)$, unique representation bases of $\mathbb{Z}$, symmetric interval count $A(-x, x) = |A \cap [-x, x]|$, Nathanson's Problem 1, Chen's Problems 2 and 3, the dense unique representation basis family $\mathscr{A}$, individual and supremum growth constants $c_A$ and $c_{\mathscr{A}}$, the Erdős–Turán upper bound $c_{\mathscr{A}} \le \sqrt{2}$, and the open conjecture $c_{\mathscr{A}} = \sqrt{2}$.
- **Section 2 (Proofs)**:
  - **Proposition 1** ($f_2(N) \sim \sqrt{N}$) and **Proposition 2** (Bose's modular Sidon construction modulo $p^2 - 1$ for every prime $p$) are proved in full from the Prime Number Theorem and finite-field cyclic group theory in [`PaperLib.Combinatorics.Additive.BoseSidon`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Additive/BoseSidon.lean).
  - **Lemma 1**: existence of dense additive Sidon subsets of $[-p^2, (-1/2 - \varepsilon^2/8)p^2] \cup [(1/2 + \varepsilon^2/8)p^2, p^2]$ for sufficiently large primes $p$.
  - **Theorem 1** ($c_{\mathscr{A}} \ge 1$): coherent inductive tower construction $(A_h, x_h)$ via alternating even representation-completion steps (`Papers.arxiv_2602_07743.exists_even_basis_step`) and odd gapped-Sidon steps (`Papers.arxiv_2602_07743.exists_odd_basis_step`), union basis $A = \bigcup_h A_h$, frequent growth bound $(1 - \varepsilon)\sqrt{x}$, `Papers.arxiv_2602_07743.one_le_supGrowthConst`, `Papers.arxiv_2602_07743.supGrowthConst_mem_Icc` ($c_{\mathscr{A}} \in [1, \sqrt{2}]$), affirmative resolution of Chen's Problem 2, and negative resolution of Nathanson's Problem 1.

**Boundary of background items**: Chen's Problem 3 (`Papers.arxiv_2602_07743.chenProblem3`) and the Ding–Wang conjecture (`Papers.arxiv_2602_07743.dingWangConjecture`) are formalized as `Prop` definitions; the external refutation of Problem 3 cited in Section 1 from Ding (*J. Combin. Theory Ser. A* 221, 2026) and earlier historical remarks (Erdős–Turán, Grekos–Haddad–Helou–Pihko, Borwein–Choi–Chu, Sándor, Nathanson's logarithmic construction, and Ding's prior $\sqrt{2}/2$ bound) are background context not proved here.

## File Map

All paper declarations live inside `namespace Papers.arxiv_2602_07743`.

| Paper content | Lean module | Key declarations |
|:--- |:--- |:--- |
| Bose mod $p^2-1$ Sidon construction & $f_2(N) \sim \sqrt{N}$ (Props 1–2) | [`BoseSidon.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Additive/BoseSidon.lean) | `Nat.exists_boseSidon_seq`, `Finset.boseSidon`, `Finset.maxSidonCard`, `Finset.tendsto_maxSidonCard_div_sqrt` |
| Section 1: $r_A(n)$, $A(-x,x)$, $\mathscr{A}$, $c_A$, $c_{\mathscr{A}}$, $c_{\mathscr{A}} \le \sqrt{2}$, problems & conjecture | [`Defs.lean`](Papers/arxiv_2602_07743/Defs.lean) | `repCount`, `IsUniqueRepBasis`, `symmIntervalCount`, `denseUniqueRepBases`, `growthConst`, `supGrowthConst`, `nathansonProblem1`, `chenProblem2`, `chenProblem3`, `dingWangConjecture`, `supGrowthConst_le_sqrt_two` |
| Section 2, Lemma 1: gapped Sidon subsets | [`SidonGapped.lean`](Papers/arxiv_2602_07743/SidonGapped.lean) | `exists_isAddSidon_gapped_subset`, `exists_isAddSidon_gapped_subset_ge`, `isAddSidon_gapped_witness` |
| Section 2, inductive steps: even & odd extensions | [`InductiveSteps.lean`](Papers/arxiv_2602_07743/InductiveSteps.lean) | `insertRepPair`, `exists_min_abs_zero_repCount`, `exists_even_basis_step`, `exists_odd_basis_step`, `isAddSidon_even_basis_step_neg_one_one_witness` |
| Section 2, Theorem 1 & corollaries | [`UniqueBasisGrowth.lean`](Papers/arxiv_2602_07743/UniqueBasisGrowth.lean) | `approxBasisSeq`, `approxRadiusSeq`, `approxBasis`, `exists_isUniqueRepBasis_frequently_ge`, `one_le_supGrowthConst`, `denseUniqueRepBases_nonempty`, `supGrowthConst_mem_Icc`, `chenProblem2_holds`, `not_nathansonProblem1` |
| Umbrella module | [`arxiv-2602.07743.lean`](Papers/arxiv_2602_07743/) | Public re-export of all paper modules |
