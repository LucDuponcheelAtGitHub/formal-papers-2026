# An infinite walk in $\mathbb{N}^{16}$, using only unit steps, with no three collinear points

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *An infinite walk in $\mathbb{N}^{16}$, using only unit steps, with no three collinear points*
- **Author(s)**: Jeffrey Shallit
- **Copyright**: Copyright © 2026 Jeffrey Shallit (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.05780 (`arXiv:2609.05780v2`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Summary & Scope

This formalization covers all definitions, propositions, lemmas, and theorems in Jeffrey Shallit's preprint `arXiv:2609.05780` (`three2.tex`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s, all inside `namespace Papers.arxiv_2609_05780`:

1. **Good Sequences and Collinearity-Free Lattice Walks (`prop:walk`)**:
   An infinite sequence $(b_n)_{n \ge 0}$ over $\{0, \ldots, k-1\}$ is *good* (weak-abelian-square-free) if it contains no two consecutive nonempty blocks with equal letter frequencies. The induced standard-basis walk $P_0 = 0$, $P_n = \sum_{j=0}^{n-1} E_{b_j}$ in $\mathbb{N}^k \subset \mathbb{R}^k$ avoids three collinear vertices if and only if $(b_n)_{n \ge 0}$ is good.
2. **Binary Digit-Sum Modulo $4$ Construction and Morphisms (`prop:morphism`, Table 1)**:
   Let $t_n = s_2(n) \bmod 4$, $a_n = (t_n, t_{n+1}) \in \{0, 1, 2, 3\}^2$, and $b_n = \rho(a_n) = 4 t_n + t_{n+1} \in \{0, \ldots, 15\}$. The pair sequence $(a_n)_{n \ge 0}$ is the unique fixed point starting with $(0, 1)$ of the $2$-uniform morphism $H(r, s) = (r, r^+)(r^+, s)$, and $(b_n)_{n \ge 0}$ is the fixed point starting with $1$ of the $16$-letter $2$-uniform morphism $(4r + s) \mapsto (4r + r^+)(4r^+ + s)$.
3. **Gaussian Walk $2$-Adic Valuation and State Balance (`lem:valuation`, `lem:balance`)**:
   For $u_n = \mathrm{i}^{t_n} = \mathrm{i}^{s_2(n)}$ and $Z_n = \sum_{j=0}^{n-1} u_j \in \mathbb{Z}[\mathrm{i}]$, any $0 \le m < n$ with $t_m = t_n$ satisfies $Z_n - Z_m \ne 0$ and $\nu_2(|Z_n - Z_m|^2) = \nu_2(n - m)$. Moreover, consecutive weakly abelian equivalent blocks $a_\alpha \cdots a_{\beta-1}$ and $a_\beta \cdots a_{\gamma-1}$ satisfy $t_\alpha = t_\beta = t_\gamma$.
4. **Main Theorem (`thm:good`)**:
   Combining the $2$-adic valuation lemma with the state-balance lemma shows $\nu_2(\beta - \alpha) = \nu_2(\gamma - \beta) = \nu_2(\gamma - \alpha)$, an impossibility for positive integers. Hence $(a_n)_{n \ge 0}$ and $(b_n)_{n \ge 0}$ are good, and the walk $(P_n)_{n \ge 0}$ in $\mathbb{N}^{16} \subset \mathbb{R}^{16}$ has no three collinear vertices.
5. **Dimension Bounds and Candidate Cyclic Morphisms (`sec:bounds`)**:
   The minimum alphabet size $k_{\min}$ admitting a good infinite word satisfies $4 \le k_{\min} \le 16$, and the four candidate cyclic morphisms proposed for $k = 5, 6, 7, 8$ are formalized and verified to be prolongable at $0$.

## Section-to-Module Mapping

| Source Section / Label (`three2.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1.1 (`prop:walk`) | [PaperLib/Combinatorics/WeakAbelian.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/WeakAbelian.lean), [Construction.lean](Papers/arxiv_2609_05780/Construction.lean) | `List.WeakAbelianEquiv`, `InfiniteWord.IsWeakAbelianSquareFree`, `IsGoodWord`, `walkVertex`, `walkVertexReal`, `prop_walk`, `prop_walk_pi`, `prop_walk_ordered` |
| Section 2 (`prop:morphism`, `tab1`) | [Construction.lean](Papers/arxiv_2609_05780/Construction.lean) | `binDigitSum`, `stateSeq`, `pairWord`, `relabelEquiv`, `goodWord`, `goodWord_prefix_32`, `pairMorphism`, `prop_morphism`, `numericMorphism`, `goodWord_eq_fixedPoint`, `table1_rules` |
| Section 3 (`lem:valuation`, `lem:balance`) | [Arithmetic.lean](Papers/arxiv_2609_05780/Arithmetic.lean) | `gaussUnit`, `gaussStep`, `gaussWalk`, `lemma_valuation`, `basisVec4`, `telescoping_parikh`, `lemma_balance` |
| Section 4 (`thm:good`) | [GoodnessAndBounds.lean](Papers/arxiv_2609_05780/GoodnessAndBounds.lean) | `thm_good_pairWord`, `thm_good_word`, `thm_good_walk`, `thm_good_walk_pi`, `thm_good` |
| Section 5 (`sec:bounds`) | [PaperLib/Combinatorics/WeakAbelian.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/WeakAbelian.lean), [GoodnessAndBounds.lean](Papers/arxiv_2609_05780/GoodnessAndBounds.lean) | `InfiniteWord.not_isWeakAbelianSquareFree_of_lt_four`, `HasGoodWord`, `minGoodAlphabetSize`, `minGoodAlphabetSize_bounds`, `cyclicMorphism`, `candidateMorphism5`--`candidateMorphism8` |
