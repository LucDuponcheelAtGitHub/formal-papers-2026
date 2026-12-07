# A Note on Numerical Symmetry of the Product-Zero Variety (`arXiv:2607.09386`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Tamás Terpai's preprint *A note on numerical symmetry of
the product-zero variety* (`symm.tex`, `arXiv:2607.09386v1`). All results are proved in Lean with
standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external
postulates.

## Formalization Notes

The notes below record statement discrepancies identified while formalizing Tamás Terpai's preprint
*A note on numerical symmetry of the product-zero variety*
(`symm.tex`, `arXiv:2607.09386v1`, dated 2026-07-10).

### 1. Theorem 1 (and Section 1): Codimension vs. Dimension under Permutations

- **Source location**: `symm.tex` (`arXiv:2607.09386v1`), Section 1 (line 38) and
  Section 2, Theorem 1 (lines 77–79).
- **Note**: Theorem 1 asserts that if the entries of $\vec{d_1}$ form a
  permutation of the entries of $\vec{d_2}$, then the *dimension* of $\Sigma_{\vec{d_1}}$ equals
  that of $\Sigma_{\vec{d_2}}$ and the number of top-dimensional components of $\Sigma_{\vec{d_1}}$
  equals that of $\Sigma_{\vec{d_2}}$ (similarly phrased in Section 1, line 38). However, the
  generating-function invariant proved in Lemma 1 (lines 71–75) is the
  minimal $y$-degree of the $x^0$-coefficient of $F_{\vec d}(x, y)$, which equals the
  *codimension* of $\Sigma_{\vec d}$ in the ambient representation space
  $H_{\vec d} = \prod_{j=1}^n \mathrm{Hom}(V_{j-1}, V_j)$ rather than the dimension
  $\dim \Sigma_{\vec d} = \dim H_{\vec d} - \mathrm{codim}_{H_{\vec d}}(\Sigma_{\vec d})$.
  Because $\dim H_{\vec d} = \sum_{j=1}^n d_{j-1} d_j$ is not invariant under arbitrary
  permutations of $\vec d$ (unlike order reversal $\vec d \mapsto (d_n, \dots, d_0)$), the raw
  dimension of $\Sigma_{\vec d}$ can change under non-reversal permutations even though the
  codimension and the number of top-dimensional components remain equal.
- **Verified Lean counterexample** (`MainTheorem.lean`): for $n = 2$,
  $V_1 = (\mathbb{C}^2, \mathbb{C}^1, \mathbb{C}^1)$ and
  $V_2 = (\mathbb{C}^1, \mathbb{C}^2, \mathbb{C}^1)$, whose dimension vectors
  $\vec{d_1} = (2, 1, 1)$ and $\vec{d_2} = (1, 2, 1)$ are related by the transposition
  `Equiv.swap 0 1` and have strictly positive vertex dimensions:
  - Both $\Sigma_{\vec{d_1}}$ and $\Sigma_{\vec{d_2}}$ have codimension `1` in $H_{\vec{d_i}}$ and
    `1` top-dimensional irreducible component.
  - However, $\dim H_{(2,1,1)} = 2\cdot 1 + 1\cdot 1 = 3$ whereas
    $\dim H_{(1,2,1)} = 1\cdot 2 + 2\cdot 1 = 4$, giving
    $\dim \Sigma_{(2,1,1)} = 2 \neq 3 = \dim \Sigma_{(1,2,1)}$.
  - Formalized in `Papers.arxiv_2607_09386.erratum_211_vs_121` and
    `Papers.arxiv_2607_09386.not_productZero_topologicalKrullDim_perm_invariant`.
- **Repaired formal statements** (`MainTheorem.lean`):
  1. `Papers.arxiv_2607_09386.productZero_codim_and_topCount_perm`: under any permutation
     $\sigma \in S_{n+1}$ of the vertex dimensions, `productZeroCodim` and the top-dimensional
     component count `Nat.card (TopIrreducibleComponents ↥(productZeroVariety V))` are preserved.
  2. `Papers.arxiv_2607_09386.productZero_dim_and_topCount_perm_of_ambientDim_eq`: whenever
     a permutation also preserves `ambientDim` ($\sum_{j=1}^n d_{j-1} d_j$), both
     `topologicalKrullDim` and the top-dimensional component count are preserved.
  3. `Papers.arxiv_2607_09386.productZero_dim_and_topCount_rev`: in particular, both
     `topologicalKrullDim` and the top-dimensional component count are invariant under full reversal
     $(d_0, \dots, d_n) \mapsto (d_n, \dots, d_0)$.

## Source & Attribution

- **Title**: A note on numerical symmetry of the product-zero variety
- **Author**: Tamás Terpai
- **Copyright**: Copyright © 2026 Tamás Terpai (retained by the original author under CC BY 4.0)
- **Source**: [https://arxiv.org/abs/2607.09386](https://arxiv.org/abs/2607.09386) (`arXiv:2607.09386v1`,
  dated 2026-07-10)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work and this derived work are provided without
  warranties of any kind (see Section 5 of CC BY 4.0 at
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2607_09386/` (and
  `Papers/arxiv_2607_09386.lean`), together with `README.md`, are an AI-generated
  Lean 4 formalization adapted from the source preprint (`symm.tex`, `arXiv:2607.09386v1`). No
  endorsement by or affiliation with the original author or copyright holder is implied.

## Mathematical Scope

This formalization covers all definitions, geometric constructions, and proofs of `symm.tex`
(`arXiv:2607.09386v1`):

- **Product-zero quiver variety and rank strata**: Type-$A$ quiver representations
  `QuiverRep V`, gauge group `QuiverGauge V`, product-zero variety `productZeroVariety V`, rank
  strata `rankStratum V r`, Zariski closedness, $n = 1$ gauge-orbit characterization, and
  forgetful fibration `forgetLast` with irreducible fibers.
- **Zariski irreducibility and dimension of rank strata**: Irreducibility of every nonempty rank
  stratum `rankStratum V r` and its Zariski closure, together with the exact topological Krull
  dimension formula `ambientDim d - codimDelta d r`.
- **Component classification and generating-polynomial bridge**: Irreducible components of
  `productZeroVariety V`, the 1-to-1 correspondence between top-dimensional irreducible components
  and minimal-codimension zero-terminal rank sequences, and the identification of codimension and
  top-component count with the minimal $y$-degree term of the $x^0$-coefficient of `genPoly d`.
- **Combinatorial symmetry (Lemma 1) and Theorem 1**: Full proof of leading-order
  commutation `phiOp a (phiOp b f) ~ phiOp b (phiOp a f)` and permutation invariance
  `LeadingSim (genPoly d) (genPoly (d ∘ σ))`, yielding:
  1. Unconditional permutation invariance of the **codimension** `productZeroCodim V` in
     `QuiverRep V` and of the **number of top-dimensional irreducible components**
     `Nat.card (TopIrreducibleComponents ↥(productZeroVariety V))`
     (`productZero_codim_and_topCount_perm`).
  2. Equality of the **dimension** `topologicalKrullDim ↥(productZeroVariety V)` as well whenever
     the ambient representation dimension `ambientDim` is preserved
     (`productZero_dim_and_topCount_perm_of_ambientDim_eq`), in particular under reversal
     `d ∘ Fin.rev` (`productZero_dim_and_topCount_rev`).

**Statement discrepancy note**: Theorem 1 (and Section 1) of `symm.tex` (`arXiv:2607.09386v1`)
states invariance of the *dimension* of $\Sigma_{\vec d}$ for arbitrary permutations of $\vec d$,
whereas the proof establishes invariance of the *codimension* in $H_{\vec d}$ (as noted earlier in
Section 2). Because `ambientDim` need not be invariant under non-reversal permutations, raw
dimension can differ; see `## Formalization Notes` for the verified counterexample
`(2, 1, 1) ↔ (1, 2, 1)`.

## Module Structure

| Module | Contents |
|:--- |:--- |
| [Papers/arxiv_2607_09386.lean](Papers/arxiv_2607_09386/) | Umbrella module re-exporting all submodules |
| [LeadingOrder.lean](Papers/arxiv_2607_09386/LeadingOrder.lean) | Minimal-$y$-degree relation `~`, rank sequences, `codimDelta`, `genPoly`, `phiOp` |
| [Commutation.lean](Papers/arxiv_2607_09386/Commutation.lean) | Diagonal weight shift, truncated series `q`, Lemma 1 (`genPoly_perm_sim`) |
| [QuiverVariety.lean](Papers/arxiv_2607_09386/QuiverVariety.lean) | `QuiverRep`, `QuiverGauge`, `productZeroVariety`, `rankStratum`, `forgetLast` fibration |
| [StrataIrreducibility.lean](Papers/arxiv_2607_09386/StrataIrreducibility.lean) | Coordinate matrix maps and Zariski irreducibility of every `rankStratum V r` |
| [StrataDimension.lean](Papers/arxiv_2607_09386/StrataDimension.lean) | Exact Zariski Krull dimension `ambientDim d - codimDelta d r` via polynomial charts |
| [ComponentCounting.lean](Papers/arxiv_2607_09386/ComponentCounting.lean) | Irreducible components, top-component bijection, and `genPoly` minimal-$y$-degree link |
| [MainTheorem.lean](Papers/arxiv_2607_09386/MainTheorem.lean) | Amended Theorem 1 symmetries, formalization note counterexample, and non-vacuity witnesses |
