# A Solution to a Strengthened Conjecture of Bukh, van Hintum and Keevash on Additive Bases

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2605.10771v1` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero additional axioms or external assumptions.

## Source & Attribution

- **Title**: A solution to a strengthened conjecture of Bukh, van Hintum and Keevash on additive bases
- **Author**: Zixiang Xu
- **Copyright**: Copyright © 2026 Zixiang Xu, retained under the license below.
- **Source**: https://arxiv.org/abs/2605.10771 (formalized version: `arXiv:2605.10771v1`, submitted 2026-05-11)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is licensed without warranties of any kind, as set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2605_10771.lean` and `Papers/arxiv_2605_10771/` together with `README.md` constitute an AI-generated formalization adapted from the source preprint `arXiv:2605.10771v1`, translating its definitions, lemmas, theorems, corollaries, extremal constructions, and proofs into Lean 4. No endorsement by or affiliation with the original author is implied.

## Mathematical Scope

This formalization covers all results and constructions in `arXiv:2605.10771v1` unconditionally under standard Lean axioms (all paper declarations live in `namespace Papers.arxiv_2605_10771`):

1. **Main strengthened additive-basis bound over $\mathbb{R}^n$ (Theorem 1.1)**:
   For any vector-space basis $S$ of $\mathbb{R}^n$, any subsets $A, B \subseteq \mathbb{R}^n$
   satisfying $S + S \subseteq A + B$, and any integer $t$ with $0 \le t \le n - 1$, if
   $|A| \le n - t$, then $|B| \ge n + \binom{t + 1}{2}$ (formalized on arbitrary subsets via
   extended cardinality `Set.encard` so infinite sets are handled without truncation, in both the
   subset-basis formulation `Set.encard_ge_of_basis_add_subset` and the indexed `Module.Basis`
   formulation `Module.Basis.encard_ge_of_range_add_subset`, alongside `Finset` specializations and
   the symmetric consequence $|A| + |B| \ge 2n$).
2. **Sharpness for every basis and every $0 \le t \le n - 1$ (Section 1, lines 178–194)**:
   Explicit construction of $A = \{s_1, \dots, s_{n - t}\}$ and
   $B = \{s_1, \dots, s_n\} \cup \{s_i + s_j - s_1 : n - t < i \le j \le n\}$ achieving
   $S + S \subseteq A + B$, $|A| = n - t$, and $|B| = n + \binom{t + 1}{2}$
   (`Module.Basis.extremalLeftSet`, `Module.Basis.extremalRightSet`,
   `Set.exists_basis_add_subset_encard_eq`).
3. **Rational vector-model conjecture of Bukh, van Hintum, and Keevash (Corollary 1.2)**:
   For $A, B \subseteq \mathbb{Q}^n$ covering $\{e_i + e_j : 1 \le i \le j \le n\} \subseteq A + B$
   and $0 \le t \le n - 1$, $|A| \le n - t$ implies $|B| \ge n + \binom{t + 1}{2}$
   (`Set.encard_ge_of_rat_stdBasis_add_subset`, `Finset.card_ge_of_rat_stdBasis_add_subset`), with
   matching sharpness over $\mathbb{Q}^n$ (`Set.exists_rat_stdBasis_add_subset_encard_eq`).
4. **Diagonal forest contraction and $\mathbb{F}_2^n$ coset coloring (Section 2)**:
   - Acyclicity of the diagonal representation subgraph (Claim 2.1,
     `SimpleGraph.isAcyclic_diagonalGraph`), contracted component count $|V(H)| = p + q - n$
     (`SimpleGraph.card_connectedComponent_diagonalGraph_add`), and
     the well-defined $\mathbb{R}^n / 2\mathbb{Z}^n$ component coloring covering
     $\{\pi(e_i + e_j) : 1 \le i < j \le n\} \subseteq \mathcal{X} - \mathcal{C}$
     (`SimpleGraph.encard_diagonalLeftColors_le`,
     `SimpleGraph.pairwiseSums_subset_diagonalLeftColors_sub_diagonalAllColors`).
   - The abelian-group difference-covering lemma over a subgroup $K \cong \mathbb{F}_2^n$
     (Lemma 2.2, `AddSubgroup.encard_ge_of_pairwiseSums_subset_sub`), proved via:
     - quotient collapse modulo $\mathrm{span}_{\mathbb{F}_2}(X)$ (Claim 2.3, `ZMod.image_mkQ_f2PairwiseSums_subset`), and
     - coset folding into $K$ (Claim 2.4, `AddSubgroup.exists_subset_and_encard_le_and_subset_sub`).

## Section-to-Module Mapping

| Paper section / item (`arXiv:2605.10771v1`) | Module | Key Lean declarations |
|:--- |:--- |:--- |
| Top-level umbrella | `Papers/arxiv_2605_10771.lean` | Re-exports all modules below |
| Section 1 — Theorem 1.1, Corollary 1.2, and $2n$ sumset bound | `Papers/arxiv_2605_10771/MainTheorem.lean` | `Set.encard_ge_of_basis_add_subset`, `Module.Basis.encard_ge_of_range_add_subset`, `Set.encard_ge_of_rat_stdBasis_add_subset`, `Set.two_mul_le_encard_add_encard_of_basis_add_subset` |
| Section 1 — Extremal sets and sharpness for all $S$ and $0 \le t \le n - 1$ | `Papers/arxiv_2605_10771/Sharpness.lean` | `Module.Basis.extremalLeftSet`, `Module.Basis.extremalRightSet`, `Module.Basis.range_add_subset_extremal`, `Module.Basis.encard_extremalRightSet`, `Set.exists_basis_add_subset_encard_eq`, `Set.exists_rat_stdBasis_add_subset_encard_eq` |
| Section 2 — Bipartite representation graph, Claim 2.1, contraction, and $\mathbb{R}^n / 2\mathbb{Z}^n$ coloring | `Papers/arxiv_2605_10771/DiagonalForest.lean` | `AddSubgroup.twoIntLattice`, `AddSubgroup.f2EquivIntModTwo`, `SimpleGraph.bipartitePotential`, `SimpleGraph.diagonalGraph`, `SimpleGraph.isAcyclic_diagonalGraph`, `SimpleGraph.card_connectedComponent_diagonalGraph_add`, `SimpleGraph.diagonalComponentColor`, `SimpleGraph.pairwiseSums_subset_diagonalLeftColors_sub_diagonalAllColors` |
| Section 2 — Lemma 2.2, Claim 2.3, and Claim 2.4 | `Papers/arxiv_2605_10771/CosetColoring.lean` | `ZMod.f2PairwiseSums`, `ZMod.image_mkQ_f2PairwiseSums_subset`, `ZMod.encard_ge_of_f2PairwiseSums_subset_sub`, `AddSubgroup.exists_subset_and_encard_le_and_subset_sub`, `AddSubgroup.encard_ge_of_pairwiseSums_subset_sub` |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2605_10771
```
