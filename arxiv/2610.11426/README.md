# The Chromatic Number of the Associahedron: Simple and Logarithmic (`arXiv:2610.11426`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Benjamin Aram Berendsohn, Jean Cardinal, John Iacono, and László Kozma,
*The chromatic number of the associahedron: simple and logarithmic* (`arXiv:2610.11426`, 2026-10-08),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope & Main Results

This formalization covers all definitions, the complete 16-case rotation analysis (Figure 1), and
Theorem 1 of the paper on canonical `Mathlib` and `PaperLib` carriers (`BinaryTree Unit`,
`BinaryTree.treesOfNumNodesEq`, `BinaryTree.RotationStep`, `SimpleGraph`, and
`SimpleGraph.chromaticNumber`):

- **Associahedron graph (`Defs.lean`)**: `associahedronGraph n` on `BinaryTree.treesOfNumNodesEq n`
  with single-rotation adjacency, together with the Catalan vertex count
  `card_associahedronGraph_vertices`.
- **Tree-coloring preliminaries (`Defs.lean`, `HeavyPaths.lean`)**: node addresses `nodes`,
  subtree sizes $s_T(x)$ (`subtreeSize`), left-heavy nodes $L(T)$ (`leftHeavySet`), left color
  $c_\ell(T) = |L(T)| \bmod 3$ (`leftColor`), heavy children $H(T)$ (`heavyChildSet`), heavy
  log-sum $\sum_{x \in H(T)} \log_2 s_T(x)$ (`heavyLogSum`), heavy child color
  $c_h(T) = \lceil \sum_{x \in H(T)} \log_2 s_T(x) \rceil \bmod \lceil \log_2 n + 1 \rceil$
  (`heavyColor`), heavy edges $P(T)$ (`IsHeavyEdge`), heavy path depth (`heavyPathDepth`),
  path color $c_p(T)$ (`pathColor`), and combined color
  $c(T) = 6 c_h(T) + 2 c_\ell(T) + c_p(T)$ (`treeColor`), with the range bound
  $c(T) < 6 \lceil \log_2 n + 1 \rceil$ (hence $c(T) \le 6 \log_2 n + 17$) and component
  separation (`treeColor_ne_of_component_ne`).
- **16-case rotation analysis (`RotationCases.lean`)**: complete analysis of all 16 heaviness
  combinations for a single rotation $A \triangle (B \triangle C) \mapsto (A \triangle B) \triangle C$
  (Figure 1), covering the impossible cases VI, VII, XI, the 10 left-color cases II–V, VIII, IX,
  XII–XV, the heavy-child-color cases I and XVI (explicitly handling both $|B| \ge 1$ and the leaf
  boundary $|A| = |B| = 0$ where $x$ becomes a leaf with no heavy child in Case XVI), and the
  path-color case X, lifted by structural induction across `BinaryTree.RotationStep`
  (`treeColor_ne_of_rotationStep`).
- **Theorem 1 (`Main.lean`)**: explicit proper coloring `associahedronColoring` into
  `Fin (6 * heavyModulus n)`, yielding the sharp ceiling bound
  $\chi(A_{n-1}) \le 6 \lceil \log_2 n + 1 \rceil$
  (`chromaticNumber_associahedronGraph_le_six_mul_heavyModulus`), the strengthened real bound
  $\chi(A_{n-1}) \le 6 \log_2 n + 12$ (`chromaticNumber_associahedronGraph_toNat_le_add_twelve`),
  and Theorem 1 in both real (`chromaticNumber_associahedronGraph_toNat_le`) and `ℕ∞`
  (`chromaticNumber_associahedronGraph_le`) forms: $\chi(A_{n-1}) \le 6 \log_2 n + 18$ for all
  $n \ge 1$. Concrete edge witnesses in `associahedronGraph 3` and `associahedronGraph 6`
  instantiate Cases I, X, and XVI.

## Module Map

| Source section | Lean module | Key declarations |
|:--- |:--- |:--- |
| Introduction & Preliminaries ($s_T$, $L$, $c_\ell$, $H$, $c_h$) | `Papers/arxiv_2610_11426/Defs.lean` | `associahedronGraph`, `card_associahedronGraph_vertices`, `subtreeSize`, `leftHeavySet`, `leftColor`, `heavyChildSet`, `heavyLogSum`, `heavyColor` |
| Preliminaries ($P$, heavy path depth, $c_p$, $c$) | `Papers/arxiv_2610_11426/HeavyPaths.lean` | `IsHeavyEdge`, `heavyPathDepth`, `pathColor`, `treeColor`, `treeColor_lt`, `treeColor_le_real`, `treeColor_ne_of_component_ne` |
| Proof of Theorem 1 & Figure 1 (Cases I–XVI) | `Papers/arxiv_2610_11426/RotationCases.lean` | `case_VI_impossible`, `case_VII_impossible`, `case_XI_impossible`, `root_rotation_leftHeavyCount_mod_three_ne`, `root_rotation_case_I_bounds`, `root_rotation_case_XVI_bounds`, `root_rotation_case_X`, `rotationStep_changes_component`, `treeColor_ne_of_rotationStep` |
| Theorem 1 & concrete witnesses | `Papers/arxiv_2610_11426/Main.lean` | `associahedronColoring`, `chromaticNumber_associahedronGraph_le_six_mul_heavyModulus`, `chromaticNumber_associahedronGraph_toNat_le`, `chromaticNumber_associahedronGraph_le`, `case_XVI_leaf_witness`, `case_X_witness`, `case_I_witness` |
| Root export | `Papers/arxiv_2610_11426.lean` | Re-exports all modules |

## Source & Attribution

- **Title**: *The chromatic number of the associahedron: simple and logarithmic*
- **Author(s)**: Benjamin Aram Berendsohn, Jean Cardinal, John Iacono, László Kozma
- **Copyright**: Copyright © 2026 Benjamin Aram Berendsohn, Jean Cardinal, John Iacono, László Kozma
  (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.11426 (`arXiv:2610.11426v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.
