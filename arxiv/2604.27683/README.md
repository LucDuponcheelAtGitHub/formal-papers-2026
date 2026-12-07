# Families of Shape-Wilf-Equivalent Claw-Shaped Partially Ordered Patterns

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Sucharita Biswas, *"Families of Shape-Wilf-Equivalent Claw-Shaped Partially Ordered Patterns"* (`arXiv:2604.27683v1`, submitted 2026-04-30, updated 2026-05-01), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

### 1. Theorem 8 (Section 2, `main.tex` lines 965–981): Upper Bound of the Middle Product

- **Source location**: Section 2, Theorem 8 (`main.tex` lines 965–971) and proof (lines 976–981).
- **Note**: For $n \ge m$, Theorem 8 states the product formula
  $$|S_n(P^a_{(m,k,d)})| = \left(\prod_{d+m-1 < l \le n} (m - kd - 1)\right) \left(\prod_{m \le l \le d+m-1} \bigl((m - kd - 1) + k(d - l + m - 1)\bigr)\right) \left(\prod_{1 \le l \le m-1} l\right).$$
  In the proof (lines 976–981), the product runs over the row white-column counts $l = 1, 2, \dots, n$ of the $n \times n$ square Ferrers board. When $m \le n < d + m - 1$ (which occurs under the standing assumptions $a, m \in \mathbb{N}$, $k, d \in \mathbb{N} \cup \{0\}$, $a + kd \le m \le n$ whenever $k = 1$ and $d \ge 2$, or more generally whenever $d + m - 1 > n$), the first product over $d + m - 1 < l \le n$ is empty (contributing $1$), whereas the middle product includes indices $l \in [n + 1,\, d + m - 1]$ that exceed $n$ and do not correspond to any row of the $n \times n$ board.
- **Counterexamples**: Both counterexamples satisfy all standing and theorem hypotheses ($a, m, k, d \ge 1$ and $a + kd \le m \le n$):
  1. At $(n, m, k, d, a) = (4, 4, 1, 3, 1)$, the stated formula evaluates to $1 \cdot \bigl((4-3-1+0) \cdot 1 \cdot 2\bigr) \cdot (1 \cdot 2 \cdot 3) = 0$ (because the factor at $l = d + m - 1 = 6 > n = 4$ vanishes), whereas $|S_4(P^1_{(4,1,3)})| = 12$ (`theorem8_paper_formula_erratum_n4_k1_d3` in [ShapeWilfAndEnum.lean](Papers/arxiv_2604_27683/ShapeWilfAndEnum.lean)).
  2. At $(n, m, k, d, a) = (5, 5, 1, 3, 1)$ (where $m - kd - 1 = 1 > 0$), the stated formula evaluates to $1 \cdot (1 \cdot 2 \cdot 3) \cdot (1 \cdot 2 \cdot 3 \cdot 4) = 144$ (including the extra factor at $l = d + m - 1 = 7 > n = 5$), whereas $|S_5(P^1_{(5,1,3)})| = 72$ (`theorem8_paper_formula_erratum_n5_k1_d3` in [ShapeWilfAndEnum.lean](Papers/arxiv_2604_27683/ShapeWilfAndEnum.lean)).
- **Formalized statement**: Clipping the upper limit of the middle product to $\min(n,\, d + m - 1)$ yields the exact identity for every $n \ge m$:
  $$|S_n(P^a_{(m,k,d)})| = \left(\prod_{d+m \le l \le n} (m - kd - 1)\right) \left(\prod_{m \le l \le \min(n,\, d+m-1)} \bigl(m - kd - 1 + k(d - l + m - 1)\bigr)\right) \left(\prod_{1 \le l \le m-1} l\right),$$
  proved unconditionally in `card_avoidsPOPSet_clawFamily` ([ShapeWilfAndEnum.lean](Papers/arxiv_2604_27683/ShapeWilfAndEnum.lean)).

### 2. Routine Formalization Notes

- **Ferrers row indexing convention** (Section 1, lines 102–104): The prose states top-to-bottom row indexing while the matrix embedding $(\pi_i, i)$ and the worked Ferrers boards in Section 2 ($\lambda = (6,6,6,6,5,3)$ in Figures 2 and 3) align shorter rows at the top (increasing row lengths from top to bottom). The formalization uses the consistent French bottom-to-top indexing of `IsFerrersBoard` (`boardOfRowLengths ![6, 6, 6, 6, 5, 3]`), matching all worked transversals in the paper.
- **Zero-case boundary for $k$ and $d$** (Corollaries 6 and 7, lines 795–893): Corollary 6 assumes $k > 0$ alongside $a, d, m, l > 0$, which Corollary 7 implicitly inherits (at $k = 0, d \ge 1, a = 1, m = 1$, the set $P^1_{(1,0,d)}$ reduces to the singleton $P^1_{(1,0,0)}$, so $|I| = 0$ holds for every $l \ge 1$ including $1 \le l < d = d(k + 1)$). Under Note 2's minimal convention (`k = 0 → d = 0`), Corollary 7 holds uniformly across all $k, d \ge 0$ (`validIndexSet_card_eq_zero_iff` in [ValidPositions.lean](Papers/arxiv_2604_27683/ValidPositions.lean)).

## Source & Attribution

- **Title**: Families of Shape-Wilf-Equivalent Claw-Shaped Partially Ordered Patterns
- **Author**: Sucharita Biswas (Department of Mathematics, Indian Institute of Technology, Bombay)
- **Copyright**: Copyright © 2026 Sucharita Biswas (retained under CC BY 4.0)
- **Source**: [arXiv:2604.27683v1](https://arxiv.org/abs/2604.27683) (submitted 2026-04-30, updated 2026-05-01)
- **Source Paper License**: Creative Commons Attribution 4.0 International ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)); full legal text at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: The original paper is licensed as-is and without warranties as set forth in Section 5 of the [CC BY 4.0 Legal Code](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules, [`README.md`](README.md) constitute an AI-generated adapted work translating and formalizing the mathematical definitions, theorems, examples, and proofs of `arXiv:2604.27683` into Lean 4. They include an upper-bound repair to Theorem 8 when $m \le n < d + m - 1$ (see `## Formalization Notes`). No endorsement by or affiliation with the original author is implied.

## Scope

- Covers all theorems, lemmas, corollaries, numbered notes, and worked examples in Sections 1 and 2 of `arXiv:2604.27683` (`main.tex` through `\end{document}`).
- All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms or conjectures.
- Built on the canonical Ferrers-board transversal and permutation-pattern infrastructure (`IsFerrersBoard`, `IsBoardTransversal`, `PatternPerm`).
- Theorem 8 (Section 2) is formalized in amended form (`card_avoidsPOPSet_clawFamily`) with the middle product upper limit clipped to $\min(n, d + m - 1)$ when $m \le n < d + m - 1$; see `## Formalization Notes` for the exact discrepancy and compiling counterexamples.

## Module Structure & Result Mapping

| Source item (`main.tex`) | Lean declaration(s) | Module |
|:--- |:--- |:--- |
| POPs & linear extensions (Sec. 1) | `PartiallyOrderedPattern`, `Equiv.Perm.ContainsPOP`, `Equiv.Perm.avoidsPOP_iff_forall_avoidsPattern_linearExtensions` | [PartiallyOrderedPattern.lean](Papers/arxiv_2604_27683/PartiallyOrderedPattern.lean) |
| Intro example (`45213`, Sec. 1) | `introExamplePOP`, `linearExtensions_introExamplePOP_eq`, `card_introExamplePOP_occurrences_45213` | [PartiallyOrderedPattern.lean](Papers/arxiv_2604_27683/PartiallyOrderedPattern.lean) |
| Ferrers boards, $S_\lambda(P)$, $\sim_s \implies \sim$ | `IsShapeWilfEquivalent`, `IsShapeWilfEquivalent.isPOPWilfEquivalent`, `isShapeWilfEquivalent_implies_isWilfEquivalent` | [PartiallyOrderedPattern.lean](Papers/arxiv_2604_27683/PartiallyOrderedPattern.lean) |
| Claw POPs & $P^a_{(m,k,d)}$ (Fig. 1, Sec. 1) | `clawPOP`, `permClawPOP`, `permClawPOP_eq_clawPOP`, `clawFamily`, `clawFamily_zero_eq` | [PartiallyOrderedPattern.lean](Papers/arxiv_2604_27683/PartiallyOrderedPattern.lean) |
| Theorem 1 (Section 1) | `singletonClaw_isShapeWilfEquivalent` | [ShapeWilfAndEnum.lean](Papers/arxiv_2604_27683/ShapeWilfAndEnum.lean) |
| Theorem 2 (Section 1) | `card_avoidsPOP_permClawPOP` | [ShapeWilfAndEnum.lean](Papers/arxiv_2604_27683/ShapeWilfAndEnum.lean) |
| Theorem 3 (Section 1) | `clawFamilyBijection`, `clawFamily_isShapeWilfEquivalent`, `clawFamily_isPOPWilfEquivalent` | [ShapeWilfAndEnum.lean](Papers/arxiv_2604_27683/ShapeWilfAndEnum.lean) |
| Note 1 (parameter necessity) | `note1_example_1`, `note1_example_2`, `note1_example_3`, `clawFamily_not_wilfEquivalent_of_params_ne` | [ShapeWilfAndEnum.lean](Papers/arxiv_2604_27683/ShapeWilfAndEnum.lean) |
| Note 2 (singleton reduction $k=d=0$) | `clawFamily_zero_eq`, `singletonClaw_isShapeWilfEquivalent` | [PartiallyOrderedPattern.lean](Papers/arxiv_2604_27683/PartiallyOrderedPattern.lean), [ShapeWilfAndEnum.lean](Papers/arxiv_2604_27683/ShapeWilfAndEnum.lean) |
| Lemma 4 & Note 3 (`l \ge m`, `l < m`) | `validIndexSet`, `validIndexSet_of_lt`, `mem_validIndexSet_iff_no_claw_at_row`, `avoidsBoardPOPSet_clawFamily_iff_forall_whiteColPos` | [ValidPositions.lean](Papers/arxiv_2604_27683/ValidPositions.lean) |
| Worked example ($\lambda=(6,6,6,6,5,3)$, Figs. 2–3) | `workedBoard`, `workedTransversal`, `workedEncodingWord`, `workedImageTransversal`, `workedExample_roundtrip` | [EncodingBijection.lean](Papers/arxiv_2604_27683/EncodingBijection.lean) |
| Note 4 (Section 2, encoding bijection) | `encodeWord`, `decodePerm`, `encodingEquiv`, `natCard_boardAvoiding_eq_prod_validCount` | [EncodingBijection.lean](Papers/arxiv_2604_27683/EncodingBijection.lean) |
| Theorem 5 & Note 5 (Section 2) | `validIndexSet_card`, `validIndexSet_card_int`, `validIndexSet_card_indep_a` | [ValidPositions.lean](Papers/arxiv_2604_27683/ValidPositions.lean) |
| Corollary 6 | `validIndexFormula_nonneg` | [ValidPositions.lean](Papers/arxiv_2604_27683/ValidPositions.lean) |
| Corollary 7 | `validIndexSet_card_eq_zero_iff` | [ValidPositions.lean](Papers/arxiv_2604_27683/ValidPositions.lean) |
| Note 6 | `isEmpty_boardAvoiding_of_card_validIndexSet_eq_zero` | [ValidPositions.lean](Papers/arxiv_2604_27683/ValidPositions.lean) |
| Theorem 8 (Section 2, repaired) | `card_avoidsPOPSet_clawFamily`, `theorem8_paper_formula_erratum_n4_k1_d3`, `theorem8_paper_formula_erratum_n5_k1_d3` | [ShapeWilfAndEnum.lean](Papers/arxiv_2604_27683/ShapeWilfAndEnum.lean) |
| Note 7 | `card_avoidsPOP_permClawPOP` | [ShapeWilfAndEnum.lean](Papers/arxiv_2604_27683/ShapeWilfAndEnum.lean) |

## Building & Checking

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2604_27683'
```
