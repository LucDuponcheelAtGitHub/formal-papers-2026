# Formalization of `arXiv:2609.03803`: List-Distance Consistent Vertices in Trees Are Confined to a Path

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, `module` system) of Fei-Huang Chang, Ma-Lian Chia, David Kuo,
and Guan-Ting Lai, *List-distance consistent vertices in trees are confined to a path*
(`arXiv:2609.03803`).

## Source & Attribution

- **Title**: *List-distance consistent vertices in trees are confined to a path*
- **Author(s)**: Fei-Huang Chang, Ma-Lian Chia, David Kuo, Guan-Ting Lai
- **Copyright**: Copyright © 2026 Fei-Huang Chang, Ma-Lian Chia, David Kuo, Guan-Ting Lai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.03803 (`arXiv:2609.03803v1`); arXiv `math.CO` (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all definitions, lemmas, propositions, theorems, corollaries, and examples
  in `arXiv:2609.03803` (`main.tex`), covering Sections 1–5:
  list-distance consistency and the closed-ball criterion (Sections 1–2), the path structure
  theorem for trees and its ball-growth and branch-location corollaries (Section 3), the twin-leaf
  lower bound and exact determination of $\operatorname{ldc}(T^{k,h})$ for complete $k$-ary trees
  (Section 4), and the complete determination of $\operatorname{ldc}(SP(w; \ell_1, \dots, \ell_k))$
  for all spiders including the exceptional parameter ranges (Section 5).
- **Shared library foundations**: Built directly on canonical graph-theoretic definitions from
  `Mathlib` (`SimpleGraph`, `SimpleGraph.IsTree`, `SimpleGraph.dist`, `SimpleGraph.pathGraph`) and
  `PaperLib` (`SimpleGraph.closedBallFinset`, `SimpleGraph.IsLeaf`, `SimpleGraph.completeKaryTree`,
  `SimpleGraph.spiderGraph`).

## Module Architecture

| Module | Mathematical Role |
|:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2609_03803/Defs.lean) | `1`-based vertex labelings (`VertexLabeling`, `oneBasedLabel`), label distance (`labelDist`), list-distance consistency (`IsListDistanceConsistent`, `consistentSet`, `listDistanceConsistency`), and Section 2 preliminaries (`proposition_equiv`, `lemma_ball`, `corollary_interval`, `proposition_path`, `example_not_sufficient`, `proposition_basic_tree`, `proposition_basic_reverse`) |
| [`PathStructure.lean`](Papers/arxiv_2609_03803/PathStructure.lean) | Section 3 path structure theorem (`theorem_path`), shortest-path monotonicity (`lemma_monotone`), three-branch obstruction (`lemma_threebranch`), unique tree medians (`treeMedian`), ball-growth bounds (`corollary_ballgrowth`), and branch-location restrictions (`corollary_branch`) |
| [`TwoLeaves.lean`](Papers/arxiv_2609_03803/TwoLeaves.lean) | Section 4 twin-leaf lower bound `ldc(T) ≥ 3` (`lemma_twoleaves`) |
| [`KaryTrees.lean`](Papers/arxiv_2609_03803/KaryTrees.lean) | Section 4 exact determination of `ldc(T^{k,h})` for all complete `k`-ary trees with `k ≥ 2`, `h ≥ 1` (`theorem_kary`) |
| [`SpiderNatural.lean`](Papers/arxiv_2609_03803/SpiderNatural.lean) | Section 5.1 natural labelings (`naturalLabeling`, `leafPriorityNaturalLabeling`), leg consistency (`lemma_natural`), threshold invariant `spiderSigma` (`lemma_sigma_part1_mem`, `lemma_sigma_part1_card`, `lemma_sigma_part2`, `lemma_sigma_part3`), unit-leg consistency (`lemma_leafconsistent`), and general lower bounds (`corollary_spiderlower`) |
| [`SpiderStructure.lean`](Papers/arxiv_2609_03803/SpiderStructure.lean) | Sections 5.2–5.3 spider path classification (`lemma_bodypos`), endpoint-body bounds (`lemma_bodyend`), single-leg path bounds (`lemma_oneleg`), and analysis of paths meeting the body next to an end (`SatisfiesB2`, `lemma_B2`, `lemma_B2short`) |
| [`SpidersMain.lean`](Papers/arxiv_2609_03803/SpidersMain.lean) | Sections 5.4–5.5 exact results for spiders without unit legs (`theorem_spiderlong`), three-leg spiders with a unit leg (`theorem_spider3short`), two-value window and optimal-labeling characterization for `k ≥ 4`, `ℓ_1 = 1` (`proposition_spiderk4`), exceptional spider characterization (`IsExceptionalSpider`, `theorem_spiderexc`, `proposition_excnecessary`, `lemma_excrange`, `theorem_spiderfull`), and complete five-case summary (`theorem_spidersummary`) |
| [`../arxiv-2609.03803.lean`](Papers/arxiv_2609_03803/) | Umbrella export module `Papers.arxiv_2609_03803` |

## Source Correspondence

All line numbers refer to the compiled LaTeX source for `arXiv:2609.03803`.

| Source Item | Lean Declaration(s) | Module | Notes |
|:--- |:--- |:--- |:--- |
| **Definition 1.1** (`def:ldc`, `introduction.tex:26-40`) | `IsListDistanceConsistent`, `consistentSet`, `listDistanceConsistency`, `IsOptimalLabeling` | `Defs` | Formulated via `1`-based labels `V ≃ Fin (Fintype.card V)` |
| **Proposition 2.1** (`prop:equiv`, `preliminaries.tex:25-30`) | `proposition_equiv` | `Defs` | Equivalence with consecutive label-distance condition for connected graphs with `n ≥ 2` |
| **Lemma 2.2** (`lem:ball`, `preliminaries.tex:58-69`) | `lemma_ball`, `lemma_ball_sup_le_inf` | `Defs` | Closed-ball characterization for every radius `k ≥ 0` |
| **Corollary 2.3** (`cor:interval`, `preliminaries.tex:85-89`) | `corollary_interval` | `Defs` | Consecutive-integer image `Finset.Icc a b` of `closedBallFinset u k` |
| **Proposition 2.4** (`prop:path`, `preliminaries.tex:101-104`) | `proposition_path` | `Defs` | `ldc(pathGraph n) = n` for all `n ≥ 1` |
| **Example 2.5** (`ex:notsufficient`, `preliminaries.tex:114-124`) | `counterexamplePath4Labeling`, `example_not_sufficient` | `Defs` | Explicit `4`-vertex path counterexample to the converse of `corollary_interval` |
| **Proposition 2.6** (`prop:basic`, `preliminaries.tex:132-139`) | `proposition_basic_tree`, `proposition_basic_reverse` | `Defs` | `(i)` `ldc(T) ≥ 2` for trees with `n ≥ 2`; `(ii)` `S_{c'}(G) = S_c(G)` under `c'(x) = n + 1 - c(x)` |
| **Lemma 3.1** (`lem:monotone`, `path-structure.tex:7-15`) | `lemma_monotone` | `PathStructure` | Strict monotonicity along shortest paths between consistent vertices |
| **Lemma 3.2** (`lem:threebranch`, `path-structure.tex:46-51`) | `lemma_threebranch` | `PathStructure` | Three vertices in distinct components of `G - w` cannot all be consistent |
| **Theorem 3.3** (`thm:path`, `path-structure.tex:68-83`) | `treeMedian`, `theorem_path` | `PathStructure` | Confinement of `S_c(T)` to `P_{ab}`, consecutive increasing labels, and exterior separation |
| **Corollary 3.5** (`cor:ballgrowth`, `path-structure.tex:190-199`) | `corollary_ballgrowth` | `PathStructure` | Ball-growth inclusions and `|N^t[a]|, |N^t[b]| ≤ 2t + 2` for `1 ≤ t ≤ m - 2` |
| **Corollary 3.6** (`cor:branch`, `path-structure.tex:222-231`) | `corollary_branch` | `PathStructure` | Exterior neighbors lie in `L` for `i ≤ m - 2`, in `H` for `i ≥ 3`, and `deg(p_i) = 2` for `3 ≤ i ≤ m - 2` |
| **Lemma 4.1** (`lem:twoleaves`, `kary.tex:23-27`) | `lemma_twoleaves` | `TwoLeaves` | Twin-leaf lower bound `ldc(T) ≥ 3` |
| **Theorem 4.2** (`thm:kary`, `kary.tex:50-60`) | `completeKaryTreeOfHeight`, `theorem_kary` | `KaryTrees` | `ldc(T^{2,2}) = 5` and `ldc(T^{k,h}) = 3` otherwise (`k ≥ 2`, `h ≥ 1`) |
| **Lemma 5.1** (`lem:natural`, `spiders.tex:42-51`) | `naturalLabeling`, `otherLegsBallCount`, `lemma_natural` | `SpiderNatural` | Exact leg consistency criterion `N^{(i)}_s ≤ s + 1` for `1 ≤ s ≤ ℓ_i - 2j - 1` |
| **Definition 5.2** (`def:sigma`, `spiders.tex:119-124`) | `spiderSigma` | `SpiderNatural` | Threshold invariant `σ_i ∈ ℕ∞` |
| **Lemma 5.3** (`lem:sigma`, `spiders.tex:126-159`) | `spiderSigma_eq`, `lemma_sigma_part1_mem`, `lemma_sigma_part1_card`, `lemma_sigma_part2`, `lemma_sigma_part3` | `SpiderNatural` | Exact values of `σ_i` and consistency counts on leg `i` and body `w` |
| **Lemma 5.4** (`lem:leafconsistent`, `spiders.tex:236-244`) | `leafPriorityNaturalLabeling`, `twoLegsExcludedBallCount`, `lemma_leafconsistent` | `SpiderNatural` | Exact consistency criterion `M_t ≤ t + 2` for a unit-leg leaf under `c_{i_1}^{i_0}` |
| **Corollary 5.5** (`cor:spiderlower`, `spiders.tex:275-285`) | `corollary_spiderlower` | `SpiderNatural` | General lower bounds `⌈ℓ_k / 2⌉ + 1` (`k ≥ 4`) and `⌊ℓ_k / 2⌋ + 2` (`k = 3`, `ℓ_1 ≥ 2`) |
| **Lemma 5.6** (`lem:bodypos`, `spiders.tex:302-313`) | `IsLegSubpath`, `IsBodyOneLegPath`, `IsTwoLegThroughBodyPath`, `lemma_bodypos` | `SpiderStructure` | Three-way path classification and restriction of `w` to `{p_1, p_2, p_{m-1}, p_m}` for `m ≥ 5` |
| **Lemma 5.7** (`lem:bodyend`, `spiders.tex:328-332`) | `lemma_bodyend` | `SpiderStructure` | `m ≤ 2` (`k ≥ 4`) and `m ≤ 3` (`k = 3`, `ℓ_i ≥ 2`) when `w` is an endpoint of `P_{ab}` |
| **Lemma 5.8** (`lem:oneleg`, `spiders.tex:347-360`) | `lemma_oneleg` | `SpiderStructure` | Upper bounds when `P_{ab}` avoids the body `w` |
| **Lemma 5.9** (`lem:B2`, `spiders.tex:425-429`) | `SatisfiesB2`, `lemma_B2` | `SpiderStructure` | `m ≤ 3` when `ℓ_{i_0} ≥ 2`, and `|S_c(G)| ≤ 2` when also `ℓ_{i_1} ≥ 2` |
| **Lemma 5.10** (`lem:B2short`, `spiders.tex:501-509`) | `lemma_B2short` | `SpiderStructure` | Body exclusion, `2j + 2 > m - 2`, and `|S_c(G)| ≤ ⌈m / 2⌉ + 1 ≤ ⌈ℓ_{i_1} / 2⌉ + 2` for `k ≥ 4`, `m ≥ 4` |
| **Theorem 5.11** (`thm:spiderlong`, `spiders.tex:546-556`) | `theorem_spiderlong` | `SpidersMain` | Exact `ldc(G)` for spiders with `k ≥ 3` and `ℓ_1 ≥ 2` |
| **Theorem 5.12** (`thm:spider3short`, `spiders.tex:590-593`) | `theorem_spider3short` | `SpidersMain` | `ldc(SP(w; 1, ℓ_2, ℓ_3)) = ℓ_3 + 2` |
| **Proposition 5.13** (`prop:spiderk4`, `spiders.tex:617-628`) | `proposition_spiderk4` | `SpidersMain` | Two-value window and optimal-labeling characterization for `k ≥ 4`, `ℓ_1 = 1`, `ℓ_k ≥ 2` |
| **Theorem 5.14** (`thm:spiderexc`, `spiders.tex:660-675`) | `IsExceptionalSpider`, `theorem_spiderexc` | `SpidersMain` | Sufficiency of the exceptional parameter ranges `(5.4)` |
| **Proposition 5.15** (`prop:excnecessary`, `spiders.tex:737-748`) | `proposition_excnecessary` | `SpidersMain` | Necessary bound `M_t ≤ t + 2` (`1 ≤ t ≤ m - 3`) and `k ≤ 5` (`m ≥ 4`) |
| **Lemma 5.16** (`lem:excrange`, `spiders.tex:767-777`) | `lemma_excrange` | `SpidersMain` | `⌈ℓ_{i_1} / 2⌉ = ⌈ℓ_k / 2⌉`, `m ∈ {ℓ_{i_1} + 1, ℓ_{i_1} + 2}`, and `M_t ≤ t + 2` up to `ℓ_{i_1} - 1` |
| **Theorem 5.17** (`thm:spiderfull`, `spiders.tex:838-843`) | `theorem_spiderfull` | `SpidersMain` | Necessary and sufficient characterization for `k ≥ 4`, `ℓ_1 = 1`, `ℓ_k ≥ 2` |
| **Theorem 5.18** (`thm:spidersummary`, `spiders.tex:914-928`) | `theorem_spidersummary` | `SpidersMain` | Complete five-case determination of `ldc(SP(w; ℓ_1, ..., ℓ_k))` |

## Verification

Run from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2609_03803'
lake exe axioms --module 'Papers.arxiv_2609_03803'
```
