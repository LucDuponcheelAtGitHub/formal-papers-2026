# Sharp bounds and extremal structure of minimally strongly $k$-connected digraphs (`arXiv:2610.14979v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Sharp bounds and extremal structure of minimally strongly $k$-connected digraphs*
- **Author(s)**: Junran Yu, Gregory Gutin, Hong-Jian Lai, Xiaoyan Zhang
- **Copyright**: Copyright © 2026 Junran Yu, Gregory Gutin, Hong-Jian Lai, Xiaoyan Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.14979 (`arXiv:2610.14979v1`, submitted 2026-10-10); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification Status

This Lean 4 formalization covers every compiled definition, lemma, theorem, and sharpness construction in `mader_revise.tex` (`arXiv:2610.14979v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms:

1. **Sharp arc-count bound for $n \ge 3k - 1$** (`Papers.arxiv_2610_14979.arcCount_le_two_mul_mul_sub`, `theorem_sharp_size`): every finite loopless minimally $k$-vertex-strong digraph $D$ ($k \ge 2$) of order $n \ge 3k - 1$ satisfies $|A(D)| \le 2k(n - k)$, and the join digraph $J_{k, 2k - 1} = \overrightarrow{C}_{2k-1} \vee \overline{K}_{k-1}$ (`sharpDigraph k (2 * k - 1)`) has order $3k - 2$ and $2k(n - k) + 1$ arcs (`exists_minimallyStrong_arcCount_gt`).
2. **Extremal uniqueness for $n \ge 3k$** (`Papers.arxiv_2610_14979.iso_completeBipartiteGraph_of_arcCount_eq`, `arcCount_eq_iff_iso_completeBipartiteGraph`, `theorem_sharp_equality`, `mader_conjecture`): every finite loopless minimally $k$-vertex-strong digraph $D$ ($k \ge 2$) of order $n \ge 3k$ attaining $|A(D)| = 2k(n - k)$ is isomorphic to the complete bidirected bipartite digraph $\overleftrightarrow{K}_{k, n - k}$ (`Digraph.completeBipartiteGraph (Fin k) (Fin (n - k))`), and the join digraph $J_{k, 2k}$ (`sharpDigraph k (2 * k)`) has order $3k - 1$ and $2k(n - k)$ arcs without being isomorphic to $\overleftrightarrow{K}_{k, 2k - 1}$ (`exists_minimallyStrong_eq_bound_not_iso_completeBipartiteGraph`), resolving Mader's 1985 conjecture.
3. **Mader's 1985 bound and characterization** (`Papers.arxiv_2610_14979.theorem_mader`, `arcCount_le_maderBound`, `arcCount_eq_maderBound_iff_iso_completeGraph`): every finite loopless minimally $k$-vertex-strong digraph $D$ ($k \ge 2$) of order $n$ satisfies $|A(D)| \le 2kn - k(k + 1)$ with equality if and only if $D \cong \overleftrightarrow{K}_{k + 1}$ (`(⊤ : SimpleGraph (Fin (k + 1))).toDigraph`), and whenever $n \ge 4k + \max\{5 - k, 0\}$ satisfies $|A(D)| \le 2k(n - k)$ with equality if and only if $D \cong \overleftrightarrow{K}_{k, n - k}$.

## Module Structure & Source Correspondence

- **`PaperLib/Combinatorics/Digraph/Fragment.lean`** (shared digraph library prerequisites):
  - Arc-set slices `Digraph.arcSetBetween` and `Digraph.setArcCountBetween`;
  - Converse and isomorphism invariance of `TauCeti.IsVertexStrong` and `TauCeti.vertexStrongConnectivity`, boundary lower bounds, and positive/negative fragments (`Digraph.IsPosFragment`, `Digraph.IsNegFragment`);
  - $k$-critical arcs (`Digraph.IsCriticalArc`), minimal $k$-vertex-strong connectivity (`Digraph.IsMinimallyStrong`), $(k - 1)$-vertex-strong preservation under single-arc deletion (`Digraph.isVertexStrong_pred_deleteArc`), and $k$-arc-separating triples (`Digraph.IsArcSepTriple`, `Digraph.exists_isArcSepTriple_of_isCriticalArc`);
  - Mader's same-endpoint fragment disjointness and strict cross-fragment size inequalities (Mader 2002, Lemma 0(b)), Mader's heavy bipartite forest theorem (Mader 1985), and Mader's degree-$2$ fragment theorem (Mader 2002, Proposition 1).
- **`Papers/arxiv_2610_14979/Preliminaries.lean`** (Section 2 & Section 3.1):
  - Minimum-degree and heavy vertex sets (`outMinSet`, `outHeavySet`, `inMinSet`, `inHeavySet`) and counts (`outHeavyCount`, `inHeavyCount`, `biHeavyCount`, `heavyArcCount`, `lightArcCount`);
  - Mader's heavy bipartite forest theorem and linear bound (`isAcyclic_heavyBipartiteGraph`, `heavyArcCount_add_one_le_of_pos`, Lemma 2.2);
  - Master arc-counting identity (`master_arcCount_eq_nat`, `master_arcCount_eq_int`, Lemma 2.3);
  - Admissible missing pair sets (`posMissingPairs`, `negMissingPairs`) and defect formulas (`posDefect_eq_int`, `negDefect_eq_int`, Equations (2)–(3));
  - Fixed separating triples (`chosenSepTriple`, `posFrag`, `sepSet`, `negFrag`), same-endpoint disjointness (`posFrag_disjoint_of_same_head`, `negFrag_disjoint_of_same_tail`, Lemma 2.1), and the $k = 2$ bounds (`negFrag_inter_inMinSet_nonempty_of_k2`, `posFrag_inter_outMinSet_nonempty_of_k2`, `heavyArcCount_le_posDefect_of_k2`, `heavyArcCount_le_negDefect_of_k2`, Lemmas 2.4–2.5);
  - Arc charges (`alphaCharge`, `etaCharge`, `arcCharge`), excess parameter (`excessParam`), and global charging inequalities (`sum_alphaCharge_le_posDefect`, `sum_etaCharge_le_negDefect`, `sum_arcCharge_le_defect_sum`, `excessParam_le_arcCharge`, `excessParam_mul_heavyArcCount_le_defect_sum`, Lemma 3.1 / Equation (4)).
- **`Papers/arxiv_2610_14979/Sharpness.lean`** (Sharpness constructions in Sections 1, 3, and 4):
  - Join family $J_{k, \ell} = \overrightarrow{C}_\ell \vee \overline{K}_{k-1}$ (`sharpDigraph`), degree formulas, arc count $(2k - 1)\ell$, minimal $k$-vertex-strong connectivity (`isMinimallyStrong_sharpDigraph`), and threshold evaluations (`arcCount_sharpDigraph_threshold_sub_one`, `arcCount_sharpDigraph_threshold`);
  - Complete bidirected bipartite digraphs $\overleftrightarrow{K}_{k, m}$ (`isMinimallyStrong_completeBipartiteGraph`) and non-isomorphism $J_{k, 2k} \not\cong \overleftrightarrow{K}_{k, 2k - 1}$ (`isEmpty_iso_sharpDigraph_completeBipartiteGraph`).
- **`Papers/arxiv_2610_14979/SizeBound.lean`** (Section 3, Theorem 1.2 / Theorem 3.1):
  - Case analysis for $k \ge 3$ (Cases 1, 2, 3.1–3.4) and $k = 2$ proving `arcCount_le_two_mul_mul_sub`, `exists_minimallyStrong_arcCount_gt`, and `theorem_sharp_size`.
- **`Papers/arxiv_2610_14979/ExtremalStructure.lean`** (Section 4, Theorem 1.3 / Theorem 4.1):
  - Core reconstruction (`iso_completeBipartiteGraph_of_core_eq`) and case analysis for $k \ge 3$ and $k = 2$ proving `iso_completeBipartiteGraph_of_arcCount_eq`, `arcCount_eq_iff_iso_completeBipartiteGraph`, `exists_minimallyStrong_eq_bound_not_iso_completeBipartiteGraph`, `theorem_sharp_equality`, and `mader_conjecture`.
- **`Papers/arxiv_2610_14979/MaderBound.lean`** (Section 1, Theorem 1.1 / Mader 1985):
  - Complete bidirected digraph witness (`isMinimallyStrong_completeGraph_toDigraph`), strict inequality for order $n \ge k + 2$ (`arcCount_lt_maderBound_of_add_two_le`), general bound (`arcCount_le_maderBound`), equality characterization (`arcCount_eq_maderBound_iff_iso_completeGraph`), and combined Theorem 1.1 (`theorem_mader`).
- **`Papers/arxiv_2610_14979.lean`**:
  - Top-level module re-exporting all submodules of `Papers.arxiv_2610_14979`.

## Formalization Notes

None.
