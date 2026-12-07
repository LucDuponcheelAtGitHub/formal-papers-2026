# Polynomial-time completion of phylogenetic tree sets (`arXiv:2604.23984`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, algorithms, correctness, complexity,
parameterized complexity, and multifurcation-resolution results from Aleksandr Koshkarov and
Nadia Tahiri, *Polynomial-time completion of phylogenetic tree sets* (`arXiv:2604.23984`).

All declarations live in `namespace Papers.arxiv_2604_23984`, compile with zero `sorry`s, and
depend solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Polynomial-time completion of phylogenetic tree sets*
- **Author(s)**: Aleksandr Koshkarov, Nadia Tahiri
- **Copyright**: Copyright © 2026 Aleksandr Koshkarov, Nadia Tahiri (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.23984 (`arXiv:2604.23984v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Contents |
| --- | --- |
| `Papers/arxiv_2604_23984.lean` | Thin umbrella re-exporting all six submodules. |
| `Papers/arxiv_2604_23984/Defs.lean` | `PhyloTree`, binary node/edge counts, path distances (Def. 5), `OverlappingTreeSet` (Def. 1), distinct-leaf subtrees (Def. 2), MCS (Def. 3), restriction and `IsCompletedTree` (Def. 4). |
| `Papers/arxiv_2604_23984/Consensus.lean` | MCS selection with adaptive threshold fallback, Theorem 1 (Local optimality), overlap-weighted majority-rule compatibility, and laminar consensus tree construction. |
| `Papers/arxiv_2604_23984/Completion.lean` | Branch-length scaling, quadratic objective, counterexample on `[0, 1)`, sharp closed-interval `[0, 1]` insertion, Theorem 3 (Correctness), Theorem 4 (Order invariance), and 3-tree witness. |
| `Papers/arxiv_2604_23984/Complexity.lean` | Explicit and `Asymptotics.IsBigO` worst-case complexity bounds for Lemma 1 (`O(n m²)`), Lemma 2 (`O(n² m)`), and Theorem 2 (`O(n³ m² + n m³)`). |
| `Papers/arxiv_2604_23984/ExactCover.lean` | `(k, δ)`-Exact Cover: Proposition 1 (Size-bound rejection), Lemma 3 (`NPComplete`, including `δ = 3`), and Theorem 5 (subset DP + `O(2^(kδ) |ℱ| |U|)` + `FPT`). |
| `Papers/arxiv_2604_23984/Multifurcation.lean` | Proposition 2 (Deterministic multifurcation resolution via zero-length internal branches) and Section 5.3 normalized Branch Score Distance (`bsd`, `bsdNorm`). |

## Coverage of Paper Results

| Paper Item | Source (`submission.tex`) | Lean Declaration(s) (`Papers.arxiv_2604_23984.*`) |
| --- | --- | --- |
| Definition 1 (Overlapping phylogenetic tree set) | `submission.tex:155-160` | `OverlappingTreeSet`, `commonLeaves`, `commonLeavesWith`, `OverlappingTreeSet.CL_nonempty` |
| Definition 2 (Distinct-leaf subtree) | `submission.tex:162-164` | `IsDistinctLeafSubtree`, `attPos`, `IsDistinctLeafSubtree.pos_ne_nil` |
| Definition 3 (Maximal completion subtree) | `submission.tex:166-168` | `cladeSupportCount`, `IsMCS` |
| Definition 4 (Completed tree) | `submission.tex:172-174` | `PhyloTree.restrict`, `PhyloTree.Isomorphic`, `IsCompletedTree` |
| Definition 5 (Distance between two nodes) | `submission.tex:176-178` | `PhyloTree.distPos`, `PhyloTree.leafDist`, `PhyloTree.distPos_symm`, `PhyloTree.leafDist_pos_of_ne` |
| Theorem 1 (Local optimality) | `submission.tex:308-324` | `theorem_local_optimality`, `theorem_local_optimality_adaptive` |
| Lemma 1 (Selection of MCS complexity) | `submission.tex:331-347` | `lemma_mcs_selection_complexity`, `mcsSelectionWorstCase_isBigO` |
| Lemma 2 (Weighted majority-rule consensus complexity) | `submission.tex:349-364` | `lemma_consensus_complexity`, `consensusWorstCase_isBigO` |
| Theorem 2 (Overall polynomial complexity) | `submission.tex:366-379` | `theorem_overall_complexity`, `overallWorstCase_isBigO` |
| Theorem 3 (Correctness) | `submission.tex:381-408` | `theorem_correctness` (sharp repair on `[0, 1]`; see Formalization Notes & `counterexample_half_open_no_minimizer`) |
| Theorem 4 (Order invariance) | `submission.tex:410-417` | `completeTree_perm_invariant`, `theorem_order_invariance` |
| Lemma 3 (`(k, δ)`-Exact Cover NP-completeness) | `submission.tex:433-441` | `lemma_exact_cover_npComplete`, `lemma_exact_cover_delta3_npComplete` |
| Proposition 1 (Size-bound rejection) | `submission.tex:443-449` | `proposition_size_bound_rejection` |
| Theorem 5 (FPT in `(k, δ)`) | `submission.tex:453-472` | `exactCoverDP_le_iff`, `exactCoverDPWork_le`, `theorem_exact_cover_mem_FPT`, `theorem_exact_cover_mem_FPT_combined` |
| Proposition 2 (Multifurcation resolution) | `submission.tex:480-494` | `resolveMultifurcations`, `proposition_multifurcation_resolution` |
| Section 5.3 Normalized BSD properties (Eq. 11) | `submission.tex:527-537` | `bsd`, `bsdNorm`, `bsdDenom_pos`, `bsdNorm_mem_Icc`, `bsdNorm_scale`, `bsdNorm_resolveMultifurcations` |
| Non-degenerate joint witnesses | — | `overlappingTreeSet_witness`, `complexity_nonvacuous`, `multifurcation_resolution_witness`, `exactCover_yes_witness`, `exactCover_no_witness` |

## Formalization Notes

- **Boundary domain of the branch-insertion parameter in Section 3 and Theorem 3(iii) (`submission.tex:285`, `submission.tex:293-295`, `submission.tex:382`, `arXiv:2604.23984`)**:
  Section 3 defines candidate attachment points along each original branch $e = (u, w) \in E(T_i)$
  using the half-open interval $x \in [0, 1)$, noting that $x = 1$ at $w$ is represented on an
  adjacent original branch incident to $w$ via $x = 0$, and states in Theorem 3(iii) that each
  consensus subtree $S^*$ is placed at an attachment point minimizing $f_e(x)$ over
  $e \in E(T_i)$ and $x \in [0, 1)$. However, when $e = (u, w)$ is a pendant branch (so $w$ is a
  leaf of $T_i$), there is no outgoing original branch incident to $w$, and the quadratic objective
  $f_e(x)$ can attain its global infimum exclusively in the limit $x \to 1^-$ along a pendant
  branch, so no minimizer exists on the literal half-open domain $E(T_i) \times [0, 1)$.
  - **Counterexample**: `Papers.arxiv_2604_23984.counterexample_half_open_no_minimizer`
    constructs a concrete 2-tree binary overlapping phylogenetic tree set (`halfOpenCounterexample`,
    with `|CL| = 3 ≥ 2` and strictly positive branch lengths) for which no $(e^*, x^*) \in
    E(T_1) \times [0, 1)$ minimizes the quadratic objective `insertionObj`.
  - **Sharp repair**: Extending the candidate parameter domain from `[0, 1)` to the closed interval
    `[0, 1]` (equivalently allowing `x = 1` on pendant branches via a zero-length lower sub-edge so
    that original leaves remain leaves, while deterministic tie-breaking selects a unique candidate)
    guarantees existence and uniqueness of the minimizer on every original edge without altering
    leaf preservation, distance preservation, restriction isomorphism, or order invariance.
    `Papers.arxiv_2604_23984.theorem_correctness` and
    `Papers.arxiv_2604_23984.theorem_order_invariance` are proved under this sharp `[0, 1]`
    formulation.
