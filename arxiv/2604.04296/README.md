# Thomassen's Proof and Filippov's Proof of the Weak Jordan Theorem (`arXiv:2604.04296v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Martin Klazar's *"Thomassen's proof and Filippov's proof of the Weak Jordan Theorem"* (`arXiv:2604.04296v4`, compiled source `ThoFilPr.tex`), formalized entirely in `namespace Papers.arxiv_2604_04296` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

This formalization establishes all Section 1 auxiliary metric, graph-theoretic, and piecewise-linear results, both independent elementary proofs of the Weak Jordan Theorem (Thomassen's $K_{3,3}$-configuration proof in Section 2 and Filippov's mod-2 parity proof in Section 3), and the three headline Section 1 theorems (`jordan_theorem`, `weak_jordan_theorem`, and `arc_theorem`). Both `weak_jordan_theorem_thomassen` and `weak_jordan_theorem_filippov` (as well as the PL Intermediate Jordan Theorem `intermediate_jt_pl_circuit`) are proved directly from first principles without importing any general Jordan Curve Theorem.

## Source & Attribution

- **Title**: *Thomassen's proof and Filippov's proof of the Weak Jordan Theorem*
- **Author(s)**: Martin Klazar
- **Copyright**: Copyright © 2026 Martin Klazar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.04296 (`arXiv:2604.04296v4`); arXiv math.HO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2604_04296.lean` | Top-level entry point exporting all submodules |
| `Papers/arxiv_2604_04296/Basic.lean` | `Plane`, `coordX`, `coordY`, `planePt`, `planeHomeoComplex`, `IsArc`, `IsCircuit`, `Cuts`, `IsPLMap`, `IsPLArc`, `IsPLCircuit`, `IsK33Config`, `IsPLK33Config`, `reparam`, `concat`, `reverseCurve`, `unitSegArc`, `unitSquareCircuit` |
| `Papers/arxiv_2604_04296/Auxiliary.lean` | Section 1 Propositions 1.4–1.16, Lemma 1.17, and Propositions 1.18–1.23 |
| `Papers/arxiv_2604_04296/ThomassenPL.lean` | Section 2 Claim 1 (Part 1): vertical-ray crossing parity `thomassenParity`, continuity, and `not_isConnected_compl_plCircuit` |
| `Papers/arxiv_2604_04296/ThomassenCorners.lean` | 2D determinant `det2`, `rot90`, vertex sector predicates `OnLeftAtVertex`/`OnRightAtVertex`, one-sided PL velocities, and `IsCircuitDirsAt` |
| `Papers/arxiv_2604_04296/ThomassenCollar.lean` | `LeftRegion`, `RightRegion`, openness, complement coverage, and the miter-offset collar `exists_miter_collar_left` |
| `Papers/arxiv_2604_04296/ThomassenSides.lean` | Section 2 Claim 1 (Part 2): connectedness, nonemptiness, disjointness, `intermediate_jt_pl_circuit_elementary`, `intermediate_jt_pl_circuit`, and local-side transfer lemmas |
| `Papers/arxiv_2604_04296/ThomassenK33PL.lean` | Section 2 Claim 2: non-existence of PL $K_{3,3}$-configurations (`not_isPLK33Config`) |
| `Papers/arxiv_2604_04296/ThomassenK33.lean` | Section 2 Claim 3: PL approximation reduction (`exists_plK33Config_of_isK33Config`) and `not_isK33Config` |
| `Papers/arxiv_2604_04296/ThomassenWJT.lean` | Section 2 Claim 4: $K_{3,3}$-configuration construction (`exists_k33Config_of_isConnected_compl_circuit`) and `weak_jordan_theorem_thomassen` |
| `Papers/arxiv_2604_04296/FilippovParity.lean` | Section 3 Steps 1–2: Filippov domain, parity invariance (`filippovParity_const_of_joinsIn`), additivity (`filippovParity_concat`), `filippovParity_eq_one_of_below`, and `filippovParity_eq_zero_of_disjoint_upperRay` |
| `Papers/arxiv_2604_04296/FilippovWJT.lean` | Section 3 Step 3: `exists_separated_points_compl_circuit_filippov` and `weak_jordan_theorem_filippov` |
| `Papers/arxiv_2604_04296/MainTheorems.lean` | Headline Section 1 theorems (`jordan_theorem`, `weak_jordan_theorem`, `arc_theorem`) and non-vacuity checks |

## Source Correspondence

### Section 1: Headline Theorems & Auxiliary Results (`ThoFilPr.tex`, lines 68–580)

- **Theorem 1.1** (Jordan Theorem): `Papers.arxiv_2604_04296.jordan_theorem`
- **Theorem 1.2** (Weak Jordan Theorem): `Papers.arxiv_2604_04296.weak_jordan_theorem`, `Papers.arxiv_2604_04296.weak_jordan_theorem_cuts`, proved independently via `weak_jordan_theorem_thomassen` (`exists_cuts_compl_circuit_thomassen`) and `weak_jordan_theorem_filippov` (`exists_cuts_compl_circuit_filippov`)
- **Theorem 1.3** (Arc Theorem): `Papers.arxiv_2604_04296.arc_theorem`, `Papers.arxiv_2604_04296.arc_theorem_not_cuts`
- **Propositions 1.4–1.16, Lemma 1.17, and Propositions 1.18–1.23**: formalized 1-to-1 in `Papers/arxiv_2604_04296/Auxiliary.lean` (`isClosed_union_of_isClosed`, `isClosed_upperVerticalRay`, `isClosed_lowerVerticalRay`, `isCompact_image_of_continuous`, `isCompact_intervalImage`, `isClosed_and_isBounded_of_isCompact`, `isOpen_compl_intervalImage`, `exists_min_max_preimage_Icc`, `pos_setDist_of_isCompact_isCompact`, `pos_setDist_of_isCompact_isClosed`, `pos_setDist_of_isClosed_isCompact`, `uniformContinuous_of_continuous_compact`, `uniformContinuousOn_of_continuousOn_isCompact`, `uniformContinuousOn_Icc_of_continuousOn`, `isConnected_image_of_continuousOn`, `not_preconnected_simpleGraph_iff`, `not_connected_simpleGraph_iff`, `isPreconnected_iUnion_of_preconnected_intersectionGraph`, `isConnected_iUnion_of_connected_intersectionGraph`, `isPreconnected_ball_plane`, `isConnected_ball_plane`, `exists_ball_subset_plArc_joinsIn`, `exists_plArc_joinsIn_of_isOpen_isConnected`, `exists_extremal_coords_of_isCompact`, `exists_strict_coords_intervalImage_circuit`, `exists_arcs_partition_circuit`, `exists_arcs_join_circuit`, `exists_mem_horizontalLine_intervalImage`, `exists_subinterval_disjoint_open_of_isClosed`).

### Section 2: Thomassen's Proof of the Weak Jordan Theorem (`ThoFilPr.tex`, lines 582–811)

- **Claim 1**: `exists_continuousOn_compl_plCircuit_eq_pair`, `not_isConnected_compl_plCircuit`, `exists_cuts_compl_plCircuit`, `intermediate_jt_pl_circuit_elementary`, `intermediate_jt_pl_circuit`
- **Claim 2**: `not_isPLK33Config`
- **Claim 3**: `exists_plK33Config_unitInterval_of_isK33Config`, `exists_plK33Config_of_isK33Config`, `not_isK33Config`, `not_isTopologicallyPlanar_completeBipartiteGraph_fin3_elementary`
- **Claim 4**: `exists_k33Config_of_isConnected_compl_circuit`, `weak_jordan_theorem_thomassen`, `exists_cuts_compl_circuit_thomassen`

### Section 3: Filippov's Proof of the Weak Jordan Theorem (`ThoFilPr.tex`, lines 812–990)

- **Step 1**: `continuousOn_filippovParity`, `filippovParity_const_of_joinsIn`
- **Step 2**: `filippovParity_concat`, `filippovParity_eq_one_of_below`, `filippovParity_eq_zero_of_disjoint_upperRay`
- **Step 3**: `exists_separated_points_compl_circuit_filippov`, `weak_jordan_theorem_filippov`, `exists_cuts_compl_circuit_filippov`

## Formalization Notes

- **Proposition 1.19 (`Papers.arxiv_2604_04296.exists_extremal_coords_of_isCompact`)**: The statement of Proposition 1.19 in `ThoFilPr.tex` omits the nonemptiness hypothesis on the compact set $X \subseteq \mathbb{R}^2$ (which is required for extremal points in $X$ to exist, and is explicitly stated in Propositions 1.10 and 1.11). In `Papers/arxiv_2604_04296/Auxiliary.lean`, `exists_extremal_coords_of_isCompact` explicitly adds the hypothesis `(hne : X.Nonempty)`.
