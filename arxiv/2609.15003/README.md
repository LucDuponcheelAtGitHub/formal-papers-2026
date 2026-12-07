# The Borel Distinguishing Number of Schreier Graphs (`arXiv:2609.15003v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *The Borel Distinguishing Number of Schreier Graphs*
- **Author(s)**: Junhao Chen, Jie Zou
- **Copyright**: Copyright © 2026 Junhao Chen, Jie Zou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.15003 (`arXiv:2609.15003v1`); arXiv math.LO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All original definitions, intermediate lemmas, propositions, theorems, and corollaries in
Sections 1–6 of `arXiv:2609.15003v1` are formalized inside `namespace Papers.arxiv_2609_15003`,
while cited external textbook theorems — Theorem 2.1 (Kechris–Solecki–Todorcevic bounded-degree
Borel coloring) and Theorem 4.4 (the amenable variational principle on compact metric spaces) —
are proved in `PaperLib`
(`SimpleGraph.IsBorelGraph.borelChromaticNumber_le_succ_of_hasBoundedDegree` and
`Dynamics.variationalPrinciple_actionCoverEntropy_metric`, specialized to `ShiftSpace` in
`Papers.arxiv_2609_15003`), all under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with no custom axioms or external megatheorems.

Shared descriptive set theory and amenable entropy carriers are imported from `Mathlib`, `TauCeti`,
and `PaperLib`:

- `SimpleGraph.rightCayley` (`PaperLib.GroupTheory.GeometricGroupTheory.CayleyGraph`) for right
  Cayley graphs $\mathrm{Cay}(\Gamma, S)$ with edge relation $g \neq h \wedge \exists s \in S,\; g = s h$
  on symmetric generating sets $S$.
- `SimpleGraph.IsBorelDistinguishingColoring`, `SimpleGraph.borelDistinguishingNumber`,
  `MulAction.freePart`, `MulAction.schreierGraph`, and `MulAction.freePartSchreierGraph`
  (`PaperLib.SetTheory.Descriptive.BorelDistinguishing`) together with Kechris–Solecki–Todorcevic
  bounded-degree Borel coloring (`PaperLib.SetTheory.Descriptive.BorelChromatic`) and
  Lusin–Souslin Borel image measurability (`PaperLib.SetTheory.Descriptive.LusinNovikov`).
- Ornstein–Weiss amenable Kolmogorov–Sinai entropy, open-cover topological entropy, the amenable
  variational principle on compact metric spaces, and maximal-entropy uniqueness on generalized
  Bernoulli shifts (`PaperLib.Dynamics.OrnsteinWeiss.{Basic,BernoulliShift}`,
  `PaperLib.Dynamics.TopologicalEntropy.{AmenableFoelner,AmenableVariational,AmenableShiftEntropy}`).

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations (`Papers.arxiv_2609_15003` & `PaperLib`) |
|:--- |:--- |:--- |
| Section 2.1: Borel graphs, $D_B(\mathcal{G})$, $\chi_B(\mathcal{G})$, $k$-power graphs, and cited Theorem 2.1 (Kechris–Solecki–Todorcevic bounded-degree Borel coloring) | `PaperLib/SetTheory/Descriptive/{BorelDistinguishing,BorelChromatic}.lean` | `SimpleGraph.IsBorelDistinguishingColoring`, `SimpleGraph.borelDistinguishingNumber`, `SimpleGraph.powerGraph`, `SimpleGraph.IsBorelGraph.borelChromaticNumber_le_succ_of_hasBoundedDegree`, `SimpleGraph.IsBorelGraph.borelChromaticNumber_powerGraph_le` |
| Section 2.2: Right shift spaces $Y^\Gamma$, Bernoulli conullity, and $A_e(\Gamma, S)$ | `Papers/arxiv_2609_15003/ShiftSpace.lean` | `ShiftSpace`, `ShiftSpace.uniformMeasure`, `ShiftSpace.rightToLeftShiftEquiv`, `ShiftSpace.freePart_uniformMeasure_eq_one`, `CayleyAutOrigin`, `CayleyAutOrigin.measurePreserving_smul` |
| Sections 2.2 & 3: Symbolic factor map $\varphi_f$, Proposition 3.1 (characterization of Borel distinguishing colorings), Remark 3.2 (symbolic factor embedding), Corollary 3.3 (trivial $A_e(\Gamma)$ upper bound), Corollary 3.4 (monotonicity under equivariant injections) | `Papers/arxiv_2609_15003/Characterization.lean` | `symbolicFactorMap`, `proposition_equivalence`, `isBorelDistinguishingColoring_schreierGraph_iff`, `isBorelDistinguishingColoring_schreierGraph_iff_pairwise_disjoint`, `measurableEmbedding_symbolicFactorMap_of_isBorelDistinguishingColoring`, `isBorelDistinguishingColoring_eval_one_of_equivariant_inj`, `trivial_cayleyAutOrigin_distinguishing_le`, `embedding_comparison`, `embedding_comparison_freePart` |
| Sections 1 & 4: Theorem 4.1 (Bernoulli measure entropy), Remark 4.2 (conull free-part restriction), Theorem 4.3 (shift topological entropy), cited Theorem 4.4 (amenable variational principle), Lemma 4.5 (uniqueness of maximal-entropy measure), Theorem 4.6 (amenable lower bounds), and Theorem 1.2 (amenable dichotomy) | `Papers/arxiv_2609_15003/AmenableLowerBound.lean` & `PaperLib/Dynamics/TopologicalEntropy/AmenableVariational.lean` | `hasFoelnerSets_iff_exists_foelnerSeq`, `shiftSpace_uniformMeasure_entropy`, `shiftSpace_freePartUniformMeasure_entropy`, `shiftSpace_topologicalEntropy`, `Dynamics.variationalPrinciple_actionCoverEntropy_metric`, `shiftSpace_topologicalEntropy_eq_iSup_amenableKSEntropy`, `measure_uniqueness`, `amenable_lower_bound_one`, `amenable_lower_bound_two`, `amenable_lower_bound`, `amenable_dichotomy_trivial`, `amenable_dichotomy` |
| Section 5: Standard generators of $\mathbb{Z}^d$ and Lemma 5.1 (classification of $A_e(\mathbb{Z}^d)$) | `Papers/arxiv_2609_15003/CayleyAutomorphisms.lean` | `Zd`, `stdBasis`, `stdGen`, `stdGenFinset`, `stdGenSet`, `negAut`, `cayleyAutOrigin_zd_mul`, `cayleyAutOriginZdAddEquiv`, `cayleyAutOrigin_zd_char` |
| Section 5: Cubes $Q_k$, $B_g$, $\partial B_g$, $M(B_g)$, $C(B_g)$, $\ell^1$ Cayley metric, and boundary identification | `Papers/arxiv_2609_15003/ZdCubeGeometry.lean` | `stdCube`, `cubeAt`, `cubeInterior`, `cubeBoundary`, `cubeCore`, `cubeMiddleLayer`, `dist_rightCayley_zd`, `dist_gt_of_not_powerGraph_adj_freePart`, `mem_centers_iff_forall_stdCubeBoundary_of_boundary_core` |
| Section 5: Corollary 5.2 (action of $A_e(\mathbb{Z}^d)$ on cubes), symmetry-breaking pattern $p$, and cube side selection | `Papers/arxiv_2609_15003/ZdSymmetryPattern.lean` | `cayleyAut_cube`, `symmBreakPoint`, `HasMiddlePattern`, `symmBreakPattern`, `not_hasMiddlePattern_cayleyAut_smul`, `exists_even_cubeSide`, `exists_core_encoding` |
| Sections 1 & 5: Theorem 1.3 and Theorem 5.3 (upper bound $D_B(\mathcal{G}) \le n + 1$ for $\mathbb{Z}^d$), and Corollary 5.4 (exact value $D_B(\mathcal{G}) = n + 1$ for $\mathbb{Z}^d$) | `Papers/arxiv_2609_15003/ZdUpperBound.lean` | `centerSet`, `zd_upper_bound`, `zd_exact` |
| Sections 1 & 6: Theorem 1.4 and Theorem 6.1 (general upper bound for finitely generated group shifts), Corollary 6.2 (finiteness for $\mathbb{F}_m$), and Corollary 6.3 (exact value $\omega$ for $\omega^\Gamma$) | `Papers/arxiv_2609_15003/GeneralUpperBound.lean` | `powerGraph_two_hasBoundedDegree`, `general_upper_bound`, `general_upper_bound_of_card_eq`, `general_upper_bound_lift`, `freeGroup_distinguishing_le`, `freeGroup_finite_distinguishing`, `amenable_omega_shift_distinguishing` |
| Top-level paper export | `Papers/arxiv_2609_15003.lean` | Re-exports all modules of `Papers.arxiv_2609_15003` |
