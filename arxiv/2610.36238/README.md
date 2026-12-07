# An Approximate Inner Ball Condition Characterizing $C^{1,\alpha}$ Convex Bodies

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Anthony R. Cappello** (*Anthony Cappello*), *"An approximate inner ball condition characterizing $C^{1,\alpha}$ convex bodies"* (`arXiv:2610.36238`).

## Source & Attribution

- **Title**: *An approximate inner ball condition characterizing $C^{1,\alpha}$ convex bodies*
- **Author(s)**: Anthony R. Cappello (Anthony Cappello)
- **Copyright**: Copyright © 2026 Anthony R. Cappello (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.36238 (`arXiv:2610.36238v1`); arXiv math.MG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, propositions, lemmas, corollaries, and main theorems in Sections 1–7 of `arXiv:2610.36238` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2610_36238`, with no external axiom pillars or unproven conjecture hypotheses:

- **Theorem 1.1 (`isC1AlphaHypersurfaceBoundary_iff_exists_satisfiesAIB` and `isC1AlphaHypersurfaceBoundary_of_exists_satisfiesAIB`)**: For any convex body $K \subseteq \mathbb{R}^n$, $0 < \alpha \le 1$, and $\beta = (1 - \alpha)/(1 + \alpha)$, $\partial K$ is a $C^{1,\alpha}$ hypersurface if and only if there exist $C, \varepsilon_0 > 0$ such that $K$ satisfies $\mathrm{AIB}(C \varepsilon^\beta, \varepsilon)$ for all $0 < \varepsilon \le \varepsilon_0$. Moreover, the converse implication holds when $K$ is any closed convex domain.
- **Corollary 1.2 (`exists_epigraphSatisfiesAIB_closedBall_of_isC1AlphaLoc`, `isC1AlphaLoc_of_epigraphSatisfiesAIB_closedBall`, and `isC1AlphaLoc_iff_epigraphSatisfiesAIB_closedBall_of_convexOn`)**: Local epigraph approximate inner ball condition $\mathrm{AIB}_{\overline{B}(x, r)}(C \varepsilon^\beta, \varepsilon)$ for $f \in C^{1,\alpha}_{\mathrm{loc}}(\mathbb{R}^n)$ and converse regularity for globally convex functions $f : \mathbb{R}^n \to \mathbb{R}$.
- **Theorem 1.3 (`isC1AlphaLoc_convexEnvelope`)**: For $0 < \alpha \le 1$, if $f \in C^{1,\alpha}_{\mathrm{loc}}(\mathbb{R}^n)$ is coercive ($f(x) \to +\infty$ as $\|x\| \to \infty$), then its convex envelope satisfies $\mathrm{conv}(f) \in C^{1,\alpha}_{\mathrm{loc}}(\mathbb{R}^n)$.
- **Theorem 1.4 (`isConvexDomain_and_isC1AlphaHypersurfaceBoundary_add` and `isClosedConvexDomain_and_isC1AlphaHypersurfaceBoundary_add`)**: If $A \subseteq \mathbb{R}^n$ is a convex body with boundary of class $C^{1,\alpha}$ ($0 < \alpha \le 1$) and $B \subseteq \mathbb{R}^n$ is any nonempty closed convex set, then the Minkowski sum $A + B$ is a closed convex domain with boundary of class $C^{1,\alpha}$.

## Module Structure

| Module | Paper Sections | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2610_36238/Defs.lean` | Sections 1, 2, 6 | Inner parallel bodies $K_r$, inner ball unions $K(r)$, $\mathrm{AIB}(r, \varepsilon)$, dual exponent $\beta$, epigraphs and $\mathrm{AIB}_V(R, \varepsilon)$, convex bodies/domains, inward unit normals and supporting hyperplanes, $C^{1,\alpha}$ spaces, open cylinders and boundary graph charts, convex envelope $\mathrm{conv}(f)$, and coercivity |
| `Papers/arxiv_2610_36238/Preliminaries.lean` | Section 2 | Carathéodory's theorem (`convexHull_eq_fin_sum`), metric projection $\pi_C$ and variational inequality (`inner_sub_metricProj_le_zero`), $1$-Lipschitz and $(1/R)$-Lipschitz normal ray bounds (`lipschitzWith_one_metricProj`, `lipschitzWith_one_id_sub_metricProj`, `norm_unit_sub_metricProj_le`), convex-body preservation for $K_r$ and $K(r)$ (`isConvexBody_innerParallel_and_innerBallUnion`), and local convex boundary charts (`isConvexHypersurfaceBoundary_of_isClosedConvexDomain`) |
| `Papers/arxiv_2610_36238/BoundaryRegularity.lean` | Sections 2, 3 | Uniqueness of supporting hyperplanes vs. $C^1$ boundary regularity (`unique_supportingHyperplane_iff_isC1HypersurfaceBoundary`), local $\alpha$-Hölder inward unit normal characterization of $C^{1,\alpha}$ boundaries (`isC1AlphaHypersurfaceBoundary_iff_unique_locallyHolder_inwardNormal`), and normalized $C^{1,\alpha}$ boundary charts (`exists_normalized_c1Alpha_chart`) |
| `Papers/arxiv_2610_36238/ParaboloidAIB.lean` | Sections 3, 5 | Boundary reduction of $\mathrm{AIB}(R, \varepsilon)$ (`satisfiesAIB_of_frontier_infDist_le`, `satisfiesAIB_of_sSup_frontier_infDist_le`), $(1+\alpha)$-paraboloid Taylor majorant (`le_holder_paraboloid_of_isC1AlphaOn`), uniform inner ball of radius $1/(2a)$ for quadratic paraboloids (`exists_closedBall_subset_epigraph_paraboloid`), local epigraph $\mathrm{AIB}$ on balls (`exists_epigraphSatisfiesAIB_of_isC1AlphaOn_ball`), and Corollary 1.2(a) (`exists_epigraphSatisfiesAIB_closedBall_of_isC1AlphaLoc`) |
| `Papers/arxiv_2610_36238/MainCharacterization.lean` | Sections 1, 3, 4 | Forward direction of Theorem 1.1 (`exists_satisfiesAIB_of_isC1AlphaHypersurfaceBoundary`), inner parallel distance $d_x$ and unit direction $v_x$, alignment inequality $\|\nu - v_x\|^2 \le 2\varepsilon/R$ (`norm_inwardUnitNormal_sub_innerParallelUnitVec_sq_le`), closed convex domain converse (`isC1AlphaHypersurfaceBoundary_of_exists_satisfiesAIB`), and full Theorem 1.1 equivalence (`isC1AlphaHypersurfaceBoundary_iff_exists_satisfiesAIB`) |
| `Papers/arxiv_2610_36238/ConvexEnvelope.lean` | Section 6 | $(n+1)$-point Carathéodory representation of $\mathrm{conv}(f)$ (`convexEnvelope_eq_sInf_fin_sum`) and coercivity-based compact transfer of local epigraph approximate inner balls (`exists_radius_epigraphSatisfiesAIB_convexEnvelope`) |
| `Papers/arxiv_2610_36238/Applications.lean` | Sections 1, 5, 6, 7 | Corollary 1.2(b) and convex-function equivalence (`isC1AlphaLoc_of_epigraphSatisfiesAIB_closedBall`, `isC1AlphaLoc_iff_epigraphSatisfiesAIB_closedBall_of_convexOn`), Theorem 1.3 (`isC1AlphaLoc_convexEnvelope`), Theorem 1.4 (`isConvexDomain_and_isC1AlphaHypersurfaceBoundary_add`), and concrete planar witnesses (`unitBall_add_verticalLine_c1Alpha_domain_R2`, `doubleWell_R2_c11Loc_and_convexEnvelope`) |
| `Papers/arxiv_2610_36238.lean` | All | Top-level module re-exporting all submodules |
