# Perturbation Method for Non-Convex Variational Problems (`arXiv:2606.09053`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of H. Belcheva and N. Zlateva, *Perturbation method for non-convex variational problems* (`arXiv:2606.09053`, compiled source `PetrurbMethod_v2.tex`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Perturbation method for non-convex variational problems*
- **Author(s)**: H. Belcheva, N. Zlateva
- **Copyright**: Copyright © 2026 H. Belcheva, N. Zlateva (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.09053 (`arXiv:2606.09053v1`); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

All definitions, intermediate lemmas, propositions, corollaries, and main theorems from Sections 1–6 of `arXiv:2606.09053` (`PetrurbMethod_v2.tex`) are formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or `sorry` placeholders:

- **Problem setting**: For a real Banach space $(X, \|\cdot\|)$ and a proper, lower semicontinuous, bounded below potential $f : X \to \mathbb{R} \cup \{+\infty\}$ with $0 \in \operatorname{dom} f$, the action functional on $Y = L^2([0, 1], X)$ is
  $$H_p(v) = K_p(v) + F(v) = \int_0^1 \left(\|v(t)\|^2 + p(v(t)) + f(\varphi(v)(t))\right) dt,$$
  where $\varphi(v)(t) = \int_0^t v(s)\,ds$ is the Volterra integration operator and $p \in P$ is a squared continuous seminorm on $X$.
- **Intermediate topology $\tau$ & Generalized Cantor Lemma**: Formalizes the graph topology $\tau$ induced by $v \mapsto (v_w, \varphi(v))$, sequential $\tau$-lower semicontinuity of $H_p$, sequential $\tau$-compactness characterization, sequential $\tau$-compactness of closed balls in $L^2([0, 1], X_1)$ for finite-dimensional subspaces $X_1 \subseteq X$, the Generalized Cantor Lemma, and its specialization to closed subsets of $L^2([0, 1], X)$.
- **Perturbation space**: Formalizes completeness of $(P, \bar\rho)$ and $(\mathcal{P}, \rho)$, uniform domination on balls, finite-dimensional $L^2$ approximation, the $L^2$-distance identity $d^2(v, L^2([0, 1], X_1)) = \int_0^1 d^2(v(t), X_1)\,dt$, small perturbation existence with arbitrarily small $\mu((3\delta)\text{-argmin }\mathfrak{p})$, and the $\delta$-argmin intersection inclusion.
- **Variational principle & main renorming theorem**: Proves via Baire's category theorem that for every $\varepsilon > 0$ there exists $p \in P$ with $\|p\|_\infty < \varepsilon$ such that $H_p$ attains its global minimum on $Y$, yielding an equivalent norm $|x| = \sqrt{\|x\|^2 + p(x)}$ satisfying $\|\cdot\| \le |\cdot| \le (1 + \varepsilon)\|\cdot\|$ for which $(P_{|\cdot|})$ admits a minimizer, and deduces the convex coercive theorem of Ivanov and Zlateva.

## Module Map

| Module | Source Section / Labels | Main Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2606_09053.lean` | Umbrella export | Re-exports all modules in `Papers.arxiv_2606_09053` |
| `Papers/arxiv_2606_09053/Defs.lean` | Sections 1–4, 6 | `unitIntervalMeasure`, `L2Unit`, `volterraPt`, `volterraOp`, `SquaredSeminorm`, `LiftedSquaredSeminorm`, `kinetic`, `potential`, `objective`, `tauTopology`, `metricThickening`, `seqNoncompactness`, `deltaArgmin`, `perturbedNorm`, `subspaceL2` |
| `Papers/arxiv_2606_09053/Preliminaries.lean` | Section 2 | `l2BasisVelocity`, `not_isCompact_range_volterraOp_l2BasisVelocity`, `simpleFunc_dense_L2Unit`, `volterraOp_seqWeakToNormClosed`, `instCompleteSpaceSquaredSeminorm`, `instCompleteSpaceLiftedSquaredSeminorm`, `potential_le_liminf_of_volterraOp_tendsto`, `potential_lowerSemicontinuous`, `kinetic_continuous`, `kinetic_weak_lowerSemicontinuous`, `objective_lowerSemicontinuous` |
| `Papers/arxiv_2606_09053/Cantor.lean` | Section 3 | `tendsto_tauTopology_iff`, `tauTopology_le_norm`, `weakTopology_le_tauTopology`, `isTopologicalAddGroup_tauTopology`, `continuousSMul_tauTopology`, `generalized_cantor_lemma`, `cantor_lemma_tauTopology` |
| `Papers/arxiv_2606_09053/TauCompactness.lean` | Section 3 (, lines 314–344, ) | `potential_seqLowerSemicontinuous_tauTopology`, `kinetic_seqLowerSemicontinuous_tauTopology`, `objective_seqLowerSemicontinuous_tauTopology`, `isSeqClosed_tauTopology_closedBall`, `isSeqClosed_tauTopology_deltaArgmin_objective`, `isSeqCompact_tauTopology_iff`, `isSeqCompact_tauTopology_closedBall_subspaceL2` |
| `Papers/arxiv_2606_09053/PerturbationSpace.lean` | Section 4 | `LiftedSquaredSeminorm.apply_le_radius_sq_mul_dist`, `LiftedSquaredSeminorm.sSup_image_closedBall_le`, `exists_finDim_infDist_lt`, `infDist_sq_subspaceL2`, `exists_nearest_subspaceL2`, `deltaArgmin_add_subset` |
| `Papers/arxiv_2606_09053/PerturbationProperty.lean` | Section 4 | `smulSquaredSeminorm`, `sqNorm`, `sqInfDistSubspace`, `exists_perturbation_small_deltaArgmin` |
| `Papers/arxiv_2606_09053/VariationalPrinciple.lean` | Sections 5, 6, 1 | `variational_principle`, `perturbedNorm_ge_norm`, `perturbedNorm_le_one_add_mul_norm`, `exists_equivalent_norm_minimizer`, `ivanov_zlateva_convex_minimizer` |
