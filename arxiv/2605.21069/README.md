# The Complex Property of the Boundary Operator on Simplicial Complexes (`arXiv:2605.21069v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

1. **Non-pure $d$-dimensional complexes with isolated $(d-2)$-simplices in Theorem 5.5(a)** (`Recurrence_26_05_19.tex`, Section 5.3, lines 432–443, `arXiv:2605.21069v1`):
   - **Statement in source**: Theorem 5.5(a) states that if $\Sigma$ is a $d$-dimensional simplicial complex satisfying property $(\mathrm{T}')$ (for every $(d-1)$-simplex $\sigma \in \Sigma_{d-1}$, there exists $\omega \in \ell^2(\Sigma, m)$ supported in $\Sigma_d$ with $\partial\omega = 1_\sigma$), then the link graph $b_\rho$ of *every* $(d-2)$-dimensional simplex $\rho \in \Sigma_{d-2}$ has a transient connected component.
   - **Note**: In a non-pure $d$-dimensional simplicial complex (where $\max_{\tau \in \Sigma} \dim \tau = d$, without assuming every simplex is contained in a $d$-simplex), a $(d-2)$-dimensional simplex $\rho \in \Sigma_{d-2}$ need not be a face of any $(d-1)$-dimensional simplex $\sigma \in \Sigma_{d-1}$. When $\rho$ is maximal in $\Sigma$, its link $\mathrm{lk}(\rho)$ is empty, so the link graph $b_\rho$ has zero vertices and zero connected components, and therefore cannot possess a transient connected component. In the proof (`Recurrence_26_05_19.tex`, lines 441–443), the argument implicitly selects a $(d-1)$-simplex $\sigma \succ \rho$ to apply $(\mathrm{T}')$.
   - **Counterexample and formalization**:
     - `Papers.arxiv_2605_21069.theorem_5_5_a_counterexample` (`Papers/arxiv_2605_21069/TransienceCounterexample.lean`, using `TransienceCounterexampleComplex.lean`) constructs a locally summable $2$-dimensional weighted simplicial complex (`binComplexWeighted`, built from an infinite binary subdivision tree of triangles with exponentially growing weights $4^{|w|}$ together with an isolated $0$-simplex `{.iso}`) satisfying both `IsSimplicialComplexDim binComplexWeighted 2` and property $(\mathrm{T}')$ (`SatisfiesTransienceTPrime binComplexWeighted binCoboundary 2`), yet possessing an isolated $0$-simplex $\rho = \{\mathrm{.iso}\}$ whose link graph has no transient connected component.
     - `Papers.arxiv_2605_21069.transience_T'_implies_transient_link` (`Papers/arxiv_2605_21069/TransienceCriteria.lean`) formalizes the sharp amended statement under the hypothesis that $\rho$ admits a $(d-1)$-dimensional coface $\sigma \succ \rho$ (equivalently `Nonempty (LinkVertex W ρ)`, formalized in `transience_T'_implies_transient_link_of_nonempty_link`), which holds automatically whenever $\Sigma$ is pure of dimension $d$.

## Source & Attribution

- **Title**: *The complex property of the boundary operator on simplicial complexes*
- **Author(s)**: Philipp Bartmann, Matthias Keller
- **Copyright**: Copyright © 2026 Philipp Bartmann, Matthias Keller (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.21069 (`arXiv:2605.21069v1`); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of Philipp Bartmann and Matthias Keller, *The complex property of the boundary operator on simplicial complexes* (`arXiv:2605.21069v1`, compiled TeX source `Recurrence_26_05_19.tex`, Sections 2–5). Every theorem, proposition, lemma, and corollary is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2605_21069`, built directly on canonical carriers from `Mathlib` (`PreAbstractSimplicialComplex`, `MeasureTheory.Lp`, `LinearPMap`, `LinearPMap.adjoint`, `Submodule.starProjection`) and `TauCeti` (`ProbabilityTheory.Kernel.IsRecurrent`, `ProbabilityTheory.Kernel.IsTransient`).

One minor edge-case omission in Theorem 5.5(a) (`Recurrence_26_05_19.tex`, Section 5.3) for non-pure $d$-dimensional simplicial complexes containing isolated $(d-2)$-simplices is documented in `## Formalization Notes`, accompanied by a compiling counterexample (`theorem_5_5_a_counterexample`) and the amended theorem (`transience_T'_implies_transient_link`).

## Section-to-Module Mapping

| Source Section (`Recurrence_26_05_19.tex`) | Lean Module | Key Declarations (`Papers.arxiv_2605_21069.*`) |
|:--- |:--- |:--- |
| Sec. 2.1 (Weighted simplicial complexes, $\delta$, $\partial$, Stokes' theorem) | `SimplicialComplex.lean` | `WeightedSimplicialComplex`, `CoboundaryOperator`, `alternatingCoboundary`, `boundaryDom`, `boundary`, `doubleBoundaryDom`, `stokes_theorem` |
| Sec. 2.1 ($\ell^p(\Sigma, m)$, forms $\mathcal{Q}^\pm, \mathcal{Q}^H$, Dirichlet/Neumann operators, Laplacians) | `FormSpaces.lean` | `lpForm`, `L2Form`, `energyPlus`, `energyMinus`, `energyHodge`, `deltaD`, `deltaN`, `boundaryD`, `boundaryN`, `diracD`, `diracN`, `laplacianPlusD`, `laplacianMinusD`, `laplacianHodgeD`, `laplacianPlusN`, `laplacianMinusN`, `laplacianHodgeN` |
| Sec. 2.2 (Locally summable weighted graphs, $\mathcal{Q}$, $\mathcal{D}$, $\mathcal{L}$, recurrence/transience) | `WeightedGraph.lean`, `GraphPotentialFinite.lean`, `GraphPotentialTruncated.lean`, `GraphPotentialTheory.lean` | `WeightedGraph`, `WeightedGraph.graphEnergy`, `WeightedGraph.finiteEnergySpace`, `WeightedGraph.formalDomain`, `WeightedGraph.formalLaplacian`, `WeightedGraph.IsRecurrentComponent`, `WeightedGraph.exists_cutoff_seq_of_isRecurrentComponent`, `WeightedGraph.exists_monopole_of_not_isRecurrentComponent` |
| Sec. 3 (Links $\mathrm{lk}(\rho)$, link graphs $(b_\rho, m_\rho)$, localization $\pi^\rho, \pi_\rho$, Lemma 3.1) | `Localization.lean` | `LinkVertex`, `linkGraph`, `piUp`, `piDown`, `localization_lemma_a`, `localization_lemma_b`, `localization_lemma_c`, `localization_lemma_d`, `localization_lemma_e` |
| Sec. 4 (Theorem 4.1, balanced complexes, Theorem 4.2) | `ComplexProperty.lean` | `boundary_double_eq_zero_iff_link_recurrent`, `IsLocallyBalanced`, `IsBalanced`, `boundary_boundaryN_eq_zero_iff_link_recurrent` |
| Sec. 5.1 (Theorem 5.1, Hodge Laplacian action $\Delta^H = \partial\delta + \delta\partial$) | `HodgeLaplacianAction.lean` | `HodgeFormLaplacian`, `BoundaryCoboundaryFinsuppL2`, `hodgeLaplacian_apply_eq_anticommutator` |
| Sec. 5.2 (Theorem 5.2, Corollary 5.3 weak Hodge decomposition, Corollary 5.4) | `IdealBoundaryConditions.lean` | `deltaD_adjoint_eq_boundaryN`, `boundaryN_adjoint_eq_deltaD`, `IsIdealBoundaryCondition`, `isIdealBoundaryCondition_deltaD_iff`, `isIdealBoundaryCondition_deltaD_of_link_recurrent`, `weak_hodge_decomposition`, `deltaD_single_mem_domPlusD`, `laplacianPlusD_deltaD_single_eq_zero`, `deltaD_single_ne_zero_iff` |
| Sec. 5.2 (Corollary 5.3 reduced relative $\ell^2$-cohomology isomorphism) | `HodgeCohomology.lean` | `l2FormDegree`, `kerDeltaDDegree`, `prevExactClosureForms`, `kerDeltaDegree`, `hodge_cohomology_iso` |
| Sec. 5.3 (Theorem 5.5(a)–(b), Parzanchevski–Rosenthal transience $(\mathrm{T}')$) | `TransienceCriteria.lean`, `TransienceCounterexampleComplex.lean`, `TransienceCounterexample.lean` | `IsSimplicialComplexDim`, `SatisfiesTransienceTPrime`, `transience_T'_implies_transient_link`, `transience_T'_implies_transient_link_of_nonempty_link`, `transient_link_implies_local_transience`, `theorem_5_5_a_counterexample`, `joint_nonvacuity_witness_triangle` |
| Re-export entrypoint | `../arxiv-2605.21069.lean` | Publicly re-exports all fourteen submodules above |
