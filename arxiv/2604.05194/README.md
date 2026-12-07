# Generalized Saddle-Node Ghosts and Their Composite Structures in Dynamical Systems

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, theorems, counterexamples, and dynamical
systems models in:

> Daniel Koch and Akhilesh P. Nandan, *"Generalized saddle-node ghosts and their composite
> structures in dynamical systems"*, `arXiv:2604.05194v3` (2026).

## Source & Attribution

- **Title**: *Generalized saddle-node ghosts and their composite structures in dynamical systems*
- **Author(s)**: Daniel Koch, Akhilesh P. Nandan
- **Copyright**: Copyright © 2026 Daniel Koch, Akhilesh P. Nandan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.05194 (`arXiv:2604.05194v3`); arXiv nlin.AO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All formalized theorems are proved under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`), with zero `sorry`s and zero custom axioms.
- General reusable foundations on hyperbolic Jacobian spectra and generalized $(j, k)$ saddle-node
  equilibria and ghosts are formalized in `PaperLib.Dynamics.Flow.HyperbolicSpectrum` and
  `PaperLib.Dynamics.Flow.SaddleNodeGhost`.
- The paper's open conjecture on linear eigenvalue sign crossings along $j$ linearly independent
  center directions near an interior $(j, k)$ saddle-node ghost
  (`Dynamics.GhostEigenvalueCrossingConjecture`) is formalized as a `Prop` predicate and passed
  explicitly as a hypothesis in the conditional consequence
  `exists_eigenvalueSignCrossing_of_conjecture`, while being proved unconditionally for both the
  multi-dimensional $(j, k)$ normal form (`multiDimNormalForm_eigenvalueCrossing`) and the coupled
  theta-neuron system (`thetaNeuronFixedKappa_eigenvalueCrossing`).
- Software implementation details of the Python package `PyGhostID` (numerical ODE solvers,
  Latin hypercube sampling, and plotting routines) are outside the mathematical scope of this
  formalization, whereas all underlying mathematical definitions, trajectory detection predicates,
  composite ghost graphs, analytical theorems, counterexamples, and dynamical-system equations are
  formalized.

## Module Structure & Source Correspondence

| Module | Paper Section(s) | Key Formalized Content |
|:--- |:--- |:--- |
| [`Papers.arxiv_2604_05194.NormalForm`](Papers/arxiv_2604_05194/NormalForm.lean) | Section 2.1 | Multi-dimensional $(j, k)$ saddle-node normal form `multiDimNormalForm`; real-analyticity and exact derivatives; $(j, k)$ saddle-node equilibrium at $(0, 0)$ (`multiDimNormalForm_saddleNode`); attracting and non-attracting ghosts (`multiDimNormalForm_ghost`, `multiDimNormalForm_attracting_iff`); unconditional $j$-directional linear eigenvalue crossing (`multiDimNormalForm_eigenvalueCrossing`). |
| [`Papers.arxiv_2604_05194.Framework`](Papers/arxiv_2604_05194/Framework.lean) | Sections 2.1–2.2, Supp. 1.1–1.2, 1.5 (Thm. 1.1) | Hyperbolic equilibrium trichotomy (`hyperbolicEquilibrium_trichotomy`); scalar fold normal form `scalarNormalForm`; hyperbolic neighborhood spectral sign-persistence theorem (`eigenvalues_no_sign_change_near_hyperbolic_equilibrium`); GhostID trajectory diagnostics (`negLogSlowness`, `ExitsBallAfter`, `HasEigenvalueSignCrossingOn`, `GhostIDDetectsOn`, `exists_eigenvalueSignCrossing_of_conjecture`, `ghostIDDetectsOn_scalarNormalForm`, `not_ghostIDDetectsOn_near_hyperbolic_equilibrium`); directed composite ghost transition digraphs (`Digraph (Fin N)`), channels, and cycles (`ghostTransitionGraph`, `ghostTransitionGraph_mono`, `ghostTransitionGraph_directed_and_selfLoop`, `IsGhostChannel`, `IsGhostCycle`, `exists_ghostCycle_of_length_gt`). |
| [`Papers.arxiv_2604_05194.GhostBifurcation`](Papers/arxiv_2604_05194/GhostBifurcation.lean) | Section 2.4.1, Supp. Fig. 9 | Ghost saddle-node bifurcation (`gSN`): parental $(1, 0)$ and $(1, 1)$ saddle-node equilibria (`gSN_parental_saddleNodes`), pre-bifurcation coexistence of a 1D attracting ghost and a $(1, 1)$ non-attracting ghost (`gSN_preBifurcation_two_ghosts`), and branch coalescence into a 2D attracting ghost (`gSN_coalescence_tendsto`). |
| [`Papers.arxiv_2604_05194.CoupledThetaNeurons`](Papers/arxiv_2604_05194/CoupledThetaNeurons.lean) | Section 2.4.1, Supp. 1.6 (Thm. 1.2) | Pulse-coupled theta-neuron ODE (`thetaNeuronField`, `thetaNeuronFixedKappaField`); proof of the type $(2, 0)$ saddle-node equilibrium at the origin for $\kappa > 0$ (`thetaNeuron_type20_saddleNode`); 2D attracting ghost (`thetaNeuronFixedKappa_twoDim_attractingGhost`); unconditional 2D eigenvalue crossing (`thetaNeuronFixedKappa_eigenvalueCrossing`); asymmetric 1D slowness bottlenecks (`thetaNeuronFixedKappa_nullcline_bottlenecks`, `thetaNeuronFixedKappa_asymmetric_slowness_minima`). |
| [`Papers.arxiv_2604_05194.SmoothnessCounterexample`](Papers/arxiv_2604_05194/SmoothnessCounterexample.lean) | Supp. Section 1.7 | Flat $C^\infty$ bump $a(p) = e^{-1/p^2}$ (`ashwinFlatBump`); parameter-dependent $C^\infty$ Jacobian family (`ashwinJacobian`); discontinuous eigenvector flip across $p = 0$ (`ashwin_no_continuous_nonzero_eigenvector`, `ashwin_no_continuous_eigenvector_frame`); explicit $C^\infty$ planar vector field `ashwinVectorField` satisfying (SN2) and (SN3) (`ashwinVectorField_sn2`, `ashwinVectorField_sn3`) while failing `Dynamics.IsSaddleNodeEquilibrium`. |
| [`Papers.arxiv_2604_05194.AppliedModels`](Papers/arxiv_2604_05194/AppliedModels.lean) | Sections 2.3, 2.4.2, 2.4.3 | Bieg et al. coral-macroalgae model (`biegCoralField_extinction_eq`, `biegCoralField_macroalgae_eq`); Hastings et al. predator-prey model and axial hyperbolicity (`hastingsField_axial_hyperbolic`); FitzHugh-Nagumo model (`fitzHughNagumoField_contDiff_omega`, `fitzHughNagumoField_origin_eq`); Wunderling et al. coupled climate tipping elements (`wunderlingTippingField_equilibria_timescale_invariant`, `wunderlingSingleElement_saddleNode_eq`); Hill-equation GRN model (`grnHillField_nonneg_on_zero_coord`, `grnSingleGene_saddleNode`). |
| [`Papers.arxiv_2604_05194.TransientModels`](Papers/arxiv_2604_05194/TransientModels.lean) | Supp. Section 1.4 | EGF-receptor signaling (`egfReceptorField_contDiff_omega`, `egfReceptorField_unitSquare_boundary`); charge-density wave switching (`cdwField_contDiff_omega`, `cdwField_trig_and_eq_iff`, `cdwField_no_eq_of_one_lt_abs`); Farjami 3-gene GRN (`farjamiGRNField_pos_denom_and_boundary`, `farjamiGRNField_symmetric_basal_eq`); May-Leonard heteroclinic saddles (`mayLeonardField_axial_hyperbolic_saddle`); Kuehn slow-fast system (`kuehnSlowFastField_eq_iff`, `kuehnSlowFastField_not_hyperbolic`); Michaelis-Menten kinetics (`michaelisMentenField_origin_hyperbolic`); van der Pol oscillator (`vanDerPolField_origin_trace_det`, `vanDerPolField_origin_hyperbolic`). |
