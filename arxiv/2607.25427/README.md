# Formalization of `arXiv:2607.25427v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zhenning Cai and Quanhui Zhu, *"A General First- and Second-Order Numerical Solver for Non-Markovian Quantum State Diffusion"* (`arXiv:2607.25427v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms.

## Source & Attribution

- **Title**: *A General First- and Second-Order Numerical Solver for Non-Markovian Quantum State Diffusion*
- **Author(s)**: Zhenning Cai, Quanhui Zhu
- **Copyright**: Copyright © 2026 Zhenning Cai, Quanhui Zhu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.25427 (`arXiv:2607.25427v1`); arXiv quant-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Status

All compiled analytical statements, assumptions, consistency theorems, algorithmic updates, diagrammatic examples, combinatorial complexity bounds, and benchmark model constructions from `doc_arxiv.tex` (`arXiv:2607.25427v1`, lines 1–4015) are formalized under standard Lean axioms:

- **Reusable mathematical prerequisites (`PaperLib`)**:
  - `PaperLib/MeasureTheory/Integral/OrderedSimplex.lean`: Bochner integration over open ordered time simplices `Δ_k(t)`, iterated slicing, Leibniz differentiation, Lebesgue volume `t^k / k!`, permutation symmetry, and `removeNth` partition identities.
  - `PaperLib/Analysis/Calculus/VolterraCalculus.lean`: Non-commutative time-ordered operator products `timeOrder` and conjugate-complex Volterra functional differentiation `HasVolterraDerivAt` (uniqueness, linearity, term-by-term series differentiation, and symmetric cube monomials).
- **Analytical Dyson theory and regularity (`Papers/arxiv_2607_25427/`)**:
  - Interaction-picture transformation (Eq. (1.1) ↔ Eq. (2.2)), Dyson series expansion and convergence (Eq. (2.4), Eq. (2.8)), Volterra functional differentiation (Eq. (2.10)), componentwise evolution (Eq. (2.6)), Theorem 2.1 (`thm_solution`), the auxiliary-state ODE (Eq. (3.4)), and Assumption 3.1 (`NmqsdRegularity`, proved from continuity and instantiated on non-commuting spin–boson models).
- **Numerical schemes, consistency, and diagrammatic updates**:
  - **First-order solver**: Full vs. retained distinct-index hierarchy, exact agreement between Algorithm 3.1 (`firstOrderDiagramStep`) and `retainedFirstOrderState`, Appendix C step-2 explicit diagrammatic expansion (`firstOrder_example_step_two`), and Theorem 3.1 (`thm_error_first_order`, $O(\tau)$ retained-memory consistency via Appendix B).
  - **Second-order solver**: Full vs. retained midpoint hierarchy (`distinctSecondOrderFinset`, `retainedSecondOrderFinset`), Strang-splitting half-step propagators, Theorem 3.2 (`thm_second_order_retained_memory_consistency`, $O(\tau^2)$ retained-memory consistency via Appendix D), Algorithm 3.2 (`secondOrderDiagramStep`), and Appendix E step-1 closed-form expansion (`secondOrder_example_step_one`). Note that `secondOrderDiagramStep_eq_retained_on_old` proves exact agreement between Algorithm 3.2 and `retainedSecondOrderState` on every pre-existing configuration `σ' ∈ retainedSecondOrderFinset n` (and specifically `σ' = ∅` via `secondOrderDiagramStep_eq_retained_empty`), while on newly generated configurations containing index `n`, Algorithm 3.2 orders `L_{n+1/2} L_{n+1/2}^†` in Step 3(ii) and omits higher-order self-pairing terms on `n ::ₘ σ'`. Theorem 3.2 establishes the $O(\tau^2)$ consistency bound directly for the retained hierarchy `retainedSecondOrderState` of Eq. (3.30).
- **Truncation, complexity, and physical models**:
  - Section 4 and Table 2 truncation cardinalities and per-step operation bounds (`FirstOrderTruncConfig`, `SecondOrderTruncConfig`, `firstOrderStepCost_*`, `secondOrderStepCost_*`).
  - Section 5 models: observable expectations, $L^2([0, T])$ error metric, spin–boson exponential and Ohmic bath benchmarks, pure-dephasing analytical reference density matrix and Pauli expectations (`pureDephasingDensityMatrix_isDensityMatrix`, `hasDerivAt_pureDephasingDensityMatrix`, `expBathExampleDensityMatrix_isDensityMatrix`, `expBathExample_pauli_expectations`), and the $d$-level tight-binding model (`localizedInitialState_isDensityMatrix`, `symmetricMixedInitialState_isDensityMatrix`, `multilevelExample_properties`). Empirical numerical plots, Monte Carlo trajectory experiments, and runtime benchmarks in Figures 1–8 are outside the scope of formal mathematical theorem proving.

## Module Map

| Module | Source Coverage | Key Declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_2607_25427.lean` | Umbrella export | Re-exports all 13 `Papers.arxiv_2607_25427.*` modules |
| `InteractionPicture.lean` | Section 2.1 (Eq. (1.1) ↔ Eq. (2.2)) | `interactionState`, `interactionOp`, `schrodinger_to_interaction_nmqsd`, `interaction_to_schrodinger_nmqsd` |
| `Pairings.lean` | Section 2.1, Appendix A ($\mathcal{P}_{2m}$) | `Pairing`, `pairingSuccEquiv`, `card_pairing_eq_doubleFactorial`, `pairingBathFactor`, `pairingOpList` |
| `AnalyticalKernel.lean` | Section 2.1, Appendix A (Eq. (2.5) and the cube representation) | `dysonInsertedComponent`, `dysonComponent`, `nmqsdSolution`, `dysonKernel`, `dysonInsertedComponent_eq_cube` |
| `AnalyticalSeries.lean` | Section 2.1 (Eq. (2.4), Eq. (2.8)) | `norm_dysonInsertedComponent_le`, `summable_dysonInsertedComponent`, `summable_dysonComponent`, `nmqsdSolution_eq_compact` |
| `AuxiliaryDefs.lean` | Section 3, Section 3.1 (Assumption 3.1), Appendices B & D | `stochPropOp`, `continuousAuxState`, `NmqsdRegularity`, `tsum_nat_mul_geometric_eq`, `discrete_gronwall_first_order` |
| `VolterraInsertion.lean` | Sections 2.1 & 3.1 (Eq. (2.10), Eq. (3.5)) | `dysonKernel_snoc_self`, `continuousAuxState_snoc_self`, `hasVolterraDerivAt_continuousAuxState`, `IsIteratedVolterraDeriv`, `dysonInsertedComponentInt` |
| `DysonIntegration.lean` | Section 2.1, Appendix A | `dysonIntegrand`, `dysonDecoupled`, `dyson_fubini_eq`, `sum_orderedSimplexIntegral_removeNth_of_integrableOn`, `tendsto_dysonDecoupled_left` |
| `DysonEvolution.lean` | Sections 2.1, 3.1, 5.1, Appendix A (Theorem 2.1) | `hasDerivAt_dysonInsertedComponent`, `thm_solution`, `hasDerivAt_continuousAuxState`, `schrodinger_nmqsdSolution`, `nmqsdRegularity_of_continuousOn`, `spinBoson_noncommuting`, `spinBoson_expBath_nmqsdRegularity`, `spinBoson_ohmicDiscrete_nmqsdRegularity` |
| `FirstOrderScheme.lean` | Section 3.2, Theorem 3.1, Algorithm 3.1, Appendices B & C | `gridTime`, `firstOrderFullMemoryOp`, `retainedFirstOrderState`, `firstOrderDiagramStep`, `retainedFirstOrderState_succ_eq_diagramStep`, `firstOrder_example_step_two`, `thm_error_first_order` |
| `SecondOrderScheme.lean` | Section 3.3, Theorem 3.2, Appendix D | `midpointTime`, `halfStepPropagator`, `retainedSecondOrderState`, `thm_second_order_retained_memory_consistency` |
| `SecondOrderDiagram.lean` | Section 3.3.2, Algorithm 3.2, Appendix E | `secondOrderDiagramStep`, `secondOrderDiagramStep_eq_retained_on_old`, `secondOrder_example_step_one`, `appendixE_ordinaryPairing_term_ne_zero`, `appendixE_mixedPairing_term_ne_zero` |
| `TruncationComplexity.lean` | Section 4, Table 2 | `FirstOrderTruncConfig`, `SecondOrderTruncConfig`, `card_firstOrderTruncConfig_le`, `card_secondOrderTruncConfig_le`, `firstOrderStepCost_trunc_le`, `secondOrderStepCost_trunc_le` |
| `PhysicalModels.lean` | Section 5 (Examples 5.1–5.4) | `observableExpectation`, `l2IntervalError`, `expBathKernel`, `pureDephasingDensityMatrix_isDensityMatrix`, `hasDerivAt_pureDephasingDensityMatrix`, `expBathExample_pauli_expectations`, `ohmicDiscreteKernel`, `tightBindingHamiltonian`, `multilevelExample_properties` |

## Formalization Notes

All analytical theorems, consistency proofs, and Appendix C first-order diagrams match the source preprint (`arXiv:2607.25427v1`, Zhenning Cai and Quanhui Zhu, *A General First- and Second-Order Numerical Solver for Non-Markovian Quantum State Diffusion*) verbatim.

### Appendix E (`doc_arxiv.tex:3587, 3593`): Graphical Omission of Pairings from $\{t_{1/2}, t_{1/2}\}$

- **Statement discrepancy**: In Appendix E (`doc_arxiv.tex:3587, 3593`, `arXiv:2607.25427v1`), the graphical display for the one-step second-order update from $\mathcal{D}_1^{[2]} = \{\emptyset, \{t_{1/2}\}, \{t_{1/2}, t_{1/2}\}\}$ to $\mathcal{D}_2^{[2]}$ omits two pairing contributions originating from the repeated-label state $\psi^{\{t_{1/2}\}, t_{1/2}}$ ($\{t_{1/2}, t_{1/2}\}$) that are prescribed by Algorithm 3.2 (`doc_arxiv.tex:1567-1595`):
  1. **Ordinary pairing onto $\{t_{1/2}\}$ (`doc_arxiv.tex:3587`)**: the graphical display for $|\psi^{\{t_{1/2}\}, \emptyset}_1\rangle$ includes propagation (`nmqsd_second_order-13.pdf`) and the Step-1 self-pairing loop (`nmqsd_second_order-16.pdf`), but omits the Step-3(i) ordinary pairing contribution with $s = t_{1/2}$ from $\{t_{1/2}, t_{1/2}\}$, $U_{3/2}(-\tau^2 \alpha(t_{3/2}, t_{1/2}) L_{3/2}^\dagger U_{3/2} \psi_1^{\{t_{1/2}, t_{1/2}\}})$.
  2. **Mixed insertion–pairing onto $\{t_{1/2}, t_{3/2}\}$ (`doc_arxiv.tex:3593`)**: the graphical display for $|\psi^{\{t_{1/2}, t_{3/2}\}, \emptyset}_1\rangle$ includes only single insertion from $\{t_{1/2}\}$ (`nmqsd_second_order-14.pdf`), omitting the Step-3(ii) mixed insertion–pairing contribution with $s = t_{1/2}$ from $\{t_{1/2}, t_{1/2}\}$, $U_{3/2}(-\tau^2 \alpha(t_{3/2}, t_{1/2}) L_{3/2} L_{3/2}^\dagger U_{3/2} \psi_1^{\{t_{1/2}, t_{1/2}\}})$.
- **Concrete witness**: Instantiating the spin–boson model of Example 5.1 ($H = \frac{1}{2}\sigma_z$, $L = \sqrt{2}\sigma_z$, $\alpha(t, s) = \frac{1}{2}e^{-|t - s|}$, $|\psi_0\rangle = \frac{1 + 2\mathrm{i}}{\sqrt{7}}|\uparrow\rangle + \frac{1 + \mathrm{i}}{\sqrt{7}}|\downarrow\rangle$) on `EuclideanSpace ℂ (Fin 2)` with $z = 0$ and $\tau = 1/10$, both omitted terms are proved strictly nonzero for both the diagrammatic state (`secondOrderDiagramStep` after step $n = 0$) and the retained hierarchy (`retainedSecondOrderState` at $n = 1$):
  - `Papers.arxiv_2607_25427.appendixE_ordinaryPairing_term_ne_zero` (`SecondOrderDiagram.lean`) proves nonvanishing of the omitted Step-3(i) ordinary pairing term onto $\{t_{1/2}\}$.
  - `Papers.arxiv_2607_25427.appendixE_mixedPairing_term_ne_zero` (`SecondOrderDiagram.lean`) proves nonvanishing of the omitted Step-3(ii) mixed insertion–pairing term onto $\{t_{1/2}, t_{3/2}\}$.
  - `Papers.arxiv_2607_25427.appendixE_graphical_omission_ne` (`SecondOrderDiagram.lean`) establishes strict inequality (`≠`) between the full Algorithm 3.2 update `secondOrderDiagramStep` and both incomplete graphical displays in `doc_arxiv.tex:3587, 3593` on the same spin–boson carrier.
- **Sharp repair**: `Papers.arxiv_2607_25427.secondOrder_example_step_one` (`SecondOrderDiagram.lean`) establishes the complete closed-form expansion of Algorithm 3.2 at step $n = 1$ across all eight configurations of $\mathcal{D}_2^{[2]}$, including both pairing contributions from $\{t_{1/2}, t_{1/2}\}$.
