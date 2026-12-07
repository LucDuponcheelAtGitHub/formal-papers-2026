# Secure RIS-Aided Multicasting: Globally Optimal Beam Management and Discrete-Phase RIS Configuration (`arXiv:2609.21723v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the system model, mixed-integer nonlinear program (MINLP) $\mathcal{P}$, exact mixed-integer quadratically constrained program (MIQCP) reformulation $\mathcal{P}'$ (Propositions 1–4), and global optimality equivalence from Luis F. Abanto-Leon and Setareh Maghsudi, *"Secure RIS-Aided Multicasting: Globally Optimal Beam Management and Discrete-Phase RIS Configuration"* (`arXiv:2609.21723v1`).

## Formalization Notes

None.

All mathematical propositions (Propositions 1–4) and the feasibility and global optimality equivalence between the original MINLP $\mathcal{P}$ and the reformulated MIQCP $\mathcal{P}'$ in `arXiv:2609.21723v1` hold as stated under the paper's standing assumptions (`SystemParams.WellPosed`). Minor typographical label/index slips in the preprint text (writing $\mathrm{D}_5 \Leftrightarrow \mathrm{E}_1$ instead of $\mathrm{D}_4 \Leftrightarrow \mathrm{E}_1$ in the display of Proposition 2, and indexing $\widebar{\mathbf{Y}} = [\mathbf{Y}_{1,1}, \dots, \mathbf{Y}_{M,M}]$ in Section III-E while $\mathrm{G}_4$–$\mathrm{G}_7$ specify $m' > m$) do not affect the mathematical statements or proofs.

## Source & Attribution

- **Title**: *Secure RIS-Aided Multicasting: Globally Optimal Beam Management and Discrete-Phase RIS Configuration*
- **Author(s)**: Luis F. Abanto-Leon, Setareh Maghsudi
- **Copyright**: Copyright © 2026 Luis F. Abanto-Leon, Setareh Maghsudi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.21723 (`arXiv:2609.21723v1`); DOI: https://doi.org/10.1109/TVT.2026.3697584; arXiv eess.SP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- [`Papers/arxiv-2609.21723.lean`](Papers/arxiv_2609_21723/): Umbrella module re-exporting all submodules below.
- [`SystemModel.lean`](Papers/arxiv_2609_21723/SystemModel.lean): Section II physical parameters (`SystemParams`, `SystemParams.WellPosed`), binary beam selection (`ConstraintC1`, `ConstraintC2`, `activeBeam`), discrete RIS phase shifts (`phaseAtom`, `discretePhaseVec`, `ConstraintC3`), legitimate-user and collusive-eavesdropper SNRs (`userSNR`, `eaveSNR`, `wiretapSNR`, `ConstraintC4`), Rician LoS/NLoS steering-vector channel definitions (`losDirection`, `steeringVector`, `ricianChannelMatrix`, `ricianChannelVector`), and original MINLP $\mathcal{P}$ (`FeasibleP`, `IsGlobalOptimalP`).
- [`Reformulation.lean`](Papers/arxiv_2609_21723/Reformulation.lean): Section III and Appendix transformations:
  - `proposition1` (`Proposition 1`): Epigraph and per-eavesdropper decomposition (`ConstraintD1`–`ConstraintD4`) of `wiretapSNR sys Ω ≤ μ`.
  - `proposition2` (`Proposition 2`): Big-$M$ decoupling (`ConstraintE1`) of `ConstraintD4` via the Cauchy–Schwarz bound `norm_conjTranspose_eaveChannelVec_mulVec_le` and constant `bigMConst`.
  - `proposition3` (`Proposition 3`): One-hot binary encoding (`ConstraintF1`–`ConstraintF3`) of the discrete RIS phase constraint `ConstraintC3`.
  - `proposition4` (`Proposition 4`): Exact outer-product lifting (`ConstraintG1`–`ConstraintG7`) of `ConstraintC4` via `binary_matrix_eq_outer_of_marginals` and `quadFormHermitian_outer_eq_norm_sq`.
  - Reformulated MIQCP $\mathcal{P}'$ (`DecisionVarsP'`, `objectiveP'`, `FeasibleP'`, `IsGlobalOptimalP'`).
- [`GlobalOptimality.lean`](Papers/arxiv_2609_21723/GlobalOptimality.lean): Section III-E equivalence theorems:
  - `feasibleP'_implies_feasibleP`, `feasibleP_lifts_to_feasibleP'`, `feasible_epigraph_equiv`, and `feasibleP_iff_exists_feasibleP'`.
  - `globalOptimalP_lifts_to_globalOptimalP'`, `globalOptimalP'_projects_to_globalOptimalP`, and `optimal_values_eq`.
  - `nonvacuous_miqcp_instance`: Concrete non-degenerate multicast instance (`K = N = M = U = E = Q = 2`) verifying joint satisfiability of `SystemParams.WellPosed` and global optimality of $\mathcal{P}'$.

## Scope

All declarations and proofs are verified in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Section IV numerical simulation plots and solver runtime benchmarks are empirical evaluations outside the scope of formal theorem proving.
