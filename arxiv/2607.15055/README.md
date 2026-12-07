# Robust Optimal Control of Arbitrarily Switched Systems: A Path-Complete Framework

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, propositions, theorems, corollaries, algorithmic invariants, and benchmark models in Léa Ninite, Adrien Banse, Guillaume O. Berger, and Raphaël M. Jungers, *Robust Optimal Control of Arbitrarily Switched Systems: A Path-Complete Framework* (`arXiv:2607.15055v1`).

## Source & Attribution

- **Title**: *Robust Optimal Control of Arbitrarily Switched Systems: A Path-Complete Framework*
- **Author(s)**: Léa Ninite, Adrien Banse, Guillaume O. Berger, Raphaël M. Jungers
- **Copyright**: Copyright © 2026 Léa Ninite, Adrien Banse, Guillaume O. Berger, Raphaël M. Jungers (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.15055 (`arXiv:2607.15055v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live inside `namespace Papers.arxiv_2607_15055` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Formalized content**: Every compiled definition, proposition, theorem, corollary, graph example, matrix inequality equivalence, alternating optimization descent invariant, stabilizing initialization theorem, complete-graph LMI reformulation, De Bruijn graph construction, degree-2 unit-circle homogeneity reduction, empirical Monte Carlo lower bound, and causal scenario-tree robust MPC terminal-cost recursive decrease theorem in `arXiv:2607.15055v1` (Sections 2–6 and Appendices A–C).
- **Numerical simulation outputs**: Floating-point solver runtimes and empirical trajectory plots produced externally by JuMP/MOSEK in Section 6 are outside the scope of symbolic proof; the exact system matrices, initial conditions, scenario-tree cardinalities, finite-horizon average lower bounds, and theoretical guarantees verified on those benchmarks are formalized.

## Module Structure

- [`Papers/arxiv_2607_15055.lean`](Papers/arxiv_2607_15055/): Root umbrella re-exporting all paper modules.
- [`ProblemAndBellman.lean`](Papers/arxiv_2607_15055/ProblemAndBellman.lean): Discrete-time switched optimal control problem statement (Section 2), closed-loop and optimal value functions (Definitions 1–2), robust Bellman equation (Proposition 1), robust Bellman inequality (Proposition 2), and scalar non-vacuity witness.
- [`PathCompleteGraphs.lean`](Papers/arxiv_2607_15055/PathCompleteGraphs.lean): Path-complete, complete, co-complete, reachability, observer, sink SCC $O^\star(\mathcal{G})$, and primal/dual De Bruijn graphs (Definitions 3–5, Remarks 1–2, Appendix C), plus concrete verifications of Figures 2–4 and 8.
- [`GeneralUpperBounds.lean`](Papers/arxiv_2607_15055/GeneralUpperBounds.lean): Graph-based Bellman inequalities, min-max path-complete value functions and policies, Figure 1 overview construction, Theorem 1 (`upperBound_general`), Corollary 1 (`corollary_complete_case`), Corollary 2 (`corollary_cocomplete_case`), and a non-complete, non-cocomplete witness on Figure 3 / $\mathcal{H}_1$.
- [`LqrSynthesis.lean`](Papers/arxiv_2607_15055/LqrSynthesis.lean): Switched LQR bilinear/polynomial matrix inequalities (Section 5.1, PMI formulation), $P$-step trace-minimization Schur-complement SDP (Section 5.1, $P$-step), $K$-step bisection and Appendix B $3 \times 3$ Schur-complement LMI (Section 5.1, $K$-step; Appendix B), Algorithm 1 alternating optimization monotone trace descent, Appendix A stabilizing initialization, and Section 5.2 complete-graph $4 \times 4$ LMI synthesis.
- [`BenchmarksAndRmpc.lean`](Papers/arxiv_2607_15055/BenchmarksAndRmpc.lean): Synthetic 2D switched benchmark (Section 6.1), degree-2 positive homogeneity and unit-circle reduction (Footnote 4), 3-zone building temperature regulation parameters (Section 6.2), scenario-tree cardinalities, empirical Monte Carlo lower bound ($J^{\mathrm{avg}}_T$), and causal scenario-tree robust MPC recursive optimal cost decrease with single-node SDP and dual De Bruijn terminal costs.
