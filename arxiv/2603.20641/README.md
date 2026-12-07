# Predictability of Observables of Dynamical Systems (`arXiv:2603.20641v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Xinyu Liu and Dongbin Xiu, *Predictability of Observables of Dynamical
Systems* (`arXiv:2603.20641v1`), verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

1. **Trajectory-space uniqueness of delay weight matrices in Theorem 3.8 (Vector discrete delay representation, Section 3.2.2 and Appendix A)**:
   - **Compiled claim**: Theorem 3.8 states that for the linear system $\dot{u}(t) = A u(t)$, $y(t) = B u(t)$ ($A \in \mathbb{R}^{n \times n}$, $B \in \mathbb{R}^{m \times n}$, $m \le n$, full rank) with Krylov stabilization index $r$, for almost all choices of distinct delays $0 \le \tau_1 < \cdots < \tau_{r+1}$, there exist *unique* matrices $W_1, \dots, W_{r+1} \in \mathbb{R}^{m \times m}$ such that every observable trajectory $y \in \mathcal{S}$ satisfies $\dot{y}(t) = \sum_{k=1}^{r+1} W_k y(t - \tau_k)$ for all $t$.
   - **Note**: In Appendix A, the stacked delay vector $(y(t-\tau_1), \dots, y(t-\tau_{r+1}))^\top = M(\tau) Y(t)$ expresses $Y(t) = (y(t), \dot{y}(t), \dots, y^{(r)}(t))^\top \in \mathbb{R}^{m(r+1)}$, which uniquely determines $[W_1 \cdots W_{r+1}] = P_1 M(\tau)^{-1}$ on the full companion state space $\mathbb{R}^{m(r+1)}$ whenever $\det M(\tau) \ne 0$. However, as $u(0)$ varies over $\mathbb{R}^n$, $Y(0) = [B^\top, A^\top B^\top, \dots, (A^\top)^r B^\top]^\top u(0)$ spans a subspace of dimension $\dim \mathcal{V}_r \le n$. Whenever $m > 1$ and $\dim \mathcal{V}_r < m(r + 1)$ (in particular, whenever $m \nmid \dim \mathcal{V}_r$), the delay vectors of observable trajectories lie in a proper subspace of $\mathbb{R}^{m(r+1)}$ of dimension $\dim \mathcal{V}_r < m(r + 1)$, so adding any perturbation $\Delta W$ annihilating that subspace yields distinct weight matrices $W'_k = W_k + \Delta W_k$ realizing the exact same derivative identity on all of $\mathcal{S}$. (In the scalar case $m = 1$ of Theorem 3.6, $\dim \mathcal{V}_r = r + 1 = m(r + 1)$ always holds, so uniqueness on $\mathcal{S}$ is unconditional.)
   - **Counterexample and formalization**: In `Papers/arxiv_2603_20641/DelayRepresentation.lean`, `benchmark_delay_weights_not_unique` exhibits distinct weight families $W \ne W'$ satisfying $\dot{y}(t) = \sum_{k=0}^1 W_k y(t - \tau_k) = \sum_{k=0}^1 W'_k y(t - \tau_k)$ for all $y \in \mathcal{S}$ on the full-rank $n = 3, m = 2$ system (`benchmarkA`, `benchmarkB`, `benchmarkC`, where $r = 1$ and $\dim \mathcal{V}_1 = 3 < 4 = m(r+1)$). `vector_discrete_delay_representation` establishes almost-everywhere existence together with uniqueness of the companion-system weights $[W_1 \cdots W_{r+1}] M(\tau) = P_1$, and `vector_discrete_delay_representation_unique_of_finrank_eq` proves uniqueness on $\mathcal{S}$ under the sharp rank condition $\dim \mathcal{V}_r = m(r + 1)$.
2. **Entrywise signed measure representation in Corollary 3.9 (`vector_continuous_delay_representation`, Section 3.2.2)**:
   - Mathlib's `VectorMeasure.vintegral` integrates functions against a vector measure via scalar multiplication, whereas $\int_0^h d\mu(s)\,y(t-s)$ multiplies a matrix-valued measure $\mu$ by a vector $y(t-s)$. `vector_continuous_delay_representation` therefore packages both the finite atomic matrix-valued measure $\mu$ and its entrywise signed measures $\mu_{ij}$, linked explicitly by $\mu(E)_{ij} = \mu_{ij}(E)$ for all $E, i, j$, so that $\dot{y}_i(t) = \sum_{j=1}^m \int_0^h y_j(t-s)\,d\mu_{ij}(s)$.

## Source & Attribution

- **Title**: *Predictability of Observables of Dynamical Systems*
- **Author(s)**: Xinyu Liu, Dongbin Xiu
- **Copyright**: Copyright © 2026 Xinyu Liu, Dongbin Xiu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.20641 (`arXiv:2603.20641v1`); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Notes

All definitions, lemmas, propositions, theorems, and corollaries in Sections 1–4 and Appendix A of
`arXiv:2603.20641v1` are formalized inside `namespace Papers.arxiv_2603_20641` under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or `sorry`s.

- **Section 1 & Section 2 (`Preliminaries.lean`)**: Autonomous ODE trajectories `IsTrajectory`, the
  four introductory observable maps (`averageObservable`, `componentObservable`,
  `l2NormSqObservable`, `linfNormObservable`), forward-invariant compact sets
  `IsForwardInvariant`, infinite- and finite-horizon history segments (`historyInfty`,
  `historySegment`, `historyContinuousMap`), Definition 2.1 (`admissibleHistoriesInfty`,
  `admissibleHistories`), and a planar harmonic-rotation benchmark on the compact unit disk.
- **Section 3.1 (`LinearClosure.lean`)**: Linear ODE systems `linearVecField` and
  `linearObsMap`, exponential trajectory representation `linearExpTrajectory`, higher-order
  derivative identity `iteratedDeriv_linear_observable` ($y^{(k)}(t) = B A^k u(t)$), observable
  Krylov subspaces `observableKrylov`, Lemma 3.1 (`stabilizationIndex` and uniqueness), Theorem 3.2
  (`minimal_order_closure` and `evalMatrixPoly`), Cayley–Hamilton and full-rank square-$B$
  remarks (Remarks 3.3–3.4: `cayley_hamilton_closure`, `square_invertible_obs_closure`),
  Corollary 3.5 (`deriv_mem_observableTrajectorySpace`), and a full-rank $n = 3, m = 2$ benchmark.
- **Section 3.2 & Appendix A (`DelayRepresentation.lean`)**: Block companion realization
  `blockCompanionMatrix` and delay kernel `delayKernelMatrix`, real-analyticity and
  almost-everywhere non-vanishing of `det (delayEvalMatrix C τ)` (`ae_delayEvalMatrix_det_ne_zero`),
  Theorem 3.8 (`vector_discrete_delay_representation`) and exact uniqueness criterion
  `vector_discrete_delay_representation_unique_of_finrank_eq`, Theorem 3.6
  (`scalar_discrete_delay_representation`), and Corollaries 3.7 & 3.9
  (`scalar_continuous_delay_representation`, `vector_continuous_delay_representation`). See
  `## Formalization Notes` for a note on trajectory-level vs. companion-level weight uniqueness in
  Theorem 3.8 when $m > 1$ and $\dim \mathcal{V}_r < m(r + 1)$.
- **Section 4 (`DiminishingAmbiguity.lean`)**: Right-hand derivatives `rightDeriv`, Lie derivatives
  `lieDeriv`, Definition 4.1 (`IsHistoryDeterministic`), Proposition 4.2
  (`isHistoryDeterministic_of_contDiff`) plus a non-$C^1$ sharpness counterexample, Definition 4.3
  (`HasDiminishingAmbiguityWith`, `HasDiminishingAmbiguity`), Theorem 4.4
  (`exists_observable_dynamics_of_diminishingAmbiguity`), and nonlinear benchmarks on compact
  forward-invariant balls (`dampedCubicSpiralVec` and the global limit-cycle `stuartLandauVec`).

## Module Structure

| Module | Source Section | Main Formalized Results |
|:--- |:--- |:--- |
| `Papers/arxiv_2603_20641/Preliminaries.lean` | Sections 1–2 | Observable examples, `IsTrajectory`, `IsForwardInvariant`, `historySegment`, Definition 2.1 |
| `Papers/arxiv_2603_20641/LinearClosure.lean` | Section 3.1 | `observableKrylov`, Lemma 3.1, Theorem 3.2, Remarks 3.3–3.4, Corollary 3.5 |
| `Papers/arxiv_2603_20641/DelayRepresentation.lean` | Section 3.2, Appendix A | `blockCompanionMatrix`, Theorem 3.6, Corollary 3.7, Theorem 3.8, Corollary 3.9 |
| `Papers/arxiv_2603_20641/DiminishingAmbiguity.lean` | Section 4 | `rightDeriv`, `lieDeriv`, Definition 4.1, Proposition 4.2, Definition 4.3, Theorem 4.4 |
