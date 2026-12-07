# Discontinuity of the Vlasov--Poisson Flow in $L_x^p L_v^\infty$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ke Chen, In-Jee Jeong, Quoc-Hung Nguyen, and Sangwook Tae,
*Discontinuity of the Vlasov--Poisson Flow in $L_x^p L_v^\infty$*
([`arXiv:2609.20682v1`](https://arxiv.org/abs/2609.20682), 2026-09-17).

## Scope

All definitions, lemmas, propositions, and theorems in this formalization are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero
custom axioms.

- **Unconditional results proved in full**:
  - Phase-space formulation on $\mathbb{R}_x^d \times \mathbb{R}_v^d$, the mixed Lebesgue space
    $X_p = L_x^p L_v^\infty$ ($1 \le p < \infty$), admissible data
    $\mathcal{D} = \{g \in C_c^\infty(\mathbb{R}^{2d}) : g \ge 0\}$, the Newtonian electric field
    $E(t, x) = \sigma \nabla_x \Delta_x^{-1} \rho_f(t, x)$, classical Vlasov--Poisson solutions,
    and Liouville conservation laws (Section 2).
  - **Lemma 4** (`field_bound_L1_Linfty`): Coulomb-field interpolation estimate
    $\|E(t)\|_{L_x^\infty} \le C_d \|\rho_f(t)\|_{L_x^1}^{1/d} \|\rho_f(t)\|_{L_x^\infty}^{1 - 1/d}$.
  - **Lemma 5** (`characteristics_estimates`): velocity-support bootstrap and backward-characteristic
    deviation bounds $|X(0; t, x, v) - (x - t v)| \le \frac{1}{2} t^2 \|E\|_{L_{t,x}^\infty}$.
  - **Proposition 6** (`packet_solution_inflation`): spatial-lattice packet construction
    $f_0^{h,r}(x, v) = a_{h,r}(x)\psi(v) \in \mathcal{D}$, initial $X_p$ and $L^1_{x,v}$ decay
    estimates, and nonlinear characteristic plateau inflation $\|f^{h,r}(h)\|_{X_p} \ge 1$.
  - **Corollary 7** (`free_transport_fixed_time_discontinuous_at_zero`,
    `free_transport_trajectory_discontinuous_at_zero`): unconditional discontinuity at zero of
    the linear free-transport semigroup $U(t) g(x, v) = g(x - t v, v)$ in $X_p$ and
    $L^\infty([0, T]; X_p)$.
  - **Section 3.3 results**: invariance of the reversed mixed norm $L_v^\infty L_x^p$ under free
    transport (`vLInftyXLpNorm_kineticStream`), endpoint $p = \infty$ preservation
    (`endpoint_LInfty_eq_initial`), uniform phase-space $L^q_{x,v}$ decay
    (`eLpNorm_rpow_le_integral_of_classicalSol`), vanishing of the weighted velocity envelopes
    $G_0, G_\theta$ (`packetDatum_nguyenEnvelopes_tendsto_zero`), and the uniform output upper
    bound (`packet_solution_xLpVInftyNorm_le`).
- **Conditional scope for Theorems 1 and 2 (Remark 3)**:
  - Global classical existence and uniqueness for the $d$-dimensional Vlasov--Poisson Cauchy
    problem ($1 \le d \le 3$) with smooth compactly supported nonnegative initial data is cited by
    the authors from Ukai--Okabe (1978), Pfaffelmoser (1992), Schaeffer (1991), and Horst
    (1981--1982). Because global classical Cauchy well-posedness for Vlasov--Poisson is not yet
    formalized in the upstream libraries, Theorems 1 and 2 are proved for every classical
    Vlasov--Poisson solution trajectory and every classical solution operator $S_t$ or
    $\mathcal{S}_T$ defined on $\mathcal{D}$ (`norm_inflation_sequence`,
    `trajectory_solution_map_discontinuous_at_zero`, `fixed_time_inflation_sequence`,
    `fixed_time_solution_map_discontinuous_at_zero`), matching Remark 3 of the paper.

## Module Structure

| Paper Section / Result | Lean Module | Key Declarations |
| --- | --- | --- |
| Root export | [`Papers/arxiv_2609_20682.lean`](Papers/arxiv_2609_20682/) | Re-exports all four submodules |
| Section 2 (Setup & Conservation) | [`Defs.lean`](Papers/arxiv_2609_20682/Defs.lean) | `PhaseSpace`, `xLpVInftyNorm`, `unitCube`, `IsAdmissibleDatum`, `spatialDensity`, `IsVlasovPoissonClassicalSol`, `integral_eq_of_classicalSol`, `eLpNorm_eq_of_classicalSol` |
| Section 2 (Lemma 4 & Lemma 5) | [`CharacteristicEstimates.lean`](Papers/arxiv_2609_20682/CharacteristicEstimates.lean) | `field_bound_L1_Linfty`, `characteristics_estimates` |
| Section 3.1 (Proposition 6) | [`PacketConstruction.lean`](Papers/arxiv_2609_20682/PacketConstruction.lean) | `gridLattice`, `nearestGridPoint`, `targetVelocity`, `packetSpatialProfile`, `packetDatum`, `packetDatum_integral_le`, `packetDatum_xLpVInftyNorm_le`, `packet_solution_inflation` |
| Sections 3.2--3.3 (Theorems 1--2, Remark 3, Corollary 7, Endpoints) | [`DiscontinuityAndEndpoints.lean`](Papers/arxiv_2609_20682/DiscontinuityAndEndpoints.lean) | `norm_inflation_sequence`, `trajectory_solution_map_discontinuous_at_zero`, `fixed_time_inflation_sequence`, `fixed_time_solution_map_discontinuous_at_zero`, `free_transport_fixed_time_discontinuous_at_zero`, `free_transport_trajectory_discontinuous_at_zero`, `vLInftyXLpNorm_kineticStream`, `endpoint_LInfty_eq_initial`, `eLpNorm_rpow_le_integral_of_classicalSol`, `packetDatum_nguyenEnvelopes_tendsto_zero`, `packet_solution_xLpVInftyNorm_le` |

## Source & Attribution

- **Title**: *Discontinuity of the Vlasov--Poisson Flow in $L_x^pL_v^\infty$*
- **Author(s)**: Ke Chen, In-Jee Jeong, Quoc-Hung Nguyen, Sangwook Tae
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain
  Dedication.
- **Source**: <https://arxiv.org/abs/2609.20682> (`arXiv:2609.20682v1`, `math.AP`, 2026-09-17)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication
  (<https://creativecommons.org/publicdomain/zero/1.0/>, legal code:
  <https://creativecommons.org/publicdomain/zero/1.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of
  CC0 1.0; see <https://creativecommons.org/publicdomain/zero/1.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  file are an AI-generated mathematical formalization adapted from the source
  preprint. No endorsement by or affiliation with the original authors or copyright holders is
  implied.
