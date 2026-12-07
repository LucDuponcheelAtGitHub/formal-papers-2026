# Formalization of `arXiv:2607.16800v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in *Identity-Paired Progressive Depth Training:
When Trainability Persists Beyond Expressibility* by Athanasios Hadjidimoulas, Tirthak Patel,
and Anastasios Kyrillidis (`arXiv:2607.16800v2`).

## Formalization Notes

This file records mathematical discrepancies found in the compiled source
`IP-PDT_new.tex` (`arXiv:2607.16800v2`) during Lean 4
formalization, together with verified counterexamples and adjusted formulations proved under standard
Lean axioms.

### 1. Layer-1 Bloch-Sphere Gauge Nullspace on Unreduced $\mathbb{R}^{3nD}$ (Assumptions 4.6 & 4.11, Theorems 4.7 & 4.12)

- **Source location**: `IP-PDT_new.tex:1519-1554`,
  `IP-PDT_new.tex:1719-1752`,
  `IP-PDT_new.tex:3321-3535`, and
  `IP-PDT_new.tex:3568-3966` in
  `arXiv:2607.16800v2`.
- **Note**: Assumptions 4.6 and 4.11 posit strict positive-definiteness of the depth-$D$
  Hessian ($\nabla^2_{\boldsymbol{\theta}\boldsymbol{\theta}} E_D(\boldsymbol{\theta}_D^\star)
  \succeq \mu \mathbf{I}$ with $\mu > 0$, respectively $\mu_D$-strong convexity on a convex
  neighborhood $\mathcal{N}_D$) directly on the full unreduced parameter space
  $\mathbb{R}^{3nD}$ (`Papers.arxiv_2607_16800.FlatSEParams n D`) of the single-entangler (SE)
  ansatz. However, layer $1$ acts on the fixed reference state $|0\rangle^{\otimes n}$ via the
  three-angle Euler rotation $\mathbf{R}^{\mathrm{fwd}}(\alpha, \beta, \gamma) =
  \mathbf{R}_Y(\alpha)\mathbf{R}_Z(\beta)\mathbf{R}_X(\gamma)$ on each qubit, while the
  resulting projective single-qubit state (its Bloch vector on $S^2$, modulo global phase that
  cancels in $\langle \psi | \mathbf{H} | \psi \rangle$) has only two real degrees of freedom per
  qubit. Consequently, for **every** $n \ge 1$, $D \ge 1$, Hermitian Hamiltonian $\mathbf{H}$,
  entangler $\mathbf{U}_{\mathrm{ent}}$, and stationary point $\boldsymbol{\theta}^\star \in
  \mathbb{R}^{3nD}$ of $E_D$, the Hessian $\nabla^2 E_D(\boldsymbol{\theta}^\star)$ has a nonzero
  null vector $w \neq 0$ with $\langle \nabla^2 E_D(\boldsymbol{\theta}^\star) w, w \rangle = 0$.
  Hence neither Assumption 4.6 nor Assumption 4.11 can be satisfied on the unreduced parameter
  space $\mathbb{R}^{3nD}$.
- **Verified counterexamples (standard Lean axioms)**:
  - `Papers.arxiv_2607_16800.exists_hessian_null_vector_flatSEEnergy`
    (`Papers/arxiv_2607_16800/QuantumContinuation.lean`): constructs an explicit nonzero Hessian
    null vector $w \in \mathbb{R}^{3nD}$ at every stationary point of `flatSEEnergy H U_ent D`
    for all $n \ge 1$, $D \ge 1$, Hermitian `H`, and arbitrary `U_ent`.
  - `Papers.arxiv_2607_16800.not_isNondegenerateLocalMin_flatSEEnergy`
    (`Papers/arxiv_2607_16800/QuantumContinuation.lean`): proves that no point of unreduced
    `FlatSEParams n D` ($n, D \ge 1$) satisfies `IsNondegenerateLocalMin (flatSEEnergy H U_ent D)`.
  - `Papers.arxiv_2607_16800.not_strongConvexOn_nhds_flatSEEnergy`
    (`Papers/arxiv_2607_16800/QuantumContinuation.lean`): proves that `flatSEEnergy H U_ent D`
    ($n, D \ge 1$) is not $\mu_D$-strongly convex ($\mu_D > 0$) on any neighborhood of any local
    minimizer.
  - `Papers.arxiv_2607_16800.twoQubit_unreduced_gauge_counterexample`
    (`Papers/arxiv_2607_16800/QuantumContinuation.lean`): exhibits an explicit two-qubit ($n = 2$,
    $D = 1$) global minimizer $\boldsymbol{\theta}^\star$ for the Hermitian Pauli-$Z$ Hamiltonian
    $\mathbf{Z}_1 + \mathbf{Z}_2$ and cyclic CNOT ring $\mathbf{U}_{\mathrm{ent}}$ (achieving the
    ground-state energy $-2$), showing that Assumptions 4.6 and 4.11 both fail there on unreduced
    `FlatSEParams 2 1`.
- **Adjusted formulation and downstream verification**:
  The abstract continuation theorem (`local_continuation_ift` in `LocalContinuation.lean`) and
  basin-preservation theorem (`basin_preservation_and_linear_convergence` in
  `BasinPreservation.lean`) hold verbatim on any finite-dimensional real inner product space $E$.
  For the quantum SE circuit, passing to a gauge-fixed continuous linear parameter slice
  $\iota : E \to_L \mathbb{R}^{3nD}$ (`seSliceEnergy`, `seSliceHomotopyEnergy`,
  `seJitterSliceEnergy`) quotients out the Bloch-sphere gauge fiber while retaining the exact SE
  circuit energy, homotopy generator, and perturbation bounds. All downstream quantum theorems are
  proved on arbitrary continuous linear parameter slices (`se_local_continuation` in
  `QuantumContinuation.lean`; `se_basin_preservation` and `se_basin_fidelity_convergence` in
  `BasinPreservation.lean`) and instantiated non-vacuously on concrete two-qubit VQE circuits
  (`exists_se_local_continuation_witness` and `exists_se_basin_preservation_witness`).

### 2. Sign in Clifford Axis Conjugation $\mathbf{R}_X(\pi/2)\mathbf{Z}\mathbf{R}_X(\pi/2)^\dagger$ (Appendix A.1)

- **Source location**: `IP-PDT_new.tex:2687-2696` (, inside the proof of Lemma A.1
  ) in `arXiv:2607.16800v2`.
- **Note**: The proof sets $\mathbf{S} = \mathbf{R}_X(\pi/2)$ and asserts
  $\mathbf{S}\mathbf{Z}\mathbf{S}^\dagger = \mathbf{Y}$ and hence
  $\mathbf{S}\mathbf{R}_Z(\xi)\mathbf{S}^\dagger = \mathbf{R}_Y(\xi)$ for all $\xi \in \mathbb{R}$.
  Under the paper's convention $\mathbf{R}_\sigma(\theta) = \exp(-i\frac{\theta}{2}\sigma)$
  (`IP-PDT_new.tex:327-330`), one instead has
  $\mathbf{R}_X(\pi/2)\mathbf{Z}\mathbf{R}_X(\pi/2)^\dagger = -\mathbf{Y} \ne \mathbf{Y}$ and
  $\mathbf{R}_X(\pi/2)\mathbf{R}_Z(\pi)\mathbf{R}_X(\pi/2)^\dagger = \mathbf{R}_Y(-\pi) = i\mathbf{Y}
  \ne -i\mathbf{Y} = \mathbf{R}_Y(\pi)$.
- **Counterexample (standard Lean axioms)**:
  - `Papers.arxiv_2607_16800.rotX_pi_div_two_conj_pauliZ_counterexample`
    (`Papers/arxiv_2607_16800/SingleQubitGates.lean`): proves
    $\mathbf{R}_X(\pi/2)\mathbf{Z}\mathbf{R}_X(\pi/2)^\dagger = -\mathbf{Y}$,
    $\mathbf{R}_X(\pi/2)\mathbf{Z}\mathbf{R}_X(\pi/2)^\dagger \ne \mathbf{Y}$, and
    $\mathbf{R}_X(\pi/2)\mathbf{R}_Z(\pi)\mathbf{R}_X(\pi/2)^\dagger \ne \mathbf{R}_Y(\pi)$.
- **Adjusted formulation and downstream verification**:
  Taking $\mathbf{S} = \mathbf{R}_X(-\pi/2)$ yields
  $\mathbf{R}_X(-\pi/2)\mathbf{Z}\mathbf{R}_X(-\pi/2)^\dagger = \mathbf{Y}$
  (`rotX_neg_pi_div_two_mul_pauliZ_mul_conjTranspose`) and
  $\mathbf{R}_X(-\pi/2)\mathbf{R}_Z(\xi)\mathbf{R}_X(\pi/2) = \mathbf{R}_Y(\xi)$ for all $\xi$
  (`rotX_neg_pi_div_two_mul_rotZ_mul_rotX_pi_div_two`). Lemma A.1 (`rotFwd_surjective`,
  `rotInv_surjective`) holds unmodified.

## Source & Attribution

- **Title**: *Identity-Paired Progressive Depth Training: When Trainability Persists Beyond Expressibility*
- **Author(s)**: Athanasios Hadjidimoulas, Tirthak Patel, Anastasios Kyrillidis
- **Copyright**: Copyright © 2026 Athanasios Hadjidimoulas, Tirthak Patel, Anastasios Kyrillidis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.16800 (`arXiv:2607.16800v2`); arXiv quant-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Discrepancies

- **Namespace**: All declarations live in `namespace Papers.arxiv_2607_16800` and are exported
  through `Papers/arxiv_2607_16800.lean`.
- **Coverage**: All compiled mathematical definitions, lemmas, propositions, theorems,
  corollaries, analytical proof appendices (Sections 2–4 and Appendices A–B of
  `IP-PDT_new.tex`), and resource gate-count identities are
  formalized. Section 5 (*Experiments*, `sec:experiments`) and Section 6 (*Conclusion*,
  `sec:conclusion`) report empirical numerical VQE benchmarks and plots, which are outside the
  deductive mathematical theory.
- **Repairable source discrepancies (see `## Formalization Notes`)**:
  1. Assumptions 4.6 and 4.11 in `arXiv:2607.16800v2` state Hessian strict positive-definiteness
     and local strong convexity on the unreduced parameter space $\mathbb{R}^{3nD}$, where layer-1
     Bloch-sphere gauge redundancy produces a nonzero Hessian null vector at every stationary point
     for all $n, D \ge 1$. Both the obstruction (`exists_hessian_null_vector_flatSEEnergy`,
     `not_isNondegenerateLocalMin_flatSEEnergy`, `not_strongConvexOn_nhds_flatSEEnergy`,
     `twoQubit_unreduced_gauge_counterexample`) and the sharp gauge-fixed linear-slice repair
     (`se_local_continuation`, `se_basin_preservation`, `se_basin_fidelity_convergence`, together
     with non-vacuous two-qubit quantum VQE witnesses) are proved in full.
  2. Appendix A.1 (`IP-PDT_new.tex:2687-2696`, ) writes
     $\mathbf{S}\mathbf{Z}\mathbf{S}^\dagger = \mathbf{Y}$ with $\mathbf{S} = \mathbf{R}_X(\pi/2)$,
     whereas $\mathbf{R}_X(\pi/2)\mathbf{Z}\mathbf{R}_X(\pi/2)^\dagger = -\mathbf{Y}$; the exact
     disproof (`rotX_pi_div_two_conj_pauliZ_counterexample`) and sign-repaired conjugation
     (`rotX_neg_pi_div_two_mul_pauliZ_mul_conjTranspose`,
     `rotX_neg_pi_div_two_mul_rotZ_mul_rotX_pi_div_two`) are proved in `SingleQubitGates.lean`.

## Module Architecture

| Module | Source Sections | Key Formalized Content |
| --- | --- | --- |
| `PauliRotations.lean` | Sec. 2 (`eq:pauli_rot`–`lem:single_qubit_inv`) | Single-qubit Pauli matrices, $\exp(-i\frac{\theta}{2}\sigma)$ equivalence, forward/inverse Euler rotations, Lemma 2.1. |
| `SingleQubitGates.lean` | App. A.1 (`lem:su2_cover`) | Clifford axis conjugations, commutator generation of $\mathrm{SU}(2)$, $ZYZ$/$YZY$/$YZX$/$XZY$ surjectivity onto $\mathrm{SU}(2)$. |
| `MultiQubitSystem.lean` | Sec. 2, Sec. 3.3 (`prop:block_inv`) | $n$-qubit states/matrices, tensor mixed-product property, cyclic forward/reverse CNOT rings, rotation layers, Rayleigh–Ritz VQE energy bounds. |
| `CircuitArchitecture.lean` | Sec. 3 (`prop:ip_cancel`, `def:id_pair`, `def:jitter`, `tab:gate_counts`, `eq:cost_*`) | HEA blocks/circuits, reverse blocks, CNOT cancellation, SE circuit, identity pairing, zero-shock embedding, jitter expansion, gate-count identities. |
| `ReachableSaturation.lean` | Sec. 4.1–4.2 (`lem:factor`, `thm:saturation`, `def:iep`, `prop:nested`, `cor:energy_monotone`) | State factorization, depth-2 saturation, general non-normalizing unitary separation, CNOT ring separation ($n \ge 2$), $\pi/8$ and SWAP witnesses, IEP, nested sets, compact attainment of $E_D^\star$. |
| `TwoLayerGenerator.lean` | App. A.2, App. B.2 (`eq:W_tensor_app`, `eq:W_global_exp`) | Spectral-norm invariance, single-qubit wire embeddings, closed-form Hermitian matrix-logarithm generator $\mathbf{G}(\boldsymbol{\phi})$. |
| `HomotopyEnergy.lean` | Sec. 4.2, App. A.2, App. B.2 (`eq:homotopy`, `eq:perturb`, `eq:Gj_norm_half`) | First-order Pauli expansion and quadratic remainder of $\mathbf{G}(\boldsymbol{\phi})$, homotopy energy interpolation, Heisenberg mean-value perturbation bounds. |
| `HomotopyPerturbation.lean` | App. A.3 (`app:grad_hess`, `eq:dpsi_bound`–`eq:hess_op_bound`) | Flattened $\mathbb{R}^{3nD}$ parameter space, $C^\infty$ smoothness, uniform Euclidean gradient and Hessian perturbation bounds. |
| `LocalContinuation.lean` | Sec. 4.2, App. B.3 (`ass:nondegen`, `thm:continuation`, `app:continuation_complete`) | Nondegenerate local minima, coercive operator inversion, second-order sufficiency, five-step IFT continuation with global uniqueness, initial velocity, Weyl persistence, linear slices. |
| `QuantumContinuation.lean` | Sec. 4.2, App. B.3 (`thm:continuation`, `eq:curve_deriv`, `eq:lambda_deriv_app`) | Commutator force $i[\mathbf{G},\mathbf{H}]$, quantum SE continuation theorem, two-qubit witness, unreduced $\mathbb{R}^{3nD}$ gauge-nullspace obstruction and counterexample. |
| `MonotoneAcceptance.lean` | Sec. 3.5 (`alg:ippdt`), Sec. 4.2.1 (`thm:monotone`), App. A.4 (`prop:finite_shots`), App. B.4 | Exact acceptance and multi-stage monotonicity, shot-noisy confidence-margin acceptance, probability-measure single-stage and $K$-stage union bounds, two-qubit Ising-CNOT witness. |
| `SpectralGapFidelity.lean` | Sec. 4.4 (`thm:gap_fidelity`, `eq:sandwich`, `eq:fidelity_convergence`, `rem:reachability`), App. B.7 | Pure-state overlap fidelity, two-sided spectral-gap sandwich, energy-to-fidelity certificate, reachability residual, uniform expressibility ceiling, Pauli-$Z$ and Bell witnesses. |
| `BasinPreservation.lean` | Sec. 4.3–4.4 (`ass:local_reg`, `thm:basin`, `eq:linear_rate`, `eq:T_step_convergence`), App. B.5–B.6 | Subset-localized $L$-smoothness and $\mu$-strong convexity, Hessian sandwich, sharp local PL inequality, five-step basin preservation and linear GD convergence, quantum SE specialization, end-to-end fidelity bound, two-qubit witness. |

## Paper-to-Lean Correspondence

| Paper Item (`IP-PDT_new.tex`, `arXiv:2607.16800v2`) | Lean Declaration(s) |
| --- | --- |
| Lemma 2.1 (`lem:single_qubit_inv`, L372) | `rotFwd_mul_rotInv`, `rotInv_mul_rotFwd` (`PauliRotations.lean`) |
| Proposition 3.1 (`prop:ip_cancel`, L646) | `heaRevBlock_mul_heaBlock`, `heaRevBlock_mul_heaBlock_general` (`CircuitArchitecture.lean`) |
| Definition 3.2 (`def:id_pair`, L800) | `IsIdentityPair`, `seLayer_succ_mul_seLayer_of_isIdentityPair` (`CircuitArchitecture.lean`) |
| Proposition 3.3 (`prop:block_inv`, L810) | `rotFwdLayer_mul_rotInvLayer`, `rotInvLayer_mul_rotFwdLayer` (`MultiQubitSystem.lean`) |
| Definition 3.4 (`def:jitter`, L855) | `jitterExpand`, `seEnergy_jitterExpand_zero` (`CircuitArchitecture.lean`) |
| Algorithm 1 (`alg:ippdt`, L970) | `progressiveDepthParams`, `progressiveDepthRun`, `gradTrajectory` (`MonotoneAcceptance.lean`, `BasinPreservation.lean`) |
| Section 3.6 Gate Counts (`tab:gate_counts`, `eq:cost_*`, L1014–1043) | `gate_count_identities`, `se_lt_hea_gates`, `three_stage_cumulative_gate_counts` (`CircuitArchitecture.lean`) |
| Lemma 4.1 (`lem:factor`, L1095) | `state_factorization`, `seCircuit_eq_tensorProd_mul_ent_mul_tensorProd` (`ReachableSaturation.lean`) |
| Theorem 4.2 (`thm:saturation`, L1161) | `reachableSet_one_subset_two`, `reachableSet_eq_two_of_two_le`, `reachableSet_one_ssubset_two_of_not_normalizesLocalSU2`, `reachableSet_cnotRing_one_ssubset_two`, `piEightTargetState_mem_reachableSet_two`, `piEightTargetState_notMem_reachableSet_one`, `reachableSet_swapGate_one_eq_two` (`ReachableSaturation.lean`) |
| Definition 4.3 (`def:iep`, L1375) | `HasIdentityEmbedding`, `hasIdentityEmbedding_seCircuit` (`ReachableSaturation.lean`) |
| Proposition 4.4 (`prop:nested`, L1388) | `reachableSet_subset_add_two` (`ReachableSaturation.lean`) |
| Corollary 4.5 (`cor:energy_monotone`, L1447) | `optimalEnergy_add_two_le`, `exists_seEnergy_eq_optimalEnergy`, `optimalEnergy_eq_two_of_two_le` (`ReachableSaturation.lean`) |
| Assumption 4.6 (`ass:nondegen`, L1519) | `IsNondegenerateLocalMin` (`LocalContinuation.lean`); unreduced obstruction `not_isNondegenerateLocalMin_flatSEEnergy` (`QuantumContinuation.lean`) |
| Theorem 4.7 (`thm:continuation`, L1525) & App. B.3 (`app:continuation_complete`, L3321) | `local_continuation_ift` (`LocalContinuation.lean`), `se_local_continuation`, `exists_se_local_continuation_witness` (`QuantumContinuation.lean`) |
| Perturbation Bounds & Gaussian Expectation (`eq:perturb`, L1604–1632; App. A.2–A.3, L2750–3067) | `norm_exp_conj_sub_le`, `abs_seEnergy_jitterExpand_sub_le_expanded`, `abs_seEnergy_jitterExpand_sub_le_global`, `expected_abs_seEnergy_jitterExpand_sub_le_gaussian` (`HomotopyEnergy.lean`), `norm_flatSEGrad_add_sub_le`, `norm_flatSEHess_add_sub_le`, `norm_flatSEGrad_twoLayerUnitary_sub_le` (`HomotopyPerturbation.lean`) |
| Theorem 4.9 (`thm:monotone`, L1641) & App. B.4 (`app:monotone_extended`, L3537) | `seEnergy_acceptStep_le`, `antitone_progressiveDepthRun`, `seEnergy_progressiveDepthParams_le_of_le` (`MonotoneAcceptance.lean`) |
| Assumption 4.11 (`ass:local_reg`, L1719) & App. B.5 (`app:pl_motivation`, L3568) | `HasLipschitzGradOn`, `strongConvexOn_and_hasLipschitzGradOn_of_hessian_bounds`, `polyak_lojasiewicz_of_strongConvexOn_on` (`BasinPreservation.lean`); unreduced obstruction `not_strongConvexOn_nhds_flatSEEnergy` (`QuantumContinuation.lean`) |
| Theorem 4.12 (`thm:basin`, L1730) & App. B.6 (`app:basin_complete`, L3623) | `basin_preservation_and_linear_convergence`, `se_basin_preservation`, `exists_se_basin_preservation_witness` (`BasinPreservation.lean`) |
| Theorem 4.16 (`thm:gap_fidelity`, L1894), `eq:fidelity_convergence`, Remark 4.17 (`rem:reachability`, L1937) & App. B.7 | `spectral_gap_energy_sandwich`, `spectral_gap_fidelity_sandwich`, `stateFidelity_ge_of_energy_suboptimality`, `se_fidelity_convergence`, `expressibility_ceiling_of_notMem_reachableSet_two` (`SpectralGapFidelity.lean`), `se_basin_fidelity_convergence` (`BasinPreservation.lean`) |
| Appendix A.1 Lemma A.1 (`lem:su2_cover`, L2653) | `zyz_surjective`, `yzy_surjective`, `rotFwd_surjective`, `rotInv_surjective`, `range_rotFwd_eq_specialUnitaryGroup`, `range_rotInv_eq_specialUnitaryGroup`, `rotX_pi_div_two_conj_pauliZ_counterexample` (`SingleQubitGates.lean`) |
| Appendix A.4 Proposition A.2 (`prop:finite_shots`, L3076) | `seEnergy_noisyAcceptStep_le_of_ci`, `prob_seEnergy_noisyAcceptStep_le`, `prob_noisyProgressiveDepthParams_monotone`, `prob_noisyProgressiveDepthParams_monotone_of_tot`, `exists_twoQubit_noisyAcceptStep_strict_decrease` (`MonotoneAcceptance.lean`) |

## Build

```bash
lake build
```
