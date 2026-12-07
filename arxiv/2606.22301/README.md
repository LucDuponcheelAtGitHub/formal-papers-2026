# Differentiable Conditional Mutual Information for Multi-Terminal Linear Gaussian Wireless Networks

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Tadashi Wadayama and Siqi Na, *Differentiable Conditional Mutual Information for Multi-Terminal Linear Gaussian Wireless Networks* (`arXiv:2606.22301v1`).

## Source & Attribution

- **Title**: *Differentiable Conditional Mutual Information for Multi-Terminal Linear Gaussian Wireless Networks*
- **Author(s)**: Tadashi Wadayama, Siqi Na
- **Copyright**: Copyright © 2026 Tadashi Wadayama, Siqi Na (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.22301 (`arXiv:2606.22301v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

None.

## Scope

The formalization covers every mathematical definition, proposition, remark, example, diagram topology, and appendix derivation in `arXiv:2606.22301v1` using canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:
- Section II (`sec:preliminaries`): topologically ordered linear Gaussian DAG model, multiplicative edge factorizations (`EdgeFactorChain`, `FactorChainSpec`, `ParametricEdgeFactorization`) with shared controllable relay factors, exact probability space `(DAGNoiseSpace, dagMeasure)` and linear structural equations `(1)` (`nodeVec`, mutual independence of `{Z_j}` and `{V_r}`), `K`-recursion (eq. `(4)`), structural-equation global covariance equivalence $(\mathbf{I}-\mathbf{A})^{-1}\mathbf{\Sigma}(\mathbf{I}-\mathbf{A})^{-\mathsf{H}}$, second-moment identity $\mathbb{E}[V_j V_k^{\mathsf{H}}] = \bm{K}_{jk}$ (Remark 1), and Remark 2 block/memory/arithmetic complexity bounds.
- Section III (`sec:cmi`): block extraction (eq. `(6)`), sub-block Schur complements via `Matrix.schurComplement` (eq. `(7)`), Proposition 1 (`prop:cmi_schur`, parts `(a)` and `(b)`, eq. `(8)` — both MMSE residual law/independence and measure-theoretic `condMutualInfoRV` identification via `PaperLib.InformationTheory.Entropy.ComplexGaussianBlock`), $A \leftrightarrow B$ symmetry, ordering invariance, non-negativity, Remark 3 (`rem:cholesky`) Cholesky triangular solve, diagonal-log identity, Hermitian symmetrization, and two-point diagonal jitter stabilization (`stabilizedCondMutualInfo`), and Section III-B (`sec:wirtinger`, Footnote 1) Wirtinger matrix calculus with end-to-end Fréchet differentiability on `DesignParamSpace` and shared fan-out AD aggregation.
- Section IV (`sec:objectives`): general, linear, and regularized proportional-fairness conditional-MI objectives (eqs. `(9)`–`(10)`), general linear-combination conditional-MI constraints and Lagrangian relaxation (eqs. `(11)`–`(12)`), KKT complementary slackness and local KKT stationarity (`IsLocalKKTPoint`, eq. `(13)`), Hilbert/Frobenius/total-power ball Euclidean projections via `Optimization.metricProj` and projected gradient stationarity (eq. `(14)`), and the point-to-point specialization (Remark 4).
- Section V (`sec:experiments`) & Appendices A–C (`app:rate_region_examples`, `app:entropy`, `app:symbolic_dag`): two-user MAC pentagon area formula (Section V-A, Footnote 2), achievable rate-region convexity (eqs. `(15)`–`(16)`), composite sigmoid outage surrogate, $\tau \to 0^+$ pointwise and fading Dominated Convergence limits (eq. `(17)`), conditional differential entropy bridged to `complexLebesgueDiffEntropy` / `multivariateDiffEntropy` and chain rule (Appendix B, eqs. `(18)`–`(20)`), symmetric 3-Schur formula and full 3-way $d$-separation characterization (Appendix C, eq. `(21)`), closed-form rectangular MIMO precoder CMI and Wirtinger gradient (Appendix C, eq. `(22)`), and concrete network DAG instantiations (`sisoGaussianDAG`, Example 1 `macGaussianDAG`, Section V-B `wiretapGaussianDAG`, and the exact 12-node, 19-edge Section V-C / Figure 4(a) `multiHopMACDAG`).

Section V additionally reports floating-point PyTorch simulation trajectories (`complex128`, fixed random seed 7) for the three testbeds; those numerical runtime plots are empirical simulations rather than formal theorems, while the underlying analytic models, topologies, objectives, feasibility projections, and gradient identities are formalized.

## Modules

- [`Papers/arxiv_2606_22301.lean`](Papers/arxiv_2606_22301/): Root module re-exporting all formalization components.
- [`GaussianDAG.lean`](Papers/arxiv_2606_22301/GaussianDAG.lean): Topologically ordered linear Gaussian DAG (`LinearGaussianDAG`), multiplicative edge factorizations (`EdgeFactorChain`, `ParametricEdgeFactorization`), `K`-recursion (`LinearGaussianDAG.kBlock`), global inverse-covariance equivalence, support positive definiteness, and Remark 2 complexity bounds.
- [`ProbabilityModel.lean`](Papers/arxiv_2606_22301/ProbabilityModel.lean): Proper complex Gaussian sample space `(DAGNoiseSpace, dagMeasure)`, linear structural equations `(1)` (`nodeVec`), independence of root inputs and non-root noises, `CN(0, K_V)` and `CN(0, Σ_{S,S})` laws, second-moment identity `E[V_j V_kᴴ] = K_{jk}` (Remark 1), and Proposition 1(a) MMSE residual independence and Schur law.
- [`ConditionalMI.lean`](Papers/arxiv_2606_22301/ConditionalMI.lean): `Matrix.schurComplement`, Proposition 1(b) (`LinearGaussianDAG.condCov`, `LinearGaussianDAG.condMutualInfo`, `condMutualInfoRV_blockVec_eq_ofReal_condMutualInfo`), conditional differential entropy (`condDiffEntropy` bridged to `complexLebesgueDiffEntropy` and `multivariateDiffEntropy`), symmetric 3-Schur formula, symmetry, ordering invariance, non-negativity, full 3-way `d`-separation criterion, and Remark 3 Cholesky solve and two-point jitter stabilization (`stabilizedCondMutualInfo`).
- [`WirtingerCalculus.lean`](Papers/arxiv_2606_22301/WirtingerCalculus.lean): Wirtinger matrix partials, Jacobians, and conjugate-side gradient (`wirtingerConjPartial`, `wirtingerConjDeriv`), `TauCeti` and `PaperLib` bridges, Fréchet derivatives of `det`, `Inv.inv`, and `logDetHPD`, and Wirtinger algebra.
- [`WirtingerGradient.lean`](Papers/arxiv_2606_22301/WirtingerGradient.lean): End-to-end differentiability of `kBlock`, `condCov`, `condDiffEntropy`, and `condMutualInfo`, structured factor specifications (`FactorSpec`, `FactorChainSpec`), global smoothness and `ε → 0⁺` convergence of `stabilizedCondMutualInfo`, shared fan-out AD aggregation (`wirtingerConjDeriv_relayOutgoingFanOut`), and Appendix B `(20)`.
- [`MIMOPrecoder.lean`](Papers/arxiv_2606_22301/MIMOPrecoder.lean): Rectangular MIMO precoder DAG (`mimoPrecoderDAG`), closed-form CMI, exact Wirtinger gradient (Appendix C, equation `(22)`), and concrete non-vacuous rectangular witness.
- [`RateRegionOptimization.lean`](Papers/arxiv_2606_22301/RateRegionOptimization.lean): Conditional-MI and regularized proportional-fairness objectives, linear-combination constraints and Lagrangian relaxation, `Optimization.metricProj` power-ball projections and local KKT stationarity (`IsLocalKKTPoint`), Remark 4, achievable rate regions, composite sigmoid outage surrogate, fading Dominated Convergence `τ → 0⁺` limit, and MAC pentagon/polymatroid theorems.
- [`Examples.lean`](Papers/arxiv_2606_22301/Examples.lean): Concrete SISO witness, two-user MIMO MAC DAG (`ex:mac` and Section V-A), and MIMO wiretap DAG (`sec:exp_secrecy`).
- [`MultiHopMAC.lean`](Papers/arxiv_2606_22301/MultiHopMAC.lean): Exact 12-node, 19-edge multi-hop Gaussian MAC network with 9 shared relay factors (Section V-C and Figure 4(a)).
