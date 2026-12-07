# Formalization of `arXiv:2608.11141`: *Certificate-based Synthesis of Coordinated Droop Control for Heterogeneous Radial Distribution Networks*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

- Prosumers $\mathcal{N} = \{1, \dots, N\}$ and feeder segments $\mathcal{N}_- = \{0, \dots, N - 1\}$ are indexed uniformly 0-based by `Fin N` (so `i : Fin N` corresponds to customer $i + 1$, feeder segment $i$, and lateral impedance $Z'_i$), while junction flows $(P_0, \dots, P_N)$, $(Q_0, \dots, Q_N)$ and squared feeder voltages $(\hat{v}_0^2, \dots, \hat{v}_N^2)$ are indexed by `Fin (N + 1)`.
- Standing physical model properties stated in Section 2.2 and the Appendix — positive inverter time constants $\tau_i > 0$ and nonnegative passive line resistances and reactances $R_k, X_k, R'_k, X'_k \ge 0$ — are made explicit as hypotheses on the corresponding certificate theorems, and `[NeZero N]` guards worst-case extrema over $\mathcal{N}$ in Corollary 1.

## Source & Attribution

- **Title**: *Certificate-based Synthesis of Coordinated Droop Control for Heterogeneous Radial Distribution Networks*
- **Author(s)**: Georgios Pantazis, Michelle Chong
- **Copyright**: Copyright © 2026 Georgios Pantazis, Michelle Chong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.11141 (`arXiv:2608.11141v2`, submitted 2026-09-21); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2608_11141.lean` and `Papers/arxiv_2608_11141/*.lean`) and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint by translating and formalizing its radial power-flow models, sector-bounded droop laws, ODE differential-inequality and forward-invariance guarantees, voltage certificates, linear-program controller synthesis formulations, sparse-actuation extensions, and benchmark feeder configurations in Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

This directory formalizes the mathematical content of `arXiv:2608.11141` in Lean 4 (`v4.36.0`, `module` system) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero `megatheorem` axioms, and zero open-conjecture hypotheses:

- **Formalized under standard Lean axioms**:
  - Lossless Baran–Wu radial feeder power-flow equations (main feeder impedances $Z_k = R_k + \mathrm{j} X_k$ and lateral customer impedances $Z'_k = R'_k + \mathrm{j} X'_k$), constructive existence and uniqueness of branch power flows and nodal squared voltages, exact algebraic derivation of the compact output equation $y = H q_g + \phi(\rho, q_c) + y_0 \mathbf{1}$, sector-bounded saturated droop laws, exact slope characterization of dead-zone piecewise-affine droop curves, inverter apparent-power headroom bounds, first-order inverter ODE dynamics with variation-of-constants and continuity-free exponential comparison bounds, exogenous disturbance envelopes (Lemma 1), and negative definiteness and invertibility of the reactive-power sensitivity matrix $H$ (Lemma 2) (Section 2, Section 3, Section 4, and Appendix).
  - Two-stage all-time heterogeneous voltage certificates for standard local droop control (Theorem 1), pointwise domination by the homogeneous worst-case certificate and its threshold implication (Corollary 1), uniform-feeder sensitivity structure $2 x \min\{i, j\} + 2 X'_{i-1} \mathbf{1}_{\{i=j\}}$, downstream sensitivity accumulation, and strict conservatism reduction when worst-case nodal quantities occur at distinct buses (Example 1) (Section 3 and Appendix).
  - Virtual droop coordination $q_g = G z + \tilde{q}$ with $\dot{z} = -T^{-1} z + T^{-1} K(y)$, spectral-radius characterization $\varrho(D|F|) < 1$, Neumann-series admissible invariant box radii $(I - D|F|)^{-1}(|z(0)| + D\tilde{\ell})$ and hyperrectangle forward invariance (Lemma 3), preconditioned voltage certificates (Theorem 2), inverse-sensitivity reshaping $G = -\alpha H^{-1}$ eliminating downstream certificate deterioration (Corollary 2), affine feedforward disturbance compensation $\tilde{q}(t) = q_\phi + y_0(t) q_y$, and the reserve-aware feedforward linear program $(\mathrm{P})$ certifying residuals, virtual states, voltages, and inverter reactive-power limits simultaneously (Theorem 3) (Section 4 and Appendix).
  - Rescaled synthesis parameterization $U = G R_z$ preserving communication-mask sparsity and normalized virtual-state envelopes (Lemma 4), diagonal sensitivity shaping $-\overline{\alpha} \odot r_z \le \mathrm{diag}(H U) \le -\underline{\alpha} \odot r_z$, neighborhood voltage envelopes (Lemma 5), spectral-radius-free forward invariance (Lemma 6), linear inverter reserve guarantees (Proposition 1), and the joint controller-and-certificate synthesis linear program $(\widetilde{\mathrm{P}})$ certifying all-time state, inverter, and voltage bounds (Theorem 4) (Sections 5.1 and 5.2).
  - Sparse inverter placement via selection matrices $S_{\mathcal{I}} \in \{0,1\}^{m \times N}$ and sensitivity submatrices $H_{\mathcal{N}\mathcal{I}} = H S_{\mathcal{I}}^\top$, $H_{\mathcal{I}\mathcal{I}} = S_{\mathcal{I}} H S_{\mathcal{I}}^\top$, rectangular non-surjectivity when $m < N$, the sparse synthesis linear program certifying all $N$ monitored buses (recovering $(\widetilde{\mathrm{P}})$ when $m = N$), multi-feeder block-diagonal sensitivity matrices $H = \mathrm{blkdiag}(H_{F_1}, \dots, H_{F_K})$, and the 26-customer 4-feeder SimBench rural network topology with initial 8-inverter and augmented 10-inverter placements (Sections 5.3 and 6.2).
  - Full parameterization and joint verification on the 5-customer European CIGRE residential feeder benchmark (`Tables 1 & 2`, $y_0(t) = 230^2 - (230 + 5\sin t)^2 \in [-2325, 2275]$, $d = 0.2325$, $y_{\max} = 14899.4\,\mathrm{V}^2$, $\alpha = 0.25$), establishing strict certificate hierarchy $b_i < b_i^{\mathrm{het}} < b^{\mathrm{hom}}$ across all five buses together with explicit feasible controllers for $(\mathrm{P})$ and $(\widetilde{\mathrm{P}})$ under nearest-neighbor communication (Section 6.1).
- **Empirical boundary**: Numerical ODE trajectory plots (`Figures 2, 4, 6, 7`) and external empirical CSV load/generation profiles (`LoadProfile.csv`, `RESProfile.csv` referenced in Section 6.2) are computational illustrations rather than deductive theorem claims.

## Module Mapping

| Source Section (`autosam.tex`) | Mathematical Content | Lean Module |
|:--- |:--- |:--- |
| §2.1–§2.2, §3, §4.1, Appendix | Baran–Wu radial DistFlow derivation, $H$ & $\widetilde{H}$, $\phi(\rho,q_c)$, sector-bounded & piecewise-affine droop, ODE exponential bounds & variation of constants, Lemma 1 ($\bar{\phi}_i$), Lemma 2 ($H \prec 0$), affine vertex envelopes | [`RadialModel.lean`](Papers/arxiv_2608_11141/RadialModel.lean) |
| §3 (`\label{thm:heterogeneous-certificate-agent}`, Example 1), Appendix | Theorem 1 two-stage nodal voltage certificates, Corollary 1 homogeneous bound domination, Example 1 uniform-feeder formula, downstream monotonicity & strict heterogeneous tightness | [`HeterogeneousCertificates.lean`](Papers/arxiv_2608_11141/HeterogeneousCertificates.lean) |
| §4.1–§4.2, Appendix | Virtual droop coordination, eigenvalue characterization of $\varrho(D\lvert F\rvert) < 1$, Lemma 3 Neumann box & forward invariance, Theorem 2, Corollary 2 ($G = -\alpha H^{-1}$), affine feedforward LP $(\mathrm{P})$ & Theorem 3 | [`CoordinatedControl.lean`](Papers/arxiv_2608_11141/CoordinatedControl.lean) |
| §5.1–§5.2 | Rescaled variable $U = G R_z$, Lemma 4 sparsity & normalized states, diagonal shaping of $W = H U$, Lemma 5 voltage envelope, Lemma 6 forward invariance, Proposition 1 inverter limits, joint synthesis LP $(\widetilde{\mathrm{P}})$ & Theorem 4 | [`ControllerSynthesis.lean`](Papers/arxiv_2608_11141/ControllerSynthesis.lean) |
| §5.3 & §6.2 | Sparse selection matrix $S_{\mathcal{I}}$, submatrices $H_{\mathcal{N}\mathcal{I}}, H_{\mathcal{I}\mathcal{I}}$, sparse synthesis LP & all-bus certificates, multi-feeder block-diagonal sensitivity & 26-bus 4-feeder SimBench rural topology | [`SparseActuation.lean`](Papers/arxiv_2608_11141/SparseActuation.lean) |
| §6.1 | 5-customer European CIGRE residential feeder benchmark, sinusoidal head-voltage range $[-2325, 2275]$, explicit $(\mathrm{P})$ and $(\widetilde{\mathrm{P}})$ controllers & strict hierarchy $b_i < b_i^{\mathrm{het}} < b^{\mathrm{hom}}$ | [`FeederBenchmarks.lean`](Papers/arxiv_2608_11141/FeederBenchmarks.lean) |
| Top-level umbrella | Re-exports all six modules under `namespace Papers.arxiv_2608_11141` | [`Papers/arxiv_2608_11141.lean`](Papers/arxiv_2608_11141/) |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2608_11141'
lake exe axioms --module 'Papers.arxiv_2608_11141'
```
