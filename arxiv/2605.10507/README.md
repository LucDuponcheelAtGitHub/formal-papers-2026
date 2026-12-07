# Mathematical Analysis and Numerical Methods for the Computation of Transport Coefficients in Molecular Dynamics (`arXiv:2605.10507`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Mathematical analysis and numerical methods for the computation of transport coefficients in molecular dynamics*
- **Author(s)**: Noé Blassel, Louis Carillo, Shiva Darshan, Raphaël Gastaldello, Alessandra Iacobucci, Elisa Marini, Régis Santet, Xiaocheng Shang, Gabriel Stoltz, Urbain Vaes
- **Copyright**: Copyright © 2026 Noé Blassel, Louis Carillo, Shiva Darshan, Raphaël Gastaldello, Alessandra Iacobucci, Elisa Marini, Régis Santet, Xiaocheng Shang, Gabriel Stoltz, Urbain Vaes (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.10507v1 (`arXiv:2605.10507v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This Lean 4 formalization covers the entire compiled mathematical content of `arXiv:2605.10507v1` (`noneq_review.tex`, lines 128–1750, through the end of the document at line 2764), proving every mathematical identity, representation, error bound, and limit theorem under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

All declarations live inside `namespace Papers.arxiv_2605_10507` and build on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (Boltzmann–Gibbs densities on finite-dimensional Euclidean spaces, `TauCeti.Semigroups`, `BoundaryLangevinDiffusion`, `MultiItoProcess`, `DoeblinCLT`, `MultiGirsanov`, and the $p = 4$ Burkholder–Davis–Gundy inequality). Section 7 (`sec:extensions`, lines 1733–1750) and the empirical benchmark figures are qualitative commentary and numerical illustrations without formal theorem statements.

## Module Architecture

| Module | Sections (`noneq_review.tex`) | Principal Contents |
| :--- | :--- | :--- |
| `Papers.arxiv-2605.10507` | Umbrella | Re-exports all formalized modules below |
| `Papers.arxiv-2605.10507.Systems` | §2.1–§2.2 (`L152–273`) | Separable Hamiltonians, canonical ensembles $\nu, \mu$, Gaussian momentum marginal, entropic switch, atom chains, FPUT, rotor, and Lennard–Jones potentials |
| `Papers.arxiv-2605.10507.EquilibriumSampling` | §2.3 (`L275–375`) | Overdamped and underdamped Langevin generators, weighted $L^2$ adjoints and invariance, BAOAB and Euler–Maruyama kernels, $L^2_0(\pi)$ semigroup decay and resolvent |
| `Papers.arxiv-2605.10507.SamplingError` (`Continuous`, `DiscreteAndVR`, `DiscreteVariance`, `VarianceReduction`) | §2.4–§2.5 (`L286, 377–535`) | Continuous/discrete ergodic averages, Itô–Poisson & discrete martingale decompositions, $O(1/T)$ / $O(\Delta t^\alpha)$ biases, Talay–Tubaro expansion, martingale & Doeblin CLTs, $O(\Delta t)$ asymptotic variance comparison, stratification, control variates, preconditioning, importance sampling / ESS, symmetrization |
| `Papers.arxiv-2605.10507.LinearResponse` (`Core`, `STF`) | §3 (`L537–957`) | Perturbed generators $\mathcal{L}_\eta = \mathcal{L}_0 + \eta \widetilde{\mathcal{L}}$ (Table 1), Table 2 conjugate fluxes $S = \widetilde{\mathcal{L}}^\star \mathbf{1}$ by IBP, Green–Kubo resolvent identity, iterated weak expansion, mobility/Einstein relation, STF shear viscosity, atom-chain energy continuity and `BoundaryLangevinDiffusion` |
| `Papers.arxiv-2605.10507.NEMD` (`ErrorAndSynthetic`, `RotorChain`, `ControlAndNorton`) | §4 (`L958–1248`) | NEMD finite-time bias and Itô variance, two-parameter Talay–Tubaro $O(\Delta t^2)$ linear-response bias, synthetic forcing invariance classes, bulk-driven rotor chain, static/ZVP and Grönwall coupled control variates, stochastic Norton dynamics |
| `Papers.arxiv-2605.10507.FluctuationFormulas` (`GreenKuboAndGirsanov`, `ControlAndGirsanov`, `EinsteinAndCLR`, `EinsteinWick`, `EinsteinVariance`, `EinsteinVarianceLimit`, `CLR`) | §5 (`L1250–1602`) | Green–Kubo truncation bias and linear-in-$T$ variance scaling, discrete-time bias, bilinear GK control variates and zero-variance optimality, path-space Girsanov reweighting, generalized Einstein formulas and double-simplex Wick asymptotic variance limit, Table 3 lag weights, centered likelihood ratio (CLR) and uniform-in-time variance bound |
| `Papers.arxiv-2605.10507.TransientMethods` (`TTCF`, `Relaxation`, `Subtraction`) | §6–§7 (`L1604–1750`) | Finite/infinite-horizon TTCF identities, $\eta \to 0$ Green–Kubo recovery, relaxation from perturbed initial laws, underdamped momentum pushforward Radon–Nikodym expansion, uncoupled $O(\eta^{-2})$ and synchronously coupled $O(1)$ variance bounds |
| `Papers.arxiv-2605.10507.Instantiations` | Cross-section | Joint non-degenerate domain witnesses (1D harmonic OU, 3-site `harmonicChainLangevin`, underdamped pushforward, 2-particle STF) and compiling source-errata counterexamples |

## Formalization Notes

Verified mathematical discrepancies in `noneq_review.tex` (`arXiv:2605.10507`), backed by compiling formal counterexamples and proved repairs in Lean 4 under `Papers.arxiv_2605_10507`:

1. **Missing sign in momentum Ornstein–Uhlenbeck adjoint factorization (§2.3, Eq. (17) / `eq:generator_with_adjoints`, L316; also §3.3, L910)**
   - **Printed formula**: $\mathcal{L}_{\mathrm{OU}} = \frac{1}{\beta} \sum_{i=1}^d \partial_{p_i}^\star \partial_{p_i}$ with $\partial_{p_i}^\star = -\partial_{p_i} + \beta (M^{-1} p)_i$ (L318). The same missing minus sign recurs at `noneq_review.tex:910` for the boundary-driven atom chain, which prints $\mathcal{L}_0 = \mathcal{A} + T(\gamma_L \partial_{p_1}^\star \partial_{p_1} + \gamma_R \partial_{p_n}^\star \partial_{p_n})$.
   - **Discrepancy**: Because $\partial_{p_i}^\star = -\partial_{p_i} + \beta (M^{-1} p)_i$, expanding $+\frac{1}{\beta}\sum_{i=1}^d \partial_{p_i}^\star \partial_{p_i}$ yields $+p^\top M^{-1} \nabla_p - \beta^{-1} \Delta_p = -\mathcal{L}_{\mathrm{OU}}$, opposite in sign to the generator $\mathcal{L}_{\mathrm{OU}} = -p^\top M^{-1} \nabla_p + \beta^{-1} \Delta_p$ at L306 (compare the overdamped formula $\mathcal{L}_0 = -\beta^{-1} \sum_{i=1}^d \partial_{q_i}^\star \partial_{q_i}$ at L346); analogously at L910, the dissipative boundary term equals $-T(\gamma_L \partial_{p_1}^\star \partial_{p_1} + \gamma_R \partial_{p_n}^\star \partial_{p_n})$.
   - **Witness & repair**: Proved corrected identity `ouMomentumGenerator_eq_neg_weighted_adjoint` and explicit counterexample `ouMomentumGenerator_literal_eq_eight_counterexample` in `EquilibriumSampling.lean`, and repaired the atom-chain decomposition in `chainFullGen_eq_decomp` in `LinearResponse.lean`.

2. **Exact finite-time variance equality vs. asymptotic variance limit (§2.4.1, L407)**
   - **Printed formula**: $\mathrm{Var}(\widehat{\varphi}_T) = v_\varphi / T$ at finite horizon $T$.
   - **Discrepancy**: For any finite $T > 0$, $\mathrm{Var}(\widehat{\varphi}_T) = v_\varphi / T$ omits boundary and cross terms of order $\mathrm{O}(T^{-3/2})$ and $\mathrm{O}(T^{-2})$. For example, for the stationary 1D Ornstein–Uhlenbeck process with $\varphi(x) = x$, $\mathrm{Var}(\widehat{\varphi}_T) = \frac{2}{T} - \frac{2(1 - e^{-T})}{T^2} < \frac{2}{T} = \frac{v_\varphi}{T}$ for every finite $T > 0$.
   - **Witness & repair**: `ou1D_L407_finite_horizon_var_counterexample` (`Instantiations.lean`); sharp asymptotic limit `tendsto_mul_variance_timeAverageEst` ($\lim_{T \to +\infty} T\,\mathrm{Var}(\widehat{\varphi}_T) = v_\varphi$) in `SamplingError/Continuous.lean`.

3. **Alternating signs and remainder exponent in iterated weak expansion (§3.2, L789 and L794–796)**
   - **Printed formulas**:
     - L789: $\int R\,\mathrm{d}\pi_\eta = \int R\,\mathrm{d}\pi + \eta \int \widetilde{\mathcal{L}} \mathcal{L}_0^{-1} \Pi R\,\mathrm{d}\pi_\eta$.
     - L794–796: $\int R\,\mathrm{d}\pi_\eta = \int R\,\mathrm{d}\pi + \sum_{j=1}^{k-1} \eta^j \int (\widetilde{\mathcal{L}}\mathcal{L}_0^{-1}\Pi)^j R\,\mathrm{d}\pi + \eta^k \int (\widetilde{\mathcal{L}}\mathcal{L}_0^{-1}\Pi)^{k+1} R\,\mathrm{d}\pi_\eta$.
   - **Discrepancy**: Substituting $\varphi = \mathcal{L}_0^{-1} \Pi R$ into $\int (\mathcal{L}_0 + \eta \widetilde{\mathcal{L}})\varphi\,\mathrm{d}\pi_\eta = 0$ yields $\int \Pi R\,\mathrm{d}\pi_\eta = -\eta \int \widetilde{\mathcal{L}}\mathcal{L}_0^{-1} \Pi R\,\mathrm{d}\pi_\eta$, so each power $\eta^j$ carries an alternating sign $(-\eta)^j$ (both at L789 and in L794–796), and the remainder operator power at step $k$ in L796 is $k$ rather than $k + 1$.
   - **Witness & repair**: Counterexamples `ou1D_L789_L794_sign_counterexample` (false on $R(q) = q$ for $\pi_\eta = \mathcal{N}(\eta, 1)$) and `ou1D_L796_remainder_counterexample` (false at $k = 2$ on $R(q) = q^2 - 1$) in `Instantiations.lean`; sharp identities `weakExpansion_one_step` and `weakExpansion_iterated` in `LinearResponse/Core.lean`.

4. **Factor of $1/2$ discrepancy in boundary-driven atom-chain Green–Kubo formula (§3.3, Eq. (51) / `eq:thercond_GK`, L948)**
   - **Printed formula**: $\kappa_n = \lim_{\Delta T \to 0} \mathbb{E}_{\mu_{T_L, T_R}}[J_n] / \Delta T$ (L942) alongside $\kappa_n = \int_0^{+\infty} \mathbb{E}_\mu[J_n(q_t, p_t) S(q_0, p_0)]\,\mathrm{d}t$ (L948) with $S$ computed from $\mathcal{L} = \mathcal{L}_0 + \frac{\Delta T}{2} \widetilde{\mathcal{L}}$ (L908).
   - **Discrepancy**: Because the generator expansion parameter in L908 is $\eta = \Delta T / 2$, the linear-response/Green–Kubo identity (`eq:linear_response`, L636) gives $\lim_{\eta \to 0} \mathbb{E}_{\mu_\eta}[J_n] / \eta = \int_0^{+\infty} \mathbb{E}_\mu[J_n(q_t, p_t) S(q_0, p_0)]\,\mathrm{d}t$, which equals $2 \kappa_n$ rather than $\kappa_n$ (equivalently $\kappa_n = \frac{1}{2} \int_0^{+\infty} \mathbb{E}_\mu[J_n(t) S(0)]\,\mathrm{d}t$; compare L949's overall $(n - 1)^{-1} T^{-2}$ normalization).
   - **Witness & repair**: Proved relation `thermalConductivity_eq_half_linearResponse` (`LinearResponse.lean`) and explicit witness `atomChain_L948_half_factor_counterexample` (`Instantiations.lean`).

5. **Stray diffusion coefficient in NEMD Itô–Poisson identity and stray `2 =` in asymptotic variance (§4.1, L1016 and L1020)**
   - **Printed formulas**:
     - L1016: $\widehat{\alpha}_{\eta,t} - \eta^{-1} \int R\,\mathrm{d}\pi_\eta = \frac{\mathscr{R}_\eta(x_0^\eta) - \mathscr{R}_\eta(x_t^\eta)}{\eta t} + \frac{\sqrt{2\gamma}}{\eta t \sqrt{\beta}} \int_0^t \nabla \mathscr{R}_\eta(x_s^\eta)^\top \sigma_\eta(x_s^\eta)\,\mathrm{d}W_s$.
     - L1020: $v_{R,\eta} = 2 = \int \nabla \mathscr{R}_\eta^\top \sigma_\eta \sigma_\eta^\top \nabla \mathscr{R}_\eta\,\mathrm{d}\pi_\eta = 2 \int R \mathscr{R}_\eta\,\mathrm{d}\pi_\eta$.
   - **Discrepancy**: In general SDE notation $\mathrm{d}x_t^\eta = b_\eta(x_t^\eta)\,\mathrm{d}t + \sigma_\eta(x_t^\eta)\,\mathrm{d}W_t$ (compare `eq:formal SDE` at L282 and `eq:Ito_time_averages` at L399), $\sigma_\eta$ already absorbs the noise amplitude $\sqrt{2\gamma/\beta}$ in the momentum components, so L1016 double-counts $\sqrt{2\gamma/\beta}$ (failing whenever $2\gamma \neq \beta$). At L1020, `2 =` is a stray typographical token before the integral (compare L409 and L413).
   - **Witness & repair**: Proved `nemdItoPoissonRemainder_ae_eq`, `nemdAsymptoticVar_eq_integral_sqNorm`, and explicit counterexample `nemdItoPoisson_strayFactor_counterexample` in `NEMD/ErrorAndSynthetic.lean`.

6. **Temperature factor in bulk-driven rotor-chain Green–Kubo comparison (§4.2, Eq. (64) / `eq:alpha_bulk_driven`, L1108–1110)**
   - **Printed formulas**: $\alpha_{n,\mathrm{bulk}} = \frac{2}{T^2(N-1)} \int_0^{+\infty} \mathbb{E}_\pi[R(t) R(0)]\,\mathrm{d}t$ (L1108) and $\alpha_{n,\mathrm{bulk}} = 2 \kappa_n$ (L1110), plotted against simulations at $T = 0.3$ (L1118).
   - **Discrepancy**: By integration by parts against the canonical measure $\mu \propto e^{-H/T}$, the conjugate response of the bulk forcing (`eq:bulk_forcing_chain`) is $S_{\mathrm{bulk}} = \frac{2}{(N - 1)T} J_n$ (power $T^{-1}$, not $T^{-2}$), so Green–Kubo gives $\alpha_{n,\mathrm{bulk}} = \frac{2}{(N - 1)T} \int_0^{+\infty} \mathbb{E}_\pi[J_n(t) J_n(0)]\,\mathrm{d}t = 2 T \kappa_n$ (matching $2 \kappa_n$ only at $T = 1$, and differing by a factor $T = 0.3$ in the $T = 0.3$ numerical experiment at L1118).
   - **Witness & repair**: Proved exact conjugate `integral_rotorBulkPerturbation_canonicalPhase`, Green–Kubo identity `rotorBulkGreenKubo_eq`, and explicit witness `rotorBulkGreenKubo_discrepancy_at_pointThree` at $N = 20, T = 0.3$ in `NEMD/RotorChain.lean`.

7. **Missing derivative operator in combined bulk-thermostat extra generator (§4.2, L1114)**
   - **Printed formula**: $\mathcal{L}_{\mathrm{extra}} = -T \sum_{i=2}^{N-1} \partial_{p_i}^\star \partial_{p_i} = \sum_{i=2}^N (-p_i \partial_{p_i} + T \partial_{p_i}^\star)$.
   - **Discrepancy**: In addition to the upper summation bound typo ($N$ vs. $N - 1$), expanding $-T \partial_{p_i}^\star \partial_{p_i}$ with $\partial_{p_i}^\star = -\partial_{p_i} + T^{-1} p_i$ gives $-p_i \partial_{p_i} + T \partial_{p_i}^2 = -p_i \partial_{p_i} + T \partial_{p_i}(\partial_{p_i})$, whereas the printed right-hand side writes $T \partial_{p_i}^\star$ instead of $T \partial_{p_i}^2$, failing $\mathcal{L}_{\mathrm{extra}}^\star \mathbf{1} = 0$.
   - **Witness & repair**: Proved `integral_rotorExtraThermostat_canonicalPhase_eq_zero` and explicit counterexample `rotorExtraThermostat_literal_counterexample` in `NEMD/RotorChain.lean`.

### Minor Notational & Indexing Notes (Non-Substantive)

* **L220**: Uses uppercase $V$ instead of the elementary pair potential $v$ from L216 in the site energy $e_i$.
* **L902**: Sums the atom-chain Hamiltonian generator $\mathcal{A}$ up to $n + 1$ rather than $n$.
* **L1353**: Under the paper's stated order-$a$ assumption on the discretized invariant measure $\pi_{\Delta t} = \pi + \mathrm{O}(\Delta t^a)$ (L1343), `eq:time_step_green_kubo` at L1349–1353 holds as stated (`discrete_greenKubo_expansion_order_a` in `FluctuationFormulas/ControlAndGirsanov.lean`).
* **L1433–1436 & L1477**: Uses $N$ in place of $K$ for the trajectory count summation index.
* **L1630–1635**: Uses $t$ both for the upper integration limit and as the bound dummy integration variable inside $\int_0^t \langle S, e^{t \mathcal{L}_\eta} R \rangle\,\mathrm{d}t$.
