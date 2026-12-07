# Analytic Bootstrap Solution for Quantum Mechanics on a Circle (`arXiv:2610.36031v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of David Berenstein and Upamanyu Moitra, *Analytic Bootstrap Solution for Quantum Mechanics on a Circle* (`arXiv:2610.36031v1`, `qmc_draft_v1.tex`).

## Formalization Notes

The notes below record the exact typographical statement discrepancies encountered in the compiled LaTeX source `qmc_draft_v1.tex` (`arXiv:2610.36031v1`), together with their repairs and compiling counterexamples on genuine circle eigenstates.

1. **Section 2, Eq. (5): sign discrepancy in mode anticommutator.**
   - **Compiled source statement**: From `0 = \langle [\hat{H}, \exp(\mathrm{i} n \theta)] \rangle_E` (Eq. (4)), the source writes
     \[
       \langle n \tilde{p} \exp(\mathrm{i} n \theta) - n \exp(\mathrm{i} n \theta) \tilde{p} \rangle = 0.
     \]
   - **Discrepancy and repair**: Expanding `[-\tfrac{1}{2} \mathcal{D}_\theta^2, e^{\mathrm{i} n \theta}] = \tfrac{1}{2} [ \tilde{p}^2, e^{\mathrm{i} n \theta} ]` gives `+\frac{n}{2}(\tilde{p} e^{\mathrm{i} n \theta} + e^{\mathrm{i} n \theta} \tilde{p})`, so the vanishing stationary expectation has a **plus** sign (anticommutator):
     \[
       \langle n \tilde{p} \exp(\mathrm{i} n \theta) + n \exp(\mathrm{i} n \theta) \tilde{p} \rangle = 0,
     \]
     formalized in `Papers.arxiv_2610_36031.CircleSchrodinger.expectation_kinMomentum_anticomm_exp_eq_zero` (with the operator identity formalized in `schrodingerOp_comm_exp`). Meanwhile, the minus-sign commutator evaluates to `n \langle [\tilde{p}, e^{\mathrm{i} n \theta}] \rangle = n^2 t_n` (`kinMomentum_comm_exp_expectation`).
   - **Genuine-carrier counterexample**: `Papers.arxiv_2610_36031.CircleSchrodinger.exists_counterexample_eq_prob_cons` constructs a normalized cosine-potential eigenstate (`\lambda > 0`, `a \in (-1/2, 1/2)` with `2a \notin \mathbb{Z}`, `E = 1/32`, `J > 0`, `t_1 \neq 0`) for which the `n = 1` integral of the minus-sign expression equals `t_1 \neq 0`.

2. **Appendix, Eq. (24): omitted current factor `J` and `-π` basepoint subtraction.**
   - **Compiled source statement**: For the phase `W(\theta)` reconstructed via `W(\theta) + a(\theta + \pi) = \int_{-\pi}^{\theta} \frac{J}{\mu(t)} \, \mathrm{d}t` (Eq. (10)) using the inverse-density Fourier expansion `1/\mu(\theta) = \sum_{n \in \mathbb{Z}} b_n e^{\mathrm{i} n \theta}`, the source writes
     \[
       W(\theta) = (J b_0 - a)(\theta + \pi) + 2 \sum_{n=1}^{\infty} \frac{b_n}{n} \sin(n\theta).
     \]
   - **Discrepancy and repair**: Integrating `W'(t) + a = J / \mu(t) = J b_0 + 2 J \sum_{n=1}^{\infty} b_n \cos(n t)` over `[-\pi, \theta]` (with `b_{-n} = b_n \in \mathbb{R}` for even `\mu` and `\sin(n(-\pi)) = 0`) yields
     \[
       W(\theta) - W(-\pi) = (J b_0 - a)(\theta + \pi) + 2 J \sum_{n=1}^{\infty} \frac{b_n}{n} \sin(n\theta),
     \]
     including both the `-W(-\pi)` basepoint term (vanishing under the anchor `W(-\pi) = 0`) and the overall factor `J` multiplying the sine series, formalized in `Papers.arxiv_2610_36031.CircleSchrodinger.phase_sub_eq_sine_tsum`.
   - **Genuine-carrier counterexample**: `Papers.arxiv_2610_36031.CircleSchrodinger.exists_counterexample_eq_sinedormula` constructs a normalized cosine-potential eigenstate (`\lambda > 0`, `a \in (-1/2, 1/2)` with `2a \notin \mathbb{Z}`, `E = 1/32`, `0 < J < 1`, anchored `W(-\pi) = 0`, and global polar form `\psi = R e^{\mathrm{i} W}`) together with an interior angle `\theta_0 \in (-\pi, \pi)` at which `W(\theta_0)` strictly differs from the unscaled right-hand side of Eq. (24).

## Source & Attribution

- **Title**: *Analytic Bootstrap Solution for Quantum Mechanics on a Circle*
- **Author(s)**: David Berenstein, Upamanyu Moitra
- **Copyright**: Copyright © 2026 David Berenstein, Upamanyu Moitra (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.36031 (`arXiv:2610.36031v1`); arXiv hep-th (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical scope**: All mathematical definitions, symmetry arguments, operator commutator identities, moment and momentum recursions, polar/Ermakov–Pinney/Hellmann–Feynman dispersion relations, Toeplitz positivity and separation of degenerate `|E, ±a⟩` states, Fourier measure and inverse-measure reconstructions, Floquet band admissibility (`|Δ(E)| < 2 ↔ J^2 > 0`), Pincherle continued-fraction convergence and converse theory, polydisc complex analyticity in `(λ, E)`, and the joint intended-domain bootstrap solution for `V(θ) = -2 λ cos θ` are formalized, including exact repairs and genuine-carrier counterexamples for the two typographical discrepancies documented in `## Formalization Notes`.
- **Scoped boundaries**:
  - As in the paper (Section 2, Eq. (17) and surrounding discussion), the `(2k + 1)`-term moment recurrence, `2k`-dimensional centered linear solution space, and `(k + 1)`-parameter even determination are proved for arbitrary finite trigonometric cosine potentials `V(θ) = ∑_{s=1}^k 2 c_s cos(s θ)` (`k ≥ 1`), whereas the explicit continued-fraction, Pincherle convergence, complex-analyticity, and `O(λ^n)` scaling theory is developed for the `k = 1` cosine potential `V(θ) = -2 λ cos θ` (Section 3); the paper's prose remark referencing de Bruin's generalized continued fractions for higher `k > 1` potentials is not carried out in the source and is not formalized.
  - Empirical numerical evaluations, plots (`Bootstrap_Plots.pdf`, Figures 1–3), and the companion Python/Jupyter notebook (`anc/Analytic_Bootstrap.ipynb`) are outside the Lean theorem scope, while the underlying mathematical identities they rely on (`J^2 > 0` admissibility, Toeplitz convolution for `1 / μ`, inverse Hellmann–Feynman dispersion, and Brillouin-zone holonomy folding) are formalized.

## Architecture & Module Map

### Reusable Foundation (`PaperLib`)

- [`PaperLib/Algebra/LinearRecurrence/ThreeTermDichotomy.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Algebra/LinearRecurrence/ThreeTermDichotomy.lean) — paper-independent non-autonomous three-term linear recurrence library: `LinearRecurrence.IsThreeTermRec`, `LinearRecurrence.IsShiftedRec`, shift equivalence, Casoratian product evolution, sharp dominant/minimal branch dichotomy, geometric and super-exponential decay under diagonal dominance `2 ‖a n‖ + 2 ≤ ‖b n‖`, and Casoratian exclusion of two minimal solutions.
- [`PaperLib/Algebra/ContinuedFractions/Pincherle.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Algebra/ContinuedFractions/Pincherle.lean) — paper-independent continued-fraction library: `GenContFract.IsNonTerminating`, `GenContFract.backwardEval`, general-field equivalence between backward finite evaluation and `GenContFract.convs` / `GenContFract.convs'`, continuant recurrences and fundamental representation, forward and converse **Pincherle's theorem**, diagonal-dominance convergence and minimality (`GenContFract.tendsto_convs_of_minimal_branch`, `GenContFract.minimal_of_tendsto_convs_diag_dom`), and golden-ratio positive and sharpness witnesses.

### Paper Modules (`Papers.arxiv_2610_36031.CircleSchrodinger`)

1. [`Papers/arxiv_2610_36031.lean`](Papers/arxiv_2610_36031/) — root umbrella importing all nine paper modules.
2. [`CircleSchrodinger.lean`](Papers/arxiv_2610_36031/CircleSchrodinger.lean) — circle Schrödinger operator `schrodingerOp`, covariant derivative `covDeriv`, kinetic momentum `kinMomentum`, finite trigonometric potential `trigCosPotential`, formal self-adjointness (`expectation_commutator_eq_zero`), time-reversal / spatial parity / `PT` symmetry via `TauCeti.scalarWronskian`, moment parity `t_{-n} = t_n`, and `2 n ⟨e^{i n θ} p̃⟩ = -n^2 t_n`.
3. [`CircleCurrentAndDispersion.lean`](Papers/arxiv_2610_36031/CircleCurrentAndDispersion.lean) — stationary probability current `probCurrent`, `∂_θ J = 0`, `⟨p̃⟩ = 2π J`, polar decomposition, odd centered phase symmetry, winding quantization, Ermakov–Pinney amplitude ODE (`ODE.IsErmakovSol`), differential `J^2` formula, Hellmann–Feynman dispersion `dE/da = 2π J` (`hasDerivAt_energy_eq_two_pi_mul_current`) and inverse `da/dE = 1 / (2π J)`, and Wronskian nodelessness for `J ≠ 0`.
4. [`MomentRecursion.lean`](Papers/arxiv_2610_36031/MomentRecursion.lean) — commutator `[Ĥ, e^{i n θ} p̃]`, `(2k + 1)`-term moment recurrence `IsTrigRecurrenceSol`, `2k`-dimensional centered linear isomorphism `trigRecurrenceEquiv`, `(k + 1)`-parameter even determination `evenTrigRecurrence_eq_of_init_eq`, and boundary non-injectivity on `{0, 1, 2, 3}` for `k = 2`.
5. [`MomentumBootstrap.lean`](Papers/arxiv_2610_36031/MomentumBootstrap.lean) — higher-order `C^m` eigenstate smoothness (`IsCircleEigenstate.contDiff_add_two`), canonical vs. kinetic commutator insensitivity (`[f(θ), p] = [f(θ), p̃]`), repaired anticommutator identity `⟨n p̃ e^{i n θ} + n e^{i n θ} p̃⟩ = 0`, iterated momentum reduction `kinMomentumIter` proving all `⟨e^{i n θ} p̃^m⟩` are determined by `(t_n, ⟨p̃⟩)`, `(k + 1)`-dimensional even linear isomorphism `evenTrigRecurrenceEquiv`, and integrated inverse dispersion `holonomy_sub_eq_integral_inv_current`.
6. [`FourierMeasureAndPhase.lean`](Papers/arxiv_2610_36031/FourierMeasureAndPhase.lean) — Toeplitz moment quadratic-form positivity (`Matrix.toeplitz`), invariance of `μ` and `t_n` vs. `⟨p̃⟩` separation for mixtures of `|E, a⟩` and `|E, -a⟩`, polar momentum identities, Fourier series reconstruction of `μ(θ)` (`probDensity_eq_cosine_tsum`), Parseval quadratic series for `(2π J)^2` (`trigCosPotential_current_sq_eq_even_tsum`), Brillouin-zone holonomy folding `Int.fract a` (`holonomy_mod_one_eq_integral_inv_probDensity`), inverse-density Fourier moments `invDensityMoment` (`b_n`), dual Toeplitz convolution (`hasSum_even_toeplitz_invDensityMoment`), and repaired sine-series phase formula (`phase_sub_eq_sine_tsum`).
7. [`CosinePotential.lean`](Papers/arxiv_2610_36031/CosinePotential.lean) — specialization `cosinePotential lam` (`V(θ) = -2 λ cos θ`), three-term moment and ratio recurrences (`IsCosineMomentRec`, `cosineRatio_recurrence`), Miller's backward algorithm (`millerRatio_zero_eq_convs`), eventual diagonal dominance, super-exponential decay, forward and converse Pincherle theorems for `cosineContFract`, uniqueness of bounded even solutions, and eigenstate convergence `convs → fourierMoment ψ 1`.
8. [`CosineAnalyticity.lean`](Papers/arxiv_2610_36031/CosineAnalyticity.lean) — non-resonance characterization `n^2 ≠ 8 E₀` (`cosineCFDen_ne_zero_iff`), polydisc uniform convergence and joint complex analyticity (`AnalyticAt ℂ`) of `cosineBootstrapMomentOne`, `cosineBootstrapMoment`, and `cosineBootstrapCurrentSq`, linear response `∂_λ t_1(0, E₀) = 4 / (1 - 8 E₀)`, and `‖t_n‖ ≤ (C ‖λ‖)^n` perturbation scaling.
9. [`FloquetBandAdmissibility.lean`](Papers/arxiv_2610_36031/FloquetBandAdmissibility.lean) — circle Hill discriminant `circleHillDiscriminant` via `TauCeti.hillDiscriminant`, band admissibility equivalences (`|Δ(E)| < 2 ↔ ∃ a ψ, IsNormalizedCircleEigenstate V a E ψ ∧ J^2 > 0`), smooth global polar lift (`exists_polar_lift_of_current_ne_zero`), free-particle check `Δ(1 / 32) = 0`, continuity in `(c, E)`, and non-degenerate cosine Bloch witness `exists_cosine_bloch_witness`.
10. [`CosineCurrent.lean`](Papers/arxiv_2610_36031/CosineCurrent.lean) — unilateral convergent series for `(2π J)^2` (`cosinePotential_normalized_current_sq_eq_tsum`), polydisc bridge unifying differential eigenstates with the complex-analytic bootstrap (`exists_polydisc_eigenstate_eq_cosineBootstrap`), joint intended-domain existence theorem at `E = 1 / 32` (`exists_joint_cosine_bootstrap_solution`), and genuine-carrier counterexamples (`exists_counterexample_eq_prob_cons`, `exists_counterexample_eq_sinedormula`).
