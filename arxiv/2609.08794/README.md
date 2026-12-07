# MA(1) Processes with Laplace Innovations Conditioned to Stay Positive

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Frank Aurzada and Virginia Worf, *"MA(1) processes with Laplace innovations conditioned to stay positive"* (`arXiv:2609.08794`). Every result in the compiled source (`Laplace.tex`) is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axiomatized theorems or open-conjecture assumptions.

## Source & Attribution

- **Title**: *MA(1) processes with Laplace innovations conditioned to stay positive*
- **Author(s)**: Frank Aurzada, Virginia Worf
- **Copyright**: Copyright © 2026 Frank Aurzada, Virginia Worf (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.08794v1 (`arXiv:2609.08794v1`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** None (all cited preliminary results from Aurzada–Raschel `arXiv:2512.14152` are proved directly from first principles).

## Formalized Scope

All definitions, lemmas, propositions, theorems, corollaries, and boundary-case analyses from `arXiv:2609.08794` are proved under standard Lean axioms:

- **Conditioned Markov chain framework (Section 2.1)**: asymmetric Laplace innovations (`laplaceDensity`, `laplaceLaw`), MA(1) pair Markov chain (`ma1Pair`, `ma1ChainLawStarted`, `ma1ChainLaw`), persistence probabilities and generating functions (`persistenceProbStarted`, `persistenceProb`, `persistenceGF`, `persistenceGFUncond`), uniform upper bounds, right/left eigenfunction equations, Doob $h$-transform reduced kernels (`reducedLimKernel`, `reducedLimKernelOn`), convergence of conditioned finite-dimensional distributions (`HasLimitingCondChain`), simple-pole power-series asymptotics, and positive-resolvent uniqueness of invariant probability measures.
- **$q$-Special and $q$-trigonometric foundations (Section 2.2)**: $q$-exponential $e_\theta(z)$, $q$-sine and $q$-cosine $\sin_\theta, \cos_\theta$, $q$-tangent and $\arctan_\theta$, shifted series $\sin_\theta(z, y), \cos_\theta(z, y)$, residue decompositions, analyticity/entireness, zero separation, and $\theta \leftrightarrow \theta^{-1}$ inversion symmetries.
- **Positive decoupling parameter $\theta > 0$ (Sections 3.1–3.4)**:
  - **Regime (i) ($0 < \theta < 1$, $\xi \in [0, 1)$, $\Omega = \mathbb{R}$)**: explicit generating functions, sharp persistence asymptotics, right eigenfunction $h_{\theta, \xi}$ with $\lambda = (1 - \xi)(1 - \theta)$, limiting Doob Markov chain (Theorem 1.1(i)), and unique stationary AR(1) law $(1 - \theta)\sum_{k=0}^\infty \theta^k E_{k+1}$ (Theorem 1.2(i)).
  - **Regime (ii) ($\theta > 1$, $\xi \in (0, 1]$, $\Omega = (-\infty, 0)$)**: entire continuation $v_y$, positivity of $h_{\theta, \xi}$ on $(-\infty, 0)$ and vanishing on $[0, \infty)$, persistence asymptotics with $\lambda = (1 - \theta^{-1})\xi$, limiting Doob chain on $(-\infty, 0)$ (Theorem 1.1(ii)), and unique stationary AR(1) law $-(1 - \theta^{-1})\sum_{k=0}^\infty \theta^{-k} E_{k+1}$ (Theorem 1.2(ii)).
- **Negative decoupling parameter $\theta < 0$, $\xi \in (0, 1)$ (Sections 4.1–4.3)**:
  - **Regime (iii)**: recursive persistence formulas, $q$-trigonometric generating-function identities (including $\theta = -1$), unique smallest-modulus zero $z_0 = \lambda^{-1}$ and simple-pole analysis, strict positivity and boundedness of $h_{\theta, \xi}$, started and unconditional persistence asymptotics, limiting Doob chain (Theorem 1.1(iii)), explicit $q$-trigonometric piecewise invariant density `negInvariantMeasure`, and uniqueness via 2-step strictly positive transition densities (Theorem 1.2(iii)).
- **Trivial, degenerate, and boundary cases (Sections 1.2 and 5)**:
  - **Regime (iv) ($\theta < 0$, $\xi = 0$, $\Omega = \mathbb{R}$)** and **Regime (v) ($\theta = 0$, $\xi \in [0, 1)$, $\Omega = \mathbb{R}$)**: Theorems 1.1(iv)–(v) and 1.2(iv)–(v) with unique invariant law $\mathrm{Exp}(1)$.
  - **Boundary cases**: degenerate $\theta = 1$ factorial formulas, superexponential decay for $(0 < \theta < 1, \xi = 1)$ and $(\theta > 1, \xi = 0)$, and finite-step vanishing for $(\theta < 0, \xi = 1)$ and $(\theta = 0, \xi = 1)$.
- **Unified main theorem assembly (`MainTheorems.lean`)**: unified statements `theorem1_1`, `theorem1_2`, logarithmic persistence exponents $\lim_{n \to \infty} n^{-1} \log p_n^\xi(\theta) = \log \lambda$, `boundary_regimes`, and joint non-vacuity checks across all five parameter regimes.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv-2609.08794.lean` | Root umbrella module importing all formalization submodules. |
| `Papers/arxiv-2609.08794/Defs.lean` | Core asymmetric Laplace, MA(1) Markov chain, persistence, and Doob kernel definitions. |
| `Papers/arxiv-2609.08794/MarkovPrelims.lean` | Markov recursion, monotonicity, bounds, right eigenfunction lemma, and limiting chain convergence (Section 2.1). |
| `Papers/arxiv-2609.08794/InvariantAndAsymptotics.lean` | Doob invariant measures, simple-pole power-series asymptotics, and positive-resolvent uniqueness (Section 2.1). |
| `Papers/arxiv-2609.08794/QSpecialFunctions.lean` | Analytic properties of $e_\theta$, $\sin_\theta$, $\cos_\theta$, and $\arctan_\theta$ (Section 2.2). |
| `Papers/arxiv-2609.08794/QTrigProps.lean` | Common-zero exclusion, inversion identity for $\arctan_\theta$, and positive ratio bounds (Section 2.2). |
| `Papers/arxiv-2609.08794/QShiftedResidues.lean` | Shifted $q$-sine/cosine $\sin_\theta(z, y), \cos_\theta(z, y)$ and residue decompositions (Section 2.2). |
| `Papers/arxiv-2609.08794/PosThetaGF.lean` | Generating functions for $\theta > 0$, $\theta \ne 1$ (Section 3.1). |
| `Papers/arxiv-2609.08794/PosThetaSmall.lean` | Case (i) persistence asymptotics and Theorem 1.1(i) for $0 < \theta < 1$, $\xi \in [0, 1)$ (Section 3.2). |
| `Papers/arxiv-2609.08794/PosThetaLarge.lean` | Case (ii) persistence asymptotics and Theorem 1.1(ii) for $\theta > 1$, $\xi \in (0, 1]$ (Section 3.3). |
| `Papers/arxiv-2609.08794/PosThetaAR1Law.lean` | Stationary AR(1) exponential-series laws and uniform bounds on positive-$\theta$ eigenfunctions (Section 3.4). |
| `Papers/arxiv-2609.08794/PosThetaSmallInvariant.lean` | Left eigenfunction and uniqueness of `posSmallAR1Law θ` for Theorem 1.2(i) (Section 3.4). |
| `Papers/arxiv-2609.08794/PosThetaInvariant.lean` | Left eigenfunction, positive iterated densities, and Theorem 1.2(ii) (Section 3.4). |
| `Papers/arxiv-2609.08794/NegThetaRecur.lean` | Persistence probability recursion for $\theta < 0$, $\xi \in (0, 1)$ (Section 4.1). |
| `Papers/arxiv-2609.08794/NegThetaParams.lean` | Negative-$\theta$ parameters $\gamma, u, \lambda, z_0$, denominator $g$, and antidiagonal bounds (Section 4.1). |
| `Papers/arxiv-2609.08794/NegThetaSeriesGF.lean` | Generating functions $R^1(z)$ and $R^j(z)$ for $\theta < 0$ (Section 4.1). |
| `Papers/arxiv-2609.08794/NegThetaGF.lean` | Generating function $\hat{P}_{\xi, y, \theta}(z)$ for $\theta < 0$, including $\theta = -1$ (Section 4.1). |
| `Papers/arxiv-2609.08794/NegThetaZeros.lean` | Radius of convergence independence of $y$, minimal-modulus zero $z_0$, and $c > 0$ (Section 4.2). |
| `Papers/arxiv-2609.08794/NegThetaSingularities.lean` | Analytic continuation and singularity analysis of $\hat{P}_{\xi, y, \theta}$ (Section 4.2). |
| `Papers/arxiv-2609.08794/NegThetaEigenfunction.lean` | Limiting eigenfunction $h_{\theta, \xi} > 0$, radius of convergence $z_0$, and simple pole (Section 4.2). |
| `Papers/arxiv-2609.08794/NegThetaMain.lean` | Started/unconditional asymptotics, $q$-trigonometric invariant density, and Theorems 1.1(iii), 1.2(iii) (Section 4.3). |
| `Papers/arxiv-2609.08794/TrivialCases.lean` | Theorems 1.1(iv)–(v), 1.2(iv)–(v), degenerate $\theta = 1$, and Section 5 boundary cases. |
| `Papers/arxiv-2609.08794/MainTheorems.lean` | Unified `theorem1_1`, `theorem1_2`, persistence exponents, boundary assembly, and non-vacuity checks. |
