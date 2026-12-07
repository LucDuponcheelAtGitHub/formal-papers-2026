# The Efron–Stein Inequality for Identically Distributed Pairs (`arXiv:2605.05388v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jnaneshwar Baslingker and Bálint Virág, *The Efron-Stein inequality for identically distributed pairs* (`arXiv:2605.05388v1`, `Efron-Stein.tex`).

## Formalization Notes

The notes below record minor discrepancies and generalizations relative to `Efron-Stein.tex` (*The Efron-Stein inequality for identically distributed pairs*, Jnaneshwar Baslingker and Bálint Virág, `arXiv:2605.05388v1`) together with their formal resolutions.

### 1. Missing Imaginary Unit in Root-of-Unity Definition (Line 174)

- **Source location**: `Efron-Stein.tex`, proof of Theorem 5, line 174 (`arXiv:2605.05388v1`).
- **Note**: Line 170 introduces the orthonormal Fourier characters $e^{2\pi i v X_j / k_j}$ on $\mathbb{Z}_{k_j}$, whereas line 174 writes $\eta_j = \exp(2\pi / k_j)$ without the imaginary unit $i$. For any integer $k_j \ge 1$, $\exp(2\pi / k_j)^{k_j} = e^{2\pi} \ne 1$, so $\eta_j$ is not a $k_j$-th root of unity and the characters fail to be unitary or orthogonal.
- **Lean witness & resolution**:
  - Witness: `Papers.arxiv_2605_05388.exp_two_pi_div_pow_ne_one` (`CyclicFourier.lean`) proves `Real.exp (2 * Real.pi / (k : ℝ)) ^ k ≠ 1` for every `k ≥ 1`.
  - Resolution: `Papers.arxiv_2605_05388.cyclicChar` (`CyclicFourier.lean`) uses the unitary primitive root $\exp(2\pi i / m_j)$, under which character orthogonality (`sum_star_cyclicChar_mul_cyclicChar`), Parseval's identity (`cyclicParseval`), and the shift identity (`norm_one_sub_exp_two_pi_I_sq`) hold.

### 2. Maximal Cycle Length in the Support vs. Cycle Decomposition (Remark 1, Lines 204–205)

- **Source location**: `Efron-Stein.tex`, Remark 1, lines 204–205 (`arXiv:2605.05388v1`).
- **Note**: Remark 1 first observes that $\rho(k)$ can be replaced by $\max_i (\text{maximal cycle length in the support of }(X_i, Y_i))/2$, and then states that when each pair $(X_i, Y_i)$ is exchangeable (or independent with $X_i \stackrel{d}{=} Y_i$), "the maximal cycle length in the support of $(X_i, Y_i)$ is at most 2". While every symmetric circulation decomposes as a convex combination of $1$- and $2$-cycles (yielding the constant $\rho(2,\dots,2) = 1$), the directed support graph $\{(x, y) : \mathbb{P}(X_i = x, Y_i = y) > 0\}$ itself can contain directed cycles of length $3$ or greater whenever the support has size at least $3$ (for instance, when $(X_1, Y_1)$ is uniform on $\{0, 1, 2\}^2$, which is both independent and exchangeable, every edge $(x, y)$ has positive probability $1/9$ and $0 \to 1 \to 2 \to 0$ is a directed $3$-cycle).
- **Lean witness & resolution**:
  - Witness: `Papers.arxiv_2605_05388.exists_exchangeable_and_indep_fin3_support_cycle_length_three` (`SupportCycleRemark.lean`) constructs a single pair $(X_0, Y_0)$ with uniform law on `Fin 3 × Fin 3`, proves that it is both exchangeable (`IsExchangeablePair (X 0) (Y 0) P`) and independent (`IndepFun (X 0) (Y 0) P`), and exhibits the simple directed cycle `[0, 1, 2]` of length `3` whose edges all have strictly positive probability.
  - Resolution: `Papers.arxiv_2605_05388.exists_two_cycle_measure_decomp_of_symmetric` (`CirculationDecomposition.lean`) proves that every symmetric joint law on $S \times S$ decomposes as a convex combination of normalized simple cycles of length at most $2$, and `Papers.arxiv_2605_05388.efronStein_finiteSupport_exchangeable_const_one` (`SupportCycleRemark.lean`) deduces the sharp constant $1$ from that decomposition.

### 3. Finite-Support Theorems Without Ambient Global Boundedness (Theorem 5, Line 160)

- **Source location**: `Efron-Stein.tex`, Theorem 5, line 160 (`arXiv:2605.05388v1`).
- **Note**: Theorem 5 states the finite-support inequality for a bounded measurable function $f$. Because each pair $(X_i, Y_i)$ takes values almost surely in a finite set $S_i$, any function $f$ on $\prod_i \alpha_i$ is automatically bounded on $\prod_i S_i$. Accordingly, `efronStein_finiteSupport*` in `FiniteSupportEfronStein.lean` and `SupportCycleRemark.lean` omit global boundedness on the ambient product space $\prod_i \alpha_i$ and assume only `Measurable f`.

## Source & Attribution

- **Title**: *The Efron-Stein inequality for identically distributed pairs*
- **Author(s)**: Jnaneshwar Baslingker, Bálint Virág
- **Copyright**: Copyright © 2026 Jnaneshwar Baslingker, Bálint Virág (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.05388 (`arXiv:2605.05388v1`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` constitute an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, propositions, theorems, and sharpness/counterexample witnesses in `Papers/arxiv_2605_05388/` are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2605_05388`.

## Source-to-Module Map

| Source location (`Efron-Stein.tex`) | Mathematical content | Lean module (`Papers.arxiv_2605_05388`) |
|:--- |:--- |:--- |
| Lines 30, 41, 49, 106, 160 | Hybrid interpolation sequence $Z_i = f(X_1,\dots,X_i,Y_{i+1},\dots,Y_n)$, exchangeable pairs $(X_i, Y_i) \stackrel{d}{=} (Y_i, X_i)$, and coordinatewise pair independence | [`HybridSequence.lean`](Papers/arxiv_2605_05388/HybridSequence.lean) |
| Lines 113–116 (Equation (2)) | Sequence Cauchy--Schwarz bound $E(Z_n - Z_0)^2 \le n \sum_{i=1}^n E(Z_i - Z_{i-1})^2$ | [`SequenceCauchySchwarz.lean`](Papers/arxiv_2605_05388/SequenceCauchySchwarz.lean) |
| Lines 57–78 | Antipodal Rademacher Walsh--Fourier proof of the Efron--Stein inequality | [`RademacherEfronStein.lean`](Papers/arxiv_2605_05388/RademacherEfronStein.lean) |
| Lines 48–88 (Theorem 2) | Sign-flip coupling, monotone truncation contraction, and Efron--Stein inequality for independent exchangeable pairs | [`ExchangeableEfronStein.lean`](Papers/arxiv_2605_05388/ExchangeableEfronStein.lean) |
| Lines 40–45 (Theorem 1) | Classical Efron--Stein inequality for independent identically distributed copies | [`ClassicalEfronStein.lean`](Papers/arxiv_2605_05388/ClassicalEfronStein.lean) |
| Lines 90–102 | Sign-flipping analogue of the Gaussian Poincaré inequality $E[(Z_n - Z_0)^2] \le 4(1-p)\sum_{i=1}^n E[(\partial_i f)^2]$ and sharpness witness | [`GaussianSignFlipPoincare.lean`](Papers/arxiv_2605_05388/GaussianSignFlipPoincare.lean) |
| Lines 105–133 (Proposition 3, Equation (1)) | Trigonometric sharpness counterexample on $[0, 2\pi]$ showing $\lim_{\varepsilon \to 0} E(Z_n - Z_0)^2 / \sum_{i=1}^n E(Z_i - Z_{i-1})^2 = n$ | [`TrigonometricCounterexample.lean`](Papers/arxiv_2605_05388/TrigonometricCounterexample.lean) |
| Lines 207–218 | Three-point different-law counterexample achieving exact equality $E(Z_n - Z_0)^2 = n \sum_{i=1}^n E(Z_i - Z_{i-1})^2 = n^2$ with $E Z_i = 0$ | [`DifferentLawCounterexample.lean`](Papers/arxiv_2605_05388/DifferentLawCounterexample.lean) |
| Lines 137–157 (Lemma 4) | Finite-support constant $\rho(k)$ and upper bound $\rho(k) \le \max_i k_i / 2$ | [`RhoConstant.lean`](Papers/arxiv_2605_05388/RhoConstant.lean) |
| Lines 170–194 | Discrete Fourier analysis on $\prod_i \mathrm{Fin}(m_i)$, Parseval identity, and uniform cyclic-shift Efron--Stein bound | [`CyclicFourier.lean`](Papers/arxiv_2605_05388/CyclicFourier.lean) |
| Lines 196–205 | Normalized sourceless circulations, circulation polytope, and simple directed cycle measures | [`Defs.lean`](Papers/arxiv_2605_05388/Defs.lean) |
| Lines 196–205 | Convex decomposition of normalized circulations into simple cycles and 2-cycle decomposition of symmetric joint laws | [`CirculationDecomposition.lean`](Papers/arxiv_2605_05388/CirculationDecomposition.lean) |
| Line 196 | Multilinearity of product expectations over finite convex combinations of marginal laws and finite-support restriction bridge | [`ProductMultilinearity.lean`](Papers/arxiv_2605_05388/ProductMultilinearity.lean) |
| Lines 159–197 (Theorem 5) | Finite-support Efron--Stein inequality with constants $\rho(k)$ and $\max_i k_i / 2$ | [`FiniteSupportEfronStein.lean`](Papers/arxiv_2605_05388/FiniteSupportEfronStein.lean) |
| Lines 199–205 (Remark 1) | Cycle-length refinements, constant-1 recovery for finite-support exchangeable pairs, and support-cycle counterexample | [`SupportCycleRemark.lean`](Papers/arxiv_2605_05388/SupportCycleRemark.lean) |

See `## Formalization Notes` for minor discrepancies and generalizations noted relative to `Efron-Stein.tex` (`arXiv:2605.05388v1`).
