# A Clarification of Fermi's Formula for the Maximum of Partial Sums

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alessandro Lodi's paper *A clarification of Fermi's formula for the maximum of partial sums* (`arXiv:2610.15935`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero external axioms or `sorry`s.

## Source & Attribution

- **Title**: *A clarification of Fermi's formula for the maximum of partial sums*
- **Author(s)**: Alessandro Lodi
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2610.15935 (`arXiv:2610.15935`); arXiv math.PR (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All six sections of `arXiv:2610.15935v1` are formalized under standard Lean axioms under `namespace Papers.arxiv_2610_15935`, exported via `Papers/arxiv_2610_15935.lean`:

1. **The event and Fermi's printed formula** (`Papers/arxiv_2610_15935/Basic.lean`):
   - 1-indexed partial sums $S_k = \sum_{i=1}^k Y_i$ ($S_0 = 0$), running maximum $M_n = \max_{0 \le k \le n} S_k$, accumulated variance $V_n = \sum_{i=1}^n \sigma_i^2$ with $\mathrm{Var}(S_n) = V_n$ under independence, discrete survival probability $Q_n(a) = \mathbb{P}(M_n \le a)$, and the Lindeberg tail ratio $L_n(\varepsilon)$.
   - Exact equivalence $\{S_1 \le a, \dots, S_n \le a\} = \{M_n \le a\}$ for $a \ge 0$ (and sharpness for $a < 0$).
   - Gaussian tail integral and standard normal cumulative distribution function identities for Fermi's printed expression $\mathrm{erfc}(a / \sqrt{2 V_n}) = 2[1 - \Phi(a / \sqrt{V_n})]$ ($V_n > 0$), together with the monotonicity and $a \to \infty$ asymptotic contrast against $Q_n(a)$.

2. **The density with absorption and first-passage mass balance** (`Papers/arxiv_2610_15935/ContinuousAbsorption.lean`):
   - Equality arrival time $\tau_a = \inf\{t \ge 0 : B_t = a\}$ for standard Brownian motion $B_t$ started at zero (`ProbabilityTheory.IsBrownianReal B P`) and Bachelier's method-of-images density $q_a(t, x) = g_t(x) - g_t(2a - x)$ on $(-\infty, a)$.
   - Exact sub-probability density identification $\mathbb{P}(B_t \in dx,\; \tau_a > t) = q_a(t, x)\mathbf{1}_{(-\infty, a)}(x)\,dx$ with total mass strictly below $1$, interior heat equation $\partial_t q_a = \frac{1}{2}\partial_{xx} q_a$, vanishing boundary value $q_a(t, a) = 0$, decay as $x \to -\infty$, and weak convergence against bounded continuous functions to $\delta_0$ as $t \to 0^+$.
   - Atomlessness $\mathbb{P}(\sup_{0 \le s \le t} B_s = a) = 0$ ($a > 0, t > 0$), all four representations of the continuous survival probability $Q(a, t) = \mathbb{P}(\sup_{0 \le s \le t} B_s \le a) = 2\Phi(a / \sqrt{t}) - 1 = \mathrm{erf}(a / \sqrt{2t})$, and identification of the crossing probability $H(a, t) = 1 - Q(a, t) = \mathrm{erfc}(a / \sqrt{2t})$ with Fermi's printed formula.
   - First-passage Lévy density $u_a(s)$, strong Markov convolution $q_a(t, x) = g_t(x) - \int_0^t u_a(s) g_{t-s}(x - a)\,ds$, half-line Gaussian symmetry $\int_{-\infty}^a g_{t-s}(x - a)\,dx = 1/2$, Tonelli integration $\int_{-\infty}^a q_a(t, x)\,dx = \Phi(a / \sqrt{t}) - \frac{1}{2}\int_0^t u_a(s)\,ds$, tail integral $\int_0^t u_a(s)\,ds = 2[1 - \Phi(a / \sqrt{t})]$, unit mass conservation, and the mass-balance flux identity $\frac{d}{dt} Q(a, t) = \frac{1}{2}\partial_x q_a(t, a) = -u_a(t)$ with $Q(a, 0) = 1$.

3. **Functional Lindeberg limit for discrete partial sums** (`Papers/arxiv_2610_15935/LindebergLimit.lean`):
   - Accumulated-variance clock $t_{n,k} = V_n^{-1} \sum_{j=1}^k \sigma_{n,j}^2$, step-variance bound $\sigma_{n,k}^2 / V_n \le \varepsilon^2 + L_n(\varepsilon)$, and uniform gap negligibility $\max_{1 \le k \le n} \sigma_{n,k}^2 / V_n \to 0$.
   - Weak convergence of the continuous variance-clock polygonal path interpolating $(t_{n,k}, \widetilde{S}_{n,k} / \sqrt{V_n})$ to standard Wiener measure in $C([0, 1], \mathbb{R})$ without assuming equal step variances, together with Proposition 1 ($\mathbb{P}(M_n \le a_n) \to 2\Phi(b) - 1$ and $\mathbb{P}(M_n \le a_n) = \mathrm{erf}(a_n / \sqrt{2 V_n}) + o(1)$ for $a_n \ge 0$ and $a_n / \sqrt{V_n} \to b \ge 0$), the i.i.d. fixed-threshold limits $\lim_{n \to \infty} \mathbb{P}(M_n \le a) = 0$ and $\lim_{n \to \infty} \mathbb{P}(M_n > a) = 1$ ($a > 0$), and a concrete non-identically-distributed alternating-variance Gaussian witness.

4. **Smooth-density counterexample and discrete absorption recursion** (`Papers/arxiv_2610_15935/CounterexampleAndRecursion.lean`):
   - Canonical product probability space for $Y_{n,k} = J_{n,k} + Z_{n,k} / n$ with $\mathbb{P}(J_{n,k} = \pm 1) = 1/(2n)$, $\mathbb{P}(J_{n,k} = 0) = 1 - 1/n$, and $Z_{n,k} \sim \mathcal{N}(0, 1)$, proving $C^\infty$ smoothness of the increment density, zero mean, $\sigma_{n,k}^2 = 1/n + 1/n^2$, $V_n = 1 + 1/n$, $(\max_k \sigma_{n,k}^2) / V_n = 1/n \to 0$, $(1/4) / \max_k \sigma_{n,k} \to \infty$, $(1 - 1/n)^n \to e^{-1}$, Kolmogorov's maximal inequality bound $\le 1/(n a^2) \to 0$, $\liminf_{n \to \infty} \mathbb{P}(M_n \le 1/4) \ge e^{-1} > 2\Phi(1/4) - 1$, failure of the Brownian limit, and failure of the Lindeberg condition.
   - Exact discrete absorption recursion $q_k(x) = \mathbf{1}_{\{x \le a\}} \int_{-\infty}^a q_{k-1}(y) f_k(x - y)\,dy$ starting from $q_0 = \delta_0$ ($q_1(x) = \mathbf{1}_{\{x \le a\}} f_1(x)$), restricted pushforward identity, survival integral $Q_n(a) = \int_{-\infty}^a q_n(x)\,dx$, and strict positivity $\lim_{x \to a^-} q_n(x) = q_n(a) > 0$ at every finite step $n \ge 1$ for standard Gaussian increments.

## Section-to-Module Mapping

| Paper section (`manuscript_arxiv.tex`) | Lean module |
|:--- |:--- |
| Section 1: *The event and the printed formula* (`eq:defs`, `eq:event`, `eq:printed`) | `Papers/arxiv_2610_15935/Basic.lean` |
| Section 2: *The density with absorption* (`eq:images`, `eq:heat`, `eq:correct`, `eq:crossing`) | `Papers/arxiv_2610_15935/ContinuousAbsorption.lean` |
| Section 3: *Where the integration changes the event* (`eq:hit`, `eq:convolution`, `eq:integrate`, `eq:uint`, `eq:flux`) | `Papers/arxiv_2610_15935/ContinuousAbsorption.lean` |
| Section 4: *A precise limit for discrete sums* (`prop:limit`, `eq:lindeberg`, `eq:limit`, `eq:approx`, `eq:fixed`) | `Papers/arxiv_2610_15935/LindebergLimit.lean` |
| Section 5: *Why variance comparisons alone do not suffice* (`eq:examplevar`, `eq:counterexample`) | `Papers/arxiv_2610_15935/CounterexampleAndRecursion.lean` |
| Section 6: *Discrete and continuous absorption* (`eq:recursion`) | `Papers/arxiv_2610_15935/CounterexampleAndRecursion.lean` |
| Paper umbrella | `Papers/arxiv_2610_15935.lean` |

## Formalization Notes

All six sections of `arXiv:2610.15935v1` are formalized directly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no substantive mathematical divergences. Standard totalizations (such as setting `firstPassageDensity a s = 0` for `s ≤ 0` and `jumpLaw 0 = Measure.dirac 0`) are used solely to make functions total on `ℝ` and `ℕ`.
