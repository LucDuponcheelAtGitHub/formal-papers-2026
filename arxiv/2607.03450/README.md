# A Variation on the Pólya-Segő Principle in One Dimension (`arXiv:2607.03450`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Martin Lind and Sorina Barza, *A variation on the Pólya-Segő principle in one dimension* (`arXiv:2607.03450`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Two intermediate estimates in the proof of Theorem 1.2 in `PolyaSzegoNew.tex` (`arXiv:2607.03450`) require minor refinements as written; the main theorem itself holds as stated.

### 1. Nonnegativity and uniform convergence of the shifted Lipschitz perturbation

- **Source location**: `PolyaSzegoNew.tex` (`arXiv:2607.03450`), Section 3, lines 421–423 and line 439.
- **Note**: Given $f \in C(I)$ with $f \ge 0$ and $g_\epsilon \in \mathrm{Lip}(I)$ from Lemma 3.3 (satisfying $|g_\epsilon|_{\mathrm{Lip}(I)} < \epsilon$ and $|\{x \in I : f(x) + g_\epsilon(x) = y\}| = 0$ for all $y \in \mathbb{R}$), the proof defines $f_\epsilon(x) = f(x) + g_\epsilon(x) + \epsilon$ and asserts that $f_\epsilon(x) \ge g_\epsilon(x) + \epsilon \ge 0$ for all $x \in I$ and $f_\epsilon \to f$ uniformly as $\epsilon \to 0$. Because Lemma 3.3 constrains only the Lipschitz seminorm $|g_\epsilon|_{\mathrm{Lip}(I)} < \epsilon$ and level-set measures (both invariant under adding arbitrary constants to $g_\epsilon$), $g_\epsilon(x) + \epsilon$ need not be nonnegative on $I$ and $\|f_\epsilon - f\|_\infty$ need not tend to $0$.
- **Lean counterexample**: `Papers.arxiv_2607_03450.counterexample_lipschitz_shift_neg` in `Papers/arxiv-2607.03450/Variation.lean` exhibits $g(x) = -\frac{3}{4} x$ on $I = [0, 2]$ with $\epsilon = 1$, which satisfies $|g|_{\mathrm{Lip}([0, 2])} = \frac{3}{4} < 1$ while $g(2) + 1 = -\frac{1}{2} < 0$.
- **Formalization**: Normalize $g_\epsilon$ by subtracting its minimum $m_\epsilon = \min_{y \in I} g_\epsilon(y)$ on the compact interval $I = [a, b]$: setting $\tilde{g}_\epsilon(x) = g_\epsilon(x) - m_\epsilon$ preserves $|\tilde{g}_\epsilon|_{\mathrm{Lip}(I)} = |g_\epsilon|_{\mathrm{Lip}(I)} < \epsilon$ and $|\{x \in I : |f(x)| + \tilde{g}_\epsilon(x) = y\}| = |\{x \in I : |f(x)| + g_\epsilon(x) = y + m_\epsilon\}| = 0$ for all $y \in \mathbb{R}$, while guaranteeing $0 \le \tilde{g}_\epsilon(x) \le \epsilon(b - a)$ for all $x \in I$. Thus $f_\epsilon := |f| + \tilde{g}_\epsilon$ satisfies $f_\epsilon \ge 0$ on $I$ and $\|f_\epsilon - |f|\|_\infty \le \epsilon(b - a) \to 0$ as $\epsilon \to 0$. Formalized in `Papers.arxiv_2607_03450.exists_approx_null_levelSets` and `Papers.arxiv_2607_03450.eRieszVariation_nonincRearr_le_of_pos` (`Papers/arxiv-2607.03450/PolyaSzego.lean`).

### 2. Interval-length exponent in the Riesz $(p, \alpha)$-variation bound for Lipschitz perturbations

- **Source location**: `PolyaSzegoNew.tex` (`arXiv:2607.03450`), Section 3, line 432, eq. `(3.6)`.
- **Note**: For $1 \le p < \infty$, $0 \le \alpha \le 1 - 1/p$, and $g_\epsilon \in \mathrm{Lip}(I)$ with $|g_\epsilon|_{\mathrm{Lip}(I)} < \epsilon$ on $I = [a, b]$, line 432 states
  $$\mathcal{V}_p^\alpha(g_\epsilon; I) \le \sup \left(\sum_{I_j} \epsilon^p |I_j|^{p - \alpha p}\right)^{1/p} \le \epsilon (b - a)^{1/p}.$$
  Since $p(1 - \alpha) \ge 1$, superadditivity of $t \mapsto t^{p(1 - \alpha)}$ yields $\sum_j |I_j|^{p(1 - \alpha)} \le (b - a)^{p(1 - \alpha)}$, whose $(1/p)$-th power is $\epsilon (b - a)^{1 - \alpha}$ rather than $\epsilon (b - a)^{1/p}$. Whenever $0 \le \alpha < 1 - 1/p$ and $b - a > 1$, one has $1 - \alpha > 1/p$ and therefore $(b - a)^{1 - \alpha} > (b - a)^{1/p}$, so the bound $\epsilon (b - a)^{1/p}$ fails.
- **Lean counterexample**: `Papers.arxiv_2607_03450.counterexample_mainTeoEq2` in `Papers/arxiv-2607.03450/Variation.lean` instantiates $I = [0, 16]$, $p = 2$, $\alpha = 1/4$, $\epsilon = 1$, and $g(x) = \frac{3}{4} x$ ($|g|_{\mathrm{Lip}([0, 16])} = \frac{3}{4} < 1$), for which $\mathcal{V}_2^{1/4}(g; [0, 16]) \ge \mathrm{osc}(g; [0, 16]) / 16^{1/4} = 12 / 2 = 6 > 4 = 1 \cdot (16 - 0)^{1/2}$.
- **Formalization**: For every $1 \le p < \infty$, $\alpha \le 1 - 1/p$, $a \le b$, $\varepsilon \ge 0$, and $\varepsilon$-Lipschitz function $g$ on $[a, b]$,
  $$\mathcal{V}_p^\alpha(g; [a, b]) \le \varepsilon (b - a)^{1 - \alpha},$$
  which still tends to $0$ as $\varepsilon \to 0^+$ on any fixed interval $[a, b]$. Formalized in `Papers.arxiv_2607_03450.eRieszVariation_le_of_lipschitz` (`Papers/arxiv-2607.03450/Variation.lean`) and applied in `Papers.arxiv_2607_03450.eRieszVariation_nonincRearr_le_of_pos` (`Papers/arxiv-2607.03450/PolyaSzego.lean`).

## Source & Attribution

- **Title**: *A variation on the Pólya-Segő principle in one dimension*
- **Author(s)**: Martin Lind, Sorina Barza
- **Copyright**: Copyright © 2026 Martin Lind, Sorina Barza (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.03450 (`arXiv:2607.03450v3`, `PolyaSzegoNew.tex`); arXiv math.CA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all definitions, auxiliary lemmas, propositions, theorems, and worked examples in Sections 1–4 of `PolyaSzegoNew.tex` (compiled lines 1–605 ending at `\end{document}`), including self-contained proofs of the cited Lipschitz level-set perturbation lemma (`\cite{BaLi26b}`), the Hölder continuity and everywhere non-differentiability of the Takagi–van der Waerden function (`\cite{ShSa90}`), and the Wiener $p$-variation dichotomy at $p = 4 / 3$ for Riemann's function (`\cite{Li26}`) via quadratic Gauss sums and Poisson summation.
- **Source Notes**: Two intermediate estimates in the proof of Theorem 1.2 (`PolyaSzegoNew.tex`, lines 421–423, 432, and 439) require minor refinements on intervals of length exceeding `1` or with unnormalized Lipschitz perturbations; both are documented with Lean counterexamples and adjusted formulations in `## Formalization Notes`, and Theorem 1.2 holds as stated.

## Module Structure

| Module | Source Correspondence (`PolyaSzegoNew.tex`) | Main Formalized Results |
|:--- |:--- |:--- |
| `Papers/arxiv-2607.03450.lean` | Umbrella export (`arXiv:2607.03450`) | Re-exports all paper modules under `Papers.arxiv_2607_03450` |
| `Papers/arxiv-2607.03450/Variation.lean` | §1 (`p-alpha-var`), §2.2 (`contProp`, `semicontinuityLem`), §3 (`mainTeoEq2`), §4 (`embedding`, `pmodDef`) | Oscillation `eOsc`/`osc`, non-overlapping interval families, Riesz $(p, \alpha)$-variation `eRieszVariation`/`rieszVariation`/`MemRieszBV`, Hölder embeddings, lower semicontinuity, $p$-continuity modulus `ePModulus`/`pModulus`, sharp Lipschitz variation bound, and formalization notes counterexamples |
| `Papers/arxiv-2607.03450/Rearrangement.lean` | §2.1 (`equimeasurable`, `decreasingLem`), §2.2 (`mainLemma`), §3 (`LipschitzApprox`, `simplePS-pf1`), §4.3 (`fredholm`) | Distribution function `eDistributionFn`/`distributionFn`, non-increasing rearrangement `eNonincRearr`/`nonincRearr`, equimeasurability, level-set measure equality and strict decrease characterization, uniform contraction, extremal open subintervals, Lipschitz null-level-set perturbations, and rearrangement integral invariance |
| `Papers/arxiv-2607.03450/PolyaSzego.lean` | §1 (`mainTeo`, `polyaszegoIneq`), §3 (`verySimplePS`, `simplePS`), §4.2 (`pModIneq`), §4.3 (`fredholm`) | Zero-smoothness Pólya–Szegő inequality ($\alpha = 0$), null-level-set Pólya–Szegő inequality, general one-dimensional fractional Pólya–Szegő principle ($1 \le p < \infty$, $0 \le \alpha \le 1 - 1/p$), sharp rearrangement inequality for the $p$-continuity modulus, and rearrangement invariance / uniqueness modulo rearrangements for nonlinear Fredholm integral equations |
| `Papers/arxiv-2607.03450/TakagiExample.lean` | §4.1 (Takagi–van der Waerden function) | Sawtooth distance-to-integer function `sawtooth`, Takagi–van der Waerden series `takagiVanDerWaerden b` ($b \ge 2$), global $\gamma$-Hölder continuity for $\gamma \in (0, 1)$, everywhere non-differentiability, membership in $\mathcal{BV}_p^\alpha([0, 1])$, and fractional Pólya–Szegő inequality |
| `Papers/arxiv-2607.03450/RiemannUpper.lean` | §4.1 (`riemann`, upper bound in `p-var-R`) | Riemann's function `riemannFunc`, global $(1/2)$-Hölder continuity, $2$-periodicity, and finite Wiener $p$-variation on $[0, 2]$ for $p > 4 / 3$ |
| `Papers/arxiv-2607.03450/RiemannGauss.lean` | §4.1 (`p-var-R`, lower-bound Fourier analysis) | Exact modulus $\sqrt{q}$ of complete quadratic Gauss sums for odd $q$, smooth compactly supported test kernels, quadratic Fourier decay, Poisson summation tail estimates, and Riemann-series pairing identities |
| `Papers/arxiv-2607.03450/RiemannAnalysis.lean` | §4.1 (`riemann`, `p-var-R`) | Local oscillation lower bounds near coprime rationals $2 m / q$ and infinite Wiener $p$-variation of `riemannFunc` on $[0, 2]$ for $0 < p < 4 / 3$ |
| `Papers/arxiv-2607.03450/RiemannExample.lean` | §4.1 (`parameterChoice`, `embedding`) | Membership of `riemannFunc` in $\mathcal{BV}_p^\alpha([0, 2])$ and fractional Pólya–Szegő inequality for $p > 4 / 3$, $0 \le \alpha < 1 / 2 - 2 / (3 p)$, monotonicity in $\alpha$, and non-membership in $\mathcal{BV}_{4/3}^\beta([0, 2])$ for all $\beta > 0$ |
