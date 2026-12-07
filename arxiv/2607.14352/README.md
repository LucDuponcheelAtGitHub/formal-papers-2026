# Capacity of Uniform Noise Channels Under Average Input Power Constraints

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Yihan Zhang, *Capacity of Uniform Noise Channels Under Average Input Power Constraints* (`arXiv:2607.14352v1`).

## Source & Attribution

- **Title**: Capacity of Uniform Noise Channels Under Average Input Power Constraints
- **Author**: Yihan Zhang (School of Mathematics, University of Bristol)
- **Copyright**: Copyright © 2026 Yihan Zhang (retained under CC BY 4.0; no separate copyright line is supplied in the compiled TeX source)
- **Source**: [https://arxiv.org/abs/2607.14352](https://arxiv.org/abs/2607.14352) (`arXiv:2607.14352v1`, submitted 2026-07-15, updated 2026-07-17)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Pursuant to Section 5 of CC BY 4.0 ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)), the original source material and this formalization are provided "as-is" without warranties of any kind.
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv-2607.14352.lean`, `Papers/arxiv-2607.14352/*.lean`) and documentation (`README.md`) are an AI-generated formalization adapted from the source preprint, translating mathematical definitions, statements, and proofs into Lean 4. No endorsement by or affiliation with the original author or copyright holder is implied.

## Scope

All definitions, lemmas, and theorems in `main.tex` (`arXiv:2607.14352v1`) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Channel model and definitions** (Sections 1–2, Eqs. (1.1)–(1.2) and (2.1)–(2.5)): the uniform noise density $f_{Z_v} = (2v)^{-1} \mathbf{1}_{[-v, v)}$, modulo-$2v\mathbb{Z}$ residue $[y]_v \in [-v, v)$ and quotient $K \in \mathbb{Z}$, lattice periodization $\mathsf{P}_{\Lambda_v}$, periodized Gaussian theta series $\Theta_{\lambda, v}(s)$, quadratic lattice series $\Omega_{\lambda, v}(s)$, discrete Gaussian lattice weights $p_{k, \lambda}(s)$, second-moment function $Q_v(\lambda)$, optimal output density $g_{\lambda, v}$, optimal input CDF $F_\lambda$ and density $f_X$, and channel capacity $C(u, v)$.
- **Output density, lattice periodization, and second-moment additivity** (Section 4, Lemma 2, Items 1–3 and Eq. (4.1)): the convolution identity $f_Y(y) = (2v)^{-1}(F_X(y + v) - F_X(y - v))$, the telescoping periodization identity $\sum_{k \in \mathbb{Z}} f_Y(s + 2kv) = (2v)^{-1}$, and second-moment additivity $\mathbb{E}[Y^2] = \mathbb{E}[X^2] + v^2 / 3$.
- **Regularity, strict monotonicity, and asymptotics of $Q_v$** (Section 4, Lemma 3, Eqs. (4.2)–(4.3) and (4.8)–(4.10)): equivalence of the logarithmic-derivative and moment integral formulas for $Q_v(\lambda)$, strict decreasing monotonicity via the discrete Gaussian variance identity $\partial_\lambda (\Omega_{\lambda, v}(s) / \Theta_{\lambda, v}(s)) = -\mathrm{Var}(a_{\mathbf{k}}(s)^2) < 0$, continuity on $(0, \infty)$, the limit $\lim_{\lambda \to \infty} Q_v(\lambda) = v^2 / 3$, the Poisson summation cosine series of $\Theta_{\lambda, v}(s)$ and limit $\lim_{\lambda \downarrow 0} Q_v(\lambda) = \infty$, and unique solvability of $Q_v(\lambda) = u + v^2 / 3$ (Eq. (2.3)).
- **Constrained output entropy maximization** (Section 4, Lemma 4, Eqs. (4.11)–(4.17)): explicit solution of the periodization- and second-moment-constrained differential entropy maximization problem via Kullback–Leibler divergence, showing that $g_{\lambda, v}$ is the unique a.e. maximizer with entropy $h(g_{\lambda, v}) = \lambda q + \log(2v) + (2v)^{-1} \int_{-v}^v \log \Theta_{\lambda, v}(s)\,ds$.
- **Capacity-achieving input CDF and density** (Section 4, Lemma 5, Eqs. (4.18)–(4.19) and (4.25)): discrete Gaussian tail representation $F_\lambda(x) = \sum_{k \le K} p_{k, \lambda}(s)$, global continuous differentiability $F_\lambda'(x) = f_X(x) > 0$, cumulative distribution function properties (`ProbabilityTheory.IsCdf`), Stieltjes measure identification and absolute continuity (`measure_optimalInputCDF_eq_withDensity`, `absolutelyContinuous_measure_optimalInputCDF`), $F_\lambda(x) = \int_{(-\infty, x]} f_X(t)\,dt$, and $(2v)^{-1}(F_\lambda(y + v) - F_\lambda(y - v)) = g_{\lambda, v}(y)$.
- **Main capacity theorem** (Section 2, Theorem 1, Items 1–3, and Section 4 proof): explicit channel capacity formula $C(u, v) = \lambda (u + v^2 / 3) + (2v)^{-1} \int_{-v}^v \log \Theta_{\lambda, v}(s)\,ds$, measure-level capacity supremum (`uniformChannelCapacity_eq_sSup_measure`), SNR scale invariance $C(c^2 u, c v) = C(u, v)$ (`uniformChannelCapacity_mul_sq`), uniqueness of the capacity-achieving output density $g_{\lambda, v}$, and uniqueness and absolute continuity of the capacity-achieving input distribution with density $f_X$ satisfying $\mathbb{E}[X^2] = u$ and $X + Z_v \sim g_{\lambda, v}$.

## Module Structure

| Module / File | Source Section(s) | Summary |
|:--- |:--- |:--- |
| `Papers/arxiv_2607_14352/Defs.lean` | Sections 1–2 (Eqs. (1.1)–(1.2), (2.1)–(2.2), (2.4)–(2.5)) & Section 4 (Eq. (4.18)) | Uniform noise density `uniformNoisePDF`, modulo-$2v\mathbb{Z}$ residue `periodicResidue` and quotient `periodicQuotient`, `latticePeriodize`, `uniformChannelTheta`, `uniformChannelOmega`, `uniformChannelLatticePMF`, `uniformChannelQ`, `optimalOutputPDF`, `optimalInputCDF`, `optimalInputPDF`, and `uniformChannelCapacity` |
| `Papers/arxiv_2607_14352/OutputChannel.lean` | Section 4, Lemma 2 (Items 1–3, Eq. (4.1)) | Output density formula `channelOutputPDFOfCDF`, measure convolution bridge to `TauCeti.Probability.uniformMeasure`, telescoping lattice periodization identity, and second-moment additivity and converse |
| `Papers/arxiv_2607_14352/MomentFunction.lean` | Section 4, Lemma 3 (Eqs. (4.2)–(4.3)) | Log-derivative equivalence, strict decreasing monotonicity via discrete Gaussian variance, and continuity of $Q_v$ on $(0, \infty)$ |
| `Papers/arxiv_2607_14352/MomentAsymptotics.lean` | Section 2 (Eq. (2.3)) & Section 4, Lemma 3 (Eqs. (4.8)–(4.10)) | $\lambda \to \infty$ limit $v^2 / 3$, Poisson summation cosine expansion of $\Theta_{\lambda, v}$ and $\lambda \downarrow 0$ limit $+\infty$, exact range $Q_v((0, \infty)) = (v^2 / 3, \infty)$, and unique Lagrange multiplier `optimalLambda u v` |
| `Papers/arxiv_2607_14352/EntropyMaximization.lean` | Section 4, Lemma 4 (Eqs. (4.11)–(4.17)) | Lattice periodization integral decomposition on $\mathbb{R}$, feasibility and entropy of `optimalOutputPDF`, cross-entropy identity, automatic $f \log f$ integrability, and constrained entropy maximization and uniqueness |
| `Papers/arxiv_2607_14352/InputDistribution.lean` | Section 4, Lemma 5 (Eqs. (4.18)–(4.19), (4.25)) | Discrete Gaussian tail representation of `optimalInputCDF`, global derivative `hasDerivAt_optimalInputCDF`, continuity and strict positivity of `optimalInputPDF`, `isCdf_optimalInputCDF`, `measure_optimalInputCDF_eq_withDensity`, `absolutelyContinuous_measure_optimalInputCDF`, and `densityConv_optimalInputPDF_uniformNoisePDF` |
| `Papers/arxiv_2607_14352/Capacity.lean` | Section 2, Theorem 1 (Items 1–3) & Section 4 proof (Eq. (4.26)) | Telescoping input deconvolution uniqueness, second moment of `optimalInputPDF`, explicit formula `uniformChannelCapacity_eq`, measure-level supremum `uniformChannelCapacity_eq_sSup_measure`, SNR scale invariance `uniformChannelCapacity_mul_sq`, and uniqueness of the capacity-achieving output density and input distribution |
| `Papers/arxiv_2607_14352.lean` | Umbrella | Public re-export of all paper modules |

## Formalization Notes

None.
