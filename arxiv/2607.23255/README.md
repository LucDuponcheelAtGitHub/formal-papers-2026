# A Variance Representation Formula for Hölder's Inequality (`arXiv:2607.23255v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Li-Chang Hung, *A Variance Representation Formula for Hölder's Inequality* (`arXiv:2607.23255v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Notes on compiled statements in Li-Chang Hung, *A Variance Representation Formula for Hölder's Inequality* (`A_Variance_Representation_Formula_for_Ho__lder_s_Inequality.tex`, `arXiv:2607.23255v1`; note that a duplicate `\section{Introduction}` shifts the compiled LaTeX section/theorem counters by $+1$ relative to the paper's prose cross-references):

1. **Positivity-support compatibility in Theorem 3.1 (prose: Theorem 2.1, `lines 431–524`, `arXiv:2607.23255v1`)**
   - **Note**: Theorem 3.1 assumes $f, g \ge 0$, $0 < \int f^p\,dx < \infty$, and $0 < \int g^q\,dx < \infty$, and states without any support-compatibility assumption that
     $$\log\frac{\|f\|_{L^p}\|g\|_{L^q}}{\int f g\,dx} = \int_0^1 K_{1/q}(s)\,\mathrm{Var}_{\mu_s}(\log G - \log F)\,ds.$$
     When $\{x \mid f(x) > 0\}$ and $\{x \mid g(x) > 0\}$ differ on a set of positive measure, this identity does not hold as stated:
     - If the supports are disjoint, $\int f g\,dx = 0$ and the left-hand side is undefined.
     - Even when the supports overlap on a set of positive measure so that $\int f g\,dx > 0$, the boundary limits $\lim_{\theta \to 0^+} Z(\theta) = \int_{\{0 < g\}} f^p\,d\mu$ and $\lim_{\theta \to 1^-} Z(\theta) = \int_{\{0 < f\}} g^q\,d\mu$ can be strictly smaller than $Z(0) = \int f^p\,d\mu$ and $Z(1) = \int g^q\,d\mu$, producing two nonnegative boundary jump terms.
   - **Compiling counterexample**: In `Papers/arxiv_2607_23255/Representation.lean`, `Papers.arxiv_2607_23255.not_holderDeficit_eq_integral_variance_without_support` instantiates $p = q = 2$, $f = \mathbf{1}_{[0, 2]}$, and $g = \mathbf{1}_{[0, 1]}$ on $(\mathbb{R}, \mathrm{volume})$. All standing hypotheses ($0 < \int f^2 = 2 < \infty$, $0 < \int g^2 = 1 < \infty$, and $0 < \int f g = 1 < \infty$) hold, while `holderDeficit` equals $\frac{1}{2}\log 2 \ne 0$ and the variance integral vanishes identically.
   - **Formalized statement**:
     - `Papers.arxiv_2607_23255.holderDeficit_eq_split_log_add_integral_variance` proves the exact identity for all pairs with $\int f g\,d\mu > 0$:
       $$\mathrm{holderDeficit}\,\mu\,f\,g\,p\,q = \frac{1}{p}\log\frac{\int f^p\,d\mu}{\int_{\{0 < g\}} f^p\,d\mu} + \frac{1}{q}\log\frac{\int g^q\,d\mu}{\int_{\{0 < f\}} g^q\,d\mu} + \int_0^1 K_{1/q}(s)\,\mathrm{Var}_{\mu_s}(\log G - \log F)\,ds.$$
     - `Papers.arxiv_2607_23255.holderDeficit_eq_integral_variance` and `Papers.arxiv_2607_23255.holderDeficit_eq_integral_variance_iff_ae_pos_iff` prove that under $\int f g\,d\mu > 0$, the pure-variance representation holds if and only if $\{0 < f\} = \{0 < g\}$ holds $\mu$-a.e. (note that Corollary 4.2, `Papers.arxiv_2607_23255.holder_equality_iff`, requires no extra support assumption because equality forces both boundary terms to vanish).

2. **Endpoint differentiability and positive-overlap regularity of $\log Z(\theta)$ and $\mu_\theta$ (Theorem 3.1 proof, `lines 713–725`, and Corollary 4.4, prose: Corollary 3.4, `lines 1289–1309`, `arXiv:2607.23255v1`)**
   - **Note**: In the proof of Theorem 3.1 (`lines 713–725`), the Green representation formula is invoked for $h(\theta) = \log Z(\theta)$ under the assumption that $h$ is twice differentiable on the closed interval $[0, 1]$, and Corollary 4.4 states both that $\theta \mapsto \log Z(\theta)$ is convex on $[0, 1]$ and that $(\log Z)''(\theta) = \mathrm{Var}_{\mu_\theta}(\log G - \log F)$ without restricting $\theta$ to the open interval $(0, 1)$ and without assuming $\int f g\,d\mu > 0$ (so that $Z(\theta) > 0$ on $[0, 1]$, keeping $\log Z$ finite real-valued and $\mu_\theta$ well-defined). Both extra requirements are necessary:
     - Without $\int f g\,d\mu > 0$, disjointly supported $f, g \ge 0$ with $0 < \int f^p, \int g^q < \infty$ give $Z(\theta) = 0$ for all $\theta \in (0, 1)$ while $Z(0), Z(1) > 0$. Thus $\int f g\,d\mu > 0$ is needed to guarantee $Z(\theta) > 0$ on $[0, 1]$ so that $\log Z$ is finite real-valued (avoiding $\log 0 = -\infty$) and the normalized probability measure $d\mu_\theta = Z(\theta)^{-1} F^{1-\theta} G^\theta\,d\mu$ is well-defined.
     - Even when $f, g > 0$ everywhere and $f^p, g^q \in L^1(\mu)$, $\log Z$ need not be differentiable from the right at $\theta = 0$ (or from the left at $\theta = 1$).
   - **Compiling counterexamples**:
     - `Papers.arxiv_2607_23255.holderPartitionZ_eq_zero_Ioo_without_integral_mul_pos` (`Papers/arxiv_2607_23255/Representation.lean`) instantiates $p = q = 2$, $f = \mathbf{1}_{[0, 1)}$, and $g = \mathbf{1}_{[1, 2)}$ on $(\mathbb{R}, \mathrm{volume})$. All standing hypotheses ($0 < \int f^2 = 1 < \infty$, $0 < \int g^2 = 1 < \infty$) hold, while $\int f g = 0$ and $Z(\theta) = 0$ for every $\theta \in (0, 1)$, so real-valued $\log Z$ and $\mu_\theta$ are undefined on $(0, 1)$.
     - `Papers.arxiv_2607_23255.not_differentiableWithinAt_log_holderPartitionZ_zero` (`Papers/arxiv_2607_23255/Representation.lean`) sets $p = q = 2$, $f(x) = (1 + x^2)^{-1/2}$, and $g(x) = (1 + x^2)^{-1/2} e^{-|x|/2}$ on $(\mathbb{R}, \mathrm{volume})$. Here $f(x), g(x) > 0$ for all $x \in \mathbb{R}$ and $f^2, g^2 \in L^1(\mathrm{volume})$, yet $\lim_{\theta \to 0^+} \frac{\log Z(\theta) - \log Z(0)}{\theta} = -\infty$, so $\theta \mapsto \log Z(\theta)$ is not `DifferentiableWithinAt` on $[0, \infty)$ at $\theta = 0$.
   - **Formalized statement**: `Papers.arxiv_2607_23255.holderGreenKernel_representation_of_convexOn` establishes the Green representation formula for any continuous convex function on $[0, 1]$ that is twice differentiable on $(0, 1)$, and `Papers.arxiv_2607_23255.iteratedDeriv_two_log_holderPartitionZ` and `Papers.arxiv_2607_23255.convexOn_log_holderPartitionZ_and_second_deriv` state the second-derivative identity on $\theta \in (0, 1)$ together with convexity on the full closed interval $[0, 1]$ under $\int f g\,d\mu > 0$.

## Source & Attribution

- **Title**: *A Variance Representation Formula for Hölder's Inequality*
- **Author(s)**: Li-Chang Hung
- **Copyright**: Copyright © 2026 Li-Chang Hung (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.23255v1 (`arXiv:2607.23255v1`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

All definitions, intermediate identities, main theorems, corollaries, counterexamples, and Gaussian calculations are formalized inside `namespace Papers.arxiv_2607_23255` under standard Lean axioms:

- **Exponential interpolation & partition function**: For conjugate exponents $1 < p, q < \infty$ with $\frac{1}{p} + \frac{1}{q} = 1$ and nonnegative measurable functions $f, g : \alpha \to \mathbb{R}$ with $f^p, g^q \in L^1(\mu)$, we define the interpolation density $\rho_\theta(x) = (f(x)^p)^{1-\theta}(g(x)^q)^\theta$, partition function $Z(\theta) = \int \rho_\theta(x)\,d\mu$, normalized probability measure $d\mu_\theta = Z(\theta)^{-1}\rho_\theta\,d\mu$, logarithmic ratio $\log G - \log F$, and logarithmic Hölder deficit $\log\bigl((\int f^p\,d\mu)^{1/p}(\int g^q\,d\mu)^{1/q} / \int f g\,d\mu\bigr)$.
- **Local variance & parametric covariance identities**: On the interior $\theta \in (0, 1)$, restricting to the joint positivity set $\{0 < f\} \cap \{0 < g\}$ realizes $Z(\theta)$ and $\mu_\theta$ as the moment-generating function and exponential tilt of $\log G - \log F$. This yields real-analyticity of $\log Z$ on $(0, 1)$, $(\log Z)'(\theta) = E_{\mu_\theta}(\log G - \log F)$, the general parametric expectation derivative $\frac{d}{d\theta} E_{\mu_\theta}(H) = E_{\mu_\theta}(H_\theta) + \mathrm{Cov}_{\mu_\theta}(H, \log G - \log F)$, the local variance identity $(\log Z)''(\theta) = \mathrm{Var}_{\mu_\theta}(\log G - \log F)$, and convexity of $\log Z$ on $[0, 1]$.
- **Global Green representation & split-support refinement**: Combining the local variance identity with the one-dimensional Dirichlet Green representation formula on $[0, 1]$ gives the general split-support representation for any pair with $\int f g\,d\mu > 0$:
  $$\log\frac{\|f\|_p \|g\|_q}{\int f g\,d\mu} = \frac{1}{p}\log\frac{\int f^p\,d\mu}{\int_{\{0 < g\}} f^p\,d\mu} + \frac{1}{q}\log\frac{\int g^q\,d\mu}{\int_{\{0 < f\}} g^q\,d\mu} + \int_0^1 K_{1/q}(s)\,\mathrm{Var}_{\mu_s}(\log G - \log F)\,ds,$$
  which reduces to the paper's pure-variance identity if and only if $\{0 < f\} = \{0 < g\}$ holds $\mu$-a.e.
- **Corollaries & Gaussian verification**: Section 4 (Corollaries 4.1–4.4; prose: Section 3, Corollaries 3.1–3.4) recovers Hölder's inequality, its $\mu$-a.e. proportionality equality characterization $g^q = C f^p$ ($C > 0$), the quantitative strict Hölder bound $\int f g\,d\mu \le e^{-c/(2pq)} \|f\|_p \|g\|_q$ under a uniform variance lower bound $c > 0$, and convexity/curvature of $\log Z$. Section 5 (Section 5.1; prose: Section 4, Subsection 4.1) verifies every identity explicitly for $f(x) = e^{-a x^2}$ and $g(x) = e^{-b x^2}$ on $(\mathbb{R}, \mathrm{volume})$.

Sections 1–2 (Introduction) and Section 6 (Discussion and Future Directions; prose: Section 5) contain exposition and open heuristic questions without formal theorem statements.

## Module Structure

| Module | Source correspondence (`arXiv:2607.23255v1`) | Key declarations (`Papers.arxiv_2607_23255.*`) |
|:--- |:--- |:--- |
| `Papers/arxiv_2607_23255/Defs.lean` | Section 3 (`lines 387–485`, `529–545`, `819–860`) | `holderInterpDensity`, `holderLogRatio`, `holderPartitionZ`, `holderInterpMeasure`, `holderDeficit`, endpoint values & boundary limits |
| `Papers/arxiv_2607_23255/Green.lean` | Section 3 (`lines 508–522`, `713–789`) & Section 4 (`lines 1226–1258`) | `holderGreenKernel`, `intervalIntegral_holderGreenKernel_one_div`, `holderGreenKernel_representation_of_hasDerivWithinAt`, `holderGreenKernel_representation_of_convexOn` |
| `Papers/arxiv_2607_23255/VarianceIdentity.lean` | Section 3 (`lines 529–708`) | `holderSupportMeasure`, `mgf_holderSupportMeasure`, `tilted_holderSupportMeasure`, `hasDerivAt_log_holderPartitionZ`, `hasDerivAt_integral_holderInterpMeasure`, `iteratedDeriv_two_log_holderPartitionZ`, `convexOn_log_holderPartitionZ` |
| `Papers/arxiv_2607_23255/Representation.lean` | Section 3, Theorem 3.1 (`lines 431–524`, `792–928`) | `holderDeficit_eq_split_log_add_integral_variance`, `holderDeficit_eq_integral_variance`, `holderDeficit_eq_integral_variance_iff_ae_pos_iff`, counterexamples |
| `Papers/arxiv_2607_23255/Consequences.lean` | Section 4, Corollaries 4.1–4.4 (`lines 931–1330`) | `holder_inequality_of_variance_representation`, `holder_equality_iff`, `holder_quantitative_le_of_variance_ge`, `convexOn_log_holderPartitionZ_and_second_deriv` |
| `Papers/arxiv_2607_23255/GaussianExample.lean` | Section 5, Section 5.1 (`lines 1333–1505`) | `gaussianHolderRate`, `gaussianHolderPartitionZ_eq`, `gaussianHolderIteratedDeriv_two_log_Z`, `gaussianHolderInterpMeasure_eq`, `variance_sq_gaussianReal_zero`, `gaussianHolderVariance_eq`, `gaussianHolder_joint_nonvacuity_example` |
