# Probabilistic Geodesic Flow Matching on Location-Scale Families

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zeyuan Yu, Zhi Chang, and Shiwei Lan, *Probabilistic Geodesic Flow
Matching on Location-Scale Families* (`arXiv:2609.34613v1`), compiled against Lean `v4.36.0`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record five minor statement discrepancies found in the compiled LaTeX source of
Zeyuan Yu, Zhi Chang, and Shiwei Lan, *Probabilistic Geodesic Flow Matching on Location-Scale
Families* (`arXiv:2609.34613v1`, files `pgFM_arXiv.tex` and its
included appendix `anisotropic_geodesic.tex`). Each discrepancy is
accompanied in `Papers/arxiv_2609_34613/Errata.lean` by a Lean 4 counterexample theorem under the
paper's standing hypotheses and a non-vacuity witness for the amended statement.

### 1. Missing Variance Scaling Factor in Proposition 3.1

- **Source location**: Proposition 3.1 (`pgFM_arXiv.tex:583–592`) and its appendix proof
  (`pgFM_arXiv.tex:2474–2500`, specifically lines `2481` and `2498`).
- **Note**: For a location–scale family standardized so that $p_0$ has zero mean and
  identity covariance (such as the Gaussian $q = 2$), the Euclidean kinetic energy of a conditional
  path $(\mu_t, \sigma_t)$ is $\int_0^1 (\|\dot\mu_t\|^2 + d\dot\sigma_t^2)\,dt$, giving minimal
  energy $\|\mu_1 - \mu_0\|^2 + d|\sigma_1 - \sigma_0|^2$. However, for the paper's isotropic
  exponential power family $\mathcal{P}_q(\mu, \sigma^2 I_d)$ (`pgFM_arXiv.tex:391–396`), the
  coordinate second moment equals `expPowerVarScale d q` $\cdot \sigma^2$ rather than $\sigma^2$
  when $q \neq 2$, where
  $$s_{q,d} = \frac{2^{2/q}}{d}\frac{\Gamma((d+2)/q)}{\Gamma(d/q)}.$$
  Thus the true kinetic energy along $\mathcal{P}_q(\mu_t, \sigma_t^2 I_d)$ is
  $\int_0^1 (\|\dot\mu_t\|^2 + d\,s_{q,d}\,\dot\sigma_t^2)\,dt$, with minimal value
  $\|\mu_1 - \mu_0\|^2 + d\,s_{q,d}\,|\sigma_1 - \sigma_0|^2$.
- **Counterexample (`Papers.arxiv_2609_34613.erratum_prop_minengy_unscaled_false`)**: Taking
  $d = 1$, $q = 1$, $\mu_0 = \mu_1 = 0$, $\sigma_0 = 1$, and $\sigma_1 = 1/2$, we have $s_{1,1} = 8$
  (`expPowerVarScale 1 1 = 8`). The affine OT interpolant achieves the unique minimal energy $2$,
  whereas the unscaled formula $\|\mu_1 - \mu_0\|^2 + d|\sigma_1 - \sigma_0|^2$ evaluates to $1/4$.
- **Repair (`Papers.arxiv_2609_34613.isoExpPower_minEnergy`, witness `erratum_prop_minengy_repair_witness`)**:
  Including the factor $s_{q,d}$ in the minimal energy makes the statement exact for all $q > 0$,
  while specializing cleanly to $\|\mu_1 - \mu_0\|^2 + d|\sigma_1 - \sigma_0|^2$ at $q = 2$
  (`isoExpPower_two_minEnergy`, since $s_{2,d} = 1$).

### 2. Dimension–Shape Regularity Condition in Lemma A.1 and Appendix C

- **Source location**: Section 4 (`pgFM_arXiv.tex:654`), Lemma A.1 in Appendix A
  (`pgFM_arXiv.tex:2555–2576`), and the univariate Fisher metric formula in Appendix C
  (`anisotropic_geodesic.tex:49`).
- **Note**: The paper states the exponential power location Fisher information constant as
  $$c_\mu(d, q) = \frac{2^{-2/q}}{d}\frac{\Gamma((d - 2)/q + 2)}{\Gamma(d/q)}\,q^2$$
  for general $q > 0$ without noting the condition $(d - 2)/q + 2 > 0$. While $(d - 2)/q + 2 > 0$
  holds automatically for every $q > 0$ when $d \ge 2$, in dimension $d = 1$ (which applies both
  to the $d = 1$ isotropic case and to every univariate factor of the anisotropic model in
  Appendix C, `anisotropic_geodesic.tex:49`), the argument $2 - 1/q$ is positive if and only if
  $q > 1/2$.
- **Counterexamples (`erratum_lem_frmetric_score_not_integrable`, `erratum_lem_frmetric_neg_const_witness`)**:
  - At $d = 1, q = 1/2$, we have $(d - 2)/q + 2 = 0$, the symbolic formula assigns
    `expPowerFisherLocConst 1 (1 / 2) = 0` (at a pole of $\Gamma$), and the squared location score
    fails to be integrable under $\mathcal{P}_{1/2}(0, 1)$.
  - At $d = 1, q = 2/5$, we have $\Gamma(-1/2) < 0$ so `expPowerFisherLocConst 1 (2 / 5) < 0`.
- **Repair (`isoExpPower_fisherRao_metric`, `isoExpPower_fisherRao_metric_of_two_le`, `anisoFisherNormSq`, witness `erratum_lem_frmetric_repair_witness`)**:
  Requiring $0 < (d - 2)/q + 2$ (equivalently $1/2 < q$ in `AnisotropicFisher`/`AnisotropicGeodesic`/`AnisotropicFlow`,
  and automatically discharged for all $q > 0$ when $d \ge 2$) guarantees integrability and
  positivity of $c_\mu(d, q)$.

### 3. Pointwise-in-$t$ Collapse vs. Time Reparametrization in the Sinusoidal Limit

- **Source location**: Section 3.2 (Equation (17), `pgFM_arXiv.tex:646`) and Section 4
  (Equation (21) and following discussion, `pgFM_arXiv.tex:871–876`).
- **Note**: In the aspect-matched boundary case $\|x_1\| = \lambda = \sqrt{c_\sigma/c_\mu}$
  with $\mu_0 = 0, \sigma_0 = 1, \sigma_1 = \sigma_{\min} \downarrow 0$, `pgFM_arXiv.tex:871–876`
  observes $\mu_c \to 0$ and $R \to \lambda$, and writes that the conditional flow
  $\psi_t(x) = x(t)\,x_1/\|x_1\| + (R/\lambda)\sin\theta(t)\,x$ converges to
  $\cos\theta(t)\,x_1 + \sin\theta(t)\,x$, "which is exactly the sinusoidal path Equation (17)
  with $\theta(t) = \pi(1-t)/2$". However, along the unit-interval geodesic schedule
  $\theta(t) = 2\arctan(e^{Lt}\tan(\theta_0/2))$, the Fisher–Rao log-speed satisfies
  $L \to -\infty$ as $\sigma_{\min} \to 0^+$. Consequently, for every fixed $t \in (0, 1]$,
  $\theta(t) \to 0$ (not $\pi(1-t)/2$), so $\mu_t \to x_1$, $\sigma_t \to 0$, and $\psi_t(x) \to x_1$
  collapses pointwise onto the target $x_1$. Only the **geometric semicircle curve** (via a strictly
  increasing time reparametrization $s_{\sigma_{\min}}(t)$ solving $\theta(s_{\sigma_{\min}}(t)) = \pi(1-t)/2$
  on $t \in [0, 1)$, paired with $s = 1$ at $t = 1$) converges to the sinusoidal path
  `affineFlow (sinusoidalLoc x₁) sinusoidalScale`.
- **Counterexamples (`erratum_sinusoidal_limit_collapse_false`, `erratum_sinusoidal_limit_collapse_witness`)**:
  - For every dimension $d$, shape $q$, and target $x_1$ with $c_\mu > 0$, $c_\sigma > 0$, and
    $\|x_1\| = \lambda$, `semicircleLogSpeed d q ‖x₁‖ 1 σ_min → -∞`, and for every fixed
    $t \in (0, 1]$ we have $\theta(t) \to 0$, $\mu_t \to x_1$, $\sigma_t \to 0$, and
    $\psi_t(x) \to x_1$, which differs strictly from `sinusoidalLoc x₁ t`, `sinusoidalScale t`,
    and `affineFlow (sinusoidalLoc x₁) sinusoidalScale t 0` for all $t \in (0, 1)$.
  - Concretely at $d = 2, q = 2$ ($\lambda = 2$, $x_1 = (2, 0)$), $t = 1/2$, and $x = 0$,
    $\theta(1/2) \to 0 \neq \pi/4$, $\sigma_{1/2} \to 0 \neq \cos(\pi/4)$, and
    $\psi_{1/2}(0) \to x_1 \neq \sin(\pi/4)\,x_1$.
- **Repair (`tendsto_semicircle_sinusoidal_limit`, witness `erratum_sinusoidal_limit_repair_witness`)**:
  Evaluating along the strictly increasing reparametrization
  $s_{\sigma_{\min}}(t) = L^{-1}\log(\tan(\pi(1-t)/4)/\tan(\theta_0/2))$ for $t \in [0, 1)$
  (and $s = 1$ at $t = 1$), together with $\mu_c \to 0$, $R \to \lambda$, $\theta_0 \to \pi/2$,
  $\theta_1 \to 0$, and invariance of the semicircle locus, yields exact convergence to
  `affineFlow (sinusoidalLoc x₁) sinusoidalScale`.

### 4. Signed Speed, `sgn(x₁)` Factor, and Omitted Zero Branch in Appendix C

- **Source location**: Appendix C (`anisotropic_geodesic.tex:170` and `anisotropic_geodesic.tex:203–230`).
- **Note**: Three related coordinate slips appear in the anisotropic formulas of Appendix C:
  1. Line `170` drops the absolute value around $L_i$ in the symmetric boundary formula
     $L_i = \mathrm{arcosh}(\dots)$, whereas $L_i = \log(\tan(\theta_{1,i}/2)/\tan(\theta_{0,i}/2))$
     is signed and satisfies $|L_i| = \mathrm{arcosh}(\dots)$.
  2. The conditional vector field and conditional flow formulas (lines `203–230`) multiply
     $(\mu_{c,i} + R_i \cos\theta_i(t))$ and $(R_i + \mu_{c,i} \cos\theta_i(t))$ by an extra
     factor $\mathrm{sgn}(x_{1,i})$. Because $\mu_{c,i}$ and $R_i \cos\theta_i(t)$ already
     inherit the sign of $\Delta_i = x_{1,i} - 0 = x_{1,i}$ from the coordinate semicircle
     parametrization, multiplying by $\mathrm{sgn}(x_{1,i})$ sends negative coordinates
     $x_{1,i} < 0$ to $+|x_{1,i}| = -x_{1,i}$ at $t = 1$ and breaks the ODE
     $\dot\psi_t = u_t(\psi_t \mid x_1)$.
  3. The simplified conditional vector field and flow formulas (`211–230`) omit the vertical
     $x_{1,i} = 0$ branch ($\sigma_{t,i} = \sigma_{\min}^t$, $\psi_{t,i}(x) = \sigma_{\min}^t x_i$,
     $u_{t,i}(x \mid 0) = \log(\sigma_{\min})\,x_i$), whereas line `207` contains an indicator
     $1_{x_{1,i}\neq 0}$ and lines `119–122`, `195–197` treat $\Delta_i = 0$ separately.
- **Counterexamples (`erratum_aniso_speed_missing_abs_false`, `erratum_aniso_cond_sign_false`, `erratum_aniso_cond_zero_vertical_witness`)**:
  - For $q = 2, x_{1,i} = 1, \sigma_0 = 1, \sigma_{\min} = 1/2$, `anisoCoordSignedSpeed 2 0 1 1 (1 / 2) < 0`
    while `anisoCoordLogLength 2 0 1 1 (1 / 2) > 0`.
  - For $d = 1, q = 2, \sigma_{\min} = 1/2, x_1 = (-1)$, the literal `paperAnisoCondFlow` evaluates
    to $+1 \neq -1$ at $t = 1$, `paperAnisoCondVectorField` disagrees with `anisoVectorField` at
    $(t, x) = (0, 0)$, and `paperAnisoCondFlow` fails the ODE with `anisoVectorField` at $t = 1$.
  - At $x_1 = 0$, the repaired conditional flow moves strictly along $\sigma_{\min}^t x_i$ with
    nonzero drift $\log(\sigma_{\min})\,x_i$.
- **Repair (`abs_anisoCoordSignedSpeed_eq_logLength`, `anisoCondVectorField`, `anisoCondFlow`, `anisoCondVectorField_eq_vectorField`, `anisoCondFlow_eq_affineFlow_and_hasDerivAt`, witness `erratum_aniso_repair_witness`)**:
  Retaining $|L_i|$, omitting the extra $\mathrm{sgn}(x_{1,i})$ factor, and branching explicitly on
  $x_{1,i} = 0$ restores exact agreement with `anisoAffineFlow`, `anisoVectorField`, endpoint
  conditions, and the ODE at all $x_1 \in \mathbb{R}^d$.

### 5. Infimum Equality and Bounded Support in Theorem A.1

- **Source location**: Theorem A.1 in Appendix A (`pgFM_arXiv.tex:2770–2781`) and its proof
  (`pgFM_arXiv.tex:2785–2807`, especially lines `2776` and `2803–2806`).
- **Note**: Two missing hypotheses appear in Theorem A.1:
  1. Line `2776` states $C = \inf_\theta \mathcal{L}_{\mathrm{CFM}}(\theta)$ unconditionally,
     whereas the decomposition $\mathcal{L}_{\mathrm{CFM}}(\theta) = \mathcal{L}_{\mathrm{FM}}(\theta) + C$
     implies only $C \le \inf_\theta \mathcal{L}_{\mathrm{CFM}}(\theta)$, with equality iff the model
     family satisfies the expressivity condition $\inf_\theta \mathcal{L}_{\mathrm{FM}}(\theta) = 0$
     (which fails for restricted parametrizations such as a singleton or zero network class).
  2. Finiteness of the scale envelope $\sup_{t\in[0,1],\,x_1\in\mathrm{supp}(q)} \sigma_t(x_1)^2$
     along the Poincaré semicircle requires $q$ to have bounded support ($\|x_1\| \le M$ $q$-a.e.);
     along the geodesic, $\sigma_{1/2}(x_1)^2$ grows quadratically in $\|x_1\|$.
- **Counterexamples (`erratum_thm_CFMbound_inf_equality_false`, `erratum_thm_CFMbound_unbounded_scale_for_gaussian`)**:
  - On $q_{\mathrm{data}} = \delta_0$ (`M = 0`) with the constant-zero single-parameter model $v \equiv 0$,
    $C = 0 < \inf_\theta \mathcal{L}_{\mathrm{CFM}}(\theta)$.
  - For 1D standard Gaussian data $q_{\mathrm{data}} = \mathcal{P}_2(0, 1)$, the midpoint scale
    satisfies $\sigma_{1/2}(x_1)^2 = \|x_1\|^2 / 9 + 1/2$, so $\{x_1 \mid B < \sigma_{1/2}(x_1)\}$
    has strictly positive $q_{\mathrm{data}}$-measure for every $B \in \mathbb{R}$.
- **Repair (`iInf_cfmLoss_eq_posteriorVecFieldVar_iff`, `posteriorVecFieldVar_le_fisherRaoFlowEnergy`, `poincareGeodesic_cfmBound`, witness `erratum_thm_CFMbound_repair_witness`)**:
  Separating the unconditional inequality $C \le \inf_\theta \mathcal{L}_{\mathrm{CFM}}(\theta)$
  from the equivalence $C = \inf_\theta \mathcal{L}_{\mathrm{CFM}}(\theta) \iff
  \inf_\theta \mathcal{L}_{\mathrm{FM}}(\theta) = 0$, bounding $\sigma_t(x_1)^2$ explicitly by
  $1 + \frac{c_\mu M^2}{4 c_\sigma}$ when $\|x_1\| \le M$ $q$-a.e. and $0 < \sigma_{\min} \le 1$,
  and requiring bounded data support makes all three parts of Theorem A.1 exact.

## Source & Attribution

- **Title**: *Probabilistic Geodesic Flow Matching on Location-Scale Families*
- **Author(s)**: Zeyuan Yu, Zhi Chang, Shiwei Lan
- **Copyright**: Copyright © 2026 Zeyuan Yu, Zhi Chang, Shiwei Lan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.34613 (`arXiv:2609.34613v1`); arXiv stat.ML (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Axiom hygiene**: Every theorem in `Papers.arxiv_2609_34613` and the supporting library modules in
  `PaperLib.Probability.Distributions.ExponentialPower.*` is proved strictly under standard Lean
  axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or external theorem
  postulates.
- **Mathematical coverage**: All definitions, propositions, lemmas, theorems, and mathematical
  remarks in the compiled preprint (`pgFM_arXiv.tex` through `\end{document}` and its included
  section `anisotropic_geodesic.tex`) are formalized inside `namespace Papers.arxiv_2609_34613`:
  - Section 2: location–scale families, multivariate exponential power distributions
    $\mathcal{P}_q(\mu, \Sigma)$, Gaussian reduction at $q = 2$, and Proposition 2.1 (moments,
    covariance, generative radial/spherical decomposition, and exponential-power characterization).
  - Section 3: Theorem 3.1 (location–scale continuity equation and pushforward), Theorem 3.2
    (exact affine conditional flow and ODE uniqueness), Proposition 3.1 (minimal-energy OT
    interpolant path), and Section 3.2 (sinusoidal interpolant energy comparison).
  - Section 4 & Appendix A (including the hyperbolic parametrization remark): Lemma A.1
    (Fisher information matrix and Fisher–Rao metric of $\mathcal{P}_q(\mu, \sigma^2 I)$), Theorem
    4.1 (Poincaré semicircle geodesic minimization, Euler–Lagrange equations, hyperbolic
    $\mathrm{sech}/\tanh$ reparametrization, conditional flow, hybrid OT/PG flow, pointwise
    collapse, and time-reparametrized sinusoidal limit as $\sigma_{\min} \to 0^+$).
  - Appendix C (`anisotropic_geodesic.tex`): product exponential power density, per-coordinate
    Fisher metric, decoupled Euler–Lagrange equations, coordinate-wise Poincaré semicircle and
    vertical geodesics, hyperbolic parametrization, additive Fisher–Rao distance/energy,
    conditional vector field, and affine conditional flow.
  - Appendix A (Theorem A.1 and Remark 7): Bayesian CFM–FM orthogonal variance decomposition,
    optimality characterization, variance/energy upper bounds, OT posterior variance hump
    factorization, and full specialization of Theorem A.1 to the Poincaré geodesic path on
    bounded-support data.
- **Repaired minor statement discrepancies**: Five minor omissions/typos in the preprint are
  repaired with exact conditions, compiling counterexamples, and non-vacuity witnesses in
  `Papers/arxiv_2609_34613/Errata.lean` (detailed in `## Formalization Notes`):
  1. Variance scaling factor $s_{q,d}$ in Proposition 3.1 for general $q \neq 2$.
  2. Dimension–shape Fisher regularity threshold $(d - 2)/q + 2 > 0$ (i.e. $q > 1/2$ when $d = 1$)
     in Lemma A.1 and Appendix C.
  3. Pointwise-in-$t$ collapse ($\theta(t) \to 0$, $\psi_t(x) \to x_1$) versus monotone
     time-reparametrized curve-trace convergence in the Section 4 sinusoidal limit
     (`pgFM_arXiv.tex:646, 871–876`).
  4. Missing $|\cdot|$ on $L_i$ in Appendix C (`anisotropic_geodesic.tex:170`), spurious
     $\mathrm{sgn}(x_{1,i})$ factor in the conditional vector field and flow formulas, and omitted
     $x_{1,i} = 0$ vertical branch.
  5. Expressivity hypothesis $\inf_\theta \mathcal{L}_{\mathrm{FM}}(\theta) = 0$ and bounded data
     support in Theorem A.1.
- **Non-theorem content**: Empirical simulations and benchmarks in Section 5 and Appendix B,
  the qualitative method taxonomy comparison table, illustrative figures, and commented-out or
  post-`\end{document}` TeX drafts contain no mathematical theorems and are outside the scope of
  formalization.

## Module Map

### Supporting Library Modules (`PaperLib`)

| Module | Contents |
|:--- |:--- |
| `PaperLib.Probability.Distributions.ExponentialPower.Basic` | Multivariate exponential power density, normalization constant, probability measure, radial/spherical law, and Gaussian equivalence at $q = 2$ |
| `PaperLib.Probability.Distributions.ExponentialPower.Moments` | Variance scaling factor $s_{q,d}$, mean, covariance, and radial second moments |
| `PaperLib.Probability.Distributions.ExponentialPower.FisherMetric` | Location/scale score functions, exact Fisher–Rao metric constants $c_\mu(d, q)$ and $c_\sigma(d, q)$, and Fisher information identities |

### Paper Modules (`Papers/arxiv_2609_34613/`)

| Module | Contents |
|:--- |:--- |
| `Papers.arxiv_2609_34613` | Umbrella re-exporting all twelve paper submodules |
| `Papers.arxiv_2609_34613.Basic` | Location–scale pushforward, isotropic $\mathcal{P}_q(\mu, \sigma^2 I)$ properties (Proposition 2.1), Fisher–Rao metric specialization (Lemma A.1), vector fields, energies, and Fisher scale bound |
| `Papers.arxiv_2609_34613.LocationScaleFlow` | Continuity equation (Theorem 3.1), affine flow & ODE uniqueness (Theorem 3.2), repaired OT minimal energy (Proposition 3.1), and sinusoidal interpolant energy (Section 3.2) |
| `Papers.arxiv_2609_34613.PoincareSemicircle` | Poincaré semicircle geodesic parametrization, angle ODE, signed speed, and $\mathrm{arcosh}$ Fisher–Rao length (Theorem 4.1) |
| `Papers.arxiv_2609_34613.PoincareGeodesic` | Poincaré geodesic Euler–Lagrange verification, Fisher–Rao energy minimization, and bounded-support scale bounds (Theorem 4.1) |
| `Papers.arxiv_2609_34613.PoincareGeodesicFlow` | Hyperbolic $\mathrm{sech}/\tanh$ equivalence, conditional and hybrid OT/PG flows, and reparametrized sinusoidal limit (Section 4) |
| `Papers.arxiv_2609_34613.AnisotropicFisher` | Product univariate exponential power density, affine pushforward, and block-diagonal anisotropic Fisher information (Appendix C) |
| `Papers.arxiv_2609_34613.AnisotropicGeodesic` | Per-coordinate semicircle and vertical geodesics, coordinate ODEs, hyperbolic equivalence, and additive Fisher–Rao distance (Appendix C) |
| `Papers.arxiv_2609_34613.AnisotropicFlow` | Anisotropic Fisher–Rao energy minimization, coordinate continuity equation, affine ODE uniqueness, and repaired conditional flow (Appendix C) |
| `Papers.arxiv_2609_34613.VarianceDecomposition` | Conditional vector field variance, Bayesian disintegration, marginal vector field $L^2$ regularity, and CFM/FM objective definitions (Theorem A.1) |
| `Papers.arxiv_2609_34613.CFMOptimality` | Orthogonal CFM–FM variance decomposition and infimum optimality characterization (Theorem A.1) |
| `Papers.arxiv_2609_34613.VarianceBound` | Moment/Fisher–Rao variance bounds, OT energy-hump factorization (Remark 7), and full Theorem A.1 Poincaré geodesic specialization |
| `Papers.arxiv_2609_34613.Errata` | Compiling counterexamples and non-vacuity repair witnesses for the five documented source discrepancies |
