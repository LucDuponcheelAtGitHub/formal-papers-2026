# Higher derivatives of the Gram function (`arXiv:2610.17349`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Marius Dundulis, Ramūnas Garunkštis, Antanas Laurinčikas, and Raivydas
Šimėnas, *Higher derivatives of the Gram function*, `arXiv:2610.17349` (`gramderivatives.tex`).

## Scope

- Every compiled definition, equation, intermediate bound, and all five formal results (**Theorem 1**,
  **Corollary 2**, **Theorem 3**, **Theorem 4**, and **Corollary 5**) in
  `gramderivatives.tex` are formalized with zero `sorry`s under
  standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Note: The closing paragraph of Section 1 in `gramderivatives.tex` (lines 221–228) formulates an
  unproved conditional universality statement assuming the unproved second-moment conjecture `(7)`;
  it is a conjecture/discussion remark rather than a theorem of the paper.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers.arxiv_2610_17349.DeltaIntegral`](Papers/arxiv_2610_17349/DeltaIntegral.lean) | Sawtooth function $\rho(u) = 1/2 - \{u\}$, antiderivative $\sigma(u) = \int_0^u \rho(z)\,dz$ with $0 \le \sigma(u) \le 1/8$, remainder $\delta(t)$, main term $\varphi(t)$, and Binet-formula identity relating `RiemannSiegel.theta t` and $\delta(t)$. |
| [`Papers.arxiv_2610_17349.DeltaDerivatives`](Papers/arxiv_2610_17349/DeltaDerivatives.lean) | Integration-by-parts representation $j(t) = 2\int_0^\infty \frac{\sigma(u)(u+1/4)}{((u+1/4)^2+(t/2)^2)^2}\,du$, $C^\infty$-smoothness of $j(t)$, and Leibniz differentiation under the integral sign giving $j^{(k)}(t) = O(t^{-k-2})$. |
| [`Papers.arxiv_2610_17349.ThetaAndS`](Papers/arxiv_2610_17349/ThetaAndS.lean) | Piecewise-constant `StepFunction` class, $S(t) = \varphi(t) - \frac{1}{\pi}\delta(t) + F(t)$, first derivative `(6)`, **Theorem 1** (`isBigO_iteratedDeriv_S_sub`), and **Corollary 2** (`isBigO_iteratedDeriv_theta_sub`). |
| [`Papers.arxiv_2610_17349.GramAsymptotics`](Papers/arxiv_2610_17349/GramAsymptotics.lean) | Strict monotonicity of $\vartheta(t)$ for $t \ge 7$, implicit Gram function $t_u$ (`eq:gramimplicit`), smoothness `contDiffOn_gram`, value asymptotic `(9)` (`isLittleO_gram_sub`), and first-derivative asymptotic `(10)` (`isLittleO_deriv_gram_sub`). |
| [`Papers.arxiv_2610_17349.GramDerivatives`](Papers/arxiv_2610_17349/GramDerivatives.lean) | Inductive Faà di Bruno partition analysis for $\vartheta(t_u) = (u - 1)\pi$ and **Theorem 3** (`isLittleO_iteratedDeriv_gram_sub`) for $t_u^{(n)}$ ($n \ge 2$). |
| [`Papers.arxiv_2610_17349.GramPowerDerivatives`](Papers/arxiv_2610_17349/GramPowerDerivatives.lean) | Faà di Bruno asymptotics for $\frac{d^n}{du^n}(t_u^n)$ (`isLittleO_iteratedDeriv_gram_pow_n`) and $\frac{d^{n+1}}{du^{n+1}}(t_u^n)$ (`isLittleO_iteratedDeriv_gram_pow_succ`), and eventual negativity of $(t_u^n)^{(n+1)}$. |
| [`Papers.arxiv_2610_17349.UniformDistribution`](Papers/arxiv_2610_17349/UniformDistribution.lean) | Definitions of uniform distribution mod 1 (`IsUDModOne`) and continuous uniform distribution mod 1 (`IsCUDModOne`), Abel summation, and discrete and continuous Weyl criteria (`isUDModOne_of_weyl`, `weyl_of_isUDModOne`, `isCUDModOne_of_weyl`). |
| [`Papers.arxiv_2610_17349.UniformDistributionCriteria`](Papers/arxiv_2610_17349/UniformDistributionCriteria.lean) | Van der Corput difference theorem (`isUDModOne_of_diff`), Fejér's theorem (`isUDModOne_of_deriv_tendsto_zero`), higher-derivative criterion (`isUDModOne_of_iteratedDeriv`, Kuipers–Niederreiter Ch. 1, Thm. 3.5), and continuous uniform distribution criterion (`isCUDModOne_of_ae_shift_and_dilate`, Kuipers–Niederreiter Ch. 1, Thm. 9.6). |
| [`Papers.arxiv_2610_17349.GramUniformDistribution`](Papers/arxiv_2610_17349/GramUniformDistribution.lean) | Power function `gramPow n u = (gram u) ^ n`, equivalence with `Real.IsEquidistributedModOne`, **Theorem 4** (`isUDModOne_gramPow` and `isEquidistributedModOne_gramPow`), and **Corollary 5** (`isCUDModOne_gramPow`). |

## Source-to-Lean Correspondence

| Paper Reference (`gramderivatives.tex`) | Lean Declaration (`Papers.arxiv_2610_17349.*`) |
|:--- |:--- |
| `(1)`–`(3)` $N(t) = \frac{1}{\pi}\vartheta(t) + 1 + S(t)$ and $S(t)$ representation | `phi`, `riemannSiegelTheta_eq_delta_sub`, `StepFunction`, `S` |
| `(4)` Remainder $\delta(t)$ and $\rho(u) = 1/2 - \{u\}$ | `rho`, `sigma`, `sigma_bounds`, `deltaIntegral`, `delta` |
| `(5)` First derivative $S'(t) = -\frac{1}{2\pi}\log\frac{t}{2\pi} + O(t^{-2})$ | `isBigO_deriv_S_sub` |
| **Theorem 1** (`theorem:sderivative`, `(6)`): $n$-th derivative of $S(t)$ ($n \ge 2$) | `isBigO_iteratedDeriv_S_sub` |
| **Corollary 2** (`corollary:thetanderivative`, `(7)`): $n$-th derivative of $\vartheta(t)$ ($n \ge 2$) | `isBigO_iteratedDeriv_theta_sub` |
| `(8)` Implicit definition $\vartheta(t_u) = (u - 1)\pi$ for $u \ge \vartheta(7)/\pi + 1$ | `gramThreshold`, `gram`, `strictMonoOn_theta_Ici_seven`, `theta_gram` |
| `(9)` Asymptotic $t_u = \frac{2\pi u}{\log u}\bigl(1 + (1 + o(1))\frac{\log\log u}{\log u}\bigr)$ | `isLittleO_gram_sub` |
| `(10)` First derivative $\frac{dt_u}{du} = \frac{2\pi}{\log u}\bigl(1 + (1 + o(1))\frac{\log\log u}{\log u}\bigr)$ | `isLittleO_deriv_gram_sub` |
| **Theorem 3** (`theorem:gramnthderivative`): $n$-th derivative of $t_u$ ($n \ge 2$) | `gramLeading`, `isLittleO_iteratedDeriv_gram_sub` |
| **Theorem 4** (`thm:gramunifdist`): $\{t_k^n\}_{k=1}^\infty$ is u.d. mod 1 ($n \ge 1$) | `gramPow`, `isUDModOne_gramPow`, `isEquidistributedModOne_gramPow` |
| **Corollary 5** (`prop:gramcontunifdist`): $t_u^n$ is c.u.d. mod 1 ($n \ge 1$) | `isCUDModOne_gramPow` |

## Formalization Notes

- **Paper**: Marius Dundulis, Ramūnas Garunkštis, Antanas Laurinčikas, Raivydas Šimėnas, *Higher derivatives of the Gram function*, `arXiv:2610.17349` (`gramderivatives.tex`).

None.

## Source & Attribution

- **Title**: *Higher derivatives of the Gram function*
- **Author(s)**: Marius Dundulis, Ramūnas Garunkštis, Antanas Laurinčikas, Raivydas Šimėnas
- **Copyright**: Copyright © 2026 Marius Dundulis, Ramūnas Garunkštis, Antanas Laurinčikas, Raivydas Šimėnas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.17349 (`arXiv:2610.17349v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
