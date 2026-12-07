# Arithmetic Selection Rules in Dispersionless Hamiltonian Systems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Fatma Aydogmus and Mustafa Mullahasanoglu, *Arithmetic selection rules in dispersionless Hamiltonian systems* (`arXiv:2608.11179v1`).

## Formalization Notes

The notes below record three algebraic and typographical discrepancies identified during the formalization of Fatma Aydogmus and Mustafa Mullahasanoglu, *Arithmetic selection rules in dispersionless Hamiltonian systems* (`arXiv:2608.11179v1`), together with compiling counterexamples and adjusted formulations in `Papers/arxiv_2608_11179/ErrataCounterexamples.lean` and `Papers/arxiv_2608_11179/SelectionRules.lean`.

### 1. Prefactor in the Zero-Curvature Lax Matrix $V$ (`\eqref{eq:levi-UV}`, Section 3.1, line 238)

- **Source statement**: In `\eqref{eq:levi-UV}`, the second Lax matrix for the full dispersive Levi system `\eqref{Levi}` is written as
  $$V = 2(\lambda + s) U + 2 \begin{pmatrix} \frac{1}{2}(u - v) & v \\ u & \frac{1}{2}(v - u) \end{pmatrix}_x, \qquad 2s = u + v + \frac{k}{2},$$
  with the off-diagonal entries of $U_t = V_x + [V, U]$ stated to reproduce `\eqref{Levi}`.
- **Note**: With the prefactor $2$ multiplying the derivative matrix, the off-diagonal entries of $V_x + [V, U]$ contain spurious $\mp 2\lambda u_x, \pm 2\lambda v_x$ terms and doubled second-derivative terms $\pm 2 u_{xx}, \mp 2 v_{xx}$:
  $$(V_x + [V, U])_{2,1} = 2 u_{xx} - 2\lambda u_x + \left(\frac{3}{2}u^2 + 3uv + \frac{3}{4}ku + \frac{1}{4}kv + \frac{1}{2}v^2\right)_x.$$
  Removing the extra factor of $2$ in front of the derivative matrix—setting
  $$V_{\mathrm{corr}} = 2(\lambda + s) U + \begin{pmatrix} \frac{1}{2}(u - v) & v \\ u & \frac{1}{2}(v - u) \end{pmatrix}_x$$
  —makes $(V_{\mathrm{corr}, x} + [V_{\mathrm{corr}}, U])_{2,1} = u_{xx} + (u^2 + 2uv + ku)_x$ and $(V_{\mathrm{corr}, x} + [V_{\mathrm{corr}}, U])_{1,2} = v_{xx} - (v^2 + 2uv + kv)_x$ hold identically for all $C^2$ fields $u, v$ and all $\lambda, k \in \mathbb{R}$.
- **Formalized counterexamples and repair**:
  - `levi_literal_counterexample_u_sin`: For $(u(x), v(x)) = (\sin x, 0)$, $k = 0$, $\lambda = 1$ at $x = 0$, $(V_x + [V, U])_{2,1}(0) = -2 \ne 0 = u_{xx}(0) + (u^2 + 2uv + ku)_x(0)$.
  - `levi_literal_counterexample_v_sin`: For $(u(x), v(x)) = (0, \sin x)$, $k = 0$, $\lambda = 1$ at $x = 0$, $(V_x + [V, U])_{1,2}(0) = 2 \ne 0 = -(-v_{xx}(0) + (v^2 + 2uv + kv)_x(0))$.
  - `levi_corrected_zeroCurvature_offDiag`: Proves the exact off-diagonal zero-curvature identities for $V_{\mathrm{corr}}$.

### 2. Sign and Factor in the Monomial Poisson Bracket Flux Potential (Eq. (49), Section 5, line 536)

- **Source statement**: Equation (49) expresses the Poisson bracket $\{I_{n,m}, I_{k,l}\}$ of two monomial charges $I_{i,j} = \int \pi^i \phi'^j\,dx$ as
  $$\{I_{n,m}, I_{k,l}\} = \int dx \left[\pi^{n+k-1}\phi'^{m+l-1}\left(\frac{(m-l)nk}{n+k-1} + \frac{m(m-1)k - l(l-1)n}{m+l-1}\right)\right]_x.$$
- **Note**: Direct differentiation of the variational derivatives $\delta I_{i,j}/\delta \phi = -(j \pi^i \phi'^{j-1})_x$ and $\delta I_{i,j}/\delta \pi = i \pi^{i-1} \phi'^j$ gives
  $$\frac{\delta I_{n,m}}{\delta \phi}\frac{\delta I_{k,l}}{\delta \pi} - \frac{\delta I_{n,m}}{\delta \pi}\frac{\delta I_{k,l}}{\delta \phi} = -(m - l) n k \, \pi^{n+k-2}\phi'^{m+l-2}\pi' - \big(m(m - 1)k - l(l - 1)n\big)\pi^{n+k-1}\phi'^{m+l-3}\phi''.$$
  When the second selection rule `\eqref{2ndASR}` holds, the two fractions inside eq. (49) are equal, so summing them with a plus sign produces $-2$ times the true flux potential $-\frac{(m-l)nk}{n+k-1}\pi^{n+k-1}\phi'^{m+l-1}$. The deduced second selection rule `\eqref{2ndASR}` (line 559) and the vanishing of $\{I_{n,m}, I_{k,l}\}$ on periodic fields are unaffected.
- **Formalized counterexample and repair**:
  - `eq49_flux_ratio_of_secondSelectionRule`: Proves that under `secondSelectionRule n m k l`, the literal flux potential in eq. (49) equals $-2$ times the exact flux potential `eq49FluxCorrected`.
  - `eq49_counterexample_pell_one_two`: On the smooth $2\pi$-periodic fields $\pi(x) = 2 + \sin x$, $\phi(x) = 2x - \cos x$ ($\phi'(x) = 2 + \sin x$) with Pell exponents $(n, m) = (1, 1)$ and $(k, l) = (2, 3)$, the literal flux potential at $x = 0$ is $-128$ (with spatial derivative $-320$), whereas the true flux potential is $64$ (with spatial derivative $160$).

### 3. Typographical Digit in the Eighth Pell Solution Pair (Section 5.1, line 617)

- **Source statement**: In Section 5.1 (line 617), the first eight positive integer solutions $(y, x)$ to $x^2 - 3y^2 = -2$ corresponding to $(i, j) = (1, 1), (2, 3), (6, 10), (21, 36), (77, 133), (286, 495), (1066, 1846), (3977, 6888)$ are listed with the 8th pair printed as $(7933, 13775)$.
- **Note**: For $(i_7, j_7) = (3977, 6888)$, the relations $y = 2i - 1$ and $x = 2j - 1$ give $y_7 = 2 \cdot 3977 - 1 = 7953$ (and $13775^2 - 3 \cdot 7953^2 = -2$, whereas $13775^2 - 3 \cdot 7933^2 = 953202 \ne -2$).
- **Formalized verification**: `pellSol_first_eight` in `Papers/arxiv_2608_11179/SelectionRules.lean` establishes the exact sequence of first eight pairs ending with `(7953, 13775)`.

## Source & Attribution

- **Title**: *Arithmetic selection rules in dispersionless Hamiltonian systems*
- **Author(s)**: Fatma Aydogmus, Mustafa Mullahasanoglu
- **Copyright**: Copyright © 2026 Fatma Aydogmus, Mustafa Mullahasanoglu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.11179 (`arXiv:2608.11179v1`); arXiv nlin.SI (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate calculations, and theorems in Sections 2–5 of `arXiv:2608.11179v1` are formalized in Lean 4.

## Module Structure

| Module | Source Section | Mathematical Content |
|:--- |:--- |:--- |
| `Papers/arxiv_2608_11179/Framework.lean` | Section 2 | Spatial/temporal derivatives, Euler–Lagrange variational derivatives, functional Poisson bracket $\{F, G\}$ on $L$-periodic fields, Hamilton's equations, exact-flux involution criterion, and $dI/dt = \{I, H\}$. |
| `Papers/arxiv_2608_11179/Motzkin.lean` | Section 3 | Motzkin Hamiltonian $H = \int (\pi^2\phi' + \pi\phi'^2)\,dx$, hydrodynamic equations, Motzkin polynomials $P_n(\alpha, \beta)$ and OEIS A001006 specialization, Narayana expansion, and cross-Hessian symmetry. |
| `Papers/arxiv_2608_11179/MotzkinIntegrability.lean` | Section 3 | Exact polynomial flux potentials $F_{n,m}$ and full Liouville integrability of the Motzkin charge hierarchy $\{I_n\}_{n \in \mathbb{N}}$. |
| `Papers/arxiv_2608_11179/LeviDispersionless.lean` | Section 3.1 | Dispersionless ($\epsilon = 0$) limit of the Levi system, shifted Motzkin polynomials $\bar{P}_n(\alpha, \beta) = P_n(\alpha, \beta + k)$ and binomial expansion, extended Motzkin integrability, Abelian zero-curvature limit, Bäcklund transformation to NLS, and differential substitution to DNLS. |
| `Papers/arxiv_2608_11179/BinomialModel.lean` | Sections 4 & 4.1 | Binomial charge hierarchy $I_n = \int \bar{P}^n\,dx$ for $\bar{P} = cuv + au + bv + k$, Lagrangian and Legendre transform, conservation and involution fluxes, affine factorization discriminant condition, and equivalence with dispersionless DNLS-I ($c \ne 0$). |
| `Papers/arxiv_2608_11179/BurgersReduction.lean` | Section 4.2 | Closed scalar conservation law $P_t = (3cP^2 + 4abP)_x$, inviscid Burgers transformation $U = -3c\bar{P} - 2(ab - ck)$, $c = 0$ linear advection limit, viscous Burgers deformation and Cole–Hopf linearization, and higher-order generalized Burgers conservation laws for $H = I_N$. |
| `Papers/arxiv_2608_11179/SelectionRules.lean` | Sections 5 & 5.1 | First and second arithmetic selection rules for monomial charges $I_{i,j} = \int \pi^i \phi'^j\,dx$, specializations $(r, s) = (2, 1)$ and $(2, 2)$, complete Diophantine classification for $(r, s) = (2, 3)$ via the negative Pell equation $x^2 - 3y^2 = -2$, and Liouville integrability of the Pell hierarchy. |
| `Papers/arxiv_2608_11179/ErrataCounterexamples.lean` | Sections 3.1 & 5 | Smooth counterexamples and adjusted formulations for intermediate prefactor/sign discrepancies in the zero-curvature matrix $V$ and the eq. (49) Poisson bracket flux potential (documented in `## Formalization Notes`). |
| `Papers/arxiv_2608_11179.lean` | All | Public umbrella module re-exporting all formalization modules. |
