# Complex-Time Parametrization of Evanescent Tunneling and Transmission Delay in non-Hermitian Scattering (`arXiv:2608.21435v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, derivations, and results of `arXiv:2608.21435v1` inside `namespace Papers.arxiv_2608_21435`.

## Formalization Notes

Source: Iulia-Maria Daia, *Complex-Time Parametrization of Evanescent Tunneling and Transmission Delay in non-Hermitian Scattering*, `arXiv:2608.21435v1` (`main.tex`).

All core mathematical constructions and conclusions of `arXiv:2608.21435v1` hold as stated. During formalization, three minor typographical or pointwise phrasing slips in intermediate formulas were identified and verified with concrete counterexamples and exact amended statements in `namespace Papers.arxiv_2608_21435`:

1. **Singular-value characteristic equation exponent (Section 4.3, `main.tex:383`–`388`, Eq. `\eqref{SVD}`)**:
   - **Source text**: Line `383` writes *"Solving the characteristic equation $(\det(g^* g - \sigma I) = 0)$ yields the following singular values: $\sigma_1 = 2,\ \sigma_2 = 0$"*.
   - **Observation**: For the isolated $2 \times 2$ complex-time block $g_{\text{complex-time}} = \begin{pmatrix} -1 & -i \\ -i & 1 \end{pmatrix}$, the Gram matrix is $g^* g = \begin{pmatrix} 2 & 2i \\ -2i & 2 \end{pmatrix}$, whose eigenvalues (roots of $\det(g^* g - \lambda I) = \lambda(\lambda - 4) = 0$) are $\lambda_1 = 4$ and $\lambda_2 = 0$. The singular values $\sigma_1 = \sqrt{4} = 2$ and $\sigma_2 = \sqrt{0} = 0$ stated in Eq. `\eqref{SVD}` are exact, whereas the inline parenthetical characteristic equation omits the square on $\sigma$ ($\det(g^* g - \sigma^2 I) = 0$ rather than $\det(g^* g - \sigma I) = 0$): at $\sigma = 2$, $\det(g^* g - 2 I) = -4 \neq 0$.
   - **Lean verification**: `extendedTimeBlock_gram_charpoly`, `extendedTimeBlock_eigenvalues₀`, `extendedTimeBlock_singularValues`, and counterexample `extendedTimeBlock_gram_sub_two_det_ne_zero` in `Papers/arxiv_2608_21435/Metric.lean`.

2. **Intermediate exponent in Region III velocity norm evaluation (Section 6, `main.tex:1108`)**:
   - **Source text**: Substituting $\theta = -\frac{\pi}{2}$ and $\frac{d\theta}{d|\tau|} = 0$ into Eq. `\eqref{finalUsquared}` ($U^2 = -c^2 e^{2i\theta}[1 - |\tau|^2 (d\theta/d|\tau|)^2 + 2i|\tau|(d\theta/d|\tau|)]$), line `1108` writes the intermediate step $-c^2 \cdot e^{2i\cdot\pi}[1 - \dots] = -c^2 \cdot (-1) = +c^2$, whereas six lines below (`main.tex:1114`) the corresponding momentum norm equation writes the intended factor $e^{-i\pi} = -1$.
   - **Observation**: Because $e^{2i\pi} = +1$, the literal expression $-c^2 e^{2i\pi}$ evaluates to $-c^2 \neq +c^2$ for $c \neq 0$. Evaluating Eq. `\eqref{finalUsquared}` at $\theta = -\frac{\pi}{2}$ gives $2i\theta = -i\pi$ and $e^{-i\pi} = -1$, confirming the stated conclusion $U^2 = +c^2$ (and $P^2 = +m^2 c^2$).
   - **Lean verification**: Repaired evaluation `regionIII_velocityNormSq` and `regionIII_momentumNormSq`, together with counterexample `regionIII_exp_two_pi_slip_counterexample` in `Papers/arxiv_2608_21435/QuantumTunneling.lean`.

3. **Pointwise vs. pathwise non-real values of $U^2$ and $P^2$ in Regions II and IV (Section 6, `main.tex:1091` and `main.tex:1145`)**:
   - **Source text**: In Region II ($-\frac{\pi}{2} < \theta < 0$, $\frac{d\theta}{d|\tau|} < 0$, `main.tex:1091`) and Region IV ($-\frac{\pi}{2} < \theta < 0$, $\frac{d\theta}{d|\tau|} > 0$, `main.tex:1145`), the prose notes that $U^2$ and $P^2$ evaluate to a complex (non-real) value because the bracket term $2i|\tau|\frac{d\theta}{d|\tau|}$ is non-zero.
   - **Observation**: While the bracket factor $1 - |\tau|^2 (d\theta/d|\tau|)^2 + 2i|\tau|(d\theta/d|\tau|)$ always has strictly non-zero imaginary part when $|\tau| > 0$ and $\frac{d\theta}{d|\tau|} \neq 0$, multiplying by $e^{2i\theta}$ yields $U^2 = -(U^0)^2 + (U^4)^2 - 2i U^0 U^4$, so $\mathrm{Im}(U^2) = -2 U^0 U^4$. At a single instant where $U^0 = 0$ in Region II (for instance $c = m = |\tau| = 1$, $\theta = -\frac{\pi}{4}$, $\frac{d\theta}{d|\tau|} = -1$, giving $U^2 = P^2 = +2 \in \mathbb{R}$) or $U^4 = 0$ in Region IV (for instance $c = m = |\tau| = 1$, $\theta = -\frac{\pi}{4}$, $\frac{d\theta}{d|\tau|} = +1$, giving $U^2 = P^2 = -2 \in \mathbb{R}$), the imaginary part vanishes pointwise. Pointwise non-reality holds if and only if $U^0 \neq 0$ in Region II and $U^4 \neq 0$ in Region IV; moreover, along *every* continuous trajectory from Region I ($\theta = 0$, $d\theta/d|\tau| = 0$) to Region III ($\theta = -\frac{\pi}{2}$, $d\theta/d|\tau| = 0$) with $m \neq 0$ and $c \neq 0$, $|P^2| \ge m^2 c^2 > 0$ holds everywhere and $\mathrm{Im}(P^2)$ must be strictly non-zero at some interior point.
   - **Lean verification**: Exact characterizations `regionII_velocityNormSq_im_ne_zero_iff` and `regionIV_velocityNormSq_im_ne_zero_iff`, global path theorems `continuous_signature_flip_path` and `continuous_signature_return_path`, and pointwise counterexample `regionII_IV_pointwise_real_counterexample` in `Papers/arxiv_2608_21435/QuantumTunneling.lean`.

## Source & Attribution

- **Title**: *Complex-Time Parametrization of Evanescent Tunneling and Transmission Delay in non-Hermitian Scattering*
- **Author(s)**: Iulia-Maria Daia
- **Copyright**: Copyright © 2026 Iulia-Maria Daia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.21435 (`arXiv:2608.21435v1`); arXiv quant-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All Lean 4 declarations in `Papers/arxiv_2608_21435/` and `Papers/arxiv_2608_21435.lean` are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero external megatheorems, and zero unproved conjecture hypotheses.

- **Sections 2–6 (Complex-time geometry, extended 5D metric, kinematics, causal light hyperbola, and quantum tunneling)**: Every mathematical definition, algebraic and tensor derivation, singular-value computation, differential kinematic identity, causal boundary classification, inline TikZ geometric diagram property, 1D Schrödinger eigenfunction calculation, and continuous phase-rotation signature-flip result is formalized on standard `Mathlib` linear-algebraic and analytic types (`ℂ`, `ℝ`, `Matrix`, `EuclideanSpace`, `LinearMap.BilinForm`, `LinearMap.singularValues`, `HasDerivAt`, `deriv`, `Filter.Tendsto`).
- **Section 7 (Complex transmission delay in non-Hermitian scattering)**: Formalizes the logarithmic-derivative complex transmission time delay $\tau_T(\omega) = -i \frac{\partial}{\partial\omega}\ln S_{21}(\omega)$, its amplitude–phase separation into Wigner–Smith phase delay and logarithmic attenuation rate, and rational coupled-mode / Fano resonance models exhibiting the off-resonance, hybrid phase-transition, and resonance-reversal regimes around $\omega_0 = 5.26\ \text{GHz}$. Figure 6 (`GiovanelliGraph.png`, reproduced from Giovannelli and Anlage, 2024) is an experimental microwave measurement plot rather than a mathematical theorem statement.
- **Minor source formula notes**: Three minor typographical or pointwise phrasing slips in intermediate formulas (and their exact repairs) are documented in `## Formalization Notes`.

## Module Map

| Module | Sections | Summary |
|:--- |:--- |:--- |
| `Papers/arxiv_2608_21435/Metric.lean` | Sections 2, 3, 4.1–4.3 | Complex-time coordinate $\tau = t + i\kappa = \lvert\tau\rvert e^{i\theta}$, fourth-quadrant sign bounds, standard $(3+1)$ Minkowski metric and Misner–Thorne–Wheeler contrast, uncoupled vs. coupled $5 \times 5$ extended metric $g_{\mu\nu}$ ($g_{04} = g_{40} = -i$), uniqueness, strict degeneracy ($\det g = 0$, $\mathrm{rank}\,g = 4$), nullspace, and singular values $\sigma_1 = 2$, $\sigma_2 = 0$ of the $2 \times 2$ complex-time block. |
| `Papers/arxiv_2608_21435/Kinematics.lean` | Sections 4.4–4.5 | Extended 5-coordinate vector, bilinear scalar product, rest-frame reduction, complex-time magnitude $\lvert\tau\rvert$, polar rest-frame trajectory derivatives, effective velocity and momentum vectors and squared norms $U^2$ and $P^2$, lowered covariant components $P_0, P_4$, generalized Lorentz factor $\gamma_5$ via both energy and affine-parameter differentiation, and the classical limit $\theta = 0$, $d\theta/d\lvert\tau\rvert = 0$. |
| `Papers/arxiv_2608_21435/CausalHyperbola.lean` | Section 5 | Classical $(3+1)$D and $(1+1)$D causal trichotomy, extended causal classification via $\mathrm{Re}(ds^2)$, vertical light hyperbola and two-sheeted hyperboloid at nonzero depth $\kappa_0$, temporal suspension gap, strict lightcone bound and `Filter.Tendsto` asymptotic cone convergence $x_\pm(t) \sim \pm ct$, combined velocity limit $c^2 = v^2 + c^2(d\kappa/dt)^2$, and inclusion of the spacetime origin in the spacelike Elsewhere region. |
| `Papers/arxiv_2608_21435/QuantumTunneling.lean` | Section 6 | Rectangular potential barrier, oscillatory and evanescent solutions of the 1D time-independent Schrödinger equation, classical imaginary barrier momentum, spatial-decay coordinate $\kappa(x) = -(\chi/\omega)x$ ($e^{\omega\kappa(x)} = e^{-\chi x}$), five-region phase-rotation kinematics and wavefunctions, imaginary-time Schrödinger reduction along $\tau = i\kappa$, transmitted amplitude attenuation, and global continuous-path signature-flip theorems from $-m^2c^2$ to $+m^2c^2$. |
| `Papers/arxiv_2608_21435/ScatteringDelay.lean` | Section 7 | Complex transmission delay $\tau_T(\omega) = -i(S_{21}'(\omega)/S_{21}(\omega))$ and principal-branch `Complex.log` equivalence on `Complex.slitPlane`, polar decomposition into phase delay $\varphi'(\omega)$ and attenuation rate $-T'(\omega)/T(\omega)$, and non-Hermitian zero-pole resonance models realizing all three kinematic delay regimes. |
| `Papers/arxiv_2608_21435.lean` | All | Public umbrella module re-exporting all five leaf modules. |
