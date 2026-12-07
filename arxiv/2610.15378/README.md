# The Sharp Constant in the Chang--Marshall Inequality (`arXiv:2610.15378v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Rupert L. Frank and Paata Ivanisvili, *The sharp constant in the Chang--Marshall inequality* (`arXiv:2610.15378v2`).

## Formalization Notes

**Paper:** Rupert L. Frank and Paata Ivanisvili, *The sharp constant in the Chang--Marshall inequality*, `arXiv:2610.15378v2` (dated October 10, 2026; posted October 14, 2026), https://arxiv.org/abs/2610.15378.

None.

## Source & Attribution

- **Title:** The sharp constant in the Chang--Marshall inequality
- **Authors:** Rupert L. Frank and Paata Ivanisvili
- **Copyright:** Copyright © 2026 Rupert L. Frank and Paata Ivanisvili (retained under the Creative Commons Attribution 4.0 International license)
- **Source:** https://arxiv.org/abs/2610.15378 (`arXiv:2610.15378v2`, manuscript dated October 10, 2026; posted October 14, 2026)
- **Source Paper License:** Creative Commons Attribution 4.0 International (`CC BY 4.0`) — canonical license summary at https://creativecommons.org/licenses/by/4.0/ and full legal code at https://creativecommons.org/licenses/by/4.0/legalcode
- **Disclaimer of Warranties:** Consistent with Section 5 of the Creative Commons Attribution 4.0 International Public License (https://creativecommons.org/licenses/by/4.0/legalcode), the original work is provided "as-is" and "as-available", without warranties or representations of any kind.
- **Modifications / Adaptation Notice:** The Lean 4 formalization modules in `Papers/arxiv_2610_15378.lean` and `Papers/arxiv_2610_15378/*.lean`, together with `Papers/arxiv_2610_15378/README.md`, constitute an AI-generated mathematical formalization adapted from the source preprint `arXiv:2610.15378v2` by translating its definitions, lemmas, propositions, theorems, corollaries, and proofs into machine-checked Lean 4. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope & Verification Summary

Every definition, lemma, proposition, theorem, and corollary in `arXiv:2610.15378v2` is formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external `megatheorem` axioms, and zero conditional conjecture assumptions.

For an analytic function $f$ on the open unit disk $\mathbb{D} = \{z \in \mathbb{C} : |z| < 1\}$, let
$$D(f) := \int_{\mathbb{D}} |f'(z)|^2 \,\frac{\mathrm{d}A(z)}{\pi}, \qquad J(f) := \int_0^{2\pi} \exp\bigl(|f(e^{i\theta})|^2\bigr)\,\frac{\mathrm{d}\theta}{2\pi},$$
where $f(e^{i\theta})$ denotes the radial boundary limit of $f$ at $e^{i\theta} \in \mathbb{T} = \partial\mathbb{D}$ (which exists almost everywhere whenever $D(f) < \infty$). To avoid totalization artifacts when $D(f) = \infty$ or when boundary exponential integrals diverge, the formalization pairs the extended-nonnegative-real Lebesgue functionals `Complex.dirichletEnergy` and `Complex.changMarshallLIntegral` with the real Bochner integrals `Complex.dirichletIntegral` and `Complex.changMarshallFunctional`, proving boundary exponential integrability directly alongside every upper bound.

### Main Results Formalized

1. **Vanishing-order sharp Chang--Marshall inequality and equality rigidity (Theorem 1, `ChangMarshall.lean`):**
   - `Complex.integrable_exp_norm_radialBoundaryValue_sq_of_analyticOrderAt`: boundary integrability of $\exp(|f^*|^2)$ on $\mathbb{T}$.
   - `Complex.changMarshallFunctional_le_exp_dirichletIntegral_div` and `Complex.changMarshallLIntegral_le_exp_dirichletIntegral_div`: for $m \ge 1$ and $f$ analytic on `Metric.ball (0 : ℂ) 1` with `analyticOrderAt f 0 = (m : ℕ∞)` and `dirichletEnergy f ≤ 1`,
     $$J(f) \le \exp\!\left(\frac{D(f)}{m}\right).$$
   - `Complex.changMarshallFunctional_eq_exp_dirichletIntegral_div_iff`: equality holds if and only if $f(z) = c z^m$ on `Metric.ball (0 : ℂ) 1` for some $c \in \mathbb{C}$ with $0 < |c| \le 1 / \sqrt{m}$.

2. **Sharp constant $e$ in the Chang--Marshall inequality and Andreev--Matheson conjecture (Corollary 2 & Subsection 1.1, `ChangMarshall.lean`):**
   - `Complex.changMarshallFunctional_le_exp_one` and `Complex.changMarshallLIntegral_le_exp_one`: for every analytic $f$ on `Metric.ball (0 : ℂ) 1` with $f(0) = 0$ and `dirichletEnergy f ≤ 1`, $J(f) \le e$.
   - `Complex.changMarshallFunctional_eq_exp_one_iff`: equality $J(f) = e$ holds if and only if $f(z) = e^{i\alpha} z$ on `Metric.ball (0 : ℂ) 1` for some $\alpha \in \mathbb{R}$.
   - `Complex.isGreatest_changMarshallFunctional`, `Complex.sSup_changMarshallFunctional_eq_exp_one`, and `Complex.mem_changMarshallAdmissibleSet_and_eq_sSup_iff`: $\sup \{ J(f) : f \text{ analytic on } \mathbb{D},\, f(0) = 0,\, D(f) \le 1 \} = e$, with global maximizers given precisely by rotations $z \mapsto e^{i\alpha} z$.

3. **Planar isoperimetric inequality and auxiliary closed curve (Section 2, Lemmas 3 & 4, `PlanarIsoperimetric.lean` & `AuxiliaryCurve.lean`):**
   - `Complex.four_pi_mul_abs_curveSignedArea_le_curveLength_sq`: $4\pi |\mathcal{A}_\eta| \le L_\eta^2$ for any closed $C^1$ planar curve $\eta : [0, T] \to \mathbb{C}$, allowing stationary points and self-intersections.
   - `Complex.integral_exp_norm_sq_mul_re_le_sq_integral`: for $f$ analytic on a neighborhood of $\overline{\mathbb{D}}$ with $D(f) = 1$, applying the planar isoperimetric inequality to $\gamma(\theta) = \exp\bigl(\frac{1}{2}|f(e^{i\theta})|^2 + i\phi(\theta)\bigr)$ yields
     $$\int_{\mathbb{T}} e^{|f|^2}\,\mathrm{Re}(z f' \overline{f})\,\mathrm{d}\mu \le \left(\int_{\mathbb{T}} e^{|f|^2/2}\,|f'|\,|f|\,\mathrm{d}\mu\right)^2.$$

4. **Normalized radial monotonicity and logarithmic-derivative Fourier rigidity (Section 3, Propositions 5 & 6, `RadialCalculus.lean`, `LogarithmicRigidity.lean`, `RadialMonotonicity.lean`):**
   - `Complex.antitoneOn_changMarshallFunctional_normalizedRadialDilation`, `Complex.tendsto_changMarshallFunctional_normalizedRadialDilation_nhdsGT_zero`, and `Complex.changMarshallFunctional_normalizedRadialDilation_le`: $r \mapsto J(g_r)$ is nonincreasing on $(0, 1)$, converges to $e^{1/m}$ as $r \downarrow 0$, and satisfies $J(g_r) \le e^{1/m}$ on $(0, 1)$, where $g_r(z) = f(rz)/\sqrt{D(f(r\,\cdot))}$.
   - `Complex.eq_const_mul_pow_of_changMarshallFunctional_normalizedRadialDilation_eq`: if $J(g_{r_0}) = e^{1/m}$ for some $r_0 \in (0, 1)$, then $f(z) = c z^m$ on `Metric.ball (0 : ℂ) 1` for some $c \ne 0$, proved via pointwise Cauchy--Schwarz equality on $\mathbb{T}$, local analytic logarithm expansion of $z f'(z) / (m f(z))$, power-series coefficient extraction, and the $a_{m+3j}$ recurrence contradiction (`Complex.eq_zero_of_taylor_log_recurrence`).

## Module Layout

| Paper Section | Lean Module | Contents |
|:--- |:--- |:--- |
| Sections 1, 3, 4 | `Papers/arxiv_2610_15378/Defs.lean` | Taylor coefficients, $z^m u(z)$ factorization, normalized Dirichlet energy/integral & Parseval series, Fatou radial boundary limits, `changMarshallFunctional`, `normalizedRadialDilation` |
| Section 2 (Lemma 3), Section 3 | `Papers/arxiv_2610_15378/PlanarIsoperimetric.lean` | Parametric length $L_\gamma$, algebraic signed area $\mathcal{A}_\gamma$, planar $C^1$ isoperimetric inequality, unit-circle $L^2$ Cauchy--Schwarz and pointwise equality |
| Section 2 (Lemma 4) | `Papers/arxiv_2610_15378/AuxiliaryCurve.lean` | Angular phase $\phi(\theta)$, closed curve $\gamma(\theta)$, Parseval period $\phi(2\pi) = 2\pi D(f)$, length/area formulas, key geometric inequality |
| Section 3 (Prop. 6 proof) | `Papers/arxiv_2610_15378/LogarithmicRigidity.lean` | Analytic logarithm expansion of $T(z)/m = z f'(z) / (m f(z))$, circle Fourier extraction, Taylor recurrence contradiction $a_n = 0$ for $n > m$ |
| Section 3 (Prop. 5 calculus) | `Papers/arxiv_2610_15378/RadialCalculus.lean` | Boundary derivative energy $A_r$, radial PDE $r\partial_r g_r = z g_r' - A_r g_r$, differentiation of $J(g_r)$, uniform and functional $r \downarrow 0$ limits |
| Section 3 (Props. 5 & 6) | `Papers/arxiv_2610_15378/RadialMonotonicity.lean` | Antitonicity of $r \mapsto J(g_r)$ on $(0, 1)$, small-radius upper bound $J(g_r) \le e^{1/m}$, and monomial rigidity |
| Sections 1 & 4 (Thm. 1, Cor. 2) | `Papers/arxiv_2610_15378/ChangMarshall.lean` | Fatou $r \uparrow 1$ pass, concave-power scaling, Theorem 1, Corollary 2, Andreev--Matheson supremum, monomial and rational non-monomial witnesses |
| Umbrella | `Papers/arxiv_2610_15378.lean` | Re-exports all paper modules |
