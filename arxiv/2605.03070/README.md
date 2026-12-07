# Solution of the Boundary Problem for the Axial-Vector Field in the Hard-Wall AdS/QCD Model

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Nihan Aliyev and Shahin Mamedov, *"Solution of the boundary problem for the axial-vector field in the hard-wall AdS/QCD model"* (`arXiv:2605.03070v1`).

## Formalization Notes

The notes below record the mathematical statement discrepancies identified while formalizing Nihan Aliyev and Shahin Mamedov, *"Solution of the boundary problem for the axial-vector field in the hard-wall AdS/QCD model"* (`arXiv:2605.03070v1`, `main.tex`). All counterexamples and amended statements below are formalized and verified under standard Lean axioms in [`WitnessesAndErrata.lean`](Papers/arxiv_2605_03070/WitnessesAndErrata.lean) and [`MainTheorem.lean`](Papers/arxiv_2605_03070/MainTheorem.lean).

---

### 1. Missing Lower-Endpoint Boundary Term in the First Conjugate Lagrange Identity

- **Source location**: `arXiv:2605.03070v1`, Section 4 (*Conjugate equation*), Eq. (17), `main.tex` lines 152–163.
- **Note**: Integrating $\int_0^{z_0} [z A''(z) - A'(z)] B(z)\,dz$ by parts twice with $A'(z_0) = 0$ yields
  $$\int_0^{z_0} [z A''(z) - A'(z)] B(z)\,dz = -A(z_0)\bigl[B'(z_0) z_0 + 2 B(z_0)\bigr] + 2 A(0) B(0) + \int_0^{z_0} A(z)\bigl[B''(z) z + 3 B'(z)\bigr]\,dz.$$
  In Eq. (17) (`main.tex` lines 157–162), the lower-limit evaluations at $z = 0$ of $-A(z)(z B(z))'\big|_0^{z_0}$ and $-A(z) B(z)\big|_0^{z_0}$ were omitted, dropping the term $+2 A(0) B(0)$. The source formula holds when $B(0) = 0$ (as for the fundamental kernel $B(z, t)$ with $t > 0$), but does not hold when $A(0) B(0) \neq 0$.
- **Lean counterexample**: `Papers.arxiv_2605_03070.erratum_lagrange_eq17_counterexample` ([`WitnessesAndErrata.lean`](Papers/arxiv_2605_03070/WitnessesAndErrata.lean)) instantiates $z_0 = 1$ with $A(z) = 1$ and $B(z) = 1$, where all smoothness and Neumann assumptions hold, the left-hand side evaluates to $0$, and the un-repaired right-hand side evaluates to $-2$.
- **Formalized statement**: `Papers.arxiv_2605_03070.integral_firstConjugateOp_eq` ([`ConjugateAndRelations.lean`](Papers/arxiv_2605_03070/ConjugateAndRelations.lean)) proves the identity with $+2 A(0) B(0)$ included, and `integral_firstConjugateOp_eq_of_zero_left` recovers Eq. (17) under the hypothesis $B(0) = 0$.

---

### 2. Missing Factor of $2$ in the Infrared Boundary Relation, Volterra–Fredholm Equation, and Main Solution Formula

- **Source location**: `arXiv:2605.03070v1`, Section 6, Eq. (32) at $t = 0$ and Eq. (33) (`main.tex` lines 249–258); Section 8, Eq. (39) (`main.tex` lines 364–367); Section 10, Eq. (66) and Main Theorem (`main.tex` lines 511–518).
- **Note**:
  1. Taking the limit $t \to 0^+$ in the interior first main relation Eq. (34) (which holds on $(0, z_0]$) gives
     $$A(0) = \frac{1}{2} \int_0^{z_0} f(z) A(z)\,dz + A(z_0).$$
     Under the ultraviolet boundary condition $A(0) = 1$, this yields $A(z_0) = 1 - \frac{1}{2}\int_0^{z_0} f(z) A(z)\,dz$. In Section 6 (`main.tex` lines 249–258), evaluating Eq. (32) at $t = 0$ with $\int_0^{z_0} \delta(z - 0) A(z)\,dz = \frac{1}{2} A(0)$ while omitting the $z = 0$ boundary term $2 A(0) B(0, 0) = A(0)$ led to $\frac{1}{2}$ in place of $1$ in Eq. (33) and Eq. (39):
     $$A_{\text{source}}(z_0) = \frac{1}{2} - \frac{1}{2}\int_0^{z_0} f(z) A(z)\,dz, \qquad A_{\text{source}}(t) = \int_t^{z_0} f(z)\frac{z^2 - t^2}{2z^2} A(z)\,dz - \frac{1}{2}\int_0^{z_0} f(z) A(z)\,dz + \frac{1}{2}.$$
  2. Propagating this constant $\frac{1}{2}$ into Section 10 produces Eq. (66):
     $$A_{\text{source}}(t) = \frac{K(t)}{2 + \int_0^{z_0} f(\xi) K(\xi)\,d\xi}.$$
     However, $K(t) = 1 + \int_t^{z_0} \frac{z^2 - t^2}{2z^2} f(z) K(z)\,dz$ satisfies $K(0) = 1 + \frac{1}{2}\int_0^{z_0} f(\xi) K(\xi)\,d\xi = \frac{1}{2}\bigl(2 + \int_0^{z_0} f(\xi) K(\xi)\,d\xi\bigr)$. Consequently, whenever the Fredholm non-vanishing condition Eq. (64) holds, $A_{\text{source}}(0) = \frac{1}{2} \neq 1$, so $A_{\text{source}}$ does not satisfy the ultraviolet boundary condition $A(0) = 1$.
- **Lean counterexamples**:
  - `Papers.arxiv_2605_03070.sourceFormulaEq66_at_zero_eq_half` and `Papers.arxiv_2605_03070.not_isAxialRescaledBVP_sourceFormulaEq66` ([`WitnessesAndErrata.lean`](Papers/arxiv_2605_03070/WitnessesAndErrata.lean)) prove that for **every** parameter tuple $(q, g_5, m_q, \sigma, a, z_0)$ with $q \neq 0$, $a \neq 0$, $z_0 > 0$ satisfying Eq. (64), `sourceFormulaEq66` evaluates to $1/2$ at $t = 0$ and fails `IsAxialRescaledBVP`.
  - `Papers.arxiv_2605_03070.erratum_main_formula_eq66_counterexample` instantiates this on physical $N_c = 3$ QCD parameters ($a = \frac{\sqrt{3}}{2\pi}$, $g_5 = 2\pi$, $q = 1$, $m_q = \frac{2}{\sqrt{3}}$, $\sigma = 0$, $z_0 = 1$), where $f \equiv 0$, $K \equiv 1$, the exact solution is $A(t) = 1$, `sourceFormulaEq66` gives $\frac{1}{2} \neq 1$, and $A(t) = 1$ violates Eqs. (33) and (39) ($1 \neq \frac{1}{2}$).
- **Amended statements**:
  - `boundaryValueAtIR_of_isAxialRescaledBVP` and `volterraFredholmEquation_of_isAxialRescaledBVP` ([`ConjugateAndRelations.lean`](Papers/arxiv_2605_03070/ConjugateAndRelations.lean)) establish the amended identities with constant term $1$.
  - `axialPropagatorSolution` ([`MainTheorem.lean`](Papers/arxiv_2605_03070/MainTheorem.lean)) defines
    $$A(t) = \frac{2 K(t)}{2 + \int_0^{z_0} f(\xi) K(\xi)\,d\xi},$$
    and `existsUnique_isAxialRescaledBVP_of_fredholmNonzero` and `existsUnique_isAxialOriginalBVP_of_fredholmNonzero` prove that under the exact same hypotheses (and in fact if and only if Eq. (64) holds, `exists_isAxialRescaledBVP_iff`), this $A$ is the unique solution to the boundary-value problem.

---

### 3. Unrestricted Sign Assumption in the Appendix A Second-Case Kernel Estimate

- **Source location**: `arXiv:2605.03070v1`, Appendix A, *Second case*, `main.tex` lines 545–552.
- **Note**: In the second case ($g_5^2 \bigl(\frac{1}{2q} a m_q + \frac{1}{2 a q^3} \sigma z^2\bigr)^2 > 1$), Appendix A bounds $|F(t, z)|$ on $0 \le t < z \le z_0$ by evaluating $\frac{z}{2} g_5^2 \bigl(\frac{1}{2q} a m_q + \frac{1}{2 a q^3} \sigma z^2\bigr)^2$ at $z = z_0$:
  $$\mathcal{F}_{\text{App}} = \frac{z_0}{2} g_5^2 \left(\frac{1}{2q} a m_q + \frac{1}{2 a q^3} \sigma z_0^2\right)^2.$$
  When $m_q$ and $\sigma$ have the same sign (or one vanishes, $m_q \sigma \ge 0$), this function is monotone increasing on $[0, z_0]$ and attains its maximum at $z = z_0$. When $m_q$ and $\sigma$ have opposite signs ($m_q \sigma < 0$), cancellation between $\frac{1}{2q} a m_q$ and $\frac{1}{2 a q^3} \sigma z^2$ near $z = z_0$ can make $|F(t, z)|$ larger in the interior of $(0, z_0)$ than $\mathcal{F}_{\text{App}}$, even when the second-case condition holds strictly on all of $[0, z_0]$.
- **Lean counterexample**: `Papers.arxiv_2605_03070.erratum_appendix_second_case_counterexample` ([`WitnessesAndErrata.lean`](Papers/arxiv_2605_03070/WitnessesAndErrata.lean)) instantiates $N_c = 3$, $a = \frac{\sqrt{3}}{2\pi}$, $g_5 = 2\pi$, $q = 1$, $z_0 = 1$, $m_q = \frac{8}{\sqrt{3}}$, and $\sigma = -\frac{\sqrt{3}}{\pi^2}$. For all $z \in [0, 1]$, $g_5^2 \bigl(\frac{1}{2q} a m_q + \frac{1}{2 a q^3} \sigma z^2\bigr)^2 = (4 - 2 z^2)^2 \ge 4 > 1$, so the second-case hypothesis holds everywhere on $[0, 1]$, and $\mathcal{F}_{\text{App}} = 2$, yet $|F(0, 1/2)| = \frac{45}{16} > 2$.
- **Amended statements**:
  - `abs_volterraKernelF_le_endpoint` ([`VolterraIteration.lean`](Papers/arxiv_2605_03070/VolterraIteration.lean)) proves the source endpoint bound $\mathcal{F}_{\text{App}}$ under the additional hypothesis $0 \le m_q \sigma$.
  - `explicitKernelBound` and `abs_volterraKernelF_le_explicitKernelBound` ([`VolterraIteration.lean`](Papers/arxiv_2605_03070/VolterraIteration.lean)) prove the unconditional bound
    $$\mathcal{F} = \frac{z_0}{2} \max\!\left(1, \, g_5^2 \left(\frac{a m_q}{2q}\right)^2, \, g_5^2 \left(\frac{a m_q}{2q} + \frac{\sigma z_0^2}{2 a q^3}\right)^2\right)$$
    valid for all parameter signs.

---

### 4. Minor Typographical and Domain-Convention Notes (Unchanged Mathematical Meaning)

- **Typographical boundary condition in Eq. (12)**: In `arXiv:2605.03070v1`, Section 3, Eq. (12) (`main.tex` line 131), the parenthetical remark `(A(z_0) = 0)` is a typographical slip for the rescaled infrared Neumann condition $A'(z_0) = 0$ from Eq. (9) (`A'(z_m) = 0`), which the paper itself uses throughout Sections 4 and 8.
- **Explicit parameter nonvanishing and positivity assumptions**: Because the paper introduces $a = \sqrt{N_c}/(2\pi)$, $z' = q z \in (0, q z_m = z_0)$, and coefficients involving $\frac{1}{2q}$ and $\frac{1}{2 a q^3}$, the formalized theorems make explicit the implicit domain hypotheses $q \neq 0$ (and $0 < q$, $0 < z_m$ for the physical coordinate equivalence), $a \neq 0$, $0 < N_c$, and $0 < z_0$.

## Source & Attribution

- **Title**: *Solution of the boundary problem for the axial-vector field in the hard-wall AdS/QCD model*
- **Author(s)**: Nihan Aliyev, Shahin Mamedov
- **Copyright**: Copyright © 2026 Nihan Aliyev, Shahin Mamedov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.03070 (`arXiv:2605.03070v1`); arXiv hep-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: All mathematical derivations, integral relations, Volterra kernel iterations, degenerate-kernel Fredholm reductions, main existence/uniqueness theorems, and Appendix A kernel estimates across Sections 2–10 and Appendix A of `arXiv:2605.03070v1` are formalized under `namespace Papers.arxiv_2605_03070`.
- **Repaired source statements**: Three mathematical discrepancies in `arXiv:2605.03070v1` were identified and repaired in the formalized statements, with compiling counterexamples to the un-repaired expressions provided in [`WitnessesAndErrata.lean`](Papers/arxiv_2605_03070/WitnessesAndErrata.lean) and documented in `## Formalization Notes`:
  1. Inclusion of the lower-endpoint boundary term $+2 A(0) B(0)$ in the first conjugate integration-by-parts identity (Section 4, Eq. (17)).
  2. Restoration of the missing factor of $2$ in the infrared boundary relation (Section 6, Eq. (33)), the combined Volterra–Fredholm integral equation (Section 8, Eq. (39)), and the main bulk-to-boundary propagator formula (Section 10, Eq. (66) and Main Theorem) so that the ultraviolet boundary condition $A(0) = 1$ holds.
  3. Generalization of the Appendix A second-case kernel supremum bound to handle opposite-sign parameters $m_q \sigma < 0$, alongside the source endpoint bound under $m_q \sigma \ge 0$.
- **Regularity precision**: Because $z = 0$ is a regular singular point of $z A''(z) - A'(z) = f(z) A(z)$ with indicial roots $r = 0, 2$ differing by an integer, solutions with $A(0) = 1$ generally exhibit a $z^2 \ln z$ logarithmic term at $z = 0$; accordingly, the formalized boundary-value problems require $C^1$ regularity up to the endpoints $[0, z_0]$ (with $A'(0) = 0$) and $C^2$ regularity on the open interior $(0, z_0)$.

## Section-to-Module Mapping

| Source Section (`arXiv:2605.03070v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sections 2–3 (Eqs. 4–5, 8–15) | [`Equation.lean`](Papers/arxiv_2605_03070/Equation.lean) | `qcdParamA`, `qcdCouplingSq`, `axialCondensateV`, `axialPotential`, `IsAxialRescaledBVP`, `IsAxialOriginalBVP`, `isAxialRescaledBVP_iff_isAxialOriginalBVP` |
| Sections 4–8 (Eqs. 16–39, 67–86) | [`ConjugateAndRelations.lean`](Papers/arxiv_2605_03070/ConjugateAndRelations.lean) | `firstConjugateOp`, `integral_firstConjugateOp_eq`, `firstConjugateKernel`, `firstConjugateSolution`, `firstMainRelation`, `boundaryValueAtIR_of_isAxialRescaledBVP`, `secondConjugateOp`, `secondConjugateKernel`, `secondConjugateSolution`, `secondMainRelation`, `volterraFredholmEquation_of_isAxialRescaledBVP` |
| Section 9 & Appendix A (Eqs. 40–58, 68) | [`VolterraIteration.lean`](Papers/arxiv_2605_03070/VolterraIteration.lean) | `volterraKernelF`, `iteratedKernelF`, `volterraFredholm_iter_eq`, `abs_iteratedKernelF_le`, `explicitKernelBound`, `abs_volterraKernelF_le_explicitKernelBound`, `fredholmKernelK`, `fredholmKernelK_integral_eq`, `eq_const_mul_fredholmKernelK_of_volterraEq` |
| Section 10 (Eqs. 59–66, Main Theorem) | [`MainTheorem.lean`](Papers/arxiv_2605_03070/MainTheorem.lean) | `fredholmDenominator`, `fredholmConstantC`, `axialPropagatorSolution`, `isAxialRescaledBVP_axialPropagatorSolution`, `existsUnique_isAxialRescaledBVP_of_fredholmNonzero`, `exists_isAxialRescaledBVP_iff`, `existsUnique_isAxialOriginalBVP_of_fredholmNonzero`, `exists_isAxialOriginalBVP_iff` |
| Non-vacuity & Formalization notes Counterexamples | [`WitnessesAndErrata.lean`](Papers/arxiv_2605_03070/WitnessesAndErrata.lean) | `physicalQCD_nondegenerate_witness`, `physicalQCD_axialPropagator_existsUnique`, `flatPotential_closedForm_witness`, `erratum_lagrange_eq17_counterexample`, `sourceFormulaEq66_at_zero_eq_half`, `erratum_main_formula_eq66_counterexample`, `erratum_appendix_second_case_counterexample` |
