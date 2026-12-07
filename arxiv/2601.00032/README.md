# Transpositional Rule for Constrained Systems (`arXiv:2601.00032v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (under standard Lean axioms: `propext`, `Classical.choice`, `Quot.sound`) of Federico Talamucci, *"Transpositional rule for constrained systems"* (`arXiv:2601.00032v1`, 2025).

## Formalization Notes

All citations below refer to the compiled source `IMtransprid.tex` of Federico Talamucci, *"Transpositional rule for constrained systems"*, `arXiv:2601.00032v1`. Each discrepancy is accompanied by a compiling Lean counterexample on smooth functions over $\mathbb{R}^2$ ($n = 2$, $\kappa = 1 < n$) satisfying every standing and local assumption of the paper (including constraint satisfaction $g_\nu = 0$ and full-row-rank Jacobian regularity), together with the corresponding amended statement.

### 1. Constrained Time-Integral Principle vs. Modified Vakonomic Equations (Section 1.3.2, eqs. (1.14)–(1.16))

- **Source location**: Section 1.3.2 (*The equations of motion via a time-integral variational principle*), `IMtransprid.tex` lines 224–236, eqs. (1.14)–(1.16).
- **Note**: The paper combines the modified Hamilton–Suslov constrained integral principle
  $$\int_{t_0}^{t_1} \left(\delta \mathcal{L}_R - \sum_{i=1}^n \frac{\partial \mathcal{L}_R}{\partial \dot{q}_i}\left(\delta \dot{q}_i - \frac{d}{dt}\delta q_i\right)\right) dt = 0$$
  with the non-commutation rule $\delta \dot{q}_i - \frac{d}{dt}\delta q_i = \sum_{j=1}^n W_{i,j} \delta q_j$ to deduce the modified vakonomic equations
  $$\mathcal{D}_i \mathcal{L}_R - \sum_{j=1}^n W_{j,i} \frac{\partial \mathcal{L}_R}{\partial \dot{q}_j} = 0, \qquad i = 1, \dots, n.$$
  However, expanding $\delta \mathcal{L}_R = \sum_{i=1}^n \frac{\partial \mathcal{L}_R}{\partial q_i}\delta q_i + \sum_{i=1}^n \frac{\partial \mathcal{L}_R}{\partial \dot{q}_i}\delta \dot{q}_i$ cancels the $\delta \dot{q}_i$ terms identically inside the integrand of eq. (1.14), leaving $\int_{t_0}^{t_1} \sum_{i=1}^n \left(\frac{\partial \mathcal{L}_R}{\partial q_i}\delta q_i + \frac{\partial \mathcal{L}_R}{\partial \dot{q}_i}\frac{d}{dt}\delta q_i\right) dt = -\int_{t_0}^{t_1} \sum_{i=1}^n (\mathcal{D}_i \mathcal{L}_R)\delta q_i\,dt = 0$, which yields $\mathcal{D}_i \mathcal{L}_R = 0$ independently of $W$. Instead, the modified vakonomic equations follow from Hamilton's constrained action principle $\int_{t_0}^{t_1} \delta \mathcal{L}_R\,dt = 0$ (eq. (1.12)) together with eq. (1.15).
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2601_00032.section1_erratum_hs_not_implies_eqllibre` ($n = 2$, $\kappa = 1$, regular constraint $g_0(\mathbf{q}, \dot{\mathbf{q}}, t) = \dot{q}_1 - q_0 \dot{q}_0$ with $\mathrm{rank}\,B = 1$, $\mathcal{L} = \frac{1}{2}(\dot{q}_0^2 + \dot{q}_1^2)$, $\mathbf{q}(t) = (1, 0)$, $\lambda_0(t) = 1$, and $W_{1,0} = 1$: the integral in eq. (1.14) vanishes on `[0, 1]` for all smooth endpoint-vanishing variations satisfying eq. (1.15), while the modified vakonomic residual at $i = 0$ is $-1 \neq 0$).
  - Amended statement: `Papers.arxiv_2601_00032.section1_modifiedVakonomic_of_constrainedAction`.

### 2. Operative-Assumption Simplification of the Modified Vakonomic Equations (Section 1.3.2, eq. (1.19))

- **Source location**: Section 1.3.2 (*Special cases and assumptions: Operative Assumption*), `IMtransprid.tex` lines 248–257, eqs. (1.18)–(1.19).
- **Note**: Under the operative assumption $\mathcal{D}_i g_\nu - \sum_{j=1}^n W_{j,i} \frac{\partial g_\nu}{\partial \dot{q}_j} = 0$, the paper writes the simplified equation as
  $$\mathcal{D}_i \mathcal{L} - \sum_{j=1}^n W_{j,i} \frac{\partial \mathcal{L}}{\partial \dot{q}_j} = -\sum_{j=1}^n \sum_{\nu=1}^\kappa W_{j,i} \dot{\lambda}_\nu \frac{\partial g_\nu}{\partial \dot{q}_j}, \qquad i = 1, \dots, n.$$
  In $\mathcal{D}_i \mathcal{L}_R = \mathcal{D}_i \mathcal{L} + \sum_{\nu=1}^\kappa \bigl(\lambda_\nu \mathcal{D}_i g_\nu + \dot{\lambda}_\nu \frac{\partial g_\nu}{\partial \dot{q}_i}\bigr)$, the $\dot{\lambda}_\nu$ term arises from differentiating $\lambda_\nu(t) \frac{\partial g_\nu}{\partial \dot{q}_i}$ with respect to $t$ and is not multiplied by $W_{j,i}$. Substituting eq. (1.18) cancels the $\lambda_\nu$ terms and leaves
  $$\mathcal{D}_i \mathcal{L} - \sum_{j=1}^n W_{j,i} \frac{\partial \mathcal{L}}{\partial \dot{q}_j} = -\sum_{\nu=1}^\kappa \dot{\lambda}_\nu \frac{\partial g_\nu}{\partial \dot{q}_i}.$$
  (In particular, when $W = 0$ and $g_\nu$ is exact, the printed right-hand side vanishes identically even when $\dot{\lambda}_\nu \neq 0$, conflicting with eq. (1.17).)
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2601_00032.section1_erratum_eqllibre2_counterexample` ($n = 2$, $\kappa = 1$, regular exact constraint $g_0 = \dot{q}_1$, $\mathcal{L} = q_1$, $W = 0$, $\mathbf{q}(t) = (0, 0)$, $\lambda_0(t) = t$: $g_0 = 0$, full-rank regularity, eq. (1.16), and eq. (1.18) all hold, while at $i = 1$ the left-hand side is $-1$, the printed right-hand side is $0$, and the repaired right-hand side is $-1$).
  - Amended statement: `Papers.arxiv_2601_00032.section1_operative_modifiedVakonomic_repaired`.

### 3. Equivalence of $(A)$ and $(B)$ from $\sum_i \mathcal{D}_i g_\nu\,\delta q_i = 0$ Without Commutation $(C_0)$ (Section 2.1, eq. (2.2))

- **Source location**: Section 2.1 (*Necessary conditions for commutation*), `IMtransprid.tex` lines 303–308, eq. (2.2) (note that the LaTeX source reuses the equation label `derlagrsomma0` at eqs. (2.2), (2.14), and (3.9), so cross-references to it in the compiled PDF resolve to eq. (3.9)).
- **Note**: Following Proposition 2.1 (which had $(C_0)$ as a standing assumption), the text states that if $\sum_{i=1}^n \mathcal{D}_i g_\nu\,\delta q_i = 0$ (eq. (2.2)), then eq. (1.7) implies $\delta^{(v)} g_\nu = \frac{d}{dt}(\delta^{(c)} g_\nu)$, making $(A)$ and $(B)$ equivalent. By eq. (1.7),
  $$\delta^{(v)} g_\nu - \frac{d}{dt}(\delta^{(c)} g_\nu) = \sum_{i=1}^n \frac{\partial g_\nu}{\partial \dot{q}_i}\left(\delta \dot{q}_i - \frac{d}{dt}\delta q_i\right) - \sum_{i=1}^n \mathcal{D}_i g_\nu\,\delta q_i,$$
  so the identity $\delta^{(v)} g_\nu = \frac{d}{dt}(\delta^{(c)} g_\nu)$ requires the commutation relation $(C_0)$ (or $\sum_{i=1}^n \frac{\partial g_\nu}{\partial \dot{q}_i}(\delta \dot{q}_i - \frac{d}{dt}\delta q_i) = 0$) in addition to eq. (2.2).
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2601_00032.section2_erratum_derlagrsomma0_without_commutation` ($n = 2$, $\kappa = 1$, regular constraint $g_0 = \dot{q}_1$, $\mathbf{q}(t) = (0, 0)$, $\delta\mathbf{q}(t) = (0, 0)$, $\delta\dot{\mathbf{q}}(t) = (0, 1)$: $\sum_i \mathcal{D}_i g_0\,\delta q_i = 0$ and $(A)$ hold, yet $\delta^{(v)} g_0 = 1 \neq 0 = \frac{d}{dt}(\delta^{(c)} g_0)$ and $(B)$ fails).
  - Amended statements: `Papers.arxiv_2601_00032.section2_remark_equiv_AB_under_commutation` and `Papers.arxiv_2601_00032.section2_remark_totalVar_of_cetaev_of_commutation`.

### 4. Transpositional Rule for Explicit Linear Constraints Without Assumption $(A)$ (Section 3.1.1, eq. (3.2))

- **Source location**: Section 3.1.1 (*Explicit Form and Commutation*), `IMtransprid.tex` lines 475–481, eq. (3.2).
- **Note**: For explicit linear constraints $\dot{q}_{m+\nu} = \sum_{r=1}^m \xi_{\nu, r}(\mathbf{q}, t)\dot{q}_r + \eta_\nu(\mathbf{q}, t)$, the paper writes without assuming $(A)$:
  $$\delta^{(v)} g_\nu - \frac{d}{dt}\delta^{(c)} g_\nu = \left[\delta \dot{q}_{m+\nu} - \frac{d}{dt}\delta q_{m+\nu}\right] - \sum_{r=1}^m \xi_{\nu, r}\left(\delta \dot{q}_r - \frac{d}{dt}\delta q_r\right) - \sum_{r,s=1}^m \beta_{sr}^{m+\nu} \dot{q}_s \delta q_r - \sum_{r=1}^m \gamma_r^\nu \delta q_r.$$
  Substituting $\delta q_{m+\mu} = \delta^{(c)} g_\mu + \sum_{r=1}^m \xi_{\mu, r}\delta q_r$ into eq. (1.9) produces an additional term $-\sum_{\mu=1}^\kappa \frac{\partial \alpha_\nu}{\partial q_{m+\mu}} \delta^{(c)} g_\mu$ on the right-hand side whenever $\alpha_\nu$ depends on the dependent coordinates $q_{m+1}, \dots, q_n$ and $\delta^{(c)} g_\mu \neq 0$. Under Assumption $(A)$ ($\delta^{(c)} g_\mu = 0$), the extra term vanishes and eq. (3.2) holds verbatim.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2601_00032.section3_erratum_trlinexpl_counterexample` ($n = 2$, $\kappa = 1$, $m = 1$, regular constraint $\dot{q}_1 = q_1 \dot{q}_0$ along $\mathbf{q}(t) = (t, 0)$ with $\delta\mathbf{q}(t) = (0, 1)$ and $\delta\dot{\mathbf{q}}(t) = (0, 0)$: $g_0 = 0$, $(C_0)$, and $\delta q_0 = 0$ hold, while $\delta^{(v)} g_0 - \frac{d}{dt}\delta^{(c)} g_0 = -1$ and the printed right-hand side evaluates to $0$).
  - Amended statements: `Papers.arxiv_2601_00032.section3_explicitLinear_transpositionalRule_general` (full identity) and `Papers.arxiv_2601_00032.section3_explicitLinear_transpositionalRule` (under $(A)$).

### 5. Sufficiency of the Reduced Condition for $(C_0)$ in Velocity-Only Constraints (Section 3.2.3, eq. (3.16))

- **Source location**: Section 3.2.3 (*Constraints depending only on velocities*), `IMtransprid.tex` lines 666–670, eq. (3.16).
- **Note**: For velocity-dependent constraints $g_\nu(\dot{\mathbf{q}}, t) = 0$ under $(AB)$, the text states that the standard commutation rule $(C_0)$ is satisfied if and only if $\frac{d}{dt}\bigl(\frac{\partial g_\nu}{\partial \dot{\mathbf{q}}}\bigr) = \sum_{\mu=1}^\kappa \varrho_\mu \frac{\partial g_\mu}{\partial \dot{\mathbf{q}}}$ (eq. (3.16)). As established by the paper in Proposition 2.2, Proposition 2.5(ii), and the Remark following Proposition 2.1, under $(AB)$ and full-row-rank regularity (eq. (1.2)) the condition eq. (3.16) is necessary for $(C_0)$ and equivalent to $\delta\dot{\mathbf{q}} - \frac{d}{dt}\delta\mathbf{q} \in \ker B$ for all $(A)$-admissible $\delta\mathbf{q}$, which does not imply $(C_0)$ when $\kappa < n$ unless a complementary condition such as $(C_1)$ on $n - \kappa$ independent velocities holds.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2601_00032.section3_erratum_velOnly_commutation_counterexample` ($n = 2$, $\kappa = 1$, regular velocity constraint $g_0(\dot{\mathbf{q}}, t) = \dot{q}_0^2 + \dot{q}_1^2 - 1$ along $\mathbf{q}(t) = (t, 0)$ with $\delta\mathbf{q}(t) = (0, 1)$ and $\delta\dot{\mathbf{q}}(t) = (0, 1)$: $g_0 = 0$, full-rank regularity, $(AB)$, and eq. (3.16) all hold, while $\delta\dot{q}_1 - \frac{d}{dt}\delta q_1 = 1 \neq 0$, so $(C_0)$ fails).
  - Amended statement: `Papers.arxiv_2601_00032.section3_velOnly_commutation_criterion`.

## Source & Attribution

- **Title**: *Transpositional rule for constrained systems*
- **Author(s)**: Federico Talamucci
- **Copyright**: Copyright © 2025 Federico Talamucci (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.00032 (`arXiv:2601.00032v1`); arXiv physics.class-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Framework

Every result in `arXiv:2601.00032v1` is formalized unconditionally under standard Lean axioms on Euclidean generalized coordinate and velocity spaces (`Fin n → ℝ`) subject to $\kappa < n$ smooth kinematic constraints $g_\nu(\mathbf{q}, \dot{\mathbf{q}}, t) = 0$ satisfying the full-row-rank Jacobian regularity condition $\mathrm{rank}\bigl(\partial(g_1, \dots, g_\kappa) / \partial(\dot{q}_1, \dots, \dot{q}_n)\bigr) = \kappa$. Standard twice-continuous differentiability (`ContDiff ℝ 2` / `ContDiffAt ℝ 2`) is stated explicitly where second partial derivatives or time derivatives of first partial derivatives are differentiated. Five localized statement discrepancies in `arXiv:2601.00032v1` are recorded in `## Formalization Notes` alongside compiling counterexamples and amended statements.

## Module & Section Mapping

| Paper Section | Lean Module | Key Formalized Results |
|:--- |:--- |:--- |
| Section 1 (Physical framework, variations, equations of motion) | `Papers.arxiv_2601_00032.Section1` (`Papers/arxiv_2601_00032/Section1.lean`) | Regular, linear, integrable, and explicit constraints; Četaev ($\delta^{(c)}$) and total ($\delta^{(v)}$) variations; general and explicit transpositional rules; d'Alembert–Lagrange multiplier equivalence and uniqueness; Hamilton–Suslov and time-dependent $W(t)$ modified vakonomic variational derivations; standard vakonomic reduction; repaired operative-assumption equation; counterexamples for Section 1.3.2 |
| Section 2 (Commutation conditions and variation geometry) | `Papers.arxiv_2601_00032.Section2` (`Papers/arxiv_2601_00032/Section2.lean`) | Conditions $(A), (B), (C_0), (C), (C_1)$; necessary commutation conditions and $(A)\leftrightarrow(B)$ equivalence under $(C_0)$; orthogonal-complement multiplier characterization; $(n-\kappa)$-dimensional subspace $\mathbb{V}^{(n-\kappa)} = \ker B$ and right-inverse / Moore–Penrose affine space $\mathbb{A}^{(n-\kappa)}$; matrix $D = \dot{B} - A$, transpositional identity $B(\delta\dot{\mathbf{q}} - \frac{d}{dt}\delta\mathbf{q}) = D\,\delta\mathbf{q}$, disjointness of the two parallel affine spaces $\{u \mid Bu = -A\delta q\}$ and $\{u \mid Bu = -\dot{B}\delta q\}$ when $D\,\delta\mathbf{q} \neq 0$, and comparison with $\kappa \times n$ vakonomic conditions; partial commutation $(C_1)$ equivalence |
| Section 3 (Categories of nonholonomic constraints) | `Papers.arxiv_2601_00032.Section3` (`Papers/arxiv_2601_00032/Section3.lean`) | Linear kinematic and explicit linear constraints with Hamel–Boltzmann coefficients $\beta_{sr}^{m+\nu}$ and $\gamma_r^\nu$; skew-symmetric matrix $\mathbb{A}_\nu$ for linear homogeneous constraints ($n=2$ vanishing vs. $n=3$ non-vanishing); exact constraints and $\delta^{(v)} f_\nu$ commutation; integrating factors $\phi_\nu g_\nu = \dot{f}_\nu$, closure identities, and planar angular-momentum example; positive-homogeneous constraints (Euler's theorem, degree-1 explicit reduction, $\dot{\mathbf{q}}, \delta\mathbf{q} \in \ker B$), quadratic homogeneous constraints, velocity-only constraints, and a 3D non-vacuity witness |
