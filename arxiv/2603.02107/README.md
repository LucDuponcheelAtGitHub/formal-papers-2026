# Formalization of `arXiv:2603.02107v1`: *Generalization of the Catenary in the Dual Plane*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record three clarified hypotheses and statement discrepancies identified while formalizing Muhittin Evren Aydın and Rafael López, *Generalization of the catenary in the Dual plane* (`arXiv:2603.02107v1`), together with their Lean 4 counterexamples on admissible dual plane curves and the corresponding amended statements.

---

### 1. Vanishing of $\mathcal{E}_1$ at $\alpha = 0$ in Proposition 2.2 and Theorem 3.2

- **Compiled source location (`arXiv:2603.02107v1`)**:
  - Proposition 2.2 (Section 2, `dualstationary.tex:220-225`, Eq. (11)).
  - Theorem 3.2 (Section 3, `dualstationary.tex:457-464`, Eq. (21)).
- **Mathematical explanation**:
  By Definition 1.1 (Section 1, `dualstationary.tex:107-109`, referring to Eq. (1)), an $\alpha$-catenary is a stationary point of the dual energy functional $\mathcal{E}[\gamma]$, which expands in Section 2, Eq. (3), as $\mathcal{E}[\gamma] = \mathcal{E}_0[\psi] + \varepsilon \mathcal{E}_1[\psi, \phi]$ with
  $$\mathcal{E}_1[\psi, \phi] = \alpha \int_a^b (\langle \vec{u}, \phi(t) \rangle + \langle \vec{v}, \psi(t) \rangle)\langle \vec{u}, \psi(t) \rangle^{\alpha - 1} |\psi'(t)|\,dt.$$
  Proposition 2.1 (Section 2, `dualstationary.tex:150-152`) explicitly assumes $\alpha \neq 0$, whereas Proposition 2.2 (`dualstationary.tex:220-225`) and Theorem 3.2 (`dualstationary.tex:457-464`) omit $\alpha \neq 0$. In the proof of Proposition 2.2, comparing $\lambda y'' = \alpha c y^{2\alpha - 1}$ (the third equation of Eq. (13)) with $y'' = \alpha c^2 y^{2\alpha - 1}$ (Eq. (10)) to deduce $\lambda = 1 / c$ requires $\alpha \neq 0$; when $\alpha = 0$, both sides vanish identically and $\mathcal{E}[\gamma] = \int_a^b |\psi'(t)|\,dt$ is independent of $\phi$ on the class of admissible curves. Consequently, any smooth admissible graph curve $\gamma(x) = (x, y(x)) + \varepsilon(w(x), z(x))$ over an affine segment $y(x) = k x + m > 0$ with $w'(x) = -k z'(x)$ is a $0$-catenary under Definition 1.1, even when $z'' \not\equiv 0$ (so Eq. (11) at $\alpha = 0$ and $\kappa_\gamma = 0$ in Eq. (21) need not hold). Conversely, the sufficiency directions (`⇐`) of both Proposition 2.2 and Theorem 3.2 hold unconditionally for every $\alpha \in \mathbb{R}$.
- **Lean counterexample**:
  - [`Papers.arxiv_2603_02107.zeroCatenaryGraphCounterexample`](Papers/arxiv_2603_02107/DualCurvatureTheorem.lean): the smooth admissible graph curve $\gamma(x) = (x, x + 1) + \varepsilon(-(x^2 + x), x^2 + x)$ on $[0, 1]$ in $\mathbb{R}^2_+((0, 1))$ (having $y > 0$, $y' = 1 \neq 0$, $w' \neq 0$, and $z' \neq 0$ everywhere on $[0, 1]$) is proved to be a $0$-catenary in direction $\mathbf{u} = (0, 1)$ (`isAdmissibleCurveOn_zeroCatenaryGraphCounterexample`, `isDualAlphaCatenaryOn_zeroCatenaryGraphCounterexample`), while `zeroCatenaryGraphCounterexample_refutes_ode_and_curv` proves $z''(1/2) = 2 \neq 0$, non-affineness of $z$ on $[0, 1]$, and $\kappa_\gamma(1/2) \neq 0$.
- **Amended Lean statements**:
  - [`Papers.arxiv_2603_02107.isDualAlphaCatenaryOn_dualGraphCurve_iff_ode`](Papers/arxiv_2603_02107/DualCurvatureTheorem.lean) and [`Papers.arxiv_2603_02107.isDualAlphaCatenaryOn_dualGraphCurve_iff_coord_ode`](Papers/arxiv_2603_02107/DualCurvatureTheorem.lean) (Proposition 2.2 equivalence under $\alpha \neq 0$), paired with unconditional sufficiency [`Papers.arxiv_2603_02107.isDualAlphaCatenaryOn_dualGraphCurve_of_ode`](Papers/arxiv_2603_02107/DualCurvatureTheorem.lean) for all $\alpha \in \mathbb{R}$.
  - [`Papers.arxiv_2603_02107.isDualAlphaCatenaryOn_iff_curvature_eq`](Papers/arxiv_2603_02107/DualCurvatureTheorem.lean) and [`Papers.arxiv_2603_02107.isDualAlphaCatenaryOn_dualGraphCurve_iff_curvature_eq`](Papers/arxiv_2603_02107/DualCurvatureTheorem.lean) (Theorem 3.2 equivalence under $\alpha \neq 0$), paired with unconditional sufficiency [`Papers.arxiv_2603_02107.isDualAlphaCatenaryOn_of_curvature_eq`](Papers/arxiv_2603_02107/EnergyAndVariations.lean) for all $\alpha \in \mathbb{R}$.

---

### 2. Variational vs. Coupled-ODE Characterization and $c \ge 1$ in Proposition 2.3

- **Compiled source location (`arXiv:2603.02107v1`)**:
  - Proposition 2.3 (Section 2, `dualstationary.tex:263-274`).
- **Mathematical explanation**:
  Proposition 2.3 derives the affine solution $y(x) = \pm\sqrt{c^2 - 1}\,x + m$, $w(x) = \mp\sqrt{c^2 - 1}\,d_1 x + d_3$, $z(x) = d_1 x + d_2$ by substituting $\alpha = 0$ into Proposition 2.2 (Eq. (11)) to get $z'' = 0$. Because $\mathcal{E}_1[\psi, \phi] \equiv 0$ at $\alpha = 0$, the variational stationarity condition of Definition 1.1 actually leaves $z$ as an arbitrary smooth function satisfying the admissibility relation $w'(x) = \mp\sqrt{c^2 - 1}\,z'(x)$, whereas imposing $z'' = 0$ characterizes the coupled second-order ODE system. In addition, writing $y(x) = \pm\sqrt{c^2 - 1}\,x + m$ from the Euclidean first integral $1 + y'^2 = c^2$ (Eq. (9) at $\alpha = 0$) over $\mathbb{R}$ requires $c \ge 1$ (along with half-plane positivity $y(x) > 0$ on $[a, b]$) rather than merely $c > 0$, since $1 + y'^2 \ge 1$.
- **Lean counterexamples**:
  - [`Papers.arxiv_2603_02107.zeroCatenaryGraphCounterexample_refutes_ode_and_curv`](Papers/arxiv_2603_02107/DualCurvatureTheorem.lean): proves that `zeroCatenaryGraphCounterexample` is a dual $0$-catenary with non-affine $z(x) = x^2 + x$ on $[0, 1]$, refuting the necessity of $z(x) = d_1 x + d_2$ in Proposition 2.3.
  - [`Papers.arxiv_2603_02107.no_real_slope_of_c_lt_one`](Papers/arxiv_2603_02107/ODEClassifications.lean): proves $\neg \exists s \in \mathbb{R},\, 1 + s^2 = c^2$ for $0 < c < 1$.
- **Amended Lean statements**:
  - [`Papers.arxiv_2603_02107.isDualZeroCatenaryOn_dualGraphCurve_iff`](Papers/arxiv_2603_02107/ODEClassifications.lean) (variational characterization of $0$-catenaries with $c \ge 1$, $y > 0$, and arbitrary smooth $z$).
  - [`Papers.arxiv_2603_02107.zeroCatenary_ode_dualGraphCurve_iff`](Papers/arxiv_2603_02107/ODEClassifications.lean) (coupled-ODE characterization with $z'' = 0$, $c \ge 1$, and $y > 0$) and [`Papers.arxiv_2603_02107.isDualZeroCatenaryOn_of_affine`](Papers/arxiv_2603_02107/ODEClassifications.lean) (direct sufficiency of the affine family with $c \ge 1$ and $y > 0$).

---

### 3. Non-Verticality Hypothesis ($\langle N_\psi, \vec{u} \rangle \not\equiv 0$) in the Necessity Direction of Theorem 3.2

- **Compiled source location (`arXiv:2603.02107v1`)**:
  - Theorem 3.2 (Section 3, `dualstationary.tex:457-464`, Eq. (21)).
- **Mathematical explanation**:
  Theorem 3.2 states that an admissible curve $\gamma$ in $\mathbb{D}^2$ is an $\alpha$-catenary in direction $\mathbf{u} = \vec{u} + \varepsilon\vec{v}$ if and only if $\kappa_\gamma = \alpha \langle N_\gamma, \mathbf{u} \rangle / \langle \gamma, \mathbf{u} \rangle$ (Eq. (21)). The sufficiency direction (`⇐`) holds unconditionally for all $\alpha \in \mathbb{R}$ and all admissible curves in $\mathbb{R}^2_+(\vec{u})$. In the necessity proof of Theorem 3.2, after rotating $\mathbf{u}$ to $(0, 1) + \varepsilon(v, 0)$, the curve $\gamma$ is assumed to admit the graph parametrization of Section 2, Eq. (6) ($\psi(x) = (x, y(x))$). Along a Euclidean $\alpha$-catenary, the first integral $\langle \psi, \vec{u} \rangle^\alpha \langle N_\psi, \vec{u} \rangle$ is constant, so $\psi$ fails to be a graph over $\vec{u}^\perp$ precisely when $\langle N_\psi, \vec{u} \rangle \equiv 0$, i.e., when $\psi$ is a straight line segment parallel to $\vec{u}$. Along such a vertical line segment ($\kappa_\psi \equiv 0$), the fixed-endpoint admissibility constraint $\langle \psi_\rho', \phi_\rho' \rangle = 0$ introduces a nontrivial scalar integration constant in the dual stationarity condition, allowing stationary admissible curves that do not satisfy Eq. (21).
- **Lean counterexample**:
  - [`Papers.arxiv_2603_02107.verticalCatenaryCounterexample`](Papers/arxiv_2603_02107/DualCurvatureTheorem.lean): for $\alpha = 1$ and $\mathbf{u} = (0, 1)$, the smooth unit-speed admissible curve $\gamma(s) = (0, s) + \varepsilon(\ln(s + 1), 0)$ on $[1, 2]$ lies strictly in $\mathbb{R}^2_+((0, 1))$ and is a $1$-catenary (`isAdmissibleCurveOn_verticalCatenaryCounterexample`, `isDualCatenaryOn_verticalCatenaryCounterexample`), whereas `verticalCatenaryCounterexample_refutes_curvature_eq` proves that at every $s \in [1, 2]$,
    $$\kappa_\gamma(s) = \frac{\varepsilon}{(s + 1)^2} \neq \frac{\varepsilon}{s(s + 1)} = \frac{\langle N_\gamma(s), \mathbf{u} \rangle}{\langle \gamma(s), \mathbf{u} \rangle}.$$
- **Amended Lean statements**:
  - [`Papers.arxiv_2603_02107.isDualAlphaCatenaryOn_of_curvature_eq`](Papers/arxiv_2603_02107/EnergyAndVariations.lean): unconditional sufficiency (`⇐`) for all $\alpha \in \mathbb{R}$ and all admissible curves.
  - [`Papers.arxiv_2603_02107.isDualAlphaCatenaryOn_iff_curvature_eq`](Papers/arxiv_2603_02107/DualCurvatureTheorem.lean): full equivalence (`↔`) for $\alpha \neq 0$ under $\exists t \in [a, b],\, \langle N_\psi(t), \mathrm{Re}(\mathbf{u}) \rangle \neq 0$, together with the unconditional graph specialization [`Papers.arxiv_2603_02107.isDualAlphaCatenaryOn_dualGraphCurve_iff_curvature_eq`](Papers/arxiv_2603_02107/DualCurvatureTheorem.lean) where $\langle N_\psi(x), (0, 1) \rangle = (1 + y'(x)^2)^{-1/2} > 0$ holds automatically.

## Source & Attribution

- **Title**: *Generalization of the catenary in the Dual plane*
- **Author(s)**: Muhittin Evren Aydın, Rafael López
- **Copyright**: Copyright © 2026 Muhittin Evren Aydın, Rafael López (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2603.02107 (`arXiv:2603.02107v1`, submitted 2026-03-02; `arXiv math.DG (2026)`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work is provided without warranties of any kind, as set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2603_02107/*.lean`) and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint by translating and formalizing its definitions, variational derivations, ordinary differential equation classifications, and curvature theorems in Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

This directory formalizes Sections 1–3 of `arXiv:2603.02107v1` in Lean 4 (`v4.36.0`, `module` system) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s. All paper-specific declarations reside inside `namespace Papers.arxiv_2603_02107`:

- **Dual plane geometry, arc-length reparametrization, and dual Frenet apparatus** ([`Papers/arxiv_2603_02107/DualPlaneCurves.lean`](Papers/arxiv_2603_02107/DualPlaneCurves.lean)):
  - Models dual numbers via `DualNumber ℝ` and $n$-dimensional dual space $\mathbb{D}^n$ (`DualSpace n`, `DualPlane`) with continuous $\mathbb{R}$-linear projections `realPart` and `dualPart` into `EuclideanSpace ℝ (Fin n)`, $\mathbb{D}$-bilinear inner product `dualInner`, dual norm `dualNorm`, unit dual vectors `IsUnitDualVec`, dual division `dual_mul_inv_eq`, and first-order Taylor powers `dualRpow`.
  - Formalizes admissible dual curves (`IsAdmissibleCurveOn`), real-valued speed $|\gamma'(t)| = |\psi'(t)|$, the smooth unit-speed arc-length reparametrization equivalence (`isAdmissibleCurveOn_iff_exists_arcLengthReparam`), planar and dual Frenet frames (`dualUnitTangent`, `dualUnitNormal`, `dualCurvature`), the unit-speed curvature formula $\kappa_\gamma = \kappa_\psi + \varepsilon \langle \phi''_s, N_\psi \rangle$, and Lemma 3.1 for graph curves (`dualCurvature_dualGraphCurve`).
- **Potential $\alpha$-energy, constrained variations, and Proposition 2.1** ([`Papers/arxiv_2603_02107/EnergyAndVariations.lean`](Papers/arxiv_2603_02107/EnergyAndVariations.lean), [`Papers/arxiv_2603_02107/CurvatureAndEulerLagrange.lean`](Papers/arxiv_2603_02107/CurvatureAndEulerLagrange.lean)):
  - Formalizes the open half-plane $\mathbb{R}^2_+(\vec{u})$ (`openHalfPlane`), the dual potential $\alpha$-energy $\mathcal{E}[\gamma] = \mathcal{E}_0[\psi] + \varepsilon \mathcal{E}_1[\psi, \phi]$ (`dualAlphaEnergy`, `realAlphaEnergy`, `dualAlphaEnergyPart`), smooth fixed-endpoint variations (`IsSmoothRealVariationOn`, `IsSmoothAdmissibleVariationOn`), and Definition 1.1 (`IsRealAlphaCatenaryOn`, `IsDualAlphaCatenaryOn`, `IsDualCatenaryOn`).
  - Establishes coordinate-free first-variation formulas in both $\mathbb{R}^2$ and $\mathbb{D}^2$, the Euclidean curvature characterization $\kappa_\psi = \alpha \langle N_\psi, \vec{u} \rangle / \langle \psi, \vec{u} \rangle$, the Euclidean first integral and graph equations, $2 \times 2$ Cramer lifting of real variations to admissible dual variations (`exists_admissible_lift_of_nonconstant_normal`), and Proposition 2.1 (`isDualAlphaCatenaryOn_iff_split_of_ne_zero`).
- **Dual curvature characterization and Euler–Lagrange equations** ([`Papers/arxiv_2603_02107/DualCurvatureTheorem.lean`](Papers/arxiv_2603_02107/DualCurvatureTheorem.lean)):
  - Proves unconditional sufficiency of $\kappa_\gamma = \alpha \langle N_\gamma, \mathbf{u} \rangle / \langle \gamma, \mathbf{u} \rangle$ for all $\alpha \in \mathbb{R}$, the full equivalence of Theorem 3.2 (`isDualAlphaCatenaryOn_iff_curvature_eq` and graph corollary `isDualAlphaCatenaryOn_dualGraphCurve_iff_curvature_eq`), constrained Lagrangian identities, Proposition 2.2 (`isDualAlphaCatenaryOn_dualGraphCurve_iff_ode`, `isDualAlphaCatenaryOn_dualGraphCurve_of_ode`), and boundary counterexamples documented in `## Formalization Notes`.
- **Explicit $\alpha \in \{-1, 0, 1\}$ classifications and reversed catenaries** ([`Papers/arxiv_2603_02107/ODEClassifications.lean`](Papers/arxiv_2603_02107/ODEClassifications.lean), [`Papers/arxiv_2603_02107/ExplicitClassifications.lean`](Papers/arxiv_2603_02107/ExplicitClassifications.lean)):
  - Proves Proposition 2.3 ($\alpha = 0$ variational and coupled-ODE characterizations and affine sufficiency), Proposition 2.4 ($\alpha = 1$ hyperbolic `cosh`/`tanh`/`sech` classification `isDualCatenaryOn_dualGraphCurve_iff`), Proposition 2.5 ($\alpha = -1$ circular-arc/`arcsin` classification `isDualNegOneCatenaryOn_dualGraphCurve_iff` and maximal open domain $|x - m| < R$), Example 2.6, Definition 2.8 (`reversedCatenary`), Theorem 2.7 (`isDualAlphaCatenaryOn_reversedCatenary` for all $\alpha \in \mathbb{R}$), Corollary 3.3 (`dualCurvature_reversedCatenary`), and concrete non-degenerate witnesses.

## Module Mapping

| Source Section (`arXiv:2603.02107v1`) | Mathematical Content | Lean Module |
|:--- |:--- |:--- |
| §1, §2, §3 (Lemma 3.1, Eqs. (18), (19)) | Dual numbers and $\mathbb{D}^n$/$\mathbb{D}^2$, dual inner product, dual norm, unit dual vectors, `dualRpow`, admissible curves, arc-length reparametrization equivalence, planar & dual Frenet frames, graph curvature Lemma 3.1 | [`Papers/arxiv_2603_02107/DualPlaneCurves.lean`](Papers/arxiv_2603_02107/DualPlaneCurves.lean) |
| §1 (Eq. (1), Definition 1.1), §2 (Eqs. (3), (6)–(10)), §3 (Eq. (17), `⇐` of Theorem 3.2) | Half-plane $\mathbb{R}^2_+(\vec{u})$, $\mathcal{E}[\gamma] = \mathcal{E}_0[\psi] + \varepsilon \mathcal{E}_1[\psi, \phi]$, smooth admissible variations, $\alpha$-catenary definitions, coordinate-free first variations, Euclidean curvature & graph ODEs, unconditional curvature sufficiency | [`Papers/arxiv_2603_02107/EnergyAndVariations.lean`](Papers/arxiv_2603_02107/EnergyAndVariations.lean) |
| §2 (Proposition 2.1, Eq. (5)) | $2 \times 2$ Cramer lifting of fixed-endpoint real variations to admissible dual variations, unconditional Proposition 2.1 splitting theorem for $\alpha \neq 0$ | [`Papers/arxiv_2603_02107/CurvatureAndEulerLagrange.lean`](Papers/arxiv_2603_02107/CurvatureAndEulerLagrange.lean) |
| §2 (Proposition 2.2, Eqs. (11), (12), (13)), §3 (Theorem 3.2, Eq. (21)) | Theorem 3.2 dual curvature equivalence, graph specialization, constrained Lagrangian identities, Proposition 2.2 coordinate Euler–Lagrange ODE, $\alpha = 0$ and vertical-line counterexamples | [`Papers/arxiv_2603_02107/DualCurvatureTheorem.lean`](Papers/arxiv_2603_02107/DualCurvatureTheorem.lean) |
| §2 (Propositions 2.3–2.5 ODEs, Theorem 2.7, Definition 2.8), §3 (Corollary 3.3) | Variational & ODE classifications at $\alpha = 0$, complete coupled-ODE classifications at $\alpha = 1$ and $\alpha = -1$, maximal domain $|x - m| < R$, `reversedCatenary`, Theorem 2.7, Corollary 3.3 | [`Papers/arxiv_2603_02107/ODEClassifications.lean`](Papers/arxiv_2603_02107/ODEClassifications.lean) |
| §2 (Propositions 2.1, 2.4, 2.5, Example 2.6) | Direct `dualAlphaEnergyPart` form of Proposition 2.1, end-to-end variational classifications of Propositions 2.4 & 2.5, Example 2.6 specializations, non-degenerate intended-domain witnesses | [`Papers/arxiv_2603_02107/ExplicitClassifications.lean`](Papers/arxiv_2603_02107/ExplicitClassifications.lean) |
