# Integro-differential equations in angular stabilization of drone motion by distributed feedback control (`arXiv:2607.18251v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following discrepancies were identified while formalizing Alexander Domoshnitsky, Oleg
Kupervasser, and Anatoly Polonsky, *Integro-differential equations in angular stabilization of
drone motion by distributed feedback control* (`arXiv:2607.18251v1`, compiled source
`drone_stability.tex`):

1. **Section 4.2, Theorem 4.3 (`drone_stability.tex`, lines 825–829) — System label and missing
   parameter threshold $\gamma_2 > \gamma_1^2$**
   - **Source statement**: *"System (4.9) cannot be stable for $\gamma_1 < 0, \gamma_2 > 0,
     \alpha > 0$."*
   - **Note**:
     1. Literally, system (4.9) (corresponding to velocity-integral feedback control (b)) *can* be
        stabilized for every $\gamma_1 < 0$ and $\gamma_2 > 0$, as proved later in the same
        subsection (Theorem 4.4, lines 859–862) and illustrated at $(\gamma_1, \gamma_2, \alpha,
        \beta) = (-2, 4, 5, -15)$ (Example 4.3, lines 908–924).
     2. The surrounding text (lines 821–822) and Example 4.2 (lines 830–840, which inspects
        inequalities (4.5) at $\gamma_1 = -4, \gamma_2 = 2$) indicate that system (4.4) (position-integral
        feedback control (a)) was intended. Even for system (4.4), however, stabilizing parameters
        $(\alpha, \beta) \in \mathbb{R}^2$ exist if and only if $\gamma_2 > \gamma_1^2$: when
        $\gamma_2 \le \gamma_1^2$ (including $(\gamma_1, \gamma_2) = (-4, 2)$), no $(\alpha,
        \beta)$ satisfies (4.5), whereas when $\gamma_2 > \gamma_1^2$ (for example,
        $(\gamma_1, \gamma_2, \alpha, \beta) = (-1, 2, 3/2, 23/8)$, whose characteristic polynomial
        is $\lambda^3 + \frac{1}{2}\lambda^2 + \frac{1}{2}\lambda + \frac{1}{8}$), system (4.4) is
        Hurwitz-stable and globally exponentially stable.
   - **Lean counterexample**: `Papers.arxiv_2607_18251.erratum1_system49_and_system44_counterexamples`
     in `Papers/arxiv_2607_18251/DroneStabilization.lean`.
   - **Amended formalization**: `Papers.arxiv_2607_18251.exists_isHurwitzStable_system44Matrix_iff_of_neg_pos`
     and `Papers.arxiv_2607_18251.not_isHurwitzStable_system44Matrix_of_neg_pos_of_le_sq` in
     `Papers/arxiv_2607_18251/StabilityZones.lean`.

2. **Section 4.3, Lemma 4.2 (`drone_stability.tex`, lines 1035–1038, equation 4.13) — Transposed
   inverse matrix in the $(\beta_1, \beta_2)$ parameterization**
   - **Source statement**: To invert the linear system (4.15),
     $\binom{u_1}{v_1} = \begin{pmatrix} -1 & -1 \\ -\alpha_2 & -\alpha_1 \end{pmatrix}\binom{\beta_1}{\beta_2} + \binom{C}{D}$,
     equation (4.13) writes
     $$\binom{\beta_1}{\beta_2} = \frac{1}{\alpha_2 - \alpha_1}\begin{pmatrix} -\alpha_1 & \alpha_2 \\ 1 & -1 \end{pmatrix}\binom{C - u_1}{D - v_1}.$$
   - **Note**: The $2 \times 2$ matrix in (4.13) is transposed relative to the exact inverse
     $$\begin{pmatrix} -1 & -1 \\ -\alpha_2 & -\alpha_1 \end{pmatrix}^{-1} = \frac{1}{\alpha_2 - \alpha_1}\begin{pmatrix} -\alpha_1 & 1 \\ \alpha_2 & -1 \end{pmatrix}.$$
     Evaluating (4.13) as printed at $(\gamma_1, \gamma_2, \alpha_1, \alpha_2, u_1, v_1) = (-2, -5, 4, 8, 2, 1/10)$
     (where $C = -124$ and $D = -160$) produces $(\beta_1, \beta_2) = (-971/5, 341/40) = (-194.2, 8.525)$,
     which violates $C - \beta_1 - \beta_2 = u_1 > 0$ ($\beta_1 + \beta_2 = -185.675 \ne -126$) and renders
     system (4.11) unstable. Note that Example 4.4 (lines 1082–1096) uses the true
     inverse relations $\beta_1 + \beta_2 = C - u_1$ and $\alpha_2 \beta_1 + \alpha_1 \beta_2 = D - v_1$.
   - **Lean counterexample**: `Papers.arxiv_2607_18251.erratum2_eq413_transposed_matrix_counterexample`
     in `Papers/arxiv_2607_18251/DroneStabilization.lean`.
   - **Amended formalization**: `Papers.arxiv_2607_18251.caseIII_beta_transform_ids` and
     `Papers.arxiv_2607_18251.caseIII_beta_transform_stable` in
     `Papers/arxiv_2607_18251/StabilityZones.lean`.

3. **Minor typographical slips in Section 3**
   - **Equation (3.7) (`drone_stability.tex`, line 554)**: The right-hand side prints
     $\beta_j^{*m}(t) x(t)$ instead of $\beta_j^{*m}(t) x^{(m)}(t)$ for derivative order
     $m \in \{0, \dots, n - 1\}$; the formalization uses the exact derivative $x^{(m)}(t)$ matching
     the $m$-th integral $\int_0^t k^m(t, s) x^{(m)}(s)\,ds$ in (3.1).
   - **Remark 3.4 (`drone_stability.tex`, line 647)**: For $\gamma_1 = 7, \gamma_2 = 4$, the
     positivity condition $a_0 = 4\beta_1 + 7\beta_2 > 0$ requires $-1.75\,\beta_2 < \beta_1$
     (printed as $-1.75 < \beta_1$). The exact stability zone is formalized in
     `Papers.arxiv_2607_18251.isHurwitzStable_system411Matrix_seven_four_iff` in
     `Papers/arxiv_2607_18251/VolterraReduction.lean`.

## Source & Attribution

- **Title**: *Integro-differential equations in angular stabilization of drone motion by distributed feedback control*
- **Author(s)**: Alexander Domoshnitsky, Oleg Kupervasser, Anatoly Polonsky
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2607.18251 (`arXiv:2607.18251v1`); arXiv cs.AI (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all analytical models, reductions, stability theorems, and worked
parameter examples in Sections 2–5 of `arXiv:2607.18251v1` (`drone_stability.tex`),
proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 2 (`Papers/arxiv_2607_18251/DroneModel.lean`)**: Normalized longitudinal perturbation
  variables (eq. 2.1), aerodynamic damping/stiffness parameters, equivalence between the
  4-equation longitudinal flight system (eq. 2.2) and the decoupled 2-equation angular system
  (eq. 2.3) in horizontal flight, and subsonic (`M < 1.5`) vs. supersonic (`M ≥ 1.5`) sign
  classification of $\gamma_1$ and $\gamma_2$.
- **Section 3 (`Papers/arxiv_2607_18251/VolterraReduction.lean`)**: Variation-of-constants identity
  for exponential Volterra operators (eqs. 3.4–3.5), equivalence between $n$-th order Volterra
  integro-differential equations (eq. 3.1) and auxiliary ODE systems (eqs. 3.6–3.8) for both
  finite-rank exponential kernels (Remark 3.3, eq. 3.9) and countable exponential-series kernels
  (Theorem 3.1, eqs. 3.2–3.3), and Remark 3.4 (impossibility of stabilizing eq. 3.10 with one
  exponential kernel vs. explicit stabilization and stability zone for eq. 3.11 with two kernels).
- **Section 4 (`Papers/arxiv_2607_18251/StabilityZones.lean`)**: Baseline second-order Routh–Hurwitz
  equivalence (eqs. 4.1–4.2) and stability zone theorems across all three unstable cases:
  - Case I ($\gamma_1 > 0, \gamma_2 < 0$): stabilization via position-integral feedback (eq. 4.4,
    Theorem 4.1, Example 4.1) and instability of velocity-integral feedback (eqs. 4.8–4.9, Theorem 4.2).
  - Case II ($\gamma_1 < 0, \gamma_2 > 0$): sharp characterization $\gamma_2 > \gamma_1^2$ for
    system (4.4) (repairing Theorem 4.3 / Example 4.2) and universal stabilization via
    velocity-integral feedback (eq. 4.9, Theorem 4.4, Example 4.3).
  - Case III ($\gamma_1 < 0, \gamma_2 < 0$): two-term exponential integral feedback (eq. 4.11,
    Lemma 4.1, amended Lemma 4.2, constructive existence theorem, Example 4.4) and instability of
    pure derivative feedback (eq. 4.15).
- **Section 5 (`Papers/arxiv_2607_18251/DroneStabilization.lean`)**: Reduction of the angular flight
  equations (2.3) under distributed feedback control (eq. 5.1) to the integro-differential system
  (eq. 5.2) and 4-dimensional ODE system (eqs. 5.3–5.4), Bohl–Perron boundedness of solutions to
  (5.3) under continuous bounded external disturbances, universal angular stabilization for any
  $\gamma_1 > 0$ and arbitrary $\gamma_2 \in \mathbb{R}$ via the explicit parameter zone (eq. 5.6,
  Theorem 5.1), and verification of the supersonic flight design in Example 5.1 ($M = 1.6$,
  $\gamma_1 = 5.5$, $\gamma_2 = -30.192$).
