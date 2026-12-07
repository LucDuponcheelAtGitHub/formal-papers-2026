# Formalization of *Cusp Bifurcation in Conceptual Thermohaline Circulation Model* (`arXiv:2602.11542v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jasmine Noory's preprint *Cusp Bifurcation in Conceptual Thermohaline
Circulation Model*, `arXiv:2602.11542v2`.

## Source & Attribution

- **Title**: *Cusp Bifurcation in Conceptual Thermohaline Circulation Model*
- **Author(s)**: Jasmine Noory (University of Minnesota)
- **Copyright**: Copyright © 2026 Jasmine Noory (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.11542 (`arXiv:2602.11542v2`, updated `2026-04-07`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0;
  see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an
  AI-generated mathematical formalization adapted and translated from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, scaling transformation, lemma, corollary, theorem, and quantitative benchmark in
the compiled manuscript (`ex_article.tex`, Sections 1–4) and its compiled supplementary proofs
(`ex_supplement.tex`, Supplement Sections 1–6, compiled as Sections 5–10) is formalized in
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms,
zero imported megatheorems, and zero unproven conjecture hypotheses:

1. **Stommel–Cessi Two-Box Model, Potential Landscape, and Fast-Slow Reformulation**
   (Sections 2–3; Supplement Section 1 / compiled Section 5):
   - Exact diffeomorphic trajectory equivalence between the dimensional Stommel–Cessi two-box ODE
     system, Cessi's nondimensional system, and the redimensionalized two-parameter $(\theta, P)$
     system (for both constant and time-dependent freshwater flux $F(t)$), plus an explicit
     physical-parameter scaling witness.
   - Repaired Lyapunov potential gradient structure $\frac{dy}{dt'} = -V'(y)$ and energy
     dissipation, paired with a counterexample for the $+yp$ sign in Eq. (2.5).
   - Critical-manifold reduction to $\frac{d\Delta S}{dt'} = P - \Delta S(1 + \beta(\theta -
     \lambda\Delta S)^2)$ (Lemma 3.1, Eq. (3.4); restated as Lemma 5.1, Eq. (5.1) in the compiled
     supplement), global forward `[0, ∞)` well-posedness via compact trapping, and quantitative
     $O(\alpha^{-1})$ Tikhonov uniform trajectory convergence on compact time intervals $[0, T]$
     as $\alpha = t_d / t_r \to \infty$.
2. **Tschirnhaus Depression and Cubic Discriminant Geometry**
   (Section 4; Supplement Sections 3–5 / compiled Sections 7–9):
   - Uniqueness of the Tschirnhaus shift $s = \Delta S - \frac{2\theta}{3\lambda}$
     ($\Delta S = s + \frac{2\theta}{3\lambda}$) suppressing the quadratic term to produce the
     depressed cubic $\dot{s} = h(\theta, P) + r(\theta)s - \beta\lambda^2 s^3$
     (Lemma 4.1 and Corollary 4.2, Eq. (4.2); restated as Lemma 7.1 and Corollary 8.1,
     Eqs. (8.1)–(8.2) in the compiled supplement).
   - Smoothness, fold-pleat equations $P = P_\pm(\theta)$, nonemptiness and infinitude of the
     zero-discriminant bifurcation locus, boundary closure, transversal sign change of
     $\Delta(\theta, P)$, and exact equilibrium and potential-extremum multiplicity classifications
     across $\Delta < 0$, $\Delta > 0$, and $\Delta = 0$ (Lemma 4.3, Eq. (4.3); restated as
     Lemma 9.1 in the compiled supplement).
3. **Temperature-Induced Saddle-Node Hysteresis, Cusp Singularity, Pitchfork Slice, and Cessi Benchmark**
   (Sections 3–4; Supplement Sections 2 & 6 / compiled Sections 6 & 10):
   - Sharp super-cusp criterion $P > P_{\text{cusp}} = \frac{8}{3\lambda\sqrt{3\beta}}$ for
     temperature-induced saddle-node bifurcations and hysteresis (Theorem 3.2; restated as
     Theorem 6.1 in the compiled supplement), establishing uniquely determined critical
     temperatures $\theta_{\text{cusp}} < \theta_1 < \theta_2$ at which supercritical and
     subcritical fold bifurcations bound the bistable interval $(\theta_1, \theta_2)$ and drop to
     monostability outside $[\theta_1, \theta_2]$.
   - Uniqueness of the codimension-two cusp point $(\theta_{\text{cusp}}, P_{\text{cusp}}) =
     \bigl(\sqrt{3/\beta},\, \frac{8}{3\lambda\sqrt{3\beta}}\bigr)$ with critical state
     $S_c = \frac{2}{\lambda\sqrt{3\beta}}$ on the physical half-space $\theta > 0$ (and $P > 0$),
     full $(\theta, P) \in \mathbb{R}^2$ odd-symmetry pair classification, cubic non-degeneracy
     $\partial_S^3 f = -6\beta\lambda^2 \neq 0$, two-parameter unfolding transversality, local
     $C^2$ fold-locus curve, and separation of monotonic stability from hysteresis
     (Theorem 4.4; restated as Theorem 10.1 in the compiled supplement).
   - Supercritical pitchfork bifurcation along the symmetry slice $P = P_{\text{sym}}(\theta) =
     \frac{2\theta}{3\lambda} + \frac{2\beta\theta^3}{27\lambda}$ at $\theta_{\text{cusp}}$ and
     sign separation $s_1 < 0 < s_3$ between thermally-dominated and salinity-dominated stable
     modes inside the bistable pleat (`Figure 6`).
   - Concrete verification on Cessi's oceanic parameter regime ($\beta = 31/2000$ corresponding to
     $\mu^2 = 6.2$ at $\theta = 20^\circ\mathrm{C}$, $\lambda = 9/2$), proving that at $P = 4.89$
     the bistable window $(\theta_1, \theta_2)$ satisfies $18.6 < \theta_1 < 18.7 < 20 < 22.7 <
     \theta_2 < 22.8$ (with bistability at $\theta = 20^\circ\mathrm{C}$ and monostability at
     $\theta = 17^\circ\mathrm{C}$), and at $\theta = 20^\circ\mathrm{C}$ the freshwater-forcing
     slices $P = 4.98$ and $P = 5.89$ lie in the bistable and monostable regimes respectively.

## Formalization Notes

Three minor sign and threshold discrepancies in the compiled preprint (`arXiv:2602.11542v2` in
`arXiv:2602.11542`, `ex_article.tex` and `ex_supplement.tex`) are accompanied by
positive-parameter counterexamples and repaired statements:

1. **Sign of the linear forcing term in Cessi's potential function
   (`ex_article.tex:144-147`, Section 2, Eq. (2.5))**:
   - **Observation**: For the reduced one-dimensional Cessi equation
     $y' = p - y\bigl(1 + \mu^2(1 - y)^2\bigr)$ (Eq. (2.4)), the text writes
     $\frac{dy}{dt'} = -V'(y)$ with
     $$V(y) = \frac{y^2}{2} + \mu^2\left(\frac{y^2}{2} - \frac{2}{3}y^3 + \frac{y^4}{4}\right) + yp.$$
     Differentiating gives $-V'(y) = -p - y\bigl(1 + \mu^2(1 - y)^2\bigr)$, which differs from the
     right-hand side of Eq. (2.4) by $-2p$ whenever $p \neq 0$ (such as Cessi's positive
     freshwater forcing $p \approx 1$, `ex_article.tex:136`). Replacing $+yp$ with $-yp$
     (matching Cessi 1994, equation (7)) restores
     $-V'(y) = p - y\bigl(1 + \mu^2(1 - y)^2\bigr)$.
   - **Lean counterexample and repaired statement** (`Papers/arxiv_2602_11542/Reformulation.lean`):
     - Counterexample on positive physical parameters ($\mu = \sqrt{31/5} > 0$, $p = 1 > 0$):
       `Papers.arxiv_2602_11542.cessiPaperPotential_ne_witness` (and general difference
       identities `Papers.arxiv_2602_11542.neg_deriv_cessiPaperPotential_sub_cessi1DField`,
       `Papers.arxiv_2602_11542.neg_deriv_cessiPaperPotential_ne_cessi1DField`).
     - Repaired potential (`Papers.arxiv_2602_11542.cessiPotential`, with $-yp$):
       `Papers.arxiv_2602_11542.neg_deriv_cessiPotential_eq_cessi1DField`,
       `Papers.arxiv_2602_11542.hasDerivAt_cessiPotential_comp_of_solution`,
       `Papers.arxiv_2602_11542.deriv_deriv_cessiPotential_pos_iff`,
       `Papers.arxiv_2602_11542.isLocalMin_cessiPotential_of_deriv_deriv_pos`, and
       `Papers.arxiv_2602_11542.isLocalMax_cessiPotential_of_deriv_deriv_neg`.

2. **Sign of the Tschirnhaus shift in Lemma 4.1 / Lemma 7.1
   (`ex_article.tex:258-262`, Section 4; `ex_supplement.tex:86-90`, Supplement Section 3 / compiled
   Section 7)**:
   - **Observation**: The statement of Lemma 4.1 (and its supplement restatement Lemma 7.1) writes
     the shifted coordinate as
     $$s = \Delta S + \frac{2\theta}{3\lambda},$$
     whereas the proof (`ex_supplement.tex:94-106`) sets $\Delta S = s + k$, solves
     $-3\beta\lambda^2 k + 2\beta\lambda\theta = 0$ to obtain $k = \frac{2\theta}{3\lambda}$, and
     concludes $\Delta S = s + \frac{2\theta}{3\lambda}$ (used likewise in the proof of
     Corollary 4.2 / Corollary 8.1, `ex_supplement.tex:122`), which rearranges to
     $$s = \Delta S - \frac{2\theta}{3\lambda}.$$
     Under the literal sign $s = \Delta S + \frac{2\theta}{3\lambda}$ (i.e., $\Delta S = s -
     \frac{2\theta}{3\lambda}$), expanding the vector field in $s$ leaves a nonzero quadratic term
     $4\beta\lambda\theta s^2$ whenever $\beta, \lambda, \theta > 0$ and does not produce the
     depressed cubic of Corollary 4.2, Eq. (4.2) (restated in Corollary 8.1, Eqs. (8.1)–(8.2) in
     the compiled supplement).
   - **Lean counterexample and repaired statement** (`Papers/arxiv_2602_11542/DepressedCubic.lean`):
     - Counterexample on positive physical parameters (including Cessi's benchmark
       $\beta = 31/2000$, $\lambda = 9/2$, $\theta = 20$, $P = 489/100$):
       `Papers.arxiv_2602_11542.tschirnhausPaperCoord_quad_coeff_ne_zero`,
       `Papers.arxiv_2602_11542.tschirnhausPaperCoord_ne_depressedSalinityField`, and
       `Papers.arxiv_2602_11542.tschirnhausPaperCoord_cessi_witness`.
     - Repaired uniqueness and depressed-cubic equivalence (`s = ΔS - 2θ/(3λ)`,
       `ΔS = s + 2θ/(3λ)`):
       `Papers.arxiv_2602_11542.salinityField_add_shift_quad_coeff_eq_zero_iff`,
       `Papers.arxiv_2602_11542.salinityField_add_shift_eq_depressedSalinityField_iff`, and
       `Papers.arxiv_2602_11542.salinity_hasDerivAt_iff_depressedSalinity`.

3. **Super-cusp freshwater-flux threshold in Theorem 3.2 / Theorem 6.1
   (`ex_article.tex:209-211`, Section 3; `ex_supplement.tex:57-77`, Supplement Section 2 / compiled
   Section 6)**:
   - **Observation**: Theorem 3.2 (and its supplement restatement Theorem 6.1) states that the
     equilibrium of the reformulated salinity model Eq. (3.4) (restated as Eq. (5.1) in the
     compiled supplement) undergoes saddle-node bifurcations and hysteresis as the temperature
     contrast $\theta$ varies, without recording an explicit lower bound on the fixed positive
     freshwater-forcing parameter $P$. As later reflected in Section 4's cusp geometry
     (Theorem 4.4; restated as Theorem 10.1 in `ex_supplement.tex:171-177`), when
     $0 < P \le P_{\text{cusp}} = \frac{8}{3\lambda\sqrt{3\beta}}$, the cubic discriminant
     $\Delta(\theta, P)$ is strictly negative for every $\theta \in \mathbb{R}$ (with a single
     degenerate cubic inflection at $\theta = \theta_{\text{cusp}}$ when $P = P_{\text{cusp}}$),
     so the model admits a unique globally stable equilibrium for every $\theta$ and exhibits no
     saddle-node turning points or hysteresis. (In the proof in `ex_supplement.tex:60-76`, solving
     $\partial_S f(S^*, \theta_c) = 0$ at a single fixed equilibrium salinity $S^*$ with
     $(\lambda S^*)^2 > 1/\beta$ yields two temperatures
     $\theta_c = 2\lambda S^* \mp \sqrt{(\lambda S^*)^2 - 1/\beta}$ corresponding to distinct
     fluxes $P_- < P_+$ rather than a single fixed $P$.)
   - **Lean counterexample and repaired statements** (`Papers/arxiv_2602_11542/CuspBifurcation.lean`):
     - Positive physical sub-cusp counterexample ($t_r = 1/10$, $t_d = 100$, $V = 100$, $q = 3$,
       $\alpha_T = 1$, $\alpha_S = 1$, $S_0 = 1$, $H = 200$, $\bar{F} = 1$, giving
       $\alpha = 1000 > 0$, $\beta = 3 > 0$, $\lambda = 1 > 0$, and $P = 1/2 \in (0, P_{\text{cusp}})$
       with $P_{\text{cusp}} = 8/9$):
       `Papers.arxiv_2602_11542.temperaturesaddle_subcusp_witness` (plus general sub-cusp
       monostability `Papers.arxiv_2602_11542.salinityDiscriminant_neg_of_abs_lt_cuspFlux` and
       fixed-salinity flux separation
       `Papers.arxiv_2602_11542.equilibriumFlux_lt_of_fixed_salinity`).
     - Sharp threshold equivalence and full hysteresis theorem ($P > P_{\text{cusp}}$):
       `Papers.arxiv_2602_11542.temperature_saddleNode_iff_gt_cuspFlux`,
       `Papers.arxiv_2602_11542.existsUnique_temperature_hysteresis_thresholds`, unconditional
       positive-flux existence `Papers.arxiv_2602_11542.exists_pos_flux_temperature_hysteresis`,
       and Cessi's quantitative benchmark `Papers.arxiv_2602_11542.cessi_ocean_benchmark` at
       $P = 4.89 > P_{\text{cusp}}$.

## Section-to-Module Mapping

| Source section | Lean module | Key declarations |
| :--- | :--- | :--- |
| Sections 2–4 definitions & constants | `Papers/arxiv_2602_11542/Defs.lean` | `Papers.arxiv_2602_11542.stommelCessiField`, `Papers.arxiv_2602_11542.cessi2DField`, `Papers.arxiv_2602_11542.cessi1DField`, `Papers.arxiv_2602_11542.cessiPotential`, `Papers.arxiv_2602_11542.reformulated2DField`, `Papers.arxiv_2602_11542.salinityField`, `Papers.arxiv_2602_11542.salinityPotential`, `Papers.arxiv_2602_11542.tschirnhausCoord`, `Papers.arxiv_2602_11542.depressedSalinityField`, `Papers.arxiv_2602_11542.salinityDiscriminant`, `Papers.arxiv_2602_11542.lowerFoldFlux`, `Papers.arxiv_2602_11542.upperFoldFlux`, `Papers.arxiv_2602_11542.cuspTheta`, `Papers.arxiv_2602_11542.cuspFlux`, `Papers.arxiv_2602_11542.cuspSalinity` |
| Section 2 (Eqs. (2.1)–(2.5)); Section 3 (Lemma 3.1, Eq. (3.4)); Supplement Section 1 / compiled Section 5 (Lemma 5.1) | `Papers/arxiv_2602_11542/Reformulation.lean` | `Papers.arxiv_2602_11542.stommelCessi_hasDerivAt_iff_cessi2D`, `Papers.arxiv_2602_11542.neg_deriv_cessiPotential_eq_cessi1DField`, `Papers.arxiv_2602_11542.cessiPaperPotential_ne_witness`, `Papers.arxiv_2602_11542.new_stommel_formulation_iff`, `Papers.arxiv_2602_11542.new_stommel_formulation_trajectory_iff`, `Papers.arxiv_2602_11542.stommelCessi_timeDep_hasDerivAt_iff_cessi2D`, `Papers.arxiv_2602_11542.cessi2D_timeDep_hasDerivAt_iff_reformulated2D`, `Papers.arxiv_2602_11542.existsUnique_globalForward_salinityField`, `Papers.arxiv_2602_11542.existsUnique_globalForward_reformulated2DField`, `Papers.arxiv_2602_11542.fastSlow_salinity_error_le_div_alpha`, `Papers.arxiv_2602_11542.tendsto_fastSlow_salinity_error_zero` |
| Section 4 (Lemma 4.1, Corollary 4.2, Eq. (4.2), Lemma 4.3, Eq. (4.3)); Supplement Sections 3–5 / compiled Sections 7–9 (Lemma 7.1, Corollary 8.1, Lemma 9.1) | `Papers/arxiv_2602_11542/DepressedCubic.lean` | `Papers.arxiv_2602_11542.salinityField_add_shift_quad_coeff_eq_zero_iff`, `Papers.arxiv_2602_11542.tschirnhausPaperCoord_cessi_witness`, `Papers.arxiv_2602_11542.salinity_hasDerivAt_iff_depressedSalinity`, `Papers.arxiv_2602_11542.tschirnhausEquilibriaEquiv`, `Papers.arxiv_2602_11542.nonempty_salinityDiscriminant_zero_locus`, `Papers.arxiv_2602_11542.infinite_pos_salinityDiscriminant_zero_locus`, `Papers.arxiv_2602_11542.salinityDiscriminant_smooth_and_changes_sign`, `Papers.arxiv_2602_11542.salinityDiscriminant_zero_locus_subset_closure_neg_inter_pos`, `Papers.arxiv_2602_11542.existsUnique_salinityField_eq_zero_of_discriminant_neg`, `Papers.arxiv_2602_11542.exists_three_salinityField_eq_zero_of_discriminant_pos` |
| Section 3 (Theorem 3.2); Section 4 (Theorem 4.4); Supplement Sections 2 & 6 / compiled Sections 6 & 10 (Theorem 6.1, Theorem 10.1) | `Papers/arxiv_2602_11542/CuspBifurcation.lean` | `Papers.arxiv_2602_11542.deriv_salinityField_eq_zero_iff_theta`, `Papers.arxiv_2602_11542.temperaturesaddle_subcusp_witness`, `Papers.arxiv_2602_11542.temperature_saddleNode_iff_gt_cuspFlux`, `Papers.arxiv_2602_11542.existsUnique_temperature_hysteresis_thresholds`, `Papers.arxiv_2602_11542.exists_pos_flux_temperature_hysteresis`, `Papers.arxiv_2602_11542.isCuspSingularityAt_salinityField_cusp`, `Papers.arxiv_2602_11542.isCuspSingularityAt_depressedSalinityField_cusp`, `Papers.arxiv_2602_11542.existsUnique_pos_cusp_parameter`, `Papers.arxiv_2602_11542.cusp_parameter_set_eq_pair`, `Papers.arxiv_2602_11542.exists_cusp_fold_curve_salinityField`, `Papers.arxiv_2602_11542.cusp_point_boundary_separation`, `Papers.arxiv_2602_11542.cessi_ocean_benchmark` |
| Symmetry pitchfork slice, bistable mode separation (`Figure 6`), and joint physical witnesses | `Papers/arxiv_2602_11542/PitchforkSlice.lean` | `Papers.arxiv_2602_11542.symmetricFoldFlux`, `Papers.arxiv_2602_11542.depressedSalinityField_symmetricFoldFlux_pitchfork`, `Papers.arxiv_2602_11542.symmetricFoldFlux_global_pitchfork`, `Papers.arxiv_2602_11542.bistable_stable_roots_sign_separation`, `Papers.arxiv_2602_11542.stommelCessi_scaling_physical_witness`, `Papers.arxiv_2602_11542.exists_fastSlow_salinity_convergence_witness` |
| Reusable cusp-catastrophe & depressed-cubic normal forms | `PaperLib/Analysis/Bifurcation/Cusp.lean` | `Bifurcation.cuspNormalForm`, `Bifurcation.cuspPotential`, `Bifurcation.tschirnhausShift`, `Bifurcation.cuspDiscriminant`, `Bifurcation.existsUnique_cuspNormalForm_eq_zero_of_neg`, `Bifurcation.exists_three_cuspNormalForm_eq_zero_of_pos`, `Bifurcation.IsCuspSingularityAt`, `Bifurcation.exists_cusp_fold_curve` |
