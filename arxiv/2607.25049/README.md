# FIRMGrasp: A Friction-Informed Risk Margin for Robust Grasp Synthesis

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Clinton Enwerem, John S. Baras, and Calin Belta, *FIRMGrasp: A Friction-Informed Risk Margin for Robust Grasp Synthesis* (`arXiv:2607.25049v2`).

## Formalization Notes

All notes below refer to the compiled LaTeX source `preprint.tex` (`arXiv:2607.25049v2`, up to `\end{document}` at line 1519). Each discrepancy is accompanied by a compiling counterexample on genuine `HardFingerGrasp` / `Measure ℝ` objects and a repaired Lean theorem proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Lemma 1 (`preprint.tex:338-353`): GWS Diameter Scaling and Minkowski-Affinity

- **Compiled source statement**: States that each primitive wrench $w_{ij}(\mu)$ is affine in $\mu$, deduces that $\mathcal{W}(\mu)$ is "Minkowski-affine in $\mu$" ($\mathcal{W}(\mu) = \mathcal{W}_n + \mu \mathcal{W}_t$) with $\mathcal{W}(\mathbb{E}[\mu]) \subseteq \mathbb{E}[\mathcal{W}(\mu)]$, and asserts the exact diameter formula
  $$\mathrm{diam}(\mathcal{W}(\mu)) = 2\mu \max_{ij} \|f^{(i)}_{n,j}\| \cdot \bigl\|[{\hat{t}_{ij}}^\top, ((p^{(i)}-o) \times \hat{t}_{ij})^\top]^\top\bigr\|.$$
- **Why the unguarded statement fails**:
  1. Even at $\mu = 0$, $\mathcal{W}(0) = \mathcal{W}_n$ is the convex hull of all normal wrenches across distinct contacts and need not be a singleton; hence $\mathrm{diam}(\mathcal{W}(0)) = \mathrm{diam}(\mathcal{W}_n)$ can be strictly positive whereas the formula above gives $0$.
  2. Taking convex combinations across contacts couples the same weight $\alpha_{ij}$ to both normal and tangential components, so $\mathcal{W}(\mu)$ is in general a strict subset of $\mathcal{W}_n + \mu \mathcal{W}_t$.
- **Compiling counterexample** (`GraspWitnesses.lean` and `WitnessesAndErrata.lean`):
  - `twoContactSegmentGrasp` (`HardFingerGrasp 1`, $n_c = 2$, $n_s = 2$): two contacts at the origin with antipodal normals $\pm e_0$ and orthogonal tangents $\pm e_1$ (contact 0) and $\pm e_2$ (contact 1).
  - `diam_gwsBody_twoContactSegmentGrasp_zero` and `erratum_linearscaling_not_affine_diameter`: prove $\mathrm{diam}(\mathcal{W}(0)) = 2 \ne 0$.
  - `gwsBody_twoContactSegmentGrasp_one_ne`: proves $\mathcal{W}(1) \ne \mathcal{W}_n + 1 \cdot \mathcal{W}_t$ because $(1, 0, 1; 0, 0, 0) \in \mathcal{W}_n + 1 \cdot \mathcal{W}_t$ whereas every $x \in \mathcal{W}(1)$ satisfies $x_0 + x_2 \le 1$.
- **Amended theorems** (`RiskAdjustedGWS.lean`):
  - `diam_smul_tangentialWrenchBody`: exact scaling $\mathrm{diam}(\mu \mathcal{W}_t) = |\mu| \, \mathrm{diam}(\mathcal{W}_t)$.
  - `diam_gwsBody_le`: $\mathrm{diam}(\mathcal{W}(\mu)) \le \mathrm{diam}(\mathcal{W}_n) + |\mu| \, \mathrm{diam}(\mathcal{W}_t)$.
  - `gwsBody_sum_le_minkowski_expectation` and `exists_integrable_selection_gwsBody_integral_eq`: establish the Minkowski-expectation inclusion $\mathcal{W}(\mathbb{E}[\mu]) \subseteq \mathbb{E}[\mathcal{W}(\mu)]$ (which holds unconditionally from vertex affinity).

---

### 2. Theorem 3 (Eq. (13), `preprint.tex:586-607`): Differentiability of $Q_\beta$ Without Atom-Free / Lipschitz Hypotheses

- **Compiled source statement**: Claims that if $\varepsilon(g, \mu)$ is differentiable in $\theta$ for almost every $\mu$, then $Q_\beta(\theta) = \mathrm{CVaR}_\beta(\varepsilon(g, \mu))$ is differentiable in $\theta$ almost everywhere with
  $$\nabla_\theta Q_\beta(\theta) = \mathbb{E}\bigl[\nabla_\theta \varepsilon(g, \mu) \mid \varepsilon(g, \mu) \le \mathrm{VaR}_\beta(\varepsilon(g, \mu))\bigr].$$
- **Why the unguarded statement fails**:
  1. When the margin random variable $Z = \varepsilon(g(\theta_0), \mu)$ has a probability atom at $\mathrm{VaR}_\beta(Z)$, the lower-tail CVaR splits the mass at $\mathrm{VaR}_\beta(Z)$ so that total tail weight equals $1 - \beta$, whereas conditioning on the full event $\{Z \le \mathrm{VaR}_\beta(Z)\}$ weights the entire atom and yields a strictly different coefficient even when $\theta \mapsto \varepsilon(g(\theta), \mu)$ is smooth everywhere for every $\mu$.
  2. Pointwise a.e. differentiability alone without local integrable Lipschitz dominance is insufficient to justify interchanging differentiation with integration.
- **Compiling counterexample** (`GraspWitnesses.lean` and `WitnessesAndErrata.lean`):
  - `atomCounterexampleGrasp θ` (`HardFingerGrasp 1`, $n_c = 1$, $n_s = 2$) with `atomPrior = (1/2) δ_0 + (1/2) δ_1` and $\beta = 1/4$: for every $\mu \in \{0, 1\}$, $\theta \mapsto \varepsilon(g_\theta, \mu)$ is smooth at $\theta_0 = 1$, with $\partial_\theta \varepsilon(g_1, 0) = 0$ and $\partial_\theta \varepsilon(g_1, 1) = d_1 := -(\sqrt{5/3})^{-1}/9 \ne 0$.
  - `erratum_diff_atom_counterexample`: proves `atomPrior {Z = VaR_{1/4}(Z)} ≠ 0` and shows that the true derivative $(1/3) d_1$ of $Q_{1/4}(g_\theta)$ at $\theta = 1$ differs both from the conditional expectation $\mathbb{E}[D \mid Z \le \mathrm{VaR}_{1/4}] = (1/2) d_1$ and from $(1 - 1/4)^{-1} \int_{Z \le \mathrm{VaR}_{1/4}} D \, dP = (2/3) d_1$.
- **Amended theorem** (`hasFDerivAt_qBeta` in `QualityAndTheory.lean`, using `ProbabilityTheory.hasFDerivAt_rvLowerCVaR` in `PaperLib/Probability/Decision/LowerCvar.lean`):
  - Proves $\mathrm{HasFDerivAt}\bigl(\theta \mapsto Q_\beta(P, \mu, g(\theta))\bigr)\, \bigl((1-\beta)^{-1} \int_{S_0} D \, dP\bigr)\, \theta_0$ and equality with $(P(S_0))^{-1} \int_{S_0} D \, dP$ under local integrable Lipschitz continuity, $P$-a.e. Fréchet differentiability with integrable derivative $D$, and the sharp null-atom condition $P\{Z = \mathrm{VaR}_\beta(Z)\} = 0$.

---

### 3. Remark 2 (`preprint.tex:1074-1076`): Global Piecewise Linearity of $\mu \mapsto \varepsilon(g, \mu)$

- **Compiled source statement**: Deduces from the piecewise linearity of $h_{\mathcal{W}(\mu)}(d)$ in $\mu$ for each fixed direction $d$ that "The Ferrari-Canny margin $\varepsilon(g, \mu) = \min_{\|d\|=1} h_{\mathcal{W}(\mu)}(d)$ is therefore piecewise linear in $\mu$."
- **Why the unguarded statement fails**: Although the pointwise supremum of finitely many affine functions is piecewise linear and convex for each fixed $d$, minimizing over the infinite unit sphere $\{d : \|d\| = 1\}$ need not preserve piecewise linearity: as $\mu$ varies, the minimizing direction $d(\mu)$ can vary continuously along a curved envelope, producing a strictly concave, nowhere-affine margin curve.
- **Compiling counterexample** (`GraspWitnesses.lean` and `WitnessesAndErrata.lean`):
  - `nonlinearMarginGrasp` (`HardFingerGrasp 1`, $n_c = 1$, $n_s = 2$): single contact at $(1, 1, 0)$ with normal $(1, 0, 0)$ and tangents $\pm(0, 1, 0)$.
  - `ferrariCannyMargin_nonlinearMarginGrasp`, `nonlinearMarginGrasp_strict_concave`, and `erratum_epsmu_curve_not_piecewise_linear`: prove $\varepsilon(g, \mu) = -\sqrt{2 - 2\mu + 2\mu^2}$ on $[0, 1/2]$, which is strictly midpoint-concave and fails to be affine on every nondegenerate subinterval $[a, b] \subseteq [0, 1/2]$.
- **Amended theorems** (`QualityAndTheory.lean`):
  - `innerSupportFun_gwsBody_eq_sup'` and `convexOn_innerSupportFun_gwsBody`: piecewise affinity and convexity of $\mu \mapsto h_{\mathcal{W}(\mu)}(d)$ for each fixed direction $d$.
  - `ferrariCannyMargin_eq_inf_affine_of_fixed_polyhedron` and `concaveOn_ferrariCannyMargin_of_fixed_polyhedron`: piecewise linearity and concavity of $\mu \mapsto \varepsilon(g, \mu)$ on any convex friction regime where $0 \in \mathcal{W}(\mu)$ and $\mathcal{W}(\mu)$ retains a fixed finite family of unit facet normals with affine offsets.

## Source & Attribution

- **Title**: *FIRMGrasp: A Friction-Informed Risk Margin for Robust Grasp Synthesis*
- **Author(s)**: Clinton Enwerem, John S. Baras, Calin Belta
- **Copyright**: Copyright © 2026 Clinton Enwerem, John S. Baras, Calin Belta (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.25049 (`arXiv:2607.25049v2`); arXiv cs.RO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, constructions, theorems, corollaries, and counterexamples in `Papers.arxiv_2607_25049` (together with the reusable upstream convex-body and lower-tail CVaR prerequisites in `PaperLib.Geometry.Convex.PolytopeInscribedRadius` and `PaperLib.Probability.Decision.LowerCvar`) are proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms.

- **Repaired source statements**: Three source statements in `arXiv:2607.25049v2` (Lemma 1 diameter equality and Minkowski-affinity, Theorem 3 unguarded envelope gradient at an atom, and Remark 2 global piecewise linearity of $\varepsilon(g, \mu)$) fail as stated in the preprint and are proved in sharp amended form alongside concrete counterexamples in [Formalization Notes](#formalization-notes).
- **Empirical simulation and benchmark studies**: The empirical simulator rollouts, robot hardware/dataset benchmarks (LEAP, Allegro, RealHand L6, Shadow Hand; FRoGGeR and DexGraspNet datasets; Drake six-axis shake and gravity-on pick trials), Pearson correlations, ROC AUC numbers, and experimental plots/tables in Sections 7.1–7.3, 7.7, 8.1–8.2, 8.4–8.5, 9, and Appendices A–B are empirical studies rather than mathematical theorems; the analytical baseline metrics ($\varepsilon_{\mathrm{nom}}$, unit-force rescaling, FRoGGeR min-weight $\ell^*$, risk-adjusted min-weight $\ell^{*(\beta)}$), the synthesis algorithm (Algorithm 1), the unit-normal-force GWS convention ($f^{(i)}_{n,j} = 1$, `preprint.tex:320`), and the nominal Gaussian and adverse bimodal uniform-mixture friction priors (including the exact calculation $v_{0.9} = 0.12 = 3/25$) are fully formalized.

## Module Architecture

### Paper Modules (`Papers.arxiv_2607_25049`)

| Module | Contents |
|:--- |:--- |
| [`GraspDefs.lean`](Papers/arxiv_2607_25049/GraspDefs.lean) | $SE(3)$ poses (`SE3Pose`), contact frames (`ContactFrame`), forward kinematics (`HandKinematics`, `Realizes`), parametric hard-finger grasps (`HardFingerGrasp`), signed grasp quality (`IsGraspQuality`), 3D/6D wrench equivalence (`cross3`, `wrenchVec`), and polyhedral Coulomb friction cones (`primitiveForce`, `polyhedralFrictionCone`). |
| [`WrenchSpace.lean`](Papers/arxiv_2607_25049/WrenchSpace.lean) | Primitive wrenches (`normalWrench`, `tangentialWrench`, `primitiveWrench`), GWS polytope (`gwsBody`), friction nesting (`gwsBody_mono_of_le`), Hausdorff Lipschitz continuity (`dist_gwsBody_le`), force closure (`IsForceClosed`), signed Ferrari–Canny margin (`ferrariCannyMargin`), unit-force normalization (`unitForceGwsBody`), and FRoGGeR min-weight margin (`minWeightMargin`). |
| [`RiskAdjustedGWS.lean`](Papers/arxiv_2607_25049/RiskAdjustedGWS.lean) | Minkowski-expectation scaling, measurable wrench selection (`exists_integrable_selection_gwsBody_integral_eq`), repaired diameter bounds (`diam_smul_tangentialWrenchBody`, `diam_gwsBody_le`), risk-adjusted friction (`riskAdjustedFriction`) and GWS body (`riskAdjustedGwsBody`), directional support (`riskDirectionalSupport`) and supporting halfspace reconstruction (`riskAdjustedSupportBody`), probabilistic closure (`IsProbabilisticallyClosed`), Theorem 1 closure certificate, and Remark 1 distribution-dependence theorem. |
| [`GraspWitnesses.lean`](Papers/arxiv_2607_25049/GraspWitnesses.lean) | Concrete `HardFingerGrasp` constructions: `cubeGrasp6` (`cubeKinematics`), `tiltedGrasp4` (critical friction $1/\sqrt{3}$), `twoContactSegmentGrasp`, `nonlinearMarginGrasp`, `elbowGrasp`, and `atomCounterexampleGrasp`. |
| [`QualityAndTheory.lean`](Papers/arxiv_2607_25049/QualityAndTheory.lean) | Problem 1 (`HandKinematics.feasibleSet`, `IsRiskSensitiveOptimal`), `riskAdjustedMargin` (Dirac recovery and $0^+, 1^-$ limits), Theorem 2 monotonicity and conservatism corollaries, Theorem 3 repaired envelope differentiability (`hasFDerivAt_qBeta`), Proposition 2 margin ordering bounds, Corollary 2 closure certificate, Remark 2 critical friction and repaired fixed-polyhedron piecewise linearity, risk-adjusted min-weight (`riskAdjustedMinWeight`), Algorithm 1 (`synthCertifyPool`, `synthSelectBest`), and the nominal Gaussian and adverse bimodal uniform friction priors (`nominalFrictionPrior`, `adverseFrictionPrior`). |
| [`WitnessesAndErrata.lean`](Papers/arxiv_2607_25049/WitnessesAndErrata.lean) | Formal counterexamples for Formalization notes 1–3, strict ordering separation $Q_\beta < \varepsilon^{(\beta)}$ and $\varepsilon^{(\beta)} < Q_\beta$ in both directions, and joint non-vacuity and two-candidate synthesis selection (`cubeGrasp6` over `tiltedGrasp4`) under `adverseFrictionPrior`. |

### Reusable Upstream Library Modules (`PaperLib`)

- `PaperLib/Geometry/Convex/PolytopeInscribedRadius.lean`: `ConvexBody.inscribedRadiusAt` monotonicity and sign/exterior-distance characterizations, together with `ConvexBody.finRangeHullBody` finite-polytope convex hull constructors and inner-support calculus (while `riskAdjustedSupportBody` constructs its supporting halfspace `ConvexBody` directly in `RiskAdjustedGWS.lean`).
- `PaperLib/Probability/Decision/LowerCvar.lean`: `ProbabilityTheory.lowerVaR`, `lowerCVaR`, `rvLowerVaR`, `rvLowerCVaR`, Rockafellar–Uryasev concave representation, monotonicity, quantile composition, endpoint limits, and `hasFDerivAt_rvLowerCVaR` (envelope differentiability under null atom at $\mathrm{VaR}_\beta$) with a discrete atom counterexample.

## Paper-to-Lean Correspondence

| Source Reference (`preprint.tex`) | Lean Declaration(s) | Status |
|:--- |:--- |:--- |
| `fig:grspframes` (`L186–248`) | `SE3Pose`, `ContactFrame`, `ContactFrame.ofRotOC`, `ContactFrame.toObjectForce`, `HandKinematics`, `HandKinematics.Realizes` | Faithful |
| `def:graspparam` (`L268–273`) | `HardFingerGrasp` | Faithful |
| `def:graspqual` (`L280–284`) | `IsGraspQuality` | Faithful |
| `def:ctcforce`, `eq:polyfriccone`, `eq:feq`, `eq:coufcone` (`L286–308`) | `primitiveForce`, `polyhedralFrictionCone`, `coulomb_ineq_of_mem_polyhedralFrictionCone` | Faithful |
| `eq:primwrench` & GWS (`L309–330`) | `normalWrench`, `tangentialWrench`, `primitiveWrench`, `gwsBody`, `normalWrenchBody`, `tangentialWrenchBody`, `gwsBody_mono_of_le`, `IsForceClosed`, `ferrariCannyMargin` | Faithful |
| `ssec:baselines`, `eq:minweight` (`L771–788`) | `unitForceGwsBody`, `inscribedRadiusAt_unitForceGwsBody`, `unitForceGwsBody_sign_and_order`, `minWeightMargin`, `minWeightMargin_le_inv_card`, `isForceClosed_iff_pos_minWeightMargin` | Faithful |
| `lem:linearscaling` (`L338–353`) | `gwsBody_sum_le_minkowski_expectation`, `exists_integrable_selection_gwsBody_integral_eq`, `diam_smul_tangentialWrenchBody`, `diam_gwsBody_le` | Repaired (see `## Formalization Notes`) |
| `def:radjfriction`, `eq:radjbody` (`L365–376`) | `riskAdjustedFriction`, `riskAdjustedGwsBody`, `riskAdjustedFriction_le_integral`, `riskAdjustedGwsBody_antitone`, `riskAdjustedGwsBody_le_gwsBody_integral` | Faithful |
| `def:riskgraspmets`, `eq:hbeta`, `prop:radjbody` (`L378–413`) | `riskDirectionalSupport`, `riskAdjustedSupportBody`, `riskAdjustedGwsBody_le_riskAdjustedSupportBody`, `innerSupportFun_riskAdjustedGwsBody_eq_of_constant_maximizer` | Faithful |
| `def:probclosure` (`L417–423`) | `qBeta`, `IsProbabilisticallyClosed` | Faithful |
| Remark 1 (`L424–439`) | `necessity_of_distribution_dependent_quality` | Faithful |
| `thm:certificate` (`L442–455`) | `prob_gt_zero_of_isProbabilisticallyClosed`, `prob_isForceClosed_ge_of_isProbabilisticallyClosed` | Faithful |
| `prob:rsrgs`, `eq:rsrgs` (`L460–467`) | `HandKinematics.feasibleSet`, `IsRiskSensitiveOptimal`, `prob_isForceClosed_ge_of_isRiskSensitiveOptimal` | Faithful |
| `def:rsepsmet`, `eq:rseps`, `eq:Qbeta` (`L481–497`, `L536–544`) | `riskAdjustedMargin`, `riskAdjustedMargin_dirac_eq`, `tendsto_riskAdjustedMargin_nhdsGT_zero`, `tendsto_riskAdjustedMargin_nhdsLT_one_of_ae_ge` | Faithful |
| `thm:monotone` & Corollary (`L563–584`) | `antitoneOn_qBeta`, `antitoneOn_riskAdjustedMargin`, `qBeta_le_of_le`, `isProbabilisticallyClosed_of_le`, `sSup_qBeta_le_of_le` | Faithful |
| `thm:diff`, `eq:cvargrad` (`L586–607`) | `hasFDerivAt_qBeta` | Repaired (see `## Formalization Notes`) |
| `prop:ordering`, `eq:ordering` (`L615–633`) | `qBeta_le_inscribedRadiusAt_riskAdjustedSupportBody`, `riskAdjustedMargin_le_inscribedRadiusAt_riskAdjustedSupportBody`, `exists_qBeta_lt_riskAdjustedMargin`, `exists_riskAdjustedMargin_lt_qBeta` | Faithful |
| `cor:epsb_certificate` (`L635–642`) | `prob_isForceClosed_ge_of_pos_riskAdjustedMargin` | Faithful |
| `alg:synth`, `ssec:synth_objective` (`L652–676`, `L951–982`) | `riskAdjustedMinWeight`, `synthCertifyPool`, `synthSelectBest`, `synthSelectBest_spec_of_nonempty`, `synthSelectBest_feasible_and_prob_isForceClosed` | Faithful |
| `ssec:friction` (`L748–756`, `L1233`) | `nominalFrictionPrior`, `adverseFrictionPrior`, `riskAdjustedFriction_adverseFrictionPrior_nine_tenths` | Faithful |
| `rem:epsmu_curve` (`L1074–1076`) | `convexOn_innerSupportFun_gwsBody`, `criticalFriction`, `pos_riskAdjustedMargin_iff_criticalFriction_lt`, `ferrariCannyMargin_eq_inf_affine_of_fixed_polyhedron` | Repaired (see `## Formalization Notes`) |
